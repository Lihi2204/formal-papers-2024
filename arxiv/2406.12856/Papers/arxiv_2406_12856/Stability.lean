module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tanzeela Kanwal, Azhar Hussain, İbrahim
   Avcı, Sina Etemad, Shahram Rezapour, Delfim F. M. Torres, "Dynamics of a Model of Polluted
   Lakes via Fractal-Fractional Operators with Two Different Numerical Algorithms",
   arXiv:2406.12856, https://arxiv.org/abs/2406.12856, DOI:
   https://doi.org/10.1016/j.chaos.2024.114653. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_12856.Uniqueness

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Ulam–Hyers–Rassias Stability Definitions, Residual Bounds, and Contractive Stability

Formalizes Definitions `\label{def41}`–`\label{def44}`, Remarks `\label{Rem45}`–`\label{Rem46}`,
condition `(C2)` (`\eqref{lambda2}`), Lemmas `\label{lem57}`–`\label{lem58}`, counterexamples to the
literal uncoupled statements, and contractive-regime Ulam–Hyers and Ulam–Hyers–Rassias stability
from Section 5 (`\label{sec:5}`, lines 813–1467) of Kanwal, Hussain, Avcı, Etemad, Rezapour, and
Torres (*Dynamics of a Model of Polluted Lakes via Fractal-Fractional Operators with Two Different
Numerical Algorithms*, `arXiv:2406.12856`). Global Gronwall extensions for arbitrary horizons
$S \ge 0$ in Regimes A ($\theta = 1$) and B ($\sigma = 1$) are developed in `GlobalStability.lean`.

## Main declarations

- **Stability predicates, perturbations, and `(C2)` weights**
  (`\label{def41}`–`\label{def44}`, `\label{Rem45}`, `\label{Rem46}`, `(C2)`):
  - `toLakePath`, `IsUHDiff`, `isUHDiff_def`,
    `IsUHRDiff`, `isUHRDiff_def`, `IsUHIntegral`,
    `Papers.arxiv_2406_12856.isUHIntegral_def`, `Papers.arxiv_2406_12856.IsUHRIntegral`,
    `Papers.arxiv_2406_12856.isUHRIntegral_def`, `Papers.arxiv_2406_12856.HasUHRWeightCond`,
    `hasUHRWeightCond_def`, `HasUHRWeightCond.delta_pos`,
    `HasUHRWeightCond.monotone`, `HasUHRWeightCond.pos`,
    `Papers.arxiv_2406_12856.HasUHRWeightCond.integral_lt`, `Papers.arxiv_2406_12856.oneAddPath`,
    `Papers.arxiv_2406_12856.hasUHRWeightCond_oneAddPath`.
  - `IsUHStableLit`, `isUHStableLit_def`, `IsGUHStableLit`,
    `Papers.arxiv_2406_12856.isGUHStableLit_def`, `Papers.arxiv_2406_12856.IsUHRStableLit`,
    `Papers.arxiv_2406_12856.isUHRStableLit_def`, `Papers.arxiv_2406_12856.IsGUHRStableLit`,
    `Papers.arxiv_2406_12856.isGUHRStableLit_def`.
  - `Papers.arxiv_2406_12856.IsCoupledUHStable`, `Papers.arxiv_2406_12856.isCoupledUHStable_def`,
    `Papers.arxiv_2406_12856.IsCoupledGUHStable`, `Papers.arxiv_2406_12856.isCoupledGUHStable_def`,
    `Papers.arxiv_2406_12856.IsCoupledUHRStable`, `Papers.arxiv_2406_12856.isCoupledUHRStable_def`,
    `IsCoupledGUHRStable`, `isCoupledGUHRStable_def`,
    `isUHRDiff_const_one_iff`, `isUHRIntegral_const_one_iff`,
    `isUHRStableLit_const_one_iff`, `isCoupledUHRStable_const_one_iff`.
- **Differential-to-integral bridge at $\theta = 1$, $\sigma > 0$**:
  - `Papers.arxiv_2406_12856.ffmlIntegral_one_left_eq_sub_of_hasFractalDerivAt`,
    `Papers.arxiv_2406_12856.isUHIntegral_of_hasFractalDerivAt`,
    `Papers.arxiv_2406_12856.isUHRIntegral_of_hasFractalDerivAt`,
    `Papers.arxiv_2406_12856.rem45_one_left_iff`, `Papers.arxiv_2406_12856.rem46_one_left_iff`.
- **Counterexamples to literal Section 5 statements**:
  - `Papers.arxiv_2406_12856.not_lem57_literal`, `Papers.arxiv_2406_12856.not_lem58_literal`,
    `Papers.arxiv_2406_12856.not_thm47_literal`,
    `Papers.arxiv_2406_12856.not_thm47_componentwise_of_init_eq`,
    `Papers.arxiv_2406_12856.not_thm48_componentwise_of_init_eq`.
- **Repaired `\label{lem57}` and `\label{lem58}`**:
  - `Papers.arxiv_2406_12856.abs_comp_sub_ffmlMap_le_of_isUHIntegral`,
    `Papers.arxiv_2406_12856.norm_sub_ffmlMap_le_of_isUHIntegral`,
    `Papers.arxiv_2406_12856.abs_comp_sub_ffmlMap_le_of_isUHDiff_one_left`,
    `Papers.arxiv_2406_12856.abs_comp_sub_ffmlMap_le_of_isUHRIntegral`,
    `Papers.arxiv_2406_12856.norm_sub_ffmlMap_le_of_isUHRIntegral`,
    `Papers.arxiv_2406_12856.abs_comp_sub_ffmlMap_le_of_isUHRDiff_one_left`.
- **Repaired `\label{thm47}` and `\label{thm48}` (Contractive regime)**:
  - `Papers.arxiv_2406_12856.isCoupledUHStable_of_contracting`,
    `Papers.arxiv_2406_12856.isCoupledGUHStable_of_contracting`,
    `Papers.arxiv_2406_12856.isCoupledUHRStable_of_contracting`,
    `Papers.arxiv_2406_12856.isCoupledGUHRStable_of_contracting`.

## Source correspondence

* `Kanwal_Hussain_Avci_Etemad_Rezapour_Torres-rv.tex`,
  Section 5 (`\label{sec:5}`, lines 813–1467):
  - `\label{def41}`–`\label{def44}` (`\eqref{eq61}`, `\eqref{eq62}`, lines 837–1000):
    literal predicates `IsUHStableLit`, `IsGUHStableLit`,
    `IsUHRStableLit`, `IsGUHRStableLit`, coupled predicates
    `Papers.arxiv_2406_12856.IsCoupledUHStable`, `Papers.arxiv_2406_12856.IsCoupledGUHStable`,
    `IsCoupledUHRStable`, `IsCoupledGUHRStable`, and reductions at
    $\hbar_j \equiv 1$ (`Papers.arxiv_2406_12856.isUHRDiff_const_one_iff`,
    `Papers.arxiv_2406_12856.isUHRStableLit_const_one_iff`,
    `Papers.arxiv_2406_12856.isCoupledUHRStable_const_one_iff`).
  - `\label{Rem45}` and `\label{Rem46}` (lines 894–918, 1002–1026):
    `Papers.arxiv_2406_12856.rem45_one_left_iff`, `Papers.arxiv_2406_12856.rem46_one_left_iff`,
    `Papers.arxiv_2406_12856.isUHIntegral_of_hasFractalDerivAt`,
    `Papers.arxiv_2406_12856.isUHRIntegral_of_hasFractalDerivAt`.
  - `(C2)` and `\eqref{lambda2}` (lines 1135–1144): `HasUHRWeightCond` and witness
    `Papers.arxiv_2406_12856.hasUHRWeightCond_oneAddPath`.
  - `\label{lem57}` and `\label{lem58}` (lines 1032–1218):
    `Papers.arxiv_2406_12856.not_lem57_literal`, `Papers.arxiv_2406_12856.not_lem58_literal`,
    `Papers.arxiv_2406_12856.abs_comp_sub_ffmlMap_le_of_isUHIntegral`,
    `abs_comp_sub_ffmlMap_le_of_isUHRIntegral`, and their differential counterparts.
  - `\label{thm47}` and `\label{thm48}` (lines 1223–1466):
    `not_thm47_literal`, `not_thm47_componentwise_of_init_eq`,
    `not_thm48_componentwise_of_init_eq`, and the repaired contractive theorems
    `Papers.arxiv_2406_12856.isCoupledUHStable_of_contracting` through
    `Papers.arxiv_2406_12856.isCoupledGUHRStable_of_contracting`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2406_12856

/-! ### Stability Predicates, Perturbations, and `(C2)` Weights -/

section Definitions

/-- Restricts a function `Lfn : ℝ → LakeState` continuous on $[0, S]$ to a `LakePath S`. -/
def toLakePath {S : ℝ} (Lfn : ℝ → LakeState) (hLfn : ContinuousOn Lfn (Set.Icc 0 S)) :
    LakePath S :=
  ⟨fun s ↦ Lfn s.1, hLfn.domRestrict⟩

@[simp, grind =] theorem toLakePath_apply {S : ℝ} (Lfn : ℝ → LakeState)
    (hLfn : ContinuousOn Lfn (Set.Icc 0 S)) (s : Set.Icc (0 : ℝ) S) :
    toLakePath Lfn hLfn s = Lfn s.1 := rfl

/-- Pointwise differential Ulam–Hyers inequality `\eqref{eq61}` for `Lfn : ℝ → LakeState` on
$[0, S]$ against residual tolerances `r : Fin 3 → ℝ`. -/
def IsUHDiff (N : LakeNetwork) (c : ℝ → ℝ) (θ σ S : ℝ)
    (Lfn : ℝ → LakeState) (r : Fin 3 → ℝ) : Prop :=
  ∀ j : Fin 3, ∀ s ∈ Set.Icc (0 : ℝ) S,
    |ffmlDeriv θ σ 0 (fun w ↦ Lfn w j) s - N.rhs c s (Lfn s) j| < r j

/-- Pointwise weighted differential Ulam–Hyers–Rassias inequality `\eqref{eq62}` for
`Lfn : ℝ → LakeState` on $[0, S]$ against weights `ħ : Fin 3 → ScalarPath S` and tolerances
`r : Fin 3 → ℝ`. -/
def IsUHRDiff (N : LakeNetwork) (c : ℝ → ℝ) (θ σ S : ℝ)
    (Lfn : ℝ → LakeState) (ħ : Fin 3 → ScalarPath S) (r : Fin 3 → ℝ) : Prop :=
  ∀ j : Fin 3, ∀ s : Set.Icc (0 : ℝ) S,
    |ffmlDeriv θ σ 0 (fun w ↦ Lfn w j) s.1 - N.rhs c s.1 (Lfn s.1) j| < r j * ħ j s

/-- Literal componentwise Ulam–Hyers stability predicate (`\label{def41}`) for the IVP
fixed-point problem with initial state `K₀`. -/
def IsUHStableLit (N : LakeNetwork) (c : ℝ → ℝ) (θ σ S : ℝ) (hS : 0 ≤ S)
    (hθ0 : 0 < θ) (hσ0 : 0 < σ) (hreg : θ = 1 ∨ σ = 1)
    (hc : ContinuousOn c (Set.Icc 0 S)) (K₀ : LakeState) : Prop :=
  ∃ a : Fin 3 → ℝ, (∀ j, 0 < a j) ∧
    ∀ r : Fin 3 → ℝ, (∀ j, 0 < r j) →
      ∀ Lfn : ℝ → LakeState, ContinuousOn Lfn (Set.Icc 0 S) →
        IsUHDiff N c θ σ S Lfn r →
        ∃ L : LakePath S, ffmlMap N c θ σ S hS hθ0 hσ0 hreg hc K₀ L = L ∧
          ∀ j : Fin 3, ∀ s : Set.Icc (0 : ℝ) S, |Lfn s.1 j - L s j| ≤ a j * r j

/-- Literal componentwise generalized Ulam–Hyers stability predicate (`\label{def42}`) for the
IVP fixed-point problem with initial state `K₀`. -/
def IsGUHStableLit (N : LakeNetwork) (c : ℝ → ℝ) (θ σ S : ℝ) (hS : 0 ≤ S)
    (hθ0 : 0 < θ) (hσ0 : 0 < σ) (hreg : θ = 1 ∨ σ = 1)
    (hc : ContinuousOn c (Set.Icc 0 S)) (K₀ : LakeState) : Prop :=
  ∃ a : Fin 3 → ℝ → ℝ, (∀ j, ContinuousOn (a j) (Set.Ici 0)) ∧
    (∀ j, a j 0 = 0) ∧ (∀ j, ∀ t, 0 ≤ t → 0 ≤ a j t) ∧
    ∀ r : Fin 3 → ℝ, (∀ j, 0 < r j) →
      ∀ Lfn : ℝ → LakeState, ContinuousOn Lfn (Set.Icc 0 S) →
        IsUHDiff N c θ σ S Lfn r →
        ∃ L : LakePath S, ffmlMap N c θ σ S hS hθ0 hσ0 hreg hc K₀ L = L ∧
          ∀ j : Fin 3, ∀ s : Set.Icc (0 : ℝ) S, |Lfn s.1 j - L s j| ≤ a j (r j)

/-- Literal componentwise Ulam–Hyers–Rassias stability predicate (`\label{def43}`) for the IVP
fixed-point problem with initial state `K₀`. -/
def IsUHRStableLit (N : LakeNetwork) (c : ℝ → ℝ) (θ σ S : ℝ) (hS : 0 ≤ S)
    (hθ0 : 0 < θ) (hσ0 : 0 < σ) (hreg : θ = 1 ∨ σ = 1)
    (hc : ContinuousOn c (Set.Icc 0 S)) (K₀ : LakeState)
    (ħ : Fin 3 → ScalarPath S) : Prop :=
  ∃ a : Fin 3 → ℝ, (∀ j, 0 < a j) ∧
    ∀ r : Fin 3 → ℝ, (∀ j, 0 < r j) →
      ∀ Lfn : ℝ → LakeState, ContinuousOn Lfn (Set.Icc 0 S) →
        IsUHRDiff N c θ σ S Lfn ħ r →
        ∃ L : LakePath S, ffmlMap N c θ σ S hS hθ0 hσ0 hreg hc K₀ L = L ∧
          ∀ j : Fin 3, ∀ s : Set.Icc (0 : ℝ) S, |Lfn s.1 j - L s j| ≤ r j * a j * ħ j s

/-- Literal componentwise generalized Ulam–Hyers–Rassias stability predicate (`\label{def44}`),
preserving the source's unit perturbation and `(r j)`-dependent conclusion. -/
def IsGUHRStableLit (N : LakeNetwork) (c : ℝ → ℝ) (θ σ S : ℝ) (hS : 0 ≤ S)
    (hθ0 : 0 < θ) (hσ0 : 0 < σ) (hreg : θ = 1 ∨ σ = 1)
    (hc : ContinuousOn c (Set.Icc 0 S)) (K₀ : LakeState)
    (ħ : Fin 3 → ScalarPath S) : Prop :=
  ∃ a : Fin 3 → ℝ → ℝ, (∀ j, ContinuousOn (a j) (Set.Ici 0)) ∧
    (∀ j, ∀ t, 0 ≤ t → 0 ≤ a j t) ∧
    ∀ Lfn : ℝ → LakeState, ContinuousOn Lfn (Set.Icc 0 S) →
      IsUHRDiff N c θ σ S Lfn ħ (fun _ ↦ 1) →
      ∃ L : LakePath S, ffmlMap N c θ σ S hS hθ0 hσ0 hreg hc K₀ L = L ∧
        ∀ r : Fin 3 → ℝ, (∀ j, 0 < r j) → ∀ j : Fin 3, ∀ s : Set.Icc (0 : ℝ) S,
          |Lfn s.1 j - L s j| ≤ a j (r j) * ħ j s

/-- Perturbed integral-equation residual condition for Ulam–Hyers stability: there exists a
continuous perturbation $z \in \mathrm{LakePath}\ S$ with $|z_j(s)| < r_j$ such that
$L^*(s) = K_0 + {}^{\mathbf{FFML}}\mathcal{I}_{0,s}^{(\theta,\sigma)}(\mathbb{Q}(\cdot, L^*) +
z)(s)$ on $[0, S]$. -/
def IsUHIntegral (N : LakeNetwork) (c : ℝ → ℝ) (θ σ S : ℝ) (hS : 0 ≤ S)
    (K₀ : LakeState) (Lstar : LakePath S) (r : Fin 3 → ℝ) : Prop :=
  ∃ z : LakePath S, (∀ j : Fin 3, ∀ s : Set.Icc (0 : ℝ) S, |z s j| < r j) ∧
    ∀ s : Set.Icc (0 : ℝ) S,
      Lstar s = K₀ + ffmlIntegral θ σ 0
        (fun w ↦ N.rhs c w (Lstar (Set.projIcc 0 S hS w)) + z (Set.projIcc 0 S hS w)) s.1

/-- Perturbed integral-equation residual condition for Ulam–Hyers–Rassias stability: there exists
a continuous perturbation $z \in \mathrm{LakePath}\ S$ with $|z_j(s)| < r_j \hbar_j(s)$ such that
$L^*(s) = K_0 + {}^{\mathbf{FFML}}\mathcal{I}_{0,s}^{(\theta,\sigma)}(\mathbb{Q}(\cdot, L^*) +
z)(s)$ on $[0, S]$. -/
def IsUHRIntegral (N : LakeNetwork) (c : ℝ → ℝ) (θ σ S : ℝ) (hS : 0 ≤ S)
    (K₀ : LakeState) (Lstar : LakePath S) (ħ : Fin 3 → ScalarPath S)
    (r : Fin 3 → ℝ) : Prop :=
  ∃ z : LakePath S, (∀ j : Fin 3, ∀ s : Set.Icc (0 : ℝ) S, |z s j| < r j * ħ j s) ∧
    ∀ s : Set.Icc (0 : ℝ) S,
      Lstar s = K₀ + ffmlIntegral θ σ 0
        (fun w ↦ N.rhs c w (Lstar (Set.projIcc 0 S hS w)) + z (Set.projIcc 0 S hS w)) s.1

/-- Weight condition `(C2)` (`\eqref{lambda2}`) on a strictly positive monotone continuous weight
$\hbar \in C([0, S], \mathbb{R}^+)$ with constant $\Delta > 0$. -/
def HasUHRWeightCond (θ σ S : ℝ) (hS : 0 ≤ S) (ħ : ScalarPath S) (Δ : ℝ) : Prop :=
  0 < Δ ∧ Monotone ħ ∧ (∀ s : Set.Icc (0 : ℝ) S, 0 < ħ s) ∧
    ∀ s : Set.Icc (0 : ℝ) S,
      ffmlIntegral θ σ 0 (fun w ↦ ħ (Set.projIcc 0 S hS w)) s.1 < Δ * ħ s

/-- Definitional unfolding of `PollutedLake.IsUHDiff`. -/
lemma isUHDiff_def (N : LakeNetwork) (c : ℝ → ℝ) (θ σ S : ℝ) (Lfn : ℝ → LakeState)
    (r : Fin 3 → ℝ) :
    IsUHDiff N c θ σ S Lfn r ↔ ∀ j : Fin 3, ∀ s ∈ Set.Icc (0 : ℝ) S,
      |ffmlDeriv θ σ 0 (fun w ↦ Lfn w j) s - N.rhs c s (Lfn s) j| < r j := Iff.rfl

/-- Definitional unfolding of `PollutedLake.IsUHRDiff`. -/
lemma isUHRDiff_def (N : LakeNetwork) (c : ℝ → ℝ) (θ σ S : ℝ) (Lfn : ℝ → LakeState)
    (ħ : Fin 3 → ScalarPath S) (r : Fin 3 → ℝ) :
    IsUHRDiff N c θ σ S Lfn ħ r ↔ ∀ j : Fin 3, ∀ s : Set.Icc (0 : ℝ) S,
      |ffmlDeriv θ σ 0 (fun w ↦ Lfn w j) s.1 - N.rhs c s.1 (Lfn s.1) j| < r j * ħ j s :=
  Iff.rfl

/-- Definitional unfolding of `PollutedLake.IsUHIntegral`. -/
lemma isUHIntegral_def (N : LakeNetwork) (c : ℝ → ℝ) (θ σ S : ℝ) (hS : 0 ≤ S) (K₀ : LakeState)
    (Lstar : LakePath S) (r : Fin 3 → ℝ) :
    IsUHIntegral N c θ σ S hS K₀ Lstar r ↔
      ∃ z : LakePath S, (∀ j : Fin 3, ∀ s : Set.Icc (0 : ℝ) S, |z s j| < r j) ∧
        ∀ s : Set.Icc (0 : ℝ) S, Lstar s = K₀ + ffmlIntegral θ σ 0
          (fun w ↦ N.rhs c w (Lstar (Set.projIcc 0 S hS w)) + z (Set.projIcc 0 S hS w)) s.1 :=
  Iff.rfl

/-- Definitional unfolding of `PollutedLake.IsUHRIntegral`. -/
lemma isUHRIntegral_def (N : LakeNetwork) (c : ℝ → ℝ) (θ σ S : ℝ) (hS : 0 ≤ S) (K₀ : LakeState)
    (Lstar : LakePath S) (ħ : Fin 3 → ScalarPath S) (r : Fin 3 → ℝ) :
    IsUHRIntegral N c θ σ S hS K₀ Lstar ħ r ↔
      ∃ z : LakePath S, (∀ j : Fin 3, ∀ s : Set.Icc (0 : ℝ) S, |z s j| < r j * ħ j s) ∧
        ∀ s : Set.Icc (0 : ℝ) S, Lstar s = K₀ + ffmlIntegral θ σ 0
          (fun w ↦ N.rhs c w (Lstar (Set.projIcc 0 S hS w)) + z (Set.projIcc 0 S hS w)) s.1 :=
  Iff.rfl

/-- Definitional unfolding of `PollutedLake.HasUHRWeightCond`. -/
lemma hasUHRWeightCond_def (θ σ S : ℝ) (hS : 0 ≤ S) (ħ : ScalarPath S) (Δ : ℝ) :
    HasUHRWeightCond θ σ S hS ħ Δ ↔
      0 < Δ ∧ Monotone ħ ∧ (∀ s : Set.Icc (0 : ℝ) S, 0 < ħ s) ∧ ∀ s : Set.Icc (0 : ℝ) S,
        ffmlIntegral θ σ 0 (fun w ↦ ħ (Set.projIcc 0 S hS w)) s.1 < Δ * ħ s := Iff.rfl

/-- Positivity of the constant `Δ` in `HasUHRWeightCond`. -/
theorem HasUHRWeightCond.delta_pos {θ σ S : ℝ} {hS : 0 ≤ S} {ħ : ScalarPath S} {Δ : ℝ}
    (h : HasUHRWeightCond θ σ S hS ħ Δ) : 0 < Δ := h.1

/-- Monotonicity of the weight `ħ` in `HasUHRWeightCond`. -/
theorem HasUHRWeightCond.monotone {θ σ S : ℝ} {hS : 0 ≤ S} {ħ : ScalarPath S} {Δ : ℝ}
    (h : HasUHRWeightCond θ σ S hS ħ Δ) : Monotone ħ := h.2.1

/-- Strict positivity of the weight `ħ` on `[0, S]` in `HasUHRWeightCond`. -/
theorem HasUHRWeightCond.pos {θ σ S : ℝ} {hS : 0 ≤ S} {ħ : ScalarPath S} {Δ : ℝ}
    (h : HasUHRWeightCond θ σ S hS ħ Δ) (s : Set.Icc (0 : ℝ) S) : 0 < ħ s := h.2.2.1 s

/-- Integral inequality `(C2)` in `HasUHRWeightCond`. -/
theorem HasUHRWeightCond.integral_lt {θ σ S : ℝ} {hS : 0 ≤ S} {ħ : ScalarPath S} {Δ : ℝ}
    (h : HasUHRWeightCond θ σ S hS ħ Δ) (s : Set.Icc (0 : ℝ) S) :
    ffmlIntegral θ σ 0 (fun w ↦ ħ (Set.projIcc 0 S hS w)) s.1 < Δ * ħ s := h.2.2.2 s

/-- Coupled Ulam–Hyers stability for the perturbed integral system `ffmlMap`: there exists $a > 0$
such that every `Lstar` satisfying `IsUHIntegral` with tolerances `r` obeys
$\|L^*(s) - L(s)\|_1 \le a (r_1 + r_2 + r_3)$ for the solution $L$. -/
def IsCoupledUHStable (N : LakeNetwork) (c : ℝ → ℝ) (θ σ S : ℝ) (hS : 0 ≤ S)
    (hθ0 : 0 < θ) (hσ0 : 0 < σ) (hreg : θ = 1 ∨ σ = 1)
    (hc : ContinuousOn c (Set.Icc 0 S)) (K₀ : LakeState) : Prop :=
  ∃ a : ℝ, 0 < a ∧
    ∀ r : Fin 3 → ℝ, (∀ j, 0 < r j) → ∀ Lstar : LakePath S,
      IsUHIntegral N c θ σ S hS K₀ Lstar r →
      ∃ L : LakePath S, ffmlMap N c θ σ S hS hθ0 hσ0 hreg hc K₀ L = L ∧
        ∀ s : Set.Icc (0 : ℝ) S, ‖Lstar s - L s‖ ≤ a * (r 0 + r 1 + r 2)

/-- Coupled generalized Ulam–Hyers stability for `ffmlMap`: there exists a continuous map
$\psi : [0, \infty) \to [0, \infty)$ with $\psi(0) = 0$ bounding $\|L^*(s) - L(s)\|_1 \le
\psi(r_1 + r_2 + r_3)$. -/
def IsCoupledGUHStable (N : LakeNetwork) (c : ℝ → ℝ) (θ σ S : ℝ) (hS : 0 ≤ S)
    (hθ0 : 0 < θ) (hσ0 : 0 < σ) (hreg : θ = 1 ∨ σ = 1)
    (hc : ContinuousOn c (Set.Icc 0 S)) (K₀ : LakeState) : Prop :=
  ∃ ψ : ℝ → ℝ, ContinuousOn ψ (Set.Ici 0) ∧ ψ 0 = 0 ∧ (∀ t, 0 ≤ t → 0 ≤ ψ t) ∧
    ∀ r : Fin 3 → ℝ, (∀ j, 0 < r j) → ∀ Lstar : LakePath S,
      IsUHIntegral N c θ σ S hS K₀ Lstar r →
      ∃ L : LakePath S, ffmlMap N c θ σ S hS hθ0 hσ0 hreg hc K₀ L = L ∧
        ∀ s : Set.Icc (0 : ℝ) S, ‖Lstar s - L s‖ ≤ ψ (r 0 + r 1 + r 2)

/-- Coupled Ulam–Hyers–Rassias stability for `ffmlMap` relative to weights
$\hbar_1, \hbar_2, \hbar_3$: there exists $a > 0$ such that every `Lstar` satisfying
`IsUHRIntegral` with tolerances `r` obeys
$\|L^*(s) - L(s)\|_1 \le a (r_1 \hbar_1(s) + r_2 \hbar_2(s) + r_3 \hbar_3(s))$. -/
def IsCoupledUHRStable (N : LakeNetwork) (c : ℝ → ℝ) (θ σ S : ℝ) (hS : 0 ≤ S)
    (hθ0 : 0 < θ) (hσ0 : 0 < σ) (hreg : θ = 1 ∨ σ = 1)
    (hc : ContinuousOn c (Set.Icc 0 S)) (K₀ : LakeState)
    (ħ : Fin 3 → ScalarPath S) : Prop :=
  ∃ a : ℝ, 0 < a ∧
    ∀ r : Fin 3 → ℝ, (∀ j, 0 < r j) → ∀ Lstar : LakePath S,
      IsUHRIntegral N c θ σ S hS K₀ Lstar ħ r →
      ∃ L : LakePath S, ffmlMap N c θ σ S hS hθ0 hσ0 hreg hc K₀ L = L ∧
        ∀ s : Set.Icc (0 : ℝ) S,
          ‖Lstar s - L s‖ ≤ a * (r 0 * ħ 0 s + r 1 * ħ 1 s + r 2 * ħ 2 s)

/-- Coupled generalized Ulam–Hyers–Rassias stability for `ffmlMap` relative to weights
$\hbar_1, \hbar_2, \hbar_3$: both in the unit-perturbation sense and with a continuous scale
function vanishing at $0$. -/
def IsCoupledGUHRStable (N : LakeNetwork) (c : ℝ → ℝ) (θ σ S : ℝ) (hS : 0 ≤ S)
    (hθ0 : 0 < θ) (hσ0 : 0 < σ) (hreg : θ = 1 ∨ σ = 1)
    (hc : ContinuousOn c (Set.Icc 0 S)) (K₀ : LakeState)
    (ħ : Fin 3 → ScalarPath S) : Prop :=
  (∃ a : ℝ, 0 < a ∧
    ∀ Lstar : LakePath S,
      IsUHRIntegral N c θ σ S hS K₀ Lstar ħ (fun _ ↦ 1) →
      ∃ L : LakePath S, ffmlMap N c θ σ S hS hθ0 hσ0 hreg hc K₀ L = L ∧
        ∀ s : Set.Icc (0 : ℝ) S, ‖Lstar s - L s‖ ≤ a * (ħ 0 s + ħ 1 s + ħ 2 s)) ∧
  (∃ ψ : ℝ → ℝ, ContinuousOn ψ (Set.Ici 0) ∧ ψ 0 = 0 ∧ (∀ t, 0 ≤ t → 0 ≤ ψ t) ∧
    ∀ r : Fin 3 → ℝ, (∀ j, 0 < r j) → ∀ Lstar : LakePath S,
      IsUHRIntegral N c θ σ S hS K₀ Lstar ħ r →
      ∃ L : LakePath S, ffmlMap N c θ σ S hS hθ0 hσ0 hreg hc K₀ L = L ∧
        ∀ s : Set.Icc (0 : ℝ) S,
          ‖Lstar s - L s‖ ≤ ψ (r 0 * ħ 0 s + r 1 * ħ 1 s + r 2 * ħ 2 s))

/-- Definitional unfolding of `PollutedLake.IsUHStableLit`. -/
lemma isUHStableLit_def (N : LakeNetwork) (c : ℝ → ℝ) (θ σ S : ℝ) (hS : 0 ≤ S)
    (hθ0 : 0 < θ) (hσ0 : 0 < σ) (hreg : θ = 1 ∨ σ = 1) (hc : ContinuousOn c (Set.Icc 0 S))
    (K₀ : LakeState) :
    IsUHStableLit N c θ σ S hS hθ0 hσ0 hreg hc K₀ ↔
      ∃ a : Fin 3 → ℝ, (∀ j, 0 < a j) ∧ ∀ r : Fin 3 → ℝ, (∀ j, 0 < r j) →
        ∀ Lfn : ℝ → LakeState, ContinuousOn Lfn (Set.Icc 0 S) → IsUHDiff N c θ σ S Lfn r →
          ∃ L : LakePath S, ffmlMap N c θ σ S hS hθ0 hσ0 hreg hc K₀ L = L ∧
            ∀ j : Fin 3, ∀ s : Set.Icc (0 : ℝ) S, |Lfn s.1 j - L s j| ≤ a j * r j := Iff.rfl

/-- Definitional unfolding of `PollutedLake.IsGUHStableLit`. -/
lemma isGUHStableLit_def (N : LakeNetwork) (c : ℝ → ℝ) (θ σ S : ℝ) (hS : 0 ≤ S)
    (hθ0 : 0 < θ) (hσ0 : 0 < σ) (hreg : θ = 1 ∨ σ = 1) (hc : ContinuousOn c (Set.Icc 0 S))
    (K₀ : LakeState) :
    IsGUHStableLit N c θ σ S hS hθ0 hσ0 hreg hc K₀ ↔
      ∃ a : Fin 3 → ℝ → ℝ, (∀ j, ContinuousOn (a j) (Set.Ici 0)) ∧ (∀ j, a j 0 = 0) ∧
        (∀ j, ∀ t, 0 ≤ t → 0 ≤ a j t) ∧ ∀ r : Fin 3 → ℝ, (∀ j, 0 < r j) →
          ∀ Lfn : ℝ → LakeState, ContinuousOn Lfn (Set.Icc 0 S) → IsUHDiff N c θ σ S Lfn r →
            ∃ L : LakePath S, ffmlMap N c θ σ S hS hθ0 hσ0 hreg hc K₀ L = L ∧
              ∀ j : Fin 3, ∀ s : Set.Icc (0 : ℝ) S, |Lfn s.1 j - L s j| ≤ a j (r j) := Iff.rfl

/-- Definitional unfolding of `PollutedLake.IsUHRStableLit`. -/
lemma isUHRStableLit_def (N : LakeNetwork) (c : ℝ → ℝ) (θ σ S : ℝ) (hS : 0 ≤ S)
    (hθ0 : 0 < θ) (hσ0 : 0 < σ) (hreg : θ = 1 ∨ σ = 1) (hc : ContinuousOn c (Set.Icc 0 S))
    (K₀ : LakeState) (ħ : Fin 3 → ScalarPath S) :
    IsUHRStableLit N c θ σ S hS hθ0 hσ0 hreg hc K₀ ħ ↔
      ∃ a : Fin 3 → ℝ, (∀ j, 0 < a j) ∧ ∀ r : Fin 3 → ℝ, (∀ j, 0 < r j) →
        ∀ Lfn : ℝ → LakeState, ContinuousOn Lfn (Set.Icc 0 S) → IsUHRDiff N c θ σ S Lfn ħ r →
          ∃ L : LakePath S, ffmlMap N c θ σ S hS hθ0 hσ0 hreg hc K₀ L = L ∧
            ∀ j : Fin 3, ∀ s : Set.Icc (0 : ℝ) S, |Lfn s.1 j - L s j| ≤ r j * a j * ħ j s :=
  Iff.rfl

/-- Definitional unfolding of `PollutedLake.IsGUHRStableLit`. -/
lemma isGUHRStableLit_def (N : LakeNetwork) (c : ℝ → ℝ) (θ σ S : ℝ) (hS : 0 ≤ S)
    (hθ0 : 0 < θ) (hσ0 : 0 < σ) (hreg : θ = 1 ∨ σ = 1) (hc : ContinuousOn c (Set.Icc 0 S))
    (K₀ : LakeState) (ħ : Fin 3 → ScalarPath S) :
    IsGUHRStableLit N c θ σ S hS hθ0 hσ0 hreg hc K₀ ħ ↔
      ∃ a : Fin 3 → ℝ → ℝ, (∀ j, ContinuousOn (a j) (Set.Ici 0)) ∧
        (∀ j, ∀ t, 0 ≤ t → 0 ≤ a j t) ∧
        ∀ Lfn : ℝ → LakeState, ContinuousOn Lfn (Set.Icc 0 S) →
          IsUHRDiff N c θ σ S Lfn ħ (fun _ ↦ 1) →
          ∃ L : LakePath S, ffmlMap N c θ σ S hS hθ0 hσ0 hreg hc K₀ L = L ∧
            ∀ r : Fin 3 → ℝ, (∀ j, 0 < r j) → ∀ j : Fin 3, ∀ s : Set.Icc (0 : ℝ) S,
              |Lfn s.1 j - L s j| ≤ a j (r j) * ħ j s := Iff.rfl

/-- Definitional unfolding of `PollutedLake.IsCoupledUHStable`. -/
lemma isCoupledUHStable_def (N : LakeNetwork) (c : ℝ → ℝ) (θ σ S : ℝ) (hS : 0 ≤ S)
    (hθ0 : 0 < θ) (hσ0 : 0 < σ) (hreg : θ = 1 ∨ σ = 1) (hc : ContinuousOn c (Set.Icc 0 S))
    (K₀ : LakeState) :
    IsCoupledUHStable N c θ σ S hS hθ0 hσ0 hreg hc K₀ ↔
      ∃ a : ℝ, 0 < a ∧ ∀ r : Fin 3 → ℝ, (∀ j, 0 < r j) → ∀ Lstar : LakePath S,
        IsUHIntegral N c θ σ S hS K₀ Lstar r →
        ∃ L : LakePath S, ffmlMap N c θ σ S hS hθ0 hσ0 hreg hc K₀ L = L ∧
          ∀ s : Set.Icc (0 : ℝ) S, ‖Lstar s - L s‖ ≤ a * (r 0 + r 1 + r 2) := Iff.rfl

/-- Definitional unfolding of `PollutedLake.IsCoupledGUHStable`. -/
lemma isCoupledGUHStable_def (N : LakeNetwork) (c : ℝ → ℝ) (θ σ S : ℝ) (hS : 0 ≤ S)
    (hθ0 : 0 < θ) (hσ0 : 0 < σ) (hreg : θ = 1 ∨ σ = 1) (hc : ContinuousOn c (Set.Icc 0 S))
    (K₀ : LakeState) :
    IsCoupledGUHStable N c θ σ S hS hθ0 hσ0 hreg hc K₀ ↔
      ∃ ψ : ℝ → ℝ, ContinuousOn ψ (Set.Ici 0) ∧ ψ 0 = 0 ∧ (∀ t, 0 ≤ t → 0 ≤ ψ t) ∧
        ∀ r : Fin 3 → ℝ, (∀ j, 0 < r j) → ∀ Lstar : LakePath S,
          IsUHIntegral N c θ σ S hS K₀ Lstar r →
          ∃ L : LakePath S, ffmlMap N c θ σ S hS hθ0 hσ0 hreg hc K₀ L = L ∧
            ∀ s : Set.Icc (0 : ℝ) S, ‖Lstar s - L s‖ ≤ ψ (r 0 + r 1 + r 2) := Iff.rfl

/-- Definitional unfolding of `PollutedLake.IsCoupledUHRStable`. -/
lemma isCoupledUHRStable_def (N : LakeNetwork) (c : ℝ → ℝ) (θ σ S : ℝ) (hS : 0 ≤ S)
    (hθ0 : 0 < θ) (hσ0 : 0 < σ) (hreg : θ = 1 ∨ σ = 1) (hc : ContinuousOn c (Set.Icc 0 S))
    (K₀ : LakeState) (ħ : Fin 3 → ScalarPath S) :
    IsCoupledUHRStable N c θ σ S hS hθ0 hσ0 hreg hc K₀ ħ ↔
      ∃ a : ℝ, 0 < a ∧ ∀ r : Fin 3 → ℝ, (∀ j, 0 < r j) → ∀ Lstar : LakePath S,
        IsUHRIntegral N c θ σ S hS K₀ Lstar ħ r →
        ∃ L : LakePath S, ffmlMap N c θ σ S hS hθ0 hσ0 hreg hc K₀ L = L ∧
          ∀ s : Set.Icc (0 : ℝ) S,
            ‖Lstar s - L s‖ ≤ a * (r 0 * ħ 0 s + r 1 * ħ 1 s + r 2 * ħ 2 s) := Iff.rfl

/-- Definitional unfolding of `PollutedLake.IsCoupledGUHRStable`. -/
lemma isCoupledGUHRStable_def (N : LakeNetwork) (c : ℝ → ℝ) (θ σ S : ℝ) (hS : 0 ≤ S)
    (hθ0 : 0 < θ) (hσ0 : 0 < σ) (hreg : θ = 1 ∨ σ = 1) (hc : ContinuousOn c (Set.Icc 0 S))
    (K₀ : LakeState) (ħ : Fin 3 → ScalarPath S) :
    IsCoupledGUHRStable N c θ σ S hS hθ0 hσ0 hreg hc K₀ ħ ↔
      (∃ a : ℝ, 0 < a ∧ ∀ Lstar : LakePath S,
        IsUHRIntegral N c θ σ S hS K₀ Lstar ħ (fun _ ↦ 1) →
        ∃ L : LakePath S, ffmlMap N c θ σ S hS hθ0 hσ0 hreg hc K₀ L = L ∧
          ∀ s : Set.Icc (0 : ℝ) S, ‖Lstar s - L s‖ ≤ a * (ħ 0 s + ħ 1 s + ħ 2 s)) ∧
      (∃ ψ : ℝ → ℝ, ContinuousOn ψ (Set.Ici 0) ∧ ψ 0 = 0 ∧ (∀ t, 0 ≤ t → 0 ≤ ψ t) ∧
        ∀ r : Fin 3 → ℝ, (∀ j, 0 < r j) → ∀ Lstar : LakePath S,
          IsUHRIntegral N c θ σ S hS K₀ Lstar ħ r →
          ∃ L : LakePath S, ffmlMap N c θ σ S hS hθ0 hσ0 hreg hc K₀ L = L ∧
            ∀ s : Set.Icc (0 : ℝ) S,
              ‖Lstar s - L s‖ ≤ ψ (r 0 * ħ 0 s + r 1 * ħ 1 s + r 2 * ħ 2 s)) := Iff.rfl

/-- Reduction of the weighted differential condition `\eqref{eq62}` at unit weights
$\hbar_j \equiv 1$ to `IsUHDiff` (unlabelled remark in Section 5). -/
theorem isUHRDiff_const_one_iff (N : LakeNetwork) (c : ℝ → ℝ) (θ σ S : ℝ)
    (Lfn : ℝ → LakeState) (r : Fin 3 → ℝ) :
    IsUHRDiff N c θ σ S Lfn (fun _ ↦ ContinuousMap.const _ 1) r ↔ IsUHDiff N c θ σ S Lfn r := by
  constructor
  · intro h j s hs; simpa using h j ⟨s, hs⟩
  · intro h j s; simpa using h j s.1 s.2

/-- Reduction of the Ulam–Hyers–Rassias integral perturbation condition at unit weights
$\hbar_j \equiv 1$ to `IsUHIntegral` (unlabelled remark in Section 5). -/
theorem isUHRIntegral_const_one_iff (N : LakeNetwork) (c : ℝ → ℝ) (θ σ S : ℝ) (hS : 0 ≤ S)
    (K₀ : LakeState) (Lstar : LakePath S) (r : Fin 3 → ℝ) :
    IsUHRIntegral N c θ σ S hS K₀ Lstar (fun _ ↦ ContinuousMap.const _ 1) r ↔
      IsUHIntegral N c θ σ S hS K₀ Lstar r := by
  simp [IsUHRIntegral, IsUHIntegral]

/-- Reduction of literal `\label{def43}` at unit weights $\hbar_j \equiv 1$ to literal
`\label{def41}` (`IsUHStableLit`, unlabelled remark in Section 5). -/
theorem isUHRStableLit_const_one_iff (N : LakeNetwork) (c : ℝ → ℝ) (θ σ S : ℝ) (hS : 0 ≤ S)
    (hθ0 : 0 < θ) (hσ0 : 0 < σ) (hreg : θ = 1 ∨ σ = 1)
    (hc : ContinuousOn c (Set.Icc 0 S)) (K₀ : LakeState) :
    IsUHRStableLit N c θ σ S hS hθ0 hσ0 hreg hc K₀ (fun _ ↦ ContinuousMap.const _ 1) ↔
      IsUHStableLit N c θ σ S hS hθ0 hσ0 hreg hc K₀ := by
  constructor <;> rintro ⟨a, ha, h⟩ <;> refine ⟨a, ha, fun r hr Lfn hLfn hdiff ↦ ?_⟩
  · obtain ⟨L, hL, hbd⟩ := h r hr Lfn hLfn ((isUHRDiff_const_one_iff N c θ σ S Lfn r).mpr hdiff)
    exact ⟨L, hL, fun j s ↦ by simpa [mul_comm (r j) (a j)] using hbd j s⟩
  · obtain ⟨L, hL, hbd⟩ := h r hr Lfn hLfn ((isUHRDiff_const_one_iff N c θ σ S Lfn r).mp hdiff)
    exact ⟨L, hL, fun j s ↦ by simpa [mul_comm (r j) (a j)] using hbd j s⟩

/-- Reduction of coupled Ulam–Hyers–Rassias stability at unit weights $\hbar_j \equiv 1$ to
coupled Ulam–Hyers stability (unlabelled remark in Section 5). -/
theorem isCoupledUHRStable_const_one_iff (N : LakeNetwork) (c : ℝ → ℝ) (θ σ S : ℝ) (hS : 0 ≤ S)
    (hθ0 : 0 < θ) (hσ0 : 0 < σ) (hreg : θ = 1 ∨ σ = 1)
    (hc : ContinuousOn c (Set.Icc 0 S)) (K₀ : LakeState) :
    IsCoupledUHRStable N c θ σ S hS hθ0 hσ0 hreg hc K₀ (fun _ ↦ ContinuousMap.const _ 1) ↔
      IsCoupledUHStable N c θ σ S hS hθ0 hσ0 hreg hc K₀ := by
  simp only [IsCoupledUHRStable, IsCoupledUHStable, isUHRIntegral_const_one_iff,
    ContinuousMap.const_apply, mul_one]

/-- Linear positive monotone path $s \mapsto 1 + s$ on $[0, S]$, providing a universal concrete
witness for condition `(C2)`. -/
def oneAddPath (S : ℝ) : ScalarPath S :=
  ⟨fun s ↦ 1 + s.1, continuous_const.add continuous_subtype_val⟩

@[simp, grind =] theorem oneAddPath_apply {S : ℝ} (s : Set.Icc (0 : ℝ) S) :
    oneAddPath S s = 1 + s.1 := rfl

/-- The canonical weight `oneAddPath S` satisfies condition `(C2)` (`HasUHRWeightCond`) with
$\Delta = \Lambda(\theta, \sigma, S) + 1$ for every $\theta \in (0, 1]$, $\sigma > 0$,
$\theta = 1 \lor \sigma = 1$, and $S \ge 0$. -/
theorem hasUHRWeightCond_oneAddPath {θ σ S : ℝ} (hS : 0 ≤ S) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hσ0 : 0 < σ) (hreg : θ = 1 ∨ σ = 1) :
    HasUHRWeightCond θ σ S hS (oneAddPath S) (ffmlCoeff θ σ S + 1) := by
  have hcoeff_nn : 0 ≤ ffmlCoeff θ σ S := ffmlCoeff_nonneg hθ0.le hθ1 hσ0.le hS
  refine ⟨by linarith, fun s₁ s₂ hle ↦ ?_,
    fun s ↦ by simp only [oneAddPath_apply]; linarith [s.2.1], fun s ↦ ?_⟩
  · simp only [oneAddPath_apply]
    exact add_le_add_right (Subtype.coe_le_coe.mpr hle) 1
  have hM : ∀ w ∈ Set.Icc 0 s.1, ‖oneAddPath S (Set.projIcc 0 S hS w)‖ ≤ 1 + s.1 := by
    intro w hw
    have hwS : w ∈ Set.Icc 0 S := ⟨hw.1, hw.2.trans s.2.2⟩
    rw [Set.projIcc_of_mem hS hwS, oneAddPath_apply, Real.norm_of_nonneg (by linarith [hw.1])]
    linarith [hw.2]
  have hbd := norm_ffmlIntegral_le_ffmlCoeff hθ0 hθ1 hσ0 hreg s.2.1 s.2.2
    (by linarith [s.2.1]) hM
  have hle : ffmlIntegral θ σ 0 (fun w ↦ oneAddPath S (Set.projIcc 0 S hS w)) s.1 ≤
      ffmlCoeff θ σ S * (1 + s.1) := (le_abs_self _).trans hbd
  rw [oneAddPath_apply]
  have hs_pos : 0 < 1 + s.1 := by linarith [s.2.1]
  nlinarith

end Definitions

/-! ### Differential-to-Integral Bridge at $\theta = 1$, $\sigma > 0$ -/

section DifferentialBridge

private noncomputable def evalLakeCLM (j : Fin 3) : LakeState →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ x j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 (fun x ↦ by rw [one_mul, Real.norm_eq_abs]; exact abs_apply_le_norm_lakeState x j)

@[simp] private lemma evalLakeCLM_apply (j : Fin 3) (x : LakeState) :
    evalLakeCLM j x = x j := rfl

private lemma ffmlIntegral_apply {θ σ a s : ℝ} {g : ℝ → LakeState} {j : Fin 3}
    (hg : IntervalIntegrable (fun w ↦ (w ^ (σ - 1) * (s - w) ^ (θ - 1)) • g w) volume a s) :
    ffmlIntegral θ σ a g s j = ffmlIntegral θ σ a (fun w ↦ g w j) s := by
  simp only [ffmlIntegral_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  congr 2
  have hcomm := (evalLakeCLM j).intervalIntegral_comp_comm hg
  simpa [evalLakeCLM_apply, smul_eq_mul] using hcomm.symm

private lemma continuous_evalLake (j : Fin 3) : Continuous fun x : LakeState ↦ x j :=
  (continuous_apply j).comp (PiLp.continuous_ofLp 1 _)

private lemma continuousOn_rhs_fun (N : LakeNetwork) (c : ℝ → ℝ) {S : ℝ} (hS : 0 ≤ S)
    (hc : ContinuousOn c (Set.Icc 0 S)) (Lfn : ℝ → LakeState)
    (hLfn : ContinuousOn Lfn (Set.Icc 0 S)) :
    ContinuousOn (fun w ↦ N.rhs c w (Lfn w)) (Set.Icc 0 S) := by
  refine (N.continuousOn_rhs_comp hS hc (toLakePath Lfn hLfn)).congr fun w hw ↦ ?_
  simp [Set.projIcc_of_mem hS hw]

private lemma exists_residual_path_of_bound (N : LakeNetwork) (c : ℝ → ℝ) {σ S : ℝ} (hS : 0 ≤ S)
    (hc : ContinuousOn c (Set.Icc 0 S)) (Lfn : ℝ → LakeState)
    (hLfn : ContinuousOn Lfn (Set.Icc 0 S))
    (hcontD : ∀ j : Fin 3, ContinuousOn (fun w ↦ ffmlDeriv 1 σ 0 (fun t ↦ Lfn t j) w)
      (Set.Icc 0 S))
    (hderiv : ∀ j : Fin 3, ∀ w ∈ Set.Ioo 0 S,
      HasFractalDerivAt σ (fun t ↦ Lfn t j) (ffmlDeriv 1 σ 0 (fun t ↦ Lfn t j) w) w)
    {b : Fin 3 → Set.Icc (0 : ℝ) S → ℝ}
    (hb : ∀ j : Fin 3, ∀ s : Set.Icc (0 : ℝ) S,
      |ffmlDeriv 1 σ 0 (fun w ↦ Lfn w j) s.1 - N.rhs c s.1 (Lfn s.1) j| < b j s) :
    ∃ z : LakePath S, (∀ j : Fin 3, ∀ s : Set.Icc (0 : ℝ) S, |z s j| < b j s) ∧
      (∀ j : Fin 3, ∀ s : Set.Icc (0 : ℝ) S,
        ffmlDeriv 1 σ 0 (fun t ↦ Lfn t j) s.1 = N.rhs c s.1 (Lfn s.1) j + z s j) ∧
      (∀ j : Fin 3, ∀ w ∈ Set.Ioo 0 S,
        HasFractalDerivAt σ (fun t ↦ Lfn t j)
          (N.rhs c w (Lfn w) j + z (Set.projIcc 0 S hS w) j) w) := by
  let zfun : ℝ → LakeState := fun w ↦
    lakeVec
      (ffmlDeriv 1 σ 0 (fun t ↦ Lfn t 0) w - N.rhs c w (Lfn w) 0)
      (ffmlDeriv 1 σ 0 (fun t ↦ Lfn t 1) w - N.rhs c w (Lfn w) 1)
      (ffmlDeriv 1 σ 0 (fun t ↦ Lfn t 2) w - N.rhs c w (Lfn w) 2)
  have hrhs_cont : ContinuousOn (fun w ↦ N.rhs c w (Lfn w)) (Set.Icc 0 S) :=
    continuousOn_rhs_fun N c hS hc Lfn hLfn
  have hz_cont : ContinuousOn zfun (Set.Icc 0 S) := by
    refine ContinuousOn.lakeVec ?_ ?_ ?_ <;>
      exact (hcontD _).sub ((continuous_evalLake _).comp_continuousOn hrhs_cont)
  let z : LakePath S := toLakePath zfun hz_cont
  have hz_eq : ∀ j : Fin 3, ∀ w ∈ Set.Icc (0 : ℝ) S,
      z (Set.projIcc 0 S hS w) j =
        ffmlDeriv 1 σ 0 (fun t ↦ Lfn t j) w - N.rhs c w (Lfn w) j := by
    intro j w hw
    rw [Set.projIcc_of_mem hS hw]
    fin_cases j <;> rfl
  refine ⟨z, ?_, ?_, ?_⟩
  · intro j s
    have h1 := hz_eq j s.1 s.2
    rw [Set.projIcc_of_mem hS s.2] at h1
    rw [h1]
    exact hb j s
  · intro j s
    have h1 := hz_eq j s.1 s.2
    rw [Set.projIcc_of_mem hS s.2] at h1
    rw [h1]
    ring
  · intro j w hw
    rw [hz_eq j w (Set.Ioo_subset_Icc_self hw), add_sub_cancel]
    exact hderiv j w hw

/-- Fundamental theorem of fractal-fractional calculus at $\theta = 1$, $\sigma > 0$: if
$f, g : \mathbb{R} \to E$ are continuous on $[0, s]$ ($s \ge 0$) and $f$ has fractal derivative
$g(w)$ at every $w \in (0, s)$, then $f(s) - f(0) =
{}^{\mathbf{FFML}}\mathcal{I}_{0,s}^{(1,\sigma)} g(s)$. -/
theorem ffmlIntegral_one_left_eq_sub_of_hasFractalDerivAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {σ s : ℝ} (hσ : 0 < σ) (hs : 0 ≤ s) {f g : ℝ → E}
    (hf : ContinuousOn f (Set.Icc 0 s)) (hg : ContinuousOn g (Set.Icc 0 s))
    (hderiv : ∀ w ∈ Set.Ioo 0 s, HasFractalDerivAt σ f (g w) w) :
    ffmlIntegral 1 σ 0 g s = f s - f 0 := by
  rw [ffmlIntegral_one_left]
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · simp
  · have hσ_inv : 0 < σ⁻¹ := inv_pos.mpr hσ
    let B : ℝ := s ^ σ
    have hB_pos : 0 < B := Real.rpow_pos_of_pos hs_pos σ
    let u : ℝ → E := fun τ ↦ f (τ ^ σ⁻¹)
    let g' : ℝ → E := fun τ ↦ g (τ ^ σ⁻¹)
    have hmap_Icc : ∀ τ ∈ Set.Icc 0 B, τ ^ σ⁻¹ ∈ Set.Icc 0 s := fun τ hτ ↦
      ⟨Real.rpow_nonneg hτ.1 _,
        (Real.rpow_le_rpow hτ.1 hτ.2 hσ_inv.le).trans_eq (Real.rpow_rpow_inv hs hσ.ne')⟩
    have hrpow_cont : ContinuousOn (fun τ : ℝ ↦ τ ^ σ⁻¹) (Set.Icc 0 B) :=
      continuousOn_id.rpow_const fun _ _ ↦ Or.inr hσ_inv.le
    have hu_cont : ContinuousOn u (Set.Icc 0 B) := hf.comp hrpow_cont hmap_Icc
    have hg'_cont : ContinuousOn g' (Set.Icc 0 B) := hg.comp hrpow_cont hmap_Icc
    have hu_deriv : ∀ τ ∈ Set.Ioo 0 B, HasDerivAt u (g' τ) τ := by
      intro τ hτ
      let w : ℝ := τ ^ σ⁻¹
      have hw_pos : 0 < w := Real.rpow_pos_of_pos hτ.1 _
      have hw_lt : w < s :=
        (Real.rpow_lt_rpow hτ.1.le hτ.2 hσ_inv).trans_eq (Real.rpow_rpow_inv hs hσ.ne')
      have hw_pow : w ^ σ = τ := Real.rpow_inv_rpow hτ.1.le hσ.ne'
      have hdw : HasDerivWithinAt u (g' τ) (Set.Ioi 0) (w ^ σ) := by
        simpa [u, g', w, hw_pow] using
          (hasFractalDerivAt_iff_hasDerivWithinAt hσ hw_pos.le).mp (hderiv w ⟨hw_pos, hw_lt⟩)
      rw [hw_pow] at hdw
      exact hdw.hasDerivAt (isOpen_Ioi.mem_nhds hτ.1)
    have hftc : ∫ τ in (0 : ℝ)..B, g' τ = u B - u 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hB_pos.le hu_cont hu_deriv
        (hg'_cont.intervalIntegrable_of_Icc hB_pos.le)
    have huB : u B = f s := by simp [u, B, Real.rpow_rpow_inv hs hσ.ne']
    have hu0 : u 0 = f 0 := by simp [u, Real.zero_rpow hσ_inv.ne']
    have hchg := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg
      (a := (0 : ℝ)) (b := s) (f := fun w ↦ w ^ σ) (f' := fun w ↦ σ * w ^ (σ - 1)) (g := g')
      (by rw [Set.uIcc_of_le hs]; exact continuousOn_id.rpow_const fun _ _ ↦ Or.inr hσ.le)
      (fun w hw ↦ by
        rw [min_eq_left hs, max_eq_right hs] at hw
        exact Real.hasDerivAt_rpow_const (Or.inl hw.1.ne'))
      (fun w hw ↦ by
        rw [min_eq_left hs, max_eq_right hs] at hw
        exact mul_nonneg hσ.le (Real.rpow_nonneg hw.1.le _))
    rw [Real.zero_rpow hσ.ne'] at hchg
    change (∫ w in (0 : ℝ)..s, (σ * w ^ (σ - 1)) • g ((w ^ σ) ^ σ⁻¹)) =
        ∫ τ in (0 : ℝ)..B, g' τ at hchg
    have heq : (∫ w in (0 : ℝ)..s, (σ * w ^ (σ - 1)) • g ((w ^ σ) ^ σ⁻¹)) =
        σ • ∫ w in (0 : ℝ)..s, (w ^ (σ - 1)) • g w := by
      rw [← intervalIntegral.integral_smul]
      refine intervalIntegral.integral_congr fun w hw ↦ ?_
      rw [Set.uIcc_of_le hs] at hw
      rw [Real.rpow_rpow_inv hw.1 hσ.ne', smul_smul]
    rw [← heq, hchg, hftc, huB, hu0]

/-- Equivalence between the differential inequality `\eqref{eq61}` and the continuous residual
decomposition of `\label{Rem45}` at $\theta = 1$, $\sigma > 0$. -/
theorem rem45_one_left_iff (N : LakeNetwork) (c : ℝ → ℝ) {σ S : ℝ} (hS : 0 ≤ S)
    (hc : ContinuousOn c (Set.Icc 0 S)) (Lfn : ℝ → LakeState)
    (hLfn : ContinuousOn Lfn (Set.Icc 0 S))
    (hcontD : ∀ j : Fin 3, ContinuousOn (fun w ↦ ffmlDeriv 1 σ 0 (fun t ↦ Lfn t j) w)
      (Set.Icc 0 S))
    (hderiv : ∀ j : Fin 3, ∀ w ∈ Set.Ioo 0 S,
      HasFractalDerivAt σ (fun t ↦ Lfn t j) (ffmlDeriv 1 σ 0 (fun t ↦ Lfn t j) w) w)
    (r : Fin 3 → ℝ) :
    IsUHDiff N c 1 σ S Lfn r ↔
      ∃ z : LakePath S, (∀ j : Fin 3, ∀ s : Set.Icc (0 : ℝ) S, |z s j| < r j) ∧
        (∀ j : Fin 3, ∀ s : Set.Icc (0 : ℝ) S,
          ffmlDeriv 1 σ 0 (fun t ↦ Lfn t j) s.1 = N.rhs c s.1 (Lfn s.1) j + z s j) ∧
        (∀ j : Fin 3, ∀ w ∈ Set.Ioo 0 S,
          HasFractalDerivAt σ (fun t ↦ Lfn t j)
            (N.rhs c w (Lfn w) j + z (Set.projIcc 0 S hS w) j) w) := by
  constructor
  · intro hdiff
    exact exists_residual_path_of_bound N c hS hc Lfn hLfn hcontD hderiv (b := fun j _ ↦ r j)
      fun j s ↦ hdiff j s.1 s.2
  · rintro ⟨z, hz_bd, hz_eq, _⟩ j s hs
    rw [hz_eq j ⟨s, hs⟩, add_sub_cancel_left]
    exact hz_bd j ⟨s, hs⟩

/-- Equivalence between the weighted differential inequality `\eqref{eq62}` and the continuous
residual decomposition of `\label{Rem46}` at $\theta = 1$, $\sigma > 0$. -/
theorem rem46_one_left_iff (N : LakeNetwork) (c : ℝ → ℝ) {σ S : ℝ} (hS : 0 ≤ S)
    (hc : ContinuousOn c (Set.Icc 0 S)) (Lfn : ℝ → LakeState)
    (hLfn : ContinuousOn Lfn (Set.Icc 0 S))
    (hcontD : ∀ j : Fin 3, ContinuousOn (fun w ↦ ffmlDeriv 1 σ 0 (fun t ↦ Lfn t j) w)
      (Set.Icc 0 S))
    (hderiv : ∀ j : Fin 3, ∀ w ∈ Set.Ioo 0 S,
      HasFractalDerivAt σ (fun t ↦ Lfn t j) (ffmlDeriv 1 σ 0 (fun t ↦ Lfn t j) w) w)
    (ħ : Fin 3 → ScalarPath S) (r : Fin 3 → ℝ) :
    IsUHRDiff N c 1 σ S Lfn ħ r ↔
      ∃ z : LakePath S, (∀ j : Fin 3, ∀ s : Set.Icc (0 : ℝ) S, |z s j| < r j * ħ j s) ∧
        (∀ j : Fin 3, ∀ s : Set.Icc (0 : ℝ) S,
          ffmlDeriv 1 σ 0 (fun t ↦ Lfn t j) s.1 = N.rhs c s.1 (Lfn s.1) j + z s j) ∧
        (∀ j : Fin 3, ∀ w ∈ Set.Ioo 0 S,
          HasFractalDerivAt σ (fun t ↦ Lfn t j)
            (N.rhs c w (Lfn w) j + z (Set.projIcc 0 S hS w) j) w) := by
  constructor
  · intro hdiff
    exact exists_residual_path_of_bound N c hS hc Lfn hLfn hcontD hderiv
      (b := fun j s ↦ r j * ħ j s) fun j s ↦ hdiff j s
  · rintro ⟨z, hz_bd, hz_eq, _⟩ j s
    rw [hz_eq j s, add_sub_cancel_left]
    exact hz_bd j s

private lemma isUHIntegral_of_diff_bridge (N : LakeNetwork) (c : ℝ → ℝ) {σ S : ℝ} (hS : 0 ≤ S)
    (hσ0 : 0 < σ) (hc : ContinuousOn c (Set.Icc 0 S)) (K₀ : LakeState)
    (Lfn : ℝ → LakeState) (hLfn : ContinuousOn Lfn (Set.Icc 0 S)) (hL0 : Lfn 0 = K₀)
    (z : LakePath S)
    (hderiv : ∀ j : Fin 3, ∀ w ∈ Set.Ioo 0 S,
      HasFractalDerivAt σ (fun t ↦ Lfn t j)
        (N.rhs c w (Lfn w) j + z (Set.projIcc 0 S hS w) j) w) :
    ∀ s : Set.Icc (0 : ℝ) S,
      toLakePath Lfn hLfn s = K₀ + ffmlIntegral 1 σ 0
        (fun w ↦ N.rhs c w (toLakePath Lfn hLfn (Set.projIcc 0 S hS w)) +
          z (Set.projIcc 0 S hS w)) s.1 := by
  intro s
  let Lstar : LakePath S := toLakePath Lfn hLfn
  have hsum_cont : ContinuousOn (fun w ↦ N.rhs c w (Lstar (Set.projIcc 0 S hS w)) +
      z (Set.projIcc 0 S hS w)) (Set.Icc 0 s.1) :=
    ((N.continuousOn_rhs_comp hS hc Lstar).add
      (z.continuous.comp continuous_projIcc).continuousOn).mono (Set.Icc_subset_Icc_right s.2.2)
  have hint_full := intervalIntegrable_ffml zero_lt_one hσ0 s.2.1 hsum_cont
  ext j
  rw [PiLp.add_apply, toLakePath_apply, ffmlIntegral_apply hint_full]
  have hcont_f : ContinuousOn (fun t : ℝ ↦ Lfn t j) (Set.Icc 0 s.1) :=
    (continuous_evalLake j).comp_continuousOn (hLfn.mono (Set.Icc_subset_Icc_right s.2.2))
  have hcont_g : ContinuousOn
      (fun w ↦ N.rhs c w (Lstar (Set.projIcc 0 S hS w)) j + z (Set.projIcc 0 S hS w) j)
      (Set.Icc 0 s.1) :=
    (continuous_evalLake j).comp_continuousOn hsum_cont
  have hder_s : ∀ w ∈ Set.Ioo 0 s.1, HasFractalDerivAt σ (fun t ↦ Lfn t j)
      (N.rhs c w (Lstar (Set.projIcc 0 S hS w)) j + z (Set.projIcc 0 S hS w) j) w := by
    intro w hw
    have hwS : w ∈ Set.Icc 0 S := ⟨hw.1.le, hw.2.le.trans s.2.2⟩
    simpa [Lstar, Set.projIcc_of_mem hS hwS] using hderiv j w ⟨hw.1, hw.2.trans_le s.2.2⟩
  have hftc := ffmlIntegral_one_left_eq_sub_of_hasFractalDerivAt hσ0 s.2.1 hcont_f hcont_g hder_s
  simp only [PiLp.add_apply]
  rw [hftc, hL0]
  ring

/-- Differential-to-integral implication for Ulam–Hyers perturbations at $\theta = 1$,
$\sigma > 0$: if `Lfn` satisfies `\eqref{eq61}` (`IsUHDiff`), `Lfn 0 = K₀`, and has continuous
interior fractal derivative, then `toLakePath Lfn hLfn` satisfies `IsUHIntegral`. -/
theorem isUHIntegral_of_hasFractalDerivAt (N : LakeNetwork) (c : ℝ → ℝ) {σ S : ℝ} (hS : 0 ≤ S)
    (hσ0 : 0 < σ) (hc : ContinuousOn c (Set.Icc 0 S)) (K₀ : LakeState)
    (Lfn : ℝ → LakeState) (hLfn : ContinuousOn Lfn (Set.Icc 0 S)) (hL0 : Lfn 0 = K₀)
    (hcontD : ∀ j : Fin 3, ContinuousOn (fun w ↦ ffmlDeriv 1 σ 0 (fun t ↦ Lfn t j) w)
      (Set.Icc 0 S))
    (hderiv : ∀ j : Fin 3, ∀ w ∈ Set.Ioo 0 S,
      HasFractalDerivAt σ (fun t ↦ Lfn t j) (ffmlDeriv 1 σ 0 (fun t ↦ Lfn t j) w) w)
    {r : Fin 3 → ℝ} (hdiff : IsUHDiff N c 1 σ S Lfn r) :
    IsUHIntegral N c 1 σ S hS K₀ (toLakePath Lfn hLfn) r := by
  obtain ⟨z, hz_bd, _, hz_deriv⟩ :=
    (rem45_one_left_iff N c hS hc Lfn hLfn hcontD hderiv r).mp hdiff
  exact ⟨z, hz_bd, isUHIntegral_of_diff_bridge N c hS hσ0 hc K₀ Lfn hLfn hL0 z hz_deriv⟩

/-- Differential-to-integral implication for weighted Ulam–Hyers–Rassias perturbations at
$\theta = 1$, $\sigma > 0$: if `Lfn` satisfies `\eqref{eq62}` (`IsUHRDiff`), `Lfn 0 = K₀`, and has
continuous interior fractal derivative, then `toLakePath Lfn hLfn` satisfies `IsUHRIntegral`. -/
theorem isUHRIntegral_of_hasFractalDerivAt (N : LakeNetwork) (c : ℝ → ℝ) {σ S : ℝ} (hS : 0 ≤ S)
    (hσ0 : 0 < σ) (hc : ContinuousOn c (Set.Icc 0 S)) (K₀ : LakeState)
    (Lfn : ℝ → LakeState) (hLfn : ContinuousOn Lfn (Set.Icc 0 S)) (hL0 : Lfn 0 = K₀)
    (hcontD : ∀ j : Fin 3, ContinuousOn (fun w ↦ ffmlDeriv 1 σ 0 (fun t ↦ Lfn t j) w)
      (Set.Icc 0 S))
    (hderiv : ∀ j : Fin 3, ∀ w ∈ Set.Ioo 0 S,
      HasFractalDerivAt σ (fun t ↦ Lfn t j) (ffmlDeriv 1 σ 0 (fun t ↦ Lfn t j) w) w)
    (ħ : Fin 3 → ScalarPath S) {r : Fin 3 → ℝ} (hdiff : IsUHRDiff N c 1 σ S Lfn ħ r) :
    IsUHRIntegral N c 1 σ S hS K₀ (toLakePath Lfn hLfn) ħ r := by
  obtain ⟨z, hz_bd, _, hz_deriv⟩ :=
    (rem46_one_left_iff N c hS hc Lfn hLfn hcontD hderiv ħ r).mp hdiff
  exact ⟨z, hz_bd, isUHIntegral_of_diff_bridge N c hS hσ0 hc K₀ Lfn hLfn hL0 z hz_deriv⟩

end DifferentialBridge

/-! ### Counterexamples to Literal Section 5 Statements -/

section Counterexamples

private lemma biazar_flow₂₁ : biazarLakeNetwork.flow₂₁ = 18 := rfl
private lemma biazar_flow₃₁ : biazarLakeNetwork.flow₃₁ = 20 := rfl
private lemma biazar_flow₃₂ : biazarLakeNetwork.flow₃₂ = 18 := rfl
private lemma biazar_flow₁₃ : biazarLakeNetwork.flow₁₃ = 38 := rfl
private lemma biazar_vol₁ : biazarLakeNetwork.vol₁ = 2900 := rfl
private lemma biazar_vol₂ : biazarLakeNetwork.vol₂ = 850 := rfl
private lemma biazar_vol₃ : biazarLakeNetwork.vol₃ = 1180 := rfl

private lemma biazar_rhs_equil (s : ℝ) :
    biazarLakeNetwork.rhs (fun _ ↦ 0) s (lakeVec 2900 850 1180) = 0 := by
  ext i; fin_cases i <;>
    simp [LakeNetwork.rhs_def, LakeNetwork.rhs₁_def, LakeNetwork.rhs₂_def, LakeNetwork.rhs₃_def,
      biazar_flow₁₃, biazar_flow₂₁, biazar_flow₃₁, biazar_flow₃₂,
      biazar_vol₁, biazar_vol₂, biazar_vol₃] <;>
    norm_num

private lemma biazar_zero_fixedPoint :
    ffmlMap biazarLakeNetwork (fun _ ↦ 0) 1 1 1 zero_le_one zero_lt_one zero_lt_one
      (Or.inl rfl) continuousOn_const 0 0 = 0 := by
  ext s j
  have hrhs0 : ∀ w : ℝ, biazarLakeNetwork.rhs (fun _ ↦ 0) w 0 = 0 := fun w ↦ by
    ext i; fin_cases i <;>
      simp [LakeNetwork.rhs_def, LakeNetwork.rhs₁_def, LakeNetwork.rhs₂_def, LakeNetwork.rhs₃_def]
  simp [ffmlMap_apply, ffmlRaw_def, hrhs0]

private noncomputable def quadCounterFn (s : ℝ) : LakeState :=
  lakeVec (s ^ 2) 0 ((1180 / 38 : ℝ) * (2 * s + (38 / 2900 : ℝ) * s ^ 2))

private lemma continuous_quadCounterFn : Continuous quadCounterFn := by
  refine Continuous.lakeVec (continuous_pow 2) continuous_const ?_
  exact continuous_const.mul ((continuous_const.mul continuous_id).add
    (continuous_const.mul (continuous_pow 2)))

private lemma quadCounterFn_zero : quadCounterFn 0 = 0 := by
  ext i; fin_cases i <;> simp [quadCounterFn]

private lemma quadCounterFn_hasDeriv (s : ℝ) :
    HasDerivAt (fun t ↦ quadCounterFn t 0) (2 * s) s ∧
    HasDerivAt (fun t ↦ quadCounterFn t 1) 0 s ∧
    HasDerivAt (fun t ↦ quadCounterFn t 2)
      ((1180 / 38 : ℝ) * (2 + (38 / 2900 : ℝ) * (2 * s))) s := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [quadCounterFn] using hasDerivAt_pow 2 s
  · simpa [quadCounterFn] using hasDerivAt_const s (0 : ℝ)
  · have h1 := ((hasDerivAt_id s).const_mul (2 : ℝ)).add
      ((hasDerivAt_pow 2 s).const_mul (38 / 2900 : ℝ))
    simpa [quadCounterFn, mul_one] using h1.const_mul (1180 / 38 : ℝ)

private lemma quadCounterFn_ffmlDeriv_eq {s : ℝ} (hs : 0 ≤ s) :
    ffmlDeriv 1 1 0 (fun t ↦ quadCounterFn t 0) s = 2 * s ∧
    ffmlDeriv 1 1 0 (fun t ↦ quadCounterFn t 1) s = 0 ∧
    ffmlDeriv 1 1 0 (fun t ↦ quadCounterFn t 2) s =
      (1180 / 38 : ℝ) * (2 + (38 / 2900 : ℝ) * (2 * s)) := by
  have hd := quadCounterFn_hasDeriv s
  have huniq : UniqueDiffWithinAt ℝ (Set.Ioi 0) s := by
    rcases eq_or_lt_of_le hs with rfl | hpos
    · exact uniqueDiffWithinAt_Ioi 0
    · exact uniqueDiffOn_Ioi 0 s hpos
  have hstep : ∀ {g : ℝ → ℝ} {d : ℝ}, HasDerivAt g d s → ffmlDeriv 1 1 0 g s = d := by
    intro g d hg
    rw [ffmlDeriv_one, fractalDeriv_def]
    simp only [hs, ↓reduceIte, Real.rpow_one, inv_one]
    exact hg.hasDerivWithinAt.derivWithin huniq
  exact ⟨hstep hd.1, hstep hd.2.1, hstep hd.2.2⟩

private lemma quadCounterFn_contD (j : Fin 3) :
    ContinuousOn (fun w ↦ ffmlDeriv 1 1 0 (fun t ↦ quadCounterFn t j) w) (Set.Icc 0 1) := by
  have heq : Set.EqOn (fun w ↦ ffmlDeriv 1 1 0 (fun t ↦ quadCounterFn t j) w)
      (match j with
        | 0 => fun w ↦ 2 * w | 1 => fun _ ↦ 0
        | 2 => fun w ↦ (1180 / 38 : ℝ) * (2 + (38 / 2900 : ℝ) * (2 * w))) (Set.Icc 0 1) := by
    intro w hw; have hff := quadCounterFn_ffmlDeriv_eq hw.1; fin_cases j <;> simp [hff]
  refine ContinuousOn.congr ?_ heq
  fin_cases j
  · exact (continuous_const.mul continuous_id).continuousOn
  · exact continuousOn_const
  · exact (continuous_const.mul (continuous_const.add
      (continuous_const.mul (continuous_const.mul continuous_id)))).continuousOn

private lemma quadCounterFn_hasFractalDeriv (j : Fin 3) (w : ℝ) (hw : w ∈ Set.Ioo (0 : ℝ) 1) :
    HasFractalDerivAt 1 (fun t ↦ quadCounterFn t j)
      (ffmlDeriv 1 1 0 (fun t ↦ quadCounterFn t j) w) w := by
  have hff := quadCounterFn_ffmlDeriv_eq hw.1.le
  have hqd := quadCounterFn_hasDeriv w
  fin_cases j
  · simpa [hff.1] using HasDerivAt.hasFractalDerivAt zero_lt_one hw.1 hqd.1
  · simpa [hff.2.1] using HasDerivAt.hasFractalDerivAt zero_lt_one hw.1 hqd.2.1
  · simpa [hff.2.2] using HasDerivAt.hasFractalDerivAt zero_lt_one hw.1 hqd.2.2

private lemma quadCounterFn_rhs {s : ℝ} :
    biazarLakeNetwork.rhs (fun _ ↦ 0) s (quadCounterFn s) 0 = 2 * s ∧
    biazarLakeNetwork.rhs (fun _ ↦ 0) s (quadCounterFn s) 1 = (18 / 2900 : ℝ) * s ^ 2 ∧
    biazarLakeNetwork.rhs (fun _ ↦ 0) s (quadCounterFn s) 2 =
      -((18 / 2900 : ℝ) * s ^ 2) - 2 * s := by
  refine ⟨?_, ?_, ?_⟩
  · simp [quadCounterFn, LakeNetwork.rhs_def, LakeNetwork.rhs₁_def, biazar_flow₁₃, biazar_flow₂₁,
      biazar_flow₃₁, biazar_vol₁, biazar_vol₃]; ring
  · simp [quadCounterFn, LakeNetwork.rhs_def, LakeNetwork.rhs₂_def, biazar_flow₂₁, biazar_flow₃₂,
      biazar_vol₁, biazar_vol₂]
  · simp [quadCounterFn, LakeNetwork.rhs_def, LakeNetwork.rhs₃_def, biazar_flow₁₃, biazar_flow₃₁,
      biazar_flow₃₂, biazar_vol₁, biazar_vol₂, biazar_vol₃]; ring

private lemma quadCounterFn_isUHDiff {r : Fin 3 → ℝ} (hr0 : 0 < r 0) (hr1 : r 1 = 100)
    (hr2 : r 2 = 100) : IsUHDiff biazarLakeNetwork (fun _ ↦ 0) 1 1 1 quadCounterFn r := by
  intro j s hs
  obtain ⟨hd0, hd1, hd2⟩ := quadCounterFn_ffmlDeriv_eq hs.1
  obtain ⟨hq0, hq1, hq2⟩ := quadCounterFn_rhs (s := s)
  have hs0 : 0 ≤ s := hs.1
  have hs1 : s ≤ 1 := hs.2
  have hs_sq : 0 ≤ s ^ 2 := sq_nonneg s
  have hs_sq1 : s ^ 2 ≤ 1 := by nlinarith
  rcases show j = 0 ∨ j = 1 ∨ j = 2 from by fin_cases j <;> simp with rfl | rfl | rfl
  · rw [hd0, hq0, sub_self, abs_zero]; exact hr0
  · rw [hd1, hq1, hr1, zero_sub, abs_neg, abs_of_nonneg (by positivity)]; linarith
  · rw [hd2, hq2, hr2, abs_lt]; constructor <;> linarith

private lemma biazar_equil_isUHDiff {r : Fin 3 → ℝ} (hr : ∀ j, 0 < r j) :
    IsUHDiff biazarLakeNetwork (fun _ ↦ 0) 1 1 1 (fun _ ↦ lakeVec 2900 850 1180) r := by
  intro j s _
  have hd : ffmlDeriv 1 1 0 (fun _ : ℝ ↦ lakeVec 2900 850 1180 j) s = 0 := by
    simp [ffmlDeriv_one]
  rw [hd, biazar_rhs_equil, PiLp.zero_apply, sub_zero, abs_zero]
  exact hr j

private lemma biazar_equil_integral_zero :
    (0 + ffmlIntegral 1 1 0 (fun w ↦ biazarLakeNetwork.rhs (fun _ ↦ 0) w
      (toLakePath (fun _ ↦ lakeVec 2900 850 1180) continuousOn_const
        (Set.projIcc 0 1 zero_le_one w)) 0) 1) = 0 := by
  have hrhs0 : ∀ w : ℝ, biazarLakeNetwork.rhs (fun _ ↦ 0) w
      (toLakePath (fun _ ↦ lakeVec 2900 850 1180) continuousOn_const
        (Set.projIcc 0 1 zero_le_one w)) 0 = 0 := fun w ↦ by
    rw [toLakePath_apply, biazar_rhs_equil]; rfl
  simp only [hrhs0, ffmlIntegral_one_one, intervalIntegral.integral_zero, add_zero]

/-- Counterexample refuting literal `\label{lem57}` without initial-value agreement: on
`biazarLakeNetwork` with $\theta = \sigma = 1$, $S = 1$, $K_0 = 0$, $c \equiv 0$, and
$r = (1, 1, 1)$, the constant equilibrium $L^*(s) \equiv (2900, 850, 1180)^T$ satisfies
`\eqref{eq61}` everywhere on $[0, 1]$, yet fails `\eqref{eq53}` at $s = 1$. -/
theorem not_lem57_literal :
    let Lfn : ℝ → LakeState := fun _ ↦ lakeVec 2900 850 1180
    let Lstar : LakePath 1 := toLakePath Lfn continuousOn_const
    IsUHDiff biazarLakeNetwork (fun _ ↦ 0) 1 1 1 Lfn (fun _ ↦ 1) ∧
      ffmlCoeff 1 1 1 * 1 <
        |Lfn 1 0 - (0 + ffmlIntegral 1 1 0
          (fun w ↦ biazarLakeNetwork.rhs (fun _ ↦ 0) w
            (Lstar (Set.projIcc 0 1 zero_le_one w)) 0) 1)| := by
  refine ⟨biazar_equil_isUHDiff fun _ ↦ zero_lt_one, ?_⟩
  rw [biazar_equil_integral_zero, sub_zero, lakeVec_zero, ffmlCoeff_one_one]
  norm_num

/-- Counterexample refuting literal `\label{lem58}` without initial-value agreement: on
`biazarLakeNetwork` with $\theta = \sigma = 1$, $S = 1$, $K_0 = 0$, $c \equiv 0$, $\hbar_j(s) = 1 +
s$, and $\Delta_j = 2$, `(C2)` holds and the constant equilibrium $(2900, 850, 1180)^T$ satisfies
`\eqref{eq62}` with $r = (1, 1, 1)$, yet fails `\eqref{eq57}` at $s = 1$. -/
theorem not_lem58_literal :
    let Lfn : ℝ → LakeState := fun _ ↦ lakeVec 2900 850 1180
    let Lstar : LakePath 1 := toLakePath Lfn continuousOn_const
    let ħ : Fin 3 → ScalarPath 1 := fun _ ↦ oneAddPath 1
    HasUHRWeightCond 1 1 1 zero_le_one (oneAddPath 1) (ffmlCoeff 1 1 1 + 1) ∧
      IsUHRDiff biazarLakeNetwork (fun _ ↦ 0) 1 1 1 Lfn ħ (fun _ ↦ 1) ∧
      1 * (ffmlCoeff 1 1 1 + 1) * oneAddPath 1 ⟨1, ⟨zero_le_one, le_rfl⟩⟩ <
        |Lfn 1 0 - (0 + ffmlIntegral 1 1 0
          (fun w ↦ biazarLakeNetwork.rhs (fun _ ↦ 0) w
            (Lstar (Set.projIcc 0 1 zero_le_one w)) 0) 1)| := by
  refine ⟨hasUHRWeightCond_oneAddPath zero_le_one zero_lt_one le_rfl zero_lt_one (Or.inl rfl),
    fun j s ↦ ?_, ?_⟩
  · have h := biazar_equil_isUHDiff (fun _ ↦ zero_lt_one) j s.1 s.2
    simp only [oneAddPath_apply, one_mul]
    linarith [h, s.2.1]
  · rw [biazar_equil_integral_zero, sub_zero, lakeVec_zero, ffmlCoeff_one_one, oneAddPath_apply]
    norm_num

/-- Counterexample refuting literal `\label{thm47}` (`IsUHStableLit`) when initial-value agreement
is omitted: on `biazarLakeNetwork` with $\theta = \sigma = 1$, $S = 1$, $c \equiv 0$, $K_0 = 0$,
all contraction conditions $\Lambda(1, 1, 1)\alpha_j < 1$ hold, yet `IsUHStableLit` fails. -/
theorem not_thm47_literal :
    (∀ j : Fin 3, ffmlCoeff 1 1 1 * biazarLakeNetwork.lip j < 1) ∧
      ¬ IsUHStableLit biazarLakeNetwork (fun _ ↦ 0) 1 1 1 zero_le_one zero_lt_one zero_lt_one
        (Or.inl rfl) continuousOn_const 0 := by
  constructor
  · intro j
    rw [ffmlCoeff_one_one, one_mul]
    fin_cases j <;> simp [LakeNetwork.lip_zero, LakeNetwork.lip_one, LakeNetwork.lip_two] <;>
      norm_num
  · rintro ⟨a, ha_pos, hstab⟩
    let Lfn : ℝ → LakeState := fun _ ↦ lakeVec 2900 850 1180
    let r : Fin 3 → ℝ := fun _ ↦ 1 / (a 0 + 1)
    have hr_pos : ∀ j, 0 < r j := fun _ ↦ div_pos one_pos (by linarith [ha_pos 0])
    obtain ⟨L, hL_fix, hL_bd⟩ :=
      hstab r hr_pos Lfn continuousOn_const (biazar_equil_isUHDiff hr_pos)
    have hL0 : L = 0 := fixedPoint_ffmlMap_one_left_unique biazarLakeNetwork (fun _ ↦ 0)
      zero_le_one zero_lt_one continuousOn_const 0 hL_fix biazar_zero_fixedPoint
    have h1 := hL_bd 0 ⟨1, ⟨zero_le_one, le_rfl⟩⟩
    rw [hL0] at h1
    simp only [Lfn, lakeVec_zero, ContinuousMap.zero_apply, PiLp.zero_apply, sub_zero,
      abs_of_pos (by norm_num : (0 : ℝ) < 2900)] at h1
    have har : a 0 * r 0 < 1 := by
      dsimp only [r]; rw [mul_div_assoc', div_lt_one (by linarith [ha_pos 0])]; linarith
    linarith

/-- Counterexample refuting componentwise UH stability (`\label{thm47}`) even with initial-value
agreement $L^*(0) = K_0 = 0$ and `IsUHIntegral` on `biazarLakeNetwork` ($\theta = \sigma = 1$,
$S = 1$, $c \equiv 0$): no componentwise constant $a_0 > 0$ satisfies
$|L_1^*(s) - L_1(s)| \le a_0 r_0$ across all valid perturbations. -/
theorem not_thm47_componentwise_of_init_eq :
    (∀ j : Fin 3, ffmlCoeff 1 1 1 * biazarLakeNetwork.lip j < 1) ∧
      ¬ ∃ a : Fin 3 → ℝ, (∀ j, 0 < a j) ∧
        ∀ r : Fin 3 → ℝ, (∀ j, 0 < r j) →
          ∀ (Lfn : ℝ → LakeState) (hLfn : ContinuousOn Lfn (Set.Icc 0 1)),
            Lfn 0 = 0 → IsUHDiff biazarLakeNetwork (fun _ ↦ 0) 1 1 1 Lfn r →
            IsUHIntegral biazarLakeNetwork (fun _ ↦ 0) 1 1 1 zero_le_one 0
              (toLakePath Lfn hLfn) r →
            ∃ L : LakePath 1, ffmlMap biazarLakeNetwork (fun _ ↦ 0) 1 1 1 zero_le_one zero_lt_one
              zero_lt_one (Or.inl rfl) continuousOn_const 0 L = L ∧
              ∀ j : Fin 3, ∀ s : Set.Icc (0 : ℝ) 1, |Lfn s.1 j - L s j| ≤ a j * r j := by
  refine ⟨not_thm47_literal.1, ?_⟩
  rintro ⟨a, ha_pos, hstab⟩
  let r₀ : ℝ := 1 / (2 * (a 0 + 1))
  let r : Fin 3 → ℝ := fun j ↦ match j with | 0 => r₀ | 1 => 100 | 2 => 100
  have hr₀ : 0 < r 0 := div_pos one_pos (by linarith [ha_pos 0])
  have hr_pos : ∀ j, 0 < r j := fun j ↦ by fin_cases j <;> [exact hr₀; norm_num [r]; norm_num [r]]
  have hdiff : IsUHDiff biazarLakeNetwork (fun _ ↦ 0) 1 1 1 quadCounterFn r :=
    quadCounterFn_isUHDiff hr₀ rfl rfl
  have hint := isUHIntegral_of_hasFractalDerivAt biazarLakeNetwork (fun _ ↦ 0) zero_le_one
    zero_lt_one continuousOn_const 0 quadCounterFn continuous_quadCounterFn.continuousOn
    quadCounterFn_zero quadCounterFn_contD quadCounterFn_hasFractalDeriv hdiff
  obtain ⟨L, hL_fix, hL_bd⟩ := hstab r hr_pos quadCounterFn continuous_quadCounterFn.continuousOn
    quadCounterFn_zero hdiff hint
  have hL0 : L = 0 := fixedPoint_ffmlMap_one_left_unique biazarLakeNetwork (fun _ ↦ 0)
    zero_le_one zero_lt_one continuousOn_const 0 hL_fix biazar_zero_fixedPoint
  have h1 := hL_bd 0 ⟨1, ⟨zero_le_one, le_rfl⟩⟩
  rw [hL0] at h1
  simp only [quadCounterFn, lakeVec_zero, one_pow, ContinuousMap.zero_apply, PiLp.zero_apply,
    sub_zero, abs_one] at h1
  have har : a 0 * r 0 < 1 := by
    change a 0 * r₀ < 1; dsimp only [r₀]
    rw [mul_one_div, div_lt_one (by linarith [ha_pos 0])]; linarith [ha_pos 0]
  linarith

/-- Counterexample refuting componentwise UHR stability (`\label{thm48}`) even with initial-value
agreement $L^*(0) = K_0 = 0$, `(C2)` on $\hbar_j(s) = 1 + s$, and `IsUHRIntegral` on
`biazarLakeNetwork` ($\theta = \sigma = 1$, $S = 1$, $c \equiv 0$). -/
theorem not_thm48_componentwise_of_init_eq :
    let ħ : Fin 3 → ScalarPath 1 := fun _ ↦ oneAddPath 1
    (∀ j : Fin 3, HasUHRWeightCond 1 1 1 zero_le_one (ħ j) (ffmlCoeff 1 1 1 + 1)) ∧
      ¬ ∃ a : Fin 3 → ℝ, (∀ j, 0 < a j) ∧
        ∀ r : Fin 3 → ℝ, (∀ j, 0 < r j) →
          ∀ (Lfn : ℝ → LakeState) (hLfn : ContinuousOn Lfn (Set.Icc 0 1)),
            Lfn 0 = 0 → IsUHRDiff biazarLakeNetwork (fun _ ↦ 0) 1 1 1 Lfn ħ r →
            IsUHRIntegral biazarLakeNetwork (fun _ ↦ 0) 1 1 1 zero_le_one 0
              (toLakePath Lfn hLfn) ħ r →
            ∃ L : LakePath 1, ffmlMap biazarLakeNetwork (fun _ ↦ 0) 1 1 1 zero_le_one zero_lt_one
              zero_lt_one (Or.inl rfl) continuousOn_const 0 L = L ∧
              ∀ j : Fin 3, ∀ s : Set.Icc (0 : ℝ) 1,
                |Lfn s.1 j - L s j| ≤ r j * a j * ħ j s := by
  refine ⟨fun _ ↦
    hasUHRWeightCond_oneAddPath zero_le_one zero_lt_one le_rfl zero_lt_one (Or.inl rfl), ?_⟩
  rintro ⟨a, ha_pos, hstab⟩
  let r₀ : ℝ := 1 / (4 * (a 0 + 1))
  let r : Fin 3 → ℝ := fun j ↦ match j with | 0 => r₀ | 1 => 100 | 2 => 100
  have hr₀ : 0 < r 0 := div_pos one_pos (by linarith [ha_pos 0])
  have hr_pos : ∀ j, 0 < r j := fun j ↦ by fin_cases j <;> [exact hr₀; norm_num [r]; norm_num [r]]
  have hdiff : IsUHRDiff biazarLakeNetwork (fun _ ↦ 0) 1 1 1 quadCounterFn
      (fun _ ↦ oneAddPath 1) r := fun j s ↦
    (quadCounterFn_isUHDiff hr₀ rfl rfl j s.1 s.2).trans_le
      (le_mul_of_one_le_right (hr_pos j).le (by simp [oneAddPath_apply, s.2.1]))
  have hint := isUHRIntegral_of_hasFractalDerivAt biazarLakeNetwork (fun _ ↦ 0) zero_le_one
    zero_lt_one continuousOn_const 0 quadCounterFn continuous_quadCounterFn.continuousOn
    quadCounterFn_zero quadCounterFn_contD quadCounterFn_hasFractalDeriv (fun _ ↦ oneAddPath 1)
    hdiff
  obtain ⟨L, hL_fix, hL_bd⟩ := hstab r hr_pos quadCounterFn continuous_quadCounterFn.continuousOn
    quadCounterFn_zero hdiff hint
  have hL0 : L = 0 := fixedPoint_ffmlMap_one_left_unique biazarLakeNetwork (fun _ ↦ 0)
    zero_le_one zero_lt_one continuousOn_const 0 hL_fix biazar_zero_fixedPoint
  have h1 := hL_bd 0 ⟨1, ⟨zero_le_one, le_rfl⟩⟩
  rw [hL0] at h1
  simp only [quadCounterFn, lakeVec_zero, one_pow, ContinuousMap.zero_apply, PiLp.zero_apply,
    sub_zero, abs_one, oneAddPath_apply] at h1
  have har : r 0 * a 0 * (1 + 1) < 1 := by
    change r₀ * a 0 * (1 + 1) < 1; dsimp only [r₀]
    have hpos : 0 < 4 * (a 0 + 1) := by linarith [ha_pos 0]
    calc 1 / (4 * (a 0 + 1)) * a 0 * (1 + 1) = (2 * a 0) / (4 * (a 0 + 1)) := by ring
      _ < 1 := (div_lt_one hpos).mpr (by linarith [ha_pos 0])
  linarith

end Counterexamples

/-! ### Repaired Lemmas `\label{lem57}` and `\label{lem58}` -/

section ResidualLemmas

private lemma comp_sub_ffmlMap_eq_ffmlIntegral (N : LakeNetwork) (c : ℝ → ℝ) {θ σ S : ℝ}
    (hS : 0 ≤ S) (hθ0 : 0 < θ) (hσ0 : 0 < σ) (hreg : θ = 1 ∨ σ = 1)
    (hc : ContinuousOn c (Set.Icc 0 S)) (K₀ : LakeState) (Lstar z : LakePath S)
    (hz_eq : ∀ s : Set.Icc (0 : ℝ) S, Lstar s = K₀ + ffmlIntegral θ σ 0
      (fun w ↦ N.rhs c w (Lstar (Set.projIcc 0 S hS w)) + z (Set.projIcc 0 S hS w)) s.1)
    (j : Fin 3) (s : Set.Icc (0 : ℝ) S) :
    Lstar s j - ffmlMap N c θ σ S hS hθ0 hσ0 hreg hc K₀ Lstar s j =
      ffmlIntegral θ σ 0 (fun w ↦ z (Set.projIcc 0 S hS w) j) s.1 := by
  have hQ_cont : ContinuousOn (fun w ↦ N.rhs c w (Lstar (Set.projIcc 0 S hS w))) (Set.Icc 0 s.1) :=
    (N.continuousOn_rhs_comp hS hc Lstar).mono (Set.Icc_subset_Icc_right s.2.2)
  have hz_cont : ContinuousOn (fun w ↦ z (Set.projIcc 0 S hS w)) (Set.Icc 0 s.1) :=
    ((z.continuous.comp continuous_projIcc).continuousOn).mono (Set.Icc_subset_Icc_right s.2.2)
  have hadd_cont : ContinuousOn
      (fun w ↦ N.rhs c w (Lstar (Set.projIcc 0 S hS w)) + z (Set.projIcc 0 S hS w))
      (Set.Icc 0 s.1) := hQ_cont.add hz_cont
  have hadd_j_cont : ContinuousOn
      (fun w ↦ N.rhs c w (Lstar (Set.projIcc 0 S hS w)) j + z (Set.projIcc 0 S hS w) j)
      (Set.Icc 0 s.1) := (continuous_evalLake j).comp_continuousOn hadd_cont
  have hQ_j_cont : ContinuousOn (fun w ↦ N.rhs c w (Lstar (Set.projIcc 0 S hS w)) j)
      (Set.Icc 0 s.1) := (continuous_evalLake j).comp_continuousOn hQ_cont
  have hQ_int := intervalIntegrable_ffml hθ0 hσ0 s.2.1 hQ_cont
  have hadd_int := intervalIntegrable_ffml hθ0 hσ0 s.2.1 hadd_cont
  have hadd_j_int := intervalIntegrable_ffml hθ0 hσ0 s.2.1 hadd_j_cont
  have hQ_j_int := intervalIntegrable_ffml hθ0 hσ0 s.2.1 hQ_j_cont
  rw [hz_eq s, ffmlMap_apply, ffmlRaw_def, PiLp.add_apply, PiLp.add_apply,
    add_sub_add_left_eq_sub, ffmlIntegral_apply hadd_int, ffmlIntegral_apply hQ_int]
  simp only [PiLp.add_apply]
  rw [← ffmlIntegral_sub hadd_j_int hQ_j_int]
  congr 1; ext w; dsimp; ring

/-- Repaired `\label{lem57}` (componentwise form): if `Lstar` satisfies `IsUHIntegral` with
tolerances `r`, then each coordinate $j \in \{0, 1, 2\}$ satisfies
$|L_j^*(s) - F_j(L^*)(s)| \le \Lambda(\theta, \sigma, S) r_j$. -/
theorem abs_comp_sub_ffmlMap_le_of_isUHIntegral (N : LakeNetwork) (c : ℝ → ℝ) {θ σ S : ℝ}
    (hS : 0 ≤ S) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hσ0 : 0 < σ) (hreg : θ = 1 ∨ σ = 1)
    (hc : ContinuousOn c (Set.Icc 0 S)) (K₀ : LakeState) (Lstar : LakePath S)
    {r : Fin 3 → ℝ} (hr : ∀ j, 0 < r j) (hUH : IsUHIntegral N c θ σ S hS K₀ Lstar r)
    (j : Fin 3) (s : Set.Icc (0 : ℝ) S) :
    |Lstar s j - ffmlMap N c θ σ S hS hθ0 hσ0 hreg hc K₀ Lstar s j| ≤
      ffmlCoeff θ σ S * r j := by
  obtain ⟨z, hz_bd, hz_eq⟩ := hUH
  rw [comp_sub_ffmlMap_eq_ffmlIntegral N c hS hθ0 hσ0 hreg hc K₀ Lstar z hz_eq j s,
    ← Real.norm_eq_abs]
  refine norm_ffmlIntegral_le_ffmlCoeff hθ0 hθ1 hσ0 hreg s.2.1 s.2.2 (hr j).le ?_
  intro w hw
  have hwS : w ∈ Set.Icc 0 S := ⟨hw.1, hw.2.trans s.2.2⟩
  rw [Set.projIcc_of_mem hS hwS, Real.norm_eq_abs]
  exact (hz_bd j ⟨w, hwS⟩).le

/-- Repaired `\label{lem57}` (coupled $\ell^1$-norm form): if `Lstar` satisfies `IsUHIntegral`
with tolerances `r`, then $\|L^* - F(L^*)\|_{\mathbb{X}} \le \Lambda(\theta, \sigma, S)
(r_1 + r_2 + r_3)$. -/
theorem norm_sub_ffmlMap_le_of_isUHIntegral (N : LakeNetwork) (c : ℝ → ℝ) {θ σ S : ℝ}
    (hS : 0 ≤ S) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hσ0 : 0 < σ) (hreg : θ = 1 ∨ σ = 1)
    (hc : ContinuousOn c (Set.Icc 0 S)) (K₀ : LakeState) (Lstar : LakePath S)
    {r : Fin 3 → ℝ} (hr : ∀ j, 0 < r j) (hUH : IsUHIntegral N c θ σ S hS K₀ Lstar r) :
    ‖Lstar - ffmlMap N c θ σ S hS hθ0 hσ0 hreg hc K₀ Lstar‖ ≤
      ffmlCoeff θ σ S * (r 0 + r 1 + r 2) := by
  have hcoeff : 0 ≤ ffmlCoeff θ σ S := ffmlCoeff_nonneg hθ0.le hθ1 hσ0.le hS
  have hr_sum : 0 ≤ r 0 + r 1 + r 2 := by linarith [hr 0, hr 1, hr 2]
  rw [ContinuousMap.norm_le _ (mul_nonneg hcoeff hr_sum)]
  intro s
  have h := abs_comp_sub_ffmlMap_le_of_isUHIntegral N c hS hθ0 hθ1 hσ0 hreg hc K₀ Lstar hr hUH
  have h0 := h 0 s; have h1 := h 1 s; have h2 := h 2 s
  rw [ContinuousMap.sub_apply, norm_lakeState]
  simp only [PiLp.sub_apply] at h0 h1 h2 ⊢
  linarith

/-- Differential `\label{lem57}` at $\theta = 1$, $\sigma > 0$: if `Lfn` solves `\eqref{eq61}`
(`IsUHDiff`) with `Lfn 0 = K₀` and continuous interior fractal derivative, then each component
satisfies $|L_j^*(s) - F_j(L^*)(s)| \le \Lambda(1, \sigma, S) r_j$. -/
theorem abs_comp_sub_ffmlMap_le_of_isUHDiff_one_left (N : LakeNetwork) (c : ℝ → ℝ) {σ S : ℝ}
    (hS : 0 ≤ S) (hσ0 : 0 < σ) (hc : ContinuousOn c (Set.Icc 0 S)) (K₀ : LakeState)
    (Lfn : ℝ → LakeState) (hLfn : ContinuousOn Lfn (Set.Icc 0 S)) (hL0 : Lfn 0 = K₀)
    (hcontD : ∀ j : Fin 3, ContinuousOn (fun w ↦ ffmlDeriv 1 σ 0 (fun t ↦ Lfn t j) w)
      (Set.Icc 0 S))
    (hderiv : ∀ j : Fin 3, ∀ w ∈ Set.Ioo 0 S,
      HasFractalDerivAt σ (fun t ↦ Lfn t j) (ffmlDeriv 1 σ 0 (fun t ↦ Lfn t j) w) w)
    {r : Fin 3 → ℝ} (hr : ∀ j, 0 < r j) (hdiff : IsUHDiff N c 1 σ S Lfn r)
    (j : Fin 3) (s : Set.Icc (0 : ℝ) S) :
    |Lfn s.1 j - ffmlMap N c 1 σ S hS zero_lt_one hσ0 (Or.inl rfl) hc K₀
        (toLakePath Lfn hLfn) s j| ≤ ffmlCoeff 1 σ S * r j :=
  abs_comp_sub_ffmlMap_le_of_isUHIntegral N c hS zero_lt_one le_rfl hσ0 (Or.inl rfl) hc K₀
    (toLakePath Lfn hLfn) hr
    (isUHIntegral_of_hasFractalDerivAt N c hS hσ0 hc K₀ Lfn hLfn hL0 hcontD hderiv hdiff) j s

/-- Repaired `\label{lem58}` (componentwise form): if `ħ j` satisfies `(C2)` with constant `Δ j`
and `Lstar` satisfies `IsUHRIntegral` with tolerances `r`, then each coordinate satisfies
$|L_j^*(s) - F_j(L^*)(s)| \le r_j \Delta_j \hbar_j(s)$. -/
theorem abs_comp_sub_ffmlMap_le_of_isUHRIntegral (N : LakeNetwork) (c : ℝ → ℝ) {θ σ S : ℝ}
    (hS : 0 ≤ S) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hσ0 : 0 < σ) (hreg : θ = 1 ∨ σ = 1)
    (hc : ContinuousOn c (Set.Icc 0 S)) (K₀ : LakeState) (Lstar : LakePath S)
    {ħ : Fin 3 → ScalarPath S} {Δ r : Fin 3 → ℝ}
    (hC2 : ∀ j, HasUHRWeightCond θ σ S hS (ħ j) (Δ j)) (hr : ∀ j, 0 < r j)
    (hUHR : IsUHRIntegral N c θ σ S hS K₀ Lstar ħ r) (j : Fin 3) (s : Set.Icc (0 : ℝ) S) :
    |Lstar s j - ffmlMap N c θ σ S hS hθ0 hσ0 hreg hc K₀ Lstar s j| ≤
      r j * Δ j * ħ j s := by
  obtain ⟨z, hz_bd, hz_eq⟩ := hUHR
  have hab : 0 < abConst θ := abConst_pos hθ0.le hθ1
  have hGθ : 0 < Real.Gamma θ := Real.Gamma_pos_of_pos hθ0
  have hsc1 : 0 ≤ θ * σ / (abConst θ * Real.Gamma θ) := by positivity
  have hsc2 : 0 ≤ (1 - θ) * σ * s.1 ^ (σ - 1) / abConst θ := by
    rcases hreg with rfl | rfl <;> simp [div_nonneg (sub_nonneg.mpr hθ1) hab.le]
  have hħ_cont : ContinuousOn (fun w ↦ ħ j (Set.projIcc 0 S hS w)) (Set.Icc 0 s.1) :=
    (((ħ j).continuous.comp continuous_projIcc).continuousOn).mono (Set.Icc_subset_Icc_right s.2.2)
  have hħ_int : IntervalIntegrable
      (fun w ↦ (w ^ (σ - 1) * (s.1 - w) ^ (θ - 1)) * ħ j (Set.projIcc 0 S hS w)) volume 0 s.1 :=
    (intervalIntegrable_rpow_mul_sub_rpow hθ0 hσ0 s.2.1).mul_continuousOn
      (by simpa [Set.uIcc_of_le s.2.1] using hħ_cont)
  have hint_norm : |∫ w in (0 : ℝ)..s.1,
      (w ^ (σ - 1) * (s.1 - w) ^ (θ - 1)) * z (Set.projIcc 0 S hS w) j| ≤
      r j * ∫ w in (0 : ℝ)..s.1,
        (w ^ (σ - 1) * (s.1 - w) ^ (θ - 1)) * ħ j (Set.projIcc 0 S hS w) := by
    rw [← Real.norm_eq_abs, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.norm_integral_le_of_norm_le s.2.1 ?_ (hħ_int.const_mul (r j))
    filter_upwards with w hw
    have hwS : w ∈ Set.Icc 0 S := ⟨hw.1.le, hw.2.trans s.2.2⟩
    have hker : 0 ≤ w ^ (σ - 1) * (s.1 - w) ^ (θ - 1) :=
      mul_nonneg (Real.rpow_nonneg hw.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr hw.2) _)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hker, Set.projIcc_of_mem hS hwS]
    exact (mul_le_mul_of_nonneg_left (hz_bd j ⟨w, hwS⟩).le hker).trans_eq (by ring)
  rw [comp_sub_ffmlMap_eq_ffmlIntegral N c hS hθ0 hσ0 hreg hc K₀ Lstar z hz_eq j s,
    ffmlIntegral_def]
  simp only [smul_eq_mul, Set.projIcc_of_mem hS s.2]
  calc |θ * σ / (abConst θ * Real.Gamma θ) *
          (∫ w in (0 : ℝ)..s.1, w ^ (σ - 1) * (s.1 - w) ^ (θ - 1) * z (Set.projIcc 0 S hS w) j) +
          (1 - θ) * σ * s.1 ^ (σ - 1) / abConst θ * z s j|
      ≤ (θ * σ / (abConst θ * Real.Gamma θ)) *
          |∫ w in (0 : ℝ)..s.1, w ^ (σ - 1) * (s.1 - w) ^ (θ - 1) * z (Set.projIcc 0 S hS w) j| +
          ((1 - θ) * σ * s.1 ^ (σ - 1) / abConst θ) * |z s j| := by
        refine (abs_add_le _ _).trans_eq ?_
        rw [abs_mul, abs_of_nonneg hsc1, abs_mul, abs_of_nonneg hsc2]
    _ ≤ (θ * σ / (abConst θ * Real.Gamma θ)) * (r j * ∫ w in (0 : ℝ)..s.1,
          (w ^ (σ - 1) * (s.1 - w) ^ (θ - 1)) * ħ j (Set.projIcc 0 S hS w)) +
          ((1 - θ) * σ * s.1 ^ (σ - 1) / abConst θ) * (r j * ħ j s) :=
        add_le_add (mul_le_mul_of_nonneg_left hint_norm hsc1)
          (mul_le_mul_of_nonneg_left (hz_bd j s).le hsc2)
    _ = r j * ffmlIntegral θ σ 0 (fun w ↦ ħ j (Set.projIcc 0 S hS w)) s.1 := by
        rw [ffmlIntegral_def]; simp only [smul_eq_mul, Set.projIcc_of_mem hS s.2]; ring
    _ ≤ r j * (Δ j * ħ j s) := mul_le_mul_of_nonneg_left ((hC2 j).integral_lt s).le (hr j).le
    _ = r j * Δ j * ħ j s := by ring

/-- Repaired `\label{lem58}` (coupled pointwise vector-norm form): under `(C2)`, if `Lstar`
satisfies `IsUHRIntegral`, then $\|L^*(s) - F(L^*)(s)\|_1 \le \sum_{j=0}^2 r_j \Delta_j
\hbar_j(s)$. -/
theorem norm_sub_ffmlMap_le_of_isUHRIntegral (N : LakeNetwork) (c : ℝ → ℝ) {θ σ S : ℝ}
    (hS : 0 ≤ S) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hσ0 : 0 < σ) (hreg : θ = 1 ∨ σ = 1)
    (hc : ContinuousOn c (Set.Icc 0 S)) (K₀ : LakeState) (Lstar : LakePath S)
    {ħ : Fin 3 → ScalarPath S} {Δ r : Fin 3 → ℝ}
    (hC2 : ∀ j, HasUHRWeightCond θ σ S hS (ħ j) (Δ j)) (hr : ∀ j, 0 < r j)
    (hUHR : IsUHRIntegral N c θ σ S hS K₀ Lstar ħ r) (s : Set.Icc (0 : ℝ) S) :
    ‖Lstar s - ffmlMap N c θ σ S hS hθ0 hσ0 hreg hc K₀ Lstar s‖ ≤
      r 0 * Δ 0 * ħ 0 s + r 1 * Δ 1 * ħ 1 s + r 2 * Δ 2 * ħ 2 s := by
  have h := abs_comp_sub_ffmlMap_le_of_isUHRIntegral N c hS hθ0 hθ1 hσ0 hreg hc K₀ Lstar hC2 hr hUHR
  have h0 := h 0 s; have h1 := h 1 s; have h2 := h 2 s
  rw [norm_lakeState]
  simp only [PiLp.sub_apply] at h0 h1 h2 ⊢
  linarith

/-- Differential `\label{lem58}` at $\theta = 1$, $\sigma > 0$: if `Lfn` solves `\eqref{eq62}`
(`IsUHRDiff`) with `Lfn 0 = K₀` and continuous interior fractal derivative, then each component
satisfies $|L_j^*(s) - F_j(L^*)(s)| \le r_j \Delta_j \hbar_j(s)$. -/
theorem abs_comp_sub_ffmlMap_le_of_isUHRDiff_one_left (N : LakeNetwork) (c : ℝ → ℝ) {σ S : ℝ}
    (hS : 0 ≤ S) (hσ0 : 0 < σ) (hc : ContinuousOn c (Set.Icc 0 S)) (K₀ : LakeState)
    (Lfn : ℝ → LakeState) (hLfn : ContinuousOn Lfn (Set.Icc 0 S)) (hL0 : Lfn 0 = K₀)
    (hcontD : ∀ j : Fin 3, ContinuousOn (fun w ↦ ffmlDeriv 1 σ 0 (fun t ↦ Lfn t j) w)
      (Set.Icc 0 S))
    (hderiv : ∀ j : Fin 3, ∀ w ∈ Set.Ioo 0 S,
      HasFractalDerivAt σ (fun t ↦ Lfn t j) (ffmlDeriv 1 σ 0 (fun t ↦ Lfn t j) w) w)
    {ħ : Fin 3 → ScalarPath S} {Δ r : Fin 3 → ℝ}
    (hC2 : ∀ j, HasUHRWeightCond 1 σ S hS (ħ j) (Δ j)) (hr : ∀ j, 0 < r j)
    (hdiff : IsUHRDiff N c 1 σ S Lfn ħ r) (j : Fin 3) (s : Set.Icc (0 : ℝ) S) :
    |Lfn s.1 j - ffmlMap N c 1 σ S hS zero_lt_one hσ0 (Or.inl rfl) hc K₀
        (toLakePath Lfn hLfn) s j| ≤ r j * Δ j * ħ j s :=
  abs_comp_sub_ffmlMap_le_of_isUHRIntegral N c hS zero_lt_one le_rfl hσ0 (Or.inl rfl) hc K₀
    (toLakePath Lfn hLfn) hC2 hr
    (isUHRIntegral_of_hasFractalDerivAt N c hS hσ0 hc K₀ Lfn hLfn hL0 hcontD hderiv ħ hdiff)
    j s

end ResidualLemmas

/-! ### Repaired `\label{thm47}` and `\label{thm48}`: Contractive Regime -/

section ContractiveStability

private lemma coupled_uh_of_contractive_bound (N : LakeNetwork) (c : ℝ → ℝ) {θ σ S : ℝ}
    (hS : 0 ≤ S) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hσ0 : 0 < σ) (hreg : θ = 1 ∨ σ = 1)
    (hc : ContinuousOn c (Set.Icc 0 S)) (K₀ : LakeState)
    (hcontract : ffmlCoeff θ σ S * (2 * max (max N.lip₁ N.lip₂) N.lip₃) < 1) :
    ∀ {r : Fin 3 → ℝ}, (∀ j, 0 < r j) → ∀ {Lstar L : LakePath S},
      IsUHIntegral N c θ σ S hS K₀ Lstar r →
      ffmlMap N c θ σ S hS hθ0 hσ0 hreg hc K₀ L = L →
      ∀ s : Set.Icc (0 : ℝ) S,
        ‖Lstar s - L s‖ ≤
          (ffmlCoeff θ σ S / (1 - ffmlCoeff θ σ S * (2 * max (max N.lip₁ N.lip₂) N.lip₃))) *
            (r 0 + r 1 + r 2) := by
  intro r hr Lstar L hUH hL s
  let κ : ℝ := ffmlCoeff θ σ S * (2 * max (max N.lip₁ N.lip₂) N.lip₃)
  have hden : 0 < 1 - κ := sub_pos.mpr hcontract
  have hF := norm_sub_ffmlMap_le_of_isUHIntegral N c hS hθ0 hθ1 hσ0 hreg hc K₀ Lstar hr hUH
  have hLip := norm_ffmlMap_sub_le N c θ σ S hS hθ0 hθ1 hσ0 hreg hc K₀ Lstar L
  have htri : ‖Lstar - L‖ ≤ ffmlCoeff θ σ S * (r 0 + r 1 + r 2) + κ * ‖Lstar - L‖ := by
    have htri₀ := norm_sub_le_norm_sub_add_norm_sub Lstar
      (ffmlMap N c θ σ S hS hθ0 hσ0 hreg hc K₀ Lstar) L
    conv_lhs at hLip => rw [hL]
    exact htri₀.trans (add_le_add hF hLip)
  have hnorm : ‖Lstar - L‖ ≤ (ffmlCoeff θ σ S / (1 - κ)) * (r 0 + r 1 + r 2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hden]; linarith
  simpa only [ContinuousMap.sub_apply] using (norm_lakePath_apply_le (Lstar - L) s).trans hnorm

/-- Repaired `\label{thm47}` (coupled UH stability, contractive regime): `ffmlMap` is coupled
Ulam–Hyers stable whenever $\Lambda(\theta, \sigma, S) \cdot 2\max(\alpha_1, \alpha_2, \alpha_3)
< 1$ and $\theta = 1 \lor \sigma = 1$. -/
theorem isCoupledUHStable_of_contracting (N : LakeNetwork) (c : ℝ → ℝ) {θ σ S : ℝ}
    (hS : 0 < S) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hσ0 : 0 < σ) (hreg : θ = 1 ∨ σ = 1)
    (hc : ContinuousOn c (Set.Icc 0 S)) (K₀ : LakeState)
    (hcontract : ffmlCoeff θ σ S * (2 * max (max N.lip₁ N.lip₂) N.lip₃) < 1) :
    IsCoupledUHStable N c θ σ S hS.le hθ0 hσ0 hreg hc K₀ := by
  refine ⟨ffmlCoeff θ σ S / (1 - ffmlCoeff θ σ S * (2 * max (max N.lip₁ N.lip₂) N.lip₃)),
    div_pos (ffmlCoeff_pos hθ0 hθ1 hσ0 hS) (sub_pos.mpr hcontract), fun r hr Lstar hUH ↦ ?_⟩
  obtain ⟨L, hL, _⟩ := existsUnique_fixedPoint_ffmlMap_of_contracting N c θ σ S hS.le hθ0 hθ1 hσ0
    hreg hc K₀ hcontract
  exact ⟨L, hL, coupled_uh_of_contractive_bound N c hS.le hθ0 hθ1 hσ0 hreg hc K₀ hcontract hr
    hUH hL⟩

/-- Repaired `\label{thm47}` (coupled generalized UH stability, contractive regime). -/
theorem isCoupledGUHStable_of_contracting (N : LakeNetwork) (c : ℝ → ℝ) {θ σ S : ℝ}
    (hS : 0 ≤ S) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hσ0 : 0 < σ) (hreg : θ = 1 ∨ σ = 1)
    (hc : ContinuousOn c (Set.Icc 0 S)) (K₀ : LakeState)
    (hcontract : ffmlCoeff θ σ S * (2 * max (max N.lip₁ N.lip₂) N.lip₃) < 1) :
    IsCoupledGUHStable N c θ σ S hS hθ0 hσ0 hreg hc K₀ := by
  let a : ℝ := ffmlCoeff θ σ S / (1 - ffmlCoeff θ σ S * (2 * max (max N.lip₁ N.lip₂) N.lip₃))
  have ha_nn : 0 ≤ a := div_nonneg (ffmlCoeff_nonneg hθ0.le hθ1 hσ0.le hS)
    (sub_nonneg.mpr hcontract.le)
  refine ⟨fun t ↦ a * t, (continuous_const.mul continuous_id).continuousOn, mul_zero a,
    fun t ht ↦ mul_nonneg ha_nn ht, fun r hr Lstar hUH ↦ ?_⟩
  obtain ⟨L, hL, _⟩ := existsUnique_fixedPoint_ffmlMap_of_contracting N c θ σ S hS hθ0 hθ1 hσ0
    hreg hc K₀ hcontract
  exact ⟨L, hL, coupled_uh_of_contractive_bound N c hS hθ0 hθ1 hσ0 hreg hc K₀ hcontract hr hUH
    hL⟩

private lemma norm_ffmlMap_sub_apply_weighted (N : LakeNetwork) (c : ℝ → ℝ) {θ σ S : ℝ}
    (hS : 0 ≤ S) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hσ0 : 0 < σ) (hreg : θ = 1 ∨ σ = 1)
    (hc : ContinuousOn c (Set.Icc 0 S)) (K₀ : LakeState) (K₁ K₂ : LakePath S)
    {Φ : ℝ → ℝ} (hΦ_mono : MonotoneOn Φ (Set.Icc 0 S))
    {M : ℝ} (hM0 : 0 ≤ M) (hΦ_bd : ∀ w : Set.Icc (0 : ℝ) S, ‖K₁ w - K₂ w‖ ≤ M * Φ w.1)
    (s : Set.Icc (0 : ℝ) S) (hΦs : 0 ≤ Φ s.1) :
    ‖ffmlMap N c θ σ S hS hθ0 hσ0 hreg hc K₀ K₁ s -
        ffmlMap N c θ σ S hS hθ0 hσ0 hreg hc K₀ K₂ s‖ ≤
      ffmlCoeff θ σ S * (2 * max (max N.lip₁ N.lip₂) N.lip₃) * M * Φ s.1 := by
  let L : ℝ := 2 * max (max N.lip₁ N.lip₂) N.lip₃
  have hL : 0 ≤ L := mul_nonneg (by norm_num)
    (le_trans N.lip₁_nonneg (le_trans (le_max_left _ _) (le_max_left _ _)))
  have hf1 := (N.continuousOn_rhs_comp hS hc K₁).mono (Set.Icc_subset_Icc_right s.2.2)
  have hf2 := (N.continuousOn_rhs_comp hS hc K₂).mono (Set.Icc_subset_Icc_right s.2.2)
  rw [ffmlMap_apply, ffmlMap_apply, ffmlRaw_def, ffmlRaw_def, add_sub_add_left_eq_sub,
    ← ffmlIntegral_sub (intervalIntegrable_ffml hθ0 hσ0 s.2.1 hf1)
      (intervalIntegrable_ffml hθ0 hσ0 s.2.1 hf2)]
  have hbd : ∀ w ∈ Set.Icc 0 s.1,
      ‖N.rhs c w (K₁ (Set.projIcc 0 S hS w)) - N.rhs c w (K₂ (Set.projIcc 0 S hS w))‖ ≤
        L * M * Φ s.1 := by
    intro w hw
    have hwS : w ∈ Set.Icc 0 S := ⟨hw.1, hw.2.trans s.2.2⟩
    rw [Set.projIcc_of_mem hS hwS]
    calc ‖N.rhs c w (K₁ ⟨w, hwS⟩) - N.rhs c w (K₂ ⟨w, hwS⟩)‖
        ≤ L * ‖K₁ ⟨w, hwS⟩ - K₂ ⟨w, hwS⟩‖ := N.norm_rhs_sub_le c w _ _
      _ ≤ L * (M * Φ w) := mul_le_mul_of_nonneg_left (hΦ_bd ⟨w, hwS⟩) hL
      _ ≤ L * (M * Φ s.1) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hΦ_mono hwS s.2 hw.2) hM0) hL
      _ = L * M * Φ s.1 := by ring
  exact (norm_ffmlIntegral_le_ffmlCoeff hθ0 hθ1 hσ0 hreg s.2.1 s.2.2
    (mul_nonneg (mul_nonneg hL hM0) hΦs) hbd).trans_eq (by dsimp only [L]; ring)

private lemma coupled_uhr_of_contractive_bound (N : LakeNetwork) (c : ℝ → ℝ) {θ σ S : ℝ}
    (hS : 0 ≤ S) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hσ0 : 0 < σ) (hreg : θ = 1 ∨ σ = 1)
    (hc : ContinuousOn c (Set.Icc 0 S)) (K₀ : LakeState)
    (hcontract : ffmlCoeff θ σ S * (2 * max (max N.lip₁ N.lip₂) N.lip₃) < 1)
    {ħ : Fin 3 → ScalarPath S} {Δ : Fin 3 → ℝ}
    (hC2 : ∀ j, HasUHRWeightCond θ σ S hS (ħ j) (Δ j)) :
    ∀ {r : Fin 3 → ℝ}, (∀ j, 0 < r j) → ∀ {Lstar L : LakePath S},
      IsUHRIntegral N c θ σ S hS K₀ Lstar ħ r →
      ffmlMap N c θ σ S hS hθ0 hσ0 hreg hc K₀ L = L →
      ∀ s : Set.Icc (0 : ℝ) S,
        ‖Lstar s - L s‖ ≤
          (max (max (Δ 0) (Δ 1)) (Δ 2) /
            (1 - ffmlCoeff θ σ S * (2 * max (max N.lip₁ N.lip₂) N.lip₃))) *
            (r 0 * ħ 0 s + r 1 * ħ 1 s + r 2 * ħ 2 s) := by
  intro r hr Lstar L hUHR hL s
  let κ : ℝ := ffmlCoeff θ σ S * (2 * max (max N.lip₁ N.lip₂) N.lip₃)
  let Δmax : ℝ := max (max (Δ 0) (Δ 1)) (Δ 2)
  have hden : 0 < 1 - κ := sub_pos.mpr hcontract
  let Φ : ℝ → ℝ := fun w ↦
    r 0 * ħ 0 (Set.projIcc 0 S hS w) + r 1 * ħ 1 (Set.projIcc 0 S hS w) +
      r 2 * ħ 2 (Set.projIcc 0 S hS w)
  have hΦ_pos : ∀ s' : Set.Icc (0 : ℝ) S, 0 < Φ s'.1 := fun s' ↦ by
    simp only [Φ, Set.projIcc_of_mem hS s'.2]
    linarith [mul_pos (hr 0) ((hC2 0).pos s'), mul_pos (hr 1) ((hC2 1).pos s'),
      mul_pos (hr 2) ((hC2 2).pos s')]
  have hΦ_mono : MonotoneOn Φ (Set.Icc 0 S) := by
    intro a ha b hb hab
    have hproj : Set.projIcc 0 S hS a ≤ Set.projIcc 0 S hS b := by
      simpa [Set.projIcc_of_mem hS ha, Set.projIcc_of_mem hS hb] using hab
    dsimp only [Φ]
    linarith [mul_le_mul_of_nonneg_left ((hC2 0).monotone hproj) (hr 0).le,
      mul_le_mul_of_nonneg_left ((hC2 1).monotone hproj) (hr 1).le,
      mul_le_mul_of_nonneg_left ((hC2 2).monotone hproj) (hr 2).le]
  let q : ℝ → ℝ := fun w ↦ ‖Lstar (Set.projIcc 0 S hS w) - L (Set.projIcc 0 S hS w)‖ / Φ w
  have hΦ_cont : Continuous Φ :=
    ((continuous_const.mul ((ħ 0).continuous.comp continuous_projIcc)).add
      (continuous_const.mul ((ħ 1).continuous.comp continuous_projIcc))).add
      (continuous_const.mul ((ħ 2).continuous.comp continuous_projIcc))
  have hq_cont : ContinuousOn q (Set.Icc 0 S) :=
    (((Lstar.continuous.comp continuous_projIcc).sub
      (L.continuous.comp continuous_projIcc)).norm.continuousOn).div hΦ_cont.continuousOn
      fun w hw ↦ (hΦ_pos ⟨w, hw⟩).ne'
  obtain ⟨s₀, hs₀_mem, hs₀_max⟩ := isCompact_Icc.exists_isMaxOn ⟨0, ⟨le_rfl, hS⟩⟩ hq_cont
  let M : ℝ := q s₀
  have hM0 : 0 ≤ M := div_nonneg (norm_nonneg _) (hΦ_pos ⟨s₀, hs₀_mem⟩).le
  have hM_bd : ∀ w : Set.Icc (0 : ℝ) S, ‖Lstar w - L w‖ ≤ M * Φ w.1 := fun w ↦ by
    have hqw : q w.1 ≤ M := hs₀_max w.2
    simpa only [q, Set.projIcc_of_mem hS w.2, div_le_iff₀ (hΦ_pos w)] using hqw
  have hpt0 : ‖Lstar ⟨s₀, hs₀_mem⟩ - L ⟨s₀, hs₀_mem⟩‖ ≤ (Δmax + κ * M) * Φ s₀ := by
    let w : Set.Icc (0 : ℝ) S := ⟨s₀, hs₀_mem⟩
    have hF := norm_sub_ffmlMap_le_of_isUHRIntegral N c hS hθ0 hθ1 hσ0 hreg hc K₀ Lstar hC2 hr
      hUHR w
    have hΔ_le : ∀ j : Fin 3, Δ j ≤ Δmax := fun j ↦ by
      fin_cases j
      · exact le_trans (le_max_left _ _) (le_max_left _ _)
      · exact le_trans (le_max_right _ _) (le_max_left _ _)
      · exact le_max_right _ _
    have hp : ∀ j : Fin 3, r j * Δ j * ħ j w ≤ Δmax * (r j * ħ j w) := fun j ↦
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hΔ_le j) (hr j).le)
        ((hC2 j).pos w).le).trans_eq (by ring)
    have hF_bd : r 0 * Δ 0 * ħ 0 w + r 1 * Δ 1 * ħ 1 w + r 2 * Δ 2 * ħ 2 w ≤ Δmax * Φ s₀ := by
      simp only [Φ, Set.projIcc_of_mem hS hs₀_mem]; linarith [hp 0, hp 1, hp 2]
    have hLip := norm_ffmlMap_sub_apply_weighted N c hS hθ0 hθ1 hσ0 hreg hc K₀ Lstar L
      hΦ_mono hM0 hM_bd w (hΦ_pos w).le
    have hLw := congrArg (fun P : LakePath S ↦ P w) hL
    have htri := (norm_sub_le_norm_sub_add_norm_sub (Lstar w)
      (ffmlMap N c θ σ S hS hθ0 hσ0 hreg hc K₀ Lstar w)
      (ffmlMap N c θ σ S hS hθ0 hσ0 hreg hc K₀ L w)).trans (add_le_add (hF.trans hF_bd) hLip)
    rw [hLw] at htri
    exact htri.trans_eq (by ring)
  have hM_le : M ≤ Δmax / (1 - κ) := by
    have hps0 : 0 < Φ s₀ := hΦ_pos ⟨s₀, hs₀_mem⟩
    have hdiv : M ≤ Δmax + κ * M := (div_le_iff₀ hps0).mpr <| by
      simpa [M, q, Set.projIcc_of_mem hS hs₀_mem] using hpt0
    exact (le_div_iff₀ hden).mpr (by linarith)
  calc ‖Lstar s - L s‖ ≤ M * Φ s.1 := hM_bd s
    _ ≤ (Δmax / (1 - κ)) * Φ s.1 := mul_le_mul_of_nonneg_right hM_le (hΦ_pos s).le
    _ = (Δmax / (1 - κ)) * (r 0 * ħ 0 s + r 1 * ħ 1 s + r 2 * ħ 2 s) := by
        simp only [Φ, Set.projIcc_of_mem hS s.2]

/-- Repaired `\label{thm48}` (coupled UHR stability, contractive regime): under `(C2)` and
$\Lambda(\theta, \sigma, S) \cdot 2\max(\alpha_1, \alpha_2, \alpha_3) < 1$ with
$\theta = 1 \lor \sigma = 1$, `ffmlMap` is coupled Ulam–Hyers–Rassias stable. -/
theorem isCoupledUHRStable_of_contracting (N : LakeNetwork) (c : ℝ → ℝ) {θ σ S : ℝ}
    (hS : 0 ≤ S) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hσ0 : 0 < σ) (hreg : θ = 1 ∨ σ = 1)
    (hc : ContinuousOn c (Set.Icc 0 S)) (K₀ : LakeState)
    (hcontract : ffmlCoeff θ σ S * (2 * max (max N.lip₁ N.lip₂) N.lip₃) < 1)
    {ħ : Fin 3 → ScalarPath S} {Δ : Fin 3 → ℝ}
    (hC2 : ∀ j, HasUHRWeightCond θ σ S hS (ħ j) (Δ j)) :
    IsCoupledUHRStable N c θ σ S hS hθ0 hσ0 hreg hc K₀ ħ := by
  let Δmax : ℝ := max (max (Δ 0) (Δ 1)) (Δ 2)
  have hΔ : 0 < Δmax :=
    lt_of_lt_of_le (hC2 0).delta_pos (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨Δmax / (1 - ffmlCoeff θ σ S * (2 * max (max N.lip₁ N.lip₂) N.lip₃)),
    div_pos hΔ (sub_pos.mpr hcontract), fun r hr Lstar hUHR ↦ ?_⟩
  obtain ⟨L, hL, _⟩ := existsUnique_fixedPoint_ffmlMap_of_contracting N c θ σ S hS hθ0 hθ1 hσ0
    hreg hc K₀ hcontract
  exact ⟨L, hL, coupled_uhr_of_contractive_bound N c hS hθ0 hθ1 hσ0 hreg hc K₀ hcontract hC2 hr
    hUHR hL⟩

/-- Repaired `\label{thm48}` (coupled generalized UHR stability, contractive regime). -/
theorem isCoupledGUHRStable_of_contracting (N : LakeNetwork) (c : ℝ → ℝ) {θ σ S : ℝ}
    (hS : 0 ≤ S) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hσ0 : 0 < σ) (hreg : θ = 1 ∨ σ = 1)
    (hc : ContinuousOn c (Set.Icc 0 S)) (K₀ : LakeState)
    (hcontract : ffmlCoeff θ σ S * (2 * max (max N.lip₁ N.lip₂) N.lip₃) < 1)
    {ħ : Fin 3 → ScalarPath S} {Δ : Fin 3 → ℝ}
    (hC2 : ∀ j, HasUHRWeightCond θ σ S hS (ħ j) (Δ j)) :
    IsCoupledGUHRStable N c θ σ S hS hθ0 hσ0 hreg hc K₀ ħ := by
  let a : ℝ := max (max (Δ 0) (Δ 1)) (Δ 2) /
    (1 - ffmlCoeff θ σ S * (2 * max (max N.lip₁ N.lip₂) N.lip₃))
  have ha_pos : 0 < a := div_pos
    (lt_of_lt_of_le (hC2 0).delta_pos (le_trans (le_max_left _ _) (le_max_left _ _)))
    (sub_pos.mpr hcontract)
  obtain ⟨L, hL, _⟩ := existsUnique_fixedPoint_ffmlMap_of_contracting N c θ σ S hS hθ0 hθ1 hσ0
    hreg hc K₀ hcontract
  refine ⟨⟨a, ha_pos, fun Lstar hUHR ↦ ⟨L, hL, fun s ↦ ?_⟩⟩,
    ⟨fun t ↦ a * t, (continuous_const.mul continuous_id).continuousOn, mul_zero a,
      fun t ht ↦ mul_nonneg ha_pos.le ht, fun r hr Lstar hUHR ↦ ⟨L, hL, fun s ↦ ?_⟩⟩⟩
  · simpa using coupled_uhr_of_contractive_bound N c hS hθ0 hθ1 hσ0 hreg hc K₀ hcontract hC2
      (r := fun _ ↦ 1) (fun _ ↦ zero_lt_one) hUHR hL s
  · exact coupled_uhr_of_contractive_bound N c hS hθ0 hθ1 hσ0 hreg hc K₀ hcontract hC2 hr hUHR
      hL s

end ContractiveStability

end Papers.arxiv_2406_12856
