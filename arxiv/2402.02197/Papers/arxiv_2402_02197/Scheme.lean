module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolás Ureña, Antonio M. Vargas,
   "Numerical solution to a Parabolic-ODE Solow model with spatial diffusion and
   technology-induced motility", arXiv:2402.02197, https://arxiv.org/abs/2402.02197. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2402_02197.GFDMStencil1D
public import Papers.arxiv_2402_02197.GFDMStencil2D
public import Papers.arxiv_2402_02197.Model

import PaperLib.Analysis.Calculus.SecondOrderTaylor
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 1D and 2D Explicit GFDM Schemes and Truncation Consistency

Formalizes the point clouds, nonlinear motility flux discretizations `^{1D}𝔽^n_{0,i}` and
`^{2D}𝔽^n_{0,i}`, explicit GFDM schemes, forward
time-difference bound, bilinear flux difference identity, and 2D local truncation consistency
for the parabolic-ODE Solow model.

## Main declarations

* `Papers.arxiv_2402_02197.Cloud1D`, `Papers.arxiv_2402_02197.Cloud2D`: finite spatial
  point clouds with per-node GFDM stars and neighbor index maps.
* `Papers.arxiv_2402_02197.gfdmFlux1D`, `Papers.arxiv_2402_02197.gfdmFlux2D`: discrete
  motility flux approximations `^{1D}𝔽^n_{0,i}` and `^{2D}𝔽^n_{0,i}`.
* `Papers.arxiv_2402_02197.IsGFDMScheme1D`, `Papers.arxiv_2402_02197.IsGFDMScheme2D`:
  explicit GFDM time-marching scheme predicates, with
  constructive step sequences `gfdmOrbit2D`.
* `Papers.arxiv_2402_02197.gfdmFlux2D_sub`: exact bilinear expansion of flux differences used
  in Theorem 3.1.
* `Papers.arxiv_2402_02197.abs_forwardDiff_sub_deriv_le`,
  `Papers.arxiv_2402_02197.abs_gfdmFlux2D_sub_div_le`,
  `Papers.arxiv_2402_02197.solow_2D_local_truncation_bound`: forward Euler
  and 2D GFDM local truncation error estimates.

## Source correspondence

* `arxivODE.tex` (`arXiv:2402.02197`):
  - Section 3 (`\label{s3}`,
    lines 215–254): `Cloud1D`, `Cloud2D`, `gfdmFlux1D`, `gfdmFlux2D`, `IsGFDMScheme1D`,
    `IsGFDMScheme2D`, `abs_forwardDiff_sub_deriv_le`, `solow_2D_local_truncation_bound`.
  - Section 3 Proof of Theorem 3.1 (lines 301–320): `gfdmFlux2D_sub`.

## Formalization Notes

In `esquema1d` (lines 225–234), `λ_{00}` and `λ_{i0}` denote the 1D second-derivative weights
`λ_{02}` and `λ_{i2}` of Section 2 (`gfdmCenterWeight1D S 1` and `gfdmWeights1D S i 1`). Lines 306
and 318 contain bar and sign errors in the flux difference expansion; `gfdmFlux2D_sub` gives the
exact algebraic identity (see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2402_02197

noncomputable section

/-! ### 1. Finite Spatial Point Clouds -/

/-- A 1D spatial discretization `M` with `N` nodes and per-node `s`-neighbor GFDM stars. -/
@[ext]
structure Cloud1D (N s : ℕ) where
  /-- Coordinates of the `N` cloud nodes in `ℝ`. -/
  points : Fin N → ℝ
  /-- Neighbor index map `j ↦ i ↦ nbr j i` choosing the `s` star neighbors around node `j`. -/
  nbr : Fin N → Fin s → Fin N
  /-- Moving least-squares weights `w_{j, i}` on the star centered at node `j`. -/
  weights : Fin N → Fin s → ℝ

section Cloud1DAPI

variable {N s : ℕ}

/-- The `s`-neighbor 1D GFDM star centered at node `j` of cloud `C`. -/
def Cloud1D.star (C : Cloud1D N s) (j : Fin N) : Star1D s where
  center := C.points j
  nodes := fun i ↦ C.points (C.nbr j i)
  weights := C.weights j

/-- Definitional characterization of `Cloud1D.star`. -/
theorem Cloud1D.star_def (C : Cloud1D N s) (j : Fin N) :
    C.star j = ⟨C.points j, fun i ↦ C.points (C.nbr j i), C.weights j⟩ := by
  rw [Cloud1D.star]

@[simp]
theorem Cloud1D.star_center (C : Cloud1D N s) (j : Fin N) :
    (C.star j).center = C.points j := by
  rw [Cloud1D.star_def]

@[simp]
theorem Cloud1D.star_nodes (C : Cloud1D N s) (j : Fin N) (i : Fin s) :
    (C.star j).nodes i = C.points (C.nbr j i) := by
  rw [Cloud1D.star_def]

@[simp]
theorem Cloud1D.star_weights (C : Cloud1D N s) (j : Fin N) (i : Fin s) :
    (C.star j).weights i = C.weights j i := by
  rw [Cloud1D.star_def]

/-- Restriction of a grid function `u : Fin N → ℝ` to the `s` neighbors of node `j`. -/
def Cloud1D.nbrValues (C : Cloud1D N s) (u : Fin N → ℝ) (j : Fin N) : Fin s → ℝ :=
  fun i ↦ u (C.nbr j i)

/-- Definitional characterization of `Cloud1D.nbrValues`. -/
theorem Cloud1D.nbrValues_def (C : Cloud1D N s) (u : Fin N → ℝ) (j : Fin N) :
    C.nbrValues u j = fun i ↦ u (C.nbr j i) := by
  ext i
  rw [Cloud1D.nbrValues]

@[simp]
theorem Cloud1D.nbrValues_apply (C : Cloud1D N s) (u : Fin N → ℝ) (j : Fin N) (i : Fin s) :
    C.nbrValues u j i = u (C.nbr j i) := by
  rw [Cloud1D.nbrValues]

end Cloud1DAPI

/-- A 2D spatial discretization `M` with `N` nodes in `ℝ²` and per-node `s`-neighbor stars. -/
@[ext]
structure Cloud2D (N s : ℕ) where
  /-- Coordinates of the `N` cloud nodes in `EuclideanSpace ℝ (Fin 2)`. -/
  points : Fin N → EuclideanSpace ℝ (Fin 2)
  /-- Neighbor index map `j ↦ i ↦ nbr j i` choosing the `s` star neighbors around node `j`. -/
  nbr : Fin N → Fin s → Fin N
  /-- Moving least-squares weights `w_{j, i}` on the star centered at node `j`. -/
  weights : Fin N → Fin s → ℝ

section Cloud2DAPI

variable {N s : ℕ}

/-- The `s`-neighbor 2D GFDM star centered at node `j` of cloud `C`. -/
def Cloud2D.star (C : Cloud2D N s) (j : Fin N) : Star2D s where
  center := C.points j
  nodes := fun i ↦ C.points (C.nbr j i)
  weights := C.weights j

/-- Definitional characterization of `Cloud2D.star`. -/
theorem Cloud2D.star_def (C : Cloud2D N s) (j : Fin N) :
    C.star j = ⟨C.points j, fun i ↦ C.points (C.nbr j i), C.weights j⟩ := by
  rw [Cloud2D.star]

@[simp]
theorem Cloud2D.star_center (C : Cloud2D N s) (j : Fin N) :
    (C.star j).center = C.points j := by
  rw [Cloud2D.star_def]

@[simp]
theorem Cloud2D.star_nodes (C : Cloud2D N s) (j : Fin N) (i : Fin s) :
    (C.star j).nodes i = C.points (C.nbr j i) := by
  rw [Cloud2D.star_def]

@[simp]
theorem Cloud2D.star_weights (C : Cloud2D N s) (j : Fin N) (i : Fin s) :
    (C.star j).weights i = C.weights j i := by
  rw [Cloud2D.star_def]

/-- Restriction of a grid function `u : Fin N → ℝ` to the `s` neighbors of node `j`. -/
def Cloud2D.nbrValues (C : Cloud2D N s) (u : Fin N → ℝ) (j : Fin N) : Fin s → ℝ :=
  fun i ↦ u (C.nbr j i)

/-- Definitional characterization of `Cloud2D.nbrValues`. -/
theorem Cloud2D.nbrValues_def (C : Cloud2D N s) (u : Fin N → ℝ) (j : Fin N) :
    C.nbrValues u j = fun i ↦ u (C.nbr j i) := by
  ext i
  rw [Cloud2D.nbrValues]

@[simp]
theorem Cloud2D.nbrValues_apply (C : Cloud2D N s) (u : Fin N → ℝ) (j : Fin N) (i : Fin s) :
    C.nbrValues u j i = u (C.nbr j i) := by
  rw [Cloud2D.nbrValues]

end Cloud2DAPI

/-! ### 2. Motility Flux Discretizations and Explicit GFDM Schemes -/

section FluxAndSchemes

variable {N s : ℕ}

/-- 1D discrete technology-induced motility term `^{1D}𝔽^n_{0,i}` from :
`-χ * D_x k * D_x A - χ * k_0 * D_{xx} A`. -/
def gfdmFlux1D (S : Star1D s) (χ k₀ : ℝ) (k : Fin s → ℝ) (A₀ : ℝ) (A : Fin s → ℝ) : ℝ :=
  -χ * gfdmDx1D S k₀ k * gfdmDx1D S A₀ A - χ * k₀ * gfdmDxx1D S A₀ A

/-- Definitional characterization of `gfdmFlux1D`. -/
theorem gfdmFlux1D_def (S : Star1D s) (χ k₀ : ℝ) (k : Fin s → ℝ) (A₀ : ℝ) (A : Fin s → ℝ) :
    gfdmFlux1D S χ k₀ k A₀ A =
      -χ * gfdmDx1D S k₀ k * gfdmDx1D S A₀ A - χ * k₀ * gfdmDxx1D S A₀ A := by
  rw [gfdmFlux1D]

@[simp]
theorem gfdmFlux1D_const_A (S : Star1D s) (χ k₀ : ℝ) (k : Fin s → ℝ) (c : ℝ) :
    gfdmFlux1D S χ k₀ k c (fun _ ↦ c) = 0 := by
  rw [gfdmFlux1D_def, gfdmDx1D_const, gfdmDxx1D_const]
  ring

/-- 2D discrete technology-induced motility term `^{2D}𝔽^n_{0,i}` from :
`-χ * (D_x k * D_x A + D_y k * D_y A) - χ * k_0 * Δ_h A`. -/
def gfdmFlux2D (S : Star2D s) (χ k₀ : ℝ) (k : Fin s → ℝ) (A₀ : ℝ) (A : Fin s → ℝ) : ℝ :=
  -χ * (gfdmDx2D S k₀ k * gfdmDx2D S A₀ A + gfdmDy2D S k₀ k * gfdmDy2D S A₀ A) -
    χ * k₀ * gfdmLap2D S A₀ A

/-- Definitional characterization of `gfdmFlux2D`. -/
theorem gfdmFlux2D_def (S : Star2D s) (χ k₀ : ℝ) (k : Fin s → ℝ) (A₀ : ℝ) (A : Fin s → ℝ) :
    gfdmFlux2D S χ k₀ k A₀ A =
      -χ * (gfdmDx2D S k₀ k * gfdmDx2D S A₀ A + gfdmDy2D S k₀ k * gfdmDy2D S A₀ A) -
        χ * k₀ * gfdmLap2D S A₀ A := by
  rw [gfdmFlux2D]

@[simp]
theorem gfdmFlux2D_const_A (S : Star2D s) (χ k₀ : ℝ) (k : Fin s → ℝ) (c : ℝ) :
    gfdmFlux2D S χ k₀ k c (fun _ ↦ c) = 0 := by
  rw [gfdmFlux2D_def, gfdmDx2D_const, gfdmDy2D_const, gfdmLap2D_const]
  ring

private lemma gfdmPartial2D_sub_lin (S : Star2D s) (a : Fin 5) (u₀ v₀ : ℝ) (u v : Fin s → ℝ) :
    gfdmPartial2D S a u₀ u - gfdmPartial2D S a v₀ v =
      gfdmPartial2D S a (u₀ - v₀) (fun i ↦ u i - v i) := by
  rw [gfdmPartial2D_def, gfdmPartial2D_def, gfdmPartial2D_def]
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  ring

private lemma gfdmDx2D_sub_lin (S : Star2D s) (u₀ v₀ : ℝ) (u v : Fin s → ℝ) :
    gfdmDx2D S u₀ u - gfdmDx2D S v₀ v = gfdmDx2D S (u₀ - v₀) (fun i ↦ u i - v i) := by
  rw [gfdmDx2D_def, gfdmDx2D_def, gfdmDx2D_def, gfdmPartial2D_sub_lin]

private lemma gfdmDy2D_sub_lin (S : Star2D s) (u₀ v₀ : ℝ) (u v : Fin s → ℝ) :
    gfdmDy2D S u₀ u - gfdmDy2D S v₀ v = gfdmDy2D S (u₀ - v₀) (fun i ↦ u i - v i) := by
  rw [gfdmDy2D_def, gfdmDy2D_def, gfdmDy2D_def, gfdmPartial2D_sub_lin]

private lemma gfdmLap2D_sub_lin (S : Star2D s) (u₀ v₀ : ℝ) (u v : Fin s → ℝ) :
    gfdmLap2D S u₀ u - gfdmLap2D S v₀ v = gfdmLap2D S (u₀ - v₀) (fun i ↦ u i - v i) := by
  rw [gfdmLap2D_eq_add, gfdmLap2D_eq_add, gfdmLap2D_eq_add]
  have h2 := gfdmPartial2D_sub_lin S 2 u₀ v₀ u v
  have h3 := gfdmPartial2D_sub_lin S 3 u₀ v₀ u v
  linarith

/-- Exact bilinear difference identity for `gfdmFlux2D`, correcting the
sign and overline slips in Section 3 (lines 306 and 318). -/
theorem gfdmFlux2D_sub (S : Star2D s) (χ k₀ kbar₀ : ℝ) (k kbar : Fin s → ℝ)
    (A₀ Abar₀ : ℝ) (A Abar : Fin s → ℝ) :
    gfdmFlux2D S χ k₀ k A₀ A - gfdmFlux2D S χ kbar₀ kbar Abar₀ Abar =
      -χ * (gfdmDx2D S (k₀ - kbar₀) (fun i ↦ k i - kbar i) * gfdmDx2D S Abar₀ Abar +
            gfdmDx2D S k₀ k * gfdmDx2D S (A₀ - Abar₀) (fun i ↦ A i - Abar i) +
            (gfdmDy2D S (k₀ - kbar₀) (fun i ↦ k i - kbar i) * gfdmDy2D S Abar₀ Abar +
             gfdmDy2D S k₀ k * gfdmDy2D S (A₀ - Abar₀) (fun i ↦ A i - Abar i))) -
        χ * ((k₀ - kbar₀) * gfdmLap2D S Abar₀ Abar +
             k₀ * gfdmLap2D S (A₀ - Abar₀) (fun i ↦ A i - Abar i)) := by
  have hdxk := gfdmDx2D_sub_lin S k₀ kbar₀ k kbar
  have hdyk := gfdmDy2D_sub_lin S k₀ kbar₀ k kbar
  have hdxA := gfdmDx2D_sub_lin S A₀ Abar₀ A Abar
  have hdyA := gfdmDy2D_sub_lin S A₀ Abar₀ A Abar
  have hlapA := gfdmLap2D_sub_lin S A₀ Abar₀ A Abar
  rw [gfdmFlux2D_def, gfdmFlux2D_def]
  rw [← hdxk, ← hdyk, ← hdxA, ← hdyA, ← hlapA]
  ring

/-- 1D explicit GFDM scheme, where `gfdmDxx1D` represents
`-λ_{00} u_0 + ∑ λ_{i0} u_i` and `d : ℝ` is the technology diffusion coefficient. -/
def IsGFDMScheme1D (C : Cloud1D N s) (Δt χ δ d : ℝ) (f : ℝ → ℝ) (gA : ℝ → ℝ → ℝ)
    (kbar Abar : ℕ → Fin N → ℝ) : Prop :=
  ∀ n : ℕ, ∀ j : Fin N,
    (kbar (n + 1) j - kbar n j) / Δt =
      gfdmDxx1D (C.star j) (kbar n j) (C.nbrValues (kbar n) j) +
        gfdmFlux1D (C.star j) χ (kbar n j) (C.nbrValues (kbar n) j)
          (Abar n j) (C.nbrValues (Abar n) j) +
        Abar n j * f (kbar n j) - δ * kbar n j ∧
    (Abar (n + 1) j - Abar n j) / Δt =
      d * gfdmDxx1D (C.star j) (Abar n j) (C.nbrValues (Abar n) j) +
        Abar n j * gA (C.points j) (Abar n j)

/-- Definitional characterization of `IsGFDMScheme1D`. -/
theorem isGFDMScheme1D_def (C : Cloud1D N s) (Δt χ δ d : ℝ) (f : ℝ → ℝ) (gA : ℝ → ℝ → ℝ)
    (kbar Abar : ℕ → Fin N → ℝ) :
    IsGFDMScheme1D C Δt χ δ d f gA kbar Abar ↔
      ∀ n : ℕ, ∀ j : Fin N,
        (kbar (n + 1) j - kbar n j) / Δt =
          gfdmDxx1D (C.star j) (kbar n j) (C.nbrValues (kbar n) j) +
            gfdmFlux1D (C.star j) χ (kbar n j) (C.nbrValues (kbar n) j)
              (Abar n j) (C.nbrValues (Abar n) j) +
            Abar n j * f (kbar n j) - δ * kbar n j ∧
        (Abar (n + 1) j - Abar n j) / Δt =
          d * gfdmDxx1D (C.star j) (Abar n j) (C.nbrValues (Abar n) j) +
            Abar n j * gA (C.points j) (Abar n j) := by
  rw [IsGFDMScheme1D]

/-- 2D explicit GFDM scheme for `kbar` and `Abar`. -/
def IsGFDMScheme2D (C : Cloud2D N s) (Δt χ δ d : ℝ) (f : ℝ → ℝ)
    (gA : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (kbar Abar : ℕ → Fin N → ℝ) : Prop :=
  ∀ n : ℕ, ∀ j : Fin N,
    (kbar (n + 1) j - kbar n j) / Δt =
      gfdmLap2D (C.star j) (kbar n j) (C.nbrValues (kbar n) j) +
        gfdmFlux2D (C.star j) χ (kbar n j) (C.nbrValues (kbar n) j)
          (Abar n j) (C.nbrValues (Abar n) j) +
        Abar n j * f (kbar n j) - δ * kbar n j ∧
    (Abar (n + 1) j - Abar n j) / Δt =
      d * gfdmLap2D (C.star j) (Abar n j) (C.nbrValues (Abar n) j) +
        Abar n j * gA (C.points j) (Abar n j)

/-- Definitional characterization of `IsGFDMScheme2D`. -/
theorem isGFDMScheme2D_def (C : Cloud2D N s) (Δt χ δ d : ℝ) (f : ℝ → ℝ)
    (gA : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (kbar Abar : ℕ → Fin N → ℝ) :
    IsGFDMScheme2D C Δt χ δ d f gA kbar Abar ↔
      ∀ n : ℕ, ∀ j : Fin N,
        (kbar (n + 1) j - kbar n j) / Δt =
          gfdmLap2D (C.star j) (kbar n j) (C.nbrValues (kbar n) j) +
            gfdmFlux2D (C.star j) χ (kbar n j) (C.nbrValues (kbar n) j)
              (Abar n j) (C.nbrValues (Abar n) j) +
            Abar n j * f (kbar n j) - δ * kbar n j ∧
        (Abar (n + 1) j - Abar n j) / Δt =
          d * gfdmLap2D (C.star j) (Abar n j) (C.nbrValues (Abar n) j) +
            Abar n j * gA (C.points j) (Abar n j) := by
  rw [IsGFDMScheme2D]

/-- Explicit one-step capital update for `IsGFDMScheme2D`. -/
def gfdmNextK2D (C : Cloud2D N s) (Δt χ δ : ℝ) (f : ℝ → ℝ)
    (kCurr ACurr : Fin N → ℝ) (j : Fin N) : ℝ :=
  kCurr j + Δt * (
    gfdmLap2D (C.star j) (kCurr j) (C.nbrValues kCurr j) +
      gfdmFlux2D (C.star j) χ (kCurr j) (C.nbrValues kCurr j) (ACurr j) (C.nbrValues ACurr j) +
      ACurr j * f (kCurr j) - δ * kCurr j)

/-- Definitional characterization of `gfdmNextK2D`. -/
theorem gfdmNextK2D_def (C : Cloud2D N s) (Δt χ δ : ℝ) (f : ℝ → ℝ)
    (kCurr ACurr : Fin N → ℝ) (j : Fin N) :
    gfdmNextK2D C Δt χ δ f kCurr ACurr j =
      kCurr j + Δt * (
        gfdmLap2D (C.star j) (kCurr j) (C.nbrValues kCurr j) +
          gfdmFlux2D (C.star j) χ (kCurr j) (C.nbrValues kCurr j)
            (ACurr j) (C.nbrValues ACurr j) +
          ACurr j * f (kCurr j) - δ * kCurr j) := by
  rw [gfdmNextK2D]

/-- Explicit one-step technology update for `IsGFDMScheme2D`. -/
def gfdmNextA2D (C : Cloud2D N s) (Δt d : ℝ)
    (gA : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) (ACurr : Fin N → ℝ) (j : Fin N) : ℝ :=
  ACurr j + Δt * (d * gfdmLap2D (C.star j) (ACurr j) (C.nbrValues ACurr j) +
    ACurr j * gA (C.points j) (ACurr j))

/-- Definitional characterization of `gfdmNextA2D`. -/
theorem gfdmNextA2D_def (C : Cloud2D N s) (Δt d : ℝ)
    (gA : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) (ACurr : Fin N → ℝ) (j : Fin N) :
    gfdmNextA2D C Δt d gA ACurr j =
      ACurr j + Δt * (d * gfdmLap2D (C.star j) (ACurr j) (C.nbrValues ACurr j) +
        ACurr j * gA (C.points j) (ACurr j)) := by
  rw [gfdmNextA2D]

/-- Recursive time-marching orbit `(kbar n, Abar n)` generated by `gfdmNextK2D` and
`gfdmNextA2D`. -/
def gfdmOrbit2D (C : Cloud2D N s) (Δt χ δ d : ℝ) (f : ℝ → ℝ)
    (gA : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) (k₀ A₀ : Fin N → ℝ) :
    ℕ → (Fin N → ℝ) × (Fin N → ℝ)
  | 0 => (k₀, A₀)
  | n + 1 =>
    let prev := gfdmOrbit2D C Δt χ δ d f gA k₀ A₀ n
    (gfdmNextK2D C Δt χ δ f prev.1 prev.2, gfdmNextA2D C Δt d gA prev.2)

/-- Definitional characterization of `gfdmOrbit2D` at step `0`. -/
theorem gfdmOrbit2D_zero (C : Cloud2D N s) (Δt χ δ d : ℝ) (f : ℝ → ℝ)
    (gA : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) (k₀ A₀ : Fin N → ℝ) :
    gfdmOrbit2D C Δt χ δ d f gA k₀ A₀ 0 = (k₀, A₀) := by
  rw [gfdmOrbit2D]

/-- Definitional characterization of `gfdmOrbit2D` at step `n + 1`. -/
theorem gfdmOrbit2D_succ (C : Cloud2D N s) (Δt χ δ d : ℝ) (f : ℝ → ℝ)
    (gA : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) (k₀ A₀ : Fin N → ℝ) (n : ℕ) :
    gfdmOrbit2D C Δt χ δ d f gA k₀ A₀ (n + 1) =
      let prev := gfdmOrbit2D C Δt χ δ d f gA k₀ A₀ n
      (gfdmNextK2D C Δt χ δ f prev.1 prev.2, gfdmNextA2D C Δt d gA prev.2) := by
  rw [gfdmOrbit2D]

/-- The recursive orbit `gfdmOrbit2D` satisfies `IsGFDMScheme2D` whenever `Δt ≠ 0`. -/
theorem isGFDMScheme2D_gfdmOrbit2D (C : Cloud2D N s) {Δt : ℝ} (hΔt : Δt ≠ 0) (χ δ d : ℝ)
    (f : ℝ → ℝ) (gA : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) (k₀ A₀ : Fin N → ℝ) :
    IsGFDMScheme2D C Δt χ δ d f gA
      (fun n ↦ (gfdmOrbit2D C Δt χ δ d f gA k₀ A₀ n).1)
      (fun n ↦ (gfdmOrbit2D C Δt χ δ d f gA k₀ A₀ n).2) := by
  rw [isGFDMScheme2D_def]
  intro n j
  rw [gfdmOrbit2D_succ]
  dsimp only
  rw [gfdmNextK2D_def, gfdmNextA2D_def]
  constructor
  · rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hΔt]
  · rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hΔt]

end FluxAndSchemes

/-! ### 3. Forward Time Consistency and 2D Local Truncation Bounds -/

section Consistency

private lemma fderiv_real_mul (u : ℝ → ℝ) (x v : ℝ) :
    fderiv ℝ u x v = deriv u x * v := by
  rw [fderiv_eq_smul_deriv, smul_eq_mul, mul_comm]

private lemma fderiv2_real_mul (u : ℝ → ℝ) (z v₁ v₂ : ℝ) :
    fderiv ℝ (fderiv ℝ u) z v₁ v₂ = deriv (deriv u) z * v₁ * v₂ := by
  have hfd : fderiv ℝ u = fun y ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv u y) := by
    ext y
    simp [fderiv_eq_smul_deriv, smul_eq_mul, mul_comm]
  by_cases hd : DifferentiableAt ℝ (deriv u) z
  · rw [hfd]
    have hsmul : HasFDerivAt
        (fun y ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv u y))
        ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).comp
          (fderiv ℝ (deriv u) z)) z :=
      (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).hasFDerivAt.comp
        z hd.hasFDerivAt
    rw [hsmul.fderiv]
    simp [fderiv_eq_smul_deriv, smul_eq_mul]
    ring
  · have hnd : ¬ DifferentiableAt ℝ (fderiv ℝ u) z := by
      intro hdiff
      apply hd
      have hev : deriv u = fun y ↦ (fderiv ℝ u y) 1 := by
        ext y
        simp [fderiv_eq_smul_deriv]
      rw [hev]
      exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).differentiableAt).comp z hdiff
    rw [fderiv_zero_of_not_differentiableAt hnd, deriv_zero_of_not_differentiableAt hd]
    simp

/-- Forward-Euler time derivative truncation bound:
`|(u (t + Δt) - u t) / Δt - deriv u t| ≤ (M / 2) * |Δt|` for `C²` curves with `|u''| ≤ M`. -/
theorem abs_forwardDiff_sub_deriv_le {u : ℝ → ℝ} {M : ℝ} (hu : ContDiff ℝ 2 u)
    (hM : ∀ τ : ℝ, |deriv (deriv u) τ| ≤ M) (t : ℝ) {Δt : ℝ} (hΔt : Δt ≠ 0) :
    |(u (t + Δt) - u t) / Δt - deriv u t| ≤ (M / 2) * |Δt| := by
  have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hM t)
  have hnorm2 : ∀ z ∈ segment ℝ t (t + Δt), ‖fderiv ℝ (fderiv ℝ u) z‖ ≤ M := by
    intro z _
    refine ContinuousLinearMap.opNorm_le_bound _ hM_nn fun v₁ ↦ ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hM_nn (norm_nonneg v₁)) fun v₂ ↦ ?_
    rw [fderiv2_real_mul, Real.norm_eq_abs, abs_mul, abs_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    have hv2 : 0 ≤ |v₂| := abs_nonneg v₂
    have hzd : |deriv (deriv u) z| * |v₁| ≤ M * |v₁| :=
      mul_le_mul_of_nonneg_right (hM z) (abs_nonneg v₁)
    exact mul_le_mul_of_nonneg_right hzd hv2
  have hrem := Convex.norm_taylorRemainder_le_of_segment isOpen_univ hu.contDiffOn
    (Set.subset_univ _) hnorm2 (x := t + Δt) (y := t)
  rw [Convex.taylorRemainder_def, add_sub_cancel_left, fderiv_real_mul] at hrem
  have hΔt_pos : 0 < |Δt| := abs_pos.mpr hΔt
  have hquot : |(u (t + Δt) - u t) / Δt - deriv u t| =
      |u (t + Δt) - u t - deriv u t * Δt| / |Δt| := by
    rw [← abs_div]
    congr 1
    field_simp [hΔt]
  rw [hquot]
  calc |u (t + Δt) - u t - deriv u t * Δt| / |Δt|
      ≤ ((M / 2) * |Δt| ^ 2) / |Δt| := by
        rw [Real.norm_eq_abs, Real.norm_eq_abs] at hrem
        exact div_le_div_of_nonneg_right hrem hΔt_pos.le
    _ = (M / 2) * |Δt| := by
        field_simp [hΔt_pos.ne']

/-- Spatial truncation bound for the 2D discrete motility flux `gfdmFlux2D` approximating
`-div (χ k ∇A)` on `C³` fields over a `PosDef` 2D star (Remark 3.1). -/
theorem abs_gfdmFlux2D_sub_div_le {s : ℕ} {S : Star2D s} (hA : (normalMatrix2D S).PosDef)
    (χ : ℝ) {k A : EuclideanSpace ℝ (Fin 2) → ℝ} {Mk₃ MA₃ : ℝ}
    (hk : ContDiff ℝ 3 k) (hA3 : ContDiff ℝ 3 A)
    (hMk₃ : ∀ z : EuclideanSpace ℝ (Fin 2), ‖fderiv ℝ (fderiv ℝ (fderiv ℝ k)) z‖ ≤ Mk₃)
    (hMA₃ : ∀ z : EuclideanSpace ℝ (Fin 2), ‖fderiv ℝ (fderiv ℝ (fderiv ℝ A)) z‖ ≤ MA₃) :
    let ex := (Mk₃ / 6) * ∑ i : Fin s, |gfdmWeights2D S i 0| * ‖S.nodes i - S.center‖ ^ 3
    let ey := (Mk₃ / 6) * ∑ i : Fin s, |gfdmWeights2D S i 1| * ‖S.nodes i - S.center‖ ^ 3
    let fx := (MA₃ / 6) * ∑ i : Fin s, |gfdmWeights2D S i 0| * ‖S.nodes i - S.center‖ ^ 3
    let fy := (MA₃ / 6) * ∑ i : Fin s, |gfdmWeights2D S i 1| * ‖S.nodes i - S.center‖ ^ 3
    let fLap := (MA₃ / 6) * ∑ i : Fin s, |gfdmLapWeight2D S i| * ‖S.nodes i - S.center‖ ^ 3
    |gfdmFlux2D S χ (k S.center) (fun i ↦ k (S.nodes i))
        (A S.center) (fun i ↦ A (S.nodes i)) +
      div2D (fun y ↦ (χ * k y) • grad2D A y) S.center| ≤
      |χ| * (ex * |partialX A S.center| +
        |gfdmDx2D S (k S.center) (fun i ↦ k (S.nodes i))| * fx +
        (ey * |partialY A S.center| +
         |gfdmDy2D S (k S.center) (fun i ↦ k (S.nodes i))| * fy) +
        |k S.center| * fLap) := by
  intro ex ey fx fy fLap
  have hk_diff : DifferentiableAt ℝ k S.center :=
    (hk.contDiffAt.differentiableAt (by norm_num))
  have hA2 : ContDiff ℝ 2 A := hA3.of_le (by norm_num)
  have hA_diff2 : DifferentiableAt ℝ (fderiv ℝ A) S.center :=
    (hA2.contDiffAt.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hAx_diff : DifferentiableAt ℝ (partialX A) S.center := by
    have hfun : partialX A =
        fun y ↦ (ContinuousLinearMap.apply ℝ ℝ (basisVec2D 0)) (fderiv ℝ A y) :=
      funext (partialX_def A)
    rw [hfun]
    exact ((ContinuousLinearMap.apply ℝ ℝ (basisVec2D 0)).differentiableAt).comp S.center hA_diff2
  have hAy_diff : DifferentiableAt ℝ (partialY A) S.center := by
    have hfun : partialY A =
        fun y ↦ (ContinuousLinearMap.apply ℝ ℝ (basisVec2D 1)) (fderiv ℝ A y) :=
      funext (partialY_def A)
    rw [hfun]
    exact ((ContinuousLinearMap.apply ℝ ℝ (basisVec2D 1)).differentiableAt).comp S.center hA_diff2
  have hdiv := div2D_smul_grad2D_eq χ hk_diff hAx_diff hAy_diff
  set kdx := gfdmDx2D S (k S.center) (fun i ↦ k (S.nodes i))
  set kdy := gfdmDy2D S (k S.center) (fun i ↦ k (S.nodes i))
  set Adx := gfdmDx2D S (A S.center) (fun i ↦ A (S.nodes i))
  set Ady := gfdmDy2D S (A S.center) (fun i ↦ A (S.nodes i))
  set ALap := gfdmLap2D S (A S.center) (fun i ↦ A (S.nodes i))
  have hid : gfdmFlux2D S χ (k S.center) (fun i ↦ k (S.nodes i))
        (A S.center) (fun i ↦ A (S.nodes i)) +
      div2D (fun y ↦ (χ * k y) • grad2D A y) S.center =
      -χ * ((kdx - partialX k S.center) * partialX A S.center +
            kdx * (Adx - partialX A S.center) +
            ((kdy - partialY k S.center) * partialY A S.center +
             kdy * (Ady - partialY A S.center)) +
            k S.center * (ALap - laplacian2D A S.center)) := by
    rw [gfdmFlux2D_def, hdiv]
    ring
  rw [hid, abs_mul, abs_neg]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg χ)
  have hkx := abs_gfdmDx2D_sub_partialX_le hA hk hMk₃
  have hky := abs_gfdmDy2D_sub_partialY_le hA hk hMk₃
  have hAx := abs_gfdmDx2D_sub_partialX_le hA hA3 hMA₃
  have hAy := abs_gfdmDy2D_sub_partialY_le hA hA3 hMA₃
  have hAL := abs_gfdmLap2D_sub_laplacian2D_le hA hA3 hMA₃
  have h1 : |(kdx - partialX k S.center) * partialX A S.center| ≤ ex * |partialX A S.center| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hkx (abs_nonneg _)
  have h2 : |kdx * (Adx - partialX A S.center)| ≤ |kdx| * fx := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hAx (abs_nonneg _)
  have h3 : |(kdy - partialY k S.center) * partialY A S.center| ≤ ey * |partialY A S.center| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hky (abs_nonneg _)
  have h4 : |kdy * (Ady - partialY A S.center)| ≤ |kdy| * fy := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hAy (abs_nonneg _)
  have h5 : |k S.center * (ALap - laplacian2D A S.center)| ≤ |k S.center| * fLap := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hAL (abs_nonneg _)
  have htri := abs_add_le
    ((kdx - partialX k S.center) * partialX A S.center + kdx * (Adx - partialX A S.center) +
      ((kdy - partialY k S.center) * partialY A S.center + kdy * (Ady - partialY A S.center)))
    (k S.center * (ALap - laplacian2D A S.center))
  have htri2 := abs_add_le
    ((kdx - partialX k S.center) * partialX A S.center + kdx * (Adx - partialX A S.center))
    ((kdy - partialY k S.center) * partialY A S.center + kdy * (Ady - partialY A S.center))
  have htri3 := abs_add_le ((kdx - partialX k S.center) * partialX A S.center)
    (kdx * (Adx - partialX A S.center))
  have htri4 := abs_add_le ((kdy - partialY k S.center) * partialY A S.center)
    (kdy * (Ady - partialY A S.center))
  linarith

/-- Local truncation error consistency of the 2D explicit GFDM scheme with
`d = 0` for any classical solution of that is `C²` in time and `C³` in space. -/
theorem solow_2D_local_truncation_bound {N s : ℕ} {C : Cloud2D N s}
    (hPos : ∀ j : Fin N, (normalMatrix2D (C.star j)).PosDef)
    {L T χ δ : ℝ} {f : ℝ → ℝ} {gA : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    {k₀ A₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {k A : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    (hsol : IsSolowClassicalSolution2D L T χ δ f gA k₀ A₀ k A)
    {Δt : ℝ} (hΔt_pos : 0 < Δt)
    (hk_t : ∀ x, ContDiff ℝ 2 (fun t ↦ k x t))
    (hA_t : ∀ x, ContDiff ℝ 2 (fun t ↦ A x t))
    (hk_x : ∀ t, ContDiff ℝ 3 (fun x ↦ k x t))
    (hA_x : ∀ t, ContDiff ℝ 3 (fun x ↦ A x t))
    {Mkt MAt Mkx MAx : ℝ}
    (hMkt : ∀ x τ, |deriv (deriv (fun s ↦ k x s)) τ| ≤ Mkt)
    (hMAt : ∀ x τ, |deriv (deriv (fun s ↦ A x s)) τ| ≤ MAt)
    (hMkx : ∀ t z, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fun x ↦ k x t))) z‖ ≤ Mkx)
    (hMAx : ∀ t z, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fun x ↦ A x t))) z‖ ≤ MAx)
    {n : ℕ} (hn_pos : 0 < n) (hnT : (n : ℝ) * Δt ≤ T)
    (j : Fin N) (hj_int : C.points j ∈ squareInterior L) :
    let tn := (n : ℝ) * Δt
    let kGrid : ℕ → Fin N → ℝ := fun m p ↦ k (C.points p) ((m : ℝ) * Δt)
    let AGrid : ℕ → Fin N → ℝ := fun m p ↦ A (C.points p) ((m : ℝ) * Δt)
    |(AGrid (n + 1) j - AGrid n j) / Δt - AGrid n j * gA (C.points j) (AGrid n j)| ≤
      (MAt / 2) * Δt ∧
    |(kGrid (n + 1) j - kGrid n j) / Δt -
      (gfdmLap2D (C.star j) (kGrid n j) (C.nbrValues (kGrid n) j) +
        gfdmFlux2D (C.star j) χ (kGrid n j) (C.nbrValues (kGrid n) j)
          (AGrid n j) (C.nbrValues (AGrid n) j) +
        AGrid n j * f (kGrid n j) - δ * kGrid n j)| ≤
      (Mkt / 2) * Δt +
      (Mkx / 6) * ∑ i : Fin s,
        |gfdmLapWeight2D (C.star j) i| * ‖(C.star j).nodes i - (C.star j).center‖ ^ 3 +
      |χ| * (((Mkx / 6) * ∑ i : Fin s,
          |gfdmWeights2D (C.star j) i 0| * ‖(C.star j).nodes i - (C.star j).center‖ ^ 3) *
          |partialX (fun y ↦ A y tn) (C.points j)| +
        |gfdmDx2D (C.star j) (kGrid n j) (C.nbrValues (kGrid n) j)| *
          ((MAx / 6) * ∑ i : Fin s,
            |gfdmWeights2D (C.star j) i 0| * ‖(C.star j).nodes i - (C.star j).center‖ ^ 3) +
        (((Mkx / 6) * ∑ i : Fin s,
          |gfdmWeights2D (C.star j) i 1| * ‖(C.star j).nodes i - (C.star j).center‖ ^ 3) *
          |partialY (fun y ↦ A y tn) (C.points j)| +
         |gfdmDy2D (C.star j) (kGrid n j) (C.nbrValues (kGrid n) j)| *
          ((MAx / 6) * ∑ i : Fin s,
            |gfdmWeights2D (C.star j) i 1| * ‖(C.star j).nodes i - (C.star j).center‖ ^ 3)) +
        |kGrid n j| * ((MAx / 6) * ∑ i : Fin s,
          |gfdmLapWeight2D (C.star j) i| * ‖(C.star j).nodes i - (C.star j).center‖ ^ 3)) := by
  intro tn kGrid AGrid
  have htn_Ioc : tn ∈ Set.Ioc 0 T := by
    refine ⟨mul_pos (Nat.cast_pos.mpr hn_pos) hΔt_pos, hnT⟩
  have hj_dom : C.points j ∈ squareDomain L := by
    rw [mem_squareInterior_iff] at hj_int
    rw [mem_squareDomain_iff]
    exact ⟨Set.Ioo_subset_Icc_self hj_int.1, Set.Ioo_subset_Icc_self hj_int.2⟩
  rw [isSolowClassicalSolution2D_def] at hsol
  rcases hsol with ⟨hk_pde, hA_ode, _, _⟩
  have hk_at := (hk_pde (C.points j) hj_int tn htn_Ioc).2.2.2
  have hA_at := hA_ode (C.points j) hj_dom tn htn_Ioc
  have hsucc : ((n + 1 : ℕ) : ℝ) * Δt = tn + Δt := by
    push_cast
    ring
  constructor
  · have htA := abs_forwardDiff_sub_deriv_le (hA_t (C.points j)) (hMAt (C.points j)) tn
      hΔt_pos.ne'
    rw [hA_at.deriv, abs_of_pos hΔt_pos] at htA
    simpa only [AGrid, hsucc] using htA
  · have htk := abs_forwardDiff_sub_deriv_le (hk_t (C.points j)) (hMkt (C.points j)) tn
      hΔt_pos.ne'
    rw [hk_at.deriv, abs_of_pos hΔt_pos] at htk
    have hLap := abs_gfdmLap2D_sub_laplacian2D_le (hPos j) (hk_x tn) (hMkx tn)
    have hFlux := abs_gfdmFlux2D_sub_div_le (hPos j) χ (hk_x tn) (hA_x tn) (hMkx tn) (hMAx tn)
    dsimp only at hLap hFlux
    have hnbr_k : C.nbrValues (kGrid n) j = fun i ↦ k ((C.star j).nodes i) tn := by
      ext i
      simp [kGrid, tn]
    have hnbr_A : C.nbrValues (AGrid n) j = fun i ↦ A ((C.star j).nodes i) tn := by
      ext i
      simp [AGrid, tn]
    have hk_eq : (kGrid (n + 1) j - kGrid n j) / Δt -
        (gfdmLap2D (C.star j) (kGrid n j) (C.nbrValues (kGrid n) j) +
          gfdmFlux2D (C.star j) χ (kGrid n j) (C.nbrValues (kGrid n) j)
            (AGrid n j) (C.nbrValues (AGrid n) j) +
          AGrid n j * f (kGrid n j) - δ * kGrid n j) =
        ((k (C.points j) (tn + Δt) - k (C.points j) tn) / Δt -
          (laplacian2D (fun y ↦ k y tn) (C.points j) -
            div2D (fun y ↦ (χ * k y tn) • grad2D (fun z ↦ A z tn) y) (C.points j) +
            A (C.points j) tn * f (k (C.points j) tn) - δ * k (C.points j) tn)) -
        (gfdmLap2D (C.star j) (k (C.points j) tn) (fun i ↦ k ((C.star j).nodes i) tn) -
          laplacian2D (fun y ↦ k y tn) (C.points j)) -
        (gfdmFlux2D (C.star j) χ (k (C.points j) tn) (fun i ↦ k ((C.star j).nodes i) tn)
            (A (C.points j) tn) (fun i ↦ A ((C.star j).nodes i) tn) +
          div2D (fun y ↦ (χ * k y tn) • grad2D (fun z ↦ A z tn) y) (C.points j)) := by
      dsimp only [kGrid, AGrid, tn]
      rw [hnbr_k, hnbr_A, hsucc]
      ring
    rw [hk_eq]
    have htri1 := abs_sub
      ((k (C.points j) (tn + Δt) - k (C.points j) tn) / Δt -
        (laplacian2D (fun y ↦ k y tn) (C.points j) -
          div2D (fun y ↦ (χ * k y tn) • grad2D (fun z ↦ A z tn) y) (C.points j) +
          A (C.points j) tn * f (k (C.points j) tn) - δ * k (C.points j) tn) -
        (gfdmLap2D (C.star j) (k (C.points j) tn) (fun i ↦ k ((C.star j).nodes i) tn) -
          laplacian2D (fun y ↦ k y tn) (C.points j)))
      (gfdmFlux2D (C.star j) χ (k (C.points j) tn) (fun i ↦ k ((C.star j).nodes i) tn)
          (A (C.points j) tn) (fun i ↦ A ((C.star j).nodes i) tn) +
        div2D (fun y ↦ (χ * k y tn) • grad2D (fun z ↦ A z tn) y) (C.points j))
    have htri2 := abs_sub
      ((k (C.points j) (tn + Δt) - k (C.points j) tn) / Δt -
        (laplacian2D (fun y ↦ k y tn) (C.points j) -
          div2D (fun y ↦ (χ * k y tn) • grad2D (fun z ↦ A z tn) y) (C.points j) +
          A (C.points j) tn * f (k (C.points j) tn) - δ * k (C.points j) tn))
      (gfdmLap2D (C.star j) (k (C.points j) tn) (fun i ↦ k ((C.star j).nodes i) tn) -
        laplacian2D (fun y ↦ k y tn) (C.points j))
    rw [hnbr_k]
    dsimp only [kGrid, AGrid, tn] at htk hLap hFlux htri1 htri2 ⊢
    simp only [Cloud2D.star_center] at hLap hFlux ⊢
    linarith

end Consistency

end

end Papers.arxiv_2402_02197
