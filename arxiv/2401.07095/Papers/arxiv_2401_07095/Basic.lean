module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. A. Kon'kov, A. E. Shishkov, "On global
   solutions of quasilinear second-order elliptic inequalities", arXiv:2401.07095 (v4),
   https://arxiv.org/abs/2401.07095. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.EllipticPDE.CaratheodoryKato
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import TauCeti.Analysis.Calculus.BumpFunction.Convolution

/-!
# Global Elliptic Supersolutions, Essential Infima, and Sublevel Truncations

Under standard Lean axioms, this module formalizes the foundational definitions and basic
properties from Section 1 (together with the sublevel truncation notation from Section 3) of
Kon'kov–Shishkov (`arXiv:2401.07095v4`):

1. **Global supersolutions and the `p`-Laplace operator**: `pLaplaceOp` (`ξ ↦ ‖ξ‖^(p - 2) ξ`)
   with Carathéodory `p`-ellipticity; `IsGlobalSupersol` for nonnegative weak solutions of
   `-div A(x, ∇u) ≥ f(u)` in `ℝ^[N]`, `IsGlobalPLaplaceSupersol` for `-Δ_p u ≥ f(u)`, and
   `IsGlobalHomogSupersol` for `-div A(x, ∇u) ≥ 0`, with congruence and right-hand-side
   monotonicity lemmas.
2. **Essential infima**: `essInfUniv` on `ℝ^[N]`, `essInfSet` on subsets `S ⊆ ℝ^[N]`, and
   `essInfBall` on Euclidean balls, including upper boundedness, attainment a.e., shifting a
   global supersolution by `essInfUniv u` to achieve `essInfUniv (u - α) = 0`, and set
   monotonicity.
3. **Sublevel sets and constant truncations**: `sublevelSet ε u = {x | u x < ε}` and
   `sublevelTrunc ε u = min u ε`, with indicator decomposition and equality of `essInfBall` of
   `sublevelTrunc ε u` with `essInfSet` of `u` on `sublevelSet ε u ∩ B`.
4. **Non-vacuity witnesses**: `u ≡ 0` is a global supersolution when `f 0 = 0`, while `u ≡ 1` is
   not a global `p`-Laplace supersolution for `f ≡ 1`.

## Main declarations

* `Papers.«arxiv-2401.07095».pLaplaceOp`,
  `Papers.«arxiv-2401.07095».isCaratheodoryPElliptic_pLaplaceOp`
* `Papers.«arxiv-2401.07095».IsGlobalSupersol`,
  `Papers.«arxiv-2401.07095».IsGlobalSupersol.congr_ae`,
  `Papers.«arxiv-2401.07095».IsGlobalSupersol.of_le_rhs`,
  `Papers.«arxiv-2401.07095».IsGlobalPLaplaceSupersol`,
  `Papers.«arxiv-2401.07095».IsGlobalHomogSupersol`,
  `Papers.«arxiv-2401.07095».IsGlobalSupersol.to_homog`
* `Papers.«arxiv-2401.07095».essInfUniv`, `Papers.«arxiv-2401.07095».essInfSet`,
  `Papers.«arxiv-2401.07095».essInfBall`,
  `Papers.«arxiv-2401.07095».IsGlobalSupersol.shift_essInfUniv`
* `Papers.«arxiv-2401.07095».sublevelSet`, `Papers.«arxiv-2401.07095».sublevelTrunc`,
  `Papers.«arxiv-2401.07095».essInfBall_sublevelTrunc_eq_sublevelSet`
* `Papers.«arxiv-2401.07095».isGlobalSupersol_zero`,
  `Papers.«arxiv-2401.07095».not_isGlobalSupersol_const_one_of_pos`

## Source correspondence

* `main.tex` (`arXiv:2401.07095v4`) Section 1 (`\label{1.1g}`,
  `\label{1.1p}`, `\label{1.2}`, `\label{1.3}`, `\label{1.4}`) and Section 3 (`\label{C3.1}`,
  `\label{PT2.1}`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions Gradient InnerProductSpace

namespace Papers.arxiv_2401_07095

local notation "ℝ^[" N "]" => EuclideanSpace ℝ (Fin N)

/-! ### 1. The `p`-Laplace operator and global supersolutions -/

section GlobalSupersolutions

/-- The autonomous `p`-Laplace vector field `(x, ξ) ↦ ‖ξ‖ ^ (p - 2) • ξ` on `ℝ^[N]`. -/
def pLaplaceOp (N : ℕ) (p : ℝ) : ℝ^[N] → ℝ^[N] → ℝ^[N] :=
  fun _ ξ ↦ ‖ξ‖ ^ (p - 2) • ξ

/-- Definitional equality for `pLaplaceOp`. -/
theorem pLaplaceOp_def (N : ℕ) (p : ℝ) :
    pLaplaceOp N p = fun _ ξ ↦ ‖ξ‖ ^ (p - 2) • ξ := by rfl

/-- Pointwise evaluation of `pLaplaceOp`. -/
@[simp, grind =]
theorem pLaplaceOp_apply (N : ℕ) (p : ℝ) (x ξ : ℝ^[N]) :
    pLaplaceOp N p x ξ = ‖ξ‖ ^ (p - 2) • ξ := by rfl

/-- The `p`-Laplace vector field vanishes at `ξ = 0`. -/
theorem pLaplaceOp_zero (N : ℕ) (p : ℝ) (x : ℝ^[N]) :
    pLaplaceOp N p x 0 = 0 := by
  simp [pLaplaceOp]

/-- For `1 < p`, `pLaplaceOp N p` is Carathéodory `p`-elliptic on any set `Ω ⊆ ℝ^[N]` with
constants `C₁ = 1` and `C₂ = 1`. -/
theorem isCaratheodoryPElliptic_pLaplaceOp {N : ℕ} (Ω : Set ℝ^[N]) {p : ℝ} (hp : 1 < p) :
    EllipticPDE.IsCaratheodoryPElliptic Ω (pLaplaceOp N p) p 1 1 := by
  simpa only [pLaplaceOp_def] using EllipticPDE.isCaratheodoryPElliptic_pLaplace Ω hp

/-- Nonnegative global weak supersolution of `-div A(x, ∇u) ≥ f(u)` in `ℝ^[N]`:
`u ≥ 0` a.e. on `ℝ^[N]` and `u` satisfies the Carathéodory elliptic supersolution inequality on
the whole space `⊤ : Opens ℝ^[N]` with right-hand side `x ↦ f (u x)`. -/
def IsGlobalSupersol {N : ℕ} (A : ℝ^[N] → ℝ^[N] → ℝ^[N]) (p : ℝ) (f : ℝ → ℝ)
    (u : ℝ^[N] → ℝ) (grad_u : ℝ^[N] → ℝ^[N]) : Prop :=
  (∀ᵐ x ∂volume, 0 ≤ u x) ∧
    EllipticPDE.IsCaratheodoryEllipticSupersol (⊤ : Opens ℝ^[N]) A p u grad_u
      (fun x ↦ f (u x))

/-- Definitional equality for `IsGlobalSupersol`. -/
theorem isGlobalSupersol_def {N : ℕ} (A : ℝ^[N] → ℝ^[N] → ℝ^[N]) (p : ℝ) (f : ℝ → ℝ)
    (u : ℝ^[N] → ℝ) (grad_u : ℝ^[N] → ℝ^[N]) :
    IsGlobalSupersol A p f u grad_u =
      ((∀ᵐ x ∂volume, 0 ≤ u x) ∧
        EllipticPDE.IsCaratheodoryEllipticSupersol (⊤ : Opens ℝ^[N]) A p u grad_u
          (fun x ↦ f (u x))) := by rfl

/-- Characterization of `IsGlobalSupersol`. -/
@[simp, grind =]
theorem isGlobalSupersol_iff {N : ℕ} {A : ℝ^[N] → ℝ^[N] → ℝ^[N]} {p : ℝ} {f : ℝ → ℝ}
    {u : ℝ^[N] → ℝ} {grad_u : ℝ^[N] → ℝ^[N]} :
    IsGlobalSupersol A p f u grad_u ↔
      (∀ᵐ x ∂volume, 0 ≤ u x) ∧
        EllipticPDE.IsCaratheodoryEllipticSupersol (⊤ : Opens ℝ^[N]) A p u grad_u
          (fun x ↦ f (u x)) := by rfl

/-- Almost-everywhere congruence of `IsGlobalSupersol` in `(u, grad_u)`. -/
theorem IsGlobalSupersol.congr_ae {N : ℕ} {A : ℝ^[N] → ℝ^[N] → ℝ^[N]} {p : ℝ} {f : ℝ → ℝ}
    {u₁ u₂ : ℝ^[N] → ℝ} {g₁ g₂ : ℝ^[N] → ℝ^[N]} (h : IsGlobalSupersol A p f u₁ g₁)
    (hu : u₁ =ᵐ[volume] u₂) (hg : g₁ =ᵐ[volume] g₂) :
    IsGlobalSupersol A p f u₂ g₂ := by
  have hu_top : u₁ =ᵐ[volume.restrict ((⊤ : Opens ℝ^[N]) : Set ℝ^[N])] u₂ := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using hu
  have hg_top : g₁ =ᵐ[volume.restrict ((⊤ : Opens ℝ^[N]) : Set ℝ^[N])] g₂ := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using hg
  have hf_top : (fun x ↦ f (u₁ x)) =ᵐ[volume.restrict ((⊤ : Opens ℝ^[N]) : Set ℝ^[N])]
      fun x ↦ f (u₂ x) :=
    hu_top.mono fun _ hx ↦ congrArg f hx
  refine ⟨?_, h.2.congr_ae hu_top hg_top hf_top⟩
  filter_upwards [h.1, hu] with x h0 hx
  exact hx ▸ h0

/-- Decreasing the nonlinearity on `[0, ∞)` preserves `IsGlobalSupersol` whenever `g ∘ u`
is locally integrable. -/
theorem IsGlobalSupersol.of_le_rhs {N : ℕ} {A : ℝ^[N] → ℝ^[N] → ℝ^[N]} {p : ℝ}
    {f g : ℝ → ℝ} {u : ℝ^[N] → ℝ} {grad_u : ℝ^[N] → ℝ^[N]}
    (h : IsGlobalSupersol A p f u grad_u) (hgf : ∀ t ≥ 0, g t ≤ f t)
    (hg_loc : LocallyIntegrable (g ∘ u) volume) :
    IsGlobalSupersol A p g u grad_u := by
  have hsup := EllipticPDE.isCaratheodoryEllipticSupersol_iff.mp h.2
  refine ⟨h.1, EllipticPDE.isCaratheodoryEllipticSupersol_iff.mpr
    ⟨hsup.1, hg_loc.locallyIntegrableOn _, fun φ hφ ↦ ?_⟩⟩
  obtain ⟨hiA, hif, hle⟩ := hsup.2.2 φ hφ
  have hig : Integrable (fun x ↦ g (u x) * φ x)
      (volume.restrict ((⊤ : Opens ℝ^[N]) : Set ℝ^[N])) := by
    have hsmul := (φ.integrable_smul (hg_loc.locallyIntegrableOn _)).integrableOn
      (s := ((⊤ : Opens ℝ^[N]) : Set ℝ^[N]))
    rw [IntegrableOn] at hsmul
    simpa only [Function.comp_apply, smul_eq_mul, mul_comm] using hsmul
  refine ⟨hiA, hig, ?_⟩
  have hae_le : (fun x ↦ g (u x) * φ x) ≤ᵐ[volume.restrict ((⊤ : Opens ℝ^[N]) : Set ℝ^[N])]
      fun x ↦ f (u x) * φ x := by
    have hnn_top : ∀ᵐ x ∂(volume.restrict ((⊤ : Opens ℝ^[N]) : Set ℝ^[N])), 0 ≤ u x := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using h.1
    filter_upwards [hnn_top] with x hx0
    exact mul_le_mul_of_nonneg_right (hgf (u x) hx0) (hφ x)
  exact (integral_mono_ae hig hif hae_le).trans hle

/-- Nonnegative global weak supersolution of `-Δ_p u ≥ f(u)` in `ℝ^[N]`. -/
def IsGlobalPLaplaceSupersol {N : ℕ} (p : ℝ) (f : ℝ → ℝ) (u : ℝ^[N] → ℝ)
    (grad_u : ℝ^[N] → ℝ^[N]) : Prop :=
  IsGlobalSupersol (pLaplaceOp N p) p f u grad_u

/-- Definitional equality for `IsGlobalPLaplaceSupersol`. -/
theorem isGlobalPLaplaceSupersol_def {N : ℕ} (p : ℝ) (f : ℝ → ℝ) (u : ℝ^[N] → ℝ)
    (grad_u : ℝ^[N] → ℝ^[N]) :
    IsGlobalPLaplaceSupersol p f u grad_u =
      IsGlobalSupersol (pLaplaceOp N p) p f u grad_u := by rfl

/-- Characterization of `IsGlobalPLaplaceSupersol`. -/
@[simp, grind =]
theorem isGlobalPLaplaceSupersol_iff {N : ℕ} {p : ℝ} {f : ℝ → ℝ} {u : ℝ^[N] → ℝ}
    {grad_u : ℝ^[N] → ℝ^[N]} :
    IsGlobalPLaplaceSupersol p f u grad_u ↔
      IsGlobalSupersol (pLaplaceOp N p) p f u grad_u := by rfl

/-- Nonnegative global weak supersolution of the homogeneous inequality `-div A(x, ∇u) ≥ 0` in
`ℝ^[N]`. -/
def IsGlobalHomogSupersol {N : ℕ} (A : ℝ^[N] → ℝ^[N] → ℝ^[N]) (p : ℝ) (u : ℝ^[N] → ℝ)
    (grad_u : ℝ^[N] → ℝ^[N]) : Prop :=
  (∀ᵐ x ∂volume, 0 ≤ u x) ∧
    EllipticPDE.IsCaratheodoryEllipticSupersol (⊤ : Opens ℝ^[N]) A p u grad_u 0

/-- Definitional equality for `IsGlobalHomogSupersol`. -/
theorem isGlobalHomogSupersol_def {N : ℕ} (A : ℝ^[N] → ℝ^[N] → ℝ^[N]) (p : ℝ)
    (u : ℝ^[N] → ℝ) (grad_u : ℝ^[N] → ℝ^[N]) :
    IsGlobalHomogSupersol A p u grad_u =
      ((∀ᵐ x ∂volume, 0 ≤ u x) ∧
        EllipticPDE.IsCaratheodoryEllipticSupersol (⊤ : Opens ℝ^[N]) A p u grad_u 0) := by rfl

/-- Characterization of `IsGlobalHomogSupersol`. -/
@[simp, grind =]
theorem isGlobalHomogSupersol_iff {N : ℕ} {A : ℝ^[N] → ℝ^[N] → ℝ^[N]} {p : ℝ}
    {u : ℝ^[N] → ℝ} {grad_u : ℝ^[N] → ℝ^[N]} :
    IsGlobalHomogSupersol A p u grad_u ↔
      (∀ᵐ x ∂volume, 0 ≤ u x) ∧
        EllipticPDE.IsCaratheodoryEllipticSupersol (⊤ : Opens ℝ^[N]) A p u grad_u 0 := by rfl

/-- Almost-everywhere congruence of `IsGlobalHomogSupersol` in `(u, grad_u)`. -/
theorem IsGlobalHomogSupersol.congr_ae {N : ℕ} {A : ℝ^[N] → ℝ^[N] → ℝ^[N]} {p : ℝ}
    {u₁ u₂ : ℝ^[N] → ℝ} {g₁ g₂ : ℝ^[N] → ℝ^[N]} (h : IsGlobalHomogSupersol A p u₁ g₁)
    (hu : u₁ =ᵐ[volume] u₂) (hg : g₁ =ᵐ[volume] g₂) :
    IsGlobalHomogSupersol A p u₂ g₂ := by
  have hu_top : u₁ =ᵐ[volume.restrict ((⊤ : Opens ℝ^[N]) : Set ℝ^[N])] u₂ := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using hu
  have hg_top : g₁ =ᵐ[volume.restrict ((⊤ : Opens ℝ^[N]) : Set ℝ^[N])] g₂ := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using hg
  refine ⟨?_, h.2.congr_ae hu_top hg_top EventuallyEq.rfl⟩
  filter_upwards [h.1, hu] with x h0 hx
  exact hx ▸ h0

/-- A nonnegative global supersolution of `-div A(x, ∇u) ≥ f(u)` with `f ≥ 0` on `[0, ∞)` is a
homogeneous global supersolution `-div A(x, ∇u) ≥ 0`. -/
theorem IsGlobalSupersol.to_homog {N : ℕ} {A : ℝ^[N] → ℝ^[N] → ℝ^[N]} {p : ℝ} {f : ℝ → ℝ}
    {u : ℝ^[N] → ℝ} {grad_u : ℝ^[N] → ℝ^[N]} (h : IsGlobalSupersol A p f u grad_u)
    (hf : ∀ t ≥ 0, 0 ≤ f t) :
    IsGlobalHomogSupersol A p u grad_u :=
  h.of_le_rhs hf locallyIntegrable_zero

end GlobalSupersolutions

/-! ### 2. Essential infima on `ℝ^[N]`, measurable/arbitrary subsets, and balls -/

section EssentialInfima

/-- Essential infimum of `u : ℝ^[N] → ℝ` over `ℝ^[N]` with respect to Lebesgue measure,
abbreviating `MeasureTheory.essInf u volume`. -/
abbrev essInfUniv {N : ℕ} (u : ℝ^[N] → ℝ) : ℝ :=
  essInf u volume

/-- Definitional equality identifying `essInfUniv u` with `MeasureTheory.essInf u volume`. -/
theorem essInfUniv_eq_essInf {N : ℕ} (u : ℝ^[N] → ℝ) :
    essInfUniv u = essInf u volume := by rfl

/-- Supremum characterization of `essInfUniv`. -/
theorem essInfUniv_def {N : ℕ} (u : ℝ^[N] → ℝ) :
    essInfUniv u = sSup {c : ℝ | ∀ᵐ x ∂volume, c ≤ u x} :=
  Filter.liminf_eq

/-- Essential infimum of `u : ℝ^[N] → ℝ` on a subset `S ⊆ ℝ^[N]` with respect to Lebesgue
measure restricted to `S`, abbreviating `MeasureTheory.essInf u (volume.restrict S)`. -/
abbrev essInfSet {N : ℕ} (S : Set ℝ^[N]) (u : ℝ^[N] → ℝ) : ℝ :=
  essInf u (volume.restrict S)

/-- Definitional equality identifying `essInfSet S u` with
`MeasureTheory.essInf u (volume.restrict S)`. -/
theorem essInfSet_eq_essInf {N : ℕ} (S : Set ℝ^[N]) (u : ℝ^[N] → ℝ) :
    essInfSet S u = essInf u (volume.restrict S) := by rfl

/-- Supremum characterization of `essInfSet`. -/
theorem essInfSet_def {N : ℕ} (S : Set ℝ^[N]) (u : ℝ^[N] → ℝ) :
    essInfSet S u = sSup {c : ℝ | ∀ᵐ x ∂(volume.restrict S), c ≤ u x} :=
  Filter.liminf_eq

/-- Essential infimum of `u : ℝ^[N] → ℝ` on the open Euclidean ball `Metric.ball x₀ r`. -/
abbrev essInfBall {N : ℕ} (x₀ : ℝ^[N]) (r : ℝ) (u : ℝ^[N] → ℝ) : ℝ :=
  essInfSet (Metric.ball x₀ r) u

/-- Definitional equality for `essInfBall`. -/
theorem essInfBall_def {N : ℕ} (x₀ : ℝ^[N]) (r : ℝ) (u : ℝ^[N] → ℝ) :
    essInfBall x₀ r u = essInfSet (Metric.ball x₀ r) u := by rfl

/-- `essInfUniv u` equals `essInfSet Set.univ u`. -/
theorem essInfUniv_eq_essInfSet_univ {N : ℕ} (u : ℝ^[N] → ℝ) :
    essInfUniv u = essInfSet Set.univ u := by
  simp only [essInfUniv_def, essInfSet_def, Measure.restrict_univ]

/-- Whenever `volume S ≠ 0`, the set of essential lower bounds of `u` on `S` is bounded above. -/
theorem bddAbove_essInfSet {N : ℕ} {S : Set ℝ^[N]} (hS : volume S ≠ 0) (u : ℝ^[N] → ℝ) :
    BddAbove {c : ℝ | ∀ᵐ x ∂(volume.restrict S), c ≤ u x} := by
  by_contra hnb
  have hnat : ∀ n : ℕ, ∀ᵐ x ∂(volume.restrict S), (n : ℝ) ≤ u x := fun n ↦ by
    obtain ⟨c, hc, hnc⟩ := not_bddAbove_iff.mp hnb (n : ℝ)
    exact hc.mono fun _ hx ↦ hnc.le.trans hx
  have : (ae (volume.restrict S)).NeBot := ae_neBot.mpr (mt Measure.restrict_eq_zero.mp hS)
  obtain ⟨x, hx⟩ := (ae_all_iff.mpr hnat).exists
  obtain ⟨n, hn⟩ := exists_nat_gt (u x)
  exact hn.not_ge (hx n)

/-- If `u ≥ 0` a.e. on `S`, the set of essential lower bounds of `u` on `S` is nonempty. -/
theorem nonempty_essInfSet_of_ae_nonneg {N : ℕ} {S : Set ℝ^[N]} {u : ℝ^[N] → ℝ}
    (hu : ∀ᵐ x ∂(volume.restrict S), 0 ≤ u x) :
    {c : ℝ | ∀ᵐ x ∂(volume.restrict S), c ≤ u x}.Nonempty :=
  ⟨0, hu⟩

/-- Whenever the set of essential lower bounds of `u` on `S` is nonempty, `essInfSet S u ≤ u x`
holds almost everywhere on `S`. -/
theorem essInfSet_ae_le {N : ℕ} {S : Set ℝ^[N]} {u : ℝ^[N] → ℝ}
    (hne : {c : ℝ | ∀ᵐ x ∂(volume.restrict S), c ≤ u x}.Nonempty) :
    ∀ᵐ x ∂(volume.restrict S), essInfSet S u ≤ u x := by
  have hnat : ∀ n : ℕ, ∀ᵐ x ∂(volume.restrict S),
      essInfSet S u - ((n : ℝ) + 1)⁻¹ ≤ u x := fun n ↦ by
    have hlt : essInfSet S u - ((n : ℝ) + 1)⁻¹ <
        sSup {c : ℝ | ∀ᵐ x ∂(volume.restrict S), c ≤ u x} := by
      rw [essInfSet_def]
      have : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
      linarith
    obtain ⟨c, hc, hnc⟩ := exists_lt_of_lt_csSup hne hlt
    exact (Set.mem_ofPred_eq.mp hc).mono fun _ hx ↦ hnc.le.trans hx
  filter_upwards [ae_all_iff.mpr hnat] with x hx
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  have h1 := hx n
  rw [one_div] at hn
  linarith

/-- If `u ≥ 0` a.e. on `S`, then `essInfSet S u ≤ u x` a.e. on `S`. -/
theorem essInfSet_ae_le_of_ae_nonneg {N : ℕ} {S : Set ℝ^[N]}
    {u : ℝ^[N] → ℝ} (hu : ∀ᵐ x ∂(volume.restrict S), 0 ≤ u x) :
    ∀ᵐ x ∂(volume.restrict S), essInfSet S u ≤ u x :=
  essInfSet_ae_le (nonempty_essInfSet_of_ae_nonneg hu)

/-- Characterization of lower bounds on `essInfSet S u` when `volume S ≠ 0` and the set of
essential lower bounds is nonempty. -/
theorem le_essInfSet_iff {N : ℕ} {S : Set ℝ^[N]} (hS : volume S ≠ 0) {u : ℝ^[N] → ℝ}
    (hne : {c : ℝ | ∀ᵐ x ∂(volume.restrict S), c ≤ u x}.Nonempty) {c : ℝ} :
    c ≤ essInfSet S u ↔ ∀ᵐ x ∂(volume.restrict S), c ≤ u x :=
  ⟨fun h ↦ (essInfSet_ae_le hne).mono fun _ hx ↦ h.trans hx,
    fun h ↦ le_csSup (bddAbove_essInfSet hS u) (Set.mem_ofPred.mpr h)⟩

/-- Characterization of lower bounds on `essInfSet S u` when `volume S ≠ 0` and `u ≥ 0` a.e. on
`S`. -/
theorem le_essInfSet_iff_of_ae_nonneg {N : ℕ} {S : Set ℝ^[N]} (hS : volume S ≠ 0)
    {u : ℝ^[N] → ℝ} (hu : ∀ᵐ x ∂(volume.restrict S), 0 ≤ u x) {c : ℝ} :
    c ≤ essInfSet S u ↔ ∀ᵐ x ∂(volume.restrict S), c ≤ u x :=
  le_essInfSet_iff hS (nonempty_essInfSet_of_ae_nonneg hu)

/-- Nonnegativity of `essInfSet S u` when `volume S ≠ 0` and `u ≥ 0` a.e. on `S`. -/
theorem essInfSet_nonneg_of_ae_nonneg {N : ℕ} {S : Set ℝ^[N]} (hS : volume S ≠ 0)
    {u : ℝ^[N] → ℝ} (hu : ∀ᵐ x ∂(volume.restrict S), 0 ≤ u x) :
    0 ≤ essInfSet S u :=
  le_csSup (bddAbove_essInfSet hS u) hu

/-- Antitonicity of `essInfSet` with respect to set inclusion. -/
theorem essInfSet_le_essInfSet_of_subset {N : ℕ} {S₁ S₂ : Set ℝ^[N]}
    (hS₁ : volume S₁ ≠ 0) (hsub : S₁ ⊆ S₂) {u : ℝ^[N] → ℝ}
    (hne : {c : ℝ | ∀ᵐ x ∂(volume.restrict S₂), c ≤ u x}.Nonempty) :
    essInfSet S₂ u ≤ essInfSet S₁ u :=
  csSup_le_csSup (bddAbove_essInfSet hS₁ u) hne fun _ hc ↦
    ae_mono (Measure.restrict_mono hsub le_rfl) hc

/-- Antitonicity of `essInfSet` with respect to set inclusion when `u ≥ 0` a.e. on the larger
set. -/
theorem essInfSet_le_essInfSet_of_subset_of_ae_nonneg {N : ℕ} {S₁ S₂ : Set ℝ^[N]}
    (hS₁ : volume S₁ ≠ 0) (hsub : S₁ ⊆ S₂) {u : ℝ^[N] → ℝ}
    (hu : ∀ᵐ x ∂(volume.restrict S₂), 0 ≤ u x) :
    essInfSet S₂ u ≤ essInfSet S₁ u :=
  essInfSet_le_essInfSet_of_subset hS₁ hsub (nonempty_essInfSet_of_ae_nonneg hu)

/-- The set of global essential lower bounds of `u` is bounded above. -/
theorem bddAbove_essInfUniv {N : ℕ} (u : ℝ^[N] → ℝ) :
    BddAbove {c : ℝ | ∀ᵐ x ∂volume, c ≤ u x} := by
  have hU : volume (Set.univ : Set ℝ^[N]) ≠ 0 :=
    (isOpen_univ.measure_pos volume Set.univ_nonempty).ne'
  simpa only [Measure.restrict_univ] using bddAbove_essInfSet hU u

/-- If `u ≥ 0` a.e. on `ℝ^[N]`, the set of global essential lower bounds of `u` is nonempty. -/
theorem nonempty_essInfUniv_of_ae_nonneg {N : ℕ} {u : ℝ^[N] → ℝ} (hu : ∀ᵐ x ∂volume, 0 ≤ u x) :
    {c : ℝ | ∀ᵐ x ∂volume, c ≤ u x}.Nonempty :=
  ⟨0, hu⟩

/-- Global essential infimum of a nonnegative a.e. function is nonnegative. -/
theorem essInfUniv_nonneg {N : ℕ} {u : ℝ^[N] → ℝ} (hu : ∀ᵐ x ∂volume, 0 ≤ u x) :
    0 ≤ essInfUniv u :=
  le_csSup (bddAbove_essInfUniv u) hu

/-- Global essential infimum bounds `u` from below almost everywhere on `ℝ^[N]`. -/
theorem essInfUniv_ae_le {N : ℕ} {u : ℝ^[N] → ℝ} (hu : ∀ᵐ x ∂volume, 0 ≤ u x) :
    ∀ᵐ x ∂volume, essInfUniv u ≤ u x := by
  have hu' : ∀ᵐ x ∂(volume.restrict (Set.univ : Set ℝ^[N])), 0 ≤ u x := by
    simpa only [Measure.restrict_univ] using hu
  simpa only [essInfUniv_eq_essInfSet_univ, Measure.restrict_univ] using
    essInfSet_ae_le_of_ae_nonneg hu'

/-- Characterization of lower bounds on `essInfUniv u` for nonnegative a.e. functions. -/
theorem le_essInfUniv_iff {N : ℕ} {u : ℝ^[N] → ℝ} (hu : ∀ᵐ x ∂volume, 0 ≤ u x)
    {c : ℝ} :
    c ≤ essInfUniv u ↔ ∀ᵐ x ∂volume, c ≤ u x :=
  ⟨fun h ↦ (essInfUniv_ae_le hu).mono fun _ hx ↦ h.trans hx,
    fun h ↦ le_csSup (bddAbove_essInfUniv u) h⟩

/-- Subtracting `essInfUniv u` from `u` normalizes the global essential infimum to `0`. -/
theorem essInfUniv_sub_self {N : ℕ} {u : ℝ^[N] → ℝ} (hu : ∀ᵐ x ∂volume, 0 ≤ u x) :
    essInfUniv (fun x ↦ u x - essInfUniv u) = 0 := by
  have hv_nn : ∀ᵐ x ∂volume, 0 ≤ u x - essInfUniv u :=
    (essInfUniv_ae_le hu).mono fun _ hx ↦ sub_nonneg.mpr hx
  refine le_antisymm ?_ (essInfUniv_nonneg hv_nn)
  have hle : essInfUniv (fun x ↦ u x - essInfUniv u) + essInfUniv u ≤ essInfUniv u := by
    rw [le_essInfUniv_iff hu]
    filter_upwards [essInfUniv_ae_le hv_nn] with x hx
    linarith
  linarith

/-- Shifting a nonnegative global supersolution `u` by `α = essInfUniv u` produces a nonnegative
global supersolution `u - α` of `-div A(x, ∇(u - α)) ≥ f(u - α + α)` with essential infimum
`0`. -/
theorem IsGlobalSupersol.shift_essInfUniv {N : ℕ}
    {A : ℝ^[N] → ℝ^[N] → ℝ^[N]} {p : ℝ} {f : ℝ → ℝ}
    {u : ℝ^[N] → ℝ} {grad_u : ℝ^[N] → ℝ^[N]} (h : IsGlobalSupersol A p f u grad_u) :
    IsGlobalSupersol A p (fun t ↦ f (t + essInfUniv u))
      (fun x ↦ u x - essInfUniv u) grad_u ∧
      essInfUniv (fun x ↦ u x - essInfUniv u) = 0 := by
  have hv_nn : ∀ᵐ x ∂volume, 0 ≤ u x - essInfUniv u :=
    (essInfUniv_ae_le h.1).mono fun _ hx ↦ sub_nonneg.mpr hx
  have hsup : EllipticPDE.IsCaratheodoryEllipticSupersol (⊤ : Opens ℝ^[N]) A p
      (fun x ↦ u x - essInfUniv u) grad_u
      (fun x ↦ f ((u x - essInfUniv u) + essInfUniv u)) := by
    simpa only [sub_add_cancel] using h.2.sub_const_supersol (essInfUniv u)
  exact ⟨⟨hv_nn, hsup⟩, essInfUniv_sub_self h.1⟩

/-- The global essential infimum is at most the essential infimum on any positive-measure subset
`S ⊆ ℝ^[N]`. -/
theorem essInfUniv_le_essInfSet {N : ℕ} {S : Set ℝ^[N]} (hS : volume S ≠ 0)
    {u : ℝ^[N] → ℝ} (hu : ∀ᵐ x ∂volume, 0 ≤ u x) :
    essInfUniv u ≤ essInfSet S u := by
  rw [essInfUniv_eq_essInfSet_univ]
  refine essInfSet_le_essInfSet_of_subset_of_ae_nonneg hS (subset_univ S) ?_
  simpa only [Measure.restrict_univ] using hu

/-- On an open ball, `essInfBall x₀ r u ≤ u` a.e. when `u ≥ 0` a.e. on the ball. -/
theorem essInfBall_ae_le {N : ℕ} {x₀ : ℝ^[N]} {r : ℝ} {u : ℝ^[N] → ℝ}
    (hu : ∀ᵐ x ∂(volume.restrict (Metric.ball x₀ r)), 0 ≤ u x) :
    ∀ᵐ x ∂(volume.restrict (Metric.ball x₀ r)), essInfBall x₀ r u ≤ u x :=
  essInfSet_ae_le_of_ae_nonneg hu

/-- Characterization of lower bounds on `essInfBall x₀ r u` for `0 < r` and `u ≥ 0` a.e. on the
ball. -/
theorem le_essInfBall_iff {N : ℕ} {x₀ : ℝ^[N]} {r : ℝ} (hr : 0 < r) {u : ℝ^[N] → ℝ}
    (hu : ∀ᵐ x ∂(volume.restrict (Metric.ball x₀ r)), 0 ≤ u x) {c : ℝ} :
    c ≤ essInfBall x₀ r u ↔ ∀ᵐ x ∂(volume.restrict (Metric.ball x₀ r)), c ≤ u x :=
  le_essInfSet_iff_of_ae_nonneg
    (isOpen_ball.measure_pos volume ⟨x₀, mem_ball_self hr⟩).ne' hu

/-- Nonnegativity of `essInfBall x₀ r u` for `0 < r` and `u ≥ 0` a.e. on the ball. -/
theorem essInfBall_nonneg_of_ae_nonneg {N : ℕ} {x₀ : ℝ^[N]} {r : ℝ} (hr : 0 < r)
    {u : ℝ^[N] → ℝ} (hu : ∀ᵐ x ∂(volume.restrict (Metric.ball x₀ r)), 0 ≤ u x) :
    0 ≤ essInfBall x₀ r u :=
  essInfSet_nonneg_of_ae_nonneg
    (isOpen_ball.measure_pos volume ⟨x₀, mem_ball_self hr⟩).ne' hu

/-- The global essential infimum is at most `essInfBall x₀ r u` for `0 < r`. -/
theorem essInfUniv_le_essInfBall {N : ℕ} {x₀ : ℝ^[N]} {r : ℝ} (hr : 0 < r)
    {u : ℝ^[N] → ℝ} (hu : ∀ᵐ x ∂volume, 0 ≤ u x) :
    essInfUniv u ≤ essInfBall x₀ r u :=
  essInfUniv_le_essInfSet (isOpen_ball.measure_pos volume ⟨x₀, mem_ball_self hr⟩).ne' hu

/-- Antitonicity of `essInfBall x₀ r u` in the radius `r` for `0 < r₁ ≤ r₂`. -/
theorem essInfBall_mono_radius {N : ℕ} {x₀ : ℝ^[N]} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ ≤ r₂)
    {u : ℝ^[N] → ℝ} (hu : ∀ᵐ x ∂(volume.restrict (Metric.ball x₀ r₂)), 0 ≤ u x) :
    essInfBall x₀ r₂ u ≤ essInfBall x₀ r₁ u :=
  essInfSet_le_essInfSet_of_subset_of_ae_nonneg
    (isOpen_ball.measure_pos volume ⟨x₀, mem_ball_self hr₁⟩).ne'
    (Metric.ball_subset_ball hr) hu

end EssentialInfima

/-! ### 3. Sublevel sets and constant-level truncations -/

section SublevelTruncations

/-- Sublevel set `Ω_ε = {x ∈ ℝ^[N] | u x < ε}`. -/
def sublevelSet {N : ℕ} (ε : ℝ) (u : ℝ^[N] → ℝ) : Set ℝ^[N] :=
  {x | u x < ε}

/-- Definitional equality for `sublevelSet`. -/
theorem sublevelSet_def {N : ℕ} (ε : ℝ) (u : ℝ^[N] → ℝ) :
    sublevelSet ε u = {x | u x < ε} := by rfl

/-- Membership characterization for `sublevelSet`. -/
@[simp, grind =]
theorem mem_sublevelSet_iff {N : ℕ} {ε : ℝ} {u : ℝ^[N] → ℝ} {x : ℝ^[N]} :
    x ∈ sublevelSet ε u ↔ u x < ε := by rfl

/-- Constant-level truncation `u_ε(x) = min (u x) ε`. -/
def sublevelTrunc {N : ℕ} (ε : ℝ) (u : ℝ^[N] → ℝ) : ℝ^[N] → ℝ :=
  fun x ↦ min (u x) ε

/-- Definitional equality for `sublevelTrunc`. -/
theorem sublevelTrunc_def {N : ℕ} (ε : ℝ) (u : ℝ^[N] → ℝ) :
    sublevelTrunc ε u = fun x ↦ min (u x) ε := by rfl

/-- Pointwise evaluation of `sublevelTrunc`. -/
@[simp, grind =]
theorem sublevelTrunc_apply {N : ℕ} (ε : ℝ) (u : ℝ^[N] → ℝ) (x : ℝ^[N]) :
    sublevelTrunc ε u x = min (u x) ε := by rfl

/-- Indicator decomposition `u_ε = 1_{Ω_ε} u + 1_{Ω_ε^c} ε`. -/
theorem sublevelTrunc_eq_indicator {N : ℕ} (ε : ℝ) (u : ℝ^[N] → ℝ) (x : ℝ^[N]) :
    sublevelTrunc ε u x =
      (sublevelSet ε u).indicator u x + (sublevelSet ε u)ᶜ.indicator (fun _ ↦ ε) x := by
  by_cases hx : u x < ε
  · simp [sublevelTrunc, sublevelSet, hx, min_eq_left hx.le]
  · simp [sublevelTrunc, sublevelSet, hx, min_eq_right (not_lt.mp hx)]

/-- Upper bound `sublevelTrunc ε u x ≤ ε`. -/
theorem sublevelTrunc_le {N : ℕ} (ε : ℝ) (u : ℝ^[N] → ℝ) (x : ℝ^[N]) :
    sublevelTrunc ε u x ≤ ε :=
  min_le_right _ _

/-- Pointwise domination `sublevelTrunc ε u x ≤ u x`. -/
theorem sublevelTrunc_le_self {N : ℕ} (ε : ℝ) (u : ℝ^[N] → ℝ) (x : ℝ^[N]) :
    sublevelTrunc ε u x ≤ u x :=
  min_le_left _ _

/-- Nonnegativity of `sublevelTrunc ε u` when `0 ≤ ε` and `0 ≤ u`. -/
theorem sublevelTrunc_nonneg_of_nonneg {N : ℕ} {ε : ℝ} (hε : 0 ≤ ε) {u : ℝ^[N] → ℝ}
    (hu : ∀ x, 0 ≤ u x) (x : ℝ^[N]) :
    0 ≤ sublevelTrunc ε u x :=
  le_min (hu x) hε

/-- Almost-everywhere nonnegativity of `sublevelTrunc ε u` when `0 ≤ ε` and `0 ≤ u` a.e. -/
theorem sublevelTrunc_ae_nonneg_of_ae_nonneg {N : ℕ} {ε : ℝ} (hε : 0 ≤ ε) {u : ℝ^[N] → ℝ}
    (hu : ∀ᵐ x ∂volume, 0 ≤ u x) :
    ∀ᵐ x ∂volume, 0 ≤ sublevelTrunc ε u x :=
  hu.mono fun _ hx ↦ le_min hx hε

/-- Equality of essential infima `essInfBall x₀ r (sublevelTrunc ε u) =
essInfSet (sublevelSet ε u ∩ Metric.ball x₀ r) u` whenever the sublevel intersection has positive
Lebesgue measure. -/
theorem essInfBall_sublevelTrunc_eq {N : ℕ} {ε : ℝ} {u : ℝ^[N] → ℝ} {x₀ : ℝ^[N]} {r : ℝ}
    (hS : volume (sublevelSet ε u ∩ Metric.ball x₀ r) ≠ 0) :
    essInfBall x₀ r (sublevelTrunc ε u) = essInfSet (sublevelSet ε u ∩ Metric.ball x₀ r) u := by
  set B : Set ℝ^[N] := Metric.ball x₀ r
  set S : Set ℝ^[N] := sublevelSet ε u ∩ B
  have hset : {c : ℝ | ∀ᵐ x ∂(volume.restrict B), c ≤ sublevelTrunc ε u x} =
      {c : ℝ | ∀ᵐ x ∂(volume.restrict S), c ≤ u x} := by
    ext c
    constructor
    · intro hc
      rw [Set.mem_ofPred_eq] at hc ⊢
      exact (hc.filter_mono (ae_mono (Measure.restrict_mono inter_subset_right le_rfl))).mono
        fun _ hx ↦ hx.trans (sublevelTrunc_le_self ε u _)
    · intro hc
      rw [Set.mem_ofPred_eq] at hc
      have hc_lt : c < ε := by
        by_contra hle
        push Not at hle
        have hnull : (volume.restrict S) {x | ¬ c ≤ u x} = 0 := ae_iff.mp hc
        have hsub : S ⊆ {x | ¬ c ≤ u x} := fun x hx ↦
          not_le.mpr (lt_of_lt_of_le (mem_sublevelSet_iff.mp hx.1) hle)
        have hzero : volume S = 0 := by
          rw [← Measure.restrict_apply_self volume S]
          exact measure_mono_null hsub hnull
        exact hS hzero
      rw [Set.mem_ofPred_eq, ae_iff, Measure.restrict_apply' measurableSet_ball]
      have hinter : {x | ¬ c ≤ sublevelTrunc ε u x} ∩ B ⊆ S := by
        intro x ⟨hx, hxB⟩
        refine ⟨mem_sublevelSet_iff.mpr ?_, hxB⟩
        have hlt : sublevelTrunc ε u x < c := not_le.mp hx
        rw [sublevelTrunc_apply] at hlt
        rcases min_cases (u x) ε with ⟨hmin, _⟩ | ⟨hmin, _⟩
        · exact (hmin ▸ hlt).trans hc_lt
        · exact absurd (hmin ▸ hlt) hc_lt.asymm
      have heq_set : {x | ¬ c ≤ sublevelTrunc ε u x} = {x | ¬ c ≤ u x} := by
        ext x
        simp [sublevelTrunc_apply, le_min_iff, hc_lt.le]
      have hnullS : (volume.restrict S) {x | ¬ c ≤ u x} = 0 := ae_iff.mp hc
      refine le_bot_iff.mp ?_
      calc volume ({x | ¬ c ≤ sublevelTrunc ε u x} ∩ B)
          = volume (({x | ¬ c ≤ sublevelTrunc ε u x} ∩ B) ∩ S) := by
            rw [inter_eq_left.mpr hinter]
        _ ≤ (volume.restrict S) ({x | ¬ c ≤ sublevelTrunc ε u x} ∩ B) :=
            Measure.le_restrict_apply S _
        _ ≤ (volume.restrict S) {x | ¬ c ≤ sublevelTrunc ε u x} :=
            measure_mono inter_subset_left
        _ = (volume.restrict S) {x | ¬ c ≤ u x} := by rw [heq_set]
        _ = 0 := hnullS
  rw [essInfBall_def, essInfSet_def, essInfSet_def, hset]

/-- When `sublevelSet ε u ∩ Metric.ball x₀ r` has positive Lebesgue measure and `u ≥ 0` a.e. on
that intersection, `essInfBall x₀ r (sublevelTrunc ε u)` equals
`essInfSet (sublevelSet ε u ∩ Metric.ball x₀ r) u` and is strictly less than `ε`. -/
theorem essInfBall_sublevelTrunc_eq_sublevelSet {N : ℕ} {ε : ℝ} {u : ℝ^[N] → ℝ}
    {x₀ : ℝ^[N]} {r : ℝ}
    (hS : volume (sublevelSet ε u ∩ Metric.ball x₀ r) ≠ 0)
    (hu : ∀ᵐ x ∂(volume.restrict (sublevelSet ε u ∩ Metric.ball x₀ r)), 0 ≤ u x) :
    essInfSet (Metric.ball x₀ r) (sublevelTrunc ε u) =
      essInfSet (sublevelSet ε u ∩ Metric.ball x₀ r) u ∧
      essInfSet (sublevelSet ε u ∩ Metric.ball x₀ r) u < ε := by
  refine ⟨essInfBall_sublevelTrunc_eq hS, ?_⟩
  set S : Set ℝ^[N] := sublevelSet ε u ∩ Metric.ball x₀ r
  have hcover : S ⊆ ⋃ n : ℕ, S ∩ {x | u x ≤ ε - 1 / ((n : ℝ) + 1)} := by
    intro x hx
    have hlt : 0 < ε - u x := sub_pos.mpr (mem_sublevelSet_iff.mp hx.1)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hlt
    exact mem_iUnion.mpr ⟨n, hx, Set.mem_ofPred.mpr (by linarith)⟩
  have hex : ∃ n : ℕ, volume (S ∩ {x | u x ≤ ε - 1 / ((n : ℝ) + 1)}) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hS (measure_mono_null hcover (measure_iUnion_null hall))
  obtain ⟨n, hn⟩ := hex
  set E : Set ℝ^[N] := S ∩ {x | u x ≤ ε - 1 / ((n : ℝ) + 1)}
  have hle_bd : ∀ c ∈ {c : ℝ | ∀ᵐ x ∂(volume.restrict S), c ≤ u x},
      c ≤ ε - 1 / ((n : ℝ) + 1) := by
    intro c hc
    rw [Set.mem_ofPred_eq] at hc
    by_contra hgt
    push Not at hgt
    have hsub : E ⊆ {x | ¬ c ≤ u x} := fun x hx ↦
      not_le.mpr (lt_of_le_of_lt hx.2 hgt)
    have hc_E : (volume.restrict E) {x | ¬ c ≤ u x} = 0 :=
      ae_iff.mp (ae_mono (Measure.restrict_mono inter_subset_left le_rfl) hc)
    have hzero : volume E = 0 := by
      rw [← Measure.restrict_apply_self volume E]
      exact measure_mono_null hsub hc_E
    exact hn hzero
  have hsup_le : essInfSet S u ≤ ε - 1 / ((n : ℝ) + 1) :=
    csSup_le (nonempty_essInfSet_of_ae_nonneg hu) hle_bd
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  linarith

end SublevelTruncations

/-! ### 4. Non-vacuity and negative witnesses -/

section Witnesses

/-- The global essential infimum of the zero function is `0`. -/
theorem essInfUniv_zero {N : ℕ} : essInfUniv (0 : ℝ^[N] → ℝ) = 0 := by
  rw [essInfUniv_def]
  have hU : volume (Set.univ : Set ℝ^[N]) ≠ 0 :=
    (isOpen_univ.measure_pos volume Set.univ_nonempty).ne'
  have hbdd : BddAbove {c : ℝ | ∀ᵐ x ∂volume, c ≤ (0 : ℝ^[N] → ℝ) x} := by
    simpa only [Measure.restrict_univ] using bddAbove_essInfSet hU 0
  refine le_antisymm ?_
    (le_csSup hbdd (Set.mem_ofPred.mpr (Eventually.of_forall fun _ ↦ le_rfl)))
  refine csSup_le ⟨0, Set.mem_ofPred.mpr (Eventually.of_forall fun _ ↦ le_rfl)⟩ fun c hc ↦ ?_
  rw [Set.mem_ofPred_eq] at hc
  have : (ae (volume : Measure ℝ^[N])).NeBot :=
    ae_neBot.mpr fun h ↦ hU (by simp [h])
  obtain ⟨_, hx⟩ := hc.exists
  exact hx

/-- Non-vacuity witness: `u ≡ 0` with `grad_u ≡ 0` is a global supersolution for any
Carathéodory `p`-elliptic operator `A` and nonlinearity `f` satisfying `f 0 = 0`, and has
`essInfUniv 0 = 0`. -/
theorem isGlobalSupersol_zero {N : ℕ} {A : ℝ^[N] → ℝ^[N] → ℝ^[N]} {p C₁ C₂ : ℝ}
    (hA : EllipticPDE.IsCaratheodoryPElliptic (Set.univ : Set ℝ^[N]) A p C₁ C₂)
    {f : ℝ → ℝ} (hf0 : f 0 = 0) :
    IsGlobalSupersol A p f 0 0 ∧ essInfUniv (0 : ℝ^[N] → ℝ) = 0 := by
  have hA' := EllipticPDE.isCaratheodoryPElliptic_iff.mp hA
  have hloc0 : EllipticPDE.IsLocW1pOn p (⊤ : Opens ℝ^[N]) (0 : ℝ^[N] → ℝ) 0 := by
    have hcd := EllipticPDE.IsLocW1pOn.of_contDiffOn (N := N) hA'.1.le
      (contDiffOn_const (c := (0 : ℝ)) (s := ((⊤ : Opens ℝ^[N]) : Set ℝ^[N])))
    have hg0 : ∇ (fun _ : ℝ^[N] ↦ (0 : ℝ)) = 0 := by ext x; simp [gradient]
    rw [hg0] at hcd
    exact hcd.congr_ae (Eventually.of_forall fun _ ↦ rfl) EventuallyEq.rfl
  have hf_eq : (fun x : ℝ^[N] ↦ f ((0 : ℝ^[N] → ℝ) x)) = 0 := by
    ext _; simp [hf0]
  refine ⟨⟨Eventually.of_forall fun _ ↦ le_rfl,
      EllipticPDE.isCaratheodoryEllipticSupersol_iff.mpr ⟨hloc0, ?_, fun φ _ ↦ ?_⟩⟩,
    essInfUniv_zero⟩
  · rw [hf_eq]
    exact locallyIntegrableOn_const 0
  · have hA0_ae : (fun x ↦ ⟪A x ((0 : ℝ^[N] → ℝ^[N]) x), ∇ (φ : ℝ^[N] → ℝ) x⟫_ℝ)
        =ᵐ[volume.restrict ((⊤ : Opens ℝ^[N]) : Set ℝ^[N])] 0 := by
      have hzero : ∀ᵐ x ∂(volume.restrict ((⊤ : Opens ℝ^[N]) : Set ℝ^[N])), A x 0 = 0 := by
        simpa only [Opens.coe_top] using hA.ae_zero
      exact hzero.mono fun _ hx ↦ by
        dsimp only [Pi.zero_apply]
        rw [hx, inner_zero_left]
    have hiA : Integrable (fun x ↦ ⟪A x ((0 : ℝ^[N] → ℝ^[N]) x), ∇ (φ : ℝ^[N] → ℝ) x⟫_ℝ)
        (volume.restrict ((⊤ : Opens ℝ^[N]) : Set ℝ^[N])) :=
      (integrable_zero _ _ _).congr hA0_ae.symm
    have hif : Integrable (fun x ↦ f ((0 : ℝ^[N] → ℝ) x) * φ x)
        (volume.restrict ((⊤ : Opens ℝ^[N]) : Set ℝ^[N])) := by
      simp [hf0]
    refine ⟨hiA, hif, ?_⟩
    rw [integral_congr_ae hA0_ae, Pi.zero_def, integral_zero]
    simp [hf0]

/-- Negative witness: for `1 ≤ N` and `1 < p`, the constant function `u ≡ 1` with `grad_u ≡ 0` is
not a global `p`-Laplace supersolution for the positive source `f ≡ 1`. -/
theorem not_isGlobalSupersol_const_one_of_pos {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp : 1 < p) :
    ¬ IsGlobalSupersol (pLaplaceOp N p) p (fun _ ↦ 1) 1 0 := by
  intro h
  have : NeZero N := ⟨Nat.pos_iff_ne_zero.mp hN⟩
  let b : ContDiffBump (0 : ℝ^[N]) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  have hsupp : tsupport (b : ℝ^[N] → ℝ) ⊆ ((⊤ : Opens ℝ^[N]) : Set ℝ^[N]) :=
    Set.subset_univ _
  have hsup := (EllipticPDE.isCaratheodoryEllipticSupersol_iff.mp h.2).2.2
  obtain ⟨_, _, hle⟩ := hsup ⟨b, b.contDiff, b.hasCompactSupport, hsupp⟩ fun _ ↦ b.nonneg
  have hA0_ae : (fun x ↦ ⟪pLaplaceOp N p x 0, ∇ (b : ℝ^[N] → ℝ) x⟫_ℝ)
      =ᵐ[volume.restrict ((⊤ : Opens ℝ^[N]) : Set ℝ^[N])] 0 := by
    have hzero := (isCaratheodoryPElliptic_pLaplaceOp (N := N) Set.univ hp).ae_zero
    have hzero_top : ∀ᵐ x ∂(volume.restrict ((⊤ : Opens ℝ^[N]) : Set ℝ^[N])),
        pLaplaceOp N p x 0 = 0 := by
      simpa only [Opens.coe_top] using hzero
    exact hzero_top.mono fun _ hx ↦ by dsimp only; rw [hx, inner_zero_left]; rfl
  have hpos : 0 < ∫ x in ((⊤ : Opens ℝ^[N]) : Set ℝ^[N]), (b x : ℝ) ∂volume := by
    rw [Opens.coe_top, setIntegral_univ]
    exact b.integral_pos
  have hR0 : ∫ x in ((⊤ : Opens ℝ^[N]) : Set ℝ^[N]),
      ⟪pLaplaceOp N p x 0, ∇ (b : ℝ^[N] → ℝ) x⟫_ℝ ∂volume = 0 := by
    rw [integral_congr_ae hA0_ae, Pi.zero_def, integral_zero]
  simp only [Pi.zero_apply, one_mul] at hle
  change ∫ x in ((⊤ : Opens ℝ^[N]) : Set ℝ^[N]), (b x : ℝ) ∂volume ≤
      ∫ x in ((⊤ : Opens ℝ^[N]) : Set ℝ^[N]),
        ⟪pLaplaceOp N p x 0, ∇ (b : ℝ^[N] → ℝ) x⟫_ℝ ∂volume at hle
  rw [hR0] at hle
  exact hpos.not_ge hle

end Witnesses

end Papers.arxiv_2401_07095

end
