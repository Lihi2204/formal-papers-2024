module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gil Bor, Mark Spivakovsky, Serge
   Tabachnikov, "Cusps of caustics by reflection in ellipses", arXiv:2406.11074,
   https://arxiv.org/abs/2406.11074, DOI: https://doi.org/10.1112/jlms.70033. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Billiard.BoundaryImpact
public import PaperLib.Dynamics.Billiard.OrdinaryCusp
public import PaperLib.Geometry.AffineDifferentialGeometry.ChengYauClassification.BlaschkeGeometry
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
public import Papers.arxiv_2406_11074.EllipseCausticCases

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Papers.arxiv_2406_11074.CircleCaustic

/-!
# Conjectures 1 and 2 and Smooth Strictly Convex Oval Billiards

Formalization of Conjecture 1, Conjecture 2, and the general smooth strictly
convex billiard map on `TauCeti.SmoothStrictlyConvexDomain 2` from Section 1 of Bor, Spivakovsky,
and Tabachnikov, *Cusps of caustics by reflection in ellipses*
(`main.tex`).

## Main declarations

* **Conjecture 1 and its circular resolution**:
  `Papers.arxiv_2406_11074.HasExactFourOrdinaryCusps`,
  `Papers.arxiv_2406_11074.ConjectureOne`,
  `Papers.arxiv_2406_11074.theorem_two_hasExactFourOrdinaryCusps_circle`.
* **General smooth strictly convex billiard map on `TauCeti.SmoothStrictlyConvexDomain 2`**:
  `Papers.arxiv_2406_11074.rayBase`,
  `Papers.arxiv_2406_11074.rayDir`,
  `Papers.arxiv_2406_11074.convexDomainPhaseSpace`,
  `Papers.arxiv_2406_11074.rayExitTime`,
  `Papers.arxiv_2406_11074.rayExitPoint`,
  `Papers.arxiv_2406_11074.rayExitPoint_mem_frontier`,
  `Papers.arxiv_2406_11074.rayExitPoint_eq_firstImpactPoint`,
  `Papers.arxiv_2406_11074.inner_gradient_rayExitPoint_pos`,
  `Papers.arxiv_2406_11074.convexDomainBilliardMap`,
  `Papers.arxiv_2406_11074.mapsTo_convexDomainBilliardMap`,
  `Papers.arxiv_2406_11074.convexDomainCausticRay`.
* **Exact ellipse specialization**:
  `Papers.arxiv_2406_11074.ellipseSmoothDomain`,
  `Papers.arxiv_2406_11074.closure_ellipseSmoothDomain_eq_affineEllipse`,
  `Papers.arxiv_2406_11074.convexDomainPhaseSpace_ellipseSmoothDomain`,
  `Papers.arxiv_2406_11074.convexDomainBilliardMap_ellipseSmoothDomain`,
  `Papers.arxiv_2406_11074.convexDomainCausticRay_ellipseSmoothDomain`.
* **Conjecture 2 and non-elliptic smooth strictly convex oval witness**:
  `Papers.arxiv_2406_11074.ConjectureTwo`,
  `Papers.arxiv_2406_11074.quarticOvalDomain`,
  `Papers.arxiv_2406_11074.quarticOvalDomain_ne_affineEllipse`.

## Source correspondence

Corresponds to `main.tex`, Section 1:
* Conjecture 1 (`\label{conj}`, line 177): `HasExactFourOrdinaryCusps`, `ConjectureOne`,
  `theorem_two_hasExactFourOrdinaryCusps_circle`.
* Conjecture 2 (lines 187–189): `convexDomainBilliardMap`, `convexDomainCausticRay`,
  `ConjectureTwo`, `quarticOvalDomain`, `quarticOvalDomain_ne_affineEllipse`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped ContDiff Gradient RealInnerProductSpace Topology

namespace Papers.arxiv_2406_11074

/-! ### 1. Conjecture 1 and its circular specialization -/

section ConjectureOneSection

/-- Predicate asserting that for an axis-aligned ellipse with semi-axes $(a, b)$, every non-focal
interior point $O$ and every $n \ge 1$ yield an $n$-th reflected caustic having exactly four cusps
(four pairwise distinct initial and reflected rays), all of which are ordinary inflection points
and projective ordinary cusps. -/
def HasExactFourOrdinaryCusps (a b : ℝ) : Prop :=
  ∀ ⦃O : EuclideanSpace ℝ (Fin 2)⦄,
    O ∈ Dynamics.ellipseInterior a b → ¬ Dynamics.IsFocusOfEllipse a b O →
    ∀ ⦃n : ℕ⦄, 1 ≤ n →
      ∃ α₁ α₂ α₃ α₄ : ℝ,
        [(α₁ : Real.Angle), (α₂ : Real.Angle), (α₃ : Real.Angle), (α₄ : Real.Angle)].Nodup ∧
        [(((ellipseCausticRay a b O n α₁).1 : Real.Angle), (ellipseCausticRay a b O n α₁).2),
         (((ellipseCausticRay a b O n α₂).1 : Real.Angle), (ellipseCausticRay a b O n α₂).2),
         (((ellipseCausticRay a b O n α₃).1 : Real.Angle), (ellipseCausticRay a b O n α₃).2),
         (((ellipseCausticRay a b O n α₄).1 : Real.Angle),
           (ellipseCausticRay a b O n α₄).2)].Nodup ∧
        (∀ α : ℝ,
          Dynamics.IsInflectionPoint (ellipseCausticRay a b O n) α ↔
            (α : Real.Angle) = α₁ ∨ (α : Real.Angle) = α₂ ∨
            (α : Real.Angle) = α₃ ∨ (α : Real.Angle) = α₄) ∧
        (∀ α : ℝ,
          Dynamics.IsOrdinaryInflectionPoint (ellipseCausticRay a b O n) α ↔
            (α : Real.Angle) = α₁ ∨ (α : Real.Angle) = α₂ ∨
            (α : Real.Angle) = α₃ ∨ (α : Real.Angle) = α₄) ∧
        (∀ α : ℝ,
          Dynamics.IsProjectiveOrdinaryCuspAt
              (Dynamics.causticProj (ellipseCausticRay a b O n)) α ↔
            (α : Real.Angle) = α₁ ∨ (α : Real.Angle) = α₂ ∨
            (α : Real.Angle) = α₃ ∨ (α : Real.Angle) = α₄)

theorem hasExactFourOrdinaryCusps_def (a b : ℝ) :
    HasExactFourOrdinaryCusps a b =
      (∀ ⦃O : EuclideanSpace ℝ (Fin 2)⦄,
        O ∈ Dynamics.ellipseInterior a b → ¬ Dynamics.IsFocusOfEllipse a b O →
        ∀ ⦃n : ℕ⦄, 1 ≤ n →
          ∃ α₁ α₂ α₃ α₄ : ℝ,
            [(α₁ : Real.Angle), (α₂ : Real.Angle), (α₃ : Real.Angle), (α₄ : Real.Angle)].Nodup ∧
            [(((ellipseCausticRay a b O n α₁).1 : Real.Angle), (ellipseCausticRay a b O n α₁).2),
             (((ellipseCausticRay a b O n α₂).1 : Real.Angle), (ellipseCausticRay a b O n α₂).2),
             (((ellipseCausticRay a b O n α₃).1 : Real.Angle), (ellipseCausticRay a b O n α₃).2),
             (((ellipseCausticRay a b O n α₄).1 : Real.Angle),
               (ellipseCausticRay a b O n α₄).2)].Nodup ∧
            (∀ α : ℝ,
              Dynamics.IsInflectionPoint (ellipseCausticRay a b O n) α ↔
                (α : Real.Angle) = α₁ ∨ (α : Real.Angle) = α₂ ∨
                (α : Real.Angle) = α₃ ∨ (α : Real.Angle) = α₄) ∧
            (∀ α : ℝ,
              Dynamics.IsOrdinaryInflectionPoint (ellipseCausticRay a b O n) α ↔
                (α : Real.Angle) = α₁ ∨ (α : Real.Angle) = α₂ ∨
                (α : Real.Angle) = α₃ ∨ (α : Real.Angle) = α₄) ∧
            (∀ α : ℝ,
              Dynamics.IsProjectiveOrdinaryCuspAt
                  (Dynamics.causticProj (ellipseCausticRay a b O n)) α ↔
                (α : Real.Angle) = α₁ ∨ (α : Real.Angle) = α₂ ∨
                (α : Real.Angle) = α₃ ∨ (α : Real.Angle) = α₄)) := rfl

@[simp, grind =]
theorem hasExactFourOrdinaryCusps_iff (a b : ℝ) :
    HasExactFourOrdinaryCusps a b ↔
      ∀ ⦃O : EuclideanSpace ℝ (Fin 2)⦄,
        O ∈ Dynamics.ellipseInterior a b → ¬ Dynamics.IsFocusOfEllipse a b O →
        ∀ ⦃n : ℕ⦄, 1 ≤ n →
          ∃ α₁ α₂ α₃ α₄ : ℝ,
            [(α₁ : Real.Angle), (α₂ : Real.Angle), (α₃ : Real.Angle), (α₄ : Real.Angle)].Nodup ∧
            [(((ellipseCausticRay a b O n α₁).1 : Real.Angle), (ellipseCausticRay a b O n α₁).2),
             (((ellipseCausticRay a b O n α₂).1 : Real.Angle), (ellipseCausticRay a b O n α₂).2),
             (((ellipseCausticRay a b O n α₃).1 : Real.Angle), (ellipseCausticRay a b O n α₃).2),
             (((ellipseCausticRay a b O n α₄).1 : Real.Angle),
               (ellipseCausticRay a b O n α₄).2)].Nodup ∧
            (∀ α : ℝ,
              Dynamics.IsInflectionPoint (ellipseCausticRay a b O n) α ↔
                (α : Real.Angle) = α₁ ∨ (α : Real.Angle) = α₂ ∨
                (α : Real.Angle) = α₃ ∨ (α : Real.Angle) = α₄) ∧
            (∀ α : ℝ,
              Dynamics.IsOrdinaryInflectionPoint (ellipseCausticRay a b O n) α ↔
                (α : Real.Angle) = α₁ ∨ (α : Real.Angle) = α₂ ∨
                (α : Real.Angle) = α₃ ∨ (α : Real.Angle) = α₄) ∧
            (∀ α : ℝ,
              Dynamics.IsProjectiveOrdinaryCuspAt
                  (Dynamics.causticProj (ellipseCausticRay a b O n)) α ↔
                (α : Real.Angle) = α₁ ∨ (α : Real.Angle) = α₂ ∨
                (α : Real.Angle) = α₃ ∨ (α : Real.Angle) = α₄) := Iff.rfl

/-- Four-ordinary-cusp conjecture for elliptic caustics (Bor–Spivakovsky–Tabachnikov, refining
Bor–Tabachnikov, Amer. Math. Monthly 130 (2023), 454–467): for every ellipse $0 < b \le a$, every
non-focal interior point $O$, and every $n \ge 1$, the $n$-th caustic by reflection from $O$ has
exact four cusps, and all four are ordinary. -/
def ConjectureOne : Prop :=
  ∀ ⦃a b : ℝ⦄, 0 < b → b ≤ a → HasExactFourOrdinaryCusps a b

theorem conjectureOne_def :
    ConjectureOne = (∀ ⦃a b : ℝ⦄, 0 < b → b ≤ a → HasExactFourOrdinaryCusps a b) := rfl

@[simp, grind =]
theorem conjectureOne_iff :
    ConjectureOne ↔ ∀ ⦃a b : ℝ⦄, 0 < b → b ≤ a → HasExactFourOrdinaryCusps a b := Iff.rfl

/-- Circular specialization of the four-ordinary-cusp property: `HasExactFourOrdinaryCusps R R`
holds unconditionally for every circle of radius $R > 0$. -/
theorem theorem_two_hasExactFourOrdinaryCusps_circle {R : ℝ} (hR : 0 < R) :
    HasExactFourOrdinaryCusps R R := by
  intro O hO hnf n hn
  have hO0 : O ≠ 0 := fun h ↦ hnf ((Dynamics.isFocusOfEllipse_circle_iff R O).mpr h)
  obtain ⟨α₁, α₂, α₃, α₄, hnd1, hnd2, hinf, hord, hcusp, _⟩ :=
    theorem_two_circle_caustic_cusps hR hO hO0 hn
  exact ⟨α₁, α₂, α₃, α₄, hnd1, hnd2, hinf, hord, hcusp⟩

end ConjectureOneSection

/-! ### 2. General smooth strictly convex oval billiard map -/

section SmoothConvexBilliard

/-- Foot of the perpendicular from the origin to the oriented ray $r = (\alpha, p)$. -/
noncomputable def rayBase (r : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![r.2 * Real.sin r.1, -r.2 * Real.cos r.1]

theorem rayBase_def (r : ℝ × ℝ) :
    rayBase r = WithLp.toLp 2 ![r.2 * Real.sin r.1, -r.2 * Real.cos r.1] := rfl

@[simp, grind =]
theorem rayBase_zero (r : ℝ × ℝ) : rayBase r 0 = r.2 * Real.sin r.1 := rfl

@[simp, grind =]
theorem rayBase_one (r : ℝ × ℝ) : rayBase r 1 = -r.2 * Real.cos r.1 := rfl

/-- Unit direction vector $(\cos\alpha, \sin\alpha) \in \mathbb{R}^2$ of angle $\alpha$. -/
noncomputable def rayDir (α : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos α, Real.sin α]

theorem rayDir_def (α : ℝ) : rayDir α = WithLp.toLp 2 ![Real.cos α, Real.sin α] := rfl

@[simp, grind =]
theorem rayDir_zero (α : ℝ) : rayDir α 0 = Real.cos α := rfl

@[simp, grind =]
theorem rayDir_one (α : ℝ) : rayDir α 1 = Real.sin α := rfl

/-- Every ray direction vector has unit Euclidean norm. -/
theorem norm_rayDir (α : ℝ) : ‖rayDir α‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_two, rayDir_zero, rayDir_one, Real.norm_eq_abs, sq_abs]
  rw [Real.cos_sq_add_sin_sq, Real.sqrt_one]

/-- Every point on the parametrized line `t ↦ rayBase r + t • rayDir r.1` is incident to `r`. -/
theorem isIncidentToRay_rayBase_add_smul (r : ℝ × ℝ) (t : ℝ) :
    Dynamics.IsIncidentToRay r (rayBase r + t • rayDir r.1) := by
  rw [Dynamics.isIncidentToRay_iff]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, rayBase_zero, rayBase_one,
    rayDir_zero, rayDir_one]
  linear_combination r.2 * Real.sin_sq_add_cos_sq r.1

/-- Conversely, every point incident to `r` lies on `t ↦ rayBase r + t • rayDir r.1`. -/
theorem eq_rayBase_add_smul_of_isIncident {r : ℝ × ℝ} {q : EuclideanSpace ℝ (Fin 2)}
    (hq : Dynamics.IsIncidentToRay r q) :
    q = rayBase r + (q 0 * Real.cos r.1 + q 1 * Real.sin r.1) • rayDir r.1 := by
  rw [Dynamics.isIncidentToRay_iff] at hq
  ext i; fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      rayBase_zero, rayDir_zero]
    linear_combination Real.sin r.1 * hq - q 0 * Real.sin_sq_add_cos_sq r.1
  · simp only [Fin.mk_one, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      rayBase_one, rayDir_one]
    linear_combination -Real.cos r.1 * hq - q 1 * Real.sin_sq_add_cos_sq r.1

/-- Oriented-ray phase space of a smooth strictly convex planar domain $D$: the set of oriented
lines intersecting the open interior `D.domain`. -/
def convexDomainPhaseSpace (D : TauCeti.SmoothStrictlyConvexDomain 2) : Set (ℝ × ℝ) :=
  {r | ∃ t : ℝ, rayBase r + t • rayDir r.1 ∈ D.domain}

theorem convexDomainPhaseSpace_def (D : TauCeti.SmoothStrictlyConvexDomain 2) :
    convexDomainPhaseSpace D = {r | ∃ t : ℝ, rayBase r + t • rayDir r.1 ∈ D.domain} := rfl

@[simp, grind =]
theorem mem_convexDomainPhaseSpace_iff {D : TauCeti.SmoothStrictlyConvexDomain 2} {r : ℝ × ℝ} :
    r ∈ convexDomainPhaseSpace D ↔ ∃ t : ℝ, rayBase r + t • rayDir r.1 ∈ D.domain := Iff.rfl

/-- Forward exit parameter along the oriented ray `r` out of a smooth strictly convex domain `D`.
-/
noncomputable def rayExitTime (D : TauCeti.SmoothStrictlyConvexDomain 2) (r : ℝ × ℝ) : ℝ :=
  sSup {t : ℝ | rayBase r + t • rayDir r.1 ∈ D.domain}

theorem rayExitTime_def (D : TauCeti.SmoothStrictlyConvexDomain 2) (r : ℝ × ℝ) :
    rayExitTime D r = sSup {t : ℝ | rayBase r + t • rayDir r.1 ∈ D.domain} := rfl

/-- Forward boundary impact (exit) point of the oriented ray `r` on `frontier D.domain`. -/
noncomputable def rayExitPoint (D : TauCeti.SmoothStrictlyConvexDomain 2) (r : ℝ × ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  rayBase r + rayExitTime D r • rayDir r.1

theorem rayExitPoint_def (D : TauCeti.SmoothStrictlyConvexDomain 2) (r : ℝ × ℝ) :
    rayExitPoint D r = rayBase r + rayExitTime D r • rayDir r.1 := rfl

private lemma bddAbove_rayDomainTimes (D : TauCeti.SmoothStrictlyConvexDomain 2) (r : ℝ × ℝ) :
    BddAbove {t : ℝ | rayBase r + t • rayDir r.1 ∈ D.domain} := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp D.bounded
  refine ⟨R + ‖rayBase r‖, fun t ht ↦ ?_⟩
  have h1 : ‖rayBase r + t • rayDir r.1‖ ≤ R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hR ht
  have h2 : |t| = ‖(rayBase r + t • rayDir r.1) - rayBase r‖ := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, norm_rayDir, mul_one]
  have h3 := norm_sub_le (rayBase r + t • rayDir r.1) (rayBase r)
  linarith [le_abs_self t]

/-- For every ray $r \in \mathcal{L}_D$, the exit point `rayExitPoint D r` lies on
`frontier D.domain`. -/
theorem rayExitPoint_mem_frontier {D : TauCeti.SmoothStrictlyConvexDomain 2} {r : ℝ × ℝ}
    (hr : r ∈ convexDomainPhaseSpace D) : rayExitPoint D r ∈ frontier D.domain := by
  set S : Set ℝ := {t : ℝ | rayBase r + t • rayDir r.1 ∈ D.domain}
  have hne : S.Nonempty := hr
  have hbdd : BddAbove S := bddAbove_rayDomainTimes D r
  have hcont : Continuous (fun t : ℝ ↦ D.ρ (rayBase r + t • rayDir r.1)) :=
    D.smooth.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))
  have hcl : rayExitTime D r ∈ closure S := csSup_mem_closure hne hbdd
  have hle : D.ρ (rayExitPoint D r) ≤ 0 := by
    have hsub : closure S ⊆ {t : ℝ | D.ρ (rayBase r + t • rayDir r.1) ≤ 0} :=
      closure_minimal (fun t ht ↦ le_of_lt ((D.mem_domain_iff _).mp ht))
        (isClosed_le hcont continuous_const)
    exact hsub hcl
  have hnot_lt : ¬ D.ρ (rayExitPoint D r) < 0 := by
    intro hlt
    have hopen : IsOpen S := D.isOpen_domain.preimage
      (continuous_const.add (continuous_id.smul continuous_const))
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen (rayExitTime D r)
      ((D.mem_domain_iff _).mpr hlt)
    have hmem : rayExitTime D r + ε / 2 ∈ S := hball <| by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]
      linarith
    have hle' : rayExitTime D r + ε / 2 ≤ rayExitTime D r := le_csSup hbdd hmem
    linarith
  rw [D.frontier_domain_eq]
  exact le_antisymm hle (not_lt.mp hnot_lt)

namespace Dynamics
export PaperLib.Dynamics.Billiard (firstImpactPoint)
end Dynamics

/-- Bridge to `Dynamics.firstImpactPoint`: starting from any interior point on the ray `r`, the
first positive boundary impact with `frontier D.domain` coincides with `rayExitPoint D r`. -/
theorem rayExitPoint_eq_firstImpactPoint {D : TauCeti.SmoothStrictlyConvexDomain 2} {r : ℝ × ℝ}
    {t₀ : ℝ} (ht₀ : rayBase r + t₀ • rayDir r.1 ∈ D.domain) :
    rayExitPoint D r =
      Dynamics.firstImpactPoint (frontier D.domain)
        (rayBase r + t₀ • rayDir r.1) (rayDir r.1) := by
  set P₀ := rayBase r + t₀ • rayDir r.1
  set tExit := rayExitTime D r
  have hmem_fr : rayExitPoint D r ∈ frontier D.domain := rayExitPoint_mem_frontier ⟨t₀, ht₀⟩
  have hρQ : D.ρ (rayExitPoint D r) = 0 := by rwa [D.frontier_domain_eq] at hmem_fr
  have hρ0 : D.ρ P₀ < 0 := (D.mem_domain_iff _).mp ht₀
  have hP₀_notMem : P₀ ∉ frontier D.domain := by
    rw [D.frontier_domain_eq]; exact hρ0.ne
  have hle : t₀ ≤ tExit := le_csSup (bddAbove_rayDomainTimes D r) ht₀
  have hne : t₀ ≠ tExit := fun heq ↦ by
    have : D.ρ P₀ = 0 := by simpa [P₀, rayExitPoint_def, tExit, heq] using hρQ
    linarith
  have hs₀ : 0 < tExit - t₀ := sub_pos.mpr (lt_of_le_of_ne hle hne)
  have hadd : ∀ s : ℝ, P₀ + s • rayDir r.1 = rayBase r + (t₀ + s) • rayDir r.1 := fun s ↦ by
    simp only [P₀, add_assoc, ← add_smul]
  have hhit : P₀ + (tExit - t₀) • rayDir r.1 ∈ frontier D.domain := by
    rw [hadd, add_sub_cancel]; exact hmem_fr
  have hfirst : ∀ s, 0 < s → s < tExit - t₀ → P₀ + s • rayDir r.1 ∉ frontier D.domain := by
    intro s hs_pos hs_lt
    set θ := s / (tExit - t₀)
    have hθ0 : 0 < θ := div_pos hs_pos hs₀
    have hθ1 : θ < 1 := (div_lt_one hs₀).mpr hs_lt
    have hcomb : P₀ + s • rayDir r.1 = (1 - θ) • P₀ + θ • rayExitPoint D r := by
      have hs_eq : s = θ * (tExit - t₀) := (div_mul_cancel₀ s hs₀.ne').symm
      rw [hadd, rayExitPoint_def]
      ext i
      simp only [P₀, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hs_eq]
      ring
    have hconv := D.convexOn.2 (mem_univ P₀) (mem_univ (rayExitPoint D r))
      (sub_nonneg.mpr hθ1.le) hθ0.le (sub_add_cancel 1 θ)
    simp only [smul_eq_mul, hρQ, mul_zero, add_zero] at hconv
    have hlt : D.ρ (P₀ + s • rayDir r.1) < 0 := by
      rw [hcomb]; exact lt_of_le_of_lt hconv (mul_neg_of_pos_of_neg (sub_pos.mpr hθ1) hρ0)
    rw [D.frontier_domain_eq]; exact hlt.ne
  have htime :=
    PaperLib.Dynamics.Billiard.firstImpactTime_unique isClosed_frontier hP₀_notMem hs₀ hhit hfirst
  rw [PaperLib.Dynamics.Billiard.firstImpactPoint_def, ← htime, hadd, add_sub_cancel,
    rayExitPoint_def]

/-- Strict outward transversality at the exit point: $\langle \nabla \rho(Q), v \rangle > 0$. -/
theorem inner_gradient_rayExitPoint_pos {D : TauCeti.SmoothStrictlyConvexDomain 2} {r : ℝ × ℝ}
    (hr : r ∈ convexDomainPhaseSpace D) :
    0 < ⟪∇ D.ρ (rayExitPoint D r), rayDir r.1⟫ := by
  obtain ⟨t₀, ht₀⟩ := hr
  set P₀ := rayBase r + t₀ • rayDir r.1
  set tExit := rayExitTime D r
  have hρQ : D.ρ (rayExitPoint D r) = 0 := by
    have hfr := rayExitPoint_mem_frontier ⟨t₀, ht₀⟩
    rwa [D.frontier_domain_eq] at hfr
  have hρ0 : D.ρ P₀ < 0 := (D.mem_domain_iff _).mp ht₀
  have hlt : t₀ < tExit := lt_of_le_of_ne (le_csSup (bddAbove_rayDomainTimes D r) ht₀) fun heq ↦ by
    have : D.ρ P₀ = 0 := by simpa [P₀, rayExitPoint_def, tExit, heq] using hρQ
    linarith
  have hsub : P₀ - rayExitPoint D r = -(tExit - t₀) • rayDir r.1 := by
    rw [rayExitPoint_def]; ext i; simp only [P₀, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul]; ring
  have hconv := D.le_add_inner_gradient_sub (rayExitPoint D r) P₀
  rw [hρQ, zero_add, hsub, inner_smul_right] at hconv
  have hprod : 0 < (tExit - t₀) * ⟪∇ D.ρ (rayExitPoint D r), rayDir r.1⟫ := by linarith
  exact pos_of_mul_pos_right hprod (sub_pos.mpr hlt).le

/-- Specular billiard map $T_D : \mathbb{R} \times \mathbb{R} \to \mathbb{R} \times \mathbb{R}$ on
a smooth strictly convex planar domain $D$ in oriented-line coordinates $(\alpha, p)$. -/
noncomputable def convexDomainBilliardMap (D : TauCeti.SmoothStrictlyConvexDomain 2)
    (r : ℝ × ℝ) : ℝ × ℝ :=
  let Q := rayExitPoint D r
  let N := ∇ D.ρ Q
  let dotVN := N 0 * Real.cos r.1 + N 1 * Real.sin r.1
  let detVN := Real.cos r.1 * N 1 - Real.sin r.1 * N 0
  let α' := r.1 + Real.pi + 2 * Real.arctan (detVN / dotVN)
  (α', Q 0 * Real.sin α' - Q 1 * Real.cos α')

theorem convexDomainBilliardMap_def (D : TauCeti.SmoothStrictlyConvexDomain 2) (r : ℝ × ℝ) :
    convexDomainBilliardMap D r =
      let Q := rayExitPoint D r
      let N := ∇ D.ρ Q
      let dotVN := N 0 * Real.cos r.1 + N 1 * Real.sin r.1
      let detVN := Real.cos r.1 * N 1 - Real.sin r.1 * N 0
      let α' := r.1 + Real.pi + 2 * Real.arctan (detVN / dotVN)
      (α', Q 0 * Real.sin α' - Q 1 * Real.cos α') := rfl

@[simp, grind =]
theorem convexDomainBilliardMap_fst (D : TauCeti.SmoothStrictlyConvexDomain 2) (r : ℝ × ℝ) :
    (convexDomainBilliardMap D r).1 =
      r.1 + Real.pi + 2 * Real.arctan
        ((Real.cos r.1 * (∇ D.ρ (rayExitPoint D r)) 1 -
            Real.sin r.1 * (∇ D.ρ (rayExitPoint D r)) 0) /
          ((∇ D.ρ (rayExitPoint D r)) 0 * Real.cos r.1 +
            (∇ D.ρ (rayExitPoint D r)) 1 * Real.sin r.1)) := rfl

@[simp, grind =]
theorem convexDomainBilliardMap_snd (D : TauCeti.SmoothStrictlyConvexDomain 2) (r : ℝ × ℝ) :
    (convexDomainBilliardMap D r).2 =
      rayExitPoint D r 0 * Real.sin (convexDomainBilliardMap D r).1 -
        rayExitPoint D r 1 * Real.cos (convexDomainBilliardMap D r).1 := rfl

private lemma cos_sin_two_arctan_div_aux {u v : ℝ} (hv : v ≠ 0) :
    Real.cos (2 * Real.arctan (u / v)) = (v ^ 2 - u ^ 2) / (v ^ 2 + u ^ 2) ∧
      Real.sin (2 * Real.arctan (u / v)) = 2 * u * v / (v ^ 2 + u ^ 2) := by
  have hden : 0 < v ^ 2 + u ^ 2 := by positivity
  have h1 : 1 + (u / v) ^ 2 = (v ^ 2 + u ^ 2) / v ^ 2 := by field_simp [hv]
  have hsq : Real.sqrt (1 + (u / v) ^ 2) ^ 2 = 1 + (u / v) ^ 2 := Real.sq_sqrt (by positivity)
  refine ⟨?_, ?_⟩
  · rw [Real.cos_two_mul, Real.cos_arctan, div_pow, one_pow, hsq, h1]
    field_simp [hv, hden.ne']; ring
  · rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan,
      show 2 * (u / v / Real.sqrt (1 + (u / v) ^ 2)) * (1 / Real.sqrt (1 + (u / v) ^ 2)) =
        2 * (u / v) / Real.sqrt (1 + (u / v) ^ 2) ^ 2 by ring, hsq, h1]
    field_simp [hv, hden.ne']

/-- Specular reflection sends `convexDomainPhaseSpace D` into itself. -/
theorem mapsTo_convexDomainBilliardMap (D : TauCeti.SmoothStrictlyConvexDomain 2) :
    MapsTo (convexDomainBilliardMap D) (convexDomainPhaseSpace D) (convexDomainPhaseSpace D) := by
  intro r hr
  set Q := rayExitPoint D r
  set N := ∇ D.ρ Q
  set r' := convexDomainBilliardMap D r
  have hdot_pos : 0 < ⟪N, rayDir r.1⟫ := inner_gradient_rayExitPoint_pos hr
  have hdot_eq : ⟪N, rayDir r.1⟫ = N 0 * Real.cos r.1 + N 1 * Real.sin r.1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, Fin.sum_univ_two, mul_comm]
  set dotVN := N 0 * Real.cos r.1 + N 1 * Real.sin r.1
  set detVN := Real.cos r.1 * N 1 - Real.sin r.1 * N 0
  have hdotVN_pos : 0 < dotVN := hdot_eq ▸ hdot_pos
  have hsc := Real.sin_sq_add_cos_sq r.1
  have hlag : dotVN ^ 2 + detVN ^ 2 = N 0 ^ 2 + N 1 ^ 2 := by
    dsimp [dotVN, detVN]; linear_combination (N 0 ^ 2 + N 1 ^ 2) * hsc
  have hNsq_ne : N 0 ^ 2 + N 1 ^ 2 ≠ 0 := by rw [← hlag]; positivity
  obtain ⟨hcos2, hsin2⟩ := cos_sin_two_arctan_div_aux (u := detVN) hdotVN_pos.ne'
  have hα' : r'.1 = (r.1 + 2 * Real.arctan (detVN / dotVN)) + Real.pi := by
    change (convexDomainBilliardMap D r).1 = _; rw [convexDomainBilliardMap_fst]; ring
  have hcos' : Real.cos r'.1 = Real.cos r.1 - 2 * dotVN / (N 0 ^ 2 + N 1 ^ 2) * N 0 := by
    rw [hα', Real.cos_add_pi, Real.cos_add, hcos2, hsin2, hlag]
    field_simp [hNsq_ne]; dsimp [dotVN, detVN]
    linear_combination (Real.cos r.1 * (N 0 ^ 2 + N 1 ^ 2) -
      2 * N 0 * (N 0 * Real.cos r.1 + N 1 * Real.sin r.1)) * hsc
  have hsin' : Real.sin r'.1 = Real.sin r.1 - 2 * dotVN / (N 0 ^ 2 + N 1 ^ 2) * N 1 := by
    rw [hα', Real.sin_add_pi, Real.sin_add, hcos2, hsin2, hlag]
    field_simp [hNsq_ne]; dsimp [dotVN, detVN]
    linear_combination (Real.sin r.1 * (N 0 ^ 2 + N 1 ^ 2) -
      2 * N 1 * (N 0 * Real.cos r.1 + N 1 * Real.sin r.1)) * hsc
  have hinner_neg : ⟪N, rayDir r'.1⟫ < 0 := by
    have heq : ⟪N, rayDir r'.1⟫ = -dotVN := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct, Fin.sum_univ_two, rayDir_zero, rayDir_one, hcos', hsin']
      field_simp [hNsq_ne]; dsimp [dotVN]; ring
    linarith
  have hlin : HasDerivAt (fun s : ℝ ↦ Q + s • rayDir r'.1) (rayDir r'.1) 0 := by
    have h1 := ((ContinuousLinearMap.toSpanSingleton ℝ (rayDir r'.1)).hasFDerivAt
      (x := (0 : ℝ))).hasDerivAt
    simpa using h1.const_add Q
  have hρ : HasFDerivAt D.ρ (fderiv ℝ D.ρ Q) (Q + (0 : ℝ) • rayDir r'.1) := by
    simpa using (D.smooth.differentiable (by simp) Q).hasFDerivAt
  have hg_d := hρ.comp_hasDerivAt (0 : ℝ) hlin
  have hfderiv_neg : (fderiv ℝ D.ρ Q) (rayDir r'.1) < 0 := by
    simpa [N, inner_gradient_left] using hinner_neg
  have hev := hg_d.tendsto_slope_zero_right.eventually (gt_mem_nhds hfderiv_neg)
  obtain ⟨t, ht_neg, ht_pos⟩ := (hev.and self_mem_nhdsWithin).exists
  have hρQ : D.ρ Q = 0 := by
    have hfr := rayExitPoint_mem_frontier hr
    rwa [D.frontier_domain_eq] at hfr
  have hgt_neg : D.ρ (Q + t • rayDir r'.1) < 0 := by
    have h1 : t⁻¹ * (D.ρ (Q + t • rayDir r'.1) - D.ρ Q) < 0 := by
      simpa [smul_eq_mul, zero_add] using ht_neg
    rw [hρQ, sub_zero] at h1
    exact neg_of_mul_neg_right h1 (inv_pos.mpr ht_pos).le
  have hQ_eq := eq_rayBase_add_smul_of_isIncident (r := r') (q := Q) rfl
  refine ⟨(Q 0 * Real.cos r'.1 + Q 1 * Real.sin r'.1) + t, ?_⟩
  have hpt : rayBase r' + ((Q 0 * Real.cos r'.1 + Q 1 * Real.sin r'.1) + t) • rayDir r'.1 =
      Q + t • rayDir r'.1 := by
    rw [add_smul, ← add_assoc, ← hQ_eq]
  rw [hpt]; exact (D.mem_domain_iff _).mpr hgt_neg

/-- The $n$-th reflected ray curve from an interior source $O$ inside a smooth strictly convex
domain $D$. -/
noncomputable def convexDomainCausticRay (D : TauCeti.SmoothStrictlyConvexDomain 2)
    (O : EuclideanSpace ℝ (Fin 2)) (n : ℕ) (α : ℝ) : ℝ × ℝ :=
  (convexDomainBilliardMap D)^[n] (Dynamics.rayPencilCurve O α)

theorem convexDomainCausticRay_def (D : TauCeti.SmoothStrictlyConvexDomain 2)
    (O : EuclideanSpace ℝ (Fin 2)) (n : ℕ) (α : ℝ) :
    convexDomainCausticRay D O n α =
      (convexDomainBilliardMap D)^[n] (Dynamics.rayPencilCurve O α) := rfl

@[simp, grind =]
theorem convexDomainCausticRay_zero (D : TauCeti.SmoothStrictlyConvexDomain 2)
    (O : EuclideanSpace ℝ (Fin 2)) (α : ℝ) :
    convexDomainCausticRay D O 0 α = Dynamics.rayPencilCurve O α := rfl

@[simp, grind =]
theorem convexDomainCausticRay_succ (D : TauCeti.SmoothStrictlyConvexDomain 2)
    (O : EuclideanSpace ℝ (Fin 2)) (n : ℕ) (α : ℝ) :
    convexDomainCausticRay D O (n + 1) α =
      convexDomainBilliardMap D (convexDomainCausticRay D O n α) := by
  rw [convexDomainCausticRay_def, Function.iterate_succ_apply', convexDomainCausticRay_def]

end SmoothConvexBilliard

/-! ### 3. Exact ellipse specialization -/

section EllipseSpecialization

private noncomputable def coordCLM (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp
    (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toContinuousLinearEquiv.toContinuousLinearMap

private lemma coordCLM_apply (i : Fin 2) (q : EuclideanSpace ℝ (Fin 2)) :
    coordCLM i q = q i := rfl

private lemma gradient_ellipse_rho {a b : ℝ} (q : EuclideanSpace ℝ (Fin 2)) :
    ∇ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 ^ 2 / a ^ 2 + x 1 ^ 2 / b ^ 2 - 1) q =
      WithLp.toLp 2 ![2 * q 0 / a ^ 2, 2 * q 1 / b ^ 2] := by
  have hf0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 ^ 2 / a ^ 2)
      ((2 * q 0 / a ^ 2) • coordCLM 0) q := by
    have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 ^ 2 * (a ^ 2)⁻¹)
        ((2 * q 0 / a ^ 2) • coordCLM 0) q := by
      refine ((((coordCLM 0).hasFDerivAt (x := q)).pow 2).mul_const (a ^ 2)⁻¹).congr_fderiv ?_
      ext v; simp [coordCLM_apply]; ring
    simpa only [div_eq_mul_inv] using h1
  have hf1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 ^ 2 / b ^ 2)
      ((2 * q 1 / b ^ 2) • coordCLM 1) q := by
    have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 ^ 2 * (b ^ 2)⁻¹)
        ((2 * q 1 / b ^ 2) • coordCLM 1) q := by
      refine ((((coordCLM 1).hasFDerivAt (x := q)).pow 2).mul_const (b ^ 2)⁻¹).congr_fderiv ?_
      ext v; simp [coordCLM_apply]; ring
    simpa only [div_eq_mul_inv] using h1
  have hf : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 ^ 2 / a ^ 2 + x 1 ^ 2 / b ^ 2 - 1)
      ((2 * q 0 / a ^ 2) • coordCLM 0 + (2 * q 1 / b ^ 2) • coordCLM 1) q :=
    (hf0.add hf1).sub_const 1
  apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).injective
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, inner_gradient_left, hf.fderiv]
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two, coordCLM_apply, mul_comm]

/-- Canonical `TauCeti.SmoothStrictlyConvexDomain 2` realization of the centered ellipse
$x^2 / a^2 + y^2 / b^2 < 1$ for $a, b > 0$. -/
noncomputable def ellipseSmoothDomain {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    TauCeti.SmoothStrictlyConvexDomain 2 :=
  TauCeti.SmoothStrictlyConvexDomain.ofGlobalStrictConvex
    (fun q ↦ q 0 ^ 2 / a ^ 2 + q 1 ^ 2 / b ^ 2 - 1)
    (by
      exact ((((coordCLM 0).contDiff.pow 2).div_const (a ^ 2)).add
        (((coordCLM 1).contDiff.pow 2).div_const (b ^ 2)) |>.sub contDiff_const))
    ⟨0, by simp⟩
    (2 / max (a ^ 2) (b ^ 2))
    (div_pos two_pos (lt_max_of_lt_left (sq_pos_of_pos ha)))
    (fun x v ↦ by
      let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
        ((WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv).toContinuousLinearMap
          ∘L ContinuousLinearMap.pi
            (Fin.cons ((2 / a ^ 2) • coordCLM 0) (Fin.cons ((2 / b ^ 2) • coordCLM 1) finZeroElim))
      have hgrad : ∇ (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0 ^ 2 / a ^ 2 + q 1 ^ 2 / b ^ 2 - 1) =
          L := funext fun q ↦ by
        rw [gradient_ellipse_rho]; ext i; fin_cases i <;> simp [L, coordCLM_apply] <;> ring
      have hL0 : (L v) 0 = 2 / a ^ 2 * v 0 := by simp [L, coordCLM_apply]
      have hL1 : (L v) 1 = 2 / b ^ 2 * v 1 := by simp [L, coordCLM_apply]
      rw [hgrad, L.fderiv, EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.norm_sq_eq]
      simp only [star_trivial, dotProduct, Fin.sum_univ_two, hL0, hL1, Real.norm_eq_abs, sq_abs]
      have ha_le : 2 / max (a ^ 2) (b ^ 2) ≤ 2 / a ^ 2 :=
        div_le_div_of_nonneg_left two_pos.le (sq_pos_of_pos ha) (le_max_left _ _)
      have hb_le : 2 / max (a ^ 2) (b ^ 2) ≤ 2 / b ^ 2 :=
        div_le_div_of_nonneg_left two_pos.le (sq_pos_of_pos hb) (le_max_right _ _)
      nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)])

/-- Defining function of `ellipseSmoothDomain ha hb`. -/
@[simp, grind =]
theorem ellipseSmoothDomain_ρ {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (q : EuclideanSpace ℝ (Fin 2)) :
    (ellipseSmoothDomain ha hb).ρ q = q 0 ^ 2 / a ^ 2 + q 1 ^ 2 / b ^ 2 - 1 := rfl

/-- The open domain of `ellipseSmoothDomain ha hb` equals `Dynamics.ellipseInterior a b`. -/
theorem domain_ellipseSmoothDomain {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (ellipseSmoothDomain ha hb).domain = Dynamics.ellipseInterior a b := by
  ext q
  simp only [TauCeti.SmoothStrictlyConvexDomain.mem_domain_iff, Dynamics.mem_ellipseInterior_iff,
    ellipseSmoothDomain_ρ]
  exact sub_neg

/-- The closed domain of `ellipseSmoothDomain ha hb` equals the canonical `affineEllipse`. -/
theorem closure_ellipseSmoothDomain_eq_affineEllipse {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    closure (ellipseSmoothDomain ha hb).domain =
      EuclideanGeometry.affineEllipse 0 (EuclideanGeometry.upperTriLinearMap a b 0) := by
  rw [(ellipseSmoothDomain ha hb).closure_domain_eq,
    ← EuclideanGeometry.axisEllipse_eq_affineEllipse 0 ha hb]
  ext q
  simp only [mem_ofPred_eq, EuclideanGeometry.mem_axisEllipse_iff, PiLp.zero_apply, sub_zero,
    ellipseSmoothDomain_ρ]
  exact sub_nonpos

/-- The phase space of `ellipseSmoothDomain ha hb` equals `Dynamics.ellipsePhaseSpace a b`. -/
theorem convexDomainPhaseSpace_ellipseSmoothDomain {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    convexDomainPhaseSpace (ellipseSmoothDomain ha hb) = Dynamics.ellipsePhaseSpace a b := by
  ext r
  rw [mem_convexDomainPhaseSpace_iff, domain_ellipseSmoothDomain ha hb,
    Dynamics.mem_ellipsePhaseSpace_iff]
  have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha
  have hb2 : 0 < b ^ 2 := sq_pos_of_pos hb
  have hsc := Real.sin_sq_add_cos_sq r.1
  have hmin : 0 < min (a ^ 2) (b ^ 2) := lt_min ha2 hb2
  have hQ : 0 < a ^ 2 * Real.sin r.1 ^ 2 + b ^ 2 * Real.cos r.1 ^ 2 := by
    nlinarith [min_le_left (a ^ 2) (b ^ 2), min_le_right (a ^ 2) (b ^ 2),
      sq_nonneg (Real.sin r.1), sq_nonneg (Real.cos r.1)]
  constructor
  · rintro ⟨t, ht⟩
    rw [Dynamics.mem_ellipseInterior_iff] at ht
    have hinc := isIncidentToRay_rayBase_add_smul r t
    rw [Dynamics.isIncidentToRay_iff] at hinc
    set q := rayBase r + t • rayDir r.1
    have hdiff : 0 < (a ^ 2 * Real.sin r.1 ^ 2 + b ^ 2 * Real.cos r.1 ^ 2) *
        (1 - (q 0 ^ 2 / a ^ 2 + q 1 ^ 2 / b ^ 2)) := mul_pos hQ (sub_pos.mpr ht)
    have hid : (a ^ 2 * Real.sin r.1 ^ 2 + b ^ 2 * Real.cos r.1 ^ 2) *
        (1 - (q 0 ^ 2 / a ^ 2 + q 1 ^ 2 / b ^ 2)) =
        Dynamics.confocalParam a b r -
          (q 0 * b / a * Real.cos r.1 + q 1 * a / b * Real.sin r.1) ^ 2 := by
      rw [Dynamics.confocalParam_def, ← hinc]
      field_simp [ha.ne', hb.ne']; ring
    linarith [sq_nonneg (q 0 * b / a * Real.cos r.1 + q 1 * a / b * Real.sin r.1)]
  · intro hlam
    set D := b ^ 2 * Real.cos r.1 ^ 2 + a ^ 2 * Real.sin r.1 ^ 2
    have hD : 0 < D := by linarith
    refine ⟨(-r.2 * (b ^ 2 - a ^ 2) * Real.sin r.1 * Real.cos r.1) / D, ?_⟩
    rw [Dynamics.mem_ellipseInterior_iff]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, rayBase_zero, rayBase_one,
      rayDir_zero, rayDir_one]
    have hid : (r.2 * Real.sin r.1 +
          -r.2 * (b ^ 2 - a ^ 2) * Real.sin r.1 * Real.cos r.1 / D * Real.cos r.1) ^ 2 / a ^ 2 +
        (-r.2 * Real.cos r.1 +
          -r.2 * (b ^ 2 - a ^ 2) * Real.sin r.1 * Real.cos r.1 / D * Real.sin r.1) ^ 2 / b ^ 2 =
        1 - Dynamics.confocalParam a b r / D := by
      rw [Dynamics.confocalParam_def]
      field_simp [ha.ne', hb.ne', hD.ne']
      dsimp only [D]
      linear_combination a ^ 2 * b ^ 2 * r.2 ^ 2 *
        (a ^ 2 * Real.sin r.1 ^ 2 + b ^ 2 * Real.cos r.1 ^ 2) *
        (Real.sin r.1 ^ 2 + Real.cos r.1 ^ 2 + 1) * hsc
    rw [hid]
    exact sub_lt_self 1 (div_pos hlam hD)

/-- Exact agreement of `convexDomainBilliardMap (ellipseSmoothDomain ha hb)` with
`Dynamics.ellipseBilliardMap a b` on `Dynamics.ellipsePhaseSpace a b`. -/
theorem convexDomainBilliardMap_ellipseSmoothDomain {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {r : ℝ × ℝ} (hr : r ∈ Dynamics.ellipsePhaseSpace a b) :
    convexDomainBilliardMap (ellipseSmoothDomain ha hb) r = Dynamics.ellipseBilliardMap a b r := by
  have hrD : r ∈ convexDomainPhaseSpace (ellipseSmoothDomain ha hb) := by
    rwa [convexDomainPhaseSpace_ellipseSmoothDomain ha hb]
  set Q := rayExitPoint (ellipseSmoothDomain ha hb) r
  have hQ_fr : Q ∈ frontier (ellipseSmoothDomain ha hb).domain := rayExitPoint_mem_frontier hrD
  rw [(ellipseSmoothDomain ha hb).frontier_domain_eq] at hQ_fr
  change Q 0 ^ 2 / a ^ 2 + Q 1 ^ 2 / b ^ 2 - 1 = 0 at hQ_fr
  have hQ_poly : b ^ 2 * Q 0 ^ 2 + a ^ 2 * Q 1 ^ 2 = a ^ 2 * b ^ 2 := by
    field_simp [pow_ne_zero 2 ha.ne', pow_ne_zero 2 hb.ne'] at hQ_fr; linarith
  have hQ_ray : Q 0 * Real.sin r.1 - Q 1 * Real.cos r.1 = r.2 :=
    isIncidentToRay_rayBase_add_smul r _
  have hgrad_Q : ∇ (ellipseSmoothDomain ha hb).ρ Q =
      WithLp.toLp 2 ![2 * Q 0 / a ^ 2, 2 * Q 1 / b ^ 2] := gradient_ellipse_rho Q
  have hdot_pos : 0 < b ^ 2 * Q 0 * Real.cos r.1 + a ^ 2 * Q 1 * Real.sin r.1 := by
    have hpos := inner_gradient_rayExitPoint_pos hrD
    rw [hgrad_Q, EuclideanSpace.inner_eq_star_dotProduct] at hpos
    simp only [star_trivial, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, rayDir_zero, rayDir_one] at hpos
    have hscale : 2 / (a ^ 2 * b ^ 2) * (b ^ 2 * Q 0 * Real.cos r.1 + a ^ 2 * Q 1 * Real.sin r.1) =
        Real.cos r.1 * (2 * Q 0 / a ^ 2) + Real.sin r.1 * (2 * Q 1 / b ^ 2) := by
      field_simp [ha.ne', hb.ne']
    exact pos_of_mul_pos_right (hscale.symm ▸ hpos) (by positivity)
  have hQ_eq : Q = Dynamics.ellipseImpactPoint a b r := by
    rw [Dynamics.ellipseImpactPoint_eq_of_boundary ha hb hQ_poly hQ_ray hdot_pos]
    ext i; fin_cases i <;> rfl
  have hratio : (Real.cos r.1 * (∇ (ellipseSmoothDomain ha hb).ρ Q) 1 -
        Real.sin r.1 * (∇ (ellipseSmoothDomain ha hb).ρ Q) 0) /
      ((∇ (ellipseSmoothDomain ha hb).ρ Q) 0 * Real.cos r.1 +
        (∇ (ellipseSmoothDomain ha hb).ρ Q) 1 * Real.sin r.1) =
      (Real.cos r.1 * (a ^ 2 * Q 1) - Real.sin r.1 * (b ^ 2 * Q 0)) /
        (b ^ 2 * Q 0 * Real.cos r.1 + a ^ 2 * Q 1 * Real.sin r.1) := by
    rw [hgrad_Q]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [ha.ne', hb.ne', hdot_pos.ne']
  have hfst : (convexDomainBilliardMap (ellipseSmoothDomain ha hb) r).1 =
      (Dynamics.ellipseBilliardMap a b r).1 := by
    rw [convexDomainBilliardMap_fst, Dynamics.ellipseBilliardMap_fst, hratio, hQ_eq]
  refine Prod.ext hfst ?_
  rw [convexDomainBilliardMap_snd, Dynamics.ellipseBilliardMap_snd, hfst]
  change Q 0 * _ - Q 1 * _ = _; rw [hQ_eq]

/-- Exact agreement of $n$-th caustic ray curves for `ellipseSmoothDomain`. -/
theorem convexDomainCausticRay_ellipseSmoothDomain {a b : ℝ} (hb : 0 < b) (hba : b ≤ a)
    {O : EuclideanSpace ℝ (Fin 2)} (hO : O ∈ Dynamics.ellipseInterior a b) (n : ℕ) (α : ℝ) :
    convexDomainCausticRay (ellipseSmoothDomain (lt_of_lt_of_le hb hba) hb) O n α =
      ellipseCausticRay a b O n α := by
  have ha := lt_of_lt_of_le hb hba
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [convexDomainCausticRay_succ, ellipseCausticRay_succ, ih,
      convexDomainBilliardMap_ellipseSmoothDomain ha hb
        (ellipseCausticRay_mem_ellipsePhaseSpace hb hba hO k α)]

end EllipseSpecialization

/-! ### 4. Conjecture 2 and non-elliptic smooth strictly convex oval witness -/

section ConjectureTwoSection

/-- Rigidity conjecture for planar ovals (Bor–Spivakovsky–Tabachnikov, refining Bor–Tabachnikov,
Amer. Math. Monthly 130 (2023), 454–467): if a smooth strictly convex closed plane curve bounding a
domain $D$ is not an ellipse, then there exist $n \ge 1$ and a nonempty open subset
$U \subseteq D$ such that for every $O \in U$, the $n$-th caustic by reflection from $O$ has
strictly more than four cusps (at least five pairwise distinct initial and reflected inflection
rays). -/
def ConjectureTwo : Prop :=
  ∀ (D : TauCeti.SmoothStrictlyConvexDomain 2),
    (∀ (c : EuclideanSpace ℝ (Fin 2))
       (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)),
       closure D.domain ≠ EuclideanGeometry.affineEllipse c A) →
    ∃ (n : ℕ) (U : Set (EuclideanSpace ℝ (Fin 2))),
      1 ≤ n ∧ IsOpen U ∧ U.Nonempty ∧ U ⊆ D.domain ∧
      ∀ O ∈ U,
        ∃ α : Fin 5 → ℝ,
          Function.Injective (fun i ↦ (α i : Real.Angle)) ∧
          Function.Injective (fun i ↦
            (((convexDomainCausticRay D O n (α i)).1 : Real.Angle),
              (convexDomainCausticRay D O n (α i)).2)) ∧
          ∀ i : Fin 5, Dynamics.IsInflectionPoint (convexDomainCausticRay D O n) (α i)

theorem conjectureTwo_def :
    ConjectureTwo =
      (∀ (D : TauCeti.SmoothStrictlyConvexDomain 2),
        (∀ (c : EuclideanSpace ℝ (Fin 2))
           (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)),
           closure D.domain ≠ EuclideanGeometry.affineEllipse c A) →
        ∃ (n : ℕ) (U : Set (EuclideanSpace ℝ (Fin 2))),
          1 ≤ n ∧ IsOpen U ∧ U.Nonempty ∧ U ⊆ D.domain ∧
          ∀ O ∈ U,
            ∃ α : Fin 5 → ℝ,
              Function.Injective (fun i ↦ (α i : Real.Angle)) ∧
              Function.Injective (fun i ↦
                (((convexDomainCausticRay D O n (α i)).1 : Real.Angle),
                  (convexDomainCausticRay D O n (α i)).2)) ∧
              ∀ i : Fin 5, Dynamics.IsInflectionPoint (convexDomainCausticRay D O n) (α i)) := rfl

@[simp, grind =]
theorem conjectureTwo_iff :
    ConjectureTwo ↔
      ∀ (D : TauCeti.SmoothStrictlyConvexDomain 2),
        (∀ (c : EuclideanSpace ℝ (Fin 2))
           (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)),
           closure D.domain ≠ EuclideanGeometry.affineEllipse c A) →
        ∃ (n : ℕ) (U : Set (EuclideanSpace ℝ (Fin 2))),
          1 ≤ n ∧ IsOpen U ∧ U.Nonempty ∧ U ⊆ D.domain ∧
          ∀ O ∈ U,
            ∃ α : Fin 5 → ℝ,
              Function.Injective (fun i ↦ (α i : Real.Angle)) ∧
              Function.Injective (fun i ↦
                (((convexDomainCausticRay D O n (α i)).1 : Real.Angle),
                  (convexDomainCausticRay D O n (α i)).2)) ∧
              ∀ i : Fin 5, Dynamics.IsInflectionPoint (convexDomainCausticRay D O n) (α i) :=
  Iff.rfl

private lemma gradient_quartic_rho (q : EuclideanSpace ℝ (Fin 2)) :
    ∇ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 ^ 4 + x 1 ^ 4 + x 0 ^ 2 + x 1 ^ 2 - 1) q =
      WithLp.toLp 2 ![4 * q 0 ^ 3 + 2 * q 0, 4 * q 1 ^ 3 + 2 * q 1] := by
  have hf0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 ^ 4)
      ((4 * q 0 ^ 3) • coordCLM 0) q := by
    refine (((coordCLM 0).hasFDerivAt (x := q)).pow 4).congr_fderiv ?_
    ext v; simp [coordCLM_apply]
  have hf1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 ^ 4)
      ((4 * q 1 ^ 3) • coordCLM 1) q := by
    refine (((coordCLM 1).hasFDerivAt (x := q)).pow 4).congr_fderiv ?_
    ext v; simp [coordCLM_apply]
  have hg0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 ^ 2)
      ((2 * q 0) • coordCLM 0) q := by
    refine (((coordCLM 0).hasFDerivAt (x := q)).pow 2).congr_fderiv ?_
    ext v; simp [coordCLM_apply]
  have hg1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 ^ 2)
      ((2 * q 1) • coordCLM 1) q := by
    refine (((coordCLM 1).hasFDerivAt (x := q)).pow 2).congr_fderiv ?_
    ext v; simp [coordCLM_apply]
  have hf : HasFDerivAt
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 ^ 4 + x 1 ^ 4 + x 0 ^ 2 + x 1 ^ 2 - 1)
      ((4 * q 0 ^ 3) • coordCLM 0 + (4 * q 1 ^ 3) • coordCLM 1 +
        (2 * q 0) • coordCLM 0 + (2 * q 1) • coordCLM 1) q :=
    (((hf0.add hf1).add hg0).add hg1).sub_const 1
  apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).injective
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, inner_gradient_left, hf.fderiv]
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two, coordCLM_apply]; ring

/-- Concrete non-elliptic smooth strictly convex planar oval domain
$\{q \in \mathbb{R}^2 \mid q_0^4 + q_1^4 + q_0^2 + q_1^2 < 1\}$. -/
noncomputable def quarticOvalDomain : TauCeti.SmoothStrictlyConvexDomain 2 :=
  TauCeti.SmoothStrictlyConvexDomain.ofGlobalStrictConvex
    (fun q ↦ q 0 ^ 4 + q 1 ^ 4 + q 0 ^ 2 + q 1 ^ 2 - 1)
    (by
      exact (((((coordCLM 0).contDiff.pow 4).add ((coordCLM 1).contDiff.pow 4)).add
        ((coordCLM 0).contDiff.pow 2)).add ((coordCLM 1).contDiff.pow 2) |>.sub contDiff_const))
    ⟨0, by simp⟩
    2
    two_pos
    (fun x v ↦ by
      have hgrad : ∇ (fun q : EuclideanSpace ℝ (Fin 2) ↦
            q 0 ^ 4 + q 1 ^ 4 + q 0 ^ 2 + q 1 ^ 2 - 1) =
          fun q ↦ WithLp.toLp 2 ![4 * q 0 ^ 3 + 2 * q 0, 4 * q 1 ^ 3 + 2 * q 1] :=
        funext gradient_quartic_rho
      rw [hgrad]
      have hd0 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ 4 * q 0 ^ 3 + 2 * q 0)
          ((12 * x 0 ^ 2 + 2) • coordCLM 0) x := by
        have h1 := ((((coordCLM 0).hasFDerivAt (x := x)).pow 3).const_mul 4).add
          (((coordCLM 0).hasFDerivAt (x := x)).const_mul 2)
        refine h1.congr_fderiv ?_
        ext w; simp [coordCLM_apply]; ring
      have hd1 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ 4 * q 1 ^ 3 + 2 * q 1)
          ((12 * x 1 ^ 2 + 2) • coordCLM 1) x := by
        have h1 := ((((coordCLM 1).hasFDerivAt (x := x)).pow 3).const_mul 4).add
          (((coordCLM 1).hasFDerivAt (x := x)).const_mul 2)
        refine h1.congr_fderiv ?_
        ext w; simp [coordCLM_apply]; ring
      have hpi : HasFDerivAt
          (fun q : EuclideanSpace ℝ (Fin 2) ↦ ![4 * q 0 ^ 3 + 2 * q 0, 4 * q 1 ^ 3 + 2 * q 1])
          (ContinuousLinearMap.pi
            (Fin.cons ((12 * x 0 ^ 2 + 2) • coordCLM 0)
              (Fin.cons ((12 * x 1 ^ 2 + 2) • coordCLM 1) finZeroElim))) x := by
        rw [hasFDerivAt_pi]; intro i; fin_cases i
        · simpa using hd0
        · simpa using hd1
      let e := (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv
      let M : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
        e.toContinuousLinearMap ∘L ContinuousLinearMap.pi
          (Fin.cons ((12 * x 0 ^ 2 + 2) • coordCLM 0)
            (Fin.cons ((12 * x 1 ^ 2 + 2) • coordCLM 1) finZeroElim))
      have htot : HasFDerivAt
          (fun q : EuclideanSpace ℝ (Fin 2) ↦
            WithLp.toLp 2 ![4 * q 0 ^ 3 + 2 * q 0, 4 * q 1 ^ 3 + 2 * q 1]) M x :=
        e.hasFDerivAt.comp x hpi
      have hM0 : (M v) 0 = (12 * x 0 ^ 2 + 2) * v 0 := by simp [M, e, coordCLM_apply]
      have hM1 : (M v) 1 = (12 * x 1 ^ 2 + 2) * v 1 := by simp [M, e, coordCLM_apply]
      rw [htot.fderiv, EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.norm_sq_eq]
      simp only [star_trivial, dotProduct, Fin.sum_univ_two, hM0, hM1, Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg (x 0 * v 0), sq_nonneg (x 1 * v 1)])

/-- Defining function of `quarticOvalDomain`. -/
@[simp, grind =]
theorem quarticOvalDomain_ρ (q : EuclideanSpace ℝ (Fin 2)) :
    quarticOvalDomain.ρ q = q 0 ^ 4 + q 1 ^ 4 + q 0 ^ 2 + q 1 ^ 2 - 1 := rfl

/-- Non-ellipticity witness: the smooth strictly convex quartic oval `quarticOvalDomain` is not
equal to any affine ellipse `EuclideanGeometry.affineEllipse c A`. -/
theorem quarticOvalDomain_ne_affineEllipse (c : EuclideanSpace ℝ (Fin 2))
    (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    closure quarticOvalDomain.domain ≠ EuclideanGeometry.affineEllipse c A := by
  intro heq
  have hmem_S : ∀ q : EuclideanSpace ℝ (Fin 2),
      q ∈ closure quarticOvalDomain.domain ↔ q 0 ^ 4 + q 1 ^ 4 + q 0 ^ 2 + q 1 ^ 2 ≤ 1 := by
    intro q
    rw [quarticOvalDomain.closure_domain_eq]
    simp only [mem_ofPred_eq, quarticOvalDomain_ρ]
    exact sub_nonpos
  have hsym0 : ∀ q ∈ closure quarticOvalDomain.domain, -q ∈ closure quarticOvalDomain.domain := by
    intro q hq
    rw [hmem_S] at hq ⊢
    simp only [PiLp.neg_apply]
    linarith [show (-q 0) ^ 4 = q 0 ^ 4 by ring, show (-q 1) ^ 4 = q 1 ^ 4 by ring,
      show (-q 0) ^ 2 = q 0 ^ 2 by ring, show (-q 1) ^ 2 = q 1 ^ 2 by ring]
  have hsymc : ∀ q ∈ closure quarticOvalDomain.domain,
      (2 : ℝ) • c - q ∈ closure quarticOvalDomain.domain := by
    intro q hq
    rw [heq, EuclideanGeometry.mem_affineEllipse_iff] at hq ⊢
    obtain ⟨u, hu, rfl⟩ := hq
    refine ⟨-u, by simpa [Metric.mem_closedBall, dist_zero_right] using hu, ?_⟩
    rw [map_neg]; ext i; simp; ring
  have hmult : ∀ k : ℕ, ((2 * k : ℝ)) • c ∈ closure quarticOvalDomain.domain := by
    intro k
    induction k with
    | zero => rw [Nat.cast_zero, mul_zero, zero_smul, hmem_S]; norm_num
    | succ m ih =>
      have h1 := hsymc _ (hsym0 _ ih)
      have h2 : (2 : ℝ) • c - -((2 * (m : ℝ)) • c) = (2 * ((m + 1 : ℕ) : ℝ)) • c := by
        ext i; simp; ring
      rwa [h2] at h1
  have hc0 : c = 0 := by
    by_contra hne
    have hpos : 0 < c 0 ^ 2 + c 1 ^ 2 := by
      have h := EuclideanSpace.norm_sq_eq c
      simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] at h
      rw [← h]; exact sq_pos_of_pos (norm_pos_iff.mpr hne)
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / (c 0 ^ 2 + c 1 ^ 2))
    have hm := (hmem_S _).mp (hmult k)
    simp only [PiLp.smul_apply, smul_eq_mul] at hm
    have hsq : (2 * (k : ℝ)) ^ 2 * (c 0 ^ 2 + c 1 ^ 2) ≤ 1 := by
      nlinarith [sq_nonneg ((2 * (k : ℝ) * c 0) ^ 2), sq_nonneg ((2 * (k : ℝ) * c 1) ^ 2)]
    have hk1 : 1 < (k : ℝ) * (c 0 ^ 2 + c 1 ^ 2) := (div_lt_iff₀ hpos).mp hk
    have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by
      have h0 : 0 < (k : ℝ) := by nlinarith
      exact_mod_cast (show 1 ≤ k by exact_mod_cast Nat.pos_of_ne_zero (by
        intro hk0; rw [hk0, Nat.cast_zero] at h0; linarith))
    nlinarith [sq_nonneg ((k : ℝ) - 1)]
  rw [hc0] at heq
  set d := Real.sqrt ((-1 + Real.sqrt 3) / 2)
  have hsqrt3_gt : 1 < Real.sqrt 3 := by
    rw [Real.lt_sqrt zero_le_one]; norm_num
  have hd_arg : 0 < (-1 + Real.sqrt 3) / 2 := by linarith
  have hd_pos : 0 < d := Real.sqrt_pos.mpr hd_arg
  have hd_sq : d ^ 2 = (-1 + Real.sqrt 3) / 2 := Real.sq_sqrt hd_arg.le
  have hd_eq : 2 * d ^ 4 + 2 * d ^ 2 = 1 := by
    have h4 : d ^ 4 = ((-1 + Real.sqrt 3) / 2) ^ 2 := by
      rw [show d ^ 4 = (d ^ 2) ^ 2 by ring, hd_sq]
    rw [h4, hd_sq]
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    linear_combination (1 / 2 : ℝ) * h3
  let q₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![d, d]
  let q₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![d, -d]
  have hq₁ : q₁ ∈ EuclideanGeometry.affineEllipse 0 A := by
    rw [← heq, hmem_S]; simp only [q₁, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
  have hq₂ : q₂ ∈ EuclideanGeometry.affineEllipse 0 A := by
    rw [← heq, hmem_S]; simp only [q₂, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
  obtain ⟨u₁, hu₁, hAu₁⟩ := hq₁
  obtain ⟨u₂, hu₂, hAu₂⟩ := hq₂
  dsimp only at hAu₁ hAu₂
  rw [zero_add] at hAu₁ hAu₂
  rw [Metric.mem_closedBall, dist_zero_right] at hu₁ hu₂
  have hpar : ‖u₁ + u₂‖ ^ 2 + ‖u₁ - u₂‖ ^ 2 ≤ 4 := by
    have h1 := parallelogram_law_with_norm ℝ u₁ u₂
    have hsq1 : ‖u₁‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u₁]
    have hsq2 : ‖u₂‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u₂]
    linarith
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
  rcases le_or_gt (‖u₁ + u₂‖ ^ 2) 2 with hle | hgt
  · have hu_ball : (Real.sqrt 2)⁻¹ • (u₁ + u₂) ∈
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hs2_pos)]
      have hnorm : ‖u₁ + u₂‖ ≤ Real.sqrt 2 := by
        rw [← Real.sqrt_sq (norm_nonneg _)]
        exact Real.sqrt_le_sqrt hle
      exact (inv_mul_le_iff₀ hs2_pos).mpr (by linarith)
    have hmem : A ((Real.sqrt 2)⁻¹ • (u₁ + u₂)) ∈ closure quarticOvalDomain.domain := by
      rw [heq]; exact ⟨(Real.sqrt 2)⁻¹ • (u₁ + u₂), hu_ball, by simp⟩
    have hval : A ((Real.sqrt 2)⁻¹ • (u₁ + u₂)) = WithLp.toLp 2 ![Real.sqrt 2 * d, 0] := by
      rw [map_smul, map_add, hAu₁, hAu₂]
      ext i; fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, q₁, q₂,
          Matrix.cons_val_zero]
        field_simp [hs2_pos.ne']; linarith
      · simp [q₁, q₂]
    rw [hval, hmem_S] at hmem
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero] at hmem
    have h4 : (Real.sqrt 2 * d) ^ 4 + (Real.sqrt 2 * d) ^ 2 = 4 * d ^ 4 + 2 * d ^ 2 := by
      rw [mul_pow, mul_pow, show Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 by ring, hs2_sq]; ring
    rw [h4] at hmem
    have hd4_pos : 0 < d ^ 4 := pow_pos hd_pos 4
    linarith
  · have hle : ‖u₁ - u₂‖ ^ 2 ≤ 2 := by linarith
    have hu_ball : (Real.sqrt 2)⁻¹ • (u₁ - u₂) ∈
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hs2_pos)]
      have hnorm : ‖u₁ - u₂‖ ≤ Real.sqrt 2 := by
        rw [← Real.sqrt_sq (norm_nonneg _)]
        exact Real.sqrt_le_sqrt hle
      exact (inv_mul_le_iff₀ hs2_pos).mpr (by linarith)
    have hmem : A ((Real.sqrt 2)⁻¹ • (u₁ - u₂)) ∈ closure quarticOvalDomain.domain := by
      rw [heq]; exact ⟨(Real.sqrt 2)⁻¹ • (u₁ - u₂), hu_ball, by simp⟩
    have hval : A ((Real.sqrt 2)⁻¹ • (u₁ - u₂)) = WithLp.toLp 2 ![0, Real.sqrt 2 * d] := by
      rw [map_smul, map_sub, hAu₁, hAu₂]
      ext i; fin_cases i
      · simp [q₁, q₂]
      · simp only [Fin.mk_one, Fin.isValue, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, q₁, q₂,
          Matrix.cons_val_one, Matrix.cons_val_zero, sub_neg_eq_add]
        field_simp [hs2_pos.ne']; linarith
    rw [hval, hmem_S] at hmem
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_add, add_zero] at hmem
    have h4 : (Real.sqrt 2 * d) ^ 4 + (Real.sqrt 2 * d) ^ 2 = 4 * d ^ 4 + 2 * d ^ 2 := by
      rw [mul_pow, mul_pow, show Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 by ring, hs2_sq]; ring
    rw [h4] at hmem
    have hd4_pos : 0 < d ^ 4 := pow_pos hd_pos 4
    linarith

end ConjectureTwoSection

end Papers.arxiv_2406_11074
