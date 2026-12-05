module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Doehring, Gregor J. Gassner, Manuel
   Torrilhon, "Many-Stage Optimal Stabilized Runge-Kutta Methods for Hyperbolic Partial
   Differential Equations", arXiv:2402.12140 (v1), https://arxiv.org/abs/2402.12140, DOI:
   https://doi.org/10.1007/s10915-024-02478-5. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_12140.HullInterpolation
public import TauCeti.Analysis.Convex.Exposed

import Mathlib.Analysis.Convex.Body
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Hull

/-!
# Even-Degree Pseudo-Extrema Optimization, Degeneracy Warnings, and Alpha Shapes

Formalization of Sections 4.5, 5.1–5.3, and 7.1 (`\label{subsec:EvenDegree}`, `\label{eq:OptProbx}`,
`\label{eq:OptProbxy}`, `\label{eq:FeasProbx}`, `\label{eq:FeasProbxy}`, and
`\label{subsec:AlphaShapes}`) of *Many-Stage Optimal Stabilized Runge-Kutta Methods for Hyperbolic
Partial Differential Equations* (`arXiv:2402.12140v1`,
`manuscript.tex`), reusing `IsExposed`.

## Main declarations

- `Papers.«arxiv-2402.12140».NumericalAnalysis`:
  - Even-degree PE assembly, optimization, feasibility, and degeneracy (`\label{subsec:EvenDegree}`,
    `\label{eq:OptProbx}`, `\label{eq:OptProbxy}`, `\label{eq:FeasProbx}`, `\label{eq:FeasProbxy}`,
    Sec. 5.3): `evenDegreePE`, `evenDegreePE_def`, `card_evenDegreePE`, `map_star_evenDegreePE`,
    `mem_evenDegreePE_iff`, `evenDegreeHullPE`, `evenDegreeHullPE_def`, `card_evenDegreeHullPE`,
    `map_star_evenDegreeHullPE`, `specMinScaledRe`, `specMaxScaledIm`, `specMinScaledRe_smul`,
    `mem_Icc_specMinScaledRe_two_mul`, `specMaxScaledIm_nonneg`, `IsFeasibleOptX`,
    `isFeasibleOptX_def`, `isFeasibleOptX_iff`, `IsFeasibleOptXY`, `isFeasibleOptXY_def`,
    `isFeasibleOptXY_iff`, `IsFeasibleFixedX`, `isFeasibleFixedX_def`, `IsFeasibleFixedXY`,
    `isFeasibleFixedXY_def`, `IsFeasibleOptX.to_optXY`, `IsFeasibleFixedX.to_fixedXY`,
    `IsFeasibleFixedX.to_optX`, `IsFeasibleFixedXY.to_optXY`,
    `IsFeasibleOptXY.realFactorized_mem_stabilityPolynomialFamily`,
    `IsFeasibleOptXY.to_isTimestepFeasiblePE`, `evenDegreePE_zero_collapse_witness`,
    `witnessFourTwo_evenHull_feasible`, `not_bddAbove_isTimestepFeasiblePoly_one_of_card_le`,
    `not_bddAbove_isTimestepFeasiblePoly_two_singleton`.
  - Rolling-disk alpha-shapes (`\label{subsec:AlphaShapes}`): `IsAlphaEmptyDisk`,
    `isAlphaEmptyDisk_def`, `isAlphaEmptyDisk_iff`, `IsAlphaExposedEdge`, `isAlphaExposedEdge_def`,
    `IsZeroAlphaExposedEdge`, `isZeroAlphaExposedEdge_def`, `isExposed_inter_eq_of_support`,
    `isExposed_of_isZeroAlphaExposedEdge`, `exists_alpha_exposed_of_isZeroAlphaExposedEdge`,
    `exists_not_isAlphaExposedEdge_of_gt`, `chevronSet`, `chevron_nonconvex_alpha_separation`.

## Source correspondence & errata

- `\label{subsec:EvenDegree}`, `\label{eq:OptProbx}`, `\label{eq:OptProbxy}`,
  `\label{eq:FeasProbx}`, `\label{eq:FeasProbxy}`, Sec. 5.3 (line 876),
  `\label{subsec:AlphaShapes}`.
- Formal guards:
  1. In `\label{eq:OptProbxy}` / `\label{eq:FeasProbxy}`, `x₀` stays real while the `K` conjugate
     pairs vary by `± y k`, `y = 0` feasibility uses `∃ lam ∈ spec, 0 ≤ lam.im`, and all
     generated pseudo-extrema are guarded `≠ 0` to prevent `0⁻¹ = 0` degree collapse
     (`evenDegreePE_zero_collapse_witness`).
  2. In `\label{subsec:AlphaShapes}`, the `α = 0` hyperplane functional `l : ℂ →L[ℝ] ℝ` must
     satisfy `l ≠ 0` (otherwise `l = 0` falsely admits interior segments).
-/

@[expose] public section

namespace Papers.arxiv_2402_12140

open Papers.arxiv_2402_12140.Polynomial

namespace NumericalAnalysis

section EvenDegreeOptimization

/-- Even-degree pseudo-extrema multiset of size `2 * (K + 1) - 1` consisting of one real
pseudo-extremum `x₀` and `K` complex-conjugate pairs `x k ± i * y k`. -/
def evenDegreePE {K : ℕ} (x₀ : ℝ) (x y : Fin K → ℝ) : Multiset ℂ :=
  ({(x₀ : ℂ)} : Multiset ℂ) + ∑ k : Fin K, ({⟨x k, y k⟩, ⟨x k, -y k⟩} : Multiset ℂ)

/-- Definitional expansion of `evenDegreePE`. -/
lemma evenDegreePE_def {K : ℕ} (x₀ : ℝ) (x y : Fin K → ℝ) : evenDegreePE x₀ x y =
    ({(x₀ : ℂ)} : Multiset ℂ) + ∑ k : Fin K, ({⟨x k, y k⟩, ⟨x k, -y k⟩} : Multiset ℂ) := rfl

/-- Exact cardinality `(evenDegreePE x₀ x y).card = 2 * (K + 1) - 1`. -/
@[simp, grind =] lemma card_evenDegreePE {K : ℕ} (x₀ : ℝ) (x y : Fin K → ℝ) :
    (evenDegreePE x₀ x y).card = 2 * (K + 1) - 1 := by
  rw [evenDegreePE_def, Multiset.card_add, Multiset.card_singleton, Multiset.card_sum]
  simp only [Multiset.insert_eq_cons, Multiset.card_cons, Multiset.card_singleton,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; omega

/-- `evenDegreePE x₀ x y` is automatically conjugation-closed. -/
@[grind =] lemma map_star_evenDegreePE {K : ℕ} (x₀ : ℝ) (x y : Fin K → ℝ) :
    (evenDegreePE x₀ x y).map star = evenDegreePE x₀ x y := by
  have hsum : ∀ s : Finset (Fin K),
      (∑ k ∈ s, ({⟨x k, y k⟩, ⟨x k, -y k⟩} : Multiset ℂ)).map star =
        ∑ k ∈ s, ({⟨x k, y k⟩, ⟨x k, -y k⟩} : Multiset ℂ) := fun s ↦ by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons k s hk ih =>
      have hs1 : star (⟨x k, y k⟩ : ℂ) = ⟨x k, -y k⟩ := by apply Complex.ext <;> simp
      have hs2 : star (⟨x k, -y k⟩ : ℂ) = ⟨x k, y k⟩ := by apply Complex.ext <;> simp
      rw [Finset.sum_cons, Multiset.map_add, ih]; congr 1
      rw [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, hs1, hs2,
        ← Multiset.insert_eq_cons, ← Multiset.insert_eq_cons, Multiset.pair_comm]
  rw [evenDegreePE_def, Multiset.map_add, Multiset.map_singleton,
    show star (x₀ : ℂ) = (x₀ : ℂ) from by apply Complex.ext <;> simp, hsum]

/-- Membership characterization for `evenDegreePE x₀ x y`. -/
lemma mem_evenDegreePE_iff {K : ℕ} (x₀ : ℝ) (x y : Fin K → ℝ) (w : ℂ) :
    w ∈ evenDegreePE x₀ x y ↔
      w = (x₀ : ℂ) ∨ ∃ k : Fin K, w = ⟨x k, y k⟩ ∨ w = ⟨x k, -y k⟩ := by
  rw [evenDegreePE_def, Multiset.mem_add, Multiset.mem_singleton, Multiset.mem_sum]
  simp only [Finset.mem_univ, true_and, Multiset.insert_eq_cons, Multiset.mem_cons,
    Multiset.mem_singleton]

/-- Interpolated even-degree pseudo-extrema `evenDegreePE x₀ x (fun k ↦ I (x k) + y k)`. -/
def evenDegreeHullPE {K : ℕ} (x₀ : ℝ) (x : Fin K → ℝ) (I : ℝ → ℝ) (y : Fin K → ℝ) :
    Multiset ℂ := evenDegreePE x₀ x fun k ↦ I (x k) + y k

/-- Definitional expansion of `evenDegreeHullPE`. -/
lemma evenDegreeHullPE_def {K : ℕ} (x₀ : ℝ) (x : Fin K → ℝ) (I : ℝ → ℝ) (y : Fin K → ℝ) :
    evenDegreeHullPE x₀ x I y = evenDegreePE x₀ x fun k ↦ I (x k) + y k := rfl

/-- Exact cardinality `(evenDegreeHullPE x₀ x I y).card = 2 * (K + 1) - 1`. -/
@[simp, grind =] lemma card_evenDegreeHullPE {K : ℕ} (x₀ : ℝ) (x : Fin K → ℝ)
    (I : ℝ → ℝ) (y : Fin K → ℝ) :
    (evenDegreeHullPE x₀ x I y).card = 2 * (K + 1) - 1 := card_evenDegreePE _ _ _

/-- `evenDegreeHullPE x₀ x I y` is conjugation-closed. -/
@[grind =] lemma map_star_evenDegreeHullPE {K : ℕ} (x₀ : ℝ) (x : Fin K → ℝ)
    (I : ℝ → ℝ) (y : Fin K → ℝ) :
    (evenDegreeHullPE x₀ x I y).map star = evenDegreeHullPE x₀ x I y :=
  map_star_evenDegreePE _ _ _

/-- Minimum real part `min_{λ ∈ spec} Re(Δt * λ)` over a nonempty finite spectrum. -/
noncomputable def specMinScaledRe (spec : Finset ℂ) (hspec : spec.Nonempty) (Δt : ℝ) : ℝ :=
  (spec.image fun lam ↦ ((Δt : ℂ) * lam).re).min' (hspec.image _)

/-- Maximum imaginary part `max_{λ ∈ spec} Im(Δt * λ)` over a nonempty finite spectrum. -/
noncomputable def specMaxScaledIm (spec : Finset ℂ) (hspec : spec.Nonempty) (Δt : ℝ) : ℝ :=
  (spec.image fun lam ↦ ((Δt : ℂ) * lam).im).max' (hspec.image _)

/-- Nonnegative scaling of `specMinScaledRe`. -/
theorem specMinScaledRe_smul (spec : Finset ℂ) (hspec : spec.Nonempty) {c : ℝ} (hc : 0 ≤ c)
    (Δt : ℝ) : specMinScaledRe spec hspec (c * Δt) = c * specMinScaledRe spec hspec Δt := by
  have hre : ∀ lam : ℂ, (((c * Δt : ℝ) : ℂ) * lam).re = c * ((Δt : ℂ) * lam).re := fun lam ↦ by
    simp [Complex.mul_re]; ring
  let s : Finset ℝ := spec.image fun lam ↦ ((Δt : ℂ) * lam).re
  refine le_antisymm ?_ (Finset.le_min' _ _ (c * specMinScaledRe spec hspec Δt) fun a ha ↦ ?_)
  · obtain ⟨lam, hlam, hmin⟩ := Finset.mem_image.mp (Finset.min'_mem s (hspec.image _))
    have hle : specMinScaledRe spec hspec (c * Δt) ≤ (((c * Δt : ℝ) : ℂ) * lam).re :=
      Finset.min'_le _ _ (Finset.mem_image.mpr ⟨lam, hlam, rfl⟩)
    rw [hre, hmin] at hle; exact hle
  · obtain ⟨lam, hlam, rfl⟩ := Finset.mem_image.mp ha; rw [hre]
    exact mul_le_mul_of_nonneg_left
      (Finset.min'_le _ _ (Finset.mem_image.mpr ⟨lam, hlam, rfl⟩)) hc

/-- Stage-doubling box preservation (`\label{alg:RootOpt}` lines 802–804): if
`x ∈ [specMinScaledRe spec hspec Δt, 0]`, then
`2 * x ∈ [specMinScaledRe spec hspec (2 * Δt), 0]`. -/
theorem mem_Icc_specMinScaledRe_two_mul {spec : Finset ℂ} {hspec : spec.Nonempty} {Δt x : ℝ}
    (hx : x ∈ Set.Icc (specMinScaledRe spec hspec Δt) 0) :
    2 * x ∈ Set.Icc (specMinScaledRe spec hspec (2 * Δt)) 0 := by
  rw [specMinScaledRe_smul spec hspec (by norm_num : (0 : ℝ) ≤ 2) Δt]
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- If `spec` contains an eigenvalue with nonnegative imaginary part and `0 ≤ Δt`, then
`0 ≤ specMaxScaledIm spec hspec Δt`. -/
theorem specMaxScaledIm_nonneg {spec : Finset ℂ} {hspec : spec.Nonempty}
    (him : ∃ lam ∈ spec, 0 ≤ lam.im) {Δt : ℝ} (hΔt : 0 ≤ Δt) :
    0 ≤ specMaxScaledIm spec hspec Δt := by
  obtain ⟨lam, hlam, hlam_im⟩ := him
  have him_le : ((Δt : ℂ) * lam).im ≤ specMaxScaledIm spec hspec Δt :=
    Finset.le_max' (spec.image fun z ↦ ((Δt : ℂ) * z).im) _
      (Finset.mem_image.mpr ⟨lam, hlam, rfl⟩)
  exact le_trans (by simpa [Complex.mul_im] using mul_nonneg hΔt hlam_im) him_le

/-- Feasibility predicate for first-stage hull-interpolant optimization (`\label{eq:OptProbx}`),
including the nonzero-root guard preventing `0⁻¹ = 0` degree collapse. -/
def IsFeasibleOptX (spec : Finset ℂ) (hspec : spec.Nonempty) (K p : ℕ) (I : ℝ → ℝ)
    (Δt x₀ : ℝ) (x : Fin K → ℝ) : Prop :=
  0 ≤ Δt ∧ x₀ ∈ Set.Icc (specMinScaledRe spec hspec Δt) 0 ∧
    (∀ k : Fin K, x k ∈ Set.Icc (specMinScaledRe spec hspec Δt) 0) ∧
    (∀ w ∈ evenDegreeHullPE x₀ x I 0, w ≠ 0) ∧
    HasExpAccuracyOrder (Polynomial.realFactorizedStabilityPoly (evenDegreeHullPE x₀ x I 0)) p ∧
    ∀ lam ∈ spec, (Δt : ℂ) * lam ∈ Dahlquist.stabilityRegion
      (Polynomial.factorizedStabilityPoly (evenDegreeHullPE x₀ x I 0)).eval

/-- Definitional expansion of `IsFeasibleOptX`. -/
lemma isFeasibleOptX_def (spec : Finset ℂ) (hspec : spec.Nonempty) (K p : ℕ) (I : ℝ → ℝ)
    (Δt x₀ : ℝ) (x : Fin K → ℝ) : IsFeasibleOptX spec hspec K p I Δt x₀ x = (0 ≤ Δt ∧
      x₀ ∈ Set.Icc (specMinScaledRe spec hspec Δt) 0 ∧
      (∀ k : Fin K, x k ∈ Set.Icc (specMinScaledRe spec hspec Δt) 0) ∧
      (∀ w ∈ evenDegreeHullPE x₀ x I 0, w ≠ 0) ∧
      HasExpAccuracyOrder (Polynomial.realFactorizedStabilityPoly (evenDegreeHullPE x₀ x I 0)) p ∧
      ∀ lam ∈ spec, (Δt : ℂ) * lam ∈ Dahlquist.stabilityRegion
        (Polynomial.factorizedStabilityPoly (evenDegreeHullPE x₀ x I 0)).eval) := rfl

/-- Characterization of `IsFeasibleOptX`. -/
@[simp, grind =] lemma isFeasibleOptX_iff {spec : Finset ℂ} {hspec : spec.Nonempty} {K p : ℕ}
    {I : ℝ → ℝ} {Δt x₀ : ℝ} {x : Fin K → ℝ} : IsFeasibleOptX spec hspec K p I Δt x₀ x ↔
      0 ≤ Δt ∧ x₀ ∈ Set.Icc (specMinScaledRe spec hspec Δt) 0 ∧
      (∀ k : Fin K, x k ∈ Set.Icc (specMinScaledRe spec hspec Δt) 0) ∧
      (∀ w ∈ evenDegreeHullPE x₀ x I 0, w ≠ 0) ∧
      HasExpAccuracyOrder (Polynomial.realFactorizedStabilityPoly (evenDegreeHullPE x₀ x I 0)) p ∧
      ∀ lam ∈ spec, (Δt : ℂ) * lam ∈ Dahlquist.stabilityRegion
        (Polynomial.factorizedStabilityPoly (evenDegreeHullPE x₀ x I 0)).eval := Iff.rfl

/-- Feasibility predicate for second-stage perturbed optimization (`\label{eq:OptProbxy}`),
including the nonzero-root guard preventing `0⁻¹ = 0` degree collapse. -/
def IsFeasibleOptXY (spec : Finset ℂ) (hspec : spec.Nonempty) (K p : ℕ) (I : ℝ → ℝ)
    (ε Δt x₀ : ℝ) (x y : Fin K → ℝ) : Prop :=
  0 ≤ ε ∧ 0 ≤ Δt ∧ x₀ ∈ Set.Icc (specMinScaledRe spec hspec Δt) 0 ∧
    (∀ k : Fin K, x k ∈ Set.Icc (specMinScaledRe spec hspec Δt) 0) ∧
    (∀ k : Fin K, y k ∈ Set.Icc (-ε * specMaxScaledIm spec hspec Δt)
      (ε * specMaxScaledIm spec hspec Δt)) ∧ (∀ w ∈ evenDegreeHullPE x₀ x I y, w ≠ 0) ∧
    HasExpAccuracyOrder (Polynomial.realFactorizedStabilityPoly (evenDegreeHullPE x₀ x I y)) p ∧
    ∀ lam ∈ spec, (Δt : ℂ) * lam ∈ Dahlquist.stabilityRegion
      (Polynomial.factorizedStabilityPoly (evenDegreeHullPE x₀ x I y)).eval

/-- Definitional expansion of `IsFeasibleOptXY`. -/
lemma isFeasibleOptXY_def (spec : Finset ℂ) (hspec : spec.Nonempty) (K p : ℕ) (I : ℝ → ℝ)
    (ε Δt x₀ : ℝ) (x y : Fin K → ℝ) : IsFeasibleOptXY spec hspec K p I ε Δt x₀ x y =
      (0 ≤ ε ∧ 0 ≤ Δt ∧ x₀ ∈ Set.Icc (specMinScaledRe spec hspec Δt) 0 ∧
      (∀ k : Fin K, x k ∈ Set.Icc (specMinScaledRe spec hspec Δt) 0) ∧
      (∀ k : Fin K, y k ∈ Set.Icc (-ε * specMaxScaledIm spec hspec Δt)
        (ε * specMaxScaledIm spec hspec Δt)) ∧ (∀ w ∈ evenDegreeHullPE x₀ x I y, w ≠ 0) ∧
      HasExpAccuracyOrder (Polynomial.realFactorizedStabilityPoly (evenDegreeHullPE x₀ x I y)) p ∧
      ∀ lam ∈ spec, (Δt : ℂ) * lam ∈ Dahlquist.stabilityRegion
        (Polynomial.factorizedStabilityPoly (evenDegreeHullPE x₀ x I y)).eval) := rfl

/-- Characterization of `IsFeasibleOptXY`. -/
@[simp, grind =] lemma isFeasibleOptXY_iff {spec : Finset ℂ} {hspec : spec.Nonempty} {K p : ℕ}
    {I : ℝ → ℝ} {ε Δt x₀ : ℝ} {x y : Fin K → ℝ} : IsFeasibleOptXY spec hspec K p I ε Δt x₀ x y ↔
      0 ≤ ε ∧ 0 ≤ Δt ∧ x₀ ∈ Set.Icc (specMinScaledRe spec hspec Δt) 0 ∧
      (∀ k : Fin K, x k ∈ Set.Icc (specMinScaledRe spec hspec Δt) 0) ∧
      (∀ k : Fin K, y k ∈ Set.Icc (-ε * specMaxScaledIm spec hspec Δt)
        (ε * specMaxScaledIm spec hspec Δt)) ∧ (∀ w ∈ evenDegreeHullPE x₀ x I y, w ≠ 0) ∧
      HasExpAccuracyOrder (Polynomial.realFactorizedStabilityPoly (evenDegreeHullPE x₀ x I y)) p ∧
      ∀ lam ∈ spec, (Δt : ℂ) * lam ∈ Dahlquist.stabilityRegion
        (Polynomial.factorizedStabilityPoly (evenDegreeHullPE x₀ x I y)).eval := Iff.rfl

/-- Fixed-timestep feasibility predicate for `\label{eq:FeasProbx}` at scaled timestep
`Δt = linearScaledTimestep (2 * (K + 1)) S_ref dtRef` (`0 < S_ref`, `0 ≤ dtRef`). -/
def IsFeasibleFixedX (spec : Finset ℂ) (hspec : spec.Nonempty) (K p S_ref : ℕ) (dtRef : ℝ)
    (I : ℝ → ℝ) (x₀ : ℝ) (x : Fin K → ℝ) : Prop := 0 < S_ref ∧ 0 ≤ dtRef ∧
  IsFeasibleOptX spec hspec K p I (linearScaledTimestep (2 * (K + 1)) S_ref dtRef) x₀ x

/-- Definitional expansion of `IsFeasibleFixedX`. -/
lemma isFeasibleFixedX_def (spec : Finset ℂ) (hspec : spec.Nonempty) (K p S_ref : ℕ) (dtRef : ℝ)
    (I : ℝ → ℝ) (x₀ : ℝ) (x : Fin K → ℝ) : IsFeasibleFixedX spec hspec K p S_ref dtRef I x₀ x =
      (0 < S_ref ∧ 0 ≤ dtRef ∧
      IsFeasibleOptX spec hspec K p I (linearScaledTimestep (2 * (K + 1)) S_ref dtRef) x₀ x) := rfl

/-- Fixed-timestep feasibility predicate for `\label{eq:FeasProbxy}` at scaled timestep
`Δt = linearScaledTimestep (2 * (K + 1)) S_ref dtRef` (`0 < S_ref`, `0 ≤ dtRef`). -/
def IsFeasibleFixedXY (spec : Finset ℂ) (hspec : spec.Nonempty) (K p S_ref : ℕ) (dtRef : ℝ)
    (I : ℝ → ℝ) (ε x₀ : ℝ) (x y : Fin K → ℝ) : Prop := 0 < S_ref ∧ 0 ≤ dtRef ∧
  IsFeasibleOptXY spec hspec K p I ε (linearScaledTimestep (2 * (K + 1)) S_ref dtRef) x₀ x y

/-- Definitional expansion of `IsFeasibleFixedXY`. -/
lemma isFeasibleFixedXY_def (spec : Finset ℂ) (hspec : spec.Nonempty) (K p S_ref : ℕ) (dtRef : ℝ)
    (I : ℝ → ℝ) (ε x₀ : ℝ) (x y : Fin K → ℝ) :
    IsFeasibleFixedXY spec hspec K p S_ref dtRef I ε x₀ x y = (0 < S_ref ∧ 0 ≤ dtRef ∧
      IsFeasibleOptXY spec hspec K p I ε
        (linearScaledTimestep (2 * (K + 1)) S_ref dtRef) x₀ x y) := rfl

/-- First-stage feasibility `IsFeasibleOptX` lifts to second-stage `IsFeasibleOptXY` at `y = 0`
whenever `0 ≤ ε` and `spec` has an eigenvalue with nonnegative imaginary part. -/
theorem IsFeasibleOptX.to_optXY {spec : Finset ℂ} {hspec : spec.Nonempty} {K p : ℕ} {I : ℝ → ℝ}
    {Δt x₀ : ℝ} {x : Fin K → ℝ} (h : IsFeasibleOptX spec hspec K p I Δt x₀ x)
    {ε : ℝ} (hε : 0 ≤ ε) (him : ∃ lam ∈ spec, 0 ≤ lam.im) :
    IsFeasibleOptXY spec hspec K p I ε Δt x₀ x 0 := by
  have hmax : 0 ≤ ε * specMaxScaledIm spec hspec Δt :=
    mul_nonneg hε (specMaxScaledIm_nonneg him h.1)
  refine ⟨hε, h.1, h.2.1, h.2.2.1, fun _ ↦ ?_, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
  simp only [Pi.zero_apply]; exact ⟨by linarith, hmax⟩

/-- Fixed-timestep first-stage feasibility `IsFeasibleFixedX` lifts to `IsFeasibleFixedXY` at
`y = 0` whenever `0 ≤ ε` and `spec` has an eigenvalue with nonnegative imaginary part. -/
theorem IsFeasibleFixedX.to_fixedXY {spec : Finset ℂ} {hspec : spec.Nonempty} {K p S_ref : ℕ}
    {dtRef : ℝ} {I : ℝ → ℝ} {x₀ : ℝ} {x : Fin K → ℝ}
    (h : IsFeasibleFixedX spec hspec K p S_ref dtRef I x₀ x)
    {ε : ℝ} (hε : 0 ≤ ε) (him : ∃ lam ∈ spec, 0 ≤ lam.im) :
    IsFeasibleFixedXY spec hspec K p S_ref dtRef I ε x₀ x 0 := ⟨h.1, h.2.1, h.2.2.to_optXY hε him⟩

/-- Fixed-timestep feasibility `IsFeasibleFixedX` yields optimization feasibility `IsFeasibleOptX`
at `Δt = linearScaledTimestep (2 * (K + 1)) S_ref dtRef`. -/
theorem IsFeasibleFixedX.to_optX {spec : Finset ℂ} {hspec : spec.Nonempty} {K p S_ref : ℕ}
    {dtRef : ℝ} {I : ℝ → ℝ} {x₀ : ℝ} {x : Fin K → ℝ}
    (h : IsFeasibleFixedX spec hspec K p S_ref dtRef I x₀ x) :
    IsFeasibleOptX spec hspec K p I (linearScaledTimestep (2 * (K + 1)) S_ref dtRef) x₀ x := h.2.2

/-- Fixed-timestep feasibility `IsFeasibleFixedXY` yields optimization feasibility `IsFeasibleOptXY`
at `Δt = linearScaledTimestep (2 * (K + 1)) S_ref dtRef`. -/
theorem IsFeasibleFixedXY.to_optXY {spec : Finset ℂ} {hspec : spec.Nonempty} {K p S_ref : ℕ}
    {dtRef : ℝ} {I : ℝ → ℝ} {ε x₀ : ℝ} {x y : Fin K → ℝ}
    (h : IsFeasibleFixedXY spec hspec K p S_ref dtRef I ε x₀ x y) :
    IsFeasibleOptXY spec hspec K p I ε (linearScaledTimestep (2 * (K + 1)) S_ref dtRef) x₀ x y :=
  h.2.2

/-- Any feasible `IsFeasibleOptXY` solution realizes a stability polynomial of exact degree
`2 * (K + 1)` inside `stabilityPolynomialFamily (2 * (K + 1)) p`. -/
theorem IsFeasibleOptXY.realFactorized_mem_stabilityPolynomialFamily {spec : Finset ℂ}
    {hspec : spec.Nonempty} {K p : ℕ} {I : ℝ → ℝ} {ε Δt x₀ : ℝ} {x y : Fin K → ℝ}
    (h : IsFeasibleOptXY spec hspec K p I ε Δt x₀ x y) :
    (Polynomial.realFactorizedStabilityPoly (evenDegreeHullPE x₀ x I y)).natDegree =
        2 * (K + 1) ∧
      Polynomial.realFactorizedStabilityPoly (evenDegreeHullPE x₀ x I y) ∈
        stabilityPolynomialFamily (2 * (K + 1)) p := by
  have hdeg : (Polynomial.realFactorizedStabilityPoly (evenDegreeHullPE x₀ x I y)).natDegree =
      2 * (K + 1) := by
    rw [Polynomial.natDegree_realFactorizedStabilityPoly h.2.2.2.2.2.1
      (map_star_evenDegreeHullPE x₀ x I y), card_evenDegreeHullPE]; omega
  exact ⟨hdeg, hdeg, h.2.2.2.2.2.2.1⟩

/-- Embedding of `IsFeasibleOptXY` into general pseudo-extrema feasibility `IsTimestepFeasiblePE`
for degree `S = 2 * (K + 1)` whenever `1 ≤ p`. -/
theorem IsFeasibleOptXY.to_isTimestepFeasiblePE {spec : Finset ℂ} {hspec : spec.Nonempty}
    {K p : ℕ} {I : ℝ → ℝ} {ε Δt x₀ : ℝ} {x y : Fin K → ℝ}
    (h : IsFeasibleOptXY spec hspec K p I ε Δt x₀ x y) (hp : 1 ≤ p) :
    IsTimestepFeasiblePE (spec : Set ℂ) (2 * (K + 1)) p Δt := by
  have hadm : IsAdmissiblePseudoExtrema (2 * (K + 1)) p (evenDegreeHullPE x₀ x I y) :=
    (isAdmissiblePseudoExtrema_iff_realFactorized (by omega) hp).mpr
      ⟨card_evenDegreeHullPE x₀ x I y, h.2.2.2.2.2.1, map_star_evenDegreeHullPE x₀ x I y,
        h.realFactorized_mem_stabilityPolynomialFamily.2⟩
  exact ⟨h.2.1, evenDegreeHullPE x₀ x I y, hadm, fun lam hlam ↦ h.2.2.2.2.2.2.2 lam hlam⟩

private lemma conj_pair_inv_sum_mul {a b : ℝ} (ha : a ≠ 0) :
    ((-a + b * Complex.I : ℂ)⁻¹ + (-a - b * Complex.I : ℂ)⁻¹ =
        (((-2 * a) / (a ^ 2 + b ^ 2) : ℝ) : ℂ)) ∧
      ((-a + b * Complex.I : ℂ)⁻¹ * (-a - b * Complex.I : ℂ)⁻¹ =
        ((1 / (a ^ 2 + b ^ 2) : ℝ) : ℂ)) := by
  have hpos : 0 < a ^ 2 + b ^ 2 := by positivity
  have h1 : (-a + b * Complex.I : ℂ) ≠ 0 := fun h0 ↦
    ha (neg_eq_zero.mp (by simpa using congrArg Complex.re h0))
  have h2 : (-a - b * Complex.I : ℂ) ≠ 0 := fun h0 ↦
    ha (neg_eq_zero.mp (by simpa using congrArg Complex.re h0))
  have hprod : (-a + b * Complex.I : ℂ) * (-a - b * Complex.I : ℂ) =
      ((a ^ 2 + b ^ 2 : ℝ) : ℂ) := by apply Complex.ext <;> simp [pow_two]; ring
  refine ⟨?_, by rw [← mul_inv, hprod, ← Complex.ofReal_inv, one_div]⟩
  rw [← one_div, ← one_div, div_add_div _ _ h1 h2, hprod, Complex.ofReal_div]
  congr 1; push_cast; ring

/-- Counterfactual necessity of the `w ≠ 0` guard: at `x₀ = 0, K = 1, x _ = -2, y _ = 2`,
`evenDegreePE` satisfies conjugation invariance and `HasExpAccuracyOrder 2`, yet `0⁻¹ = 0`
collapses the polynomial degree to `3 ≠ 4 = 2 * (1 + 1)`. -/
theorem evenDegreePE_zero_collapse_witness :
    let r : Multiset ℂ := evenDegreePE 0 (fun _ : Fin 1 ↦ -2) (fun _ : Fin 1 ↦ 2)
    r.map star = r ∧ HasExpAccuracyOrder (Polynomial.realFactorizedStabilityPoly r) 2 ∧
      (Polynomial.realFactorizedStabilityPoly r).natDegree = 3 ∧
      (Polynomial.realFactorizedStabilityPoly r).natDegree ≠ 4 := by
  intro r
  have hr_eq : r = {(0 : ℂ), -2 + 2 * Complex.I, -2 - 2 * Complex.I} := by
    dsimp only [r, evenDegreePE]; rw [Finset.univ_unique, Finset.sum_singleton]
    have hc1 : (⟨-2, 2⟩ : ℂ) = -2 + 2 * Complex.I := by apply Complex.ext <;> simp
    have hc2 : (⟨-2, -2⟩ : ℂ) = -2 - 2 * Complex.I := by apply Complex.ext <;> simp
    rw [Complex.ofReal_zero, hc1, hc2, Multiset.insert_eq_cons, Multiset.insert_eq_cons,
      Multiset.singleton_add]
  obtain ⟨hsum_c, hmul_c⟩ := conj_pair_inv_sum_mul (a := (2 : ℝ)) (b := 2) (by norm_num)
  norm_num at hsum_c hmul_c
  have hord : HasExpAccuracyOrder (Polynomial.realFactorizedStabilityPoly r) 2 := by
    rw [Polynomial.hasExpAccuracyOrder_two_realFactorized_iff (map_star_evenDegreePE _ _ _)]
    change -(r.map Inv.inv).sum = 1 / 2; rw [hr_eq]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons,
      Multiset.map_singleton, Multiset.sum_singleton, inv_zero, zero_add]
    rw [hsum_c]; norm_num
  have hpoly : Polynomial.factorizedStabilityPoly r =
      1 + Polynomial.X * (1 + Polynomial.C (1 / 2 : ℂ) * Polynomial.X +
        Polynomial.C (1 / 8 : ℂ) * Polynomial.X ^ 2) := by
    rw [Polynomial.factorizedStabilityPoly_def, Polynomial.lowerDegreePoly_def, hr_eq]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.prod_cons,
      Multiset.map_singleton, Multiset.prod_singleton, inv_zero, map_zero, zero_mul, sub_zero,
      one_mul]
    have h12 : (1 - Polynomial.C (-2 + 2 * Complex.I)⁻¹ * Polynomial.X) *
          (1 - Polynomial.C (-2 - 2 * Complex.I)⁻¹ * Polynomial.X) =
        1 + Polynomial.C (1 / 2 : ℂ) * Polynomial.X +
          Polynomial.C (1 / 8 : ℂ) * Polynomial.X ^ 2 := by
      calc _ = 1 - (Polynomial.C ((-2 + 2 * Complex.I)⁻¹ + (-2 - 2 * Complex.I)⁻¹)) *
              Polynomial.X + Polynomial.C ((-2 + 2 * Complex.I)⁻¹ * (-2 - 2 * Complex.I)⁻¹) *
              Polynomial.X ^ 2 := by simp only [map_add, map_mul]; ring
        _ = _ := by rw [hsum_c, hmul_c]; simp only [map_neg, neg_mul, sub_neg_eq_add]
    rw [h12]
  have hdeg_c : (Polynomial.factorizedStabilityPoly r).natDegree = 3 := by
    rw [hpoly]
    have hle_q : (1 + Polynomial.C (1 / 2 : ℂ) * Polynomial.X +
        Polynomial.C (1 / 8 : ℂ) * Polynomial.X ^ 2).natDegree ≤ 2 := by
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_
        (Polynomial.natDegree_C_mul_X_pow_le _ _))
      exact (Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
        (Polynomial.natDegree_mul_le.trans (by simp)))
    have hle3 : (1 + Polynomial.X * (1 + Polynomial.C (1 / 2 : ℂ) * Polynomial.X +
        Polynomial.C (1 / 8 : ℂ) * Polynomial.X ^ 2)).natDegree ≤ 3 :=
      (Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
        (Polynomial.natDegree_mul_le.trans (by simp only [Polynomial.natDegree_X]; omega)))
    have hcoeff3 : (1 + Polynomial.X * (1 + Polynomial.C (1 / 2 : ℂ) * Polynomial.X +
        Polynomial.C (1 / 8 : ℂ) * Polynomial.X ^ 2)).coeff 3 = 1 / 8 := by
      rw [Polynomial.coeff_add, Polynomial.coeff_one, ite_eq_right (by omega), zero_add,
        show (3 : ℕ) = 2 + 1 by rfl, Polynomial.coeff_X_mul, Polynomial.coeff_add,
        Polynomial.coeff_add, Polynomial.coeff_one, ite_eq_right (by omega),
        Polynomial.coeff_C_mul_X, ite_eq_right (by omega), Polynomial.coeff_C_mul_X_pow,
        ite_eq_left rfl, zero_add, zero_add]
    exact le_antisymm hle3 (Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff3]; norm_num))
  have hdeg_r : (Polynomial.realFactorizedStabilityPoly r).natDegree = 3 := by
    rwa [← Polynomial.natDegree_map_eq_of_injective Complex.ofRealHom.injective,
      Polynomial.map_ofReal_realFactorizedStabilityPoly (map_star_evenDegreePE _ _ _)]
  exact ⟨map_star_evenDegreePE _ _ _, hord, hdeg_r, by omega⟩

private lemma specMinScaledRe_fourTwo (spec : Finset ℂ) (hspec : spec.Nonempty)
    (heq : spec = {(-6 : ℂ), -3 + 3 * Complex.I, -3 - 3 * Complex.I, (0 : ℂ)}) :
    specMinScaledRe spec hspec 1 = -6 := by
  subst heq; rw [specMinScaledRe]
  refine le_antisymm
    (Finset.min'_le _ (-6 : ℝ) (Finset.mem_image.mpr ⟨(-6 : ℂ), by simp, by simp⟩))
    (Finset.le_min' _ _ (-6 : ℝ) fun a ha ↦ ?_)
  obtain ⟨lam, hlam, rfl⟩ := Finset.mem_image.mp ha
  rcases (by simpa using hlam :
      lam = -6 ∨ lam = -3 + 3 * Complex.I ∨ lam = -3 - 3 * Complex.I ∨ lam = 0) with
    rfl | rfl | rfl | rfl <;> norm_num

/-- Concrete `S = 4, K = 1, p = 2` non-vacuity witness on a conjugation-closed convex diamond
spectrum `{-6, -3 + 3i, -3 - 3i, 0}`: concave hull interpolant `I`, fixed-timestep and
optimization feasibility in both `x` and `(x, y)`, and `IsTimestepFeasiblePE`. -/
theorem witnessFourTwo_evenHull_feasible :
    let spec : Finset ℂ := {(-6 : ℂ), -3 + 3 * Complex.I, -3 - 3 * Complex.I, (0 : ℂ)}
    let hspec : spec.Nonempty := ⟨0, by simp [spec]⟩
    let xPts : Fin 3 → ℝ := ![-6, -3, 0]
    let yPts : Fin 3 → ℝ := ![0, 3, 0]
    let I : ℝ → ℝ := hullInterpolant xPts yPts
    let x : Fin 1 → ℝ := fun _ ↦ -3
    StrictMono xPts ∧ (∀ lam ∈ spec, star lam ∈ spec) ∧
      ConcaveOn ℝ (Set.Icc (xPts 0) (xPts (Fin.last 2))) I ∧
      IsFeasibleFixedX spec hspec 1 2 4 1 I (-6) x ∧
      IsFeasibleFixedXY spec hspec 1 2 4 1 I (1 / 50) (-6) x 0 ∧
      IsFeasibleOptX spec hspec 1 2 I 1 (-6) x ∧
      IsFeasibleOptXY spec hspec 1 2 I (1 / 50) 1 (-6) x 0 ∧
      IsTimestepFeasiblePE (spec : Set ℂ) 4 2 1 := by
  intro spec hspec xPts yPts I x
  have hx : StrictMono xPts := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | norm_num [xPts]
  have hslopes : Antitone fun j : Fin 2 ↦
      (yPts j.succ - yPts j.castSucc) / (xPts j.succ - xPts j.castSucc) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | norm_num [xPts, yPts]
  have hconj : ∀ lam ∈ spec, star lam ∈ spec := fun lam hlam ↦ by
    rcases (by simpa [spec] using hlam :
        lam = -6 ∨ lam = -3 + 3 * Complex.I ∨ lam = -3 - 3 * Complex.I ∨ lam = 0) with
      rfl | rfl | rfl | rfl <;> simp [spec, sub_eq_add_neg]
  have hI3 : I (-3) = 3 := by simpa [I, xPts, yPts] using hullInterpolant_node hx yPts 1
  let r : Multiset ℂ := evenDegreeHullPE (-6) x I 0
  have hr_eq : r = {(-6 : ℂ), -3 + 3 * Complex.I, -3 - 3 * Complex.I} := by
    dsimp only [r, evenDegreeHullPE, evenDegreePE]; rw [Finset.univ_unique, Finset.sum_singleton]
    have hc1 : (⟨-3, 3⟩ : ℂ) = -3 + 3 * Complex.I := by apply Complex.ext <;> simp
    have hc2 : (⟨-3, -3⟩ : ℂ) = -3 - 3 * Complex.I := by apply Complex.ext <;> simp
    simp only [x, Pi.zero_apply, add_zero, hI3]
    rw [show ((-6 : ℝ) : ℂ) = (-6 : ℂ) from by norm_num, hc1, hc2, Multiset.insert_eq_cons,
      Multiset.insert_eq_cons, Multiset.singleton_add]
  have hnz : ∀ w ∈ r, w ≠ 0 := fun w hw ↦ by
    rw [hr_eq] at hw
    rcases (by simpa using hw : w = -6 ∨ w = -3 + 3 * Complex.I ∨ w = -3 - 3 * Complex.I) with
      rfl | rfl | rfl
    · norm_num
    · intro h0; have := congrArg Complex.re h0; norm_num at this
    · intro h0; have := congrArg Complex.re h0; norm_num at this
  have hord : HasExpAccuracyOrder (Polynomial.realFactorizedStabilityPoly r) 2 := by
    rw [Polynomial.hasExpAccuracyOrder_two_realFactorized_iff (map_star_evenDegreeHullPE _ _ _ _)]
    change -(r.map Inv.inv).sum = 1 / 2; rw [hr_eq]
    obtain ⟨hinv_sum, _⟩ := conj_pair_inv_sum_mul (a := (3 : ℝ)) (b := 3) (by norm_num)
    norm_num at hinv_sum
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons,
      Multiset.map_singleton, Multiset.sum_singleton]; rw [hinv_sum]; norm_num
  have hminRe : specMinScaledRe spec hspec 1 = -6 := specMinScaledRe_fourTwo spec hspec rfl
  have hdt : linearScaledTimestep (2 * (1 + 1)) 4 1 = 1 := linearScaledTimestep_self (by decide) 1
  have hstab : ∀ lam ∈ spec, (1 : ℂ) * lam ∈
      Dahlquist.stabilityRegion (Polynomial.factorizedStabilityPoly r).eval := fun lam hlam ↦ by
    rw [Dahlquist.mem_stabilityRegion_iff, one_mul]
    rcases (by simpa [spec] using hlam :
        lam = -6 ∨ lam = -3 + 3 * Complex.I ∨ lam = -3 - 3 * Complex.I ∨ lam = 0) with
      rfl | rfl | rfl | rfl
    · rw [Polynomial.factorizedStabilityPoly_eval_eq_one_of_mem (hr_eq ▸ by simp) (by norm_num),
        norm_one]
    · rw [Polynomial.factorizedStabilityPoly_eval_eq_one_of_mem (hr_eq ▸ by simp)
        (hnz _ (hr_eq ▸ by simp)), norm_one]
    · rw [Polynomial.factorizedStabilityPoly_eval_eq_one_of_mem (hr_eq ▸ by simp)
        (hnz _ (hr_eq ▸ by simp)), norm_one]
    · simp
  have hox : IsFeasibleOptX spec hspec 1 2 I 1 (-6) x :=
    ⟨by norm_num, by rw [hminRe]; exact ⟨le_rfl, by norm_num⟩,
      fun _ ↦ by rw [hminRe]; exact ⟨by norm_num, by norm_num⟩, hnz, hord, hstab⟩
  have hfx : IsFeasibleFixedX spec hspec 1 2 4 1 I (-6) x :=
    ⟨by decide, by norm_num, by simpa [hdt] using hox⟩
  have hfxy := hfx.to_fixedXY (by norm_num : (0 : ℝ) ≤ 1 / 50) ⟨0, by simp [spec], by simp⟩
  have hoxy : IsFeasibleOptXY spec hspec 1 2 I (1 / 50) 1 (-6) x 0 := by
    simpa [hdt] using hfxy.to_optXY
  exact ⟨hx, hconj, concaveOn_hullInterpolant hx hslopes, hfx, hfxy, hox, hoxy,
    hoxy.to_isTimestepFeasiblePE (by decide)⟩

end EvenDegreeOptimization

section DegeneracyWarning

/-- **Degeneracy warning (Sec. 5.3, line 876)**: for `p = 1` and any conjugation-closed finite
spectrum `Λ` avoiding `0` with `Λ.card ≤ S - 1` (`1 ≤ S`), placing pseudo-extrema at `Δt * λ`
makes arbitrarily large timesteps feasible (`¬ BddAbove`). -/
theorem not_bddAbove_isTimestepFeasiblePoly_one_of_card_le (Λ : Finset ℂ)
    (hconj : ∀ lam ∈ Λ, star lam ∈ Λ) (h0 : (0 : ℂ) ∉ Λ) {S : ℕ} (hS : 1 ≤ S)
    (hcard : Λ.card ≤ S - 1) :
    ¬ BddAbove {Δt : ℝ | IsTimestepFeasiblePoly (Λ : Set ℂ) S 1 Δt} := by
  rintro ⟨M, hM⟩; let Δt : ℝ := max M 0 + 1; have hΔt_pos : 0 < Δt := by positivity
  have hΛ_star : Λ.val.map star = Λ.val :=
    (Multiset.Nodup.ext (Λ.nodup.map star_injective) Λ.nodup).mpr fun z ↦ by
      simp only [Multiset.mem_map, Finset.mem_val]
      exact ⟨fun ⟨w, hw, hws⟩ ↦ hws ▸ hconj w hw, fun hz ↦ ⟨star z, hconj z hz, star_star z⟩⟩
  let r₀ : Multiset ℂ := Λ.val.map fun lam ↦ (Δt : ℂ) * lam
  let r : Multiset ℂ := r₀ + Multiset.replicate ((S - 1) - Λ.card) (-1 : ℂ)
  have hr_card : r.card = S - 1 := by
    simp only [r, r₀, Multiset.card_add, Multiset.card_map, Finset.card_val,
      Multiset.card_replicate]; omega
  have hr_nz : ∀ w ∈ r, w ≠ 0 := fun w hw ↦ by
    rcases Multiset.mem_add.mp hw with hw0 | hw1
    · obtain ⟨lam, hlam, rfl⟩ := Multiset.mem_map.mp hw0
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hΔt_pos.ne')
        fun hz ↦ h0 (hz ▸ Finset.mem_val.mp hlam)
    · rw [Multiset.eq_of_mem_replicate hw1]; norm_num
  have hr_conj : r.map star = r := by
    have hr0_conj : r₀.map star = r₀ := by
      calc r₀.map star = Λ.val.map fun lam ↦ (Δt : ℂ) * star lam := by
            rw [Multiset.map_map]; exact Multiset.map_congr rfl fun lam _ ↦ by simp
        _ = (Λ.val.map star).map fun lam ↦ (Δt : ℂ) * lam := by rw [Multiset.map_map]; rfl
        _ = r₀ := by rw [hΛ_star]
    rw [Multiset.map_add, hr0_conj, Multiset.map_replicate,
      show star (-1 : ℂ) = (-1 : ℂ) from by apply Complex.ext <;> simp]
  have hadm : IsAdmissiblePseudoExtrema S 1 r :=
    ⟨le_rfl, hr_card, hr_nz, hr_conj, fun k hk ↦ by have := Finset.mem_Icc.mp hk; omega⟩
  have hfeas_pe : IsTimestepFeasiblePE (Λ : Set ℂ) S 1 Δt := by
    refine ⟨hΔt_pos.le, r, hadm, fun lam hlam ↦ ?_⟩
    rw [Dahlquist.mem_stabilityRegion_iff]
    have hmem : (Δt : ℂ) * lam ∈ r :=
      Multiset.mem_add.mpr (Or.inl (Multiset.mem_map.mpr ⟨lam, hlam, rfl⟩))
    rw [Polynomial.factorizedStabilityPoly_eval_eq_one_of_mem hmem (hr_nz _ hmem), norm_one]
  linarith [hM ((isTimestepFeasiblePoly_iff_isTimestepFeasiblePE hS le_rfl Δt).mpr hfeas_pe),
    le_max_left M 0]

/-- Second-order degeneracy witness (`S = 3, p = 2`) on the singleton spectrum `{(-1 : ℂ)}`:
setting `r₁ = -Δt` and balancing `r₂ = -(1 / 2 - 1 / Δt)⁻¹` yields arbitrarily large feasible
timesteps (`¬ BddAbove`). -/
theorem not_bddAbove_isTimestepFeasiblePoly_two_singleton :
    ¬ BddAbove {Δt : ℝ | IsTimestepFeasiblePoly {(-1 : ℂ)} 3 2 Δt} := by
  rintro ⟨M, hM⟩; let Δt : ℝ := max M 2 + 1
  have hΔt_gt2 : 2 < Δt := by have := le_max_right M 2; linarith
  have hΔt_pos : 0 < Δt := by linarith
  have hbal_pos : 0 < 1 / 2 - 1 / Δt := by
    have := one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 2) hΔt_gt2; linarith
  let r₁ : ℂ := (-Δt : ℂ); let r₂ : ℂ := -(((1 / 2 - 1 / Δt : ℝ)⁻¹ : ℝ) : ℂ)
  let r : Multiset ℂ := {r₁, r₂}
  have hr₁_ne : r₁ ≠ 0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hΔt_pos.ne')
  have hr₂_ne : r₂ ≠ 0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (inv_ne_zero hbal_pos.ne'))
  have hr_nz : ∀ w ∈ r, w ≠ 0 := fun w hw ↦ by
    rcases (by simpa [r] using hw : w = r₁ ∨ w = r₂) with rfl | rfl <;> assumption
  have hr_conj : r.map star = r := by
    have hs1 : star r₁ = r₁ := by apply Complex.ext <;> simp [r₁]
    have hs2 : star r₂ = r₂ := by apply Complex.ext <;> simp [r₂]
    simp only [r, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, hs1, hs2]
  have hr_vieta : -(r.map Inv.inv).sum = 1 / 2 := by
    simp only [r, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons,
      Multiset.map_singleton, Multiset.sum_singleton]
    rw [show r₁⁻¹ = -((Δt : ℂ)⁻¹) by simp [r₁],
      show r₂⁻¹ = -(((1 / 2 - 1 / Δt : ℝ) : ℂ)) by simp [r₂]]; push_cast; ring
  have hord : HasExpAccuracyOrder (Polynomial.realFactorizedStabilityPoly r) 2 :=
    (Polynomial.hasExpAccuracyOrder_two_realFactorized_iff hr_conj).mpr hr_vieta
  have hadm : IsAdmissiblePseudoExtrema 3 2 r :=
    (isAdmissiblePseudoExtrema_iff_realFactorized (by decide) (by decide)).mpr
      ⟨by simp [r], hr_nz, hr_conj,
        ⟨by rw [Polynomial.natDegree_realFactorizedStabilityPoly hr_nz hr_conj]; simp [r], hord⟩⟩
  have hfeas_pe : IsTimestepFeasiblePE {(-1 : ℂ)} 3 2 Δt := by
    refine ⟨hΔt_pos.le, r, hadm, fun lam hlam ↦ ?_⟩
    rw [Set.mem_singleton_iff] at hlam; subst hlam
    rw [Dahlquist.mem_stabilityRegion_iff, show (Δt : ℂ) * (-1 : ℂ) = r₁ from by simp [r₁],
      Polynomial.factorizedStabilityPoly_eval_eq_one_of_mem (by simp [r]) hr₁_ne, norm_one]
  linarith [hM ((isTimestepFeasiblePoly_iff_isTimestepFeasiblePE (by decide) (by decide) Δt).mpr
    hfeas_pe), le_max_left M 2]

end DegeneracyWarning

section AlphaShapes

/-- Open disk of radius `1 / α` centered at `c` containing no point of `S` (`0 < α`). -/
def IsAlphaEmptyDisk (S : Set ℂ) (α : ℝ) (c : ℂ) : Prop :=
  0 < α ∧ ∀ s ∈ S, s ∉ Metric.ball c (1 / α)

/-- Definitional expansion of `IsAlphaEmptyDisk`. -/
lemma isAlphaEmptyDisk_def (S : Set ℂ) (α : ℝ) (c : ℂ) :
    IsAlphaEmptyDisk S α c = (0 < α ∧ ∀ s ∈ S, s ∉ Metric.ball c (1 / α)) := rfl

/-- Characterization of `IsAlphaEmptyDisk`. -/
@[simp, grind =] lemma isAlphaEmptyDisk_iff {S : Set ℂ} {α : ℝ} {c : ℂ} :
    IsAlphaEmptyDisk S α c ↔ 0 < α ∧ ∀ s ∈ S, s ∉ Metric.ball c (1 / α) := Iff.rfl

/-- Rolling-disk alpha-shape exposed edge `(p, q)` (`0 < α`, `p ≠ q`, `p, q ∈ S`, and an empty
open disk of radius `1 / α` whose boundary passes through `p` and `q`). -/
def IsAlphaExposedEdge (S : Set ℂ) (α : ℝ) (p q : ℂ) : Prop := 0 < α ∧ p ∈ S ∧ q ∈ S ∧
  p ≠ q ∧ ∃ c : ℂ, IsAlphaEmptyDisk S α c ∧ ‖p - c‖ = 1 / α ∧ ‖q - c‖ = 1 / α

/-- Definitional expansion of `IsAlphaExposedEdge`. -/
lemma isAlphaExposedEdge_def (S : Set ℂ) (α : ℝ) (p q : ℂ) : IsAlphaExposedEdge S α p q =
    (0 < α ∧ p ∈ S ∧ q ∈ S ∧ p ≠ q ∧
      ∃ c : ℂ, IsAlphaEmptyDisk S α c ∧ ‖p - c‖ = 1 / α ∧ ‖q - c‖ = 1 / α) := rfl

/-- `α = 0` limiting straight-line exposed edge `(p, q)`: a nonzero real continuous linear
functional `l` maximized along `p, q` with no points of `S` on `openSegment ℝ p q`. -/
def IsZeroAlphaExposedEdge (S : Set ℂ) (p q : ℂ) : Prop :=
  p ∈ S ∧ q ∈ S ∧ p ≠ q ∧ ∃ l : ℂ →L[ℝ] ℝ, l ≠ 0 ∧ l p = l q ∧
    (∀ s ∈ S, l s ≤ l p) ∧ (∀ s ∈ S, l s = l p → s ∉ openSegment ℝ p q)

/-- Definitional expansion of `IsZeroAlphaExposedEdge`. -/
lemma isZeroAlphaExposedEdge_def (S : Set ℂ) (p q : ℂ) : IsZeroAlphaExposedEdge S p q =
    (p ∈ S ∧ q ∈ S ∧ p ≠ q ∧ ∃ l : ℂ →L[ℝ] ℝ, l ≠ 0 ∧ l p = l q ∧ (∀ s ∈ S, l s ≤ l p) ∧
      (∀ s ∈ S, l s = l p → s ∉ openSegment ℝ p q)) := rfl

/-- Any supporting functional `l : ℂ →L[ℝ] ℝ` constant on `{p, q} ⊆ S` exposes the face
`convexHull ℝ S ∩ {z | l z = l p}` containing `segment ℝ p q`. -/
theorem isExposed_inter_eq_of_support {S : Set ℂ} {p q : ℂ} (hp : p ∈ S) (hq : q ∈ S)
    {l : ℂ →L[ℝ] ℝ} (hlpq : l p = l q) (hle : ∀ s ∈ S, l s ≤ l p) :
    segment ℝ p q ⊆ convexHull ℝ S ∩ {z | l z = l p} ∧
      IsExposed ℝ (convexHull ℝ S) (convexHull ℝ S ∩ {z | l z = l p}) := by
  have hseg : segment ℝ p q ⊆ convexHull ℝ S ∩ {z | l z = l p} := by
    refine Set.subset_inter (segment_subset_convexHull hp hq) ?_
    rintro z ⟨a, b, -, -, hab, rfl⟩; change l (a • p + b • q) = l p
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← hlpq, ← add_mul, hab, one_mul]
  have hhull_le : ∀ y ∈ convexHull ℝ S, l y ≤ l p :=
    convexHull_min (fun s hs ↦ hle s hs) (convex_halfSpace_le l.toLinearMap.isLinear (l p))
  refine ⟨hseg, fun _ ↦ ⟨l, Set.Subset.antisymm ?_ ?_⟩⟩
  · rintro z ⟨hz_hull, hzl⟩; exact ⟨hz_hull, fun y hy ↦ hzl.symm ▸ hhull_le y hy⟩
  · rintro z ⟨hz_hull, hzmax⟩
    exact ⟨hz_hull, le_antisymm (hhull_le z hz_hull) (hzmax p (subset_convexHull ℝ S hp))⟩

/-- **`α = 0` exposes a convex hull face**: every `IsZeroAlphaExposedEdge` edge lies in an
exposed face of `convexHull ℝ S` cut out by a nonzero supporting functional. -/
theorem isExposed_of_isZeroAlphaExposedEdge {S : Set ℂ} {p q : ℂ}
    (h : IsZeroAlphaExposedEdge S p q) :
    ∃ l : ℂ →L[ℝ] ℝ, l ≠ 0 ∧ segment ℝ p q ⊆ convexHull ℝ S ∩ {z | l z = l p} ∧
      IsExposed ℝ (convexHull ℝ S) (convexHull ℝ S ∩ {z | l z = l p}) := by
  obtain ⟨hp, hq, _, l, hl0, hlpq, hle, _⟩ := h
  obtain ⟨hseg, hexp⟩ := isExposed_inter_eq_of_support hp hq hlpq hle
  exact ⟨l, hl0, hseg, hexp⟩

private lemma complex_orthonormal_norm_sq {d n : ℂ} (hd : ‖d‖ = 1) (hn : ‖n‖ = 1)
    (horth : (d * star n).re = 0) :
    (∀ w : ℂ, ‖w‖ ^ 2 = ((w * star d).re) ^ 2 + ((w * star n).re) ^ 2) ∧
      (∀ w : ℂ, (w * star n).re = 0 → w = ((w * star d).re) • d) := by
  let u : ℂ := n * star d
  have hu_norm : ‖u‖ = 1 := by simp [u, hd, hn]
  have hu_re : u.re = 0 := by
    have hstar : star u = d * star n := by simp only [u, star_mul, star_star]
    rw [← Complex.conj_re u]; change (star u).re = 0; rw [hstar, horth]
  have hu_sq : u.im ^ 2 = 1 := by
    have hns : Complex.normSq u = 1 := by rw [Complex.normSq_eq_norm_sq, hu_norm, one_pow]
    rw [Complex.normSq_apply, hu_re] at hns; nlinarith
  have hd_mul : d * star d = 1 := by rw [RCLike.star_def, Complex.mul_conj', hd]; simp
  have hnd : u * d = n := by calc u * d = n * (d * star d) := by simp only [u]; ring
    _ = n := by rw [hd_mul, mul_one]
  have hwn_eq : ∀ w : ℂ, (w * star n).re = u.im * (w * star d).im := fun w ↦ by
    have hwn : w * star n = (w * star d) * star u := by
      calc w * star n = (w * (d * star d)) * star (u * d) := by rw [hd_mul, mul_one, hnd]
        _ = (w * star d) * (d * star d) * star u := by simp only [star_mul]; ring
        _ = (w * star d) * star u := by rw [hd_mul, mul_one]
    rw [hwn, Complex.mul_re, show (star u).re = u.re from Complex.conj_re u,
      show (star u).im = -u.im from Complex.conj_im u, hu_re]; ring
  refine ⟨fun w ↦ ?_, fun w hw0 ↦ ?_⟩
  · have hz_norm : ‖w * star d‖ ^ 2 = ‖w‖ ^ 2 := by simp [hd]
    rw [← hz_norm, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hwn_eq, mul_pow, hu_sq,
      one_mul, sq, sq]
  · have hu_im_ne : u.im ≠ 0 := fun h0 ↦ by rw [h0] at hu_sq; norm_num at hu_sq
    have hz_im : (w * star d).im = 0 :=
      (mul_eq_zero.mp ((hwn_eq w).symm.trans hw0)).resolve_left hu_im_ne
    have hz_real : w * star d = ((w * star d).re : ℂ) :=
      Complex.ext (by simp) (by simpa using hz_im)
    calc w = w * (d * star d) := by rw [hd_mul, mul_one]
      _ = (w * star d) * d := by ring
      _ = ((w * star d).re : ℂ) * d := by conv_lhs => rw [hz_real]
      _ = ((w * star d).re) • d := by rw [Complex.real_smul]

private lemma complex_norm_sq_sub_center {d n : ℂ} (m : ℂ) {hlen R k : ℝ} (hn : ‖n‖ = 1)
    (horth : (d * star n).re = 0) (hk_sq : k ^ 2 = R ^ 2 - hlen ^ 2)
    (hpyth : ∀ w : ℂ, ‖w‖ ^ 2 = ((w * star d).re) ^ 2 + ((w * star n).re) ^ 2) (w : ℂ) :
    ‖w - (m + k • n)‖ ^ 2 - R ^ 2 =
      (‖w - m‖ ^ 2 - hlen ^ 2) + 2 * k * (-((w - m) * star n).re) := by
  have hsub : w - (m + k • n) = (w - m) - k • n := by abel
  have hnd0 : (n * star d).re = 0 := by
    have : star (n * star d) = d * star n := by simp only [star_mul, star_star]
    rw [← Complex.conj_re (n * star d)]; change (star (n * star d)).re = 0; rw [this, horth]
  have hnn : (n * star n).re = 1 := by rw [RCLike.star_def, Complex.mul_conj', hn]; simp
  have hre1 : ((w - (m + k • n)) * star d).re = ((w - m) * star d).re := by
    rw [hsub, sub_mul, Complex.sub_re, Complex.real_smul, mul_assoc]
    have : ((k : ℂ) * (n * star d)).re = k * (n * star d).re := by simp [Complex.mul_re]
    rw [this, hnd0, mul_zero, sub_zero]
  have hre2 : ((w - (m + k • n)) * star n).re = ((w - m) * star n).re - k := by
    rw [hsub, sub_mul, Complex.sub_re, Complex.real_smul, mul_assoc]
    have : ((k : ℂ) * (n * star n)).re = k * (n * star n).re := by simp [Complex.mul_re]
    rw [this, hnn, mul_one]
  rw [hpyth (w - (m + k • n)), hre1, hre2, hpyth (w - m)]
  calc ((w - m) * star d).re ^ 2 + (((w - m) * star n).re - k) ^ 2 - R ^ 2
      = (((w - m) * star d).re ^ 2 + ((w - m) * star n).re ^ 2) + k ^ 2 - R ^ 2 +
          2 * k * (-((w - m) * star n).re) := by ring
    _ = (((w - m) * star d).re ^ 2 + ((w - m) * star n).re ^ 2 - hlen ^ 2) +
          2 * k * (-((w - m) * star n).re) := by rw [hk_sq]; ring

/-- **Small `α > 0` recovery**: for a finite set `S : Finset ℂ`, every `α = 0` exposed edge
`(p, q)` persists as an `IsAlphaExposedEdge` for all sufficiently small `0 < α ≤ α₀`. -/
theorem exists_alpha_exposed_of_isZeroAlphaExposedEdge {S : Finset ℂ} {p q : ℂ}
    (h : IsZeroAlphaExposedEdge (S : Set ℂ) p q) :
    ∃ α₀ > 0, ∀ α : ℝ, 0 < α → α ≤ α₀ → IsAlphaExposedEdge (S : Set ℂ) α p q := by
  obtain ⟨hp, hq, hpq, l, hl0, hlpq, hle, hnoopen⟩ := h
  let v : ℂ := ⟨l 1, l Complex.I⟩
  have hl_eq : ∀ z : ℂ, l z = (z * star v).re := fun z ↦ by
    have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := by apply Complex.ext <;> simp
    conv_lhs => rw [hz, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    simp [v, Complex.mul_re]
  have hv_ne : v ≠ 0 := fun hv0 ↦ hl0 <| ContinuousLinearMap.ext fun z ↦ by
    rw [hl_eq]; simp [congrArg Complex.re hv0, congrArg Complex.im hv0, Complex.mul_re]
  have hv_norm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  let n : ℂ := (‖v‖⁻¹ : ℝ) • v
  have hn_norm : ‖n‖ = 1 := by simp [n, inv_mul_cancel₀ hv_norm_pos.ne']
  have hqp_norm_pos : 0 < ‖q - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hpq.symm)
  let d : ℂ := (‖q - p‖⁻¹ : ℝ) • (q - p)
  have hd_norm : ‖d‖ = 1 := by simp [d, inv_mul_cancel₀ hqp_norm_pos.ne']
  have horth : (d * star n).re = 0 := by
    have hld : ((q - p) * star v).re = 0 := by rw [← hl_eq, map_sub, hlpq, sub_self]
    have hdn : d * star n = (‖q - p‖⁻¹ * ‖v‖⁻¹ : ℝ) • ((q - p) * star v) := by
      simp only [d, n, Complex.real_smul, star_mul, Complex.star_def, Complex.conj_ofReal]
      push_cast; ring
    rw [hdn, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hld]; ring
  obtain ⟨hpyth, hcol⟩ := complex_orthonormal_norm_sq hd_norm hn_norm horth
  let m : ℂ := (1 / 2 : ℝ) • (p + q); let hlen : ℝ := ‖q - p‖ / 2
  have hlen_pos : 0 < hlen := by positivity
  have hpm_norm : ‖p - m‖ = hlen := by
    have : p - m = (-1 / 2 : ℝ) • (q - p) := by simp only [m, Complex.real_smul]; push_cast; ring
    rw [this, norm_smul, Real.norm_eq_abs, show |(-1 / 2 : ℝ)| = 1 / 2 by norm_num]; ring
  have hqm_norm : ‖q - m‖ = hlen := by
    have : q - m = (1 / 2 : ℝ) • (q - p) := by simp only [m, Complex.real_smul]; push_cast; ring
    rw [this, norm_smul, Real.norm_eq_abs, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]; ring
  let ys : ℂ → ℝ := fun s ↦ ((s - m) * star n).re
  have hys_eq : ∀ s : ℂ, ys s = ‖v‖⁻¹ * (l s - l p) := fun s ↦ by
    have hlm : l m = l p := by simp only [m, map_smul, map_add, smul_eq_mul, hlpq]; ring
    rw [← hlm, ← map_sub l s m, hl_eq]; dsimp only [ys, n]
    rw [Complex.real_smul, star_mul, Complex.star_def, Complex.conj_ofReal]
    simp [Complex.mul_re]; ring
  have hys_nonpos : ∀ s ∈ S, ys s ≤ 0 := fun s hs ↦ by
    rw [hys_eq]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hv_norm_pos.le) (sub_nonpos.mpr (hle s hs))
  let M₀ : ℝ := ∑ s ∈ S, if hlt : ys s < 0 then hlen ^ 2 / (2 * (-ys s)) else 0
  have hM₀_nonneg : 0 ≤ M₀ := Finset.sum_nonneg fun s _ ↦ by
    split_ifs with ht <;> [exact div_nonneg (sq_nonneg _) (by linarith); exact le_rfl]
  let α₀ : ℝ := 1 / (hlen + M₀ + 1)
  refine ⟨α₀, by dsimp [α₀]; positivity, fun α hαpos hαle ↦ ?_⟩
  let R : ℝ := 1 / α
  have hR_ge : hlen + M₀ + 1 ≤ R := (le_one_div hαpos (by linarith : 0 < hlen + M₀ + 1)).mp hαle
  have hk_sq_pos : 0 < R ^ 2 - hlen ^ 2 := sub_pos.mpr (sq_lt_sq' (by linarith) (by linarith))
  let k : ℝ := Real.sqrt (R ^ 2 - hlen ^ 2)
  have hk_sq : k ^ 2 = R ^ 2 - hlen ^ 2 := Real.sq_sqrt hk_sq_pos.le
  have hk_ge_M₀ : M₀ ≤ k := by
    rw [← Real.sqrt_sq hM₀_nonneg]; refine Real.sqrt_le_sqrt ?_
    have hsq_le : (hlen + M₀) ^ 2 ≤ R ^ 2 := by nlinarith
    nlinarith [mul_nonneg hlen_pos.le hM₀_nonneg]
  let c : ℂ := m + k • n
  have hpc_norm : ‖p - c‖ = R := by
    have h := complex_norm_sq_sub_center m hn_norm horth hk_sq hpyth p
    have hp0 : ((p - m) * star n).re = 0 := by change ys p = 0; rw [hys_eq p, sub_self, mul_zero]
    rw [hp0, hpm_norm, neg_zero, mul_zero, sub_self, add_zero] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp (sub_eq_zero.mp h)
  have hqc_norm : ‖q - c‖ = R := by
    have h := complex_norm_sq_sub_center m hn_norm horth hk_sq hpyth q
    have hq0 : ((q - m) * star n).re = 0 := by
      change ys q = 0; rw [hys_eq q, hlpq, sub_self, mul_zero]
    rw [hq0, hqm_norm, neg_zero, mul_zero, sub_self, add_zero] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp (sub_eq_zero.mp h)
  refine ⟨hαpos, hp, hq, hpq, c, ⟨hαpos, fun s hs hball ↦ ?_⟩, hpc_norm, hqc_norm⟩
  rw [Metric.mem_ball, dist_eq_norm] at hball
  have hsc_lt : ‖s - c‖ ^ 2 < R ^ 2 := sq_lt_sq' (by linarith [norm_nonneg (s - c)]) hball
  have hsc_sq := complex_norm_sq_sub_center m hn_norm horth hk_sq hpyth s
  rcases (hys_nonpos s hs).lt_or_eq with hlt | heq0
  · have hterm_le : hlen ^ 2 / (2 * (-ys s)) ≤ M₀ := by
      have hsingle := Finset.single_le_sum
        (f := fun t ↦ if ys t < 0 then hlen ^ 2 / (2 * (-ys t)) else 0)
        (fun t _ ↦ by
          split_ifs with ht <;> [exact div_nonneg (sq_nonneg _) (by linarith); exact le_rfl]) hs
      rwa [ite_eq_left hlt] at hsingle
    have h2k : hlen ^ 2 ≤ 2 * k * (-ys s) := by
      have hden : 0 < 2 * (-ys s) := by linarith
      calc hlen ^ 2 = (hlen ^ 2 / (2 * (-ys s))) * (2 * (-ys s)) :=
            (div_mul_cancel₀ _ hden.ne').symm
        _ ≤ k * (2 * (-ys s)) := mul_le_mul_of_nonneg_right (hterm_le.trans hk_ge_M₀) hden.le
        _ = 2 * k * (-ys s) := by ring
    change ‖s - c‖ ^ 2 - R ^ 2 = (‖s - m‖ ^ 2 - hlen ^ 2) + 2 * k * (-ys s) at hsc_sq
    nlinarith [sq_nonneg ‖s - m‖]
  · have hls : l s = l p := by
      have := hys_eq s; rw [heq0] at this
      linarith [(mul_eq_zero.mp this.symm).resolve_left (inv_ne_zero hv_norm_pos.ne')]
    have hs_col := hcol (s - m) heq0; let xs : ℝ := ((s - m) * star d).re
    change s - m = xs • d at hs_col
    have hxs_ge : hlen ≤ |xs| := by
      by_contra! hxs_lt; obtain ⟨h1, h2⟩ := abs_lt.mp hxs_lt
      have ht_mem : (hlen + xs) / (2 * hlen) ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨div_pos (by linarith) (by positivity), by rw [div_lt_one (by positivity)]; linarith⟩
      have hseg : (1 - (hlen + xs) / (2 * hlen)) • p + ((hlen + xs) / (2 * hlen)) • q = s := by
        rw [eq_add_of_sub_eq' hs_col]; simp only [m, hlen, d, Complex.real_smul]; push_cast
        field_simp [Complex.ofReal_ne_zero.mpr hqp_norm_pos.ne']; ring
      exact hnoopen s hs hls ((openSegment_eq_image ℝ p q).symm ▸ ⟨_, ht_mem, hseg⟩)
    have hsm_ge : hlen ^ 2 ≤ ‖s - m‖ ^ 2 := by
      rw [hpyth (s - m)]; change xs ^ 2 + (ys s) ^ 2 ≥ hlen ^ 2
      rw [heq0, zero_pow (by decide), add_zero, ← sq_abs xs]
      exact sq_le_sq' (by linarith [abs_nonneg xs]) hxs_ge
    change ‖s - c‖ ^ 2 - R ^ 2 = (‖s - m‖ ^ 2 - hlen ^ 2) + 2 * k * (-ys s) at hsc_sq
    rw [heq0, neg_zero, mul_zero, add_zero] at hsc_sq; linarith

/-- **Large `α` isolation (disjoint 0-skeleton)**: for any finite set `S : Finset ℂ`, there is a
cutoff `α₁ > 0` above which no pair `(p, q)` can form an alpha-exposed edge. -/
theorem exists_not_isAlphaExposedEdge_of_gt (S : Finset ℂ) :
    ∃ α₁ > 0, ∀ α : ℝ, α₁ < α → ∀ p q : ℂ, ¬ IsAlphaExposedEdge (S : Set ℂ) α p q := by
  let α₁ : ℝ := 1 + ∑ p ∈ S, ∑ q ∈ S, if p = q then 0 else 2 / ‖p - q‖
  have hα₁_pos : 0 < α₁ := by
    have hsum : 0 ≤ ∑ p ∈ S, ∑ q ∈ S, if p = q then (0 : ℝ) else 2 / ‖p - q‖ :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
    linarith
  refine ⟨α₁, hα₁_pos, fun α hα p q ⟨hαpos, hp, hq, hpq, c, _, hpc, hqc⟩ ↦ ?_⟩
  have hterm : 2 / ‖p - q‖ ≤ α₁ := by
    have h1 : (if p = q then (0 : ℝ) else 2 / ‖p - q‖) ≤
        ∑ q' ∈ S, if p = q' then (0 : ℝ) else 2 / ‖p - q'‖ :=
      Finset.single_le_sum (f := fun q' ↦ if p = q' then (0 : ℝ) else 2 / ‖p - q'‖)
        (fun _ _ ↦ by split_ifs <;> positivity) hq
    have h2 : (∑ q' ∈ S, if p = q' then (0 : ℝ) else 2 / ‖p - q'‖) ≤
        ∑ p' ∈ S, ∑ q' ∈ S, if p' = q' then (0 : ℝ) else 2 / ‖p' - q'‖ :=
      Finset.single_le_sum (f := fun p' ↦ ∑ q' ∈ S, if p' = q' then (0 : ℝ) else 2 / ‖p' - q'‖)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity) hp
    rw [ite_eq_right hpq] at h1; linarith [h1.trans h2]
  have hpq_pos : 0 < ‖p - q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hpq)
  have hlt : 2 / α < ‖p - q‖ :=
    (div_lt_iff₀ hαpos).mpr (by linarith [(div_lt_iff₀ hpq_pos).mp (hterm.trans_lt hα)])
  have htri : ‖p - q‖ ≤ 2 / α := calc ‖p - q‖ = ‖(p - c) - (q - c)‖ := by ring_nf
    _ ≤ ‖p - c‖ + ‖q - c‖ := norm_sub_le _ _
    _ = 1 / α + 1 / α := by rw [hpc, hqc]
    _ = 2 / α := by ring
  linarith

/-- Non-convex 4-point chevron spectrum `{0, -2 + i, -2 - i, -1 / 2}`. -/
noncomputable def chevronSet : Finset ℂ := {0, -2 + Complex.I, -2 - Complex.I, -1 / 2}

/-- **Non-convex alpha-shape separation witness (`subsec:AlphaShapes`)**: `-1 / 2` lies strictly in
the interior of `convexHull ℝ chevronSet` (hence cannot be exposed at `α = 0`), whereas there
exists `α > 0` realizing `(0, -1 / 2)` as an alpha-exposed edge. -/
theorem chevron_nonconvex_alpha_separation :
    (-1 / 2 : ℂ) ∈ interior (convexHull ℝ (chevronSet : Set ℂ)) ∧
      ¬ IsZeroAlphaExposedEdge (chevronSet : Set ℂ) 0 (-1 / 2) ∧
      ∃ α > 0, IsAlphaExposedEdge (chevronSet : Set ℂ) α 0 (-1 / 2) := by
  have hball_sub : Metric.ball (-1 / 2 : ℂ) (1 / 8) ⊆ convexHull ℝ (chevronSet : Set ℂ) := by
    intro z hz; rw [Metric.mem_ball, dist_eq_norm] at hz
    have hre_abs : |z.re + 1 / 2| ≤ ‖z - (-1 / 2 : ℂ)‖ := by
      have := Complex.abs_re_le_norm (z - (-1 / 2 : ℂ))
      simpa [show (z - (-1 / 2 : ℂ)).re = z.re + 1 / 2 by simp; ring] using this
    have him_abs : |z.im| ≤ ‖z - (-1 / 2 : ℂ)‖ := by
      simpa using Complex.abs_im_le_norm (z - (-1 / 2 : ℂ))
    have hre_bd := abs_lt.mp (hre_abs.trans_lt hz); have him_bd := abs_lt.mp (him_abs.trans_lt hz)
    let w : Fin 3 → ℝ := ![1 + z.re / 2, (-z.re / 2 + z.im) / 2, (-z.re / 2 - z.im) / 2]
    let pts : Fin 3 → ℂ := ![0, -2 + Complex.I, -2 - Complex.I]
    have hz_comb : ∑ i : Fin 3, w i • pts i = z := by
      rw [Fin.sum_univ_three]; dsimp [w, pts]; apply Complex.ext <;> simp <;> ring
    exact mem_convexHull_of_exists_fintype w pts
      (fun i ↦ by fin_cases i <;> dsimp [w] <;> linarith)
      (by rw [Fin.sum_univ_three]; dsimp [w]; ring)
      (fun i ↦ by fin_cases i <;> simp [pts, chevronSet]) hz_comb
  have hint : (-1 / 2 : ℂ) ∈ interior (convexHull ℝ (chevronSet : Set ℂ)) :=
    mem_interior.mpr ⟨Metric.ball (-1 / 2 : ℂ) (1 / 8), hball_sub, Metric.isOpen_ball,
      Metric.mem_ball_self (by norm_num)⟩
  have hnot0 : ¬ IsZeroAlphaExposedEdge (chevronSet : Set ℂ) 0 (-1 / 2) := by
    rintro ⟨_, _, _, l, hl0, hlpq, hle, _⟩
    have hl_half : l (-1 / 2 : ℂ) = 0 := by rw [← hlpq, map_zero]
    have hl_neg2 : l (-2 : ℂ) = 0 := by
      rw [show (-2 : ℂ) = (4 : ℝ) • (-1 / 2 : ℂ) by norm_num [Complex.real_smul], map_smul,
        hl_half, smul_zero]
    have hl_p : l (-2 + Complex.I) ≤ 0 := by simpa using hle (-2 + Complex.I) (by simp [chevronSet])
    have hl_m : l (-2 - Complex.I) ≤ 0 := by simpa using hle (-2 - Complex.I) (by simp [chevronSet])
    have hl_sum : l (-2 + Complex.I) + l (-2 - Complex.I) = 0 := by
      rw [← map_add, show (-2 + Complex.I) + (-2 - Complex.I) = (2 : ℝ) • (-2 : ℂ) from by
        simp [Complex.real_smul]; ring, map_smul, hl_neg2, smul_zero]
    have hl_I : l Complex.I = 0 := by
      have hl_p0 : l (-2 + Complex.I) = 0 := by linarith
      rw [map_add, hl_neg2, zero_add] at hl_p0; exact hl_p0
    have hl_1 : l 1 = 0 := by
      rw [show (1 : ℂ) = (-2 : ℝ) • (-1 / 2 : ℂ) by norm_num [Complex.real_smul], map_smul,
        hl_half, smul_zero]
    exact hl0 <| ContinuousLinearMap.ext fun z ↦ by
      have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := by apply Complex.ext <;> simp
      rw [hz, map_add, map_smul, map_smul, hl_1, hl_I]; simp
  have halpha : ∃ α > 0, IsAlphaExposedEdge (chevronSet : Set ℂ) α 0 (-1 / 2) := by
    refine ⟨4, by norm_num, by norm_num, by simp [chevronSet], by simp [chevronSet], by norm_num,
      (-1 / 4 : ℂ), ⟨by norm_num, fun s hs hball ↦ ?_⟩, by norm_num, by norm_num⟩
    rw [Metric.mem_ball, dist_eq_norm] at hball
    rcases (by simpa [chevronSet] using hs :
        s = 0 ∨ s = -2 + Complex.I ∨ s = -2 - Complex.I ∨ s = -1 / 2) with rfl | rfl | rfl | rfl
    · norm_num at hball
    · have hre := Complex.abs_re_le_norm (-2 + Complex.I + 1 / 4)
      rw [show (-2 + Complex.I - -1 / 4 : ℂ) = -2 + Complex.I + 1 / 4 by ring] at hball
      rw [show (-2 + Complex.I + 1 / 4 : ℂ).re = -7 / 4 by norm_num] at hre
      norm_num at hre; linarith
    · have hre := Complex.abs_re_le_norm (-2 - Complex.I + 1 / 4)
      rw [show (-2 - Complex.I - -1 / 4 : ℂ) = -2 - Complex.I + 1 / 4 by ring] at hball
      rw [show (-2 - Complex.I + 1 / 4 : ℂ).re = -7 / 4 by norm_num] at hre
      norm_num at hre; linarith
    · norm_num at hball
  exact ⟨hint, hnot0, halpha⟩

end AlphaShapes

end NumericalAnalysis

end Papers.arxiv_2402_12140
