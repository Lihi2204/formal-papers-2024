module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Brilli, Ana L. Custódio, Giampaolo
   Liuzzi, Everton J. Silva, "Nonlinear Derivative-free Constrained Optimization with a
   Penalty-Interior Point Method and Direct Search", arXiv:2407.21634,
   https://arxiv.org/abs/2407.21634. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_21634.Algorithm
public import Papers.arxiv_2407_21634.Optimality

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Sequences

/-!
# Lagrange Multiplier Boundedness and Main KKT Convergence Theorem

Formalizes the approximate Lagrange multiplier functions, subsequence geometry stabilization,
intermediate mean-value points on rejected poll steps, multiplier-difference vanishing limits,
boundedness of approximate multipliers under MFCQ, and the main KKT convergence theorem for
Algorithm LOG-DS under standard Lean axioms.

## Main declarations

- **Approximate Lagrange multipliers**: `ProblemP.lambdaApprox`, `ProblemP.lambdaApprox_def`,
  `ProblemP.lambdaApprox_of_mem_Gint`, `ProblemP.lambdaApprox_of_mem_Gext`,
  `ProblemP.lambdaApprox_nonneg`, `ProblemP.muApprox`, `ProblemP.muApprox_def`,
  `ProblemP.muApproxPaper`, `ProblemP.muApproxPaper_def`,
  `ProblemP.abs_muApproxPaper_eq_abs_muApprox`,
  `ProblemP.gradient_meritReal_eq_lambdaApprox_muApprox`.
- **Subsequence geometry & intermediate points**: `limit_mem_polyhedron_inter_omegaInt`,
  `exists_const_D_subseq`, `exists_eps_cone_stabilize`, `exists_intermediate_points`.
- **Multiplier-difference limits**: `tendsto_abs_sub_lambdaApprox_Gint`,
  `tendsto_abs_sub_lambdaApprox_Gext`, `tendsto_abs_sub_lambdaApprox`,
  `tendsto_abs_sub_muApprox`, `tendsto_abs_sub_muApproxPaper`.
- **Main convergence theorems**: `theo_bounded_multipliers`, `main_theorem_subseq`,
  `main_theorem`, `exists_clusterPt_Krho`.

## Source correspondence

Anchored to `Brilli_Custodio_Liuzzi_Silva_2025.tex`:
- Section 3 (`main_theorem`): `ProblemP.lambdaApprox`, `ProblemP.muApprox`,
  `ProblemP.muApproxPaper`, `main_theorem_subseq`, `main_theorem`, `exists_clusterPt_Krho`.
- Appendix B (`theo:bounded_multipliers`, `eq_ap:lim_lambda_log`, `eq_ap:lim_lambda_ext`,
  `eq_ap:lim_mu`): `tendsto_abs_sub_lambdaApprox_Gint`, `tendsto_abs_sub_lambdaApprox_Gext`,
  `tendsto_abs_sub_muApprox`, `tendsto_abs_sub_muApproxPaper`, `theo_bounded_multipliers`.

## Formalization Notes

The signed multiplier `ProblemP.muApprox` retains the exact factor `Real.sign (P.eqCon j x)`
from `ProblemP.gradient_meritReal`, whereas the source writes the unsigned expression
`ProblemP.muApproxPaper`; both satisfy `|muApproxPaper| = |muApprox|` for `1 < ν`.
-/

@[expose] public section

open Filter Set
open scoped Topology BigOperators Gradient InnerProductSpace

noncomputable section

namespace Papers.arxiv_2407_21634

/-! ### 1. Approximate Lagrange Multiplier Functions -/

namespace ProblemP

section ApproxMultipliers

variable {n m p q : ℕ}

/-- Approximate Lagrange multiplier for the `l`-th nonlinear inequality constraint at `(x, ρ)`. -/
def lambdaApprox (P : ProblemP n m p q) (x₀ : EuclideanSpace ℝ (Fin n)) (ρ ν : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (l : Fin m) : ℝ :=
  if l ∈ P.Gint x₀ then ρ / (-P.ineq l x) else ν * ((max (P.ineq l x) 0) / ρ) ^ (ν - 1)

/-- Definitional unfolding of `ProblemP.lambdaApprox`. -/
theorem lambdaApprox_def (P : ProblemP n m p q) (x₀ : EuclideanSpace ℝ (Fin n)) (ρ ν : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (l : Fin m) :
    P.lambdaApprox x₀ ρ ν x l =
      if l ∈ P.Gint x₀ then ρ / (-P.ineq l x) else ν * ((max (P.ineq l x) 0) / ρ) ^ (ν - 1) :=
  rfl

/-- Evaluation of `ProblemP.lambdaApprox` on an interior barrier constraint `l ∈ P.Gint x₀`. -/
theorem lambdaApprox_of_mem_Gint (P : ProblemP n m p q) {x₀ : EuclideanSpace ℝ (Fin n)}
    (ρ ν : ℝ) (x : EuclideanSpace ℝ (Fin n)) {l : Fin m} (hl : l ∈ P.Gint x₀) :
    P.lambdaApprox x₀ ρ ν x l = ρ / (-P.ineq l x) :=
  ite_eq_left hl

/-- Evaluation of `ProblemP.lambdaApprox` on an exterior penalty constraint `l ∈ P.Gext x₀`. -/
theorem lambdaApprox_of_mem_Gext (P : ProblemP n m p q) {x₀ : EuclideanSpace ℝ (Fin n)}
    (ρ ν : ℝ) (x : EuclideanSpace ℝ (Fin n)) {l : Fin m} (hl : l ∈ P.Gext x₀) :
    P.lambdaApprox x₀ ρ ν x l = ν * ((max (P.ineq l x) 0) / ρ) ^ (ν - 1) :=
  ite_eq_right ((P.not_mem_Gint_iff_mem_Gext x₀).2 hl)

/-- Nonnegativity of `ProblemP.lambdaApprox` on `P.strictOmegaInt x₀` when `0 < ρ` and `1 < ν`. -/
theorem lambdaApprox_nonneg (P : ProblemP n m p q) {x₀ : EuclideanSpace ℝ (Fin n)}
    {ρ ν : ℝ} (hρ : 0 < ρ) (hν : 1 < ν) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ P.strictOmegaInt x₀) (l : Fin m) :
    0 ≤ P.lambdaApprox x₀ ρ ν x l := by
  unfold lambdaApprox
  split_ifs with hl
  · exact div_nonneg hρ.le (neg_pos.2 (hx l hl)).le
  · exact mul_nonneg (zero_le_one.trans hν.le)
      (Real.rpow_nonneg (div_nonneg (le_max_right _ _) hρ.le) _)

/-- Exact signed approximate Lagrange multiplier for the `j`-th equality constraint. -/
def muApprox (P : ProblemP n m p q) (ρ ν : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (j : Fin p) : ℝ :=
  ν * Real.sign (P.eqCon j x) * (|P.eqCon j x| / ρ) ^ (ν - 1)

/-- Definitional unfolding of `ProblemP.muApprox`. -/
theorem muApprox_def (P : ProblemP n m p q) (ρ ν : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (j : Fin p) :
    P.muApprox ρ ν x j = ν * Real.sign (P.eqCon j x) * (|P.eqCon j x| / ρ) ^ (ν - 1) :=
  rfl

/-- Unsigned approximate Lagrange multiplier expression for the `j`-th equality constraint. -/
def muApproxPaper (P : ProblemP n m p q) (ρ ν : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (j : Fin p) : ℝ :=
  ν * (|P.eqCon j x| / ρ) ^ (ν - 1)

/-- Definitional unfolding of `ProblemP.muApproxPaper`. -/
theorem muApproxPaper_def (P : ProblemP n m p q) (ρ ν : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (j : Fin p) :
    P.muApproxPaper ρ ν x j = ν * (|P.eqCon j x| / ρ) ^ (ν - 1) :=
  rfl

/-- When `1 < ν`, `muApproxPaper` and `muApprox` have the same absolute value. -/
theorem abs_muApproxPaper_eq_abs_muApprox (P : ProblemP n m p q) (ρ : ℝ) {ν : ℝ}
    (hν : 1 < ν) (x : EuclideanSpace ℝ (Fin n)) (j : Fin p) :
    |P.muApproxPaper ρ ν x j| = |P.muApprox ρ ν x j| := by
  unfold muApproxPaper muApprox
  rcases lt_trichotomy (P.eqCon j x) 0 with h | h | h
  · rw [Real.sign_of_neg h, mul_neg_one, neg_mul, abs_neg]
  · simp [h, Real.zero_rpow (sub_pos.2 hν).ne']
  · rw [Real.sign_of_pos h, mul_one]

/-- Gradient of `P.meritReal x₀ ρ ν` expressed cleanly in terms of `lambdaApprox` and
`muApprox`. -/
theorem gradient_meritReal_eq_lambdaApprox_muApprox (P : ProblemP n m p q)
    (x₀ : EuclideanSpace ℝ (Fin n)) (hReg : P.IsRegularProblem) {ρ ν : ℝ} (hρ : 0 < ρ)
    (hν : 1 < ν) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ P.strictOmegaInt x₀) :
    gradient (P.meritReal x₀ ρ ν) x =
      gradient P.obj x +
        ∑ l : Fin m, P.lambdaApprox x₀ ρ ν x l • gradient (P.ineq l) x +
        ∑ j : Fin p, P.muApprox ρ ν x j • gradient (P.eqCon j) x := by
  rw [P.gradient_meritReal x₀ hReg hρ hν hx]
  have hsum_ineq :
      ∑ l : Fin m, P.lambdaApprox x₀ ρ ν x l • gradient (P.ineq l) x =
        ∑ l ∈ P.Gint x₀, (ρ / (-P.ineq l x)) • gradient (P.ineq l) x +
          ∑ l ∈ P.Gext x₀,
            (ν * ((max (P.ineq l x) 0) / ρ) ^ (ν - 1)) • gradient (P.ineq l) x := by
    rw [← P.Gint_union_Gext x₀, Finset.sum_union (P.Gint_disjoint_Gext x₀)]
    congr 1
    · refine Finset.sum_congr rfl fun l hl ↦ ?_
      rw [P.lambdaApprox_of_mem_Gint ρ ν x hl]
    · refine Finset.sum_congr rfl fun l hl ↦ ?_
      rw [P.lambdaApprox_of_mem_Gext ρ ν x hl]
  rw [hsum_ineq, ← add_assoc]
  rfl

private theorem gradient_meritReal_split (P : ProblemP n m p q)
    (x₀ : EuclideanSpace ℝ (Fin n)) (hReg : P.IsRegularProblem) {ρ ν : ℝ} (hρ : 0 < ρ)
    (hν : 1 < ν) {x y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ P.strictOmegaInt x₀) :
    gradient (P.meritReal x₀ ρ ν) y =
      gradient P.obj y +
        ∑ l : Fin m, P.lambdaApprox x₀ ρ ν x l • gradient (P.ineq l) y +
        ∑ l : Fin m, (P.lambdaApprox x₀ ρ ν y l - P.lambdaApprox x₀ ρ ν x l) •
          gradient (P.ineq l) y +
        ∑ j : Fin p, P.muApprox ρ ν x j • gradient (P.eqCon j) y +
        ∑ j : Fin p, (P.muApprox ρ ν y j - P.muApprox ρ ν x j) • gradient (P.eqCon j) y := by
  rw [P.gradient_meritReal_eq_lambdaApprox_muApprox x₀ hReg hρ hν hy]
  have hlam :
      ∑ l : Fin m, P.lambdaApprox x₀ ρ ν y l • gradient (P.ineq l) y =
        ∑ l : Fin m, P.lambdaApprox x₀ ρ ν x l • gradient (P.ineq l) y +
        ∑ l : Fin m, (P.lambdaApprox x₀ ρ ν y l - P.lambdaApprox x₀ ρ ν x l) •
          gradient (P.ineq l) y := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← add_smul, add_sub_cancel]
  have hmu :
      ∑ j : Fin p, P.muApprox ρ ν y j • gradient (P.eqCon j) y =
        ∑ j : Fin p, P.muApprox ρ ν x j • gradient (P.eqCon j) y +
        ∑ j : Fin p, (P.muApprox ρ ν y j - P.muApprox ρ ν x j) • gradient (P.eqCon j) y := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← add_smul, add_sub_cancel]
  rw [hlam, hmu]
  abel

end ApproxMultipliers

end ProblemP

/-! ### 2. Subsequence Geometry, Intermediate Points, and Multiplier Differences -/

section SubseqGeometry

variable {n m p q : ℕ} {P : ProblemP n m p q} {cfg : LOGDSConfig P}
variable {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} {αSeq ρSeq : ℕ → ℝ}

/-- Any limit point of a subsequence of LOG-DS iterates lies in
`P.polyhedron ∩ P.omegaInt cfg.x₀`. -/
theorem limit_mem_polyhedron_inter_omegaInt (hSeq : IsLOGDSSeq P cfg xSeq αSeq ρSeq)
    (hReg : P.IsRegularProblem) {σ : ℕ → ℕ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hxStar_tend : Filter.Tendsto (xSeq ∘ σ) Filter.atTop (nhds xStar)) :
    xStar ∈ P.polyhedron ∧ xStar ∈ P.omegaInt cfg.x₀ := by
  refine ⟨?_, ?_⟩
  · exact P.isClosed_polyhedron.mem_of_tendsto hxStar_tend
      (Eventually.of_forall fun k ↦ hSeq.xSeq_mem_polyhedron (σ k))
  · exact (P.isClosed_omegaInt cfg.x₀ hReg.continuous_ineq).mem_of_tendsto hxStar_tend
      (Eventually.of_forall fun k ↦ hSeq.xSeq_mem_omegaInt (σ k))

/-- Under `IsGeometryAssumption`, any sequence of iteration indices admits a strictly increasing
subsequence on which the poll-direction set `cfg.D` is constant, with all vectors unit norm. -/
theorem exists_const_D_subseq (hGeom : P.IsGeometryAssumption xSeq cfg.D) (σ : ℕ → ℕ) :
    ∃ (η : ℕ → ℕ) (DStar : Finset (EuclideanSpace ℝ (Fin n))),
      StrictMono η ∧ (∀ k, cfg.D (σ (η k)) = DStar) ∧ (∀ d ∈ DStar, ‖d‖ = 1) := by
  obtain ⟨DUnion, hD_sub⟩ := hGeom.exists_finset_subset
  let S : ℕ → {s : Finset (EuclideanSpace ℝ (Fin n)) // s ∈ DUnion.powerset} := fun k ↦
    ⟨cfg.D (σ k), Finset.mem_powerset.2 (hD_sub (σ k))⟩
  obtain ⟨D0, hD0_inf⟩ := Finite.exists_infinite_fiber S
  have hfreq : ∃ᶠ k in Filter.atTop, S k = D0 :=
    Filter.frequently_atTop.2 fun N ↦
      let ⟨k, hk, hNk⟩ := (Set.infinite_coe_iff.1 hD0_inf).exists_gt N
      ⟨k, hNk.le, hk⟩
  obtain ⟨η, hη_mono, hη⟩ := Filter.extraction_of_frequently_atTop hfreq
  refine ⟨η, D0.1, hη_mono, fun k ↦ congr_arg Subtype.val (hη k), fun d hd ↦ ?_⟩
  rw [← congr_arg Subtype.val (hη 0)] at hd
  exact hGeom.norm_eq_one hd

/-- Along a subsequence with constant poll-direction set `DStar` converging to `xStar`, there is
`ε > 0` such that the `ε`-active set and `ε`-tangent cone eventually equal those at `xStar`,
and the active subset `DStarAct` positively spans `P.tangentCone xStar`. -/
theorem exists_eps_cone_stabilize (hGeom : P.IsGeometryAssumption xSeq cfg.D) {τ : ℕ → ℕ}
    {DStar : Finset (EuclideanSpace ℝ (Fin n))} (hD_const : ∀ k, cfg.D (τ k) = DStar)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar_poly : xStar ∈ P.polyhedron)
    (hxStar_tend : Filter.Tendsto (xSeq ∘ τ) Filter.atTop (nhds xStar)) :
    ∃ (ε : ℝ) (kEps : ℕ) (DStarAct : Finset (EuclideanSpace ℝ (Fin n))),
      0 < ε ∧
      (∀ d, d ∈ DStarAct ↔ d ∈ DStar ∧ d ∈ P.tangentCone xStar) ∧
      (∀ k ≥ kEps, P.activeSet xStar = P.epsActiveSet (xSeq (τ k)) ε ∧
        P.tangentCone xStar = P.epsTangentCone (xSeq (τ k)) ε) ∧
      (∀ d ∈ P.tangentCone xStar, ∃ c : EuclideanSpace ℝ (Fin n) → ℝ,
        (∀ v, 0 ≤ c v) ∧ d = ∑ v ∈ DStarAct, c v • v) := by
  classical
  obtain ⟨epsBar, hepsBar_pos, hcone⟩ := hGeom.exists_epsBar_cone_eq
  obtain ⟨εStar, hεStar_pos, hprop⟩ := P.prop_epsaccurate_estimate hxStar_poly hxStar_tend
  let ε : ℝ := min epsBar εStar
  have hε_pos : 0 < ε := lt_min hepsBar_pos hεStar_pos
  obtain ⟨kEps, hkEps⟩ := hprop ε ⟨hε_pos, min_le_right _ _⟩
  let DStarAct : Finset (EuclideanSpace ℝ (Fin n)) := DStar.filter (· ∈ P.tangentCone xStar)
  refine ⟨ε, kEps, DStarAct, hε_pos, fun d ↦ Finset.mem_filter, hkEps, fun d hd ↦ ?_⟩
  have hcone_k : (PointedCone.hull ℝ ((DStar : Set (EuclideanSpace ℝ (Fin n))) ∩
      P.tangentCone xStar) : Set (EuclideanSpace ℝ (Fin n))) = P.tangentCone xStar := by
    have hD_k : cfg.D (τ kEps) = DStar := hD_const kEps
    have hT_k : P.tangentCone xStar = P.epsTangentCone (xSeq (τ kEps)) ε := (hkEps kEps le_rfl).2
    rw [← hD_k, hT_k]
    exact hcone ε ⟨hε_pos, min_le_left _ _⟩ (τ kEps)
  have hd_hull : d ∈ PointedCone.hull ℝ
      ((DStar : Set (EuclideanSpace ℝ (Fin n))) ∩ P.tangentCone xStar) := by
    change d ∈ (PointedCone.hull ℝ ((DStar : Set (EuclideanSpace ℝ (Fin n))) ∩
      P.tangentCone xStar) : Set (EuclideanSpace ℝ (Fin n)))
    rw [hcone_k]
    exact hd
  obtain ⟨c, hc0, hcT, hsum⟩ :=
    (ProblemP.mem_pointedCone_hull_finset_inter_iff DStar (P.tangentCone xStar)).1 hd_hull
  refine ⟨c, hc0, ?_⟩
  rw [hsum]
  refine (Finset.sum_subset (Finset.filter_subset _ DStar) fun v hv hvNot ↦ ?_).symm
  have hnotT : v ∉ P.tangentCone xStar := fun hvT ↦ hvNot (Finset.mem_filter.2 ⟨hv, hvT⟩)
  have hc_zero : c v = 0 := by
    by_contra hne
    exact hnotT (hcT v hne)
  simp [hc_zero]

/-- On a `Krho` subsequence with constant poll-direction set `DStar`, for every tangent poll
direction `d ∈ DStar` with `d ∈ P.tangentCone xStar` and all sufficiently large `k`, the poll
step is polyhedrally feasible and admits a feasible intermediate point `y k d` and step `αHat k d`
satisfying the directional merit gradient lower bound. -/
theorem exists_intermediate_points (hSeq : IsLOGDSSeq P cfg xSeq αSeq ρSeq)
    (hComp : P.IsCompactAssumption cfg.x₀) (hGeom : P.IsGeometryAssumption xSeq cfg.D)
    (hReg : P.IsRegularProblem) {τ : ℕ → ℕ} (hτ_mono : StrictMono τ)
    (hτ_Krho : ∀ k, τ k ∈ Krho ρSeq) {DStar : Finset (EuclideanSpace ℝ (Fin n))}
    (hD_const : ∀ k, cfg.D (τ k) = DStar) (hD_norm : ∀ d ∈ DStar, ‖d‖ = 1)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar_poly : xStar ∈ P.polyhedron)
    (hxStar_tend : Filter.Tendsto (xSeq ∘ τ) Filter.atTop (nhds xStar)) :
    ∃ (k₀ : ℕ) (αHat : ℕ → EuclideanSpace ℝ (Fin n) → ℝ)
      (y : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
      ∀ d ∈ DStar, d ∈ P.tangentCone xStar →
        (∀ k ≥ k₀, xSeq (τ k) + αSeq (τ k) • d ∈ P.polyhedron) ∧
        (∀ k ≥ k₀, 0 < αHat k d ∧ αHat k d ≤ αSeq (τ k)) ∧
        (∀ k ≥ k₀, y k d ∈ P.strictOmegaInt cfg.x₀) ∧
        (∀ k ≥ k₀, ‖y k d - xSeq (τ k)‖ ≤ αSeq (τ k)) ∧
        (∀ k ≥ k₀, -(cfg.ξ (αHat k d) / αHat k d) ≤
          ⟪gradient (P.meritReal cfg.x₀ (ρSeq (τ k)) cfg.ν) (y k d), d⟫_ℝ) ∧
        Filter.Tendsto (fun k ↦ cfg.ξ (αHat k d) / αHat k d) Filter.atTop (nhds 0) ∧
        Filter.Tendsto (fun k ↦ y k d) Filter.atTop (nhds xStar) := by
  classical
  obtain ⟨ε, kEps, _, hε_pos, _, hkEps, -⟩ :=
    exists_eps_cone_stabilize hGeom hD_const hxStar_poly hxStar_tend
  obtain ⟨-, hα_tend⟩ := tendsto_subseq_of_subset_Krho hSeq hComp hReg hτ_mono hτ_Krho
  have hev_lin : ∀ᶠ k in Filter.atTop, ∀ i : Fin q, αSeq (τ k) * ‖P.linA i‖ ≤ ε := by
    refine Filter.eventually_all.2 fun i ↦ ?_
    have hlim : Filter.Tendsto (fun k ↦ αSeq (τ k) * ‖P.linA i‖) Filter.atTop (nhds 0) := by
      simpa using hα_tend.mul_const ‖P.linA i‖
    exact (hlim.eventually (Iio_mem_nhds hε_pos)).mono fun _ h ↦ h.le
  obtain ⟨kLin, hkLin⟩ := Filter.eventually_atTop.1 hev_lin
  let k₀ : ℕ := max kEps kLin
  have hpoly_all : ∀ k ≥ k₀, ∀ d ∈ DStar, d ∈ P.tangentCone xStar →
      xSeq (τ k) + αSeq (τ k) • d ∈ P.polyhedron := by
    intro k hk d hd hdT
    have hk_eps : kEps ≤ k := (le_max_left kEps kLin).trans hk
    have hk_lin : kLin ≤ k := (le_max_right kEps kLin).trans hk
    have hd_epsT : d ∈ P.epsTangentCone (xSeq (τ k)) ε := by
      rw [← (hkEps k hk_eps).2]
      exact hdT
    refine P.mem_polyhedron_add_smul_of_mem_epsTangentCone (hSeq.xSeq_mem_polyhedron (τ k))
      hd_epsT (hSeq.αSeq_pos (τ k)).le fun i ↦ ?_
    rw [hD_norm d hd, mul_one]
    exact hkLin k hk_lin i
  have hex : ∀ (k : ℕ) (d : EuclideanSpace ℝ (Fin n)),
      ∃ (a : ℝ) (ypt : EuclideanSpace ℝ (Fin n)),
        (k₀ ≤ k ∧ d ∈ DStar ∧ d ∈ P.tangentCone xStar) →
          0 < a ∧ a ≤ αSeq (τ k) ∧ ypt ∈ P.strictOmegaInt cfg.x₀ ∧
          ‖ypt - xSeq (τ k)‖ ≤ αSeq (τ k) ∧
          -(cfg.ξ a / a) ≤
            ⟪gradient (P.meritReal cfg.x₀ (ρSeq (τ k)) cfg.ν) ypt, d⟫_ℝ := by
    intro k d
    by_cases hkd : k₀ ≤ k ∧ d ∈ DStar ∧ d ∈ P.tangentCone xStar
    · obtain ⟨hk, hd, hdT⟩ := hkd
      have hd_D : d ∈ cfg.D (τ k) := by
        rw [hD_const k]
        exact hd
      have hd_norm : ‖d‖ = 1 := hD_norm d hd
      have hpoly : xSeq (τ k) + αSeq (τ k) • d ∈ P.polyhedron := hpoly_all k hk d hd hdT
      have hku : τ k ∈ Ku xSeq := hSeq.Krho_subset_Ku (hτ_Krho k)
      have hfail := hSeq.poll_reject_of_mem_Ku hku hd_D hpoly
      obtain ⟨a, ha_pos, ha_le, ha_poly, ha_strict, ha_fail⟩ := P.prop_feasibility
        hReg.continuous_obj hReg.continuous_ineq (hSeq.ρSeq_pos (τ k))
        cfg.hξ (hSeq.xSeq_mem_polyhedron (τ k)) (hSeq.xSeq_mem_strictOmegaInt (τ k))
        (hSeq.αSeq_pos (τ k)).le hpoly hfail
      have ha_mem : a ∈ Set.Ioc 0 a := ⟨ha_pos, le_rfl⟩
      have hfail_real :
          P.meritReal cfg.x₀ (ρSeq (τ k)) cfg.ν (xSeq (τ k)) - cfg.ξ a <
            P.meritReal cfg.x₀ (ρSeq (τ k)) cfg.ν (xSeq (τ k) + a • d) := by
        rw [P.meritFunction_of_mem cfg.x₀ (ρSeq (τ k)) cfg.ν (hSeq.xSeq_mem_polyhedron (τ k))
          (hSeq.xSeq_mem_strictOmegaInt (τ k)), P.meritFunction_of_mem cfg.x₀ (ρSeq (τ k)) cfg.ν
          (ha_poly a ha_mem) (ha_strict a ha_mem), ← EReal.coe_sub, EReal.coe_lt_coe_iff]
          at ha_fail
        exact ha_fail
      obtain ⟨t, ht, hmvt⟩ := P.exists_Ioo_meritReal_sub_eq cfg.x₀ hReg (hSeq.ρSeq_pos (τ k))
        cfg.hν_gt_one ha_pos (hSeq.xSeq_mem_strictOmegaInt (τ k)) ha_strict
      let ypt := xSeq (τ k) + (t * a) • d
      have hy_mem : t * a ∈ Set.Ioc 0 a :=
        ⟨mul_pos ht.1 ha_pos, mul_le_of_le_one_left ha_pos.le ht.2.le⟩
      have hy_strict : ypt ∈ P.strictOmegaInt cfg.x₀ := ha_strict (t * a) hy_mem
      have hy_norm : ‖ypt - xSeq (τ k)‖ ≤ αSeq (τ k) := by
        have hsub : ypt - xSeq (τ k) = (t * a) • d := add_sub_cancel_left _ _
        rw [hsub, norm_smul, Real.norm_of_nonneg (mul_pos ht.1 ha_pos).le, hd_norm, mul_one]
        exact hy_mem.2.trans ha_le
      have hgrad_le : -(cfg.ξ a / a) ≤
          ⟪gradient (P.meritReal cfg.x₀ (ρSeq (τ k)) cfg.ν) ypt, d⟫_ℝ := by
        have hlt : -cfg.ξ a <
            a * ⟪gradient (P.meritReal cfg.x₀ (ρSeq (τ k)) cfg.ν) ypt, d⟫_ℝ := by
          linarith
        have hdiv : -cfg.ξ a / a <
            ⟪gradient (P.meritReal cfg.x₀ (ρSeq (τ k)) cfg.ν) ypt, d⟫_ℝ :=
          (div_lt_iff₀' ha_pos).2 hlt
        simpa [neg_div] using hdiv.le
      exact ⟨a, ypt, fun _ ↦ ⟨ha_pos, ha_le, hy_strict, hy_norm, hgrad_le⟩⟩
    · exact ⟨1, 0, fun h ↦ absurd h hkd⟩
  choose αHat y hy using hex
  refine ⟨k₀, αHat, y, fun d hd hdT ↦ ⟨fun k hk ↦ hpoly_all k hk d hd hdT,
    fun k hk ↦ ⟨(hy k d ⟨hk, hd, hdT⟩).1, (hy k d ⟨hk, hd, hdT⟩).2.1⟩,
    fun k hk ↦ (hy k d ⟨hk, hd, hdT⟩).2.2.1,
    fun k hk ↦ (hy k d ⟨hk, hd, hdT⟩).2.2.2.1,
    fun k hk ↦ (hy k d ⟨hk, hd, hdT⟩).2.2.2.2, ?_, ?_⟩⟩
  · have ha_tend :
        Filter.Tendsto (fun k ↦ αHat k d) Filter.atTop (nhdsWithin 0 (Set.Ioi 0)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Filter.eventually_atTop.2 ⟨k₀, fun k hk ↦ (hy k d ⟨hk, hd, hdT⟩).1⟩⟩
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hα_tend
        (Filter.eventually_atTop.2 ⟨k₀, fun k hk ↦ (hy k d ⟨hk, hd, hdT⟩).1.le⟩)
        (Filter.eventually_atTop.2 ⟨k₀, fun k hk ↦ (hy k d ⟨hk, hd, hdT⟩).2.1⟩)
    exact cfg.hξ.tendsto_div_self.comp ha_tend
  · have hdiff : Filter.Tendsto (fun k ↦ y k d - xSeq (τ k)) Filter.atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hα_tend
        (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (Filter.eventually_atTop.2 ⟨k₀, fun k hk ↦ (hy k d ⟨hk, hd, hdT⟩).2.2.2.1⟩)
    simpa using hdiff.add hxStar_tend

private theorem exists_lip_on_closedBall (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hf : ContDiff ℝ 1 f) (xStar : EuclideanSpace ℝ (Fin n)) :
    ∃ L ≥ 0, ∀ u ∈ Metric.closedBall xStar 1, ∀ v ∈ Metric.closedBall xStar 1,
      |f u - f v| ≤ L * ‖u - v‖ := by
  let s : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall xStar 1
  have hs_cpt : IsCompact s := isCompact_closedBall xStar 1
  have hs_conv : Convex ℝ s := convex_closedBall xStar 1
  have hf_diff : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hf_cont : Continuous (fun x ↦ ‖fderiv ℝ f x‖) :=
    continuous_norm.comp (hf.continuous_fderiv one_ne_zero)
  obtain ⟨L, hL⟩ := (hs_cpt.image hf_cont).bddAbove
  have hxStar_mem : xStar ∈ s := Metric.mem_closedBall_self zero_le_one
  have hL_nonneg : 0 ≤ L := (norm_nonneg _).trans (hL (Set.mem_image_of_mem _ hxStar_mem))
  refine ⟨L, hL_nonneg, fun u hu v hv ↦ ?_⟩
  have hbound := hs_conv.norm_image_sub_le_of_norm_fderiv_le (fun x _ ↦ hf_diff x)
    (fun x hx ↦ hL (Set.mem_image_of_mem _ hx)) hv hu
  simpa [Real.norm_eq_abs] using hbound

private theorem tendsto_y_of_dist {τ : ℕ → ℕ} {xStar : EuclideanSpace ℝ (Fin n)}
    {y : ℕ → EuclideanSpace ℝ (Fin n)}
    (hxStar_tend : Filter.Tendsto (xSeq ∘ τ) Filter.atTop (nhds xStar))
    (hα_tend : Filter.Tendsto (fun k ↦ αSeq (τ k)) Filter.atTop (nhds 0))
    (hy_dist : ∀ᶠ k in Filter.atTop, ‖y k - xSeq (τ k)‖ ≤ αSeq (τ k)) :
    Filter.Tendsto y Filter.atTop (nhds xStar) := by
  have hdiff : Filter.Tendsto (fun k ↦ y k - xSeq (τ k)) Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hα_tend
      (Eventually.of_forall fun _ ↦ norm_nonneg _) hy_dist
  simpa using hdiff.add hxStar_tend

private theorem tendsto_rpow_beta_sub_one_div_rpow (hSeq : IsLOGDSSeq P cfg xSeq αSeq ρSeq)
    (hComp : P.IsCompactAssumption cfg.x₀) (hReg : P.IsRegularProblem)
    {τ : ℕ → ℕ} (hτ_mono : StrictMono τ) (hτ_Krho : ∀ k, τ k ∈ Krho ρSeq) :
    Filter.Tendsto
      (fun k ↦ ((ρSeq (τ k)) ^ (cfg.β - 1) / cfg.θα) ^ (cfg.ν - 1)) Filter.atTop (nhds 0) := by
  obtain ⟨hρ_tend, -⟩ := tendsto_subseq_of_subset_Krho hSeq hComp hReg hτ_mono hτ_Krho
  have hβ1 : 0 < cfg.β - 1 := sub_pos.2 cfg.hβ
  have hν1 : 0 < cfg.ν - 1 := sub_pos.2 cfg.hν_gt_one
  have h1 : Filter.Tendsto (fun k ↦ (ρSeq (τ k)) ^ (cfg.β - 1)) Filter.atTop (nhds 0) := by
    have hc : Continuous (fun r : ℝ ↦ r ^ (cfg.β - 1)) :=
      continuous_id.rpow_const fun _ ↦ Or.inr hβ1.le
    simpa [Function.comp_def, Real.zero_rpow hβ1.ne'] using (hc.tendsto 0).comp hρ_tend
  have h2 : Filter.Tendsto (fun k ↦ (ρSeq (τ k)) ^ (cfg.β - 1) / cfg.θα)
      Filter.atTop (nhds 0) := by
    simpa using h1.div_const cfg.θα
  have hc2 : Continuous (fun r : ℝ ↦ r ^ (cfg.ν - 1)) :=
    continuous_id.rpow_const fun _ ↦ Or.inr hν1.le
  simpa [Function.comp_def, Real.zero_rpow hν1.ne'] using (hc2.tendsto 0).comp h2

private theorem mul_div_rpow_mul_rpow_eq {ν ρ β θ L : ℝ}
    (hρ : 0 < ρ) (hL : 0 ≤ L) (hθ : 0 < θ) :
    (ν / ρ ^ (ν - 1)) * (L * (ρ ^ β / θ)) ^ (ν - 1) =
      ν * L ^ (ν - 1) * (ρ ^ (β - 1) / θ) ^ (ν - 1) := by
  have hpow_div : ρ ^ β / θ / ρ = ρ ^ (β - 1) / θ := by
    calc
      ρ ^ β / θ / ρ = (ρ ^ β / ρ ^ (1 : ℝ)) / θ := by rw [div_right_comm, Real.rpow_one]
      _ = ρ ^ (β - 1) / θ := by rw [← Real.rpow_sub hρ]
  rw [Real.mul_rpow hL (div_nonneg (Real.rpow_nonneg hρ.le _) hθ.le),
    ← hpow_div, Real.div_rpow (div_nonneg (Real.rpow_nonneg hρ.le _) hθ.le) hρ.le]
  ring

/-- Convergence to zero of the interior barrier multiplier difference
`|λ_l(x_k; ρ_k) - λ_l(y_k; ρ_k)|` for `l ∈ P.Gint cfg.x₀`. -/
theorem tendsto_abs_sub_lambdaApprox_Gint (hSeq : IsLOGDSSeq P cfg xSeq αSeq ρSeq)
    (hComp : P.IsCompactAssumption cfg.x₀) (hReg : P.IsRegularProblem)
    {τ : ℕ → ℕ} (hτ_mono : StrictMono τ) (hτ_Krho : ∀ k, τ k ∈ Krho ρSeq)
    {xStar : EuclideanSpace ℝ (Fin n)}
    (hxStar_tend : Filter.Tendsto (xSeq ∘ τ) Filter.atTop (nhds xStar))
    {y : ℕ → EuclideanSpace ℝ (Fin n)}
    (hy_strict : ∀ᶠ k in Filter.atTop, y k ∈ P.strictOmegaInt cfg.x₀)
    (hy_dist : ∀ᶠ k in Filter.atTop, ‖y k - xSeq (τ k)‖ ≤ αSeq (τ k))
    {l : Fin m} (hl : l ∈ P.Gint cfg.x₀) :
    Filter.Tendsto (fun k ↦ |P.lambdaApprox cfg.x₀ (ρSeq (τ k)) cfg.ν (xSeq (τ k)) l -
      P.lambdaApprox cfg.x₀ (ρSeq (τ k)) cfg.ν (y k) l|) Filter.atTop (nhds 0) := by
  obtain ⟨hρ_tend, hα_tend⟩ := tendsto_subseq_of_subset_Krho hSeq hComp hReg hτ_mono hτ_Krho
  have hy_tend : Filter.Tendsto y Filter.atTop (nhds xStar) :=
    tendsto_y_of_dist hxStar_tend hα_tend hy_dist
  obtain ⟨L, hL_nonneg, hLip⟩ := exists_lip_on_closedBall (P.ineq l) (hReg.2.1 l) xStar
  have hx_ball : ∀ᶠ k in Filter.atTop, xSeq (τ k) ∈ Metric.closedBall xStar 1 :=
    hxStar_tend.eventually (Metric.closedBall_mem_nhds xStar zero_lt_one)
  have hy_ball : ∀ᶠ k in Filter.atTop, y k ∈ Metric.closedBall xStar 1 :=
    hy_tend.eventually (Metric.closedBall_mem_nhds xStar zero_lt_one)
  have hdiff_g : ∀ᶠ k in Filter.atTop,
      |P.ineq l (xSeq (τ k)) - P.ineq l (y k)| ≤ L * αSeq (τ k) := by
    filter_upwards [hx_ball, hy_ball, hy_dist] with k hxb hyb hyd
    calc
      |P.ineq l (xSeq (τ k)) - P.ineq l (y k)| ≤ L * ‖xSeq (τ k) - y k‖ :=
        hLip (xSeq (τ k)) hxb (y k) hyb
      _ = L * ‖y k - xSeq (τ k)‖ := by rw [norm_sub_rev]
      _ ≤ L * αSeq (τ k) := mul_le_mul_of_nonneg_left hyd hL_nonneg
  have hg_x_neg : ∀ k, P.ineq l (xSeq (τ k)) < 0 := fun k ↦ hSeq.xSeq_mem_strictOmegaInt (τ k) l hl
  have hg_x_tend : Filter.Tendsto (fun k ↦ P.ineq l (xSeq (τ k)))
      Filter.atTop (nhds (P.ineq l xStar)) :=
    ((hReg.continuous_ineq l).tendsto xStar).comp hxStar_tend
  have hg_y_tend : Filter.Tendsto (fun k ↦ P.ineq l (y k))
      Filter.atTop (nhds (P.ineq l xStar)) :=
    ((hReg.continuous_ineq l).tendsto xStar).comp hy_tend
  have hg_xStar_le : P.ineq l xStar ≤ 0 :=
    le_of_tendsto hg_x_tend (Eventually.of_forall fun k ↦ (hg_x_neg k).le)
  have hg_ratio : ∀ᶠ k in Filter.atTop, |P.ineq l (xSeq (τ k))| ≤ 2 * |P.ineq l (y k)| := by
    rcases eq_or_lt_of_le hg_xStar_le with hzero | hneg
    · have habs_tend : Filter.Tendsto (fun k ↦ |P.ineq l (xSeq (τ k))|) Filter.atTop (nhds 0) := by
        simpa [hzero] using hg_x_tend.abs
      have hhalf : ∀ᶠ k in Filter.atTop, (L / cfg.θα) * |P.ineq l (xSeq (τ k))| ≤ 1 / 2 := by
        have hmul : Filter.Tendsto (fun k ↦ (L / cfg.θα) * |P.ineq l (xSeq (τ k))|)
            Filter.atTop (nhds 0) := by
          simpa using habs_tend.const_mul (L / cfg.θα)
        exact (hmul.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun _ h ↦ h.le
      filter_upwards [hdiff_g, hhalf] with k hdg hhf
      have hα_sq : αSeq (τ k) ≤ |P.ineq l (xSeq (τ k))| ^ 2 / cfg.θα := by
        refine (hSeq.αSeq_le_of_mem_Krho (hτ_Krho k)).trans ?_
        refine div_le_div_of_nonneg_right ?_ cfg.hθα_pos.le
        exact (min_le_right _ _).trans (sq_le_sq.2 (by
          rw [abs_of_nonneg (P.gMin_nonneg cfg.x₀ (xSeq (τ k))), abs_abs]
          exact P.gMin_le_abs (xSeq (τ k)) hl))
      have hgap : |P.ineq l (xSeq (τ k))| - |P.ineq l (y k)| ≤
          (1 / 2) * |P.ineq l (xSeq (τ k))| := by
        calc
          |P.ineq l (xSeq (τ k))| - |P.ineq l (y k)|
            ≤ |P.ineq l (xSeq (τ k)) - P.ineq l (y k)| := abs_sub_abs_le_abs_sub _ _
          _ ≤ L * αSeq (τ k) := hdg
          _ ≤ L * (|P.ineq l (xSeq (τ k))| ^ 2 / cfg.θα) :=
              mul_le_mul_of_nonneg_left hα_sq hL_nonneg
          _ = ((L / cfg.θα) * |P.ineq l (xSeq (τ k))|) * |P.ineq l (xSeq (τ k))| := by ring
          _ ≤ (1 / 2) * |P.ineq l (xSeq (τ k))| :=
              mul_le_mul_of_nonneg_right hhf (abs_nonneg _)
      linarith
    · have hlim : Filter.Tendsto
          (fun k ↦ |P.ineq l (xSeq (τ k))| - 2 * |P.ineq l (y k)|)
          Filter.atTop (nhds (-|P.ineq l xStar|)) := by
        have := hg_x_tend.abs.sub (hg_y_tend.abs.const_mul 2)
        simpa [two_mul] using this
      have hneg_lim : -|P.ineq l xStar| < 0 := neg_lt_zero.2 (abs_pos.2 hneg.ne)
      exact (hlim.eventually (Iio_mem_nhds hneg_lim)).mono fun _ h ↦ sub_nonpos.1 h.le
  have hbound : ∀ᶠ k in Filter.atTop,
      |P.lambdaApprox cfg.x₀ (ρSeq (τ k)) cfg.ν (xSeq (τ k)) l -
        P.lambdaApprox cfg.x₀ (ρSeq (τ k)) cfg.ν (y k) l| ≤
        (2 * L / cfg.θα) * ρSeq (τ k) := by
    filter_upwards [hy_strict, hdiff_g, hg_ratio] with k hys hdg hgr
    have hρ_pos : 0 < ρSeq (τ k) := hSeq.ρSeq_pos (τ k)
    have hgx_pos : 0 < -P.ineq l (xSeq (τ k)) := neg_pos.2 (hg_x_neg k)
    have hgy_pos : 0 < -P.ineq l (y k) := neg_pos.2 (hys l hl)
    have hgx_ne : P.ineq l (xSeq (τ k)) ≠ 0 := (hg_x_neg k).ne
    have hgy_ne : P.ineq l (y k) ≠ 0 := (hys l hl).ne
    have hgx_abs : |P.ineq l (xSeq (τ k))| = -P.ineq l (xSeq (τ k)) :=
      abs_of_neg (hg_x_neg k)
    have hgy_abs : |P.ineq l (y k)| = -P.ineq l (y k) := abs_of_neg (hys l hl)
    have hα_sq : αSeq (τ k) ≤ |P.ineq l (xSeq (τ k))| ^ 2 / cfg.θα := by
      refine (hSeq.αSeq_le_of_mem_Krho (hτ_Krho k)).trans ?_
      refine div_le_div_of_nonneg_right ?_ cfg.hθα_pos.le
      exact (min_le_right _ _).trans (sq_le_sq.2 (by
        rw [abs_of_nonneg (P.gMin_nonneg cfg.x₀ (xSeq (τ k))), abs_abs]
        exact P.gMin_le_abs (xSeq (τ k)) hl))
    rw [P.lambdaApprox_of_mem_Gint _ _ _ hl, P.lambdaApprox_of_mem_Gint _ _ _ hl]
    have hfrac : ρSeq (τ k) / (-P.ineq l (xSeq (τ k))) - ρSeq (τ k) / (-P.ineq l (y k)) =
        ρSeq (τ k) * (P.ineq l (xSeq (τ k)) - P.ineq l (y k)) /
          ((-P.ineq l (xSeq (τ k))) * (-P.ineq l (y k))) := by
      field_simp [hgx_ne, hgy_ne]
      ring
    rw [hfrac, abs_div, abs_mul, abs_mul, abs_of_pos hρ_pos, abs_of_pos hgx_pos,
      abs_of_pos hgy_pos, ← hgx_abs, ← hgy_abs]
    have hprod_ge : |P.ineq l (xSeq (τ k))| ^ 2 / 2 ≤
        |P.ineq l (xSeq (τ k))| * |P.ineq l (y k)| := by
      nlinarith [abs_nonneg (P.ineq l (xSeq (τ k)))]
    have hprod_pos : 0 < |P.ineq l (xSeq (τ k))| ^ 2 / 2 := by
      have hpos_a : 0 < |P.ineq l (xSeq (τ k))| := by rw [hgx_abs]; exact hgx_pos
      positivity
    calc
      ρSeq (τ k) * |P.ineq l (xSeq (τ k)) - P.ineq l (y k)| /
          (|P.ineq l (xSeq (τ k))| * |P.ineq l (y k)|)
        ≤ ρSeq (τ k) * (L * αSeq (τ k)) / (|P.ineq l (xSeq (τ k))| ^ 2 / 2) := by
            refine div_le_div₀ (mul_nonneg hρ_pos.le (mul_nonneg hL_nonneg (hSeq.αSeq_pos _).le))
              (mul_le_mul_of_nonneg_left hdg hρ_pos.le) hprod_pos hprod_ge
      _ ≤ ρSeq (τ k) * (L * (|P.ineq l (xSeq (τ k))| ^ 2 / cfg.θα)) /
            (|P.ineq l (xSeq (τ k))| ^ 2 / 2) := by
            refine div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hα_sq hL_nonneg) hρ_pos.le)
              hprod_pos.le
      _ = (2 * L / cfg.θα) * ρSeq (τ k) := by
            have hne : |P.ineq l (xSeq (τ k))| ≠ 0 := by rw [hgx_abs]; exact hgx_pos.ne'
            field_simp [hne, cfg.hθα_pos.ne']
  have hlim_rhs : Filter.Tendsto (fun k ↦ (2 * L / cfg.θα) * ρSeq (τ k)) Filter.atTop (nhds 0) := by
    simpa using hρ_tend.const_mul (2 * L / cfg.θα)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rhs
    (Eventually.of_forall fun _ ↦ abs_nonneg _) hbound

private theorem eventually_abs_sub_le_of_contDiff
    (hSeq : IsLOGDSSeq P cfg xSeq αSeq ρSeq) (hComp : P.IsCompactAssumption cfg.x₀)
    (hReg : P.IsRegularProblem) {τ : ℕ → ℕ} (hτ_mono : StrictMono τ)
    (hτ_Krho : ∀ k, τ k ∈ Krho ρSeq) {xStar : EuclideanSpace ℝ (Fin n)}
    (hxStar_tend : Filter.Tendsto (xSeq ∘ τ) Filter.atTop (nhds xStar))
    {y : ℕ → EuclideanSpace ℝ (Fin n)}
    (hy_dist : ∀ᶠ k in Filter.atTop, ‖y k - xSeq (τ k)‖ ≤ αSeq (τ k))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : ContDiff ℝ 1 f) :
    ∃ L ≥ 0, ∀ᶠ k in Filter.atTop,
      |f (xSeq (τ k)) - f (y k)| ≤ L * ((ρSeq (τ k)) ^ cfg.β / cfg.θα) := by
  obtain ⟨-, hα_tend⟩ := tendsto_subseq_of_subset_Krho hSeq hComp hReg hτ_mono hτ_Krho
  have hy_tend : Filter.Tendsto y Filter.atTop (nhds xStar) :=
    tendsto_y_of_dist hxStar_tend hα_tend hy_dist
  obtain ⟨L, hL_nonneg, hLip⟩ := exists_lip_on_closedBall f hf xStar
  have hx_ball : ∀ᶠ k in Filter.atTop, xSeq (τ k) ∈ Metric.closedBall xStar 1 :=
    hxStar_tend.eventually (Metric.closedBall_mem_nhds xStar zero_lt_one)
  have hy_ball : ∀ᶠ k in Filter.atTop, y k ∈ Metric.closedBall xStar 1 :=
    hy_tend.eventually (Metric.closedBall_mem_nhds xStar zero_lt_one)
  refine ⟨L, hL_nonneg, ?_⟩
  filter_upwards [hx_ball, hy_ball, hy_dist] with k hxb hyb hyd
  have hα_rho : αSeq (τ k) ≤ (ρSeq (τ k)) ^ cfg.β / cfg.θα :=
    (hSeq.αSeq_le_of_mem_Krho (hτ_Krho k)).trans
      (div_le_div_of_nonneg_right (min_le_left _ _) cfg.hθα_pos.le)
  calc
    |f (xSeq (τ k)) - f (y k)| ≤ L * ‖xSeq (τ k) - y k‖ := hLip (xSeq (τ k)) hxb (y k) hyb
    _ = L * ‖y k - xSeq (τ k)‖ := by rw [norm_sub_rev]
    _ ≤ L * αSeq (τ k) := mul_le_mul_of_nonneg_left hyd hL_nonneg
    _ ≤ L * ((ρSeq (τ k)) ^ cfg.β / cfg.θα) := mul_le_mul_of_nonneg_left hα_rho hL_nonneg

/-- Convergence to zero of the exterior inequality multiplier difference
`|λ_l(x_k; ρ_k) - λ_l(y_k; ρ_k)|` for `l ∈ P.Gext cfg.x₀`. -/
theorem tendsto_abs_sub_lambdaApprox_Gext (hSeq : IsLOGDSSeq P cfg xSeq αSeq ρSeq)
    (hComp : P.IsCompactAssumption cfg.x₀) (hReg : P.IsRegularProblem)
    {τ : ℕ → ℕ} (hτ_mono : StrictMono τ) (hτ_Krho : ∀ k, τ k ∈ Krho ρSeq)
    {xStar : EuclideanSpace ℝ (Fin n)}
    (hxStar_tend : Filter.Tendsto (xSeq ∘ τ) Filter.atTop (nhds xStar))
    {y : ℕ → EuclideanSpace ℝ (Fin n)}
    (hy_dist : ∀ᶠ k in Filter.atTop, ‖y k - xSeq (τ k)‖ ≤ αSeq (τ k))
    {l : Fin m} (hl : l ∈ P.Gext cfg.x₀) :
    Filter.Tendsto (fun k ↦ |P.lambdaApprox cfg.x₀ (ρSeq (τ k)) cfg.ν (xSeq (τ k)) l -
      P.lambdaApprox cfg.x₀ (ρSeq (τ k)) cfg.ν (y k) l|) Filter.atTop (nhds 0) := by
  obtain ⟨L, hL_nonneg, hdiff_g⟩ := eventually_abs_sub_le_of_contDiff hSeq hComp hReg
    hτ_mono hτ_Krho hxStar_tend hy_dist (P.ineq l) (hReg.2.1 l)
  have hν1_pos : 0 < cfg.ν - 1 := sub_pos.2 cfg.hν_gt_one
  have hν1_le : cfg.ν - 1 ≤ 1 := by linarith [cfg.hν.2]
  have hbound : ∀ᶠ k in Filter.atTop,
      |P.lambdaApprox cfg.x₀ (ρSeq (τ k)) cfg.ν (xSeq (τ k)) l -
        P.lambdaApprox cfg.x₀ (ρSeq (τ k)) cfg.ν (y k) l| ≤
        cfg.ν * L ^ (cfg.ν - 1) *
          ((ρSeq (τ k)) ^ (cfg.β - 1) / cfg.θα) ^ (cfg.ν - 1) := by
    filter_upwards [hdiff_g] with k hdg
    have hρ_pos : 0 < ρSeq (τ k) := hSeq.ρSeq_pos (τ k)
    rw [P.lambdaApprox_of_mem_Gext _ _ _ hl, P.lambdaApprox_of_mem_Gext _ _ _ hl,
      Real.div_rpow (le_max_right _ _) hρ_pos.le, Real.div_rpow (le_max_right _ _) hρ_pos.le]
    have hfactor :
        cfg.ν * ((max (P.ineq l (xSeq (τ k))) 0) ^ (cfg.ν - 1) /
            (ρSeq (τ k)) ^ (cfg.ν - 1)) -
          cfg.ν * ((max (P.ineq l (y k)) 0) ^ (cfg.ν - 1) / (ρSeq (τ k)) ^ (cfg.ν - 1)) =
          (cfg.ν / (ρSeq (τ k)) ^ (cfg.ν - 1)) *
            ((max (P.ineq l (xSeq (τ k))) 0) ^ (cfg.ν - 1) -
              (max (P.ineq l (y k)) 0) ^ (cfg.ν - 1)) := by
      ring
    have hc_pos : 0 < cfg.ν / (ρSeq (τ k)) ^ (cfg.ν - 1) :=
      div_pos cfg.hν_pos (Real.rpow_pos_of_pos hρ_pos _)
    rw [hfactor, abs_mul, abs_of_pos hc_pos]
    calc
      (cfg.ν / (ρSeq (τ k)) ^ (cfg.ν - 1)) *
          |(max (P.ineq l (xSeq (τ k))) 0) ^ (cfg.ν - 1) -
            (max (P.ineq l (y k)) 0) ^ (cfg.ν - 1)|
        ≤ (cfg.ν / (ρSeq (τ k)) ^ (cfg.ν - 1)) *
            |P.ineq l (xSeq (τ k)) - P.ineq l (y k)| ^ (cfg.ν - 1) :=
            mul_le_mul_of_nonneg_left (lemma3_appendix_max hν1_pos hν1_le) hc_pos.le
      _ ≤ (cfg.ν / (ρSeq (τ k)) ^ (cfg.ν - 1)) *
            (L * ((ρSeq (τ k)) ^ cfg.β / cfg.θα)) ^ (cfg.ν - 1) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (abs_nonneg _) hdg hν1_pos.le) hc_pos.le
      _ = cfg.ν * L ^ (cfg.ν - 1) *
            ((ρSeq (τ k)) ^ (cfg.β - 1) / cfg.θα) ^ (cfg.ν - 1) :=
            mul_div_rpow_mul_rpow_eq hρ_pos hL_nonneg cfg.hθα_pos
  have hlim_rhs : Filter.Tendsto (fun k ↦ cfg.ν * L ^ (cfg.ν - 1) *
      ((ρSeq (τ k)) ^ (cfg.β - 1) / cfg.θα) ^ (cfg.ν - 1)) Filter.atTop (nhds 0) := by
    simpa using (tendsto_rpow_beta_sub_one_div_rpow hSeq hComp hReg hτ_mono hτ_Krho).const_mul
      (cfg.ν * L ^ (cfg.ν - 1))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rhs
    (Eventually.of_forall fun _ ↦ abs_nonneg _) hbound

/-- Unified multiplier-difference convergence `|λ_l(x_k; ρ_k) - λ_l(y_k; ρ_k)| → 0` for all
inequality constraints `l : Fin m`. -/
theorem tendsto_abs_sub_lambdaApprox (hSeq : IsLOGDSSeq P cfg xSeq αSeq ρSeq)
    (hComp : P.IsCompactAssumption cfg.x₀) (hReg : P.IsRegularProblem)
    {τ : ℕ → ℕ} (hτ_mono : StrictMono τ) (hτ_Krho : ∀ k, τ k ∈ Krho ρSeq)
    {xStar : EuclideanSpace ℝ (Fin n)}
    (hxStar_tend : Filter.Tendsto (xSeq ∘ τ) Filter.atTop (nhds xStar))
    {y : ℕ → EuclideanSpace ℝ (Fin n)}
    (hy_strict : ∀ᶠ k in Filter.atTop, y k ∈ P.strictOmegaInt cfg.x₀)
    (hy_dist : ∀ᶠ k in Filter.atTop, ‖y k - xSeq (τ k)‖ ≤ αSeq (τ k)) (l : Fin m) :
    Filter.Tendsto (fun k ↦ |P.lambdaApprox cfg.x₀ (ρSeq (τ k)) cfg.ν (xSeq (τ k)) l -
      P.lambdaApprox cfg.x₀ (ρSeq (τ k)) cfg.ν (y k) l|) Filter.atTop (nhds 0) := by
  by_cases hl : l ∈ P.Gint cfg.x₀
  · exact tendsto_abs_sub_lambdaApprox_Gint hSeq hComp hReg hτ_mono hτ_Krho hxStar_tend
      hy_strict hy_dist hl
  · exact tendsto_abs_sub_lambdaApprox_Gext hSeq hComp hReg hτ_mono hτ_Krho hxStar_tend
      hy_dist ((P.not_mem_Gint_iff_mem_Gext cfg.x₀).1 hl)

/-- Convergence to zero of the signed equality multiplier difference
`|μ_j(x_k; ρ_k) - μ_j(y_k; ρ_k)|` for all `j : Fin p`. -/
theorem tendsto_abs_sub_muApprox (hSeq : IsLOGDSSeq P cfg xSeq αSeq ρSeq)
    (hComp : P.IsCompactAssumption cfg.x₀) (hReg : P.IsRegularProblem)
    {τ : ℕ → ℕ} (hτ_mono : StrictMono τ) (hτ_Krho : ∀ k, τ k ∈ Krho ρSeq)
    {xStar : EuclideanSpace ℝ (Fin n)}
    (hxStar_tend : Filter.Tendsto (xSeq ∘ τ) Filter.atTop (nhds xStar))
    {y : ℕ → EuclideanSpace ℝ (Fin n)}
    (hy_dist : ∀ᶠ k in Filter.atTop, ‖y k - xSeq (τ k)‖ ≤ αSeq (τ k)) (j : Fin p) :
    Filter.Tendsto (fun k ↦ |P.muApprox (ρSeq (τ k)) cfg.ν (xSeq (τ k)) j -
      P.muApprox (ρSeq (τ k)) cfg.ν (y k) j|) Filter.atTop (nhds 0) := by
  obtain ⟨L, hL_nonneg, hdiff_h⟩ := eventually_abs_sub_le_of_contDiff hSeq hComp hReg
    hτ_mono hτ_Krho hxStar_tend hy_dist (P.eqCon j) (hReg.2.2 j)
  have hν1_pos : 0 < cfg.ν - 1 := sub_pos.2 cfg.hν_gt_one
  have hν1_le : cfg.ν - 1 ≤ 1 := by linarith [cfg.hν.2]
  have hbound : ∀ᶠ k in Filter.atTop,
      |P.muApprox (ρSeq (τ k)) cfg.ν (xSeq (τ k)) j -
        P.muApprox (ρSeq (τ k)) cfg.ν (y k) j| ≤
        2 * cfg.ν * L ^ (cfg.ν - 1) *
          ((ρSeq (τ k)) ^ (cfg.β - 1) / cfg.θα) ^ (cfg.ν - 1) := by
    filter_upwards [hdiff_h] with k hdh
    have hρ_pos : 0 < ρSeq (τ k) := hSeq.ρSeq_pos (τ k)
    simp only [ProblemP.muApprox_def, Real.div_rpow (abs_nonneg _) hρ_pos.le]
    have hfactor :
        cfg.ν * Real.sign (P.eqCon j (xSeq (τ k))) *
            (|P.eqCon j (xSeq (τ k))| ^ (cfg.ν - 1) / (ρSeq (τ k)) ^ (cfg.ν - 1)) -
          cfg.ν * Real.sign (P.eqCon j (y k)) *
            (|P.eqCon j (y k)| ^ (cfg.ν - 1) / (ρSeq (τ k)) ^ (cfg.ν - 1)) =
          (cfg.ν / (ρSeq (τ k)) ^ (cfg.ν - 1)) *
            (Real.sign (P.eqCon j (xSeq (τ k))) * |P.eqCon j (xSeq (τ k))| ^ (cfg.ν - 1) -
              Real.sign (P.eqCon j (y k)) * |P.eqCon j (y k)| ^ (cfg.ν - 1)) := by
      ring
    have hc_pos : 0 < cfg.ν / (ρSeq (τ k)) ^ (cfg.ν - 1) :=
      div_pos cfg.hν_pos (Real.rpow_pos_of_pos hρ_pos _)
    rw [hfactor, abs_mul, abs_of_pos hc_pos]
    calc
      (cfg.ν / (ρSeq (τ k)) ^ (cfg.ν - 1)) *
          |Real.sign (P.eqCon j (xSeq (τ k))) * |P.eqCon j (xSeq (τ k))| ^ (cfg.ν - 1) -
            Real.sign (P.eqCon j (y k)) * |P.eqCon j (y k)| ^ (cfg.ν - 1)|
        ≤ (cfg.ν / (ρSeq (τ k)) ^ (cfg.ν - 1)) *
            (2 * |P.eqCon j (xSeq (τ k)) - P.eqCon j (y k)| ^ (cfg.ν - 1)) :=
            mul_le_mul_of_nonneg_left (abs_signedRpow_sub_le hν1_pos hν1_le) hc_pos.le
      _ ≤ (cfg.ν / (ρSeq (τ k)) ^ (cfg.ν - 1)) *
            (2 * (L * ((ρSeq (τ k)) ^ cfg.β / cfg.θα)) ^ (cfg.ν - 1)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (abs_nonneg _) hdh hν1_pos.le) zero_le_two) hc_pos.le
      _ = 2 * cfg.ν * L ^ (cfg.ν - 1) *
            ((ρSeq (τ k)) ^ (cfg.β - 1) / cfg.θα) ^ (cfg.ν - 1) := by
            rw [← mul_left_comm, mul_div_rpow_mul_rpow_eq hρ_pos hL_nonneg cfg.hθα_pos]
            ring
  have hlim_rhs : Filter.Tendsto (fun k ↦ 2 * cfg.ν * L ^ (cfg.ν - 1) *
      ((ρSeq (τ k)) ^ (cfg.β - 1) / cfg.θα) ^ (cfg.ν - 1)) Filter.atTop (nhds 0) := by
    simpa using (tendsto_rpow_beta_sub_one_div_rpow hSeq hComp hReg hτ_mono hτ_Krho).const_mul
      (2 * cfg.ν * L ^ (cfg.ν - 1))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rhs
    (Eventually.of_forall fun _ ↦ abs_nonneg _) hbound

/-- Convergence to zero of the unsigned equality multiplier difference
`|μ^paper_j(x_k; ρ_k) - μ^paper_j(y_k; ρ_k)|` for all `j : Fin p`. -/
theorem tendsto_abs_sub_muApproxPaper (hSeq : IsLOGDSSeq P cfg xSeq αSeq ρSeq)
    (hComp : P.IsCompactAssumption cfg.x₀) (hReg : P.IsRegularProblem)
    {τ : ℕ → ℕ} (hτ_mono : StrictMono τ) (hτ_Krho : ∀ k, τ k ∈ Krho ρSeq)
    {xStar : EuclideanSpace ℝ (Fin n)}
    (hxStar_tend : Filter.Tendsto (xSeq ∘ τ) Filter.atTop (nhds xStar))
    {y : ℕ → EuclideanSpace ℝ (Fin n)}
    (hy_dist : ∀ᶠ k in Filter.atTop, ‖y k - xSeq (τ k)‖ ≤ αSeq (τ k)) (j : Fin p) :
    Filter.Tendsto (fun k ↦ |P.muApproxPaper (ρSeq (τ k)) cfg.ν (xSeq (τ k)) j -
      P.muApproxPaper (ρSeq (τ k)) cfg.ν (y k) j|) Filter.atTop (nhds 0) := by
  obtain ⟨L, hL_nonneg, hdiff_h⟩ := eventually_abs_sub_le_of_contDiff hSeq hComp hReg
    hτ_mono hτ_Krho hxStar_tend hy_dist (P.eqCon j) (hReg.2.2 j)
  have hν1_pos : 0 < cfg.ν - 1 := sub_pos.2 cfg.hν_gt_one
  have hν1_le : cfg.ν - 1 ≤ 1 := by linarith [cfg.hν.2]
  have hbound : ∀ᶠ k in Filter.atTop,
      |P.muApproxPaper (ρSeq (τ k)) cfg.ν (xSeq (τ k)) j -
        P.muApproxPaper (ρSeq (τ k)) cfg.ν (y k) j| ≤
        cfg.ν * L ^ (cfg.ν - 1) *
          ((ρSeq (τ k)) ^ (cfg.β - 1) / cfg.θα) ^ (cfg.ν - 1) := by
    filter_upwards [hdiff_h] with k hdh
    have hρ_pos : 0 < ρSeq (τ k) := hSeq.ρSeq_pos (τ k)
    simp only [ProblemP.muApproxPaper_def, Real.div_rpow (abs_nonneg _) hρ_pos.le]
    have hfactor :
        cfg.ν * (|P.eqCon j (xSeq (τ k))| ^ (cfg.ν - 1) / (ρSeq (τ k)) ^ (cfg.ν - 1)) -
          cfg.ν * (|P.eqCon j (y k)| ^ (cfg.ν - 1) / (ρSeq (τ k)) ^ (cfg.ν - 1)) =
          (cfg.ν / (ρSeq (τ k)) ^ (cfg.ν - 1)) *
            (|P.eqCon j (xSeq (τ k))| ^ (cfg.ν - 1) - |P.eqCon j (y k)| ^ (cfg.ν - 1)) := by
      ring
    have hc_pos : 0 < cfg.ν / (ρSeq (τ k)) ^ (cfg.ν - 1) :=
      div_pos cfg.hν_pos (Real.rpow_pos_of_pos hρ_pos _)
    rw [hfactor, abs_mul, abs_of_pos hc_pos]
    calc
      (cfg.ν / (ρSeq (τ k)) ^ (cfg.ν - 1)) *
          |(|P.eqCon j (xSeq (τ k))| ^ (cfg.ν - 1)) - |P.eqCon j (y k)| ^ (cfg.ν - 1)|
        ≤ (cfg.ν / (ρSeq (τ k)) ^ (cfg.ν - 1)) *
            |P.eqCon j (xSeq (τ k)) - P.eqCon j (y k)| ^ (cfg.ν - 1) :=
            mul_le_mul_of_nonneg_left (lemma3_appendix_abs hν1_pos hν1_le) hc_pos.le
      _ ≤ (cfg.ν / (ρSeq (τ k)) ^ (cfg.ν - 1)) *
            (L * ((ρSeq (τ k)) ^ cfg.β / cfg.θα)) ^ (cfg.ν - 1) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (abs_nonneg _) hdh hν1_pos.le) hc_pos.le
      _ = cfg.ν * L ^ (cfg.ν - 1) *
            ((ρSeq (τ k)) ^ (cfg.β - 1) / cfg.θα) ^ (cfg.ν - 1) :=
            mul_div_rpow_mul_rpow_eq hρ_pos hL_nonneg cfg.hθα_pos
  have hlim_rhs : Filter.Tendsto (fun k ↦ cfg.ν * L ^ (cfg.ν - 1) *
      ((ρSeq (τ k)) ^ (cfg.β - 1) / cfg.θα) ^ (cfg.ν - 1)) Filter.atTop (nhds 0) := by
    simpa using (tendsto_rpow_beta_sub_one_div_rpow hSeq hComp hReg hτ_mono hτ_Krho).const_mul
      (cfg.ν * L ^ (cfg.ν - 1))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rhs
    (Eventually.of_forall fun _ ↦ abs_nonneg _) hbound

end SubseqGeometry

/-! ### 3. Boundedness of Approximate Lagrange Multipliers -/

section BoundedMultipliers

variable {n m p q : ℕ} {P : ProblemP n m p q} {cfg : LOGDSConfig P}
variable {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} {αSeq ρSeq : ℕ → ℝ}

private theorem tendsto_lambdaApprox_zero_of_not_mem_IPlus (hSeq : IsLOGDSSeq P cfg xSeq αSeq ρSeq)
    (hComp : P.IsCompactAssumption cfg.x₀) (hReg : P.IsRegularProblem)
    {τ : ℕ → ℕ} (hτ_mono : StrictMono τ) (hτ_Krho : ∀ k, τ k ∈ Krho ρSeq)
    {xStar : EuclideanSpace ℝ (Fin n)}
    (hxStar_tend : Filter.Tendsto (xSeq ∘ τ) Filter.atTop (nhds xStar))
    {l : Fin m} (hl : l ∉ P.IPlus xStar) :
    Filter.Tendsto (fun k ↦ P.lambdaApprox cfg.x₀ (ρSeq (τ k)) cfg.ν (xSeq (τ k)) l)
      Filter.atTop (nhds 0) := by
  obtain ⟨hρ_tend, -⟩ := tendsto_subseq_of_subset_Krho hSeq hComp hReg hτ_mono hτ_Krho
  have hl_lt : P.ineq l xStar < 0 := lt_of_not_ge (by simpa [ProblemP.mem_IPlus_iff] using hl)
  have hg_tend : Filter.Tendsto (fun k ↦ P.ineq l (xSeq (τ k)))
      Filter.atTop (nhds (P.ineq l xStar)) :=
    ((hReg.continuous_ineq l).tendsto xStar).comp hxStar_tend
  by_cases hl_int : l ∈ P.Gint cfg.x₀
  · have hneg_ne : -P.ineq l xStar ≠ 0 := neg_ne_zero.2 hl_lt.ne
    have hdiv : Filter.Tendsto (fun k ↦ ρSeq (τ k) / (-P.ineq l (xSeq (τ k))))
        Filter.atTop (nhds (0 / (-P.ineq l xStar))) := hρ_tend.div hg_tend.neg hneg_ne
    rw [zero_div] at hdiv
    refine hdiv.congr fun k ↦ ?_
    exact (P.lambdaApprox_of_mem_Gint (ρSeq (τ k)) cfg.ν (xSeq (τ k)) hl_int).symm
  · have hl_ext : l ∈ P.Gext cfg.x₀ := (P.not_mem_Gint_iff_mem_Gext cfg.x₀).1 hl_int
    have hν1 : 0 < cfg.ν - 1 := sub_pos.2 cfg.hν_gt_one
    have hev_neg : ∀ᶠ k in Filter.atTop, P.ineq l (xSeq (τ k)) < 0 :=
      hg_tend.eventually (Iio_mem_nhds hl_lt)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev_neg] with k hk
    rw [P.lambdaApprox_of_mem_Gext _ _ _ hl_ext, max_eq_right hk.le, zero_div,
      Real.zero_rpow hν1.ne', mul_zero]

/-- Boundedness of the approximate Lagrange multipliers along any convergent `Krho` subsequence
whose limit satisfies MFCQ. -/
theorem theo_bounded_multipliers (hSeq : IsLOGDSSeq P cfg xSeq αSeq ρSeq)
    (hComp : P.IsCompactAssumption cfg.x₀) (hGeom : P.IsGeometryAssumption xSeq cfg.D)
    (hReg : P.IsRegularProblem) {σ : ℕ → ℕ} (hσ_mono : StrictMono σ)
    (hσ_sub : ∀ k, σ k ∈ Krho ρSeq) {xStar : EuclideanSpace ℝ (Fin n)}
    (hxStar_tend : Filter.Tendsto (xSeq ∘ σ) Filter.atTop (nhds xStar))
    (hmfcq : P.HasMFCQ xStar) :
    ∃ C : ℝ,
      (∀ l k, |P.lambdaApprox cfg.x₀ (ρSeq (σ k)) cfg.ν (xSeq (σ k)) l| ≤ C) ∧
      (∀ j k, |P.muApprox (ρSeq (σ k)) cfg.ν (xSeq (σ k)) j| ≤ C) ∧
      (∀ j k, |P.muApproxPaper (ρSeq (σ k)) cfg.ν (xSeq (σ k)) j| ≤ C) := by
  by_contra hnot
  let a : Fin (m + p) → ℕ → ℝ :=
    Fin.addCases
      (fun l k ↦ P.lambdaApprox cfg.x₀ (ρSeq (σ k)) cfg.ν (xSeq (σ k)) l)
      (fun j k ↦ P.muApprox (ρSeq (σ k)) cfg.ν (xSeq (σ k)) j)
  have hnot_a : ¬ ∃ C : ℝ, ∀ (i : Fin (m + p)) (k : ℕ), |a i k| ≤ C := by
    rintro ⟨C, hC⟩
    refine hnot ⟨C, fun l k ↦ ?_, fun j k ↦ ?_, fun j k ↦ ?_⟩
    · simpa [a, Fin.addCases_left] using hC (Fin.castAdd p l) k
    · simpa [a, Fin.addCases_right] using hC (Fin.natAdd m j) k
    · rw [P.abs_muApproxPaper_eq_abs_muApprox _ cfg.hν_gt_one]
      simpa [a, Fin.addCases_right] using hC (Fin.natAdd m j) k
  obtain ⟨l₀, _⟩ := cfg.hGint_ne
  have hne_fin : (Finset.univ : Finset (Fin (m + p))).Nonempty :=
    ⟨Fin.castAdd p l₀, Finset.mem_univ _⟩
  have hunb : ∃ i₀ : Fin (m + p), ∀ C : ℝ, ∃ k : ℕ, C < |a i₀ k| := by
    by_contra hbdd
    push Not at hbdd
    choose c hc using hbdd
    refine hnot_a ⟨Finset.univ.sup' hne_fin c, fun i k ↦ ?_⟩
    exact (hc i k).trans (Finset.le_sup' c (Finset.mem_univ i))
  obtain ⟨i₀, hi₀⟩ := hunb
  let nextIdx : ℕ → ℕ → ℕ := fun k bound ↦
    (hi₀ (max (k : ℝ) ((Finset.range (bound + 1)).sup' (by simp) (fun r ↦ |a i₀ r|)))).choose
  have hnext_spec : ∀ (k bound : ℕ),
      max (k : ℝ) ((Finset.range (bound + 1)).sup' (by simp) (fun r ↦ |a i₀ r|)) <
        |a i₀ (nextIdx k bound)| := fun k bound ↦
    (hi₀ _).choose_spec
  let ψ : ℕ → ℕ := Nat.rec (nextIdx 0 0) fun k prev ↦ nextIdx (k + 1) prev
  have hψ_mono : StrictMono ψ := by
    refine strictMono_nat_of_lt_succ fun k ↦ ?_
    have hlt := hnext_spec (k + 1) (ψ k)
    by_contra hle
    push Not at hle
    have hmem : ψ (k + 1) ∈ Finset.range (ψ k + 1) :=
      Finset.mem_range.2 (Nat.lt_succ_of_le hle)
    have hsup := Finset.le_sup' (fun r ↦ |a i₀ r|) hmem
    linarith [le_max_right ((k + 1 : ℕ) : ℝ)
      ((Finset.range (ψ k + 1)).sup' (by simp) (fun r ↦ |a i₀ r|))]
  have hψ_lb : ∀ k : ℕ, (k : ℝ) < |a i₀ (ψ k)| := by
    intro k
    cases k with
    | zero => exact (le_max_left _ _).trans_lt (hnext_spec 0 0)
    | succ k => exact (le_max_left _ _).trans_lt (hnext_spec (k + 1) (ψ k))
  let b : Fin (m + p) → ℕ → ℝ := fun i k ↦ a i (ψ k)
  rcases lemma1_appendix b with hall0 | ⟨s, φ, z, hφ_mono, hz_lim, hbs_ne, hz_s, hz_le⟩
  · have hb_tend0 : Filter.Tendsto (fun k ↦ |b i₀ k|) Filter.atTop (nhds 0) := by
      simpa using (hall0 i₀).abs
    have hb_atTop : Filter.Tendsto (fun k ↦ |b i₀ k|) Filter.atTop Filter.atTop :=
      tendsto_atTop_mono (fun k ↦ (hψ_lb k).le) tendsto_natCast_atTop_atTop
    exact absurd hb_atTop (not_tendsto_atTop_of_tendsto_nhds hb_tend0)
  have hbs_atTop : Filter.Tendsto (fun k ↦ |b s (φ k)|) Filter.atTop Filter.atTop := by
    have hratio : Filter.Tendsto (fun k ↦ |b i₀ (φ k)| / |b s (φ k)|)
        Filter.atTop (nhds |z i₀|) := by
      simpa [abs_div, abs_abs] using (hz_lim i₀).abs
    have hev_le : ∀ᶠ k in Filter.atTop, |b i₀ (φ k)| / |b s (φ k)| ≤ 2 := by
      have hlt2 : |z i₀| < 2 := (hz_le i₀).trans_lt one_lt_two
      exact (hratio.eventually (Iio_mem_nhds hlt2)).mono fun _ h ↦ h.le
    have hlow : ∀ᶠ k in Filter.atTop, (1 / 2 : ℝ) * ((φ k : ℕ) : ℝ) ≤ |b s (φ k)| := by
      filter_upwards [hev_le] with k hk
      have hpos : 0 < |b s (φ k)| := abs_pos.2 (hbs_ne k)
      have h1 : |b i₀ (φ k)| ≤ 2 * |b s (φ k)| := (div_le_iff₀ hpos).1 hk
      have h2 : ((φ k : ℕ) : ℝ) ≤ |b i₀ (φ k)| := (hψ_lb (φ k)).le
      linarith
    have hhalf_atTop : Filter.Tendsto (fun k ↦ (1 / 2 : ℝ) * ((φ k : ℕ) : ℝ))
        Filter.atTop Filter.atTop :=
      (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).const_mul_atTop (by norm_num)
    exact tendsto_atTop_mono' Filter.atTop hlow hhalf_atTop
  let σ₁ : ℕ → ℕ := fun k ↦ σ (ψ (φ k))
  have hσ₁_mono : StrictMono σ₁ := hσ_mono.comp (hψ_mono.comp hφ_mono)
  have hx₁_tend : Filter.Tendsto (xSeq ∘ σ₁) Filter.atTop (nhds xStar) :=
    hxStar_tend.comp (hψ_mono.comp hφ_mono).tendsto_atTop
  obtain ⟨η, DStar, hη_mono, hD_const, hD_norm⟩ := exists_const_D_subseq hGeom σ₁
  let τ : ℕ → ℕ := σ₁ ∘ η
  have hτ_mono : StrictMono τ := hσ₁_mono.comp hη_mono
  have hτ_Krho : ∀ k, τ k ∈ Krho ρSeq := fun k ↦ hσ_sub (ψ (φ (η k)))
  have hxτ_tend : Filter.Tendsto (xSeq ∘ τ) Filter.atTop (nhds xStar) :=
    hx₁_tend.comp hη_mono.tendsto_atTop
  obtain ⟨hxStar_poly, -⟩ := limit_mem_polyhedron_inter_omegaInt hSeq hReg hxτ_tend
  obtain ⟨-, -, DStarAct, -, hDAct, -, hspan⟩ :=
    exists_eps_cone_stabilize hGeom hD_const hxStar_poly hxτ_tend
  obtain ⟨k₀, αHat, y, hy⟩ := exists_intermediate_points hSeq hComp hGeom hReg hτ_mono hτ_Krho
    hD_const hD_norm hxStar_poly hxτ_tend
  let denom : ℕ → ℝ := fun k ↦ |b s (φ (η k))|
  have hdenom_pos : ∀ k, 0 < denom k := fun k ↦ abs_pos.2 (hbs_ne (η k))
  have hdenom_atTop : Filter.Tendsto denom Filter.atTop Filter.atTop :=
    hbs_atTop.comp hη_mono.tendsto_atTop
  have hinv_tend : Filter.Tendsto (fun k ↦ (denom k)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hdenom_atTop
  let zLam : Fin m → ℝ := fun l ↦ z (Fin.castAdd p l)
  let zMu : Fin p → ℝ := fun j ↦ z (Fin.natAdd m j)
  have hcone_ineq : ∀ d ∈ DStarAct,
      0 ≤ ⟪∑ l : Fin m, zLam l • gradient (P.ineq l) xStar +
        ∑ j : Fin p, zMu j • gradient (P.eqCon j) xStar, d⟫_ℝ := by
    intro d hd
    obtain ⟨hd_D, hd_T⟩ := (hDAct d).1 hd
    obtain ⟨-, -, hy_strict, hy_dist, hgrad_ineq, hξ_tend, hy_tend⟩ := hy d hd_D hd_T
    have hlam_diff : ∀ l : Fin m, Filter.Tendsto
        (fun k ↦ P.lambdaApprox cfg.x₀ (ρSeq (τ k)) cfg.ν (y k d) l -
          P.lambdaApprox cfg.x₀ (ρSeq (τ k)) cfg.ν (xSeq (τ k)) l) Filter.atTop (nhds 0) := by
      intro l
      rw [tendsto_zero_iff_abs_tendsto_zero]
      have h := tendsto_abs_sub_lambdaApprox hSeq hComp hReg hτ_mono hτ_Krho hxτ_tend
        (Filter.eventually_atTop.2 ⟨k₀, hy_strict⟩)
        (Filter.eventually_atTop.2 ⟨k₀, hy_dist⟩) l
      simpa [Function.comp_def, abs_sub_comm] using h
    have hmu_diff : ∀ j : Fin p, Filter.Tendsto
        (fun k ↦ P.muApprox (ρSeq (τ k)) cfg.ν (y k d) j -
          P.muApprox (ρSeq (τ k)) cfg.ν (xSeq (τ k)) j) Filter.atTop (nhds 0) := by
      intro j
      rw [tendsto_zero_iff_abs_tendsto_zero]
      have h := tendsto_abs_sub_muApprox hSeq hComp hReg hτ_mono hτ_Krho hxτ_tend
        (Filter.eventually_atTop.2 ⟨k₀, hy_dist⟩) j
      simpa [Function.comp_def, abs_sub_comm] using h
    have hlam_lim : ∀ l : Fin m, Filter.Tendsto
        (fun k ↦ P.lambdaApprox cfg.x₀ (ρSeq (τ k)) cfg.ν (xSeq (τ k)) l / denom k)
        Filter.atTop (nhds (zLam l)) := fun l ↦ by
      have h := (hz_lim (Fin.castAdd p l)).comp hη_mono.tendsto_atTop
      simpa [Function.comp_def, b, a, denom, zLam, τ, σ₁, Fin.addCases_left] using h
    have hmu_lim : ∀ j : Fin p, Filter.Tendsto
        (fun k ↦ P.muApprox (ρSeq (τ k)) cfg.ν (xSeq (τ k)) j / denom k)
        Filter.atTop (nhds (zMu j)) := fun j ↦ by
      have h := (hz_lim (Fin.natAdd m j)).comp hη_mono.tendsto_atTop
      simpa [Function.comp_def, b, a, denom, zMu, τ, σ₁, Fin.addCases_right] using h
    have hf_lim : Filter.Tendsto (fun k ↦ gradient P.obj (y k d))
        Filter.atTop (nhds (gradient P.obj xStar)) :=
      (hReg.continuous_gradient_obj.tendsto xStar).comp hy_tend
    have hg_lim : ∀ l, Filter.Tendsto (fun k ↦ gradient (P.ineq l) (y k d))
        Filter.atTop (nhds (gradient (P.ineq l) xStar)) := fun l ↦
      ((hReg.continuous_gradient_ineq l).tendsto xStar).comp hy_tend
    have hh_lim : ∀ j, Filter.Tendsto (fun k ↦ gradient (P.eqCon j) (y k d))
        Filter.atTop (nhds (gradient (P.eqCon j) xStar)) := fun j ↦
      ((hReg.continuous_gradient_eqCon j).tendsto xStar).comp hy_tend
    have hrhs_tend : Filter.Tendsto
        (fun k ↦ ⟪(denom k)⁻¹ • gradient (P.meritReal cfg.x₀ (ρSeq (τ k)) cfg.ν) (y k d), d⟫_ℝ)
        Filter.atTop
        (nhds ⟪∑ l : Fin m, zLam l • gradient (P.ineq l) xStar +
          ∑ j : Fin p, zMu j • gradient (P.eqCon j) xStar, d⟫_ℝ) := by
      have hvec : Filter.Tendsto
          (fun k ↦ (denom k)⁻¹ • gradient P.obj (y k d) +
            ∑ l : Fin m, (P.lambdaApprox cfg.x₀ (ρSeq (τ k)) cfg.ν (xSeq (τ k)) l / denom k) •
              gradient (P.ineq l) (y k d) +
            ∑ l : Fin m, ((P.lambdaApprox cfg.x₀ (ρSeq (τ k)) cfg.ν (y k d) l -
              P.lambdaApprox cfg.x₀ (ρSeq (τ k)) cfg.ν (xSeq (τ k)) l) / denom k) •
              gradient (P.ineq l) (y k d) +
            ∑ j : Fin p, (P.muApprox (ρSeq (τ k)) cfg.ν (xSeq (τ k)) j / denom k) •
              gradient (P.eqCon j) (y k d) +
            ∑ j : Fin p, ((P.muApprox (ρSeq (τ k)) cfg.ν (y k d) j -
              P.muApprox (ρSeq (τ k)) cfg.ν (xSeq (τ k)) j) / denom k) •
              gradient (P.eqCon j) (y k d))
          Filter.atTop
          (nhds (∑ l : Fin m, zLam l • gradient (P.ineq l) xStar +
            ∑ j : Fin p, zMu j • gradient (P.eqCon j) xStar)) := by
        have h1 : Filter.Tendsto (fun k ↦ (denom k)⁻¹ • gradient P.obj (y k d))
            Filter.atTop (nhds 0) := by
          simpa using hinv_tend.smul hf_lim
        have h2 : Filter.Tendsto
            (fun k ↦ ∑ l : Fin m,
              (P.lambdaApprox cfg.x₀ (ρSeq (τ k)) cfg.ν (xSeq (τ k)) l / denom k) •
                gradient (P.ineq l) (y k d))
            Filter.atTop (nhds (∑ l : Fin m, zLam l • gradient (P.ineq l) xStar)) :=
          tendsto_finsetSum Finset.univ fun l _ ↦ (hlam_lim l).smul (hg_lim l)
        have h3 : Filter.Tendsto
            (fun k ↦ ∑ l : Fin m, ((P.lambdaApprox cfg.x₀ (ρSeq (τ k)) cfg.ν (y k d) l -
              P.lambdaApprox cfg.x₀ (ρSeq (τ k)) cfg.ν (xSeq (τ k)) l) / denom k) •
                gradient (P.ineq l) (y k d))
            Filter.atTop (nhds 0) := by
          have hs := tendsto_finsetSum Finset.univ fun l _ ↦
            (((hlam_diff l).mul hinv_tend).congr fun k ↦
              (div_eq_mul_inv _ _).symm).smul (hg_lim l)
          simpa using hs
        have h4 : Filter.Tendsto
            (fun k ↦ ∑ j : Fin p,
              (P.muApprox (ρSeq (τ k)) cfg.ν (xSeq (τ k)) j / denom k) •
                gradient (P.eqCon j) (y k d))
            Filter.atTop (nhds (∑ j : Fin p, zMu j • gradient (P.eqCon j) xStar)) :=
          tendsto_finsetSum Finset.univ fun j _ ↦ (hmu_lim j).smul (hh_lim j)
        have h5 : Filter.Tendsto
            (fun k ↦ ∑ j : Fin p, ((P.muApprox (ρSeq (τ k)) cfg.ν (y k d) j -
              P.muApprox (ρSeq (τ k)) cfg.ν (xSeq (τ k)) j) / denom k) •
                gradient (P.eqCon j) (y k d))
            Filter.atTop (nhds 0) := by
          have hs := tendsto_finsetSum Finset.univ fun j _ ↦
            (((hmu_diff j).mul hinv_tend).congr fun k ↦
              (div_eq_mul_inv _ _).symm).smul (hh_lim j)
          simpa using hs
        simpa using (((h1.add h2).add h3).add h4).add h5
      refine (hvec.inner tendsto_const_nhds).congr' ?_
      filter_upwards [Filter.eventually_ge_atTop k₀] with k hk
      rw [P.gradient_meritReal_split cfg.x₀ hReg (hSeq.ρSeq_pos (τ k)) cfg.hν_gt_one
        (x := xSeq (τ k)) (hy_strict k hk)]
      simp only [smul_add, Finset.smul_sum, smul_smul, div_eq_mul_inv, mul_comm (denom k)⁻¹]
    have hlhs_tend : Filter.Tendsto
        (fun k ↦ -((cfg.ξ (αHat k d) / αHat k d) / denom k)) Filter.atTop (nhds 0) := by
      have h := (hξ_tend.mul hinv_tend).neg
      simpa [div_eq_mul_inv] using h
    refine le_of_tendsto_of_tendsto hlhs_tend hrhs_tend ?_
    filter_upwards [Filter.eventually_ge_atTop k₀] with k hk
    have hineq := mul_le_mul_of_nonneg_left (hgrad_ineq k hk) (inv_nonneg.2 (hdenom_pos k).le)
    rw [← real_inner_smul_left] at hineq
    simpa [div_eq_mul_inv, mul_comm (denom k)⁻¹] using hineq
  have hT_ineq : ∀ d ∈ P.tangentCone xStar,
      0 ≤ ⟪∑ l : Fin m, zLam l • gradient (P.ineq l) xStar +
        ∑ j : Fin p, zMu j • gradient (P.eqCon j) xStar, d⟫_ℝ := by
    intro d hd
    obtain ⟨c, hc0, rfl⟩ := hspan d hd
    rw [inner_sum]
    refine Finset.sum_nonneg fun v hv ↦ ?_
    rw [real_inner_smul_right]
    exact mul_nonneg (hc0 v) (hcone_ineq v hv)
  have hzLam_nonneg : ∀ l : Fin m, 0 ≤ zLam l := fun l ↦ by
    have hlim : Filter.Tendsto
        (fun k ↦ P.lambdaApprox cfg.x₀ (ρSeq (τ k)) cfg.ν (xSeq (τ k)) l / denom k)
        Filter.atTop (nhds (zLam l)) := by
      have h := (hz_lim (Fin.castAdd p l)).comp hη_mono.tendsto_atTop
      simpa [Function.comp_def, b, a, denom, zLam, τ, σ₁, Fin.addCases_left] using h
    refine ge_of_tendsto hlim (Eventually.of_forall fun k ↦ ?_)
    exact div_nonneg (P.lambdaApprox_nonneg (hSeq.ρSeq_pos (τ k)) cfg.hν_gt_one
      (hSeq.xSeq_mem_strictOmegaInt (τ k)) l) (hdenom_pos k).le
  have hzLam_zero_not_IPlus : ∀ l ∉ P.IPlus xStar, zLam l = 0 := fun l hl ↦ by
    have hlim : Filter.Tendsto
        (fun k ↦ P.lambdaApprox cfg.x₀ (ρSeq (τ k)) cfg.ν (xSeq (τ k)) l / denom k)
        Filter.atTop (nhds (zLam l)) := by
      have h := (hz_lim (Fin.castAdd p l)).comp hη_mono.tendsto_atTop
      simpa [Function.comp_def, b, a, denom, zLam, τ, σ₁, Fin.addCases_left] using h
    have h0 : Filter.Tendsto
        (fun k ↦ P.lambdaApprox cfg.x₀ (ρSeq (τ k)) cfg.ν (xSeq (τ k)) l / denom k)
        Filter.atTop (nhds 0) := by
      have hlam0 := tendsto_lambdaApprox_zero_of_not_mem_IPlus hSeq hComp hReg hτ_mono hτ_Krho
        hxτ_tend hl
      simpa [div_eq_mul_inv] using hlam0.mul hinv_tend
    exact tendsto_nhds_unique hlim h0
  obtain ⟨d₀, hd₀T, hd₀I, hd₀E⟩ := hmfcq.2
  have hzLam_zero : ∀ l : Fin m, zLam l = 0 := fun l ↦ by
    by_cases hl : l ∈ P.IPlus xStar
    · have hsum_ge := hT_ineq d₀ hd₀T
      rw [inner_add_left, sum_inner, sum_inner] at hsum_ge
      have hE0 : ∑ j : Fin p, ⟪zMu j • gradient (P.eqCon j) xStar, d₀⟫_ℝ = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by rw [real_inner_smul_left, hd₀E j, mul_zero]
      rw [hE0, add_zero] at hsum_ge
      have hI_nonpos : ∀ l' : Fin m, zLam l' * ⟪gradient (P.ineq l') xStar, d₀⟫_ℝ ≤ 0 := by
        intro l'
        by_cases hl' : l' ∈ P.IPlus xStar
        · exact mul_nonpos_of_nonneg_of_nonpos (hzLam_nonneg l') (hd₀I l' hl').le
        · rw [hzLam_zero_not_IPlus l' hl', zero_mul]
      have hterm_eq : ∀ l' : Fin m, ⟪zLam l' • gradient (P.ineq l') xStar, d₀⟫_ℝ =
          zLam l' * ⟪gradient (P.ineq l') xStar, d₀⟫_ℝ := fun l' ↦
        real_inner_smul_left _ _ _
      simp_rw [hterm_eq] at hsum_ge
      have hle_sum : ∑ l' ∈ Finset.univ.erase l,
          zLam l' * ⟪gradient (P.ineq l') xStar, d₀⟫_ℝ ≤ 0 :=
        Finset.sum_nonpos fun l' _ ↦ hI_nonpos l'
      rw [← Finset.add_sum_erase Finset.univ
        (fun l' ↦ zLam l' * ⟪gradient (P.ineq l') xStar, d₀⟫_ℝ) (Finset.mem_univ l)] at hsum_ge
      have hl_ge : 0 ≤ zLam l * ⟪gradient (P.ineq l) xStar, d₀⟫_ℝ := by linarith
      have hl_le : zLam l * ⟪gradient (P.ineq l) xStar, d₀⟫_ℝ ≤ 0 := hI_nonpos l
      have hl_eq : zLam l * ⟪gradient (P.ineq l) xStar, d₀⟫_ℝ = 0 := le_antisymm hl_le hl_ge
      exact (mul_eq_zero.1 hl_eq).resolve_right (hd₀I l hl).ne
    · exact hzLam_zero_not_IPlus l hl
  have hzMu_zero : ∀ j : Fin p, zMu j = 0 := by
    have hfun : zMu = 0 := by
      refine hmfcq.1 zMu fun d hd ↦ ?_
      have h := hT_ineq d hd
      have h0 : ∑ l : Fin m, zLam l • gradient (P.ineq l) xStar = 0 :=
        Finset.sum_eq_zero fun l _ ↦ by rw [hzLam_zero l, zero_smul]
      rwa [h0, zero_add] at h
    intro j
    exact congr_fun hfun j
  have hz_all0 : ∀ i : Fin (m + p), z i = 0 := by
    intro i
    cases i using Fin.addCases with
    | left l => exact hzLam_zero l
    | right j => exact hzMu_zero j
  have h01 : |(0 : ℝ)| = 1 := hz_all0 s ▸ hz_s
  norm_num at h01

end BoundedMultipliers

/-! ### 4. Main KKT Convergence Theorem and Limit-Point Existence -/

section MainTheorem

variable {n m p q : ℕ} {P : ProblemP n m p q} {cfg : LOGDSConfig P}
variable {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} {αSeq ρSeq : ℕ → ℝ}

/-- Main subsequence KKT convergence theorem: every limit point of a `Krho` subsequence
that satisfies MFCQ is a KKT stationary point of `P`. -/
theorem main_theorem_subseq (hSeq : IsLOGDSSeq P cfg xSeq αSeq ρSeq)
    (hComp : P.IsCompactAssumption cfg.x₀) (hGeom : P.IsGeometryAssumption xSeq cfg.D)
    (hReg : P.IsRegularProblem) {σ : ℕ → ℕ} (hσ_mono : StrictMono σ)
    (hσ_sub : ∀ k, σ k ∈ Krho ρSeq) {xStar : EuclideanSpace ℝ (Fin n)}
    (hxStar_tend : Filter.Tendsto (xSeq ∘ σ) Filter.atTop (nhds xStar))
    (hmfcq : P.HasMFCQ xStar) :
    P.IsStationaryPoint xStar := by
  obtain ⟨η, DStar, hη_mono, hD_const0, hD_norm⟩ := exists_const_D_subseq hGeom σ
  let τ₀ : ℕ → ℕ := σ ∘ η
  have hτ₀_mono : StrictMono τ₀ := hσ_mono.comp hη_mono
  have hτ₀_Krho : ∀ k, τ₀ k ∈ Krho ρSeq := fun k ↦ hσ_sub (η k)
  have hxτ₀_tend : Filter.Tendsto (xSeq ∘ τ₀) Filter.atTop (nhds xStar) :=
    hxStar_tend.comp hη_mono.tendsto_atTop
  obtain ⟨C, hC_lam, hC_mu, -⟩ :=
    theo_bounded_multipliers hSeq hComp hGeom hReg hτ₀_mono hτ₀_Krho hxτ₀_tend hmfcq
  let u : ℕ → (Fin (m + p) → ℝ) := fun k ↦
    Fin.addCases
      (fun l ↦ P.lambdaApprox cfg.x₀ (ρSeq (τ₀ k)) cfg.ν (xSeq (τ₀ k)) l)
      (fun j ↦ P.muApprox (ρSeq (τ₀ k)) cfg.ν (xSeq (τ₀ k)) j)
  let K : Set (Fin (m + p) → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (-C) C
  have hK_cpt : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hu_mem : ∀ k, u k ∈ K := fun k i _ ↦ by
    cases i using Fin.addCases with
    | left l => simpa [u, Set.mem_Icc, ← abs_le] using hC_lam l k
    | right j => simpa [u, Set.mem_Icc, ← abs_le] using hC_mu j k
  obtain ⟨zStar, -, θ, hθ_mono, hz_lim⟩ := hK_cpt.tendsto_subseq hu_mem
  let τ : ℕ → ℕ := τ₀ ∘ θ
  have hτ_mono : StrictMono τ := hτ₀_mono.comp hθ_mono
  have hτ_Krho : ∀ k, τ k ∈ Krho ρSeq := fun k ↦ hτ₀_Krho (θ k)
  have hxτ_tend : Filter.Tendsto (xSeq ∘ τ) Filter.atTop (nhds xStar) :=
    hxτ₀_tend.comp hθ_mono.tendsto_atTop
  have hD_const : ∀ k, cfg.D (τ k) = DStar := fun k ↦ hD_const0 (θ k)
  let lamStar : Fin m → ℝ := fun l ↦ zStar (Fin.castAdd p l)
  let muStar : Fin p → ℝ := fun j ↦ zStar (Fin.natAdd m j)
  have hlam_lim : ∀ l : Fin m, Filter.Tendsto
      (fun k ↦ P.lambdaApprox cfg.x₀ (ρSeq (τ k)) cfg.ν (xSeq (τ k)) l)
      Filter.atTop (nhds (lamStar l)) := fun l ↦ by
    simpa [u, τ, lamStar, Fin.addCases_left] using (tendsto_pi_nhds.1 hz_lim) (Fin.castAdd p l)
  have hmu_lim : ∀ j : Fin p, Filter.Tendsto
      (fun k ↦ P.muApprox (ρSeq (τ k)) cfg.ν (xSeq (τ k)) j)
      Filter.atTop (nhds (muStar j)) := fun j ↦ by
    simpa [u, τ, muStar, Fin.addCases_right] using (tendsto_pi_nhds.1 hz_lim) (Fin.natAdd m j)
  obtain ⟨hxStar_poly, hxStar_omegaInt⟩ := limit_mem_polyhedron_inter_omegaInt hSeq hReg hxτ_tend
  obtain ⟨hρ_tend, -⟩ := tendsto_subseq_of_subset_Krho hSeq hComp hReg hτ_mono hτ_Krho
  have hν1_pos : 0 < cfg.ν - 1 := sub_pos.2 cfg.hν_gt_one
  have hρ_rpow_tend : Filter.Tendsto (fun k ↦ (ρSeq (τ k)) ^ (cfg.ν - 1))
      Filter.atTop (nhds 0) := by
    have hc : Continuous (fun r : ℝ ↦ r ^ (cfg.ν - 1)) :=
      continuous_id.rpow_const fun _ ↦ Or.inr hν1_pos.le
    simpa [Function.comp_def, Real.zero_rpow hν1_pos.ne'] using (hc.tendsto 0).comp hρ_tend
  have hxStar_ineq : ∀ l : Fin m, P.ineq l xStar ≤ 0 := by
    intro l
    by_cases hl : l ∈ P.Gint cfg.x₀
    · exact hxStar_omegaInt l hl
    · have hl_ext : l ∈ P.Gext cfg.x₀ := (P.not_mem_Gint_iff_mem_Gext cfg.x₀).1 hl
      have ht1 : Filter.Tendsto
          (fun k ↦ cfg.ν * (max (P.ineq l (xSeq (τ k))) 0) ^ (cfg.ν - 1))
          Filter.atTop (nhds 0) := by
        have hmul : Filter.Tendsto
            (fun k ↦ P.lambdaApprox cfg.x₀ (ρSeq (τ k)) cfg.ν (xSeq (τ k)) l *
              (ρSeq (τ k)) ^ (cfg.ν - 1))
            Filter.atTop (nhds (lamStar l * 0)) := (hlam_lim l).mul hρ_rpow_tend
        rw [mul_zero] at hmul
        refine hmul.congr fun k ↦ ?_
        have hρ_pos : 0 < ρSeq (τ k) := hSeq.ρSeq_pos (τ k)
        have hpow_ne : (ρSeq (τ k)) ^ (cfg.ν - 1) ≠ 0 :=
          (Real.rpow_pos_of_pos hρ_pos _).ne'
        rw [P.lambdaApprox_of_mem_Gext _ _ _ hl_ext,
          Real.div_rpow (le_max_right _ _) hρ_pos.le]
        field_simp [hpow_ne]
      have ht2 : Filter.Tendsto
          (fun k ↦ cfg.ν * (max (P.ineq l (xSeq (τ k))) 0) ^ (cfg.ν - 1))
          Filter.atTop (nhds (cfg.ν * (max (P.ineq l xStar) 0) ^ (cfg.ν - 1))) := by
        have hc : Continuous (fun t : ℝ ↦ cfg.ν * (max t 0) ^ (cfg.ν - 1)) :=
          continuous_const.mul ((continuous_id.max continuous_const).rpow_const
            fun _ ↦ Or.inr hν1_pos.le)
        exact ((hc.tendsto (P.ineq l xStar)).comp
          ((hReg.continuous_ineq l).tendsto xStar)).comp hxτ_tend
      have heq0 : cfg.ν * (max (P.ineq l xStar) 0) ^ (cfg.ν - 1) = 0 :=
        tendsto_nhds_unique ht2 ht1
      have hpow0 : (max (P.ineq l xStar) 0) ^ (cfg.ν - 1) = 0 :=
        (mul_eq_zero.1 heq0).resolve_left cfg.hν_pos.ne'
      by_contra hnot
      push Not at hnot
      have hpos : 0 < max (P.ineq l xStar) 0 := lt_max_of_lt_left hnot
      exact (Real.rpow_pos_of_pos hpos (cfg.ν - 1)).ne' hpow0
  have hxStar_eq : ∀ j : Fin p, P.eqCon j xStar = 0 := by
    intro j
    have ht1 : Filter.Tendsto
        (fun k ↦ cfg.ν * (Real.sign (P.eqCon j (xSeq (τ k))) *
          |P.eqCon j (xSeq (τ k))| ^ (cfg.ν - 1)))
        Filter.atTop (nhds 0) := by
      have hmul : Filter.Tendsto
          (fun k ↦ P.muApprox (ρSeq (τ k)) cfg.ν (xSeq (τ k)) j *
            (ρSeq (τ k)) ^ (cfg.ν - 1))
          Filter.atTop (nhds (muStar j * 0)) := (hmu_lim j).mul hρ_rpow_tend
      rw [mul_zero] at hmul
      refine hmul.congr fun k ↦ ?_
      have hρ_pos : 0 < ρSeq (τ k) := hSeq.ρSeq_pos (τ k)
      have hpow_ne : (ρSeq (τ k)) ^ (cfg.ν - 1) ≠ 0 :=
        (Real.rpow_pos_of_pos hρ_pos _).ne'
      rw [ProblemP.muApprox_def, Real.div_rpow (abs_nonneg _) hρ_pos.le]
      field_simp [hpow_ne]
    have ht2 : Filter.Tendsto
        (fun k ↦ cfg.ν * (Real.sign (P.eqCon j (xSeq (τ k))) *
          |P.eqCon j (xSeq (τ k))| ^ (cfg.ν - 1)))
        Filter.atTop
        (nhds (cfg.ν * (Real.sign (P.eqCon j xStar) * |P.eqCon j xStar| ^ (cfg.ν - 1)))) :=
      (((continuous_const.mul (continuous_realSign_mul_abs_rpow hν1_pos)).tendsto
        (P.eqCon j xStar)).comp ((hReg.continuous_eqCon j).tendsto xStar)).comp hxτ_tend
    have heq0 : cfg.ν * (Real.sign (P.eqCon j xStar) * |P.eqCon j xStar| ^ (cfg.ν - 1)) = 0 :=
      tendsto_nhds_unique ht2 ht1
    have hprod0 : Real.sign (P.eqCon j xStar) * |P.eqCon j xStar| ^ (cfg.ν - 1) = 0 :=
      (mul_eq_zero.1 heq0).resolve_left cfg.hν_pos.ne'
    by_contra hne
    have hsign_ne : Real.sign (P.eqCon j xStar) ≠ 0 := by
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · rw [Real.sign_of_neg hneg]; norm_num
      · rw [Real.sign_of_pos hpos]; norm_num
    have hpow_ne : |P.eqCon j xStar| ^ (cfg.ν - 1) ≠ 0 :=
      (Real.rpow_pos_of_pos (abs_pos.2 hne) (cfg.ν - 1)).ne'
    exact mul_ne_zero hsign_ne hpow_ne hprod0
  have hxStar_feas : P.IsFeasible xStar := ⟨hxStar_poly, hxStar_ineq, hxStar_eq⟩
  have hlamStar_nonneg : ∀ l, 0 ≤ lamStar l := fun l ↦
    ge_of_tendsto (hlam_lim l) (Eventually.of_forall fun k ↦
      P.lambdaApprox_nonneg (hSeq.ρSeq_pos (τ k)) cfg.hν_gt_one
        (hSeq.xSeq_mem_strictOmegaInt (τ k)) l)
  have hlamStar_zero : ∀ l ∉ P.IPlus xStar, lamStar l = 0 := fun l hl ↦
    tendsto_nhds_unique (hlam_lim l)
      (tendsto_lambdaApprox_zero_of_not_mem_IPlus hSeq hComp hReg hτ_mono hτ_Krho hxτ_tend hl)
  obtain ⟨-, -, DStarAct, -, hDAct, -, hspan⟩ :=
    exists_eps_cone_stabilize hGeom hD_const hxStar_poly hxτ_tend
  obtain ⟨k₀, αHat, y, hy⟩ := exists_intermediate_points hSeq hComp hGeom hReg hτ_mono hτ_Krho
    hD_const hD_norm hxStar_poly hxτ_tend
  have hcone_ineq : ∀ d ∈ DStarAct,
      0 ≤ ⟪gradient (fun z ↦ P.lagrangian z lamStar muStar) xStar, d⟫_ℝ := by
    intro d hd
    obtain ⟨hd_D, hd_T⟩ := (hDAct d).1 hd
    obtain ⟨-, -, hy_strict, hy_dist, hgrad_ineq, hξ_tend, hy_tend⟩ := hy d hd_D hd_T
    have hlam_diff : ∀ l : Fin m, Filter.Tendsto
        (fun k ↦ P.lambdaApprox cfg.x₀ (ρSeq (τ k)) cfg.ν (y k d) l -
          P.lambdaApprox cfg.x₀ (ρSeq (τ k)) cfg.ν (xSeq (τ k)) l) Filter.atTop (nhds 0) := by
      intro l
      rw [tendsto_zero_iff_abs_tendsto_zero]
      have h := tendsto_abs_sub_lambdaApprox hSeq hComp hReg hτ_mono hτ_Krho hxτ_tend
        (Filter.eventually_atTop.2 ⟨k₀, hy_strict⟩)
        (Filter.eventually_atTop.2 ⟨k₀, hy_dist⟩) l
      simpa [Function.comp_def, abs_sub_comm] using h
    have hmu_diff : ∀ j : Fin p, Filter.Tendsto
        (fun k ↦ P.muApprox (ρSeq (τ k)) cfg.ν (y k d) j -
          P.muApprox (ρSeq (τ k)) cfg.ν (xSeq (τ k)) j) Filter.atTop (nhds 0) := by
      intro j
      rw [tendsto_zero_iff_abs_tendsto_zero]
      have h := tendsto_abs_sub_muApprox hSeq hComp hReg hτ_mono hτ_Krho hxτ_tend
        (Filter.eventually_atTop.2 ⟨k₀, hy_dist⟩) j
      simpa [Function.comp_def, abs_sub_comm] using h
    have hf_lim : Filter.Tendsto (fun k ↦ gradient P.obj (y k d))
        Filter.atTop (nhds (gradient P.obj xStar)) :=
      (hReg.continuous_gradient_obj.tendsto xStar).comp hy_tend
    have hg_lim : ∀ l, Filter.Tendsto (fun k ↦ gradient (P.ineq l) (y k d))
        Filter.atTop (nhds (gradient (P.ineq l) xStar)) := fun l ↦
      ((hReg.continuous_gradient_ineq l).tendsto xStar).comp hy_tend
    have hh_lim : ∀ j, Filter.Tendsto (fun k ↦ gradient (P.eqCon j) (y k d))
        Filter.atTop (nhds (gradient (P.eqCon j) xStar)) := fun j ↦
      ((hReg.continuous_gradient_eqCon j).tendsto xStar).comp hy_tend
    have hgrad_L : gradient (fun z ↦ P.lagrangian z lamStar muStar) xStar =
        gradient P.obj xStar + ∑ l : Fin m, lamStar l • gradient (P.ineq l) xStar +
          ∑ j : Fin p, muStar j • gradient (P.eqCon j) xStar :=
      P.gradient_lagrangian lamStar muStar (hReg.differentiable_obj xStar)
        (fun l ↦ hReg.differentiable_ineq l xStar) (fun j ↦ hReg.differentiable_eqCon j xStar)
    have hrhs_tend : Filter.Tendsto
        (fun k ↦ ⟪gradient (P.meritReal cfg.x₀ (ρSeq (τ k)) cfg.ν) (y k d), d⟫_ℝ)
        Filter.atTop
        (nhds ⟪gradient (fun z ↦ P.lagrangian z lamStar muStar) xStar, d⟫_ℝ) := by
      have hvec : Filter.Tendsto
          (fun k ↦ gradient P.obj (y k d) +
            ∑ l : Fin m, P.lambdaApprox cfg.x₀ (ρSeq (τ k)) cfg.ν (xSeq (τ k)) l •
              gradient (P.ineq l) (y k d) +
            ∑ l : Fin m, (P.lambdaApprox cfg.x₀ (ρSeq (τ k)) cfg.ν (y k d) l -
              P.lambdaApprox cfg.x₀ (ρSeq (τ k)) cfg.ν (xSeq (τ k)) l) •
              gradient (P.ineq l) (y k d) +
            ∑ j : Fin p, P.muApprox (ρSeq (τ k)) cfg.ν (xSeq (τ k)) j •
              gradient (P.eqCon j) (y k d) +
            ∑ j : Fin p, (P.muApprox (ρSeq (τ k)) cfg.ν (y k d) j -
              P.muApprox (ρSeq (τ k)) cfg.ν (xSeq (τ k)) j) •
              gradient (P.eqCon j) (y k d))
          Filter.atTop (nhds (gradient (fun z ↦ P.lagrangian z lamStar muStar) xStar)) := by
        have h2 : Filter.Tendsto
            (fun k ↦ ∑ l : Fin m, P.lambdaApprox cfg.x₀ (ρSeq (τ k)) cfg.ν (xSeq (τ k)) l •
              gradient (P.ineq l) (y k d))
            Filter.atTop (nhds (∑ l : Fin m, lamStar l • gradient (P.ineq l) xStar)) :=
          tendsto_finsetSum Finset.univ fun l _ ↦ (hlam_lim l).smul (hg_lim l)
        have h3 : Filter.Tendsto
            (fun k ↦ ∑ l : Fin m, (P.lambdaApprox cfg.x₀ (ρSeq (τ k)) cfg.ν (y k d) l -
              P.lambdaApprox cfg.x₀ (ρSeq (τ k)) cfg.ν (xSeq (τ k)) l) •
              gradient (P.ineq l) (y k d))
            Filter.atTop (nhds 0) := by
          simpa using tendsto_finsetSum Finset.univ fun l _ ↦ (hlam_diff l).smul (hg_lim l)
        have h4 : Filter.Tendsto
            (fun k ↦ ∑ j : Fin p, P.muApprox (ρSeq (τ k)) cfg.ν (xSeq (τ k)) j •
              gradient (P.eqCon j) (y k d))
            Filter.atTop (nhds (∑ j : Fin p, muStar j • gradient (P.eqCon j) xStar)) :=
          tendsto_finsetSum Finset.univ fun j _ ↦ (hmu_lim j).smul (hh_lim j)
        have h5 : Filter.Tendsto
            (fun k ↦ ∑ j : Fin p, (P.muApprox (ρSeq (τ k)) cfg.ν (y k d) j -
              P.muApprox (ρSeq (τ k)) cfg.ν (xSeq (τ k)) j) •
              gradient (P.eqCon j) (y k d))
            Filter.atTop (nhds 0) := by
          simpa using tendsto_finsetSum Finset.univ fun j _ ↦ (hmu_diff j).smul (hh_lim j)
        rw [hgrad_L]
        simpa using (((hf_lim.add h2).add h3).add h4).add h5
      refine (hvec.inner tendsto_const_nhds).congr' ?_
      filter_upwards [Filter.eventually_ge_atTop k₀] with k hk
      rw [P.gradient_meritReal_split cfg.x₀ hReg (hSeq.ρSeq_pos (τ k)) cfg.hν_gt_one
        (x := xSeq (τ k)) (hy_strict k hk)]
    have hlhs_tend : Filter.Tendsto (fun k ↦ -(cfg.ξ (αHat k d) / αHat k d))
        Filter.atTop (nhds 0) := by
      simpa using hξ_tend.neg
    exact le_of_tendsto_of_tendsto hlhs_tend hrhs_tend
      (Filter.eventually_atTop.2 ⟨k₀, hgrad_ineq⟩)
  refine P.isStationaryPoint_of_tangentCone_of_not_mem_IPlus (μ := muStar) hxStar_feas
    hlamStar_nonneg hlamStar_zero fun d hd ↦ ?_
  obtain ⟨c, hc0, rfl⟩ := hspan d hd
  rw [inner_sum]
  refine Finset.sum_nonneg fun v hv ↦ ?_
  rw [real_inner_smul_right]
  exact mul_nonneg (hc0 v) (hcone_ineq v hv)

/-- Main convergence theorem for Algorithm LOG-DS: under compactness, geometry, and `C¹`
regularity assumptions, any cluster point of the path-following subsequence `{x_k}_{k ∈ K_ρ}`
satisfying MFCQ is a KKT stationary point of `P`. -/
theorem main_theorem (hSeq : IsLOGDSSeq P cfg xSeq αSeq ρSeq)
    (hComp : P.IsCompactAssumption cfg.x₀) (hGeom : P.IsGeometryAssumption xSeq cfg.D)
    (hReg : P.IsRegularProblem) {xStar : EuclideanSpace ℝ (Fin n)}
    (hxStar_cluster : MapClusterPt xStar (Filter.atTop ⊓ Filter.principal (Krho ρSeq)) xSeq)
    (hmfcq : P.HasMFCQ xStar) :
    P.IsStationaryPoint xStar := by
  have hfreq : ∀ (r : ℝ) (hr : 0 < r) (N : ℕ),
      ∃ k ≥ N, k ∈ Krho ρSeq ∧ dist (xSeq k) xStar < r := by
    intro r hr N
    have hmem : Metric.ball xStar r ∈ 𝓝 xStar := Metric.ball_mem_nhds xStar hr
    have hf := (mapClusterPt_iff_frequently.1 hxStar_cluster) (Metric.ball xStar r) hmem
    by_contra hnot
    push Not at hnot
    have hsub : Set.Ici N ∩ Krho ρSeq ⊆ {k | xSeq k ∉ Metric.ball xStar r} := by
      rintro k ⟨hkN, hkS⟩ hkball
      exact absurd (Metric.mem_ball.1 hkball) (not_lt.2 (hnot k hkN hkS))
    have hset : Set.Ici N ∩ Krho ρSeq ∈ Filter.atTop ⊓ Filter.principal (Krho ρSeq) :=
      Filter.inter_mem (Filter.mem_inf_of_left (Filter.mem_atTop N))
        (Filter.mem_inf_of_right (Filter.mem_principal_self _))
    exact hf (Filter.mem_of_superset hset hsub)
  let nextStep : ℕ → ℕ → ℕ := fun k bound ↦
    (hfreq (1 / ((k : ℝ) + 1)) (by positivity) bound).choose
  have hnext_spec : ∀ (k bound : ℕ), bound ≤ nextStep k bound ∧ nextStep k bound ∈ Krho ρSeq ∧
      dist (xSeq (nextStep k bound)) xStar < 1 / ((k : ℝ) + 1) := fun k bound ↦
    (hfreq (1 / ((k : ℝ) + 1)) (by positivity) bound).choose_spec
  let σ : ℕ → ℕ := Nat.rec (nextStep 0 0) fun k prev ↦ nextStep (k + 1) (prev + 1)
  have hσ_mono : StrictMono σ :=
    strictMono_nat_of_lt_succ fun k ↦ Nat.lt_of_succ_le (hnext_spec (k + 1) (σ k + 1)).1
  have hσ_sub : ∀ k, σ k ∈ Krho ρSeq := fun k ↦ by
    cases k with
    | zero => exact (hnext_spec 0 0).2.1
    | succ k => exact (hnext_spec (k + 1) (σ k + 1)).2.1
  have hσ_dist : ∀ k, dist (xSeq (σ k)) xStar < 1 / ((k : ℝ) + 1) := fun k ↦ by
    cases k with
    | zero => exact (hnext_spec 0 0).2.2
    | succ k => exact (hnext_spec (k + 1) (σ k + 1)).2.2
  have hx_tend : Filter.Tendsto (xSeq ∘ σ) Filter.atTop (nhds xStar) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun _ ↦ dist_nonneg) fun k ↦ (hσ_dist k).le
  exact main_theorem_subseq hSeq hComp hGeom hReg hσ_mono hσ_sub hx_tend hmfcq

/-- Under `IsCompactAssumption` and `IsRegularProblem`, the path-following sequence
`{x_k}_{k ∈ K_ρ}` admits at least one cluster point in `P.polyhedron ∩ P.omegaInt cfg.x₀`. -/
theorem exists_clusterPt_Krho (hSeq : IsLOGDSSeq P cfg xSeq αSeq ρSeq)
    (hComp : P.IsCompactAssumption cfg.x₀) (hReg : P.IsRegularProblem) :
    ∃ xStar ∈ P.polyhedron ∩ P.omegaInt cfg.x₀,
      MapClusterPt xStar (Filter.atTop ⊓ Filter.principal (Krho ρSeq)) xSeq := by
  obtain ⟨hKrho_inf, -, -⟩ := theorem_convergence_eps hSeq hComp hReg
  have hfreq : ∃ᶠ k in Filter.atTop, k ∈ Krho ρSeq := by
    rw [Filter.frequently_atTop]
    intro N
    obtain ⟨k, hk_mem, hk_gt⟩ := hKrho_inf.exists_gt N
    exact ⟨k, hk_gt.le, hk_mem⟩
  obtain ⟨φ, hφ_mono, hφ⟩ := Filter.extraction_of_frequently_atTop hfreq
  obtain ⟨xStar, hxStar_mem, ψ, hψ_mono, hx_tend⟩ := hComp.2.tendsto_subseq
    fun k ↦ ⟨hSeq.xSeq_mem_polyhedron (φ k), hSeq.xSeq_mem_omegaInt (φ k)⟩
  refine ⟨xStar, hxStar_mem, ?_⟩
  let σ : ℕ → ℕ := φ ∘ ψ
  have hσ_tend : Filter.Tendsto σ Filter.atTop (Filter.atTop ⊓ Filter.principal (Krho ρSeq)) :=
    Filter.tendsto_inf.2 ⟨(hφ_mono.comp hψ_mono).tendsto_atTop,
      Filter.tendsto_principal.2 (Eventually.of_forall fun k ↦ hφ (ψ k))⟩
  exact (hx_tend.mapClusterPt).of_comp hσ_tend

end MainTheorem

end Papers.arxiv_2407_21634
