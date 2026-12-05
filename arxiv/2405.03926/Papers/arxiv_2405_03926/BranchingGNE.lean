module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiyoung Choi, Jiawang Nie, Xindong Tang,
   Suhan Zhong, "Generalized Nash equilibrium problems with quasi-linear constraints",
   arXiv:2405.03926, https://arxiv.org/abs/2405.03926. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.SingularNormal
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2405_03926.BranchingDefs
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.EReal.Operations
import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Branching Polynomial Optimization Algorithms for Quasi-Linear GNEPs

This module formalizes Section 4 of `arXiv:2405.03926` for finding all generalized Nash
equilibria (GNEs) in each KKT branch slice `𝒦_J` and across the full KKT set `𝒦`, proved under
standard Lean axioms:

- **Initial KKT POP `(4.1)` and Theorem 4.1**: feasibility/emptiness equivalence, minimizer
  existence for `Θ ≻ 0`, almost-everywhere uniqueness of the minimizer over `QuadCoeffSpace`,
  and membership in `𝒦_J`, `𝒦`, and (in the convex case) `𝒮`.
- **GNE verification `(4.2)`**: `EReal`-valued verification infimum `verifyOptValEReal` guarding
  against `Real.sInf` totalization on unbounded-below nonconvex player subproblems, together with
  its finite-value bridge to `(G.verifyGNEPOP i u).optVal`.
- **Isolated-point gap `(4.3)`–`(4.4)` and step-size maximization `(4.7)`**: existence of positive
  branching gaps at isolated points, `branchMinPOP` existence/infeasibility dichotomy, attainment
  and `-optVal` bridge for `branchMaxPOP`, and the `thetaMaxVal` dichotomy.
- **Branching trace, Algorithm 4.2 (`algPLMEJ`), Proposition 4.3, Theorem 4.4, Algorithm 4.5
  (`algPLMEAll`), and Theorem 4.6**: strict monotonicity, value exhaustion and repaired set
  exhaustion for Proposition 4.3(i), strict step bounds for Proposition 4.3(ii), countable
  isolated-point exhaustion via `Convex.ae_subsingleton_innerSupportArgmin_exhaust` for
  Proposition 4.3(iii), and almost-everywhere finite termination and exact recovery of
  `𝒦_J ∩ 𝒮` and `𝒮` under finiteness of `𝒦_J` or `𝒦`.
- **Errata witness for Proposition 4.3(i)**: an explicit one-player nonconvex GNEP where a
  2-point branching trace exhausts `𝒦_J` yet includes a local maximizer outside `𝒮`.

## Source correspondence

- `main.tex`, Section 4 (`eq:findfirstKKT`, Theorem 4.1,
  `eq:verifyGNE`, `eq:correct_delta`, `eq:branch_delta`, `uj:order`, `range:dt`, `theta>=uj`,
  `eq:branch_max`, Algorithm `alg:pLME_J`, Proposition `prop:iso_u`, Theorem `tm:allinJ`,
  Algorithm `alg:pLME_all`, Theorem `tm:all`, lines 970–1383).

## Formalization Notes

- Proposition 4.3(i) (`prop:iso_u`, line 1193) asserts that the raw accumulated sequence
  `S_J = {u^{(1)}, ..., u^{(j)}}` equals the set of all GNEs in `𝒦_J`, which fails for
  nonconvex GNEPs when `S_J` contains a non-GNE KKT point (demonstrated by
  `prop4_3CounterexampleGNEP` and repaired by filtering via `traceGNESet`).
- Proposition 4.3(iii) (`prop:iso_u`, line 1205) requires no ties of `θ_Θ` on `𝒦_J` at visited
  levels, which holds for almost every `Θ ≻ 0` simultaneously with step-size existence.
-/

public section

namespace Papers.arxiv_2405_03926

open Matrix Topology

/-! ### Initial KKT optimization problem and KKT/GNE membership -/

/-- The initial KKT optimization problem is infeasible if and only if the slice `𝒦_J` is empty. -/
theorem firstKKTPOP_infeasible_iff_kktSlice_eq_empty {N : ℕ} {n m : Fin N → ℕ}
    (G : QuasiLinearGNEP N n m) (J : LabelTuple N m)
    (Θ : Matrix (AugStrategyIdx N n) (AugStrategyIdx N n) ℝ) :
    (G.firstKKTPOP J Θ).feasibleSet = ∅ ↔ G.kktSlice J = ∅ := by
  constructor
  · intro hempty; ext x; simp only [Set.mem_empty_iff_false, iff_false]; intro hx
    have hmem : flatStrategy x ∈ (G.firstKKTPOP J Θ).feasibleSet := by
      rw [mem_feasibleSet_firstKKTPOP_iff, unflatStrategy_flatStrategy]; exact hx
    exact (by rw [hempty] at hmem; exact hmem)
  · intro hempty; ext z; simp only [Set.mem_empty_iff_false, iff_false]; intro hz
    have hmem := mem_feasibleSet_firstKKTPOP_iff.mp hz; rw [hempty] at hmem; exact hmem

/-- When the initial KKT optimization problem is infeasible, `𝒦_J ∩ 𝒦` is empty. -/
theorem kktSlice_inter_kktSet_eq_empty_of_firstKKTPOP_infeasible {N : ℕ} {n m : Fin N → ℕ}
    {G : QuasiLinearGNEP N n m} {J : LabelTuple N m}
    {Θ : Matrix (AugStrategyIdx N n) (AugStrategyIdx N n) ℝ}
    (hempty : (G.firstKKTPOP J Θ).feasibleSet = ∅) :
    G.kktSlice J ∩ G.kktSet = ∅ := by
  rw [(firstKKTPOP_infeasible_iff_kktSlice_eq_empty G J Θ).mp hempty, Set.empty_inter]

/-- When the initial KKT optimization problem is infeasible, `𝒦_J ∩ 𝒮` is empty. -/
theorem kktSlice_inter_gneSet_eq_empty_of_firstKKTPOP_infeasible {N : ℕ} {n m : Fin N → ℕ}
    {G : QuasiLinearGNEP N n m} {J : LabelTuple N m}
    {Θ : Matrix (AugStrategyIdx N n) (AugStrategyIdx N n) ℝ}
    (hempty : (G.firstKKTPOP J Θ).feasibleSet = ∅) :
    G.kktSlice J ∩ G.gneSet = ∅ := by
  rw [(firstKKTPOP_infeasible_iff_kktSlice_eq_empty G J Θ).mp hempty, Set.empty_inter]

/-- When `Θ` is positive definite and `𝒦_J` is nonempty, the initial KKT POP admits a global
minimizer. -/
theorem exists_isMinimizer_firstKKTPOP_of_posDef {N : ℕ} {n m : Fin N → ℕ}
    {G : QuasiLinearGNEP N n m} {J : LabelTuple N m}
    {Θ : Matrix (AugStrategyIdx N n) (AugStrategyIdx N n) ℝ}
    (hΘ : Θ.PosDef) (hne : (G.kktSlice J).Nonempty) :
    ∃ u : StrategyProfile N n, (G.firstKKTPOP J Θ).IsMinimizer (flatStrategy u) := by
  obtain ⟨u, hu_mem, hu_min⟩ :=
    exists_isMinOn_thetaEval_of_isClosed (isClosed_kktSlice G J) hne hΘ
  refine ⟨u, PolyOptProblem.isMinimizer_iff.mpr ⟨?_, fun w hw ↦ ?_⟩⟩
  · rwa [mem_feasibleSet_firstKKTPOP_iff, unflatStrategy_flatStrategy]
  · simpa [eval_thetaPoly, eval_thetaPoly_flat] using
      hu_min (unflatStrategy w) (mem_feasibleSet_firstKKTPOP_iff.mp hw)

/-- For Lebesgue-almost every quadratic coefficient vector `θ` in the positive-definite cone,
the initial KKT POP has at most one global minimizer. -/
theorem ae_subsingleton_minimizers_firstKKTPOP {N : ℕ} {n m : Fin N → ℕ}
    (G : QuasiLinearGNEP N n m) (J : LabelTuple N m) :
    ∀ᵐ θ : QuadCoeffSpace N n ∂MeasureTheory.volume,
      (symmMatOfQuadCoeffs θ).PosDef →
        {z | (G.firstKKTPOP J (symmMatOfQuadCoeffs θ)).IsMinimizer z}.Subsingleton := by
  let B : ℕ → Set (StrategyProfile N n) := fun R ↦ {x | thetaEval 1 x ≤ (R : ℝ)}
  have hexh := Convex.ae_subsingleton_innerSupportArgmin_exhaust
    (μ := MeasureTheory.volume) (isClosed_kktSlice G J)
    (fun R ↦ isCompact_thetaEval_sublevel Matrix.PosDef.one (R : ℝ))
    (quadFeatureVec (N := N) (n := n)) continuous_quadFeatureVec
  filter_upwards [hexh] with θ hθ _ z₁ hz₁ z₂ hz₂
  let Θ := symmMatOfQuadCoeffs θ
  let x₁ := unflatStrategy z₁
  let x₂ := unflatStrategy z₂
  have hx₁ : x₁ ∈ G.kktSlice J :=
    mem_feasibleSet_firstKKTPOP_iff.mp (PolyOptProblem.isMinimizer_iff.mp hz₁).1
  have hx₂ : x₂ ∈ G.kktSlice J :=
    mem_feasibleSet_firstKKTPOP_iff.mp (PolyOptProblem.isMinimizer_iff.mp hz₂).1
  obtain ⟨R, hR⟩ := exists_nat_ge (max (thetaEval 1 x₁) (thetaEval 1 x₂))
  let F₀ : Finset (StrategyProfile N n) := ∅
  let S : Set (QuadCoeffSpace N n) :=
    quadFeatureVec '' ((G.kktSlice J ∩ B R) \ (F₀ : Set (StrategyProfile N n)))
  have hne : S.Nonempty :=
    ⟨quadFeatureVec x₁, x₁, ⟨⟨hx₁, (le_max_left _ _).trans hR⟩, by simp [F₀]⟩, rfl⟩
  have hsub := hθ R F₀ (by simp [F₀]) hne
  have hmin_le : ∀ z, (G.firstKKTPOP J Θ).IsMinimizer z → ∀ y ∈ S,
      inner ℝ θ (quadFeatureVec (unflatStrategy z)) ≤ inner ℝ θ y := by
    rintro z hz _ ⟨x, hx, rfl⟩
    rw [inner_quadFeatureVec_right, inner_quadFeatureVec_right]
    have hx_feas : flatStrategy x ∈ (G.firstKKTPOP J Θ).feasibleSet := by
      rw [mem_feasibleSet_firstKKTPOP_iff, unflatStrategy_flatStrategy]; exact hx.1.1
    simpa [eval_thetaPoly, eval_thetaPoly_flat] using
      (PolyOptProblem.isMinimizer_iff.mp hz).2 (flatStrategy x) hx_feas
  have hinf_eq : ∀ z, (G.firstKKTPOP J Θ).IsMinimizer z → unflatStrategy z ∈ G.kktSlice J ∩ B R →
      quadFeatureVec (unflatStrategy z) ∈ Convex.innerSupportArgmin S θ := by
    intro z hz hmem
    refine Convex.mem_innerSupportArgmin_iff.mpr
      ⟨⟨unflatStrategy z, ⟨hmem, by simp [F₀]⟩, rfl⟩, le_antisymm ?_ ?_⟩
    · refine le_csInf (hne.image _) ?_; rintro _ ⟨y, hy, rfl⟩; exact hmin_le z hz y hy
    · exact csInf_le ⟨inner ℝ θ (quadFeatureVec (unflatStrategy z)),
        by rintro _ ⟨y, hy, rfl⟩; exact hmin_le z hz y hy⟩
        ⟨quadFeatureVec (unflatStrategy z), ⟨unflatStrategy z, ⟨hmem, by simp [F₀]⟩, rfl⟩, rfl⟩
  have hx_eq : x₁ = x₂ := quadFeatureVec_injective
    (hsub (hinf_eq z₁ hz₁ ⟨hx₁, (le_max_left _ _).trans hR⟩)
      (hinf_eq z₂ hz₂ ⟨hx₂, (le_max_right _ _).trans hR⟩))
  simpa [x₁, x₂] using congrArg flatStrategy hx_eq

/-- Every global minimizer of the initial KKT POP belongs to the branch KKT slice `𝒦_J`. -/
theorem firstKKTPOP_isMinimizer_mem_kktSlice {N : ℕ} {n m : Fin N → ℕ}
    {G : QuasiLinearGNEP N n m} {J : LabelTuple N m}
    {Θ : Matrix (AugStrategyIdx N n) (AugStrategyIdx N n) ℝ}
    {z : StrategyIdx N n → ℝ} (hz : (G.firstKKTPOP J Θ).IsMinimizer z) :
    unflatStrategy z ∈ G.kktSlice J :=
  mem_feasibleSet_firstKKTPOP_iff.mp (PolyOptProblem.isMinimizer_iff.mp hz).1

/-- Every global minimizer of the initial KKT POP is a KKT point of `G`. -/
theorem firstKKTPOP_isMinimizer_mem_kktSet {N : ℕ} {n m : Fin N → ℕ}
    {G : QuasiLinearGNEP N n m} {J : LabelTuple N m}
    {Θ : Matrix (AugStrategyIdx N n) (AugStrategyIdx N n) ℝ}
    {z : StrategyIdx N n → ℝ} (hz : (G.firstKKTPOP J Θ).IsMinimizer z) :
    unflatStrategy z ∈ G.kktSet :=
  kktSlice_subset_kktSet G J (firstKKTPOP_isMinimizer_mem_kktSlice hz)

/-- For a convex quasi-linear GNEP, every global minimizer of the initial KKT POP is a GNE. -/
theorem firstKKTPOP_isMinimizer_isGNE_of_isConvexGNEP {N : ℕ} {n m : Fin N → ℕ}
    {G : QuasiLinearGNEP N n m} {J : LabelTuple N m}
    {Θ : Matrix (AugStrategyIdx N n) (AugStrategyIdx N n) ℝ}
    (hcvx : G.IsConvexGNEP) {z : StrategyIdx N n → ℝ}
    (hz : (G.firstKKTPOP J Θ).IsMinimizer z) :
    G.IsGNE (unflatStrategy z) :=
  isGNE_of_mem_kktSet_of_isConvexGNEP hcvx (firstKKTPOP_isMinimizer_mem_kktSet hz)

/-- Combined characterization of the initial KKT POP: infeasibility implies `𝒦_J = ∅`, while
every minimizer lies in `𝒦_J` and `𝒦` and is a GNE whenever the GNEP is convex. -/
theorem firstKKTPOP_dichotomy {N : ℕ} {n m : Fin N → ℕ}
    (G : QuasiLinearGNEP N n m) (J : LabelTuple N m)
    (Θ : Matrix (AugStrategyIdx N n) (AugStrategyIdx N n) ℝ) :
    ((G.firstKKTPOP J Θ).feasibleSet = ∅ → G.kktSlice J = ∅) ∧
      (∀ z, (G.firstKKTPOP J Θ).IsMinimizer z →
        unflatStrategy z ∈ G.kktSlice J ∧ unflatStrategy z ∈ G.kktSet ∧
          (G.IsConvexGNEP → G.IsGNE (unflatStrategy z))) :=
  ⟨fun h ↦ (firstKKTPOP_infeasible_iff_kktSlice_eq_empty G J Θ).mp h,
    fun _ hz ↦ ⟨firstKKTPOP_isMinimizer_mem_kktSlice hz,
      firstKKTPOP_isMinimizer_mem_kktSet hz,
      fun hcvx ↦ firstKKTPOP_isMinimizer_isGNE_of_isConvexGNEP hcvx hz⟩⟩

/-! ### GNE verification in extended reals -/

/-- Extended-real optimal value `⨅ ξ ∈ X_i(u_{-i}), (f_i(ξ, u_{-i}) - f_i(u))` of player `i`'s
GNE verification subproblem, guarding against `Real.sInf` totalization to `0` when unbounded
below. -/
noncomputable def QuasiLinearGNEP.verifyOptValEReal {N : ℕ} {n m : Fin N → ℕ}
    (G : QuasiLinearGNEP N n m) (i : Fin N) (u : StrategyProfile N n) : EReal :=
  ⨅ xi ∈ G.playerFeasibleSet i u, (G.verifyGap i u xi : EReal)

/-- Definitional unfolding of `QuasiLinearGNEP.verifyOptValEReal`. -/
theorem verifyOptValEReal_def {N : ℕ} {n m : Fin N → ℕ} (G : QuasiLinearGNEP N n m)
    (i : Fin N) (u : StrategyProfile N n) :
    G.verifyOptValEReal i u = ⨅ xi ∈ G.playerFeasibleSet i u, (G.verifyGap i u xi : EReal) := by
  rfl

/-- Unconditional GNE verification criterion: a feasible profile `u ∈ X` is a GNE if and only if
every player's extended-real verification infimum is nonnegative. -/
theorem isGNE_iff_forall_verifyOptValEReal_nonneg {N : ℕ} {n m : Fin N → ℕ}
    {G : QuasiLinearGNEP N n m} {u : StrategyProfile N n} (hu : u ∈ G.feasibleSet) :
    G.IsGNE u ↔ ∀ i, (0 : EReal) ≤ G.verifyOptValEReal i u := by
  rw [isGNE_iff_forall_verifyGap_nonneg hu]
  refine forall_congr' fun i ↦ ?_
  simp only [verifyOptValEReal_def, le_iInf_iff, EReal.coe_nonneg]

/-- When player `i`'s verification problem is feasible and bounded below, `verifyOptValEReal`
agrees with the real-valued `verifyOptVal`. -/
theorem verifyOptValEReal_eq_coe_of_bddBelow {N : ℕ} {n m : Fin N → ℕ}
    {G : QuasiLinearGNEP N n m} {i : Fin N} {u : StrategyProfile N n}
    (hne : (G.playerFeasibleSet i u).Nonempty)
    (hbdd : BddBelow (G.verifyGap i u '' G.playerFeasibleSet i u)) :
    G.verifyOptValEReal i u = (G.verifyOptVal i u : EReal) := by
  rw [verifyOptValEReal_def, verifyOptVal_def]
  refine le_antisymm ?_ ?_
  · rw [← EReal.le_of_forall_lt_iff_le]
    intro z hz; rw [EReal.coe_lt_coe_iff] at hz
    obtain ⟨y, ⟨xi, hxi, rfl⟩, hyz⟩ := exists_lt_of_csInf_lt (hne.image _) hz
    exact iInf₂_le_of_le xi hxi (EReal.coe_le_coe_iff.mpr hyz.le)
  · exact le_iInf₂ fun xi hxi ↦ EReal.coe_le_coe_iff.mpr (csInf_le hbdd ⟨xi, hxi, rfl⟩)

/-- When each player's deviation gap is bounded below on `X_i(u_{-i})`, a feasible profile `u ∈ X`
is a GNE if and only if `(G.verifyGNEPOP i u).optVal ≥ 0` for every player `i`. -/
theorem isGNE_iff_forall_optVal_verifyGNEPOP_nonneg {N : ℕ} {n m : Fin N → ℕ}
    {G : QuasiLinearGNEP N n m} {u : StrategyProfile N n} (hu : u ∈ G.feasibleSet)
    (hbdd : ∀ i, BddBelow (G.verifyGap i u '' G.playerFeasibleSet i u)) :
    G.IsGNE u ↔ ∀ i, 0 ≤ (G.verifyGNEPOP i u).optVal := by
  simp_rw [optVal_verifyGNEPOP]
  exact isGNE_iff_forall_verifyOptVal_nonneg hu hbdd

/-! ### Isolated-point gap, single-step branching, and step-size maximization -/

private lemma isClosed_sdiff_singleton_of_mem_isolatedPointsWithin {F : Type*}
    [TopologicalSpace F] {Z : Set F} (hZ : IsClosed Z) {u : F}
    (hu : u ∈ Convex.isolatedPointsWithin Z) : IsClosed (Z \ {u}) := by
  obtain ⟨-, U, hU_open, hU_eq⟩ := Convex.mem_isolatedPointsWithin_iff.mp hu
  have heq : Z \ {u} = Z ∩ Uᶜ := by
    ext y; simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_compl_iff]
    refine and_congr_right fun hyZ ↦ not_congr ⟨fun hyu ↦ ?_, fun hyU ↦ ?_⟩
    · subst hyu; have hu1 : y ∈ ({y} : Set F) := rfl; rw [← hU_eq] at hu1; exact hu1.1
    · exact Set.mem_singleton_iff.mp (hU_eq ▸ ⟨hyU, hyZ⟩)
  exact heq ▸ hZ.inter hU_open.isClosed_compl

/-- If `u` is an isolated point of `𝒦_J` and strictly minimizes `θ_Θ` on `𝒦_J`, then there
exists `δ > 0` separating `θ_Θ(u)` from `θ_Θ(x)` for all other `x ∈ 𝒦_J`. -/
theorem exists_pos_delta_le_thetaEval_of_isolated {N : ℕ} {n m : Fin N → ℕ}
    {G : QuasiLinearGNEP N n m} {J : LabelTuple N m}
    {Θ : Matrix (AugStrategyIdx N n) (AugStrategyIdx N n) ℝ} (hΘ : Θ.PosDef)
    {u : StrategyProfile N n} (hu : u ∈ Convex.isolatedPointsWithin (G.kktSlice J))
    (hstrict : ∀ x ∈ G.kktSlice J, x ≠ u → thetaEval Θ u < thetaEval Θ x) :
    ∃ δ > 0, ∀ x ∈ G.kktSlice J, x ≠ u → thetaEval Θ u + δ ≤ thetaEval Θ x := by
  by_cases hne : (G.kktSlice J \ ({u} : Set (StrategyProfile N n))).Nonempty
  · have hclosed := isClosed_sdiff_singleton_of_mem_isolatedPointsWithin (isClosed_kktSlice G J) hu
    obtain ⟨v, hv_mem, hv_min⟩ := exists_isMinOn_thetaEval_of_isClosed hclosed hne hΘ
    simp only [Set.mem_sdiff, Set.mem_singleton_iff] at hv_mem
    exact ⟨thetaEval Θ v - thetaEval Θ u, sub_pos.mpr (hstrict v hv_mem.1 hv_mem.2),
      fun x hx hxu ↦ by linarith [hv_min x ⟨hx, hxu⟩]⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    refine ⟨1, one_pos, fun x hx hxu ↦ ?_⟩
    have hx_mem : x ∈ G.kktSlice J \ ({u} : Set (StrategyProfile N n)) := ⟨hx, hxu⟩
    rw [hne] at hx_mem; exact hx_mem.elim

/-- Under the isolated-point separation condition on `δ > 0`, `branchMinPOP` is infeasible if and
only if `𝒦_J = {u}`. -/
theorem branchMinPOP_infeasible_iff_of_gap {N : ℕ} {n m : Fin N → ℕ}
    {G : QuasiLinearGNEP N n m} {J : LabelTuple N m}
    {Θ : Matrix (AugStrategyIdx N n) (AugStrategyIdx N n) ℝ}
    {u : StrategyProfile N n} {δ : ℝ} (hu : u ∈ G.kktSlice J) (hδ : 0 < δ)
    (hgap : ∀ x ∈ G.kktSlice J, x ≠ u → thetaEval Θ u + δ ≤ thetaEval Θ x) :
    (G.branchMinPOP J Θ u δ).feasibleSet = ∅ ↔ G.kktSlice J = {u} := by
  constructor
  · intro hempty
    refine Set.Subset.antisymm (fun x hx ↦ Set.mem_singleton_iff.mpr (by_contra fun hxu ↦ ?_))
      (Set.singleton_subset_iff.mpr hu)
    have hfeas : flatStrategy x ∈ (G.branchMinPOP J Θ u δ).feasibleSet := by
      rw [mem_feasibleSet_branchMinPOP_iff, unflatStrategy_flatStrategy]; exact ⟨hx, hgap x hx hxu⟩
    rw [hempty] at hfeas; exact hfeas
  · intro hsing; ext z; simp only [Set.mem_empty_iff_false, iff_false]; intro hz
    rw [mem_feasibleSet_branchMinPOP_iff] at hz
    have hzu : unflatStrategy z = u := by rw [hsing, Set.mem_singleton_iff] at hz; exact hz.1
    have hle := hz.2; rw [hzu] at hle; linarith

/-- Whenever `branchMinPOP` is feasible and `Θ` is positive definite, it admits a global
minimizer. -/
theorem exists_isMinimizer_branchMinPOP_of_posDef {N : ℕ} {n m : Fin N → ℕ}
    {G : QuasiLinearGNEP N n m} {J : LabelTuple N m}
    {Θ : Matrix (AugStrategyIdx N n) (AugStrategyIdx N n) ℝ} (hΘ : Θ.PosDef)
    {u : StrategyProfile N n} {δ : ℝ}
    (hne : (G.branchMinPOP J Θ u δ).feasibleSet.Nonempty) :
    ∃ uHat : StrategyProfile N n, (G.branchMinPOP J Θ u δ).IsMinimizer (flatStrategy uHat) := by
  let S : Set (StrategyProfile N n) := {x ∈ G.kktSlice J | thetaEval Θ u + δ ≤ thetaEval Θ x}
  have hS_closed : IsClosed S :=
    (isClosed_kktSlice G J).inter (isClosed_le continuous_const (continuous_thetaEval Θ))
  obtain ⟨uHat, huHat_mem, huHat_min⟩ := exists_isMinOn_thetaEval_of_isClosed hS_closed
    (let ⟨z, hz⟩ := hne; ⟨unflatStrategy z, mem_feasibleSet_branchMinPOP_iff.mp hz⟩) hΘ
  refine ⟨uHat, PolyOptProblem.isMinimizer_iff.mpr ⟨?_, fun w hw ↦ ?_⟩⟩
  · rwa [mem_feasibleSet_branchMinPOP_iff, unflatStrategy_flatStrategy]
  · simpa [eval_thetaPoly, eval_thetaPoly_flat] using
      huHat_min (unflatStrategy w) (mem_feasibleSet_branchMinPOP_iff.mp hw)

/-- Every minimizer of `branchMinPOP` for `δ > 0` yields a new KKT point in `𝒦_J` distinct from
`u`. -/
theorem branchMinPOP_isMinimizer_props {N : ℕ} {n m : Fin N → ℕ}
    {G : QuasiLinearGNEP N n m} {J : LabelTuple N m}
    {Θ : Matrix (AugStrategyIdx N n) (AugStrategyIdx N n) ℝ}
    {u : StrategyProfile N n} {δ : ℝ} (hδ : 0 < δ) {z : StrategyIdx N n → ℝ}
    (hz : (G.branchMinPOP J Θ u δ).IsMinimizer z) :
    unflatStrategy z ∈ G.kktSlice J ∧ unflatStrategy z ∈ G.kktSet ∧
      thetaEval Θ u + δ ≤ thetaEval Θ (unflatStrategy z) ∧ unflatStrategy z ≠ u := by
  obtain ⟨hk, hle⟩ := mem_feasibleSet_branchMinPOP_iff.mp (PolyOptProblem.isMinimizer_iff.mp hz).1
  exact ⟨hk, kktSlice_subset_kktSet G J hk, hle, fun heq ↦ by rw [heq] at hle; linarith⟩

/-- Feasible slice `{x ∈ 𝒦_J | θ_Θ(x) ≤ θ_Θ(u^{(j)}) + δ}` for step-size maximization. -/
def QuasiLinearGNEP.thetaMaxSet {N : ℕ} {n m : Fin N → ℕ}
    (G : QuasiLinearGNEP N n m) (J : LabelTuple N m)
    (Θ : Matrix (AugStrategyIdx N n) (AugStrategyIdx N n) ℝ)
    (uj : StrategyProfile N n) (δ : ℝ) : Set (StrategyProfile N n) :=
  {x ∈ G.kktSlice J | thetaEval Θ x ≤ thetaEval Θ uj + δ}

/-- Definitional unfolding of `QuasiLinearGNEP.thetaMaxSet`. -/
theorem thetaMaxSet_def {N : ℕ} {n m : Fin N → ℕ} (G : QuasiLinearGNEP N n m)
    (J : LabelTuple N m) (Θ : Matrix (AugStrategyIdx N n) (AugStrategyIdx N n) ℝ)
    (uj : StrategyProfile N n) (δ : ℝ) :
    G.thetaMaxSet J Θ uj δ = {x ∈ G.kktSlice J | thetaEval Θ x ≤ thetaEval Θ uj + δ} := by
  rfl

/-- Membership criterion for `QuasiLinearGNEP.thetaMaxSet`. -/
@[simp] theorem mem_thetaMaxSet_iff {N : ℕ} {n m : Fin N → ℕ}
    {G : QuasiLinearGNEP N n m} {J : LabelTuple N m}
    {Θ : Matrix (AugStrategyIdx N n) (AugStrategyIdx N n) ℝ}
    {uj : StrategyProfile N n} {δ : ℝ} {x : StrategyProfile N n} :
    x ∈ G.thetaMaxSet J Θ uj δ ↔
      x ∈ G.kktSlice J ∧ thetaEval Θ x ≤ thetaEval Θ uj + δ := by
  rfl

/-- Optimal value `θ_max = sup { θ_Θ(x) : x ∈ 𝒦_J, θ_Θ(x) ≤ θ_Θ(u^{(j)}) + δ }`. -/
noncomputable def QuasiLinearGNEP.thetaMaxVal {N : ℕ} {n m : Fin N → ℕ}
    (G : QuasiLinearGNEP N n m) (J : LabelTuple N m)
    (Θ : Matrix (AugStrategyIdx N n) (AugStrategyIdx N n) ℝ)
    (uj : StrategyProfile N n) (δ : ℝ) : ℝ :=
  sSup (thetaEval Θ '' G.thetaMaxSet J Θ uj δ)

/-- Definitional unfolding of `QuasiLinearGNEP.thetaMaxVal`. -/
theorem thetaMaxVal_def {N : ℕ} {n m : Fin N → ℕ} (G : QuasiLinearGNEP N n m)
    (J : LabelTuple N m) (Θ : Matrix (AugStrategyIdx N n) (AugStrategyIdx N n) ℝ)
    (uj : StrategyProfile N n) (δ : ℝ) :
    G.thetaMaxVal J Θ uj δ = sSup (thetaEval Θ '' G.thetaMaxSet J Θ uj δ) := by
  rfl

/-- For `u^{(j)} ∈ 𝒦_J` and `δ ≥ 0`, `thetaMaxSet` is nonempty. -/
theorem thetaMaxSet_nonempty {N : ℕ} {n m : Fin N → ℕ} (G : QuasiLinearGNEP N n m)
    (J : LabelTuple N m) (Θ : Matrix (AugStrategyIdx N n) (AugStrategyIdx N n) ℝ)
    {uj : StrategyProfile N n} (huj : uj ∈ G.kktSlice J) {δ : ℝ} (hδ : 0 ≤ δ) :
    (G.thetaMaxSet J Θ uj δ).Nonempty :=
  ⟨uj, huj, by linarith⟩

/-- For positive definite `Θ`, `thetaMaxSet` is compact. -/
theorem isCompact_thetaMaxSet {N : ℕ} {n m : Fin N → ℕ} (G : QuasiLinearGNEP N n m)
    (J : LabelTuple N m) {Θ : Matrix (AugStrategyIdx N n) (AugStrategyIdx N n) ℝ}
    (hΘ : Θ.PosDef) (uj : StrategyProfile N n) (δ : ℝ) :
    IsCompact (G.thetaMaxSet J Θ uj δ) :=
  isCompact_kktSlice_inter_thetaEval_le G J hΘ (thetaEval Θ uj + δ)

/-- For `Θ ≻ 0`, `u^{(j)} ∈ 𝒦_J`, and `δ ≥ 0`, `θ_Θ(u^{(j)}) ≤ θ_max`. -/
theorem thetaEval_le_thetaMaxVal {N : ℕ} {n m : Fin N → ℕ} {G : QuasiLinearGNEP N n m}
    {J : LabelTuple N m} {Θ : Matrix (AugStrategyIdx N n) (AugStrategyIdx N n) ℝ}
    (hΘ : Θ.PosDef) {uj : StrategyProfile N n} (huj : uj ∈ G.kktSlice J)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    thetaEval Θ uj ≤ G.thetaMaxVal J Θ uj δ := by
  have hbdd : BddAbove (thetaEval Θ '' G.thetaMaxSet J Θ uj δ) :=
    ((isCompact_thetaMaxSet G J hΘ uj δ).image (continuous_thetaEval Θ)).bddAbove
  exact le_csSup hbdd ⟨uj, ⟨huj, by linarith⟩, rfl⟩

/-- Attainment of `thetaMaxVal` on `thetaMaxSet` when `Θ ≻ 0`, `u^{(j)} ∈ 𝒦_J`, and `δ ≥ 0`. -/
theorem exists_mem_thetaMaxSet_eq_thetaMaxVal {N : ℕ} {n m : Fin N → ℕ}
    {G : QuasiLinearGNEP N n m} {J : LabelTuple N m}
    {Θ : Matrix (AugStrategyIdx N n) (AugStrategyIdx N n) ℝ} (hΘ : Θ.PosDef)
    {uj : StrategyProfile N n} (huj : uj ∈ G.kktSlice J) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∃ x ∈ G.thetaMaxSet J Θ uj δ, thetaEval Θ x = G.thetaMaxVal J Θ uj δ := by
  have hcpt := isCompact_thetaMaxSet G J hΘ uj δ
  have hne := thetaMaxSet_nonempty G J Θ huj hδ
  obtain ⟨x, hx_mem, hx_max⟩ := hcpt.exists_isMaxOn hne (continuous_thetaEval Θ).continuousOn
  refine ⟨x, hx_mem, le_antisymm ?_ ?_⟩
  · exact le_csSup ((hcpt.image (continuous_thetaEval Θ)).bddAbove) ⟨x, hx_mem, rfl⟩
  · exact csSup_le (hne.image _) fun _ ⟨y, hy, hyEq⟩ ↦ hyEq ▸ hx_max hy

/-- When `Θ ≻ 0`, `u^{(j)} ∈ 𝒦_J`, and `δ ≥ 0`, `branchMaxPOP` admits a minimizer and
`thetaMaxVal = -(branchMaxPOP).optVal`. -/
theorem thetaMaxVal_eq_neg_optVal_branchMaxPOP {N : ℕ} {n m : Fin N → ℕ}
    {G : QuasiLinearGNEP N n m} {J : LabelTuple N m}
    {Θ : Matrix (AugStrategyIdx N n) (AugStrategyIdx N n) ℝ} (hΘ : Θ.PosDef)
    {uj : StrategyProfile N n} (huj : uj ∈ G.kktSlice J) {δ : ℝ} (hδ : 0 ≤ δ) :
    (∃ uMax : StrategyProfile N n, (G.branchMaxPOP J Θ uj δ).IsMinimizer (flatStrategy uMax)) ∧
      G.thetaMaxVal J Θ uj δ = -(G.branchMaxPOP J Θ uj δ).optVal := by
  obtain ⟨uMax, huMax_mem, huMax_eq⟩ := exists_mem_thetaMaxSet_eq_thetaMaxVal hΘ huj hδ
  have hbdd : BddAbove (thetaEval Θ '' G.thetaMaxSet J Θ uj δ) :=
    ((isCompact_thetaMaxSet G J hΘ uj δ).image (continuous_thetaEval Θ)).bddAbove
  have hmin : (G.branchMaxPOP J Θ uj δ).IsMinimizer (flatStrategy uMax) := by
    rw [PolyOptProblem.isMinimizer_iff]
    refine ⟨?_, fun w hw ↦ ?_⟩
    · rwa [mem_feasibleSet_branchMaxPOP_iff, unflatStrategy_flatStrategy]
    · have hw_mem : unflatStrategy w ∈ G.thetaMaxSet J Θ uj δ :=
        mem_feasibleSet_branchMaxPOP_iff.mp hw
      have hle : thetaEval Θ (unflatStrategy w) ≤ G.thetaMaxVal J Θ uj δ :=
        le_csSup hbdd ⟨unflatStrategy w, hw_mem, rfl⟩
      rw [obj_branchMaxPOP, map_neg, map_neg, eval_thetaPoly, eval_thetaPoly_flat, huMax_eq]
      linarith
  have hopt := hmin.eval_eq_optVal
  rw [obj_branchMaxPOP, map_neg, eval_thetaPoly, huMax_eq] at hopt
  exact ⟨⟨uMax, hmin⟩, by linarith⟩

/-- First branch of the step-size dichotomy: `thetaMaxVal = θ_Θ(u^{(j)})` if and only if
no point in `𝒦_J` lies in `(θ_Θ(u^{(j)}), θ_Θ(u^{(j)}) + δ]`. -/
theorem thetaMaxVal_eq_self_iff {N : ℕ} {n m : Fin N → ℕ}
    {G : QuasiLinearGNEP N n m} {J : LabelTuple N m}
    {Θ : Matrix (AugStrategyIdx N n) (AugStrategyIdx N n) ℝ} (hΘ : Θ.PosDef)
    {uj : StrategyProfile N n} (huj : uj ∈ G.kktSlice J) {δ : ℝ} (hδ : 0 ≤ δ) :
    G.thetaMaxVal J Θ uj δ = thetaEval Θ uj ↔
      ∀ v ∈ G.kktSlice J, thetaEval Θ uj < thetaEval Θ v → thetaEval Θ uj + δ < thetaEval Θ v := by
  constructor
  · intro heq v hv hv_lt
    by_contra hle
    rw [not_lt] at hle
    have hbdd : BddAbove (thetaEval Θ '' G.thetaMaxSet J Θ uj δ) :=
      ((isCompact_thetaMaxSet G J hΘ uj δ).image (continuous_thetaEval Θ)).bddAbove
    have hv_le : thetaEval Θ v ≤ G.thetaMaxVal J Θ uj δ :=
      le_csSup hbdd ⟨v, ⟨hv, hle⟩, rfl⟩
    linarith
  · intro hgap
    refine le_antisymm ?_ (thetaEval_le_thetaMaxVal hΘ huj hδ)
    refine csSup_le ((thetaMaxSet_nonempty G J Θ huj hδ).image _) ?_
    rintro _ ⟨v, ⟨hv, hv_le⟩, rfl⟩
    by_contra hv_gt
    rw [not_le] at hv_gt
    linarith [hgap v hv hv_gt]

/-- Second branch of the step-size dichotomy: `θ_Θ(u^{(j)}) < thetaMaxVal` if and only if
some `v ∈ 𝒦_J` has `θ_Θ(u^{(j)}) < θ_Θ(v) ≤ θ_Θ(u^{(j)}) + δ`. -/
theorem thetaEval_lt_thetaMaxVal_iff {N : ℕ} {n m : Fin N → ℕ}
    {G : QuasiLinearGNEP N n m} {J : LabelTuple N m}
    {Θ : Matrix (AugStrategyIdx N n) (AugStrategyIdx N n) ℝ} (hΘ : Θ.PosDef)
    {uj : StrategyProfile N n} (huj : uj ∈ G.kktSlice J) {δ : ℝ} (hδ : 0 ≤ δ) :
    thetaEval Θ uj < G.thetaMaxVal J Θ uj δ ↔
      ∃ v ∈ G.kktSlice J, thetaEval Θ uj < thetaEval Θ v ∧ thetaEval Θ v ≤ thetaEval Θ uj + δ := by
  have hle : thetaEval Θ uj ≤ G.thetaMaxVal J Θ uj δ := thetaEval_le_thetaMaxVal hΘ huj hδ
  rw [lt_iff_le_and_ne, and_iff_right hle, ne_comm, ne_eq,
    not_iff_not.mpr (thetaMaxVal_eq_self_iff hΘ huj hδ)]
  push Not
  rfl

/-! ### Branching traces and Proposition 4.3 -/

/-- A valid `(j + 1)`-point branching trace generated by iterating initial KKT minimization,
step-size certification, and branching minimization on `𝒦_J`. -/
def QuasiLinearGNEP.IsBranchingTrace {N : ℕ} {n m : Fin N → ℕ}
    (G : QuasiLinearGNEP N n m) (J : LabelTuple N m)
    (Θ : Matrix (AugStrategyIdx N n) (AugStrategyIdx N n) ℝ) {j : ℕ}
    (u : Fin (j + 1) → StrategyProfile N n) : Prop :=
  (G.firstKKTPOP J Θ).IsMinimizer (flatStrategy (u 0)) ∧
    ∀ k : Fin j, ∃ δ > 0,
      G.thetaMaxVal J Θ (u k.castSucc) δ = thetaEval Θ (u k.castSucc) ∧
        (G.branchMinPOP J Θ (u k.castSucc) δ).IsMinimizer (flatStrategy (u k.succ))

/-- Definitional unfolding of `QuasiLinearGNEP.IsBranchingTrace`. -/
theorem isBranchingTrace_def {N : ℕ} {n m : Fin N → ℕ}
    (G : QuasiLinearGNEP N n m) (J : LabelTuple N m)
    (Θ : Matrix (AugStrategyIdx N n) (AugStrategyIdx N n) ℝ) {j : ℕ}
    (u : Fin (j + 1) → StrategyProfile N n) :
    G.IsBranchingTrace J Θ u ↔
      (G.firstKKTPOP J Θ).IsMinimizer (flatStrategy (u 0)) ∧
        ∀ k : Fin j, ∃ δ > 0,
          G.thetaMaxVal J Θ (u k.castSucc) δ = thetaEval Θ (u k.castSucc) ∧
            (G.branchMinPOP J Θ (u k.castSucc) δ).IsMinimizer (flatStrategy (u k.succ)) := by
  rfl

/-- Every point on a branching trace belongs to `𝒦_J`. -/
theorem isBranchingTrace_mem_kktSlice {N : ℕ} {n m : Fin N → ℕ}
    {G : QuasiLinearGNEP N n m} {J : LabelTuple N m}
    {Θ : Matrix (AugStrategyIdx N n) (AugStrategyIdx N n) ℝ} {j : ℕ}
    {u : Fin (j + 1) → StrategyProfile N n} (htr : G.IsBranchingTrace J Θ u)
    (k : Fin (j + 1)) : u k ∈ G.kktSlice J := by
  rw [isBranchingTrace_def] at htr
  rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨k', rfl⟩
  · simpa using firstKKTPOP_isMinimizer_mem_kktSlice htr.1
  · obtain ⟨δ, hδ, -, hmin⟩ := htr.2 k'
    simpa using (branchMinPOP_isMinimizer_props hδ hmin).1

/-- Objective values `θ_Θ(u^{(k)})` along any branching trace are strictly increasing. -/
theorem isBranchingTrace_strictMono_thetaEval {N : ℕ} {n m : Fin N → ℕ}
    {G : QuasiLinearGNEP N n m} {J : LabelTuple N m}
    {Θ : Matrix (AugStrategyIdx N n) (AugStrategyIdx N n) ℝ} {j : ℕ}
    {u : Fin (j + 1) → StrategyProfile N n} (htr : G.IsBranchingTrace J Θ u) :
    StrictMono (fun k : Fin (j + 1) ↦ thetaEval Θ (u k)) := by
  rw [isBranchingTrace_def] at htr
  refine Fin.strictMono_iff_lt_succ.mpr fun k ↦ ?_
  obtain ⟨δ, hδ, -, hmin⟩ := htr.2 k
  have hge := (branchMinPOP_isMinimizer_props hδ hmin).2.2.1
  rw [unflatStrategy_flatStrategy] at hge
  linarith

/-- Points along any branching trace are pairwise distinct. -/
theorem isBranchingTrace_injective {N : ℕ} {n m : Fin N → ℕ}
    {G : QuasiLinearGNEP N n m} {J : LabelTuple N m}
    {Θ : Matrix (AugStrategyIdx N n) (AugStrategyIdx N n) ℝ} {j : ℕ}
    {u : Fin (j + 1) → StrategyProfile N n} (htr : G.IsBranchingTrace J Θ u) :
    Function.Injective u :=
  fun _ _ h ↦ (isBranchingTrace_strictMono_thetaEval htr).injective (congrArg (thetaEval Θ) h)

/-- Step-2 GNE-filtered output set of a branching trace `u`. -/
def QuasiLinearGNEP.traceGNESet {N : ℕ} {n m : Fin N → ℕ}
    (G : QuasiLinearGNEP N n m) {j : ℕ} (u : Fin (j + 1) → StrategyProfile N n) :
    Set (StrategyProfile N n) :=
  {x ∈ Set.range u | ∀ i, (0 : EReal) ≤ G.verifyOptValEReal i x}

/-- Definitional unfolding of `QuasiLinearGNEP.traceGNESet`. -/
theorem traceGNESet_def {N : ℕ} {n m : Fin N → ℕ}
    (G : QuasiLinearGNEP N n m) {j : ℕ} (u : Fin (j + 1) → StrategyProfile N n) :
    G.traceGNESet u = {x ∈ Set.range u | ∀ i, (0 : EReal) ≤ G.verifyOptValEReal i x} := by
  rfl

/-- Membership criterion for `QuasiLinearGNEP.traceGNESet`. -/
@[simp] theorem mem_traceGNESet_iff {N : ℕ} {n m : Fin N → ℕ}
    {G : QuasiLinearGNEP N n m} {j : ℕ} {u : Fin (j + 1) → StrategyProfile N n}
    {x : StrategyProfile N n} :
    x ∈ G.traceGNESet u ↔ x ∈ Set.range u ∧ ∀ i, (0 : EReal) ≤ G.verifyOptValEReal i x := by
  rfl

/-- For any branching trace, the Step-2 GNE filter equals `Set.range u ∩ 𝒮`. -/
theorem traceGNESet_eq_range_inter_gneSet {N : ℕ} {n m : Fin N → ℕ}
    {G : QuasiLinearGNEP N n m} {J : LabelTuple N m}
    {Θ : Matrix (AugStrategyIdx N n) (AugStrategyIdx N n) ℝ} {j : ℕ}
    {u : Fin (j + 1) → StrategyProfile N n} (htr : G.IsBranchingTrace J Θ u) :
    G.traceGNESet u = Set.range u ∩ G.gneSet := by
  ext x
  simp only [mem_traceGNESet_iff, Set.mem_inter_iff, mem_gneSet_iff]
  refine and_congr_right fun ⟨k, hk⟩ ↦ ?_
  have hx_feas : x ∈ G.feasibleSet :=
    kktSlice_subset_feasibleSet G J (hk ▸ isBranchingTrace_mem_kktSlice htr k)
  exact (isGNE_iff_forall_verifyOptValEReal_nonneg hx_feas).symm

private lemma branchingTrace_value_dichotomy {N : ℕ} {n m : Fin N → ℕ}
    {G : QuasiLinearGNEP N n m} {J : LabelTuple N m}
    {Θ : Matrix (AugStrategyIdx N n) (AugStrategyIdx N n) ℝ} (hΘ : Θ.PosDef) {j : ℕ}
    {u : Fin (j + 1) → StrategyProfile N n} (htr : G.IsBranchingTrace J Θ u)
    {v : StrategyProfile N n} (hv : v ∈ G.kktSlice J) :
    thetaEval Θ (u (Fin.last j)) < thetaEval Θ v ∨
      ∃ k : Fin (j + 1), thetaEval Θ v = thetaEval Θ (u k) := by
  induction j with
  | zero =>
    have hv_feas : flatStrategy v ∈ (G.firstKKTPOP J Θ).feasibleSet := by
      rw [mem_feasibleSet_firstKKTPOP_iff, unflatStrategy_flatStrategy]
      exact hv
    have hle : thetaEval Θ (u 0) ≤ thetaEval Θ v := by
      have hmin := (PolyOptProblem.isMinimizer_iff.mp
        ((isBranchingTrace_def G J Θ u).mp htr).1).2 (flatStrategy v) hv_feas
      simpa [eval_thetaPoly] using hmin
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr ⟨0, heq.symm⟩
  | succ j ih =>
    let u' : Fin (j + 1) → StrategyProfile N n := fun k ↦ u k.castSucc
    have htr' : G.IsBranchingTrace J Θ u' := by
      rw [isBranchingTrace_def] at htr ⊢
      refine ⟨htr.1, fun k ↦ ?_⟩
      simpa [u'] using htr.2 k.castSucc
    rcases ih htr' with hlt | ⟨k, heq⟩
    · have hu'_last : u' (Fin.last j) = u (Fin.last j).castSucc := rfl
      rw [hu'_last] at hlt
      obtain ⟨δ, hδ, hmax, hmin⟩ := ((isBranchingTrace_def G J Θ u).mp htr).2 (Fin.last j)
      have huj_mem : u (Fin.last j).castSucc ∈ G.kktSlice J :=
        isBranchingTrace_mem_kktSlice htr (Fin.last j).castSucc
      have hgap := (thetaMaxVal_eq_self_iff hΘ huj_mem hδ.le).mp hmax v hv hlt
      have hv_feas :
          flatStrategy v ∈ (G.branchMinPOP J Θ (u (Fin.last j).castSucc) δ).feasibleSet := by
        rw [mem_feasibleSet_branchMinPOP_iff, unflatStrategy_flatStrategy]
        exact ⟨hv, hgap.le⟩
      have hle : thetaEval Θ (u (Fin.last (j + 1))) ≤ thetaEval Θ v := by
        have hmin' := (PolyOptProblem.isMinimizer_iff.mp hmin).2 (flatStrategy v) hv_feas
        simpa [eval_thetaPoly, Fin.succ_last] using hmin'
      rcases lt_or_eq_of_le hle with hlt' | heq'
      · exact Or.inl hlt'
      · exact Or.inr ⟨Fin.last (j + 1), heq'.symm⟩
    · exact Or.inr ⟨k.castSucc, heq⟩

/-- Value exhaustion when the termination condition of Algorithm 4.2 holds: every `v ∈ 𝒦_J`
takes the same `θ_Θ`-value as some point on the trace `u`. -/
theorem prop4_3_value_exhaustion {N : ℕ} {n m : Fin N → ℕ}
    {G : QuasiLinearGNEP N n m} {J : LabelTuple N m}
    {Θ : Matrix (AugStrategyIdx N n) (AugStrategyIdx N n) ℝ} (hΘ : Θ.PosDef) {j : ℕ}
    {u : Fin (j + 1) → StrategyProfile N n} (htr : G.IsBranchingTrace J Θ u)
    {δ : ℝ} (hδ : 0 < δ)
    (hmax : G.thetaMaxVal J Θ (u (Fin.last j)) δ = thetaEval Θ (u (Fin.last j)))
    (hempty : (G.branchMinPOP J Θ (u (Fin.last j)) δ).feasibleSet = ∅) :
    ∀ v ∈ G.kktSlice J, ∃ k : Fin (j + 1), thetaEval Θ v = thetaEval Θ (u k) := by
  intro v hv
  rcases branchingTrace_value_dichotomy hΘ htr hv with hlt | hex
  · exfalso
    have huj_mem : u (Fin.last j) ∈ G.kktSlice J :=
      isBranchingTrace_mem_kktSlice htr (Fin.last j)
    have hgap := (thetaMaxVal_eq_self_iff hΘ huj_mem hδ.le).mp hmax v hv hlt
    have hv_feas : flatStrategy v ∈ (G.branchMinPOP J Θ (u (Fin.last j)) δ).feasibleSet := by
      rw [mem_feasibleSet_branchMinPOP_iff, unflatStrategy_flatStrategy]
      exact ⟨hv, hgap.le⟩
    rw [hempty] at hv_feas
    exact hv_feas
  · exact hex

/-- Repaired set exhaustion for a terminating trace: under level uniqueness of `θ_Θ` on `𝒦_J`
at the visited values, `𝒦_J = Set.range u`, `traceGNESet u = 𝒦_J ∩ 𝒮`, and in the convex case
`Set.range u = 𝒦_J ∩ 𝒮`. -/
theorem prop4_3_repaired_set_exhaustion {N : ℕ} {n m : Fin N → ℕ}
    {G : QuasiLinearGNEP N n m} {J : LabelTuple N m}
    {Θ : Matrix (AugStrategyIdx N n) (AugStrategyIdx N n) ℝ} (hΘ : Θ.PosDef) {j : ℕ}
    {u : Fin (j + 1) → StrategyProfile N n} (htr : G.IsBranchingTrace J Θ u)
    {δ : ℝ} (hδ : 0 < δ)
    (hmax : G.thetaMaxVal J Θ (u (Fin.last j)) δ = thetaEval Θ (u (Fin.last j)))
    (hempty : (G.branchMinPOP J Θ (u (Fin.last j)) δ).feasibleSet = ∅)
    (huniq : ∀ (k : Fin (j + 1)) (v : StrategyProfile N n),
      v ∈ G.kktSlice J → thetaEval Θ v = thetaEval Θ (u k) → v = u k) :
    G.kktSlice J = Set.range u ∧
      G.traceGNESet u = G.kktSlice J ∩ G.gneSet ∧
      (G.IsConvexGNEP → Set.range u = G.kktSlice J ∩ G.gneSet) := by
  have hrange : G.kktSlice J = Set.range u := by
    apply Set.Subset.antisymm
    · intro v hv
      obtain ⟨k, heq⟩ := prop4_3_value_exhaustion hΘ htr hδ hmax hempty v hv
      exact ⟨k, (huniq k v hv heq).symm⟩
    · rintro _ ⟨k, rfl⟩
      exact isBranchingTrace_mem_kktSlice htr k
  have htrace : G.traceGNESet u = G.kktSlice J ∩ G.gneSet := by
    rw [traceGNESet_eq_range_inter_gneSet htr, hrange]
  refine ⟨hrange, htrace, fun hcvx ↦ ?_⟩
  rw [← hrange]
  symm
  exact Set.inter_eq_left.mpr ((kktSlice_subset_kktSet G J).trans
    (gneSet_eq_kktSet_of_isConvexGNEP hcvx).symm.subset)

/-- Strict step-size bound: whenever `thetaMaxVal = θ_Θ(u_j)` and `u_{j+1}` is feasible for
`branchMinPOP`, `0 < δ < θ_Θ(u_{j+1}) - θ_Θ(u_j)`. -/
theorem prop4_3_step_bounds {N : ℕ} {n m : Fin N → ℕ}
    {G : QuasiLinearGNEP N n m} {J : LabelTuple N m}
    {Θ : Matrix (AugStrategyIdx N n) (AugStrategyIdx N n) ℝ} (hΘ : Θ.PosDef)
    {uj uNext : StrategyProfile N n} (_huj : uj ∈ G.kktSlice J) {δ : ℝ} (hδ : 0 < δ)
    (hmax : G.thetaMaxVal J Θ uj δ = thetaEval Θ uj)
    (hnext : flatStrategy uNext ∈ (G.branchMinPOP J Θ uj δ).feasibleSet) :
    0 < δ ∧ δ < thetaEval Θ uNext - thetaEval Θ uj := by
  rw [mem_feasibleSet_branchMinPOP_iff, unflatStrategy_flatStrategy] at hnext
  rcases hnext with ⟨hnext_kkt, hnext_ge⟩
  have hne : thetaEval Θ uNext ≠ thetaEval Θ uj + δ := by
    intro heq
    have hbdd : BddAbove (thetaEval Θ '' G.thetaMaxSet J Θ uj δ) :=
      ((isCompact_thetaMaxSet G J hΘ uj δ).image (continuous_thetaEval Θ)).bddAbove
    have hle : thetaEval Θ uNext ≤ G.thetaMaxVal J Θ uj δ :=
      le_csSup hbdd ⟨uNext, ⟨hnext_kkt, heq.le⟩, rfl⟩
    linarith
  exact ⟨hδ, by linarith [lt_of_le_of_ne hnext_ge (Ne.symm hne)]⟩

private lemma isClosed_sdiff_finset_isolated {F : Type*} [TopologicalSpace F]
    {Z : Set F} (hZ : IsClosed Z) {F₀ : Finset F}
    (hF₀ : (F₀ : Set F) ⊆ Convex.isolatedPointsWithin Z) : IsClosed (Z \ (F₀ : Set F)) := by
  classical
  induction F₀ using Finset.induction_on with
  | empty => simpa using hZ
  | @insert a S _ ih =>
    have hS_closed := ih fun x hx ↦ hF₀ (Finset.coe_subset.mpr (Finset.subset_insert a S) hx)
    obtain ⟨-, U, hU_open, hU_eq⟩ := Convex.mem_isolatedPointsWithin_iff.mp
      (hF₀ (Finset.mem_coe.mpr (Finset.mem_insert_self a S)))
    have heq : Z \ ((insert a S : Finset F) : Set F) = (Z \ (S : Set F)) ∩ Uᶜ := by
      ext y
      simp only [Finset.coe_insert, Set.mem_sdiff, Set.mem_insert_iff, not_or, Set.mem_inter_iff,
        Set.mem_compl_iff]
      refine ⟨fun ⟨hyZ, hya, hyS⟩ ↦ ⟨⟨hyZ, hyS⟩, fun hyU ↦ hya ?_⟩,
        fun ⟨⟨hyZ, hyS⟩, hyUc⟩ ↦ ⟨hyZ, ⟨fun hya ↦ hyUc ?_, hyS⟩⟩⟩
      · exact Set.mem_singleton_iff.mp (hU_eq ▸ ⟨hyU, hyZ⟩)
      · have ha1 : a ∈ ({a} : Set F) := rfl; rw [← hU_eq] at ha1; exact hya ▸ ha1.1
    exact heq ▸ hS_closed.inter hU_open.isClosed_compl

/-- Countable isolated-point exhaustion for generic `Θ`: for `volume`-a.e. `θ ∈ QuadCoeffSpace`,
if `(symmMatOfQuadCoeffs θ).PosDef`, then for every branching trace `u` consisting of isolated
points of `𝒦_J`, `θ_Θ` has no ties on `𝒦_J` at the visited levels and the step-halving check
terminates for every `δ₀ > 0`. -/
theorem prop4_3_ae_level_unique_and_halving {N : ℕ} {n m : Fin N → ℕ}
    (G : QuasiLinearGNEP N n m) (J : LabelTuple N m) :
    ∀ᵐ θ : QuadCoeffSpace N n ∂MeasureTheory.volume,
      (symmMatOfQuadCoeffs θ).PosDef →
        ∀ (j : ℕ) (u : Fin (j + 1) → StrategyProfile N n),
          G.IsBranchingTrace J (symmMatOfQuadCoeffs θ) u →
          (∀ k, u k ∈ Convex.isolatedPointsWithin (G.kktSlice J)) →
          (∀ (k : Fin (j + 1)) (v : StrategyProfile N n),
            v ∈ G.kktSlice J →
              thetaEval (symmMatOfQuadCoeffs θ) v = thetaEval (symmMatOfQuadCoeffs θ) (u k) →
                v = u k) ∧
          (∃ δ > 0, G.thetaMaxVal J (symmMatOfQuadCoeffs θ) (u (Fin.last j)) δ =
            thetaEval (symmMatOfQuadCoeffs θ) (u (Fin.last j))) ∧
          (∀ δ₀ > 0, ∃ m_step : ℕ,
            G.thetaMaxVal J (symmMatOfQuadCoeffs θ) (u (Fin.last j)) (δ₀ / (2 : ℝ) ^ m_step) =
              thetaEval (symmMatOfQuadCoeffs θ) (u (Fin.last j))) := by
  let B : ℕ → Set (StrategyProfile N n) := fun R ↦ {x | thetaEval 1 x ≤ (R : ℝ)}
  have hB_cpt : ∀ R : ℕ, IsCompact (B R) := fun R ↦
    isCompact_thetaEval_sublevel (Matrix.PosDef.one) (R : ℝ)
  have hexh := Convex.ae_subsingleton_innerSupportArgmin_exhaust
    (μ := MeasureTheory.volume) (isClosed_kktSlice G J) hB_cpt
    (quadFeatureVec (N := N) (n := n)) continuous_quadFeatureVec
  filter_upwards [hexh] with θ hθ hΘ j u htr hiso
  let Θ := symmMatOfQuadCoeffs θ
  have huniq_nat : ∀ idx : ℕ, ∀ hn : idx ≤ j, ∀ v ∈ G.kktSlice J,
      thetaEval Θ v = thetaEval Θ (u ⟨idx, Nat.lt_succ_of_le hn⟩) →
        v = u ⟨idx, Nat.lt_succ_of_le hn⟩ := by
    intro idx
    induction idx using Nat.strong_induction_on with
    | ind idx ih =>
      intro hn v hv heq
      let k : Fin (j + 1) := ⟨idx, Nat.lt_succ_of_le hn⟩
      let F₀ : Finset (StrategyProfile N n) :=
        Finset.univ.image fun r : {r : Fin (j + 1) // r < k} ↦ u r.1
      have hF₀ : (F₀ : Set (StrategyProfile N n)) ⊆ Convex.isolatedPointsWithin (G.kktSlice J) := by
        intro x hx; rw [Finset.mem_coe, Finset.mem_image] at hx
        rcases hx with ⟨r, -, rfl⟩; exact hiso r.1
      have hnot_F₀ : ∀ w, thetaEval Θ (u k) ≤ thetaEval Θ w →
          w ∉ (F₀ : Set (StrategyProfile N n)) := by
        intro w hw_ge hw_mem; rw [Finset.mem_coe, Finset.mem_image] at hw_mem
        rcases hw_mem with ⟨r, -, rfl⟩; linarith [isBranchingTrace_strictMono_thetaEval htr r.2]
      obtain ⟨R, hR⟩ := exists_nat_ge (max (thetaEval 1 (u k)) (thetaEval 1 v))
      have huk_mem : u k ∈ (G.kktSlice J ∩ B R) \ (F₀ : Set (StrategyProfile N n)) :=
        ⟨⟨isBranchingTrace_mem_kktSlice htr k, (le_max_left _ _).trans hR⟩, hnot_F₀ (u k) le_rfl⟩
      have hv_mem : v ∈ (G.kktSlice J ∩ B R) \ (F₀ : Set (StrategyProfile N n)) :=
        ⟨⟨hv, (le_max_right _ _).trans hR⟩, hnot_F₀ v heq.ge⟩
      let S : Set (QuadCoeffSpace N n) :=
        quadFeatureVec '' ((G.kktSlice J ∩ B R) \ (F₀ : Set (StrategyProfile N n)))
      have hne : S.Nonempty := ⟨quadFeatureVec (u k), u k, huk_mem, rfl⟩
      have hsub := hθ R F₀ hF₀ hne
      have hmin_le : ∀ w ∈ (G.kktSlice J ∩ B R) \ (F₀ : Set (StrategyProfile N n)),
          thetaEval Θ (u k) ≤ thetaEval Θ w := by
        intro w hw
        rcases idx with _ | idx'
        · have hw_feas : flatStrategy w ∈ (G.firstKKTPOP J Θ).feasibleSet := by
            rw [mem_feasibleSet_firstKKTPOP_iff, unflatStrategy_flatStrategy]; exact hw.1.1
          simpa [eval_thetaPoly, k] using (PolyOptProblem.isMinimizer_iff.mp
            ((isBranchingTrace_def G J Θ u).mp htr).1).2 (flatStrategy w) hw_feas
        · let k' : Fin j := ⟨idx', by omega⟩
          obtain ⟨δ, hδ, hmax, hmin⟩ := ((isBranchingTrace_def G J Θ u).mp htr).2 k'
          let u_pref : Fin (idx' + 1) → StrategyProfile N n := fun r ↦ u ⟨r.1, by omega⟩
          have htr_pref : G.IsBranchingTrace J Θ u_pref := by
            rw [isBranchingTrace_def] at htr ⊢
            exact ⟨htr.1, fun r ↦ htr.2 ⟨r.1, by omega⟩⟩
          have hnot_lt : ¬ thetaEval Θ w < thetaEval Θ (u k'.castSucc) := by
            intro hlt
            rcases branchingTrace_value_dichotomy hΘ htr_pref hw.1.1 with hgt | ⟨r, heq_r⟩
            · have hlast : u_pref (Fin.last idx') = u k'.castSucc := by congr 1
              rw [hlast] at hgt; linarith
            · have hweq := ih r.1 r.2 (by omega) w hw.1.1 heq_r
              exact hw.2 (Finset.mem_coe.mpr (Finset.mem_image.mpr
                ⟨⟨⟨r.1, by omega⟩, r.2⟩, Finset.mem_univ _, hweq.symm⟩))
          have hnot_eq : thetaEval Θ w ≠ thetaEval Θ (u k'.castSucc) := by
            intro heq_k'
            have hweq := ih idx' (Nat.lt_succ_self idx') (by omega) w hw.1.1 heq_k'
            exact hw.2 (Finset.mem_coe.mpr (Finset.mem_image.mpr
              ⟨⟨k'.castSucc, Nat.lt_succ_self idx'⟩, Finset.mem_univ _, hweq.symm⟩))
          have hlt_k' := lt_of_le_of_ne (le_of_not_gt hnot_lt) hnot_eq.symm
          have hgap := (thetaMaxVal_eq_self_iff hΘ
            (isBranchingTrace_mem_kktSlice htr k'.castSucc) hδ.le).mp hmax w hw.1.1 hlt_k'
          have hw_feas :
              flatStrategy w ∈ (G.branchMinPOP J Θ (u k'.castSucc) δ).feasibleSet := by
            rw [mem_feasibleSet_branchMinPOP_iff, unflatStrategy_flatStrategy]
            exact ⟨hw.1.1, hgap.le⟩
          have hmin' := (PolyOptProblem.isMinimizer_iff.mp hmin).2 (flatStrategy w) hw_feas
          have hk_succ : k'.succ = k := by ext; simp [k', k]
          rw [hk_succ] at hmin'; simpa [eval_thetaPoly] using hmin'
      have hinf_eq : ∀ x ∈ (G.kktSlice J ∩ B R) \ (F₀ : Set (StrategyProfile N n)),
          thetaEval Θ x = thetaEval Θ (u k) →
          quadFeatureVec x ∈ Convex.innerSupportArgmin S θ := by
        intro x hx hxeq
        refine Convex.mem_innerSupportArgmin_iff.mpr ⟨⟨x, hx, rfl⟩, le_antisymm ?_ ?_⟩
        · refine le_csInf (hne.image _) ?_; rintro _ ⟨y, ⟨w, hw, rfl⟩, rfl⟩
          dsimp only; rw [inner_quadFeatureVec_right, inner_quadFeatureVec_right, hxeq]
          exact hmin_le w hw
        · refine csInf_le ⟨thetaEval Θ (u k), ?_⟩ ⟨quadFeatureVec x, ⟨x, hx, rfl⟩, rfl⟩
          rintro _ ⟨y, ⟨w, hw, rfl⟩, rfl⟩; dsimp only; rw [inner_quadFeatureVec_right]
          exact hmin_le w hw
      exact quadFeatureVec_injective (hsub (hinf_eq v hv_mem heq) (hinf_eq (u k) huk_mem rfl))
  have huniq : ∀ (k : Fin (j + 1)) (v : StrategyProfile N n),
      v ∈ G.kktSlice J → thetaEval Θ v = thetaEval Θ (u k) → v = u k := fun k v hv heq ↦ by
    simpa using huniq_nat k.1 (Nat.lt_succ_iff.mp k.2) v hv heq
  have hdelta : ∃ δ > 0, G.thetaMaxVal J Θ (u (Fin.last j)) δ = thetaEval Θ (u (Fin.last j)) := by
    let F₀ : Finset (StrategyProfile N n) :=
      Finset.univ.image fun r : {r : Fin (j + 1) // r < Fin.last j} ↦ u r.1
    have hF₀_closed : IsClosed (G.kktSlice J \ (F₀ : Set (StrategyProfile N n))) := by
      refine isClosed_sdiff_finset_isolated (isClosed_kktSlice G J) fun x hx ↦ ?_
      rw [Finset.mem_coe, Finset.mem_image] at hx; rcases hx with ⟨r, -, rfl⟩; exact hiso r.1
    let Z₁ : Set (StrategyProfile N n) :=
      (G.kktSlice J \ (F₀ : Set (StrategyProfile N n))) \ ({u (Fin.last j)} : Set _)
    have hZ₁_closed : IsClosed Z₁ := by
      refine isClosed_sdiff_singleton_of_mem_isolatedPointsWithin hF₀_closed ?_
      obtain ⟨huj_mem, U, hU_open, hU_eq⟩ :=
        Convex.mem_isolatedPointsWithin_iff.mp (hiso (Fin.last j))
      refine Convex.mem_isolatedPointsWithin_iff.mpr ⟨⟨huj_mem, fun hmem ↦ ?_⟩, U, hU_open, ?_⟩
      · rw [Finset.mem_coe, Finset.mem_image] at hmem; rcases hmem with ⟨r, -, hr⟩
        exact ne_of_lt r.2 (isBranchingTrace_injective htr hr)
      · ext y; simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨hyU, hyZ, _⟩; exact Set.mem_singleton_iff.mp (hU_eq ▸ ⟨hyU, hyZ⟩)
        · rintro rfl
          have hmemU : u (Fin.last j) ∈ U := by
            have h1 : u (Fin.last j) ∈ ({u (Fin.last j)} : Set _) := rfl
            rw [← hU_eq] at h1; exact h1.1
          refine ⟨hmemU, isBranchingTrace_mem_kktSlice htr (Fin.last j), fun hmem ↦ ?_⟩
          rw [Finset.mem_coe, Finset.mem_image] at hmem; rcases hmem with ⟨r, -, hr⟩
          exact ne_of_lt r.2 (isBranchingTrace_injective htr hr)
    have hstrict_above : ∀ w ∈ Z₁, thetaEval Θ (u (Fin.last j)) < thetaEval Θ w := by
      rintro w ⟨⟨hw_slice, hw_F₀⟩, hw_last⟩
      rcases branchingTrace_value_dichotomy hΘ htr hw_slice with hlt | ⟨k, heq⟩
      · exact hlt
      · exfalso; have hweq := huniq k w hw_slice heq
        rcases eq_or_lt_of_le (Fin.le_last k) with hkl | hkl
        · exact hw_last (hweq.trans (congrArg u hkl))
        · exact hw_F₀ (Finset.mem_coe.mpr (Finset.mem_image.mpr
            ⟨⟨k, hkl⟩, Finset.mem_univ _, hweq.symm⟩))
    have hmem_Z₁ : ∀ w ∈ G.kktSlice J, thetaEval Θ (u (Fin.last j)) < thetaEval Θ w → w ∈ Z₁ :=
      fun w hw hw_lt ↦ ⟨⟨hw, fun hmem ↦ by
        rw [Finset.mem_coe, Finset.mem_image] at hmem; rcases hmem with ⟨r, -, rfl⟩
        linarith [isBranchingTrace_strictMono_thetaEval htr r.2]⟩,
        fun heq ↦ by rw [heq] at hw_lt; linarith⟩
    by_cases hne : Z₁.Nonempty
    · obtain ⟨v, hv_mem, hv_min⟩ := exists_isMinOn_thetaEval_of_isClosed hZ₁_closed hne hΘ
      let δ := (thetaEval Θ v - thetaEval Θ (u (Fin.last j))) / 2
      have hδ : 0 < δ := div_pos (sub_pos.mpr (hstrict_above v hv_mem)) two_pos
      refine ⟨δ, hδ, (thetaMaxVal_eq_self_iff hΘ (isBranchingTrace_mem_kktSlice htr (Fin.last j))
        hδ.le).mpr fun w hw hw_lt ↦ ?_⟩
      have hv_le_w : thetaEval Θ v ≤ thetaEval Θ w := hv_min w (hmem_Z₁ w hw hw_lt)
      change thetaEval Θ (u (Fin.last j)) + (thetaEval Θ v - thetaEval Θ (u (Fin.last j))) / 2 <
        thetaEval Θ w
      linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      refine ⟨1, one_pos, (thetaMaxVal_eq_self_iff hΘ
        (isBranchingTrace_mem_kktSlice htr (Fin.last j)) zero_le_one).mpr fun w hw hw_lt ↦ ?_⟩
      exfalso; have hw' := hmem_Z₁ w hw hw_lt; rw [hne] at hw'; exact hw'
  refine ⟨huniq, hdelta, fun δ₀ hδ₀ ↦ ?_⟩
  rcases hdelta with ⟨δ, hδ_pos, hmax⟩
  obtain ⟨m_step, hm_step⟩ :=
    exists_pow_lt_of_lt_one (div_pos hδ_pos hδ₀) (by norm_num : (1 / 2 : ℝ) < 1)
  have hstep_le : δ₀ / (2 : ℝ) ^ m_step ≤ δ := by
    have hpow : (1 / 2 : ℝ) ^ m_step = ((2 : ℝ) ^ m_step)⁻¹ := by simp [one_div, inv_pow]
    rw [hpow, lt_div_iff₀ hδ₀, inv_mul_eq_div, div_lt_iff₀ (by positivity)] at hm_step
    rw [div_le_iff₀ (by positivity)]; linarith
  refine ⟨m_step, (thetaMaxVal_eq_self_iff hΘ (isBranchingTrace_mem_kktSlice htr (Fin.last j))
    (by positivity)).mpr fun v hv hv_lt ↦ ?_⟩
  linarith [(thetaMaxVal_eq_self_iff hΘ (isBranchingTrace_mem_kktSlice htr (Fin.last j))
    hδ_pos.le).mp hmax v hv hv_lt]

/-! ### Executable branching algorithms and finite termination theorems -/

/-- Recursive sequence of candidate KKT profiles produced by the slice-branching algorithm:
step `0` minimizes the initial KKT POP, and step `k + 1` halves `δ₀` until `thetaMaxVal`
stabilizes and then minimizes `branchMinPOP`. -/
noncomputable def QuasiLinearGNEP.algPLMEJChain {N : ℕ} {n m : Fin N → ℕ}
    (G : QuasiLinearGNEP N n m) (J : LabelTuple N m)
    (Θ : Matrix (AugStrategyIdx N n) (AugStrategyIdx N n) ℝ) (δ₀ : ℝ := 1 / 2) :
    ℕ → Option (StrategyProfile N n)
  | 0 => by
    classical
    exact if h : ∃ u : StrategyProfile N n, (G.firstKKTPOP J Θ).IsMinimizer (flatStrategy u)
      then some (Classical.choose h) else none
  | k + 1 => by
    classical
    exact match G.algPLMEJChain J Θ δ₀ k with
      | none => none
      | some uk =>
        if hδ : ∃ m_step : ℕ, G.thetaMaxVal J Θ uk (δ₀ / (2 : ℝ) ^ m_step) = thetaEval Θ uk
        then
          let δ := δ₀ / (2 : ℝ) ^ (Nat.find hδ)
          if hnext :
              ∃ u' : StrategyProfile N n, (G.branchMinPOP J Θ uk δ).IsMinimizer (flatStrategy u')
          then some (Classical.choose hnext) else none
        else none

/-- Definitional unfolding of `QuasiLinearGNEP.algPLMEJChain` at step `0`. -/
theorem algPLMEJChain_zero {N : ℕ} {n m : Fin N → ℕ} (G : QuasiLinearGNEP N n m)
    (J : LabelTuple N m) (Θ : Matrix (AugStrategyIdx N n) (AugStrategyIdx N n) ℝ) (δ₀ : ℝ) :
    G.algPLMEJChain J Θ δ₀ 0 =
      @dite (Option (StrategyProfile N n))
        (∃ u : StrategyProfile N n, (G.firstKKTPOP J Θ).IsMinimizer (flatStrategy u))
        (Classical.propDecidable _) (fun h ↦ some (Classical.choose h)) (fun _ ↦ none) := by
  rfl

/-- Definitional unfolding of `QuasiLinearGNEP.algPLMEJChain` at successor steps. -/
theorem algPLMEJChain_succ {N : ℕ} {n m : Fin N → ℕ} (G : QuasiLinearGNEP N n m)
    (J : LabelTuple N m) (Θ : Matrix (AugStrategyIdx N n) (AugStrategyIdx N n) ℝ) (δ₀ : ℝ)
    (k : ℕ) :
    G.algPLMEJChain J Θ δ₀ (k + 1) =
      match G.algPLMEJChain J Θ δ₀ k with
      | none => none
      | some uk =>
        @dite (Option (StrategyProfile N n))
          (∃ m_step : ℕ, G.thetaMaxVal J Θ uk (δ₀ / (2 : ℝ) ^ m_step) = thetaEval Θ uk)
          (Classical.propDecidable _)
          (fun hδ ↦
            let δ := δ₀ / (2 : ℝ) ^ (@Nat.find _ (Classical.decPred _) hδ)
            @dite (Option (StrategyProfile N n))
              (∃ u' : StrategyProfile N n,
                (G.branchMinPOP J Θ uk δ).IsMinimizer (flatStrategy u'))
              (Classical.propDecidable _)
              (fun hnext ↦ some (Classical.choose hnext)) (fun _ ↦ none))
          (fun _ ↦ none) := by
  rfl

/-- Output set of GNEs in `𝒦_J` returned by the slice-branching algorithm. -/
noncomputable def QuasiLinearGNEP.algPLMEJ {N : ℕ} {n m : Fin N → ℕ}
    (G : QuasiLinearGNEP N n m) (J : LabelTuple N m)
    (Θ : Matrix (AugStrategyIdx N n) (AugStrategyIdx N n) ℝ) (δ₀ : ℝ := 1 / 2) :
    Set (StrategyProfile N n) :=
  {x | (∃ k : ℕ, G.algPLMEJChain J Θ δ₀ k = some x) ∧ ∀ i, (0 : EReal) ≤ G.verifyOptValEReal i x}

/-- Definitional unfolding of `QuasiLinearGNEP.algPLMEJ`. -/
theorem algPLMEJ_def {N : ℕ} {n m : Fin N → ℕ} (G : QuasiLinearGNEP N n m)
    (J : LabelTuple N m) (Θ : Matrix (AugStrategyIdx N n) (AugStrategyIdx N n) ℝ) (δ₀ : ℝ) :
    G.algPLMEJ J Θ δ₀ =
      {x | (∃ k : ℕ, G.algPLMEJChain J Θ δ₀ k = some x) ∧
        ∀ i, (0 : EReal) ≤ G.verifyOptValEReal i x} := by
  rfl

/-- Membership criterion for `QuasiLinearGNEP.algPLMEJ`. -/
@[simp] theorem mem_algPLMEJ_iff {N : ℕ} {n m : Fin N → ℕ} {G : QuasiLinearGNEP N n m}
    {J : LabelTuple N m} {Θ : Matrix (AugStrategyIdx N n) (AugStrategyIdx N n) ℝ} {δ₀ : ℝ}
    {x : StrategyProfile N n} :
    x ∈ G.algPLMEJ J Θ δ₀ ↔
      (∃ k : ℕ, G.algPLMEJChain J Θ δ₀ k = some x) ∧
        ∀ i, (0 : EReal) ≤ G.verifyOptValEReal i x := by
  rfl

private lemma algPLMEJChain_none_mono {N : ℕ} {n m : Fin N → ℕ} (G : QuasiLinearGNEP N n m)
    (J : LabelTuple N m) (Θ : Matrix (AugStrategyIdx N n) (AugStrategyIdx N n) ℝ) (δ₀ : ℝ)
    {k : ℕ} (hk : G.algPLMEJChain J Θ δ₀ k = none) :
    ∀ r : ℕ, k ≤ r → G.algPLMEJChain J Θ δ₀ r = none := by
  intro r hkr
  induction hkr with
  | refl => exact hk
  | @step m _ ih => rw [algPLMEJChain_succ, ih]

private lemma algPLMEJChain_some_lt {N : ℕ} {n m : Fin N → ℕ} (G : QuasiLinearGNEP N n m)
    (J : LabelTuple N m) (Θ : Matrix (AugStrategyIdx N n) (AugStrategyIdx N n) ℝ) (δ₀ : ℝ)
    {k : ℕ} {uk : StrategyProfile N n} (hk : G.algPLMEJChain J Θ δ₀ k = some uk) :
    ∀ r : ℕ, r ≤ k → ∃ ur, G.algPLMEJChain J Θ δ₀ r = some ur := by
  intro r hrk; by_contra hnone
  have hnone' : G.algPLMEJChain J Θ δ₀ r = none := by
    cases hval : G.algPLMEJChain J Θ δ₀ r with
    | none => rfl
    | some x => exact (hnone ⟨x, hval⟩).elim
  rw [algPLMEJChain_none_mono G J Θ δ₀ hnone' k hrk] at hk; cases hk

private lemma algPLMEJChain_isBranchingTrace {N : ℕ} {n m : Fin N → ℕ}
    (G : QuasiLinearGNEP N n m) (J : LabelTuple N m)
    (Θ : Matrix (AugStrategyIdx N n) (AugStrategyIdx N n) ℝ) {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (j : ℕ) (u : Fin (j + 1) → StrategyProfile N n)
    (hu : ∀ k : Fin (j + 1), G.algPLMEJChain J Θ δ₀ k.1 = some (u k)) :
    G.IsBranchingTrace J Θ u := by
  rw [isBranchingTrace_def]
  refine ⟨?_, fun k ↦ ?_⟩
  · have h0 := hu 0
    change G.algPLMEJChain J Θ δ₀ 0 = some (u 0) at h0
    rw [algPLMEJChain_zero] at h0
    split_ifs at h0 with h
    exact (Option.some.inj h0) ▸ Classical.choose_spec h
  · have hk := hu k.castSucc
    have hk1 := hu k.succ
    have hsucc : k.succ.1 = k.castSucc.1 + 1 := rfl
    rw [hsucc, algPLMEJChain_succ, hk] at hk1
    dsimp only at hk1
    split_ifs at hk1 with hδ hnext
    let δ := δ₀ / (2 : ℝ) ^ (@Nat.find _ (Classical.decPred _) hδ)
    refine ⟨δ, by positivity, ?_, ?_⟩
    · simpa [δ] using @Nat.find_spec _ (Classical.decPred _) hδ
    · have heq : Classical.choose hnext = u k.succ := Option.some.inj hk1
      simpa [δ, ← heq] using Classical.choose_spec hnext

private lemma isolatedPointsWithin_of_finite {F : Type*} [TopologicalSpace F] [T1Space F]
    {Z : Set F} (hZ : Z.Finite) : ∀ x ∈ Z, x ∈ Convex.isolatedPointsWithin Z := by
  classical
  intro x hx
  refine Convex.mem_isolatedPointsWithin_iff.mpr ⟨hx, ?_⟩
  let S : Finset F := hZ.toFinset.erase x
  refine ⟨(S : Set F)ᶜ, S.finite_toSet.isClosed.isOpen_compl, ?_⟩
  ext y
  simp only [Set.mem_inter_iff, Set.mem_compl_iff, Finset.mem_coe, Set.mem_singleton_iff, S,
    Finset.mem_erase, Set.Finite.mem_toFinset]
  exact ⟨fun ⟨hyS, hyZ⟩ ↦ by_contra fun hyx ↦ hyS ⟨hyx, hyZ⟩,
    by rintro rfl; exact ⟨fun ⟨hne, _⟩ ↦ hne rfl, hx⟩⟩

/-- When `𝒦_J` is finite, `algPLMEJ` terminates in at most `|𝒦_J|` iterations and recovers
`𝒦_J ∩ 𝒮` for Lebesgue-almost every positive-definite quadratic objective `θ`. -/
theorem ae_algPLMEJ_terminates_and_eq_kktSlice_inter_gneSet {N : ℕ} {n m : Fin N → ℕ}
    (G : QuasiLinearGNEP N n m) (J : LabelTuple N m) (hfin : (G.kktSlice J).Finite) :
    ∀ᵐ θ : QuadCoeffSpace N n ∂MeasureTheory.volume,
      (symmMatOfQuadCoeffs θ).PosDef → ∀ δ₀ > 0,
        G.algPLMEJChain J (symmMatOfQuadCoeffs θ) δ₀ (G.kktSlice J).ncard = none ∧
          G.algPLMEJ J (symmMatOfQuadCoeffs θ) δ₀ = G.kktSlice J ∩ G.gneSet ∧
          (G.algPLMEJ J (symmMatOfQuadCoeffs θ) δ₀ = ∅ ↔ G.kktSlice J ∩ G.gneSet = ∅) := by
  filter_upwards [prop4_3_ae_level_unique_and_halving G J] with θ hθ hΘ δ₀ hδ₀
  let Θ := symmMatOfQuadCoeffs θ
  have hterm : G.algPLMEJChain J Θ δ₀ (G.kktSlice J).ncard = none := by
    by_contra hne
    obtain ⟨u_last, hu_last⟩ := Option.ne_none_iff_exists'.mp hne
    have hsome : ∀ k : Fin ((G.kktSlice J).ncard + 1),
        ∃ uk, G.algPLMEJChain J Θ δ₀ k.1 = some uk := fun k ↦
      algPLMEJChain_some_lt G J Θ δ₀ hu_last k.1 (Nat.lt_succ_iff.mp k.2)
    choose u hu using hsome
    have htr := algPLMEJChain_isBranchingTrace G J Θ hδ₀ _ u hu
    have hsub : Set.range u ⊆ G.kktSlice J := by
      rintro _ ⟨k, rfl⟩; exact isBranchingTrace_mem_kktSlice htr k
    have hcard_le := Set.ncard_le_ncard hsub hfin
    rw [Set.ncard_range_of_injective (isBranchingTrace_injective htr),
      Nat.card_eq_fintype_card, Fintype.card_fin] at hcard_le
    omega
  have heq_set : G.algPLMEJ J Θ δ₀ = G.kktSlice J ∩ G.gneSet := by
    by_cases h0 : G.algPLMEJChain J Θ δ₀ 0 = none
    · have hkkt_empty : G.kktSlice J = ∅ := by
        rw [algPLMEJChain_zero] at h0
        split_ifs at h0 with hex
        by_contra hne
        exact hex (exists_isMinimizer_firstKKTPOP_of_posDef hΘ (Set.nonempty_iff_ne_empty.mpr hne))
      have halg_empty : G.algPLMEJ J Θ δ₀ = ∅ := by
        ext x; simp only [mem_algPLMEJ_iff, Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨k, hk⟩, -⟩
        rw [algPLMEJChain_none_mono G J Θ δ₀ h0 k (Nat.zero_le k)] at hk; cases hk
      rw [halg_empty, hkkt_empty, Set.empty_inter]
    · have hj_ex : ∃ j : ℕ, G.algPLMEJChain J Θ δ₀ j ≠ none ∧
          G.algPLMEJChain J Θ δ₀ (j + 1) = none := by
        classical
        let hex : ∃ k, G.algPLMEJChain J Θ δ₀ k = none := ⟨(G.kktSlice J).ncard, hterm⟩
        cases hm_eq : Nat.find hex with
        | zero => exact (h0 (hm_eq ▸ Nat.find_spec hex)).elim
        | succ j =>
          exact ⟨j, fun hj ↦ Nat.find_min hex (by omega) hj, hm_eq ▸ Nat.find_spec hex⟩
      rcases hj_ex with ⟨j, hj_ne, hj_succ⟩
      obtain ⟨uj, huj⟩ := Option.ne_none_iff_exists'.mp hj_ne
      have hsome : ∀ k : Fin (j + 1), ∃ uk, G.algPLMEJChain J Θ δ₀ k.1 = some uk := fun k ↦
        algPLMEJChain_some_lt G J Θ δ₀ huj k.1 (Nat.lt_succ_iff.mp k.2)
      choose u hu using hsome
      have htr := algPLMEJChain_isBranchingTrace G J Θ hδ₀ j u hu
      obtain ⟨huniq, -, hhalv⟩ := hθ hΘ j u htr fun k ↦
        isolatedPointsWithin_of_finite hfin (u k) (isBranchingTrace_mem_kktSlice htr k)
      obtain ⟨m_step, hm_step⟩ := hhalv δ₀ hδ₀
      have hlast_eq : u (Fin.last j) = uj := Option.some.inj ((hu (Fin.last j)).symm.trans huj)
      have hj_succ' := hj_succ
      rw [algPLMEJChain_succ, huj] at hj_succ'
      dsimp only at hj_succ'
      split_ifs at hj_succ' with hδ_ex hnext
      · let δ := δ₀ / (2 : ℝ) ^ (@Nat.find _ (Classical.decPred _) hδ_ex)
        have hδ_pos : 0 < δ := by positivity
        have hmax : G.thetaMaxVal J Θ (u (Fin.last j)) δ = thetaEval Θ (u (Fin.last j)) := by
          simpa [δ, hlast_eq] using @Nat.find_spec _ (Classical.decPred _) hδ_ex
        have hempty : (G.branchMinPOP J Θ (u (Fin.last j)) δ).feasibleSet = ∅ := by
          by_contra hne
          obtain ⟨uNext, huNext⟩ :=
            exists_isMinimizer_branchMinPOP_of_posDef hΘ (Set.nonempty_iff_ne_empty.mpr hne)
          exact hnext ⟨uNext, by simpa [δ, hlast_eq] using huNext⟩
        obtain ⟨-, htrace, -⟩ :=
          prop4_3_repaired_set_exhaustion hΘ htr hδ_pos hmax hempty huniq
        rw [← htrace]; ext x; simp only [mem_algPLMEJ_iff, mem_traceGNESet_iff]
        refine and_congr_left fun _ ↦ ⟨fun ⟨k, hk⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ ⟨k.1, hk ▸ hu k⟩⟩
        have hkj : k ≤ j := by
          by_contra hgt; rw [not_le] at hgt
          rw [algPLMEJChain_none_mono G J Θ δ₀ hj_succ k hgt] at hk; cases hk
        exact ⟨⟨k, Nat.lt_succ_of_le hkj⟩,
          Option.some.inj ((hu ⟨k, Nat.lt_succ_of_le hkj⟩).symm.trans hk)⟩
      · exact absurd ⟨m_step, hlast_eq ▸ hm_step⟩ hδ_ex
  exact ⟨hterm, heq_set, by rw [heq_set]⟩

/-- Full multi-branch GNE solver enumerating `algPLMEJ` over all label tuples `J ∈ 𝒫`. -/
noncomputable def QuasiLinearGNEP.algPLMEAll {N : ℕ} {n m : Fin N → ℕ}
    (G : QuasiLinearGNEP N n m) (Θ : Matrix (AugStrategyIdx N n) (AugStrategyIdx N n) ℝ)
    (δ₀ : ℝ := 1 / 2) : Set (StrategyProfile N n) :=
  ⋃ J ∈ G.labelSet, G.algPLMEJ J Θ δ₀

/-- Definitional unfolding of `QuasiLinearGNEP.algPLMEAll`. -/
theorem algPLMEAll_def {N : ℕ} {n m : Fin N → ℕ} (G : QuasiLinearGNEP N n m)
    (Θ : Matrix (AugStrategyIdx N n) (AugStrategyIdx N n) ℝ) (δ₀ : ℝ) :
    G.algPLMEAll Θ δ₀ = ⋃ J ∈ G.labelSet, G.algPLMEJ J Θ δ₀ := by
  rfl

/-- Membership criterion for `QuasiLinearGNEP.algPLMEAll`. -/
@[simp] theorem mem_algPLMEAll_iff {N : ℕ} {n m : Fin N → ℕ} {G : QuasiLinearGNEP N n m}
    {Θ : Matrix (AugStrategyIdx N n) (AugStrategyIdx N n) ℝ} {δ₀ : ℝ}
    {x : StrategyProfile N n} :
    x ∈ G.algPLMEAll Θ δ₀ ↔ ∃ J ∈ G.labelSet, x ∈ G.algPLMEJ J Θ δ₀ := by
  simp only [algPLMEAll_def, Set.mem_iUnion, exists_prop]

/-- When `𝒦` is finite, for Lebesgue-almost every positive-definite `θ`, every branch `J ∈ 𝒫`
terminates in at most `|𝒦_J|` iterations, `algPLMEAll` equals `𝒮`, and emptiness/nonemptiness
of `algPLMEAll` characterizes existence of GNEs. -/
theorem ae_algPLMEAll_eq_gneSet {N : ℕ} {n m : Fin N → ℕ} (G : QuasiLinearGNEP N n m)
    (hfin : G.kktSet.Finite) :
    ∀ᵐ θ : QuadCoeffSpace N n ∂MeasureTheory.volume,
      (symmMatOfQuadCoeffs θ).PosDef → ∀ δ₀ > 0,
        (∀ J ∈ G.labelSet,
          G.algPLMEJChain J (symmMatOfQuadCoeffs θ) δ₀ (G.kktSlice J).ncard = none) ∧
        G.algPLMEAll (symmMatOfQuadCoeffs θ) δ₀ = G.gneSet ∧
        (G.gneSet.Nonempty →
          (G.algPLMEAll (symmMatOfQuadCoeffs θ) δ₀).Nonempty ∧
            G.algPLMEAll (symmMatOfQuadCoeffs θ) δ₀ = G.gneSet) ∧
        (G.gneSet = ∅ ↔ G.algPLMEAll (symmMatOfQuadCoeffs θ) δ₀ = ∅) := by
  have hae : ∀ J : LabelTuple N m, ∀ᵐ θ : QuadCoeffSpace N n ∂MeasureTheory.volume,
      (symmMatOfQuadCoeffs θ).PosDef → ∀ δ₀ > 0,
        G.algPLMEJChain J (symmMatOfQuadCoeffs θ) δ₀ (G.kktSlice J).ncard = none ∧
          G.algPLMEJ J (symmMatOfQuadCoeffs θ) δ₀ = G.kktSlice J ∩ G.gneSet := by
    intro J
    filter_upwards [ae_algPLMEJ_terminates_and_eq_kktSlice_inter_gneSet G J
      (hfin.subset (kktSlice_subset_kktSet G J))] with θ hθ hΘ δ₀ hδ₀
    exact ⟨(hθ hΘ δ₀ hδ₀).1, (hθ hΘ δ₀ hδ₀).2.1⟩
  filter_upwards [MeasureTheory.ae_all_iff.mpr hae] with θ hθ hΘ δ₀ hδ₀
  let Θ := symmMatOfQuadCoeffs θ
  have hall : G.algPLMEAll Θ δ₀ = G.gneSet := by
    rw [algPLMEAll_def, Set.iUnion₂_congr fun J _ ↦ (hθ J hΘ δ₀ hδ₀).2,
      ← Set.iUnion₂_inter, ← kktSet_eq_biUnion_kktSlice]
    exact Set.inter_eq_right.mpr (gneSet_subset_kktSet G)
  exact ⟨fun J _ ↦ (hθ J hΘ δ₀ hδ₀).1, hall, fun hne ↦ ⟨hall ▸ hne, hall⟩, by rw [hall]⟩

/-! ### Explicit nonconvex counterexample to un-filtered Proposition 4.3(i) -/

/-- One-player nonconvex polynomial GNEP with `f₁(x) = -x²` on `[-1, 1]`, having KKT slice
`𝒦_J = {0, -1}` at `J = ![{0}]` while `𝒮 = {-1, 1}` omits the local maximizer `0`. -/
noncomputable def prop4_3CounterexampleGNEP : QuasiLinearGNEP 1 (fun _ ↦ 1) (fun _ ↦ 2) where
  obj _ := -((MvPolynomial.X ⟨0, 0⟩) ^ 2)
  matA _ := Matrix.of ![![1], ![-1]]
  rhsB _ := ![MvPolynomial.C (-1), MvPolynomial.C (-1)]

/-- Definitional unfolding of `prop4_3CounterexampleGNEP`. -/
theorem prop4_3CounterexampleGNEP_def :
    prop4_3CounterexampleGNEP =
      { obj := fun _ ↦ -((MvPolynomial.X ⟨0, 0⟩) ^ 2)
        matA := fun _ ↦ Matrix.of ![![1], ![-1]]
        rhsB := fun _ ↦ ![MvPolynomial.C (-1), MvPolynomial.C (-1)] } := by
  rfl

/-- Label tuple `J = ![{0}]` selecting the lower bound constraint `x ≥ -1` in
`prop4_3CounterexampleGNEP`. -/
def prop4_3CounterexampleJ : LabelTuple 1 (fun _ ↦ 2) := ![{0}]

/-- Definitional unfolding of `prop4_3CounterexampleJ`. -/
theorem prop4_3CounterexampleJ_def : prop4_3CounterexampleJ = ![{0}] := by rfl

/-- Strategy profile `x = 0` in `prop4_3CounterexampleGNEP`. -/
def prop4_3ZeroProfile : StrategyProfile 1 (fun _ ↦ 1) := fun _ _ ↦ 0

/-- Strategy profile `x = -1` in `prop4_3CounterexampleGNEP`. -/
def prop4_3NegOneProfile : StrategyProfile 1 (fun _ ↦ 1) := fun _ _ ↦ -1

/-- Strategy profile `x = 1` in `prop4_3CounterexampleGNEP`. -/
def prop4_3PosOneProfile : StrategyProfile 1 (fun _ ↦ 1) := fun _ _ ↦ 1

/-- Explicit positive-definite quadratic objective matrix `Θ` for `prop4_3CounterexampleGNEP`
giving `θ_Θ(x) = 1 + (1 / 10) x + x²`. -/
noncomputable def prop4_3CounterexampleTheta :
    Matrix (AugStrategyIdx 1 (fun _ ↦ 1)) (AugStrategyIdx 1 (fun _ ↦ 1)) ℝ :=
  Matrix.of fun a b ↦ match a, b with
    | none, none => 1 | none, some _ => 1 / 20 | some _, none => 1 / 20 | some _, some _ => 1

/-- Entrywise characterization of `prop4_3CounterexampleTheta`. -/
@[simp] theorem prop4_3CounterexampleTheta_apply
    (a b : AugStrategyIdx 1 (fun _ ↦ 1)) :
    prop4_3CounterexampleTheta a b = match a, b with
      | none, none => 1
      | none, some _ => 1 / 20
      | some _, none => 1 / 20
      | some _, some _ => 1 := by
  rfl

private lemma counterexample_strategy_eq_iff (x y : StrategyProfile 1 (fun _ ↦ 1)) :
    x = y ↔ x 0 0 = y 0 0 :=
  ⟨fun h ↦ h ▸ rfl, fun h ↦ funext fun i ↦ Fin.eq_zero i ▸ funext fun j ↦ Fin.eq_zero j ▸ h⟩

private lemma counterexample_thetaEval_eq (x : StrategyProfile 1 (fun _ ↦ 1)) :
    thetaEval prop4_3CounterexampleTheta x = 1 + (1 / 10 : ℝ) * (x 0 0) + (x 0 0) ^ 2 := by
  rw [thetaEval_eq_sum]
  have huniq : (Finset.univ : Finset (StrategyIdx 1 (fun _ ↦ 1))) = {⟨0, 0⟩} := by
    ext ⟨i, j⟩; simp [Fin.eq_zero i, Fin.eq_zero j]
  simp only [Fintype.sum_option, prop4_3CounterexampleTheta_apply, augStrategyVec_none,
    augStrategyVec_some, huniq, Finset.sum_singleton, one_mul]; ring

/-- `prop4_3CounterexampleTheta` is symmetric positive definite. -/
theorem prop4_3CounterexampleTheta_posDef : prop4_3CounterexampleTheta.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (by ext a b; cases a <;> cases b <;> rfl) ?_
  intro v hv
  have hv' : v none ≠ 0 ∨ v (some ⟨0, 0⟩) ≠ 0 := by
    by_contra h; push Not at h; apply hv; ext a
    rcases a with _ | ⟨i, j⟩
    · exact h.1
    · rw [Fin.eq_zero i, Fin.eq_zero j]; exact h.2
  have huniq : (Finset.univ : Finset (StrategyIdx 1 (fun _ ↦ 1))) = {⟨0, 0⟩} := by
    ext ⟨i, j⟩; simp [Fin.eq_zero i, Fin.eq_zero j]
  have hcalc : star v ⬝ᵥ (prop4_3CounterexampleTheta *ᵥ v) =
      (v none + (1 / 20 : ℝ) * v (some ⟨0, 0⟩)) ^ 2 +
        (399 / 400 : ℝ) * (v (some ⟨0, 0⟩)) ^ 2 := by
    simp only [star_trivial, dotProduct, mulVec, Fintype.sum_option, huniq, Finset.sum_singleton,
      prop4_3CounterexampleTheta_apply]; ring
  rw [hcalc]
  rcases hv' with h0 | h1
  · by_cases h1' : v (some ⟨0, 0⟩) = 0
    · simp [h1', sq_pos_iff.mpr h0]
    · have hpos : 0 < (399 / 400 : ℝ) * (v (some ⟨0, 0⟩)) ^ 2 := by positivity
      linarith [sq_nonneg (v none + (1 / 20 : ℝ) * v (some ⟨0, 0⟩))]
  · have hpos : 0 < (399 / 400 : ℝ) * (v (some ⟨0, 0⟩)) ^ 2 := by positivity
    linarith [sq_nonneg (v none + (1 / 20 : ℝ) * v (some ⟨0, 0⟩))]

private lemma counterexample_slack_eq (x : StrategyProfile 1 (fun _ ↦ 1)) :
    prop4_3CounterexampleGNEP.constraintSlack 0 x = ![x 0 0 + 1, 1 - x 0 0] := by
  ext k; rw [constraintSlack_apply, evalRhsB_apply]
  fin_cases k <;> simp [prop4_3CounterexampleGNEP, mulVec, dotProduct]; ring

private lemma counterexample_vec_nonneg_iff (a : ℝ) :
    (0 : Fin 2 → ℝ) ≤ ![a + 1, 1 - a] ↔ -1 ≤ a ∧ a ≤ 1 := by
  refine ⟨fun h ↦ ?_, fun ⟨hl, hu⟩ k ↦ ?_⟩
  · have h0 := h 0; have h1 := h 1; simp at h0 h1; exact ⟨by linarith, by linarith⟩
  · fin_cases k <;> (simp; linarith)

private lemma counterexample_feasible_iff (x : StrategyProfile 1 (fun _ ↦ 1)) :
    x ∈ prop4_3CounterexampleGNEP.feasibleSet ↔ -1 ≤ x 0 0 ∧ x 0 0 ≤ 1 := by
  rw [mem_feasibleSet_iff_constraintSlack_nonneg, Fin.forall_fin_one, counterexample_slack_eq]
  exact counterexample_vec_nonneg_iff (x 0 0)

private lemma counterexample_grad_eq (x : StrategyProfile 1 (fun _ ↦ 1)) :
    prop4_3CounterexampleGNEP.partialGrad 0 x = ![-2 * x 0 0] := by
  ext j; rw [Fin.eq_zero j, partialGrad_apply]
  simp [prop4_3CounterexampleGNEP, sq, Derivation.leibniz, smul_eq_mul]; ring

/-- Explicit characterization of the slice `𝒦_J = {0, -1}` in `prop4_3CounterexampleGNEP`. -/
theorem prop4_3Counterexample_kktSlice_eq :
    prop4_3CounterexampleGNEP.kktSlice prop4_3CounterexampleJ =
      {prop4_3ZeroProfile, prop4_3NegOneProfile} := by
  have hsubA : prop4_3CounterexampleGNEP.subMatA 0 (prop4_3CounterexampleJ 0) =
      Matrix.of fun (_ : prop4_3CounterexampleJ 0) (_ : Fin 1) ↦ (1 : ℝ) := by
    ext k j; rw [Fin.eq_zero j]
    have hk : k.1 = 0 := by simpa [prop4_3CounterexampleJ] using k.2
    simp [subMatA_apply, prop4_3CounterexampleGNEP, hk]
  have huniqJ : (Finset.univ : Finset (prop4_3CounterexampleJ 0)) =
      {⟨0, by simp [prop4_3CounterexampleJ]⟩} := by
    ext a; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    ext; simpa [prop4_3CounterexampleJ] using a.2
  have hpLME_val : ∀ x (k : prop4_3CounterexampleJ 0),
      prop4_3CounterexampleGNEP.pLME 0 (prop4_3CounterexampleJ 0) x k = -2 * x 0 0 := by
    intro x k
    have hgram : (prop4_3CounterexampleGNEP.subMatA 0 (prop4_3CounterexampleJ 0) *
        (prop4_3CounterexampleGNEP.subMatA 0 (prop4_3CounterexampleJ 0))ᵀ) = 1 := by
      ext a b
      have ha : a = ⟨0, by simp [prop4_3CounterexampleJ]⟩ := by
        ext; simpa [prop4_3CounterexampleJ] using a.2
      have hb : b = ⟨0, by simp [prop4_3CounterexampleJ]⟩ := by
        ext; simpa [prop4_3CounterexampleJ] using b.2
      subst ha hb; simp [hsubA, Matrix.mul_apply]
    rw [pLME_def, hgram, inv_one, Matrix.one_mulVec, hsubA]
    simp [mulVec, dotProduct, counterexample_grad_eq]
  ext x
  simp only [mem_kktSlice_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
    counterexample_feasible_iff, Fin.forall_fin_one, isPlayerPLMEKKTAt_def,
    counterexample_strategy_eq_iff, prop4_3ZeroProfile, prop4_3NegOneProfile]
  constructor
  · rintro ⟨-, ⟨-, -, -, hperp⟩⟩
    have hsum := isVecPerp_iff.mp hperp
    simp only [dotProduct, huniqJ, Finset.sum_singleton, subConstraintSlack_apply,
      counterexample_slack_eq, Matrix.cons_val_zero, hpLME_val] at hsum
    rcases mul_eq_zero.mp hsum with h0 | h1
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · intro hx
    refine ⟨⟨by rcases hx with h | h <;> linarith, by rcases hx with h | h <;> linarith⟩,
      ?_, fun k ↦ ?_, fun k ↦ ?_, ?_⟩
    · ext j; rw [Fin.eq_zero j, counterexample_grad_eq]
      simp [mulVec, dotProduct, huniqJ, hpLME_val, hsubA]
    · rw [Pi.zero_apply, hpLME_val]; rcases hx with h | h <;> linarith
    · rw [Pi.zero_apply, subConstraintSlack_apply, counterexample_slack_eq]
      have hk : k.1 = 0 := by simpa [prop4_3CounterexampleJ] using k.2
      rw [hk]; simp only [Matrix.cons_val_zero]; rcases hx with h | h <;> linarith
    · rw [isVecPerp_iff, dotProduct, huniqJ, Finset.sum_singleton, hpLME_val,
        subConstraintSlack_apply, counterexample_slack_eq]
      rcases hx with h0 | h1
      · simp [h0]
      · simp [h1]

/-- The GNE set of `prop4_3CounterexampleGNEP` is `{-1, 1}`, excluding the local maximizer `0`. -/
theorem prop4_3Counterexample_gneSet_eq :
    prop4_3CounterexampleGNEP.gneSet = {prop4_3NegOneProfile, prop4_3PosOneProfile} := by
  ext x
  simp only [mem_gneSet_iff, isGNE_def, Fin.forall_fin_one, mem_playerMinimizerSet_iff,
    Set.mem_insert_iff, Set.mem_singleton_iff, counterexample_strategy_eq_iff,
    prop4_3NegOneProfile, prop4_3PosOneProfile]
  have hfeas : ∀ (y : StrategyProfile 1 (fun _ ↦ 1)) (ξ : Fin 1 → ℝ),
      ξ ∈ prop4_3CounterexampleGNEP.playerFeasibleSet 0 y ↔ -1 ≤ ξ 0 ∧ ξ 0 ≤ 1 := by
    intro y ξ
    rw [mem_playerFeasibleSet_iff_constraintSlack_nonneg, counterexample_slack_eq,
      Function.update_self]
    exact counterexample_vec_nonneg_iff (ξ 0)
  have heval : ∀ y : StrategyProfile 1 (fun _ ↦ 1),
      prop4_3CounterexampleGNEP.evalObj 0 y = -((y 0 0) ^ 2) := fun y ↦ by
    simp [evalObj_def, prop4_3CounterexampleGNEP]
  constructor
  · rintro ⟨hx, hmin⟩
    have hfx := (hfeas x (x 0)).mp hx
    have h1 := hmin (fun _ ↦ 1) ((hfeas x _).mpr ⟨by norm_num, by norm_num⟩)
    rw [heval, heval] at h1; simp only [Function.update_self] at h1
    have hsq : x 0 0 ^ 2 = 1 := by nlinarith [hfx.1, hfx.2, h1]
    rcases sq_eq_one_iff.mp hsq with hpos | hneg
    · exact Or.inr hpos
    · exact Or.inl hneg
  · intro h
    refine ⟨(hfeas x (x 0)).mpr ⟨by rcases h with h | h <;> linarith,
      by rcases h with h | h <;> linarith⟩, fun ξ hξ ↦ ?_⟩
    obtain ⟨hξl, hξu⟩ := (hfeas x ξ).mp hξ
    rw [heval, heval]; simp only [Function.update_self]; rcases h with h | h <;> nlinarith

/-- Explicit counterexample witnessing why raw `Set.range u` in Proposition 4.3(i) fails for
nonconvex GNEPs while `traceGNESet u` matches `𝒦_J ∩ 𝒮`: for `prop4_3CounterexampleGNEP`,
`Θ = prop4_3CounterexampleTheta` is positive definite with `θ_Θ` injective on `𝒦_J`, the
2-point sequence `u = ![0, -1]` is a valid branching trace terminating at `δ = 1 / 2`, yet
`Set.range u ≠ 𝒦_J ∩ 𝒮` whereas `traceGNESet u = 𝒦_J ∩ 𝒮`. -/
theorem prop4_3_counterexample_trace :
    let G := prop4_3CounterexampleGNEP
    let J := prop4_3CounterexampleJ
    let Θ := prop4_3CounterexampleTheta
    let u : Fin 2 → StrategyProfile 1 (fun _ ↦ 1) := ![prop4_3ZeroProfile, prop4_3NegOneProfile]
    Θ.PosDef ∧
      G.IsBranchingTrace J Θ u ∧
      G.thetaMaxVal J Θ (u (Fin.last 1)) (1 / 2) = thetaEval Θ (u (Fin.last 1)) ∧
      (G.branchMinPOP J Θ (u (Fin.last 1)) (1 / 2)).feasibleSet = ∅ ∧
      Set.range u ≠ G.kktSlice J ∩ G.gneSet ∧
      G.traceGNESet u = G.kktSlice J ∩ G.gneSet := by
  have hΘ := prop4_3CounterexampleTheta_posDef
  let u : Fin 2 → StrategyProfile 1 (fun _ ↦ 1) := ![prop4_3ZeroProfile, prop4_3NegOneProfile]
  have hθ0 : thetaEval prop4_3CounterexampleTheta prop4_3ZeroProfile = 1 := by
    rw [counterexample_thetaEval_eq]; simp [prop4_3ZeroProfile]
  have hθ1 : thetaEval prop4_3CounterexampleTheta prop4_3NegOneProfile = 19 / 10 := by
    rw [counterexample_thetaEval_eq]; simp [prop4_3NegOneProfile]; norm_num
  have hk0 : prop4_3ZeroProfile ∈ prop4_3CounterexampleGNEP.kktSlice prop4_3CounterexampleJ := by
    rw [prop4_3Counterexample_kktSlice_eq]; exact Or.inl rfl
  have hk1 : prop4_3NegOneProfile ∈ prop4_3CounterexampleGNEP.kktSlice prop4_3CounterexampleJ := by
    rw [prop4_3Counterexample_kktSlice_eq]; exact Or.inr rfl
  have hfirst : (prop4_3CounterexampleGNEP.firstKKTPOP prop4_3CounterexampleJ
      prop4_3CounterexampleTheta).IsMinimizer (flatStrategy (u 0)) := by
    rw [PolyOptProblem.isMinimizer_iff]
    refine ⟨by rw [mem_feasibleSet_firstKKTPOP_iff, unflatStrategy_flatStrategy]; exact hk0,
      fun w hw ↦ ?_⟩
    rw [mem_feasibleSet_firstKKTPOP_iff, prop4_3Counterexample_kktSlice_eq] at hw
    simp only [obj_firstKKTPOP, eval_thetaPoly_flat, unflatStrategy_flatStrategy]
    rcases hw with hw0 | hw1
    · rw [hw0]; rfl
    · rw [hw1]; change thetaEval prop4_3CounterexampleTheta prop4_3ZeroProfile ≤
        thetaEval prop4_3CounterexampleTheta prop4_3NegOneProfile; rw [hθ0, hθ1]; norm_num
  have hmax0 : prop4_3CounterexampleGNEP.thetaMaxVal prop4_3CounterexampleJ
      prop4_3CounterexampleTheta (u 0) (1 / 2) = thetaEval prop4_3CounterexampleTheta (u 0) := by
    refine (thetaMaxVal_eq_self_iff hΘ hk0 (by norm_num)).mpr fun v hv hv_lt ↦ ?_
    rw [prop4_3Counterexample_kktSlice_eq] at hv
    rcases hv with rfl | rfl
    · exact absurd hv_lt (lt_irrefl _)
    · rw [hθ0, hθ1]; norm_num
  have hmin1 : (prop4_3CounterexampleGNEP.branchMinPOP prop4_3CounterexampleJ
      prop4_3CounterexampleTheta (u 0) (1 / 2)).IsMinimizer (flatStrategy (u 1)) := by
    rw [PolyOptProblem.isMinimizer_iff]
    refine ⟨by
        rw [mem_feasibleSet_branchMinPOP_iff, unflatStrategy_flatStrategy]
        refine ⟨hk1, ?_⟩
        change thetaEval prop4_3CounterexampleTheta prop4_3ZeroProfile + 1 / 2 ≤
          thetaEval prop4_3CounterexampleTheta prop4_3NegOneProfile; rw [hθ0, hθ1]; norm_num,
      fun w hw ↦ ?_⟩
    rw [mem_feasibleSet_branchMinPOP_iff, prop4_3Counterexample_kktSlice_eq] at hw
    simp only [obj_branchMinPOP, eval_thetaPoly_flat, unflatStrategy_flatStrategy]
    rcases hw.1 with hw0 | hw1
    · exfalso; have hle := hw.2; rw [hw0] at hle
      change thetaEval prop4_3CounterexampleTheta prop4_3ZeroProfile + 1 / 2 ≤
        thetaEval prop4_3CounterexampleTheta prop4_3ZeroProfile at hle; linarith
    · rw [hw1]; rfl
  have htr : prop4_3CounterexampleGNEP.IsBranchingTrace prop4_3CounterexampleJ
      prop4_3CounterexampleTheta u :=
    (isBranchingTrace_def _ _ _ _).mpr
      ⟨hfirst, fun k ↦ Fin.eq_zero k ▸ ⟨1 / 2, by norm_num, hmax0, hmin1⟩⟩
  have hmax1 : prop4_3CounterexampleGNEP.thetaMaxVal prop4_3CounterexampleJ
      prop4_3CounterexampleTheta (u (Fin.last 1)) (1 / 2) =
      thetaEval prop4_3CounterexampleTheta (u (Fin.last 1)) := by
    refine (thetaMaxVal_eq_self_iff hΘ hk1 (by norm_num)).mpr fun v hv hv_lt ↦ ?_
    rw [prop4_3Counterexample_kktSlice_eq] at hv
    rcases hv with rfl | rfl
    · change thetaEval prop4_3CounterexampleTheta prop4_3NegOneProfile <
        thetaEval prop4_3CounterexampleTheta prop4_3ZeroProfile at hv_lt
      rw [hθ0, hθ1] at hv_lt; linarith
    · exact absurd hv_lt (lt_irrefl _)
  have hempty1 : (prop4_3CounterexampleGNEP.branchMinPOP prop4_3CounterexampleJ
      prop4_3CounterexampleTheta (u (Fin.last 1)) (1 / 2)).feasibleSet = ∅ := by
    ext z; simp only [Set.mem_empty_iff_false, iff_false]; intro hz
    rw [mem_feasibleSet_branchMinPOP_iff, prop4_3Counterexample_kktSlice_eq] at hz
    rcases hz.1 with hz0 | hz1
    · have hle := hz.2; rw [hz0] at hle
      change thetaEval prop4_3CounterexampleTheta prop4_3NegOneProfile + 1 / 2 ≤
        thetaEval prop4_3CounterexampleTheta prop4_3ZeroProfile at hle
      rw [hθ0, hθ1] at hle; linarith
    · have hle := hz.2; rw [hz1] at hle
      change thetaEval prop4_3CounterexampleTheta prop4_3NegOneProfile + 1 / 2 ≤
        thetaEval prop4_3CounterexampleTheta prop4_3NegOneProfile at hle; linarith
  have hinter : prop4_3CounterexampleGNEP.kktSlice prop4_3CounterexampleJ ∩
      prop4_3CounterexampleGNEP.gneSet = {prop4_3NegOneProfile} := by
    rw [prop4_3Counterexample_kktSlice_eq, prop4_3Counterexample_gneSet_eq]
    ext x; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      counterexample_strategy_eq_iff, prop4_3ZeroProfile, prop4_3NegOneProfile,
      prop4_3PosOneProfile]
    constructor
    · rintro ⟨h0 | h1, h2 | h3⟩ <;> linarith
    · intro h; exact ⟨Or.inr h, Or.inl h⟩
  have hne_range : Set.range u ≠
      prop4_3CounterexampleGNEP.kktSlice prop4_3CounterexampleJ ∩
        prop4_3CounterexampleGNEP.gneSet := by
    intro heq
    have hmem : prop4_3ZeroProfile ∈ ({prop4_3NegOneProfile} : Set _) := by
      rw [← hinter, ← heq]; exact ⟨0, rfl⟩
    have hc := congrArg (fun f : StrategyProfile 1 (fun _ ↦ 1) ↦ f 0 0)
      (Set.mem_singleton_iff.mp hmem)
    simp [prop4_3ZeroProfile, prop4_3NegOneProfile] at hc
  have htrace_eq : prop4_3CounterexampleGNEP.traceGNESet u =
      prop4_3CounterexampleGNEP.kktSlice prop4_3CounterexampleJ ∩
        prop4_3CounterexampleGNEP.gneSet := by
    rw [traceGNESet_eq_range_inter_gneSet htr, hinter]
    ext x
    simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_singleton_iff,
      prop4_3Counterexample_gneSet_eq, Set.mem_insert_iff, counterexample_strategy_eq_iff,
      prop4_3NegOneProfile, prop4_3PosOneProfile]
    constructor
    · rintro ⟨⟨k, hk⟩, h0 | h1⟩
      · exact h0
      · fin_cases k
        · change (0 : ℝ) = x 0 0 at hk; linarith
        · change (-1 : ℝ) = x 0 0 at hk; linarith
    · intro hx; exact ⟨⟨1, by change (-1 : ℝ) = x 0 0; exact hx.symm⟩, Or.inl hx⟩
  exact ⟨hΘ, htr, hmax1, hempty1, hne_range, htrace_eq⟩

end Papers.arxiv_2405_03926
