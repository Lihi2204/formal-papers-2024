module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moritz Heinlein, Sankaranarayanan
   Subramanian, Sergio Lucia, "Robust Model Predictive Control Exploiting Monotonicity
   Properties", arXiv:2408.17348 (v3), https://arxiv.org/abs/2408.17348, DOI:
   https://doi.org/10.1109/TAC.2025.3558137. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.InvariantSet
public import PaperLib.Optimization.Control.MixedMonotone
public import PaperLib.Optimization.Control.StateRollout
public import PaperLib.Optimization.Control.TightDecomposition
public import Papers.arxiv_2408_17348.BoxPartition

/-!
# Reachable Sets, Decomposition Properties, and Partitioned Robust MPC Definitions

Formalizes the reachable-set propositions and remarks of Sections II–IV of Heinlein, Subramanian,
and Lucia (`arXiv:2408.17348v3`) directly on canonical `Dynamics` carriers, together with the
feasibility, terminal-set, closed-loop trajectory, optimality, relaxed-terminal, and coupled
feedback MPC predicates used in subsequent modules.

## Main declarations

1. **Sections II & IV-A propositions and remarks**: `Papers.arxiv_2408_17348.prop_reach_sets`,
   `Papers.arxiv_2408_17348.prop_reach_sets_tightest`,
   `Papers.arxiv_2408_17348.rem_box_constraints_convex`,
   `Papers.arxiv_2408_17348.rem_box_constraints_polytope`,
   `Papers.arxiv_2408_17348.prop_reach_sets_mixed_mon`,
   `Papers.arxiv_2408_17348.prop_tight_decomp`,
   `Papers.arxiv_2408_17348.rem_linear_decomp`, and
   `Papers.arxiv_2408_17348.termwise_sum_relaxation`.
2. **Partitioned closed-loop robust MPC predicates**:
   `Papers.arxiv_2408_17348.IsMixedMonotoneMPCFeasibleOn`,
   `Papers.arxiv_2408_17348.IsMixedMonotoneMPCFeasible`,
   `Papers.arxiv_2408_17348.IsMonotoneMPCFeasible`,
   `Papers.arxiv_2408_17348.monotoneMPCFeasible_openLoop_iff`,
   `Papers.arxiv_2408_17348.IsMixedMonotoneTerminalSetOn`,
   `Papers.arxiv_2408_17348.IsMixedMonotoneTerminalSet`,
   `Papers.arxiv_2408_17348.IsMixedMonotoneTerminalSet.isRobustControlInvariantSet`,
   `Papers.arxiv_2408_17348.closedLoopState`,
   `Papers.arxiv_2408_17348.closedLoopState_eq_stateRollout`,
   `Papers.arxiv_2408_17348.IsMixedMonotoneMPCOptimal`,
   `Papers.arxiv_2408_17348.closedLoopOptimalMPCLaw`, and
   `Papers.arxiv_2408_17348.closedLoopOptimalMPCLaw_spec`.
3. **Relaxed-terminal and coupled-constraint feedback MPC predicates**:
   `Papers.arxiv_2408_17348.IsRelaxedTerminalMixedMonotoneMPCFeasible`,
   `Papers.arxiv_2408_17348.IsCoupledConstraintDecomp`,
   `Papers.arxiv_2408_17348.IsCoupledFeedbackMPCFeasible`, and
   `Papers.arxiv_2408_17348.IsCoupledFeedbackTerminalSet`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2408.17348v3`):
- `\label{def:monotone}`,
  `\label{rem:linear_decomp}`: Section 1 below.
- `\label{eq:Closed_Loop}`, `\label{ass:constraint_function}`:
  Sections 2–3 below.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for Corollary 1 (Section IV-B).
-/

public section

namespace Papers.arxiv_2408_17348

open Dynamics PaperLib.Dynamics Matrix

/-! ### 1. Reachable Sets, Tight Decomposition, and Remarks (Sections II–IV-A) -/

section ReachabilityAndDecompositions

variable {n_x n_u n_p : ℕ}

/-- One-step hyperrectangular reachable-set enclosure for monotone systems
(Proposition 1). -/
theorem prop_reach_sets
    {f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_p → ℝ) → (Fin n_x → ℝ)}
    {𝕏 : Set (Fin n_x → ℝ)} {𝕌 : Set (Fin n_u → ℝ)} {ℙ : Set (Fin n_p → ℝ)}
    (hf : IsMonotoneSystemOn f 𝕏 𝕌 ℙ)
    {xL xU x : Fin n_x → ℝ} {u : Fin n_u → ℝ} {pL pU p : Fin n_p → ℝ}
    (h𝕏 : Set.Icc xL xU ⊆ 𝕏) (hℙ : Set.Icc pL pU ⊆ ℙ)
    (hx : x ∈ Set.Icc xL xU) (hu : u ∈ 𝕌) (hp : p ∈ Set.Icc pL pU) :
    f x u p ∈ Set.Icc (f xL u pL) (f xU u pU) :=
  apply_mem_Icc_of_isMonotoneSystemOn hf h𝕏 hℙ hx hu hp

/-- The hyperrectangle `[f(x⁻, u, p⁻), f(x⁺, u, p⁺)]` is the tightest hyperrectangular outer
approximation of the one-step reachable set of a monotone system (Section II). -/
theorem prop_reach_sets_tightest
    {f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_p → ℝ) → (Fin n_x → ℝ)}
    {𝕏 : Set (Fin n_x → ℝ)} {𝕌 : Set (Fin n_u → ℝ)} {ℙ : Set (Fin n_p → ℝ)}
    (hf : IsMonotoneSystemOn f 𝕏 𝕌 ℙ)
    {xL xU a b : Fin n_x → ℝ} {u : Fin n_u → ℝ} {pL pU : Fin n_p → ℝ}
    (hx : xL ≤ xU) (hp : pL ≤ pU)
    (h𝕏 : Set.Icc xL xU ⊆ 𝕏) (hℙ : Set.Icc pL pU ⊆ ℙ) (hu : u ∈ 𝕌) :
    (∀ x ∈ Set.Icc xL xU, ∀ p ∈ Set.Icc pL pU, f x u p ∈ Set.Icc a b) ↔
      Set.Icc (f xL u pL) (f xU u pU) ⊆ Set.Icc a b :=
  reachableSet_tightest_Icc_of_isMonotoneSystemOn hf hx hp h𝕏 hℙ hu

/-- Vertex-enumeration characterization of hyperrectangle inclusion in an arbitrary convex state
constraint set `𝕏` (Remark 3). -/
theorem rem_box_constraints_convex {𝕏 : Set (Fin n_x → ℝ)} (h𝕏 : Convex ℝ 𝕏)
    {xL xU : Fin n_x → ℝ} (hx : xL ≤ xU) :
    Set.Icc xL xU ⊆ 𝕏 ↔ ∀ σ : Fin n_x → Bool, boxCorner xL xU σ ∈ 𝕏 :=
  Icc_subset_convex_iff_forall_boxCorner h𝕏 hx

/-- Polytopic hyperrectangle inclusion characterization via positive/negative matrix splitting
(Remark 3). -/
theorem rem_box_constraints_polytope {m : ℕ} (C : Matrix (Fin m) (Fin n_x) ℝ) (q : Fin m → ℝ)
    {xL xU : Fin n_x → ℝ} (hx : xL ≤ xU) :
    Set.Icc xL xU ⊆ {x | C *ᵥ x ≤ q} ↔ posPartMat C *ᵥ xU + negPartMat C *ᵥ xL ≤ q :=
  Icc_subset_polyhedron_iff C q hx

/-- One-step hyperrectangular reachable-set enclosure for mixed-monotone systems with a
decomposition function `d` (Proposition 2). -/
theorem prop_reach_sets_mixed_mon
    {f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_p → ℝ) → (Fin n_x → ℝ)}
    {d : (Fin n_x → ℝ) → (Fin n_p → ℝ) → (Fin n_u → ℝ) →
      (Fin n_x → ℝ) → (Fin n_p → ℝ) → (Fin n_x → ℝ)}
    {𝕏 : Set (Fin n_x → ℝ)} {𝕌 : Set (Fin n_u → ℝ)} {ℙ : Set (Fin n_p → ℝ)}
    (hd : IsDecompositionFun f d 𝕏 𝕌 ℙ)
    {xL xU x : Fin n_x → ℝ} {u : Fin n_u → ℝ} {pL pU p : Fin n_p → ℝ}
    (h𝕏 : Set.Icc xL xU ⊆ 𝕏) (hℙ : Set.Icc pL pU ⊆ ℙ)
    (hx : x ∈ Set.Icc xL xU) (hu : u ∈ 𝕌) (hp : p ∈ Set.Icc pL pU) :
    f x u p ∈ Set.Icc (d xL pL u xU pU) (d xU pU u xL pL) :=
  apply_mem_Icc_of_isDecompositionFun hd h𝕏 hℙ hx hu hp

/-- Existence, comparable-pair min/max characterization, and tightness of the tightest
decomposition function for any continuous system (Proposition 3). -/
theorem prop_tight_decomp
    {f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_p → ℝ) → (Fin n_x → ℝ)}
    (hf : Continuous
      (fun q : (Fin n_x → ℝ) × (Fin n_u → ℝ) × (Fin n_p → ℝ) ↦ f q.1 q.2.1 q.2.2))
    (𝕏 : Set (Fin n_x → ℝ)) (𝕌 : Set (Fin n_u → ℝ)) (ℙ : Set (Fin n_p → ℝ)) :
    ∃ d : (Fin n_x → ℝ) → (Fin n_p → ℝ) → (Fin n_u → ℝ) →
        (Fin n_x → ℝ) → (Fin n_p → ℝ) → (Fin n_x → ℝ),
      IsDecompositionFun f d 𝕏 𝕌 ℙ ∧
      (∀ x₁ x₂ p₁ p₂ u i, x₁ ≤ x₂ → p₁ ≤ p₂ →
        d x₁ p₁ u x₂ p₂ i = sInf ((fun q : (Fin n_x → ℝ) × (Fin n_p → ℝ) ↦ f q.1 u q.2 i) ''
          (Set.Icc x₁ x₂ ×ˢ Set.Icc p₁ p₂))) ∧
      (∀ x₁ x₂ p₁ p₂ u i, x₂ ≤ x₁ → p₂ ≤ p₁ →
        d x₁ p₁ u x₂ p₂ i = sSup ((fun q : (Fin n_x → ℝ) × (Fin n_p → ℝ) ↦ f q.1 u q.2 i) ''
          (Set.Icc x₂ x₁ ×ˢ Set.Icc p₂ p₁))) ∧
      (∀ d', IsDecompositionFun f d' 𝕏 𝕌 ℙ →
        ∀ xL xU pL pU u, xL ≤ xU → pL ≤ pU →
          Set.Icc xL xU ⊆ 𝕏 → Set.Icc pL pU ⊆ ℙ → u ∈ 𝕌 →
          Set.Icc (d xL pL u xU pU) (d xU pU u xL pL) ⊆
            Set.Icc (d' xL pL u xU pU) (d' xU pU u xL pL)) :=
  ⟨tightDecompFun f, isDecompositionFun_tightDecompFun hf 𝕏 𝕌 ℙ,
   fun _ _ _ _ u i hx hp ↦ tightDecompFun_eq_sInf_of_le f hx hp u i,
   fun _ _ _ _ u i hx hp ↦ tightDecompFun_eq_sSup_of_le f hx hp u i,
   fun _ hd' _ _ _ _ _ hx hp h𝕏 hℙ hu ↦
     Icc_tightDecompFun_subset_of_isDecompositionFun hd' hx hp h𝕏 hℙ hu⟩

/-- Linear-system decomposition via arbitrary nonnegative/nonpositive matrix splittings
`A = A⁺ + A⁻`, `E = E⁺ + E⁻` (Remark 4). -/
theorem rem_linear_decomp
    {A Apos Aneg : Matrix (Fin n_x) (Fin n_x) ℝ}
    {B : Matrix (Fin n_x) (Fin n_u) ℝ}
    {E Epos Eneg : Matrix (Fin n_x) (Fin n_p) ℝ}
    (hA : Apos + Aneg = A) (hApos : ∀ i j, 0 ≤ Apos i j) (hAneg : ∀ i j, Aneg i j ≤ 0)
    (hE : Epos + Eneg = E) (hEpos : ∀ i l, 0 ≤ Epos i l) (hEneg : ∀ i l, Eneg i l ≤ 0)
    (𝕏 : Set (Fin n_x → ℝ)) (𝕌 : Set (Fin n_u → ℝ)) (ℙ : Set (Fin n_p → ℝ)) :
    IsDecompositionFun (fun x u p ↦ A *ᵥ x + B *ᵥ u + E *ᵥ p)
      (fun x₁ p₁ u x₂ p₂ ↦ Apos *ᵥ x₁ + Aneg *ᵥ x₂ + Epos *ᵥ p₁ + Eneg *ᵥ p₂ + B *ᵥ u)
      𝕏 𝕌 ℙ :=
  isDecompositionFun_linearSplit hA hApos hAneg hE hEpos hEneg 𝕏 𝕌 ℙ

/-- Termwise sum relaxation of the tight decomposition function in both the min-order and
max-order regimes (Section IV-A, lines 1206–1217). -/
theorem termwise_sum_relaxation
    {f₁ f₂ : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_p → ℝ) → (Fin n_x → ℝ)}
    (hf₁ : Continuous
      (fun q : (Fin n_x → ℝ) × (Fin n_u → ℝ) × (Fin n_p → ℝ) ↦ f₁ q.1 q.2.1 q.2.2))
    (hf₂ : Continuous
      (fun q : (Fin n_x → ℝ) × (Fin n_u → ℝ) × (Fin n_p → ℝ) ↦ f₂ q.1 q.2.1 q.2.2))
    (𝕏 : Set (Fin n_x → ℝ)) (𝕌 : Set (Fin n_u → ℝ)) (ℙ : Set (Fin n_p → ℝ)) :
    IsDecompositionFun (fun x u p ↦ f₁ x u p + f₂ x u p)
      (fun x₁ p₁ u x₂ p₂ ↦ tightDecompFun f₁ x₁ p₁ u x₂ p₂ + tightDecompFun f₂ x₁ p₁ u x₂ p₂)
      𝕏 𝕌 ℙ ∧
    (∀ x₁ x₂ p₁ p₂ u, x₁ ≤ x₂ → p₁ ≤ p₂ →
      tightDecompFun f₁ x₁ p₁ u x₂ p₂ + tightDecompFun f₂ x₁ p₁ u x₂ p₂ ≤
        tightDecompFun (fun x u p ↦ f₁ x u p + f₂ x u p) x₁ p₁ u x₂ p₂) ∧
    (∀ x₁ x₂ p₁ p₂ u, x₂ ≤ x₁ → p₂ ≤ p₁ →
      tightDecompFun (fun x u p ↦ f₁ x u p + f₂ x u p) x₁ p₁ u x₂ p₂ ≤
        tightDecompFun f₁ x₁ p₁ u x₂ p₂ + tightDecompFun f₂ x₁ p₁ u x₂ p₂) :=
  ⟨(isDecompositionFun_tightDecompFun hf₁ 𝕏 𝕌 ℙ).add (isDecompositionFun_tightDecompFun hf₂ 𝕏 𝕌 ℙ),
   fun _ _ _ _ u hx hp ↦ tightDecompFun_add_le hf₁ hf₂ hx hp u,
   fun _ _ _ _ u hx hp ↦ le_tightDecompFun_add hf₁ hf₂ hx hp u⟩

end ReachabilityAndDecompositions

/-! ### 2. Partitioned Closed-Loop Robust MPC Predicates (Sections III & IV-A) -/

section MPCPredicates

/-- Partitioned closed-loop mixed-monotone MPC feasibility on a general state constraint set `𝕏`. -/
def IsMixedMonotoneMPCFeasibleOn {n_x n_u n_p μ_s n_h N : ℕ} [NeZero μ_s] [NeZero N]
    (d : (Fin n_x → ℝ) → (Fin n_p → ℝ) → (Fin n_u → ℝ) →
      (Fin n_x → ℝ) → (Fin n_p → ℝ) → (Fin n_x → ℝ))
    (𝕏 : Set (Fin n_x → ℝ)) (𝕌 : Set (Fin n_u → ℝ)) (pMin pMax : Fin n_p → ℝ)
    (xRCISMin xRCISMax : Fin n_x → ℝ)
    (h : (Fin μ_s → (Fin n_x → ℝ) × (Fin n_x → ℝ)) → (Fin n_h → ℝ)) (x₀ : Fin n_x → ℝ)
    (xMinus xPlus : Fin (N + 1) → Fin μ_s → (Fin n_x → ℝ))
    (u : Fin N → Fin μ_s → (Fin n_u → ℝ)) : Prop :=
  (∀ s, xMinus 0 s = x₀) ∧ (∀ s, xPlus 0 s = x₀) ∧
    (∀ (k : Fin N) (s : Fin μ_s),
      d (xPlus k.castSucc s) pMax (u k s) (xMinus k.castSucc s) pMin ≤
        xPlus k.succ (sLast μ_s)) ∧
    (∀ (k : Fin N) (s : Fin μ_s),
      xMinus k.succ (sFirst μ_s) ≤
        d (xMinus k.castSucc s) pMin (u k s) (xPlus k.castSucc s) pMax) ∧
    (∀ k : Fin N,
      Set.Icc (xMinus k.castSucc (sFirst μ_s)) (xPlus k.castSucc (sLast μ_s)) ⊆ 𝕏) ∧
    (∀ (k : Fin N) (s : Fin μ_s), u k s ∈ 𝕌) ∧
    Set.Icc (xMinus (Fin.last N) (sFirst μ_s)) (xPlus (Fin.last N) (sLast μ_s)) ⊆
      Set.Icc xRCISMin xRCISMax ∧
    (∀ s, u 0 (sFirst μ_s) = u 0 s) ∧
    (∀ k : Fin N, h (fun s ↦ (xMinus k.castSucc s, xPlus k.castSucc s)) ≤ 0)

/-- Characterization of `IsMixedMonotoneMPCFeasibleOn`. -/
@[simp, grind =] theorem isMixedMonotoneMPCFeasibleOn_iff
    {n_x n_u n_p μ_s n_h N : ℕ} [NeZero μ_s] [NeZero N]
    (d : (Fin n_x → ℝ) → (Fin n_p → ℝ) → (Fin n_u → ℝ) →
      (Fin n_x → ℝ) → (Fin n_p → ℝ) → (Fin n_x → ℝ))
    (𝕏 : Set (Fin n_x → ℝ)) (𝕌 : Set (Fin n_u → ℝ)) (pMin pMax : Fin n_p → ℝ)
    (xRCISMin xRCISMax : Fin n_x → ℝ)
    (h : (Fin μ_s → (Fin n_x → ℝ) × (Fin n_x → ℝ)) → (Fin n_h → ℝ)) (x₀ : Fin n_x → ℝ)
    (xMinus xPlus : Fin (N + 1) → Fin μ_s → (Fin n_x → ℝ))
    (u : Fin N → Fin μ_s → (Fin n_u → ℝ)) :
    IsMixedMonotoneMPCFeasibleOn d 𝕏 𝕌 pMin pMax xRCISMin xRCISMax h x₀ xMinus xPlus u ↔
      (∀ s, xMinus 0 s = x₀) ∧ (∀ s, xPlus 0 s = x₀) ∧
        (∀ (k : Fin N) (s : Fin μ_s),
          d (xPlus k.castSucc s) pMax (u k s) (xMinus k.castSucc s) pMin ≤
            xPlus k.succ (sLast μ_s)) ∧
        (∀ (k : Fin N) (s : Fin μ_s),
          xMinus k.succ (sFirst μ_s) ≤
            d (xMinus k.castSucc s) pMin (u k s) (xPlus k.castSucc s) pMax) ∧
        (∀ k : Fin N,
          Set.Icc (xMinus k.castSucc (sFirst μ_s)) (xPlus k.castSucc (sLast μ_s)) ⊆ 𝕏) ∧
        (∀ (k : Fin N) (s : Fin μ_s), u k s ∈ 𝕌) ∧
        Set.Icc (xMinus (Fin.last N) (sFirst μ_s)) (xPlus (Fin.last N) (sLast μ_s)) ⊆
          Set.Icc xRCISMin xRCISMax ∧
        (∀ s, u 0 (sFirst μ_s) = u 0 s) ∧
        (∀ k : Fin N, h (fun s ↦ (xMinus k.castSucc s, xPlus k.castSucc s)) ≤ 0) := Iff.rfl

/-- Feasibility predicate for partitioned closed-loop mixed-monotone robust MPC
`𝒫_N^{CL_d}(x₀)`. -/
def IsMixedMonotoneMPCFeasible {n_x n_u n_p μ_s n_h N : ℕ} [NeZero μ_s] [NeZero N]
    (d : (Fin n_x → ℝ) → (Fin n_p → ℝ) → (Fin n_u → ℝ) →
      (Fin n_x → ℝ) → (Fin n_p → ℝ) → (Fin n_x → ℝ))
    (xMin xMax : Fin n_x → ℝ) (𝕌 : Set (Fin n_u → ℝ)) (pMin pMax : Fin n_p → ℝ)
    (xRCISMin xRCISMax : Fin n_x → ℝ)
    (h : (Fin μ_s → (Fin n_x → ℝ) × (Fin n_x → ℝ)) → (Fin n_h → ℝ)) (x₀ : Fin n_x → ℝ)
    (xMinus xPlus : Fin (N + 1) → Fin μ_s → (Fin n_x → ℝ))
    (u : Fin N → Fin μ_s → (Fin n_u → ℝ)) : Prop :=
  IsMixedMonotoneMPCFeasibleOn d (Set.Icc xMin xMax) 𝕌 pMin pMax
    xRCISMin xRCISMax h x₀ xMinus xPlus u

/-- Characterization of `IsMixedMonotoneMPCFeasible`. -/
@[simp, grind =] theorem isMixedMonotoneMPCFeasible_iff
    {n_x n_u n_p μ_s n_h N : ℕ} [NeZero μ_s] [NeZero N]
    (d : (Fin n_x → ℝ) → (Fin n_p → ℝ) → (Fin n_u → ℝ) →
      (Fin n_x → ℝ) → (Fin n_p → ℝ) → (Fin n_x → ℝ))
    (xMin xMax : Fin n_x → ℝ) (𝕌 : Set (Fin n_u → ℝ)) (pMin pMax : Fin n_p → ℝ)
    (xRCISMin xRCISMax : Fin n_x → ℝ)
    (h : (Fin μ_s → (Fin n_x → ℝ) × (Fin n_x → ℝ)) → (Fin n_h → ℝ)) (x₀ : Fin n_x → ℝ)
    (xMinus xPlus : Fin (N + 1) → Fin μ_s → (Fin n_x → ℝ))
    (u : Fin N → Fin μ_s → (Fin n_u → ℝ)) :
    IsMixedMonotoneMPCFeasible d xMin xMax 𝕌 pMin pMax xRCISMin xRCISMax h x₀ xMinus xPlus u ↔
      IsMixedMonotoneMPCFeasibleOn d (Set.Icc xMin xMax) 𝕌 pMin pMax
        xRCISMin xRCISMax h x₀ xMinus xPlus u := Iff.rfl

/-- Feasibility predicate for partitioned closed-loop monotone MPC `𝒫_N^{CL}(x₀)`, specializing
`d` to `fun x p u _ _ ↦ f x u p`. -/
def IsMonotoneMPCFeasible {n_x n_u n_p μ_s n_h N : ℕ} [NeZero μ_s] [NeZero N]
    (f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_p → ℝ) → (Fin n_x → ℝ))
    (xMin xMax : Fin n_x → ℝ) (𝕌 : Set (Fin n_u → ℝ)) (pMin pMax : Fin n_p → ℝ)
    (xRCISMin xRCISMax : Fin n_x → ℝ)
    (h : (Fin μ_s → (Fin n_x → ℝ) × (Fin n_x → ℝ)) → (Fin n_h → ℝ)) (x₀ : Fin n_x → ℝ)
    (xMinus xPlus : Fin (N + 1) → Fin μ_s → (Fin n_x → ℝ))
    (u : Fin N → Fin μ_s → (Fin n_u → ℝ)) : Prop :=
  IsMixedMonotoneMPCFeasible (fun x p u _ _ ↦ f x u p)
    xMin xMax 𝕌 pMin pMax xRCISMin xRCISMax h x₀ xMinus xPlus u

/-- Characterization of `IsMonotoneMPCFeasible`. -/
@[simp, grind =] theorem isMonotoneMPCFeasible_iff
    {n_x n_u n_p μ_s n_h N : ℕ} [NeZero μ_s] [NeZero N]
    (f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_p → ℝ) → (Fin n_x → ℝ))
    (xMin xMax : Fin n_x → ℝ) (𝕌 : Set (Fin n_u → ℝ)) (pMin pMax : Fin n_p → ℝ)
    (xRCISMin xRCISMax : Fin n_x → ℝ)
    (h : (Fin μ_s → (Fin n_x → ℝ) × (Fin n_x → ℝ)) → (Fin n_h → ℝ)) (x₀ : Fin n_x → ℝ)
    (xMinus xPlus : Fin (N + 1) → Fin μ_s → (Fin n_x → ℝ))
    (u : Fin N → Fin μ_s → (Fin n_u → ℝ)) :
    IsMonotoneMPCFeasible f xMin xMax 𝕌 pMin pMax xRCISMin xRCISMax h x₀ xMinus xPlus u ↔
      IsMixedMonotoneMPCFeasible (fun x p u _ _ ↦ f x u p)
        xMin xMax 𝕌 pMin pMax xRCISMin xRCISMax h x₀ xMinus xPlus u := Iff.rfl

/-- At `μ_s = 1`, `IsMonotoneMPCFeasible` reduces to single-trajectory open-loop robust MPC
`𝒫_N^{OL}(x₀)` (Section III). -/
theorem monotoneMPCFeasible_openLoop_iff {n_x n_u n_p N : ℕ} [NeZero N]
    (f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_p → ℝ) → (Fin n_x → ℝ))
    (xMin xMax : Fin n_x → ℝ) (𝕌 : Set (Fin n_u → ℝ)) (pMin pMax : Fin n_p → ℝ)
    (xRCISMin xRCISMax x₀ : Fin n_x → ℝ)
    (xMinus xPlus : Fin (N + 1) → Fin 1 → (Fin n_x → ℝ))
    (u : Fin N → Fin 1 → (Fin n_u → ℝ)) :
    IsMonotoneMPCFeasible f xMin xMax 𝕌 pMin pMax xRCISMin xRCISMax
        (fun boxes : Fin 1 → (Fin n_x → ℝ) × (Fin n_x → ℝ) ↦
          (boxes (sFirst 1)).1 - (boxes (sLast 1)).2) x₀ xMinus xPlus u ↔
      xMinus 0 0 = x₀ ∧ xPlus 0 0 = x₀ ∧
        (∀ k : Fin N, f (xPlus k.castSucc 0) (u k 0) pMax ≤ xPlus k.succ 0) ∧
        (∀ k : Fin N, xMinus k.succ 0 ≤ f (xMinus k.castSucc 0) (u k 0) pMin) ∧
        (∀ k : Fin N, Set.Icc (xMinus k.castSucc 0) (xPlus k.castSucc 0) ⊆ Set.Icc xMin xMax) ∧
        (∀ k : Fin N, u k 0 ∈ 𝕌) ∧
        Set.Icc (xMinus (Fin.last N) 0) (xPlus (Fin.last N) 0) ⊆ Set.Icc xRCISMin xRCISMax ∧
        (∀ k : Fin N, xMinus k.castSucc 0 ≤ xPlus k.castSucc 0) := by
  simp only [isMonotoneMPCFeasible_iff, isMixedMonotoneMPCFeasible_iff,
    isMixedMonotoneMPCFeasibleOn_iff, sFirst_def, sLast_def]
  have hfin1 : ∀ {P : Fin 1 → Prop}, (∀ s : Fin 1, P s) ↔ P 0 := fun {P} ↦
    ⟨fun h ↦ h 0, fun h s ↦ Subsingleton.elim s 0 ▸ h⟩
  simp only [hfin1, sub_nonpos, true_and]; tauto

/-- Partitioned robust control invariant terminal set on a general state constraint set `𝕏`. -/
def IsMixedMonotoneTerminalSetOn {n_x n_u n_p μ_s n_h : ℕ} [NeZero μ_s]
    (d : (Fin n_x → ℝ) → (Fin n_p → ℝ) → (Fin n_u → ℝ) →
      (Fin n_x → ℝ) → (Fin n_p → ℝ) → (Fin n_x → ℝ))
    (𝕏 : Set (Fin n_x → ℝ)) (𝕌 : Set (Fin n_u → ℝ)) (pMin pMax : Fin n_p → ℝ)
    (xRCISMin xRCISMax : Fin n_x → ℝ)
    (h : (Fin μ_s → (Fin n_x → ℝ) × (Fin n_x → ℝ)) → (Fin n_h → ℝ))
    (xRCISMinus xRCISPlus : Fin μ_s → (Fin n_x → ℝ)) (uRCIS : Fin μ_s → (Fin n_u → ℝ)) : Prop :=
  xRCISMin = xRCISMinus (sFirst μ_s) ∧ xRCISMax = xRCISPlus (sLast μ_s) ∧
    Set.Icc xRCISMin xRCISMax ⊆ 𝕏 ∧ h (fun s ↦ (xRCISMinus s, xRCISPlus s)) ≤ 0 ∧
    (∀ s, uRCIS s ∈ 𝕌) ∧
    (∀ s, d (xRCISMinus s) pMin (uRCIS s) (xRCISPlus s) pMax ∈ Set.Icc xRCISMin xRCISMax) ∧
    (∀ s, d (xRCISPlus s) pMax (uRCIS s) (xRCISMinus s) pMin ∈ Set.Icc xRCISMin xRCISMax)

/-- Characterization of `IsMixedMonotoneTerminalSetOn`. -/
@[simp, grind =] theorem isMixedMonotoneTerminalSetOn_iff {n_x n_u n_p μ_s n_h : ℕ} [NeZero μ_s]
    (d : (Fin n_x → ℝ) → (Fin n_p → ℝ) → (Fin n_u → ℝ) →
      (Fin n_x → ℝ) → (Fin n_p → ℝ) → (Fin n_x → ℝ))
    (𝕏 : Set (Fin n_x → ℝ)) (𝕌 : Set (Fin n_u → ℝ)) (pMin pMax : Fin n_p → ℝ)
    (xRCISMin xRCISMax : Fin n_x → ℝ)
    (h : (Fin μ_s → (Fin n_x → ℝ) × (Fin n_x → ℝ)) → (Fin n_h → ℝ))
    (xRCISMinus xRCISPlus : Fin μ_s → (Fin n_x → ℝ)) (uRCIS : Fin μ_s → (Fin n_u → ℝ)) :
    IsMixedMonotoneTerminalSetOn d 𝕏 𝕌 pMin pMax xRCISMin xRCISMax
        h xRCISMinus xRCISPlus uRCIS ↔
      xRCISMin = xRCISMinus (sFirst μ_s) ∧ xRCISMax = xRCISPlus (sLast μ_s) ∧
        Set.Icc xRCISMin xRCISMax ⊆ 𝕏 ∧ h (fun s ↦ (xRCISMinus s, xRCISPlus s)) ≤ 0 ∧
        (∀ s, uRCIS s ∈ 𝕌) ∧
        (∀ s, d (xRCISMinus s) pMin (uRCIS s) (xRCISPlus s) pMax ∈ Set.Icc xRCISMin xRCISMax) ∧
        (∀ s, d (xRCISPlus s) pMax (uRCIS s) (xRCISMinus s) pMin ∈
          Set.Icc xRCISMin xRCISMax) := Iff.rfl

/-- Partitioned robust control invariant terminal set `Set.Icc xRCISMin xRCISMax` for `d`
(Assumptions 3 & 4, Figure 3). -/
def IsMixedMonotoneTerminalSet {n_x n_u n_p μ_s n_h : ℕ} [NeZero μ_s]
    (d : (Fin n_x → ℝ) → (Fin n_p → ℝ) → (Fin n_u → ℝ) →
      (Fin n_x → ℝ) → (Fin n_p → ℝ) → (Fin n_x → ℝ))
    (xMin xMax : Fin n_x → ℝ) (𝕌 : Set (Fin n_u → ℝ)) (pMin pMax : Fin n_p → ℝ)
    (xRCISMin xRCISMax : Fin n_x → ℝ)
    (h : (Fin μ_s → (Fin n_x → ℝ) × (Fin n_x → ℝ)) → (Fin n_h → ℝ))
    (xRCISMinus xRCISPlus : Fin μ_s → (Fin n_x → ℝ)) (uRCIS : Fin μ_s → (Fin n_u → ℝ)) : Prop :=
  IsMixedMonotoneTerminalSetOn d (Set.Icc xMin xMax) 𝕌 pMin pMax
    xRCISMin xRCISMax h xRCISMinus xRCISPlus uRCIS

/-- Characterization of `IsMixedMonotoneTerminalSet`. -/
@[simp, grind =] theorem isMixedMonotoneTerminalSet_iff
    {n_x n_u n_p μ_s n_h : ℕ} [NeZero μ_s]
    (d : (Fin n_x → ℝ) → (Fin n_p → ℝ) → (Fin n_u → ℝ) →
      (Fin n_x → ℝ) → (Fin n_p → ℝ) → (Fin n_x → ℝ))
    (xMin xMax : Fin n_x → ℝ) (𝕌 : Set (Fin n_u → ℝ)) (pMin pMax : Fin n_p → ℝ)
    (xRCISMin xRCISMax : Fin n_x → ℝ)
    (h : (Fin μ_s → (Fin n_x → ℝ) × (Fin n_x → ℝ)) → (Fin n_h → ℝ))
    (xRCISMinus xRCISPlus : Fin μ_s → (Fin n_x → ℝ)) (uRCIS : Fin μ_s → (Fin n_u → ℝ)) :
    IsMixedMonotoneTerminalSet d xMin xMax 𝕌 pMin pMax xRCISMin xRCISMax
        h xRCISMinus xRCISPlus uRCIS ↔
      IsMixedMonotoneTerminalSetOn d (Set.Icc xMin xMax) 𝕌 pMin pMax xRCISMin xRCISMax
        h xRCISMinus xRCISPlus uRCIS := Iff.rfl

/-- Any partitioned robust control invariant terminal set for `d` induces a canonical
`Dynamics.IsRobustControlInvariantSet` for `f`. -/
theorem IsMixedMonotoneTerminalSet.isRobustControlInvariantSet
    {n_x n_u n_p μ_s n_h : ℕ} [NeZero μ_s]
    {f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_p → ℝ) → (Fin n_x → ℝ)}
    {d : (Fin n_x → ℝ) → (Fin n_p → ℝ) → (Fin n_u → ℝ) →
      (Fin n_x → ℝ) → (Fin n_p → ℝ) → (Fin n_x → ℝ)}
    {xMin xMax : Fin n_x → ℝ} {𝕌 : Set (Fin n_u → ℝ)} {pMin pMax : Fin n_p → ℝ}
    {xRCISMin xRCISMax : Fin n_x → ℝ}
    {h : (Fin μ_s → (Fin n_x → ℝ) × (Fin n_x → ℝ)) → (Fin n_h → ℝ)}
    {xRCISMinus xRCISPlus : Fin μ_s → (Fin n_x → ℝ)} {uRCIS : Fin μ_s → (Fin n_u → ℝ)}
    (hd : IsDecompositionFun f d (Set.Icc xMin xMax) 𝕌 (Set.Icc pMin pMax))
    (hh : IsBoxPartitionConstraint h)
    (hRCIS : IsMixedMonotoneTerminalSet d xMin xMax 𝕌 pMin pMax xRCISMin xRCISMax
      h xRCISMinus xRCISPlus uRCIS) :
    IsRobustControlInvariantSet f (Set.Icc xMin xMax) 𝕌 (Set.Icc pMin pMax)
      (Set.Icc xRCISMin xRCISMax) := by
  rcases hRCIS with ⟨rfl, rfl, hsub, hpart, hu, hlb, hub⟩
  refine isRobustControlInvariantSet_iff.2 ⟨hsub, fun x hx ↦ ?_⟩
  obtain ⟨s, hxs⟩ := hh.exists_mem_Icc hpart hx
  refine ⟨uRCIS s, hu s, fun p hp ↦ ?_⟩
  have hreach := apply_mem_Icc_of_isDecompositionFun hd
    ((hh.subbox_subset_outer hpart s).trans hsub) Set.Subset.rfl hxs (hu s) hp
  exact ⟨(hlb s).1.trans hreach.1, hreach.2.trans (hub s).2⟩

/-- Closed-loop state trajectory `k ↦ closedLoopState f π p x₀ k` evolving under
`x_{k+1} = f x_k (π x_k) (p k)` from initial state `x₀`. -/
def closedLoopState {n_x n_u n_p : ℕ}
    (f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_p → ℝ) → (Fin n_x → ℝ))
    (π : (Fin n_x → ℝ) → (Fin n_u → ℝ)) (p : ℕ → Fin n_p → ℝ) (x₀ : Fin n_x → ℝ) :
    ℕ → Fin n_x → ℝ
  | 0 => x₀
  | k + 1 => f (closedLoopState f π p x₀ k) (π (closedLoopState f π p x₀ k)) (p k)

/-- Structural `Nat.rec` characterization of `closedLoopState`. -/
theorem closedLoopState_def {n_x n_u n_p : ℕ}
    (f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_p → ℝ) → (Fin n_x → ℝ))
    (π : (Fin n_x → ℝ) → (Fin n_u → ℝ)) (p : ℕ → Fin n_p → ℝ) (x₀ : Fin n_x → ℝ) :
    closedLoopState f π p x₀ = Nat.rec x₀ (fun k xk ↦ f xk (π xk) (p k)) := by
  funext k; induction k with | zero => rfl | succ k ih => simp only [closedLoopState, ih]

/-- Initial value `closedLoopState f π p x₀ 0 = x₀`. -/
@[simp, grind =] lemma closedLoopState_zero {n_x n_u n_p : ℕ}
    (f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_p → ℝ) → (Fin n_x → ℝ))
    (π : (Fin n_x → ℝ) → (Fin n_u → ℝ)) (p : ℕ → Fin n_p → ℝ) (x₀ : Fin n_x → ℝ) :
    closedLoopState f π p x₀ 0 = x₀ := by rfl

/-- One-step transition identity for `closedLoopState`. -/
@[simp, grind =] lemma closedLoopState_succ {n_x n_u n_p : ℕ}
    (f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_p → ℝ) → (Fin n_x → ℝ))
    (π : (Fin n_x → ℝ) → (Fin n_u → ℝ)) (p : ℕ → Fin n_p → ℝ) (x₀ : Fin n_x → ℝ) (k : ℕ) :
    closedLoopState f π p x₀ (k + 1) =
      f (closedLoopState f π p x₀ k) (π (closedLoopState f π p x₀ k)) (p k) := by rfl

/-- Exact equivalence between `closedLoopState` and canonical `Dynamics.stateRollout`. -/
theorem closedLoopState_eq_stateRollout {n_x n_u n_p : ℕ}
    (f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_p → ℝ) → (Fin n_x → ℝ))
    (π : (Fin n_x → ℝ) → (Fin n_u → ℝ)) (p : ℕ → Fin n_p → ℝ) (x₀ : Fin n_x → ℝ) :
    closedLoopState f π p x₀ = stateRollout (fun _ x pk ↦ f x (π x) pk) x₀ p := by
  funext k; induction k with
  | zero => rfl
  | succ k ih => rw [closedLoopState_succ, stateRollout_succ, ih]

/-- Global optimality predicate for the partitioned closed-loop mixed-monotone MPC problem
with objective `J`. -/
def IsMixedMonotoneMPCOptimal {n_x n_u n_p μ_s n_h N : ℕ} [NeZero μ_s] [NeZero N]
    (d : (Fin n_x → ℝ) → (Fin n_p → ℝ) → (Fin n_u → ℝ) →
      (Fin n_x → ℝ) → (Fin n_p → ℝ) → (Fin n_x → ℝ))
    (xMin xMax : Fin n_x → ℝ) (𝕌 : Set (Fin n_u → ℝ)) (pMin pMax : Fin n_p → ℝ)
    (xRCISMin xRCISMax : Fin n_x → ℝ)
    (h : (Fin μ_s → (Fin n_x → ℝ) × (Fin n_x → ℝ)) → (Fin n_h → ℝ))
    (J : (Fin (N + 1) → Fin μ_s → (Fin n_x → ℝ)) →
      (Fin (N + 1) → Fin μ_s → (Fin n_x → ℝ)) →
      (Fin N → Fin μ_s → (Fin n_u → ℝ)) → ℝ)
    (x₀ : Fin n_x → ℝ) (xMinus xPlus : Fin (N + 1) → Fin μ_s → (Fin n_x → ℝ))
    (u : Fin N → Fin μ_s → (Fin n_u → ℝ)) : Prop :=
  IsMixedMonotoneMPCFeasible d xMin xMax 𝕌 pMin pMax xRCISMin xRCISMax h x₀ xMinus xPlus u ∧
    ∀ xMinus' xPlus' u', IsMixedMonotoneMPCFeasible d xMin xMax 𝕌 pMin pMax
      xRCISMin xRCISMax h x₀ xMinus' xPlus' u' → J xMinus xPlus u ≤ J xMinus' xPlus' u'

/-- Characterization of `IsMixedMonotoneMPCOptimal`. -/
@[simp, grind =] theorem isMixedMonotoneMPCOptimal_iff
    {n_x n_u n_p μ_s n_h N : ℕ} [NeZero μ_s] [NeZero N]
    (d : (Fin n_x → ℝ) → (Fin n_p → ℝ) → (Fin n_u → ℝ) →
      (Fin n_x → ℝ) → (Fin n_p → ℝ) → (Fin n_x → ℝ))
    (xMin xMax : Fin n_x → ℝ) (𝕌 : Set (Fin n_u → ℝ)) (pMin pMax : Fin n_p → ℝ)
    (xRCISMin xRCISMax : Fin n_x → ℝ)
    (h : (Fin μ_s → (Fin n_x → ℝ) × (Fin n_x → ℝ)) → (Fin n_h → ℝ))
    (J : (Fin (N + 1) → Fin μ_s → (Fin n_x → ℝ)) →
      (Fin (N + 1) → Fin μ_s → (Fin n_x → ℝ)) →
      (Fin N → Fin μ_s → (Fin n_u → ℝ)) → ℝ)
    (x₀ : Fin n_x → ℝ) (xMinus xPlus : Fin (N + 1) → Fin μ_s → (Fin n_x → ℝ))
    (u : Fin N → Fin μ_s → (Fin n_u → ℝ)) :
    IsMixedMonotoneMPCOptimal d xMin xMax 𝕌 pMin pMax xRCISMin xRCISMax h J x₀ xMinus xPlus u ↔
      IsMixedMonotoneMPCFeasible d xMin xMax 𝕌 pMin pMax
          xRCISMin xRCISMax h x₀ xMinus xPlus u ∧
        ∀ xMinus' xPlus' u', IsMixedMonotoneMPCFeasible d xMin xMax 𝕌 pMin pMax
          xRCISMin xRCISMax h x₀ xMinus' xPlus' u' → J xMinus xPlus u ≤ J xMinus' xPlus' u' :=
  Iff.rfl

/-- Canonical closed-loop MPC feedback law `π_N^{CL_d}(x) = u_0^{1*}` selecting the initial
control input from a global minimizer whenever an optimal solution exists (falling back to a
feasible solution when feasible, and `0` otherwise). -/
noncomputable def closedLoopOptimalMPCLaw {n_x n_u n_p μ_s n_h N : ℕ} [NeZero μ_s] [NeZero N]
    (d : (Fin n_x → ℝ) → (Fin n_p → ℝ) → (Fin n_u → ℝ) →
      (Fin n_x → ℝ) → (Fin n_p → ℝ) → (Fin n_x → ℝ))
    (xMin xMax : Fin n_x → ℝ) (𝕌 : Set (Fin n_u → ℝ)) (pMin pMax : Fin n_p → ℝ)
    (xRCISMin xRCISMax : Fin n_x → ℝ)
    (h : (Fin μ_s → (Fin n_x → ℝ) × (Fin n_x → ℝ)) → (Fin n_h → ℝ))
    (J : (Fin (N + 1) → Fin μ_s → (Fin n_x → ℝ)) →
      (Fin (N + 1) → Fin μ_s → (Fin n_x → ℝ)) →
      (Fin N → Fin μ_s → (Fin n_u → ℝ)) → ℝ)
    (x : Fin n_x → ℝ) : Fin n_u → ℝ := by
  classical
  exact if hopt : ∃ (xMinus xPlus : Fin (N + 1) → Fin μ_s → (Fin n_x → ℝ))
      (u : Fin N → Fin μ_s → (Fin n_u → ℝ)),
      IsMixedMonotoneMPCOptimal d xMin xMax 𝕌 pMin pMax
        xRCISMin xRCISMax h J x xMinus xPlus u then
    (Classical.choose (Classical.choose_spec (Classical.choose_spec hopt))) 0 (sFirst μ_s)
  else if hfeas : ∃ (xMinus xPlus : Fin (N + 1) → Fin μ_s → (Fin n_x → ℝ))
      (u : Fin N → Fin μ_s → (Fin n_u → ℝ)),
      IsMixedMonotoneMPCFeasible d xMin xMax 𝕌 pMin pMax
        xRCISMin xRCISMax h x xMinus xPlus u then
    (Classical.choose (Classical.choose_spec (Classical.choose_spec hfeas))) 0 (sFirst μ_s)
  else 0

/-- Whenever an optimal solution exists at `x`, `closedLoopOptimalMPCLaw` returns `u 0 (sFirst μ_s)`
from an optimal solution. -/
theorem closedLoopOptimalMPCLaw_spec {n_x n_u n_p μ_s n_h N : ℕ} [NeZero μ_s] [NeZero N]
    {d : (Fin n_x → ℝ) → (Fin n_p → ℝ) → (Fin n_u → ℝ) →
      (Fin n_x → ℝ) → (Fin n_p → ℝ) → (Fin n_x → ℝ)}
    {xMin xMax : Fin n_x → ℝ} {𝕌 : Set (Fin n_u → ℝ)} {pMin pMax : Fin n_p → ℝ}
    {xRCISMin xRCISMax : Fin n_x → ℝ}
    {h : (Fin μ_s → (Fin n_x → ℝ) × (Fin n_x → ℝ)) → (Fin n_h → ℝ)}
    {J : (Fin (N + 1) → Fin μ_s → (Fin n_x → ℝ)) →
      (Fin (N + 1) → Fin μ_s → (Fin n_x → ℝ)) →
      (Fin N → Fin μ_s → (Fin n_u → ℝ)) → ℝ}
    {x : Fin n_x → ℝ}
    (hopt : ∃ (xMinus xPlus : Fin (N + 1) → Fin μ_s → (Fin n_x → ℝ))
      (u : Fin N → Fin μ_s → (Fin n_u → ℝ)),
      IsMixedMonotoneMPCOptimal d xMin xMax 𝕌 pMin pMax
        xRCISMin xRCISMax h J x xMinus xPlus u) :
    ∃ (xMinus xPlus : Fin (N + 1) → Fin μ_s → (Fin n_x → ℝ))
      (u : Fin N → Fin μ_s → (Fin n_u → ℝ)),
      IsMixedMonotoneMPCOptimal d xMin xMax 𝕌 pMin pMax
        xRCISMin xRCISMax h J x xMinus xPlus u ∧
      closedLoopOptimalMPCLaw d xMin xMax 𝕌 pMin pMax xRCISMin xRCISMax h J x =
        u 0 (sFirst μ_s) := by
  classical
  refine ⟨_, _, _, Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hopt)), ?_⟩
  simp only [closedLoopOptimalMPCLaw]; split_ifs; rfl

/-- Whenever a feasible solution exists at `x`, `closedLoopOptimalMPCLaw` returns `u 0 (sFirst μ_s)`
from a feasible solution (selecting an optimal one whenever one exists). -/
theorem closedLoopOptimalMPCLaw_feasible_spec {n_x n_u n_p μ_s n_h N : ℕ} [NeZero μ_s] [NeZero N]
    {d : (Fin n_x → ℝ) → (Fin n_p → ℝ) → (Fin n_u → ℝ) →
      (Fin n_x → ℝ) → (Fin n_p → ℝ) → (Fin n_x → ℝ)}
    {xMin xMax : Fin n_x → ℝ} {𝕌 : Set (Fin n_u → ℝ)} {pMin pMax : Fin n_p → ℝ}
    {xRCISMin xRCISMax : Fin n_x → ℝ}
    {h : (Fin μ_s → (Fin n_x → ℝ) × (Fin n_x → ℝ)) → (Fin n_h → ℝ)}
    {J : (Fin (N + 1) → Fin μ_s → (Fin n_x → ℝ)) →
      (Fin (N + 1) → Fin μ_s → (Fin n_x → ℝ)) →
      (Fin N → Fin μ_s → (Fin n_u → ℝ)) → ℝ}
    {x : Fin n_x → ℝ}
    (hfeas : ∃ (xMinus xPlus : Fin (N + 1) → Fin μ_s → (Fin n_x → ℝ))
      (u : Fin N → Fin μ_s → (Fin n_u → ℝ)),
      IsMixedMonotoneMPCFeasible d xMin xMax 𝕌 pMin pMax
        xRCISMin xRCISMax h x xMinus xPlus u) :
    ∃ (xMinus xPlus : Fin (N + 1) → Fin μ_s → (Fin n_x → ℝ))
      (u : Fin N → Fin μ_s → (Fin n_u → ℝ)),
      IsMixedMonotoneMPCFeasible d xMin xMax 𝕌 pMin pMax
        xRCISMin xRCISMax h x xMinus xPlus u ∧
      closedLoopOptimalMPCLaw d xMin xMax 𝕌 pMin pMax xRCISMin xRCISMax h J x =
        u 0 (sFirst μ_s) := by
  classical
  by_cases hopt : ∃ (xMinus xPlus : Fin (N + 1) → Fin μ_s → (Fin n_x → ℝ))
      (u : Fin N → Fin μ_s → (Fin n_u → ℝ)),
      IsMixedMonotoneMPCOptimal d xMin xMax 𝕌 pMin pMax
        xRCISMin xRCISMax h J x xMinus xPlus u
  · obtain ⟨xm, xp, u, ho, hpi⟩ := closedLoopOptimalMPCLaw_spec hopt
    exact ⟨xm, xp, u, ho.1, hpi⟩
  · refine ⟨_, _, _,
      Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hfeas)), ?_⟩
    simp only [closedLoopOptimalMPCLaw]; split_ifs; rfl

end MPCPredicates

/-! ### 3. Relaxed-Terminal and Coupled Feedback MPC Predicates (Sections III & IV-B) -/

section RelaxedAndCoupledPredicates

/-- Relaxed-terminal partitioned mixed-monotone MPC feasibility predicate replacing the explicit
terminal set `Set.Icc xRCISMin xRCISMax` by implicit invariance at step `N`. -/
def IsRelaxedTerminalMixedMonotoneMPCFeasible {n_x n_u n_p μ_s n_h N : ℕ}
    [NeZero μ_s] [NeZero N]
    (d : (Fin n_x → ℝ) → (Fin n_p → ℝ) → (Fin n_u → ℝ) →
      (Fin n_x → ℝ) → (Fin n_p → ℝ) → (Fin n_x → ℝ))
    (xMin xMax : Fin n_x → ℝ) (𝕌 : Set (Fin n_u → ℝ)) (pMin pMax : Fin n_p → ℝ)
    (h : (Fin μ_s → (Fin n_x → ℝ) × (Fin n_x → ℝ)) → (Fin n_h → ℝ)) (x₀ : Fin n_x → ℝ)
    (xMinus xPlus : Fin (N + 1) → Fin μ_s → (Fin n_x → ℝ))
    (u : Fin N → Fin μ_s → (Fin n_u → ℝ)) : Prop :=
  (∀ s, xMinus 0 s = x₀) ∧ (∀ s, xPlus 0 s = x₀) ∧
    (∀ (k : Fin N) (s : Fin μ_s),
      d (xPlus k.castSucc s) pMax (u k s) (xMinus k.castSucc s) pMin ≤
        xPlus k.succ (sLast μ_s)) ∧
    (∀ (k : Fin N) (s : Fin μ_s),
      xMinus k.succ (sFirst μ_s) ≤
        d (xMinus k.castSucc s) pMin (u k s) (xPlus k.castSucc s) pMax) ∧
    (∀ k : Fin N,
      Set.Icc (xMinus k.castSucc (sFirst μ_s)) (xPlus k.castSucc (sLast μ_s)) ⊆
        Set.Icc xMin xMax) ∧
    (∀ (k : Fin N) (s : Fin μ_s), u k s ∈ 𝕌) ∧
    (∀ s : Fin μ_s,
      Set.Icc (xMinus (Fin.last N) s) (xPlus (Fin.last N) s) ⊆
        Set.Icc (xMinus (Fin.castSucc ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩) (sFirst μ_s))
          (xPlus (Fin.castSucc ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩) (sLast μ_s))) ∧
    (∀ s, u 0 (sFirst μ_s) = u 0 s) ∧
    (∀ k : Fin (N + 1), h (fun s ↦ (xMinus k s, xPlus k s)) ≤ 0)

/-- Characterization of `IsRelaxedTerminalMixedMonotoneMPCFeasible`. -/
@[simp, grind =] theorem isRelaxedTerminalMixedMonotoneMPCFeasible_iff
    {n_x n_u n_p μ_s n_h N : ℕ} [NeZero μ_s] [NeZero N]
    (d : (Fin n_x → ℝ) → (Fin n_p → ℝ) → (Fin n_u → ℝ) →
      (Fin n_x → ℝ) → (Fin n_p → ℝ) → (Fin n_x → ℝ))
    (xMin xMax : Fin n_x → ℝ) (𝕌 : Set (Fin n_u → ℝ)) (pMin pMax : Fin n_p → ℝ)
    (h : (Fin μ_s → (Fin n_x → ℝ) × (Fin n_x → ℝ)) → (Fin n_h → ℝ)) (x₀ : Fin n_x → ℝ)
    (xMinus xPlus : Fin (N + 1) → Fin μ_s → (Fin n_x → ℝ))
    (u : Fin N → Fin μ_s → (Fin n_u → ℝ)) :
    IsRelaxedTerminalMixedMonotoneMPCFeasible d xMin xMax 𝕌 pMin pMax h x₀ xMinus xPlus u ↔
      (∀ s, xMinus 0 s = x₀) ∧ (∀ s, xPlus 0 s = x₀) ∧
        (∀ (k : Fin N) (s : Fin μ_s),
          d (xPlus k.castSucc s) pMax (u k s) (xMinus k.castSucc s) pMin ≤
            xPlus k.succ (sLast μ_s)) ∧
        (∀ (k : Fin N) (s : Fin μ_s),
          xMinus k.succ (sFirst μ_s) ≤
            d (xMinus k.castSucc s) pMin (u k s) (xPlus k.castSucc s) pMax) ∧
        (∀ k : Fin N,
          Set.Icc (xMinus k.castSucc (sFirst μ_s)) (xPlus k.castSucc (sLast μ_s)) ⊆
            Set.Icc xMin xMax) ∧
        (∀ (k : Fin N) (s : Fin μ_s), u k s ∈ 𝕌) ∧
        (∀ s : Fin μ_s,
          Set.Icc (xMinus (Fin.last N) s) (xPlus (Fin.last N) s) ⊆
            Set.Icc (xMinus (Fin.castSucc ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩)
                (sFirst μ_s))
              (xPlus (Fin.castSucc ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩)
                (sLast μ_s))) ∧
        (∀ s, u 0 (sFirst μ_s) = u 0 s) ∧
        (∀ k : Fin (N + 1), h (fun s ↦ (xMinus k s, xPlus k s)) ≤ 0) := Iff.rfl

/-- Continuous decomposition function `d_g x₁ v x₂` (without disturbance `p`) for a coupled
state-input constraint `x ↦ g x (κ x v)` (Assumption 5). -/
def IsCoupledConstraintDecomp {n_x n_u n_v n_g : ℕ}
    (g : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_g → ℝ))
    (κ : (Fin n_x → ℝ) → (Fin n_v → ℝ) → (Fin n_u → ℝ))
    (d_g : (Fin n_x → ℝ) → (Fin n_v → ℝ) → (Fin n_x → ℝ) → (Fin n_g → ℝ)) : Prop :=
  Continuous (fun q : (Fin n_x → ℝ) × (Fin n_v → ℝ) × (Fin n_x → ℝ) ↦ d_g q.1 q.2.1 q.2.2) ∧
    (∀ x v, g x (κ x v) = d_g x v x) ∧
    (∀ x₁ x₁' x₂, x₁ ≤ x₁' → ∀ v, d_g x₁ v x₂ ≤ d_g x₁' v x₂) ∧
    (∀ x₁ x₂ x₂', x₂ ≤ x₂' → ∀ v, d_g x₁ v x₂' ≤ d_g x₁ v x₂)

/-- Characterization of `IsCoupledConstraintDecomp`. -/
@[simp, grind =] theorem isCoupledConstraintDecomp_iff {n_x n_u n_v n_g : ℕ}
    (g : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_g → ℝ))
    (κ : (Fin n_x → ℝ) → (Fin n_v → ℝ) → (Fin n_u → ℝ))
    (d_g : (Fin n_x → ℝ) → (Fin n_v → ℝ) → (Fin n_x → ℝ) → (Fin n_g → ℝ)) :
    IsCoupledConstraintDecomp g κ d_g ↔
      Continuous (fun q : (Fin n_x → ℝ) × (Fin n_v → ℝ) × (Fin n_x → ℝ) ↦ d_g q.1 q.2.1 q.2.2) ∧
        (∀ x v, g x (κ x v) = d_g x v x) ∧
        (∀ x₁ x₁' x₂, x₁ ≤ x₁' → ∀ v, d_g x₁ v x₂ ≤ d_g x₁' v x₂) ∧
        (∀ x₁ x₂ x₂', x₂ ≤ x₂' → ∀ v, d_g x₁ v x₂' ≤ d_g x₁ v x₂) := Iff.rfl

/-- Feasibility predicate for partitioned closed-loop coupled-constraint feedback MPC under
`u = κ x v` (Section IV-B, Corollary 1). -/
def IsCoupledFeedbackMPCFeasible {n_x n_v n_p μ_s n_h n_g N : ℕ} [NeZero μ_s] [NeZero N]
    (d_fκ : (Fin n_x → ℝ) → (Fin n_p → ℝ) → (Fin n_v → ℝ) →
      (Fin n_x → ℝ) → (Fin n_p → ℝ) → (Fin n_x → ℝ))
    (d_g : (Fin n_x → ℝ) → (Fin n_v → ℝ) → (Fin n_x → ℝ) → (Fin n_g → ℝ))
    (pMin pMax : Fin n_p → ℝ) (xRCISMin xRCISMax : Fin n_x → ℝ)
    (h : (Fin μ_s → (Fin n_x → ℝ) × (Fin n_x → ℝ)) → (Fin n_h → ℝ)) (x₀ : Fin n_x → ℝ)
    (xMinus xPlus : Fin (N + 1) → Fin μ_s → (Fin n_x → ℝ))
    (v : Fin N → Fin μ_s → (Fin n_v → ℝ)) : Prop :=
  (∀ s, xMinus 0 s = x₀) ∧ (∀ s, xPlus 0 s = x₀) ∧
    (∀ (k : Fin N) (s : Fin μ_s),
      d_fκ (xPlus k.castSucc s) pMax (v k s) (xMinus k.castSucc s) pMin ≤
        xPlus k.succ (sLast μ_s)) ∧
    (∀ (k : Fin N) (s : Fin μ_s),
      xMinus k.succ (sFirst μ_s) ≤
        d_fκ (xMinus k.castSucc s) pMin (v k s) (xPlus k.castSucc s) pMax) ∧
    (∀ (k : Fin N) (s : Fin μ_s),
      d_g (xPlus k.castSucc (sLast μ_s)) (v k s) (xMinus k.castSucc (sFirst μ_s)) ≤ 0) ∧
    Set.Icc (xMinus (Fin.last N) (sFirst μ_s)) (xPlus (Fin.last N) (sLast μ_s)) ⊆
      Set.Icc xRCISMin xRCISMax ∧
    (∀ s, v 0 (sFirst μ_s) = v 0 s) ∧
    (∀ k : Fin N, h (fun s ↦ (xMinus k.castSucc s, xPlus k.castSucc s)) ≤ 0)

/-- Characterization of `IsCoupledFeedbackMPCFeasible`. -/
@[simp, grind =] theorem isCoupledFeedbackMPCFeasible_iff
    {n_x n_v n_p μ_s n_h n_g N : ℕ} [NeZero μ_s] [NeZero N]
    (d_fκ : (Fin n_x → ℝ) → (Fin n_p → ℝ) → (Fin n_v → ℝ) →
      (Fin n_x → ℝ) → (Fin n_p → ℝ) → (Fin n_x → ℝ))
    (d_g : (Fin n_x → ℝ) → (Fin n_v → ℝ) → (Fin n_x → ℝ) → (Fin n_g → ℝ))
    (pMin pMax : Fin n_p → ℝ) (xRCISMin xRCISMax : Fin n_x → ℝ)
    (h : (Fin μ_s → (Fin n_x → ℝ) × (Fin n_x → ℝ)) → (Fin n_h → ℝ)) (x₀ : Fin n_x → ℝ)
    (xMinus xPlus : Fin (N + 1) → Fin μ_s → (Fin n_x → ℝ))
    (v : Fin N → Fin μ_s → (Fin n_v → ℝ)) :
    IsCoupledFeedbackMPCFeasible d_fκ d_g pMin pMax xRCISMin xRCISMax h x₀ xMinus xPlus v ↔
      (∀ s, xMinus 0 s = x₀) ∧ (∀ s, xPlus 0 s = x₀) ∧
        (∀ (k : Fin N) (s : Fin μ_s),
          d_fκ (xPlus k.castSucc s) pMax (v k s) (xMinus k.castSucc s) pMin ≤
            xPlus k.succ (sLast μ_s)) ∧
        (∀ (k : Fin N) (s : Fin μ_s),
          xMinus k.succ (sFirst μ_s) ≤
            d_fκ (xMinus k.castSucc s) pMin (v k s) (xPlus k.castSucc s) pMax) ∧
        (∀ (k : Fin N) (s : Fin μ_s),
          d_g (xPlus k.castSucc (sLast μ_s)) (v k s) (xMinus k.castSucc (sFirst μ_s)) ≤ 0) ∧
        Set.Icc (xMinus (Fin.last N) (sFirst μ_s)) (xPlus (Fin.last N) (sLast μ_s)) ⊆
          Set.Icc xRCISMin xRCISMax ∧
        (∀ s, v 0 (sFirst μ_s) = v 0 s) ∧
        (∀ k : Fin N, h (fun s ↦ (xMinus k.castSucc s, xPlus k.castSucc s)) ≤ 0) := Iff.rfl

/-- Partitioned robust control invariant terminal set for coupled-constraint feedback MPC,
explicitly requiring `∀ s, d_g xRCISMax (vRCIS s) xRCISMin ≤ 0` (the repaired terminal hypothesis
needed for recursive feasibility in Corollary 1; see `README.md#formalization-notes`). -/
def IsCoupledFeedbackTerminalSet {n_x n_v n_p μ_s n_h n_g : ℕ} [NeZero μ_s]
    (d_fκ : (Fin n_x → ℝ) → (Fin n_p → ℝ) → (Fin n_v → ℝ) →
      (Fin n_x → ℝ) → (Fin n_p → ℝ) → (Fin n_x → ℝ))
    (d_g : (Fin n_x → ℝ) → (Fin n_v → ℝ) → (Fin n_x → ℝ) → (Fin n_g → ℝ))
    (pMin pMax : Fin n_p → ℝ) (xRCISMin xRCISMax : Fin n_x → ℝ)
    (h : (Fin μ_s → (Fin n_x → ℝ) × (Fin n_x → ℝ)) → (Fin n_h → ℝ))
    (xRCISMinus xRCISPlus : Fin μ_s → (Fin n_x → ℝ)) (vRCIS : Fin μ_s → (Fin n_v → ℝ)) : Prop :=
  xRCISMin = xRCISMinus (sFirst μ_s) ∧ xRCISMax = xRCISPlus (sLast μ_s) ∧
    h (fun s ↦ (xRCISMinus s, xRCISPlus s)) ≤ 0 ∧
    (∀ s, d_g xRCISMax (vRCIS s) xRCISMin ≤ 0) ∧
    (∀ s, d_fκ (xRCISMinus s) pMin (vRCIS s) (xRCISPlus s) pMax ∈ Set.Icc xRCISMin xRCISMax) ∧
    (∀ s, d_fκ (xRCISPlus s) pMax (vRCIS s) (xRCISMinus s) pMin ∈ Set.Icc xRCISMin xRCISMax)

/-- Characterization of `IsCoupledFeedbackTerminalSet`. -/
@[simp, grind =] theorem isCoupledFeedbackTerminalSet_iff
    {n_x n_v n_p μ_s n_h n_g : ℕ} [NeZero μ_s]
    (d_fκ : (Fin n_x → ℝ) → (Fin n_p → ℝ) → (Fin n_v → ℝ) →
      (Fin n_x → ℝ) → (Fin n_p → ℝ) → (Fin n_x → ℝ))
    (d_g : (Fin n_x → ℝ) → (Fin n_v → ℝ) → (Fin n_x → ℝ) → (Fin n_g → ℝ))
    (pMin pMax : Fin n_p → ℝ) (xRCISMin xRCISMax : Fin n_x → ℝ)
    (h : (Fin μ_s → (Fin n_x → ℝ) × (Fin n_x → ℝ)) → (Fin n_h → ℝ))
    (xRCISMinus xRCISPlus : Fin μ_s → (Fin n_x → ℝ)) (vRCIS : Fin μ_s → (Fin n_v → ℝ)) :
    IsCoupledFeedbackTerminalSet d_fκ d_g pMin pMax xRCISMin xRCISMax
        h xRCISMinus xRCISPlus vRCIS ↔
      xRCISMin = xRCISMinus (sFirst μ_s) ∧ xRCISMax = xRCISPlus (sLast μ_s) ∧
        h (fun s ↦ (xRCISMinus s, xRCISPlus s)) ≤ 0 ∧
        (∀ s, d_g xRCISMax (vRCIS s) xRCISMin ≤ 0) ∧
        (∀ s, d_fκ (xRCISMinus s) pMin (vRCIS s) (xRCISPlus s) pMax ∈
          Set.Icc xRCISMin xRCISMax) ∧
        (∀ s, d_fκ (xRCISPlus s) pMax (vRCIS s) (xRCISMinus s) pMin ∈
          Set.Icc xRCISMin xRCISMax) := Iff.rfl

end RelaxedAndCoupledPredicates

end Papers.arxiv_2408_17348
