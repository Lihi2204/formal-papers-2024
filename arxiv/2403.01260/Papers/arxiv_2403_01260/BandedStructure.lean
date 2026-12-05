module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Fuentes Valenzuela, Robin Brown,
   Marco Pavone, "Decentralized Implicit Differentiation", arXiv:2403.01260 (v1),
   https://arxiv.org/abs/2403.01260. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_01260.BlockDecomp
public import PaperLib.NumericalAnalysis.LinearAlgebra.GraphBandedInverse

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Graph-Induced Bandwidth of the Coupling System and Dynamic Path-Graph Locality

Graph-induced bandwidth bounds for the coupling Jacobian system and horizon-independent locality
on linear time-horizon path graphs for `arXiv:2403.01260v1` (*Decentralized Implicit
Differentiation*):

1. **Graph-induced bandwidth of `couplingMatrix`**: `blockDiagPrimalInvKkt` has bandwidth `0` on
   any subproblem-aligned pairwise-disjoint primal vertex family, and `couplingMatrix` has
   bandwidth at most `2 * B` whenever `couplingGradMatrix` has bandwidth `B`.
2. **Horizon-independent path-graph bandwidth `1` for dynamic problems**: on `timeHorizonGraph`,
   any dynamic problem satisfying `IsTimeHorizonCoupled` has snapshot gradient bandwidth `1` on
   `timeHorizonGraph (T + 2)` and coupling system bandwidth `1` on `timeHorizonGraph (T + 1)`
   uniformly for every horizon `T : ℕ`.
3. **Multi-period storage and dispatch family**: `dynamicStorageDispatchNLP T` over `Fin (T + 2)`
   snapshots with inter-temporal state balance $x_{s+1,0} - x_{s,0} - \theta_s = 0$ and active
   local dispatch bounds $-x_{t,1} \le 0$ satisfies all regularity/optimality assumptions for
   every `T : ℕ` and has discrete-Laplacian coupling matrix of `graphBandwidth = 1` for `1 ≤ T`.

## Main declarations

- `Papers.«arxiv-2403.01260».SeparableCoupledNLP.hasGraphBandwidth_blockDiagPrimalInvKkt_zero`,
  `Papers.«arxiv-2403.01260».SeparableCoupledNLP.hasGraphBandwidth_couplingMatrix_two_mul`,
  `Papers.«arxiv-2403.01260».SeparableCoupledNLP.graphBandwidth_couplingMatrix_le_two_mul`.
- `Papers.«arxiv-2403.01260».timeHorizonGraph`,
  `Papers.«arxiv-2403.01260».timeHorizonConstraintPartition`,
  `Papers.«arxiv-2403.01260».SeparableCoupledNLP.IsTimeHorizonCoupled`,
  `SeparableCoupledNLP.hasGraphBandwidth_timeHorizon_couplingMatrix_one`,
  `SeparableCoupledNLP.graphBandwidth_timeHorizon_couplingMatrix_le_one`.
- `Papers.«arxiv-2403.01260».dynamicStorageDispatchNLP`,
  `Papers.«arxiv-2403.01260».couplingMatrix_dynamicStorageDispatchNLP_apply`,
  `Papers.«arxiv-2403.01260».graphBandwidth_couplingMatrix_dynamicStorageDispatchNLP_eq_one`,
  `Papers.«arxiv-2403.01260».dynamicStorageDispatchNLP_spec`.

## Source correspondence

- `Appendices/Proof.tex`: Appendix A-B, Lemma 2
  (`\label{lemma:banded}`) and Eq. (12) (`\label{eq:decomp}`).
- `body/5b.MEF_approx.tex`: Section V (`\label{sec:MEF_approx}`),
  constant path-graph bandwidth `1` across arbitrary optimization horizons.
-/

@[expose] public section

namespace Papers.arxiv_2403_01260

open Filter Function Set Matrix Optimization
open scoped Topology BigOperators InnerProductSpace ContDiff

/-! ### 1. Graph-Induced Bandwidth of the Coupling System Matrix -/

namespace SeparableCoupledNLP

private lemma fromBlocks_diagonal_eq {α β : Type*} [DecidableEq α] [DecidableEq β]
    (d₁ : α → ℝ) (d₂ : β → ℝ) :
    Matrix.fromBlocks (Matrix.diagonal d₁) 0 0 (Matrix.diagonal d₂) =
      Matrix.diagonal (Sum.elim d₁ d₂) := by
  ext (a | b) (a' | b') <;> simp [Matrix.diagonal_apply]

private lemma hasGraphBandwidth_diagonal_mul {V μ κ : Type*} [Fintype μ] [DecidableEq μ]
    {G : SimpleGraph V} {I : V → Set μ} {K : V → Set κ} {A : Matrix μ κ ℝ} {B : ℕ}
    (d : μ → ℝ) (hA : A.HasGraphBandwidth G I K B) :
    (Matrix.diagonal d * A).HasGraphBandwidth G I K B := by
  rw [Matrix.hasGraphBandwidth_iff] at hA ⊢
  intro u v hd i hi k hk
  rw [Matrix.diagonal_mul, hA u v hd i hi k hk, mul_zero]

private lemma hasGraphBandwidth_fromBlocks_diag_mul_sub
    {V α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {G : SimpleGraph V} {I : V → Set (α ⊕ β)} {M : Matrix (α ⊕ β) (α ⊕ β) ℝ} {B : ℕ}
    (hI_disj : Pairwise (Disjoint on I)) (d₁ d₂ : β → ℝ)
    (hM : M.HasGraphBandwidth G I I B) :
    (Matrix.fromBlocks (1 : Matrix α α ℝ) 0 0 (Matrix.diagonal d₁) * M -
      Matrix.fromBlocks (0 : Matrix α α ℝ) 0 0 (Matrix.diagonal d₂)).HasGraphBandwidth
      G I I B := by
  have h1 : Matrix.fromBlocks (1 : Matrix α α ℝ) 0 0 (Matrix.diagonal d₁) =
      Matrix.diagonal (Sum.elim (fun _ ↦ (1 : ℝ)) d₁) := by
    rw [← Matrix.diagonal_one]; exact fromBlocks_diagonal_eq _ _
  have h2 : Matrix.fromBlocks (0 : Matrix α α ℝ) 0 0 (Matrix.diagonal d₂) =
      Matrix.diagonal (Sum.elim (fun _ ↦ (0 : ℝ)) d₂) := by
    rw [← Matrix.diagonal_zero]; exact fromBlocks_diagonal_eq _ _
  rw [h1, h2]
  exact (hasGraphBandwidth_diagonal_mul _ hM).sub
    ((Matrix.hasGraphBandwidth_diagonal_of_pairwise_disjoint hI_disj _).mono (Nat.zero_le B))

/-- On any graph `G : SimpleGraph V`, when `J : V → Set (Sigma ιVar)` is pairwise disjoint and
places all primal coordinates of each subproblem `i : ιSub` inside a single vertex set `J v`, the
block-diagonal primal inverse-KKT matrix `blockDiagPrimalInvKkt` has `(G, J, J)`-bandwidth `0`. -/
theorem hasGraphBandwidth_blockDiagPrimalInvKkt_zero
    {V ιSub : Type*} {ιVar ιParam : ιSub → Type*} {ιCouplParam : Type*}
    {ιLocEq ιLocIneq : ιSub → Type*} {ιCouplEq ιCouplIneq : Type*}
    [DecidableEq ιSub] [∀ i, Fintype (ιVar i)] [∀ i, DecidableEq (ιVar i)]
    [∀ i, Fintype (ιLocEq i)] [∀ i, DecidableEq (ιLocEq i)]
    [∀ i, Fintype (ιLocIneq i)] [∀ i, DecidableEq (ιLocIneq i)]
    [Fintype ιCouplEq] [Fintype ιCouplIneq]
    (P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq)
    (x : EuclideanSpace ℝ (Sigma ιVar)) (θ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam))
    (νLoc : ∀ i, ιLocEq i → ℝ) (lamLoc : ∀ i, ιLocIneq i → ℝ)
    (ν : ιCouplEq → ℝ) (lam : ιCouplIneq → ℝ)
    (G : SimpleGraph V) {J : V → Set (Sigma ιVar)}
    (hJ_disj : Pairwise (Disjoint on J))
    (hJ_sub : ∀ i : ιSub, ∃ v : V, ∀ k : ιVar i, (⟨i, k⟩ : Sigma ιVar) ∈ J v) :
    (P.blockDiagPrimalInvKkt x θ νLoc lamLoc ν lam).HasGraphBandwidth G J J 0 := by
  rw [Matrix.hasGraphBandwidth_iff]
  intro u v hd p hp q hq
  have huv : u ≠ v := fun heq ↦ by simp [heq] at hd
  have hpq : p.1 ≠ q.1 := by
    intro hsame
    obtain ⟨w, hw⟩ := hJ_sub p.1
    have huw : u = w := by
      by_contra hne; exact (hJ_disj hne).le_bot ⟨hp, hw p.2⟩
    have hvw : v = w := by
      by_contra hne
      rcases q with ⟨iq, kq⟩; dsimp at hsame; subst hsame
      exact (hJ_disj hne).le_bot ⟨hq, hw kq⟩
    exact huv (huw.trans hvw.symm)
  simp [blockDiagPrimalInvKkt_apply, hpq]

section CouplingBandwidth
variable {V ιSub : Type*} {ιVar ιParam : ιSub → Type*} {ιCouplParam : Type*}
  {ιLocEq ιLocIneq : ιSub → Type*} {ιCouplEq ιCouplIneq : Type*}
  [Fintype ιSub] [DecidableEq ιSub]
  [∀ i, Fintype (ιVar i)] [∀ i, DecidableEq (ιVar i)]
  [∀ i, Fintype (ιParam i)] [∀ i, DecidableEq (ιParam i)]
  [Fintype ιCouplParam] [DecidableEq ιCouplParam]
  [∀ i, Fintype (ιLocEq i)] [∀ i, DecidableEq (ιLocEq i)]
  [∀ i, Fintype (ιLocIneq i)] [∀ i, DecidableEq (ιLocIneq i)]
  [Fintype ιCouplEq] [DecidableEq ιCouplEq] [Fintype ιCouplIneq] [DecidableEq ιCouplIneq]

/-- Under `HasProblemC2Regularity`, for any pairwise-disjoint constraint vertex assignment `I` and
subproblem-aligned pairwise-disjoint primal vertex assignment `J`, if `couplingGradMatrix` has
`(G, I, J)`-bandwidth `B`, then `couplingMatrix` has `(G, I, I)`-bandwidth `2 * B`. -/
theorem hasGraphBandwidth_couplingMatrix_two_mul
    {P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq}
    {x : EuclideanSpace ℝ (Sigma ιVar)} {θ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam)}
    (hC2 : P.HasProblemC2Regularity x θ)
    (νLoc : ∀ i, ιLocEq i → ℝ) (lamLoc : ∀ i, ιLocIneq i → ℝ)
    (ν : ιCouplEq → ℝ) (lam : ιCouplIneq → ℝ)
    {G : SimpleGraph V} {I : V → Set (ιCouplEq ⊕ ιCouplIneq)} {J : V → Set (Sigma ιVar)} {B : ℕ}
    (hI_disj : Pairwise (Disjoint on I)) (hJ_disj : Pairwise (Disjoint on J))
    (hJ_sub : ∀ i : ιSub, ∃ v : V, ∀ k : ιVar i, (⟨i, k⟩ : Sigma ιVar) ∈ J v)
    (hMC : (P.couplingGradMatrix x θ).HasGraphBandwidth G I J B) :
    (P.couplingMatrix x θ νLoc lamLoc ν lam).HasGraphBandwidth G I I (2 * B) := by
  rw [P.couplingMatrix_eq_decomp hC2 νLoc lamLoc ν lam,
    Matrix.mul_assoc (Matrix.fromBlocks (1 : Matrix ιCouplEq ιCouplEq ℝ) 0 0 _),
    Matrix.mul_assoc (Matrix.fromBlocks (1 : Matrix ιCouplEq ιCouplEq ℝ) 0 0 _)]
  have hJ_cov : ∀ p : Sigma ιVar, ∃ w : V, p ∈ J w := fun ⟨i, k⟩ ↦
    let ⟨w, hw⟩ := hJ_sub i; ⟨w, hw k⟩
  have hGBar := P.hasGraphBandwidth_blockDiagPrimalInvKkt_zero x θ νLoc lamLoc ν lam G
    hJ_disj hJ_sub
  refine hasGraphBandwidth_fromBlocks_diag_mul_sub hI_disj _ _ ?_
  simpa [Nat.two_mul] using (hMC.mul hJ_cov hGBar).mul hJ_cov hMC.transpose

/-- Minimum graph bandwidth bound: under `HasProblemC2Regularity`, pairwise disjointness of `I`,
and subproblem alignment of `J`, whenever `couplingGradMatrix` admits a finite `(G, I, J)`
bandwidth, `couplingMatrix` has `(G, I, I)`-bandwidth at most twice that of
`couplingGradMatrix`. -/
theorem graphBandwidth_couplingMatrix_le_two_mul
    {P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq}
    {x : EuclideanSpace ℝ (Sigma ιVar)} {θ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam)}
    (hC2 : P.HasProblemC2Regularity x θ)
    (νLoc : ∀ i, ιLocEq i → ℝ) (lamLoc : ∀ i, ιLocIneq i → ℝ)
    (ν : ιCouplEq → ℝ) (lam : ιCouplIneq → ℝ)
    {G : SimpleGraph V} {I : V → Set (ιCouplEq ⊕ ιCouplIneq)} {J : V → Set (Sigma ιVar)}
    (hI_disj : Pairwise (Disjoint on I)) (hJ_disj : Pairwise (Disjoint on J))
    (hJ_sub : ∀ i : ιSub, ∃ v : V, ∀ k : ιVar i, (⟨i, k⟩ : Sigma ιVar) ∈ J v)
    (hB : ∃ B : ℕ, (P.couplingGradMatrix x θ).HasGraphBandwidth G I J B) :
    (P.couplingMatrix x θ νLoc lamLoc ν lam).graphBandwidth G I I ≤
      2 * (P.couplingGradMatrix x θ).graphBandwidth G I J :=
  Matrix.graphBandwidth_le <|
    P.hasGraphBandwidth_couplingMatrix_two_mul hC2 νLoc lamLoc ν lam hI_disj hJ_disj hJ_sub
      (Matrix.hasGraphBandwidth_graphBandwidth hB)

end CouplingBandwidth

end SeparableCoupledNLP

/-! ### 2. Constant Bandwidth `1` on Dynamic Time-Horizon Path Graphs -/

section TimeHorizonLocality

/-- Undirected linear path graph on `Fin M`, connecting consecutive indices `a` and `b` satisfying
`a.1 + 1 = b.1 ∨ b.1 + 1 = a.1`. -/
def timeHorizonGraph (M : ℕ) : SimpleGraph (Fin M) where
  Adj a b := a.1 + 1 = b.1 ∨ b.1 + 1 = a.1
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by rcases h with h | h <;> omega⟩

/-- Decidability of adjacency in `timeHorizonGraph M`. -/
instance instDecidableRelTimeHorizonGraphAdj (M : ℕ) : DecidableRel (timeHorizonGraph M).Adj :=
  fun a b ↦ inferInstanceAs (Decidable (a.1 + 1 = b.1 ∨ b.1 + 1 = a.1))

@[simp, grind =] theorem timeHorizonGraph_adj {M : ℕ} (a b : Fin M) :
    (timeHorizonGraph M).Adj a b ↔ a.1 + 1 = b.1 ∨ b.1 + 1 = a.1 := Iff.rfl

/-- Canonical pairwise-disjoint constraint vertex partition induced by a transition-slot map
`transitionSlot : (ιCouplEq ⊕ ιCouplIneq) → Fin M`. -/
def timeHorizonConstraintPartition {M : ℕ} {ιCouplEq ιCouplIneq : Type*}
    (transitionSlot : (ιCouplEq ⊕ ιCouplIneq) → Fin M) :
    Fin M → Set (ιCouplEq ⊕ ιCouplIneq) :=
  fun s ↦ {c | transitionSlot c = s}

@[simp, grind =] theorem mem_timeHorizonConstraintPartition_iff {M : ℕ}
    {ιCouplEq ιCouplIneq : Type*} {transitionSlot : (ιCouplEq ⊕ ιCouplIneq) → Fin M}
    {s : Fin M} {c : ιCouplEq ⊕ ιCouplIneq} :
    c ∈ timeHorizonConstraintPartition transitionSlot s ↔ transitionSlot c = s := Iff.rfl

/-- The fiber sets of `timeHorizonConstraintPartition transitionSlot` are pairwise disjoint. -/
theorem pairwise_disjoint_timeHorizonConstraintPartition {M : ℕ} {ιCouplEq ιCouplIneq : Type*}
    (transitionSlot : (ιCouplEq ⊕ ιCouplIneq) → Fin M) :
    Pairwise (Disjoint on timeHorizonConstraintPartition transitionSlot) :=
  fun _ _ huv ↦ Set.disjoint_left.mpr fun _ hcu hcv ↦ huv (hcu.symm.trans hcv)

/-- Snapshot-indexed primal vertex partition placing all primal coordinates of timestep `t` at
node `t : Fin (T + 2)` of `timeHorizonGraph (T + 2)`. -/
def timeHorizonPrimalPartition (T : ℕ) (ιVar : Fin (T + 2) → Type*) :
    Fin (T + 2) → Set (Sigma ιVar) :=
  fun t ↦ {p | p.1 = t}

@[simp, grind =] theorem mem_timeHorizonPrimalPartition_iff {T : ℕ} {ιVar : Fin (T + 2) → Type*}
    {t : Fin (T + 2)} {p : Sigma ιVar} :
    p ∈ timeHorizonPrimalPartition T ιVar t ↔ p.1 = t := Iff.rfl

/-- Snapshot-indexed constraint assignment placing each transition constraint `c` at snapshot node
`(transitionSlot c).1` of `timeHorizonGraph (T + 2)`. -/
def timeHorizonSnapshotConstraintPartition {T : ℕ} {ιCouplEq ιCouplIneq : Type*}
    (transitionSlot : (ιCouplEq ⊕ ιCouplIneq) → Fin (T + 1)) :
    Fin (T + 2) → Set (ιCouplEq ⊕ ιCouplIneq) :=
  fun t ↦ {c | (transitionSlot c).1 = t.1}

@[simp, grind =] theorem mem_timeHorizonSnapshotConstraintPartition_iff {T : ℕ}
    {ιCouplEq ιCouplIneq : Type*} {transitionSlot : (ιCouplEq ⊕ ιCouplIneq) → Fin (T + 1)}
    {t : Fin (T + 2)} {c : ιCouplEq ⊕ ιCouplIneq} :
    c ∈ timeHorizonSnapshotConstraintPartition transitionSlot t ↔
      (transitionSlot c).1 = t.1 := Iff.rfl

private lemma ne_and_not_adj_of_one_lt_edist {M : ℕ} {u v : Fin M}
    (hd : (1 : ℕ∞) < (timeHorizonGraph M).edist u v) :
    u.1 ≠ v.1 ∧ ¬ (u.1 + 1 = v.1 ∨ v.1 + 1 = u.1) := by
  refine ⟨fun hval ↦ by simp [Fin.ext hval] at hd, fun hadj ↦ ?_⟩
  rw [SimpleGraph.edist_eq_one_iff_adj.mpr hadj] at hd
  exact lt_irrefl _ hd

namespace SeparableCoupledNLP

/-- Nearest-neighbor inter-temporal coupling over `T + 2` snapshots and `T + 1` transition
intervals: every timestep `t : Fin (T + 2)` enters only coupling equality or inequality
constraints assigned by `transitionSlot` to a transition slot `s` incident to `t`
(`s.1 = t.1` or `s.1 + 1 = t.1`). -/
def IsTimeHorizonCoupled {T : ℕ} {ιVar ιParam ιLocEq ιLocIneq : Fin (T + 2) → Type*}
    {ιCouplParam ιCouplEq ιCouplIneq : Type*}
    (P : SeparableCoupledNLP (Fin (T + 2)) ιVar ιParam ιCouplParam ιLocEq ιLocIneq
      ιCouplEq ιCouplIneq)
    (transitionSlot : (ιCouplEq ⊕ ιCouplIneq) → Fin (T + 1)) : Prop :=
  (∀ (t : Fin (T + 2)) (jc : ιCouplEq),
      ¬ ((transitionSlot (Sum.inl jc)).1 = t.1 ∨ (transitionSlot (Sum.inl jc)).1 + 1 = t.1) →
        ∀ (xi : EuclideanSpace ℝ (ιVar t)) (θc : EuclideanSpace ℝ ιCouplParam),
          P.couplEqTerm t jc xi θc = 0) ∧
    (∀ (t : Fin (T + 2)) (rc : ιCouplIneq),
      ¬ ((transitionSlot (Sum.inr rc)).1 = t.1 ∨ (transitionSlot (Sum.inr rc)).1 + 1 = t.1) →
        ∀ (xi : EuclideanSpace ℝ (ιVar t)) (θc : EuclideanSpace ℝ ιCouplParam),
          P.couplIneqTerm t rc xi θc = 0)

@[simp, grind =] theorem isTimeHorizonCoupled_iff {T : ℕ}
    {ιVar ιParam ιLocEq ιLocIneq : Fin (T + 2) → Type*} {ιCouplParam ιCouplEq ιCouplIneq : Type*}
    (P : SeparableCoupledNLP (Fin (T + 2)) ιVar ιParam ιCouplParam ιLocEq ιLocIneq
      ιCouplEq ιCouplIneq)
    (transitionSlot : (ιCouplEq ⊕ ιCouplIneq) → Fin (T + 1)) :
    P.IsTimeHorizonCoupled transitionSlot ↔
      (∀ (t : Fin (T + 2)) (jc : ιCouplEq),
          ¬ ((transitionSlot (Sum.inl jc)).1 = t.1 ∨
              (transitionSlot (Sum.inl jc)).1 + 1 = t.1) →
            ∀ (xi : EuclideanSpace ℝ (ιVar t)) (θc : EuclideanSpace ℝ ιCouplParam),
              P.couplEqTerm t jc xi θc = 0) ∧
        (∀ (t : Fin (T + 2)) (rc : ιCouplIneq),
          ¬ ((transitionSlot (Sum.inr rc)).1 = t.1 ∨
              (transitionSlot (Sum.inr rc)).1 + 1 = t.1) →
            ∀ (xi : EuclideanSpace ℝ (ιVar t)) (θc : EuclideanSpace ℝ ιCouplParam),
              P.couplIneqTerm t rc xi θc = 0) := Iff.rfl

/-- Under `IsTimeHorizonCoupled`, every entry of `couplingGradMatrix` vanishes whenever constraint
`c` is not incident to timestep `t`. -/
theorem IsTimeHorizonCoupled.couplingGradMatrix_eq_zero_of_not_incident {T : ℕ}
    {ιVar ιParam ιLocEq ιLocIneq : Fin (T + 2) → Type*} {ιCouplParam ιCouplEq ιCouplIneq : Type*}
    [∀ t, DecidableEq (ιVar t)]
    {P : SeparableCoupledNLP (Fin (T + 2)) ιVar ιParam ιCouplParam ιLocEq ιLocIneq
      ιCouplEq ιCouplIneq}
    {transitionSlot : (ιCouplEq ⊕ ιCouplIneq) → Fin (T + 1)}
    (hTH : P.IsTimeHorizonCoupled transitionSlot)
    (x : EuclideanSpace ℝ (Sigma ιVar)) (θ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam))
    (c : ιCouplEq ⊕ ιCouplIneq) (t : Fin (T + 2)) (k : ιVar t)
    (hnot : ¬ ((transitionSlot c).1 = t.1 ∨ (transitionSlot c).1 + 1 = t.1)) :
    P.couplingGradMatrix x θ c ⟨t, k⟩ = 0 := by
  rcases c with jc | rc
  · rw [couplingGradMatrix_inl, couplEqJacX_apply,
      show (fun yi ↦ P.couplEqTerm t jc yi (couplParamProj θ)) = fun _ ↦ (0 : ℝ) from
        funext fun yi ↦ hTH.1 t jc hnot yi (couplParamProj θ)]
    simp
  · rw [couplingGradMatrix_inr, couplIneqJacX_apply,
      show (fun yi ↦ P.couplIneqTerm t rc yi (couplParamProj θ)) = fun _ ↦ (0 : ℝ) from
        funext fun yi ↦ hTH.2 t rc hnot yi (couplParamProj θ)]
    simp

/-- On the snapshot path graph `timeHorizonGraph (T + 2)`, any dynamic problem satisfying
`IsTimeHorizonCoupled` has coupling gradient matrix `couplingGradMatrix` of bandwidth `1`
regardless of the horizon parameter `T : ℕ`. -/
theorem hasGraphBandwidth_timeHorizonSnapshot_couplingGradMatrix_one {T : ℕ}
    {ιVar ιParam ιLocEq ιLocIneq : Fin (T + 2) → Type*} {ιCouplParam ιCouplEq ιCouplIneq : Type*}
    [∀ t, DecidableEq (ιVar t)]
    {P : SeparableCoupledNLP (Fin (T + 2)) ιVar ιParam ιCouplParam ιLocEq ιLocIneq
      ιCouplEq ιCouplIneq}
    {transitionSlot : (ιCouplEq ⊕ ιCouplIneq) → Fin (T + 1)}
    (hTH : P.IsTimeHorizonCoupled transitionSlot)
    (x : EuclideanSpace ℝ (Sigma ιVar)) (θ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam)) :
    (P.couplingGradMatrix x θ).HasGraphBandwidth (timeHorizonGraph (T + 2))
      (timeHorizonSnapshotConstraintPartition transitionSlot)
      (timeHorizonPrimalPartition T ιVar) 1 := by
  rw [Matrix.hasGraphBandwidth_iff]
  rintro u v hd c hc ⟨t, k⟩ htk
  rw [mem_timeHorizonSnapshotConstraintPartition_iff] at hc
  rw [mem_timeHorizonPrimalPartition_iff] at htk
  dsimp at htk; subst htk
  obtain ⟨hne, hnadj⟩ := ne_and_not_adj_of_one_lt_edist hd
  exact hTH.couplingGradMatrix_eq_zero_of_not_incident x θ c t k (by omega)

section TimeHorizonCouplingMatrix
variable {T : ℕ} {ιVar ιParam ιLocEq ιLocIneq : Fin (T + 2) → Type*}
  {ιCouplParam ιCouplEq ιCouplIneq : Type*}
  [∀ t, Fintype (ιVar t)] [∀ t, DecidableEq (ιVar t)]
  [∀ t, Fintype (ιParam t)] [∀ t, DecidableEq (ιParam t)]
  [Fintype ιCouplParam] [DecidableEq ιCouplParam]
  [∀ t, Fintype (ιLocEq t)] [∀ t, DecidableEq (ιLocEq t)]
  [∀ t, Fintype (ιLocIneq t)] [∀ t, DecidableEq (ιLocIneq t)]
  [Fintype ιCouplEq] [DecidableEq ιCouplEq] [Fintype ιCouplIneq] [DecidableEq ιCouplIneq]

/-- Horizon-independent tridiagonal locality: for every `T : ℕ`, under `HasProblemC2Regularity`
and `IsTimeHorizonCoupled transitionSlot`, `couplingMatrix` has bandwidth `1` on
`timeHorizonGraph (T + 1)` with respect to `timeHorizonConstraintPartition transitionSlot`. -/
theorem hasGraphBandwidth_timeHorizon_couplingMatrix_one
    {P : SeparableCoupledNLP (Fin (T + 2)) ιVar ιParam ιCouplParam ιLocEq ιLocIneq
      ιCouplEq ιCouplIneq}
    {x : EuclideanSpace ℝ (Sigma ιVar)} {θ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam)}
    {transitionSlot : (ιCouplEq ⊕ ιCouplIneq) → Fin (T + 1)}
    (hC2 : P.HasProblemC2Regularity x θ) (hTH : P.IsTimeHorizonCoupled transitionSlot)
    (νLoc : ∀ t, ιLocEq t → ℝ) (lamLoc : ∀ t, ιLocIneq t → ℝ)
    (ν : ιCouplEq → ℝ) (lam : ιCouplIneq → ℝ) :
    (P.couplingMatrix x θ νLoc lamLoc ν lam).HasGraphBandwidth (timeHorizonGraph (T + 1))
      (timeHorizonConstraintPartition transitionSlot)
      (timeHorizonConstraintPartition transitionSlot) 1 := by
  rw [P.couplingMatrix_eq_decomp hC2 νLoc lamLoc ν lam,
    Matrix.mul_assoc (Matrix.fromBlocks (1 : Matrix ιCouplEq ιCouplEq ℝ) 0 0 _),
    Matrix.mul_assoc (Matrix.fromBlocks (1 : Matrix ιCouplEq ιCouplEq ℝ) 0 0 _)]
  refine hasGraphBandwidth_fromBlocks_diag_mul_sub
    (pairwise_disjoint_timeHorizonConstraintPartition transitionSlot) _ _ ?_
  rw [Matrix.hasGraphBandwidth_iff]
  intro u v hd c₁ hc₁ c₂ hc₂
  rw [mem_timeHorizonConstraintPartition_iff] at hc₁ hc₂
  obtain ⟨hne, hnadj⟩ := ne_and_not_adj_of_one_lt_edist hd
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun ⟨t, k₂⟩ _ ↦ ?_
  have hdisj_t : ¬ (u.1 = t.1 ∨ u.1 + 1 = t.1) ∨ ¬ (v.1 = t.1 ∨ v.1 + 1 = t.1) := by omega
  rcases hdisj_t with hu_not | hv_not
  · have hinner : (P.couplingGradMatrix x θ * P.blockDiagPrimalInvKkt x θ νLoc lamLoc ν lam)
        c₁ ⟨t, k₂⟩ = 0 := by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun ⟨t', k₁⟩ _ ↦ ?_
      by_cases htt' : t' = t
      · subst htt'
        rw [hTH.couplingGradMatrix_eq_zero_of_not_incident x θ c₁ t' k₁ (hc₁.symm ▸ hu_not),
          zero_mul]
      · simp [blockDiagPrimalInvKkt_apply, htt']
    rw [hinner, zero_mul]
  · rw [Matrix.transpose_apply,
      hTH.couplingGradMatrix_eq_zero_of_not_incident x θ c₂ t k₂ (hc₂.symm ▸ hv_not), mul_zero]

/-- Horizon-independent minimum graph bandwidth bound `graphBandwidth ≤ 1` for `couplingMatrix` on
`timeHorizonGraph (T + 1)` across all horizon lengths `T : ℕ`. -/
theorem graphBandwidth_timeHorizon_couplingMatrix_le_one
    {P : SeparableCoupledNLP (Fin (T + 2)) ιVar ιParam ιCouplParam ιLocEq ιLocIneq
      ιCouplEq ιCouplIneq}
    {x : EuclideanSpace ℝ (Sigma ιVar)} {θ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam)}
    {transitionSlot : (ιCouplEq ⊕ ιCouplIneq) → Fin (T + 1)}
    (hC2 : P.HasProblemC2Regularity x θ) (hTH : P.IsTimeHorizonCoupled transitionSlot)
    (νLoc : ∀ t, ιLocEq t → ℝ) (lamLoc : ∀ t, ιLocIneq t → ℝ)
    (ν : ιCouplEq → ℝ) (lam : ιCouplIneq → ℝ) :
    (P.couplingMatrix x θ νLoc lamLoc ν lam).graphBandwidth (timeHorizonGraph (T + 1))
      (timeHorizonConstraintPartition transitionSlot)
      (timeHorizonConstraintPartition transitionSlot) ≤ 1 :=
  Matrix.graphBandwidth_le
    (P.hasGraphBandwidth_timeHorizon_couplingMatrix_one hC2 hTH νLoc lamLoc ν lam)

end TimeHorizonCouplingMatrix

end SeparableCoupledNLP

end TimeHorizonLocality

/-! ### 3. Non-Degenerate Multi-Period Storage and Dispatch Witness Family -/

section DynamicStorageDispatchWitness

/-- Transition-slot projection for a multi-period problem with `Fin (T + 1)` inter-temporal
equality balance constraints and `Fin 0` coupling inequalities. -/
def dynamicStorageTransitionSlot (T : ℕ) : (Fin (T + 1) ⊕ Fin 0) → Fin (T + 1) :=
  Sum.elim id Fin.elim0

@[simp, grind =] theorem dynamicStorageTransitionSlot_inl (T : ℕ) (s : Fin (T + 1)) :
    dynamicStorageTransitionSlot T (Sum.inl s) = s := rfl

/-- Strongly convex multi-period storage and dispatch `SeparableCoupledNLP` over `Fin (T + 2)`
snapshots: at each timestep `t`, coordinate `0` is the storage state with quadratic tracking cost
`(1 / 2) * (x_{t,0} - θ_t)^2`, coordinate `1` is a local dispatch variable with cost
`(1 / 2) * x_{t,1}^2 + x_{t,1}` and active nonnegativity bound `-x_{t,1} ≤ 0`, and transition `s`
enforces the inter-temporal state balance `x_{s+1,0} - x_{s,0} - θ_{c,s} = 0`. -/
noncomputable def dynamicStorageDispatchNLP (T : ℕ) :
    SeparableCoupledNLP (Fin (T + 2)) (fun _ ↦ Fin 2) (fun _ ↦ Unit) (Fin (T + 1))
      (fun _ ↦ Fin 0) (fun _ ↦ Unit) (Fin (T + 1)) (Fin 0) where
  localObj _ xi θi :=
    (1 / 2 : ℝ) * (xi.ofLp 0 - θi.ofLp ()) ^ 2 + (1 / 2 : ℝ) * xi.ofLp 1 ^ 2 + xi.ofLp 1
  localEqCon _ j _ _ := Fin.elim0 j
  localIneqCon _ _ xi _ := -xi.ofLp 1
  couplEqTerm t s xi θc :=
    if s.1 = t.1 then -xi.ofLp 0 - θc.ofLp s
    else if s.1 + 1 = t.1 then xi.ofLp 0 else 0
  couplIneqTerm _ rc _ _ := Fin.elim0 rc

@[simp, grind =] theorem dynamicStorageDispatchNLP_couplEqTerm (T : ℕ) (t : Fin (T + 2))
    (s : Fin (T + 1)) (xi : EuclideanSpace ℝ (Fin 2)) (θc : EuclideanSpace ℝ (Fin (T + 1))) :
    (dynamicStorageDispatchNLP T).couplEqTerm t s xi θc =
      if s.1 = t.1 then -xi.ofLp 0 - θc.ofLp s
      else if s.1 + 1 = t.1 then xi.ofLp 0 else 0 := rfl

@[simp, grind =] theorem dynamicStorageDispatchNLP_couplIneqTerm (T : ℕ) (t : Fin (T + 2))
    (rc : Fin 0) (xi : EuclideanSpace ℝ (Fin 2)) (θc : EuclideanSpace ℝ (Fin (T + 1))) :
    (dynamicStorageDispatchNLP T).couplIneqTerm t rc xi θc = Fin.elim0 rc := rfl

private noncomputable def euclidCoordCLM {ι : Type*} (k : ι) :
    EuclideanSpace ℝ ι →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) k).comp
    (EuclideanSpace.equiv ι ℝ).toContinuousLinearMap

@[simp] private lemma euclidCoordCLM_apply {ι : Type*} (k : ι)
    (x : EuclideanSpace ℝ ι) : euclidCoordCLM k x = x.ofLp k := rfl

private noncomputable abbrev dynZeroX (T : ℕ) :
    EuclideanSpace ℝ (Sigma fun _ : Fin (T + 2) ↦ Fin 2) := 0

private noncomputable abbrev dynZeroTheta (T : ℕ) :
    EuclideanSpace ℝ ((Sigma fun _ : Fin (T + 2) ↦ Unit) ⊕ Fin (T + 1)) := 0

private noncomputable abbrev dynAugZero (T : ℕ) (t : Fin (T + 2)) :
    EuclideanSpace ℝ (Unit ⊕ Fin (T + 1) ⊕ Fin (T + 1) ⊕ Fin 0) :=
  augLocalParam t (dynZeroTheta T) (0 : Fin (T + 1) → ℝ) Fin.elim0

/-- Every global equality constraint `Sum.inr s` of `(dynamicStorageDispatchNLP T).toGlobalNLP`
equals the exact inter-temporal state balance `x_{s+1,0} - x_{s,0} - θ_{c,s}`. -/
theorem dynamicStorageDispatchNLP_couplEq_sum (T : ℕ)
    (x : EuclideanSpace ℝ (Sigma fun _ : Fin (T + 2) ↦ Fin 2))
    (θ : EuclideanSpace ℝ ((Sigma fun _ : Fin (T + 2) ↦ Unit) ⊕ Fin (T + 1)))
    (s : Fin (T + 1)) :
    (dynamicStorageDispatchNLP T).toGlobalNLP.eqCon (Sum.inr s) x θ =
      x.ofLp ⟨⟨s.1 + 1, by omega⟩, 0⟩ - x.ofLp ⟨⟨s.1, by omega⟩, 0⟩ - θ.ofLp (Sum.inr s) := by
  rw [SeparableCoupledNLP.toGlobalNLP_eqCon_inr]
  let t₀ : Fin (T + 2) := ⟨s.1, by omega⟩
  let t₁ : Fin (T + 2) := ⟨s.1 + 1, by omega⟩
  have ht01 : t₀ ≠ t₁ := fun h ↦ by have hv := congr_arg Fin.val h; dsimp [t₀, t₁] at hv; omega
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t₀),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨ht01.symm, Finset.mem_univ t₁⟩)]
  have hrest : ∑ t ∈ (Finset.univ.erase t₀).erase t₁,
      (dynamicStorageDispatchNLP T).couplEqTerm t s (globalPrimalProj t x) (couplParamProj θ) =
      0 := Finset.sum_eq_zero fun t ht ↦ by
    have h1 : s.1 + 1 ≠ t.1 := fun h ↦ (Finset.mem_erase.mp ht).1 (Fin.ext h.symm)
    have h0 : s.1 ≠ t.1 :=
      fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1 (Fin.ext h.symm)
    simp [dynamicStorageDispatchNLP, h0, h1]
  rw [hrest, add_zero]
  simp [dynamicStorageDispatchNLP, t₀, t₁]
  ring

/-- `dynamicStorageDispatchNLP T` satisfies `IsTimeHorizonCoupled` for every horizon `T : ℕ`. -/
theorem isTimeHorizonCoupled_dynamicStorageDispatchNLP (T : ℕ) :
    (dynamicStorageDispatchNLP T).IsTimeHorizonCoupled (dynamicStorageTransitionSlot T) := by
  rw [SeparableCoupledNLP.isTimeHorizonCoupled_iff]
  refine ⟨fun t s hnot xi θc ↦ ?_, fun _ rc ↦ Fin.elim0 rc⟩
  rw [dynamicStorageTransitionSlot_inl] at hnot; push Not at hnot
  simp [dynamicStorageDispatchNLP, hnot.1, hnot.2]

/-- `dynamicStorageDispatchNLP T` satisfies `HasProblemC2Regularity` at every `(x, θ)`. -/
theorem hasProblemC2Regularity_dynamicStorageDispatchNLP (T : ℕ)
    (x : EuclideanSpace ℝ (Sigma fun _ : Fin (T + 2) ↦ Fin 2))
    (θ : EuclideanSpace ℝ ((Sigma fun _ : Fin (T + 2) ↦ Unit) ⊕ Fin (T + 1))) :
    (dynamicStorageDispatchNLP T).HasProblemC2Regularity x θ := by
  rw [SeparableCoupledNLP.hasProblemC2Regularity_iff]
  let x0L := (euclidCoordCLM (0 : Fin 2)).comp
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ Unit))
  let x1L := (euclidCoordCLM (1 : Fin 2)).comp
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ Unit))
  let pL := (euclidCoordCLM ()).comp
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ Unit))
  let xc0L := (euclidCoordCLM (0 : Fin 2)).comp
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin (T + 1))))
  refine ⟨fun _ ↦ ?_, fun _ j ↦ Fin.elim0 j, fun _ _ ↦ x1L.contDiff.neg.contDiffAt,
    fun t s ↦ ?_, fun _ rc ↦ Fin.elim0 rc⟩
  · exact (((contDiff_const.mul ((x0L.contDiff.sub pL.contDiff).pow 2)).add
      (contDiff_const.mul (x1L.contDiff.pow 2))).add x1L.contDiff).contDiffAt
  · change ContDiffAt ℝ 2 (fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin (T + 1)) ↦
      (dynamicStorageDispatchNLP T).couplEqTerm t s q.1 q.2) _
    dsimp only [dynamicStorageDispatchNLP]
    split_ifs
    · exact (xc0L.contDiff.neg.sub ((euclidCoordCLM s).comp
        (ContinuousLinearMap.snd ℝ _ _)).contDiff).contDiffAt
    · exact xc0L.contDiff.contDiffAt
    · exact contDiff_const.contDiffAt

private lemma fderiv_subproblem_lagrangian_dynZero (T : ℕ) (t : Fin (T + 2))
    (y : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun z ↦ ((dynamicStorageDispatchNLP T).subproblemNLP t).lagrangian z
      (dynAugZero T t) Fin.elim0 (fun _ ↦ (1 : ℝ))) y =
      y.ofLp 0 • euclidCoordCLM (0 : Fin 2) + y.ofLp 1 • euclidCoordCLM (1 : Fin 2) := by
  have heq : (fun z ↦ ((dynamicStorageDispatchNLP T).subproblemNLP t).lagrangian z
      (dynAugZero T t) Fin.elim0 (fun _ ↦ (1 : ℝ))) =
      fun z : EuclideanSpace ℝ (Fin 2) ↦
        (1 / 2 : ℝ) * (euclidCoordCLM 0 z) ^ 2 + (1 / 2 : ℝ) * (euclidCoordCLM 1 z) ^ 2 := by
    ext z
    simp [ParametricNLP.lagrangian_apply, SeparableCoupledNLP.subproblemNLP_obj,
      SeparableCoupledNLP.subproblemNLP_eqCon, SeparableCoupledNLP.subproblemNLP_ineqCon,
      SeparableCoupledNLP.subproblemObjective_apply, dynamicStorageDispatchNLP]
  rw [heq]
  have h0 : HasFDerivAt
      (fun z : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * (euclidCoordCLM 0 z) ^ 2)
      (y.ofLp 0 • euclidCoordCLM (0 : Fin 2)) y :=
    ((((euclidCoordCLM (0 : Fin 2)).hasFDerivAt (x := y)).pow 2).const_mul (1 / 2 : ℝ))
      |>.congr_fderiv (by ext u; simp; ring)
  have h1 : HasFDerivAt
      (fun z : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * (euclidCoordCLM 1 z) ^ 2)
      (y.ofLp 1 • euclidCoordCLM (1 : Fin 2)) y :=
    ((((euclidCoordCLM (1 : Fin 2)).hasFDerivAt (x := y)).pow 2).const_mul (1 / 2 : ℝ))
      |>.congr_fderiv (by ext u; simp; ring)
  exact (h0.add h1).fderiv

private lemma fderiv_fderiv_subproblem_lagrangian_dynZero (T : ℕ) (t : Fin (T + 2))
    (u w : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fderiv ℝ (fun z ↦ ((dynamicStorageDispatchNLP T).subproblemNLP t).lagrangian z
      (dynAugZero T t) Fin.elim0 (fun _ ↦ (1 : ℝ)))) 0 u w =
      u.ofLp 0 * w.ofLp 0 + u.ofLp 1 * w.ofLp 1 := by
  rw [funext (fderiv_subproblem_lagrangian_dynZero T t)]
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
    (euclidCoordCLM (0 : Fin 2)).smulRight (euclidCoordCLM (0 : Fin 2)) +
      (euclidCoordCLM (1 : Fin 2)).smulRight (euclidCoordCLM (1 : Fin 2))
  have hL : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦
      y.ofLp 0 • euclidCoordCLM (0 : Fin 2) + y.ofLp 1 • euclidCoordCLM (1 : Fin 2)) L 0 :=
    L.hasFDerivAt.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  rw [hL.fderiv]; simp [L]

/-- At nominal equilibrium `(0, 0)`, `dynamicStorageDispatchNLP T` satisfies `IsGlobalKKT`. -/
theorem isGlobalKKT_dynamicStorageDispatchNLP (T : ℕ) :
    (dynamicStorageDispatchNLP T).IsGlobalKKT 0 0 (fun _ ↦ Fin.elim0) (fun _ _ ↦ (1 : ℝ))
      0 Fin.elim0 := by
  rw [SeparableCoupledNLP.isGlobalKKT_iff, ParametricNLP.isKKT_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro (⟨_, j⟩ | s)
    · exact Fin.elim0 j
    · rw [dynamicStorageDispatchNLP_couplEq_sum]; simp
  · rintro (⟨_, ⟨⟩⟩ | rc) <;>
      [simp [SeparableCoupledNLP.toGlobalNLP_ineqCon_inl, dynamicStorageDispatchNLP];
        exact Fin.elim0 rc]
  · rintro (⟨_, ⟨⟩⟩ | rc) <;> [simp [Sigma.uncurry]; exact Fin.elim0 rc]
  · rintro (⟨_, ⟨⟩⟩ | rc) <;>
      [simp [SeparableCoupledNLP.toGlobalNLP_ineqCon_inl, dynamicStorageDispatchNLP];
        exact Fin.elim0 rc]
  · rw [(dynamicStorageDispatchNLP T).fderiv_toGlobalNLP_lagrangian_eq_sum
      (hasProblemC2Regularity_dynamicStorageDispatchNLP T 0 0)
      (fun _ ↦ Fin.elim0) (fun _ _ ↦ (1 : ℝ)) 0 Fin.elim0]
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    have hf0 : fderiv ℝ (fun yi ↦ ((dynamicStorageDispatchNLP T).subproblemNLP t).lagrangian yi
        (dynAugZero T t) Fin.elim0 (fun _ ↦ (1 : ℝ)))
        (globalPrimalProj t (dynZeroX T)) = 0 := by
      rw [map_zero, fderiv_subproblem_lagrangian_dynZero]; ext u; simp
    rw [hf0]; exact ContinuousLinearMap.zero_comp _

/-- At `(0, 0)`, `dynamicStorageDispatchNLP T` satisfies `HasGlobalStrictComplementarity` with
strictly positive multipliers `lamLoc = 1` on all `T + 2` active local dispatch bounds. -/
theorem hasGlobalStrictComplementarity_dynamicStorageDispatchNLP (T : ℕ) :
    (dynamicStorageDispatchNLP T).HasGlobalStrictComplementarity 0 0 (fun _ _ ↦ (1 : ℝ))
      Fin.elim0 := by
  rw [SeparableCoupledNLP.hasGlobalStrictComplementarity_iff,
    ParametricNLP.hasStrictComplementarity_iff]
  rintro (⟨_, ⟨⟩⟩ | rc) _ <;> [simp [Sigma.uncurry]; exact Fin.elim0 rc]

/-- At `(0, 0)`, `dynamicStorageDispatchNLP T` satisfies `HasLocalSOSC` for every `T : ℕ`. -/
theorem hasLocalSOSC_dynamicStorageDispatchNLP (T : ℕ) :
    (dynamicStorageDispatchNLP T).HasLocalSOSC 0 0 (fun _ ↦ Fin.elim0) (fun _ _ ↦ (1 : ℝ))
      0 Fin.elim0 := by
  rw [SeparableCoupledNLP.hasLocalSOSC_iff]; intro t
  change ((dynamicStorageDispatchNLP T).subproblemNLP t).HasSOSC
    (globalPrimalProj t (dynZeroX T)) (dynAugZero T t) Fin.elim0 (fun _ ↦ (1 : ℝ))
  rw [map_zero, ParametricNLP.hasSOSC_iff]; intro u _ hne
  change 0 < fderiv ℝ (fderiv ℝ (fun z ↦
    ((dynamicStorageDispatchNLP T).subproblemNLP t).lagrangian z
      (dynAugZero T t) Fin.elim0 (fun _ ↦ (1 : ℝ)))) 0 u u
  rw [fderiv_fderiv_subproblem_lagrangian_dynZero]
  have hne01 : u.ofLp 0 ≠ 0 ∨ u.ofLp 1 ≠ 0 := by
    by_contra! h; apply hne; ext k; fin_cases k <;> [exact h.1; exact h.2]
  rcases hne01 with h0 | h1
  · exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr h0) (mul_self_nonneg _)
  · exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_self_pos.mpr h1)

/-- At `(0, 0)`, `dynamicStorageDispatchNLP T` satisfies `HasGlobalLICQ` across all `T + 1`
inter-temporal state balance equations and all `T + 2` active local dispatch bounds. -/
theorem hasGlobalLICQ_dynamicStorageDispatchNLP (T : ℕ) :
    (dynamicStorageDispatchNLP T).HasGlobalLICQ 0 0 := by
  let EGlob := EuclideanSpace ℝ (Sigma fun _ : Fin (T + 2) ↦ Fin 2)
  rw [SeparableCoupledNLP.hasGlobalLICQ_iff, ParametricNLP.hasLICQ_iff_forall_sum_eq_zero]
  intro v w _ hsum
  have hf_eq : ∀ (s : Fin (T + 1)) (u : EGlob),
      fderiv ℝ (fun y ↦ (dynamicStorageDispatchNLP T).toGlobalNLP.eqCon (Sum.inr s) y 0) 0 u =
        u.ofLp ⟨⟨s.1 + 1, by omega⟩, 0⟩ - u.ofLp ⟨⟨s.1, by omega⟩, 0⟩ := fun s u ↦ by
    let Ls : EGlob →L[ℝ] ℝ := euclidCoordCLM ⟨⟨s.1 + 1, by omega⟩, (0 : Fin 2)⟩ -
      euclidCoordCLM ⟨⟨s.1, by omega⟩, (0 : Fin 2)⟩
    have hd : HasFDerivAt
        (fun y ↦ (dynamicStorageDispatchNLP T).toGlobalNLP.eqCon (Sum.inr s) y 0) Ls 0 :=
      Ls.hasFDerivAt.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by
        dsimp only; rw [dynamicStorageDispatchNLP_couplEq_sum]
        simp only [PiLp.zero_apply, sub_zero]; rfl)
    rw [hd.fderiv]; rfl
  have hf_ineq : ∀ (t : Fin (T + 2)) (u : EGlob),
      fderiv ℝ (fun y ↦ (dynamicStorageDispatchNLP T).toGlobalNLP.ineqCon (Sum.inl ⟨t, ()⟩) y 0)
        0 u = -u.ofLp ⟨t, 1⟩ := fun t u ↦ by
    let Lt : EGlob →L[ℝ] ℝ := -euclidCoordCLM ⟨t, (1 : Fin 2)⟩
    have hd : HasFDerivAt
        (fun y ↦ (dynamicStorageDispatchNLP T).toGlobalNLP.ineqCon (Sum.inl ⟨t, ()⟩) y 0) Lt 0 :=
      Lt.hasFDerivAt.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
    rw [hd.fderiv]; rfl
  have hw0 : w = 0 := by
    ext (⟨t₀, ⟨⟩⟩ | rc)
    · let u : EGlob := EuclideanSpace.single ⟨t₀, (1 : Fin 2)⟩ (1 : ℝ)
      have hu := congr_arg (fun L : StrongDual ℝ EGlob ↦ L u) hsum
      simp only [add_apply, sum_apply, smul_apply, smul_eq_mul, zero_apply, Fintype.sum_sum_type,
        Fintype.sum_sigma, Fintype.sum_empty, Fintype.sum_unique, zero_add, add_zero] at hu
      have hc0 : ∑ s : Fin (T + 1), v (Sum.inr s) *
          (fderiv ℝ (fun y ↦ (dynamicStorageDispatchNLP T).toGlobalNLP.eqCon (Sum.inr s) y 0)
            0) u = 0 := Finset.sum_eq_zero fun s _ ↦ by rw [hf_eq s u]; simp [u]
      rw [hc0, zero_add, Finset.sum_eq_single t₀] at hu
      · rw [hf_ineq t₀ u] at hu; simpa [u] using hu
      · intro t _ hne; rw [hf_ineq t u]
        have hns : (⟨t, (1 : Fin 2)⟩ : Sigma fun _ : Fin (T + 2) ↦ Fin 2) ≠ ⟨t₀, 1⟩ :=
          fun h ↦ hne (congr_arg Sigma.fst h)
        simp [u, hns]
      · intro hm; exact absurd (Finset.mem_univ t₀) hm
    · exact Fin.elim0 rc
  refine ⟨?_, hw0⟩
  ext (⟨_, j⟩ | s₀); · exact Fin.elim0 j
  · let u : EGlob := WithLp.toLp 2 fun p ↦ if s₀.1 < p.1.1 ∧ p.2 = 0 then (1 : ℝ) else 0
    have hu := congr_arg (fun L : StrongDual ℝ EGlob ↦ L u) hsum
    rw [hw0] at hu
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero, sum_apply, smul_apply,
      smul_eq_mul, zero_apply, Fintype.sum_sum_type, Fintype.sum_empty, zero_add] at hu
    rw [Finset.sum_eq_single s₀] at hu
    · rw [hf_eq s₀ u] at hu; simpa [u] using hu
    · intro s _ hne; rw [hf_eq s u]
      have hsval : s.1 ≠ s₀.1 := fun h ↦ hne (Fin.ext h)
      by_cases hlt : s.1 < s₀.1
      · have h1 : ¬ s₀.1 < s.1 + 1 := by omega
        have h0 : ¬ s₀.1 < s.1 := by omega
        simp [u, h1, h0]
      · have h0 : s₀.1 < s.1 := by omega
        have h1 : s₀.1 < s.1 + 1 := by omega
        simp [u, h0, h1]
    · intro hm; exact absurd (Finset.mem_univ s₀) hm

private lemma primalInvKKTBlock_dynZero (T : ℕ) (t : Fin (T + 2)) (k₁ k₂ : Fin 2) :
    ((dynamicStorageDispatchNLP T).subproblemNLP t).primalInvKKTBlock
      (globalPrimalProj t (dynZeroX T)) (dynAugZero T t)
      Fin.elim0 (fun _ ↦ (1 : ℝ)) k₁ k₂ = if k₁ = 0 ∧ k₂ = 0 then 1 else 0 := by
  let Q := (dynamicStorageDispatchNLP T).subproblemNLP t
  let θb := dynAugZero T t
  let K := Q.kktJacobianMatrix 0 θb Fin.elim0 (fun _ ↦ (1 : ℝ))
  let Kinv : Matrix (Fin 2 ⊕ Fin 0 ⊕ Unit) (Fin 2 ⊕ Fin 0 ⊕ Unit) ℝ :=
    Matrix.of fun r c ↦ match r, c with
      | Sum.inl 0, Sum.inl 0 => 1
      | Sum.inl 1, Sum.inr (Sum.inr ()) => -1
      | Sum.inr (Sum.inr ()), Sum.inl 1 => -1
      | Sum.inr (Sum.inr ()), Sum.inr (Sum.inr ()) => -1
      | _, _ => 0
  have hhess : ∀ a b : Fin 2,
      hessianMatrix (fun y ↦ Q.lagrangian y θb Fin.elim0 (fun _ ↦ (1 : ℝ))) 0 a b =
        if a = b then 1 else 0 := fun a b ↦ by
    rw [Optimization.hessianMatrix_apply, fderiv_fderiv_subproblem_lagrangian_dynZero T t]
    fin_cases a <;> fin_cases b <;> simp
  have hineqJ : ∀ a : Fin 2, Q.ineqJacX 0 θb () a = if a = 1 then -1 else 0 := fun a ↦ by
    rw [ParametricNLP.ineqJacX_apply]
    let Lt : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := -euclidCoordCLM (1 : Fin 2)
    have hd : HasFDerivAt (fun y ↦ Q.ineqCon () y θb) Lt 0 :=
      Lt.hasFDerivAt.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
    rw [hd.fderiv]; fin_cases a <;> simp [Lt, euclidCoordCLM_apply]
  have hineq0 : Q.ineqCon () 0 θb = 0 := by
    simp [Q, SeparableCoupledNLP.subproblemNLP_ineqCon, dynamicStorageDispatchNLP]
  have hmul : K * Kinv = 1 := by
    ext r c
    rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type, Fin.sum_univ_two,
      Fintype.sum_empty, Fintype.sum_unique, zero_add]
    rcases r with rk | rj | ⟨⟩
    · rcases c with ck | cj | ⟨⟩
      · fin_cases rk <;> fin_cases ck <;> simp only [K, Kinv, Matrix.of_apply, Matrix.one_apply,
          Matrix.transpose_apply, ParametricNLP.kktJacobianMatrix_inl_inl,
          ParametricNLP.kktJacobianMatrix_inl_inr_inr, hhess, hineqJ] <;> norm_num
      · exact Fin.elim0 cj
      · fin_cases rk <;> simp only [K, Kinv, Matrix.of_apply, Matrix.one_apply,
          Matrix.transpose_apply, ParametricNLP.kktJacobianMatrix_inl_inl,
          ParametricNLP.kktJacobianMatrix_inl_inr_inr, hhess, hineqJ] <;> norm_num
    · exact Fin.elim0 rj
    · rcases c with ck | cj | ⟨⟩
      · fin_cases ck <;> simp only [K, Kinv, Matrix.of_apply, Matrix.one_apply,
          Matrix.diagonal_apply, ParametricNLP.kktJacobianMatrix_inr_inr_inl,
          ParametricNLP.kktJacobianMatrix_inr_inr_inr_inr, hineqJ, hineq0] <;> norm_num
      · exact Fin.elim0 cj
      · simp only [K, Kinv, Matrix.of_apply, Matrix.one_apply, Matrix.diagonal_apply,
          ParametricNLP.kktJacobianMatrix_inr_inr_inl,
          ParametricNLP.kktJacobianMatrix_inr_inr_inr_inr, hineqJ, hineq0]; norm_num
  rw [map_zero, ParametricNLP.primalInvKKTBlock_apply]
  change K⁻¹ (Sum.inl k₁) (Sum.inl k₂) = _
  rw [Matrix.inv_eq_right_inv hmul]; fin_cases k₁ <;> fin_cases k₂ <;> simp [Kinv]

private lemma couplEqJacX_dynZero (T : ℕ) (t : Fin (T + 2)) (s : Fin (T + 1)) (k : Fin 2) :
    (dynamicStorageDispatchNLP T).couplEqJacX t (dynZeroX T) (dynZeroTheta T) s k =
      if k = 0 then (if s.1 = t.1 then -1 else if s.1 + 1 = t.1 then 1 else 0) else 0 := by
  rw [SeparableCoupledNLP.couplEqJacX_apply, map_zero, map_zero]
  by_cases h0 : s.1 = t.1
  · let L0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := -euclidCoordCLM (0 : Fin 2)
    have hd : HasFDerivAt (fun yi ↦ (dynamicStorageDispatchNLP T).couplEqTerm t s yi 0) L0 0 :=
      L0.hasFDerivAt.congr_of_eventuallyEq (Filter.Eventually.of_forall fun yi ↦ by
        dsimp only [dynamicStorageDispatchNLP, L0]; simp [h0, euclidCoordCLM_apply])
    rw [hd.fderiv]; fin_cases k <;> simp [h0, L0, euclidCoordCLM_apply]
  · by_cases h1 : s.1 + 1 = t.1
    · let L1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := euclidCoordCLM (0 : Fin 2)
      have hd : HasFDerivAt (fun yi ↦ (dynamicStorageDispatchNLP T).couplEqTerm t s yi 0) L1 0 :=
        L1.hasFDerivAt.congr_of_eventuallyEq (Filter.Eventually.of_forall fun yi ↦ by
          dsimp only [dynamicStorageDispatchNLP, L1]; simp [h0, h1, euclidCoordCLM_apply])
      rw [hd.fderiv]; fin_cases k <;> simp [h0, h1, L1, euclidCoordCLM_apply]
    · have heq : (fun yi ↦ (dynamicStorageDispatchNLP T).couplEqTerm t s yi 0) =
          fun _ ↦ (0 : ℝ) := by ext yi; simp [dynamicStorageDispatchNLP, h0, h1]
      rw [heq]; fin_cases k <;> simp [h0, h1]

/-- Closed-form discrete-Laplacian coupling matrix of `dynamicStorageDispatchNLP T` at nominal
equilibrium: diagonal entries equal `2`, adjacent transition entries equal `-1`, and all
non-adjacent entries vanish. -/
theorem couplingMatrix_dynamicStorageDispatchNLP_apply (T : ℕ) (s₁ s₂ : Fin (T + 1)) :
    (dynamicStorageDispatchNLP T).couplingMatrix 0 0 (fun _ ↦ Fin.elim0) (fun _ _ ↦ (1 : ℝ))
      0 Fin.elim0 (Sum.inl s₁) (Sum.inl s₂) =
      if s₁ = s₂ then 2 else if (timeHorizonGraph (T + 1)).Adj s₁ s₂ then -1 else 0 := by
  let D1 : Matrix (Fin (T + 1) ⊕ Fin 0) (Fin (T + 1) ⊕ Fin 0) ℝ :=
    Matrix.fromBlocks (1 : Matrix (Fin (T + 1)) (Fin (T + 1)) ℝ) 0 0 (Matrix.diagonal Fin.elim0)
  change (dynamicStorageDispatchNLP T).couplingMatrix (dynZeroX T) (dynZeroTheta T)
      (fun _ ↦ Fin.elim0) (fun _ _ ↦ (1 : ℝ)) 0 Fin.elim0 (Sum.inl s₁) (Sum.inl s₂) = _
  rw [(dynamicStorageDispatchNLP T).couplingMatrix_eq_decomp
      (hasProblemC2Regularity_dynamicStorageDispatchNLP T (dynZeroX T) (dynZeroTheta T))
      (fun _ ↦ Fin.elim0) (fun _ _ ↦ (1 : ℝ)) 0 Fin.elim0,
    Matrix.mul_assoc D1, Matrix.mul_assoc D1,
    (dynamicStorageDispatchNLP T).couplingGradMatrix_mul_blockDiag_mul_transpose
      (dynZeroX T) (dynZeroTheta T) (fun _ ↦ Fin.elim0) (fun _ _ ↦ (1 : ℝ)) 0 Fin.elim0]
  trans ∑ t : Fin (T + 2),
      (if s₁.1 = t.1 then (-1 : ℝ) else if s₁.1 + 1 = t.1 then 1 else 0) *
        (if s₂.1 = t.1 then (-1 : ℝ) else if s₂.1 + 1 = t.1 then 1 else 0)
  · simp only [D1, Matrix.sub_apply, Matrix.fromBlocks_apply₁₁, Matrix.zero_apply, sub_zero,
      Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_empty, add_zero, Matrix.one_apply,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      Matrix.sum_apply, Fin.sum_univ_two, Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    let Gt := ((dynamicStorageDispatchNLP T).subproblemNLP t).primalInvKKTBlock
      (globalPrimalProj t (dynZeroX T)) (dynAugZero T t) Fin.elim0 (fun _ ↦ (1 : ℝ))
    let Jt := (dynamicStorageDispatchNLP T).couplEqJacX t (dynZeroX T) (dynZeroTheta T)
    change (Jt s₁ 0 * (Gt 0 0 * Jt s₂ 0 + Gt 0 1 * Jt s₂ 1) +
      Jt s₁ 1 * (Gt 1 0 * Jt s₂ 0 + Gt 1 1 * Jt s₂ 1)) = _
    dsimp only [Gt, Jt]
    simp only [primalInvKKTBlock_dynZero, couplEqJacX_dynZero, and_self, ↓reduceIte, Fin.isValue,
      one_ne_zero, and_false, false_and, mul_zero, zero_mul, one_mul, add_zero]
    split_ifs <;> norm_num
  · by_cases hsame : s₁ = s₂
    · subst hsame
      let t₀ : Fin (T + 2) := ⟨s₁.1, by omega⟩
      let t₁ : Fin (T + 2) := ⟨s₁.1 + 1, by omega⟩
      have ht01 : t₀ ≠ t₁ := fun h ↦ by
        have hv := congr_arg Fin.val h; dsimp [t₀, t₁] at hv; omega
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t₀),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨ht01.symm, Finset.mem_univ t₁⟩)]
      have hrest : ∑ t ∈ (Finset.univ.erase t₀).erase t₁,
          (if s₁.1 = t.1 then (-1 : ℝ) else if s₁.1 + 1 = t.1 then 1 else 0) *
            (if s₁.1 = t.1 then (-1 : ℝ) else if s₁.1 + 1 = t.1 then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun t ht ↦ by
          have h1 : s₁.1 + 1 ≠ t.1 := fun h ↦ (Finset.mem_erase.mp ht).1 (Fin.ext h.symm)
          have h0 : s₁.1 ≠ t.1 :=
            fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1 (Fin.ext h.symm)
          simp [h0, h1]
      rw [hrest, add_zero]; simp [t₀, t₁]; norm_num
    · have hkill : ∀ t : Fin (T + 2),
          (¬ (s₁.1 = t.1 ∨ s₁.1 + 1 = t.1) ∨ ¬ (s₂.1 = t.1 ∨ s₂.1 + 1 = t.1)) →
          (if s₁.1 = t.1 then (-1 : ℝ) else if s₁.1 + 1 = t.1 then 1 else 0) *
            (if s₂.1 = t.1 then (-1 : ℝ) else if s₂.1 + 1 = t.1 then 1 else 0) = 0 :=
        fun t hd ↦ by
          rcases hd with ha | hb
          · push Not at ha; simp [ha]
          · push Not at hb; simp [hb]
      by_cases hadj : (timeHorizonGraph (T + 1)).Adj s₁ s₂
      · have hrhs : (if s₁ = s₂ then (2 : ℝ)
            else if (timeHorizonGraph (T + 1)).Adj s₁ s₂ then -1 else 0) = -1 := by
          simp only [hsame, hadj, ↓reduceIte]
        rw [hrhs]
        rcases hadj with h12 | h21
        · let t₁ : Fin (T + 2) := ⟨s₂.1, by omega⟩
          rw [Finset.sum_eq_single t₁]
          · have hs10 : ¬ s₁.1 = t₁.1 := by dsimp [t₁]; omega
            simp [t₁, hs10, h12]
          · intro t _ hne; have hnt : s₂.1 ≠ t.1 := fun h ↦ hne (Fin.ext h.symm)
            exact hkill t (by omega)
          · intro hm; exact absurd (Finset.mem_univ t₁) hm
        · let t₁ : Fin (T + 2) := ⟨s₁.1, by omega⟩
          rw [Finset.sum_eq_single t₁]
          · have hs20 : ¬ s₂.1 = t₁.1 := by dsimp [t₁]; omega
            simp [t₁, hs20, h21]
          · intro t _ hne; have hnt : s₁.1 ≠ t.1 := fun h ↦ hne (Fin.ext h.symm)
            exact hkill t (by omega)
          · intro hm; exact absurd (Finset.mem_univ t₁) hm
      · have hrhs : (if s₁ = s₂ then (2 : ℝ)
            else if (timeHorizonGraph (T + 1)).Adj s₁ s₂ then -1 else 0) = 0 := by
          simp only [hsame, hadj, ↓reduceIte]
        rw [hrhs]; rw [timeHorizonGraph_adj] at hadj
        have hne_val : s₁.1 ≠ s₂.1 := fun h ↦ hsame (Fin.ext h)
        exact Finset.sum_eq_zero fun t _ ↦ hkill t (by omega)

/-- For every multi-step horizon `1 ≤ T` (`T + 1 ≥ 2` transition intervals), the coupling matrix
of `dynamicStorageDispatchNLP T` achieves exact graph bandwidth `1` on `timeHorizonGraph (T + 1)`.
-/
theorem graphBandwidth_couplingMatrix_dynamicStorageDispatchNLP_eq_one {T : ℕ} (hT : 1 ≤ T) :
    ((dynamicStorageDispatchNLP T).couplingMatrix 0 0 (fun _ ↦ Fin.elim0) (fun _ _ ↦ (1 : ℝ))
      0 Fin.elim0).graphBandwidth (timeHorizonGraph (T + 1))
      (timeHorizonConstraintPartition (dynamicStorageTransitionSlot T))
      (timeHorizonConstraintPartition (dynamicStorageTransitionSlot T)) = 1 := by
  let M := (dynamicStorageDispatchNLP T).couplingMatrix 0 0 (fun _ ↦ Fin.elim0)
    (fun _ _ ↦ (1 : ℝ)) 0 Fin.elim0
  let I := timeHorizonConstraintPartition (dynamicStorageTransitionSlot T)
  have hbw1 : M.HasGraphBandwidth (timeHorizonGraph (T + 1)) I I 1 :=
    (dynamicStorageDispatchNLP T).hasGraphBandwidth_timeHorizon_couplingMatrix_one
      (hasProblemC2Regularity_dynamicStorageDispatchNLP T 0 0)
      (isTimeHorizonCoupled_dynamicStorageDispatchNLP T)
      (fun _ ↦ Fin.elim0) (fun _ _ ↦ (1 : ℝ)) 0 Fin.elim0
  have hnot0 : ¬ M.HasGraphBandwidth (timeHorizonGraph (T + 1)) I I 0 := by
    intro h0
    rw [Matrix.hasGraphBandwidth_iff] at h0
    let s₀ : Fin (T + 1) := ⟨0, by omega⟩
    let s₁ : Fin (T + 1) := ⟨1, by omega⟩
    have hadj : (timeHorizonGraph (T + 1)).Adj s₀ s₁ := Or.inl rfl
    have hed : (0 : ℕ∞) < (timeHorizonGraph (T + 1)).edist s₀ s₁ := by
      rw [SimpleGraph.edist_eq_one_iff_adj.mpr hadj]; decide
    have hzero := h0 s₀ s₁ hed (Sum.inl s₀) rfl (Sum.inl s₁) rfl
    have hne : s₀ ≠ s₁ := fun h ↦ by have hv := congr_arg Fin.val h; dsimp [s₀, s₁] at hv; omega
    have hval : M (Sum.inl s₀) (Sum.inl s₁) = -1 := by
      rw [show M (Sum.inl s₀) (Sum.inl s₁) = _ from
        couplingMatrix_dynamicStorageDispatchNLP_apply T s₀ s₁]
      simp only [hne, hadj, ↓reduceIte]
    rw [hval] at hzero; norm_num at hzero
  set b := M.graphBandwidth (timeHorizonGraph (T + 1)) I I
  have hle1 : b ≤ 1 := Matrix.graphBandwidth_le hbw1
  have hbw_min : M.HasGraphBandwidth (timeHorizonGraph (T + 1)) I I b :=
    Matrix.hasGraphBandwidth_graphBandwidth ⟨1, hbw1⟩
  have hne0 : b ≠ 0 := by intro heq0; rw [heq0] at hbw_min; exact hnot0 hbw_min
  omega

/-- Complete non-vacuity and horizon-independent locality certificate for
`dynamicStorageDispatchNLP T`: for every `T : ℕ`, all regularity, KKT, LICQ, strict
complementarity, local SOSC, and nearest-neighbor time-horizon coupling assumptions hold jointly,
with `graphBandwidth ≤ 1` for all `T : ℕ` and exact `graphBandwidth = 1` whenever `1 ≤ T`. -/
theorem dynamicStorageDispatchNLP_spec (T : ℕ) :
    let P := dynamicStorageDispatchNLP T
    let I := timeHorizonConstraintPartition (dynamicStorageTransitionSlot T)
    P.HasProblemC2Regularity 0 0 ∧
      P.IsGlobalKKT 0 0 (fun _ ↦ Fin.elim0) (fun _ _ ↦ (1 : ℝ)) 0 Fin.elim0 ∧
      P.HasGlobalLICQ 0 0 ∧
      P.HasGlobalStrictComplementarity 0 0 (fun _ _ ↦ (1 : ℝ)) Fin.elim0 ∧
      P.HasLocalSOSC 0 0 (fun _ ↦ Fin.elim0) (fun _ _ ↦ (1 : ℝ)) 0 Fin.elim0 ∧
      P.IsTimeHorizonCoupled (dynamicStorageTransitionSlot T) ∧
      (P.couplingMatrix 0 0 (fun _ ↦ Fin.elim0) (fun _ _ ↦ (1 : ℝ))
        0 Fin.elim0).HasGraphBandwidth (timeHorizonGraph (T + 1)) I I 1 ∧
      (1 ≤ T → (P.couplingMatrix 0 0 (fun _ ↦ Fin.elim0) (fun _ _ ↦ (1 : ℝ))
        0 Fin.elim0).graphBandwidth (timeHorizonGraph (T + 1)) I I = 1) :=
  ⟨hasProblemC2Regularity_dynamicStorageDispatchNLP T 0 0,
    isGlobalKKT_dynamicStorageDispatchNLP T,
    hasGlobalLICQ_dynamicStorageDispatchNLP T,
    hasGlobalStrictComplementarity_dynamicStorageDispatchNLP T,
    hasLocalSOSC_dynamicStorageDispatchNLP T,
    isTimeHorizonCoupled_dynamicStorageDispatchNLP T,
    (dynamicStorageDispatchNLP T).hasGraphBandwidth_timeHorizon_couplingMatrix_one
      (hasProblemC2Regularity_dynamicStorageDispatchNLP T 0 0)
      (isTimeHorizonCoupled_dynamicStorageDispatchNLP T)
      (fun _ ↦ Fin.elim0) (fun _ _ ↦ (1 : ℝ)) 0 Fin.elim0,
    graphBandwidth_couplingMatrix_dynamicStorageDispatchNLP_eq_one⟩

end DynamicStorageDispatchWitness

end Papers.arxiv_2403_01260
