module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Riccardo Bonetto, Hildeberto Jardón Kojakhmetov, "On the Eigenvalues of Graphs with Mixed Algebraic
Structure", arXiv:2408.00487 (staged source dated 2024-08-01), https://arxiv.org/abs/2408.00487v1.
Original paper copyright (c) 2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5,
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2408_00487/README.md. -/

public import Papers.arxiv_2408_00487.ComponentCriteria
public import Papers.arxiv_2408_00487.SignatureMonotonicity
public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import Mathlib.Analysis.Calculus.FDeriv.Pi

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Data.Sym.Sym2

/-!
# Gradient Network Dynamics, ODE Stability, Proposition 5, Remark 3, and Conjecture 1

This module formalizes Section 3 (`\label{sec:applications}`, `sections/dynamics.tex`) of Riccardo
Bonetto and Hildeberto Jardón Kojakhmetov, *On the Eigenvalues of Graphs with Mixed Algebraic
Structure* (`arXiv:2408.00487`), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Edge and total potential & exact gradient derivation**: `diffusiveEdgePotential`,
   `diffusiveEdgePotential_def`, `diffusiveEdgePotential_mk`, `saddleEdgePotential`,
   `saddleEdgePotential_def`, `saddleEdgePotential_mk`, `edgePotential`, `totalPotential`,
   `totalPotential_def`, `sum_edgeFinset_edgePotential_eq_totalPotential`,
   `totalPotential_eq_half_quadratic`, `hasFDerivAt_totalPotential`,
   `neg_fderiv_totalPotential_eq_neg_mixedMatrix_mulVec`, and
   `neg_partial_totalPotential_eq_neg_mixedMatrix_mulVec` (Eqs. `\label{eq:grad}` and
   `\label{eq:eq_exp}`).
2. **Gradient ODE stability bridge**: connecting `M.PosDef` and `M.PosSemidef` to genuine
   autonomous ODE equilibrium stability predicates (`ODE.IsLyapunovStable`,
   `ODE.IsLocallyAsymptoticallyStable`, `ODE.IsGloballyAsymptoticallyStableIn`) for
   $\dot{q} = -M q$ via quadratic Lyapunov decay (`ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul`)
   and unstable eigenmode trajectories.
3. **Proposition 5 & Remark 3**:
   `prop_two_comp_complete_not_asymptotically_stable`, `prop_two_comp_complete_unstable` (with
   symmetric completeness hypothesis `c₁ ∨ c₂` and sharp bridge count `s > 0`),
   `prop_two_comp_noncomplete_stable`, and `remark_multi_comp_gradient_stability` (generalizing to
   arbitrarily many connected components via Corollary 1).
4. **Conjecture 1 & transition bounds**:
   `MonotoneSignatureConjecture`, `GeneralMonotoneSignatureConjecture` (stated as `Prop` predicates
   and discharged unconditionally via `SignatureMonotonicity`),
   `conditional_signature_transitions_bound`, `conditional_signature_transitions_min_bound`, and
   `signature_bound_comparison`.

## Source correspondence

- `arXiv:2408.00487`, Section 3 (`\label{sec:applications}`, `sections/dynamics.tex`):
  - Eqs. (5), (21)–(25), `\label{eq:eq_exp}`: `diffusiveEdgePotential`,
    `saddleEdgePotential`, `edgePotential`, `totalPotential`,
    `sum_edgeFinset_edgePotential_eq_totalPotential`, `totalPotential_eq_half_quadratic`,
    `neg_fderiv_totalPotential_eq_neg_mixedMatrix_mulVec`,
    `neg_partial_totalPotential_eq_neg_mixedMatrix_mulVec`.
  - Proposition 5: `prop_two_comp_complete_not_asymptotically_stable`,
    `prop_two_comp_complete_unstable`, `prop_two_comp_noncomplete_stable`.
  - Remark 3 (`dynamics.tex:46-48`): `remark_multi_comp_gradient_stability`.
  - Conjecture 1: `MonotoneSignatureConjecture`,
    `GeneralMonotoneSignatureConjecture`, `monotoneSignatureConjecture_holds`,
    `generalMonotoneSignatureConjecture_holds`.
  - Conditional bound (Eq. `\label{eq:upp_after}`) & comparison:
    `conditional_signature_transitions_bound`, `conditional_signature_transitions_min_bound`,
    `signature_bound_comparison`.

## Formalization Notes

In `sections/dynamics.tex`, Proposition 5 Bullet 1 states without requiring an inter-component
edge $s = \#\mathcal{E}_{\mathcal{H}}^{(\mathcal{G}_1, \mathcal{G}_2)} > 0$ that when
$\mathcal{G}_1$ or $\mathcal{G}_2$ is complete and $\mathcal{E}_{\mathcal{H}} \neq \emptyset$,
$\dot{q} = -\nabla_q V_{\mathcal{F}}$ is unstable for small $\epsilon > 0$; when $s = 0$,
$M(\epsilon)$ can remain positive semidefinite so the origin is Lyapunov stable
(`ODE.IsLyapunovStable`) while failing asymptotic stability (see `Witnesses.lean`).
Thus failure of asymptotic stability holds unconditionally
(`prop_two_comp_complete_not_asymptotically_stable`), while strict Lyapunov instability holds
whenever `0 < interComponentEdges G H c₁ c₂` (`prop_two_comp_complete_unstable`).
-/

public section

open scoped Matrix Topology

namespace Papers.arxiv_2408_00487

open Finset Matrix SimpleGraph Filter

section PotentialAndGradient

/-- Diffusive edge potential $\frac{1}{2}(q_i - q_j)^2$ on an unordered edge $\{i, j\}$
(`dynamics.tex:23`). -/
noncomputable def diffusiveEdgePotential {V : Type*} (q : V → ℝ) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun i j ↦ (1 / 2 : ℝ) * (q i - q j) ^ 2, fun i j ↦ by ring⟩

/-- Unfolding identity for `diffusiveEdgePotential`. -/
theorem diffusiveEdgePotential_def {V : Type*} (q : V → ℝ) :
    diffusiveEdgePotential q =
      Sym2.lift ⟨fun i j ↦ (1 / 2 : ℝ) * (q i - q j) ^ 2, fun i j ↦ by ring⟩ := by
  rfl

/-- Evaluation of `diffusiveEdgePotential` on `s(i, j)`. -/
@[simp, grind =]
theorem diffusiveEdgePotential_mk {V : Type*} (q : V → ℝ) (i j : V) :
    diffusiveEdgePotential q s(i, j) = (1 / 2 : ℝ) * (q i - q j) ^ 2 := by
  rw [diffusiveEdgePotential_def, Sym2.lift_mk]

/-- Saddle edge potential $\epsilon q_i q_j$ on an unordered edge $\{i, j\}$
(`dynamics.tex:24`). -/
noncomputable def saddleEdgePotential {V : Type*} (ε : ℝ) (q : V → ℝ) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun i j ↦ ε * (q i * q j), fun i j ↦ by ring⟩

/-- Unfolding identity for `saddleEdgePotential`. -/
theorem saddleEdgePotential_def {V : Type*} (ε : ℝ) (q : V → ℝ) :
    saddleEdgePotential ε q = Sym2.lift ⟨fun i j ↦ ε * (q i * q j), fun i j ↦ by ring⟩ := by
  rfl

/-- Evaluation of `saddleEdgePotential` on `s(i, j)`. -/
@[simp, grind =]
theorem saddleEdgePotential_mk {V : Type*} (ε : ℝ) (q : V → ℝ) (i j : V) :
    saddleEdgePotential ε q s(i, j) = ε * (q i * q j) := by
  rw [saddleEdgePotential_def, Sym2.lift_mk]

/-- Piecewise edge potential $V(q_i, q_j)$ equal to $\frac{1}{2}(q_i - q_j)^2$ on edges of `G`
and $\epsilon q_i q_j$ on edges of `H` not in `G` (`dynamics.tex:21-25`). -/
noncomputable def edgePotential {V : Type*} (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (ε : ℝ) (q : V → ℝ) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun i j ↦
    if G.Adj i j then (1 / 2 : ℝ) * (q i - q j) ^ 2
    else if H.Adj i j then ε * (q i * q j)
    else 0,
    fun i j ↦ by simp only [G.adj_comm j i, H.adj_comm j i]; split_ifs <;> ring⟩

/-- Unfolding identity for `edgePotential`. -/
theorem edgePotential_def {V : Type*} (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (ε : ℝ) (q : V → ℝ) :
    edgePotential G H ε q = Sym2.lift ⟨fun i j ↦
      if G.Adj i j then (1 / 2 : ℝ) * (q i - q j) ^ 2
      else if H.Adj i j then ε * (q i * q j)
      else 0,
      fun i j ↦ by simp only [G.adj_comm j i, H.adj_comm j i]; split_ifs <;> ring⟩ := by
  rfl

/-- Evaluation of `edgePotential` on `s(i, j)`. -/
@[simp, grind =]
theorem edgePotential_mk {V : Type*} (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (ε : ℝ) (q : V → ℝ) (i j : V) :
    edgePotential G H ε q s(i, j) =
      if G.Adj i j then (1 / 2 : ℝ) * (q i - q j) ^ 2
      else if H.Adj i j then ε * (q i * q j)
      else 0 := by
  rw [edgePotential_def, Sym2.lift_mk]

/-- On an edge of `G`, `edgePotential` reduces to the diffusive potential. -/
theorem edgePotential_of_adj_left {V : Type*} {G H : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (ε : ℝ) (q : V → ℝ) {i j : V} (hG : G.Adj i j) :
    edgePotential G H ε q s(i, j) = (1 / 2 : ℝ) * (q i - q j) ^ 2 := by
  simp [hG]

/-- On an edge of `H` when `G` and `H` are edge-disjoint, `edgePotential` reduces to the saddle
potential. -/
theorem edgePotential_of_adj_right_of_disjoint {V : Type*} {G H : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (hdisj : Disjoint G H) (ε : ℝ) (q : V → ℝ)
    {i j : V} (hH : H.Adj i j) :
    edgePotential G H ε q s(i, j) = ε * (q i * q j) := by
  have hnG : ¬G.Adj i j := fun hG ↦ by
    have hbot : (G ⊓ H).Adj i j := ⟨hG, hH⟩
    rw [disjoint_iff.mp hdisj] at hbot
    exact hbot
  simp [hnG, hH]

variable {V : Type*} [Fintype V]

private lemma two_mul_sum_edgeFinset
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (g : V → V → ℝ) (hsym : ∀ i j, g i j = g j i) :
    2 * (∑ e ∈ G.edgeFinset, Sym2.lift ⟨g, hsym⟩ e) =
      ∑ i : V, ∑ j : V, if G.Adj i j then g i j else 0 := by
  classical
  let S : Finset (V × V) :=
    (Finset.univ ×ˢ Finset.univ).filter fun p : V × V ↦ G.Adj p.1 p.2
  have hmaps : ∀ p ∈ S, s(p.1, p.2) ∈ G.edgeFinset := by
    intro p hp
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
    exact SimpleGraph.mem_edgeFinset.mpr hp
  have hfib := Finset.sum_fiberwise_of_maps_to (s := S) (t := G.edgeFinset)
    (g := fun p : V × V ↦ s(p.1, p.2)) (f := fun p : V × V ↦ g p.1 p.2) hmaps
  have hS_eq : (∑ p ∈ S, g p.1 p.2) =
      ∑ i : V, ∑ j : V, if G.Adj i j then g i j else 0 := by
    rw [Finset.sum_filter, Finset.sum_product]
  rw [← hS_eq, ← hfib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  induction e using Sym2.ind with
  | _ u v =>
    have hadj : G.Adj u v := SimpleGraph.mem_edgeFinset.mp he
    have huv : u ≠ v := G.ne_of_adj hadj
    have hfilt : (S.filter fun p : V × V ↦ s(p.1, p.2) = s(u, v)) = {(u, v), (v, u)} := by
      ext ⟨a, b⟩
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
        Sym2.eq_iff, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨hadj, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨hadj.symm, Or.inr ⟨rfl, rfl⟩⟩
    have hpair_ne : (u, v) ≠ (v, u) := fun h ↦ huv (Prod.mk.inj h).1
    rw [hfilt, Finset.sum_pair hpair_ne, Sym2.lift_mk, hsym v u]
    ring

private lemma sum_saddleEdgePotential_eq
    (H : SimpleGraph V) [DecidableRel H.Adj] (ε : ℝ) (q : V → ℝ) :
    ∑ e ∈ H.edgeFinset, saddleEdgePotential ε q e =
      (1 / 2 : ℝ) * (ε * (q ⬝ᵥ (H.adjMatrix ℝ *ᵥ q))) := by
  have hdouble := two_mul_sum_edgeFinset H
    (fun i j ↦ ε * (q i * q j)) (fun i j ↦ by ring)
  have hquad :
      (∑ i : V, ∑ j : V, if H.Adj i j then ε * (q i * q j) else 0) =
        ε * (q ⬝ᵥ (H.adjMatrix ℝ *ᵥ q)) := by
    simp only [dotProduct, Matrix.mulVec, SimpleGraph.adjMatrix, Matrix.of_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> ring
  rw [saddleEdgePotential_def]
  linarith

/-- Total edge potential $V_{\mathcal{F}}(q) = \sum_{\{i,j\}\in\mathcal{E}_{\mathcal{G}}}
\frac{1}{2}(q_i - q_j)^2 + \sum_{\{i,j\}\in\mathcal{E}_{\mathcal{H}}} \epsilon q_i q_j$
(`dynamics.tex:5,21-25`). -/
noncomputable def totalPotential
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (ε : ℝ) (q : V → ℝ) : ℝ :=
  ∑ e ∈ G.edgeFinset, diffusiveEdgePotential q e +
    ∑ e ∈ H.edgeFinset, saddleEdgePotential ε q e

/-- Unfolding identity for `totalPotential`. -/
theorem totalPotential_def
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (ε : ℝ) (q : V → ℝ) :
    totalPotential G H ε q =
      ∑ e ∈ G.edgeFinset, diffusiveEdgePotential q e +
        ∑ e ∈ H.edgeFinset, saddleEdgePotential ε q e := by
  rfl

variable [DecidableEq V]

/-- When `G` and `H` are edge-disjoint, summing the piecewise `edgePotential` over the edges of
`G ⊔ H` equals `totalPotential G H ε q` (`dynamics.tex:5,21-25`). -/
theorem sum_edgeFinset_edgePotential_eq_totalPotential
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hdisj : Disjoint G H) (ε : ℝ) (q : V → ℝ) :
    ∑ e ∈ (G ⊔ H).edgeFinset, edgePotential G H ε q e = totalPotential G H ε q := by
  have hedg : (G ⊔ H).edgeFinset = G.edgeFinset ∪ H.edgeFinset := by
    ext e
    induction e using Sym2.ind with
    | _ u v => simp [SimpleGraph.mem_edgeFinset]
  have hdisjE : Disjoint G.edgeFinset H.edgeFinset := by
    rw [Finset.disjoint_left]
    intro e heG heH
    induction e using Sym2.ind with
    | _ u v =>
      have hbot : (G ⊓ H).Adj u v :=
        ⟨SimpleGraph.mem_edgeFinset.mp heG, SimpleGraph.mem_edgeFinset.mp heH⟩
      rw [disjoint_iff.mp hdisj] at hbot
      exact hbot
  have h1 : ∑ e ∈ G.edgeFinset, edgePotential G H ε q e =
      ∑ e ∈ G.edgeFinset, diffusiveEdgePotential q e := by
    refine Finset.sum_congr rfl fun e he ↦ ?_
    induction e using Sym2.ind with
    | _ u v =>
      have hG : G.Adj u v := SimpleGraph.mem_edgeFinset.mp he
      simp [edgePotential_mk, diffusiveEdgePotential_mk, hG]
  have h2 : ∑ e ∈ H.edgeFinset, edgePotential G H ε q e =
      ∑ e ∈ H.edgeFinset, saddleEdgePotential ε q e := by
    refine Finset.sum_congr rfl fun e he ↦ ?_
    induction e using Sym2.ind with
    | _ u v =>
      have hH : H.Adj u v := SimpleGraph.mem_edgeFinset.mp he
      rw [edgePotential_of_adj_right_of_disjoint hdisj ε q hH, saddleEdgePotential_mk]
  rw [hedg, Finset.sum_union hdisjE, h1, h2, totalPotential_def]

private lemma sum_diffusiveEdgePotential_eq
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : V → ℝ) :
    ∑ e ∈ G.edgeFinset, diffusiveEdgePotential q e =
      (1 / 2 : ℝ) * (q ⬝ᵥ (G.lapMatrix ℝ *ᵥ q)) := by
  have hdouble := two_mul_sum_edgeFinset G
    (fun i j ↦ (1 / 2 : ℝ) * (q i - q j) ^ 2) (fun i j ↦ by ring)
  have hquad :
      (∑ i : V, ∑ j : V, if G.Adj i j then (1 / 2 : ℝ) * (q i - q j) ^ 2 else 0) =
        q ⬝ᵥ (G.lapMatrix ℝ *ᵥ q) := by
    have hsplit :
        (∑ i : V, ∑ j : V, if G.Adj i j then (1 / 2 : ℝ) * (q i - q j) ^ 2 else 0) =
          (1 / 2 : ℝ) * (∑ i : V, ∑ j : V, if G.Adj i j then q i ^ 2 else 0) +
          (1 / 2 : ℝ) * (∑ i : V, ∑ j : V, if G.Adj i j then q j ^ 2 else 0) -
          (∑ i : V, ∑ j : V, if G.Adj i j then q i * q j else 0) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> ring
    have hdeg1 : (∑ i : V, ∑ j : V, if G.Adj i j then q i ^ 2 else 0) =
        ∑ i : V, (G.degree i : ℝ) * q i ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Finset.sum_ite, SimpleGraph.degree, SimpleGraph.neighborFinset, mul_comm]
    have hdeg2 : (∑ i : V, ∑ j : V, if G.Adj i j then q j ^ 2 else 0) =
        ∑ j : V, (G.degree j : ℝ) * q j ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hsym : (Finset.univ.filter fun i : V ↦ G.Adj i j) =
          Finset.univ.filter fun i : V ↦ G.Adj j i := by
        ext i; simp [G.adj_comm]
      simp [Finset.sum_ite, hsym, SimpleGraph.degree, SimpleGraph.neighborFinset, mul_comm]
    rw [hsplit, hdeg1, hdeg2]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
      dotProduct, Matrix.mulVec, SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
      SimpleGraph.adjMatrix, Matrix.sub_apply, Matrix.diagonal_apply, Matrix.of_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hdiag : (∑ j : V, q i * ((if i = j then (G.degree i : ℝ) else 0) * q j)) =
        (G.degree i : ℝ) * q i ^ 2 := by
      rw [Finset.sum_eq_single i]
      · simp; ring
      · intro j _ hji; simp [Ne.symm hji]
      · intro hmem; exact (hmem (Finset.mem_univ i)).elim
    simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, hdiag]
    have hhalf : (1 / 2 : ℝ) * ((G.degree i : ℝ) * q i ^ 2) +
        (1 / 2 : ℝ) * ((G.degree i : ℝ) * q i ^ 2) = (G.degree i : ℝ) * q i ^ 2 := by ring
    rw [hhalf]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> ring
  rw [diffusiveEdgePotential_def]
  linarith

/-- Quadratic form identity for the total potential (`dynamics.tex:29-31`):
`totalPotential G H ε q = (1 / 2) * (q ⬝ᵥ (mixedMatrix G H ε *ᵥ q))`. -/
theorem totalPotential_eq_half_quadratic
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (ε : ℝ) (q : V → ℝ) :
    totalPotential G H ε q = (1 / 2 : ℝ) * (q ⬝ᵥ (mixedMatrix G H ε *ᵥ q)) := by
  rw [totalPotential, sum_diffusiveEdgePotential_eq, sum_saddleEdgePotential_eq,
    mixedMatrix_def, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec,
    dotProduct_smul, smul_eq_mul]
  ring

/-- Fréchet derivative of `totalPotential G H ε` at `q : V → ℝ`:
$D V_{\mathcal{F}}(q)(v) = (M(\epsilon) q) \cdot v$. -/
theorem hasFDerivAt_totalPotential
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (ε : ℝ) (q : V → ℝ) :
    HasFDerivAt (totalPotential G H ε)
      (∑ i : V, ∑ j : V, (mixedMatrix G H ε i j * q j) •
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i)) q := by
  have hfn : totalPotential G H ε =
      fun x : V → ℝ ↦ (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, mixedMatrix G H ε i j * (x i * x j) := by
    ext x
    rw [totalPotential_eq_half_quadratic]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hfn]
  have hterm : ∀ i j : V,
      HasFDerivAt (fun x : V → ℝ ↦ mixedMatrix G H ε i j * (x i * x j))
        (mixedMatrix G H ε i j •
          (q i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) j +
            q j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i)) q := by
    intro i j
    have hi := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i).hasFDerivAt (x := q)
    have hj := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) j).hasFDerivAt (x := q)
    exact (hi.mul hj).const_mul (mixedMatrix G H ε i j)
  have hsum : HasFDerivAt
      (fun x : V → ℝ ↦ (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, mixedMatrix G H ε i j * (x i * x j))
      ((1 / 2 : ℝ) • ∑ i : V, ∑ j : V, mixedMatrix G H ε i j •
        (q i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) j +
          q j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i)) q := by
    refine HasFDerivAt.const_mul ?_ (1 / 2 : ℝ)
    convert (HasFDerivAt.sum fun i _ ↦ HasFDerivAt.sum fun j _ ↦ hterm i j) using 1
    ext x
    simp
  convert hsum using 1
  ext v
  simp only [FunLike.coe_sum, FunLike.coe_smul, add_apply,
    ContinuousLinearMap.proj_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_add]
  have hsym : (∑ i : V, ∑ j : V, mixedMatrix G H ε i j * (q i * v j)) =
      ∑ i : V, ∑ j : V, mixedMatrix G H ε i j * (q j * v i) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hm : mixedMatrix G H ε j i = mixedMatrix G H ε i j :=
      congr_fun (congr_fun (isSymm_mixedMatrix G H ε).eq i) j
    rw [hm]
  simp only [Finset.sum_add_distrib, hsym]
  ring

/-- Gradient vector field directional identity (Eqs. `\label{eq:grad}` & `\label{eq:eq_exp}`,
`dynamics.tex:9,30`):
$-\nabla_q V_{\mathcal{F}}(q) \cdot v = (-M(\epsilon) q) \cdot v$. -/
theorem neg_fderiv_totalPotential_eq_neg_mixedMatrix_mulVec
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (ε : ℝ) (q v : V → ℝ) :
    -(fderiv ℝ (totalPotential G H ε) q v) = (-(mixedMatrix G H ε *ᵥ q)) ⬝ᵥ v := by
  rw [(hasFDerivAt_totalPotential G H ε q).fderiv]
  simp only [FunLike.coe_sum, FunLike.coe_smul, ContinuousLinearMap.proj_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, dotProduct, Pi.neg_apply, Matrix.mulVec,
    neg_mul, Finset.sum_neg_distrib]
  refine congrArg Neg.neg ?_
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_mul]

/-- Componentwise gradient identity (`\label{eq:grad}`,
`dynamics.tex:9,30`):
$-\frac{\partial V_{\mathcal{F}}}{\partial q_i}(q) = -(M(\epsilon) q)_i$. -/
theorem neg_partial_totalPotential_eq_neg_mixedMatrix_mulVec
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (ε : ℝ) (q : V → ℝ) (i : V) :
    -(fderiv ℝ (totalPotential G H ε) q (Pi.single i 1)) =
      (-(mixedMatrix G H ε *ᵥ q)) i := by
  rw [neg_fderiv_totalPotential_eq_neg_mixedMatrix_mulVec]
  simp [dotProduct_single]

end PotentialAndGradient

section ODEStabilityBridge

/-- Spectral asymptotic stability of the gradient ODE $\dot{q} = -M q$: all eigenvalues of $M$ are
strictly positive (`M.PosDef`). -/
def IsGradientAsymptoticallyStable {V : Type*} (M : Matrix V V ℝ) : Prop :=
  M.PosDef

/-- Unfolding characterization of `IsGradientAsymptoticallyStable`. -/
@[simp, grind =]
theorem isGradientAsymptoticallyStable_iff {V : Type*} (M : Matrix V V ℝ) :
    IsGradientAsymptoticallyStable M ↔ M.PosDef :=
  Iff.rfl

/-- Spectral instability of the gradient ODE $\dot{q} = -M q$: $M$ has at least one strictly
negative eigenvalue (equivalently $-M$ has a strictly positive eigenvalue). -/
def IsGradientUnstable {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : M.IsHermitian) : Prop :=
  ∃ i : V, hM.eigenvalues i < 0

/-- Unfolding characterization of `IsGradientUnstable`. -/
@[simp, grind =]
theorem isGradientUnstable_iff {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : M.IsHermitian) :
    IsGradientUnstable hM ↔ ∃ i : V, hM.eigenvalues i < 0 :=
  Iff.rfl

private lemma norm_sq_le_dotProduct {V : Type*} [Fintype V] (q : V → ℝ) :
    ‖q‖ ^ 2 ≤ q ⬝ᵥ q := by
  have hnn : 0 ≤ q ⬝ᵥ q := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (q i)
  have hle : ‖q‖ ≤ Real.sqrt (q ⬝ᵥ q) := by
    rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro i
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_le_sqrt ?_
    simpa only [dotProduct, sq] using
      Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (q j)) (Finset.mem_univ i)
  have hsq := sq_le_sq' (by linarith [norm_nonneg q, Real.sqrt_nonneg (q ⬝ᵥ q)]) hle
  rwa [Real.sq_sqrt hnn] at hsq

private lemma dotProduct_le_card_mul_norm_sq {V : Type*} [Fintype V] (q : V → ℝ) :
    q ⬝ᵥ q ≤ (Fintype.card V : ℝ) * ‖q‖ ^ 2 := by
  calc
    q ⬝ᵥ q = ∑ i : V, q i ^ 2 := by simp only [dotProduct, sq]
    _ ≤ ∑ _i : V, ‖q‖ ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [← sq_abs (q i), ← Real.norm_eq_abs]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm q i) 2
    _ = (Fintype.card V : ℝ) * ‖q‖ ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]

private lemma hasDerivWithinAt_dotProduct_self_of_neg_mulVec {V : Type*} [Fintype V]
    {M : Matrix V V ℝ} {q : ℝ → V → ℝ} {t : ℝ}
    (hq : HasDerivWithinAt q (-(M *ᵥ q t)) (Set.Ici t) t) :
    HasDerivWithinAt (fun s ↦ q s ⬝ᵥ q s) (-2 * (q t ⬝ᵥ (M *ᵥ q t))) (Set.Ici t) t := by
  have hcoord : ∀ i : V,
      HasDerivWithinAt (fun s ↦ q s i * q s i)
        (-(M *ᵥ q t) i * q t i + q t i * -(M *ᵥ q t) i) (Set.Ici t) t := fun i ↦ by
    have hi : HasDerivWithinAt (fun s ↦ q s i) (-(M *ᵥ q t) i) (Set.Ici t) t :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i).hasFDerivAt.comp_hasDerivWithinAt
        t hq
    exact hi.mul hi
  exact (HasDerivWithinAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ hcoord i).congr_deriv (by
    simp only [dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring)

private lemma continuousOn_dotProduct_self {V : Type*} [Fintype V]
    {q : ℝ → V → ℝ} {s : Set ℝ} (hq : ContinuousOn q s) :
    ContinuousOn (fun r ↦ q r ⬝ᵥ q r) s :=
  (show Continuous fun x : V → ℝ ↦ x ⬝ᵥ x by simp only [dotProduct]; fun_prop).comp_continuousOn
    hq

/-- Positive semidefiniteness of `M` implies `ODE.IsLyapunovStable` at `0` for the linear gradient
system $\dot{q} = -M q$. -/
theorem isLyapunovStable_neg_mulVec_of_posSemidef {V : Type*} [Fintype V]
    {M : Matrix V V ℝ} (hM : M.PosSemidef) :
    ODE.IsLyapunovStable (fun q : V → ℝ ↦ -(M *ᵥ q)) 0 := by
  refine ⟨by simp, fun ε hε ↦ ?_⟩
  let C : ℝ := Real.sqrt (Fintype.card V : ℝ) + 1
  have hC : 0 < C := by positivity
  refine ⟨ε / C, div_pos hε hC, fun T hT q hq hinit t ht ↦ ?_⟩
  have hdec := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc
    (V := fun s ↦ q s ⬝ᵥ q s) (V' := fun s ↦ -2 * (q s ⬝ᵥ (M *ᵥ q s)))
    (a := 0) (b := T) (lam := 0)
    (continuousOn_dotProduct_self hq.continuousOn)
    (fun s hs ↦ hasDerivWithinAt_dotProduct_self_of_neg_mulVec (hq.hasDerivWithinAt_Ici hs))
    (fun s _ ↦ by
      have hnn : 0 ≤ q s ⬝ᵥ (M *ᵥ q s) := by
        simpa [star_trivial] using hM.dotProduct_mulVec_nonneg (q s)
      linarith)
    ht
  simp only [zero_mul, neg_zero, Real.exp_zero, mul_one] at hdec
  have hnorm_sq : ‖q t‖ ^ 2 ≤ (Fintype.card V : ℝ) * ‖q 0‖ ^ 2 :=
    (norm_sq_le_dotProduct (q t)).trans (hdec.trans (dotProduct_le_card_mul_norm_sq (q 0)))
  rw [sub_zero] at hinit ⊢
  have hsqrt : ‖q t‖ ≤ Real.sqrt (Fintype.card V : ℝ) * ‖q 0‖ := by
    refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) ?_
    calc ‖q t‖ ^ 2 ≤ (Fintype.card V : ℝ) * ‖q 0‖ ^ 2 := hnorm_sq
      _ = (Real.sqrt (Fintype.card V : ℝ) * ‖q 0‖) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  calc ‖q t‖ ≤ Real.sqrt (Fintype.card V : ℝ) * ‖q 0‖ := hsqrt
    _ < C * (ε / C) := by
        have hlt : Real.sqrt (Fintype.card V : ℝ) * ‖q 0‖ ≤ C * ‖q 0‖ :=
          mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (norm_nonneg _)
        exact hlt.trans_lt (mul_lt_mul_of_pos_left hinit hC)
    _ = ε := mul_div_cancel₀ ε hC.ne'

/-- Positive definiteness of `M` implies `ODE.IsGloballyAsymptoticallyStableIn` in `Set.univ`
at `0` for $\dot{q} = -M q$. -/
theorem isGloballyAsymptoticallyStableIn_neg_mulVec_of_posDef {V : Type*} [Fintype V]
    {M : Matrix V V ℝ} (hM : M.PosDef) :
    ODE.IsGloballyAsymptoticallyStableIn (fun q : V → ℝ ↦ -(M *ᵥ q)) Set.univ 0 := by
  classical
  refine ⟨Set.mem_univ 0, isLyapunovStable_neg_mulVec_of_posSemidef hM.posSemidef,
    fun q hq _ ↦ ?_⟩
  by_cases hempty : IsEmpty V
  · have hq0 : q = 0 := funext fun _ ↦ funext fun v ↦ (hempty.false v).elim
    simp [hq0]
  · rw [not_isEmpty_iff] at hempty
    let hMh := hM.isHermitian
    let lamMin : ℝ := Finset.univ.inf' Finset.univ_nonempty hMh.eigenvalues
    have hlam : 0 < lamMin :=
      (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hM.eigenvalues_pos i
    have hquad_low : ∀ x : V → ℝ, lamMin * (x ⬝ᵥ x) ≤ x ⬝ᵥ (M *ᵥ x) := fun x ↦ by
      rw [dotProduct_self_eq_sum_eigenCoords hMh x, quadraticForm_eq_sum_eigenvalues hMh x,
        Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ i)) (sq_nonneg _)
    have hlim_exp : Tendsto (fun t : ℝ ↦ (q 0 ⬝ᵥ q 0) * Real.exp (-(2 * lamMin) * t))
        atTop (𝓝 0) := by
      have h2lam : 0 < 2 * lamMin := by positivity
      have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-(2 * lamMin) * t)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, id_eq, neg_mul] using
          Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop h2lam)
      simpa only [mul_zero] using (tendsto_const_nhds (x := q 0 ⬝ᵥ q 0)).mul hexp
    have hlim_sq : Tendsto (fun t : ℝ ↦ ‖q t‖ ^ 2) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_exp
        (Eventually.of_forall fun _ ↦ sq_nonneg _) ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      have hdec := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul
        (V := fun s ↦ q s ⬝ᵥ q s) (V' := fun s ↦ -2 * (q s ⬝ᵥ (M *ᵥ q s)))
        (a := 0) (lam := 2 * lamMin)
        (continuousOn_dotProduct_self hq.continuousOn)
        (fun s hs ↦ hasDerivWithinAt_dotProduct_self_of_neg_mulVec (hq.hasDerivWithinAt_Ici hs))
        (fun s _ ↦ by linarith [hquad_low (q s)]) ht
      rw [sub_zero] at hdec
      exact (norm_sq_le_dotProduct (q t)).trans hdec
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa only [sub_zero, Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hlim_sq

/-- Positive definiteness of `M` implies `ODE.IsLocallyAsymptoticallyStable` at `0` for
$\dot{q} = -M q$. -/
theorem isLocallyAsymptoticallyStable_neg_mulVec_of_posDef {V : Type*} [Fintype V]
    {M : Matrix V V ℝ} (hM : M.PosDef) :
    ODE.IsLocallyAsymptoticallyStable (fun q : V → ℝ ↦ -(M *ᵥ q)) 0 :=
  (isGloballyAsymptoticallyStableIn_neg_mulVec_of_posDef hM).isLocallyAsymptoticallyStable
    Filter.univ_mem

private lemma eigenvector_ray_isGlobalForwardODESol {V : Type*} [Fintype V]
    {M : Matrix V V ℝ} (hM : M.IsHermitian) [DecidableEq V] (i : V) (c : ℝ) :
    let v : V → ℝ := ⇑(hM.eigenvectorBasis i)
    let lam : ℝ := hM.eigenvalues i
    let q : ℝ → V → ℝ := fun t ↦ (Real.exp (-lam * t) * c) • v
    ODE.IsGlobalForwardODESol (fun x : V → ℝ ↦ -(M *ᵥ x)) Set.univ (c • v) q ∧
      0 < ‖v‖ := by
  intro v lam q
  have hv_norm : v ⬝ᵥ v = 1 := by
    have hUU : (hM.eigenvectorUnitary : Matrix V V ℝ)ᵀ *
        (hM.eigenvectorUnitary : Matrix V V ℝ) = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hM.eigenvectorUnitary
    have hii := congr_fun (congr_fun hUU i) i
    simpa [v, Matrix.mul_apply, dotProduct] using hii
  have hv_ne : v ≠ 0 := fun h ↦ by simp [h] at hv_norm
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  refine ⟨⟨by simp [q], fun _ _ ↦ Set.mem_univ _, fun t _ ↦ ?_⟩, hv_pos⟩
  have hsc : HasDerivAt (fun s : ℝ ↦ Real.exp (-lam * s) * c)
      ((-lam * Real.exp (-lam * t)) * c) t := by
    simpa [mul_comm] using (((hasDerivAt_id' t).const_mul (-lam)).exp).mul_const c
  have hq : HasDerivAt q (((-lam * Real.exp (-lam * t)) * c) • v) t := hsc.smul_const v
  have hrhs : -(M *ᵥ q t) = ((-lam * Real.exp (-lam * t)) * c) • v := by
    calc -(M *ᵥ ((Real.exp (-lam * t) * c) • v))
        = -((Real.exp (-lam * t) * c) • (M *ᵥ v)) := by rw [Matrix.mulVec_smul]
      _ = -((Real.exp (-lam * t) * c) • (lam • v)) := by
            rw [hM.mulVec_eigenvectorBasis i]
      _ = ((-lam * Real.exp (-lam * t)) * c) • v := by
            rw [smul_smul, ← neg_smul]; congr 1; ring
  dsimp only
  rw [hrhs]
  exact hq.hasDerivWithinAt

/-- Any nonpositive eigenvalue of Hermitian `M` yields an invariant or growing eigenmode ray
violating `ODE.IsLocallyAsymptoticallyStable` at `0` for $\dot{q} = -M q$. -/
theorem not_isLocallyAsymptoticallyStable_neg_mulVec_of_eigenvalues_nonpos
    {V : Type*} [Fintype V] [DecidableEq V] {M : Matrix V V ℝ} (hM : M.IsHermitian)
    {i : V} (hi : hM.eigenvalues i ≤ 0) :
    ¬ODE.IsLocallyAsymptoticallyStable (fun q : V → ℝ ↦ -(M *ᵥ q)) 0 := by
  rintro ⟨_, δ, hδ, hattr⟩
  let v : V → ℝ := ⇑(hM.eigenvectorBasis i)
  let lam : ℝ := hM.eigenvalues i
  let q : ℝ → V → ℝ := fun t ↦ (Real.exp (-lam * t) * (δ / (2 * ‖v‖))) • v
  obtain ⟨hq_sol, hv_pos⟩ := eigenvector_ray_isGlobalForwardODESol hM i (δ / (2 * ‖v‖))
  have hvn : ‖v‖ ≠ 0 := hv_pos.ne'
  have hc_pos : 0 < δ / (2 * ‖v‖) := div_pos hδ (by positivity)
  have hq0_norm : ‖q 0 - 0‖ < δ := by
    rw [sub_zero]
    simp only [q, mul_zero, Real.exp_zero, one_mul, norm_smul, Real.norm_of_nonneg hc_pos.le]
    have hval : δ / (2 * ‖v‖) * ‖v‖ = δ / 2 := by field_simp [hvn]
    linarith
  have htend := hattr q (by simpa [q] using hq_sol) hq0_norm
  have hnorm_tend : Tendsto (fun t ↦ ‖q t‖) atTop (𝓝 0) := by
    simpa only [sub_zero] using tendsto_iff_norm_sub_tendsto_zero.mp htend
  have hge : ∀ t ≥ 0, δ / 2 ≤ ‖q t‖ := fun t ht ↦ by
    have hexp : 1 ≤ Real.exp (-lam * t) := Real.one_le_exp (mul_nonneg (neg_nonneg.mpr hi) ht)
    have hcoeff : 0 ≤ Real.exp (-lam * t) * (δ / (2 * ‖v‖)) := by positivity
    rw [norm_smul, Real.norm_of_nonneg hcoeff,
      show Real.exp (-lam * t) * (δ / (2 * ‖v‖)) * ‖v‖ = Real.exp (-lam * t) * (δ / 2) by
        field_simp [hvn]]
    nlinarith
  have hlim_ge : δ / 2 ≤ 0 :=
    ge_of_tendsto hnorm_tend
      (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact hge t ht)
  linarith

/-- Any strictly negative eigenvalue of Hermitian `M` yields an exponentially growing eigenmode ray
violating `ODE.IsLyapunovStable` at `0` for $\dot{q} = -M q$. -/
theorem not_isLyapunovStable_neg_mulVec_of_eigenvalues_neg
    {V : Type*} [Fintype V] [DecidableEq V] {M : Matrix V V ℝ} (hM : M.IsHermitian)
    {i : V} (hi : hM.eigenvalues i < 0) :
    ¬ODE.IsLyapunovStable (fun q : V → ℝ ↦ -(M *ᵥ q)) 0 := by
  intro hstab
  obtain ⟨δ, hδ, hδ_stab⟩ := hstab.2 1 zero_lt_one
  let v : V → ℝ := ⇑(hM.eigenvectorBasis i)
  let lam : ℝ := hM.eigenvalues i
  let μ : ℝ := -lam
  have hμ : 0 < μ := neg_pos.mpr hi
  obtain ⟨hq_sol, hv_pos⟩ := eigenvector_ray_isGlobalForwardODESol hM i (δ / (2 * ‖v‖))
  have hvn : ‖v‖ ≠ 0 := hv_pos.ne'
  let c : ℝ := δ / (2 * ‖v‖)
  let q : ℝ → V → ℝ := fun t ↦ (Real.exp (-lam * t) * c) • v
  have hc_pos : 0 < c := div_pos hδ (by positivity)
  let T : ℝ := 2 / (δ * μ)
  have hT : 0 ≤ T := by positivity
  have hq0_norm : ‖q 0 - 0‖ < δ := by
    rw [sub_zero]
    simp only [q, mul_zero, Real.exp_zero, one_mul, norm_smul, Real.norm_of_nonneg hc_pos.le, c]
    have hval : δ / (2 * ‖v‖) * ‖v‖ = δ / 2 := by field_simp [hvn]
    linarith
  have hq_glob : ODE.IsGlobalForwardODESol (fun x : V → ℝ ↦ -(M *ᵥ x)) Set.univ (q 0) q := by
    simpa [q, c] using hq_sol
  have hq_loc := hq_glob.restrict_Icc hT
  have hlt := hδ_stab T hT q hq_loc hq0_norm T ⟨hT, le_rfl⟩
  rw [sub_zero, norm_smul, Real.norm_of_nonneg (by positivity),
    show Real.exp (-lam * T) * c * ‖v‖ = Real.exp (-lam * T) * (δ / 2) by
      dsimp [c]; field_simp [hvn]] at hlt
  have hmul : -lam * T = 2 / δ := by
    have h1 : -lam = μ := rfl
    rw [h1]
    dsimp [T]
    field_simp [hδ.ne', hμ.ne']
  rw [hmul] at hlt
  have hexp : 1 + 2 / δ ≤ Real.exp (2 / δ) := by
    linarith [Real.add_one_le_exp (2 / δ)]
  have h1 : (1 + 2 / δ) * (δ / 2) = δ / 2 + 1 := by
    field_simp [hδ.ne']
  have h2 : δ / 2 + 1 ≤ Real.exp (2 / δ) * (δ / 2) := by
    nlinarith [mul_le_mul_of_nonneg_right hexp (half_pos hδ).le]
  linarith

/-- For a real Hermitian matrix `M`, `0` is locally asymptotically stable for $\dot{q} = -M q$
if and only if `M.PosDef`. -/
theorem isLocallyAsymptoticallyStable_neg_mulVec_iff_posDef {V : Type*} [Fintype V]
    {M : Matrix V V ℝ} (hM : M.IsHermitian) :
    ODE.IsLocallyAsymptoticallyStable (fun q : V → ℝ ↦ -(M *ᵥ q)) 0 ↔ M.PosDef := by
  classical
  refine ⟨fun h ↦ ?_, isLocallyAsymptoticallyStable_neg_mulVec_of_posDef⟩
  rw [hM.posDef_iff_eigenvalues_pos]
  intro i
  by_contra hle
  exact not_isLocallyAsymptoticallyStable_neg_mulVec_of_eigenvalues_nonpos hM (not_lt.mp hle) h

/-- For a real Hermitian matrix `M`, `0` is Lyapunov stable for $\dot{q} = -M q$ if and only if
`M.PosSemidef`. -/
theorem isLyapunovStable_neg_mulVec_iff_posSemidef {V : Type*} [Fintype V]
    {M : Matrix V V ℝ} (hM : M.IsHermitian) :
    ODE.IsLyapunovStable (fun q : V → ℝ ↦ -(M *ᵥ q)) 0 ↔ M.PosSemidef := by
  classical
  refine ⟨fun h ↦ ?_, isLyapunovStable_neg_mulVec_of_posSemidef⟩
  rw [hM.posSemidef_iff_eigenvalues_nonneg]
  intro i
  by_contra hlt
  exact not_isLyapunovStable_neg_mulVec_of_eigenvalues_neg hM (not_le.mp hlt) h

end ODEStabilityBridge

section Proposition5AndRemark3

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma intraComponentEdges_eq_zero_of_complete
    (G H : SimpleGraph V) [DecidableRel H.Adj]
    [DecidableEq G.ConnectedComponent] (hdisj : Disjoint G H) (c : G.ConnectedComponent)
    (hcomp : ∀ u v : V, G.connectedComponentMk u = c → G.connectedComponentMk v = c →
      u ≠ v → G.Adj u v) :
    intraComponentEdges G H c = 0 := by
  rw [intraComponentEdges_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro e he hmem
  induction e using Sym2.ind with
  | _ u v =>
    have hadj : H.Adj u v := SimpleGraph.mem_edgeFinset.mp he
    simp only [Sym2.mem_iff, forall_eq_or_imp, forall_eq] at hmem
    have hinf : G ⊓ H = ⊥ := disjoint_iff.mp hdisj
    have hbot : (G ⊓ H).Adj u v := ⟨hcomp u v hmem.1 hmem.2 (H.ne_of_adj hadj), hadj⟩
    rw [hinf] at hbot
    exact hbot

private lemma interComponentEdges_symm
    (G H : SimpleGraph V) [DecidableRel H.Adj] [DecidableEq G.ConnectedComponent]
    (c₁ c₂ : G.ConnectedComponent) :
    interComponentEdges G H c₁ c₂ = interComponentEdges G H c₂ c₁ := by
  rw [interComponentEdges_def, interComponentEdges_def]
  congr 1
  ext e
  simp only [Finset.mem_filter, and_congr_right_iff]
  intro _
  constructor
  · rintro ⟨u, v, rfl, hu, hv⟩
    exact ⟨v, u, Sym2.eq_swap, hv, hu⟩
  · rintro ⟨u, v, rfl, hu, hv⟩
    exact ⟨v, u, Sym2.eq_swap, hv, hu⟩

private lemma two_comp_complete_left_unstable
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    [DecidableEq G.ConnectedComponent] (hdisj : Disjoint G H)
    {c₁ c₂ : G.ConnectedComponent} (hne : c₁ ≠ c₂)
    (hcov : ∀ c : G.ConnectedComponent, c = c₁ ∨ c = c₂)
    (hcomp : ∀ u v : V, G.connectedComponentMk u = c₁ → G.connectedComponentMk v = c₁ →
      u ≠ v → G.Adj u v)
    (hinter : 0 < interComponentEdges G H c₁ c₂) :
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      IsGradientUnstable (isHermitian_mixedMatrix G H ε) ∧
        ¬ODE.IsLyapunovStable (fun q : V → ℝ ↦ -(mixedMatrix G H ε *ᵥ q)) 0 := by
  have hs1 := intraComponentEdges_eq_zero_of_complete G H hdisj c₁ hcomp
  set n₁ : ℝ := (Fintype.card {v : V // G.connectedComponentMk v = c₁} : ℝ)
  set n₂ : ℝ := (Fintype.card {v : V // G.connectedComponentMk v = c₂} : ℝ)
  set s : ℝ := (interComponentEdges G H c₁ c₂ : ℝ)
  set s₂ : ℝ := (intraComponentEdges G H c₂ : ℝ)
  have hn₁ : 0 < n₁ := by dsimp [n₁]; exact_mod_cast card_connectedComponent_pos G c₁
  have hn₂ : 0 < n₂ := by dsimp [n₂]; exact_mod_cast card_connectedComponent_pos G c₂
  have hs : 0 < s := Nat.cast_pos.mpr hinter
  let b : ℝ := 2 * s₂ / n₂
  have hb : 0 ≤ b := by positivity
  let c : ℝ := s / Real.sqrt (n₁ * n₂)
  have hc : 0 < c := by positivity
  let t : ℝ := (b + 1) / c
  let u : G.ConnectedComponent → ℝ := fun d ↦ if d = c₁ then -t else if d = c₂ then 1 else 0
  let x₀ : V → ℝ := ∑ d, u d • normalizedComponentIndicator G d
  have hx₀_ker : G.lapMatrix ℝ *ᵥ x₀ = 0 := by
    simp [x₀, Matrix.mulVec_sum, Matrix.mulVec_smul, lapMatrix_mulVec_normalizedComponentIndicator]
  have hK_neg : u ⬝ᵥ (reducedPerturbationMatrix G H *ᵥ u) < 0 := by
    have huniv : (Finset.univ : Finset G.ConnectedComponent) = {c₁, c₂} := by
      ext d; simp [hcov d]
    have hK11 : reducedPerturbationMatrix G H c₁ c₁ = 0 := by
      simp [reducedPerturbationMatrix_apply, hs1]
    have hK12 : reducedPerturbationMatrix G H c₁ c₂ = c := by
      simp [reducedPerturbationMatrix_apply, hne, c, s, n₁, n₂]
    have hK21 : reducedPerturbationMatrix G H c₂ c₁ = c := by
      rw [← hK12]
      exact congr_fun (congr_fun (isSymm_reducedPerturbationMatrix G H).eq c₁) c₂
    have hK22 : reducedPerturbationMatrix G H c₂ c₂ = b := by
      simp [reducedPerturbationMatrix_apply, b, s₂, n₂]
    simp only [dotProduct, Matrix.mulVec, huniv, Finset.sum_pair hne, u, ↓reduceIte, hne.symm,
      hK11, hK12, hK21, hK22]
    have hquad : -t * (0 * -t + c * 1) + 1 * (c * -t + b * 1) = b - 2 * c * t := by ring
    have hct : c * t = b + 1 := by dsimp [t]; field_simp [hc.ne']
    have h2ct : 2 * c * t = 2 * (b + 1) := by linear_combination 2 * hct
    rw [hquad, h2ct]
    linarith
  have hx₀_quad : x₀ ⬝ᵥ (H.adjMatrix ℝ *ᵥ x₀) < 0 := by
    dsimp [x₀]
    rwa [← reducedPerturbationMatrix_dotProduct_mulVec G H u]
  refine ⟨1, zero_lt_one, fun ε hε _ ↦ ?_⟩
  have hneg : IsGradientUnstable (isHermitian_mixedMatrix G H ε) := by
    simp only [isGradientUnstable_iff]
    by_contra! hnonneg
    have hpsd : (mixedMatrix G H ε).PosSemidef :=
      (isHermitian_mixedMatrix G H ε).posSemidef_iff_eigenvalues_nonneg.mpr fun i ↦ hnonneg i
    have hge0 : 0 ≤ x₀ ⬝ᵥ (mixedMatrix G H ε *ᵥ x₀) := by
      simpa [star_trivial] using hpsd.dotProduct_mulVec_nonneg x₀
    rw [mixedMatrix_def, Matrix.add_mulVec, hx₀_ker, zero_add, Matrix.smul_mulVec,
      dotProduct_smul, smul_eq_mul] at hge0
    linarith [mul_neg_of_pos_of_neg hε hx₀_quad]
  obtain ⟨i, hi⟩ := hneg
  exact ⟨⟨i, hi⟩, not_isLyapunovStable_neg_mulVec_of_eigenvalues_neg
    (isHermitian_mixedMatrix G H ε) hi⟩

/-- Proposition 5 (Bullet 1a, `dynamics.tex:39`): if `G` and `H` are
edge-disjoint with `G` having two connected components `c₁ ≠ c₂` and either `c₁` or `c₂` is
complete in `G`, then for all sufficiently small `ε > 0`, `M(ε)` is never positive definite and
`0` is not locally asymptotically stable for $\dot{q} = -M(\epsilon) q$. -/
theorem prop_two_comp_complete_not_asymptotically_stable
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hdisj : Disjoint G H)
    {c₁ c₂ : G.ConnectedComponent} (hne : c₁ ≠ c₂)
    (hcov : ∀ c : G.ConnectedComponent, c = c₁ ∨ c = c₂)
    (hcomp : (∀ u v : V, G.connectedComponentMk u = c₁ → G.connectedComponentMk v = c₁ →
        u ≠ v → G.Adj u v) ∨
      (∀ u v : V, G.connectedComponentMk u = c₂ → G.connectedComponentMk v = c₂ →
        u ≠ v → G.Adj u v)) :
    (¬∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
        IsGradientAsymptoticallyStable (mixedMatrix G H ε)) ∧
      (¬∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
        ODE.IsLocallyAsymptoticallyStable (fun q : V → ℝ ↦ -(mixedMatrix G H ε *ᵥ q)) 0) := by
  classical
  have hnot_posDef : ¬∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ → (mixedMatrix G H ε).PosDef := by
    rw [posDef_mixedMatrix_two_components_iff G H hne hcov]
    rcases hcomp with h1 | h2
    · have hs1 := intraComponentEdges_eq_zero_of_complete G H hdisj c₁ h1
      rw [hs1]
      omega
    · have hs2 := intraComponentEdges_eq_zero_of_complete G H hdisj c₂ h2
      rw [hs2]
      omega
  refine ⟨by simpa [isGradientAsymptoticallyStable_iff] using hnot_posDef, ?_⟩
  rintro ⟨ε₀, hε₀, hstab⟩
  exact hnot_posDef ⟨ε₀, hε₀, fun ε h1 h2 ↦
    (isLocallyAsymptoticallyStable_neg_mulVec_iff_posDef
      (isHermitian_mixedMatrix G H ε)).mp (hstab ε h1 h2)⟩

/-- Proposition 5 (Bullet 1b, `dynamics.tex:39`): under the hypotheses of
Bullet 1a with either `c₁` or `c₂` complete in `G`, whenever there is at least one saddle
interaction between `c₁` and `c₂` (`0 < interComponentEdges G H c₁ c₂`), for all sufficiently
small `ε > 0` the gradient dynamics $\dot{q} = -M(\epsilon) q$ is unstable (`IsGradientUnstable`
and `¬ ODE.IsLyapunovStable`). -/
theorem prop_two_comp_complete_unstable
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    [DecidableEq G.ConnectedComponent]
    (hdisj : Disjoint G H)
    {c₁ c₂ : G.ConnectedComponent} (hne : c₁ ≠ c₂)
    (hcov : ∀ c : G.ConnectedComponent, c = c₁ ∨ c = c₂)
    (hcomp : (∀ u v : V, G.connectedComponentMk u = c₁ → G.connectedComponentMk v = c₁ →
        u ≠ v → G.Adj u v) ∨
      (∀ u v : V, G.connectedComponentMk u = c₂ → G.connectedComponentMk v = c₂ →
        u ≠ v → G.Adj u v))
    (hinter : 0 < interComponentEdges G H c₁ c₂) :
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      IsGradientUnstable (isHermitian_mixedMatrix G H ε) ∧
        ¬ODE.IsLyapunovStable (fun q : V → ℝ ↦ -(mixedMatrix G H ε *ᵥ q)) 0 := by
  rcases hcomp with h1 | h2
  · exact two_comp_complete_left_unstable G H hdisj hne hcov h1 hinter
  · have hcov' : ∀ c : G.ConnectedComponent, c = c₂ ∨ c = c₁ := fun c ↦ (hcov c).symm
    rw [interComponentEdges_symm] at hinter
    exact two_comp_complete_left_unstable G H hdisj hne.symm hcov' h2 hinter

/-- Proposition 5 (Bullet 2, `dynamics.tex:40`): when `G` has two connected
components `c₁ ≠ c₂` and `s ^ 2 < s₁ * s₂` (which implies `s ^ 2 < 4 * s₁ * s₂` and hence forces
both components to be non-complete under disjointness), the gradient dynamics
$\dot{q} = -M(\epsilon) q$ is globally (and locally) asymptotically stable for all sufficiently
small `ε > 0`. -/
theorem prop_two_comp_noncomplete_stable
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    [DecidableEq G.ConnectedComponent]
    {c₁ c₂ : G.ConnectedComponent} (hne : c₁ ≠ c₂)
    (hcov : ∀ c : G.ConnectedComponent, c = c₁ ∨ c = c₂)
    (hquad : (interComponentEdges G H c₁ c₂) ^ 2 <
      intraComponentEdges G H c₁ * intraComponentEdges G H c₂) :
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      IsGradientAsymptoticallyStable (mixedMatrix G H ε) ∧
        ODE.IsGloballyAsymptoticallyStableIn
          (fun q : V → ℝ ↦ -(mixedMatrix G H ε *ᵥ q)) Set.univ 0 ∧
        ODE.IsLocallyAsymptoticallyStable
          (fun q : V → ℝ ↦ -(mixedMatrix G H ε *ᵥ q)) 0 := by
  have hpos : 0 < intraComponentEdges G H c₁ * intraComponentEdges G H c₂ :=
    lt_of_le_of_lt (Nat.zero_le _) hquad
  obtain ⟨ε₀, hε₀, hpd⟩ := (posDef_mixedMatrix_two_components_iff G H hne hcov).mpr (by nlinarith)
  refine ⟨ε₀, hε₀, fun ε h1 h2 ↦ ?_⟩
  have hM := hpd ε h1 h2
  exact ⟨hM, isGloballyAsymptoticallyStableIn_neg_mulVec_of_posDef hM,
    isLocallyAsymptoticallyStable_neg_mulVec_of_posDef hM⟩

/-- Remark 3 (`dynamics.tex:46-48`): for a graph `G` with arbitrarily many connected components,
positive definiteness of `reducedPerturbationMatrix G H` yields global (and local) asymptotic
stability of $\dot{q} = -M(\epsilon) q$ for all sufficiently small `ε > 0`, whereas any negative
Rayleigh direction of `reducedPerturbationMatrix G H` renders `0` Lyapunov unstable for every
`ε > 0`. -/
theorem remark_multi_comp_gradient_stability
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    [DecidableEq G.ConnectedComponent] :
    ((reducedPerturbationMatrix G H).PosDef →
      ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
        ODE.IsGloballyAsymptoticallyStableIn
          (fun q : V → ℝ ↦ -(mixedMatrix G H ε *ᵥ q)) Set.univ 0 ∧
        ODE.IsLocallyAsymptoticallyStable
          (fun q : V → ℝ ↦ -(mixedMatrix G H ε *ᵥ q)) 0) ∧
    ((∃ u : G.ConnectedComponent → ℝ, u ⬝ᵥ (reducedPerturbationMatrix G H *ᵥ u) < 0) →
      ∀ ε : ℝ, 0 < ε →
        IsGradientUnstable (isHermitian_mixedMatrix G H ε) ∧
          ¬ODE.IsLyapunovStable (fun q : V → ℝ ↦ -(mixedMatrix G H ε *ᵥ q)) 0) := by
  refine ⟨fun hK ↦ ?_, fun ⟨u, hu⟩ ε hε ↦ ?_⟩
  · obtain ⟨ε₀, hε₀, hpd⟩ := (posDef_mixedMatrix_iff_reducedPerturbationMatrix_posDef G H).mpr hK
    refine ⟨ε₀, hε₀, fun ε h1 h2 ↦ ?_⟩
    have hM := hpd ε h1 h2
    exact ⟨isGloballyAsymptoticallyStableIn_neg_mulVec_of_posDef hM,
      isLocallyAsymptoticallyStable_neg_mulVec_of_posDef hM⟩
  · let x₀ : V → ℝ := ∑ d, u d • normalizedComponentIndicator G d
    have hx₀_ker : G.lapMatrix ℝ *ᵥ x₀ = 0 := by
      simp [x₀, Matrix.mulVec_sum, Matrix.mulVec_smul,
        lapMatrix_mulVec_normalizedComponentIndicator]
    have hx₀_quad : x₀ ⬝ᵥ (H.adjMatrix ℝ *ᵥ x₀) < 0 := by
      dsimp [x₀]
      rwa [← reducedPerturbationMatrix_dotProduct_mulVec G H u]
    have hneg : IsGradientUnstable (isHermitian_mixedMatrix G H ε) := by
      simp only [isGradientUnstable_iff]
      by_contra! hnonneg
      have hpsd : (mixedMatrix G H ε).PosSemidef :=
        (isHermitian_mixedMatrix G H ε).posSemidef_iff_eigenvalues_nonneg.mpr fun i ↦ hnonneg i
      have hge0 : 0 ≤ x₀ ⬝ᵥ (mixedMatrix G H ε *ᵥ x₀) := by
        simpa [star_trivial] using hpsd.dotProduct_mulVec_nonneg x₀
      rw [mixedMatrix_def, Matrix.add_mulVec, hx₀_ker, zero_add, Matrix.smul_mulVec,
        dotProduct_smul, smul_eq_mul] at hge0
      linarith [mul_neg_of_pos_of_neg hε hx₀_quad]
    obtain ⟨i, hi⟩ := hneg
    exact ⟨⟨i, hi⟩, not_isLyapunovStable_neg_mulVec_of_eigenvalues_neg
      (isHermitian_mixedMatrix G H ε) hi⟩

end Proposition5AndRemark3

section ConjectureAndConditional

/-- Conjecture 1 (`\label{conj:monotone}`, `dynamics.tex:56-58`): the signature
$s(M(\epsilon)) = N_+(M(\epsilon)) - N_-(M(\epsilon))$ is a monotone non-increasing function of
$\epsilon > 0$. Stated as an explicit named `Prop` predicate (and proved unconditionally below via
`signature_mixedMatrix_antitone`). -/
def MonotoneSignatureConjecture.{u} : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V]
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (ε₁ ε₂ : ℝ), 0 < ε₁ → ε₁ ≤ ε₂ →
      (isHermitian_mixedMatrix G H ε₂).signature ≤
        (isHermitian_mixedMatrix G H ε₁).signature

/-- Unfolding identity for `MonotoneSignatureConjecture`. -/
theorem monotoneSignatureConjecture_def.{u} :
    MonotoneSignatureConjecture.{u} ↔
      ∀ {V : Type u} [Fintype V] [DecidableEq V]
        (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
        (ε₁ ε₂ : ℝ), 0 < ε₁ → ε₁ ≤ ε₂ →
          (isHermitian_mixedMatrix G H ε₂).signature ≤
            (isHermitian_mixedMatrix G H ε₁).signature :=
  Iff.rfl

/-- Unconditional proof that `MonotoneSignatureConjecture` holds in every universe
(`signature_mixedMatrix_antitone`). -/
theorem monotoneSignatureConjecture_holds.{u} : MonotoneSignatureConjecture.{u} :=
  fun G H _ _ _ _ hε₁ hle ↦ signature_mixedMatrix_antitone G H hε₁ hle

/-- Extended matrix-pencil form of Conjecture 1 (`dynamics.tex:60`): for any real symmetric
positive semidefinite matrix `A` and real symmetric matrix `B`, the signature of `A + ε • B` is
monotone non-increasing for `ε > 0`. -/
def GeneralMonotoneSignatureConjecture.{u} : Prop :=
  ∀ {V : Type u} [Fintype V] (A B : Matrix V V ℝ)
    (hA : A.PosSemidef) (hB : B.IsSymm)
    (ε₁ ε₂ : ℝ), 0 < ε₁ → ε₁ ≤ ε₂ →
      (Matrix.isHermitian_iff_isSymm.mpr (hA.1.isSymm.add (hB.smul ε₂))).signature ≤
        (Matrix.isHermitian_iff_isSymm.mpr (hA.1.isSymm.add (hB.smul ε₁))).signature

/-- Unfolding identity for `GeneralMonotoneSignatureConjecture`. -/
theorem generalMonotoneSignatureConjecture_def.{u} :
    GeneralMonotoneSignatureConjecture.{u} ↔
      ∀ {V : Type u} [Fintype V] (A B : Matrix V V ℝ)
        (hA : A.PosSemidef) (hB : B.IsSymm)
        (ε₁ ε₂ : ℝ), 0 < ε₁ → ε₁ ≤ ε₂ →
          (Matrix.isHermitian_iff_isSymm.mpr (hA.1.isSymm.add (hB.smul ε₂))).signature ≤
            (Matrix.isHermitian_iff_isSymm.mpr (hA.1.isSymm.add (hB.smul ε₁))).signature :=
  Iff.rfl

/-- Unconditional proof that `GeneralMonotoneSignatureConjecture` holds in every universe
(`signature_psd_pencil_antitone`). -/
theorem generalMonotoneSignatureConjecture_holds.{u} :
    GeneralMonotoneSignatureConjecture.{u} := by
  intro V _ A B hA hB ε₁ ε₂ hε₁ hle
  exact signature_psd_pencil_antitone hA (Matrix.isHermitian_iff_isSymm.mpr hB) hε₁ hle

/-- Conditional spectral consequences of `MonotoneSignatureConjecture` (`dynamics.tex:60-67`):
assuming `MonotoneSignatureConjecture`, $s(M(\epsilon))$ is monotone non-increasing on
$(0, \infty)$ with values bounded inside
$[s(A_{\mathcal{H}}) - \dim(\ker(A_{\mathcal{H}})),\, n]$, while the singular parameter set
$\{\epsilon > 0 \mid \det(M(\epsilon)) = 0\}$ has cardinality at most
$n - \dim(\ker(A_{\mathcal{H}}))$ whenever $\det(M(\epsilon)) \not\equiv 0$ (combining with
`conditional_signature_transitions_min_bound` below for grid signature transitions). -/
theorem conditional_signature_transitions_bound.{u}
    (hconj : MonotoneSignatureConjecture.{u})
    {V : Type u} [Fintype V] [DecidableEq V]
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hne : mixedDetPoly G H ≠ 0) :
    (∀ {ε₁ ε₂ : ℝ}, 0 < ε₁ → ε₁ ≤ ε₂ →
      (isHermitian_mixedMatrix G H ε₂).signature ≤
        (isHermitian_mixedMatrix G H ε₁).signature) ∧
    (∀ {ε : ℝ}, 0 < ε →
      (H.isHermitian_adjMatrix ℝ).signature -
        (zeroEigenCount (H.isHermitian_adjMatrix ℝ) : ℤ) ≤
          (isHermitian_mixedMatrix G H ε).signature ∧
        (isHermitian_mixedMatrix G H ε).signature ≤ (Fintype.card V : ℤ)) ∧
    ({ε : ℝ | 0 < ε ∧ ¬IsUnit (mixedMatrix G H ε)}.ncard ≤
      Fintype.card V - zeroEigenCount (H.isHermitian_adjMatrix ℝ)) := by
  refine ⟨fun h1 h2 ↦ hconj G H _ _ h1 h2, fun {ε} hε ↦ ?_,
    (card_singular_pos_params_le G H hne).2⟩
  exact ⟨signature_mixedMatrix_ge_sub_dim_ker G H hε, signature_mixedMatrix_le_card G H ε⟩

/-- Conditional Section 3 grid-transition bound (`dynamics.tex:61-67`, Eq. `\label{eq:upp_after}`):
deriving the `min (n - dim(ker(A_H))) (n - s(A_H) + dim(ker(A_H)))` transition bound along a
regular positive grid directly from `MonotoneSignatureConjecture` (complementing the unconditional
bounds in `SignatureMonotonicity`). -/
theorem conditional_signature_transitions_min_bound.{u}
    (hconj : MonotoneSignatureConjecture.{u})
    {V : Type u} [Fintype V] [DecidableEq V]
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    {m : ℕ} (ε : Fin (m + 1) → ℝ) (hmono : StrictMono ε)
    (hpos : ∀ k : Fin (m + 1), 0 < ε k)
    (hreg : ∀ k : Fin (m + 1), IsUnit (mixedMatrix G H (ε k))) :
    ((Finset.univ.filter fun j : Fin m ↦
        (isHermitian_mixedMatrix G H (ε j.castSucc)).signature ≠
          (isHermitian_mixedMatrix G H (ε j.succ)).signature).card : ℤ) ≤
      min ((Fintype.card V - zeroEigenCount (H.isHermitian_adjMatrix ℝ) : ℕ) : ℤ)
        ((Fintype.card V : ℤ) - (H.isHermitian_adjMatrix ℝ).signature +
          (zeroEigenCount (H.isHermitian_adjMatrix ℝ) : ℤ)) := by
  let s : Fin (m + 1) → ℤ := fun k ↦ (isHermitian_mixedMatrix G H (ε k)).signature
  have hs_anti : Antitone s := fun i j hij ↦
    hconj G H (ε i) (ε j) (hpos i) (hmono.monotone hij)
  have hcard := card_ne_succ_le_sub_of_antitone hs_anti
  have htop : s 0 ≤ Fintype.card V := signature_mixedMatrix_le_card G H (ε 0)
  have hbot : (H.isHermitian_adjMatrix ℝ).signature -
      (zeroEigenCount (H.isHermitian_adjMatrix ℝ) : ℤ) ≤ s (Fin.last m) :=
    signature_mixedMatrix_ge_sub_dim_ker G H (hpos (Fin.last m))
  dsimp only [s] at hcard htop hbot
  exact le_min (Int.ofNat_le.mpr (signature_transitions_le_of_regular_grid G H ε hmono hpos hreg))
    (by omega)

/-- Two-case comparison between the two upper bounds `n - dim(ker(A_H))` and
`n - s(A_H) + dim(ker(A_H))` (`dynamics.tex:69-72`). -/
theorem signature_bound_comparison (n k : ℕ) (s : ℤ) (hk : k ≤ n) :
    ((2 * (k : ℤ) > s →
        ((n - k : ℕ) : ℤ) < (n : ℤ) - s + (k : ℤ)) ∧
     (2 * (k : ℤ) < s →
        (n : ℤ) - s + (k : ℤ) < ((n - k : ℕ) : ℤ)) ∧
     (2 * (k : ℤ) = s →
        ((n - k : ℕ) : ℤ) = (n : ℤ) - s + (k : ℤ))) := by
  have hcast : ((n - k : ℕ) : ℤ) = (n : ℤ) - (k : ℤ) := Nat.cast_sub hk
  omega

end ConjectureAndConditional

end Papers.arxiv_2408_00487
