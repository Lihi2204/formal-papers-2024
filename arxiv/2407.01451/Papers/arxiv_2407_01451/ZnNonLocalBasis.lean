module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Penghua Chen, Bowen Yan, Shawn X. Cui,
   "Representing arbitrary ground states of the toric code by a restricted Boltzmann machine",
   arXiv:2407.01451 (v1), https://arxiv.org/abs/2407.01451v1, DOI:
   https://doi.org/10.1103/PhysRevB.111.045101. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_01451.ZnGeneralization

import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# $\mathbb{Z}_N$ Quantum Double Ground-State Basis and Non-Local RBM Representation

This module formalizes the full $N^2$-dimensional ground-state basis decomposition and non-local
RBM basis realization for the $\mathbb{Z}_N$ Kitaev quantum double model on an $L_x \times L_y$
torus (Section 8, analogous to Figure 5) of Penghua Chen, Bowen Yan, and Shawn X. Cui,
*Representing arbitrary ground states of the toric code by a restricted Boltzmann machine*
(`arXiv:2407.01451v1`), under standard Lean axioms.

## Main declarations

- `IsZnGroundState`, `znRbmState_isZnGroundState`: exact characterization of $\mathbb{Z}_N$
  quantum double ground states via `znVertexOp` and `znFaceProjector` invariance.
- `znLoopSumEh`, `znLoopSumEv`: non-contractible loop holonomies invariant under `znVertexGauge`.
- `znSectorRep`, `znGaugeByPotential`, `zn_flux_free_gauge_orbit`: constructive $\mathbb{Z}_N$
  gauge-fixing showing every flux-free configuration lies in the gauge orbit of a unique sector
  representative `(a, b) : ZMod N × ZMod N`.
- `znGroundBasis`, `znGroundBasis_isZnGroundState`, `znGroundBasis_ne_zero`,
  `znGroundBasis_pairwise_orthogonal`, `znGroundBasis_linearIndependent`,
  `isZnGroundState_eq_basis_expansion`: complete $N^2$-dimensional orthogonal logical basis.
- `znNonLocalBasisRbmWave`, `znNonLocalBasisRbmState`,
  `znNonLocalBasisRbmState_eq_smul_znGroundBasis`, `znNonLocalBasisRbmState_realizes_basis`,
  `znNonLocalBasisRbmState_isZnGroundState`: non-local $\mathbb{Z}_N$ RBM with two loop-coupled
  hidden $\mathbb{Z}_N$ qudits realizing every basis vector $|a, b\rangle$.
-/

namespace Papers.arxiv_2407_01451

open QuantumInformation
open scoped BigOperators

public section

section ZnGroundSpace

/-- A state $\psi$ is in the $\mathbb{Z}_N$ quantum double ground-state space iff
$A_v^g \psi = \psi$ for all $v \in V, g \in \mathbb{Z}_N$ and $B_f \psi = \psi$ for all $f \in F$
(Section 8). -/
def IsZnGroundState (Lx Ly N : ℕ) [NeZero Lx] [NeZero Ly]
    (ψ : EuclideanSpace ℂ (ZnConfig Lx Ly N)) : Prop :=
  (∀ v : Fin Lx × Fin Ly, ∀ g : ZMod N, znVertexOp Lx Ly N v g ψ = ψ) ∧
    (∀ f : Fin Lx × Fin Ly, znFaceProjector Lx Ly N f ψ = ψ)

lemma isZnGroundState_iff (Lx Ly N : ℕ) [NeZero Lx] [NeZero Ly]
    (ψ : EuclideanSpace ℂ (ZnConfig Lx Ly N)) :
    IsZnGroundState Lx Ly N ψ ↔
      (∀ v : Fin Lx × Fin Ly, ∀ g : ZMod N, znVertexOp Lx Ly N v g ψ = ψ) ∧
        (∀ f : Fin Lx × Fin Ly, znFaceProjector Lx Ly N f ψ = ψ) := by
  unfold IsZnGroundState; rfl

/-- The face-only $\mathbb{Z}_N$ RBM state `znRbmState` is an exact $\mathbb{Z}_N$ ground state
(Section 8). -/
theorem znRbmState_isZnGroundState (Lx Ly N : ℕ) [NeZero Lx] [NeZero Ly] [NeZero N] :
    IsZnGroundState Lx Ly N (znRbmState Lx Ly N) :=
  ⟨znVertexOp_znRbmState Lx Ly N, znFaceProjector_znRbmState Lx Ly N⟩

/-- Horizontal non-contractible loop holonomy $\sum_{e \in E_h} v_e \pmod N$ (Section 8). -/
def znLoopSumEh {Lx Ly N : ℕ} [NeZero Ly] (v : ZnConfig Lx Ly N) : ZMod N :=
  ∑ e ∈ loopEh Lx Ly, v (edgeEquiv Lx Ly e)

lemma znLoopSumEh_def {Lx Ly N : ℕ} [NeZero Ly] (v : ZnConfig Lx Ly N) :
    znLoopSumEh v = ∑ e ∈ loopEh Lx Ly, v (edgeEquiv Lx Ly e) := by
  unfold znLoopSumEh; rfl

/-- Vertical non-contractible loop holonomy $\sum_{e \in E_v} v_e \pmod N$ (Section 8). -/
def znLoopSumEv {Lx Ly N : ℕ} [NeZero Lx] (v : ZnConfig Lx Ly N) : ZMod N :=
  ∑ e ∈ loopEv Lx Ly, v (edgeEquiv Lx Ly e)

lemma znLoopSumEv_def {Lx Ly N : ℕ} [NeZero Lx] (v : ZnConfig Lx Ly N) :
    znLoopSumEv v = ∑ e ∈ loopEv Lx Ly, v (edgeEquiv Lx Ly e) := by
  unfold znLoopSumEv; rfl

private lemma znLoopSumEh_eq_sum {Lx Ly N : ℕ} [NeZero Ly] (v : ZnConfig Lx Ly N) :
    znLoopSumEh v = ∑ x : Fin Lx, v (edgeEquiv Lx Ly (horizEdge x 0)) := by
  rw [znLoopSumEh_def, loopEh_def, Finset.sum_image]
  intro x₁ _ x₂ _ h; simpa [horizEdge_def] using h

private lemma znLoopSumEv_eq_sum {Lx Ly N : ℕ} [NeZero Lx] (v : ZnConfig Lx Ly N) :
    znLoopSumEv v = ∑ y : Fin Ly, v (edgeEquiv Lx Ly (vertEdge (-1) y)) := by
  rw [znLoopSumEv_def, loopEv_def, Finset.sum_image]
  intro y₁ _ y₂ _ h; simpa [vertEdge_def] using h

private lemma znVertexGauge_horiz' {Lx Ly N : ℕ} [NeZero Lx] [NeZero Ly] (x : Fin Lx) (y : Fin Ly)
    (u : Fin Lx × Fin Ly) (g : ZMod N) (w : ZnConfig Lx Ly N) :
    znVertexGauge u g w (edgeEquiv Lx Ly (horizEdge x y)) = w (edgeEquiv Lx Ly (horizEdge x y)) +
      (if u = (x + 1, y) then g else 0) - (if u = (x, y) then g else 0) := by
  simp only [znVertexGauge_apply, Equiv.symm_apply_apply, vertexEdge1_def, vertexEdge2_def,
    vertexEdge3_def, vertexEdge4_def, horizEdge_def, vertEdge_def, reduceCtorEq, Sum.inl.injEq,
    Prod.mk.injEq, ↓reduceIte, add_zero, sub_zero,
    show (x = u.1 - 1 ∧ y = u.2) ↔ u = (x + 1, y) by rw [Prod.ext_iff, eq_sub_iff_add_eq]; tauto,
    show (x = u.1 ∧ y = u.2) ↔ u = (x, y) by rw [Prod.ext_iff]; tauto]

private lemma znVertexGauge_vert' {Lx Ly N : ℕ} [NeZero Lx] [NeZero Ly] (x : Fin Lx) (y : Fin Ly)
    (u : Fin Lx × Fin Ly) (g : ZMod N) (w : ZnConfig Lx Ly N) :
    znVertexGauge u g w (edgeEquiv Lx Ly (vertEdge x y)) = w (edgeEquiv Lx Ly (vertEdge x y)) +
      (if u = (x, y + 1) then g else 0) - (if u = (x, y) then g else 0) := by
  simp only [znVertexGauge_apply, Equiv.symm_apply_apply, vertexEdge1_def, vertexEdge2_def,
    vertexEdge3_def, vertexEdge4_def, horizEdge_def, vertEdge_def, reduceCtorEq, Sum.inr.injEq,
    Prod.mk.injEq, ↓reduceIte, add_zero, sub_zero,
    show (x = u.1 ∧ y = u.2 - 1) ↔ u = (x, y + 1) by rw [Prod.ext_iff, eq_sub_iff_add_eq]; tauto,
    show (x = u.1 ∧ y = u.2) ↔ u = (x, y) by rw [Prod.ext_iff]; tauto]

private lemma sum_fin_add_one {n : ℕ} [NeZero n] {M : Type*} [AddCommMonoid M] (f : Fin n → M) :
    (∑ i : Fin n, f (i + 1)) = ∑ i : Fin n, f i :=
  Fintype.sum_equiv (Equiv.addRight (1 : Fin n)) _ _ (fun _ ↦ rfl)

/-- Every vertex gauge transformation $A_u^g$ preserves the horizontal loop holonomy. -/
theorem znLoopSumEh_znVertexGauge {Lx Ly N : ℕ} [NeZero Lx] [NeZero Ly]
    (u : Fin Lx × Fin Ly) (g : ZMod N) (w : ZnConfig Lx Ly N) :
    znLoopSumEh (znVertexGauge u g w) = znLoopSumEh w := by
  rw [znLoopSumEh_eq_sum, znLoopSumEh_eq_sum]
  simp only [znVertexGauge_horiz', Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [sum_fin_add_one (fun x ↦ if u = (x, (0 : Fin Ly)) then g else 0)]
  ring

/-- Every vertex gauge transformation $A_u^g$ preserves the vertical loop holonomy. -/
theorem znLoopSumEv_znVertexGauge {Lx Ly N : ℕ} [NeZero Lx] [NeZero Ly]
    (u : Fin Lx × Fin Ly) (g : ZMod N) (w : ZnConfig Lx Ly N) :
    znLoopSumEv (znVertexGauge u g w) = znLoopSumEv w := by
  rw [znLoopSumEv_eq_sum, znLoopSumEv_eq_sum]
  simp only [znVertexGauge_vert', Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [sum_fin_add_one (fun y ↦ if u = ((-1 : Fin Lx), y) then g else 0)]
  ring

/-- Canonical flux-free representative configuration in topological sector $(a, b)$: places
$a$ on column $x = 0$ horizontal edges and $b$ on row $y = 0$ vertical edges. -/
def znSectorRep (Lx Ly N : ℕ) [NeZero Lx] [NeZero Ly] (a b : ZMod N) : ZnConfig Lx Ly N :=
  fun i ↦ match (edgeEquiv Lx Ly).symm i with
    | Sum.inl (x, _) => if x = 0 then a else 0
    | Sum.inr (_, y) => if y = 0 then b else 0

lemma znSectorRep_horiz {Lx Ly N : ℕ} [NeZero Lx] [NeZero Ly] (a b : ZMod N)
    (x : Fin Lx) (y : Fin Ly) :
    znSectorRep Lx Ly N a b (edgeEquiv Lx Ly (horizEdge x y)) = if x = 0 then a else 0 := by
  simp [znSectorRep, horizEdge_def]

lemma znSectorRep_vert {Lx Ly N : ℕ} [NeZero Lx] [NeZero Ly] (a b : ZMod N)
    (x : Fin Lx) (y : Fin Ly) :
    znSectorRep Lx Ly N a b (edgeEquiv Lx Ly (vertEdge x y)) = if y = 0 then b else 0 := by
  simp [znSectorRep, vertEdge_def]

/-- Every sector representative `znSectorRep` is flux-free at every face. -/
theorem znFaceFluxSum_znSectorRep {Lx Ly N : ℕ} [NeZero Lx] [NeZero Ly]
    (a b : ZMod N) (f : Fin Lx × Fin Ly) :
    znFaceFluxSum f (znSectorRep Lx Ly N a b) = 0 := by
  simp only [znFaceFluxSum_def, faceEdge1_def, faceEdge2_def, faceEdge3_def, faceEdge4_def,
    znSectorRep_vert, znSectorRep_horiz]; ring

/-- The horizontal loop holonomy of `znSectorRep Lx Ly N a b` equals $a$. -/
theorem znLoopSumEh_znSectorRep {Lx Ly N : ℕ} [NeZero Lx] [NeZero Ly] (a b : ZMod N) :
    znLoopSumEh (znSectorRep Lx Ly N a b) = a := by
  rw [znLoopSumEh_eq_sum]
  simp only [znSectorRep_horiz, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- The vertical loop holonomy of `znSectorRep Lx Ly N a b` equals $b$. -/
theorem znLoopSumEv_znSectorRep {Lx Ly N : ℕ} [NeZero Lx] [NeZero Ly] (a b : ZMod N) :
    znLoopSumEv (znSectorRep Lx Ly N a b) = b := by
  rw [znLoopSumEv_eq_sum]
  simp only [znSectorRep_vert, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Simultaneous vertex gauge transformation induced by a vertex potential
$\varphi : V \to \mathbb{Z}_N$ (Section 8). -/
def znGaugeByPotential {Lx Ly N : ℕ} [NeZero Lx] [NeZero Ly]
    (φ : Fin Lx × Fin Ly → ZMod N) (v : ZnConfig Lx Ly N) : ZnConfig Lx Ly N :=
  fun i ↦ match (edgeEquiv Lx Ly).symm i with
    | Sum.inl (x, y) => v i + φ (x + 1, y) - φ (x, y)
    | Sum.inr (x, y) => v i + φ (x, y + 1) - φ (x, y)

lemma znGaugeByPotential_horiz {Lx Ly N : ℕ} [NeZero Lx] [NeZero Ly]
    (φ : Fin Lx × Fin Ly → ZMod N) (v : ZnConfig Lx Ly N) (x : Fin Lx) (y : Fin Ly) :
    znGaugeByPotential φ v (edgeEquiv Lx Ly (horizEdge x y)) =
      v (edgeEquiv Lx Ly (horizEdge x y)) + φ (x + 1, y) - φ (x, y) := by
  simp [znGaugeByPotential, horizEdge_def]

lemma znGaugeByPotential_vert {Lx Ly N : ℕ} [NeZero Lx] [NeZero Ly]
    (φ : Fin Lx × Fin Ly → ZMod N) (v : ZnConfig Lx Ly N) (x : Fin Lx) (y : Fin Ly) :
    znGaugeByPotential φ v (edgeEquiv Lx Ly (vertEdge x y)) =
      v (edgeEquiv Lx Ly (vertEdge x y)) + φ (x, y + 1) - φ (x, y) := by
  simp [znGaugeByPotential, vertEdge_def]

@[simp] lemma znGaugeByPotential_zero {Lx Ly N : ℕ} [NeZero Lx] [NeZero Ly] (v : ZnConfig Lx Ly N) :
    znGaugeByPotential (0 : Fin Lx × Fin Ly → ZMod N) v = v := by
  ext i; obtain ⟨e, rfl⟩ := (edgeEquiv Lx Ly).surjective i
  rcases e with ⟨x, y⟩ | ⟨x, y⟩ <;> simp only [← horizEdge_def, ← vertEdge_def,
    znGaugeByPotential_horiz, znGaugeByPotential_vert, Pi.zero_apply, add_zero, sub_zero]

lemma znGaugeByPotential_add {Lx Ly N : ℕ} [NeZero Lx] [NeZero Ly]
    (φ₁ φ₂ : Fin Lx × Fin Ly → ZMod N) (v : ZnConfig Lx Ly N) :
    znGaugeByPotential φ₁ (znGaugeByPotential φ₂ v) = znGaugeByPotential (φ₁ + φ₂) v := by
  ext i; obtain ⟨e, rfl⟩ := (edgeEquiv Lx Ly).surjective i
  rcases e with ⟨x, y⟩ | ⟨x, y⟩
  · simp only [← horizEdge_def, znGaugeByPotential_horiz, Pi.add_apply]; ring
  · simp only [← vertEdge_def, znGaugeByPotential_vert, Pi.add_apply]; ring

private lemma znVertexGauge_eq_znGaugeByPotential {Lx Ly N : ℕ} [NeZero Lx] [NeZero Ly]
    (u : Fin Lx × Fin Ly) (g : ZMod N) (v : ZnConfig Lx Ly N) :
    znVertexGauge u g v = znGaugeByPotential (fun w ↦ if w = u then g else 0) v := by
  ext i; obtain ⟨e, rfl⟩ := (edgeEquiv Lx Ly).surjective i
  rcases e with ⟨x, y⟩ | ⟨x, y⟩
  · simp only [← horizEdge_def, znVertexGauge_horiz', znGaugeByPotential_horiz, eq_comm]
  · simp only [← vertEdge_def, znVertexGauge_vert', znGaugeByPotential_vert, eq_comm]

/-- `znGaugeByPotential` preserves every face flux sum. -/
theorem znFaceFluxSum_znGaugeByPotential {Lx Ly N : ℕ} [NeZero Lx] [NeZero Ly]
    (φ : Fin Lx × Fin Ly → ZMod N) (v : ZnConfig Lx Ly N) (f : Fin Lx × Fin Ly) :
    znFaceFluxSum f (znGaugeByPotential φ v) = znFaceFluxSum f v := by
  simp only [znFaceFluxSum_def, faceEdge1_def, faceEdge2_def, faceEdge3_def, faceEdge4_def,
    znGaugeByPotential_vert, znGaugeByPotential_horiz]; ring

/-- `znGaugeByPotential` preserves the horizontal non-contractible loop holonomy. -/
theorem znLoopSumEh_znGaugeByPotential {Lx Ly N : ℕ} [NeZero Lx] [NeZero Ly]
    (φ : Fin Lx × Fin Ly → ZMod N) (v : ZnConfig Lx Ly N) :
    znLoopSumEh (znGaugeByPotential φ v) = znLoopSumEh v := by
  rw [znLoopSumEh_eq_sum, znLoopSumEh_eq_sum]
  simp only [znGaugeByPotential_horiz, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [sum_fin_add_one (fun x ↦ φ (x, (0 : Fin Ly)))]; ring

/-- `znGaugeByPotential` preserves the vertical non-contractible loop holonomy. -/
theorem znLoopSumEv_znGaugeByPotential {Lx Ly N : ℕ} [NeZero Lx] [NeZero Ly]
    (φ : Fin Lx × Fin Ly → ZMod N) (v : ZnConfig Lx Ly N) :
    znLoopSumEv (znGaugeByPotential φ v) = znLoopSumEv v := by
  rw [znLoopSumEv_eq_sum, znLoopSumEv_eq_sum]
  simp only [znGaugeByPotential_vert, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [sum_fin_add_one (fun y ↦ φ ((-1 : Fin Lx), y))]; ring

/-- Every $\mathbb{Z}_N$ quantum double ground state has constant amplitude along every
`znGaugeByPotential` orbit (Section 8). -/
theorem isZnGroundState_znGaugeByPotential {Lx Ly N : ℕ} [NeZero Lx] [NeZero Ly]
    {ψ : EuclideanSpace ℂ (ZnConfig Lx Ly N)} (hψ : IsZnGroundState Lx Ly N ψ)
    (φ : Fin Lx × Fin Ly → ZMod N) (v : ZnConfig Lx Ly N) :
    ψ.ofLp (znGaugeByPotential φ v) = ψ.ofLp v := by
  classical
  have hsub (s : Finset (Fin Lx × Fin Ly)) :
      ψ.ofLp (znGaugeByPotential (fun u ↦ if u ∈ s then φ u else 0) v) = ψ.ofLp v := by
    induction s using Finset.induction_on with
    | empty =>
      rw [show (fun u : Fin Lx × Fin Ly ↦ if u ∈ (∅ : Finset _) then φ u else 0) = 0 from rfl,
        znGaugeByPotential_zero]
    | @insert u s' hu ih =>
      have hsplit : (fun w ↦ if w ∈ insert u s' then φ w else 0) =
          (fun w ↦ if w = u then φ u else 0) + (fun w ↦ if w ∈ s' then φ w else 0) := by
        ext w; by_cases hw : w = u
        · subst hw; simp [hu]
        · simp [hw]
      rw [hsplit, ← znGaugeByPotential_add, ← znVertexGauge_eq_znGaugeByPotential]
      have hstep := congr_arg (fun ϕ : EuclideanSpace ℂ (ZnConfig Lx Ly N) ↦
        ϕ.ofLp (znGaugeByPotential (fun w ↦ if w ∈ s' then φ w else 0) v)) (hψ.1 u (φ u))
      rw [znVertexOp_apply] at hstep
      exact hstep.trans ih
  simpa using hsub Finset.univ

private def znNlPrefixSum {n N : ℕ} (f : Fin n → ZMod N) (i : Fin n) : ZMod N :=
  ∑ j ∈ Finset.range i.val, if h : j < n then f ⟨j, h⟩ else 0

private lemma znNlPrefixSum_add_one {n N : ℕ} [NeZero n] (f : Fin n → ZMod N)
    (hsum : ∑ i : Fin n, f i = 0) (i : Fin n) :
    znNlPrefixSum f (i + 1) - znNlPrefixSum f i = f i := by
  unfold znNlPrefixSum; by_cases hi : i.val + 1 < n
  · rw [Fin.val_add, show (1 : Fin n).val = 1 by simp [Nat.mod_eq_of_lt (by omega : 1 < n)],
      Nat.mod_eq_of_lt hi, Finset.sum_range_succ]; simp [i.isLt]
  · have he : i.val + 1 = n := by have := i.isLt; omega
    have hv : (i + 1).val = 0 := by
      cases eq_or_ne n 1 with
      | inl h => subst h; simp [Fin.eq_zero i]
      | inr h => rw [Fin.val_add, show (1 : Fin n).val = 1 by
          simp [Nat.mod_eq_of_lt (by omega : 1 < n)], he, Nat.mod_self]
    have hfull : (∑ j ∈ Finset.range i.val, if h : j < n then f ⟨j, h⟩ else 0) + f i =
        ∑ j : Fin n, f j := by
      rw [show (∑ j : Fin n, f j) = ∑ j : Fin n, (if h : j.val < n then f ⟨j.val, h⟩ else 0)
        from Finset.sum_congr rfl fun j _ ↦ by simp [j.isLt], Fin.sum_univ_eq_sum_range (fun j ↦
        if h : j < n then f ⟨j, h⟩ else 0), show Finset.range n = Finset.range (i.val + 1) by
        rw [he], Finset.sum_range_succ]; simp [i.isLt]
    rw [hv, Finset.range_zero, Finset.sum_empty]; linear_combination -(hfull.trans hsum)

private lemma zn_const_of_add_one {n : ℕ} [NeZero n] {α : Type*} (f : Fin n → α)
    (h : ∀ i : Fin n, f (i + 1) = f i) (i : Fin n) : f i = f 0 := by
  have hnat : ∀ (k : ℕ) (hk : k < n), f ⟨k, hk⟩ = f 0 := by
    intro k hk; induction k with
    | zero => rfl
    | succ k ih =>
      have hk' : k < n := by omega
      have hfin : (⟨k, hk'⟩ : Fin n) + 1 = ⟨k + 1, hk⟩ := by
        ext; rw [Fin.val_add,
          show (1 : Fin n).val = 1 by simp [Nat.mod_eq_of_lt (by omega : 1 < n)],
          Nat.mod_eq_of_lt hk]
      rw [← hfin, h, ih hk']
  exact hnat i.val i.isLt

/-- **Constructive $\mathbb{Z}_N$ Gauge-Fixing Theorem (Section 8)**: every flux-free configuration
$v : E \to \mathbb{Z}_N$ lies in the `znGaugeByPotential` gauge orbit of the canonical sector
representative `znSectorRep Lx Ly N (znLoopSumEh v) (znLoopSumEv v)`. -/
theorem zn_flux_free_gauge_orbit {Lx Ly N : ℕ} [NeZero Lx] [NeZero Ly] (v : ZnConfig Lx Ly N)
    (hflux : ∀ f : Fin Lx × Fin Ly, znFaceFluxSum f v = 0) :
    ∃ φ : Fin Lx × Fin Ly → ZMod N,
      znGaugeByPotential φ v = znSectorRep Lx Ly N (znLoopSumEh v) (znLoopSumEv v) := by
  let a := znLoopSumEh v
  let b := znLoopSumEv v
  let colV : Fin Lx → ZMod N := fun x ↦ ∑ y : Fin Ly, v (edgeEquiv Lx Ly (vertEdge x y))
  have hcolV_step (x : Fin Lx) : colV (x + 1) = colV x := by
    apply eq_of_sub_eq_zero
    calc colV (x + 1) - colV x
        = ∑ y : Fin Ly, (v (edgeEquiv Lx Ly (vertEdge (x + 1) y)) -
            v (edgeEquiv Lx Ly (vertEdge x y))) := by
          simp [colV, Finset.sum_sub_distrib]
      _ = ∑ y : Fin Ly, (v (edgeEquiv Lx Ly (horizEdge x (y + 1))) -
            v (edgeEquiv Lx Ly (horizEdge x y))) := by
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          have hf := hflux (x, y)
          simp only [znFaceFluxSum_def, faceEdge1_def, faceEdge2_def, faceEdge3_def,
            faceEdge4_def] at hf
          linear_combination hf
      _ = 0 := by
          rw [Finset.sum_sub_distrib, sum_fin_add_one
            (fun y ↦ v (edgeEquiv Lx Ly (horizEdge x y))), sub_self]
  have hcolV (x : Fin Lx) : colV x = b := by
    have h1 := zn_const_of_add_one colV hcolV_step x
    have h2 := zn_const_of_add_one colV hcolV_step (-1)
    have hb : colV (-1) = b := (znLoopSumEv_eq_sum v).symm
    exact h1.trans (h2.symm.trans hb)
  let φ : Fin Lx × Fin Ly → ZMod N := fun (x, y) ↦
    znNlPrefixSum (fun x' : Fin Lx ↦ (if x' = 0 then a else 0) -
      v (edgeEquiv Lx Ly (horizEdge x' 0))) x +
    znNlPrefixSum (fun y' : Fin Ly ↦ (if y' = 0 then b else 0) -
      v (edgeEquiv Lx Ly (vertEdge x y'))) y
  refine ⟨φ, ?_⟩
  let w := znGaugeByPotential φ v
  have hw_vert (x : Fin Lx) (y : Fin Ly) :
      w (edgeEquiv Lx Ly (vertEdge x y)) = if y = 0 then b else 0 := by
    have hsum : ∑ y' : Fin Ly, ((if y' = 0 then b else 0) -
        v (edgeEquiv Lx Ly (vertEdge x y'))) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
      rw [show (∑ y' : Fin Ly, v (edgeEquiv Lx Ly (vertEdge x y'))) = colV x from rfl, hcolV x,
        sub_self]
    have hy := znNlPrefixSum_add_one _ hsum y
    simp only [w, znGaugeByPotential_vert, φ] at hy ⊢
    linear_combination hy
  have hw_horiz0 (x : Fin Lx) :
      w (edgeEquiv Lx Ly (horizEdge x 0)) = if x = 0 then a else 0 := by
    have hsum : ∑ x' : Fin Lx, ((if x' = 0 then a else 0) -
        v (edgeEquiv Lx Ly (horizEdge x' 0))) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
      rw [← znLoopSumEh_eq_sum, sub_self]
    have hx := znNlPrefixSum_add_one _ hsum x
    simp only [w, znGaugeByPotential_horiz, φ, znNlPrefixSum, Fin.val_zero, Finset.range_zero,
      Finset.sum_empty, add_zero] at hx ⊢
    linear_combination hx
  have hw_horiz (x : Fin Lx) (y : Fin Ly) :
      w (edgeEquiv Lx Ly (horizEdge x y)) = if x = 0 then a else 0 := by
    have hstep (y' : Fin Ly) :
        w (edgeEquiv Lx Ly (horizEdge x (y' + 1))) = w (edgeEquiv Lx Ly (horizEdge x y')) := by
      have hf := (znFaceFluxSum_znGaugeByPotential φ v (x, y')).trans (hflux (x, y'))
      rw [znFaceFluxSum_def] at hf
      simp only [faceEdge1_def, faceEdge2_def, faceEdge3_def, faceEdge4_def] at hf
      rw [show znGaugeByPotential φ v (edgeEquiv Lx Ly (vertEdge (x + 1) y')) =
          if y' = 0 then b else 0 from hw_vert (x + 1) y',
        show znGaugeByPotential φ v (edgeEquiv Lx Ly (vertEdge x y')) =
          if y' = 0 then b else 0 from hw_vert x y'] at hf
      change znGaugeByPotential φ v (edgeEquiv Lx Ly (horizEdge x (y' + 1))) =
        znGaugeByPotential φ v (edgeEquiv Lx Ly (horizEdge x y'))
      linear_combination -hf
    exact (zn_const_of_add_one (fun y' ↦ w (edgeEquiv Lx Ly (horizEdge x y'))) hstep y).trans
      (hw_horiz0 x)
  ext i; obtain ⟨e, rfl⟩ := (edgeEquiv Lx Ly).surjective i
  rcases e with ⟨x, y⟩ | ⟨x, y⟩
  · simpa only [← horizEdge_def, znSectorRep_horiz] using hw_horiz x y
  · simpa only [← vertEdge_def, znSectorRep_vert] using hw_vert x y

end ZnGroundSpace

section ZnGroundBasis

/-- Equal-weight gauge-orbit ground-state basis vector $|a, b\rangle$ in topological sector
$(a, b) \in \mathbb{Z}_N^2$ (Section 8). -/
noncomputable def znGroundBasis (Lx Ly N : ℕ) [NeZero Lx] [NeZero Ly] (a b : ZMod N) :
    EuclideanSpace ℂ (ZnConfig Lx Ly N) := by
  classical
  exact WithLp.toLp 2 (fun v ↦
    if ∃ φ : Fin Lx × Fin Ly → ZMod N, znGaugeByPotential φ (znSectorRep Lx Ly N a b) = v then
      (1 : ℂ) else 0)

lemma znGroundBasis_apply (Lx Ly N : ℕ) [NeZero Lx] [NeZero Ly] (a b : ZMod N)
    (v : ZnConfig Lx Ly N)
    [Decidable (∃ φ : Fin Lx × Fin Ly → ZMod N,
      znGaugeByPotential φ (znSectorRep Lx Ly N a b) = v)] :
    (znGroundBasis Lx Ly N a b).ofLp v =
      if ∃ φ : Fin Lx × Fin Ly → ZMod N, znGaugeByPotential φ (znSectorRep Lx Ly N a b) = v then
        (1 : ℂ) else 0 := by
  unfold znGroundBasis; split_ifs with h <;> simp [h]

lemma znGroundBasis_apply_of_mem {Lx Ly N : ℕ} [NeZero Lx] [NeZero Ly] {a b : ZMod N}
    {v : ZnConfig Lx Ly N}
    (hv : ∃ φ : Fin Lx × Fin Ly → ZMod N, znGaugeByPotential φ (znSectorRep Lx Ly N a b) = v) :
    (znGroundBasis Lx Ly N a b).ofLp v = 1 := by
  classical
  simp [znGroundBasis_apply, hv]

lemma znGroundBasis_apply_of_not_mem {Lx Ly N : ℕ} [NeZero Lx] [NeZero Ly] {a b : ZMod N}
    {v : ZnConfig Lx Ly N}
    (hv : ¬ ∃ φ : Fin Lx × Fin Ly → ZMod N, znGaugeByPotential φ (znSectorRep Lx Ly N a b) = v) :
    (znGroundBasis Lx Ly N a b).ofLp v = 0 := by
  classical
  simp [znGroundBasis_apply, hv]

/-- Every basis vector `znGroundBasis Lx Ly N a b` is an exact $\mathbb{Z}_N$ quantum double ground
state (Section 8). -/
theorem znGroundBasis_isZnGroundState (Lx Ly N : ℕ) [NeZero Lx] [NeZero Ly] (a b : ZMod N) :
    IsZnGroundState Lx Ly N (znGroundBasis Lx Ly N a b) := by
  refine ⟨fun u g ↦ ?_, fun f ↦ ?_⟩
  · classical
    ext v; rw [znVertexOp_apply, znGroundBasis_apply, znGroundBasis_apply]
    have hiff :
        (∃ φ : Fin Lx × Fin Ly → ZMod N,
          znGaugeByPotential φ (znSectorRep Lx Ly N a b) = znVertexGauge u g v) ↔
        (∃ φ : Fin Lx × Fin Ly → ZMod N,
          znGaugeByPotential φ (znSectorRep Lx Ly N a b) = v) := by
      let δ : Fin Lx × Fin Ly → ZMod N := fun w ↦ if w = u then g else 0
      constructor
      · rintro ⟨φ, hφ⟩; refine ⟨φ - δ, ?_⟩
        rw [sub_eq_add_neg, add_comm φ (-δ), ← znGaugeByPotential_add, hφ,
          znVertexGauge_eq_znGaugeByPotential, znGaugeByPotential_add, neg_add_cancel,
          znGaugeByPotential_zero]
      · rintro ⟨φ, hφ⟩; refine ⟨δ + φ, ?_⟩
        rw [← znGaugeByPotential_add, hφ, znVertexGauge_eq_znGaugeByPotential]
    by_cases h : ∃ φ, znGaugeByPotential φ (znSectorRep Lx Ly N a b) = v
    · have h' := hiff.mpr h; simp [h, h']
    · have h' : ¬ ∃ φ, znGaugeByPotential φ (znSectorRep Lx Ly N a b) = znVertexGauge u g v :=
        fun hx ↦ h (hiff.mp hx)
      simp [h, h']
  · ext v; rw [znFaceProjector_apply]
    by_cases hf : znFaceFluxSum f v = 0
    · simp [hf]
    · simp only [hf, ↓reduceIte]; symm
      refine znGroundBasis_apply_of_not_mem fun ⟨φ, hφ⟩ ↦ hf ?_
      rw [← hφ, znFaceFluxSum_znGaugeByPotential, znFaceFluxSum_znSectorRep]

/-- Every logical ground-state basis vector `znGroundBasis Lx Ly N a b` is nonzero. -/
theorem znGroundBasis_ne_zero (Lx Ly N : ℕ) [NeZero Lx] [NeZero Ly] (a b : ZMod N) :
    znGroundBasis Lx Ly N a b ≠ 0 := fun hz ↦ by
  have h1 : (znGroundBasis Lx Ly N a b).ofLp (znSectorRep Lx Ly N a b) = 1 :=
    znGroundBasis_apply_of_mem ⟨0, znGaugeByPotential_zero _⟩
  have h0 := congr_arg (fun ψ : EuclideanSpace ℂ (ZnConfig Lx Ly N) ↦
    ψ.ofLp (znSectorRep Lx Ly N a b)) hz
  simp [h1] at h0

private lemma sector_eq_of_mem {Lx Ly N : ℕ} [NeZero Lx] [NeZero Ly] {a b : ZMod N}
    {v : ZnConfig Lx Ly N}
    (hv : ∃ φ : Fin Lx × Fin Ly → ZMod N, znGaugeByPotential φ (znSectorRep Lx Ly N a b) = v) :
    znLoopSumEh v = a ∧ znLoopSumEv v = b := by
  rcases hv with ⟨φ, rfl⟩
  exact ⟨(znLoopSumEh_znGaugeByPotential φ _).trans (znLoopSumEh_znSectorRep a b),
    (znLoopSumEv_znGaugeByPotential φ _).trans (znLoopSumEv_znSectorRep a b)⟩

/-- Distinct sectors `(a₁, b₁) ≠ (a₂, b₂)` give mutually orthogonal `znGroundBasis` vectors. -/
theorem znGroundBasis_pairwise_orthogonal (Lx Ly N : ℕ) [NeZero Lx] [NeZero Ly] [NeZero N]
    {a₁ b₁ a₂ b₂ : ZMod N} (hne : (a₁, b₁) ≠ (a₂, b₂)) :
    @inner ℂ _ _ (znGroundBasis Lx Ly N a₁ b₁) (znGroundBasis Lx Ly N a₂ b₂) = 0 := by
  rw [PiLp.inner_apply]
  refine Finset.sum_eq_zero fun v _ ↦ ?_
  by_cases h1 : ∃ φ, znGaugeByPotential φ (znSectorRep Lx Ly N a₁ b₁) = v
  · have h2 : ¬ ∃ φ, znGaugeByPotential φ (znSectorRep Lx Ly N a₂ b₂) = v := fun h2 ↦ hne <| by
      have ⟨ha1, hb1⟩ := sector_eq_of_mem h1
      have ⟨ha2, hb2⟩ := sector_eq_of_mem h2
      exact Prod.ext (ha1.symm.trans ha2) (hb1.symm.trans hb2)
    simp [znGroundBasis_apply_of_not_mem h2]
  · simp [znGroundBasis_apply_of_not_mem h1]

/-- **Topological Degeneracy ($N^2$ Linearly Independent Ground States)**: the family
`{znGroundBasis Lx Ly N p.1 p.2 | p : ZMod N × ZMod N}` is linearly independent over $\mathbb{C}$
(Section 8). -/
theorem znGroundBasis_linearIndependent (Lx Ly N : ℕ) [NeZero Lx] [NeZero Ly] [NeZero N] :
    LinearIndependent ℂ (fun p : ZMod N × ZMod N ↦ znGroundBasis Lx Ly N p.1 p.2) := by
  rw [Fintype.linearIndependent_iff]; intro c hc p
  have hval := congr_arg (fun ψ : EuclideanSpace ℂ (ZnConfig Lx Ly N) ↦
    ψ.ofLp (znSectorRep Lx Ly N p.1 p.2)) hc
  simp only [Finset.sum_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul,
    WithLp.ofLp_sum] at hval
  have hsingle : ∀ q ∈ (Finset.univ : Finset (ZMod N × ZMod N)),
      q ≠ p → c q * (znGroundBasis Lx Ly N q.1 q.2).ofLp (znSectorRep Lx Ly N p.1 p.2) = 0 := by
    intro q _ hqp
    have hnot : ¬ ∃ φ, znGaugeByPotential φ (znSectorRep Lx Ly N q.1 q.2) =
        znSectorRep Lx Ly N p.1 p.2 := fun h ↦ hqp <| by
      have ⟨ha, hb⟩ := sector_eq_of_mem h
      rw [znLoopSumEh_znSectorRep] at ha; rw [znLoopSumEv_znSectorRep] at hb
      exact Prod.ext ha.symm hb.symm
    simp [znGroundBasis_apply_of_not_mem hnot]
  rw [Finset.sum_eq_single p hsingle (fun h ↦ False.elim (h (Finset.mem_univ p))),
    znGroundBasis_apply_of_mem ⟨0, znGaugeByPotential_zero _⟩, mul_one] at hval
  exact hval

/-- **Complete Ground-Space Basis Expansion Theorem (Section 8)**: every $\mathbb{Z}_N$ quantum
double ground state $\psi$ equals the $N^2$-term expansion over `znGroundBasis`. -/
theorem isZnGroundState_eq_basis_expansion (Lx Ly N : ℕ) [NeZero Lx] [NeZero Ly] [NeZero N]
    {ψ : EuclideanSpace ℂ (ZnConfig Lx Ly N)} (hψ : IsZnGroundState Lx Ly N ψ) :
    ψ = ∑ p : ZMod N × ZMod N,
      ψ.ofLp (znSectorRep Lx Ly N p.1 p.2) • znGroundBasis Lx Ly N p.1 p.2 := by
  ext v; simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
  by_cases hflux : ∀ f : Fin Lx × Fin Ly, znFaceFluxSum f v = 0
  · obtain ⟨φ, hφ⟩ := zn_flux_free_gauge_orbit v hflux
    let p₀ : ZMod N × ZMod N := (znLoopSumEh v, znLoopSumEv v)
    have hmem : ∃ φ', znGaugeByPotential φ' (znSectorRep Lx Ly N p₀.1 p₀.2) = v := by
      refine ⟨-φ, ?_⟩
      rw [← hφ, znGaugeByPotential_add, neg_add_cancel, znGaugeByPotential_zero]
    have hamp : ψ.ofLp v = ψ.ofLp (znSectorRep Lx Ly N p₀.1 p₀.2) := by
      rw [← hφ, isZnGroundState_znGaugeByPotential hψ]
    have hrest : ∀ q ∈ (Finset.univ : Finset (ZMod N × ZMod N)),
        q ≠ p₀ → ψ.ofLp (znSectorRep Lx Ly N q.1 q.2) *
          (znGroundBasis Lx Ly N q.1 q.2).ofLp v = 0 := by
      intro q _ hqp
      have hnot : ¬ ∃ φ', znGaugeByPotential φ' (znSectorRep Lx Ly N q.1 q.2) = v := fun h ↦
        hqp <| by have ⟨ha, hb⟩ := sector_eq_of_mem h; exact Prod.ext ha.symm hb.symm
      simp [znGroundBasis_apply_of_not_mem hnot]
    rw [Finset.sum_eq_single p₀ hrest (fun h ↦ False.elim (h (Finset.mem_univ p₀))),
      znGroundBasis_apply_of_mem hmem, mul_one, hamp]
  · push Not at hflux; obtain ⟨f, hf⟩ := hflux
    have hψ0 : ψ.ofLp v = 0 := by
      have hfv := congr_arg (fun ϕ : EuclideanSpace ℂ (ZnConfig Lx Ly N) ↦ ϕ.ofLp v) (hψ.2 f)
      simp only [znFaceProjector_apply, hf, ↓reduceIte] at hfv; exact hfv.symm
    rw [hψ0]; symm; refine Finset.sum_eq_zero fun q _ ↦ ?_
    have hnot : ¬ ∃ φ, znGaugeByPotential φ (znSectorRep Lx Ly N q.1 q.2) = v := fun ⟨φ, hφ⟩ ↦
      hf (by rw [← hφ, znFaceFluxSum_znGaugeByPotential, znFaceFluxSum_znSectorRep])
    simp [znGroundBasis_apply_of_not_mem hnot]

end ZnGroundBasis

section ZnNonLocalRBM

/-- Non-local $\mathbb{Z}_N$ RBM wave function adding two non-local hidden $\mathbb{Z}_N$ qudits
coupled to `znLoopSumEh` and `znLoopSumEv` with biases `bx, by_ : ZMod N` (analogous to Figure 5;
Section 8). -/
noncomputable def znNonLocalBasisRbmWave (Lx Ly N : ℕ) [NeZero Lx] [NeZero Ly]
    (bx by_ : ZMod N) (v : ZnConfig Lx Ly N) : ℂ :=
  znHiddenQuditSum N (bx + znLoopSumEh v) * znHiddenQuditSum N (by_ + znLoopSumEv v) *
    znRbmWave Lx Ly N v

lemma znNonLocalBasisRbmWave_def (Lx Ly N : ℕ) [NeZero Lx] [NeZero Ly]
    (bx by_ : ZMod N) (v : ZnConfig Lx Ly N) :
    znNonLocalBasisRbmWave Lx Ly N bx by_ v =
      znHiddenQuditSum N (bx + znLoopSumEh v) * znHiddenQuditSum N (by_ + znLoopSumEv v) *
        znRbmWave Lx Ly N v := by
  unfold znNonLocalBasisRbmWave; rfl

/-- Quantum state $|\Psi_{\mathbb{Z}_N}^{\mathrm{NL}}(b_x, b_y)\rangle$ of the non-local
$\mathbb{Z}_N$ RBM with two loop-coupled hidden $\mathbb{Z}_N$ qudits (Section 8). -/
noncomputable def znNonLocalBasisRbmState (Lx Ly N : ℕ) [NeZero Lx] [NeZero Ly]
    (bx by_ : ZMod N) : EuclideanSpace ℂ (ZnConfig Lx Ly N) :=
  WithLp.toLp 2 (znNonLocalBasisRbmWave Lx Ly N bx by_)

@[simp] lemma znNonLocalBasisRbmState_apply (Lx Ly N : ℕ) [NeZero Lx] [NeZero Ly]
    (bx by_ : ZMod N) (v : ZnConfig Lx Ly N) :
    (znNonLocalBasisRbmState Lx Ly N bx by_).ofLp v =
      znNonLocalBasisRbmWave Lx Ly N bx by_ v := by
  unfold znNonLocalBasisRbmState; rfl

/-- **Exact Non-Local $\mathbb{Z}_N$ RBM Basis Correspondence (Section 8)**: coupling two hidden
$\mathbb{Z}_N$ qudits to `znLoopSumEh` and `znLoopSumEv` with biases $(b_x, b_y)$ yields
$N^{L_x L_y + 2} |-b_x, -b_y\rangle$. -/
theorem znNonLocalBasisRbmState_eq_smul_znGroundBasis (Lx Ly N : ℕ)
    [NeZero Lx] [NeZero Ly] [NeZero N] (bx by_ : ZMod N) :
    znNonLocalBasisRbmState Lx Ly N bx by_ =
      ((N : ℂ) ^ (Lx * Ly + 2)) • znGroundBasis Lx Ly N (-bx) (-by_) := by
  ext v; simp only [znNonLocalBasisRbmState_apply, znNonLocalBasisRbmWave, PiLp.smul_apply,
    smul_eq_mul, znRbmWave_eq_ite]
  by_cases hmem : ∃ φ : Fin Lx × Fin Ly → ZMod N,
      znGaugeByPotential φ (znSectorRep Lx Ly N (-bx) (-by_)) = v
  · obtain ⟨φ, rfl⟩ := hmem
    have hflux : ∀ f : Fin Lx × Fin Ly,
        znFaceFluxSum f (znGaugeByPotential φ (znSectorRep Lx Ly N (-bx) (-by_))) = 0 := fun f ↦ by
      rw [znFaceFluxSum_znGaugeByPotential, znFaceFluxSum_znSectorRep]
    have hh : znLoopSumEh (znGaugeByPotential φ (znSectorRep Lx Ly N (-bx) (-by_))) = -bx := by
      rw [znLoopSumEh_znGaugeByPotential, znLoopSumEh_znSectorRep]
    have hv : znLoopSumEv (znGaugeByPotential φ (znSectorRep Lx Ly N (-bx) (-by_))) = -by_ := by
      rw [znLoopSumEv_znGaugeByPotential, znLoopSumEv_znSectorRep]
    rw [znGroundBasis_apply_of_mem ⟨φ, rfl⟩, hh, hv, add_neg_cancel, add_neg_cancel,
      znHiddenQuditSum_eq]
    simp only [↓reduceIte, hflux, forall_const, mul_one]
    ring
  · rw [znGroundBasis_apply_of_not_mem hmem, mul_zero]
    by_cases hflux : ∀ f : Fin Lx × Fin Ly, znFaceFluxSum f v = 0
    · obtain ⟨φ, hφ⟩ := zn_flux_free_gauge_orbit v hflux
      have hne : bx + znLoopSumEh v ≠ 0 ∨ by_ + znLoopSumEv v ≠ 0 := by
        by_contra hall; push Not at hall
        apply hmem; refine ⟨-φ, ?_⟩
        rw [show -bx = znLoopSumEh v from (add_eq_zero_iff_neg_eq.mp hall.1),
          show -by_ = znLoopSumEv v from (add_eq_zero_iff_neg_eq.mp hall.2), ← hφ,
          znGaugeByPotential_add, neg_add_cancel, znGaugeByPotential_zero]
      rcases hne with h1 | h2
      · simp [znHiddenQuditSum_eq, h1]
      · simp [znHiddenQuditSum_eq, h2]
    · rw [ite_eq_right_iff.mpr fun hall ↦ False.elim (hflux hall), mul_zero]

/-- Every logical $\mathbb{Z}_N$ ground-state basis vector $|a, b\rangle$ is explicitly realized
by the non-local $\mathbb{Z}_N$ RBM with biases $(-a, -b)$ (Section 8). -/
theorem znNonLocalBasisRbmState_realizes_basis (Lx Ly N : ℕ)
    [NeZero Lx] [NeZero Ly] [NeZero N] (a b : ZMod N) :
    ((N : ℂ) ^ (Lx * Ly + 2))⁻¹ • znNonLocalBasisRbmState Lx Ly N (-a) (-b) =
      znGroundBasis Lx Ly N a b := by
  rw [znNonLocalBasisRbmState_eq_smul_znGroundBasis, neg_neg, neg_neg, smul_smul,
    inv_mul_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne N))), one_smul]

/-- For every choice of non-local loop biases $(b_x, b_y) \in \mathbb{Z}_N^2$,
`znNonLocalBasisRbmState` is an exact $\mathbb{Z}_N$ quantum double ground state (Section 8). -/
theorem znNonLocalBasisRbmState_isZnGroundState (Lx Ly N : ℕ)
    [NeZero Lx] [NeZero Ly] [NeZero N] (bx by_ : ZMod N) :
    IsZnGroundState Lx Ly N (znNonLocalBasisRbmState Lx Ly N bx by_) := by
  rw [znNonLocalBasisRbmState_eq_smul_znGroundBasis]
  have hgs := znGroundBasis_isZnGroundState Lx Ly N (-bx) (-by_)
  exact ⟨fun v g ↦ by rw [map_smul, hgs.1 v g], fun f ↦ by rw [map_smul, hgs.2 f]⟩

end ZnNonLocalRBM

end

end Papers.arxiv_2407_01451
