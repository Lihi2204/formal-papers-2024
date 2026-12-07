module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matias Vistnes, Vijay Venu Vadlamudi,
   Oddbjørn Gjerde, "A Fast and Scalable Iterative Solution of a Socio-Economic
   Security-Constrained Optimal Power Flow with Two-Stage Post-Contingency Control",
   arXiv:2407.14124 (v1), https://arxiv.org/abs/2407.14124. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ElectricalNetwork.SusceptancePTDF
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# DC Power Flow, Network Connectivity, and Single-Branch Contingencies

Formalizes the DC power flow network model, reference-bus susceptance Laplacian reduction, Power
Transfer Distribution Factor (PTDF) operators, graph-connectivity characterization of susceptance
nonsingularity and positive definiteness, single-branch contingency rank-one updates, direct linear
contingency power flow methods (Methods II and IV), single-outage radial islanding harmonicity, and
concrete multi-bus benchmark networks under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2407_14124.PowerGrid`: directed transmission grid with positive branch reactances
  and designated reference (slack) bus `refBus`.
- `PowerGrid.fullConnectivityMatrix`, `PowerGrid.connectivityMatrix`,
  `PowerGrid.diagSusceptanceMatrix`, `PowerGrid.lineSusceptance`, `PowerGrid.fullSusceptanceMatrix`,
  `PowerGrid.susceptanceMatrix`, `PowerGrid.invSusceptanceMatrix`,
  `PowerGrid.liftedInvSusceptanceMatrix`, `PowerGrid.reducedPTDFMatrix`, `PowerGrid.ptdfMatrix`:
  pre-contingency DC power flow and PTDF operators with `susceptanceMatrix_eq_connectivity_mul`.
- `activeGraphFor`, `PowerGrid.activeGraph`, `PowerGrid.IsRefConnected`,
  `PowerGrid.posDef_susceptanceMatrix_of_isRefConnected`,
  `PowerGrid.isUnit_susceptanceMatrix_iff_isRefConnected`: exact equivalence between reference-bus
  reachability, nonsingularity, and positive definiteness of the reduced susceptance matrix.
- `PowerGrid.contSusceptance`, `PowerGrid.contSusceptanceMatrix`, `PowerGrid.branchIncidenceVec`,
  `PowerGrid.contSusceptanceMatrix_eq_sub_vecMulVec`,
  `PowerGrid.isUnit_contSusceptanceMatrix_iff_isPostRefConnected`, `PowerGrid.method2Angles`,
  `PowerGrid.method2Flows`, `PowerGrid.method4PTDFRow`: single-branch contingency matrices,
  rank-one Laplacian modification, post-contingency connectivity equivalence, and Methods II and IV.
- `PowerGrid.isPostRefReachable_fromNode_iff_not_toNode`,
  `PowerGrid.exists_bridge_endpoints_of_not_isPostRefConnected`,
  `PowerGrid.liftedInv_fromNode_eq_toNode_of_islanded`,
  `PowerGrid.contFullSusceptanceMatrix_mulVec_liftedInv_of_islanded`,
  `PowerGrid.contLineSusceptance_mulVec_liftedInv_eq_ptdf_of_islanded`: single-outage system
  separation topology and exact pre-contingency inverse recovery on islanded injections.
- `twoBusGrid`, `triangleGrid`, `fourBusLoopRadialGrid`: concrete multi-bus benchmark networks.

## Source correspondence

Formalizes Section III and Subsection III-B.1 of Matias Vistnes, Vijay Venu Vadlamudi, and Oddbjørn
Gjerde, `arXiv:2407.14124v1`: pre-contingency DC power flow and PTDFs (Eqs. (7)--(10)),
post-contingency DC power flow and Methods II/IV (Eqs. (11)--(14) and III-B.2), and
single-outage radial system separation (III-B.2, p. 3, and III-C, p. 4).

## Formalization Notes

- In `arXiv:2407.14124v1`, Eq. (14) writes $\bm{\varphi}^k[m,:] = \bm{H}^k \setminus
  (\bm{\Phi}^k[m,:] \cdot \bm{\Psi}^k)$. Since $\bm{\Phi}^k$ has size $B \times (N - 1)$ while
  $\bm{\Psi}^k$ has size $B \times B$, right-multiplying the $(N - 1)$-row $\bm{\Phi}^k[m,:]$ by
  $\bm{\Psi}^k$ is only dimensionally compatible when $B = N - 1$. Using the product order
  $(\bm{\Psi}^k \cdot \bm{\Phi}^k)[m,:]^\mathsf{T} = \Psi^k_{m,m} (\bm{\Phi}^k[m,:])^\mathsf{T}$ in
  `PowerGrid.method4PTDFRow` yields an $(N - 1)$-vector whose $\bm{H}^k$-solve recovers row $m$ of
  $\bm{\varphi}^k = \bm{\Psi}^k \bm{\Phi}^k (\bm{H}^k)^{-1}$ via symmetry of $(\bm{H}^k)^{-1}$
  (`PowerGrid.method4PTDFRow_eq_contReducedPTDFMatrix_row`).
-/

public section

open Matrix

namespace Papers.arxiv_2407_14124

/-! ### 1. Undirected Active-Branch Graphs and Weighted Laplacian Positivity Helpers -/

section GraphHelpers

variable {V E : Type*}

/-- Undirected simple graph on `V` whose edges are distinct vertices joined by an active branch. -/
@[expose] def activeGraphFor (fromNode toNode : E → V) (active : E → Prop) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ l : E, active l ∧
    ((fromNode l = u ∧ toNode l = v) ∨ (fromNode l = v ∧ toNode l = u))
  symm := by
    refine ⟨fun u v h ↦ ⟨h.1.symm, ?_⟩⟩
    obtain ⟨l, hact, hdir⟩ := h.2; exact ⟨l, hact, hdir.symm⟩
  loopless := by exact ⟨fun u h ↦ h.1 rfl⟩
theorem activeGraphFor_def (fromNode toNode : E → V) (active : E → Prop) :
    activeGraphFor fromNode toNode active =
      ⟨fun u v ↦ u ≠ v ∧ ∃ l : E, active l ∧
          ((fromNode l = u ∧ toNode l = v) ∨ (fromNode l = v ∧ toNode l = u)),
        (activeGraphFor fromNode toNode active).symm,
        (activeGraphFor fromNode toNode active).loopless⟩ := rfl
@[simp, grind =] theorem activeGraphFor_adj (fromNode toNode : E → V) (active : E → Prop)
    (u v : V) : (activeGraphFor fromNode toNode active).Adj u v ↔
      u ≠ v ∧ ∃ l : E, active l ∧
        ((fromNode l = u ∧ toNode l = v) ∨ (fromNode l = v ∧ toNode l = u)) := Iff.rfl

/-- Any active non-loop branch makes its sending and receiving endpoints adjacent. -/
theorem activeGraphFor_adj_of_ne {fromNode toNode : E → V} {active : E → Prop} {l : E}
    (hact : active l) (hne : fromNode l ≠ toNode l) :
    (activeGraphFor fromNode toNode active).Adj (fromNode l) (toNode l) :=
  ⟨hne, l, hact, Or.inl ⟨rfl, rfl⟩⟩

private lemma activeGraphFor_congr {fromNode toNode : E → V} {p q : E → Prop}
    (hpq : ∀ l, p l ↔ q l) :
    activeGraphFor fromNode toNode p = activeGraphFor fromNode toNode q := by ext u v; simp [hpq]

private lemma sum_univ_eq_sum_subtype_ne [Fintype V] [DecidableEq V] (s : V) (f : V → ℝ)
    (hs : f s = 0) : ∑ v : V, f v = ∑ u : {v : V // v ≠ s}, f u.1 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s), hs, zero_add]
  exact Finset.sum_subtype (Finset.univ.erase s) (p := (· ≠ s)) (fun x ↦ by simp) f

private lemma dotProduct_slackReduced_busSusceptance [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] (fromNode toNode : E → V) (w : E → ℝ) (s : V) (x : {v : V // v ≠ s} → ℝ) :
    let θ : V → ℝ := fun v ↦ if hv : v ≠ s then x ⟨v, hv⟩ else 0
    x ⬝ᵥ (ElectricalNetwork.slackReducedMatrix
        (ElectricalNetwork.busSusceptanceMatrix fromNode toNode w) s *ᵥ x) =
      ∑ l : E, w l * (θ (fromNode l) - θ (toNode l)) ^ 2 := by
  intro θ
  set B := ElectricalNetwork.busSusceptanceMatrix fromNode toNode w
  have hθs : θ s = 0 := by simp [θ]
  have hθu : ∀ u : {v : V // v ≠ s}, θ u.1 = x u := fun u ↦ by simp [θ, u.2]
  have hmul : ∀ u : {v : V // v ≠ s},
      (ElectricalNetwork.slackReducedMatrix B s *ᵥ x) u = (B *ᵥ θ) u.1 := fun u ↦ by
    simp only [mulVec, dotProduct, ElectricalNetwork.slackReducedMatrix_apply]
    rw [sum_univ_eq_sum_subtype_ne s (fun v ↦ B u.1 v * θ v) (by simp [hθs])]
    exact Finset.sum_congr rfl fun w' _ ↦ by rw [hθu w']
  calc
    x ⬝ᵥ (ElectricalNetwork.slackReducedMatrix B s *ᵥ x)
        = ∑ u : {v : V // v ≠ s}, θ u.1 * (B *ᵥ θ) u.1 := by
          simp only [dotProduct]; exact Finset.sum_congr rfl fun u _ ↦ by rw [hθu u, hmul u]
    _ = θ ⬝ᵥ (B *ᵥ θ) := by
          rw [dotProduct, sum_univ_eq_sum_subtype_ne s (fun v ↦ θ v * (B *ᵥ θ) v) (by simp [hθs])]
    _ = ∑ l : E, w l * (θ (fromNode l) - θ (toNode l)) ^ 2 :=
          ElectricalNetwork.dotProduct_busSusceptanceMatrix_mulVec fromNode toNode w θ

private lemma posDef_slackReduced_of_reachable [Finite V] [Fintype E] [DecidableEq V]
    [DecidableEq E] {fromNode toNode : E → V} {w : E → ℝ} (hw : ∀ l, 0 ≤ w l) {s : V}
    (hreach : ∀ v : V, (activeGraphFor fromNode toNode (fun e ↦ 0 < w e)).Reachable s v) :
    (ElectricalNetwork.slackReducedMatrix
      (ElectricalNetwork.busSusceptanceMatrix fromNode toNode w) s).PosDef := by
  have := Fintype.ofFinite V
  have hsymm : (ElectricalNetwork.slackReducedMatrix
      (ElectricalNetwork.busSusceptanceMatrix fromNode toNode w) s).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr <| ElectricalNetwork.isSymm_slackReducedMatrix
      (ElectricalNetwork.isSymm_busSusceptanceMatrix fromNode toNode w) s
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun x hx ↦ ?_
  change 0 < x ⬝ᵥ (ElectricalNetwork.slackReducedMatrix
    (ElectricalNetwork.busSusceptanceMatrix fromNode toNode w) s *ᵥ x)
  let θ : V → ℝ := fun v ↦ if hv : v ≠ s then x ⟨v, hv⟩ else 0
  have hquad := dotProduct_slackReduced_busSusceptance fromNode toNode w s x
  change x ⬝ᵥ (ElectricalNetwork.slackReducedMatrix
    (ElectricalNetwork.busSusceptanceMatrix fromNode toNode w) s *ᵥ x) =
    ∑ l : E, w l * (θ (fromNode l) - θ (toNode l)) ^ 2 at hquad
  rw [hquad]
  have hnonneg : ∀ e ∈ (Finset.univ : Finset E),
      0 ≤ w e * (θ (fromNode e) - θ (toNode e)) ^ 2 := fun e _ ↦ mul_nonneg (hw e) (sq_nonneg _)
  refine lt_of_le_of_ne (Finset.sum_nonneg hnonneg) fun hzero ↦ hx ?_
  have hedge : ∀ l : E, 0 < w l → θ (fromNode l) = θ (toNode l) := fun l hwl ↦ by
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hzero.symm l (Finset.mem_univ l)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hterm).resolve_left hwl.ne'))
  have hadj_eq : ∀ {a b : V},
      (activeGraphFor fromNode toNode (fun e ↦ 0 < w e)).Adj a b → θ a = θ b := by
    rintro a b ⟨_, l, hwl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact hedge l hwl
    · exact (hedge l hwl).symm
  have hθ_zero : ∀ v : V, θ v = 0 := fun v ↦ by
    have hrt := (SimpleGraph.reachable_iff_reflTransGen s v).mp (hreach v)
    induction hrt with
    | refl => simp [θ]
    | tail _ hadj ih => exact (hadj_eq hadj).symm.trans ih
  ext u; simpa [θ, u.2] using hθ_zero u.1

private lemma reachable_of_isUnit_slackReduced [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] {fromNode toNode : E → V} {w : E → ℝ} (hw : ∀ l, 0 ≤ w l) {s : V}
    (hunit : IsUnit (ElectricalNetwork.slackReducedMatrix
      (ElectricalNetwork.busSusceptanceMatrix fromNode toNode w) s)) :
    ∀ v : V, (activeGraphFor fromNode toNode (fun e ↦ 0 < w e)).Reachable s v := by
  classical
  set Γ := activeGraphFor fromNode toNode (fun e ↦ 0 < w e)
  by_contra hnot; push Not at hnot; obtain ⟨v₀, hv₀⟩ := hnot
  have hv₀_ne : v₀ ≠ s := fun h ↦ hv₀ (h.symm ▸ SimpleGraph.Reachable.refl s)
  let θ : V → ℝ := fun v ↦ if Γ.Reachable s v then 0 else 1
  let x : {v : V // v ≠ s} → ℝ := fun u ↦ θ u.1
  have hx_ne : x ≠ 0 := fun h ↦ by
    have h1 : x ⟨v₀, hv₀_ne⟩ = 0 := congrFun h ⟨v₀, hv₀_ne⟩
    simp only [x, θ, ite_eq_left_iff, one_ne_zero, imp_false, not_not] at h1; exact hv₀ h1
  have hθs : θ s = 0 := by simp [θ]
  have hBθ : ElectricalNetwork.busSusceptanceMatrix fromNode toNode w *ᵥ θ = 0 := by
    ext n; rw [Pi.zero_apply, ElectricalNetwork.busSusceptanceMatrix_mulVec_apply]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    rcases eq_or_lt_of_le (hw l) with hwl0 | hwl_pos
    · simp [← hwl0]
    · by_cases hloop : fromNode l = toNode l
      · simp [hloop]
      · have hadj : Γ.Adj (fromNode l) (toNode l) := activeGraphFor_adj_of_ne hwl_pos hloop
        have hiff : Γ.Reachable s (fromNode l) ↔ Γ.Reachable s (toNode l) :=
          ⟨fun h ↦ h.trans hadj.reachable, fun h ↦ h.trans hadj.symm.reachable⟩
        by_cases hr : Γ.Reachable s (fromNode l)
        · simp [θ, hr, hiff.mp hr]
        · have hr' : ¬ Γ.Reachable s (toNode l) := fun h ↦ hr (hiff.mpr h)
          simp [θ, hr, hr']
  have hRx : ElectricalNetwork.slackReducedMatrix
      (ElectricalNetwork.busSusceptanceMatrix fromNode toNode w) s *ᵥ x = 0 := by
    ext u; have hu := congrFun hBθ u.1
    rw [Pi.zero_apply, mulVec, dotProduct, sum_univ_eq_sum_subtype_ne s
      (fun v ↦ ElectricalNetwork.busSusceptanceMatrix fromNode toNode w u.1 v * θ v)
      (by simp [hθs])] at hu
    exact hu
  exact hx_ne (Matrix.mulVec_injective_of_isUnit hunit (by rw [hRx, mulVec_zero]))

end GraphHelpers

/-! ### 2. `PowerGrid` and Pre-Contingency DC Power Flow Matrices -/

/-- A DC transmission power network on bus type `V` and directed branch type `E`, equipped with
strictly positive branch reactances and a designated reference (slack) bus `refBus`. -/
@[ext]
structure PowerGrid (V E : Type*) where
  /-- Sending-end bus of each directed branch. -/
  fromNode : E → V
  /-- Receiving-end bus of each directed branch. -/
  toNode : E → V
  /-- Series reactance $x_l > 0$ of each branch $l$. -/
  reactance : E → ℝ
  /-- Reference (slack) bus where voltage phase angle is fixed to zero. -/
  refBus : V
  /-- Every branch has strictly positive series reactance. -/
  reactance_pos : ∀ l : E, 0 < reactance l

namespace PowerGrid

section Basic

variable {V E : Type*}

/-- Subtype of non-reference buses `{v : V // v ≠ G.refBus}`. -/
abbrev NonRefBus (G : PowerGrid V E) : Type _ := {v : V // v ≠ G.refBus}
theorem NonRefBus_def (G : PowerGrid V E) : G.NonRefBus = {v : V // v ≠ G.refBus} := rfl

/-- Every branch reactance in a `PowerGrid` is nonzero. -/
theorem reactance_ne_zero (G : PowerGrid V E) (l : E) : G.reactance l ≠ 0 :=
  (G.reactance_pos l).ne'

/-- Branch susceptance $b_l = x_l^{-1}$ of branch $l$. -/
@[expose] noncomputable def susceptance (G : PowerGrid V E) (l : E) : ℝ := (G.reactance l)⁻¹
theorem susceptance_def (G : PowerGrid V E) : G.susceptance = fun l ↦ (G.reactance l)⁻¹ := rfl
@[simp, grind =] theorem susceptance_apply (G : PowerGrid V E) (l : E) :
    G.susceptance l = (G.reactance l)⁻¹ := rfl

/-- Every branch susceptance is strictly positive. -/
theorem susceptance_pos (G : PowerGrid V E) (l : E) : 0 < G.susceptance l :=
  inv_pos.mpr (G.reactance_pos l)

/-- Every branch susceptance is nonnegative. -/
theorem susceptance_nonneg (G : PowerGrid V E) (l : E) : 0 ≤ G.susceptance l :=
  (G.susceptance_pos l).le

/-- Every branch susceptance is nonzero. -/
theorem susceptance_ne_zero (G : PowerGrid V E) (l : E) : G.susceptance l ≠ 0 :=
  (G.susceptance_pos l).ne'

/-- Multiplying branch reactance by branch susceptance yields `1`. -/
@[grind =] theorem reactance_mul_susceptance (G : PowerGrid V E) (l : E) :
    G.reactance l * G.susceptance l = 1 := mul_inv_cancel₀ (G.reactance_ne_zero l)

/-- Multiplying branch susceptance by branch reactance yields `1`. -/
@[grind =] theorem susceptance_mul_reactance (G : PowerGrid V E) (l : E) :
    G.susceptance l * G.reactance l = 1 := inv_mul_cancel₀ (G.reactance_ne_zero l)

end Basic

section PreContingencyMatrices

variable {V E : Type*}

/-- Full branch--bus connectivity matrix $\bm{\Phi}_{\mathrm{full}} \in \mathbb{R}^{E \times V}$,
with `+1` at `fromNode l`, `-1` at `toNode l` when `fromNode l ≠ toNode l`, and `0` elsewhere. -/
@[expose] def fullConnectivityMatrix [DecidableEq V] (G : PowerGrid V E) : Matrix E V ℝ :=
  -(ElectricalNetwork.directedIncidenceMatrix G.fromNode G.toNode)ᵀ
theorem fullConnectivityMatrix_def [DecidableEq V] (G : PowerGrid V E) :
    G.fullConnectivityMatrix =
      -(ElectricalNetwork.directedIncidenceMatrix G.fromNode G.toNode)ᵀ := rfl
@[simp, grind =] theorem fullConnectivityMatrix_apply [DecidableEq V] (G : PowerGrid V E)
    (l : E) (n : V) : G.fullConnectivityMatrix l n =
      (if n = G.fromNode l then (1 : ℝ) else 0) - (if n = G.toNode l then 1 else 0) := by
  rw [fullConnectivityMatrix_def, Matrix.neg_apply, Matrix.transpose_apply,
    ElectricalNetwork.directedIncidenceMatrix_apply, neg_sub]

/-- At the sending-end bus of a non-loop branch, `fullConnectivityMatrix` equals `1`. -/
theorem fullConnectivityMatrix_apply_fromNode [DecidableEq V] (G : PowerGrid V E) {l : E}
    (hne : G.fromNode l ≠ G.toNode l) : G.fullConnectivityMatrix l (G.fromNode l) = 1 := by
  rw [G.fullConnectivityMatrix_apply]; simp [hne]

/-- At the receiving-end bus of a non-loop branch, `fullConnectivityMatrix` equals `-1`. -/
theorem fullConnectivityMatrix_apply_toNode [DecidableEq V] (G : PowerGrid V E) {l : E}
    (hne : G.fromNode l ≠ G.toNode l) : G.fullConnectivityMatrix l (G.toNode l) = -1 := by
  rw [G.fullConnectivityMatrix_apply]; simp [hne.symm]

/-- Outside the endpoints of branch `l`, `fullConnectivityMatrix` vanishes. -/
theorem fullConnectivityMatrix_apply_of_ne [DecidableEq V] (G : PowerGrid V E) {l : E} {n : V}
    (hfrom : n ≠ G.fromNode l) (hto : n ≠ G.toNode l) : G.fullConnectivityMatrix l n = 0 := by
  rw [G.fullConnectivityMatrix_apply]; simp [hfrom, hto]

/-- Multiplying `fullConnectivityMatrix` by full bus angles computes branch angle differences. -/
theorem fullConnectivityMatrix_mulVec_apply [Fintype V] [DecidableEq V] (G : PowerGrid V E)
    (θ : V → ℝ) (l : E) :
    (G.fullConnectivityMatrix *ᵥ θ) l = θ (G.fromNode l) - θ (G.toNode l) := by
  rw [G.fullConnectivityMatrix_def, Matrix.neg_mulVec, Pi.neg_apply,
    ElectricalNetwork.directedIncidenceMatrix_transpose_mulVec_apply, neg_sub]

/-- Reference-reduced branch--bus connectivity matrix $\bm{\Phi}$ on non-reference buses. -/
@[expose]
def connectivityMatrix [DecidableEq V] (G : PowerGrid V E) : Matrix E {v : V // v ≠ G.refBus} ℝ :=
  G.fullConnectivityMatrix.submatrix id Subtype.val
theorem connectivityMatrix_def [DecidableEq V] (G : PowerGrid V E) :
    G.connectivityMatrix = G.fullConnectivityMatrix.submatrix id Subtype.val := rfl
@[simp, grind =] theorem connectivityMatrix_apply [DecidableEq V] (G : PowerGrid V E) (l : E)
    (u : {v : V // v ≠ G.refBus}) : G.connectivityMatrix l u = G.fullConnectivityMatrix l u.1 := rfl

/-- Diagonal branch susceptance matrix $\bm{\Psi} = \mathrm{diag}(b)$. -/
@[expose]
noncomputable def diagSusceptanceMatrix [DecidableEq E] (G : PowerGrid V E) : Matrix E E ℝ :=
  Matrix.diagonal G.susceptance
theorem diagSusceptanceMatrix_def [DecidableEq E] (G : PowerGrid V E) :
    G.diagSusceptanceMatrix = Matrix.diagonal G.susceptance := rfl
@[simp, grind =] theorem diagSusceptanceMatrix_apply [DecidableEq E] (G : PowerGrid V E)
    (l m : E) : G.diagSusceptanceMatrix l m = if l = m then G.susceptance l else 0 :=
  Matrix.diagonal_apply G.susceptance l m

variable [Fintype E] [DecidableEq V] [DecidableEq E]

/-- Full branch susceptance matrix $\bm{\Psi} \bm{\Phi}_{\mathrm{full}} \in \mathbb{R}^{E \times V}$
mapping full bus angles to directed DC branch flows. -/
@[expose] noncomputable def lineSusceptance (G : PowerGrid V E) : Matrix E V ℝ :=
  ElectricalNetwork.lineSusceptanceMatrix G.fromNode G.toNode G.susceptance
theorem lineSusceptance_def (G : PowerGrid V E) :
    G.lineSusceptance =
      ElectricalNetwork.lineSusceptanceMatrix G.fromNode G.toNode G.susceptance := rfl
@[simp, grind =] theorem lineSusceptance_apply (G : PowerGrid V E) (l : E) (n : V) :
    G.lineSusceptance l n = G.susceptance l * G.fullConnectivityMatrix l n := by
  rw [lineSusceptance_def, ElectricalNetwork.lineSusceptanceMatrix_apply,
    fullConnectivityMatrix_apply]

/-- Matrix factorization `G.lineSusceptance = G.diagSusceptanceMatrix * G.fullConnectivityMatrix`.
-/
theorem lineSusceptance_eq_mul (G : PowerGrid V E) :
    G.lineSusceptance = G.diagSusceptanceMatrix * G.fullConnectivityMatrix := by
  rw [G.lineSusceptance_def, ElectricalNetwork.lineSusceptanceMatrix_def, diagSusceptanceMatrix_def,
    fullConnectivityMatrix_def]

/-- Restricting `lineSusceptance` to non-reference columns gives
`G.diagSusceptanceMatrix * G.connectivityMatrix`. -/
theorem lineSusceptance_submatrix_eq (G : PowerGrid V E) :
    G.lineSusceptance.submatrix id Subtype.val =
      G.diagSusceptanceMatrix * G.connectivityMatrix := by
  ext l u; simp [G.lineSusceptance_eq_mul, Matrix.mul_apply]

/-- Directed DC power flow on branch `l` induced by full bus voltage angles `θ`. -/
theorem lineSusceptance_mulVec_apply [Fintype V] (G : PowerGrid V E) (θ : V → ℝ) (l : E) :
    (G.lineSusceptance *ᵥ θ) l = G.susceptance l * (θ (G.fromNode l) - θ (G.toNode l)) := by
  rw [lineSusceptance_def]
  exact ElectricalNetwork.lineSusceptanceMatrix_mulVec_apply G.fromNode G.toNode G.susceptance θ l

/-- Full bus susceptance Laplacian $\bm{B}_{\mathrm{bus}} \in \mathbb{R}^{V \times V}$. -/
@[expose] noncomputable def fullSusceptanceMatrix (G : PowerGrid V E) : Matrix V V ℝ :=
  ElectricalNetwork.busSusceptanceMatrix G.fromNode G.toNode G.susceptance
theorem fullSusceptanceMatrix_def (G : PowerGrid V E) :
    G.fullSusceptanceMatrix =
      ElectricalNetwork.busSusceptanceMatrix G.fromNode G.toNode G.susceptance := rfl

/-- Factorization `G.fullSusceptanceMatrix = G.fullConnectivityMatrixᵀ * G.diagSusceptanceMatrix *
G.fullConnectivityMatrix`. -/
theorem fullSusceptanceMatrix_eq_connectivity_mul (G : PowerGrid V E) :
    G.fullSusceptanceMatrix =
      G.fullConnectivityMatrixᵀ * G.diagSusceptanceMatrix * G.fullConnectivityMatrix := by
  rw [G.fullSusceptanceMatrix_def, ElectricalNetwork.busSusceptanceMatrix_eq_incidence_mul,
    fullConnectivityMatrix_def, diagSusceptanceMatrix_def, Matrix.transpose_neg,
    Matrix.transpose_transpose, Matrix.neg_mul, Matrix.mul_neg, Matrix.neg_mul, neg_neg]

@[simp, grind =] theorem fullSusceptanceMatrix_apply (G : PowerGrid V E) (n m : V) :
    G.fullSusceptanceMatrix n m =
      ∑ l : E, G.fullConnectivityMatrix l n * (G.susceptance l * G.fullConnectivityMatrix l m) := by
  rw [fullSusceptanceMatrix_eq_connectivity_mul, Matrix.mul_assoc, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun l _ ↦ by
    rw [Matrix.transpose_apply, diagSusceptanceMatrix_def, Matrix.diagonal_mul]

/-- Symmetry of the full bus susceptance matrix. -/
theorem isSymm_fullSusceptanceMatrix (G : PowerGrid V E) : G.fullSusceptanceMatrix.IsSymm :=
  ElectricalNetwork.isSymm_busSusceptanceMatrix G.fromNode G.toNode G.susceptance

/-- Reference-reduced bus susceptance matrix $\bm{H}$ on non-reference buses. -/
@[expose] noncomputable def susceptanceMatrix (G : PowerGrid V E) :
    Matrix {v : V // v ≠ G.refBus} {v : V // v ≠ G.refBus} ℝ :=
  ElectricalNetwork.slackReducedMatrix G.fullSusceptanceMatrix G.refBus
theorem susceptanceMatrix_def (G : PowerGrid V E) :
    G.susceptanceMatrix =
      ElectricalNetwork.slackReducedMatrix G.fullSusceptanceMatrix G.refBus := rfl
@[simp, grind =] theorem susceptanceMatrix_apply (G : PowerGrid V E)
    (u w : {v : V // v ≠ G.refBus}) : G.susceptanceMatrix u w = G.fullSusceptanceMatrix u.1 w.1 :=
  rfl

/-- Exact reduced susceptance factorization $\bm{H} = \bm{\Phi}^\mathsf{T} \bm{\Psi} \bm{\Phi}$. -/
theorem susceptanceMatrix_eq_connectivity_mul (G : PowerGrid V E) :
    G.susceptanceMatrix =
      G.connectivityMatrixᵀ * G.diagSusceptanceMatrix * G.connectivityMatrix := by
  ext u w
  rw [G.susceptanceMatrix_apply, fullSusceptanceMatrix_apply, Matrix.mul_assoc, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Matrix.transpose_apply, connectivityMatrix_apply, diagSusceptanceMatrix_def,
    Matrix.diagonal_mul]; rfl

/-- Symmetry of the reduced susceptance matrix $\bm{H}$. -/
theorem isSymm_susceptanceMatrix (G : PowerGrid V E) : G.susceptanceMatrix.IsSymm :=
  ElectricalNetwork.isSymm_slackReducedMatrix G.isSymm_fullSusceptanceMatrix G.refBus

variable [Fintype V]

/-- Inverse reduced susceptance matrix $\bm{X} = \bm{H}^{-1}$ on non-reference buses. -/
@[expose] noncomputable def invSusceptanceMatrix (G : PowerGrid V E) :
    Matrix {v : V // v ≠ G.refBus} {v : V // v ≠ G.refBus} ℝ := G.susceptanceMatrix⁻¹
theorem invSusceptanceMatrix_def (G : PowerGrid V E) :
    G.invSusceptanceMatrix = G.susceptanceMatrix⁻¹ := rfl
@[simp, grind =] theorem invSusceptanceMatrix_apply (G : PowerGrid V E)
    (u w : {v : V // v ≠ G.refBus}) : G.invSusceptanceMatrix u w = G.susceptanceMatrix⁻¹ u w := rfl

/-- Symmetry of the inverse reduced susceptance matrix $\bm{X}$. -/
theorem isSymm_invSusceptanceMatrix (G : PowerGrid V E) : G.invSusceptanceMatrix.IsSymm :=
  G.isSymm_susceptanceMatrix.inv

/-- Zero-padded lift of $\bm{X} = \bm{H}^{-1}$ to all buses $V \times V$. -/
@[expose] noncomputable def liftedInvSusceptanceMatrix (G : PowerGrid V E) : Matrix V V ℝ :=
  ElectricalNetwork.slackLiftMatrix G.refBus G.invSusceptanceMatrix
theorem liftedInvSusceptanceMatrix_def (G : PowerGrid V E) :
    G.liftedInvSusceptanceMatrix =
      ElectricalNetwork.slackLiftMatrix G.refBus G.invSusceptanceMatrix := rfl
@[simp, grind =] theorem liftedInvSusceptanceMatrix_apply (G : PowerGrid V E) (i j : V) :
    G.liftedInvSusceptanceMatrix i j =
      if hi : i ≠ G.refBus then
        if hj : j ≠ G.refBus then G.invSusceptanceMatrix ⟨i, hi⟩ ⟨j, hj⟩ else 0
      else 0 := by rw [liftedInvSusceptanceMatrix_def, ElectricalNetwork.slackLiftMatrix_apply]

/-- Every entry in the reference-bus row of `liftedInvSusceptanceMatrix` vanishes. -/
theorem liftedInvSusceptanceMatrix_refBus_left (G : PowerGrid V E) (j : V) :
    G.liftedInvSusceptanceMatrix G.refBus j = 0 := by
  rw [G.liftedInvSusceptanceMatrix_apply]; simp

/-- Every entry in the reference-bus column of `liftedInvSusceptanceMatrix` vanishes. -/
theorem liftedInvSusceptanceMatrix_refBus_right (G : PowerGrid V E) (i : V) :
    G.liftedInvSusceptanceMatrix i G.refBus = 0 := by
  rw [G.liftedInvSusceptanceMatrix_apply]; simp

/-- Symmetry of the zero-padded lifted inverse susceptance matrix. -/
theorem isSymm_liftedInvSusceptanceMatrix (G : PowerGrid V E) :
    G.liftedInvSusceptanceMatrix.IsSymm := by
  rw [Matrix.IsSymm, liftedInvSusceptanceMatrix_def, ElectricalNetwork.slackLiftMatrix_transpose,
    G.isSymm_invSusceptanceMatrix.eq]

/-- Reference-reduced PTDF matrix $\bm{\varphi} = \bm{\Psi} \bm{\Phi} \bm{X}$ on non-reference
buses. -/
@[expose]
noncomputable def reducedPTDFMatrix (G : PowerGrid V E) : Matrix E {v : V // v ≠ G.refBus} ℝ :=
  G.diagSusceptanceMatrix * G.connectivityMatrix * G.invSusceptanceMatrix
theorem reducedPTDFMatrix_def (G : PowerGrid V E) :
    G.reducedPTDFMatrix =
      G.diagSusceptanceMatrix * G.connectivityMatrix * G.invSusceptanceMatrix := rfl
@[simp, grind =] theorem reducedPTDFMatrix_apply (G : PowerGrid V E) (l : E)
    (u : {v : V // v ≠ G.refBus}) : G.reducedPTDFMatrix l u =
      (G.diagSusceptanceMatrix * G.connectivityMatrix * G.invSusceptanceMatrix) l u := rfl

/-- Full-bus slack-reduced Power Transfer Distribution Factor matrix on $E \times V$. -/
@[expose] noncomputable def ptdfMatrix (G : PowerGrid V E) : Matrix E V ℝ :=
  ElectricalNetwork.slackReducedPTDF G.fromNode G.toNode G.susceptance G.refBus
theorem ptdfMatrix_def (G : PowerGrid V E) :
    G.ptdfMatrix =
      ElectricalNetwork.slackReducedPTDF G.fromNode G.toNode G.susceptance G.refBus := rfl

/-- Matrix factorization `G.ptdfMatrix = G.lineSusceptance * G.liftedInvSusceptanceMatrix`. -/
theorem ptdfMatrix_eq_mul (G : PowerGrid V E) :
    G.ptdfMatrix = G.lineSusceptance * G.liftedInvSusceptanceMatrix := by
  rw [G.ptdfMatrix_def, ElectricalNetwork.slackReducedPTDF_def, lineSusceptance_def,
    liftedInvSusceptanceMatrix_def, invSusceptanceMatrix_def, susceptanceMatrix_def,
    fullSusceptanceMatrix_def]
@[simp, grind =] theorem ptdfMatrix_apply (G : PowerGrid V E) (l : E) (n : V) :
    G.ptdfMatrix l n = (G.lineSusceptance * G.liftedInvSusceptanceMatrix) l n := by
  rw [ptdfMatrix_eq_mul]

/-- The reference-bus column of `ptdfMatrix` vanishes identically. -/
theorem ptdfMatrix_col_refBus (G : PowerGrid V E) (l : E) : G.ptdfMatrix l G.refBus = 0 := by
  rw [G.ptdfMatrix_def, ElectricalNetwork.slackReducedPTDF_col_slack]

/-- Restricting `ptdfMatrix` to non-reference bus columns yields `reducedPTDFMatrix`. -/
theorem ptdfMatrix_submatrix_eq_reducedPTDFMatrix (G : PowerGrid V E) :
    G.ptdfMatrix.submatrix id Subtype.val = G.reducedPTDFMatrix := by
  ext l u
  rw [submatrix_apply, id_eq, ptdfMatrix_apply, Matrix.mul_apply,
    sum_univ_eq_sum_subtype_ne G.refBus
      (fun v ↦ G.lineSusceptance l v * G.liftedInvSusceptanceMatrix v u.1) (by simp),
    reducedPTDFMatrix_apply, ← lineSusceptance_submatrix_eq, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun w _ ↦ by simp [w.2, u.2]

/-- Applying `ptdfMatrix` to any full bus injection `P` agrees with `reducedPTDFMatrix` on
non-reference buses. -/
theorem ptdfMatrix_mulVec_eq_reducedPTDFMatrix_mulVec (G : PowerGrid V E) (P : V → ℝ) :
    G.ptdfMatrix *ᵥ P = G.reducedPTDFMatrix *ᵥ fun u ↦ P u.1 := by
  ext l
  rw [mulVec, dotProduct, sum_univ_eq_sum_subtype_ne G.refBus (fun v ↦ G.ptdfMatrix l v * P v)
    (by rw [G.ptdfMatrix_col_refBus l, zero_mul]), ← ptdfMatrix_submatrix_eq_reducedPTDFMatrix]
  rfl

/-- When `G.susceptanceMatrix` is nonsingular, `G.invSusceptanceMatrix *ᵥ P_red` solves
$\bm{H} \bm{\theta} = \bm{P}$. -/
theorem susceptanceMatrix_mulVec_invSusceptanceMatrix {G : PowerGrid V E}
    (hdet : IsUnit G.susceptanceMatrix.det) (P_red : {v : V // v ≠ G.refBus} → ℝ) :
    G.susceptanceMatrix *ᵥ (G.invSusceptanceMatrix *ᵥ P_red) = P_red := by
  rw [invSusceptanceMatrix_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet,
    Matrix.one_mulVec]

/-- Uniqueness of reduced voltage angles solving $\bm{H} \bm{\theta} = \bm{P}$ when $\bm{H}$ is
nonsingular. -/
theorem susceptanceMatrix_mulVec_eq_iff {G : PowerGrid V E}
    (hdet : IsUnit G.susceptanceMatrix.det) {θ_red P_red : {v : V // v ≠ G.refBus} → ℝ} :
    G.susceptanceMatrix *ᵥ θ_red = P_red ↔ θ_red = G.invSusceptanceMatrix *ᵥ P_red := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ susceptanceMatrix_mulVec_invSusceptanceMatrix hdet P_red⟩
  rw [← h, invSusceptanceMatrix_def, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet,
    Matrix.one_mulVec]

/-- Reduced branch flows from `invSusceptanceMatrix *ᵥ P_red` equal `reducedPTDFMatrix *ᵥ P_red`. -/
theorem diagSusceptanceMatrix_mulVec_invSusceptanceMatrix (G : PowerGrid V E)
    (P_red : {v : V // v ≠ G.refBus} → ℝ) :
    G.diagSusceptanceMatrix *ᵥ (G.connectivityMatrix *ᵥ (G.invSusceptanceMatrix *ᵥ P_red)) =
      G.reducedPTDFMatrix *ᵥ P_red := by
  rw [G.reducedPTDFMatrix_def, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

/-- If $\bm{H}$ is nonsingular and $\bm{H} \bm{\theta} = \bm{P}$, then
$\bm{\Psi} \bm{\Phi} \bm{\theta} = \bm{\varphi} \bm{P}$. -/
theorem dcPowerFlow_reduced_flows_of_eq {G : PowerGrid V E}
    (hdet : IsUnit G.susceptanceMatrix.det) {θ_red P_red : {v : V // v ≠ G.refBus} → ℝ}
    (hθ : G.susceptanceMatrix *ᵥ θ_red = P_red) :
    G.diagSusceptanceMatrix *ᵥ (G.connectivityMatrix *ᵥ θ_red) =
      G.reducedPTDFMatrix *ᵥ P_red := by
  rw [(susceptanceMatrix_mulVec_eq_iff hdet).mp hθ,
    diagSusceptanceMatrix_mulVec_invSusceptanceMatrix]

@[simp, grind =] theorem liftedInvSusceptanceMatrix_mulVec_refBus (G : PowerGrid V E) (P : V → ℝ) :
    (G.liftedInvSusceptanceMatrix *ᵥ P) G.refBus = 0 := by
  rw [liftedInvSusceptanceMatrix_def, ElectricalNetwork.slackLiftMatrix_mulVec_slack]

/-- On non-reference buses, `G.liftedInvSusceptanceMatrix *ᵥ P` agrees with
`G.invSusceptanceMatrix *ᵥ (fun u ↦ P u.1)`. -/
theorem liftedInvSusceptanceMatrix_mulVec_of_ne (G : PowerGrid V E) (P : V → ℝ) {v : V}
    (hv : v ≠ G.refBus) : (G.liftedInvSusceptanceMatrix *ᵥ P) v =
      (G.invSusceptanceMatrix *ᵥ fun u : {w : V // w ≠ G.refBus} ↦ P u.1) ⟨v, hv⟩ := by
  rw [G.liftedInvSusceptanceMatrix_def, ElectricalNetwork.slackLiftMatrix_mulVec_of_ne _ _ _ hv]

/-- For balanced full-bus injections `∑ n, P n = 0` under nonsingular `G.susceptanceMatrix`,
`G.liftedInvSusceptanceMatrix *ᵥ P` solves the full nodal power balance on all buses. -/
theorem fullSusceptanceMatrix_mulVec_liftedInv_eq {G : PowerGrid V E}
    (hdet : IsUnit G.susceptanceMatrix.det) {P : V → ℝ} (hbal : ∑ n : V, P n = 0) :
    G.fullSusceptanceMatrix *ᵥ (G.liftedInvSusceptanceMatrix *ᵥ P) = P :=
  ElectricalNetwork.busSusceptanceMatrix_mulVec_slackLift_eq hdet hbal

/-- Branch flows induced by `G.liftedInvSusceptanceMatrix *ᵥ P` equal `G.ptdfMatrix *ᵥ P`. -/
theorem lineSusceptance_mulVec_liftedInv_eq_ptdfMatrix (G : PowerGrid V E) (P : V → ℝ) :
    G.lineSusceptance *ᵥ (G.liftedInvSusceptanceMatrix *ᵥ P) = G.ptdfMatrix *ᵥ P := by
  rw [G.ptdfMatrix_eq_mul, Matrix.mulVec_mulVec]

end PreContingencyMatrices

/-! ### 3. Network Connectivity and Positive Definiteness of $\bm{H}$ -/

section Connectivity

variable {V E : Type*}

/-- Undirected simple graph of all branches of `G` connecting distinct buses. -/
@[expose] def activeGraph (G : PowerGrid V E) : SimpleGraph V :=
  activeGraphFor G.fromNode G.toNode (fun _ ↦ True)
theorem activeGraph_def (G : PowerGrid V E) :
    G.activeGraph = activeGraphFor G.fromNode G.toNode (fun _ ↦ True) := rfl
@[simp, grind =] theorem activeGraph_adj (G : PowerGrid V E) (u v : V) :
    G.activeGraph.Adj u v ↔
      u ≠ v ∧ ∃ l : E,
        (G.fromNode l = u ∧ G.toNode l = v) ∨ (G.fromNode l = v ∧ G.toNode l = u) := by
  simp [activeGraph_def]

/-- Reference-bus connectivity: every bus in `V` is reachable from `G.refBus` in `G.activeGraph`. -/
@[expose]
def IsRefConnected (G : PowerGrid V E) : Prop := ∀ v : V, G.activeGraph.Reachable G.refBus v
theorem IsRefConnected_def (G : PowerGrid V E) :
    G.IsRefConnected = ∀ v : V, G.activeGraph.Reachable G.refBus v := rfl
@[grind =] theorem isRefConnected_iff (G : PowerGrid V E) :
    G.IsRefConnected ↔ ∀ v : V, G.activeGraph.Reachable G.refBus v := Iff.rfl

private lemma activeGraph_eq_pos_susceptance (G : PowerGrid V E) :
    activeGraphFor G.fromNode G.toNode (fun e ↦ 0 < G.susceptance e) = G.activeGraph :=
  activeGraphFor_congr fun e ↦ ⟨fun _ ↦ trivial, fun _ ↦ G.susceptance_pos e⟩

/-- If every bus is reachable from `G.refBus`, $\bm{H}$ is positive definite. -/
theorem posDef_susceptanceMatrix_of_isRefConnected [Finite V] [Fintype E] [DecidableEq V]
    [DecidableEq E] {G : PowerGrid V E} (hconn : G.IsRefConnected) :
    G.susceptanceMatrix.PosDef := by
  refine posDef_slackReduced_of_reachable G.susceptance_nonneg fun v ↦ ?_
  rw [activeGraph_eq_pos_susceptance]; exact hconn v

variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- If `G.IsRefConnected`, the reduced susceptance matrix $\bm{H}$ is invertible. -/
theorem isUnit_susceptanceMatrix_of_isRefConnected {G : PowerGrid V E} (hconn : G.IsRefConnected) :
    IsUnit G.susceptanceMatrix := (posDef_susceptanceMatrix_of_isRefConnected hconn).isUnit

/-- If `G.IsRefConnected`, the determinant of $\bm{H}$ is a unit (`det H ≠ 0`). -/
theorem isUnit_det_susceptanceMatrix_of_isRefConnected {G : PowerGrid V E}
    (hconn : G.IsRefConnected) : IsUnit G.susceptanceMatrix.det :=
  (Matrix.isUnit_iff_isUnit_det G.susceptanceMatrix).mp
    (isUnit_susceptanceMatrix_of_isRefConnected hconn)

/-- If `G.IsRefConnected`, the inverse reduced susceptance matrix $\bm{X}$ is positive definite. -/
theorem posDef_invSusceptanceMatrix_of_isRefConnected {G : PowerGrid V E}
    (hconn : G.IsRefConnected) : G.invSusceptanceMatrix.PosDef :=
  (posDef_susceptanceMatrix_of_isRefConnected hconn).inv

/-- Converse nonsingularity theorem: if $\bm{H}$ is invertible, `G.IsRefConnected` holds. -/
theorem isRefConnected_of_isUnit_susceptanceMatrix {G : PowerGrid V E}
    (hunit : IsUnit G.susceptanceMatrix) : G.IsRefConnected := by
  intro v; rw [← activeGraph_eq_pos_susceptance]
  exact reachable_of_isUnit_slackReduced G.susceptance_nonneg hunit v

/-- Exact equivalence: $\bm{H}$ is invertible if and only if `G.IsRefConnected`. -/
theorem isUnit_susceptanceMatrix_iff_isRefConnected (G : PowerGrid V E) :
    IsUnit G.susceptanceMatrix ↔ G.IsRefConnected :=
  ⟨isRefConnected_of_isUnit_susceptanceMatrix, isUnit_susceptanceMatrix_of_isRefConnected⟩

/-- Exact equivalence between `IsUnit G.susceptanceMatrix.det` and reference-bus connectivity. -/
theorem isUnit_det_susceptanceMatrix_iff_isRefConnected (G : PowerGrid V E) :
    IsUnit G.susceptanceMatrix.det ↔ G.IsRefConnected := by
  rw [← Matrix.isUnit_iff_isUnit_det, G.isUnit_susceptanceMatrix_iff_isRefConnected]

omit [Fintype V] in
/-- Exact equivalence between positive definiteness of $\bm{H}$ and reference-bus connectivity. -/
theorem posDef_susceptanceMatrix_iff_isRefConnected [Finite V] (G : PowerGrid V E) :
    G.susceptanceMatrix.PosDef ↔ G.IsRefConnected := by
  have := Fintype.ofFinite V
  exact ⟨fun h ↦ isRefConnected_of_isUnit_susceptanceMatrix h.isUnit,
    posDef_susceptanceMatrix_of_isRefConnected⟩

end Connectivity

/-! ### 4. Single-Branch Contingencies, Rank-One Update, and Methods II & IV -/

section Contingency

variable {V E : Type*}

/-- Post-contingency branch susceptance profile under single outage of branch `l`. -/
@[expose] noncomputable def contSusceptance [DecidableEq E] (G : PowerGrid V E) (l : E) : E → ℝ :=
  Function.update G.susceptance l 0
theorem contSusceptance_def [DecidableEq E] (G : PowerGrid V E) (l : E) :
    G.contSusceptance l = Function.update G.susceptance l 0 := rfl
@[simp, grind =] theorem contSusceptance_apply [DecidableEq E] (G : PowerGrid V E) (l m : E) :
    G.contSusceptance l m = if m = l then 0 else G.susceptance m :=
  Function.update_apply G.susceptance l 0 m

/-- All post-contingency branch susceptances are nonnegative. -/
theorem contSusceptance_nonneg [DecidableEq E] (G : PowerGrid V E) (l m : E) :
    0 ≤ G.contSusceptance l m := by
  rw [contSusceptance_apply]; split_ifs
  · exact le_rfl
  · exact G.susceptance_nonneg m

/-- Post-contingency branch `m` has strictly positive susceptance if and only if `m ≠ l`. -/
theorem contSusceptance_pos_iff [DecidableEq E] (G : PowerGrid V E) (l m : E) :
    0 < G.contSusceptance l m ↔ m ≠ l := by
  rw [contSusceptance_apply]; split_ifs with h
  · simp [h]
  · simp [h, G.reactance_pos m]

/-- Post-contingency diagonal branch susceptance matrix $\bm{\Psi}^k$. -/
@[expose] noncomputable def contDiagSusceptanceMatrix [DecidableEq E] (G : PowerGrid V E) (l : E) :
    Matrix E E ℝ := Matrix.diagonal (G.contSusceptance l)
theorem contDiagSusceptanceMatrix_def [DecidableEq E] (G : PowerGrid V E) (l : E) :
    G.contDiagSusceptanceMatrix l = Matrix.diagonal (G.contSusceptance l) := rfl
@[simp, grind =] theorem contDiagSusceptanceMatrix_apply [DecidableEq E] (G : PowerGrid V E)
    (l m₁ m₂ : E) : G.contDiagSusceptanceMatrix l m₁ m₂ =
      if m₁ = m₂ then G.contSusceptance l m₁ else 0 :=
  Matrix.diagonal_apply (G.contSusceptance l) m₁ m₂

/-- Post-contingency reduced connectivity matrix $\bm{\Phi}^k$ with row `l` zeroed out. -/
@[expose] def contConnectivityMatrix [DecidableEq V] [DecidableEq E] (G : PowerGrid V E) (l : E) :
    Matrix E {v : V // v ≠ G.refBus} ℝ :=
  Matrix.of fun m u ↦ if m = l then 0 else G.connectivityMatrix m u
theorem contConnectivityMatrix_def [DecidableEq V] [DecidableEq E] (G : PowerGrid V E) (l : E) :
    G.contConnectivityMatrix l =
      Matrix.of fun m u ↦ if m = l then 0 else G.connectivityMatrix m u := rfl
@[simp, grind =] theorem contConnectivityMatrix_apply [DecidableEq V] [DecidableEq E]
    (G : PowerGrid V E) (l m : E) (u : {v : V // v ≠ G.refBus}) :
    G.contConnectivityMatrix l m u = if m = l then 0 else G.connectivityMatrix m u := rfl

/-- Reduced branch incidence vector $\bm{v}_l = (\bm{\Phi}[l,:])^\mathsf{T}$ of branch `l`. -/
@[expose] def branchIncidenceVec [DecidableEq V] (G : PowerGrid V E) (l : E) :
    {v : V // v ≠ G.refBus} → ℝ := fun u ↦ G.connectivityMatrix l u
theorem branchIncidenceVec_def [DecidableEq V] (G : PowerGrid V E) (l : E) :
    G.branchIncidenceVec l = fun u ↦ G.connectivityMatrix l u := rfl
@[simp, grind =] theorem branchIncidenceVec_apply [DecidableEq V] (G : PowerGrid V E) (l : E)
    (u : {v : V // v ≠ G.refBus}) : G.branchIncidenceVec l u = G.connectivityMatrix l u := rfl

/-- Post-contingency undirected simple graph of remaining active branches `m ≠ l`. -/
@[expose] def contActiveGraph (G : PowerGrid V E) (l : E) : SimpleGraph V :=
  activeGraphFor G.fromNode G.toNode (· ≠ l)
theorem contActiveGraph_def (G : PowerGrid V E) (l : E) :
    G.contActiveGraph l = activeGraphFor G.fromNode G.toNode (· ≠ l) := rfl
@[simp, grind =] theorem contActiveGraph_adj (G : PowerGrid V E) (l : E) (u v : V) :
    (G.contActiveGraph l).Adj u v ↔
      u ≠ v ∧ ∃ m : E, m ≠ l ∧
        ((G.fromNode m = u ∧ G.toNode m = v) ∨ (G.fromNode m = v ∧ G.toNode m = u)) := Iff.rfl

/-- Every post-contingency active graph is a subgraph of the pre-contingency active graph. -/
theorem contActiveGraph_le_activeGraph (G : PowerGrid V E) (l : E) :
    G.contActiveGraph l ≤ G.activeGraph := fun _ _ ⟨hne, m, _, hdir⟩ ↦ ⟨hne, m, trivial, hdir⟩

/-- Post-contingency reachability of bus `v` from `G.refBus` after outaging branch `l`. -/
@[expose] def IsPostRefReachable (G : PowerGrid V E) (l : E) (v : V) : Prop :=
  (G.contActiveGraph l).Reachable G.refBus v
theorem IsPostRefReachable_def (G : PowerGrid V E) (l : E) (v : V) :
    G.IsPostRefReachable l v = (G.contActiveGraph l).Reachable G.refBus v := rfl
@[simp, grind =] theorem isPostRefReachable_iff (G : PowerGrid V E) (l : E) (v : V) :
    G.IsPostRefReachable l v ↔ (G.contActiveGraph l).Reachable G.refBus v := Iff.rfl
/-- The reference bus is post-contingency reachable from itself. -/
theorem isPostRefReachable_refBus (G : PowerGrid V E) (l : E) :
    G.IsPostRefReachable l G.refBus := SimpleGraph.Reachable.refl G.refBus

/-- Post-contingency reference-bus connectivity after outaging branch `l`. -/
@[expose]
def IsPostRefConnected (G : PowerGrid V E) (l : E) : Prop := ∀ v : V, G.IsPostRefReachable l v
theorem IsPostRefConnected_def (G : PowerGrid V E) (l : E) :
    G.IsPostRefConnected l = ∀ v : V, G.IsPostRefReachable l v := rfl
@[grind =] theorem isPostRefConnected_iff (G : PowerGrid V E) (l : E) :
    G.IsPostRefConnected l ↔ ∀ v : V, G.IsPostRefReachable l v := Iff.rfl

/-- Post-contingency connectivity after a branch outage implies pre-contingency connectivity. -/
theorem IsPostRefConnected.isRefConnected {G : PowerGrid V E} {l : E}
    (h : G.IsPostRefConnected l) : G.IsRefConnected :=
  fun v ↦ (h v).mono (G.contActiveGraph_le_activeGraph l)

private lemma contActiveGraph_eq_pos_contSusceptance [DecidableEq E] (G : PowerGrid V E) (l : E) :
    activeGraphFor G.fromNode G.toNode (fun e ↦ 0 < G.contSusceptance l e) =
      G.contActiveGraph l :=
  activeGraphFor_congr fun e ↦ G.contSusceptance_pos_iff l e

variable [Fintype E] [DecidableEq V] [DecidableEq E]

/-- Left-multiplying `contConnectivityMatrix l` or `connectivityMatrix` by
`contDiagSusceptanceMatrix l` produces the exact same matrix. -/
theorem contDiagSusceptanceMatrix_mul_contConnectivityMatrix_eq (G : PowerGrid V E) (l : E) :
    G.contDiagSusceptanceMatrix l * G.contConnectivityMatrix l =
      G.contDiagSusceptanceMatrix l * G.connectivityMatrix := by
  ext m u
  rw [G.contDiagSusceptanceMatrix_def, Matrix.diagonal_mul, Matrix.diagonal_mul,
    contConnectivityMatrix_apply, contSusceptance_apply]
  split_ifs <;> simp

/-- Post-contingency full branch susceptance matrix on $E \times V$. -/
@[expose] noncomputable def contLineSusceptance (G : PowerGrid V E) (l : E) : Matrix E V ℝ :=
  ElectricalNetwork.lineSusceptanceMatrix G.fromNode G.toNode (G.contSusceptance l)
theorem contLineSusceptance_def (G : PowerGrid V E) (l : E) :
    G.contLineSusceptance l =
      ElectricalNetwork.lineSusceptanceMatrix G.fromNode G.toNode (G.contSusceptance l) := rfl
@[simp, grind =] theorem contLineSusceptance_apply (G : PowerGrid V E) (l m : E) (n : V) :
    G.contLineSusceptance l m n = G.contSusceptance l m * G.fullConnectivityMatrix m n := by
  rw [contLineSusceptance_def, ElectricalNetwork.lineSusceptanceMatrix_apply,
    fullConnectivityMatrix_apply]

/-- Directed post-contingency DC power flow on branch `m` under full bus angles `θ`. -/
theorem contLineSusceptance_mulVec_apply [Fintype V] (G : PowerGrid V E) (l : E) (θ : V → ℝ)
    (m : E) : (G.contLineSusceptance l *ᵥ θ) m =
      G.contSusceptance l m * (θ (G.fromNode m) - θ (G.toNode m)) := by
  rw [contLineSusceptance_def]
  exact ElectricalNetwork.lineSusceptanceMatrix_mulVec_apply
    G.fromNode G.toNode (G.contSusceptance l) θ m

/-- Restricting `contLineSusceptance l` to non-reference bus columns equals
`G.contDiagSusceptanceMatrix l * G.connectivityMatrix`. -/
theorem contLineSusceptance_submatrix_eq_mul_connectivityMatrix (G : PowerGrid V E) (l : E) :
    (G.contLineSusceptance l).submatrix id Subtype.val =
      G.contDiagSusceptanceMatrix l * G.connectivityMatrix := by
  ext m u
  rw [submatrix_apply, id_eq, G.contLineSusceptance_apply, contDiagSusceptanceMatrix_def,
    Matrix.diagonal_mul, connectivityMatrix_apply]

/-- Restricting `contLineSusceptance l` to non-reference bus columns equals
`G.contDiagSusceptanceMatrix l * G.contConnectivityMatrix l`. -/
theorem contLineSusceptance_submatrix_eq_mul_contConnectivityMatrix (G : PowerGrid V E) (l : E) :
    (G.contLineSusceptance l).submatrix id Subtype.val =
      G.contDiagSusceptanceMatrix l * G.contConnectivityMatrix l := by
  rw [G.contLineSusceptance_submatrix_eq_mul_connectivityMatrix,
    contDiagSusceptanceMatrix_mul_contConnectivityMatrix_eq]

/-- Post-contingency full bus susceptance Laplacian on $V \times V$ under outage of branch `l`. -/
@[expose] noncomputable def contFullSusceptanceMatrix (G : PowerGrid V E) (l : E) : Matrix V V ℝ :=
  ElectricalNetwork.busSusceptanceMatrix G.fromNode G.toNode (G.contSusceptance l)
theorem contFullSusceptanceMatrix_def (G : PowerGrid V E) (l : E) :
    G.contFullSusceptanceMatrix l =
      ElectricalNetwork.busSusceptanceMatrix G.fromNode G.toNode (G.contSusceptance l) := rfl

/-- Factorization `G.contFullSusceptanceMatrix l = G.fullConnectivityMatrixᵀ *
G.contDiagSusceptanceMatrix l * G.fullConnectivityMatrix`. -/
theorem contFullSusceptanceMatrix_eq_connectivity_mul (G : PowerGrid V E) (l : E) :
    G.contFullSusceptanceMatrix l =
      G.fullConnectivityMatrixᵀ * G.contDiagSusceptanceMatrix l * G.fullConnectivityMatrix := by
  rw [G.contFullSusceptanceMatrix_def, ElectricalNetwork.busSusceptanceMatrix_eq_incidence_mul,
    fullConnectivityMatrix_def, contDiagSusceptanceMatrix_def, Matrix.transpose_neg,
    Matrix.transpose_transpose, Matrix.neg_mul, Matrix.mul_neg, Matrix.neg_mul, neg_neg]
@[simp, grind =] theorem contFullSusceptanceMatrix_apply (G : PowerGrid V E) (l : E) (n v : V) :
    G.contFullSusceptanceMatrix l n v =
      ∑ m : E, G.fullConnectivityMatrix m n *
        (G.contSusceptance l m * G.fullConnectivityMatrix m v) := by
  rw [contFullSusceptanceMatrix_eq_connectivity_mul, Matrix.mul_assoc, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun m _ ↦ by
    rw [Matrix.transpose_apply, contDiagSusceptanceMatrix_def, Matrix.diagonal_mul]

/-- Symmetry of the post-contingency full bus susceptance matrix. -/
theorem isSymm_contFullSusceptanceMatrix (G : PowerGrid V E) (l : E) :
    (G.contFullSusceptanceMatrix l).IsSymm :=
  ElectricalNetwork.isSymm_busSusceptanceMatrix G.fromNode G.toNode (G.contSusceptance l)

/-- Post-contingency reference-reduced bus susceptance matrix $\bm{H}^k$. -/
@[expose] noncomputable def contSusceptanceMatrix (G : PowerGrid V E) (l : E) :
    Matrix {v : V // v ≠ G.refBus} {v : V // v ≠ G.refBus} ℝ :=
  ElectricalNetwork.slackReducedMatrix (G.contFullSusceptanceMatrix l) G.refBus
theorem contSusceptanceMatrix_def (G : PowerGrid V E) (l : E) :
    G.contSusceptanceMatrix l =
      ElectricalNetwork.slackReducedMatrix (G.contFullSusceptanceMatrix l) G.refBus := rfl
@[simp, grind =] theorem contSusceptanceMatrix_apply (G : PowerGrid V E) (l : E)
    (u w : {v : V // v ≠ G.refBus}) :
    G.contSusceptanceMatrix l u w = G.contFullSusceptanceMatrix l u.1 w.1 := rfl

/-- Symmetry of the post-contingency reduced susceptance matrix $\bm{H}^k$. -/
theorem isSymm_contSusceptanceMatrix (G : PowerGrid V E) (l : E) :
    (G.contSusceptanceMatrix l).IsSymm :=
  ElectricalNetwork.isSymm_slackReducedMatrix (G.isSymm_contFullSusceptanceMatrix l) G.refBus

/-- Full-bus rank-one Laplacian modification under single-branch outage `l`. -/
theorem contFullSusceptanceMatrix_eq_sub_vecMulVec (G : PowerGrid V E) (l : E) :
    G.contFullSusceptanceMatrix l =
      G.fullSusceptanceMatrix -
        G.susceptance l •
          Matrix.vecMulVec (G.fullConnectivityMatrix l) (G.fullConnectivityMatrix l) := by
  ext n v
  rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
    contFullSusceptanceMatrix_apply, fullSusceptanceMatrix_apply]
  have hdiff : ∑ m : E, G.fullConnectivityMatrix m n *
        (G.susceptance m * G.fullConnectivityMatrix m v) -
      ∑ m : E, G.fullConnectivityMatrix m n *
        (G.contSusceptance l m * G.fullConnectivityMatrix m v) =
      G.susceptance l * (G.fullConnectivityMatrix l n * G.fullConnectivityMatrix l v) := by
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ m : E,
        G.fullConnectivityMatrix m n * (G.susceptance m * G.fullConnectivityMatrix m v) -
          G.fullConnectivityMatrix m n * (G.contSusceptance l m * G.fullConnectivityMatrix m v) =
        if m = l then
          G.susceptance l * (G.fullConnectivityMatrix l n * G.fullConnectivityMatrix l v)
        else 0 := fun m ↦ by
      rw [contSusceptance_apply]; split_ifs with hm
      · subst hm; ring
      · ring
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  linarith

/-- Rank-one update identity for the reference-reduced susceptance matrix under outage of branch
`l`: $\bm{H}^k = \bm{H} - b_l \bm{v}_l \bm{v}_l^\mathsf{T}$. -/
theorem contSusceptanceMatrix_eq_sub_vecMulVec (G : PowerGrid V E) (l : E) :
    G.contSusceptanceMatrix l =
      G.susceptanceMatrix -
        G.susceptance l • Matrix.vecMulVec (G.branchIncidenceVec l) (G.branchIncidenceVec l) := by
  ext u w
  simpa [Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply] using
    congrFun (congrFun (G.contFullSusceptanceMatrix_eq_sub_vecMulVec l) u.1) w.1

/-- If the grid remains connected to `G.refBus` after outaging branch `l`, $\bm{H}^k$ is positive
definite. -/
theorem posDef_contSusceptanceMatrix_of_isPostRefConnected [Finite V] {G : PowerGrid V E} {l : E}
    (hconn : G.IsPostRefConnected l) : (G.contSusceptanceMatrix l).PosDef := by
  refine posDef_slackReduced_of_reachable (G.contSusceptance_nonneg l) fun v ↦ ?_
  rw [contActiveGraph_eq_pos_contSusceptance]; exact hconn v

variable [Fintype V]

/-- Multiplying `invSusceptanceMatrix` by `branchIncidenceVec l` extracts the column difference of
`liftedInvSusceptanceMatrix` between `fromNode l` and `toNode l` uniformly across all buses. -/
theorem invSusceptanceMatrix_mulVec_branchIncidenceVec_apply (G : PowerGrid V E) (l : E)
    (u : {v : V // v ≠ G.refBus}) :
    (G.invSusceptanceMatrix *ᵥ G.branchIncidenceVec l) u =
      G.liftedInvSusceptanceMatrix u.1 (G.fromNode l) -
        G.liftedInvSusceptanceMatrix u.1 (G.toNode l) := by
  calc
    (G.invSusceptanceMatrix *ᵥ G.branchIncidenceVec l) u
        = ∑ w : {v : V // v ≠ G.refBus},
            G.liftedInvSusceptanceMatrix u.1 w.1 * G.fullConnectivityMatrix l w.1 := by
          simp only [mulVec, dotProduct, branchIncidenceVec_apply, connectivityMatrix_apply]
          exact Finset.sum_congr rfl fun w _ ↦ by simp [u.2, w.2]
    _ = ∑ v : V, G.liftedInvSusceptanceMatrix u.1 v * G.fullConnectivityMatrix l v := by
          rw [← sum_univ_eq_sum_subtype_ne G.refBus
            (fun v ↦ G.liftedInvSusceptanceMatrix u.1 v * G.fullConnectivityMatrix l v) (by simp)]
    _ = G.liftedInvSusceptanceMatrix u.1 (G.fromNode l) -
          G.liftedInvSusceptanceMatrix u.1 (G.toNode l) := by
          simp [fullConnectivityMatrix_apply, mul_sub, Finset.sum_sub_distrib]

/-- Converse post-contingency nonsingularity theorem: if $\bm{H}^k$ is invertible,
`G.IsPostRefConnected l` holds. -/
theorem isPostRefConnected_of_isUnit_contSusceptanceMatrix {G : PowerGrid V E} {l : E}
    (hunit : IsUnit (G.contSusceptanceMatrix l)) : G.IsPostRefConnected l := by
  intro v; rw [isPostRefReachable_iff, ← contActiveGraph_eq_pos_contSusceptance]
  exact reachable_of_isUnit_slackReduced (G.contSusceptance_nonneg l) hunit v

/-- Exact equivalence: $\bm{H}^k$ is invertible if and only if `G.IsPostRefConnected l`. -/
theorem isUnit_contSusceptanceMatrix_iff_isPostRefConnected (G : PowerGrid V E) (l : E) :
    IsUnit (G.contSusceptanceMatrix l) ↔ G.IsPostRefConnected l :=
  ⟨isPostRefConnected_of_isUnit_contSusceptanceMatrix,
    fun h ↦ (posDef_contSusceptanceMatrix_of_isPostRefConnected h).isUnit⟩

/-- Exact equivalence between `IsUnit (G.contSusceptanceMatrix l).det` and post-contingency
connectivity. -/
theorem isUnit_det_contSusceptanceMatrix_iff_isPostRefConnected (G : PowerGrid V E) (l : E) :
    IsUnit (G.contSusceptanceMatrix l).det ↔ G.IsPostRefConnected l := by
  rw [← Matrix.isUnit_iff_isUnit_det, G.isUnit_contSusceptanceMatrix_iff_isPostRefConnected]

omit [Fintype V] in
/-- Exact equivalence between positive definiteness of $\bm{H}^k$ and post-contingency
connectivity. -/
theorem posDef_contSusceptanceMatrix_iff_isPostRefConnected [Finite V] (G : PowerGrid V E)
    (l : E) : (G.contSusceptanceMatrix l).PosDef ↔ G.IsPostRefConnected l := by
  have := Fintype.ofFinite V
  exact ⟨fun h ↦ isPostRefConnected_of_isUnit_contSusceptanceMatrix h.isUnit,
    posDef_contSusceptanceMatrix_of_isPostRefConnected⟩

/-- Post-contingency reduced PTDF matrix $\bm{\varphi}^k = \bm{\Psi}^k \bm{\Phi}^k (\bm{H}^k)^{-1}$.
-/
@[expose] noncomputable def contReducedPTDFMatrix (G : PowerGrid V E) (l : E) :
    Matrix E {v : V // v ≠ G.refBus} ℝ :=
  G.contDiagSusceptanceMatrix l * G.contConnectivityMatrix l * (G.contSusceptanceMatrix l)⁻¹
theorem contReducedPTDFMatrix_def (G : PowerGrid V E) (l : E) : G.contReducedPTDFMatrix l =
    G.contDiagSusceptanceMatrix l * G.contConnectivityMatrix l * (G.contSusceptanceMatrix l)⁻¹ :=
  rfl
@[simp, grind =] theorem contReducedPTDFMatrix_apply (G : PowerGrid V E) (l m : E)
    (u : {v : V // v ≠ G.refBus}) : G.contReducedPTDFMatrix l m u =
      (G.contDiagSusceptanceMatrix l * G.contConnectivityMatrix l *
        (G.contSusceptanceMatrix l)⁻¹) m u := rfl

/-- Post-contingency full-bus slack-reduced PTDF matrix on $E \times V$. -/
@[expose] noncomputable def contPTDFMatrix (G : PowerGrid V E) (l : E) : Matrix E V ℝ :=
  ElectricalNetwork.slackReducedPTDF G.fromNode G.toNode (G.contSusceptance l) G.refBus
theorem contPTDFMatrix_def (G : PowerGrid V E) (l : E) : G.contPTDFMatrix l =
    ElectricalNetwork.slackReducedPTDF G.fromNode G.toNode (G.contSusceptance l) G.refBus := rfl
@[simp, grind =] theorem contPTDFMatrix_apply (G : PowerGrid V E) (l m : E) (n : V) :
    G.contPTDFMatrix l m n = (G.contLineSusceptance l *
      ElectricalNetwork.slackLiftMatrix G.refBus (G.contSusceptanceMatrix l)⁻¹) m n := by
  rw [contPTDFMatrix_def, ElectricalNetwork.slackReducedPTDF_def, contLineSusceptance_def,
    contSusceptanceMatrix_def, contFullSusceptanceMatrix_def]

/-- The reference-bus column of `contPTDFMatrix l` vanishes identically. -/
theorem contPTDFMatrix_col_refBus (G : PowerGrid V E) (l m : E) :
    G.contPTDFMatrix l m G.refBus = 0 := by
  rw [G.contPTDFMatrix_def, ElectricalNetwork.slackReducedPTDF_col_slack]

/-- Restricting `contPTDFMatrix l` to non-reference bus columns yields `contReducedPTDFMatrix l`. -/
theorem contPTDFMatrix_submatrix_eq_contReducedPTDFMatrix (G : PowerGrid V E) (l : E) :
    (G.contPTDFMatrix l).submatrix id Subtype.val = G.contReducedPTDFMatrix l := by
  ext m u
  rw [submatrix_apply, id_eq, contPTDFMatrix_apply, Matrix.mul_apply,
    sum_univ_eq_sum_subtype_ne G.refBus (fun v ↦ G.contLineSusceptance l m v *
      ElectricalNetwork.slackLiftMatrix G.refBus (G.contSusceptanceMatrix l)⁻¹ v u.1) (by simp),
    contReducedPTDFMatrix_apply,
    ← contLineSusceptance_submatrix_eq_mul_contConnectivityMatrix, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun w _ ↦ by simp [w.2, u.2]

/-- Direct linear-solve post-contingency reduced angles $\bm{\theta}^k = (\bm{H}^k)^{-1} \bm{P}^k$
(Method II). -/
@[expose] noncomputable def method2Angles (G : PowerGrid V E) (l : E)
    (P_red : {v : V // v ≠ G.refBus} → ℝ) : {v : V // v ≠ G.refBus} → ℝ :=
  (G.contSusceptanceMatrix l)⁻¹ *ᵥ P_red
theorem method2Angles_def (G : PowerGrid V E) (l : E) (P_red : {v : V // v ≠ G.refBus} → ℝ) :
    G.method2Angles l P_red = (G.contSusceptanceMatrix l)⁻¹ *ᵥ P_red := rfl
@[simp, grind =] theorem method2Angles_apply (G : PowerGrid V E) (l : E)
    (P_red : {v : V // v ≠ G.refBus} → ℝ) (u : {v : V // v ≠ G.refBus}) :
    G.method2Angles l P_red u = ((G.contSusceptanceMatrix l)⁻¹ *ᵥ P_red) u := rfl

/-- When `G.IsPostRefConnected l`, `method2Angles` uniquely solves
$\bm{H}^k \bm{\theta}^k = \bm{P}^k$. -/
theorem contSusceptanceMatrix_mulVec_eq_iff_method2Angles {G : PowerGrid V E} {l : E}
    (hconn : G.IsPostRefConnected l) {θ_red P_red : {v : V // v ≠ G.refBus} → ℝ} :
    G.contSusceptanceMatrix l *ᵥ θ_red = P_red ↔ θ_red = G.method2Angles l P_red := by
  have hdet := (G.isUnit_det_contSusceptanceMatrix_iff_isPostRefConnected l).mpr hconn
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← h, method2Angles_def, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet,
      Matrix.one_mulVec]
  · rw [h, method2Angles_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet,
      Matrix.one_mulVec]

/-- Direct linear-solve post-contingency branch flows
$\bm{F}^k = \bm{\Psi}^k \bm{\Phi}^k \bm{\theta}^k$ (Method II). -/
@[expose] noncomputable def method2Flows (G : PowerGrid V E) (l : E)
    (P_red : {v : V // v ≠ G.refBus} → ℝ) : E → ℝ :=
  G.contDiagSusceptanceMatrix l *ᵥ (G.contConnectivityMatrix l *ᵥ G.method2Angles l P_red)
theorem method2Flows_def (G : PowerGrid V E) (l : E) (P_red : {v : V // v ≠ G.refBus} → ℝ) :
    G.method2Flows l P_red = G.contDiagSusceptanceMatrix l *ᵥ
      (G.contConnectivityMatrix l *ᵥ G.method2Angles l P_red) := rfl
@[simp, grind =] theorem method2Flows_apply (G : PowerGrid V E) (l : E)
    (P_red : {v : V // v ≠ G.refBus} → ℝ) (m : E) : G.method2Flows l P_red m =
      (G.contDiagSusceptanceMatrix l *ᵥ
        (G.contConnectivityMatrix l *ᵥ G.method2Angles l P_red)) m := rfl

/-- Branch flow on the outaged branch `l` itself vanishes in `method2Flows`. -/
theorem method2Flows_self (G : PowerGrid V E) (l : E) (P_red : {v : V // v ≠ G.refBus} → ℝ) :
    G.method2Flows l P_red l = 0 := by
  rw [G.method2Flows_def, contDiagSusceptanceMatrix_def, Matrix.mulVec_diagonal,
    contSusceptance_apply]; simp

/-- Direct linear-solve computation of row `m` of the post-contingency reduced PTDF matrix
(Method IV), solving $\bm{H}^k \bm{z} = (\bm{\Psi}^k \bm{\Phi}^k)[m,:]^\mathsf{T}$. -/
@[expose]
noncomputable def method4PTDFRow (G : PowerGrid V E) (l m : E) : {v : V // v ≠ G.refBus} → ℝ :=
  (G.contSusceptanceMatrix l)⁻¹ *ᵥ (G.contSusceptance l m • G.contConnectivityMatrix l m)
theorem method4PTDFRow_def (G : PowerGrid V E) (l m : E) : G.method4PTDFRow l m =
    (G.contSusceptanceMatrix l)⁻¹ *ᵥ (G.contSusceptance l m • G.contConnectivityMatrix l m) := rfl
@[simp, grind =] theorem method4PTDFRow_apply (G : PowerGrid V E) (l m : E)
    (u : {v : V // v ≠ G.refBus}) : G.method4PTDFRow l m u =
      ((G.contSusceptanceMatrix l)⁻¹ *ᵥ
        (G.contSusceptance l m • G.contConnectivityMatrix l m)) u := rfl

/-- Method IV row solve equals row `m` of `contReducedPTDFMatrix l` by symmetry of
`(G.contSusceptanceMatrix l)⁻¹`. -/
theorem method4PTDFRow_eq_contReducedPTDFMatrix_row (G : PowerGrid V E) (l m : E) :
    G.method4PTDFRow l m = G.contReducedPTDFMatrix l m := by
  have hsymm : (G.contSusceptanceMatrix l)⁻¹.IsSymm := (G.isSymm_contSusceptanceMatrix l).inv
  ext u; rw [method4PTDFRow_apply, contReducedPTDFMatrix_apply, Matrix.mul_apply, mulVec,
    dotProduct]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hhw : (G.contSusceptanceMatrix l)⁻¹ u w = (G.contSusceptanceMatrix l)⁻¹ w u :=
    congrFun (congrFun hsymm.symm u) w
  rw [contDiagSusceptanceMatrix_def, Matrix.diagonal_mul, Pi.smul_apply, smul_eq_mul, hhw]; ring

/-- Method II branch flows agree identically with `contReducedPTDFMatrix l *ᵥ P_red`. -/
theorem method2Flows_eq_contReducedPTDFMatrix_mulVec (G : PowerGrid V E) (l : E)
    (P_red : {v : V // v ≠ G.refBus} → ℝ) :
    G.method2Flows l P_red = G.contReducedPTDFMatrix l *ᵥ P_red := by
  rw [G.method2Flows_def, method2Angles_def, contReducedPTDFMatrix_def, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec]

/-- Full-bus post-contingency PTDF flows agree with `method2Flows` on non-reference injections. -/
theorem contPTDFMatrix_mulVec_eq_method2Flows (G : PowerGrid V E) (l : E) (P : V → ℝ) :
    G.contPTDFMatrix l *ᵥ P = G.method2Flows l (fun u ↦ P u.1) := by
  rw [method2Flows_eq_contReducedPTDFMatrix_mulVec]; ext m
  rw [mulVec, dotProduct,
    sum_univ_eq_sum_subtype_ne G.refBus (fun v ↦ G.contPTDFMatrix l m v * P v)
      (by rw [G.contPTDFMatrix_col_refBus l m, zero_mul]),
    ← contPTDFMatrix_submatrix_eq_contReducedPTDFMatrix]; rfl

end Contingency

/-! ### 5. Single-Outage System Separation and Radial Islanding Harmonicity -/

section SystemSeparation

variable {V E : Type*}

/-- Every non-outaged branch `m ≠ l` has both endpoints in the reference island or both endpoints
in the cut-off island. -/
theorem isPostRefReachable_fromNode_iff_toNode_of_ne (G : PowerGrid V E) {l m : E} (hm : m ≠ l) :
    G.IsPostRefReachable l (G.fromNode m) ↔ G.IsPostRefReachable l (G.toNode m) := by
  by_cases hloop : G.fromNode m = G.toNode m
  · rw [hloop]
  · have hadj : (G.contActiveGraph l).Adj (G.fromNode m) (G.toNode m) :=
      activeGraphFor_adj_of_ne hm hloop
    exact ⟨fun h ↦ h.trans hadj.reachable, fun h ↦ h.trans hadj.symm.reachable⟩

/-- When a connected grid separates upon outaging branch `l`, the outaged branch `l` crosses
between the reference island and the cut-off island: `IsPostRefReachable` holds at `fromNode l` if
and only if it fails at `toNode l`. -/
theorem isPostRefReachable_fromNode_iff_not_toNode {G : PowerGrid V E} {l : E}
    (hconn : G.IsRefConnected) (hsep : ¬ G.IsPostRefConnected l) :
    G.IsPostRefReachable l (G.fromNode l) ↔ ¬ G.IsPostRefReachable l (G.toNode l) := by
  suffices hnot_iff : ¬ (G.IsPostRefReachable l (G.fromNode l) ↔
      G.IsPostRefReachable l (G.toNode l)) by
    exact ⟨fun hf ht ↦ hnot_iff ⟨fun _ ↦ ht, fun _ ↦ hf⟩,
      fun hnt ↦ Classical.byContradiction fun hnf ↦
        hnot_iff ⟨fun hf ↦ absurd hf hnf, fun ht ↦ absurd ht hnt⟩⟩
  intro hiff; apply hsep; intro v
  have hadj_iff : ∀ {a b : V}, G.activeGraph.Adj a b →
      (G.IsPostRefReachable l a ↔ G.IsPostRefReachable l b) := by
    rintro a b ⟨_, m, _, hdir⟩
    have hm_iff : G.IsPostRefReachable l (G.fromNode m) ↔ G.IsPostRefReachable l (G.toNode m) := by
      by_cases hm : m = l
      · exact hm ▸ hiff
      · exact G.isPostRefReachable_fromNode_iff_toNode_of_ne hm
    rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hm_iff
    · exact hm_iff.symm
  have hrt := (SimpleGraph.reachable_iff_reflTransGen G.refBus v).mp (hconn v)
  induction hrt with
  | refl => exact G.isPostRefReachable_refBus l
  | tail _ hadj ih => exact (hadj_iff hadj).mp ih

/-- Under single-outage system separation (`G.IsRefConnected` and `¬ G.IsPostRefConnected l`),
branch `l` has one reference-side endpoint `u_ref` and one cut-off endpoint `u_cut`, and the
cut-off island `{v | ¬ G.IsPostRefReachable l v}` is the exact connected component of `u_cut` in
`G.contActiveGraph l`. -/
theorem exists_bridge_endpoints_of_not_isPostRefConnected {G : PowerGrid V E} {l : E}
    (hconn : G.IsRefConnected) (hsep : ¬ G.IsPostRefConnected l) :
    ∃ u_ref u_cut : V,
      ((u_ref = G.fromNode l ∧ u_cut = G.toNode l) ∨
        (u_ref = G.toNode l ∧ u_cut = G.fromNode l)) ∧
      G.IsPostRefReachable l u_ref ∧ ¬ G.IsPostRefReachable l u_cut ∧
      ∀ v : V, ¬ G.IsPostRefReachable l v ↔ (G.contActiveGraph l).Reachable u_cut v := by
  classical
  have hcross := isPostRefReachable_fromNode_iff_not_toNode hconn hsep
  obtain ⟨u_ref, u_cut, hend, hu_ref, hu_cut⟩ :
      ∃ u_ref u_cut : V,
        ((u_ref = G.fromNode l ∧ u_cut = G.toNode l) ∨
          (u_ref = G.toNode l ∧ u_cut = G.fromNode l)) ∧
        G.IsPostRefReachable l u_ref ∧ ¬ G.IsPostRefReachable l u_cut := by
    by_cases hf : G.IsPostRefReachable l (G.fromNode l)
    · exact ⟨G.fromNode l, G.toNode l, Or.inl ⟨rfl, rfl⟩, hf, hcross.mp hf⟩
    · have ht : G.IsPostRefReachable l (G.toNode l) :=
        Classical.byContradiction fun hnt ↦ hf (hcross.mpr hnt)
      exact ⟨G.toNode l, G.fromNode l, Or.inr ⟨rfl, rfl⟩, ht, hf⟩
  refine ⟨u_ref, u_cut, hend, hu_ref, hu_cut, fun v ↦ ?_⟩
  refine ⟨fun hv ↦ ?_, fun hreach hv ↦ hu_cut (hv.trans hreach.symm)⟩
  suffices hor : ∀ x : V, G.IsPostRefReachable l x ∨ (G.contActiveGraph l).Reachable u_cut x from
    (hor v).resolve_left hv
  intro x
  have hrt := (SimpleGraph.reachable_iff_reflTransGen G.refBus x).mp (hconn x)
  induction hrt with
  | refl => exact Or.inl (G.isPostRefReachable_refBus l)
  | @tail y z _ hadj ih =>
      obtain ⟨hyz, m, _, hdir⟩ := hadj
      by_cases hm : m = l
      · subst hm
        rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hdir with ⟨_, rfl⟩ | ⟨rfl, _⟩
        · exact Or.inr (h2 ▸ SimpleGraph.Reachable.refl u_cut)
        · exact Or.inl (h1 ▸ hu_ref)
        · exact Or.inl (h1 ▸ hu_ref)
        · exact Or.inr (h2 ▸ SimpleGraph.Reachable.refl u_cut)
      · have hadj' : (G.contActiveGraph l).Adj y z := ⟨hyz, m, hm, hdir⟩
        exact ih.imp (fun hy ↦ hy.trans hadj'.reachable) (fun hy ↦ hy.trans hadj'.reachable)

variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

private lemma dotProduct_fullSusceptanceMatrix_mulVec_bilinear (G : PowerGrid V E)
    (φ θ : V → ℝ) :
    φ ⬝ᵥ (G.fullSusceptanceMatrix *ᵥ θ) =
      ∑ e : E, G.susceptance e * (φ (G.fromNode e) - φ (G.toNode e)) *
        (θ (G.fromNode e) - θ (G.toNode e)) := by
  rw [fullSusceptanceMatrix_def, ElectricalNetwork.busSusceptanceMatrix_def, ← mulVec_mulVec,
    neg_mulVec, dotProduct_neg, ElectricalNetwork.dotProduct_directedIncidenceMatrix_mulVec,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [ElectricalNetwork.lineSusceptanceMatrix_mulVec_apply]; ring

private lemma islanded_liftedInv_edge_zero {G : PowerGrid V E} {l : E} (hconn : G.IsRefConnected)
    (hsep : ¬ G.IsPostRefConnected l) {P : V → ℝ} (hbal : ∑ v : V, P v = 0)
    (hP_cut : ∀ v : V, ¬ G.IsPostRefReachable l v → P v = 0) :
    let θ' : V → ℝ := G.liftedInvSusceptanceMatrix *ᵥ P
    ∀ e : E, (e = l ∨ ¬ G.IsPostRefReachable l (G.fromNode e)) →
      θ' (G.fromNode e) = θ' (G.toNode e) := by
  classical
  intro θ'
  obtain ⟨u_ref, u_cut, hend, hu_ref, hu_cut, _⟩ :=
    exists_bridge_endpoints_of_not_isPostRefConnected hconn hsep
  let φ : V → ℝ := fun v ↦ if ¬ G.IsPostRefReachable l v then θ' v - θ' u_ref else 0
  have hφ_pos : ∀ {v : V}, G.IsPostRefReachable l v → φ v = 0 := fun hv ↦ by
    simp only [φ, hv, not_true_eq_false, ↓reduceIte]
  have hφ_neg : ∀ {v : V}, ¬ G.IsPostRefReachable l v → φ v = θ' v - θ' u_ref := fun hv ↦ by
    simp only [φ, hv, not_false_eq_true, ↓reduceIte]
  have hBθ : G.fullSusceptanceMatrix *ᵥ θ' = P :=
    fullSusceptanceMatrix_mulVec_liftedInv_eq (isUnit_det_susceptanceMatrix_of_isRefConnected hconn)
      hbal
  have hφP : φ ⬝ᵥ P = 0 := by
    rw [dotProduct]; refine Finset.sum_eq_zero fun v _ ↦ ?_
    by_cases hv : G.IsPostRefReachable l v
    · rw [hφ_pos hv, zero_mul]
    · rw [hP_cut v hv, mul_zero]
  have hterm_eq : ∀ e : E,
      G.susceptance e * (φ (G.fromNode e) - φ (G.toNode e)) *
          (θ' (G.fromNode e) - θ' (G.toNode e)) =
        if e = l ∨ ¬ G.IsPostRefReachable l (G.fromNode e) then
          G.susceptance e * (θ' (G.fromNode e) - θ' (G.toNode e)) ^ 2
        else 0 := fun e ↦ by
    by_cases hel : e = l
    · subst hel; simp only [true_or, ↓reduceIte]
      rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← h1, ← h2, hφ_pos hu_ref, hφ_neg hu_cut]; ring
      · rw [← h2, ← h1, hφ_pos hu_ref, hφ_neg hu_cut]; ring
    · have hiff := G.isPostRefReachable_fromNode_iff_toNode_of_ne hel
      by_cases hf : G.IsPostRefReachable l (G.fromNode e)
      · simp only [hel, hf, not_true_eq_false, or_false, ↓reduceIte]
        rw [hφ_pos hf, hφ_pos (hiff.mp hf)]; ring
      · have ht : ¬ G.IsPostRefReachable l (G.toNode e) := fun h ↦ hf (hiff.mpr h)
        simp only [hel, hf, not_false_eq_true, or_true, ↓reduceIte]
        rw [hφ_neg hf, hφ_neg ht]; ring
  have hsum_zero : ∑ e : E,
      (if e = l ∨ ¬ G.IsPostRefReachable l (G.fromNode e) then
        G.susceptance e * (θ' (G.fromNode e) - θ' (G.toNode e)) ^ 2 else 0) = 0 := by
    rw [← Finset.sum_congr rfl fun e _ ↦ hterm_eq e,
      ← dotProduct_fullSusceptanceMatrix_mulVec_bilinear, hBθ, hφP]
  intro e he
  have hnonneg : ∀ m ∈ (Finset.univ : Finset E),
      0 ≤ (if m = l ∨ ¬ G.IsPostRefReachable l (G.fromNode m) then
        G.susceptance m * (θ' (G.fromNode m) - θ' (G.toNode m)) ^ 2 else 0) := fun m _ ↦ by
    split_ifs
    · exact mul_nonneg (G.susceptance_nonneg m) (sq_nonneg _)
    · exact le_rfl
  have he_zero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum_zero e (Finset.mem_univ e)
  simp only [he, ↓reduceIte] at he_zero
  exact sub_eq_zero.mp
    (sq_eq_zero_iff.mp ((mul_eq_zero.mp he_zero).resolve_left (G.susceptance_ne_zero e)))

/-- When a connected grid separates upon outaging branch `l` and the balanced bus injection `P`
vanishes on the cut-off island, `θ' = G.liftedInvSusceptanceMatrix *ᵥ P` takes identical values on
both endpoints of `l`. -/
theorem liftedInv_fromNode_eq_toNode_of_islanded {G : PowerGrid V E} {l : E}
    (hconn : G.IsRefConnected) (hsep : ¬ G.IsPostRefConnected l) {P : V → ℝ}
    (hbal : ∑ v : V, P v = 0) (hP_cut : ∀ v : V, ¬ G.IsPostRefReachable l v → P v = 0) :
    (G.liftedInvSusceptanceMatrix *ᵥ P) (G.fromNode l) =
      (G.liftedInvSusceptanceMatrix *ᵥ P) (G.toNode l) :=
  islanded_liftedInv_edge_zero hconn hsep hbal hP_cut l (Or.inl rfl)

/-- Under single-outage radial separation and zero injection on the cut-off island,
`θ' = G.liftedInvSusceptanceMatrix *ᵥ P` is constant across the entire cut-off island and equals its
common value at both endpoints of `l`. -/
theorem liftedInv_eq_fromNode_of_not_isPostRefReachable {G : PowerGrid V E} {l : E}
    (hconn : G.IsRefConnected) (hsep : ¬ G.IsPostRefConnected l) {P : V → ℝ}
    (hbal : ∑ v : V, P v = 0) (hP_cut : ∀ v : V, ¬ G.IsPostRefReachable l v → P v = 0) {v : V}
    (hv : ¬ G.IsPostRefReachable l v) :
    (G.liftedInvSusceptanceMatrix *ᵥ P) v =
      (G.liftedInvSusceptanceMatrix *ᵥ P) (G.fromNode l) := by
  set θ' := G.liftedInvSusceptanceMatrix *ᵥ P
  have hedge := islanded_liftedInv_edge_zero hconn hsep hbal hP_cut
  have hl_eq : θ' (G.fromNode l) = θ' (G.toNode l) := hedge l (Or.inl rfl)
  obtain ⟨_, u_cut, hend, _, hu_cut, hcomp⟩ :=
    exists_bridge_endpoints_of_not_isPostRefConnected hconn hsep
  have hconst : ∀ {z : V}, Relation.ReflTransGen (G.contActiveGraph l).Adj u_cut z →
      ¬ G.IsPostRefReachable l z ∧ θ' z = θ' u_cut := by
    intro z hz; induction hz with
    | refl => exact ⟨hu_cut, rfl⟩
    | @tail y w _ hadj ih =>
        refine ⟨fun hr ↦ ih.1 (hr.trans hadj.symm.reachable), ?_⟩
        obtain ⟨_, m, hm, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hadj
        · exact (hedge m (Or.inr ih.1)).symm.trans ih.2
        · exact (hedge m (Or.inr
            ((G.isPostRefReachable_fromNode_iff_toNode_of_ne hm).not.mpr ih.1))).trans ih.2
  have hv_eq := (hconst ((SimpleGraph.reachable_iff_reflTransGen u_cut v).mp ((hcomp v).mp hv))).2
  rcases hend with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact hv_eq.trans hl_eq.symm
  · exact hv_eq

/-- Under single-outage radial separation, for any balanced injection `P` vanishing on the cut-off
island, `θ' = G.liftedInvSusceptanceMatrix *ᵥ P` solves `G.contFullSusceptanceMatrix l *ᵥ θ' = P`.
-/
theorem contFullSusceptanceMatrix_mulVec_liftedInv_of_islanded {G : PowerGrid V E} {l : E}
    (hconn : G.IsRefConnected) (hsep : ¬ G.IsPostRefConnected l) {P : V → ℝ}
    (hbal : ∑ v : V, P v = 0) (hP_cut : ∀ v : V, ¬ G.IsPostRefReachable l v → P v = 0) :
    G.contFullSusceptanceMatrix l *ᵥ (G.liftedInvSusceptanceMatrix *ᵥ P) = P := by
  set θ' := G.liftedInvSusceptanceMatrix *ᵥ P
  have hl_eq : θ' (G.fromNode l) = θ' (G.toNode l) :=
    liftedInv_fromNode_eq_toNode_of_islanded hconn hsep hbal hP_cut
  rw [contFullSusceptanceMatrix_eq_sub_vecMulVec, Matrix.sub_mulVec,
    fullSusceptanceMatrix_mulVec_liftedInv_eq
      (isUnit_det_susceptanceMatrix_of_isRefConnected hconn) hbal, Matrix.smul_mulVec]
  have hrank1 :
      Matrix.vecMulVec (G.fullConnectivityMatrix l) (G.fullConnectivityMatrix l) *ᵥ θ' = 0 := by
    ext n; have hdot := G.fullConnectivityMatrix_mulVec_apply θ' l
    have hmul : (Matrix.vecMulVec (G.fullConnectivityMatrix l)
        (G.fullConnectivityMatrix l) *ᵥ θ') n =
        G.fullConnectivityMatrix l n * (G.fullConnectivityMatrix *ᵥ θ') l := by
      simp only [mulVec, dotProduct, Matrix.vecMulVec_apply, mul_assoc, ← Finset.mul_sum]
    rw [hmul, hdot, hl_eq, sub_self, mul_zero]; rfl
  rw [hrank1, smul_zero, sub_zero]

/-- Under single-outage radial separation and zero injection on the cut-off island, the post-
contingency branch flow vanishes on `m = l` and on every branch in the cut-off island. -/
theorem contLineSusceptance_mulVec_liftedInv_eq_zero_of_islanded {G : PowerGrid V E} {l m : E}
    (hconn : G.IsRefConnected) (hsep : ¬ G.IsPostRefConnected l) {P : V → ℝ}
    (hbal : ∑ v : V, P v = 0) (hP_cut : ∀ v : V, ¬ G.IsPostRefReachable l v → P v = 0)
    (hm : m = l ∨ ¬ G.IsPostRefReachable l (G.fromNode m)) :
    (G.contLineSusceptance l *ᵥ (G.liftedInvSusceptanceMatrix *ᵥ P)) m = 0 := by
  rw [contLineSusceptance_mulVec_apply,
    islanded_liftedInv_edge_zero hconn hsep hbal hP_cut m hm, sub_self, mul_zero]

/-- Under single-outage radial separation and zero injection on the cut-off island, post-
contingency branch flows induced by `θ' = G.liftedInvSusceptanceMatrix *ᵥ P` coincide on every
branch with the pre-contingency PTDF flows `G.ptdfMatrix *ᵥ P`. -/
theorem contLineSusceptance_mulVec_liftedInv_eq_ptdf_of_islanded {G : PowerGrid V E} {l : E}
    (hconn : G.IsRefConnected) (hsep : ¬ G.IsPostRefConnected l) {P : V → ℝ}
    (hbal : ∑ v : V, P v = 0) (hP_cut : ∀ v : V, ¬ G.IsPostRefReachable l v → P v = 0) :
    G.contLineSusceptance l *ᵥ (G.liftedInvSusceptanceMatrix *ᵥ P) = G.ptdfMatrix *ᵥ P := by
  rw [← G.lineSusceptance_mulVec_liftedInv_eq_ptdfMatrix P]; ext m
  rw [contLineSusceptance_mulVec_apply, lineSusceptance_mulVec_apply, contSusceptance_apply]
  split_ifs with hm
  · subst hm
    rw [liftedInv_fromNode_eq_toNode_of_islanded hconn hsep hbal hP_cut, sub_self, zero_mul,
      mul_zero]
  · rfl

end SystemSeparation

end PowerGrid

/-! ### 6. Concrete Multi-Bus Benchmark `PowerGrid` Instances -/

section Benchmarks

/-- Canonical two-bus single-branch transmission network (`0 → 1`, reactance `1`, `refBus = 0`). -/
@[expose] def twoBusGrid : PowerGrid (Fin 2) (Fin 1) where
  fromNode := fun _ ↦ 0
  toNode := fun _ ↦ 1
  reactance := fun _ ↦ 1
  refBus := 0
  reactance_pos := by intro _; norm_num
theorem twoBusGrid_def :
    twoBusGrid = ⟨fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ 1, 0, twoBusGrid.reactance_pos⟩ := rfl
@[simp, grind =] theorem twoBusGrid_fromNode (l : Fin 1) : twoBusGrid.fromNode l = 0 := rfl
@[simp, grind =] theorem twoBusGrid_toNode (l : Fin 1) : twoBusGrid.toNode l = 1 := rfl
@[simp, grind =] theorem twoBusGrid_reactance (l : Fin 1) : twoBusGrid.reactance l = 1 := rfl
@[simp, grind =] theorem twoBusGrid_refBus : twoBusGrid.refBus = 0 := rfl

/-- `twoBusGrid` is connected to its reference bus `0`. -/
theorem twoBusGrid_isRefConnected : twoBusGrid.IsRefConnected := by
  intro v; fin_cases v
  · exact SimpleGraph.Reachable.refl 0
  · exact SimpleGraph.Adj.reachable ⟨by decide, 0, trivial, Or.inl ⟨rfl, rfl⟩⟩

/-- Outaging the single branch of `twoBusGrid` disconnects bus `1` from `refBus = 0`. -/
theorem twoBusGrid_not_isPostRefConnected : ¬ twoBusGrid.IsPostRefConnected 0 := by
  intro h; have h1 := (PowerGrid.isPostRefReachable_iff twoBusGrid 0 1).mp (h 1)
  have hbot : twoBusGrid.contActiveGraph 0 = ⊥ := by
    ext u v; simp [PowerGrid.contActiveGraph_adj, Subsingleton.elim _ (0 : Fin 1)]
  rw [hbot] at h1; exact absurd (SimpleGraph.reachable_bot.mp h1) (by decide)

/-- Parametric three-bus meshed triangle grid with positive branch reactances `x₀, x₁, x₂` on
branches `0 : 1 → 0`, `1 : 2 → 0`, and `2 : 1 → 2` (`refBus = 0`). -/
@[expose] def triangleGrid (x₀ x₁ x₂ : ℝ) (hx₀ : 0 < x₀) (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) :
    PowerGrid (Fin 3) (Fin 3) where
  fromNode := ![1, 2, 1]
  toNode := ![0, 0, 2]
  reactance := ![x₀, x₁, x₂]
  refBus := 0
  reactance_pos := by intro l; fin_cases l <;> simpa
theorem triangleGrid_def (x₀ x₁ x₂ : ℝ) (hx₀ : 0 < x₀) (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) :
    triangleGrid x₀ x₁ x₂ hx₀ hx₁ hx₂ = ⟨![1, 2, 1], ![0, 0, 2], ![x₀, x₁, x₂], 0,
      (triangleGrid x₀ x₁ x₂ hx₀ hx₁ hx₂).reactance_pos⟩ := rfl
@[simp, grind =] theorem triangleGrid_fromNode (x₀ x₁ x₂ : ℝ) (hx₀ : 0 < x₀) (hx₁ : 0 < x₁)
    (hx₂ : 0 < x₂) (l : Fin 3) :
    (triangleGrid x₀ x₁ x₂ hx₀ hx₁ hx₂).fromNode l = (![1, 2, 1] : Fin 3 → Fin 3) l := rfl
@[simp, grind =] theorem triangleGrid_toNode (x₀ x₁ x₂ : ℝ) (hx₀ : 0 < x₀) (hx₁ : 0 < x₁)
    (hx₂ : 0 < x₂) (l : Fin 3) :
    (triangleGrid x₀ x₁ x₂ hx₀ hx₁ hx₂).toNode l = (![0, 0, 2] : Fin 3 → Fin 3) l := rfl
@[simp, grind =] theorem triangleGrid_reactance (x₀ x₁ x₂ : ℝ) (hx₀ : 0 < x₀) (hx₁ : 0 < x₁)
    (hx₂ : 0 < x₂) (l : Fin 3) :
    (triangleGrid x₀ x₁ x₂ hx₀ hx₁ hx₂).reactance l = (![x₀, x₁, x₂] : Fin 3 → ℝ) l := rfl
@[simp, grind =] theorem triangleGrid_refBus (x₀ x₁ x₂ : ℝ) (hx₀ : 0 < x₀) (hx₁ : 0 < x₁)
    (hx₂ : 0 < x₂) : (triangleGrid x₀ x₁ x₂ hx₀ hx₁ hx₂).refBus = 0 := rfl

/-- Every parametric `triangleGrid` remains connected to `refBus = 0` after any single-branch
outage `l : Fin 3`. -/
theorem triangleGrid_isPostRefConnected (x₀ x₁ x₂ : ℝ) (hx₀ : 0 < x₀) (hx₁ : 0 < x₁)
    (hx₂ : 0 < x₂) (l : Fin 3) :
    (triangleGrid x₀ x₁ x₂ hx₀ hx₁ hx₂).IsPostRefConnected l := by
  set G := triangleGrid x₀ x₁ x₂ hx₀ hx₁ hx₂
  have h01 : ∀ {k}, (0 : Fin 3) ≠ k → (G.contActiveGraph k).Adj 0 1 := fun hk ↦
    ⟨by decide, 0, hk, Or.inr ⟨rfl, rfl⟩⟩
  have h02 : ∀ {k}, (1 : Fin 3) ≠ k → (G.contActiveGraph k).Adj 0 2 := fun hk ↦
    ⟨by decide, 1, hk, Or.inr ⟨rfl, rfl⟩⟩
  have h12 : ∀ {k}, (2 : Fin 3) ≠ k → (G.contActiveGraph k).Adj 1 2 := fun hk ↦
    ⟨by decide, 2, hk, Or.inl ⟨rfl, rfl⟩⟩
  intro v; rw [PowerGrid.isPostRefReachable_iff]; fin_cases l <;> fin_cases v
  · exact SimpleGraph.Reachable.refl 0
  · exact (h02 (by decide)).reachable.trans (h12 (by decide)).symm.reachable
  · exact (h02 (by decide)).reachable
  · exact SimpleGraph.Reachable.refl 0
  · exact (h01 (by decide)).reachable
  · exact (h01 (by decide)).reachable.trans (h12 (by decide)).reachable
  · exact SimpleGraph.Reachable.refl 0
  · exact (h01 (by decide)).reachable
  · exact (h02 (by decide)).reachable

/-- Every parametric `triangleGrid` is connected to `refBus = 0`. -/
theorem triangleGrid_isRefConnected (x₀ x₁ x₂ : ℝ) (hx₀ : 0 < x₀) (hx₁ : 0 < x₁)
    (hx₂ : 0 < x₂) : (triangleGrid x₀ x₁ x₂ hx₀ hx₁ hx₂).IsRefConnected :=
  (triangleGrid_isPostRefConnected x₀ x₁ x₂ hx₀ hx₁ hx₂ 0).isRefConnected

/-- Four-bus meshed-plus-radial benchmark network (`refBus = 0`) with loop branches `0, 1, 2` and
radial spur `3 : 2 → 3`. -/
@[expose] noncomputable def fourBusLoopRadialGrid : PowerGrid (Fin 4) (Fin 4) where
  fromNode := ![1, 2, 1, 2]
  toNode := ![0, 0, 2, 3]
  reactance := ![1, 1, 1 / 2, 1]
  refBus := 0
  reactance_pos := by intro l; fin_cases l <;> norm_num
theorem fourBusLoopRadialGrid_def :
    fourBusLoopRadialGrid = ⟨![1, 2, 1, 2], ![0, 0, 2, 3], ![1, 1, 1 / 2, 1], 0,
      fourBusLoopRadialGrid.reactance_pos⟩ := rfl
@[simp, grind =] theorem fourBusLoopRadialGrid_fromNode (l : Fin 4) :
    fourBusLoopRadialGrid.fromNode l = (![1, 2, 1, 2] : Fin 4 → Fin 4) l := rfl
@[simp, grind =] theorem fourBusLoopRadialGrid_toNode (l : Fin 4) :
    fourBusLoopRadialGrid.toNode l = (![0, 0, 2, 3] : Fin 4 → Fin 4) l := rfl
@[simp, grind =] theorem fourBusLoopRadialGrid_reactance (l : Fin 4) :
    fourBusLoopRadialGrid.reactance l = (![1, 1, 1 / 2, 1] : Fin 4 → ℝ) l := rfl
@[simp, grind =] theorem fourBusLoopRadialGrid_refBus : fourBusLoopRadialGrid.refBus = 0 := rfl

/-- Outaging meshed loop branch `2` (`1 → 2`) in `fourBusLoopRadialGrid` preserves connectivity. -/
theorem fourBusLoopRadialGrid_isPostRefConnected_two :
    fourBusLoopRadialGrid.IsPostRefConnected 2 := by
  have h01 : (fourBusLoopRadialGrid.contActiveGraph 2).Adj 0 1 :=
    ⟨by decide, 0, by decide, Or.inr ⟨rfl, rfl⟩⟩
  have h02 : (fourBusLoopRadialGrid.contActiveGraph 2).Adj 0 2 :=
    ⟨by decide, 1, by decide, Or.inr ⟨rfl, rfl⟩⟩
  have h23 : (fourBusLoopRadialGrid.contActiveGraph 2).Adj 2 3 :=
    ⟨by decide, 3, by decide, Or.inl ⟨rfl, rfl⟩⟩
  intro v; rw [PowerGrid.isPostRefReachable_iff]; fin_cases v
  · exact SimpleGraph.Reachable.refl 0
  · exact h01.reachable
  · exact h02.reachable
  · exact h02.reachable.trans h23.reachable

/-- `fourBusLoopRadialGrid` is connected to `refBus = 0`. -/
theorem fourBusLoopRadialGrid_isRefConnected : fourBusLoopRadialGrid.IsRefConnected :=
  fourBusLoopRadialGrid_isPostRefConnected_two.isRefConnected

/-- Under outage of radial branch `3` (`2 → 3`) in `fourBusLoopRadialGrid`, bus `v` is reachable
from `refBus = 0` if and only if `v ≠ 3`. -/
theorem fourBusLoopRadialGrid_isPostRefReachable_three_iff (v : Fin 4) :
    fourBusLoopRadialGrid.IsPostRefReachable 3 v ↔ v ≠ 3 := by
  refine ⟨fun hr ↦ ?_, fun hv ↦ ?_⟩
  · have hrt := (SimpleGraph.reachable_iff_reflTransGen 0 v).mp hr
    induction hrt with
    | refl => decide
    | tail _ hadj _ =>
        obtain ⟨_, m, hm, hdir⟩ := hadj; fin_cases m
        · rcases hdir with ⟨_, rfl⟩ | ⟨rfl, _⟩ <;> decide
        · rcases hdir with ⟨_, rfl⟩ | ⟨rfl, _⟩ <;> decide
        · rcases hdir with ⟨_, rfl⟩ | ⟨rfl, _⟩ <;> decide
        · exact absurd rfl hm
  · fin_cases v
    · exact SimpleGraph.Reachable.refl 0
    · exact SimpleGraph.Adj.reachable ⟨by decide, 0, by decide, Or.inr ⟨rfl, rfl⟩⟩
    · exact SimpleGraph.Adj.reachable ⟨by decide, 1, by decide, Or.inr ⟨rfl, rfl⟩⟩
    · exact absurd rfl hv

/-- Outaging radial branch `3` separates bus `3` from `fourBusLoopRadialGrid`. -/
theorem fourBusLoopRadialGrid_not_isPostRefConnected_three :
    ¬ fourBusLoopRadialGrid.IsPostRefConnected 3 :=
  fun h ↦ (fourBusLoopRadialGrid_isPostRefReachable_three_iff 3).mp (h 3) rfl

/-- Exact cut-off island characterization `{v | ¬ IsPostRefReachable 3 v} = {3}` on
`fourBusLoopRadialGrid`. -/
theorem fourBusLoopRadialGrid_cutoffIsland_three :
    {v : Fin 4 | ¬ fourBusLoopRadialGrid.IsPostRefReachable 3 v} = {3} := by
  ext v; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff,
    fourBusLoopRadialGrid_isPostRefReachable_three_iff, not_not]

/-- Concrete witness of post-contingency nodal balance and PTDF flow recovery on
`fourBusLoopRadialGrid` under radial separation of branch `3`. -/
theorem fourBusLoopRadialGrid_islanded_recovery_witness :
    let P : Fin 4 → ℝ := ![-1, 1, 0, 0]
    let θ' : Fin 4 → ℝ := fourBusLoopRadialGrid.liftedInvSusceptanceMatrix *ᵥ P
    fourBusLoopRadialGrid.contFullSusceptanceMatrix 3 *ᵥ θ' = P ∧ θ' 2 = θ' 3 ∧
      fourBusLoopRadialGrid.contLineSusceptance 3 *ᵥ θ' =
        fourBusLoopRadialGrid.ptdfMatrix *ᵥ P := by
  intro P θ'
  have hbal : ∑ v : Fin 4, P v = 0 := by simp [P, Fin.sum_univ_four]
  have hP_cut : ∀ v : Fin 4, ¬ fourBusLoopRadialGrid.IsPostRefReachable 3 v → P v = 0 := by
    intro v hv
    rcases rfl : not_not.mp ((fourBusLoopRadialGrid_isPostRefReachable_three_iff v).not.mp hv)
    rfl
  exact ⟨PowerGrid.contFullSusceptanceMatrix_mulVec_liftedInv_of_islanded
      fourBusLoopRadialGrid_isRefConnected fourBusLoopRadialGrid_not_isPostRefConnected_three
      hbal hP_cut,
    PowerGrid.liftedInv_fromNode_eq_toNode_of_islanded
      fourBusLoopRadialGrid_isRefConnected fourBusLoopRadialGrid_not_isPostRefConnected_three
      hbal hP_cut,
    PowerGrid.contLineSusceptance_mulVec_liftedInv_eq_ptdf_of_islanded
      fourBusLoopRadialGrid_isRefConnected fourBusLoopRadialGrid_not_isPostRefConnected_three
      hbal hP_cut⟩

end Benchmarks

end Papers.arxiv_2407_14124
