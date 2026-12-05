module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhixiao Xiong, Fangyu Zong, Huigen Ye, Hua
   Xu, "NeuralQP: A General Hypergraph-based Optimization Framework for Large-scale QCQPs",
   arXiv:2410.03720, https://arxiv.org/abs/2410.03720. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_03720.InteriorPoint
public import Papers.arxiv_2410_03720.VRHSimulation

/-!
# Equivalence of `UniEGNN` / `MPNN` and Quadratic Programming Interior-Point Methods

Formalizes Lemma `\ref{lemma:CG}` (`alg:CG`), Theorem `\ref{theorem:UniEGNN_IPM}` (`alg:IPM`),
and their Levi-graph `MPNNNet` reductions on `fullVarRelHypergraph n m` from `arXiv:2410.03720v1`
(`main.tex`, Section 3.2 and Appendix B.3) under standard Lean
axioms, together with a non-diagonal `2 × 2` joint-hypotheses witness.

## Main declarations

- `Papers.«arxiv-2410.03720».qpDynFeat`: dynamic `(x, z)` / `(y, w)` / `(μ, 0)` node feature map.
- `Papers.«arxiv-2410.03720».exists_uniEGNNNet_eq_qpCGOutput`,
  `Papers.«arxiv-2410.03720».exists_mpnnNet_eq_qpCGOutput`: exact simulation of Algorithm
  `\ref{alg:CG}` by uniform `SUM`+`MEAN` `UniEGNNNet` and Levi-graph `MPNNNet`
  (Lemma `\ref{lemma:CG}`).
- `Papers.«arxiv-2410.03720».exists_uniEGNNNet_eq_qpIPMStep`,
  `Papers.«arxiv-2410.03720».exists_mpnnNet_eq_qpIPMStep`: single damped IPM step simulation.
- `Papers.«arxiv-2410.03720».exists_uniEGNNNet_eq_qpIPMIter`,
  `Papers.«arxiv-2410.03720».exists_mpnnNet_eq_qpIPMIter`: full `t`-step Algorithm `\ref{alg:IPM}`
  simulation from initial `(it₀, qpBarrierMu it₀)` (Theorem `\ref{theorem:UniEGNN_IPM}`).
- `Papers.«arxiv-2410.03720».exists_nondiag_qpIPMIter_uniEGNNNet_witness`: non-vacuous
  non-diagonal `2 × 2` convex QP witness jointly satisfying all hypotheses and KKT invariants.

## Source correspondence

- Section 3.2 & Appendix B.3 (`main.tex:260-270, 803-872`, Lemma `\ref{lemma:CG}`,
  Theorem `\ref{theorem:UniEGNN_IPM}`): distributed `SUM`+`MEAN` realizations of nested
  Hestenes--Stiefel CG (`(X⁻¹ Z + Q)⁻¹` and Schur complement `P`), barrier parameter `μ`,
  boundary steplength `qpPositivityStep`, and damped IPM updates.
-/

public section

namespace Papers.arxiv_2410_03720

open Matrix
open scoped Hypergraph

/-! ### Register layout and bundled `SUM`+`MEAN` simulation combinators -/

section RegisterLayout

local notation "vX" => (0 : Fin 12)
local notation "vZ" => (1 : Fin 12)
local notation "vC" => (2 : Fin 12)
local notation "vAT" => (3 : Fin 12)
local notation "vQX" => (4 : Fin 12)
local notation "vInRhs" => (5 : Fin 12)
local notation "vInX" => (6 : Fin 12)
local notation "vInV" => (7 : Fin 12)
local notation "vInP" => (8 : Fin 12)
local notation "vInU" => (9 : Fin 12)
local notation "vScl" => (10 : Fin 12)
local notation "vDz" => (11 : Fin 12)

local notation "cY" => (0 : Fin 12)
local notation "cW" => (1 : Fin 12)
local notation "cDy" => (2 : Fin 12)
local notation "cV" => (3 : Fin 12)
local notation "cP" => (4 : Fin 12)
local notation "cU" => (5 : Fin 12)
local notation "cAx" => (6 : Fin 12)
local notation "cScl" => (7 : Fin 12)
local notation "cDw" => (8 : Fin 12)

local notation "oMu" => (0 : Fin 12)
local notation "oVdotV" => (1 : Fin 12)
local notation "oPdotU" => (2 : Fin 12)
local notation "oOutVVNew" => (3 : Fin 12)
local notation "oInVV" => (4 : Fin 12)
local notation "oInPU" => (5 : Fin 12)
local notation "oInVVNew" => (6 : Fin 12)
local notation "oAlphaVar" => (7 : Fin 12)
local notation "oAlphaCon" => (8 : Fin 12)

private structure SimOp (n m : ℕ) [NeZero n] [NeZero m] where
  run : QPInstance n m → VRHWorkspace n m 12 → VRHWorkspace n m 12
  sim : VRHSimulates (fun I : QPInstance n m ↦ I.Q.IsSymm) run

private theorem simSymm_of_true {n m K : ℕ}
    {s : QPInstance n m → VRHWorkspace n m K → VRHWorkspace n m K}
    (h : VRHSimulates (fun _ ↦ True) s) : VRHSimulates (fun I ↦ I.Q.IsSymm) s :=
  h.mono fun _ _ ↦ trivial

private noncomputable def SimOp.comp {n m : ℕ} [NeZero n] [NeZero m]
    (a b : SimOp n m) : SimOp n m :=
  ⟨fun I ws ↦ b.run I (a.run I ws), a.sim.append b.sim⟩

private noncomputable def SimOp.iter {n m : ℕ} [NeZero n] [NeZero m]
    (a : SimOp n m) (T : ℕ) : SimOp n m :=
  ⟨fun I ws ↦ (a.run I)^[T] ws, a.sim.replicate T⟩

private noncomputable def varLocalSim {n m : ℕ} [NeZero n] [NeZero m]
    (fVar : (Fin 12 → ℝ) → Fin 12 → ℝ) : SimOp n m :=
  ⟨fun _ ws ↦ ⟨fun i ↦ fVar (ws.varReg i), ws.conReg, ws.objReg⟩,
    simSymm_of_true (vrhSimulates_local n m fVar (fun _ cr ↦ cr) id)⟩

private noncomputable def conLocalSim {n m : ℕ} [NeZero n] [NeZero m]
    (fCon : ℝ → (Fin 12 → ℝ) → Fin 12 → ℝ) : SimOp n m :=
  ⟨fun I ws ↦ ⟨ws.varReg, fun k ↦ fCon (I.b k) (ws.conReg k), ws.objReg⟩,
    simSymm_of_true (vrhSimulates_local n m id fCon id)⟩

private noncomputable def objLocalSim {n m : ℕ} [NeZero n] [NeZero m]
    (fObj : (Fin 12 → ℝ) → Fin 12 → ℝ) : SimOp n m :=
  ⟨fun _ ws ↦ ⟨ws.varReg, ws.conReg, fObj ws.objReg⟩,
    simSymm_of_true (vrhSimulates_local n m id (fun _ cr ↦ cr) fObj)⟩

private noncomputable def varConLocalSim {n m : ℕ} [NeZero n] [NeZero m]
    (fVar : (Fin 12 → ℝ) → Fin 12 → ℝ) (fCon : ℝ → (Fin 12 → ℝ) → Fin 12 → ℝ) : SimOp n m :=
  ⟨fun I ws ↦ ⟨fun i ↦ fVar (ws.varReg i), fun k ↦ fCon (I.b k) (ws.conReg k), ws.objReg⟩,
    simSymm_of_true (vrhSimulates_local n m fVar fCon id)⟩

private noncomputable def allLocalSim {n m : ℕ} [NeZero n] [NeZero m]
    (fVar : (Fin 12 → ℝ) → Fin 12 → ℝ) (fCon : ℝ → (Fin 12 → ℝ) → Fin 12 → ℝ)
    (fObj : (Fin 12 → ℝ) → Fin 12 → ℝ) : SimOp n m :=
  ⟨fun I ws ↦ ⟨fun i ↦ fVar (ws.varReg i), fun k ↦ fCon (I.b k) (ws.conReg k), fObj ws.objReg⟩,
    simSymm_of_true (vrhSimulates_local n m fVar fCon fObj)⟩

private noncomputable def mulVecASim {n m : ℕ} [NeZero n] [NeZero m]
    (src dst : Fin 12) : SimOp n m :=
  ⟨_, simSymm_of_true (vrhSimulates_mulVecA n m src dst)⟩

private noncomputable def mulVecATSim {n m : ℕ} [NeZero n] [NeZero m]
    (src dst : Fin 12) : SimOp n m :=
  ⟨_, simSymm_of_true (vrhSimulates_mulVecAT n m src dst)⟩

private noncomputable def vecCSim {n m : ℕ} [NeZero n] [NeZero m] (dst : Fin 12) : SimOp n m :=
  ⟨_, simSymm_of_true (vrhSimulates_vecC n m dst)⟩

private noncomputable def mulVecQSim {n m : ℕ} [NeZero n] [NeZero m]
    (src dst : Fin 12) : SimOp n m :=
  ⟨_, vrhSimulates_mulVecQ n m src dst⟩

private noncomputable def varSumSim {n m : ℕ} [NeZero n] [NeZero m]
    (f : (Fin 12 → ℝ) → ℝ) (dst : Fin 12) : SimOp n m :=
  ⟨_, simSymm_of_true (vrhSimulates_varSum n m f dst)⟩

private noncomputable def varMinSim {n m : ℕ} [NeZero n] [NeZero m]
    (f : (Fin 12 → ℝ) → ℝ) (dst : Fin 12) : SimOp n m :=
  ⟨_, simSymm_of_true (vrhSimulates_varMin n m f dst)⟩

private noncomputable def bcastVarSim {n m : ℕ} [NeZero n] [NeZero m]
    (f : (Fin 12 → ℝ) → ℝ) (dst : Fin 12) : SimOp n m :=
  ⟨_, simSymm_of_true (vrhSimulates_broadcastVar n m f dst)⟩

private noncomputable def conSumSim {n m : ℕ} [NeZero n] [NeZero m]
    (g : (Fin 12 → ℝ) → ℝ) (dst : Fin 12) : SimOp n m :=
  ⟨_, simSymm_of_true (vrhSimulates_conSum n m g dst)⟩

private noncomputable def conMinSim {n m : ℕ} [NeZero n] [NeZero m]
    (g : (Fin 12 → ℝ) → ℝ) (dst : Fin 12) : SimOp n m :=
  ⟨_, simSymm_of_true (vrhSimulates_conMin n m g dst)⟩

private noncomputable def bcastConSim {n m : ℕ} [NeZero n] [NeZero m]
    (f : (Fin 12 → ℝ) → ℝ) (dst : Fin 12) : SimOp n m :=
  ⟨_, simSymm_of_true (vrhSimulates_broadcastCon n m f dst)⟩

private lemma mulVecA_varReg {n m : ℕ} [NeZero n] [NeZero m] (s d I ws) :
    ((mulVecASim (n := n) (m := m) s d).run I ws).varReg = ws.varReg := rfl
private lemma mulVecA_conReg {n m : ℕ} [NeZero n] [NeZero m] (s d I ws k r) :
    ((mulVecASim (n := n) (m := m) s d).run I ws).conReg k r =
      if r = d then (I.A *ᵥ fun i ↦ ws.varReg i s) k else ws.conReg k r :=
  Function.update_apply _ _ _ _
private lemma mulVecA_objReg {n m : ℕ} [NeZero n] [NeZero m] (s d I ws) :
    ((mulVecASim (n := n) (m := m) s d).run I ws).objReg = ws.objReg := rfl

private lemma mulVecAT_varReg {n m : ℕ} [NeZero n] [NeZero m] (s d I ws i r) :
    ((mulVecATSim (n := n) (m := m) s d).run I ws).varReg i r =
      if r = d then (I.Aᵀ *ᵥ fun k ↦ ws.conReg k s) i else ws.varReg i r :=
  Function.update_apply _ _ _ _
private lemma mulVecAT_conReg {n m : ℕ} [NeZero n] [NeZero m] (s d I ws) :
    ((mulVecATSim (n := n) (m := m) s d).run I ws).conReg = ws.conReg := rfl
private lemma mulVecAT_objReg {n m : ℕ} [NeZero n] [NeZero m] (s d I ws) :
    ((mulVecATSim (n := n) (m := m) s d).run I ws).objReg = ws.objReg := rfl

private lemma vecC_varReg {n m : ℕ} [NeZero n] [NeZero m] (d I ws i r) :
    ((vecCSim (n := n) (m := m) d).run I ws).varReg i r =
      if r = d then I.c i else ws.varReg i r :=
  Function.update_apply _ _ _ _
private lemma vecC_conReg {n m : ℕ} [NeZero n] [NeZero m] (d I ws) :
    ((vecCSim (n := n) (m := m) d).run I ws).conReg = ws.conReg := rfl
private lemma vecC_objReg {n m : ℕ} [NeZero n] [NeZero m] (d I ws) :
    ((vecCSim (n := n) (m := m) d).run I ws).objReg = ws.objReg := rfl

private lemma mulVecQ_varReg {n m : ℕ} [NeZero n] [NeZero m] (s d I ws i r) :
    ((mulVecQSim (n := n) (m := m) s d).run I ws).varReg i r =
      if r = d then (I.Q *ᵥ fun j ↦ ws.varReg j s) i else ws.varReg i r :=
  Function.update_apply _ _ _ _
private lemma mulVecQ_conReg {n m : ℕ} [NeZero n] [NeZero m] (s d I ws) :
    ((mulVecQSim (n := n) (m := m) s d).run I ws).conReg = ws.conReg := rfl
private lemma mulVecQ_objReg {n m : ℕ} [NeZero n] [NeZero m] (s d I ws) :
    ((mulVecQSim (n := n) (m := m) s d).run I ws).objReg = ws.objReg := rfl

private lemma varSum_varReg {n m : ℕ} [NeZero n] [NeZero m] (f d I ws) :
    ((varSumSim (n := n) (m := m) f d).run I ws).varReg = ws.varReg := rfl
private lemma varSum_conReg {n m : ℕ} [NeZero n] [NeZero m] (f d I ws) :
    ((varSumSim (n := n) (m := m) f d).run I ws).conReg = ws.conReg := rfl
private lemma varSum_objReg {n m : ℕ} [NeZero n] [NeZero m] (f d I ws r) :
    ((varSumSim (n := n) (m := m) f d).run I ws).objReg r =
      if r = d then ∑ i : Fin n, f (ws.varReg i) else ws.objReg r :=
  Function.update_apply _ _ _ _

private lemma varMin_varReg {n m : ℕ} [NeZero n] [NeZero m] (f d I ws) :
    ((varMinSim (n := n) (m := m) f d).run I ws).varReg = ws.varReg := rfl
private lemma varMin_conReg {n m : ℕ} [NeZero n] [NeZero m] (f d I ws) :
    ((varMinSim (n := n) (m := m) f d).run I ws).conReg = ws.conReg := rfl
private lemma varMin_objReg {n m : ℕ} [NeZero n] [NeZero m] (f d I ws r) :
    ((varMinSim (n := n) (m := m) f d).run I ws).objReg r =
      if r = d then Finset.univ.inf' Finset.univ_nonempty fun i ↦ f (ws.varReg i)
      else ws.objReg r :=
  Function.update_apply _ _ _ _

private lemma bcastVar_varReg {n m : ℕ} [NeZero n] [NeZero m] (f d I ws i r) :
    ((bcastVarSim (n := n) (m := m) f d).run I ws).varReg i r =
      if r = d then f ws.objReg else ws.varReg i r :=
  Function.update_apply _ _ _ _
private lemma bcastVar_conReg {n m : ℕ} [NeZero n] [NeZero m] (f d I ws) :
    ((bcastVarSim (n := n) (m := m) f d).run I ws).conReg = ws.conReg := rfl
private lemma bcastVar_objReg {n m : ℕ} [NeZero n] [NeZero m] (f d I ws) :
    ((bcastVarSim (n := n) (m := m) f d).run I ws).objReg = ws.objReg := rfl

private lemma conSum_varReg {n m : ℕ} [NeZero n] [NeZero m] (g d I ws) :
    ((conSumSim (n := n) (m := m) g d).run I ws).varReg = ws.varReg := rfl
private lemma conSum_conReg {n m : ℕ} [NeZero n] [NeZero m] (g d I ws) :
    ((conSumSim (n := n) (m := m) g d).run I ws).conReg = ws.conReg := rfl
private lemma conSum_objReg {n m : ℕ} [NeZero n] [NeZero m] (g d I ws r) :
    ((conSumSim (n := n) (m := m) g d).run I ws).objReg r =
      if r = d then ∑ k : Fin m, g (ws.conReg k) else ws.objReg r :=
  Function.update_apply _ _ _ _

private lemma conMin_varReg {n m : ℕ} [NeZero n] [NeZero m] (g d I ws) :
    ((conMinSim (n := n) (m := m) g d).run I ws).varReg = ws.varReg := rfl
private lemma conMin_conReg {n m : ℕ} [NeZero n] [NeZero m] (g d I ws) :
    ((conMinSim (n := n) (m := m) g d).run I ws).conReg = ws.conReg := rfl
private lemma conMin_objReg {n m : ℕ} [NeZero n] [NeZero m] (g d I ws r) :
    ((conMinSim (n := n) (m := m) g d).run I ws).objReg r =
      if r = d then Finset.univ.inf' Finset.univ_nonempty fun k ↦ g (ws.conReg k)
      else ws.objReg r :=
  Function.update_apply _ _ _ _

private lemma bcastCon_varReg {n m : ℕ} [NeZero n] [NeZero m] (f d I ws) :
    ((bcastConSim (n := n) (m := m) f d).run I ws).varReg = ws.varReg := rfl
private lemma bcastCon_conReg {n m : ℕ} [NeZero n] [NeZero m] (f d I ws k r) :
    ((bcastConSim (n := n) (m := m) f d).run I ws).conReg k r =
      if r = d then f ws.objReg else ws.conReg k r :=
  Function.update_apply _ _ _ _
private lemma bcastCon_objReg {n m : ℕ} [NeZero n] [NeZero m] (f d I ws) :
    ((bcastConSim (n := n) (m := m) f d).run I ws).objReg = ws.objReg := rfl

/-! ### Inner CG solver for `(qpPrimalMatrix I it)⁻¹ *ᵥ rhs` -/

private noncomputable def innerCGInitSim (n m : ℕ) [NeZero n] [NeZero m] : SimOp n m :=
  varLocalSim fun vr r ↦
    if r = vInX then 0 else if r = vInV then -vr vInRhs else if r = vInP then vr vInRhs else vr r

private noncomputable def innerCGStepSim (n m : ℕ) [NeZero n] [NeZero m] : SimOp n m :=
  (mulVecQSim vInP vInU)
  |>.comp (varLocalSim fun vr r ↦ if r = vInU then (vr vZ / vr vX) * vr vInP + vr vInU else vr r)
  |>.comp (varSumSim (fun vr ↦ vr vInV * vr vInV) oInVV)
  |>.comp (varSumSim (fun vr ↦ vr vInP * vr vInU) oInPU)
  |>.comp (bcastVarSim (fun o ↦ o oInVV / o oInPU) vScl)
  |>.comp (varLocalSim fun vr r ↦
    if r = vInX then vr vInX + vr vScl * vr vInP
    else if r = vInV then vr vInV + vr vScl * vr vInU else vr r)
  |>.comp (varSumSim (fun vr ↦ vr vInV * vr vInV) oInVVNew)
  |>.comp (bcastVarSim (fun o ↦ o oInVVNew / o oInVV) vScl)
  |>.comp (varLocalSim fun vr r ↦ if r = vInP then -vr vInV + vr vScl * vr vInP else vr r)

private noncomputable def innerCGSolveSim (n m : ℕ) [NeZero n] [NeZero m] : SimOp n m :=
  (innerCGInitSim n m).comp ((innerCGStepSim n m).iter n)

private lemma innerCGStep_pres {n m : ℕ} [NeZero n] [NeZero m] (I : QPInstance n m)
    (ws : VRHWorkspace n m 12) :
    (∀ i, ((innerCGStepSim n m).run I ws).varReg i vX = ws.varReg i vX) ∧
    (∀ i, ((innerCGStepSim n m).run I ws).varReg i vZ = ws.varReg i vZ) ∧
    (∀ i, ((innerCGStepSim n m).run I ws).varReg i vInRhs = ws.varReg i vInRhs) ∧
    ((innerCGStepSim n m).run I ws).conReg = ws.conReg ∧
    ((innerCGStepSim n m).run I ws).objReg oMu = ws.objReg oMu := by
  simp [innerCGStepSim, SimOp.comp, varLocalSim, bcastVar_varReg, bcastVar_conReg,
    bcastVar_objReg, varSum_varReg, varSum_conReg, varSum_objReg, mulVecQ_varReg, mulVecQ_conReg,
    mulVecQ_objReg]

private lemma innerCGSolve_spec {n m : ℕ} [NeZero n] [NeZero m] (I : QPInstance n m)
    (it : QPIterate n m) (hQ : I.Q.PosSemidef) (hit : it.IsInterior) (ws : VRHWorkspace n m 12)
    (hx : ∀ i, ws.varReg i vX = it.x i) (hz : ∀ i, ws.varReg i vZ = it.z i) :
    let rhs : Fin n → ℝ := fun i ↦ ws.varReg i vInRhs
    (∀ i, ((innerCGSolveSim n m).run I ws).varReg i vInX = ((qpPrimalMatrix I it)⁻¹ *ᵥ rhs) i) ∧
    (∀ i, ((innerCGSolveSim n m).run I ws).varReg i vX = it.x i) ∧
    (∀ i, ((innerCGSolveSim n m).run I ws).varReg i vZ = it.z i) ∧
    ((innerCGSolveSim n m).run I ws).conReg = ws.conReg ∧
    ((innerCGSolveSim n m).run I ws).objReg oMu = ws.objReg oMu := by
  intro rhs
  let seq : ℕ → VRHWorkspace n m 12 :=
    fun k ↦ ((innerCGStepSim n m).run I)^[k] ((innerCGInitSim n m).run I ws)
  have hpres : ∀ k, (∀ i, (seq k).varReg i vX = it.x i) ∧
      (∀ i, (seq k).varReg i vZ = it.z i) ∧
      (∀ i, (seq k).varReg i vInRhs = ws.varReg i vInRhs) ∧
      (seq k).conReg = ws.conReg ∧ (seq k).objReg oMu = ws.objReg oMu := by
    intro k; induction k with
    | zero =>
      simp [seq, innerCGInitSim, varLocalSim, hx, hz]
    | succ k ih =>
      simp only [seq, Function.iterate_succ_apply'] at ih ⊢
      obtain ⟨p1, p2, p3, p4, p5⟩ := innerCGStep_pres I (((innerCGStepSim n m).run I)^[k] _)
      exact ⟨fun i ↦ (p1 i).trans (ih.1 i), fun i ↦ (p2 i).trans (ih.2.1 i),
        fun i ↦ (p3 i).trans (ih.2.2.1 i), p4.trans ih.2.2.2.1, p5.trans ih.2.2.2.2⟩
  have hrec := Matrix.hestenesStiefelIter_of_negRes_mulVec_rec (qpPrimalMatrix I it) rhs 0
    (fun k i ↦ (seq k).varReg i vInX) (fun k i ↦ (seq k).varReg i vInV)
    (fun k i ↦ (seq k).varReg i vInP)
    (by ext i; simp [seq, innerCGInitSim, varLocalSim])
    (by ext i; simp [seq, innerCGInitSim, varLocalSim, rhs])
    (by ext i; simp [seq, innerCGInitSim, varLocalSim])
    (fun k ↦ by
      have hseq_succ : seq (k + 1) = (innerCGStepSim n m).run I (seq k) :=
        Function.iterate_succ_apply' _ k _
      have hu : ∀ i, (qpPrimalMatrix I it *ᵥ fun j ↦ (seq k).varReg j vInP) i =
          ((seq k).varReg i vZ / (seq k).varReg i vX) * (seq k).varReg i vInP +
            (I.Q *ᵥ fun j ↦ (seq k).varReg j vInP) i := fun i ↦ by
        rw [qpPrimalMatrix_def, add_mulVec, Optimization.InteriorPoint.ipmScalingInvDiag_def,
          Pi.add_apply, mulVec_diagonal, (hpres k).1 i, (hpres k).2.1 i]
      refine ⟨funext fun i ↦ ?_, funext fun i ↦ ?_, funext fun i ↦ ?_⟩
      · rw [hseq_succ]
        simp [innerCGStepSim, SimOp.comp, varLocalSim, bcastVar_varReg, varSum_varReg,
          varSum_objReg, mulVecQ_varReg, dotProduct, hu]
      · rw [hseq_succ]
        simp [innerCGStepSim, SimOp.comp, varLocalSim, bcastVar_varReg, varSum_varReg,
          varSum_objReg, mulVecQ_varReg, dotProduct, hu]
      · rw [hseq_succ]
        simp [innerCGStepSim, SimOp.comp, varLocalSim, bcastVar_varReg, bcastVar_objReg,
          varSum_varReg, varSum_objReg, mulVecQ_varReg, dotProduct]) n
  have hfin := (Matrix.mulVec_hestenesStiefelIter_x_of_card_le (posDef_qpPrimalMatrix hQ hit)
    rhs 0 (by simp : Fintype.card (Fin n) ≤ n)).1
  have hxeq : (fun i ↦ ((innerCGSolveSim n m).run I ws).varReg i vInX) =
      ((qpPrimalMatrix I it).hestenesStiefelIter (WithLp.toLp 2 rhs) 0 n).x.ofLp := by
    have := congrArg (WithLp.ofLp (p := 2)) hrec.1
    simpa [WithLp.toLp_zero, seq, innerCGSolveSim, SimOp.comp, SimOp.iter] using this
  obtain ⟨p1, p2, _, p4, p5⟩ := hpres n
  exact ⟨fun i ↦ congrFun (hxeq.trans hfin) i, p1, p2, p4, p5⟩

/-! ### Outer Schur-complement CG solver (`qpCGOutput`) -/

private noncomputable def outerCGInitPrepSim (n m : ℕ) [NeZero n] [NeZero m] : SimOp n m :=
  (vecCSim vC)
  |>.comp (mulVecATSim cY vAT)
  |>.comp (mulVecQSim vX vQX)
  |>.comp (bcastVarSim (fun o ↦ o oMu) vScl)
  |>.comp (bcastConSim (fun o ↦ o oMu) cScl)
  |>.comp (varLocalSim fun vr r ↦
    if r = vInRhs then vr vC - vr vAT + vr vQX - vr vScl / vr vX else vr r)

private noncomputable def outerCGInitSim (n m : ℕ) [NeZero n] [NeZero m] : SimOp n m :=
  (outerCGInitPrepSim n m)
  |>.comp (innerCGSolveSim n m)
  |>.comp (mulVecASim vInX cAx)
  |>.comp (mulVecASim vX cU)
  |>.comp (conLocalSim fun bVal cr r ↦
    let rhs := (bVal - cr cU + cr cScl / cr cY) + cr cAx
    if r = cDy then 0 else if r = cV then -rhs else if r = cP then rhs else cr r)

private noncomputable def outerCGStepSim (n m : ℕ) [NeZero n] [NeZero m] : SimOp n m :=
  (mulVecATSim cP vAT)
  |>.comp (varLocalSim fun vr r ↦ if r = vInRhs then vr vAT else vr r)
  |>.comp (innerCGSolveSim n m)
  |>.comp (mulVecASim vInX cAx)
  |>.comp (conLocalSim fun _ cr r ↦
    if r = cU then cr cAx + (cr cW / cr cY) * cr cP else cr r)
  |>.comp (conSumSim (fun cr ↦ cr cV * cr cV) oVdotV)
  |>.comp (conSumSim (fun cr ↦ cr cP * cr cU) oPdotU)
  |>.comp (bcastConSim (fun o ↦ o oVdotV / o oPdotU) cScl)
  |>.comp (conLocalSim fun _ cr r ↦
    if r = cDy then cr cDy + cr cScl * cr cP
    else if r = cV then cr cV + cr cScl * cr cU else cr r)
  |>.comp (conSumSim (fun cr ↦ cr cV * cr cV) oOutVVNew)
  |>.comp (bcastConSim (fun o ↦ o oOutVVNew / o oVdotV) cScl)
  |>.comp (conLocalSim fun _ cr r ↦ if r = cP then -cr cV + cr cScl * cr cP else cr r)

private noncomputable def outerCGSolveSim (n m : ℕ) [NeZero n] [NeZero m] : SimOp n m :=
  (outerCGInitSim n m).comp ((outerCGStepSim n m).iter m)

private lemma outerCGSolve_spec {n m : ℕ} [NeZero n] [NeZero m] (I : QPInstance n m)
    (it : QPIterate n m) (μ : ℝ) (hQ : I.Q.PosSemidef) (hit : it.IsInterior)
    (ws : VRHWorkspace n m 12) (hx : ∀ i, ws.varReg i vX = it.x i)
    (hz : ∀ i, ws.varReg i vZ = it.z i) (hy : ∀ k, ws.conReg k cY = it.y k)
    (hw : ∀ k, ws.conReg k cW = it.w k) (hmu : ws.objReg oMu = μ) :
    (∀ k, ((outerCGSolveSim n m).run I ws).conReg k cDy = qpCGOutput I it μ k) ∧
    (∀ i, ((outerCGSolveSim n m).run I ws).varReg i vX = it.x i) ∧
    (∀ i, ((outerCGSolveSim n m).run I ws).varReg i vZ = it.z i) ∧
    (∀ k, ((outerCGSolveSim n m).run I ws).conReg k cY = it.y k) ∧
    (∀ k, ((outerCGSolveSim n m).run I ws).conReg k cW = it.w k) ∧
    ((outerCGSolveSim n m).run I ws).objReg oMu = μ := by
  let s6 := (outerCGInitPrepSim n m).run I ws
  have hs6x : ∀ i, s6.varReg i vX = it.x i := fun i ↦ by
    simp [s6, outerCGInitPrepSim, SimOp.comp, varLocalSim, bcastCon_varReg, bcastVar_varReg,
      mulVecQ_varReg, mulVecAT_varReg, vecC_varReg, hx i]
  have hs6z : ∀ i, s6.varReg i vZ = it.z i := fun i ↦ by
    simp [s6, outerCGInitPrepSim, SimOp.comp, varLocalSim, bcastCon_varReg, bcastVar_varReg,
      mulVecQ_varReg, mulVecAT_varReg, vecC_varReg, hz i]
  have hs6rhs : (fun i ↦ s6.varReg i vInRhs) =
      fun i ↦ I.c i - (I.Aᵀ *ᵥ it.y) i + (I.Q *ᵥ it.x) i - μ / it.x i := by
    ext i
    have hX : (fun j ↦ ws.varReg j vX) = it.x := funext hx
    have hY : (fun k ↦ ws.conReg k cY) = it.y := funext hy
    simp [s6, outerCGInitPrepSim, SimOp.comp, varLocalSim, bcastCon_varReg, bcastVar_varReg,
      mulVecQ_varReg, mulVecQ_objReg, mulVecAT_varReg, mulVecAT_objReg, vecC_varReg, vecC_conReg,
      vecC_objReg, hX, hY, hmu, hx i]
  have hs6con : ∀ k r, s6.conReg k r = if r = cScl then μ else ws.conReg k r := fun k r ↦ by
    simp [s6, outerCGInitPrepSim, SimOp.comp, varLocalSim, bcastCon_conReg, bcastVar_conReg,
      bcastVar_objReg, mulVecQ_conReg, mulVecQ_objReg, mulVecAT_conReg, mulVecAT_objReg,
      vecC_conReg, vecC_objReg, hmu]
  have hs6mu : s6.objReg oMu = μ := by
    simp [s6, outerCGInitPrepSim, SimOp.comp, varLocalSim, bcastCon_objReg, bcastVar_objReg,
      mulVecQ_objReg, mulVecAT_objReg, vecC_objReg, hmu]
  let s6' := (innerCGSolveSim n m).run I s6
  have hspec6 := innerCGSolve_spec I it hQ hit s6 hs6x hs6z
  change (∀ i, s6'.varReg i vInX = ((qpPrimalMatrix I it)⁻¹ *ᵥ fun i ↦ s6.varReg i vInRhs) i) ∧
    (∀ i, s6'.varReg i vX = it.x i) ∧ (∀ i, s6'.varReg i vZ = it.z i) ∧
    s6'.conReg = s6.conReg ∧ s6'.objReg oMu = s6.objReg oMu at hspec6
  rcases hspec6 with ⟨hi_inv, hi_x, hi_z, hi_con, hi_mu⟩
  let s0 := (outerCGInitSim n m).run I ws
  have hs6'eq : (innerCGSolveSim n m).run I ((outerCGInitPrepSim n m).run I ws) = s6' := rfl
  have hs0_pres : (∀ i, s0.varReg i vX = it.x i) ∧ (∀ i, s0.varReg i vZ = it.z i) ∧
      (∀ k, s0.conReg k cY = it.y k) ∧ (∀ k, s0.conReg k cW = it.w k) ∧ s0.objReg oMu = μ := by
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, ?_⟩
    · simp [s0, outerCGInitSim, SimOp.comp, conLocalSim, mulVecA_varReg, hs6'eq, hi_x i]
    · simp [s0, outerCGInitSim, SimOp.comp, conLocalSim, mulVecA_varReg, hs6'eq, hi_z i]
    · simp [s0, outerCGInitSim, SimOp.comp, conLocalSim, mulVecA_conReg, hs6'eq, hi_con, hs6con,
        hy k]
    · simp [s0, outerCGInitSim, SimOp.comp, conLocalSim, mulVecA_conReg, hs6'eq, hi_con, hs6con,
        hw k]
    · simp [s0, outerCGInitSim, SimOp.comp, conLocalSim, mulVecA_objReg, hs6'eq, hi_mu, hs6mu]
  have hs0_rhs : ∀ k, s0.conReg k cP = qpSchurRhs I it μ k := fun k ↦ by
    have hiX : (fun i ↦ s6'.varReg i vInX) = (qpPrimalMatrix I it)⁻¹ *ᵥ
        (fun i ↦ I.c i - (I.Aᵀ *ᵥ it.y) i + (I.Q *ᵥ it.x) i - μ / it.x i) := by
      ext i; rw [hi_inv i, hs6rhs]
    have hX : (fun i ↦ s6'.varReg i vX) = it.x := funext hi_x
    simp [s0, outerCGInitSim, SimOp.comp, conLocalSim, mulVecA_varReg, mulVecA_conReg, hs6'eq,
      hi_con, hs6con, hy k, hX, hiX, qpSchurRhs_apply]
  let seq : ℕ → VRHWorkspace n m 12 := fun t ↦ ((outerCGStepSim n m).run I)^[t] s0
  have hstep : ∀ w : VRHWorkspace n m 12,
      (∀ i, w.varReg i vX = it.x i) → (∀ i, w.varReg i vZ = it.z i) →
      (∀ k, w.conReg k cY = it.y k) → (∀ k, w.conReg k cW = it.w k) → w.objReg oMu = μ →
      (∀ i, ((outerCGStepSim n m).run I w).varReg i vX = it.x i) ∧
      (∀ i, ((outerCGStepSim n m).run I w).varReg i vZ = it.z i) ∧
      (∀ k, ((outerCGStepSim n m).run I w).conReg k cY = it.y k) ∧
      (∀ k, ((outerCGStepSim n m).run I w).conReg k cW = it.w k) ∧
      ((outerCGStepSim n m).run I w).objReg oMu = μ ∧
      let p : Fin m → ℝ := fun k ↦ w.conReg k cP
      let u : Fin m → ℝ := qpSchurMatrix I it *ᵥ p
      let α : ℝ := ((fun k ↦ w.conReg k cV) ⬝ᵥ fun k ↦ w.conReg k cV) / (p ⬝ᵥ u)
      let v' : Fin m → ℝ := fun k ↦ w.conReg k cV + α * u k
      let β : ℝ := (v' ⬝ᵥ v') / ((fun k ↦ w.conReg k cV) ⬝ᵥ fun k ↦ w.conReg k cV)
      (∀ k, ((outerCGStepSim n m).run I w).conReg k cDy = w.conReg k cDy + α * p k) ∧
      (∀ k, ((outerCGStepSim n m).run I w).conReg k cV = v' k) ∧
      (∀ k, ((outerCGStepSim n m).run I w).conReg k cP = -v' k + β * p k) := by
    intro w wx wz wy ww wmu
    let w2 := (varLocalSim fun vr r ↦ if r = vInRhs then vr vAT else vr r).run I
      ((mulVecATSim cP vAT).run I w)
    have hw2x : ∀ i, w2.varReg i vX = it.x i := fun i ↦ by
      simp [w2, varLocalSim, mulVecAT_varReg, wx i]
    have hw2z : ∀ i, w2.varReg i vZ = it.z i := fun i ↦ by
      simp [w2, varLocalSim, mulVecAT_varReg, wz i]
    let w3 := (innerCGSolveSim n m).run I w2
    have hspec_w := innerCGSolve_spec I it hQ hit w2 hw2x hw2z
    change (∀ i, w3.varReg i vInX = ((qpPrimalMatrix I it)⁻¹ *ᵥ fun i ↦ w2.varReg i vInRhs) i) ∧
      (∀ i, w3.varReg i vX = it.x i) ∧ (∀ i, w3.varReg i vZ = it.z i) ∧
      w3.conReg = w2.conReg ∧ w3.objReg oMu = w2.objReg oMu at hspec_w
    rcases hspec_w with ⟨wi_inv, wi_x, wi_z, wi_con, wi_mu⟩
    have hw2_con : w2.conReg = w.conReg := rfl
    have hw2_mu : w2.objReg oMu = μ := wmu
    have hw2_rhs : (fun i ↦ w2.varReg i vInRhs) = I.Aᵀ *ᵥ fun k ↦ w.conReg k cP := by
      ext i; simp [w2, varLocalSim, mulVecAT_varReg]
    have hu_eq : ∀ k,
        (I.A *ᵥ fun i ↦ w3.varReg i vInX) k + (w.conReg k cW / w.conReg k cY) * w.conReg k cP =
        (qpSchurMatrix I it *ᵥ fun k ↦ w.conReg k cP) k := fun k ↦ by
      have hi_mul : (fun i ↦ w3.varReg i vInX) =
          (qpPrimalMatrix I it)⁻¹ *ᵥ (I.Aᵀ *ᵥ fun k ↦ w.conReg k cP) := by
        ext i; rw [wi_inv i, hw2_rhs]
      rw [hi_mul, qpSchurMatrix_mulVec, Pi.add_apply, qpDualDiag_mulVec_apply, wy k, ww k]
    let w5 := (conLocalSim fun _ cr r ↦
      if r = cU then cr cAx + (cr cW / cr cY) * cr cP else cr r).run I
      ((mulVecASim vInX cAx).run I w3)
    have hw5y : ∀ k, w5.conReg k cY = it.y k := fun k ↦ by
      simp [w5, conLocalSim, mulVecA_conReg, wi_con, hw2_con, wy k]
    have hw5w : ∀ k, w5.conReg k cW = it.w k := fun k ↦ by
      simp [w5, conLocalSim, mulVecA_conReg, wi_con, hw2_con, ww k]
    have hw5dy : ∀ k, w5.conReg k cDy = w.conReg k cDy := fun k ↦ by
      simp [w5, conLocalSim, mulVecA_conReg, wi_con, hw2_con]
    have hw5v : ∀ k, w5.conReg k cV = w.conReg k cV := fun k ↦ by
      simp [w5, conLocalSim, mulVecA_conReg, wi_con, hw2_con]
    have hw5p : ∀ k, w5.conReg k cP = w.conReg k cP := fun k ↦ by
      simp [w5, conLocalSim, mulVecA_conReg, wi_con, hw2_con]
    have hw5u : ∀ k, w5.conReg k cU = (qpSchurMatrix I it *ᵥ fun j ↦ w.conReg j cP) k :=
      fun k ↦ by simp [w5, conLocalSim, mulVecA_conReg, wi_con, hw2_con, hu_eq k]
    have hw5mu : w5.objReg oMu = μ := by
      simp [w5, conLocalSim, mulVecA_objReg, wi_mu, hw2_mu]
    let w9 := (conLocalSim fun _ cr r ↦
      if r = cDy then cr cDy + cr cScl * cr cP
      else if r = cV then cr cV + cr cScl * cr cU else cr r).run I
      ((bcastConSim (fun o ↦ o oVdotV / o oPdotU) cScl).run I
        ((conSumSim (fun cr ↦ cr cP * cr cU) oPdotU).run I
          ((conSumSim (fun cr ↦ cr cV * cr cV) oVdotV).run I w5)))
    let p : Fin m → ℝ := fun k ↦ w.conReg k cP
    let u : Fin m → ℝ := qpSchurMatrix I it *ᵥ p
    let α : ℝ := ((fun k ↦ w.conReg k cV) ⬝ᵥ fun k ↦ w.conReg k cV) / (p ⬝ᵥ u)
    let v' : Fin m → ℝ := fun k ↦ w.conReg k cV + α * u k
    have hw9y : ∀ k, w9.conReg k cY = it.y k := fun k ↦ by
      simp [w9, conLocalSim, bcastCon_conReg, conSum_conReg, hw5y k]
    have hw9w : ∀ k, w9.conReg k cW = it.w k := fun k ↦ by
      simp [w9, conLocalSim, bcastCon_conReg, conSum_conReg, hw5w k]
    have hw9p : ∀ k, w9.conReg k cP = p k := fun k ↦ by
      simp [w9, conLocalSim, bcastCon_conReg, conSum_conReg, hw5p k, p]
    have hw9dy : ∀ k, w9.conReg k cDy = w.conReg k cDy + α * p k := fun k ↦ by
      simp [w9, conLocalSim, bcastCon_conReg, conSum_conReg, conSum_objReg, hw5dy k, hw5p,
        hw5v, hw5u, dotProduct, p, u, α]
    have hw9v : ∀ k, w9.conReg k cV = v' k := fun k ↦ by
      simp [w9, conLocalSim, bcastCon_conReg, conSum_conReg, conSum_objReg, hw5p, hw5v, hw5u,
        dotProduct, p, u, α, v']
    have hw9vv : w9.objReg oVdotV = (fun k ↦ w.conReg k cV) ⬝ᵥ fun k ↦ w.conReg k cV := by
      simp [w9, conLocalSim, bcastCon_objReg, conSum_objReg, hw5v, dotProduct]
    have hw9mu : w9.objReg oMu = μ := by
      simp [w9, conLocalSim, bcastCon_objReg, conSum_objReg, hw5mu]
    have hw9eq : (conLocalSim _).run I ((bcastConSim _ cScl).run I ((conSumSim _ oPdotU).run I
        ((conSumSim _ oVdotV).run I ((conLocalSim _).run I ((mulVecASim vInX cAx).run I
          ((innerCGSolveSim n m).run I ((varLocalSim _).run I
            ((mulVecATSim cP vAT).run I w)))))))) = w9 := rfl
    have hV : ∀ i, ((outerCGStepSim n m).run I w).varReg i = w3.varReg i := fun _ ↦ rfl
    refine ⟨fun i ↦ by rw [hV i, wi_x i], fun i ↦ by rw [hV i, wi_z i],
      fun k ↦ by dsimp only [outerCGStepSim, SimOp.comp]; rw [hw9eq]
                 simp [conLocalSim, bcastCon_conReg, conSum_conReg, hw9y k],
      fun k ↦ by dsimp only [outerCGStepSim, SimOp.comp]; rw [hw9eq]
                 simp [conLocalSim, bcastCon_conReg, conSum_conReg, hw9w k],
      by dsimp only [outerCGStepSim, SimOp.comp]; rw [hw9eq]
         simp [conLocalSim, bcastCon_objReg, conSum_objReg, hw9mu],
      fun k ↦ by dsimp only [outerCGStepSim, SimOp.comp]; rw [hw9eq]
                 simp [conLocalSim, bcastCon_conReg, conSum_conReg, hw9dy k, p, u, α],
      fun k ↦ by dsimp only [outerCGStepSim, SimOp.comp]; rw [hw9eq]
                 simp [conLocalSim, bcastCon_conReg, conSum_conReg, hw9v k, p, u, α, v'],
      fun k ↦ by dsimp only [outerCGStepSim, SimOp.comp]; rw [hw9eq]
                 simp [conLocalSim, bcastCon_conReg, conSum_conReg, conSum_objReg, hw9vv, hw9v,
                   hw9p k, p, u, α, v', dotProduct]⟩
  have hinv : ∀ t, (∀ i, (seq t).varReg i vX = it.x i) ∧
      (∀ i, (seq t).varReg i vZ = it.z i) ∧ (∀ k, (seq t).conReg k cY = it.y k) ∧
      (∀ k, (seq t).conReg k cW = it.w k) ∧ (seq t).objReg oMu = μ := fun t ↦ by
    induction t with
    | zero => exact hs0_pres
    | succ t ih =>
      simp only [seq, Function.iterate_succ_apply']
      obtain ⟨r1, r2, r3, r4, r5, _⟩ := hstep _ ih.1 ih.2.1 ih.2.2.1 ih.2.2.2.1 ih.2.2.2.2
      exact ⟨r1, r2, r3, r4, r5⟩
  have hrec := Matrix.hestenesStiefelIter_of_negRes_mulVec_rec (qpSchurMatrix I it)
    (qpSchurRhs I it μ) 0 (fun t k ↦ (seq t).conReg k cDy) (fun t k ↦ (seq t).conReg k cV)
    (fun t k ↦ (seq t).conReg k cP)
    (by ext k; simp [seq, s0, outerCGInitSim, SimOp.comp, conLocalSim])
    (by
      ext k; dsimp only [seq]
      simp only [Function.iterate_zero, id_eq, mulVec_zero, zero_sub, Pi.neg_apply]
      rw [← hs0_rhs k]; simp [s0, outerCGInitSim, SimOp.comp, conLocalSim])
    (by ext k; simp [seq, s0, outerCGInitSim, SimOp.comp, conLocalSim])
    (fun t ↦ by
      have ht := hinv t
      obtain ⟨_, _, _, _, _, hdy, hv, hp⟩ :=
        hstep _ ht.1 ht.2.1 ht.2.2.1 ht.2.2.2.1 ht.2.2.2.2
      have hseq_succ : seq (t + 1) = (outerCGStepSim n m).run I (seq t) :=
        Function.iterate_succ_apply' _ t _
      have hv_fun : (fun k ↦ ((outerCGStepSim n m).run I (seq t)).conReg k cV) =
          fun k ↦ (seq t).conReg k cV +
            (((fun k ↦ (seq t).conReg k cV) ⬝ᵥ (fun k ↦ (seq t).conReg k cV)) /
              ((fun k ↦ (seq t).conReg k cP) ⬝ᵥ
                (qpSchurMatrix I it *ᵥ fun k ↦ (seq t).conReg k cP))) *
              (qpSchurMatrix I it *ᵥ fun k ↦ (seq t).conReg k cP) k :=
        funext hv
      have hv_eq : (fun k ↦ (seq (t + 1)).conReg k cV) =
          (fun k ↦ (seq t).conReg k cV) +
            (((fun k ↦ (seq t).conReg k cV) ⬝ᵥ (fun k ↦ (seq t).conReg k cV)) /
              ((fun k ↦ (seq t).conReg k cP) ⬝ᵥ
                (qpSchurMatrix I it *ᵥ fun k ↦ (seq t).conReg k cP))) •
              (qpSchurMatrix I it *ᵥ fun k ↦ (seq t).conReg k cP) := funext fun k ↦ by
        rw [hseq_succ]; exact hv k
      refine ⟨funext fun k ↦ ?_, hv_eq, funext fun k ↦ ?_⟩
      · rw [hseq_succ]; exact hdy k
      · rw [hseq_succ, hp k, hv_fun]
        simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]) m
  have hdy : (fun k ↦ ((outerCGSolveSim n m).run I ws).conReg k cDy) = qpCGOutput I it μ := by
    have hseqm : (outerCGSolveSim n m).run I ws = seq m := rfl
    have := congrArg (WithLp.ofLp (p := 2)) hrec.1
    simpa [WithLp.toLp_zero, qpCGOutput_def, qpCGIter_def, hseqm] using this
  obtain ⟨r1, r2, r3, r4, r5⟩ := hinv m
  exact ⟨fun k ↦ congrFun hdy k, r1, r2, r3, r4, r5⟩

/-! ### Damped IPM step and full `t`-step trajectory -/

private noncomputable def ipmPrimalPrepSim (n m : ℕ) [NeZero n] [NeZero m] : SimOp n m :=
  (mulVecATSim cDy vInU)
  |>.comp (mulVecATSim cY vAT)
  |>.comp (vecCSim vC)
  |>.comp (mulVecQSim vX vQX)
  |>.comp (bcastVarSim (fun o ↦ o oMu) vScl)
  |>.comp (varLocalSim fun vr r ↦
    if r = vInRhs then vr vInU - vr vC - vr vQX + vr vAT + vr vScl / vr vX else vr r)

private noncomputable def ipmStepSim (n m : ℕ) [NeZero n] [NeZero m] (δ : ℝ) : SimOp n m :=
  (outerCGSolveSim n m)
  |>.comp (ipmPrimalPrepSim n m)
  |>.comp (innerCGSolveSim n m)
  |>.comp (bcastVarSim (fun o ↦ o oMu) vScl)
  |>.comp (bcastConSim (fun o ↦ o oMu) cScl)
  |>.comp (varConLocalSim
    (fun vr r ↦ if r = vDz then (vr vScl - vr vX * vr vZ - vr vZ * vr vInX) / vr vX else vr r)
    (fun _ cr r ↦ if r = cDw then (cr cScl - cr cY * cr cW - cr cW * cr cDy) / cr cY else cr r))
  |>.comp (varMinSim
    (fun vr ↦ min (coordBoundaryStep (vr vX) (vr vInX)) (coordBoundaryStep (vr vZ) (vr vDz)))
    oAlphaVar)
  |>.comp (conMinSim
    (fun cr ↦ min (coordBoundaryStep (cr cY) (cr cDy)) (coordBoundaryStep (cr cW) (cr cDw)))
    oAlphaCon)
  |>.comp (bcastVarSim (fun o ↦ (99 / 100 : ℝ) * min (o oAlphaVar) (o oAlphaCon)) vScl)
  |>.comp (bcastConSim (fun o ↦ (99 / 100 : ℝ) * min (o oAlphaVar) (o oAlphaCon)) cScl)
  |>.comp (allLocalSim
    (fun vr r ↦ if r = vX then vr vX + vr vScl * vr vInX
      else if r = vZ then vr vZ + vr vScl * vr vDz else vr r)
    (fun _ cr r ↦ if r = cY then cr cY + cr cScl * cr cDy
      else if r = cW then cr cW + cr cScl * cr cDw else cr r)
    (fun o r ↦ if r = oMu then δ * o oMu else o r))

private lemma ipmStep_spec {n m : ℕ} [NeZero n] [NeZero m] (δ : ℝ) (I : QPInstance n m)
    (it : QPIterate n m) (μ : ℝ) (hQ : I.Q.PosSemidef) (hit : it.IsInterior)
    (ws : VRHWorkspace n m 12) (hx : ∀ i, ws.varReg i vX = it.x i)
    (hz : ∀ i, ws.varReg i vZ = it.z i) (hy : ∀ k, ws.conReg k cY = it.y k)
    (hw : ∀ k, ws.conReg k cW = it.w k) (hmu : ws.objReg oMu = μ) :
    let st' := qpIPMStepWithMu I δ (it, μ)
    (∀ i, ((ipmStepSim n m δ).run I ws).varReg i vX = st'.1.x i) ∧
    (∀ i, ((ipmStepSim n m δ).run I ws).varReg i vZ = st'.1.z i) ∧
    (∀ k, ((ipmStepSim n m δ).run I ws).conReg k cY = st'.1.y k) ∧
    (∀ k, ((ipmStepSim n m δ).run I ws).conReg k cW = st'.1.w k) ∧
    ((ipmStepSim n m δ).run I ws).objReg oMu = st'.2 := by
  let s1 := (outerCGSolveSim n m).run I ws
  have hspec1 := outerCGSolve_spec I it μ hQ hit ws hx hz hy hw hmu
  change (∀ k, s1.conReg k cDy = qpCGOutput I it μ k) ∧ (∀ i, s1.varReg i vX = it.x i) ∧
    (∀ i, s1.varReg i vZ = it.z i) ∧ (∀ k, s1.conReg k cY = it.y k) ∧
    (∀ k, s1.conReg k cW = it.w k) ∧ s1.objReg oMu = μ at hspec1
  rcases hspec1 with ⟨hcg_dy, hs1x, hs1z, hs1y, hs1w, hs1mu⟩
  let s7 := (ipmPrimalPrepSim n m).run I s1
  have hs7x : ∀ i, s7.varReg i vX = it.x i := fun i ↦ by
    simp [s7, ipmPrimalPrepSim, SimOp.comp, varLocalSim, bcastVar_varReg, mulVecQ_varReg,
      vecC_varReg, mulVecAT_varReg, hs1x i]
  have hs7z : ∀ i, s7.varReg i vZ = it.z i := fun i ↦ by
    simp [s7, ipmPrimalPrepSim, SimOp.comp, varLocalSim, bcastVar_varReg, mulVecQ_varReg,
      vecC_varReg, mulVecAT_varReg, hs1z i]
  have hs7rhs : (fun i ↦ s7.varReg i vInRhs) =
      I.Aᵀ *ᵥ qpCGOutput I it μ - I.c - I.Q *ᵥ it.x + I.Aᵀ *ᵥ it.y + fun i ↦ μ / it.x i := by
    ext i
    have hx1 : (fun j ↦ s1.varReg j vX) = it.x := funext hs1x
    have hy1 : (fun k ↦ s1.conReg k cY) = it.y := funext hs1y
    have hdy1 : (fun k ↦ s1.conReg k cDy) = qpCGOutput I it μ := funext hcg_dy
    simp [s7, ipmPrimalPrepSim, SimOp.comp, varLocalSim, bcastVar_varReg, mulVecQ_varReg,
      mulVecQ_objReg, vecC_varReg, vecC_objReg, mulVecAT_varReg, mulVecAT_conReg,
      mulVecAT_objReg, hx1, hy1, hdy1, hs1mu, hs1x i]
  have hs7con : s7.conReg = s1.conReg := rfl
  have hs7mu : s7.objReg oMu = μ := hs1mu
  let s8 := (innerCGSolveSim n m).run I s7
  have hspec_inner := innerCGSolve_spec I it hQ hit s7 hs7x hs7z
  change (∀ i, s8.varReg i vInX = ((qpPrimalMatrix I it)⁻¹ *ᵥ fun i ↦ s7.varReg i vInRhs) i) ∧
    (∀ i, s8.varReg i vX = it.x i) ∧ (∀ i, s8.varReg i vZ = it.z i) ∧
    s8.conReg = s7.conReg ∧ s8.objReg oMu = s7.objReg oMu at hspec_inner
  rcases hspec_inner with ⟨hi_inv, hi_x, hi_z, hi_con, hi_mu⟩
  have hdx : (fun i ↦ s8.varReg i vInX) = qpDeltaX I it μ (qpCGOutput I it μ) := by
    ext i; rw [hi_inv i, hs7rhs, qpDeltaX_def]
  let s11 := (varConLocalSim
    (fun vr r ↦ if r = vDz then (vr vScl - vr vX * vr vZ - vr vZ * vr vInX) / vr vX else vr r)
    (fun _ cr r ↦ if r = cDw then (cr cScl - cr cY * cr cW - cr cW * cr cDy) / cr cY else cr r)).run
      I ((bcastConSim (fun o ↦ o oMu) cScl).run I ((bcastVarSim (fun o ↦ o oMu) vScl).run I s8))
  have hs11x : ∀ i, s11.varReg i vX = it.x i := fun i ↦ by
    simp [s11, varConLocalSim, bcastCon_varReg, bcastVar_varReg, hi_x i]
  have hs11z : ∀ i, s11.varReg i vZ = it.z i := fun i ↦ by
    simp [s11, varConLocalSim, bcastCon_varReg, bcastVar_varReg, hi_z i]
  have hs11dx : ∀ i, s11.varReg i vInX = qpDeltaX I it μ (qpCGOutput I it μ) i := fun i ↦ by
    simp [s11, varConLocalSim, bcastCon_varReg, bcastVar_varReg, congrFun hdx i]
  have hs11dz : ∀ i, s11.varReg i vDz =
      qpDeltaZ it μ (qpDeltaX I it μ (qpCGOutput I it μ)) i := fun i ↦ by
    simp [s11, varConLocalSim, bcastCon_varReg, bcastVar_varReg,
      hi_mu, hs7mu, hi_x i, hi_z i, congrFun hdx i, qpDeltaZ_apply]
  have hs11y : ∀ k, s11.conReg k cY = it.y k := fun k ↦ by
    simp [s11, varConLocalSim, bcastCon_conReg, bcastVar_conReg, hi_con, hs7con, hs1y k]
  have hs11w : ∀ k, s11.conReg k cW = it.w k := fun k ↦ by
    simp [s11, varConLocalSim, bcastCon_conReg, bcastVar_conReg, hi_con, hs7con, hs1w k]
  have hs11dy : ∀ k, s11.conReg k cDy = qpCGOutput I it μ k := fun k ↦ by
    simp [s11, varConLocalSim, bcastCon_conReg, bcastVar_conReg, hi_con, hs7con, hcg_dy k]
  have hs11dw : ∀ k, s11.conReg k cDw = qpDeltaW it μ (qpCGOutput I it μ) k := fun k ↦ by
    simp [s11, varConLocalSim, bcastCon_conReg, bcastVar_conReg, bcastVar_objReg,
      hi_con, hs7con, hi_mu, hs7mu, hs1y k, hs1w k, hcg_dy k, qpDeltaW_apply]
  have hs11mu : s11.objReg oMu = μ := by
    simp [s11, varConLocalSim, bcastCon_objReg, bcastVar_objReg, hi_mu, hs7mu]
  let dy := qpCGOutput I it μ
  let dx := qpDeltaX I it μ dy
  let dz := qpDeltaZ it μ dx
  let dw := qpDeltaW it μ dy
  let s12 := (varMinSim (fun vr ↦ min (coordBoundaryStep (vr vX) (vr vInX))
    (coordBoundaryStep (vr vZ) (vr vDz))) oAlphaVar).run I s11
  let s13 := (conMinSim (fun cr ↦ min (coordBoundaryStep (cr cY) (cr cDy))
    (coordBoundaryStep (cr cW) (cr cDw))) oAlphaCon).run I s12
  have hs12_o : s12.objReg oAlphaVar =
      Finset.univ.inf' Finset.univ_nonempty (varNodeStep it dx dz) := by
    simp only [s12, varMin_objReg, ↓reduceIte]; congr 1; ext i
    rw [varNodeStep_apply, hs11x i, hs11dx i, hs11z i, hs11dz i]
  have hs13_o1 : s13.objReg oAlphaVar = s12.objReg oAlphaVar := by
    simp [s13, conMin_objReg]
  have hs13_o2 : s13.objReg oAlphaCon =
      Finset.univ.inf' Finset.univ_nonempty (conNodeStep it dy dw) := by
    simp only [s13, conMin_objReg, ↓reduceIte, s12, varMin_conReg]; congr 1; ext k
    rw [conNodeStep_apply, hs11y k, hs11dy k, hs11w k, hs11dw k]
  have hstep_min : min (s13.objReg oAlphaVar) (s13.objReg oAlphaCon) =
      qpPositivityStep it dx dy dz dw := by
    rw [hs13_o1, hs12_o, hs13_o2,
      qpPositivityStep_eq_min_inf' Finset.univ_nonempty Finset.univ_nonempty]
  have hs13_var : s13.varReg = s11.varReg := rfl
  have hs13_con : s13.conReg = s11.conReg := rfl
  dsimp only [dy, dx, dz, dw] at hstep_min
  have hs13eq : (conMinSim (fun cr ↦ min (coordBoundaryStep (cr cY) (cr cDy))
      (coordBoundaryStep (cr cW) (cr cDw))) oAlphaCon).run I ((varMinSim (fun vr ↦
      min (coordBoundaryStep (vr vX) (vr vInX)) (coordBoundaryStep (vr vZ) (vr vDz)))
      oAlphaVar).run I s11) = s13 := rfl
  have hs11eq : (varConLocalSim _ _).run I ((bcastConSim _ cScl).run I ((bcastVarSim _ vScl).run I
      ((innerCGSolveSim n m).run I ((ipmPrimalPrepSim n m).run I
        ((outerCGSolveSim n m).run I ws))))) = s11 := rfl
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, ?_⟩
  · dsimp only [ipmStepSim, SimOp.comp]; rw [hs11eq, hs13eq]
    simp [allLocalSim, bcastCon_varReg, bcastVar_varReg, hs13_var, hstep_min, hs11x, hs11dx]
  · dsimp only [ipmStepSim, SimOp.comp]; rw [hs11eq, hs13eq]
    simp [allLocalSim, bcastCon_varReg, bcastVar_varReg, hs13_var, hstep_min, hs11z, hs11dz]
  · dsimp only [ipmStepSim, SimOp.comp]; rw [hs11eq, hs13eq]
    simp [allLocalSim, bcastCon_conReg, bcastVar_conReg, bcastVar_objReg, hs13_con, hstep_min,
      hs11y, hs11dy]
  · dsimp only [ipmStepSim, SimOp.comp]; rw [hs11eq, hs13eq]
    simp [allLocalSim, bcastCon_conReg, bcastVar_conReg, bcastVar_objReg, hs13_con, hstep_min,
      hs11w, hs11dw]
  · dsimp only [ipmStepSim, SimOp.comp]; rw [hs11eq, hs13eq]
    simp [allLocalSim, bcastCon_objReg, bcastVar_objReg, s13, conMin_objReg, s12, varMin_objReg,
      hs11mu]

private noncomputable def qpBarrierMuSim (n m : ℕ) [NeZero n] [NeZero m] : SimOp n m :=
  (varSumSim (fun vr ↦ vr vZ * vr vX) oVdotV)
  |>.comp (conSumSim (fun cr ↦ cr cY * cr cW) oPdotU)
  |>.comp (objLocalSim fun o r ↦
    if r = oMu then (o oVdotV + o oPdotU) / ((n : ℝ) + (m : ℝ)) else o r)

private noncomputable def qpIPMIterSim (n m : ℕ) [NeZero n] [NeZero m]
    (δ : ℝ) (t : ℕ) : SimOp n m :=
  (qpBarrierMuSim n m).comp ((ipmStepSim n m δ).iter t)

private lemma qpIPMIter_spec {n m : ℕ} [NeZero n] [NeZero m] (δ : ℝ) (hδ : 0 < δ)
    (I : QPInstance n m) (it₀ : QPIterate n m) (hQ : I.Q.PosSemidef) (hit₀ : it₀.IsInterior)
    (ws : VRHWorkspace n m 12) (hx : ∀ i, ws.varReg i vX = it₀.x i)
    (hz : ∀ i, ws.varReg i vZ = it₀.z i) (hy : ∀ k, ws.conReg k cY = it₀.y k)
    (hw : ∀ k, ws.conReg k cW = it₀.w k) (t : ℕ) :
    let st := qpIPMIter I δ it₀ t
    (∀ i, ((qpIPMIterSim n m δ t).run I ws).varReg i vX = st.1.x i) ∧
    (∀ i, ((qpIPMIterSim n m δ t).run I ws).varReg i vZ = st.1.z i) ∧
    (∀ k, ((qpIPMIterSim n m δ t).run I ws).conReg k cY = st.1.y k) ∧
    (∀ k, ((qpIPMIterSim n m δ t).run I ws).conReg k cW = st.1.w k) ∧
    ((qpIPMIterSim n m δ t).run I ws).objReg oMu = st.2 := by
  induction t with
  | zero =>
    simp [qpIPMIterSim, SimOp.comp, SimOp.iter, qpBarrierMuSim, objLocalSim, conSum_varReg,
      conSum_conReg, conSum_objReg, varSum_varReg, varSum_conReg, varSum_objReg, dotProduct, hx,
      hz, hy, hw]
  | succ t ih =>
    obtain ⟨hit_t, _⟩ := isInterior_qpIPMIter I hδ hit₀ t
    simp only [qpIPMIterSim, SimOp.comp, SimOp.iter, Function.iterate_succ_apply',
      qpIPMIter_succ] at ih ⊢
    exact ipmStep_spec δ I (qpIPMIter I δ it₀ t).1 (qpIPMIter I δ it₀ t).2 hQ hit_t _
      ih.1 ih.2.1 ih.2.2.1 ih.2.2.2.1 ih.2.2.2.2

/-! ### Packaging dynamic inputs, `Lemma \ref{lemma:CG}`, and `Theorem \ref{theorem:UniEGNN_IPM}` -/

/-- Dynamic node feature embedding carrying `(x, z)` on `.var i`, `(y, w)` on `.constraint k`,
and `(μ, 0)` on `.obj`. -/
def qpDynFeat {n m : ℕ} (it : QPIterate n m) (μ : ℝ) : VRHVertex n m → Fin 2 → ℝ
  | .var i => ![it.x i, it.z i]
  | .constraint k => ![it.y k, it.w k]
  | .obj => ![μ, 0]
  | _ => 0

@[simp] theorem qpDynFeat_var {n m : ℕ} (it : QPIterate n m) (μ : ℝ) (i : Fin n) :
    qpDynFeat it μ (.var i) = ![it.x i, it.z i] := by unfold qpDynFeat; rfl

@[simp] theorem qpDynFeat_constraint {n m : ℕ} (it : QPIterate n m) (μ : ℝ) (k : Fin m) :
    qpDynFeat it μ (.constraint k) = ![it.y k, it.w k] := by unfold qpDynFeat; rfl

@[simp] theorem qpDynFeat_obj {n m : ℕ} (it : QPIterate n m) (μ : ℝ) :
    qpDynFeat it μ .obj = ![μ, 0] := by unfold qpDynFeat; rfl

private def initVarXZ (z : Fin 2 → ℝ) (r : Fin 12) : ℝ :=
  if r = vX then z 0 else if r = vZ then z 1 else 0

private def initConYW (z : Fin 2 → ℝ) (r : Fin 12) : ℝ :=
  if r = cY then z 0 else if r = cW then z 1 else 0

private def initObjMu (z : Fin 2 → ℝ) (r : Fin 12) : ℝ :=
  if r = oMu then z 0 else 0

private theorem isSymm_of_posSemidef {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosSemidef) : Q.IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp hQ.isHermitian

/-- Formalization of Lemma `\ref{lemma:CG}` for uniform `SUM`+`MEAN` `UniEGNNNet`s: for fixed
`(n, m)`, there exists a finite-depth `UniEGNNNet` reproducing `qpCGOutput I it μ` on constraint
nodes across every convex QP (`I.Q.PosSemidef`), interior iterate `it`, and barrier `μ`. -/
theorem exists_uniEGNNNet_eq_qpCGOutput (n m : ℕ) [NeZero n] [NeZero m] :
    ∃ net : UniEGNNNet 8 1 (vrhHiddenDim n m 12) 1,
      net.IsSumMean ∧
      ∀ (I : QPInstance n m), I.Q.PosSemidef →
        ∀ (it : QPIterate n m), it.IsInterior → ∀ (μ : ℝ) (k : Fin m),
          net.run (fullVarRelHypergraph n m)
            (fun v ↦ Fin.append (vrhInitVertexFeat I.toQCQP v) (qpDynFeat it μ v))
            (fun e ↦ ![vrhEdgeWeight I.toQCQP (e : Set _)]) (.constraint k) =
            ![qpCGOutput I it μ k] := by
  let sim := (outerCGSolveSim n m).sim
  let outCon : (Fin 12 → ℝ) → Fin 1 → ℝ := fun cr ↦ ![cr cDy]
  refine ⟨UniEGNNNet.ofVRHSimulates sim initVarXZ initConYW initObjMu
    (fun _ ↦ 0) outCon (fun _ ↦ 0),
    UniEGNNNet.isSumMean_ofVRHSimulates sim _ _ _ _ _ _, fun I hQ it hit μ k ↦ ?_⟩
  have hrun := (UniEGNNNet.run_ofVRHSimulates sim initVarXZ initConYW initObjMu
    (fun _ ↦ 0) outCon (fun _ ↦ 0) (isSymm_of_posSemidef hQ) (qpDynFeat it μ)).2.1 k
  have hspec := (outerCGSolve_spec I it μ hQ hit
    ⟨fun i ↦ initVarXZ (qpDynFeat it μ (.var i)),
      fun j ↦ initConYW (qpDynFeat it μ (.constraint j)), initObjMu (qpDynFeat it μ .obj)⟩
    (fun i ↦ by simp [initVarXZ])
    (fun i ↦ by simp [initVarXZ])
    (fun j ↦ by simp [initConYW])
    (fun j ↦ by simp [initConYW])
    (by simp [initObjMu])).1 k
  rw [hrun]; dsimp only [outCon]; rw [hspec]

/-- Star-expansion `MPNNNet` realization of Lemma `\ref{lemma:CG}` on `Levi` incidence graphs. -/
theorem exists_mpnnNet_eq_qpCGOutput (n m : ℕ) [NeZero n] [NeZero m] :
    ∃ mpnn : MPNNNet 9 (vrhHiddenDim n m 12 + 1) 1,
      ∀ (I : QPInstance n m), I.Q.PosSemidef →
        ∀ (it : QPIterate n m), it.IsInterior → ∀ (μ : ℝ) (k : Fin m),
          mpnn.run (fullVarRelHypergraph n m).leviGraph
            (leviInitFeat (fullVarRelHypergraph n m)
              (fun v ↦ Fin.append (vrhInitVertexFeat I.toQCQP v) (qpDynFeat it μ v))
              (fun e ↦ ![vrhEdgeWeight I.toQCQP (e : Set _)]))
            (Sum.inl ⟨.constraint k, by simp⟩) = ![qpCGOutput I it μ k] := by
  obtain ⟨net, _, hnet⟩ := exists_uniEGNNNet_eq_qpCGOutput n m
  obtain ⟨mpnn, _, hmpnn⟩ := exists_leviGraph_mpnnNet_eq_uniEGNNNet net
  exact ⟨mpnn, fun I hQ it hit μ k ↦
    (hmpnn (fullVarRelHypergraph n m) _ _ (.constraint k) (by simp)).trans
      (hnet I hQ it hit μ k)⟩

/-- Single-step `SUM`+`MEAN` `UniEGNNNet` realization of Algorithm `\ref{alg:IPM}` updating
`(x, z)`, `(y, w)`, and `μ` via `qpIPMStepWithMu I δ (it, μ)`. -/
theorem exists_uniEGNNNet_eq_qpIPMStep (n m : ℕ) [NeZero n] [NeZero m] (δ : ℝ) :
    ∃ net : UniEGNNNet 8 1 (vrhHiddenDim n m 12) 2,
      net.IsSumMean ∧
      ∀ (I : QPInstance n m), I.Q.PosSemidef →
        ∀ (it : QPIterate n m), it.IsInterior → ∀ (μ : ℝ),
          let xV := fun v ↦ Fin.append (vrhInitVertexFeat I.toQCQP v) (qpDynFeat it μ v)
          let xE : E(fullVarRelHypergraph n m) → Fin 1 → ℝ :=
            fun e ↦ ![vrhEdgeWeight I.toQCQP (e : Set _)]
          let st' := qpIPMStepWithMu I δ (it, μ)
          (∀ i, net.run (fullVarRelHypergraph n m) xV xE (.var i) = ![st'.1.x i, st'.1.z i]) ∧
          (∀ k, net.run (fullVarRelHypergraph n m) xV xE (.constraint k) =
            ![st'.1.y k, st'.1.w k]) ∧
          net.run (fullVarRelHypergraph n m) xV xE .obj = ![st'.2, 0] := by
  let sim := (ipmStepSim n m δ).sim
  let outV : (Fin 12 → ℝ) → Fin 2 → ℝ := fun vr ↦ ![vr vX, vr vZ]
  let outC : (Fin 12 → ℝ) → Fin 2 → ℝ := fun cr ↦ ![cr cY, cr cW]
  let outO : (Fin 12 → ℝ) → Fin 2 → ℝ := fun o ↦ ![o oMu, 0]
  refine ⟨UniEGNNNet.ofVRHSimulates sim initVarXZ initConYW initObjMu outV outC outO,
    UniEGNNNet.isSumMean_ofVRHSimulates sim _ _ _ _ _ _, fun I hQ it hit μ ↦ ?_⟩
  have hrun := UniEGNNNet.run_ofVRHSimulates sim initVarXZ initConYW initObjMu
    outV outC outO (isSymm_of_posSemidef hQ) (qpDynFeat it μ)
  obtain ⟨hx, hz, hy, hw, hmu⟩ := ipmStep_spec δ I it μ hQ hit
    ⟨fun i ↦ initVarXZ (qpDynFeat it μ (.var i)),
      fun j ↦ initConYW (qpDynFeat it μ (.constraint j)), initObjMu (qpDynFeat it μ .obj)⟩
    (fun i ↦ by simp [initVarXZ])
    (fun i ↦ by simp [initVarXZ])
    (fun j ↦ by simp [initConYW])
    (fun j ↦ by simp [initConYW])
    (by simp [initObjMu])
  exact ⟨fun i ↦ by rw [hrun.1 i]; dsimp only [outV]; rw [hx i, hz i],
    fun k ↦ by rw [hrun.2.1 k]; dsimp only [outC]; rw [hy k, hw k],
    by rw [hrun.2.2]; dsimp only [outO]; rw [hmu]⟩

/-- Star-expansion `MPNNNet` realization of a single iteration `qpIPMStepWithMu I δ (it, μ)`. -/
theorem exists_mpnnNet_eq_qpIPMStep (n m : ℕ) [NeZero n] [NeZero m] (δ : ℝ) :
    ∃ mpnn : MPNNNet 9 (vrhHiddenDim n m 12 + 1) 2,
      ∀ (I : QPInstance n m), I.Q.PosSemidef →
        ∀ (it : QPIterate n m), it.IsInterior → ∀ (μ : ℝ),
          let xV := fun v ↦ Fin.append (vrhInitVertexFeat I.toQCQP v) (qpDynFeat it μ v)
          let xE : E(fullVarRelHypergraph n m) → Fin 1 → ℝ :=
            fun e ↦ ![vrhEdgeWeight I.toQCQP (e : Set _)]
          let xL := leviInitFeat (fullVarRelHypergraph n m) xV xE
          let st' := qpIPMStepWithMu I δ (it, μ)
          (∀ i, mpnn.run (fullVarRelHypergraph n m).leviGraph xL
              (Sum.inl ⟨.var i, by simp⟩) = ![st'.1.x i, st'.1.z i]) ∧
          (∀ k, mpnn.run (fullVarRelHypergraph n m).leviGraph xL
              (Sum.inl ⟨.constraint k, by simp⟩) = ![st'.1.y k, st'.1.w k]) ∧
          mpnn.run (fullVarRelHypergraph n m).leviGraph xL
            (Sum.inl ⟨.obj, by simp⟩) = ![st'.2, 0] := by
  obtain ⟨net, _, hnet⟩ := exists_uniEGNNNet_eq_qpIPMStep n m δ
  obtain ⟨mpnn, _, hmpnn⟩ := exists_leviGraph_mpnnNet_eq_uniEGNNNet net
  refine ⟨mpnn, fun I hQ it hit μ ↦ ?_⟩
  obtain ⟨hv, hc, ho⟩ := hnet I hQ it hit μ
  exact ⟨fun i ↦ (hmpnn (fullVarRelHypergraph n m) _ _ (.var i) (by simp)).trans (hv i),
    fun k ↦ (hmpnn (fullVarRelHypergraph n m) _ _ (.constraint k) (by simp)).trans (hc k),
    (hmpnn (fullVarRelHypergraph n m) _ _ .obj (by simp)).trans ho⟩

/-- Formalization of Theorem `\ref{theorem:UniEGNN_IPM}` for uniform `SUM`+`MEAN` `UniEGNNNet`s:
for fixed `(n, m)`, `δ > 0`, and `t ≥ 0`, there exists a `UniEGNNNet` computing
`μ₀ = qpBarrierMu it₀` on `.obj` and reproducing the entire `t`-step trajectory
`qpIPMIter I δ it₀ t` on variable, constraint, and objective nodes uniformly over all convex QPs
and interior initial points. -/
theorem exists_uniEGNNNet_eq_qpIPMIter (n m : ℕ) [NeZero n] [NeZero m]
    {δ : ℝ} (hδ : 0 < δ) (t : ℕ) :
    ∃ net : UniEGNNNet 8 1 (vrhHiddenDim n m 12) 2,
      net.IsSumMean ∧
      ∀ (I : QPInstance n m), I.Q.PosSemidef →
        ∀ (it₀ : QPIterate n m), it₀.IsInterior →
          let xV := fun v ↦ Fin.append (vrhInitVertexFeat I.toQCQP v) (qpDynFeat it₀ 0 v)
          let xE : E(fullVarRelHypergraph n m) → Fin 1 → ℝ :=
            fun e ↦ ![vrhEdgeWeight I.toQCQP (e : Set _)]
          let st := qpIPMIter I δ it₀ t
          (∀ i, net.run (fullVarRelHypergraph n m) xV xE (.var i) = ![st.1.x i, st.1.z i]) ∧
          (∀ k, net.run (fullVarRelHypergraph n m) xV xE (.constraint k) = ![st.1.y k, st.1.w k]) ∧
          net.run (fullVarRelHypergraph n m) xV xE .obj = ![st.2, 0] := by
  let sim := (qpIPMIterSim n m δ t).sim
  let outV : (Fin 12 → ℝ) → Fin 2 → ℝ := fun vr ↦ ![vr vX, vr vZ]
  let outC : (Fin 12 → ℝ) → Fin 2 → ℝ := fun cr ↦ ![cr cY, cr cW]
  let outO : (Fin 12 → ℝ) → Fin 2 → ℝ := fun o ↦ ![o oMu, 0]
  refine ⟨UniEGNNNet.ofVRHSimulates sim initVarXZ initConYW initObjMu outV outC outO,
    UniEGNNNet.isSumMean_ofVRHSimulates sim _ _ _ _ _ _, fun I hQ it₀ hit₀ ↦ ?_⟩
  have hrun := UniEGNNNet.run_ofVRHSimulates sim initVarXZ initConYW initObjMu
    outV outC outO (isSymm_of_posSemidef hQ) (qpDynFeat it₀ 0)
  obtain ⟨hx, hz, hy, hw, hmu⟩ := qpIPMIter_spec δ hδ I it₀ hQ hit₀
    ⟨fun i ↦ initVarXZ (qpDynFeat it₀ 0 (.var i)),
      fun j ↦ initConYW (qpDynFeat it₀ 0 (.constraint j)), initObjMu (qpDynFeat it₀ 0 .obj)⟩
    (fun i ↦ by simp [initVarXZ])
    (fun i ↦ by simp [initVarXZ])
    (fun j ↦ by simp [initConYW])
    (fun j ↦ by simp [initConYW]) t
  exact ⟨fun i ↦ by rw [hrun.1 i]; dsimp only [outV]; rw [hx i, hz i],
    fun k ↦ by rw [hrun.2.1 k]; dsimp only [outC]; rw [hy k, hw k],
    by rw [hrun.2.2]; dsimp only [outO]; rw [hmu]⟩

/-- Star-expansion `MPNNNet` realization of Theorem `\ref{theorem:UniEGNN_IPM}` for `t`-step
`qpIPMIter I δ it₀ t` on `(fullVarRelHypergraph n m).leviGraph`. -/
theorem exists_mpnnNet_eq_qpIPMIter (n m : ℕ) [NeZero n] [NeZero m]
    {δ : ℝ} (hδ : 0 < δ) (t : ℕ) :
    ∃ mpnn : MPNNNet 9 (vrhHiddenDim n m 12 + 1) 2,
      ∀ (I : QPInstance n m), I.Q.PosSemidef →
        ∀ (it₀ : QPIterate n m), it₀.IsInterior →
          let xV := fun v ↦ Fin.append (vrhInitVertexFeat I.toQCQP v) (qpDynFeat it₀ 0 v)
          let xE : E(fullVarRelHypergraph n m) → Fin 1 → ℝ :=
            fun e ↦ ![vrhEdgeWeight I.toQCQP (e : Set _)]
          let xL := leviInitFeat (fullVarRelHypergraph n m) xV xE
          let st := qpIPMIter I δ it₀ t
          (∀ i, mpnn.run (fullVarRelHypergraph n m).leviGraph xL
              (Sum.inl ⟨.var i, by simp⟩) = ![st.1.x i, st.1.z i]) ∧
          (∀ k, mpnn.run (fullVarRelHypergraph n m).leviGraph xL
              (Sum.inl ⟨.constraint k, by simp⟩) = ![st.1.y k, st.1.w k]) ∧
          mpnn.run (fullVarRelHypergraph n m).leviGraph xL
            (Sum.inl ⟨.obj, by simp⟩) = ![st.2, 0] := by
  obtain ⟨net, _, hnet⟩ := exists_uniEGNNNet_eq_qpIPMIter n m hδ t
  obtain ⟨mpnn, _, hmpnn⟩ := exists_leviGraph_mpnnNet_eq_uniEGNNNet net
  refine ⟨mpnn, fun I hQ it₀ hit₀ ↦ ?_⟩
  obtain ⟨hv, hc, ho⟩ := hnet I hQ it₀ hit₀
  exact ⟨fun i ↦ (hmpnn (fullVarRelHypergraph n m) _ _ (.var i) (by simp)).trans (hv i),
    fun k ↦ (hmpnn (fullVarRelHypergraph n m) _ _ (.constraint k) (by simp)).trans (hc k),
    (hmpnn (fullVarRelHypergraph n m) _ _ .obj (by simp)).trans ho⟩

/-- Non-vacuous joint witness on a non-diagonal `2 × 2` PSD `QPInstance`, interior `QPIterate`,
`δ = 1 / 2`, and `t = 2`: all simulation hypotheses hold together with `IsInterior` and
`IsQPReducedKKT` at `t = 2`. -/
theorem exists_nondiag_qpIPMIter_uniEGNNNet_witness :
    ∃ (I : QPInstance 2 2) (it₀ : QPIterate 2 2)
      (net : UniEGNNNet 8 1 (vrhHiddenDim 2 2 12) 2),
      I.Q.PosSemidef ∧ (∃ i j : Fin 2, i ≠ j ∧ I.Q i j ≠ 0) ∧ it₀.IsInterior ∧
        net.IsSumMean ∧
        let st := qpIPMIter I (1 / 2 : ℝ) it₀ 2
        let xV := fun v ↦ Fin.append (vrhInitVertexFeat I.toQCQP v) (qpDynFeat it₀ 0 v)
        let xE : E(fullVarRelHypergraph 2 2) → Fin 1 → ℝ :=
          fun e ↦ ![vrhEdgeWeight I.toQCQP (e : Set _)]
        let dy := qpCGOutput I st.1 st.2
        st.1.IsInterior ∧ 0 < st.2 ∧
          IsQPReducedKKT I st.1 st.2 (qpDeltaX I st.1 st.2 dy) dy ∧
          (∀ i, net.run (fullVarRelHypergraph 2 2) xV xE (.var i) = ![st.1.x i, st.1.z i]) ∧
          (∀ k, net.run (fullVarRelHypergraph 2 2) xV xE (.constraint k) =
            ![st.1.y k, st.1.w k]) ∧
          net.run (fullVarRelHypergraph 2 2) xV xE .obj = ![st.2, 0] := by
  let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 2 else 1
  let I : QPInstance 2 2 := ⟨Q, ![1, -1], Matrix.of ![![1, 1], ![1, 0]], ![1, 0]⟩
  let it₀ : QPIterate 2 2 := ⟨![1, 1], ![1, 1], ![1, 1], ![1, 1]⟩
  have hQ_herm : Q.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [Q]
  have hQ_psd : I.Q.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hQ_herm, fun v ↦ ?_⟩
    have hexp : star v ⬝ᵥ I.Q *ᵥ v = (v 0 + v 1) ^ 2 + v 0 ^ 2 + v 1 ^ 2 := by
      simp only [star_trivial, I, Q, mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply]
      norm_num; ring
    rw [hexp]; positivity
  have hit₀ : it₀.IsInterior := QPIterate.isInterior_iff.mpr
    ⟨fun i ↦ by fin_cases i <;> simp [it₀], fun k ↦ by fin_cases k <;> simp [it₀],
     fun i ↦ by fin_cases i <;> simp [it₀], fun k ↦ by fin_cases k <;> simp [it₀]⟩
  obtain ⟨net, hSM, hnet⟩ := exists_uniEGNNNet_eq_qpIPMIter 2 2 (by norm_num : (0 : ℝ) < 1 / 2) 2
  obtain ⟨hnetV, hnetC, hnetO⟩ := hnet I hQ_psd it₀ hit₀
  obtain ⟨hint2, hmu2, hkkt2⟩ :=
    qpIPMIter_solves_reducedKKT hQ_psd (by norm_num : (0 : ℝ) < 1 / 2) hit₀ 2
  exact ⟨I, it₀, net, hQ_psd, ⟨0, 1, by decide, by simp [I, Q]⟩, hit₀, hSM,
    hint2, hmu2, hkkt2, hnetV, hnetC, hnetO⟩

end RegisterLayout

end Papers.arxiv_2410_03720
