module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mika Göös, Tom Gur, Siddhartha Jain, Jiawei
   Li, "Quantum Communication Advantage in TFNP", arXiv:2411.03296,
   https://arxiv.org/abs/2411.03296. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_03296.DirectProductCompress

import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Protocol Nodes and Node-Indexed Truncated Simulation for Direct Product Compression

This module defines the finite node type `ProtocolNode p` of a deterministic communication protocol
together with node-indexed truncated transcript simulation `simTruncNode` and remaining pathwise
clipped KL divergence `remKL`, supporting the communication direct product theorem
(`thm: direct product`, [BRWY13], `main.tex:1011-1016`) of *Quantum Communication Advantage in
TFNP* (`arXiv:2411.03296`).
-/

public section

noncomputable section

namespace Papers.arxiv_2411_03296

open Finset
open Cslib.Communication Cslib.Probability Cslib.Probability.PMF
open scoped BigOperators ENNReal

/-! ### 3. Protocol nodes `ProtocolNode p` and node-indexed truncated simulator -/

section ProtocolNodes

variable {X Y Z : Type*}

/-- Finite inductive type of all nodes (internal and leaf) of a deterministic protocol `p`. -/
inductive ProtocolNode : Protocol X Y Z → Type _
  | root {p : Protocol X Y Z} : ProtocolNode p
  | aliceFalse {s : X → Bool} {p₀ p₁ : Protocol X Y Z} :
      ProtocolNode p₀ → ProtocolNode (.alice s p₀ p₁)
  | aliceTrue {s : X → Bool} {p₀ p₁ : Protocol X Y Z} :
      ProtocolNode p₁ → ProtocolNode (.alice s p₀ p₁)
  | bobFalse {s : Y → Bool} {p₀ p₁ : Protocol X Y Z} :
      ProtocolNode p₀ → ProtocolNode (.bob s p₀ p₁)
  | bobTrue {s : Y → Bool} {p₀ p₁ : Protocol X Y Z} :
      ProtocolNode p₁ → ProtocolNode (.bob s p₀ p₁)

namespace ProtocolNode

/-- Number of nodes in a deterministic protocol tree. -/
@[expose] def nodeCount : Protocol X Y Z → ℕ
  | .output _ => 1
  | .alice _ p₀ p₁ => 1 + (nodeCount p₀ + nodeCount p₁)
  | .bob _ p₀ p₁ => 1 + (nodeCount p₀ + nodeCount p₁)

/-- Equivalence between `ProtocolNode p` and `Fin (nodeCount p)`. -/
def equivFin : ∀ p : Protocol X Y Z, ProtocolNode p ≃ Fin (nodeCount p)
  | .output _ =>
      { toFun := fun _ => ⟨0, by simp [nodeCount]⟩
        invFun := fun _ => .root
        left_inv := fun v => by cases v; rfl
        right_inv := fun i => Fin.ext (by
          have h := i.isLt; simp only [nodeCount] at h; dsimp only; omega) }
  | .alice s p₀ p₁ =>
      let e1 : PUnit.{1} ≃ Fin 1 :=
        { toFun := fun _ => 0
          invFun := fun _ => .unit
          left_inv := fun _ => rfl
          right_inv := fun i => Fin.ext (by omega) }
      let eSum : Option (ProtocolNode p₀ ⊕ ProtocolNode p₁) ≃
          Fin (1 + (nodeCount p₀ + nodeCount p₁)) :=
        (Equiv.optionEquivSumPUnit _).trans
          ((Equiv.sumComm _ _).trans
            ((e1.sumCongr
              (((equivFin p₀).sumCongr (equivFin p₁)).trans finSumFinEquiv)).trans finSumFinEquiv))
      let eNode : ProtocolNode (.alice s p₀ p₁) ≃ Option (ProtocolNode p₀ ⊕ ProtocolNode p₁) :=
        { toFun := fun
            | .root => none
            | .aliceFalse v => some (.inl v)
            | .aliceTrue v => some (.inr v)
          invFun := fun
            | none => .root
            | some (.inl v) => .aliceFalse v
            | some (.inr v) => .aliceTrue v
          left_inv := fun v => by cases v <;> rfl
          right_inv := fun o => by rcases o with _ | (_ | _) <;> rfl }
      eNode.trans eSum
  | .bob s p₀ p₁ =>
      let e1 : PUnit.{1} ≃ Fin 1 :=
        { toFun := fun _ => 0
          invFun := fun _ => .unit
          left_inv := fun _ => rfl
          right_inv := fun i => Fin.ext (by omega) }
      let eSum : Option (ProtocolNode p₀ ⊕ ProtocolNode p₁) ≃
          Fin (1 + (nodeCount p₀ + nodeCount p₁)) :=
        (Equiv.optionEquivSumPUnit _).trans
          ((Equiv.sumComm _ _).trans
            ((e1.sumCongr
              (((equivFin p₀).sumCongr (equivFin p₁)).trans finSumFinEquiv)).trans finSumFinEquiv))
      let eNode : ProtocolNode (.bob s p₀ p₁) ≃ Option (ProtocolNode p₀ ⊕ ProtocolNode p₁) :=
        { toFun := fun
            | .root => none
            | .bobFalse v => some (.inl v)
            | .bobTrue v => some (.inr v)
          invFun := fun
            | none => .root
            | some (.inl v) => .bobFalse v
            | some (.inr v) => .bobTrue v
          left_inv := fun v => by cases v <;> rfl
          right_inv := fun o => by rcases o with _ | (_ | _) <;> rfl }
      eNode.trans eSum

instance instFintype (p : Protocol X Y Z) : Fintype (ProtocolNode p) :=
  Fintype.ofEquiv (Fin (nodeCount p)) (ProtocolNode.equivFin p).symm

instance instDecidableEq (p : Protocol X Y Z) : DecidableEq (ProtocolNode p) :=
  (ProtocolNode.equivFin p).decidableEq

/-- Subprotocol rooted at node `v`. -/
@[expose] def subprotocol : ∀ {p : Protocol X Y Z}, ProtocolNode p → Protocol X Y Z
  | p, .root => p
  | _, .aliceFalse v => subprotocol v
  | _, .aliceTrue v => subprotocol v
  | _, .bobFalse v => subprotocol v
  | _, .bobTrue v => subprotocol v

@[simp]
theorem subprotocol_root {p : Protocol X Y Z} : (ProtocolNode.root (p := p)).subprotocol = p := rfl

@[simp]
theorem subprotocol_aliceFalse {s : X → Bool} {p₀ p₁ : Protocol X Y Z} (v : ProtocolNode p₀) :
    (ProtocolNode.aliceFalse (s := s) (p₁ := p₁) v).subprotocol = v.subprotocol := rfl

@[simp]
theorem subprotocol_aliceTrue {s : X → Bool} {p₀ p₁ : Protocol X Y Z} (v : ProtocolNode p₁) :
    (ProtocolNode.aliceTrue (s := s) (p₀ := p₀) v).subprotocol = v.subprotocol := rfl

@[simp]
theorem subprotocol_bobFalse {s : Y → Bool} {p₀ p₁ : Protocol X Y Z} (v : ProtocolNode p₀) :
    (ProtocolNode.bobFalse (s := s) (p₁ := p₁) v).subprotocol = v.subprotocol := rfl

@[simp]
theorem subprotocol_bobTrue {s : Y → Bool} {p₀ p₁ : Protocol X Y Z} (v : ProtocolNode p₁) :
    (ProtocolNode.bobTrue (s := s) (p₀ := p₀) v).subprotocol = v.subprotocol := rfl

/-- Whether `v` is a leaf of `p`. -/
@[expose] def isLeaf {p : Protocol X Y Z} (v : ProtocolNode p) : Bool :=
  match subprotocol v with
  | .output _ => true
  | _ => false

theorem isLeaf_eq {p : Protocol X Y Z} (v : ProtocolNode p) :
    v.isLeaf = match subprotocol v with | .output _ => true | _ => false := rfl

@[simp]
theorem isLeaf_root_output (z : Z) :
    (ProtocolNode.root (p := Protocol.output (X := X) (Y := Y) z)).isLeaf = true := rfl

@[simp]
theorem isLeaf_root_alice (s : X → Bool) (p₀ p₁ : Protocol X Y Z) :
    (ProtocolNode.root (p := .alice s p₀ p₁)).isLeaf = false := rfl

@[simp]
theorem isLeaf_root_bob (s : Y → Bool) (p₀ p₁ : Protocol X Y Z) :
    (ProtocolNode.root (p := .bob s p₀ p₁)).isLeaf = false := rfl

@[simp]
theorem isLeaf_aliceFalse {s : X → Bool} {p₀ p₁ : Protocol X Y Z} (v : ProtocolNode p₀) :
    (ProtocolNode.aliceFalse (s := s) (p₁ := p₁) v).isLeaf = v.isLeaf := rfl

@[simp]
theorem isLeaf_aliceTrue {s : X → Bool} {p₀ p₁ : Protocol X Y Z} (v : ProtocolNode p₁) :
    (ProtocolNode.aliceTrue (s := s) (p₀ := p₀) v).isLeaf = v.isLeaf := rfl

@[simp]
theorem isLeaf_bobFalse {s : Y → Bool} {p₀ p₁ : Protocol X Y Z} (v : ProtocolNode p₀) :
    (ProtocolNode.bobFalse (s := s) (p₁ := p₁) v).isLeaf = v.isLeaf := rfl

@[simp]
theorem isLeaf_bobTrue {s : Y → Bool} {p₀ p₁ : Protocol X Y Z} (v : ProtocolNode p₁) :
    (ProtocolNode.bobTrue (s := s) (p₀ := p₀) v).isLeaf = v.isLeaf := rfl

/-- Output stored at a leaf node (defaulting to `z₀` on internal nodes). -/
@[expose] def leafVal {p : Protocol X Y Z} (z₀ : Z) (v : ProtocolNode p) : Z :=
  match subprotocol v with
  | .output z => z
  | _ => z₀

/-- Remaining protocol depth below `v`. -/
@[expose] def remDepth {p : Protocol X Y Z} (v : ProtocolNode p) : ℕ :=
  (subprotocol v).depth

/-- Advance one step from node `v` along bit `b` (staying at `v` if `v` is already a leaf). -/
@[expose] def stepChild : ∀ {p : Protocol X Y Z}, ProtocolNode p → Bool → ProtocolNode p
  | .output _, .root, _ => .root
  | .alice _ _ _, .root, false => .aliceFalse .root
  | .alice _ _ _, .root, true => .aliceTrue .root
  | .bob _ _ _, .root, false => .bobFalse .root
  | .bob _ _ _, .root, true => .bobTrue .root
  | .alice _ _ _, .aliceFalse v, b => .aliceFalse (stepChild v b)
  | .alice _ _ _, .aliceTrue v, b => .aliceTrue (stepChild v b)
  | .bob _ _ _, .bobFalse v, b => .bobFalse (stepChild v b)
  | .bob _ _ _, .bobTrue v, b => .bobTrue (stepChild v b)

@[simp]
theorem stepChild_root_output (z : Z) (b : Bool) :
    stepChild (ProtocolNode.root (p := Protocol.output (X := X) (Y := Y) z)) b = .root := rfl

@[simp]
theorem stepChild_root_alice_false (s : X → Bool) (p₀ p₁ : Protocol X Y Z) :
    stepChild (ProtocolNode.root (p := .alice s p₀ p₁)) false = .aliceFalse .root := rfl

@[simp]
theorem stepChild_root_alice_true (s : X → Bool) (p₀ p₁ : Protocol X Y Z) :
    stepChild (ProtocolNode.root (p := .alice s p₀ p₁)) true = .aliceTrue .root := rfl

@[simp]
theorem stepChild_root_bob_false (s : Y → Bool) (p₀ p₁ : Protocol X Y Z) :
    stepChild (ProtocolNode.root (p := .bob s p₀ p₁)) false = .bobFalse .root := rfl

@[simp]
theorem stepChild_root_bob_true (s : Y → Bool) (p₀ p₁ : Protocol X Y Z) :
    stepChild (ProtocolNode.root (p := .bob s p₀ p₁)) true = .bobTrue .root := rfl

@[simp]
theorem stepChild_aliceFalse {s : X → Bool} {p₀ p₁ : Protocol X Y Z} (v : ProtocolNode p₀)
    (b : Bool) :
    stepChild (ProtocolNode.aliceFalse (s := s) (p₁ := p₁) v) b = .aliceFalse (stepChild v b) := rfl

@[simp]
theorem stepChild_aliceTrue {s : X → Bool} {p₀ p₁ : Protocol X Y Z} (v : ProtocolNode p₁)
    (b : Bool) :
    stepChild (ProtocolNode.aliceTrue (s := s) (p₀ := p₀) v) b = .aliceTrue (stepChild v b) := rfl

@[simp]
theorem stepChild_bobFalse {s : Y → Bool} {p₀ p₁ : Protocol X Y Z} (v : ProtocolNode p₀)
    (b : Bool) :
    stepChild (ProtocolNode.bobFalse (s := s) (p₁ := p₁) v) b = .bobFalse (stepChild v b) := rfl

@[simp]
theorem stepChild_bobTrue {s : Y → Bool} {p₀ p₁ : Protocol X Y Z} (v : ProtocolNode p₁)
    (b : Bool) :
    stepChild (ProtocolNode.bobTrue (s := s) (p₀ := p₀) v) b = .bobTrue (stepChild v b) := rfl

theorem remDepth_stepChild_lt {p : Protocol X Y Z} {v : ProtocolNode p} (hv : v.isLeaf = false)
    (b : Bool) : (stepChild v b).remDepth < v.remDepth := by
  induction v with
  | @root p =>
    cases p with
    | output _ => simp [isLeaf, subprotocol] at hv
    | alice _ p₀ p₁ =>
      cases b <;> simp only [stepChild, remDepth, subprotocol, Protocol.depth] <;> omega
    | bob _ p₀ p₁ =>
      cases b <;> simp only [stepChild, remDepth, subprotocol, Protocol.depth] <;> omega
  | aliceFalse v ih => exact ih hv
  | aliceTrue v ih => exact ih hv
  | bobFalse v ih => exact ih hv
  | bobTrue v ih => exact ih hv

theorem remDepth_le_depth {p : Protocol X Y Z} (v : ProtocolNode p) : v.remDepth ≤ p.depth := by
  induction v with
  | root => exact le_rfl
  | aliceFalse v ih =>
    simp only [remDepth, subprotocol, Protocol.depth] at ih ⊢; omega
  | aliceTrue v ih =>
    simp only [remDepth, subprotocol, Protocol.depth] at ih ⊢; omega
  | bobFalse v ih =>
    simp only [remDepth, subprotocol, Protocol.depth] at ih ⊢; omega
  | bobTrue v ih =>
    simp only [remDepth, subprotocol, Protocol.depth] at ih ⊢; omega

/-- Embed a leaf `l : ProtocolLeaf p` as a leaf `ProtocolNode p`. -/
@[expose] def ofLeaf : ∀ {p : Protocol X Y Z}, ProtocolLeaf p → ProtocolNode p
  | .output _, .here => .root
  | .alice _ _ _, .aliceFalse l => .aliceFalse (ofLeaf l)
  | .alice _ _ _, .aliceTrue l => .aliceTrue (ofLeaf l)
  | .bob _ _ _, .bobFalse l => .bobFalse (ofLeaf l)
  | .bob _ _ _, .bobTrue l => .bobTrue (ofLeaf l)

theorem ofLeaf_injective (p : Protocol X Y Z) : Function.Injective (@ofLeaf X Y Z p) := by
  induction p with
  | output _ => intro l₁ l₂ _; cases l₁; cases l₂; rfl
  | alice _ p₀ p₁ ih₀ ih₁ =>
    intro l₁ l₂ h
    cases l₁ <;> cases l₂ <;> simp only [ofLeaf, reduceCtorEq] at h
    · exact congrArg _ (ih₀ (ProtocolNode.aliceFalse.inj h))
    · exact congrArg _ (ih₁ (ProtocolNode.aliceTrue.inj h))
  | bob _ p₀ p₁ ih₀ ih₁ =>
    intro l₁ l₂ h
    cases l₁ <;> cases l₂ <;> simp only [ofLeaf, reduceCtorEq] at h
    · exact congrArg _ (ih₀ (ProtocolNode.bobFalse.inj h))
    · exact congrArg _ (ih₁ (ProtocolNode.bobTrue.inj h))

theorem isLeaf_ofLeaf {p : Protocol X Y Z} (l : ProtocolLeaf p) : (ofLeaf l).isLeaf = true := by
  induction l with
  | here => rfl
  | aliceFalse _ ih => exact ih
  | aliceTrue _ ih => exact ih
  | bobFalse _ ih => exact ih
  | bobTrue _ ih => exact ih

theorem leafVal_ofLeaf {p : Protocol X Y Z} (z₀ : Z) (l : ProtocolLeaf p) :
    (ofLeaf l).leafVal z₀ = ProtocolLeaf.leafOutput l := by
  induction l with
  | here => rfl
  | aliceFalse _ ih => exact ih
  | aliceTrue _ ih => exact ih
  | bobFalse _ ih => exact ih
  | bobTrue _ ih => exact ih

/-- Recover a `ProtocolLeaf p` from a leaf `ProtocolNode p`. -/
@[expose] def toLeaf : ∀ {p : Protocol X Y Z} (v : ProtocolNode p),
    v.isLeaf = true → ProtocolLeaf p
  | .output _, .root, _ => .here
  | .alice _ _ _, .root, h => absurd h (by simp [isLeaf, subprotocol])
  | .bob _ _ _, .root, h => absurd h (by simp [isLeaf, subprotocol])
  | .alice _ _ _, .aliceFalse v, h => .aliceFalse (toLeaf v h)
  | .alice _ _ _, .aliceTrue v, h => .aliceTrue (toLeaf v h)
  | .bob _ _ _, .bobFalse v, h => .bobFalse (toLeaf v h)
  | .bob _ _ _, .bobTrue v, h => .bobTrue (toLeaf v h)

theorem ofLeaf_toLeaf {p : Protocol X Y Z} (v : ProtocolNode p) (hv : v.isLeaf = true) :
    ofLeaf (toLeaf v hv) = v := by
  induction v with
  | @root p =>
    cases p with
    | output _ => rfl
    | alice _ _ _ => simp [isLeaf, subprotocol] at hv
    | bob _ _ _ => simp [isLeaf, subprotocol] at hv
  | aliceFalse v ih => exact congrArg ProtocolNode.aliceFalse (ih hv)
  | aliceTrue v ih => exact congrArg ProtocolNode.aliceTrue (ih hv)
  | bobFalse v ih => exact congrArg ProtocolNode.bobFalse (ih hv)
  | bobTrue v ih => exact congrArg ProtocolNode.bobTrue (ih hv)

theorem toLeaf_ofLeaf {p : Protocol X Y Z} (l : ProtocolLeaf p) :
    toLeaf (ofLeaf l) (isLeaf_ofLeaf l) = l :=
  ofLeaf_injective p (ofLeaf_toLeaf (ofLeaf l) (isLeaf_ofLeaf l))

/-- Depth from the root to node `v`. -/
@[expose] def depthFromRoot : ∀ {p : Protocol X Y Z}, ProtocolNode p → ℕ
  | _, .root => 0
  | _, .aliceFalse v => depthFromRoot v + 1
  | _, .aliceTrue v => depthFromRoot v + 1
  | _, .bobFalse v => depthFromRoot v + 1
  | _, .bobTrue v => depthFromRoot v + 1

theorem depthFromRoot_stepChild {p : Protocol X Y Z} {v : ProtocolNode p}
    (hv : v.isLeaf = false) (b : Bool) :
    (stepChild v b).depthFromRoot = v.depthFromRoot + 1 := by
  induction v with
  | @root p =>
    cases p with
    | output _ => simp [isLeaf, subprotocol] at hv
    | alice _ _ _ => cases b <;> rfl
    | bob _ _ _ => cases b <;> rfl
  | aliceFalse v ih => simp [depthFromRoot, ih hv]
  | aliceTrue v ih => simp [depthFromRoot, ih hv]
  | bobFalse v ih => simp [depthFromRoot, ih hv]
  | bobTrue v ih => simp [depthFromRoot, ih hv]

theorem depthFromRoot_add_remDepth_le {p : Protocol X Y Z} (v : ProtocolNode p) :
    v.depthFromRoot + v.remDepth ≤ p.depth := by
  induction v with
  | root => simp [depthFromRoot, remDepth, subprotocol]
  | aliceFalse v ih => simp only [depthFromRoot, remDepth, subprotocol,
    Protocol.depth] at ih ⊢; omega
  | aliceTrue v ih => simp only [depthFromRoot, remDepth, subprotocol,
    Protocol.depth] at ih ⊢; omega
  | bobFalse v ih => simp only [depthFromRoot, remDepth, subprotocol, Protocol.depth] at ih ⊢; omega
  | bobTrue v ih => simp only [depthFromRoot, remDepth, subprotocol, Protocol.depth] at ih ⊢; omega

/-- Conditioned input distribution `D_v` at node `v`. -/
@[expose] def nodeDist {n : ℕ} {O : Type*} :
    ∀ {p : Protocol (Fin n → X) (Fin n → Y) O},
      PMF ((Fin n → X) × (Fin n → Y)) → ProtocolNode p → PMF ((Fin n → X) × (Fin n → Y))
  | _, D, .root => D
  | .alice s _ _, D, .aliceFalse v => nodeDist (condDist D (fun ω => s ω.1) false) v
  | .alice s _ _, D, .aliceTrue v => nodeDist (condDist D (fun ω => s ω.1) true) v
  | .bob s _ _, D, .bobFalse v => nodeDist (condDist D (fun ω => s ω.2) false) v
  | .bob s _ _, D, .bobTrue v => nodeDist (condDist D (fun ω => s ω.2) true) v

/-- Whether node `v` is owned by Bob (false for Alice or leaf). -/
@[expose] def isBobNode {p : Protocol X Y Z} (v : ProtocolNode p) : Bool :=
  match subprotocol v with
  | .bob _ _ _ => true
  | _ => false

theorem isBobNode_eq {p : Protocol X Y Z} (v : ProtocolNode p) :
    v.isBobNode = match subprotocol v with | .bob _ _ _ => true | _ => false := rfl

/-- Public reference bit distribution `r_v` at node `v` (uniform on leaves). -/
@[expose] def refBit {n : ℕ} {O : Type*} {p : Protocol (Fin n → X) (Fin n → Y) O}
    (D : PMF ((Fin n → X) × (Fin n → Y))) (v : ProtocolNode p) : PMF Bool :=
  match subprotocol v with
  | .output _ => PMF.pure false
  | .alice s _ _ => (nodeDist D v).map fun ω => s ω.1
  | .bob s _ _ => (nodeDist D v).map fun ω => s ω.2

theorem refBit_eq {n : ℕ} {O : Type*} {p : Protocol (Fin n → X) (Fin n → Y) O}
    (D : PMF ((Fin n → X) × (Fin n → Y))) (v : ProtocolNode p) :
    refBit D v = match subprotocol v with
      | .output _ => PMF.pure false
      | .alice s _ _ => (nodeDist D v).map fun ω => s ω.1
      | .bob s _ _ => (nodeDist D v).map fun ω => s ω.2 := rfl

/-- Accumulated clipped Alice KL up to node `v` under the `K_max` truncation rule. -/
@[expose] def accKLA {n : ℕ} {O : Type*} [Fintype X] [Fintype Y] :
    ∀ {p : Protocol (Fin n → X) (Fin n → Y) O},
      PMF ((Fin n → X) × (Fin n → Y)) → Fin n → ℝ → ℝ → X → ℝ → ProtocolNode p → ℝ
  | _, _, _, _, _, _, kA, .root => kA
  | .alice s _ _, D, j, ε, K_max, x, kA, .aliceFalse v =>
      let r := D.map fun ω => s ω.1
      let d := klBits (clipBit ε ((condDist D (fun ω => ω.1 j) x).map fun ω => s ω.1)) r
      let kA' := if kA + d ≤ K_max then kA + d else kA
      accKLA (condDist D (fun ω => s ω.1) false) j ε K_max x kA' v
  | .alice s _ _, D, j, ε, K_max, x, kA, .aliceTrue v =>
      let r := D.map fun ω => s ω.1
      let d := klBits (clipBit ε ((condDist D (fun ω => ω.1 j) x).map fun ω => s ω.1)) r
      let kA' := if kA + d ≤ K_max then kA + d else kA
      accKLA (condDist D (fun ω => s ω.1) true) j ε K_max x kA' v
  | .bob s _ _, D, j, ε, K_max, x, kA, .bobFalse v =>
      accKLA (condDist D (fun ω => s ω.2) false) j ε K_max x kA v
  | .bob s _ _, D, j, ε, K_max, x, kA, .bobTrue v =>
      accKLA (condDist D (fun ω => s ω.2) true) j ε K_max x kA v

/-- Accumulated clipped Bob KL up to node `v` under the `K_max` truncation rule. -/
@[expose] def accKLB {n : ℕ} {O : Type*} [Fintype X] [Fintype Y] :
    ∀ {p : Protocol (Fin n → X) (Fin n → Y) O},
      PMF ((Fin n → X) × (Fin n → Y)) → Fin n → ℝ → ℝ → Y → ℝ → ProtocolNode p → ℝ
  | _, _, _, _, _, _, kB, .root => kB
  | .alice s _ _, D, j, ε, K_max, y, kB, .aliceFalse v =>
      accKLB (condDist D (fun ω => s ω.1) false) j ε K_max y kB v
  | .alice s _ _, D, j, ε, K_max, y, kB, .aliceTrue v =>
      accKLB (condDist D (fun ω => s ω.1) true) j ε K_max y kB v
  | .bob s _ _, D, j, ε, K_max, y, kB, .bobFalse v =>
      let r := D.map fun ω => s ω.2
      let d := klBits (clipBit ε ((condDist D (fun ω => ω.2 j) y).map fun ω => s ω.2)) r
      let kB' := if kB + d ≤ K_max then kB + d else kB
      accKLB (condDist D (fun ω => s ω.2) false) j ε K_max y kB' v
  | .bob s _ _, D, j, ε, K_max, y, kB, .bobTrue v =>
      let r := D.map fun ω => s ω.2
      let d := klBits (clipBit ε ((condDist D (fun ω => ω.2 j) y).map fun ω => s ω.2)) r
      let kB' := if kB + d ≤ K_max then kB + d else kB
      accKLB (condDist D (fun ω => s ω.2) true) j ε K_max y kB' v

/-- Alice's truncated step distribution `qA''_v` at node `v` (defaults to `refBit` on Bob/leaf
nodes or when budget `K_max` would be exceeded). -/
@[expose] def bitA {n : ℕ} {O : Type*} [Fintype X] [Fintype Y]
    {p : Protocol (Fin n → X) (Fin n → Y) O} (D : PMF ((Fin n → X) × (Fin n → Y)))
    (j : Fin n) (ε K_max : ℝ) (x : X) (v : ProtocolNode p) : PMF Bool :=
  match subprotocol v with
  | .alice s _ _ =>
      let Dv := nodeDist D v
      let r := Dv.map fun ω => s ω.1
      let q' := clipBit ε ((condDist Dv (fun ω => ω.1 j) x).map fun ω => s ω.1)
      if accKLA D j ε K_max x 0 v + klBits q' r ≤ K_max then q' else r
  | _ => refBit D v

theorem bitA_eq {n : ℕ} {O : Type*} [Fintype X] [Fintype Y]
    {p : Protocol (Fin n → X) (Fin n → Y) O} (D : PMF ((Fin n → X) × (Fin n → Y)))
    (j : Fin n) (ε K_max : ℝ) (x : X) (v : ProtocolNode p) :
    bitA D j ε K_max x v = match subprotocol v with
      | .alice s _ _ =>
          let Dv := nodeDist D v
          let r := Dv.map fun ω => s ω.1
          let q' := clipBit ε ((condDist Dv (fun ω => ω.1 j) x).map fun ω => s ω.1)
          if accKLA D j ε K_max x 0 v + klBits q' r ≤ K_max then q' else r
      | _ => refBit D v := rfl

/-- Bob's truncated step distribution `qB''_v` at node `v` (defaults to `refBit` on Alice/leaf
nodes or when budget `K_max` would be exceeded). -/
@[expose] def bitB {n : ℕ} {O : Type*} [Fintype X] [Fintype Y]
    {p : Protocol (Fin n → X) (Fin n → Y) O} (D : PMF ((Fin n → X) × (Fin n → Y)))
    (j : Fin n) (ε K_max : ℝ) (y : Y) (v : ProtocolNode p) : PMF Bool :=
  match subprotocol v with
  | .bob s _ _ =>
      let Dv := nodeDist D v
      let r := Dv.map fun ω => s ω.2
      let q' := clipBit ε ((condDist Dv (fun ω => ω.2 j) y).map fun ω => s ω.2)
      if accKLB D j ε K_max y 0 v + klBits q' r ≤ K_max then q' else r
  | _ => refBit D v

theorem bitB_eq {n : ℕ} {O : Type*} [Fintype X] [Fintype Y]
    {p : Protocol (Fin n → X) (Fin n → Y) O} (D : PMF ((Fin n → X) × (Fin n → Y)))
    (j : Fin n) (ε K_max : ℝ) (y : Y) (v : ProtocolNode p) :
    bitB D j ε K_max y v = match subprotocol v with
      | .bob s _ _ =>
          let Dv := nodeDist D v
          let r := Dv.map fun ω => s ω.2
          let q' := clipBit ε ((condDist Dv (fun ω => ω.2 j) y).map fun ω => s ω.2)
          if accKLB D j ε K_max y 0 v + klBits q' r ≤ K_max then q' else r
      | _ => refBit D v := rfl

/-- Combined step distribution of `simTrunc` at node `v`: `bitA` on Alice nodes, `bitB` on Bob
nodes. -/
@[expose] def stepBit {n : ℕ} {O : Type*} [Fintype X] [Fintype Y]
    {p : Protocol (Fin n → X) (Fin n → Y) O} (D : PMF ((Fin n → X) × (Fin n → Y)))
    (j : Fin n) (ε K_max : ℝ) (x : X) (y : Y) (v : ProtocolNode p) : PMF Bool :=
  if v.isBobNode then bitB D j ε K_max y v else bitA D j ε K_max x v

theorem stepBit_eq {n : ℕ} {O : Type*} [Fintype X] [Fintype Y]
    {p : Protocol (Fin n → X) (Fin n → Y) O} (D : PMF ((Fin n → X) × (Fin n → Y)))
    (j : Fin n) (ε K_max : ℝ) (x : X) (y : Y) (v : ProtocolNode p) :
    stepBit D j ε K_max x y v =
      if v.isBobNode then bitB D j ε K_max y v else bitA D j ε K_max x v := rfl

theorem bitA_support_subset {n : ℕ} {O : Type*} [Fintype X] [Fintype Y]
    {p : Protocol (Fin n → X) (Fin n → Y) O}
    (D : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) {ε : ℝ} (hε : ε < 1 / 2)
    (K_max : ℝ) (x : X) (v : ProtocolNode p) :
    (bitA D j ε K_max x v).support ⊆ (refBit D v).support := by
  unfold bitA refBit
  cases h : subprotocol v with
  | output _ => exact Set.Subset.refl _
  | bob _ _ _ => exact Set.Subset.refl _
  | alice s p₀ p₁ =>
    dsimp only
    split_ifs
    · exact (clipBit_support_subset hε _).trans (condDist_map_support_subset _ _ _ _)
    · exact Set.Subset.refl _

theorem bitB_support_subset {n : ℕ} {O : Type*} [Fintype X] [Fintype Y]
    {p : Protocol (Fin n → X) (Fin n → Y) O}
    (D : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) {ε : ℝ} (hε : ε < 1 / 2)
    (K_max : ℝ) (y : Y) (v : ProtocolNode p) :
    (bitB D j ε K_max y v).support ⊆ (refBit D v).support := by
  unfold bitB refBit
  cases h : subprotocol v with
  | output _ => exact Set.Subset.refl _
  | alice _ _ _ => exact Set.Subset.refl _
  | bob s p₀ p₁ =>
    dsimp only
    split_ifs
    · exact (clipBit_support_subset hε _).trans (condDist_map_support_subset _ _ _ _)
    · exact Set.Subset.refl _

theorem stepBit_support_subset {n : ℕ} {O : Type*} [Fintype X] [Fintype Y]
    {p : Protocol (Fin n → X) (Fin n → Y) O}
    (D : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) {ε : ℝ} (hε : ε < 1 / 2)
    (K_max : ℝ) (x : X) (y : Y) (v : ProtocolNode p) :
    (stepBit D j ε K_max x y v).support ⊆ (refBit D v).support := by
  unfold stepBit
  split_ifs
  · exact bitB_support_subset D j hε K_max y v
  · exact bitA_support_subset D j hε K_max x v

theorem accKLA_le {n : ℕ} {O : Type*} [Fintype X] [Fintype Y]
    {p : Protocol (Fin n → X) (Fin n → Y) O} (D : PMF ((Fin n → X) × (Fin n → Y)))
    (j : Fin n) (ε K_max : ℝ) (x : X) {kA : ℝ} (hkA : kA ≤ K_max) (v : ProtocolNode p) :
    accKLA D j ε K_max x kA v ≤ K_max := by
  induction v generalizing D kA with
  | root => exact hkA
  | aliceFalse v ih =>
    unfold accKLA
    refine ih _ ?_
    split_ifs with h <;> assumption
  | aliceTrue v ih =>
    unfold accKLA
    refine ih _ ?_
    split_ifs with h <;> assumption
  | bobFalse v ih => exact ih _ hkA
  | bobTrue v ih => exact ih _ hkA

theorem accKLB_le {n : ℕ} {O : Type*} [Fintype X] [Fintype Y]
    {p : Protocol (Fin n → X) (Fin n → Y) O} (D : PMF ((Fin n → X) × (Fin n → Y)))
    (j : Fin n) (ε K_max : ℝ) (y : Y) {kB : ℝ} (hkB : kB ≤ K_max) (v : ProtocolNode p) :
    accKLB D j ε K_max y kB v ≤ K_max := by
  induction v generalizing D kB with
  | root => exact hkB
  | aliceFalse v ih => exact ih _ hkB
  | aliceTrue v ih => exact ih _ hkB
  | bobFalse v ih =>
    unfold accKLB
    refine ih _ ?_
    split_ifs with h <;> assumption
  | bobTrue v ih =>
    unfold accKLB
    refine ih _ ?_
    split_ifs with h <;> assumption

theorem accKLA_stepChild {n : ℕ} {O : Type*} [Fintype X] [Fintype Y]
    {p : Protocol (Fin n → X) (Fin n → Y) O} (D : PMF ((Fin n → X) × (Fin n → Y)))
    (j : Fin n) (ε K_max : ℝ) (x : X) (v : ProtocolNode p) (b : Bool) :
    accKLA D j ε K_max x 0 (stepChild v b) =
      accKLA D j ε K_max x 0 v + klBits (bitA D j ε K_max x v) (refBit D v) := by
  have hgen : ∀ {q : Protocol (Fin n → X) (Fin n → Y) O}
      (D' : PMF ((Fin n → X) × (Fin n → Y))) (kA : ℝ) (w : ProtocolNode q),
      accKLA D' j ε K_max x kA (stepChild w b) =
        accKLA D' j ε K_max x kA w +
          match subprotocol w with
          | .alice s _ _ =>
              let Dw := nodeDist D' w
              let r := Dw.map fun ω => s ω.1
              let q' := clipBit ε ((condDist Dw (fun ω => ω.1 j) x).map fun ω => s ω.1)
              if accKLA D' j ε K_max x kA w + klBits q' r ≤ K_max then klBits q' r else 0
          | _ => 0 := by
    intro q D' kA w
    induction w generalizing D' kA with
    | @root q =>
      cases q with
      | output _ => simp [stepChild, accKLA, subprotocol]
      | alice s p₀ p₁ =>
        cases b <;>
        · simp only [stepChild, accKLA, subprotocol, nodeDist]
          by_cases hc : kA + klBits (clipBit ε ((condDist D' (fun ω => ω.1 j) x).map fun ω =>
              s ω.1)) (D'.map fun ω => s ω.1) ≤ K_max <;> simp [hc]
      | bob s p₀ p₁ =>
        cases b <;> simp [stepChild, accKLA, subprotocol]
    | aliceFalse w ih =>
      simp only [stepChild, accKLA, subprotocol, nodeDist]
      exact ih _ _
    | aliceTrue w ih =>
      simp only [stepChild, accKLA, subprotocol, nodeDist]
      exact ih _ _
    | bobFalse w ih =>
      simp only [stepChild, accKLA, subprotocol, nodeDist]
      exact ih _ _
    | bobTrue w ih =>
      simp only [stepChild, accKLA, subprotocol, nodeDist]
      exact ih _ _
  rw [hgen D 0 v]
  congr 1
  unfold bitA refBit
  cases h : subprotocol v with
  | output _ => simp [klBits_self]
  | bob _ _ _ => simp [klBits_self]
  | alice s p₀ p₁ =>
    dsimp only
    split_ifs <;> simp [klBits_self]

theorem accKLB_stepChild {n : ℕ} {O : Type*} [Fintype X] [Fintype Y]
    {p : Protocol (Fin n → X) (Fin n → Y) O} (D : PMF ((Fin n → X) × (Fin n → Y)))
    (j : Fin n) (ε K_max : ℝ) (y : Y) (v : ProtocolNode p) (b : Bool) :
    accKLB D j ε K_max y 0 (stepChild v b) =
      accKLB D j ε K_max y 0 v + klBits (bitB D j ε K_max y v) (refBit D v) := by
  have hgen : ∀ {q : Protocol (Fin n → X) (Fin n → Y) O}
      (D' : PMF ((Fin n → X) × (Fin n → Y))) (kB : ℝ) (w : ProtocolNode q),
      accKLB D' j ε K_max y kB (stepChild w b) =
        accKLB D' j ε K_max y kB w +
          match subprotocol w with
          | .bob s _ _ =>
              let Dw := nodeDist D' w
              let r := Dw.map fun ω => s ω.2
              let q' := clipBit ε ((condDist Dw (fun ω => ω.2 j) y).map fun ω => s ω.2)
              if accKLB D' j ε K_max y kB w + klBits q' r ≤ K_max then klBits q' r else 0
          | _ => 0 := by
    intro q D' kB w
    induction w generalizing D' kB with
    | @root q =>
      cases q with
      | output _ => simp [stepChild, accKLB, subprotocol]
      | alice s p₀ p₁ =>
        cases b <;> simp [stepChild, accKLB, subprotocol]
      | bob s p₀ p₁ =>
        cases b <;>
        · simp only [stepChild, accKLB, subprotocol, nodeDist]
          by_cases hc : kB + klBits (clipBit ε ((condDist D' (fun ω => ω.2 j) y).map fun ω =>
              s ω.2)) (D'.map fun ω => s ω.2) ≤ K_max <;> simp [hc]
    | aliceFalse w ih =>
      simp only [stepChild, accKLB, subprotocol, nodeDist]
      exact ih _ _
    | aliceTrue w ih =>
      simp only [stepChild, accKLB, subprotocol, nodeDist]
      exact ih _ _
    | bobFalse w ih =>
      simp only [stepChild, accKLB, subprotocol, nodeDist]
      exact ih _ _
    | bobTrue w ih =>
      simp only [stepChild, accKLB, subprotocol, nodeDist]
      exact ih _ _
  rw [hgen D 0 v]
  congr 1
  unfold bitB refBit
  cases h : subprotocol v with
  | output _ => simp [klBits_self]
  | alice _ _ _ => simp [klBits_self]
  | bob s p₀ p₁ =>
    dsimp only
    split_ifs <;> simp [klBits_self]

/-- Node-indexed truncated simulator starting at `v` and ending at a leaf node of `p`. -/
def simTruncNode {n : ℕ} {O : Type*} [Fintype X] [Fintype Y]
    {p : Protocol (Fin n → X) (Fin n → Y) O} (D : PMF ((Fin n → X) × (Fin n → Y)))
    (j : Fin n) (ε K_max : ℝ) (x : X) (y : Y) (v : ProtocolNode p) : PMF (ProtocolNode p) :=
  if hv : v.isLeaf = true then PMF.pure v
  else
    have _hltF : (stepChild v false).remDepth < v.remDepth :=
      remDepth_stepChild_lt (Bool.eq_false_iff.mpr hv) false
    have _hltT : (stepChild v true).remDepth < v.remDepth :=
      remDepth_stepChild_lt (Bool.eq_false_iff.mpr hv) true
    (stepBit D j ε K_max x y v).bind fun b =>
      if b then simTruncNode D j ε K_max x y (stepChild v true)
      else simTruncNode D j ε K_max x y (stepChild v false)
termination_by v.remDepth

theorem simTruncNode_of_isLeaf {n : ℕ} {O : Type*} [Fintype X] [Fintype Y]
    {p : Protocol (Fin n → X) (Fin n → Y) O} (D : PMF ((Fin n → X) × (Fin n → Y)))
    (j : Fin n) (ε K_max : ℝ) (x : X) (y : Y) {v : ProtocolNode p} (hv : v.isLeaf = true) :
    simTruncNode D j ε K_max x y v = PMF.pure v := by
  rw [simTruncNode]; simp [hv]

theorem simTruncNode_of_not_isLeaf {n : ℕ} {O : Type*} [Fintype X] [Fintype Y]
    {p : Protocol (Fin n → X) (Fin n → Y) O} (D : PMF ((Fin n → X) × (Fin n → Y)))
    (j : Fin n) (ε K_max : ℝ) (x : X) (y : Y) {v : ProtocolNode p} (hv : v.isLeaf = false) :
    simTruncNode D j ε K_max x y v =
      (stepBit D j ε K_max x y v).bind fun b =>
        if b then simTruncNode D j ε K_max x y (stepChild v true)
        else simTruncNode D j ε K_max x y (stepChild v false) := by
  rw [simTruncNode]; simp [hv]

theorem simTruncNode_root_eq_map_ofLeaf {n : ℕ} {O : Type*} [Fintype X] [Fintype Y]
    (p : Protocol (Fin n → X) (Fin n → Y) O)
    (D : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) (ε K_max : ℝ) (x : X) (y : Y) :
    simTruncNode D j ε K_max x y (.root (p := p)) =
      (simTrunc p D j ε K_max x y 0 0).map ofLeaf := by
  -- Prove the general node-shifting identity over any starting budgets `kA, kB` by recursion on
  -- `p`.
  suffices hgen : ∀ (q : Protocol (Fin n → X) (Fin n → Y) O)
      (D' : PMF ((Fin n → X) × (Fin n → Y))) (kA kB : ℝ)
      (lift : ProtocolNode q → ProtocolNode p)
      (hlift_sub : ∀ w, subprotocol (lift w) = subprotocol w)
      (hlift_dist : ∀ w, nodeDist D (lift w) = nodeDist D' w)
      (hlift_kA : ∀ w, accKLA D j ε K_max x 0 (lift w) = accKLA D' j ε K_max x kA w)
      (hlift_kB : ∀ w, accKLB D j ε K_max y 0 (lift w) = accKLB D' j ε K_max y kB w)
      (hlift_step : ∀ w b, lift (stepChild w b) = stepChild (lift w) b),
      simTruncNode D j ε K_max x y (lift .root) =
        (simTrunc q D' j ε K_max x y kA kB).map (fun l => lift (ofLeaf l)) by
    simpa using hgen p D 0 0 id (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ _ => rfl)
  intro q
  induction q with
  | output z =>
    intro D' kA kB lift hsub _ _ _ _
    rw [simTruncNode]
    have hleaf : (lift .root).isLeaf = true := by simp [isLeaf, hsub, subprotocol]
    simp only [hleaf, ↓reduceDIte, simTrunc_output, PMF.map, PMF.pure_bind, Function.comp_apply,
      ofLeaf]
  | alice s p₀ p₁ ih₀ ih₁ =>
    intro D' kA kB lift hsub hdist hkA hkB hstep
    rw [simTruncNode]
    have hleaf : (lift .root).isLeaf = false := by simp [isLeaf, hsub, subprotocol]
    simp only [hleaf, Bool.false_eq_true, ↓reduceDIte]
    have hbit : stepBit D j ε K_max x y (lift .root) =
        let r := D'.map fun ω => s ω.1
        let q' := clipBit ε ((condDist D' (fun ω => ω.1 j) x).map fun ω => s ω.1)
        if kA + klBits q' r ≤ K_max then q' else r := by
      have hnotB : (lift .root).isBobNode = false := by simp [isBobNode, hsub, subprotocol]
      unfold stepBit bitA refBit
      rw [hnotB]; simp only [Bool.false_eq_true, ↓reduceIte, hsub, subprotocol, hdist, nodeDist,
        hkA, accKLA]
    rw [hbit, simTrunc_alice, PMF.map_bind]
    congr 1; funext b
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, PMF.map_comp]
      have hst : stepChild (lift .root) false = lift (.aliceFalse .root) := (hstep .root false).symm
      rw [hst]
      exact ih₀ (condDist D' (fun ω => s ω.1) false)
        (if kA + klBits (clipBit ε ((condDist D' (fun ω => ω.1 j) x).map fun ω => s ω.1))
            (D'.map fun ω => s ω.1) ≤ K_max
         then kA + klBits (clipBit ε ((condDist D' (fun ω => ω.1 j) x).map fun ω => s ω.1))
            (D'.map fun ω => s ω.1)
         else kA) kB (fun w => lift (.aliceFalse w))
        (fun w => by simpa [subprotocol] using hsub (.aliceFalse w))
        (fun w => by simpa [nodeDist] using hdist (.aliceFalse w))
        (fun w => by simpa [accKLA] using hkA (.aliceFalse w))
        (fun w => by simpa [accKLB] using hkB (.aliceFalse w))
        (fun w b' => by simpa [stepChild] using hstep (.aliceFalse w) b')
    | true =>
      simp only [↓reduceIte, PMF.map_comp]
      have hst : stepChild (lift .root) true = lift (.aliceTrue .root) := (hstep .root true).symm
      rw [hst]
      exact ih₁ (condDist D' (fun ω => s ω.1) true)
        (if kA + klBits (clipBit ε ((condDist D' (fun ω => ω.1 j) x).map fun ω => s ω.1))
            (D'.map fun ω => s ω.1) ≤ K_max
         then kA + klBits (clipBit ε ((condDist D' (fun ω => ω.1 j) x).map fun ω => s ω.1))
            (D'.map fun ω => s ω.1)
         else kA) kB (fun w => lift (.aliceTrue w))
        (fun w => by simpa [subprotocol] using hsub (.aliceTrue w))
        (fun w => by simpa [nodeDist] using hdist (.aliceTrue w))
        (fun w => by simpa [accKLA] using hkA (.aliceTrue w))
        (fun w => by simpa [accKLB] using hkB (.aliceTrue w))
        (fun w b' => by simpa [stepChild] using hstep (.aliceTrue w) b')
  | bob s p₀ p₁ ih₀ ih₁ =>
    intro D' kA kB lift hsub hdist hkA hkB hstep
    rw [simTruncNode]
    have hleaf : (lift .root).isLeaf = false := by simp [isLeaf, hsub, subprotocol]
    simp only [hleaf, Bool.false_eq_true, ↓reduceDIte]
    have hbit : stepBit D j ε K_max x y (lift .root) =
        let r := D'.map fun ω => s ω.2
        let q' := clipBit ε ((condDist D' (fun ω => ω.2 j) y).map fun ω => s ω.2)
        if kB + klBits q' r ≤ K_max then q' else r := by
      have hB : (lift .root).isBobNode = true := by simp [isBobNode, hsub, subprotocol]
      unfold stepBit bitB refBit
      rw [hB]; simp only [↓reduceIte, hsub, subprotocol, hdist, nodeDist, hkB, accKLB]
    rw [hbit, simTrunc_bob, PMF.map_bind]
    congr 1; funext b
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, PMF.map_comp]
      have hst : stepChild (lift .root) false = lift (.bobFalse .root) := (hstep .root false).symm
      rw [hst]
      exact ih₀ (condDist D' (fun ω => s ω.2) false) kA
        (if kB + klBits (clipBit ε ((condDist D' (fun ω => ω.2 j) y).map fun ω => s ω.2))
            (D'.map fun ω => s ω.2) ≤ K_max
         then kB + klBits (clipBit ε ((condDist D' (fun ω => ω.2 j) y).map fun ω => s ω.2))
            (D'.map fun ω => s ω.2)
         else kB) (fun w => lift (.bobFalse w))
        (fun w => by simpa [subprotocol] using hsub (.bobFalse w))
        (fun w => by simpa [nodeDist] using hdist (.bobFalse w))
        (fun w => by simpa [accKLA] using hkA (.bobFalse w))
        (fun w => by simpa [accKLB] using hkB (.bobFalse w))
        (fun w b' => by simpa [stepChild] using hstep (.bobFalse w) b')
    | true =>
      simp only [↓reduceIte, PMF.map_comp]
      have hst : stepChild (lift .root) true = lift (.bobTrue .root) := (hstep .root true).symm
      rw [hst]
      exact ih₁ (condDist D' (fun ω => s ω.2) true) kA
        (if kB + klBits (clipBit ε ((condDist D' (fun ω => ω.2 j) y).map fun ω => s ω.2))
            (D'.map fun ω => s ω.2) ≤ K_max
         then kB + klBits (clipBit ε ((condDist D' (fun ω => ω.2 j) y).map fun ω => s ω.2))
            (D'.map fun ω => s ω.2)
         else kB) (fun w => lift (.bobTrue w))
        (fun w => by simpa [subprotocol] using hsub (.bobTrue w))
        (fun w => by simpa [nodeDist] using hdist (.bobTrue w))
        (fun w => by simpa [accKLA] using hkA (.bobTrue w))
        (fun w => by simpa [accKLB] using hkB (.bobTrue w))
        (fun w b' => by simpa [stepChild] using hstep (.bobTrue w) b')

/-- Expected remaining Alice + Bob KL divergence from node `v` under `simTruncNode`. -/
def remKL {n : ℕ} {O : Type*} [Fintype X] [Fintype Y]
    {p : Protocol (Fin n → X) (Fin n → Y) O} (D : PMF ((Fin n → X) × (Fin n → Y)))
    (j : Fin n) (ε K_max : ℝ) (x : X) (y : Y) (v : ProtocolNode p) : ℝ :=
  if hv : v.isLeaf = true then 0
  else
    have _hltF : (stepChild v false).remDepth < v.remDepth :=
      remDepth_stepChild_lt (Bool.eq_false_iff.mpr hv) false
    have _hltT : (stepChild v true).remDepth < v.remDepth :=
      remDepth_stepChild_lt (Bool.eq_false_iff.mpr hv) true
    klBits (stepBit D j ε K_max x y v) (refBit D v) +
      ((stepBit D j ε K_max x y v) false).toReal *
        remKL D j ε K_max x y (stepChild v false) +
      ((stepBit D j ε K_max x y v) true).toReal *
        remKL D j ε K_max x y (stepChild v true)
termination_by v.remDepth

theorem remKL_of_isLeaf {n : ℕ} {O : Type*} [Fintype X] [Fintype Y]
    {p : Protocol (Fin n → X) (Fin n → Y) O} (D : PMF ((Fin n → X) × (Fin n → Y)))
    (j : Fin n) (ε K_max : ℝ) (x : X) (y : Y) {v : ProtocolNode p} (hv : v.isLeaf = true) :
    remKL D j ε K_max x y v = 0 := by
  rw [remKL]; simp [hv]

theorem remKL_of_not_isLeaf {n : ℕ} {O : Type*} [Fintype X] [Fintype Y]
    {p : Protocol (Fin n → X) (Fin n → Y) O} (D : PMF ((Fin n → X) × (Fin n → Y)))
    (j : Fin n) (ε K_max : ℝ) (x : X) (y : Y) {v : ProtocolNode p} (hv : v.isLeaf = false) :
    remKL D j ε K_max x y v =
      klBits (stepBit D j ε K_max x y v) (refBit D v) +
        ((stepBit D j ε K_max x y v) false).toReal *
          remKL D j ε K_max x y (stepChild v false) +
        ((stepBit D j ε K_max x y v) true).toReal *
          remKL D j ε K_max x y (stepChild v true) := by
  rw [remKL]; simp [hv]

theorem remKL_eq_sub_acc {n : ℕ} {O : Type*} [Fintype X] [Fintype Y]
    {p : Protocol (Fin n → X) (Fin n → Y) O}
    (D : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) (ε K_max : ℝ) (x : X) (y : Y)
    (v : ProtocolNode p) :
    remKL D j ε K_max x y v =
      (∑ w : ProtocolNode p, (simTruncNode D j ε K_max x y v w).toReal *
        (accKLA D j ε K_max x 0 w + accKLB D j ε K_max y 0 w)) -
      (accKLA D j ε K_max x 0 v + accKLB D j ε K_max y 0 v) := by
  -- Strong induction on `v.remDepth`.
  suffices h : ∀ d : ℕ, ∀ v : ProtocolNode p, v.remDepth = d →
      remKL D j ε K_max x y v =
        (∑ w : ProtocolNode p, (simTruncNode D j ε K_max x y v w).toReal *
          (accKLA D j ε K_max x 0 w + accKLB D j ε K_max y 0 w)) -
        (accKLA D j ε K_max x 0 v + accKLB D j ε K_max y 0 v) from h v.remDepth v rfl
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro v hd
    cases hv : v.isLeaf with
    | true =>
      rw [remKL, simTruncNode]
      simp only [hv, ↓reduceDIte]
      rw [Finset.sum_eq_single v]
      · simp
      · intro w _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    | false =>
      have hltF : (stepChild v false).remDepth < d :=
        hd ▸ remDepth_stepChild_lt hv false
      have hltT : (stepChild v true).remDepth < d :=
        hd ▸ remDepth_stepChild_lt hv true
      have ihF := ih _ hltF (stepChild v false) rfl
      have ihT := ih _ hltT (stepChild v true) rfl
      rw [remKL, simTruncNode]
      simp only [hv, Bool.false_eq_true, ↓reduceDIte]
      have hstep_sum :
          klBits (stepBit D j ε K_max x y v) (refBit D v) =
            klBits (bitA D j ε K_max x v) (refBit D v) +
              klBits (bitB D j ε K_max y v) (refBit D v) := by
        unfold stepBit
        cases hb : v.isBobNode with
        | true =>
          simp only [↓reduceIte]
          have hA : bitA D j ε K_max x v = refBit D v := by
            unfold bitA; unfold isBobNode at hb
            cases h : subprotocol v <;> simp [h] at hb ⊢
          rw [hA, klBits_self, zero_add]
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hB : bitB D j ε K_max y v = refBit D v := by
            unfold bitB; unfold isBobNode at hb
            cases h : subprotocol v <;> simp [h] at hb ⊢
          rw [hB, klBits_self, add_zero]
      have haccF :
          accKLA D j ε K_max x 0 (stepChild v false) +
            accKLB D j ε K_max y 0 (stepChild v false) =
          (accKLA D j ε K_max x 0 v + accKLB D j ε K_max y 0 v) +
            klBits (stepBit D j ε K_max x y v) (refBit D v) := by
        rw [accKLA_stepChild, accKLB_stepChild, hstep_sum]; ring
      have haccT :
          accKLA D j ε K_max x 0 (stepChild v true) +
            accKLB D j ε K_max y 0 (stepChild v true) =
          (accKLA D j ε K_max x 0 v + accKLB D j ε K_max y 0 v) +
            klBits (stepBit D j ε K_max x y v) (refBit D v) := by
        rw [accKLA_stepChild, accKLB_stepChild, hstep_sum]; ring
      have hbind_sum :
          ∑ w : ProtocolNode p,
            (((stepBit D j ε K_max x y v).bind fun b =>
                if b then simTruncNode D j ε K_max x y (stepChild v true)
                else simTruncNode D j ε K_max x y (stepChild v false)) w).toReal *
              (accKLA D j ε K_max x 0 w + accKLB D j ε K_max y 0 w) =
          ((stepBit D j ε K_max x y v) false).toReal *
            (∑ w : ProtocolNode p, (simTruncNode D j ε K_max x y (stepChild v false) w).toReal *
              (accKLA D j ε K_max x 0 w + accKLB D j ε K_max y 0 w)) +
          ((stepBit D j ε K_max x y v) true).toReal *
            (∑ w : ProtocolNode p, (simTruncNode D j ε K_max x y (stepChild v true) w).toReal *
              (accKLA D j ε K_max x 0 w + accKLB D j ε K_max y 0 w)) := by
        have hpt : ∀ w : ProtocolNode p,
            (((stepBit D j ε K_max x y v).bind fun b =>
                if b then simTruncNode D j ε K_max x y (stepChild v true)
                else simTruncNode D j ε K_max x y (stepChild v false)) w).toReal =
            ((stepBit D j ε K_max x y v) false).toReal *
              (simTruncNode D j ε K_max x y (stepChild v false) w).toReal +
            ((stepBit D j ε K_max x y v) true).toReal *
              (simTruncNode D j ε K_max x y (stepChild v true) w).toReal := fun w => by
          rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
          simp only [↓reduceIte, Bool.false_eq_true, ENNReal.toReal_add
            (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))
            (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)),
            ENNReal.toReal_mul]
          ring
        simp_rw [hpt, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
      have hprob1 : ((stepBit D j ε K_max x y v) false).toReal +
          ((stepBit D j ε K_max x y v) true).toReal = 1 := by
        simpa [Fintype.sum_bool, add_comm] using PMF.sum_toReal (stepBit D j ε K_max x y v)
      rw [hbind_sum, ihF, ihT, haccF, haccT]
      have htr : ((stepBit D j ε K_max x y v) true).toReal =
          1 - ((stepBit D j ε K_max x y v) false).toReal := by linarith
      rw [htr]
      ring

theorem remKL_root_le {n : ℕ} {O : Type*} [Fintype X] [Fintype Y]
    {p : Protocol (Fin n → X) (Fin n → Y) O} (D : PMF ((Fin n → X) × (Fin n → Y)))
    (j : Fin n) (ε : ℝ) {K_max : ℝ} (hK : 0 ≤ K_max) (x : X) (y : Y) :
    remKL D j ε K_max x y (.root (p := p)) ≤ 2 * K_max := by
  rw [remKL_eq_sub_acc]
  simp only [accKLA, accKLB, add_zero, sub_zero]
  calc ∑ w : ProtocolNode p, (simTruncNode D j ε K_max x y .root w).toReal *
          (accKLA D j ε K_max x 0 w + accKLB D j ε K_max y 0 w)
      ≤ ∑ w : ProtocolNode p, (simTruncNode D j ε K_max x y .root w).toReal * (2 * K_max) :=
        Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left
          (by linarith [accKLA_le D j ε K_max x hK w, accKLB_le D j ε K_max y hK w])
          ENNReal.toReal_nonneg
    _ = (∑ w : ProtocolNode p, (simTruncNode D j ε K_max x y .root w).toReal) * (2 * K_max) :=
        (Finset.sum_mul _ _ _).symm
    _ = 2 * K_max := by rw [PMF.sum_toReal, one_mul]

end ProtocolNode

end ProtocolNodes

end Papers.arxiv_2411_03296

end
