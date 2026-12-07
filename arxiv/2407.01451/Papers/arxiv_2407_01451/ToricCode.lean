module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Penghua Chen, Bowen Yan, Shawn X. Cui,
   "Representing arbitrary ground states of the toric code by a restricted Boltzmann machine",
   arXiv:2407.01451 (v3), https://arxiv.org/abs/2407.01451v3, DOI:
   https://doi.org/10.1103/PhysRevB.111.045101. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup
import Mathlib.Tactic.Ring

/-!
# 2D Toric Code on a Periodic Square Lattice

This module formalizes Section 2 (Equations (1)–(4)) and Figure 1
of Penghua Chen, Bowen Yan, and Shawn X. Cui, *Representing arbitrary ground states of the toric
code by a restricted Boltzmann machine* (`arXiv:2407.01451v3`), using the canonical multi-qubit
carrier `QuantumInformation.QubitSpace`.

## Main declarations

- `TorusEdge`, `numQubits`, `edgeEquiv`, `SpinConfig`, `spinAt`, `spinAtC`: edges and spin-1/2
  configurations on an $L_x \times L_y$ periodic square lattice on a torus.
- `vertexEdge1`, `vertexEdge2`, `vertexEdge3`, `vertexEdge4`, `vertexEdges`, `faceEdge1`,
  `faceEdge2`, `faceEdge3`, `faceEdge4`, `faceEdges`: surrounding edges $s(v)$ and $s(f)$ in
  clockwise order starting from East (matching Figures 3, 9, and 10).
- `vertexOp`, `faceOp`, `toricHamiltonian`, `vertexProjector`, `faceProjector`: vertex and face
  stabilizer operators $A_v, B_f$, the toric code Hamiltonian $H = -\sum_v A_v - \sum_f B_f$,
  mutual commutativity $[A_v, B_f] = 0$, and the commuting ground-state projector construction.
- `logicalZh`, `logicalZv`, `logicalXv`, `logicalXh`, `groundBasis00`, `groundBasis01`,
  `groundBasis10`, `groundBasis11`: non-contractible loop logical operators and the four
  logical ground states on the torus.
-/

namespace Papers.arxiv_2407_01451

open QuantumInformation
open scoped BigOperators

public section

/-- An edge of the $L_x \times L_y$ periodic square lattice on a torus: `Sum.inl (x, y)` is the
horizontal edge from $(x, y)$ to $(x+1, y)$, and `Sum.inr (x, y)` is the vertical edge from
$(x, y)$ to $(x, y+1)$. -/
abbrev TorusEdge (Lx Ly : ℕ) : Type :=
  (Fin Lx × Fin Ly) ⊕ (Fin Lx × Fin Ly)

/-- Horizontal edge anchored at vertex $(x, y)$. -/
def horizEdge {Lx Ly : ℕ} (x : Fin Lx) (y : Fin Ly) : TorusEdge Lx Ly :=
  Sum.inl (x, y)

@[simp]
lemma horizEdge_def {Lx Ly : ℕ} (x : Fin Lx) (y : Fin Ly) :
    horizEdge x y = (Sum.inl (x, y) : TorusEdge Lx Ly) := by
  unfold horizEdge
  rfl

/-- Vertical edge anchored at vertex $(x, y)$. -/
def vertEdge {Lx Ly : ℕ} (x : Fin Lx) (y : Fin Ly) : TorusEdge Lx Ly :=
  Sum.inr (x, y)

@[simp]
lemma vertEdge_def {Lx Ly : ℕ} (x : Fin Lx) (y : Fin Ly) :
    vertEdge x y = (Sum.inr (x, y) : TorusEdge Lx Ly) := by
  unfold vertEdge
  rfl

/-- Total number of edge qubits $2 L_x L_y$ on the $L_x \times L_y$ torus lattice. -/
def numQubits (Lx Ly : ℕ) : ℕ :=
  Lx * Ly + Lx * Ly

lemma numQubits_def (Lx Ly : ℕ) : numQubits Lx Ly = Lx * Ly + Lx * Ly := by
  unfold numQubits
  rfl

/-- Canonical bijection between lattice edges and qubit indices `Fin (numQubits Lx Ly)`. -/
def edgeEquiv (Lx Ly : ℕ) : TorusEdge Lx Ly ≃ Fin (numQubits Lx Ly) :=
  (Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv

/-- A classical spin-1/2 configuration $S \in \{\mathrm{false}, \mathrm{true}\}^{|E|}$ on the
lattice edges (`false` encodes spin $+1$ and `true` encodes spin $-1$). -/
abbrev SpinConfig (Lx Ly : ℕ) : Type :=
  Fin (numQubits Lx Ly) → Bool

/-- Classical spin variable $\sigma_e^z \in \{+1, -1\} \subset \mathbb{R}$ at edge $e$. -/
def spinAt {Lx Ly : ℕ} (S : SpinConfig Lx Ly) (e : TorusEdge Lx Ly) : ℝ :=
  bitSpin (S (edgeEquiv Lx Ly e))

lemma spinAt_def {Lx Ly : ℕ} (S : SpinConfig Lx Ly) (e : TorusEdge Lx Ly) :
    spinAt S e = bitSpin (S (edgeEquiv Lx Ly e)) := by
  unfold spinAt
  rfl

/-- Complex-valued classical spin variable $\sigma_e^z \in \{+1, -1\} \subset \mathbb{C}$ at edge
$e$. -/
def spinAtC {Lx Ly : ℕ} (S : SpinConfig Lx Ly) (e : TorusEdge Lx Ly) : ℂ :=
  (spinAt S e : ℂ)

@[simp]
lemma spinAtC_def {Lx Ly : ℕ} (S : SpinConfig Lx Ly) (e : TorusEdge Lx Ly) :
    spinAtC S e = (spinAt S e : ℂ) := by
  unfold spinAtC
  rfl

lemma spinAt_mul_self {Lx Ly : ℕ} (S : SpinConfig Lx Ly) (e : TorusEdge Lx Ly) :
    spinAt S e * spinAt S e = 1 :=
  bitSpin_mul_self _

lemma spinAtC_mul_self {Lx Ly : ℕ} (S : SpinConfig Lx Ly) (e : TorusEdge Lx Ly) :
    spinAtC S e * spinAtC S e = 1 := by
  rw [spinAtC_def, ← Complex.ofReal_mul, spinAt_mul_self, Complex.ofReal_one]

lemma spinAt_ne_zero {Lx Ly : ℕ} (S : SpinConfig Lx Ly) (e : TorusEdge Lx Ly) :
    spinAt S e ≠ 0 :=
  bitSpin_ne_zero _

lemma spinAtC_ne_zero {Lx Ly : ℕ} (S : SpinConfig Lx Ly) (e : TorusEdge Lx Ly) :
    spinAtC S e ≠ 0 := by
  rw [spinAtC_def]
  exact Complex.ofReal_ne_zero.mpr (spinAt_ne_zero S e)

section LatticeGeometry

variable {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]

/-- First surrounding edge of vertex $v = (x, y)$ (East, matching $w_1$ in Figures 3 & 10). -/
def vertexEdge1 (v : Fin Lx × Fin Ly) : TorusEdge Lx Ly :=
  horizEdge v.1 v.2

omit [NeZero Lx] [NeZero Ly] in
@[simp]
lemma vertexEdge1_def (v : Fin Lx × Fin Ly) :
    vertexEdge1 v = horizEdge v.1 v.2 := by
  unfold vertexEdge1
  rfl

/-- Second surrounding edge of vertex $v = (x, y)$ (South, matching $w_2$ in Figures 3 & 10). -/
def vertexEdge2 (v : Fin Lx × Fin Ly) : TorusEdge Lx Ly :=
  vertEdge v.1 (v.2 - 1)

omit [NeZero Lx] in
@[simp]
lemma vertexEdge2_def (v : Fin Lx × Fin Ly) :
    vertexEdge2 v = vertEdge v.1 (v.2 - 1) := by
  unfold vertexEdge2
  rfl

/-- Third surrounding edge of vertex $v = (x, y)$ (West, matching $w_3$ in Figures 3 & 10). -/
def vertexEdge3 (v : Fin Lx × Fin Ly) : TorusEdge Lx Ly :=
  horizEdge (v.1 - 1) v.2

omit [NeZero Ly] in
@[simp]
lemma vertexEdge3_def (v : Fin Lx × Fin Ly) :
    vertexEdge3 v = horizEdge (v.1 - 1) v.2 := by
  unfold vertexEdge3
  rfl

/-- Fourth surrounding edge of vertex $v = (x, y)$ (North, matching $w_4$ in Figures 3 & 10). -/
def vertexEdge4 (v : Fin Lx × Fin Ly) : TorusEdge Lx Ly :=
  vertEdge v.1 v.2

omit [NeZero Lx] [NeZero Ly] in
@[simp]
lemma vertexEdge4_def (v : Fin Lx × Fin Ly) :
    vertexEdge4 v = vertEdge v.1 v.2 := by
  unfold vertexEdge4
  rfl

/-- The four edges $s(v)$ incident to vertex $v$, ordered clockwise starting from East. -/
def vertexEdgeList (v : Fin Lx × Fin Ly) : List (TorusEdge Lx Ly) :=
  [vertexEdge1 v, vertexEdge2 v, vertexEdge3 v, vertexEdge4 v]

/-- Finset $s(v)$ of edges incident to vertex $v$. -/
def vertexEdges (v : Fin Lx × Fin Ly) : Finset (TorusEdge Lx Ly) :=
  {vertexEdge1 v, vertexEdge2 v, vertexEdge3 v, vertexEdge4 v}

lemma vertexEdges_def (v : Fin Lx × Fin Ly) :
    vertexEdges v = {vertexEdge1 v, vertexEdge2 v, vertexEdge3 v, vertexEdge4 v} := by
  unfold vertexEdges
  rfl

lemma mem_vertexEdges_iff (v : Fin Lx × Fin Ly) (e : TorusEdge Lx Ly) :
    e ∈ vertexEdges v ↔
      e = vertexEdge1 v ∨ e = vertexEdge2 v ∨ e = vertexEdge3 v ∨ e = vertexEdge4 v := by
  rw [vertexEdges_def]
  simp

/-- First surrounding edge of face $f = (x, y)$ (East, matching $w_1$ in Figures 3 & 9). -/
def faceEdge1 (f : Fin Lx × Fin Ly) : TorusEdge Lx Ly :=
  vertEdge (f.1 + 1) f.2

omit [NeZero Ly] in
@[simp]
lemma faceEdge1_def (f : Fin Lx × Fin Ly) :
    faceEdge1 f = vertEdge (f.1 + 1) f.2 := by
  unfold faceEdge1
  rfl

/-- Second surrounding edge of face $f = (x, y)$ (South, matching $w_2$ in Figures 3 & 9). -/
def faceEdge2 (f : Fin Lx × Fin Ly) : TorusEdge Lx Ly :=
  horizEdge f.1 f.2

omit [NeZero Lx] [NeZero Ly] in
@[simp]
lemma faceEdge2_def (f : Fin Lx × Fin Ly) :
    faceEdge2 f = horizEdge f.1 f.2 := by
  unfold faceEdge2
  rfl

/-- Third surrounding edge of face $f = (x, y)$ (West, matching $w_3$ in Figures 3 & 9). -/
def faceEdge3 (f : Fin Lx × Fin Ly) : TorusEdge Lx Ly :=
  vertEdge f.1 f.2

omit [NeZero Lx] [NeZero Ly] in
@[simp]
lemma faceEdge3_def (f : Fin Lx × Fin Ly) :
    faceEdge3 f = vertEdge f.1 f.2 := by
  unfold faceEdge3
  rfl

/-- Fourth surrounding edge of face $f = (x, y)$ (North, matching $w_4$ in Figures 3 & 9). -/
def faceEdge4 (f : Fin Lx × Fin Ly) : TorusEdge Lx Ly :=
  horizEdge f.1 (f.2 + 1)

omit [NeZero Lx] in
@[simp]
lemma faceEdge4_def (f : Fin Lx × Fin Ly) :
    faceEdge4 f = horizEdge f.1 (f.2 + 1) := by
  unfold faceEdge4
  rfl

/-- The four edges $s(f)$ bordering face $f$, ordered clockwise starting from East. -/
def faceEdgeList (f : Fin Lx × Fin Ly) : List (TorusEdge Lx Ly) :=
  [faceEdge1 f, faceEdge2 f, faceEdge3 f, faceEdge4 f]

/-- Finset $s(f)$ of edges bordering face $f$. -/
def faceEdges (f : Fin Lx × Fin Ly) : Finset (TorusEdge Lx Ly) :=
  {faceEdge1 f, faceEdge2 f, faceEdge3 f, faceEdge4 f}

lemma faceEdges_def (f : Fin Lx × Fin Ly) :
    faceEdges f = {faceEdge1 f, faceEdge2 f, faceEdge3 f, faceEdge4 f} := by
  unfold faceEdges
  rfl

lemma mem_faceEdges_iff (f : Fin Lx × Fin Ly) (e : TorusEdge Lx Ly) :
    e ∈ faceEdges f ↔
      e = faceEdge1 f ∨ e = faceEdge2 f ∨ e = faceEdge3 f ∨ e = faceEdge4 f := by
  rw [faceEdges_def]
  simp

private lemma one_ne_zero_of_two_le {n : ℕ} [NeZero n] (hn : 2 ≤ n) : (1 : Fin n) ≠ 0 := by
  intro h
  have hval : (1 : Fin n).val = (0 : Fin n).val := congr_arg Fin.val h
  simp [Nat.mod_eq_of_lt (by omega : 1 < n)] at hval

private lemma add_one_ne_self {n : ℕ} [NeZero n] (hn : 2 ≤ n) (x : Fin n) : x + 1 ≠ x :=
  fun h ↦ one_ne_zero_of_two_le hn (add_left_cancel (h.trans (add_zero x).symm))

lemma vertexEdgeList_nodup (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) (v : Fin Lx × Fin Ly) :
    (vertexEdgeList v).Nodup := by
  have h1x : (1 : Fin Lx) ≠ 0 := one_ne_zero_of_two_le hLx
  have h1y : (1 : Fin Ly) ≠ 0 := one_ne_zero_of_two_le hLy
  simp only [vertexEdgeList, vertexEdge1, vertexEdge2, vertexEdge3, vertexEdge4,
    horizEdge, vertEdge, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    List.nodup_nil, and_true, reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq,
    false_or, not_false_eq_true, true_and]
  exact ⟨fun h ↦ h1x (sub_eq_self.mp h.symm), fun h ↦ h1y (sub_eq_self.mp h)⟩

lemma vertexEdges_card (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) (v : Fin Lx × Fin Ly) :
    (vertexEdges v).card = 4 := by
  have hnodup := vertexEdgeList_nodup hLx hLy v
  have heq : (vertexEdgeList v).toFinset = vertexEdges v := by
    ext e
    simp [vertexEdgeList, vertexEdges]
  rw [← heq, List.toFinset_card_of_nodup hnodup]
  rfl

lemma faceEdgeList_nodup (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) (f : Fin Lx × Fin Ly) :
    (faceEdgeList f).Nodup := by
  simp only [faceEdgeList, faceEdge1, faceEdge2, faceEdge3, faceEdge4,
    horizEdge, vertEdge, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    List.nodup_nil, and_true, reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq,
    false_or, not_false_eq_true, true_and]
  exact ⟨fun h ↦ add_one_ne_self hLx f.1 h, fun h ↦ add_one_ne_self hLy f.2 h.symm⟩

/-- Flipping the spins on all edges in a finset $E_0 \subseteq E$. -/
def flipEdges (E₀ : Finset (TorusEdge Lx Ly)) (S : SpinConfig Lx Ly) : SpinConfig Lx Ly :=
  fun i ↦ if (edgeEquiv Lx Ly).symm i ∈ E₀ then !S i else S i

omit [NeZero Lx] [NeZero Ly] in
lemma flipEdges_apply_idx (E₀ : Finset (TorusEdge Lx Ly)) (S : SpinConfig Lx Ly)
    (i : Fin (numQubits Lx Ly)) :
    flipEdges E₀ S i = if (edgeEquiv Lx Ly).symm i ∈ E₀ then !S i else S i := by
  unfold flipEdges
  rfl

omit [NeZero Lx] [NeZero Ly] in
@[simp]
lemma flipEdges_apply (E₀ : Finset (TorusEdge Lx Ly)) (S : SpinConfig Lx Ly)
    (e : TorusEdge Lx Ly) :
    flipEdges E₀ S (edgeEquiv Lx Ly e) =
      if e ∈ E₀ then !S (edgeEquiv Lx Ly e) else S (edgeEquiv Lx Ly e) := by
  simp [flipEdges]

omit [NeZero Lx] [NeZero Ly] in
lemma spinAt_flipEdges (E₀ : Finset (TorusEdge Lx Ly)) (S : SpinConfig Lx Ly)
    (e : TorusEdge Lx Ly) :
    spinAt (flipEdges E₀ S) e = if e ∈ E₀ then -spinAt S e else spinAt S e := by
  unfold spinAt
  rw [flipEdges_apply]
  split_ifs <;> simp

omit [NeZero Lx] [NeZero Ly] in
lemma spinAtC_flipEdges (E₀ : Finset (TorusEdge Lx Ly)) (S : SpinConfig Lx Ly)
    (e : TorusEdge Lx Ly) :
    spinAtC (flipEdges E₀ S) e = if e ∈ E₀ then -spinAtC S e else spinAtC S e := by
  simp only [spinAtC_def, spinAt_flipEdges]
  split_ifs <;> simp

omit [NeZero Lx] [NeZero Ly] in
@[simp]
lemma flipEdges_flipEdges (E₀ : Finset (TorusEdge Lx Ly)) (S : SpinConfig Lx Ly) :
    flipEdges E₀ (flipEdges E₀ S) = S := by
  ext i
  simp only [flipEdges]
  split_ifs <;> simp

omit [NeZero Lx] [NeZero Ly] in
lemma flipEdges_comm (E₁ E₂ : Finset (TorusEdge Lx Ly)) (S : SpinConfig Lx Ly) :
    flipEdges E₁ (flipEdges E₂ S) = flipEdges E₂ (flipEdges E₁ S) := by
  ext i
  simp only [flipEdges]
  split_ifs <;> rfl

/-- Configuration flip $h_v(S)$ induced by applying the vertex operator $A_v$ at vertex $v$. -/
def vertexFlip (v : Fin Lx × Fin Ly) (S : SpinConfig Lx Ly) : SpinConfig Lx Ly :=
  flipEdges (vertexEdges v) S

lemma vertexFlip_def (v : Fin Lx × Fin Ly) (S : SpinConfig Lx Ly) :
    vertexFlip v S = flipEdges (vertexEdges v) S := by
  unfold vertexFlip
  rfl

@[simp]
lemma vertexFlip_vertexFlip (v : Fin Lx × Fin Ly) (S : SpinConfig Lx Ly) :
    vertexFlip v (vertexFlip v S) = S :=
  flipEdges_flipEdges (vertexEdges v) S

lemma vertexFlip_comm (v₁ v₂ : Fin Lx × Fin Ly) (S : SpinConfig Lx Ly) :
    vertexFlip v₁ (vertexFlip v₂ S) = vertexFlip v₂ (vertexFlip v₁ S) :=
  flipEdges_comm (vertexEdges v₁) (vertexEdges v₂) S

/-- The vertex stabilizer operator $A_v = \prod_{e \in s(v)} \hat{\sigma}_e^x$ on
`QubitSpace (numQubits Lx Ly)`. -/
def vertexOp (v : Fin Lx × Fin Ly) :
    QubitSpace (numQubits Lx Ly) →ₗ[ℂ] QubitSpace (numQubits Lx Ly) where
  toFun ψ := WithLp.toLp 2 (fun S ↦ ψ.ofLp (vertexFlip v S))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
lemma vertexOp_apply (v : Fin Lx × Fin Ly) (ψ : QubitSpace (numQubits Lx Ly))
    (S : SpinConfig Lx Ly) :
    (vertexOp v ψ).ofLp S = ψ.ofLp (vertexFlip v S) := by
  unfold vertexOp
  rfl

lemma vertexOp_ket (v : Fin Lx × Fin Ly) (S : SpinConfig Lx Ly) :
    vertexOp v (ket S) = ket (vertexFlip v S) := by
  ext S'
  simp only [vertexOp_apply, ket_apply]
  by_cases h : vertexFlip v S' = S
  · have h' : S' = vertexFlip v S := by
      rw [← h, vertexFlip_vertexFlip]
    simp [h']
  · have h' : S' ≠ vertexFlip v S := by
      intro heq
      apply h
      rw [heq, vertexFlip_vertexFlip]
    simp [h, h']

/-- Classical face eigenvalue $\prod_{e \in s(f)} \sigma_e^z \in \{+1, -1\} \subset \mathbb{R}$. -/
def faceFlux (f : Fin Lx × Fin Ly) (S : SpinConfig Lx Ly) : ℝ :=
  spinAt S (faceEdge1 f) * spinAt S (faceEdge2 f) *
    spinAt S (faceEdge3 f) * spinAt S (faceEdge4 f)

lemma faceFlux_def (f : Fin Lx × Fin Ly) (S : SpinConfig Lx Ly) :
    faceFlux f S = spinAt S (faceEdge1 f) * spinAt S (faceEdge2 f) *
      spinAt S (faceEdge3 f) * spinAt S (faceEdge4 f) := by
  unfold faceFlux
  rfl

/-- Complex-valued face eigenvalue
$\prod_{e \in s(f)} \sigma_e^z \in \{+1, -1\} \subset \mathbb{C}$. -/
def faceFluxC (f : Fin Lx × Fin Ly) (S : SpinConfig Lx Ly) : ℂ :=
  (faceFlux f S : ℂ)

@[simp]
lemma faceFluxC_def (f : Fin Lx × Fin Ly) (S : SpinConfig Lx Ly) :
    faceFluxC f S = (faceFlux f S : ℂ) := by
  unfold faceFluxC
  rfl

lemma faceFlux_mul_self (f : Fin Lx × Fin Ly) (S : SpinConfig Lx Ly) :
    faceFlux f S * faceFlux f S = 1 := by
  unfold faceFlux
  calc
    spinAt S (faceEdge1 f) * spinAt S (faceEdge2 f) * spinAt S (faceEdge3 f) *
        spinAt S (faceEdge4 f) *
        (spinAt S (faceEdge1 f) * spinAt S (faceEdge2 f) * spinAt S (faceEdge3 f) *
          spinAt S (faceEdge4 f))
      = (spinAt S (faceEdge1 f) * spinAt S (faceEdge1 f)) *
        (spinAt S (faceEdge2 f) * spinAt S (faceEdge2 f)) *
        (spinAt S (faceEdge3 f) * spinAt S (faceEdge3 f)) *
        (spinAt S (faceEdge4 f) * spinAt S (faceEdge4 f)) := by ring
    _ = 1 := by simp [spinAt_mul_self]

lemma faceFluxC_mul_self (f : Fin Lx × Fin Ly) (S : SpinConfig Lx Ly) :
    faceFluxC f S * faceFluxC f S = 1 := by
  unfold faceFluxC
  rw [← Complex.ofReal_mul, faceFlux_mul_self, Complex.ofReal_one]

/-- The face stabilizer operator $B_f = \prod_{e \in s(f)} \hat{\sigma}_e^z$ on
`QubitSpace (numQubits Lx Ly)`. -/
def faceOp (f : Fin Lx × Fin Ly) :
    QubitSpace (numQubits Lx Ly) →ₗ[ℂ] QubitSpace (numQubits Lx Ly) :=
  diagBasisOp (faceFlux f)

@[simp]
lemma faceOp_apply (f : Fin Lx × Fin Ly) (ψ : QubitSpace (numQubits Lx Ly))
    (S : SpinConfig Lx Ly) :
    (faceOp f ψ).ofLp S = faceFluxC f S * ψ.ofLp S := by
  unfold faceOp faceFluxC
  rfl

lemma faceOp_ket (f : Fin Lx × Fin Ly) (S : SpinConfig Lx Ly) :
    faceOp f (ket S) = faceFluxC f S • ket S := by
  ext S'
  simp only [faceOp_apply, ket_apply, PiLp.smul_apply, smul_eq_mul]
  split_ifs with h
  · subst h; simp
  · simp

/-- $A_v^2 = I$ for every vertex $v$. -/
theorem vertexOp_comp_self (v : Fin Lx × Fin Ly) :
    vertexOp v ∘ₗ vertexOp v = LinearMap.id := by
  ext ψ S
  simp

/-- $B_f^2 = I$ for every face $f$. -/
theorem faceOp_comp_self (f : Fin Lx × Fin Ly) :
    faceOp f ∘ₗ faceOp f = LinearMap.id := by
  ext ψ S
  simp only [LinearMap.coe_comp, Function.comp_apply, faceOp_apply, LinearMap.id_coe, id_eq]
  rw [← mul_assoc, faceFluxC_mul_self, one_mul]

/-- $[A_v, A_{v'}] = 0$ for all vertices $v, v'$. -/
theorem vertexOp_comm (v₁ v₂ : Fin Lx × Fin Ly) :
    vertexOp v₁ ∘ₗ vertexOp v₂ = vertexOp v₂ ∘ₗ vertexOp v₁ := by
  ext ψ S
  simp [vertexFlip_comm]

/-- $[B_f, B_{f'}] = 0$ for all faces $f, f'$. -/
theorem faceOp_comm (f₁ f₂ : Fin Lx × Fin Ly) :
    faceOp f₁ ∘ₗ faceOp f₂ = faceOp f₂ ∘ₗ faceOp f₁ := by
  ext ψ S
  simp only [LinearMap.coe_comp, Function.comp_apply, faceOp_apply]
  ring

private lemma sign_prod_four_of_xor_false {a b c d : Bool}
    (h : ((a ^^ b) ^^ (c ^^ d)) = false) :
    (if a then (-1 : ℝ) else 1) * (if b then -1 else 1) *
      (if c then -1 else 1) * (if d then -1 else 1) = 1 := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp at h ⊢

private lemma faceFlux_flipEdges_eq (E₀ : Finset (TorusEdge Lx Ly)) (f : Fin Lx × Fin Ly)
    (S : SpinConfig Lx Ly) :
    faceFlux f (flipEdges E₀ S) =
      ((if decide (faceEdge1 f ∈ E₀) then (-1 : ℝ) else 1) *
       (if decide (faceEdge2 f ∈ E₀) then -1 else 1) *
       (if decide (faceEdge3 f ∈ E₀) then -1 else 1) *
       (if decide (faceEdge4 f ∈ E₀) then -1 else 1)) * faceFlux f S := by
  unfold faceFlux
  simp only [spinAt_flipEdges]
  by_cases h1 : faceEdge1 f ∈ E₀ <;> by_cases h2 : faceEdge2 f ∈ E₀ <;>
    by_cases h3 : faceEdge3 f ∈ E₀ <;> by_cases h4 : faceEdge4 f ∈ E₀ <;>
    simp only [h1, h2, h3, h4, ↓reduceIte, decide_true, decide_false, Bool.false_eq_true] <;> ring

private lemma vertex_face_overlap_even (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly)
    (v f : Fin Lx × Fin Ly) :
    ((decide (faceEdge1 f ∈ vertexEdges v) ^^ decide (faceEdge2 f ∈ vertexEdges v)) ^^
      (decide (faceEdge3 f ∈ vertexEdges v) ^^ decide (faceEdge4 f ∈ vertexEdges v))) = false := by
  have h1x : (1 : Fin Lx) ≠ 0 := one_ne_zero_of_two_le hLx
  have h1y : (1 : Fin Ly) ≠ 0 := one_ne_zero_of_two_le hLy
  simp only [faceEdge1, faceEdge2, faceEdge3, faceEdge4, vertexEdges,
    vertexEdge1, vertexEdge2, vertexEdge3, vertexEdge4, horizEdge, vertEdge,
    Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq,
    Prod.mk.injEq, false_or, or_false]
  by_cases hx1 : f.1 + 1 = v.1
  · have hx0 : f.1 ≠ v.1 := fun h ↦ add_one_ne_self hLx f.1 (hx1.trans h.symm)
    by_cases hy1 : f.2 + 1 = v.2
    · have hy0 : f.2 ≠ v.2 := fun h ↦ add_one_ne_self hLy f.2 (hy1.trans h.symm)
      simp [hx1, hx0, hy1, hy0, eq_sub_iff_add_eq]
    · by_cases hy0 : f.2 = v.2
      · simp [hx1, hx0, hy0, eq_sub_iff_add_eq, h1y]
      · simp [hx1, hx0, hy1, hy0, eq_sub_iff_add_eq]
  · by_cases hx0 : f.1 = v.1
    · by_cases hy1 : f.2 + 1 = v.2
      · have hy0 : f.2 ≠ v.2 := fun h ↦ add_one_ne_self hLy f.2 (hy1.trans h.symm)
        simp [hx0, hy1, hy0, eq_sub_iff_add_eq, h1x]
      · by_cases hy0 : f.2 = v.2
        · simp [hx0, hy0, eq_sub_iff_add_eq, h1x, h1y]
        · simp [hx0, hy1, hy0, eq_sub_iff_add_eq, h1x]
    · simp [hx1, hx0, eq_sub_iff_add_eq]

/-- Flipping the four edges around any vertex $v$ preserves the face flux of every face $f$
because $s(v)$ and $s(f)$ share either $0$ or $2$ edges. -/
theorem faceFlux_vertexFlip (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly)
    (v f : Fin Lx × Fin Ly) (S : SpinConfig Lx Ly) :
    faceFlux f (vertexFlip v S) = faceFlux f S := by
  unfold vertexFlip
  rw [faceFlux_flipEdges_eq, sign_prod_four_of_xor_false (vertex_face_overlap_even hLx hLy v f),
    one_mul]

/-- $[A_v, B_f] = 0$ for all vertices $v$ and faces $f$ (Section 2). -/
theorem vertexOp_faceOp_comm (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) (v f : Fin Lx × Fin Ly) :
    vertexOp v ∘ₗ faceOp f = faceOp f ∘ₗ vertexOp v := by
  ext ψ S
  simp only [LinearMap.coe_comp, Function.comp_apply, vertexOp_apply, faceOp_apply, faceFluxC]
  rw [faceFlux_vertexFlip hLx hLy]

end LatticeGeometry

section LogicalOperators

variable (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]

/-- The 2D toric code Hamiltonian $H = -\sum_{v \in V} A_v - \sum_{f \in F} B_f$
(Equation (1)). -/
def toricHamiltonian :
    QubitSpace (numQubits Lx Ly) →ₗ[ℂ] QubitSpace (numQubits Lx Ly) :=
  -(∑ v : Fin Lx × Fin Ly, vertexOp v) - (∑ f : Fin Lx × Fin Ly, faceOp f)

lemma toricHamiltonian_def :
    toricHamiltonian Lx Ly =
      -(∑ v : Fin Lx × Fin Ly, vertexOp v) - (∑ f : Fin Lx × Fin Ly, faceOp f) := by
  unfold toricHamiltonian
  rfl

/-- Vertex stabilizer projector $\frac{1 + A_v}{2}$ (Equation (4)). -/
noncomputable def vertexProjector (v : Fin Lx × Fin Ly) :
    QubitSpace (numQubits Lx Ly) →ₗ[ℂ] QubitSpace (numQubits Lx Ly) :=
  ((1 / 2 : ℂ)) • (LinearMap.id + vertexOp v)

lemma vertexProjector_def (v : Fin Lx × Fin Ly) :
    vertexProjector Lx Ly v = ((1 / 2 : ℂ)) • (LinearMap.id + vertexOp v) := by
  unfold vertexProjector
  rfl

/-- Face stabilizer projector $\frac{1 + B_f}{2}$ (Equation (4)). -/
noncomputable def faceProjector (f : Fin Lx × Fin Ly) :
    QubitSpace (numQubits Lx Ly) →ₗ[ℂ] QubitSpace (numQubits Lx Ly) :=
  ((1 / 2 : ℂ)) • (LinearMap.id + faceOp f)

lemma faceProjector_def (f : Fin Lx × Fin Ly) :
    faceProjector Lx Ly f = ((1 / 2 : ℂ)) • (LinearMap.id + faceOp f) := by
  unfold faceProjector
  rfl

theorem vertexProjector_idempotent (v : Fin Lx × Fin Ly) :
    vertexProjector Lx Ly v ∘ₗ vertexProjector Lx Ly v = vertexProjector Lx Ly v := by
  ext ψ S
  have hvv : vertexOp v (vertexOp v ψ) = ψ :=
    LinearMap.congr_fun (vertexOp_comp_self v) ψ
  simp only [vertexProjector, LinearMap.coe_comp, Function.comp_apply, LinearMap.smul_apply,
    LinearMap.add_apply, LinearMap.id_coe, id_eq, map_add, map_smul, hvv, PiLp.smul_apply,
    PiLp.add_apply, smul_eq_mul]
  ring

theorem faceProjector_idempotent (f : Fin Lx × Fin Ly) :
    faceProjector Lx Ly f ∘ₗ faceProjector Lx Ly f = faceProjector Lx Ly f := by
  ext ψ S
  have hff : faceOp f (faceOp f ψ) = ψ :=
    LinearMap.congr_fun (faceOp_comp_self f) ψ
  simp only [faceProjector, LinearMap.coe_comp, Function.comp_apply, LinearMap.smul_apply,
    LinearMap.add_apply, LinearMap.id_coe, id_eq, map_add, map_smul, hff, PiLp.smul_apply,
    PiLp.add_apply, smul_eq_mul]
  ring

theorem vertexOp_vertexProjector (v : Fin Lx × Fin Ly) :
    vertexOp v ∘ₗ vertexProjector Lx Ly v = vertexProjector Lx Ly v := by
  ext ψ S
  have hvv : vertexOp v (vertexOp v ψ) = ψ :=
    LinearMap.congr_fun (vertexOp_comp_self v) ψ
  simp only [vertexProjector, LinearMap.coe_comp, Function.comp_apply, LinearMap.smul_apply,
    LinearMap.add_apply, LinearMap.id_coe, id_eq, map_add, map_smul, hvv, PiLp.smul_apply,
    PiLp.add_apply, smul_eq_mul]
  ring

theorem faceOp_faceProjector (f : Fin Lx × Fin Ly) :
    faceOp f ∘ₗ faceProjector Lx Ly f = faceProjector Lx Ly f := by
  ext ψ S
  have hff : faceOp f (faceOp f ψ) = ψ :=
    LinearMap.congr_fun (faceOp_comp_self f) ψ
  simp only [faceProjector, LinearMap.coe_comp, Function.comp_apply, LinearMap.smul_apply,
    LinearMap.add_apply, LinearMap.id_coe, id_eq, map_add, map_smul, hff, PiLp.smul_apply,
    PiLp.add_apply, smul_eq_mul]
  ring

/-- A state $\psi$ is in the toric code ground-state space iff $A_v \psi = \psi$ for all $v \in V$
and $B_f \psi = \psi$ for all $f \in F$ (Section 2 and Equations (11)–(12)). -/
def IsToricGroundState (ψ : QubitSpace (numQubits Lx Ly)) : Prop :=
  (∀ v : Fin Lx × Fin Ly, vertexOp v ψ = ψ) ∧ (∀ f : Fin Lx × Fin Ly, faceOp f ψ = ψ)

lemma isToricGroundState_iff {ψ : QubitSpace (numQubits Lx Ly)} :
    IsToricGroundState Lx Ly ψ ↔
      (∀ v : Fin Lx × Fin Ly, vertexOp v ψ = ψ) ∧ (∀ f : Fin Lx × Fin Ly, faceOp f ψ = ψ) := by
  unfold IsToricGroundState
  rfl

/-- Every stabilizer ground state is an eigenstate of the toric code Hamiltonian with energy
$-(|V| + |F|) = -2 L_x L_y$. -/
theorem toricHamiltonian_eq_of_isToricGroundState {ψ : QubitSpace (numQubits Lx Ly)}
    (hψ : IsToricGroundState Lx Ly ψ) :
    toricHamiltonian Lx Ly ψ = -((numQubits Lx Ly : ℂ)) • ψ := by
  ext S
  have hv : ((∑ v : Fin Lx × Fin Ly, vertexOp v) ψ).ofLp S = ((Lx * Ly : ℕ) : ℂ) * ψ.ofLp S := by
    simp [hψ.1]
  have hf : ((∑ f : Fin Lx × Fin Ly, faceOp f) ψ).ofLp S = ((Lx * Ly : ℕ) : ℂ) * ψ.ofLp S := by
    simp [hψ.2]
  simp only [toricHamiltonian, LinearMap.sub_apply, LinearMap.neg_apply, PiLp.sub_apply,
    PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
  rw [hv, hf]
  simp only [numQubits, Nat.cast_add, Nat.cast_mul]
  ring

/-- Horizontal loop $E_h$ of horizontal edges along row $y = 0$ (Figure 1). -/
def loopEh : Finset (TorusEdge Lx Ly) :=
  Finset.univ.image (fun x : Fin Lx ↦ horizEdge x 0)

omit [NeZero Lx] in
lemma loopEh_def : loopEh Lx Ly = Finset.univ.image (fun x : Fin Lx ↦ horizEdge x 0) := by
  unfold loopEh
  rfl

/-- Vertical loop $E_v$ of vertical edges along column $x = -1$ (Figure 1). -/
def loopEv : Finset (TorusEdge Lx Ly) :=
  Finset.univ.image (fun y : Fin Ly ↦ vertEdge (-1) y)

omit [NeZero Ly] in
lemma loopEv_def : loopEv Lx Ly = Finset.univ.image (fun y : Fin Ly ↦ vertEdge (-1) y) := by
  unfold loopEv
  rfl

/-- Vertical dual loop of horizontal edges crossed by $X_v$ (Figure 1 and Figure 20). -/
def dualLoopXv : Finset (TorusEdge Lx Ly) :=
  Finset.univ.image (fun y : Fin Ly ↦ horizEdge 0 y)

omit [NeZero Ly] in
lemma dualLoopXv_def :
    dualLoopXv Lx Ly = Finset.univ.image (fun y : Fin Ly ↦ horizEdge 0 y) := by
  unfold dualLoopXv
  rfl

/-- Horizontal dual loop of vertical edges crossed by $X_h$ (Figure 1 and Figure 20). -/
def dualLoopXh : Finset (TorusEdge Lx Ly) :=
  Finset.univ.image (fun x : Fin Lx ↦ vertEdge x 0)

omit [NeZero Lx] in
lemma dualLoopXh_def :
    dualLoopXh Lx Ly = Finset.univ.image (fun x : Fin Lx ↦ vertEdge x 0) := by
  unfold dualLoopXh
  rfl

/-- Logical $Z_h = \prod_{e \in E_h} \hat{\sigma}_e^z$ operator along $E_h$. -/
def logicalZh :
    QubitSpace (numQubits Lx Ly) →ₗ[ℂ] QubitSpace (numQubits Lx Ly) :=
  diagBasisOp (fun S ↦ ∏ e ∈ loopEh Lx Ly, spinAt S e)

/-- Logical $Z_v = \prod_{e \in E_v} \hat{\sigma}_e^z$ operator along $E_v$. -/
def logicalZv :
    QubitSpace (numQubits Lx Ly) →ₗ[ℂ] QubitSpace (numQubits Lx Ly) :=
  diagBasisOp (fun S ↦ ∏ e ∈ loopEv Lx Ly, spinAt S e)

/-- Logical $X_v = \prod_{e \in \tilde{E}_v} \hat{\sigma}_e^x$ operator along the vertical dashed
loop (Figure 1). -/
def logicalXv :
    QubitSpace (numQubits Lx Ly) →ₗ[ℂ] QubitSpace (numQubits Lx Ly) where
  toFun ψ := WithLp.toLp 2 (fun S ↦ ψ.ofLp (flipEdges (dualLoopXv Lx Ly) S))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Logical $X_h = \prod_{e \in \tilde{E}_h} \hat{\sigma}_e^x$ operator along the horizontal dashed
loop (Figure 1). -/
def logicalXh :
    QubitSpace (numQubits Lx Ly) →ₗ[ℂ] QubitSpace (numQubits Lx Ly) where
  toFun ψ := WithLp.toLp 2 (fun S ↦ ψ.ofLp (flipEdges (dualLoopXh Lx Ly) S))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [NeZero Lx] in
@[simp]
lemma logicalZh_apply (ψ : QubitSpace (numQubits Lx Ly)) (S : SpinConfig Lx Ly) :
    (logicalZh Lx Ly ψ).ofLp S = ((∏ e ∈ loopEh Lx Ly, spinAt S e : ℝ) : ℂ) * ψ.ofLp S := by
  unfold logicalZh
  rfl

omit [NeZero Ly] in
@[simp]
lemma logicalZv_apply (ψ : QubitSpace (numQubits Lx Ly)) (S : SpinConfig Lx Ly) :
    (logicalZv Lx Ly ψ).ofLp S = ((∏ e ∈ loopEv Lx Ly, spinAt S e : ℝ) : ℂ) * ψ.ofLp S := by
  unfold logicalZv
  rfl

omit [NeZero Ly] in
@[simp]
lemma logicalXv_apply (ψ : QubitSpace (numQubits Lx Ly)) (S : SpinConfig Lx Ly) :
    (logicalXv Lx Ly ψ).ofLp S = ψ.ofLp (flipEdges (dualLoopXv Lx Ly) S) := by
  unfold logicalXv
  rfl

omit [NeZero Lx] in
@[simp]
lemma logicalXh_apply (ψ : QubitSpace (numQubits Lx Ly)) (S : SpinConfig Lx Ly) :
    (logicalXh Lx Ly ψ).ofLp S = ψ.ofLp (flipEdges (dualLoopXh Lx Ly) S) := by
  unfold logicalXh
  rfl

/-- Representative reference configuration $S_1$ with all qubits in $|-1\rangle$ (Figure 20). -/
def configS1 : SpinConfig Lx Ly :=
  fun _ ↦ true

omit [NeZero Lx] [NeZero Ly] in
@[simp]
lemma configS1_apply (i : Fin (numQubits Lx Ly)) :
    configS1 Lx Ly i = true := by
  unfold configS1
  rfl

/-- Representative configuration $S_2 = X_v S_1$ (Figure 20). -/
def configS2 : SpinConfig Lx Ly :=
  flipEdges (dualLoopXv Lx Ly) (configS1 Lx Ly)

omit [NeZero Ly] in
lemma configS2_def : configS2 Lx Ly = flipEdges (dualLoopXv Lx Ly) (configS1 Lx Ly) := by
  unfold configS2
  rfl

/-- Representative configuration $S_3 = X_h S_1$ (Figure 20). -/
def configS3 : SpinConfig Lx Ly :=
  flipEdges (dualLoopXh Lx Ly) (configS1 Lx Ly)

omit [NeZero Lx] in
lemma configS3_def : configS3 Lx Ly = flipEdges (dualLoopXh Lx Ly) (configS1 Lx Ly) := by
  unfold configS3
  rfl

/-- Representative configuration $S_4 = X_h X_v S_1$ (Figure 20). -/
def configS4 : SpinConfig Lx Ly :=
  flipEdges (dualLoopXh Lx Ly) (configS2 Lx Ly)

lemma configS4_def : configS4 Lx Ly = flipEdges (dualLoopXh Lx Ly) (configS2 Lx Ly) := by
  unfold configS4
  rfl

/-- Simultaneous action of vertex flips at all vertices in a finset $U \subseteq V$, defined
explicitly by the parity of incident vertices in $U$. -/
def flipVertices (U : Finset (Fin Lx × Fin Ly)) (S : SpinConfig Lx Ly) : SpinConfig Lx Ly :=
  fun i ↦
    if Odd (U.filter (fun v ↦ (edgeEquiv Lx Ly).symm i ∈ vertexEdges v)).card then !S i else S i

lemma flipVertices_apply (U : Finset (Fin Lx × Fin Ly)) (S : SpinConfig Lx Ly)
    (i : Fin (numQubits Lx Ly)) :
    flipVertices Lx Ly U S i =
      if Odd (U.filter (fun v ↦ (edgeEquiv Lx Ly).symm i ∈ vertexEdges v)).card then !S i
      else S i := by
  unfold flipVertices
  rfl

@[simp]
lemma flipVertices_empty (S : SpinConfig Lx Ly) :
    flipVertices Lx Ly (∅ : Finset (Fin Lx × Fin Ly)) S = S := by
  ext i
  simp [flipVertices]

private lemma not_ite_bool (P : Prop) [Decidable P] (b : Bool) :
    (!(if P then !b else b)) = if P then b else !b := by
  split_ifs <;> simp

lemma vertexFlip_flipVertices (v : Fin Lx × Fin Ly) (U : Finset (Fin Lx × Fin Ly))
    (S : SpinConfig Lx Ly) :
    vertexFlip v (flipVertices Lx Ly U S) =
      flipVertices Lx Ly (if v ∈ U then U.erase v else insert v U) S := by
  ext i
  simp only [vertexFlip, flipEdges, flipVertices]
  by_cases hv : v ∈ U
  · simp only [hv, ↓reduceIte]
    have hsplit : U = insert v (U.erase v) := (Finset.insert_erase hv).symm
    have hnotmem : v ∉ U.erase v := Finset.notMem_erase v U
    by_cases hi : (edgeEquiv Lx Ly).symm i ∈ vertexEdges v
    · have hcard : (U.filter (fun u ↦ (edgeEquiv Lx Ly).symm i ∈ vertexEdges u)).card =
          ((U.erase v).filter (fun u ↦ (edgeEquiv Lx Ly).symm i ∈ vertexEdges u)).card + 1 := by
        conv_lhs => rw [hsplit]
        rw [Finset.filter_insert]
        simp only [hi, ↓reduceIte]
        rw [Finset.card_insert_of_notMem]
        simp [hnotmem]
      simp only [hi, ↓reduceIte, not_ite_bool, hcard]
      by_cases hodd :
          Odd ((U.erase v).filter (fun u ↦ (edgeEquiv Lx Ly).symm i ∈ vertexEdges u)).card
      · have hneven : ¬Odd (((U.erase v).filter
            (fun u ↦ (edgeEquiv Lx Ly).symm i ∈ vertexEdges u)).card + 1) := by
          rw [Nat.odd_add_one]; exact not_not.mpr hodd
        simp [hodd, hneven]
      · have hodd' : Odd (((U.erase v).filter
            (fun u ↦ (edgeEquiv Lx Ly).symm i ∈ vertexEdges u)).card + 1) := by
          rw [Nat.odd_add_one]; exact hodd
        simp [hodd, hodd']
    · have hcard : (U.filter (fun u ↦ (edgeEquiv Lx Ly).symm i ∈ vertexEdges u)).card =
          ((U.erase v).filter (fun u ↦ (edgeEquiv Lx Ly).symm i ∈ vertexEdges u)).card := by
        conv_lhs => rw [hsplit]
        rw [Finset.filter_insert]
        simp [hi]
      simp only [hi, ↓reduceIte, hcard]
  · simp only [hv, ↓reduceIte]
    by_cases hi : (edgeEquiv Lx Ly).symm i ∈ vertexEdges v
    · have hcard : ((insert v U).filter (fun u ↦ (edgeEquiv Lx Ly).symm i ∈ vertexEdges u)).card =
          (U.filter (fun u ↦ (edgeEquiv Lx Ly).symm i ∈ vertexEdges u)).card + 1 := by
        rw [Finset.filter_insert]
        simp only [hi, ↓reduceIte]
        rw [Finset.card_insert_of_notMem]
        simp [hv]
      simp only [hi, ↓reduceIte, not_ite_bool, hcard]
      by_cases hodd : Odd (U.filter (fun u ↦ (edgeEquiv Lx Ly).symm i ∈ vertexEdges u)).card
      · have hneven : ¬Odd ((U.filter
            (fun u ↦ (edgeEquiv Lx Ly).symm i ∈ vertexEdges u)).card + 1) := by
          rw [Nat.odd_add_one]; exact not_not.mpr hodd
        simp [hodd, hneven]
      · have hodd' : Odd ((U.filter
            (fun u ↦ (edgeEquiv Lx Ly).symm i ∈ vertexEdges u)).card + 1) := by
          rw [Nat.odd_add_one]; exact hodd
        simp [hodd, hodd']
    · have hcard : ((insert v U).filter (fun u ↦ (edgeEquiv Lx Ly).symm i ∈ vertexEdges u)).card =
          (U.filter (fun u ↦ (edgeEquiv Lx Ly).symm i ∈ vertexEdges u)).card := by
        rw [Finset.filter_insert]
        simp [hi]
      simp only [hi, ↓reduceIte, hcard]

lemma flipVertices_insert {v : Fin Lx × Fin Ly} {U : Finset (Fin Lx × Fin Ly)} (hv : v ∉ U)
    (S : SpinConfig Lx Ly) :
    flipVertices Lx Ly (insert v U) S = vertexFlip v (flipVertices Lx Ly U S) := by
  rw [vertexFlip_flipVertices]
  simp [hv]

/-- Equal-weight orbit state over all vertex-flip orbits of a seed configuration $S_0$,
implementing the ground-state projection $\prod_v (1 + A_v) |S_0\rangle$. -/
noncomputable def orbitGroundState (S₀ : SpinConfig Lx Ly) :
    QubitSpace (numQubits Lx Ly) :=
  WithLp.toLp 2 (fun S ↦
    if ∃ U : Finset (Fin Lx × Fin Ly), flipVertices Lx Ly U S₀ = S then (1 : ℂ) else 0)

lemma orbitGroundState_apply (S₀ S : SpinConfig Lx Ly) :
    (orbitGroundState Lx Ly S₀).ofLp S =
      if ∃ U : Finset (Fin Lx × Fin Ly), flipVertices Lx Ly U S₀ = S then (1 : ℂ) else 0 := by
  unfold orbitGroundState
  rfl

@[simp]
lemma orbitGroundState_apply_seed (S₀ : SpinConfig Lx Ly) :
    (orbitGroundState Lx Ly S₀).ofLp S₀ = 1 := by
  unfold orbitGroundState
  have hex : ∃ U : Finset (Fin Lx × Fin Ly), flipVertices Lx Ly U S₀ = S₀ :=
    ⟨∅, flipVertices_empty Lx Ly S₀⟩
  simp [hex]

lemma orbitGroundState_ne_zero (S₀ : SpinConfig Lx Ly) :
    orbitGroundState Lx Ly S₀ ≠ 0 := by
  intro h
  have hval := congr_arg (fun ψ : QubitSpace (numQubits Lx Ly) ↦ ψ.ofLp S₀) h
  simp at hval

/-- For every seed configuration $S_0$, `orbitGroundState S₀` is invariant under every vertex
operator $A_v$. -/
theorem vertexOp_orbitGroundState (S₀ : SpinConfig Lx Ly) (v : Fin Lx × Fin Ly) :
    vertexOp v (orbitGroundState Lx Ly S₀) = orbitGroundState Lx Ly S₀ := by
  ext S
  simp only [vertexOp_apply, orbitGroundState]
  have hiff : (∃ U : Finset (Fin Lx × Fin Ly), flipVertices Lx Ly U S₀ = vertexFlip v S) ↔
      (∃ U : Finset (Fin Lx × Fin Ly), flipVertices Lx Ly U S₀ = S) := by
    constructor
    · rintro ⟨U, hU⟩
      refine ⟨if v ∈ U then U.erase v else insert v U, ?_⟩
      rw [← vertexFlip_flipVertices, hU, vertexFlip_vertexFlip]
    · rintro ⟨U, hU⟩
      refine ⟨if v ∈ U then U.erase v else insert v U, ?_⟩
      rw [← vertexFlip_flipVertices, hU]
  by_cases h : ∃ U : Finset (Fin Lx × Fin Ly), flipVertices Lx Ly U S₀ = S
  · have h' : ∃ U : Finset (Fin Lx × Fin Ly), flipVertices Lx Ly U S₀ = vertexFlip v S := hiff.mpr h
    simp [h, h']
  · have h' : ¬∃ U : Finset (Fin Lx × Fin Ly), flipVertices Lx Ly U S₀ = vertexFlip v S :=
      fun h'' ↦ h (hiff.mp h'')
    simp [h, h']

/-- If the seed configuration $S_0$ is flux-free ($B_f S_0 = +1$ for all $f$), then
`orbitGroundState S₀` satisfies $B_f |\psi\rangle = |\psi\rangle$ for all $f$ and is therefore a
toric code ground state. -/
theorem orbitGroundState_isToricGroundState (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly)
    {S₀ : SpinConfig Lx Ly} (hflux : ∀ f : Fin Lx × Fin Ly, faceFlux f S₀ = 1) :
    IsToricGroundState Lx Ly (orbitGroundState Lx Ly S₀) := by
  refine ⟨vertexOp_orbitGroundState Lx Ly S₀, fun f ↦ ?_⟩
  ext S
  simp only [faceOp_apply, orbitGroundState]
  by_cases h : ∃ U : Finset (Fin Lx × Fin Ly), flipVertices Lx Ly U S₀ = S
  · simp only [h, ↓reduceIte, mul_one]
    rcases h with ⟨U, rfl⟩
    have hfold : ∀ (W : Finset (Fin Lx × Fin Ly)), faceFlux f (flipVertices Lx Ly W S₀) = 1 := by
      intro W
      induction W using Finset.induction_on with
      | empty => simpa using hflux f
      | @insert u W' hu ih =>
        rw [flipVertices_insert Lx Ly hu, faceFlux_vertexFlip hLx hLy, ih]
    simp [faceFluxC, hfold U]
  · simp [h]

/-- The four canonical logical ground-state basis vectors $|00\rangle, |01\rangle, |10\rangle,
|11\rangle$ (Section 2 and Figure 20). -/
noncomputable def groundBasis00 :
    QubitSpace (numQubits Lx Ly) :=
  orbitGroundState Lx Ly (configS1 Lx Ly)

lemma groundBasis00_def :
    groundBasis00 Lx Ly = orbitGroundState Lx Ly (configS1 Lx Ly) := by
  unfold groundBasis00
  rfl

/-- Canonical logical ground-state basis vector $|01\rangle$ (orbit of $S_2$). -/
noncomputable def groundBasis01 :
    QubitSpace (numQubits Lx Ly) :=
  orbitGroundState Lx Ly (configS2 Lx Ly)

lemma groundBasis01_def :
    groundBasis01 Lx Ly = orbitGroundState Lx Ly (configS2 Lx Ly) := by
  unfold groundBasis01
  rfl

/-- Canonical logical ground-state basis vector $|10\rangle$ (orbit of $S_3$). -/
noncomputable def groundBasis10 :
    QubitSpace (numQubits Lx Ly) :=
  orbitGroundState Lx Ly (configS3 Lx Ly)

lemma groundBasis10_def :
    groundBasis10 Lx Ly = orbitGroundState Lx Ly (configS3 Lx Ly) := by
  unfold groundBasis10
  rfl

/-- Canonical logical ground-state basis vector $|11\rangle$ (orbit of $S_4$). -/
noncomputable def groundBasis11 :
    QubitSpace (numQubits Lx Ly) :=
  orbitGroundState Lx Ly (configS4 Lx Ly)

lemma groundBasis11_def :
    groundBasis11 Lx Ly = orbitGroundState Lx Ly (configS4 Lx Ly) := by
  unfold groundBasis11
  rfl

private lemma configS1_flux_free (f : Fin Lx × Fin Ly) :
    faceFlux f (configS1 Lx Ly) = 1 := by
  simp [faceFlux, spinAt, configS1]

private lemma flipEdges_flux_free {E₀ : Finset (TorusEdge Lx Ly)} {S : SpinConfig Lx Ly}
    (hS : ∀ f, faceFlux f S = 1)
    (heven : ∀ f, (if decide (faceEdge1 f ∈ E₀) then (-1 : ℝ) else 1) *
      (if decide (faceEdge2 f ∈ E₀) then -1 else 1) *
      (if decide (faceEdge3 f ∈ E₀) then -1 else 1) *
      (if decide (faceEdge4 f ∈ E₀) then -1 else 1) = 1)
    (f : Fin Lx × Fin Ly) :
    faceFlux f (flipEdges E₀ S) = 1 := by
  rw [faceFlux_flipEdges_eq, heven f, hS f, mul_one]

private lemma dualLoopXv_even_face (f : Fin Lx × Fin Ly) :
    (if decide (faceEdge1 f ∈ dualLoopXv Lx Ly) then (-1 : ℝ) else 1) *
      (if decide (faceEdge2 f ∈ dualLoopXv Lx Ly) then -1 else 1) *
      (if decide (faceEdge3 f ∈ dualLoopXv Lx Ly) then -1 else 1) *
      (if decide (faceEdge4 f ∈ dualLoopXv Lx Ly) then -1 else 1) = 1 := by
  simp only [faceEdge1, faceEdge2, faceEdge3, faceEdge4, dualLoopXv, horizEdge, vertEdge,
    Finset.mem_image, Finset.mem_univ, true_and, reduceCtorEq, exists_false, decide_false,
    Sum.inl.injEq, Prod.mk.injEq, exists_eq_right, decide_eq_true_eq]
  split_ifs <;> ring

private lemma dualLoopXh_even_face (f : Fin Lx × Fin Ly) :
    (if decide (faceEdge1 f ∈ dualLoopXh Lx Ly) then (-1 : ℝ) else 1) *
      (if decide (faceEdge2 f ∈ dualLoopXh Lx Ly) then -1 else 1) *
      (if decide (faceEdge3 f ∈ dualLoopXh Lx Ly) then -1 else 1) *
      (if decide (faceEdge4 f ∈ dualLoopXh Lx Ly) then -1 else 1) = 1 := by
  simp only [faceEdge1, faceEdge2, faceEdge3, faceEdge4, dualLoopXh, horizEdge, vertEdge,
    Finset.mem_image, Finset.mem_univ, true_and, reduceCtorEq, exists_false, decide_false,
    Sum.inr.injEq, Prod.mk.injEq, exists_eq_left, decide_eq_true_eq]
  split_ifs <;> ring

theorem groundBasis00_isToricGroundState (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) :
    IsToricGroundState Lx Ly (groundBasis00 Lx Ly) :=
  orbitGroundState_isToricGroundState Lx Ly hLx hLy (configS1_flux_free Lx Ly)

theorem groundBasis01_isToricGroundState (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) :
    IsToricGroundState Lx Ly (groundBasis01 Lx Ly) :=
  orbitGroundState_isToricGroundState Lx Ly hLx hLy
    (flipEdges_flux_free Lx Ly (configS1_flux_free Lx Ly) (dualLoopXv_even_face Lx Ly))

theorem groundBasis10_isToricGroundState (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) :
    IsToricGroundState Lx Ly (groundBasis10 Lx Ly) :=
  orbitGroundState_isToricGroundState Lx Ly hLx hLy
    (flipEdges_flux_free Lx Ly (configS1_flux_free Lx Ly) (dualLoopXh_even_face Lx Ly))

theorem groundBasis11_isToricGroundState (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) :
    IsToricGroundState Lx Ly (groundBasis11 Lx Ly) :=
  orbitGroundState_isToricGroundState Lx Ly hLx hLy
    (flipEdges_flux_free Lx Ly
      (flipEdges_flux_free Lx Ly (configS1_flux_free Lx Ly) (dualLoopXv_even_face Lx Ly))
      (dualLoopXh_even_face Lx Ly))

theorem groundBasis00_ne_zero : groundBasis00 Lx Ly ≠ 0 :=
  orbitGroundState_ne_zero Lx Ly (configS1 Lx Ly)

theorem groundBasis01_ne_zero : groundBasis01 Lx Ly ≠ 0 :=
  orbitGroundState_ne_zero Lx Ly (configS2 Lx Ly)

theorem groundBasis10_ne_zero : groundBasis10 Lx Ly ≠ 0 :=
  orbitGroundState_ne_zero Lx Ly (configS3 Lx Ly)

theorem groundBasis11_ne_zero : groundBasis11 Lx Ly ≠ 0 :=
  orbitGroundState_ne_zero Lx Ly (configS4 Lx Ly)

end LogicalOperators

end

end Papers.arxiv_2407_01451
