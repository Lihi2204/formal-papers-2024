module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pei Yuan, Shengyu Zhang, "Full
   Characterization of the Depth Overhead for Quantum Circuit Compilation with Arbitrary Qubit
   Connectivity Constraint", arXiv:2402.02403, https://arxiv.org/abs/2402.02403, DOI:
   https://doi.org/10.22331/q-2025-05-28-1757. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_02403.Circuit
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import Mathlib.Data.List.Perm.Basic

/-!
# SWAP Equivalence, Depth Overhead `doh(G, C)` / `doh(G)`, and Equation (21)

This module formalizes SWAP equivalence `C' ~ C`, depth overhead `doh(G, C)` and `doh(G)`
(Eqs. `eq:do`, (2)–(3), and Appendix A of arXiv:2402.02403):

* `SwapEquiv`: SWAP-routing equivalence tracking logical non-SWAP gates under the accumulated
  qubit permutation and matching SWAP permutations across circuits. Proved to imply exact unitary
  equivalence `SwapEquiv.matrix_eq` and `SwapEquiv.eval_eq` in `Cslib.Quantum.Circuit`, and to
  satisfy Equation (21) (`minCompliantDepth_swapCircuit_eq_routingDist`).
* `minCompliantDepth`, `depthOverheadCircuit` (`doh(G, C)`), and `depthOverhead` (`doh(G)`).
* `StrictSwapEquiv` and `strictSwapEquiv_eq21_counterexample`: literal gate-preserving SWAP
  insertion (Appendix A, line 641) with a compiling counterexample on `P₄` demonstrating why
  Equation (21) requires SWAP-tracking semantics for SWAP circuits.
-/

public section

namespace Papers.arxiv_2402_02403

open SimpleGraph Finset

namespace LayeredCircuit

variable {n : ℕ}

/-! ### SWAP Equivalence (`SwapEquiv`) -/

/-- Pull back the non-SWAP gates of a compiled circuit segment `C'` to logical coordinates,
tracking the qubit permutation starting at `σ₀`. Returns `(logicalNonSwapGates, σ_end)`. -/
def extractNonSwap : Equiv.Perm (Fin n) → LayeredCircuit n → List (GateOp n) × Equiv.Perm (Fin n)
  | σ, [] => ([], σ)
  | σ, L :: C =>
    let rest := extractNonSwap (L.swapPerm * σ) C
    (L.nonSwapGates.map (GateOp.mapWires σ⁻¹) ++ rest.1, rest.2)

/-- Extracting non-SWAP gates from the empty circuit returns `[]`. -/
@[simp]
theorem extractNonSwap_nil_fst (σ : Equiv.Perm (Fin n)) :
    (extractNonSwap σ ([] : LayeredCircuit n)).1 = [] := by rfl

/-- Extracting non-SWAP gates from `L :: C`. -/
@[simp]
theorem extractNonSwap_cons_fst (σ : Equiv.Perm (Fin n)) (L : Layer n) (C : LayeredCircuit n) :
    (extractNonSwap σ (L :: C)).1 =
      L.nonSwapGates.map (GateOp.mapWires σ⁻¹) ++ (extractNonSwap (L.swapPerm * σ) C).1 := by rfl

/-- Extracting non-SWAP gates distributes over circuit concatenation. -/
theorem extractNonSwap_append (σ : Equiv.Perm (Fin n)) (C₁ C₂ : LayeredCircuit n) :
    (extractNonSwap σ (C₁ ++ C₂)).1 =
      (extractNonSwap σ C₁).1 ++ (extractNonSwap (swapPerm C₁ * σ) C₂).1 := by
  induction C₁ generalizing σ with
  | nil => simp [extractNonSwap]
  | cons L C ih =>
    simp only [List.cons_append, extractNonSwap, ih, swapPerm_cons, mul_assoc, List.append_assoc]

/-- Pure SWAP circuits have no extracted non-SWAP gates. -/
theorem extractNonSwap_of_isSwapCircuit {C : LayeredCircuit n} (hsw : IsSwapCircuit C)
    (σ : Equiv.Perm (Fin n)) :
    (extractNonSwap σ C).1 = [] := by
  induction C generalizing σ with
  | nil => rfl
  | cons L C ih =>
    obtain ⟨hL, hC⟩ := isSwapCircuit_cons.mp hsw
    have hLns : L.nonSwapGates = [] := (Layer.nonSwapGates_eq_nil_iff L).mpr hL
    simp [extractNonSwap, hLns, ih hC]

private theorem isSwapCircuit_of_extractNonSwap_nil {C : LayeredCircuit n}
    {σ : Equiv.Perm (Fin n)} (h : (extractNonSwap σ C).1 = []) :
    IsSwapCircuit C := by
  induction C generalizing σ with
  | nil => exact isSwapCircuit_nil
  | cons L C ih =>
    simp only [extractNonSwap, List.append_eq_nil_iff, List.map_eq_nil_iff] at h
    exact isSwapCircuit_cons.mpr ⟨(Layer.nonSwapGates_eq_nil_iff L).mp h.1, ih h.2⟩

private theorem listMatrix_mapWires_mul_permUnitary (σ : Equiv.Perm (Fin n))
    (gs : List (GateOp n)) :
    Layer.listMatrix (gs.map (GateOp.mapWires σ)) * permUnitary σ =
      permUnitary σ * Layer.listMatrix gs := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    simp only [List.map_cons, Layer.listMatrix_cons]
    calc Layer.listMatrix (gs.map (GateOp.mapWires σ)) * (g.mapWires σ).matrix * permUnitary σ
        = Layer.listMatrix (gs.map (GateOp.mapWires σ)) *
            ((g.mapWires σ).matrix * permUnitary σ) := by rw [mul_assoc]
      _ = Layer.listMatrix (gs.map (GateOp.mapWires σ)) *
            (permUnitary σ * g.matrix) := by rw [GateOp.mapWires_matrix_mul_permUnitary]
      _ = (Layer.listMatrix (gs.map (GateOp.mapWires σ)) * permUnitary σ) * g.matrix := by
          rw [mul_assoc]
      _ = (permUnitary σ * Layer.listMatrix gs) * g.matrix := by rw [ih]
      _ = permUnitary σ * (Layer.listMatrix gs * g.matrix) := by rw [mul_assoc]

/-- Fundamental unitary identity for `extractNonSwap`: executing `C'` from qubit layout `σ` equals
executing the extracted logical non-SWAP gates followed by the final SWAP layout `swapPerm C' * σ`.
-/
theorem matrix_mul_permUnitary_eq_extractNonSwap (σ : Equiv.Perm (Fin n)) (C' : LayeredCircuit n) :
    matrix C' * permUnitary σ =
      permUnitary (swapPerm C' * σ) * Layer.listMatrix (extractNonSwap σ C').1 := by
  induction C' generalizing σ with
  | nil => simp [extractNonSwap]
  | cons L C ih =>
    simp only [matrix_cons, extractNonSwap, swapPerm_cons]
    have hmap :
        L.nonSwapGates = (L.nonSwapGates.map (GateOp.mapWires σ⁻¹)).map (GateOp.mapWires σ) := by
      rw [List.map_map]
      have hcomp : GateOp.mapWires σ ∘ GateOp.mapWires σ⁻¹ = id := by
        funext g
        simp [Function.comp_apply, ← GateOp.mapWires_mul]
      simp [hcomp]
    have hstep : L.matrix * permUnitary σ =
        permUnitary (L.swapPerm * σ) *
          Layer.listMatrix (L.nonSwapGates.map (GateOp.mapWires σ⁻¹)) := by
      rw [L.matrix_eq_permUnitary_mul_nonSwap, mul_assoc]
      conv_lhs => rw [hmap]
      rw [listMatrix_mapWires_mul_permUnitary, ← mul_assoc, ← permUnitary_mul]
    rw [mul_assoc, hstep, ← mul_assoc, ih (L.swapPerm * σ), mul_assoc,
      Layer.listMatrix_append, mul_assoc]

/-- A compiled circuit segment `C'` simulates a single logical layer `L` from incoming qubit layout
`σ_in` to outgoing layout `σ_out`: its extracted logical non-SWAP gates form a permutation of
`L.nonSwapGates` and its accumulated SWAP permutation satisfies
`swapPerm C' * σ_in = σ_out * L.swapPerm`. -/
def CompiledLayerSim (σ_in σ_out : Equiv.Perm (Fin n)) (C' : LayeredCircuit n)
    (L : Layer n) : Prop :=
  (extractNonSwap σ_in C').1.Perm L.nonSwapGates ∧
    swapPerm C' * σ_in = σ_out * L.swapPerm

/-- Constructor for `CompiledLayerSim`. -/
theorem CompiledLayerSim.mk {σ_in σ_out : Equiv.Perm (Fin n)} {C' : LayeredCircuit n}
    {L : Layer n} (hperm : (extractNonSwap σ_in C').1.Perm L.nonSwapGates)
    (hsp : swapPerm C' * σ_in = σ_out * L.swapPerm) :
    CompiledLayerSim σ_in σ_out C' L :=
  ⟨hperm, hsp⟩

/-- Elimination/characterization of `CompiledLayerSim`. -/
theorem CompiledLayerSim.iff {σ_in σ_out : Equiv.Perm (Fin n)} {C' : LayeredCircuit n}
    {L : Layer n} :
    CompiledLayerSim σ_in σ_out C' L ↔
      (extractNonSwap σ_in C').1.Perm L.nonSwapGates ∧ swapPerm C' * σ_in = σ_out * L.swapPerm := by
  rfl

/-- `CompiledLayerSim` preserves exact unitary semantics up to input/output qubit layout. -/
theorem CompiledLayerSim.matrix_eq {σ_in σ_out : Equiv.Perm (Fin n)} {C' : LayeredCircuit n}
    {L : Layer n} (h : CompiledLayerSim σ_in σ_out C' L) :
    matrix C' * permUnitary σ_in = permUnitary σ_out * L.matrix := by
  have hpw_nonSwap : L.nonSwapGates.Pairwise fun g₁ g₂ ↦ Disjoint g₁.wires g₂.wires :=
    L.nonSwapGates_pairwise_disjoint
  rw [matrix_mul_permUnitary_eq_extractNonSwap, h.2, permUnitary_mul,
    L.matrix_eq_permUnitary_mul_nonSwap, mul_assoc,
    Layer.listMatrix_eq_of_perm
      (h.1.symm.pairwise_iff (fun {_ _} hd ↦ hd.symm) |>.mp hpw_nonSwap) h.1]

/-- Multi-layer SWAP-routing simulation from incoming layout `σ_in` to outgoing layout `σ_out`. -/
def SwapSim :
    Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → LayeredCircuit n → LayeredCircuit n → Prop
  | σ_in, σ_out, C', [] => IsSwapCircuit C' ∧ swapPerm C' * σ_in = σ_out
  | σ_in, σ_out, C', L :: Ls =>
    ∃ C₁' C₂' σ_mid, C' = C₁' ++ C₂' ∧
      CompiledLayerSim σ_in σ_mid C₁' L ∧ SwapSim σ_mid σ_out C₂' Ls

/-- **SWAP equivalence** `C' ~ C` (Sections 1–2 and Appendix A of arXiv:2402.02403): `C'` is
obtained from `C` by inserting SWAP gates and tracking qubit permutations, restoring qubits to
their logical positions at the end. -/
def SwapEquiv (C' C : LayeredCircuit n) : Prop :=
  SwapSim 1 1 C' C

/-- Characterization of `SwapSim` on the empty target circuit. -/
theorem SwapSim.nil_iff {σ_in σ_out : Equiv.Perm (Fin n)} {C' : LayeredCircuit n} :
    SwapSim σ_in σ_out C' [] ↔ IsSwapCircuit C' ∧ swapPerm C' * σ_in = σ_out := by
  rfl

/-- Characterization of `SwapSim` on a non-empty target circuit `L :: Ls`. -/
theorem SwapSim.cons_iff {σ_in σ_out : Equiv.Perm (Fin n)} {C' : LayeredCircuit n}
    {L : Layer n} {Ls : LayeredCircuit n} :
    SwapSim σ_in σ_out C' (L :: Ls) ↔
      ∃ C₁' C₂' σ_mid, C' = C₁' ++ C₂' ∧
        CompiledLayerSim σ_in σ_mid C₁' L ∧ SwapSim σ_mid σ_out C₂' Ls := by
  rfl

/-- Characterization of `SwapEquiv` as `SwapSim 1 1`. -/
theorem SwapEquiv.iff_swapSim {C' C : LayeredCircuit n} :
    SwapEquiv C' C ↔ SwapSim 1 1 C' C := by
  rfl

/-- `SwapSim` preserves exact unitary semantics up to input/output qubit layout. -/
theorem SwapSim.matrix_eq {σ_in σ_out : Equiv.Perm (Fin n)} {C' C : LayeredCircuit n}
    (h : SwapSim σ_in σ_out C' C) :
    matrix C' * permUnitary σ_in = permUnitary σ_out * matrix C := by
  induction C generalizing σ_in σ_out C' with
  | nil =>
    rcases h with ⟨hsw, hsp⟩
    rw [matrix_of_isSwapCircuit hsw, ← permUnitary_mul, hsp, matrix_nil, mul_one]
  | cons L Ls ih =>
    rcases h with ⟨C₁', C₂', σ_mid, rfl, hL, hLs⟩
    rw [matrix_append, matrix_cons, mul_assoc, hL.matrix_eq, ← mul_assoc, ih hLs, mul_assoc]

/-- **Unitary equivalence**: `SwapEquiv C' C` implies `C'` and `C` realize the exact same unitary
matrix on `Fin n → Bool`. -/
theorem SwapEquiv.matrix_eq {C' C : LayeredCircuit n} (h : SwapEquiv C' C) :
    matrix C' = matrix C := by
  have hm := SwapSim.matrix_eq h
  simpa using hm

/-- `SwapEquiv C' C` implies identical action `C'.eval = C.eval` on `Cslib.Quantum.Qubits n`. -/
theorem SwapEquiv.eval_eq {C' C : LayeredCircuit n} (h : SwapEquiv C' C) :
    eval C' = eval C := by
  rw [eval_eq_unitaryEquiv, eval_eq_unitaryEquiv, h.matrix_eq]

/-- `SwapEquiv` is reflexive. -/
theorem SwapEquiv.refl (C : LayeredCircuit n) : SwapEquiv C C := by
  induction C with
  | nil => exact ⟨isSwapCircuit_nil, by simp⟩
  | cons L Ls ih =>
    refine ⟨[L], Ls, 1, rfl, ?_, ih⟩
    refine ⟨?_, by simp⟩
    have hmap : GateOp.mapWires (1 : Equiv.Perm (Fin n)) = id := funext GateOp.mapWires_one
    simp [extractNonSwap, hmap]

/-- `SwapSim` concatenates cleanly across appended circuits. -/
theorem SwapSim.append {σ₀ σ₁ σ₂ : Equiv.Perm (Fin n)} {C₁' C₂' C₁ C₂ : LayeredCircuit n}
    (h₁ : SwapSim σ₀ σ₁ C₁' C₁) (h₂ : SwapSim σ₁ σ₂ C₂' C₂) :
    SwapSim σ₀ σ₂ (C₁' ++ C₂') (C₁ ++ C₂) := by
  induction C₁ generalizing σ₀ C₁' with
  | nil =>
    rcases h₁ with ⟨hsw₁, hsp₁⟩
    cases C₂ with
    | nil =>
      rcases h₂ with ⟨hsw₂, hsp₂⟩
      exact ⟨isSwapCircuit_append.mpr ⟨hsw₁, hsw₂⟩,
        by rw [swapPerm_append, mul_assoc, hsp₁, hsp₂]⟩
    | cons L Ls =>
      rcases h₂ with ⟨A, B, σ_mid, rfl, hA, hB⟩
      refine ⟨C₁' ++ A, B, σ_mid, by simp [List.append_assoc], ?_, hB⟩
      refine ⟨?_, ?_⟩
      · rw [extractNonSwap_append, extractNonSwap_of_isSwapCircuit hsw₁, List.nil_append, hsp₁]
        exact hA.1
      · rw [swapPerm_append, mul_assoc, hsp₁]
        exact hA.2
  | cons L Ls ih =>
    rcases h₁ with ⟨A, B, σ_mid, rfl, hA, hB⟩
    exact ⟨A, B ++ C₂', σ_mid, by simp [List.append_assoc], hA, ih hB⟩

/-- `SwapEquiv` is closed under circuit concatenation. -/
theorem SwapEquiv.append {C₁' C₂' C₁ C₂ : LayeredCircuit n}
    (h₁ : SwapEquiv C₁' C₁) (h₂ : SwapEquiv C₂' C₂) :
    SwapEquiv (C₁' ++ C₂') (C₁ ++ C₂) :=
  SwapSim.append h₁ h₂

/-- Exact characterization of `SwapEquiv` on SWAP circuits (used in Theorem 6 and Eq. (21)):
for any SWAP circuit `C`, `SwapEquiv C' C` holds iff `C'` is a SWAP circuit realizing the same
permutation as `C`. -/
theorem SwapEquiv.swapCircuit_iff {C' C : LayeredCircuit n} (hC : IsSwapCircuit C) :
    SwapEquiv C' C ↔ IsSwapCircuit C' ∧ swapPerm C' = swapPerm C := by
  have hgen : ∀ (σ_in σ_out : Equiv.Perm (Fin n)) (C' C : LayeredCircuit n),
      IsSwapCircuit C →
      (SwapSim σ_in σ_out C' C ↔ IsSwapCircuit C' ∧ swapPerm C' * σ_in = σ_out * swapPerm C) := by
    intro σ_in σ_out C' C hswC
    induction C generalizing σ_in σ_out C' with
    | nil => simp [SwapSim]
    | cons L Ls ih =>
      obtain ⟨hL, hLs⟩ := isSwapCircuit_cons.mp hswC
      have hLns : L.nonSwapGates = [] := (Layer.nonSwapGates_eq_nil_iff L).mpr hL
      constructor
      · rintro ⟨C₁', C₂', σ_mid, rfl, ⟨hperm₁, hsp₁⟩, hsim₂⟩
        rw [hLns, List.perm_nil] at hperm₁
        have hsw₁ : IsSwapCircuit C₁' := isSwapCircuit_of_extractNonSwap_nil hperm₁
        obtain ⟨hsw₂, hsp₂⟩ := (ih σ_mid σ_out C₂' hLs).mp hsim₂
        refine ⟨isSwapCircuit_append.mpr ⟨hsw₁, hsw₂⟩, ?_⟩
        rw [swapPerm_append, mul_assoc, hsp₁, ← mul_assoc, hsp₂, swapPerm_cons, mul_assoc]
      · rintro ⟨hsw', hsp'⟩
        refine ⟨C', [], σ_out * swapPerm Ls, by simp, ?_, ?_⟩
        · refine ⟨?_, ?_⟩
          · rw [extractNonSwap_of_isSwapCircuit hsw', hLns]
          · rw [hsp', swapPerm_cons, mul_assoc]
        · exact (ih (σ_out * swapPerm Ls) σ_out [] hLs).mpr
            ⟨isSwapCircuit_nil, by simp⟩
  simpa [SwapEquiv] using hgen 1 1 C' C hC

/-- A compiled single-layer simulation with `σ_in = σ_out = 1` lifts to `SwapEquiv C' [L]`. -/
theorem SwapEquiv.of_compiledLayerSim {C' : LayeredCircuit n} {L : Layer n}
    (h : CompiledLayerSim 1 1 C' L) :
    SwapEquiv C' [L] :=
  ⟨C', [], 1, by simp, h, ⟨isSwapCircuit_nil, by simp⟩⟩

/-! ### Depth Overhead `doh(G, C)` and `doh(G)` (Eqs. `eq:do`, (2), (3), (21)) -/

/-- The minimum depth of a `G`-compliant circuit `C'` with `SwapEquiv C' C`. -/
noncomputable def minCompliantDepth {n : ℕ} (G : SimpleGraph (Fin n)) (C : LayeredCircuit n) : ℕ :=
  sInf {d : ℕ | ∃ C' : LayeredCircuit n, depth C' = d ∧ IsCompliant G C' ∧ SwapEquiv C' C}

/-- The depth overhead `doh(G, C) = min_{C' ~ C} d(C') / d(C)` of compiling circuit `C` on
constraint graph `G` (Eq. (2) of arXiv:2402.02403). -/
noncomputable def depthOverheadCircuit {n : ℕ} (G : SimpleGraph (Fin n))
    (C : LayeredCircuit n) : ℝ :=
  (minCompliantDepth G C : ℝ) / (depth C : ℝ)

/-- Ratio formula for `depthOverheadCircuit G C`. -/
theorem depthOverheadCircuit_eq {n : ℕ} (G : SimpleGraph (Fin n)) (C : LayeredCircuit n) :
    depthOverheadCircuit G C = (minCompliantDepth G C : ℝ) / (depth C : ℝ) := by rfl

/-- The depth overhead `doh(G) = sup_{d(C) > 0} doh(G, C)` of constraint graph `G`
(Eq. `eq:do` / Eq. (3) of arXiv:2402.02403). -/
noncomputable def depthOverhead {n : ℕ} (G : SimpleGraph (Fin n)) : ℝ :=
  sSup {r : ℝ | ∃ C : LayeredCircuit n, 0 < depth C ∧ r = depthOverheadCircuit G C}

/-- Upper bound on `depthOverhead G` from a uniform upper bound on all positive-depth circuits. -/
theorem depthOverhead_le_of_forall {n : ℕ} {G : SimpleGraph (Fin n)} {B : ℝ}
    (h : ∀ C : LayeredCircuit n, 0 < depth C → depthOverheadCircuit G C ≤ B) :
    depthOverhead G ≤ B := by
  refine csSup_le ⟨depthOverheadCircuit G [Layer.empty n], [Layer.empty n], by simp, rfl⟩ ?_
  rintro r ⟨C, hpos, rfl⟩
  exact h C hpos

/-- Lower bound on `depthOverhead G` from a witness circuit `C` and any uniform upper bound `B`. -/
theorem le_depthOverhead_of_circuit {n : ℕ} {G : SimpleGraph (Fin n)} {C : LayeredCircuit n}
    (hpos : 0 < depth C) {B : ℝ}
    (hB : ∀ C' : LayeredCircuit n, 0 < depth C' → depthOverheadCircuit G C' ≤ B) :
    depthOverheadCircuit G C ≤ depthOverhead G := by
  refine le_csSup ⟨B, ?_⟩ ⟨C, hpos, rfl⟩
  rintro r ⟨C', hpos', rfl⟩
  exact hB C' hpos'

/-- Any `G`-compliant circuit `C'` with `SwapEquiv C' C` upper-bounds `minCompliantDepth G C`. -/
theorem minCompliantDepth_le {G : SimpleGraph (Fin n)} {C' C : LayeredCircuit n}
    (hcp : IsCompliant G C') (heq : SwapEquiv C' C) :
    minCompliantDepth G C ≤ depth C' :=
  Nat.sInf_le ⟨C', rfl, hcp, heq⟩

/-- Whenever some `G`-compliant compilation of `C` exists, a minimum-depth one attains
`minCompliantDepth G C`. -/
theorem exists_compliant_eq_minCompliantDepth {G : SimpleGraph (Fin n)} {C : LayeredCircuit n}
    (h : ∃ C' : LayeredCircuit n, IsCompliant G C' ∧ SwapEquiv C' C) :
    ∃ C' : LayeredCircuit n,
      depth C' = minCompliantDepth G C ∧ IsCompliant G C' ∧ SwapEquiv C' C := by
  rcases h with ⟨C', hcp, heq⟩
  have hne :
      {d : ℕ | ∃ C' : LayeredCircuit n,
        depth C' = d ∧ IsCompliant G C' ∧ SwapEquiv C' C}.Nonempty :=
    ⟨depth C', C', rfl, hcp, heq⟩
  exact Nat.sInf_mem hne

/-- **Equation (21)** (`eq:npc-reduction`): for any `G` and any SWAP circuit `C` realizing `π`,
`min { d(C') : C' ~ C ∧ C' is G-compliant } = rt(G, π)`. -/
theorem minCompliantDepth_swapCircuit_eq_routingDist {G : SimpleGraph (Fin n)}
    {C : LayeredCircuit n} (hsw : IsSwapCircuit C) :
    minCompliantDepth G C = routingDist G (swapPerm C) := by
  by_cases hreal : ∃ p : RoutingProtocol G, RoutingProtocol.perm p = swapPerm C
  · apply le_antisymm
    · obtain ⟨p, hlen, hp⟩ := exists_protocol_eq_routingDist hreal
      have heq : SwapEquiv (ofRoutingProtocol p) C :=
        (SwapEquiv.swapCircuit_iff hsw).mpr
          ⟨isSwapCircuit_ofRoutingProtocol p, by rw [swapPerm_ofRoutingProtocol, hp]⟩
      calc minCompliantDepth G C
          ≤ depth (ofRoutingProtocol p) :=
            minCompliantDepth_le (isCompliant_ofRoutingProtocol p) heq
        _ = routingDist G (swapPerm C) := by rw [depth_ofRoutingProtocol, hlen]
    · obtain ⟨p, hp⟩ := hreal
      have hex : ∃ C' : LayeredCircuit n, IsCompliant G C' ∧ SwapEquiv C' C :=
        ⟨ofRoutingProtocol p, isCompliant_ofRoutingProtocol p,
          (SwapEquiv.swapCircuit_iff hsw).mpr
            ⟨isSwapCircuit_ofRoutingProtocol p, by rw [swapPerm_ofRoutingProtocol, hp]⟩⟩
      obtain ⟨C', hd, hcp, heq⟩ := exists_compliant_eq_minCompliantDepth hex
      obtain ⟨hsw', hsp'⟩ := (SwapEquiv.swapCircuit_iff hsw).mp heq
      calc routingDist G (swapPerm C)
          ≤ (toRoutingProtocol C' hsw' hcp).length :=
            routingDist_le_of_protocol _ (by rw [perm_toRoutingProtocol, hsp'])
        _ = minCompliantDepth G C := by rw [length_toRoutingProtocol, hd]
  · rw [routingDist_eq_zero_of_not_realizable hreal]
    have hempty :
        {d : ℕ | ∃ C' : LayeredCircuit n,
          depth C' = d ∧ IsCompliant G C' ∧ SwapEquiv C' C} = ∅ := by
      ext d
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro C' _ hcp heq
      obtain ⟨hsw', hsp'⟩ := (SwapEquiv.swapCircuit_iff hsw).mp heq
      exact hreal ⟨toRoutingProtocol C' hsw' hcp, by rw [perm_toRoutingProtocol, hsp']⟩
    rw [minCompliantDepth, hempty, Nat.sInf_empty]

/-! ### Formalization Note: Literal Gate-Preserving Insertion (Appendix A, line 641) -/

/-- Literal gate-preserving SWAP insertion for one layer (Appendix A, line 641 of arXiv:2402.02403):
every gate of `C` (including any SWAP gate of `C`) must be matched verbatim on `σ`-permuted wires,
where `σ` tracks only the *inserted* SWAP gates. -/
inductive StrictLayerSim :
    Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → LayeredCircuit n → List (GateOp n) → Prop
  | swap_prefix (σ σ' : Equiv.Perm (Fin n)) (S : Layer n) (hS : S.IsSwapLayer)
      (C' : LayeredCircuit n) (gs : List (GateOp n)) :
      StrictLayerSim (S.swapPerm * σ) σ' C' gs →
      StrictLayerSim σ σ' (S :: C') gs
  | exec_layer (σ σ' : Equiv.Perm (Fin n)) (L' : Layer n) (C' : LayeredCircuit n)
      (gs₁ gs₂ : List (GateOp n)) :
      (L'.gates.map (GateOp.mapWires σ⁻¹)).Perm gs₁ →
      StrictLayerSim σ σ' C' gs₂ →
      StrictLayerSim σ σ' (L' :: C') (gs₁ ++ gs₂)
  | done (σ : Equiv.Perm (Fin n)) :
      StrictLayerSim σ σ [] []

/-- Multi-layer literal gate-preserving SWAP insertion (`C' = P(π)† ∏ L_i'`). -/
def StrictSwapSim :
    Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → LayeredCircuit n → LayeredCircuit n → Prop
  | σ_in, σ_out, C', [] => IsSwapCircuit C' ∧ swapPerm C' * σ_in = σ_out
  | σ_in, σ_out, C', L :: Ls =>
    ∃ C₁' C₂' σ_mid gs, C' = C₁' ++ C₂' ∧ gs.Perm L.gates ∧
      StrictLayerSim σ_in σ_mid C₁' gs ∧ StrictSwapSim σ_mid σ_out C₂' Ls

/-- Literal gate-preserving SWAP insertion `C' ~_strict C` (Appendix A, line 641). -/
def StrictSwapEquiv (C' C : LayeredCircuit n) : Prop :=
  StrictSwapSim 1 1 C' C

private theorem strictLayerSim_depth_ge_one {σ_in σ_out : Equiv.Perm (Fin n)}
    {C' : LayeredCircuit n} {gs : List (GateOp n)}
    (hsim : StrictLayerSim σ_in σ_out C' gs) (hne : gs ≠ []) :
    1 ≤ depth C' := by
  cases hsim with
  | done => exact absurd rfl hne
  | swap_prefix _ _ _ _ _ _ _ => simp
  | exec_layer _ _ _ _ _ _ _ _ => simp

private theorem strictLayerSim_depth_ge_one_of_ne {σ_in σ_out : Equiv.Perm (Fin n)}
    {C' : LayeredCircuit n} {gs : List (GateOp n)}
    (hsim : StrictLayerSim σ_in σ_out C' gs) (hσ : σ_in ≠ σ_out) :
    1 ≤ depth C' := by
  cases hsim with
  | done => exact absurd rfl hσ
  | swap_prefix _ _ _ _ _ _ _ => simp
  | exec_layer _ _ _ _ _ _ _ _ => simp

private theorem strictLayerSim_depth_ge_two_of_ne {σ_in σ_out : Equiv.Perm (Fin n)}
    {C' : LayeredCircuit n} {gs : List (GateOp n)}
    (hsim : StrictLayerSim σ_in σ_out C' gs) (hσ : σ_in ≠ σ_out) (hne : gs ≠ []) :
    2 ≤ depth C' := by
  induction hsim with
  | done => exact absurd rfl hσ
  | swap_prefix _ _ _ _ C'' _ hrest _ =>
    have h1 := strictLayerSim_depth_ge_one hrest hne
    simp only [depth_cons]
    omega
  | exec_layer _ _ _ C'' gs₁ gs₂ _ hrest ih =>
    by_cases h2 : gs₂ = []
    · have h1 := strictLayerSim_depth_ge_one_of_ne hrest hσ
      simp only [depth_cons]
      omega
    · have := ih hσ h2
      simp only [depth_cons]
      omega

private theorem strictLayerSim_depth_ge_three_of_nonAdj_aux {G : SimpleGraph (Fin n)}
    {σ_in σ_out : Equiv.Perm (Fin n)} {C' : LayeredCircuit n} {gs : List (GateOp n)}
    (hsim : StrictLayerSim σ_in σ_out C' gs) (heq : σ_in = σ_out) (hcp : IsCompliant G C')
    {g : GateOp n} (hg : g ∈ gs) (hnon : ¬ (g.mapWires σ_in).IsCompliant G) :
    3 ≤ depth C' := by
  induction hsim with
  | done => exact nomatch hg
  | swap_prefix σ₀ _ S _ C'' gs₀ hrest ih =>
    subst heq
    obtain ⟨_, hcpC''⟩ := isCompliant_cons.mp hcp
    by_cases hS1 : S.swapPerm = 1
    · have h3 := ih (by simp [hS1]) hcpC'' hg (by simpa [hS1] using hnon)
      simp only [depth_cons]
      omega
    · have hne_perm : S.swapPerm * σ₀ ≠ σ₀ := fun h ↦ hS1 (by
        have := congrArg (· * σ₀⁻¹) h
        simpa [mul_assoc] using this)
      have h2 := strictLayerSim_depth_ge_two_of_ne hrest hne_perm (List.ne_nil_of_mem hg)
      simp only [depth_cons]
      omega
  | exec_layer σ₀ σ₁ L' C'' gs₁ gs₂ hperm hrest ih =>
    subst heq
    obtain ⟨hcpL', hcpC''⟩ := isCompliant_cons.mp hcp
    rcases List.mem_append.mp hg with h1 | h2
    · exfalso
      have hmem := hperm.symm.subset h1
      rcases List.mem_map.mp hmem with ⟨g', hg'L, hg'eq⟩
      have hg'comp : g'.IsCompliant G := hcpL'.mem hg'L
      have hrew : g.mapWires σ₀ = g' := by
        rw [← hg'eq, ← GateOp.mapWires_mul, mul_inv_cancel, GateOp.mapWires_one]
      exact hnon (hrew ▸ hg'comp)
    · have h3 := ih rfl hcpC'' h2 hnon
      simp only [depth_cons]
      omega

private theorem strictLayerSim_depth_ge_three_of_nonAdj {G : SimpleGraph (Fin n)}
    {σ : Equiv.Perm (Fin n)} {C' : LayeredCircuit n} {gs : List (GateOp n)}
    (hsim : StrictLayerSim σ σ C' gs) (hcp : IsCompliant G C')
    {g : GateOp n} (hg : g ∈ gs) (hnon : ¬ (g.mapWires σ).IsCompliant G) :
    3 ≤ depth C' :=
  strictLayerSim_depth_ge_three_of_nonAdj_aux hsim rfl hcp hg hnon

private theorem inv_nonedge_on_path4 (σ₁ σ₂ : Equiv.Perm (Fin 4))
    (hmul : σ₁ * σ₂ = Equiv.swap (2 : Fin 4) 3 * (Equiv.swap 1 2 * Equiv.swap 0 1)) :
    (∃ u : Fin 4, σ₁ u ≠ u ∧ ¬ (pathGraph 4).Adj u (σ₁ u)) ∨
      (∃ u : Fin 4, σ₂ u ≠ u ∧ ¬ (pathGraph 4).Adj u (σ₂ u)) := by
  by_contra h
  push Not at h
  obtain ⟨h1adj, h2adj⟩ := h
  have h1s : ∀ u : Fin 4, σ₁ u = u ∨ (pathGraph 4).Adj u (σ₁ u) :=
    fun u ↦ by_cases Or.inl (fun hne ↦ Or.inr (h1adj u hne))
  have h2s : ∀ u : Fin 4, σ₂ u = u ∨ (pathGraph 4).Adj u (σ₂ u) :=
    fun u ↦ by_cases Or.inl (fun hne ↦ Or.inr (h2adj u hne))
  have h0 : σ₁ (σ₂ 0) = 3 := by
    have := DFunLike.congr_fun hmul 0
    simpa [Equiv.Perm.mul_apply] using this
  have h20 : (σ₂ 0).val ≤ 1 := by
    rcases h2s 0 with hfix | hadj
    · simp [hfix]
    · rw [SimpleGraph.pathGraph_adj] at hadj
      omega
  have h10 : (σ₁ (σ₂ 0)).val ≤ 2 := by
    rcases h1s (σ₂ 0) with hfix | hadj
    · rw [hfix]; omega
    · rw [SimpleGraph.pathGraph_adj] at hadj
      omega
  rw [h0] at h10
  omega

/-- **Formalization note witness for Appendix A (line 641 vs. Eq. `eq:npc-reduction`)**: on the
4-vertex path `P₄`, the 4-cycle `π = (0, 3, 2, 1)` satisfies `rt(P₄, π) ≤ 3`, yet for *every*
involution decomposition `π = σ₁ * σ₂` (forming the depth-2 SWAP circuit `C_π`), every
`P₄`-compliant circuit `C'` satisfying the literal gate-preserving SWAP-insertion relation
`StrictSwapEquiv C' C_π` of line 641 has `depth C' ≥ 4 > rt(P₄, π)`. -/
theorem strictSwapEquiv_eq21_counterexample :
    let π : Equiv.Perm (Fin 4) := Equiv.swap 2 3 * (Equiv.swap 1 2 * Equiv.swap 0 1)
    routingDist (pathGraph 4) π ≤ 3 ∧
      ∀ (σ₁ σ₂ : Equiv.Perm (Fin 4)) (h₁ : IsInvolution σ₁) (h₂ : IsInvolution σ₂),
        σ₁ * σ₂ = π →
        let Cπ : LayeredCircuit 4 := [ofInvolution σ₂ h₂, ofInvolution σ₁ h₁]
        ∀ C' : LayeredCircuit 4,
          IsCompliant (pathGraph 4) C' → StrictSwapEquiv C' Cπ → 4 ≤ depth C' := by
  intro π
  constructor
  · have h01 : (pathGraph 4).Adj 0 1 := by simp [SimpleGraph.pathGraph_adj]
    have h12 : (pathGraph 4).Adj 1 2 := by simp [SimpleGraph.pathGraph_adj]
    have h23 : (pathGraph 4).Adj 2 3 := by simp [SimpleGraph.pathGraph_adj]
    let p : RoutingProtocol (pathGraph 4) :=
      [MatchingStep.swap h01, MatchingStep.swap h12, MatchingStep.swap h23]
    have hp : RoutingProtocol.perm p = π := by
      simp [p, π, mul_assoc]
    exact routingDist_le_of_protocol p hp
  · intro σ₁ σ₂ h₁ h₂ hmul Cπ C' hcp hstrict
    have hπ_not_inv : π (π 0) ≠ 0 := by
      simp only [π, Equiv.Perm.mul_apply]
      decide
    have hσ₁_ne : σ₁ ≠ 1 := by
      intro h
      rw [h, one_mul] at hmul
      exact hπ_not_inv (by rw [← hmul]; exact isInvolution_iff.mp h₂ 0)
    have hσ₂_ne : σ₂ ≠ 1 := by
      intro h
      rw [h, mul_one] at hmul
      exact hπ_not_inv (by rw [← hmul]; exact isInvolution_iff.mp h₁ 0)
    have hL_ne : ∀ (σ : Equiv.Perm (Fin 4)) (hσ : IsInvolution σ),
        σ ≠ 1 → (ofInvolution σ hσ).gates ≠ [] := by
      intro σ hσ hne hempty
      apply hne
      rw [← ofInvolution_swapPerm σ hσ]
      exact Layer.swapPerm_eq_one_of_gates_nil hempty
    have hL₁_ne : (ofInvolution σ₂ h₂).gates ≠ [] := hL_ne σ₂ h₂ hσ₂_ne
    have hL₂_ne : (ofInvolution σ₁ h₁).gates ≠ [] := hL_ne σ₁ h₁ hσ₁_ne
    rcases hstrict with ⟨C₁', C₂₃', σm₁, gs₁, rfl, hperm₁, hsim₁, C₂', C₃', σm₂, gs₂, rfl,
      hperm₂, hsim₂, hsw₃, hsp₃⟩
    have hgs₁_ne : gs₁ ≠ [] := fun h ↦ hL₁_ne (by
      rw [h] at hperm₁; exact List.perm_nil.mp hperm₁.symm)
    have hgs₂_ne : gs₂ ≠ [] := fun h ↦ hL₂_ne (by
      rw [h] at hperm₂; exact List.perm_nil.mp hperm₂.symm)
    obtain ⟨hcp₁, hcp₂₃⟩ := isCompliant_append.mp hcp
    obtain ⟨hcp₂, _⟩ := isCompliant_append.mp hcp₂₃
    have hdepth : depth (C₁' ++ (C₂' ++ C₃')) = depth C₁' + depth C₂' + depth C₃' := by
      simp [Nat.add_assoc]
    rw [hdepth]
    by_cases hm2 : σm₂ = 1
    · subst hm2
      by_cases hm1 : σm₁ = 1
      · subst hm1
        have hnon := inv_nonedge_on_path4 σ₁ σ₂ hmul
        have hgate_of_nonadj : ∀ (σ : Equiv.Perm (Fin 4)) (hσ : IsInvolution σ)
            (u : Fin 4), σ u ≠ u → ¬ (pathGraph 4).Adj u (σ u) →
            ∃ g ∈ (ofInvolution σ hσ).gates, ¬ (g.mapWires 1).IsCompliant (pathGraph 4) := by
          intro σ hσ u hu hna
          rcases lt_or_gt_of_ne hu with hgt | hlt
          · have hlt' : σ u < σ (σ u) := by rwa [isInvolution_iff.mp hσ]
            have hmem := ofInvolution_mem_gates_of_lt hσ hlt'
            refine ⟨GateOp.swap (σ u) (σ (σ u)) (ne_of_lt hlt'), hmem, ?_⟩
            simp only [GateOp.mapWires_one, GateOp.isCompliant_swap, isInvolution_iff.mp hσ]
            exact fun ha ↦ hna ha.symm
          · refine ⟨GateOp.swap u (σ u) (ne_of_lt hlt), ofInvolution_mem_gates_of_lt hσ hlt, ?_⟩
            simp only [GateOp.mapWires_one, GateOp.isCompliant_swap]
            exact hna
        rcases hnon with ⟨u, hu, hna⟩ | ⟨u, hu, hna⟩
        · obtain ⟨g, hg, hgn⟩ := hgate_of_nonadj σ₁ h₁ u hu hna
          have h3 := strictLayerSim_depth_ge_three_of_nonAdj hsim₂ hcp₂ (hperm₂.symm.subset hg) hgn
          have h1 := strictLayerSim_depth_ge_one hsim₁ hgs₁_ne
          omega
        · obtain ⟨g, hg, hgn⟩ := hgate_of_nonadj σ₂ h₂ u hu hna
          have h3 := strictLayerSim_depth_ge_three_of_nonAdj hsim₁ hcp₁ (hperm₁.symm.subset hg) hgn
          have h1 := strictLayerSim_depth_ge_one hsim₂ hgs₂_ne
          omega
      · have h2a := strictLayerSim_depth_ge_two_of_ne hsim₁ (Ne.symm hm1) hgs₁_ne
        have h2b := strictLayerSim_depth_ge_two_of_ne hsim₂ hm1 hgs₂_ne
        omega
    · have h3_ge : 1 ≤ depth C₃' := by
        cases C₃' with
        | nil =>
          simp only [swapPerm_nil, one_mul] at hsp₃
          exact absurd hsp₃ hm2
        | cons _ _ => simp
      by_cases hm1 : σm₁ = 1
      · subst hm1
        have h1 := strictLayerSim_depth_ge_one hsim₁ hgs₁_ne
        have h2 := strictLayerSim_depth_ge_two_of_ne hsim₂ (Ne.symm hm2) hgs₂_ne
        omega
      · have h2 := strictLayerSim_depth_ge_two_of_ne hsim₁ (Ne.symm hm1) hgs₁_ne
        have h1 := strictLayerSim_depth_ge_one hsim₂ hgs₂_ne
        omega

end LayeredCircuit

end Papers.arxiv_2402_02403
