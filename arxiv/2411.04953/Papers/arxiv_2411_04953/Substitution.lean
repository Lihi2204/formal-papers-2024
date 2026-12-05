module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Grier, Jackson Morris, "Quantum
   Threshold is Powerful", arXiv:2411.04953, https://arxiv.org/abs/2411.04953. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_04953.Parallel
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Layer-by-Layer Gate Substitution and Exact Class Inclusion

This module formalizes layer-by-layer substitution of multi-qubit gates in a `LayeredCircuit`
with fresh per-layer ancilla blocks, proves the hybrid-argument operator-norm error bound
`C.size * ε`, and deduces `ExactClass B₁ i ⊆ ExactClass B₂ i` from constant-depth,
polynomially-sized exact gate simulation.

## Main definitions

* `substEmb`: wire embedding mapping a placed gate's active qubits and fresh ancilla block.
* `GateSimSpec`: specification of an approximate or exact gate simulator from `B₁` into `B₂`.
* `substituteLayered`: substituted layered circuit with depth `≤ C.depth * dMax` and size
  `≤ C.size * sMax`.

## Main results

* `approxImplements_substituteLayered`: hybrid-argument error bound `C.size * ε`.
* `exactImplements_substituteLayered`: exact substitution specialization (`ε = 0`).
* `exactClass_subset_of_exact_gate_sim`: exact gate simulation preserves `ExactClass`.
-/

public section

namespace Papers.arxiv_2411_04953

open Cslib.Quantum Matrix Finset

/-- Embedding for the `idx`-th gate `g` of a layer into `m + nBlocks * aMax` qubits, placing its
`k` active wires at `g.wires` and its `a ≤ aMax` ancillas in block `idx`. -/
def substEmb {m k a nBlocks aMax : ℕ} (g : PlacedGate m) (hk : g.arity = k) (ha : a ≤ aMax)
    (idx : ℕ) (hidx : idx < nBlocks) : Fin (k + a) ↪ Fin (m + nBlocks * aMax) :=
  ⟨fun t =>
      if h : t.1 < k then Fin.castAdd (nBlocks * aMax) (g.wires ⟨t.1, hk ▸ h⟩)
      else Fin.natAdd m ⟨idx * aMax + (t.1 - k), by
        have hlt : t.1 - k < aMax := by omega
        have hmul : (idx + 1) * aMax ≤ nBlocks * aMax := Nat.mul_le_mul_right aMax hidx
        nlinarith⟩,
    fun t₁ t₂ h => by
      dsimp only at h
      by_cases h1 : t₁.1 < k <;> by_cases h2 : t₂.1 < k
      · rw [dite_eq_left h1, dite_eq_left h2] at h
        have hw := g.wires.injective (Fin.castAdd_injective m (nBlocks * aMax) h)
        exact Fin.ext (by simpa using congrArg Fin.val hw)
      · rw [dite_eq_left h1, dite_eq_right h2] at h
        have hval := congrArg Fin.val h
        simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
        omega
      · rw [dite_eq_right h1, dite_eq_left h2] at h
        have hval := congrArg Fin.val h
        simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
        omega
      · rw [dite_eq_right h1, dite_eq_right h2] at h
        have hval := congrArg Fin.val h
        simp only [Fin.val_natAdd] at hval
        exact Fin.ext (by omega)⟩

private theorem substEmb_apply {m k a nBlocks aMax : ℕ} (g : PlacedGate m) (hk : g.arity = k)
    (ha : a ≤ aMax) (idx : ℕ) (hidx : idx < nBlocks) (t : Fin (k + a)) :
    substEmb g hk ha idx hidx t =
      if h : t.1 < k then Fin.castAdd (nBlocks * aMax) (g.wires ⟨t.1, hk ▸ h⟩)
      else Fin.natAdd m ⟨idx * aMax + (t.1 - k), by
        have hlt : t.1 - k < aMax := by omega
        have hmul : (idx + 1) * aMax ≤ nBlocks * aMax := Nat.mul_le_mul_right aMax hidx
        nlinarith⟩ :=
  rfl

private theorem substEmb_first {m k a nBlocks aMax : ℕ} (g : PlacedGate m) (hk : g.arity = k)
    (ha : a ≤ aMax) (idx : ℕ) (hidx : idx < nBlocks) (i : Fin k) :
    ((firstEmb k a).trans (substEmb g hk ha idx hidx)) i =
      Fin.castAdd (nBlocks * aMax) (g.wires (Fin.cast hk.symm i)) := by
  change substEmb g hk ha idx hidx (firstEmb k a i) = _
  rw [substEmb_apply]
  have hi : (firstEmb k a i).1 < k := by rw [firstEmb_apply]; exact i.isLt
  rw [dite_eq_left hi]
  congr 1; congr 1
  exact Fin.ext (by change (firstEmb k a i).1 = i.1; rw [firstEmb_apply]; rfl)

private theorem substEmb_anc {m k a nBlocks aMax : ℕ} (g : PlacedGate m) (hk : g.arity = k)
    (ha : a ≤ aMax) (idx : ℕ) (hidx : idx < nBlocks) (j : Fin a) :
    (substEmb g hk ha idx hidx (Fin.natAdd k j)).1 = m + (idx * aMax + j.1) := by
  simp [substEmb]

/-- A gate simulator mapping every gate of arity `k` in `B₁` to a layered circuit over `B₂`. -/
structure GateSimSpec (B₁ B₂ : Set (Σ k, Gate k)) (dMax sMax aMax : ℕ) (ε : ℝ) where
  /-- Number of ancillas used for a given gate `(k, U) ∈ B₁`. -/
  anc : ∀ {k : ℕ} (U : Gate k), (⟨k, U⟩ : Σ k, Gate k) ∈ B₁ → ℕ
  /-- The simulating layered circuit on `k + anc` qubits. -/
  circ : ∀ {k : ℕ} (U : Gate k) (h : (⟨k, U⟩ : Σ k, Gate k) ∈ B₁), LayeredCircuit (k + anc U h)
  /-- Ancilla bound. -/
  anc_le : ∀ {k : ℕ} (U : Gate k) (h : (⟨k, U⟩ : Σ k, Gate k) ∈ B₁), anc U h ≤ aMax
  /-- Depth bound. -/
  depth_le : ∀ {k : ℕ} (U : Gate k) (h : (⟨k, U⟩ : Σ k, Gate k) ∈ B₁), (circ U h).depth ≤ dMax
  /-- Size bound. -/
  size_le : ∀ {k : ℕ} (U : Gate k) (h : (⟨k, U⟩ : Σ k, Gate k) ∈ B₁), (circ U h).size ≤ sMax
  /-- All multi-qubit gates of the simulator lie in `B₂`. -/
  isOver : ∀ {k : ℕ} (U : Gate k) (h : (⟨k, U⟩ : Σ k, Gate k) ∈ B₁), (circ U h).IsOver B₂
  /-- Operator-norm error bound `ε` on the zero-ancilla subspace. -/
  approx : ∀ {k : ℕ} (U : Gate k) (h : (⟨k, U⟩ : Σ k, Gate k) ∈ B₁),
    ApproxImplements U (circ U h) ε

private def substLayerItems {m dMax sMax aMax nBlocks : ℕ} {B₁ B₂ : Set (Σ k, Gate k)} {ε : ℝ}
    (sim : GateSimSpec B₁ B₂ dMax sMax aMax ε) :
    (gs : List (PlacedGate m)) → (offset : ℕ) → offset + gs.length ≤ nBlocks →
    (∀ g ∈ gs, (⟨g.arity, g.gate⟩ : Σ k, Gate k) ∈ B₁) →
    List (LayeredCircuit (m + nBlocks * aMax) × Finset (Fin (m + nBlocks * aMax)))
  | [], _, _, _ => []
  | g :: gs, offset, hlen, hB =>
    let hg := hB g List.mem_cons_self
    let hoff : offset < nBlocks := by rw [List.length_cons] at hlen; omega
    let htail : offset + 1 + gs.length ≤ nBlocks := by rw [List.length_cons] at hlen; omega
    let e := substEmb g rfl (sim.anc_le g.gate hg) offset hoff
    let D := (sim.circ g.gate hg).mapWires e
    (D, Finset.univ.map e) :: substLayerItems sim gs (offset + 1) htail
      (fun g' hg' => hB g' (List.mem_cons_of_mem _ hg'))

private theorem substLayerItems_supported {m dMax sMax aMax nBlocks : ℕ}
    {B₁ B₂ : Set (Σ k, Gate k)} {ε : ℝ} (sim : GateSimSpec B₁ B₂ dMax sMax aMax ε)
    (gs : List (PlacedGate m)) (offset : ℕ) (hlen : offset + gs.length ≤ nBlocks)
    (hB : ∀ g ∈ gs, (⟨g.arity, g.gate⟩ : Σ k, Gate k) ∈ B₁) :
    ∀ p ∈ substLayerItems sim gs offset hlen hB, p.1.SupportedOn p.2 := by
  induction gs generalizing offset with
  | nil => simp [substLayerItems]
  | cons g gs ih =>
    intro p hp
    simp only [substLayerItems, List.mem_cons] at hp
    rcases hp with rfl | htail
    · exact LayeredCircuit.supportedOn_mapWires _ _
    · exact ih (offset + 1) (by rw [List.length_cons] at hlen; omega)
        (fun g' hg' => hB g' (List.mem_cons_of_mem _ hg')) p htail

private theorem substLayerItems_disjoint {m dMax sMax aMax nBlocks : ℕ}
    {B₁ B₂ : Set (Σ k, Gate k)} {ε : ℝ} (sim : GateSimSpec B₁ B₂ dMax sMax aMax ε)
    (gs : List (PlacedGate m)) (offset : ℕ) (hlen : offset + gs.length ≤ nBlocks)
    (hB : ∀ g ∈ gs, (⟨g.arity, g.gate⟩ : Σ k, Gate k) ∈ B₁)
    (hdisj : gs.Pairwise PlacedGateDisjoint) :
    (substLayerItems sim gs offset hlen hB).Pairwise (fun p q => Disjoint p.2 q.2) := by
  induction gs generalizing offset with
  | nil => simp [substLayerItems]
  | cons g gs ih =>
    obtain ⟨hg_disj, hgs_disj⟩ := List.pairwise_cons.mp hdisj
    have hoff_lt : offset < nBlocks := by rw [List.length_cons] at hlen; omega
    have htail_le : offset + 1 + gs.length ≤ nBlocks := by rw [List.length_cons] at hlen; omega
    simp only [substLayerItems, List.pairwise_cons]
    refine ⟨?_, ih (offset + 1) htail_le
      (fun g' hg' => hB g' (List.mem_cons_of_mem _ hg')) hgs_disj⟩
    have hmem : ∀ (gs' : List (PlacedGate m)) (off : ℕ) (h1 : off + gs'.length ≤ nBlocks)
        (h2 : ∀ g' ∈ gs', (⟨g'.arity, g'.gate⟩ : Σ k, Gate k) ∈ B₁)
        (h3 : ∀ g' ∈ gs', PlacedGateDisjoint g g') (hoff : offset < off)
        (q : LayeredCircuit (m + nBlocks * aMax) × Finset (Fin (m + nBlocks * aMax))),
        q ∈ substLayerItems sim gs' off h1 h2 →
        Disjoint (Finset.univ.map (substEmb g rfl (sim.anc_le g.gate (hB g List.mem_cons_self))
          offset hoff_lt)) q.2 := by
      intro gs'
      induction gs' with
      | nil => simp [substLayerItems]
      | cons g' gs' ih' =>
        intro off h1 h2 h3 hoff q hq
        simp only [substLayerItems, List.mem_cons] at hq
        rcases hq with rfl | htail
        · refine Finset.disjoint_left.mpr fun w hw1 hw2 => ?_
          obtain ⟨t₁, _, rfl⟩ := Finset.mem_map.mp hw1
          obtain ⟨t₂, _, ht2⟩ := Finset.mem_map.mp hw2
          rw [substEmb_apply, substEmb_apply] at ht2
          have hval := congrArg Fin.val ht2
          by_cases h1t : t₁.1 < g.arity <;> by_cases h2t : t₂.1 < g'.arity
          · rw [dite_eq_left h1t, dite_eq_left h2t] at hval
            simp only [Fin.val_castAdd] at hval
            exact (placedGateDisjoint_iff.mp (h3 g' List.mem_cons_self))
              ⟨t₁.1, h1t⟩ ⟨t₂.1, h2t⟩ (Fin.ext hval.symm)
          · rw [dite_eq_left h1t, dite_eq_right h2t] at hval
            simp only [Fin.val_castAdd, Fin.val_natAdd] at hval; omega
          · rw [dite_eq_right h1t, dite_eq_left h2t] at hval
            simp only [Fin.val_castAdd, Fin.val_natAdd] at hval; omega
          · rw [dite_eq_right h1t, dite_eq_right h2t] at hval
            simp only [Fin.val_natAdd] at hval
            have ha1 : t₁.1 - g.arity < aMax := by
              have := sim.anc_le g.gate (hB g List.mem_cons_self); omega
            have ha2 : t₂.1 - g'.arity < aMax := by
              have := sim.anc_le g'.gate (h2 g' List.mem_cons_self); omega
            have hle : (offset + 1) * aMax ≤ off * aMax := Nat.mul_le_mul_right aMax hoff
            nlinarith
        · exact ih' (off + 1) (by rw [List.length_cons] at h1; omega)
            (fun x hx => h2 x (List.mem_cons_of_mem _ hx))
            (fun x hx => h3 x (List.mem_cons_of_mem _ hx)) (by omega) q htail
    exact hmem gs (offset + 1) htail_le
      (fun g' hg' => hB g' (List.mem_cons_of_mem _ hg')) hg_disj (Nat.lt_succ_self offset)

private theorem substLayerItems_depth_le {m dMax sMax aMax nBlocks : ℕ}
    {B₁ B₂ : Set (Σ k, Gate k)} {ε : ℝ} (sim : GateSimSpec B₁ B₂ dMax sMax aMax ε)
    (gs : List (PlacedGate m)) (offset : ℕ) (hlen : offset + gs.length ≤ nBlocks)
    (hB : ∀ g ∈ gs, (⟨g.arity, g.gate⟩ : Σ k, Gate k) ∈ B₁) :
    ∀ p ∈ substLayerItems sim gs offset hlen hB, p.1.depth ≤ dMax := by
  induction gs generalizing offset with
  | nil => simp [substLayerItems]
  | cons g gs ih =>
    intro p hp
    simp only [substLayerItems, List.mem_cons] at hp
    rcases hp with rfl | htail
    · rw [LayeredCircuit.depth_mapWires]; exact sim.depth_le g.gate _
    · exact ih (offset + 1) (by rw [List.length_cons] at hlen; omega)
        (fun g' hg' => hB g' (List.mem_cons_of_mem _ hg')) p htail

private theorem substLayerItems_size_le {m dMax sMax aMax nBlocks : ℕ}
    {B₁ B₂ : Set (Σ k, Gate k)} {ε : ℝ} (sim : GateSimSpec B₁ B₂ dMax sMax aMax ε)
    (gs : List (PlacedGate m)) (offset : ℕ) (hlen : offset + gs.length ≤ nBlocks)
    (hB : ∀ g ∈ gs, (⟨g.arity, g.gate⟩ : Σ k, Gate k) ∈ B₁) :
    ((substLayerItems sim gs offset hlen hB).map fun p => p.1.size).sum ≤ gs.length * sMax := by
  induction gs generalizing offset with
  | nil => simp [substLayerItems]
  | cons g gs ih =>
    simp only [substLayerItems, List.map_cons, List.sum_cons, LayeredCircuit.size_mapWires,
      List.length_cons]
    have h1 := sim.size_le g.gate (hB g List.mem_cons_self)
    have h2 := ih (offset + 1) (by rw [List.length_cons] at hlen; omega)
      (fun g' hg' => hB g' (List.mem_cons_of_mem _ hg'))
    nlinarith

private theorem substLayerItems_isOver {m dMax sMax aMax nBlocks : ℕ}
    {B₁ B₂ : Set (Σ k, Gate k)} {ε : ℝ} (sim : GateSimSpec B₁ B₂ dMax sMax aMax ε)
    (gs : List (PlacedGate m)) (offset : ℕ) (hlen : offset + gs.length ≤ nBlocks)
    (hB : ∀ g ∈ gs, (⟨g.arity, g.gate⟩ : Σ k, Gate k) ∈ B₁) :
    ∀ p ∈ substLayerItems sim gs offset hlen hB, p.1.IsOver B₂ := by
  induction gs generalizing offset with
  | nil => simp [substLayerItems]
  | cons g gs ih =>
    intro p hp
    simp only [substLayerItems, List.mem_cons] at hp
    rcases hp with rfl | htail
    · exact LayeredCircuit.isOver_mapWires _ (sim.isOver g.gate _)
    · exact ih (offset + 1) (by rw [List.length_cons] at hlen; omega)
        (fun g' hg' => hB g' (List.mem_cons_of_mem _ hg')) p htail

private def substLayer {m dMax sMax aMax nBlocks : ℕ} {B₁ B₂ : Set (Σ k, Gate k)} {ε : ℝ}
    (sim : GateSimSpec B₁ B₂ dMax sMax aMax ε) (L : CircuitLayer m)
    (hlen : L.multis.length ≤ nBlocks)
    (hB : ∀ g ∈ L.multis, (⟨g.arity, g.gate⟩ : Σ k, Gate k) ∈ B₁) :
    LayeredCircuit (m + nBlocks * aMax) :=
  let singlesC := LayeredCircuit.ofSingles
    (L.singles.map (PlacedGate.mapWires (firstEmb m (nBlocks * aMax)))) fun g hg => by
      obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
      exact L.singles_arity g' hg'
  let items := substLayerItems sim L.multis 0 (by omega) hB
  let multisC := LayeredCircuit.parallelList items
    (substLayerItems_supported sim L.multis 0 (by omega) hB)
    (substLayerItems_disjoint sim L.multis 0 (by omega) hB L.multis_disjoint)
  singlesC.append multisC

private theorem depth_substLayer_le {m dMax sMax aMax nBlocks : ℕ} {B₁ B₂ : Set (Σ k, Gate k)}
    {ε : ℝ} (sim : GateSimSpec B₁ B₂ dMax sMax aMax ε) (L : CircuitLayer m)
    (hlen : L.multis.length ≤ nBlocks)
    (hB : ∀ g ∈ L.multis, (⟨g.arity, g.gate⟩ : Σ k, Gate k) ∈ B₁) :
    (substLayer sim L hlen hB).depth ≤ dMax := by
  rw [substLayer, LayeredCircuit.depth_append, LayeredCircuit.depth_ofSingles, zero_add]
  exact LayeredCircuit.depth_parallelList_le _ _ _
    (substLayerItems_depth_le sim L.multis 0 (by omega) hB)

private theorem size_substLayer_le {m dMax sMax aMax nBlocks : ℕ} {B₁ B₂ : Set (Σ k, Gate k)}
    {ε : ℝ} (sim : GateSimSpec B₁ B₂ dMax sMax aMax ε) (L : CircuitLayer m)
    (hlen : L.multis.length ≤ nBlocks)
    (hB : ∀ g ∈ L.multis, (⟨g.arity, g.gate⟩ : Σ k, Gate k) ∈ B₁) :
    (substLayer sim L hlen hB).size ≤ L.multis.length * sMax := by
  rw [substLayer, LayeredCircuit.size_append, LayeredCircuit.size_ofSingles, zero_add,
    LayeredCircuit.size_parallelList]
  exact substLayerItems_size_le sim L.multis 0 (by omega) hB

private theorem isOver_substLayer {m dMax sMax aMax nBlocks : ℕ} {B₁ B₂ : Set (Σ k, Gate k)}
    {ε : ℝ} (sim : GateSimSpec B₁ B₂ dMax sMax aMax ε) (L : CircuitLayer m)
    (hlen : L.multis.length ≤ nBlocks)
    (hB : ∀ g ∈ L.multis, (⟨g.arity, g.gate⟩ : Σ k, Gate k) ∈ B₁) :
    (substLayer sim L hlen hB).IsOver B₂ :=
  LayeredCircuit.isOver_append (LayeredCircuit.isOver_ofSingles _ _ _)
    (LayeredCircuit.isOver_parallelList _ _ _
      (substLayerItems_isOver sim L.multis 0 (by omega) hB))

private theorem substLayer_approx {m dMax sMax aMax nBlocks : ℕ} {B₁ B₂ : Set (Σ k, Gate k)} {ε : ℝ}
    (hε : 0 ≤ ε) (sim : GateSimSpec B₁ B₂ dMax sMax aMax ε) (L : CircuitLayer m)
    (hlen : L.multis.length ≤ nBlocks)
    (hB : ∀ g ∈ L.multis, (⟨g.arity, g.gate⟩ : Σ k, Gate k) ∈ B₁) (ψ : Qubits m) :
    ‖(substLayer sim L hlen hB).eval (embedZero (a := nBlocks * aMax) ψ) -
        embedZero (a := nBlocks * aMax)
          (Circuit.eval (L.singles ++ L.multis) ψ)‖ ≤ (L.multis.length : ℝ) * ε * ‖ψ‖ := by
  let e0 := firstEmb m (nBlocks * aMax)
  have hsingles : (LayeredCircuit.ofSingles (L.singles.map (PlacedGate.mapWires e0)) (by
      intro g hg; obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg; exact L.singles_arity g' hg')).eval
        (embedZero (a := nBlocks * aMax) ψ) =
      embedZero (a := nBlocks * aMax) (Circuit.eval L.singles ψ) := by
    rw [LayeredCircuit.eval_eq, LayeredCircuit.toCircuit_ofSingles, embedZero_eq_embedState,
      embedZero_eq_embedState]
    exact Circuit.eval_mapWires_embedState L.singles e0 (fun _ => false) ψ
  rw [substLayer, LayeredCircuit.eval_append, hsingles, Circuit.eval_append]
  set φ₀ : Qubits m := Circuit.eval L.singles ψ
  have hnormφ₀ : ‖φ₀‖ = ‖ψ‖ := (Circuit.eval L.singles).norm_map ψ
  rw [← hnormφ₀]
  have hgen : ∀ (gs : List (PlacedGate m)) (offset : ℕ) (hl : offset + gs.length ≤ nBlocks)
      (hBg : ∀ g ∈ gs, (⟨g.arity, g.gate⟩ : Σ k, Gate k) ∈ B₁)
      (hdisj : gs.Pairwise PlacedGateDisjoint) (v : Qubits m),
      ‖(LayeredCircuit.parallelList (substLayerItems sim gs offset hl hBg)
          (substLayerItems_supported sim gs offset hl hBg)
          (substLayerItems_disjoint sim gs offset hl hBg hdisj)).eval
            (embedZero (a := nBlocks * aMax) v) -
          embedZero (a := nBlocks * aMax) (Circuit.eval gs v)‖ ≤
        (gs.length : ℝ) * ε * ‖v‖ := by
    intro gs
    induction gs with
    | nil =>
      intro offset hl hBg hdisj v
      simp [substLayerItems]
    | cons g gs ih =>
      intro offset hl hBg hdisj v
      have hoff : offset < nBlocks := by rw [List.length_cons] at hl; omega
      have htail : offset + 1 + gs.length ≤ nBlocks := by rw [List.length_cons] at hl; omega
      simp only [substLayerItems, LayeredCircuit.parallelList_cons, LayeredCircuit.eval_parallel,
        Circuit.eval_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      let hg := hBg g List.mem_cons_self
      let eg := substEmb g rfl (sim.anc_le g.gate hg) offset hoff
      let Dg := (sim.circ g.gate hg).mapWires eg
      let hBg' : ∀ g' ∈ gs, (⟨g'.arity, g'.gate⟩ : Σ k, Gate k) ∈ B₁ :=
        fun g' hg' => hBg g' (List.mem_cons_of_mem _ hg')
      let hdisj' : gs.Pairwise PlacedGateDisjoint := (List.pairwise_cons.mp hdisj).2
      let restC := LayeredCircuit.parallelList (substLayerItems sim gs (offset + 1) htail hBg')
        (substLayerItems_supported sim gs (offset + 1) htail hBg')
        (substLayerItems_disjoint sim gs (offset + 1) htail hBg' hdisj')
      have hgate_eq : (⟨g.arity, g.gate, (firstEmb g.arity (sim.anc g.gate hg)).trans eg⟩ :
          PlacedGate (m + nBlocks * aMax)) = g.mapWires e0 := by
        simp only [PlacedGate.mapWires, PlacedGate.mk.injEq, heq_eq_eq, true_and]
        ext i
        have h1 := congrArg Fin.val (substEmb_first g rfl (sim.anc_le g.gate hg) offset hoff i)
        simpa [eg, e0, firstEmb_apply] using h1
      have hideal_g : (g.mapWires e0).eval (embedZero (a := nBlocks * aMax) v) =
          embedZero (a := nBlocks * aMax) (g.eval v) := by
        rw [embedZero_eq_embedState, embedZero_eq_embedState]
        have := Circuit.eval_mapWires_embedState [g] e0 (fun _ => false) v
        simpa [Circuit.mapWires, Circuit.eval, PlacedGate.eval] using this
      have hstep1 : ‖Dg.eval (embedZero (a := nBlocks * aMax) v) -
          embedZero (a := nBlocks * aMax) (g.eval v)‖ ≤ ε * ‖v‖ := by
        rw [← hideal_g, ← hgate_eq, ← norm_embedZero (a := nBlocks * aMax) v]
        refine approxImplements_mapWires hε (sim.approx g.gate hg) eg fun y ⟨j, hj⟩ => ?_
        refine (zeroOnAncillas_iff.mp (zeroOnAncillas_embedZero v)) y
          ⟨eg (Fin.natAdd g.arity j), ?_, hj⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [substEmb_anc]; omega
      have hstep2 := ih (offset + 1) htail hBg' hdisj' (g.eval v)
      rw [g.eval.norm_map] at hstep2
      change ‖restC.eval (Dg.eval (embedZero v)) -
          embedZero (Circuit.eval gs (g.eval v))‖ ≤ _
      calc
        ‖restC.eval (Dg.eval (embedZero v)) - embedZero (Circuit.eval gs (g.eval v))‖
            = ‖(restC.eval (Dg.eval (embedZero v)) - restC.eval (embedZero (g.eval v))) +
                (restC.eval (embedZero (g.eval v)) -
                  embedZero (Circuit.eval gs (g.eval v)))‖ := by
              congr 1; abel
        _ ≤ ‖restC.eval (Dg.eval (embedZero v)) - restC.eval (embedZero (g.eval v))‖ +
              ‖restC.eval (embedZero (g.eval v)) -
                embedZero (Circuit.eval gs (g.eval v))‖ := norm_add_le _ _
        _ = ‖Dg.eval (embedZero v) - embedZero (g.eval v)‖ +
              ‖restC.eval (embedZero (g.eval v)) -
                embedZero (Circuit.eval gs (g.eval v))‖ := by
              rw [← map_sub, restC.norm_eval]
        _ ≤ ε * ‖v‖ + (gs.length : ℝ) * ε * ‖v‖ := add_le_add hstep1 hstep2
        _ = ((gs.length : ℝ) + 1) * ε * ‖v‖ := by ring
  exact hgen L.multis 0 (by omega) hB L.multis_disjoint φ₀

private def substLayers {m dMax sMax aMax nBlocks : ℕ} {B₁ B₂ : Set (Σ k, Gate k)} {ε : ℝ}
    (sim : GateSimSpec B₁ B₂ dMax sMax aMax ε) :
    (Ls : List (CircuitLayer m)) →
    (∀ L ∈ Ls, L.multis.length ≤ nBlocks) →
    (∀ L ∈ Ls, ∀ g ∈ L.multis, (⟨g.arity, g.gate⟩ : Σ k, Gate k) ∈ B₁) →
    LayeredCircuit (m + nBlocks * aMax)
  | [], _, _ => LayeredCircuit.empty _
  | L :: Ls, hlen, hB =>
    (substLayer sim L (hlen L List.mem_cons_self) (hB L List.mem_cons_self)).append
      (substLayers sim Ls (fun A hA => hlen A (List.mem_cons_of_mem _ hA))
        (fun A hA => hB A (List.mem_cons_of_mem _ hA)))

private theorem depth_substLayers_le {m dMax sMax aMax nBlocks : ℕ}
    {B₁ B₂ : Set (Σ k, Gate k)} {ε : ℝ} (sim : GateSimSpec B₁ B₂ dMax sMax aMax ε)
    (Ls : List (CircuitLayer m)) (hlen : ∀ L ∈ Ls, L.multis.length ≤ nBlocks)
    (hB : ∀ L ∈ Ls, ∀ g ∈ L.multis, (⟨g.arity, g.gate⟩ : Σ k, Gate k) ∈ B₁) :
    (substLayers sim Ls hlen hB).depth ≤ Ls.length * dMax := by
  induction Ls with
  | nil => simp [substLayers]
  | cons L Ls ih =>
    simp only [substLayers, LayeredCircuit.depth_append, List.length_cons]
    have h1 := depth_substLayer_le sim L (hlen L List.mem_cons_self) (hB L List.mem_cons_self)
    have h2 := ih (fun A hA => hlen A (List.mem_cons_of_mem _ hA))
      (fun A hA => hB A (List.mem_cons_of_mem _ hA))
    nlinarith

private theorem size_substLayers_le {m dMax sMax aMax nBlocks : ℕ}
    {B₁ B₂ : Set (Σ k, Gate k)} {ε : ℝ} (sim : GateSimSpec B₁ B₂ dMax sMax aMax ε)
    (Ls : List (CircuitLayer m)) (hlen : ∀ L ∈ Ls, L.multis.length ≤ nBlocks)
    (hB : ∀ L ∈ Ls, ∀ g ∈ L.multis, (⟨g.arity, g.gate⟩ : Σ k, Gate k) ∈ B₁) :
    (substLayers sim Ls hlen hB).size ≤ (Ls.map fun L => L.multis.length).sum * sMax := by
  induction Ls with
  | nil => simp [substLayers]
  | cons L Ls ih =>
    simp only [substLayers, LayeredCircuit.size_append, List.map_cons, List.sum_cons]
    have h1 := size_substLayer_le sim L (hlen L List.mem_cons_self) (hB L List.mem_cons_self)
    have h2 := ih (fun A hA => hlen A (List.mem_cons_of_mem _ hA))
      (fun A hA => hB A (List.mem_cons_of_mem _ hA))
    nlinarith

private theorem isOver_substLayers {m dMax sMax aMax nBlocks : ℕ}
    {B₁ B₂ : Set (Σ k, Gate k)} {ε : ℝ} (sim : GateSimSpec B₁ B₂ dMax sMax aMax ε)
    (Ls : List (CircuitLayer m)) (hlen : ∀ L ∈ Ls, L.multis.length ≤ nBlocks)
    (hB : ∀ L ∈ Ls, ∀ g ∈ L.multis, (⟨g.arity, g.gate⟩ : Σ k, Gate k) ∈ B₁) :
    (substLayers sim Ls hlen hB).IsOver B₂ := by
  induction Ls with
  | nil => exact LayeredCircuit.isOver_empty B₂ _
  | cons L Ls ih =>
    exact LayeredCircuit.isOver_append
      (isOver_substLayer sim L (hlen L List.mem_cons_self) (hB L List.mem_cons_self))
      (ih (fun A hA => hlen A (List.mem_cons_of_mem _ hA))
        (fun A hA => hB A (List.mem_cons_of_mem _ hA)))

private theorem approx_substLayers {m dMax sMax aMax nBlocks : ℕ}
    {B₁ B₂ : Set (Σ k, Gate k)} {ε : ℝ} (hε : 0 ≤ ε)
    (sim : GateSimSpec B₁ B₂ dMax sMax aMax ε)
    (Ls : List (CircuitLayer m)) (hlen : ∀ L ∈ Ls, L.multis.length ≤ nBlocks)
    (hB : ∀ L ∈ Ls, ∀ g ∈ L.multis, (⟨g.arity, g.gate⟩ : Σ k, Gate k) ∈ B₁) (ψ : Qubits m) :
    ‖(substLayers sim Ls hlen hB).eval (embedZero (a := nBlocks * aMax) ψ) -
        embedZero (a := nBlocks * aMax)
          (Circuit.eval (Ls.flatMap fun L => L.singles ++ L.multis) ψ)‖ ≤
      (((Ls.map fun L => L.multis.length).sum : ℕ) : ℝ) * ε * ‖ψ‖ := by
  induction Ls generalizing ψ with
  | nil => simp [substLayers]
  | cons L Ls ih =>
    simp only [substLayers, LayeredCircuit.eval_append, List.flatMap_cons, Circuit.eval_append,
      List.map_cons, List.sum_cons]
    set φ₁ : Qubits m := Circuit.eval L.multis (Circuit.eval L.singles ψ)
    have hφ₁_eq : φ₁ = Circuit.eval (L.singles ++ L.multis) ψ := by
      rw [Circuit.eval_append]
    have hnormφ₁ : ‖φ₁‖ = ‖ψ‖ := by rw [hφ₁_eq, (Circuit.eval _).norm_map]
    set firstC := substLayer sim L (hlen L List.mem_cons_self) (hB L List.mem_cons_self)
    set restC := substLayers sim Ls (fun A hA => hlen A (List.mem_cons_of_mem _ hA))
      (fun A hA => hB A (List.mem_cons_of_mem _ hA))
    have h1 : ‖firstC.eval (embedZero (a := nBlocks * aMax) ψ) -
        embedZero (a := nBlocks * aMax) φ₁‖ ≤ (L.multis.length : ℝ) * ε * ‖ψ‖ := by
      rw [hφ₁_eq]
      exact substLayer_approx hε sim L (hlen L List.mem_cons_self) (hB L List.mem_cons_self) ψ
    have h2 : ‖restC.eval (embedZero (a := nBlocks * aMax) φ₁) -
        embedZero (a := nBlocks * aMax)
          (Circuit.eval (Ls.flatMap fun L => L.singles ++ L.multis) φ₁)‖ ≤
        (((Ls.map fun L => L.multis.length).sum : ℕ) : ℝ) * ε * ‖ψ‖ := by
      rw [← hnormφ₁]
      exact ih (fun A hA => hlen A (List.mem_cons_of_mem _ hA))
        (fun A hA => hB A (List.mem_cons_of_mem _ hA)) φ₁
    have htri : ‖restC.eval (firstC.eval (embedZero (a := nBlocks * aMax) ψ)) -
          embedZero (a := nBlocks * aMax)
            (Circuit.eval (Ls.flatMap fun L => L.singles ++ L.multis) φ₁)‖ ≤
        ‖restC.eval (firstC.eval (embedZero (a := nBlocks * aMax) ψ)) -
            restC.eval (embedZero (a := nBlocks * aMax) φ₁)‖ +
          ‖restC.eval (embedZero (a := nBlocks * aMax) φ₁) -
            embedZero (a := nBlocks * aMax)
              (Circuit.eval (Ls.flatMap fun L => L.singles ++ L.multis) φ₁)‖ := by
      simpa only [sub_add_sub_cancel] using norm_add_le
        (restC.eval (firstC.eval (embedZero (a := nBlocks * aMax) ψ)) -
          restC.eval (embedZero (a := nBlocks * aMax) φ₁))
        (restC.eval (embedZero (a := nBlocks * aMax) φ₁) -
          embedZero (a := nBlocks * aMax)
            (Circuit.eval (Ls.flatMap fun L => L.singles ++ L.multis) φ₁))
    rw [← map_sub, restC.norm_eval] at htri
    rw [Nat.cast_add]
    linarith

/-- Replace every multi-qubit gate of `C` using `sim`, adding `C.size * aMax` ancillas. -/
def substituteLayered {m dMax sMax aMax : ℕ} {B₁ B₂ : Set (Σ k, Gate k)} {ε : ℝ}
    (sim : GateSimSpec B₁ B₂ dMax sMax aMax ε) (C : LayeredCircuit m) (hC : C.IsOver B₁) :
    LayeredCircuit (m + C.size * aMax) :=
  let hlen : ∀ L ∈ C.layers, L.multis.length ≤ C.size := fun L hL => by
    rw [LayeredCircuit.size_eq]
    exact List.le_sum_of_mem (List.mem_map.mpr ⟨L, hL, rfl⟩)
  let body := substLayers sim C.layers hlen (LayeredCircuit.isOver_iff.mp hC)
  let tail := LayeredCircuit.ofSingles
    (C.finalSingles.map (PlacedGate.mapWires (firstEmb m (C.size * aMax)))) fun g hg => by
      obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
      exact C.finalSingles_arity g' hg'
  body.append tail

theorem depth_substituteLayered_le {m dMax sMax aMax : ℕ} {B₁ B₂ : Set (Σ k, Gate k)} {ε : ℝ}
    (sim : GateSimSpec B₁ B₂ dMax sMax aMax ε) (C : LayeredCircuit m) (hC : C.IsOver B₁) :
    (substituteLayered sim C hC).depth ≤ C.depth * dMax := by
  rw [substituteLayered, LayeredCircuit.depth_append, LayeredCircuit.depth_ofSingles, add_zero]
  conv_rhs => rw [LayeredCircuit.depth_eq]
  exact depth_substLayers_le sim C.layers _ _

theorem size_substituteLayered_le {m dMax sMax aMax : ℕ} {B₁ B₂ : Set (Σ k, Gate k)} {ε : ℝ}
    (sim : GateSimSpec B₁ B₂ dMax sMax aMax ε) (C : LayeredCircuit m) (hC : C.IsOver B₁) :
    (substituteLayered sim C hC).size ≤ C.size * sMax := by
  rw [substituteLayered, LayeredCircuit.size_append, LayeredCircuit.size_ofSingles, add_zero]
  conv_rhs => rw [LayeredCircuit.size_eq]
  exact size_substLayers_le sim C.layers _ _

theorem isOver_substituteLayered {m dMax sMax aMax : ℕ} {B₁ B₂ : Set (Σ k, Gate k)} {ε : ℝ}
    (sim : GateSimSpec B₁ B₂ dMax sMax aMax ε) (C : LayeredCircuit m) (hC : C.IsOver B₁) :
    (substituteLayered sim C hC).IsOver B₂ :=
  LayeredCircuit.isOver_append (isOver_substLayers sim C.layers _ _)
    (LayeredCircuit.isOver_ofSingles _ _ _)

/-- Hybrid-argument error bound: substituting every multi-qubit gate of `C` with an `ε`-approximate
implementation yields a `(C.size * ε)`-approximate implementation of `C`. -/
theorem approxImplements_substituteLayered {m dMax sMax aMax : ℕ}
    {B₁ B₂ : Set (Σ k, Gate k)} {ε : ℝ} (hε : 0 ≤ ε)
    (sim : GateSimSpec B₁ B₂ dMax sMax aMax ε) (C : LayeredCircuit m) (hC : C.IsOver B₁) :
    ApproxImplements (C.matrix : Gate m) (substituteLayered sim C hC) ((C.size : ℝ) * ε) := by
  rw [approxImplements_iff]
  intro ψ
  have hCeval : unitaryEquiv (C.matrix : Gate m) ψ =
      Circuit.eval C.finalSingles
        (Circuit.eval (C.layers.flatMap fun L => L.singles ++ L.multis) ψ) := by
    rw [← LayeredCircuit.eval_eq_unitaryEquiv, LayeredCircuit.eval_eq, LayeredCircuit.toCircuit_eq,
      Circuit.eval_append]
  rw [hCeval, substituteLayered, LayeredCircuit.eval_append]
  let tail := LayeredCircuit.ofSingles
    (C.finalSingles.map (PlacedGate.mapWires (firstEmb m (C.size * aMax)))) fun g hg => by
      obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
      exact C.finalSingles_arity g' hg'
  have htail (v : Qubits m) : tail.eval (embedZero (a := C.size * aMax) v) =
      embedZero (a := C.size * aMax) (Circuit.eval C.finalSingles v) := by
    rw [LayeredCircuit.eval_eq, LayeredCircuit.toCircuit_ofSingles, embedZero_eq_embedState,
      embedZero_eq_embedState]
    exact Circuit.eval_mapWires_embedState C.finalSingles (firstEmb m (C.size * aMax))
      (fun _ => false) v
  rw [← htail, ← map_sub, tail.norm_eval]
  conv_rhs => rw [LayeredCircuit.size_eq]
  exact approx_substLayers hε sim C.layers _ _ ψ

theorem exactImplements_substituteLayered {m dMax sMax aMax : ℕ}
    {B₁ B₂ : Set (Σ k, Gate k)}
    (sim : GateSimSpec B₁ B₂ dMax sMax aMax 0) (C : LayeredCircuit m) (hC : C.IsOver B₁) :
    ExactImplements (C.matrix : Gate m) (substituteLayered sim C hC) := by
  rw [exactImplements_iff]
  intro ψ
  have h := (approxImplements_iff.mp (approxImplements_substituteLayered le_rfl sim C hC)) ψ
  simp only [mul_zero, zero_mul] at h
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h)

/-! ### Exact Class Inclusion via Gate Simulation -/

/-- If every gate of arity `k` in `B₁` can be exactly simulated over `B₂` with constant depth
`dMax` and polynomially bounded size and ancillas in `k`, and `B₂` has `CNOT`, then
`ExactClass B₁ i ⊆ ExactClass B₂ i`. -/
theorem exactClass_subset_of_exact_gate_sim {B₁ B₂ : Set (Σ k, Gate k)} (hCNOT : HasCNOT B₂)
    (dMax : ℕ) (sBound aBound : ℕ → ℕ) (hsP : IsPolyBounded sBound) (haP : IsPolyBounded aBound)
    (hsim : ∀ {k : ℕ} (U : Gate k), (⟨k, U⟩ : Σ k, Gate k) ∈ B₁ →
      ∃ (a : ℕ) (C : LayeredCircuit (k + a)),
        a ≤ aBound k ∧ C.depth ≤ dMax ∧ C.size ≤ sBound k ∧ C.IsOver B₂ ∧ ExactImplements U C)
    (i : ℕ) :
    ExactClass B₁ i ⊆ ExactClass B₂ i := by
  classical
  obtain ⟨Cswap, hCswapB, hCswapM⟩ := hasSwap_iff.mp (hasSwap_of_hasCNOT hCNOT)
  obtain ⟨Cs, ks, hsb⟩ := isPolyBounded_iff.mp hsP
  obtain ⟨Ca, ka, hab⟩ := isPolyBounded_iff.mp haP
  intro L hL
  obtain ⟨F, hRes, hComp⟩ := mem_exactClass_iff.mp hL
  obtain ⟨hOver, hAnc, hSize, dF, hdF⟩ := inResourceBound_iff.mp hRes
  let width : ℕ → ℕ := fun n => n + F.ancilla n
  let sMax : ℕ → ℕ := fun n => Cs * (width n + 1) ^ ks
  let aMax : ℕ → ℕ := fun n => Ca * (width n + 1) ^ ka
  let simAt (n : ℕ) : GateSimSpec {g ∈ B₁ | g.1 ≤ width n} B₂ dMax (sMax n) (aMax n) 0 :=
    { anc := fun {k} U h => (hsim U h.1).choose
      circ := fun {k} U h => (hsim U h.1).choose_spec.choose
      anc_le := fun {k} U h =>
        (hsim U h.1).choose_spec.choose_spec.1.trans ((hab k).trans
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right h.2 1) _)))
      depth_le := fun {k} U h => (hsim U h.1).choose_spec.choose_spec.2.1
      size_le := fun {k} U h =>
        (hsim U h.1).choose_spec.choose_spec.2.2.1.trans ((hsb k).trans
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right h.2 1) _)))
      isOver := fun {k} U h => (hsim U h.1).choose_spec.choose_spec.2.2.2.1
      approx := fun {k} U h => (hsim U h.1).choose_spec.choose_spec.2.2.2.2.toApprox le_rfl }
  have hOverW (n : ℕ) : (F.circuit n).IsOver {g ∈ B₁ | g.1 ≤ width n} := by
    rw [LayeredCircuit.isOver_iff]
    intro L' hL' g hg
    refine ⟨(LayeredCircuit.isOver_iff.mp (hOver n)) L' hL' g hg, ?_⟩
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective g.wires g.wires.injective
  let extra (n : ℕ) : ℕ := (F.circuit n).size * aMax n
  let buildCirc (n : ℕ) : LayeredCircuit (n + (F.ancilla n + extra n)) :=
    let base : LayeredCircuit (width n + extra n) :=
      substituteLayered (simAt n) (F.circuit n) (hOverW n)
    let routed : LayeredCircuit (width n + extra n) :=
      if h : 0 < width n ∧ 0 < extra n then
        base.append (swapTwoQubits Cswap (firstEmb (width n) (extra n)
            ⟨width n - 1, Nat.sub_lt h.1 one_pos⟩)
          ⟨width n + extra n - 1, Nat.sub_lt (by omega) one_pos⟩
          (by intro heq; have hv := congrArg Fin.val heq; simp only [firstEmb_apply,
            Fin.val_castAdd] at hv; omega))
      else base
    routed.mapWires (finCongr (add_assoc n (F.ancilla n) (extra n))).toEmbedding
  let F' : QuantumCircuitFamily := ⟨fun n => F.ancilla n + extra n, buildCirc⟩
  have hWidthP : IsPolyBounded width := isPolyBounded_add isPolyBounded_id hAnc
  have haMaxP : IsPolyBounded aMax :=
    isPolyBounded_comp (f := fun m => Ca * (m + 1) ^ ka)
      (isPolyBounded_iff.mpr ⟨Ca, ka, fun _ => le_rfl⟩) hWidthP
  have hsMaxP : IsPolyBounded sMax :=
    isPolyBounded_comp (f := fun m => Cs * (m + 1) ^ ks)
      (isPolyBounded_iff.mpr ⟨Cs, ks, fun _ => le_rfl⟩) hWidthP
  have hExtraP : IsPolyBounded extra := isPolyBounded_mul hSize haMaxP
  refine mem_exactClass_iff.mpr ⟨F', inResourceBound_iff.mpr ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro n
    refine LayeredCircuit.isOver_mapWires _ ?_
    split_ifs
    · exact LayeredCircuit.isOver_append (isOver_substituteLayered _ _ _)
        (isOver_swapTwoQubits hCswapB _ _ _)
    · exact isOver_substituteLayered _ _ _
  · exact isPolyBounded_add hAnc hExtraP
  · refine isPolyBounded_mono (fun n => ?_)
      (isPolyBounded_add (isPolyBounded_mul hSize hsMaxP) (isPolyBounded_const Cswap.size))
    change (buildCirc n).size ≤ _
    dsimp only [buildCirc]
    rw [LayeredCircuit.size_mapWires]
    split_ifs
    · rw [LayeredCircuit.size_append, size_swapTwoQubits]
      exact Nat.add_le_add_right (size_substituteLayered_le _ _ _) _
    · exact (size_substituteLayered_le _ _ _).trans (Nat.le_add_right _ _)
  · refine ⟨dF * dMax + Cswap.depth, fun n => ?_⟩
    change (buildCirc n).depth ≤ _
    dsimp only [buildCirc]
    rw [LayeredCircuit.depth_mapWires]
    have hpow : 1 ≤ (Nat.log 2 (n + 1) + 1) ^ i := Nat.one_le_pow i _ (Nat.succ_pos _)
    have hbase : (substituteLayered (simAt n) (F.circuit n) (hOverW n)).depth ≤
        dF * (Nat.log 2 (n + 1) + 1) ^ i * dMax :=
      (depth_substituteLayered_le _ _ _).trans (Nat.mul_le_mul_right dMax (hdF n))
    split_ifs
    · rw [LayeredCircuit.depth_append, depth_swapTwoQubits]
      nlinarith
    · nlinarith
  · rw [exactComputes_iff]
    intro n hn x
    have hw : width n = n + F.ancilla n := rfl
    have hprob : lastQubitAcceptProb (by omega : 0 < n + F'.ancilla n) (F'.circuit n) x =
        lastQubitAcceptProb (by omega : 0 < n + F.ancilla n) (F.circuit n) x := by
      rw [lastQubitAcceptProb_eq, lastQubitAcceptProb_eq]
      let castEq : Fin (width n + extra n) ≃ Fin (n + (F.ancilla n + extra n)) :=
        finCongr (add_assoc n (F.ancilla n) (extra n))
      have hcast_val (j : Fin (width n + extra n)) : (castEq j).1 = j.1 := rfl
      have hinput : ket (inputPad n (F.ancilla n + extra n) x) =
          embedState castEq.toEmbedding (fun _ => false)
            (embedZero (a := extra n) (ket (inputPad n (F.ancilla n) x))) := by
        rw [embedZero_ket, embedState_ket]
        congr 1; funext j
        have hjeq : j = castEq (castEq.symm j) := (castEq.apply_symm_apply j).symm
        conv_rhs => rw [hjeq, show castEq (castEq.symm j) = castEq.toEmbedding (castEq.symm j)
          from rfl, glue_apply_emb]
        have hval : (castEq.symm j).1 = j.1 := by
          have := hcast_val (castEq.symm j); rw [castEq.apply_symm_apply] at this; exact this.symm
        simp only [inputPad_apply, hval]
        by_cases hjn : j.1 < n
        · have hjw : j.1 < width n := by omega
          rw [dite_eq_left hjn, dite_eq_left hjw, dite_eq_left hjn]
        · rw [dite_eq_right hjn]
          split_ifs with hjw
          · rfl
          · rfl
      have heval_cast (R : LayeredCircuit (width n + extra n)) :
          measureProb ((R.mapWires castEq.toEmbedding).eval
              (ket (inputPad n (F.ancilla n + extra n) x)))
            (Finset.univ.filter fun y => y ⟨n + (F.ancilla n + extra n) - 1,
              Nat.sub_lt (by omega) one_pos⟩ = true) =
          measureProb (R.eval (embedZero (a := extra n) (ket (inputPad n (F.ancilla n) x))))
            (Finset.univ.filter fun y => y ⟨width n + extra n - 1,
              Nat.sub_lt (by omega) one_pos⟩ = true) := by
        rw [hinput, LayeredCircuit.eval_mapWires_embedState]
        simp only [measureProb]
        refine Finset.sum_bij (fun y _ => y ∘ castEq.toEmbedding) ?_ ?_ ?_ ?_
        · intro y hy
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
          have heq : castEq.toEmbedding ⟨width n + extra n - 1, Nat.sub_lt (by omega) one_pos⟩ =
              ⟨n + (F.ancilla n + extra n) - 1, Nat.sub_lt (by omega) one_pos⟩ :=
            Fin.ext (by rw [show castEq.toEmbedding _ = castEq _ from rfl, hcast_val]; dsimp; omega)
          simpa only [Function.comp_apply, heq] using hy
        · intro y₁ _ y₂ _ hcomp
          funext q
          have := congrFun hcomp (castEq.symm q)
          simpa using this
        · intro z hz
          refine ⟨z ∘ castEq.symm, ?_, funext fun q => by simp⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
          have heq : castEq.symm ⟨n + (F.ancilla n + extra n) - 1,
              Nat.sub_lt (by omega) one_pos⟩ =
              ⟨width n + extra n - 1, Nat.sub_lt (by omega) one_pos⟩ := by
            apply castEq.injective
            rw [castEq.apply_symm_apply]
            exact Fin.ext (by rw [hcast_val]; dsimp; omega)
          simpa only [Function.comp_apply, heq] using hz
        · intro y _
          rw [embedState_apply]
          have hA : AgreeOff castEq.toEmbedding y (fun _ => false) := fun j hj =>
            absurd (hj (castEq.symm j)) (by simp)
          rw [ite_eq_left hA]
      change measureProb ((buildCirc n).eval _) _ = _
      dsimp only [buildCirc]
      rw [heval_cast]
      have hbase_eval : (substituteLayered (simAt n) (F.circuit n) (hOverW n)).eval
          (embedZero (a := extra n) (ket (inputPad n (F.ancilla n) x))) =
          embedZero (a := extra n) ((F.circuit n).eval (ket (inputPad n (F.ancilla n) x))) := by
        conv_rhs => rw [LayeredCircuit.eval_eq_unitaryEquiv]
        exact (exactImplements_iff.mp (exactImplements_substituteLayered (simAt n)
          (F.circuit n) (hOverW n))) _
      by_cases hex : 0 < extra n
      · have hcond : 0 < width n ∧ 0 < extra n := ⟨by omega, hex⟩
        rw [dite_eq_left hcond, LayeredCircuit.eval_append, hbase_eval,
          measureProb_swapTwoQubits hCswapM]
        exact measureProb_embedZero_bit (by omega) _
      · have hcond : ¬(0 < width n ∧ 0 < extra n) := fun h => hex h.2
        rw [dite_eq_right hcond, hbase_eval]
        have hex0 : extra n = 0 := by omega
        have heqIdx : (⟨width n + extra n - 1, Nat.sub_lt (by omega) one_pos⟩ :
            Fin (width n + extra n)) = firstEmb (width n) (extra n)
            ⟨width n - 1, Nat.sub_lt (by omega) one_pos⟩ :=
          Fin.ext (by simp [firstEmb_apply, hex0])
        rw [heqIdx]
        exact measureProb_embedZero_bit (by omega) _
    have hspec := (exactComputes_iff.mp hComp) n hn x
    simpa only [hprob] using hspec

end Papers.arxiv_2411_04953
