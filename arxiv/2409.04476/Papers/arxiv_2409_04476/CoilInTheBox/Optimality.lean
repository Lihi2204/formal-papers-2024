module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Federico Fuidio, Eduardo Canale, Rafael
   Sotelo, "QUBO formulation for the Snake-in-the-box and Coil-in-the-box problems",
   arXiv:2409.04476, https://arxiv.org/abs/2409.04476v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import PaperLib.Combinatorics.SimpleGraph.SmallInducedCycle
public import PaperLib.Optimization.Qubo.Basic
public import Papers.arxiv_2409_04476.CoilInTheBox

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# CITB QUBO Matrix Corollaries, Concrete Coils, Small-Dimension Optimality, and Non-Vacuity

Canonical `Optimization.Qubo.IsQUBOMinSol` corollaries for the Longest Induced Cycle and
Coil-in-the-Box (CITB) QUBO formulations, concrete Section V-B coils in `Q_5` and `Q_2`
together with an optimal `6`-coil in `Q_3`, Table I small-dimension CITB optimality (`n = 1, 2,
3`), and a joint non-vacuity witness at `n = 3` from Fuidio, Canale, and Sotelo, *"QUBO
formulation for the Snake-in-the-box and Coil-in-the-box problems"*, `arXiv:2409.04476v1`, under
standard Lean axioms.

## Main declarations

- **Canonical QUBO-matrix corollaries**: `isQUBOMinSol_citb_isInducedCycle`,
  `isQUBOMinSol_citbCube_correct`.
- **Concrete coils**: `hybridCoil5`, `simulatedCoil5`, `qpuCoil2`, `optimalCoil3`.
- **Table I small-dimension optimality (`n = 1, 2, 3`)**: `citbCube_opt_one`, `citbCube_opt_two`,
  `citbCube_opt_three`.
- **Joint non-vacuity witness**: `exists_citbCube_joint_witness`.

## Source correspondence

- Section I Table I (lines 66–91): `citbCube_opt_one`, `citbCube_opt_two`, `citbCube_opt_three`.
- Section III-D, III-E, and IV-B (`\label{CITB}`, lines 222–405):
  `isQUBOMinSol_citb_isInducedCycle`, `isQUBOMinSol_citbCube_correct`.
- Section V-B (lines 478–530): `hybridCoil5`, `simulatedCoil5`, `qpuCoil2`.
-/

public section

namespace Papers.arxiv_2409_04476

/-! ### Section 1: Canonical `Optimization.Qubo.IsQUBOMinSol` Bridge Corollaries -/

section QuboMatrixCorollaries

/-- Canonical QUBO-matrix corollary for the general Longest Induced Cycle QUBO: any
`Optimization.Qubo.IsQUBOMinSol` for `(citbQuboMatrix N G₂ α β δ ε, ...)` unpacks via
`unpackMcisX z` to a maximum-length induced cycle among `4 ≤ L ≤ N + 1` in `G₂`. -/
theorem isQUBOMinSol_citb_isInducedCycle {V₂ : Type*} [Fintype V₂] {N : ℕ} (hN : 3 ≤ N)
    (G₂ : SimpleGraph V₂) (hcard : Fintype.card V₂ ≤ N + 1)
    (hL₀ : ∃ L₀, 4 ≤ L₀ ∧ L₀ ≤ N + 1 ∧ G₂.HasInducedCycle L₀)
    {α β γ δ ε : ℝ} (hγ : 0 < γ) (hδ : (N : ℝ) * γ < δ) (hε : (N : ℝ) * γ < ε)
    (hα : γ + δ + ε < α) (hβ : γ + δ + ε < β)
    {z : ((CitbVertex N × V₂) ⊕ CitbVertex N ⊕ V₂) → ℝ}
    (hmin : Optimization.Qubo.IsQUBOMinSol (citbQuboMatrix N G₂ α β δ ε)
      (citbQuboLinear N γ δ) (citbQuboConst δ) z) :
    IsInducedPartialIso (citbGadgetGraph N) G₂ (unpackMcisX z) ∧
      Nonempty ((citbGadgetGraph N).induce (domSet (unpackMcisX z)) ≃g
        G₂.induce (ranSet (unpackMcisX z))) ∧
      4 ≤ (domFinset (unpackMcisX z)).card ∧ (domFinset (unpackMcisX z)).card ≤ N + 1 ∧
      Nonempty (SimpleGraph.cycleGraph (domFinset (unpackMcisX z)).card ≃g
        (citbGadgetGraph N).induce (domSet (unpackMcisX z))) ∧
      G₂.HasInducedCycle (domFinset (unpackMcisX z)).card ∧
      ∀ L : ℕ, 4 ≤ L → L ≤ N + 1 → G₂.HasInducedCycle L →
        L ≤ (domFinset (unpackMcisX z)).card := by
  rw [← packMcisVars_unpack z] at hmin
  have hmin' : IsCitbMin N G₂ α β γ δ ε (unpackMcisX z) (unpackMcisP z) (unpackMcisS z) :=
    (isQUBOMinSol_packCitbVars_iff_isCitbMin N G₂ α β γ δ ε _ _ _).mp hmin
  have hres := citb_minimizer_isInducedCycle hN G₂ hcard hL₀ hγ hδ hε hα hβ hmin'
  have hmax := citb_minimizer_max_induced_cycle hN G₂ hcard hL₀ hγ hδ hε hα hβ hmin'
  exact ⟨hres.2.2.2.2.1, hres.2.2.2.2.2.1, hres.2.2.2.2.2.2.2.1, hres.2.2.2.2.2.2.2.2.1,
    hres.2.2.2.2.2.2.2.2.2.1, hres.2.2.2.2.2.2.2.2.2.2.2, hmax⟩

/-- Canonical QUBO-matrix corollary for hypercube CITB (`2 ≤ n`): any
`Optimization.Qubo.IsQUBOMinSol` for `(citbQuboMatrix (2 ^ n - 1) (SimpleGraph.hypercubeGraph n)
α β δ ε, ...)` unpacks via `unpackMcisX z` to a maximum-order induced cycle (`n`-coil) in
`Q_n`. -/
theorem isQUBOMinSol_citbCube_correct {n : ℕ} (hn : 2 ≤ n)
    {α β γ δ ε : ℝ} (hγ : 0 < γ) (hδ : (2 ^ n : ℝ) * γ < δ) (hε : (2 ^ n : ℝ) * γ < ε)
    (hα : γ + δ + ε < α) (hβ : γ + δ + ε < β)
    {z : ((CitbVertex (2 ^ n - 1) × (Fin n → Bool)) ⊕
      CitbVertex (2 ^ n - 1) ⊕ (Fin n → Bool)) → ℝ}
    (hmin : Optimization.Qubo.IsQUBOMinSol
      (citbQuboMatrix (2 ^ n - 1) (SimpleGraph.hypercubeGraph n) α β δ ε)
      (citbQuboLinear (2 ^ n - 1) γ δ) (citbQuboConst δ) z) :
    IsInducedPartialIso (citbGadgetGraph (2 ^ n - 1)) (SimpleGraph.hypercubeGraph n)
        (unpackMcisX z) ∧
      Nonempty ((citbGadgetGraph (2 ^ n - 1)).induce (domSet (unpackMcisX z)) ≃g
        (SimpleGraph.hypercubeGraph n).induce (ranSet (unpackMcisX z))) ∧
      4 ≤ (domFinset (unpackMcisX z)).card ∧ (domFinset (unpackMcisX z)).card ≤ 2 ^ n ∧
      Nonempty (SimpleGraph.cycleGraph (domFinset (unpackMcisX z)).card ≃g
        (citbGadgetGraph (2 ^ n - 1)).induce (domSet (unpackMcisX z))) ∧
      (SimpleGraph.hypercubeGraph n).HasInducedCycle (domFinset (unpackMcisX z)).card ∧
      ∀ L : ℕ, 3 ≤ L → (SimpleGraph.hypercubeGraph n).HasInducedCycle L →
        L ≤ (domFinset (unpackMcisX z)).card := by
  rw [← packMcisVars_unpack z] at hmin
  have hmin' : IsCitbCubeMin n α β γ δ ε (unpackMcisX z) (unpackMcisP z) (unpackMcisS z) := by
    rw [isCitbCubeMin_iff]
    exact (isQUBOMinSol_packCitbVars_iff_isCitbMin (2 ^ n - 1)
      (SimpleGraph.hypercubeGraph n) α β γ δ ε _ _ _).mp hmin
  have hres := citbCube_minimizer_correct hn hγ hδ hε hα hβ hmin'
  have hmax := citbCube_minimizer_max_coil hn hγ hδ hε hα hβ hmin'
  exact ⟨hres.2.2.2.2.1, hres.2.2.2.2.2.1, hres.2.2.2.2.2.2.2.1, hres.2.2.2.2.2.2.2.2.1,
    hres.2.2.2.2.2.2.2.2.2.1, hres.2.2.2.2.2.2.2.2.2.2.2, hmax⟩

end QuboMatrixCorollaries

/-! ### Section 2: Concrete Coils in `Q_5`, `Q_3`, and `Q_2` -/

section ConcreteCoils

private def cbool5 (a b c d e : Bool) : Fin 5 → Bool
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c
  | ⟨3, _⟩ => d
  | ⟨4, _⟩ => e

private def cbool3 (a b c : Bool) : Fin 3 → Bool
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c

private def cbool2 (a b : Bool) : Fin 2 → Bool
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b

private def hybridCoil5Verts : Fin 14 → (Fin 5 → Bool)
  | ⟨0, _⟩ => cbool5 false false true false true
  | ⟨1, _⟩ => cbool5 false false true true true
  | ⟨2, _⟩ => cbool5 true false true true true
  | ⟨3, _⟩ => cbool5 true true true true true
  | ⟨4, _⟩ => cbool5 true true true false true
  | ⟨5, _⟩ => cbool5 true true true false false
  | ⟨6, _⟩ => cbool5 true false true false false
  | ⟨7, _⟩ => cbool5 true false false false false
  | ⟨8, _⟩ => cbool5 true false false true false
  | ⟨9, _⟩ => cbool5 true true false true false
  | ⟨10, _⟩ => cbool5 false true false true false
  | ⟨11, _⟩ => cbool5 false true false true true
  | ⟨12, _⟩ => cbool5 false true false false true
  | ⟨13, _⟩ => cbool5 false false false false true

private def simulatedCoil5Verts : Fin 14 → (Fin 5 → Bool)
  | ⟨0, _⟩ => cbool5 true false true true true
  | ⟨1, _⟩ => cbool5 true false true true false
  | ⟨2, _⟩ => cbool5 false false true true false
  | ⟨3, _⟩ => cbool5 false false true false false
  | ⟨4, _⟩ => cbool5 false true true false false
  | ⟨5, _⟩ => cbool5 false true false false false
  | ⟨6, _⟩ => cbool5 true true false false false
  | ⟨7, _⟩ => cbool5 true false false false false
  | ⟨8, _⟩ => cbool5 true false false false true
  | ⟨9, _⟩ => cbool5 false false false false true
  | ⟨10, _⟩ => cbool5 false false false true true
  | ⟨11, _⟩ => cbool5 false true false true true
  | ⟨12, _⟩ => cbool5 true true false true true
  | ⟨13, _⟩ => cbool5 true true true true true

private def qpuCoil2Verts : Fin 4 → (Fin 2 → Bool)
  | ⟨0, _⟩ => cbool2 true true
  | ⟨1, _⟩ => cbool2 false true
  | ⟨2, _⟩ => cbool2 false false
  | ⟨3, _⟩ => cbool2 true false

private def coil3Verts : Fin 6 → (Fin 3 → Bool)
  | ⟨0, _⟩ => cbool3 false false false
  | ⟨1, _⟩ => cbool3 true false false
  | ⟨2, _⟩ => cbool3 true true false
  | ⟨3, _⟩ => cbool3 true true true
  | ⟨4, _⟩ => cbool3 false true true
  | ⟨5, _⟩ => cbool3 false false true

private lemma cycleGraph_adj_iff_sub {m : ℕ} {i j : Fin (m + 2)} :
    (SimpleGraph.cycleGraph (m + 2)).Adj i j ↔ i - j = 1 ∨ j - i = 1 :=
  SimpleGraph.cycleGraph_adj

private def mkHypercubeCycleEmb {m n : ℕ} (pts : Fin (m + 2) → (Fin n → Bool))
    (hinj : ∀ i j : Fin (m + 2), pts i = pts j → i = j)
    (hmap : ∀ i j : Fin (m + 2), (i - j = 1 ∨ j - i = 1) ↔
      (SimpleGraph.hypercubeGraph n).Adj (pts i) (pts j)) :
    SimpleGraph.cycleGraph (m + 2) ↪g SimpleGraph.hypercubeGraph n where
  toFun := pts
  inj' := hinj
  map_rel_iff' {i j} := by
    rw [cycleGraph_adj_iff_sub]
    exact (hmap i j).symm

/-- Concrete `5`-coil of length `14` in `Q_5` (hybrid-solver witness). -/
def hybridCoil5 : SimpleGraph.cycleGraph 14 ↪g SimpleGraph.hypercubeGraph 5 :=
  mkHypercubeCycleEmb hybridCoil5Verts (by decide) (by decide)

/-- Concrete `5`-coil of length `14` in `Q_5` (simulated-annealer witness). -/
def simulatedCoil5 : SimpleGraph.cycleGraph 14 ↪g SimpleGraph.hypercubeGraph 5 :=
  mkHypercubeCycleEmb simulatedCoil5Verts (by decide) (by decide)

/-- Concrete `2`-coil of length `4` in `Q_2` (QPU-solver witness). -/
def qpuCoil2 : SimpleGraph.cycleGraph 4 ↪g SimpleGraph.hypercubeGraph 2 :=
  mkHypercubeCycleEmb qpuCoil2Verts (by decide) (by decide)

/-- Optimal `3`-coil of length `6` in `Q_3`. -/
def optimalCoil3 : SimpleGraph.cycleGraph 6 ↪g SimpleGraph.hypercubeGraph 3 :=
  mkHypercubeCycleEmb coil3Verts (by decide) (by decide)

end ConcreteCoils

/-! ### Section 3: Small-Dimension CITB Optimality (`n = 1, 2, 3`) -/

section SmallDimensionOptimality

/-- Small-dimension optimality (`n = 1`): `Q_1` contains no induced cycle of length `3 ≤ L`. -/
theorem citbCube_opt_one :
    ∀ L : ℕ, 3 ≤ L → ¬(SimpleGraph.hypercubeGraph 1).HasInducedCycle L := by
  intro L hL hcyc
  have hle : L ≤ Fintype.card (Fin 1 → Bool) := hcyc.card_le
  have hcard : Fintype.card (Fin 1 → Bool) = 2 := by simp [Fintype.card_pi]
  omega

/-- Small-dimension optimality (`n = 2`): maximum coil length in `Q_2` is `4`. -/
theorem citbCube_opt_two :
    (SimpleGraph.hypercubeGraph 2).HasInducedCycle 4 ∧
      ∀ L : ℕ, 3 ≤ L → (SimpleGraph.hypercubeGraph 2).HasInducedCycle L → L ≤ 4 := by
  refine ⟨⟨qpuCoil2⟩, fun L _ hcyc ↦ ?_⟩
  have hle := hcyc.card_le
  have hcard : Fintype.card (Fin 2 → Bool) = 4 := by simp [Fintype.card_pi]
  omega

private lemma not_hasInducedCycle_eight_hypercube_three :
    ¬(SimpleGraph.hypercubeGraph 3).HasInducedCycle 8 := by
  rintro ⟨f⟩
  have hcard : Fintype.card (Fin 8) = Fintype.card (Fin 3 → Bool) := by
    simp [Fintype.card_pi]
  have hsurj : Function.Surjective f :=
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, hcard⟩).2
  let y : Fin 3 → (Fin 3 → Bool) := fun k ↦ Function.update (f 0) k (!(f 0 k))
  have hy_inj : Function.Injective y := by
    intro k₁ k₂ hk
    by_contra hne
    have hcoord := congrFun hk k₁
    simp only [y, Function.update_self, Function.update_of_ne hne] at hcoord
    exact Bool.not_ne_self (f 0 k₁) hcoord
  let w : Fin 3 → Fin 8 := fun k ↦ Classical.choose (hsurj (y k))
  have hw_spec : ∀ k : Fin 3, f (w k) = y k := fun k ↦ Classical.choose_spec (hsurj (y k))
  have hw_inj : Function.Injective w := by
    intro k₁ k₂ hk
    exact hy_inj (by rw [← hw_spec k₁, ← hw_spec k₂, hk])
  have hw_adj : ∀ k : Fin 3, (SimpleGraph.cycleGraph 8).Adj 0 (w k) := by
    intro k
    refine f.map_rel_iff.mp ?_
    rw [hw_spec k]
    exact SimpleGraph.adj_hypercubeGraph_update (f 0) k (Bool.not_ne_self _)
  have hadj_mem : ∀ v : Fin 8, (SimpleGraph.cycleGraph 8).Adj 0 v →
      v ∈ ({(1 : Fin 8), 7} : Finset (Fin 8)) := by
    intro v hv
    fin_cases v <;> revert hv <;> decide
  have hsub : Finset.univ.image w ⊆ ({(1 : Fin 8), 7} : Finset (Fin 8)) := by
    intro v hv
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hv
    exact hadj_mem (w k) (hw_adj k)
  have hcard_le := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hw_inj, Finset.card_fin] at hcard_le
  have hpair : ({(1 : Fin 8), 7} : Finset (Fin 8)).card ≤ 2 := Finset.card_le_two
  omega

/-- Small-dimension optimality (`n = 3`): maximum coil length in `Q_3` is `6`. -/
theorem citbCube_opt_three :
    (SimpleGraph.hypercubeGraph 3).HasInducedCycle 6 ∧
      ∀ L : ℕ, 3 ≤ L → (SimpleGraph.hypercubeGraph 3).HasInducedCycle L → L ≤ 6 := by
  refine ⟨⟨optimalCoil3⟩, fun L hL3 hcyc ↦ ?_⟩
  have hle8 : L ≤ 8 := by
    have hle := hcyc.card_le
    have hcard : Fintype.card (Fin 3 → Bool) = 8 := by simp [Fintype.card_pi]
    omega
  by_contra hgt6
  have hL78 : L = 7 ∨ L = 8 := by omega
  rcases hL78 with rfl | rfl
  · exact (SimpleGraph.isBipartite_hypercubeGraph 3).not_hasInducedCycle_odd 2 hcyc
  · exact not_hasInducedCycle_eight_hypercube_three hcyc

end SmallDimensionOptimality

/-! ### Section 4: Joint Non-Vacuity Witness (`n = 3`) -/

section NonVacuity

/-- **Joint non-vacuity witness**: for `n = 3`, `(α, β, γ, δ, ε) = (20, 20, 1, 9, 9)` jointly
satisfies every hypothesis of `citbCube_minimizer_correct`, `citbCube_minimizer_max_coil`, and
`citbCube_minimizer_isoInd_of_longest_induced_coil`, and the canonical indicator triple induced by
`optimalCoil3` is an `IsCitbCubeMin` minimizer with `(domFinset x).card = 6`, `hcCitb p = 0`,
`hrCitb p = 0`, and `quboCitbCube 3 20 20 1 9 9 x p s = -6`. -/
theorem exists_citbCube_joint_witness :
    ∃ (x : CitbVertex (2 ^ 3 - 1) → (Fin 3 → Bool) → ℝ)
      (p : CitbVertex (2 ^ 3 - 1) → ℝ) (s : (Fin 3 → Bool) → ℝ),
      IsCitbCubeMin 3 20 20 1 9 9 x p s ∧
        (domFinset x).card = 6 ∧
        hcCitb p = 0 ∧
        hrCitb p = 0 ∧
        quboCitbCube 3 20 20 1 9 9 x p s = -6 := by
  let k₀ : Fin (2 ^ 3 - 1 - 2) := ⟨2, by norm_num⟩
  let x := isoIndX (citbCycleSet k₀) (Set.range optimalCoil3)
    (citbCycleEmbeddingIso k₀ optimalCoil3)
  let p := isoIndP (citbCycleSet k₀)
  let s := isoIndS (Set.range optimalCoil3)
  have hmin : IsCitbCubeMin 3 20 20 1 9 9 x p s :=
    citbCube_minimizer_isoInd_of_longest_induced_coil (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) k₀ optimalCoil3 citbCube_opt_three.2
  have hcard : (domFinset x).card = 6 := by
    rw [← ncard_domSet_eq_card_domFinset]
    dsimp [x]
    rw [domSet_isoIndX, ncard_citbCycleSet]
  have hmem : ∀ v : CitbVertex (2 ^ 3 - 1), p v = 1 ↔ v ∈ citbCycleSet k₀ := by
    intro v
    dsimp [p]
    rw [isoIndP_apply]
    split_ifs with hv <;> simp [hv]
  have hhc : hcCitb p = 0 :=
    hcCitb_eq_zero_of_iff_mem_citbCycleSet k₀ (isBinaryVec_isoIndP _) hmem
  have hhr : hrCitb p = 0 :=
    hrCitb_eq_zero_of_iff_mem_citbCycleSet k₀ (isBinaryVec_isoIndP _) hmem
  have hQ : quboCitbCube 3 20 20 1 9 9 x p s = -6 := by
    rw [quboCitbCube_apply]
    dsimp [x, p, s]
    rw [quboCitb_isoInd_cycle_eq]
    norm_num [k₀]
  exact ⟨x, p, s, hmin, hcard, hhc, hhr, hQ⟩

end NonVacuity

end Papers.arxiv_2409_04476
