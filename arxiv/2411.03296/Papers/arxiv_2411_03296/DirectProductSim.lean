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

public import Papers.arxiv_2411_03296.DirectProductKL

import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Simulated Transcripts and Internal Information Cost for Direct Product

This module formalizes the tree-recursive simulated transcript distribution `simTranscript`, its
exact expected KL divergence `simKL`, and the pathwise internal KL identity
`expected_pathKL_eq_internalKL` for the Braverman–Rao–Weinstein–Yehudayoff direct product
theorem (`thm: direct product`, [BRWY13],
`main.tex:1011-1016`) in *Quantum Communication Advantage in TFNP* (`arXiv:2411.03296`).

## Main definitions

* `Papers.arxiv_2411_03296.uCoord`: conditioning context `U_j = (X_{<j}, Y_{>j})`.
* `Papers.arxiv_2411_03296.simTranscript`: tree-recursive simulated transcript distribution
  where Alice samples from `D_u(B_v | X_j, v)` and Bob samples from `D_u(B_v | Y_j, v)`.
* `Papers.arxiv_2411_03296.simKL`, `Papers.arxiv_2411_03296.internalKL`,
  `Papers.arxiv_2411_03296.pathKL`: per-step simulation KL, internal information cost, and
  pathwise KL sum along a protocol transcript.

## Main results

* `Papers.arxiv_2411_03296.expected_klBits_simTranscript_eq_simKL`: exact equality between
  expected conditional transcript simulation KL and `simKL`.
* `Papers.arxiv_2411_03296.expected_pathKL_eq_internalKL` and
  `Papers.arxiv_2411_03296.internalKL_le_mutualInfo`: pathwise KL expectation equals internal
  information cost and is bounded by external mutual information.
-/

public section

noncomputable section

namespace Papers.arxiv_2411_03296

open Finset
open Cslib.Communication Cslib.Probability Cslib.Probability.PMF
open scoped BigOperators ENNReal

section CondMutualInfoHelpers

/-- Conditioning splits conditional mutual information into a weighted sum over the first
conditioning variable. -/
theorem condMutualInfo_cond_eq_sum {Ω α β γ δ : Type*} [Fintype α] [Finite β]
    [Finite γ] [Finite δ] (D : PMF Ω)
    (f : Ω → α) (g : Ω → β) (a : Ω → γ) (c : Ω → δ) :
    condMutualInfo (D.map fun ω => ((f ω, g ω), a ω, c ω)) =
      ∑ x : α, ((D.map f) x).toReal *
        condMutualInfo ((condDist D f x).map fun ω => (g ω, a ω, c ω)) := by
  rw [PMF.condMutualInfo_map]
  have h1 : entropy (D.map fun ω => ((f ω, g ω), a ω)) =
      entropy (D.map f) +
        ∑ x : α, ((D.map f) x).toReal * entropy ((condDist D f x).map fun ω => (g ω, a ω)) := by
    have heq : entropy (D.map fun ω => ((f ω, g ω), a ω)) =
        entropy (D.map fun ω => (f ω, (g ω, a ω))) :=
      PMF.entropy_map_eq_of_comp D (e := fun t : α × β × γ => ((t.1, t.2.1), t.2.2))
        (fun ⟨_, _, _⟩ ⟨_, _, _⟩ h => by
          simp only [Prod.mk.injEq] at h
          rcases h with ⟨⟨rfl, rfl⟩, rfl⟩; rfl) (fun _ _ => rfl)
    rw [heq]
    exact PMF.entropy_map_prodMk_eq_add_sum D f (fun ω => (g ω, a ω))
  have h2 : entropy (D.map fun ω => ((f ω, g ω), c ω)) =
      entropy (D.map f) +
        ∑ x : α, ((D.map f) x).toReal * entropy ((condDist D f x).map fun ω => (g ω, c ω)) := by
    have heq : entropy (D.map fun ω => ((f ω, g ω), c ω)) =
        entropy (D.map fun ω => (f ω, (g ω, c ω))) :=
      PMF.entropy_map_eq_of_comp D (e := fun t : α × β × δ => ((t.1, t.2.1), t.2.2))
        (fun ⟨_, _, _⟩ ⟨_, _, _⟩ h => by
          simp only [Prod.mk.injEq] at h
          rcases h with ⟨⟨rfl, rfl⟩, rfl⟩; rfl) (fun _ _ => rfl)
    rw [heq]
    exact PMF.entropy_map_prodMk_eq_add_sum D f (fun ω => (g ω, c ω))
  have h3 : entropy (D.map fun ω => (f ω, g ω)) =
      entropy (D.map f) +
        ∑ x : α, ((D.map f) x).toReal * entropy ((condDist D f x).map g) :=
    PMF.entropy_map_prodMk_eq_add_sum D f g
  have h4 : entropy (D.map fun ω => ((f ω, g ω), a ω, c ω)) =
      entropy (D.map f) +
        ∑ x : α, ((D.map f) x).toReal *
          entropy ((condDist D f x).map fun ω => (g ω, a ω, c ω)) := by
    have heq : entropy (D.map fun ω => ((f ω, g ω), a ω, c ω)) =
        entropy (D.map fun ω => (f ω, (g ω, a ω, c ω))) :=
      PMF.entropy_map_eq_of_comp D (e := fun t : α × β × γ × δ => ((t.1, t.2.1), t.2.2))
        (fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h => by
          simp only [Prod.mk.injEq] at h
          rcases h with ⟨⟨rfl, rfl⟩, rfl, rfl⟩; rfl) (fun _ _ => rfl)
    rw [heq]
    exact PMF.entropy_map_prodMk_eq_add_sum D f (fun ω => (g ω, a ω, c ω))
  simp_rw [PMF.condMutualInfo_map, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  linarith

/-- Conditioning a conditional mutual information `I(A; C | F)` equals the expectation over `F`
of conditional mutual information `I_{D|F=x}(A; C)`. -/
theorem condMutualInfo_eq_sum_mutualInfo {Ω α γ δ : Type*} [Fintype α] [Finite γ]
    [Finite δ] (D : PMF Ω) (f : Ω → α) (a : Ω → γ) (c : Ω → δ) :
    condMutualInfo (D.map fun ω => (f ω, a ω, c ω)) =
      ∑ x : α, ((D.map f) x).toReal * mutualInfo ((condDist D f x).map fun ω => (a ω, c ω)) := by
  rw [PMF.condMutualInfo_map]
  have h1 := PMF.entropy_map_prodMk_eq_add_sum D f a
  have h2 := PMF.entropy_map_prodMk_eq_add_sum D f c
  have h3 := PMF.entropy_map_prodMk_eq_add_sum D f (fun ω => (a ω, c ω))
  simp_rw [PMF.mutualInfo_map, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    condDist_eq_conditionalSnd]
  linarith

/-- Symmetry of conditional mutual information in its two non-conditioned arguments. -/
theorem condMutualInfo_swap_right {Ω α β γ : Type*} [Finite α] [Finite β]
    [Finite γ] (D : PMF Ω) (f : Ω → α) (a : Ω → β) (c : Ω → γ) :
    condMutualInfo (D.map fun ω => (f ω, a ω, c ω)) =
      condMutualInfo (D.map fun ω => (f ω, c ω, a ω)) := by
  rw [PMF.condMutualInfo_map, PMF.condMutualInfo_map]
  have h3 : entropy (D.map fun ω => (f ω, a ω, c ω)) =
      entropy (D.map fun ω => (f ω, c ω, a ω)) :=
    PMF.entropy_map_eq_of_comp D (e := fun t : α × γ × β => (t.1, t.2.2, t.2.1))
      (fun ⟨_, _, _⟩ ⟨_, _, _⟩ h => by
        simp only [Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩; rfl) (fun _ _ => rfl)
  linarith

/-- Congruence of `condMutualInfo` under a bijection on the conditioning variable. -/
theorem condMutualInfo_map_congr_fst {Ω α α' β γ : Type*} [Finite α] [Finite α']
    [Finite β] [Finite γ] (D : PMF Ω) {f : Ω → α} {f' : Ω → α'}
    (e : α → α') (he : Function.Injective e) (h : ∀ ω ∈ D.support, f' ω = e (f ω))
    (a : Ω → β) (c : Ω → γ) :
    condMutualInfo (D.map fun ω => (f' ω, a ω, c ω)) =
      condMutualInfo (D.map fun ω => (f ω, a ω, c ω)) := by
  rw [PMF.condMutualInfo_map, PMF.condMutualInfo_map]
  have h0 : entropy (D.map f') = entropy (D.map f) :=
    PMF.entropy_map_eq_of_comp D he h
  have h1 : entropy (D.map fun ω => (f' ω, a ω)) = entropy (D.map fun ω => (f ω, a ω)) :=
    PMF.entropy_map_eq_of_comp D (e := Prod.map e id) (he.prodMap Function.injective_id)
      (fun ω hω => Prod.ext (h ω hω) rfl)
  have h2 : entropy (D.map fun ω => (f' ω, c ω)) = entropy (D.map fun ω => (f ω, c ω)) :=
    PMF.entropy_map_eq_of_comp D (e := Prod.map e id) (he.prodMap Function.injective_id)
      (fun ω hω => Prod.ext (h ω hω) rfl)
  have h3 : entropy (D.map fun ω => (f' ω, a ω, c ω)) =
      entropy (D.map fun ω => (f ω, a ω, c ω)) :=
    PMF.entropy_map_eq_of_comp D (e := Prod.map e id) (he.prodMap Function.injective_id)
      (fun ω hω => Prod.ext (h ω hω) rfl)
  linarith

end CondMutualInfoHelpers

/-! ### 1. Coordinate projections, `simTranscript`, and `simKL` -/

section SimTranscript

variable {X Y Z : Type*} [Fintype X] [Fintype Y]

/-- Prefix `X_{<j}` of coordinates strictly before `j`. -/
@[expose] def prefixX {n : ℕ} (j : Fin n) (xs : Fin n → X) : {i : Fin n // i < j} → X :=
  fun i => xs i.1

omit [Fintype X] in
theorem prefixX_apply {n : ℕ} (j : Fin n) (xs : Fin n → X) (i : {i : Fin n // i < j}) :
    prefixX j xs i = xs i.1 := rfl

/-- Prefix `X_{≤j}` of coordinates up to and including `j`. -/
@[expose] def prefixEqX {n : ℕ} (j : Fin n) (xs : Fin n → X) : {i : Fin n // i ≤ j} → X :=
  fun i => xs i.1

omit [Fintype X] in
theorem prefixEqX_apply {n : ℕ} (j : Fin n) (xs : Fin n → X) (i : {i : Fin n // i ≤ j}) :
    prefixEqX j xs i = xs i.1 := rfl

/-- Suffix `X_{>j}` of coordinates strictly after `j`. -/
@[expose] def suffixX {n : ℕ} (j : Fin n) (xs : Fin n → X) : {i : Fin n // j < i} → X :=
  fun i => xs i.1

omit [Fintype X] in
theorem suffixX_apply {n : ℕ} (j : Fin n) (xs : Fin n → X) (i : {i : Fin n // j < i}) :
    suffixX j xs i = xs i.1 := rfl

/-- Suffix `Y_{>j}` of coordinates strictly after `j`. -/
@[expose] def suffixY {n : ℕ} (j : Fin n) (ys : Fin n → Y) : {i : Fin n // j < i} → Y :=
  fun i => ys i.1

omit [Fintype Y] in
theorem suffixY_apply {n : ℕ} (j : Fin n) (ys : Fin n → Y) (i : {i : Fin n // j < i}) :
    suffixY j ys i = ys i.1 := rfl

/-- Suffix `Y_{≥j}` of coordinates from `j` onward. -/
@[expose] def suffixEqY {n : ℕ} (j : Fin n) (ys : Fin n → Y) : {i : Fin n // j ≤ i} → Y :=
  fun i => ys i.1

omit [Fintype Y] in
theorem suffixEqY_apply {n : ℕ} (j : Fin n) (ys : Fin n → Y) (i : {i : Fin n // j ≤ i}) :
    suffixEqY j ys i = ys i.1 := rfl

/-- Prefix `Y_{<j}` of coordinates strictly before `j`. -/
@[expose] def prefixY {n : ℕ} (j : Fin n) (ys : Fin n → Y) : {i : Fin n // i < j} → Y :=
  fun i => ys i.1

omit [Fintype Y] in
theorem prefixY_apply {n : ℕ} (j : Fin n) (ys : Fin n → Y) (i : {i : Fin n // i < j}) :
    prefixY j ys i = ys i.1 := rfl

/-- Conditioning context `U_j = (X_{<j}, Y_{>j})` at coordinate `j : Fin n`. -/
@[expose] def uCoord {n : ℕ} (j : Fin n) (ω : (Fin n → X) × (Fin n → Y)) :
    ({i : Fin n // i < j} → X) × ({i : Fin n // j < i} → Y) :=
  (prefixX j ω.1, suffixY j ω.2)

omit [Fintype X] [Fintype Y] in
theorem uCoord_eq {n : ℕ} (j : Fin n) (ω : (Fin n → X) × (Fin n → Y)) :
    uCoord j ω = (prefixX j ω.1, suffixY j ω.2) := rfl

/-- Simulated transcript distribution `P̃_u(· | x, y)` on `ProtocolLeaf p`: at each Alice node
Alice samples her bit conditioned only on `(u, x_j, v)`, and at each Bob node Bob samples his bit
conditioned only on `(u, y_j, v)`. -/
@[expose] def simTranscript {n : ℕ} {O : Type*} :
    (p : Protocol (Fin n → X) (Fin n → Y) O) →
    PMF ((Fin n → X) × (Fin n → Y)) → (j : Fin n) → X → Y → PMF (ProtocolLeaf p)
  | .output _, _, _, _, _ => PMF.pure .here
  | .alice s p₀ p₁, D_u, j, x, y =>
      ((condDist D_u (fun ω => ω.1 j) x).map fun ω => s ω.1).bind fun b =>
        if b then
          (simTranscript p₁ (condDist D_u (fun ω => s ω.1) true) j x y).map .aliceTrue
        else
          (simTranscript p₀ (condDist D_u (fun ω => s ω.1) false) j x y).map .aliceFalse
  | .bob s p₀ p₁, D_u, j, x, y =>
      ((condDist D_u (fun ω => ω.2 j) y).map fun ω => s ω.2).bind fun b =>
        if b then
          (simTranscript p₁ (condDist D_u (fun ω => s ω.2) true) j x y).map .bobTrue
        else
          (simTranscript p₀ (condDist D_u (fun ω => s ω.2) false) j x y).map .bobFalse

omit [Fintype X] [Fintype Y] in
@[simp]
theorem simTranscript_output {n : ℕ} {O : Type*} (z : O)
    (D_u : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) (x : X) (y : Y) :
    simTranscript (.output z) D_u j x y = PMF.pure .here := rfl

omit [Fintype X] [Fintype Y] in
@[simp]
theorem simTranscript_alice {n : ℕ} {O : Type*} (s : (Fin n → X) → Bool)
    (p₀ p₁ : Protocol (Fin n → X) (Fin n → Y) O) (D_u : PMF ((Fin n → X) × (Fin n → Y)))
    (j : Fin n) (x : X) (y : Y) :
    simTranscript (.alice s p₀ p₁) D_u j x y =
      ((condDist D_u (fun ω => ω.1 j) x).map fun ω => s ω.1).bind fun b =>
        if b then
          (simTranscript p₁ (condDist D_u (fun ω => s ω.1) true) j x y).map .aliceTrue
        else
          (simTranscript p₀ (condDist D_u (fun ω => s ω.1) false) j x y).map .aliceFalse := rfl

omit [Fintype X] [Fintype Y] in
@[simp]
theorem simTranscript_bob {n : ℕ} {O : Type*} (s : (Fin n → Y) → Bool)
    (p₀ p₁ : Protocol (Fin n → X) (Fin n → Y) O) (D_u : PMF ((Fin n → X) × (Fin n → Y)))
    (j : Fin n) (x : X) (y : Y) :
    simTranscript (.bob s p₀ p₁) D_u j x y =
      ((condDist D_u (fun ω => ω.2 j) y).map fun ω => s ω.2).bind fun b =>
        if b then
          (simTranscript p₁ (condDist D_u (fun ω => s ω.2) true) j x y).map .bobTrue
        else
          (simTranscript p₀ (condDist D_u (fun ω => s ω.2) false) j x y).map .bobFalse := rfl

/-- Exact per-step tree simulation KL divergence `simKL p D_u j`, recursively accumulating
`I(B_v; Y_j | X_j, v)` at Alice nodes and `I(B_v; X_j | Y_j, v)` at Bob nodes. -/
@[expose] def simKL {n : ℕ} {O : Type*} :
    Protocol (Fin n → X) (Fin n → Y) O →
    PMF ((Fin n → X) × (Fin n → Y)) → Fin n → ℝ
  | .output _, _, _ => 0
  | .alice s p₀ p₁, D_u, j =>
      condMutualInfo (D_u.map fun ω => (ω.1 j, ω.2 j, s ω.1)) +
        ((D_u.map fun ω => s ω.1) false).toReal *
          simKL p₀ (condDist D_u (fun ω => s ω.1) false) j +
        ((D_u.map fun ω => s ω.1) true).toReal *
          simKL p₁ (condDist D_u (fun ω => s ω.1) true) j
  | .bob s p₀ p₁, D_u, j =>
      condMutualInfo (D_u.map fun ω => (ω.2 j, ω.1 j, s ω.2)) +
        ((D_u.map fun ω => s ω.2) false).toReal *
          simKL p₀ (condDist D_u (fun ω => s ω.2) false) j +
        ((D_u.map fun ω => s ω.2) true).toReal *
          simKL p₁ (condDist D_u (fun ω => s ω.2) true) j

@[simp]
theorem simKL_output {n : ℕ} {O : Type*} (z : O)
    (D_u : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) :
    simKL (.output z) D_u j = 0 := rfl

@[simp]
theorem simKL_alice {n : ℕ} {O : Type*} (s : (Fin n → X) → Bool)
    (p₀ p₁ : Protocol (Fin n → X) (Fin n → Y) O) (D_u : PMF ((Fin n → X) × (Fin n → Y)))
    (j : Fin n) :
    simKL (.alice s p₀ p₁) D_u j =
      condMutualInfo (D_u.map fun ω => (ω.1 j, ω.2 j, s ω.1)) +
        ((D_u.map fun ω => s ω.1) false).toReal *
          simKL p₀ (condDist D_u (fun ω => s ω.1) false) j +
        ((D_u.map fun ω => s ω.1) true).toReal *
          simKL p₁ (condDist D_u (fun ω => s ω.1) true) j := rfl

@[simp]
theorem simKL_bob {n : ℕ} {O : Type*} (s : (Fin n → Y) → Bool)
    (p₀ p₁ : Protocol (Fin n → X) (Fin n → Y) O) (D_u : PMF ((Fin n → X) × (Fin n → Y)))
    (j : Fin n) :
    simKL (.bob s p₀ p₁) D_u j =
      condMutualInfo (D_u.map fun ω => (ω.2 j, ω.1 j, s ω.2)) +
        ((D_u.map fun ω => s ω.2) false).toReal *
          simKL p₀ (condDist D_u (fun ω => s ω.2) false) j +
        ((D_u.map fun ω => s ω.2) true).toReal *
          simKL p₁ (condDist D_u (fun ω => s ω.2) true) j := rfl

theorem simKL_nonneg {n : ℕ} {O : Type*} (p : Protocol (Fin n → X) (Fin n → Y) O)
    (D_u : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) :
    0 ≤ simKL p D_u j := by
  induction p generalizing D_u with
  | output _ => exact le_rfl
  | alice s p₀ p₁ ih₀ ih₁ =>
    unfold simKL
    have h0 := PMF.condMutualInfo_nonneg (D_u.map fun ω => (ω.1 j, ω.2 j, s ω.1))
    have h1 : 0 ≤ ((D_u.map fun ω => s ω.1) false).toReal *
        simKL p₀ (condDist D_u (fun ω => s ω.1) false) j :=
      mul_nonneg ENNReal.toReal_nonneg (ih₀ _)
    have h2 : 0 ≤ ((D_u.map fun ω => s ω.1) true).toReal *
        simKL p₁ (condDist D_u (fun ω => s ω.1) true) j :=
      mul_nonneg ENNReal.toReal_nonneg (ih₁ _)
    linarith
  | bob s p₀ p₁ ih₀ ih₁ =>
    unfold simKL
    have h0 := PMF.condMutualInfo_nonneg (D_u.map fun ω => (ω.2 j, ω.1 j, s ω.2))
    have h1 : 0 ≤ ((D_u.map fun ω => s ω.2) false).toReal *
        simKL p₀ (condDist D_u (fun ω => s ω.2) false) j :=
      mul_nonneg ENNReal.toReal_nonneg (ih₀ _)
    have h2 : 0 ≤ ((D_u.map fun ω => s ω.2) true).toReal *
        simKL p₁ (condDist D_u (fun ω => s ω.2) true) j :=
      mul_nonneg ENNReal.toReal_nonneg (ih₁ _)
    linarith

omit [Fintype X] [Fintype Y] in
theorem simTranscript_swap {n : ℕ} {O : Type*} (p : Protocol (Fin n → X) (Fin n → Y) O)
    (D : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) (x : X) (y : Y) :
    simTranscript p.swap (D.map (Equiv.prodComm _ _)) j y x =
      (simTranscript p D j x y).map ProtocolLeaf.swapLeaf := by
  induction p generalizing D with
  | output _ =>
    simp [Protocol.swap, simTranscript, PMF.map, PMF.pure_bind]
    rfl
  | alice s p₀ p₁ ih₀ ih₁ =>
    have hL : simTranscript (Protocol.alice s p₀ p₁).swap (D.map (Equiv.prodComm _ _)) j y x =
        ((condDist (D.map (Equiv.prodComm _ _)) (fun ω => ω.2 j) x).map fun ω => s ω.2).bind
          fun b => if b then
            (simTranscript p₁.swap (condDist (D.map (Equiv.prodComm _ _)) (fun ω => s ω.2) true)
              j y x).map .bobTrue
          else
            (simTranscript p₀.swap (condDist (D.map (Equiv.prodComm _ _)) (fun ω => s ω.2) false)
              j y x).map .bobFalse := rfl
    have hR : simTranscript (Protocol.alice s p₀ p₁) D j x y =
        ((condDist D (fun ω => ω.1 j) x).map fun ω => s ω.1).bind fun b =>
          if b then
            (simTranscript p₁ (condDist D (fun ω => s ω.1) true) j x y).map .aliceTrue
          else
            (simTranscript p₀ (condDist D (fun ω => s ω.1) false) j x y).map .aliceFalse := rfl
    rw [hL, hR, PMF.map_bind]
    have hcond1 : (condDist (D.map (Equiv.prodComm _ _)) (fun ω => ω.2 j) x).map (fun ω => s ω.2) =
        (condDist D (fun ω => ω.1 j) x).map fun ω => s ω.1 := by
      rw [condDist_map_equiv (Equiv.prodComm _ _) D (fun ω => ω.2 j) x, PMF.map_comp]
      rfl
    rw [hcond1]
    congr 1; funext b
    have hcondb : condDist (D.map (Equiv.prodComm _ _)) (fun ω => s ω.2) b =
        (condDist D (fun ω => s ω.1) b).map (Equiv.prodComm _ _) :=
      condDist_map_equiv (Equiv.prodComm _ _) D (fun ω => s ω.2) b
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, hcondb, ih₀]
      exact (PMF.map_comp ProtocolLeaf.swapLeaf _ ProtocolLeaf.bobFalse).trans
        ((congrArg (fun f => PMF.map f _) (funext fun _ => rfl)).trans
          (PMF.map_comp ProtocolLeaf.aliceFalse _ ProtocolLeaf.swapLeaf).symm)
    | true =>
      simp only [↓reduceIte, hcondb, ih₁]
      exact (PMF.map_comp ProtocolLeaf.swapLeaf _ ProtocolLeaf.bobTrue).trans
        ((congrArg (fun f => PMF.map f _) (funext fun _ => rfl)).trans
          (PMF.map_comp ProtocolLeaf.aliceTrue _ ProtocolLeaf.swapLeaf).symm)
  | bob s p₀ p₁ ih₀ ih₁ =>
    have hL : simTranscript (Protocol.bob s p₀ p₁).swap (D.map (Equiv.prodComm _ _)) j y x =
        ((condDist (D.map (Equiv.prodComm _ _)) (fun ω => ω.1 j) y).map fun ω => s ω.1).bind
          fun b => if b then
            (simTranscript p₁.swap (condDist (D.map (Equiv.prodComm _ _)) (fun ω => s ω.1) true)
              j y x).map .aliceTrue
          else
            (simTranscript p₀.swap (condDist (D.map (Equiv.prodComm _ _)) (fun ω => s ω.1) false)
              j y x).map .aliceFalse := rfl
    have hR : simTranscript (Protocol.bob s p₀ p₁) D j x y =
        ((condDist D (fun ω => ω.2 j) y).map fun ω => s ω.2).bind fun b =>
          if b then
            (simTranscript p₁ (condDist D (fun ω => s ω.2) true) j x y).map .bobTrue
          else
            (simTranscript p₀ (condDist D (fun ω => s ω.2) false) j x y).map .bobFalse := rfl
    rw [hL, hR, PMF.map_bind]
    have hcond1 : (condDist (D.map (Equiv.prodComm _ _)) (fun ω => ω.1 j) y).map (fun ω => s ω.1) =
        (condDist D (fun ω => ω.2 j) y).map fun ω => s ω.2 := by
      rw [condDist_map_equiv (Equiv.prodComm _ _) D (fun ω => ω.1 j) y, PMF.map_comp]
      rfl
    rw [hcond1]
    congr 1; funext b
    have hcondb : condDist (D.map (Equiv.prodComm _ _)) (fun ω => s ω.1) b =
        (condDist D (fun ω => s ω.2) b).map (Equiv.prodComm _ _) :=
      condDist_map_equiv (Equiv.prodComm _ _) D (fun ω => s ω.1) b
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, hcondb, ih₀]
      exact (PMF.map_comp ProtocolLeaf.swapLeaf _ ProtocolLeaf.aliceFalse).trans
        ((congrArg (fun f => PMF.map f _) (funext fun _ => rfl)).trans
          (PMF.map_comp ProtocolLeaf.bobFalse _ ProtocolLeaf.swapLeaf).symm)
    | true =>
      simp only [↓reduceIte, hcondb, ih₁]
      exact (PMF.map_comp ProtocolLeaf.swapLeaf _ ProtocolLeaf.aliceTrue).trans
        ((congrArg (fun f => PMF.map f _) (funext fun _ => rfl)).trans
          (PMF.map_comp ProtocolLeaf.bobTrue _ ProtocolLeaf.swapLeaf).symm)

theorem simKL_swap {n : ℕ} {O : Type*} (p : Protocol (Fin n → X) (Fin n → Y) O)
    (D : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) :
    simKL p.swap (D.map (Equiv.prodComm _ _)) j = simKL p D j := by
  induction p generalizing D with
  | output _ => rfl
  | alice s p₀ p₁ ih₀ ih₁ =>
    simp only [Protocol.swap, simKL]
    have hmap : ((D.map (Equiv.prodComm _ _)).map fun ω => (ω.2 j, ω.1 j, s ω.2)) =
        D.map fun ω => (ω.1 j, ω.2 j, s ω.1) := by rw [PMF.map_comp]; rfl
    have hbit : ((D.map (Equiv.prodComm _ _)).map fun ω => s ω.2) = D.map fun ω => s ω.1 := by
      rw [PMF.map_comp]; rfl
    have hc0 : condDist (D.map (Equiv.prodComm _ _)) (fun ω => s ω.2) false =
        (condDist D (fun ω => s ω.1) false).map (Equiv.prodComm _ _) :=
      condDist_map_equiv (Equiv.prodComm _ _) D (fun ω => s ω.2) false
    have hc1 : condDist (D.map (Equiv.prodComm _ _)) (fun ω => s ω.2) true =
        (condDist D (fun ω => s ω.1) true).map (Equiv.prodComm _ _) :=
      condDist_map_equiv (Equiv.prodComm _ _) D (fun ω => s ω.2) true
    rw [hmap, hbit, hc0, hc1, ih₀, ih₁]
  | bob s p₀ p₁ ih₀ ih₁ =>
    simp only [Protocol.swap, simKL]
    have hmap : ((D.map (Equiv.prodComm _ _)).map fun ω => (ω.1 j, ω.2 j, s ω.1)) =
        D.map fun ω => (ω.2 j, ω.1 j, s ω.2) := by rw [PMF.map_comp]; rfl
    have hbit : ((D.map (Equiv.prodComm _ _)).map fun ω => s ω.1) = D.map fun ω => s ω.2 := by
      rw [PMF.map_comp]; rfl
    have hc0 : condDist (D.map (Equiv.prodComm _ _)) (fun ω => s ω.1) false =
        (condDist D (fun ω => s ω.2) false).map (Equiv.prodComm _ _) :=
      condDist_map_equiv (Equiv.prodComm _ _) D (fun ω => s ω.1) false
    have hc1 : condDist (D.map (Equiv.prodComm _ _)) (fun ω => s ω.1) true =
        (condDist D (fun ω => s ω.2) true).map (Equiv.prodComm _ _) :=
      condDist_map_equiv (Equiv.prodComm _ _) D (fun ω => s ω.1) true
    rw [hmap, hbit, hc0, hc1, ih₀, ih₁]

omit [Fintype X] [Fintype Y] in
/-- Support inclusion: every leaf reachable under `D_u | (X_j = x, Y_j = y)` has positive weight
under `simTranscript p D_u j x y`. -/
theorem support_runLeaf_subset_simTranscript {n : ℕ} {O : Type*}
    (p : Protocol (Fin n → X) (Fin n → Y) O)
    (D_u : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n)
    {x : X} {y : Y} (hxy : (x, y) ∈ (D_u.map fun ω => (ω.1 j, ω.2 j)).support) :
    ((condDist D_u (fun ω => (ω.1 j, ω.2 j)) (x, y)).map
      fun ω => ProtocolLeaf.runLeaf p ω.1 ω.2).support ⊆
      (simTranscript p D_u j x y).support := by
  classical
  induction p generalizing D_u with
  | output _ =>
    intro l _; cases l; simp [simTranscript]
  | alice s p₀ p₁ ih₀ ih₁ =>
    intro l hl
    rw [PMF.mem_support_map_iff] at hl
    obtain ⟨ω, hω, rfl⟩ := hl
    have hcf : (D_u.map fun ω => (ω.1 j, ω.2 j)) (x, y) ≠ 0 := (PMF.mem_support_iff _ _).mp hxy
    have hω_supp : ω ∈ D_u.support ∧ ω.1 j = x ∧ ω.2 j = y := by
      have h1 := hω
      rw [PMF.mem_support_iff, condDist_eq_conditionalSnd,
        PMF.conditionalSnd_map_prodMk_apply _ _ hcf] at h1
      by_cases heq : (ω.1 j, ω.2 j) = (x, y)
      · obtain ⟨hx, hy⟩ := Prod.mk.inj heq
        refine ⟨?_, hx, hy⟩
        rw [PMF.mem_support_iff]; intro h0; simp [heq, h0] at h1
      · simp [heq] at h1
    have hx_supp : x ∈ (D_u.map fun ω => ω.1 j).support :=
      (PMF.mem_support_map_iff _ _ _).mpr ⟨ω, hω_supp.1, hω_supp.2.1⟩
    have hbx_supp : s ω.1 ∈ ((condDist D_u (fun ω => ω.1 j) x).map fun ω => s ω.1).support := by
      rw [PMF.mem_support_map_iff]
      refine ⟨ω, ?_, rfl⟩
      rw [PMF.mem_support_iff, condDist_eq_conditionalSnd,
        PMF.conditionalSnd_map_prodMk_apply _ _ ((PMF.mem_support_iff _ _).mp hx_supp)]
      simp only [hω_supp.2.1, ↓reduceIte]
      exact ENNReal.div_ne_zero.mpr ⟨(PMF.mem_support_iff _ _).mp hω_supp.1, PMF.apply_ne_top _ _⟩
    have hb_supp : s ω.1 ∈ (D_u.map fun ω => s ω.1).support :=
      (PMF.mem_support_map_iff _ _ _).mpr ⟨ω, hω_supp.1, rfl⟩
    have hω_cond : ω ∈ (condDist D_u (fun ω => s ω.1) (s ω.1)).support := by
      rw [PMF.mem_support_iff, condDist_eq_conditionalSnd,
        PMF.conditionalSnd_map_prodMk_apply _ _ ((PMF.mem_support_iff _ _).mp hb_supp)]
      simp only [↓reduceIte]
      exact ENNReal.div_ne_zero.mpr ⟨(PMF.mem_support_iff _ _).mp hω_supp.1, PMF.apply_ne_top _ _⟩
    have hxy_b : (x, y) ∈ ((condDist D_u (fun ω => s ω.1) (s ω.1)).map
        fun ω => (ω.1 j, ω.2 j)).support :=
      (PMF.mem_support_map_iff _ _ _).mpr ⟨ω, hω_cond, Prod.ext hω_supp.2.1 hω_supp.2.2⟩
    unfold simTranscript
    rw [PMF.mem_support_bind_iff]
    refine ⟨s ω.1, hbx_supp, ?_⟩
    cases hs : s ω.1 with
    | false =>
      simp only [ProtocolLeaf.runLeaf_alice, hs, Bool.false_eq_true, ↓reduceIte]
      rw [PMF.mem_support_map_iff]
      refine ⟨ProtocolLeaf.runLeaf p₀ ω.1 ω.2, ?_, rfl⟩
      apply ih₀ (condDist D_u (fun ω => s ω.1) false) (by simpa [hs] using hxy_b)
      rw [PMF.mem_support_map_iff]
      refine ⟨ω, ?_, rfl⟩
      rw [PMF.mem_support_iff, condDist_eq_conditionalSnd, PMF.conditionalSnd_map_prodMk_apply _ _
        ((PMF.mem_support_iff _ _).mp (by simpa [hs] using hxy_b))]
      simp only [hω_supp.2.1, hω_supp.2.2, ↓reduceIte]
      exact ENNReal.div_ne_zero.mpr
        ⟨(PMF.mem_support_iff _ _).mp (by simpa [hs] using hω_cond), PMF.apply_ne_top _ _⟩
    | true =>
      simp only [ProtocolLeaf.runLeaf_alice, hs, ↓reduceIte]
      rw [PMF.mem_support_map_iff]
      refine ⟨ProtocolLeaf.runLeaf p₁ ω.1 ω.2, ?_, rfl⟩
      apply ih₁ (condDist D_u (fun ω => s ω.1) true) (by simpa [hs] using hxy_b)
      rw [PMF.mem_support_map_iff]
      refine ⟨ω, ?_, rfl⟩
      rw [PMF.mem_support_iff, condDist_eq_conditionalSnd, PMF.conditionalSnd_map_prodMk_apply _ _
        ((PMF.mem_support_iff _ _).mp (by simpa [hs] using hxy_b))]
      simp only [hω_supp.2.1, hω_supp.2.2, ↓reduceIte]
      exact ENNReal.div_ne_zero.mpr
        ⟨(PMF.mem_support_iff _ _).mp (by simpa [hs] using hω_cond), PMF.apply_ne_top _ _⟩
  | bob s p₀ p₁ ih₀ ih₁ =>
    intro l hl
    rw [PMF.mem_support_map_iff] at hl
    obtain ⟨ω, hω, rfl⟩ := hl
    have hcf : (D_u.map fun ω => (ω.1 j, ω.2 j)) (x, y) ≠ 0 := (PMF.mem_support_iff _ _).mp hxy
    have hω_supp : ω ∈ D_u.support ∧ ω.1 j = x ∧ ω.2 j = y := by
      have h1 := hω
      rw [PMF.mem_support_iff, condDist_eq_conditionalSnd,
        PMF.conditionalSnd_map_prodMk_apply _ _ hcf] at h1
      by_cases heq : (ω.1 j, ω.2 j) = (x, y)
      · obtain ⟨hx, hy⟩ := Prod.mk.inj heq
        refine ⟨?_, hx, hy⟩
        rw [PMF.mem_support_iff]; intro h0; simp [heq, h0] at h1
      · simp [heq] at h1
    have hy_supp : y ∈ (D_u.map fun ω => ω.2 j).support :=
      (PMF.mem_support_map_iff _ _ _).mpr ⟨ω, hω_supp.1, hω_supp.2.2⟩
    have hby_supp : s ω.2 ∈ ((condDist D_u (fun ω => ω.2 j) y).map fun ω => s ω.2).support := by
      rw [PMF.mem_support_map_iff]
      refine ⟨ω, ?_, rfl⟩
      rw [PMF.mem_support_iff, condDist_eq_conditionalSnd,
        PMF.conditionalSnd_map_prodMk_apply _ _ ((PMF.mem_support_iff _ _).mp hy_supp)]
      simp only [hω_supp.2.2, ↓reduceIte]
      exact ENNReal.div_ne_zero.mpr ⟨(PMF.mem_support_iff _ _).mp hω_supp.1, PMF.apply_ne_top _ _⟩
    have hb_supp : s ω.2 ∈ (D_u.map fun ω => s ω.2).support :=
      (PMF.mem_support_map_iff _ _ _).mpr ⟨ω, hω_supp.1, rfl⟩
    have hω_cond : ω ∈ (condDist D_u (fun ω => s ω.2) (s ω.2)).support := by
      rw [PMF.mem_support_iff, condDist_eq_conditionalSnd,
        PMF.conditionalSnd_map_prodMk_apply _ _ ((PMF.mem_support_iff _ _).mp hb_supp)]
      simp only [↓reduceIte]
      exact ENNReal.div_ne_zero.mpr ⟨(PMF.mem_support_iff _ _).mp hω_supp.1, PMF.apply_ne_top _ _⟩
    have hxy_b : (x, y) ∈ ((condDist D_u (fun ω => s ω.2) (s ω.2)).map
        fun ω => (ω.1 j, ω.2 j)).support :=
      (PMF.mem_support_map_iff _ _ _).mpr ⟨ω, hω_cond, Prod.ext hω_supp.2.1 hω_supp.2.2⟩
    unfold simTranscript
    rw [PMF.mem_support_bind_iff]
    refine ⟨s ω.2, hby_supp, ?_⟩
    cases hs : s ω.2 with
    | false =>
      simp only [ProtocolLeaf.runLeaf_bob, hs, Bool.false_eq_true, ↓reduceIte]
      rw [PMF.mem_support_map_iff]
      refine ⟨ProtocolLeaf.runLeaf p₀ ω.1 ω.2, ?_, rfl⟩
      apply ih₀ (condDist D_u (fun ω => s ω.2) false) (by simpa [hs] using hxy_b)
      rw [PMF.mem_support_map_iff]
      refine ⟨ω, ?_, rfl⟩
      rw [PMF.mem_support_iff, condDist_eq_conditionalSnd, PMF.conditionalSnd_map_prodMk_apply _ _
        ((PMF.mem_support_iff _ _).mp (by simpa [hs] using hxy_b))]
      simp only [hω_supp.2.1, hω_supp.2.2, ↓reduceIte]
      exact ENNReal.div_ne_zero.mpr
        ⟨(PMF.mem_support_iff _ _).mp (by simpa [hs] using hω_cond), PMF.apply_ne_top _ _⟩
    | true =>
      simp only [ProtocolLeaf.runLeaf_bob, hs, ↓reduceIte]
      rw [PMF.mem_support_map_iff]
      refine ⟨ProtocolLeaf.runLeaf p₁ ω.1 ω.2, ?_, rfl⟩
      apply ih₁ (condDist D_u (fun ω => s ω.2) true) (by simpa [hs] using hxy_b)
      rw [PMF.mem_support_map_iff]
      refine ⟨ω, ?_, rfl⟩
      rw [PMF.mem_support_iff, condDist_eq_conditionalSnd, PMF.conditionalSnd_map_prodMk_apply _ _
        ((PMF.mem_support_iff _ _).mp (by simpa [hs] using hxy_b))]
      simp only [hω_supp.2.1, hω_supp.2.2, ↓reduceIte]
      exact ENNReal.div_ne_zero.mpr
        ⟨(PMF.mem_support_iff _ _).mp (by simpa [hs] using hω_cond), PMF.apply_ne_top _ _⟩

private theorem expected_klBits_simTranscript_swap_eq {n : ℕ} {O : Type*}
    (p : Protocol (Fin n → X) (Fin n → Y) O) (D : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) :
    (∑ yx : Y × X, (((D.map (Equiv.prodComm _ _)).map fun ω => (ω.1 j, ω.2 j)) yx).toReal *
      klBits ((condDist (D.map (Equiv.prodComm _ _)) (fun ω => (ω.1 j, ω.2 j)) yx).map
        fun ω => ProtocolLeaf.runLeaf p.swap ω.1 ω.2)
        (simTranscript p.swap (D.map (Equiv.prodComm _ _)) j yx.1 yx.2)) =
    ∑ xy : X × Y, ((D.map fun ω => (ω.1 j, ω.2 j)) xy).toReal *
      klBits ((condDist D (fun ω => (ω.1 j, ω.2 j)) xy).map
        fun ω => ProtocolLeaf.runLeaf p ω.1 ω.2) (simTranscript p D j xy.1 xy.2) := by
  rw [← Fintype.sum_equiv (Equiv.prodComm X Y) _ _ (fun xy => ?_)]
  have hwt : ((D.map (Equiv.prodComm _ _)).map fun ω => (ω.1 j, ω.2 j)) (xy.2, xy.1) =
      (D.map fun ω => (ω.1 j, ω.2 j)) xy := by
    classical
    rw [PMF.map_comp, PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype]
    refine Finset.sum_congr rfl fun ω _ => ?_
    have : ((xy.2, xy.1) = (ω.2 j, ω.1 j)) ↔ (xy = (ω.1 j, ω.2 j)) := by
      rcases xy with ⟨x, y⟩; simp [Prod.mk.injEq, and_comm]
    simp [this]
  have hcond : condDist (D.map (Equiv.prodComm _ _)) (fun ω => (ω.1 j, ω.2 j)) (xy.2, xy.1) =
      (condDist D (fun ω => (ω.1 j, ω.2 j)) xy).map (Equiv.prodComm _ _) := by
    rw [condDist_map_equiv (Equiv.prodComm _ _) D (fun ω => (ω.1 j, ω.2 j)) (xy.2, xy.1)]
    congr 1
    ext ω
    classical
    have hEq : condDist D (fun ω => (ω.2 j, ω.1 j)) (xy.2, xy.1) =
        condDist D (fun ω => (ω.1 j, ω.2 j)) xy := by
      have h1 : (D.map fun ω => ((ω.2 j, ω.1 j), ω)) =
          (D.map fun ω => ((ω.1 j, ω.2 j), ω)).map (Prod.map (Equiv.prodComm X Y) id) := by
        rw [PMF.map_comp]; rfl
      by_cases hxy : xy ∈ (D.map fun ω => (ω.1 j, ω.2 j)).support
      · have hxy' : (xy.2, xy.1) ∈ (D.map fun ω => (ω.2 j, ω.1 j)).support := by
          rw [PMF.mem_support_map_iff] at hxy ⊢
          obtain ⟨ω', hω', hEq'⟩ := hxy
          exact ⟨ω', hω', Prod.ext (congrArg Prod.snd hEq') (congrArg Prod.fst hEq')⟩
        ext ω'
        rw [condDist_eq_conditionalSnd, condDist_eq_conditionalSnd]
        rw [PMF.conditionalSnd_map_prodMk_apply _ _ ((PMF.mem_support_iff _ _).mp hxy') ω',
          PMF.conditionalSnd_map_prodMk_apply _ _ ((PMF.mem_support_iff _ _).mp hxy) ω']
        have hdm : (D.map fun ω => (ω.2 j, ω.1 j)) (xy.2, xy.1) =
            (D.map fun ω => (ω.1 j, ω.2 j)) xy := by
          simpa [PMF.map_comp] using hwt
        have hiff : ((ω'.2 j, ω'.1 j) = (xy.2, xy.1)) ↔ ((ω'.1 j, ω'.2 j) = xy) := by
          rcases xy with ⟨x, y⟩; simp [Prod.mk.injEq, and_comm]
        simp [hdm, hiff]
      · have hxy' : (xy.2, xy.1) ∉ (D.map fun ω => (ω.2 j, ω.1 j)).support := by
          intro hm
          rw [PMF.mem_support_map_iff] at hm
          obtain ⟨ω', hω', hEq'⟩ := hm
          exact hxy ((PMF.mem_support_map_iff _ _ _).mpr
            ⟨ω', hω', Prod.ext (congrArg Prod.snd hEq') (congrArg Prod.fst hEq')⟩)
        rw [condDist_eq_conditionalSnd, condDist_eq_conditionalSnd]
        rw [conditionalSnd_of_notMem_support _ (by rw [PMF.map_comp]; exact hxy'),
          conditionalSnd_of_notMem_support _ (by rw [PMF.map_comp]; exact hxy)]
        simp [PMF.map_comp]
        rfl
    change condDist D (fun ω => (ω.2 j, ω.1 j)) (xy.2, xy.1) ω = _
    rw [hEq]
  have hrun : ((condDist (D.map (Equiv.prodComm _ _)) (fun ω => (ω.1 j, ω.2 j)) (xy.2, xy.1)).map
      fun ω => ProtocolLeaf.runLeaf p.swap ω.1 ω.2) =
      ((condDist D (fun ω => (ω.1 j, ω.2 j)) xy).map
        fun ω => ProtocolLeaf.runLeaf p ω.1 ω.2).map (ProtocolLeaf.swapEquiv p) := by
    rw [hcond, PMF.map_comp, PMF.map_comp]
    congr 1; funext ω
    exact (ProtocolLeaf.swapLeaf_runLeaf p ω.1 ω.2).symm
  have hsim : simTranscript p.swap (D.map (Equiv.prodComm _ _)) j xy.2 xy.1 =
      (simTranscript p D j xy.1 xy.2).map (ProtocolLeaf.swapEquiv p) :=
    simTranscript_swap p D j xy.1 xy.2
  simp only [Equiv.prodComm_apply, Prod.swap, hwt, hrun, hsim, klBits_map_equiv]

private theorem sum_mul_log_prod_eq {L : Type*} [Fintype L] (pB qB : ℝ) (pL qL : PMF L)
    (hpB : 0 ≤ pB) (hqB : 0 ≤ qB) (hpq : pB ≠ 0 → qB ≠ 0) (hsub : pB ≠ 0 →
      pL.support ⊆ qL.support) :
    ∑ l : L, (pB * (pL l).toReal) *
        Real.log ((pB * (pL l).toReal) / (qB * (qL l).toReal)) =
      pB * Real.log (pB / qB) +
      pB * ∑ l : L, (pL l).toReal * Real.log ((pL l).toReal / (qL l).toReal) := by
  by_cases hp0 : pB = 0
  · simp [hp0]
  · have hpB_pos : 0 < pB := lt_of_le_of_ne hpB (Ne.symm hp0)
    have hqB_pos : 0 < qB := lt_of_le_of_ne hqB (Ne.symm (hpq hp0))
    have ht : ∀ l : L,
        (pB * (pL l).toReal) * Real.log ((pB * (pL l).toReal) / (qB * (qL l).toReal)) =
          pB * (pL l).toReal * Real.log (pB / qB) +
          pB * ((pL l).toReal * Real.log ((pL l).toReal / (qL l).toReal)) := by
      intro l
      by_cases hl : l ∈ pL.support
      · have hpl : 0 < (pL l).toReal :=
          ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp hl) (PMF.apply_ne_top _ _)
        have hql : 0 < (qL l).toReal :=
          ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp (hsub hp0 hl))
            (PMF.apply_ne_top _ _)
        rw [mul_div_mul_comm, Real.log_mul (div_pos hpB_pos hqB_pos).ne'
          (div_pos hpl hql).ne']
        ring
      · have h0 : pL l = 0 := (PMF.apply_eq_zero_iff _ _).mpr hl; simp [h0]
    simp_rw [ht, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    rw [← Finset.sum_mul, ← Finset.mul_sum, PMF.sum_toReal, mul_one]

private theorem expected_klBits_simTranscript_alice_step {n : ℕ} {O : Type*}
    (s : (Fin n → X) → Bool) (p₀ p₁ : Protocol (Fin n → X) (Fin n → Y) O) (j : Fin n)
    (ih₀ : ∀ D₀ : PMF ((Fin n → X) × (Fin n → Y)),
      ∑ xy : X × Y, ((D₀.map fun ω => (ω.1 j, ω.2 j)) xy).toReal *
        klBits ((condDist D₀ (fun ω => (ω.1 j, ω.2 j)) xy).map
          fun ω => ProtocolLeaf.runLeaf p₀ ω.1 ω.2) (simTranscript p₀ D₀ j xy.1 xy.2) =
        simKL p₀ D₀ j)
    (ih₁ : ∀ D₁ : PMF ((Fin n → X) × (Fin n → Y)),
      ∑ xy : X × Y, ((D₁.map fun ω => (ω.1 j, ω.2 j)) xy).toReal *
        klBits ((condDist D₁ (fun ω => (ω.1 j, ω.2 j)) xy).map
          fun ω => ProtocolLeaf.runLeaf p₁ ω.1 ω.2) (simTranscript p₁ D₁ j xy.1 xy.2) =
        simKL p₁ D₁ j)
    (D_u : PMF ((Fin n → X) × (Fin n → Y))) :
    ∑ xy : X × Y, ((D_u.map fun ω => (ω.1 j, ω.2 j)) xy).toReal *
      klBits ((condDist D_u (fun ω => (ω.1 j, ω.2 j)) xy).map
        fun ω => ProtocolLeaf.runLeaf (.alice s p₀ p₁) ω.1 ω.2)
        (simTranscript (.alice s p₀ p₁) D_u j xy.1 xy.2) =
      simKL (.alice s p₀ p₁) D_u j := by
  classical
  let firstBit : ProtocolLeaf (.alice s p₀ p₁) → Bool
    | .aliceFalse _ => false
    | .aliceTrue _ => true
  have hbit_run : ∀ ω : (Fin n → X) × (Fin n → Y),
      firstBit (ProtocolLeaf.runLeaf (.alice s p₀ p₁) ω.1 ω.2) = s ω.1 := fun ω => by
    simp only [ProtocolLeaf.runLeaf_alice]; cases s ω.1 <;> rfl
  set D₀ := condDist D_u (fun ω => s ω.1) false
  set D₁ := condDist D_u (fun ω => s ω.1) true
  have hcond_chain : ∀ (xy : X × Y) (b : Bool),
      (D_u.map fun ω => (ω.1 j, ω.2 j)) xy *
        ((condDist D_u (fun ω => (ω.1 j, ω.2 j)) xy).map fun ω => s ω.1) b =
      (D_u.map fun ω => s ω.1) b *
        ((condDist D_u (fun ω => s ω.1) b).map fun ω => (ω.1 j, ω.2 j)) xy := by
    intro xy b
    have hL : (D_u.map fun ω => (ω.1 j, ω.2 j)) xy *
        ((condDist D_u (fun ω => (ω.1 j, ω.2 j)) xy).map fun ω => s ω.1) b =
        (D_u.map fun ω => ((ω.1 j, ω.2 j), s ω.1)) (xy, b) := by
      by_cases hxy : xy ∈ (D_u.map fun ω => (ω.1 j, ω.2 j)).support
      · rw [condDist_map_eq_conditionalSnd D_u _ _ hxy]
        have hfst : ((D_u.map fun ω => ((ω.1 j, ω.2 j), s ω.1)).map Prod.fst) =
            D_u.map fun ω => (ω.1 j, ω.2 j) := by rw [PMF.map_comp]; rfl
        rw [← hfst, PMF.marginal_mul_conditionalSnd]
      · have h0 : (D_u.map fun ω => (ω.1 j, ω.2 j)) xy = 0 := (PMF.apply_eq_zero_iff _ _).mpr hxy
        rw [h0, zero_mul]; symm
        rw [PMF.apply_eq_zero_iff, PMF.mem_support_map_iff]
        rintro ⟨ω, hω, hEq⟩
        exact hxy ((PMF.mem_support_map_iff _ _ _).mpr ⟨ω, hω, (Prod.mk.inj hEq).1⟩)
    have hR : (D_u.map fun ω => s ω.1) b *
        ((condDist D_u (fun ω => s ω.1) b).map fun ω => (ω.1 j, ω.2 j)) xy =
        (D_u.map fun ω => (s ω.1, (ω.1 j, ω.2 j))) (b, xy) := by
      by_cases hb : b ∈ (D_u.map fun ω => s ω.1).support
      · rw [condDist_map_eq_conditionalSnd D_u _ _ hb]
        have hfst : ((D_u.map fun ω => (s ω.1, (ω.1 j, ω.2 j))).map Prod.fst) =
            D_u.map fun ω => s ω.1 := by rw [PMF.map_comp]; rfl
        rw [← hfst, PMF.marginal_mul_conditionalSnd]
      · have h0 : (D_u.map fun ω => s ω.1) b = 0 := (PMF.apply_eq_zero_iff _ _).mpr hb
        rw [h0, zero_mul]; symm
        rw [PMF.apply_eq_zero_iff, PMF.mem_support_map_iff]
        rintro ⟨ω, hω, hEq⟩
        exact hb ((PMF.mem_support_map_iff _ _ _).mpr ⟨ω, hω, (Prod.mk.inj hEq).1⟩)
    rw [hL, hR, PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype]
    refine Finset.sum_congr rfl fun ω _ => ?_
    have : ((xy, b) = ((ω.1 j, ω.2 j), s ω.1)) ↔ ((b, xy) = (s ω.1, (ω.1 j, ω.2 j))) := by
      simp [Prod.mk.injEq, and_comm]
    simp [this]
  have hsplit_xy : ∀ xy : X × Y,
      ((D_u.map fun ω => (ω.1 j, ω.2 j)) xy).toReal *
        klBits ((condDist D_u (fun ω => (ω.1 j, ω.2 j)) xy).map
          fun ω => ProtocolLeaf.runLeaf (.alice s p₀ p₁) ω.1 ω.2)
          (simTranscript (.alice s p₀ p₁) D_u j xy.1 xy.2) =
      ((D_u.map fun ω => (ω.1 j, ω.2 j)) xy).toReal *
        klBits ((condDist D_u (fun ω => (ω.1 j, ω.2 j)) xy).map fun ω => s ω.1)
          ((condDist D_u (fun ω => ω.1 j) xy.1).map fun ω => s ω.1) +
      ((D_u.map fun ω => s ω.1) false).toReal *
        ((D₀.map fun ω => (ω.1 j, ω.2 j)) xy).toReal *
        klBits ((condDist D₀ (fun ω => (ω.1 j, ω.2 j)) xy).map
          fun ω => ProtocolLeaf.runLeaf p₀ ω.1 ω.2) (simTranscript p₀ D₀ j xy.1 xy.2) +
      ((D_u.map fun ω => s ω.1) true).toReal *
        ((D₁.map fun ω => (ω.1 j, ω.2 j)) xy).toReal *
        klBits ((condDist D₁ (fun ω => (ω.1 j, ω.2 j)) xy).map
          fun ω => ProtocolLeaf.runLeaf p₁ ω.1 ω.2) (simTranscript p₁ D₁ j xy.1 xy.2) := by
    intro xy
    by_cases hxy : xy ∈ (D_u.map fun ω => (ω.1 j, ω.2 j)).support
    · set Pxy := (condDist D_u (fun ω => (ω.1 j, ω.2 j)) xy).map
          fun ω => ProtocolLeaf.runLeaf (.alice s p₀ p₁) ω.1 ω.2
      set Qxy := simTranscript (.alice s p₀ p₁) D_u j xy.1 xy.2
      have hP_branch : ∀ (b : Bool) (pb : Protocol (Fin n → X) (Fin n → Y) O)
          (mkL : ProtocolLeaf pb → ProtocolLeaf (.alice s p₀ p₁)),
          (∀ l, firstBit (mkL l) = b) →
          (∀ (ω : (Fin n → X) × (Fin n → Y)) (l : ProtocolLeaf pb),
            mkL l = ProtocolLeaf.runLeaf (.alice s p₀ p₁) ω.1 ω.2 ↔
              s ω.1 = b ∧ ProtocolLeaf.runLeaf pb ω.1 ω.2 = l) →
          ∀ l : ProtocolLeaf pb,
            Pxy (mkL l) =
              ((condDist D_u (fun ω => (ω.1 j, ω.2 j)) xy).map fun ω => s ω.1) b *
                ((condDist (condDist D_u (fun ω => s ω.1) b) (fun ω => (ω.1 j, ω.2 j)) xy).map
                  fun ω => ProtocolLeaf.runLeaf pb ω.1 ω.2) l := by
        intro b pb mkL hfb hiff l
        by_cases hb : b ∈ ((condDist D_u (fun ω => (ω.1 j, ω.2 j)) xy).map fun ω => s ω.1).support
        · have hDb_pos : (D_u.map fun ω => s ω.1) b ≠ 0 := by
            intro h0; have hc := hcond_chain xy b; rw [h0, zero_mul] at hc
            rcases mul_eq_zero.mp hc with h1 | h2
            · exact (PMF.mem_support_iff _ _).mp hxy h1
            · exact (PMF.mem_support_iff _ _).mp hb h2
          have hDbxy_pos : ((condDist D_u (fun ω => s ω.1) b).map
              fun ω => (ω.1 j, ω.2 j)) xy ≠ 0 := by
            intro h0; have hc := hcond_chain xy b; rw [h0, mul_zero] at hc
            rcases mul_eq_zero.mp hc with h1 | h2
            · exact (PMF.mem_support_iff _ _).mp hxy h1
            · exact (PMF.mem_support_iff _ _).mp hb h2
          have hDxy_pos : (D_u.map fun ω => (ω.1 j, ω.2 j)) xy ≠ 0 :=
            (PMF.mem_support_iff _ _).mp hxy
          have hmul : (D_u.map fun ω => (ω.1 j, ω.2 j)) xy * Pxy (mkL l) =
              (D_u.map fun ω => (ω.1 j, ω.2 j)) xy *
                (((condDist D_u (fun ω => (ω.1 j, ω.2 j)) xy).map fun ω => s ω.1) b *
                  ((condDist (condDist D_u (fun ω => s ω.1) b) (fun ω => (ω.1 j, ω.2 j)) xy).map
                    fun ω => ProtocolLeaf.runLeaf pb ω.1 ω.2) l) := by
            rw [← mul_assoc, hcond_chain xy b, mul_assoc]
            have hL' : (D_u.map fun ω => (ω.1 j, ω.2 j)) xy * Pxy (mkL l) =
                ∑ ω : (Fin n → X) × (Fin n → Y),
                  if (ω.1 j, ω.2 j) = xy ∧ s ω.1 = b ∧
                      ProtocolLeaf.runLeaf pb ω.1 ω.2 = l then D_u ω else 0 := by
              conv_lhs =>
                enter [2]
                dsimp only [Pxy]
                rw [PMF.map_apply, tsum_fintype]
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun ω _ => ?_
              rw [condDist_eq_conditionalSnd, PMF.conditionalSnd_map_prodMk_apply D_u _ hDxy_pos ω]
              by_cases h1 : (ω.1 j, ω.2 j) = xy <;>
              by_cases h2 : s ω.1 = b ∧ ProtocolLeaf.runLeaf pb ω.1 ω.2 = l
              · simp only [(hiff ω l).mpr h2, h1, h2, and_self, ↓reduceIte]
                rw [ENNReal.mul_div_cancel hDxy_pos (PMF.apply_ne_top _ _)]
              · have hne : mkL l ≠ ProtocolLeaf.runLeaf (.alice s p₀ p₁) ω.1 ω.2 :=
                  mt (hiff ω l).mp h2
                simp only [hne, h1, h2, and_false, ↓reduceIte, mul_zero]
              · simp [h1]
              · simp [h1]
            have hR' : (D_u.map fun ω => s ω.1) b *
                (((condDist D_u (fun ω => s ω.1) b).map fun ω => (ω.1 j, ω.2 j)) xy *
                  ((condDist (condDist D_u (fun ω => s ω.1) b) (fun ω => (ω.1 j, ω.2 j)) xy).map
                    fun ω => ProtocolLeaf.runLeaf pb ω.1 ω.2) l) =
                ∑ ω : (Fin n → X) × (Fin n → Y),
                  if (ω.1 j, ω.2 j) = xy ∧ s ω.1 = b ∧
                      ProtocolLeaf.runLeaf pb ω.1 ω.2 = l then D_u ω else 0 := by
              conv_lhs =>
                enter [2, 2]
                rw [PMF.map_apply, tsum_fintype]
              simp_rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun ω _ => ?_
              have hinner : condDist (condDist D_u (fun ω => s ω.1) b)
                    (fun ω => (ω.1 j, ω.2 j)) xy ω =
                  (if (ω.1 j, ω.2 j) = xy then
                    condDist D_u (fun ω => s ω.1) b ω else 0) /
                      ((condDist D_u (fun ω => s ω.1) b).map fun ω => (ω.1 j, ω.2 j)) xy :=
                PMF.conditionalSnd_map_prodMk_apply _ _ hDbxy_pos ω
              have houter : condDist D_u (fun ω => s ω.1) b ω =
                  (if s ω.1 = b then D_u ω else 0) / (D_u.map fun ω => s ω.1) b :=
                PMF.conditionalSnd_map_prodMk_apply D_u _ hDb_pos ω
              rw [hinner, houter]
              by_cases h1 : (ω.1 j, ω.2 j) = xy <;>
              by_cases h2 : s ω.1 = b <;>
              by_cases h3 : ProtocolLeaf.runLeaf pb ω.1 ω.2 = l
              · simp only [h1, h2, h3, and_self, ↓reduceIte]
                rw [ENNReal.mul_div_cancel hDbxy_pos (PMF.apply_ne_top _ _),
                  ENNReal.mul_div_cancel hDb_pos (PMF.apply_ne_top _ _)]
              · simp [h1, h2, h3, Ne.symm h3]
              · simp [h1, h2]
              · simp [h1, h2]
              · simp [h1]
              · simp [h1]
              · simp [h1]
              · simp [h1]
            rw [hL', hR']
          exact (ENNReal.mul_right_inj hDxy_pos (PMF.apply_ne_top _ _)).mp hmul
        · have h0 : ((condDist D_u (fun ω => (ω.1 j, ω.2 j)) xy).map fun ω => s ω.1) b = 0 :=
            (PMF.apply_eq_zero_iff _ _).mpr hb
          rw [h0, zero_mul, PMF.apply_eq_zero_iff]
          intro hmem
          rw [PMF.mem_support_map_iff] at hmem
          obtain ⟨ω, hω, hEq⟩ := hmem
          have hsb : s ω.1 = b := by
            have := congrArg firstBit hEq
            rw [hfb, hbit_run] at this
            exact this
          exact hb ((PMF.mem_support_map_iff _ _ _).mpr ⟨ω, hω, hsb⟩)
      have hP_f := hP_branch false p₀ .aliceFalse (fun _ => rfl)
        (fun ω l => by simp only [ProtocolLeaf.runLeaf_alice]; cases s ω.1 <;> simp [eq_comm])
      have hP_t := hP_branch true p₁ .aliceTrue (fun _ => rfl)
        (fun ω l => by simp only [ProtocolLeaf.runLeaf_alice]; cases s ω.1 <;> simp [eq_comm])
      have hQ_f : ∀ l₀ : ProtocolLeaf p₀,
          Qxy (.aliceFalse l₀) =
            ((condDist D_u (fun ω => ω.1 j) xy.1).map fun ω => s ω.1) false *
              simTranscript p₀ D₀ j xy.1 xy.2 l₀ := by
        intro l₀
        simp only [Qxy, simTranscript, PMF.bind_apply, tsum_fintype, Fintype.sum_bool,
          Bool.false_eq_true, ↓reduceIte, PMF.map_apply]
        have h0 : ∀ a : ProtocolLeaf p₁,
            (ProtocolLeaf.aliceFalse l₀ : ProtocolLeaf (.alice s p₀ p₁)) ≠
              ProtocolLeaf.aliceTrue a := fun _ h => by cases h
        simp only [h0, ↓reduceIte, Finset.sum_const_zero, mul_zero, zero_add]
        congr 1
        rw [Finset.sum_eq_single l₀]
        · simp [D₀]
        · intro a _ ha
          have : (ProtocolLeaf.aliceFalse l₀ : ProtocolLeaf (.alice s p₀ p₁)) ≠
              ProtocolLeaf.aliceFalse a := fun h => by
            cases h; exact ha rfl
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hQ_t : ∀ l₁ : ProtocolLeaf p₁,
          Qxy (.aliceTrue l₁) =
            ((condDist D_u (fun ω => ω.1 j) xy.1).map fun ω => s ω.1) true *
              simTranscript p₁ D₁ j xy.1 xy.2 l₁ := by
        intro l₁
        simp only [Qxy, simTranscript, PMF.bind_apply, tsum_fintype, Fintype.sum_bool,
          Bool.false_eq_true, ↓reduceIte, PMF.map_apply]
        have h0 : ∀ a : ProtocolLeaf p₀,
            (ProtocolLeaf.aliceTrue l₁ : ProtocolLeaf (.alice s p₀ p₁)) ≠
              ProtocolLeaf.aliceFalse a := fun _ h => by cases h
        simp only [h0, ↓reduceIte, Finset.sum_const_zero, mul_zero, add_zero]
        congr 1
        rw [Finset.sum_eq_single l₁]
        · simp [D₁]
        · intro a _ ha
          have : (ProtocolLeaf.aliceTrue l₁ : ProtocolLeaf (.alice s p₀ p₁)) ≠
              ProtocolLeaf.aliceTrue a := fun h => by
            cases h; exact ha rfl
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      let eSum : ProtocolLeaf p₀ ⊕ ProtocolLeaf p₁ ≃ ProtocolLeaf (.alice s p₀ p₁) :=
        { toFun := Sum.elim .aliceFalse .aliceTrue
          invFun := fun | .aliceFalse l => .inl l | .aliceTrue l => .inr l
          left_inv := fun s => by cases s <;> rfl
          right_inv := fun l => by cases l <;> rfl }
      have hkl_split :
          klBits Pxy Qxy =
            klBits ((condDist D_u (fun ω => (ω.1 j, ω.2 j)) xy).map fun ω => s ω.1)
              ((condDist D_u (fun ω => ω.1 j) xy.1).map fun ω => s ω.1) +
            (((condDist D_u (fun ω => (ω.1 j, ω.2 j)) xy).map fun ω => s ω.1) false).toReal *
              klBits ((condDist D₀ (fun ω => (ω.1 j, ω.2 j)) xy).map
                fun ω => ProtocolLeaf.runLeaf p₀ ω.1 ω.2) (simTranscript p₀ D₀ j xy.1 xy.2) +
            (((condDist D_u (fun ω => (ω.1 j, ω.2 j)) xy).map fun ω => s ω.1) true).toReal *
              klBits ((condDist D₁ (fun ω => (ω.1 j, ω.2 j)) xy).map
                fun ω => ProtocolLeaf.runLeaf p₁ ω.1 ω.2) (simTranscript p₁ D₁ j xy.1 xy.2) := by
        have hsub_supp := support_runLeaf_subset_simTranscript (.alice s p₀ p₁) D_u j hxy
        simp only [klBits_eq]
        rw [← Fintype.sum_equiv eSum _ _ (fun _ => rfl), Fintype.sum_sum_type]
        simp only [eSum, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, hP_f, hP_t, hQ_f, hQ_t,
          ENNReal.toReal_mul]
        have hpf_imp : (((condDist D_u (fun ω => (ω.1 j, ω.2 j)) xy).map
            fun ω => s ω.1) false).toReal ≠ 0 →
            (((condDist D_u (fun ω => ω.1 j) xy.1).map fun ω => s ω.1) false).toReal ≠ 0 ∧
            ((condDist D₀ (fun ω => (ω.1 j, ω.2 j)) xy).map
              fun ω => ProtocolLeaf.runLeaf p₀ ω.1 ω.2).support ⊆
              (simTranscript p₀ D₀ j xy.1 xy.2).support := by
          intro hne
          have hbf : ((condDist D_u (fun ω => (ω.1 j, ω.2 j)) xy).map fun ω => s ω.1) false ≠
            0 := by
            intro h0; simp [h0] at hne
          have hD0_xy : xy ∈ (D₀.map fun ω => (ω.1 j, ω.2 j)).support := by
            rw [PMF.mem_support_iff]; intro h0
            have hc := hcond_chain xy false; rw [h0, mul_zero] at hc
            rcases mul_eq_zero.mp hc with h1 | h2
            · exact (PMF.mem_support_iff _ _).mp hxy h1
            · exact hbf h2
          refine ⟨?_, support_runLeaf_subset_simTranscript p₀ D₀ j hD0_xy⟩
          obtain ⟨l₀, hl₀⟩ := ((condDist D₀ (fun ω => (ω.1 j, ω.2 j)) xy).map
            fun ω => ProtocolLeaf.runLeaf p₀ ω.1 ω.2).support_nonempty
          have hlP : ProtocolLeaf.aliceFalse l₀ ∈ Pxy.support := by
            rw [PMF.mem_support_iff, hP_f]; exact mul_ne_zero hbf ((PMF.mem_support_iff _ _).mp hl₀)
          have hlQ := hsub_supp hlP; rw [PMF.mem_support_iff, hQ_f] at hlQ
          exact (ENNReal.toReal_pos (left_ne_zero_of_mul hlQ) (PMF.apply_ne_top _ _)).ne'
        have hpt_imp : (((condDist D_u (fun ω => (ω.1 j, ω.2 j)) xy).map
            fun ω => s ω.1) true).toReal ≠ 0 →
            (((condDist D_u (fun ω => ω.1 j) xy.1).map fun ω => s ω.1) true).toReal ≠ 0 ∧
            ((condDist D₁ (fun ω => (ω.1 j, ω.2 j)) xy).map
              fun ω => ProtocolLeaf.runLeaf p₁ ω.1 ω.2).support ⊆
              (simTranscript p₁ D₁ j xy.1 xy.2).support := by
          intro hne
          have hbt : ((condDist D_u (fun ω => (ω.1 j, ω.2 j)) xy).map fun ω => s ω.1) true ≠ 0 := by
            intro h0; simp [h0] at hne
          have hD1_xy : xy ∈ (D₁.map fun ω => (ω.1 j, ω.2 j)).support := by
            rw [PMF.mem_support_iff]; intro h0
            have hc := hcond_chain xy true; rw [h0, mul_zero] at hc
            rcases mul_eq_zero.mp hc with h1 | h2
            · exact (PMF.mem_support_iff _ _).mp hxy h1
            · exact hbt h2
          refine ⟨?_, support_runLeaf_subset_simTranscript p₁ D₁ j hD1_xy⟩
          obtain ⟨l₁, hl₁⟩ := ((condDist D₁ (fun ω => (ω.1 j, ω.2 j)) xy).map
            fun ω => ProtocolLeaf.runLeaf p₁ ω.1 ω.2).support_nonempty
          have hlP : ProtocolLeaf.aliceTrue l₁ ∈ Pxy.support := by
            rw [PMF.mem_support_iff, hP_t]; exact mul_ne_zero hbt ((PMF.mem_support_iff _ _).mp hl₁)
          have hlQ := hsub_supp hlP; rw [PMF.mem_support_iff, hQ_t] at hlQ
          exact (ENNReal.toReal_pos (left_ne_zero_of_mul hlQ) (PMF.apply_ne_top _ _)).ne'
        rw [sum_mul_log_prod_eq _ _ _ _ ENNReal.toReal_nonneg ENNReal.toReal_nonneg
              (fun h => (hpf_imp h).1) (fun h => (hpf_imp h).2),
            sum_mul_log_prod_eq _ _ _ _ ENNReal.toReal_nonneg ENNReal.toReal_nonneg
              (fun h => (hpt_imp h).1) (fun h => (hpt_imp h).2),
            Fintype.sum_bool]
        ring
      rw [hkl_split]
      have hc0 : ((D_u.map fun ω => (ω.1 j, ω.2 j)) xy).toReal *
          (((condDist D_u (fun ω => (ω.1 j, ω.2 j)) xy).map fun ω => s ω.1) false).toReal =
          ((D_u.map fun ω => s ω.1) false).toReal *
            ((D₀.map fun ω => (ω.1 j, ω.2 j)) xy).toReal := by
        rw [← ENNReal.toReal_mul, hcond_chain xy false, ENNReal.toReal_mul]
      have hc1 : ((D_u.map fun ω => (ω.1 j, ω.2 j)) xy).toReal *
          (((condDist D_u (fun ω => (ω.1 j, ω.2 j)) xy).map fun ω => s ω.1) true).toReal =
          ((D_u.map fun ω => s ω.1) true).toReal *
            ((D₁.map fun ω => (ω.1 j, ω.2 j)) xy).toReal := by
        rw [← ENNReal.toReal_mul, hcond_chain xy true, ENNReal.toReal_mul]
      rw [mul_add, mul_add, ← mul_assoc, hc0, ← mul_assoc, hc1]
    · have h0 : (D_u.map fun ω => (ω.1 j, ω.2 j)) xy = 0 := (PMF.apply_eq_zero_iff _ _).mpr hxy
      have h0f : ((D_u.map fun ω => s ω.1) false).toReal *
          ((D₀.map fun ω => (ω.1 j, ω.2 j)) xy).toReal = 0 := by
        rw [← ENNReal.toReal_mul, ← hcond_chain xy false, h0, zero_mul, ENNReal.toReal_zero]
      have h0t : ((D_u.map fun ω => s ω.1) true).toReal *
          ((D₁.map fun ω => (ω.1 j, ω.2 j)) xy).toReal = 0 := by
        rw [← ENNReal.toReal_mul, ← hcond_chain xy true, h0, zero_mul, ENNReal.toReal_zero]
      rw [h0, ENNReal.toReal_zero, zero_mul, zero_mul, h0f, h0t, zero_mul, zero_mul, add_zero,
        add_zero]
  simp_rw [hsplit_xy, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, ih₀ D₀, ih₁ D₁]
  rw [expected_klBits_cond_eq_condMutualInfo D_u (fun ω => s ω.1) (fun ω => ω.1 j)
    (fun ω => ω.2 j)]
  conv_rhs => rw [simKL]

/-- Exact expected KL divergence between the true conditional transcript `D_u(M | x_j, y_j)` and
`simTranscript p D_u j x_j y_j` equals `simKL p D_u j`. -/
theorem expected_klBits_simTranscript_eq_simKL {n : ℕ} {O : Type*}
    (p : Protocol (Fin n → X) (Fin n → Y) O)
    (D_u : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) :
    ∑ xy : X × Y, ((D_u.map fun ω => (ω.1 j, ω.2 j)) xy).toReal *
        klBits ((condDist D_u (fun ω => (ω.1 j, ω.2 j)) xy).map
          fun ω => ProtocolLeaf.runLeaf p ω.1 ω.2) (simTranscript p D_u j xy.1 xy.2) =
      simKL p D_u j := by
  induction p generalizing D_u with
  | output z =>
    simp only [simKL]
    refine Finset.sum_eq_zero fun xy _ => ?_
    have hpure : ((condDist D_u (fun ω => (ω.1 j, ω.2 j)) xy).map
        fun ω => ProtocolLeaf.runLeaf (.output z) ω.1 ω.2) = PMF.pure .here := by
      ext l; cases l
      rw [PMF.map_apply, PMF.pure_apply_self]
      simpa using PMF.tsum_coe (condDist D_u (fun ω => (ω.1 j, ω.2 j)) xy)
    rw [hpure, simTranscript, klBits_self, mul_zero]
  | alice s p₀ p₁ ih₀ ih₁ =>
    exact expected_klBits_simTranscript_alice_step s p₀ p₁ j ih₀ ih₁ D_u
  | bob s p₀ p₁ ih₀ ih₁ =>
    rw [← expected_klBits_simTranscript_swap_eq (.bob s p₀ p₁) D_u j,
      ← simKL_swap (.bob s p₀ p₁) D_u j]
    have hsw : ∀ (q : Protocol (Fin n → X) (Fin n → Y) O)
        (ih : ∀ D : PMF ((Fin n → X) × (Fin n → Y)),
          ∑ xy : X × Y, ((D.map fun ω => (ω.1 j, ω.2 j)) xy).toReal *
            klBits ((condDist D (fun ω => (ω.1 j, ω.2 j)) xy).map
              fun ω => ProtocolLeaf.runLeaf q ω.1 ω.2) (simTranscript q D j xy.1 xy.2) =
            simKL q D j)
        (D' : PMF ((Fin n → Y) × (Fin n → X))),
        ∑ yx : Y × X, ((D'.map fun ω => (ω.1 j, ω.2 j)) yx).toReal *
          klBits ((condDist D' (fun ω => (ω.1 j, ω.2 j)) yx).map
            fun ω => ProtocolLeaf.runLeaf q.swap ω.1 ω.2) (simTranscript q.swap D' j yx.1 yx.2) =
          simKL q.swap D' j := by
      intro q ih D'
      have hD' : D' = (D'.map (Equiv.prodComm _ _)).map (Equiv.prodComm _ _) := by
        rw [PMF.map_comp]
        have hid : (⇑(Equiv.prodComm (Fin n → X) (Fin n → Y)) ∘
            ⇑(Equiv.prodComm (Fin n → Y) (Fin n → X))) = id := by
          funext ⟨y, x⟩; rfl
        rw [hid, PMF.map_id]
      conv_lhs => rw [hD']
      conv_rhs => rw [hD']
      rw [expected_klBits_simTranscript_swap_eq q (D'.map (Equiv.prodComm _ _)) j,
        simKL_swap q (D'.map (Equiv.prodComm _ _)) j]
      exact ih (D'.map (Equiv.prodComm _ _))
    exact expected_klBits_simTranscript_alice_step s p₀.swap p₁.swap j
      (hsw p₀ ih₀) (hsw p₁ ih₁) (D_u.map (Equiv.prodComm _ _))

/-! ### 2. Internal information cost and pathwise KL sum -/

/-- Recursive internal information cost along protocol `p` at coordinate `j`: accumulates
`I(X_j; B_v | v)` at Alice nodes and `I(Y_j; B_v | v)` at Bob nodes. -/
@[expose] def internalKL {n : ℕ} {O : Type*} :
    Protocol (Fin n → X) (Fin n → Y) O →
    PMF ((Fin n → X) × (Fin n → Y)) → Fin n → ℝ
  | .output _, _, _ => 0
  | .alice s p₀ p₁, D_u, j =>
      mutualInfo (D_u.map fun ω => (ω.1 j, s ω.1)) +
        ((D_u.map fun ω => s ω.1) false).toReal *
          internalKL p₀ (condDist D_u (fun ω => s ω.1) false) j +
        ((D_u.map fun ω => s ω.1) true).toReal *
          internalKL p₁ (condDist D_u (fun ω => s ω.1) true) j
  | .bob s p₀ p₁, D_u, j =>
      mutualInfo (D_u.map fun ω => (ω.2 j, s ω.2)) +
        ((D_u.map fun ω => s ω.2) false).toReal *
          internalKL p₀ (condDist D_u (fun ω => s ω.2) false) j +
        ((D_u.map fun ω => s ω.2) true).toReal *
          internalKL p₁ (condDist D_u (fun ω => s ω.2) true) j

/-- Pathwise KL divergence along a transcript leaf `l`: sums `D(D_v(B_v | x) ‖ D_v(B_v))` at Alice
nodes and `D(D_v(B_v | y) ‖ D_v(B_v))` at Bob nodes. -/
@[expose] def pathKL {n : ℕ} {O : Type*} :
    (p : Protocol (Fin n → X) (Fin n → Y) O) →
    PMF ((Fin n → X) × (Fin n → Y)) → Fin n → X → Y → ProtocolLeaf p → ℝ
  | .output _, _, _, _, _, .here => 0
  | .alice s p₀ _, D_u, j, x, y, .aliceFalse l =>
      klBits ((condDist D_u (fun ω => ω.1 j) x).map fun ω => s ω.1) (D_u.map fun ω => s ω.1) +
        pathKL p₀ (condDist D_u (fun ω => s ω.1) false) j x y l
  | .alice s _ p₁, D_u, j, x, y, .aliceTrue l =>
      klBits ((condDist D_u (fun ω => ω.1 j) x).map fun ω => s ω.1) (D_u.map fun ω => s ω.1) +
        pathKL p₁ (condDist D_u (fun ω => s ω.1) true) j x y l
  | .bob s p₀ _, D_u, j, x, y, .bobFalse l =>
      klBits ((condDist D_u (fun ω => ω.2 j) y).map fun ω => s ω.2) (D_u.map fun ω => s ω.2) +
        pathKL p₀ (condDist D_u (fun ω => s ω.2) false) j x y l
  | .bob s _ p₁, D_u, j, x, y, .bobTrue l =>
      klBits ((condDist D_u (fun ω => ω.2 j) y).map fun ω => s ω.2) (D_u.map fun ω => s ω.2) +
        pathKL p₁ (condDist D_u (fun ω => s ω.2) true) j x y l

omit [Fintype X] [Fintype Y] in
@[simp]
theorem pathKL_output {n : ℕ} {O : Type*} (z : O)
    (D_u : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) (x : X) (y : Y) :
    pathKL (.output z) D_u j x y .here = 0 := rfl

omit [Fintype X] [Fintype Y] in
@[simp]
theorem pathKL_aliceFalse {n : ℕ} {O : Type*} (s : (Fin n → X) → Bool)
    (p₀ p₁ : Protocol (Fin n → X) (Fin n → Y) O) (D_u : PMF ((Fin n → X) × (Fin n → Y)))
    (j : Fin n) (x : X) (y : Y) (l : ProtocolLeaf p₀) :
    pathKL (.alice s p₀ p₁) D_u j x y (.aliceFalse l) =
      klBits ((condDist D_u (fun ω => ω.1 j) x).map fun ω => s ω.1) (D_u.map fun ω => s ω.1) +
        pathKL p₀ (condDist D_u (fun ω => s ω.1) false) j x y l := rfl

omit [Fintype X] [Fintype Y] in
@[simp]
theorem pathKL_aliceTrue {n : ℕ} {O : Type*} (s : (Fin n → X) → Bool)
    (p₀ p₁ : Protocol (Fin n → X) (Fin n → Y) O) (D_u : PMF ((Fin n → X) × (Fin n → Y)))
    (j : Fin n) (x : X) (y : Y) (l : ProtocolLeaf p₁) :
    pathKL (.alice s p₀ p₁) D_u j x y (.aliceTrue l) =
      klBits ((condDist D_u (fun ω => ω.1 j) x).map fun ω => s ω.1) (D_u.map fun ω => s ω.1) +
        pathKL p₁ (condDist D_u (fun ω => s ω.1) true) j x y l := rfl

omit [Fintype X] [Fintype Y] in
@[simp]
theorem pathKL_bobFalse {n : ℕ} {O : Type*} (s : (Fin n → Y) → Bool)
    (p₀ p₁ : Protocol (Fin n → X) (Fin n → Y) O) (D_u : PMF ((Fin n → X) × (Fin n → Y)))
    (j : Fin n) (x : X) (y : Y) (l : ProtocolLeaf p₀) :
    pathKL (.bob s p₀ p₁) D_u j x y (.bobFalse l) =
      klBits ((condDist D_u (fun ω => ω.2 j) y).map fun ω => s ω.2) (D_u.map fun ω => s ω.2) +
        pathKL p₀ (condDist D_u (fun ω => s ω.2) false) j x y l := rfl

omit [Fintype X] [Fintype Y] in
@[simp]
theorem pathKL_bobTrue {n : ℕ} {O : Type*} (s : (Fin n → Y) → Bool)
    (p₀ p₁ : Protocol (Fin n → X) (Fin n → Y) O) (D_u : PMF ((Fin n → X) × (Fin n → Y)))
    (j : Fin n) (x : X) (y : Y) (l : ProtocolLeaf p₁) :
    pathKL (.bob s p₀ p₁) D_u j x y (.bobTrue l) =
      klBits ((condDist D_u (fun ω => ω.2 j) y).map fun ω => s ω.2) (D_u.map fun ω => s ω.2) +
        pathKL p₁ (condDist D_u (fun ω => s ω.2) true) j x y l := rfl

theorem internalKL_le_mutualInfo {n : ℕ} {O : Type*} (p : Protocol (Fin n → X) (Fin n → Y) O)
    (D_u : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) :
    internalKL p D_u j ≤
      mutualInfo (D_u.map fun ω => ((ω.1 j, ω.2 j), ProtocolLeaf.runLeaf p ω.1 ω.2)) := by
  induction p generalizing D_u with
  | output _ =>
    exact PMF.mutualInfo_nonneg _
  | alice s p₀ p₁ ih₀ ih₁ =>
    let firstBit : ProtocolLeaf (.alice s p₀ p₁) → Bool
      | .aliceFalse _ => false
      | .aliceTrue _ => true
    have hfb : ∀ ω : (Fin n → X) × (Fin n → Y),
        s ω.1 = firstBit (ProtocolLeaf.runLeaf (.alice s p₀ p₁) ω.1 ω.2) := fun ω => by
      simp only [ProtocolLeaf.runLeaf_alice]; cases s ω.1 <;> rfl
    have hsplit := PMF.mutualInfo_map_eq_add_sum D_u (fun ω => (ω.1 j, ω.2 j))
      (fun ω => ProtocolLeaf.runLeaf (.alice s p₀ p₁) ω.1 ω.2) (fun ω => s ω.1) firstBit hfb
    rw [Fintype.sum_bool] at hsplit
    have hdp : mutualInfo (D_u.map fun ω => (ω.1 j, s ω.1)) ≤
        mutualInfo (D_u.map fun ω => ((ω.1 j, ω.2 j), s ω.1)) := by
      have hcr := PMF.mutualInfo_map_prodMk_eq_add D_u (fun ω => ω.1 j) (fun ω => ω.2 j)
        (fun ω => s ω.1)
      have hnn := PMF.condMutualInfo_nonneg (D_u.map fun ω => (ω.1 j, ω.2 j, s ω.1))
      linarith
    -- Handle both `b = false` and `b = true` cleanly by `by_cases` on the weight!
    have hterm0 : ((D_u.map fun ω => s ω.1) false).toReal *
        internalKL p₀ (condDist D_u (fun ω => s ω.1) false) j ≤
        ((D_u.map fun ω => s ω.1) false).toReal *
          mutualInfo ((condDist D_u (fun ω => s ω.1) false).map
            fun ω => ((ω.1 j, ω.2 j), ProtocolLeaf.runLeaf (.alice s p₀ p₁) ω.1 ω.2)) := by
      by_cases hf : (D_u.map fun ω => s ω.1) false = 0
      · simp [hf]
      · have hEq : mutualInfo ((condDist D_u (fun ω => s ω.1) false).map
            fun ω => ((ω.1 j, ω.2 j), ProtocolLeaf.runLeaf (.alice s p₀ p₁) ω.1 ω.2)) =
            mutualInfo ((condDist D_u (fun ω => s ω.1) false).map
              fun ω => ((ω.1 j, ω.2 j), ProtocolLeaf.runLeaf p₀ ω.1 ω.2)) :=
          PMF.mutualInfo_map_congr _ _ (e := ProtocolLeaf.aliceFalse)
            (fun _ _ h => by cases h; rfl) (fun ω hω => by
              have hs : s ω.1 = false := PMF.eq_of_mem_support_conditionalSnd_map D_u _ hf hω
              simp [hs])
        rw [hEq]
        exact mul_le_mul_of_nonneg_left (ih₀ _) ENNReal.toReal_nonneg
    have hterm1 : ((D_u.map fun ω => s ω.1) true).toReal *
        internalKL p₁ (condDist D_u (fun ω => s ω.1) true) j ≤
        ((D_u.map fun ω => s ω.1) true).toReal *
          mutualInfo ((condDist D_u (fun ω => s ω.1) true).map
            fun ω => ((ω.1 j, ω.2 j), ProtocolLeaf.runLeaf (.alice s p₀ p₁) ω.1 ω.2)) := by
      by_cases ht : (D_u.map fun ω => s ω.1) true = 0
      · simp [ht]
      · have hEq : mutualInfo ((condDist D_u (fun ω => s ω.1) true).map
            fun ω => ((ω.1 j, ω.2 j), ProtocolLeaf.runLeaf (.alice s p₀ p₁) ω.1 ω.2)) =
            mutualInfo ((condDist D_u (fun ω => s ω.1) true).map
              fun ω => ((ω.1 j, ω.2 j), ProtocolLeaf.runLeaf p₁ ω.1 ω.2)) :=
          PMF.mutualInfo_map_congr _ _ (e := ProtocolLeaf.aliceTrue)
            (fun _ _ h => by cases h; rfl) (fun ω hω => by
              have hs : s ω.1 = true := PMF.eq_of_mem_support_conditionalSnd_map D_u _ ht hω
              simp [hs])
        rw [hEq]
        exact mul_le_mul_of_nonneg_left (ih₁ _) ENNReal.toReal_nonneg
    unfold internalKL
    simp_rw [condDist_eq_conditionalSnd] at hterm0 hterm1 ⊢
    linarith
  | bob s p₀ p₁ ih₀ ih₁ =>
    let firstBit : ProtocolLeaf (.bob s p₀ p₁) → Bool
      | .bobFalse _ => false
      | .bobTrue _ => true
    have hfb : ∀ ω : (Fin n → X) × (Fin n → Y),
        s ω.2 = firstBit (ProtocolLeaf.runLeaf (.bob s p₀ p₁) ω.1 ω.2) := fun ω => by
      simp only [ProtocolLeaf.runLeaf_bob]; cases s ω.2 <;> rfl
    have hsplit := PMF.mutualInfo_map_eq_add_sum D_u (fun ω => (ω.1 j, ω.2 j))
      (fun ω => ProtocolLeaf.runLeaf (.bob s p₀ p₁) ω.1 ω.2) (fun ω => s ω.2) firstBit hfb
    rw [Fintype.sum_bool] at hsplit
    have hdp : mutualInfo (D_u.map fun ω => (ω.2 j, s ω.2)) ≤
        mutualInfo (D_u.map fun ω => ((ω.1 j, ω.2 j), s ω.2)) := by
      rw [PMF.mutualInfo_map_swap_left D_u (fun ω => ω.2 j) (fun ω => ω.1 j) (fun ω => s ω.2)]
      have hcr := PMF.mutualInfo_map_prodMk_eq_add D_u (fun ω => ω.2 j) (fun ω => ω.1 j)
        (fun ω => s ω.2)
      have hnn := PMF.condMutualInfo_nonneg (D_u.map fun ω => (ω.2 j, ω.1 j, s ω.2))
      linarith
    have hterm0 : ((D_u.map fun ω => s ω.2) false).toReal *
        internalKL p₀ (condDist D_u (fun ω => s ω.2) false) j ≤
        ((D_u.map fun ω => s ω.2) false).toReal *
          mutualInfo ((condDist D_u (fun ω => s ω.2) false).map
            fun ω => ((ω.1 j, ω.2 j), ProtocolLeaf.runLeaf (.bob s p₀ p₁) ω.1 ω.2)) := by
      by_cases hf : (D_u.map fun ω => s ω.2) false = 0
      · simp [hf]
      · have hEq : mutualInfo ((condDist D_u (fun ω => s ω.2) false).map
            fun ω => ((ω.1 j, ω.2 j), ProtocolLeaf.runLeaf (.bob s p₀ p₁) ω.1 ω.2)) =
            mutualInfo ((condDist D_u (fun ω => s ω.2) false).map
              fun ω => ((ω.1 j, ω.2 j), ProtocolLeaf.runLeaf p₀ ω.1 ω.2)) :=
          PMF.mutualInfo_map_congr _ _ (e := ProtocolLeaf.bobFalse)
            (fun _ _ h => by cases h; rfl) (fun ω hω => by
              have hs : s ω.2 = false := PMF.eq_of_mem_support_conditionalSnd_map D_u _ hf hω
              simp [hs])
        rw [hEq]
        exact mul_le_mul_of_nonneg_left (ih₀ _) ENNReal.toReal_nonneg
    have hterm1 : ((D_u.map fun ω => s ω.2) true).toReal *
        internalKL p₁ (condDist D_u (fun ω => s ω.2) true) j ≤
        ((D_u.map fun ω => s ω.2) true).toReal *
          mutualInfo ((condDist D_u (fun ω => s ω.2) true).map
            fun ω => ((ω.1 j, ω.2 j), ProtocolLeaf.runLeaf (.bob s p₀ p₁) ω.1 ω.2)) := by
      by_cases ht : (D_u.map fun ω => s ω.2) true = 0
      · simp [ht]
      · have hEq : mutualInfo ((condDist D_u (fun ω => s ω.2) true).map
            fun ω => ((ω.1 j, ω.2 j), ProtocolLeaf.runLeaf (.bob s p₀ p₁) ω.1 ω.2)) =
            mutualInfo ((condDist D_u (fun ω => s ω.2) true).map
              fun ω => ((ω.1 j, ω.2 j), ProtocolLeaf.runLeaf p₁ ω.1 ω.2)) :=
          PMF.mutualInfo_map_congr _ _ (e := ProtocolLeaf.bobTrue)
            (fun _ _ h => by cases h; rfl) (fun ω hω => by
              have hs : s ω.2 = true := PMF.eq_of_mem_support_conditionalSnd_map D_u _ ht hω
              simp [hs])
        rw [hEq]
        exact mul_le_mul_of_nonneg_left (ih₁ _) ENNReal.toReal_nonneg
    unfold internalKL
    simp_rw [condDist_eq_conditionalSnd] at hterm0 hterm1 ⊢
    linarith

private theorem expected_klBits_cond_eq_mutualInfo {Ω α : Type*} [Fintype Ω] [Finite α]
    (D_u : PMF Ω) (f : Ω → α) (g : Ω → Bool) :
    ∑ ω : Ω, (D_u ω).toReal * klBits ((condDist D_u f (f ω)).map g) (D_u.map g) =
      mutualInfo (D_u.map fun ω => (f ω, g ω)) := by
  classical
  let : Fintype α := Fintype.ofFinite α
  have hgroup :
      ∑ ω : Ω, (D_u ω).toReal * klBits ((condDist D_u f (f ω)).map g) (D_u.map g) =
        ∑ a : α, ((D_u.map f) a).toReal * klBits ((condDist D_u f a).map g) (D_u.map g) := by
    have h1 : ∀ a : α, ((D_u.map f) a).toReal =
        ∑ ω : Ω, if a = f ω then (D_u ω).toReal else 0 := fun a => by
      rw [PMF.map_apply, tsum_fintype,
        ENNReal.toReal_sum (fun _ _ => by split_ifs <;> simp [PMF.apply_ne_top])]
      refine Finset.sum_congr rfl fun ω _ => by split_ifs <;> simp
    simp_rw [h1, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [Finset.sum_eq_single (f ω)]
    · simp
    · intro a _ ha; simp [ha]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hgroup]
  have hkl := klBits_cond_add_mutualInfo D_u g (fun _ => ()) f (D_u.map g) Set.Subset.rfl
  have h0 : ∑ b : Unit, ((D_u.map fun _ => ()) b).toReal *
      klBits ((condDist D_u (fun _ => ()) b).map g) (D_u.map g) = 0 := by
    simp only [Fintype.sum_unique]
    have hc : condDist D_u (fun _ => ()) () = D_u := by
      ext ω
      have h1 : (D_u.map fun _ => ()) () = 1 := by
        rw [PMF.map_apply]
        simpa using PMF.tsum_coe D_u
      rw [condDist_eq_conditionalSnd]
      rw [PMF.conditionalSnd_map_prodMk_apply D_u (fun _ => ()) (by rw [h1]; exact one_ne_zero)]
      simp [h1]
    rw [hc, klBits_self, mul_zero]
  have hL : ∑ uf : Unit × α, ((D_u.map fun ω => ((), f ω)) uf).toReal *
      klBits ((condDist D_u (fun ω => ((), f ω)) uf).map g) (D_u.map g) =
      ∑ a : α, ((D_u.map f) a).toReal * klBits ((condDist D_u f a).map g) (D_u.map g) := by
    rw [Fintype.sum_prod_type, Fintype.sum_unique]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hm : (D_u.map fun ω => ((), f ω)) ((), a) = (D_u.map f) a := by
      rw [PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype]
      refine Finset.sum_congr rfl fun ω _ => by simp [Prod.mk.injEq]
    have hc : condDist D_u (fun ω => ((), f ω)) ((), a) = condDist D_u f a := by
      by_cases ha : (D_u.map f) a ≠ 0
      · ext ω
        rw [condDist_eq_conditionalSnd, condDist_eq_conditionalSnd]
        rw [PMF.conditionalSnd_map_prodMk_apply _ _ (by rwa [hm]),
          PMF.conditionalSnd_map_prodMk_apply _ _ ha, hm]
        simp [Prod.mk.injEq]
      · push Not at ha
        have hfst1 : (D_u.map fun ω => (((), f ω), ω)).map Prod.fst =
            D_u.map fun ω => ((), f ω) := by rw [PMF.map_comp]; rfl
        have hfst2 : (D_u.map fun ω => (f ω, ω)).map Prod.fst = D_u.map f := by
          rw [PMF.map_comp]; rfl
        have ha' : ((), a) ∉ ((D_u.map fun ω => (((), f ω), ω)).map Prod.fst).support := by
          rw [hfst1, PMF.mem_support_iff, hm]; exact not_not.mpr ha
        have ha0 : a ∉ ((D_u.map fun ω => (f ω, ω)).map Prod.fst).support := by
          rw [hfst2, PMF.mem_support_iff]; exact not_not.mpr ha
        rw [condDist_eq_conditionalSnd, condDist_eq_conditionalSnd]
        rw [conditionalSnd_of_notMem_support _ ha', conditionalSnd_of_notMem_support _ ha0]
        simp only [PMF.map_comp]; rfl
    rw [hm, hc]
  have hmi : condMutualInfo (D_u.map fun ω => ((), g ω, f ω)) =
      mutualInfo (D_u.map fun ω => (f ω, g ω)) := by
    rw [PMF.condMutualInfo_map, PMF.mutualInfo_map]
    have hu : entropy (D_u.map fun _ => ()) = 0 := by
      have hp : (D_u.map fun _ => ()) = PMF.pure () := by
        ext u; cases u; rw [PMF.map_apply, PMF.pure_apply_self]
        simpa using PMF.tsum_coe D_u
      rw [hp, PMF.entropy_pure]
    have h1 : entropy (D_u.map fun ω => ((), g ω)) = entropy (D_u.map g) :=
      PMF.entropy_map_eq_of_comp D_u (e := fun x => ((), x)) (fun _ _ h => (Prod.mk.inj h).2)
        (fun _ _ => rfl)
    have h2 : entropy (D_u.map fun ω => ((), f ω)) = entropy (D_u.map f) :=
      PMF.entropy_map_eq_of_comp D_u (e := fun x => ((), x)) (fun _ _ h => (Prod.mk.inj h).2)
        (fun _ _ => rfl)
    have h3 : entropy (D_u.map fun ω => ((), g ω, f ω)) =
        entropy (D_u.map fun ω => (f ω, g ω)) :=
      PMF.entropy_map_eq_of_comp D_u (e := fun t : α × Bool => ((), t.2, t.1))
        (fun ⟨_, _⟩ ⟨_, _⟩ h => by
          simp only [Prod.mk.injEq] at h
          rcases h with ⟨_, rfl, rfl⟩; rfl) (fun _ _ => rfl)
    linarith
  linarith

theorem expected_pathKL_eq_internalKL {n : ℕ} {O : Type*}
    (p : Protocol (Fin n → X) (Fin n → Y) O)
    (D_u : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) :
    ∑ ω : (Fin n → X) × (Fin n → Y),
      (D_u ω).toReal * pathKL p D_u j (ω.1 j) (ω.2 j) (ProtocolLeaf.runLeaf p ω.1 ω.2) =
      internalKL p D_u j := by
  classical
  have hcond_split : ∀ (D : PMF ((Fin n → X) × (Fin n → Y)))
      (bFn : (Fin n → X) × (Fin n → Y) → Bool)
      (F₀ F₁ : (Fin n → X) × (Fin n → Y) → ℝ),
      ∑ ω : (Fin n → X) × (Fin n → Y), (D ω).toReal * (if bFn ω then F₁ ω else F₀ ω) =
        ((D.map bFn) false).toReal *
          (∑ ω : (Fin n → X) × (Fin n → Y), (condDist D bFn false ω).toReal * F₀ ω) +
        ((D.map bFn) true).toReal *
          (∑ ω : (Fin n → X) × (Fin n → Y), (condDist D bFn true ω).toReal * F₁ ω) := by
    intro D bFn F₀ F₁
    have hside : ∀ (b : Bool) (F : (Fin n → X) × (Fin n → Y) → ℝ),
        ((D.map bFn) b).toReal *
          (∑ ω : (Fin n → X) × (Fin n → Y), (condDist D bFn b ω).toReal * F ω) =
        ∑ ω : (Fin n → X) × (Fin n → Y), if bFn ω = b then (D ω).toReal * F ω else 0 := by
      intro b F
      by_cases hb : (D.map bFn) b = 0
      · rw [hb, ENNReal.toReal_zero, zero_mul]
        symm
        refine Finset.sum_eq_zero fun ω _ => ?_
        split_ifs with hEq
        · have hD0 : D ω = 0 := by
            have hle : D ω ≤ (D.map bFn) b := by
              have hts : (if b = bFn ω then D ω else 0) ≤ (D.map bFn) b := by
                rw [PMF.map_apply]
                convert le_tsum (f := fun x => if b = bFn x then D x else 0) ω
              simpa [hEq] using hts
            exact le_antisymm (hle.trans_eq hb) zero_le
          simp [hD0]
        · rfl
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [← mul_assoc, ← ENNReal.toReal_mul]
        rw [condDist_eq_conditionalSnd]
        rw [PMF.conditionalSnd_map_prodMk_apply D bFn hb ω]
        split_ifs with hEq
        · rw [ENNReal.mul_div_cancel hb (PMF.apply_ne_top _ _)]
        · simp
    rw [hside false F₀, hside true F₁, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ω _ => by cases bFn ω <;> simp
  induction p generalizing D_u with
  | output _ => simp [internalKL]
  | alice s p₀ p₁ ih₀ ih₁ =>
    have hterm : ∀ ω : (Fin n → X) × (Fin n → Y),
        pathKL (.alice s p₀ p₁) D_u j (ω.1 j) (ω.2 j)
          (ProtocolLeaf.runLeaf (.alice s p₀ p₁) ω.1 ω.2) =
        klBits ((condDist D_u (fun ω => ω.1 j) (ω.1 j)).map fun ω => s ω.1)
          (D_u.map fun ω => s ω.1) +
        if s ω.1 then
          pathKL p₁ (condDist D_u (fun ω => s ω.1) true) j (ω.1 j) (ω.2 j)
            (ProtocolLeaf.runLeaf p₁ ω.1 ω.2)
        else
          pathKL p₀ (condDist D_u (fun ω => s ω.1) false) j (ω.1 j) (ω.2 j)
            (ProtocolLeaf.runLeaf p₀ ω.1 ω.2) := fun ω => by
      simp only [ProtocolLeaf.runLeaf_alice]; cases s ω.1 <;> simp
    simp_rw [hterm, mul_add, Finset.sum_add_distrib]
    rw [expected_klBits_cond_eq_mutualInfo D_u (fun ω => ω.1 j) (fun ω => s ω.1),
      hcond_split D_u (fun ω => s ω.1), ih₀, ih₁]
    rw [internalKL]; ring
  | bob s p₀ p₁ ih₀ ih₁ =>
    have hterm : ∀ ω : (Fin n → X) × (Fin n → Y),
        pathKL (.bob s p₀ p₁) D_u j (ω.1 j) (ω.2 j)
          (ProtocolLeaf.runLeaf (.bob s p₀ p₁) ω.1 ω.2) =
        klBits ((condDist D_u (fun ω => ω.2 j) (ω.2 j)).map fun ω => s ω.2)
          (D_u.map fun ω => s ω.2) +
        if s ω.2 then
          pathKL p₁ (condDist D_u (fun ω => s ω.2) true) j (ω.1 j) (ω.2 j)
            (ProtocolLeaf.runLeaf p₁ ω.1 ω.2)
        else
          pathKL p₀ (condDist D_u (fun ω => s ω.2) false) j (ω.1 j) (ω.2 j)
            (ProtocolLeaf.runLeaf p₀ ω.1 ω.2) := fun ω => by
      simp only [ProtocolLeaf.runLeaf_bob]; cases s ω.2 <;> simp
    simp_rw [hterm, mul_add, Finset.sum_add_distrib]
    rw [expected_klBits_cond_eq_mutualInfo D_u (fun ω => ω.2 j) (fun ω => s ω.2),
      hcond_split D_u (fun ω => s ω.2), ih₀, ih₁]
    rw [internalKL]; ring


end SimTranscript

end Papers.arxiv_2411_03296

end
