module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janani Sundaresan, "Optimal Communication
   Complexity of Chained Index", arXiv:2404.07026, https://arxiv.org/abs/2404.07026. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.RandomizedCost
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.GroupTheory.Perm.Basic
public import Papers.arxiv_2404_07026.LowerBound
public import Papers.arxiv_2404_07026.Model
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Streaming Application: Maximum Independent Set in Vertex-Arrival Streams (Section 4.1)

This module formalizes Section 4.1 (`applications.tex:12-27`) of Janani Sundaresan,
*Optimal Communication Complexity of Chained Index* (`arXiv:2404.07026`), giving complete,
unconditional proofs under standard Lean axioms of the prime-field affine-line reduction from
`chain_{n²/(64α⁴), 2α}` to `α`-approximate MIS in vertex-arrival streams and the resulting
`Ω(n² / α⁵ - log n)` streaming space lower bound.

## Main definitions

* `Papers.arxiv_2404_07026.VertexArrivalAlg`: deterministic `s`-bit vertex-arrival streaming
  algorithm on `n`-vertex graphs.
* `Papers.arxiv_2404_07026.ApproximatesMIS`: randomized `α`-approximation predicate for MIS
  in vertex-arrival streams with error probability `≤ 1 / 3`.

## Main results

* `Papers.arxiv_2404_07026.chain_of_vertexArrivalMIS`: **Proposition 4.1**
  (`prop:chain-ind-sets`, Cormode–Dark–Konrad 2019, Thm. 9).
* `Papers.arxiv_2404_07026.vertexArrivalMIS_space_lower_bound`: **Corollary 4.2**
  (`cor:ind-sets`).
-/

public section

namespace Papers.arxiv_2404_07026

open Cslib Cslib.Probability.PMF
open scoped ENNReal

/-! ### Section 4.1: Maximum Independent Set in Vertex-Arrival Streams -/

/-- A deterministic `s`-bit vertex-arrival streaming algorithm on `n`-vertex graphs: as vertex
`t : Fin n` arrives, the algorithm updates its `s`-bit state using the adjacency bits between
vertex `t` and all previously arrived vertices `0, ..., t - 1`, and finally outputs a natural
number estimate (e.g., the size of an independent set it found). -/
structure VertexArrivalAlg (n s : ℕ) where
  /-- Initial `s`-bit memory state before any vertex arrives. -/
  init : Fin s → Bool
  /-- State update upon arrival of vertex `t`, given previous state and incident edges to `< t`. -/
  step : (t : Fin n) → (Fin s → Bool) → (Fin t.1 → Bool) → (Fin s → Bool)
  /-- Final MIS size estimate extracted from the terminal `s`-bit state. -/
  output : (Fin s → Bool) → ℕ

/-- Run a `VertexArrivalAlg` through the first `m` arriving vertices of `G` under order `ord`. -/
noncomputable def VertexArrivalAlg.runStateUpTo {n s : ℕ} (alg : VertexArrivalAlg n s)
    (G : SimpleGraph (Fin n)) (ord : Equiv.Perm (Fin n)) : (m : ℕ) → m ≤ n → (Fin s → Bool)
  | 0, _ => alg.init
  | m + 1, hm =>
      let := Classical.decRel G.Adj
      alg.step ⟨m, hm⟩ (alg.runStateUpTo G ord m (Nat.le_of_succ_le hm))
        fun r => decide (G.Adj (ord ⟨r.1, r.2.trans hm⟩) (ord ⟨m, hm⟩))

/-- Output of `alg` after processing all `n` vertices of `G` in arrival order `ord`. -/
noncomputable def VertexArrivalAlg.run {n s : ℕ} (alg : VertexArrivalAlg n s)
    (G : SimpleGraph (Fin n)) (ord : Equiv.Perm (Fin n)) : ℕ :=
  alg.output (alg.runStateUpTo G ord n le_rfl)

/-- A randomized `s`-bit vertex-arrival streaming algorithm achieves an `α`-approximation to MIS
on `n`-vertex graphs with success probability at least `2 / 3` (error `≤ 1 / 3`) if on every
graph `G : SimpleGraph (Fin n)` and arrival order `ord`, with probability `≥ 2 / 3` its output
`est` satisfies `est ≤ G.indepNum` and `G.indepNum ≤ α * est`. -/
def ApproximatesMIS (n s : ℕ) (α : ℝ) (μ : PMF (VertexArrivalAlg n s)) : Prop :=
  ∀ (G : SimpleGraph (Fin n)) (ord : Equiv.Perm (Fin n)),
    (μ.toOuterMeasure { alg | ¬(alg.run G ord ≤ G.indepNum ∧
        (G.indepNum : ℝ) ≤ α * (alg.run G ord : ℝ)) }).toReal ≤ 1 / 3

section MISConstruction

variable {α q n : ℕ}

/-- Unique affine line `(a, b) ∈ ZMod q × ZMod q` passing through `(j₁, y₁)` and `(j₂, y₂)` for
distinct `j₁, j₂ : Fin (2 * α)` in a prime field `ZMod q` (`2 * α < q`). -/
private def uniqueLine [Fact q.Prime] (j₁ : Fin (2 * α)) (y₁ : ZMod q)
    (j₂ : Fin (2 * α)) (y₂ : ZMod q) : ZMod q × ZMod q :=
  let slope := (y₂ - y₁) * ((j₂.1 : ZMod q) - (j₁.1 : ZMod q))⁻¹
  (y₁ - (j₁.1 : ZMod q) * slope, slope)

private theorem natCast_zmod_ne_of_ne [Fact q.Prime] {j₁ j₂ : Fin (2 * α)}
    (hq : 2 * α < q) (hne : j₁ ≠ j₂) : ((j₁.1 : ZMod q)) ≠ (j₂.1 : ZMod q) := by
  intro heq
  have h1 : j₁.1 % q = j₁.1 := Nat.mod_eq_of_lt (j₁.2.trans hq)
  have h2 : j₂.1 % q = j₂.1 := Nat.mod_eq_of_lt (j₂.2.trans hq)
  have hval := congrArg ZMod.val heq
  rw [ZMod.val_natCast, ZMod.val_natCast, h1, h2] at hval
  exact hne (Fin.ext hval)

private theorem uniqueLine_symm [Fact q.Prime] (hq : 2 * α < q)
    {j₁ j₂ : Fin (2 * α)} (hne : j₁ ≠ j₂) (y₁ y₂ : ZMod q) :
    uniqueLine j₁ y₁ j₂ y₂ = uniqueLine j₂ y₂ j₁ y₁ := by
  have hd : (j₂.1 : ZMod q) - (j₁.1 : ZMod q) ≠ 0 :=
    sub_ne_zero.mpr (natCast_zmod_ne_of_ne hq hne).symm
  have hd' : (j₁.1 : ZMod q) - (j₂.1 : ZMod q) ≠ 0 :=
    sub_ne_zero.mpr (natCast_zmod_ne_of_ne hq hne)
  have hsl : (y₂ - y₁) * ((j₂.1 : ZMod q) - (j₁.1 : ZMod q))⁻¹ =
      (y₁ - y₂) * ((j₁.1 : ZMod q) - (j₂.1 : ZMod q))⁻¹ := by
    rw [← neg_sub y₂ y₁, ← neg_sub (j₂.1 : ZMod q) (j₁.1 : ZMod q), inv_neg]
    ring
  refine Prod.ext ?_ hsl
  dsimp only [uniqueLine]
  rw [← hsl]
  have hcancel : ((j₂.1 : ZMod q) - (j₁.1 : ZMod q)) *
      ((j₂.1 : ZMod q) - (j₁.1 : ZMod q))⁻¹ = 1 := mul_inv_cancel₀ hd
  calc
    y₁ - (j₁.1 : ZMod q) * ((y₂ - y₁) * ((j₂.1 : ZMod q) - (j₁.1 : ZMod q))⁻¹)
      = y₂ - (y₂ - y₁) * (((j₂.1 : ZMod q) - (j₁.1 : ZMod q)) *
          ((j₂.1 : ZMod q) - (j₁.1 : ZMod q))⁻¹) -
          (j₁.1 : ZMod q) * ((y₂ - y₁) * ((j₂.1 : ZMod q) - (j₁.1 : ZMod q))⁻¹) := by
            rw [hcancel, mul_one]; ring
    _ = y₂ - (j₂.1 : ZMod q) * ((y₂ - y₁) * ((j₂.1 : ZMod q) - (j₁.1 : ZMod q))⁻¹) := by ring

private theorem uniqueLine_of_eval [Fact q.Prime] (hq : 2 * α < q)
    {j₁ j₂ : Fin (2 * α)} (hne : j₁ ≠ j₂) (a b : ZMod q) :
    uniqueLine j₁ (a + (j₁.1 : ZMod q) * b) j₂ (a + (j₂.1 : ZMod q) * b) = (a, b) := by
  have hd : (j₂.1 : ZMod q) - (j₁.1 : ZMod q) ≠ 0 :=
    sub_ne_zero.mpr (natCast_zmod_ne_of_ne hq hne).symm
  dsimp only [uniqueLine]
  have hsl : (a + (j₂.1 : ZMod q) * b - (a + (j₁.1 : ZMod q) * b)) *
      ((j₂.1 : ZMod q) - (j₁.1 : ZMod q))⁻¹ = b := by
    have : a + (j₂.1 : ZMod q) * b - (a + (j₁.1 : ZMod q) * b) =
        b * ((j₂.1 : ZMod q) - (j₁.1 : ZMod q)) := by ring
    rw [this, mul_assoc, mul_inv_cancel₀ hd, mul_one]
  rw [hsl]
  refine Prod.ext ?_ rfl
  ring

/-- Decode vertex `v : Fin n` with `v.1 < 4 * α ^ 2 * q` into `(layer, group, coord)`. -/
private def decodeVertex (hα : 1 ≤ α) (hq : 0 < q) (v : Fin n) (hv : v.1 < 4 * α ^ 2 * q) :
    Fin (2 * α) × Fin (2 * α) × ZMod q :=
  let layer : Fin (2 * α) := ⟨v.1 / (2 * α * q), by
    have hmul : 4 * α ^ 2 * q = (2 * α) * (2 * α * q) := by ring
    rw [hmul] at hv
    exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hv)⟩
  let group : Fin (2 * α) := ⟨(v.1 % (2 * α * q)) / q, by
    have hrem : v.1 % (2 * α * q) < 2 * α * q := Nat.mod_lt _ (by positivity)
    exact Nat.div_lt_of_lt_mul (by rw [mul_comm q (2 * α)]; exact hrem)⟩
  let coord : ZMod q := ((v.1 % q : ℕ) : ZMod q)
  (layer, group, coord)

/-- Encode `(layer, group, coord)` back to a vertex `Fin n` (for `4 * α ^ 2 * q ≤ n`). -/
private def encodeVertex [NeZero q] (hsize : 4 * α ^ 2 * q ≤ n)
    (i j : Fin (2 * α)) (y : ZMod q) : Fin n :=
  ⟨(i.1 * (2 * α) + j.1) * q + y.val, by
    have hi := i.2; have hj := j.2; have hy := y.val_lt
    have h1 : (i.1 * (2 * α) + j.1 + 1) ≤ (2 * α) * (2 * α) := by nlinarith
    have h2 : (i.1 * (2 * α) + j.1 + 1) * q ≤ 4 * α ^ 2 * q := by
      have : (2 * α) * (2 * α) * q = 4 * α ^ 2 * q := by ring
      rw [← this]
      exact Nat.mul_le_mul_right q h1
    linarith⟩

private theorem encodeVertex_lt [NeZero q] (hsize : 4 * α ^ 2 * q ≤ n)
    (i j : Fin (2 * α)) (y : ZMod q) :
    (encodeVertex hsize i j y).1 < 4 * α ^ 2 * q := by
  have hi := i.2; have hj := j.2; have hy := y.val_lt
  have h1 : (i.1 * (2 * α) + j.1 + 1) ≤ (2 * α) * (2 * α) := by nlinarith
  have h2 : (i.1 * (2 * α) + j.1 + 1) * q ≤ 4 * α ^ 2 * q := by
    have : (2 * α) * (2 * α) * q = 4 * α ^ 2 * q := by ring
    rw [← this]; exact Nat.mul_le_mul_right q h1
  dsimp only [encodeVertex]
  linarith

private theorem decodeVertex_encodeVertex [NeZero q] (hα : 1 ≤ α) (hq : 0 < q)
    (hsize : 4 * α ^ 2 * q ≤ n) (i j : Fin (2 * α)) (y : ZMod q) :
    decodeVertex hα hq (encodeVertex hsize i j y) (encodeVertex_lt hsize i j y) = (i, j, y) := by
  have hdiv1 : ((i.1 * (2 * α) + j.1) * q + y.val) / (2 * α * q) = i.1 := by
    have hrw : (i.1 * (2 * α) + j.1) * q + y.val =
        (2 * α * q) * i.1 + (j.1 * q + y.val) := by ring
    have hlt : j.1 * q + y.val < 2 * α * q := by
      have hj := j.2; have hy := y.val_lt
      have : (j.1 + 1) * q ≤ (2 * α) * q := Nat.mul_le_mul_right q hj
      linarith
    rw [hrw, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hlt, add_zero]
  have hmod1 : ((i.1 * (2 * α) + j.1) * q + y.val) % (2 * α * q) = j.1 * q + y.val := by
    have hrw : (i.1 * (2 * α) + j.1) * q + y.val =
        (2 * α * q) * i.1 + (j.1 * q + y.val) := by ring
    have hlt : j.1 * q + y.val < 2 * α * q := by
      have hj := j.2; have hy := y.val_lt
      have : (j.1 + 1) * q ≤ (2 * α) * q := Nat.mul_le_mul_right q hj
      linarith
    rw [hrw, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  have hdiv2 : (j.1 * q + y.val) / q = j.1 := by
    rw [mul_comm j.1 q, Nat.mul_add_div hq, Nat.div_eq_of_lt y.val_lt, add_zero]
  have hmod2 : ((i.1 * (2 * α) + j.1) * q + y.val) % q = y.val := by
    rw [mul_comm _ q, Nat.mul_add_mod, Nat.mod_eq_of_lt y.val_lt]
  refine Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) ?_)
  · exact hdiv1
  · simp only [decodeVertex, encodeVertex, hmod1, hdiv2]
  · simp only [decodeVertex, encodeVertex, hmod2, ZMod.natCast_zmod_val]

private theorem encodeVertex_decodeVertex [NeZero q] (hα : 1 ≤ α) (hq : 0 < q)
    (hsize : 4 * α ^ 2 * q ≤ n) (v : Fin n) (hv : v.1 < 4 * α ^ 2 * q) :
    let d := decodeVertex hα hq v hv
    encodeVertex hsize d.1 d.2.1 d.2.2 = v := by
  ext
  simp only [decodeVertex, encodeVertex]
  have hval : ((v.1 % q : ℕ) : ZMod q).val = v.1 % q := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mod_lt _ hq)]
  rw [hval]
  have h1 := Nat.div_add_mod v.1 (2 * α * q)
  have h2 := Nat.div_add_mod (v.1 % (2 * α * q)) q
  have hmod : (v.1 % (2 * α * q)) % q = v.1 % q := Nat.mod_mul_left_mod v.1 (2 * α) q
  rw [hmod] at h2
  nlinarith

/-- Adjacency relation for the Cormode–Dark–Konrad MIS graph (`prop:chain-ind-sets`). -/
private def misAdj [Fact q.Prime] (hα : 1 ≤ α) (hq : 2 * α < q)
    (X : Fin (2 * α) → ZMod q × ZMod q → Bool) (σ : Fin (2 * α) → ZMod q × ZMod q)
    (u v : Fin n) : Prop :=
  u ≠ v ∧
    if hu : u.1 < 4 * α ^ 2 * q then
      if hv : v.1 < 4 * α ^ 2 * q then
        let du := decodeVertex hα (by omega : 0 < q) u hu
        let dv := decodeVertex hα (by omega : 0 < q) v hv
        if hi : du.1 = dv.1 then
          du.2.1 = dv.2.1 ∨ X du.1 (uniqueLine du.2.1 du.2.2 dv.2.1 dv.2.2) = true
        else if du.1 < dv.1 then
          du.2.2 ≠ (σ du.1).1 + (du.2.1.1 : ZMod q) * (σ du.1).2
        else
          dv.2.2 ≠ (σ dv.1).1 + (dv.2.1.1 : ZMod q) * (σ dv.1).2
      else True
    else True

/-- The `n`-vertex simple graph encoding a `chain_{q², 2α}` instance (`prop:chain-ind-sets`). -/
private def misGraph [Fact q.Prime] (hα : 1 ≤ α) (hq : 2 * α < q)
    (X : Fin (2 * α) → ZMod q × ZMod q → Bool) (σ : Fin (2 * α) → ZMod q × ZMod q) :
    SimpleGraph (Fin n) where
  Adj := misAdj hα hq X σ
  symm := ⟨by
    intro u v ⟨hne, h⟩
    refine ⟨hne.symm, ?_⟩
    by_cases hu : u.1 < 4 * α ^ 2 * q <;> by_cases hv : v.1 < 4 * α ^ 2 * q
    · simp only [hu, hv, ↓reduceDIte] at h ⊢
      set du := decodeVertex hα (by omega : 0 < q) u hu
      set dv := decodeVertex hα (by omega : 0 < q) v hv
      by_cases hi : du.1 = dv.1
      · simp only [hi, ↓reduceDIte] at h
        simp only [hi.symm, ↓reduceDIte]
        rcases h with hj | hline
        · exact Or.inl hj.symm
        · by_cases hjeq : du.2.1 = dv.2.1
          · exact Or.inl hjeq.symm
          · right
            rw [hi, uniqueLine_symm hq (Ne.symm hjeq)]
            exact hline
      · have hi' : dv.1 ≠ du.1 := Ne.symm hi
        simp only [hi, hi', ↓reduceDIte] at h ⊢
        by_cases hlt : du.1 < dv.1
        · have hnot : ¬(dv.1 < du.1) := not_lt.mpr hlt.le
          simp only [hlt, hnot, ↓reduceIte] at h ⊢
          exact h
        · have hgt : dv.1 < du.1 := lt_of_le_of_ne (not_lt.mp hlt) hi'
          simp only [hlt, hgt, ↓reduceIte] at h ⊢
          exact h
    · simp [hv]
    · simp [hu, hv]
    · simp [hv]⟩
  loopless := ⟨fun u ⟨hne, _⟩ => hne rfl⟩

/-- When `z = false` (`∀ i, X i (σ i) = false`), the union of the `2α` revealed lines is an
independent set of size `4 α²`, so `(misGraph X σ).indepNum ≥ 4 α²`. -/
private theorem misGraph_indepNum_ge [Fact q.Prime] (hα : 1 ≤ α) (hq : 2 * α < q)
    (hsize : 4 * α ^ 2 * q ≤ n)
    (X : Fin (2 * α) → ZMod q × ZMod q → Bool) (σ : Fin (2 * α) → ZMod q × ZMod q)
    (hfalse : ∀ i, X i (σ i) = false) :
    4 * α ^ 2 ≤ (misGraph (n := n) hα hq X σ).indepNum := by
  have : NeZero q := ⟨(Nat.Prime.ne_zero (Fact.out : q.Prime))⟩
  let toV (p : Fin (2 * α) × Fin (2 * α)) : Fin n :=
    encodeVertex hsize p.1 p.2 ((σ p.1).1 + (p.2.1 : ZMod q) * (σ p.1).2)
  have htoV_inj : Function.Injective toV := by
    intro p₁ p₂ heq
    have h1 := decodeVertex_encodeVertex hα (by omega : 0 < q) hsize p₁.1 p₁.2
      ((σ p₁.1).1 + (p₁.2.1 : ZMod q) * (σ p₁.1).2)
    have h2 := decodeVertex_encodeVertex hα (by omega : 0 < q) hsize p₂.1 p₂.2
      ((σ p₂.1).1 + (p₂.2.1 : ZMod q) * (σ p₂.1).2)
    have hd : decodeVertex hα (by omega : 0 < q) (toV p₁) (encodeVertex_lt hsize _ _ _) =
        decodeVertex hα (by omega : 0 < q) (toV p₂) (encodeVertex_lt hsize _ _ _) := by
      congr 1
    dsimp only [toV] at hd
    rw [h1, h2] at hd
    exact Prod.ext (Prod.mk.inj hd).1 (Prod.mk.inj (Prod.mk.inj hd).2).1
  let I : Finset (Fin n) := Finset.univ.image toV
  have hI_card : I.card = 4 * α ^ 2 := by
    rw [Finset.card_image_of_injective _ htoV_inj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin]
    ring
  have hI_indep : (misGraph hα hq X σ).IsIndepSet (I : Set (Fin n)) := by
    intro u hu v hv hne hadj
    simp only [Finset.mem_coe, I, Finset.mem_image, Finset.mem_univ, true_and] at hu hv
    rcases hu with ⟨p₁, rfl⟩
    rcases hv with ⟨p₂, rfl⟩
    rcases hadj with ⟨_, h⟩
    have hu' := encodeVertex_lt hsize p₁.1 p₁.2 ((σ p₁.1).1 + (p₁.2.1 : ZMod q) * (σ p₁.1).2)
    have hv' := encodeVertex_lt hsize p₂.1 p₂.2 ((σ p₂.1).1 + (p₂.2.1 : ZMod q) * (σ p₂.1).2)
    simp only [toV, hu', hv', ↓reduceDIte,
      decodeVertex_encodeVertex hα (by omega : 0 < q) hsize] at h
    by_cases hi : p₁.1 = p₂.1
    · simp only [hi, ↓reduceDIte] at h
      have hjne : p₁.2 ≠ p₂.2 := fun hj => hne (by
        have hp : p₁ = p₂ := Prod.ext hi hj; rw [hp])
      rcases h with hj | hline
      · exact hjne hj
      · rw [← hi, uniqueLine_of_eval hq hjne (σ p₁.1).1 (σ p₁.1).2, hfalse p₁.1] at hline
        exact Bool.noConfusion hline
    · simp only [hi, ↓reduceDIte] at h
      split_ifs at h <;> exact h rfl
  rw [← hI_card]
  exact hI_indep.card_le_indepNum

/-- When `z = true` (`∀ i, X i (σ i) = true`), every independent set has cardinality at most
`4 * α - 1`, so `(misGraph X σ).indepNum ≤ 4 * α - 1`. -/
private theorem misGraph_indepNum_le [Fact q.Prime] (hα : 1 ≤ α) (hq : 2 * α < q)
    (X : Fin (2 * α) → ZMod q × ZMod q → Bool) (σ : Fin (2 * α) → ZMod q × ZMod q)
    (htrue : ∀ i, X i (σ i) = true) :
    (misGraph (n := n) hα hq X σ).indepNum ≤ 4 * α - 1 := by
  classical
  have : NeZero q := ⟨(Nat.Prime.ne_zero (Fact.out : q.Prime))⟩
  obtain ⟨I, hI_indep, hI_card⟩ := (misGraph hα hq X σ).exists_isNIndepSet_indepNum
  rw [← hI_card]
  -- Case 1: `I` contains a padding vertex (`v.1 ≥ 4 α² q`), adjacent to all other vertices.
  by_cases hpad : ∃ v ∈ I, ¬(v.1 < 4 * α ^ 2 * q)
  · rcases hpad with ⟨v, hvI, hv_not⟩
    have hsub : I ⊆ {v} := by
      intro u hu
      rw [Finset.mem_singleton]
      by_contra hne
      have hadj : (misGraph hα hq X σ).Adj u v := by
        refine ⟨hne, ?_⟩
        by_cases hu' : u.1 < 4 * α ^ 2 * q <;> simp [hu', hv_not]
      exact hI_indep hu hvI hne hadj
    have hle := Finset.card_le_card hsub
    rw [Finset.card_singleton] at hle
    omega
  push Not at hpad
  -- Case 2: All vertices of `I` are layer vertices.
  by_cases hemp : I = ∅
  · subst hemp; simp
  have hne : I.Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
  let layerOf (v : Fin n) : Fin (2 * α) :=
    if hv : v.1 < 4 * α ^ 2 * q then (decodeVertex hα (by omega : 0 < q) v hv).1
    else ⟨0, by omega⟩
  let layers : Finset (Fin (2 * α)) := I.image layerOf
  have hlayers_ne : layers.Nonempty := hne.image _
  let imax : Fin (2 * α) := layers.max' hlayers_ne
  obtain ⟨vmax, hvmax_I, hvmax_layer⟩ := Finset.mem_image.mp (Finset.max'_mem layers hlayers_ne)
  -- Partition `I` by `layerOf`: `I.card = ∑ i ∈ layers, (I.filter (layerOf · = i)).card`.
  have hpart := Finset.card_eq_sum_card_fiberwise (f := layerOf) (s := I) (t := layers)
    (fun v hv => Finset.mem_image_of_mem _ hv)
  rw [hpart]
  -- In layer `imax`, at most 1 vertex per group `j : Fin (2 * α)` (each group is a clique).
  have hmax_bound : (I.filter fun v => layerOf v = imax).card ≤ 2 * α := by
    let grpOf (v : Fin n) : Fin (2 * α) :=
      if hv : v.1 < 4 * α ^ 2 * q then (decodeVertex hα (by omega : 0 < q) v hv).2.1
      else ⟨0, by omega⟩
    have hinj : Set.InjOn grpOf (I.filter fun v => layerOf v = imax) := by
      intro u hu v hv hgrp
      simp only [Finset.mem_coe, Finset.mem_filter] at hu hv
      by_contra hne_uv
      have hu' := hpad u hu.1
      have hv' := hpad v hv.1
      have hi_eq : (decodeVertex hα (by omega : 0 < q) u hu').1 =
          (decodeVertex hα (by omega : 0 < q) v hv').1 := by
        have h1 := hu.2; have h2 := hv.2
        simp only [layerOf, hu', hv', ↓reduceDIte] at h1 h2
        exact h1.trans h2.symm
      have hj_eq : (decodeVertex hα (by omega : 0 < q) u hu').2.1 =
          (decodeVertex hα (by omega : 0 < q) v hv').2.1 := by
        simpa [grpOf, hu', hv'] using hgrp
      have hadj : (misGraph hα hq X σ).Adj u v := by
        refine ⟨hne_uv, ?_⟩
        simp only [hu', hv', ↓reduceDIte, hi_eq, hj_eq, true_or]
      exact hI_indep hu.1 hv.1 hne_uv hadj
    calc
      (I.filter fun v => layerOf v = imax).card
        = ((I.filter fun v => layerOf v = imax).image grpOf).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset (Fin (2 * α))).card := Finset.card_le_card (Finset.subset_univ _)
      _ = 2 * α := Fintype.card_fin _
  -- In every earlier layer `i < imax`, every vertex in `I` must lie on `σ i`,
  -- and `σ i` is a clique since `X i (σ i) = true`, so at most 1 vertex in layer `i`!
  have hearlier_bound : ∀ i ∈ layers.erase imax, (I.filter fun v => layerOf v = i).card ≤ 1 := by
    intro i hi
    have hi_ne : i ≠ imax := (Finset.mem_erase.mp hi).1
    have hi_le : i ≤ imax := Finset.le_max' layers i (Finset.mem_erase.mp hi).2
    have hi_lt : i < imax := lt_of_le_of_ne hi_le hi_ne
    rw [Finset.card_le_one]
    intro u hu v hv
    simp only [Finset.mem_filter] at hu hv
    by_contra hne_uv
    have hu' := hpad u hu.1
    have hv' := hpad v hv.1
    have hvmax' := hpad vmax hvmax_I
    have hdu_i : (decodeVertex hα (by omega : 0 < q) u hu').1 = i := by
      simpa [layerOf, hu'] using hu.2
    have hdv_i : (decodeVertex hα (by omega : 0 < q) v hv').1 = i := by
      simpa [layerOf, hv'] using hv.2
    have hdmax_i : (decodeVertex hα (by omega : 0 < q) vmax hvmax').1 = imax := by
      simpa [layerOf, hvmax'] using hvmax_layer
    -- Show `u` and `v` both lie on the revealed line `σ i`.
    have honLine : ∀ w ∈ I, (hw : w.1 < 4 * α ^ 2 * q) →
        (decodeVertex hα (by omega : 0 < q) w hw).1 = i →
        (decodeVertex hα (by omega : 0 < q) w hw).2.2 =
          (σ i).1 + ((decodeVertex hα (by omega : 0 < q) w hw).2.1.1 : ZMod q) * (σ i).2 := by
      intro w hwI hw hwi
      by_contra hnot
      have hw_ne : w ≠ vmax := by
        intro heq; subst heq; exact hi_ne (hwi.symm.trans hdmax_i)
      have hadj : (misGraph hα hq X σ).Adj w vmax := by
        refine ⟨hw_ne, ?_⟩
        simp only [hw, hvmax', ↓reduceDIte, hwi, hdmax_i, hi_ne, hi_lt, ↓reduceIte]
        exact hnot
      exact hI_indep hwI hvmax_I hw_ne hadj
    have hu_line := honLine u hu.1 hu' hdu_i
    have hv_line := honLine v hv.1 hv' hdv_i
    -- Now `u` and `v` are adjacent (either same group, or distinct groups on clique `σ i`).
    have hadj : (misGraph hα hq X σ).Adj u v := by
      refine ⟨hne_uv, ?_⟩
      simp only [hu', hv', ↓reduceDIte, hdu_i, hdv_i]
      by_cases hj : (decodeVertex hα (by omega : 0 < q) u hu').2.1 =
          (decodeVertex hα (by omega : 0 < q) v hv').2.1
      · exact Or.inl hj
      · right
        rw [hu_line, hv_line, uniqueLine_of_eval hq hj (σ i).1 (σ i).2, htrue i]
    exact hI_indep hu.1 hv.1 hne_uv hadj
  have hsum_er :
      ∑ i ∈ layers.erase imax, (I.filter fun v => layerOf v = i).card ≤ 2 * α - 1 := by
    calc
      ∑ i ∈ layers.erase imax, (I.filter fun v => layerOf v = i).card
        ≤ ∑ _i ∈ layers.erase imax, 1 := Finset.sum_le_sum hearlier_bound
      _ = (layers.erase imax).card := by simp
      _ = layers.card - 1 := Finset.card_erase_of_mem (Finset.max'_mem layers hlayers_ne)
      _ ≤ 2 * α - 1 := by
          have : layers.card ≤ 2 * α := by
            calc
              layers.card ≤ (Finset.univ : Finset (Fin (2 * α))).card :=
                Finset.card_le_card (Finset.subset_univ _)
              _ = 2 * α := Fintype.card_fin _
          omega
  rw [← Finset.add_sum_erase layers _ (Finset.max'_mem layers hlayers_ne)]
  calc
    (I.filter fun v => layerOf v = imax).card +
        ∑ i ∈ layers.erase imax, (I.filter fun v => layerOf v = i).card
      ≤ 2 * α + (2 * α - 1) := Nat.add_le_add hmax_bound hsum_er
    _ = 4 * α - 1 := by omega

/-- Local adjacency predicate for layer `i` (and earlier layers `0..i-1`) using ONLY `X_i` and the
previously revealed indices `σ_{< i}` on the blackboard. -/
private noncomputable def misAdjPrefix [Fact q.Prime] (hα : 1 ≤ α) (hq : 2 * α < q)
    (i : Fin (2 * α)) (Xi : ZMod q × ZMod q → Bool)
    (σPrev : Fin i.1 → ZMod q × ZMod q)
    (u v : Fin n) : Bool :=
  let := Classical.decEq (Fin n)
  let := Classical.decEq (Fin (2 * α))
  let := Classical.decEq (ZMod q)
  if u = v then false
  else if hu : u.1 < 4 * α ^ 2 * q then
    if hv : v.1 < 4 * α ^ 2 * q then
      let du := decodeVertex hα (by omega : 0 < q) u hu
      let dv := decodeVertex hα (by omega : 0 < q) v hv
      if du.1 = dv.1 then
        decide (du.2.1 = dv.2.1) || Xi (uniqueLine du.2.1 du.2.2 dv.2.1 dv.2.2)
      else if hlt : du.1.1 < i.1 then
        let s := σPrev ⟨du.1.1, hlt⟩
        decide (du.2.2 ≠ s.1 + (du.2.1.1 : ZMod q) * s.2)
      else true
    else true
  else true

private theorem misAdjPrefix_eq_misAdj [Fact q.Prime] (hα : 1 ≤ α) (hq : 2 * α < q)
    (X : Fin (2 * α) → ZMod q × ZMod q → Bool) (σ : Fin (2 * α) → ZMod q × ZMod q)
    (i : Fin (2 * α)) {u v : Fin n} (huv : u.1 < v.1)
    (hv_lo : i.1 * (2 * α * q) ≤ v.1) (hv_hi : v.1 < (i.1 + 1) * (2 * α * q)) :
    misAdjPrefix hα hq i (X i) (fun r => σ ⟨r.1, r.2.trans i.2⟩) u v =
      @decide ((misGraph hα hq X σ).Adj u v) (Classical.dec _) := by
  have hmul : 4 * α ^ 2 * q = (2 * α) * (2 * α * q) := by ring
  have hv_lt : v.1 < 4 * α ^ 2 * q := by
    have : (i.1 + 1) * (2 * α * q) ≤ (2 * α) * (2 * α * q) := Nat.mul_le_mul_right _ i.2
    linarith
  have hu_lt : u.1 < 4 * α ^ 2 * q := huv.trans hv_lt
  have hne : u ≠ v := fun h => (ne_of_lt huv) (congrArg Fin.val h)
  have hdv : (decodeVertex hα (by omega : 0 < q) v hv_lt).1 = i := by
    ext
    dsimp only [decodeVertex]
    have hq0 : 0 < q := by omega
    have h1 : i.1 ≤ v.1 / (2 * α * q) :=
      (Nat.le_div_iff_mul_le (by positivity)).mpr hv_lo
    have h2 : v.1 / (2 * α * q) < i.1 + 1 := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hv_hi)
    omega
  have hdu_le : (decodeVertex hα (by omega : 0 < q) u hu_lt).1.1 ≤ i.1 := by
    dsimp only [decodeVertex]
    have : u.1 / (2 * α * q) < i.1 + 1 :=
      Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact huv.trans hv_hi)
    omega
  simp only [misAdjPrefix, misGraph, misAdj, hne, ↓reduceIte, hu_lt, hv_lt, ↓reduceDIte, hdv]
  by_cases hi : (decodeVertex hα (by omega : 0 < q) u hu_lt).1 = i
  · simp only [hi, ↓reduceIte, ↓reduceDIte]
    cases h1 : decide ((decodeVertex hα (by omega : 0 < q) u hu_lt).2.1 =
        (decodeVertex hα (by omega : 0 < q) v hv_lt).2.1) <;>
    cases h2 : X i (uniqueLine _ _ _ _) <;> simp_all
  · have hlt : (decodeVertex hα (by omega : 0 < q) u hu_lt).1.1 < i.1 :=
      lt_of_le_of_ne hdu_le fun h => hi (Fin.ext h)
    have hlt' : (decodeVertex hα (by omega : 0 < q) u hu_lt).1 < i := hlt
    have hfin : (⟨(decodeVertex hα (by omega : 0 < q) u hu_lt).1.1, hlt.trans i.2⟩ : Fin (2 * α)) =
        (decodeVertex hα (by omega : 0 < q) u hu_lt).1 := by ext; rfl
    simp only [hi, ↓reduceIte, hlt, ↓reduceDIte, hlt', hfin]
    have hbool : ∀ a b : Bool, (a = true ↔ b = true) → a = b := by decide
    exact hbool _ _ (by simp only [decide_eq_true_eq, hne, ne_eq, not_false_eq_true, true_and])

/-- Advance `alg` through vertices `lo, lo + 1, ..., hi - 1` using an arbitrary adjacency oracle
`adj u v` (for `u < v`). -/
private def runRange {n s : ℕ} (alg : VertexArrivalAlg n s)
    (adj : Fin n → Fin n → Bool) (lo : ℕ) (st : Fin s → Bool) :
    (len : ℕ) → lo + len ≤ n → (Fin s → Bool)
  | 0, _ => st
  | len + 1, hle =>
      let prev := runRange alg adj lo st len (by omega)
      alg.step ⟨lo + len, by omega⟩ prev fun r => adj ⟨r.1, by omega⟩ ⟨lo + len, by omega⟩

private theorem runRange_eq_runStateUpTo {n s : ℕ} (alg : VertexArrivalAlg n s)
    (G : SimpleGraph (Fin n)) (adj : Fin n → Fin n → Bool) (lo : ℕ) (st : Fin s → Bool)
    (len : ℕ) (hle : lo + len ≤ n)
    (hst : st = alg.runStateUpTo G (Equiv.refl _) lo (by omega))
    (hadj : ∀ u v : Fin n, u.1 < v.1 → lo ≤ v.1 → v.1 < lo + len →
      adj u v = @decide (G.Adj u v) (Classical.dec _)) :
    runRange alg adj lo st len hle = alg.runStateUpTo G (Equiv.refl _) (lo + len) hle := by
  induction len with
  | zero => simpa [runRange] using hst
  | succ len ih =>
    simp only [runRange]
    change alg.step ⟨lo + len, by omega⟩ (runRange alg adj lo st len (by omega)) _ =
      alg.step ⟨lo + len, by omega⟩ (alg.runStateUpTo G (Equiv.refl _) (lo + len) (by omega)) _
    rw [ih (by omega) hst fun u v huv hvlo hvhi => hadj u v huv hvlo (by omega)]
    congr 1
    funext r
    exact hadj ⟨r.1, by omega⟩ ⟨lo + len, by omega⟩ r.2 (Nat.le_add_right lo len)
      (Nat.lt_succ_self (lo + len))

/-- Build the `(2 * α)`-round blackboard protocol simulating `alg` on `misGraph`. -/
private noncomputable def misSimProtocolAux [Fact q.Prime] (hα : 1 ≤ α) (hq : 2 * α < q)
    (hsize : 4 * α ^ 2 * q ≤ n) {s : ℕ} (alg : VertexArrivalAlg n s) :
    (d : ℕ) → (hd : d ≤ 2 * α) → (st : Fin s → Bool) →
    (σPrev : Fin (2 * α - d) → ZMod q × ZMod q) →
    BlackboardProtocol d (fun _ => ZMod q × ZMod q → Bool) (fun _ => ZMod q × ZMod q)
  | 0, _, st, _ =>
      let finalSt :=
        runRange alg (fun _ _ => true) (4 * α ^ 2 * q) st (n - 4 * α ^ 2 * q) (by omega)
      BlackboardProtocol.finish (decide (alg.output finalSt < 4 * α))
  | d + 1, hd, st, σPrev =>
      let m := 2 * α - (d + 1)
      have hm : m < 2 * α := by omega
      let i : Fin (2 * α) := ⟨m, hm⟩
      let nextSt (Xi : ZMod q × ZMod q → Bool) : Fin s → Bool :=
        runRange alg (misAdjPrefix hα hq i Xi σPrev) (m * (2 * α * q)) st (2 * α * q) (by
          have h1 : (m + 1) * (2 * α * q) ≤ (2 * α) * (2 * α * q) :=
            Nat.mul_le_mul_right _ hm
          have h2 : (2 * α) * (2 * α * q) = 4 * α ^ 2 * q := by ring
          linarith)
      BlackboardProtocol.round (MsgTree.sendBits s nextSt fun st' σi =>
        let σPrev' : ∀ r : Fin (2 * α - d), ZMod q × ZMod q := fun r =>
          if hr : r.1 < m then σPrev ⟨r.1, hr⟩ else σi
        misSimProtocolAux hα hq hsize alg d (by omega) st' σPrev')

private theorem eval_misSimProtocolAux [Fact q.Prime] (hα : 1 ≤ α) (hq : 2 * α < q)
    (hsize : 4 * α ^ 2 * q ≤ n) {s : ℕ} (alg : VertexArrivalAlg n s)
    (X : Fin (2 * α) → ZMod q × ZMod q → Bool) (σ : Fin (2 * α) → ZMod q × ZMod q) :
    ∀ (d : ℕ) (hd : d ≤ 2 * α) (st : Fin s → Bool)
      (σPrev : Fin (2 * α - d) → ZMod q × ZMod q),
      st = alg.runStateUpTo (misGraph hα hq X σ) (Equiv.refl _)
        ((2 * α - d) * (2 * α * q)) (by
          have h1 : (2 * α - d) * (2 * α * q) ≤ (2 * α) * (2 * α * q) :=
            Nat.mul_le_mul_right _ (Nat.sub_le _ _)
          have : (2 * α) * (2 * α * q) = 4 * α ^ 2 * q := by ring
          linarith) →
      (∀ r : Fin (2 * α - d), σPrev r = σ ⟨r.1, by omega⟩) →
      (misSimProtocolAux hα hq hsize alg d hd st σPrev).eval
        (fun j => X ⟨2 * α - d + j.1, by omega⟩) (fun j => σ ⟨2 * α - d + j.1, by omega⟩) =
        decide (alg.run (misGraph hα hq X σ) (Equiv.refl _) < 4 * α)
  | 0, _, st, σPrev, hst, _ => by
    have hrun_congr : ∀ {m₁ m₂ : ℕ} (h₁ : m₁ ≤ n) (h₂ : m₂ ≤ n), m₁ = m₂ →
        alg.runStateUpTo (misGraph hα hq X σ) (Equiv.refl _) m₁ h₁ =
        alg.runStateUpTo (misGraph hα hq X σ) (Equiv.refl _) m₂ h₂ := by
      rintro _ _ _ _ rfl; rfl
    have hmul : (2 * α - 0) * (2 * α * q) = 4 * α ^ 2 * q := by
      simp only [Nat.sub_zero]; ring
    have hst' : st = alg.runStateUpTo (misGraph hα hq X σ) (Equiv.refl _)
        (4 * α ^ 2 * q) hsize :=
      hst.trans (hrun_congr _ hsize hmul)
    have hrun := runRange_eq_runStateUpTo alg (misGraph hα hq X σ) (fun _ _ => true)
      (4 * α ^ 2 * q) st (n - 4 * α ^ 2 * q) (by omega) hst' (by
        intro u v huv hvlo _
        have hne : u ≠ v := fun h => (ne_of_lt huv) (congrArg Fin.val h)
        have hnot : ¬(v.1 < 4 * α ^ 2 * q) := not_lt.mpr hvlo
        have hadj : (misGraph hα hq X σ).Adj u v := by
          refine ⟨hne, ?_⟩
          by_cases hu : u.1 < 4 * α ^ 2 * q <;> simp [hu, hnot]
        simp [hadj])
    have hn_eq : 4 * α ^ 2 * q + (n - 4 * α ^ 2 * q) = n := Nat.add_sub_cancel' hsize
    simp only [misSimProtocolAux, BlackboardProtocol.eval_finish, VertexArrivalAlg.run]
    rw [hrun, hrun_congr (by omega) le_rfl hn_eq]
    rfl
  | d + 1, hd, st, σPrev, hst, hσ => by
    let m := 2 * α - (d + 1)
    have hm : m < 2 * α := by omega
    let i : Fin (2 * α) := ⟨m, hm⟩
    have hσ_eq : σPrev = fun r => σ ⟨r.1, r.2.trans hm⟩ := funext hσ
    have hstep := runRange_eq_runStateUpTo alg (misGraph hα hq X σ)
      (misAdjPrefix hα hq i (X i) σPrev) (m * (2 * α * q)) st (2 * α * q) (by
        have h1 : (m + 1) * (2 * α * q) ≤ (2 * α) * (2 * α * q) := Nat.mul_le_mul_right _ hm
        have h2 : (2 * α) * (2 * α * q) = 4 * α ^ 2 * q := by ring
        linarith) hst (by
        intro u v huv hvlo hvhi
        rw [hσ_eq]
        exact misAdjPrefix_eq_misAdj hα hq X σ i huv hvlo (by linarith))
    simp only [misSimProtocolAux, BlackboardProtocol.eval_round, MsgTree.run_sendBits]
    have h0 : (⟨2 * α - (d + 1) + (0 : Fin (d + 1)).1, by omega⟩ : Fin (2 * α)) = i := by
      ext; simp [i, m]
    rw [h0]
    have htailX : (fun j : Fin d => X ⟨2 * α - (d + 1) + j.succ.1, by omega⟩) =
        fun j : Fin d => X ⟨2 * α - d + j.1, by omega⟩ := by
      funext j; congr 1; ext; simp only [Fin.val_succ]; omega
    have htailσ : (fun j : Fin d => σ ⟨2 * α - (d + 1) + j.succ.1, by omega⟩) =
        fun j : Fin d => σ ⟨2 * α - d + j.1, by omega⟩ := by
      funext j; congr 1; ext; simp only [Fin.val_succ]; omega
    rw [htailX, htailσ]
    refine eval_misSimProtocolAux hα hq hsize alg X σ d (by omega) _ _ ?_ ?_
    · rw [hstep]
      have hmul_eq : m * (2 * α * q) + 2 * α * q = (2 * α - d) * (2 * α * q) := by
        have : m + 1 = 2 * α - d := by omega
        rw [← this]; ring
      have hrun_congr : ∀ {m₁ m₂ : ℕ} (h₁ : m₁ ≤ n) (h₂ : m₂ ≤ n), m₁ = m₂ →
          alg.runStateUpTo (misGraph hα hq X σ) (Equiv.refl _) m₁ h₁ =
          alg.runStateUpTo (misGraph hα hq X σ) (Equiv.refl _) m₂ h₂ := by
        rintro _ _ _ _ rfl; rfl
      exact hrun_congr _ _ hmul_eq
    · intro r
      split_ifs with hr
      · exact hσ ⟨r.1, hr⟩
      · have hreq : r.1 = m := by omega
        congr 1; ext; exact hreq.symm

private theorem commAt_misSimProtocolAux [Fact q.Prime] (hα : 1 ≤ α) (hq : 2 * α < q)
    (hsize : 4 * α ^ 2 * q ≤ n) {s : ℕ} (alg : VertexArrivalAlg n s) :
    ∀ (d : ℕ) (hd : d ≤ 2 * α) (st : Fin s → Bool)
      (σPrev : Fin (2 * α - d) → ZMod q × ZMod q)
      (x : Fin d → ZMod q × ZMod q → Bool) (r : Fin d → ZMod q × ZMod q),
      (misSimProtocolAux hα hq hsize alg d hd st σPrev).commAt x r = d * s
  | 0, _, _, _, _, _ => by simp [misSimProtocolAux, BlackboardProtocol.commAt_finish]
  | d + 1, hd, st, σPrev, x, r => by
    simp only [misSimProtocolAux, BlackboardProtocol.commAt_round,
      MsgTree.transcript_length_sendBits, MsgTree.run_sendBits,
      commAt_misSimProtocolAux hα hq hsize alg d (by omega)]
    ring

end MISConstruction

/-- **Proposition 4.1** (`prop:chain-ind-sets`, `applications.tex:18-20`, Cormode–Dark–Konrad 2019
Thm. 9): for any real `α ≥ 1` (with `a := ⌈α⌉`) and `n ≥ 16 a³`, any `s`-bit randomized
vertex-arrival streaming algorithm achieving an `α`-approximation to MIS on `n`-vertex graphs with
error `≤ 1 / 3` yields a public-coin blackboard protocol for `chain_{n² / (64 a⁴), 2 a}`
communicating at most `2 a * s` bits with error `≤ 1 / 3`. -/
theorem chain_of_vertexArrivalMIS {n s : ℕ} {α : ℝ} (hα : 1 ≤ α)
    (hn : 16 * (Nat.ceil α) ^ 3 ≤ n)
    (μ : PMF (VertexArrivalAlg n s)) (happrox : ApproximatesMIS n s α μ) :
    let a : ℕ := Nat.ceil α
    let N := n ^ 2 / (64 * a ^ 4)
    ∃ ν : PMF (BlackboardProtocol (2 * a) (fun _ => Fin N → Bool) (fun _ => Fin N)),
      (blackboardRandomizedCost (2 * a) (fun _ => Fin N → Bool) (fun _ => Fin N)).Solves
        ν (1 / 3) (ChainRel N (2 * a)) (ChainPromise N (2 * a)) ∧
      maxCost (blackboardRandomizedCost (2 * a) (fun _ => Fin N → Bool) (fun _ => Fin N)).cost ν ≤
        2 * a * s := by
  classical
  intro a N
  have ha1 : 1 ≤ a := Nat.one_le_ceil_iff.mpr (by linarith)
  have ha_ge : α ≤ (a : ℝ) := Nat.le_ceil α
  -- Pick prime `q` with `m < q ≤ 2 * m` where `m = n / (8 * a ^ 2)` via Bertrand's postulate.
  set m := n / (8 * a ^ 2)
  have hm_ge : 2 * a ≤ m := (Nat.le_div_iff_mul_le (by positivity)).mpr (by nlinarith)
  have hm_ne : m ≠ 0 := by omega
  obtain ⟨q, hq_prime, hmq, hq2m⟩ := Nat.exists_prime_lt_and_le_two_mul m hm_ne
  have : Fact q.Prime := ⟨hq_prime⟩
  have : NeZero q := ⟨hq_prime.ne_zero⟩
  have hq_gt : 2 * a < q := lt_of_le_of_lt hm_ge hmq
  have hsize : 4 * a ^ 2 * q ≤ n := by
    have h1 : m * (8 * a ^ 2) ≤ n := Nat.div_mul_le_self n (8 * a ^ 2)
    have h2 : q * (4 * a ^ 2) ≤ (2 * m) * (4 * a ^ 2) := Nat.mul_le_mul_right _ hq2m
    linarith
  have hNq : N ≤ q * q := by
    have hlt : n < q * (8 * a ^ 2) := by
      have h1 : n < (m + 1) * (8 * a ^ 2) := by
        have hlt' := Nat.lt_div_mul_add (a := n) (b := 8 * a ^ 2) (by positivity)
        change n < m * (8 * a ^ 2) + 8 * a ^ 2 at hlt'
        linarith
      have h2 : (m + 1) * (8 * a ^ 2) ≤ q * (8 * a ^ 2) := Nat.mul_le_mul_right _ hmq
      exact lt_of_lt_of_le h1 h2
    have hsq : n ^ 2 < (q * q) * (64 * a ^ 4) := by nlinarith
    exact le_of_lt (Nat.div_lt_of_lt_mul (by linarith))
  -- Embed `Fin N` into `ZMod q × ZMod q` via `(idx / q, idx % q)`.
  let toPair (idx : Fin N) : ZMod q × ZMod q :=
    (((idx.1 / q : ℕ) : ZMod q), ((idx.1 % q : ℕ) : ZMod q))
  have htoPair_inj : Function.Injective toPair := by
    intro u v heq
    have hu_lt : u.1 < q * q := u.2.trans_le hNq
    have hv_lt : v.1 < q * q := v.2.trans_le hNq
    have hdiv_eq : u.1 / q = v.1 / q := by
      have h := congrArg (fun p : ZMod q × ZMod q => p.1.val) heq
      simp only [toPair, ZMod.val_natCast] at h
      rw [Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul hu_lt),
        Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul hv_lt)] at h
      exact h
    have hmod_eq : u.1 % q = v.1 % q := by
      have h := congrArg (fun p : ZMod q × ZMod q => p.2.val) heq
      simp only [toPair, ZMod.val_natCast] at h
      rw [Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega)),
        Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega))] at h
      exact h
    ext
    have hu := Nat.div_add_mod u.1 q
    have hv := Nat.div_add_mod v.1 q
    rw [← hu, ← hv, hdiv_eq, hmod_eq]
  let padX (X : Fin N → Bool) : ZMod q × ZMod q → Bool := fun p =>
    if h : ∃ idx : Fin N, toPair idx = p then X h.choose else false
  have hpadX_apply (X : Fin N → Bool) (idx : Fin N) : padX X (toPair idx) = X idx := by
    have hex : ∃ i : Fin N, toPair i = toPair idx := ⟨idx, rfl⟩
    simp only [padX, hex, ↓reduceDIte]
    rw [htoPair_inj hex.choose_spec]
  -- Map each `VertexArrivalAlg n s` to a `BlackboardProtocol (2 * a)` for `chain_{N, 2a}`.
  let simProto (alg : VertexArrivalAlg n s) :
      BlackboardProtocol (2 * a) (fun _ => Fin N → Bool) (fun _ => Fin N) :=
    (misSimProtocolAux ha1 hq_gt hsize alg (2 * a) le_rfl alg.init
      (fun r => absurd r.2 (by omega))).comap (fun _ => padX) (fun _ => toPair)
  refine ⟨μ.map simProto, ?_, ?_⟩
  · intro p hp
    rcases mem_chainPromise_iff.mp hp with ⟨z, hz⟩
    let X' : Fin (2 * a) → ZMod q × ZMod q → Bool := fun i => padX (p.1 i)
    let σ' : Fin (2 * a) → ZMod q × ZMod q := fun i => toPair (p.2 i)
    let G := misGraph (n := n) ha1 hq_gt X' σ'
    have hX'_at : ∀ i, X' i (σ' i) = z := fun i => by
      simp only [X', σ', hpadX_apply, hz i]
    have heval (alg : VertexArrivalAlg n s) :
        (simProto alg).eval p.1 p.2 = decide (alg.run G (Equiv.refl _) < 4 * a) := by
      simp only [simProto, BlackboardProtocol.eval_comap]
      have h1 := eval_misSimProtocolAux ha1 hq_gt hsize alg X' σ' (2 * a) le_rfl alg.init
        (fun r => absurd r.2 (by omega))
        (by
          have h0 : (2 * a - 2 * a) * (2 * a * q) = 0 := by simp
          have hcongr : ∀ {m : ℕ} (hm : m ≤ n), m = 0 →
              alg.runStateUpTo G (Equiv.refl _) m hm = alg.init := by
            rintro _ _ rfl; rfl
          exact (hcongr _ h0).symm)
        (fun r => absurd r.2 (by omega))
      have hXeq : (fun j : Fin (2 * a) => X' ⟨2 * a - 2 * a + j.1, by omega⟩) = X' := by
        funext j; congr 1; ext; simp
      have hσeq : (fun j : Fin (2 * a) => σ' ⟨2 * a - 2 * a + j.1, by omega⟩) = σ' := by
        funext j; congr 1; ext; simp
      rw [hXeq, hσeq] at h1
      exact h1
    refine le_trans ?_ (happrox G (Equiv.refl _))
    simp only [RandomizedCost.errorProb, Cslib.Probability.PMF.errorProb,
      blackboardRandomizedCost_eval, PMF.toOuterMeasure_map_apply]
    apply ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
    apply μ.toOuterMeasure.mono
    intro alg halg
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, heval, chainRel_iff] at halg ⊢
    rintro ⟨hle, hge⟩
    apply halg
    intro i
    rw [hz i]
    cases z
    · -- `z = false`: `G.indepNum ≥ 4 a²`, so `a * alg.run ≥ α * alg.run ≥ 4 a²`, output `false`.
      have hind : 4 * a ^ 2 ≤ G.indepNum := misGraph_indepNum_ge ha1 hq_gt hsize X' σ' hX'_at
      have hind_r : (4 * (a : ℝ) ^ 2) ≤ (G.indepNum : ℝ) := by exact_mod_cast hind
      have hle_a : (G.indepNum : ℝ) ≤ (a : ℝ) * (alg.run G (Equiv.refl _) : ℝ) :=
        hge.trans (mul_le_mul_of_nonneg_right ha_ge (Nat.cast_nonneg _))
      have ha_pos : (0 : ℝ) < a := by exact_mod_cast ha1
      have hrun_r : (4 * (a : ℝ)) ≤ (alg.run G (Equiv.refl _) : ℝ) := by nlinarith
      have hrun_ge : 4 * a ≤ alg.run G (Equiv.refl _) := by exact_mod_cast hrun_r
      simp [not_lt.mpr hrun_ge]
    · -- `z = true`: `G.indepNum ≤ 4 a - 1`, so `alg.run ≤ 4 a - 1 < 4 a`, output = `true`.
      have hind : G.indepNum ≤ 4 * a - 1 := misGraph_indepNum_le (n := n) ha1 hq_gt X' σ' hX'_at
      have hrun_lt : alg.run G (Equiv.refl _) < 4 * a := by omega
      simp [hrun_lt]
  · refine maxCost_le_iff.mpr fun π hπ => ?_
    obtain ⟨alg, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hπ
    have hcost : (simProto alg).worstCaseCost ≤ 2 * a * s := by
      rw [BlackboardProtocol.worstCaseCost_le_iff]
      intro x r
      simp only [simProto, BlackboardProtocol.commAt_comap,
        commAt_misSimProtocolAux ha1 hq_gt hsize alg (2 * a) le_rfl]
      exact le_rfl
    rw [blackboardRandomizedCost_cost]
    exact Nat.cast_le.mpr hcost

/-- **Corollary 4.2** (`cor:ind-sets`, `applications.tex:25-27`): for any real `α ≥ 1` (with
`a := ⌈α⌉`) and `n ≥ 16 a³`, any `s`-bit randomized vertex-arrival streaming algorithm giving an
`α`-approximation to MIS on `n`-vertex graphs with success probability `≥ 2 / 3` requires
`s ≥ (n² / (64 a⁴)) / (150 a) - log₂ (n² / (64 a⁴))` bits of space. -/
theorem vertexArrivalMIS_space_lower_bound {n s : ℕ} {α : ℝ} (hα : 1 ≤ α)
    (hn : 16 * (Nat.ceil α) ^ 3 ≤ n)
    (μ : PMF (VertexArrivalAlg n s)) (happrox : ApproximatesMIS n s α μ) :
    let a : ℕ := Nat.ceil α
    let N : ℕ := n ^ 2 / (64 * a ^ 4)
    (N : ℝ) / (150 * (a : ℝ)) - Real.logb 2 N ≤ (s : ℝ) := by
  intro a N
  have ha1 : 1 ≤ a := Nat.one_le_ceil_iff.mpr (by linarith)
  have hN1 : 1 ≤ N := (Nat.le_div_iff_mul_le (by positivity)).mpr (by
    have hpow : a ^ 4 ≤ a ^ 6 := Nat.pow_le_pow_right ha1 (by norm_num)
    calc
      1 * (64 * a ^ 4) ≤ 256 * a ^ 4 := by omega
      _ ≤ 256 * a ^ 6 := Nat.mul_le_mul_left 256 hpow
      _ = (16 * a ^ 3) * (16 * a ^ 3) := by ring
      _ ≤ n * n := Nat.mul_le_mul hn hn
      _ = n ^ 2 := by ring)
  obtain ⟨ν, hsol, hcost⟩ := chain_of_vertexArrivalMIS hα hn μ happrox
  have hlb := (chain_comm_lower_bound hN1 (by omega : 1 ≤ 2 * a) ν hsol hcost).1
  have h2a_pos : (0 : ℝ) < 2 * (a : ℝ) := by positivity
  push_cast at hlb
  have hdiv := div_le_div_of_nonneg_right hlb h2a_pos.le
  have hlhs : ((N : ℝ) / 75 - 2 * (a : ℝ) * Real.logb 2 N) / (2 * (a : ℝ)) =
      (N : ℝ) / (150 * (a : ℝ)) - Real.logb 2 N := by
    field_simp; ring
  have hrhs : (2 * (a : ℝ) * (s : ℝ)) / (2 * (a : ℝ)) = (s : ℝ) := by field_simp
  rw [hlhs, hrhs] at hdiv
  exact hdiv

/-- Pure real-`α` form of **Corollary 4.2** (`cor:ind-sets`, `applications.tex:25-27`):
for any real `α ≥ 1` and `n ≥ 128 α³`, any `s`-bit randomized vertex-arrival streaming algorithm
achieving an `α`-approximation to MIS on `n`-vertex graphs with success probability `≥ 2 / 3`
satisfies `n² / (307200 α⁵) - 2 log₂ n ≤ s` (`= Ω(n² / α⁵ - log n)`). -/
theorem vertexArrivalMIS_space_lower_bound_real {n s : ℕ} {α : ℝ} (hα : 1 ≤ α)
    (hn : 128 * α ^ 3 ≤ (n : ℝ))
    (μ : PMF (VertexArrivalAlg n s)) (happrox : ApproximatesMIS n s α μ) :
    (n : ℝ) ^ 2 / (307200 * α ^ 5) - 2 * Real.logb 2 n ≤ (s : ℝ) := by
  set a : ℕ := Nat.ceil α
  have ha1 : 1 ≤ a := Nat.one_le_ceil_iff.mpr (by linarith)
  have ha_le : (a : ℝ) ≤ 2 * α := by
    have hceil_lt : (a : ℝ) < α + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  have hn_a : 16 * a ^ 3 ≤ n := by
    have h1 : (16 * (a : ℝ) ^ 3) ≤ 128 * α ^ 3 := by
      have hpow : (a : ℝ) ^ 3 ≤ (2 * α) ^ 3 := by
        gcongr
      nlinarith
    exact_mod_cast (h1.trans hn)
  have hlb := vertexArrivalMIS_space_lower_bound hα hn_a μ happrox
  dsimp only at hlb
  set N : ℕ := n ^ 2 / (64 * a ^ 4)
  have hN1 : 1 ≤ N := (Nat.le_div_iff_mul_le (by positivity)).mpr (by
    have hpow : a ^ 4 ≤ a ^ 6 := Nat.pow_le_pow_right ha1 (by norm_num)
    calc
      1 * (64 * a ^ 4) ≤ 256 * a ^ 4 := by omega
      _ ≤ 256 * a ^ 6 := Nat.mul_le_mul_left 256 hpow
      _ = (16 * a ^ 3) * (16 * a ^ 3) := by ring
      _ ≤ n * n := Nat.mul_le_mul hn_a hn_a
      _ = n ^ 2 := by ring)
  have hN_ge : (n : ℝ) ^ 2 / (64 * (a : ℝ) ^ 4) - 1 ≤ (N : ℝ) := by
    have hlt : n ^ 2 < (N + 1) * (64 * a ^ 4) := by
      have h := Nat.lt_div_mul_add (a := n ^ 2) (b := 64 * a ^ 4) (by positivity)
      change n ^ 2 < N * (64 * a ^ 4) + 64 * a ^ 4 at h
      linarith
    have hlt_r : (n : ℝ) ^ 2 < ((N : ℝ) + 1) * (64 * (a : ℝ) ^ 4) := by exact_mod_cast hlt
    have hpos : (0 : ℝ) < 64 * (a : ℝ) ^ 4 := by positivity
    have hdiv : (n : ℝ) ^ 2 / (64 * (a : ℝ) ^ 4) < (N : ℝ) + 1 :=
      (div_lt_iff₀ hpos).mpr hlt_r
    linarith
  have hN_le : (N : ℝ) ≤ (n : ℝ) ^ 2 / 64 := by
    have h1 : N * (64 * a ^ 4) ≤ n ^ 2 := Nat.div_mul_le_self _ _
    have ha4 : 1 ≤ a ^ 4 := one_le_pow₀ ha1
    have h2 : N * 64 ≤ N * (64 * a ^ 4) := by nlinarith
    have h3 : (N : ℝ) * 64 ≤ (n : ℝ) ^ 2 := by exact_mod_cast (h2.trans h1)
    linarith
  have hn_pos : (0 : ℝ) < n := by
    have : (0 : ℝ) < 128 * α ^ 3 := by positivity
    linarith
  have hlog_le : Real.logb 2 (N : ℝ) ≤ 2 * Real.logb 2 (n : ℝ) - 6 := by
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
    have h1 : Real.logb 2 (N : ℝ) ≤ Real.logb 2 ((n : ℝ) ^ 2 / 64) :=
      Real.logb_le_logb_of_le (by norm_num) hN_pos hN_le
    have h2 : Real.logb 2 ((n : ℝ) ^ 2 / 64) = 2 * Real.logb 2 (n : ℝ) - 6 := by
      rw [Real.logb_div (pow_ne_zero 2 hn_pos.ne') (by norm_num),
        Real.logb_pow, show (64 : ℝ) = (2 : ℝ) ^ (6 : ℕ) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num)]
      norm_num
    linarith
  have ha_pos : (0 : ℝ) < a := by exact_mod_cast ha1
  have hterm1 : (n : ℝ) ^ 2 / (307200 * α ^ 5) - 1 / (150 * (a : ℝ)) ≤
      (N : ℝ) / (150 * (a : ℝ)) := by
    have hdiv1 : ((n : ℝ) ^ 2 / (64 * (a : ℝ) ^ 4) - 1) / (150 * (a : ℝ)) ≤
        (N : ℝ) / (150 * (a : ℝ)) :=
      div_le_div_of_nonneg_right hN_ge (by positivity)
    have hpow5 : (a : ℝ) ^ 5 ≤ (2 * α) ^ 5 := by gcongr
    have hden : 9600 * (a : ℝ) ^ 5 ≤ 307200 * α ^ 5 := by linarith
    have hfrac : (n : ℝ) ^ 2 / (307200 * α ^ 5) ≤ (n : ℝ) ^ 2 / (9600 * (a : ℝ) ^ 5) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    have heq : ((n : ℝ) ^ 2 / (64 * (a : ℝ) ^ 4) - 1) / (150 * (a : ℝ)) =
        (n : ℝ) ^ 2 / (9600 * (a : ℝ) ^ 5) - 1 / (150 * (a : ℝ)) := by
      field_simp; ring
    linarith
  have hsmall : (1 : ℝ) / (150 * (a : ℝ)) ≤ 6 := by
    have : (1 : ℝ) ≤ 150 * (a : ℝ) := by linarith [show (1 : ℝ) ≤ a from by exact_mod_cast ha1]
    have : (1 : ℝ) / (150 * (a : ℝ)) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    linarith
  linarith

/-- Non-degenerate joint-hypothesis witness showing that `ApproximatesMIS n (n * n) α` is
inhabited by a deterministic `VertexArrivalAlg` storing the full adjacency matrix and computing
`G.indepNum` exactly (so `vertexArrivalMIS_space_lower_bound` is non-vacuous for all `α ≥ 1`,
`n ≥ 16 ⌈α⌉³`). -/
theorem vertexArrivalMIS_nonvacuity_witness (n : ℕ) {α : ℝ} (hα : 1 ≤ α) :
    ∃ μ : PMF (VertexArrivalAlg n (n * n)), ApproximatesMIS n (n * n) α μ := by
  classical
  let e : Fin n × Fin n ≃ Fin (n * n) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_prod])
  let decode (st : Fin (n * n) → Bool) : SimpleGraph (Fin n) :=
    { Adj := fun u v =>
        u ≠ v ∧ if u.1 < v.1 then st (e (u, v)) = true else st (e (v, u)) = true
      symm := ⟨fun u v ⟨hne, h⟩ => by
        refine ⟨hne.symm, ?_⟩
        by_cases hlt : u.1 < v.1
        · have hnot : ¬(v.1 < u.1) := by omega
          simp only [hlt, ↓reduceIte] at h
          simp only [hnot, ↓reduceIte, h]
        · have hgt : v.1 < u.1 := by omega
          simp only [hlt, ↓reduceIte] at h
          simp only [hgt, ↓reduceIte, h]⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  let alg : VertexArrivalAlg n (n * n) :=
    { init := fun _ => false
      step := fun t st adj => fun k =>
        let uv := e.symm k
        if h : uv.2 = t ∧ uv.1.1 < t.1 then adj ⟨uv.1.1, h.2⟩ else st k
      output := fun st => (decode st).indepNum }
  have hstate (G : SimpleGraph (Fin n)) (ord : Equiv.Perm (Fin n)) :
      ∀ (m : ℕ) (hm : m ≤ n) (u v : Fin n), u.1 < v.1 → v.1 < m →
        alg.runStateUpTo G ord m hm (e (u, v)) =
          @decide (G.Adj (ord u) (ord v)) (Classical.dec _) := by
    intro m
    induction m with
    | zero => intro _ _ _ _ hv; omega
    | succ m ih =>
      intro hm u v huv hv
      simp only [VertexArrivalAlg.runStateUpTo, alg, Equiv.symm_apply_apply]
      by_cases hvm : v.1 = m
      · have hv_eq : v = ⟨m, hm⟩ := Fin.ext hvm
        have hu_lt : u.1 < m := by omega
        have hcond : v = ⟨m, hm⟩ ∧ u.1 < m := ⟨hv_eq, hu_lt⟩
        split_ifs
        have hu_eq : (⟨u.1, hu_lt.trans hm⟩ : Fin n) = u := Fin.ext rfl
        rw [hu_eq, ← hv_eq]
      · have hv_ne : v ≠ ⟨m, hm⟩ := fun h => hvm (congrArg Fin.val h)
        have hnot : ¬(v = ⟨m, hm⟩ ∧ u.1 < m) := fun h => hv_ne h.1
        simp only [hnot, ↓reduceDIte]
        exact ih (Nat.le_of_succ_le hm) u v huv (by omega)
  have hadj_iff (G : SimpleGraph (Fin n)) (ord : Equiv.Perm (Fin n)) (u v : Fin n) :
      (decode (alg.runStateUpTo G ord n le_rfl)).Adj u v ↔ G.Adj (ord u) (ord v) := by
    change (u ≠ v ∧
        if u.1 < v.1 then alg.runStateUpTo G ord n le_rfl (e (u, v)) = true
        else alg.runStateUpTo G ord n le_rfl (e (v, u)) = true) ↔ G.Adj (ord u) (ord v)
    by_cases huv : u = v
    · subst huv; simp
    · by_cases hlt : u.1 < v.1
      · simp only [huv, ne_eq, not_false_eq_true, true_and, hlt, ↓reduceIte,
          hstate G ord n le_rfl u v hlt v.2, decide_eq_true_eq]
      · have hgt : v.1 < u.1 := by omega
        simp only [huv, ne_eq, not_false_eq_true, true_and, hlt, ↓reduceIte,
          hstate G ord n le_rfl v u hgt u.2, decide_eq_true_eq]
        exact G.adj_comm _ _
  have hind_eq (G : SimpleGraph (Fin n)) (ord : Equiv.Perm (Fin n)) :
      alg.run G ord = G.indepNum := by
    change (decode (alg.runStateUpTo G ord n le_rfl)).indepNum = G.indepNum
    apply le_antisymm
    · obtain ⟨I, hI_ind, hI_card⟩ :=
        (decode (alg.runStateUpTo G ord n le_rfl)).exists_isNIndepSet_indepNum
      rw [← hI_card, ← Finset.card_image_of_injective I ord.injective]
      have hmap_ind : G.IsIndepSet ((I.image ord : Finset (Fin n)) : Set (Fin n)) := by
        intro a ha b hb hne hadj
        simp only [Finset.mem_coe, Finset.mem_image] at ha hb
        rcases ha with ⟨u, hu, rfl⟩
        rcases hb with ⟨v, hv, rfl⟩
        exact hI_ind hu hv (fun h => hne (congrArg ord h)) ((hadj_iff G ord u v).mpr hadj)
      exact hmap_ind.card_le_indepNum
    · obtain ⟨I, hI_ind, hI_card⟩ := G.exists_isNIndepSet_indepNum
      rw [← hI_card, ← Finset.card_image_of_injective I ord.symm.injective]
      have hmap_ind : (decode (alg.runStateUpTo G ord n le_rfl)).IsIndepSet
          ((I.image ord.symm : Finset (Fin n)) : Set (Fin n)) := by
        intro a ha b hb hne hadj
        simp only [Finset.mem_coe, Finset.mem_image] at ha hb
        rcases ha with ⟨u, hu, rfl⟩
        rcases hb with ⟨v, hv, rfl⟩
        have hadj' := (hadj_iff G ord (ord.symm u) (ord.symm v)).mp hadj
        simp only [Equiv.apply_symm_apply] at hadj'
        exact hI_ind hu hv (fun h => hne (congrArg ord.symm h)) hadj'
      exact hmap_ind.card_le_indepNum
  refine ⟨PMF.pure alg, fun G ord => ?_⟩
  have hgood : alg.run G ord ≤ G.indepNum ∧ (G.indepNum : ℝ) ≤ α * (alg.run G ord : ℝ) := by
    rw [hind_eq G ord]
    exact ⟨le_rfl, le_mul_of_one_le_left (Nat.cast_nonneg _) hα⟩
  have hzero : (PMF.pure alg).toOuterMeasure
      { a | ¬(a.run G ord ≤ G.indepNum ∧ (G.indepNum : ℝ) ≤ α * (a.run G ord : ℝ)) } = 0 := by
    rw [PMF.toOuterMeasure_apply]
    refine tsum_eq_zero_iff.mpr fun a => ?_
    by_cases ha : a = alg
    · subst ha; simp [Set.indicator, hgood]
    · simp [Set.indicator, PMF.pure_apply_of_ne _ _ ha]
  rw [hzero, ENNReal.toReal_zero]
  norm_num

end Papers.arxiv_2404_07026
