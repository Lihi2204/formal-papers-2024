module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Cooper, Gabrielle Tauscheck,
   "Distance Critical Graphs", arXiv:2405.09656, https://arxiv.org/abs/2405.09656, DOI:
   https://doi.org/10.1007/s00373-025-02943-4. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/


public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Papers.arxiv_2405_09656.Basic

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Extremal Gadget Graphs $\Gamma_m$ and $\Gamma'_m$

This module formalizes the tripartite gadget constructions $\Gamma_m$ and $\Gamma'_m$
(`main.tex`, lines 484–622 and 640–642) of Joshua Cooper and Gabrielle Tauscheck,
*Distance Critical Graphs* (`arXiv:2405.09656`), under standard Lean axioms.

## Main declarations

* `UpperTriPair`, `GammaPrimeVertex`, `GammaVertex`: Vertex types for $\Gamma'_m$ and $\Gamma_m$.
* `gammaPrimeGraph`, `gammaGraph`: The gadget graph $\Gamma'_m$ extending an arbitrary graph $G$
  indexed by strictly ordered pairs in $\mathrm{Fin}\,m$, and $\Gamma_m$ where
  part $A$ induces a clique of size $\binom{m}{2}$.
* `isDistanceCritical_gammaPrimeGraph`, `isDistanceCritical_gammaGraph`: Distance criticality of
  $\Gamma'_m$ and $\Gamma_m$ for $m \ge 3$.
* `card_upperTriPair`, `card_gammaPrimeVertex`, `card_gammaVertex`, `cliqueNum_gammaGraph`,
  `card_edgeFinset_gammaGraph`: Exact order, clique number $\binom{m}{2}$, and edge count of
  $\Gamma_m$ for $m \ge 3$.

## Source correspondence

* `main.tex` (`\label{sec:extremal}`, lines 484–622, 640–642):
  - Definition of $\Gamma_m$ (lines 484–486) & Figure `\label{fig:G5}` (lines 488–612):
    `UpperTriPair`, `GammaVertex`, `gammaGraph`, `card_gammaVertex`, `card_edgeFinset_gammaGraph`.
  - Distance criticality & clique number of $\Gamma_m$ (lines 619–621) and $\Gamma'_m$
    (lines 640–642): `GammaPrimeVertex`, `gammaPrimeGraph`, `isDistanceCritical_gammaPrimeGraph`,
    `isDistanceCritical_gammaGraph`, `cliqueNum_gammaGraph`.

## Formalization Notes

None.
-/

public section

open SimpleGraph

namespace Papers.arxiv_2405_09656

section GammaConstruction

/-- Strictly ordered pairs $(i, j)$ in $\mathrm{Fin}\,m \times \mathrm{Fin}\,m$ with $i < j$,
indexing the $\binom{m}{2}$ vertices of part $A$ in $\Gamma_m$. -/
abbrev UpperTriPair (m : ℕ) : Type :=
  {p : Fin m × Fin m // p.1 < p.2}

/-- Vertex type $V \oplus \mathrm{Fin}\,m \oplus \mathrm{Fin}\,(2m)$ of the gadget graph
$\Gamma'_m$, partitioned into $A = V$, $B = \mathrm{Fin}\,m$, and $C = \mathrm{Fin}\,(2m)$. -/
abbrev GammaPrimeVertex (V : Type*) (m : ℕ) : Type _ :=
  V ⊕ Fin m ⊕ Fin (2 * m)

/-- Vertex type of the extremal distance critical graph $\Gamma_m$, with
$A = \mathrm{UpperTriPair}\,m$, $B = \mathrm{Fin}\,m$, and $C = \mathrm{Fin}\,(2m)$. -/
abbrev GammaVertex (m : ℕ) : Type :=
  GammaPrimeVertex (UpperTriPair m) m

private def gammaPrimeAdj {V : Type*} (G : SimpleGraph V) (m : ℕ)
    (pairOf : V ↪ UpperTriPair m) : GammaPrimeVertex V m → GammaPrimeVertex V m → Prop
  | .inl u, .inl v => G.Adj u v
  | .inl u, .inr (.inl j) => (pairOf u).1.1 = j ∨ (pairOf u).1.2 = j
  | .inr (.inl j), .inl u => (pairOf u).1.1 = j ∨ (pairOf u).1.2 = j
  | .inr (.inl j), .inr (.inr k) => k.val = j.val ∨ k.val = j.val + m
  | .inr (.inr k), .inr (.inl j) => k.val = j.val ∨ k.val = j.val + m
  | .inr (.inr k₁), .inr (.inr k₂) => (cycleGraph (2 * m)).Adj k₁ k₂
  | _, _ => False

/-- The gadget graph $\Gamma'_m(G)$ obtained from a simple graph $G$ with an injection `pairOf`
into strictly ordered pairs of $\mathrm{Fin}\,m$ by adjoining $B = \{b_0, \dots, b_{m-1}\}$ and a
cycle $C = \{c_0, \dots, c_{2m-1}\}$ with edges $u b_i, u b_j$ for $\mathrm{pairOf}(u) = (i, j)$
and $b_j c_j, b_j c_{j+m}$. -/
def gammaPrimeGraph {V : Type*} (G : SimpleGraph V) (m : ℕ)
    (pairOf : V ↪ UpperTriPair m) : SimpleGraph (GammaPrimeVertex V m) where
  Adj := gammaPrimeAdj G m pairOf
  symm := ⟨fun x y h ↦ by
    cases x <;> cases y
    · exact h.symm
    · rename_i u y'; cases y' <;> exact h
    · rename_i x' v; cases x' <;> exact h
    · rename_i x' y'; cases x' <;> cases y'
      · exact h
      · exact h
      · exact h
      · exact h.symm⟩
  loopless := ⟨fun x h ↦ by
    cases x with
    | inl u => exact G.loopless.irrefl u h
    | inr x' =>
      cases x' with
      | inl _ => exact h
      | inr k => exact (cycleGraph (2 * m)).loopless.irrefl k h⟩

section GammaPrimeAdjSimp

variable {V : Type*} {G : SimpleGraph V} {m : ℕ} {pairOf : V ↪ UpperTriPair m}

@[simp] theorem gammaPrimeGraph_adj_inl_inl {u v : V} :
    (gammaPrimeGraph G m pairOf).Adj (.inl u) (.inl v) ↔ G.Adj u v := Iff.rfl

@[simp] theorem gammaPrimeGraph_adj_inl_inr_inl {u : V} {j : Fin m} :
    (gammaPrimeGraph G m pairOf).Adj (.inl u) (.inr (.inl j)) ↔
      (pairOf u).1.1 = j ∨ (pairOf u).1.2 = j := Iff.rfl

@[simp] theorem gammaPrimeGraph_adj_inr_inl_inl {j : Fin m} {u : V} :
    (gammaPrimeGraph G m pairOf).Adj (.inr (.inl j)) (.inl u) ↔
      (pairOf u).1.1 = j ∨ (pairOf u).1.2 = j := Iff.rfl

@[simp] theorem gammaPrimeGraph_adj_inl_inr_inr {u : V} {k : Fin (2 * m)} :
    ¬(gammaPrimeGraph G m pairOf).Adj (.inl u) (.inr (.inr k)) := id

@[simp] theorem gammaPrimeGraph_adj_inr_inr_inl {k : Fin (2 * m)} {u : V} :
    ¬(gammaPrimeGraph G m pairOf).Adj (.inr (.inr k)) (.inl u) := id

@[simp] theorem gammaPrimeGraph_adj_inr_inl_inr_inl {j₁ j₂ : Fin m} :
    ¬(gammaPrimeGraph G m pairOf).Adj (.inr (.inl j₁)) (.inr (.inl j₂)) := id

@[simp] theorem gammaPrimeGraph_adj_inr_inl_inr_inr {j : Fin m} {k : Fin (2 * m)} :
    (gammaPrimeGraph G m pairOf).Adj (.inr (.inl j)) (.inr (.inr k)) ↔
      k.val = j.val ∨ k.val = j.val + m := Iff.rfl

@[simp] theorem gammaPrimeGraph_adj_inr_inr_inr_inl {k : Fin (2 * m)} {j : Fin m} :
    (gammaPrimeGraph G m pairOf).Adj (.inr (.inr k)) (.inr (.inl j)) ↔
      k.val = j.val ∨ k.val = j.val + m := Iff.rfl

@[simp] theorem gammaPrimeGraph_adj_inr_inr_inr_inr {k₁ k₂ : Fin (2 * m)} :
    (gammaPrimeGraph G m pairOf).Adj (.inr (.inr k₁)) (.inr (.inr k₂)) ↔
      (cycleGraph (2 * m)).Adj k₁ k₂ := Iff.rfl

end GammaPrimeAdjSimp

/-- Decidable adjacency on `gammaPrimeGraph G m pairOf` whenever `G.Adj` is decidable. -/
instance instDecidableRelGammaPrimeGraph {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (m : ℕ) (pairOf : V ↪ UpperTriPair m) :
    DecidableRel (gammaPrimeGraph G m pairOf).Adj
  | .inl _, .inl _ => decidable_of_iff _ gammaPrimeGraph_adj_inl_inl.symm
  | .inl _, .inr (.inl _) => decidable_of_iff _ gammaPrimeGraph_adj_inl_inr_inl.symm
  | .inl _, .inr (.inr _) => isFalse gammaPrimeGraph_adj_inl_inr_inr
  | .inr (.inl _), .inl _ => decidable_of_iff _ gammaPrimeGraph_adj_inr_inl_inl.symm
  | .inr (.inl _), .inr (.inl _) => isFalse gammaPrimeGraph_adj_inr_inl_inr_inl
  | .inr (.inl _), .inr (.inr _) => decidable_of_iff _ gammaPrimeGraph_adj_inr_inl_inr_inr.symm
  | .inr (.inr _), .inl _ => isFalse gammaPrimeGraph_adj_inr_inr_inl
  | .inr (.inr _), .inr (.inl _) => decidable_of_iff _ gammaPrimeGraph_adj_inr_inr_inr_inl.symm
  | .inr (.inr _), .inr (.inr _) => decidable_of_iff _ gammaPrimeGraph_adj_inr_inr_inr_inr.symm

/-- The graph $\Gamma_m$ on $\binom{m}{2} + 3m$ vertices with vertex parts
$A = \{a_{ij} : 0 \le i < j < m\}$ (a clique), $B = \{b_j : 0 \le j < m\}$ (independent), and
$C = \{c_k : 0 \le k < 2m\}$ (a $2m$-cycle), with cross-edges $a_{ij} b_i, a_{ij} b_j$ and
$b_j c_j, b_j c_{j+m}$. -/
def gammaGraph (m : ℕ) : SimpleGraph (GammaVertex m) :=
  gammaPrimeGraph ⊤ m (Function.Embedding.refl _)

theorem gammaGraph_def (m : ℕ) :
    gammaGraph m = gammaPrimeGraph ⊤ m (Function.Embedding.refl _) :=
  id rfl

section GammaAdjSimp

variable {m : ℕ}

@[simp] theorem gammaGraph_adj_inl_inl {p q : UpperTriPair m} :
    (gammaGraph m).Adj (.inl p) (.inl q) ↔ p ≠ q := Iff.rfl

@[simp] theorem gammaGraph_adj_inl_inr_inl {p : UpperTriPair m} {j : Fin m} :
    (gammaGraph m).Adj (.inl p) (.inr (.inl j)) ↔ p.1.1 = j ∨ p.1.2 = j := Iff.rfl

@[simp] theorem gammaGraph_adj_inr_inl_inl {j : Fin m} {p : UpperTriPair m} :
    (gammaGraph m).Adj (.inr (.inl j)) (.inl p) ↔ p.1.1 = j ∨ p.1.2 = j := Iff.rfl

@[simp] theorem gammaGraph_adj_inl_inr_inr {p : UpperTriPair m} {k : Fin (2 * m)} :
    ¬(gammaGraph m).Adj (.inl p) (.inr (.inr k)) := id

@[simp] theorem gammaGraph_adj_inr_inr_inl {k : Fin (2 * m)} {p : UpperTriPair m} :
    ¬(gammaGraph m).Adj (.inr (.inr k)) (.inl p) := id

@[simp] theorem gammaGraph_adj_inr_inl_inr_inl {j₁ j₂ : Fin m} :
    ¬(gammaGraph m).Adj (.inr (.inl j₁)) (.inr (.inl j₂)) := id

@[simp] theorem gammaGraph_adj_inr_inl_inr_inr {j : Fin m} {k : Fin (2 * m)} :
    (gammaGraph m).Adj (.inr (.inl j)) (.inr (.inr k)) ↔
      k.val = j.val ∨ k.val = j.val + m := Iff.rfl

@[simp] theorem gammaGraph_adj_inr_inr_inr_inl {k : Fin (2 * m)} {j : Fin m} :
    (gammaGraph m).Adj (.inr (.inr k)) (.inr (.inl j)) ↔
      k.val = j.val ∨ k.val = j.val + m := Iff.rfl

@[simp] theorem gammaGraph_adj_inr_inr_inr_inr {k₁ k₂ : Fin (2 * m)} :
    (gammaGraph m).Adj (.inr (.inr k₁)) (.inr (.inr k₂)) ↔
      (cycleGraph (2 * m)).Adj k₁ k₂ := Iff.rfl

end GammaAdjSimp

/-- Decidable adjacency on `gammaGraph m`. -/
instance instDecidableRelGammaGraph (m : ℕ) : DecidableRel (gammaGraph m).Adj
  | .inl _, .inl _ => decidable_of_iff _ gammaGraph_adj_inl_inl.symm
  | .inl _, .inr (.inl _) => decidable_of_iff _ gammaGraph_adj_inl_inr_inl.symm
  | .inl _, .inr (.inr _) => isFalse gammaGraph_adj_inl_inr_inr
  | .inr (.inl _), .inl _ => decidable_of_iff _ gammaGraph_adj_inr_inl_inl.symm
  | .inr (.inl _), .inr (.inl _) => isFalse gammaGraph_adj_inr_inl_inr_inl
  | .inr (.inl _), .inr (.inr _) => decidable_of_iff _ gammaGraph_adj_inr_inl_inr_inr.symm
  | .inr (.inr _), .inl _ => isFalse gammaGraph_adj_inr_inr_inl
  | .inr (.inr _), .inr (.inl _) => decidable_of_iff _ gammaGraph_adj_inr_inr_inr_inl.symm
  | .inr (.inr _), .inr (.inr _) => decidable_of_iff _ gammaGraph_adj_inr_inr_inr_inr.symm

private lemma two_mul_choose_two_add (m : ℕ) : 2 * m.choose 2 + m = m * m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    nlinarith

private lemma two_mul_cast_choose_two (m : ℕ) :
    2 * (m.choose 2 : ℝ) = (m : ℝ) * ((m : ℝ) - 1) := by
  have h : (2 * m.choose 2 + m : ℝ) = ((m * m : ℕ) : ℝ) := by
    exact_mod_cast two_mul_choose_two_add m
  push_cast at h
  linarith

/-- There are $\binom{m}{2}$ strictly ordered pairs $(i, j)$ in $\mathrm{Fin}\,m$. -/
theorem card_upperTriPair (m : ℕ) : Fintype.card (UpperTriPair m) = m.choose 2 := by
  let e : (UpperTriPair m ⊕ UpperTriPair m) ⊕ Fin m ≃ Fin m × Fin m :=
    { toFun := fun
        | .inl (.inl p) => p.1
        | .inl (.inr p) => (p.1.2, p.1.1)
        | .inr i => (i, i)
      invFun := fun (i, j) ↦
        if h₁ : i < j then .inl (.inl ⟨(i, j), h₁⟩)
        else if h₂ : j < i then .inl (.inr ⟨(j, i), h₂⟩)
        else .inr i
      left_inv := by
        rintro ((⟨⟨i, j⟩, h⟩ | ⟨⟨i, j⟩, h⟩) | i)
        · simp [h]
        · have hnot : ¬j < i := Nat.lt_asymm h
          simp [hnot, h]
        · simp
      right_inv := by
        rintro ⟨i, j⟩
        by_cases h₁ : i < j
        · simp [h₁]
        · by_cases h₂ : j < i
          · simp [h₁, h₂]
          · have hij : i = j := Fin.ext (by omega)
            subst hij
            simp }
  have hcard := Fintype.card_congr e
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at hcard
  have hchoose := two_mul_choose_two_add m
  omega

/-- The vertex set of $\Gamma'_m(G)$ has $|V| + 3m$ vertices. -/
theorem card_gammaPrimeVertex (V : Type*) [Fintype V] (m : ℕ) :
    Fintype.card (GammaPrimeVertex V m) = Fintype.card V + 3 * m := by
  simp only [GammaPrimeVertex, Fintype.card_sum, Fintype.card_fin]
  omega

/-- The graph $\Gamma_m$ has $\binom{m}{2} + 3m$ vertices. -/
theorem card_gammaVertex (m : ℕ) :
    Fintype.card (GammaVertex m) = m.choose 2 + 3 * m := by
  rw [card_gammaPrimeVertex, card_upperTriPair]

private lemma cycleGraph_adj_iff_val {N : ℕ} (hN : 3 ≤ N) (x y : Fin N) :
    (cycleGraph N).Adj x y ↔
      x.val + 1 = y.val ∨ y.val + 1 = x.val ∨
        (x.val = 0 ∧ y.val + 1 = N) ∨ (y.val = 0 ∧ x.val + 1 = N) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, N = n + 3 := ⟨N - 3, by omega⟩
  rw [cycleGraph_adj]
  have hsub : ∀ a b : Fin (n + 3),
      a - b = 1 ↔ b.val + 1 = a.val ∨ (a.val = 0 ∧ b.val + 1 = n + 3) := by
    intro a b
    rw [sub_eq_iff_eq_add, Fin.ext_iff, Fin.val_add, Fin.val_one, Nat.add_comm 1 b.val]
    have ha := a.isLt
    have hb := b.isLt
    by_cases hlast : b.val + 1 = n + 3
    · rw [hlast, Nat.mod_self]
      omega
    · rw [Nat.mod_eq_of_lt (by omega)]
      omega
  rw [hsub, hsub]
  tauto

/-- For every simple graph $G$, every $m \ge 3$, and every injection `pairOf` into strictly ordered
pairs of $\mathrm{Fin}\,m$, the graph $\Gamma'_m(G)$ is distance critical. -/
theorem isDistanceCritical_gammaPrimeGraph {V : Type*} (G : SimpleGraph V) {m : ℕ}
    (pairOf : V ↪ UpperTriPair m) (hm : 3 ≤ m) :
    IsDistanceCritical (gammaPrimeGraph G m pairOf) := by
  have h2m : 3 ≤ 2 * m := by omega
  refine isDistanceCritical_of_forall_hasDeterminingPair fun v ↦ ?_
  rw [hasDeterminingPair_def]
  cases v with
  | inl u =>
    let i := (pairOf u).1.1
    let j := (pairOf u).1.2
    have hij : i < j := (pairOf u).2
    refine ⟨.inr (.inl i), .inr (.inl j), ?_⟩
    rw [isDeterminingPair_def]
    refine ⟨fun h ↦ (ne_of_lt hij) (by simpa using h), by simp, by simp [i], by simp [j], ?_⟩
    intro w hwi hwj
    cases w with
    | inl u' =>
      simp only [gammaPrimeGraph_adj_inl_inr_inl] at hwi hwj
      have hu' : (pairOf u').1.1 < (pairOf u').1.2 := (pairOf u').2
      have heq1 : (pairOf u').1.1 = i := Fin.ext (by
        rcases hwi with h1 | h1 <;> rcases hwj with h2 | h2 <;>
          simp only [Fin.ext_iff] at h1 h2 <;> omega)
      have heq2 : (pairOf u').1.2 = j := Fin.ext (by
        rcases hwi with h1 | h1 <;> rcases hwj with h2 | h2 <;>
          simp only [Fin.ext_iff] at h1 h2 <;> omega)
      have hp : pairOf u' = pairOf u := Subtype.ext (Prod.ext heq1 heq2)
      exact congrArg Sum.inl (pairOf.injective hp)
    | inr w' =>
      cases w' with
      | inl _ => exact False.elim hwi
      | inr c =>
        simp only [gammaPrimeGraph_adj_inr_inr_inr_inl] at hwi hwj
        have hi := i.isLt
        have hj := j.isLt
        have hij' : i.val < j.val := hij
        omega
  | inr v' =>
    cases v' with
    | inl j =>
      let c₀ : Fin (2 * m) := ⟨j.val, by omega⟩
      let c₁ : Fin (2 * m) := ⟨j.val + m, by omega⟩
      refine ⟨.inr (.inr c₀), .inr (.inr c₁), ?_⟩
      rw [isDeterminingPair_def]
      refine ⟨?_, ?_, by simp [c₀], by simp [c₁], ?_⟩
      · intro h
        have hv : c₀.val = c₁.val := congrArg Fin.val (by simpa using h)
        simp only [c₀, c₁] at hv
        omega
      · rw [gammaPrimeGraph_adj_inr_inr_inr_inr, cycleGraph_adj_iff_val h2m]
        simp only [c₀, c₁]
        have hj := j.isLt
        omega
      · intro w hw0 hw1
        cases w with
        | inl _ => exact False.elim hw0
        | inr w' =>
          cases w' with
          | inl j' =>
            simp only [gammaPrimeGraph_adj_inr_inl_inr_inr, c₀, c₁] at hw0 hw1
            have hj := j.isLt
            have hj' := j'.isLt
            have hjeq : j' = j := Fin.ext (by omega)
            simp [hjeq]
          | inr c =>
            rw [gammaPrimeGraph_adj_inr_inr_inr_inr, cycleGraph_adj_iff_val h2m] at hw0 hw1
            simp only [c₀, c₁] at hw0 hw1
            have hj := j.isLt
            have hc := c.isLt
            omega
    | inr k =>
      have hk := k.isLt
      obtain ⟨cPrev, cNext, hspec⟩ : ∃ cPrev cNext : Fin (2 * m),
          (k.val = 0 ∧ cPrev.val = 2 * m - 1 ∧ cNext.val = 1) ∨
          (k.val + 1 = 2 * m ∧ cPrev.val + 1 = k.val ∧ cNext.val = 0) ∨
          (cPrev.val + 1 = k.val ∧ cNext.val = k.val + 1) := by
        by_cases hk0 : k.val = 0
        · exact ⟨⟨2 * m - 1, by omega⟩, ⟨1, by omega⟩, Or.inl ⟨hk0, rfl, rfl⟩⟩
        · by_cases hk1 : k.val + 1 = 2 * m
          · exact ⟨⟨k.val - 1, by omega⟩, ⟨0, by omega⟩,
              Or.inr (Or.inl ⟨hk1, by dsimp only; omega, rfl⟩)⟩
          · exact ⟨⟨k.val - 1, by omega⟩, ⟨k.val + 1, by omega⟩,
              Or.inr (Or.inr ⟨by dsimp only; omega, rfl⟩)⟩
      have hp_lt := cPrev.isLt
      have hn_lt := cNext.isLt
      refine ⟨.inr (.inr cPrev), .inr (.inr cNext), ?_⟩
      rw [isDeterminingPair_def]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro h
        have hv : cPrev.val = cNext.val := congrArg Fin.val (by simpa using h)
        omega
      · rw [gammaPrimeGraph_adj_inr_inr_inr_inr, cycleGraph_adj_iff_val h2m]
        omega
      · rw [gammaPrimeGraph_adj_inr_inr_inr_inr, cycleGraph_adj_iff_val h2m]
        omega
      · rw [gammaPrimeGraph_adj_inr_inr_inr_inr, cycleGraph_adj_iff_val h2m]
        omega
      · intro w hwp hwn
        cases w with
        | inl _ => exact False.elim hwp
        | inr w' =>
          cases w' with
          | inl j =>
            simp only [gammaPrimeGraph_adj_inr_inl_inr_inr] at hwp hwn
            have hj := j.isLt
            omega
          | inr c =>
            simp only [gammaPrimeGraph_adj_inr_inr_inr_inr, cycleGraph_adj_iff_val h2m] at hwp hwn
            have hc := c.isLt
            have hceq : c = k := Fin.ext (by omega)
            simp [hceq]

/-- For every $m \ge 3$, the graph $\Gamma_m$ is distance critical. -/
theorem isDistanceCritical_gammaGraph {m : ℕ} (hm : 3 ≤ m) :
    IsDistanceCritical (gammaGraph m) :=
  isDistanceCritical_gammaPrimeGraph ⊤ (Function.Embedding.refl _) hm

private lemma m_le_choose_two {m : ℕ} (hm : 3 ≤ m) : m ≤ m.choose 2 := by
  have h := two_mul_choose_two_add m
  nlinarith

/-- For every $m \ge 3$, the clique number of $\Gamma_m$ is $\binom{m}{2}$. -/
theorem cliqueNum_gammaGraph {m : ℕ} (hm : 3 ≤ m) :
    (gammaGraph m).cliqueNum = m.choose 2 := by
  have h2m : 3 ≤ 2 * m := by omega
  have hm_choose : m ≤ m.choose 2 := m_le_choose_two hm
  apply le_antisymm
  · obtain ⟨s, hs⟩ := (gammaGraph m).exists_isNClique_cliqueNum
    rw [← hs.card_eq]
    have hcl : (gammaGraph m).IsClique (s : Set (GammaVertex m)) := hs.isClique
    by_cases hC : ∃ k : Fin (2 * m), Sum.inr (Sum.inr k) ∈ s
    · obtain ⟨k₀, hk₀⟩ := hC
      have hnoA : ∀ p : UpperTriPair m, Sum.inl p ∉ s := by
        intro p hp
        exact gammaGraph_adj_inl_inr_inr (hcl hp hk₀ (by simp))
      have hle2 : s.card ≤ 2 := by
        by_contra! hgt
        obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card.mp hgt
        have hxyA := hcl hx hy hxy
        have hxzA := hcl hx hz hxz
        have hyzA := hcl hy hz hyz
        rcases x with p | (j₁ | c₁)
        · exact hnoA p hx
        · rcases y with p | (j₂ | c₂)
          · exact hnoA p hy
          · exact gammaGraph_adj_inr_inl_inr_inl hxyA
          · rcases z with p | (j₃ | c₃)
            · exact hnoA p hz
            · exact gammaGraph_adj_inr_inl_inr_inl hxzA
            · rw [gammaGraph_adj_inr_inl_inr_inr] at hxyA hxzA
              rw [gammaGraph_adj_inr_inr_inr_inr, cycleGraph_adj_iff_val h2m] at hyzA
              have hj₁ := j₁.isLt; have hc₂ := c₂.isLt; have hc₃ := c₃.isLt
              omega
        · rcases y with p | (j₂ | c₂)
          · exact hnoA p hy
          · rcases z with p | (j₃ | c₃)
            · exact hnoA p hz
            · exact gammaGraph_adj_inr_inl_inr_inl hyzA
            · rw [gammaGraph_adj_inr_inr_inr_inl] at hxyA
              rw [gammaGraph_adj_inr_inl_inr_inr] at hyzA
              rw [gammaGraph_adj_inr_inr_inr_inr, cycleGraph_adj_iff_val h2m] at hxzA
              have hj₂ := j₂.isLt; have hc₁ := c₁.isLt; have hc₃ := c₃.isLt
              omega
          · rcases z with p | (j₃ | c₃)
            · exact hnoA p hz
            · rw [gammaGraph_adj_inr_inr_inr_inl] at hxzA hyzA
              rw [gammaGraph_adj_inr_inr_inr_inr, cycleGraph_adj_iff_val h2m] at hxyA
              have hj₃ := j₃.isLt; have hc₁ := c₁.isLt; have hc₂ := c₂.isLt
              omega
            · rw [gammaGraph_adj_inr_inr_inr_inr, cycleGraph_adj_iff_val h2m] at hxyA hxzA hyzA
              have hc₁ := c₁.isLt; have hc₂ := c₂.isLt; have hc₃ := c₃.isLt
              have h12 : c₁.val ≠ c₂.val := fun h ↦ hxy (by simpa [Fin.ext_iff] using h)
              have h13 : c₁.val ≠ c₃.val := fun h ↦ hxz (by simpa [Fin.ext_iff] using h)
              have h23 : c₂.val ≠ c₃.val := fun h ↦ hyz (by simpa [Fin.ext_iff] using h)
              omega
      omega
    · push Not at hC
      by_cases hB : ∃ j : Fin m, Sum.inr (Sum.inl j) ∈ s
      · obtain ⟨j₀, hj₀⟩ := hB
        let f : GammaVertex m → Fin m := fun
          | .inl p => if p.1.1 = j₀ then p.1.2 else p.1.1
          | .inr (.inl _) => j₀
          | .inr (.inr _) => j₀
        have hinj : Set.InjOn f (s : Set (GammaVertex m)) := by
          intro x hx y hy hf
          have hxB : ∀ j, x = .inr (.inl j) → j = j₀ := by
            intro j rfl
            by_contra hne
            exact gammaGraph_adj_inr_inl_inr_inl (hcl hx hj₀ (by simpa using hne))
          have hyB : ∀ j, y = .inr (.inl j) → j = j₀ := by
            intro j rfl
            by_contra hne
            exact gammaGraph_adj_inr_inl_inr_inl (hcl hy hj₀ (by simpa using hne))
          rcases x with p | (j₁ | c₁)
          · have hp_adj : p.1.1 = j₀ ∨ p.1.2 = j₀ :=
              gammaGraph_adj_inl_inr_inl.mp (hcl hx hj₀ (by simp))
            have hp_lt : p.1.1 < p.1.2 := p.2
            have hfp_ne : f (.inl p) ≠ j₀ := by
              simp only [f]
              split_ifs with h1
              · exact ne_of_gt (h1 ▸ hp_lt)
              · rcases hp_adj with h1' | h2'
                · exact absurd h1' h1
                · exact ne_of_lt (h2' ▸ hp_lt)
            rcases y with q | (j₂ | c₂)
            · have hq_adj : q.1.1 = j₀ ∨ q.1.2 = j₀ :=
                gammaGraph_adj_inl_inr_inl.mp (hcl hy hj₀ (by simp))
              have hq_lt : q.1.1 < q.1.2 := q.2
              simp only [f] at hf
              simp only [Fin.ext_iff] at hp_adj hq_adj
              have hp_lt' : p.1.1.val < p.1.2.val := hp_lt
              have hq_lt' : q.1.1.val < q.1.2.val := hq_lt
              have hpq : p = q := by
                apply Subtype.ext; apply Prod.ext <;> apply Fin.ext
                · split_ifs at hf with h1 h2 <;> simp only [Fin.ext_iff] at * <;> omega
                · split_ifs at hf with h1 h2 <;> simp only [Fin.ext_iff] at * <;> omega
              rw [hpq]
            · exact absurd hf (by simpa [f] using hfp_ne)
            · exact False.elim (hC c₂ hy)
          · rcases y with q | (j₂ | c₂)
            · have hq_adj : q.1.1 = j₀ ∨ q.1.2 = j₀ :=
                gammaGraph_adj_inl_inr_inl.mp (hcl hy hj₀ (by simp))
              have hq_lt : q.1.1 < q.1.2 := q.2
              simp only [f] at hf
              exfalso
              split_ifs at hf with h1
              · exact (ne_of_gt (h1 ▸ hq_lt)) hf.symm
              · rcases hq_adj with h1' | h2'
                · exact h1 h1'
                · exact (ne_of_lt (h2' ▸ hq_lt)) hf.symm
            · rw [hxB j₁ rfl, hyB j₂ rfl]
            · exact False.elim (hC c₂ hy)
          · exact False.elim (hC c₁ hx)
        have hle_m : s.card ≤ m := by
          calc
            s.card ≤ (Finset.univ : Finset (Fin m)).card :=
              Finset.card_le_card_of_injOn f (fun _ _ ↦ Finset.mem_univ _) hinj
            _ = m := Finset.card_fin m
        exact hle_m.trans hm_choose
      · push Not at hB
        let sA : Finset (GammaVertex m) := Finset.univ.map Function.Embedding.inl
        have hsub : s ⊆ sA := by
          intro x hx
          rcases x with p | (j | c)
          · simp [sA]
          · exact False.elim (hB j hx)
          · exact False.elim (hC c hx)
        calc
          s.card ≤ sA.card := Finset.card_le_card hsub
          _ = Fintype.card (UpperTriPair m) := by simp [sA]
          _ = m.choose 2 := card_upperTriPair m
  · let sA : Finset (GammaVertex m) := Finset.univ.map Function.Embedding.inl
    have hclA : (gammaGraph m).IsClique (sA : Set (GammaVertex m)) := by
      intro x hx y hy hne
      simp only [Finset.mem_coe, sA, Finset.mem_map, Finset.mem_univ, true_and,
        Function.Embedding.inl_apply] at hx hy
      rcases hx with ⟨p, rfl⟩
      rcases hy with ⟨q, rfl⟩
      exact gammaGraph_adj_inl_inl.mpr (fun hpq ↦ hne (congrArg Sum.inl hpq))
    calc
      m.choose 2 = Fintype.card (UpperTriPair m) := (card_upperTriPair m).symm
      _ = sA.card := by simp [sA]
      _ ≤ (gammaGraph m).cliqueNum := hclA.card_le_cliqueNum

private lemma degree_gammaGraph_inl {m : ℕ} (p : UpperTriPair m) :
    (gammaGraph m).degree (.inl p) = m.choose 2 + 1 := by
  have hp_ne : p.1.1 ≠ p.1.2 := ne_of_lt p.2
  let s1 : Finset (GammaVertex m) := (Finset.univ.erase p).map Function.Embedding.inl
  let embB : Fin m ↪ GammaVertex m :=
    Function.Embedding.inl.trans Function.Embedding.inr
  let s2 : Finset (GammaVertex m) := ({p.1.1, p.1.2} : Finset (Fin m)).map embB
  have hdisj : Disjoint s1 s2 := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [s1, s2, embB, Finset.mem_map] at hx1 hx2
    rcases hx1 with ⟨_, _, rfl⟩
    rcases hx2 with ⟨_, _, h⟩
    simp [Function.Embedding.trans_apply] at h
  have hnbhd : (gammaGraph m).neighborFinset (.inl p) = s1 ∪ s2 := by
    ext x
    simp only [mem_neighborFinset, Finset.mem_union, s1, s2, embB, Finset.mem_map,
      Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert, Finset.mem_singleton,
      Function.Embedding.inl_apply, Function.Embedding.trans_apply, Function.Embedding.inr_apply]
    rcases x with q | (j | c)
    · simp [eq_comm]
    · simp [eq_comm]
    · simp
  rw [← card_neighborFinset_eq_degree, hnbhd, Finset.card_union_of_disjoint hdisj]
  have hs1 : s1.card = m.choose 2 - 1 := by
    simp [s1, card_upperTriPair]
  have hs2 : s2.card = 2 := by
    rw [Finset.card_map, Finset.card_pair hp_ne]
  have hpos : 1 ≤ m.choose 2 := by
    rw [← card_upperTriPair]
    exact Fintype.card_pos_iff.mpr ⟨p⟩
  omega

private lemma degree_gammaGraph_inr_inl {m : ℕ} (hm : 3 ≤ m) (j : Fin m) :
    (gammaGraph m).degree (.inr (.inl j)) = m + 1 := by
  let toPair : {i : Fin m // i ≠ j} ↪ UpperTriPair m :=
    { toFun := fun ⟨i, hne⟩ ↦
        if h : i < j then ⟨(i, j), h⟩
        else ⟨(j, i), lt_of_le_of_ne (le_of_not_gt h) hne.symm⟩
      inj' := by
        rintro ⟨i₁, h₁⟩ ⟨i₂, h₂⟩ heq
        apply Subtype.ext
        dsimp only at heq
        split_ifs at heq with hlt₁ hlt₂ hlt₂
        · exact congrArg (Prod.fst ∘ Subtype.val) heq
        · have hv := congrArg (Prod.fst ∘ Subtype.val) heq
          dsimp at hv
          exact absurd (hv ▸ hlt₁) (lt_irrefl j)
        · have hv := congrArg (Prod.fst ∘ Subtype.val) heq
          dsimp at hv
          exact absurd (hv ▸ hlt₂) (lt_irrefl j)
        · exact congrArg (Prod.snd ∘ Subtype.val) heq }
  have htoPair (x : {i : Fin m // i ≠ j}) :
      toPair x = if h : x.1 < j then ⟨(x.1, j), h⟩
        else ⟨(j, x.1), lt_of_le_of_ne (le_of_not_gt h) x.2.symm⟩ := rfl
  let s1 : Finset (GammaVertex m) :=
    Finset.univ.map (toPair.trans Function.Embedding.inl)
  let c₀ : Fin (2 * m) := ⟨j.val, by omega⟩
  let c₁ : Fin (2 * m) := ⟨j.val + m, by omega⟩
  have hc_ne : c₀ ≠ c₁ := fun h ↦ by
    have hv := congrArg Fin.val h; simp only [c₀, c₁] at hv; omega
  let embC : Fin (2 * m) ↪ GammaVertex m :=
    Function.Embedding.inr.trans Function.Embedding.inr
  let s2 : Finset (GammaVertex m) := ({c₀, c₁} : Finset (Fin (2 * m))).map embC
  have hdisj : Disjoint s1 s2 := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [s1, s2, embC, Finset.mem_map] at hx1 hx2
    rcases hx1 with ⟨_, _, rfl⟩
    rcases hx2 with ⟨_, _, h⟩
    simp [Function.Embedding.trans_apply] at h
  have hnbhd : (gammaGraph m).neighborFinset (.inr (.inl j)) = s1 ∪ s2 := by
    ext x
    simp only [mem_neighborFinset, Finset.mem_union, s1, s2, embC, Finset.mem_map,
      Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton,
      Function.Embedding.trans_apply, Function.Embedding.inl_apply, Function.Embedding.inr_apply]
    rcases x with p | (j' | k)
    · simp only [gammaGraph_adj_inr_inl_inl, Sum.inl.injEq, reduceCtorEq, and_false, exists_false,
        or_false]
      constructor
      · rintro (hp1 | hp2)
        · refine ⟨⟨p.1.2, ne_of_gt (hp1 ▸ p.2)⟩, ?_⟩
          rw [htoPair]
          split_ifs with hlt
          · exact absurd hlt (not_lt_of_gt (hp1 ▸ p.2))
          · exact Subtype.ext (Prod.ext hp1.symm rfl)
        · refine ⟨⟨p.1.1, ne_of_lt (hp2 ▸ p.2)⟩, ?_⟩
          rw [htoPair]
          split_ifs with hlt
          · exact Subtype.ext (Prod.ext rfl hp2.symm)
          · exact absurd (hp2 ▸ p.2) hlt
      · rintro ⟨x, rfl⟩
        rw [htoPair]
        split_ifs <;> simp
    · simp
    · simp only [gammaGraph_adj_inr_inl_inr_inr, reduceCtorEq, exists_false,
        Sum.inr.injEq, false_or]
      constructor
      · rintro (hk0 | hk1)
        · exact ⟨c₀, Or.inl rfl, Fin.ext hk0.symm⟩
        · exact ⟨c₁, Or.inr rfl, Fin.ext hk1.symm⟩
      · rintro ⟨c, rfl | rfl, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
  rw [← card_neighborFinset_eq_degree, hnbhd, Finset.card_union_of_disjoint hdisj]
  have hs1 : s1.card = m - 1 := by
    simp only [s1, Finset.card_map, Finset.card_univ]
    rw [Fintype.card_subtype_compl, Fintype.card_fin]
    have huniq : Fintype.card {x : Fin m // x = j} = 1 := Fintype.card_unique
    rw [huniq]
  have hs2 : s2.card = 2 := by
    rw [Finset.card_map, Finset.card_pair hc_ne]
  omega

private lemma degree_gammaGraph_inr_inr {m : ℕ} (hm : 3 ≤ m) (k : Fin (2 * m)) :
    (gammaGraph m).degree (.inr (.inr k)) = 3 := by
  have h2m : 3 ≤ 2 * m := by omega
  have hk := k.isLt
  let j₀ : Fin m := ⟨k.val % m, Nat.mod_lt _ (by omega)⟩
  let cPrev : Fin (2 * m) := ⟨if k.val = 0 then 2 * m - 1 else k.val - 1, by split_ifs <;> omega⟩
  let cNext : Fin (2 * m) := ⟨if k.val + 1 = 2 * m then 0 else k.val + 1, by split_ifs <;> omega⟩
  have hc_ne : cPrev ≠ cNext := fun h ↦ by
    have hv := congrArg Fin.val h; dsimp only [cPrev, cNext] at hv; split_ifs at hv <;> omega
  let s1 : Finset (GammaVertex m) := {.inr (.inl j₀)}
  let embC : Fin (2 * m) ↪ GammaVertex m :=
    Function.Embedding.inr.trans Function.Embedding.inr
  let s2 : Finset (GammaVertex m) := ({cPrev, cNext} : Finset (Fin (2 * m))).map embC
  have hdisj : Disjoint s1 s2 := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [s1, s2, embC, Finset.mem_singleton, Finset.mem_map] at hx1 hx2
    rcases hx2 with ⟨_, _, h⟩
    rw [hx1] at h
    simp [Function.Embedding.trans_apply] at h
  have hnbhd : (gammaGraph m).neighborFinset (.inr (.inr k)) = s1 ∪ s2 := by
    ext x
    simp only [mem_neighborFinset, Finset.mem_union, s1, s2, embC, Finset.mem_singleton,
      Finset.mem_map, Finset.mem_insert, Function.Embedding.trans_apply,
      Function.Embedding.inr_apply]
    rcases x with p | (j | c)
    · simp
    · simp only [gammaGraph_adj_inr_inr_inr_inl, Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq,
        and_false, exists_false, or_false]
      have hj := j.isLt
      constructor
      · rintro (h0 | h1)
        · apply Fin.ext
          simp only [j₀, h0, Nat.mod_eq_of_lt hj]
        · apply Fin.ext
          have hmod : (j.val + m) % m = j.val := by
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt hj]
          simp only [j₀, h1, hmod]
      · rintro rfl
        simp only [j₀]
        by_cases hlt : k.val < m
        · left; rw [Nat.mod_eq_of_lt hlt]
        · right
          have hsub : k.val - m < m := by omega
          have heq : k.val = (k.val - m) + m := by omega
          rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hsub]
    · simp only [gammaGraph_adj_inr_inr_inr_inr, cycleGraph_adj_iff_val h2m, reduceCtorEq,
        Sum.inr.injEq, false_or]
      have hc := c.isLt
      constructor
      · intro hadj
        by_cases hprev : c.val = cPrev.val
        · exact ⟨cPrev, Or.inl rfl, Fin.ext hprev.symm⟩
        · refine ⟨cNext, Or.inr rfl, Fin.ext ?_⟩
          dsimp only [cPrev, cNext] at hprev ⊢
          split_ifs at hprev ⊢ <;> omega
      · rintro ⟨w, rfl | rfl, rfl⟩
        · dsimp only [cPrev]; split_ifs <;> omega
        · dsimp only [cNext]; split_ifs <;> omega
  rw [← card_neighborFinset_eq_degree, hnbhd, Finset.card_union_of_disjoint hdisj]
  have hs1 : s1.card = 1 := Finset.card_singleton _
  have hs2 : s2.card = 2 := by rw [Finset.card_map, Finset.card_pair hc_ne]
  omega

/-- For every $m \ge 3$, the graph $\Gamma_m$ has $\binom{\binom{m}{2}}{2} + 2\binom{m}{2} + 4m$
edges. -/
theorem card_edgeFinset_gammaGraph {m : ℕ} (hm : 3 ≤ m) :
    (gammaGraph m).edgeFinset.card = (m.choose 2).choose 2 + 2 * m.choose 2 + 4 * m := by
  have hsum := (gammaGraph m).sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at hsum
  simp only [degree_gammaGraph_inl, degree_gammaGraph_inr_inl hm, degree_gammaGraph_inr_inr hm,
    Finset.sum_const, Finset.card_univ, card_upperTriPair, Fintype.card_fin, smul_eq_mul] at hsum
  have hc2 := two_mul_choose_two_add (m.choose 2)
  have hm2 := two_mul_choose_two_add m
  nlinarith

end GammaConstruction

end Papers.arxiv_2405_09656
