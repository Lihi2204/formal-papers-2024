module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muwen Wang, Ghulam Haidar, Faisal
   Yousafzai, Murad Ul Islam Khan, Waseem Sikandar, Asad Ul Islam Khan, "Metric dimensions of
   bicyclic graphs with potential applications in Supply Chain Logistics", arXiv:2409.02947
   (v1), https://arxiv.org/abs/2409.02947. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.ExtremalMetricDimension
public import PaperLib.Combinatorics.SimpleGraph.MetricDimension
public import PaperLib.Combinatorics.SimpleGraph.PendantPruning
public import PaperLib.Combinatorics.SimpleGraph.TreeMetricDimension
public import PaperLib.Combinatorics.SimpleGraph.TotalMutualVisibility.ThetaGraph
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Nat.Dist

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Shared Carriers, Isomorphisms, and Closed-Form Theta Distances

This module defines the Type-III base bicyclic graph family $\mathcal{C}_{p, q, r}$ on
`Fin (p + q + r)` (`bicyclicTypeIII p q r`) together with:

1. Graph isomorphisms to `SimpleGraph.thetaGraph ![p + 1, q - 1, r + 1]`, arm-permutation symmetry
   (`thetaGraphPerm`), left--right symmetry $\mathcal{C}_{p, q, r} \simeq \mathcal{C}_{r, q, p}$
   (`bicyclicTypeIIIComm`), and the degenerate cycle case `q = 2, r = 0`.
2. Connectedness, degree formulas, bicyclicity (`SimpleGraph.IsBicyclic`), and the universal
   degree-based lower bound `2 ≤ (bicyclicTypeIII p q r).metricDim`.
3. Closed-form exact shortest-path distance `thetaDist` on any 3-arm theta graph `thetaGraph a` with
   positive arm lengths (`∀ e, 1 ≤ a e`), together with metric-generator and lower-bound bridges.
-/

public section

namespace Papers.arxiv_2409_02947

open SimpleGraph PaperLib.SimpleGraph

/-! ### 1. Type-III Base Bicyclic Graph $\mathcal{C}_{p, q, r}$ -/

private def bicyclicStep (u v : ℕ) : Prop :=
  u + 1 = v ∨ v + 1 = u

private lemma bicyclicStep_symm {u v : ℕ} (h : bicyclicStep u v) : bicyclicStep v u :=
  h.symm

private lemma bicyclicStep_irrefl {u : ℕ} : ¬ bicyclicStep u u := by
  simp [bicyclicStep]

private def bicyclicEdgeProp (p q r u v : ℕ) : Prop :=
  (u < p ∧ v < p ∧ bicyclicStep u v) ∨
  (p ≤ u ∧ u < p + q ∧ p ≤ v ∧ v < p + q ∧ bicyclicStep u v) ∨
  (p + q ≤ u ∧ u < p + q + r ∧ p + q ≤ v ∧ v < p + q + r ∧ bicyclicStep u v) ∨
  (1 ≤ p ∧ 2 ≤ q ∧ ((u = 0 ∧ v = p) ∨ (u = p ∧ v = 0) ∨
    (u = p - 1 ∧ v = p + q - 1) ∨ (u = p + q - 1 ∧ v = p - 1))) ∨
  (1 ≤ r ∧ 2 ≤ q ∧ ((u = p ∧ v = p + q) ∨ (u = p + q ∧ v = p) ∨
    (u = p + q - 1 ∧ v = p + q + r - 1) ∨ (u = p + q + r - 1 ∧ v = p + q - 1))) ∨
  ((p = 0 ∨ r = 0) ∧ 2 ≤ q ∧ ((u = p ∧ v = p + q - 1) ∨ (u = p + q - 1 ∧ v = p)))

private lemma bicyclicEdgeProp_symm (p q r u v : ℕ) (h : bicyclicEdgeProp p q r u v) :
    bicyclicEdgeProp p q r v u := by
  rcases h with h | h | h | h | h | h
  · exact Or.inl ⟨h.2.1, h.1, bicyclicStep_symm h.2.2⟩
  · exact Or.inr (Or.inl ⟨h.2.2.1, h.2.2.2.1, h.1, h.2.1, bicyclicStep_symm h.2.2.2.2⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h.2.2.1, h.2.2.2.1, h.1, h.2.1, bicyclicStep_symm h.2.2.2.2⟩))
  · rcases h with ⟨hp, hq, h1 | h2 | h3 | h4⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hp, hq, Or.inr (Or.inl ⟨h1.2, h1.1⟩)⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hp, hq, Or.inl ⟨h2.2, h2.1⟩⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hp, hq, Or.inr (Or.inr (Or.inr ⟨h3.2, h3.1⟩))⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hp, hq, Or.inr (Or.inr (Or.inl ⟨h4.2, h4.1⟩))⟩)))
  · rcases h with ⟨hr, hq, h1 | h2 | h3 | h4⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hr, hq, Or.inr (Or.inl ⟨h1.2, h1.1⟩)⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hr, hq, Or.inl ⟨h2.2, h2.1⟩⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨hr, hq, Or.inr (Or.inr (Or.inr ⟨h3.2, h3.1⟩))⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨hr, hq, Or.inr (Or.inr (Or.inl ⟨h4.2, h4.1⟩))⟩))))
  · rcases h with ⟨hpr, hq, h1 | h2⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hpr, hq, Or.inr ⟨h1.2, h1.1⟩⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hpr, hq, Or.inl ⟨h2.2, h2.1⟩⟩))))

private lemma bicyclicEdgeProp_irrefl (p q r u : ℕ) : ¬ bicyclicEdgeProp p q r u u := by
  rintro (⟨_, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ |
    ⟨hp, hq, h⟩ | ⟨hr, hq, h⟩ | ⟨_, hq, h⟩)
  · exact bicyclicStep_irrefl h
  · exact bicyclicStep_irrefl h
  · exact bicyclicStep_irrefl h
  · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

/-- The Type-III base bicyclic graph $\mathcal{C}_{p, q, r}$ on `Fin (p + q + r)`, formed from
paths $P_1 = \{v_1, \dots, v_p\}$, $P_2 = \{v_{p+1}, \dots, v_{p+q}\}$, and
$P_3 = \{v_{p+q+1}, \dots, v_{p+q+r}\}$ by connecting the endpoints of $P_1$ and $P_3$ to those
of $P_2$ (with a direct edge between $v_{p+1}$ and $v_{p+q}$ when $p = 0$ or $r = 0$). -/
def bicyclicTypeIII (p q r : ℕ) : SimpleGraph (Fin (p + q + r)) where
  Adj u v := bicyclicEdgeProp p q r u.1 v.1
  symm := ⟨fun _ _ h ↦ bicyclicEdgeProp_symm p q r _ _ h⟩
  loopless := ⟨fun u h ↦ bicyclicEdgeProp_irrefl p q r u.1 h⟩

/-- Definitional characterization of adjacency in `bicyclicTypeIII`. -/
@[simp]
theorem bicyclicTypeIII_adj {p q r : ℕ} {u v : Fin (p + q + r)} :
    (bicyclicTypeIII p q r).Adj u v ↔
      (u.1 < p ∧ v.1 < p ∧ (u.1 + 1 = v.1 ∨ v.1 + 1 = u.1)) ∨
      (p ≤ u.1 ∧ u.1 < p + q ∧ p ≤ v.1 ∧ v.1 < p + q ∧ (u.1 + 1 = v.1 ∨ v.1 + 1 = u.1)) ∨
      (p + q ≤ u.1 ∧ u.1 < p + q + r ∧ p + q ≤ v.1 ∧ v.1 < p + q + r ∧
        (u.1 + 1 = v.1 ∨ v.1 + 1 = u.1)) ∨
      (1 ≤ p ∧ 2 ≤ q ∧ ((u.1 = 0 ∧ v.1 = p) ∨ (u.1 = p ∧ v.1 = 0) ∨
        (u.1 = p - 1 ∧ v.1 = p + q - 1) ∨ (u.1 = p + q - 1 ∧ v.1 = p - 1))) ∨
      (1 ≤ r ∧ 2 ≤ q ∧ ((u.1 = p ∧ v.1 = p + q) ∨ (u.1 = p + q ∧ v.1 = p) ∨
        (u.1 = p + q - 1 ∧ v.1 = p + q + r - 1) ∨ (u.1 = p + q + r - 1 ∧ v.1 = p + q - 1))) ∨
      ((p = 0 ∨ r = 0) ∧ 2 ≤ q ∧
        ((u.1 = p ∧ v.1 = p + q - 1) ∨ (u.1 = p + q - 1 ∧ v.1 = p))) :=
  Iff.rfl

/-- Decidable adjacency instance for `bicyclicTypeIII`. -/
instance instDecidableRelBicyclicTypeIIIAdj (p q r : ℕ) :
    DecidableRel (bicyclicTypeIII p q r).Adj :=
  fun _ _ ↦ decidable_of_iff' _ bicyclicTypeIII_adj

/-! ### 2. Isomorphism with `thetaGraph`, Symmetries, and Bicyclicity -/

/-- Vertex bijection from `Fin (p + q + r)` to the vertex type of
`SimpleGraph.thetaGraph ![p + 1, q - 1, r + 1]` for `2 ≤ q`. -/
@[expose] def bicyclicToTheta (p q r : ℕ) (hq : 2 ≤ q) (u : Fin (p + q + r)) :
    Fin 2 ⊕ Σ e : Fin 3, Fin (![p + 1, q - 1, r + 1] e - 1) :=
  if h1 : u.1 < p then Sum.inr ⟨0, ⟨u.1, by simp [h1]⟩⟩
  else if h2 : u.1 = p then Sum.inl 0
  else if h3 : u.1 < p + q - 1 then Sum.inr ⟨1, ⟨u.1 - (p + 1), by simp; omega⟩⟩
  else if h4 : u.1 = p + q - 1 then Sum.inl 1
  else Sum.inr ⟨2, ⟨u.1 - (p + q), by simp; omega⟩⟩

/-- Inverse vertex map from `SimpleGraph.thetaGraph ![p + 1, q - 1, r + 1]` to `Fin (p + q + r)`
for `2 ≤ q`. -/
@[expose] def thetaToBicyclic (p q r : ℕ) (hq : 2 ≤ q) :
    (Fin 2 ⊕ Σ e : Fin 3, Fin (![p + 1, q - 1, r + 1] e - 1)) → Fin (p + q + r)
  | Sum.inl 0 => ⟨p, by omega⟩
  | Sum.inl 1 => ⟨p + q - 1, by omega⟩
  | Sum.inr ⟨0, i⟩ => ⟨i.1, by have := i.2; simp at this; omega⟩
  | Sum.inr ⟨1, i⟩ => ⟨p + 1 + i.1, by have := i.2; simp at this; omega⟩
  | Sum.inr ⟨2, i⟩ => ⟨p + q + i.1, by have := i.2; simp at this; omega⟩

@[simp]
theorem bicyclicToTheta_lt_p {p q r : ℕ} (hq : 2 ≤ q) (u : Fin (p + q + r)) (h : u.1 < p) :
    bicyclicToTheta p q r hq u = Sum.inr ⟨0, ⟨u.1, by simp [h]⟩⟩ := by
  simp [bicyclicToTheta, h]

@[simp]
theorem bicyclicToTheta_eq_p {p q r : ℕ} (hq : 2 ≤ q) (u : Fin (p + q + r)) (h : u.1 = p) :
    bicyclicToTheta p q r hq u = Sum.inl 0 := by
  simp [bicyclicToTheta, h]

@[simp]
theorem bicyclicToTheta_mid {p q r : ℕ} (hq : 2 ≤ q) (u : Fin (p + q + r))
    (h1 : p + 1 ≤ u.1) (h2 : u.1 < p + q - 1) :
    bicyclicToTheta p q r hq u = Sum.inr ⟨1, ⟨u.1 - (p + 1), by simp; omega⟩⟩ := by
  have ha : ¬ u.1 < p := by omega
  have hb : u.1 ≠ p := by omega
  simp [bicyclicToTheta, ha, hb, h2]

@[simp]
theorem bicyclicToTheta_eq_end_p2 {p q r : ℕ} (hq : 2 ≤ q) (u : Fin (p + q + r))
    (h : u.1 = p + q - 1) :
    bicyclicToTheta p q r hq u = Sum.inl 1 := by
  dsimp only [bicyclicToTheta]
  split_ifs <;> first | rfl | omega

@[simp]
theorem bicyclicToTheta_ge_pq {p q r : ℕ} (hq : 2 ≤ q) (u : Fin (p + q + r))
    (h : p + q ≤ u.1) :
    bicyclicToTheta p q r hq u = Sum.inr ⟨2, ⟨u.1 - (p + q), by simp; omega⟩⟩ := by
  dsimp only [bicyclicToTheta]
  split_ifs <;> first | rfl | omega

@[simp]
theorem thetaToBicyclic_inl_zero {p q r : ℕ} (hq : 2 ≤ q) :
    thetaToBicyclic p q r hq (Sum.inl 0) = ⟨p, by omega⟩ := rfl

@[simp]
theorem thetaToBicyclic_inl_one {p q r : ℕ} (hq : 2 ≤ q) :
    thetaToBicyclic p q r hq (Sum.inl 1) = ⟨p + q - 1, by omega⟩ := rfl

@[simp]
theorem thetaToBicyclic_inr_zero {p q r : ℕ} (hq : 2 ≤ q)
    (i : Fin (![p + 1, q - 1, r + 1] 0 - 1)) :
    thetaToBicyclic p q r hq (Sum.inr ⟨0, i⟩) = ⟨i.1, by have := i.2; simp at this; omega⟩ := rfl

@[simp]
theorem thetaToBicyclic_inr_one {p q r : ℕ} (hq : 2 ≤ q)
    (i : Fin (![p + 1, q - 1, r + 1] 1 - 1)) :
    thetaToBicyclic p q r hq (Sum.inr ⟨1, i⟩) =
      ⟨p + 1 + i.1, by have := i.2; simp at this; omega⟩ := rfl

@[simp]
theorem thetaToBicyclic_inr_two {p q r : ℕ} (hq : 2 ≤ q)
    (i : Fin (![p + 1, q - 1, r + 1] 2 - 1)) :
    thetaToBicyclic p q r hq (Sum.inr ⟨2, i⟩) =
      ⟨p + q + i.1, by have := i.2; simp at this; omega⟩ := rfl

/-- Left inverse relation `thetaToBicyclic (bicyclicToTheta u) = u`. -/
theorem thetaToBicyclic_bicyclicToTheta {p q r : ℕ} (hq : 2 ≤ q) (u : Fin (p + q + r)) :
    thetaToBicyclic p q r hq (bicyclicToTheta p q r hq u) = u := by
  by_cases h1 : u.1 < p
  · rw [bicyclicToTheta_lt_p hq u h1, thetaToBicyclic_inr_zero]
  · by_cases h2 : u.1 = p
    · rw [bicyclicToTheta_eq_p hq u h2, thetaToBicyclic_inl_zero]; ext; exact h2.symm
    · by_cases h3 : u.1 < p + q - 1
      · rw [bicyclicToTheta_mid hq u (by omega) h3, thetaToBicyclic_inr_one]
        ext; dsimp; omega
      · by_cases h4 : u.1 = p + q - 1
        · rw [bicyclicToTheta_eq_end_p2 hq u h4, thetaToBicyclic_inl_one]
          ext; exact h4.symm
        · rw [bicyclicToTheta_ge_pq hq u (by omega), thetaToBicyclic_inr_two]
          ext; dsimp; omega

/-- Right inverse relation `bicyclicToTheta (thetaToBicyclic x) = x`. -/
theorem bicyclicToTheta_thetaToBicyclic {p q r : ℕ} (hq : 2 ≤ q)
    (x : Fin 2 ⊕ Σ e : Fin 3, Fin (![p + 1, q - 1, r + 1] e - 1)) :
    bicyclicToTheta p q r hq (thetaToBicyclic p q r hq x) = x := by
  rcases x with b | ⟨e, i⟩
  · rcases (by simp only [Fin.ext_iff]; omega : b = 0 ∨ b = 1) with rfl | rfl
    · rw [thetaToBicyclic_inl_zero, bicyclicToTheta_eq_p hq _ rfl]
    · rw [thetaToBicyclic_inl_one, bicyclicToTheta_eq_end_p2 hq _ rfl]
  · rcases (by simp only [Fin.ext_iff]; omega : e = 0 ∨ e = 1 ∨ e = 2) with rfl | rfl | rfl
    · have hi : i.1 < p := by simpa using i.2
      rw [thetaToBicyclic_inr_zero, bicyclicToTheta_lt_p hq _ (by simp; omega)]
    · have hi : i.1 < q - 1 - 1 := by simpa using i.2
      rw [thetaToBicyclic_inr_one, bicyclicToTheta_mid hq _ (by simp) (by simp; omega)]
      refine congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp; omega))))
    · have hi : i.1 < r := by simpa using i.2
      rw [thetaToBicyclic_inr_two, bicyclicToTheta_ge_pq hq _ (by simp)]
      refine congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp; omega))))

private lemma theta_exists_arm_eq_one_iff (p q r : ℕ) :
    (∃ e : Fin 3, ![p + 1, q - 1, r + 1] e = 1) ↔ p = 0 ∨ q = 2 ∨ r = 0 := by
  constructor
  · rintro ⟨e, he⟩
    rcases (by simp only [Fin.ext_iff]; omega : e = 0 ∨ e = 1 ∨ e = 2) with rfl | rfl | rfl <;>
      simp at he <;> omega
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩

/-- Adjacency transport along `thetaToBicyclic`. -/
theorem bicyclicTypeIII_adj_thetaToBicyclic_iff {p q r : ℕ} (hq : 2 ≤ q)
    (x y : Fin 2 ⊕ Σ e : Fin 3, Fin (![p + 1, q - 1, r + 1] e - 1)) :
    (bicyclicTypeIII p q r).Adj (thetaToBicyclic p q r hq x) (thetaToBicyclic p q r hq y) ↔
      (thetaGraph ![p + 1, q - 1, r + 1]).Adj x y := by
  have h01 : ((0 : Fin 2) = 1) ↔ False := by decide
  have h10 : ((1 : Fin 2) = 0) ↔ False := by decide
  rcases x with b₁ | ⟨e₁, i₁⟩ <;> rcases y with b₂ | ⟨e₂, i₂⟩
  · rw [thetaGraph_adj_inl_inl]
    rcases (by simp only [Fin.ext_iff]; omega : b₁ = 0 ∨ b₁ = 1) with rfl | rfl <;>
      rcases (by simp only [Fin.ext_iff]; omega : b₂ = 0 ∨ b₂ = 1) with rfl | rfl
    · simp only [thetaToBicyclic_inl_zero, bicyclicTypeIII_adj, ne_eq, not_true_eq_false,
        false_and, iff_false]
      rintro (h | h | h | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩) <;> omega
    · simp only [thetaToBicyclic_inl_zero, thetaToBicyclic_inl_one, ne_eq, h01,
        not_false_eq_true, true_and, theta_exists_arm_eq_one_iff]
      rw [bicyclicTypeIII_adj]; dsimp only
      constructor
      · rintro (h | h | h | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨hpr, _, _⟩)
        · omega
        · right; left; omega
        · omega
        · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
        · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
        · rcases hpr with rfl | rfl <;> simp
      · rintro (rfl | rfl | rfl)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨Or.inl rfl, hq, Or.inl ⟨rfl, rfl⟩⟩))))
        · exact Or.inr (Or.inl ⟨le_rfl, by omega, by omega, by omega, Or.inl (by omega)⟩)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨Or.inr rfl, hq, Or.inl ⟨rfl, rfl⟩⟩))))
    · simp only [thetaToBicyclic_inl_one, thetaToBicyclic_inl_zero, ne_eq, h10,
        not_false_eq_true, true_and, theta_exists_arm_eq_one_iff]
      rw [bicyclicTypeIII_adj]; dsimp only
      constructor
      · rintro (h | h | h | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨hpr, _, _⟩)
        · omega
        · right; left; omega
        · omega
        · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
        · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
        · rcases hpr with rfl | rfl <;> simp
      · rintro (rfl | rfl | rfl)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨Or.inl rfl, hq, Or.inr ⟨rfl, rfl⟩⟩))))
        · exact Or.inr (Or.inl ⟨by omega, by omega, le_rfl, by omega, Or.inr (by omega)⟩)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨Or.inr rfl, hq, Or.inr ⟨rfl, rfl⟩⟩))))
    · simp only [thetaToBicyclic_inl_one, bicyclicTypeIII_adj, ne_eq, not_true_eq_false,
        false_and, iff_false]
      rintro (h | h | h | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩) <;> omega
  · rw [thetaGraph_adj_inl_inr]; dsimp only
    rcases (by simp only [Fin.ext_iff]; omega : b₁ = 0 ∨ b₁ = 1) with rfl | rfl <;>
      rcases (by simp only [Fin.ext_iff]; omega : e₂ = 0 ∨ e₂ = 1 ∨ e₂ = 2) with
        rfl | rfl | rfl
    · have hi₂ : i₂.1 < p := by simpa using i₂.2
      simp only [thetaToBicyclic_inl_zero, thetaToBicyclic_inr_zero, h01, false_and, or_false,
        true_and]
      rw [bicyclicTypeIII_adj]; dsimp only
      constructor
      · rintro (h | h | h | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩) <;> omega
      · intro hi0; exact Or.inr (Or.inr (Or.inr (Or.inl
          ⟨by omega, hq, Or.inr (Or.inl ⟨rfl, hi0⟩)⟩)))
    · have hi₂ : i₂.1 < q - 1 - 1 := by simpa using i₂.2
      simp only [thetaToBicyclic_inl_zero, thetaToBicyclic_inr_one, h01, false_and, or_false,
        true_and]
      rw [bicyclicTypeIII_adj]; dsimp only
      constructor
      · rintro (h | h | h | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩) <;> omega
      · intro hi0; exact Or.inr (Or.inl ⟨le_rfl, by omega, by omega, by omega,
          Or.inl (by omega)⟩)
    · have hi₂ : i₂.1 < r := by simpa using i₂.2
      simp only [thetaToBicyclic_inl_zero, thetaToBicyclic_inr_two, h01, false_and, or_false,
        true_and]
      rw [bicyclicTypeIII_adj]; dsimp only
      constructor
      · rintro (h | h | h | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩) <;> omega
      · intro hi0; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨by omega, hq, Or.inl ⟨rfl, by omega⟩⟩))))
    · have hi₂ : i₂.1 < p := by simpa using i₂.2
      simp only [thetaToBicyclic_inl_one, thetaToBicyclic_inr_zero, h10, false_and, false_or,
        true_and]
      have h0 : ![p + 1, q - 1, r + 1] 0 - 1 = p := by simp
      rw [bicyclicTypeIII_adj]; dsimp only
      constructor
      · rintro (h | h | h | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩) <;> omega
      · intro hi1; exact Or.inr (Or.inr (Or.inr (Or.inl
          ⟨by omega, hq, Or.inr (Or.inr (Or.inr ⟨rfl, by omega⟩))⟩)))
    · have hi₂ : i₂.1 < q - 1 - 1 := by simpa using i₂.2
      simp only [thetaToBicyclic_inl_one, thetaToBicyclic_inr_one, h10, false_and, false_or,
        true_and]
      have h1 : ![p + 1, q - 1, r + 1] 1 - 1 = q - 2 := by simp; omega
      rw [bicyclicTypeIII_adj]; dsimp only
      constructor
      · rintro (h | h | h | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩) <;> omega
      · intro hi1; exact Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega,
          Or.inr (by omega)⟩)
    · have hi₂ : i₂.1 < r := by simpa using i₂.2
      simp only [thetaToBicyclic_inl_one, thetaToBicyclic_inr_two, h10, false_and, false_or,
        true_and]
      have h2 : ![p + 1, q - 1, r + 1] 2 - 1 = r := by simp
      rw [bicyclicTypeIII_adj]; dsimp only
      constructor
      · rintro (h | h | h | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩) <;> omega
      · intro hi1; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨by omega, hq, Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩))⟩))))
  · rw [thetaGraph_adj_inr_inl]; dsimp only
    rcases (by simp only [Fin.ext_iff]; omega : e₁ = 0 ∨ e₁ = 1 ∨ e₁ = 2) with
        rfl | rfl | rfl <;>
      rcases (by simp only [Fin.ext_iff]; omega : b₂ = 0 ∨ b₂ = 1) with rfl | rfl
    · have hi₁ : i₁.1 < p := by simpa using i₁.2
      simp only [thetaToBicyclic_inr_zero, thetaToBicyclic_inl_zero, h01, false_and, or_false,
        true_and]
      rw [bicyclicTypeIII_adj]; dsimp only
      constructor
      · rintro (h | h | h | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩) <;> omega
      · intro hi0; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, hq, Or.inl ⟨hi0, rfl⟩⟩)))
    · have hi₁ : i₁.1 < p := by simpa using i₁.2
      simp only [thetaToBicyclic_inr_zero, thetaToBicyclic_inl_one, h10, false_and, false_or,
        true_and]
      have h0 : ![p + 1, q - 1, r + 1] 0 - 1 = p := by simp
      rw [bicyclicTypeIII_adj]; dsimp only
      constructor
      · rintro (h | h | h | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩) <;> omega
      · intro hi1; exact Or.inr (Or.inr (Or.inr (Or.inl
          ⟨by omega, hq, Or.inr (Or.inr (Or.inl ⟨by omega, rfl⟩))⟩)))
    · have hi₁ : i₁.1 < q - 1 - 1 := by simpa using i₁.2
      simp only [thetaToBicyclic_inr_one, thetaToBicyclic_inl_zero, h01, false_and, or_false,
        true_and]
      rw [bicyclicTypeIII_adj]; dsimp only
      constructor
      · rintro (h | h | h | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩) <;> omega
      · intro hi0; exact Or.inr (Or.inl ⟨by omega, by omega, le_rfl, by omega,
          Or.inr (by omega)⟩)
    · have hi₁ : i₁.1 < q - 1 - 1 := by simpa using i₁.2
      simp only [thetaToBicyclic_inr_one, thetaToBicyclic_inl_one, h10, false_and, false_or,
        true_and]
      have h1 : ![p + 1, q - 1, r + 1] 1 - 1 = q - 2 := by simp; omega
      rw [bicyclicTypeIII_adj]; dsimp only
      constructor
      · rintro (h | h | h | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩) <;> omega
      · intro hi1; exact Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega,
          Or.inl (by omega)⟩)
    · have hi₁ : i₁.1 < r := by simpa using i₁.2
      simp only [thetaToBicyclic_inr_two, thetaToBicyclic_inl_zero, h01, false_and, or_false,
        true_and]
      rw [bicyclicTypeIII_adj]; dsimp only
      constructor
      · rintro (h | h | h | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩) <;> omega
      · intro hi0; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨by omega, hq, Or.inr (Or.inl ⟨by omega, rfl⟩)⟩))))
    · have hi₁ : i₁.1 < r := by simpa using i₁.2
      simp only [thetaToBicyclic_inr_two, thetaToBicyclic_inl_one, h10, false_and, false_or,
        true_and]
      have h2 : ![p + 1, q - 1, r + 1] 2 - 1 = r := by simp
      rw [bicyclicTypeIII_adj]; dsimp only
      constructor
      · rintro (h | h | h | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩) <;> omega
      · intro hi1; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨by omega, hq, Or.inr (Or.inr (Or.inr ⟨by omega, rfl⟩))⟩))))
  · rw [thetaGraph_adj_inr_inr]; dsimp only
    rcases (by simp only [Fin.ext_iff]; omega : e₁ = 0 ∨ e₁ = 1 ∨ e₁ = 2) with
        rfl | rfl | rfl <;>
      rcases (by simp only [Fin.ext_iff]; omega : e₂ = 0 ∨ e₂ = 1 ∨ e₂ = 2) with
        rfl | rfl | rfl
    · have hi₁ : i₁.1 < p := by simpa using i₁.2
      have hi₂ : i₂.1 < p := by simpa using i₂.2
      simp only [thetaToBicyclic_inr_zero, true_and, bicyclicTypeIII_adj]
      constructor
      · rintro (h | h | h | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩) <;> omega
      · intro hstep; exact Or.inl ⟨hi₁, hi₂, hstep⟩
    · have hi₁ : i₁.1 < p := by simpa using i₁.2
      have hi₂ : i₂.1 < q - 1 - 1 := by simpa using i₂.2
      simp only [thetaToBicyclic_inr_zero, thetaToBicyclic_inr_one, Fin.reduceEq, false_and,
        bicyclicTypeIII_adj, iff_false]
      rintro (h | h | h | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩) <;> omega
    · have hi₁ : i₁.1 < p := by simpa using i₁.2
      have hi₂ : i₂.1 < r := by simpa using i₂.2
      simp only [thetaToBicyclic_inr_zero, thetaToBicyclic_inr_two, Fin.reduceEq, false_and,
        bicyclicTypeIII_adj, iff_false]
      rintro (h | h | h | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩) <;> omega
    · have hi₁ : i₁.1 < q - 1 - 1 := by simpa using i₁.2
      have hi₂ : i₂.1 < p := by simpa using i₂.2
      simp only [thetaToBicyclic_inr_one, thetaToBicyclic_inr_zero, Fin.reduceEq, false_and,
        bicyclicTypeIII_adj, iff_false]
      rintro (h | h | h | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩) <;> omega
    · have hi₁ : i₁.1 < q - 1 - 1 := by simpa using i₁.2
      have hi₂ : i₂.1 < q - 1 - 1 := by simpa using i₂.2
      simp only [thetaToBicyclic_inr_one, true_and, bicyclicTypeIII_adj]
      constructor
      · rintro (h | h | h | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩) <;> omega
      · intro hstep; exact Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega, by omega⟩)
    · have hi₁ : i₁.1 < q - 1 - 1 := by simpa using i₁.2
      have hi₂ : i₂.1 < r := by simpa using i₂.2
      simp only [thetaToBicyclic_inr_one, thetaToBicyclic_inr_two, Fin.reduceEq, false_and,
        bicyclicTypeIII_adj, iff_false]
      rintro (h | h | h | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩) <;> omega
    · have hi₁ : i₁.1 < r := by simpa using i₁.2
      have hi₂ : i₂.1 < p := by simpa using i₂.2
      simp only [thetaToBicyclic_inr_two, thetaToBicyclic_inr_zero, Fin.reduceEq, false_and,
        bicyclicTypeIII_adj, iff_false]
      rintro (h | h | h | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩) <;> omega
    · have hi₁ : i₁.1 < r := by simpa using i₁.2
      have hi₂ : i₂.1 < q - 1 - 1 := by simpa using i₂.2
      simp only [thetaToBicyclic_inr_two, thetaToBicyclic_inr_one, Fin.reduceEq, false_and,
        bicyclicTypeIII_adj, iff_false]
      rintro (h | h | h | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩) <;> omega
    · have hi₁ : i₁.1 < r := by simpa using i₁.2
      have hi₂ : i₂.1 < r := by simpa using i₂.2
      simp only [thetaToBicyclic_inr_two, true_and, bicyclicTypeIII_adj]
      constructor
      · rintro (h | h | h | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩) <;> omega
      · intro hstep; exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega,
          by omega⟩))

/-- Graph isomorphism $\mathcal{C}_{p, q, r} \simeq \Theta_{p+1, q-1, r+1}$ for `2 ≤ q`. -/
@[expose] def bicyclicTypeIIIIsoThetaGraph (p q r : ℕ) (hq : 2 ≤ q) :
    bicyclicTypeIII p q r ≃g thetaGraph ![p + 1, q - 1, r + 1] where
  toFun := bicyclicToTheta p q r hq
  invFun := thetaToBicyclic p q r hq
  left_inv := thetaToBicyclic_bicyclicToTheta hq
  right_inv := bicyclicToTheta_thetaToBicyclic hq
  map_rel_iff' := fun {u v} ↦ by
    have h := (bicyclicTypeIII_adj_thetaToBicyclic_iff hq
      (bicyclicToTheta p q r hq u) (bicyclicToTheta p q r hq v)).symm
    simpa only [Equiv.coe_fn_mk, thetaToBicyclic_bicyclicToTheta hq] using h

@[simp]
theorem bicyclicTypeIIIIsoThetaGraph_apply (p q r : ℕ) (hq : 2 ≤ q) (u : Fin (p + q + r)) :
    bicyclicTypeIIIIsoThetaGraph p q r hq u = bicyclicToTheta p q r hq u := rfl

@[simp]
theorem bicyclicTypeIIIIsoThetaGraph_symm_apply (p q r : ℕ) (hq : 2 ≤ q)
    (x : Fin 2 ⊕ Σ e : Fin 3, Fin (![p + 1, q - 1, r + 1] e - 1)) :
    (bicyclicTypeIIIIsoThetaGraph p q r hq).symm x = thetaToBicyclic p q r hq x := rfl

private lemma fin_heq_of_val {n m : ℕ} (h : n = m) {i : Fin n} {j : Fin m} (hv : i.1 = j.1) :
    HEq i j := by
  subst h; congr; exact Fin.ext hv

/-- Permuting the arm index set `Fin k` induces a graph isomorphism on `thetaGraph`. -/
@[expose] def thetaGraphPerm {k : ℕ} (a : Fin k → ℕ) (σ : Equiv.Perm (Fin k)) :
    thetaGraph a ≃g thetaGraph (a ∘ σ) where
  toFun
    | Sum.inl b => Sum.inl b
    | Sum.inr ⟨e, i⟩ => Sum.inr ⟨σ.symm e, Fin.cast (by simp) i⟩
  invFun
    | Sum.inl b => Sum.inl b
    | Sum.inr ⟨e, i⟩ => Sum.inr ⟨σ e, Fin.cast (by simp) i⟩
  left_inv := by
    rintro (b | ⟨e, i⟩)
    · rfl
    · exact congrArg Sum.inr
        (Sigma.ext (σ.apply_symm_apply e)
          (fin_heq_of_val (congrArg (fun x ↦ a x - 1) (σ.apply_symm_apply e)) rfl))
  right_inv := by
    rintro (b | ⟨e, i⟩)
    · rfl
    · exact congrArg Sum.inr
        (Sigma.ext (σ.symm_apply_apply e)
          (fin_heq_of_val (congrArg (fun x ↦ (a ∘ σ) x - 1) (σ.symm_apply_apply e)) rfl))
  map_rel_iff' := by
    rintro (b₁ | ⟨e₁, i₁⟩) (b₂ | ⟨e₂, i₂⟩)
    · simp only [Equiv.coe_fn_mk, thetaGraph_adj_inl_inl, Function.comp_apply]
      exact and_congr_right fun _ ↦
        ⟨fun ⟨e, he⟩ ↦ ⟨σ e, he⟩, fun ⟨e, he⟩ ↦ ⟨σ.symm e, by simp [he]⟩⟩
    · simp
    · simp
    · simp [σ.symm.injective.eq_iff]

@[simp]
theorem thetaGraphPerm_inl {k : ℕ} (a : Fin k → ℕ) (σ : Equiv.Perm (Fin k)) (b : Fin 2) :
    thetaGraphPerm a σ (Sum.inl b) = Sum.inl b := rfl

@[simp]
theorem thetaGraphPerm_inr {k : ℕ} (a : Fin k → ℕ) (σ : Equiv.Perm (Fin k)) (e : Fin k)
    (i : Fin (a e - 1)) :
    thetaGraphPerm a σ (Sum.inr ⟨e, i⟩) = Sum.inr ⟨σ.symm e, Fin.cast (by simp) i⟩ := rfl

private def bicyclicCommNat (p q r u : ℕ) : ℕ :=
  if u < p then r + q + u
  else if u < p + q then r + (u - p)
  else u - (p + q)

private lemma bicyclicCommNat_lt_p {p q r u : ℕ} (h : u < p) :
    bicyclicCommNat p q r u = r + q + u := by
  simp [bicyclicCommNat, h]

private lemma bicyclicCommNat_mid {p q r u : ℕ} (h1 : p ≤ u) (h2 : u < p + q) :
    bicyclicCommNat p q r u = r + (u - p) := by
  have h1' : ¬ u < p := by omega
  simp [bicyclicCommNat, h1', h2]

private lemma bicyclicCommNat_ge {p q r u : ℕ} (h : p + q ≤ u) :
    bicyclicCommNat p q r u = u - (p + q) := by
  have h1' : ¬ u < p := by omega
  have h2' : ¬ u < p + q := by omega
  simp [bicyclicCommNat, h1', h2']

private lemma bicyclicCommNat_lt {p q r u : ℕ} (hu : u < p + q + r) :
    bicyclicCommNat p q r u < r + q + p := by
  unfold bicyclicCommNat
  split_ifs <;> omega

private lemma bicyclicCommNat_invol {p q r u : ℕ} (hu : u < p + q + r) :
    bicyclicCommNat r q p (bicyclicCommNat p q r u) = u := by
  by_cases h1 : u < p
  · have hstep := bicyclicCommNat_lt_p (p := p) (q := q) (r := r) h1
    have hstep2 := bicyclicCommNat_ge (p := r) (q := q) (r := p) (u := r + q + u) (by omega)
    rw [hstep, hstep2]; omega
  · by_cases h2 : u < p + q
    · have hstep := bicyclicCommNat_mid (p := p) (q := q) (r := r) (by omega) h2
      have hstep2 :=
        bicyclicCommNat_mid (p := r) (q := q) (r := p) (u := r + (u - p)) (by omega) (by omega)
      rw [hstep, hstep2]; omega
    · have hstep := bicyclicCommNat_ge (p := p) (q := q) (r := r) (u := u) (by omega)
      have hstep2 := bicyclicCommNat_lt_p (p := r) (q := q) (r := p) (u := u - (p + q)) (by omega)
      rw [hstep, hstep2]; omega

private lemma bicyclicEdgeProp_comm {p q r u v : ℕ} (hu : u < p + q + r) (hv : v < p + q + r)
    (h : bicyclicEdgeProp p q r u v) :
    bicyclicEdgeProp r q p (bicyclicCommNat p q r u) (bicyclicCommNat p q r v) := by
  rcases h with h1 | h2 | h3 | ⟨hp, hq, h4⟩ | ⟨hr, hq, h5⟩ | ⟨hpr, hq, h6⟩
  · rw [bicyclicCommNat_lt_p h1.1, bicyclicCommNat_lt_p h1.2.1]
    exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega,
      by rcases h1.2.2 with hs | hs <;> [left; right] <;> omega⟩))
  · rw [bicyclicCommNat_mid h2.1 h2.2.1, bicyclicCommNat_mid h2.2.2.1 h2.2.2.2.1]
    exact Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega,
      by rcases h2.2.2.2.2 with hs | hs <;> [left; right] <;> omega⟩)
  · rw [bicyclicCommNat_ge h3.1, bicyclicCommNat_ge h3.2.2.1]
    exact Or.inl ⟨by omega, by omega, by rcases h3.2.2.2.2 with hs | hs <;> [left; right] <;> omega⟩
  · rcases h4 with ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩
    · rw [bicyclicCommNat_lt_p (by omega), bicyclicCommNat_mid (by omega) (by omega)]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hp, hq,
        Or.inr (Or.inl ⟨by omega, by omega⟩)⟩))))
    · rw [bicyclicCommNat_mid (by omega) (by omega), bicyclicCommNat_lt_p (by omega)]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hp, hq,
        Or.inl ⟨by omega, by omega⟩⟩))))
    · rw [bicyclicCommNat_lt_p (by omega), bicyclicCommNat_mid (by omega) (by omega)]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hp, hq,
        Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))⟩))))
    · rw [bicyclicCommNat_mid (by omega) (by omega), bicyclicCommNat_lt_p (by omega)]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hp, hq,
        Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))⟩))))
  · rcases h5 with ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩
    · rw [bicyclicCommNat_mid (by omega) (by omega), bicyclicCommNat_ge (by omega)]
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hr, hq, Or.inr (Or.inl ⟨by omega, by omega⟩)⟩)))
    · rw [bicyclicCommNat_ge (by omega), bicyclicCommNat_mid (by omega) (by omega)]
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hr, hq, Or.inl ⟨by omega, by omega⟩⟩)))
    · rw [bicyclicCommNat_mid (by omega) (by omega), bicyclicCommNat_ge (by omega)]
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hr, hq,
        Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))⟩)))
    · rw [bicyclicCommNat_ge (by omega), bicyclicCommNat_mid (by omega) (by omega)]
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hr, hq,
        Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))⟩)))
  · rcases h6 with ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩
    · rw [bicyclicCommNat_mid (by omega) (by omega), bicyclicCommNat_mid (by omega) (by omega)]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hpr.symm, hq,
        Or.inl ⟨by omega, by omega⟩⟩))))
    · rw [bicyclicCommNat_mid (by omega) (by omega), bicyclicCommNat_mid (by omega) (by omega)]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hpr.symm, hq,
        Or.inr ⟨by omega, by omega⟩⟩))))

/-- Symmetry isomorphism $\mathcal{C}_{p, q, r} \simeq \mathcal{C}_{r, q, p}$ exchanging the first
and third paths. -/
def bicyclicTypeIIIComm (p q r : ℕ) :
    bicyclicTypeIII p q r ≃g bicyclicTypeIII r q p where
  toFun u := ⟨bicyclicCommNat p q r u.1, bicyclicCommNat_lt u.2⟩
  invFun v := ⟨bicyclicCommNat r q p v.1, bicyclicCommNat_lt v.2⟩
  left_inv u := Fin.ext (bicyclicCommNat_invol u.2)
  right_inv v := Fin.ext (bicyclicCommNat_invol v.2)
  map_rel_iff' := fun {u₁ u₂} ↦ by
    refine ⟨fun h ↦ ?_, fun h ↦ bicyclicEdgeProp_comm u₁.2 u₂.2 h⟩
    have h' := bicyclicEdgeProp_comm (bicyclicCommNat_lt u₁.2) (bicyclicCommNat_lt u₂.2) h
    simp only [bicyclicCommNat_invol u₁.2, bicyclicCommNat_invol u₂.2] at h'
    exact h'

/-- Metric dimension symmetry $\beta(\mathcal{C}_{p, q, r}) = \beta(\mathcal{C}_{r, q, p})$. -/
theorem bicyclicTypeIII_metricDim_comm (p q r : ℕ) :
    (bicyclicTypeIII p q r).metricDim = (bicyclicTypeIII r q p).metricDim :=
  (bicyclicTypeIIIComm p q r).metricDim_eq

private lemma cycleGraph_adj_iff_nat {m : ℕ} (hm : 3 ≤ m) {x y : Fin m} :
    (cycleGraph m).Adj x y ↔
      x.1 + 1 = y.1 ∨ y.1 + 1 = x.1 ∨ (x.1 = 0 ∧ y.1 = m - 1) ∨ (x.1 = m - 1 ∧ y.1 = 0) := by
  have hne : NeZero m := ⟨by omega⟩
  constructor
  · intro h
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj h with rfl | rfl
    · have hadd : (x + 1).1 = if x.1 + 1 < m then x.1 + 1 else 0 := by
        rw [Fin.val_add, Fin.val_one' m, Nat.mod_eq_of_lt (by omega : 1 < m)]
        by_cases hlt : x.1 + 1 < m
        · simp [hlt, Nat.mod_eq_of_lt hlt]
        · have hx : x.1 + 1 = m := by omega
          simp [hx]
      rw [hadd]
      split_ifs with hlt
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inr ⟨by omega, rfl⟩))
    · have hadd : (y + 1).1 = if y.1 + 1 < m then y.1 + 1 else 0 := by
        rw [Fin.val_add, Fin.val_one' m, Nat.mod_eq_of_lt (by omega : 1 < m)]
        by_cases hlt : y.1 + 1 < m
        · simp [hlt, Nat.mod_eq_of_lt hlt]
        · have hy : y.1 + 1 = m := by omega
          simp [hy]
      rw [hadd]
      split_ifs with hlt
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩))
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
    rw [cycleGraph_adj, Fin.ext_iff, Fin.ext_iff, Fin.val_one' (k + 2),
      Nat.mod_eq_of_lt (by omega : 1 < k + 2)]
    intro h
    by_cases hle : y ≤ x
    · have hc := Fin.coe_sub_iff_le.mpr hle
      have hc' : (y - x).1 = if x = y then 0 else k + 2 + y.1 - x.1 := by
        by_cases hxy : x = y
        · simp [hxy]
        · have hlt : y < x := lt_of_le_of_ne hle (Ne.symm hxy)
          have := Fin.coe_sub_iff_lt.mpr hlt
          simp [hxy]; omega
      rw [hc, hc']
      split_ifs <;> rcases h with h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    · have hlt : x < y := lt_of_not_ge hle
      have hc := Fin.coe_sub_iff_lt.mpr hlt
      have hc' := Fin.coe_sub_iff_le.mpr hlt.le
      rw [hc', show (x - y).1 = k + 2 + x.1 - y.1 by omega]
      rcases h with h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

private def bicyclicTwoZeroSwap (p u : ℕ) : ℕ :=
  if u < p then u else if u = p then p + 1 else p

private lemma bicyclicTwoZeroSwap_lt {p u : ℕ} (hu : u < p + 2) :
    bicyclicTwoZeroSwap p u < p + 2 := by
  unfold bicyclicTwoZeroSwap
  split_ifs <;> omega

private lemma bicyclicTwoZeroSwap_invol {p u : ℕ} (hu : u < p + 2) :
    bicyclicTwoZeroSwap p (bicyclicTwoZeroSwap p u) = u := by
  unfold bicyclicTwoZeroSwap
  split_ifs <;> omega

private lemma bicyclicEdgeProp_two_zero_iff {p u v : ℕ} (hp : 1 ≤ p)
    (hu : u < p + 2) (hv : v < p + 2) :
    bicyclicEdgeProp p 2 0 u v ↔
      (u < p ∧ v < p ∧ (u + 1 = v ∨ v + 1 = u)) ∨
      (u = p ∧ v = p + 1) ∨ (u = p + 1 ∧ v = p) ∨
      (u = 0 ∧ v = p) ∨ (u = p ∧ v = 0) ∨
      (u = p - 1 ∧ v = p + 1) ∨ (u = p + 1 ∧ v = p - 1) := by
  unfold bicyclicEdgeProp bicyclicStep
  constructor
  · rintro (h | h | h | ⟨_, _, h⟩ | ⟨hr, _, _⟩ | ⟨_, _, h⟩)
    · exact Or.inl h
    · rcases h.2.2.2.2 with hs | hs <;> [right; (right; right)] <;> omega
    · omega
    · right; right; right; omega
    · omega
    · right; rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [left; right] <;> omega
  · rintro (h | h | h | h | h | h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega, Or.inl (by omega)⟩)
    · exact Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega, Or.inr (by omega)⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hp, le_rfl, Or.inl h⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hp, le_rfl, Or.inr (Or.inl h)⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hp, le_rfl,
        Or.inr (Or.inr (Or.inl ⟨h.1, by omega⟩))⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hp, le_rfl,
        Or.inr (Or.inr (Or.inr ⟨by omega, h.2⟩))⟩)))

private lemma bicyclicTwoZeroSwap_eq_of_lt {p u : ℕ} (h : u < p) :
    bicyclicTwoZeroSwap p u = u := by
  simp [bicyclicTwoZeroSwap, h]

private lemma bicyclicTwoZeroSwap_eq_self (p : ℕ) :
    bicyclicTwoZeroSwap p p = p + 1 := by
  simp [bicyclicTwoZeroSwap]

private lemma bicyclicTwoZeroSwap_eq_succ (p : ℕ) :
    bicyclicTwoZeroSwap p (p + 1) = p := by
  have h1 : ¬ p + 1 < p := by omega
  simp [bicyclicTwoZeroSwap, h1]

private lemma bicyclicTwoZero_adj_iff {p u v : ℕ} (hp : 1 ≤ p) (hu : u < p + 2) (hv : v < p + 2) :
    (bicyclicTwoZeroSwap p u + 1 = bicyclicTwoZeroSwap p v ∨
      bicyclicTwoZeroSwap p v + 1 = bicyclicTwoZeroSwap p u ∨
      (bicyclicTwoZeroSwap p u = 0 ∧ bicyclicTwoZeroSwap p v = p + 1) ∨
      (bicyclicTwoZeroSwap p u = p + 1 ∧ bicyclicTwoZeroSwap p v = 0)) ↔
    bicyclicEdgeProp p 2 0 u v := by
  rw [bicyclicEdgeProp_two_zero_iff hp hu hv]
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rcases (by omega : u < m + 1 ∨ u = m + 1 ∨ u = m + 2) with hu1 | hu2 | hu3 <;>
    rcases (by omega : v < m + 1 ∨ v = m + 1 ∨ v = m + 2) with hv1 | hv2 | hv3
  · rw [bicyclicTwoZeroSwap_eq_of_lt hu1, bicyclicTwoZeroSwap_eq_of_lt hv1]; omega
  · rw [bicyclicTwoZeroSwap_eq_of_lt hu1, hv2, bicyclicTwoZeroSwap_eq_self]; omega
  · rw [bicyclicTwoZeroSwap_eq_of_lt hu1, hv3, bicyclicTwoZeroSwap_eq_succ]; omega
  · rw [hu2, bicyclicTwoZeroSwap_eq_self, bicyclicTwoZeroSwap_eq_of_lt hv1]; omega
  · rw [hu2, hv2, bicyclicTwoZeroSwap_eq_self]; omega
  · rw [hu2, hv3, bicyclicTwoZeroSwap_eq_self, bicyclicTwoZeroSwap_eq_succ]; omega
  · rw [hu3, bicyclicTwoZeroSwap_eq_succ, bicyclicTwoZeroSwap_eq_of_lt hv1]; omega
  · rw [hu3, hv2, bicyclicTwoZeroSwap_eq_succ, bicyclicTwoZeroSwap_eq_self]; omega
  · rw [hu3, hv3, bicyclicTwoZeroSwap_eq_succ]; omega

/-- Degenerate edge case `q = 2, r = 0`: `bicyclicTypeIII p 2 0` is isomorphic to
`cycleGraph (p + 2)` (swapping `p` and `p + 1` so the cycle order matches `Fin (p + 2)`). -/
def bicyclicTypeIIIIsoCycleGraphOfTwoZero (p : ℕ) (hp : 1 ≤ p) :
    bicyclicTypeIII p 2 0 ≃g cycleGraph (p + 2) where
  toFun u := ⟨bicyclicTwoZeroSwap p u.1, bicyclicTwoZeroSwap_lt (by omega)⟩
  invFun v := ⟨bicyclicTwoZeroSwap p v.1, bicyclicTwoZeroSwap_lt (by omega)⟩
  left_inv u := Fin.ext (bicyclicTwoZeroSwap_invol (by omega))
  right_inv v := Fin.ext (bicyclicTwoZeroSwap_invol (by omega))
  map_rel_iff' := fun {u₁ u₂} ↦ by
    rw [cycleGraph_adj_iff_nat (by omega)]
    exact bicyclicTwoZero_adj_iff hp u₁.2 u₂.2

/-! ### 3. Closed-Form Distances on 3-Arm Theta Graphs -/

/-- Minimum arm length among the three arms of `thetaGraph a`. -/
@[expose] def thetaMinArm (a : Fin 3 → ℕ) : ℕ :=
  min (a 0) (min (a 1) (a 2))

@[simp]
theorem thetaMinArm_le (a : Fin 3 → ℕ) (e : Fin 3) : thetaMinArm a ≤ a e := by
  rcases (by simp only [Fin.ext_iff]; omega : e = 0 ∨ e = 1 ∨ e = 2) with rfl | rfl | rfl
  · exact min_le_left _ _
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans (min_le_right _ _)

theorem exists_arm_eq_thetaMinArm (a : Fin 3 → ℕ) : ∃ e : Fin 3, a e = thetaMinArm a := by
  simp only [thetaMinArm]
  rcases le_total (a 1) (a 2) with h12 | h21
  · rw [min_eq_left h12]
    rcases le_total (a 0) (a 1) with h01 | h10
    · exact ⟨0, (min_eq_left h01).symm⟩
    · exact ⟨1, (min_eq_right h10).symm⟩
  · rw [min_eq_right h21]
    rcases le_total (a 0) (a 2) with h02 | h20
    · exact ⟨0, (min_eq_left h02).symm⟩
    · exact ⟨2, (min_eq_right h20).symm⟩

theorem one_le_thetaMinArm {a : Fin 3 → ℕ} (ha : ∀ e, 1 ≤ a e) : 1 ≤ thetaMinArm a := by
  obtain ⟨e, he⟩ := exists_arm_eq_thetaMinArm a
  rw [← he]; exact ha e

/-- Shortest-path distance from `x` to the left branch vertex `Sum.inl 0` in `thetaGraph a`. -/
@[expose] def thetaArmDist0 (a : Fin 3 → ℕ) : (Fin 2 ⊕ Σ e : Fin 3, Fin (a e - 1)) → ℕ
  | Sum.inl 0 => 0
  | Sum.inl 1 => thetaMinArm a
  | Sum.inr ⟨e, i⟩ => min (i.1 + 1) (thetaMinArm a + (a e - (i.1 + 1)))

/-- Shortest-path distance from `x` to the right branch vertex `Sum.inl 1` in `thetaGraph a`. -/
@[expose] def thetaArmDist1 (a : Fin 3 → ℕ) : (Fin 2 ⊕ Σ e : Fin 3, Fin (a e - 1)) → ℕ
  | Sum.inl 0 => thetaMinArm a
  | Sum.inl 1 => 0
  | Sum.inr ⟨e, i⟩ => min (a e - (i.1 + 1)) (thetaMinArm a + (i.1 + 1))

@[simp] theorem thetaArmDist0_inl_zero (a : Fin 3 → ℕ) : thetaArmDist0 a (Sum.inl 0) = 0 := rfl
@[simp] theorem thetaArmDist0_inl_one (a : Fin 3 → ℕ) :
    thetaArmDist0 a (Sum.inl 1) = thetaMinArm a := rfl
@[simp] theorem thetaArmDist0_inr (a : Fin 3 → ℕ) (e : Fin 3) (i : Fin (a e - 1)) :
    thetaArmDist0 a (Sum.inr ⟨e, i⟩) = min (i.1 + 1) (thetaMinArm a + (a e - (i.1 + 1))) := rfl

@[simp] theorem thetaArmDist1_inl_zero (a : Fin 3 → ℕ) :
    thetaArmDist1 a (Sum.inl 0) = thetaMinArm a := rfl
@[simp] theorem thetaArmDist1_inl_one (a : Fin 3 → ℕ) : thetaArmDist1 a (Sum.inl 1) = 0 := rfl
@[simp] theorem thetaArmDist1_inr (a : Fin 3 → ℕ) (e : Fin 3) (i : Fin (a e - 1)) :
    thetaArmDist1 a (Sum.inr ⟨e, i⟩) = min (a e - (i.1 + 1)) (thetaMinArm a + (i.1 + 1)) := rfl

/-- Closed-form shortest-path distance function `thetaDist a x y` on a 3-arm theta graph. -/
@[expose] def thetaDist (a : Fin 3 → ℕ) (x y : Fin 2 ⊕ Σ e : Fin 3, Fin (a e - 1)) : ℕ :=
  match x, y with
  | Sum.inr ⟨e₁, i₁⟩, Sum.inr ⟨e₂, i₂⟩ =>
    if e₁ = e₂ then
      min (Nat.dist i₁.1 i₂.1)
        (min (thetaArmDist0 a x + thetaArmDist0 a y) (thetaArmDist1 a x + thetaArmDist1 a y))
    else
      min (thetaArmDist0 a x + thetaArmDist0 a y) (thetaArmDist1 a x + thetaArmDist1 a y)
  | _, _ => min (thetaArmDist0 a x + thetaArmDist0 a y) (thetaArmDist1 a x + thetaArmDist1 a y)

@[simp]
theorem thetaDist_self (a : Fin 3 → ℕ) (x : Fin 2 ⊕ Σ e : Fin 3, Fin (a e - 1)) :
    thetaDist a x x = 0 := by
  rcases x with b | ⟨e, i⟩
  · rcases (by simp only [Fin.ext_iff]; omega : b = 0 ∨ b = 1) with rfl | rfl <;> simp [thetaDist]
  · simp [thetaDist]

@[simp]
theorem thetaDist_inl_inl (a : Fin 3 → ℕ) (b₁ b₂ : Fin 2) :
    thetaDist a (Sum.inl b₁) (Sum.inl b₂) = if b₁ = b₂ then 0 else thetaMinArm a := by
  rcases (by simp only [Fin.ext_iff]; omega : b₁ = 0 ∨ b₁ = 1) with rfl | rfl <;>
    rcases (by simp only [Fin.ext_iff]; omega : b₂ = 0 ∨ b₂ = 1) with rfl | rfl <;>
    simp [thetaDist]

@[simp]
theorem thetaDist_inl_inr (a : Fin 3 → ℕ) (b : Fin 2) (e : Fin 3) (i : Fin (a e - 1)) :
    thetaDist a (Sum.inl b) (Sum.inr ⟨e, i⟩) =
      min (thetaArmDist0 a (Sum.inl b) + thetaArmDist0 a (Sum.inr ⟨e, i⟩))
        (thetaArmDist1 a (Sum.inl b) + thetaArmDist1 a (Sum.inr ⟨e, i⟩)) := rfl

@[simp]
theorem thetaDist_inr_inl (a : Fin 3 → ℕ) (e : Fin 3) (i : Fin (a e - 1)) (b : Fin 2) :
    thetaDist a (Sum.inr ⟨e, i⟩) (Sum.inl b) =
      min (thetaArmDist0 a (Sum.inr ⟨e, i⟩) + thetaArmDist0 a (Sum.inl b))
        (thetaArmDist1 a (Sum.inr ⟨e, i⟩) + thetaArmDist1 a (Sum.inl b)) := rfl

@[simp]
theorem thetaDist_inr_inr_same (a : Fin 3 → ℕ) (e : Fin 3) (i₁ i₂ : Fin (a e - 1)) :
    thetaDist a (Sum.inr ⟨e, i₁⟩) (Sum.inr ⟨e, i₂⟩) =
      min (Nat.dist i₁.1 i₂.1)
        (min (thetaArmDist0 a (Sum.inr ⟨e, i₁⟩) + thetaArmDist0 a (Sum.inr ⟨e, i₂⟩))
          (thetaArmDist1 a (Sum.inr ⟨e, i₁⟩) + thetaArmDist1 a (Sum.inr ⟨e, i₂⟩))) := by
  simp [thetaDist]

@[simp]
theorem thetaDist_inr_inr_ne (a : Fin 3 → ℕ) {e₁ e₂ : Fin 3} (hne : e₁ ≠ e₂)
    (i₁ : Fin (a e₁ - 1)) (i₂ : Fin (a e₂ - 1)) :
    thetaDist a (Sum.inr ⟨e₁, i₁⟩) (Sum.inr ⟨e₂, i₂⟩) =
      min (thetaArmDist0 a (Sum.inr ⟨e₁, i₁⟩) + thetaArmDist0 a (Sum.inr ⟨e₂, i₂⟩))
        (thetaArmDist1 a (Sum.inr ⟨e₁, i₁⟩) + thetaArmDist1 a (Sum.inr ⟨e₂, i₂⟩)) := by
  simp [thetaDist, hne]

private lemma thetaGraph_walk_prefix (a : Fin 3 → ℕ) (e : Fin 3) :
    ∀ k : ℕ, (hk : k < a e - 1) →
      ∃ w : (thetaGraph a).Walk (Sum.inl 0) (Sum.inr ⟨e, ⟨k, hk⟩⟩), w.length = k + 1
  | 0, hk =>
    ⟨Walk.cons ((thetaGraph_adj_inl_inr a 0 ⟨e, ⟨0, hk⟩⟩).mpr (Or.inl ⟨rfl, rfl⟩)) Walk.nil, rfl⟩
  | k + 1, hk => by
    obtain ⟨w, hw⟩ := thetaGraph_walk_prefix a e k (Nat.lt_of_succ_lt hk)
    have hadj : (thetaGraph a).Adj (Sum.inr ⟨e, ⟨k, Nat.lt_of_succ_lt hk⟩⟩)
        (Sum.inr ⟨e, ⟨k + 1, hk⟩⟩) :=
      (thetaGraph_adj_inr_inr a _ _).mpr ⟨rfl, Or.inl rfl⟩
    exact ⟨w.concat hadj, by simp [hw]⟩

private lemma thetaGraph_walk_arm_from_zero (a : Fin 3 → ℕ) (e : Fin 3) (he : 1 ≤ a e) :
    ∃ w : (thetaGraph a).Walk (Sum.inl 0) (Sum.inl 1), w.length = a e := by
  by_cases h1 : a e = 1
  · exact ⟨Walk.cons ((thetaGraph_adj_inl_inl a 0 1).mpr ⟨by decide, e, h1⟩) Walk.nil,
      by simp [h1]⟩
  · have hlt : a e - 2 < a e - 1 := by omega
    obtain ⟨w, hw⟩ := thetaGraph_walk_prefix a e (a e - 2) hlt
    have hadj : (thetaGraph a).Adj (Sum.inr ⟨e, ⟨a e - 2, hlt⟩⟩) (Sum.inl 1) :=
      (thetaGraph_adj_inr_inl a _ 1).mpr (Or.inr ⟨rfl, by dsimp; omega⟩)
    exact ⟨w.concat hadj, by simp only [Walk.length_concat, hw]; omega⟩

private lemma thetaGraph_walk_suffix (a : Fin 3 → ℕ) (e : Fin 3) (i : Fin (a e - 1)) :
    ∃ w : (thetaGraph a).Walk (Sum.inr ⟨e, i⟩) (Sum.inl 1), w.length = a e - (i.1 + 1) := by
  have hi := i.2
  have hrec : ∀ d : ℕ, ∀ k : ℕ, (hk : k < a e - 1) → d = a e - 1 - k →
      ∃ w : (thetaGraph a).Walk (Sum.inr ⟨e, ⟨k, hk⟩⟩) (Sum.inl 1), w.length = d := by
    intro d
    induction d with
    | zero =>
      intro k hk hd
      exfalso
      omega
    | succ d ih =>
      intro k hk hd
      by_cases hlast : k + 1 = a e - 1
      · have hd1 : d = 0 := by omega
        subst hd1
        have hadj : (thetaGraph a).Adj (Sum.inr ⟨e, ⟨k, hk⟩⟩) (Sum.inl 1) :=
          (thetaGraph_adj_inr_inl a _ 1).mpr (Or.inr ⟨rfl, hlast⟩)
        exact ⟨Walk.cons hadj Walk.nil, rfl⟩
      · have hk1 : k + 1 < a e - 1 := by omega
        obtain ⟨w, hw⟩ := ih (k + 1) hk1 (by omega)
        have hadj : (thetaGraph a).Adj (Sum.inr ⟨e, ⟨k, hk⟩⟩) (Sum.inr ⟨e, ⟨k + 1, hk1⟩⟩) :=
          (thetaGraph_adj_inr_inr a _ _).mpr ⟨rfl, Or.inl rfl⟩
        exact ⟨Walk.cons hadj w, by simp [hw]⟩
  obtain ⟨w, hw⟩ := hrec (a e - (i.1 + 1)) i.1 hi (by omega)
  exact ⟨w.copy (by congr) rfl, hw⟩

private lemma thetaGraph_walk_same_arm (a : Fin 3 → ℕ) (e : Fin 3) :
    ∀ d : ℕ, ∀ i₁ i₂ : Fin (a e - 1), Nat.dist i₁.1 i₂.1 = d →
      ∃ w : (thetaGraph a).Walk (Sum.inr ⟨e, i₁⟩) (Sum.inr ⟨e, i₂⟩), w.length = d := by
  intro d
  induction d with
  | zero =>
    intro i₁ i₂ hd
    have heq : i₁ = i₂ := Fin.ext (by simp only [Nat.dist] at hd; omega)
    subst heq
    exact ⟨Walk.nil, rfl⟩
  | succ d ih =>
    intro i₁ i₂ hd
    rcases le_or_gt i₁.1 i₂.1 with hle | hgt
    · have hlt : i₁.1 < i₂.1 := lt_of_le_of_ne hle fun h ↦ by
        simp [Nat.dist, h] at hd
      have hk : i₁.1 + 1 < a e - 1 := lt_of_le_of_lt hlt i₂.2
      let i₁' : Fin (a e - 1) := ⟨i₁.1 + 1, hk⟩
      have hd' : Nat.dist i₁'.1 i₂.1 = d := by
        simp only [i₁', Nat.dist] at hd ⊢; omega
      obtain ⟨w, hw⟩ := ih i₁' i₂ hd'
      have hadj : (thetaGraph a).Adj (Sum.inr ⟨e, i₁⟩) (Sum.inr ⟨e, i₁'⟩) :=
        (thetaGraph_adj_inr_inr a _ _).mpr ⟨rfl, Or.inl rfl⟩
      exact ⟨Walk.cons hadj w, by simp [hw]⟩
    · have hk : i₂.1 + 1 < a e - 1 := by omega
      let i₂' : Fin (a e - 1) := ⟨i₂.1 + 1, hk⟩
      have hd' : Nat.dist i₁.1 i₂'.1 = d := by
        simp only [i₂', Nat.dist] at hd ⊢; omega
      obtain ⟨w, hw⟩ := ih i₁ i₂' hd'
      have hadj : (thetaGraph a).Adj (Sum.inr ⟨e, i₂'⟩) (Sum.inr ⟨e, i₂⟩) :=
        (thetaGraph_adj_inr_inr a _ _).mpr ⟨rfl, Or.inr rfl⟩
      exact ⟨w.concat hadj, by simp [hw]⟩

/-- Any 3-arm theta graph with positive arm lengths `∀ e, 1 ≤ a e` is connected. -/
theorem thetaGraph_connected_of_pos {a : Fin 3 → ℕ} (ha : ∀ e, 1 ≤ a e) :
    (thetaGraph a).Connected := by
  have h01 : (thetaGraph a).Reachable (Sum.inl 0) (Sum.inl 1) := by
    obtain ⟨w, _⟩ := thetaGraph_walk_arm_from_zero a 0 (ha 0)
    exact w.reachable
  have hreach0 : ∀ x, (thetaGraph a).Reachable (Sum.inl 0) x := by
    rintro (b | ⟨e, i⟩)
    · rcases (by simp only [Fin.ext_iff]; omega : b = 0 ∨ b = 1) with rfl | rfl
      · exact Reachable.refl _
      · exact h01
    · obtain ⟨w, _⟩ := thetaGraph_walk_prefix a e i.1 i.2
      exact (w.copy rfl rfl).reachable
  refine ⟨fun x y ↦ (hreach0 x).symm.trans (hreach0 y)⟩

private lemma thetaGraph_dist_le_thetaDist {a : Fin 3 → ℕ} (ha : ∀ e, 1 ≤ a e)
    (x y : Fin 2 ⊕ Σ e : Fin 3, Fin (a e - 1)) :
    (thetaGraph a).dist x y ≤ thetaDist a x y := by
  have hconn := thetaGraph_connected_of_pos ha
  have h01 : (thetaGraph a).dist (Sum.inl 0) (Sum.inl 1) ≤ thetaMinArm a := by
    obtain ⟨e₀, he₀⟩ := exists_arm_eq_thetaMinArm a
    obtain ⟨w, hw⟩ := thetaGraph_walk_arm_from_zero a e₀ (ha e₀)
    exact (dist_le w).trans (by rw [hw, he₀])
  have h_arm0 : ∀ z, (thetaGraph a).dist (Sum.inl 0) z ≤ thetaArmDist0 a z := by
    rintro (b | ⟨e, i⟩)
    · rcases (by simp only [Fin.ext_iff]; omega : b = 0 ∨ b = 1) with rfl | rfl
      · simp
      · exact h01
    · simp only [thetaArmDist0_inr, le_min_iff]
      refine ⟨?_, ?_⟩
      · obtain ⟨w, hw⟩ := thetaGraph_walk_prefix a e i.1 i.2
        exact (dist_le (w.copy rfl rfl)).trans_eq hw
      · obtain ⟨w, hw⟩ := thetaGraph_walk_suffix a e i
        have htri := hconn.dist_triangle (u := Sum.inl 0) (v := Sum.inl 1) (w := Sum.inr ⟨e, i⟩)
        have hd1 : (thetaGraph a).dist (Sum.inl 1) (Sum.inr ⟨e, i⟩) ≤ a e - (i.1 + 1) := by
          rw [SimpleGraph.dist_comm (G := thetaGraph a)]
          exact (dist_le w).trans_eq hw
        omega
  have h_arm1 : ∀ z, (thetaGraph a).dist (Sum.inl 1) z ≤ thetaArmDist1 a z := by
    rintro (b | ⟨e, i⟩)
    · rcases (by simp only [Fin.ext_iff]; omega : b = 0 ∨ b = 1) with rfl | rfl
      · rw [SimpleGraph.dist_comm (G := thetaGraph a)]; exact h01
      · simp
    · simp only [thetaArmDist1_inr, le_min_iff]
      refine ⟨?_, ?_⟩
      · obtain ⟨w, hw⟩ := thetaGraph_walk_suffix a e i
        rw [SimpleGraph.dist_comm (G := thetaGraph a)]
        exact (dist_le w).trans_eq hw
      · obtain ⟨w, hw⟩ := thetaGraph_walk_prefix a e i.1 i.2
        have htri := hconn.dist_triangle (u := Sum.inl 1) (v := Sum.inl 0) (w := Sum.inr ⟨e, i⟩)
        have hd0 : (thetaGraph a).dist (Sum.inl 0) (Sum.inr ⟨e, i⟩) ≤ i.1 + 1 :=
          (dist_le (w.copy rfl rfl)).trans_eq hw
        rw [SimpleGraph.dist_comm (G := thetaGraph a) (u := Sum.inl 1) (v := Sum.inl 0)] at htri
        omega
  have h_end_bound :
      (thetaGraph a).dist x y ≤
        min (thetaArmDist0 a x + thetaArmDist0 a y) (thetaArmDist1 a x + thetaArmDist1 a y) := by
    refine le_min ?_ ?_
    · have htri := hconn.dist_triangle (u := x) (v := Sum.inl 0) (w := y)
      rw [SimpleGraph.dist_comm (G := thetaGraph a) (u := x) (v := Sum.inl 0)] at htri
      exact htri.trans (Nat.add_le_add (h_arm0 x) (h_arm0 y))
    · have htri := hconn.dist_triangle (u := x) (v := Sum.inl 1) (w := y)
      rw [SimpleGraph.dist_comm (G := thetaGraph a) (u := x) (v := Sum.inl 1)] at htri
      exact htri.trans (Nat.add_le_add (h_arm1 x) (h_arm1 y))
  rcases x with b₁ | ⟨e₁, i₁⟩ <;> rcases y with b₂ | ⟨e₂, i₂⟩
  · simpa [thetaDist] using h_end_bound
  · exact h_end_bound
  · exact h_end_bound
  · by_cases he : e₁ = e₂
    · subst he
      rw [thetaDist_inr_inr_same]
      refine le_min ?_ h_end_bound
      obtain ⟨w, hw⟩ := thetaGraph_walk_same_arm a e₁ (Nat.dist i₁.1 i₂.1) i₁ i₂ rfl
      exact (dist_le w).trans_eq hw
    · rw [thetaDist_inr_inr_ne a he]
      exact h_end_bound

private lemma thetaArmDist_adj {a : Fin 3 → ℕ} (ha : ∀ e, 1 ≤ a e)
    {y z : Fin 2 ⊕ Σ e : Fin 3, Fin (a e - 1)} (h : (thetaGraph a).Adj y z) :
    (thetaArmDist0 a z ≤ thetaArmDist0 a y + 1 ∧ thetaArmDist0 a y ≤ thetaArmDist0 a z + 1) ∧
    (thetaArmDist1 a z ≤ thetaArmDist1 a y + 1 ∧ thetaArmDist1 a y ≤ thetaArmDist1 a z + 1) := by
  have hm1 : 1 ≤ thetaMinArm a := one_le_thetaMinArm ha
  rcases y with b₁ | ⟨e₁, j₁⟩ <;> rcases z with b₂ | ⟨e₂, j₂⟩
  · rw [thetaGraph_adj_inl_inl] at h
    obtain ⟨hne, e, he1⟩ := h
    have hm_le : thetaMinArm a ≤ 1 := he1 ▸ thetaMinArm_le a e
    rcases (by simp only [Fin.ext_iff]; omega : b₁ = 0 ∨ b₁ = 1) with rfl | rfl <;>
      rcases (by simp only [Fin.ext_iff]; omega : b₂ = 0 ∨ b₂ = 1) with rfl | rfl <;>
      simp_all
  · rw [thetaGraph_adj_inl_inr] at h; dsimp only at h
    have hj₂ := j₂.2
    have hma := thetaMinArm_le a e₂
    rcases (by simp only [Fin.ext_iff]; omega : b₁ = 0 ∨ b₁ = 1) with rfl | rfl
    · rcases h with ⟨_, hj0⟩ | ⟨h01, _⟩
      · simp only [thetaArmDist0_inl_zero, thetaArmDist0_inr, thetaArmDist1_inl_zero,
          thetaArmDist1_inr]
        omega
      · exact absurd h01 (by decide)
    · rcases h with ⟨h10, _⟩ | ⟨_, hj1⟩
      · exact absurd h10 (by decide)
      · simp only [thetaArmDist0_inl_one, thetaArmDist0_inr, thetaArmDist1_inl_one,
          thetaArmDist1_inr]
        omega
  · rw [thetaGraph_adj_inr_inl] at h; dsimp only at h
    have hj₁ := j₁.2
    have hma := thetaMinArm_le a e₁
    rcases (by simp only [Fin.ext_iff]; omega : b₂ = 0 ∨ b₂ = 1) with rfl | rfl
    · rcases h with ⟨_, hj0⟩ | ⟨h01, _⟩
      · simp only [thetaArmDist0_inl_zero, thetaArmDist0_inr, thetaArmDist1_inl_zero,
          thetaArmDist1_inr]
        omega
      · exact absurd h01 (by decide)
    · rcases h with ⟨h10, _⟩ | ⟨_, hj1⟩
      · exact absurd h10 (by decide)
      · simp only [thetaArmDist0_inl_one, thetaArmDist0_inr, thetaArmDist1_inl_one,
          thetaArmDist1_inr]
        omega
  · rw [thetaGraph_adj_inr_inr] at h; dsimp only at h
    obtain ⟨he, hj⟩ := h
    subst he
    rcases hj with hj | hj <;>
      simp only [thetaArmDist0_inr, thetaArmDist1_inr] <;> omega

private lemma thetaDist_triangle_adj {a : Fin 3 → ℕ} (ha : ∀ e, 1 ≤ a e)
    (x y z : Fin 2 ⊕ Σ e : Fin 3, Fin (a e - 1)) (h : (thetaGraph a).Adj y z) :
    thetaDist a x z ≤ thetaDist a x y + 1 := by
  obtain ⟨⟨h0z, h0y⟩, ⟨h1z, h1y⟩⟩ := thetaArmDist_adj ha h
  have h_arm_step :
      min (thetaArmDist0 a x + thetaArmDist0 a z) (thetaArmDist1 a x + thetaArmDist1 a z) ≤
        min (thetaArmDist0 a x + thetaArmDist0 a y) (thetaArmDist1 a x + thetaArmDist1 a y) + 1 :=
    by omega
  rcases x with bx | ⟨ex, ix⟩
  · rcases y with by_ | ⟨ey, jy⟩ <;> rcases z with bz | ⟨ez, jz⟩ <;>
      simpa [thetaDist] using h_arm_step
  · have hix := ix.2
    have hm1 : 1 ≤ thetaMinArm a := one_le_thetaMinArm ha
    have hmae := thetaMinArm_le a ex
    rcases y with by_ | ⟨ey, jy⟩ <;> rcases z with bz | ⟨ez, jz⟩
    · simpa [thetaDist] using h_arm_step
    · rw [thetaGraph_adj_inl_inr] at h
      by_cases he : ex = ez
      · subst he
        rw [thetaDist_inr_inr_same]
        rcases h with ⟨rfl, hjz⟩ | ⟨rfl, hjz⟩
        · simp only [thetaDist_inr_inl, thetaArmDist0_inr, thetaArmDist0_inl_zero, add_zero,
            thetaArmDist1_inr, thetaArmDist1_inl_zero, Nat.dist] at *
          omega
        · simp only [thetaDist_inr_inl, thetaArmDist0_inr, thetaArmDist0_inl_one,
            thetaArmDist1_inr, thetaArmDist1_inl_one, add_zero, Nat.dist] at *
          omega
      · rw [thetaDist_inr_inr_ne a he]; exact h_arm_step
    · rw [thetaGraph_adj_inr_inl] at h
      by_cases he : ex = ey
      · subst he
        rw [thetaDist_inr_inr_same]
        rcases h with ⟨rfl, hjy⟩ | ⟨rfl, hjy⟩
        · simp only [thetaDist_inr_inl, thetaArmDist0_inr, thetaArmDist0_inl_zero, add_zero,
            thetaArmDist1_inr, thetaArmDist1_inl_zero, Nat.dist] at *
          omega
        · simp only [thetaDist_inr_inl, thetaArmDist0_inr, thetaArmDist0_inl_one,
            thetaArmDist1_inr, thetaArmDist1_inl_one, add_zero, Nat.dist] at *
          omega
      · rw [thetaDist_inr_inr_ne a he]; exact h_arm_step
    · rw [thetaGraph_adj_inr_inr] at h
      obtain ⟨he_yz, hj⟩ := h
      dsimp only at he_yz
      subst he_yz
      by_cases he : ex = ey
      · subst he
        rw [thetaDist_inr_inr_same, thetaDist_inr_inr_same]
        simp only [Nat.dist] at *
        omega
      · rw [thetaDist_inr_inr_ne a he, thetaDist_inr_inr_ne a he]
        exact h_arm_step

private lemma thetaDist_le_walk_length {a : Fin 3 → ℕ} (ha : ∀ e, 1 ≤ a e)
    (x : Fin 2 ⊕ Σ e : Fin 3, Fin (a e - 1)) :
    ∀ {y z}, (w : (thetaGraph a).Walk y z) → thetaDist a x z ≤ thetaDist a x y + w.length
  | _, _, .nil => by simp
  | y, z, .cons (v := y') hadj w' => by
    have ih := thetaDist_le_walk_length ha x w'
    have hstep := thetaDist_triangle_adj ha x y y' hadj
    simp only [Walk.length_cons]
    omega

/-- Exact closed-form formula for shortest-path distance in `SimpleGraph.thetaGraph a` whenever
every arm has length at least `1`. -/
theorem thetaGraph_dist_eq {a : Fin 3 → ℕ} (ha : ∀ e, 1 ≤ a e)
    (x y : Fin 2 ⊕ Σ e : Fin 3, Fin (a e - 1)) :
    (thetaGraph a).dist x y = thetaDist a x y := by
  refine le_antisymm (thetaGraph_dist_le_thetaDist ha x y) ?_
  obtain ⟨w, hw⟩ := ((thetaGraph_connected_of_pos ha) x y).exists_walk_length_eq_dist
  have hle := thetaDist_le_walk_length ha x w
  rw [thetaDist_self, zero_add, hw] at hle
  exact hle

/-- Closed-form shortest-path distance in `bicyclicTypeIII p q r` (`2 ≤ q`) via `thetaDist`. -/
theorem bicyclicTypeIII_dist_eq {p q r : ℕ} (hq : 2 ≤ q) (u v : Fin (p + q + r)) :
    (bicyclicTypeIII p q r).dist u v =
      thetaDist ![p + 1, q - 1, r + 1]
        (bicyclicToTheta p q r hq u) (bicyclicToTheta p q r hq v) := by
  have ha : ∀ e : Fin 3, 1 ≤ ![p + 1, q - 1, r + 1] e := fun e ↦ by
    rcases (by simp only [Fin.ext_iff]; omega : e = 0 ∨ e = 1 ∨ e = 2) with rfl | rfl | rfl
    · simp
    · simp; omega
    · simp
  rw [← (bicyclicTypeIIIIsoThetaGraph p q r hq).dist_eq,
    bicyclicTypeIIIIsoThetaGraph_apply, bicyclicTypeIIIIsoThetaGraph_apply,
    thetaGraph_dist_eq ha]

/-! ### 4. Connectedness, Degrees, Bicyclicity, and Dimension Lower Bounds -/

/-- `bicyclicTypeIII p q r` is connected whenever `2 ≤ q`. -/
theorem bicyclicTypeIII_connected {p q r : ℕ} (hq : 2 ≤ q) :
    (bicyclicTypeIII p q r).Connected := by
  have ha : ∀ e : Fin 3, 1 ≤ ![p + 1, q - 1, r + 1] e := fun e ↦ by
    rcases (by simp only [Fin.ext_iff]; omega : e = 0 ∨ e = 1 ∨ e = 2) with rfl | rfl | rfl
    · simp
    · simp; omega
    · simp
  exact (bicyclicTypeIIIIsoThetaGraph p q r hq).connected_iff.mpr (thetaGraph_connected_of_pos ha)

/-- Each branch vertex `Sum.inl b` of `thetaGraph a` has degree `3` when all arms have length `≥ 1`
and at most one arm has length `1`. -/
theorem thetaGraph_degree_branch {a : Fin 3 → ℕ} (ha : ∀ e : Fin 3, 1 ≤ a e)
    (huniq : ∀ e₁ e₂ : Fin 3, e₁ ≠ e₂ → 2 ≤ a e₁ ∨ 2 ≤ a e₂) (b : Fin 2) :
    (thetaGraph a).degree (Sum.inl b) = 3 := by
  classical
  rw [← card_neighborFinset_eq_degree]
  rcases (by simp only [Fin.ext_iff]; omega : b = 0 ∨ b = 1) with rfl | rfl
  · have hset : (thetaGraph a).neighborFinset (Sum.inl 0) =
        Finset.univ.image fun e : Fin 3 ↦
          if h : 2 ≤ a e then Sum.inr ⟨e, ⟨0, by omega⟩⟩ else Sum.inl 1 := by
      ext (b' | ⟨e, i⟩)
      · rcases (by simp only [Fin.ext_iff]; omega : b' = 0 ∨ b' = 1) with rfl | rfl
        · simp only [mem_neighborFinset, thetaGraph_adj_inl_inl, ne_eq, not_true_eq_false,
            false_and, Finset.mem_image, Finset.mem_univ, true_and, false_iff, not_exists]
          intro e; split_ifs <;> simp
        · simp only [mem_neighborFinset, thetaGraph_adj_inl_inl, ne_eq, Fin.reduceEq,
            not_false_eq_true, true_and, Finset.mem_image, Finset.mem_univ]
          refine ⟨fun ⟨e, he⟩ ↦ ⟨e, by simp [he]⟩, fun ⟨e, h⟩ ↦ ?_⟩
          by_cases h2 : 2 ≤ a e
          · simp [h2] at h
          · exact ⟨e, by have := ha e; omega⟩
      · simp only [mem_neighborFinset, thetaGraph_adj_inl_inr, Fin.isValue, true_and,
          Fin.reduceEq, false_and, or_false, Finset.mem_image, Finset.mem_univ]
        refine ⟨fun hi0 ↦ ⟨e, ?_⟩, fun ⟨e', h⟩ ↦ ?_⟩
        · have h2 : 2 ≤ a e := by have := i.2; omega
          simp only [h2, ↓reduceDIte, Sum.inr.injEq]
          exact Sigma.ext rfl (heq_of_eq (Fin.ext hi0.symm))
        · by_cases h2 : 2 ≤ a e'
          · simp only [h2, ↓reduceDIte, Sum.inr.injEq] at h
            obtain ⟨rfl, hi⟩ := Sigma.mk.inj_iff.mp h
            exact (congrArg Fin.val (eq_of_heq hi)).symm
          · simp [h2] at h
    rw [hset, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
    intro e₁ e₂ h
    by_cases h21 : 2 ≤ a e₁ <;> by_cases h22 : 2 ≤ a e₂
    · simp only [h21, h22, ↓reduceDIte, Sum.inr.injEq] at h
      exact (Sigma.mk.inj_iff.mp h).1
    · simp [h21, h22] at h
    · simp [h21, h22] at h
    · by_contra hne
      rcases huniq e₁ e₂ hne with h' | h' <;> omega
  · have hset : (thetaGraph a).neighborFinset (Sum.inl 1) =
        Finset.univ.image fun e : Fin 3 ↦
          if h : 2 ≤ a e then Sum.inr ⟨e, ⟨a e - 2, by omega⟩⟩ else Sum.inl 0 := by
      ext (b' | ⟨e, i⟩)
      · rcases (by simp only [Fin.ext_iff]; omega : b' = 0 ∨ b' = 1) with rfl | rfl
        · simp only [mem_neighborFinset, thetaGraph_adj_inl_inl, ne_eq, Fin.reduceEq,
            not_false_eq_true, true_and, Finset.mem_image, Finset.mem_univ]
          refine ⟨fun ⟨e, he⟩ ↦ ⟨e, by simp [he]⟩, fun ⟨e, h⟩ ↦ ?_⟩
          by_cases h2 : 2 ≤ a e
          · simp [h2] at h
          · exact ⟨e, by have := ha e; omega⟩
        · simp only [mem_neighborFinset, thetaGraph_adj_inl_inl, ne_eq, not_true_eq_false,
            false_and, Finset.mem_image, Finset.mem_univ, true_and, false_iff, not_exists]
          intro e; split_ifs <;> simp
      · simp only [mem_neighborFinset, thetaGraph_adj_inl_inr, Fin.reduceEq, false_and,
          Fin.isValue, true_and, false_or, Finset.mem_image, Finset.mem_univ]
        refine ⟨fun hi ↦ ?_, fun ⟨e', h⟩ ↦ ?_⟩
        · have h2 : 2 ≤ a e := by have := i.2; omega
          refine ⟨e, ?_⟩
          simp only [h2, ↓reduceDIte, Sum.inr.injEq]
          exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp; omega)))
        · by_cases h2 : 2 ≤ a e'
          · simp only [h2, ↓reduceDIte, Sum.inr.injEq] at h
            obtain ⟨rfl, hi⟩ := Sigma.mk.inj_iff.mp h
            have hv := congrArg Fin.val (eq_of_heq hi)
            dsimp at hv; omega
          · simp [h2] at h
    rw [hset, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
    intro e₁ e₂ h
    by_cases h21 : 2 ≤ a e₁ <;> by_cases h22 : 2 ≤ a e₂
    · simp only [h21, h22, ↓reduceDIte, Sum.inr.injEq] at h
      exact (Sigma.mk.inj_iff.mp h).1
    · simp [h21, h22] at h
    · simp [h21, h22] at h
    · by_contra hne
      rcases huniq e₁ e₂ hne with h' | h' <;> omega

/-- Every internal vertex `Sum.inr ⟨e, i⟩` of `thetaGraph a` has degree `2`. -/
theorem thetaGraph_degree_internal (a : Fin 3 → ℕ) (e : Fin 3) (i : Fin (a e - 1)) :
    (thetaGraph a).degree (Sum.inr ⟨e, i⟩) = 2 := by
  classical
  have hi := i.2
  rw [← card_neighborFinset_eq_degree]
  let l : Fin 2 ⊕ Σ e' : Fin 3, Fin (a e' - 1) :=
    if i.1 = 0 then Sum.inl 0 else Sum.inr ⟨e, ⟨i.1 - 1, by omega⟩⟩
  let r : Fin 2 ⊕ Σ e' : Fin 3, Fin (a e' - 1) :=
    if h : i.1 + 1 = a e - 1 then Sum.inl 1 else Sum.inr ⟨e, ⟨i.1 + 1, by omega⟩⟩
  have hlr : l ≠ r := by
    dsimp only [l, r]
    split_ifs <;> simp only [ne_eq, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
      not_false_eq_true]
    · decide
    · intro h
      have hv := congrArg Fin.val (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
      dsimp at hv; omega
  have hset : (thetaGraph a).neighborFinset (Sum.inr ⟨e, i⟩) = {l, r} := by
    ext (b | ⟨e', j⟩)
    · simp only [mem_neighborFinset, thetaGraph_adj_inr_inl, Finset.mem_insert,
        Finset.mem_singleton]
      dsimp only [l, r]
      constructor
      · rintro (⟨rfl, hi0⟩ | ⟨rfl, hi1⟩)
        · left; simp [hi0]
        · right; simp only [hi1, ↓reduceDIte]
      · rintro (h | h)
        · by_cases h0 : i.1 = 0
          · simp only [h0, ↓reduceIte, Sum.inl.injEq] at h; exact Or.inl ⟨h, h0⟩
          · simp only [h0, ↓reduceIte] at h; cases h
        · by_cases h1 : i.1 + 1 = a e - 1
          · simp only [h1, ↓reduceDIte] at h; exact Or.inr ⟨Sum.inl.inj h, h1⟩
          · simp only [h1, ↓reduceDIte] at h; cases h
    · simp only [mem_neighborFinset, thetaGraph_adj_inr_inr, Finset.mem_insert,
        Finset.mem_singleton]
      dsimp only [l, r]
      constructor
      · rintro ⟨rfl, hj | hj⟩
        · right; have h1 : i.1 + 1 ≠ a e - 1 := by have := j.2; omega
          simp only [h1, ↓reduceDIte]
          exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp; omega))))
        · left; have h0 : i.1 ≠ 0 := by omega
          simp only [h0, ↓reduceIte]
          exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp; omega))))
      · rintro (h | h)
        · by_cases h0 : i.1 = 0
          · simp only [h0, ↓reduceIte] at h; cases h
          · simp only [h0, ↓reduceIte] at h
            obtain ⟨rfl, hj⟩ := Sigma.mk.inj_iff.mp (Sum.inr.inj h)
            have hv := congrArg Fin.val (eq_of_heq hj); dsimp at hv
            exact ⟨rfl, Or.inr (by omega)⟩
        · by_cases h1 : i.1 + 1 = a e - 1
          · simp only [h1, ↓reduceDIte] at h; cases h
          · simp only [h1, ↓reduceDIte] at h
            obtain ⟨rfl, hj⟩ := Sigma.mk.inj_iff.mp (Sum.inr.inj h)
            have hv := congrArg Fin.val (eq_of_heq hj); dsimp at hv
            exact ⟨rfl, Or.inl (by omega)⟩
  rw [hset, Finset.card_pair hlr]

private lemma card_edgeFinset_thetaGraph_of_two_arms (a : Fin 3 → ℕ)
    (ha : ∀ e : Fin 3, 1 ≤ a e)
    (huniq : ∀ e₁ e₂ : Fin 3, e₁ ≠ e₂ → 2 ≤ a e₁ ∨ 2 ≤ a e₂) :
    (thetaGraph a).edgeFinset.card =
      Fintype.card (Fin 2 ⊕ Σ e : Fin 3, Fin (a e - 1)) + 1 := by
  classical
  have hhand := (thetaGraph a).sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_sum_type, Fin.sum_univ_two,
    thetaGraph_degree_branch ha huniq 0, thetaGraph_degree_branch ha huniq 1] at hhand
  rw [show (∑ q : Σ e : Fin 3, Fin (a e - 1), (thetaGraph a).degree (Sum.inr q)) =
      ∑ _q : Σ e : Fin 3, Fin (a e - 1), 2 from
      Finset.sum_congr rfl fun ⟨e, i⟩ _ ↦ thetaGraph_degree_internal a e i] at hhand
  have hsum : ∑ _q : Σ e : Fin 3, Fin (a e - 1), 2 =
      2 * Fintype.card (Σ e : Fin 3, Fin (a e - 1)) := by
    simp [Finset.sum_const, smul_eq_mul, mul_comm]
  rw [hsum] at hhand
  rw [Fintype.card_sum, Fintype.card_fin]
  omega

/-- `bicyclicTypeIII p q r` is bicyclic (`IsBicyclic`: connected with `|E| = |V| + 1`) whenever
`2 ≤ q`, `p = 0 → 1 ≤ r ∧ 3 ≤ q`, and `r = 0 → 1 ≤ p ∧ 3 ≤ q`. -/
theorem bicyclicTypeIII_isBicyclic {p q r : ℕ} (hq : 2 ≤ q)
    (hp0 : p = 0 → 1 ≤ r ∧ 3 ≤ q) (hr0 : r = 0 → 1 ≤ p ∧ 3 ≤ q) :
    (bicyclicTypeIII p q r).IsBicyclic := by
  let a : Fin 3 → ℕ := ![p + 1, q - 1, r + 1]
  have ha : ∀ e : Fin 3, 1 ≤ a e := fun e ↦ by
    rcases (by simp only [Fin.ext_iff]; omega : e = 0 ∨ e = 1 ∨ e = 2) with rfl | rfl | rfl
    · simp [a]
    · simp [a]; omega
    · simp [a]
  have huniq : ∀ e₁ e₂ : Fin 3, e₁ ≠ e₂ → 2 ≤ a e₁ ∨ 2 ≤ a e₂ := fun e₁ e₂ hne ↦ by
    rcases (by simp only [Fin.ext_iff]; omega : e₁ = 0 ∨ e₁ = 1 ∨ e₁ = 2) with rfl | rfl | rfl <;>
      rcases (by simp only [Fin.ext_iff]; omega : e₂ = 0 ∨ e₂ = 1 ∨ e₂ = 2) with
        rfl | rfl | rfl <;> simp [a] at * <;> omega
  rw [(bicyclicTypeIIIIsoThetaGraph p q r hq).isBicyclic_iff]
  refine ⟨thetaGraph_connected_of_pos ha, card_edgeFinset_thetaGraph_of_two_arms a ha huniq⟩

/-- Every admissible 3-arm theta graph `thetaGraph a` with at least two arms of length `≥ 2` has
metric dimension at least `2`. -/
theorem two_le_metricDim_thetaGraph {a : Fin 3 → ℕ} (ha : ∀ e, 1 ≤ a e)
    (huniq : ∀ e₁ e₂ : Fin 3, e₁ ≠ e₂ → 2 ≤ a e₁ ∨ 2 ≤ a e₂) :
    2 ≤ (thetaGraph a).metricDim := by
  classical
  refine two_le_metricDim_of_forall_two_le_degree fun v ↦ ?_
  rcases v with b | ⟨e, i⟩
  · rw [thetaGraph_degree_branch ha huniq b]; omega
  · rw [thetaGraph_degree_internal a e i]

/-- Every admissible `bicyclicTypeIII p q r` (`2 ≤ q`, `p = 0 → 1 ≤ r ∧ 3 ≤ q`,
`r = 0 → 1 ≤ p ∧ 3 ≤ q`) has metric dimension at least `2`. -/
theorem two_le_metricDim_bicyclicTypeIII {p q r : ℕ} (hq : 2 ≤ q)
    (hp0 : p = 0 → 1 ≤ r ∧ 3 ≤ q) (hr0 : r = 0 → 1 ≤ p ∧ 3 ≤ q) :
    2 ≤ (bicyclicTypeIII p q r).metricDim := by
  let a : Fin 3 → ℕ := ![p + 1, q - 1, r + 1]
  have ha : ∀ e : Fin 3, 1 ≤ a e := fun e ↦ by
    rcases (by simp only [Fin.ext_iff]; omega : e = 0 ∨ e = 1 ∨ e = 2) with rfl | rfl | rfl
    · simp [a]
    · simp [a]; omega
    · simp [a]
  have huniq : ∀ e₁ e₂ : Fin 3, e₁ ≠ e₂ → 2 ≤ a e₁ ∨ 2 ≤ a e₂ := fun e₁ e₂ hne ↦ by
    rcases (by simp only [Fin.ext_iff]; omega : e₁ = 0 ∨ e₁ = 1 ∨ e₁ = 2) with rfl | rfl | rfl <;>
      rcases (by simp only [Fin.ext_iff]; omega : e₂ = 0 ∨ e₂ = 1 ∨ e₂ = 2) with
        rfl | rfl | rfl <;> simp [a] at * <;> omega
  rw [(bicyclicTypeIIIIsoThetaGraph p q r hq).metricDim_eq]
  exact two_le_metricDim_thetaGraph ha huniq

/-! ### 5. Resolving-Set and Dimension-Bound Helpers -/

/-- If `2 ≤ G.metricDim` and no vertex pair `{u, v}` resolves `G`, then `3 ≤ G.metricDim`. -/
theorem three_le_metricDim_of_not_isMetricGenerator_pair {V : Type*} [Finite V]
    {G : SimpleGraph V} (h2 : 2 ≤ G.metricDim)
    (hno : ∀ u v : V, ¬ G.IsMetricGenerator ({u, v} : Set V)) :
    3 ≤ G.metricDim := by
  classical
  obtain ⟨S, hcard, hS⟩ := G.exists_finset_card_eq_metricDim
  rw [← hcard]
  by_contra hlt
  have hle : S.card ≤ 2 := by omega
  have heq : S.card = 2 := by omega
  obtain ⟨u, v, _, heqv⟩ := Finset.card_eq_two.mp heq
  subst heqv
  exact hno u v (by simpa using hS)

/-- A 2-element subset `{w₁, w₂}` of `thetaGraph a` (`∀ e, 1 ≤ a e`) is a metric generator
whenever the map `z ↦ (thetaDist a x₁ z, thetaDist a x₂ z)` is injective. -/
theorem isMetricGenerator_thetaGraph_pair_of_thetaDist {a : Fin 3 → ℕ} (ha : ∀ e, 1 ≤ a e)
    (x₁ x₂ : Fin 2 ⊕ Σ e : Fin 3, Fin (a e - 1))
    (hinj : Function.Injective fun z ↦ (thetaDist a x₁ z, thetaDist a x₂ z)) :
    (thetaGraph a).IsMetricGenerator ({x₁, x₂} : Set (Fin 2 ⊕ Σ e : Fin 3, Fin (a e - 1))) := by
  rw [(thetaGraph_connected_of_pos ha).isMetricGenerator_iff_dist]
  intro z₁ z₂ hz
  by_contra hnot
  push Not at hnot
  have h1 := hnot x₁ (Set.mem_insert x₁ _)
  have h2 := hnot x₂ (Set.mem_insert_of_mem x₁ (Set.mem_singleton x₂))
  rw [thetaGraph_dist_eq ha, thetaGraph_dist_eq ha] at h1 h2
  exact hz (hinj (Prod.ext h1 h2))

/-- A 3-element subset `{x₁, x₂, x₃}` of `thetaGraph a` (`∀ e, 1 ≤ a e`) is a metric generator
whenever `z ↦ (thetaDist a x₁ z, thetaDist a x₂ z, thetaDist a x₃ z)` is injective. -/
theorem isMetricGenerator_thetaGraph_triple_of_thetaDist {a : Fin 3 → ℕ} (ha : ∀ e, 1 ≤ a e)
    (x₁ x₂ x₃ : Fin 2 ⊕ Σ e : Fin 3, Fin (a e - 1))
    (hinj : Function.Injective fun z ↦ (thetaDist a x₁ z, thetaDist a x₂ z, thetaDist a x₃ z)) :
    (thetaGraph a).IsMetricGenerator
      ({x₁, x₂, x₃} : Set (Fin 2 ⊕ Σ e : Fin 3, Fin (a e - 1))) := by
  rw [(thetaGraph_connected_of_pos ha).isMetricGenerator_iff_dist]
  intro z₁ z₂ hz
  by_contra hnot
  push Not at hnot
  have h1 := hnot x₁ (Set.mem_insert x₁ _)
  have h2 := hnot x₂ (Set.mem_insert_of_mem x₁ (Set.mem_insert x₂ _))
  have h3 := hnot x₃ (Set.mem_insert_of_mem x₁ (Set.mem_insert_of_mem x₂ (Set.mem_singleton x₃)))
  rw [thetaGraph_dist_eq ha, thetaGraph_dist_eq ha] at h1 h2 h3
  exact hz (hinj (Prod.ext h1 (Prod.ext h2 h3)))

/-- Transferring a 2-element `thetaDist` metric generator on `thetaGraph ![p + 1, q - 1, r + 1]`
back to `bicyclicTypeIII p q r` (`2 ≤ q`). -/
theorem isMetricGenerator_bicyclicTypeIII_pair_of_thetaDist {p q r : ℕ} (hq : 2 ≤ q)
    {w₁ w₂ : Fin (p + q + r)} {x₁ x₂ : Fin 2 ⊕ Σ e : Fin 3, Fin (![p + 1, q - 1, r + 1] e - 1)}
    (hx₁ : bicyclicToTheta p q r hq w₁ = x₁) (hx₂ : bicyclicToTheta p q r hq w₂ = x₂)
    (hinj : Function.Injective fun z ↦
      (thetaDist ![p + 1, q - 1, r + 1] x₁ z, thetaDist ![p + 1, q - 1, r + 1] x₂ z)) :
    (bicyclicTypeIII p q r).IsMetricGenerator ({w₁, w₂} : Set (Fin (p + q + r))) := by
  have ha : ∀ e : Fin 3, 1 ≤ ![p + 1, q - 1, r + 1] e := fun e ↦ by
    rcases (by simp only [Fin.ext_iff]; omega : e = 0 ∨ e = 1 ∨ e = 2) with rfl | rfl | rfl
    · simp
    · simp; omega
    · simp
  have him : (bicyclicTypeIIIIsoThetaGraph p q r hq) '' ({w₁, w₂} : Set (Fin (p + q + r))) =
      ({x₁, x₂} : Set _) := by
    simp [Set.image_insert_eq, Set.image_singleton, hx₁, hx₂]
  rw [← (bicyclicTypeIIIIsoThetaGraph p q r hq).isMetricGenerator_iff, him]
  exact isMetricGenerator_thetaGraph_pair_of_thetaDist ha x₁ x₂ hinj

/-- Transferring a 3-element `thetaDist` metric generator on `thetaGraph ![p + 1, q - 1, r + 1]`
back to `bicyclicTypeIII p q r` (`2 ≤ q`). -/
theorem isMetricGenerator_bicyclicTypeIII_triple_of_thetaDist {p q r : ℕ} (hq : 2 ≤ q)
    {w₁ w₂ w₃ : Fin (p + q + r)}
    {x₁ x₂ x₃ : Fin 2 ⊕ Σ e : Fin 3, Fin (![p + 1, q - 1, r + 1] e - 1)}
    (hx₁ : bicyclicToTheta p q r hq w₁ = x₁) (hx₂ : bicyclicToTheta p q r hq w₂ = x₂)
    (hx₃ : bicyclicToTheta p q r hq w₃ = x₃)
    (hinj : Function.Injective fun z ↦
      (thetaDist ![p + 1, q - 1, r + 1] x₁ z, thetaDist ![p + 1, q - 1, r + 1] x₂ z,
        thetaDist ![p + 1, q - 1, r + 1] x₃ z)) :
    (bicyclicTypeIII p q r).IsMetricGenerator ({w₁, w₂, w₃} : Set (Fin (p + q + r))) := by
  have ha : ∀ e : Fin 3, 1 ≤ ![p + 1, q - 1, r + 1] e := fun e ↦ by
    rcases (by simp only [Fin.ext_iff]; omega : e = 0 ∨ e = 1 ∨ e = 2) with rfl | rfl | rfl
    · simp
    · simp; omega
    · simp
  have him : (bicyclicTypeIIIIsoThetaGraph p q r hq) '' ({w₁, w₂, w₃} : Set (Fin (p + q + r))) =
      ({x₁, x₂, x₃} : Set _) := by
    simp [Set.image_insert_eq, Set.image_singleton, hx₁, hx₂, hx₃]
  rw [← (bicyclicTypeIIIIsoThetaGraph p q r hq).isMetricGenerator_iff, him]
  exact isMetricGenerator_thetaGraph_triple_of_thetaDist ha x₁ x₂ x₃ hinj

/-- Witness criterion showing `{u, v}` cannot resolve `thetaGraph a` when distinct vertices `x ≠ y`
have identical `thetaDist` distances to `u` and `v`. -/
theorem not_isMetricGenerator_thetaGraph_pair_of_exists {a : Fin 3 → ℕ} (ha : ∀ e, 1 ≤ a e)
    {u v x y : Fin 2 ⊕ Σ e : Fin 3, Fin (a e - 1)} (hne : x ≠ y)
    (h1 : thetaDist a u x = thetaDist a u y) (h2 : thetaDist a v x = thetaDist a v y) :
    ¬ (thetaGraph a).IsMetricGenerator ({u, v} : Set (Fin 2 ⊕ Σ e : Fin 3, Fin (a e - 1))) := by
  intro hgen
  rw [(thetaGraph_connected_of_pos ha).isMetricGenerator_iff_dist] at hgen
  obtain ⟨w, hw, hdiff⟩ := hgen hne
  rw [thetaGraph_dist_eq ha, thetaGraph_dist_eq ha] at hdiff
  rcases hw with rfl | rfl
  · exact hdiff h1
  · exact hdiff h2

end Papers.arxiv_2409_02947
