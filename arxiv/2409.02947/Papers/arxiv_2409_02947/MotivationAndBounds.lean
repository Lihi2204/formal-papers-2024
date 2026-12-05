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

public import PaperLib.Combinatorics.StructuralDecomposition.Modular
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Papers.arxiv_2409_02947.Defs

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum

/-!
# Preliminaries, Motivation Counterexample ($\Theta_{4, 6, 4}$), and Dimension-3 Lower Bounds

This module formalizes Section 1 (Preliminaries and Motivation) together with the general
metric-dimension lower bounds needed for Section 2 of Wang--Haidar--Yousafzai--Khan--Sikandar--
Khan (`arXiv:2409.02947v1`):

1. **Preliminaries (Theorem 1 (a)--(d))**:
   Restatements `prelim_basic_a`, `prelim_basic_b`, `prelim_basic_c`, and `prelim_basic_d` via
   `PaperLib.Combinatorics.SimpleGraph.ExtremalMetricDimension` and `TreeMetricDimension`.
2. **Dimension-`3` lower bounds for $\Theta_{k, k, k}$, $\Theta_{k, k, k+2}$,
   $\Theta_{k, k+2, k}$**:
   `three_le_metricDim_thetaGraph_kkk`, `three_le_metricDim_thetaGraph_kk_k2`, and
   `three_le_metricDim_thetaGraph_k_k2_k` for all `k ≥ 2`, plus bicyclic corollaries for
   Theorem 5 (`p = q = r + 2`) and Theorem 7 (`p = r`, `q - r ∈ {2, 4}`).
3. **Motivation counterexample (Theorem 2, Figure 2)**:
   `sedlarthm_literal_disproof` refuting the literal ordered-tuple (unsorted) reading (without
   enforcing `p ≤ q ≤ r`) of Knor--Sedlar--Škrekovski's theorem via $\Theta_{4, 6, 4}$,
   `thetaGraph_464_iso_446` exhibiting $\Theta_{4, 6, 4} \simeq \Theta_{4, 4, 6}$, exact evaluation
   `metricDim_thetaGraph_464_eq_three`, resolving basis `{u₁, u₂, v₂}`, and single-vertex
   removal witnesses (`v₅` and `w₁` upon removing `u₁`, etc.).
-/

public section

namespace Papers.arxiv_2409_02947

open SimpleGraph PaperLib.SimpleGraph

/-! ### 1. Preliminaries (Theorem 1 (a)--(d)) -/

/-- Preliminaries Theorem 1 (a) (`paper.tex:219`): a connected finite simple graph on `n ≥ 2`
vertices has metric dimension `1` if and only if it is isomorphic to the path graph `P_n`. -/
theorem prelim_basic_a {V : Type*} [Fintype V] [Nontrivial V] {G : SimpleGraph V}
    (hconn : G.Connected) :
    G.metricDim = 1 ↔ Nonempty (G ≃g pathGraph (Fintype.card V)) :=
  hconn.metricDim_eq_one_iff_nonempty_iso_pathGraph

/-- Preliminaries Theorem 1 (b) (`paper.tex:220`): a connected finite simple graph on `n ≥ 2`
vertices has metric dimension `n - 1` if and only if it is the complete graph `K_n`. -/
theorem prelim_basic_b {V : Type*} [Fintype V] [Nontrivial V] {G : SimpleGraph V}
    (hconn : G.Connected) :
    G.metricDim = Fintype.card V - 1 ↔ G = ⊤ :=
  hconn.metricDim_eq_card_sub_one_iff

/-- Preliminaries Theorem 1 (c) (`paper.tex:221`): a cycle graph `C_n` on `n ≥ 3` vertices has
metric dimension `2`. -/
theorem prelim_basic_c {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).metricDim = 2 :=
  metricDim_cycleGraph hn

/-- Preliminaries Theorem 1 (d) (`paper.tex:222`, Chartrand--Eroh--Johnson--Oellermann):
a connected finite simple graph on `n ≥ 4` vertices has metric dimension `n - 2` if and only if
it is isomorphic to `K_{n₁, n₂}`, `K_{n₁} + \overline{K}_{n₂}`, or `K_{n₁} + (K₁ ∪ K_{n₂})`. -/
theorem prelim_basic_d {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hcard : 4 ≤ Fintype.card V) :
    G.metricDim = Fintype.card V - 2 ↔
      (∃ n₁ n₂ : ℕ, 1 ≤ n₁ ∧ 1 ≤ n₂ ∧ n₁ + n₂ = Fintype.card V ∧
        Nonempty (G ≃g completeBipartiteGraph (Fin n₁) (Fin n₂))) ∨
      (∃ n₁ n₂ : ℕ, 1 ≤ n₁ ∧ 2 ≤ n₂ ∧ n₁ + n₂ = Fintype.card V ∧
        Nonempty (G ≃g (⊤ : SimpleGraph (Fin n₁)).join (⊥ : SimpleGraph (Fin n₂)))) ∨
      (∃ n₁ n₂ : ℕ, 1 ≤ n₁ ∧ 1 ≤ n₂ ∧ n₁ + n₂ + 1 = Fintype.card V ∧
        Nonempty (G ≃g (⊤ : SimpleGraph (Fin n₁)).join
          ((⊤ : SimpleGraph (Fin 1)) ⊕g (⊤ : SimpleGraph (Fin n₂))))) :=
  hconn.metricDim_eq_card_sub_two_iff hcard

/-! ### 2. Symmetries and Dimension-`3` Lower Bounds for Theta Graphs -/

private def thetaGraphCongr {k : ℕ} {a b : Fin k → ℕ} (h : a = b) :
    thetaGraph a ≃g thetaGraph b := by
  subst h; exact SimpleGraph.Iso.refl

private lemma fin3_cases (e : Fin 3) : e = 0 ∨ e = 1 ∨ e = 2 := by
  simp only [Fin.ext_iff]; omega

/-- Branch-reversal involution on `thetaGraph a`: swaps branch vertices `0 ↔ 1` and reverses each
arm `Fin (a e - 1)` via `Fin.rev`. -/
private def thetaGraphFlip {k : ℕ} (a : Fin k → ℕ) : thetaGraph a ≃g thetaGraph a where
  toFun
    | Sum.inl b => Sum.inl (if b = 0 then 1 else 0)
    | Sum.inr ⟨e, i⟩ => Sum.inr ⟨e, Fin.rev i⟩
  invFun
    | Sum.inl b => Sum.inl (if b = 0 then 1 else 0)
    | Sum.inr ⟨e, i⟩ => Sum.inr ⟨e, Fin.rev i⟩
  left_inv := by
    rintro (b | ⟨e, i⟩)
    · rcases (by simp only [Fin.ext_iff]; omega : b = 0 ∨ b = 1) with rfl | rfl <;> rfl
    · simp
  right_inv := by
    rintro (b | ⟨e, i⟩)
    · rcases (by simp only [Fin.ext_iff]; omega : b = 0 ∨ b = 1) with rfl | rfl <;> rfl
    · simp
  map_rel_iff' := by
    rintro (b₁ | ⟨e₁, i₁⟩) (b₂ | ⟨e₂, i₂⟩)
    · rcases (by simp only [Fin.ext_iff]; omega : b₁ = 0 ∨ b₁ = 1) with rfl | rfl <;>
        rcases (by simp only [Fin.ext_iff]; omega : b₂ = 0 ∨ b₂ = 1) with rfl | rfl <;> simp
    · rcases (by simp only [Fin.ext_iff]; omega : b₁ = 0 ∨ b₁ = 1) with rfl | rfl <;>
        · simp [Fin.val_rev]; have := i₂.2; omega
    · rcases (by simp only [Fin.ext_iff]; omega : b₂ = 0 ∨ b₂ = 1) with rfl | rfl <;>
        · simp [Fin.val_rev]; have := i₁.2; omega
    · simp only [Equiv.coe_fn_mk, thetaGraph_adj_inr_inr, Fin.val_rev]
      constructor <;> rintro ⟨rfl, h⟩
      · refine ⟨rfl, ?_⟩
        have h1 := i₁.2; have h2 := i₂.2
        rcases h with h | h <;> omega
      · refine ⟨rfl, ?_⟩
        have h1 := i₁.2; have h2 := i₂.2
        rcases h with h | h <;> omega

@[simp]
private theorem thetaGraphFlip_inl_zero {k : ℕ} (a : Fin k → ℕ) :
    thetaGraphFlip a (Sum.inl 0) = Sum.inl 1 := rfl

@[simp]
private theorem thetaGraphFlip_inl_one {k : ℕ} (a : Fin k → ℕ) :
    thetaGraphFlip a (Sum.inl 1) = Sum.inl 0 := rfl

@[simp]
private theorem thetaGraphFlip_inr {k : ℕ} (a : Fin k → ℕ) (e : Fin k) (i : Fin (a e - 1)) :
    thetaGraphFlip a (Sum.inr ⟨e, i⟩) = Sum.inr ⟨e, Fin.rev i⟩ := rfl

private lemma fin_heq_of_val {n m : ℕ} (h : n = m) {i : Fin n} {j : Fin m} (hv : i.1 = j.1) :
    HEq i j := by
  subst h; congr; exact Fin.ext hv

private lemma not_pair_of_iso_at {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {u v : V} (hno : ¬ H.IsMetricGenerator ({e u, e v} : Set W)) :
    ¬ G.IsMetricGenerator ({u, v} : Set V) := by
  intro hgen
  have him : e '' ({u, v} : Set V) = {e u, e v} := by
    simp [Set.image_insert_eq, Set.image_singleton]
  rw [← e.isMetricGenerator_iff, him] at hgen
  exact hno hgen

private lemma not_pair_of_perm {a : Fin 3 → ℕ} (σ : Equiv.Perm (Fin 3))
    {e₁ e₂ : Fin 3} (i : Fin (a e₁ - 1)) (j : Fin (a e₂ - 1))
    (e₁' e₂' : Fin 3) (he₁ : σ e₁' = e₁) (he₂ : σ e₂' = e₂)
    (hno : ¬ (thetaGraph (a ∘ σ)).IsMetricGenerator
      ({Sum.inr ⟨e₁', Fin.cast (by simp [he₁]) i⟩,
        Sum.inr ⟨e₂', Fin.cast (by simp [he₂]) j⟩} : Set _)) :
    ¬ (thetaGraph a).IsMetricGenerator ({Sum.inr ⟨e₁, i⟩, Sum.inr ⟨e₂, j⟩} : Set _) := by
  refine not_pair_of_iso_at (thetaGraphPerm a σ) ?_
  have h1 : thetaGraphPerm a σ (Sum.inr ⟨e₁, i⟩) =
      Sum.inr ⟨e₁', Fin.cast (by simp [he₁]) i⟩ := by
    rw [thetaGraphPerm_inr]
    exact congrArg Sum.inr (Sigma.ext (by simp [← he₁])
      (fin_heq_of_val (by simp [he₁]) rfl))
  have h2 : thetaGraphPerm a σ (Sum.inr ⟨e₂, j⟩) =
      Sum.inr ⟨e₂', Fin.cast (by simp [he₂]) j⟩ := by
    rw [thetaGraphPerm_inr]
    exact congrArg Sum.inr (Sigma.ext (by simp [← he₂])
      (fin_heq_of_val (by simp [he₂]) rfl))
  rwa [h1, h2]

private lemma thetaArmDist0_inr_eq {a : Fin 3 → ℕ} {e : Fin 3} {n : ℕ} (ha : a e = n)
    (i : Fin (a e - 1)) :
    thetaArmDist0 a (Sum.inr ⟨e, i⟩) = min (i.1 + 1) (thetaMinArm a + (n - (i.1 + 1))) := by
  rw [thetaArmDist0_inr, congrArg (· - (i.1 + 1)) ha]

private lemma thetaArmDist1_inr_eq {a : Fin 3 → ℕ} {e : Fin 3} {n : ℕ} (ha : a e = n)
    (i : Fin (a e - 1)) :
    thetaArmDist1 a (Sum.inr ⟨e, i⟩) = min (n - (i.1 + 1)) (thetaMinArm a + (i.1 + 1)) := by
  rw [thetaArmDist1_inr, congrArg (· - (i.1 + 1)) ha]

private lemma nat_dist_eq (a b : ℕ) : Nat.dist a b = (a - b) + (b - a) := by
  dsimp [Nat.dist]

private lemma thetaMinArm_eq_of_arms {a : Fin 3 → ℕ} {m : ℕ}
    (h0 : m ≤ a 0) (h1 : m ≤ a 1) (h2 : m ≤ a 2)
    (hex : a 0 = m ∨ a 1 = m ∨ a 2 = m) : thetaMinArm a = m := by
  refine le_antisymm ?_ ?_
  · rcases hex with h | h | h
    · exact h ▸ thetaMinArm_le a 0
    · exact h ▸ thetaMinArm_le a 1
    · exact h ▸ thetaMinArm_le a 2
  · obtain ⟨e, he⟩ := exists_arm_eq_thetaMinArm a
    rw [← he]
    rcases fin3_cases e with rfl | rfl | rfl <;> assumption

private lemma theta_arm_pos_of_le {k : ℕ} (hk : 2 ≤ k) {a : Fin 3 → ℕ}
    (ha0 : a 0 = k) (ha1 : a 1 = k) (ha2 : k ≤ a 2) (e : Fin 3) : 1 ≤ a e := by
  rcases fin3_cases e with rfl | rfl | rfl <;> omega

private lemma thetaMinArm_eq_k_of_le {k : ℕ} {a : Fin 3 → ℕ}
    (ha0 : a 0 = k) (ha1 : a 1 = k) (ha2 : k ≤ a 2) : thetaMinArm a = k :=
  thetaMinArm_eq_of_arms (le_of_eq ha0.symm) (le_of_eq ha1.symm) ha2 (Or.inl ha0)

private lemma not_pair_of_inl_zero {k : ℕ} (hk : 2 ≤ k) {a : Fin 3 → ℕ}
    (ha0 : a 0 = k) (ha1 : a 1 = k) (ha2 : k ≤ a 2)
    (v : Fin 2 ⊕ Σ e : Fin 3, Fin (a e - 1)) :
    ¬ (thetaGraph a).IsMetricGenerator ({Sum.inl 0, v} : Set _) := by
  have ha_pos := theta_arm_pos_of_le hk ha0 ha1 ha2
  have hma := thetaMinArm_eq_k_of_le ha0 ha1 ha2
  have ha0' : a 0 - 1 = k - 1 := by rw [ha0]
  have ha1' : a 1 - 1 = k - 1 := by rw [ha1]
  have ha2' : 1 ≤ a 2 - 1 := by omega
  rcases v with b | ⟨e, j⟩
  · refine not_isMetricGenerator_thetaGraph_pair_of_exists ha_pos
      (x := Sum.inr ⟨0, ⟨0, by omega⟩⟩) (y := Sum.inr ⟨1, ⟨0, by omega⟩⟩) (by simp) ?_ ?_
    · rw [thetaDist_inl_inr, thetaDist_inl_inr, thetaArmDist0_inl_zero, thetaArmDist1_inl_zero,
        thetaArmDist0_inr_eq ha0, thetaArmDist1_inr_eq ha0,
        thetaArmDist0_inr_eq ha1, thetaArmDist1_inr_eq ha1, hma]
    · rcases (by simp only [Fin.ext_iff]; omega : b = 0 ∨ b = 1) with rfl | rfl
      · rw [thetaDist_inl_inr, thetaDist_inl_inr, thetaArmDist0_inl_zero, thetaArmDist1_inl_zero,
          thetaArmDist0_inr_eq ha0, thetaArmDist1_inr_eq ha0,
          thetaArmDist0_inr_eq ha1, thetaArmDist1_inr_eq ha1, hma]
      · rw [thetaDist_inl_inr, thetaDist_inl_inr, thetaArmDist0_inl_one, thetaArmDist1_inl_one,
          thetaArmDist0_inr_eq ha0, thetaArmDist1_inr_eq ha0,
          thetaArmDist0_inr_eq ha1, thetaArmDist1_inr_eq ha1, hma]
  · rcases fin3_cases e with rfl | rfl | rfl
    · have hj : j.1 < k - 1 := j.2.trans_eq ha0'
      refine not_isMetricGenerator_thetaGraph_pair_of_exists ha_pos
        (x := Sum.inr ⟨1, ⟨0, by omega⟩⟩) (y := Sum.inr ⟨2, ⟨0, by omega⟩⟩) (by simp) ?_ ?_
      · rw [thetaDist_inl_inr, thetaDist_inl_inr, thetaArmDist0_inl_zero, thetaArmDist1_inl_zero,
          thetaArmDist0_inr_eq ha1, thetaArmDist1_inr_eq ha1,
          thetaArmDist0_inr, thetaArmDist1_inr, hma]
        dsimp only; omega
      · rw [thetaDist_inr_inr_ne _ (by decide), thetaDist_inr_inr_ne _ (by decide),
          thetaArmDist0_inr_eq ha0, thetaArmDist1_inr_eq ha0,
          thetaArmDist0_inr_eq ha1, thetaArmDist1_inr_eq ha1,
          thetaArmDist0_inr, thetaArmDist1_inr, hma]
        dsimp only; omega
    · have hj : j.1 < k - 1 := j.2.trans_eq ha1'
      refine not_isMetricGenerator_thetaGraph_pair_of_exists ha_pos
        (x := Sum.inr ⟨0, ⟨0, by omega⟩⟩) (y := Sum.inr ⟨2, ⟨0, by omega⟩⟩) (by simp) ?_ ?_
      · rw [thetaDist_inl_inr, thetaDist_inl_inr, thetaArmDist0_inl_zero, thetaArmDist1_inl_zero,
          thetaArmDist0_inr_eq ha0, thetaArmDist1_inr_eq ha0,
          thetaArmDist0_inr, thetaArmDist1_inr, hma]
        dsimp only; omega
      · rw [thetaDist_inr_inr_ne _ (by decide), thetaDist_inr_inr_ne _ (by decide),
          thetaArmDist0_inr_eq ha1, thetaArmDist1_inr_eq ha1,
          thetaArmDist0_inr_eq ha0, thetaArmDist1_inr_eq ha0,
          thetaArmDist0_inr, thetaArmDist1_inr, hma]
        dsimp only; omega
    · have hj := j.2
      refine not_isMetricGenerator_thetaGraph_pair_of_exists ha_pos
        (x := Sum.inr ⟨0, ⟨0, by omega⟩⟩) (y := Sum.inr ⟨1, ⟨0, by omega⟩⟩) (by simp) ?_ ?_
      · rw [thetaDist_inl_inr, thetaDist_inl_inr, thetaArmDist0_inl_zero, thetaArmDist1_inl_zero,
          thetaArmDist0_inr_eq ha0, thetaArmDist1_inr_eq ha0,
          thetaArmDist0_inr_eq ha1, thetaArmDist1_inr_eq ha1, hma]
      · rw [thetaDist_inr_inr_ne _ (by decide), thetaDist_inr_inr_ne _ (by decide),
          thetaArmDist0_inr, thetaArmDist1_inr,
          thetaArmDist0_inr_eq ha0, thetaArmDist1_inr_eq ha0,
          thetaArmDist0_inr_eq ha1, thetaArmDist1_inr_eq ha1, hma]

private lemma not_pair_same_arm {k : ℕ} (hk : 2 ≤ k) {a : Fin 3 → ℕ}
    (ha0 : a 0 = k) (ha1 : a 1 = k) (ha2 : k ≤ a 2)
    (e : Fin 3) (i₁ i₂ : Fin (a e - 1)) :
    ¬ (thetaGraph a).IsMetricGenerator ({Sum.inr ⟨e, i₁⟩, Sum.inr ⟨e, i₂⟩} : Set _) := by
  have ha_pos := theta_arm_pos_of_le hk ha0 ha1 ha2
  have hma := thetaMinArm_eq_k_of_le ha0 ha1 ha2
  have ha0' : a 0 - 1 = k - 1 := by rw [ha0]
  have ha1' : a 1 - 1 = k - 1 := by rw [ha1]
  have ha2' : 1 ≤ a 2 - 1 := by omega
  rcases fin3_cases e with rfl | rfl | rfl
  · have hi1 : i₁.1 < k - 1 := i₁.2.trans_eq ha0'
    have hi2 : i₂.1 < k - 1 := i₂.2.trans_eq ha0'
    refine not_isMetricGenerator_thetaGraph_pair_of_exists ha_pos
      (x := Sum.inr ⟨1, ⟨0, by omega⟩⟩) (y := Sum.inr ⟨2, ⟨0, by omega⟩⟩) (by simp) ?_ ?_ <;>
    · rw [thetaDist_inr_inr_ne _ (by decide), thetaDist_inr_inr_ne _ (by decide),
        thetaArmDist0_inr_eq ha0, thetaArmDist1_inr_eq ha0,
        thetaArmDist0_inr_eq ha1, thetaArmDist1_inr_eq ha1,
        thetaArmDist0_inr, thetaArmDist1_inr, hma]
      dsimp only; omega
  · have hi1 : i₁.1 < k - 1 := i₁.2.trans_eq ha1'
    have hi2 : i₂.1 < k - 1 := i₂.2.trans_eq ha1'
    refine not_isMetricGenerator_thetaGraph_pair_of_exists ha_pos
      (x := Sum.inr ⟨0, ⟨0, by omega⟩⟩) (y := Sum.inr ⟨2, ⟨0, by omega⟩⟩) (by simp) ?_ ?_ <;>
    · rw [thetaDist_inr_inr_ne _ (by decide), thetaDist_inr_inr_ne _ (by decide),
        thetaArmDist0_inr_eq ha1, thetaArmDist1_inr_eq ha1,
        thetaArmDist0_inr_eq ha0, thetaArmDist1_inr_eq ha0,
        thetaArmDist0_inr, thetaArmDist1_inr, hma]
      dsimp only; omega
  · have hi1 := i₁.2
    have hi2 := i₂.2
    refine not_isMetricGenerator_thetaGraph_pair_of_exists ha_pos
      (x := Sum.inr ⟨0, ⟨0, by omega⟩⟩) (y := Sum.inr ⟨1, ⟨0, by omega⟩⟩) (by simp) ?_ ?_ <;>
    · rw [thetaDist_inr_inr_ne _ (by decide), thetaDist_inr_inr_ne _ (by decide),
        thetaArmDist0_inr, thetaArmDist1_inr,
        thetaArmDist0_inr_eq ha0, thetaArmDist1_inr_eq ha0,
        thetaArmDist0_inr_eq ha1, thetaArmDist1_inr_eq ha1, hma]

private lemma not_pair_01_le {k : ℕ} (hk : 2 ≤ k) {a : Fin 3 → ℕ}
    (ha0 : a 0 = k) (ha1 : a 1 = k) (ha2 : k ≤ a 2)
    (i : Fin (a 0 - 1)) (j : Fin (a 1 - 1)) (hij : i.1 ≤ j.1) (hsum : i.1 + j.1 ≤ k - 2) :
    ¬ (thetaGraph a).IsMetricGenerator ({Sum.inr ⟨0, i⟩, Sum.inr ⟨1, j⟩} : Set _) := by
  have ha_pos := theta_arm_pos_of_le hk ha0 ha1 ha2
  have hma := thetaMinArm_eq_k_of_le ha0 ha1 ha2
  have ha0' : a 0 - 1 = k - 1 := by rw [ha0]
  have ha1' : a 1 - 1 = k - 1 := by rw [ha1]
  have hi : i.1 < k - 1 := i.2.trans_eq ha0'
  have hj : j.1 < k - 1 := j.2.trans_eq ha1'
  have hd0_0 : ∀ t : Fin (a 0 - 1), thetaArmDist0 a (Sum.inr ⟨0, t⟩) = t.1 + 1 := fun t ↦ by
    have ht : t.1 < k - 1 := t.2.trans_eq ha0'
    rw [thetaArmDist0_inr_eq ha0, hma]; omega
  have hd1_0 : ∀ t : Fin (a 0 - 1), thetaArmDist1 a (Sum.inr ⟨0, t⟩) = k - (t.1 + 1) := fun t ↦ by
    have ht : t.1 < k - 1 := t.2.trans_eq ha0'
    rw [thetaArmDist1_inr_eq ha0, hma]; omega
  have hd0_1 : ∀ t : Fin (a 1 - 1), thetaArmDist0 a (Sum.inr ⟨1, t⟩) = t.1 + 1 := fun t ↦ by
    have ht : t.1 < k - 1 := t.2.trans_eq ha1'
    rw [thetaArmDist0_inr_eq ha1, hma]; omega
  have hd1_1 : ∀ t : Fin (a 1 - 1), thetaArmDist1 a (Sum.inr ⟨1, t⟩) = k - (t.1 + 1) := fun t ↦ by
    have ht : t.1 < k - 1 := t.2.trans_eq ha1'
    rw [thetaArmDist1_inr_eq ha1, hma]; omega
  by_cases heq : i.1 = j.1
  · by_cases hmid : 2 * i.1 + 2 = k
    · refine not_isMetricGenerator_thetaGraph_pair_of_exists ha_pos
        (x := Sum.inl 0) (y := Sum.inl 1) (by simp) ?_ ?_
      · rw [thetaDist_inr_inl, thetaDist_inr_inl]
        simp only [hd0_0, hd1_0, thetaArmDist0_inl_zero, thetaArmDist1_inl_zero,
          thetaArmDist0_inl_one, thetaArmDist1_inl_one, hma]
        omega
      · rw [thetaDist_inr_inl, thetaDist_inr_inl]
        simp only [hd0_1, hd1_1, thetaArmDist0_inl_zero, thetaArmDist1_inl_zero,
          thetaArmDist0_inl_one, thetaArmDist1_inl_one, hma]
        omega
    · refine not_isMetricGenerator_thetaGraph_pair_of_exists ha_pos
        (x := Sum.inl 1) (y := Sum.inr ⟨2, ⟨k - 3 - 2 * i.1, by omega⟩⟩) (by simp) ?_ ?_
      · rw [thetaDist_inr_inl, thetaDist_inr_inr_ne _ (by decide)]
        simp only [hd0_0, hd1_0, thetaArmDist0_inl_one, thetaArmDist1_inl_one,
          thetaArmDist0_inr, thetaArmDist1_inr, hma]
        omega
      · rw [thetaDist_inr_inl, thetaDist_inr_inr_ne _ (by decide)]
        simp only [hd0_1, hd1_1, thetaArmDist0_inl_one, thetaArmDist1_inl_one,
          thetaArmDist0_inr, thetaArmDist1_inr, hma]
        omega
  · by_cases hbound : i.1 + j.1 = k - 2
    · refine not_isMetricGenerator_thetaGraph_pair_of_exists ha_pos
        (x := Sum.inl 0) (y := Sum.inr ⟨0, ⟨2 * i.1 + 1, by omega⟩⟩) (by simp) ?_ ?_
      · rw [thetaDist_inr_inl, thetaDist_inr_inr_same]
        simp only [hd0_0, hd1_0, thetaArmDist0_inl_zero, thetaArmDist1_inl_zero, hma, nat_dist_eq]
        omega
      · rw [thetaDist_inr_inl, thetaDist_inr_inr_ne _ (by decide)]
        simp only [hd0_1, hd1_1, hd0_0, hd1_0, thetaArmDist0_inl_zero, thetaArmDist1_inl_zero, hma]
        omega
    · let x₁' : Fin 2 ⊕ Σ e : Fin 3, Fin (a e - 1) :=
        Sum.inr ⟨0, ⟨k - 1 - (j.1 - i.1), by omega⟩⟩
      let y₁' : Fin 2 ⊕ Σ e : Fin 3, Fin (a e - 1) :=
        Sum.inr ⟨2, ⟨k - 3 - i.1 - j.1, by omega⟩⟩
      have hy0 : thetaArmDist0 a y₁' = k - 2 - i.1 - j.1 := by
        dsimp only [y₁']; rw [thetaArmDist0_inr, hma]; dsimp only; omega
      have hy1_ge : i.1 + j.1 + 2 ≤ thetaArmDist1 a y₁' := by
        dsimp only [y₁']; rw [thetaArmDist1_inr, hma]; dsimp only; omega
      dsimp only [y₁'] at hy0 hy1_ge
      refine not_isMetricGenerator_thetaGraph_pair_of_exists ha_pos
        (x := x₁') (y := y₁') (by simp [x₁', y₁']) ?_ ?_
      · have hL : thetaDist a (Sum.inr ⟨0, i⟩) x₁' = k - 1 - j.1 := by
          dsimp only [x₁']; rw [thetaDist_inr_inr_same]
          simp only [hd0_0, hd1_0, nat_dist_eq]; omega
        have hR : thetaDist a (Sum.inr ⟨0, i⟩) y₁' = k - 1 - j.1 := by
          dsimp only [y₁']; rw [thetaDist_inr_inr_ne _ (by decide), hy0]
          simp only [hd0_0, hd1_0]; omega
        exact hL.trans hR.symm
      · have hL : thetaDist a (Sum.inr ⟨1, j⟩) x₁' = k - 1 - i.1 := by
          dsimp only [x₁']; rw [thetaDist_inr_inr_ne _ (by decide)]
          simp only [hd0_1, hd1_1, hd0_0, hd1_0]; omega
        have hR : thetaDist a (Sum.inr ⟨1, j⟩) y₁' = k - 1 - i.1 := by
          dsimp only [y₁']; rw [thetaDist_inr_inr_ne _ (by decide), hy0]
          simp only [hd0_1, hd1_1]; omega
        exact hL.trans hR.symm

private lemma not_pair_01_general {k : ℕ} (hk : 2 ≤ k) {a : Fin 3 → ℕ}
    (ha0 : a 0 = k) (ha1 : a 1 = k) (ha2 : k ≤ a 2)
    (i : Fin (a 0 - 1)) (j : Fin (a 1 - 1)) :
    ¬ (thetaGraph a).IsMetricGenerator ({Sum.inr ⟨0, i⟩, Sum.inr ⟨1, j⟩} : Set _) := by
  have ha0' : a 0 - 1 = k - 1 := by rw [ha0]
  have ha1' : a 1 - 1 = k - 1 := by rw [ha1]
  have hi : i.1 < k - 1 := i.2.trans_eq ha0'
  have hj : j.1 < k - 1 := j.2.trans_eq ha1'
  have horient : ∀ {b : Fin 3 → ℕ} (hb0 : b 0 = k) (hb1 : b 1 = k) (hb2 : k ≤ b 2)
      (i' : Fin (b 0 - 1)) (j' : Fin (b 1 - 1)), i'.1 + j'.1 ≤ k - 2 →
      ¬ (thetaGraph b).IsMetricGenerator ({Sum.inr ⟨0, i'⟩, Sum.inr ⟨1, j'⟩} : Set _) := by
    intro b hb0 hb1 hb2 i' j' hsum
    by_cases hij : i'.1 ≤ j'.1
    · exact not_pair_01_le hk hb0 hb1 hb2 i' j' hij hsum
    · rw [Set.pair_comm]
      refine not_pair_of_perm (Equiv.swap (0 : Fin 3) 1) j' i' 0 1 (by decide) (by decide) ?_
      have hb0' : (b ∘ Equiv.swap (0 : Fin 3) 1) 0 = k := by simp [hb1]
      have hb1' : (b ∘ Equiv.swap (0 : Fin 3) 1) 1 = k := by simp [hb0]
      have hb2' : k ≤ (b ∘ Equiv.swap (0 : Fin 3) 1) 2 := by
        rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
        exact hb2
      refine not_pair_01_le hk hb0' hb1' hb2' _ _ (by simp; omega) (by simp; omega)
  by_cases hsum : i.1 + j.1 ≤ k - 2
  · exact horient ha0 ha1 ha2 i j hsum
  · refine not_pair_of_iso_at (thetaGraphFlip a) ?_
    simp only [thetaGraphFlip_inr]
    refine horient ha0 ha1 ha2 (Fin.rev i) (Fin.rev j) ?_
    simp only [Fin.val_rev, ha0', ha1']; omega

private lemma thetaArmDist0_eq_succ {k : ℕ} {a : Fin 3 → ℕ} {e : Fin 3}
    (hma : thetaMinArm a = k) (ha_hi : a e ≤ k + 2) (t : Fin (a e - 1)) :
    thetaArmDist0 a (Sum.inr ⟨e, t⟩) = t.1 + 1 := by
  have ht := t.2
  rw [thetaArmDist0_inr, hma]; omega

private lemma thetaArmDist1_eq_sub {k n : ℕ} {a : Fin 3 → ℕ} {e : Fin 3}
    (hma : thetaMinArm a = k) (ha_hi : a e ≤ k + 2) (ha : a e = n) (t : Fin (a e - 1)) :
    thetaArmDist1 a (Sum.inr ⟨e, t⟩) = n - (t.1 + 1) := by
  have ht := t.2
  rw [thetaArmDist1_inr, hma]; omega

private lemma not_pair_02_eq_aux {k : ℕ} {a : Fin 3 → ℕ}
    (ha0 : a 0 = k) (ha1 : a 1 = k) (ha2 : a 2 = k + 2)
    (ha_pos : ∀ e, 1 ≤ a e) (hma : thetaMinArm a = k)
    (ha0' : a 0 - 1 = k - 1) (ha1' : a 1 - 1 = k - 1) (ha2' : a 2 - 1 = k + 1)
    (h0b : a 0 ≤ k + 2) (h1b : a 1 ≤ k + 2) (h2b : a 2 ≤ k + 2)
    (i : Fin (a 0 - 1)) (j : Fin (a 2 - 1))
    (hsum : i.1 + j.1 ≤ k - 1) (heq : j.1 = i.1 + 1) :
    ¬ (thetaGraph a).IsMetricGenerator ({Sum.inr ⟨0, i⟩, Sum.inr ⟨2, j⟩} : Set _) := by
  have hi : i.1 < k - 1 := i.2.trans_eq ha0'
  have hj : j.1 < k + 1 := j.2.trans_eq ha2'
  by_cases hmid : 2 * i.1 + 2 = k
  · refine not_isMetricGenerator_thetaGraph_pair_of_exists ha_pos
      (x := Sum.inl 0) (y := Sum.inl 1) (by simp) ?_ ?_
    · rw [thetaDist_inr_inl, thetaDist_inr_inl,
        thetaArmDist0_eq_succ hma h0b, thetaArmDist1_eq_sub hma h0b ha0,
        thetaArmDist0_inl_zero, thetaArmDist1_inl_zero,
        thetaArmDist0_inl_one, thetaArmDist1_inl_one, hma]
      omega
    · rw [thetaDist_inr_inl, thetaDist_inr_inl,
        thetaArmDist0_eq_succ hma h2b, thetaArmDist1_eq_sub hma h2b ha2,
        thetaArmDist0_inl_zero, thetaArmDist1_inl_zero,
        thetaArmDist0_inl_one, thetaArmDist1_inl_one, hma]
      omega
  · obtain ⟨y', hy'⟩ : ∃ y' : Fin (a 1 - 1), y'.1 = k - 3 - 2 * i.1 :=
      ⟨⟨k - 3 - 2 * i.1, by omega⟩, rfl⟩
    refine not_isMetricGenerator_thetaGraph_pair_of_exists ha_pos
      (x := Sum.inl 1) (y := Sum.inr ⟨1, y'⟩) (by simp) ?_ ?_
    · rw [thetaDist_inr_inl, thetaDist_inr_inr_ne _ (by decide),
        thetaArmDist0_eq_succ hma h0b, thetaArmDist1_eq_sub hma h0b ha0,
        thetaArmDist0_eq_succ hma h1b, thetaArmDist1_eq_sub hma h1b ha1,
        thetaArmDist0_inl_one, thetaArmDist1_inl_one, hma, hy']
      omega
    · rw [thetaDist_inr_inl, thetaDist_inr_inr_ne _ (by decide),
        thetaArmDist0_eq_succ hma h2b, thetaArmDist1_eq_sub hma h2b ha2,
        thetaArmDist0_eq_succ hma h1b, thetaArmDist1_eq_sub hma h1b ha1,
        thetaArmDist0_inl_one, thetaArmDist1_inl_one, hma, hy']
      omega

private lemma not_pair_02_lt_aux {k : ℕ} {a : Fin 3 → ℕ}
    (ha0 : a 0 = k) (ha1 : a 1 = k) (ha2 : a 2 = k + 2)
    (ha_pos : ∀ e, 1 ≤ a e) (hma : thetaMinArm a = k)
    (ha0' : a 0 - 1 = k - 1) (ha1' : a 1 - 1 = k - 1) (ha2' : a 2 - 1 = k + 1)
    (h0b : a 0 ≤ k + 2) (h1b : a 1 ≤ k + 2) (h2b : a 2 ≤ k + 2)
    (i : Fin (a 0 - 1)) (j : Fin (a 2 - 1))
    (hsum : i.1 + j.1 ≤ k - 1) (hlt : j.1 < i.1 + 1) :
    ¬ (thetaGraph a).IsMetricGenerator ({Sum.inr ⟨0, i⟩, Sum.inr ⟨2, j⟩} : Set _) := by
  have hi : i.1 < k - 1 := i.2.trans_eq ha0'
  have hj : j.1 < k + 1 := j.2.trans_eq ha2'
  by_cases hbound : i.1 + j.1 = k - 1
  · obtain ⟨i', hi'⟩ : ∃ i' : Fin (a 0 - 1), i'.1 = 2 * i.1 + 1 - k :=
      ⟨⟨2 * i.1 + 1 - k, by omega⟩, rfl⟩
    refine not_isMetricGenerator_thetaGraph_pair_of_exists ha_pos
      (x := Sum.inl 1) (y := Sum.inr ⟨0, i'⟩) (by simp) ?_ ?_
    · rw [thetaDist_inr_inl, thetaDist_inr_inr_same,
        thetaArmDist0_eq_succ hma h0b, thetaArmDist1_eq_sub hma h0b ha0,
        thetaArmDist0_eq_succ hma h0b, thetaArmDist1_eq_sub hma h0b ha0,
        thetaArmDist0_inl_one, thetaArmDist1_inl_one, hma, nat_dist_eq, hi']
      omega
    · rw [thetaDist_inr_inl, thetaDist_inr_inr_ne _ (by decide),
        thetaArmDist0_eq_succ hma h2b, thetaArmDist1_eq_sub hma h2b ha2,
        thetaArmDist0_eq_succ hma h0b, thetaArmDist1_eq_sub hma h0b ha0,
        thetaArmDist0_inl_one, thetaArmDist1_inl_one, hma, hi']
      omega
  · obtain ⟨i₁', hi₁'⟩ : ∃ i₁' : Fin (a 1 - 1), i₁'.1 = k - 2 - i.1 - j.1 :=
      ⟨⟨k - 2 - i.1 - j.1, by omega⟩, rfl⟩
    obtain ⟨i₂', hi₂'⟩ : ∃ i₂' : Fin (a 2 - 1), i₂'.1 = k - i.1 + j.1 :=
      ⟨⟨k - i.1 + j.1, by omega⟩, rfl⟩
    refine not_isMetricGenerator_thetaGraph_pair_of_exists ha_pos
      (x := Sum.inr ⟨1, i₁'⟩) (y := Sum.inr ⟨2, i₂'⟩) (by simp) ?_ ?_
    · have hL : thetaDist a (Sum.inr ⟨0, i⟩) (Sum.inr ⟨1, i₁'⟩) = k - j.1 := by
        rw [thetaDist_inr_inr_ne _ (by decide),
          thetaArmDist0_eq_succ hma h0b, thetaArmDist1_eq_sub hma h0b ha0,
          thetaArmDist0_eq_succ hma h1b, thetaArmDist1_eq_sub hma h1b ha1, hi₁']
        clear ha_pos hma ha0 ha1 ha2 ha0' ha1' ha2' h0b h1b h2b i₁' i₂' hi₁' hi₂'
        omega
      have hR : thetaDist a (Sum.inr ⟨0, i⟩) (Sum.inr ⟨2, i₂'⟩) = k - j.1 := by
        rw [thetaDist_inr_inr_ne _ (by decide),
          thetaArmDist0_eq_succ hma h0b, thetaArmDist1_eq_sub hma h0b ha0,
          thetaArmDist0_eq_succ hma h2b, thetaArmDist1_eq_sub hma h2b ha2, hi₂']
        clear ha_pos hma ha0 ha1 ha2 ha0' ha1' ha2' h0b h1b h2b i₁' i₂' hi₁' hi₂' hL
        omega
      exact hL.trans hR.symm
    · have hL : thetaDist a (Sum.inr ⟨2, j⟩) (Sum.inr ⟨1, i₁'⟩) = k - i.1 := by
        rw [thetaDist_inr_inr_ne _ (by decide),
          thetaArmDist0_eq_succ hma h2b, thetaArmDist1_eq_sub hma h2b ha2,
          thetaArmDist0_eq_succ hma h1b, thetaArmDist1_eq_sub hma h1b ha1, hi₁']
        clear ha_pos hma ha0 ha1 ha2 ha0' ha1' ha2' h0b h1b h2b i₁' i₂' hi₁' hi₂'
        omega
      have hR : thetaDist a (Sum.inr ⟨2, j⟩) (Sum.inr ⟨2, i₂'⟩) = k - i.1 := by
        rw [thetaDist_inr_inr_same,
          thetaArmDist0_eq_succ hma h2b, thetaArmDist1_eq_sub hma h2b ha2,
          thetaArmDist0_eq_succ hma h2b, thetaArmDist1_eq_sub hma h2b ha2,
          nat_dist_eq, hi₂']
        clear ha_pos hma ha0 ha1 ha2 ha0' ha1' ha2' h0b h1b h2b i₁' i₂' hi₁' hi₂' hL
        omega
      exact hL.trans hR.symm

private lemma not_pair_02_gt_aux {k : ℕ} {a : Fin 3 → ℕ}
    (ha0 : a 0 = k) (ha1 : a 1 = k) (ha2 : a 2 = k + 2)
    (ha_pos : ∀ e, 1 ≤ a e) (hma : thetaMinArm a = k)
    (ha0' : a 0 - 1 = k - 1) (ha1' : a 1 - 1 = k - 1) (ha2' : a 2 - 1 = k + 1)
    (h0b : a 0 ≤ k + 2) (h1b : a 1 ≤ k + 2) (h2b : a 2 ≤ k + 2)
    (i : Fin (a 0 - 1)) (j : Fin (a 2 - 1))
    (hsum : i.1 + j.1 ≤ k - 1) (hgt : i.1 + 1 < j.1) :
    ¬ (thetaGraph a).IsMetricGenerator ({Sum.inr ⟨0, i⟩, Sum.inr ⟨2, j⟩} : Set _) := by
  have hi : i.1 < k - 1 := i.2.trans_eq ha0'
  have hj : j.1 < k + 1 := j.2.trans_eq ha2'
  by_cases hbound : i.1 + j.1 = k - 1
  · obtain ⟨i', hi'⟩ : ∃ i' : Fin (a 0 - 1), i'.1 = 2 * i.1 + 1 :=
      ⟨⟨2 * i.1 + 1, by omega⟩, rfl⟩
    refine not_isMetricGenerator_thetaGraph_pair_of_exists ha_pos
      (x := Sum.inl 0) (y := Sum.inr ⟨0, i'⟩) (by simp) ?_ ?_
    · have hL : thetaDist a (Sum.inr ⟨0, i⟩) (Sum.inl 0) = i.1 + 1 := by
        rw [thetaDist_inr_inl, thetaArmDist0_eq_succ hma h0b, thetaArmDist1_eq_sub hma h0b ha0,
          thetaArmDist0_inl_zero, thetaArmDist1_inl_zero, hma]
        omega
      have hR : thetaDist a (Sum.inr ⟨0, i⟩) (Sum.inr ⟨0, i'⟩) = i.1 + 1 := by
        rw [thetaDist_inr_inr_same, thetaArmDist0_eq_succ hma h0b, thetaArmDist1_eq_sub hma h0b ha0,
          thetaArmDist0_eq_succ hma h0b, thetaArmDist1_eq_sub hma h0b ha0, nat_dist_eq, hi']
        clear ha_pos hma ha0 ha1 ha2 ha0' ha1' ha2' h0b h1b h2b i' hi' hL
        omega
      exact hL.trans hR.symm
    · have hL : thetaDist a (Sum.inr ⟨2, j⟩) (Sum.inl 0) = j.1 + 1 := by
        rw [thetaDist_inr_inl, thetaArmDist0_eq_succ hma h2b, thetaArmDist1_eq_sub hma h2b ha2,
          thetaArmDist0_inl_zero, thetaArmDist1_inl_zero, hma]
        omega
      have hR : thetaDist a (Sum.inr ⟨2, j⟩) (Sum.inr ⟨0, i'⟩) = j.1 + 1 := by
        rw [thetaDist_inr_inr_ne _ (by decide),
          thetaArmDist0_eq_succ hma h2b, thetaArmDist1_eq_sub hma h2b ha2,
          thetaArmDist0_eq_succ hma h0b, thetaArmDist1_eq_sub hma h0b ha0, hi']
        clear ha_pos hma ha0 ha1 ha2 ha0' ha1' ha2' h0b h1b h2b i' hi' hL
        omega
      exact hL.trans hR.symm
  · obtain ⟨i₀', hi₀'⟩ : ∃ i₀' : Fin (a 0 - 1), i₀'.1 = k - (j.1 - i.1) :=
      ⟨⟨k - (j.1 - i.1), by omega⟩, rfl⟩
    obtain ⟨i₁', hi₁'⟩ : ∃ i₁' : Fin (a 1 - 1), i₁'.1 = k - 2 - i.1 - j.1 :=
      ⟨⟨k - 2 - i.1 - j.1, by omega⟩, rfl⟩
    refine not_isMetricGenerator_thetaGraph_pair_of_exists ha_pos
      (x := Sum.inr ⟨0, i₀'⟩) (y := Sum.inr ⟨1, i₁'⟩) (by simp) ?_ ?_
    · have hL : thetaDist a (Sum.inr ⟨0, i⟩) (Sum.inr ⟨0, i₀'⟩) = k - j.1 := by
        rw [thetaDist_inr_inr_same, thetaArmDist0_eq_succ hma h0b, thetaArmDist1_eq_sub hma h0b ha0,
          thetaArmDist0_eq_succ hma h0b, thetaArmDist1_eq_sub hma h0b ha0, nat_dist_eq, hi₀']
        clear ha_pos hma ha0 ha1 ha2 ha0' ha1' ha2' h0b h1b h2b i₀' i₁' hi₀' hi₁'
        omega
      have hR : thetaDist a (Sum.inr ⟨0, i⟩) (Sum.inr ⟨1, i₁'⟩) = k - j.1 := by
        rw [thetaDist_inr_inr_ne _ (by decide),
          thetaArmDist0_eq_succ hma h0b, thetaArmDist1_eq_sub hma h0b ha0,
          thetaArmDist0_eq_succ hma h1b, thetaArmDist1_eq_sub hma h1b ha1, hi₁']
        clear ha_pos hma ha0 ha1 ha2 ha0' ha1' ha2' h0b h1b h2b i₀' i₁' hi₀' hi₁' hL
        omega
      exact hL.trans hR.symm
    · have hL : thetaDist a (Sum.inr ⟨2, j⟩) (Sum.inr ⟨0, i₀'⟩) = k - i.1 := by
        rw [thetaDist_inr_inr_ne _ (by decide),
          thetaArmDist0_eq_succ hma h2b, thetaArmDist1_eq_sub hma h2b ha2,
          thetaArmDist0_eq_succ hma h0b, thetaArmDist1_eq_sub hma h0b ha0, hi₀']
        clear ha_pos hma ha0 ha1 ha2 ha0' ha1' ha2' h0b h1b h2b i₀' i₁' hi₀' hi₁'
        omega
      have hR : thetaDist a (Sum.inr ⟨2, j⟩) (Sum.inr ⟨1, i₁'⟩) = k - i.1 := by
        rw [thetaDist_inr_inr_ne _ (by decide),
          thetaArmDist0_eq_succ hma h2b, thetaArmDist1_eq_sub hma h2b ha2,
          thetaArmDist0_eq_succ hma h1b, thetaArmDist1_eq_sub hma h1b ha1, hi₁']
        clear ha_pos hma ha0 ha1 ha2 ha0' ha1' ha2' h0b h1b h2b i₀' i₁' hi₀' hi₁' hL
        omega
      exact hL.trans hR.symm

private lemma not_pair_02_le_aux {k : ℕ} (hk : 2 ≤ k) {a : Fin 3 → ℕ}
    (ha0 : a 0 = k) (ha1 : a 1 = k) (ha2 : a 2 = k + 2)
    (i : Fin (a 0 - 1)) (j : Fin (a 2 - 1)) (hsum : i.1 + j.1 ≤ k - 1) :
    ¬ (thetaGraph a).IsMetricGenerator ({Sum.inr ⟨0, i⟩, Sum.inr ⟨2, j⟩} : Set _) := by
  have ha2_ge : k ≤ a 2 := by omega
  have ha_pos := theta_arm_pos_of_le hk ha0 ha1 ha2_ge
  have hma := thetaMinArm_eq_k_of_le ha0 ha1 ha2_ge
  have ha0' : a 0 - 1 = k - 1 := by rw [ha0]
  have ha1' : a 1 - 1 = k - 1 := by rw [ha1]
  have ha2' : a 2 - 1 = k + 1 := by rw [ha2]; omega
  have h0b : a 0 ≤ k + 2 := by omega
  have h1b : a 1 ≤ k + 2 := by omega
  have h2b : a 2 ≤ k + 2 := by omega
  by_cases heq : j.1 = i.1 + 1
  · exact not_pair_02_eq_aux ha0 ha1 ha2 ha_pos hma ha0' ha1' ha2' h0b h1b h2b i j hsum heq
  · by_cases hlt : j.1 < i.1 + 1
    · exact not_pair_02_lt_aux ha0 ha1 ha2 ha_pos hma ha0' ha1' ha2' h0b h1b h2b i j hsum hlt
    · exact not_pair_02_gt_aux ha0 ha1 ha2 ha_pos hma ha0' ha1' ha2' h0b h1b h2b i j hsum (by omega)

private lemma not_pair_02_general {k : ℕ} (hk : 2 ≤ k) {a : Fin 3 → ℕ}
    (ha0 : a 0 = k) (ha1 : a 1 = k) (ha2 : a 2 = k + 2)
    (i : Fin (a 0 - 1)) (j : Fin (a 2 - 1)) :
    ¬ (thetaGraph a).IsMetricGenerator ({Sum.inr ⟨0, i⟩, Sum.inr ⟨2, j⟩} : Set _) := by
  have ha0' : a 0 - 1 = k - 1 := by rw [ha0]
  have ha2' : a 2 - 1 = k + 1 := by rw [ha2]; omega
  have hi : i.1 < k - 1 := i.2.trans_eq ha0'
  have hj : j.1 < k + 1 := j.2.trans_eq ha2'
  by_cases hsum : i.1 + j.1 ≤ k - 1
  · exact not_pair_02_le_aux hk ha0 ha1 ha2 i j hsum
  · refine not_pair_of_iso_at (thetaGraphFlip a) ?_
    simp only [thetaGraphFlip_inr]
    refine not_pair_02_le_aux hk ha0 ha1 ha2 (Fin.rev i) (Fin.rev j) ?_
    simp only [Fin.val_rev, ha0', ha2']; omega

private lemma not_pair_thetaGraph_kkk_aux {k : ℕ} (hk : 2 ≤ k) {a : Fin 3 → ℕ}
    (ha0 : a 0 = k) (ha1 : a 1 = k) (ha2 : a 2 = k)
    (u v : Fin 2 ⊕ Σ e : Fin 3, Fin (a e - 1)) :
    ¬ (thetaGraph a).IsMetricGenerator ({u, v} : Set _) := by
  rcases u with b₁ | ⟨e₁, i₁⟩
  · rcases (by simp only [Fin.ext_iff]; omega : b₁ = 0 ∨ b₁ = 1) with rfl | rfl
    · exact not_pair_of_inl_zero hk ha0 ha1 (le_of_eq ha2.symm) v
    · refine not_pair_of_iso_at (thetaGraphFlip a) ?_
      simpa using not_pair_of_inl_zero hk ha0 ha1 (le_of_eq ha2.symm) (thetaGraphFlip a v)
  · rcases v with b₂ | ⟨e₂, i₂⟩
    · rw [Set.pair_comm]
      rcases (by simp only [Fin.ext_iff]; omega : b₂ = 0 ∨ b₂ = 1) with rfl | rfl
      · exact not_pair_of_inl_zero hk ha0 ha1 (le_of_eq ha2.symm) _
      · refine not_pair_of_iso_at (thetaGraphFlip a) ?_
        simpa using not_pair_of_inl_zero hk ha0 ha1 (le_of_eq ha2.symm) _
    · rcases fin3_cases e₁ with rfl | rfl | rfl <;>
        rcases fin3_cases e₂ with rfl | rfl | rfl
      · exact not_pair_same_arm hk ha0 ha1 (le_of_eq ha2.symm) 0 i₁ i₂
      · exact not_pair_01_general hk ha0 ha1 (le_of_eq ha2.symm) i₁ i₂
      · refine not_pair_of_perm (Equiv.swap (1 : Fin 3) 2) i₁ i₂ 0 1 (by decide) (by decide) ?_
        exact not_pair_01_general hk
          (by
            rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
            exact ha0)
          (by rw [Function.comp_apply, Equiv.swap_apply_left]; exact ha2)
          (by rw [Function.comp_apply, Equiv.swap_apply_right]; exact le_of_eq ha1.symm) _ _
      · rw [Set.pair_comm]
        exact not_pair_01_general hk ha0 ha1 (le_of_eq ha2.symm) i₂ i₁
      · exact not_pair_same_arm hk ha0 ha1 (le_of_eq ha2.symm) 1 i₁ i₂
      · rw [Set.pair_comm]
        refine not_pair_of_perm (Equiv.swap (0 : Fin 3) 2) i₂ i₁ 0 1 (by decide) (by decide) ?_
        exact not_pair_01_general hk
          (by rw [Function.comp_apply, Equiv.swap_apply_left]; exact ha2)
          (by
            rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
            exact ha1)
          (by rw [Function.comp_apply, Equiv.swap_apply_right]; exact le_of_eq ha0.symm) _ _
      · rw [Set.pair_comm]
        refine not_pair_of_perm (Equiv.swap (1 : Fin 3) 2) i₂ i₁ 0 1 (by decide) (by decide) ?_
        exact not_pair_01_general hk
          (by
            rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
            exact ha0)
          (by rw [Function.comp_apply, Equiv.swap_apply_left]; exact ha2)
          (by rw [Function.comp_apply, Equiv.swap_apply_right]; exact le_of_eq ha1.symm) _ _
      · refine not_pair_of_perm (Equiv.swap (0 : Fin 3) 2) i₁ i₂ 0 1 (by decide) (by decide) ?_
        exact not_pair_01_general hk
          (by rw [Function.comp_apply, Equiv.swap_apply_left]; exact ha2)
          (by
            rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
            exact ha1)
          (by rw [Function.comp_apply, Equiv.swap_apply_right]; exact le_of_eq ha0.symm) _ _
      · exact not_pair_same_arm hk ha0 ha1 (le_of_eq ha2.symm) 2 i₁ i₂

private lemma not_pair_thetaGraph_kk_k2_aux {k : ℕ} (hk : 2 ≤ k) {a : Fin 3 → ℕ}
    (ha0 : a 0 = k) (ha1 : a 1 = k) (ha2 : a 2 = k + 2)
    (u v : Fin 2 ⊕ Σ e : Fin 3, Fin (a e - 1)) :
    ¬ (thetaGraph a).IsMetricGenerator ({u, v} : Set _) := by
  rcases u with b₁ | ⟨e₁, i₁⟩
  · rcases (by simp only [Fin.ext_iff]; omega : b₁ = 0 ∨ b₁ = 1) with rfl | rfl
    · exact not_pair_of_inl_zero hk ha0 ha1 (by omega) v
    · refine not_pair_of_iso_at (thetaGraphFlip a) ?_
      simpa using not_pair_of_inl_zero hk ha0 ha1 (by omega) (thetaGraphFlip a v)
  · rcases v with b₂ | ⟨e₂, i₂⟩
    · rw [Set.pair_comm]
      rcases (by simp only [Fin.ext_iff]; omega : b₂ = 0 ∨ b₂ = 1) with rfl | rfl
      · exact not_pair_of_inl_zero hk ha0 ha1 (by omega) _
      · refine not_pair_of_iso_at (thetaGraphFlip a) ?_
        simpa using not_pair_of_inl_zero hk ha0 ha1 (by omega) _
    · rcases fin3_cases e₁ with rfl | rfl | rfl <;>
        rcases fin3_cases e₂ with rfl | rfl | rfl
      · exact not_pair_same_arm hk ha0 ha1 (by omega) 0 i₁ i₂
      · exact not_pair_01_general hk ha0 ha1 (by omega) i₁ i₂
      · exact not_pair_02_general hk ha0 ha1 ha2 i₁ i₂
      · rw [Set.pair_comm]
        exact not_pair_01_general hk ha0 ha1 (by omega) i₂ i₁
      · exact not_pair_same_arm hk ha0 ha1 (by omega) 1 i₁ i₂
      · refine not_pair_of_perm (Equiv.swap (0 : Fin 3) 1) i₁ i₂ 0 2 (by decide) (by decide) ?_
        exact not_pair_02_general hk
          (by rw [Function.comp_apply, Equiv.swap_apply_left]; exact ha1)
          (by rw [Function.comp_apply, Equiv.swap_apply_right]; exact ha0)
          (by
            rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
            exact ha2)
          _ _
      · rw [Set.pair_comm]
        exact not_pair_02_general hk ha0 ha1 ha2 i₂ i₁
      · rw [Set.pair_comm]
        refine not_pair_of_perm (Equiv.swap (0 : Fin 3) 1) i₂ i₁ 0 2 (by decide) (by decide) ?_
        exact not_pair_02_general hk
          (by rw [Function.comp_apply, Equiv.swap_apply_left]; exact ha1)
          (by rw [Function.comp_apply, Equiv.swap_apply_right]; exact ha0)
          (by
            rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
            exact ha2)
          _ _
      · exact not_pair_same_arm hk ha0 ha1 (by omega) 2 i₁ i₂

/-- Every equidistant 3-arm theta graph $\Theta_{k, k, k}$ (`k ≥ 2`) has metric dimension at
least `3`. -/
theorem three_le_metricDim_thetaGraph_kkk {k : ℕ} (hk : 2 ≤ k) :
    3 ≤ (thetaGraph ![k, k, k]).metricDim := by
  refine three_le_metricDim_of_not_isMetricGenerator_pair ?_
    (not_pair_thetaGraph_kkk_aux hk rfl rfl rfl)
  exact two_le_metricDim_thetaGraph
    (fun e ↦ by rcases fin3_cases e with rfl | rfl | rfl <;> simp <;> omega)
    (fun e₁ e₂ _ ↦ by
      rcases fin3_cases e₁ with rfl | rfl | rfl <;>
        rcases fin3_cases e₂ with rfl | rfl | rfl <;> simp <;> omega)

/-- Every 3-arm theta graph $\Theta_{k, k, k+2}$ (`k ≥ 2`) has metric dimension at least `3`. -/
theorem three_le_metricDim_thetaGraph_kk_k2 {k : ℕ} (hk : 2 ≤ k) :
    3 ≤ (thetaGraph ![k, k, k + 2]).metricDim := by
  refine three_le_metricDim_of_not_isMetricGenerator_pair ?_
    (not_pair_thetaGraph_kk_k2_aux hk rfl rfl rfl)
  exact two_le_metricDim_thetaGraph
    (fun e ↦ by rcases fin3_cases e with rfl | rfl | rfl <;> simp <;> omega)
    (fun e₁ e₂ _ ↦ by
      rcases fin3_cases e₁ with rfl | rfl | rfl <;>
        rcases fin3_cases e₂ with rfl | rfl | rfl <;> simp <;> omega)

/-- Every 3-arm theta graph $\Theta_{k, k+2, k}$ (`k ≥ 2`) has metric dimension at least `3`. -/
theorem three_le_metricDim_thetaGraph_k_k2_k {k : ℕ} (hk : 2 ≤ k) :
    3 ≤ (thetaGraph ![k, k + 2, k]).metricDim := by
  have hcomp : ![k, k + 2, k] ∘ Equiv.swap (1 : Fin 3) 2 = ![k, k, k + 2] := by
    funext e
    rcases fin3_cases e with rfl | rfl | rfl <;> rfl
  have hiso : thetaGraph ![k, k + 2, k] ≃g thetaGraph ![k, k, k + 2] :=
    (thetaGraphPerm ![k, k + 2, k] (Equiv.swap 1 2)).trans (thetaGraphCongr hcomp)
  rw [hiso.metricDim_eq]
  exact three_le_metricDim_thetaGraph_kk_k2 hk

/-- Lower bound `3 ≤ β(C_{p, q, r})` for Theorem 5 Part 2 (`1 ≤ r`, `p = q = r + 2`). -/
theorem three_le_metricDim_bicyclicTypeIII_of_eq_of_sub_two {p q r : ℕ}
    (hr : 1 ≤ r) (hpq : p = q) (hqr : q = r + 2) :
    3 ≤ (bicyclicTypeIII p q r).metricDim := by
  have hcomp : ![p + 1, q - 1, r + 1] ∘ Equiv.swap (0 : Fin 3) 2 =
      ![r + 1, r + 1, (r + 1) + 2] := by
    funext e
    rcases fin3_cases e with rfl | rfl | rfl <;>
      simp [Equiv.swap_apply_def] <;> omega
  have hiso : bicyclicTypeIII p q r ≃g thetaGraph ![r + 1, r + 1, (r + 1) + 2] :=
    (bicyclicTypeIIIIsoThetaGraph p q r (by omega)).trans
      ((thetaGraphPerm ![p + 1, q - 1, r + 1] (Equiv.swap 0 2)).trans (thetaGraphCongr hcomp))
  rw [hiso.metricDim_eq]
  exact three_le_metricDim_thetaGraph_kk_k2 (by omega)

/-- Lower bound `3 ≤ β(C_{p, p+2, p})` for Theorem 7 Part 1 (`1 ≤ p`, `q - r = 2`). -/
theorem three_le_metricDim_bicyclicTypeIII_of_eq_two {p : ℕ} (hp : 1 ≤ p) :
    3 ≤ (bicyclicTypeIII p (p + 2) p).metricDim := by
  have hcomp : ![p + 1, (p + 2) - 1, p + 1] = ![p + 1, p + 1, p + 1] := by
    funext e
    rcases fin3_cases e with rfl | rfl | rfl <;> simp
  have hiso : bicyclicTypeIII p (p + 2) p ≃g thetaGraph ![p + 1, p + 1, p + 1] :=
    (bicyclicTypeIIIIsoThetaGraph p (p + 2) p (by omega)).trans (thetaGraphCongr hcomp)
  rw [hiso.metricDim_eq]
  exact three_le_metricDim_thetaGraph_kkk (by omega)

/-- Lower bound `3 ≤ β(C_{p, p+4, p})` for Theorem 7 Part 1 (`1 ≤ p`, `q - r = 4`). -/
theorem three_le_metricDim_bicyclicTypeIII_of_eq_four {p : ℕ} (hp : 1 ≤ p) :
    3 ≤ (bicyclicTypeIII p (p + 4) p).metricDim := by
  have hcomp : ![p + 1, (p + 4) - 1, p + 1] = ![p + 1, (p + 1) + 2, p + 1] := by
    funext e
    rcases fin3_cases e with rfl | rfl | rfl <;> simp
  have hiso : bicyclicTypeIII p (p + 4) p ≃g thetaGraph ![p + 1, (p + 1) + 2, p + 1] :=
    (bicyclicTypeIIIIsoThetaGraph p (p + 4) p (by omega)).trans (thetaGraphCongr hcomp)
  rw [hiso.metricDim_eq]
  exact three_le_metricDim_thetaGraph_k_k2_k (by omega)

/-! ### 3. Motivation Counterexample $\Theta_{4, 6, 4}$ (Theorem 2) -/

/-- Graph isomorphism $\Theta_{4, 6, 4} \simeq \Theta_{4, 4, 6}$ exchanging the second and third
arms (`paper.tex:436`). -/
def thetaGraph_464_iso_446 : thetaGraph ![4, 6, 4] ≃g thetaGraph ![4, 4, 6] :=
  (thetaGraphPerm ![4, 6, 4] (Equiv.swap 1 2)).trans
    (thetaGraphCongr (by
      funext e
      rcases fin3_cases e with rfl | rfl | rfl <;> rfl))

/-- No 2-element vertex subset resolves $\Theta_{4, 6, 4}$ (`paper.tex:436`). -/
theorem not_isMetricGenerator_pair_thetaGraph_464
    (u v : Fin 2 ⊕ Σ e : Fin 3, Fin (![4, 6, 4] e - 1)) :
    ¬ (thetaGraph ![4, 6, 4]).IsMetricGenerator ({u, v} : Set _) :=
  not_pair_of_iso_at thetaGraph_464_iso_446
    (not_pair_thetaGraph_kk_k2_aux (by omega : 2 ≤ 4) rfl rfl rfl _ _)

private theorem theta464_witness_inj :
    Function.Injective fun z : Fin 2 ⊕ Σ e : Fin 3, Fin (![4, 6, 4] e - 1) ↦
      (thetaDist ![4, 6, 4] (Sum.inr ⟨0, ⟨0, by decide⟩⟩) z,
       thetaDist ![4, 6, 4] (Sum.inr ⟨0, ⟨1, by decide⟩⟩) z,
       thetaDist ![4, 6, 4] (Sum.inr ⟨1, ⟨1, by decide⟩⟩) z) := by
  have h : ∀ x y : Fin 2 ⊕ Σ e : Fin 3, Fin (![4, 6, 4] e - 1),
      (thetaDist ![4, 6, 4] (Sum.inr ⟨0, ⟨0, by decide⟩⟩) x,
       thetaDist ![4, 6, 4] (Sum.inr ⟨0, ⟨1, by decide⟩⟩) x,
       thetaDist ![4, 6, 4] (Sum.inr ⟨1, ⟨1, by decide⟩⟩) x) =
      (thetaDist ![4, 6, 4] (Sum.inr ⟨0, ⟨0, by decide⟩⟩) y,
       thetaDist ![4, 6, 4] (Sum.inr ⟨0, ⟨1, by decide⟩⟩) y,
       thetaDist ![4, 6, 4] (Sum.inr ⟨1, ⟨1, by decide⟩⟩) y) → x = y := by
    decide
  exact fun _ _ heq ↦ h _ _ heq

/-- The subset $\mathcal{R} = \{u_1, u_2, v_2\}$ is a resolving set of $\Theta_{4, 6, 4}$
(`paper.tex:438-439`). -/
theorem isMetricGenerator_thetaGraph_464_witness :
    (thetaGraph ![4, 6, 4]).IsMetricGenerator
      ({Sum.inr ⟨0, ⟨0, by decide⟩⟩, Sum.inr ⟨0, ⟨1, by decide⟩⟩,
        Sum.inr ⟨1, ⟨1, by decide⟩⟩} :
        Set (Fin 2 ⊕ Σ e : Fin 3, Fin (![4, 6, 4] e - 1))) :=
  isMetricGenerator_thetaGraph_triple_of_thetaDist
    (fun e ↦ by rcases fin3_cases e with rfl | rfl | rfl <;> simp)
    (Sum.inr ⟨0, ⟨0, by decide⟩⟩) (Sum.inr ⟨0, ⟨1, by decide⟩⟩) (Sum.inr ⟨1, ⟨1, by decide⟩⟩)
    theta464_witness_inj

/-- Removing `u₁` from `{u₁, u₂, v₂}` leaves `v₅` and `w₁` unresolved in $\Theta_{4, 6, 4}$
(`paper.tex:439`). -/
theorem not_isMetricGenerator_thetaGraph_464_erase_u1 :
    ¬ (thetaGraph ![4, 6, 4]).IsMetricGenerator
      ({Sum.inr ⟨0, ⟨1, by decide⟩⟩, Sum.inr ⟨1, ⟨1, by decide⟩⟩} :
        Set (Fin 2 ⊕ Σ e : Fin 3, Fin (![4, 6, 4] e - 1))) :=
  not_isMetricGenerator_thetaGraph_pair_of_exists
    (fun e ↦ by rcases fin3_cases e with rfl | rfl | rfl <;> simp)
    (x := Sum.inr ⟨1, ⟨4, by decide⟩⟩) (y := Sum.inr ⟨2, ⟨0, by decide⟩⟩)
    (by decide) (by decide) (by decide)

/-- Removing `u₂` from `{u₁, u₂, v₂}` leaves `v` and `w₂` unresolved in $\Theta_{4, 6, 4}$
(`paper.tex:439`). -/
theorem not_isMetricGenerator_thetaGraph_464_erase_u2 :
    ¬ (thetaGraph ![4, 6, 4]).IsMetricGenerator
      ({Sum.inr ⟨0, ⟨0, by decide⟩⟩, Sum.inr ⟨1, ⟨1, by decide⟩⟩} :
        Set (Fin 2 ⊕ Σ e : Fin 3, Fin (![4, 6, 4] e - 1))) :=
  not_isMetricGenerator_thetaGraph_pair_of_exists
    (fun e ↦ by rcases fin3_cases e with rfl | rfl | rfl <;> simp)
    (x := Sum.inl 1) (y := Sum.inr ⟨2, ⟨1, by decide⟩⟩)
    (by decide) (by decide) (by decide)

/-- Removing `v₂` from `{u₁, u₂, v₂}` leaves `v₁` and `w₁` unresolved in $\Theta_{4, 6, 4}$
(`paper.tex:439`). -/
theorem not_isMetricGenerator_thetaGraph_464_erase_v2 :
    ¬ (thetaGraph ![4, 6, 4]).IsMetricGenerator
      ({Sum.inr ⟨0, ⟨0, by decide⟩⟩, Sum.inr ⟨0, ⟨1, by decide⟩⟩} :
        Set (Fin 2 ⊕ Σ e : Fin 3, Fin (![4, 6, 4] e - 1))) :=
  not_isMetricGenerator_thetaGraph_pair_of_exists
    (fun e ↦ by rcases fin3_cases e with rfl | rfl | rfl <;> simp)
    (x := Sum.inr ⟨1, ⟨0, by decide⟩⟩) (y := Sum.inr ⟨2, ⟨0, by decide⟩⟩)
    (by decide) (by decide) (by decide)

/-- Exact metric dimension $\beta(\Theta_{4, 6, 4}) = 3$ (`paper.tex:439`). -/
theorem metricDim_thetaGraph_464_eq_three :
    (thetaGraph ![4, 6, 4]).metricDim = 3 := by
  refine le_antisymm ?_ (three_le_metricDim_thetaGraph_k_k2_k (by omega : 2 ≤ 4))
  let S : Finset (Fin 2 ⊕ Σ e : Fin 3, Fin (![4, 6, 4] e - 1)) :=
    {Sum.inr ⟨0, ⟨0, by decide⟩⟩, Sum.inr ⟨0, ⟨1, by decide⟩⟩, Sum.inr ⟨1, ⟨1, by decide⟩⟩}
  have hgen : (thetaGraph ![4, 6, 4]).IsMetricGenerator (S : Set _) := by
    simpa [S] using isMetricGenerator_thetaGraph_464_witness
  have hcard : S.card ≤ 3 := by decide
  exact (metricDim_le_of_isMetricGenerator hgen).trans hcard

/-- Literal refutation of Theorem 2 (`paper.tex:334-336`, citing Knor--Sedlar--Škrekovski):
without enforcing the monotone normalization $p \le q \le r$ (under which
$\Theta_{4, 6, 4} \simeq \Theta_{4, 4, 6}$), the literal exclusion of only $(p, p, p)$ and
$(p, p, p + 2)$ fails at $\Theta_{4, 6, 4}$, which has $\beta(\Theta_{4, 6, 4}) = 3$. -/
theorem sedlarthm_literal_disproof :
    ¬ ∀ a : Fin 3 → ℕ, (∀ e, 1 ≤ a e) →
      (∀ e₁ e₂ : Fin 3, e₁ ≠ e₂ → 2 ≤ a e₁ ∨ 2 ≤ a e₂) →
      (∀ p : ℕ, 2 ≤ p → a ≠ ![p, p, p]) →
      (∀ p : ℕ, 2 ≤ p → a ≠ ![p, p, p + 2]) →
      (thetaGraph a).metricDim = 2 := by
  intro h
  have hdim := h ![4, 6, 4]
    (fun e ↦ by rcases fin3_cases e with rfl | rfl | rfl <;> simp)
    (fun e₁ e₂ _ ↦ by
      rcases fin3_cases e₁ with rfl | rfl | rfl <;>
        rcases fin3_cases e₂ with rfl | rfl | rfl <;> simp)
    (fun p _ heq ↦ by
      have h0 := congrFun heq 0; have h1 := congrFun heq 1; simp at h0 h1; omega)
    (fun p _ heq ↦ by
      have h0 := congrFun heq 0; have h1 := congrFun heq 1; simp at h0 h1; omega)
  rw [metricDim_thetaGraph_464_eq_three] at hdim
  omega

end Papers.arxiv_2409_02947
