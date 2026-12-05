module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boštjan Brešar, Jaka Hedžet, Michael A.
   Henning, "Spreading in claw-free cubic graphs", arXiv:2411.14889,
   https://arxiv.org/abs/2411.14889. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GrundyDomination.ClawFreeCubic
public import Papers.arxiv_2411_14889.Necklaces
public import Papers.arxiv_2411_14889.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Zero Forcing Bounds and Sharpness Witnesses in Claw-Free Cubic Graphs

Formalization of the `(1, 1)`-spreading and zero forcing bounds from Section 1 of
`arXiv:2411.14889` (*Spreading in claw-free cubic graphs*, `revised.tex`, lines 196–232):

- **Davila–Henning Theorem** (`thm:davila-henning`): for every finite connected claw-free cubic
  graph `G ≇ K₄` of order `n`,
  (a) `Z(G) ≤ α(G) + 1` (equivalently `F₁(G) ≤ α(G) + 1` and `σ_{(1, 1)}(G) ≤ α(G) + 1`), and
  (b) `Z(G) ≤ n / 3 + 1` unless `G ≃g N₂`, in which case `Z(G) = (n + 4) / 3` and `Z(G) = 4`.
- **He–Li–Song–Ji Theorem** (`thm:he`): if additionally `14 ≤ n`, then `Z(G) ≤ α(G)`
  (and `σ_{(1, 1)}(G) ≤ α(G)`).
- **Sharpness witnesses** (`revised.tex`, line 207): both `N₂` (`diamondNecklace 2`, order `8`)
  and `K₃ □ K₂` (`(completeGraph (Fin 3)).boxProd (completeGraph (Fin 2))`, order `6`) are
  connected, claw-free, `3`-regular graphs not isomorphic to `K₄` attaining `Z(G) = α(G) + 1`,
  with `K₃ □ K₂ ≇ N₂` attaining `Z(G) = n / 3 + 1` and `N₂` attaining `Z(G) = (n + 4) / 3`.

Note that the remaining first-row and fourth-row entries of Table 1 (`σ_{(1, 2)}(G) = 2`,
`σ_{(1, q)}(G) = 1` for `q ≥ 3`, and `σ_{(p, q)}(G) = n` for `p ≥ 4`) are proved under standard
Lean axioms in `Papers/arxiv_2411_14889/Defs.lean` (`spreadingNumber_one_two_of_cubic`,
`spreadingNumber_one_of_three_le_of_cubic`, and `spreadingNumber_of_four_le_of_cubic`).

## Axiom dependencies

All declarations in this module are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) via the unconditional theorems in
`PaperLib.Combinatorics.GrundyDomination.ClawFreeCubic`.

## Main declarations

- `Papers.arxiv_2411_14889.thm_davila_henning_a`,
  `Papers.arxiv_2411_14889.thm_davila_henning_a_kForcing`,
  `Papers.arxiv_2411_14889.thm_davila_henning_a_spreading`
- `Papers.arxiv_2411_14889.thm_davila_henning_b_nat`,
  `Papers.arxiv_2411_14889.thm_davila_henning_b`,
  `Papers.arxiv_2411_14889.thm_davila_henning`,
  `Papers.arxiv_2411_14889.thm_davila_henning_spreading`
- `Papers.arxiv_2411_14889.thm_he`,
  `Papers.arxiv_2411_14889.thm_he_spreading`
- `Papers.arxiv_2411_14889.thm_davila_henning_a_eq_diamondNecklace_two`,
  `Papers.arxiv_2411_14889.thm_davila_henning_a_eq_boxProd_completeGraph_three_two`
-/

public section

namespace Papers.arxiv_2411_14889

open SimpleGraph

/-! ### 1. Davila–Henning Theorem (`thm:davila-henning`) -/

section DavilaHenning

/-- **`thm:davila-henning`(a)**: every finite connected claw-free cubic graph `G ≇ K₄` satisfies
`Z(G) ≤ α(G) + 1`. -/
theorem thm_davila_henning_a {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hcf : G.IsClawFree) (hreg : G.IsRegularOfDegree 3)
    (hne : IsEmpty (G ≃g completeGraph (Fin 4))) :
    G.zeroForcingNumber ≤ G.indepNum + 1 :=
  SimpleGraph.zeroForcingNumber_le_indepNum_add_one_of_clawFree_cubic hconn hcf hreg hne

/-- **`thm:davila-henning`(a)** (`1`-forcing form): every finite connected claw-free cubic graph
`G ≇ K₄` satisfies `F₁(G) ≤ α(G) + 1`. -/
theorem thm_davila_henning_a_kForcing {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hcf : G.IsClawFree)
    (hreg : G.IsRegularOfDegree 3) (hne : IsEmpty (G ≃g completeGraph (Fin 4))) :
    G.kForcingNumber 1 ≤ G.indepNum + 1 := by
  rw [G.kForcingNumber_one]
  exact thm_davila_henning_a hconn hcf hreg hne

/-- **`thm:davila-henning`(a)** (`(1, 1)`-spreading form): every finite connected claw-free cubic
graph `G ≇ K₄` satisfies `σ_{(1, 1)}(G) ≤ α(G) + 1`. -/
theorem thm_davila_henning_a_spreading {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hcf : G.IsClawFree)
    (hreg : G.IsRegularOfDegree 3) (hne : IsEmpty (G ≃g completeGraph (Fin 4))) :
    spreadingNumber G 1 1 ≤ G.indepNum + 1 := by
  rw [spreadingNumber_one_one_eq_zeroForcingNumber]
  exact thm_davila_henning_a hconn hcf hreg hne

/-- **`thm:davila-henning`(b)** (natural-number form): every finite connected claw-free cubic
graph `G ≇ K₄` satisfies `3 * Z(G) ≤ |V| + 3` when `G ≇ N₂`, and `3 * Z(G) = |V| + 4` with
`Z(G) = 4` when `G ≃g N₂`. -/
theorem thm_davila_henning_b_nat {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hcf : G.IsClawFree)
    (hreg : G.IsRegularOfDegree 3) (hne : IsEmpty (G ≃g completeGraph (Fin 4))) :
    (IsEmpty (G ≃g diamondNecklace 2) → 3 * G.zeroForcingNumber ≤ Fintype.card V + 3) ∧
      (Nonempty (G ≃g diamondNecklace 2) →
        3 * G.zeroForcingNumber = Fintype.card V + 4 ∧ G.zeroForcingNumber = 4) := by
  refine ⟨fun hneN2 ↦ ?_, fun ⟨e⟩ ↦ ?_⟩
  · exact SimpleGraph.zeroForcingNumber_le_add_three_div_three_of_clawFree_cubic
      hconn hcf hreg hne hneN2
  · have hZ : G.zeroForcingNumber = 4 := by
      rw [e.zeroForcingNumber_eq, SimpleGraph.zeroForcingNumber_diamondNecklace_two]
    have hcard : Fintype.card V = 8 := by
      rw [Fintype.card_congr e.toEquiv]
      decide
    exact ⟨by omega, hZ⟩

/-- **`thm:davila-henning`(b)** (real-valued form): every finite connected claw-free cubic graph
`G ≇ K₄` satisfies `Z(G) ≤ |V| / 3 + 1` unless `G ≃g N₂`, in which case `Z(G) = (|V| + 4) / 3`
and `Z(G) = 4`. -/
theorem thm_davila_henning_b {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hcf : G.IsClawFree)
    (hreg : G.IsRegularOfDegree 3) (hne : IsEmpty (G ≃g completeGraph (Fin 4))) :
    (IsEmpty (G ≃g diamondNecklace 2) →
        (G.zeroForcingNumber : ℝ) ≤ (Fintype.card V : ℝ) / 3 + 1) ∧
      (Nonempty (G ≃g diamondNecklace 2) →
        (G.zeroForcingNumber : ℝ) = ((Fintype.card V : ℝ) + 4) / 3 ∧
          G.zeroForcingNumber = 4) := by
  obtain ⟨hnat1, hnat2⟩ := thm_davila_henning_b_nat hconn hcf hreg hne
  refine ⟨fun hneN2 ↦ ?_, fun hN2 ↦ ?_⟩
  · have hR : (3 : ℝ) * (G.zeroForcingNumber : ℝ) ≤ (Fintype.card V : ℝ) + 3 := by
      exact_mod_cast hnat1 hneN2
    linarith
  · obtain ⟨heq, hZ⟩ := hnat2 hN2
    have hR : (3 : ℝ) * (G.zeroForcingNumber : ℝ) = (Fintype.card V : ℝ) + 4 := by
      exact_mod_cast heq
    exact ⟨by linarith, hZ⟩

/-- **`thm:davila-henning`**: combined statement of parts `(a)` and `(b)` for every finite
connected claw-free cubic graph `G ≇ K₄`. -/
theorem thm_davila_henning {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hcf : G.IsClawFree) (hreg : G.IsRegularOfDegree 3)
    (hne : IsEmpty (G ≃g completeGraph (Fin 4))) :
    G.zeroForcingNumber ≤ G.indepNum + 1 ∧
      (IsEmpty (G ≃g diamondNecklace 2) →
        (G.zeroForcingNumber : ℝ) ≤ (Fintype.card V : ℝ) / 3 + 1) ∧
      (Nonempty (G ≃g diamondNecklace 2) →
        (G.zeroForcingNumber : ℝ) = ((Fintype.card V : ℝ) + 4) / 3 ∧
          G.zeroForcingNumber = 4) :=
  ⟨thm_davila_henning_a hconn hcf hreg hne, thm_davila_henning_b hconn hcf hreg hne⟩

/-- **`thm:davila-henning`** (`(1, 1)`-spreading form): restatement of `thm_davila_henning` in
terms of `spreadingNumber G 1 1`. -/
theorem thm_davila_henning_spreading {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hcf : G.IsClawFree)
    (hreg : G.IsRegularOfDegree 3) (hne : IsEmpty (G ≃g completeGraph (Fin 4))) :
    spreadingNumber G 1 1 ≤ G.indepNum + 1 ∧
      (IsEmpty (G ≃g diamondNecklace 2) →
        (spreadingNumber G 1 1 : ℝ) ≤ (Fintype.card V : ℝ) / 3 + 1) ∧
      (Nonempty (G ≃g diamondNecklace 2) →
        (spreadingNumber G 1 1 : ℝ) = ((Fintype.card V : ℝ) + 4) / 3 ∧
          spreadingNumber G 1 1 = 4) := by
  simpa only [spreadingNumber_one_one_eq_zeroForcingNumber] using
    thm_davila_henning hconn hcf hreg hne

end DavilaHenning

/-! ### 2. He–Li–Song–Ji Theorem (`thm:he`) -/

section HeEtAl

/-- **`thm:he`**: every finite connected claw-free cubic graph `G ≇ K₄` of order at least `14`
satisfies `Z(G) ≤ α(G)`. -/
theorem thm_he {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hcf : G.IsClawFree) (hreg : G.IsRegularOfDegree 3)
    (_hne : IsEmpty (G ≃g completeGraph (Fin 4))) (hcard : 14 ≤ Fintype.card V) :
    G.zeroForcingNumber ≤ G.indepNum :=
  SimpleGraph.zeroForcingNumber_le_indepNum_of_clawFree_cubic hconn hcf hreg hcard

/-- **`thm:he`** (`(1, 1)`-spreading form): every finite connected claw-free cubic graph `G ≇ K₄`
of order at least `14` satisfies `σ_{(1, 1)}(G) ≤ α(G)`. -/
theorem thm_he_spreading {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hcf : G.IsClawFree) (hreg : G.IsRegularOfDegree 3)
    (hne : IsEmpty (G ≃g completeGraph (Fin 4))) (hcard : 14 ≤ Fintype.card V) :
    spreadingNumber G 1 1 ≤ G.indepNum := by
  rw [spreadingNumber_one_one_eq_zeroForcingNumber]
  exact thm_he hconn hcf hreg hne hcard

end HeEtAl

/-! ### 3. Sharpness Witnesses (Standard Lean Axioms) -/

section SharpnessWitnesses

private lemma connected_completeGraph_succ (n : ℕ) : (completeGraph (Fin (n + 1))).Connected where
  nonempty := ⟨0⟩
  preconnected u v := by
    by_cases huv : u = v
    · exact huv ▸ Reachable.rfl
    · exact (show (completeGraph (Fin (n + 1))).Adj u v by simp [huv]).reachable

/-- The diamond-necklace `N₂` (`diamondNecklace 2`) is a connected claw-free cubic graph on `8`
vertices (`≇ K₄`) attaining equality `Z(N₂) = σ_{(1, 1)}(N₂) = α(N₂) + 1 = 4` and
`Z(N₂) = (|V| + 4) / 3`. Proved under standard Lean axioms. -/
theorem thm_davila_henning_a_eq_diamondNecklace_two :
    (diamondNecklace 2).Connected ∧ (diamondNecklace 2).IsClawFree ∧
      (diamondNecklace 2).IsRegularOfDegree 3 ∧
      IsEmpty (diamondNecklace 2 ≃g completeGraph (Fin 4)) ∧
      Fintype.card (Fin 2 × Fin 4) = 8 ∧
      (diamondNecklace 2).zeroForcingNumber = (diamondNecklace 2).indepNum + 1 ∧
      spreadingNumber (diamondNecklace 2) 1 1 = (diamondNecklace 2).indepNum + 1 ∧
      ((diamondNecklace 2).zeroForcingNumber : ℝ) =
        ((Fintype.card (Fin 2 × Fin 4) : ℝ) + 4) / 3 := by
  have hcard : Fintype.card (Fin 2 × Fin 4) = 8 := by decide
  have hZ : (diamondNecklace 2).zeroForcingNumber = 4 :=
    SimpleGraph.zeroForcingNumber_diamondNecklace_two
  have hα : (diamondNecklace 2).indepNum = 3 := SimpleGraph.indepNum_diamondNecklace_two
  refine ⟨connected_diamondNecklace (by omega), isClawFree_diamondNecklace (by omega),
    isRegularOfDegree_diamondNecklace (by omega),
    isEmpty_iso_completeGraph_fin_four_diamondNecklace (by omega), hcard, ?_, ?_, ?_⟩
  · rw [hZ, hα]
  · rw [spreadingNumber_one_one_eq_zeroForcingNumber, hZ, hα]
  · rw [hZ, hcard]
    norm_num

/-- The triangular prism `K₃ □ K₂` is a connected claw-free cubic graph on `6` vertices
(`≇ K₄` and `≇ N₂`) attaining equality in both parts of `thm:davila-henning`:
`Z(K₃ □ K₂) = σ_{(1, 1)}(K₃ □ K₂) = α(K₃ □ K₂) + 1 = 3` and `Z(K₃ □ K₂) = |V| / 3 + 1`.
Proved under standard Lean axioms. -/
theorem thm_davila_henning_a_eq_boxProd_completeGraph_three_two :
    ((completeGraph (Fin 3)).boxProd (completeGraph (Fin 2))).Connected ∧
      ((completeGraph (Fin 3)).boxProd (completeGraph (Fin 2))).IsClawFree ∧
      ((completeGraph (Fin 3)).boxProd (completeGraph (Fin 2))).IsRegularOfDegree 3 ∧
      IsEmpty ((completeGraph (Fin 3)).boxProd (completeGraph (Fin 2)) ≃g
        completeGraph (Fin 4)) ∧
      IsEmpty ((completeGraph (Fin 3)).boxProd (completeGraph (Fin 2)) ≃g
        diamondNecklace 2) ∧
      Fintype.card (Fin 3 × Fin 2) = 6 ∧
      ((completeGraph (Fin 3)).boxProd (completeGraph (Fin 2))).zeroForcingNumber =
        ((completeGraph (Fin 3)).boxProd (completeGraph (Fin 2))).indepNum + 1 ∧
      spreadingNumber ((completeGraph (Fin 3)).boxProd (completeGraph (Fin 2))) 1 1 =
        ((completeGraph (Fin 3)).boxProd (completeGraph (Fin 2))).indepNum + 1 ∧
      (((completeGraph (Fin 3)).boxProd (completeGraph (Fin 2))).zeroForcingNumber : ℝ) =
        (Fintype.card (Fin 3 × Fin 2) : ℝ) / 3 + 1 := by
  have hconn : ((completeGraph (Fin 3)).boxProd (completeGraph (Fin 2))).Connected :=
    (connected_completeGraph_succ 2).boxProd (connected_completeGraph_succ 1)
  have hreg : ((completeGraph (Fin 3)).boxProd (completeGraph (Fin 2))).IsRegularOfDegree 3 := by
    intro v
    rw [degree_boxProd]
    have h1 : (completeGraph (Fin 3)).degree v.1 = 2 := by
      rw [← card_neighborFinset_eq_degree]
      have hnb : (completeGraph (Fin 3)).neighborFinset v.1 = Finset.univ.erase v.1 := by
        ext x; simp
      rw [hnb, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    have h2 : (completeGraph (Fin 2)).degree v.2 = 1 := by
      rw [← card_neighborFinset_eq_degree]
      have hnb : (completeGraph (Fin 2)).neighborFinset v.2 = Finset.univ.erase v.2 := by
        ext x; simp
      rw [hnb, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  have hcf : ((completeGraph (Fin 3)).boxProd (completeGraph (Fin 2))).IsClawFree := by
    refine isClawFree_of_forall_ncard_neighborSet_le_three_of_triangle
      (fun v ↦ by
        rw [SimpleGraph.ncard_neighborSet, hreg v]) ?_
    rintro ⟨i, j⟩
    fin_cases i
    · exact ⟨(1, j), (2, j), Or.inl ⟨by simp, rfl⟩, Or.inl ⟨by simp, rfl⟩,
        Or.inl ⟨by simp, rfl⟩⟩
    · exact ⟨(0, j), (2, j), Or.inl ⟨by simp, rfl⟩, Or.inl ⟨by simp, rfl⟩,
        Or.inl ⟨by simp, rfl⟩⟩
    · exact ⟨(0, j), (1, j), Or.inl ⟨by simp, rfl⟩, Or.inl ⟨by simp, rfl⟩,
        Or.inl ⟨by simp, rfl⟩⟩
  have hneK4 : IsEmpty ((completeGraph (Fin 3)).boxProd (completeGraph (Fin 2)) ≃g
      completeGraph (Fin 4)) := ⟨fun e ↦ by
    have h := Fintype.card_congr e.toEquiv
    simp only [Fintype.card_prod, Fintype.card_fin] at h
    omega⟩
  have hneN2 : IsEmpty ((completeGraph (Fin 3)).boxProd (completeGraph (Fin 2)) ≃g
      diamondNecklace 2) := ⟨fun e ↦ by
    have h := Fintype.card_congr e.toEquiv
    simp only [Fintype.card_prod, Fintype.card_fin] at h
    omega⟩
  have hcard : Fintype.card (Fin 3 × Fin 2) = 6 := by decide
  have hZ : ((completeGraph (Fin 3)).boxProd (completeGraph (Fin 2))).zeroForcingNumber = 3 :=
    SimpleGraph.zeroForcingNumber_boxProd_completeGraph_three_two
  have hα : ((completeGraph (Fin 3)).boxProd (completeGraph (Fin 2))).indepNum = 2 :=
    SimpleGraph.indepNum_boxProd_completeGraph_three_two
  refine ⟨hconn, hcf, hreg, hneK4, hneN2, hcard, ?_, ?_, ?_⟩
  · rw [hZ, hα]
  · rw [spreadingNumber_one_one_eq_zeroForcingNumber, hZ, hα]
  · rw [hZ, hcard]
    norm_num

end SharpnessWitnesses

end Papers.arxiv_2411_14889

end
