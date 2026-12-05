module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Swathi Shetty, B. R. Rakshith, Sayinath
   Udupa N. V., "On the $\mathcal{ABS}$ spectrum and energy of graphs", arXiv:2409.03287v1,
   https://arxiv.org/abs/2409.03287v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.DistanceRegular.SquareGrid
public import PaperLib.Combinatorics.TopologicalIndex.Degree
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.StronglyRegular
public import Papers.arxiv_2409_03287.Defs

import PaperLib.Combinatorics.SpectralGraph.StronglyRegular
import Papers.arxiv_2409_03287.EigenvalueCharacterization
import Papers.arxiv_2409_03287.EnergyBounds
import Papers.arxiv_2409_03287.SpectralRadiusBounds
import Papers.arxiv_2409_03287.StronglyRegularEnergyBounds

/-!
# Discrepancy Counterexamples and Non-Vacuity Witnesses

Compiling Lean 4 counterexamples on genuine `SimpleGraph` instances for the four source
discrepancies
identified in `README.md#formalization-notes`, together with a concrete non-complete strongly
regular witness ($K_4 \square K_4 = \mathrm{SRG}(16, 6, 2, 2)$ via
`SimpleGraph.squareGridGraph (Fin 4)`) establishing non-vacuity of the repaired Theorem 4.2 equality
characterization.

## Main declarations

- `erratum_one_eig_counterexample_K2`: $K_2$ has equal $\mathcal{ABS}$ eigenvalues ($0, 0$), yet
  no $p, q \in \mathbb{N}$ satisfy $p + q = 2$ with $K_2 \cong p K_2 \cup q K_1$ (Section 2,
  Theorem 2.1 `\label{one eig}`).
- `erratum_isolated_vertex_counterexample_K2_union_K1`: $K_2 \cup K_1$ has equal $\mathcal{ABS}$
  row sums ($0$) and attains equality in Theorems 3.1 (`\label{lbe2}`) and 3.3 (`\label{newthm}`),
  yet is not regular (Section 3, Lemma 3.1 `\label{eeeelemma}`, Theorems 3.1 and 3.3).
- `erratum_lbe1_right_equality_K3`: $K_3$ is connected of odd order $n = 3$ with no isolated
  vertices and attains the upper bound of Theorem 3.2 (`\label{lbe1}`) (Section 3, Theorem 3.2).
- `erratum_srg_bound_equality_fails_C5`: $C_5$ (`SimpleGraph.cycleGraph 5`,
  `SimpleGraph.isSRGWith_cycleGraph_five`) satisfies $2(m - H(C_5)) \ge 5$ and is a connected
  non-complete strongly regular graph $\mathrm{SRG}(5, 2, 0, 1)$, yet fails equality in Theorem 4.2
  (Section 4, Theorem 4.2).
- `squareGridGraph_fin_four_attains_srg_energy_bound`: `SimpleGraph.squareGridGraph (Fin 4)` is a
  connected non-complete strongly regular graph $\mathrm{SRG}(16, 6, 2, 2)$ with $\lambda = \mu = 2
  > 0$ (`SimpleGraph.isSRGWith_squareGridGraph`) attaining exact equality in Theorem 4.2.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2409_03287

open scoped Papers.arxiv_2409_03287
open SimpleGraph

/-! ### Erratum 1: Vertex-Count Relation in Theorem 2.1 (`\label{one eig}`) -/

/-- **Erratum 1 counterexample**: $K_2$ (`⊤ : SimpleGraph (Fin 2)`) has all $\mathcal{ABS}$
eigenvalues equal to $0$, yet no $p, q \in \mathbb{N}$ satisfy $p + q = |V(K_2)|$ with
$K_2 \cong p K_2 \cup q K_1$ (the true count is $2p + q = n$ with $p = 1, q = 0$). -/
theorem erratum_one_eig_counterexample_K2 :
    (∀ i j : Fin (Fintype.card (Fin 2)),
      absEigenvalues (⊤ : SimpleGraph (Fin 2)) i =
        absEigenvalues (⊤ : SimpleGraph (Fin 2)) j) ∧
      ¬ ∃ p q : ℕ, p + q = Fintype.card (Fin 2) ∧
        Nonempty ((⊤ : SimpleGraph (Fin 2)) ≃g pK2UnionqK1 p q) := by
  refine ⟨?_, ?_⟩
  · intro i j
    have hi := absEigenvalues_top_of_pos (n := 2) (i := i)
    have hj := absEigenvalues_top_of_pos (n := 2) (i := j)
    rcases Nat.eq_zero_or_pos i.1 with hiz | hip <;>
      rcases Nat.eq_zero_or_pos j.1 with hjz | hjp
    · congr 1; exact Fin.ext (hiz.trans hjz.symm)
    · have hi0 : i = ⟨0, by decide⟩ := Fin.ext hiz
      rw [hi0, absEigenvalues_top_zero (by decide), hj hjp]; norm_num
    · have hj0 : j = ⟨0, by decide⟩ := Fin.ext hjz
      rw [hj0, absEigenvalues_top_zero (by decide), hi hip]; norm_num
    · rw [hi hip, hj hjp]
  · rintro ⟨p, q, hpq, ⟨iso⟩⟩
    have hcard := Fintype.card_congr iso.toEquiv
    simp only [Fintype.card_fin] at hpq
    simp only [Fintype.card_fin, Fintype.card_sum, Fintype.card_sigma, Finset.sum_const,
      Finset.card_univ, smul_eq_mul] at hcard
    have hp0 : p = 0 := by omega
    subst hp0
    have hadj := iso.map_rel_iff' (a := (0 : Fin 2)) (b := (1 : Fin 2))
    have htop : (⊤ : SimpleGraph (Fin 2)).Adj 0 1 := by decide
    have hbot : ¬ (pK2UnionqK1 0 q).Adj (iso 0) (iso 1) := by
      rcases iso 0 with ⟨i, _⟩ | j <;> rcases iso 1 with ⟨i', _⟩ | j'
      · exact Fin.elim0 i
      · exact Fin.elim0 i
      · exact Fin.elim0 i'
      · simp
    exact hbot (hadj.mpr htop)

/-! ### Erratum 2: Isolated-Vertex Hypothesis in Lemma 3.1, Theorem 3.1, and Theorem 3.3 -/

/-- **Erratum 2 counterexample**: $G = K_2 \cup K_1$ (`pK2UnionqK1 1 1`) has equal $\mathcal{ABS}$
row sums ($0$) and satisfies equality in Theorems 3.1 (`\label{lbe2}`) and 3.3 (`\label{newthm}`),
yet is not regular ($\delta(G) = 0 < 1 = \Delta(G)$). -/
theorem erratum_isolated_vertex_counterexample_K2_union_K1 :
    (∀ u v, ∑ w, absMatrix (pK2UnionqK1 1 1) u w = ∑ w, absMatrix (pK2UnionqK1 1 1) v w) ∧
      absSpectralRadius (pK2UnionqK1 1 1) =
        2 * absIndex (pK2UnionqK1 1 1) /
          (Fintype.card ((Σ _ : Fin 1, Fin 2) ⊕ Fin 1) : ℝ) ∧
      absSpectralRadius (pK2UnionqK1 1 1) =
        Real.sqrt (((pK2UnionqK1 1 1).minDegree : ℝ) *
          (((pK2UnionqK1 1 1).minDegree : ℝ) - 1)) ∧
      absSpectralRadius (pK2UnionqK1 1 1) =
        Real.sqrt (((pK2UnionqK1 1 1).maxDegree : ℝ) *
          (((pK2UnionqK1 1 1).maxDegree : ℝ) - 1)) ∧
      ¬ (pK2UnionqK1 1 1).IsRegular := by
  have hd_inl : (pK2UnionqK1 1 1).degree (.inl ⟨0, 0⟩) = 1 := by
    rw [← (pK2UnionqK1 1 1).card_neighborFinset_eq_degree]
    have hset : (pK2UnionqK1 1 1).neighborFinset (.inl ⟨0, 0⟩) = {.inl ⟨0, 1⟩} := by
      ext x; rw [(pK2UnionqK1 1 1).mem_neighborFinset, Finset.mem_singleton]
      rcases x with ⟨i, b⟩ | j
      · fin_cases i; fin_cases b <;> simp
      · simp
    rw [hset, Finset.card_singleton]
  have hd_inr : (pK2UnionqK1 1 1).degree (.inr 0) = 0 := by
    rw [← (pK2UnionqK1 1 1).card_neighborFinset_eq_degree, Finset.card_eq_zero]
    ext x; rw [(pK2UnionqK1 1 1).mem_neighborFinset]
    rcases x with x | j <;> simp
  have hmin : (pK2UnionqK1 1 1).minDegree = 0 := by
    have hle : (pK2UnionqK1 1 1).minDegree ≤ (pK2UnionqK1 1 1).degree (.inr 0) := by
      have h := (pK2UnionqK1 1 1).minDegree_le_degree (.inr 0)
      convert h
    omega
  have hmax : (pK2UnionqK1 1 1).maxDegree = 1 := by
    have hle : (pK2UnionqK1 1 1).degree (.inl ⟨0, 0⟩) ≤ (pK2UnionqK1 1 1).maxDegree := by
      have h := (pK2UnionqK1 1 1).degree_le_maxDegree (.inl ⟨0, 0⟩)
      convert h
    refine le_antisymm ((pK2UnionqK1 1 1).maxDegree_le_of_forall_degree_le 1 fun x ↦ ?_)
      (by omega)
    rw [← (pK2UnionqK1 1 1).card_neighborFinset_eq_degree, Finset.card_le_one]
    intro y hy z hz
    rw [(pK2UnionqK1 1 1).mem_neighborFinset] at hy hz
    rcases x with ⟨i, b⟩ | j
    · fin_cases i; fin_cases b
      · rcases y with ⟨iy, by_⟩ | jy <;> rcases z with ⟨iz, bz⟩ | jz
        · simp only [pK2UnionqK1_adj_inl_inl] at hy hz
          rcases hy with ⟨hy1, hy2⟩; rcases hz with ⟨hz1, hz2⟩
          fin_cases iy; fin_cases iz; fin_cases by_ <;> fin_cases bz <;> simp at hy2 hz2 ⊢
        · simp at hz
        · simp at hy
        · simp at hy
      · rcases y with ⟨iy, by_⟩ | jy <;> rcases z with ⟨iz, bz⟩ | jz
        · simp only [pK2UnionqK1_adj_inl_inl] at hy hz
          rcases hy with ⟨hy1, hy2⟩; rcases hz with ⟨hz1, hz2⟩
          fin_cases iy; fin_cases iz; fin_cases by_ <;> fin_cases bz <;> simp at hy2 hz2 ⊢
        · simp at hz
        · simp at hy
        · simp at hy
    · rcases y with y | jy <;> simp at hy
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro u v
    trans (0 : ℝ)
    · refine Finset.sum_eq_zero fun w _ ↦ ?_
      trans (0 : Matrix _ _ ℝ) u w
      · convert congrArg (fun M : Matrix _ _ ℝ ↦ M u w) (absMatrix_pK2UnionqK1 1 1)
      · exact Matrix.zero_apply u w
    · symm
      refine Finset.sum_eq_zero fun w _ ↦ ?_
      trans (0 : Matrix _ _ ℝ) v w
      · convert congrArg (fun M : Matrix _ _ ℝ ↦ M v w) (absMatrix_pK2UnionqK1 1 1)
      · exact Matrix.zero_apply v w
  · trans (0 : ℝ)
    · convert absSpectralRadius_pK2UnionqK1 1 1
    · symm
      refine div_eq_zero_iff.mpr (Or.inl (mul_eq_zero_of_right 2 ?_))
      exact (absIndex_and_card_edges_of_iso_pK2UnionqK1 _ (p := 1) (q := 1)
        SimpleGraph.Iso.refl).1
  · trans (0 : ℝ)
    · convert absSpectralRadius_pK2UnionqK1 1 1
    · symm
      convert (by norm_num : Real.sqrt ((0 : ℝ) * ((0 : ℝ) - 1)) = 0)
      · exact_mod_cast (by convert hmin : _ = 0)
      · exact_mod_cast (by convert hmin : _ = 0)
  · trans (0 : ℝ)
    · convert absSpectralRadius_pK2UnionqK1 1 1
    · symm
      convert (by norm_num : Real.sqrt ((1 : ℝ) * ((1 : ℝ) - 1)) = 0)
      · exact_mod_cast (by convert hmax : _ = 1)
      · exact_mod_cast (by convert hmax : _ = 1)
  · rintro ⟨d, hd⟩
    have h1 : (pK2UnionqK1 1 1).degree (.inl ⟨0, 0⟩) = d := by convert hd (.inl ⟨0, 0⟩)
    have h2 : (pK2UnionqK1 1 1).degree (.inr 0) = d := by convert hd (.inr 0)
    omega

/-! ### Erratum 3: Complete-Graph Equality Case in Theorem 3.2 (`\label{lbe1}`) -/

/-- **Erratum 3 counterexample**: $K_3$ (`⊤ : SimpleGraph (Fin 3)`) is connected of odd order
$n = 3$ with no isolated vertices ($\delta(K_3) = 2 \ge 1$), yet attains exact equality in the
upper bound of Theorem 3.2 (`\label{lbe1}`). -/
theorem erratum_lbe1_right_equality_K3 :
    1 ≤ (⊤ : SimpleGraph (Fin 3)).minDegree ∧
      Odd (Fintype.card (Fin 3)) ∧
      absSpectralRadius (⊤ : SimpleGraph (Fin 3)) =
        Real.sqrt (2 * ((Fintype.card (Fin 3) : ℝ) - 1) / (Fintype.card (Fin 3) : ℝ) *
          (((⊤ : SimpleGraph (Fin 3)).edgeFinset.card : ℝ) -
            harmonicIndex (⊤ : SimpleGraph (Fin 3)))) := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨v, hv⟩ := (⊤ : SimpleGraph (Fin 3)).exists_minimal_degree_vertex
    rw [hv]; fin_cases v <;> decide
  · simp only [Fintype.card_fin]; decide
  · exact (absSpectralRadius_eq_right_bound_iff (⊤ : SimpleGraph (Fin 3)) (by
      obtain ⟨v, hv⟩ := (⊤ : SimpleGraph (Fin 3)).exists_minimal_degree_vertex
      rw [hv]; fin_cases v <;> decide)).mpr
      (Or.inr ⟨SimpleGraph.Iso.completeGraph (Fintype.equivFin (Fin 3))⟩)

/-! ### Erratum 4: Strongly Regular Equality Condition ($\lambda = \mu$) in Theorem 4.2 -/

/-- **Erratum 4 counterexample**: $C_5$ satisfies $2(m - H(C_5)) = 5 \ge |V(C_5)|$ and is a
connected non-complete strongly regular graph $\mathrm{SRG}(5, 2, 0, 1)$, yet because
$\lambda = 0 \ne 1 = \mu$, strict inequality holds in Theorem 4.2. -/
theorem erratum_srg_bound_equality_fails_C5 :
    (Fintype.card (Fin 5) : ℝ) ≤
        2 * (((SimpleGraph.cycleGraph 5).edgeFinset.card : ℝ) -
          harmonicIndex (SimpleGraph.cycleGraph 5)) ∧
      absEnergy (SimpleGraph.cycleGraph 5) ≠
        2 * absIndex (SimpleGraph.cycleGraph 5) / (Fintype.card (Fin 5) : ℝ) +
          Real.sqrt (((Fintype.card (Fin 5) : ℝ) - 1) *
            (2 * ((SimpleGraph.cycleGraph 5).edgeFinset.card : ℝ) -
              2 * harmonicIndex (SimpleGraph.cycleGraph 5) -
              4 * absIndex (SimpleGraph.cycleGraph 5) ^ 2 /
                (Fintype.card (Fin 5) : ℝ) ^ 2)) := by
  let C5 := SimpleGraph.cycleGraph 5
  have hedge : C5.edgeFinset.card = 5 := by decide
  have hharm : harmonicIndex C5 = 5 / 2 := by
    rw [harmonicIndex_eq_of_isRegularOfDegree C5 SimpleGraph.isSRGWith_cycleGraph_five.regular,
      hedge, harmonicWeight_self]
    norm_num
  have hcond : (Fintype.card (Fin 5) : ℝ) ≤ 2 * ((C5.edgeFinset.card : ℝ) - harmonicIndex C5) := by
    rw [Fintype.card_fin, hedge, hharm]; norm_num
  refine ⟨hcond, fun heq ↦ ?_⟩
  rcases (absEnergy_eq_srg_bound_iff C5 (Or.inr hcond)).mp heq with
    ⟨_, _, _, ⟨iso⟩⟩ | ⟨⟨iso⟩⟩ | ⟨_, _, _, _, hG⟩
  · have h01 : (pK2UnionqK1 _ _).Adj (iso 0) (iso 1) := iso.map_rel_iff.mpr (by decide)
    have h04 : (pK2UnionqK1 _ _).Adj (iso 0) (iso 4) := iso.map_rel_iff.mpr (by decide)
    have hne14 : iso 1 ≠ iso 4 := fun h ↦ by have := iso.injective h; contradiction
    rcases h0 : iso 0 with ⟨i, b⟩ | j <;>
      rcases h1 : iso 1 with ⟨i1, b1⟩ | j1 <;>
      rcases h4 : iso 4 with ⟨i4, b4⟩ | j4
    · rw [h0, h1, pK2UnionqK1_adj_inl_inl] at h01
      rw [h0, h4, pK2UnionqK1_adj_inl_inl] at h04
      rw [h1, h4] at hne14
      rcases h01 with ⟨hi1, hb1⟩; rcases h04 with ⟨hi4, hb4⟩
      subst hi1; subst hi4
      have : b1 = b4 := by fin_cases b <;> fin_cases b1 <;> fin_cases b4 <;> simp_all
      subst this; exact hne14 rfl
    all_goals simp_all
  · have hm : C5.edgeFinset.card =
        (⊤ : SimpleGraph (Fin (Fintype.card (Fin 5)))).edgeFinset.card :=
      (Set.toFinset_card C5.edgeSet).trans
        ((Fintype.card_congr iso.mapEdgeSet).trans (Set.toFinset_card _).symm)
    have htop : (⊤ : SimpleGraph (Fin (Fintype.card (Fin 5)))).edgeFinset.card = 10 := by decide
    omega
  · have h01 : C5.Adj 0 1 := by decide
    have hcn := hG.of_adj (0 : Fin 5) (1 : Fin 5) h01
    have hcn0 : Fintype.card (C5.commonNeighbors 0 1) = 0 := by decide
    omega

/-- **Non-vacuity witness for repaired Theorem 4.2**: $K_4 \square K_4$
(`SimpleGraph.squareGridGraph (Fin 4)`) is a connected non-complete strongly regular graph with
$\lambda = \mu = 2 > 0$ and $2(m - H(G)) \ge 16$, and attains exact equality in
`absEnergy_eq_srg_bound_iff`. -/
theorem squareGridGraph_fin_four_attains_srg_energy_bound :
    (Fintype.card (Fin 4 × Fin 4) : ℝ) ≤
        2 * (((SimpleGraph.squareGridGraph (Fin 4)).edgeFinset.card : ℝ) -
          harmonicIndex (SimpleGraph.squareGridGraph (Fin 4))) ∧
      absEnergy (SimpleGraph.squareGridGraph (Fin 4)) =
        2 * absIndex (SimpleGraph.squareGridGraph (Fin 4)) /
            (Fintype.card (Fin 4 × Fin 4) : ℝ) +
          Real.sqrt (((Fintype.card (Fin 4 × Fin 4) : ℝ) - 1) *
            (2 * ((SimpleGraph.squareGridGraph (Fin 4)).edgeFinset.card : ℝ) -
              2 * harmonicIndex (SimpleGraph.squareGridGraph (Fin 4)) -
              4 * absIndex (SimpleGraph.squareGridGraph (Fin 4)) ^ 2 /
                (Fintype.card (Fin 4 × Fin 4) : ℝ) ^ 2)) := by
  let G := SimpleGraph.squareGridGraph (Fin 4)
  have hsrg : G.IsSRGWith 16 6 2 2 := by
    simpa using SimpleGraph.isSRGWith_squareGridGraph (α := Fin 4) (by decide)
  have hedge : G.edgeFinset.card = 48 := by
    have hsum := G.sum_degrees_eq_twice_card_edges
    have hsum_deg : ∑ _v : Fin 4 × Fin 4, G.degree _v = 96 := by
      simp [hsrg.regular _]
    omega
  have hharm : harmonicIndex G = 8 := by
    rw [harmonicIndex_eq_of_isRegularOfDegree G hsrg.regular, hedge, harmonicWeight_self]
    norm_num
  have hcond : (Fintype.card (Fin 4 × Fin 4) : ℝ) ≤
      2 * ((G.edgeFinset.card : ℝ) - harmonicIndex G) := by
    rw [Fintype.card_prod, Fintype.card_fin, hedge, hharm]; norm_num
  refine ⟨hcond, (absEnergy_eq_srg_bound_iff G (Or.inr hcond)).mpr ?_⟩
  right; right
  exact ⟨6, 2, by decide, by decide, hsrg⟩

end Papers.arxiv_2409_03287
