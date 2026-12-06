module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xandru Mifsud, "Flip colouring of graphs II", arXiv:2401.02315, https://arxiv.org/abs/2401.02315.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2401_02315.GraphProducts
public import Papers.arxiv_2401_02315.PackingAndCayleyUnion
public import Papers.arxiv_2401_02315.TriangularDecomposition

/-!
# Prescribed Monochromatic Graphs and Flipping Intervals

Formalizes the constructive realization of flipping intervals $[b, b + q - 1]$ with consecutive
closed-neighbourhood differences equal to $1$ (Theorem 4.2 `flippingIntervalCorr`,
`sections/section4.tex:38` of `arXiv:2401.02315v3`), building monochromatic $(d, d + u)$-graphs
from Cartesian products of cliques (indexed by `greedyTriangular u`) and a balanced complete
bipartite graph $K_{r, r}$, and taking their indexed Cartesian product over `Fin q`. All
declarations live inside `namespace Papers.arxiv_2401_02315`.

## Main declarations

- **Clique-chain base graphs**: `cliqueChainGraph`, `cliqueChainGraph_def`,
  `cliqueChainLabeling`, `labelDegree_cliqueChainLabeling`,
  `openNbhdColorCount_cliqueChainLabeling`, `closedNbhdColorCount_cliqueChainLabeling`,
  `ncard_neighborSet_cliqueChainGraph`, `cliqueChainGraph_isRegularOfDegree`.
- **Prescribed monochromatic $(d, d + u)$-graphs**: `prescribedDegNbhdGraph`,
  `prescribedDegNbhdGraph_def`, `prescribedDegNbhdLabeling`, `prescribedDegNbhdVertex_nonempty`,
  `prescribedDegNbhdVertex_finite`, `labelDegree_prescribedDegNbhdLabeling`,
  `openNbhdColorCount_prescribedDegNbhdLabeling`,
  `closedNbhdColorCount_prescribedDegNbhdLabeling`,
  `ncard_neighborSet_prescribedDegNbhdGraph`, `prescribedDegNbhdGraph_isRegularOfDegree`.
- **Flipping-interval construction**: `flippingIntervalGraph`, `flippingIntervalGraph_def`,
  `flippingIntervalLabeling`, `labelDegree_flippingIntervalLabeling`,
  `closedNbhdColorCount_flippingIntervalLabeling`, `openNbhdColorCount_flippingIntervalLabeling`,
  `isFlipColoring_flippingIntervalLabeling`, `isFlipGraph_flippingIntervalGraph`,
  `flippingIntervalGraph_isRegularOfDegree`, `exists_flippingInterval_const_closedNbhd`,
  `flippingIntervalCorr`, `isFlipSeq_interval`.

## Source correspondence

Section 4.2 (`sections/section4.tex`) of `arXiv:2401.02315v3`:
- Monochromatic $(d, d + u)$-graphs via greedy triangular decomposition and $K_{r,r}$:
  `cliqueChainGraph`, `cliqueChainLabeling`, `prescribedDegNbhdGraph`,
  `prescribedDegNbhdLabeling`.
- Theorem 4.2 (`flippingIntervalCorr`, `sections/section4.tex:38`):
  `exists_flippingInterval_const_closedNbhd`, `flippingIntervalCorr`, `isFlipSeq_interval`.

-/

public section

namespace Papers.arxiv_2401_02315

open _root_.SimpleGraph

section Helpers

private lemma choose_two_succ (c : ℕ) : (c + 1).choose 2 = c.choose 2 + c := by
  simpa [Nat.choose_one_right, Nat.add_comm] using Nat.choose_succ_succ c 1

private lemma sum_univ_getElem_map (L : List ℕ) (f : ℕ → ℕ) :
    (∑ i : Fin L.length, f L[i]) = (L.map f).sum := by
  have hL : (List.ofFn fun i : Fin L.length ↦ L[i.1]) = L := List.ofFn_getElem
  conv_rhs => rw [← hL, List.map_ofFn, List.sum_ofFn]
  simp [Function.comp_apply]

private lemma rpow_three_div_two_eq_mul_sqrt {x : ℝ} (hx : 0 ≤ x) :
    x ^ ((3 : ℝ) / 2) = x * Real.sqrt x := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp [Real.zero_rpow (by norm_num : ((3 : ℝ) / 2) ≠ 0)]
  · have hsplit : ((3 : ℝ) / 2) = 1 + 1 / 2 := by norm_num
    rw [hsplit, Real.rpow_add hx_pos, Real.rpow_one, Real.sqrt_eq_rpow]

end Helpers

/-! ### 1. Clique-Chain Monochromatic Graphs -/

section CliqueChain

/-- The Cartesian product of complete graphs $K_{L_0 + 1} \square \dots \square K_{L_{m-1} + 1}$
indexed by a list `L : List ℕ`. -/
@[nolint defsWithUnderscore]
def cliqueChainGraph (L : List ℕ) :
    SimpleGraph (∀ i : Fin L.length, Fin (L[i] + 1)) :=
  piBoxProd (fun i ↦ (⊤ : SimpleGraph (Fin (L[i] + 1))))

lemma cliqueChainGraph_def (L : List ℕ) :
    cliqueChainGraph L = piBoxProd (fun i ↦ (⊤ : SimpleGraph (Fin (L[i] + 1)))) := by
  rfl

/-- Vertex type of `cliqueChainGraph L` is finite. -/
theorem cliqueChainVertex_finite (L : List ℕ) :
    Finite (∀ i : Fin L.length, Fin (L[i] + 1)) :=
  inferInstance

/-- Vertex type of `cliqueChainGraph L` is nonempty, since each factor `Fin (L[i] + 1)` is
nonempty. -/
theorem cliqueChainVertex_nonempty (L : List ℕ) :
    Nonempty (∀ i : Fin L.length, Fin (L[i] + 1)) :=
  ⟨fun i ↦ ⟨0, Nat.succ_pos L[i]⟩⟩

/-- Adjacency characterization in `cliqueChainGraph L`: two tuples differ at a single index. -/
theorem cliqueChainGraph_adj (L : List ℕ)
    {x y : ∀ i : Fin L.length, Fin (L[i] + 1)} :
    (cliqueChainGraph L).Adj x y ↔ ∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j := by
  rw [cliqueChainGraph_def, piBoxProd_adj]
  simp only [top_adj, ne_eq]

/-- The monochromatic `Fin 1`-edge coloring of `cliqueChainGraph L` using color `0`. -/
@[nolint defsWithUnderscore]
noncomputable def cliqueChainLabeling (L : List ℕ) :
    (cliqueChainGraph L).EdgeLabeling (Fin 1) :=
  piBoxProdLabeling
    (fun i ↦ monochromaticLabeling (⊤ : SimpleGraph (Fin (L[i] + 1))) (0 : Fin 1))

/-- Every vertex in `cliqueChainGraph L` has color-`c` degree equal to `L.sum` under
`cliqueChainLabeling L`. -/
theorem labelDegree_cliqueChainLabeling (L : List ℕ) (c : Fin 1)
    (v : ∀ i : Fin L.length, Fin (L[i] + 1)) :
    labelDegree (cliqueChainLabeling L) c v = L.sum := by
  fin_cases c
  change labelDegree
      (piBoxProdLabeling
        (fun i ↦ monochromaticLabeling (⊤ : SimpleGraph (Fin (L[i] + 1))) (0 : Fin 1)))
      0 v = L.sum
  rw [labelDegree_piBoxProdLabeling]
  simp_rw [labelDegree_monochromatic_top]
  exact (sum_univ_getElem_map L id).trans (by simp)

/-- Every vertex in `cliqueChainGraph L` has closed-neighborhood color-`c` count equal to
`L.sum + (L.map (fun a ↦ a.choose 2)).sum` under `cliqueChainLabeling L`. -/
theorem closedNbhdColorCount_cliqueChainLabeling (L : List ℕ)
    (v : ∀ i : Fin L.length, Fin (L[i] + 1)) (c : Fin 1) :
    closedNbhdColorCount (cliqueChainLabeling L) v c =
      L.sum + (L.map (fun a ↦ a.choose 2)).sum := by
  fin_cases c
  change closedNbhdColorCount
      (piBoxProdLabeling
        (fun i ↦ monochromaticLabeling (⊤ : SimpleGraph (Fin (L[i] + 1))) (0 : Fin 1)))
      v 0 = L.sum + (L.map (fun a ↦ a.choose 2)).sum
  rw [closedNbhdColorCount_piBoxProdLabeling]
  have hterm :
      (∑ i : Fin L.length,
        closedNbhdColorCount
          (monochromaticLabeling (⊤ : SimpleGraph (Fin (L[i] + 1))) (0 : Fin 1)) (v i) 0) =
      ∑ i : Fin L.length, (L[i] + L[i].choose 2) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [closedNbhdColorCount_monochromatic_top, choose_two_succ, Nat.add_comm]
  rw [hterm, Finset.sum_add_distrib]
  have h1 : (∑ i : Fin L.length, L[i]) = L.sum :=
    (sum_univ_getElem_map L id).trans (by simp)
  have h2 : (∑ i : Fin L.length, L[i].choose 2) = (L.map (fun a ↦ a.choose 2)).sum :=
    sum_univ_getElem_map L (fun a ↦ a.choose 2)
  rw [h1, h2]

/-- Every vertex in `cliqueChainGraph L` has open-neighborhood color-`c` count equal to
`(L.map (fun a ↦ a.choose 2)).sum` under `cliqueChainLabeling L`. -/
theorem openNbhdColorCount_cliqueChainLabeling (L : List ℕ)
    (v : ∀ i : Fin L.length, Fin (L[i] + 1)) (c : Fin 1) :
    openNbhdColorCount (cliqueChainLabeling L) v c =
      (L.map (fun a ↦ a.choose 2)).sum := by
  have h := closedNbhdColorCount_eq_labelDegree_add_openNbhdColorCount
    (cliqueChainLabeling L) v c
  rw [closedNbhdColorCount_cliqueChainLabeling, labelDegree_cliqueChainLabeling] at h
  omega

/-- Every vertex of `cliqueChainGraph L` has `L.sum` neighbors. -/
theorem ncard_neighborSet_cliqueChainGraph (L : List ℕ)
    (v : ∀ i : Fin L.length, Fin (L[i] + 1)) :
    ((cliqueChainGraph L).neighborSet v).ncard = L.sum := by
  rw [← sum_labelDegree_eq_degree (cliqueChainLabeling L) v, Fin.sum_univ_one]
  exact labelDegree_cliqueChainLabeling L 0 v

/-- `cliqueChainGraph L` is regular of degree `L.sum`. -/
theorem cliqueChainGraph_isRegularOfDegree (L : List ℕ) [(cliqueChainGraph L).LocallyFinite] :
    (cliqueChainGraph L).IsRegularOfDegree L.sum := by
  intro v
  rw [← (cliqueChainGraph L).ncard_neighborSet v]
  exact ncard_neighborSet_cliqueChainGraph L v

end CliqueChain

/-! ### 2. Prescribed Monochromatic `(d, d + u)`-Graphs -/

section PrescribedDegNbhd

/-- The Cartesian product of `cliqueChainGraph (greedyTriangular u)` and the balanced complete
bipartite graph $K_{r, r}$ with $r = d - \sum c_i$, realizing monochromatic degree `d` and
closed-neighborhood count `d + u` whenever `(greedyTriangular u).sum < d`. -/
@[nolint defsWithUnderscore]
def prescribedDegNbhdGraph (d u : ℕ) :
    SimpleGraph
      ((∀ i : Fin (greedyTriangular u).length, Fin ((greedyTriangular u)[i] + 1)) ×
        (Fin (d - (greedyTriangular u).sum) ⊕ Fin (d - (greedyTriangular u).sum))) :=
  cliqueChainGraph (greedyTriangular u) □
    completeBipartiteGraph
      (Fin (d - (greedyTriangular u).sum))
      (Fin (d - (greedyTriangular u).sum))

lemma prescribedDegNbhdGraph_def (d u : ℕ) :
    prescribedDegNbhdGraph d u =
      cliqueChainGraph (greedyTriangular u) □
        completeBipartiteGraph
          (Fin (d - (greedyTriangular u).sum))
          (Fin (d - (greedyTriangular u).sum)) := by
  rfl

/-- The monochromatic `Fin 1`-edge coloring of `prescribedDegNbhdGraph d u` using color `0`. -/
@[nolint defsWithUnderscore]
noncomputable def prescribedDegNbhdLabeling (d u : ℕ) :
    (prescribedDegNbhdGraph d u).EdgeLabeling (Fin 1) :=
  boxProdLabeling
    (cliqueChainLabeling (greedyTriangular u))
    (monochromaticLabeling
      (completeBipartiteGraph
        (Fin (d - (greedyTriangular u).sum))
        (Fin (d - (greedyTriangular u).sum)))
      0)

/-- The vertex type of `prescribedDegNbhdGraph d u` is finite. -/
theorem prescribedDegNbhdVertex_finite (d u : ℕ) :
    Finite
      ((∀ i : Fin (greedyTriangular u).length, Fin ((greedyTriangular u)[i] + 1)) ×
        (Fin (d - (greedyTriangular u).sum) ⊕ Fin (d - (greedyTriangular u).sum))) :=
  inferInstance

/-- The vertex type of `prescribedDegNbhdGraph d u` is nonempty whenever
`(greedyTriangular u).sum < d`. -/
theorem prescribedDegNbhdVertex_nonempty {d u : ℕ}
    (hsum : (greedyTriangular u).sum < d) :
    Nonempty
      ((∀ i : Fin (greedyTriangular u).length, Fin ((greedyTriangular u)[i] + 1)) ×
        (Fin (d - (greedyTriangular u).sum) ⊕ Fin (d - (greedyTriangular u).sum))) := by
  obtain ⟨v₁⟩ := cliqueChainVertex_nonempty (greedyTriangular u)
  exact ⟨(v₁, Sum.inl ⟨0, Nat.sub_pos_of_lt hsum⟩)⟩

/-- Every vertex of `prescribedDegNbhdGraph d u` has color-`0` degree equal to `d` when
`(greedyTriangular u).sum < d`. -/
theorem labelDegree_prescribedDegNbhdLabeling {d u : ℕ}
    (hsum : (greedyTriangular u).sum < d)
    (v : (∀ i : Fin (greedyTriangular u).length, Fin ((greedyTriangular u)[i] + 1)) ×
      (Fin (d - (greedyTriangular u).sum) ⊕ Fin (d - (greedyTriangular u).sum))) :
    labelDegree (prescribedDegNbhdLabeling d u) 0 v = d := by
  rcases v with ⟨v₁, v₂⟩
  change labelDegree
      (boxProdLabeling
        (cliqueChainLabeling (greedyTriangular u))
        (monochromaticLabeling
          (completeBipartiteGraph
            (Fin (d - (greedyTriangular u).sum))
            (Fin (d - (greedyTriangular u).sum)))
          0))
      0 (v₁, v₂) = d
  rw [labelDegree_boxProdLabeling, labelDegree_cliqueChainLabeling,
    labelDegree_monochromatic_completeBipartiteGraph]
  omega

/-- Every vertex of `prescribedDegNbhdGraph d u` has closed-neighborhood color-`0` count equal
to `d + u` when `(greedyTriangular u).sum < d`. -/
theorem closedNbhdColorCount_prescribedDegNbhdLabeling {d u : ℕ}
    (hsum : (greedyTriangular u).sum < d)
    (v : (∀ i : Fin (greedyTriangular u).length, Fin ((greedyTriangular u)[i] + 1)) ×
      (Fin (d - (greedyTriangular u).sum) ⊕ Fin (d - (greedyTriangular u).sum))) :
    closedNbhdColorCount (prescribedDegNbhdLabeling d u) v 0 = d + u := by
  rcases v with ⟨v₁, v₂⟩
  change closedNbhdColorCount
      (boxProdLabeling
        (cliqueChainLabeling (greedyTriangular u))
        (monochromaticLabeling
          (completeBipartiteGraph
            (Fin (d - (greedyTriangular u).sum))
            (Fin (d - (greedyTriangular u).sum)))
          0))
      (v₁, v₂) 0 = d + u
  rw [closedNbhdColorCount_boxProdLabeling, closedNbhdColorCount_cliqueChainLabeling,
    closedNbhdColorCount_monochromatic_completeBipartiteGraph, sum_choose_greedyTriangular]
  omega

/-- Every vertex of `prescribedDegNbhdGraph d u` has open-neighborhood color-`0` count equal
to `u` when `(greedyTriangular u).sum < d`. -/
theorem openNbhdColorCount_prescribedDegNbhdLabeling {d u : ℕ}
    (hsum : (greedyTriangular u).sum < d)
    (v : (∀ i : Fin (greedyTriangular u).length, Fin ((greedyTriangular u)[i] + 1)) ×
      (Fin (d - (greedyTriangular u).sum) ⊕ Fin (d - (greedyTriangular u).sum))) :
    openNbhdColorCount (prescribedDegNbhdLabeling d u) v 0 = u := by
  have h := closedNbhdColorCount_eq_labelDegree_add_openNbhdColorCount
    (prescribedDegNbhdLabeling d u) v 0
  rw [closedNbhdColorCount_prescribedDegNbhdLabeling hsum,
    labelDegree_prescribedDegNbhdLabeling hsum] at h
  omega

/-- Every vertex of `prescribedDegNbhdGraph d u` has `d` neighbors when
`(greedyTriangular u).sum < d`. -/
theorem ncard_neighborSet_prescribedDegNbhdGraph {d u : ℕ}
    (hsum : (greedyTriangular u).sum < d)
    (v : (∀ i : Fin (greedyTriangular u).length, Fin ((greedyTriangular u)[i] + 1)) ×
      (Fin (d - (greedyTriangular u).sum) ⊕ Fin (d - (greedyTriangular u).sum))) :
    ((prescribedDegNbhdGraph d u).neighborSet v).ncard = d := by
  rw [← sum_labelDegree_eq_degree (prescribedDegNbhdLabeling d u) v, Fin.sum_univ_one]
  exact labelDegree_prescribedDegNbhdLabeling hsum v

/-- `prescribedDegNbhdGraph d u` is regular of degree `d` when `(greedyTriangular u).sum < d`. -/
theorem prescribedDegNbhdGraph_isRegularOfDegree {d u : ℕ}
    (hsum : (greedyTriangular u).sum < d)
    [(prescribedDegNbhdGraph d u).LocallyFinite] :
    (prescribedDegNbhdGraph d u).IsRegularOfDegree d := by
  intro v
  rw [← (prescribedDegNbhdGraph d u).ncard_neighborSet v]
  exact ncard_neighborSet_prescribedDegNbhdGraph hsum v

end PrescribedDegNbhd

/-! ### 3. Product Flipping-Interval Graph for `[b, b + q - 1]` -/

section FlippingInterval

private lemma greedyTriangular_sum_lt_intervalDeg {q b : ℕ} (hb : 101 ≤ b)
    (hle : q - 1 ≤ Nat.floor (((b : ℝ) ^ 2 - 10 * (b : ℝ) ^ ((3 : ℝ) / 2)) / 4))
    (j : Fin q) :
    (greedyTriangular (2 * (q - 1 - j.1))).sum < b + j.1 := by
  have hbR : (101 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hb0 : (0 : ℝ) ≤ (b : ℝ) := by linarith
  set sb := Real.sqrt (b : ℝ)
  have hsb0 : 0 ≤ sb := Real.sqrt_nonneg _
  have hsb_sq : sb ^ 2 = (b : ℝ) := Real.sq_sqrt hb0
  have hsb10_le : 10 * sb ≤ (b : ℝ) := by
    have hsq : (10 * sb) ^ 2 ≤ (b : ℝ) ^ 2 := by
      calc
        (10 * sb) ^ 2 = 100 * sb ^ 2 := by ring
        _ = 100 * (b : ℝ) := by rw [hsb_sq]
        _ ≤ (b : ℝ) * (b : ℝ) := mul_le_mul_of_nonneg_right (by linarith) hb0
        _ = (b : ℝ) ^ 2 := by ring
    nlinarith
  have hrpow : (b : ℝ) ^ ((3 : ℝ) / 2) = (b : ℝ) * sb :=
    rpow_three_div_two_eq_mul_sqrt hb0
  have hnonneg : 0 ≤ ((b : ℝ) ^ 2 - 10 * (b : ℝ) ^ ((3 : ℝ) / 2)) / 4 := by
    rw [hrpow]
    have hmul : 10 * (b : ℝ) * sb ≤ (b : ℝ) ^ 2 := by
      calc
        10 * (b : ℝ) * sb = (b : ℝ) * (10 * sb) := by ring
        _ ≤ (b : ℝ) * (b : ℝ) := mul_le_mul_of_nonneg_left hsb10_le hb0
        _ = (b : ℝ) ^ 2 := by ring
    linarith
  have hfloor : ((q - 1 : ℕ) : ℝ) ≤ ((b : ℝ) ^ 2 - 10 * (b : ℝ) ^ ((3 : ℝ) / 2)) / 4 :=
    (Nat.cast_le.mpr hle).trans (Nat.floor_le hnonneg)
  have hle_nat : 2 * (q - 1 - j.1) ≤ 2 * (q - 1) := by omega
  have hle_real : ((2 * (q - 1 - j.1) : ℕ) : ℝ) ≤ 2 * ((q - 1 : ℕ) : ℝ) := by
    calc
      ((2 * (q - 1 - j.1) : ℕ) : ℝ) ≤ ((2 * (q - 1) : ℕ) : ℝ) := by exact_mod_cast hle_nat
      _ = 2 * ((q - 1 : ℕ) : ℝ) := by norm_num
  have hbound :
      (2 : ℝ) * ((2 * (q - 1 - j.1) : ℕ) : ℝ) ≤
        (b : ℝ) ^ 2 - 10 * (b : ℝ) ^ ((3 : ℝ) / 2) := by
    linarith
  have hlt := greedyTriangular_sum_lt_of_bound hb hbound
  omega

/-- The indexed Cartesian product of the monochromatic `(b + j, b + 2q - 2 - j)`-graphs over
`j : Fin q`, realizing the flipping interval `[b, b + q - 1]`. -/
@[nolint defsWithUnderscore]
def flippingIntervalGraph (q b : ℕ) :
    SimpleGraph
      (∀ j : Fin q,
        (∀ i : Fin (greedyTriangular (2 * (q - 1 - j.1))).length,
          Fin ((greedyTriangular (2 * (q - 1 - j.1)))[i] + 1)) ×
          (Fin ((b + j.1) - (greedyTriangular (2 * (q - 1 - j.1))).sum) ⊕
            Fin ((b + j.1) - (greedyTriangular (2 * (q - 1 - j.1))).sum))) :=
  piBoxProd fun j : Fin q ↦ prescribedDegNbhdGraph (b + j.1) (2 * (q - 1 - j.1))

lemma flippingIntervalGraph_def (q b : ℕ) :
    flippingIntervalGraph q b =
      piBoxProd fun j : Fin q ↦ prescribedDegNbhdGraph (b + j.1) (2 * (q - 1 - j.1)) := by
  rfl

/-- The `Fin q`-edge coloring of `flippingIntervalGraph q b` obtained by lifting the
monochromatic coloring of each coordinate factor `j : Fin q` to color `j`. -/
@[nolint defsWithUnderscore]
noncomputable def flippingIntervalLabeling (q b : ℕ) :
    (flippingIntervalGraph q b).EdgeLabeling (Fin q) :=
  piBoxProdLabeling fun j : Fin q ↦
    (prescribedDegNbhdLabeling (b + j.1) (2 * (q - 1 - j.1))).compRight
      (fun (_ : Fin 1) ↦ j)

/-- The vertex type of `flippingIntervalGraph q b` is finite. -/
theorem flippingIntervalVertex_finite (q b : ℕ) :
    Finite
      (∀ j : Fin q,
        (∀ i : Fin (greedyTriangular (2 * (q - 1 - j.1))).length,
          Fin ((greedyTriangular (2 * (q - 1 - j.1)))[i] + 1)) ×
          (Fin ((b + j.1) - (greedyTriangular (2 * (q - 1 - j.1))).sum) ⊕
            Fin ((b + j.1) - (greedyTriangular (2 * (q - 1 - j.1))).sum))) :=
  inferInstance

/-- The vertex type of `flippingIntervalGraph q b` is nonempty under the interval hypothesis. -/
theorem flippingIntervalVertex_nonempty {q b : ℕ} (hb : 101 ≤ b)
    (hle : q - 1 ≤ Nat.floor (((b : ℝ) ^ 2 - 10 * (b : ℝ) ^ ((3 : ℝ) / 2)) / 4)) :
    Nonempty
      (∀ j : Fin q,
        (∀ i : Fin (greedyTriangular (2 * (q - 1 - j.1))).length,
          Fin ((greedyTriangular (2 * (q - 1 - j.1)))[i] + 1)) ×
          (Fin ((b + j.1) - (greedyTriangular (2 * (q - 1 - j.1))).sum) ⊕
            Fin ((b + j.1) - (greedyTriangular (2 * (q - 1 - j.1))).sum))) :=
  ⟨fun j ↦ Classical.choice
    (prescribedDegNbhdVertex_nonempty (greedyTriangular_sum_lt_intervalDeg hb hle j))⟩

private lemma const_finOne_injective {q : ℕ} (j : Fin q) :
    Function.Injective (fun (_ : Fin 1) ↦ j) :=
  fun _ _ _ ↦ Subsingleton.elim _ _

private lemma notMem_range_const_finOne {q : ℕ} {j c : Fin q} (hjc : j ≠ c) :
    c ∉ Set.range (fun (_ : Fin 1) ↦ j) := by
  rintro ⟨_, rfl⟩
  exact hjc rfl

/-- Every vertex in `flippingIntervalGraph q b` has color-`c` degree equal to `b + c.1`. -/
theorem labelDegree_flippingIntervalLabeling {q b : ℕ} (hb : 101 ≤ b)
    (hle : q - 1 ≤ Nat.floor (((b : ℝ) ^ 2 - 10 * (b : ℝ) ^ ((3 : ℝ) / 2)) / 4))
    (c : Fin q)
    (v : ∀ j : Fin q,
      (∀ i : Fin (greedyTriangular (2 * (q - 1 - j.1))).length,
        Fin ((greedyTriangular (2 * (q - 1 - j.1)))[i] + 1)) ×
        (Fin ((b + j.1) - (greedyTriangular (2 * (q - 1 - j.1))).sum) ⊕
          Fin ((b + j.1) - (greedyTriangular (2 * (q - 1 - j.1))).sum))) :
    labelDegree (flippingIntervalLabeling q b) c v = b + c.1 := by
  change labelDegree
      (piBoxProdLabeling fun j : Fin q ↦
        (prescribedDegNbhdLabeling (b + j.1) (2 * (q - 1 - j.1))).compRight
          (fun (_ : Fin 1) ↦ j))
      c v = b + c.1
  rw [labelDegree_piBoxProdLabeling]
  rw [Finset.sum_eq_single c]
  · have hcomp := labelDegree_compRight_injective
      (prescribedDegNbhdLabeling (b + c.1) (2 * (q - 1 - c.1)))
      (const_finOne_injective c) 0 (v c)
    change labelDegree
        ((prescribedDegNbhdLabeling (b + c.1) (2 * (q - 1 - c.1))).compRight
          (fun (_ : Fin 1) ↦ c)) c (v c) = _
    rw [hcomp]
    exact labelDegree_prescribedDegNbhdLabeling
      (greedyTriangular_sum_lt_intervalDeg hb hle c) (v c)
  · intro j _ hjc
    exact labelDegree_compRight_of_notMem_range
      (prescribedDegNbhdLabeling (b + j.1) (2 * (q - 1 - j.1)))
      (notMem_range_const_finOne hjc) (v j)
  · intro hc
    exact absurd (Finset.mem_univ c) hc

/-- Every vertex in `flippingIntervalGraph q b` has closed-neighborhood color-`c` count equal
to `b + 2 * q - 2 - c.1`. -/
theorem closedNbhdColorCount_flippingIntervalLabeling {q b : ℕ} (hq : 1 < q) (hb : 101 ≤ b)
    (hle : q - 1 ≤ Nat.floor (((b : ℝ) ^ 2 - 10 * (b : ℝ) ^ ((3 : ℝ) / 2)) / 4))
    (v : ∀ j : Fin q,
      (∀ i : Fin (greedyTriangular (2 * (q - 1 - j.1))).length,
        Fin ((greedyTriangular (2 * (q - 1 - j.1)))[i] + 1)) ×
        (Fin ((b + j.1) - (greedyTriangular (2 * (q - 1 - j.1))).sum) ⊕
          Fin ((b + j.1) - (greedyTriangular (2 * (q - 1 - j.1))).sum)))
    (c : Fin q) :
    closedNbhdColorCount (flippingIntervalLabeling q b) v c = b + 2 * q - 2 - c.1 := by
  change closedNbhdColorCount
      (piBoxProdLabeling fun j : Fin q ↦
        (prescribedDegNbhdLabeling (b + j.1) (2 * (q - 1 - j.1))).compRight
          (fun (_ : Fin 1) ↦ j))
      v c = b + 2 * q - 2 - c.1
  rw [closedNbhdColorCount_piBoxProdLabeling]
  rw [Finset.sum_eq_single c]
  · have hcomp := closedNbhdColorCount_compRight_injective
      (prescribedDegNbhdLabeling (b + c.1) (2 * (q - 1 - c.1)))
      (const_finOne_injective c) (v c) 0
    change closedNbhdColorCount
        ((prescribedDegNbhdLabeling (b + c.1) (2 * (q - 1 - c.1))).compRight
          (fun (_ : Fin 1) ↦ c)) (v c) c = _
    rw [hcomp, closedNbhdColorCount_prescribedDegNbhdLabeling
      (greedyTriangular_sum_lt_intervalDeg hb hle c) (v c)]
    have hcq : c.1 < q := c.2
    omega
  · intro j _ hjc
    exact closedNbhdColorCount_compRight_of_notMem_range
      (prescribedDegNbhdLabeling (b + j.1) (2 * (q - 1 - j.1)))
      (notMem_range_const_finOne hjc) (v j)
  · intro hc
    exact absurd (Finset.mem_univ c) hc

/-- Every vertex in `flippingIntervalGraph q b` has open-neighborhood color-`c` count equal to
`2 * (q - 1 - c.1)`. -/
theorem openNbhdColorCount_flippingIntervalLabeling {q b : ℕ} (hq : 1 < q) (hb : 101 ≤ b)
    (hle : q - 1 ≤ Nat.floor (((b : ℝ) ^ 2 - 10 * (b : ℝ) ^ ((3 : ℝ) / 2)) / 4))
    (v : ∀ j : Fin q,
      (∀ i : Fin (greedyTriangular (2 * (q - 1 - j.1))).length,
        Fin ((greedyTriangular (2 * (q - 1 - j.1)))[i] + 1)) ×
        (Fin ((b + j.1) - (greedyTriangular (2 * (q - 1 - j.1))).sum) ⊕
          Fin ((b + j.1) - (greedyTriangular (2 * (q - 1 - j.1))).sum)))
    (c : Fin q) :
    openNbhdColorCount (flippingIntervalLabeling q b) v c = 2 * (q - 1 - c.1) := by
  have h := closedNbhdColorCount_eq_labelDegree_add_openNbhdColorCount
    (flippingIntervalLabeling q b) v c
  rw [closedNbhdColorCount_flippingIntervalLabeling hq hb hle v c,
    labelDegree_flippingIntervalLabeling hb hle c v] at h
  have hcq : c.1 < q := c.2
  omega

/-- `flippingIntervalLabeling q b` is a flip coloring for the degree sequence
`fun j : Fin q ↦ b + j.1`. -/
theorem isFlipColoring_flippingIntervalLabeling {q b : ℕ} (hq : 1 < q) (hb : 101 ≤ b)
    (hle : q - 1 ≤ Nat.floor (((b : ℝ) ^ 2 - 10 * (b : ℝ) ^ ((3 : ℝ) / 2)) / 4)) :
    IsFlipColoring (flippingIntervalLabeling q b) (fun j : Fin q ↦ b + j.1) := by
  rw [isFlipColoring_iff]
  refine ⟨fun c v ↦ labelDegree_flippingIntervalLabeling hb hle c v, fun v i j hij ↦ ?_⟩
  change closedNbhdColorCount (flippingIntervalLabeling q b) v j <
    closedNbhdColorCount (flippingIntervalLabeling q b) v i
  rw [closedNbhdColorCount_flippingIntervalLabeling hq hb hle v j,
    closedNbhdColorCount_flippingIntervalLabeling hq hb hle v i]
  have hij' : i.1 < j.1 := hij
  have hjq : j.1 < q := j.2
  omega

/-- `flippingIntervalGraph q b` is a `(fun j : Fin q ↦ b + j.1)`-flip graph. -/
theorem isFlipGraph_flippingIntervalGraph {q b : ℕ} (hq : 1 < q) (hb : 101 ≤ b)
    (hle : q - 1 ≤ Nat.floor (((b : ℝ) ^ 2 - 10 * (b : ℝ) ^ ((3 : ℝ) / 2)) / 4)) :
    IsFlipGraph (flippingIntervalGraph q b) (fun j : Fin q ↦ b + j.1) := by
  rw [isFlipGraph_iff]
  refine ⟨by omega, fun i j hij ↦ Nat.add_lt_add_left hij b,
    fun j ↦ by omega, flippingIntervalVertex_finite q b,
    flippingIntervalVertex_nonempty hb hle,
    flippingIntervalLabeling q b,
    isFlipColoring_flippingIntervalLabeling hq hb hle⟩

/-- `flippingIntervalGraph q b` is regular of degree `∑ j : Fin q, (b + j.1)`. -/
theorem flippingIntervalGraph_isRegularOfDegree {q b : ℕ} (hq : 1 < q) (hb : 101 ≤ b)
    (hle : q - 1 ≤ Nat.floor (((b : ℝ) ^ 2 - 10 * (b : ℝ) ^ ((3 : ℝ) / 2)) / 4))
    [(flippingIntervalGraph q b).LocallyFinite] :
    (flippingIntervalGraph q b).IsRegularOfDegree (∑ j : Fin q, (b + j.1)) :=
  (isFlipGraph_flippingIntervalGraph hq hb hle).isRegularOfDegree

/-- Existence of a `[b, b + q - 1]`-flip graph whose closed-neighborhood color counts
`D : Fin q → ℕ` are vertex-independent, decrease by steps of `1`, and satisfy `b ≤ D (q - 1)`. -/
theorem exists_flippingInterval_const_closedNbhd {q b : ℕ} (hq : 1 < q) (hb : 101 ≤ b)
    (hle : q - 1 ≤ Nat.floor (((b : ℝ) ^ 2 - 10 * (b : ℝ) ^ ((3 : ℝ) / 2)) / 4)) :
    ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (G : SimpleGraph V)
      (C : G.EdgeLabeling (Fin q)) (D : Fin q → ℕ),
      IsFlipGraph G (fun j : Fin q ↦ b + j.1) ∧
        IsFlipColoring C (fun j : Fin q ↦ b + j.1) ∧
        (∀ v j, closedNbhdColorCount C v j = D j) ∧
        (∀ (j : Fin q) (hj : j.1 + 1 < q), D j - D ⟨j.1 + 1, hj⟩ = 1) ∧
        b ≤ D ⟨q - 1, Nat.sub_lt (lt_trans Nat.zero_lt_one hq) Nat.zero_lt_one⟩ := by
  let V := ∀ j : Fin q,
    (∀ i : Fin (greedyTriangular (2 * (q - 1 - j.1))).length,
      Fin ((greedyTriangular (2 * (q - 1 - j.1)))[i] + 1)) ×
      (Fin ((b + j.1) - (greedyTriangular (2 * (q - 1 - j.1))).sum) ⊕
        Fin ((b + j.1) - (greedyTriangular (2 * (q - 1 - j.1))).sum))
  have hfin : Fintype V := inferInstance
  have hne : Nonempty V := flippingIntervalVertex_nonempty hb hle
  let D : Fin q → ℕ := fun j ↦ b + 2 * q - 2 - j.1
  refine ⟨V, hfin, hne, flippingIntervalGraph q b, flippingIntervalLabeling q b, D,
    isFlipGraph_flippingIntervalGraph hq hb hle,
    isFlipColoring_flippingIntervalLabeling hq hb hle,
    fun v j ↦ closedNbhdColorCount_flippingIntervalLabeling hq hb hle v j,
    fun j hj ↦ ?_, ?_⟩
  · dsimp only [D]
    omega
  · dsimp only [D]
    omega

/-- Realization of the flipping interval `[b, b + q - 1]` by a `q`-flip graph whose
closed-neighborhood color counts have consecutive differences equal to `1`. -/
theorem flippingIntervalCorr {q b : ℕ} (hq : 1 < q) (hb : 101 ≤ b)
    (hle : q - 1 ≤ Nat.floor (((b : ℝ) ^ 2 - 10 * (b : ℝ) ^ ((3 : ℝ) / 2)) / 4)) :
    ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (G : SimpleGraph V)
      (C : G.EdgeLabeling (Fin q)),
      IsFlipGraph G (fun j : Fin q ↦ b + j.1) ∧
        IsFlipColoring C (fun j : Fin q ↦ b + j.1) ∧
        ∀ (v : V) (j : Fin q) (hj : j.1 + 1 < q),
          closedNbhdColorCount C v j - closedNbhdColorCount C v ⟨j.1 + 1, hj⟩ = 1 := by
  obtain ⟨V, hft, hne, G, C, D, hG, hC, hconst, hdiff, _⟩ :=
    exists_flippingInterval_const_closedNbhd hq hb hle
  refine ⟨V, hft, hne, G, C, hG, hC, fun v j hj ↦ ?_⟩
  rw [hconst v j, hconst v ⟨j.1 + 1, hj⟩]
  exact hdiff j hj

/-- Under the interval threshold `q - 1 ≤ ⌊(b ^ 2 - 10 * b ^ (3 / 2)) / 4⌋` with `1 < q` and
`101 ≤ b`, the interval sequence `b, b + 1, ..., b + q - 1` is a `q`-flip sequence. -/
theorem isFlipSeq_interval {q b : ℕ} (hq : 1 < q) (hb : 101 ≤ b)
    (hle : q - 1 ≤ Nat.floor (((b : ℝ) ^ 2 - 10 * (b : ℝ) ^ ((3 : ℝ) / 2)) / 4)) :
    IsFlipSeq (fun j : Fin q ↦ b + j.1) := by
  obtain ⟨V, _, _, G, _, hG, _⟩ := flippingIntervalCorr hq hb hle
  exact IsFlipSeq.of_isFlipGraph hG

end FlippingInterval

end Papers.arxiv_2401_02315
