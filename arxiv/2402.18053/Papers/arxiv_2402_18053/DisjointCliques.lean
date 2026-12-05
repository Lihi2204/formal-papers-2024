module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jürgen Kritschgau, tahda queer, Cyrus
   Young, Wohua Zhou, "Note on vertex disjoint rainbow triangles in edge-colored graphs",
   arXiv:2402.18053, https://arxiv.org/abs/2402.18053. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.EdgeColoring.AntiRamseyClique
public import Papers.arxiv_2402_18053.Defs

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Vertex-Disjoint Rainbow Cliques via Edge-Plus-Color Induction

This module formalizes Section 1's cited anti-Ramsey thresholds and Section 3 of
`arXiv:2402.18053` (Kritschgau, queer, Young, Zhou), proved under standard Lean axioms.

## Main declarations

- Section 1 cited edge-plus-color thresholds and anti-Ramsey identities:
  - `hasProperMK3_one_of_turan_lt`: `n ^ 2 / 4 < #C.colorFinset` forces a proper `1K₃`.
  - `liNingXuZhang_triangle`: `(n + 1).choose 2 ≤ e(G) + c(G)` forces a proper `1K₃`.
  - `xuHuWangZhang_clique`: `n.choose 2 + turanNumber n (k - 2) + 2 ≤ e(G) + c(G)` forces a
    rainbow `K_k` (`4 ≤ k ≤ n`).
  - `xuHuWangZhang_rainbowNumber`: `n.choose 2 + rainbowNumber K_n K_k ≤ e(G) + c(G)` forces a
    rainbow `K_k` (`3 ≤ k ≤ n`).
  - `antiRamsey_k_sub_eq`: `rainbowNumber K_{n - k(m - 1)} K_k = t_{n - k(m - 1), k - 2} + 2` for
    `4 ≤ k`, `1 ≤ m`, `k * m ≤ n`.
  - `antiRamsey_k3_sub_counterexample` and `antiRamsey_k3_sub_eq`: counterexample and repaired
    formula for `k = 3`.
- Section 3 threshold, clique removal bound, and induction theorem:
  - `disjointCliqueThreshold` (`f(k, m, n)`), with `disjointCliqueThreshold_def`,
    `disjointCliqueThreshold_one`, `disjointCliqueThreshold_step`, and
    `choose_add_rainbowNumber_le_disjointCliqueThreshold`.
  - `edge_loss_le_of_isNClique` and `edge_add_color_loss_le_of_isNClique`: upper bounds on edges
    and edges plus colors lost upon removing a `k`-clique.
  - `hasVertexDisjointRainbowCliques_of_disjointCliqueThreshold_le` and its `k = 3`
    specialization `hasProperMK3_of_disjointCliqueThreshold_le`.
- Joint non-vacuity witness: `exists_disjointCliqueThreshold_witness_fin_six` (`k = 3, m = 2,
  n = 6`).

## Source correspondence

Corresponds to Section 1 and Section 3 of `arXiv:2402.18053`:
- Turán triangle remark (`hasProperMK3_one_of_turan_lt`), `\label{thm: m=1}`
  (`liNingXuZhang_triangle`), `\label{thm:cliques}` (`xuHuWangZhang_clique`),
  `\label{cor:cliques}` (`xuHuWangZhang_rainbowNumber`), and Erdős–Simonovits–Sós
  (`antiRamsey_k_sub_eq`, `antiRamsey_k3_sub_eq`).
- Section 3 threshold `f(k, m, n)` (`disjointCliqueThreshold`), the clique-removal Claim
  (`edge_loss_le_of_isNClique`, `edge_add_color_loss_le_of_isNClique`), and
  `\label{thm:main1}` (`hasVertexDisjointRainbowCliques_of_disjointCliqueThreshold_le`).

## Formalization notes

- In Section 1 of `arXiv:2402.18053` (`paper.tex`, line 326), the summary of anti-Ramsey numbers
  on `n - k(m - 1)` vertices writes `rb(K_{n - 3(m - 1)}, K_3) = n`. Under the standing
  conditions `m ≥ 1` and `n ≥ 3m`, the actual value is `n - 3(m - 1)` (`antiRamsey_k3_sub_eq`),
  which equals `n` only when `m = 1`. At `(m, n) = (2, 6)` (`antiRamsey_k3_sub_counterexample`),
  `rb(K_{6 - 3(2 - 1)}, K_3) = rb(K_3, K_3) = 3 ≠ 6`.
-/

@[expose] public section

open Finset SimpleGraph

namespace Papers.arxiv_2402_18053

section Section1Cited

/-- Turán triangle criterion: any edge-colored graph on `n` vertices using strictly more than
`n ^ 2 / 4` colors admits a proper `1K₃` (a rainbow triangle). -/
theorem hasProperMK3_one_of_turan_lt {V K : Type*} {G : SimpleGraph V} [Fintype V]
    [Fintype G.edgeSet] [DecidableEq K] (C : G.EdgeLabeling K)
    (hlt : (Fintype.card V) ^ 2 / 4 < #C.colorFinset) : HasProperMK3 C 1 := by
  classical
  let eOf : {r : K // r ∈ C.colorFinset} → G.edgeSet := fun r ↦
    Classical.choose (EdgeLabeling.mem_colorFinset_iff_exists.mp r.2)
  have heOf_col : ∀ r : {r : K // r ∈ C.colorFinset}, C (eOf r) = r.1 := fun r ↦
    Classical.choose_spec (EdgeLabeling.mem_colorFinset_iff_exists.mp r.2)
  have heOf_inj : Function.Injective eOf := by
    intro r₁ r₂ h
    exact Subtype.ext (by rw [← heOf_col r₁, ← heOf_col r₂, h])
  let E : Finset (Sym2 V) := C.colorFinset.attach.image fun r ↦ (eOf r).1
  have hE_card : #E = #C.colorFinset := by
    have hinj : Function.Injective fun r : {r : K // r ∈ C.colorFinset} ↦ (eOf r).1 :=
      Subtype.val_injective.comp heOf_inj
    rw [Finset.card_image_of_injective _ hinj, Finset.card_attach]
  let H : SimpleGraph V := SimpleGraph.fromEdgeSet (E : Set (Sym2 V))
  have hHG : H ≤ G := by
    intro u v huv
    rw [SimpleGraph.fromEdgeSet_adj] at huv
    obtain ⟨hmem, _⟩ := huv
    rw [Finset.mem_coe, Finset.mem_image] at hmem
    obtain ⟨r, _, hr⟩ := hmem
    have hadj : s(u, v) ∈ G.edgeSet := hr ▸ (eOf r).2
    exact (SimpleGraph.mem_edgeSet G).mp hadj
  have hH_edge : H.edgeFinset = E := by
    ext x
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff, Finset.mem_coe]
    refine ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, ?_⟩⟩
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx
    exact G.not_isDiag_of_mem_edgeSet (eOf r).2
  have hH_gt : turanNumber (Fintype.card V) 2 < #H.edgeFinset := by
    rw [turanNumber_two, hH_edge, hE_card]
    exact hlt
  have hnot_cf : ¬ H.CliqueFree 3 := by
    intro hcf
    have hle : #H.edgeFinset ≤ turanNumber (Fintype.card V) 2 := by
      convert hcf.card_edgeFinset_le
    omega
  let emb : (⊤ : SimpleGraph (Fin 3)) ↪g H := H.topEmbeddingOfNotCliqueFree hnot_cf
  let C' : H.EdgeLabeling K := C.pullback (SimpleGraph.Hom.ofLE hHG)
  have hC'_rb : Function.Injective C' := by
    intro e₁ e₂ hcol
    have he1_mem : e₁.1 ∈ E := by
      rw [← hH_edge, SimpleGraph.mem_edgeFinset]
      exact e₁.2
    have he2_mem : e₂.1 ∈ E := by
      rw [← hH_edge, SimpleGraph.mem_edgeFinset]
      exact e₂.2
    obtain ⟨r₁, _, hr₁⟩ := Finset.mem_image.mp he1_mem
    obtain ⟨r₂, _, hr₂⟩ := Finset.mem_image.mp he2_mem
    have hm₁ : (SimpleGraph.Hom.ofLE hHG).mapEdgeSet e₁ = eOf r₁ :=
      Subtype.ext (by simp [SimpleGraph.Hom.mapEdgeSet_coe, hr₁])
    have hm₂ : (SimpleGraph.Hom.ofLE hHG).mapEdgeSet e₂ = eOf r₂ :=
      Subtype.ext (by simp [SimpleGraph.Hom.mapEdgeSet_coe, hr₂])
    have hreq : r₁.1 = r₂.1 := by
      rw [← heOf_col r₁, ← heOf_col r₂, ← hm₁, ← hm₂]
      exact hcol
    have hr_eq : r₁ = r₂ := Subtype.ext hreq
    exact Subtype.ext (by rw [← hr₁, ← hr₂, hr_eq])
  have hrb' : C'.HasRainbowClique 3 :=
    ⟨emb.toHom.toCopy emb.injective,
      hC'_rb.comp (SimpleGraph.Hom.mapEdgeSet.injective _ emb.injective)⟩
  exact hasProperMK3_one_iff.mpr (EdgeLabeling.HasRainbowSubgraph.mono_graph hHG hrb')

/-- **Li–Ning–Xu–Zhang (2014)**: for any finite graph `G` with `0 < Fintype.card V` and any edge
labeling `C`, `(Fintype.card V + 1).choose 2 ≤ #G.edgeFinset + #C.colorFinset` forces a proper
`1K₃`. -/
theorem liNingXuZhang_triangle {V K : Type*} {G : SimpleGraph V} [Fintype V]
    [Fintype G.edgeSet] [DecidableEq K] (C : G.EdgeLabeling K)
    (hpos : 0 < Fintype.card V)
    (hle : (Fintype.card V + 1).choose 2 ≤ #G.edgeFinset + #C.colorFinset) :
    HasProperMK3 C 1 :=
  hasProperMK3_one_iff.mpr (C.hasRainbowClique_three_of_choose_le hpos hle)

/-- **Xu–Hu–Wang–Zhang (2016)** Turán threshold: for `4 ≤ k ≤ Fintype.card V`, any graph `G`
on `V` and edge labeling `C` with `(Fintype.card V).choose 2 + turanNumber (Fintype.card V)
(k - 2) + 2 ≤ #G.edgeFinset + #C.colorFinset` admits a rainbow `k`-clique. -/
theorem xuHuWangZhang_clique {V K : Type*} {G : SimpleGraph V} [Fintype V]
    [Fintype G.edgeSet] [DecidableEq K] (C : G.EdgeLabeling K) {k : ℕ}
    (hk : 4 ≤ k) (hkn : k ≤ Fintype.card V)
    (hle : (Fintype.card V).choose 2 + turanNumber (Fintype.card V) (k - 2) + 2 ≤
      #G.edgeFinset + #C.colorFinset) :
    HasVertexDisjointRainbowCliques C 1 k :=
  hasVertexDisjointRainbowCliques_one_iff.mpr (C.hasRainbowClique_of_turanNumber_le hk hkn hle)

/-- **Xu–Hu–Wang–Zhang (2016)** anti-Ramsey threshold: for `3 ≤ k ≤ Fintype.card V`, any graph
`G` on `V` and edge labeling `C` with `(Fintype.card V).choose 2 + rainbowNumber
(⊤ : SimpleGraph (Fin (Fintype.card V))) (⊤ : SimpleGraph (Fin k)) ≤ #G.edgeFinset +
#C.colorFinset` admits a rainbow `k`-clique. -/
theorem xuHuWangZhang_rainbowNumber {V K : Type*} {G : SimpleGraph V} [Fintype V]
    [Fintype G.edgeSet] [DecidableEq K] (C : G.EdgeLabeling K) {k : ℕ}
    (hk : 3 ≤ k) (hkn : k ≤ Fintype.card V)
    (hle : (Fintype.card V).choose 2 +
        rainbowNumber (⊤ : SimpleGraph (Fin (Fintype.card V))) (⊤ : SimpleGraph (Fin k)) ≤
      #G.edgeFinset + #C.colorFinset) :
    HasVertexDisjointRainbowCliques C 1 k :=
  hasVertexDisjointRainbowCliques_one_iff.mpr (C.hasRainbowClique_of_rainbowNumber_le hk hkn hle)

/-- **Erdős–Simonovits–Sós** anti-Ramsey formula for `4 ≤ k`, `1 ≤ m`, and `k * m ≤ n`:
`rainbowNumber K_{n - k * (m - 1)} K_k = turanNumber (n - k * (m - 1)) (k - 2) + 2`. -/
theorem antiRamsey_k_sub_eq {k m n : ℕ} (hk : 4 ≤ k) (hm : 1 ≤ m) (hkm : k * m ≤ n) :
    rainbowNumber (⊤ : SimpleGraph (Fin (n - k * (m - 1)))) (⊤ : SimpleGraph (Fin k)) =
      turanNumber (n - k * (m - 1)) (k - 2) + 2 := by
  have hkn : k ≤ n - k * (m - 1) := by
    have hmul : k * (m - 1) + k = k * m := by
      calc k * (m - 1) + k = k * (m - 1) + k * 1 := by rw [mul_one]
        _ = k * (m - 1 + 1) := by rw [mul_add]
        _ = k * m := by rw [Nat.sub_add_cancel hm]
    omega
  exact rainbowNumber_top_fin_eq hk hkn

/-- Repaired anti-Ramsey formula for `K₃` on `n - 3 * (m - 1)` vertices (`1 ≤ m`, `3 * m ≤ n`):
`rainbowNumber K_{n - 3 * (m - 1)} K_3 = n - 3 * (m - 1)`. -/
theorem antiRamsey_k3_sub_eq {m n : ℕ} (hm : 1 ≤ m) (hmn : 3 * m ≤ n) :
    rainbowNumber (⊤ : SimpleGraph (Fin (n - 3 * (m - 1)))) (⊤ : SimpleGraph (Fin 3)) =
      n - 3 * (m - 1) := by
  have h3 : 3 ≤ n - 3 * (m - 1) := by omega
  exact rainbowNumber_top_fin_three h3

/-- Counterexample to the source claim `rb(K_{n - 3(m - 1)}, K_3) = n`: at `m = 2` and `n = 6`
(which satisfy `1 ≤ m` and `3 * m ≤ n`), `rainbowNumber K_{6 - 3 * (2 - 1)} K_3 = 3 ≠ 6`. -/
theorem antiRamsey_k3_sub_counterexample :
    rainbowNumber (⊤ : SimpleGraph (Fin (6 - 3 * (2 - 1)))) (⊤ : SimpleGraph (Fin 3)) = 3 ∧
      3 ≠ 6 :=
  ⟨antiRamsey_k3_sub_eq (m := 2) (n := 6) (by decide) (by decide), by decide⟩

end Section1Cited

section Threshold

/-- The inductive edge-plus-color threshold `f(k, m, n)` guaranteeing `m` vertex-disjoint
rainbow `k`-cliques in any graph on `n` vertices. -/
noncomputable def disjointCliqueThreshold (k m n : ℕ) : ℕ :=
  (n - k * (m - 1)).choose 2 +
    rainbowNumber (⊤ : SimpleGraph (Fin (n - k * (m - 1)))) (⊤ : SimpleGraph (Fin k)) +
    k * (m - 1) * (2 * n - 1) - k ^ 2 * (m - 1) ^ 2

/-- Definitional expansion of `disjointCliqueThreshold`. -/
lemma disjointCliqueThreshold_def (k m n : ℕ) :
    disjointCliqueThreshold k m n =
      (n - k * (m - 1)).choose 2 +
        rainbowNumber (⊤ : SimpleGraph (Fin (n - k * (m - 1)))) (⊤ : SimpleGraph (Fin k)) +
        k * (m - 1) * (2 * n - 1) - k ^ 2 * (m - 1) ^ 2 := rfl

/-- At `m = 1`, `disjointCliqueThreshold k 1 n` reduces to `n.choose 2 + rainbowNumber K_n K_k`. -/
lemma disjointCliqueThreshold_one (k n : ℕ) :
    disjointCliqueThreshold k 1 n =
      n.choose 2 + rainbowNumber (⊤ : SimpleGraph (Fin n)) (⊤ : SimpleGraph (Fin k)) := by
  simp [disjointCliqueThreshold_def]

private lemma sq_mul_sub_one_sq_le {k m n : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) (hkm : k * m ≤ n) :
    k ^ 2 * (m - 1) ^ 2 ≤ k * (m - 1) * (2 * n - 1) := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · simp
  · have hm_le : k * (m - 1) + k = k * m := by
      calc k * (m - 1) + k = k * (m - 1) + k * 1 := by rw [mul_one]
        _ = k * (m - 1 + 1) := by rw [mul_add]
        _ = k * m := by rw [Nat.sub_add_cancel hm]
    have hle_rhs : k * (m - 1) ≤ 2 * n - 1 := by omega
    calc k ^ 2 * (m - 1) ^ 2 = (k * (m - 1)) * (k * (m - 1)) := by ring
      _ ≤ (k * (m - 1)) * (2 * n - 1) := Nat.mul_le_mul_left _ hle_rhs

/-- Recurrence step for `disjointCliqueThreshold`: for `1 ≤ k`, `2 ≤ m`, and `k * m ≤ n`,
`disjointCliqueThreshold k m n = disjointCliqueThreshold k (m - 1) (n - k) +
(2 * k * (n - k) + k * (k - 1))`. -/
theorem disjointCliqueThreshold_step {k m n : ℕ} (hk : 1 ≤ k) (hm : 2 ≤ m) (hkm : k * m ≤ n) :
    disjointCliqueThreshold k m n =
      disjointCliqueThreshold k (m - 1) (n - k) + (2 * k * (n - k) + k * (k - 1)) := by
  have hm1 : 1 ≤ m := by omega
  have hkm' : k * (m - 1) ≤ n - k := by
    have hmul : k * (m - 1) + k = k * m := by
      calc k * (m - 1) + k = k * (m - 1) + k * 1 := by rw [mul_one]
        _ = k * (m - 1 + 1) := by rw [mul_add]
        _ = k * m := by rw [Nat.sub_add_cancel hm1]
    omega
  have hsub_eq : n - k * (m - 1) = (n - k) - k * (m - 1 - 1) := by
    have hmul : k * (m - 1 - 1) + k = k * (m - 1) := by
      calc k * (m - 1 - 1) + k = k * (m - 1 - 1) + k * 1 := by rw [mul_one]
        _ = k * (m - 1 - 1 + 1) := by rw [mul_add]
        _ = k * (m - 1) := by rw [Nat.sub_add_cancel (by omega : 1 ≤ m - 1)]
    omega
  have hle_lhs : k ^ 2 * (m - 1) ^ 2 ≤ k * (m - 1) * (2 * n - 1) :=
    sq_mul_sub_one_sq_le hk hm1 hkm
  have hle_rhs : k ^ 2 * (m - 1 - 1) ^ 2 ≤ k * (m - 1 - 1) * (2 * (n - k) - 1) :=
    sq_mul_sub_one_sq_le hk (by omega : 1 ≤ m - 1) hkm'
  have hk_le_n : k ≤ n := (Nat.le_mul_of_pos_right k (by omega : 0 < m)).trans hkm
  have h2k_le_n : 2 * k ≤ n := by
    have := Nat.mul_le_mul_left k hm
    omega
  have h1_le_2n : 1 ≤ 2 * n := by omega
  have h1_le_2nk : 1 ≤ 2 * (n - k) := by omega
  rw [disjointCliqueThreshold_def, disjointCliqueThreshold_def, ← hsub_eq]
  rw [add_tsub_assoc_of_le hle_lhs, add_tsub_assoc_of_le hle_rhs]
  have htail :
      k * (m - 1) * (2 * n - 1) - k ^ 2 * (m - 1) ^ 2 =
        k * (m - 1 - 1) * (2 * (n - k) - 1) - k ^ 2 * (m - 1 - 1) ^ 2 +
          (2 * k * (n - k) + k * (k - 1)) := by
    have hm_sub : 1 ≤ m - 1 := by omega
    zify [hle_lhs, hle_rhs, hk, hm1, hm, hm_sub, hk_le_n, h1_le_2n, h1_le_2nk]
    ring
  omega

/-- Single-clique threshold comparison: for `1 ≤ k`, `1 ≤ m`, and `k * m ≤ n`,
`n.choose 2 + rainbowNumber K_n K_k ≤ disjointCliqueThreshold k m n`. -/
theorem choose_add_rainbowNumber_le_disjointCliqueThreshold {k m n : ℕ}
    (hk : 1 ≤ k) (hm : 1 ≤ m) (hkm : k * m ≤ n) :
    n.choose 2 + rainbowNumber (⊤ : SimpleGraph (Fin n)) (⊤ : SimpleGraph (Fin k)) ≤
      disjointCliqueThreshold k m n := by
  let d := k * (m - 1)
  have hd_le_n : d ≤ n := by
    have hm1 : m - 1 ≤ m := Nat.sub_le m 1
    exact (Nat.mul_le_mul_left k hm1).trans hkm
  have hrb := rainbowNumber_top_fin_le_add_choose_sub n d (⊤ : SimpleGraph (Fin k))
  have hch_le : (n - d).choose 2 ≤ n.choose 2 := Nat.choose_le_choose 2 (Nat.sub_le n d)
  have h2_n : 2 * n.choose 2 = n * (n - 1) := by
    rw [Nat.choose_two_right, ← Nat.mul_div_assoc _ (Nat.even_mul_pred_self n).two_dvd,
      Nat.mul_div_cancel_left _ zero_lt_two]
  have h2_nd : 2 * (n - d).choose 2 = (n - d) * (n - d - 1) := by
    rw [Nat.choose_two_right, ← Nat.mul_div_assoc _ (Nat.even_mul_pred_self (n - d)).two_dvd,
      Nat.mul_div_cancel_left _ zero_lt_two]
  have hle_tail : k ^ 2 * (m - 1) ^ 2 ≤ k * (m - 1) * (2 * n - 1) :=
    sq_mul_sub_one_sq_le hk hm hkm
  have htail_eq :
      2 * (n.choose 2 - (n - d).choose 2) =
        k * (m - 1) * (2 * n - 1) - k ^ 2 * (m - 1) ^ 2 := by
    rcases eq_or_lt_of_le hm with rfl | hm2
    · simp [d]
    · have hk_le_n : k ≤ n := (Nat.le_mul_of_pos_right k (by omega : 0 < m)).trans hkm
      have hdk : d + k = k * m := by
        calc d + k = k * (m - 1) + k * 1 := by rw [mul_one]
          _ = k * (m - 1 + 1) := by rw [mul_add]
          _ = k * m := by rw [Nat.sub_add_cancel hm]
      have h1_le_n : 1 ≤ n := by omega
      have h1_le_nd : 1 ≤ n - d := by omega
      have h1_le_2n : 1 ≤ 2 * n := by omega
      have hd_eq : (d : ℤ) = k * (m - 1) := by
        dsimp [d]
        zify [hm]
      zify [hch_le, hle_tail, hd_le_n, h1_le_n, h1_le_nd, h1_le_2n, hm, hk] at h2_n h2_nd ⊢
      nlinarith [h2_n, h2_nd, hd_eq]
  rw [disjointCliqueThreshold_def, add_tsub_assoc_of_le hle_tail]
  change n.choose 2 + rainbowNumber (⊤ : SimpleGraph (Fin n)) (⊤ : SimpleGraph (Fin k)) ≤
    (n - d).choose 2 + rainbowNumber (⊤ : SimpleGraph (Fin (n - d))) (⊤ : SimpleGraph (Fin k)) +
      (k * (m - 1) * (2 * n - 1) - k ^ 2 * (m - 1) ^ 2)
  omega

end Threshold

section MainTheorem

private lemma sym2_map_subtype_inj {V : Type*} (P : V → Prop) :
    Function.Injective (Sym2.map (Subtype.val : {v : V // P v} → V)) :=
  Sym2.map.injective Subtype.val_injective

private lemma card_edgeFinset_top_set {V : Type*} [DecidableEq V] (A : Finset V) :
    #(⊤ : SimpleGraph A).edgeFinset = (#A).choose 2 := by
  rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_coe]

/-- Edge deletion bound: removing a `k`-clique `A` from `G` deletes at most
`k * (Fintype.card V - k) + k.choose 2` edges. -/
theorem edge_loss_le_of_isNClique {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} {A : Finset V}
    (hA : G.IsNClique k A) :
    #G.edgeFinset ≤
      #(G.induce (Aᶜ : Set V)).edgeFinset + (k * (Fintype.card V - k) + k.choose 2) := by
  let G' := G.induce (Aᶜ : Set V)
  let E_in : Finset (Sym2 V) := G'.edgeFinset.image (Sym2.map Subtype.val)
  have hE_in_sub : E_in ⊆ G.edgeFinset := by
    intro e he
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
    induction e' using Sym2.ind with | _ a b =>
    rw [SimpleGraph.mem_edgeFinset] at he' ⊢
    exact he'
  have hE_in_card : #E_in = #G'.edgeFinset :=
    Finset.card_image_of_injective _ (sym2_map_subtype_inj _)
  let E_out : Finset (Sym2 V) := G.edgeFinset \ E_in
  let S_cross : Finset (Sym2 V) := (A ×ˢ (Finset.univ \ A)).image fun p ↦ s(p.1, p.2)
  let S_A : Finset (Sym2 V) :=
    (⊤ : SimpleGraph A).edgeFinset.image (Sym2.map Subtype.val)
  have hE_out_sub : E_out ⊆ S_cross ∪ S_A := by
    intro e he
    rw [Finset.mem_sdiff, SimpleGraph.mem_edgeFinset] at he
    obtain ⟨heG, he_not⟩ := he
    induction e using Sym2.ind with | _ u v =>
    have huv : G.Adj u v := heG
    by_cases hu : u ∈ A <;> by_cases hv : v ∈ A
    · refine Finset.mem_union_right _ (Finset.mem_image.mpr ?_)
      have hne : (⟨u, hu⟩ : A) ≠ ⟨v, hv⟩ := fun h ↦
        huv.ne (congrArg Subtype.val h)
      refine ⟨s(⟨u, hu⟩, ⟨v, hv⟩), ?_, rfl⟩
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.top_adj]
      exact hne
    · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(u, v), ?_, rfl⟩)
      exact Finset.mem_product.mpr ⟨hu, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩⟩
    · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(v, u), ?_, Sym2.eq_swap⟩)
      exact Finset.mem_product.mpr ⟨hv, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩⟩
    · exfalso
      apply he_not
      refine Finset.mem_image.mpr ⟨s(⟨u, hu⟩, ⟨v, hv⟩), ?_, rfl⟩
      rw [SimpleGraph.mem_edgeFinset]
      exact huv
  have hS_cross_card : #S_cross ≤ k * (Fintype.card V - k) := by
    calc #S_cross ≤ #(A ×ˢ (Finset.univ \ A)) := Finset.card_image_le
      _ = #A * #(Finset.univ \ A) := Finset.card_product _ _
      _ = k * (Fintype.card V - k) := by
          rw [hA.card_eq, Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ,
            hA.card_eq]
  have hS_A_card : #S_A ≤ k.choose 2 := by
    calc #S_A ≤ #(⊤ : SimpleGraph A).edgeFinset := Finset.card_image_le
      _ = (#A).choose 2 := card_edgeFinset_top_set A
      _ = k.choose 2 := by rw [hA.card_eq]
  have hE_out_card : #E_out ≤ k * (Fintype.card V - k) + k.choose 2 := by
    calc #E_out ≤ #(S_cross ∪ S_A) := Finset.card_le_card hE_out_sub
      _ ≤ #S_cross + #S_A := Finset.card_union_le _ _
      _ ≤ k * (Fintype.card V - k) + k.choose 2 := Nat.add_le_add hS_cross_card hS_A_card
  have hpart : #E_out + #G'.edgeFinset = #G.edgeFinset := by
    rw [← hE_in_card]
    exact Finset.card_sdiff_add_card_eq_card hE_in_sub
  change #G.edgeFinset ≤ #G'.edgeFinset + (k * (Fintype.card V - k) + k.choose 2)
  omega

/-- Edge-plus-color deletion bound: removing a `k`-clique `A` from `(G, C)` decreases
`#G.edgeFinset + #C.colorFinset` by at most `2 * k * (Fintype.card V - k) + k * (k - 1)`. -/
theorem edge_add_color_loss_le_of_isNClique {V K : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] [DecidableEq K] (C : G.EdgeLabeling K)
    {k : ℕ} {A : Finset V} (hA : G.IsNClique k A) :
    #G.edgeFinset + #C.colorFinset ≤
      #(G.induce (Aᶜ : Set V)).edgeFinset +
        #(C.pullback (SimpleGraph.Embedding.induce (Aᶜ : Set V)).toHom).colorFinset +
        (2 * k * (Fintype.card V - k) + k * (k - 1)) := by
  let G' := G.induce (Aᶜ : Set V)
  let C' := C.pullback (SimpleGraph.Embedding.induce (Aᶜ : Set V)).toHom
  let E_in : Finset (Sym2 V) := G'.edgeFinset.image (Sym2.map Subtype.val)
  have hE_in_sub : E_in ⊆ G.edgeFinset := by
    intro e he
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
    induction e' using Sym2.ind with | _ a b =>
    rw [SimpleGraph.mem_edgeFinset] at he' ⊢
    exact he'
  have hE_in_card : #E_in = #G'.edgeFinset :=
    Finset.card_image_of_injective _ (sym2_map_subtype_inj _)
  let E_out : Finset (Sym2 V) := G.edgeFinset \ E_in
  have hpart : #E_out + #G'.edgeFinset = #G.edgeFinset := by
    rw [← hE_in_card]
    exact Finset.card_sdiff_add_card_eq_card hE_in_sub
  have hsat_le : C.saturatedColorCount (A : Set V) ≤ #E_out := by
    have hex : ∀ r : {r : K // r ∈ C.saturatedColorFinset (A : Set V)},
        ∃ e : G.edgeSet, C e = r.1 := by
      intro r
      have hr := EdgeLabeling.mem_saturatedColorFinset_iff.mp r.2
      exact EdgeLabeling.mem_colorSet_iff.mp hr.1
    let eOf : {r : K // r ∈ C.saturatedColorFinset (A : Set V)} → G.edgeSet :=
      fun r ↦ Classical.choose (hex r)
    have heOf_col : ∀ r, C (eOf r) = r.1 := fun r ↦ Classical.choose_spec (hex r)
    have heOf_inj : Function.Injective (fun r ↦ (eOf r).1) := by
      intro r₁ r₂ h
      have heq : eOf r₁ = eOf r₂ := Subtype.ext h
      exact Subtype.ext (by rw [← heOf_col r₁, ← heOf_col r₂, heq])
    have hmap : ∀ r ∈ (C.saturatedColorFinset (A : Set V)).attach,
        (eOf r).1 ∈ E_out := by
      intro r _
      rw [Finset.mem_sdiff, SimpleGraph.mem_edgeFinset]
      refine ⟨(eOf r).2, fun hmem ↦ ?_⟩
      obtain ⟨e', _, he'⟩ := Finset.mem_image.mp hmem
      have hr_sat := (EdgeLabeling.mem_saturatedColorFinset_iff.mp r.2).2
      obtain ⟨v, hvA, hve⟩ := hr_sat (eOf r) (heOf_col r)
      rw [← he'] at hve
      induction e' using Sym2.ind with | _ a b =>
      simp only [Sym2.map_mk, Sym2.mem_iff] at hve
      rcases hve with rfl | rfl
      · exact a.2 hvA
      · exact b.2 hvA
    calc C.saturatedColorCount (A : Set V)
        = #(C.saturatedColorFinset (A : Set V)).attach := by
            rw [EdgeLabeling.saturatedColorCount_def, Finset.card_attach]
      _ = #((C.saturatedColorFinset (A : Set V)).attach.image fun r ↦ (eOf r).1) :=
            (Finset.card_image_of_injective _ heOf_inj).symm
      _ ≤ #E_out := Finset.card_le_card (Finset.image_subset_iff.mpr hmap)
  have hcol_eq : #C.colorFinset = #C'.colorFinset + C.saturatedColorCount (A : Set V) :=
    C.card_colorFinset_eq_add_saturatedColorCount (A : Set V)
  have hedge_le : #G.edgeFinset ≤ #G'.edgeFinset + (k * (Fintype.card V - k) + k.choose 2) :=
    edge_loss_le_of_isNClique hA
  have h2ch : 2 * k.choose 2 = k * (k - 1) := by
    rw [Nat.choose_two_right, ← Nat.mul_div_assoc _ (Nat.even_mul_pred_self k).two_dvd,
      Nat.mul_div_cancel_left _ zero_lt_two]
  change #G.edgeFinset + #C.colorFinset ≤
    #G'.edgeFinset + #C'.colorFinset + (2 * k * (Fintype.card V - k) + k * (k - 1))
  rw [mul_assoc 2 k]
  omega

private lemma isNClique_map_induce_compl {V : Type*} {G : SimpleGraph V} {A : Finset V}
    {k : ℕ} {s : Finset (Aᶜ : Set V)} (hs : (G.induce (Aᶜ : Set V)).IsNClique k s) :
    G.IsNClique k (s.map (Function.Embedding.subtype _)) := by
  refine ⟨?_, ?_⟩
  · rintro _ hx _ hy hne
    rw [Finset.mem_coe, Finset.mem_map] at hx hy
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    exact hs.isClique ha hb (fun h ↦ hne (congrArg Subtype.val h))
  · rw [Finset.card_map, hs.card_eq]

private lemma isRainbow_map_induce_compl {V K : Type*} {G : SimpleGraph V} {A : Finset V}
    (C : G.EdgeLabeling K) {s : Finset (Aᶜ : Set V)}
    (hs : Function.Injective
      ((C.pullback (SimpleGraph.Embedding.induce (Aᶜ : Set V)).toHom).pullback
        (SimpleGraph.Embedding.induce (s : Set (Aᶜ : Set V))).toHom)) :
    Function.Injective (C.pullback (SimpleGraph.Embedding.induce
      ((s.map (Function.Embedding.subtype _)) : Set V)).toHom) := by
  intro e₁ e₂ hcol
  obtain ⟨x₁, hx₁⟩ := e₁
  obtain ⟨x₂, hx₂⟩ := e₂
  induction x₁ using Sym2.ind with | _ u₁ v₁ =>
  induction x₂ using Sym2.ind with | _ u₂ v₂ =>
  obtain ⟨a₁, ha₁, hau₁⟩ := Finset.mem_map.mp (Finset.mem_coe.mp u₁.2)
  obtain ⟨b₁, hb₁, hbv₁⟩ := Finset.mem_map.mp (Finset.mem_coe.mp v₁.2)
  obtain ⟨a₂, ha₂, hau₂⟩ := Finset.mem_map.mp (Finset.mem_coe.mp u₂.2)
  obtain ⟨b₂, hb₂, hbv₂⟩ := Finset.mem_map.mp (Finset.mem_coe.mp v₂.2)
  change a₁.1 = u₁.1 at hau₁
  change b₁.1 = v₁.1 at hbv₁
  change a₂.1 = u₂.1 at hau₂
  change b₂.1 = v₂.1 at hbv₂
  have hx₁' : (G.induce (Aᶜ : Set V)).Adj a₁ b₁ := by
    change G.Adj a₁.1 b₁.1
    rw [hau₁, hbv₁]
    exact hx₁
  have hx₂' : (G.induce (Aᶜ : Set V)).Adj a₂ b₂ := by
    change G.Adj a₂.1 b₂.1
    rw [hau₂, hbv₂]
    exact hx₂
  let ι_c : G.induce (Aᶜ : Set V) →g G :=
    (SimpleGraph.Embedding.induce (G := G) (Aᶜ : Set V)).toHom
  let ι_s : (G.induce (Aᶜ : Set V)).induce (s : Set (Aᶜ : Set V)) →g G.induce (Aᶜ : Set V) :=
    (SimpleGraph.Embedding.induce (G := G.induce (Aᶜ : Set V)) (s : Set (Aᶜ : Set V))).toHom
  let ι_m : G.induce ((s.map (Function.Embedding.subtype _)) : Set V) →g G :=
    (SimpleGraph.Embedding.induce (G := G)
      ((s.map (Function.Embedding.subtype _)) : Set V)).toHom
  have hm₁ : ι_c.mapEdgeSet (ι_s.mapEdgeSet ⟨s(⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩), hx₁'⟩) =
      ι_m.mapEdgeSet ⟨s(u₁, v₁), hx₁⟩ := by
    apply Subtype.ext
    change s(a₁.1, b₁.1) = s(u₁.1, v₁.1)
    rw [hau₁, hbv₁]
  have hm₂ : ι_c.mapEdgeSet (ι_s.mapEdgeSet ⟨s(⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩), hx₂'⟩) =
      ι_m.mapEdgeSet ⟨s(u₂, v₂), hx₂⟩ := by
    apply Subtype.ext
    change s(a₂.1, b₂.1) = s(u₂.1, v₂.1)
    rw [hau₂, hbv₂]
  have heq := hs (a₁ := ⟨s(⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩), hx₁'⟩)
    (a₂ := ⟨s(⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩), hx₂'⟩) (by
      change C (ι_c.mapEdgeSet (ι_s.mapEdgeSet ⟨s(⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩), hx₁'⟩)) =
        C (ι_c.mapEdgeSet (ι_s.mapEdgeSet ⟨s(⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩), hx₂'⟩))
      rw [hm₁, hm₂]
      exact hcol)
  have hsym := congrArg (Sym2.map (fun x : ↑(s : Set (Aᶜ : Set V)) ↦ x.1.1) ∘ Subtype.val) heq
  have hpair : s(u₁.1, v₁.1) = s(u₂.1, v₂.1) := by
    simpa [Sym2.map_mk, hau₁, hbv₁, hau₂, hbv₂] using hsym
  apply Subtype.ext
  rcases Sym2.eq_iff.mp hpair with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext h₁, Subtype.ext h₂⟩)
  · exact Sym2.eq_iff.mpr (Or.inr ⟨Subtype.ext h₁, Subtype.ext h₂⟩)

private lemma hasVertexDisjointRainbowCliques_of_disjointCliqueThreshold_le_aux
    {K : Type*} [DecidableEq K] (k : ℕ) (hk : 3 ≤ k) :
    ∀ (m : ℕ), 1 ≤ m →
      ∀ {V : Type*} [Fintype V] {G : SimpleGraph V} [Fintype G.edgeSet]
        (C : G.EdgeLabeling K),
        k * m ≤ Fintype.card V →
        disjointCliqueThreshold k m (Fintype.card V) ≤ #G.edgeFinset + #C.colorFinset →
        HasVertexDisjointRainbowCliques C m k := by
  intro m
  induction m with
  | zero =>
    intro hm
    omega
  | succ m ih =>
    intro _ V _ G instE C hkm hbound
    classical
    rcases m.eq_zero_or_pos with rfl | hm_pos
    · have hk_le_V : k ≤ Fintype.card V := by simpa using hkm
      rw [disjointCliqueThreshold_one] at hbound
      exact xuHuWangZhang_rainbowNumber C hk hk_le_V hbound
    · have hk_pos : 1 ≤ k := by omega
      have hm_ge2 : 2 ≤ m + 1 := by omega
      have hk_le_V : k ≤ Fintype.card V :=
        (Nat.le_mul_of_pos_right k (by omega : 0 < m + 1)).trans hkm
      have hsingle : (Fintype.card V).choose 2 +
          rainbowNumber (⊤ : SimpleGraph (Fin (Fintype.card V))) (⊤ : SimpleGraph (Fin k)) ≤
          #G.edgeFinset + #C.colorFinset :=
        (choose_add_rainbowNumber_le_disjointCliqueThreshold hk_pos (by omega) hkm).trans hbound
      have hrb1 : C.HasRainbowClique k :=
        (hasVertexDisjointRainbowCliques_one_iff.mp
          (xuHuWangZhang_rainbowNumber C hk hk_le_V hsingle))
      obtain ⟨A, hA, hArb⟩ := EdgeLabeling.hasRainbowClique_iff_exists_isNClique.mp hrb1
      let V' := (Aᶜ : Set V)
      let G' := G.induce V'
      let C' := C.pullback (SimpleGraph.Embedding.induce (G := G) V').toHom
      have hcard' : Fintype.card V' = Fintype.card V - k := by
        change Fintype.card (Aᶜ : Set V) = Fintype.card V - k
        rw [← Set.toFinset_card, Set.toFinset_compl, Finset.toFinset_coe, Finset.card_compl,
          hA.card_eq]
      have hkm' : k * m ≤ Fintype.card V' := by
        have hmul : k * m + k = k * (m + 1) := by ring
        rw [hcard']
        omega
      have hloss : @Finset.card (Sym2 V) (@SimpleGraph.edgeFinset V G instE) + #C.colorFinset ≤
          #G'.edgeFinset + #C'.colorFinset + (2 * k * (Fintype.card V - k) + k * (k - 1)) := by
        convert edge_add_color_loss_le_of_isNClique C hA
      have hstep := disjointCliqueThreshold_step hk_pos hm_ge2 hkm
      have hbound' : disjointCliqueThreshold k m (Fintype.card V') ≤
          #G'.edgeFinset + #C'.colorFinset := by
        rw [hcard']
        change disjointCliqueThreshold k (m + 1 - 1) (Fintype.card V - k) ≤
          #G'.edgeFinset + #C'.colorFinset
        omega
      have ih_res := ih (by omega) C' hkm' hbound'
      obtain ⟨f', hclq', hrb', hdisj'⟩ := ih_res
      let emb : V' ↪ V := Function.Embedding.subtype _
      refine ⟨Fin.cases A (fun i ↦ (f' i).map emb), ?_, ?_, ?_⟩
      · intro i
        induction i using Fin.cases with
        | zero => exact hA
        | succ i => exact isNClique_map_induce_compl (hclq' i)
      · intro i
        induction i using Fin.cases with
        | zero => exact hArb
        | succ i => exact isRainbow_map_induce_compl C (hrb' i)
      · intro i j hij
        induction i using Fin.cases with
        | zero =>
          induction j using Fin.cases with
          | zero => exact absurd rfl hij
          | succ j =>
            dsimp only [Fin.cases_zero, Fin.cases_succ]
            rw [Finset.disjoint_left]
            intro x hxA hx_map
            obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx_map
            exact y.2 hxA
        | succ i =>
          induction j using Fin.cases with
          | zero =>
            dsimp only [Fin.cases_zero, Fin.cases_succ]
            rw [Finset.disjoint_right]
            intro x hxA hx_map
            obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx_map
            exact y.2 hxA
          | succ j =>
            dsimp only [Fin.cases_succ]
            rw [Finset.disjoint_left]
            intro x hx1 hx2
            obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx1
            obtain ⟨b, hb, hab⟩ := Finset.mem_map.mp hx2
            have hsub : a = b := (emb.injective hab).symm
            exact Finset.disjoint_left.mp
              (hdisj' (fun h ↦ hij (congrArg Fin.succ h))) ha (hsub ▸ hb)

/-- **Main edge-plus-color theorem for vertex-disjoint rainbow cliques**: for `3 ≤ k`, `1 ≤ m`,
and `k * m ≤ Fintype.card V`, any edge labeling `C` of `G` satisfying
`disjointCliqueThreshold k m (Fintype.card V) ≤ #G.edgeFinset + #C.colorFinset` admits `m`
vertex-disjoint rainbow `k`-cliques. -/
theorem hasVertexDisjointRainbowCliques_of_disjointCliqueThreshold_le
    {V K : Type*} {G : SimpleGraph V} [Fintype V] [Fintype G.edgeSet] [DecidableEq K]
    (C : G.EdgeLabeling K) {k m : ℕ} (hk : 3 ≤ k) (hm : 1 ≤ m)
    (hkm : k * m ≤ Fintype.card V)
    (hbound : disjointCliqueThreshold k m (Fintype.card V) ≤ #G.edgeFinset + #C.colorFinset) :
    HasVertexDisjointRainbowCliques C m k :=
  hasVertexDisjointRainbowCliques_of_disjointCliqueThreshold_le_aux k hk m hm C hkm hbound

/-- Specialization to triangles (`k = 3`): for `1 ≤ m` and `3 * m ≤ Fintype.card V`,
`disjointCliqueThreshold 3 m (Fintype.card V) ≤ #G.edgeFinset + #C.colorFinset` forces a
proper `mK₃`. -/
theorem hasProperMK3_of_disjointCliqueThreshold_le
    {V K : Type*} {G : SimpleGraph V} [Fintype V] [Fintype G.edgeSet] [DecidableEq K]
    (C : G.EdgeLabeling K) {m : ℕ} (hm : 1 ≤ m) (hkm : 3 * m ≤ Fintype.card V)
    (hbound : disjointCliqueThreshold 3 m (Fintype.card V) ≤ #G.edgeFinset + #C.colorFinset) :
    HasProperMK3 C m :=
  hasProperMK3_iff.mpr
    (hasVertexDisjointRainbowCliques_of_disjointCliqueThreshold_le C le_rfl hm hkm hbound)

end MainTheorem

section Witness

/-- Joint non-vacuity witness for `hasVertexDisjointRainbowCliques_of_disjointCliqueThreshold_le`
at `k = 3`, `m = 2`, `n = 6`: coloring each edge of `K₆` with itself gives `#G.edgeFinset +
#C.colorFinset = 30 = disjointCliqueThreshold 3 2 6` and yields `HasVertexDisjointRainbowCliques C
2 3`. -/
theorem exists_disjointCliqueThreshold_witness_fin_six :
    ∃ C : (⊤ : SimpleGraph (Fin 6)).EdgeLabeling (Sym2 (Fin 6)),
      #(⊤ : SimpleGraph (Fin 6)).edgeFinset + #C.colorFinset = 30 ∧
      disjointCliqueThreshold 3 2 6 = 30 ∧
      HasVertexDisjointRainbowCliques C 2 3 := by
  let C : (⊤ : SimpleGraph (Fin 6)).EdgeLabeling (Sym2 (Fin 6)) := fun e ↦ e.1
  have hEdge : #(⊤ : SimpleGraph (Fin 6)).edgeFinset = 15 := by
    rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
    decide
  have hCol : #C.colorFinset = 15 := by
    have hinj : Function.Injective C := fun _ _ h ↦ Subtype.ext h
    rw [EdgeLabeling.colorFinset_def, Finset.card_image_of_injective _ hinj, Finset.card_univ,
      ← SimpleGraph.edgeFinset_card, hEdge]
  have hThresh : disjointCliqueThreshold 3 2 6 = 30 := by
    rw [disjointCliqueThreshold_def]
    have hrb : rainbowNumber (⊤ : SimpleGraph (Fin (6 - 3 * (2 - 1)))) (⊤ : SimpleGraph (Fin 3)) =
        3 :=
      antiRamsey_k3_sub_eq (m := 2) (n := 6) (by decide) (by decide)
    rw [hrb]
    decide
  have hbound : disjointCliqueThreshold 3 2 (Fintype.card (Fin 6)) ≤
      #(⊤ : SimpleGraph (Fin 6)).edgeFinset + #C.colorFinset := by
    rw [Fintype.card_fin, hThresh, hEdge, hCol]
  refine ⟨C, by rw [hEdge, hCol], hThresh, ?_⟩
  exact hasVertexDisjointRainbowCliques_of_disjointCliqueThreshold_le C
    (by decide) (by decide) (by decide) hbound

end Witness

end Papers.arxiv_2402_18053
