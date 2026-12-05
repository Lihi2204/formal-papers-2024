module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunmeng Liu, Changjiang Bu, "A tensor's
   spectral bound on the clique number", arXiv:2412.19481v1 (arXiv:2412.19481),
   https://arxiv.org/abs/2412.19481v1, DOI: https://doi.org/10.1016/j.disc.2025.114694. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2412_19481.MainBounds

import PaperLib.Combinatorics.ExtremalGraphTheory.TuranEditStability

/-!
# Spectral Turán Stability for `t`-Clique Tensors

Section 1 and Section 3 stability results for Chunmeng Liu and Changjiang Bu, *A tensor's spectral
bound on the clique number* (`arXiv:2412.19481v1`, `1.tex`),
constructing the `t`-clique difference hypergraph and proving its edge-deletion spectral bound,
the `t`-clique tensor spectral Erdős–Simonovits stability theorem, its `t = 2`
adjacency spectral specialization, and an intended-domain joint
non-vacuity witness on complete regular tripartite graphs under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2412_19481.cliqueDiffHypergraph`,
  `Papers.arxiv_2412_19481.cliqueSpectralRadius_le_add_cliqueDiffHypergraph`,
  `Papers.arxiv_2412_19481.card_cliqueFinset_sdiff_le`,
  `Papers.arxiv_2412_19481.spectralRadius_cliqueDiffHypergraph_le`
- `Papers.arxiv_2412_19481.cliqueSpectralRadius_turan_stability`
- `Papers.arxiv_2412_19481.nikiforov_adjSpectralRadius_turan_stability`
- `Papers.arxiv_2412_19481.cliqueSpectralRadius_turan_stability_witness`

## Source correspondence

Corresponds to `1.tex` (`arXiv:2412.19481v1`):
- Section 3 (`lines 400–418`):
  `cliqueDiffHypergraph`, `cliqueSpectralRadius_le_add_cliqueDiffHypergraph`,
  `card_cliqueFinset_sdiff_le`, `spectralRadius_cliqueDiffHypergraph_le`
- Section 1 & Section 3 (`\label{thm1}`, `lines 199–203`, `391–456`):
  `cliqueSpectralRadius_turan_stability`
- Section 1 (`\label{thm Nikiforov}`, `lines 191–195`):
  `nikiforov_adjSpectralRadius_turan_stability`
- Intended-domain joint non-vacuity witness:
  `cliqueSpectralRadius_turan_stability_witness`

## Formalization Notes

None on theorem statements. In the proof text of `\label{thm1}` (`1.tex:414–417, 425, 428`),
two minor intermediate arithmetic typos are corrected directly in the proof:
1. At `1.tex:414–417`, `ρ_t(\hat{G}) ≤ ((ε')^((t-1)/t) / (t-1)!) * n^(t-1)` omits a factor at
   `t = 2`; `spectralRadius_cliqueDiffHypergraph_le` establishes
   `ρ_t(\hat{G}) ≤ t * (ε')^((t-1)/t) * n^(t-1)`, which still gives `≤ η * n^(t-1)` by choosing
   `ε' ≤ (η / t)^(t / (t - 1))`.
2. At `1.tex:425, 428`, the proof writes exponent `(t - 2) / 2` instead of `(t - 1) / 2`,
   subtracts `ε` in `δ`, and writes `ρ_t(G')` instead of `ρ_t(G)`; splitting the positive gap
   `Δ > 0` into `δ = Δ / 2 > 0` and `η = Δ / 2 > 0` yields the exact theorem statement.
-/

public section

namespace Papers.arxiv_2412_19481

open SimpleGraph
open scoped Finset symmDiff

/-! ### 1. Difference `t`-Clique Hypergraph and Edge-Deletion Spectral Bound -/

/-- The difference `t`-clique hypergraph of `G` minus `G'`, with vertex set `Set.univ` and
hyperedge set `E(G.tCliqueHypergraph t) \ E(G'.tCliqueHypergraph t)`. -/
def cliqueDiffHypergraph {V : Type*} (G G' : SimpleGraph V) (t : ℕ) : Hypergraph V where
  vertexSet := Set.univ
  edgeSet := (G.tCliqueHypergraph t).edgeSet \ (G'.tCliqueHypergraph t).edgeSet
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

/-- Definitional unfolding of `cliqueDiffHypergraph`. -/
lemma cliqueDiffHypergraph_def {V : Type*} (G G' : SimpleGraph V) (t : ℕ) :
    cliqueDiffHypergraph G G' t =
      { vertexSet := Set.univ
        edgeSet := (G.tCliqueHypergraph t).edgeSet \ (G'.tCliqueHypergraph t).edgeSet
        subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ } := by rfl

@[simp]
theorem vertexSet_cliqueDiffHypergraph {V : Type*} (G G' : SimpleGraph V) (t : ℕ) :
    (cliqueDiffHypergraph G G' t).vertexSet = Set.univ := by rfl

@[simp, grind =]
theorem mem_edgeSet_cliqueDiffHypergraph_iff {V : Type*} (G G' : SimpleGraph V) (t : ℕ)
    (e : Set V) :
    e ∈ (cliqueDiffHypergraph G G' t).edgeSet ↔
      e ∈ (G.tCliqueHypergraph t).edgeSet ∧ e ∉ (G'.tCliqueHypergraph t).edgeSet := by rfl

/-- `cliqueDiffHypergraph G G' t` is `t`-uniform. -/
theorem cliqueDiffHypergraph_isUniform {V : Type*} (G G' : SimpleGraph V) (t : ℕ) :
    (cliqueDiffHypergraph G G' t).IsUniform t := by
  intro _ he
  exact G.tCliqueHypergraph_isUniform t _ he.1

/-- Hyperedges of `cliqueDiffHypergraph G G' t` are `G.cliqueFinset t \ G'.cliqueFinset t`. -/
theorem edgeFinset_cliqueDiffHypergraph {V : Type*} [Fintype V] [DecidableEq V]
    (G G' : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel G'.Adj] (t : ℕ) :
    (cliqueDiffHypergraph G G' t).edgeFinset = G.cliqueFinset t \ G'.cliqueFinset t := by
  ext s
  simp only [Hypergraph.mem_edgeFinset, Finset.mem_sdiff,
    ← G.mem_edgeFinset_tCliqueHypergraph_iff t s, ← G'.mem_edgeFinset_tCliqueHypergraph_iff t s]
  rfl

/-- Subadditivity of `t`-clique spectral radius across `G'` and `cliqueDiffHypergraph G G' t`
(`2 ≤ t`). -/
theorem cliqueSpectralRadius_le_add_cliqueDiffHypergraph {V : Type*} [Fintype V]
    (G G' : SimpleGraph V) {t : ℕ} (ht : 2 ≤ t) :
    G.cliqueSpectralRadius t ≤
      G'.cliqueSpectralRadius t + (cliqueDiffHypergraph G G' t).spectralRadius t := by
  rw [G.cliqueSpectralRadius_def, G'.cliqueSpectralRadius_def]
  refine Hypergraph.spectralRadius_le_add_of_edgeSet_subset_union ht fun e he ↦ ?_
  by_cases he' : e ∈ (G'.tCliqueHypergraph t).edgeSet
  · exact Or.inl he'
  · exact Or.inr ⟨he, he'⟩

/-- Any `t`-clique in `G` missing from `G'` contains an edge of `G \ G'`, so at most
`#(G.edgeFinset \ G'.edgeFinset) * (|V| - 2).choose (t - 2)` `t`-cliques differ. -/
theorem card_cliqueFinset_sdiff_le {V : Type*} [Fintype V] [DecidableEq V] (G G' : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel G'.Adj] (t : ℕ) :
    #(G.cliqueFinset t \ G'.cliqueFinset t) ≤
      #(G.edgeFinset \ G'.edgeFinset) * (Fintype.card V - 2).choose (t - 2) := by
  let pairSet : Sym2 V → Finset V :=
    Sym2.lift ⟨fun u v ↦ ({u, v} : Finset V), fun _ _ ↦ Finset.pair_comm _ _⟩
  have hcover : G.cliqueFinset t \ G'.cliqueFinset t ⊆
      (G.edgeFinset \ G'.edgeFinset).biUnion fun e ↦
        ((Finset.univ \ pairSet e).powersetCard (t - 2)).image (fun r ↦ pairSet e ∪ r) := by
    intro s hs
    rcases Finset.mem_sdiff.mp hs with ⟨hsG, hsG'⟩
    have hsGn := mem_cliqueFinset_iff.mp hsG
    have hex : ∃ u ∈ s, ∃ v ∈ s, u ≠ v ∧ ¬ G'.Adj u v := by
      by_contra hall
      push Not at hall
      exact hsG' (mem_cliqueFinset_iff.mpr ⟨fun u hu v hv huv ↦ hall u hu v hv huv, hsGn.card_eq⟩)
    rcases hex with ⟨u, hu, v, hv, huv, hnot⟩
    have huvG : G.Adj u v := hsGn.isClique hu hv huv
    refine Finset.mem_biUnion.mpr ⟨s(u, v),
      Finset.mem_sdiff.mpr ⟨G.mem_edgeFinset.mpr huvG, fun hmem ↦ hnot (G'.mem_edgeFinset.mp hmem)⟩,
      Finset.mem_image.mpr ⟨s \ pairSet s(u, v), Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩⟩
    · intro x hx; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hx ⊢; exact hx.2
    · have hpair_sub : pairSet s(u, v) ⊆ s := by
        intro x hx
        simp only [pairSet, Sym2.lift_mk, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      rw [Finset.card_sdiff_of_subset hpair_sub, hsGn.card_eq,
        show #(pairSet s(u, v)) = 2 from Finset.card_pair huv]
    · refine Finset.union_sdiff_of_subset fun x hx ↦ ?_
      simp only [pairSet, Sym2.lift_mk, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
  calc #(G.cliqueFinset t \ G'.cliqueFinset t)
      ≤ #((G.edgeFinset \ G'.edgeFinset).biUnion fun e ↦
          ((Finset.univ \ pairSet e).powersetCard (t - 2)).image (fun r ↦ pairSet e ∪ r)) :=
        Finset.card_le_card hcover
    _ ≤ ∑ e ∈ G.edgeFinset \ G'.edgeFinset,
          #(((Finset.univ \ pairSet e).powersetCard (t - 2)).image (fun r ↦ pairSet e ∪ r)) :=
        Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ G.edgeFinset \ G'.edgeFinset, (Fintype.card V - 2).choose (t - 2) := by
        refine Finset.sum_le_sum fun e he ↦ ?_
        have hpair_card : #(pairSet e) = 2 := by
          induction e using Sym2.ind with | _ a b =>
            have hab : G.Adj a b := G.mem_edgeFinset.mp (Finset.mem_sdiff.mp he).1
            exact Finset.card_pair hab.ne
        have hcomp : #(Finset.univ \ pairSet e) = Fintype.card V - 2 := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hpair_card]
        exact Finset.card_image_le.trans (by rw [Finset.card_powersetCard, hcomp])
    _ = #(G.edgeFinset \ G'.edgeFinset) * (Fintype.card V - 2).choose (t - 2) := by
        simp [Finset.sum_const, smul_eq_mul]

/-- Spectral radius bound on `cliqueDiffHypergraph G G' t` in terms of deleted edges `G \ G'`
(`2 ≤ t`): if `#(G.edgeFinset \ G'.edgeFinset) ≤ ε' * |V| ^ 2` (`0 ≤ ε'`), then
`(cliqueDiffHypergraph G G' t).spectralRadius t ≤ t * ε' ^ ((t - 1) / t) * |V| ^ (t - 1)`. -/
theorem spectralRadius_cliqueDiffHypergraph_le {V : Type*} [Fintype V] [DecidableEq V]
    {G G' : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel G'.Adj] {t : ℕ} (ht : 2 ≤ t)
    {ε' : ℝ} (hε' : 0 ≤ ε')
    (hdel : (#(G.edgeFinset \ G'.edgeFinset) : ℝ) ≤ ε' * (Fintype.card V : ℝ) ^ 2) :
    (cliqueDiffHypergraph G G' t).spectralRadius t ≤
      (t : ℝ) * (ε' ^ (((t : ℝ) - 1) / (t : ℝ))) * (Fintype.card V : ℝ) ^ (t - 1) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp only [Hypergraph.spectralRadius_of_isEmpty, Fintype.card_eq_zero, CharP.cast_eq_zero]
    positivity
  · set n : ℕ := Fintype.card V
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr Fintype.card_pos
    have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
    have hbase := (cliqueDiffHypergraph_isUniform G G' t).spectralRadius_le ht
    rw [edgeFinset_cliqueDiffHypergraph] at hbase
    have hch1 : ((n.choose t : ℝ)) ^ (1 / (t : ℝ)) ≤ (n : ℝ) := by
      have hle : (n.choose t : ℝ) ≤ (n : ℝ) ^ t := by
        exact_mod_cast (n.choose_le_descFactorial t).trans (n.descFactorial_le_pow t)
      calc ((n.choose t : ℝ)) ^ (1 / (t : ℝ))
          ≤ ((n : ℝ) ^ t) ^ (1 / (t : ℝ)) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hle (by positivity)
        _ = (n : ℝ) := by
            rw [← Real.rpow_natCast (n : ℝ) t, ← Real.rpow_mul hn_pos.le,
              mul_one_div_cancel ht_pos.ne', Real.rpow_one]
    have hsdiff_le : (#(G.cliqueFinset t \ G'.cliqueFinset t) : ℝ) ≤ ε' * (n : ℝ) ^ t := by
      have h1 : (#(G.cliqueFinset t \ G'.cliqueFinset t) : ℝ) ≤
          (#(G.edgeFinset \ G'.edgeFinset) : ℝ) * ((n - 2).choose (t - 2) : ℝ) := by
        exact_mod_cast card_cliqueFinset_sdiff_le G G' t
      have h2 : ((n - 2).choose (t - 2) : ℝ) ≤ (n : ℝ) ^ (t - 2) := by
        have hch2 : (n - 2).choose (t - 2) ≤ (n - 2) ^ (t - 2) :=
          ((n - 2).choose_le_descFactorial (t - 2)).trans ((n - 2).descFactorial_le_pow (t - 2))
        exact (Nat.cast_le.mpr hch2).trans
          (by exact_mod_cast Nat.pow_le_pow_left (Nat.sub_le n 2) (t - 2))
      calc (#(G.cliqueFinset t \ G'.cliqueFinset t) : ℝ)
          ≤ (#(G.edgeFinset \ G'.edgeFinset) : ℝ) * (n : ℝ) ^ (t - 2) :=
            h1.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))
        _ ≤ (ε' * (n : ℝ) ^ 2) * (n : ℝ) ^ (t - 2) :=
            mul_le_mul_of_nonneg_right hdel (pow_nonneg hn_pos.le _)
        _ = ε' * (n : ℝ) ^ t := by
            rw [mul_assoc, ← pow_add, show 2 + (t - 2) = t by omega]
    have hrpow_sdiff :
        (#(G.cliqueFinset t \ G'.cliqueFinset t) : ℝ) ^ (((t : ℝ) - 1) / (t : ℝ)) ≤
          ε' ^ (((t : ℝ) - 1) / (t : ℝ)) * (n : ℝ) ^ (t - 1) := by
      have ht1_le : (1 : ℝ) ≤ t := by exact_mod_cast (by omega : 1 ≤ t)
      have h1 := Real.rpow_le_rpow (Nat.cast_nonneg _) hsdiff_le
        (div_nonneg (sub_nonneg.mpr ht1_le) ht_pos.le)
      rw [Real.mul_rpow hε' (pow_nonneg hn_pos.le t), ← Real.rpow_natCast (n : ℝ) t,
        ← Real.rpow_mul hn_pos.le,
        show (t : ℝ) * (((t : ℝ) - 1) / (t : ℝ)) = ((t - 1 : ℕ) : ℝ) by
          field_simp [ht_pos.ne']; rw [Nat.cast_sub (by omega), Nat.cast_one],
        Real.rpow_natCast] at h1
      exact h1
    have hcoeff : ((t : ℝ) / (n : ℝ)) * ((n.choose t : ℝ) ^ (1 / (t : ℝ))) ≤ (t : ℝ) := by
      calc ((t : ℝ) / (n : ℝ)) * ((n.choose t : ℝ) ^ (1 / (t : ℝ)))
          ≤ ((t : ℝ) / (n : ℝ)) * (n : ℝ) := mul_le_mul_of_nonneg_left hch1 (by positivity)
        _ = (t : ℝ) := div_mul_cancel₀ (t : ℝ) hn_pos.ne'
    calc (cliqueDiffHypergraph G G' t).spectralRadius t
        ≤ ((t : ℝ) / (n : ℝ)) * ((n.choose t : ℝ) ^ (1 / (t : ℝ))) *
            (#(G.cliqueFinset t \ G'.cliqueFinset t) : ℝ) ^ (((t : ℝ) - 1) / (t : ℝ)) := hbase
      _ ≤ (t : ℝ) * (ε' ^ (((t : ℝ) - 1) / (t : ℝ)) * (n : ℝ) ^ (t - 1)) :=
          mul_le_mul hcoeff hrpow_sdiff (Real.rpow_nonneg (Nat.cast_nonneg _) _) ht_pos.le
      _ = (t : ℝ) * (ε' ^ (((t : ℝ) - 1) / (t : ℝ))) * (n : ℝ) ^ (t - 1) := by ring

/-! ### 2. High-Order Spectral Erdős–Simonovits Turán Stability -/

private lemma choose_div_rpow_le_of_le {ω r t : ℕ} (hω : 1 ≤ ω) (hr : 1 ≤ r) (hωr : ω ≤ r)
    (ht : 1 ≤ t) :
    ((ω.choose t : ℝ) ^ (1 / (t : ℝ))) / (ω : ℝ) ≤
      ((r.choose t : ℝ) ^ (1 / (t : ℝ))) / (r : ℝ) := by
  have hω_pos : (0 : ℝ) < ω := Nat.cast_pos.mpr hω
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have hpow_le : (ω.choose t : ℝ) / (ω : ℝ) ^ t ≤ (r.choose t : ℝ) / (r : ℝ) ^ t := by
    by_cases htω : t ≤ ω
    · have htr : t ≤ r := htω.trans hωr
      have hrep : ∀ k : ℕ, 1 ≤ k → t ≤ k → (k.choose t : ℝ) / (k : ℝ) ^ t =
          (1 / (t.factorial : ℝ)) * ∏ i ∈ Finset.range t, (1 - (i : ℝ) / (k : ℝ)) := by
        intro k hk htk
        have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hfac_ne : (t.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero t)
        have hdesc : (k.descFactorial t : ℝ) = ∏ i ∈ Finset.range t, ((k : ℝ) - (i : ℝ)) := by
          rw [Nat.descFactorial_eq_prod_range]
          push_cast
          exact Finset.prod_congr rfl fun i hi ↦ by
            rw [Nat.cast_sub (by have := Finset.mem_range.mp hi; omega)]
        have hmul : (∏ i ∈ Finset.range t, (1 - (i : ℝ) / (k : ℝ))) * (k : ℝ) ^ t =
            ∏ i ∈ Finset.range t, ((k : ℝ) - (i : ℝ)) := by
          rw [show (k : ℝ) ^ t = ∏ _i ∈ Finset.range t, (k : ℝ) by simp, ← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun i _ ↦ by field_simp [hk_ne]
        have hch : (k.choose t : ℝ) * (t.factorial : ℝ) = (k.descFactorial t : ℝ) := by
          exact_mod_cast (mul_comm (k.choose t) t.factorial).trans
            (Nat.descFactorial_eq_factorial_mul_choose k t).symm
        calc (k.choose t : ℝ) / (k : ℝ) ^ t
            = ((k.choose t : ℝ) * (t.factorial : ℝ)) / ((t.factorial : ℝ) * (k : ℝ) ^ t) := by
                field_simp [hk_ne, hfac_ne]
          _ = ((∏ i ∈ Finset.range t, (1 - (i : ℝ) / (k : ℝ))) * (k : ℝ) ^ t) /
                ((t.factorial : ℝ) * (k : ℝ) ^ t) := by rw [hch, hdesc, hmul]
          _ = (1 / (t.factorial : ℝ)) * ∏ i ∈ Finset.range t, (1 - (i : ℝ) / (k : ℝ)) := by
                field_simp [hk_ne, hfac_ne]
      rw [hrep ω hω htω, hrep r hr htr]
      refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ ?_ ?_) (by positivity)
      · intro i hi
        have hiω : (i : ℝ) ≤ (ω : ℝ) := by exact_mod_cast (Finset.mem_range.mp hi).le.trans htω
        linarith [div_le_one_of_le₀ hiω hω_pos.le]
      · intro i _; gcongr
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_div]
      positivity
  have hrpow := Real.rpow_le_rpow (div_nonneg (Nat.cast_nonneg _) (pow_nonneg hω_pos.le t))
    hpow_le (by positivity : (0 : ℝ) ≤ 1 / (t : ℝ))
  rw [Real.div_rpow (Nat.cast_nonneg _) (pow_nonneg hω_pos.le t),
    Real.div_rpow (Nat.cast_nonneg _) (pow_nonneg hr_pos.le t),
    ← Real.rpow_natCast (ω : ℝ) t, ← Real.rpow_mul hω_pos.le,
    ← Real.rpow_natCast (r : ℝ) t, ← Real.rpow_mul hr_pos.le,
    mul_one_div_cancel ht_pos.ne', Real.rpow_one, Real.rpow_one] at hrpow
  exact hrpow

private lemma cliqueSpectralRadius_le_of_cliqueFree {V : Type*} [Fintype V] [DecidableEq V]
    (G' : SimpleGraph V) [DecidableRel G'.Adj] {r t : ℕ} (ht : 2 ≤ t) (htr : t ≤ r)
    (hcf : G'.CliqueFree (r + 1)) :
    G'.cliqueSpectralRadius t ≤
      ((r - 1).choose (t - 1) : ℝ) *
        ((#(G'.cliqueFinset 2) : ℝ) / (r.choose 2 : ℝ)) ^ (((t : ℝ) - 1) / 2) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp only [cliqueSpectralRadius_isEmpty]
    positivity
  · have hr : 1 ≤ r := by omega
    have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
    have ht1 : 1 ≤ t := by omega
    have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht1
    have ht_real : (2 : ℝ) ≤ t := by exact_mod_cast ht
    have hω1 : 1 ≤ G'.cliqueNum := Nat.pos_of_ne_zero G'.cliqueNum_ne_zero_of_finite
    have hωr : G'.cliqueNum ≤ r := by
      by_contra! hgt
      obtain ⟨K, hK⟩ := G'.exists_isNClique_cliqueNum
      obtain ⟨S, hSK, hSc⟩ :=
        Finset.exists_subset_card_eq (by rw [hK.card_eq]; omega : r + 1 ≤ K.card)
      exact hcf S ⟨hK.isClique.subset (Finset.coe_subset.mpr hSK), hSc⟩
    have hspec := cliqueSpectralRadius_le_cliqueNum_bound G' ht1
    have hmono := choose_div_rpow_le_of_le hω1 hr hωr ht1
    have hspec_r : G'.cliqueSpectralRadius t ≤
        ((t : ℝ) / (r : ℝ)) * ((r.choose t : ℝ) ^ (1 / (t : ℝ))) *
          (#(G'.cliqueFinset t) : ℝ) ^ (((t : ℝ) - 1) / (t : ℝ)) := by
      have hmul : ((t : ℝ) / (G'.cliqueNum : ℝ)) * ((G'.cliqueNum.choose t : ℝ) ^ (1 / (t : ℝ))) ≤
          ((t : ℝ) / (r : ℝ)) * ((r.choose t : ℝ) ^ (1 / (t : ℝ))) := by
        simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
          mul_le_mul_of_nonneg_left hmono ht_pos.le
      exact hspec.trans (mul_le_mul_of_nonneg_right hmul (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    have hsos := sos_straus_clique_ratio_le G' (r := r) (s := 2) (t := t) (by decide) ht htr hcf
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hsos
      (by linarith : (0 : ℝ) ≤ (t : ℝ) - 1)
    have hct_pos : (0 : ℝ) < r.choose t := Nat.cast_pos.mpr (Nat.choose_pos htr)
    have hc2_nonneg : 0 ≤ (#(G'.cliqueFinset 2) : ℝ) / (r.choose 2 : ℝ) := by positivity
    rw [← Real.rpow_mul (by positivity), ← Real.rpow_mul hc2_nonneg,
      show (1 / (t : ℝ)) * ((t : ℝ) - 1) = ((t : ℝ) - 1) / (t : ℝ) by ring,
      show (1 / ((2 : ℕ) : ℝ)) * ((t : ℝ) - 1) = ((t : ℝ) - 1) / 2 by norm_num; ring,
      Real.div_rpow (Nat.cast_nonneg _) hct_pos.le] at hpow
    have hct_rpow_pos : (0 : ℝ) < (r.choose t : ℝ) ^ (((t : ℝ) - 1) / (t : ℝ)) :=
      Real.rpow_pos_of_pos hct_pos _
    have hct_le : (#(G'.cliqueFinset t) : ℝ) ^ (((t : ℝ) - 1) / (t : ℝ)) ≤
        (r.choose t : ℝ) ^ (((t : ℝ) - 1) / (t : ℝ)) *
          ((#(G'.cliqueFinset 2) : ℝ) / (r.choose 2 : ℝ)) ^ (((t : ℝ) - 1) / 2) := by
      have h := mul_le_mul_of_nonneg_left hpow hct_rpow_pos.le
      rwa [mul_div_cancel₀ _ hct_rpow_pos.ne'] at h
    have hct_mul : (r.choose t : ℝ) ^ (1 / (t : ℝ)) *
        (r.choose t : ℝ) ^ (((t : ℝ) - 1) / (t : ℝ)) = (r.choose t : ℝ) := by
      rw [← Real.rpow_add hct_pos,
        show 1 / (t : ℝ) + ((t : ℝ) - 1) / (t : ℝ) = 1 by field_simp [ht_pos.ne']; ring,
        Real.rpow_one]
    have hchoose_id : ((t : ℝ) / (r : ℝ)) * (r.choose t : ℝ) = ((r - 1).choose (t - 1) : ℝ) := by
      obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' hr
      obtain ⟨t', rfl⟩ := Nat.exists_eq_add_of_le' ht1
      have hch : (((r' + 1 : ℕ) : ℝ)) * ((r'.choose t' : ℝ)) =
          (((r' + 1).choose (t' + 1) : ℝ)) * ((t' + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.add_one_mul_choose_eq r' t'
      simp only [Nat.add_sub_cancel]
      rw [div_mul_eq_mul_div, mul_comm ((t' + 1 : ℕ) : ℝ), ← hch]
      field_simp [hr_pos.ne']
    calc G'.cliqueSpectralRadius t
        ≤ ((t : ℝ) / (r : ℝ)) * ((r.choose t : ℝ) ^ (1 / (t : ℝ))) *
            (#(G'.cliqueFinset t) : ℝ) ^ (((t : ℝ) - 1) / (t : ℝ)) := hspec_r
      _ ≤ ((t : ℝ) / (r : ℝ)) * ((r.choose t : ℝ) ^ (1 / (t : ℝ))) *
            ((r.choose t : ℝ) ^ (((t : ℝ) - 1) / (t : ℝ)) *
              ((#(G'.cliqueFinset 2) : ℝ) / (r.choose 2 : ℝ)) ^ (((t : ℝ) - 1) / 2)) := by
          refine mul_le_mul_of_nonneg_left hct_le ?_
          positivity
      _ = ((t : ℝ) / (r : ℝ)) *
            ((r.choose t : ℝ) ^ (1 / (t : ℝ)) * (r.choose t : ℝ) ^ (((t : ℝ) - 1) / (t : ℝ))) *
            ((#(G'.cliqueFinset 2) : ℝ) / (r.choose 2 : ℝ)) ^ (((t : ℝ) - 1) / 2) := by ring
      _ = ((r - 1).choose (t - 1) : ℝ) *
            ((#(G'.cliqueFinset 2) : ℝ) / (r.choose 2 : ℝ)) ^ (((t : ℝ) - 1) / 2) := by
          rw [hct_mul, hchoose_id]

/-- **Spectral Erdős–Simonovits Turán stability for `t`-clique tensors**: for every finite graph
`H` with `H.chromaticNumber = r + 1 > t ≥ 2` and every `ε > 0`, there exist `δ > 0` and `n₀ : ℕ`
such that every `H`-free finite graph `G` on `n ≥ n₀` vertices with
`G.cliqueSpectralRadius t ≥ (C(r - 1, t - 1) * (1 / r) ^ (t - 1) - δ) * n ^ (t - 1)` lies within
`ε * n ^ 2` symmetric-difference edge edits of a copy of `turanGraph n r`. -/
theorem cliqueSpectralRadius_turan_stability.{u, w} {W : Type w} [Finite W] (H : SimpleGraph W)
    {r t : ℕ} (ht : 2 ≤ t) (htr : t < r + 1)
    (hχ : H.chromaticNumber = ((r + 1 : ℕ) : ℕ∞)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∃ n₀ : ℕ,
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        n₀ ≤ Fintype.card V → H.Free G →
        ((((r - 1).choose (t - 1) : ℝ) * (1 / (r : ℝ)) ^ (t - 1) - δ) *
            (Fintype.card V : ℝ) ^ (t - 1) ≤ G.cliqueSpectralRadius t) →
        ∃ (T : SimpleGraph V) (_ : DecidableRel T.Adj),
          Nonempty (T ≃g turanGraph (Fintype.card V) r) ∧
          (#(G.edgeFinset ∆ T.edgeFinset) : ℝ) ≤ ε * (Fintype.card V : ℝ) ^ 2 := by
  have hr : 2 < r + 1 := lt_of_le_of_lt ht htr
  have hr2 : 2 ≤ r := by omega
  have htr_le : t ≤ r := Nat.lt_succ_iff.mp htr
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hrm1_pos : (0 : ℝ) < (r : ℝ) - 1 := by
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr2
    linarith
  have hχ_top : (⊤ : SimpleGraph (Fin (r + 1))).chromaticNumber = ((r + 1 : ℕ) : ℕ∞) := by simp
  obtain ⟨δ', hδ', N₁, hsim⟩ := erdos_simonovits_stability_of_free.{u, 0}
    (⊤ : SimpleGraph (Fin (r + 1))) hr hχ_top (by positivity : 0 < ε / 2)
  let α : ℝ := min (1 / 2 : ℝ) ((r : ℝ) * δ' / ((r : ℝ) - 1))
  have hα_pos : 0 < α := lt_min (by norm_num) (div_pos (mul_pos hr_pos hδ') hrm1_pos)
  have hα_half : α ≤ 1 / 2 := min_le_left _ _
  have hα_le : α ≤ (r : ℝ) * δ' / ((r : ℝ) - 1) := min_le_right _ _
  let u : ℝ := (1 - α) / (r : ℝ) ^ 2
  have hu_pos : 0 < u := div_pos (by linarith) (sq_pos_of_pos hr_pos)
  have hu_lt : u < 1 / (r : ℝ) ^ 2 := by
    rw [div_lt_div_iff_of_pos_right (sq_pos_of_pos hr_pos)]
    linarith
  let exp : ℝ := ((t : ℝ) - 1) / 2
  have hexp_pos : 0 < exp := by
    have : (2 : ℝ) ≤ t := by exact_mod_cast ht
    dsimp [exp]
    linarith
  have hur_eq : (1 / (r : ℝ) ^ 2) ^ exp = (1 / (r : ℝ)) ^ (t - 1) := by
    rw [show (1 : ℝ) / (r : ℝ) ^ 2 = (1 / (r : ℝ)) ^ (2 : ℕ) by ring, ← Real.rpow_natCast _ 2,
      ← Real.rpow_mul (by positivity),
      show ((2 : ℕ) : ℝ) * exp = ((t - 1 : ℕ) : ℝ) by
        dsimp [exp]
        rw [Nat.cast_sub (by omega), Nat.cast_one]
        ring,
      Real.rpow_natCast]
  have hu_rpow_lt : u ^ exp < (1 / (r : ℝ)) ^ (t - 1) :=
    hur_eq ▸ Real.rpow_lt_rpow hu_pos.le hu_lt hexp_pos
  have hch_pos : (0 : ℝ) < (r - 1).choose (t - 1) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.sub_le_sub_right htr_le 1))
  let Δ : ℝ := ((r - 1).choose (t - 1) : ℝ) * ((1 / (r : ℝ)) ^ (t - 1) - u ^ exp)
  have hΔ_pos : 0 < Δ := mul_pos hch_pos (sub_pos.mpr hu_rpow_lt)
  let δ : ℝ := Δ / 2
  let η : ℝ := Δ / 2
  have hδ_pos : 0 < δ := half_pos hΔ_pos
  have hη_pos : 0 < η := half_pos hΔ_pos
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
  have ht1_pos : (0 : ℝ) < (t : ℝ) - 1 := by
    have : (2 : ℝ) ≤ t := by exact_mod_cast ht
    linarith
  let ε' : ℝ := min (ε / 2) ((η / (t : ℝ)) ^ ((t : ℝ) / ((t : ℝ) - 1)))
  have hε'_pos : 0 < ε' := lt_min (by positivity) (Real.rpow_pos_of_pos (div_pos hη_pos ht_pos) _)
  have hε'_le_half : ε' ≤ ε / 2 := min_le_left _ _
  have hε'_pow : (t : ℝ) * ε' ^ (((t : ℝ) - 1) / (t : ℝ)) ≤ η := by
    have hle : ε' ≤ (η / (t : ℝ)) ^ ((t : ℝ) / ((t : ℝ) - 1)) := min_le_right _ _
    have hrpow := Real.rpow_le_rpow hε'_pos.le hle (by positivity : 0 ≤ ((t : ℝ) - 1) / (t : ℝ))
    rw [← Real.rpow_mul (div_pos hη_pos ht_pos).le,
      show ((t : ℝ) / ((t : ℝ) - 1)) * (((t : ℝ) - 1) / (t : ℝ)) = 1 by
        field_simp [ht_pos.ne', ht1_pos.ne'],
      Real.rpow_one] at hrpow
    calc (t : ℝ) * ε' ^ (((t : ℝ) - 1) / (t : ℝ))
        ≤ (t : ℝ) * (η / (t : ℝ)) := mul_le_mul_of_nonneg_left hrpow ht_pos.le
      _ = η := mul_div_cancel₀ η ht_pos.ne'
  obtain ⟨N₂, -, hrem⟩ := erdos_frankl_rodl_removal_of_free.{u, w} H r hχ hε'_pos
  refine ⟨δ, hδ_pos, max N₁ (max (N₂ + 1) 1), fun {V} _ _ G _ hn hfree hρ ↦ ?_⟩
  set n := Fintype.card V
  have hN₁ : N₁ ≤ n := (le_max_left _ _).trans hn
  have hN₂ : N₂ < n := by
    have h := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
    omega
  obtain ⟨G', decG', hG'_le, hG'_del, hG'_cf⟩ := hrem G hN₂ hfree
  have hdiff_spec : (cliqueDiffHypergraph G G' t).spectralRadius t ≤ η * (n : ℝ) ^ (t - 1) := by
    have h1 := spectralRadius_cliqueDiffHypergraph_le ht hε'_pos.le hG'_del.le
    exact h1.trans (mul_le_mul_of_nonneg_right hε'_pow (pow_nonneg (Nat.cast_nonneg _) _))
  have hsub_add := cliqueSpectralRadius_le_add_cliqueDiffHypergraph G G' ht
  have hG'_lb : ((r - 1).choose (t - 1) : ℝ) * u ^ exp * (n : ℝ) ^ (t - 1) ≤
      G'.cliqueSpectralRadius t := by
    have hΔ_eq : δ + η = Δ := by dsimp [δ, η]; ring
    have hcoeff : ((r - 1).choose (t - 1) : ℝ) * (1 / (r : ℝ)) ^ (t - 1) - δ - η =
        ((r - 1).choose (t - 1) : ℝ) * u ^ exp := by
      rw [sub_sub, hΔ_eq]
      dsimp [Δ]
      ring
    calc ((r - 1).choose (t - 1) : ℝ) * u ^ exp * (n : ℝ) ^ (t - 1)
        = ((((r - 1).choose (t - 1) : ℝ) * (1 / (r : ℝ)) ^ (t - 1) - δ) * (n : ℝ) ^ (t - 1)) -
            η * (n : ℝ) ^ (t - 1) := by
          rw [← hcoeff]
          ring
      _ ≤ G.cliqueSpectralRadius t - (cliqueDiffHypergraph G G' t).spectralRadius t := by linarith
      _ ≤ G'.cliqueSpectralRadius t := by linarith
  have hG'_ub := cliqueSpectralRadius_le_of_cliqueFree G' ht htr_le hG'_cf
  have hrpow_le : (u * (n : ℝ) ^ 2) ^ exp ≤
      ((#(G'.cliqueFinset 2) : ℝ) / (r.choose 2 : ℝ)) ^ exp := by
    have hn_rpow : (n : ℝ) ^ (t - 1) = ((n : ℝ) ^ 2) ^ exp := by
      rw [← Real.rpow_natCast (n : ℝ) (t - 1), ← Real.rpow_natCast (n : ℝ) 2,
        ← Real.rpow_mul (Nat.cast_nonneg _),
        show ((2 : ℕ) : ℝ) * exp = ((t - 1 : ℕ) : ℝ) by
          dsimp [exp]
          rw [Nat.cast_sub (by omega), Nat.cast_one]
          ring]
    have hmul_le : ((r - 1).choose (t - 1) : ℝ) * (u * (n : ℝ) ^ 2) ^ exp ≤
        ((r - 1).choose (t - 1) : ℝ) * ((#(G'.cliqueFinset 2) : ℝ) / (r.choose 2 : ℝ)) ^ exp := by
      rw [Real.mul_rpow hu_pos.le (sq_nonneg _), ← hn_rpow, ← mul_assoc]
      exact hG'_lb.trans hG'_ub
    exact le_of_mul_le_mul_left hmul_le hch_pos
  have hu_le_div : u * (n : ℝ) ^ 2 ≤ (#(G'.cliqueFinset 2) : ℝ) / (r.choose 2 : ℝ) := by
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (mul_nonneg hu_pos.le (sq_nonneg _)) _)
      hrpow_le (by positivity : 0 ≤ 1 / exp)
    rw [← Real.rpow_mul (mul_nonneg hu_pos.le (sq_nonneg _)),
      ← Real.rpow_mul (by positivity), mul_one_div_cancel hexp_pos.ne',
      Real.rpow_one, Real.rpow_one] at h1
    exact h1
  have hr2_pos : (0 : ℝ) < r.choose 2 := Nat.cast_pos.mpr (Nat.choose_pos hr2)
  have hC2_lb : (1 - 1 / (r : ℝ) - δ') * ((n : ℝ) ^ 2 / 2) ≤ (#(G'.cliqueFinset 2) : ℝ) := by
    have hmul_r2 : (r.choose 2 : ℝ) * u * (n : ℝ) ^ 2 ≤ (#(G'.cliqueFinset 2) : ℝ) := by
      have h := (le_div_iff₀ hr2_pos).mp hu_le_div
      linarith [h]
    have hch2 : (r.choose 2 : ℝ) = (r : ℝ) * ((r : ℝ) - 1) / 2 := by rw [Nat.cast_choose_two]
    have hcoef_le : (1 - 1 / (r : ℝ) - δ') / 2 ≤ (r.choose 2 : ℝ) * u := by
      have hid : (r.choose 2 : ℝ) * u =
          (1 - 1 / (r : ℝ) - (((r : ℝ) - 1) / (r : ℝ)) * α) / 2 := by
        rw [hch2]
        dsimp [u]
        field_simp [hr_pos.ne']
      have hα_mul : (((r : ℝ) - 1) / (r : ℝ)) * α ≤ δ' := by
        have h := mul_le_mul_of_nonneg_left hα_le (div_nonneg hrm1_pos.le hr_pos.le)
        rwa [show (((r : ℝ) - 1) / (r : ℝ)) * ((r : ℝ) * δ' / ((r : ℝ) - 1)) = δ' by
          field_simp [hr_pos.ne', hrm1_pos.ne']] at h
      rw [hid]
      linarith
    have hmul_n2 := mul_le_mul_of_nonneg_right hcoef_le (sq_nonneg (n : ℝ))
    linarith [hmul_n2, hmul_r2]
  have hG'_free : (⊤ : SimpleGraph (Fin (r + 1))).Free G' := by
    rw [← Fintype.card_fin (r + 1)] at hG'_cf
    exact (cliqueFree_card_iff_free_top (G := G') (β := Fin (r + 1))).mp hG'_cf
  obtain ⟨T, decT, hT_iso, hG'T⟩ := hsim G' hN₁ hG'_free hC2_lb
  refine ⟨T, decT, hT_iso, ?_⟩
  have htri : (#(G.edgeFinset ∆ T.edgeFinset) : ℝ) ≤
      (#(G.edgeFinset \ G'.edgeFinset) : ℝ) + (#(G'.edgeFinset ∆ T.edgeFinset) : ℝ) := by
    exact_mod_cast card_symmDiff_edgeFinset_le_sdiff_add_symmDiff hG'_le
  calc (#(G.edgeFinset ∆ T.edgeFinset) : ℝ)
      ≤ (#(G.edgeFinset \ G'.edgeFinset) : ℝ) + (#(G'.edgeFinset ∆ T.edgeFinset) : ℝ) := htri
    _ ≤ ε' * (n : ℝ) ^ 2 + (ε / 2) * (n : ℝ) ^ 2 := add_le_add hG'_del.le hG'T
    _ ≤ (ε / 2) * (n : ℝ) ^ 2 + (ε / 2) * (n : ℝ) ^ 2 := by gcongr
    _ = ε * (n : ℝ) ^ 2 := by ring

/-- **Nikiforov's spectral Erdős–Simonovits stability theorem**: deduced directly from
`cliqueSpectralRadius_turan_stability` at `t = 2`, for every finite graph `H` with
`H.chromaticNumber = r + 1 > 2` and every `ε > 0`, there exist `δ > 0` and `n₀ : ℕ` such that
every `H`-free finite graph `G` on `n ≥ n₀` vertices with
`G.adjSpectralRadius ≥ (1 - 1 / r - δ) * n` lies within `ε * n ^ 2` symmetric-difference edge
edits of a copy of `turanGraph n r`. -/
theorem nikiforov_adjSpectralRadius_turan_stability.{u, w} {W : Type w} [Finite W]
    (H : SimpleGraph W) {r : ℕ} (hr : 2 < r + 1)
    (hχ : H.chromaticNumber = ((r + 1 : ℕ) : ℕ∞)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∃ n₀ : ℕ,
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        n₀ ≤ Fintype.card V → H.Free G →
        (1 - 1 / (r : ℝ) - δ) * (Fintype.card V : ℝ) ≤ G.adjSpectralRadius →
        ∃ (T : SimpleGraph V) (_ : DecidableRel T.Adj),
          Nonempty (T ≃g turanGraph (Fintype.card V) r) ∧
          (#(G.edgeFinset ∆ T.edgeFinset) : ℝ) ≤ ε * (Fintype.card V : ℝ) ^ 2 := by
  obtain ⟨δ, hδ, n₀, hstab⟩ :=
    cliqueSpectralRadius_turan_stability.{u, w} H (t := 2) (by decide) hr hχ hε
  refine ⟨δ, hδ, n₀, fun {V} _ _ G _ hn hfree hρ ↦ ?_⟩
  have hr1 : 1 ≤ r := by omega
  have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcoef : ((r - 1).choose (2 - 1) : ℝ) * (1 / (r : ℝ)) ^ (2 - 1) = 1 - 1 / (r : ℝ) := by
    rw [show 2 - 1 = 1 by decide, Nat.choose_one_right, pow_one, Nat.cast_sub hr1, Nat.cast_one]
    field_simp [hr_ne]
  have hspec : ((((r - 1).choose (2 - 1) : ℝ) * (1 / (r : ℝ)) ^ (2 - 1) - δ) *
      (Fintype.card V : ℝ) ^ (2 - 1)) ≤ G.cliqueSpectralRadius 2 := by
    rw [hcoef, show 2 - 1 = 1 by decide, pow_one,
      (cliqueTensor_two_and_cliqueSpectralRadius_two G).2]
    exact hρ
  exact hstab G hn hfree hspec

/-- **Intended-domain joint non-vacuity witness** for `cliqueSpectralRadius_turan_stability`: with
`H := (⊤ : SimpleGraph (Fin 4))`, `r = 3`, `t = 3`, and `ε = 1 / 10`, we have
`H.chromaticNumber = 4`, and for any `δ > 0` and `n₀ : ℕ` (in particular those produced by
`cliqueSpectralRadius_turan_stability`), taking `m := max 1 n₀` and
`G := completeEquipartiteGraph 3 m` jointly satisfies `n₀ ≤ |V|`, `H.Free G`, the `3`-clique
spectral lower bound, and admits `T ≃g turanGraph |V| 3` with
`#(G.edgeFinset ∆ T.edgeFinset) = 0`. -/
theorem cliqueSpectralRadius_turan_stability_witness :
    let H : SimpleGraph (Fin 4) := ⊤
    let ε : ℝ := 1 / 10
    H.chromaticNumber = ((3 + 1 : ℕ) : ℕ∞) ∧
      ∀ δ > 0, ∀ n₀ : ℕ,
        let m : ℕ := max 1 n₀
        let G : SimpleGraph (Fin 3 × Fin m) := completeEquipartiteGraph 3 m
        n₀ ≤ Fintype.card (Fin 3 × Fin m) ∧
          H.Free G ∧
          ((((3 - 1).choose (3 - 1) : ℝ) * (1 / (3 : ℝ)) ^ (3 - 1) - δ) *
              (Fintype.card (Fin 3 × Fin m) : ℝ) ^ (3 - 1) ≤ G.cliqueSpectralRadius 3) ∧
          ∃ (T : SimpleGraph (Fin 3 × Fin m)) (_ : DecidableRel T.Adj),
            Nonempty (T ≃g turanGraph (Fintype.card (Fin 3 × Fin m)) 3) ∧
            #(G.edgeFinset ∆ T.edgeFinset) = 0 ∧
            (#(G.edgeFinset ∆ T.edgeFinset) : ℝ) ≤
              ε * (Fintype.card (Fin 3 × Fin m) : ℝ) ^ 2 := by
  intro H ε
  refine ⟨by simp [H], fun δ hδ n₀ ↦ ?_⟩
  intro m G
  have hm : 1 ≤ m := le_max_left 1 n₀
  have hn₀_m : n₀ ≤ m := le_max_right 1 n₀
  have hcard : Fintype.card (Fin 3 × Fin m) = 3 * m := by simp
  refine ⟨by rw [hcard]; omega, ?_, ?_, ?_⟩
  · have hcf : G.CliqueFree 4 := cliqueFree_succ_completeEquipartiteGraph 3 m
    rw [← Fintype.card_fin 4] at hcf
    exact (cliqueFree_card_iff_free_top (G := G) (β := Fin 4)).mp hcf
  · have hρ : G.cliqueSpectralRadius 3 = (m : ℝ) ^ 2 := by
      rw [cliqueSpectralRadius_completeEquipartiteGraph (by decide) hm (by decide)]
      norm_num
    rw [hρ, hcard]
    push_cast
    have hcoeff : (((3 - 1).choose (3 - 1) : ℝ) * (1 / (3 : ℝ)) ^ (3 - 1) - δ) *
        ((3 : ℝ) * (m : ℝ)) ^ (3 - 1) = (1 - 9 * δ) * (m : ℝ) ^ 2 := by
      norm_num
      ring
    rw [hcoeff]
    nlinarith [sq_nonneg (m : ℝ)]
  · have h0 : #(G.edgeFinset ∆ G.edgeFinset) = 0 := by simp
    refine ⟨G, inferInstance, ?_, h0, ?_⟩
    · rw [hcard]
      exact ⟨completeEquipartiteGraph.turanGraph⟩
    · rw [h0, Nat.cast_zero]
      dsimp [ε]
      positivity

end Papers.arxiv_2412_19481
