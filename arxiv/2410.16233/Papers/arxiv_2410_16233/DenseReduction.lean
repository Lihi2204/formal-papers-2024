module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Domagoj Bradač, Micha Christoph, "Unique
   subgraphs are rare", arXiv:2410.16233, https://arxiv.org/abs/2410.16233, DOI:
   https://doi.org/10.1090/proc/17303. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Papers.arxiv_2410_16233.VeryDense

import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Correlation
import PaperLib.Probability.Combinatorics.BinomialRandomGraph.EdgeProcess
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Sym.Card

/-!
# Reduction to the Very Dense Host-Graph Case

This module formalizes the reduction-to-very-dense-hosts step of Bradač and Christoph's paper
*"Unique subgraphs are rare"* (`arXiv:2410.16233`), proving that for any `δ > 0` there exists
`C ≥ 0` such that every `n`-vertex host graph `H` admitting a unique embedding of
`G ~ G(Fin n, 1/2)` with probability at least `δ / 2` must have at least `n.choose 2 - C * n`
edges.

1. **Interval monotonicity and unique-embedding inheritance**:
   `Papers.arxiv_2410_16233.hasUniqueEmbedding_of_le_of_le` shows that `HasUniqueEmbedding G H`
   is convex in `G` along the subgraph order, and
   `Papers.arxiv_2410_16233.le_comap_of_hasUniqueEmbedding` shows that any uniquely embeddable
   supergraph `G₂ ≥ G₁` embeds along the same unique copy `f₁ : Copy G₁ H`, i.e.,
   `G₂ ≤ H.comap f₁`.
2. **Edge-count concentration and reverse Markov in the random graph process**:
   combining two-sided Hoeffding edge-count concentration and uniform `2 / n` edge-count
   anti-concentration for `G(Fin n, 1/2)` with the binomial-to-uniform mixture identity and the
   random edge-order process `edgeOrderMeasure (Fin n)` yields a linear-length hitting event
   `X ≥ ⌈δ n / 16⌉` of probability at least `δ / (48 L)`.
3. **First-hitting prefix conditioning and density lower bound**:
   conditioning on the first-hitting graph `G*` in the typical edge-count window `I` via the
   strong Markov prefix transition law
   `cond_edgeOrderMeasure_real_edgeProcessGraph_le_of_isPrefixEvent` and the falling-ratio
   inequality `choose_div_choose_le_pow` yields `δ / (48 L) ≤ (e(H) / N) ^ (r - 1)`, forcing
   `e(H) ≥ n.choose 2 - C * n` for sufficiently large `C = C(δ)`.

## Main declarations

- `Papers.arxiv_2410_16233.hasUniqueEmbedding_of_le_of_le`: interval monotonicity of unique
  embeddings in the subgraph order.
- `Papers.arxiv_2410_16233.le_comap_of_hasUniqueEmbedding`: unique-embedding inheritance
  `G₂ ≤ H.comap f₁` for a uniquely embeddable supergraph `G₂ ≥ G₁`.
- `Papers.arxiv_2410_16233.exists_edge_lower_bound_of_binomialRandom_hasUniqueEmbedding_ge`:
  edge-density lower bound `n.choose 2 - C * n ≤ e(H)` for host graphs with `Pr[G →* H] ≥ δ / 2`.

## Source correspondence

`main.tex` (`arXiv:2410.16233`):
- `\label{lem:constant-non-degree}` (Section 2.2, lines 302–338):
  `Papers.arxiv_2410_16233.hasUniqueEmbedding_of_le_of_le`,
  `Papers.arxiv_2410_16233.le_comap_of_hasUniqueEmbedding`,
  `Papers.arxiv_2410_16233.exists_edge_lower_bound_of_binomialRandom_hasUniqueEmbedding_ge`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2410_16233

open MeasureTheory Measure ProbabilityTheory SimpleGraph
open scoped ENNReal Finset ProbabilityTheory

/-! ### 1. Interval Monotonicity and Unique-Embedding Inheritance -/

section IntervalMonotonicity

/-- **Interval monotonicity of unique embeddings**: if `G₁ ≤ G₂ ≤ G₃` and both `G₁` and `G₃` have
a unique embedding into `H`, then `G₂` also has a unique embedding into `H`. -/
theorem hasUniqueEmbedding_of_le_of_le {V W : Type*} {G₁ G₂ G₃ : SimpleGraph V}
    {H : SimpleGraph W} (h₁₂ : G₁ ≤ G₂) (h₂₃ : G₂ ≤ G₃)
    (h₁ : HasUniqueEmbedding G₁ H) (h₃ : HasUniqueEmbedding G₃ H) :
    HasUniqueEmbedding G₂ H := by
  obtain ⟨f₁, hf₁⟩ := (hasUniqueEmbedding_iff G₁ H).mp h₁
  obtain ⟨f₃, _⟩ := (hasUniqueEmbedding_iff G₃ H).mp h₃
  let f₂ : Copy G₂ H := ⟨⟨f₃, fun hab ↦ f₃.toHom.map_rel (h₂₃ hab)⟩, f₃.injective⟩
  rw [hasUniqueEmbedding_iff]
  refine ⟨f₂, fun g ↦ Copy.ext fun v ↦ ?_⟩
  let g₁ : Copy G₁ H := ⟨⟨g, fun hab ↦ g.toHom.map_rel (h₁₂ hab)⟩, g.injective⟩
  let f₂₁ : Copy G₁ H := ⟨⟨f₂, fun hab ↦ f₂.toHom.map_rel (h₁₂ hab)⟩, f₂.injective⟩
  have hg₁ : g₁ = f₁ := hf₁ g₁
  have hf₂₁ : f₂₁ = f₁ := hf₁ f₂₁
  exact (DFunLike.congr_fun hg₁ v).trans (DFunLike.congr_fun hf₂₁ v).symm

/-- **Unique-embedding inheritance**: if `G₁ ≤ G₂`, both `G₁` and `G₂` have a unique embedding
into `H`, and `f₁ : Copy G₁ H`, then `G₂ ≤ H.comap f₁` (the unique embedding of `G₂` has the same
underlying vertex map as `f₁`). -/
theorem le_comap_of_hasUniqueEmbedding {V W : Type*} {G₁ G₂ : SimpleGraph V}
    {H : SimpleGraph W} (h₁₂ : G₁ ≤ G₂)
    (h₁ : HasUniqueEmbedding G₁ H) (h₂ : HasUniqueEmbedding G₂ H)
    (f₁ : Copy G₁ H) :
    G₂ ≤ H.comap f₁ := by
  obtain ⟨f₀, hf₀⟩ := (hasUniqueEmbedding_iff G₁ H).mp h₁
  obtain ⟨f₂, _⟩ := (hasUniqueEmbedding_iff G₂ H).mp h₂
  let f₂₁ : Copy G₁ H := ⟨⟨f₂, fun hab ↦ f₂.toHom.map_rel (h₁₂ hab)⟩, f₂.injective⟩
  have hfeq : ∀ v : V, f₂ v = f₁ v := fun v ↦
    (DFunLike.congr_fun (hf₀ f₂₁) v).trans (DFunLike.congr_fun (hf₀ f₁) v).symm
  intro u v huv
  rw [comap_adj, ← hfeq u, ← hfeq v]
  exact f₂.toHom.map_rel huv

private lemma le_comap_copy {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : Copy G H) : G ≤ H.comap f := fun _ _ huv ↦ f.toHom.map_rel huv

private lemma edgeSet_ncard_comap_of_injective {V : Type*} [Finite V] (H : SimpleGraph V)
    {f : V → V} (hf : Function.Injective f) :
    (H.comap f).edgeSet.ncard = H.edgeSet.ncard := by
  let e : Equiv.Perm V := Equiv.ofBijective f hf.bijective_of_finite
  refine Set.ncard_congr (fun x _ ↦ Sym2.map e x) ?_ ?_ ?_
  · intro x hx
    induction x using Sym2.ind with | _ u v =>
    simpa [e] using hx
  · intro x y _ _ hxy
    exact Sym2.map.injective e.injective hxy
  · intro y hy
    refine ⟨Sym2.map e.symm y, ?_, ?_⟩
    · induction y using Sym2.ind with | _ u v =>
      have hfe : ∀ w, f (e.symm w) = w := e.apply_symm_apply
      simpa [hfe] using hy
    · induction y using Sym2.ind with | _ u v =>
      simp

end IntervalMonotonicity

/-! ### 2. Concentration, Random Process Expectation, and First-Hitting Conditioning -/

section DenseReductionAux

private noncomputable abbrev halfUnit : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

private noncomputable def hittingCount {n : ℕ} (I : Finset ℕ) (H : SimpleGraph (Fin n))
    (σ : EdgeOrder (Fin n)) : ℕ :=
  {m : ℕ | m ∈ I ∧ HasUniqueEmbedding (edgeProcessGraph σ m) H}.ncard

private lemma hittingCount_eq_card_filter {n : ℕ} (I : Finset ℕ) (H : SimpleGraph (Fin n))
    (σ : EdgeOrder (Fin n))
    [DecidablePred fun m ↦ HasUniqueEmbedding (edgeProcessGraph σ m) H] :
    hittingCount I H σ = #(I.filter (fun m ↦ HasUniqueEmbedding (edgeProcessGraph σ m) H)) := by
  rw [hittingCount, ← Set.ncard_coe_finset]
  congr 1
  ext m
  simp

private lemma edgeSet_ncard_le_choose_two_fin {n : ℕ} (G : SimpleGraph (Fin n)) :
    G.edgeSet.ncard ≤ n.choose 2 := by
  classical
  have htop : (Sym2.diagSetᶜ : Set (Sym2 (Fin n))).ncard = n.choose 2 := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Sym2.card_diagSet_compl, Fintype.card_fin]
  rw [← htop]
  exact Set.ncard_le_ncard G.edgeSet_subset_compl_diagSet (Set.toFinite _)

private lemma two_mul_choose_two_le_sq (n : ℕ) : (2 : ℝ) * (n.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 := by
  have hnat : 2 * n.choose 2 = n * (n - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]
  have hle : 2 * n.choose 2 ≤ n * n := by
    rw [hnat]
    exact Nat.mul_le_mul_left n (Nat.sub_le n 1)
  have hR : (2 : ℝ) * (n.choose 2 : ℝ) ≤ (n : ℝ) * (n : ℝ) := by exact_mod_cast hle
  linarith [sq (n : ℝ)]

private lemma two_mul_exp_neg_four_sq_le {δ : ℝ} (hδ : 0 < δ) :
    let L : ℝ := max 1 (Real.sqrt (Real.log (8 / δ) / 4) + 1)
    2 * Real.exp (-4 * L ^ 2) ≤ δ / 4 := by
  intro L
  have hL_ge : Real.sqrt (Real.log (8 / δ) / 4) + 1 ≤ L := le_max_right _ _
  have hL_one : 1 ≤ L := le_max_left _ _
  have hsq : Real.log (8 / δ) / 4 < L ^ 2 := by
    by_cases hlog : Real.log (8 / δ) / 4 ≤ 0
    · have h1 : (0 : ℝ) < L ^ 2 := by positivity
      linarith
    · push Not at hlog
      have hsqrt_nonneg : 0 ≤ Real.sqrt (Real.log (8 / δ) / 4) := Real.sqrt_nonneg _
      have hlt : Real.sqrt (Real.log (8 / δ) / 4) < L := by linarith
      calc
        Real.log (8 / δ) / 4 = (Real.sqrt (Real.log (8 / δ) / 4)) ^ 2 :=
          (Real.sq_sqrt hlog.le).symm
        _ < L ^ 2 := by nlinarith
  have hexp_le : Real.exp (-4 * L ^ 2) ≤ Real.exp (-Real.log (8 / δ)) :=
    Real.exp_le_exp.mpr (by linarith)
  have hexp_log : Real.exp (-Real.log (8 / δ)) = δ / 8 := by
    rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  linarith

private lemma typicalWindow_card_le {n : ℕ} {L : ℝ} (hn : 1 ≤ n) (hL : 1 ≤ L) :
    let I : Finset ℕ := (Finset.range (n.choose 2 + 1)).filter
      (fun m ↦ |(m : ℝ) - (n.choose 2 : ℝ) / 2| < L * n)
    (#I : ℝ) ≤ 3 * L * n := by
  intro I
  have hLn : 1 ≤ L * (n : ℝ) := by
    have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  by_cases hne : I.Nonempty
  · let mMin : ℕ := I.min' hne
    let mMax : ℕ := I.max' hne
    have hmin_mem : mMin ∈ I := Finset.min'_mem I hne
    have hmax_mem : mMax ∈ I := Finset.max'_mem I hne
    have hsub : I ⊆ Finset.Icc mMin mMax := fun m hm ↦
      Finset.mem_Icc.mpr ⟨Finset.min'_le I m hm, Finset.le_max' I m hm⟩
    have hcard_nat : #I ≤ mMax + 1 - mMin := by
      simpa only [Nat.card_Icc] using Finset.card_le_card hsub
    have hle : mMin ≤ mMax := Finset.min'_le I mMax hmax_mem
    have hcard_R : (#I : ℝ) ≤ (mMax : ℝ) + 1 - (mMin : ℝ) := by
      have hcast : (#I : ℝ) ≤ ((mMax + 1 - mMin : ℕ) : ℝ) := by exact_mod_cast hcard_nat
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one] at hcast
      exact hcast
    have hmin_abs : |(mMin : ℝ) - (n.choose 2 : ℝ) / 2| < L * n :=
      (Finset.mem_filter.mp hmin_mem).2
    have hmax_abs : |(mMax : ℝ) - (n.choose 2 : ℝ) / 2| < L * n :=
      (Finset.mem_filter.mp hmax_mem).2
    have hmin_gt : (n.choose 2 : ℝ) / 2 - L * n < (mMin : ℝ) := by
      linarith [(abs_lt.mp hmin_abs).1]
    have hmax_lt : (mMax : ℝ) < (n.choose 2 : ℝ) / 2 + L * n := by
      linarith [(abs_lt.mp hmax_abs).2]
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp only [Finset.card_empty, Nat.cast_zero]
    positivity

private lemma typicalWindow_mem_lt_choose_two {n : ℕ} {L : ℝ} (hn : 2 ≤ n)
    (hLn : 4 * L + 1 < (n : ℝ)) {m : ℕ}
    (hm : m ∈ (Finset.range (n.choose 2 + 1)).filter
      (fun k : ℕ ↦ |(k : ℝ) - (n.choose 2 : ℝ) / 2| < L * n)) :
    m < n.choose 2 := by
  have hm_abs : |(m : ℝ) - (n.choose 2 : ℝ) / 2| < L * n := (Finset.mem_filter.mp hm).2
  have hnat : 2 * n.choose 2 = n * (n - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]
  have hN_R : (2 : ℝ) * (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
    have hcast := congrArg (Nat.cast : ℕ → ℝ) hnat
    push_cast [Nat.cast_sub (by omega : 1 ≤ n)] at hcast
    exact hcast
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hLn_lt : L * (n : ℝ) < (n.choose 2 : ℝ) / 2 := by nlinarith
  have hm_lt_R : (m : ℝ) < (n.choose 2 : ℝ) := by linarith [(abs_lt.mp hm_abs).2]
  exact_mod_cast hm_lt_R

private lemma prob_unique_inter_typicalWindow_ge {n : ℕ} {δ L : ℝ} (hn : 2 ≤ n) (hL : 1 ≤ L)
    (hexp : 2 * Real.exp (-4 * L ^ 2) ≤ δ / 4) (H : SimpleGraph (Fin n))
    (hprob : δ / 2 ≤ (G(Fin n, halfUnit)).real
      {G : SimpleGraph (Fin n) | HasUniqueEmbedding G H}) :
    let I : Finset ℕ := (Finset.range (n.choose 2 + 1)).filter
      (fun m ↦ |(m : ℝ) - (n.choose 2 : ℝ) / 2| < L * n)
    δ / 4 ≤ (G(Fin n, halfUnit)).real
      ({G : SimpleGraph (Fin n) | HasUniqueEmbedding G H} ∩
        {G : SimpleGraph (Fin n) | G.edgeSet.ncard ∈ I}) := by
  intro I
  set N : ℕ := n.choose 2
  set A : Set (SimpleGraph (Fin n)) := {G | HasUniqueEmbedding G H}
  set B : Set (SimpleGraph (Fin n)) := {G | G.edgeSet.ncard ∈ I}
  set Bad : Set (SimpleGraph (Fin n)) :=
    {G | L * (n : ℝ) ≤ |(G.edgeSet.ncard : ℝ) - (N : ℝ) / 2|}
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hn)
  have h2N : (2 : ℝ) * (N : ℝ) ≤ (n : ℝ) ^ 2 := two_mul_choose_two_le_sq n
  have hexp_le : -2 * (L * (n : ℝ)) ^ 2 / (N : ℝ) ≤ -4 * L ^ 2 := by
    rw [div_le_iff₀ hN_pos]
    nlinarith [sq_nonneg L]
  have hBad : (G(Fin n, halfUnit)).real Bad ≤ δ / 4 := by
    have hconc := binomialRandom_half_real_abs_edgeSet_ncard_sub_ge_le (V := Fin n)
      (t := L * (n : ℝ)) (by positivity)
    simp only [Fintype.card_fin] at hconc
    calc
      (G(Fin n, halfUnit)).real Bad
        ≤ 2 * Real.exp (-2 * (L * (n : ℝ)) ^ 2 / (N : ℝ)) := hconc
      _ ≤ 2 * Real.exp (-4 * L ^ 2) := by
          gcongr
      _ ≤ δ / 4 := hexp
  have hsub : A ⊆ (A ∩ B) ∪ Bad := by
    intro G hGA
    by_cases hG : G ∈ Bad
    · exact Or.inr hG
    · left
      refine ⟨hGA, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩⟩
      · exact Nat.lt_succ_of_le (edgeSet_ncard_le_choose_two_fin G)
      · exact lt_of_not_ge hG
  have hle : (G(Fin n, halfUnit)).real A ≤
      (G(Fin n, halfUnit)).real (A ∩ B) + (G(Fin n, halfUnit)).real Bad :=
    (measureReal_mono hsub).trans (measureReal_union_le _ _)
  linarith

private lemma sum_edgeProcess_prob_ge {n : ℕ} {δ : ℝ} (hn : 1 ≤ n)
    (I : Finset ℕ) (hI_sub : ∀ m ∈ I, m ≤ n.choose 2) (H : SimpleGraph (Fin n))
    (hinter : δ / 4 ≤ (G(Fin n, halfUnit)).real
      ({G : SimpleGraph (Fin n) | HasUniqueEmbedding G H} ∩
        {G : SimpleGraph (Fin n) | G.edgeSet.ncard ∈ I})) :
    δ * (n : ℝ) / 8 ≤
      ∑ m ∈ I, (edgeOrderMeasure (Fin n)).real
        {σ : EdgeOrder (Fin n) | HasUniqueEmbedding (edgeProcessGraph σ m) H} := by
  classical
  set N : ℕ := n.choose 2
  set A : Set (SimpleGraph (Fin n)) := {G | HasUniqueEmbedding G H}
  set S : Set (SimpleGraph (Fin n)) := A ∩ {G | G.edgeSet.ncard ∈ I}
  have hmix := binomialRandom_real_apply_eq_sum_uniformRandom (V := Fin n) halfUnit S
  simp only [Fintype.card_fin] at hmix
  have hterm : ∀ m ∈ Finset.range (N + 1),
      ((N.choose m : ℝ) * (halfUnit : ℝ) ^ m * (1 - (halfUnit : ℝ)) ^ (N - m)) *
          (uniformRandom (Fin n) m).real S =
        if m ∈ I then
          (G(Fin n, halfUnit)).real {G : SimpleGraph (Fin n) | G.edgeSet.ncard = m} *
            (edgeOrderMeasure (Fin n)).real
              {σ : EdgeOrder (Fin n) | HasUniqueEmbedding (edgeProcessGraph σ m) H}
        else 0 := by
    intro m hm
    have hm_le : m ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hm_le' : m ≤ (Fintype.card (Fin n)).choose 2 := by
      simpa only [Fintype.card_fin] using hm_le
    have hwt : (G(Fin n, halfUnit)).real {G : SimpleGraph (Fin n) | G.edgeSet.ncard = m} =
        (N.choose m : ℝ) * (halfUnit : ℝ) ^ m * (1 - (halfUnit : ℝ)) ^ (N - m) := by
      rw [binomialRandom_real_edgeSet_ncard_eq]
      simp only [Fintype.card_fin]
      exact ite_eq_left hm_le
    rw [← hwt, ← edgeOrderMeasure_real_edgeProcessGraph_mem hm_le' S]
    split_ifs with hmI
    · congr 2
      ext σ
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, S, A,
        edgeSet_ncard_edgeProcessGraph σ hm_le', hmI, and_true]
    · have hemp : {σ : EdgeOrder (Fin n) | edgeProcessGraph σ m ∈ S} = ∅ := by
        ext σ
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false,
          S, edgeSet_ncard_edgeProcessGraph σ hm_le']
        exact fun h ↦ hmI h.2
      rw [hemp, measureReal_empty, mul_zero]
  have hsum_eq : (G(Fin n, halfUnit)).real S =
      ∑ m ∈ I,
        (G(Fin n, halfUnit)).real {G : SimpleGraph (Fin n) | G.edgeSet.ncard = m} *
          (edgeOrderMeasure (Fin n)).real
            {σ : EdgeOrder (Fin n) | HasUniqueEmbedding (edgeProcessGraph σ m) H} := by
    rw [hmix, Finset.sum_congr rfl hterm, ← Finset.sum_filter]
    have hfilt : (Finset.range (N + 1)).filter (· ∈ I) = I := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
      exact fun hm ↦ Nat.lt_succ_of_le (hI_sub m hm)
    rw [hfilt]
  have hanti : ∀ m : ℕ,
      (G(Fin n, halfUnit)).real {G : SimpleGraph (Fin n) | G.edgeSet.ncard = m} ≤
        2 / (n : ℝ) := fun m ↦ by
    have h := binomialRandom_half_real_edgeSet_ncard_eq_le_two_div (V := Fin n)
      (by simpa only [Fintype.card_fin] using hn) m
    simpa only [Fintype.card_fin] using h
  have hupper : (G(Fin n, halfUnit)).real S ≤
      (2 / (n : ℝ)) *
        ∑ m ∈ I, (edgeOrderMeasure (Fin n)).real
          {σ : EdgeOrder (Fin n) | HasUniqueEmbedding (edgeProcessGraph σ m) H} := by
    rw [hsum_eq, Finset.mul_sum]
    exact Finset.sum_le_sum fun m _ ↦
      mul_le_mul_of_nonneg_right (hanti m) measureReal_nonneg
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hcomb : δ / 4 ≤ (2 / (n : ℝ)) *
      ∑ m ∈ I, (edgeOrderMeasure (Fin n)).real
        {σ : EdgeOrder (Fin n) | HasUniqueEmbedding (edgeProcessGraph σ m) H} :=
    hinter.trans hupper
  have hmul := mul_le_mul_of_nonneg_left hcomb hn_pos.le
  have hcancel : (n : ℝ) * (2 / (n : ℝ)) = 2 := mul_div_cancel₀ 2 hn_pos.ne'
  rw [← mul_assoc, hcancel] at hmul
  linarith

private lemma prob_hittingCount_ge_of_sum_ge {n : ℕ} {δ L : ℝ} (hn : 1 ≤ n) (hδ : 0 < δ)
    (hL : 1 ≤ L) (I : Finset ℕ) (hI_card : (#I : ℝ) ≤ 3 * L * n)
    (H : SimpleGraph (Fin n))
    (hsum : δ * (n : ℝ) / 8 ≤
      ∑ m ∈ I, (edgeOrderMeasure (Fin n)).real
        {σ : EdgeOrder (Fin n) | HasUniqueEmbedding (edgeProcessGraph σ m) H}) :
    δ / (48 * L) ≤
      (edgeOrderMeasure (Fin n)).real
        {σ : EdgeOrder (Fin n) | Nat.ceil (δ * n / 16) ≤ hittingCount I H σ} := by
  classical
  set X : EdgeOrder (Fin n) → ℕ := hittingCount I H
  set N : ℕ := n.choose 2
  set r : ℕ := Nat.ceil (δ * (n : ℝ) / 16)
  set D : ℝ := (N.factorial : ℝ)
  have hD_pos : 0 < D := Nat.cast_pos.mpr (Nat.factorial_pos N)
  have hcard_EO : Fintype.card (EdgeOrder (Fin n)) = N.factorial := by
    simpa only [Fintype.card_fin] using card_edgeOrder (Fin n)
  have hsum_X :
      ∑ m ∈ I, (edgeOrderMeasure (Fin n)).real
          {σ : EdgeOrder (Fin n) | HasUniqueEmbedding (edgeProcessGraph σ m) H} =
        (∑ σ : EdgeOrder (Fin n), (X σ : ℝ)) / D := by
    have hterm : ∀ m ∈ I,
        (edgeOrderMeasure (Fin n)).real
            {σ : EdgeOrder (Fin n) | HasUniqueEmbedding (edgeProcessGraph σ m) H} =
          (∑ σ : EdgeOrder (Fin n),
            if HasUniqueEmbedding (edgeProcessGraph σ m) H then (1 : ℝ) else 0) / D := by
      intro m _
      rw [edgeOrderMeasure_real_apply]
      simp only [Fintype.card_fin]
      congr 1
      have hnc : {σ : EdgeOrder (Fin n) | HasUniqueEmbedding (edgeProcessGraph σ m) H}.ncard =
          #(Finset.univ.filter
            (fun σ : EdgeOrder (Fin n) ↦ HasUniqueEmbedding (edgeProcessGraph σ m) H)) := by
        rw [← Set.ncard_coe_finset]
        congr 1
        ext σ
        simp
      rw [hnc, Finset.card_filter]
      push_cast
      rfl
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp only [X, hittingCount_eq_card_filter, Finset.card_filter]
    push_cast
    rfl
  have hpt : ∀ σ : EdgeOrder (Fin n),
      (X σ : ℝ) ≤ δ * (n : ℝ) / 16 + if r ≤ X σ then 3 * L * (n : ℝ) else 0 := by
    intro σ
    by_cases hge : r ≤ X σ
    · rw [ite_eq_left hge]
      have hX_le_I : (X σ : ℝ) ≤ (#I : ℝ) := by
        rw [show X σ = #(I.filter (fun m ↦ HasUniqueEmbedding (edgeProcessGraph σ m) H)) from
          hittingCount_eq_card_filter I H σ]
        exact_mod_cast Finset.card_filter_le I _
      have hnonneg : 0 ≤ δ * (n : ℝ) / 16 := by positivity
      linarith
    · rw [ite_eq_right hge, add_zero]
      exact (Nat.lt_ceil.mp (lt_of_not_ge hge)).le
  have hsum_le : (∑ σ : EdgeOrder (Fin n), (X σ : ℝ)) / D ≤
      δ * (n : ℝ) / 16 +
        (3 * L * (n : ℝ)) *
          (edgeOrderMeasure (Fin n)).real {σ : EdgeOrder (Fin n) | r ≤ X σ} := by
    have hsum_pt : ∑ σ : EdgeOrder (Fin n), (X σ : ℝ) ≤
        D * (δ * (n : ℝ) / 16) +
          (3 * L * (n : ℝ)) * ({σ : EdgeOrder (Fin n) | r ≤ X σ}.ncard : ℝ) := by
      calc
        ∑ σ : EdgeOrder (Fin n), (X σ : ℝ)
          ≤ ∑ σ : EdgeOrder (Fin n),
              (δ * (n : ℝ) / 16 + if r ≤ X σ then 3 * L * (n : ℝ) else 0) :=
            Finset.sum_le_sum fun σ _ ↦ hpt σ
        _ = (∑ _σ : EdgeOrder (Fin n), δ * (n : ℝ) / 16) +
              ∑ σ : EdgeOrder (Fin n), (if r ≤ X σ then 3 * L * (n : ℝ) else 0) :=
            Finset.sum_add_distrib
        _ = D * (δ * (n : ℝ) / 16) +
              (3 * L * (n : ℝ)) * ({σ : EdgeOrder (Fin n) | r ≤ X σ}.ncard : ℝ) := by
            congr 1
            · rw [Finset.sum_const, Finset.card_univ, hcard_EO, nsmul_eq_mul]
            · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
                nsmul_eq_mul, mul_comm]
              congr 1
              rw [← Set.ncard_coe_finset]
              congr 2
              ext σ
              simp
    have hdiv := div_le_div_of_nonneg_right hsum_pt hD_pos.le
    rw [add_div, mul_div_cancel_left₀ _ hD_pos.ne',
      mul_div_assoc (3 * L * (n : ℝ))] at hdiv
    rw [edgeOrderMeasure_real_apply]
    simpa only [Fintype.card_fin] using hdiv
  have hstep : δ * (n : ℝ) / 16 ≤
      (3 * L * (n : ℝ)) * (edgeOrderMeasure (Fin n)).real {σ : EdgeOrder (Fin n) | r ≤ X σ} := by
    linarith [hsum.trans_eq hsum_X]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h3Ln_pos : 0 < 3 * L * (n : ℝ) := by positivity
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 48 * L)]
  have h1 : δ * (n : ℝ) ≤
      (48 * L * (n : ℝ)) * (edgeOrderMeasure (Fin n)).real {σ : EdgeOrder (Fin n) | r ≤ X σ} := by
    linarith
  nlinarith

private lemma exists_firstHitting_graph_cond_ge {n : ℕ} {c : ℝ} (hc : 0 < c)
    (I : Finset ℕ) (hI_sub : ∀ m ∈ I, m ≤ n.choose 2) (H : SimpleGraph (Fin n))
    {r : ℕ} (hr : 1 ≤ r)
    (hprob : c ≤ (edgeOrderMeasure (Fin n)).real
      {σ : EdgeOrder (Fin n) | r ≤ hittingCount I H σ}) :
    ∃ Gstar : SimpleGraph (Fin n),
      let F : Set (EdgeOrder (Fin n)) :=
        {σ | Gstar.edgeSet.ncard ∈ I ∧
          edgeProcessGraph σ Gstar.edgeSet.ncard = Gstar ∧
          HasUniqueEmbedding Gstar H ∧
          ∀ m ∈ I, m < Gstar.edgeSet.ncard → ¬ HasUniqueEmbedding (edgeProcessGraph σ m) H}
      F.Nonempty ∧
      IsPrefixEvent Gstar.edgeSet.ncard F ∧
      c ≤ ((edgeOrderMeasure (Fin n))[|F]).real
        {σ : EdgeOrder (Fin n) | r ≤ hittingCount I H σ} := by
  classical
  set E : Set (EdgeOrder (Fin n)) := {σ | r ≤ hittingCount I H σ}
  let F : SimpleGraph (Fin n) → Set (EdgeOrder (Fin n)) := fun Gstar ↦
    {σ | Gstar.edgeSet.ncard ∈ I ∧
      edgeProcessGraph σ Gstar.edgeSet.ncard = Gstar ∧
      HasUniqueEmbedding Gstar H ∧
      ∀ m ∈ I, m < Gstar.edgeSet.ncard → ¬ HasUniqueEmbedding (edgeProcessGraph σ m) H}
  have hF_pref : ∀ Gstar : SimpleGraph (Fin n), IsPrefixEvent Gstar.edgeSet.ncard (F Gstar) := by
    intro Gstar σ τ hστ
    have heq_m : edgeProcessGraph σ Gstar.edgeSet.ncard = Gstar ↔
        edgeProcessGraph τ Gstar.edgeSet.ncard = Gstar :=
      isPrefixEvent_preimage_edgeProcessGraph le_rfl {Gstar} σ τ hστ
    have hmin_iff :
        (∀ m ∈ I, m < Gstar.edgeSet.ncard → ¬ HasUniqueEmbedding (edgeProcessGraph σ m) H) ↔
        (∀ m ∈ I, m < Gstar.edgeSet.ncard → ¬ HasUniqueEmbedding (edgeProcessGraph τ m) H) := by
      refine forall_congr' fun m ↦ imp_congr_right fun _ ↦ imp_congr_right fun hlt ↦ not_congr ?_
      exact isPrefixEvent_preimage_edgeProcessGraph (le_of_lt hlt)
        {G : SimpleGraph (Fin n) | HasUniqueEmbedding G H} σ τ hστ
    simp only [F, Set.mem_ofPred_eq, heq_m, hmin_iff]
  have hF_disj :
      Set.PairwiseDisjoint (↑(Finset.univ : Finset (SimpleGraph (Fin n))) : Set _) F := by
    intro G₁ _ G₂ _ hne
    refine Set.disjoint_left.mpr fun σ hσ₁ hσ₂ ↦ hne ?_
    have hcard_eq : G₁.edgeSet.ncard = G₂.edgeSet.ncard := by
      by_contra hcard_ne
      rcases lt_or_gt_of_ne hcard_ne with hlt | hgt
      · exact hσ₂.2.2.2 G₁.edgeSet.ncard hσ₁.1 hlt (hσ₁.2.1.symm ▸ hσ₁.2.2.1)
      · exact hσ₁.2.2.2 G₂.edgeSet.ncard hσ₂.1 hgt (hσ₂.2.1.symm ▸ hσ₂.2.2.1)
    rw [← hσ₁.2.1, hcard_eq, hσ₂.2.1]
  have hE_cover : E = ⋃ Gstar ∈ (Finset.univ : Finset (SimpleGraph (Fin n))), F Gstar ∩ E := by
    ext σ
    simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left, Set.mem_inter_iff]
    refine ⟨fun hσ ↦ ?_, fun ⟨_, _, hσ⟩ ↦ hσ⟩
    let S : Finset ℕ := I.filter (fun m ↦ HasUniqueEmbedding (edgeProcessGraph σ m) H)
    have hσ_card : r ≤ #S := hittingCount_eq_card_filter I H σ ▸ hσ
    have hS_ne : S.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le (by omega : 0 < r) hσ_card)
    let m₁ : ℕ := S.min' hS_ne
    have hm₁_S : m₁ ∈ S := Finset.min'_mem S hS_ne
    have hm₁_I : m₁ ∈ I := (Finset.mem_filter.mp hm₁_S).1
    have hm₁_uniq : HasUniqueEmbedding (edgeProcessGraph σ m₁) H := (Finset.mem_filter.mp hm₁_S).2
    let Gstar : SimpleGraph (Fin n) := edgeProcessGraph σ m₁
    have hGstar_card : Gstar.edgeSet.ncard = m₁ := by
      apply edgeSet_ncard_edgeProcessGraph σ
      simpa only [Fintype.card_fin] using hI_sub m₁ hm₁_I
    refine ⟨Gstar, ⟨?_, ?_, hm₁_uniq, ?_⟩, hσ⟩
    · rwa [hGstar_card]
    · rw [hGstar_card]
    · intro m hmI hmlt huniq
      have hm_S : m ∈ S := Finset.mem_filter.mpr ⟨hmI, huniq⟩
      have hle : m₁ ≤ m := Finset.min'_le S m hm_S
      omega
  have hFE_disj :
      Set.PairwiseDisjoint (↑(Finset.univ : Finset (SimpleGraph (Fin n))) : Set _)
        (fun Gstar ↦ F Gstar ∩ E) := fun G₁ h₁ G₂ h₂ hne ↦
    (hF_disj h₁ h₂ hne).mono Set.inter_subset_left Set.inter_subset_left
  have hsum_FE : (edgeOrderMeasure (Fin n)).real E =
      ∑ Gstar : SimpleGraph (Fin n), (edgeOrderMeasure (Fin n)).real (F Gstar ∩ E) := by
    conv_lhs => rw [hE_cover]
    exact measureReal_biUnion_finset hFE_disj
      fun _ _ ↦ DiscreteMeasurableSpace.forall_measurableSet _
  have hsum_F_le :
      ∑ Gstar : SimpleGraph (Fin n), (edgeOrderMeasure (Fin n)).real (F Gstar) ≤ 1 := by
    rw [← measureReal_biUnion_finset hF_disj
      fun _ _ ↦ DiscreteMeasurableSpace.forall_measurableSet _]
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have hprod : ∀ Gstar : SimpleGraph (Fin n), (F Gstar).Nonempty →
      (edgeOrderMeasure (Fin n)).real (F Gstar ∩ E) =
        (edgeOrderMeasure (Fin n)).real (F Gstar) *
          ((edgeOrderMeasure (Fin n))[|F Gstar]).real E := by
    intro Gstar hne
    rw [edgeOrderMeasure_real_apply, edgeOrderMeasure_real_apply,
      cond_edgeOrderMeasure_real_apply hne]
    have hpos : ((F Gstar).ncard : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr ((Set.ncard_pos (Set.toFinite _)).mpr hne).ne'
    field_simp [hpos]
  by_contra hno
  have hlt_of_ne : ∀ Gstar : SimpleGraph (Fin n), (F Gstar).Nonempty →
      ((edgeOrderMeasure (Fin n))[|F Gstar]).real E < c := by
    intro Gstar hne
    by_contra hge
    exact hno ⟨Gstar, hne, hF_pref Gstar, not_lt.mp hge⟩
  have hE_ne : E.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty.mp hemp, measureReal_empty] at hprob
    linarith
  obtain ⟨σ₀, hσ₀⟩ := hE_ne
  rw [hE_cover] at hσ₀
  simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left, Set.mem_inter_iff] at hσ₀
  obtain ⟨G₀, hG₀F, _⟩ := hσ₀
  have hG₀_ne : (F G₀).Nonempty := ⟨σ₀, hG₀F⟩
  have hlt_all : ∀ Gstar ∈ (Finset.univ : Finset (SimpleGraph (Fin n))),
      (edgeOrderMeasure (Fin n)).real (F Gstar ∩ E) ≤
        c * (edgeOrderMeasure (Fin n)).real (F Gstar) := by
    intro Gstar _
    by_cases hne : (F Gstar).Nonempty
    · rw [hprod Gstar hne, mul_comm]
      exact mul_le_mul_of_nonneg_right (hlt_of_ne Gstar hne).le measureReal_nonneg
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.empty_inter, measureReal_empty, mul_zero]
  have hlt_strict :
      (edgeOrderMeasure (Fin n)).real (F G₀ ∩ E) <
        c * (edgeOrderMeasure (Fin n)).real (F G₀) := by
    rw [hprod G₀ hG₀_ne, mul_comm]
    exact mul_lt_mul_of_pos_right (hlt_of_ne G₀ hG₀_ne)
      (edgeOrderMeasure_real_pos_of_nonempty hG₀_ne)
  have hsum_lt :
      ∑ Gstar : SimpleGraph (Fin n), (edgeOrderMeasure (Fin n)).real (F Gstar ∩ E) <
        ∑ Gstar : SimpleGraph (Fin n), c * (edgeOrderMeasure (Fin n)).real (F Gstar) :=
    Finset.sum_lt_sum hlt_all ⟨G₀, Finset.mem_univ G₀, hlt_strict⟩
  rw [← Finset.mul_sum] at hsum_lt
  have hbound : c * ∑ Gstar : SimpleGraph (Fin n), (edgeOrderMeasure (Fin n)).real (F Gstar) ≤ c :=
    by nlinarith
  linarith

private lemma cond_prob_le_ratio_pow {n : ℕ} {c : ℝ} (hc : 0 < c)
    (I : Finset ℕ) (hI_lt : ∀ m ∈ I, m < n.choose 2) (H : SimpleGraph (Fin n))
    {r : ℕ} (hr : 1 ≤ r)
    {Gstar : SimpleGraph (Fin n)}
    (hF_ne : ({σ : EdgeOrder (Fin n) |
      Gstar.edgeSet.ncard ∈ I ∧
      edgeProcessGraph σ Gstar.edgeSet.ncard = Gstar ∧
      HasUniqueEmbedding Gstar H ∧
      ∀ m ∈ I, m < Gstar.edgeSet.ncard → ¬ HasUniqueEmbedding (edgeProcessGraph σ m) H}).Nonempty)
    (hF_pref : IsPrefixEvent Gstar.edgeSet.ncard
      {σ : EdgeOrder (Fin n) |
        Gstar.edgeSet.ncard ∈ I ∧
        edgeProcessGraph σ Gstar.edgeSet.ncard = Gstar ∧
        HasUniqueEmbedding Gstar H ∧
        ∀ m ∈ I, m < Gstar.edgeSet.ncard → ¬ HasUniqueEmbedding (edgeProcessGraph σ m) H})
    (hcond : c ≤ ((edgeOrderMeasure (Fin n))[|{σ : EdgeOrder (Fin n) |
      Gstar.edgeSet.ncard ∈ I ∧
      edgeProcessGraph σ Gstar.edgeSet.ncard = Gstar ∧
      HasUniqueEmbedding Gstar H ∧
      ∀ m ∈ I, m < Gstar.edgeSet.ncard → ¬ HasUniqueEmbedding (edgeProcessGraph σ m) H}]).real
      {σ : EdgeOrder (Fin n) | r ≤ hittingCount I H σ}) :
    c ≤ ((H.edgeSet.ncard : ℝ) / (n.choose 2 : ℝ)) ^ (r - 1) := by
  classical
  set N : ℕ := n.choose 2
  set m₁ : ℕ := Gstar.edgeSet.ncard
  set m₂ : ℕ := m₁ + (r - 1)
  set F : Set (EdgeOrder (Fin n)) :=
    {σ | m₁ ∈ I ∧ edgeProcessGraph σ m₁ = Gstar ∧ HasUniqueEmbedding Gstar H ∧
      ∀ m ∈ I, m < m₁ → ¬ HasUniqueEmbedding (edgeProcessGraph σ m) H}
  set E : Set (EdgeOrder (Fin n)) :=
    {σ | r ≤ hittingCount I H σ}
  have ⟨σ₁, hσ₁⟩ := hF_ne
  have hm₁_I : m₁ ∈ I := hσ₁.1
  have hm₁_lt_N : m₁ < N := hI_lt m₁ hm₁_I
  have hGstar_uniq : HasUniqueEmbedding Gstar H := hσ₁.2.2.1
  obtain ⟨π, _⟩ := (hasUniqueEmbedding_iff Gstar H).mp hGstar_uniq
  have hGstar_le : Gstar ≤ H.comap π := le_comap_copy π
  have hcomap_card : (H.comap π).edgeSet.ncard = H.edgeSet.ncard :=
    edgeSet_ncard_comap_of_injective H π.injective
  have hFE_ne : (F ∩ E).Nonempty := by
    by_contra hemp
    rw [cond_edgeOrderMeasure_real_apply hF_ne, Set.not_nonempty_iff_eq_empty.mp hemp,
      Set.ncard_empty, Nat.cast_zero, zero_div] at hcond
    linarith
  have hm₂_le_of_mem : ∀ σ ∈ F ∩ E, ∃ mMax : ℕ, m₂ ≤ mMax ∧ mMax ≤ N ∧
      HasUniqueEmbedding (edgeProcessGraph σ mMax) H := by
    intro σ ⟨hσF, hσE⟩
    let S : Finset ℕ := I.filter (fun m ↦ HasUniqueEmbedding (edgeProcessGraph σ m) H)
    have hσE' : r ≤ #S := hittingCount_eq_card_filter I H σ ▸ hσE
    have hS_ne : S.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le (by omega : 0 < r) hσE')
    let mMax : ℕ := S.max' hS_ne
    have hmMax_S : mMax ∈ S := Finset.max'_mem S hS_ne
    have hmMax_I : mMax ∈ I := (Finset.mem_filter.mp hmMax_S).1
    have hmMax_uniq : HasUniqueEmbedding (edgeProcessGraph σ mMax) H :=
      (Finset.mem_filter.mp hmMax_S).2
    have hS_sub : S ⊆ Finset.Icc m₁ mMax := by
      intro m hmS
      have hmI : m ∈ I := (Finset.mem_filter.mp hmS).1
      have hm_uniq : HasUniqueEmbedding (edgeProcessGraph σ m) H := (Finset.mem_filter.mp hmS).2
      have hm_ge : m₁ ≤ m := by
        by_contra hlt
        exact hσF.2.2.2 m hmI (lt_of_not_ge hlt) hm_uniq
      exact Finset.mem_Icc.mpr ⟨hm_ge, Finset.le_max' S m hmS⟩
    have hm₁_S : m₁ ∈ S := Finset.mem_filter.mpr ⟨hm₁_I, hσF.2.1.symm ▸ hGstar_uniq⟩
    have hm₁_le_max : m₁ ≤ mMax := Finset.le_max' S m₁ hm₁_S
    have hcard_le : r ≤ mMax + 1 - m₁ := by
      calc
        r ≤ #S := hσE'
        _ ≤ #(Finset.Icc m₁ mMax) := Finset.card_le_card hS_sub
        _ = mMax + 1 - m₁ := Nat.card_Icc m₁ mMax
    exact ⟨mMax, by omega, (hI_lt mMax hmMax_I).le, hmMax_uniq⟩
  obtain ⟨σ₀, hσ₀⟩ := hFE_ne
  obtain ⟨mMax₀, hm₂_le₀, hmMax₀_le, _⟩ := hm₂_le_of_mem σ₀ hσ₀
  have hm₂_le_N : m₂ ≤ N := le_trans hm₂_le₀ hmMax₀_le
  have hFE_sub : F ∩ E ⊆ F ∩ {σ : EdgeOrder (Fin n) | edgeProcessGraph σ m₂ ≤ H.comap π} := by
    intro σ hσ
    obtain ⟨mMax, hm₂_le, _, hmMax_uniq⟩ := hm₂_le_of_mem σ hσ
    have hG₁₂ : Gstar ≤ edgeProcessGraph σ m₂ :=
      hσ.1.2.1 ▸ edgeProcessGraph_mono σ (Nat.le_add_right m₁ (r - 1))
    have hG₂₃ : edgeProcessGraph σ m₂ ≤ edgeProcessGraph σ mMax :=
      edgeProcessGraph_mono σ hm₂_le
    have hG₂_uniq : HasUniqueEmbedding (edgeProcessGraph σ m₂) H :=
      hasUniqueEmbedding_of_le_of_le hG₁₂ hG₂₃ hGstar_uniq hmMax_uniq
    exact ⟨hσ.1, le_comap_of_hasUniqueEmbedding hG₁₂ hGstar_uniq hG₂_uniq π⟩
  have hcond_le : ((edgeOrderMeasure (Fin n))[|F]).real E ≤
      ((edgeOrderMeasure (Fin n))[|F]).real
        {σ : EdgeOrder (Fin n) | edgeProcessGraph σ m₂ ≤ H.comap π} := by
    rw [cond_edgeOrderMeasure_real_apply hF_ne, cond_edgeOrderMeasure_real_apply hF_ne]
    exact div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (Set.ncard_le_ncard hFE_sub (Set.toFinite _))) (Nat.cast_nonneg _)
  have htrans := cond_edgeOrderMeasure_real_edgeProcessGraph_le_of_isPrefixEvent (V := Fin n)
    (m₁ := m₁) (m₂ := m₂) (Nat.le_add_right m₁ (r - 1))
    (by simpa only [Fintype.card_fin] using hm₂_le_N)
    hGstar_le hF_pref hF_ne (fun σ hσ ↦ hσ.2.1)
  simp only [Fintype.card_fin, hcomap_card, show m₂ - m₁ = r - 1 by omega] at htrans
  have hH_le_N : H.edgeSet.ncard ≤ N := edgeSet_ncard_le_choose_two_fin H
  have hm₁_le_H : m₁ ≤ H.edgeSet.ncard := by
    rw [← hcomap_card]
    exact Set.ncard_le_ncard (Gstar.edgeSet_subset_edgeSet.mpr hGstar_le) (Set.toFinite _)
  have hratio_pow :
      ((H.edgeSet.ncard - m₁).choose (r - 1) : ℝ) / ((N - m₁).choose (r - 1) : ℝ) ≤
        (((H.edgeSet.ncard - m₁ : ℕ) : ℝ) / ((N - m₁ : ℕ) : ℝ)) ^ (r - 1) :=
    choose_div_choose_le_pow (Nat.sub_le_sub_right hH_le_N m₁) (by omega) (by omega)
  have hfrac_le :
      ((H.edgeSet.ncard - m₁ : ℕ) : ℝ) / ((N - m₁ : ℕ) : ℝ) ≤
        (H.edgeSet.ncard : ℝ) / (N : ℝ) := by
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega)),
      Nat.cast_sub hm₁_le_H, Nat.cast_sub hm₁_lt_N.le]
    have hH_le_N_R : (H.edgeSet.ncard : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hH_le_N
    have hm₁_nn : (0 : ℝ) ≤ (m₁ : ℝ) := Nat.cast_nonneg m₁
    nlinarith
  have hpow_le :
      (((H.edgeSet.ncard - m₁ : ℕ) : ℝ) / ((N - m₁ : ℕ) : ℝ)) ^ (r - 1) ≤
        ((H.edgeSet.ncard : ℝ) / (N : ℝ)) ^ (r - 1) :=
    pow_le_pow_left₀ (by positivity) hfrac_le (r - 1)
  exact hcond.trans (hcond_le.trans (htrans.le.trans (hratio_pow.trans hpow_le)))

end DenseReductionAux

/-! ### 3. Main Edge-Density Reduction Theorem -/

section MainTheorem

/-- **Reduction to very dense host graphs**: for every `δ > 0`, there exists a constant `C ≥ 0`
such that for every `n : ℕ` and every host graph `H : SimpleGraph (Fin n)`, if
`G ~ G(Fin n, 1/2)` has a unique embedding into `H` with probability at least `δ / 2`, then
`H` has at least `n.choose 2 - C * n` edges. -/
theorem exists_edge_lower_bound_of_binomialRandom_hasUniqueEmbedding_ge
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (H : SimpleGraph (Fin n)),
      δ / 2 ≤ (G(Fin n, ⟨1 / 2, by norm_num, by norm_num⟩)).real
        {G : SimpleGraph (Fin n) | HasUniqueEmbedding G H} →
      (n.choose 2 : ℝ) - C * n ≤ (H.edgeSet.ncard : ℝ) := by
  let L : ℝ := max 1 (Real.sqrt (Real.log (8 / δ) / 4) + 1)
  have hL_one : 1 ≤ L := le_max_left _ _
  have hexp_L : 2 * Real.exp (-4 * L ^ 2) ≤ δ / 4 := two_mul_exp_neg_four_sq_le hδ
  let N₀ : ℕ := max 2 (max (Nat.ceil (4 * L + 2)) (Nat.ceil (272 / δ)))
  let C : ℝ := max (N₀ : ℝ) ((17 / (2 * δ)) * (max 0 (Real.log (48 * L / δ)) + 1))
  have hC_nn : 0 ≤ C := le_trans (Nat.cast_nonneg N₀) (le_max_left _ _)
  refine ⟨C, hC_nn, fun n H hprob ↦ ?_⟩
  by_cases hn_small : n < N₀
  · have hchoose_le : (n.choose 2 : ℝ) ≤ C * (n : ℝ) := by
      have h2 : (2 : ℝ) * (n.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 := two_mul_choose_two_le_sq n
      have hn_le_C : (n : ℝ) ≤ C :=
        (Nat.cast_le.mpr hn_small.le).trans (le_max_left _ _)
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    linarith [Nat.cast_nonneg (α := ℝ) H.edgeSet.ncard]
  · push Not at hn_small
    have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn_small
    have hn1 : 1 ≤ n := by omega
    have h4L : 4 * L + 1 < (n : ℝ) := by
      have hceil : 4 * L + 2 ≤ (Nat.ceil (4 * L + 2) : ℝ) := Nat.le_ceil _
      have hle : (Nat.ceil (4 * L + 2) : ℝ) ≤ (n : ℝ) :=
        Nat.cast_le.mpr (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn_small)
      linarith
    have h272 : 272 ≤ δ * (n : ℝ) := by
      have hceil : 272 / δ ≤ (Nat.ceil (272 / δ) : ℝ) := Nat.le_ceil _
      have hle : (Nat.ceil (272 / δ) : ℝ) ≤ (n : ℝ) :=
        Nat.cast_le.mpr (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn_small)
      have hdiv : 272 / δ ≤ (n : ℝ) := hceil.trans hle
      linarith [(div_le_iff₀ hδ).mp hdiv]
    set N : ℕ := n.choose 2
    let I : Finset ℕ := (Finset.range (N + 1)).filter
      (fun m ↦ |(m : ℝ) - (N : ℝ) / 2| < L * n)
    have hI_lt : ∀ m ∈ I, m < N := fun m hm ↦ typicalWindow_mem_lt_choose_two hn2 h4L hm
    have hI_sub : ∀ m ∈ I, m ≤ N := fun m hm ↦ (hI_lt m hm).le
    have hI_card : (#I : ℝ) ≤ 3 * L * n := typicalWindow_card_le hn1 hL_one
    have hinter := prob_unique_inter_typicalWindow_ge hn2 hL_one hexp_L H hprob
    have hsum := sum_edgeProcess_prob_ge hn1 I hI_sub H hinter
    have hhit := prob_hittingCount_ge_of_sum_ge hn1 hδ hL_one I hI_card H hsum
    set r : ℕ := Nat.ceil (δ * (n : ℝ) / 16)
    have hr_ge_17 : (17 : ℝ) ≤ (r : ℝ) := le_trans (by linarith) (Nat.le_ceil _)
    have hr1 : 1 ≤ r := by
      have : (1 : ℝ) ≤ (r : ℝ) := by linarith
      exact_mod_cast this
    have hr_sub_ge : δ * (n : ℝ) / 17 ≤ ((r - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hr1, Nat.cast_one]
      have hceil : δ * (n : ℝ) / 16 ≤ (r : ℝ) := Nat.le_ceil _
      linarith
    have hc_pos : 0 < δ / (48 * L) := by positivity
    obtain ⟨Gstar, hF_ne, hF_pref, hcond⟩ :=
      exists_firstHitting_graph_cond_ge hc_pos I hI_sub H hr1 hhit
    have hratio : δ / (48 * L) ≤ ((H.edgeSet.ncard : ℝ) / (N : ℝ)) ^ (r - 1) :=
      cond_prob_le_ratio_pow hc_pos I hI_lt H hr1 hF_ne hF_pref hcond
    by_contra hlt
    push Not at hlt
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hn2)
    have hbase : (H.edgeSet.ncard : ℝ) / (N : ℝ) ≤ Real.exp (-C * (n : ℝ) / (N : ℝ)) := by
      have h1 : (H.edgeSet.ncard : ℝ) / (N : ℝ) ≤ 1 - C * (n : ℝ) / (N : ℝ) := by
        have hdiv := div_le_div_of_nonneg_right hlt.le hN_pos.le
        rwa [sub_div, div_self hN_pos.ne'] at hdiv
      have h2 := Real.add_one_le_exp (-C * (n : ℝ) / (N : ℝ))
      linarith [show -C * (n : ℝ) / (N : ℝ) = -(C * (n : ℝ) / (N : ℝ)) by ring]
    have hpow_exp : ((H.edgeSet.ncard : ℝ) / (N : ℝ)) ^ (r - 1) ≤
        Real.exp (-2 * C * δ / 17) := by
      calc
        ((H.edgeSet.ncard : ℝ) / (N : ℝ)) ^ (r - 1)
          ≤ (Real.exp (-C * (n : ℝ) / (N : ℝ))) ^ (r - 1) :=
            pow_le_pow_left₀ (by positivity) hbase (r - 1)
        _ = Real.exp (((r - 1 : ℕ) : ℝ) * (-C * (n : ℝ) / (N : ℝ))) :=
            (Real.exp_nat_mul _ _).symm
        _ ≤ Real.exp (-2 * C * δ / 17) := by
            apply Real.exp_le_exp.mpr
            have h2N : (2 : ℝ) * (N : ℝ) ≤ (n : ℝ) ^ 2 := two_mul_choose_two_le_sq n
            have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
            have hnum : 2 * C * δ * (N : ℝ) / 17 ≤ ((r - 1 : ℕ) : ℝ) * C * (n : ℝ) := by
              have hA : (δ * (n : ℝ) / 17) * (C * (n : ℝ)) ≤
                  ((r - 1 : ℕ) : ℝ) * (C * (n : ℝ)) :=
                mul_le_mul_of_nonneg_right hr_sub_ge (mul_nonneg hC_nn hn_nn)
              have hB : 2 * C * δ * (N : ℝ) / 17 ≤ (δ * (n : ℝ) / 17) * (C * (n : ℝ)) := by
                have hCδ_nn : 0 ≤ C * δ / 17 := by positivity
                calc
                  2 * C * δ * (N : ℝ) / 17 = (C * δ / 17) * (2 * (N : ℝ)) := by ring
                  _ ≤ (C * δ / 17) * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_left h2N hCδ_nn
                  _ = (δ * (n : ℝ) / 17) * (C * (n : ℝ)) := by ring
              linarith
            have hdiv := div_le_div_of_nonneg_right hnum hN_pos.le
            have hsimp1 : 2 * C * δ * (N : ℝ) / 17 / (N : ℝ) = 2 * C * δ / 17 := by
              field_simp [hN_pos.ne']
            rw [hsimp1] at hdiv
            have hsimp2 : ((r - 1 : ℕ) : ℝ) * (-C * (n : ℝ) / (N : ℝ)) =
                -(((r - 1 : ℕ) : ℝ) * C * (n : ℝ) / (N : ℝ)) := by ring
            linarith
    have hexp_lt : Real.exp (-2 * C * δ / 17) < δ / (48 * L) := by
      have hC_ge : (17 / (2 * δ)) * (max 0 (Real.log (48 * L / δ)) + 1) ≤ C := le_max_right _ _
      have hprod_ge : max 0 (Real.log (48 * L / δ)) + 1 ≤ 2 * C * δ / 17 := by
        have hmul := mul_le_mul_of_nonneg_left hC_ge (by positivity : (0 : ℝ) ≤ 2 * δ / 17)
        have hcancel : (2 * δ / 17) * (17 / (2 * δ)) = 1 := by field_simp [hδ.ne']
        rw [← mul_assoc, hcancel, one_mul] at hmul
        linarith [show (2 * δ / 17) * C = 2 * C * δ / 17 by ring]
      have hlt_exp : -2 * C * δ / 17 < -Real.log (48 * L / δ) := by
        linarith [le_max_right 0 (Real.log (48 * L / δ))]
      have hexp_log : Real.exp (-Real.log (48 * L / δ)) = δ / (48 * L) := by
        rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
      calc
        Real.exp (-2 * C * δ / 17) < Real.exp (-Real.log (48 * L / δ)) :=
          Real.exp_lt_exp.mpr hlt_exp
        _ = δ / (48 * L) := hexp_log
    linarith

end MainTheorem

end Papers.arxiv_2410_16233
