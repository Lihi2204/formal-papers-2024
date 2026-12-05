module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail Tuzhilin, "Relations between
   average shortest path length and another centralities in graphs", arXiv:2412.03601 (v1),
   https://arxiv.org/abs/2412.03601, DOI: https://doi.org/10.31857/S0005231025050072. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2412.03601/README.md.
-/

public import «Papers».arxiv_2412_03601.StressCentrality

import PaperLib.Combinatorics.SimpleGraph.BoxProductMetric
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Clustering Coefficient, Mean Distance, Star Graphs, and Geodetic Errata

This module formalizes Theorem 6 (`\label{thm6}`) and its strictness remark from Section 3 of
Mikhail Tuzhilin, *"Relations between average shortest path length and another centralities in
graphs"* (`arXiv:2412.03601v1`), provides the corrected pendant-vertex formulation when
non-pendant vertices are averaged over `nonPendantVertices G`, evaluates star graphs `starGraph`,
and constructs counterexamples documenting two mathematical discrepancies in the compiled source.

## Main declarations

* `Papers.«arxiv-2412.03601».one_sub_localClusteringCoeff_le_of_no_pendant` and
  `Papers.«arxiv-2412.03601».one_sub_localClusteringCoeff_lt_of_no_pendant` (Theorem 6):
  pendant-free geodetic bound
  `1 - C_WS(G) ≤ (1 / n) * ∑ i, (L(G) - 1) * (n - 1) / (d_i * (d_i - 1))`
  and strict inequality when `∃ i j, d_i < d_j ∧ Str(i) < Str(j)`.
* `Papers.«arxiv-2412.03601».bowtieGraph` and
  `Papers.«arxiv-2412.03601».bowtieGraph_strict_thm6_witness`: 5-vertex friendship / bowtie graph
  jointly satisfying every hypothesis of strict Theorem 6.
* `Papers.«arxiv-2412.03601».one_sub_localClusteringCoeff_le_repaired` and
  `Papers.«arxiv-2412.03601».one_sub_localClusteringCoeff_le_of_all_pendant`: corrected general
  Theorem 6 dividing the non-pendant sum by `(nonPendantVertices G).card` (and handling the
  all-pendant case).
* `Papers.«arxiv-2412.03601».isGeodetic_starGraph`, `meanDist_starGraph`,
  `localClusteringCoeff_starGraph`, `pendantCount_starGraph`,
  `one_sub_localClusteringCoeff_eq_repaired_starGraph`, and
  `starGraph_strict_pair_repaired_equality`: exact star-graph evaluations achieving equality in
  the repaired Theorem 6 for all `m ≥ 2` despite `d_1 < d_0 ∧ Str(1) < Str(0)`.
* `Papers.«arxiv-2412.03601».not_thm6_literal_starGraph`, `not_thm6_literal_starGraph_three`, and
  `top_fin_four_isGeodetic_and_has_even_cycle`: compiled-source discrepancy counterexamples.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2412.03601v1`), Section 2
(geodetic remark, line `104`) and Section 3 (Theorem 6 `\label{thm6}`, strictness remark, and
star-graph discussion, lines `309–333`). See `README.md#formalization-notes` for discussion of
the pendant-vertex normalization, strictness remark, and geodetic even-cycle remark.
-/

public section

namespace Papers.arxiv_2412_03601

open SimpleGraph

section ChebyshevHelpers

private lemma two_mul_chebyshev_sum_eq {ι : Type*} (s : Finset ι) (f g : ι → ℝ) :
    2 * ((s.card : ℝ) * ∑ x ∈ s, f x * g x - (∑ x ∈ s, f x) * ∑ x ∈ s, g x) =
      ∑ x ∈ s, ∑ y ∈ s, (f x - f y) * (g x - g y) := by
  have hexp : ∀ x ∈ s, ∀ y ∈ s, (f x - f y) * (g x - g y) =
      f x * g x - f x * g y - f y * g x + f y * g y := fun _ _ _ _ ↦ by ring
  rw [Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun y hy ↦ hexp x hx y hy]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hxx : (∑ x ∈ s, ∑ _y ∈ s, f x * g x) = (s.card : ℝ) * ∑ x ∈ s, f x * g x := by
    simp [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum, mul_comm]
  have hyy : (∑ _x ∈ s, ∑ y ∈ s, f y * g y) = (s.card : ℝ) * ∑ y ∈ s, f y * g y := by
    simp [Finset.sum_const, nsmul_eq_mul]
  have hxy : (∑ x ∈ s, ∑ y ∈ s, f x * g y) = (∑ x ∈ s, f x) * ∑ y ∈ s, g y := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum ..).symm
  have hyx : (∑ x ∈ s, ∑ y ∈ s, f y * g x) = (∑ y ∈ s, f y) * ∑ x ∈ s, g x := by
    rw [Finset.sum_comm, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum ..).symm
  rw [hxx, hyy, hxy, hyx]
  ring

private lemma chebyshev_anti_mono_sum_le {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (h : ∀ x ∈ s, ∀ y ∈ s, (f x - f y) * (g x - g y) ≤ 0) :
    (s.card : ℝ) * ∑ x ∈ s, f x * g x ≤ (∑ x ∈ s, f x) * ∑ x ∈ s, g x := by
  have hsum : ∑ x ∈ s, ∑ y ∈ s, (f x - f y) * (g x - g y) ≤ 0 :=
    Finset.sum_nonpos fun x hx ↦ Finset.sum_nonpos fun y hy ↦ h x hx y hy
  linarith [two_mul_chebyshev_sum_eq s f g]

private lemma chebyshev_anti_mono_sum_lt {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (h : ∀ x ∈ s, ∀ y ∈ s, (f x - f y) * (g x - g y) ≤ 0) {i j : ι} (hi : i ∈ s) (hj : j ∈ s)
    (hf : f i < f j) (hg : g j < g i) :
    (s.card : ℝ) * ∑ x ∈ s, f x * g x < (∑ x ∈ s, f x) * ∑ x ∈ s, g x := by
  have hneg : 0 < -((f i - f j) * (g i - g j)) := by nlinarith only [hf, hg]
  have hnonneg : ∀ x ∈ s, ∀ y ∈ s, 0 ≤ -((f x - f y) * (g x - g y)) :=
    fun x hx y hy ↦ neg_nonneg.mpr (h x hx y hy)
  have hinner : -((f i - f j) * (g i - g j)) ≤ ∑ y ∈ s, -((f i - f y) * (g i - g y)) :=
    Finset.single_le_sum (fun y hy ↦ hnonneg i hi y hy) hj
  have houter : (∑ y ∈ s, -((f i - f y) * (g i - g y))) ≤
      ∑ x ∈ s, ∑ y ∈ s, -((f x - f y) * (g x - g y)) :=
    Finset.single_le_sum (fun x hx ↦ Finset.sum_nonneg fun y hy ↦ hnonneg x hx y hy) hi
  have hnegsum : 0 < ∑ x ∈ s, ∑ y ∈ s, -((f x - f y) * (g x - g y)) :=
    lt_of_lt_of_le hneg (hinner.trans houter)
  simp only [Finset.sum_neg_distrib] at hnegsum
  linarith [two_mul_chebyshev_sum_eq s f g]

private lemma invDeg_antimono {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    (1 : ℝ) / ((b : ℝ) * ((b : ℝ) - 1)) ≤ 1 / ((a : ℝ) * ((a : ℝ) - 1)) := by
  have haR : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have habR : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
  exact one_div_le_one_div_of_le (by nlinarith only [haR]) (by nlinarith only [haR, habR])

private lemma invDeg_strict_antimono {a b : ℕ} (ha : 2 ≤ a) (hab : a < b) :
    (1 : ℝ) / ((b : ℝ) * ((b : ℝ) - 1)) < 1 / ((a : ℝ) * ((a : ℝ) - 1)) := by
  have haR : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have habR : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
  exact one_div_lt_one_div_of_lt (by nlinarith only [haR]) (by nlinarith only [haR, habR])

private lemma chebyshev_stress_invDeg_pair_nonpos {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (s : Finset V) (hs : ∀ i ∈ s, 2 ≤ G.degree i)
    (hmono : ∀ i j : V, G.degree i ≤ G.degree j → G.stressCentrality i ≤ G.stressCentrality j) :
    ∀ x ∈ s, ∀ y ∈ s,
      ((G.stressCentrality x : ℝ) - (G.stressCentrality y : ℝ)) *
        ((1 : ℝ) / ((G.degree x : ℝ) * ((G.degree x : ℝ) - 1)) -
          1 / ((G.degree y : ℝ) * ((G.degree y : ℝ) - 1))) ≤ 0 := by
  intro x hx y hy
  rcases le_total (G.degree x) (G.degree y) with hxy | hyx
  · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (Nat.cast_le.mpr (hmono x y hxy)))
      (sub_nonneg.mpr (invDeg_antimono (hs x hx) hxy))
  · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (Nat.cast_le.mpr (hmono y x hyx)))
      (sub_nonpos.mpr (invDeg_antimono (hs y hy) hyx))

private lemma one_le_degree_of_connected {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcard : 2 ≤ Fintype.card V) (hG : G.Connected) (i : V) :
    1 ≤ G.degree i := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨j, hji⟩ := exists_ne i
  obtain ⟨p⟩ := hG i j
  cases p with
  | nil => exact (hji rfl).elim
  | @cons _ w _ hadj _ =>
    rw [← card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨w, (G.mem_neighborFinset i w).mpr hadj⟩

end ChebyshevHelpers

section TheoremSix

variable {V : Type*}

private lemma sum_stress_div_card_eq_meanDist_mul [Fintype V] {G : SimpleGraph V}
    (hcard : 2 ≤ Fintype.card V) (hG : G.IsGeodetic) :
    (∑ i : V, (G.stressCentrality i : ℝ)) / (Fintype.card V : ℝ) =
      (G.meanDist - 1) * ((Fintype.card V : ℝ) - 1) := by
  have hn : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hcard
  have hn_ne : (Fintype.card V : ℝ) ≠ 0 := by linarith
  have hn1_ne : (Fintype.card V : ℝ) - 1 ≠ 0 := by linarith
  rw [isGeodetic_meanDist_eq_one_add_avg_stressCentrality hcard hG]
  field_simp [hn_ne, hn1_ne]
  ring

private lemma scaled_invDeg_sum_eq [Fintype V] {G : SimpleGraph V} (hcard : 2 ≤ Fintype.card V)
    (hG : G.IsGeodetic) [DecidableRel G.Adj] (s : Finset V)
    (hs : (∑ i ∈ s, (1 : ℝ) / ((G.degree i : ℝ) * ((G.degree i : ℝ) - 1))) =
      ∑ i : V, 1 / ((G.degree i : ℝ) * ((G.degree i : ℝ) - 1))) (d : ℝ) :
    (((∑ i : V, (G.stressCentrality i : ℝ)) / (Fintype.card V : ℝ)) *
        ∑ i ∈ s, 1 / ((G.degree i : ℝ) * ((G.degree i : ℝ) - 1))) / d =
      (∑ i : V, ((G.meanDist - 1) * ((Fintype.card V : ℝ) - 1)) /
        ((G.degree i : ℝ) * ((G.degree i : ℝ) - 1))) / d := by
  rw [hs, sum_stress_div_card_eq_meanDist_mul hcard hG, Finset.mul_sum]
  refine congrArg (· / d) (Finset.sum_congr rfl fun i _ ↦ ?_)
  ring

/-- **Theorem 6** (`arXiv:2412.03601v1`, Section 3, Theorem 6, pendant-free case): if `G` is
finite geodetic on `n ≥ 2` vertices with no pendant vertices and `d_i ≤ d_j → Str(i) ≤ Str(j)`,
then `1 - C_WS(G) ≤ (1 / n) * ∑ i, (L(G) - 1) * (n - 1) / (d_i * (d_i - 1))`. -/
theorem one_sub_localClusteringCoeff_le_of_no_pendant [Fintype V] {G : SimpleGraph V}
    (hcard : 2 ≤ Fintype.card V) (hG : G.IsGeodetic) [DecidableRel G.Adj]
    (hnopend : ∀ i : V, ¬ G.IsPendant i)
    (hmono : ∀ i j : V, G.degree i ≤ G.degree j → G.stressCentrality i ≤ G.stressCentrality j) :
    1 - G.localClusteringCoeff ≤
      (∑ i : V, ((G.meanDist - 1) * ((Fintype.card V : ℝ) - 1)) /
        ((G.degree i : ℝ) * ((G.degree i : ℝ) - 1))) / (Fintype.card V : ℝ) := by
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdeg2 : ∀ i ∈ (Finset.univ : Finset V), 2 ≤ G.degree i := fun i _ ↦ by
    have h1 := one_le_degree_of_connected hcard hG.connected i
    have hne1 : G.degree i ≠ 1 := fun heq ↦ hnopend i ((G.isPendant_iff).mpr heq)
    omega
  have hcheb := chebyshev_anti_mono_sum_le (Finset.univ : Finset V)
    (fun i ↦ (G.stressCentrality i : ℝ))
    (fun i ↦ 1 / ((G.degree i : ℝ) * ((G.degree i : ℝ) - 1)))
    (chebyshev_stress_invDeg_pair_nonpos G Finset.univ hdeg2 hmono)
  simp only [Finset.card_univ, mul_one_div] at hcheb
  have hthm5 :=
    localClusteringCoeff_ge_one_sub_avg_stress_of_no_pendant hcard hG.connected hnopend
  have hdiv : (∑ i : V, (G.stressCentrality i : ℝ) /
      ((G.degree i : ℝ) * ((G.degree i : ℝ) - 1))) / (Fintype.card V : ℝ) ≤
      (((∑ i : V, (G.stressCentrality i : ℝ)) / (Fintype.card V : ℝ)) *
        ∑ i : V, 1 / ((G.degree i : ℝ) * ((G.degree i : ℝ) - 1))) / (Fintype.card V : ℝ) := by
    rw [div_le_div_iff_of_pos_right hn_pos, div_mul_eq_mul_div, le_div_iff₀ hn_pos]
    linarith [hcheb]
  rw [scaled_invDeg_sum_eq hcard hG Finset.univ rfl (Fintype.card V : ℝ)] at hdiv
  linarith

/-- **Strict Theorem 6** (`arXiv:2412.03601v1`, Section 3, line 323): under the hypotheses of
`one_sub_localClusteringCoeff_le_of_no_pendant`, if `∃ i j, d_i < d_j ∧ Str(i) < Str(j)`, then
the inequality in Theorem 6 is strict. -/
theorem one_sub_localClusteringCoeff_lt_of_no_pendant [Fintype V] {G : SimpleGraph V}
    (hcard : 2 ≤ Fintype.card V) (hG : G.IsGeodetic) [DecidableRel G.Adj]
    (hnopend : ∀ i : V, ¬ G.IsPendant i)
    (hmono : ∀ i j : V, G.degree i ≤ G.degree j → G.stressCentrality i ≤ G.stressCentrality j)
    (hstrict : ∃ i j : V, G.degree i < G.degree j ∧ G.stressCentrality i < G.stressCentrality j) :
    1 - G.localClusteringCoeff <
      (∑ i : V, ((G.meanDist - 1) * ((Fintype.card V : ℝ) - 1)) /
        ((G.degree i : ℝ) * ((G.degree i : ℝ) - 1))) / (Fintype.card V : ℝ) := by
  obtain ⟨i₀, j₀, hdeg_lt, hstr_lt⟩ := hstrict
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdeg2 : ∀ i ∈ (Finset.univ : Finset V), 2 ≤ G.degree i := fun i _ ↦ by
    have h1 := one_le_degree_of_connected hcard hG.connected i
    have hne1 : G.degree i ≠ 1 := fun heq ↦ hnopend i ((G.isPendant_iff).mpr heq)
    omega
  have hcheb := chebyshev_anti_mono_sum_lt (Finset.univ : Finset V)
    (fun i ↦ (G.stressCentrality i : ℝ))
    (fun i ↦ 1 / ((G.degree i : ℝ) * ((G.degree i : ℝ) - 1)))
    (chebyshev_stress_invDeg_pair_nonpos G Finset.univ hdeg2 hmono)
    (Finset.mem_univ i₀) (Finset.mem_univ j₀) (Nat.cast_lt.mpr hstr_lt)
    (invDeg_strict_antimono (hdeg2 i₀ (Finset.mem_univ i₀)) hdeg_lt)
  simp only [Finset.card_univ, mul_one_div] at hcheb
  have hthm5 :=
    localClusteringCoeff_ge_one_sub_avg_stress_of_no_pendant hcard hG.connected hnopend
  have hdiv : (∑ i : V, (G.stressCentrality i : ℝ) /
      ((G.degree i : ℝ) * ((G.degree i : ℝ) - 1))) / (Fintype.card V : ℝ) <
      (((∑ i : V, (G.stressCentrality i : ℝ)) / (Fintype.card V : ℝ)) *
        ∑ i : V, 1 / ((G.degree i : ℝ) * ((G.degree i : ℝ) - 1))) / (Fintype.card V : ℝ) := by
    rw [div_lt_div_iff_of_pos_right hn_pos, div_mul_eq_mul_div, lt_div_iff₀ hn_pos]
    linarith [hcheb]
  rw [scaled_invDeg_sum_eq hcard hG Finset.univ rfl (Fintype.card V : ℝ)] at hdiv
  linarith

/-- The 5-vertex friendship / bowtie graph on `Fin 5`: two triangles `{0, 1, 2}` and `{0, 3, 4}`
sharing the central hub `0`. -/
@[expose] def bowtieGraph : SimpleGraph (Fin 5) where
  Adj u v :=
    u ≠ v ∧ ((u.val ≤ 2 ∧ v.val ≤ 2) ∨ ((u = 0 ∨ 3 ≤ u.val) ∧ (v = 0 ∨ 3 ≤ v.val)))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp And.symm And.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional expansion of `bowtieGraph`. -/
theorem bowtieGraph_def :
    bowtieGraph =
      { Adj := fun u v ↦
          u ≠ v ∧ ((u.val ≤ 2 ∧ v.val ≤ 2) ∨ ((u = 0 ∨ 3 ≤ u.val) ∧ (v = 0 ∨ 3 ≤ v.val)))
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp And.symm And.symm⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := rfl

@[simp, grind =]
theorem bowtieGraph_adj (u v : Fin 5) :
    bowtieGraph.Adj u v ↔
      u ≠ v ∧ ((u.val ≤ 2 ∧ v.val ≤ 2) ∨ ((u = 0 ∨ 3 ≤ u.val) ∧ (v = 0 ∨ 3 ≤ v.val))) :=
  Iff.rfl

instance instDecidableRelBowtieGraphAdj : DecidableRel bowtieGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable
    (u ≠ v ∧ ((u.val ≤ 2 ∧ v.val ≤ 2) ∨ ((u = 0 ∨ 3 ≤ u.val) ∧ (v = 0 ∨ 3 ≤ v.val)))))

private lemma bowtieGraph_connected : bowtieGraph.Connected := by
  refine ⟨fun u v ↦ ?_⟩
  rcases eq_or_ne u 0 with rfl | hu0
  · rcases eq_or_ne v 0 with rfl | hv0
    · exact Reachable.refl _
    · exact Adj.reachable (by revert v hv0; decide : bowtieGraph.Adj 0 v)
  · rcases eq_or_ne v 0 with rfl | hv0
    · exact Adj.reachable (by revert u hu0; decide : bowtieGraph.Adj u 0)
    · exact (Adj.reachable (by revert u hu0; decide : bowtieGraph.Adj u 0)).trans
        (Adj.reachable (by revert v hv0; decide : bowtieGraph.Adj 0 v))

private lemma bowtieGraph_dist_and_isGeodetic :
    (∀ u v : Fin 5, bowtieGraph.dist u v ≤ 2) ∧ bowtieGraph.IsGeodetic := by
  have hconn := bowtieGraph_connected
  have hmid : ∀ u v m : Fin 5, u ≠ v → ¬ bowtieGraph.Adj u v →
      bowtieGraph.Adj u m → bowtieGraph.Adj m v → m = 0 := by decide
  have hadj0 : ∀ u : Fin 5, u ≠ 0 → bowtieGraph.Adj u 0 := by decide
  have hpair : ∀ u v : Fin 5,
      bowtieGraph.dist u v ≤ 2 ∧ ∃! p : bowtieGraph.Walk u v, p.IsGeodesic := fun u v ↦ by
    by_cases huv : u = v
    · subst huv; refine ⟨by simp, Walk.nil, Walk.isGeodesic_iff.mpr (by simp), fun p hp ↦ ?_⟩
      have hlen : p.length = 0 := by simpa using Walk.isGeodesic_iff.mp hp
      cases p with | nil => rfl | cons _ _ => simp at hlen
    · by_cases hadj : bowtieGraph.Adj u v
      · have hd := bowtieGraph.dist_eq_one_iff_adj.mpr hadj
        refine ⟨by omega, Walk.cons hadj .nil, Walk.isGeodesic_iff.mpr (by simp [hd]),
          fun p hp ↦ ?_⟩
        have hlen : p.length = 1 := hd ▸ Walk.isGeodesic_iff.mp hp
        cases p with
        | nil => simp at hlen
        | cons _ q => cases q with | nil => rfl | cons _ _ => simp at hlen
      · have hu0 : u ≠ 0 := fun h ↦ by subst h; exact hadj (hadj0 v (Ne.symm huv)).symm
        have hv0 : v ≠ 0 := fun h ↦ by subst h; exact hadj (hadj0 u huv)
        let w₀ : bowtieGraph.Walk u v :=
          Walk.cons (hadj0 u hu0) (Walk.cons (hadj0 v hv0).symm .nil)
        have hle : bowtieGraph.dist u v ≤ 2 := bowtieGraph.dist_le w₀
        have hpos : 0 < bowtieGraph.dist u v := hconn.pos_dist_of_ne huv
        have hne1 : bowtieGraph.dist u v ≠ 1 := fun h1 ↦
          hadj (bowtieGraph.dist_eq_one_iff_adj.mp h1)
        have hd : bowtieGraph.dist u v = 2 := by omega
        refine ⟨hd.le, w₀, Walk.isGeodesic_iff.mpr (by simp [w₀, hd]), fun p hp ↦ ?_⟩
        have hlen : p.length = 2 := hd ▸ Walk.isGeodesic_iff.mp hp
        cases p with
        | nil => simp at hlen
        | @cons _ m _ h₁ q =>
          cases q with
          | nil => simp at hlen
          | cons h₂ r =>
            cases r with
            | nil => cases hmid u v m huv hadj h₁ h₂; rfl
            | cons _ _ => simp at hlen
  exact ⟨fun u v ↦ (hpair u v).1, ⟨hconn, fun u v ↦ (hpair u v).2⟩⟩

/-- Concrete non-vacuity witness for strict Theorem 6: the 5-vertex bowtie graph `bowtieGraph`
jointly satisfies geodeticity, no pendant vertices, degree-stress monotonicity, and strict
degree-stress pairs, yielding strict inequality in Theorem 6. -/
theorem bowtieGraph_strict_thm6_witness :
    bowtieGraph.IsGeodetic ∧ (∀ i : Fin 5, ¬ bowtieGraph.IsPendant i) ∧
      (∀ i j : Fin 5, bowtieGraph.degree i ≤ bowtieGraph.degree j →
        bowtieGraph.stressCentrality i ≤ bowtieGraph.stressCentrality j) ∧
      (bowtieGraph.degree 1 < bowtieGraph.degree 0 ∧
        bowtieGraph.stressCentrality 1 < bowtieGraph.stressCentrality 0) ∧
      1 - bowtieGraph.localClusteringCoeff <
        (∑ i : Fin 5, ((bowtieGraph.meanDist - 1) * ((Fintype.card (Fin 5) : ℝ) - 1)) /
          ((bowtieGraph.degree i : ℝ) * ((bowtieGraph.degree i : ℝ) - 1))) /
          (Fintype.card (Fin 5) : ℝ) := by
  have hgeod : bowtieGraph.IsGeodetic := bowtieGraph_dist_and_isGeodetic.2
  have hed : bowtieGraph.ediam = 2 := by
    refine le_antisymm (ediam_le_of_edist_le fun u v ↦ ?_) ?_
    · rw [← ENat.natCast_toNat (edist_ne_top_iff_reachable.mpr (hgeod.connected u v))]
      exact_mod_cast bowtieGraph_dist_and_isGeodetic.1 u v
    · have hle : bowtieGraph.dist 1 3 ≤ 2 := bowtieGraph_dist_and_isGeodetic.1 1 3
      have hpos : 0 < bowtieGraph.dist 1 3 := hgeod.connected.pos_dist_of_ne (by decide)
      have hne1 : bowtieGraph.dist 1 3 ≠ 1 := fun h1 ↦ by
        have : bowtieGraph.Adj 1 3 := bowtieGraph.dist_eq_one_iff_adj.mp h1
        revert this; decide
      have hed2 : bowtieGraph.edist 1 3 = 2 := by
        rw [← ENat.natCast_toNat (edist_ne_top_iff_reachable.mpr (hgeod.connected 1 3))]
        exact_mod_cast (by omega : bowtieGraph.dist 1 3 = 2)
      exact hed2 ▸ edist_le_ediam
  have hdiam : bowtieGraph.diam = 2 := by rw [diam, hed]; rfl
  have hdeg0 : bowtieGraph.degree 0 = 4 := by
    rw [← card_neighborFinset_eq_degree]; decide
  have hdeg_pos : ∀ i : Fin 5, i ≠ 0 → bowtieGraph.degree i = 2 := fun i hi ↦ by
    rw [← card_neighborFinset_eq_degree]; revert i hi; decide
  have hdeg2 : ∀ i : Fin 5, 2 ≤ bowtieGraph.degree i := fun i ↦ by
    rcases eq_or_ne i 0 with rfl | hi
    · omega
    · rw [hdeg_pos i hi]
  have hnopend : ∀ i : Fin 5, ¬ bowtieGraph.IsPendant i := fun i hp ↦ by
    have := hdeg2 i; have := bowtieGraph.isPendant_iff.mp hp; omega
  have htri0 : bowtieGraph.triangleCountAt 0 = 4 := by rw [triangleCountAt_def]; decide
  have htri_pos : ∀ i : Fin 5, i ≠ 0 → bowtieGraph.triangleCountAt i = 2 := fun i hi ↦ by
    rw [triangleCountAt_def]; revert i hi; decide
  have hstr0 : bowtieGraph.stressCentrality 0 = 8 := by
    have heq := one_sub_vertexClusteringCoeff_eq_stress_div_of_diam_eq_two
      hgeod.connected hdiam (hdeg2 0)
    rw [vertexClusteringCoeff_def, htri0, hdeg0] at heq
    norm_num at heq
    rw [eq_div_iff (by norm_num : (12 : ℝ) ≠ 0)] at heq
    norm_num at heq
    exact Nat.cast_injective (by simpa using heq.symm :
      (bowtieGraph.stressCentrality 0 : ℝ) = ((8 : ℕ) : ℝ))
  have hstr_pos : ∀ i : Fin 5, i ≠ 0 → bowtieGraph.stressCentrality i = 0 := fun i hi ↦ by
    have heq := one_sub_vertexClusteringCoeff_eq_stress_div_of_diam_eq_two
      hgeod.connected hdiam (hdeg2 i)
    rw [vertexClusteringCoeff_def, htri_pos i hi, hdeg_pos i hi] at heq
    norm_num at heq
    rw [eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)] at heq
    norm_num at heq
    exact Nat.cast_eq_zero.mp heq.symm
  have hmono : ∀ i j : Fin 5, bowtieGraph.degree i ≤ bowtieGraph.degree j →
      bowtieGraph.stressCentrality i ≤ bowtieGraph.stressCentrality j := fun i j hle ↦ by
    rcases eq_or_ne i 0 with rfl | hi
    · rcases eq_or_ne j 0 with rfl | hj
      · exact le_rfl
      · rw [hdeg0, hdeg_pos j hj] at hle; omega
    · rw [hstr_pos i hi]; exact Nat.zero_le _
  have hstrict : bowtieGraph.degree 1 < bowtieGraph.degree 0 ∧
      bowtieGraph.stressCentrality 1 < bowtieGraph.stressCentrality 0 := by
    rw [hdeg0, hdeg_pos 1 (by decide), hstr0, hstr_pos 1 (by decide)]; omega
  exact ⟨hgeod, hnopend, hmono, hstrict,
    one_sub_localClusteringCoeff_lt_of_no_pendant (by decide) hgeod hnopend hmono ⟨1, 0, hstrict⟩⟩

end TheoremSix

section RepairedTheoremSix

variable {V : Type*}

private lemma mem_nonPendantVertices_iff_not_isPendant [Fintype V] {G : SimpleGraph V}
    (hcard : 2 ≤ Fintype.card V) (hG : G.Connected) [DecidableRel G.Adj] (i : V) :
    i ∈ nonPendantVertices G ↔ ¬ G.IsPendant i := by
  rw [mem_nonPendantVertices, G.isPendant_iff]
  have h1 := one_le_degree_of_connected hcard hG i
  omega

private lemma sum_univ_eq_sum_nonPendant_of_pendant_zero [Fintype V] {G : SimpleGraph V}
    (hcard : 2 ≤ Fintype.card V) (hG : G.Connected) [DecidableRel G.Adj] (f : V → ℝ)
    (hf : ∀ i : V, G.IsPendant i → f i = 0) :
    (∑ i : V, f i) = ∑ i ∈ nonPendantVertices G, f i := by
  rw [← Finset.sum_subset (Finset.subset_univ (nonPendantVertices G))]
  intro i _ hi
  exact hf i (by
    by_contra hnp
    exact hi ((mem_nonPendantVertices_iff_not_isPendant hcard hG i).mpr hnp))

/-- **Repaired General Theorem 6** (with pendant vertices, when `nonPendantVertices G` is
nonempty): averaging the non-pendant Chebyshev terms over `(nonPendantVertices G).card` instead of
`Fintype.card V` yields a valid bound for all finite geodetic graphs on `n ≥ 2` vertices. -/
theorem one_sub_localClusteringCoeff_le_repaired [Fintype V] {G : SimpleGraph V}
    (hcard : 2 ≤ Fintype.card V) (hG : G.IsGeodetic) [DecidableRel G.Adj]
    (hmono : ∀ i j : V, G.degree i ≤ G.degree j → G.stressCentrality i ≤ G.stressCentrality j)
    (hne : (nonPendantVertices G).Nonempty) :
    1 - G.localClusteringCoeff ≤
      (∑ i : V, ((G.meanDist - 1) * ((Fintype.card V : ℝ) - 1)) /
        ((G.degree i : ℝ) * ((G.degree i : ℝ) - 1))) / ((nonPendantVertices G).card : ℝ) +
        (G.pendantCount : ℝ) / (Fintype.card V : ℝ) := by
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs_pos : (0 : ℝ) < ((nonPendantVertices G).card : ℝ) := Nat.cast_pos.mpr hne.card_pos
  have hdeg2 : ∀ i ∈ nonPendantVertices G, 2 ≤ G.degree i :=
    fun i hi ↦ (mem_nonPendantVertices G).mp hi
  have hcheb := chebyshev_anti_mono_sum_le (nonPendantVertices G)
    (fun i ↦ (G.stressCentrality i : ℝ))
    (fun i ↦ 1 / ((G.degree i : ℝ) * ((G.degree i : ℝ) - 1)))
    (chebyshev_stress_invDeg_pair_nonpos G (nonPendantVertices G) hdeg2 hmono)
  simp only [mul_one_div] at hcheb
  have hsum_str : (∑ i ∈ nonPendantVertices G, (G.stressCentrality i : ℝ)) =
      ∑ i : V, (G.stressCentrality i : ℝ) :=
    (sum_univ_eq_sum_nonPendant_of_pendant_zero hcard hG.connected _ fun _ hp ↦ by
      simp [hp.stressCentrality_eq_zero]).symm
  have hsum_lhs : (∑ i ∈ nonPendantVertices G,
      (G.stressCentrality i : ℝ) / ((G.degree i : ℝ) * ((G.degree i : ℝ) - 1))) =
      ∑ i : V, (G.stressCentrality i : ℝ) / ((G.degree i : ℝ) * ((G.degree i : ℝ) - 1)) :=
    (sum_univ_eq_sum_nonPendant_of_pendant_zero hcard hG.connected _ fun i hp ↦ by
      rw [G.isPendant_iff.mp hp]; simp).symm
  have hsum_inv : (∑ i ∈ nonPendantVertices G,
      (1 : ℝ) / ((G.degree i : ℝ) * ((G.degree i : ℝ) - 1))) =
      ∑ i : V, 1 / ((G.degree i : ℝ) * ((G.degree i : ℝ) - 1)) :=
    (sum_univ_eq_sum_nonPendant_of_pendant_zero hcard hG.connected _ fun i hp ↦ by
      rw [G.isPendant_iff.mp hp]; simp).symm
  have hcor5 := localClusteringCoeff_ge_one_sub_avg_stress_sub_pendantRatio hcard hG.connected
  have hdiv : (∑ i : V, (G.stressCentrality i : ℝ) /
      ((G.degree i : ℝ) * ((G.degree i : ℝ) - 1))) / (Fintype.card V : ℝ) ≤
      (((∑ i : V, (G.stressCentrality i : ℝ)) / (Fintype.card V : ℝ)) *
        ∑ i ∈ nonPendantVertices G, 1 / ((G.degree i : ℝ) * ((G.degree i : ℝ) - 1))) /
        ((nonPendantVertices G).card : ℝ) := by
    rw [← hsum_lhs, ← hsum_str, div_le_div_iff₀ hn_pos hs_pos, div_mul_eq_mul_div,
      div_mul_cancel₀ _ hn_pos.ne']
    linarith [hcheb]
  rw [scaled_invDeg_sum_eq hcard hG (nonPendantVertices G) hsum_inv
    ((nonPendantVertices G).card : ℝ)] at hdiv
  linarith

/-- All-pendant boundary case of repaired Theorem 6: when `nonPendantVertices G = ∅`, every
vertex is pendant so `1 - C_WS(G) ≤ pendantCount / n` (in fact both sides equal `1`). -/
theorem one_sub_localClusteringCoeff_le_of_all_pendant [Fintype V] {G : SimpleGraph V}
    (hcard : 2 ≤ Fintype.card V) (hG : G.Connected) [DecidableRel G.Adj]
    (hempty : nonPendantVertices G = ∅) :
    1 - G.localClusteringCoeff ≤ (G.pendantCount : ℝ) / (Fintype.card V : ℝ) := by
  have hall : ∀ i : V, G.IsPendant i := fun i ↦ by
    have hnot : i ∉ nonPendantVertices G := by rw [hempty]; simp
    by_contra hnp
    exact hnot ((mem_nonPendantVertices_iff_not_isPendant hcard hG i).mpr hnp)
  have hpend : G.pendantCount = Fintype.card V := by
    rw [pendantCount_def, Finset.filter_true_of_mem fun i _ ↦ hall i, Finset.card_univ]
  have hclust : G.localClusteringCoeff = 0 := by
    rw [localClusteringCoeff_def]
    have hvc : ∀ i : V, G.vertexClusteringCoeff i = 0 := fun i ↦
      G.vertexClusteringCoeff_eq_zero_of_degree_le_one (by rw [G.isPendant_iff.mp (hall i)])
    simp [hvc]
  have hn_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hpend, hclust, sub_zero, div_self hn_ne]

end RepairedTheoremSix

section StarGraphAndErrata

/-- Every star graph `starGraph r` is geodetic. -/
theorem isGeodetic_starGraph {V : Type*} (r : V) : (starGraph r).IsGeodetic := by
  refine ⟨connected_starGraph r, fun u v ↦ ?_⟩
  obtain ⟨p, hp⟩ := (connected_starGraph r).exists_walk_length_eq_dist u v
  refine ⟨p, Walk.isGeodesic_iff.mpr hp, fun q hq ↦ ?_⟩
  have hp' : p.IsPath := p.isPath_of_length_eq_dist hp
  have hq' : q.IsPath := q.isPath_of_length_eq_dist (Walk.isGeodesic_iff.mp hq)
  exact congrArg Subtype.val (((isAcyclic_starGraph r).subsingleton_path u v).elim
    ⟨p, hp'⟩ ⟨q, hq'⟩).symm

/-- Exact mean distance of the `(m + 1)`-vertex star graph (`m ≥ 1`):
`(starGraph (0 : Fin (m + 1))).meanDist = 2 * m / (m + 1)`. -/
theorem meanDist_starGraph (m : ℕ) (hm : 1 ≤ m) :
    (starGraph (0 : Fin (m + 1))).meanDist = 2 * (m : ℝ) / ((m : ℝ) + 1) := by
  let G := starGraph (0 : Fin (m + 1))
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm1_ne : (m : ℝ) + 1 ≠ 0 := by positivity
  have hrow0 : (∑ v : Fin (m + 1), (G.dist 0 v : ℝ)) = (m : ℝ) := by
    have hpt : ∀ v : Fin (m + 1),
        (G.dist 0 v : ℝ) = (1 : ℝ) - if v = 0 then 1 else 0 := fun v ↦ by
      rw [dist_starGraph (0 : Fin (m + 1)) 0 v]
      by_cases hv : v = 0 <;> simp [hv, eq_comm]
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, Finset.sum_ite_eq', Finset.mem_univ]
    simp
  have hrow_ne : ∀ u : Fin (m + 1), u ≠ 0 →
      (∑ v : Fin (m + 1), (G.dist u v : ℝ)) = 2 * (m : ℝ) - 1 := fun u hu ↦ by
    have hpt : ∀ v : Fin (m + 1),
        (G.dist u v : ℝ) = (2 : ℝ) - (if v = 0 then 1 else 0) - (if v = u then 2 else 0) :=
      fun v ↦ by
        rw [dist_starGraph (0 : Fin (m + 1)) u v]
        by_cases hvu : v = u
        · subst hvu; simp [hu]
        · by_cases hv0 : v = 0
          · subst hv0; simp [hu, hu.symm]; norm_num
          · simp [Ne.symm hvu, hu, hv0, hvu]
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ]
    simp; ring
  have htot : (∑ u : Fin (m + 1), ∑ v : Fin (m + 1), (G.dist u v : ℝ)) =
      2 * (m : ℝ) ^ 2 := by
    have hrow : ∀ u : Fin (m + 1), (∑ v : Fin (m + 1), (G.dist u v : ℝ)) =
        (2 * (m : ℝ) - 1) - if u = 0 then ((m : ℝ) - 1) else 0 := fun u ↦ by
      by_cases hu : u = 0
      · subst hu; rw [hrow0]; simp; ring
      · rw [hrow_ne u hu]; simp [hu]
    simp_rw [hrow, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ]
    simp; ring
  rw [meanDist_eq_sum_univ_div, htot, Fintype.card_fin]
  push_cast
  field_simp [hm_ne, hm1_ne]
  ring

/-- Local clustering coefficient of the `(m + 1)`-vertex star graph is `0`. -/
theorem localClusteringCoeff_starGraph (m : ℕ) :
    (starGraph (0 : Fin (m + 1))).localClusteringCoeff = 0 :=
  (isAcyclic_starGraph (0 : Fin (m + 1))).localClusteringCoeff_eq_zero

/-- The `(m + 1)`-vertex star graph (`m ≥ 2`) has `m` pendant vertices (all non-center
vertices). -/
theorem pendantCount_starGraph (m : ℕ) (hm : 2 ≤ m) :
    (starGraph (0 : Fin (m + 1))).pendantCount = m := by
  have hdeg0 : (starGraph (0 : Fin (m + 1))).degree 0 = m := by
    simp [degree_starGraph_center]
  have hfilt : Finset.univ.filter (starGraph (0 : Fin (m + 1))).IsPendant =
      Finset.univ.erase (0 : Fin (m + 1)) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, isPendant_iff]
    by_cases hv : v = 0
    · subst hv; simp [hdeg0]; omega
    · simp [hv, degree_starGraph_of_ne_center hv]
  rw [pendantCount_def, hfilt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fin]
  omega

private lemma nonPendantVertices_starGraph (m : ℕ) (hm : 2 ≤ m) :
    nonPendantVertices (starGraph (0 : Fin (m + 1))) = {0} := by
  have hdeg0 : (starGraph (0 : Fin (m + 1))).degree 0 = m := by
    simp [degree_starGraph_center]
  ext v
  simp only [mem_nonPendantVertices, Finset.mem_singleton]
  by_cases hv : v = 0
  · subst hv; rw [hdeg0]; exact ⟨fun _ ↦ rfl, fun _ ↦ hm⟩
  · rw [degree_starGraph_of_ne_center hv]; simp [hv]

private lemma sum_starGraph_scaled_invDeg (m : ℕ) (hm : 2 ≤ m) :
    (∑ i : Fin (m + 1),
        (((starGraph (0 : Fin (m + 1))).meanDist - 1) *
          ((Fintype.card (Fin (m + 1)) : ℝ) - 1)) /
        (((starGraph (0 : Fin (m + 1))).degree i : ℝ) *
          (((starGraph (0 : Fin (m + 1))).degree i : ℝ) - 1))) =
      1 / ((m : ℝ) + 1) := by
  let G := starGraph (0 : Fin (m + 1))
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm1_ne : (m : ℝ) + 1 ≠ 0 := by positivity
  have hmm1_ne : (m : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hterm0 : (((G.meanDist - 1) * ((Fintype.card (Fin (m + 1)) : ℝ) - 1)) /
      ((G.degree 0 : ℝ) * ((G.degree 0 : ℝ) - 1))) = 1 / ((m : ℝ) + 1) := by
    have hdeg0 : G.degree 0 = m := by simp [G, degree_starGraph_center]
    rw [meanDist_starGraph m (by omega), hdeg0, Fintype.card_fin]
    push_cast
    field_simp [hm_ne, hm1_ne, hmm1_ne]
    ring
  have hterm_ne : ∀ i : Fin (m + 1), i ≠ 0 →
      (((G.meanDist - 1) * ((Fintype.card (Fin (m + 1)) : ℝ) - 1)) /
        ((G.degree i : ℝ) * ((G.degree i : ℝ) - 1))) = 0 := fun i hi ↦ by
    have hdegi : G.degree i = 1 := degree_starGraph_of_ne_center hi
    simp [hdegi]
  rw [Finset.sum_eq_single (0 : Fin (m + 1)) (fun i _ hi ↦ hterm_ne i hi)
    (fun h ↦ (h (Finset.mem_univ _)).elim)]
  exact hterm0

/-- Repaired Theorem 6 achieves exact equality on `starGraph (0 : Fin (m + 1))` for every
`m ≥ 2`. -/
theorem one_sub_localClusteringCoeff_eq_repaired_starGraph (m : ℕ) (hm : 2 ≤ m) :
    1 - (starGraph (0 : Fin (m + 1))).localClusteringCoeff =
      (∑ i : Fin (m + 1),
          (((starGraph (0 : Fin (m + 1))).meanDist - 1) *
            ((Fintype.card (Fin (m + 1)) : ℝ) - 1)) /
          (((starGraph (0 : Fin (m + 1))).degree i : ℝ) *
            (((starGraph (0 : Fin (m + 1))).degree i : ℝ) - 1))) /
        ((nonPendantVertices (starGraph (0 : Fin (m + 1)))).card : ℝ) +
        ((starGraph (0 : Fin (m + 1))).pendantCount : ℝ) /
          (Fintype.card (Fin (m + 1)) : ℝ) := by
  have hm1_ne : (m : ℝ) + 1 ≠ 0 := by positivity
  rw [localClusteringCoeff_starGraph, sum_starGraph_scaled_invDeg m hm,
    nonPendantVertices_starGraph m hm, pendantCount_starGraph m hm, Finset.card_singleton,
    Fintype.card_fin]
  push_cast
  field_simp [hm1_ne]
  ring

/-- For `m ≥ 2`, `starGraph (0 : Fin (m + 1))` has a pair `(1, 0)` with `d_1 < d_0` and
`Str(1) < Str(0)`, yet achieves equality in repaired Theorem 6 (`main.tex:323` strictness holds
only when `i, j` are non-pendant). -/
theorem starGraph_strict_pair_repaired_equality (m : ℕ) (hm : 2 ≤ m) :
    (starGraph (0 : Fin (m + 1))).degree 1 < (starGraph (0 : Fin (m + 1))).degree 0 ∧
      (starGraph (0 : Fin (m + 1))).stressCentrality 1 <
        (starGraph (0 : Fin (m + 1))).stressCentrality 0 ∧
      1 - (starGraph (0 : Fin (m + 1))).localClusteringCoeff =
        (∑ i : Fin (m + 1),
            (((starGraph (0 : Fin (m + 1))).meanDist - 1) *
              ((Fintype.card (Fin (m + 1)) : ℝ) - 1)) /
            (((starGraph (0 : Fin (m + 1))).degree i : ℝ) *
              (((starGraph (0 : Fin (m + 1))).degree i : ℝ) - 1))) /
          ((nonPendantVertices (starGraph (0 : Fin (m + 1)))).card : ℝ) +
          ((starGraph (0 : Fin (m + 1))).pendantCount : ℝ) /
            (Fintype.card (Fin (m + 1)) : ℝ) := by
  have h10 : (1 : Fin (m + 1)) ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    simp [Nat.mod_eq_of_lt (by omega : 1 < m + 1)] at hv
  have hdeg0 : (starGraph (0 : Fin (m + 1))).degree 0 = m := by
    simp [degree_starGraph_center]
  have hdeg1 : (starGraph (0 : Fin (m + 1))).degree 1 = 1 :=
    degree_starGraph_of_ne_center h10
  have hstr0 : (starGraph (0 : Fin (m + 1))).stressCentrality 0 =
      (Fintype.card (Fin (m + 1)) - 1) * (Fintype.card (Fin (m + 1)) - 2) :=
    stressCentrality_starGraph_center 0
  have hstr1 : (starGraph (0 : Fin (m + 1))).stressCentrality 1 = 0 :=
    stressCentrality_starGraph_of_ne_center h10
  refine ⟨?_, ?_, one_sub_localClusteringCoeff_eq_repaired_starGraph m hm⟩
  · omega
  · rw [hstr1, hstr0, Fintype.card_fin]
    exact Nat.mul_pos (by omega) (by omega)

/-- Erratum counterexample (`main.tex:312`, `main.tex:331`): for every `m ≥ 2`,
`starGraph (0 : Fin (m + 1))` is geodetic and satisfies `d_i ≤ d_j → Str(i) ≤ Str(j)`, yet
violates the literal Theorem 6 inequality (LHS `= 1`, RHS `= 1 - m / (m + 1)^2 < 1`). -/
theorem not_thm6_literal_starGraph (m : ℕ) (hm : 2 ≤ m) :
    (starGraph (0 : Fin (m + 1))).IsGeodetic ∧
      (∀ i j : Fin (m + 1),
        (starGraph (0 : Fin (m + 1))).degree i ≤ (starGraph (0 : Fin (m + 1))).degree j →
        (starGraph (0 : Fin (m + 1))).stressCentrality i ≤
          (starGraph (0 : Fin (m + 1))).stressCentrality j) ∧
      1 - (starGraph (0 : Fin (m + 1))).localClusteringCoeff = 1 ∧
      (∑ i : Fin (m + 1),
          (((starGraph (0 : Fin (m + 1))).meanDist - 1) *
            ((Fintype.card (Fin (m + 1)) : ℝ) - 1)) /
          (((starGraph (0 : Fin (m + 1))).degree i : ℝ) *
            (((starGraph (0 : Fin (m + 1))).degree i : ℝ) - 1))) /
          (Fintype.card (Fin (m + 1)) : ℝ) +
        ((starGraph (0 : Fin (m + 1))).pendantCount : ℝ) /
          (Fintype.card (Fin (m + 1)) : ℝ) =
        1 - (m : ℝ) / ((m : ℝ) + 1) ^ 2 ∧
      ¬ (1 - (starGraph (0 : Fin (m + 1))).localClusteringCoeff ≤
        (∑ i : Fin (m + 1),
            (((starGraph (0 : Fin (m + 1))).meanDist - 1) *
              ((Fintype.card (Fin (m + 1)) : ℝ) - 1)) /
            (((starGraph (0 : Fin (m + 1))).degree i : ℝ) *
              (((starGraph (0 : Fin (m + 1))).degree i : ℝ) - 1))) /
            (Fintype.card (Fin (m + 1)) : ℝ) +
          ((starGraph (0 : Fin (m + 1))).pendantCount : ℝ) /
            (Fintype.card (Fin (m + 1)) : ℝ)) := by
  let G := starGraph (0 : Fin (m + 1))
  have hm1_ne : (m : ℝ) + 1 ≠ 0 := by positivity
  have hgeod : G.IsGeodetic := isGeodetic_starGraph (0 : Fin (m + 1))
  have hmono : ∀ i j : Fin (m + 1), G.degree i ≤ G.degree j →
      G.stressCentrality i ≤ G.stressCentrality j := by
    intro i j hle
    by_cases hi : i = 0
    · subst hi
      by_cases hj : j = 0
      · subst hj; exact le_rfl
      · have h0 : G.degree 0 = m := by simp [G, degree_starGraph_center]
        have hj1 : G.degree j = 1 := degree_starGraph_of_ne_center hj
        omega
    · rw [stressCentrality_starGraph_of_ne_center hi]; exact Nat.zero_le _
  have hlhs : 1 - G.localClusteringCoeff = 1 := by
    rw [localClusteringCoeff_starGraph, sub_zero]
  have hrhs : (∑ i : Fin (m + 1),
      ((G.meanDist - 1) * ((Fintype.card (Fin (m + 1)) : ℝ) - 1)) /
        ((G.degree i : ℝ) * ((G.degree i : ℝ) - 1))) /
      (Fintype.card (Fin (m + 1)) : ℝ) +
      (G.pendantCount : ℝ) / (Fintype.card (Fin (m + 1)) : ℝ) =
      1 - (m : ℝ) / ((m : ℝ) + 1) ^ 2 := by
    rw [sum_starGraph_scaled_invDeg m hm, pendantCount_starGraph m hm, Fintype.card_fin]
    push_cast
    field_simp [hm1_ne]
    ring
  have hnot : ¬ (1 - G.localClusteringCoeff ≤ (∑ i : Fin (m + 1),
      ((G.meanDist - 1) * ((Fintype.card (Fin (m + 1)) : ℝ) - 1)) /
        ((G.degree i : ℝ) * ((G.degree i : ℝ) - 1))) /
      (Fintype.card (Fin (m + 1)) : ℝ) +
      (G.pendantCount : ℝ) / (Fintype.card (Fin (m + 1)) : ℝ)) := by
    rw [hlhs, hrhs]
    have hm_pos : (0 : ℝ) < (m : ℝ) / ((m : ℝ) + 1) ^ 2 := by positivity
    linarith
  exact ⟨hgeod, hmono, hlhs, hrhs, hnot⟩

/-- Concrete 3-vertex star counterexample (`Fin 3`, `m = 2`) refuting literal Theorem 6:
LHS `= 1`, RHS `= 7 / 9`. -/
theorem not_thm6_literal_starGraph_three :
    (starGraph (0 : Fin 3)).IsGeodetic ∧
      (∀ i j : Fin 3,
        (starGraph (0 : Fin 3)).degree i ≤ (starGraph (0 : Fin 3)).degree j →
        (starGraph (0 : Fin 3)).stressCentrality i ≤
          (starGraph (0 : Fin 3)).stressCentrality j) ∧
      1 - (starGraph (0 : Fin 3)).localClusteringCoeff = 1 ∧
      (∑ i : Fin 3,
          (((starGraph (0 : Fin 3)).meanDist - 1) * ((Fintype.card (Fin 3) : ℝ) - 1)) /
          (((starGraph (0 : Fin 3)).degree i : ℝ) *
            (((starGraph (0 : Fin 3)).degree i : ℝ) - 1))) /
          (Fintype.card (Fin 3) : ℝ) +
        ((starGraph (0 : Fin 3)).pendantCount : ℝ) / (Fintype.card (Fin 3) : ℝ) = 7 / 9 ∧
      ¬ (1 - (starGraph (0 : Fin 3)).localClusteringCoeff ≤
        (∑ i : Fin 3,
            (((starGraph (0 : Fin 3)).meanDist - 1) * ((Fintype.card (Fin 3) : ℝ) - 1)) /
            (((starGraph (0 : Fin 3)).degree i : ℝ) *
              (((starGraph (0 : Fin 3)).degree i : ℝ) - 1))) /
            (Fintype.card (Fin 3) : ℝ) +
          ((starGraph (0 : Fin 3)).pendantCount : ℝ) / (Fintype.card (Fin 3) : ℝ)) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := not_thm6_literal_starGraph 2 (by decide)
  have h79 : (1 : ℝ) - ((2 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) + 1) ^ 2 = 7 / 9 := by norm_num
  rw [h79] at h4
  exact ⟨h1, h2, h3, h4, h5⟩

/-- Erratum counterexample (`main.tex:104`): the complete graph `⊤ : SimpleGraph (Fin 4)` (`K_4`)
is geodetic yet contains a simple cycle of even length `4`. -/
theorem top_fin_four_isGeodetic_and_has_even_cycle :
    (⊤ : SimpleGraph (Fin 4)).IsGeodetic ∧
      ∃ p : (⊤ : SimpleGraph (Fin 4)).Walk 0 0, p.IsCycle ∧ p.length = 4 := by
  refine ⟨⟨connected_top_iff.mpr ⟨0⟩, fun u v ↦ ?_⟩, ?_⟩
  · by_cases huv : u = v
    · subst huv
      refine ⟨Walk.nil, Walk.isGeodesic_iff.mpr (by simp), fun q hq ↦ ?_⟩
      have hlen : q.length = 0 := by simpa using Walk.isGeodesic_iff.mp hq
      cases q with | nil => rfl | cons _ _ => simp at hlen
    · have hadj : (⊤ : SimpleGraph (Fin 4)).Adj u v := by simp [huv]
      have hd := (⊤ : SimpleGraph (Fin 4)).dist_eq_one_iff_adj.mpr hadj
      refine ⟨Walk.cons hadj .nil, Walk.isGeodesic_iff.mpr (by simp [hd]), fun q hq ↦ ?_⟩
      have hlen : q.length = 1 := hd ▸ Walk.isGeodesic_iff.mp hq
      cases q with
      | nil => simp at hlen
      | cons _ r => cases r with | nil => rfl | cons _ _ => simp at hlen
  · refine ⟨Walk.cons (by decide : (⊤ : SimpleGraph (Fin 4)).Adj 0 1)
      (Walk.cons (by decide : (⊤ : SimpleGraph (Fin 4)).Adj 1 2)
        (Walk.cons (by decide : (⊤ : SimpleGraph (Fin 4)).Adj 2 3)
          (Walk.cons (by decide : (⊤ : SimpleGraph (Fin 4)).Adj 3 0) .nil))), ?_, rfl⟩
    rw [Walk.isCycle_def, Walk.isTrail_def]
    refine ⟨?_, by simp, ?_⟩ <;> decide

end StarGraphAndErrata

end Papers.arxiv_2412_03601
