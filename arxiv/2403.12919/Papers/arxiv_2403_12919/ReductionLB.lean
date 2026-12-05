/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Gao, Suyun Jiang, Hong Liu and Maya
   Sankar, "Generalized Ramsey--Tur\'an density for cliques", arXiv:2403.12919 (v1),
   https://arxiv.org/abs/2403.12919v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_12919.BollobasErdos
public import Papers.arxiv_2403_12919.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Probability.Independence.Integration

/-!
# Lower Bound Reduction via Randomly Rotated Blowups

Formalization of the lower-bound blowup reduction and asymptotic density inequality in Section 2.2
of Gao–Jiang–Liu–Sankar, *Generalized Ramsey–Turán density for cliques*: probabilistic expectation
estimates over independent Haar-random $SO(h)$ rotations on `RamseyTuran.blowupGraph`, the
weighted-graph blowup lower bound (Theorem `\ref{reduction-LB}`), a structural partitioned blowup
theorem for constructing extremal families admitting $(b,a)$-partitions, and the lower bound
$\pi_s(\mathcal{K}_t) \le \varrho_s(K_t)$ of Theorem `\ref{thm:reduction-to-R}`.

## Main declarations

- **Blowup lower bound and structural partition theorem**:
  `RamseyTuran.exists_graph_of_weightedGraph_lb`,
  `RamseyTuran.exists_partitioned_graph_of_weightedGraph`.
- **Ramsey–Turán density lower bound**:
  `RamseyTuran.eventually_le_ramseyTuranNumberReal_div_choose`,
  `RamseyTuran.weightedTuranDensity_le_ramseyTuranDensity`.

## Source correspondence

Corresponds to `main.tex`, Section 2.2 (lines 871–903):
- Theorem `\ref{reduction-LB}` (lines 871–902): `RamseyTuran.exists_graph_of_weightedGraph_lb`,
  together with the partitioned structural form
  `RamseyTuran.exists_partitioned_graph_of_weightedGraph` and the lower bound of
  Theorem `\ref{thm:reduction-to-R}` (`RamseyTuran.weightedTuranDensity_le_ramseyTuranDensity`,
  via `RamseyTuran.eventually_le_ramseyTuranNumberReal_div_choose`).
-/

@[expose] public section

open Finset Filter MeasureTheory Metric ProbabilityTheory Set

namespace Papers.arxiv_2403_12919

namespace RamseyTuran

private abbrev Euc (h : ℕ) := EuclideanSpace ℝ (Fin h)
private noncomputable abbrev Sph (h : ℕ) := sphere (0 : Euc h) 1
private abbrev SOH (h : ℕ) := Matrix.specialOrthogonalGroup (Fin h) ℝ
private noncomputable abbrev haarSO (h : ℕ) := Matrix.SpecialOrthogonalGroup.haarProbMeasure h
private noncomputable abbrev rotS {h : ℕ} (g : SOH h) (x : Sph h) : Sph h :=
  Matrix.SpecialOrthogonalGroup.actSphere g x

private lemma mu_lt_quarter {h : ℕ} (hh : 16 ≤ h) {ε : ℝ} (hε1 : ε < 1) :
    ε / Real.sqrt (h : ℝ) < 1 / 4 := by
  have h4 : (4 : ℝ) ≤ Real.sqrt (h : ℝ) :=
    (Real.le_sqrt (by norm_num) (Nat.cast_nonneg h)).mpr (by exact_mod_cast hh)
  rw [div_lt_div_iff₀ (by linarith) (by norm_num : (0 : ℝ) < 4)]; linarith

/-! ### 1. Probabilistic Expectation and Part-Size Lemmas -/

section BlowupExpectation

private lemma exists_ge_of_le_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Integrable f μ) {c : ℝ}
    (hc : c ≤ ∫ ω, f ω ∂μ) : ∃ ω, c ≤ f ω := by
  by_contra h; push Not at h
  have hpos : 0 < ∫ ω, (c - f ω) ∂μ := by
    rw [integral_pos_iff_support_of_nonneg (fun ω ↦ sub_nonneg.mpr (h ω).le)
      ((integrable_const c).sub hf)]
    have hsupp : Function.support (fun ω ↦ c - f ω) = Set.univ := by
      ext ω; simp [Function.mem_support, sub_ne_zero.mpr (h ω).ne']
    rw [hsupp, measure_univ]; exact zero_lt_one
  rw [integral_sub (integrable_const c) hf, integral_const, probReal_univ, one_smul] at hpos
  linarith

private lemma exists_le_of_integral_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Integrable f μ) {c : ℝ}
    (hc : ∫ ω, f ω ∂μ ≤ c) : ∃ ω, f ω ≤ c := by
  obtain ⟨ω, hω⟩ := exists_ge_of_le_integral (f := fun ω ↦ -f ω) hf.neg (c := -c)
    (by rw [integral_neg]; linarith)
  exact ⟨ω, by linarith⟩

private lemma measurable_edgeInd_one {h : ℕ} (x y : Sph h) (μ : ℝ) :
    Measurable (fun g : SOH h ↦
      if ‖(rotS g x : Euc h) - (y : Euc h)‖ < Real.sqrt 2 - μ then (1 : ℝ) else 0) := by
  let S : Set (SOH h) := {g | ‖(rotS g x : Euc h) - (y : Euc h)‖ < Real.sqrt 2 - μ}
  have hS : MeasurableSet S :=
    (isOpen_lt ((continuous_subtype_val.comp
      (Matrix.SpecialOrthogonalGroup.continuous_actSphere_left x)).sub continuous_const).norm
      continuous_const).measurableSet
  have heq : (fun g : SOH h ↦
      if ‖(rotS g x : Euc h) - (y : Euc h)‖ < Real.sqrt 2 - μ then (1 : ℝ) else 0) =
      S.indicator 1 := funext fun g ↦ by by_cases hg : g ∈ S <;> simp [S, Set.indicator]
  rw [heq]; exact measurable_const.indicator hS

private lemma integral_edgeInd_one_ge {h : ℕ} (hh : 16 ≤ h) {ε : ℝ} (hε : 0 < ε) (x y : Sph h) :
    1 / 2 - Real.sqrt 2 * ε ≤
      ∫ g : SOH h,
        (if ‖(rotS g x : Euc h) - (y : Euc h)‖ < Real.sqrt 2 - ε / Real.sqrt (h : ℝ)
          then (1 : ℝ) else 0) ∂haarSO h := by
  let S : Set (SOH h) :=
    {g | ‖(rotS g x : Euc h) - (y : Euc h)‖ < Real.sqrt 2 - ε / Real.sqrt (h : ℝ)}
  have hS : MeasurableSet S :=
    (isOpen_lt ((continuous_subtype_val.comp
      (Matrix.SpecialOrthogonalGroup.continuous_actSphere_left x)).sub continuous_const).norm
      continuous_const).measurableSet
  have heq : (fun g : SOH h ↦
      if ‖(rotS g x : Euc h) - (y : Euc h)‖ < Real.sqrt 2 - ε / Real.sqrt (h : ℝ)
        then (1 : ℝ) else 0) = S.indicator 1 := funext fun g ↦ by
    by_cases hg : g ∈ S <;> simp [S, Set.indicator]
  rw [heq, integral_indicator_one hS, Measure.real]
  exact haarProbMeasure_actSphere_dist_lt_ge hh hε x y

private lemma measurable_blowupGraph_adjInd {r N h : ℕ} (R : WeightedGraph (Fin r))
    (part : Fin N → Fin r) (X : Fin N → Sph h) (μ : ℝ) (u v : Fin N)
    [∀ ρ, DecidableRel (blowupGraph R part X μ ρ).Adj] :
    Measurable (fun ρ : OrdPair r → SOH h ↦
      if (blowupGraph R part X μ ρ).Adj u v then (1 : ℝ) else 0) := by
  have hlt_case : ∀ {a b : Fin N}, part a < part b →
      Measurable (fun ρ : OrdPair r → SOH h ↦
        if (blowupGraph R part X μ ρ).Adj a b then (1 : ℝ) else 0) := fun {a b} hlt ↦ by
    by_cases h1 : R.eWeight (part a) (part b) = 1
    · have : (fun ρ : OrdPair r → SOH h ↦
          if (blowupGraph R part X μ ρ).Adj a b then (1 : ℝ) else 0) =
          fun _ ↦ 1 := funext fun ρ ↦ by simp [blowupGraph_adj_lt hlt, h1]
      rw [this]; exact measurable_const
    · by_cases h12 : R.eWeight (part a) (part b) = 1 / 2
      · have : (fun ρ : OrdPair r → SOH h ↦
            if (blowupGraph R part X μ ρ).Adj a b then (1 : ℝ) else 0) =
            (fun g : SOH h ↦ if ‖(rotS g (X a) : Euc h) - (X b : Euc h)‖ < Real.sqrt 2 - μ
              then (1 : ℝ) else 0) ∘ (fun ρ ↦ ρ ⟨(part a, part b), hlt⟩) := funext fun ρ ↦ by
          simp [blowupGraph_adj_lt hlt, getRot_of_lt ρ hlt, h12]
        rw [this]; exact (measurable_edgeInd_one (X a) (X b) μ).comp (measurable_pi_apply _)
      · have : (fun ρ : OrdPair r → SOH h ↦
            if (blowupGraph R part X μ ρ).Adj a b then (1 : ℝ) else 0) = fun _ ↦ 0 :=
          funext fun ρ ↦ ite_eq_right fun hadj ↦ by
            rw [blowupGraph_adj_lt hlt] at hadj
            rcases hadj with h | ⟨h, _⟩
            · exact h1 h
            · exact h12 h
        rw [this]; exact measurable_const
  by_cases hlt : part u < part v
  · exact hlt_case hlt
  · by_cases hgt : part v < part u
    · have heq : (fun ρ : OrdPair r → SOH h ↦
          if (blowupGraph R part X μ ρ).Adj u v then (1 : ℝ) else 0) =
          fun ρ ↦ if (blowupGraph R part X μ ρ).Adj v u then (1 : ℝ) else 0 := funext fun ρ ↦ by
        simp [SimpleGraph.adj_comm]
      rw [heq]; exact hlt_case hgt
    · have heq : part u = part v := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
      have : (fun ρ : OrdPair r → SOH h ↦
          if (blowupGraph R part X μ ρ).Adj u v then (1 : ℝ) else 0) =
          fun _ ↦ if u ≠ v ∧ 2 - μ < ‖(X u : Euc h) - (X v : Euc h)‖ then (1 : ℝ) else 0 :=
        funext fun ρ ↦ by simp [blowupGraph_adj_same heq]
      rw [this]; exact measurable_const

private lemma integrable_blowupGraph_edgeDensity {r N h : ℕ} (R : WeightedGraph (Fin r))
    (part : Fin N → Fin r) (X : Fin N → Sph h) (μ : ℝ)
    [∀ ρ, DecidableRel (blowupGraph R part X μ ρ).Adj] (A B : Finset (Fin N)) :
    Integrable (fun ρ : OrdPair r → SOH h ↦ ((blowupGraph R part X μ ρ).edgeDensity A B : ℝ))
      (Measure.pi (fun _ : OrdPair r ↦ haarSO h)) := by
  have hmeas : Measurable (fun ρ : OrdPair r → SOH h ↦
      ((blowupGraph R part X μ ρ).edgeDensity A B : ℝ)) := by
    have heq : (fun ρ : OrdPair r → SOH h ↦ ((blowupGraph R part X μ ρ).edgeDensity A B : ℝ)) =
        fun ρ ↦ (∑ p ∈ A ×ˢ B, if (blowupGraph R part X μ ρ).Adj p.1 p.2 then (1 : ℝ) else 0) /
          ((A.card : ℝ) * (B.card : ℝ)) := funext fun ρ ↦ by
      rw [SimpleGraph.edgeDensity_def, SimpleGraph.interedges, Rel.interedges, Finset.card_filter]
      push_cast; congr 1
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      split_ifs <;> simp
    rw [heq]
    exact (Finset.measurable_sum _ fun p _ ↦
      measurable_blowupGraph_adjInd R part X μ p.1 p.2).div_const _
  refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (ae_of_all _ fun ρ ↦ ?_)
  have hnn : (0 : ℝ) ≤ ((blowupGraph R part X μ ρ).edgeDensity A B : ℝ) := by
    exact_mod_cast (blowupGraph R part X μ ρ).edgeDensity_nonneg A B
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  exact_mod_cast (blowupGraph R part X μ ρ).edgeDensity_le_one A B

private lemma integrable_blowupGraph_cliqueDensity {r N h s : ℕ} (R : WeightedGraph (Fin r))
    (part : Fin N → Fin r) (X : Fin N → Sph h) (μ : ℝ)
    [∀ ρ, DecidableRel (blowupGraph R part X μ ρ).Adj] :
    Integrable (fun ρ : OrdPair r → SOH h ↦ graphCliqueDensity (blowupGraph R part X μ ρ) s)
      (Measure.pi (fun _ : OrdPair r ↦ haarSO h)) := by
  have hmeas : Measurable (fun ρ : OrdPair r → SOH h ↦
      graphCliqueDensity (blowupGraph R part X μ ρ) s) := by
    have heq : (fun ρ : OrdPair r → SOH h ↦ graphCliqueDensity (blowupGraph R part X μ ρ) s) =
        fun ρ ↦ (∑ f : Fin s → Fin N,
          ∏ a : Fin s, ∏ b ∈ Finset.univ.filter (fun b ↦ a ≠ b),
            if (blowupGraph R part X μ ρ).Adj (f a) (f b) then (1 : ℝ) else 0) / (N : ℝ) ^ s := by
      ext ρ
      rw [graphCliqueDensity_def, labelledCliqueCount_def, Fintype.card_fin, Finset.card_filter]
      push_cast; congr 1
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      split_ifs with hf
      · symm
        exact Finset.prod_eq_one fun a _ ↦ Finset.prod_eq_one fun b hb ↦ by
          simp [hf a b (Finset.mem_filter.mp hb).2]
      · push Not at hf; rcases hf with ⟨a, b, hab, hnadj⟩; symm
        exact Finset.prod_eq_zero (Finset.mem_univ a)
          (Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hab⟩) (by simp [hnadj]))
    rw [heq]
    exact (Finset.measurable_sum _ fun f _ ↦
      Finset.measurable_prod _ fun a _ ↦ Finset.measurable_prod _ fun b _ ↦
        measurable_blowupGraph_adjInd R part X μ (f a) (f b)).div_const _
  refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (ae_of_all _ fun ρ ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (graphCliqueDensity_nonneg _ s)]
  exact graphCliqueDensity_le_one _ s

private lemma integral_blowupGraph_edgeDensity_ge {r N h : ℕ} (hh : 16 ≤ h) {ε : ℝ} (hε : 0 < ε)
    (R : WeightedGraph (Fin r)) (part : Fin N → Fin r) (X : Fin N → Sph h)
    [∀ ρ, DecidableRel (blowupGraph R part X (ε / Real.sqrt (h : ℝ)) ρ).Adj]
    {i j : Fin r} (hlt : i < j) (h12 : R.eWeight i j = 1 / 2)
    (hi : (partSet part i).Nonempty) (hj : (partSet part j).Nonempty) :
    1 / 2 - Real.sqrt 2 * ε ≤
      ∫ ρ, ((blowupGraph R part X (ε / Real.sqrt (h : ℝ)) ρ).edgeDensity
        (partSet part i) (partSet part j) : ℝ)
        ∂Measure.pi (fun _ : OrdPair r ↦ haarSO h) := by
  let P := Measure.pi (fun _ : OrdPair r ↦ haarSO h)
  let μ : ℝ := ε / Real.sqrt (h : ℝ)
  have hdens : ∀ ρ : OrdPair r → SOH h,
      ((blowupGraph R part X μ ρ).edgeDensity (partSet part i) (partSet part j) : ℝ) =
      (∑ p ∈ partSet part i ×ˢ partSet part j,
        if ‖(rotS (ρ ⟨(i, j), hlt⟩) (X p.1) : Euc h) - (X p.2 : Euc h)‖ < Real.sqrt 2 - μ
          then (1 : ℝ) else 0) /
        (((partSet part i).card : ℝ) * ((partSet part j).card : ℝ)) := fun ρ ↦ by
    rw [SimpleGraph.edgeDensity_def, SimpleGraph.interedges, Rel.interedges, Finset.card_filter]
    push_cast; congr 1
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    have h1 : part p.1 = i := mem_partSet.mp hp1; have h2 : part p.2 = j := mem_partSet.mp hp2
    have hltp : part p.1 < part p.2 := by rw [h1, h2]; exact hlt
    have hadj : (blowupGraph R part X μ ρ).Adj p.1 p.2 ↔
        ‖(rotS (ρ ⟨(i, j), hlt⟩) (X p.1) : Euc h) - (X p.2 : Euc h)‖ < Real.sqrt 2 - μ := by
      simp [blowupGraph_adj_lt hltp, h1, h2, h12, getRot_of_lt ρ hlt]
    by_cases hcond : ‖(rotS (ρ ⟨(i, j), hlt⟩) (X p.1) : Euc h) - (X p.2 : Euc h)‖ < Real.sqrt 2 - μ
    · simp only [hadj.mpr hcond, hcond, ↓reduceIte]; norm_num
    · simp only [mt hadj.mp hcond, hcond, ↓reduceIte]; norm_num
  have hdens_eq : (fun ρ : OrdPair r → SOH h ↦
      ((blowupGraph R part X μ ρ).edgeDensity (partSet part i) (partSet part j) : ℝ)) =
      fun ρ ↦ (∑ p ∈ partSet part i ×ˢ partSet part j,
        if ‖(rotS (ρ ⟨(i, j), hlt⟩) (X p.1) : Euc h) - (X p.2 : Euc h)‖ < Real.sqrt 2 - μ
          then (1 : ℝ) else 0) /
        (((partSet part i).card : ℝ) * ((partSet part j).card : ℝ)) := funext hdens
  change _ ≤ ∫ ρ, ((blowupGraph R part X μ ρ).edgeDensity (partSet part i) (partSet part j) : ℝ) ∂P
  rw [hdens_eq, integral_div]
  have hint_p : ∀ p ∈ partSet part i ×ˢ partSet part j,
      Integrable (fun ρ : OrdPair r → SOH h ↦
        if ‖(rotS (ρ ⟨(i, j), hlt⟩) (X p.1) : Euc h) - (X p.2 : Euc h)‖ < Real.sqrt 2 - μ
          then (1 : ℝ) else 0) P := fun p _ ↦
    Integrable.of_bound
      ((measurable_edgeInd_one (X p.1) (X p.2) μ).comp
        (measurable_pi_apply (⟨(i, j), hlt⟩ : OrdPair r))).aestronglyMeasurable
      1 (ae_of_all _ fun _ ↦ by split_ifs <;> norm_num)
  rw [integral_finsetSum _ hint_p,
    le_div_iff₀ (mul_pos (Nat.cast_pos.mpr hi.card_pos) (Nat.cast_pos.mpr hj.card_pos))]
  calc (1 / 2 - Real.sqrt 2 * ε) * (((partSet part i).card : ℝ) * ((partSet part j).card : ℝ))
      = ∑ _p ∈ partSet part i ×ˢ partSet part j, (1 / 2 - Real.sqrt 2 * ε) := by
        rw [Finset.sum_const, Finset.card_product, nsmul_eq_mul, Nat.cast_mul, mul_comm]
    _ ≤ ∑ p ∈ partSet part i ×ˢ partSet part j,
          ∫ ρ, (if ‖(rotS (ρ ⟨(i, j), hlt⟩) (X p.1) : Euc h) - (X p.2 : Euc h)‖ < Real.sqrt 2 - μ
            then (1 : ℝ) else 0) ∂P := Finset.sum_le_sum fun p _ ↦ by
        have heq : (∫ g, (if ‖(rotS g (X p.1) : Euc h) - (X p.2 : Euc h)‖ < Real.sqrt 2 - μ
            then (1 : ℝ) else 0) ∂haarSO h) =
            ∫ ρ, (if ‖(rotS (ρ ⟨(i, j), hlt⟩) (X p.1) : Euc h) - (X p.2 : Euc h)‖ <
              Real.sqrt 2 - μ then (1 : ℝ) else 0) ∂P := by
          rw [← (measurePreserving_eval (fun _ : OrdPair r ↦ haarSO h) ⟨(i, j), hlt⟩).map_eq]
          exact integral_map (measurable_pi_apply (⟨(i, j), hlt⟩ : OrdPair r)).aemeasurable
            (measurable_edgeInd_one (X p.1) (X p.2) μ).aestronglyMeasurable
        rw [← heq]; exact integral_edgeInd_one_ge hh hε (X p.1) (X p.2)

private lemma two_mul_sum_card_lt (s : ℕ) :
    2 * ∑ a : Fin s, (Finset.univ.filter (fun b : Fin s ↦ a < b)).card = s * (s - 1) := by
  have h1 : ∀ a : Fin s, (Finset.univ.filter (fun b : Fin s ↦ a < b)).card = s - 1 - a.1 :=
    fun a ↦ by rw [show Finset.univ.filter (fun b : Fin s ↦ a < b) = Finset.Ioi a by ext; simp,
      Fin.card_Ioi]
  simp_rw [h1]; clear h1
  induction s with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last, Nat.add_sub_cancel]
    have hsum : ∑ i : Fin k, (k - i.1) = ∑ i : Fin k, (k - 1 - i.1) + k := by
      have : ∀ i : Fin k, k - i.1 = (k - 1 - i.1) + 1 := fun i ↦ by omega
      simp_rw [this, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    rw [hsum, Nat.sub_self, add_zero, Nat.mul_add, ih]
    cases k <;> simp [Nat.mul_succ, Nat.succ_mul]; omega

private lemma bernoulli_product_lb (s : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε : ε < 1 / (4 * Real.sqrt 2)) :
    1 - 2 * Real.sqrt 2 * (s : ℝ) ^ 2 * ε ≤
      (1 - ε) ^ s * (1 - 2 * Real.sqrt 2 * ε) ^
        (∑ a : Fin s, (Finset.univ.filter (fun b : Fin s ↦ a < b)).card) := by
  generalize hm_def : (∑ a : Fin s, (Finset.univ.filter (fun b : Fin s ↦ a < b)).card) = m
  have h2m : 2 * m = s * (s - 1) := hm_def ▸ two_mul_sum_card_lt s
  have hsqrt2_ge : (1 : ℝ) ≤ Real.sqrt 2 :=
    (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have h2s2ε_lt1 : 2 * Real.sqrt 2 * ε < 1 := by
    have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * Real.sqrt 2)).mp hε; linarith
  have hε_lt1 : ε < 1 := lt_of_lt_of_le hε ((div_le_one (by positivity)).mpr (by linarith))
  have hpow1 : 1 - (s : ℝ) * ε ≤ (1 - ε) ^ s := by
    have := one_add_mul_le_pow (a := -ε) (by linarith) s
    linarith [show (1 + -ε) ^ s = (1 - ε) ^ s by ring]
  have hpow2 : 1 - (m : ℝ) * (2 * Real.sqrt 2 * ε) ≤ (1 - 2 * Real.sqrt 2 * ε) ^ m := by
    have := one_add_mul_le_pow (a := -(2 * Real.sqrt 2 * ε)) (by linarith) m
    linarith [show (1 + -(2 * Real.sqrt 2 * ε)) ^ m = (1 - 2 * Real.sqrt 2 * ε) ^ m by ring]
  have h2m_real : (2 : ℝ) * (m : ℝ) ≤ (s : ℝ) ^ 2 := by
    have hleR : (2 : ℝ) * (m : ℝ) ≤ (s : ℝ) * (s : ℝ) := by
      exact_mod_cast (h2m ▸ Nat.mul_le_mul_left s (Nat.sub_le s 1))
    simpa [sq] using hleR
  have hsum_le : (s : ℝ) * ε + (m : ℝ) * (2 * Real.sqrt 2 * ε) ≤
      2 * Real.sqrt 2 * (s : ℝ) ^ 2 * ε := by
    have hm_term : (m : ℝ) * (2 * Real.sqrt 2 * ε) ≤ Real.sqrt 2 * (s : ℝ) ^ 2 * ε := by
      linarith [mul_le_mul_of_nonneg_right h2m_real (show 0 ≤ Real.sqrt 2 * ε by positivity)]
    have hs_le : (s : ℝ) ≤ (s : ℝ) ^ 2 := by
      cases s with
      | zero => simp
      | succ k => push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have hs_term : (s : ℝ) * ε ≤ Real.sqrt 2 * (s : ℝ) ^ 2 * ε :=
      mul_le_mul_of_nonneg_right (by nlinarith) hε0.le
    linarith
  by_cases hneg : 1 - (s : ℝ) * ε - (m : ℝ) * (2 * Real.sqrt 2 * ε) ≤ 0
  · linarith [mul_nonneg (pow_nonneg (show 0 ≤ 1 - ε by linarith) s)
      (pow_nonneg (show 0 ≤ 1 - 2 * Real.sqrt 2 * ε by linarith) m)]
  · push Not at hneg
    have ha_nn : 0 ≤ (s : ℝ) * ε := by positivity
    have hab_nn : 0 ≤ ((s : ℝ) * ε) * ((m : ℝ) * (2 * Real.sqrt 2 * ε)) := by positivity
    have hmul : (1 - (s : ℝ) * ε) * (1 - (m : ℝ) * (2 * Real.sqrt 2 * ε)) ≤
        (1 - ε) ^ s * (1 - 2 * Real.sqrt 2 * ε) ^ m :=
      mul_le_mul hpow1 hpow2 (by linarith) (pow_nonneg (by linarith) s)
    linarith [show 1 - (s : ℝ) * ε - (m : ℝ) * (2 * Real.sqrt 2 * ε) +
      ((s : ℝ) * ε) * ((m : ℝ) * (2 * Real.sqrt 2 * ε)) =
      (1 - (s : ℝ) * ε) * (1 - (m : ℝ) * (2 * Real.sqrt 2 * ε)) by ring]

/-- Expected clique-indicator lower bound for a vertex tuple `f` with injective part map `σ`. -/
private lemma integral_tupInd_ge {r N h s : ℕ} (hh : 16 ≤ h)
    {ε : ℝ} (hε0 : 0 < ε) (hε : ε < 1 / (4 * Real.sqrt 2))
    (R : WeightedGraph (Fin r))
    (hvals : ∀ u v, R.eWeight u v = 0 ∨ R.eWeight u v = 1 / 2 ∨ R.eWeight u v = 1)
    (part : Fin N → Fin r) (X : Fin N → Sph h)
    [∀ ρ, DecidableRel (blowupGraph R part X (ε / Real.sqrt (h : ℝ)) ρ).Adj]
    {σ : Fin s → Fin r} (hσ_inj : Function.Injective σ)
    {f : Fin s → Fin N} (hf_part : ∀ k, part (f k) = σ k) :
    (∏ a : Fin s, ∏ b ∈ Finset.univ.filter (fun b ↦ a < b),
        ((1 - 2 * Real.sqrt 2 * ε) * R.eWeight (σ a) (σ b))) ≤
      ∫ ρ, (∏ a : Fin s, ∏ b ∈ Finset.univ.filter (fun b ↦ a < b),
        if (blowupGraph R part X (ε / Real.sqrt (h : ℝ)) ρ).Adj (f a) (f b) then (1 : ℝ) else 0)
        ∂Measure.pi (fun _ : OrdPair r ↦ haarSO h) := by
  classical
  let P := Measure.pi (fun _ : OrdPair r ↦ haarSO h)
  let μ : ℝ := ε / Real.sqrt (h : ℝ)
  have h2s2ε_lt1 : 2 * Real.sqrt 2 * ε < 1 := by
    have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * Real.sqrt 2)).mp hε; linarith
  have hpairs_prod : ∀ g : Fin s → Fin s → ℝ,
      (∏ a : Fin s, ∏ b ∈ Finset.univ.filter (fun b ↦ a < b), g a b) =
        ∏ q : OrdPair s, g q.1.1 q.1.2 := fun g ↦ by
    rw [Finset.prod_sigma' Finset.univ (fun a : Fin s ↦ Finset.univ.filter (fun b ↦ a < b)) g]
    exact Finset.prod_bij
      (fun q hq ↦ (⟨(q.1, q.2), (Finset.mem_filter.mp (Finset.mem_sigma.mp hq).2).2⟩ : OrdPair s))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by cases h; rfl)
      (fun q _ ↦ ⟨⟨q.1.1, q.1.2⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2⟩⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  let lo (q : OrdPair s) : Fin s := if σ q.1.1 < σ q.1.2 then q.1.1 else q.1.2
  let hi (q : OrdPair s) : Fin s := if σ q.1.1 < σ q.1.2 then q.1.2 else q.1.1
  have hlo_lt_hi : ∀ q : OrdPair s, σ (lo q) < σ (hi q) := fun q ↦ by
    dsimp only [lo, hi]; split_ifs with hlt
    · exact hlt
    · exact lt_of_le_of_ne (not_lt.mp hlt) fun h ↦ q.2.ne' (hσ_inj h)
  let ordMap (q : OrdPair s) : OrdPair r := ⟨(σ (lo q), σ (hi q)), hlo_lt_hi q⟩
  have hord_inj : Function.Injective ordMap := fun q₁ q₂ heq ↦ by
    have hp := congrArg Subtype.val heq
    have h1 : lo q₁ = lo q₂ := hσ_inj (congrArg Prod.fst hp)
    have h2 : hi q₁ = hi q₂ := hσ_inj (congrArg Prod.snd hp)
    dsimp only [lo, hi] at h1 h2
    split_ifs at h1 h2
    · exact Subtype.ext (Prod.ext h1 h2)
    · exact False.elim (lt_asymm (h1 ▸ q₁.2) (h2 ▸ q₂.2))
    · exact False.elim (lt_asymm (h2 ▸ q₁.2) (h1 ▸ q₂.2))
    · exact Subtype.ext (Prod.ext h2 h1)
  let Fq (q : OrdPair s) (g : SOH h) : ℝ :=
    if R.eWeight (σ (lo q)) (σ (hi q)) = 1 then 1
    else if R.eWeight (σ (lo q)) (σ (hi q)) = 1 / 2 then
      if ‖(rotS g (X (f (lo q))) : Euc h) - (X (f (hi q)) : Euc h)‖ < Real.sqrt 2 - μ then 1 else 0
    else 0
  let F (p : OrdPair r) (g : SOH h) : ℝ :=
    if h : ∃ q : OrdPair s, ordMap q = p then Fq (Classical.choose h) g else 1
  have hF_meas : ∀ p : OrdPair r, Measurable (F p) := fun p ↦ by
    dsimp only [F]; split_ifs
    · dsimp only [Fq]; split_ifs
      · exact measurable_const
      · exact measurable_edgeInd_one _ _ μ
      · exact measurable_const
    · exact measurable_const
  have hF_ord : ∀ (q : OrdPair s) (g : SOH h), F (ordMap q) g = Fq q g := fun q g ↦ by
    have hq : ∃ q' : OrdPair s, ordMap q' = ordMap q := ⟨q, rfl⟩
    have hch : Classical.choose hq = q := hord_inj (Classical.choose_spec hq)
    dsimp only [F]; simp only [hq, ↓reduceDIte, hch]
  have hprod_ord : ∀ φ : OrdPair r → ℝ,
      (∀ p ∉ Finset.univ.image ordMap, φ p = 1) →
      ∏ p : OrdPair r, φ p = ∏ q : OrdPair s, φ (ordMap q) := fun φ hφ ↦ by
    rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.image ordMap)) (fun p _ hp ↦ hφ p hp),
      Finset.prod_image (fun _ _ _ _ h ↦ hord_inj h)]
  have htup_eq : ∀ ρ,
      (∏ a : Fin s, ∏ b ∈ Finset.univ.filter (fun b ↦ a < b),
        if (blowupGraph R part X μ ρ).Adj (f a) (f b) then (1 : ℝ) else 0) =
      ∏ p : OrdPair r, F p (ρ p) := fun ρ ↦ by
    rw [hpairs_prod, hprod_ord (fun p ↦ F p (ρ p)) fun p hp ↦ by
      have hnc : ¬ ∃ q : OrdPair s, ordMap q = p := fun ⟨q, hq⟩ ↦
        hp (Finset.mem_image.mpr ⟨q, Finset.mem_univ q, hq⟩)
      simp only [F, hnc, ↓reduceDIte]]
    refine Finset.prod_congr rfl fun q _ ↦ ?_
    rw [hF_ord q]
    have hltf : part (f (lo q)) < part (f (hi q)) := by rw [hf_part, hf_part]; exact hlo_lt_hi q
    have hadj_sym : (blowupGraph R part X μ ρ).Adj (f q.1.1) (f q.1.2) ↔
        (blowupGraph R part X μ ρ).Adj (f (lo q)) (f (hi q)) := by
      by_cases hlt : σ q.1.1 < σ q.1.2 <;> simp [lo, hi, hlt, SimpleGraph.adj_comm]
    simp only [hadj_sym, blowupGraph_adj_lt hltf, hf_part, getRot_of_lt ρ (hlo_lt_hi q), Fq, ordMap]
    rcases hvals (σ (lo q)) (σ (hi q)) with hw | hw | hw <;> simp [hw]
  have hindep : iIndepFun (fun (p : OrdPair r) (ρ : OrdPair r → SOH h) ↦ F p (ρ p)) P :=
    iIndepFun_pi (μ := fun _ : OrdPair r ↦ haarSO h) (X := F)
      (fun p ↦ (hF_meas p).aemeasurable)
  have hfactor : ∫ ρ, (∏ a : Fin s, ∏ b ∈ Finset.univ.filter (fun b ↦ a < b),
        if (blowupGraph R part X μ ρ).Adj (f a) (f b) then (1 : ℝ) else 0) ∂P =
      ∏ q : OrdPair s, ∫ g, Fq q g ∂haarSO h := by
    simp_rw [htup_eq]
    rw [hindep.integral_fun_prod_eq_prod_integral (fun p ↦
      ((hF_meas p).comp (measurable_pi_apply p)).aestronglyMeasurable)]
    have hcomp : ∏ p : OrdPair r, ∫ ρ, F p (ρ p) ∂P = ∏ p : OrdPair r, ∫ g, F p g ∂haarSO h :=
      Finset.prod_congr rfl fun p _ ↦ by
        symm
        rw [← (measurePreserving_eval (fun _ : OrdPair r ↦ haarSO h) p).map_eq,
          integral_map (measurable_pi_apply p).aemeasurable (hF_meas p).aestronglyMeasurable]
    rw [hcomp, hprod_ord (fun p ↦ ∫ g, F p g ∂haarSO h) fun p hp ↦ by
      have hnc : ¬ ∃ q : OrdPair s, ordMap q = p := fun ⟨q, hq⟩ ↦
        hp (Finset.mem_image.mpr ⟨q, Finset.mem_univ q, hq⟩)
      rw [show F p = fun _ ↦ (1 : ℝ) from funext fun _ ↦ by simp only [F, hnc, ↓reduceDIte],
        integral_const, probReal_univ, one_smul]]
    exact Finset.prod_congr rfl fun q _ ↦ by simp_rw [hF_ord]
  rw [hpairs_prod, hfactor]
  refine Finset.prod_le_prod₀
    (fun q _ ↦ mul_nonneg (by linarith) (R.eWeight_nonneg _ _)) fun q _ ↦ ?_
  have hsym : R.eWeight (σ q.1.1) (σ q.1.2) = R.eWeight (σ (lo q)) (σ (hi q)) := by
    by_cases hlt : σ q.1.1 < σ q.1.2 <;> simp [lo, hi, hlt, R.eWeight_symm]
  rw [hsym]
  dsimp only [Fq]
  rcases hvals (σ (lo q)) (σ (hi q)) with hw | hw | hw
  · simp [hw]
  · simp only [hw, show (1 / 2 : ℝ) ≠ 1 by norm_num, ↓reduceIte]
    linarith [integral_edgeInd_one_ge hh hε0 (X (f (lo q))) (X (f (hi q)))]
  · simp only [hw, mul_one, ↓reduceIte, integral_const, probReal_univ, one_smul]
    nlinarith [Real.sqrt_nonneg 2]

private lemma integral_blowupGraph_cliqueDensity_ge {r N h s : ℕ} (hh : 16 ≤ h)
    {ε : ℝ} (hε0 : 0 < ε) (hε : ε < 1 / (4 * Real.sqrt 2)) (hN : 0 < N)
    (R : WeightedGraph (Fin r))
    (hvals : ∀ u v, R.eWeight u v = 0 ∨ R.eWeight u v = 1 / 2 ∨ R.eWeight u v = 1)
    (part : Fin N → Fin r) (X : Fin N → Sph h)
    [∀ ρ, DecidableRel (blowupGraph R part X (ε / Real.sqrt (h : ℝ)) ρ).Adj]
    (hsize : ∀ i : Fin r, (1 - ε) * R.vWeight i ≤ ((partSet part i).card : ℝ) / (N : ℝ)) :
    (1 - 2 * Real.sqrt 2 * (s : ℝ) ^ 2 * ε) * R.cliqueDensity s ≤
      ∫ ρ, graphCliqueDensity (blowupGraph R part X (ε / Real.sqrt (h : ℝ)) ρ) s
        ∂Measure.pi (fun _ : OrdPair r ↦ haarSO h) := by
  classical
  let P := Measure.pi (fun _ : OrdPair r ↦ haarSO h)
  let μ : ℝ := ε / Real.sqrt (h : ℝ)
  have h2s2ε_lt1 : 2 * Real.sqrt 2 * ε < 1 := by
    have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * Real.sqrt 2)).mp hε; linarith
  have hε_lt1 : ε < 1 := lt_of_lt_of_le hε ((div_le_one (by positivity)).mpr <| by
    have := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num : (1 : ℝ) ^ 2 ≤ 2)
    linarith)
  let injTuples : Finset (Fin s → Fin r) := univ.filter Function.Injective
  let fiber : (Fin s → Fin r) → Finset (Fin s → Fin N) :=
    fun σ ↦ univ.filter (fun f ↦ ∀ k, part (f k) = σ k)
  let tupInd (ρ : OrdPair r → SOH h) (f : Fin s → Fin N) : ℝ :=
    ∏ a : Fin s, ∏ b ∈ univ.filter (fun b ↦ a < b),
      if (blowupGraph R part X μ ρ).Adj (f a) (f b) then (1 : ℝ) else 0
  have htup_le1 : ∀ ρ f, tupInd ρ f ≤ 1 := fun ρ f ↦
    prod_le_one₀ (fun _ _ ↦ prod_nonneg fun _ _ ↦ by split_ifs <;> norm_num) fun _ _ ↦
      prod_le_one₀ (fun _ _ ↦ by split_ifs <;> norm_num) fun _ _ ↦ by split_ifs <;> norm_num
  have hpointwise : ∀ ρ,
      (∑ σ ∈ injTuples, ∑ f ∈ fiber σ, tupInd ρ f) / (N : ℝ) ^ s ≤
        graphCliqueDensity (blowupGraph R part X μ ρ) s := fun ρ ↦ by
    rw [graphCliqueDensity_def, labelledCliqueCount_def, Fintype.card_fin]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    let C : Finset (Fin s → Fin N) :=
      univ.filter (fun f ↦ ∀ a b : Fin s, a ≠ b → (blowupGraph R part X μ ρ).Adj (f a) (f b))
    have hdisj : (injTuples : Set (Fin s → Fin r)).PairwiseDisjoint fiber := fun _ _ _ _ hne ↦
      disjoint_left.mpr fun f hf1 hf2 ↦ hne (funext fun k ↦
        ((mem_filter.mp hf1).2 k).symm.trans ((mem_filter.mp hf2).2 k))
    have hle_ind : ∀ f : Fin s → Fin N, tupInd ρ f ≤ if f ∈ C then (1 : ℝ) else 0 := fun f ↦ by
      by_cases hf : f ∈ C
      · simp only [hf, ↓reduceIte]; exact htup_le1 ρ f
      · simp only [hf, ↓reduceIte]
        simp only [C, mem_filter] at hf
        push Not at hf
        rcases hf (mem_univ f) with ⟨a, b, hab, hnadj⟩
        have h0 : tupInd ρ f = 0 := by
          rcases lt_or_gt_of_ne hab with hlt | hgt
          · exact prod_eq_zero (mem_univ a)
              (prod_eq_zero (mem_filter.mpr ⟨mem_univ b, hlt⟩) (by simp [hnadj]))
          · exact prod_eq_zero (mem_univ b)
              (prod_eq_zero (mem_filter.mpr ⟨mem_univ a, hgt⟩)
                (by simp [show ¬ (blowupGraph R part X μ ρ).Adj (f b) (f a) from
                  fun h ↦ hnadj h.symm]))
        linarith
    calc ∑ σ ∈ injTuples, ∑ f ∈ fiber σ, tupInd ρ f
        = ∑ f ∈ injTuples.biUnion fiber, tupInd ρ f := (sum_biUnion hdisj).symm
      _ ≤ ∑ f ∈ injTuples.biUnion fiber, if f ∈ C then (1 : ℝ) else 0 :=
          sum_le_sum fun f _ ↦ hle_ind f
      _ ≤ ∑ f : Fin s → Fin N, if f ∈ C then (1 : ℝ) else 0 :=
          sum_le_univ_sum_of_nonneg fun _ ↦ by split_ifs <;> norm_num
      _ = (C.card : ℝ) := by simp
  have hint_tup : ∀ f : Fin s → Fin N, Integrable (fun ρ ↦ tupInd ρ f) P := fun f ↦
    Integrable.of_bound
      (Finset.measurable_prod _ fun a _ ↦ Finset.measurable_prod _ fun b _ ↦
        measurable_blowupGraph_adjInd R part X μ (f a) (f b)).aestronglyMeasurable
      1 (ae_of_all _ fun ρ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (prod_nonneg fun _ _ ↦
          prod_nonneg fun _ _ ↦ by split_ifs <;> norm_num)]
        exact htup_le1 ρ f)
  have hmain_int : (∑ σ ∈ injTuples, ∑ f ∈ fiber σ, ∫ ρ, tupInd ρ f ∂P) / (N : ℝ) ^ s ≤
      ∫ ρ, graphCliqueDensity (blowupGraph R part X μ ρ) s ∂P := by
    have hle := integral_mono
      ((integrable_finsetSum _ fun _ _ ↦ integrable_finsetSum _ fun f _ ↦ hint_tup f).div_const _)
      (integrable_blowupGraph_cliqueDensity R part X μ) hpointwise
    rw [integral_div, integral_finsetSum _ (fun _ _ ↦
      integrable_finsetSum _ fun f _ ↦ hint_tup f)] at hle
    simpa only [integral_finsetSum _ (fun f _ ↦ hint_tup f)] using hle
  have hfiber_card : ∀ σ : Fin s → Fin r,
      ((fiber σ).card : ℝ) = ∏ k : Fin s, ((partSet part (σ k)).card : ℝ) := fun σ ↦ by
    have hbij : (fiber σ).card = Fintype.card (∀ k : Fin s, ↥(partSet part (σ k))) := by
      rw [← card_univ]
      exact card_bij (fun f hf k ↦ ⟨f k, mem_partSet.mpr ((mem_filter.mp hf).2 k)⟩)
        (fun _ _ ↦ mem_univ _)
        (fun _ _ _ _ h ↦ funext fun k ↦ congrArg Subtype.val (congrFun h k))
        (fun g _ ↦ ⟨fun k ↦ (g k).1, mem_filter.mpr ⟨mem_univ _, fun k ↦ mem_partSet.mp (g k).2⟩,
          funext fun _ ↦ rfl⟩)
    rw [hbij, Fintype.card_pi, Nat.cast_prod]
    exact prod_congr rfl fun _ _ ↦ by rw [Fintype.card_coe]
  have hsum_ge :
      (1 - ε) ^ s * (1 - 2 * Real.sqrt 2 * ε) ^
          (∑ a : Fin s, (univ.filter (fun b : Fin s ↦ a < b)).card) * R.cliqueDensity s ≤
        (∑ σ ∈ injTuples, ∑ f ∈ fiber σ, ∫ ρ, tupInd ρ f ∂P) / (N : ℝ) ^ s := by
    rw [R.cliqueDensity_eq_sum_inj s, mul_sum, sum_div]
    refine sum_le_sum fun σ hσ ↦ ?_
    have hinner : ((fiber σ).card : ℝ) *
        (∏ a : Fin s, ∏ b ∈ univ.filter (fun b ↦ a < b),
          ((1 - 2 * Real.sqrt 2 * ε) * R.eWeight (σ a) (σ b))) ≤
        ∑ f ∈ fiber σ, ∫ ρ, tupInd ρ f ∂P := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun f hf ↦ integral_tupInd_ge hh hε0 hε R hvals part X
        (mem_filter.mp hσ).2 (mem_filter.mp hf).2
    have hv_ge : (1 - ε) ^ s * (∏ k : Fin s, R.vWeight (σ k)) ≤
        ((fiber σ).card : ℝ) / (N : ℝ) ^ s := by
      rw [hfiber_card σ, show (N : ℝ) ^ s = ∏ _k : Fin s, (N : ℝ) by simp, ← prod_div_distrib]
      calc (1 - ε) ^ s * (∏ k : Fin s, R.vWeight (σ k))
          = ∏ k : Fin s, ((1 - ε) * R.vWeight (σ k)) := by
            rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
        _ ≤ ∏ k : Fin s, ((partSet part (σ k)).card : ℝ) / (N : ℝ) :=
            prod_le_prod₀ (fun _ _ ↦ mul_nonneg (by linarith) (R.vWeight_nonneg _))
              fun k _ ↦ hsize (σ k)
    have he_eq : ∏ a : Fin s, ∏ b ∈ univ.filter (fun b ↦ a < b),
          ((1 - 2 * Real.sqrt 2 * ε) * R.eWeight (σ a) (σ b)) =
        (1 - 2 * Real.sqrt 2 * ε) ^ (∑ a : Fin s, (univ.filter (fun b : Fin s ↦ a < b)).card) *
          (∏ a : Fin s, ∏ b ∈ univ.filter (fun b ↦ a < b), R.eWeight (σ a) (σ b)) := by
      simp_rw [prod_mul_distrib, prod_const]; rw [prod_pow_eq_pow_sum]
    have hprod_nn : 0 ≤ ∏ a : Fin s, ∏ b ∈ univ.filter (fun b ↦ a < b),
        ((1 - 2 * Real.sqrt 2 * ε) * R.eWeight (σ a) (σ b)) :=
      prod_nonneg fun _ _ ↦ prod_nonneg fun _ _ ↦ mul_nonneg (by linarith) (R.eWeight_nonneg _ _)
    calc _ = ((1 - ε) ^ s * ∏ k : Fin s, R.vWeight (σ k)) *
            (∏ a : Fin s, ∏ b ∈ univ.filter (fun b ↦ a < b),
              ((1 - 2 * Real.sqrt 2 * ε) * R.eWeight (σ a) (σ b))) := by rw [he_eq]; ring
      _ ≤ (((fiber σ).card : ℝ) / (N : ℝ) ^ s) * _ := mul_le_mul_of_nonneg_right hv_ge hprod_nn
      _ ≤ (∑ f ∈ fiber σ, ∫ ρ, tupInd ρ f ∂P) / (N : ℝ) ^ s := by
          rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hinner (by positivity)
  exact ((mul_le_mul_of_nonneg_right (bernoulli_product_lb s hε0 hε)
    (R.cliqueDensity_nonneg s)).trans hsum_ge).trans hmain_int

/-- Choose integer sizes `m : Fin k → ℕ` summing to `N` with `w i * N - 1 < m i`. -/
private lemma exists_floor_sizes {k N : ℕ} (hk : 0 < k) (w : Fin k → ℝ)
    (hw_nn : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) :
    ∃ m : Fin k → ℕ, ∑ i, m i = N ∧ ∀ i, ⌊w i * (N : ℝ)⌋₊ ≤ m i := by
  let base : Fin k → ℕ := fun i ↦ ⌊w i * (N : ℝ)⌋₊
  have hsum_base : ∑ i, base i ≤ N := by
    have hle : ((∑ i : Fin k, base i : ℕ) : ℝ) ≤ (N : ℝ) := by
      rw [Nat.cast_sum]
      exact (sum_le_sum fun i _ ↦ Nat.floor_le (mul_nonneg (hw_nn i) (Nat.cast_nonneg N))).trans_eq
        (by rw [← sum_mul, hsum, one_mul])
    exact_mod_cast hle
  let i0 : Fin k := ⟨0, hk⟩
  refine ⟨fun i ↦ if i = i0 then base i + (N - ∑ j, base j) else base i, ?_, fun i ↦ by
    dsimp only [base]; split_ifs <;> omega⟩
  have hrest : ∑ i ∈ univ.erase i0, (if i = i0 then base i + (N - ∑ j, base j) else base i) =
      ∑ i ∈ univ.erase i0, base i := sum_congr rfl fun i hi ↦ by simp [(mem_erase.mp hi).1]
  have := add_sum_erase univ base (mem_univ i0)
  rw [← add_sum_erase _ _ (mem_univ i0), hrest]; simp only [↓reduceIte]; omega

private lemma exists_part_of_sum_eq {r N : ℕ} (n : Fin r → ℕ) (hsum : ∑ i, n i = N) :
    ∃ part : Fin N → Fin r, ∀ i : Fin r, (partSet part i).card = n i := by
  let e : (i : Fin r) × Fin (n i) ≃ Fin N :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_sigma]; simpa using hsum)
  refine ⟨fun v ↦ (e.symm v).1, fun i ↦ ?_⟩
  rw [← Fintype.card_fin (n i), ← Finset.card_univ]; symm
  refine Finset.card_bij (fun k _ ↦ e ⟨i, k⟩) (fun _ _ ↦ mem_partSet.mpr (by simp))
    (fun _ _ _ _ h ↦ eq_of_heq (Sigma.mk.inj (e.injective h)).2) fun v hv ↦ ?_
  have hi : (e.symm v).1 = i := mem_partSet.mp hv
  refine ⟨Fin.cast (congrArg n hi) (e.symm v).2, Finset.mem_univ _, ?_⟩
  have hsig : ∀ (p : (j : Fin r) × Fin (n j)) (hp : p.1 = i),
      (⟨i, Fin.cast (congrArg n hp) p.2⟩ : (j : Fin r) × Fin (n j)) = p :=
    fun ⟨_, _⟩ hp ↦ by subst hp; rfl
  rw [hsig (e.symm v) hi, e.apply_symm_apply]

private lemma indepNum_le_of_iso {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.indepNum ≤ H.indepNum := by
  have := Fintype.ofFinite V
  have := Fintype.ofFinite W
  obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
  have hmap : H.IsIndepSet (I.map e.toEquiv.toEmbedding : Set W) := by
    intro a ha b hb hab hadj
    rcases Finset.mem_map.mp (Finset.mem_coe.mp ha) with ⟨u, hu, rfl⟩
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hb) with ⟨v, hv, rfl⟩
    exact hI.isIndepSet hu hv (fun h ↦ hab (congrArg e h)) (e.map_rel_iff.mp hadj)
  simpa [hI.card_eq] using hmap.card_le_indepNum

private lemma exists_sphere_embedding_of_ge {r N h : ℕ} (part : Fin N → Fin r) {μ c : ℝ} {N₀ : ℕ}
    (hBE : ∀ n ≥ N₀, ∃ X : Fin n → Sph h,
      ((bollobasErdosPartGraph X μ).indepNum : ℝ) ≤ c * (n : ℝ))
    (hge : ∀ i : Fin r, N₀ ≤ (partSet part i).card) :
    ∃ X : Fin N → Sph h, ∀ i : Fin r,
      ((bollobasErdosPartGraph
        (fun v : ↥(partSet part i : Set (Fin N)) ↦ X (v : Fin N)) μ).indepNum : ℝ) ≤
        c * ((partSet part i).card : ℝ) := by
  choose Xpart hXpart using fun i : Fin r ↦ hBE (partSet part i).card (hge i)
  let e : ∀ i : Fin r, ↥(partSet part i : Set (Fin N)) ≃ Fin (partSet part i).card :=
    fun i ↦ (partSet part i).equivFin
  refine ⟨fun v ↦ Xpart (part v) (e (part v) ⟨v, mem_partSet.mpr rfl⟩), fun i ↦ ?_⟩
  let G₁ := bollobasErdosPartGraph
    (fun v : ↥(partSet part i : Set (Fin N)) ↦
      Xpart (part (v : Fin N)) (e (part (v : Fin N)) ⟨(v : Fin N), mem_partSet.mpr rfl⟩)) μ
  let G₂ := bollobasErdosPartGraph (Xpart i) μ
  have hiso : G₁ ≃g G₂ :=
    { toEquiv := e i
      map_rel_iff' := fun {u v} ↦ by
        have hXu : Xpart (part (u : Fin N))
            (e (part (u : Fin N)) ⟨(u : Fin N), mem_partSet.mpr rfl⟩) = Xpart i (e i u) := by
          cases u with
          | mk u' hu' => have hu : part u' = i := mem_partSet.mp hu'; subst hu; rfl
        have hXv : Xpart (part (v : Fin N))
            (e (part (v : Fin N)) ⟨(v : Fin N), mem_partSet.mpr rfl⟩) = Xpart i (e i v) := by
          cases v with
          | mk v' hv' => have hv : part v' = i := mem_partSet.mp hv'; subst hv; rfl
        simp only [G₁, G₂, bollobasErdosPartGraph_adj, hXu, hXv, (e i).injective.ne_iff] }
  have hind_eq : G₁.indepNum = G₂.indepNum :=
    le_antisymm (indepNum_le_of_iso hiso) (indepNum_le_of_iso hiso.symm)
  rw [hind_eq]; exact hXpart i

end BlowupExpectation

/-! ### 2. Theorem `\ref{reduction-LB}` and Structural Partitioned Blowup Theorem -/

section ReductionLB

private lemma exists_k3free_small_indep {h : ℕ} {ε : ℝ} (hε : 0 < ε) (hh : 16 ≤ h) :
    ∀ᶠ N : ℕ in atTop,
      ∃ (G : SimpleGraph (Fin N)) (_ : DecidableRel G.Adj),
        G.CliqueFree 3 ∧
        (G.indepNum : ℝ) ≤ Real.exp (-ε * Real.sqrt (h : ℝ) / 4) * (N : ℝ) := by
  classical
  let h' : ℕ := max 16 (Nat.ceil (2 * ε * Real.sqrt (h : ℝ)) ^ 2 + 1)
  have hh' : 16 ≤ h' := le_max_left _ _
  have hsqrt_ge : 2 * ε * Real.sqrt (h : ℝ) ≤ Real.sqrt (h' : ℝ) := by
    have h1 : (Nat.ceil (2 * ε * Real.sqrt (h : ℝ)) : ℝ) ^ 2 ≤ (h' : ℝ) := by
      exact_mod_cast le_trans (Nat.le_succ _) (le_max_right 16 _)
    have hsq : (2 * ε * Real.sqrt (h : ℝ)) ^ 2 ≤
        (Nat.ceil (2 * ε * Real.sqrt (h : ℝ)) : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (Nat.le_ceil _) 2
    rw [Real.le_sqrt (by positivity) (Nat.cast_nonneg h')]
    linarith
  filter_upwards [exists_bollobasErdosPart_indepNum_le hh' (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)] with N hN
  rcases hN with ⟨X, _, hind⟩
  refine ⟨bollobasErdosPartGraph X ((1 / 2 : ℝ) / Real.sqrt (h' : ℝ)), inferInstance,
    bollobasErdosPartGraph_cliqueFree_three hh' (by norm_num) X, ?_⟩
  exact hind.trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (Nat.cast_nonneg N))

private lemma weightedGraph_pos_support {r s t : ℕ} (R : WeightedGraph (Fin r))
    (hR : R.IsWeightedCliqueFree t) :
    ∃ (m : ℕ) (R' : WeightedGraph (Fin m)),
      0 < m ∧ (∀ i : Fin m, 0 < R'.vWeight i) ∧
      (∀ u v, R'.eWeight u v = 0 ∨ R'.eWeight u v = 1 / 2 ∨ R'.eWeight u v = 1) ∧
      R'.IsWeightedCliqueFree t ∧ R.cliqueDensity s ≤ R'.cliqueDensity s := by
  classical
  let S : Finset (Fin r) := Finset.univ.filter (fun v ↦ 0 < R.vWeight v)
  have hS_ne : S.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hall0 : ∀ v : Fin r, R.vWeight v = 0 := fun v ↦ le_antisymm
      (not_lt.mp fun h ↦ by
        have hv : v ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩
        rw [hemp] at hv; exact Finset.notMem_empty v hv) (R.vWeight_nonneg v)
    have hsum := R.sum_vWeight; simp [hall0] at hsum
  let e : S ≃ Fin S.card := S.equivFin
  let R₀ : WeightedGraph (Fin S.card) :=
    { vWeight := fun i ↦ R.vWeight (e.symm i).1
      eWeight := fun i j ↦ R.eWeight (e.symm i).1 (e.symm j).1
      vWeight_nonneg := fun _ ↦ R.vWeight_nonneg _
      sum_vWeight := by
        rw [Equiv.sum_comp e.symm (fun v : S ↦ R.vWeight v.1), Finset.univ_eq_attach,
          Finset.sum_attach S R.vWeight]
        have hsub : ∑ v ∈ S, R.vWeight v = ∑ v : Fin r, R.vWeight v :=
          Finset.sum_subset (Finset.subset_univ S) fun v _ hnot ↦ le_antisymm
            (not_lt.mp fun h ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩))
            (R.vWeight_nonneg v)
        rw [hsub, R.sum_vWeight]
      eWeight_nonneg := fun _ _ ↦ R.eWeight_nonneg _ _
      eWeight_le_one := fun _ _ ↦ R.eWeight_le_one _ _
      eWeight_symm := fun _ _ ↦ R.eWeight_symm _ _
      eWeight_self := fun _ ↦ R.eWeight_self _ }
  have hR₀_free : R₀.IsWeightedCliqueFree t := fun S₁ S₂ hwc ↦ by
    let emb : Fin S.card ↪ Fin r :=
      ⟨fun i ↦ (e.symm i).1, fun _ _ h ↦ e.symm.injective (Subtype.ext h)⟩
    refine hR (S₁.map emb) (S₂.map emb) ⟨Finset.map_subset_map.mpr hwc.1,
      by simpa using hwc.2.1, by simpa using hwc.2.2.1, by simpa using hwc.2.2.2.1, ?_, ?_⟩
    · intro u hu v hv huv
      rcases Finset.mem_map.mp (Finset.mem_coe.mp hu) with ⟨a, ha, rfl⟩
      rcases Finset.mem_map.mp (Finset.mem_coe.mp hv) with ⟨b, hb, rfl⟩
      exact ⟨huv, (hwc.2.2.2.2.1 ha hb (fun h ↦ huv (congrArg emb h))).2⟩
    · intro u hu v hv huv
      rcases Finset.mem_map.mp (Finset.mem_coe.mp hu) with ⟨a, ha, rfl⟩
      rcases Finset.mem_map.mp (Finset.mem_coe.mp hv) with ⟨b, hb, rfl⟩
      exact ⟨huv, (hwc.2.2.2.2.2 ha hb (fun h ↦ huv (congrArg emb h))).2⟩
  have hR₀_dens : R.cliqueDensity s = R₀.cliqueDensity s := by
    rw [R.cliqueDensity_def, R₀.cliqueDensity_def]
    let good : Finset (Fin s → Fin r) := Finset.univ.filter (fun σ ↦ ∀ k, σ k ∈ S)
    have hsub : ∑ σ : Fin s → Fin r,
          (∏ i : Fin s, R.vWeight (σ i)) *
            ∏ i : Fin s, ∏ j ∈ Finset.univ.filter (fun j ↦ i < j), R.eWeight (σ i) (σ j) =
        ∑ σ ∈ good,
          (∏ i : Fin s, R.vWeight (σ i)) *
            ∏ i : Fin s, ∏ j ∈ Finset.univ.filter (fun j ↦ i < j), R.eWeight (σ i) (σ j) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ good) fun σ _ hnot ↦ ?_
      simp only [good, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hnot
      rcases hnot with ⟨k, hk⟩
      have hv0 : R.vWeight (σ k) = 0 := le_antisymm
        (not_lt.mp fun h ↦ hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)) (R.vWeight_nonneg _)
      rw [Finset.prod_eq_zero (Finset.mem_univ k) hv0, zero_mul]
    rw [hsub]
    exact Finset.sum_bij (fun σ hσ k ↦ e ⟨σ k, (Finset.mem_filter.mp hσ).2 k⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ heq ↦ funext fun k ↦ congrArg Subtype.val (e.injective (congrFun heq k)))
      (fun τ _ ↦ ⟨fun k ↦ (e.symm (τ k)).1,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k ↦ (e.symm (τ k)).2⟩,
        funext fun _ ↦ by simp⟩)
      (fun _ _ ↦ by simp [R₀])
  refine ⟨S.card, R₀.roundHalf, hS_ne.card_pos, fun i ↦ (Finset.mem_filter.mp (e.symm i).2).2,
    fun u v ↦ by rw [WeightedGraph.roundHalf_eWeight]; split_ifs <;> simp,
    (R₀.isWeightedCliqueFree_round_half t).mpr hR₀_free, hR₀_dens ▸ R₀.cliqueDensity_le_roundHalf s⟩

/-- **Weighted-to-graph lower bound reduction**: for every $\mathcal{K}_t$-free weighted graph $R$
($t \ge 3$), every $\varepsilon > 0$, and every $h \ge 16$, for all sufficiently large $N$ there
exists a $K_t$-free graph $G$ on $\mathrm{Fin}\,N$ with
$\alpha(G) \le 3 e^{-\varepsilon\sqrt{h}/4} N$ and
$d_{K_s}(G) \ge (1 - 2\sqrt{2}\,s^2\varepsilon)\,d_{K_s}(R)$. -/
theorem exists_graph_of_weightedGraph_lb {r s t h : ℕ} (ht : 3 ≤ t)
    (R : WeightedGraph (Fin r)) (hR : R.IsWeightedCliqueFree t)
    {ε : ℝ} (hε : 0 < ε) (hh : 16 ≤ h) :
    ∀ᶠ N : ℕ in atTop,
      ∃ (G : SimpleGraph (Fin N)) (_ : DecidableRel G.Adj),
        G.CliqueFree t ∧
        (G.indepNum : ℝ) ≤ 3 * Real.exp (-ε * Real.sqrt (h : ℝ) / 4) * (N : ℝ) ∧
        (1 - 2 * Real.sqrt 2 * (s : ℝ) ^ 2 * ε) * R.cliqueDensity s ≤ graphCliqueDensity G s := by
  classical
  by_cases hs1 : s ≤ 1
  · filter_upwards [exists_k3free_small_indep hε hh, Filter.eventually_ge_atTop 1] with N hN hN1
    rcases hN with ⟨G, inst, hcf3, hind⟩
    refine ⟨G, inst, hcf3.mono ht, ?_, ?_⟩
    · have hnn : 0 ≤ Real.exp (-ε * Real.sqrt (h : ℝ) / 4) * (N : ℝ) := by positivity
      linarith
    · interval_cases s
      · simp [graphCliqueDensity_def, labelledCliqueCount_def]
      · have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
        have hcard1 : labelledCliqueCount G 1 = N := by
          rw [labelledCliqueCount_def]
          have huniv : Finset.univ.filter
              (fun f : Fin 1 → Fin N ↦ ∀ i j : Fin 1, i ≠ j → G.Adj (f i) (f j)) = Finset.univ := by
            ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            intro i j hij; exact absurd (Subsingleton.elim i j) hij
          rw [huniv, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
            pow_one]
        rw [WeightedGraph.cliqueDensity_one, mul_one, graphCliqueDensity_def, hcard1,
          Fintype.card_fin, pow_one, div_self hN_pos.ne']
        have hterm : (0 : ℝ) ≤ 2 * Real.sqrt 2 * ((1 : ℕ) : ℝ) ^ 2 * ε := by positivity
        linarith
  · by_cases hε_big : 1 / (4 * Real.sqrt 2) ≤ ε
    · filter_upwards [exists_k3free_small_indep hε hh, Filter.eventually_ge_atTop 1] with N hN _
      rcases hN with ⟨G, inst, hcf3, hind⟩
      refine ⟨G, inst, hcf3.mono ht, ?_, ?_⟩
      · have hnn : 0 ≤ Real.exp (-ε * Real.sqrt (h : ℝ) / 4) * (N : ℝ) := by positivity
        linarith
      · have hs2 : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (show 2 ≤ s by omega)
        have hcoef : 1 - 2 * Real.sqrt 2 * (s : ℝ) ^ 2 * ε ≤ 0 := by
          have := (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * Real.sqrt 2)).mp hε_big
          nlinarith [Real.sqrt_nonneg 2]
        exact (mul_nonpos_of_nonpos_of_nonneg hcoef (R.cliqueDensity_nonneg s)).trans
          (graphCliqueDensity_nonneg G s)
    · have hε_small : ε < 1 / (4 * Real.sqrt 2) := not_le.mp hε_big
      have hε_lt1 : ε < 1 := lt_of_lt_of_le hε_small ((div_le_one (by positivity)).mpr <| by
        have := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num : (1 : ℝ) ^ 2 ≤ 2)
        linarith)
      obtain ⟨m, R', hm, hw_pos, hvals, hR'_free, hR'_dens⟩ :=
        weightedGraph_pos_support (s := s) R hR
      obtain ⟨N₀, hBE⟩ := eventually_atTop.mp (exists_bollobasErdosPart_indepNum_le hh hε hε_lt1)
      let wmin : ℝ := Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩) R'.vWeight
      have hwmin_pos : 0 < wmin := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hw_pos i
      have hwmin_le : ∀ i : Fin m, wmin ≤ R'.vWeight i := fun i ↦
        Finset.inf'_le R'.vWeight (Finset.mem_univ i)
      filter_upwards [Filter.eventually_ge_atTop
        (max 1 (max (Nat.ceil (((N₀ : ℝ) + 1) / wmin)) (Nat.ceil (1 / (ε * wmin)))))] with N hN
      have hN_pos : 0 < N := lt_of_lt_of_le Nat.zero_lt_one ((le_max_left _ _).trans hN)
      have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
      obtain ⟨n, hsum_n, hn_base⟩ := exists_floor_sizes (N := N) hm R'.vWeight R'.vWeight_nonneg
        R'.sum_vWeight
      have hn_ge_N₀ : ∀ i : Fin m, N₀ ≤ n i := fun i ↦ by
        have h1 : ((N₀ : ℝ) + 1) / wmin ≤ (N : ℝ) := (Nat.le_ceil _).trans <| by
          exact_mod_cast (le_max_left _ _).trans ((le_max_right 1 _).trans hN)
        have h2 : (N₀ : ℝ) + 1 ≤ R'.vWeight i * (N : ℝ) := by
          have := (div_le_iff₀ hwmin_pos).mp h1; nlinarith [hwmin_le i]
        exact (Nat.le_floor (by linarith)).trans (hn_base i)
      have hn_ratio : ∀ i : Fin m, (1 - ε) * R'.vWeight i ≤ (n i : ℝ) / (N : ℝ) := fun i ↦ by
        have h1 : 1 / (ε * wmin) ≤ (N : ℝ) := (Nat.le_ceil _).trans <| by
          exact_mod_cast (le_max_right _ _).trans ((le_max_right 1 _).trans hN)
        have h2 : 1 ≤ ε * R'.vWeight i * (N : ℝ) := by
          have := (div_le_iff₀ (mul_pos hε hwmin_pos)).mp h1; nlinarith [hwmin_le i]
        have h3 : (⌊R'.vWeight i * (N : ℝ)⌋₊ : ℝ) ≤ (n i : ℝ) := by exact_mod_cast hn_base i
        rw [le_div_iff₀ hN_real]
        nlinarith [Nat.lt_floor_add_one (R'.vWeight i * (N : ℝ))]
      obtain ⟨part, hpart_card⟩ := exists_part_of_sum_eq n hsum_n
      let μ : ℝ := ε / Real.sqrt (h : ℝ)
      obtain ⟨X, hX⟩ := exists_sphere_embedding_of_ge part (μ := μ)
        (c := Real.exp (-ε * Real.sqrt (h : ℝ) / 4))
        (fun k hk ↦ by rcases hBE k hk with ⟨Xk, _, hXk⟩; exact ⟨Xk, hXk⟩)
        (fun i ↦ hpart_card i ▸ hn_ge_N₀ i)
      obtain ⟨ρ, hρ⟩ := exists_ge_of_le_integral (integrable_blowupGraph_cliqueDensity R' part X μ)
        (integral_blowupGraph_cliqueDensity_ge (s := s) hh hε hε_small hN_pos R' hvals part X
          (fun i ↦ hpart_card i ▸ hn_ratio i))
      refine ⟨blowupGraph R' part X μ ρ, inferInstance,
        blowupGraph_cliqueFree ht hR'_free hvals part X (by positivity) (mu_lt_quarter hh hε_lt1) ρ,
        ?_, ?_⟩
      · have hind := blowupGraph_indepNum_le R' part X μ ρ hX
        have hnn : 0 ≤ Real.exp (-ε * Real.sqrt (h : ℝ) / 4) * (N : ℝ) := by positivity
        linarith
      · by_cases hpos : 0 ≤ 1 - 2 * Real.sqrt 2 * (s : ℝ) ^ 2 * ε
        · exact (mul_le_mul_of_nonneg_left hR'_dens hpos).trans hρ
        · push Not at hpos
          exact (mul_nonpos_of_nonpos_of_nonneg hpos.le (R.cliqueDensity_nonneg s)).trans
            (graphCliqueDensity_nonneg _ s)

/-- Given a weighted graph $R$ on $\mathrm{Fin}\,b$ with block partition $B$, choose integer part
sizes $n : \mathrm{Fin}\,b \to \mathbb{N}$ summing to $N$, equipartitioned within each block,
with $n(v) > w(v) N - 2$. -/
private lemma exists_block_equipartition_sizes {a b N : ℕ} (R : WeightedGraph (Fin b))
    {B : Fin a → Finset (Fin b)} (hB : R.HasBlockPartition a B) :
    ∃ n : Fin b → ℕ,
      ∑ v : Fin b, n v = N ∧
      (∀ i : Fin a, ∀ u ∈ B i, ∀ v ∈ B i, n u ≤ n v + 1) ∧
      (∀ v : Fin b, R.vWeight v * (N : ℝ) - 2 < (n v : ℝ)) := by
  classical
  have hb_pos : 0 < b := by simpa using Fintype.card_pos_iff.mpr R.nonempty_of_weightedGraph
  have ha_pos : 0 < a := by obtain ⟨i, _⟩ := hB.2.2.1 ⟨0, hb_pos⟩; exact Fin.pos i
  let W : Fin a → ℝ := fun i ↦ ∑ v ∈ B i, R.vWeight v
  have hsum_W : ∑ i : Fin a, W i = 1 := by
    rw [← Finset.sum_biUnion (fun i _ j _ hij ↦ hB.2.1 i j hij), hB.biUnion_eq_univ, R.sum_vWeight]
  have hW_eq : ∀ i : Fin a, ∀ v ∈ B i, W i = ((B i).card : ℝ) * R.vWeight v := fun i v hv ↦ by
    calc W i = ∑ _u ∈ B i, R.vWeight v := Finset.sum_congr rfl fun u hu ↦ hB.2.2.2.1 i u hu v hv
      _ = ((B i).card : ℝ) * R.vWeight v := by simp
  obtain ⟨m, hsum_m, hm_base⟩ := exists_floor_sizes (N := N) ha_pos W
    (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ R.vWeight_nonneg _) hsum_W
  let blk : Fin b → Fin a := fun v ↦ Classical.choose (hB.2.2.1 v)
  have hblk_mem : ∀ v : Fin b, v ∈ B (blk v) := fun v ↦ Classical.choose_spec (hB.2.2.1 v)
  have hblk_eq : ∀ i : Fin a, ∀ v ∈ B i, blk v = i := fun i v hv ↦ by
    by_contra hne; exact Finset.disjoint_left.mp (hB.2.1 (blk v) i hne) (hblk_mem v) hv
  let idxIn : ∀ i : Fin a, B i ≃ Fin (B i).card := fun i ↦ (B i).equivFin
  let n : Fin b → ℕ := fun v ↦
    m (blk v) / (B (blk v)).card +
      if (idxIn (blk v) ⟨v, hblk_mem v⟩).1 < m (blk v) % (B (blk v)).card then 1 else 0
  have hn_eq : ∀ (i : Fin a) (v : Fin b) (hv : v ∈ B i),
      n v = m i / (B i).card + if (idxIn i ⟨v, hv⟩).1 < m i % (B i).card then 1 else 0 := by
    intro i v hv
    have hbi : blk v = i := hblk_eq i v hv
    dsimp only [n]
    have hcast : ∀ (j : Fin a) (hj : v ∈ B j), j = i →
        m j / (B j).card + (if (idxIn j ⟨v, hj⟩).1 < m j % (B j).card then 1 else 0) =
        m i / (B i).card + (if (idxIn i ⟨v, hv⟩).1 < m i % (B i).card then 1 else 0) := by
      rintro j hj rfl; rfl
    exact hcast (blk v) (hblk_mem v) hbi
  have hn_block_sum : ∀ i : Fin a, ∑ v ∈ B i, n v = m i := fun i ↦ by
    have hk_pos : 0 < (B i).card := (hB.1 i).card_pos
    have hrew : ∑ v ∈ B i, n v =
        ∑ t : Fin (B i).card, (m i / (B i).card + if t.1 < m i % (B i).card then 1 else 0) := by
      rw [← Finset.sum_attach (B i) n]
      exact Finset.sum_equiv (idxIn i) (by simp) fun v _ ↦ hn_eq i v.1 v.2
    rw [hrew, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, Finset.sum_boole, Nat.cast_id]
    have hfilt : (Finset.univ.filter (fun t : Fin (B i).card ↦ t.1 < m i % (B i).card)).card =
        m i % (B i).card := by
      have hrem_lt : m i % (B i).card < (B i).card := Nat.mod_lt _ hk_pos
      let emb : Fin (m i % (B i).card) ↪ Fin (B i).card :=
        ⟨fun t ↦ ⟨t.1, lt_trans t.isLt hrem_lt⟩, fun _ _ h ↦ Fin.ext (by simpa using h)⟩
      have hset : Finset.univ.filter (fun t : Fin (B i).card ↦ t.1 < m i % (B i).card) =
          Finset.univ.map emb := by
        ext ⟨x, hx⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
        exact ⟨fun h ↦ ⟨⟨x, h⟩, rfl⟩, fun ⟨t, ht⟩ ↦ by
          have hval : t.1 = x := congrArg Fin.val ht
          exact hval ▸ t.isLt⟩
      rw [hset, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    rw [hfilt, Nat.div_add_mod]
  refine ⟨n, ?_, ?_, ?_⟩
  · rw [← hB.biUnion_eq_univ, Finset.sum_biUnion (fun i _ j _ hij ↦ hB.2.1 i j hij)]
    simp_rw [hn_block_sum, hsum_m]
  · intro i u hu v hv
    rw [hn_eq i u hu, hn_eq i v hv]; split_ifs <;> omega
  · intro v
    let i := blk v
    have hvi : v ∈ B i := hblk_mem v
    have hk_ge1 : (1 : ℝ) ≤ ((B i).card : ℝ) := by exact_mod_cast (hB.1 i).card_pos
    have hk_pos : (0 : ℝ) < ((B i).card : ℝ) := by linarith
    have hm_gt : W i * (N : ℝ) - 1 < (m i : ℝ) := by
      have h2 : (⌊W i * (N : ℝ)⌋₊ : ℝ) ≤ (m i : ℝ) := by exact_mod_cast hm_base i
      linarith [Nat.lt_floor_add_one (W i * (N : ℝ))]
    have hdiv_le : (m i : ℝ) / ((B i).card : ℝ) - 1 < (n v : ℝ) := by
      have hdm : (m i : ℝ) = ((B i).card : ℝ) * ((m i / (B i).card : ℕ) : ℝ) +
          ((m i % (B i).card : ℕ) : ℝ) := by
        exact_mod_cast (Nat.div_add_mod (m i) (B i).card).symm
      have hqR : ((m i / (B i).card : ℕ) : ℝ) ≤ (n v : ℝ) := by
        exact_mod_cast (show m i / (B i).card ≤ n v by rw [hn_eq i v hvi]; omega)
      have hmodR : ((m i % (B i).card : ℕ) : ℝ) < ((B i).card : ℝ) := by
        exact_mod_cast Nat.mod_lt (m i) (hB.1 i).card_pos
      rw [div_sub_one hk_pos.ne', div_lt_iff₀ hk_pos]; nlinarith
    have h1 : (W i * (N : ℝ) - 1) / ((B i).card : ℝ) =
        R.vWeight v * (N : ℝ) - 1 / ((B i).card : ℝ) := by
      rw [hW_eq i v hvi]; field_simp [hk_pos.ne']
    have hinv_le : 1 / ((B i).card : ℝ) ≤ 1 := (div_le_one hk_pos).mpr hk_ge1
    linarith [div_lt_div_of_pos_right hm_gt hk_pos]

/-- **Structural partitioned blowup theorem** for `Main.lean`: given a $\mathcal{K}_t$-free
weighted graph $R$ on $\mathrm{Fin}\,b$ with positive vertex weights, edge weights in $\{1/2, 1\}$
(`SatisfiesA1`), and a block partition $B : \mathrm{Fin}\,a \to \mathrm{Finset}\,(\mathrm{Fin}\,b)$
(`HasBlockPartition`), for $0 < \varepsilon < 1/(4\sqrt{2})$, $h \ge 16$, and $\eta$, for all
sufficiently large $N$ whenever every $K_t$-free $N$-vertex graph $G'$ with
$\alpha(G') \le e^{-\varepsilon\sqrt{h}/4} N$ satisfies $d_{K_s}(G') \le d_{K_s}(R) + \eta$,
there exists a $K_t$-free graph $G$ on $\mathrm{Fin}\,N$ and a partition $V : \mathrm{Fin}\,b \to
\mathrm{Finset}\,(\mathrm{Fin}\,N)$ equipartitioned within each block $B_i$, achieving
$\alpha(G) \le e^{-\varepsilon\sqrt{h}/4} N$, exact density $1$ on weight-$1$ pairs, small
self-density, and simultaneously near-$d_{K_s}(R)$ clique density and near-$1/2$ bipartite edge
densities on all weight-$1/2$ pairs. -/
theorem exists_partitioned_graph_of_weightedGraph {a b s t h : ℕ} (ht : 3 ≤ t)
    (R : WeightedGraph (Fin b)) (hpos : ∀ v : Fin b, 0 < R.vWeight v)
    (hR : R.IsWeightedCliqueFree t) (hA1 : R.SatisfiesA1)
    {B : Fin a → Finset (Fin b)} (hB : R.HasBlockPartition a B)
    {ε η : ℝ} (hε0 : 0 < ε) (hε : ε < 1 / (4 * Real.sqrt 2)) (hh : 16 ≤ h) :
    ∀ᶠ N : ℕ in atTop,
      (∀ (G' : SimpleGraph (Fin N)) [DecidableRel G'.Adj],
        G'.CliqueFree t →
        (G'.indepNum : ℝ) ≤ Real.exp (-ε * Real.sqrt (h : ℝ) / 4) * (N : ℝ) →
        graphCliqueDensity G' s ≤ R.cliqueDensity s + η) →
      ∃ (G : SimpleGraph (Fin N)) (_ : DecidableRel G.Adj)
        (V : Fin b → Finset (Fin N)),
        G.CliqueFree t ∧
        (∀ u v, u ≠ v → Disjoint (V u) (V v)) ∧
        Finset.univ.biUnion V = Finset.univ ∧
        (∀ u, (V u).Nonempty) ∧
        (∀ i : Fin a, ∀ u ∈ B i, ∀ v ∈ B i, (V u).card ≤ (V v).card + 1) ∧
        (G.indepNum : ℝ) ≤ Real.exp (-ε * Real.sqrt (h : ℝ) / 4) * (N : ℝ) ∧
        (∀ u v, R.eWeight u v = 1 → (G.edgeDensity (V u) (V v) : ℝ) = 1) ∧
        (∀ u, (G.edgeDensity (V u) (V u) : ℝ) ≤ Real.exp (-ε * Real.sqrt (h : ℝ) / 4)) ∧
        (∀ u v, R.eWeight u v = 1 / 2 →
          (G.edgeDensity (V u) (V v) : ℝ) ≤
            1 / 2 + 2 * Real.exp (-ε * Real.sqrt (h : ℝ) / 4)) ∧
        R.cliqueDensity s -
            (2 * Real.sqrt 2 * (s : ℝ) ^ 2 * ε +
              (b : ℝ) ^ 2 * (2 * Real.exp (-ε * Real.sqrt (h : ℝ) / 4) + Real.sqrt 2 * ε)) ≤
          graphCliqueDensity G s ∧
        (∀ u v, R.eWeight u v = 1 / 2 →
          1 / 2 -
              (η + 2 * Real.sqrt 2 * (s : ℝ) ^ 2 * ε +
                (b : ℝ) ^ 2 * (2 * Real.exp (-ε * Real.sqrt (h : ℝ) / 4) + Real.sqrt 2 * ε)) ≤
            (G.edgeDensity (V u) (V v) : ℝ)) := by
  classical
  have hε_lt1 : ε < 1 := lt_of_lt_of_le hε ((div_le_one (by positivity)).mpr <| by
    have := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num : (1 : ℝ) ^ 2 ≤ 2)
    linarith)
  have hvals : ∀ u v, R.eWeight u v = 0 ∨ R.eWeight u v = 1 / 2 ∨ R.eWeight u v = 1 := fun u v ↦ by
    by_cases huv : u = v
    · subst huv; exact Or.inl (R.eWeight_self u)
    · exact Or.inr (hA1 u v huv)
  have hb_pos : 0 < b := by simpa using Fintype.card_pos_iff.mpr R.nonempty_of_weightedGraph
  obtain ⟨N₀, hBE⟩ := eventually_atTop.mp (exists_bollobasErdosPart_indepNum_le hh hε0 hε_lt1)
  let wmin : ℝ := Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hb_pos⟩⟩) R.vWeight
  have hwmin_pos : 0 < wmin := (Finset.lt_inf'_iff _).mpr fun v _ ↦ hpos v
  have hwmin_le : ∀ v : Fin b, wmin ≤ R.vWeight v := fun v ↦
    Finset.inf'_le R.vWeight (Finset.mem_univ v)
  filter_upwards [Filter.eventually_ge_atTop
    (max 1 (max (Nat.ceil (((max 1 N₀ : ℕ) + 2 : ℝ) / wmin)) (Nat.ceil (2 / (ε * wmin)))))]
    with N hN hUB
  have hN_pos : 0 < N := lt_of_lt_of_le Nat.zero_lt_one ((le_max_left _ _).trans hN)
  have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  obtain ⟨n, hsum_n, hn_equip, hn_lb⟩ := exists_block_equipartition_sizes (N := N) R hB
  have hn_ge_max : ∀ v : Fin b, max 1 N₀ ≤ n v := fun v ↦ by
    have h1 : (((max 1 N₀ : ℕ) + 2 : ℝ) / wmin) ≤ (N : ℝ) := (Nat.le_ceil _).trans <| by
      exact_mod_cast (le_max_left _ _).trans ((le_max_right 1 _).trans hN)
    have h2 : ((max 1 N₀ : ℕ) : ℝ) + 2 ≤ R.vWeight v * (N : ℝ) := by
      have := (div_le_iff₀ hwmin_pos).mp h1; nlinarith [hwmin_le v]
    have hlt : ((max 1 N₀ : ℕ) : ℝ) < (n v : ℝ) := by linarith [hn_lb v]
    exact le_of_lt (by exact_mod_cast hlt)
  have hn_ratio : ∀ v : Fin b, (1 - ε) * R.vWeight v ≤ (n v : ℝ) / (N : ℝ) := fun v ↦ by
    have h1 : 2 / (ε * wmin) ≤ (N : ℝ) := (Nat.le_ceil _).trans <| by
      exact_mod_cast (le_max_right _ _).trans ((le_max_right 1 _).trans hN)
    have h2 : 2 ≤ ε * R.vWeight v * (N : ℝ) := by
      have := (div_le_iff₀ (mul_pos hε0 hwmin_pos)).mp h1; nlinarith [hwmin_le v]
    rw [le_div_iff₀ hN_real]; linarith [hn_lb v]
  obtain ⟨part, hpart_card⟩ := exists_part_of_sum_eq n hsum_n
  let c : ℝ := Real.exp (-ε * Real.sqrt (h : ℝ) / 4)
  have hc_nn : 0 ≤ c := Real.exp_nonneg _
  let μ : ℝ := ε / Real.sqrt (h : ℝ)
  obtain ⟨X, hX⟩ := exists_sphere_embedding_of_ge part (μ := μ) (c := c)
    (fun k hk ↦ by rcases hBE k hk with ⟨Xk, _, hXk⟩; exact ⟨Xk, hXk⟩)
    (fun v ↦ hpart_card v ▸ (le_max_right 1 N₀).trans (hn_ge_max v))
  have hpart_ne : ∀ v : Fin b, (partSet part v).Nonempty := fun v ↦
    Finset.card_pos.mp (hpart_card v ▸
      lt_of_lt_of_le Nat.zero_lt_one ((le_max_left 1 N₀).trans (hn_ge_max v)))
  let P := Measure.pi (fun _ : OrdPair b ↦ haarSO h)
  let halfOrd : Finset (OrdPair b) := Finset.univ.filter (fun p ↦ R.eWeight p.1.1 p.1.2 = 1 / 2)
  let D : (OrdPair b → SOH h) → ℝ :=
    fun ρ ↦ (R.cliqueDensity s + η) - graphCliqueDensity (blowupGraph R part X μ ρ) s
  let Z : OrdPair b → (OrdPair b → SOH h) → ℝ := fun p ρ ↦ (1 / 2 + 2 * c) -
    ((blowupGraph R part X μ ρ).edgeDensity (partSet part p.1.1) (partSet part p.1.2) : ℝ)
  let S : (OrdPair b → SOH h) → ℝ := fun ρ ↦ D ρ + ∑ p ∈ halfOrd, Z p ρ
  have hD_int : Integrable D P :=
    (integrable_const _).sub (integrable_blowupGraph_cliqueDensity R part X μ)
  have hZ_int : ∀ p ∈ halfOrd, Integrable (Z p) P := fun p _ ↦
    (integrable_const _).sub
      (integrable_blowupGraph_edgeDensity R part X μ (partSet part p.1.1) (partSet part p.1.2))
  have hD_exp : ∫ ρ, D ρ ∂P ≤ η + 2 * Real.sqrt 2 * (s : ℝ) ^ 2 * ε := by
    rw [integral_sub (integrable_const _) (integrable_blowupGraph_cliqueDensity R part X μ),
      integral_const, probReal_univ, one_smul]
    have hcl := integral_blowupGraph_cliqueDensity_ge (s := s) hh hε0 hε hN_pos
      R hvals part X (fun v ↦ hpart_card v ▸ hn_ratio v)
    have hle1 := R.cliqueDensity_le_one s
    have hnn : 0 ≤ 2 * Real.sqrt 2 * (s : ℝ) ^ 2 * ε := by positivity
    nlinarith
  have hZ_exp : ∀ p ∈ halfOrd, ∫ ρ, Z p ρ ∂P ≤ 2 * c + Real.sqrt 2 * ε := fun p hp ↦ by
    rw [integral_sub (integrable_const _)
        (integrable_blowupGraph_edgeDensity R part X μ (partSet part p.1.1) (partSet part p.1.2)),
      integral_const, probReal_univ, one_smul]
    linarith [integral_blowupGraph_edgeDensity_ge hh hε0 R part X p.2
      (Finset.mem_filter.mp hp).2 (hpart_ne p.1.1) (hpart_ne p.1.2)]
  have hcard_half : (halfOrd.card : ℝ) ≤ (b : ℝ) ^ 2 := by
    have hle : halfOrd.card ≤ b * b := by
      simpa [Fintype.card_prod, Fintype.card_fin] using (Finset.card_le_univ halfOrd).trans
        (Fintype.card_le_of_injective Subtype.val Subtype.val_injective)
    have hleR : (halfOrd.card : ℝ) ≤ ((b * b : ℕ) : ℝ) := by exact_mod_cast hle
    simpa [sq] using hleR
  have hS_exp : ∫ ρ, S ρ ∂P ≤
      η + 2 * Real.sqrt 2 * (s : ℝ) ^ 2 * ε + (b : ℝ) ^ 2 * (2 * c + Real.sqrt 2 * ε) := by
    rw [integral_add hD_int (integrable_finsetSum halfOrd hZ_int),
      integral_finsetSum halfOrd hZ_int]
    have hsumZ : ∑ p ∈ halfOrd, ∫ ρ, Z p ρ ∂P ≤ (b : ℝ) ^ 2 * (2 * c + Real.sqrt 2 * ε) :=
      calc ∑ p ∈ halfOrd, ∫ ρ, Z p ρ ∂P
          ≤ ∑ _p ∈ halfOrd, (2 * c + Real.sqrt 2 * ε) := Finset.sum_le_sum hZ_exp
        _ = (halfOrd.card : ℝ) * (2 * c + Real.sqrt 2 * ε) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (b : ℝ) ^ 2 * (2 * c + Real.sqrt 2 * ε) :=
            mul_le_mul_of_nonneg_right hcard_half (by positivity)
    linarith
  obtain ⟨ρ, hρ⟩ := exists_le_of_integral_le
    (hD_int.add (integrable_finsetSum halfOrd hZ_int)) hS_exp
  have hS_ρ : S ρ ≤
      η + 2 * Real.sqrt 2 * (s : ℝ) ^ 2 * ε + (b : ℝ) ^ 2 * (2 * c + Real.sqrt 2 * ε) := hρ
  let G := blowupGraph R part X μ ρ
  have hcf : G.CliqueFree t :=
    blowupGraph_cliqueFree ht hR hvals part X (by positivity) (mu_lt_quarter hh hε_lt1) ρ
  have hind : (G.indepNum : ℝ) ≤ c * (N : ℝ) := blowupGraph_indepNum_le R part X μ ρ hX
  have hD_nn : 0 ≤ D ρ := sub_nonneg.mpr (hUB G hcf hind)
  have hZ_nn : ∀ p ∈ halfOrd, 0 ≤ Z p ρ := fun p hp ↦
    sub_nonneg.mpr (blowupGraph_edgeDensity_half_le R part X (by positivity)
      (mu_lt_quarter hh hε_lt1) ρ hc_nn (Finset.mem_filter.mp hp).2
      (hpart_ne p.1.1) (hpart_ne p.1.2) hX)
  refine ⟨G, inferInstance, partSet part, hcf, fun _ _ hij ↦ disjoint_partSet part hij,
    biUnion_partSet part, hpart_ne, fun i u hu v hv ↦ by
      rw [hpart_card u, hpart_card v]; exact hn_equip i u hu v hv,
    hind,
    fun u v h1 ↦ blowupGraph_edgeDensity_one R part X μ ρ h1 (hpart_ne u) (hpart_ne v),
    fun u ↦ blowupGraph_edgeDensity_self_le R part X (mu_lt_quarter hh hε_lt1) ρ hc_nn u (hX u),
    fun u v h12 ↦ blowupGraph_edgeDensity_half_le R part X (by positivity)
      (mu_lt_quarter hh hε_lt1) ρ hc_nn h12 (hpart_ne u) (hpart_ne v) hX,
    ?_, ?_⟩
  · have hD_le : D ρ ≤ S ρ := by dsimp only [S]; linarith [Finset.sum_nonneg hZ_nn]
    have hD_bd : D ρ ≤
        η + 2 * Real.sqrt 2 * (s : ℝ) ^ 2 * ε + (b : ℝ) ^ 2 * (2 * c + Real.sqrt 2 * ε) :=
      hD_le.trans hS_ρ
    dsimp only [D, c] at hD_bd
    change _ ≤ graphCliqueDensity (blowupGraph R part X μ ρ) s
    linarith
  · intro u v h12
    have huv : u ≠ v := by rintro rfl; rw [R.eWeight_self] at h12; norm_num at h12
    have hlt_case : ∀ {x y : Fin b} (hxy : x < y), R.eWeight x y = 1 / 2 →
        1 / 2 - (η + 2 * Real.sqrt 2 * (s : ℝ) ^ 2 * ε +
            (b : ℝ) ^ 2 * (2 * c + Real.sqrt 2 * ε)) ≤
          (G.edgeDensity (partSet part x) (partSet part y) : ℝ) := fun {x y} hxy hxy12 ↦ by
      let p : OrdPair b := ⟨(x, y), hxy⟩
      have hZp_le : Z p ρ ≤ S ρ := by
        dsimp only [S]
        linarith [Finset.single_le_sum hZ_nn (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hxy12⟩)]
      have hZp_bd : Z p ρ ≤
          η + 2 * Real.sqrt 2 * (s : ℝ) ^ 2 * ε + (b : ℝ) ^ 2 * (2 * c + Real.sqrt 2 * ε) :=
        hZp_le.trans hS_ρ
      dsimp only [Z, p] at hZp_bd
      change _ ≤ ((blowupGraph R part X μ ρ).edgeDensity (partSet part x) (partSet part y) : ℝ)
      linarith
    rcases lt_or_gt_of_ne huv with hlt | hgt
    · exact hlt_case hlt h12
    · rw [SimpleGraph.edgeDensity_comm]; exact hlt_case hgt (R.eWeight_symm u v ▸ h12)

end ReductionLB

/-! ### 3. Lower Bound on Generalized Ramsey–Turán Density -/

section DensityLowerBound

/-- Asymptotic lower bound on $\mathrm{RT}(n, K_s, K_t, \delta n) / \binom{n}{s}$: for
$2 \le s < t$ and any $\delta, \varepsilon > 0$, eventually
$\pi_s(\mathcal{K}_t) - \varepsilon \le \mathrm{RT}(n, K_s, K_t, \delta n) / \binom{n}{s}$. -/
theorem eventually_le_ramseyTuranNumberReal_div_choose {s t : ℕ} (hs : 2 ≤ s) (hst : s < t)
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      weightedTuranDensity s t - ε ≤
        (ramseyTuranNumberReal n s t δ : ℝ) / (Nat.choose n s : ℝ) := by
  have ht : 3 ≤ t := by omega
  have hne : ({d : ℝ | ∃ (n : ℕ) (R : WeightedGraph (Fin n)),
      R.IsWeightedCliqueFree t ∧ R.cliqueDensity s = d}).Nonempty := by
    let R₁ := completeBalancedWeightedGraph 1 zero_lt_one
    refine ⟨R₁.cliqueDensity s, 1, R₁, R₁.isWeightedCliqueFree_of_card_add_cliqueNum_lt ?_, rfl⟩
    obtain ⟨C, hC⟩ := (R₁.thresholdGraph (1 / 2)).exists_isNClique_cliqueNum
    have hle := Finset.card_le_univ C
    rw [hC.card_eq, Fintype.card_fin] at hle; rw [Fintype.card_fin]; omega
  have hlt : weightedTuranDensity s t - ε / 2 < weightedTuranDensity s t := by linarith
  rw [weightedTuranDensity_def] at hlt
  obtain ⟨_, ⟨r, R, hRfree, rfl⟩, hd⟩ := exists_lt_of_lt_csSup hne hlt
  rw [← weightedTuranDensity_def] at hd
  let ε' : ℝ := min (ε / (4 * Real.sqrt 2 * (s : ℝ) ^ 2)) (1 / 2)
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hε'_pos : 0 < ε' := lt_min (by positivity) (by norm_num)
  have hε'_bound : 2 * Real.sqrt 2 * (s : ℝ) ^ 2 * ε' ≤ ε / 2 := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * Real.sqrt 2 * (s : ℝ) ^ 2)).mp
      (min_le_left _ _ : ε' ≤ _)
    linarith
  let L : ℝ := 4 * max 0 (Real.log (3 / δ)) / ε' + 1
  have hL_pos : 0 < L := by positivity
  let h : ℕ := max 16 (Nat.ceil L ^ 2 + 1)
  have hsqrt_gt : L < Real.sqrt (h : ℝ) := by
    have h1 : (Nat.ceil L : ℝ) ^ 2 < (h : ℝ) := by
      exact_mod_cast lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right 16 _)
    have hsq : L ^ 2 ≤ (Nat.ceil L : ℝ) ^ 2 := pow_le_pow_left₀ hL_pos.le (Nat.le_ceil L) 2
    rw [Real.lt_sqrt hL_pos.le]; linarith
  have h3exp_lt : 3 * Real.exp (-ε' * Real.sqrt (h : ℝ) / 4) < δ := by
    have hlog_lt : Real.log (3 / δ) < ε' * Real.sqrt (h : ℝ) / 4 := by
      have h2 := (div_lt_iff₀ hε'_pos).mp
        (show 4 * max 0 (Real.log (3 / δ)) / ε' < Real.sqrt (h : ℝ) by linarith)
      linarith [le_max_right (0 : ℝ) (Real.log (3 / δ))]
    have hexp_lt : Real.exp (-ε' * Real.sqrt (h : ℝ) / 4) < δ / 3 := by
      calc Real.exp (-ε' * Real.sqrt (h : ℝ) / 4)
          < Real.exp (-Real.log (3 / δ)) := Real.exp_lt_exp.mpr (by linarith)
        _ = (Real.exp (Real.log (3 / δ)))⁻¹ := Real.exp_neg _
        _ = δ / 3 := by rw [Real.exp_log (by positivity), inv_div]
    linarith
  filter_upwards [exists_graph_of_weightedGraph_lb (s := s) ht R hRfree hε'_pos (le_max_left _ _),
    Filter.eventually_ge_atTop (max s 1)] with n hn hnge
  rcases hn with ⟨G, inst, hcf, hind, hdens⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one ((le_max_right s 1).trans hnge)
  have hind_lt : (G.indepNum : ℝ) < δ * (n : ℝ) :=
    lt_of_le_of_lt hind (mul_lt_mul_of_pos_right h3exp_lt hn_pos)
  have hrt_le : ((G.cliqueFinset s).card : ℝ) ≤ (ramseyTuranNumberReal n s t δ : ℝ) := by
    exact_mod_cast @card_cliqueFinset_le_ramseyTuranNumberReal n s t δ G inst hcf hind_lt
  have hchoose_le : graphCliqueDensity G s ≤
      (ramseyTuranNumberReal n s t δ : ℝ) / (Nat.choose n s : ℝ) := by
    have h1 := graphCliqueDensity_le_chooseCliqueDensity G
      (by simpa using (le_max_left s 1).trans hnge)
    rw [chooseCliqueDensity_def, Fintype.card_fin] at h1
    exact h1.trans (div_le_div_of_nonneg_right hrt_le (Nat.cast_nonneg _))
  have hdens_ge : weightedTuranDensity s t - ε ≤
      (1 - 2 * Real.sqrt 2 * (s : ℝ) ^ 2 * ε') * R.cliqueDensity s := by
    have hmul : 2 * Real.sqrt 2 * (s : ℝ) ^ 2 * ε' * R.cliqueDensity s ≤ ε / 2 :=
      (mul_le_mul hε'_bound (R.cliqueDensity_le_one s) (R.cliqueDensity_nonneg s)
        (by positivity)).trans_eq (mul_one _)
    linarith
  exact (hdens_ge.trans hdens).trans hchoose_le

/-- Weighted-to-Ramsey–Turán density lower bound: for all $2 \le s < t$,
$\pi_s(\mathcal{K}_t) \le \varrho_s(K_t)$. -/
theorem weightedTuranDensity_le_ramseyTuranDensity {s t : ℕ} (hs : 2 ≤ s) (hst : s < t) :
    weightedTuranDensity s t ≤ ramseyTuranDensity s t := by
  rw [ramseyTuranDensity_def]
  refine le_csInf ⟨ramseyTuranLimsup s t 1, 1, zero_lt_one, rfl⟩ ?_
  rintro _ ⟨δ, hδ, rfl⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hev := eventually_le_ramseyTuranNumberReal_div_choose hs hst hδ hε
  have hbdd : IsBoundedUnder (· ≤ ·) atTop
      (fun n : ℕ ↦ (ramseyTuranNumberReal n s t δ : ℝ) / (Nat.choose n s : ℝ)) :=
    ⟨1, eventually_map.mpr (Eventually.of_forall fun n ↦
      div_le_one_of_le₀ (by exact_mod_cast ramseyTuranNumberReal_le_choose n s t δ)
        (Nat.cast_nonneg _))⟩
  have hsup : weightedTuranDensity s t - ε ≤ ramseyTuranLimsup s t δ :=
    le_limsup_of_le hbdd fun _ hb ↦ by
      rcases (hev.and hb).exists with ⟨_, h1, h2⟩; exact h1.trans h2
  linarith

end DensityLowerBound

end RamseyTuran

end Papers.arxiv_2403_12919
