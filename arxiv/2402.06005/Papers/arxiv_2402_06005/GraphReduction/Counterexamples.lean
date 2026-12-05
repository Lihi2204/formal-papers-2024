module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Cebra, Alexander Strang, "The
   Almost Sure Evolution of Hierarchy Among Similar Competitors", arXiv:2402.06005 (v1),
   https://arxiv.org/abs/2402.06005. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_06005.GraphReduction.TriangleReduction

import Mathlib.Data.Fin.VecNotation
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Erratum Counterexamples for Graph Reduction & Triangle Criteria (`arXiv:2402.06005v1`)

Explicit counterexamples documenting the exact missing hypotheses in the Supplementary Analysis of
`arXiv:2402.06005v1` (`main.tex:973-1028`):

- `isStrictTransitiveNetwork_top_finFour_tie_counterexample`: strict transitivity on all triangles
  does not imply strict transitivity on `K_4` when ties exist.
- `supp_lemma2_counterexample`, `supp_lemma2_counterexample_strict`: three-interval Rock–Paper–
  Scissors model showing `Pr{K_4 transitive} = 5/9 < 7/9 = Pr{△ transitive}` even with zero-measure
  ties.
- `supp_corollary2_1_strict_counterexample`: `Pr{△ strictly transitive} → 1` does not imply
  `Pr{K_4 strictly transitive} → 1` without vanishing tie probabilities.
- `supp_lemma3_tie_counterexample`, `supp_corollary3_1_counterexample_finThree_ties`,
  `supp_corollary3_1_counterexample_finFour_no_ties`: tie and `Fin 4` obstructions to naive
  `Corollary 3.1`.
-/

public section

namespace Papers.arxiv_2402_06005

open Filter MeasureTheory SimpleGraph Topology
open scoped BigOperators ENNReal

section FourCycleTieCounterexamples

private theorem isAcyclic_of_strictMono' {V : Type*} {D : Digraph V} (r : V → ℝ)
    (hr : ∀ ⦃u v : V⦄, D.Adj u v → r u < r v) : D.IsAcyclic := by
  rw [Digraph.isAcyclic_iff]
  have htr : ∀ ⦃u v : V⦄, Relation.TransGen D.Adj u v → r u < r v := fun u v h ↦ by
    induction h with
    | single hadj => exact hr hadj
    | tail _ hadj ih => exact ih.trans (hr hadj)
  exact fun v hvv ↦ lt_irrefl _ (htr hvv)

private noncomputable def fourCycleScore (a b : ℕ) : ℝ :=
  if a < 4 ∧ b < 4 then
    if (a + 3) % 4 = b then 1 else if (b + 3) % 4 = a then -1 else 0
  else 0

private noncomputable def fourCycleIdx (x : ℝ) : ℕ :=
  if x = 0 then 0 else if x = 1 then 1 else if x = 2 then 2 else if x = 3 then 3 else 4

private noncomputable def fourCycleAdv (x y : ℝ) : ℝ :=
  fourCycleScore (fourCycleIdx x) (fourCycleIdx y)

private theorem fourCycleScore_skew : IsSkewSymmetric fourCycleScore := by
  rw [isSkewSymmetric_iff]; intro a b
  by_cases ha : a < 4 <;> by_cases hb : b < 4
  · interval_cases a <;> interval_cases b <;> norm_num [fourCycleScore]
  · simp [fourCycleScore, ha, hb]
  · simp [fourCycleScore, ha, hb]
  · simp [fourCycleScore, ha, hb]

private theorem fourCycleAdv_skew : IsSkewSymmetric fourCycleAdv := by
  rw [isSkewSymmetric_iff]; exact fun x y ↦ fourCycleScore_skew.neg_swap _ _

private theorem fourCycleAdv_measurable : Measurable (Function.uncurry fourCycleAdv) := by
  have hidx : Measurable fourCycleIdx :=
    Measurable.ite (measurableSet_singleton 0) measurable_const
      (Measurable.ite (measurableSet_singleton 1) measurable_const
        (Measurable.ite (measurableSet_singleton 2) measurable_const
          (Measurable.ite (measurableSet_singleton 3) measurable_const measurable_const)))
  have hs : Measurable (Function.uncurry fourCycleScore) := measurable_of_countable _
  exact show Measurable fun p : ℝ × ℝ ↦ fourCycleAdv p.1 p.2 from
    hs.comp ((hidx.comp measurable_fst).prodMk (hidx.comp measurable_snd))

private theorem fourCycleScore_triangle_strict (a : Fin 3 → ℕ) :
    IsStrictTransitiveNetwork (⊤ : SimpleGraph (Fin 3)) a fourCycleScore := by
  by_cases h4 : ∀ i : Fin 3, a i < 4
  · have hex : ∃ k : ℕ, k < 4 ∧ ∀ i : Fin 3, a i ≠ k := by
      by_contra hnone; push Not at hnone
      have hsub : (Finset.range 4) ⊆ Finset.univ.image a := fun k hk ↦ by
        rcases hnone k (Finset.mem_range.mp hk) with ⟨i, hi⟩
        exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩
      have hle := Finset.card_le_card hsub
      have himg := Finset.card_image_le (f := a) (s := Finset.univ)
      simp only [Finset.card_range, Finset.card_univ, Fintype.card_fin] at hle himg; omega
    rcases hex with ⟨k, hk4, hk⟩; rw [isStrictTransitiveNetwork_iff]
    refine isAcyclic_of_strictMono' (fun i ↦ (((a i + 3 - k) % 4 : ℕ) : ℝ)) fun i j hij ↦ ?_
    rw [competitiveStrictDigraph_adj, top_adj] at hij
    have hpos : (a j + 3) % 4 = a i := by
      have hgt := hij.2; simp only [fourCycleScore] at hgt
      split_ifs at hgt with ha hb <;> first | exact hb | linarith
    exact_mod_cast (by have := h4 i; have := h4 j; have := hk i; have := hk j; omega :
      (a i + 3 - k) % 4 < (a j + 3 - k) % 4)
  · push Not at h4; rcases h4 with ⟨i₀, hi₀⟩
    have hi₀_no : ∀ j : Fin 3,
        ¬ (competitiveStrictDigraph (⊤ : SimpleGraph (Fin 3)) a fourCycleScore).Adj i₀ j ∧
        ¬ (competitiveStrictDigraph (⊤ : SimpleGraph (Fin 3)) a fourCycleScore).Adj j i₀ := by
      intro j; rw [competitiveStrictDigraph_adj, competitiveStrictDigraph_adj]
      have h0 : fourCycleScore (a j) (a i₀) = 0 ∧ fourCycleScore (a i₀) (a j) = 0 := by
        simp [fourCycleScore, show ¬ a i₀ < 4 by omega]
      exact ⟨fun h ↦ by linarith [h.2, h0.1], fun h ↦ by linarith [h.2, h0.2]⟩
    rw [isStrictTransitiveNetwork_iff, Digraph.isAcyclic_iff]; intro v hvv
    rcases Relation.TransGen.head'_iff.mp hvv with ⟨w, hvw, hwv⟩
    rcases Relation.reflTransGen_iff_eq_or_transGen.mp hwv with rfl | hwv_tr
    · rw [competitiveStrictDigraph_adj, top_adj] at hvw; exact hvw.1 rfl
    rcases Relation.TransGen.head'_iff.mp hwv_tr with ⟨u, hwu, _⟩
    have h1 : v.1 ≠ i₀.1 := Fin.val_ne_of_ne fun h ↦ (hi₀_no w).1 (h ▸ hvw)
    have h2 : w.1 ≠ i₀.1 := Fin.val_ne_of_ne fun h ↦ (hi₀_no u).1 (h ▸ hwu)
    have h3 : u.1 ≠ i₀.1 := Fin.val_ne_of_ne fun h ↦ (hi₀_no w).2 (h ▸ hwu)
    rw [competitiveStrictDigraph_adj, top_adj] at hvw hwu
    have h4' : v.1 ≠ w.1 := Fin.val_ne_of_ne hvw.1
    have h5' : w.1 ≠ u.1 := Fin.val_ne_of_ne hwu.1
    have huv : u = v := Fin.ext (by omega)
    subst huv; linarith [hvw.2, hwu.2, fourCycleScore_skew.neg_swap (a w) (a u)]

private theorem fourCycleAdv_triangle_strict (Y : Fin 3 → ℝ) :
    IsStrictTransitiveNetwork (⊤ : SimpleGraph (Fin 3)) Y fourCycleAdv := by
  rw [isStrictTransitiveNetwork_iff]
  refine Digraph.Hom.isAcyclic_of_codomain ⟨id, fun huv ↦ ?_⟩
    ((isStrictTransitiveNetwork_iff _ _ _).mp
      (fourCycleScore_triangle_strict (fun i ↦ fourCycleIdx (Y i))))
  rw [competitiveStrictDigraph_adj] at huv ⊢; exact huv

private theorem fourCycleScore_not_finFour :
    ¬ IsStrictTransitiveNetwork (⊤ : SimpleGraph (Fin 4))
        (fun i : Fin 4 ↦ i.1) fourCycleScore := by
  intro hacyc; rw [isStrictTransitiveNetwork_iff] at hacyc
  have hadj : ∀ i j : Fin 4, i ≠ j → (j.1 + 3) % 4 = i.1 →
      (competitiveStrictDigraph (⊤ : SimpleGraph (Fin 4))
        (fun k : Fin 4 ↦ k.1) fourCycleScore).Adj i j := fun i j hij hmod ↦ by
    rw [competitiveStrictDigraph_adj, top_adj]
    exact ⟨hij, by simp [fourCycleScore, i.2, j.2, hmod]⟩
  exact hacyc 0 ((((Relation.TransGen.single (hadj 0 1 (by decide) rfl)).tail
    (hadj 1 2 (by decide) rfl)).tail (hadj 2 3 (by decide) rfl)).tail
    (hadj 3 0 (by decide) rfl))

/-- Counterexample showing that for `IsStrictTransitiveNetwork` on `Fin 4` with ties allowed,
every triangle can be strictly transitive while `⊤` contains a strict 4-cycle. -/
theorem isStrictTransitiveNetwork_top_finFour_tie_counterexample :
    ∃ f : Fin 4 → Fin 4 → ℝ, IsSkewSymmetric f ∧
      (∀ ι : Fin 3 ↪ Fin 4, IsStrictTransitiveNetwork (⊤ : SimpleGraph (Fin 3)) ι f) ∧
      ¬ IsStrictTransitiveNetwork (⊤ : SimpleGraph (Fin 4)) id f := by
  let f : Fin 4 → Fin 4 → ℝ := fun a b ↦ fourCycleScore a.1 b.1
  refine ⟨f, ?_, fun ι ↦ ?_, fun hacyc ↦ fourCycleScore_not_finFour ?_⟩
  · rw [isSkewSymmetric_iff]; exact fun x y ↦ fourCycleScore_skew.neg_swap y.1 x.1
  · rw [isStrictTransitiveNetwork_iff]
    refine Digraph.Hom.isAcyclic_of_codomain ⟨id, fun huv ↦ ?_⟩
      ((isStrictTransitiveNetwork_iff _ _ _).mp
        (fourCycleScore_triangle_strict (fun i ↦ (ι i).1)))
    rw [competitiveStrictDigraph_adj] at huv ⊢; exact huv
  · rw [isStrictTransitiveNetwork_iff] at hacyc ⊢
    refine Digraph.Hom.isAcyclic_of_codomain ⟨id, fun huv ↦ ?_⟩ hacyc
    rw [competitiveStrictDigraph_adj] at huv ⊢; exact huv

/-- Counterexample showing that without vanishing ties, `Pr{△ strictly transitive} → 1` does not
imply `Pr{K_4 strictly transitive} → 1`. -/
theorem supp_corollary2_1_strict_counterexample :
    ∃ (π : ℝ → Measure ℝ) (f : ℝ → ℝ → ℝ),
      (∀ κ, 0 < κ → IsProbabilityMeasure (π κ)) ∧ IsSkewSymmetric f ∧
      Measurable (Function.uncurry f) ∧
      Tendsto (fun κ ↦ (Measure.pi (fun _ : Fin 3 ↦ π κ)
        {Y | IsStrictTransitiveNetwork (⊤ : SimpleGraph (Fin 3)) Y f}).toReal)
        (𝓝[>] 0) (𝓝 1) ∧
      ¬ Tendsto (fun κ ↦ (Measure.pi (fun _ : Fin 4 ↦ π κ)
        {X | IsStrictTransitiveNetwork (⊤ : SimpleGraph (Fin 4)) X f}).toReal)
        (𝓝[>] 0) (𝓝 1) := by
  let μ : Measure ℝ := (1 / 4 : ℝ≥0∞) •
    (Measure.dirac 0 + Measure.dirac 1 + Measure.dirac 2 + Measure.dirac 3)
  have h4 : (1 / 4 : ℝ≥0∞) * 4 = 1 := by
    rw [one_div, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩; simp only [μ, smul_apply, smul_eq_mul, add_apply, measure_univ]
    rw [show (1 + 1 + 1 + 1 : ℝ≥0∞) = 4 by norm_num, h4]
  refine ⟨fun _ ↦ μ, fourCycleAdv, fun _ _ ↦ hprob, fourCycleAdv_skew, fourCycleAdv_measurable,
    ?_, ?_⟩
  · have huniv : {Y : Fin 3 → ℝ | IsStrictTransitiveNetwork (⊤ : SimpleGraph (Fin 3)) Y
        fourCycleAdv} = Set.univ := Set.eq_univ_iff_forall.mpr fourCycleAdv_triangle_strict
    rw [huniv]; simp [measure_univ]
  · intro hlim
    let X₀ : Fin 4 → ℝ := fun i ↦ (i : ℝ)
    let S : Set (Fin 4 → ℝ) := {X | IsStrictTransitiveNetwork (⊤ : SimpleGraph (Fin 4)) X
      fourCycleAdv}
    have hμX₀ : (Measure.pi fun _ : Fin 4 ↦ μ) {X₀} = (1 / 4 : ℝ≥0∞) ^ 4 := by
      rw [Measure.pi_singleton]
      have hpt : ∀ i : Fin 4, μ {X₀ i} = 1 / 4 := fun i ↦ by
        fin_cases i <;>
          simp [μ, X₀, Measure.dirac_apply' _ (measurableSet_singleton _)]
      simp only [hpt, Fin.prod_univ_four]; ring
    have hnot : X₀ ∉ S := fun hacyc ↦ fourCycleScore_not_finFour (by
      simp only [S, Set.mem_ofPred_eq, isStrictTransitiveNetwork_iff] at hacyc ⊢
      refine Digraph.Hom.isAcyclic_of_codomain ⟨id, fun huv ↦ ?_⟩ hacyc
      rw [competitiveStrictDigraph_adj, top_adj] at huv ⊢
      have hidx : ∀ k : Fin 4, fourCycleIdx (X₀ k) = k.1 := fun k ↦ by
        fin_cases k <;> norm_num [X₀, fourCycleIdx]
      exact ⟨huv.1, by simpa [fourCycleAdv, hidx] using huv.2⟩)
    have hle : ((Measure.pi fun _ : Fin 4 ↦ μ) S).toReal ≤ (255 / 256 : ℝ) := by
      have hm := measurableSet_isStrictTransitiveNetwork (⊤ : SimpleGraph (Fin 4))
        fourCycleAdv_measurable
      have hcompl : ((1 / 4 : ℝ≥0∞) ^ 4) ≤ (Measure.pi fun _ : Fin 4 ↦ μ) Sᶜ :=
        hμX₀ ▸ measure_mono (Set.singleton_subset_iff.mpr hnot)
      have hreal := ENNReal.toReal_mono (measure_ne_top _ _) hcompl
      rw [measure_compl hm (measure_ne_top _ _), measure_univ,
        ENNReal.toReal_sub_of_le prob_le_one (by simp), ENNReal.toReal_one, ENNReal.toReal_pow]
        at hreal
      change _ ≤ 1 - ((Measure.pi fun _ : Fin 4 ↦ μ) S).toReal at hreal
      norm_num at hreal; linarith
    have heq := tendsto_nhds_unique hlim
      (tendsto_const_nhds (x := ((Measure.pi fun _ : Fin 4 ↦ μ) S).toReal))
    simp only [S] at hle heq; linarith

end FourCycleTieCounterexamples

section RpsCounterexamples

private theorem ennreal_mul_third_pow (a b c n : ℕ) (hc : 0 < c) (heq : a * c = b * 3 ^ n) :
    (a : ℝ≥0∞) * (1 / 3 : ℝ≥0∞) ^ n = (b : ℝ≥0∞) / (c : ℝ≥0∞) := by
  have h13 : (1 / 3 : ℝ≥0∞) = ENNReal.ofReal (1 / 3) := by
    rw [one_div, ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat,
      one_div]
  rw [← ENNReal.ofReal_natCast a, ← ENNReal.ofReal_natCast b, ← ENNReal.ofReal_natCast c, h13,
    ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_div_of_pos (by exact_mod_cast hc)]
  congr 1
  rw [one_div, inv_pow, ← div_eq_mul_inv,
    div_eq_div_iff (pow_ne_zero _ (by norm_num)) (Nat.cast_ne_zero.mpr hc.ne')]
  exact_mod_cast heq

private def rpsInterval (k : Fin 3) : Set ℝ := Set.Ico (k : ℝ) ((k : ℝ) + 1)

private noncomputable def rpsMeasure : Measure ℝ :=
  (1 / 3 : ℝ≥0∞) • volume.restrict (Set.Ico 0 3)

private noncomputable def rpsBucket (x : ℝ) : Fin 3 :=
  if x < 1 then 0 else if x < 2 then 1 else 2

private def rpsScore (a b : Fin 3) : ℝ :=
  if a = b then 0 else if b = a + 1 then 1 else -1

private noncomputable def rpsAdvantage (x y : ℝ) : ℝ :=
  if rpsBucket x = rpsBucket y then x - y else rpsScore (rpsBucket x) (rpsBucket y)

private theorem rpsInterval_disjoint {a b : Fin 3} (hab : a ≠ b) :
    Disjoint (rpsInterval a) (rpsInterval b) := by
  rw [Set.disjoint_left]; intro x ha hb
  simp only [rpsInterval, Set.mem_Ico] at ha hb
  have hab_nat : (a : ℕ) + 1 ≤ b ∨ (b : ℕ) + 1 ≤ a := by
    have : a.1 ≠ b.1 := Fin.val_ne_of_ne hab
    omega
  rcases hab_nat with h | h
  · have h' : (a.1 : ℝ) + 1 ≤ (b.1 : ℝ) := by exact_mod_cast h
    linarith
  · have h' : (b.1 : ℝ) + 1 ≤ (a.1 : ℝ) := by exact_mod_cast h
    linarith

private theorem rpsBucket_of_mem {k : Fin 3} {x : ℝ} (hx : x ∈ rpsInterval k) :
    rpsBucket x = k := by
  fin_cases k <;> simp only [rpsInterval, Set.mem_Ico] at hx <;>
    simp only [rpsBucket] <;> split_ifs <;> norm_num at hx ⊢ <;> linarith

private theorem rpsMeasure_isProbabilityMeasure : IsProbabilityMeasure rpsMeasure := by
  refine ⟨?_⟩
  simp only [rpsMeasure, smul_apply, smul_eq_mul, Measure.restrict_apply .univ,
    Set.univ_inter, Real.volume_Ico]
  norm_num
  rw [ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]

private theorem rpsMeasure_nullSingletonClass : NullSingletonClass rpsMeasure :=
  ⟨fun x ↦ by
    simp only [rpsMeasure, smul_apply, smul_eq_mul]
    rw [le_antisymm ((Measure.restrict_apply_le _ _).trans_eq (measure_singleton x)) bot_le,
      mul_zero]⟩

private theorem rpsMeasure_interval {k : Fin 3} : rpsMeasure (rpsInterval k) = 1 / 3 := by
  have hsub : rpsInterval k ∩ Set.Ico 0 3 = rpsInterval k :=
    Set.inter_eq_left.mpr fun x ⟨hx1, hx2⟩ ↦
      ⟨le_trans (by exact_mod_cast Nat.zero_le _) hx1,
       lt_of_lt_of_le hx2 (by exact_mod_cast (by omega : k.1 + 1 ≤ 3))⟩
  have hmeas : MeasurableSet (rpsInterval k) := measurableSet_Ico
  rw [rpsMeasure, smul_apply, smul_eq_mul, Measure.restrict_apply hmeas, hsub, rpsInterval,
    Real.volume_Ico]
  norm_num

private theorem rpsScore_skew (a b : Fin 3) : rpsScore a b = -rpsScore b a := by
  fin_cases a <;> fin_cases b <;> norm_num [rpsScore]

private theorem rpsAdvantage_skew : IsSkewSymmetric rpsAdvantage := by
  rw [isSkewSymmetric_iff]; intro x y
  by_cases h : rpsBucket x = rpsBucket y
  · simp only [rpsAdvantage, h, ↓reduceIte]; ring
  · rw [rpsAdvantage, rpsAdvantage, ite_eq_right_iff.mpr fun hc ↦ absurd hc h,
      ite_eq_right_iff.mpr fun hc ↦ absurd hc (Ne.symm h), rpsScore_skew]

private theorem rpsAdvantage_measurable : Measurable (Function.uncurry rpsAdvantage) := by
  have hbuck : Measurable rpsBucket :=
    Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
      (Measurable.ite (measurableSet_lt measurable_id measurable_const)
        measurable_const measurable_const)
  have hb1 : Measurable fun p : ℝ × ℝ ↦ rpsBucket p.1 :=
    hbuck.comp (measurable_fst : Measurable (Prod.fst : ℝ × ℝ → ℝ))
  have hb2 : Measurable fun p : ℝ × ℝ ↦ rpsBucket p.2 :=
    hbuck.comp (measurable_snd : Measurable (Prod.snd : ℝ × ℝ → ℝ))
  have hsc : Measurable (Function.uncurry rpsScore) := measurable_of_countable _
  exact show Measurable fun p : ℝ × ℝ ↦ rpsAdvantage p.1 p.2 from
    Measurable.ite (measurableSet_diagonal.preimage (hb1.prodMk hb2))
      (measurable_fst.sub measurable_snd) (hsc.comp (hb1.prodMk hb2))

private theorem rpsAdvantage_tie_null :
    (rpsMeasure.prod rpsMeasure) {p : ℝ × ℝ | rpsAdvantage p.1 p.2 = 0} = 0 := by
  have := rpsMeasure_isProbabilityMeasure; have := rpsMeasure_nullSingletonClass
  refine measure_mono_null (t := Set.diagonal ℝ) (fun ⟨x, y⟩ hp ↦ ?_) ?_
  · simp only [Set.mem_ofPred_eq, rpsAdvantage] at hp
    split_ifs at hp with h
    · exact sub_eq_zero.mp hp
    · exact absurd hp (by
        have hr : ∀ a b : Fin 3, a ≠ b → rpsScore a b ≠ 0 := fun a b hab ↦ by
          fin_cases a <;> fin_cases b <;> simp [rpsScore] at hab ⊢
        exact hr _ _ h)
  · rw [Measure.prod_apply measurableSet_diagonal]
    have hslice : ∀ x : ℝ, rpsMeasure (Prod.mk x ⁻¹' Set.diagonal ℝ) = 0 := fun x ↦ by
      rw [show Prod.mk x ⁻¹' Set.diagonal ℝ = {x} from by ext y; simp [eq_comm]]
      exact measure_singleton x
    simp [hslice]

private theorem rpsInterval_measure_counts (n : ℕ) (S : Set (Fin n → ℝ))
    (hS_surj : ∀ (c : Fin n → Fin 3) (X : Fin n → ℝ),
      X ∈ Set.univ.pi (fun i ↦ rpsInterval (c i)) → (∀ i j, i ≠ j → X i ≠ X j) →
      (X ∈ S ↔ ¬ Function.Surjective c)) :
    (Measure.pi fun _ : Fin n ↦ rpsMeasure) S =
      ((Finset.univ.filter fun c : Fin n → Fin 3 ↦ ¬ Function.Surjective c).card : ℝ≥0∞) *
        (1 / 3 : ℝ≥0∞) ^ n := by
  have := rpsMeasure_isProbabilityMeasure; have := rpsMeasure_nullSingletonClass
  let good : Set (Fin n → ℝ) :=
    {X | (∀ i, X i ∈ Set.Ico (0 : ℝ) 3) ∧ (∀ i j, i ≠ j → X i ≠ X j)}
  have hbase_compl : rpsMeasure (Set.Ico (0 : ℝ) 3)ᶜ = 0 := by
    simp only [rpsMeasure, smul_apply, smul_eq_mul,
      Measure.restrict_apply measurableSet_Ico.compl, Set.compl_inter_self, measure_empty,
      mul_zero]
  have hgood_null : (Measure.pi fun _ : Fin n ↦ rpsMeasure) goodᶜ = 0 := by
    let U₁ : Set (Fin n → ℝ) := ⋃ i : Fin n, Function.eval i ⁻¹' (Set.Ico (0 : ℝ) 3)ᶜ
    let U₂ : Set (Fin n → ℝ) :=
      ⋃ i : Fin n, ⋃ j : Fin n, if i = j then ∅ else {X : Fin n → ℝ | X i = X j}
    have hU₁ : (Measure.pi fun _ : Fin n ↦ rpsMeasure) U₁ = 0 :=
      measure_iUnion_null fun i : Fin n ↦ (measurePreserving_eval _ i).preimage_null hbase_compl
    have hU₂ : (Measure.pi fun _ : Fin n ↦ rpsMeasure) U₂ = 0 := by
      refine measure_iUnion_null fun i : Fin n ↦ measure_iUnion_null fun j : Fin n ↦ ?_
      by_cases hij : i = j
      · simp [hij]
      · simp only [hij, ↓reduceIte]
        let ι : Fin 2 ↪ Fin n := ⟨![i, j], fun a b hab ↦ by
          fin_cases a <;> fin_cases b <;> simp_all [Ne.symm]⟩
        rw [show {X : Fin n → ℝ | X i = X j} =
            (fun X w ↦ X (ι w)) ⁻¹'
              (MeasurableEquiv.finTwoArrow ⁻¹' Set.diagonal ℝ) from by
          ext X; rfl]
        refine (measurePreserving_pi_comp_embedding rpsMeasure ι).preimage_null ?_
        rw [(measurePreserving_finTwoArrow rpsMeasure).measure_preimage_equiv (Set.diagonal ℝ),
          Measure.prod_apply measurableSet_diagonal]
        have hslice : ∀ x : ℝ, rpsMeasure (Prod.mk x ⁻¹' Set.diagonal ℝ) = 0 := fun x ↦ by
          rw [show Prod.mk x ⁻¹' Set.diagonal ℝ = {x} from by ext y; simp [eq_comm]]
          exact measure_singleton x
        simp [hslice]
    refine measure_mono_null (fun X hX ↦ ?_) (measure_union_null hU₁ hU₂)
    simp only [good, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or, not_forall, not_not] at hX
    rcases hX with ⟨i, hi⟩ | ⟨i, j, hij, heq⟩
    · exact .inl (Set.mem_iUnion.mpr ⟨i, hi⟩)
    · exact .inr (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, by simpa [hij] using heq⟩⟩)
  let F := Finset.univ.filter fun c : Fin n → Fin 3 ↦ ¬ Function.Surjective c
  let box : (Fin n → Fin 3) → Set (Fin n → ℝ) := fun c ↦ Set.univ.pi fun i ↦ rpsInterval (c i)
  have hae : S =ᵐ[Measure.pi fun _ : Fin n ↦ rpsMeasure] ⋃ c ∈ F, box c := by
    refine (ae_iff.mpr hgood_null).mono fun X ⟨hXbase, hXinj⟩ ↦ ⟨fun hXS ↦ ?_, fun hX ↦ ?_⟩
    · let c : Fin n → Fin 3 := fun i ↦ rpsBucket (X i)
      have hXbox : X ∈ box c := fun i _ ↦ by
        obtain ⟨h0, h3⟩ := hXbase i
        simp only [rpsInterval, Set.mem_Ico, c, rpsBucket]
        split_ifs <;> norm_num <;> constructor <;> linarith
      exact Set.mem_iUnion.mpr ⟨c, Set.mem_iUnion.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hS_surj c X hXbox hXinj).mp hXS⟩, hXbox⟩⟩
    · rcases Set.mem_iUnion.mp hX with ⟨c, hX⟩
      rcases Set.mem_iUnion.mp hX with ⟨hcF, hXbox⟩
      exact (hS_surj c X hXbox hXinj).mpr (Finset.mem_filter.mp hcF).2
  have hbox_disj : (F : Set (Fin n → Fin 3)).PairwiseDisjoint box := fun c₁ _ c₂ _ hne ↦ by
    rw [Function.onFun, Set.disjoint_left]; intro X h1 h2; apply hne; ext i; by_contra hci
    have hci' : c₁ i ≠ c₂ i := fun h ↦ hci (congrArg Fin.val h)
    exact (rpsInterval_disjoint hci').le_bot ⟨h1 i (Set.mem_univ i), h2 i (Set.mem_univ i)⟩
  rw [measure_congr hae, measure_biUnion_finset hbox_disj
    fun _ _ ↦ .univ_pi fun _ ↦ measurableSet_Ico]
  have hbox_val : ∀ c, (Measure.pi fun _ : Fin n ↦ rpsMeasure) (box c) = (1 / 3 : ℝ≥0∞) ^ n :=
    fun c ↦ by rw [Measure.pi_pi]; simp [rpsMeasure_interval]
  simp_rw [hbox_val]; rw [Finset.sum_const, nsmul_eq_mul]

private theorem rpsScore_missing_order (k a b : Fin 3) (hak : a ≠ k) (hbk : b ≠ k)
    (hab : a ≠ b) (hge : 0 ≤ rpsScore b a) : a = k + 2 ∧ b = k + 1 := by
  fin_cases k <;> fin_cases a <;> fin_cases b <;> simp_all [rpsScore] <;> norm_num at hge

private theorem rpsInterval_transitive_iff_not_surjective (n : ℕ) (c : Fin n → Fin 3)
    (X : Fin n → ℝ) (hXbox : X ∈ Set.univ.pi fun i ↦ rpsInterval (c i))
    (hXinj : ∀ i j, i ≠ j → X i ≠ X j) :
    (IsTransitiveNetwork (⊤ : SimpleGraph (Fin n)) X rpsAdvantage ↔ ¬ Function.Surjective c) ∧
      (IsStrictTransitiveNetwork (⊤ : SimpleGraph (Fin n)) X rpsAdvantage ↔
        ¬ Function.Surjective c) := by
  have hbuck : ∀ i, rpsBucket (X i) = c i := fun i ↦ rpsBucket_of_mem (hXbox i (Set.mem_univ i))
  have hsurj_not_strict : Function.Surjective c →
      ¬ IsStrictTransitiveNetwork (⊤ : SimpleGraph (Fin n)) X rpsAdvantage := by
    intro hsurj hstr
    obtain ⟨i0, hi0⟩ := hsurj 0; obtain ⟨i1, hi1⟩ := hsurj 1; obtain ⟨i2, hi2⟩ := hsurj 2
    have h01 : i0 ≠ i1 := fun h ↦ by have := hi0.symm.trans ((congrArg c h).trans hi1); simp at this
    have h12 : i1 ≠ i2 := fun h ↦ by have := hi1.symm.trans ((congrArg c h).trans hi2); simp at this
    have h20 : i2 ≠ i0 := fun h ↦ by have := hi2.symm.trans ((congrArg c h).trans hi0); simp at this
    rw [isStrictTransitiveNetwork_iff] at hstr
    exact hstr i1 (((Relation.TransGen.single ((competitiveStrictDigraph_adj _ _ _ _ _).mpr
      ⟨h01.symm, by simp [rpsAdvantage, hbuck, hi0, hi1, rpsScore]⟩)).tail
      ((competitiveStrictDigraph_adj _ _ _ _ _).mpr
      ⟨h20.symm, by simp [rpsAdvantage, hbuck, hi0, hi2, rpsScore]⟩)).tail
      ((competitiveStrictDigraph_adj _ _ _ _ _).mpr
      ⟨h12.symm, by simp [rpsAdvantage, hbuck, hi1, hi2, rpsScore]⟩))
  have hnot_surj_trans : ¬ Function.Surjective c →
      IsTransitiveNetwork (⊤ : SimpleGraph (Fin n)) X rpsAdvantage := by
    intro hnsurj; simp only [Function.Surjective, not_forall, not_exists] at hnsurj
    rcases hnsurj with ⟨k, hk⟩
    let r : Fin n → ℝ := fun i ↦ -10 * ((c i - (k + 1) : Fin 3).val : ℝ) + X i
    rw [isTransitiveNetwork_iff]
    refine isAcyclic_of_strictMono' r fun i j hij ↦ ?_
    rw [competitiveDigraph_adj, top_adj] at hij
    have hge := hij.2; simp only [rpsAdvantage, hbuck] at hge
    by_cases heqc : c i = c j
    · simp only [heqc, ↓reduceIte] at hge
      dsimp [r]; rw [heqc]; linarith [lt_of_le_of_ne (sub_nonneg.mp hge) (hXinj i j hij.1)]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm heqc] at hge
      obtain ⟨hci, hcj⟩ := rpsScore_missing_order k (c i) (c j) (hk i) (hk j) heqc hge
      have hbd : ∀ m : Fin n, 0 ≤ X m ∧ X m < 3 := fun m ↦ by
        have hm := hXbox m (Set.mem_univ m)
        simp only [rpsInterval, Set.mem_Ico] at hm
        exact ⟨le_trans (by exact_mod_cast Nat.zero_le _) hm.1,
          lt_of_lt_of_le hm.2 (by exact_mod_cast (by omega : (c m).1 + 1 ≤ 3))⟩
      dsimp [r]; rw [hci, hcj]
      have h1 : ((k + 2 - (k + 1) : Fin 3).val : ℝ) = 1 := by
        exact_mod_cast (by fin_cases k <;> decide : (k + 2 - (k + 1) : Fin 3).val = 1)
      have h0 : ((k + 1 - (k + 1) : Fin 3).val : ℝ) = 0 := by simp
      rw [h1, h0]; linarith [(hbd i).2, (hbd j).1]
  exact ⟨⟨fun h hsurj ↦ hsurj_not_strict hsurj h.isStrictTransitiveNetwork, hnot_surj_trans⟩,
    ⟨fun h hsurj ↦ hsurj_not_strict hsurj h,
      fun hns ↦ (hnot_surj_trans hns).isStrictTransitiveNetwork⟩⟩

private theorem rpsInterval_probs :
    (Measure.pi fun _ : Fin 4 ↦ rpsMeasure)
        {X | IsTransitiveNetwork (⊤ : SimpleGraph (Fin 4)) X rpsAdvantage} = (5 / 9 : ℝ≥0∞) ∧
      (Measure.pi fun _ : Fin 3 ↦ rpsMeasure)
        {Y | IsTransitiveNetwork (⊤ : SimpleGraph (Fin 3)) Y rpsAdvantage} = (7 / 9 : ℝ≥0∞) ∧
      (Measure.pi fun _ : Fin 4 ↦ rpsMeasure)
        {X | IsStrictTransitiveNetwork (⊤ : SimpleGraph (Fin 4)) X rpsAdvantage} =
        (5 / 9 : ℝ≥0∞) ∧
      (Measure.pi fun _ : Fin 3 ↦ rpsMeasure)
        {Y | IsStrictTransitiveNetwork (⊤ : SimpleGraph (Fin 3)) Y rpsAdvantage} =
        (7 / 9 : ℝ≥0∞) := by
  have hc3 : (Finset.univ.filter fun c : Fin 3 → Fin 3 ↦ ¬ Function.Surjective c).card = 21 := by
    decide
  have hc4 : (Finset.univ.filter fun c : Fin 4 → Fin 3 ↦ ¬ Function.Surjective c).card = 45 := by
    decide
  have h5 := ennreal_mul_third_pow 45 5 9 4 (by norm_num) (by norm_num)
  have h7 := ennreal_mul_third_pow 21 7 9 3 (by norm_num) (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [rpsInterval_measure_counts 4 _
      (fun c X hb hi ↦ (rpsInterval_transitive_iff_not_surjective 4 c X hb hi).1), hc4, h5]
    norm_num
  · rw [rpsInterval_measure_counts 3 _
      (fun c Y hb hi ↦ (rpsInterval_transitive_iff_not_surjective 3 c Y hb hi).1), hc3, h7]
    norm_num
  · rw [rpsInterval_measure_counts 4 _
      (fun c X hb hi ↦ (rpsInterval_transitive_iff_not_surjective 4 c X hb hi).2), hc4, h5]
    norm_num
  · rw [rpsInterval_measure_counts 3 _
      (fun c Y hb hi ↦ (rpsInterval_transitive_iff_not_surjective 3 c Y hb hi).2), hc3, h7]
    norm_num

private theorem five_ninths_lt_seven_ninths : (5 / 9 : ℝ≥0∞) < 7 / 9 :=
  ENNReal.div_lt_div_right (by norm_num) (by norm_num) (by norm_num)

/-- **Erratum Counterexample for Supplementary Lemma 2** (`main.tex:973-986`): continuous `π` on
`ℝ` and skew-symmetric `f` with zero-measure ties where
`Pr{K_4 transitive} = 5/9 < 7/9 = Pr{△ transitive}`. -/
theorem supp_lemma2_counterexample :
    ∃ (π : Measure ℝ) (f : ℝ → ℝ → ℝ),
      IsProbabilityMeasure π ∧ IsSkewSymmetric f ∧ Measurable (Function.uncurry f) ∧
        (π.prod π) {p : ℝ × ℝ | f p.1 p.2 = 0} = 0 ∧
        (Measure.pi fun _ : Fin 4 ↦ π) {X | IsTransitiveNetwork (⊤ : SimpleGraph (Fin 4)) X f} =
          (5 / 9 : ℝ≥0∞) ∧
        (Measure.pi fun _ : Fin 3 ↦ π) {Y | IsTransitiveNetwork (⊤ : SimpleGraph (Fin 3)) Y f} =
          (7 / 9 : ℝ≥0∞) ∧
        (Measure.pi fun _ : Fin 4 ↦ π) {X | IsTransitiveNetwork (⊤ : SimpleGraph (Fin 4)) X f} <
          (Measure.pi fun _ : Fin 3 ↦ π)
            {Y | IsTransitiveNetwork (⊤ : SimpleGraph (Fin 3)) Y f} :=
  ⟨rpsMeasure, rpsAdvantage, rpsMeasure_isProbabilityMeasure, rpsAdvantage_skew,
    rpsAdvantage_measurable, rpsAdvantage_tie_null, rpsInterval_probs.1, rpsInterval_probs.2.1,
    rpsInterval_probs.1 ▸ rpsInterval_probs.2.1 ▸ five_ninths_lt_seven_ninths⟩

/-- **Erratum Counterexample for Supplementary Lemma 2 (strict variant)**. -/
theorem supp_lemma2_counterexample_strict :
    ∃ (π : Measure ℝ) (f : ℝ → ℝ → ℝ),
      IsProbabilityMeasure π ∧ IsSkewSymmetric f ∧ Measurable (Function.uncurry f) ∧
        (π.prod π) {p : ℝ × ℝ | f p.1 p.2 = 0} = 0 ∧
        (Measure.pi fun _ : Fin 4 ↦ π)
            {X | IsStrictTransitiveNetwork (⊤ : SimpleGraph (Fin 4)) X f} = (5 / 9 : ℝ≥0∞) ∧
        (Measure.pi fun _ : Fin 3 ↦ π)
            {Y | IsStrictTransitiveNetwork (⊤ : SimpleGraph (Fin 3)) Y f} = (7 / 9 : ℝ≥0∞) ∧
        (Measure.pi fun _ : Fin 4 ↦ π)
            {X | IsStrictTransitiveNetwork (⊤ : SimpleGraph (Fin 4)) X f} <
          (Measure.pi fun _ : Fin 3 ↦ π)
            {Y | IsStrictTransitiveNetwork (⊤ : SimpleGraph (Fin 3)) Y f} :=
  ⟨rpsMeasure, rpsAdvantage, rpsMeasure_isProbabilityMeasure, rpsAdvantage_skew,
    rpsAdvantage_measurable, rpsAdvantage_tie_null, rpsInterval_probs.2.2.1,
    rpsInterval_probs.2.2.2,
    rpsInterval_probs.2.2.1 ▸ rpsInterval_probs.2.2.2 ▸ five_ninths_lt_seven_ninths⟩

/-- Counterexample showing that with ties, even `‖F_c‖^2 < (1/3) ‖F‖^2` fails to imply
non-strict transitivity on `Fin 3`. -/
theorem supp_lemma3_tie_counterexample :
    ∃ (Y : Fin 3 → ℝ) (f : ℝ → ℝ → ℝ), IsSkewSymmetric f ∧
      ‖(⊤ : SimpleGraph (Fin 3)).edgeFlowCyclic
          (competitiveEdgeFlow (⊤ : SimpleGraph (Fin 3)) Y f)‖ ^ 2 <
        1 / 3 * ‖competitiveEdgeFlow (⊤ : SimpleGraph (Fin 3)) Y f‖ ^ 2 ∧
      ¬ IsTransitiveNetwork (⊤ : SimpleGraph (Fin 3)) Y f := by
  let Y : Fin 3 → ℝ := ![0, 0, 1]
  let f : ℝ → ℝ → ℝ := fun x y ↦ x - y
  have hf : IsSkewSymmetric f := by rw [isSkewSymmetric_iff]; intro x y; ring
  refine ⟨Y, f, hf, ?_, ?_⟩
  · rw [norm_sq_edgeFlowCyclic_competitiveEdgeFlow_finThree Y hf,
      norm_sq_competitiveEdgeFlow_finThree Y hf]; norm_num [Y, f]
  · intro htr; rw [isTransitiveNetwork_iff] at htr
    have h01 : (competitiveDigraph (⊤ : SimpleGraph (Fin 3)) Y f).Adj 0 1 := by
      rw [competitiveDigraph_adj, top_adj]; exact ⟨by decide, by norm_num [Y, f]⟩
    have h10 : (competitiveDigraph (⊤ : SimpleGraph (Fin 3)) Y f).Adj 1 0 := by
      rw [competitiveDigraph_adj, top_adj]; exact ⟨by decide, by norm_num [Y, f]⟩
    exact htr.not_transGen_symm (Relation.TransGen.single h01) (Relation.TransGen.single h10)

/-- **Erratum Counterexample for Supplementary Corollary 3.1 (ties on `Fin 3`)**. -/
theorem supp_corollary3_1_counterexample_finThree_ties :
    ∃ (π : Measure ℝ) (f : ℝ → ℝ → ℝ),
      IsProbabilityMeasure π ∧ IsSkewSymmetric f ∧ Measurable (Function.uncurry f) ∧
      (Measure.pi fun _ : Fin 3 ↦ π)
        {Y | ‖(⊤ : SimpleGraph (Fin 3)).edgeFlowCyclic
            (competitiveEdgeFlow (⊤ : SimpleGraph (Fin 3)) Y f)‖ ^ 2 ≤
          1 / 3 * ‖competitiveEdgeFlow (⊤ : SimpleGraph (Fin 3)) Y f‖ ^ 2} = 1 ∧
      (Measure.pi fun _ : Fin 3 ↦ π)
        {Y | IsTransitiveNetwork (⊤ : SimpleGraph (Fin 3)) Y f} = 0 := by
  let π : Measure ℝ := Measure.dirac 0
  let f : ℝ → ℝ → ℝ := fun x y ↦ x - y
  have hf : IsSkewSymmetric f := by rw [isSkewSymmetric_iff]; intro x y; ring
  refine ⟨π, f, Measure.dirac.isProbabilityMeasure, hf, measurable_fst.sub measurable_snd, ?_, ?_⟩
  · have huniv : {Y : Fin 3 → ℝ | ‖(⊤ : SimpleGraph (Fin 3)).edgeFlowCyclic
          (competitiveEdgeFlow (⊤ : SimpleGraph (Fin 3)) Y f)‖ ^ 2 ≤
        1 / 3 * ‖competitiveEdgeFlow (⊤ : SimpleGraph (Fin 3)) Y f‖ ^ 2} = Set.univ := by
      ext Y; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      rw [norm_sq_edgeFlowCyclic_le_third_iff Y hf]
      have h0 : f (Y 0) (Y 1) + f (Y 1) (Y 2) + f (Y 2) (Y 0) = 0 := by simp only [f]; ring
      nlinarith [sq_nonneg (f (Y 0) (Y 1) + f (Y 1) (Y 2) + f (Y 2) (Y 0)),
        sq_nonneg (f (Y 0) (Y 1)), sq_nonneg (f (Y 1) (Y 2)), sq_nonneg (f (Y 2) (Y 0))]
    rw [huniv, measure_univ]
  · have hpi0 : (Measure.pi fun _ : Fin 3 ↦ π) {(0 : Fin 3 → ℝ)} = 1 := by
      rw [Measure.pi_singleton]; simp [π, Measure.dirac_apply' _ (measurableSet_singleton _)]
    have hnot0 : ¬ IsTransitiveNetwork (⊤ : SimpleGraph (Fin 3)) (0 : Fin 3 → ℝ) f := by
      intro htr; rw [isTransitiveNetwork_iff] at htr
      have h01 : (competitiveDigraph (⊤ : SimpleGraph (Fin 3)) (0 : Fin 3 → ℝ) f).Adj 0 1 := by
        rw [competitiveDigraph_adj, top_adj]; exact ⟨by decide, by simp [f]⟩
      have h10 : (competitiveDigraph (⊤ : SimpleGraph (Fin 3)) (0 : Fin 3 → ℝ) f).Adj 1 0 := by
        rw [competitiveDigraph_adj, top_adj]; exact ⟨by decide, by simp [f]⟩
      exact htr.not_transGen_symm (Relation.TransGen.single h01) (Relation.TransGen.single h10)
    have hsub : {Y : Fin 3 → ℝ | IsTransitiveNetwork (⊤ : SimpleGraph (Fin 3)) Y f} ⊆
        ({(0 : Fin 3 → ℝ)}ᶜ) := fun Y htr heq ↦ by
      simp only [Set.mem_ofPred_eq] at htr
      simp only [Set.mem_singleton_iff] at heq
      exact hnot0 (heq ▸ htr)
    refine le_antisymm ((measure_mono hsub).trans_eq ?_) bot_le
    rw [measure_compl (measurableSet_singleton _) (measure_ne_top _ _), measure_univ, hpi0,
      tsub_self]

private theorem rpsScore_surj_pos {a b d : Fin 3} (hab : a ≠ b) (hbd : b ≠ d) (hda : d ≠ a) :
    0 < rpsScore a b * rpsScore b d + rpsScore b d * rpsScore d a +
      rpsScore d a * rpsScore a b := by
  fin_cases a <;> fin_cases b <;> fin_cases d <;>
    simp [rpsScore] at hab hbd hda ⊢ <;> norm_num

private theorem cycle_prod_nonpos_of_pair_sum {u v w : ℝ} (h : v + w = 0) :
    u * v + v * w + w * u ≤ 0 := by
  rw [show w = -v by linarith]
  have hsq : u * v + v * -v + -v * u = -(v ^ 2) := by ring
  rw [hsq]
  exact neg_nonpos.mpr (sq_nonneg v)

/-- **Erratum Counterexample for Supplementary Corollary 3.1 (no-ties `Fin 4`)**: on the
three-interval RPS distribution (zero-measure ties), `Pr{‖F_c‖^2 ≤ 1/3 ‖F‖^2} = 7/9` on `Fin 3`,
while `Pr{K_4 transitive} = 5/9 < 7/9`. -/
theorem supp_corollary3_1_counterexample_finFour_no_ties :
    ∃ (π : Measure ℝ) (f : ℝ → ℝ → ℝ),
      IsProbabilityMeasure π ∧ IsSkewSymmetric f ∧ Measurable (Function.uncurry f) ∧
      (π.prod π) {p : ℝ × ℝ | f p.1 p.2 = 0} = 0 ∧
      (Measure.pi fun _ : Fin 3 ↦ π)
        {Y | ‖(⊤ : SimpleGraph (Fin 3)).edgeFlowCyclic
            (competitiveEdgeFlow (⊤ : SimpleGraph (Fin 3)) Y f)‖ ^ 2 ≤
          1 / 3 * ‖competitiveEdgeFlow (⊤ : SimpleGraph (Fin 3)) Y f‖ ^ 2} = (7 / 9 : ℝ≥0∞) ∧
      (Measure.pi fun _ : Fin 4 ↦ π)
        {X | IsTransitiveNetwork (⊤ : SimpleGraph (Fin 4)) X f} = (5 / 9 : ℝ≥0∞) ∧
      (Measure.pi fun _ : Fin 4 ↦ π)
        {X | IsStrictTransitiveNetwork (⊤ : SimpleGraph (Fin 4)) X f} = (5 / 9 : ℝ≥0∞) := by
  let S : Set (Fin 3 → ℝ) :=
    {Y | ‖(⊤ : SimpleGraph (Fin 3)).edgeFlowCyclic
        (competitiveEdgeFlow (⊤ : SimpleGraph (Fin 3)) Y rpsAdvantage)‖ ^ 2 ≤
      1 / 3 * ‖competitiveEdgeFlow (⊤ : SimpleGraph (Fin 3)) Y rpsAdvantage‖ ^ 2}
  have hS_surj : ∀ (c : Fin 3 → Fin 3) (Y : Fin 3 → ℝ),
      Y ∈ Set.univ.pi (fun i ↦ rpsInterval (c i)) → (∀ i j, i ≠ j → Y i ≠ Y j) →
      (Y ∈ S ↔ ¬ Function.Surjective c) := by
    intro c Y hYbox _
    simp only [S, Set.mem_ofPred_eq, norm_sq_edgeFlowCyclic_le_third_iff Y rpsAdvantage_skew]
    have hbuck : ∀ i, rpsBucket (Y i) = c i := fun i ↦ rpsBucket_of_mem (hYbox i (Set.mem_univ i))
    have hadv_ne : ∀ a b, c a ≠ c b → rpsAdvantage (Y a) (Y b) = rpsScore (c a) (c b) :=
      fun a b hab ↦ by
        rw [rpsAdvantage, hbuck, hbuck]
        exact ite_eq_right_iff.mpr fun hc ↦ absurd hc hab
    by_cases hs : Function.Surjective c
    · refine iff_of_false ?_ (not_not.mpr hs)
      obtain ⟨i0, hi0⟩ := hs 0; obtain ⟨i1, hi1⟩ := hs 1; obtain ⟨i2, hi2⟩ := hs 2
      have h01 : c 0 ≠ c 1 := fun h ↦ by fin_cases i0 <;> fin_cases i1 <;> fin_cases i2 <;> simp_all
      have h12 : c 1 ≠ c 2 := fun h ↦ by fin_cases i0 <;> fin_cases i1 <;> fin_cases i2 <;> simp_all
      have h20 : c 2 ≠ c 0 := fun h ↦ by fin_cases i0 <;> fin_cases i1 <;> fin_cases i2 <;> simp_all
      rw [hadv_ne 0 1 h01, hadv_ne 1 2 h12, hadv_ne 2 0 h20]
      exact not_le_of_gt (rpsScore_surj_pos h01 h12 h20)
    · refine iff_of_true ?_ hs
      by_cases hall : c 0 = c 1 ∧ c 1 = c 2
      · have h20 : c 2 = c 0 := (hall.1.trans hall.2).symm
        simp only [rpsAdvantage, hbuck, hall.1, hall.2, ↓reduceIte]
        have hid :
            (Y 0 - Y 1) * (Y 1 - Y 2) + (Y 1 - Y 2) * (Y 2 - Y 0) +
              (Y 2 - Y 0) * (Y 0 - Y 1) =
              -(((Y 0 - Y 1) ^ 2 + (Y 1 - Y 2) ^ 2 + (Y 2 - Y 0) ^ 2) / 2) := by ring
        rw [hid]
        linarith [sq_nonneg (Y 0 - Y 1), sq_nonneg (Y 1 - Y 2), sq_nonneg (Y 2 - Y 0)]
      · have hnot_inj : ¬ Function.Injective c :=
          fun hinj ↦ hs (Finite.surjective_of_injective hinj)
        simp only [Function.Injective, not_forall] at hnot_inj
        rcases hnot_inj with ⟨i, j, hcij, hij⟩
        have heq_or : (c 0 = c 1 ∧ c 1 ≠ c 2) ∨ (c 1 = c 2 ∧ c 2 ≠ c 0) ∨
            (c 2 = c 0 ∧ c 0 ≠ c 1) := by
          fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
        rcases heq_or with ⟨h01, h12⟩ | ⟨h12, h20⟩ | ⟨h20, h01⟩
        · exact cycle_prod_nonpos_of_pair_sum (by
            have h20 : c 2 ≠ c 0 := h01 ▸ h12.symm
            rw [hadv_ne 1 2 h12, hadv_ne 2 0 h20, h01, rpsScore_skew]; ring)
        · rw [add_comm, ← add_assoc, add_comm (_ * _)]
          nlinarith [cycle_prod_nonpos_of_pair_sum (u := rpsAdvantage (Y 1) (Y 2))
            (v := rpsAdvantage (Y 2) (Y 0)) (w := rpsAdvantage (Y 0) (Y 1)) (by
              have h01 : c 0 ≠ c 1 := h12 ▸ h20.symm
              rw [hadv_ne 2 0 h20, hadv_ne 0 1 h01, h12, rpsScore_skew]; ring)]
        · nlinarith [cycle_prod_nonpos_of_pair_sum (u := rpsAdvantage (Y 2) (Y 0))
            (v := rpsAdvantage (Y 0) (Y 1)) (w := rpsAdvantage (Y 1) (Y 2)) (by
              have h12 : c 1 ≠ c 2 := h20 ▸ h01.symm
              rw [hadv_ne 0 1 h01, hadv_ne 1 2 h12, h20, rpsScore_skew]; ring)]
  have hS_val : (Measure.pi fun _ : Fin 3 ↦ rpsMeasure) S = (7 / 9 : ℝ≥0∞) := by
    rw [rpsInterval_measure_counts 3 S hS_surj]
    have hc3 : (Finset.univ.filter fun c : Fin 3 → Fin 3 ↦ ¬ Function.Surjective c).card = 21 := by
      decide
    rw [hc3, ennreal_mul_third_pow 21 7 9 3 (by norm_num) (by norm_num)]
    norm_num
  exact ⟨rpsMeasure, rpsAdvantage, rpsMeasure_isProbabilityMeasure, rpsAdvantage_skew,
    rpsAdvantage_measurable, rpsAdvantage_tie_null, hS_val, rpsInterval_probs.1,
    rpsInterval_probs.2.2.1⟩

end RpsCounterexamples

end Papers.arxiv_2402_06005
