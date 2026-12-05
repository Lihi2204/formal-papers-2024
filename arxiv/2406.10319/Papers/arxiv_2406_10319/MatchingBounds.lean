module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Pittel, "On Constrained Matchings,
   Stable Under Random Preferences", arXiv:2406.10319, https://arxiv.org/abs/2406.10319, DOI:
   https://doi.org/10.1002/rsa.70036. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_10319.IntegralFormulas
public import Papers.arxiv_2406_10319.Model
public import Papers.arxiv_2406_10319.RankGenerating
public import Mathlib.Basic.Real.Basic

import Papers.arxiv_2406_10319.EdgeSplit
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Perm

/-!
# Expected Matching Counts and Union-Bound Tail Inequalities

Formalizes the expected count of complete stable matchings (`\eqref{3}`), monotonicity of
`expectedCompleteStableCount`, partial matching size upper bounds (`\eqref{6.5}` and
`\eqref{7}`), and the total-rank tail union bounds (`\eqref{16}` and `\eqref{17}`) for random
constrained stable matchings (`arXiv:2406.10319`, Sections 1.1–1.2 and Section 1.4):

1. `expectedCompleteStableCount_eq`, `expectedCompleteStableCount_mono`.
2. `prob_partialStableSize_eq_le`, `prob_partialStableSize_eq_le_expectedComplete`.
3. `prob_minTotalRankLeft_le_bound`, `prob_maxTotalRankLeft_ge_bound`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2406_10319

open MeasureTheory Polynomial
open scoped BigOperators

/-! ### 1. Expected Complete Stable Matching Count (`(3)`) and Monotonicity -/

private def matchingOfEmbPerm {n ℓ : ℕ}
    (t : (Fin ℓ ↪o Fin n) × (Fin ℓ ↪o Fin n) × Equiv.Perm (Fin ℓ)) :
    Finset (Fin n × Fin n) :=
  Finset.univ.image fun k : Fin ℓ ↦ (t.1 k, t.2.1 (t.2.2 k))

private theorem isMatching_matchingOfEmbPerm {n ℓ : ℕ}
    (t : (Fin ℓ ↪o Fin n) × (Fin ℓ ↪o Fin n) × Equiv.Perm (Fin ℓ)) :
    StableMatching.IsMatching (matchingOfEmbPerm t) := by
  rw [StableMatching.isMatching_iff]
  refine ⟨fun u v₁ v₂ h1 h2 ↦ ?_, fun u₁ u₂ v h1 h2 ↦ ?_⟩
  · rw [matchingOfEmbPerm, Finset.mem_image] at h1 h2
    obtain ⟨k₁, _, hk₁⟩ := h1; obtain ⟨k₂, _, hk₂⟩ := h2
    have hkeq : k₁ = k₂ := t.1.injective ((Prod.mk.inj hk₁).1.trans (Prod.mk.inj hk₂).1.symm)
    subst hkeq
    exact (Prod.mk.inj hk₁).2.symm.trans (Prod.mk.inj hk₂).2
  · rw [matchingOfEmbPerm, Finset.mem_image] at h1 h2
    obtain ⟨k₁, _, hk₁⟩ := h1; obtain ⟨k₂, _, hk₂⟩ := h2
    have hkeq : k₁ = k₂ := t.2.2.injective (t.2.1.injective
      ((Prod.mk.inj hk₁).2.trans (Prod.mk.inj hk₂).2.symm))
    subst hkeq
    exact (Prod.mk.inj hk₁).1.symm.trans (Prod.mk.inj hk₂).1

private theorem card_matchingOfEmbPerm {n ℓ : ℕ}
    (t : (Fin ℓ ↪o Fin n) × (Fin ℓ ↪o Fin n) × Equiv.Perm (Fin ℓ)) :
    (matchingOfEmbPerm t).card = ℓ := by
  rw [matchingOfEmbPerm, Finset.card_image_of_injective]
  · exact Finset.card_fin ℓ
  · intro k₁ k₂ h
    exact t.1.injective (Prod.mk.inj h).1

private theorem orderEmb_eq_of_map_eq {n ℓ : ℕ} {f₁ f₂ : Fin ℓ ↪o Fin n}
    (h : Finset.univ.map f₁.toEmbedding = Finset.univ.map f₂.toEmbedding) : f₁ = f₂ := by
  have hc1 : (Finset.univ.map f₁.toEmbedding).card = ℓ := by rw [Finset.card_map, Finset.card_fin]
  have h1 := Finset.orderEmbOfFin_unique' hc1
    (fun k ↦ Finset.mem_map_of_mem f₁.toEmbedding (Finset.mem_univ k))
  have h2 := Finset.orderEmbOfFin_unique' hc1
    (fun k ↦ h ▸ Finset.mem_map_of_mem f₂.toEmbedding (Finset.mem_univ k))
  exact h1.trans h2.symm

private theorem card_matchings_of_size (n ℓ : ℕ) :
    ((Finset.univ : Finset (Finset (Fin n × Fin n))).filter
      fun M ↦ StableMatching.IsMatching M ∧ M.card = ℓ).card =
      n.choose ℓ ^ 2 * ℓ.factorial := by
  let Target := (Finset.univ : Finset (Finset (Fin n × Fin n))).filter
    fun M ↦ StableMatching.IsMatching M ∧ M.card = ℓ
  have hbij : Target.card =
      (Finset.univ : Finset ((Fin ℓ ↪o Fin n) × (Fin ℓ ↪o Fin n) × Equiv.Perm (Fin ℓ))).card := by
    symm
    refine Finset.card_bij (fun t _ ↦ matchingOfEmbPerm t)
      (fun t _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        isMatching_matchingOfEmbPerm t, card_matchingOfEmbPerm t⟩)
      (fun t₁ _ t₂ _ heq ↦ ?_)
      (fun M hM ↦ ?_)
    · have hml : StableMatching.matchedLeft (matchingOfEmbPerm t₁) =
          StableMatching.matchedLeft (matchingOfEmbPerm t₂) := congrArg _ heq
      have hmr : StableMatching.matchedRight (matchingOfEmbPerm t₁) =
          StableMatching.matchedRight (matchingOfEmbPerm t₂) := congrArg _ heq
      have hml_eq : ∀ t : (Fin ℓ ↪o Fin n) × (Fin ℓ ↪o Fin n) × Equiv.Perm (Fin ℓ),
          StableMatching.matchedLeft (matchingOfEmbPerm t) = Finset.univ.map t.1.toEmbedding := by
        intro t; ext u; simp [StableMatching.matchedLeft_def, matchingOfEmbPerm]
      have hmr_eq : ∀ t : (Fin ℓ ↪o Fin n) × (Fin ℓ ↪o Fin n) × Equiv.Perm (Fin ℓ),
          StableMatching.matchedRight (matchingOfEmbPerm t) =
            Finset.univ.map t.2.1.toEmbedding := by
        intro t; ext v
        simp only [StableMatching.matchedRight_def, matchingOfEmbPerm, Finset.mem_image,
          Finset.mem_univ, true_and, Prod.exists, exists_eq_right, Finset.mem_map,
          RelEmbedding.coe_toEmbedding]
        exact ⟨fun ⟨a, k, hk⟩ ↦ ⟨t.2.2 k, (Prod.mk.inj hk).2⟩,
          fun ⟨j, hj⟩ ↦ ⟨t.1 (t.2.2.symm j), t.2.2.symm j, by simp [hj]⟩⟩
      rw [hml_eq, hml_eq] at hml
      rw [hmr_eq, hmr_eq] at hmr
      have he1 : t₁.1 = t₂.1 := orderEmb_eq_of_map_eq hml
      have he2 : t₁.2.1 = t₂.2.1 := orderEmb_eq_of_map_eq hmr
      have he3 : t₁.2.2 = t₂.2.2 := by
        ext k
        have hmem1 : (t₁.1 k, t₁.2.1 (t₁.2.2 k)) ∈ matchingOfEmbPerm t₁ :=
          Finset.mem_image_of_mem _ (Finset.mem_univ k)
        rw [heq, matchingOfEmbPerm, Finset.mem_image] at hmem1
        obtain ⟨k', _, hk'⟩ := hmem1
        have hkk' : k' = k := t₂.1.injective ((Prod.mk.inj hk').1.trans (by rw [he1]))
        subst hkk'
        have h2eq := (Prod.mk.inj hk').2
        rw [← he2] at h2eq
        exact congrArg Fin.val (t₁.2.1.injective h2eq.symm)
      rcases t₁ with ⟨f₁, g₁, π₁⟩; rcases t₂ with ⟨f₂, g₂, π₂⟩
      dsimp at he1 he2 he3
      subst he1 he2 he3; rfl
    · obtain ⟨hMm, hMc⟩ := (Finset.mem_filter.mp hM).2
      have hcardL : (StableMatching.matchedLeft M).card = ℓ :=
        (StableMatching.matchedLeft_card hMm).trans hMc
      have hcardR : (StableMatching.matchedRight M).card = ℓ :=
        (StableMatching.matchedRight_card hMm).trans hMc
      let f : Fin ℓ ↪o Fin n := (StableMatching.matchedLeft M).orderEmbOfFin hcardL
      let g : Fin ℓ ↪o Fin n := (StableMatching.matchedRight M).orderEmbOfFin hcardR
      have hf_surj : ∀ u ∈ StableMatching.matchedLeft M, ∃ k : Fin ℓ, f k = u := by
        intro u hu
        have hrange := Finset.image_orderEmbOfFin_univ (StableMatching.matchedLeft M) hcardL
        rw [← hrange, Finset.mem_image] at hu
        obtain ⟨k, _, hk⟩ := hu; exact ⟨k, hk⟩
      have hg_surj : ∀ v ∈ StableMatching.matchedRight M, ∃ j : Fin ℓ, g j = v := by
        intro v hv
        have hrange := Finset.image_orderEmbOfFin_univ (StableMatching.matchedRight M) hcardR
        rw [← hrange, Finset.mem_image] at hv
        obtain ⟨j, _, hj⟩ := hv; exact ⟨j, hj⟩
      have hex_j : ∀ k : Fin ℓ, ∃ j : Fin ℓ, (f k, g j) ∈ M := by
        intro k
        have hfk : f k ∈ StableMatching.matchedLeft M :=
          Finset.orderEmbOfFin_mem (StableMatching.matchedLeft M) hcardL k
        obtain ⟨v, hv⟩ := (StableMatching.mem_matchedLeft_iff M (f k)).mp hfk
        obtain ⟨j, rfl⟩ := hg_surj v ((StableMatching.mem_matchedRight_iff M v).mpr ⟨f k, hv⟩)
        exact ⟨j, hv⟩
      let πFun : Fin ℓ → Fin ℓ := fun k ↦ Classical.choose (hex_j k)
      have hπ_mem : ∀ k : Fin ℓ, (f k, g (πFun k)) ∈ M := fun k ↦ Classical.choose_spec (hex_j k)
      have hπ_inj : Function.Injective πFun := by
        intro k₁ k₂ h
        have hm1 := hπ_mem k₁
        have hm2 := hπ_mem k₂
        rw [h] at hm1
        have hfeq := ((StableMatching.isMatching_iff M).mp hMm).2 (f k₁) (f k₂) (g (πFun k₂))
          hm1 hm2
        exact f.injective hfeq
      let π : Equiv.Perm (Fin ℓ) := Equiv.ofBijective πFun
        ((Fintype.bijective_iff_injective_and_card πFun).mpr ⟨hπ_inj, rfl⟩)
      refine ⟨(f, g, π), Finset.mem_univ _, ?_⟩
      ext ⟨u, v⟩
      simp only [matchingOfEmbPerm, Finset.mem_image, Finset.mem_univ, true_and, π,
        Equiv.ofBijective_apply]
      refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun huv ↦ ?_⟩
      · rcases Prod.mk.inj hk with ⟨rfl, rfl⟩
        exact hπ_mem k
      · obtain ⟨k, rfl⟩ := hf_surj u ((StableMatching.mem_matchedLeft_iff M u).mpr ⟨v, huv⟩)
        have hveq := ((StableMatching.isMatching_iff M).mp hMm).1 (f k) (g (πFun k)) v
          (hπ_mem k) huv
        exact ⟨k, Prod.ext rfl hveq⟩
  have hcard_emb : Fintype.card (Fin ℓ ↪o Fin n) = n.choose ℓ := by
    rw [← Finset.card_univ]
    trans ((Finset.univ : Finset (Fin n)).powersetCard ℓ).card
    · refine Finset.card_bij (fun (f : Fin ℓ ↪o Fin n) _ ↦ Finset.univ.map f.toEmbedding)
        (fun f _ ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by simp⟩)
        (fun _ _ _ _ h ↦ orderEmb_eq_of_map_eq h)
        (fun s hs ↦ ?_)
      have hsc : s.card = ℓ := (Finset.mem_powersetCard.mp hs).2
      exact ⟨s.orderEmbOfFin hsc, Finset.mem_univ _, Finset.map_orderEmbOfFin_univ s hsc⟩
    · rw [Finset.card_powersetCard, Finset.card_fin]
  rw [hbij, Finset.card_univ, Fintype.card_prod, Fintype.card_prod,
    hcard_emb, Fintype.card_perm, Fintype.card_fin]
  ring

/-- Expected count of complete stable matchings equals `n! * diagStabilityProb n p`
(`\eqref{3}`, part 2). -/
theorem expectedCompleteStableCount_eq (n : ℕ) (p : unitInterval) :
    expectedCompleteStableCount n p = (n.factorial : ℝ) * diagStabilityProb n (p : ℝ) := by
  classical
  let CompleteM := (Finset.univ : Finset (Finset (Fin n × Fin n))).filter
    fun M ↦ StableMatching.IsMatching M ∧ M.card = n
  have hcount_eq : ∀ z : ModelSpace n,
      (completeStableCount (Function.curry z.1) (Function.curry z.2.1)
        (Function.curry z.2.2) : ℝ) =
      ∑ M ∈ CompleteM,
        Set.indicator {w : ModelSpace n |
          StableMatching.IsStable (rowPref (Function.curry w.1))
            (colPref (Function.curry w.2.1)) (admRel (Function.curry w.2.2)) M}
          (fun _ ↦ (1 : ℝ)) z := by
    intro z
    rw [completeStableCount_def, completeStableMatchings_def]
    have hfilt : (stablePartialMatchings (Function.curry z.1) (Function.curry z.2.1)
          (Function.curry z.2.2)).filter (fun M ↦ M.card = n) =
        CompleteM.filter (fun M ↦ StableMatching.IsStable (rowPref (Function.curry z.1))
          (colPref (Function.curry z.2.1)) (admRel (Function.curry z.2.2)) M) := by
      ext M
      simp only [Finset.mem_filter, mem_stablePartialMatchings_iff, CompleteM, Finset.mem_univ,
        true_and]
      refine ⟨fun ⟨hs, hc⟩ ↦ ⟨⟨((StableMatching.isStable_iff _ _ _ _).mp hs).1, hc⟩, hs⟩,
        fun ⟨⟨_, hc⟩, hs⟩ ↦ ⟨hs, hc⟩⟩
    rw [hfilt, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun M _ ↦ ?_
    by_cases hs : StableMatching.IsStable (rowPref (Function.curry z.1))
        (colPref (Function.curry z.2.1)) (admRel (Function.curry z.2.2)) M
    · simp [hs]
    · simp [hs]
  rw [expectedCompleteStableCount_def]
  simp_rw [hcount_eq]
  have hint : ∀ M ∈ CompleteM, Integrable
      (Set.indicator {w : ModelSpace n |
        StableMatching.IsStable (rowPref (Function.curry w.1))
          (colPref (Function.curry w.2.1)) (admRel (Function.curry w.2.2)) M}
        (fun _ ↦ (1 : ℝ))) (constrainedModelLaw n p) := fun M _ ↦
    (integrable_const (1 : ℝ)).indicator (measurableSet_isStable n M)
  rw [integral_finsetSum CompleteM hint]
  have hterm : ∀ M ∈ CompleteM,
      (∫ z, Set.indicator {w : ModelSpace n |
        StableMatching.IsStable (rowPref (Function.curry w.1))
          (colPref (Function.curry w.2.1)) (admRel (Function.curry w.2.2)) M}
        (fun _ ↦ (1 : ℝ)) z ∂constrainedModelLaw n p) = diagStabilityProb n (p : ℝ) := by
    intro M hM
    obtain ⟨hMm, hMc⟩ := (Finset.mem_filter.mp hM).2
    rw [integral_indicator_const _ (measurableSet_isStable n M), smul_eq_mul, mul_one]
    have hhom := congrArg ENNReal.toReal
      (measure_isStable_eq_diagPartialMatching hMm (hMc.le) p)
    change (constrainedModelLaw n p).real _ = (constrainedModelLaw n p).real _ at hhom
    rw [hhom]
    have hD : diagPartialMatching n M.card hMc.le = diagPartialMatching n n le_rfl := by
      ext e; simp [mem_diagPartialMatching_iff, hMc]
    rw [hD, prob_diagCompleteStable_eq]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hc := card_matchings_of_size n n
  simp only [Nat.choose_self, one_pow, one_mul, CompleteM] at hc ⊢
  exact congrArg Nat.cast hc

/-- `expectedCompleteStableCount n` is monotone on `unitInterval`. -/
theorem expectedCompleteStableCount_mono (n : ℕ) :
    Monotone (expectedCompleteStableCount n) := by
  intro p q hpq
  rw [expectedCompleteStableCount_eq, expectedCompleteStableCount_eq]
  exact mul_le_mul_of_nonneg_left
    (diagStabilityProb_mono n ⟨p.2.1, p.2.2⟩ ⟨q.2.1, q.2.2⟩ hpq) (Nat.cast_nonneg _)

/-! ### 2. Partial Matching Size Bounds (Eqs. `(6.5)` and `(7)`) -/

private theorem prob_exists_isStable_card_and_totalRankLeft_mem_le {n ℓ : ℕ} (hℓ : ℓ ≤ n)
    (p : unitInterval) (T : Finset ℕ) (hT : ∀ m ∈ T, ℓ ≤ m) :
    (constrainedModelLaw n p).real {z : ModelSpace n |
        ∃ M : Finset (Fin n × Fin n),
          StableMatching.IsStable (rowPref (Function.curry z.1))
            (colPref (Function.curry z.2.1)) (admRel (Function.curry z.2.2)) M ∧
          M.card = ℓ ∧
          StableMatching.totalRankLeft (rowPref (Function.curry z.1))
            (admRel (Function.curry z.2.2)) M ∈ T} ≤
      (n.choose ℓ : ℝ) ^ 2 * (ℓ.factorial : ℝ) * (p : ℝ) ^ ℓ *
        (1 - (p : ℝ)) ^ ((n - ℓ) ^ 2) *
        ∫ x in Set.univ.pi (fun _ : Fin ℓ ↦ Set.Icc (0 : ℝ) 1),
          ∫ y in Set.univ.pi (fun _ : Fin ℓ ↦ Set.Icc (0 : ℝ) 1),
            (∑ m ∈ T, (rankGenPoly ℓ (p : ℝ) x y).coeff (m - ℓ)) *
              (∏ i : Fin ℓ, (1 - (p : ℝ) * x i) ^ (n - ℓ)) *
              (∏ j : Fin ℓ, (1 - (p : ℝ) * y j) ^ (n - ℓ)) := by
  classical
  let SizeM := (Finset.univ : Finset (Finset (Fin n × Fin n))).filter
    fun M ↦ StableMatching.IsMatching M ∧ M.card = ℓ
  set D := diagPartialMatching n ℓ hℓ
  have hsub : {z : ModelSpace n |
      ∃ M : Finset (Fin n × Fin n),
        StableMatching.IsStable (rowPref (Function.curry z.1))
          (colPref (Function.curry z.2.1)) (admRel (Function.curry z.2.2)) M ∧
        M.card = ℓ ∧
        StableMatching.totalRankLeft (rowPref (Function.curry z.1))
          (admRel (Function.curry z.2.2)) M ∈ T} ⊆
      ⋃ M ∈ SizeM, {z : ModelSpace n |
        StableMatching.IsStable (rowPref (Function.curry z.1))
          (colPref (Function.curry z.2.1)) (admRel (Function.curry z.2.2)) M ∧
        StableMatching.totalRankLeft (rowPref (Function.curry z.1))
          (admRel (Function.curry z.2.2)) M ∈ (T : Set ℕ)} := by
    rintro z ⟨M, hs, hMc, hm⟩
    exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ((StableMatching.isStable_iff _ _ _ _).mp hs).1, hMc⟩) ⟨hs, hm⟩
  calc
    (constrainedModelLaw n p).real _
      ≤ ∑ M ∈ SizeM, (constrainedModelLaw n p).real {z : ModelSpace n |
          StableMatching.IsStable (rowPref (Function.curry z.1))
            (colPref (Function.curry z.2.1)) (admRel (Function.curry z.2.2)) M ∧
          StableMatching.totalRankLeft (rowPref (Function.curry z.1))
            (admRel (Function.curry z.2.2)) M ∈ (T : Set ℕ)} :=
        (measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le SizeM _)
    _ = ∑ _M ∈ SizeM, (constrainedModelLaw n p).real {z : ModelSpace n |
          StableMatching.IsStable (rowPref (Function.curry z.1))
            (colPref (Function.curry z.2.1)) (admRel (Function.curry z.2.2)) D ∧
          StableMatching.totalRankLeft (rowPref (Function.curry z.1))
            (admRel (Function.curry z.2.2)) D ∈ (T : Set ℕ)} := by
        refine Finset.sum_congr rfl fun M hM ↦ ?_
        obtain ⟨hMm, hMc⟩ := (Finset.mem_filter.mp hM).2
        have hhom := congrArg ENNReal.toReal
          (measure_isStable_and_totalRankLeft_eq_diagPartialMatching
            hMm (hMc.trans_le hℓ) p (T : Set ℕ))
        change (constrainedModelLaw n p).real _ = (constrainedModelLaw n p).real _ at hhom
        rw [hhom]
        have hD : diagPartialMatching n M.card (hMc.trans_le hℓ) = D := by
          ext e; simp [D, mem_diagPartialMatching_iff, hMc]
        rw [hD]
    _ = (n.choose ℓ : ℝ) ^ 2 * (ℓ.factorial : ℝ) *
          ∑ m ∈ T, (constrainedModelLaw n p).real {z : ModelSpace n |
            StableMatching.IsStable (rowPref (Function.curry z.1))
              (colPref (Function.curry z.2.1)) (admRel (Function.curry z.2.2)) D ∧
            StableMatching.totalRankLeft (rowPref (Function.curry z.1))
              (admRel (Function.curry z.2.2)) D = m} := by
        rw [Finset.sum_const, nsmul_eq_mul]
        have hc := card_matchings_of_size n ℓ
        change SizeM.card = _ at hc
        rw [hc]
        push_cast
        congr 1
        have hpartD : {z : ModelSpace n |
            StableMatching.IsStable (rowPref (Function.curry z.1))
              (colPref (Function.curry z.2.1)) (admRel (Function.curry z.2.2)) D ∧
            StableMatching.totalRankLeft (rowPref (Function.curry z.1))
              (admRel (Function.curry z.2.2)) D ∈ (T : Set ℕ)} =
            ⋃ m ∈ T, {z : ModelSpace n |
              StableMatching.IsStable (rowPref (Function.curry z.1))
                (colPref (Function.curry z.2.1)) (admRel (Function.curry z.2.2)) D ∧
              StableMatching.totalRankLeft (rowPref (Function.curry z.1))
                (admRel (Function.curry z.2.2)) D = m} := by
          ext z; simp only [Set.mem_ofPred_eq, Finset.mem_coe, Set.mem_iUnion]
          exact ⟨fun ⟨hs, hm⟩ ↦ ⟨_, hm, hs, rfl⟩, fun ⟨_, hm, hs, heq⟩ ↦ ⟨hs, heq ▸ hm⟩⟩
        have hdisjD : Set.PairwiseDisjoint (T : Set ℕ) fun m ↦
            {z : ModelSpace n |
              StableMatching.IsStable (rowPref (Function.curry z.1))
                (colPref (Function.curry z.2.1)) (admRel (Function.curry z.2.2)) D ∧
              StableMatching.totalRankLeft (rowPref (Function.curry z.1))
                (admRel (Function.curry z.2.2)) D = m} := by
          intro m₁ _ m₂ _ hne
          rw [Function.onFun, Set.disjoint_left]
          rintro z ⟨_, h1⟩ ⟨_, h2⟩; exact hne (h1.symm.trans h2)
        have hmeasD : ∀ m ∈ T, MeasurableSet {z : ModelSpace n |
            StableMatching.IsStable (rowPref (Function.curry z.1))
              (colPref (Function.curry z.2.1)) (admRel (Function.curry z.2.2)) D ∧
            StableMatching.totalRankLeft (rowPref (Function.curry z.1))
              (admRel (Function.curry z.2.2)) D = m} := fun m _ ↦
          (measurableSet_isStable n D).inter
            (measurable_totalRankLeft n D (measurableSet_singleton m))
        rw [hpartD, measureReal_biUnion_finset hdisjD hmeasD]
    _ = _ := by
        rw [sum_prob_isStable_and_totalRankLeft hℓ p T hT]
        ring

/-- Union-bound estimate for `P(partialStableSize = ℓ)` in terms of `partialDiagIntegral`
(`\eqref{6.5}`). -/
theorem prob_partialStableSize_eq_le {n ℓ : ℕ} (hℓ : ℓ ≤ n) (p : unitInterval) :
    (constrainedModelLaw n p).real {z : ModelSpace n |
        partialStableSize (Function.curry z.1) (Function.curry z.2.1)
          (Function.curry z.2.2) = ℓ} ≤
      (n.choose ℓ : ℝ) ^ 2 * (ℓ.factorial : ℝ) * partialDiagIntegral n ℓ (p : ℝ) := by
  have hsub : {z : ModelSpace n |
      partialStableSize (Function.curry z.1) (Function.curry z.2.1)
        (Function.curry z.2.2) = ℓ} ⊆
      {z : ModelSpace n |
        ∃ M : Finset (Fin n × Fin n),
          StableMatching.IsStable (rowPref (Function.curry z.1))
            (colPref (Function.curry z.2.1)) (admRel (Function.curry z.2.2)) M ∧
          M.card = ℓ ∧
          StableMatching.totalRankLeft (rowPref (Function.curry z.1))
            (admRel (Function.curry z.2.2)) M ∈ Finset.Icc ℓ (ℓ ^ 2)} := by
    intro z hz
    rw [Set.mem_ofPred_eq, partialStableSize_eq_iff] at hz
    obtain ⟨M, hs, hMc⟩ := hz
    refine ⟨M, hs, hMc, ?_⟩
    simpa [hMc] using totalRankLeft_mem_Icc_of_isStable hs
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((prob_exists_isStable_card_and_totalRankLeft_mem_le hℓ p (Finset.Icc ℓ (ℓ ^ 2))
      (fun m hm ↦ (Finset.mem_Icc.mp hm).1)).trans_eq ?_)
  simp_rw [sum_coeff_rankGenPoly_Icc_sq_eq_eval_one]
  rw [partialDiagIntegral_def]
  let Cube := Set.univ.pi fun _ : Fin ℓ ↦ Set.Icc (0 : ℝ) 1
  have h1 : ∀ x : Fin ℓ → ℝ,
      (n.choose ℓ : ℝ) ^ 2 * (ℓ.factorial : ℝ) * (p : ℝ) ^ ℓ * (1 - (p : ℝ)) ^ ((n - ℓ) ^ 2) *
        (∫ y in Cube,
          (∏ i : Fin ℓ, ∏ j ∈ Finset.univ.erase i, (1 - (p : ℝ) * x i * y j)) *
            (∏ i : Fin ℓ, (1 - (p : ℝ) * x i) ^ (n - ℓ)) *
            (∏ j : Fin ℓ, (1 - (p : ℝ) * y j) ^ (n - ℓ))) =
      ((n.choose ℓ : ℝ) ^ 2 * (ℓ.factorial : ℝ)) *
        ∫ y in Cube, partialDiagKernel n ℓ (p : ℝ) x y := by
    intro x
    rw [← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) fun y _ ↦ ?_
    rw [partialDiagKernel_def]; ring
  rw [← integral_const_mul, ← integral_const_mul (r := (n.choose ℓ : ℝ) ^ 2 * (ℓ.factorial : ℝ))]
  refine setIntegral_congr_fun
    (MeasurableSet.univ_pi (t := fun _ : Fin ℓ ↦ Set.Icc (0 : ℝ) 1) fun _ ↦ measurableSet_Icc)
    fun x _ ↦ ?_
  rw [← h1 x, mul_assoc, mul_assoc, mul_assoc]

/-- Upper bound for `P(partialStableSize = ℓ)` in terms of `expectedCompleteStableCount ℓ p`
(`\eqref{7}`). -/
theorem prob_partialStableSize_eq_le_expectedComplete {n ℓ : ℕ} (hℓ : ℓ ≤ n) (p : unitInterval) :
    (constrainedModelLaw n p).real {z : ModelSpace n |
        partialStableSize (Function.curry z.1) (Function.curry z.2.1)
          (Function.curry z.2.2) = ℓ} ≤
      (1 - (p : ℝ)) ^ ((n - ℓ) ^ 2) * (n.choose ℓ : ℝ) ^ 2 *
        expectedCompleteStableCount ℓ p := by
  refine (prob_partialStableSize_eq_le hℓ p).trans ?_
  rw [expectedCompleteStableCount_eq ℓ p]
  have hint_le : partialDiagIntegral n ℓ (p : ℝ) ≤
      (1 - (p : ℝ)) ^ ((n - ℓ) ^ 2) * diagStabilityProb ℓ (p : ℝ) := by
    let Cube := Set.univ.pi fun _ : Fin ℓ ↦ Set.Icc (0 : ℝ) 1
    have hcompactCube : IsCompact Cube := isCompact_univ_pi fun _ ↦ isCompact_Icc
    have hmeasCube : MeasurableSet Cube := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
    rw [partialDiagIntegral_def, diagStabilityProb_def, ← integral_const_mul]
    have hcont1 : Continuous fun xy : (Fin ℓ → ℝ) × (Fin ℓ → ℝ) ↦
        partialDiagKernel n ℓ (p : ℝ) xy.1 xy.2 := by
      simp_rw [partialDiagKernel_def]; fun_prop
    have hcont2 : Continuous fun xy : (Fin ℓ → ℝ) × (Fin ℓ → ℝ) ↦
        (1 - (p : ℝ)) ^ ((n - ℓ) ^ 2) * completeDiagKernel ℓ (p : ℝ) xy.1 xy.2 := by
      simp_rw [completeDiagKernel_def]; fun_prop
    have hint1 : IntegrableOn (fun x : Fin ℓ → ℝ ↦ ∫ y in Cube,
        partialDiagKernel n ℓ (p : ℝ) x y) Cube :=
      integrableOn_integral_cube hcont1
    have hint2 : IntegrableOn (fun x : Fin ℓ → ℝ ↦
        (1 - (p : ℝ)) ^ ((n - ℓ) ^ 2) * ∫ y in Cube,
          completeDiagKernel ℓ (p : ℝ) x y) Cube := by
      have h_int2 : IntegrableOn (fun x : Fin ℓ → ℝ ↦ ∫ y in Cube,
          (1 - (p : ℝ)) ^ ((n - ℓ) ^ 2) * completeDiagKernel ℓ (p : ℝ) x y) Cube :=
        integrableOn_integral_cube hcont2
      simpa only [integral_const_mul] using h_int2
    refine setIntegral_mono_on hint1 hint2 hmeasCube fun x hx ↦ ?_
    rw [← integral_const_mul]
    refine setIntegral_mono_on
      ((hcont1.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact
        hcompactCube)
      ((hcont2.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact
        hcompactCube)
      hmeasCube fun y hy ↦ ?_
    rw [partialDiagKernel_def, completeDiagKernel_def]
    have hprod_nn : 0 ≤ (p : ℝ) ^ ℓ * (1 - (p : ℝ)) ^ ((n - ℓ) ^ 2) *
        ∏ i : Fin ℓ, ∏ j ∈ Finset.univ.erase i, (1 - (p : ℝ) * x i * y j) := by
      refine mul_nonneg (mul_nonneg (pow_nonneg p.2.1 _) (pow_nonneg (sub_nonneg.mpr p.2.2) _))
        (Finset.prod_nonneg fun i _ ↦ Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr ?_)
      have hxi := hx i trivial; have hyj := hy j trivial
      have hpx : (p : ℝ) * x i ≤ 1 := by nlinarith [p.2.1, p.2.2, hxi.1, hxi.2]
      nlinarith [p.2.1, hxi.1, hyj.1, hyj.2, hpx]
    have hX1 : ∏ i : Fin ℓ, (1 - (p : ℝ) * x i) ^ (n - ℓ) ≤ 1 := by
      refine Finset.prod_le_one₀ (fun i _ ↦ pow_nonneg (sub_nonneg.mpr ?_) _)
        (fun i _ ↦ pow_le_one₀ (sub_nonneg.mpr ?_) ?_)
      · have hxi := hx i trivial; nlinarith [p.2.1, p.2.2, hxi.1, hxi.2]
      · have hxi := hx i trivial; nlinarith [p.2.1, p.2.2, hxi.1, hxi.2]
      · have hxi := hx i trivial; nlinarith [p.2.1, hxi.1]
    have hY1 : ∏ j : Fin ℓ, (1 - (p : ℝ) * y j) ^ (n - ℓ) ≤ 1 := by
      refine Finset.prod_le_one₀ (fun j _ ↦ pow_nonneg (sub_nonneg.mpr ?_) _)
        (fun j _ ↦ pow_le_one₀ (sub_nonneg.mpr ?_) ?_)
      · have hyj := hy j trivial; nlinarith [p.2.1, p.2.2, hyj.1, hyj.2]
      · have hyj := hy j trivial; nlinarith [p.2.1, p.2.2, hyj.1, hyj.2]
      · have hyj := hy j trivial; nlinarith [p.2.1, hyj.1]
    have hXY1 : (∏ i : Fin ℓ, (1 - (p : ℝ) * x i) ^ (n - ℓ)) *
        (∏ j : Fin ℓ, (1 - (p : ℝ) * y j) ^ (n - ℓ)) ≤ 1 := by
      have hnnY : 0 ≤ ∏ j : Fin ℓ, (1 - (p : ℝ) * y j) ^ (n - ℓ) :=
        Finset.prod_nonneg fun j _ ↦ pow_nonneg (sub_nonneg.mpr (by
          have hyj := hy j trivial; nlinarith [p.2.1, p.2.2, hyj.1, hyj.2])) _
      nlinarith
    calc
      (p : ℝ) ^ ℓ * (1 - (p : ℝ)) ^ ((n - ℓ) ^ 2) *
          (∏ i : Fin ℓ, ∏ j ∈ Finset.univ.erase i, (1 - (p : ℝ) * x i * y j)) *
          (∏ i : Fin ℓ, (1 - (p : ℝ) * x i) ^ (n - ℓ)) *
          (∏ j : Fin ℓ, (1 - (p : ℝ) * y j) ^ (n - ℓ))
        = ((p : ℝ) ^ ℓ * (1 - (p : ℝ)) ^ ((n - ℓ) ^ 2) *
            ∏ i : Fin ℓ, ∏ j ∈ Finset.univ.erase i, (1 - (p : ℝ) * x i * y j)) *
          ((∏ i : Fin ℓ, (1 - (p : ℝ) * x i) ^ (n - ℓ)) *
            (∏ j : Fin ℓ, (1 - (p : ℝ) * y j) ^ (n - ℓ))) := by ring
      _ ≤ ((p : ℝ) ^ ℓ * (1 - (p : ℝ)) ^ ((n - ℓ) ^ 2) *
            ∏ i : Fin ℓ, ∏ j ∈ Finset.univ.erase i, (1 - (p : ℝ) * x i * y j)) * 1 :=
          mul_le_mul_of_nonneg_left hXY1 hprod_nn
      _ = (1 - (p : ℝ)) ^ ((n - ℓ) ^ 2) *
            ((p : ℝ) ^ ℓ * ∏ i : Fin ℓ, ∏ j ∈ Finset.univ.erase i,
              (1 - (p : ℝ) * x i * y j)) := by ring
  calc
    (n.choose ℓ : ℝ) ^ 2 * (ℓ.factorial : ℝ) * partialDiagIntegral n ℓ (p : ℝ)
      ≤ (n.choose ℓ : ℝ) ^ 2 * (ℓ.factorial : ℝ) *
          ((1 - (p : ℝ)) ^ ((n - ℓ) ^ 2) * diagStabilityProb ℓ (p : ℝ)) :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = (1 - (p : ℝ)) ^ ((n - ℓ) ^ 2) * (n.choose ℓ : ℝ) ^ 2 *
          ((ℓ.factorial : ℝ) * diagStabilityProb ℓ (p : ℝ)) := by ring

/-! ### 3. Extreme Total-Rank Union Bounds (Eqs. `(16)` and `(17)`) -/

private theorem prob_event_decompose_size_le {n : ℕ} (p : unitInterval) (S : Finset ℕ)
    (Ev : Set (ModelSpace n)) {f : ℕ → ℝ}
    (hf : ∀ ℓ ∈ S, (constrainedModelLaw n p).real (Ev ∩ {z : ModelSpace n |
      partialStableSize (Function.curry z.1) (Function.curry z.2.1)
        (Function.curry z.2.2) = ℓ}) ≤ f ℓ) :
    (constrainedModelLaw n p).real Ev ≤
      (constrainedModelLaw n p).real {z : ModelSpace n |
        partialStableSize (Function.curry z.1) (Function.curry z.2.1)
          (Function.curry z.2.2) ∉ S} + ∑ ℓ ∈ S, f ℓ := by
  let OutS := {z : ModelSpace n |
    partialStableSize (Function.curry z.1) (Function.curry z.2.1) (Function.curry z.2.2) ∉ S}
  let B := ⋃ ℓ ∈ S, (Ev ∩ {z : ModelSpace n |
    partialStableSize (Function.curry z.1) (Function.curry z.2.1) (Function.curry z.2.2) = ℓ})
  have hcover : Ev ⊆ OutS ∪ B := fun z hz ↦ by
    by_cases hmem : partialStableSize (Function.curry z.1) (Function.curry z.2.1)
        (Function.curry z.2.2) ∈ S
    · exact Or.inr (Set.mem_biUnion hmem ⟨hz, rfl⟩)
    · exact Or.inl hmem
  calc
    (constrainedModelLaw n p).real Ev ≤ (constrainedModelLaw n p).real (OutS ∪ B) :=
      measureReal_mono hcover (measure_ne_top _ _)
    _ ≤ (constrainedModelLaw n p).real OutS + ∑ ℓ ∈ S, (constrainedModelLaw n p).real (Ev ∩
          {z | partialStableSize (Function.curry z.1) (Function.curry z.2.1)
            (Function.curry z.2.2) = ℓ}) :=
      (measureReal_union_le OutS B).trans (add_le_add_right (measureReal_biUnion_finset_le S _) _)
    _ ≤ (constrainedModelLaw n p).real OutS + ∑ ℓ ∈ S, f ℓ :=
      add_le_add_right (Finset.sum_le_sum hf) _

/-- Union bound for the lower tail `{minTotalRankLeft ≤ k}` decomposing over `partialStableSize`
values in `S` (`\eqref{16}`). -/
theorem prob_minTotalRankLeft_le_bound {n : ℕ} (p : unitInterval) (k : ℕ) (S : Finset ℕ)
    (hS : ∀ ℓ ∈ S, ℓ ≤ n) :
    (constrainedModelLaw n p).real {z : ModelSpace n |
        minTotalRankLeft (Function.curry z.1) (Function.curry z.2.1)
          (Function.curry z.2.2) ≤ k} ≤
      (constrainedModelLaw n p).real {z : ModelSpace n |
        partialStableSize (Function.curry z.1) (Function.curry z.2.1)
          (Function.curry z.2.2) ∉ S} +
      ∑ ℓ ∈ S,
        if ℓ ≤ k then
          (n.choose ℓ : ℝ) ^ 2 * (ℓ.factorial : ℝ) * (p : ℝ) ^ ℓ *
            (1 - (p : ℝ)) ^ ((n - ℓ) ^ 2) *
            ∫ x in Set.univ.pi (fun _ : Fin ℓ ↦ Set.Icc (0 : ℝ) 1),
              ∫ y in Set.univ.pi (fun _ : Fin ℓ ↦ Set.Icc (0 : ℝ) 1),
                (∑ m ∈ Finset.Icc ℓ k, (rankGenPoly ℓ (p : ℝ) x y).coeff (m - ℓ)) *
                  (∏ i : Fin ℓ, (1 - (p : ℝ) * x i) ^ (n - ℓ)) *
                  (∏ j : Fin ℓ, (1 - (p : ℝ) * y j) ^ (n - ℓ))
        else 0 := by
  refine prob_event_decompose_size_le p S _ fun ℓ hℓS ↦ ?_
  have hℓ : ℓ ≤ n := hS ℓ hℓS
  by_cases hℓk : ℓ ≤ k
  · simp only [hℓk, ↓reduceIte]
    have hsub : {z : ModelSpace n |
          minTotalRankLeft (Function.curry z.1) (Function.curry z.2.1)
            (Function.curry z.2.2) ≤ k} ∩
          {z : ModelSpace n | partialStableSize (Function.curry z.1) (Function.curry z.2.1)
            (Function.curry z.2.2) = ℓ} ⊆
        {z : ModelSpace n | ∃ M : Finset (Fin n × Fin n),
          StableMatching.IsStable (rowPref (Function.curry z.1))
            (colPref (Function.curry z.2.1)) (admRel (Function.curry z.2.2)) M ∧
          M.card = ℓ ∧ StableMatching.totalRankLeft (rowPref (Function.curry z.1))
            (admRel (Function.curry z.2.2)) M ∈ Finset.Icc ℓ k} := by
      rintro z ⟨hmin, hsize⟩
      obtain ⟨M, hs, hrank⟩ := (minTotalRankLeft_le_iff _ _ _ k).mp hmin
      have hMc : M.card = ℓ := (partialStableSize_eq_card_of_isStable hs).symm.trans hsize
      have hge := (Finset.mem_Icc.mp (totalRankLeft_mem_Icc_of_isStable hs)).1
      exact ⟨M, hs, hMc, Finset.mem_Icc.mpr ⟨hMc ▸ hge, hrank⟩⟩
    exact (measureReal_mono hsub (measure_ne_top _ _)).trans
      (prob_exists_isStable_card_and_totalRankLeft_mem_le hℓ p (Finset.Icc ℓ k)
        fun m hm ↦ (Finset.mem_Icc.mp hm).1)
  · simp only [hℓk, ↓reduceIte]
    have hemp : {z : ModelSpace n |
          minTotalRankLeft (Function.curry z.1) (Function.curry z.2.1)
            (Function.curry z.2.2) ≤ k} ∩
          {z : ModelSpace n | partialStableSize (Function.curry z.1) (Function.curry z.2.1)
            (Function.curry z.2.2) = ℓ} = ∅ := by
      ext z; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hmin, hsize⟩
      obtain ⟨M, hs, hrank⟩ := (minTotalRankLeft_le_iff _ _ _ k).mp hmin
      have hMc : M.card = ℓ := (partialStableSize_eq_card_of_isStable hs).symm.trans hsize
      exact hℓk ((hMc ▸ (Finset.mem_Icc.mp (totalRankLeft_mem_Icc_of_isStable hs)).1).trans hrank)
    rw [hemp, measureReal_empty]

/-- Union bound for the upper tail `{k ≤ maxTotalRankLeft}` decomposing over `partialStableSize`
values in `S` (`\eqref{17}`). -/
theorem prob_maxTotalRankLeft_ge_bound {n : ℕ} (p : unitInterval) (k : ℕ) (S : Finset ℕ)
    (hS : ∀ ℓ ∈ S, ℓ ≤ n) :
    (constrainedModelLaw n p).real {z : ModelSpace n |
        k ≤ maxTotalRankLeft (Function.curry z.1) (Function.curry z.2.1)
          (Function.curry z.2.2)} ≤
      (constrainedModelLaw n p).real {z : ModelSpace n |
        partialStableSize (Function.curry z.1) (Function.curry z.2.1)
          (Function.curry z.2.2) ∉ S} +
      ∑ ℓ ∈ S,
        (n.choose ℓ : ℝ) ^ 2 * (ℓ.factorial : ℝ) * (p : ℝ) ^ ℓ *
          (1 - (p : ℝ)) ^ ((n - ℓ) ^ 2) *
          ∫ x in Set.univ.pi (fun _ : Fin ℓ ↦ Set.Icc (0 : ℝ) 1),
            ∫ y in Set.univ.pi (fun _ : Fin ℓ ↦ Set.Icc (0 : ℝ) 1),
              (∑ m ∈ Finset.Icc (max ℓ k) (ℓ ^ 2),
                (rankGenPoly ℓ (p : ℝ) x y).coeff (m - ℓ)) *
                (∏ i : Fin ℓ, (1 - (p : ℝ) * x i) ^ (n - ℓ)) *
                (∏ j : Fin ℓ, (1 - (p : ℝ) * y j) ^ (n - ℓ)) := by
  refine prob_event_decompose_size_le p S _ fun ℓ hℓS ↦ ?_
  have hℓ : ℓ ≤ n := hS ℓ hℓS
  have hsub : {z : ModelSpace n | k ≤ maxTotalRankLeft (Function.curry z.1)
          (Function.curry z.2.1) (Function.curry z.2.2)} ∩
        {z : ModelSpace n | partialStableSize (Function.curry z.1) (Function.curry z.2.1)
          (Function.curry z.2.2) = ℓ} ⊆
      {z : ModelSpace n | ∃ M : Finset (Fin n × Fin n),
        StableMatching.IsStable (rowPref (Function.curry z.1))
          (colPref (Function.curry z.2.1)) (admRel (Function.curry z.2.2)) M ∧
        M.card = ℓ ∧ StableMatching.totalRankLeft (rowPref (Function.curry z.1))
          (admRel (Function.curry z.2.2)) M ∈ Finset.Icc (max ℓ k) (ℓ ^ 2)} := by
    rintro z ⟨hmax, hsize⟩
    obtain ⟨M, hs, hrank⟩ := (le_maxTotalRankLeft_iff _ _ _ k).mp hmax
    have hMc : M.card = ℓ := (partialStableSize_eq_card_of_isStable hs).symm.trans hsize
    have hIcc := Finset.mem_Icc.mp (totalRankLeft_mem_Icc_of_isStable hs)
    rw [hMc] at hIcc
    exact ⟨M, hs, hMc, Finset.mem_Icc.mpr ⟨max_le hIcc.1 hrank, hIcc.2⟩⟩
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans
    (prob_exists_isStable_card_and_totalRankLeft_mem_le hℓ p (Finset.Icc (max ℓ k) (ℓ ^ 2))
      fun m hm ↦ (le_max_left ℓ k).trans (Finset.mem_Icc.mp hm).1)

end Papers.arxiv_2406_10319
