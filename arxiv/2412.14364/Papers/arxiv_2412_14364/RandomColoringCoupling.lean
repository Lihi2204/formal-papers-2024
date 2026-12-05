module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Krivelevich, Alan Lew, Peleg
   Michaeli, "Minimum degree conditions for graph rigidity", arXiv:2412.14364,
   https://arxiv.org/abs/2412.14364, DOI: https://doi.org/10.1112/blms.70279. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_14364.UniformSubsetExpansion

import Mathlib.Data.Fintype.Pi

/-!
# Conditional Sampling Coupling and Pairwise Edge-Hit Bounds

Formalization of the pairwise color-class edge-hitting probability bounds and the three-stage
conditional uniform subset coupling from the proof of the random $(d + 1)$-coloring lemma in
Section 4.1 (`dirac.tex`, lines 1011--1064) of Michael Krivelevich, Alan Lew, and Peleg Michaeli,
*Minimum degree conditions for graph rigidity* (`arXiv:2412.14364`), under standard Lean axioms:

1. **Deterministic high-degree color classes**: almost-sure containment of non-deterministic color
   classes in $V'$ (`ae_coloringOfAssign_subset_randomColSubset`) and the $n^{-2}$ failure bound
   for pairs involving a high-degree color class (`randomColMeasure_real_highDeg_hit`).
2. **Multiplicative Chernoff lower tail on color-class sizes**: exponential concentration for
   $|V_i| < n / (5 d')$ when $\ell \le i$ (`randomColMeasure_real_small_class_le`).
3. **Hypergeometric subset-avoidance and conditional triple coupling**: binomial ratio upper bound
   (`choose_sdiff_div_choose_le_exp`) and conditional edge-avoidance probability given
   $(|V_i \cap V'|, |V_j \cap V'|) = (x_0, y_0)$ via uniform $(U, V_j, V_i')$ sampling
   (`randomColMeasure_real_no_edge_given_sizes`).

## Main declarations

* `Papers.«arxiv-2412.14364».ae_coloringOfAssign_subset_randomColSubset`,
  `Papers.«arxiv-2412.14364».randomColMeasure_real_highDeg_hit`.
* `Papers.«arxiv-2412.14364».randomColMeasure_real_small_class_le`.
* `Papers.«arxiv-2412.14364».choose_sdiff_div_choose_le_exp`,
  `Papers.«arxiv-2412.14364».randomColMeasure_real_no_edge_given_sizes`.

## Source correspondence

* Section 4.1 (`dirac.tex`, lines 1008--1028, high-degree classes in `\label{lem:randomcol}`):
  `ae_coloringOfAssign_subset_randomColSubset`, `randomColMeasure_real_highDeg_hit`.
* Section 4.1 (`dirac.tex`, lines 1036--1041, Chernoff lower tail in `\label{lem:randomcol}`):
  `randomColMeasure_real_small_class_le`.
* Section 4.1 (`dirac.tex`, lines 1042--1064, conditional coupling in `\label{lem:randomcol}`):
  `choose_sdiff_div_choose_le_exp`, `randomColMeasure_real_no_edge_given_sizes`.
-/

public section

open Finset MeasureTheory
open scoped ProbabilityTheory ENNReal

namespace Papers.arxiv_2412_14364

/-! ### 1. Deterministic high-degree coordinates and high-degree edge-hit bound -/

section HighDegreeHit

private lemma ae_eval_eq_of_mem_chosenHighDegList {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) {v : V}
    (hv : v ∈ chosenHighDegList G d) :
    ∀ᵐ ω ∂(randomColMeasure G d),
      ω v = ⟨(chosenHighDegList G d).idxOf v,
        (List.idxOf_lt_length_iff.mpr hv).trans_le
          ((chosenHighDegList_length G d).symm ▸
            (chosenHighDegCount_le G d).trans (Nat.le_succ d))⟩ := by
  let c₀ : Fin (d + 1) := ⟨(chosenHighDegList G d).idxOf v,
    (List.idxOf_lt_length_iff.mpr hv).trans_le
      ((chosenHighDegList_length G d).symm ▸
        (chosenHighDegCount_le G d).trans (Nat.le_succ d))⟩
  have hset : {ω : V → Fin (d + 1) | ω v = c₀} =
      (fun ω : V → Fin (d + 1) ↦ ω v) ⁻¹' ({c₀} : Set (Fin (d + 1))) := rfl
  have hmeas : MeasurableSet {ω : V → Fin (d + 1) | ω v = c₀} :=
    (measurableSet_singleton c₀).preimage (measurable_pi_apply v)
  have hpres : MeasurePreserving (fun ω : V → Fin (d + 1) ↦ ω v)
      (randomColMeasure G d) (randomColCoordMeasure G d v) := by
    rw [randomColMeasure_def]
    exact MeasureTheory.measurePreserving_eval (randomColCoordMeasure G d) v
  have hprob : (randomColMeasure G d).real {ω | ω v = c₀} = 1 := by
    rw [hset, MeasureTheory.measureReal_def,
      hpres.measure_preimage (measurableSet_singleton c₀).nullMeasurableSet]
    change (randomColCoordMeasure G d v).real ({c₀} : Set (Fin (d + 1))) = 1
    rw [randomColCoordMeasure_of_mem G d hv, MeasureTheory.measureReal_def,
      MeasureTheory.Measure.dirac_apply' _ (measurableSet_singleton c₀),
      Set.indicator_of_mem (Set.mem_singleton c₀)]
    simp
  have hcompl : {ω : V → Fin (d + 1) | ¬ ω v = c₀} =
      {ω : V → Fin (d + 1) | ω v = c₀}ᶜ := rfl
  rw [MeasureTheory.ae_iff, hcompl, ← MeasureTheory.measureReal_eq_zero_iff (by simp),
    MeasureTheory.measureReal_compl hmeas, MeasureTheory.probReal_univ, hprob, sub_self]

/-- Almost surely under `randomColMeasure G d`, every color class of index $c \ge \ell$ is
contained in `randomColSubset G d`. -/
theorem ae_coloringOfAssign_subset_randomColSubset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) :
    ∀ᵐ ω ∂(randomColMeasure G d),
      ∀ c : Fin (d + 1), chosenHighDegCount G d ≤ c.val →
        coloringOfAssign ω c ⊆ randomColSubset G d := by
  set L := (chosenHighDegList G d).toFinset
  have hae_v : ∀ v ∈ L, ∀ᵐ ω ∂(randomColMeasure G d), (ω v).val < chosenHighDegCount G d :=
    fun v hv ↦ by
      have hvL : v ∈ chosenHighDegList G d := List.mem_toFinset.mp hv
      filter_upwards [ae_eval_eq_of_mem_chosenHighDegList G d hvL] with ω hω
      rw [hω]
      simpa [chosenHighDegList_length] using List.idxOf_lt_length_iff.mpr hvL
  have hae_all : ∀ᵐ ω ∂(randomColMeasure G d),
      ∀ v ∈ L, (ω v).val < chosenHighDegCount G d :=
    (MeasureTheory.ae_ball_iff L.countable_toSet).mpr hae_v
  filter_upwards [hae_all] with ω hω c hc v hv
  have hv_eq := mem_coloringOfAssign_iff.mp hv
  rw [mem_randomColSubset_iff]
  intro hvL
  have hlt := hω v (List.mem_toFinset.mpr hvL)
  rw [hv_eq] at hlt
  omega

/-- Edge-avoidance probability bound for a high-degree color class: when $1 \le d$, $|V| \ge 2$,
$\log |V| \ge 1$, and $i < \ell$, the probability under `randomColMeasure G d` that color classes
$i$ and $j$ span no edge of $G$ is at most $|V|^{-2}$. -/
theorem randomColMeasure_real_highDeg_hit {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hd : 1 ≤ d)
    (hV2 : 2 ≤ Fintype.card V) (hlog_ge1 : 1 ≤ Real.log (Fintype.card V : ℝ))
    {i : Fin (d + 1)} (hi : i.val < chosenHighDegCount G d) (j : Fin (d + 1)) :
    (randomColMeasure G d).real
        {ω | ¬ ∃ u ∈ coloringOfAssign ω i, ∃ v ∈ coloringOfAssign ω j, G.Adj u v} ≤
      (Fintype.card V : ℝ) ^ (-2 : ℝ) := by
  set n := Fintype.card V
  set L' := chosenHighDegList G d
  have hiL : i.val < L'.length := by rw [chosenHighDegList_length]; exact hi
  set vᵢ := L'[i.val]'hiL
  have hvᵢ_mem : vᵢ ∈ L' := List.getElem_mem hiL
  have hvᵢ_idx : L'.idxOf vᵢ = i.val := (chosenHighDegList_nodup G d).idxOf_getElem i.val hiL
  have hvᵢ_deg : 5 * (d : ℝ) * Real.log (n : ℝ) ≤ (G.degree vᵢ : ℝ) :=
    (mem_highDegVertices_iff G).mp (chosenHighDegList_subset G d vᵢ hvᵢ_mem)
  let Nᵢ := G.neighborFinset vᵢ ∩ randomColSubset G d
  have hL'_card : L'.toFinset.card ≤ d := by
    rw [List.card_toFinset, (chosenHighDegList_nodup G d).dedup, chosenHighDegList_length]
    exact chosenHighDegCount_le G d
  have hNᵢ_card : 4 * (d : ℝ) * Real.log (n : ℝ) ≤ (Nᵢ.card : ℝ) := by
    have hsplit : (G.neighborFinset vᵢ).card ≤ Nᵢ.card + L'.toFinset.card := by
      have hsub : G.neighborFinset vᵢ ⊆ Nᵢ ∪ L'.toFinset := fun w hw ↦ by
        by_cases hwL : w ∈ L'
        · exact Finset.mem_union_right _ (List.mem_toFinset.mpr hwL)
        · exact Finset.mem_union_left _
            (Finset.mem_inter.mpr ⟨hw, (mem_randomColSubset_iff G).mpr hwL⟩)
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [G.card_neighborFinset_eq_degree] at hsplit
    have h1 : (G.degree vᵢ : ℝ) ≤ (Nᵢ.card : ℝ) + (L'.toFinset.card : ℝ) := by
      exact_mod_cast hsplit
    have h2 : (L'.toFinset.card : ℝ) ≤ (d : ℝ) := by exact_mod_cast hL'_card
    have h3 : (d : ℝ) ≤ (d : ℝ) * Real.log (n : ℝ) :=
      le_mul_of_one_le_right (Nat.cast_nonneg d) hlog_ge1
    linarith
  have h_ae_vi : ∀ᵐ ω ∂(randomColMeasure G d), vᵢ ∈ coloringOfAssign ω i := by
    filter_upwards [ae_eval_eq_of_mem_chosenHighDegList G d hvᵢ_mem] with ω hω
    exact mem_coloringOfAssign_iff.mpr (hω.trans (Fin.ext hvᵢ_idx))
  have hsub_ae : {ω : V → Fin (d + 1) |
      ¬ ∃ u ∈ coloringOfAssign ω i, ∃ v ∈ coloringOfAssign ω j, G.Adj u v} ∩
      {ω : V → Fin (d + 1) | vᵢ ∈ coloringOfAssign ω i} ⊆
      {ω : V → Fin (d + 1) | Disjoint Nᵢ (coloringOfAssign ω j)} := by
    rintro ω ⟨hno, hvi⟩
    change Disjoint Nᵢ (coloringOfAssign ω j)
    rw [Finset.disjoint_left]
    intro w hwN hwj
    exact hno ⟨vᵢ, hvi, w, hwj, (G.mem_neighborFinset vᵢ w).mp (Finset.mem_inter.mp hwN).1⟩
  have hle_disj : (randomColMeasure G d).real
      {ω | ¬ ∃ u ∈ coloringOfAssign ω i, ∃ v ∈ coloringOfAssign ω j, G.Adj u v} ≤
      (randomColMeasure G d).real {ω | Disjoint Nᵢ (coloringOfAssign ω j)} := by
    have hae : (({ω | ¬ ∃ u ∈ coloringOfAssign ω i, ∃ v ∈ coloringOfAssign ω j, G.Adj u v} ∩
        {ω | vᵢ ∈ coloringOfAssign ω i} : Set (V → Fin (d + 1))) =ᵐ[randomColMeasure G d]
        {ω | ¬ ∃ u ∈ coloringOfAssign ω i, ∃ v ∈ coloringOfAssign ω j, G.Adj u v}) := by
      filter_upwards [h_ae_vi] with ω hω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, and_iff_left hω]
    rw [← MeasureTheory.measureReal_congr hae]
    exact MeasureTheory.measureReal_mono hsub_ae
  refine hle_disj.trans ((randomColMeasure_real_disjoint G hd j Nᵢ
    Finset.inter_subset_right).trans ?_)
  have hbase : 0 ≤ 1 - 1 / (2 * (d : ℝ)) := by
    have h1 : 1 / (2 * (d : ℝ)) ≤ 1 := div_le_one_of_le₀ (by
      have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith) (by positivity)
    linarith
  have hexp1 : 1 - 1 / (2 * (d : ℝ)) ≤ Real.exp (-(1 / (2 * (d : ℝ)))) := by
    linarith [Real.add_one_le_exp (-(1 / (2 * (d : ℝ))))]
  have hpow : (1 - 1 / (2 * (d : ℝ))) ^ Nᵢ.card ≤
      Real.exp (-(Nᵢ.card : ℝ) / (2 * (d : ℝ))) := by
    calc (1 - 1 / (2 * (d : ℝ))) ^ Nᵢ.card
        ≤ (Real.exp (-(1 / (2 * (d : ℝ))))) ^ Nᵢ.card := pow_le_pow_left₀ hbase hexp1 _
      _ = Real.exp ((Nᵢ.card : ℝ) * (-(1 / (2 * (d : ℝ))))) := by rw [← Real.exp_nat_mul]
      _ = Real.exp (-(Nᵢ.card : ℝ) / (2 * (d : ℝ))) := by ring_nf
  refine hpow.trans ?_
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hexp_le : -(Nᵢ.card : ℝ) / (2 * (d : ℝ)) ≤ -2 * Real.log (n : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  refine (Real.exp_le_exp.mpr hexp_le).trans_eq ?_
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [Real.rpow_def_of_pos hn_pos (-2 : ℝ)]
  congr 1; ring

end HighDegreeHit

/-! ### 2. Multiplicative Chernoff lower tail on color-class sizes -/

section SmallClassChernoff

/-- Multiplicative Chernoff lower-tail bound on non-deterministic color-class sizes: when
$20 d \le |V|$, $\ell < d$, and $\ell \le i$, the probability that color class $i$ has fewer than
$|V| / (5(d - \ell))$ vertices is at most $\exp(-|V| / (400(d - \ell)))$. -/
theorem randomColMeasure_real_small_class_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (hV20 : 20 * d ≤ Fintype.card V) (hℓ_lt : chosenHighDegCount G d < d)
    {i : Fin (d + 1)} (hi : chosenHighDegCount G d ≤ i.val) :
    (randomColMeasure G d).real
        {ω | ((coloringOfAssign ω i).card : ℝ) <
          (Fintype.card V : ℝ) / (5 * ((d - chosenHighDegCount G d : ℕ) : ℝ))} ≤
      Real.exp (-(Fintype.card V : ℝ) / (400 * ((d - chosenHighDegCount G d : ℕ) : ℝ))) := by
  set n := Fintype.card V
  set ℓ := chosenHighDegCount G d
  set d' := d - ℓ
  set V' := randomColSubset G d
  set q := randomColWeight d ℓ i
  have hd'_ge1 : 1 ≤ d' := by omega
  have hd'_pos : (0 : ℝ) < (d' : ℝ) := Nat.cast_pos.mpr hd'_ge1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hℓ_le_d : ℓ ≤ d := chosenHighDegCount_le G d
  have hV'_ge_19 : 19 * (n : ℝ) / 20 ≤ (V'.card : ℝ) := by
    have hdn : d ≤ n := by omega
    have h1 : (n : ℝ) - (d : ℝ) ≤ (V'.card : ℝ) := by
      have hcard : ((n - d : ℕ) : ℝ) ≤ (V'.card : ℝ) :=
        by exact_mod_cast card_randomColSubset_ge G d
      rwa [Nat.cast_sub hdn] at hcard
    have h2 : 20 * (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast hV20
    linarith
  have hq_ge : 1 / (4 * (d' : ℝ)) ≤ q := randomColWeight_ge_one_div_four_mul_sub hℓ_lt hi
  let f_ind : Fin (d + 1) → ℝ := fun c ↦ if c = i then 1 else 0
  let X : V → (V → Fin (d + 1)) → ℝ := fun v ω ↦ f_ind (ω v)
  have hindep_X : ProbabilityTheory.iIndepFun X (randomColMeasure G d) :=
    (iIndepFun_randomColMeasure G d).comp (fun _ ↦ f_ind) (fun _ ↦ measurable_of_finite _)
  have hX_meas : ∀ v ∈ V', AEMeasurable (X v) (randomColMeasure G d) := fun v _ ↦
    ((Measurable.of_discrete (f := f_ind)).comp (measurable_pi_apply v)).aemeasurable
  have hX_01 : ∀ v ∈ V', ∀ᵐ ω ∂(randomColMeasure G d), X v ω ∈ Set.Icc (0 : ℝ) 1 :=
    fun v _ ↦ Filter.Eventually.of_forall fun ω ↦ by
      dsimp [X, f_ind]; split_ifs <;> constructor <;> norm_num
  have hX_int : ∀ v ∈ V', ∫ ω, X v ω ∂(randomColMeasure G d) = q := fun v hv ↦ by
    have hpres : MeasurePreserving (fun ω : V → Fin (d + 1) ↦ ω v)
        (randomColMeasure G d) (randomColCoordMeasure G d v) := by
      rw [randomColMeasure_def]
      exact MeasureTheory.measurePreserving_eval (randomColCoordMeasure G d) v
    have hmap : ∫ ω, X v ω ∂(randomColMeasure G d) =
        ∫ c, f_ind c ∂(randomColCoordMeasure G d v) := by
      rw [← hpres.map_eq, MeasureTheory.integral_map (measurable_pi_apply v).aemeasurable
        (Measurable.of_discrete (f := f_ind)).aestronglyMeasurable]
    rw [hmap]
    have hv_not : v ∉ chosenHighDegList G d := (mem_randomColSubset_iff G).mp hv
    rw [randomColCoordMeasure_of_notMem G d hv_not]
    have hint_fin : ∫ c, f_ind c ∂(randomColPMF d ℓ hℓ_le_d).toMeasure =
        ∑ c : Fin (d + 1), (randomColPMF d ℓ hℓ_le_d).toMeasure.real {c} * f_ind c := by
      rw [MeasureTheory.integral_fintype MeasureTheory.Integrable.of_finite]
      exact Finset.sum_congr rfl fun c _ ↦ by rw [smul_eq_mul]
    rw [hint_fin, Finset.sum_eq_single i]
    · simp [f_ind, randomColPMF_real_singleton d ℓ hℓ_le_d i, q]
    · intro c _ hci; simp [f_ind, hci]
    · exact fun hi' ↦ (hi' (Finset.mem_univ i)).elim
  have hsum_int : ∑ v ∈ V', ∫ ω, X v ω ∂(randomColMeasure G d) = (V'.card : ℝ) * q := by
    rw [Finset.sum_congr rfl hX_int, Finset.sum_const, nsmul_eq_mul]
  let m : ℝ := (V'.card : ℝ) * q
  have hm_ge : (19 : ℝ) * (n : ℝ) / (80 * (d' : ℝ)) ≤ m := by
    calc (19 : ℝ) * (n : ℝ) / (80 * (d' : ℝ))
        = (19 * (n : ℝ) / 20) * (1 / (4 * (d' : ℝ))) := by ring
      _ ≤ (V'.card : ℝ) * q := mul_le_mul hV'_ge_19 hq_ge (by positivity) (by positivity)
  have hm_pos : 0 < m := lt_of_lt_of_le (by positivity) hm_ge
  let δ : ℝ := 1 - (n : ℝ) / (5 * (d' : ℝ) * m)
  have hδ_ge : (3 : ℝ) / 19 ≤ δ := by
    have hfrac : (n : ℝ) / (5 * (d' : ℝ) * m) ≤ 16 / 19 := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : (n : ℝ) / (5 * (d' : ℝ)) ≤ (16 / 19) * m := by
        calc (n : ℝ) / (5 * (d' : ℝ))
            = (16 / 19) * (19 * (n : ℝ) / (80 * (d' : ℝ))) := by ring
          _ ≤ (16 / 19) * m := mul_le_mul_of_nonneg_left hm_ge (by norm_num)
      linarith [show (16 : ℝ) / 19 * (5 * (d' : ℝ) * m) = 5 * (d' : ℝ) * ((16 / 19) * m) by ring,
        (div_le_iff₀ (by positivity : (0 : ℝ) < 5 * (d' : ℝ))).mp h1]
    dsimp [δ]; linarith
  have hδ_nonneg : 0 ≤ δ := by linarith
  have h1_sub_δ : (1 - δ) * m = (n : ℝ) / (5 * (d' : ℝ)) := by
    dsimp [δ]
    calc (1 - (1 - (n : ℝ) / (5 * (d' : ℝ) * m))) * m
        = ((n : ℝ) / (5 * (d' : ℝ) * m)) * m := by ring
      _ = (n : ℝ) / (5 * (d' : ℝ)) := by field_simp [hd'_pos.ne', hm_pos.ne']
  have hsub_ev : {ω : V → Fin (d + 1) |
      ((coloringOfAssign ω i).card : ℝ) < (n : ℝ) / (5 * (d' : ℝ))} ⊆
      {ω : V → Fin (d + 1) | ∑ v ∈ V', X v ω ≤ (1 - δ) * m} :=
    fun ω hω ↦ by
      rw [h1_sub_δ]
      have hsum_le_card : (∑ v ∈ V', X v ω) ≤ ((coloringOfAssign ω i).card : ℝ) := by
        have h1 : (∑ v ∈ V', X v ω) = ((V'.filter (fun v ↦ ω v = i)).card : ℝ) := by
          simp [X, f_ind]
        rw [h1]
        exact Nat.cast_le.mpr (Finset.card_le_card fun v hv ↦
          mem_coloringOfAssign_iff.mpr (Finset.mem_filter.mp hv).2)
      exact hsum_le_card.trans hω.le
  have hchernoff :=
    hindep_X.measureReal_sum_le_one_sub_mul_le_exp (s := V') hX_meas hX_01 hδ_nonneg
  rw [hsum_int] at hchernoff
  refine (MeasureTheory.measureReal_mono hsub_ev).trans (hchernoff.trans (Real.exp_le_exp.mpr ?_))
  have hm_δ2 : (n : ℝ) / (200 * (d' : ℝ)) ≤ m * δ ^ 2 := by
    have hδ2 : (9 : ℝ) / 361 ≤ δ ^ 2 := by nlinarith
    have hnum : (n : ℝ) / (200 * (d' : ℝ)) ≤
        (19 : ℝ) * (n : ℝ) / (80 * (d' : ℝ)) * ((9 : ℝ) / 361) := by
      have hpos : 0 ≤ (n : ℝ) / (d' : ℝ) := div_nonneg hn_pos.le hd'_pos.le
      rw [show (n : ℝ) / (200 * (d' : ℝ)) = (1 / 200) * ((n : ℝ) / (d' : ℝ)) by ring,
        show (19 : ℝ) * (n : ℝ) / (80 * (d' : ℝ)) * ((9 : ℝ) / 361) =
          (9 / 1520) * ((n : ℝ) / (d' : ℝ)) by ring]
      nlinarith
    exact hnum.trans (mul_le_mul hm_ge hδ2 (by positivity) hm_pos.le)
  have hdiv2 : (n : ℝ) / (400 * (d' : ℝ)) ≤ m * δ ^ 2 / 2 := by
    rw [show (n : ℝ) / (400 * (d' : ℝ)) = ((n : ℝ) / (200 * (d' : ℝ))) / 2 by ring]
    exact div_le_div_of_nonneg_right hm_δ2 zero_le_two
  linarith [show -((V'.card : ℝ) * q) * δ ^ 2 / 2 = -(m * δ ^ 2 / 2) by ring,
    show -(n : ℝ) / (400 * (d' : ℝ)) = -((n : ℝ) / (400 * (d' : ℝ))) by ring]

end SmallClassChernoff

/-! ### 3. Conditional distribution on $V'$ and three-stage uniform subset coupling -/

section ConditionalSamplingCoupling

private lemma prod_coordMeasure_inter_subset_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} {i j : Fin (d + 1)} (hij : i ≠ j)
    {X Y : Finset V} (hX : X ⊆ randomColSubset G d) (hY : Y ⊆ randomColSubset G d)
    (hXY : Disjoint X Y) :
    ∑ ω ∈ Finset.univ.filter (fun ω : V → Fin (d + 1) ↦
        coloringOfAssign ω i ∩ randomColSubset G d = X ∧
          coloringOfAssign ω j ∩ randomColSubset G d = Y),
        ∏ v : V, (randomColCoordMeasure G d v).real ({ω v} : Set (Fin (d + 1))) =
      randomColWeight d (chosenHighDegCount G d) i ^ X.card *
        randomColWeight d (chosenHighDegCount G d) j ^ Y.card *
        (1 - randomColWeight d (chosenHighDegCount G d) i -
          randomColWeight d (chosenHighDegCount G d) j) ^
            ((randomColSubset G d).card - X.card - Y.card) := by
  set ℓ := chosenHighDegCount G d
  set V' := randomColSubset G d
  have hℓ_le_d : ℓ ≤ d := chosenHighDegCount_le G d
  let f : V → Fin (d + 1) → ℝ := fun v c ↦
    (randomColCoordMeasure G d v).real ({c} : Set (Fin (d + 1)))
  let allowed : V → Finset (Fin (d + 1)) := fun v ↦
    if v ∈ X then {i}
    else if v ∈ Y then {j}
    else if v ∈ V' then (Finset.univ.erase i).erase j
    else Finset.univ
  have hfilter_eq : Finset.univ.filter (fun ω : V → Fin (d + 1) ↦
        coloringOfAssign ω i ∩ V' = X ∧ coloringOfAssign ω j ∩ V' = Y) =
      Fintype.piFinset allowed := by
    ext ω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · rintro ⟨hiX, hjY⟩ v
      dsimp only [allowed]
      split_ifs with hvX hvY hvV'
      · rw [← hiX, Finset.mem_inter, mem_coloringOfAssign_iff] at hvX
        simp [hvX.1]
      · rw [← hjY, Finset.mem_inter, mem_coloringOfAssign_iff] at hvY
        simp [hvY.1]
      · simp only [Finset.mem_erase, Finset.mem_univ, and_true]
        refine ⟨fun h ↦ hvY ?_, fun h ↦ hvX ?_⟩
        · rw [← hjY, Finset.mem_inter, mem_coloringOfAssign_iff]; exact ⟨h, hvV'⟩
        · rw [← hiX, Finset.mem_inter, mem_coloringOfAssign_iff]; exact ⟨h, hvV'⟩
      · exact Finset.mem_univ _
    · intro hall
      constructor
      · ext v
        simp only [Finset.mem_inter, mem_coloringOfAssign_iff]
        have hv := hall v
        dsimp only [allowed] at hv
        by_cases hvX : v ∈ X
        · simp only [hvX, ↓reduceIte, Finset.mem_singleton] at hv
          exact iff_of_true ⟨hv, hX hvX⟩ hvX
        · by_cases hvY : v ∈ Y
          · simp only [hvX, hvY, ↓reduceIte, Finset.mem_singleton] at hv
            exact iff_of_false (fun h ↦ hij (h.1.symm.trans hv)) hvX
          · by_cases hvV' : v ∈ V'
            · simp only [hvX, hvY, hvV', ↓reduceIte, Finset.mem_erase, Finset.mem_univ,
                and_true] at hv
              exact iff_of_false (fun h ↦ hv.2 h.1) hvX
            · exact iff_of_false (fun h ↦ hvV' h.2) hvX
      · ext v
        simp only [Finset.mem_inter, mem_coloringOfAssign_iff]
        have hv := hall v
        dsimp only [allowed] at hv
        by_cases hvX : v ∈ X
        · simp only [hvX, ↓reduceIte, Finset.mem_singleton] at hv
          exact iff_of_false (fun h ↦ hij (hv.symm.trans h.1)) (Finset.disjoint_left.mp hXY hvX)
        · by_cases hvY : v ∈ Y
          · simp only [hvX, hvY, ↓reduceIte, Finset.mem_singleton] at hv
            exact iff_of_true ⟨hv, hY hvY⟩ hvY
          · by_cases hvV' : v ∈ V'
            · simp only [hvX, hvY, hvV', ↓reduceIte, Finset.mem_erase, Finset.mem_univ,
                and_true] at hv
              exact iff_of_false (fun h ↦ hv.1 h.1) hvY
            · exact iff_of_false (fun h ↦ hvV' h.2) hvY
  have hsum_pi : (∑ ω ∈ Fintype.piFinset allowed, ∏ v : V, f v (ω v)) =
      ∏ v : V, ∑ c ∈ allowed v, f v c := by
    have h1 : (∑ ω ∈ Fintype.piFinset allowed, ∏ v : V, f v (ω v)) =
        ∑ ω : V → Fin (d + 1), ∏ v : V, if ω v ∈ allowed v then f v (ω v) else 0 := by
      rw [← Finset.sum_subset (Finset.subset_univ (Fintype.piFinset allowed)) fun ω _ hω ↦ ?_]
      · exact Finset.sum_congr rfl fun ω hω ↦ Finset.prod_congr rfl fun v _ ↦
          (ite_eq_left_iff.mpr fun h ↦ (h (Fintype.mem_piFinset.mp hω v)).elim).symm
      · have hex : ∃ v : V, ω v ∉ allowed v := by
          by_contra hall; push Not at hall
          exact hω (Fintype.mem_piFinset.mpr hall)
        obtain ⟨v, hv⟩ := hex
        exact Finset.prod_eq_zero (Finset.mem_univ v) (by simp [hv])
    rw [h1, (Fintype.prod_sum (fun v c ↦ if c ∈ allowed v then f v c else 0)).symm]
    exact Finset.prod_congr rfl fun v _ ↦ by rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.univ_inter]
  rw [hfilter_eq, hsum_pi]
  have hf_V' : ∀ v ∈ V', ∀ c : Fin (d + 1), f v c = randomColWeight d ℓ c := fun v hv c ↦ by
    dsimp only [f]
    rw [randomColCoordMeasure_of_notMem G d ((mem_randomColSubset_iff G).mp hv)]
    exact randomColPMF_real_singleton d ℓ hℓ_le_d c
  have hcompl_one : ∏ v ∈ V'ᶜ, ∑ c ∈ allowed v, f v c = 1 := by
    refine Finset.prod_eq_one fun v hv ↦ ?_
    have hv_not : v ∉ V' := Finset.mem_compl.mp hv
    have hvX : v ∉ X := fun h ↦ hv_not (hX h)
    have hvY : v ∉ Y := fun h ↦ hv_not (hY h)
    have hall_v : allowed v = Finset.univ := by simp [allowed, hv_not, hvX, hvY]
    rw [hall_v]
    have hun : (Set.univ : Set (Fin (d + 1))) =
        ⋃ c ∈ (Finset.univ : Finset (Fin (d + 1))), ({c} : Set (Fin (d + 1))) := by ext c; simp
    have hdisj : (↑(Finset.univ : Finset (Fin (d + 1))) : Set (Fin (d + 1))).PairwiseDisjoint
        (fun c ↦ ({c} : Set (Fin (d + 1)))) := fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne
    change ∑ c ∈ Finset.univ, (randomColCoordMeasure G d v).real ({c} : Set (Fin (d + 1))) = 1
    rw [← MeasureTheory.measureReal_biUnion_finset hdisj (fun c _ ↦ measurableSet_singleton c),
      ← hun, MeasureTheory.probReal_univ]
  rw [← Finset.prod_mul_prod_compl (s := V'), hcompl_one, mul_one]
  let Z : Finset V := (V' \ X) \ Y
  have hZ_sub : Z ⊆ V' := Finset.sdiff_subset.trans Finset.sdiff_subset
  have hZ_card : Z.card = V'.card - X.card - Y.card := by
    have hYsub : Y ⊆ V' \ X := fun v hvY ↦
      Finset.mem_sdiff.mpr ⟨hY hvY, Finset.disjoint_right.mp hXY hvY⟩
    rw [Finset.card_sdiff_of_subset hYsub, Finset.card_sdiff_of_subset hX]
  have hpart_V' : V' = X ∪ Y ∪ Z := by
    ext v; simp only [Z, Finset.mem_union, Finset.mem_sdiff]
    exact ⟨fun hv ↦ by by_cases hvX : v ∈ X <;> by_cases hvY : v ∈ Y <;> tauto,
      fun h ↦ h.elim (fun h1 ↦ h1.elim (fun hvX ↦ hX hvX) (fun hvY ↦ hY hvY))
        (fun h2 ↦ h2.1.1)⟩
  have hdisj_XZ : Disjoint X Z := Finset.disjoint_left.mpr fun _ hvX hvZ ↦
    (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hvZ).1).2 hvX
  have hdisj_YZ : Disjoint Y Z := Finset.disjoint_left.mpr fun _ hvY hvZ ↦
    (Finset.mem_sdiff.mp hvZ).2 hvY
  have hsum_Z : ∑ c ∈ (Finset.univ.erase i).erase j, randomColWeight d ℓ c =
      1 - randomColWeight d ℓ i - randomColWeight d ℓ j := by
    have htot := sum_randomColWeight_eq_one hℓ_le_d
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)] at htot
    linarith
  have hprod_split : ∏ v ∈ V', ∑ c ∈ allowed v, f v c =
      (∏ v ∈ X, ∑ c ∈ allowed v, f v c) * (∏ v ∈ Y, ∑ c ∈ allowed v, f v c) *
        (∏ v ∈ Z, ∑ c ∈ allowed v, f v c) := by
    rw [hpart_V', Finset.prod_union (Finset.disjoint_union_left.mpr ⟨hdisj_XZ, hdisj_YZ⟩),
      Finset.prod_union hXY]
  have hpX : ∏ v ∈ X, ∑ c ∈ allowed v, f v c = randomColWeight d ℓ i ^ X.card := by
    have hterm : ∀ v ∈ X, ∑ c ∈ allowed v, f v c = randomColWeight d ℓ i := fun v hv ↦ by
      simp [allowed, hv, hf_V' v (hX hv)]
    rw [Finset.prod_congr rfl hterm, Finset.prod_const]
  have hpY : ∏ v ∈ Y, ∑ c ∈ allowed v, f v c = randomColWeight d ℓ j ^ Y.card := by
    have hterm : ∀ v ∈ Y, ∑ c ∈ allowed v, f v c = randomColWeight d ℓ j := fun v hv ↦ by
      simp [allowed, hv, Finset.disjoint_right.mp hXY hv, hf_V' v (hY hv)]
    rw [Finset.prod_congr rfl hterm, Finset.prod_const]
  have hpZ : ∏ v ∈ Z, ∑ c ∈ allowed v, f v c =
      (1 - randomColWeight d ℓ i - randomColWeight d ℓ j) ^ Z.card := by
    have hterm : ∀ v ∈ Z, ∑ c ∈ allowed v, f v c =
        1 - randomColWeight d ℓ i - randomColWeight d ℓ j := fun v hv ↦ by
      have hvX : v ∉ X := Finset.disjoint_right.mp hdisj_XZ hv
      have hvY : v ∉ Y := Finset.disjoint_right.mp hdisj_YZ hv
      have hvV' : v ∈ V' := hZ_sub hv
      have hall : allowed v = (Finset.univ.erase i).erase j := by simp [allowed, hvX, hvY, hvV']
      rw [hall, Finset.sum_congr rfl fun c _ ↦ hf_V' v hvV' c, hsum_Z]
    rw [Finset.prod_congr rfl hterm, Finset.prod_const]
  rw [hprod_split, hpX, hpY, hpZ, hZ_card]

/-- Binomial-ratio exponential upper bound for hypergeometric subset avoidance: when
$s \le n' - K$ and $y_0 \le n' - K$, we have
$\binom{n' - K - s}{y_0} / \binom{n' - K}{y_0} \le \exp(-s y_0 / n')$. -/
theorem choose_sdiff_div_choose_le_exp {n' K s y₀ : ℕ}
    (hs : s ≤ n' - K) (hy₀ : y₀ ≤ n' - K) :
    ((n' - K - s).choose y₀ : ℝ) / ((n' - K).choose y₀ : ℝ) ≤
      Real.exp (-(s : ℝ) * (y₀ : ℝ) / (n' : ℝ)) := by
  by_cases hy0 : y₀ = 0
  · subst hy0; simp
  · by_cases hsy : n' - K - s < y₀
    · rw [Nat.choose_eq_zero_of_lt hsy, Nat.cast_zero, zero_div]
      exact (Real.exp_pos _).le
    · push Not at hsy
      let M := n' - K
      have hdesc : ∀ a : ℕ, y₀ ≤ a →
          ((y₀.factorial : ℕ) : ℝ) * (a.choose y₀ : ℝ) =
            ∏ t ∈ Finset.range y₀, ((a : ℝ) - (t : ℝ)) := fun a ha ↦ by
        have h1 : ((a.descFactorial y₀ : ℕ) : ℝ) =
            ∏ t ∈ Finset.range y₀, ((a : ℝ) - (t : ℝ)) := by
          rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
          exact Finset.prod_congr rfl fun t ht ↦
            Nat.cast_sub ((Finset.mem_range.mp ht).le.trans ha)
        rw [← h1]; exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose a y₀).symm
      have hfac_ne : ((y₀.factorial : ℕ) : ℝ) ≠ 0 :=
        (Nat.cast_pos.mpr (Nat.factorial_pos y₀)).ne'
      have hprod_eq : ((M - s).choose y₀ : ℝ) / (M.choose y₀ : ℝ) =
          ∏ t ∈ Finset.range y₀, (1 - (s : ℝ) / ((M : ℝ) - (t : ℝ))) := by
        rw [← mul_div_mul_left _ _ hfac_ne, hdesc (M - s) hsy, hdesc M hy₀,
          ← Finset.prod_div_distrib]
        refine Finset.prod_congr rfl fun t ht ↦ ?_
        have hMt : (0 : ℝ) < (M : ℝ) - (t : ℝ) := by
          have hlt : (t : ℝ) < (M : ℝ) := by
            exact_mod_cast (Finset.mem_range.mp ht).trans_le hy₀
          linarith
        rw [Nat.cast_sub hs]
        field_simp [hMt.ne']
        ring
      rw [hprod_eq]
      have hterm_le : ∀ t ∈ Finset.range y₀,
          1 - (s : ℝ) / ((M : ℝ) - (t : ℝ)) ≤ Real.exp (-(s : ℝ) / (n' : ℝ)) := fun t ht ↦ by
        have hMt_pos : (0 : ℝ) < (M : ℝ) - (t : ℝ) := by
          have hlt : (t : ℝ) < (M : ℝ) := by
            exact_mod_cast (Finset.mem_range.mp ht).trans_le hy₀
          linarith
        have hMt_le : (M : ℝ) - (t : ℝ) ≤ (n' : ℝ) := by
          have hle : (M : ℝ) ≤ (n' : ℝ) := by exact_mod_cast Nat.sub_le n' K
          linarith [Nat.cast_nonneg (α := ℝ) t]
        have hfrac_ge : (s : ℝ) / (n' : ℝ) ≤ (s : ℝ) / ((M : ℝ) - (t : ℝ)) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg s) hMt_pos hMt_le
        have hexp := Real.add_one_le_exp (-(s : ℝ) / (n' : ℝ))
        linarith [show -(s : ℝ) / (n' : ℝ) = -((s : ℝ) / (n' : ℝ)) by ring]
      have hterm_nn : ∀ t ∈ Finset.range y₀,
          0 ≤ 1 - (s : ℝ) / ((M : ℝ) - (t : ℝ)) := fun t ht ↦ by
        have ht_lt_y : t < y₀ := Finset.mem_range.mp ht
        have hs_le_Mt : s ≤ M - t := by omega
        have hMt_pos : (0 : ℝ) < (M : ℝ) - (t : ℝ) := by
          have hlt : (t : ℝ) < (M : ℝ) := by exact_mod_cast ht_lt_y.trans_le hy₀
          linarith
        have hs_r : (s : ℝ) ≤ (M : ℝ) - (t : ℝ) := by
          have h1 : (s : ℝ) ≤ ((M - t : ℕ) : ℝ) := by exact_mod_cast hs_le_Mt
          rwa [Nat.cast_sub (ht_lt_y.trans_le hy₀).le] at h1
        linarith [(div_le_one hMt_pos).mpr hs_r]
      calc ∏ t ∈ Finset.range y₀, (1 - (s : ℝ) / ((M : ℝ) - (t : ℝ)))
          ≤ ∏ _t ∈ Finset.range y₀, Real.exp (-(s : ℝ) / (n' : ℝ)) := by
            have hprod : ∀ (S : Finset ℕ), S ⊆ Finset.range y₀ →
                ∏ t ∈ S, (1 - (s : ℝ) / ((M : ℝ) - (t : ℝ))) ≤
                  ∏ _t ∈ S, Real.exp (-(s : ℝ) / (n' : ℝ)) := by
              intro S
              induction S using Finset.induction_on with
              | empty => intro _; simp
              | insert a S ha ih =>
                intro hsub
                rw [Finset.prod_insert ha, Finset.prod_insert ha]
                have ha_mem : a ∈ Finset.range y₀ := hsub (Finset.mem_insert_self a S)
                have hS_sub : S ⊆ Finset.range y₀ :=
                  (Finset.subset_insert a S).trans hsub
                exact mul_le_mul (hterm_le a ha_mem) (ih hS_sub)
                  (Finset.prod_nonneg fun t ht ↦ hterm_nn t (hS_sub ht)) (Real.exp_pos _).le
            exact hprod (Finset.range y₀) Finset.Subset.rfl
        _ = Real.exp (-(s : ℝ) * (y₀ : ℝ) / (n' : ℝ)) := by
            rw [Finset.prod_const, Finset.card_range, ← Real.exp_nat_mul]
            congr 1; ring

private lemma minDegree_induce_randomColSubset_ge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hminG : d ≤ G.minDegree)
    (hV'ne : (randomColSubset G d).Nonempty) :
    d - chosenHighDegCount G d ≤ (G.induce (randomColSubset G d : Set V)).minDegree := by
  set V' := randomColSubset G d
  let G' : SimpleGraph ↥V' := G.induce (V' : Set V)
  have : Nonempty ↥V' := hV'ne.to_subtype
  refine G'.le_minDegree_of_forall_le_degree (d - chosenHighDegCount G d) fun v ↦ ?_
  rw [← G'.card_neighborFinset_eq_degree]
  have hsub : (G.neighborFinset v.1) ∩ V' ⊆
      (G'.neighborFinset v).map ⟨Subtype.val, Subtype.val_injective⟩ := fun w hw ↦ by
    rcases Finset.mem_inter.mp hw with ⟨hwN, hwV'⟩
    exact Finset.mem_map.mpr ⟨⟨w, hwV'⟩, (G'.mem_neighborFinset v ⟨w, hwV'⟩).mpr
      ((G.mem_neighborFinset v.1 w).mp hwN), rfl⟩
  have hsplit : (G.neighborFinset v.1).card ≤
      ((G.neighborFinset v.1) ∩ V').card + chosenHighDegCount G d := by
    have hsub2 : G.neighborFinset v.1 ⊆
        (G.neighborFinset v.1 ∩ V') ∪ (chosenHighDegList G d).toFinset := fun w hw ↦ by
      by_cases hwL : w ∈ chosenHighDegList G d
      · exact Finset.mem_union_right _ (List.mem_toFinset.mpr hwL)
      · exact Finset.mem_union_left _
          (Finset.mem_inter.mpr ⟨hw, (mem_randomColSubset_iff G).mpr hwL⟩)
    have hcard_L : (chosenHighDegList G d).toFinset.card = chosenHighDegCount G d := by
      rw [List.card_toFinset, (chosenHighDegList_nodup G d).dedup, chosenHighDegList_length]
    have h1 := (Finset.card_le_card hsub2).trans (Finset.card_union_le _ _)
    omega
  have hdeg_v : d ≤ (G.neighborFinset v.1).card := by
    rw [G.card_neighborFinset_eq_degree]
    exact hminG.trans (G.minDegree_le_degree v.1)
  have hle := Finset.card_le_card hsub
  rw [Finset.card_map] at hle
  omega

private lemma measureReal_inter_sizes_and_no_edge_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d x₀ y₀ : ℕ}
    {i j : Fin (d + 1)} (hij : i ≠ j) {B : ℝ}
    (hB : (((((randomColSubset G d).powersetCard x₀ ×ˢ
        (randomColSubset G d).powersetCard y₀).filter fun p ↦ Disjoint p.1 p.2).filter
          fun p ↦ ¬ ∃ u ∈ p.1, ∃ v ∈ p.2, G.Adj u v).card : ℝ) ≤
      B * ((((randomColSubset G d).powersetCard x₀ ×ˢ
        (randomColSubset G d).powersetCard y₀).filter fun p ↦ Disjoint p.1 p.2).card : ℝ)) :
    (randomColMeasure G d).real {ω |
      (coloringOfAssign ω i ∩ randomColSubset G d).card = x₀ ∧
        (coloringOfAssign ω j ∩ randomColSubset G d).card = y₀ ∧
        ¬ ∃ u ∈ coloringOfAssign ω i, ∃ v ∈ coloringOfAssign ω j, G.Adj u v} ≤
      B * (randomColMeasure G d).real {ω |
        (coloringOfAssign ω i ∩ randomColSubset G d).card = x₀ ∧
          (coloringOfAssign ω j ∩ randomColSubset G d).card = y₀} := by
  set ℓ := chosenHighDegCount G d
  set V' := randomColSubset G d
  let W : Finset (Finset V × Finset V) :=
    (V'.powersetCard x₀ ×ˢ V'.powersetCard y₀).filter fun p ↦ Disjoint p.1 p.2
  let Wbad : Finset (Finset V × Finset V) :=
    W.filter fun p ↦ ¬ ∃ u ∈ p.1, ∃ v ∈ p.2, G.Adj u v
  let wConst : ℝ :=
    randomColWeight d ℓ i ^ x₀ * randomColWeight d ℓ j ^ y₀ *
      (1 - randomColWeight d ℓ i - randomColWeight d ℓ j) ^ (V'.card - x₀ - y₀)
  have hwConst_nn : 0 ≤ wConst := by
    have hqi : 0 ≤ randomColWeight d ℓ i := randomColWeight_nonneg (chosenHighDegCount_le G d) i
    have hqj : 0 ≤ randomColWeight d ℓ j := randomColWeight_nonneg (chosenHighDegCount_le G d) j
    have hsum_ij : randomColWeight d ℓ i + randomColWeight d ℓ j ≤ 1 := by
      have htot := sum_randomColWeight_eq_one (chosenHighDegCount_le G d)
      have hpair : randomColWeight d ℓ i + randomColWeight d ℓ j ≤
          ∑ c : Fin (d + 1), randomColWeight d ℓ c := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
        linarith [Finset.sum_nonneg fun c (_ : c ∈ (Finset.univ.erase i).erase j) ↦
          randomColWeight_nonneg (chosenHighDegCount_le G d) c]
      linarith
    have h1 : 0 ≤ 1 - randomColWeight d ℓ i - randomColWeight d ℓ j := by linarith
    dsimp [wConst]; positivity
  have hsum_pair : ∀ (S : Finset (Finset V × Finset V)), S ⊆ W →
      (∑ p ∈ S, ∑ ω ∈ Finset.univ.filter (fun ω : V → Fin (d + 1) ↦
          coloringOfAssign ω i ∩ V' = p.1 ∧ coloringOfAssign ω j ∩ V' = p.2),
          ∏ v : V, (randomColCoordMeasure G d v).real ({ω v} : Set (Fin (d + 1)))) =
        (S.card : ℝ) * wConst := fun S hS ↦ by
    have hterm : ∀ p ∈ S,
        ∑ ω ∈ Finset.univ.filter (fun ω : V → Fin (d + 1) ↦
            coloringOfAssign ω i ∩ V' = p.1 ∧ coloringOfAssign ω j ∩ V' = p.2),
            ∏ v : V, (randomColCoordMeasure G d v).real ({ω v} : Set (Fin (d + 1))) = wConst :=
      fun p hp ↦ by
        rcases Finset.mem_filter.mp (hS hp) with ⟨hpP, hdisj⟩
        rcases Finset.mem_product.mp hpP with ⟨hp1, hp2⟩
        rcases Finset.mem_powersetCard.mp hp1 with ⟨hXsub, hXcard⟩
        rcases Finset.mem_powersetCard.mp hp2 with ⟨hYsub, hYcard⟩
        rw [prod_coordMeasure_inter_subset_eq G hij hXsub hYsub hdisj, hXcard, hYcard]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  have hprob_of_pred : ∀ (Q : Finset V × Finset V → Prop) [DecidablePred Q],
      (randomColMeasure G d).real {ω |
        (coloringOfAssign ω i ∩ V').card = x₀ ∧ (coloringOfAssign ω j ∩ V').card = y₀ ∧
          Q (coloringOfAssign ω i ∩ V', coloringOfAssign ω j ∩ V')} =
        ((W.filter Q).card : ℝ) * wConst := fun Q _ ↦ by
    rw [randomColMeasure_real_setOf]
    rw [← Finset.sum_fiberwise_of_maps_to
      (t := W.filter Q) (g := fun ω : V → Fin (d + 1) ↦
        (coloringOfAssign ω i ∩ V', coloringOfAssign ω j ∩ V'))
      fun ω hω ↦ by
        rcases Finset.mem_filter.mp hω with ⟨-, hx, hy, hQ⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hx⟩,
            Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hy⟩⟩,
          Finset.disjoint_left.mpr fun _ hv1 hv2 ↦
            hij ((mem_coloringOfAssign_iff.mp (Finset.mem_inter.mp hv1).1).symm.trans
              (mem_coloringOfAssign_iff.mp (Finset.mem_inter.mp hv2).1))⟩, hQ⟩]
    refine (Finset.sum_congr rfl fun p hp ↦ ?_).trans
      (hsum_pair (W.filter Q) (Finset.filter_subset _ _))
    congr 1; ext ω
    rcases Finset.mem_filter.mp hp with ⟨hpW, hpQ⟩
    rcases Finset.mem_product.mp (Finset.mem_filter.mp hpW).1 with ⟨hp1, hp2⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.ext_iff]
    exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦
      ⟨⟨h1 ▸ (Finset.mem_powersetCard.mp hp1).2, h2 ▸ (Finset.mem_powersetCard.mp hp2).2,
        h1.symm ▸ h2.symm ▸ hpQ⟩, h1, h2⟩⟩
  have hprob_all : (randomColMeasure G d).real {ω |
      (coloringOfAssign ω i ∩ V').card = x₀ ∧ (coloringOfAssign ω j ∩ V').card = y₀} =
      (W.card : ℝ) * wConst := by
    have h := hprob_of_pred (fun _ ↦ True)
    simpa only [and_true, Finset.filter_true] using h
  have hprob_bad_le : (randomColMeasure G d).real {ω |
      (coloringOfAssign ω i ∩ V').card = x₀ ∧ (coloringOfAssign ω j ∩ V').card = y₀ ∧
        ¬ ∃ u ∈ coloringOfAssign ω i, ∃ v ∈ coloringOfAssign ω j, G.Adj u v} ≤
      (Wbad.card : ℝ) * wConst := by
    have hmono : (randomColMeasure G d).real {ω |
        (coloringOfAssign ω i ∩ V').card = x₀ ∧ (coloringOfAssign ω j ∩ V').card = y₀ ∧
          ¬ ∃ u ∈ coloringOfAssign ω i, ∃ v ∈ coloringOfAssign ω j, G.Adj u v} ≤
        (randomColMeasure G d).real {ω |
          (coloringOfAssign ω i ∩ V').card = x₀ ∧ (coloringOfAssign ω j ∩ V').card = y₀ ∧
            ¬ ∃ u ∈ coloringOfAssign ω i ∩ V', ∃ v ∈ coloringOfAssign ω j ∩ V', G.Adj u v} :=
      MeasureTheory.measureReal_mono fun ω ⟨hx, hy, hno⟩ ↦ ⟨hx, hy, fun ⟨u, hu, v, hv, hadj⟩ ↦
        hno ⟨u, (Finset.mem_inter.mp hu).1, v, (Finset.mem_inter.mp hv).1, hadj⟩⟩
    exact hmono.trans_eq (hprob_of_pred (fun p ↦ ¬ ∃ u ∈ p.1, ∃ v ∈ p.2, G.Adj u v))
  rw [hprob_all]
  calc (randomColMeasure G d).real {ω |
        (coloringOfAssign ω i ∩ V').card = x₀ ∧ (coloringOfAssign ω j ∩ V').card = y₀ ∧
          ¬ ∃ u ∈ coloringOfAssign ω i, ∃ v ∈ coloringOfAssign ω j, G.Adj u v}
      ≤ (Wbad.card : ℝ) * wConst := hprob_bad_le
    _ ≤ (B * (W.card : ℝ)) * wConst := mul_le_mul_of_nonneg_right hB hwConst_nn
    _ = B * ((W.card : ℝ) * wConst) := mul_assoc _ _ _

private def couplingTriples {V : Type*} [DecidableEq V] (V' : Finset V) (K x₀ y₀ : ℕ) :
    Finset (Finset V × Finset V × Finset V) :=
  (V'.powersetCard K).biUnion fun U ↦
    ((V' \ U).powersetCard y₀).biUnion fun Y ↦
      (((V' \ U) \ Y).powersetCard (x₀ - K)).image fun X' ↦ (U, Y, X')

private lemma card_tripleBiUnion_inner {V : Type*} [DecidableEq V]
    {V' U S : Finset V} {K x₀ y₀ : ℕ} (hUV' : U ⊆ V') (hUcard : U.card = K) (hS : S ⊆ V' \ U) :
    ((S.powersetCard y₀).biUnion fun Y ↦
        (((V' \ U) \ Y).powersetCard (x₀ - K)).image fun X' ↦ (U, Y, X')).card =
      S.card.choose y₀ * (V'.card - K - y₀).choose (x₀ - K) := by
  have hV'U : (V' \ U).card = V'.card - K := by rw [Finset.card_sdiff_of_subset hUV', hUcard]
  rw [Finset.card_biUnion]
  · have hterm : ∀ Y ∈ S.powersetCard y₀,
        ((((V' \ U) \ Y).powersetCard (x₀ - K)).image fun X' ↦ (U, Y, X')).card =
          (V'.card - K - y₀).choose (x₀ - K) := fun Y hY ↦ by
      rcases Finset.mem_powersetCard.mp hY with ⟨hYS, hYcard⟩
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦
        congrArg Prod.snd (congrArg Prod.snd h)), Finset.card_powersetCard,
        Finset.card_sdiff_of_subset (hYS.trans hS), hV'U, hYcard]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard, smul_eq_mul]
  · intro Y₁ _ Y₂ _ hne
    change Disjoint _ _; rw [Finset.disjoint_left]; intro t ht1 ht2
    rcases Finset.mem_image.mp ht1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp ht2 with ⟨_, _, h⟩
    exact hne (congrArg Prod.fst (congrArg Prod.snd h)).symm

private lemma card_tripleBiUnion_outer {V : Type*} [DecidableEq V]
    (Us : Finset (Finset V)) (fS : Finset V → Finset V) (V' : Finset V) (K x₀ y₀ : ℕ) :
    (Us.biUnion fun U ↦ ((fS U).powersetCard y₀).biUnion fun Y ↦
        (((V' \ U) \ Y).powersetCard (x₀ - K)).image fun X' ↦ (U, Y, X')).card =
      ∑ U ∈ Us, (((fS U).powersetCard y₀).biUnion fun Y ↦
        (((V' \ U) \ Y).powersetCard (x₀ - K)).image fun X' ↦ (U, Y, X')).card := by
  refine Finset.card_biUnion fun U₁ _ U₂ _ hne ↦ ?_
  change Disjoint _ _; rw [Finset.disjoint_left]; intro t ht1 ht2
  rcases Finset.mem_biUnion.mp ht1 with ⟨_, -, ht1'⟩
  rcases Finset.mem_image.mp ht1' with ⟨_, -, rfl⟩
  rcases Finset.mem_biUnion.mp ht2 with ⟨_, -, ht2'⟩
  rcases Finset.mem_image.mp ht2' with ⟨_, -, h⟩
  exact hne (congrArg Prod.fst h).symm

private lemma mem_couplingTriples_of_subset {V : Type*} [DecidableEq V]
    {V' X Y U : Finset V} {K x₀ y₀ : ℕ} (hXsub : X ⊆ V') (hXcard : X.card = x₀)
    (hYsub : Y ⊆ V') (hYcard : Y.card = y₀) (hXY : Disjoint X Y)
    (hUX : U ⊆ X) (hUcard : U.card = K) :
    (U, Y, X \ U) ∈ couplingTriples V' K x₀ y₀ := by
  have hUY : Disjoint U Y := Finset.disjoint_of_subset_left hUX hXY
  have hY_mem : Y ∈ (V' \ U).powersetCard y₀ := Finset.mem_powersetCard.mpr
    ⟨fun z hz ↦ Finset.mem_sdiff.mpr ⟨hYsub hz, Finset.disjoint_right.mp hUY hz⟩, hYcard⟩
  have hX'_sub : X \ U ⊆ (V' \ U) \ Y := fun z hz ↦ by
    rcases Finset.mem_sdiff.mp hz with ⟨hzX, hzU⟩
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hXsub hzX, hzU⟩,
      Finset.disjoint_left.mp hXY hzX⟩
  exact Finset.mem_biUnion.mpr ⟨U, Finset.mem_powersetCard.mpr ⟨hUX.trans hXsub, hUcard⟩,
    Finset.mem_biUnion.mpr ⟨Y, hY_mem, Finset.mem_image.mpr
      ⟨X \ U, Finset.mem_powersetCard.mpr
        ⟨hX'_sub, by rw [Finset.card_sdiff_of_subset hUX, hXcard, hUcard]⟩, rfl⟩⟩⟩

private lemma card_couplingTriples_eq_mul_pairs {V : Type*} [DecidableEq V]
    (V' : Finset V) (y₀ : ℕ) {K x₀ : ℕ} (hx₀ : K ≤ x₀) :
    (couplingTriples V' K x₀ y₀).card =
      x₀.choose K *
        (((V'.powersetCard x₀ ×ˢ V'.powersetCard y₀).filter fun p ↦ Disjoint p.1 p.2).card) ∧
    (couplingTriples V' K x₀ y₀).card =
      (V'.powersetCard K).card * (V'.card - K).choose y₀ *
        (V'.card - K - y₀).choose (x₀ - K) := by
  let W := (V'.powersetCard x₀ ×ˢ V'.powersetCard y₀).filter fun p ↦ Disjoint p.1 p.2
  let Tri := couplingTriples V' K x₀ y₀
  refine ⟨?_, ?_⟩
  · have hmap : ∀ p ∈ W,
        (Tri.filter fun t ↦ (t.1 ∪ t.2.2, t.2.1) = p).card = x₀.choose K := fun p hp ↦ by
      rcases Finset.mem_filter.mp hp with ⟨hpP, hpDisj⟩
      rcases Finset.mem_product.mp hpP with ⟨hp1, hp2⟩
      rcases Finset.mem_powersetCard.mp hp1 with ⟨hXsub, hXcard⟩
      rcases Finset.mem_powersetCard.mp hp2 with ⟨hYsub, hYcard⟩
      rw [← hXcard, ← Finset.card_powersetCard]
      refine Finset.card_bij (fun t _ ↦ t.1) (fun t ht ↦ ?_) (fun t₁ ht₁ t₂ ht₂ heq ↦ ?_)
        (fun U hU ↦ ?_)
      · rcases Finset.mem_filter.mp ht with ⟨htTri, ht_eq⟩
        rcases Finset.mem_biUnion.mp htTri with ⟨U, hU, ht1⟩
        rcases Finset.mem_biUnion.mp ht1 with ⟨Y, -, ht2⟩
        rcases Finset.mem_image.mp ht2 with ⟨X', -, rfl⟩
        have h1 : U ∪ X' = p.1 := congrArg Prod.fst ht_eq
        exact Finset.mem_powersetCard.mpr ⟨h1 ▸ Finset.subset_union_left,
          (Finset.mem_powersetCard.mp hU).2⟩
      · rcases Finset.mem_filter.mp ht₁ with ⟨ht₁Tri, ht₁eq⟩
        rcases Finset.mem_filter.mp ht₂ with ⟨ht₂Tri, ht₂eq⟩
        rcases Finset.mem_biUnion.mp ht₁Tri with ⟨U₁, -, hU₁⟩
        rcases Finset.mem_biUnion.mp hU₁ with ⟨Y₁, -, hY₁⟩
        rcases Finset.mem_image.mp hY₁ with ⟨X₁', hX₁', rfl⟩
        rcases Finset.mem_biUnion.mp ht₂Tri with ⟨U₂, -, hU₂⟩
        rcases Finset.mem_biUnion.mp hU₂ with ⟨Y₂, -, hY₂⟩
        rcases Finset.mem_image.mp hY₂ with ⟨X₂', hX₂', rfl⟩
        dsimp only at heq ht₁eq ht₂eq
        have hYeq : Y₁ = Y₂ := (congrArg Prod.snd ht₁eq).trans (congrArg Prod.snd ht₂eq).symm
        have hUX1 : Disjoint U₁ X₁' := Finset.disjoint_left.mpr fun _ hzU hzX ↦
          (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp
            ((Finset.mem_powersetCard.mp hX₁').1 hzX)).1).2 hzU
        have hUX2 : Disjoint U₂ X₂' := Finset.disjoint_left.mpr fun _ hzU hzX ↦
          (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp
            ((Finset.mem_powersetCard.mp hX₂').1 hzX)).1).2 hzU
        have hX'eq : X₁' = X₂' := by
          have h := congrArg (· \ U₁)
            ((congrArg Prod.fst ht₁eq).trans (congrArg Prod.fst ht₂eq).symm)
          rwa [Finset.union_sdiff_cancel_left hUX1, heq, Finset.union_sdiff_cancel_left hUX2] at h
        rw [heq, hYeq, hX'eq]
      · rcases Finset.mem_powersetCard.mp hU with ⟨hUX, hUcard⟩
        exact ⟨(U, p.2, p.1 \ U), Finset.mem_filter.mpr
          ⟨mem_couplingTriples_of_subset hXsub hXcard hYsub hYcard hpDisj hUX hUcard,
            Prod.ext (Finset.union_sdiff_of_subset hUX) rfl⟩, rfl⟩
    have hfib : Tri.card = ∑ p ∈ W, (Tri.filter fun t ↦ (t.1 ∪ t.2.2, t.2.1) = p).card :=
      Finset.card_eq_sum_card_fiberwise fun t ht ↦ by
        rcases Finset.mem_biUnion.mp ht with ⟨U, hU, ht1⟩
        rcases Finset.mem_biUnion.mp ht1 with ⟨Y, hY, ht2⟩
        rcases Finset.mem_image.mp ht2 with ⟨X', hX', rfl⟩
        rcases Finset.mem_powersetCard.mp hU with ⟨hUV', hUcard⟩
        rcases Finset.mem_powersetCard.mp hY with ⟨hYV', hYcard⟩
        rcases Finset.mem_powersetCard.mp hX' with ⟨hX'sub, hX'card⟩
        have hUX' : Disjoint U X' := Finset.disjoint_left.mpr fun _ hzU hzX ↦
          (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hX'sub hzX)).1).2 hzU
        have hXY : Disjoint (U ∪ X') Y := Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_left.mpr fun _ hzU hzY ↦ (Finset.mem_sdiff.mp (hYV' hzY)).2 hzU,
            Finset.disjoint_left.mpr fun _ hzX hzY ↦ (Finset.mem_sdiff.mp (hX'sub hzX)).2 hzY⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr
          ⟨Finset.union_subset hUV' fun _ hz ↦ (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp
            (hX'sub hz)).1).1, by rw [Finset.card_union_of_disjoint hUX', hUcard, hX'card]; omega⟩,
          Finset.mem_powersetCard.mpr ⟨hYV'.trans Finset.sdiff_subset, hYcard⟩⟩, hXY⟩
    rw [hfib, Finset.sum_congr rfl hmap, Finset.sum_const, smul_eq_mul, mul_comm]
  · dsimp only [couplingTriples]
    rw [card_tripleBiUnion_outer (V'.powersetCard K) (fun U ↦ V' \ U) V' K x₀ y₀]
    have h1 : ∀ U ∈ V'.powersetCard K,
        (((V' \ U).powersetCard y₀).biUnion fun Y ↦
          (((V' \ U) \ Y).powersetCard (x₀ - K)).image fun X' ↦ (U, Y, X')).card =
          (V'.card - K).choose y₀ * (V'.card - K - y₀).choose (x₀ - K) := fun U hU ↦ by
      rcases Finset.mem_powersetCard.mp hU with ⟨hUV', hUcard⟩
      rw [card_tripleBiUnion_inner hUV' hUcard Finset.Subset.rfl,
        Finset.card_sdiff_of_subset hUV', hUcard]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_assoc]

private lemma mul_card_bad_pairs_le_couplingTriples_bad {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (V' : Finset V) (K x₀ y₀ : ℕ) :
    x₀.choose K *
        ((((V'.powersetCard x₀ ×ˢ V'.powersetCard y₀).filter fun p ↦ Disjoint p.1 p.2).filter
          fun p ↦ ¬ ∃ u ∈ p.1, ∃ v ∈ p.2, G.Adj u v).card) ≤
      ((couplingTriples V' K x₀ y₀).filter
        fun t ↦ ¬ ∃ u ∈ t.1 ∪ t.2.2, ∃ v ∈ t.2.1, G.Adj u v).card := by
  let Wbad := (((V'.powersetCard x₀ ×ˢ V'.powersetCard y₀).filter fun p ↦ Disjoint p.1 p.2).filter
    fun p ↦ ¬ ∃ u ∈ p.1, ∃ v ∈ p.2, G.Adj u v)
  let TriBad := (couplingTriples V' K x₀ y₀).filter
    fun t ↦ ¬ ∃ u ∈ t.1 ∪ t.2.2, ∃ v ∈ t.2.1, G.Adj u v
  have hmap : ∀ p ∈ Wbad,
      x₀.choose K ≤ (TriBad.filter fun t ↦ (t.1 ∪ t.2.2, t.2.1) = p).card := fun p hp ↦ by
    rcases Finset.mem_filter.mp hp with ⟨hpW, hpno⟩
    rcases Finset.mem_filter.mp hpW with ⟨hpP, hpDisj⟩
    rcases Finset.mem_product.mp hpP with ⟨hp1, hp2⟩
    rcases Finset.mem_powersetCard.mp hp1 with ⟨hXsub, hXcard⟩
    rcases Finset.mem_powersetCard.mp hp2 with ⟨hYsub, hYcard⟩
    rw [← hXcard, ← Finset.card_powersetCard]
    refine Finset.card_le_card_of_injOn (fun U ↦ (U, p.2, p.1 \ U)) (fun U hU ↦ ?_)
      (fun _ _ _ _ h ↦ congrArg Prod.fst h)
    rcases Finset.mem_powersetCard.mp hU with ⟨hUX, hUcard⟩
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨mem_couplingTriples_of_subset hXsub hXcard hYsub hYcard hpDisj hUX hUcard,
        by simpa [Finset.union_sdiff_of_subset hUX] using hpno⟩,
      Prod.ext (Finset.union_sdiff_of_subset hUX) rfl⟩)
  calc x₀.choose K * Wbad.card
      = ∑ _p ∈ Wbad, x₀.choose K := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ p ∈ Wbad, (TriBad.filter fun t ↦ (t.1 ∪ t.2.2, t.2.1) = p).card :=
        Finset.sum_le_sum hmap
    _ = (TriBad.filter fun t ↦ (t.1 ∪ t.2.2, t.2.1) ∈ Wbad).card :=
        Finset.sum_card_fiberwise_eq_card_filter TriBad Wbad (fun t ↦ (t.1 ∪ t.2.2, t.2.1))
    _ ≤ TriBad.card := Finset.card_filter_le _ _

private lemma card_couplingTriples_bad_le {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (V' : Finset V) (d' K x₀ y₀ : ℕ) :
    ((couplingTriples V' K x₀ y₀).filter
        fun t ↦ ¬ ∃ u ∈ t.1 ∪ t.2.2, ∃ v ∈ t.2.1, G.Adj u v).card ≤
      (((V'.powersetCard K).filter fun U ↦
          ((externalNeighbors (G.induce (V' : Set V)) (U.subtype (· ∈ V'))).card : ℝ) <
            (d' : ℝ) * (K : ℝ) / 3).card * (V'.card - K).choose y₀ +
        ((V'.powersetCard K).filter fun U ↦
          (d' : ℝ) * (K : ℝ) / 3 ≤
            ((externalNeighbors (G.induce (V' : Set V)) (U.subtype (· ∈ V'))).card : ℝ)).card *
          (V'.card - K - Nat.ceil ((d' : ℝ) * (K : ℝ) / 3)).choose y₀) *
        (V'.card - K - y₀).choose (x₀ - K) := by
  set n' := V'.card
  let G' : SimpleGraph ↥V' := G.induce (V' : Set V)
  let goodU := (V'.powersetCard K).filter fun U ↦
    (d' : ℝ) * (K : ℝ) / 3 ≤ ((externalNeighbors G' (U.subtype (· ∈ V'))).card : ℝ)
  let badU := (V'.powersetCard K).filter fun U ↦
    ((externalNeighbors G' (U.subtype (· ∈ V'))).card : ℝ) < (d' : ℝ) * (K : ℝ) / 3
  let TriBad := (couplingTriples V' K x₀ y₀).filter
    fun t ↦ ¬ ∃ u ∈ t.1 ∪ t.2.2, ∃ v ∈ t.2.1, G.Adj u v
  let fGood : Finset V → Finset V := fun U ↦
    (V' \ U) \ Finset.image Subtype.val (externalNeighbors G' (U.subtype (· ∈ V')))
  have hsub_union : TriBad ⊆
      (badU.biUnion fun U ↦ ((V' \ U).powersetCard y₀).biUnion fun Y ↦
        (((V' \ U) \ Y).powersetCard (x₀ - K)).image fun X' ↦ (U, Y, X')) ∪
      (goodU.biUnion fun U ↦ ((fGood U).powersetCard y₀).biUnion fun Y ↦
        (((V' \ U) \ Y).powersetCard (x₀ - K)).image fun X' ↦ (U, Y, X')) := fun t ht ↦ by
    rcases Finset.mem_filter.mp ht with ⟨htTri, htno⟩
    rcases Finset.mem_biUnion.mp htTri with ⟨U, hU, ht1⟩
    rcases Finset.mem_biUnion.mp ht1 with ⟨Y, hY, ht2⟩
    rcases Finset.mem_image.mp ht2 with ⟨X', hX', rfl⟩
    by_cases hUgood : (d' : ℝ) * (K : ℝ) / 3 ≤
        ((externalNeighbors G' (U.subtype (· ∈ V'))).card : ℝ)
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨U, Finset.mem_filter.mpr ⟨hU, hUgood⟩, Finset.mem_biUnion.mpr ⟨Y, ?_,
          Finset.mem_image.mpr ⟨X', hX', rfl⟩⟩⟩)
      rcases Finset.mem_powersetCard.mp hY with ⟨hYUV', hYcard⟩
      refine Finset.mem_powersetCard.mpr ⟨fun v hv ↦ Finset.mem_sdiff.mpr ⟨hYUV' hv, fun hvN ↦ ?_⟩,
        hYcard⟩
      rcases Finset.mem_image.mp hvN with ⟨⟨w, _⟩, hwN, rfl⟩
      rcases (mem_externalNeighbors_iff G').mp hwN with ⟨-, ⟨u, _⟩, huU, hadj⟩
      exact htno ⟨u, Finset.mem_union_left _ (Finset.mem_subtype.mp huU), w, hv, hadj⟩
    · push Not at hUgood
      exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨U, Finset.mem_filter.mpr ⟨hU, hUgood⟩, Finset.mem_biUnion.mpr ⟨Y, hY,
          Finset.mem_image.mpr ⟨X', hX', rfl⟩⟩⟩)
  refine (Finset.card_le_card hsub_union).trans ((Finset.card_union_le _ _).trans ?_)
  have hbad_le :
      (badU.biUnion fun U ↦ ((V' \ U).powersetCard y₀).biUnion fun Y ↦
        (((V' \ U) \ Y).powersetCard (x₀ - K)).image fun X' ↦ (U, Y, X')).card ≤
        badU.card * (n' - K).choose y₀ * (n' - K - y₀).choose (x₀ - K) := by
    rw [card_tripleBiUnion_outer badU (fun U ↦ V' \ U) V' K x₀ y₀]
    have h1 : ∀ U ∈ badU,
        (((V' \ U).powersetCard y₀).biUnion fun Y ↦
          (((V' \ U) \ Y).powersetCard (x₀ - K)).image fun X' ↦ (U, Y, X')).card =
          (n' - K).choose y₀ * (n' - K - y₀).choose (x₀ - K) := fun U hU ↦ by
      rcases Finset.mem_powersetCard.mp (Finset.mem_filter.mp hU).1 with ⟨hUV', hUcard⟩
      rw [card_tripleBiUnion_inner hUV' hUcard Finset.Subset.rfl,
        Finset.card_sdiff_of_subset hUV', hUcard]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_assoc]
  have hgood_le :
      (goodU.biUnion fun U ↦ ((fGood U).powersetCard y₀).biUnion fun Y ↦
        (((V' \ U) \ Y).powersetCard (x₀ - K)).image fun X' ↦ (U, Y, X')).card ≤
        goodU.card * (n' - K - Nat.ceil ((d' : ℝ) * (K : ℝ) / 3)).choose y₀ *
          (n' - K - y₀).choose (x₀ - K) := by
    rw [card_tripleBiUnion_outer goodU fGood V' K x₀ y₀]
    have h1 : ∀ U ∈ goodU,
        (((fGood U).powersetCard y₀).biUnion fun Y ↦
          (((V' \ U) \ Y).powersetCard (x₀ - K)).image fun X' ↦ (U, Y, X')).card ≤
          (n' - K - Nat.ceil ((d' : ℝ) * (K : ℝ) / 3)).choose y₀ *
            (n' - K - y₀).choose (x₀ - K) := fun U hU ↦ by
      rcases Finset.mem_filter.mp hU with ⟨hUmem, hUgood⟩
      rcases Finset.mem_powersetCard.mp hUmem with ⟨hUV', hUcard⟩
      let NU := Finset.image Subtype.val (externalNeighbors G' (U.subtype (· ∈ V')))
      have hNU_sub : NU ⊆ V' \ U := fun _ hv ↦ by
        rcases Finset.mem_image.mp hv with ⟨⟨w, hwV'⟩, hwN, rfl⟩
        exact Finset.mem_sdiff.mpr ⟨hwV', fun hwU ↦
          ((mem_externalNeighbors_iff G').mp hwN).1 (Finset.mem_subtype.mpr hwU)⟩
      have hNU_card : Nat.ceil ((d' : ℝ) * (K : ℝ) / 3) ≤ NU.card := by
        rw [Finset.card_image_of_injective _ Subtype.val_injective]
        exact Nat.ceil_le.mpr hUgood
      rw [card_tripleBiUnion_inner hUV' hUcard Finset.sdiff_subset,
        Finset.card_sdiff_of_subset hNU_sub, Finset.card_sdiff_of_subset hUV', hUcard]
      exact Nat.mul_le_mul_right _ (Nat.choose_le_choose _ (Nat.sub_le_sub_left hNU_card _))
    calc ∑ U ∈ goodU, _
        ≤ ∑ _U ∈ goodU, (n' - K - Nat.ceil ((d' : ℝ) * (K : ℝ) / 3)).choose y₀ *
            (n' - K - y₀).choose (x₀ - K) := Finset.sum_le_sum h1
      _ = goodU.card * (n' - K - Nat.ceil ((d' : ℝ) * (K : ℝ) / 3)).choose y₀ *
            (n' - K - y₀).choose (x₀ - K) := by rw [Finset.sum_const, smul_eq_mul, mul_assoc]
  exact (Nat.add_le_add hbad_le hgood_le).trans_eq (by ring)

/-- Conditional edge-avoidance probability bound given color-class intersection sizes on $V'$:
when $\delta(G) \ge d$, $\ell < d$, $i \ne j$, $1 \le K \le x_0$, $x_0 + y_0 \le |V'|$, and both
$\Delta(G[V'])$ and $d - \ell$ are at most $|V'| / (4 K)$, the joint probability that
$|V_i \cap V'| = x_0$, $|V_j \cap V'| = y_0$, and $E_G(V_i, V_j) = \emptyset$ is bounded by
$(2 \exp(-K / 288) + \exp(-(d - \ell) K y_0 / (3 |V'|)))$ times
$\mathbb{P}(|V_i \cap V'| = x_0, |V_j \cap V'| = y_0)$. -/
theorem randomColMeasure_real_no_edge_given_sizes {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d K x₀ y₀ : ℕ}
    (hminG : d ≤ G.minDegree) (hℓ_lt : chosenHighDegCount G d < d)
    {i j : Fin (d + 1)} (hij : i ≠ j)
    (hK : 1 ≤ K) (hx₀ : K ≤ x₀) (hxy : x₀ + y₀ ≤ (randomColSubset G d).card)
    (hmaxV' : ((G.induce (randomColSubset G d : Set V)).maxDegree : ℝ) ≤
      ((randomColSubset G d).card : ℝ) / (4 * (K : ℝ)))
    (hdV' : ((d - chosenHighDegCount G d : ℕ) : ℝ) ≤
      ((randomColSubset G d).card : ℝ) / (4 * (K : ℝ))) :
    (randomColMeasure G d).real {ω |
      (coloringOfAssign ω i ∩ randomColSubset G d).card = x₀ ∧
        (coloringOfAssign ω j ∩ randomColSubset G d).card = y₀ ∧
        ¬ ∃ u ∈ coloringOfAssign ω i, ∃ v ∈ coloringOfAssign ω j, G.Adj u v} ≤
      (2 * Real.exp (-(K : ℝ) / 288) +
        Real.exp (-((d - chosenHighDegCount G d : ℕ) : ℝ) * (K : ℝ) * (y₀ : ℝ) /
          (3 * ((randomColSubset G d).card : ℝ)))) *
        (randomColMeasure G d).real {ω |
          (coloringOfAssign ω i ∩ randomColSubset G d).card = x₀ ∧
            (coloringOfAssign ω j ∩ randomColSubset G d).card = y₀} := by
  set ℓ := chosenHighDegCount G d
  set d' := d - ℓ
  set V' := randomColSubset G d
  set n' := V'.card
  have hd'_ge1 : 1 ≤ d' := by omega
  have hK_le_n' : K ≤ n' := by omega
  have hy₀_le : y₀ ≤ n' - K := by omega
  have hV'_pos : 1 ≤ n' := by omega
  have hV'_ne : V'.Nonempty := Finset.card_pos.mp (by omega)
  let G' : SimpleGraph ↥V' := G.induce (V' : Set V)
  have hexp_G' := card_filter_externalNeighbors_lt_of_powersetCard G'
    hK hd'_ge1 (by simpa [Fintype.card_coe] using hdV')
    (minDegree_induce_randomColSubset_ge G hminG hV'_ne)
    (by simpa [Fintype.card_coe] using hmaxV')
  refine measureReal_inter_sizes_and_no_edge_le G hij ?_
  let W := (V'.powersetCard x₀ ×ˢ V'.powersetCard y₀).filter fun p ↦ Disjoint p.1 p.2
  let Wbad := W.filter fun p ↦ ¬ ∃ u ∈ p.1, ∃ v ∈ p.2, G.Adj u v
  let Tri := couplingTriples V' K x₀ y₀
  let TriBad := Tri.filter fun t ↦ ¬ ∃ u ∈ t.1 ∪ t.2.2, ∃ v ∈ t.2.1, G.Adj u v
  let goodU := (V'.powersetCard K).filter fun U ↦
    (d' : ℝ) * (K : ℝ) / 3 ≤ ((externalNeighbors G' (U.subtype (· ∈ V'))).card : ℝ)
  let badU := (V'.powersetCard K).filter fun U ↦
    ((externalNeighbors G' (U.subtype (· ∈ V'))).card : ℝ) < (d' : ℝ) * (K : ℝ) / 3
  rcases card_couplingTriples_eq_mul_pairs V' y₀ hx₀ with ⟨hTri_card, hTri_exact⟩
  have hTriBad_card := mul_card_bad_pairs_le_couplingTriples_bad G V' K x₀ y₀
  have hTriBad_le := card_couplingTriples_bad_le G V' d' K x₀ y₀
  have hc1 : (0 : ℝ) < ((V'.powersetCard K).card : ℝ) := by
    rw [Finset.card_powersetCard]; exact Nat.cast_pos.mpr (Nat.choose_pos hK_le_n')
  have hc2 : (0 : ℝ) < ((n' - K).choose y₀ : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hy₀_le)
  have hc3 : (0 : ℝ) < ((n' - K - y₀).choose (x₀ - K) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hTri_pos : (0 : ℝ) < (Tri.card : ℝ) := by
    rw [hTri_exact, Nat.cast_mul, Nat.cast_mul]; positivity
  have hW_pos : (0 : ℝ) < (W.card : ℝ) := by
    have : (Tri.card : ℝ) = (x₀.choose K : ℝ) * (W.card : ℝ) := by exact_mod_cast hTri_card
    nlinarith
  have hratio_W : (Wbad.card : ℝ) / (W.card : ℝ) ≤ (TriBad.card : ℝ) / (Tri.card : ℝ) := by
    rw [div_le_div_iff₀ hW_pos hTri_pos]
    have h1 : (Tri.card : ℝ) = (x₀.choose K : ℝ) * (W.card : ℝ) := by exact_mod_cast hTri_card
    have h2 : (x₀.choose K : ℝ) * (Wbad.card : ℝ) ≤ (TriBad.card : ℝ) :=
      by exact_mod_cast hTriBad_card
    nlinarith
  have hbadU_eq : (badU.card : ℝ) / ((V'.powersetCard K).card : ℝ) ≤
      2 * Real.exp (-(K : ℝ) / 288) := by
    have hcard_V' : ((Finset.univ : Finset ↥V').powersetCard K).card =
        (V'.powersetCard K).card := by
      rw [Finset.card_powersetCard, Finset.card_powersetCard, Finset.card_univ, Fintype.card_coe]
    have hcard_bad :
        (((Finset.univ : Finset ↥V').powersetCard K).filter
          (fun U ↦ ((externalNeighbors G' U).card : ℝ) < (d' : ℝ) * (K : ℝ) / 3)).card =
          badU.card := by
      refine Finset.card_bij (fun U _ ↦ U.map ⟨Subtype.val, Subtype.val_injective⟩)
        (fun U hU ↦ ?_) (fun U₁ _ U₂ _ heq ↦ ?_) (fun U hU ↦ ?_)
      · rcases Finset.mem_filter.mp hU with ⟨hUK, hlt⟩
        have hU_sub : U.map ⟨Subtype.val, Subtype.val_injective⟩ ⊆ V' := fun _ hv ↦ by
          rcases Finset.mem_map.mp hv with ⟨⟨w, hw⟩, _, rfl⟩; exact hw
        have hsub_eq : (U.map ⟨Subtype.val, Subtype.val_injective⟩).subtype (· ∈ V') = U := by
          ext ⟨w, hw⟩; simp only [Finset.mem_subtype, Finset.mem_map, Function.Embedding.coeFn_mk]
          exact ⟨fun ⟨⟨_, _⟩, hx, he⟩ ↦ by subst he; exact hx, fun hwU ↦ ⟨⟨w, hw⟩, hwU, rfl⟩⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hU_sub,
          by rw [Finset.card_map, (Finset.mem_powersetCard.mp hUK).2]⟩, by rwa [hsub_eq]⟩
      · ext ⟨w, hw⟩
        have h := Finset.ext_iff.mp heq w
        simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at h
        exact ⟨fun hw1 ↦ by obtain ⟨⟨_, _⟩, hx, he⟩ := h.mp ⟨⟨w, hw⟩, hw1, rfl⟩; subst he; exact hx,
          fun hw2 ↦ by obtain ⟨⟨_, _⟩, hx, he⟩ := h.mpr ⟨⟨w, hw⟩, hw2, rfl⟩; subst he; exact hx⟩
      · rcases Finset.mem_filter.mp hU with ⟨hUK, hlt⟩
        rcases Finset.mem_powersetCard.mp hUK with ⟨hUV', hUcard⟩
        have hmap : (U.subtype (· ∈ V')).map ⟨Subtype.val, Subtype.val_injective⟩ = U := by
          ext w; simp only [Finset.mem_map, Finset.mem_subtype, Function.Embedding.coeFn_mk]
          exact ⟨fun ⟨_, hx, he⟩ ↦ he ▸ hx, fun hw ↦ ⟨⟨w, hUV' hw⟩, hw, rfl⟩⟩
        exact ⟨U.subtype (· ∈ V'), Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _, by
            rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩, hmap, hUcard]⟩, hlt⟩, hmap⟩
    rwa [hcard_bad, hcard_V'] at hexp_G'
  have hs_le_nK : Nat.ceil ((d' : ℝ) * (K : ℝ) / 3) ≤ n' - K := by
    refine Nat.ceil_le.mpr ?_
    have h1 : (d' : ℝ) * (4 * (K : ℝ)) ≤ (n' : ℝ) :=
      (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (K : ℝ))).mp hdV'
    have h3 : (1 : ℝ) ≤ (d' : ℝ) := by exact_mod_cast hd'_ge1
    have h4 : (K : ℝ) ≤ (n' : ℝ) / 4 := by nlinarith
    rw [Nat.cast_sub hK_le_n']; linarith
  have hchoose_ratio := choose_sdiff_div_choose_le_exp hs_le_nK hy₀_le
  have hexp_s : Real.exp (-(Nat.ceil ((d' : ℝ) * (K : ℝ) / 3) : ℝ) * (y₀ : ℝ) / (n' : ℝ)) ≤
      Real.exp (-(d' : ℝ) * (K : ℝ) * (y₀ : ℝ) / (3 * (n' : ℝ))) := by
    refine Real.exp_le_exp.mpr ?_
    have hceil := Nat.le_ceil ((d' : ℝ) * (K : ℝ) / 3)
    have hn'_pos : (0 : ℝ) < (n' : ℝ) := by exact_mod_cast hV'_pos
    have hnum : (d' : ℝ) * (K : ℝ) * (y₀ : ℝ) / 3 ≤
        (Nat.ceil ((d' : ℝ) * (K : ℝ) / 3) : ℝ) * (y₀ : ℝ) := by
      rw [show (d' : ℝ) * (K : ℝ) * (y₀ : ℝ) / 3 = ((d' : ℝ) * (K : ℝ) / 3) * (y₀ : ℝ) by ring]
      exact mul_le_mul_of_nonneg_right hceil (Nat.cast_nonneg y₀)
    have hdiv : (d' : ℝ) * (K : ℝ) * (y₀ : ℝ) / (3 * (n' : ℝ)) ≤
        (Nat.ceil ((d' : ℝ) * (K : ℝ) / 3) : ℝ) * (y₀ : ℝ) / (n' : ℝ) := by
      rw [show (d' : ℝ) * (K : ℝ) * (y₀ : ℝ) / (3 * (n' : ℝ)) =
          ((d' : ℝ) * (K : ℝ) * (y₀ : ℝ) / 3) / (n' : ℝ) by ring]
      exact div_le_div_of_nonneg_right hnum hn'_pos.le
    linarith [show -(Nat.ceil ((d' : ℝ) * (K : ℝ) / 3) : ℝ) * (y₀ : ℝ) / (n' : ℝ) =
        -((Nat.ceil ((d' : ℝ) * (K : ℝ) / 3) : ℝ) * (y₀ : ℝ) / (n' : ℝ)) by ring,
      show -(d' : ℝ) * (K : ℝ) * (y₀ : ℝ) / (3 * (n' : ℝ)) =
        -((d' : ℝ) * (K : ℝ) * (y₀ : ℝ) / (3 * (n' : ℝ))) by ring]
  have hTri_bound : (TriBad.card : ℝ) / (Tri.card : ℝ) ≤
      2 * Real.exp (-(K : ℝ) / 288) +
        Real.exp (-(d' : ℝ) * (K : ℝ) * (y₀ : ℝ) / (3 * (n' : ℝ))) := by
    have h1 : (TriBad.card : ℝ) ≤
        ((badU.card : ℝ) * ((n' - K).choose y₀ : ℝ) +
          (goodU.card : ℝ) * ((n' - K - Nat.ceil ((d' : ℝ) * (K : ℝ) / 3)).choose y₀ : ℝ)) *
            ((n' - K - y₀).choose (x₀ - K) : ℝ) := by
      have hnat : (TriBad.card : ℝ) ≤
          (((badU.card * (n' - K).choose y₀ +
            goodU.card * (n' - K - Nat.ceil ((d' : ℝ) * (K : ℝ) / 3)).choose y₀) *
              (n' - K - y₀).choose (x₀ - K) : ℕ) : ℝ) :=
        Nat.cast_le.mpr hTriBad_le
      simpa only [Nat.cast_mul, Nat.cast_add] using hnat
    have h2 : (Tri.card : ℝ) = ((V'.powersetCard K).card : ℝ) * ((n' - K).choose y₀ : ℝ) *
        ((n' - K - y₀).choose (x₀ - K) : ℝ) := by exact_mod_cast hTri_exact
    have hdiv1 : (TriBad.card : ℝ) / (Tri.card : ℝ) ≤
        (badU.card : ℝ) / ((V'.powersetCard K).card : ℝ) +
          ((goodU.card : ℝ) / ((V'.powersetCard K).card : ℝ)) *
            (((n' - K - Nat.ceil ((d' : ℝ) * (K : ℝ) / 3)).choose y₀ : ℝ) /
              ((n' - K).choose y₀ : ℝ)) := by
      calc (TriBad.card : ℝ) / (Tri.card : ℝ)
          ≤ ((badU.card : ℝ) * ((n' - K).choose y₀ : ℝ) +
              (goodU.card : ℝ) * ((n' - K - Nat.ceil ((d' : ℝ) * (K : ℝ) / 3)).choose y₀ : ℝ)) *
                ((n' - K - y₀).choose (x₀ - K) : ℝ) / (Tri.card : ℝ) :=
            div_le_div_of_nonneg_right h1 hTri_pos.le
        _ = (badU.card : ℝ) / ((V'.powersetCard K).card : ℝ) +
              ((goodU.card : ℝ) / ((V'.powersetCard K).card : ℝ)) *
                (((n' - K - Nat.ceil ((d' : ℝ) * (K : ℝ) / 3)).choose y₀ : ℝ) /
                  ((n' - K).choose y₀ : ℝ)) := by
            rw [h2]; field_simp [hc1.ne', hc2.ne', hc3.ne']
    have hgoodU_le : (goodU.card : ℝ) ≤ ((V'.powersetCard K).card : ℝ) :=
      by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    have hmul_le : ((goodU.card : ℝ) / ((V'.powersetCard K).card : ℝ)) *
          (((n' - K - Nat.ceil ((d' : ℝ) * (K : ℝ) / 3)).choose y₀ : ℝ) /
            ((n' - K).choose y₀ : ℝ)) ≤
        1 * Real.exp (-(Nat.ceil ((d' : ℝ) * (K : ℝ) / 3) : ℝ) * (y₀ : ℝ) / (n' : ℝ)) :=
      mul_le_mul ((div_le_one hc1).mpr hgoodU_le) hchoose_ratio (by positivity) zero_le_one
    linarith
  exact (div_le_iff₀ hW_pos).mp (hratio_W.trans hTri_bound)

end ConditionalSamplingCoupling

end Papers.arxiv_2412_14364
