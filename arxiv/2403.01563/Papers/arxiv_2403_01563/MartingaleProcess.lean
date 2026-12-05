module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayush Basu, Vojtěch Rödl, Marcelo Sales,
   "The $k$-representation number of the random graph", arXiv:2403.01563 (v1),
   https://arxiv.org/abs/2403.01563. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_01563.MartingaleProcessDefs

import Papers.arxiv_2403_01563.ExtensionProperty

/-!
# Distribution Estimates, Doob Martingale Concentration, and Proposition 6.8

This module proves the distribution estimates, degree expectation, Doob martingale concentration,
and main quasiclique-vs-admissible counting comparison from Section 8.2 (Proposition 6.8,
`\label{thm: martingalelemma}`) of *The $k$-representation number of the random graph*
(`arXiv:2403.01563v1`) under standard Lean axioms:

- Distribution estimates for the sequential random process: Claim 8.2 (`claim8_2_prefix_prob`),
  Corollary 8.2' (`corollary8_2_quasiclique_prob_ratio`), and Claim 8.3
  (`claim8_3_cond_adj_prob`).
- Degree expectation Claim 8.4 (`claim8_4_deg_expectation`), Doob martingale concentration Claim 8.5
  (`claim8_5_deg_concentration`), high-probability quasiclique containment Corollary 8.6
  (`corollary8_6_quasiclique_prob`), and Proposition 6.8
  (`proposition6_8_ordered_quasicliques_vs_admissible`).

## Main declarations

- `Papers.«arxiv-2403.01563».claim8_2_prefix_prob`,
  `Papers.«arxiv-2403.01563».corollary8_2_quasiclique_prob_ratio`,
  `Papers.«arxiv-2403.01563».claim8_3_cond_adj_prob`.
- `Papers.«arxiv-2403.01563».claim8_4_deg_expectation`,
  `Papers.«arxiv-2403.01563».claim8_5_deg_concentration`,
  `Papers.«arxiv-2403.01563».corollary8_6_quasiclique_prob`,
  `Papers.«arxiv-2403.01563».proposition6_8_ordered_quasicliques_vs_admissible`.

## Source correspondence

- `Section6.tex`: `\label{thm: martingalelemma}`.
- `Section8.tex`: Section 8.2 (`\label{claim8.2}`,
  `\label{cor: martingale2}`, `\label{claimNeighbors}`, `\label{claim: martingaleexp}`,
  `\label{claim: martingaleconc}`, `\label{cor: martingale}`, `\label{thm: martingalelemma}`).
-/

public section

namespace Papers.arxiv_2403_01563

open Filter Finset MeasureTheory ProbabilityTheory Real SimpleGraph
open scoped BigOperators ENNReal NNReal

/-! ### 1. Indexing, Interval Sum, and Distribution Estimates (Claims 8.2, Cor 8.2', 8.3) -/

private lemma card_fin_filter_lt {t b : ℕ} (hbt : b ≤ t) :
    (Finset.univ.filter fun k : Fin t ↦ k.1 < b).card = b := by
  refine Eq.trans (Finset.card_bij (fun k hk ↦ (⟨k.1, (Finset.mem_filter.mp hk).2⟩ : Fin b))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin b → ℕ) h))
    (fun k _ ↦ ⟨⟨k.1, k.2.trans_le hbt⟩, by simp, Fin.ext rfl⟩)) (Finset.card_fin b)

private lemma card_fin_filter_ge {t a : ℕ} (hat : a ≤ t) :
    (Finset.univ.filter fun k : Fin t ↦ a ≤ k.1).card = t - a := by
  refine Eq.trans (Finset.card_bij
    (fun k hk ↦ (⟨k.1 - a, by have := (Finset.mem_filter.mp hk).2; omega⟩ : Fin (t - a)))
    (fun _ _ ↦ Finset.mem_univ _) (fun x₁ hx₁ x₂ hx₂ h ↦ by
      have h1 := (Finset.mem_filter.mp hx₁).2; have h2 := (Finset.mem_filter.mp hx₂).2
      have hv := congrArg (Fin.val : Fin (t - a) → ℕ) h; dsimp at hv; exact Fin.ext (by omega))
    (fun k _ ↦ ⟨⟨a + k.1, by omega⟩, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega, Fin.ext (by dsimp; omega)⟩))
    (Finset.card_fin (t - a))

private lemma card_tuplePrefix_of_injective {V : Type*} {i : ℕ} {y : Fin i → V}
    (hy : Function.Injective y) {s : ℕ} (hs : s ≤ i) : (tuplePrefix y s).card = s := by
  classical
  have himg : tuplePrefix y s = (Finset.univ.filter fun k : Fin i ↦ k.1 < s).image y := by
    ext v; simp [mem_tuplePrefix_iff]
  rw [himg, Finset.card_image_of_injective _ hy]; exact card_fin_filter_lt hs

private lemma sum_inPM_const {ι : Type*} (S : Finset ι) {f : ι → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ S, InPM (f i) a b) :
    InPM (∑ i ∈ S, f i) ((S.card : ℝ) * a) ((S.card : ℝ) * b) := by
  rw [inPM_iff]
  have hlo : (S.card : ℝ) * (a - b) ≤ ∑ i ∈ S, f i :=
    (Finset.sum_le_sum fun i hi ↦ (inPM_iff.mp (hf i hi)).1).trans_eq'
      (by rw [Finset.sum_const, nsmul_eq_mul])
  have hhi : ∑ i ∈ S, f i ≤ (S.card : ℝ) * (a + b) :=
    (Finset.sum_le_sum fun i hi ↦ (inPM_iff.mp (hf i hi)).2).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul])
  constructor <;> linarith

private lemma snoc_mk_lt {V : Type*} {i : ℕ} (y : Fin i → V) (v : V) (k : Fin i) :
    (Fin.snoc (α := fun _ ↦ V) y v) ⟨k.1, Nat.lt_succ_of_lt k.2⟩ = y k :=
  Fin.snoc_castSucc (α := fun _ ↦ V) v y k

private lemma snoc_last' {V : Type*} {i : ℕ} (y : Fin i → V) (v : V) :
    (Fin.snoc (α := fun _ ↦ V) y v) ⟨i, Nat.lt_succ_self i⟩ = v :=
  Fin.snoc_last (α := fun _ ↦ V) v y

private theorem claim8_2_prefix_prob_aux {V : Type*} [Fintype V] {G : SimpleGraph V}
    {t l i T eU : ℕ} {α : ℝ} {u : Fin l → V} {j : Fin t → ℕ} {y : Fin i → V}
    (htn : t ≤ Fintype.card V)
    (h4t15 : 4 * (t : ℝ) * (Fintype.card V : ℝ) ^ (-(1 / 5 : ℝ)) ≤
      (Fintype.card V : ℝ) ^ (-(1 / 6 : ℝ)))
    (h16 : (Fintype.card V : ℝ) ^ (-(1 / 6 : ℝ)) ≤ 1 / 2)
    (h15 : (Fintype.card V : ℝ) ^ (-(1 / 5 : ℝ)) ≤ 1 / 2)
    (hG : SatisfiesExtensionP G α t) (hu : Function.Injective u)
    (hj : j ∈ backwardDegreeSeqs (Fintype.card V) t T l eU α (α / 10))
    (hli : l ≤ i) (hit : i ≤ t) (hy : y ∈ truncatedAdmissible G u j i) :
    InPM ((seqProcessMeasure G u j).real {x | prefixEq x y})
      (pSeq (Fintype.card V) l j i)
      ((Fintype.card V : ℝ) ^ (-(1 / 6 : ℝ)) * pSeq (Fintype.card V) l j i) := by
  classical
  set n := Fintype.card V
  set δ : ℝ := (n : ℝ) ^ (-(1 / 5 : ℝ))
  have hδ0 : 0 ≤ δ := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have h1d0 : 0 ≤ 1 - δ := by linarith
  have hmu_nn : ∀ a b : ℕ, 0 ≤ muExt n a b := fun a b ↦ by
    rw [muExt_def]; split_ifs <;> positivity
  have hpos : ∀ m : ℕ, i ≤ m → ∀ hm : m < t, ∀ z ∈ truncatedAdmissible G u j m,
      0 < (extNeighbors G (tupleFinset z) (j ⟨m, hm⟩)).card :=
    fun _ hlm hmt _ hz ↦
      card_extNeighbors_pos_of_mem_truncatedAdmissible hu hG hj htn h15 (hli.trans hlm) hmt hz
  have hmarg := seqProcessMeasure_real_prefixEq G u j (t - i) i rfl hli hit hpos y hy
  rw [hmarg, pSeq_eq_of_le hit]
  let F : Finset (Fin i) := Finset.univ.filter fun s : Fin i ↦ l ≤ s.1
  have hy_inj : Function.Injective y := injective_of_mem_truncatedAdmissible hu hy
  have hfac : ∀ s ∈ F,
      (1 - δ) * (muExt n s.1 (j ⟨s.1, s.2.trans_le hit⟩))⁻¹ ≤
        ((extNeighbors G (tuplePrefix y s.1) (j ⟨s.1, s.2.trans_le hit⟩)).card : ℝ)⁻¹ ∧
      ((extNeighbors G (tuplePrefix y s.1) (j ⟨s.1, s.2.trans_le hit⟩)).card : ℝ)⁻¹ ≤
        (1 + 2 * δ) * (muExt n s.1 (j ⟨s.1, s.2.trans_le hit⟩))⁻¹ := by
    intro s hs
    have hls : l ≤ s.1 := (Finset.mem_filter.mp hs).2
    have hst : s.1 < t := s.2.trans_le hit
    have hIn := inExtensionRange_of_mem_backwardDegreeSeqs hj hls hst
    have hS : (tuplePrefix y s.1).card = s.1 := card_tuplePrefix_of_injective hy_inj s.2.le
    have hpm := ((satisfiesExtensionP_iff.mp hG) s.1 (j ⟨s.1, hst⟩) hIn (tuplePrefix y s.1) hS).1
    have hμ := muExt_pos_of_lt (lt_of_lt_of_le hst htn)
      ((mem_backwardDegreeSeqs_iff.mp hj).2.1 ⟨s.1, hst⟩ hls)
    rw [inPM_iff] at hpm
    have h1d_pos : 0 < (1 - δ) * muExt n s.1 (j ⟨s.1, hst⟩) := by nlinarith
    have hcard_pos : 0 < ((extNeighbors G (tuplePrefix y s.1) (j ⟨s.1, hst⟩)).card : ℝ) := by
      nlinarith
    have hinv_lo := (inv_le_inv₀ (by positivity) hcard_pos).mpr (by linarith :
      ((extNeighbors G (tuplePrefix y s.1) (j ⟨s.1, hst⟩)).card : ℝ) ≤
        (1 + δ) * muExt n s.1 (j ⟨s.1, hst⟩))
    have hinv_hi := (inv_le_inv₀ hcard_pos h1d_pos).mpr (by linarith :
      (1 - δ) * muExt n s.1 (j ⟨s.1, hst⟩) ≤
        ((extNeighbors G (tuplePrefix y s.1) (j ⟨s.1, hst⟩)).card : ℝ))
    rw [mul_inv] at hinv_lo hinv_hi
    refine ⟨le_trans (mul_le_mul_of_nonneg_right (one_sub_le_one_add_inv hδ0)
      (inv_nonneg.mpr hμ.le)) hinv_lo, ?_⟩
    exact le_trans hinv_hi (mul_le_mul_of_nonneg_right (one_sub_inv_le_one_add_two hδ0 h15)
      (inv_nonneg.mpr hμ.le))
  have hprod_lo : (1 - δ) ^ F.card * ∏ s ∈ F, (muExt n s.1 (j ⟨s.1, s.2.trans_le hit⟩))⁻¹ ≤
      ∏ s ∈ F, ((extNeighbors G (tuplePrefix y s.1) (j ⟨s.1, s.2.trans_le hit⟩)).card : ℝ)⁻¹ := by
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun s _ ↦ mul_nonneg h1d0 (inv_nonneg.mpr (hmu_nn _ _)))
      (fun s hs ↦ (hfac s hs).1)
  have hprod_hi :
      (∏ s ∈ F, ((extNeighbors G (tuplePrefix y s.1) (j ⟨s.1, s.2.trans_le hit⟩)).card : ℝ)⁻¹) ≤
      (1 + 2 * δ) ^ F.card * ∏ s ∈ F, (muExt n s.1 (j ⟨s.1, s.2.trans_le hit⟩))⁻¹ := by
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _))
      (fun s hs ↦ (hfac s hs).2)
  have hF_le : (F.card : ℝ) ≤ (t : ℝ) :=
    by exact_mod_cast ((Finset.card_filter_le _ _).trans (by simp)).trans hit
  have hP_nn : 0 ≤ ∏ s ∈ F, (muExt n s.1 (j ⟨s.1, s.2.trans_le hit⟩))⁻¹ :=
    Finset.prod_nonneg fun s _ ↦ inv_nonneg.mpr (hmu_nn _ _)
  have hc_lo : 1 - (n : ℝ) ^ (-(1 / 6 : ℝ)) ≤ (1 - δ) ^ F.card := by
    have h1 := one_sub_mul_le_pow_one_sub hδ0 (by linarith) F.card
    have h2 : (F.card : ℝ) * δ ≤ (t : ℝ) * δ := mul_le_mul_of_nonneg_right hF_le hδ0
    linarith [mul_nonneg (Nat.cast_nonneg t) hδ0]
  have hc_hi : (1 + 2 * δ) ^ F.card ≤ 1 + (n : ℝ) ^ (-(1 / 6 : ℝ)) := by
    have hm2δ : (F.card : ℝ) * (2 * δ) ≤ 1 / 2 :=
      by linarith [mul_le_mul_of_nonneg_right hF_le (mul_nonneg zero_le_two hδ0)]
    have h1 := pow_one_add_le_one_add_two_mul (mul_nonneg zero_le_two hδ0) hm2δ
    linarith [mul_le_mul_of_nonneg_right hF_le (show 0 ≤ 4 * δ by positivity)]
  rw [inPM_iff]
  refine ⟨le_trans ?_ hprod_lo, le_trans hprod_hi ?_⟩
  · calc _ - (n : ℝ) ^ (-(1 / 6 : ℝ)) * _
        = (1 - (n : ℝ) ^ (-(1 / 6 : ℝ))) * _ := by ring
      _ ≤ (1 - δ) ^ F.card * _ := mul_le_mul_of_nonneg_right hc_lo hP_nn
  · calc (1 + 2 * δ) ^ F.card * _
        ≤ (1 + (n : ℝ) ^ (-(1 / 6 : ℝ))) * _ := mul_le_mul_of_nonneg_right hc_hi hP_nn
      _ = _ + (n : ℝ) ^ (-(1 / 6 : ℝ)) * _ := by ring

/-- Claim 8.2 (`\label{claim8.2}`): every truncated admissible tuple `y` of length `i` has
marginal probability `(1 ± n^{-1/6}) p_i` under `seqProcessMeasure`. -/
theorem claim8_2_prefix_prob {ε : ℝ} (hε : 0 < ε) :
    ∃ n₁ : ℕ, ∀ {V : Type*} [Fintype V] {G : SimpleGraph V} {t l i T eU : ℕ} {α : ℝ}
      {u : Fin l → V} {j : Fin t → ℕ} {y : Fin i → V},
      n₁ ≤ Fintype.card V →
      (1 / Real.log (Fintype.card V)) ^ ((1 / 2 : ℝ) - ε) ≤ α →
      α ≤ 1 / 2 →
      t = ⌊constC * α ^ (-2 : ℤ) * Real.log (Fintype.card V)⌋₊ →
      SatisfiesExtensionP G α t →
      Function.Injective u →
      j ∈ backwardDegreeSeqs (Fintype.card V) t T l eU α (α / 10) →
      l ≤ i → i ≤ t →
      y ∈ truncatedAdmissible G u j i →
      InPM ((seqProcessMeasure G u j).real {x | prefixEq x y})
        (pSeq (Fintype.card V) l j i)
        ((Fintype.card V : ℝ) ^ (-(1 / 6 : ℝ)) * pSeq (Fintype.card V) l j i) := by
  obtain ⟨n₁, hn₁⟩ := martingale_param_bounds hε
  refine ⟨n₁, fun {V} _ {G} {t l i T eU} {α} {u} {j} {y} hn hα₁ hα₂ ht hG hu hj hli hit hy ↦ ?_⟩
  obtain ⟨_, _, _, _, htn, _, _, h4t15, h16, _, h15, _⟩ := hn₁ hn hα₁ hα₂ ht
  exact claim8_2_prefix_prob_aux htn h4t15 h16 h15 hG hu hj hli hit hy

private theorem corollary8_2_quasiclique_prob_ratio_aux {V : Type*} [Fintype V]
    {G : SimpleGraph V} {t l T eU : ℕ} {α : ℝ} {u : Fin l → V} {j : Fin t → ℕ}
    (hlt : l ≤ t) (htn : t ≤ Fintype.card V)
    (h4t15 : 4 * (t : ℝ) * (Fintype.card V : ℝ) ^ (-(1 / 5 : ℝ)) ≤
      (Fintype.card V : ℝ) ^ (-(1 / 6 : ℝ)))
    (h16 : (Fintype.card V : ℝ) ^ (-(1 / 6 : ℝ)) ≤ 1 / 2)
    (h416 : 4 * (Fintype.card V : ℝ) ^ (-(1 / 6 : ℝ)) ≤ (Fintype.card V : ℝ) ^ (-(1 / 7 : ℝ)))
    (h15 : (Fintype.card V : ℝ) ^ (-(1 / 5 : ℝ)) ≤ 1 / 2)
    (hG : SatisfiesExtensionP G α t) (hu : Function.Injective u)
    (hj : j ∈ backwardDegreeSeqs (Fintype.card V) t T l eU α (α / 10)) :
    0 < (admissibleTuplesFor G u j).card ∧
      InPM ((seqProcessMeasure G u j).real
          (admissibleQuasicliquesFor G α u j : Set (Fin t → V)))
        ((admissibleQuasicliquesFor G α u j).card / ((admissibleTuplesFor G u j).card : ℝ))
        ((Fintype.card V : ℝ) ^ (-(1 / 7 : ℝ)) *
          ((admissibleQuasicliquesFor G α u j).card /
            ((admissibleTuplesFor G u j).card : ℝ))) := by
  classical
  set n := Fintype.card V
  set B_j := admissibleTuplesFor G u j
  set Q_j := admissibleQuasicliquesFor G α u j
  have _ : IsProbabilityMeasure (seqProcessMeasure G u j) :=
    isProbabilityMeasure_seqProcessMeasure_of_extensionP hu hG hj hlt htn h15
  have hpt_pos : 0 < pSeq n l j t := pSeq_pos le_rfl htn hj
  have hweight_pm : ∀ x ∈ B_j,
      InPM (seqWeight G u j x) (pSeq n l j t) ((n : ℝ) ^ (-(1 / 6 : ℝ)) * pSeq n l j t) :=
    fun x hx ↦ by
      have hx_tr : x ∈ truncatedAdmissible G u j t := (truncatedAdmissible_t_eq G u j).symm ▸ hx
      have hcl := claim8_2_prefix_prob_aux htn h4t15 h16 h15 hG hu hj hlt le_rfl hx_tr
      have hset : {z : Fin t → V | prefixEq z x} = {x} := by ext z; exact prefixEq_self_iff
      rwa [hset, seqProcessMeasure_real_singleton] at hcl
  have hsum_B : ∑ x ∈ B_j, seqWeight G u j x = 1 := by
    rw [← seqProcessMeasure_real_finset_subset (Finset.Subset.refl B_j)]
    have hsub : (seqProcessMeasure G u j).real (B_j : Set (Fin t → V)) =
        (seqProcessMeasure G u j).real Set.univ := by
      rw [seqProcessMeasure_real_apply, seqProcessMeasure_real_apply]
      exact Finset.sum_congr rfl fun x hx ↦ by
        rw [Set.indicator_of_mem hx, Set.indicator_of_mem (Set.mem_univ x)]
    rw [hsub, probReal_univ]
  have ha : InPM 1 ((B_j.card : ℝ) * pSeq n l j t)
      ((n : ℝ) ^ (-(1 / 6 : ℝ)) * ((B_j.card : ℝ) * pSeq n l j t)) := by
    have h := sum_inPM_const B_j hweight_pm; rwa [hsum_B, mul_left_comm] at h
  have hB_pos : 0 < B_j.card := by
    by_contra h0
    have hcz : B_j.card = 0 := by omega
    rw [hcz, Nat.cast_zero, zero_mul, mul_zero, inPM_iff] at ha; linarith
  have hQ_sub : Q_j ⊆ B_j := fun x hx ↦ (mem_admissibleQuasicliquesFor_iff.mp hx).1
  have hb : InPM ((seqProcessMeasure G u j).real (Q_j : Set (Fin t → V)))
      ((Q_j.card : ℝ) * pSeq n l j t)
      ((n : ℝ) ^ (-(1 / 6 : ℝ)) * ((Q_j.card : ℝ) * pSeq n l j t)) := by
    rw [seqProcessMeasure_real_finset_subset hQ_sub]
    have h := sum_inPM_const Q_j fun x hx ↦ hweight_pm x (hQ_sub hx)
    rwa [mul_left_comm] at h
  have hrat := (inPM_ratio_of_inPM (mul_pos (by exact_mod_cast hB_pos) hpt_pos) (by positivity)
    (Real.rpow_nonneg (Nat.cast_nonneg n) _) h16 h416 ha hb).2
  have hω_eq : ((Q_j.card : ℝ) * pSeq n l j t) / ((B_j.card : ℝ) * pSeq n l j t) =
      (Q_j.card : ℝ) / (B_j.card : ℝ) := by field_simp [hpt_pos.ne']
  rw [div_one, hω_eq] at hrat; exact ⟨hB_pos, hrat⟩

/-- Corollary 8.2' (`\label{cor: martingale2}`): the random-process probability of `Q_j` equals
`(1 ± n^{-1/7}) |Q_j| / |B_j|`. -/
theorem corollary8_2_quasiclique_prob_ratio {ε : ℝ} (hε : 0 < ε) :
    ∃ n₁ : ℕ, ∀ {V : Type*} [Fintype V] {G : SimpleGraph V} {t l T eU : ℕ} {α : ℝ}
      {u : Fin l → V} {j : Fin t → ℕ},
      n₁ ≤ Fintype.card V →
      (1 / Real.log (Fintype.card V)) ^ ((1 / 2 : ℝ) - ε) ≤ α →
      α ≤ 1 / 2 →
      t = ⌊constC * α ^ (-2 : ℤ) * Real.log (Fintype.card V)⌋₊ →
      SatisfiesExtensionP G α t →
      (l = 0 ∨ l = 2) →
      Function.Injective u →
      j ∈ backwardDegreeSeqs (Fintype.card V) t T l eU α (α / 10) →
      InPM ((seqProcessMeasure G u j).real
          (admissibleQuasicliquesFor G α u j : Set (Fin t → V)))
        ((admissibleQuasicliquesFor G α u j).card / ((admissibleTuplesFor G u j).card : ℝ))
        ((Fintype.card V : ℝ) ^ (-(1 / 7 : ℝ)) *
          ((admissibleQuasicliquesFor G α u j).card /
            ((admissibleTuplesFor G u j).card : ℝ))) := by
  obtain ⟨n₁, hn₁⟩ := martingale_param_bounds hε
  refine ⟨n₁, fun {V} _ {G} {t l T eU} {α} {u} {j} hn hα₁ hα₂ ht hG hl hu hj ↦ ?_⟩
  obtain ⟨_, _, _, ht100, htn, _, _, h4t15, h16, h416, h15, _⟩ := hn₁ hn hα₁ hα₂ ht
  have hlt : l ≤ t := by rcases hl with rfl | rfl <;> omega
  exact (corollary8_2_quasiclique_prob_ratio_aux hlt htn h4t15 h16 h416 h15 hG hu hj).2

private theorem claim8_3_cond_adj_prob_aux {V : Type*} [Fintype V] {G : SimpleGraph V}
    {t l T eU : ℕ} {α : ℝ} {u : Fin l → V} {j : Fin t → ℕ}
    (htn : t ≤ Fintype.card V)
    (h15 : (Fintype.card V : ℝ) ^ (-(1 / 5 : ℝ)) ≤ 1 / 2)
    (h415 : 4 * (Fintype.card V : ℝ) ^ (-(1 / 5 : ℝ)) ≤ (Fintype.card V : ℝ) ^ (-(1 / 7 : ℝ)))
    (hG : SatisfiesExtensionP G α t) (hu : Function.Injective u)
    (hj : j ∈ backwardDegreeSeqs (Fintype.card V) t T l eU α (α / 10))
    (s i : Fin t) :
    ∀ d r : ℕ, d = i.1 - r → s.1 < r → l ≤ r → r ≤ i.1 →
      ∀ {y : Fin r → V}, y ∈ truncatedAdmissible G u j r →
        InPM ((seqProcessMeasure G u j).real ({x | prefixEq x y} ∩ {x | G.Adj (x s) (x i)}) /
            (seqProcessMeasure G u j).real {x | prefixEq x y})
          ((j i : ℝ) / (i.1 : ℝ))
          ((Fintype.card V : ℝ) ^ (-(1 / 7 : ℝ)) * ((j i : ℝ) / (i.1 : ℝ))) := by
  classical
  set n := Fintype.card V
  have hpos_all : ∀ m : ℕ, l ≤ m → ∀ hm : m < t, ∀ z ∈ truncatedAdmissible G u j m,
      0 < (extNeighbors G (tupleFinset z) (j ⟨m, hm⟩)).card := fun _ hlm hmt _ hz ↦
    card_extNeighbors_pos_of_mem_truncatedAdmissible hu hG hj htn h15 hlm hmt hz
  intro d
  induction d with
  | zero =>
    intro r hd hsr hlr hri y hy
    have hreq : r = i.1 := by omega
    subst hreq
    have hy_pos_prob : 0 < (seqProcessMeasure G u j).real {x | prefixEq x y} :=
      seqProcessMeasure_real_prefixEq_pos hu hG hj hlr i.2.le htn h15 hy
    by_cases hj0 : j i = 0
    · have hzero : (seqProcessMeasure G u j).real
          ({x | prefixEq x y} ∩ {x | G.Adj (x s) (x i)}) = 0 := by
        rw [seqProcessMeasure_real_setOf]
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        rcases Finset.mem_filter.mp hx with ⟨hx_adm, _, hadj⟩
        have hxs_mem : x s ∈ tuplePrefix x i.1 := mem_tuplePrefix_iff.mpr ⟨s, hsr, rfl⟩
        have hxi_ext := (mem_admissibleTuplesFor_iff.mp hx_adm).2 i (hlr.trans hri)
        have hdeg0 : inducedDeg G (tuplePrefix x i.1) (x i) = 0 := by
          rw [(mem_extNeighbors_iff.mp hxi_ext).2, hj0]
        rw [inducedDeg_eq_card_filter, Finset.card_eq_zero] at hdeg0
        have hmem : x s ∈ (tuplePrefix x i.1).filter (G.Adj (x i)) :=
          Finset.mem_filter.mpr ⟨hxs_mem, hadj.symm⟩
        rw [hdeg0] at hmem; exact (Finset.notMem_empty _ hmem).elim
      rw [hzero, zero_div, hj0, Nat.cast_zero, zero_div, mul_zero, inPM_iff]; norm_num
    · have hj1 : 1 ≤ j i := Nat.one_le_iff_ne_zero.mpr hj0
      let W := extNeighbors G (tupleFinset y) (j i)
      let Wadj := extNeighborsAdj G (tupleFinset y) (y ⟨s.1, hsr⟩) (j i)
      have hcoord : ∀ v (x : Fin t → V),
          prefixEq x (Fin.snoc (α := fun _ ↦ V) y v) → x s = y ⟨s.1, hsr⟩ ∧ x i = v := by
        intro v x hpre
        have hpre' := (prefixEq_iff_of_le i.2).mp hpre
        refine ⟨?_, ?_⟩
        · have hs1 := hpre' ⟨s.1, Nat.lt_succ_of_lt hsr⟩
          rwa [snoc_mk_lt y v ⟨s.1, hsr⟩] at hs1
        · have hi1 := hpre' ⟨i.1, Nat.lt_succ_self i.1⟩
          rwa [snoc_last'] at hi1
      have hsplit : (seqProcessMeasure G u j).real
            ({x | prefixEq x y} ∩ {x | G.Adj (x s) (x i)}) =
          ∑ v ∈ W, (seqProcessMeasure G u j).real
            ({x | prefixEq x (Fin.snoc (α := fun _ ↦ V) y v)} ∩ {x | G.Adj (x s) (x i)}) :=
        seqProcessMeasure_real_prefixEq_inter_eq_sum_snoc G u j hlr i.2 hy _
      have hterm : ∀ v ∈ W,
          (seqProcessMeasure G u j).real
            ({x | prefixEq x (Fin.snoc (α := fun _ ↦ V) y v)} ∩ {x | G.Adj (x s) (x i)}) =
            if v ∈ Wadj then (seqProcessMeasure G u j).real {x | prefixEq x y} * ((W.card : ℝ)⁻¹)
            else 0 := by
        intro v hv
        have hsnoc_mem := (snoc_mem_truncatedAdmissible_iff hlr i.2).mpr ⟨hy, hv⟩
        by_cases hv_adj : v ∈ Wadj
        · rw [ite_eq_left_iff.mpr (fun h ↦ (h hv_adj).elim)]
          have hadj_v : G.Adj v (y ⟨s.1, hsr⟩) := (mem_extNeighborsAdj_iff.mp hv_adj).2
          have hset_eq : (seqProcessMeasure G u j).real
              ({x | prefixEq x (Fin.snoc (α := fun _ ↦ V) y v)} ∩ {x | G.Adj (x s) (x i)}) =
              (seqProcessMeasure G u j).real
                {x | prefixEq x (Fin.snoc (α := fun _ ↦ V) y v)} := by
            rw [seqProcessMeasure_real_setOf, seqProcessMeasure_real_setOf]
            congr 1; ext x; simp only [Finset.mem_filter]
            refine and_congr_right fun _ ↦ ⟨fun h ↦ h.1, fun hpre ↦ ?_⟩
            rcases hcoord v x hpre with ⟨hxs, hxi⟩
            exact ⟨hpre, by change G.Adj (x s) (x i); rw [hxs, hxi]; exact hadj_v.symm⟩
          rw [hset_eq,
            seqProcessMeasure_real_prefixEq G u j (t - (i.1 + 1)) (i.1 + 1) rfl
              (Nat.le_succ_of_le hlr) i.2
              (fun m hm ↦ hpos_all m ((hlr.trans (Nat.le_succ _)).trans hm)) _ hsnoc_mem,
            seqProcessMeasure_real_prefixEq G u j (t - i.1) i.1 rfl hlr i.2.le
              (fun m hm ↦ hpos_all m (hlr.trans hm)) y hy]
          have hfilt : (Finset.univ.filter fun k : Fin (i.1 + 1) ↦ l ≤ k.1) =
              insert ⟨i.1, Nat.lt_succ_self i.1⟩
                ((Finset.univ.filter fun k : Fin i.1 ↦ l ≤ k.1).image
                  fun k ↦ ⟨k.1, Nat.lt_succ_of_lt k.2⟩) := by
            ext k
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_image, Fin.ext_iff]
            constructor
            · intro hk
              rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp k.2) with h | h
              · exact Or.inr ⟨⟨k.1, h⟩, hk, rfl⟩
              · exact Or.inl h
            · rintro (hk | ⟨k', hk', hk⟩)
              · omega
              · exact hk ▸ hk'
          have hnot : (⟨i.1, Nat.lt_succ_self i.1⟩ : Fin (i.1 + 1)) ∉
              (Finset.univ.filter fun k : Fin i.1 ↦ l ≤ k.1).image
                fun k ↦ ⟨k.1, Nat.lt_succ_of_lt k.2⟩ := by
            simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
              Fin.ext_iff, not_exists, not_and]
            intro k _ _; omega
          rw [hfilt, Finset.prod_insert hnot, Finset.prod_image
            (g := fun k : Fin i.1 ↦ (⟨k.1, Nat.lt_succ_of_lt k.2⟩ : Fin (i.1 + 1)))
            (fun a _ b _ hab ↦ Fin.ext (congrArg (Fin.val : Fin (i.1 + 1) → ℕ) hab))]
          have h_img_prod :
              (∏ k ∈ Finset.univ.filter fun k : Fin i.1 ↦ l ≤ k.1,
                ((extNeighbors G (tuplePrefix (Fin.snoc (α := fun _ ↦ V) y v) k.1)
                  (j ⟨k.1, (Nat.lt_succ_of_lt k.2).trans_le i.2⟩)).card : ℝ)⁻¹) =
              ∏ k ∈ Finset.univ.filter fun k : Fin i.1 ↦ l ≤ k.1,
                ((extNeighbors G (tuplePrefix y k.1)
                  (j ⟨k.1, k.2.trans_le i.2.le⟩)).card : ℝ)⁻¹ :=
            Finset.prod_congr rfl fun k _ ↦ by rw [tuplePrefix_snoc_of_le y v k.2.le]
          rw [h_img_prod, tuplePrefix_snoc_self, mul_comm]
        · rw [ite_eq_right_iff.mpr (fun h ↦ (hv_adj h).elim), seqProcessMeasure_real_setOf]
          refine Finset.sum_eq_zero fun x hx ↦ ?_
          rw [Finset.mem_filter] at hx
          rcases hcoord v x hx.2.1 with ⟨hxs, hxi⟩
          exact (hv_adj (mem_extNeighborsAdj_iff.mpr ⟨hv, by
            rw [← hxi, ← hxs]; exact hx.2.2.symm⟩)).elim
      have hnum_eq : (seqProcessMeasure G u j).real
            ({x | prefixEq x y} ∩ {x | G.Adj (x s) (x i)}) =
          (Wadj.card : ℝ) *
            ((seqProcessMeasure G u j).real {x | prefixEq x y} * ((W.card : ℝ)⁻¹)) := by
        rw [hsplit, Finset.sum_congr rfl hterm, ← Finset.sum_filter,
          Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr
            (fun v hv ↦ (mem_extNeighborsAdj_iff.mp hv).1), Finset.sum_const, nsmul_eq_mul]
      rw [show (seqProcessMeasure G u j).real ({x | prefixEq x y} ∩ {x | G.Adj (x s) (x i)}) /
          (seqProcessMeasure G u j).real {x | prefixEq x y} = (Wadj.card : ℝ) / (W.card : ℝ) by
        rw [hnum_eq]; field_simp [hy_pos_prob.ne']]
      have hpm := (satisfiesExtensionP_iff.mp hG) i.1 (j i)
        (inExtensionRange_of_mem_backwardDegreeSeqs hj hlr i.2) (tupleFinset y)
        (card_tupleFinset_of_mem_truncatedAdmissible hu hy)
      have hμ_pos : 0 < muExt n i.1 (j i) :=
        muExt_pos_of_lt (lt_of_lt_of_le i.2 htn) ((mem_backwardDegreeSeqs_iff.mp hj).2.1 i hlr)
      have hω_nn : 0 ≤ omegaExt n i.1 (j i) := by rw [omegaExt_def]; split_ifs <;> positivity
      have hrat := (inPM_ratio_of_inPM hμ_pos hω_nn (Real.rpow_nonneg (Nat.cast_nonneg n) _)
        h15 h415 hpm.1 (hpm.2 _ (mem_tupleFinset_iff.mpr ⟨⟨s.1, hsr⟩, rfl⟩))).2
      have hrel : omegaExt n i.1 (j i) / muExt n i.1 (j i) = (j i : ℝ) / (i.1 : ℝ) := by
        have hmul := s_mul_omegaExt n i.1 (j i) (by omega) hj1
        have hi_ne : (i.1 : ℝ) ≠ 0 := by exact_mod_cast (by omega : i.1 ≠ 0)
        rw [div_eq_div_iff hμ_pos.ne' hi_ne]; linarith
      rwa [hrel] at hrat
  | succ d ih =>
    intro r hd hsr hlr hri y hy
    have hrt : r < i.1 := by omega
    have hrt_t : r < t := hrt.trans i.2
    let W := extNeighbors G (tupleFinset y) (j ⟨r, hrt_t⟩)
    have hnum := seqProcessMeasure_real_prefixEq_inter_eq_sum_snoc G u j hlr hrt_t hy
      {x | G.Adj (x s) (x i)}
    have hden : (seqProcessMeasure G u j).real {x | prefixEq x y} =
        ∑ v ∈ W, (seqProcessMeasure G u j).real
          {x | prefixEq x (Fin.snoc (α := fun _ ↦ V) y v)} := by
      simpa using seqProcessMeasure_real_prefixEq_inter_eq_sum_snoc G u j hlr hrt_t hy Set.univ
    have hterm : ∀ v ∈ W,
        InPM ((seqProcessMeasure G u j).real
            ({x | prefixEq x (Fin.snoc (α := fun _ ↦ V) y v)} ∩ {x | G.Adj (x s) (x i)}) /
            (seqProcessMeasure G u j).real {x | prefixEq x (Fin.snoc (α := fun _ ↦ V) y v)})
          ((j i : ℝ) / (i.1 : ℝ))
          ((n : ℝ) ^ (-(1 / 7 : ℝ)) * ((j i : ℝ) / (i.1 : ℝ))) := fun v hv ↦
      ih (r + 1) (by omega) (Nat.lt_succ_of_lt hsr) (Nat.le_succ_of_le hlr) hrt
        ((snoc_mem_truncatedAdmissible_iff hlr hrt_t).mpr ⟨hy, hv⟩)
    have hpos_v : ∀ v ∈ W,
        0 < (seqProcessMeasure G u j).real {x | prefixEq x (Fin.snoc (α := fun _ ↦ V) y v)} :=
      fun v hv ↦ seqProcessMeasure_real_prefixEq_pos hu hG hj (Nat.le_succ_of_le hlr)
        (Nat.succ_le_of_lt hrt_t) htn h15
        ((snoc_mem_truncatedAdmissible_iff hlr hrt_t).mpr ⟨hy, hv⟩)
    have hden_pos : 0 < (seqProcessMeasure G u j).real {x | prefixEq x y} := by
      rw [hden]; exact Finset.sum_pos hpos_v (Finset.card_pos.mp (hpos_all r hlr hrt_t y hy))
    set μ := (j i : ℝ) / (i.1 : ℝ)
    set err := (n : ℝ) ^ (-(1 / 7 : ℝ)) * μ
    have hprod_pm : ∀ v ∈ W,
        InPM ((seqProcessMeasure G u j).real
            ({x | prefixEq x (Fin.snoc (α := fun _ ↦ V) y v)} ∩ {x | G.Adj (x s) (x i)}))
          (μ * (seqProcessMeasure G u j).real {x | prefixEq x (Fin.snoc (α := fun _ ↦ V) y v)})
          (err * (seqProcessMeasure G u j).real
            {x | prefixEq x (Fin.snoc (α := fun _ ↦ V) y v)}) := fun v hv ↦ by
      have h := (hterm v hv).mul_nonneg_right (hpos_v v hv).le
      rwa [div_mul_cancel₀ _ (hpos_v v hv).ne'] at h
    rw [inPM_iff, le_div_iff₀ hden_pos, div_le_iff₀ hden_pos, hnum, hden,
      Finset.mul_sum, Finset.mul_sum]
    exact ⟨Finset.sum_le_sum fun v hv ↦ by have := (inPM_iff.mp (hprod_pm v hv)).1; linarith,
      Finset.sum_le_sum fun v hv ↦ by have := (inPM_iff.mp (hprod_pm v hv)).2; linarith⟩

/-- Claim 8.3 (`\label{claimNeighbors}`, `Section8.tex:193-287`): conditional probability of
adjacency `G.Adj (x s) (x i)` given an `r`-prefix `y` (`s.1 < r`, `l ≤ r ≤ i.1`). -/
theorem claim8_3_cond_adj_prob {ε : ℝ} (hε : 0 < ε) :
    ∃ n₁ : ℕ, ∀ {V : Type*} [Fintype V] {G : SimpleGraph V} {t l r T eU : ℕ} {α : ℝ}
      {u : Fin l → V} {j : Fin t → ℕ} (s i : Fin t) {y : Fin r → V},
      n₁ ≤ Fintype.card V →
      (1 / Real.log (Fintype.card V)) ^ ((1 / 2 : ℝ) - ε) ≤ α →
      α ≤ 1 / 2 →
      t = ⌊constC * α ^ (-2 : ℤ) * Real.log (Fintype.card V)⌋₊ →
      SatisfiesExtensionP G α t →
      Function.Injective u →
      j ∈ backwardDegreeSeqs (Fintype.card V) t T l eU α (α / 10) →
      s.1 < r → l ≤ r → r ≤ i.1 →
      y ∈ truncatedAdmissible G u j r →
      InPM ((seqProcessMeasure G u j).real ({x | prefixEq x y} ∩ {x | G.Adj (x s) (x i)}) /
          (seqProcessMeasure G u j).real {x | prefixEq x y})
        ((j i : ℝ) / (i.1 : ℝ))
        ((Fintype.card V : ℝ) ^ (-(1 / 7 : ℝ)) * ((j i : ℝ) / (i.1 : ℝ))) := by
  obtain ⟨n₁, hn₁⟩ := martingale_param_bounds hε
  refine ⟨n₁, fun {V} _ {G} {t l r T eU} {α} {u} {j} s i {y}
      hn hα₁ hα₂ ht hG hu hj hsr hlr hri hy ↦ ?_⟩
  obtain ⟨_, _, _, _, htn, _, _, _, _, _, h15, h415, _⟩ := hn₁ hn hα₁ hα₂ ht
  exact claim8_3_cond_adj_prob_aux htn h15 h415 hG hu hj s i (i.1 - r) r rfl hsr hlr hri hy

private lemma prob_adj_of_le_aux {V : Type*} [Fintype V] {G : SimpleGraph V}
    {t l r T eU : ℕ} {α : ℝ} {u : Fin l → V} {j : Fin t → ℕ}
    (htn : t ≤ Fintype.card V)
    (h15 : (Fintype.card V : ℝ) ^ (-(1 / 5 : ℝ)) ≤ 1 / 2)
    (h415 : 4 * (Fintype.card V : ℝ) ^ (-(1 / 5 : ℝ)) ≤ (Fintype.card V : ℝ) ^ (-(1 / 7 : ℝ)))
    (hG : SatisfiesExtensionP G α t) (hu : Function.Injective u)
    (hj : j ∈ backwardDegreeSeqs (Fintype.card V) t T l eU α (α / 10))
    {s i : Fin t} (hsr : s.1 < r) (hlr : l ≤ r) (hri : r ≤ i.1) :
    InPM ((seqProcessMeasure G u j).real {x | G.Adj (x s) (x i)})
      ((j i : ℝ) / (i.1 : ℝ))
      ((Fintype.card V : ℝ) ^ (-(1 / 7 : ℝ)) * ((j i : ℝ) / (i.1 : ℝ))) := by
  set n := Fintype.card V
  have hr_le_t : r ≤ t := hri.trans i.2.le
  have _ : IsProbabilityMeasure (seqProcessMeasure G u j) :=
    isProbabilityMeasure_seqProcessMeasure_of_extensionP hu hG hj (hlr.trans hr_le_t) htn h15
  have hnum := seqProcessMeasure_real_eq_sum_truncatedAdmissible G u j hr_le_t
    {x | G.Adj (x s) (x i)}
  have hden : (1 : ℝ) = ∑ y ∈ truncatedAdmissible G u j r,
      (seqProcessMeasure G u j).real {x | prefixEq x y} := by
    simpa [probReal_univ] using
      seqProcessMeasure_real_eq_sum_truncatedAdmissible G u j hr_le_t Set.univ
  set μ := (j i : ℝ) / (i.1 : ℝ)
  set err := (n : ℝ) ^ (-(1 / 7 : ℝ)) * μ
  have hterm : ∀ y ∈ truncatedAdmissible G u j r,
      InPM ((seqProcessMeasure G u j).real ({x | prefixEq x y} ∩ {x | G.Adj (x s) (x i)}))
        (μ * (seqProcessMeasure G u j).real {x | prefixEq x y})
        (err * (seqProcessMeasure G u j).real {x | prefixEq x y}) := fun y hy ↦ by
    have hcl := claim8_3_cond_adj_prob_aux htn h15 h415 hG hu hj s i (i.1 - r) r rfl
      hsr hlr hri hy
    have hpy_pos := seqProcessMeasure_real_prefixEq_pos hu hG hj hlr hr_le_t htn h15 hy
    have hpm := hcl.mul_nonneg_right hpy_pos.le
    rwa [div_mul_cancel₀ _ hpy_pos.ne'] at hpm
  have hsum_pm : ∀ c : ℝ, c = ∑ y ∈ truncatedAdmissible G u j r,
      c * (seqProcessMeasure G u j).real {x | prefixEq x y} := fun c ↦ by
    rw [← Finset.mul_sum, ← hden, mul_one]
  rw [inPM_iff, hnum]
  refine ⟨?_, ?_⟩
  · rw [hsum_pm (μ - err)]
    exact Finset.sum_le_sum fun y hy ↦ by have := (inPM_iff.mp (hterm y hy)).1; linarith
  · rw [hsum_pm (μ + err)]
    exact Finset.sum_le_sum fun y hy ↦ by have := (inPM_iff.mp (hterm y hy)).2; linarith

/-! ### 2. Degree Expectation, Doob Martingale Concentration, and Proposition 6.8 -/

private theorem claim8_4_deg_expectation_aux {V : Type*} [Fintype V] {G : SimpleGraph V}
    {t l T eU : ℕ} {α : ℝ} {u : Fin l → V} {j : Fin t → ℕ}
    (hα0 : 0 < α) (hα2 : α ≤ 1 / 2) (ht100 : 100 ≤ t) (htn : t ≤ Fintype.card V)
    (hclog12 : 12 ≤ constC * Real.log (Fintype.card V))
    (h15 : (Fintype.card V : ℝ) ^ (-(1 / 5 : ℝ)) ≤ 1 / 2)
    (h415 : 4 * (Fintype.card V : ℝ) ^ (-(1 / 5 : ℝ)) ≤ (Fintype.card V : ℝ) ^ (-(1 / 7 : ℝ)))
    (h17γ : (Fintype.card V : ℝ) ^ (-(1 / 7 : ℝ)) ≤ (α / 10) / 2)
    (hα2t : constC * Real.log (Fintype.card V) - 1 / 4 ≤ α ^ 2 * (t : ℝ))
    (hG : SatisfiesExtensionP G α t) (hl : l = 0 ∨ l = 2) (hu : Function.Injective u)
    (hj : j ∈ backwardDegreeSeqs (Fintype.card V) t T l eU α (α / 10)) (s : Fin t) :
    InPM (∫ x, tupleDeg G s x ∂seqProcessMeasure G u j)
      ((1 / 2 + α) * (t : ℝ)) ((2 * (α / 10) + α ^ 2) * (t : ℝ)) := by
  classical
  set n := Fintype.card V
  set γ : ℝ := α / 10
  have hγ0 : 0 ≤ γ := by dsimp [γ]; linarith
  have hlt : l ≤ t := by rcases hl with rfl | rfl <;> omega
  have hl2 : l ≤ 2 := by rcases hl with rfl | rfl <;> omega
  let _ : MeasurableSpace (Fin t → V) := ⊤
  let _ : IsProbabilityMeasure (seqProcessMeasure G u j) :=
    isProbabilityMeasure_seqProcessMeasure_of_extensionP hu hG hj hlt htn h15
  let s₀ : ℕ := max (s.1 + 1) l
  let F_s : Finset (Fin t) := Finset.univ.filter fun i : Fin t ↦ s₀ ≤ i.1
  let c₀ : ℝ := if hs : l ≤ s.1 then (j s : ℝ)
    else (inducedDeg G (tupleFinset u) (u ⟨s.1, not_le.mp hs⟩) : ℝ)
  have hdeg_ae : tupleDeg G s =ᵐ[seqProcessMeasure G u j]
      fun x ↦ c₀ + ∑ i ∈ F_s, if G.Adj (x s) (x i) then (1 : ℝ) else 0 :=
    ae_of_forall_mem_admissibleTuplesFor G u j fun x hx ↦
      tupleDeg_eq_sum_of_mem_admissibleTuplesFor hu hlt hx s
  have hint_eq : ∫ x, tupleDeg G s x ∂seqProcessMeasure G u j =
      c₀ + ∑ i ∈ F_s, (seqProcessMeasure G u j).real {x | G.Adj (x s) (x i)} := by
    rw [integral_congr_ae hdeg_ae, integral_add (integrable_const c₀) Integrable.of_finite,
      integral_const, probReal_univ, one_smul, integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show (fun x : Fin t → V ↦ if G.Adj (x s) (x i) then (1 : ℝ) else 0) =
        {x : Fin t → V | G.Adj (x s) (x i)}.indicator 1 by ext x; simp [Set.indicator_apply],
      integral_indicator_one MeasurableSet.of_discrete]
  have hhi_term : ∀ i : Fin t, constC * Real.log n ≤ (i.1 : ℝ) → s.1 < i.1 →
      InPM ((seqProcessMeasure G u j).real {x | G.Adj (x s) (x i)}) (1 / 2 + α) (2 * γ) :=
    fun i hclog_i hsi ↦ by
      have hli_i : l ≤ i.1 := by
        have : (l : ℝ) ≤ 2 := by exact_mod_cast hl2
        exact_mod_cast (by linarith : (l : ℝ) ≤ (i.1 : ℝ))
      have hadj := prob_adj_of_le_aux htn h15 h415 hG hu hj (s := s) (i := i) (r := i.1)
        hsi hli_i le_rfl
      have hj_mid := (mem_backwardDegreeSeqs_iff.mp hj).2.2.1 i hli_i hclog_i
      have hi_pos : (0 : ℝ) < (i.1 : ℝ) := by exact_mod_cast (by omega : 0 < i.1)
      rw [inPM_iff] at hadj hj_mid ⊢
      have hj_div : 1 / 2 + α - γ ≤ (j i : ℝ) / (i.1 : ℝ) ∧
          (j i : ℝ) / (i.1 : ℝ) ≤ 1 / 2 + α + γ :=
        ⟨(le_div_iff₀ hi_pos).mpr (by linarith), (div_le_iff₀ hi_pos).mpr (by linarith)⟩
      have hj_ub : (j i : ℝ) / (i.1 : ℝ) ≤ 11 / 10 := by dsimp [γ] at *; linarith
      have h17_ub := mul_le_mul h17γ hj_ub (by positivity) (by linarith)
      constructor <;> linarith
  rw [hint_eq]
  rcases le_or_gt (constC * Real.log n) (s.1 : ℝ) with hs_hi | hs_lo
  · have hls : l ≤ s.1 := by
      have : (l : ℝ) ≤ 2 := by exact_mod_cast hl2
      exact_mod_cast (by linarith : (l : ℝ) ≤ (s.1 : ℝ))
    have hc₀_pm : InPM c₀ ((1 / 2 + α) * (s.1 : ℝ)) ((2 * γ) * (s.1 : ℝ)) := by
      rw [show c₀ = (j s : ℝ) by simp [c₀, hls]]
      exact ((mem_backwardDegreeSeqs_iff.mp hj).2.2.1 s hls hs_hi).mono
        (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
    have hs₀_eq : s₀ = s.1 + 1 := max_eq_left (Nat.le_trans hls (Nat.le_succ s.1))
    have hF_pm := sum_inPM_const F_s fun i hi ↦ by
      have hsi : s.1 + 1 ≤ i.1 := by have := (Finset.mem_filter.mp hi).2; omega
      exact hhi_term i (le_trans hs_hi (by exact_mod_cast Nat.le_of_succ_le hsi)) hsi
    have hcard_r : (F_s.card : ℝ) = (t : ℝ) - 1 - (s.1 : ℝ) := by
      rw [show F_s.card = t - (s.1 + 1) by simp only [F_s, hs₀_eq]; exact card_fin_filter_ge s.2,
        Nat.cast_sub s.2]; push_cast; ring
    have h1_le_α2t : 1 / 2 + α - 2 * γ ≤ α ^ 2 * (t : ℝ) := by
      have : 1 / 2 + α - 2 * γ ≤ 1 := by dsimp [γ]; linarith
      linarith
    rw [inPM_iff] at hc₀_pm hF_pm ⊢; rw [hcard_r] at hF_pm
    have h_lo_alg : ((1 / 2 + α) * (s.1 : ℝ) - 2 * γ * (s.1 : ℝ)) +
        ((t : ℝ) - 1 - (s.1 : ℝ)) * (1 / 2 + α - 2 * γ) =
        (1 / 2 + α) * (t : ℝ) - 2 * γ * (t : ℝ) - (1 / 2 + α - 2 * γ) := by ring
    have h_hi_alg : ((1 / 2 + α) * (s.1 : ℝ) + 2 * γ * (s.1 : ℝ)) +
        ((t : ℝ) - 1 - (s.1 : ℝ)) * (1 / 2 + α + 2 * γ) =
        (1 / 2 + α) * (t : ℝ) + 2 * γ * (t : ℝ) - (1 / 2 + α + 2 * γ) := by ring
    have h0 : 0 ≤ α ^ 2 * (t : ℝ) := by positivity
    have h1 : 0 ≤ 1 / 2 + α + 2 * γ := by dsimp [γ]; linarith
    constructor <;> linarith
  · let A : Finset (Fin t) := Finset.univ.filter fun i : Fin t ↦ (i.1 : ℝ) < constC * Real.log n
    let F_hi : Finset (Fin t) := Finset.univ.filter fun i : Fin t ↦ constC * Real.log n ≤ (i.1 : ℝ)
    let F_lo : Finset (Fin t) := F_s.filter fun i : Fin t ↦ (i.1 : ℝ) < constC * Real.log n
    have hF_hi_sub : F_hi ⊆ F_s := fun i hi ↦ by
      have hsi : s.1 < i.1 := by exact_mod_cast lt_of_lt_of_le hs_lo (Finset.mem_filter.mp hi).2
      have hli : l ≤ i.1 := by
        have : (l : ℝ) ≤ 2 := by exact_mod_cast hl2
        exact_mod_cast (by linarith [(Finset.mem_filter.mp hi).2] : (l : ℝ) ≤ (i.1 : ℝ))
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, max_le hsi hli⟩
    have hFs_eq : F_s = F_hi ∪ F_lo := by
      ext i; simp only [F_s, F_hi, F_lo, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and]
      refine ⟨fun hi ↦ (lt_or_ge (i.1 : ℝ) (constC * Real.log n)).elim
        (fun h ↦ Or.inr ⟨hi, h⟩) Or.inl, ?_⟩
      rintro (h | ⟨hi, _⟩)
      · exact (Finset.mem_filter.mp (hF_hi_sub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))).2
      · exact hi
    have hFs_disj : Disjoint F_hi F_lo := Finset.disjoint_left.mpr fun i h1 h2 ↦
      by linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
    have hA_disj : Disjoint A F_hi := Finset.disjoint_left.mpr fun i h1 h2 ↦
      by linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
    have hK_sum : A.card + F_hi.card = t := by
      have hA_un : A ∪ F_hi = Finset.univ := by
        ext i; simp [A, F_hi, lt_or_ge]
      rw [← Finset.card_union_of_disjoint hA_disj, hA_un, Finset.card_fin]
    have hK_le : (A.card : ℝ) ≤ constC * Real.log n + 1 := by
      have hsub : A.card ≤ (Finset.range (⌊constC * Real.log n⌋₊ + 1)).card := by
        refine Finset.card_le_card_of_injOn Fin.val (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
        rw [Finset.mem_coe, Finset.mem_filter] at hi
        exact Finset.mem_coe.mpr (Finset.mem_range.mpr
          (by exact_mod_cast lt_trans hi.2 (Nat.lt_floor_add_one _)))
      rw [Finset.card_range] at hsub
      have h1 : (A.card : ℝ) ≤ (⌊constC * Real.log n⌋₊ : ℝ) + 1 := by exact_mod_cast hsub
      linarith [Nat.floor_le (by linarith : 0 ≤ constC * Real.log n)]
    have hc₀_nn : 0 ≤ c₀ := by dsimp [c₀]; split_ifs <;> exact Nat.cast_nonneg _
    have hc₀_Flo : c₀ + (F_lo.card : ℝ) ≤ (A.card : ℝ) - 1 := by
      have hFlo_sub : F_lo ⊆ A := fun i hi ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
      by_cases hls : l ≤ s.1
      · have hc₀_le : c₀ ≤ (s.1 : ℝ) := by
          simp only [c₀, hls, ↓reduceDIte]
          exact_mod_cast (mem_backwardDegreeSeqs_iff.mp hj).2.1 s hls
        let P_s : Finset (Fin t) := Finset.univ.filter fun i : Fin t ↦ i.1 < s.1 + 1
        have hP_sub : P_s ⊆ A := fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          lt_of_le_of_lt (by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_filter.mp hi).2) hs_lo⟩
        have hPF_disj : Disjoint P_s F_lo := Finset.disjoint_left.mpr fun i h1 h2 ↦ by
          have := (Finset.mem_filter.mp h1).2
          have := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2; omega
        have hP_card : P_s.card = s.1 + 1 := card_fin_filter_lt s.2
        have hcard_le : s.1 + 1 + F_lo.card ≤ A.card := by
          rw [← hP_card, ← Finset.card_union_of_disjoint hPF_disj]
          exact Finset.card_le_card (Finset.union_subset hP_sub hFlo_sub)
        have hcard_r : (s.1 : ℝ) + 1 + (F_lo.card : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hcard_le
        linarith
      · have hl_eq : l = 2 := hl.resolve_left (fun h ↦ hls (h ▸ Nat.zero_le _))
        have hs_lt : s.1 < l := not_le.mp hls
        have hc₀_le : c₀ ≤ 1 := by
          simp only [c₀, hls, ↓reduceDIte]
          have hsub : (tupleFinset u).filter (G.Adj (u ⟨s.1, hs_lt⟩)) ⊆
              (tupleFinset u).erase (u ⟨s.1, hs_lt⟩) := fun w hw ↦
            Finset.mem_erase.mpr ⟨fun heq ↦ G.loopless.irrefl _ (heq ▸ (Finset.mem_filter.mp hw).2),
              (Finset.mem_filter.mp hw).1⟩
          have hcard_u : (tupleFinset u).card = 2 := by
            have himg : tupleFinset u = Finset.univ.image u := by ext w; simp [mem_tupleFinset_iff]
            rw [himg, Finset.card_image_of_injective _ hu, Finset.card_fin, hl_eq]
          have h_er := Finset.card_erase_of_mem (s := tupleFinset u)
            (mem_tupleFinset_iff.mpr ⟨⟨s.1, hs_lt⟩, rfl⟩)
          rw [hcard_u] at h_er
          have hdeg_le : inducedDeg G (tupleFinset u) (u ⟨s.1, hs_lt⟩) ≤ 1 := by
            rw [inducedDeg_eq_card_filter]; exact (Finset.card_le_card hsub).trans (by omega)
          exact_mod_cast hdeg_le
        let P_2 : Finset (Fin t) := Finset.univ.filter fun i : Fin t ↦ i.1 < 2
        have hP_sub : P_2 ⊆ A := fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by linarith [show (i.1 : ℝ) < 2 by exact_mod_cast (Finset.mem_filter.mp hi).2]⟩
        have hPF_disj : Disjoint P_2 F_lo := Finset.disjoint_left.mpr fun i h1 h2 ↦ by
          have := (Finset.mem_filter.mp h1).2
          have := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
          have : s₀ = 2 := by simp [s₀, hl_eq]; omega
          omega
        have hP2_card : P_2.card = 2 := card_fin_filter_lt (by omega : 2 ≤ t)
        have hcard_le : 2 + F_lo.card ≤ A.card := by
          rw [← hP2_card, ← Finset.card_union_of_disjoint hPF_disj]
          exact Finset.card_le_card (Finset.union_subset hP_sub hFlo_sub)
        have hcard_r : 2 + (F_lo.card : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hcard_le
        linarith
    have hFhi_pm := sum_inPM_const F_hi fun i hi ↦ hhi_term i (Finset.mem_filter.mp hi).2
      (by exact_mod_cast lt_of_lt_of_le hs_lo (Finset.mem_filter.mp hi).2)
    have hFlo_nn : 0 ≤ ∑ i ∈ F_lo, (seqProcessMeasure G u j).real {x | G.Adj (x s) (x i)} :=
      Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg
    have hFlo_le : ∑ i ∈ F_lo, (seqProcessMeasure G u j).real {x | G.Adj (x s) (x i)} ≤
        (F_lo.card : ℝ) :=
      (Finset.sum_le_sum fun _ _ ↦ measureReal_le_one).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul, mul_one])
    have hF_r : (F_hi.card : ℝ) = (t : ℝ) - (A.card : ℝ) := by
      linarith [show (A.card : ℝ) + (F_hi.card : ℝ) = (t : ℝ) by exact_mod_cast hK_sum]
    rw [inPM_iff, hF_r] at hFhi_pm
    rw [hFs_eq, Finset.sum_union hFs_disj, inPM_iff]
    constructor
    · have hM_le : 1 / 2 + α - 2 * γ ≤ 9 / 10 := by dsimp [γ]; linarith
      have hA_tail : (A.card : ℝ) * (1 / 2 + α - 2 * γ) ≤ α ^ 2 * (t : ℝ) := by
        linarith [mul_le_mul hK_le hM_le (by dsimp [γ]; linarith) (by positivity)]
      have halg : ((t : ℝ) - (A.card : ℝ)) * (1 / 2 + α - 2 * γ) =
          (1 / 2 + α) * (t : ℝ) - 2 * γ * (t : ℝ) - (A.card : ℝ) * (1 / 2 + α - 2 * γ) := by
        ring
      linarith
    · have h1mM : 1 - (1 / 2 + α + 2 * γ) ≤ 1 / 2 := by dsimp [γ]; linarith
      have hA_tail : (A.card : ℝ) * (1 - (1 / 2 + α + 2 * γ)) - 1 ≤ α ^ 2 * (t : ℝ) := by
        rcases le_or_gt (1 - (1 / 2 + α + 2 * γ)) 0 with hneg | hpos
        · exact le_trans (sub_le_self _ zero_le_one)
            (le_trans (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hneg) (by positivity))
        · linarith [mul_le_mul hK_le h1mM hpos.le (by positivity)]
      have halg : (A.card : ℝ) - 1 + ((t : ℝ) - (A.card : ℝ)) * (1 / 2 + α + 2 * γ) =
          (1 / 2 + α) * (t : ℝ) + 2 * γ * (t : ℝ) +
            ((A.card : ℝ) * (1 - (1 / 2 + α + 2 * γ)) - 1) := by ring
      linarith

/-- Claim 8.4 (`\label{claim: martingaleexp}`, `Section8.tex:299-306, 345-388`): expected degree of
`x_s` in `{x_0, ..., x_{t-1}}` is `(1/2 + α ± (2γ + α²)) t`. -/
theorem claim8_4_deg_expectation {ε : ℝ} (hε : 0 < ε) :
    ∃ n₁ : ℕ, ∀ {V : Type*} [Fintype V] {G : SimpleGraph V} {t l T eU : ℕ} {α : ℝ}
      {u : Fin l → V} {j : Fin t → ℕ} (s : Fin t),
      n₁ ≤ Fintype.card V →
      (1 / Real.log (Fintype.card V)) ^ ((1 / 2 : ℝ) - ε) ≤ α →
      α ≤ 1 / 2 →
      t = ⌊constC * α ^ (-2 : ℤ) * Real.log (Fintype.card V)⌋₊ →
      SatisfiesExtensionP G α t →
      (l = 0 ∨ l = 2) →
      Function.Injective u →
      j ∈ backwardDegreeSeqs (Fintype.card V) t T l eU α (α / 10) →
      InPM (∫ x, tupleDeg G s x ∂seqProcessMeasure G u j)
        ((1 / 2 + α) * (t : ℝ)) ((2 * (α / 10) + α ^ 2) * (t : ℝ)) := by
  obtain ⟨n₁, hn₁⟩ := martingale_param_bounds hε
  refine ⟨n₁, fun {V} _ {G} {t l T eU} {α} {u} {j} s hn hα₁ hα₂ ht hG hl hu hj ↦ ?_⟩
  obtain ⟨_, _, hα0, ht100, htn, _, hclog12, _, _, _, h15, h415, h17γ, hα2t, _⟩ :=
    hn₁ hn hα₁ hα₂ ht
  exact claim8_4_deg_expectation_aux hα0 hα₂ ht100 htn hclog12 h15 h415 h17γ hα2t hG hl hu hj s

private def prefixFun {V : Type*} {t : ℕ} (m : ℕ) (x : Fin t → V) : Fin (min m t) → V :=
  fun k ↦ x ⟨k.1, lt_of_lt_of_le k.2 (min_le_right m t)⟩

private def doobFiltration (V : Type*) (t s₀ : ℕ) :
    Filtration ℕ (⊤ : MeasurableSpace (Fin t → V)) where
  seq k := match k with
    | 0 => ⊥
    | k + 1 => MeasurableSpace.comap (prefixFun (s₀ + k)) ⊤
  mono' a b hab := by
    cases a with
    | zero => exact bot_le
    | succ k₁ =>
      cases b with
      | zero => omega
      | succ k₂ =>
        have hk : k₁ ≤ k₂ := Nat.le_of_succ_le_succ hab
        have hmin : min (s₀ + k₁) t ≤ min (s₀ + k₂) t := min_le_min_right t (by omega)
        let restrict : (Fin (min (s₀ + k₂) t) → V) → (Fin (min (s₀ + k₁) t) → V) :=
          fun y r ↦ y ⟨r.1, lt_of_lt_of_le r.2 hmin⟩
        have hcomp : prefixFun (s₀ + k₁) = restrict ∘ prefixFun (s₀ + k₂) := by ext x r; rfl
        have hm_r : @Measurable _ _ ⊤ ⊤ restrict := fun _ _ ↦ trivial
        change MeasurableSpace.comap (prefixFun (s₀ + k₁)) ⊤ ≤
          MeasurableSpace.comap (prefixFun (s₀ + k₂)) ⊤
        rw [hcomp, ← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono hm_r.comap_le
  le' _ := le_top

private lemma doobFiltration_eq_top {V : Type*} {t s₀ k : ℕ} (hk : t ≤ s₀ + k) :
    (doobFiltration V t s₀) (k + 1) = ⊤ := by
  refine le_antisymm le_top fun A _ ↦ ?_
  change MeasurableSet[MeasurableSpace.comap (prefixFun (s₀ + k)) ⊤] A
  rw [MeasurableSpace.measurableSet_comap]
  exact ⟨prefixFun (s₀ + k) '' A, trivial, Set.preimage_image_eq A fun x₁ x₂ heq ↦
    funext fun r ↦ congrFun heq ⟨r.1, lt_min (lt_of_lt_of_le r.2 hk) r.2⟩⟩

private lemma setIntegral_finset_biUnion_discrete {α E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {m₀ : MeasurableSpace α} {μ : Measure α}
    {ι : Type*} (T : Finset ι) {S : ι → Set α}
    (hS_meas : ∀ y ∈ T, MeasurableSet (S y))
    (hS_disj : (T : Set ι).PairwiseDisjoint S) {f : α → E} (hf : Integrable f μ) :
    ∫ z in ⋃ y ∈ T, S y, f z ∂μ = ∑ y ∈ T, ∫ z in S y, f z ∂μ := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a T ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    have hT_meas : MeasurableSet (⋃ y ∈ T, S y) := MeasurableSet.biUnion
      (Finset.countable_toSet T) fun y hy ↦ hS_meas y (Finset.mem_insert_of_mem hy)
    have hdisj : Disjoint (S a) (⋃ y ∈ T, S y) := Set.disjoint_iUnion₂_right.2 fun y hy ↦
      hS_disj (Finset.mem_insert_self a T) (Finset.mem_insert_of_mem hy) (fun h ↦ ha (h ▸ hy))
    rw [setIntegral_union hdisj hT_meas hf.integrableOn hf.integrableOn,
      ih (fun y hy ↦ hS_meas y (Finset.mem_insert_of_mem hy))
        (hS_disj.subset (Finset.subset_insert a T))]

private lemma condExp_comap_prefixFun_ae_eq {V : Type*} [Finite V]
    {t m : ℕ} (P : @Measure (Fin t → V) ⊤) [IsProbabilityMeasure P] (f : (Fin t → V) → ℝ) :
    (fun x : Fin t → V ↦
      if P.real {z | prefixFun m z = prefixFun m x} = 0 then 0
      else (∫ z in {z | prefixFun m z = prefixFun m x}, f z ∂P) /
        P.real {z | prefixFun m z = prefixFun m x}) =ᵐ[P]
      P[f | MeasurableSpace.comap (prefixFun m) ⊤] := by
  classical
  let _ : MeasurableSpace (Fin t → V) := ⊤
  let _ := Fintype.ofFinite V
  let g₀ : (Fin (min m t) → V) → ℝ := fun y ↦
    if P.real {z | prefixFun m z = y} = 0 then 0
    else (∫ z in {z | prefixFun m z = y}, f z ∂P) / P.real {z | prefixFun m z = y}
  let g : (Fin t → V) → ℝ := g₀ ∘ prefixFun m
  have hm_g₀ : @Measurable (Fin (min m t) → V) ℝ ⊤ inferInstance g₀ := fun _ _ ↦ trivial
  refine ae_eq_condExp_of_forall_setIntegral_eq le_top Integrable.of_finite
    (fun _ _ _ ↦ Integrable.of_finite.integrableOn) (fun A hA _ ↦ ?_)
    (hm_g₀.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable.aestronglyMeasurable
  rw [MeasurableSpace.measurableSet_comap] at hA; obtain ⟨B, _, rfl⟩ := hA
  let T : Finset (Fin (min m t) → V) := Finset.univ.filter fun y ↦ y ∈ B
  have hA_un : prefixFun (V := V) (t := t) m ⁻¹' B = ⋃ y ∈ T, {z | prefixFun m z = y} := by
    ext z; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_ofPred_eq, T, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact ⟨fun hz ↦ ⟨prefixFun m z, hz, rfl⟩, fun ⟨y, hy, hzy⟩ ↦ hzy ▸ hy⟩
  have hdisj : (T : Set (Fin (min m t) → V)).PairwiseDisjoint
      fun y ↦ {z | prefixFun m z = y} := fun _ _ _ _ hne ↦ by
    change Disjoint _ _; rw [Set.disjoint_left]; exact fun _ h1 h2 ↦ hne (h1.symm.trans h2)
  rw [hA_un]
  change ∫ x in ⋃ y ∈ T, {z | prefixFun m z = y}, g x ∂P =
    ∫ x in ⋃ y ∈ T, {z | prefixFun m z = y}, f x ∂P
  rw [setIntegral_finset_biUnion_discrete T (fun _ _ ↦ MeasurableSet.of_discrete) hdisj
      Integrable.of_finite,
    setIntegral_finset_biUnion_discrete T (fun _ _ ↦ MeasurableSet.of_discrete) hdisj
      Integrable.of_finite]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hP0 : P.real {z | prefixFun m z = y} = 0
  · have hP_meas0 : P {z | prefixFun m z = y} = 0 :=
      (measureReal_eq_zero_iff (measure_ne_top P _)).mp hP0
    rw [setIntegral_measure_zero g hP_meas0, setIntegral_measure_zero f hP_meas0]
  · have hg_on : Set.EqOn g (fun _ ↦ g₀ y) {z | prefixFun m z = y} := fun z hz ↦ by
      change g₀ (prefixFun m z) = g₀ y; rw [Set.mem_ofPred_eq] at hz; rw [hz]
    rw [setIntegral_congr_fun MeasurableSet.of_discrete hg_on, setIntegral_const, smul_eq_mul,
      show g₀ y = (∫ z in {z | prefixFun m z = y}, f z ∂P) / P.real {z | prefixFun m z = y} by
        simp [g₀, hP0], mul_div_cancel₀ _ hP0]

private lemma condExp_finset_sum_ae {V : Type*} [Finite V] {t : ℕ}
    (P : @Measure (Fin t → V) ⊤) [IsFiniteMeasure P] (m : MeasurableSpace (Fin t → V))
    (f : Fin t → (Fin t → V) → ℝ) (S : Finset (Fin t)) :
    P[fun x ↦ ∑ i ∈ S, f i x | m] =ᵐ[P] fun x ↦ ∑ i ∈ S, P[f i | m] x := by
  classical
  let _ : MeasurableSpace (Fin t → V) := ⊤
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    let hz : (fun _ : Fin t → V ↦ (0 : ℝ)) = 0 := rfl
    rw [hz, condExp_zero (μ := P) (m := m)]
  | @insert a S ha ih =>
    simp_rw [Finset.sum_insert ha]
    have hadd : P[fun x ↦ f a x + ∑ i ∈ S, f i x | m] =ᵐ[P]
        fun x ↦ P[f a | m] x + P[fun x ↦ ∑ i ∈ S, f i x | m] x :=
      condExp_add (Integrable.of_finite (μ := P)) (Integrable.of_finite (μ := P)) m
    filter_upwards [hadd, ih] with x hx1 hx2; rw [hx1, hx2]

private lemma condExp_ind_prefixProj {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {t l T eU : ℕ} {α : ℝ} {u : Fin l → V} {j : Fin t → ℕ}
    (htn : t ≤ Fintype.card V) (h15 : (Fintype.card V : ℝ) ^ (-(1 / 5 : ℝ)) ≤ 1 / 2)
    (hG : SatisfiesExtensionP G α t) (hu : Function.Injective u)
    (hj : j ∈ backwardDegreeSeqs (Fintype.card V) t T l eU α (α / 10))
    (s i : Fin t) {m : ℕ} (hm : m ≤ t) (hlm : l ≤ m) :
    let P := seqProcessMeasure G u j
    P[(fun x ↦ if G.Adj (x s) (x i) then (1 : ℝ) else 0) |
        MeasurableSpace.comap (prefixFun m) ⊤] =ᵐ[P]
      fun x ↦ P.real ({z | prefixEq z (prefixProj m hm x)} ∩ {z | G.Adj (z s) (z i)}) /
        P.real {z | prefixEq z (prefixProj m hm x)} := by
  classical
  let _ : MeasurableSpace (Fin t → V) := ⊤
  let _ : IsProbabilityMeasure (seqProcessMeasure G u j) :=
    isProbabilityMeasure_seqProcessMeasure_of_extensionP hu hG hj (hlm.trans hm) htn h15
  set P := seqProcessMeasure G u j
  let ind : (Fin t → V) → ℝ := fun x ↦ if G.Adj (x s) (x i) then 1 else 0
  filter_upwards [condExp_comap_prefixFun_ae_eq (m := m) P ind,
    ae_of_forall_mem_admissibleTuplesFor G u j (fun x hx ↦ hx)] with x hce_x hx_adm
  rw [← hce_x]
  have hset_eq : {z : Fin t → V | prefixFun m z = prefixFun m x} =
      {z | prefixEq z (prefixProj m hm x)} := by
    ext z; rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, prefixEq_iff_prefixProj_eq hm]
    refine ⟨fun heq ↦ funext fun k ↦ ?_, fun heq ↦ funext fun k ↦ ?_⟩
    · rw [prefixProj_apply, prefixProj_apply]
      exact congrFun heq ⟨k.1, lt_min k.2 (k.2.trans_le hm)⟩
    · have hk := congrFun heq ⟨k.1, lt_of_lt_of_le k.2 (min_le_left m t)⟩
      rwa [prefixProj_apply, prefixProj_apply] at hk
  have hp_pos := seqProcessMeasure_real_prefixEq_pos hu hG hj hlm hm htn h15
    (prefixProj_mem_truncatedAdmissible hm hx_adm)
  rw [hset_eq, ite_eq_right_iff.mpr (fun h ↦ (hp_pos.ne' h).elim),
    show ind = {z : Fin t → V | G.Adj (z s) (z i)}.indicator 1 by
      ext z; simp [ind, Set.indicator_apply],
    setIntegral_indicator MeasurableSet.of_discrete, Set.inter_comm,
    ← integral_indicator MeasurableSet.of_discrete,
    integral_indicator_one MeasurableSet.of_discrete, Set.inter_comm]

private theorem claim8_5_deg_concentration_aux {V : Type*} [Fintype V] {G : SimpleGraph V}
    {t l T eU : ℕ} {α : ℝ} {u : Fin l → V} {j : Fin t → ℕ}
    (hα0 : 0 < α) (ht100 : 100 ≤ t) (htn : t ≤ Fintype.card V)
    (h15 : (Fintype.card V : ℝ) ^ (-(1 / 5 : ℝ)) ≤ 1 / 2)
    (h415 : 4 * (Fintype.card V : ℝ) ^ (-(1 / 5 : ℝ)) ≤ (Fintype.card V : ℝ) ^ (-(1 / 7 : ℝ)))
    (h2t17 : 2 * (t : ℝ) * (Fintype.card V : ℝ) ^ (-(1 / 7 : ℝ)) ≤ 1 / 5)
    (hlog2γ : Real.log 2 ≤ (5 / 96 : ℝ) * ((α / 10) ^ 2 * (t : ℝ)))
    (hG : SatisfiesExtensionP G α t) (hl : l = 0 ∨ l = 2) (hu : Function.Injective u)
    (hj : j ∈ backwardDegreeSeqs (Fintype.card V) t T l eU α (α / 10)) (s : Fin t) :
    (seqProcessMeasure G u j).real
        {x | ((α / 10) / 2) * (t : ℝ) <
          |tupleDeg G s x - ∫ y, tupleDeg G s y ∂seqProcessMeasure G u j|} <
      Real.exp (-((α / 10) ^ 2 / 32) * (t : ℝ)) := by
  classical
  set n := Fintype.card V
  set γ : ℝ := α / 10
  have hlt : l ≤ t := by rcases hl with rfl | rfl <;> omega
  let _ : MeasurableSpace (Fin t → V) := ⊤
  let _ : IsProbabilityMeasure (seqProcessMeasure G u j) :=
    isProbabilityMeasure_seqProcessMeasure_of_extensionP hu hG hj hlt htn h15
  set P := seqProcessMeasure G u j
  let s₀ : ℕ := max (s.1 + 1) l
  have hs₀_le : s₀ ≤ t := max_le s.2 hlt
  have hls₀ : l ≤ s₀ := le_max_right _ _
  have hss₀ : s.1 < s₀ := lt_of_lt_of_le (Nat.lt_succ_self s.1) (le_max_left _ _)
  let N : ℕ := t - s₀ + 1
  have hN_pos : 1 ≤ N := by omega
  have hN_le : N ≤ t := by have : 1 ≤ s₀ := le_trans (Nat.succ_pos s.1) (le_max_left _ _); omega
  let ℱ := doobFiltration V t s₀
  let F_s : Finset (Fin t) := Finset.univ.filter fun i : Fin t ↦ s₀ ≤ i.1
  let c₀ : ℝ := if hs : l ≤ s.1 then (j s : ℝ)
    else (inducedDeg G (tupleFinset u) (u ⟨s.1, not_le.mp hs⟩) : ℝ)
  let ind : Fin t → (Fin t → V) → ℝ := fun i x ↦ if G.Adj (x s) (x i) then 1 else 0
  let M : ℕ → (Fin t → V) → ℝ := fun k ↦ P[tupleDeg G s | ℱ k]
  have hM : Martingale M ℱ P := martingale_condExp _ ℱ P
  have hM0 : M 0 = fun _ ↦ ∫ y, tupleDeg G s y ∂P := condExp_bot (tupleDeg G s)
  have hMN : M N = tupleDeg G s := by
    change P[tupleDeg G s | ℱ ((t - s₀) + 1)] = tupleDeg G s
    rw [doobFiltration_eq_top (by omega : t ≤ s₀ + (t - s₀))]
    exact condExp_of_stronglyMeasurable le_rfl
      (Measurable.stronglyMeasurable fun _ _ ↦ MeasurableSet.of_discrete) Integrable.of_finite
  have hdeg_ae : tupleDeg G s =ᵐ[P] fun x ↦ c₀ + ∑ i ∈ F_s, ind i x :=
    ae_of_forall_mem_admissibleTuplesFor G u j fun x hx ↦
      tupleDeg_eq_sum_of_mem_admissibleTuplesFor hu hlt hx s
  have hM_sum_ae : ∀ k : ℕ, M k =ᵐ[P] fun x ↦ c₀ + ∑ i ∈ F_s, P[ind i | ℱ k] x := fun k ↦ by
    have hc := condExp_congr_ae hdeg_ae (m := ℱ k)
    have hadd : P[fun x ↦ c₀ + ∑ i ∈ F_s, ind i x | ℱ k] =ᵐ[P]
        fun x ↦ P[fun _ ↦ c₀ | ℱ k] x + P[fun x ↦ ∑ i ∈ F_s, ind i x | ℱ k] x :=
      condExp_add (integrable_const c₀) Integrable.of_finite (ℱ k)
    have hconst : P[fun _ : Fin t → V ↦ c₀ | ℱ k] = fun _ ↦ c₀ := condExp_const (ℱ.le k) c₀
    filter_upwards [hc, hadd, condExp_finset_sum_ae P (ℱ k) ind F_s] with x hx1 hx2 hx3
    change P[tupleDeg G s | ℱ k] x = c₀ + ∑ i ∈ F_s, P[ind i | ℱ k] x
    rw [hx1, hx2, hconst, hx3]
  have hdiff_2 : ∀ (i : Fin t) (a b : ℝ),
      |a - (j i : ℝ) / (i.1 : ℝ)| ≤ (n : ℝ) ^ (-(1 / 7 : ℝ)) * ((j i : ℝ) / (i.1 : ℝ)) →
      |b - (j i : ℝ) / (i.1 : ℝ)| ≤ (n : ℝ) ^ (-(1 / 7 : ℝ)) * ((j i : ℝ) / (i.1 : ℝ)) →
      l ≤ i.1 → |a - b| ≤ 2 * (n : ℝ) ^ (-(1 / 7 : ℝ)) := fun i a b ha hb hli ↦ by
    have hji_le : (j i : ℝ) / (i.1 : ℝ) ≤ 1 := by
      rcases eq_or_ne i.1 0 with hi0 | hi0
      · simp [hi0]
      · rw [div_le_one (by exact_mod_cast Nat.pos_of_ne_zero hi0)]
        exact_mod_cast (mem_backwardDegreeSeqs_iff.mp hj).2.1 i hli
    have hprod := mul_le_of_le_one_right (Real.rpow_nonneg (Nat.cast_nonneg n) (-(1 / 7 : ℝ)))
      hji_le
    have htri := abs_sub_le a ((j i : ℝ) / (i.1 : ℝ)) b
    rw [abs_sub_comm ((j i : ℝ) / (i.1 : ℝ)) b] at htri; linarith
  have hc_bound : ∀ k : ℕ, k < N → ∀ᵐ x ∂P, |M (k + 1) x - M k x| ≤ ((6 / 5 : ℝ≥0) : ℝ) := by
    intro k hk
    cases k with
    | zero =>
      have hfin_ae : ∀ᵐ x ∂P, ∀ i ∈ F_s, P[ind i | ℱ 1] x =
          P.real ({z | prefixEq z (prefixProj s₀ hs₀_le x)} ∩ {z | G.Adj (z s) (z i)}) /
            P.real {z | prefixEq z (prefixProj s₀ hs₀_le x)} :=
        (ae_ball_iff F_s.countable_toSet).mpr fun i _ ↦
          condExp_ind_prefixProj htn h15 hG hu hj s i hs₀_le hls₀
      have hfin0_ae : ∀ᵐ x ∂P, ∀ i ∈ F_s,
          P[ind i | ℱ 0] x = P.real {z | G.Adj (z s) (z i)} :=
        (ae_ball_iff F_s.countable_toSet).mpr fun i _ ↦ Filter.Eventually.of_forall fun _ ↦ by
          change P[ind i | ⊥] _ = _; rw [condExp_bot (ind i)]
          have hind_eq : ind i = {z : Fin t → V | G.Adj (z s) (z i)}.indicator 1 := by
            ext z; simp [ind, Set.indicator_apply]
          rw [hind_eq, integral_indicator_one MeasurableSet.of_discrete]
      have hadm := ae_of_forall_mem_admissibleTuplesFor G u j (fun x hx ↦ hx)
      filter_upwards [hM_sum_ae 1, hM_sum_ae 0, hfin_ae, hfin0_ae, hadm] with
          x hx1 hx0 h1 h0 hx_adm
      rw [hx1, hx0, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      have hterm_le : ∀ i ∈ F_s,
          |P[ind i | ℱ 1] x - P[ind i | ℱ 0] x| ≤ 2 * (n : ℝ) ^ (-(1 / 7 : ℝ)) := fun i hi ↦ by
        have hs₀_i : s₀ ≤ i.1 := (Finset.mem_filter.mp hi).2
        have hcl1 := claim8_3_cond_adj_prob_aux htn h15 h415 hG hu hj s i (i.1 - s₀) s₀ rfl
          hss₀ hls₀ hs₀_i (prefixProj_mem_truncatedAdmissible hs₀_le hx_adm)
        have hcl0 := prob_adj_of_le_aux htn h15 h415 hG hu hj (s := s) (i := i) (r := s₀)
          hss₀ hls₀ hs₀_i
        rw [h1 i hi, h0 i hi]; rw [inPM_iff_abs_sub_le] at hcl1 hcl0
        exact hdiff_2 i _ _ hcl1 hcl0 (hls₀.trans hs₀_i)
      have hFc : (F_s.card : ℝ) ≤ (t : ℝ) :=
        by exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
      calc |∑ i ∈ F_s, (P[ind i | ℱ 1] x - P[ind i | ℱ 0] x)|
          ≤ ∑ i ∈ F_s, |P[ind i | ℱ 1] x - P[ind i | ℱ 0] x| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ (F_s.card : ℝ) * (2 * (n : ℝ) ^ (-(1 / 7 : ℝ))) := by
            simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hterm_le
        _ ≤ (t : ℝ) * (2 * (n : ℝ) ^ (-(1 / 7 : ℝ))) :=
            mul_le_mul_of_nonneg_right hFc (by positivity)
        _ ≤ ((6 / 5 : ℝ≥0) : ℝ) := by norm_num; linarith
    | succ k' =>
      let m := s₀ + k'
      have hm_lt : m < t := by omega
      have hm1_le : m + 1 ≤ t := hm_lt
      have hm_le : m ≤ t := hm_lt.le
      have hlm : l ≤ m := hls₀.trans (Nat.le_add_right _ _)
      have hlm1 : l ≤ m + 1 := hlm.trans (Nat.le_succ m)
      have hsm : s.1 < m := lt_of_lt_of_le hss₀ (Nat.le_add_right _ _)
      have hsm1 : s.1 < m + 1 := hsm.trans (Nat.lt_succ_self m)
      have hterm1_ae : ∀ᵐ x ∂P, ∀ i ∈ F_s, P[ind i | ℱ (k' + 1)] x =
          P.real ({z | prefixEq z (prefixProj m hm_le x)} ∩ {z | G.Adj (z s) (z i)}) /
            P.real {z | prefixEq z (prefixProj m hm_le x)} :=
        (ae_ball_iff F_s.countable_toSet).mpr fun i _ ↦
          condExp_ind_prefixProj htn h15 hG hu hj s i hm_le hlm
      have hterm2_ae : ∀ᵐ x ∂P, ∀ i ∈ F_s, P[ind i | ℱ (k' + 2)] x =
          P.real ({z | prefixEq z (prefixProj (m + 1) hm1_le x)} ∩ {z | G.Adj (z s) (z i)}) /
            P.real {z | prefixEq z (prefixProj (m + 1) hm1_le x)} :=
        (ae_ball_iff F_s.countable_toSet).mpr fun i _ ↦ by
          have hce := condExp_ind_prefixProj htn h15 hG hu hj s i hm1_le hlm1
          change ∀ᵐ x ∂P,
            P[ind i | MeasurableSpace.comap (prefixFun (s₀ + (k' + 1))) ⊤] x = _
          rwa [show s₀ + (k' + 1) = m + 1 from (Nat.add_assoc s₀ k' 1).symm]
      have hadm := ae_of_forall_mem_admissibleTuplesFor G u j (fun x hx ↦ hx)
      filter_upwards [hM_sum_ae (k' + 2), hM_sum_ae (k' + 1), hterm2_ae, hterm1_ae, hadm] with
          x hx2 hx1 h2 h1 hx_adm
      rw [hx2, hx1, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      have hterm_lt : ∀ i ∈ F_s, i.1 < m →
          P[ind i | ℱ (k' + 2)] x - P[ind i | ℱ (k' + 1)] x = 0 := fun i hi him ↦ by
        have hdet : ∀ (q : ℕ) (hq : q ≤ t) (hlq : l ≤ q) (hsq : s.1 < q) (hiq : i.1 < q),
            P.real ({z | prefixEq z (prefixProj q hq x)} ∩ {z | G.Adj (z s) (z i)}) /
              P.real {z | prefixEq z (prefixProj q hq x)} =
            if G.Adj (x s) (x i) then 1 else 0 := fun q hq hlq hsq hiq ↦ by
          have hp_pos := seqProcessMeasure_real_prefixEq_pos hu hG hj hlq hq htn h15
            (prefixProj_mem_truncatedAdmissible hq hx_adm)
          have hsame : ∀ z : Fin t → V, prefixEq z (prefixProj q hq x) →
              (G.Adj (z s) (z i) ↔ G.Adj (x s) (x i)) := fun z hz ↦ by
            rw [prefixEq_iff_of_le hq] at hz
            have hzs : z s = x s := by simpa [prefixProj_apply] using hz ⟨s.1, hsq⟩
            have hzi : z i = x i := by simpa [prefixProj_apply] using hz ⟨i.1, hiq⟩
            rw [hzs, hzi]
          by_cases hadj : G.Adj (x s) (x i)
          · have hset : P.real ({z | prefixEq z (prefixProj q hq x)} ∩ {z | G.Adj (z s) (z i)}) =
                P.real {z | prefixEq z (prefixProj q hq x)} := by
              rw [seqProcessMeasure_real_setOf, seqProcessMeasure_real_setOf]
              congr 1; ext z; simp only [Finset.mem_filter]
              exact and_congr_right fun _ ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, (hsame z h).mpr hadj⟩⟩
            rw [ite_eq_left_iff.mpr (fun h ↦ (h hadj).elim), hset, div_self hp_pos.ne']
          · have hset : P.real ({z | prefixEq z (prefixProj q hq x)} ∩ {z | G.Adj (z s) (z i)}) =
                0 := by
              rw [seqProcessMeasure_real_setOf]; refine Finset.sum_eq_zero fun z hz ↦ ?_
              rw [Finset.mem_filter] at hz; exact (hadj ((hsame z hz.2.1).mp hz.2.2)).elim
            rw [ite_eq_right_iff.mpr (fun h ↦ (hadj h).elim), hset, zero_div]
        rw [h2 i hi, h1 i hi, hdet (m + 1) hm1_le hlm1 hsm1 (him.trans (Nat.lt_succ_self m)),
          hdet m hm_le hlm hsm him, sub_self]
      have hterm_eq : ∀ i ∈ F_s, i.1 = m →
          |P[ind i | ℱ (k' + 2)] x - P[ind i | ℱ (k' + 1)] x| ≤ 1 := fun i hi _ ↦ by
        rw [h2 i hi, h1 i hi]
        have hunit : ∀ A B : Set (Fin t → V),
            0 ≤ P.real (A ∩ B) / P.real A ∧ P.real (A ∩ B) / P.real A ≤ 1 := fun A B ↦
          ⟨div_nonneg measureReal_nonneg measureReal_nonneg, by
            by_cases hA : P.real A = 0
            · rw [hA, div_zero]; norm_num
            · rw [div_le_one (lt_of_le_of_ne measureReal_nonneg (Ne.symm hA))]
              exact measureReal_mono Set.inter_subset_left (measure_ne_top _ _)⟩
        have hu1 := hunit {z | prefixEq z (prefixProj (m + 1) hm1_le x)} {z | G.Adj (z s) (z i)}
        have hu2 := hunit {z | prefixEq z (prefixProj m hm_le x)} {z | G.Adj (z s) (z i)}
        exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
      have hterm_gt : ∀ i ∈ F_s, m + 1 ≤ i.1 →
          |P[ind i | ℱ (k' + 2)] x - P[ind i | ℱ (k' + 1)] x| ≤ 2 * (n : ℝ) ^ (-(1 / 7 : ℝ)) :=
        fun i hi hmi ↦ by
          have hcl2 := claim8_3_cond_adj_prob_aux htn h15 h415 hG hu hj s i (i.1 - (m + 1)) (m + 1)
            rfl hsm1 hlm1 hmi (prefixProj_mem_truncatedAdmissible hm1_le hx_adm)
          have hcl1 := claim8_3_cond_adj_prob_aux htn h15 h415 hG hu hj s i (i.1 - m) m rfl
            hsm hlm (Nat.le_of_succ_le hmi) (prefixProj_mem_truncatedAdmissible hm_le hx_adm)
          rw [h2 i hi, h1 i hi]; rw [inPM_iff_abs_sub_le] at hcl2 hcl1
          exact hdiff_2 i _ _ hcl2 hcl1 (hlm1.trans hmi)
      let i₀ : Fin t := ⟨m, hm_lt⟩
      have hsum_le : ∑ i ∈ F_s, |P[ind i | ℱ (k' + 2)] x - P[ind i | ℱ (k' + 1)] x| ≤
          (if i₀ ∈ F_s then (1 : ℝ) else 0) +
            ∑ _i ∈ F_s.erase i₀, 2 * (n : ℝ) ^ (-(1 / 7 : ℝ)) := by
        have h_other : ∀ i ∈ F_s.erase i₀,
            |P[ind i | ℱ (k' + 2)] x - P[ind i | ℱ (k' + 1)] x| ≤ 2 * (n : ℝ) ^ (-(1 / 7 : ℝ)) :=
          fun i hi ↦ by
            have hi_mem := Finset.mem_of_mem_erase hi
            rcases lt_trichotomy i.1 m with hlt' | heq' | hgt'
            · rw [hterm_lt i hi_mem hlt', abs_zero]; positivity
            · exact ((Finset.ne_of_mem_erase hi) (Fin.ext heq')).elim
            · exact hterm_gt i hi_mem hgt'
        by_cases hi₀ : i₀ ∈ F_s
        · rw [ite_eq_left_iff.mpr (fun h ↦ (h hi₀).elim), ← Finset.add_sum_erase F_s _ hi₀]
          exact add_le_add (hterm_eq i₀ hi₀ rfl) (Finset.sum_le_sum h_other)
        · rw [ite_eq_right_iff.mpr (fun h ↦ (hi₀ h).elim), zero_add,
            Finset.erase_eq_of_notMem hi₀]
          exact Finset.sum_le_sum fun i hi ↦ h_other i (by rwa [Finset.erase_eq_of_notMem hi₀])
      have hcard_le : ((F_s.erase i₀).card : ℝ) ≤ (t : ℝ) :=
        by exact_mod_cast (Finset.card_erase_le.trans ((Finset.card_filter_le _ _).trans (by simp)))
      have h1_le : (if i₀ ∈ F_s then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
      calc |∑ i ∈ F_s, (P[ind i | ℱ (k' + 2)] x - P[ind i | ℱ (k' + 1)] x)|
          ≤ ∑ i ∈ F_s, |P[ind i | ℱ (k' + 2)] x - P[ind i | ℱ (k' + 1)] x| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ (if i₀ ∈ F_s then (1 : ℝ) else 0) +
              (F_s.erase i₀).card * (2 * (n : ℝ) ^ (-(1 / 7 : ℝ))) := by
            simpa [Finset.sum_const, nsmul_eq_mul] using hsum_le
        _ ≤ 1 + (t : ℝ) * (2 * (n : ℝ) ^ (-(1 / 7 : ℝ))) := by gcongr
        _ ≤ ((6 / 5 : ℝ≥0) : ℝ) := by norm_num; linarith
  have hsum_pos : 0 < ∑ k ∈ Finset.range N, ((6 / 5 : ℝ≥0) : ℝ) ^ 2 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
    positivity
  have haz := azuma_hoeffding_strict hM N (fun _ ↦ (6 / 5 : ℝ≥0)) hc_bound
    (lam := (γ / 2) * (t : ℝ)) (by positivity) hsum_pos
  rw [show (seqProcessMeasure G u j).real
      {x | (γ / 2) * (t : ℝ) < |tupleDeg G s x - ∫ y, tupleDeg G s y ∂P|} =
      P.real {x | (γ / 2) * (t : ℝ) < |M N x - M 0 x|} by rw [hMN, hM0]]
  have hsum_ub : 2 * ∑ k ∈ Finset.range N, ((6 / 5 : ℝ≥0) : ℝ) ^ 2 ≤ (72 / 25 : ℝ) * (t : ℝ) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hN_r : (N : ℝ) ≤ (t : ℝ) := by exact_mod_cast hN_le
    norm_num; linarith
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have hexp_le : -(((γ / 2) * (t : ℝ)) ^ 2) / (2 * ∑ k ∈ Finset.range N, ((6 / 5 : ℝ≥0) : ℝ) ^ 2) ≤
      -(25 / 288 : ℝ) * (γ ^ 2 * (t : ℝ)) := by
    have hdiv := div_le_div_of_nonneg_left (sq_nonneg ((γ / 2) * (t : ℝ))) (by linarith) hsum_ub
    have hid : ((γ / 2) * (t : ℝ)) ^ 2 / ((72 / 25 : ℝ) * (t : ℝ)) =
        (25 / 288 : ℝ) * (γ ^ 2 * (t : ℝ)) := by field_simp [ht_pos.ne']; ring
    rw [hid] at hdiv; rw [neg_div]; linarith
  have h2_lt : 2 * Real.exp (-(25 / 288 : ℝ) * (γ ^ 2 * (t : ℝ))) <
      Real.exp (-(γ ^ 2 / 32) * (t : ℝ)) := by
    rw [show (2 : ℝ) = Real.exp (Real.log 2) from (Real.exp_log (by norm_num)).symm, ← Real.exp_add]
    exact Real.exp_lt_exp.mpr (by
      have : 0 < γ ^ 2 * (t : ℝ) := by positivity
      have : -(γ ^ 2 / 32) * (t : ℝ) = -(1 / 32 : ℝ) * (γ ^ 2 * (t : ℝ)) := by ring
      linarith)
  exact lt_of_lt_of_le haz (le_trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr hexp_le) (by norm_num)) h2_lt.le)

/-- Claim 8.5 (`\label{claim: martingaleconc}`, `Section8.tex:307-313, 389-436`): Azuma–Hoeffding
concentration for `tupleDeg G s` around its expectation under `seqProcessMeasure`. -/
theorem claim8_5_deg_concentration {ε : ℝ} (hε : 0 < ε) :
    ∃ n₁ : ℕ, ∀ {V : Type*} [Fintype V] {G : SimpleGraph V} {t l T eU : ℕ} {α : ℝ}
      {u : Fin l → V} {j : Fin t → ℕ} (s : Fin t),
      n₁ ≤ Fintype.card V →
      (1 / Real.log (Fintype.card V)) ^ ((1 / 2 : ℝ) - ε) ≤ α →
      α ≤ 1 / 2 →
      t = ⌊constC * α ^ (-2 : ℤ) * Real.log (Fintype.card V)⌋₊ →
      SatisfiesExtensionP G α t →
      (l = 0 ∨ l = 2) →
      Function.Injective u →
      j ∈ backwardDegreeSeqs (Fintype.card V) t T l eU α (α / 10) →
      (seqProcessMeasure G u j).real
          {x | ((α / 10) / 2) * (t : ℝ) <
            |tupleDeg G s x - ∫ y, tupleDeg G s y ∂seqProcessMeasure G u j|} <
        Real.exp (-((α / 10) ^ 2 / 32) * (t : ℝ)) := by
  obtain ⟨n₁, hn₁⟩ := martingale_param_bounds hε
  refine ⟨n₁, fun {V} _ {G} {t l T eU} {α} {u} {j} s hn hα₁ hα₂ ht hG hl hu hj ↦ ?_⟩
  obtain ⟨_, _, hα0, ht100, htn, _, _, _, _, _, h15, h415, _, _, h2t17, hlog2γ, _⟩ :=
    hn₁ hn hα₁ hα₂ ht
  exact claim8_5_deg_concentration_aux hα0 ht100 htn h15 h415 h2t17 hlog2γ hG hl hu hj s

private theorem corollary8_6_quasiclique_prob_aux {V : Type*} [Fintype V] {G : SimpleGraph V}
    {t l T eU : ℕ} {α : ℝ} {u : Fin l → V} {j : Fin t → ℕ}
    (hα0 : 0 < α) (hα2 : α ≤ 1 / 2) (ht100 : 100 ≤ t) (htn : t ≤ Fintype.card V)
    (hclog12 : 12 ≤ constC * Real.log (Fintype.card V))
    (h15 : (Fintype.card V : ℝ) ^ (-(1 / 5 : ℝ)) ≤ 1 / 2)
    (h415 : 4 * (Fintype.card V : ℝ) ^ (-(1 / 5 : ℝ)) ≤ (Fintype.card V : ℝ) ^ (-(1 / 7 : ℝ)))
    (h17γ : (Fintype.card V : ℝ) ^ (-(1 / 7 : ℝ)) ≤ (α / 10) / 2)
    (hα2t : constC * Real.log (Fintype.card V) - 1 / 4 ≤ α ^ 2 * (t : ℝ))
    (h2t17 : 2 * (t : ℝ) * (Fintype.card V : ℝ) ^ (-(1 / 7 : ℝ)) ≤ 1 / 5)
    (hlog2γ : Real.log 2 ≤ (5 / 96 : ℝ) * ((α / 10) ^ 2 * (t : ℝ)))
    (hcor86 : (t : ℝ) * Real.exp (-((α / 10) ^ 2 / 32) * (t : ℝ)) ≤
      (Fintype.card V : ℝ) ^ (-2 * constA))
    (hG : SatisfiesExtensionP G α t) (hl : l = 0 ∨ l = 2) (hu : Function.Injective u)
    (hj : j ∈ backwardDegreeSeqs (Fintype.card V) t T l eU α (α / 10))
    (hT : T = quasicliqueEdges α t) (heU : eU = inducedEdges G (tupleFinset u)) :
    1 - (Fintype.card V : ℝ) ^ (-2 * constA) ≤
      (seqProcessMeasure G u j).real (admissibleQuasicliquesFor G α u j : Set (Fin t → V)) := by
  classical
  set n := Fintype.card V
  set γ : ℝ := α / 10
  have hlt : l ≤ t := by rcases hl with rfl | rfl <;> omega
  let _ : MeasurableSpace (Fin t → V) := ⊤
  let _ : IsProbabilityMeasure (seqProcessMeasure G u j) :=
    isProbabilityMeasure_seqProcessMeasure_of_extensionP hu hG hj hlt htn h15
  set P := seqProcessMeasure G u j
  set B_j := admissibleTuplesFor G u j
  set Q_j := admissibleQuasicliquesFor G α u j
  let bad : Set (Fin t → V) :=
    ⋃ s : Fin t, {x | (γ / 2) * (t : ℝ) < |tupleDeg G s x - ∫ y, tupleDeg G s y ∂P|}
  have hcomp_sub : (Q_j : Set (Fin t → V))ᶜ ∩ (B_j : Set (Fin t → V)) ⊆ bad := by
    intro x ⟨hxQ, hxB⟩
    by_contra hnot
    apply hxQ
    rw [Finset.mem_coe, mem_admissibleQuasicliquesFor_iff]
    refine ⟨hxB, ?_⟩
    rw [mem_quasicliquesContaining_iff, mem_quasicliques_iff]
    have hx_tr : x ∈ truncatedAdmissible G u j t := (truncatedAdmissible_t_eq G u j).symm ▸ hxB
    have hcard : (tupleFinset x).card = t := card_tupleFinset_of_mem_truncatedAdmissible hu hx_tr
    have hj_mem := mem_backwardDegreeSeqs_iff.mp hj
    have hedges : inducedEdges G (tupleFinset x) = quasicliqueEdges α t := by
      rw [inducedEdges_tupleFinset_eq_of_mem_admissibleTuplesFor hu hlt hj_mem.1 hxB,
        ← heU, ← hj_mem.2.2.2, hT]
    have hU_sub : tupleFinset u ⊆ tupleFinset x := fun v hv ↦ by
      rcases mem_tupleFinset_iff.mp hv with ⟨k, rfl⟩
      exact mem_tupleFinset_iff.mpr
        ⟨⟨k.1, k.2.trans_le hlt⟩, (mem_admissibleTuplesFor_iff.mp hxB).1 k (k.2.trans_le hlt)⟩
    refine ⟨⟨hcard, hedges, fun v hv ↦ ?_⟩, hU_sub⟩
    rcases mem_tupleFinset_iff.mp hv with ⟨s, rfl⟩
    rw [← tupleDeg_def]
    have hdiff_le : |tupleDeg G s x - ∫ y, tupleDeg G s y ∂P| ≤ (γ / 2) * (t : ℝ) :=
      not_lt.mp fun h ↦ hnot (Set.mem_iUnion.mpr ⟨s, h⟩)
    have hexp_pm := claim8_4_deg_expectation_aux hα0 hα2 ht100 htn hclog12 h15 h415 h17γ hα2t
      hG hl hu hj s
    rw [inPM_iff_abs_sub_le] at hexp_pm ⊢
    change |∫ y, tupleDeg G s y ∂P - (1 / 2 + α) * (t : ℝ)| ≤ (2 * γ + α ^ 2) * (t : ℝ) at hexp_pm
    have htri := abs_sub_le (tupleDeg G s x) (∫ y, tupleDeg G s y ∂P) ((1 / 2 + α) * (t : ℝ))
    have ht_nn : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
    have hα_bound : α ^ 2 ≤ α / 2 := by nlinarith
    have hbound : (γ / 2) * (t : ℝ) + (2 * γ + α ^ 2) * (t : ℝ) ≤ (3 * α / 4) * (t : ℝ) := by
      dsimp [γ]; nlinarith
    linarith
  have hQ_compl : P.real (Q_j : Set (Fin t → V))ᶜ ≤ P.real bad := by
    have heq_inter : P.real (Q_j : Set (Fin t → V))ᶜ =
        P.real ((Q_j : Set (Fin t → V))ᶜ ∩ (B_j : Set (Fin t → V))) := by
      rw [seqProcessMeasure_real_apply, seqProcessMeasure_real_apply]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      by_cases hxQ : x ∈ (Q_j : Set (Fin t → V))ᶜ
      · rw [Set.indicator_of_mem hxQ,
          Set.indicator_of_mem (Set.mem_inter hxQ (Finset.mem_coe.mpr hx))]
      · have hnot : x ∉ (Q_j : Set (Fin t → V))ᶜ ∩ (B_j : Set (Fin t → V)) := fun h ↦ hxQ h.1
        rw [Set.indicator_of_notMem hxQ, Set.indicator_of_notMem hnot]
    rw [heq_inter]; exact measureReal_mono hcomp_sub (measure_ne_top _ _)
  have hbad_le : P.real bad ≤ ∑ s : Fin t,
      P.real {x | (γ / 2) * (t : ℝ) < |tupleDeg G s x - ∫ y, tupleDeg G s y ∂P|} :=
    measureReal_iUnion_fintype_le _
  have hsum_conc : (∑ s : Fin t,
        P.real {x | (γ / 2) * (t : ℝ) < |tupleDeg G s x - ∫ y, tupleDeg G s y ∂P|}) ≤
      (t : ℝ) * Real.exp (-(γ ^ 2 / 32) * (t : ℝ)) :=
    (Finset.sum_le_sum fun s _ ↦
      (claim8_5_deg_concentration_aux hα0 ht100 htn h15 h415 h2t17 hlog2γ hG hl hu hj s).le
    ).trans_eq (by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul])
  have hcompl_eq : P.real (Q_j : Set (Fin t → V))ᶜ = 1 - P.real (Q_j : Set (Fin t → V)) := by
    rw [measureReal_compl MeasurableSet.of_discrete, probReal_univ]
  linarith

/-- Corollary 8.6 (`\label{cor: martingale}`, `Section8.tex:314-343`): the sequential random
process hits `Q_j` with probability at least `1 - n^{-2A}`. -/
theorem corollary8_6_quasiclique_prob {ε : ℝ} (hε : 0 < ε) :
    ∃ n₁ : ℕ, ∀ {V : Type*} [Fintype V] {G : SimpleGraph V} {t l : ℕ} {α : ℝ}
      {u : Fin l → V} {j : Fin t → ℕ},
      n₁ ≤ Fintype.card V →
      (1 / Real.log (Fintype.card V)) ^ ((1 / 2 : ℝ) - ε) ≤ α →
      α ≤ 1 / 2 →
      t = ⌊constC * α ^ (-2 : ℤ) * Real.log (Fintype.card V)⌋₊ →
      SatisfiesExtensionP G α t →
      (l = 0 ∨ l = 2) →
      Function.Injective u →
      j ∈ backwardDegreeSeqs (Fintype.card V) t (quasicliqueEdges α t) l
        (inducedEdges G (tupleFinset u)) α (α / 10) →
      1 - (Fintype.card V : ℝ) ^ (-2 * constA) ≤
        (seqProcessMeasure G u j).real
          (admissibleQuasicliquesFor G α u j : Set (Fin t → V)) := by
  obtain ⟨n₁, hn₁⟩ := martingale_param_bounds hε
  refine ⟨n₁, fun {V} _ {G} {t l} {α} {u} {j} hn hα₁ hα₂ ht hG hl hu hj ↦ ?_⟩
  obtain ⟨_, _, hα0, ht100, htn, _, hclog12, _, _, _, h15, h415, h17γ, hα2t, h2t17,
    hlog2γ, hcor86, _⟩ := hn₁ hn hα₁ hα₂ ht
  exact corollary8_6_quasiclique_prob_aux hα0 hα₂ ht100 htn hclog12 h15 h415 h17γ hα2t h2t17
    hlog2γ hcor86 hG hl hu hj rfl rfl

/-- Proposition 6.8 (`\label{thm: martingalelemma}`, `Section6.tex:120-126`,
`Section8.tex:437-447`): for `γ = α / 10`,
`|\overrightarrow{\mathcal{Q}}_\gamma(U)| = (1 ± n^{-A}) |\overrightarrow{\mathcal{B}}_\gamma(U)|`
uniformly for `l ∈ {0, 2}` and injective `u : Fin l → V`. -/
theorem proposition6_8_ordered_quasicliques_vs_admissible {ε : ℝ} (hε : 0 < ε) :
    ∃ n₁ : ℕ, ∀ {V : Type*} [Fintype V] {G : SimpleGraph V} {t l : ℕ} {α : ℝ}
      {u : Fin l → V},
      n₁ ≤ Fintype.card V →
      (1 / Real.log (Fintype.card V)) ^ ((1 / 2 : ℝ) - ε) ≤ α →
      α ≤ 1 / 2 →
      t = ⌊constC * α ^ (-2 : ℤ) * Real.log (Fintype.card V)⌋₊ →
      SatisfiesExtensionP G α t →
      (l = 0 ∨ l = 2) →
      Function.Injective u →
      InPM ((orderedQuasicliques G α (α / 10) t u).card : ℝ)
        ((admissibleTuples G α (α / 10) t u).card : ℝ)
        ((Fintype.card V : ℝ) ^ (-constA) *
          ((admissibleTuples G α (α / 10) t u).card : ℝ)) := by
  classical
  obtain ⟨n₁, hn₁⟩ := martingale_param_bounds hε
  refine ⟨n₁, fun {V} _ {G} {t l} {α} {u} hn hα₁ hα₂ ht hG hl hu ↦ ?_⟩
  obtain ⟨_, _, hα0, ht100, htn, _, hclog12, h4t15, h16, h416, h15, h415, h17γ, hα2t, h2t17,
    hlog2γ, hcor86, hAsum⟩ := hn₁ hn hα₁ hα₂ ht
  set n := Fintype.card V
  set γ : ℝ := α / 10
  have hlt : l ≤ t := by rcases hl with rfl | rfl <;> omega
  let J := backwardDegreeSeqs n t (quasicliqueEdges α t) l (inducedEdges G (tupleFinset u)) α γ
  let Q_j : (Fin t → ℕ) → Finset (Fin t → V) := admissibleQuasicliquesFor G α u
  have hdisj_B : (J : Set (Fin t → ℕ)).PairwiseDisjoint (admissibleTuplesFor G u) := by
    intro j₁ hj₁ j₂ hj₂ hne
    change Disjoint _ _; rw [Finset.disjoint_left]; intro x hx₁ hx₂; apply hne; ext s
    by_cases hs : l ≤ s.1
    · exact ((mem_extNeighbors_iff.mp ((mem_admissibleTuplesFor_iff.mp hx₁).2 s hs)).2).symm.trans
        (mem_extNeighbors_iff.mp ((mem_admissibleTuplesFor_iff.mp hx₂).2 s hs)).2
    · exact ((mem_backwardDegreeSeqs_iff.mp hj₁).1 s (not_le.mp hs)).trans
        ((mem_backwardDegreeSeqs_iff.mp hj₂).1 s (not_le.mp hs)).symm
  have hB_card : (admissibleTuples G α γ t u).card =
      ∑ j ∈ J, (admissibleTuplesFor G u j).card := by
    have hB_eq : admissibleTuples G α γ t u = J.biUnion (admissibleTuplesFor G u) := by
      ext x; dsimp only [J, n]; simp [mem_admissibleTuples_iff]
    rw [hB_eq]; exact Finset.card_biUnion hdisj_B
  have hQ_card : (orderedQuasicliques G α γ t u).card = ∑ j ∈ J, (Q_j j).card := by
    have hdisj_Q : (J : Set (Fin t → ℕ)).PairwiseDisjoint Q_j := fun j₁ hj₁ j₂ hj₂ hne ↦
      (hdisj_B hj₁ hj₂ hne).mono (fun _ hx ↦ (mem_admissibleQuasicliquesFor_iff.mp hx).1)
        (fun _ hx ↦ (mem_admissibleQuasicliquesFor_iff.mp hx).1)
    have hQ_eq : orderedQuasicliques G α γ t u = J.biUnion Q_j := by
      ext x; dsimp only [J, n, Q_j]
      simp only [mem_orderedQuasicliques_iff, mem_admissibleTuples_iff, Finset.mem_biUnion,
        mem_admissibleQuasicliquesFor_iff]
      exact ⟨fun ⟨⟨j, hj, hxj⟩, hxQ⟩ ↦ ⟨j, hj, hxj, hxQ⟩,
        fun ⟨j, hj, hxj, hxQ⟩ ↦ ⟨⟨j, hj, hxj⟩, hxQ⟩⟩
    rw [hQ_eq]; exact Finset.card_biUnion hdisj_Q
  have hterm : ∀ j ∈ J,
      InPM ((Q_j j).card : ℝ) ((admissibleTuplesFor G u j).card : ℝ)
        ((n : ℝ) ^ (-constA) * ((admissibleTuplesFor G u j).card : ℝ)) := fun j hj ↦ by
    obtain ⟨hB_pos, hrat⟩ :=
      corollary8_2_quasiclique_prob_ratio_aux hlt htn h4t15 h16 h416 h15 hG hu hj
    have hcor := corollary8_6_quasiclique_prob_aux hα0 hα₂ ht100 htn hclog12 h15 h415 h17γ
      hα2t h2t17 hlog2γ hcor86 hG hl hu hj rfl rfl
    have hB_pos_r : (0 : ℝ) < ((admissibleTuplesFor G u j).card : ℝ) := by exact_mod_cast hB_pos
    have h_hi : ((Q_j j).card : ℝ) ≤ ((admissibleTuplesFor G u j).card : ℝ) +
        (n : ℝ) ^ (-constA) * ((admissibleTuplesFor G u j).card : ℝ) := by
      have hle : ((Q_j j).card : ℝ) ≤ ((admissibleTuplesFor G u j).card : ℝ) := by
        exact_mod_cast Finset.card_le_card (s := Q_j j) (t := admissibleTuplesFor G u j)
          fun _ hx ↦ (mem_admissibleQuasicliquesFor_iff.mp hx).1
      linarith [mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) (-constA)) hB_pos_r.le]
    have h17_nn : 0 ≤ (n : ℝ) ^ (-(1 / 7 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg n) _
    have h2A_nn : 0 ≤ (n : ℝ) ^ (-2 * constA) := Real.rpow_nonneg (Nat.cast_nonneg n) _
    have h_prob_hi := (inPM_iff.mp hrat).2
    have h_div : (1 - (n : ℝ) ^ (-2 * constA)) * (1 + (n : ℝ) ^ (-(1 / 7 : ℝ)))⁻¹ ≤
        ((Q_j j).card : ℝ) / ((admissibleTuplesFor G u j).card : ℝ) := by
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]; linarith
    have h12A_nn : 0 ≤ 1 - (n : ℝ) ^ (-2 * constA) := by
      have h17_le : (n : ℝ) ^ (-(1 / 7 : ℝ)) ≤ 1 / 2 := by dsimp [γ] at h17γ; linarith
      have hcA : (n : ℝ) ^ (-constA) ≤ 1 := by
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
          have : 3 ≤ n := by linarith [show 12 ≤ constC * Real.log n from hclog12]
          exact_mod_cast (by omega : 1 ≤ n)
        exact Real.rpow_le_one_of_one_le_of_nonpos hn1 (neg_nonpos.mpr constA_pos.le)
      linarith
    have h_prod_one := mul_le_mul_of_nonneg_left (one_sub_le_one_add_inv h17_nn) h12A_nn
    have h_sub_prod : 1 - ((n : ℝ) ^ (-2 * constA) + (n : ℝ) ^ (-(1 / 7 : ℝ))) ≤
        (1 - (n : ℝ) ^ (-2 * constA)) * (1 - (n : ℝ) ^ (-(1 / 7 : ℝ))) := by
      linarith [mul_nonneg h2A_nn h17_nn]
    have h_lo := (le_div_iff₀ hB_pos_r).mp (by linarith :
      1 - (n : ℝ) ^ (-constA) ≤ ((Q_j j).card : ℝ) / ((admissibleTuplesFor G u j).card : ℝ))
    rw [inPM_iff]; exact ⟨by linarith, h_hi⟩
  rw [hQ_card, hB_card, inPM_iff]; push_cast
  exact ⟨by rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            exact Finset.sum_le_sum fun j hj ↦ (inPM_iff.mp (hterm j hj)).1,
         by rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_le_sum fun j hj ↦ (inPM_iff.mp (hterm j hj)).2⟩

end Papers.arxiv_2403_01563
