module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sahar Diskin, Anna Geisler, "Minimum degree
   k and k-connectedness usually arrive together", arXiv:2409.14398,
   https://arxiv.org/abs/2409.14398, DOI: https://doi.org/10.1016/j.disc.2025.114453. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_14398.SufficientThreshold

/-!
# Low-Degree Distance Separation and Isolated-Vertex Second Moment (Diskin–Geisler)

Section 3 low-degree vertex separation (Lemma 3.2, `main.tex` l.150–179),
distance-2 low-degree neighborhood bound, and isolated-vertex second moment (`main.tex` l.130–134)
for Sahar Diskin and Anna Geisler, *Minimum degree $k$ and $k$-connectedness usually arrive
together* (`arXiv:2409.14398`).

## Main declarations

- `Papers.arxiv_2409_14398.tendsto_bondMeasure_no_adj_lt_degree`,
  `Papers.arxiv_2409_14398.tendsto_bondMeasure_no_two_lt_degree_neighbors`,
  `Papers.arxiv_2409_14398.tendsto_bondMeasure_exists_isolated`.

## Source correspondence

- `main.tex` (`arXiv:2409.14398`):
  - `l.130–134` (isolated-vertex second moment): `tendsto_bondMeasure_exists_isolated`.
  - `\label{l: distance}` (Lemma 3.2, `l.150–179`): `tendsto_bondMeasure_no_adj_lt_degree`,
    `tendsto_bondMeasure_no_two_lt_degree_neighbors`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_14398

open SimpleGraph MeasureTheory ProbabilityTheory Filter
open scoped Finset Topology ENNReal

/-! ### 3. Lemma 3.2 (`\label{l: distance}`, `main.tex` l.150–179) and isolated vertices -/

section DistanceAndIsolated

variable {V : ℕ → Type*} [∀ m, Fintype (V m)]
  (G : ∀ m, SimpleGraph (V m)) [∀ m, (G m).LocallyFinite]
  {d : ℕ → ℕ} {a : ℝ} (ha : 0 < a) (hd_tendsto : Tendsto d atTop atTop)
  (hd_le : ∀ᶠ m in atTop, (d m : ℝ) ≤ (Fintype.card (V m) : ℝ) ^ (1 - a))
  (hreg : ∀ᶠ m in atTop, (G m).IsRegularOfDegree (d m))
  {φ : ℕ → ℝ} (hφ_tendsto : Tendsto φ atTop atTop)
  (hφ_subpoly : ∀ δ > (0 : ℝ), ∀ᶠ m in atTop, φ m ≤ (Fintype.card (V m) : ℝ) ^ δ)

include ha hd_tendsto hd_le hreg hφ_tendsto hφ_subpoly

/-- For any fixed degree threshold `r : ℕ`, whp under `thresholdProb |V m| (d m) (φ m)` no two
`G m`-adjacent vertices both have open degree strictly less than `r`. -/
theorem tendsto_bondMeasure_no_adj_lt_degree (r : ℕ) :
    Tendsto (fun m ↦ ((G m).bondMeasure (thresholdProb (Fintype.card (V m)) (d m) (φ m))).real
        {ω | ∀ u v : V m, (G m).Adj u v →
          ¬ ((((G m).bondOpenGraph ω).neighborSet u).ncard < r ∧
            (((G m).bondOpenGraph ω).neighborSet v).ncard < r)}) atTop (𝓝 1) := by
  classical
  obtain ⟨_, hn_tendsto⟩ := tendsto_card_of_hd ha hd_tendsto hd_le
  refine tendsto_bondMeasure_compl_eq_one G _ _ (tendsto_poly_log_phi_div_rpow hn_tendsto
    (hφ_tendsto.eventually_ge_atTop 0) hφ_subpoly ((r + 1 : ℝ) ^ 2) (sq_nonneg _)
    (2 * r) 2 (γ := a / 2) (by positivity)) ?_
  filter_upwards [hreg, hd_le, hd_tendsto.eventually_ge_atTop (r + 1),
    eventually_thresholdProb_basics hd_tendsto hn_tendsto hφ_tendsto hφ_subpoly,
    eventually_inv_one_sub_thresholdProb_pow_le hd_tendsto hn_tendsto hφ_tendsto hφ_subpoly
      (2 * r + 1) (by positivity : 0 < a / 2)] with
      m hm_reg hm_dle hm_dr ⟨hm_n1, _, hlog1, _, _, hdp, h1p_pow⟩ hm_inv
  let _ : Fintype (G m).edgeSet := Fintype.ofFinite _
  set n := Fintype.card (V m); set p := thresholdProb n (d m) (φ m)
  have hlog0 : 0 ≤ Real.log (n : ℝ) := by linarith
  have h1p0 : 0 ≤ 1 - (p : ℝ) := hm_inv.1.le
  refine (measureReal_mono (s₂ := ⋃ u ∈ (Finset.univ : Finset (V m)), ⋃ v ∈ (G m).neighborFinset u,
      {ω | (((G m).bondOpenGraph ω).neighborSet u).ncard < r ∧
        (((G m).bondOpenGraph ω).neighborSet v).ncard < r}) (fun ω hω ↦ by
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, Classical.not_not] at hω
    obtain ⟨u, v, huv, hlt⟩ := hω
    exact Set.mem_biUnion (Finset.mem_univ u)
      (Set.mem_biUnion ((mem_neighborFinset (G m) u v).mpr huv) hlt)) (measure_ne_top _ _)).trans <|
    (bondMeasure_real_biUnion_adj_le (G m) hm_reg hm_n1 hm_dle (by omega)
      (B := ((r + 1 : ℝ) ^ 2) * (Real.log n) ^ (2 * r)) (by positivity)
      p hm_inv.1 h1p_pow hm_inv.2 fun u v hv ↦ ?_).trans_eq (by ring)
  have huv : (G m).Adj u v := (mem_neighborFinset (G m) u v).mp hv
  let e₀ : (G m).edgeSet := ⟨s(u, v), (G m).mem_edgeSet.mpr huv⟩
  let F₁ := incEdges (G m) u; let F₂ := (incEdges (G m) v).erase e₀
  have hdisj : Disjoint (F₁ : Set (G m).edgeSet) (F₂ : Set (G m).edgeSet) :=
    Set.disjoint_left.mpr fun e he₁ he₂ ↦ by
      simp only [Finset.mem_coe, F₁, F₂, Finset.mem_erase, mem_incEdges] at he₁ he₂
      exact he₂.1 (Subtype.ext (eq_mk_of_mem_of_mem ((G m).ne_of_adj huv) he₁ he₂.2))
  have hF₁ : #F₁ = d m := by rw [card_incEdges_eq_degree, hm_reg.degree_eq u]
  have hF₂ : #F₂ = d m - 1 := by
    rw [Finset.card_erase_of_mem ((mem_incEdges (G m) v e₀).mpr (Sym2.mem_mk_right u v)),
      card_incEdges_eq_degree, hm_reg.degree_eq v]
  have hb₁ := bondMeasure_real_card_open_le_log (G m) p (r := r) hlog1 hdp hF₁.ge hF₁.le (by omega)
  have hb₂ := bondMeasure_real_card_open_le_log (G m) p (r := r) hlog1 hdp hF₂.ge
    (by omega : #F₂ ≤ d m) (by omega)
  have hsub : {ω | (((G m).bondOpenGraph ω).neighborSet u).ncard < r ∧
      (((G m).bondOpenGraph ω).neighborSet v).ncard < r} ⊆
      {ω | #(F₁.filter fun e ↦ ω e = true) ≤ r} ∩
        {ω | #(F₂.filter fun e ↦ ω e = true) ≤ r} := fun ω ⟨hu, hv'⟩ ↦
    ⟨by change #((incEdges (G m) u).filter _) ≤ r; rw [card_incEdges_filter_open]; exact hu.le,
     (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset _ _))).trans
       ((card_incEdges_filter_open (G m) ω v).trans_le hv'.le)⟩
  refine ((measureReal_mono hsub).trans_eq <| bondMeasure_real_inter_of_disjoint_blockSigma (G m) p
    hdisj (measurableSet_blockSigma_card_open_le (G m) F₁ r)
    (measurableSet_blockSigma_card_open_le (G m) F₂ r)).trans <|
    (mul_le_mul hb₁ hb₂ measureReal_nonneg (by positivity)).trans_eq <| by
      rw [show (2 : ℕ) * r = r + r by omega, pow_add,
        show 2 * d m - (r + r + 1) = (d m - r) + (d m - 1 - r) by omega, pow_add]; ring

/-- Distance-2 low-degree separation: whp under `thresholdProb |V m| (d m) (φ m)`, no vertex has
two distinct open neighbors both of open degree strictly less than `r`. -/
theorem tendsto_bondMeasure_no_two_lt_degree_neighbors (r : ℕ) :
    Tendsto (fun m ↦ ((G m).bondMeasure (thresholdProb (Fintype.card (V m)) (d m) (φ m))).real
        {ω | ∀ v w₁ w₂ : V m, w₁ ≠ w₂ →
          ((G m).bondOpenGraph ω).Adj v w₁ → ((G m).bondOpenGraph ω).Adj v w₂ →
          ¬ ((((G m).bondOpenGraph ω).neighborSet w₁).ncard < r ∧
            (((G m).bondOpenGraph ω).neighborSet w₂).ncard < r)}) atTop (𝓝 1) := by
  classical
  obtain ⟨_, hn_tendsto⟩ := tendsto_card_of_hd ha hd_tendsto hd_le
  refine tendsto_bondMeasure_compl_eq_one G _ _ (tendsto_poly_log_phi_div_rpow hn_tendsto
    (hφ_tendsto.eventually_ge_atTop 0) hφ_subpoly ((r + 1 : ℝ) ^ 2) (sq_nonneg _)
    (2 * r + 2) 2 (γ := 1 / 2) (by norm_num)) ?_
  filter_upwards [hreg, hd_tendsto.eventually_ge_atTop (r + 2),
    eventually_thresholdProb_basics hd_tendsto hn_tendsto hφ_tendsto hφ_subpoly,
    eventually_inv_one_sub_thresholdProb_pow_le hd_tendsto hn_tendsto hφ_tendsto hφ_subpoly
      (2 * r + 4) (by norm_num : (0 : ℝ) < 1 / 2)] with
      m hm_reg hm_dr ⟨hm_n1, _, hlog1, _, _, hdp, h1p_pow⟩ hm_inv
  let _ : Fintype (G m).edgeSet := Fintype.ofFinite _
  set n := Fintype.card (V m); set p := thresholdProb n (d m) (φ m)
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hm_n1; have hlog0 : 0 ≤ Real.log (n : ℝ) := by linarith
  have h1p0 : 0 ≤ 1 - (p : ℝ) := hm_inv.1.le; have hp0 : 0 ≤ (p : ℝ) := p.2.1
  let T_evt : V m → V m → V m → Set ((G m).edgeSet → Bool) := fun v w₁ w₂ ↦
    {ω | ((G m).bondOpenGraph ω).Adj v w₁ ∧ ((G m).bondOpenGraph ω).Adj v w₂ ∧
      (((G m).bondOpenGraph ω).neighborSet w₁).ncard < r ∧
      (((G m).bondOpenGraph ω).neighborSet w₂).ncard < r}
  have hb : ∀ {u x y : V m}, u ≠ x → u ≠ y →
      ((G m).bondMeasure p).real {ω | #(((incEdges (G m) u).filter fun (e : (G m).edgeSet) ↦
        x ∉ (e : Sym2 (V m)) ∧ y ∉ (e : Sym2 (V m))).filter fun e ↦ ω e = true) ≤ r} ≤
      (r + 1 : ℝ) * (Real.log n) ^ r * (1 - (p : ℝ)) ^ (d m - 2 - r) := fun hux huy ↦
    bondMeasure_real_card_open_le_log (G m) p (r := r) hlog1 hdp
      (card_incEdges_filter_avoid_ge hm_reg hux huy) ((Finset.card_le_card (Finset.filter_subset _ _
        )).trans_eq (by rw [card_incEdges_eq_degree, hm_reg.degree_eq])) (by omega)
  have htriple : ∀ v : V m, ∀ w₁ ∈ (G m).neighborFinset v, ∀ w₂ ∈ ((G m).neighborFinset v).erase w₁,
      ((G m).bondMeasure p).real (T_evt v w₁ w₂) ≤ (p : ℝ) ^ 2 * ((r + 1 : ℝ) ^ 2) *
        (Real.log n) ^ (2 * r) * (1 - (p : ℝ)) ^ (2 * d m - (2 * r + 4)) := fun v w₁ hw₁ w₂ hw₂ ↦ by
    have hne : w₁ ≠ w₂ := (Finset.mem_erase.mp hw₂).1.symm
    have h1 : (G m).Adj v w₁ := (mem_neighborFinset (G m) v w₁).mp hw₁
    have h2 : (G m).Adj v w₂ := (mem_neighborFinset (G m) v w₂).mp (Finset.mem_erase.mp hw₂).2
    let e₁ : (G m).edgeSet := ⟨s(v, w₁), (G m).mem_edgeSet.mpr h1⟩
    let e₂ : (G m).edgeSet := ⟨s(v, w₂), (G m).mem_edgeSet.mpr h2⟩
    let E12 : Finset (G m).edgeSet := {e₁, e₂}
    let F₁ := (incEdges (G m) w₁).filter fun (e : (G m).edgeSet) ↦
      v ∉ (e : Sym2 (V m)) ∧ w₂ ∉ (e : Sym2 (V m))
    let F₂ := (incEdges (G m) w₂).filter fun (e : (G m).edgeSet) ↦
      v ∉ (e : Sym2 (V m)) ∧ w₁ ∉ (e : Sym2 (V m))
    have he12 : e₁ ≠ e₂ := fun heq ↦ (Sym2.eq_iff.mp (congrArg Subtype.val heq)).elim
      (fun h ↦ hne h.2) (fun h ↦ (G m).ne_of_adj h2 h.1)
    have hdisj_F12 : Disjoint (F₁ : Set (G m).edgeSet) (F₂ : Set (G m).edgeSet) :=
      Set.disjoint_left.mpr fun e he1 he2 ↦ by
        simp only [Finset.mem_coe, F₁, F₂, Finset.mem_filter, mem_incEdges] at he1 he2
        exact he2.2.2 he1.1
    have hdisj_EF : Disjoint (E12 : Set (G m).edgeSet) ((F₁ : Set (G m).edgeSet) ∪ F₂) :=
      Set.disjoint_left.mpr fun e heE heF ↦ by
        simp only [Finset.mem_coe, E12, Finset.mem_insert, Finset.mem_singleton] at heE
        have hv : v ∈ (e : Sym2 (V m)) :=
          heE.elim (· ▸ Sym2.mem_mk_left _ _) (· ▸ Sym2.mem_mk_left _ _)
        exact heF.elim (fun h ↦ (Finset.mem_filter.mp h).2.1 hv)
          (fun h ↦ (Finset.mem_filter.mp h).2.1 hv)
    have hsub : T_evt v w₁ w₂ ⊆ {ω | ∀ e ∈ E12, ω e = true} ∩
        ({ω | #(F₁.filter fun e ↦ ω e = true) ≤ r} ∩
          {ω | #(F₂.filter fun e ↦ ω e = true) ≤ r}) := fun ω ⟨ho1, ho2, hd1, hd2⟩ ↦
      ⟨fun e he ↦ by
        simp only [E12, Finset.mem_insert, Finset.mem_singleton] at he
        exact he.elim (fun h ↦ h.symm ▸ (((G m).bondOpenGraph_adj ω v w₁).mp ho1).2)
          (fun h ↦ h.symm ▸ (((G m).bondOpenGraph_adj ω v w₂).mp ho2).2),
       (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))).trans
         ((card_incEdges_filter_open (G m) ω w₁).trans_le hd1.le),
       (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))).trans
         ((card_incEdges_filter_open (G m) ω w₂).trans_le hd2.le)⟩
    refine ((measureReal_mono hsub).trans_eq <| by
      rw [bondMeasure_real_inter_of_disjoint_blockSigma (G m) p hdisj_EF
          (measurableSet_blockSigma_forall_eq (G m) E12 true)
          ((TauCeti.Probability.blockSigma_mono Set.subset_union_left _
              (measurableSet_blockSigma_card_open_le (G m) F₁ r)).inter
            (TauCeti.Probability.blockSigma_mono Set.subset_union_right _
              (measurableSet_blockSigma_card_open_le (G m) F₂ r))),
        bondMeasure_real_inter_of_disjoint_blockSigma (G m) p hdisj_F12
          (measurableSet_blockSigma_card_open_le (G m) F₁ r)
          (measurableSet_blockSigma_card_open_le (G m) F₂ r),
        bondMeasure_def, bernoulliHomMeasure_real_forall_true, Finset.card_pair he12]).trans <|
      (mul_le_mul_of_nonneg_left (mul_le_mul (hb ((G m).ne_of_adj h1).symm hne)
        (hb ((G m).ne_of_adj h2).symm hne.symm) measureReal_nonneg (by positivity))
        (sq_nonneg _)).trans_eq <| by
          rw [show (2 : ℕ) * r = r + r by omega, pow_add,
            show 2 * d m - (r + r + 4) = (d m - 2 - r) + (d m - 2 - r) by omega, pow_add]; ring
  have hsum : ((G m).bondMeasure p).real ({ω | ∀ v w₁ w₂ : V m, w₁ ≠ w₂ →
      ((G m).bondOpenGraph ω).Adj v w₁ → ((G m).bondOpenGraph ω).Adj v w₂ →
      ¬ ((((G m).bondOpenGraph ω).neighborSet w₁).ncard < r ∧
        (((G m).bondOpenGraph ω).neighborSet w₂).ncard < r)})ᶜ ≤ (n : ℝ) * (d m : ℝ) ^ 2 *
      ((p : ℝ) ^ 2 * ((r + 1 : ℝ) ^ 2) * (Real.log n) ^ (2 * r) *
        (1 - (p : ℝ)) ^ (2 * d m - (2 * r + 4))) :=
    (((measureReal_mono (s₂ := ⋃ v ∈ (Finset.univ : Finset (V m)),
        ⋃ w₁ ∈ (G m).neighborFinset v, ⋃ w₂ ∈ ((G m).neighborFinset v).erase w₁, T_evt v w₁ w₂)
        (fun ω hω ↦ by
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, Classical.not_not] at hω
      obtain ⟨v, w₁, w₂, hne, h1, h2, hlt⟩ := hω
      exact Set.mem_biUnion (Finset.mem_univ v) (Set.mem_biUnion
        ((mem_neighborFinset (G m) v w₁).mpr ((G m).bondOpenGraph_le ω h1))
        (Set.mem_biUnion (Finset.mem_erase.mpr ⟨hne.symm,
          (mem_neighborFinset (G m) v w₂).mpr ((G m).bondOpenGraph_le ω h2)⟩) ⟨h1, h2, hlt⟩)))
      (measure_ne_top _ _)).trans <| (measureReal_biUnion_finset_le _ _).trans <|
      Finset.sum_le_sum fun v _ ↦ (measureReal_biUnion_finset_le _ _).trans <|
      Finset.sum_le_sum fun w₁ hw₁ ↦ (measureReal_biUnion_finset_le _ _).trans <|
        (Finset.sum_le_sum fun w₂ hw₂ ↦ htriple v w₁ hw₁ w₂ hw₂).trans <| by
          have hcard : (#(((G m).neighborFinset v).erase w₁) : ℝ) ≤ (d m : ℝ) := by
            exact_mod_cast (Finset.card_erase_le (a := w₁) (s := (G m).neighborFinset v)).trans
              (by rw [card_neighborFinset_eq_degree, hm_reg.degree_eq v])
          simpa [Finset.sum_const, nsmul_eq_mul] using
            mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq <| by
      simp [n, card_neighborFinset_eq_degree, hm_reg.degree_eq, sq, mul_assoc])
  have hinv0 : 0 ≤ ((1 - (p : ℝ)) ^ (2 * r + 4))⁻¹ := inv_nonneg.mpr (pow_nonneg h1p0 _)
  calc _ ≤ ((r + 1 : ℝ) ^ 2) * ((d m : ℝ) * (p : ℝ)) ^ 2 * (Real.log n) ^ (2 * r) *
          ((n : ℝ) * ((φ m / n) ^ 2 * ((1 - (p : ℝ)) ^ (2 * r + 4))⁻¹)) := hsum.trans_eq <| by
            rw [one_sub_pow_two_mul_sub hm_inv.1 (by omega) h1p_pow, mul_pow]; ring
    _ ≤ ((r + 1 : ℝ) ^ 2) * (Real.log n) ^ 2 * (Real.log n) ^ (2 * r) *
          ((n : ℝ) * ((φ m / n) ^ 2 * (n : ℝ) ^ (1 / 2 : ℝ))) := by have h1 := hm_inv.2; gcongr
    _ = ((r + 1 : ℝ) ^ 2) * (Real.log n) ^ (2 * r + 2) * (φ m) ^ 2 * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
        have hrp : (n : ℝ) * ((n : ℝ) ^ 2)⁻¹ * (n : ℝ) ^ (1 / 2 : ℝ) =
            (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
          nth_rw 1 [← Real.rpow_one (n : ℝ)]
          rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_neg hn0.le,
            ← Real.rpow_add hn0, ← Real.rpow_add hn0]; congr 1; norm_num
        rw [← hrp, pow_add, div_pow, div_eq_mul_inv]; ring

/-- Whp under `thresholdProb |V m| (d m) (φ m)`, the percolated graph contains at least one
isolated vertex. -/
theorem tendsto_bondMeasure_exists_isolated :
    Tendsto (fun m ↦ ((G m).bondMeasure (thresholdProb (Fintype.card (V m)) (d m) (φ m))).real
        {ω | ∃ v : V m, (((G m).bondOpenGraph ω).neighborSet v).ncard = 0}) atTop (𝓝 1) := by
  classical
  obtain ⟨_, hn_tendsto⟩ := tendsto_card_of_hd ha hd_tendsto hd_le
  refine tendsto_bondMeasure_compl_eq_one G _ _ (by
    simpa using (tendsto_inv_atTop_zero.comp hφ_tendsto).add
      ((tendsto_rpow_neg_atTop (by positivity : 0 < a / 2)).comp
        (tendsto_natCast_atTop_atTop.comp hn_tendsto))) ?_
  filter_upwards [hreg, hd_le,
    eventually_thresholdProb_basics hd_tendsto hn_tendsto hφ_tendsto hφ_subpoly,
    eventually_inv_one_sub_thresholdProb_pow_le hd_tendsto hn_tendsto hφ_tendsto hφ_subpoly
      1 (by positivity : 0 < a / 2)] with
      m hm_reg hm_dle ⟨hm_n1, hm_d1, _, hm_φ1, _, _, hqd⟩ hm_inv
  let _ : Fintype (G m).edgeSet := Fintype.ofFinite _
  set n := Fintype.card (V m); set p := thresholdProb n (d m) (φ m)
  set q : ℝ := 1 - (p : ℝ); set μ := (G m).bondMeasure p
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hm_n1; have hq0 : 0 < q := hm_inv.1
  have hφ0 : 0 < φ m := by linarith
  let I : Finset (G m).edgeSet → ((G m).edgeSet → Bool) → ℝ := fun F ω ↦
    if ∀ e ∈ F, ω e = false then 1 else 0
  let X : ((G m).edgeSet → Bool) → ℝ := fun ω ↦ ∑ v : V m, I (incEdges (G m) v) ω
  have hint_I : ∀ F : Finset (G m).edgeSet, ∫ ω, I F ω ∂μ = q ^ #F := fun F ↦ by
    rw [show I F = Set.indicator {ω | ∀ e ∈ F, ω e = false} 1 by ext; simp [I, Set.indicator],
      integral_indicator_one (Set.to_countable _).measurableSet]
    dsimp only [μ]; rw [bondMeasure_def, bernoulliHomMeasure_real_forall_false]
  have hint_X : ∫ ω, X ω ∂μ = φ m := by
    rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
    simp only [hint_I, card_incEdges_eq_degree, hm_reg.degree_eq, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, hqd]; exact mul_div_cancel₀ _ hn0.ne'
  have hvar : ∫ ω, (X ω - φ m) ^ 2 ∂μ ≤ φ m + (n : ℝ) * (d m : ℝ) * q ^ (2 * d m - 1) := by
    have hexp : ∫ ω, (X ω - φ m) ^ 2 ∂μ = (∫ ω, X ω ^ 2 ∂μ) - (φ m) ^ 2 := by
      rw [show (fun ω ↦ (X ω - φ m) ^ 2) = fun ω ↦ X ω ^ 2 + (-(2 * φ m) * X ω + (φ m) ^ 2) by
        ext; ring, integral_add Integrable.of_finite Integrable.of_finite,
        integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul,
        integral_const, probReal_univ, one_smul, hint_X]; ring
    have hEX2 : ∫ ω, X ω ^ 2 ∂μ =
        ∑ u : V m, ∑ v : V m, q ^ #(incEdges (G m) u ∪ incEdges (G m) v) := by
      rw [show (fun ω ↦ X ω ^ 2) = fun ω ↦ ∑ u : V m, ∑ v : V m,
          I (incEdges (G m) u ∪ incEdges (G m) v) ω by
        ext ω; simp only [X, sq, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
          simp only [I, Finset.mem_union, or_imp, forall_and]; split_ifs <;> simp_all,
        integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
      exact Finset.sum_congr rfl fun _ _ ↦
        (integral_finsetSum _ fun _ _ ↦ Integrable.of_finite).trans
          (Finset.sum_congr rfl fun _ _ ↦ hint_I _)
    have hphi2 : (φ m) ^ 2 = ∑ _u : V m, ∑ _v : V m, q ^ (2 * d m) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        show (2 : ℕ) * d m = d m + d m by omega, pow_add, hqd]
      change (φ m) ^ 2 = (n : ℝ) * ((n : ℝ) * (φ m / n * (φ m / n))); field_simp [hn0.ne']
    rw [hexp, hEX2, hphi2, ← Finset.sum_sub_distrib]
    refine (Finset.sum_le_sum fun u _ ↦ (Finset.sum_sub_distrib ..).symm.trans_le
      (Finset.sum_le_sum (g := fun v ↦ (if u = v then q ^ d m else 0) +
        (if (G m).Adj u v then q ^ (2 * d m - 1) else 0)) fun v _ ↦ by
        by_cases huv : u = v
        · subst huv; rw [Finset.union_idempotent, card_incEdges_eq_degree, hm_reg.degree_eq u]
          simp only [(G m).loopless.irrefl u, ↓reduceIte, add_zero]
          linarith [pow_nonneg hq0.le (2 * d m)]
        · by_cases hadj : (G m).Adj u v
          · rw [card_incEdges_union_of_adj hm_reg hadj]
            simp only [huv, hadj, ↓reduceIte, zero_add]
            linarith [pow_nonneg hq0.le (2 * d m)]
          · have hdisj : Disjoint (incEdges (G m) u) (incEdges (G m) v) :=
              Finset.disjoint_left.mpr fun e heu hev ↦ hadj ((G m).mem_edgeSet.mp <|
                (eq_mk_of_mem_of_mem huv ((mem_incEdges (G m) u e).mp heu)
                  ((mem_incEdges (G m) v e).mp hev)) ▸ e.2)
            rw [Finset.card_union_of_disjoint hdisj, card_incEdges_eq_degree,
              card_incEdges_eq_degree, hm_reg.degree_eq u, hm_reg.degree_eq v,
              show d m + d m = 2 * d m by omega, sub_self]; simp [huv, hadj])).trans_eq <|
      (Finset.sum_congr rfl (g := fun _ ↦ q ^ d m + (d m : ℝ) * q ^ (2 * d m - 1)) fun u _ ↦ by
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite, Finset.sum_const_zero,
          add_zero, Finset.sum_const, nsmul_eq_mul,
          show (Finset.univ.filter fun v ↦ (G m).Adj u v) = (G m).neighborFinset u by ext v; simp,
          card_neighborFinset_eq_degree, hm_reg.degree_eq u]; simp).trans <| by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, nsmul_eq_mul, hqd, mul_div_cancel₀ _ hn0.ne', mul_assoc]
  set E_bad := ({ω | ∃ v : V m, (((G m).bondOpenGraph ω).neighborSet v).ncard = 0})ᶜ
  have hmarkov : (φ m) ^ 2 * μ.real E_bad ≤ ∫ ω, (X ω - φ m) ^ 2 ∂μ :=
    (by rw [setIntegral_const, smul_eq_mul, mul_comm] : _ = ∫ _ω in E_bad, (φ m) ^ 2 ∂μ).trans_le <|
      (setIntegral_congr_fun (Set.to_countable _).measurableSet fun ω hω ↦ by
        simp only [E_bad, Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists] at hω
        dsimp only [X]; rw [Finset.sum_eq_zero fun v _ ↦ by
          simp only [I, ite_eq_right_iff]; intro hall; exfalso; apply hω v
          rw [← card_incEdges_filter_open]
          exact Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun e he ↦ by
            simp [hall e he])]; ring).trans_le
        (setIntegral_le_integral Integrable.of_finite (Eventually.of_forall fun _ ↦ sq_nonneg _))
  have hdiv : μ.real E_bad ≤ (φ m)⁻¹ + (d m : ℝ) * (n : ℝ)⁻¹ * q⁻¹ := by
    rw [← mul_le_mul_iff_right₀ (sq_pos_of_pos hφ0)]
    refine hmarkov.trans (hvar.trans ?_)
    rw [one_sub_pow_two_mul_sub hq0 (by omega) hqd, pow_one, div_pow]
    exact (show _ = _ by field_simp [hφ0.ne', hn0.ne']).le
  have hqinv : q⁻¹ ≤ (n : ℝ) ^ (a / 2) := by simpa [q] using hm_inv.2
  have hqinv0 : 0 ≤ q⁻¹ := inv_nonneg.mpr hq0.le
  have hdle : (d m : ℝ) ≤ (n : ℝ) ^ (1 - a) := hm_dle
  have htail : (d m : ℝ) * (n : ℝ)⁻¹ * q⁻¹ ≤ (n : ℝ) ^ (-(a / 2)) :=
    (by gcongr : _ ≤ (n : ℝ) ^ (1 - a) * (n : ℝ)⁻¹ * (n : ℝ) ^ (a / 2)).trans_eq <| by
      rw [← Real.rpow_neg_one (n : ℝ), ← Real.rpow_add hn0, ← Real.rpow_add hn0]; congr 1; ring
  linarith

end DistanceAndIsolated

end Papers.arxiv_2409_14398
