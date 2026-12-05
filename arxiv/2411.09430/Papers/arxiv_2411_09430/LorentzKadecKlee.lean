module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Kiwerski, Paweł Kolwicz, "Direct
   sums and abstract Kadets--Klee properties", arXiv:2411.09430,
   https://arxiv.org/abs/2411.09430, DOI: https://doi.org/10.1016/j.bulsci.2025.103587. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_09430.LorentzSequence

import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Kadets--Klee Properties of Lorentz Sequence Spaces `d(w, p)` (Table 2, Row 3)

Formalization of Table 2, Row 3 (`main.tex` lines 2417, 2505) of `arXiv:2411.09430`: for
`1 ≤ p < ∞`, `LorentzSeqSpace w hw p hp` has `H(point-wise)` (and `H(weak)`) if and only if
`¬ Summable w`.
-/

public noncomputable section

namespace Papers.arxiv_2411_09430

open Filter Metric TopologicalSpace Topology
open Set hiding ext
open scoped ENNReal NNReal

section LorentzKadecKlee
open TauCeti (decreasingRearrangement decreasingRearrangement_def decreasingRearrangement_nonneg
  le_decreasingRearrangement decreasingRearrangement_le_of_card_le decreasingRearrangement_zero
  lt_decreasingRearrangement_iff)
variable {w : ℕ → ℝ} {hw : Antitone w ∧ (∀ n, 0 ≤ w n) ∧ w 0 = 1 ∧ Tendsto w atTop (𝓝 0)}
  {p : ℝ} {hp : 1 ≤ p}

private lemma lorentz_tendsto_cofinite_zero (hns : ¬ Summable w)
    (y : LorentzSeqSpace w hw p hp) : Tendsto (fun i ↦ |y i|) cofinite (𝓝 0) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  refine tendsto_order.mpr ⟨fun _ ha ↦ Eventually.of_forall fun _ ↦ ha.trans_le (abs_nonneg _),
    fun ε hε ↦ ?_⟩
  by_contra hnt; rw [Filter.not_eventually] at hnt
  have hinf := Filter.frequently_cofinite_iff_infinite.mp (hnt.mono fun _ ↦ not_lt.mp)
  have hsum : Summable (fun n ↦ ε ^ p * w n) := Summable.of_nonneg_of_le
    (fun n ↦ mul_nonneg (Real.rpow_nonneg hε.le p) (hw.2.1 n)) (fun n ↦ mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hε.le (let ⟨_, hs, hsub⟩ := hinf.exists_subset_card_eq (n + 1)
        le_decreasingRearrangement y.2.bddAbove hsub fun _ hi ↦ hs hi) hp0.le) (hw.2.1 n))
    y.2.summable
  exact hns ((hsum.mul_left ((ε ^ p)⁻¹)).congr fun n ↦ by
    rw [← mul_assoc, inv_mul_cancel₀ (Real.rpow_pos_of_pos hε p).ne', one_mul])

private lemma lorentz_tail_tendsto_zero (hns : ¬ Summable w) (y : LorentzSeqSpace w hw p hp) :
    Tendsto (fun M ↦ ‖seqRestrictCLM ℕ (LorentzSeqSpace w hw p hp) (Finset.range M : Set ℕ)ᶜ y‖)
      atTop (𝓝 0) := by
  have hp0 := zero_lt_one.trans_le hp
  let y_M (M : ℕ) := seqRestrictCLM ℕ (LorentzSeqSpace w hw p hp) (Finset.range M : Set ℕ)ᶜ y
  suffices hpow : Tendsto (fun M ↦ ‖y_M M‖ ^ p) atTop (𝓝 0) by
    simpa only [one_div, Real.zero_rpow (inv_ne_zero hp0.ne')] using
      ((hpow.rpow_const (.inr (one_div_nonneg.mpr hp0.le))).congr fun M ↦ by
        rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one])
  simp_rw [LorentzSeqSpace.norm_rpow_eq_tsum]; rw [← (tsum_zero : (∑' _ : ℕ, (0 : ℝ)) = 0)]
  refine tendsto_tsum_of_dominated_convergence y.2.summable
    (fun n ↦ Metric.tendsto_atTop.mpr fun ε hε ↦ ?_) (Eventually.of_forall fun M n ↦ by
      have hnn := decreasingRearrangement_nonneg (r := fun i ↦ |(y_M M) i|) n
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hnn _) (hw.2.1 n))]
      refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hnn (decreasingRearrangement_mono
        y.2.bddAbove (fun i ↦ ?_) n) hp0.le) (hw.2.1 n)
      change |CoeFun.coe (y_M M) i| ≤ |CoeFun.coe y i|
      rw [seqRestrictCLM_apply]; split_ifs; exacts [le_rfl, by simp])
  have hwn := hw.2.1 n; let δ := (ε / (2 * (w n + 1))) ^ (1 / p)
  have hδ : 0 < δ := Real.rpow_pos_of_pos (div_pos hε (by positivity)) _
  obtain ⟨M₀, hM₀⟩ := (by simpa [Filter.eventually_cofinite] using
    (lorentz_tendsto_cofinite_zero hns y).eventually_lt_const hδ :
      {i : ℕ | δ ≤ |y i|}.Finite).bddAbove
  refine ⟨M₀ + 1, fun M hM ↦ ?_⟩
  have hle_δ : decreasingRearrangement (fun i ↦ |(y_M M) i|) n ≤ δ :=
    decreasingRearrangement_le_of_card_le hδ.le (s := ∅) (by simp) fun i _ ↦ by
      change |CoeFun.coe (y_M M) i| ≤ _; rw [seqRestrictCLM_apply]; split_ifs with hi
      · by_contra! hgt; exact (by simpa using hi : M ≤ i).not_gt
          ((hM₀ (show i ∈ {j | δ ≤ |y j|} from hgt.le)).trans_lt (by omega))
      · simpa using hδ.le
  have hnn := decreasingRearrangement_nonneg (r := fun i ↦ |(y_M M) i|) n
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hnn _) hwn)]
  calc decreasingRearrangement (fun i ↦ |(y_M M) i|) n ^ p * w n
      ≤ δ ^ p * (w n + 1) := mul_le_mul (Real.rpow_le_rpow hnn hle_δ hp0.le)
        (le_add_of_nonneg_right zero_le_one) hwn (Real.rpow_nonneg hδ.le _)
    _ = ε / 2 := by
        rw [← Real.rpow_mul (div_pos hε (by positivity)).le, one_div_mul_cancel hp0.ne',
          Real.rpow_one, show ε / (2 * (w n + 1)) * (w n + 1) = ε / 2 by field_simp]
    _ < ε := half_lt_self hε

private lemma lorentz_tsum_w_sub_le (hw1 : Antitone w) (hw0 : ∀ n, 0 ≤ w n) {q M₁ : ℕ}
    (hq : q ≤ M₁) : Summable (fun n ↦ w n - w (q + n)) ∧
      ∑' n, (w n - w (q + n)) ≤ ∑ k ∈ Finset.range M₁, w k := by
  refine summable_tsum_of_bdd (fun n ↦ sub_nonneg.mpr (hw1 (Nat.le_add_left n q))) fun K ↦ ?_
  have h1 := Finset.sum_range_add w q K; have h2 := Finset.sum_range_add w K q
  rw [add_comm q K] at h1; rw [Finset.sum_sub_distrib]
  have hW := Finset.sum_le_sum_of_subset_of_nonneg (f := w) (Finset.range_mono hq) fun _ _ _ ↦ hw0 _
  linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.range q) ↦ hw0 (K + k)]

private lemma dR_add_ge_shift {b_seq g_seq : ℕ → ℝ} (hb0 : ∀ i, 0 ≤ b_seq i)
    (hg0 : ∀ i, 0 ≤ g_seq i) (hb_bdd : BddAbove (Set.range b_seq))
    (hg_bdd : BddAbove (Set.range g_seq)) {s_hi : Finset ℕ} {α : ℝ}
    (hs_hi : ∀ i ∈ s_hi, α ≤ b_seq i) (hg_supp : ∀ i ∈ s_hi, g_seq i = 0)
    (hg_le : ∀ i, g_seq i ≤ α) (n : ℕ) :
    decreasingRearrangement g_seq n ≤
      decreasingRearrangement (fun i ↦ b_seq i + g_seq i) (s_hi.card + n) := by
  set wseq : ℕ → ℝ := fun i ↦ b_seq i + g_seq i
  have hw_bdd : BddAbove (Set.range wseq) := let ⟨Mb, hMb⟩ := hb_bdd; let ⟨Mg, hMg⟩ := hg_bdd
    ⟨Mb + Mg, fun _ ⟨i, hi⟩ ↦ hi ▸ add_le_add (hMb ⟨i, rfl⟩) (hMg ⟨i, rfl⟩)⟩
  by_contra! hlt
  set t := (decreasingRearrangement wseq (s_hi.card + n) + decreasingRearrangement g_seq n) / 2
  have ht_def : t =
      (decreasingRearrangement wseq (s_hi.card + n) + decreasingRearrangement g_seq n) / 2 := rfl
  have ht0 : 0 ≤ t := div_nonneg (add_nonneg (decreasingRearrangement_nonneg (s_hi.card + n))
    (decreasingRearrangement_nonneg n)) two_pos.le
  obtain ⟨T, hT_card, hT_ge⟩ :=
    (lt_decreasingRearrangement_iff hg_bdd ht0 n).mp (by linarith [ht_def])
  have hdisj : Disjoint s_hi T := Finset.disjoint_left.mpr fun i his hiT ↦ by
    have := hT_ge i hiT; rw [hg_supp i his] at this; linarith
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
  have hle_t := le_decreasingRearrangement hw_bdd (n := s_hi.card + n) (s := s_hi ∪ T)
    (by rw [Finset.card_union_of_disjoint hdisj, hT_card]; omega) fun i hi ↦ by
      rcases Finset.mem_union.mp hi with his | hiT
      exacts [((hT_ge i₀ hi₀).le.trans (hg_le i₀)).trans
        ((hs_hi i his).trans (le_add_of_nonneg_right (hg0 i))),
        (hT_ge i hiT).le.trans (le_add_of_nonneg_left (hb0 i))]
  linarith [ht_def]

private lemma lorentz_tail_sup_tendsto_zero (hns : ¬ Summable w)
    {u : ℕ → LorentzSeqSpace w hw p hp} {x : LorentzSeqSpace w hw p hp}
    (hu : ∀ m, ‖u m‖ = 1) (hx : ‖x‖ = 1) (hpt : ∀ i, Tendsto (fun m ↦ u m i) atTop (𝓝 (x i)))
    {α : ℝ} (hα : 0 < α) : ∃ M N : ℕ, ∀ m ≥ N, ∀ j ≥ M, |u m j| ≤ α := by
  have hp0 := zero_lt_one.trans_le hp
  have hw_pos (n : ℕ) : 0 < w n := by
    by_contra! hle; exact hns (summable_of_ne_finset_zero (s := Finset.range n) fun k hk ↦
      le_antisymm ((hw.1 (by simpa using hk)).trans hle) (hw.2.1 k))
  let r (y : LorentzSeqSpace w hw p hp) (n : ℕ) := decreasingRearrangement (fun i ↦ |y i|) n
  let a (y : LorentzSeqSpace w hw p hp) (n : ℕ) := (r y n) ^ p * w n
  have ha_tsum (y : LorentzSeqSpace w hw p hp) (hy : ‖y‖ = 1) : ∑' n, a y n = 1 := by
    rw [← LorentzSeqSpace.norm_rpow_eq_tsum y, hy, Real.one_rpow]
  have ha_ge (k : ℕ) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ m in atTop, a x k - δ ≤ a (u m) k := by
    by_cases hle : a x k ≤ δ
    · exact Eventually.of_forall fun m ↦
        (sub_nonpos.mpr hle).trans (lorentz_term_nn hw.2.1 (u m).2.bddAbove k)
    · push Not at hle
      have hd0 : 0 ≤ (a x k - δ) / w k := div_nonneg (sub_nonneg.mpr hle.le) (hw_pos k).le
      have hlt : ((a x k - δ) / w k) ^ (1 / p) < r x k := (Real.rpow_lt_rpow_iff
        (Real.rpow_nonneg hd0 _) (decreasingRearrangement_nonneg k) hp0).mp (by
          rw [one_div, Real.rpow_inv_rpow hd0 hp0.ne', div_lt_iff₀ (hw_pos k)]; linarith)
      refine (eventually_le_dR_of_tendsto (fun m ↦ (u m).2.bddAbove) x.2.bddAbove hpt k
        (Real.rpow_nonneg hd0 _) hlt).mono fun m hm ↦ ?_
      have h1 := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (Real.rpow_nonneg hd0 _)
        hm hp0.le) (hw.2.1 k)
      rwa [one_div, Real.rpow_inv_rpow hd0 hp0.ne', div_mul_cancel₀ _ (hw_pos k).ne'] at h1
  have ha_conv (n : ℕ) : Tendsto (fun m ↦ a (u m) n) atTop (𝓝 (a x n)) :=
    Metric.tendsto_atTop.mpr fun ε hε ↦ by
      obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp x.2.summable.hasSum.tendsto_sum_nat
        (ε / 2) (half_pos hε)
      let M := max M₀ (n + 1); have hnM : n ∈ Finset.range M := Finset.mem_range.mpr (by omega)
      have hMx : 1 - ε / 2 < ∑ k ∈ Finset.range M, a x k := by
        have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := a x)
          (Finset.range_mono (le_max_left M₀ (n + 1))) fun _ _ _ ↦
            lorentz_term_nn hw.2.1 x.2.bddAbove _
        have h2 := hM₀ M₀ le_rfl
        rw [ha_tsum x hx, dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr
          ((x.2.summable.sum_le_tsum _ fun _ _ ↦
            lorentz_term_nn hw.2.1 x.2.bddAbove _).trans_eq (ha_tsum x hx)))] at h2
        linarith
      let δ := ε / (2 * (M : ℝ)); have hδ : 0 < δ := div_pos hε (by positivity)
      obtain ⟨N, hN⟩ := eventually_atTop.mp
        ((Filter.eventually_all_finset (Finset.range M)).mpr fun k _ ↦ ha_ge k hδ)
      refine ⟨N, fun m hm ↦ ?_⟩; rw [Real.dist_eq, abs_lt]
      have hsum_le : ∑ k ∈ Finset.range M, a (u m) k ≤ 1 :=
        ((u m).2.summable.sum_le_tsum _ fun _ _ ↦
          lorentz_term_nn hw.2.1 (u m).2.bddAbove _).trans_eq (ha_tsum (u m) (hu m))
      have hsingle := Finset.single_le_sum (f := fun k ↦ a (u m) k - (a x k - δ))
        (fun k hk ↦ sub_nonneg.mpr (hN m hm k hk)) hnM
      have hM_δ : (M : ℝ) * δ = ε / 2 := by
        have : (M : ℝ) ≠ 0 := by positivity
        dsimp [δ]; field_simp
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, hM_δ] at hsingle
      have hδ_le : δ ≤ ε / 2 :=
        div_le_div_of_nonneg_left hε.le two_pos (by exact_mod_cast (by omega : 2 ≤ 2 * M))
      have := hN m hm n hnM; constructor <;> linarith
  have hr_conv (n : ℕ) : Tendsto (fun m ↦ r (u m) n) atTop (𝓝 (r x n)) :=
    ((((by simpa [a, (hw_pos n).ne'] using (ha_conv n).div_const (w n) :
      Tendsto (fun m ↦ (r (u m) n) ^ p) atTop (𝓝 ((r x n) ^ p)))).rpow_const
        (.inr (one_div_nonneg.mpr hp0.le))).congr fun m ↦ by
      change ((r (u m) n) ^ p) ^ (1 / p) = r (u m) n
      rw [← Real.rpow_mul (decreasingRearrangement_nonneg n),
        mul_one_div_cancel hp0.ne', Real.rpow_one]).trans_eq (by
      rw [← Real.rpow_mul (decreasingRearrangement_nonneg n),
        mul_one_div_cancel hp0.ne', Real.rpow_one])
  classical
  let T : Finset ℕ := (by simpa [Filter.eventually_cofinite] using
    (lorentz_tendsto_cofinite_zero hns x).eventually_lt_const (half_pos hα) :
      {i : ℕ | α / 2 ≤ |x i|}.Finite).toFinset
  obtain ⟨t, ht_mem, ht_not⟩ := ((Set.Ioo_infinite (half_lt_self hα)).sdiff
    (T.image fun i ↦ |x i| : Finset ℝ).finite_toSet).nonempty
  let S := T.filter fun i ↦ t < |x i|
  have hS_card : r x S.card < t := by
    have hle : r x S.card ≤ t := decreasingRearrangement_le_of_card_le (by linarith [ht_mem.1])
      le_rfl fun i hi ↦ by
        by_cases hiT : i ∈ T
        · by_contra! hlt; exact hi (Finset.mem_filter.mpr ⟨hiT, hlt⟩)
        · linarith [(by simpa [T] using hiT : |x i| < α / 2), ht_mem.1]
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    obtain ⟨i, hi⟩ := TauCeti.exists_eq_decreasingRearrangement
      (lorentz_tendsto_cofinite_zero hns x) (heq ▸ by linarith [ht_mem.1] : 0 < r x S.card)
    by_cases hiT : i ∈ T
    · exact ht_not (Finset.mem_coe.mpr ((hi.trans heq) ▸ Finset.mem_image_of_mem _ hiT))
    · linarith [(by simpa [T] using hiT : |x i| < α / 2), ht_mem.1, hi.trans heq]
  obtain ⟨M, hM⟩ := S.exists_nat_subset_range
  obtain ⟨N, hN⟩ := eventually_atTop.mp (((hr_conv S.card).eventually (Iio_mem_nhds hS_card)).and
    ((Filter.eventually_all_finset S).mpr fun i hi ↦
      ((continuous_abs.tendsto (x i)).comp (hpt i)).eventually
        (Ioi_mem_nhds (Finset.mem_filter.mp hi).2)))
  refine ⟨M, N, fun m hm j hj ↦ ?_⟩; by_contra! hgt
  exact (hN m hm).1.not_ge <| le_decreasingRearrangement (u m).2.bddAbove (n := S.card)
    (s := insert j S)
    (Finset.card_insert_of_notMem fun h ↦ (Finset.mem_range.mp (hM h)).not_ge hj) fun i hi ↦ by
      rcases Finset.mem_insert.mp hi with rfl | his
      exacts [(ht_mem.2.trans hgt).le, ((hN m hm).2 i his).le]

private lemma not_isSeqOrderContinuous_lorentz_of_summable (hsum : Summable w) :
    ¬ IsSeqOrderContinuous ℕ (LorentzSeqSpace w hw p hp) := by
  classical have hp0 := zero_lt_one.trans_le hp
  have hx_mem : MemLorentz w p (fun _ ↦ 1) := memLorentz_iff.mpr ⟨⟨1, by rintro _ ⟨_, rfl⟩; simp⟩,
    Summable.of_nonneg_of_le (fun n ↦ lorentz_term_nn hw.2.1 ⟨1, by rintro _ ⟨_, rfl⟩; simp⟩ n)
      (fun n ↦ (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (decreasingRearrangement_nonneg n)
        (decreasingRearrangement_le_of_card_le zero_le_one
        (s := ∅) (by simp) fun _ _ ↦ by simp) hp0.le) (hw.2.1 n)).trans_eq (by simp)) hsum⟩
  refine not_isSeqOrderContinuous_of_subseq (⟨fun _ ↦ 1, hx_mem⟩ : LorentzSeqSpace w hw p hp)
    (fun _ _ h ↦ h) one_pos (fun k ↦ by change 1 ≤ |((fun _ : ℕ ↦ (1 : ℝ)) k)|; simp) fun n ↦ ?_
  let e := seqSingle ℕ (LorentzSeqSpace w hw p hp) n
  have hseq (k) : CoeFun.coe e k = if k = n then (1 : ℝ) else 0 :=
    seqSingle_apply (Γ := ℕ) (E := LorentzSeqSpace w hw p hp) n k
  refine (Real.rpow_left_inj (norm_nonneg _) zero_le_one hp0.ne').mp ?_
  rw [LorentzSeqSpace.norm_rpow_eq_tsum, Real.one_rpow, tsum_eq_single 0 fun k hk ↦ by
    rw [dR_eq_zero_of_subset e.2.bddAbove (s := {n}) (fun i hi ↦ by
      change |CoeFun.coe e i| = 0; rw [hseq]; simp [show i ≠ n by simpa using hi])
      (by simpa using Nat.succ_le_of_lt (Nat.pos_of_ne_zero hk)),
      Real.zero_rpow hp0.ne', zero_mul]]
  have h0 : decreasingRearrangement (fun i ↦ |e i|) 0 = 1 := le_antisymm
    (decreasingRearrangement_le_of_card_le zero_le_one (s := ∅) (by simp) fun i _ ↦ by
      change |CoeFun.coe e i| ≤ 1; rw [hseq]; split_ifs <;> norm_num)
    (le_decreasingRearrangement e.2.bddAbove (s := {n}) (Finset.card_singleton n) fun i hi ↦ by
      rw [Finset.mem_singleton.mp hi]; change 1 ≤ |CoeFun.coe e n|; simp [hseq])
  rw [h0, Real.one_rpow, hw.2.2.1, mul_one]

/-- **Table 2, Row 3 (`H(point-wise)` for `d(w, p)`)** (`main.tex` lines 2417, 2505):
for `1 ≤ p < ∞`, `LorentzSeqSpace w hw p hp` has `H(point-wise)` iff `¬ Summable w`. -/
theorem hasAbstractKadecKlee_pointwiseTop_lorentz_iff {w : ℕ → ℝ}
    {hw : Antitone w ∧ (∀ n, 0 ≤ w n) ∧ w 0 = 1 ∧ Tendsto w atTop (𝓝 0)} {p : ℝ} {hp : 1 ≤ p} :
    HasAbstractKadecKlee (LorentzSeqSpace w hw p hp)
        (pointwiseTop ℕ (LorentzSeqSpace w hw p hp)) ↔ ¬ Summable w := by
  classical have hp0 := zero_lt_one.trans_le hp
  refine ⟨fun hKK hsum ↦ not_hasAbstractKadecKlee_pointwise_of_not_oc
      (not_isSeqOrderContinuous_lorentz_of_summable hsum) hKK,
    fun hns ↦ hasAbstractKadecKlee_iff.mpr fun u x hu hx hpt ↦ ?_⟩
  let E := LorentzSeqSpace w hw p hp
  let _ : TopologicalSpace E := UniformSpace.toTopologicalSpace
  let R := seqRestrictCLM ℕ E
  have hsp (M : ℕ) (z : E) : R (Finset.range M : Set ℕ) z + R (Finset.range M : Set ℕ)ᶜ z = z :=
    congrArg (fun T : E →L[ℝ] E ↦ T z)
      (seqRestrictCLM_add_compl (Γ := ℕ) (E := E) (Finset.range M : Set ℕ))
  rw [tendsto_pointwiseTop_iff] at hpt; refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  let δ := min ((ε / 4) ^ p / 4) (1 / 2)
  have hδ : 0 < δ := lt_min (div_pos (Real.rpow_pos_of_pos (by positivity) p) (by norm_num))
    (by norm_num)
  have h1δ : 0 < 1 - δ := by linarith [min_le_right ((ε / 4) ^ p / 4) (1 / 2)]
  have hgap : 0 < 1 - (1 - δ) ^ (1 / p) :=
    sub_pos.mpr (Real.rpow_lt_one h1δ.le (by linarith) (one_div_pos.mpr hp0))
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp ((lorentz_tail_tendsto_zero hns x).eventually
    (Iio_mem_nhds (lt_min (by positivity : 0 < ε / 4) hgap)))
  let x_head := R (Finset.range M₁ : Set ℕ) x
  have hx_head_gt : (1 - δ) ^ (1 / p) < ‖x_head‖ := by
    have h1 := hsp M₁ x ▸ norm_add_le x_head (R (Finset.range M₁ : Set ℕ)ᶜ x)
    linarith [hx, (hM₁ M₁ le_rfl).trans_le (min_le_right _ _)]
  let η := (‖x_head‖ - (1 - δ) ^ (1 / p)) / 2; have hη : 0 < η := half_pos (sub_pos.mpr hx_head_gt)
  have hx_η_gt : 1 - δ < (‖x_head‖ - η) ^ p :=
    (by rw [one_div, Real.rpow_inv_rpow h1δ.le hp0.ne'] :
      1 - δ = ((1 - δ) ^ (1 / p)) ^ p).trans_lt
      (Real.rpow_lt_rpow (Real.rpow_nonneg h1δ.le _) (by dsimp [η]; linarith) hp0)
  let e₁ := seqFinsetIndicator ℕ E (Finset.range M₁); let W₁ := ∑ k ∈ Finset.range M₁, w k
  have hW₁ : 0 ≤ W₁ := Finset.sum_nonneg fun k _ ↦ hw.2.1 k
  let α := min (η / (4 * (‖e₁‖ + 1))) ((δ / (2 * (W₁ + 1))) ^ (1 / p))
  have hα : 0 < α :=
    lt_min (div_pos hη (by positivity)) (Real.rpow_pos_of_pos (div_pos hδ (by linarith)) _)
  have hαe : α * ‖e₁‖ < η / 2 := (mul_le_mul (min_le_left _ _) (le_add_of_nonneg_right zero_le_one)
    (norm_nonneg _) (by positivity)).trans_lt (by
      have : ‖e₁‖ + 1 ≠ 0 := by positivity
      rw [show η / (4 * (‖e₁‖ + 1)) * (‖e₁‖ + 1) = η / 4 by field_simp]; linarith)
  have hαW : α ^ p * W₁ < δ := ((mul_le_mul ((Real.rpow_le_rpow hα.le (min_le_right _ _)
    hp0.le).trans_eq (by rw [one_div, Real.rpow_inv_rpow (div_pos hδ (by linarith)).le hp0.ne']))
      (le_add_of_nonneg_right zero_le_one) hW₁ (div_pos hδ (by linarith)).le)).trans_lt (by
        rw [show δ / (2 * (W₁ + 1)) * (W₁ + 1) = δ / 2 by field_simp]; exact half_lt_self hδ)
  obtain ⟨M₀, N₁, hsup⟩ := lorentz_tail_sup_tendsto_zero hns hu hx hpt hα; let M₂ := max M₁ M₀
  have hhead (F : Finset ℕ) : Tendsto (fun m ↦ R (F : Set ℕ) (u m - x)) atTop (𝓝 0) := by
    simp_rw [R, seqRestrictCLM_finset_eq_sum,
      show (0 : E) = ∑ i ∈ F, (0 : ℝ) • seqSingle ℕ E i by simp]
    exact tendsto_sum_finset F fun i _ ↦ by
      simpa [coe_sub] using ((hpt i).sub_const (CoeFun.coe x i)).smul_const (seqSingle ℕ E i)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
    (((hhead (Finset.range M₁)).eventually (Metric.ball_mem_nhds 0 (half_pos hη))).and
      ((hhead (Finset.range M₂)).eventually (Metric.ball_mem_nhds 0 (by positivity : 0 < ε / 4))))
  refine ⟨max N₁ N₂, fun m hm ↦ ?_⟩
  have hm₁ := (le_max_left _ _).trans hm; have hm₂ := (le_max_right _ _).trans hm
  let s_m := (Finset.range M₁).filter fun i ↦ α ≤ |u m i|; let q_m := s_m.card
  let z_m := R (s_m : Set ℕ) (u m); let g_m := R (Finset.range M₂ : Set ℕ)ᶜ (u m)
  let y_m := z_m + g_m
  have hs_lt {i : ℕ} (his : i ∈ s_m) : i < M₂ :=
    (Finset.mem_range.mp (Finset.mem_filter.mp his).1).trans_le (le_max_left M₁ M₀)
  have hz_diff : ‖R (Finset.range M₁ : Set ℕ) (u m) - z_m‖ ≤ α * ‖e₁‖ := by
    rw [← Real.norm_of_nonneg hα.le, ← norm_smul]; refine norm_le_of_abs_le (Γ := ℕ) fun i ↦ ?_
    rw [coe_sub, seqRestrictCLM_apply, seqRestrictCLM_apply, coe_smul, seqFinsetIndicator_apply]
    simp only [Finset.mem_coe]; by_cases hi1 : i ∈ Finset.range M₁
    · by_cases his : i ∈ s_m
      · simp [hi1, his]
      · have hlt : |CoeFun.coe (u m) i| < α := by
          by_contra! hle; exact his (Finset.mem_filter.mpr ⟨hi1, hle⟩)
        simp [hi1, his, abs_of_nonneg hα.le, hlt.le]
    · simp [hi1, show i ∉ s_m from fun h ↦ hi1 (Finset.mem_filter.mp h).1]
  have hz_norm_gt : 1 - δ < ‖z_m‖ ^ p := by
    have hhead1 : ‖R (Finset.range M₁ : Set ℕ) (u m - x)‖ < η / 2 := by
      simpa [dist_zero_right] using (hN₂ m hm₂).1
    have hsub : ‖x_head - z_m‖ < η := (norm_sub_le_norm_sub_add_norm_sub x_head
      (R (Finset.range M₁ : Set ℕ) (u m)) z_m).trans_lt (by
        rw [norm_sub_rev x_head, ← map_sub (R (Finset.range M₁ : Set ℕ)) (u m) x]
        linarith [hz_diff.trans_lt hαe])
    have hx_pos : 0 ≤ ‖x_head‖ - η := by
      have := Real.rpow_nonneg h1δ.le (1 / p); dsimp [η]; linarith
    exact hx_η_gt.trans (Real.rpow_lt_rpow hx_pos (by linarith [norm_sub_norm_le x_head z_m]) hp0)
  have hg_le_α (i : ℕ) : |g_m i| ≤ α := by
    change |CoeFun.coe (R (Finset.range M₂ : Set ℕ)ᶜ (u m)) i| ≤ α; rw [seqRestrictCLM_apply]
    split_ifs with hi
    exacts [hsup m hm₁ i (by simpa [M₂] using hi : M₁ ≤ i ∧ M₀ ≤ i).2, by simp [hα.le]]
  have hy_eq : (fun i ↦ |y_m i|) = (fun i ↦ |z_m i| + |g_m i|) := funext fun i ↦ by
    change |CoeFun.coe (z_m + g_m) i| = |CoeFun.coe z_m i| + |CoeFun.coe g_m i|
    rw [coe_add, seqRestrictCLM_apply, seqRestrictCLM_apply]
    by_cases his : i ∈ s_m; · simp [his, (hs_lt his).not_ge]
    · simp [his]
  have hy_norm_le : ‖y_m‖ ^ p ≤ 1 := (Real.rpow_le_rpow (norm_nonneg _)
    (norm_le_of_abs_le (Γ := ℕ) fun i ↦ by
      change |CoeFun.coe (z_m + g_m) i| ≤ |CoeFun.coe (u m) i|
      rw [coe_add, seqRestrictCLM_apply, seqRestrictCLM_apply]
      by_cases his : i ∈ s_m; · simp [(hs_lt his).not_ge, his]
      · simp [his]; split_ifs <;> simp) hp0.le).trans_eq (by rw [hu m, Real.one_rpow])
  let Rz := decreasingRearrangement (fun i ↦ |z_m i|)
  let Rg := decreasingRearrangement (fun i ↦ |g_m i|)
  let Ry := decreasingRearrangement (fun i ↦ |y_m i|)
  have hzy (k : ℕ) : Rz k ≤ Ry k := decreasingRearrangement_mono y_m.2.bddAbove
    (fun i ↦ by rw [congrFun hy_eq i]; exact le_add_of_nonneg_right (abs_nonneg _)) k
  have hgy (n : ℕ) : Rg n ≤ Ry (q_m + n) := by
    simpa only [← hy_eq] using dR_add_ge_shift (fun i ↦ abs_nonneg (z_m i))
      (fun i ↦ abs_nonneg (g_m i)) z_m.2.bddAbove g_m.2.bddAbove (s_hi := s_m) (fun i his ↦ by
        change α ≤ |CoeFun.coe z_m i|; dsimp [z_m]; rw [seqRestrictCLM_apply]
        simp only [Finset.mem_coe, his, ↓reduceIte]; exact (Finset.mem_filter.mp his).2)
      (fun i his ↦ by
        change |CoeFun.coe g_m i| = 0; dsimp only [g_m]; rw [seqRestrictCLM_apply]
        simp [(hs_lt his).not_ge]) hg_le_α n
  have hRz_nn (k) : 0 ≤ Rz k := decreasingRearrangement_nonneg k
  have hRg_nn (k) : 0 ≤ Rg k := decreasingRearrangement_nonneg k
  have hz_sum : ‖z_m‖ ^ p = ∑ k ∈ Finset.range q_m, (Rz k) ^ p * w k := by
    rw [LorentzSeqSpace.norm_rpow_eq_tsum]; refine tsum_eq_sum (s := Finset.range q_m) fun k hk ↦ ?_
    rw [dR_eq_zero_of_subset z_m.2.bddAbove (s := s_m) (fun i hi ↦ by
      change |CoeFun.coe z_m i| = 0; rw [seqRestrictCLM_apply]; simp [hi])
      (by simpa [q_m] using hk), Real.zero_rpow hp0.ne', zero_mul]
  have hysum : Summable fun n ↦ (Ry (q_m + n)) ^ p * w (q_m + n) :=
    (y_m.2.summable.comp_injective (add_right_injective q_m)).congr fun _ ↦ rfl
  have hs1 : Summable fun n ↦ (Rg n) ^ p * w (q_m + n) := Summable.of_nonneg_of_le
    (fun n ↦ mul_nonneg (Real.rpow_nonneg (hRg_nn n) _) (hw.2.1 _))
    (fun n ↦ mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (hRg_nn n) (hgy n) hp0.le) (hw.2.1 _))
    hysum
  have hsum_y_split : ‖z_m‖ ^ p + ∑' n, (Rg n) ^ p * w (q_m + n) ≤ ‖y_m‖ ^ p := by
    rw [LorentzSeqSpace.norm_rpow_eq_tsum y_m]
    have hys := y_m.2.summable.sum_add_tsum_nat_add q_m
    change ∑ k ∈ Finset.range q_m, Ry k ^ p * w k + ∑' n, Ry (n + q_m) ^ p * w (n + q_m) =
      ∑' n, Ry n ^ p * w n at hys
    simp_rw [add_comm _ q_m] at hys; rw [← hys, hz_sum]
    exact add_le_add (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (hRz_nn k) (hzy k) hp0.le) (hw.2.1 k)) (hs1.tsum_le_tsum (fun n ↦
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (hRg_nn n) (hgy n) hp0.le) (hw.2.1 _)) hysum)
  obtain ⟨hw_diff_s, hw_diff_le⟩ := lorentz_tsum_w_sub_le hw.1 hw.2.1 (q := q_m) (M₁ := M₁)
    ((Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Finset.card_range M₁))
  have hg_le_α' (n : ℕ) : Rg n ≤ α :=
    decreasingRearrangement_le_of_card_le hα.le (s := ∅) (by simp) fun i _ ↦ hg_le_α i
  have hg_norm_lt : ‖g_m‖ < ε / 4 := by
    have hs2 : Summable fun n ↦ (Rg n) ^ p * (w n - w (q_m + n)) := Summable.of_nonneg_of_le
      (fun n ↦ mul_nonneg (Real.rpow_nonneg (hRg_nn n) _)
        (sub_nonneg.mpr (hw.1 (Nat.le_add_left n q_m))))
      (fun n ↦ mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (hRg_nn n) (hg_le_α' n) hp0.le)
        (sub_nonneg.mpr (hw.1 (Nat.le_add_left n q_m)))) (hw_diff_s.mul_left _)
    have hsplit : ‖g_m‖ ^ p = ∑' n, (Rg n) ^ p * w (q_m + n) +
        ∑' n, (Rg n) ^ p * (w n - w (q_m + n)) := by
      rw [LorentzSeqSpace.norm_rpow_eq_tsum, ← hs1.tsum_add hs2]; exact tsum_congr fun n ↦ by ring
    have hdiff_le : ∑' n, (Rg n) ^ p * (w n - w (q_m + n)) ≤ α ^ p * W₁ :=
      (hs2.tsum_le_tsum (fun n ↦ mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (hRg_nn n)
        (hg_le_α' n) hp0.le) (sub_nonneg.mpr (hw.1 (Nat.le_add_left n q_m))))
        (hw_diff_s.mul_left _)).trans <| by
          rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left hw_diff_le (Real.rpow_nonneg hα.le _)
    have h2δ : 2 * δ ≤ (ε / 4) ^ p / 2 := by linarith [min_le_left ((ε / 4) ^ p / 4) (1 / 2)]
    have heps : 0 < (ε / 4) ^ p := Real.rpow_pos_of_pos (by positivity) p
    exact (Real.rpow_lt_rpow_iff (norm_nonneg _) (by positivity) hp0).mp (by linarith)
  have hhead_2 : ‖R (Finset.range M₂ : Set ℕ) (u m - x)‖ < ε / 4 := by
    simpa [dist_zero_right] using (hN₂ m hm₂).2
  have hxtail : ‖R (Finset.range M₂ : Set ℕ)ᶜ x‖ < ε / 4 :=
    (norm_le_of_abs_le (Γ := ℕ) fun i ↦ by
      rw [seqRestrictCLM_apply, seqRestrictCLM_apply]; split_ifs with h2 h1
      exacts [le_rfl, absurd (Finset.mem_range.mpr ((Finset.mem_range.mp
        (by simpa using h1)).trans_le (le_max_left _ _))) h2, by simp [abs_nonneg],
        le_rfl]).trans_lt ((hM₁ M₁ le_rfl).trans_le (min_le_left _ _))
  have hdecomp : u m - x =
      R (Finset.range M₂ : Set ℕ) (u m - x) + (g_m - R (Finset.range M₂ : Set ℕ)ᶜ x) := by
    nth_rw 1 [← hsp M₂ (u m - x)]; dsimp only [R, g_m]; rw [map_sub, map_sub]
  rw [dist_eq_norm, hdecomp]
  exact (norm_add_le _ _).trans_lt ((add_lt_add hhead_2
    ((norm_sub_le _ _).trans_lt (add_lt_add hg_norm_lt hxtail))).trans_le (by linarith))

/-- **Table 2, Row 3 (`H(weak)` for `d(w, p)`)** (`main.tex` lines 2417, 2505):
for `1 ≤ p < ∞`, `LorentzSeqSpace w hw p hp` has `H(weak)` iff `¬ Summable w`. -/
theorem hasKadecKlee_lorentz_iff {w : ℕ → ℝ}
    {hw : Antitone w ∧ (∀ n, 0 ≤ w n) ∧ w 0 = 1 ∧ Tendsto w atTop (𝓝 0)} {p : ℝ} {hp : 1 ≤ p} :
    NormedSpace.HasKadecKlee ℝ (LorentzSeqSpace w hw p hp) ↔ ¬ Summable w :=
  ⟨fun hKK hsum ↦ not_hasKadecKlee_of_not_oc (not_isSeqOrderContinuous_lorentz_of_summable hsum)
    hKK,
   fun hns ↦ hasKadecKlee_of_pointwise (hasAbstractKadecKlee_pointwiseTop_lorentz_iff.mpr hns)⟩

end LorentzKadecKlee

end Papers.arxiv_2411_09430
