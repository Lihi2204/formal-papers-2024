module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valery V. Ryzhikov, "Non-recurrence and
   divergent $\bf ({p(n)},{q(n)})$-averages for deterministic automorphisms", arXiv:2410.11787,
   https://arxiv.org/abs/2410.11787. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_11787.PoissonSimpleSpectrum
public import Papers.arxiv_2410_11787.RankOne
public import Papers.arxiv_2410_11787.RankOneDynamics
public import Papers.arxiv_2410_11787.SpectralProperties
public import Papers.arxiv_2410_11787.UnitarySpectrum

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Literal Two-Block Katok-Spacer Formula and Weak-Limit Counterexample

Completes the formal analysis of the literal two-block Katok spacer specification
($r_j = 2j$, $s_j(i) = 0$ on the first $j$ columns, and $s_j(i) = 1$ on the remaining $j$
columns):

1. `RankOneParams.literal_katok_formula_inconsistent`: shows that the literal overlapping index
   bounds $1 \le i \le j \implies s(i) = 0$ and $1 \le i \le 2j \implies s(i) = 1$ are
   inconsistent for every $j \ge 1$.
2. `RankOneParams.tendsto_inner_koopmanOp_twoBlock`: proves that along any strictly increasing
   sequence of two-block Katok stages `(j k)`, the Koopman powers $U^{h_{j_k} + 1}$ converge
   weakly on $L^2(\mathrm{phaseVol})$ to $\frac{1}{2} I + \frac{1}{2} U$.
3. `twoBlockKatokParams`, `twoBlockKatokParams_hasTwoBlockKatokStage`, and
   `twoBlockKatokParams_not_poly`: constructs an explicit rank-one system realizing two-block
   Katok stages along odd indices $2k + 1$ whose weak limit
   $\frac{1}{2} \langle f_0, f_0 \rangle + \frac{1}{2} \langle U f_0, f_0 \rangle$ separates
   from $\langle U^2 f_0, f_0 \rangle$.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2410_11787

/-! ### 1. Inconsistency of Literal Overlapping Bounds -/

/-- Overlapping literal Katok spacer bounds $1 \le i \le j \implies s(i) = 0$ and
$1 \le i \le 2j \implies s(i) = 1$ are inconsistent whenever $j \ge 1$. -/
theorem RankOneParams.literal_katok_formula_inconsistent (s : ℕ → ℕ) {j : ℕ} (hj : 1 ≤ j)
    (h0 : ∀ i, 1 ≤ i → i ≤ j → s i = 0)
    (h1 : ∀ i, 1 ≤ i → i ≤ 2 * j → s i = 1) : False := by
  have hs0 : s 1 = 0 := h0 1 le_rfl hj
  have hs1 : s 1 = 1 := h1 1 le_rfl (by omega)
  omega

/-! ### 2. Weak Operator Limit Along Two-Block Katok Stages -/

private lemma preimage_iterate_inter_floorSetIoi_eq (p : RankOneParams)
    {J : ℕ} {A : Set PhaseSpace} {SA : Finset ℕ} (hSA : ∀ a ∈ SA, a < p.height J)
    (hEA : A = ⋃ a ∈ SA, p.floorSetIoi J a)
    {m : ℕ} {E F' : Set PhaseSpace} {a' : ℕ} (ha' : a' < p.height J)
    (himg : ((p.equiv : PhaseSpace → PhaseSpace)^[m]) '' E = F')
    (hsub : F' ⊆ p.floorSetIoi J a') :
    phaseVol (((p.equiv : PhaseSpace → PhaseSpace)^[m]) ⁻¹' A ∩ E) =
      if a' ∈ SA then phaseVol E else 0 := by
  by_cases ha'S : a' ∈ SA
  · have hsubA : F' ⊆ A := hsub.trans (hEA ▸ Set.subset_biUnion_of_mem ha'S)
    have hEsub : E ⊆ ((p.equiv : PhaseSpace → PhaseSpace)^[m]) ⁻¹' A :=
      fun x hx ↦ hsubA (himg ▸ ⟨x, hx, rfl⟩)
    rw [ite_eq_left ha'S, Set.inter_eq_right.mpr hEsub]
  · have hdisj : Disjoint A (p.floorSetIoi J a') := by
      rw [hEA, Set.disjoint_iUnion₂_left]
      intro a ha
      exact p.pairwiseDisjoint_floorSetIoi J
        (Finset.mem_coe.mpr (Finset.mem_range.mpr (hSA a ha)))
        (Finset.mem_coe.mpr (Finset.mem_range.mpr ha'))
        (fun heq ↦ ha'S (heq ▸ ha))
    have hemp : ((p.equiv : PhaseSpace → PhaseSpace)^[m]) ⁻¹' A ∩ E = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun x ⟨hxA, hxE⟩ ↦
        Set.disjoint_left.mp hdisj hxA (hsub (himg ▸ ⟨x, hxE, rfl⟩))
    rw [ite_eq_right ha'S, hemp, measure_empty]

private lemma toReal_phaseVol_preimage_inter_biUnion (p : RankOneParams)
    {J : ℕ} {A : Set PhaseSpace} (hA : MeasurableSet A)
    {S : Finset ℕ} {idx : ℕ → ℕ} (hidx : ∀ i ∈ S, idx i < p.height J)
    (hinj : Set.InjOn idx S) (m : ℕ) :
    (phaseVol (((p.equiv : PhaseSpace → PhaseSpace)^[m]) ⁻¹' A ∩
      ⋃ i ∈ S, p.floorSetIoi J (idx i))).toReal =
      ∑ i ∈ S, (phaseVol (((p.equiv : PhaseSpace → PhaseSpace)^[m]) ⁻¹' A ∩
        p.floorSetIoi J (idx i))).toReal := by
  have hdisj : (S : Set ℕ).PairwiseDisjoint fun i ↦
      ((p.equiv : PhaseSpace → PhaseSpace)^[m]) ⁻¹' A ∩ p.floorSetIoi J (idx i) := by
    intro i₁ hi₁ i₂ hi₂ hne
    exact (p.pairwiseDisjoint_floorSetIoi J
      (Finset.mem_coe.mpr (Finset.mem_range.mpr (hidx i₁ hi₁)))
      (Finset.mem_coe.mpr (Finset.mem_range.mpr (hidx i₂ hi₂)))
      (fun heq ↦ hne (hinj hi₁ hi₂ heq))).mono
      Set.inter_subset_right Set.inter_subset_right
  rw [Set.inter_iUnion₂, measure_biUnion_finset hdisj fun i _ ↦
      ((p.measurePreserving.iterate m).measurable hA).inter
        (p.measurableSet_floorSetIoi J (idx i)),
    ENNReal.toReal_sum fun i _ ↦ ne_top_of_le_ne_top (p.volume_floorSetIoi_ne_top J (idx i))
      (measure_mono Set.inter_subset_right)]

private lemma twoBlock_col_shift_eq (p : RankOneParams) {J : ℕ}
    {A : Set PhaseSpace} {SA : Finset ℕ} (hSA : ∀ a ∈ SA, a < p.height J)
    (hEA : A = ⋃ a ∈ SA, p.floorSetIoi J a)
    {b c a' : ℕ} (ha' : a' < p.height J) (hc1 : c + 1 < p.r J)
    (hsum : (p.colStart J c + b) + (p.height J + 1) = p.colStart J (c + 1) + a') :
    (phaseVol (((p.equiv : PhaseSpace → PhaseSpace)^[p.height J + 1]) ⁻¹' A ∩
      p.floorSetIoi (J + 1) (p.colStart J c + b))).toReal =
      if a' ∈ SA then p.floorLen (J + 1) else 0 := by
  have hlt_top : p.colStart J (c + 1) + a' < p.height (J + 1) :=
    Nat.lt_of_succ_lt (p.colStart_add_lt_top J ⟨c + 1, hc1⟩ ha')
  have himg : ((p.equiv : PhaseSpace → PhaseSpace)^[p.height J + 1]) ''
      p.floorSetIoi (J + 1) (p.colStart J c + b) =
      p.floorSetIoi (J + 1) (p.colStart J (c + 1) + a') := by
    rw [← hsum]
    exact p.image_iterate_floorSetIoi (J + 1) (by omega)
  have hsub : p.floorSetIoi (J + 1) (p.colStart J (c + 1) + a') ⊆ p.floorSetIoi J a' := by
    rw [p.floorSetIoi_eq_biUnion_cols J ha']
    exact Set.subset_biUnion_of_mem
      (u := fun c' ↦ p.floorSetIoi (J + 1) (p.colStart J c' + a'))
      (Finset.mem_range.mpr hc1)
  rw [preimage_iterate_inter_floorSetIoi_eq p hSA hEA ha' himg hsub]
  split_ifs
  · rw [p.volume_floorSetIoi, ENNReal.toReal_ofReal (p.floorLen_pos (J + 1)).le]
  · simp

private lemma twoBlock_floor_shift_toReal (p : RankOneParams) {J : ℕ}
    {A : Set PhaseSpace} {SA : Finset ℕ} (hSA : ∀ a ∈ SA, a < p.height J)
    (hEA : A = ⋃ a ∈ SA, p.floorSetIoi J a) {m b a' : ℕ} (ha' : a' < p.height J)
    (himg : ((p.equiv : PhaseSpace → PhaseSpace)^[m]) '' p.floorSetIoi J b =
      p.floorSetIoi J a') :
    (phaseVol (((p.equiv : PhaseSpace → PhaseSpace)^[m]) ⁻¹' A ∩
      p.floorSetIoi J b)).toReal = if a' ∈ SA then p.floorLen J else 0 := by
  rw [preimage_iterate_inter_floorSetIoi_eq p hSA hEA ha' himg Subset.rfl]
  split_ifs
  · rw [p.volume_floorSetIoi, ENNReal.toReal_ofReal (p.floorLen_pos J).le]
  · simp

private lemma twoBlock_floor_b_bound (p : RankOneParams) {J : ℕ}
    (hpJ : p.HasTwoBlockKatokStage J) {A : Set PhaseSpace} (hA : MeasurableSet A)
    {SA : Finset ℕ} (hSA : ∀ a ∈ SA, a < p.height J) (hEA : A = ⋃ a ∈ SA, p.floorSetIoi J a)
    {b : ℕ} (hb : b < p.height J) :
    |(phaseVol (((p.equiv : PhaseSpace → PhaseSpace)^[p.height J + 1]) ⁻¹' A ∩
        p.floorSetIoi J b)).toReal -
      ((1 / 2 : ℝ) * (phaseVol (A ∩ p.floorSetIoi J b)).toReal +
        (1 / 2 : ℝ) * (phaseVol (((p.equiv : PhaseSpace → PhaseSpace)^[1]) ⁻¹' A ∩
          p.floorSetIoi J b)).toReal)| ≤
      (if b + 1 < p.height J then 0 else (1 / 2 : ℝ) * p.floorLen J) +
        2 * p.floorLen (J + 1) := by
  have hJ : 1 ≤ J := hpJ.1
  have hrJ : p.r J = 2 * J := hpJ.2.1
  have hsJ := hpJ.2.2
  let T : PhaseSpace → PhaseSpace := p.equiv
  let g : ℕ → ℝ := fun c ↦
    (phaseVol ((T^[p.height J + 1]) ⁻¹' A ∩ p.floorSetIoi (J + 1) (p.colStart J c + b))).toReal
  have hg_bounds : ∀ c : ℕ, 0 ≤ g c ∧ g c ≤ p.floorLen (J + 1) := fun c ↦ ⟨ENNReal.toReal_nonneg, by
    have hle := ENNReal.toReal_mono (p.volume_floorSetIoi_ne_top (J + 1) (p.colStart J c + b))
      (measure_mono (Set.inter_subset_right :
        (T^[p.height J + 1]) ⁻¹' A ∩ p.floorSetIoi (J + 1) (p.colStart J c + b) ⊆ _))
    rwa [p.volume_floorSetIoi, ENNReal.toReal_ofReal (p.floorLen_pos (J + 1)).le] at hle⟩
  have hsplit_b : (phaseVol ((T^[p.height J + 1]) ⁻¹' A ∩ p.floorSetIoi J b)).toReal =
      ∑ c ∈ Finset.range (2 * J), g c := by
    rw [p.floorSetIoi_eq_biUnion_cols J hb, hrJ]
    refine toReal_phaseVol_preimage_inter_biUnion p hA (J := J + 1)
      (fun c hc ↦ Nat.lt_of_succ_lt
        (p.colStart_add_lt_top J ⟨c, by rw [Finset.mem_range] at hc; omega⟩ hb))
      (fun c₁ _ c₂ _ heq ↦ ?_) (p.height J + 1)
    have hstrict := colStartNat_mono_of_pos (p.height_pos J) (p.r J) (p.s J)
    rw [p.colStart_def, p.colStart_def] at heq
    exact hstrict.injective (by omega)
  let J1 : ℕ := J - 1
  have hsum_split : ∑ c ∈ Finset.range (2 * J), g c =
      (∑ c ∈ Finset.range J, g c) + (∑ c ∈ Finset.range J1, g (J + c)) + g (J + J1) := by
    rw [show 2 * J = J + (J1 + 1) by omega, Finset.sum_range_add, Finset.sum_range_succ,
      ← add_assoc]
  have hJ_len : (J : ℝ) * p.floorLen (J + 1) = (1 / 2 : ℝ) * p.floorLen J := by
    rw [p.floorLen_succ J, hrJ, Nat.cast_mul, Nat.cast_ofNat]
    have hJ0 : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hJ0]
  have herr_one :
      |(∑ c ∈ Finset.range J, g c) -
        (1 / 2 : ℝ) * (phaseVol ((T^[1]) ⁻¹' A ∩ p.floorSetIoi J b)).toReal| ≤
        if b + 1 < p.height J then 0 else (1 / 2 : ℝ) * p.floorLen J := by
    by_cases hb1 : b + 1 < p.height J
    · rw [ite_eq_left hb1]
      have hsum1 : ∑ c ∈ Finset.range J, g c =
          (J : ℝ) * (if b + 1 ∈ SA then p.floorLen (J + 1) else 0) := by
        rw [Finset.sum_congr rfl fun c hc ↦ ?_, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hcJ : c < J := Finset.mem_range.mp hc
        have hcol : p.colStart J (c + 1) = p.colStart J c + p.height J := by
          rw [p.colStart_succ J c, dite_eq_left (by omega), hsJ ⟨c, by omega⟩]; simp [hcJ]
        exact twoBlock_col_shift_eq p hSA hEA hb1 (by omega) (by omega)
      rw [hsum1, twoBlock_floor_shift_toReal p hSA hEA hb1 (p.image_iterate_floorSetIoi J hb1)]
      split_ifs <;> simp [hJ_len]
    · rw [ite_eq_right hb1]
      have hs1_nonneg : 0 ≤ ∑ c ∈ Finset.range J, g c :=
        Finset.sum_nonneg fun c _ ↦ (hg_bounds c).1
      have hs1_le : ∑ c ∈ Finset.range J, g c ≤ (1 / 2 : ℝ) * p.floorLen J :=
        (Finset.sum_le_sum fun c _ ↦ (hg_bounds c).2).trans_eq
          (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hJ_len])
      have hv1_nonneg : 0 ≤ (1 / 2 : ℝ) * (phaseVol ((T^[1]) ⁻¹' A ∩ p.floorSetIoi J b)).toReal :=
        mul_nonneg (by norm_num) ENNReal.toReal_nonneg
      have hv1_le :
          (1 / 2 : ℝ) * (phaseVol ((T^[1]) ⁻¹' A ∩ p.floorSetIoi J b)).toReal ≤
            (1 / 2 : ℝ) * p.floorLen J := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        have hle := ENNReal.toReal_mono (p.volume_floorSetIoi_ne_top J b)
          (measure_mono (Set.inter_subset_right : (T^[1]) ⁻¹' A ∩ p.floorSetIoi J b ⊆ _))
        rwa [p.volume_floorSetIoi, ENNReal.toReal_ofReal (p.floorLen_pos J).le] at hle
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  have herr_zero :
      |(∑ c ∈ Finset.range J1, g (J + c)) -
        (1 / 2 : ℝ) * (phaseVol (A ∩ p.floorSetIoi J b)).toReal| ≤ p.floorLen (J + 1) := by
    have hsum2 : ∑ c ∈ Finset.range J1, g (J + c) =
        (J1 : ℝ) * (if b ∈ SA then p.floorLen (J + 1) else 0) := by
      rw [Finset.sum_congr rfl fun c hc ↦ ?_, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hc_lt : c < J1 := Finset.mem_range.mp hc
      have hnot_lt : ¬ (J + c < J) := by omega
      have hcol : p.colStart J (J + c + 1) = p.colStart J (J + c) + p.height J + 1 := by
        rw [p.colStart_succ J (J + c), dite_eq_left (by omega), hsJ ⟨J + c, by omega⟩]
        simp [hnot_lt]
      exact twoBlock_col_shift_eq p hSA hEA hb (by omega) (by omega)
    have hvol0 : (phaseVol (A ∩ p.floorSetIoi J b)).toReal =
        if b ∈ SA then p.floorLen J else 0 := by
      simpa only [Function.iterate_zero, Set.preimage_id] using
        twoBlock_floor_shift_toReal p (m := 0) hSA hEA hb (Set.image_id (p.floorSetIoi J b))
    rw [hsum2, hvol0]
    have hJ_succ : (J : ℝ) = (J1 : ℝ) + 1 := by exact_mod_cast (by omega : J = J1 + 1)
    by_cases hbS : b ∈ SA
    · simp only [hbS, ↓reduceIte]
      have hdiff : (J1 : ℝ) * p.floorLen (J + 1) - (1 / 2 : ℝ) * p.floorLen J =
          -p.floorLen (J + 1) := by rw [← hJ_len, hJ_succ]; ring
      rw [hdiff, abs_neg, abs_of_nonneg (p.floorLen_pos (J + 1)).le]
    · simp only [hbS, ↓reduceIte, mul_zero, sub_self, abs_zero]
      exact (p.floorLen_pos (J + 1)).le
  have herr_last : |g (J + J1)| ≤ p.floorLen (J + 1) :=
    abs_le.mpr ⟨by linarith [(hg_bounds (J + J1)).1, (p.floorLen_pos (J + 1)).le],
      (hg_bounds (J + J1)).2⟩
  rw [show (phaseVol ((T^[p.height J + 1]) ⁻¹' A ∩ p.floorSetIoi J b)).toReal -
      ((1 / 2 : ℝ) * (phaseVol (A ∩ p.floorSetIoi J b)).toReal +
        (1 / 2 : ℝ) * (phaseVol ((T^[1]) ⁻¹' A ∩ p.floorSetIoi J b)).toReal) =
      ((∑ c ∈ Finset.range J, g c) -
        (1 / 2 : ℝ) * (phaseVol ((T^[1]) ⁻¹' A ∩ p.floorSetIoi J b)).toReal) +
      ((∑ c ∈ Finset.range J1, g (J + c)) -
        (1 / 2 : ℝ) * (phaseVol (A ∩ p.floorSetIoi J b)).toReal) +
      g (J + J1) by rw [hsplit_b, hsum_split]; ring]
  exact (abs_add_three _ _ _).trans (by linarith)

private lemma twoBlock_stage_bound (p : RankOneParams) {J : ℕ}
    (hpJ : p.HasTwoBlockKatokStage J) {j₁ i₁ j₂ i₂ : ℕ}
    (hj₁ : j₁ ≤ J) (hj₂ : j₂ ≤ J) (hi₁ : i₁ < p.height j₁) (hi₂ : i₂ < p.height j₂) :
    let A : Set PhaseSpace := p.floorSetIoi j₁ i₁
    let B : Set PhaseSpace := p.floorSetIoi j₂ i₂
    ‖((phaseVol (((p.equiv : PhaseSpace → PhaseSpace)^[p.height J + 1]) ⁻¹' A ∩ B)).toReal :
        ℂ) -
      ((1 / 2 : ℂ) * ((phaseVol (A ∩ B)).toReal : ℂ) +
        (1 / 2 : ℂ) * ((phaseVol (((p.equiv : PhaseSpace → PhaseSpace)^[1]) ⁻¹' A ∩
          B)).toReal : ℂ))‖ ≤
      (1 / 2 : ℝ) * p.floorLen J + p.floorLen j₂ / (J : ℝ) := by
  intro A B
  let T : PhaseSpace → PhaseSpace := p.equiv
  obtain ⟨SA, hSA, hEA⟩ := p.floorSetIoi_sub_floorSetIoi j₁ hj₁ hi₁
  obtain ⟨SB, hSB, hEB⟩ := p.floorSetIoi_sub_floorSetIoi j₂ hj₂ hi₂
  have hAm : MeasurableSet A := p.measurableSet_floorSetIoi j₁ i₁
  have hB_eq : B = ⋃ b ∈ SB, p.floorSetIoi J b := hEB
  have h_main : (phaseVol ((T^[p.height J + 1]) ⁻¹' A ∩ B)).toReal =
      ∑ b ∈ SB, (phaseVol ((T^[p.height J + 1]) ⁻¹' A ∩ p.floorSetIoi J b)).toReal :=
    hB_eq ▸ toReal_phaseVol_preimage_inter_biUnion p hAm hSB (Set.injOn_id _) (p.height J + 1)
  have h_zero : (phaseVol (A ∩ B)).toReal =
      ∑ b ∈ SB, (phaseVol (A ∩ p.floorSetIoi J b)).toReal := by
    simpa only [Function.iterate_zero, Set.preimage_id] using
      hB_eq ▸ toReal_phaseVol_preimage_inter_biUnion p hAm hSB (Set.injOn_id _) 0
  have h_one : (phaseVol ((T^[1]) ⁻¹' A ∩ B)).toReal =
      ∑ b ∈ SB, (phaseVol ((T^[1]) ⁻¹' A ∩ p.floorSetIoi J b)).toReal :=
    hB_eq ▸ toReal_phaseVol_preimage_inter_biUnion p hAm hSB (Set.injOn_id _) 1
  have hhalf_cast : ((1 / 2 : ℂ) : ℂ) = (((1 / 2 : ℝ) : ℝ) : ℂ) := by norm_num
  rw [hhalf_cast, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, h_main, h_zero, h_one,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  have hSB_vol : (SB.card : ℝ) * p.floorLen J = p.floorLen j₂ := by
    have hdisj : (SB : Set ℕ).PairwiseDisjoint (p.floorSetIoi J) := fun b₁ h₁ b₂ h₂ hne ↦
      p.pairwiseDisjoint_floorSetIoi J
        (Finset.mem_coe.mpr (Finset.mem_range.mpr (hSB b₁ h₁)))
        (Finset.mem_coe.mpr (Finset.mem_range.mpr (hSB b₂ h₂))) hne
    have hvol : phaseVol B = ∑ b ∈ SB, phaseVol (p.floorSetIoi J b) :=
      hB_eq ▸ measure_biUnion_finset hdisj fun b _ ↦ p.measurableSet_floorSetIoi J b
    simp only [B, p.volume_floorSetIoi, Finset.sum_const, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hvol
    exact (ENNReal.ofReal_eq_ofReal_iff (p.floorLen_pos j₂).le
      (mul_nonneg (Nat.cast_nonneg _) (p.floorLen_pos J).le)).mp hvol |>.symm
  have hJ : 1 ≤ J := hpJ.1
  have hSB_div : 2 * ((SB.card : ℝ) * p.floorLen (J + 1)) = p.floorLen j₂ / (J : ℝ) := by
    rw [p.floorLen_succ J, hpJ.2.1, Nat.cast_mul, Nat.cast_ofNat, ← mul_div_assoc, hSB_vol]
    have hJ0 : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hJ0]
  let topErr : ℕ → ℝ := fun b ↦ if b + 1 < p.height J then 0 else (1 / 2 : ℝ) * p.floorLen J
  have hLJ : 0 ≤ p.floorLen J := (p.floorLen_pos J).le
  obtain ⟨H1, hH1⟩ : ∃ H1, p.height J = H1 + 1 :=
    Nat.exists_eq_succ_of_ne_zero (p.height_pos J).ne'
  have htopErr_sum : ∑ b ∈ SB, topErr b ≤ (1 / 2 : ℝ) * p.floorLen J := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg (fun b hb ↦ Finset.mem_range.mpr (hSB b hb))
      fun b _ _ ↦ by dsimp only [topErr]; split_ifs <;> positivity).trans_eq ?_
    rw [hH1, Finset.sum_range_succ, Finset.sum_eq_zero fun b hb ↦ by
        have hb' : b < H1 := Finset.mem_range.mp hb
        dsimp only [topErr]; rw [ite_eq_left (by omega)], zero_add]
    dsimp only [topErr]; rw [hH1, ite_eq_right (lt_irrefl (H1 + 1))]
  calc
    |∑ b ∈ SB,
        ((phaseVol ((T^[p.height J + 1]) ⁻¹' A ∩ p.floorSetIoi J b)).toReal -
          ((1 / 2 : ℝ) * (phaseVol (A ∩ p.floorSetIoi J b)).toReal +
            (1 / 2 : ℝ) * (phaseVol ((T^[1]) ⁻¹' A ∩ p.floorSetIoi J b)).toReal))|
        ≤ ∑ b ∈ SB, (topErr b + 2 * p.floorLen (J + 1)) :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun b hb ↦ twoBlock_floor_b_bound p hpJ hAm hSA hEA (hSB b hb))
    _ = (∑ b ∈ SB, topErr b) + 2 * ((SB.card : ℝ) * p.floorLen (J + 1)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ (1 / 2 : ℝ) * p.floorLen J + p.floorLen j₂ / (J : ℝ) := by rw [hSB_div]; linarith

/-- Along any strictly increasing sequence of two-block Katok stages `(j k)`, the Koopman powers
`U ^ (p.height (j k) + 1)` converge weakly on `Lp ℂ 2 phaseVol` to `(1 / 2) • I + (1 / 2) • U`. -/
theorem RankOneParams.tendsto_inner_koopmanOp_twoBlock (p : RankOneParams)
    (j : ℕ → ℕ) (hj_mono : StrictMono j) (hj_two : ∀ k, p.HasTwoBlockKatokStage (j k))
    (f g : Lp ℂ 2 phaseVol) :
    let U := koopmanL2CLM p.equiv p.measurePreserving
    Tendsto (fun k ↦ ⟪(U ^ (p.height (j k) + 1)) f, g⟫_ℂ) atTop
      (𝓝 ((1 / 2 : ℂ) * ⟪f, g⟫_ℂ + (1 / 2 : ℂ) * ⟪U f, g⟫_ℂ)) := by
  intro U
  let Tseq : ℕ → Lp ℂ 2 phaseVol →L[ℂ] Lp ℂ 2 phaseVol :=
    fun k ↦ U ^ (p.height (j k) + 1)
  let T : Lp ℂ 2 phaseVol →L[ℂ] Lp ℂ 2 phaseVol :=
    (1 / 2 : ℂ) • ContinuousLinearMap.id ℂ _ + (1 / 2 : ℂ) • U
  have hlim_eq : ⟪T f, g⟫_ℂ = (1 / 2 : ℂ) * ⟪f, g⟫_ℂ + (1 / 2 : ℂ) * ⟪U f, g⟫_ℂ := by
    simp only [T, add_apply, smul_apply, ContinuousLinearMap.id_apply,
      inner_add_left, inner_smul_left, map_div₀, map_one, map_ofNat]
  rw [← hlim_eq]
  let S : Submodule ℂ (Lp ℂ 2 phaseVol) := Submodule.span ℂ
    {u : Lp ℂ 2 phaseVol | ∃ (j₀ i₀ : ℕ), i₀ < p.height j₀ ∧
      u = indicatorConstLp 2 (p.measurableSet_floorSetIoi j₀ i₀)
        (p.volume_floorSetIoi_ne_top j₀ i₀) (1 : ℂ)}
  refine tendsto_inner_of_dense_bounded Tseq 1 (fun k ↦ ?_) T S
    (Submodule.dense_iff_topologicalClosure_eq_top.mp p.dense_span_floorSetIoi_indicator) ?_ f g
  · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
      rw [one_mul, norm_koopmanL2CLM_pow_apply]
  · intro u hu v hv
    induction hu using Submodule.span_induction with
    | mem _ hmem =>
      rcases hmem with ⟨j₁, i₁, hi₁, rfl⟩
      induction hv using Submodule.span_induction with
      | mem _ hmem₂ =>
        rcases hmem₂ with ⟨j₂, i₂, hi₂, rfl⟩
        let u₀ := indicatorConstLp 2 (p.measurableSet_floorSetIoi j₁ i₁)
          (p.volume_floorSetIoi_ne_top j₁ i₁) (1 : ℂ)
        let v₀ := indicatorConstLp 2 (p.measurableSet_floorSetIoi j₂ i₂)
          (p.volume_floorSetIoi_ne_top j₂ i₂) (1 : ℂ)
        have hT_uv : ⟪T u₀, v₀⟫_ℂ =
            (1 / 2 : ℂ) * ((phaseVol (p.floorSetIoi j₁ i₁ ∩ p.floorSetIoi j₂ i₂)).toReal : ℂ) +
              (1 / 2 : ℂ) * ((phaseVol (((p.equiv : PhaseSpace → PhaseSpace)^[1]) ⁻¹'
                p.floorSetIoi j₁ i₁ ∩ p.floorSetIoi j₂ i₂)).toReal : ℂ) := by
          have h0 := p.inner_koopman_pow_indicator 0 (p.measurableSet_floorSetIoi j₁ i₁)
            (p.volume_floorSetIoi_ne_top j₁ i₁) (p.measurableSet_floorSetIoi j₂ i₂)
            (p.volume_floorSetIoi_ne_top j₂ i₂)
          have h1 := p.inner_koopman_pow_indicator 1 (p.measurableSet_floorSetIoi j₁ i₁)
            (p.volume_floorSetIoi_ne_top j₁ i₁) (p.measurableSet_floorSetIoi j₂ i₂)
            (p.volume_floorSetIoi_ne_top j₂ i₂)
          simp only [pow_zero, one_apply_eq_self, Function.iterate_zero, Set.preimage_id] at h0
          simp only [pow_one] at h1
          simp only [T, add_apply, smul_apply, ContinuousLinearMap.id_apply,
            inner_add_left, inner_smul_left, map_div₀, map_one, map_ofNat]
          rw [h0, h1]
        have herr : ∀ k : ℕ, max j₁ j₂ ≤ k →
            ‖⟪Tseq k u₀, v₀⟫_ℂ - ⟪T u₀, v₀⟫_ℂ‖ ≤
              (1 / 2 : ℝ) * p.floorLen (j k) + p.floorLen j₂ / (j k : ℝ) := by
          intro k hk
          have hjk : max j₁ j₂ ≤ j k := hk.trans (hj_mono.id_le k)
          dsimp only [Tseq]
          rw [p.inner_koopman_pow_indicator (p.height (j k) + 1)
              (p.measurableSet_floorSetIoi j₁ i₁) (p.volume_floorSetIoi_ne_top j₁ i₁)
              (p.measurableSet_floorSetIoi j₂ i₂) (p.volume_floorSetIoi_ne_top j₂ i₂),
            hT_uv]
          exact twoBlock_stage_bound p (hj_two k) ((le_max_left j₁ j₂).trans hjk)
            ((le_max_right j₁ j₂).trans hjk) hi₁ hi₂
        rw [tendsto_iff_norm_sub_tendsto_zero]
        have hrhs : Tendsto (fun k : ℕ ↦
            (1 / 2 : ℝ) * p.floorLen (j k) + p.floorLen j₂ / (j k : ℝ)) atTop (𝓝 0) := by
          simpa using (tendsto_const_nhds.mul (p.tendsto_floorLen.comp hj_mono.tendsto_atTop)).add
            (tendsto_const_nhds.div_atTop
              (tendsto_natCast_atTop_atTop.comp hj_mono.tendsto_atTop))
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs
          (Eventually.of_forall fun _ ↦ norm_nonneg _)
          ((eventually_ge_atTop (max j₁ j₂)).mono herr)
      | zero => simp
      | add x y _ _ ihx ihy => simp only [inner_add_right]; exact ihx.add ihy
      | smul c x _ ihx => simp only [inner_smul_right]; exact tendsto_const_nhds.mul ihx
    | zero => simp
    | add x y _ _ ihx ihy => simp only [map_add, inner_add_left]; exact ihx.add ihy
    | smul c x _ ihx => simp only [map_smul, inner_smul_left]; exact tendsto_const_nhds.mul ihx

/-! ### 3. Explicit Two-Block Katok Counterexample Parameters -/

private def twoBlockCutCount (j : ℕ) : ℕ :=
  if j % 2 = 1 then 2 * j else 2

private lemma twoBlockCutCount_ge_two (j : ℕ) : 2 ≤ twoBlockCutCount j := by
  dsimp only [twoBlockCutCount]
  split_ifs <;> omega

private def twoBlockSpacers (j h : ℕ) (c : Fin (twoBlockCutCount j)) : ℕ :=
  if j % 2 = 1 then (if (c : ℕ) < j then 0 else 1) else h + 1

private lemma twoBlockSpacers_top_pos (j h : ℕ) :
    1 ≤ twoBlockSpacers j h
      ⟨twoBlockCutCount j - 1,
        Nat.sub_lt (lt_of_lt_of_le Nat.zero_lt_two (twoBlockCutCount_ge_two j))
          Nat.zero_lt_one⟩ := by
  let topFin : Fin (twoBlockCutCount j) := ⟨twoBlockCutCount j - 1,
    Nat.sub_lt (lt_of_lt_of_le Nat.zero_lt_two (twoBlockCutCount_ge_two j)) Nat.zero_lt_one⟩
  change 1 ≤ twoBlockSpacers j h topFin
  by_cases hj1 : j % 2 = 1
  · rw [twoBlockSpacers, ite_eq_left hj1]
    have hcut : twoBlockCutCount j = 2 * j := ite_eq_left hj1
    have hval : (topFin : ℕ) = 2 * j - 1 := by simp [topFin, hcut]
    rw [hval, ite_eq_right (by omega)]
  · rw [twoBlockSpacers, ite_eq_right hj1]
    omega

private def twoBlockHeightRec : ℕ → ℕ
  | 0 => 1
  | j + 1 =>
    let h := twoBlockHeightRec j
    let r := twoBlockCutCount j
    r * h + ∑ c : Fin r, twoBlockSpacers j h c

/-- Explicit cutting-and-stacking parameters realizing the two-block Katok spacer formula
at every odd stage `j = 2 * k + 1`, with `s 0 c = 2` at stage `0` and height-doubling spacers at
even stages so the tower union exhausts `(0, ∞)`. -/
def twoBlockKatokParams : RankOneParams :=
  let rfn : ℕ → ℕ := twoBlockCutCount
  let hfn : ℕ → ℕ := twoBlockHeightRec
  let sfn : ∀ j, Fin (rfn j) → ℕ := fun j ↦ twoBlockSpacers j (hfn j)
  { r := rfn
    hr := twoBlockCutCount_ge_two
    s := sfn
    hs_top := fun j ↦ twoBlockSpacers_top_pos j (hfn j)
    htend := by
      have hL_pos : ∀ j : ℕ, 0 < (stageRec rfn sfn j).floorLen := fun j ↦ by
        induction j with
        | zero => exact zero_lt_one
        | succ j ih =>
          change 0 < (stageRec rfn sfn j).floorLen / (rfn j : ℝ)
          have hr_pos : (0 : ℝ) < rfn j := by
            exact_mod_cast lt_of_lt_of_le Nat.zero_lt_two (twoBlockCutCount_ge_two j)
          exact div_pos ih hr_pos
      have htot_mono : Monotone (fun j ↦ (stageRec rfn sfn j).totalLen) := by
        refine monotone_nat_of_le_succ fun j ↦ ?_
        change (stageRec rfn sfn j).totalLen ≤ (stageRec rfn sfn j).totalLen +
          ((∑ c : Fin (rfn j), sfn j c : ℕ) : ℝ) * (stageRec rfn sfn (j + 1)).floorLen
        exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (hL_pos (j + 1)).le)
      have htot_eq : ∀ j : ℕ, (stageRec rfn sfn j).totalLen =
          (hfn j : ℝ) * (stageRec rfn sfn j).floorLen := fun j ↦ by
        induction j with
        | zero =>
          change (1 : ℝ) = (1 : ℕ) * (1 : ℝ)
          norm_num
        | succ j ih =>
          have hr_ne : (rfn j : ℝ) ≠ 0 := by
            exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_two (twoBlockCutCount_ge_two j)).ne'
          change (stageRec rfn sfn j).totalLen +
            ((∑ c : Fin (rfn j), sfn j c : ℕ) : ℝ) *
              ((stageRec rfn sfn j).floorLen / (rfn j : ℝ)) =
            ((rfn j * hfn j + ∑ c : Fin (rfn j), sfn j c : ℕ) : ℝ) *
              ((stageRec rfn sfn j).floorLen / (rfn j : ℝ))
          rw [ih]; push_cast; field_simp [hr_ne]
      have hexp : ∀ k : ℕ, (3 / 2 : ℝ) ^ k ≤ (stageRec rfn sfn (2 * k)).totalLen := fun k ↦ by
        induction k with
        | zero => change (3 / 2 : ℝ) ^ 0 ≤ 1; norm_num
        | succ k ih =>
          let j := 2 * k
          have hj1 : ¬ (j % 2 = 1) := by omega
          have hr2 : rfn j = 2 := ite_eq_right hj1
          have hsum_ge : hfn j ≤ ∑ c : Fin (rfn j), sfn j c := by
            let c1 : Fin (rfn j) := ⟨1, by omega⟩
            have hc1 : hfn j ≤ sfn j c1 := by
              dsimp only [sfn, twoBlockSpacers]; rw [ite_eq_right hj1]; omega
            exact hc1.trans
              (Finset.single_le_sum (fun c _ ↦ Nat.zero_le (sfn j c)) (Finset.mem_univ c1))
          have hstep : (3 / 2 : ℝ) * (stageRec rfn sfn j).totalLen ≤
              (stageRec rfn sfn (j + 1)).totalLen := by
            have hL1 : (stageRec rfn sfn (j + 1)).floorLen =
                (stageRec rfn sfn j).floorLen / 2 := by
              change (stageRec rfn sfn j).floorLen / (rfn j : ℝ) = _
              rw [hr2]; norm_num
            have hmul := mul_le_mul_of_nonneg_right
              (by exact_mod_cast hsum_ge : (hfn j : ℝ) ≤ ((∑ c : Fin (rfn j), sfn j c : ℕ) : ℝ))
              (hL_pos (j + 1)).le
            change (3 / 2 : ℝ) * (stageRec rfn sfn j).totalLen ≤
              (stageRec rfn sfn j).totalLen +
                ((∑ c : Fin (rfn j), sfn j c : ℕ) : ℝ) * (stageRec rfn sfn (j + 1)).floorLen
            rw [hL1] at hmul ⊢
            rw [htot_eq j]
            linarith
          rw [pow_succ']
          exact le_trans (mul_le_mul_of_nonneg_left ih (by norm_num))
            (le_trans hstep (htot_mono (by omega)))
      rw [tendsto_atTop_atTop]
      intro b
      obtain ⟨k, hk⟩ := ((tendsto_pow_atTop_atTop_of_one_lt
        (by norm_num : (1 : ℝ) < 3 / 2)).eventually (eventually_ge_atTop b)).exists
      exact ⟨2 * k, fun j hj ↦ le_trans hk (le_trans (hexp k) (htot_mono hj))⟩ }

/-- `twoBlockKatokParams` satisfies `HasTwoBlockKatokStage` along the strictly increasing sequence
`twoBlockStageIdx k = 2 * k + 1`. -/
theorem twoBlockKatokParams_hasTwoBlockKatokStage :
    let twoBlockStageIdx : ℕ → ℕ := fun k ↦ 2 * k + 1
    StrictMono twoBlockStageIdx ∧
      ∀ k : ℕ, twoBlockKatokParams.HasTwoBlockKatokStage (twoBlockStageIdx k) := by
  refine ⟨fun a b hab ↦ by dsimp only; omega, fun k ↦ ?_⟩
  let j := 2 * k + 1
  have hj1 : j % 2 = 1 := by omega
  have hrj : twoBlockKatokParams.r j = 2 * j := by
    change twoBlockCutCount j = 2 * j
    rw [twoBlockCutCount, ite_eq_left hj1]
  refine ⟨by dsimp only [j]; omega, hrj, fun c ↦ ?_⟩
  change twoBlockSpacers j (twoBlockHeightRec j) c = if (c : ℕ) < j then 0 else 1
  unfold twoBlockSpacers
  rw [ite_eq_left hj1]

/-- Along `twoBlockStageIdx k = 2 * k + 1`, the Koopman powers of `twoBlockKatokParams` converge
weakly on `f₀ = 1_{E₀}` to `(1 / 2) ⟪f₀, f₀⟫ + (1 / 2) ⟪U f₀, f₀⟫`, which differs from
`⟪U^2 f₀, f₀⟫`. -/
theorem twoBlockKatokParams_not_poly :
    let p := twoBlockKatokParams
    let U := koopmanL2CLM p.equiv p.measurePreserving
    let f₀ := indicatorConstLp 2 (p.measurableSet_floorSetIoi 0 0)
      (p.volume_floorSetIoi_ne_top 0 0) (1 : ℂ)
    let twoBlockStageIdx : ℕ → ℕ := fun k ↦ 2 * k + 1
    Tendsto (fun k ↦ ⟪(U ^ (p.height (twoBlockStageIdx k) + 1)) f₀, f₀⟫_ℂ) atTop
        (𝓝 ((1 / 2 : ℂ) * ⟪f₀, f₀⟫_ℂ + (1 / 2 : ℂ) * ⟪U f₀, f₀⟫_ℂ)) ∧
      (1 / 2 : ℂ) * ⟪f₀, f₀⟫_ℂ + (1 / 2 : ℂ) * ⟪U f₀, f₀⟫_ℂ ≠ ⟪(U ^ 2) f₀, f₀⟫_ℂ := by
  refine ⟨?_, ?_⟩
  · exact twoBlockKatokParams.tendsto_inner_koopmanOp_twoBlock (fun k ↦ 2 * k + 1)
      twoBlockKatokParams_hasTwoBlockKatokStage.1
      twoBlockKatokParams_hasTwoBlockKatokStage.2 _ _
  · exact twoBlockKatokParams.katok_twoBlock_not_poly fun _ ↦ le_rfl

end Papers.arxiv_2410_11787
