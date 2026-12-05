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

public import Papers.arxiv_2410_11787.CubicSidonOverlap
public import Papers.arxiv_2410_11787.CubicSidonRankOne
public import Papers.arxiv_2410_11787.RankOne
public import Papers.arxiv_2410_11787.RankOneDynamics

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Fourth-Power Correlation Summability for the Cubic $B_3$ Sidon Rank-One Automorphism

Proves the geometric stage-block fourth-power correlation estimate
`cubicSidon_stage_block_sum_le`, deduces fourth-power summability `cubicSidon_summable_fourth`
for any finite union of stage floors of `cubicSidonParams.equiv`, and establishes explicit
quantitative tail bounds `cubicSidon_fourth_floorZero_tail_le` and
`cubicSidon_fourth_floorZero_two_tail_le` for the stage-`j₀` base floor under standard
Lean axioms.

## Main declarations

- `Papers.«arxiv-2410.11787».cubicSidon_stage_block_sum_le`: geometric stage-`j` block bound
  $\sum_{n \in [h_j, h_{j+1})} \mathrm{phaseVol}(\mathbf{T}^n F \cap F)^4 \le C^4 (1/4)^j$
  for any finite union $F$ of stage-`j₀` floors with $j \ge j_0$.
- `Papers.«arxiv-2410.11787».cubicSidon_summable_fourth`: summability of
  $n \mapsto \mathrm{phaseVol}(\mathbf{T}^n F \cap F)^4$ over `ℕ`.
- `Papers.«arxiv-2410.11787».cubicSidon_fourth_floorZero_tail_le`,
  `Papers.«arxiv-2410.11787».cubicSidon_fourth_floorZero_two_tail_le`: explicit tail bounds
  for the base floor $F_0 = \mathrm{floorSetIoi}\ j_0\ 0$ and its specialization at $j_0 = 2$.

## Source correspondence

Formalizes the $\ell^4$ correlation summability and explicit tail estimates for the Sidon
rank-one mixing transformation in Section 4 (`main.tex` lines 204–210, citing Ryzhikov,
*Mat. Sb.* 215:7 (2024)) of `arXiv:2410.11787`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2410_11787

/-! ### 1. Stage-Block Fourth-Power Overlap Estimates -/

section CubicSidonFourthBounds

private lemma cubicSidon_colStart_gap_succ {j c c' : ℕ}
    (hcc' : c < c') (hc' : c' ≤ cubicSidonParams.r (j + 1)) :
    cubicSidonParams.colStart (j + 1) c + 3 * cubicSidonParams.height (j + 1) ≤
      cubicSidonParams.colStart (j + 1) c' := by
  have hc : c < cubicSidonParams.r (j + 1) := lt_of_lt_of_le hcc' hc'
  have hs_ge := cubicSidonParams_spacer_ge (j + 1) c hc
  have hstep : cubicSidonParams.colStart (j + 1) (c + 1) =
      cubicSidonParams.colStart (j + 1) c + cubicSidonParams.height (j + 1) +
        cubicSidonParams.s (j + 1) ⟨c, hc⟩ := by
    rw [cubicSidonParams.colStart_succ (j + 1) c, dite_eq_left hc]
  have hmono : cubicSidonParams.colStart (j + 1) (c + 1) ≤
      cubicSidonParams.colStart (j + 1) c' :=
    (colStartNat_mono_of_pos (cubicSidonParams.height_pos (j + 1))
      (cubicSidonParams.r (j + 1)) (cubicSidonParams.s (j + 1))).monotone
      (Nat.succ_le_of_lt hcc')
  omega

private lemma cubicSidon_floor_biUnion_refine {j₀ j : ℕ} (hj : j₀ ≤ j) (S : Finset ℕ)
    (hS : ∀ i ∈ S, i < cubicSidonParams.height j₀) :
    ∃ Sj : Finset ℕ, (∀ a ∈ Sj, a < cubicSidonParams.height j) ∧
      (⋃ i ∈ S, cubicSidonParams.floorSetIoi j₀ i) =
        ⋃ a ∈ Sj, cubicSidonParams.floorSetIoi j a := by
  classical
  choose T hT_lt hT_eq using fun (i : ℕ) (hi : i ∈ S) ↦
    cubicSidonParams.floorSetIoi_sub_floorSetIoi j₀ hj (hS i hi)
  refine ⟨S.attach.biUnion fun i ↦ T i.1 i.2, fun a ha ↦ ?_, ?_⟩
  · rw [Finset.mem_biUnion] at ha
    obtain ⟨i, _, hai⟩ := ha
    exact hT_lt i.1 i.2 a hai
  · ext x
    simp only [Set.mem_iUnion, Finset.mem_biUnion, Finset.mem_attach, true_and,
      Subtype.exists, exists_prop]
    constructor
    · rintro ⟨i, hi, hxi⟩
      rw [hT_eq i hi, Set.mem_iUnion₂] at hxi
      obtain ⟨a, hai, hxa⟩ := hxi
      exact ⟨a, ⟨i, hi, hai⟩, hxa⟩
    · rintro ⟨a, ⟨i, hi, hai⟩, hxa⟩
      exact ⟨i, hi, (hT_eq i hi) ▸ Set.mem_iUnion₂.mpr ⟨a, hai, hxa⟩⟩

private lemma cubicSidon_floor_biUnion_card_mul {j : ℕ} (Sj : Finset ℕ)
    (hSj : ∀ a ∈ Sj, a < cubicSidonParams.height j) :
    (Sj.card : ℝ) * cubicSidonParams.floorLen j =
      (phaseVol (⋃ a ∈ Sj, cubicSidonParams.floorSetIoi j a)).toReal := by
  let p := cubicSidonParams
  have hdisj : (Sj : Set ℕ).PairwiseDisjoint (p.floorSetIoi j) := fun a ha b hb hne ↦
    p.pairwiseDisjoint_floorSetIoi j
      (Finset.mem_coe.mpr (Finset.mem_range.mpr (hSj a ha)))
      (Finset.mem_coe.mpr (Finset.mem_range.mpr (hSj b hb))) hne
  have hv := measure_biUnion_finset (μ := phaseVol) hdisj
    fun a _ ↦ p.measurableSet_floorSetIoi j a
  simp only [p.volume_floorSetIoi, Finset.sum_const, nsmul_eq_mul] at hv
  have htr := congrArg ENNReal.toReal hv
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (p.floorLen_pos j).le] at htr
  exact htr.symm

private lemma cubicSidon_block_term_le {j : ℕ} (Sj : Finset ℕ)
    (hSj : ∀ a ∈ Sj, a < cubicSidonParams.height j) {n : ℕ}
    (hn : n ∈ Finset.Ico (cubicSidonParams.height j) (cubicSidonParams.height (j + 1))) :
    let F : Set PhaseSpace := ⋃ a ∈ Sj, cubicSidonParams.floorSetIoi j a
    (phaseVol (((cubicSidonParams.equiv : PhaseSpace → PhaseSpace)^[n]) '' F ∩ F)).toReal ≤
      (phaseVol F).toReal / (cubicSidonParams.r j : ℝ) := by
  intro F
  let p := cubicSidonParams
  rw [Finset.mem_Ico] at hn
  have hr_pos : (0 : ℝ) < p.r j := by
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_two (p.hr j)
  have hcardSj : (Sj.card : ℝ) * p.floorLen j = (phaseVol F).toReal :=
    cubicSidon_floor_biUnion_card_mul Sj hSj
  by_cases hemp : (((p.equiv : PhaseSpace → PhaseSpace)^[n]) '' F ∩ F).Nonempty
  · obtain ⟨x₀, ⟨y₀, hy₀F, hy₀x₀⟩, hx₀F⟩ := hemp
    rw [Set.mem_iUnion₂] at hy₀F hx₀F
    obtain ⟨a₀, ha₀, hy₀a₀⟩ := hy₀F
    obtain ⟨b₀, hb₀, hx₀b₀⟩ := hx₀F
    obtain ⟨c₁₀, hc₁₀, hy₀a₀'⟩ := by
      rw [p.floorSetIoi_eq_biUnion_cols j (hSj a₀ ha₀), Set.mem_iUnion₂] at hy₀a₀
      exact hy₀a₀
    obtain ⟨c₂₀, hc₂₀, hx₀b₀'⟩ := by
      rw [p.floorSetIoi_eq_biUnion_cols j (hSj b₀ hb₀), Set.mem_iUnion₂] at hx₀b₀
      exact hx₀b₀
    rw [Finset.mem_range] at hc₁₀ hc₂₀
    obtain ⟨hc12₀, heq₀⟩ := cubicSidon_image_floor_step j n (hSj a₀ ha₀) (hSj b₀ hb₀)
      hn.1 hn.2 hc₁₀ hc₂₀ hy₀a₀' (hy₀x₀.symm ▸ hx₀b₀')
    have hsub_col : ((p.equiv : PhaseSpace → PhaseSpace)^[n]) '' F ∩ F ⊆
        ⋃ a' ∈ Sj, ⋃ c₄' ∈ Finset.range (p.r (j + 1)),
          p.floorSetIoi (j + 2) (p.colStart (j + 1) c₄' + (p.colStart j c₁₀ + a' + n)) := by
      intro x ⟨⟨y, hyF, hyx⟩, hxF⟩
      rw [Set.mem_iUnion₂] at hyF hxF
      obtain ⟨a', ha', hya'⟩ := hyF
      obtain ⟨b', hb', hxb'⟩ := hxF
      obtain ⟨c₁', hc₁', hya''⟩ := by
        rw [p.floorSetIoi_eq_biUnion_cols j (hSj a' ha'), Set.mem_iUnion₂] at hya'
        exact hya'
      obtain ⟨c₂', hc₂', hxb''⟩ := by
        rw [p.floorSetIoi_eq_biUnion_cols j (hSj b' hb'), Set.mem_iUnion₂] at hxb'
        exact hxb'
      rw [Finset.mem_range] at hc₁' hc₂'
      obtain ⟨hc12', heq'⟩ := cubicSidon_image_floor_step j n (hSj a' ha') (hSj b' hb')
        hn.1 hn.2 hc₁' hc₂' hya'' (hyx.symm ▸ hxb'')
      obtain ⟨_, hc1_eq⟩ := cubicSidon_colPair_unique j n hc12' hc₂' hc12₀ hc₂₀
        (hSj b' hb') (hSj a' ha') (hSj b₀ hb₀) (hSj a₀ ha₀) heq' heq₀
      rw [hc1_eq] at hya'' hc₁'
      have h1 : p.colStart j c₁₀ + a' < p.height (j + 1) :=
        Nat.lt_of_succ_lt (p.colStart_add_lt_top j ⟨c₁₀, hc₁'⟩ (hSj a' ha'))
      rw [p.floorSetIoi_eq_biUnion_cols (j + 1) h1, Set.mem_iUnion₂] at hya''
      obtain ⟨c₄', hc₄', hya'''⟩ := hya''
      rw [Finset.mem_range] at hc₄'
      have hlt1 : p.colStart (j + 1) c₄' + (p.colStart j c₁₀ + a') + n < p.height (j + 2) := by
        have hgap : p.colStart (j + 1) c₄' + 3 * p.height (j + 1) ≤
            p.colStart (j + 1) (p.r (j + 1)) := cubicSidon_colStart_gap_succ hc₄' le_rfl
        have htop : p.colStart (j + 1) (p.r (j + 1)) = p.height (j + 2) := p.colStart_top (j + 1)
        have hn_hi : n < p.height (j + 1) := hn.2
        omega
      rw [Set.mem_iUnion₂]
      refine ⟨a', ha', Set.mem_iUnion₂.mpr ⟨c₄', Finset.mem_range.mpr hc₄', ?_⟩⟩
      rw [← hyx, ← add_assoc]
      exact (p.image_iterate_floorSetIoi (j + 2)
        (i := p.colStart (j + 1) c₄' + (p.colStart j c₁₀ + a')) (k := n) hlt1) ▸
        ⟨y, hya''', rfl⟩
    have hmeas_le : phaseVol (((p.equiv : PhaseSpace → PhaseSpace)^[n]) '' F ∩ F) ≤
        ∑ _a' ∈ Sj, ∑ _c₄' ∈ Finset.range (p.r (j + 1)), ENNReal.ofReal (p.floorLen (j + 2)) :=
      (measure_mono hsub_col).trans ((measure_biUnion_finset_le Sj _).trans
        (Finset.sum_le_sum fun _ _ ↦ (measure_biUnion_finset_le _ _).trans
          (Finset.sum_le_sum fun _ _ ↦ le_of_eq (p.volume_floorSetIoi (j + 2) _))))
    have hfin_rhs :
        ∑ _a' ∈ Sj, ∑ _c₄' ∈ Finset.range (p.r (j + 1)), ENNReal.ofReal (p.floorLen (j + 2)) ≠
          ⊤ := by
      simp [ENNReal.mul_eq_top]
    have htr := ENNReal.toReal_mono hfin_rhs hmeas_le
    have hrhs_eq :
        (∑ _a' ∈ Sj, ∑ _c₄' ∈ Finset.range (p.r (j + 1)),
          ENNReal.ofReal (p.floorLen (j + 2))).toReal = (phaseVol F).toReal / (p.r j : ℝ) := by
      have hr1_ne : (p.r (j + 1) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (lt_of_lt_of_le Nat.zero_lt_two (p.hr (j + 1))).ne'
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ENNReal.toReal_mul,
        ENNReal.toReal_natCast]
      rw [ENNReal.toReal_ofReal (p.floorLen_pos (j + 2)).le,
        p.floorLen_succ (j + 1), p.floorLen_succ j, mul_div_cancel₀ _ hr1_ne, ← hcardSj]
      ring
    rwa [hrhs_eq] at htr
  · rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, measure_empty, ENNReal.toReal_zero]
    exact div_nonneg ENNReal.toReal_nonneg hr_pos.le

/-- Stage-`j` block fourth-power overlap bound for `cubicSidonParams.equiv`: for any finite union
`F` of stage-`j₀` floors and any `j ≥ j₀`, the sum of fourth powers of overlaps over
`n ∈ [height j, height (j + 1))` is at most `(phaseVol F).toReal ^ 4 * (1 / 4) ^ j`. -/
theorem cubicSidon_stage_block_sum_le (j₀ : ℕ) (S : Finset ℕ)
    (hS : ∀ i ∈ S, i < cubicSidonParams.height j₀) (j : ℕ) (hj : j₀ ≤ j) :
    ∑ n ∈ Finset.Ico (cubicSidonParams.height j) (cubicSidonParams.height (j + 1)),
      (phaseVol (((cubicSidonParams.equiv : PhaseSpace → PhaseSpace)^[n]) ''
        (⋃ i ∈ S, cubicSidonParams.floorSetIoi j₀ i) ∩
        (⋃ i ∈ S, cubicSidonParams.floorSetIoi j₀ i))).toReal ^ 4 ≤
      (phaseVol (⋃ i ∈ S, cubicSidonParams.floorSetIoi j₀ i)).toReal ^ 4 * (1 / 4 : ℝ) ^ j := by
  let p := cubicSidonParams
  let F : Set PhaseSpace := ⋃ i ∈ S, p.floorSetIoi j₀ i
  let C : ℝ := (phaseVol F).toReal
  have hC_nonneg : 0 ≤ C := ENNReal.toReal_nonneg
  obtain ⟨Sj, hSj, hFj⟩ := cubicSidon_floor_biUnion_refine hj S hS
  let active : Finset ℕ := (Finset.range (p.r j) ×ˢ Finset.range (p.r j)).biUnion
    fun q ↦ Finset.Icc (p.colStart j q.2 - p.colStart j q.1 - p.height j)
      (p.colStart j q.2 - p.colStart j q.1 + p.height j)
  have hactive_card : active.card ≤ p.r j ^ 2 * (2 * p.height j + 1) := by
    refine Finset.card_biUnion_le.trans ?_
    have hterm : ∀ q ∈ Finset.range (p.r j) ×ˢ Finset.range (p.r j),
        (Finset.Icc (p.colStart j q.2 - p.colStart j q.1 - p.height j)
          (p.colStart j q.2 - p.colStart j q.1 + p.height j)).card ≤ 2 * p.height j + 1 := by
      intro q _
      rw [Nat.card_Icc]
      omega
    refine (Finset.sum_le_sum hterm).trans ?_
    simp only [Finset.sum_const, Finset.card_product, Finset.card_range, smul_eq_mul]
    ring_nf
    exact le_rfl
  have hterm_zero : ∀ n ∈ Finset.Ico (p.height j) (p.height (j + 1)), n ∉ active →
      (phaseVol (((p.equiv : PhaseSpace → PhaseSpace)^[n]) '' F ∩ F)).toReal ^ 4 = 0 := by
    intro n hn hn_not
    rw [Finset.mem_Ico] at hn
    have hemp : ((p.equiv : PhaseSpace → PhaseSpace)^[n]) '' F ∩ F = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro x ⟨⟨y, hyF, hyx⟩, hxF⟩
      rw [show F = ⋃ a ∈ Sj, p.floorSetIoi j a from hFj, Set.mem_iUnion₂] at hyF hxF
      obtain ⟨a, ha, hya⟩ := hyF
      obtain ⟨b, hb, hxb⟩ := hxF
      rw [← hyx] at hxb
      obtain ⟨c₁, c₂, hc12, hc₂, hlo, hhi⟩ :=
        (cubicSidon_floor_overlap_le j b a n (hSj b hb) (hSj a ha) hn.1 hn.2).2 ⟨y, hxb, hya⟩
      change cubicSidonParams.colStart j c₂ - cubicSidonParams.colStart j c₁ ≤
        n + cubicSidonParams.height j at hlo
      change n ≤ cubicSidonParams.colStart j c₂ - cubicSidonParams.colStart j c₁ +
        cubicSidonParams.height j at hhi
      apply hn_not
      rw [Finset.mem_biUnion]
      refine ⟨(c₁, c₂), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (lt_trans hc12 hc₂),
        Finset.mem_range.mpr hc₂⟩, ?_⟩
      rw [Finset.mem_Icc]
      dsimp only [p]
      omega
    rw [hemp, measure_empty, ENNReal.toReal_zero]
    norm_num
  have hterm_le : ∀ n ∈ Finset.Ico (p.height j) (p.height (j + 1)),
      (phaseVol (((p.equiv : PhaseSpace → PhaseSpace)^[n]) '' F ∩ F)).toReal ≤
        C / (p.r j : ℝ) := by
    intro n hn
    have hle := cubicSidon_block_term_le Sj hSj hn
    dsimp only at hle
    rwa [← hFj] at hle
  let block := Finset.Ico (p.height j) (p.height (j + 1))
  have hsplit_sum :
      (∑ n ∈ block, (phaseVol (((p.equiv : PhaseSpace → PhaseSpace)^[n]) '' F ∩ F)).toReal ^ 4) =
      (∑ n ∈ block.filter (· ∈ active),
        (phaseVol (((p.equiv : PhaseSpace → PhaseSpace)^[n]) '' F ∩ F)).toReal ^ 4) +
      (∑ n ∈ block.filter (· ∉ active),
        (phaseVol (((p.equiv : PhaseSpace → PhaseSpace)^[n]) '' F ∩ F)).toReal ^ 4) :=
    (Finset.sum_filter_add_sum_filter_not block (· ∈ active) _).symm
  have hzero_part :
      (∑ n ∈ block.filter (· ∉ active),
        (phaseVol (((p.equiv : PhaseSpace → PhaseSpace)^[n]) '' F ∩ F)).toReal ^ 4) = 0 := by
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    rw [Finset.mem_filter] at hn
    exact hterm_zero n hn.1 hn.2
  have hcard_filt : (block.filter (· ∈ active)).card ≤ p.r j ^ 2 * (2 * p.height j + 1) :=
    (Finset.card_le_card fun _ hn ↦ (Finset.mem_filter.mp hn).2).trans hactive_card
  have hact_part :
      (∑ n ∈ block.filter (· ∈ active),
        (phaseVol (((p.equiv : PhaseSpace → PhaseSpace)^[n]) '' F ∩ F)).toReal ^ 4) ≤
      ((p.r j ^ 2 * (2 * p.height j + 1) : ℕ) : ℝ) * (C / (p.r j : ℝ)) ^ 4 := by
    calc
      (∑ n ∈ block.filter (· ∈ active),
          (phaseVol (((p.equiv : PhaseSpace → PhaseSpace)^[n]) '' F ∩ F)).toReal ^ 4)
          ≤ ∑ _n ∈ block.filter (· ∈ active), (C / (p.r j : ℝ)) ^ 4 := by
        refine Finset.sum_le_sum fun n hn ↦ ?_
        rw [Finset.mem_filter] at hn
        exact pow_le_pow_left₀ ENNReal.toReal_nonneg (hterm_le n hn.1) 4
      _ = ((block.filter (· ∈ active)).card : ℝ) * (C / (p.r j : ℝ)) ^ 4 := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((p.r j ^ 2 * (2 * p.height j + 1) : ℕ) : ℝ) * (C / (p.r j : ℝ)) ^ 4 := by
        refine mul_le_mul_of_nonneg_right ?_
          (pow_nonneg (div_nonneg hC_nonneg (Nat.cast_nonneg _)) 4)
        exact_mod_cast hcard_filt
  have hgeom_bound :
      ((p.r j ^ 2 * (2 * p.height j + 1) : ℕ) : ℝ) * (C / (p.r j : ℝ)) ^ 4 ≤
        C ^ 4 * (1 / 4 : ℝ) ^ j := by
    have hr_eq : (p.r j : ℝ) = (8 : ℝ) * (2 : ℝ) ^ j * (p.height j : ℝ) := by
      exact_mod_cast cubicSidonParams_r_eq j
    have hr_ne : (p.r j : ℝ) ≠ 0 := by
      exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_two (p.hr j)).ne'
    have hh_pos : (1 : ℝ) ≤ (p.height j : ℝ) := by exact_mod_cast p.height_pos j
    have hp_pos : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    have hsimp : ((p.r j ^ 2 * (2 * p.height j + 1) : ℕ) : ℝ) * (C / (p.r j : ℝ)) ^ 4 =
        C ^ 4 * ((2 * (p.height j : ℝ) + 1) / (p.r j : ℝ) ^ 2) := by
      push_cast
      field_simp [hr_ne]
    rw [hsimp]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hC_nonneg 4)
    have hnum : (2 * (p.height j : ℝ) + 1) * (4 : ℝ) ^ j ≤ (3 * (p.height j : ℝ)) * (4 : ℝ) ^ j :=
      mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (by norm_num) j)
    have hden : (4 : ℝ) ^ j * (3 * (p.height j : ℝ)) ≤ (p.r j : ℝ) ^ 2 := by
      rw [hr_eq]
      have h4j : (4 : ℝ) ^ j = ((2 : ℝ) ^ j) ^ 2 := by
        rw [← pow_mul, mul_comm j 2, pow_mul]
        norm_num
      rw [h4j]
      nlinarith
    rw [div_le_iff₀ (pow_pos (by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_two (p.hr j)) 2)]
    have h14 : ((1 / 4 : ℝ) ^ j) * (p.r j : ℝ) ^ 2 = (p.r j : ℝ) ^ 2 / (4 : ℝ) ^ j := by
      rw [one_div, inv_pow, div_eq_mul_inv, mul_comm]
    rw [h14, le_div_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 4) j)]
    linarith
  rw [hsplit_sum, hzero_part, add_zero]
  exact hact_part.trans hgeom_bound

end CubicSidonFourthBounds

/-! ### 2. Fourth-Power Summability and Stage-Zero Floor Tail Bounds -/

section CubicSidonSummableAndTail

private lemma cubicSidon_blocks_pairwiseDisjoint (j₀ M : ℕ) :
    (Finset.Ico j₀ M : Set ℕ).PairwiseDisjoint
      (fun j ↦ Finset.Ico (cubicSidonParams.height j) (cubicSidonParams.height (j + 1))) := by
  intro j₁ _ j₂ _ hne
  change Disjoint (Finset.Ico (cubicSidonParams.height j₁) (cubicSidonParams.height (j₁ + 1)))
    (Finset.Ico (cubicSidonParams.height j₂) (cubicSidonParams.height (j₂ + 1)))
  rw [Finset.disjoint_left]
  intro n hn₁ hn₂
  rw [Finset.mem_Ico] at hn₁ hn₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle := cubicSidonParams_height_strictMono.monotone (by omega : j₁ + 1 ≤ j₂)
    omega
  · have hle := cubicSidonParams_height_strictMono.monotone (by omega : j₂ + 1 ≤ j₁)
    omega

/-- Fourth-power correlation summability
$\sum_{n=0}^\infty \mathrm{phaseVol}(\mathbf{T}^n F \cap F)^4 < \infty$ for any finite union
`F` of stage-`j₀` floors of the cubic $B_3$ Sidon rank-one transformation. -/
theorem cubicSidon_summable_fourth (j₀ : ℕ) (S : Finset ℕ)
    (hS : ∀ i ∈ S, i < cubicSidonParams.height j₀) :
    Summable (fun n : ℕ ↦
      (phaseVol (((cubicSidonParams.equiv : PhaseSpace → PhaseSpace)^[n]) ''
        (⋃ i ∈ S, cubicSidonParams.floorSetIoi j₀ i) ∩
        (⋃ i ∈ S, cubicSidonParams.floorSetIoi j₀ i))).toReal ^ 4) := by
  let p := cubicSidonParams
  let F : Set PhaseSpace := ⋃ i ∈ S, p.floorSetIoi j₀ i
  let C : ℝ := (phaseVol F).toReal
  let f4 : ℕ → ℝ := fun n ↦
    (phaseVol (((p.equiv : PhaseSpace → PhaseSpace)^[n]) '' F ∩ F)).toReal ^ 4
  have hf4_nonneg : ∀ n, 0 ≤ f4 n := fun _ ↦ pow_nonneg ENNReal.toReal_nonneg 4
  let B₀ : ℝ := ∑ n ∈ Finset.range (p.height j₀), f4 n
  have hgeom_sum : Summable (fun j : ℕ ↦ C ^ 4 * (1 / 4 : ℝ) ^ j) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  refine summable_of_sum_range_le hf4_nonneg
    (c := B₀ + ∑' j : ℕ, C ^ 4 * (1 / 4 : ℝ) ^ j) fun N ↦ ?_
  have hmono : StrictMono p.height := cubicSidonParams_height_strictMono
  have hN_le : N ≤ p.height (j₀ + N) := by
    have h1 : j₀ + N ≤ p.height (j₀ + N) := hmono.id_le (j₀ + N)
    omega
  let B_fin : Finset ℕ := (Finset.Ico j₀ (j₀ + N)).biUnion
    fun j ↦ Finset.Ico (p.height j) (p.height (j + 1))
  have hrange_sub : Finset.range N ⊆ Finset.range (p.height j₀) ∪ B_fin := by
    intro n hn
    rw [Finset.mem_range] at hn
    rcases lt_or_ge n (p.height j₀) with hlt | hge
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr hlt)
    · apply Finset.mem_union_right
      rw [Finset.mem_biUnion]
      have hn1 : 1 ≤ n := le_trans (p.height_pos j₀) hge
      obtain ⟨j, hj_lo, hj_hi⟩ := cubicSidonParams_stage_for_shift hn1
      have hj_ge : j₀ ≤ j := by
        by_contra hltj
        have hle := hmono.monotone (by omega : j + 1 ≤ j₀)
        dsimp only [p] at hge hle
        omega
      have hj_lt : j < j₀ + N := by
        by_contra hgej
        have hle := hmono.monotone (by omega : j₀ + N ≤ j)
        dsimp only [p] at hN_le hle
        omega
      exact ⟨j, Finset.mem_Ico.mpr ⟨hj_ge, hj_lt⟩, Finset.mem_Ico.mpr ⟨hj_lo, hj_hi⟩⟩
  let U_fin : Finset ℕ := Finset.range (p.height j₀) ∪ B_fin
  calc
    (∑ n ∈ Finset.range N, f4 n)
        ≤ ∑ n ∈ U_fin, f4 n :=
      Finset.sum_le_sum_of_subset_of_nonneg hrange_sub fun _ _ _ ↦ hf4_nonneg _
    _ ≤ (∑ n ∈ U_fin, f4 n) + ∑ n ∈ Finset.range (p.height j₀) ∩ B_fin, f4 n :=
      le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ hf4_nonneg _)
    _ = (∑ n ∈ Finset.range (p.height j₀), f4 n) + ∑ n ∈ B_fin, f4 n :=
      Finset.sum_union_inter
    _ = B₀ + ∑ j ∈ Finset.Ico j₀ (j₀ + N),
          ∑ n ∈ Finset.Ico (p.height j) (p.height (j + 1)), f4 n := by
      rw [Finset.sum_biUnion (cubicSidon_blocks_pairwiseDisjoint j₀ (j₀ + N))]
    _ ≤ B₀ + ∑ j ∈ Finset.Ico j₀ (j₀ + N), C ^ 4 * (1 / 4 : ℝ) ^ j := by
      gcongr with j hj
      exact cubicSidon_stage_block_sum_le j₀ S hS j (Finset.mem_Ico.mp hj).1
    _ ≤ B₀ + ∑' j : ℕ, C ^ 4 * (1 / 4 : ℝ) ^ j := by
      gcongr
      exact hgeom_sum.sum_le_tsum _ fun j _ ↦
        mul_nonneg (pow_nonneg ENNReal.toReal_nonneg 4) (pow_nonneg (by norm_num) j)

/-- Explicit tail bound on the fourth-power return overlaps of the base floor `floorSetIoi j₀ 0`
for `cubicSidonParams.equiv` across all positive iterates `n + 1`. -/
theorem cubicSidon_fourth_floorZero_tail_le (j₀ : ℕ) :
    ∑' n : ℕ, (phaseVol (((cubicSidonParams.equiv : PhaseSpace → PhaseSpace)^[n + 1]) ''
        cubicSidonParams.floorSetIoi j₀ 0 ∩
        cubicSidonParams.floorSetIoi j₀ 0)).toReal ^ 4 ≤
      (4 / 3 : ℝ) * (1 / 4 : ℝ) ^ j₀ * (cubicSidonParams.floorLen j₀) ^ 4 := by
  let p := cubicSidonParams
  let F : Set PhaseSpace := p.floorSetIoi j₀ 0
  let f4 : ℕ → ℝ := fun m ↦
    (phaseVol (((p.equiv : PhaseSpace → PhaseSpace)^[m]) '' F ∩ F)).toReal ^ 4
  have hS : ∀ i ∈ ({0} : Finset ℕ), i < p.height j₀ := fun i hi ↦ by
    rw [Finset.mem_singleton.mp hi]
    exact p.height_pos j₀
  have hF_bi : F = ⋃ i ∈ ({0} : Finset ℕ), p.floorSetIoi j₀ i := by simp [F]
  have hf4_sum : Summable f4 := by
    simpa only [f4, hF_bi] using cubicSidon_summable_fourth j₀ {0} hS
  have hvolF : (phaseVol F).toReal = p.floorLen j₀ := by
    dsimp only [F]
    rw [p.volume_floorSetIoi, ENNReal.toReal_ofReal (p.floorLen_pos j₀).le]
  have hf4_nonneg : ∀ m, 0 ≤ f4 m := fun _ ↦ pow_nonneg ENNReal.toReal_nonneg 4
  have hf4_zero : ∀ m : ℕ, 1 ≤ m → m < p.height j₀ → f4 m = 0 := by
    intro m hm1 hm_lt
    have himg : ((p.equiv : PhaseSpace → PhaseSpace)^[m]) '' F = p.floorSetIoi j₀ m := by
      simpa [F] using p.image_iterate_floorSetIoi j₀ (i := 0) (k := m) (by omega)
    have hdisj := p.pairwiseDisjoint_floorSetIoi j₀
      (Finset.mem_coe.mpr (Finset.mem_range.mpr hm_lt))
      (Finset.mem_coe.mpr (Finset.mem_range.mpr (p.height_pos j₀))) (by omega : m ≠ 0)
    have hemp : ((p.equiv : PhaseSpace → PhaseSpace)^[m]) '' F ∩ F = ∅ := by
      rw [himg]
      exact Set.disjoint_iff_inter_eq_empty.mp hdisj
    simp [f4, hemp]
  refine Real.tsum_le_of_sum_range_le (fun _ ↦ hf4_nonneg _) fun N ↦ ?_
  let blocks : Finset ℕ := (Finset.Ico j₀ (j₀ + N + 1)).biUnion
    fun j ↦ Finset.Ico (p.height j) (p.height (j + 1))
  have hsub : Finset.Ico 1 (N + 1) ⊆ Finset.Ico 1 (p.height j₀) ∪ blocks := by
    intro m hm
    rw [Finset.mem_Ico] at hm
    rcases lt_or_ge m (p.height j₀) with hlt | hge
    · exact Finset.mem_union_left _ (Finset.mem_Ico.mpr ⟨hm.1, hlt⟩)
    · refine Finset.mem_union_right _ ?_
      rw [Finset.mem_biUnion]
      obtain ⟨j, hj_lo, hj_hi⟩ := cubicSidonParams_stage_for_shift hm.1
      have hj_ge : j₀ ≤ j := by
        by_contra hltj
        have hle := cubicSidonParams_height_strictMono.monotone (by omega : j + 1 ≤ j₀)
        change cubicSidonParams.height j₀ ≤ m at hge
        omega
      have hN_le : N + 1 ≤ cubicSidonParams.height (j₀ + N + 1) := by
        have h1 : j₀ + N + 1 ≤ cubicSidonParams.height (j₀ + N + 1) :=
          cubicSidonParams_height_strictMono.id_le (j₀ + N + 1)
        omega
      have hj_lt : j < j₀ + N + 1 := by
        by_contra hgej
        have hle := cubicSidonParams_height_strictMono.monotone (by omega : j₀ + N + 1 ≤ j)
        change cubicSidonParams.height j ≤ m at hj_lo
        omega
      exact ⟨j, Finset.mem_Ico.mpr ⟨hj_ge, hj_lt⟩, Finset.mem_Ico.mpr ⟨hj_lo, hj_hi⟩⟩
  have hzero_early : ∑ m ∈ Finset.Ico 1 (p.height j₀), f4 m = 0 := by
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    rw [Finset.mem_Ico] at hm
    exact hf4_zero m hm.1 hm.2
  have hpow : (fun t : ℕ ↦ (p.floorLen j₀) ^ 4 * (1 / 4 : ℝ) ^ (j₀ + t)) =
      fun t : ℕ ↦ ((p.floorLen j₀) ^ 4 * (1 / 4 : ℝ) ^ j₀) * (1 / 4 : ℝ) ^ t := by
    ext t; rw [pow_add, mul_assoc]
  have hgeom_tail : Summable (fun t : ℕ ↦ (p.floorLen j₀) ^ 4 * (1 / 4 : ℝ) ^ (j₀ + t)) := by
    have hg : Summable (fun t : ℕ ↦ (1 / 4 : ℝ) ^ t) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    rw [hpow]
    exact hg.mul_left ((p.floorLen j₀) ^ 4 * (1 / 4 : ℝ) ^ j₀)
  have htsum_tail :
      (∑' t : ℕ, (p.floorLen j₀) ^ 4 * (1 / 4 : ℝ) ^ (j₀ + t)) =
        (4 / 3 : ℝ) * (1 / 4 : ℝ) ^ j₀ * (p.floorLen j₀) ^ 4 := by
    rw [hpow, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num; ring
  calc
    (∑ n ∈ Finset.range N, f4 (n + 1))
        = ∑ m ∈ Finset.Ico 1 (N + 1), f4 m := by
      rw [← Nat.Ico_zero_eq_range, ← Finset.sum_Ico_add' f4 0 N 1]
    _ ≤ ∑ m ∈ Finset.Ico 1 (p.height j₀) ∪ blocks, f4 m :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ hf4_nonneg _
    _ ≤ (∑ m ∈ Finset.Ico 1 (p.height j₀) ∪ blocks, f4 m) +
          ∑ m ∈ Finset.Ico 1 (p.height j₀) ∩ blocks, f4 m :=
      le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ hf4_nonneg _)
    _ = (∑ m ∈ Finset.Ico 1 (p.height j₀), f4 m) + ∑ m ∈ blocks, f4 m :=
      Finset.sum_union_inter
    _ = ∑ j ∈ Finset.Ico j₀ (j₀ + N + 1),
          ∑ m ∈ Finset.Ico (p.height j) (p.height (j + 1)), f4 m := by
      rw [hzero_early, zero_add,
        Finset.sum_biUnion (cubicSidon_blocks_pairwiseDisjoint j₀ (j₀ + N + 1))]
    _ ≤ ∑ j ∈ Finset.Ico j₀ (j₀ + N + 1), (p.floorLen j₀) ^ 4 * (1 / 4 : ℝ) ^ j := by
      gcongr with j hj
      have hblk := cubicSidon_stage_block_sum_le j₀ {0} hS j (Finset.mem_Ico.mp hj).1
      simpa only [f4, p, ← hF_bi, hvolF] using hblk
    _ = ∑ t ∈ Finset.range (N + 1), (p.floorLen j₀) ^ 4 * (1 / 4 : ℝ) ^ (j₀ + t) := by
      rw [show Finset.Ico j₀ (j₀ + N + 1) = Finset.Ico (0 + j₀) ((N + 1) + j₀) by
        congr 1 <;> omega]
      rw [← Finset.sum_Ico_add' (fun j ↦ (p.floorLen j₀) ^ 4 * (1 / 4 : ℝ) ^ j) 0 (N + 1) j₀,
        Nat.Ico_zero_eq_range]
      simp [add_comm]
    _ ≤ ∑' t : ℕ, (p.floorLen j₀) ^ 4 * (1 / 4 : ℝ) ^ (j₀ + t) :=
      hgeom_tail.sum_le_tsum _ fun _ _ ↦ by positivity
    _ = (4 / 3 : ℝ) * (1 / 4 : ℝ) ^ j₀ * (p.floorLen j₀) ^ 4 := htsum_tail

/-- Stage-`2` specialization of `cubicSidon_fourth_floorZero_tail_le` yielding the sharp
tail coefficient `1 / 12`. -/
theorem cubicSidon_fourth_floorZero_two_tail_le :
    ∑' n : ℕ, (phaseVol (((cubicSidonParams.equiv : PhaseSpace → PhaseSpace)^[n + 1]) ''
        cubicSidonParams.floorSetIoi 2 0 ∩
        cubicSidonParams.floorSetIoi 2 0)).toReal ^ 4 ≤
      (1 / 12 : ℝ) * (cubicSidonParams.floorLen 2) ^ 4 := by
  have h := cubicSidon_fourth_floorZero_tail_le 2
  have hc : (4 / 3 : ℝ) * (1 / 4 : ℝ) ^ 2 = 1 / 12 := by norm_num
  rwa [hc] at h

end CubicSidonSummableAndTail

end Papers.arxiv_2410_11787
