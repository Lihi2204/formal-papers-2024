module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lanjing Bao, Rachel Kuske, Daniil
   Yurchenko, Igor Belykh, "Computer-Assisted Global Analysis for Vibro-Impact Dynamics: A
   Reduced Smooth Maps Approach", arXiv:2404.06291, https://arxiv.org/abs/2404.06291. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2404_06291.AuxiliaryGlobal

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Expanded Candidate Boxes, Transient Instability, and Vibro-Impact Global Attraction Benchmarks

Formalization of the concrete expanded candidate domains $\mathcal{R}_1^+$ (`\eqref{R1+FP}`,
`\eqref{R1+PD}`, `\eqref{R1+CD}`), transient repelling fixed-point instability of $f_4$ on
$\mathcal{R}_4$ (`\label{AppR4}`), and unconditional Case FP ($d = 35/100$) and joint-antitone
($d = 9/25$) global attraction theorems for the polynomial return map $(f_1, g_1)$ from Lanjing Bao,
Rachel Kuske, Daniil Yurchenko, and Igor Belykh, *Computer-assisted global analysis for
vibro-impact dynamics: a reduced smooth maps approach* (`arXiv:2404.06291`).

## Main declarations

- **Expanded candidate domains $\mathcal{R}_1^+$ and inclusion analysis**:
  `Papers.arxiv_2404_06291.regionR1PlusFP`, `Papers.arxiv_2404_06291.regionR1PlusPD`,
  `Papers.arxiv_2404_06291.regionR1PlusCD`,
  `Papers.arxiv_2404_06291.isCompact_regionR1PlusFP`,
  `Papers.arxiv_2404_06291.isCompact_regionR1PlusPD`,
  `Papers.arxiv_2404_06291.isCompact_regionR1PlusCD`,
  `Papers.arxiv_2404_06291.regionR1PlusFP_subset_regionR1PlusPD`,
  `Papers.arxiv_2404_06291.regionR1PlusPD_subset_regionR1PlusCD`,
  `Papers.arxiv_2404_06291.mem_regionR1_and_notMem_regionR1PlusCD`,
  `Papers.arxiv_2404_06291.not_regionR1_subset_regionR1PlusCD`,
  `Papers.arxiv_2404_06291.not_regionR1_subset_regionR1PlusPD`,
  `Papers.arxiv_2404_06291.not_regionR1_subset_regionR1PlusFP`,
  `Papers.arxiv_2404_06291.regionR1_union_regionR1PlusFP_subset`.
- **Transient repelling fixed point in $\mathcal{R}_4$**:
  `Papers.arxiv_2404_06291.existsUnique_fixedPt_mapF4_and_one_lt_abs_deriv`.
- **Case FP ($d = 35/100$) concrete VI-pair global attraction and slice-crossing**:
  `Papers.arxiv_2404_06291.caseFPBox_subset_regionR1PlusFP`,
  `Papers.arxiv_2404_06291.strictAntiOn_mapF1_caseFP_snd`,
  `Papers.arxiv_2404_06291.auxUpperV_mapF1_caseFP`,
  `Papers.arxiv_2404_06291.auxLowerV_mapF1_caseFP`,
  `Papers.arxiv_2404_06291.mapG1_caseFP_slice_crossing`,
  `Papers.arxiv_2404_06291.deriv_mapF1_caseFP_fst_mem_Icc`,
  `Papers.arxiv_2404_06291.strictAntiOn_mapF1_caseFP_fst`,
  `Papers.arxiv_2404_06291.lipschitzOnWith_and_wcsStep_mapF1_caseFP`,
  `Papers.arxiv_2404_06291.wcsLimit_mapF1_caseFP_lt_and_swap_ne`,
  `Papers.arxiv_2404_06291.mapG1_caseFP_mem_Ioo`,
  `Papers.arxiv_2404_06291.wcsStep_mapG1_caseFP_strict_trap`,
  `Papers.arxiv_2404_06291.auxUpdateBox_caseFP_attracting`.
- **Joint 4-envelope antitone 2D global attraction ($d = 9/25$)**:
  `Papers.arxiv_2404_06291.antitoneBox36_subset_regionR1PlusFP`,
  `Papers.arxiv_2404_06291.partials_neg_and_antitone_envelopes_d36`,
  `Papers.arxiv_2404_06291.wcsLimit_prod_two_cycle_and_attracting_d36`.

## Source correspondence

- `SIADS_computer_assisted_global_analysis.tex`:
  - Section 6.2 (`\label{S6.2}`, `\eqref{R1+FP}`, `\eqref{R1+PD}`, `\eqref{R1+CD}`):
    `Papers.arxiv_2404_06291.regionR1PlusFP`, `Papers.arxiv_2404_06291.regionR1PlusPD`,
    `Papers.arxiv_2404_06291.regionR1PlusCD`, `Papers.arxiv_2404_06291.auxUpperV_mapF1_caseFP`,
    `Papers.arxiv_2404_06291.auxLowerV_mapF1_caseFP`,
    `Papers.arxiv_2404_06291.mapG1_caseFP_slice_crossing`,
    `Papers.arxiv_2404_06291.auxUpdateBox_caseFP_attracting`.
  - Section 6.3 (`\label{S6.3GD}`, `\eqref{seconditerativev}`, `\label{attracting-domain-bounds}`):
    `Papers.arxiv_2404_06291.wcsLimit_mapF1_caseFP_lt_and_swap_ne`,
    `Papers.arxiv_2404_06291.wcsLimit_prod_two_cycle_and_attracting_d36` (see
    `README.md#formalization-notes`).
- `SIADS_Appendix.tex`:
  - Appendix A.5 (`\label{AppR4}`, line 116):
    `Papers.arxiv_2404_06291.existsUnique_fixedPt_mapF4_and_one_lt_abs_deriv`.
-/

@[expose] public section

namespace Papers.arxiv_2404_06291

/-! ### Expanded Regions $\mathcal{R}_1^+$, $\mathcal{R}_4$ Fixed Point, and VI Benchmarks -/

section ExpandedRegionsAndBenchmarks

private lemma pi_gt_314 : (314 / 100 : ℝ) < Real.pi := by
  simpa only [(by norm_num : (3.14 : ℝ) = 314 / 100)] using Real.pi_gt_d2

/-- Expanded attracting-candidate box $[7/10, 1] \times [1/5, \pi/3]$ (FP regime). -/
noncomputable def regionR1PlusFP : Set (ℝ × ℝ) :=
  Set.Icc (7 / 10) 1 ×ˢ Set.Icc (1 / 5) (Real.pi / 3)
lemma regionR1PlusFP_def :
    regionR1PlusFP = Set.Icc (7 / 10) 1 ×ˢ Set.Icc (1 / 5) (Real.pi / 3) := rfl
@[simp, grind =] lemma mem_regionR1PlusFP_iff {p : ℝ × ℝ} :
    p ∈ regionR1PlusFP ↔ (7 / 10 ≤ p.1 ∧ p.1 ≤ 1) ∧ 1 / 5 ≤ p.2 ∧ p.2 ≤ Real.pi / 3 := Iff.rfl
/-- Compactness of `regionR1PlusFP`. -/
theorem isCompact_regionR1PlusFP : IsCompact regionR1PlusFP := isCompact_Icc.prod isCompact_Icc

/-- Expanded attracting-candidate box $[65/100, 1] \times [13/100, \pi/3]$ (PD regime). -/
noncomputable def regionR1PlusPD : Set (ℝ × ℝ) :=
  Set.Icc (65 / 100) 1 ×ˢ Set.Icc (13 / 100) (Real.pi / 3)
lemma regionR1PlusPD_def :
    regionR1PlusPD = Set.Icc (65 / 100) 1 ×ˢ Set.Icc (13 / 100) (Real.pi / 3) := rfl
@[simp, grind =] lemma mem_regionR1PlusPD_iff {p : ℝ × ℝ} :
    p ∈ regionR1PlusPD ↔
      (65 / 100 ≤ p.1 ∧ p.1 ≤ 1) ∧ 13 / 100 ≤ p.2 ∧ p.2 ≤ Real.pi / 3 := Iff.rfl
/-- Compactness of `regionR1PlusPD`. -/
theorem isCompact_regionR1PlusPD : IsCompact regionR1PlusPD := isCompact_Icc.prod isCompact_Icc

/-- Expanded attracting-candidate box $[64/100, 1] \times [8/100, \pi/3]$ (CD regime). -/
noncomputable def regionR1PlusCD : Set (ℝ × ℝ) :=
  Set.Icc (64 / 100) 1 ×ˢ Set.Icc (8 / 100) (Real.pi / 3)
lemma regionR1PlusCD_def :
    regionR1PlusCD = Set.Icc (64 / 100) 1 ×ˢ Set.Icc (8 / 100) (Real.pi / 3) := rfl
@[simp, grind =] lemma mem_regionR1PlusCD_iff {p : ℝ × ℝ} :
    p ∈ regionR1PlusCD ↔
      (64 / 100 ≤ p.1 ∧ p.1 ≤ 1) ∧ 8 / 100 ≤ p.2 ∧ p.2 ≤ Real.pi / 3 := Iff.rfl
/-- Compactness of `regionR1PlusCD`. -/
theorem isCompact_regionR1PlusCD : IsCompact regionR1PlusCD := isCompact_Icc.prod isCompact_Icc

/-- Inclusion of `regionR1PlusFP` inside `regionR1PlusPD`. -/
theorem regionR1PlusFP_subset_regionR1PlusPD : regionR1PlusFP ⊆ regionR1PlusPD := by
  rintro p ⟨⟨_, hv2⟩, _, hp2⟩; exact ⟨⟨by linarith, hv2⟩, by linarith, hp2⟩

/-- Inclusion of `regionR1PlusPD` inside `regionR1PlusCD`. -/
theorem regionR1PlusPD_subset_regionR1PlusCD : regionR1PlusPD ⊆ regionR1PlusCD := by
  rintro p ⟨⟨_, hv2⟩, _, hp2⟩; exact ⟨⟨by linarith, hv2⟩, by linarith, hp2⟩

/-- Witness $(63/100, 3/10) \in \mathrm{regionR1} \setminus \mathrm{regionR1PlusCD}$. -/
theorem mem_regionR1_and_notMem_regionR1PlusCD :
    ((63 / 100 : ℝ), (3 / 10 : ℝ)) ∈ regionR1 ∧
      ((63 / 100 : ℝ), (3 / 10 : ℝ)) ∉ regionR1PlusCD := by
  rw [mem_regionR1_iff, mem_regionR1PlusCD_iff]; exact ⟨by norm_num, fun h ↦ by linarith [h.1.1]⟩

/-- `regionR1` is not a subset of `regionR1PlusCD`. -/
theorem not_regionR1_subset_regionR1PlusCD : ¬ (regionR1 ⊆ regionR1PlusCD) :=
  fun h ↦ mem_regionR1_and_notMem_regionR1PlusCD.2 (h mem_regionR1_and_notMem_regionR1PlusCD.1)

/-- `regionR1` is not a subset of `regionR1PlusPD`. -/
theorem not_regionR1_subset_regionR1PlusPD : ¬ (regionR1 ⊆ regionR1PlusPD) :=
  fun h ↦ not_regionR1_subset_regionR1PlusCD (h.trans regionR1PlusPD_subset_regionR1PlusCD)

/-- `regionR1` is not a subset of `regionR1PlusFP`. -/
theorem not_regionR1_subset_regionR1PlusFP : ¬ (regionR1 ⊆ regionR1PlusFP) :=
  fun h ↦ not_regionR1_subset_regionR1PlusPD (h.trans regionR1PlusFP_subset_regionR1PlusPD)

/-- Sharp rectangular hull $[63/100, 1] \times [15/100, \pi/3]$ enclosing both regions. -/
theorem regionR1_union_regionR1PlusFP_subset :
    regionR1 ∪ regionR1PlusFP ⊆ Set.Icc (63 / 100) 1 ×ˢ Set.Icc (15 / 100) (Real.pi / 3) := by
  rintro p (hp | hp)
  · rw [mem_regionR1_iff] at hp; have hpi := pi_gt_314
    exact ⟨⟨hp.1, by linarith [hp.2.1]⟩, ⟨hp.2.2.1, by linarith [hp.2.2.2]⟩⟩
  · rw [mem_regionR1PlusFP_iff] at hp
    exact ⟨⟨by linarith [hp.1.1], hp.1.2⟩, ⟨by linarith [hp.2.1], hp.2.2⟩⟩

private lemma lt_zero_of_neg_sub_eq {x c s : ℝ} (hc : 0 < c) (hs : 0 ≤ s)
    (h : -x - c = s) : x < 0 := by linarith

private lemma ge_of_sub_eq {a x s : ℝ} (hs : 0 ≤ s) (h : x - a = s) : a ≤ x := by linarith

private lemma le_of_sub_eq {b x s : ℝ} (hs : 0 ≤ s) (h : b - x = s) : x ≤ b := by linarith

private lemma lt_of_sub_pos_eq {b x c s : ℝ} (hc : 0 < c) (hs : 0 ≤ s)
    (h : b - c - x = s) : x < b := by linarith

private lemma hasDerivAt_mapF4 (d v : ℝ) :
    HasDerivAt (mapF4 d)
      (8 * r4CoeffB d 0 * v ^ 7 + 7 * r4CoeffB d 1 * v ^ 6 + 6 * r4CoeffB d 2 * v ^ 5 +
        5 * r4CoeffB d 3 * v ^ 4 + 4 * r4CoeffB d 4 * v ^ 3 + 3 * r4CoeffB d 5 * v ^ 2 +
        2 * r4CoeffB d 6 * v + r4CoeffB d 7) v := by
  rw [funext (mapF4_def d)]
  exact ((((((((((hasDerivAt_pow 8 v).const_mul (r4CoeffB d 0)).fun_add
    ((hasDerivAt_pow 7 v).const_mul (r4CoeffB d 1))).fun_add
    ((hasDerivAt_pow 6 v).const_mul (r4CoeffB d 2))).fun_add
    ((hasDerivAt_pow 5 v).const_mul (r4CoeffB d 3))).fun_add
    ((hasDerivAt_pow 4 v).const_mul (r4CoeffB d 4))).fun_add
    ((hasDerivAt_pow 3 v).const_mul (r4CoeffB d 5))).fun_add
    ((hasDerivAt_pow 2 v).const_mul (r4CoeffB d 6))).fun_add
    ((hasDerivAt_id v).const_mul (r4CoeffB d 7))).add_const (r4CoeffB d 8)).congr_deriv (by ring)

/-- Strongly transient repelling fixed point of `mapF4 (35 / 100)` in $[7/200, 1/25]$:
$f_4(7/200) < 7/200$, $1/25 < f_4(1/25)$, every $v \in [7/200, 1/25]$ has $(v, 2) \in
\mathrm{regionR4}$ and $f_4'(v) \ge 40 > 1$, and there is a unique fixed point $v^* \in
[7/200, 1/25]$ of `mapF4 (35 / 100)`, at which $1 < |f_4'(v^*)|$. -/
theorem existsUnique_fixedPt_mapF4_and_one_lt_abs_deriv :
    mapF4 (35 / 100) (7 / 200) < 7 / 200 ∧
      1 / 25 < mapF4 (35 / 100) (1 / 25) ∧
      (∀ v ∈ Set.Icc (7 / 200 : ℝ) (1 / 25),
        (v, (2 : ℝ)) ∈ regionR4 ∧ 40 ≤ deriv (mapF4 (35 / 100)) v) ∧
      (∃! v, v ∈ Set.Icc (7 / 200 : ℝ) (1 / 25) ∧ mapF4 (35 / 100) v = v) ∧
      ∀ v ∈ Set.Icc (7 / 200 : ℝ) (1 / 25),
        mapF4 (35 / 100) v = v → 1 < |deriv (mapF4 (35 / 100)) v| := by
  have hlo : mapF4 (35 / 100) (7 / 200) < 7 / 200 := by rw [mapF4_def, r4CoeffB_def]; norm_num
  have hhi : 1 / 25 < mapF4 (35 / 100) (1 / 25) := by rw [mapF4_def, r4CoeffB_def]; norm_num
  have hc : r4CoeffB (35 / 100) 0 = -15458170003 / 80000 ∧
      r4CoeffB (35 / 100) 1 = 38471307797 / 80000 ∧
      r4CoeffB (35 / 100) 2 = -3226497371 / 6400 ∧ r4CoeffB (35 / 100) 3 = 2895284159 / 10000 ∧
      r4CoeffB (35 / 100) 4 = -1983689857 / 20000 ∧ r4CoeffB (35 / 100) 5 = 661525391 / 32000 ∧
      r4CoeffB (35 / 100) 6 = -409076589 / 160000 ∧ r4CoeffB (35 / 100) 7 = 275763 / 1600 := by
    rw [r4CoeffB_def]; refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num⟩
  have hmem_der : ∀ v ∈ Set.Icc (7 / 200 : ℝ) (1 / 25),
      (v, (2 : ℝ)) ∈ regionR4 ∧ 40 ≤ deriv (mapF4 (35 / 100)) v := by
    intro v ⟨hv1, hv2⟩
    refine ⟨by rw [mem_regionR4_iff]; exact ⟨by linarith, by norm_num, by norm_num, by linarith⟩,
      ?_⟩
    rw [(hasDerivAt_mapF4 (35 / 100) v).deriv]
    set u₁ := v - 7 / 200; set u₂ := 1 / 25 - v
    have hu₁ : 0 ≤ u₁ := sub_nonneg.mpr hv1; have hu₂ : 0 ≤ u₂ := sub_nonneg.mpr hv2
    exact ge_of_sub_eq (by positivity : 0 ≤
        (919191651616244481823 / 5000 : ℝ) * u₂ ^ 7 +
        (11586383437054424727843 / 10000) * u₁ * u₂ ^ 6 +
        (3875942548391480924847 / 1250) * u₁ ^ 2 * u₂ ^ 5 +
        (569771411507267908128 / 125) * u₁ ^ 3 * u₂ ^ 4 +
        (495447239566795469632 / 125) * u₁ ^ 4 * u₂ ^ 3 +
        (1268922544552989335424 / 625) * u₁ ^ 5 * u₂ ^ 2 +
        (352309448875337111552 / 625) * u₁ ^ 6 * u₂ +
        (40487310450888925184 / 625) * u₁ ^ 7) (by
      rw [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.1,
        hc.2.2.2.2.2.2.2]; simp only [u₁, u₂]; ring)
  set g : ℝ → ℝ := fun v ↦ mapF4 (35 / 100) v - v
  have hg_cont : ContinuousOn g (Set.Icc (7 / 200) (1 / 25)) :=
    ((continuous_mapF4 (35 / 100)).sub continuous_id).continuousOn
  have hg_mono : StrictMonoOn g (Set.Icc (7 / 200) (1 / 25)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hg_cont fun v hv ↦ ?_
    have hd : HasDerivAt g (deriv (mapF4 (35 / 100)) v - 1) v :=
      ((hasDerivAt_mapF4 (35 / 100) v).deriv ▸ hasDerivAt_mapF4 (35 / 100) v).sub (hasDerivAt_id v)
    rw [hd.deriv]; linarith [(hmem_der v (interior_subset hv)).2]
  obtain ⟨vStar, hvStar, hvEq⟩ := intermediate_value_Icc (by norm_num : (7 / 200 : ℝ) ≤ 1 / 25)
    hg_cont ⟨show g (7 / 200) ≤ 0 by dsimp [g]; linarith,
      show 0 ≤ g (1 / 25) by dsimp [g]; linarith⟩
  refine ⟨hlo, hhi, hmem_der, ⟨vStar, ⟨hvStar, sub_eq_zero.mp hvEq⟩, ?_⟩, fun v hv _ ↦ ?_⟩
  · rintro y ⟨hy, hyEq⟩
    exact hg_mono.injOn hy hvStar ((sub_eq_zero.mpr hyEq).trans hvEq.symm)
  · exact lt_of_lt_of_le (by linarith [(hmem_der v hv).2]) (le_abs_self _)

private lemma hasDerivAt_cubicQuad_fst (c : Fin 9 → ℝ) (v φ : ℝ) :
    HasDerivAt (fun u ↦ c 0 + c 1 * φ + c 2 * u + c 3 * φ ^ 2 + c 4 * φ * u + c 5 * u ^ 2 +
        c 6 * φ ^ 2 * u + c 7 * φ * u ^ 2 + c 8 * u ^ 3)
      (c 2 + c 4 * φ + 2 * c 5 * v + c 6 * φ ^ 2 + 2 * c 7 * φ * v + 3 * c 8 * v ^ 2) v := by
  exact (((((((((hasDerivAt_id v).const_mul (c 2)).const_add (c 0 + c 1 * φ)).add_const
    (c 3 * φ ^ 2)).add ((hasDerivAt_id v).const_mul (c 4 * φ))).add
    ((hasDerivAt_pow 2 v).const_mul (c 5))).add
    ((hasDerivAt_id v).const_mul (c 6 * φ ^ 2))).add
    ((hasDerivAt_pow 2 v).const_mul (c 7 * φ))).add
    ((hasDerivAt_pow 3 v).const_mul (c 8))).congr_deriv (by ring)

private lemma hasDerivAt_cubicQuad_snd (c : Fin 9 → ℝ) (v φ : ℝ) :
    HasDerivAt (fun ψ ↦ c 0 + c 1 * ψ + c 2 * v + c 3 * ψ ^ 2 + c 4 * ψ * v + c 5 * v ^ 2 +
        c 6 * ψ ^ 2 * v + c 7 * ψ * v ^ 2 + c 8 * v ^ 3)
      (c 1 + 2 * c 3 * φ + c 4 * v + 2 * c 6 * φ * v + c 7 * v ^ 2) φ := by
  exact ((((((((((hasDerivAt_id φ).const_mul (c 1)).const_add (c 0)).add_const (c 2 * v)).add
    ((hasDerivAt_pow 2 φ).const_mul (c 3))).add
    (((hasDerivAt_id φ).const_mul (c 4)).mul_const v)).add_const (c 5 * v ^ 2)).add
    (((hasDerivAt_pow 2 φ).const_mul (c 6)).mul_const v)).add
    (((hasDerivAt_id φ).const_mul (c 7)).mul_const (v ^ 2))).add_const
    (c 8 * v ^ 3)).congr_deriv (by ring)

private lemma hasDerivAt_mapF1_fst (d v φ : ℝ) :
    HasDerivAt (fun u ↦ mapF1 d u φ)
      (r1CoeffB d 2 + r1CoeffB d 4 * φ + 2 * r1CoeffB d 5 * v + r1CoeffB d 6 * φ ^ 2 +
        2 * r1CoeffB d 7 * φ * v + 3 * r1CoeffB d 8 * v ^ 2) v := by
  simpa only [mapF1_def, add_assoc] using hasDerivAt_cubicQuad_fst (r1CoeffB d) v φ

private lemma hasDerivAt_mapF1_snd (d v φ : ℝ) :
    HasDerivAt (fun ψ ↦ mapF1 d v ψ)
      (r1CoeffB d 1 + 2 * r1CoeffB d 3 * φ + r1CoeffB d 4 * v + 2 * r1CoeffB d 6 * φ * v +
        r1CoeffB d 7 * v ^ 2) φ := by
  simpa only [mapF1_def, mul_assoc] using hasDerivAt_cubicQuad_snd (r1CoeffB d) v φ

private lemma hasDerivAt_mapG1_fst (d v φ : ℝ) :
    HasDerivAt (fun u ↦ mapG1 d u φ)
      (r1CoeffA d 2 + r1CoeffA d 4 * φ + 2 * r1CoeffA d 5 * v + r1CoeffA d 6 * φ ^ 2 +
        2 * r1CoeffA d 7 * φ * v + 3 * r1CoeffA d 8 * v ^ 2) v := by
  simpa only [mapG1_def, add_assoc] using hasDerivAt_cubicQuad_fst (r1CoeffA d) v φ

private lemma hasDerivAt_mapG1_snd (d v φ : ℝ) :
    HasDerivAt (fun ψ ↦ mapG1 d v ψ)
      (r1CoeffA d 1 + 2 * r1CoeffA d 3 * φ + r1CoeffA d 4 * v + 2 * r1CoeffA d 6 * φ * v +
        r1CoeffA d 7 * v ^ 2) φ := by
  simpa only [mapG1_def, mul_assoc] using hasDerivAt_cubicQuad_snd (r1CoeffA d) v φ

private lemma strictAntiOn_Icc_of_hasDerivAt_neg {h h' : ℝ → ℝ} {a b : ℝ}
    (hd : ∀ x ∈ Set.Icc a b, HasDerivAt h (h' x) x)
    (hneg : ∀ x ∈ Set.Icc a b, h' x < 0) :
    StrictAntiOn h (Set.Icc a b) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc a b)
    (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt) fun x hx ↦ ?_
  rw [(hd x (interior_subset hx)).deriv]; exact hneg x (interior_subset hx)

private lemma box_sub_nonneg {a b c d x y : ℝ} (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc c d) :
    0 ≤ x - a ∧ 0 ≤ b - x ∧ 0 ≤ y - c ∧ 0 ≤ d - y :=
  ⟨sub_nonneg.mpr hx.1, sub_nonneg.mpr hx.2, sub_nonneg.mpr hy.1, sub_nonneg.mpr hy.2⟩

private lemma wcsStep_eq_of_antitoneOn {hL hU : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hAL : AntitoneOn hL (Set.Icc a b)) (hAU : AntitoneOn hU (Set.Icc a b)) :
    wcsStep hL hU (a, b) = (hL b, hU a) := by
  refine Prod.ext (IsLeast.csInf_eq ⟨⟨b, ⟨hab, le_rfl⟩, rfl⟩, ?_⟩)
    (IsGreatest.csSup_eq ⟨⟨a, ⟨le_rfl, hab⟩, rfl⟩, ?_⟩)
  · rintro _ ⟨x, hx, rfl⟩; exact hAL hx ⟨hab, le_rfl⟩ hx.2
  · rintro _ ⟨x, hx, rfl⟩; exact hAU ⟨le_rfl, hab⟩ hx hx.1

/-- Inclusion of the fixed-point benchmark box $[73/100, 86/100] \times [32/100, 60/100]$ inside
`regionR1PlusFP`. -/
theorem caseFPBox_subset_regionR1PlusFP :
    Set.Icc (73 / 100 : ℝ) (86 / 100) ×ˢ Set.Icc (32 / 100 : ℝ) (60 / 100) ⊆ regionR1PlusFP := by
  rintro p ⟨⟨hv1, hv2⟩, ⟨hp1, hp2⟩⟩
  rw [mem_regionR1PlusFP_iff]; have hpi := pi_gt_314
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- Strict $\varphi$-antitonicity of `mapF1 (35 / 100) v` on $[32/100, 60/100]$ for every
$v \in [73/100, 86/100]$. -/
theorem strictAntiOn_mapF1_caseFP_snd {v : ℝ} (hv : v ∈ Set.Icc (73 / 100 : ℝ) (86 / 100)) :
    StrictAntiOn (fun φ ↦ mapF1 (35 / 100) v φ) (Set.Icc (32 / 100) (60 / 100)) := by
  refine strictAntiOn_Icc_of_hasDerivAt_neg (fun φ _ ↦ hasDerivAt_mapF1_snd (35 / 100) v φ)
    fun φ hφ ↦ ?_
  obtain ⟨hu₁, hu₂, hw₁, hw₂⟩ := box_sub_nonneg hv hφ
  set u₁ := v - 73 / 100; set u₂ := 86 / 100 - v
  set w₁ := φ - 32 / 100; set w₂ := 60 / 100 - φ
  refine lt_zero_of_neg_sub_eq (by norm_num : (0 : ℝ) < 1 / 10) (s :=
      (964737 / 27040 : ℝ) * u₂ ^ 2 * w₂ + (877873 / 27040) * u₂ ^ 2 * w₁ +
      (3623937 / 47320) * u₁ * u₂ * w₂ + (2656341 / 47320) * u₁ * u₂ * w₁ +
      (307691 / 9464) * u₁ ^ 2 * w₂ + (722871 / 47320) * u₁ ^ 2 * w₁) (by positivity) (by
    rw [r1CoeffB_one, r1CoeffB_three, r1CoeffB_four, r1CoeffB_six, r1CoeffB_seven]
    simp only [u₁, u₂, w₁, w₂]; ring)

/-- Closed-form upper velocity envelope on $[73/100, 86/100] \times [32/100, 60/100]$ at
$d = 35/100$: `auxUpperV` equals $f_1(35/100, v, 32/100)$. -/
theorem auxUpperV_mapF1_caseFP {v : ℝ} (hv : v ∈ Set.Icc (73 / 100 : ℝ) (86 / 100)) :
    auxUpperV (mapF1 (35 / 100)) (32 / 100) (60 / 100) v = mapF1 (35 / 100) v (32 / 100) :=
  auxUpperV_eq_of_antitoneOn (strictAntiOn_mapF1_caseFP_snd hv).antitoneOn (by norm_num)

/-- Closed-form lower velocity envelope on $[73/100, 86/100] \times [32/100, 60/100]$ at
$d = 35/100$: `auxLowerV` equals $f_1(35/100, v, 60/100)$. -/
theorem auxLowerV_mapF1_caseFP {v : ℝ} (hv : v ∈ Set.Icc (73 / 100 : ℝ) (86 / 100)) :
    auxLowerV (mapF1 (35 / 100)) (32 / 100) (60 / 100) v = mapF1 (35 / 100) v (60 / 100) :=
  auxLowerV_eq_of_antitoneOn (strictAntiOn_mapF1_caseFP_snd hv).antitoneOn (by norm_num)

/-- Genuine $v$-slice crossing of `mapG1 (35 / 100)` across $[73/100, 86/100] \times
[32/100, 60/100]$: the $v = 73/100$ and $v = 86/100$ phase curves reverse order between
$\varphi = 32/100$ and $\varphi = 60/100$ and intersect strictly inside $(32/100, 60/100)$. -/
theorem mapG1_caseFP_slice_crossing :
    mapG1 (35 / 100) (86 / 100) (32 / 100) < mapG1 (35 / 100) (73 / 100) (32 / 100) ∧
      mapG1 (35 / 100) (73 / 100) (60 / 100) < mapG1 (35 / 100) (86 / 100) (60 / 100) ∧
      ∃ φStar ∈ Set.Ioo (32 / 100 : ℝ) (60 / 100),
        mapG1 (35 / 100) (73 / 100) φStar = mapG1 (35 / 100) (86 / 100) φStar := by
  have hlo : mapG1 (35 / 100) (86 / 100) (32 / 100) < mapG1 (35 / 100) (73 / 100) (32 / 100) := by
    rw [mapG1_def, mapG1_def]; norm_num
  have hhi : mapG1 (35 / 100) (73 / 100) (60 / 100) < mapG1 (35 / 100) (86 / 100) (60 / 100) := by
    rw [mapG1_def, mapG1_def]; norm_num
  set h : ℝ → ℝ := fun φ ↦ mapG1 (35 / 100) (86 / 100) φ - mapG1 (35 / 100) (73 / 100) φ
  have hcont : ContinuousOn h (Set.Icc (32 / 100) (60 / 100)) :=
    (((continuous_mapG1 (35 / 100)).comp (continuous_const.prodMk continuous_id)).sub
      ((continuous_mapG1 (35 / 100)).comp (continuous_const.prodMk continuous_id))).continuousOn
  obtain ⟨φStar, hφIcc, hφ0⟩ := intermediate_value_Icc (by norm_num : (32 / 100 : ℝ) ≤ 60 / 100)
    hcont ⟨show h (32 / 100) ≤ 0 by dsimp [h]; linarith,
      show 0 ≤ h (60 / 100) by dsimp [h]; linarith⟩
  have hne1 : φStar ≠ 32 / 100 := fun heq ↦ by rw [heq] at hφ0; dsimp [h] at hφ0; linarith
  have hne2 : φStar ≠ 60 / 100 := fun heq ↦ by rw [heq] at hφ0; dsimp [h] at hφ0; linarith
  exact ⟨hlo, hhi, φStar, ⟨lt_of_le_of_ne hφIcc.1 hne1.symm, lt_of_le_of_ne hφIcc.2 hne2⟩,
    (sub_eq_zero.mp hφ0).symm⟩

/-- Sharp velocity-derivative enclosure $\partial_v f_1(35/100, v, \varphi) \in [-1/2, -1/5]$ on
$[73/100, 86/100] \times [32/100, 60/100]$. -/
theorem deriv_mapF1_caseFP_fst_mem_Icc {v φ : ℝ}
    (hv : v ∈ Set.Icc (73 / 100 : ℝ) (86 / 100)) (hφ : φ ∈ Set.Icc (32 / 100 : ℝ) (60 / 100)) :
    deriv (fun u ↦ mapF1 (35 / 100) u φ) v ∈ Set.Icc (-1 / 2 : ℝ) (-1 / 5) := by
  rw [(hasDerivAt_mapF1_fst (35 / 100) v φ).deriv]
  obtain ⟨hu₁, hu₂, hw₁, hw₂⟩ := box_sub_nonneg hv hφ
  set u₁ := v - 73 / 100; set u₂ := 86 / 100 - v
  set w₁ := φ - 32 / 100; set w₂ := 60 / 100 - φ
  refine ⟨ge_of_sub_eq (by positivity : 0 ≤
      (364705 / 5096 : ℝ) * u₂ ^ 2 * w₂ ^ 2 +
      (852310 / 8281) * u₂ ^ 2 * w₁ * w₂ + (5650395 / 66248) * u₂ ^ 2 * w₁ ^ 2 +
      (38490 / 637) * u₁ * u₂ * w₂ ^ 2 + (5616565 / 33124) * u₁ * u₂ * w₁ * w₂ +
      (7188165 / 33124) * u₁ * u₂ * w₁ ^ 2 + (85595 / 1274) * u₁ ^ 2 * w₂ ^ 2 +
      (3698235 / 16562) * u₁ ^ 2 * w₁ * w₂ + (1739385 / 8281) * u₁ ^ 2 * w₁ ^ 2) (by
    rw [neg_div, sub_neg_eq_add, r1CoeffB_two, r1CoeffB_four, r1CoeffB_five, r1CoeffB_six,
      r1CoeffB_seven, r1CoeffB_eight]
    simp only [u₁, u₂, w₁, w₂]; ring),
    le_of_sub_eq (by positivity : 0 ≤
      (10258835 / 66248 : ℝ) * u₂ ^ 2 * w₂ ^ 2 +
      (2897690 / 8281) * u₂ ^ 2 * w₁ * w₂ + (9349605 / 66248) * u₂ ^ 2 * w₁ ^ 2 +
      (3249630 / 8281) * u₁ * u₂ * w₂ ^ 2 + (24383435 / 33124) * u₁ * u₂ * w₁ * w₂ +
      (7811835 / 33124) * u₁ * u₂ * w₁ ^ 2 + (2637265 / 16562) * u₁ ^ 2 * w₂ ^ 2 +
      (3801765 / 16562) * u₁ ^ 2 * w₁ * w₂ + (135615 / 8281) * u₁ ^ 2 * w₁ ^ 2) (by
    rw [r1CoeffB_two, r1CoeffB_four, r1CoeffB_five, r1CoeffB_six, r1CoeffB_seven, r1CoeffB_eight]
    simp only [u₁, u₂, w₁, w₂]; ring)⟩

/-- Strict $v$-antitonicity of `mapF1 (35 / 100)` on $[73/100, 86/100]$ for every
$\varphi \in [32/100, 60/100]$. -/
theorem strictAntiOn_mapF1_caseFP_fst {φ : ℝ} (hφ : φ ∈ Set.Icc (32 / 100 : ℝ) (60 / 100)) :
    StrictAntiOn (fun v ↦ mapF1 (35 / 100) v φ) (Set.Icc (73 / 100) (86 / 100)) :=
  strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (fun v _ ↦ (hasDerivAt_mapF1_fst (35 / 100) v φ).continuousAt.continuousWithinAt)
    fun v hv ↦ by linarith [(deriv_mapF1_caseFP_fst_mem_Icc (interior_subset hv) hφ).2]

private lemma lipschitzOnWith_mapF1_caseFP_fst {φ : ℝ}
    (hφ : φ ∈ Set.Icc (32 / 100 : ℝ) (60 / 100)) :
    LipschitzOnWith (1 / 2) (fun v ↦ mapF1 (35 / 100) v φ) (Set.Icc (73 / 100) (86 / 100)) := by
  refine Convex.lipschitzOnWith_of_nnNorm_deriv_le (fun v _ ↦
      (hasDerivAt_mapF1_fst (35 / 100) v φ).differentiableAt) (fun v hv ↦ ?_) (convex_Icc _ _)
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]
  have hd := deriv_mapF1_caseFP_fst_mem_Icc hv hφ
  push_cast; exact abs_le.mpr ⟨by linarith [hd.1], by linarith [hd.2]⟩

private lemma lipschitzOnWith_congr_eqOn {K : NNReal} {f g : ℝ → ℝ} {s : Set ℝ}
    (hf : LipschitzOnWith K f s) (hfg : Set.EqOn f g s) : LipschitzOnWith K g s :=
  LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
    rw [← hfg hx, ← hfg hy]; exact hf.dist_le_mul x hx y hy

/-- Strict one-step velocity WCS inward trapping and $1/4$-Lipschitz contraction of both
`altCobweb2nd ξL ξU` and `ξU ∘ ξL` on $[73/100, 86/100]$ at $d = 35/100$. -/
theorem lipschitzOnWith_and_wcsStep_mapF1_caseFP :
    let ξL := auxLowerV (mapF1 (35 / 100)) (32 / 100) (60 / 100)
    let ξU := auxUpperV (mapF1 (35 / 100)) (32 / 100) (60 / 100)
    (73 / 100 : ℝ) < (wcsStep ξL ξU (73 / 100, 86 / 100)).1 ∧
      (wcsStep ξL ξU (73 / 100, 86 / 100)).2 < 86 / 100 ∧
      LipschitzOnWith (1 / 4) (altCobweb2nd ξL ξU) (Set.Icc (73 / 100) (86 / 100)) ∧
      LipschitzOnWith (1 / 4) (ξU ∘ ξL) (Set.Icc (73 / 100) (86 / 100)) := by
  intro ξL ξU
  set s := Set.Icc (73 / 100 : ℝ) (86 / 100)
  have heqL : Set.EqOn ξL (fun v ↦ mapF1 (35 / 100) v (60 / 100)) s :=
    fun _ hv ↦ auxLowerV_mapF1_caseFP hv
  have heqU : Set.EqOn ξU (fun v ↦ mapF1 (35 / 100) v (32 / 100)) s :=
    fun _ hv ↦ auxUpperV_mapF1_caseFP hv
  have hantiL := (strictAntiOn_mapF1_caseFP_fst ⟨by norm_num, le_rfl⟩).antitoneOn.congr heqL.symm
  have hantiU := (strictAntiOn_mapF1_caseFP_fst ⟨le_rfl, by norm_num⟩).antitoneOn.congr heqU.symm
  have hlipL := lipschitzOnWith_congr_eqOn (lipschitzOnWith_mapF1_caseFP_fst ⟨by norm_num, le_rfl⟩)
    heqL.symm
  have hlipU := lipschitzOnWith_congr_eqOn (lipschitzOnWith_mapF1_caseFP_fst ⟨le_rfl, by norm_num⟩)
    heqU.symm
  have hlo_val : (73 / 100 : ℝ) < mapF1 (35 / 100) (86 / 100) (60 / 100) := by
    rw [mapF1_def]; norm_num
  have hhi_val : mapF1 (35 / 100) (73 / 100) (32 / 100) < 86 / 100 := by
    rw [mapF1_def]; norm_num
  have hstep : wcsStep ξL ξU (73 / 100, 86 / 100) =
      (mapF1 (35 / 100) (86 / 100) (60 / 100), mapF1 (35 / 100) (73 / 100) (32 / 100)) := by
    rw [wcsStep_eq_of_antitoneOn (by norm_num) hantiL hantiU,
      heqL ⟨by norm_num, le_rfl⟩, heqU ⟨le_rfl, by norm_num⟩]
  have hLU : ∀ v ∈ s, ξL v ≤ ξU v :=
    fun v _ ↦ auxLowerV_le_auxUpperV (continuous_mapF1 (35 / 100)) (by norm_num) v
  have hL86 : (73 / 100 : ℝ) < ξL (86 / 100) := by rw [heqL ⟨by norm_num, le_rfl⟩]; exact hlo_val
  have hU73 : ξU (73 / 100) < 86 / 100 := by rw [heqU ⟨le_rfl, by norm_num⟩]; exact hhi_val
  have hmapsL : Set.MapsTo ξL s s := fun v hv ↦
    ⟨hL86.le.trans (hantiL hv ⟨by norm_num, le_rfl⟩ hv.2),
      (hLU v hv).trans ((hantiU ⟨le_rfl, by norm_num⟩ hv hv.1).trans hU73.le)⟩
  have hmapsU : Set.MapsTo ξU s s := fun v hv ↦
    ⟨hL86.le.trans ((hantiL hv ⟨by norm_num, le_rfl⟩ hv.2).trans (hLU v hv)),
      (hantiU ⟨le_rfl, by norm_num⟩ hv hv.1).trans hU73.le⟩
  have hq14 : (1 / 2 : NNReal) * (1 / 2) = 1 / 4 := by norm_num
  refine ⟨by rw [hstep]; exact hlo_val, by rw [hstep]; exact hhi_val, ?_, ?_⟩
  · rw [altCobweb2nd_def, ← hq14]; exact hlipL.comp hlipU hmapsU
  · rw [← hq14]; exact hlipU.comp hlipL hmapsL

/-- Unconditional Case FP velocity $2$-cycle separation and phase-endpoint swap refutation on
$[73/100, 86/100] \times [32/100, 60/100]$. -/
theorem wcsLimit_mapF1_caseFP_lt_and_swap_ne :
    let ξL := auxLowerV (mapF1 (35 / 100)) (32 / 100) (60 / 100)
    let ξU := auxUpperV (mapF1 (35 / 100)) (32 / 100) (60 / 100)
    let L := wcsLimit ξL ξU (73 / 100, 86 / 100)
    (∃! v, v ∈ Set.Icc (73 / 100 : ℝ) (86 / 100) ∧ altCobweb2nd ξL ξU v = v) ∧
      L.1 < 78 / 100 ∧ 79 / 100 < L.2 ∧ L.1 < L.2 ∧
      mapF1 (35 / 100) (mapF1 (35 / 100) L.1 (32 / 100)) (60 / 100) = L.1 ∧
      mapF1 (35 / 100) (mapF1 (35 / 100) L.1 (60 / 100)) (32 / 100) ≠ L.1 := by
  intro ξL ξU L
  set s := Set.Icc (73 / 100 : ℝ) (86 / 100)
  have hlip := lipschitzOnWith_and_wcsStep_mapF1_caseFP
  have htrap : (73 / 100 : ℝ) ≤ (wcsStep ξL ξU (73 / 100, 86 / 100)).1 ∧
      (wcsStep ξL ξU (73 / 100, 86 / 100)).2 ≤ 86 / 100 := ⟨hlip.1.le, hlip.2.1.le⟩
  have hcontL : ContinuousOn ξL s :=
    (continuous_auxLowerV (continuous_mapF1 (35 / 100)) (by norm_num)).continuousOn
  have hcontU : ContinuousOn ξU s :=
    (continuous_auxUpperV (continuous_mapF1 (35 / 100)) (by norm_num)).continuousOn
  have hLU : ∀ v ∈ s, ξL v ≤ ξU v :=
    fun v _ ↦ auxLowerV_le_auxUpperV (continuous_mapF1 (35 / 100)) (by norm_num) v
  have hantiL : AntitoneOn ξL s :=
    (strictAntiOn_mapF1_caseFP_fst ⟨by norm_num, le_rfl⟩).antitoneOn.congr
      (fun _ hv ↦ (auxLowerV_mapF1_caseFP hv).symm)
  have hantiU : AntitoneOn ξU s :=
    (strictAntiOn_mapF1_caseFP_fst ⟨le_rfl, by norm_num⟩).antitoneOn.congr
      (fun _ hv ↦ (auxUpperV_mapF1_caseFP hv).symm)
  have huniq_alt := altCobweb2nd_unique_fixed_and_tendsto (I₀ := (73 / 100, 86 / 100))
    (by norm_num) hcontL hcontU hLU htrap hantiL hantiU hlip.2.2.1 (by norm_num)
  have hcyc := wcsLimit_two_cycle_of_antitoneOn (I₀ := (73 / 100, 86 / 100))
    (by norm_num) hcontL hcontU hLU htrap hantiL hantiU
  have hsub := Icc_wcsLimit_subset_Icc (I₀ := (73 / 100, 86 / 100))
    (by norm_num) hcontL hcontU hLU htrap
  have hwf := wcsLimit_fst_le_snd (I₀ := (73 / 100, 86 / 100))
    (by norm_num) hcontL hcontU hLU htrap
  have hp_mem : L.1 ∈ s := hsub ⟨le_rfl, hwf⟩
  have hq_mem : L.2 ∈ s := hsub ⟨hwf, le_rfl⟩
  have hq_eq : L.2 = mapF1 (35 / 100) L.1 (32 / 100) := hcyc.1.trans (auxUpperV_mapF1_caseFP hp_mem)
  have hp_eq : L.1 = mapF1 (35 / 100) L.2 (60 / 100) :=
    hcyc.2.1.trans (auxLowerV_mapF1_caseFP hq_mem)
  have hp_lt : L.1 < 78 / 100 := by
    have hle : L.1 ≤ mapF1 (35 / 100) (73 / 100) (60 / 100) :=
      hcyc.2.1.le.trans ((hantiL ⟨le_rfl, by norm_num⟩ hq_mem hq_mem.1).trans
        (auxLowerV_mapF1_caseFP ⟨le_rfl, by norm_num⟩).le)
    have hval : mapF1 (35 / 100) (73 / 100) (60 / 100) < 78 / 100 := by rw [mapF1_def]; norm_num
    linarith
  have hq_gt : 79 / 100 < L.2 := by
    have hge : mapF1 (35 / 100) (86 / 100) (32 / 100) ≤ L.2 :=
      (auxUpperV_mapF1_caseFP ⟨by norm_num, le_rfl⟩).symm.le.trans
        ((hantiU hp_mem ⟨by norm_num, le_rfl⟩ hp_mem.2).trans hcyc.1.symm.le)
    have hval : 79 / 100 < mapF1 (35 / 100) (86 / 100) (32 / 100) := by rw [mapF1_def]; norm_num
    linarith
  have hpq : L.1 < L.2 := by linarith
  have hswap_eq : ∀ v ∈ s, mapF1 (35 / 100) (mapF1 (35 / 100) v (60 / 100)) (32 / 100) =
      (ξU ∘ ξL) v := fun v hv ↦ by
    have hLv : ξL v ∈ s :=
      ⟨(by dsimp only [ξL]; rw [auxLowerV_mapF1_caseFP ⟨by norm_num, le_rfl⟩, mapF1_def]; norm_num :
          (73 / 100 : ℝ) ≤ ξL (86 / 100)).trans (hantiL hv ⟨by norm_num, le_rfl⟩ hv.2),
        (hLU v hv).trans ((hantiU ⟨le_rfl, by norm_num⟩ hv hv.1).trans
          (by dsimp only [ξU]; rw [auxUpperV_mapF1_caseFP ⟨le_rfl, by norm_num⟩, mapF1_def]
              norm_num))⟩
    rw [Function.comp_apply, ← auxLowerV_mapF1_caseFP hv, ← auxUpperV_mapF1_caseFP hLv]
  have huniq_swap : ∃! v, v ∈ s ∧
      mapF1 (35 / 100) (mapF1 (35 / 100) v (60 / 100)) (32 / 100) = v := by
    refine ⟨L.2, ⟨hq_mem, by rw [hswap_eq L.2 hq_mem]; exact hcyc.2.2.2⟩, fun v ⟨hv, hfv⟩ ↦ ?_⟩
    rw [hswap_eq v hv] at hfv
    apply dist_le_zero.mp
    have hd : dist v L.2 ≤ (1 / 4 : NNReal) * dist v L.2 := by
      calc dist v L.2 = dist ((ξU ∘ ξL) v) ((ξU ∘ ξL) L.2) := by rw [hfv, hcyc.2.2.2]
        _ ≤ (1 / 4 : NNReal) * dist v L.2 := hlip.2.2.2.dist_le_mul v hv L.2 hq_mem
    push_cast at hd; linarith [dist_nonneg (x := v) (y := L.2)]
  have hswap := mapF1_comp_swap_ne_of_two_cycle hp_mem hq_mem hpq hq_eq hp_eq huniq_swap
  exact ⟨huniq_alt.1, hp_lt, hq_gt, hpq, hswap.1, hswap.2.2⟩

/-- Pointwise strict phase enclosure $13/40 < g_1(35/100, v, \varphi) < 59/100$ throughout
$[73/100, 86/100] \times [32/100, 60/100]$. -/
theorem mapG1_caseFP_mem_Ioo {v φ : ℝ}
    (hv : v ∈ Set.Icc (73 / 100 : ℝ) (86 / 100)) (hφ : φ ∈ Set.Icc (32 / 100 : ℝ) (60 / 100)) :
    mapG1 (35 / 100) v φ ∈ Set.Ioo (13 / 40 : ℝ) (59 / 100) := by
  obtain ⟨hu₁, hu₂, hw₁, hw₂⟩ := box_sub_nonneg hv hφ
  set u₁ := v - 73 / 100; set u₂ := 86 / 100 - v
  set w₁ := φ - 32 / 100; set w₂ := 60 / 100 - φ
  refine ⟨?_, ?_⟩
  · set c₂ : ℝ := r1CoeffA (35 / 100) 3 + r1CoeffA (35 / 100) 6 * v
    set c₁ : ℝ := r1CoeffA (35 / 100) 1 + r1CoeffA (35 / 100) 4 * v +
      r1CoeffA (35 / 100) 7 * v ^ 2
    have hc₂_id : c₂ - 2 = (4341 / 400) * u₂ + (27 / 25) * u₁ := by
      simp only [c₂, r1CoeffA_three, r1CoeffA_six, u₁, u₂]; ring
    have hc₂_pos : 0 < c₂ := by
      have hnn : 0 ≤ (4341 / 400 : ℝ) * u₂ + (27 / 25) * u₁ := by positivity
      linarith
    have hsq : 4 * c₂ * (mapG1 (35 / 100) v φ - 13 / 40) =
        (2 * c₂ * φ + c₁) ^ 2 +
          ((19922138274964879 / 11424400000000) * u₂ ^ 4 +
            (1762260610025407 / 714025000000) * u₁ * u₂ ^ 3 +
            (1101758114991697 / 1428050000000) * u₁ ^ 2 * u₂ ^ 2 +
            (39112599665067 / 178506250000) * u₁ ^ 3 * u₂ +
            (106036295215519 / 714025000000) * u₁ ^ 4) := by
      rw [mapG1_def]
      simp only [c₂, c₁, r1CoeffA_zero, r1CoeffA_one, r1CoeffA_two, r1CoeffA_three, r1CoeffA_four,
        r1CoeffA_five, r1CoeffA_six, r1CoeffA_seven, r1CoeffA_eight, u₁, u₂]; ring
    have hpos_sum : 0 < u₁ + u₂ := by simp only [u₁, u₂]; norm_num
    have hdelta_pos : 0 < (19922138274964879 / 11424400000000 : ℝ) * u₂ ^ 4 +
        (1762260610025407 / 714025000000) * u₁ * u₂ ^ 3 +
        (1101758114991697 / 1428050000000) * u₁ ^ 2 * u₂ ^ 2 +
        (39112599665067 / 178506250000) * u₁ ^ 3 * u₂ +
        (106036295215519 / 714025000000) * u₁ ^ 4 := by
      rcases lt_or_eq_of_le hu₁ with hu₁p | _
      · exact add_pos_of_nonneg_of_pos (by positivity) (by positivity)
      · have hu₂p : 0 < u₂ := by linarith
        rw [add_assoc, add_assoc, add_assoc]
        exact add_pos_of_pos_of_nonneg (by positivity) (by positivity)
    have hprod_pos : 0 < 4 * c₂ * (mapG1 (35 / 100) v φ - 13 / 40) := by
      nlinarith [sq_nonneg (2 * c₂ * φ + c₁)]
    linarith [pos_of_mul_pos_right hprod_pos (by positivity)]
  · exact lt_of_sub_pos_eq (c := 1 / 1000) (by norm_num) (by positivity : 0 ≤
        (53205221 / 1722448 : ℝ) * u₂ ^ 3 * w₂ ^ 2 + (622662087 / 215306) * u₂ ^ 3 * w₁ * w₂ +
          (173384975 / 132496) * u₂ ^ 3 * w₁ ^ 2 + (2000437055 / 861224) * u₁ * u₂ ^ 2 * w₂ ^ 2 +
          (9195161565 / 861224) * u₁ * u₂ ^ 2 * w₁ * w₂ +
            (141600035 / 33124) * u₁ * u₂ ^ 2 * w₁ ^ 2 +
          (1546472957 / 430612) * u₁ ^ 2 * u₂ * w₂ ^ 2 +
            (1199424888 / 107653) * u₁ ^ 2 * u₂ * w₁ * w₂ +
          (134128315 / 33124) * u₁ ^ 2 * u₂ * w₁ ^ 2 + (146038474 / 107653) * u₁ ^ 3 * w₂ ^ 2 +
          (747319633 / 215306) * u₁ ^ 3 * w₁ * w₂ + (1452565 / 1274) * u₁ ^ 3 * w₁ ^ 2) (by
      rw [show (59 / 100 : ℝ) - 1 / 1000 = 589 / 1000 by norm_num, mapG1_def, r1CoeffA_zero,
        r1CoeffA_one, r1CoeffA_two, r1CoeffA_three, r1CoeffA_four, r1CoeffA_five, r1CoeffA_six,
        r1CoeffA_seven, r1CoeffA_eight]
      simp only [u₁, u₂, w₁, w₂]; ring)

/-- Strict one-step phase WCS inward trapping of `mapG1 (35 / 100)` on
$[73/100, 86/100] \times [32/100, 60/100]$. -/
theorem wcsStep_mapG1_caseFP_strict_trap :
    let ηL := auxLowerPhi (mapG1 (35 / 100)) (73 / 100) (86 / 100)
    let ηU := auxUpperPhi (mapG1 (35 / 100)) (73 / 100) (86 / 100)
    (32 / 100 : ℝ) < (wcsStep ηL ηU (32 / 100, 60 / 100)).1 ∧
      (wcsStep ηL ηU (32 / 100, 60 / 100)).2 < 60 / 100 := by
  intro ηL ηU
  have hne := Set.nonempty_Icc.mpr (by norm_num : (32 / 100 : ℝ) ≤ 60 / 100)
  obtain ⟨φ₁, hφ₁, hφ₁eq⟩ := ((isCompact_Icc (a := (32 / 100 : ℝ))
    (b := 60 / 100)).image_of_continuousOn (continuous_auxLowerPhi (continuous_mapG1 (35 / 100))
      (by norm_num : (73 / 100 : ℝ) ≤ 86 / 100)).continuousOn).sInf_mem (hne.image ηL)
  obtain ⟨v₁, hv₁, hv₁eq⟩ := exists_eq_auxLowerPhi (continuous_mapG1 (35 / 100))
    (by norm_num : (73 / 100 : ℝ) ≤ 86 / 100) φ₁
  obtain ⟨φ₂, hφ₂, hφ₂eq⟩ := ((isCompact_Icc (a := (32 / 100 : ℝ))
    (b := 60 / 100)).image_of_continuousOn (continuous_auxUpperPhi (continuous_mapG1 (35 / 100))
      (by norm_num : (73 / 100 : ℝ) ≤ 86 / 100)).continuousOn).sSup_mem (hne.image ηU)
  obtain ⟨v₂, hv₂, hv₂eq⟩ := exists_eq_auxUpperPhi (continuous_mapG1 (35 / 100))
    (by norm_num : (73 / 100 : ℝ) ≤ 86 / 100) φ₂
  have hb₁ := (mapG1_caseFP_mem_Ioo hv₁ hφ₁).1
  have hb₂ := (mapG1_caseFP_mem_Ioo hv₂ hφ₂).2
  refine ⟨?_, ?_⟩
  · rw [wcsStep_fst, ← hφ₁eq, ← hv₁eq]; linarith
  · rw [wcsStep_snd, ← hφ₂eq, ← hv₂eq]; linarith

/-- Unconditional Case FP ($d = 35/100$) multi-update forward invariance, monotone width decrease,
and uniform global asymptotic attraction on $[73/100, 86/100] \times [32/100, 60/100]$. -/
theorem auxUpdateBox_caseFP_attracting :
    let B₀ : (ℝ × ℝ) × (ℝ × ℝ) := ((73 / 100, 86 / 100), (32 / 100, 60 / 100))
    let B := auxUpdateBox (mapF1 (35 / 100)) (mapG1 (35 / 100)) B₀
    Antitone (fun n ↦ (B n).1.2 - (B n).1.1) ∧ Antitone (fun n ↦ (B n).2.2 - (B n).2.1) ∧
      (∀ n : ℕ, Set.MapsTo (fun p : ℝ × ℝ ↦ (mapF1 (35 / 100) p.1 p.2, mapG1 (35 / 100) p.1 p.2))
        (Set.Icc (B n).1.1 (B n).1.2 ×ˢ Set.Icc (B n).2.1 (B n).2.2)
        (Set.Icc (B n).1.1 (B n).1.2 ×ˢ Set.Icc (B n).2.1 (B n).2.2)) ∧
      ∀ (n : ℕ) {ε : ℝ}, 0 < ε →
        ∃ K : ℕ, ∀ k ≥ K,
          ∀ p₀ ∈ Set.Icc (73 / 100 : ℝ) (86 / 100) ×ˢ Set.Icc (32 / 100) (60 / 100),
            ((fun p : ℝ × ℝ ↦ (mapF1 (35 / 100) p.1 p.2, mapG1 (35 / 100) p.1 p.2))^[k] p₀) ∈
              Set.Ioo ((B n).1.1 - ε) ((B n).1.2 + ε) ×ˢ
                Set.Ioo ((B n).2.1 - ε) ((B n).2.2 + ε) := by
  intro B₀ B
  have htv := lipschitzOnWith_and_wcsStep_mapF1_caseFP
  have htp := wcsStep_mapG1_caseFP_strict_trap
  have htrapV : B₀.1.1 ≤ (wcsStep (auxLowerV (mapF1 (35 / 100)) B₀.2.1 B₀.2.2)
      (auxUpperV (mapF1 (35 / 100)) B₀.2.1 B₀.2.2) B₀.1).1 ∧
      (wcsStep (auxLowerV (mapF1 (35 / 100)) B₀.2.1 B₀.2.2)
        (auxUpperV (mapF1 (35 / 100)) B₀.2.1 B₀.2.2) B₀.1).2 ≤ B₀.1.2 := ⟨htv.1.le, htv.2.1.le⟩
  have htrapPhi : B₀.2.1 ≤ (wcsStep (auxLowerPhi (mapG1 (35 / 100)) B₀.1.1 B₀.1.2)
      (auxUpperPhi (mapG1 (35 / 100)) B₀.1.1 B₀.1.2) B₀.2).1 ∧
      (wcsStep (auxLowerPhi (mapG1 (35 / 100)) B₀.1.1 B₀.1.2)
        (auxUpperPhi (mapG1 (35 / 100)) B₀.1.1 B₀.1.2) B₀.2).2 ≤ B₀.2.2 := ⟨htp.1.le, htp.2.le⟩
  exact ⟨antitone_auxUpdateBox_width_v (continuous_mapF1 _) (continuous_mapG1 _) (by norm_num)
      (by norm_num) htrapV htrapPhi,
    antitone_auxUpdateBox_width_phi (continuous_mapF1 _) (continuous_mapG1 _) (by norm_num)
      (by norm_num) htrapV htrapPhi,
    mapsTo_auxUpdateBox (continuous_mapF1 _) (continuous_mapG1 _) (by norm_num) (by norm_num)
      htrapV htrapPhi,
    fun n _ hε ↦ exists_forall_mem_Ioo_prod_auxUpdateBox (continuous_mapF1 _) (continuous_mapG1 _)
      (by norm_num) (by norm_num) htrapV htrapPhi n hε⟩

/-- Inclusion of the joint-antitone benchmark box $[157/200, 419/500] \times [179/500, 19/40]$
inside `regionR1PlusFP`. -/
theorem antitoneBox36_subset_regionR1PlusFP :
    Set.Icc (157 / 200 : ℝ) (419 / 500) ×ˢ Set.Icc (179 / 500 : ℝ) (19 / 40) ⊆
      regionR1PlusFP := by
  rintro p ⟨⟨hv1, hv2⟩, ⟨hp1, hp2⟩⟩
  rw [mem_regionR1PlusFP_iff]; have hpi := pi_gt_314
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- At $d = 9/25$, both `mapF1 (9 / 25)` and `mapG1 (9 / 25)` have strictly negative partial
derivatives in $v$ and $\varphi$ throughout $[157/200, 419/500] \times [179/500, 19/40]$, so all
four envelopes `auxLowerV`, `auxUpperV`, `auxLowerPhi`, `auxUpperPhi` are antitone and satisfy
strict one-step WCS inward trapping. -/
theorem partials_neg_and_antitone_envelopes_d36 :
    let Iv := Set.Icc (157 / 200 : ℝ) (419 / 500)
    let Iφ := Set.Icc (179 / 500 : ℝ) (19 / 40)
    let ξL := auxLowerV (mapF1 (9 / 25)) (179 / 500) (19 / 40)
    let ξU := auxUpperV (mapF1 (9 / 25)) (179 / 500) (19 / 40)
    let ηL := auxLowerPhi (mapG1 (9 / 25)) (157 / 200) (419 / 500)
    let ηU := auxUpperPhi (mapG1 (9 / 25)) (157 / 200) (419 / 500)
    (∀ v ∈ Iv, ∀ φ ∈ Iφ,
      deriv (fun u ↦ mapF1 (9 / 25) u φ) v < 0 ∧
        deriv (fun ψ ↦ mapF1 (9 / 25) v ψ) φ < 0 ∧
        deriv (fun u ↦ mapG1 (9 / 25) u φ) v < 0 ∧
        deriv (fun ψ ↦ mapG1 (9 / 25) v ψ) φ < 0) ∧
      AntitoneOn ξL Iv ∧ AntitoneOn ξU Iv ∧ AntitoneOn ηL Iφ ∧ AntitoneOn ηU Iφ ∧
      (157 / 200 : ℝ) < (wcsStep ξL ξU (157 / 200, 419 / 500)).1 ∧
      (wcsStep ξL ξU (157 / 200, 419 / 500)).2 < 419 / 500 ∧
      (179 / 500 : ℝ) < (wcsStep ηL ηU (179 / 500, 19 / 40)).1 ∧
      (wcsStep ηL ηU (179 / 500, 19 / 40)).2 < 19 / 40 := by
  intro Iv Iφ ξL ξU ηL ηU
  have hpart : ∀ v ∈ Iv, ∀ φ ∈ Iφ,
      (r1CoeffB (9 / 25) 2 + r1CoeffB (9 / 25) 4 * φ + 2 * r1CoeffB (9 / 25) 5 * v +
          r1CoeffB (9 / 25) 6 * φ ^ 2 + 2 * r1CoeffB (9 / 25) 7 * φ * v +
          3 * r1CoeffB (9 / 25) 8 * v ^ 2 < 0) ∧
        (r1CoeffB (9 / 25) 1 + 2 * r1CoeffB (9 / 25) 3 * φ + r1CoeffB (9 / 25) 4 * v +
          2 * r1CoeffB (9 / 25) 6 * φ * v + r1CoeffB (9 / 25) 7 * v ^ 2 < 0) ∧
        (r1CoeffA (9 / 25) 2 + r1CoeffA (9 / 25) 4 * φ + 2 * r1CoeffA (9 / 25) 5 * v +
          r1CoeffA (9 / 25) 6 * φ ^ 2 + 2 * r1CoeffA (9 / 25) 7 * φ * v +
          3 * r1CoeffA (9 / 25) 8 * v ^ 2 < 0) ∧
        (r1CoeffA (9 / 25) 1 + 2 * r1CoeffA (9 / 25) 3 * φ + r1CoeffA (9 / 25) 4 * v +
          2 * r1CoeffA (9 / 25) 6 * φ * v + r1CoeffA (9 / 25) 7 * v ^ 2 < 0) := by
    intro v hv φ hφ
    obtain ⟨hu₁, hu₂, hw₁, hw₂⟩ := box_sub_nonneg hv hφ
    set u₁ := v - 157 / 200; set u₂ := 419 / 500 - v
    set w₁ := φ - 179 / 500; set w₂ := 19 / 40 - φ
    refine ⟨lt_zero_of_neg_sub_eq (by norm_num : (0 : ℝ) < 1 / 1000) (s :=
        (5107967040 / 474721 : ℝ) * u₂ ^ 2 * w₂ ^ 2 +
        (30534404800 / 1424163) * u₂ ^ 2 * w₁ * w₂ + (14343412000 / 1424163) * u₂ ^ 2 * w₁ ^ 2 +
        (93705415040 / 4272489) * u₁ * u₂ * w₂ ^ 2 +
        (60756050240 / 1424163) * u₁ * u₂ * w₁ * w₂ +
        (83360185600 / 4272489) * u₁ * u₂ * w₁ ^ 2 +
        (136260882560 / 12817467) * u₁ ^ 2 * w₂ ^ 2 +
        (258114304000 / 12817467) * u₁ ^ 2 * w₁ * w₂ +
        (114049596320 / 12817467) * u₁ ^ 2 * w₁ ^ 2) (by positivity) (by
      rw [r1CoeffB_two, r1CoeffB_four, r1CoeffB_five, r1CoeffB_six, r1CoeffB_seven, r1CoeffB_eight]
      simp only [u₁, u₂, w₁, w₂]; ring),
      lt_zero_of_neg_sub_eq (by norm_num : (0 : ℝ) < 1 / 1000) (s :=
        (1280223908 / 1643265 : ℝ) * u₂ ^ 2 * w₂ +
        (250752076 / 328653) * u₂ ^ 2 * w₁ + (12767565632 / 8216325) * u₁ * u₂ * w₂ +
        (2394534088 / 1643265) * u₁ * u₂ * w₁ + (682115632 / 912925) * u₁ ^ 2 * w₂ +
        (608495904 / 912925) * u₁ ^ 2 * w₁) (by positivity) (by
      rw [r1CoeffB_one, r1CoeffB_three, r1CoeffB_four, r1CoeffB_six, r1CoeffB_seven]
      simp only [u₁, u₂, w₁, w₂]; ring),
      lt_zero_of_neg_sub_eq (by norm_num : (0 : ℝ) < 1 / 1000) (s :=
        (1772579207120 / 38452401 : ℝ) * u₂ ^ 2 * w₂ ^ 2 +
        (2443446334720 / 38452401) * u₂ ^ 2 * w₁ * w₂ +
        (802960502000 / 38452401) * u₂ ^ 2 * w₁ ^ 2 +
        (67767737344 / 985959) * u₁ * u₂ * w₂ ^ 2 +
        (83415170144 / 985959) * u₁ * u₂ * w₁ * w₂ +
        (22421452000 / 985959) * u₁ * u₂ * w₁ ^ 2 +
        (907500001216 / 38452401) * u₁ ^ 2 * w₂ ^ 2 +
        (884020204736 / 38452401) * u₁ ^ 2 * w₁ * w₂ +
        (108613577920 / 38452401) * u₁ ^ 2 * w₁ ^ 2) (by positivity) (by
      rw [r1CoeffA_two, r1CoeffA_four, r1CoeffA_five, r1CoeffA_six, r1CoeffA_seven, r1CoeffA_eight]
      simp only [u₁, u₂, w₁, w₂]; ring),
      lt_zero_of_neg_sub_eq (by norm_num : (0 : ℝ) < 1 / 1000) (s :=
        (5236858366 / 1643265 : ℝ) * u₂ ^ 2 * w₂ +
        (1842426286 / 1643265) * u₂ ^ 2 * w₁ + (39891929768 / 8216325) * u₁ * u₂ * w₂ +
        (8939467448 / 8216325) * u₁ * u₂ * w₁ + (5643996632 / 3160125) * u₁ ^ 2 * w₂ +
        (266957432 / 3160125) * u₁ ^ 2 * w₁) (by positivity) (by
      rw [r1CoeffA_one, r1CoeffA_three, r1CoeffA_four, r1CoeffA_six, r1CoeffA_seven]
      simp only [u₁, u₂, w₁, w₂]; ring)⟩
  have haf1_v : ∀ φ ∈ Iφ, AntitoneOn (fun v ↦ mapF1 (9 / 25) v φ) Iv := fun φ hφ ↦
    (strictAntiOn_Icc_of_hasDerivAt_neg (fun v _ ↦ hasDerivAt_mapF1_fst (9 / 25) v φ)
      fun v hv ↦ (hpart v hv φ hφ).1).antitoneOn
  have haf1_p : ∀ v ∈ Iv, AntitoneOn (fun φ ↦ mapF1 (9 / 25) v φ) Iφ := fun v hv ↦
    (strictAntiOn_Icc_of_hasDerivAt_neg (fun φ _ ↦ hasDerivAt_mapF1_snd (9 / 25) v φ)
      fun φ hφ ↦ (hpart v hv φ hφ).2.1).antitoneOn
  have hag1_v : ∀ φ ∈ Iφ, AntitoneOn (fun v ↦ mapG1 (9 / 25) v φ) Iv := fun φ hφ ↦
    (strictAntiOn_Icc_of_hasDerivAt_neg (fun v _ ↦ hasDerivAt_mapG1_fst (9 / 25) v φ)
      fun v hv ↦ (hpart v hv φ hφ).2.2.1).antitoneOn
  have hag1_p : ∀ v ∈ Iv, AntitoneOn (fun φ ↦ mapG1 (9 / 25) v φ) Iφ := fun v hv ↦
    (strictAntiOn_Icc_of_hasDerivAt_neg (fun φ _ ↦ hasDerivAt_mapG1_snd (9 / 25) v φ)
      fun φ hφ ↦ (hpart v hv φ hφ).2.2.2).antitoneOn
  have hantiVL := antitoneOn_auxLowerV_of_antitoneOn (continuous_mapF1 _) (by norm_num) haf1_v
  have hantiVU := antitoneOn_auxUpperV_of_antitoneOn (continuous_mapF1 _) (by norm_num) haf1_v
  have hantiPL := antitoneOn_auxLowerPhi_of_antitoneOn (continuous_mapG1 _) (by norm_num) hag1_p
  have hantiPU := antitoneOn_auxUpperPhi_of_antitoneOn (continuous_mapG1 _) (by norm_num) hag1_p
  have hstepV : wcsStep ξL ξU (157 / 200, 419 / 500) =
      (mapF1 (9 / 25) (419 / 500) (19 / 40), mapF1 (9 / 25) (157 / 200) (179 / 500)) := by
    rw [wcsStep_eq_of_antitoneOn (by norm_num) hantiVL hantiVU]
    exact Prod.ext (auxLowerV_eq_of_antitoneOn (haf1_p _ ⟨by norm_num, le_rfl⟩) (by norm_num))
      (auxUpperV_eq_of_antitoneOn (haf1_p _ ⟨le_rfl, by norm_num⟩) (by norm_num))
  have hstepP : wcsStep ηL ηU (179 / 500, 19 / 40) =
      (mapG1 (9 / 25) (419 / 500) (19 / 40), mapG1 (9 / 25) (157 / 200) (179 / 500)) := by
    rw [wcsStep_eq_of_antitoneOn (by norm_num) hantiPL hantiPU]
    exact Prod.ext (auxLowerPhi_eq_of_antitoneOn (hag1_v _ ⟨by norm_num, le_rfl⟩) (by norm_num))
      (auxUpperPhi_eq_of_antitoneOn (hag1_v _ ⟨le_rfl, by norm_num⟩) (by norm_num))
  refine ⟨fun v hv φ hφ ↦ ?_, hantiVL, hantiVU, hantiPL, hantiPU,
    by rw [hstepV]; dsimp only; rw [mapF1_def]; norm_num,
    by rw [hstepV]; dsimp only; rw [mapF1_def]; norm_num,
    by rw [hstepP]; dsimp only; rw [mapG1_def]; norm_num,
    by rw [hstepP]; dsimp only; rw [mapG1_def]; norm_num⟩
  rw [(hasDerivAt_mapF1_fst (9 / 25) v φ).deriv, (hasDerivAt_mapF1_snd (9 / 25) v φ).deriv,
    (hasDerivAt_mapG1_fst (9 / 25) v φ).deriv, (hasDerivAt_mapG1_snd (9 / 25) v φ).deriv]
  exact hpart v hv φ hφ

/-- Unconditional 2D joint-antitone $2$-cycle, forward invariance, and uniform asymptotic
attraction of `(mapF1 (9 / 25), mapG1 (9 / 25))` on
$[157/200, 419/500] \times [179/500, 19/40]$. -/
theorem wcsLimit_prod_two_cycle_and_attracting_d36 :
    let ξL := auxLowerV (mapF1 (9 / 25)) (179 / 500) (19 / 40)
    let ξU := auxUpperV (mapF1 (9 / 25)) (179 / 500) (19 / 40)
    let ηL := auxLowerPhi (mapG1 (9 / 25)) (157 / 200) (419 / 500)
    let ηU := auxUpperPhi (mapG1 (9 / 25)) (157 / 200) (419 / 500)
    let Lv := wcsLimit ξL ξU (157 / 200, 419 / 500)
    let Lφ := wcsLimit ηL ηU (179 / 500, 19 / 40)
    Lv.2 = ξU Lv.1 ∧ Lv.1 = ξL Lv.2 ∧ altCobweb2nd ξL ξU Lv.1 = Lv.1 ∧
      Lφ.2 = ηU Lφ.1 ∧ Lφ.1 = ηL Lφ.2 ∧ altCobweb2nd ηL ηU Lφ.1 = Lφ.1 ∧
      Set.MapsTo (fun p : ℝ × ℝ ↦ (mapF1 (9 / 25) p.1 p.2, mapG1 (9 / 25) p.1 p.2))
        (Set.Icc Lv.1 Lv.2 ×ˢ Set.Icc Lφ.1 Lφ.2) (Set.Icc Lv.1 Lv.2 ×ˢ Set.Icc Lφ.1 Lφ.2) ∧
      ∀ ε > 0, ∃ K : ℕ, ∀ k ≥ K,
        ∀ p₀ ∈ Set.Icc (157 / 200 : ℝ) (419 / 500) ×ˢ Set.Icc (179 / 500) (19 / 40),
          ((fun p : ℝ × ℝ ↦ (mapF1 (9 / 25) p.1 p.2, mapG1 (9 / 25) p.1 p.2))^[k] p₀) ∈
            Set.Ioo (Lv.1 - ε) (Lv.2 + ε) ×ˢ Set.Ioo (Lφ.1 - ε) (Lφ.2 + ε) := by
  have hp := partials_neg_and_antitone_envelopes_d36
  exact wcsLimit_prod_two_cycle_and_attracting_of_antitoneOn
    (continuous_mapF1 (9 / 25)) (continuous_mapG1 (9 / 25)) (by norm_num) (by norm_num)
    ⟨hp.2.2.2.2.2.1.le, hp.2.2.2.2.2.2.1.le⟩
    ⟨hp.2.2.2.2.2.2.2.1.le, hp.2.2.2.2.2.2.2.2.le⟩
    hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1

end ExpandedRegionsAndBenchmarks

end Papers.arxiv_2404_06291
