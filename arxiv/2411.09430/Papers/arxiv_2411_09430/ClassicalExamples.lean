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

public import Papers.arxiv_2411_09430.ClassicalTopologies
public import Papers.arxiv_2411_09430.LorentzKadecKlee
public import Papers.arxiv_2411_09430.NakanoSequence
public import Papers.arxiv_2411_09430.CesaroSequence

/-!
# Classical Sequence Spaces and Table 2 Characterizations (§2.d & §5.a / Table 2)

Formalization of Examples 2.d.5--2.d.7 (`main.tex` lines 767--815), Example A.2 (`main.tex` lines
2494--2500), and all five rows of Table 2 (`main.tex` lines 2408--2518) of `arXiv:2411.09430`,
re-exporting Lorentz, Nakano, and Cesàro modules (`LorentzKadecKlee`, `NakanoSequence`,
`CesaroSequence`):

- **Row 1 (`ℓ_F`)**: `H(point-wise)` iff `SatisfiesDelta2AtZero F ∧ 1 ≤ youngAtFiniteThreshold F`;
  `halfTruncLinearYoung` separates `H(weak)` from `H(point-wise)`.
- **Row 2 (`ℓ_p`)**: for `1 ≤ p ≤ ∞`, both `H(point-wise)` and `H(weak)` hold iff `p ≠ ∞`.
- **Row 3 (`d(w, p)`)**: Lorentz sequence spaces `LorentzSeqSpace w hw p hp` (`1 ≤ p < ∞`),
  Banach sequence space structure and `H(point-wise) ↔ H(weak) ↔ ¬ Summable w`.
- **Row 4 (`ℓ_{p_n}`)**: Nakano sequence spaces `NakanoSeqSpace p hp` (`1 ≤ p n ≤ ∞`),
  `H(point-wise) ↔ (⨆ n, p n) < ∞`, `H(weak) ↔ (⨆ n, p n) < ∞` when `∀ n, p n < ∞`, and
  `errata_table2_nakano_weak_counterexample` showing `p₀ = ∞, p_{n+1} = 1` satisfies `H(weak)`.
- **Row 5 (`ces_p`)**: triviality `ces_1 = {0}`, Cesàro sequence spaces `CesaroSeqSpace p hp`
  (`1 < p ≤ ∞`), and `H(point-wise) ↔ H(weak) ↔ p ≠ ∞`.
-/

public noncomputable section

namespace Papers.arxiv_2411_09430

open Filter MeasureTheory Metric TopologicalSpace Topology
open Set hiding ext
open scoped ENNReal NNReal

/-! ### 1. Orlicz (`ℓ_F`) and Lebesgue (`ℓ_p`) Characterizations (Table 2, Rows 1--2) -/

private lemma norm_threshold_add_seqSingle_eq_one_ce {F : ℝ≥0 → ℝ≥0∞} (hF : IsYoungFunction F)
    {b c : ℝ≥0} (hb : youngFiniteThreshold F = (b : ℝ≥0∞)) (hsum : F b + F c ≤ 1)
    {i j : ℕ} (hij : i ≠ j) :
    ‖(b : ℝ) • seqSingle ℕ (OrliczSeqSpace F hF) i +
      (c : ℝ) • seqSingle ℕ (OrliczSeqSpace F hF) j‖ = 1 := by
  classical
  let e := seqSingle ℕ (OrliczSeqSpace F hF); let z := (b : ℝ) • e i + (c : ℝ) • e j
  have hzi : z.toFun i = (b : ℝ) := by simp [z, e, hij]
  have hzj : z.toFun j = (c : ℝ) := by simp [z, e, hij.symm]
  refine le_antisymm ((orliczSeqSpace_norm_le_iff_tsum_le_one (x := z) one_pos).mpr <| by
    simp_rw [div_one]; rw [tsum_eq_sum (s := ({i, j} : Finset ℕ)) fun k hk ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [show z.toFun k = 0 from by simp [z, e, hk.1, hk.2], hF.map_zero], Finset.sum_pair hij]
    simpa [hzi, hzj] using hsum) ?_
  by_contra! hlt1; have hb0 : 0 < b := ENNReal.coe_pos.mp (hb ▸ youngFiniteThreshold_pos hF)
  let r : ℝ≥0 := ⟨(‖z‖ + 1) / 2, by positivity⟩
  have hr0 : 0 < r := NNReal.coe_pos.mp (by positivity : 0 < (‖z‖ + 1) / 2)
  have htop : F (‖z.toFun i‖₊ / r) = ∞ := eq_top_of_youngFiniteThreshold_lt
    (hb ▸ ENNReal.coe_lt_coe.mpr (by
      rw [show ‖z.toFun i‖₊ = b by simp [hzi], lt_div_iff₀ hr0]
      exact (mul_lt_mul_of_pos_left (NNReal.coe_lt_one.mp
        (by change (‖z‖ + 1) / 2 < 1; linarith)) hb0).trans_eq (mul_one _)))
  exact ENNReal.one_lt_top.not_ge ((htop ▸ le_tsum (fun k ↦ F (‖z.toFun k‖₊ / r)) i).trans <|
    (orliczSeqSpace_norm_le_iff_tsum_le_one (x := z) hr0).mp (by linarith : ‖z‖ ≤ (‖z‖ + 1) / 2))

/-- **Table 2, Row 1 (`H(point-wise)` for `ℓ_F`)** (`main.tex` lines 2413, 2487):
`OrliczSeqSpace F hF` has `H(point-wise)` iff `SatisfiesDelta2AtZero F` and
`1 ≤ youngAtFiniteThreshold F`. -/
theorem hasAbstractKadecKlee_pointwiseTop_orliczSeqSpace_iff {F : ℝ≥0 → ℝ≥0∞}
    (hF : IsYoungFunction F) :
    HasAbstractKadecKlee (OrliczSeqSpace F hF) (pointwiseTop ℕ (OrliczSeqSpace F hF)) ↔
      SatisfiesDelta2AtZero F ∧ 1 ≤ youngAtFiniteThreshold F := by
  refine ⟨fun hKK ↦ ?_, fun ⟨hΔ2, hb⟩ ↦ hasAbstractKadecKlee_iff.mpr fun _ _ hu hx hpt ↦
    tendsto_of_tendsto_pointwise_orliczSeqSpace hF hΔ2 hb hu hx (tendsto_pointwiseTop_iff.mp hpt)⟩
  refine ⟨(isSeqOrderContinuous_orliczSeqSpace_iff hF).mp
    (isSeqOrderContinuous_of_hasAbstractKadecKlee_of_isPreLebesgue
      (isLinearCoarserTopology_pointwiseTop ℕ _) hKK
      (isPreLebesgueTopology_pointwiseTop ℕ _)), ?_⟩
  by_contra! hb_lt
  lift youngFiniteThreshold F to ℝ≥0 using
    (fun htop ↦ hb_lt.not_ge (youngAtFiniteThreshold_eq_top_of_eq_top hF htop ▸ le_top)) with b hb
  have hFb : F b = youngAtFiniteThreshold F := (youngAtFiniteThreshold_eq_apply hF hb.symm).symm
  obtain ⟨η, hη, hFη⟩ := exists_pos_apply_lt_young hF (tsub_pos_iff_lt.mpr (hFb ▸ hb_lt))
  let e := seqSingle ℕ (OrliczSeqSpace F hF); let x := (b : ℝ) • e 0
  let u (n : ℕ) := x + (η : ℝ) • e (n + 1)
  have hx1 : ‖x‖ = 1 := by
    simpa [x, e] using norm_threshold_add_seqSingle_eq_one_ce hF hb.symm (c := 0)
      (by rw [hF.map_zero, add_zero, hFb]; exact hb_lt.le) zero_ne_one
  have hu1 (n) : ‖u n‖ = 1 := norm_threshold_add_seqSingle_eq_one_ce hF hb.symm
    ((add_le_add le_rfl hFη.le).trans_eq (add_tsub_cancel_of_le (hFb ▸ hb_lt.le)))
    (Nat.succ_ne_zero n).symm
  have hpt : Tendsto u atTop (@nhds _ (pointwiseTop ℕ _) x) := tendsto_pointwiseTop_iff.mpr
    fun k ↦ tendsto_const_nhds.congr' <| eventually_atTop.mpr ⟨k, fun n hn ↦ Eq.symm (by
      change CoeFun.coe (x + (η : ℝ) • e (n + 1)) k = CoeFun.coe x k
      rw [coe_add, coe_smul (η : ℝ), seqSingle_apply_ne (by omega : k ≠ n + 1), mul_zero,
        add_zero])⟩
  have hlim := tendsto_iff_norm_sub_tendsto_zero.mp (hasAbstractKadecKlee_iff.mp hKK hu1 hx1 hpt)
  have hconst (n : ℕ) : ‖u n - x‖ = (η : ℝ) * ‖e 0‖ := by
    rw [show u n - x = (η : ℝ) • e (n + 1) from add_sub_cancel_left x _, norm_smul,
      Real.norm_of_nonneg η.coe_nonneg, norm_seqSingle_orliczSeqSpace_eq hF (n + 1)]
  exact (mul_pos (NNReal.coe_pos.mpr hη) (norm_seqSingle_pos (Γ := ℕ)
    (E := OrliczSeqSpace F hF) 0)).ne'
    (tendsto_nhds_unique (b := 0) tendsto_const_nhds (by simp_rw [hconst] at hlim; exact hlim))

/-- **Example A.2** (`main.tex` lines 2494--2500): `OrliczSeqSpace halfTruncLinearYoung` has
`H(weak)` (indeed the Schur property) while failing `H(point-wise)`. -/
theorem example_A2_pointwise_vs_weak_orlicz :
    NormedSpace.HasKadecKlee ℝ
        (OrliczSeqSpace halfTruncLinearYoung isYoungFunction_halfTruncLinearYoung) ∧
      ¬ HasAbstractKadecKlee
        (OrliczSeqSpace halfTruncLinearYoung isYoungFunction_halfTruncLinearYoung)
        (pointwiseTop ℕ
          (OrliczSeqSpace halfTruncLinearYoung isYoungFunction_halfTruncLinearYoung)) :=
  ⟨hasKadecKlee_halfTruncLinearYoung, fun hKK ↦ by
    have hb := ((hasAbstractKadecKlee_pointwiseTop_orliczSeqSpace_iff
      isYoungFunction_halfTruncLinearYoung).mp hKK).2
    rw [youngAtFiniteThreshold_halfTruncLinearYoung] at hb; norm_num at hb⟩

private lemma not_isSeqOrderContinuous_lp_top_of_eq {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p = ∞) :
    ¬ IsSeqOrderContinuous ℕ (lp (fun _ : ℕ ↦ ℝ) p) := by
  subst hp_top
  refine not_isSeqOrderContinuous_of_subseq (⟨1, one_memℓp_infty⟩ : lp (fun _ : ℕ ↦ ℝ) ∞)
    (fun _ _ h ↦ h) one_pos (fun k ↦ by change 1 ≤ |((fun _ : ℕ ↦ (1 : ℝ)) k)|; simp) fun n ↦ ?_
  have heq : seqSingle ℕ (lp (fun _ : ℕ ↦ ℝ) ∞) n = lp.single ∞ n (1 : ℝ) := by
    classical refine lp.ext (funext fun k ↦ ?_)
    change CoeFun.coe (seqSingle ℕ (lp (fun _ : ℕ ↦ ℝ) ∞) n) k = _
    rw [seqSingle_apply, lp.single_apply, Pi.single_apply]
  rw [heq, lp.norm_single (by simp), norm_one]

/-- **Table 2, Row 2 (`H(point-wise)` for `ℓ_p`)** (`main.tex` lines 2415, 2502--2503):
for `1 ≤ p ≤ ∞`, `lp (fun _ : ℕ ↦ ℝ) p` has `H(point-wise)` iff `p ≠ ∞`. -/
theorem hasAbstractKadecKlee_pointwiseTop_lp_iff {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    HasAbstractKadecKlee (lp (fun _ : ℕ ↦ ℝ) p) (pointwiseTop ℕ (lp (fun _ : ℕ ↦ ℝ) p)) ↔
      p ≠ ∞ :=
  ⟨fun hKK hp_top ↦ not_hasAbstractKadecKlee_pointwise_of_not_oc
    (not_isSeqOrderContinuous_lp_top_of_eq hp_top) hKK,
   fun hp_top ↦ hasAbstractKadecKlee_pointwiseTop_lp ℕ hp_top⟩

/-- **Table 2, Row 2 (`H(weak)` for `ℓ_p`)** (`main.tex` lines 2415, 2502--2503):
for `1 ≤ p ≤ ∞`, `lp (fun _ : ℕ ↦ ℝ) p` has `H(weak)` iff `p ≠ ∞`. -/
theorem hasKadecKlee_lp_iff {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    NormedSpace.HasKadecKlee ℝ (lp (fun _ : ℕ ↦ ℝ) p) ↔ p ≠ ∞ :=
  ⟨fun hKK hp_top ↦ not_hasKadecKlee_of_not_oc (not_isSeqOrderContinuous_lp_top_of_eq hp_top) hKK,
   fun hp_top ↦ hasKadecKlee_of_pointwise (hasAbstractKadecKlee_pointwiseTop_lp ℕ hp_top)⟩

end Papers.arxiv_2411_09430
