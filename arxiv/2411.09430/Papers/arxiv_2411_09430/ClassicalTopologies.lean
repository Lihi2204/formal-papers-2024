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

public import Papers.arxiv_2411_09430.ClassicalWeakTopologies
public import Papers.arxiv_2411_09430.OrliczKadecKlee

import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.InnerProductSpace.l2Space
import TauCeti.Analysis.Normed.Lp.Dual

/-!
# Classical Kadets--Klee Corollaries for Weak Topology (§5.a)

Corollaries 5.a.4--5.a.8 (`main.tex` lines 2115--2181) of `arXiv:2411.09430`, building on
`ClassicalWeakTopologies`: van Dulst--de Valk (Corollary 5.a.4), repaired Corollary 5.a.5 with
genuine-carrier counterexample `errata_cor_5_a_5_2_counterexample` to literal Corollary 5.a.5(2),
Krasowska--Płuciennik (Corollary 5.a.6), Köthe--Bochner `E(X)` (Corollary 5.a.7), and Leonard's
theorem on `ℓ_p(X)` (Corollary 5.a.8).
-/

public noncomputable section

namespace Papers.arxiv_2411_09430

open Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ENNReal NNReal

private lemma lp_hasSum_norm_rpow {Γ : Type*} {p : ℝ≥0∞}
    (hp_pos : 0 < p.toReal) (x : lp (fun _ : Γ ↦ ℝ) p) :
    HasSum (fun γ ↦ ‖x γ‖ ^ p.toReal) (‖x‖ ^ p.toReal) := by
  simpa using lp.hasSum_norm hp_pos x

/-! ### 3. Corollaries 5.a.4--5.a.8 and Erratum Counterexample to Corollary 5.a.5(2) -/

section Corollaries

private lemma lp_one_hasSum_norm {Γ : Type*} (x : lp (fun _ : Γ ↦ ℝ) 1) :
    HasSum (fun γ ↦ ‖x γ‖) ‖x‖ := by
  simpa [ENNReal.toReal_one, Real.rpow_one] using lp_hasSum_norm_rpow (Γ := Γ) one_pos x

private lemma hasKadecKlee_directSumSeq_of_pointwise_and_sm {Γ E : Type*} {X : Γ → Type*}
    [Countable Γ] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [CoeFun E (fun _ ↦ Γ → ℝ)] [IsBanachSequenceSpace Γ E]
    [∀ γ, NormedAddCommGroup (X γ)] [∀ γ, NormedSpace ℝ (X γ)]
    (hKK_pt : HasAbstractKadecKlee E (pointwiseTop Γ E)) (hSM : IsStrictlyMonotone Γ E)
    (hKKX : ∀ γ, NormedSpace.HasKadecKlee ℝ (X γ)) :
    NormedSpace.HasKadecKlee ℝ (DirectSumSeq Γ E X) :=
  hasKadecKlee_directSumSeq_of_pointwise_and_split
    (agreesWithPointwiseOnNonnegSphere_of_hasAbstractKadecKlee_pointwiseTop
      (isLinearCoarserTopology_weakTop E)
      (fun _ _ h ↦ h.mono_right (nhds_mono (weakTop_le_pointwiseTop Γ E))) hKK_pt)
    (hasAbstractKadecKlee_weakTop_iff.mp (hKK_pt.mono (weakTop_le_pointwiseTop Γ E))) hKKX
    (hasSchurStrictMonotoneSplit_iff.mpr fun γ ↦
      .inr ((isStrictlyMonotone_iff_forall (Γ := Γ)).mp hSM γ))

/-- **Corollary 5.a.4 (van Dulst--de Valk 1986)** (`main.tex` lines 2115--2119), general Young
threshold version: if `F` satisfies `δ₂` at zero and `1 ≤ F(b_F)` and every `X_n` has `H(weak)`,
then `(⨁ X_n)_{ℓ_F}` has `H(weak)`. -/
theorem hasKadecKlee_directSumSeq_orlicz_of_one_le_threshold {F : ℝ≥0 → ℝ≥0∞}
    (hF : IsYoungFunction F) (hΔ2 : SatisfiesDelta2AtZero F)
    (hb : 1 ≤ youngAtFiniteThreshold F) {X : ℕ → Type*}
    [∀ n, NormedAddCommGroup (X n)] [∀ n, NormedSpace ℝ (X n)]
    (hKK : ∀ n, NormedSpace.HasKadecKlee ℝ (X n)) :
    NormedSpace.HasKadecKlee ℝ (DirectSumSeq ℕ (OrliczSeqSpace F hF) X) :=
  hasKadecKlee_directSumSeq_of_pointwise_and_sm
    (hasAbstractKadecKlee_iff.mpr fun _ _ hu hx hpt ↦
      tendsto_of_tendsto_pointwise_orliczSeqSpace hF hΔ2 hb hu hx
        (tendsto_pointwiseTop_iff.mp hpt))
    (isStrictlyMonotone_orliczSeqSpace hF hΔ2 hb) hKK

/-- **Corollary 5.a.4 (finite-valued Orlicz function)** (`main.tex` lines 2115--2119). -/
theorem hasKadecKlee_directSumSeq_orlicz_of_finiteValued {F : ℝ≥0 → ℝ≥0∞}
    (hF : IsYoungFunction F) (hfin : ∀ t : ℝ≥0, F t < ∞) (hΔ2 : SatisfiesDelta2AtZero F)
    {X : ℕ → Type*} [∀ n, NormedAddCommGroup (X n)] [∀ n, NormedSpace ℝ (X n)]
    (hKK : ∀ n, NormedSpace.HasKadecKlee ℝ (X n)) :
    NormedSpace.HasKadecKlee ℝ (DirectSumSeq ℕ (OrliczSeqSpace F hF) X) := by
  have hb_top : youngFiniteThreshold F = ∞ := eq_top_iff.mpr <| by
    rw [youngFiniteThreshold_def]
    exact ENNReal.le_of_forall_nnreal_lt fun r _ ↦ le_iSup₂_of_le r (hfin r) le_rfl
  exact hasKadecKlee_directSumSeq_orlicz_of_one_le_threshold hF hΔ2
    (youngAtFiniteThreshold_eq_top_of_eq_top hF hb_top ▸ le_top) hKK

/-- For a Young function `F`, `HasPosRightSlopeAtZero F` holds iff `OrliczSeqSpace F hF` embeds
into `ℓ₁`, connecting `HasPosRightSlopeAtZero F` to `ℓ_F = ℓ₁` (`main.tex` lines 505--506). -/
theorem hasPosRightSlopeAtZero_iff_forall_summable {F : ℝ≥0 → ℝ≥0∞} (hF : IsYoungFunction F) :
    HasPosRightSlopeAtZero F ↔ ∀ x : OrliczSeqSpace F hF, Summable (fun n ↦ |x n|) := by
  refine ⟨fun hs x ↦ ?_, fun hall ↦ ?_⟩
  · simpa [orliczSeqSpaceEquivLpOne_apply, Real.rpow_one, Real.norm_eq_abs] using
      ((lp.memℓp (orliczSeqSpaceEquivLpOne hF hs x)).summable one_pos)
  · by_contra hnot; rw [hasPosRightSlopeAtZero_iff] at hnot; push Not at hnot
    choose t ht_le ht_lt using fun n : ℕ ↦ hnot ((1 / 2 : ℝ≥0) ^ (n + 1))
      (pow_pos (by norm_num) _) ((1 / 2 : ℝ≥0) ^ (n + 1)) (pow_pos (by norm_num) _)
    have ht0 : ∀ n, 0 < t n := fun n ↦ pos_iff_ne_zero.mpr fun h0 ↦ by
      have := ht_lt n; simp [h0, hF.map_zero] at this
    choose m _ hm_ge hm_le using fun n ↦
      exists_nat_mul_mem_Icc (ht0 n) ((ht_le n).trans (pow_le_one₀ zero_le (by norm_num)))
    let emb (i : Σ n : ℕ, Fin (m n)) : ℕ := Nat.pair i.1 i.2.1
    have hmod_lt : (∑' n, (m n : ℝ≥0∞) * F (t n)) < ∞ := by
      refine lt_of_le_of_lt (tsum_le_tsum fun n ↦ ?_)
        (by rw [ENNReal.tsum_geometric (r := (1 / 2 : ℝ≥0∞))]; norm_num)
      calc (m n : ℝ≥0∞) * F (t n)
          ≤ (m n : ℝ≥0∞) * (((1 / 2 : ℝ≥0) ^ (n + 1) * t n : ℝ≥0) : ℝ≥0∞) :=
            mul_le_mul_of_nonneg_left (ht_lt n).le zero_le
        _ = (((m n : ℝ≥0) * t n : ℝ≥0) : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ (n + 1) := by
            rw [← ENNReal.coe_natCast, ENNReal.coe_mul, ENNReal.coe_mul, ENNReal.coe_pow,
              one_div, ENNReal.coe_inv two_ne_zero, ENNReal.coe_ofNat, ← one_div]; ring
        _ ≤ ((2 : ℝ≥0) : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ (n + 1) :=
            mul_le_mul_of_nonneg_right (ENNReal.coe_le_coe.mpr (by simpa using hm_le n)) zero_le
        _ = (1 / 2 : ℝ≥0∞) ^ n := by
            rw [ENNReal.coe_ofNat, pow_succ, mul_comm (2 : ℝ≥0∞), mul_assoc, one_div,
              ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one]
    obtain ⟨y, hy_emb, _⟩ := exists_block_orliczSeqSpace hF sigmaFinPair_injective hmod_lt
    have hrow : Summable (fun n : ℕ ↦ (m n : ℝ) * (t n : ℝ)) :=
      summable_of_sum_le (c := ∑' k, |y k|) (fun _ ↦ by positivity) fun s ↦ by
        let s' : Finset (Σ n : ℕ, Fin (m n)) := s.sigma fun _ ↦ Finset.univ
        calc ∑ n ∈ s, (m n : ℝ) * (t n : ℝ)
            = ∑ i ∈ s', |y (emb i)| := by
              dsimp [s']; rw [Finset.sum_sigma]
              refine Finset.sum_congr rfl fun n _ ↦ ?_
              symm; trans ∑ _j : Fin (m n), (t n : ℝ)
              · exact Finset.sum_congr rfl fun j _ ↦ by
                  simp [emb, hy_emb ⟨n, j⟩, abs_of_nonneg (t n).coe_nonneg]
              · simp [Finset.sum_const, nsmul_eq_mul]
          _ = ∑ k ∈ s'.image emb, |y k| := (Finset.sum_image (f := fun k ↦ |y k|)
              (fun _ _ _ _ h ↦ sigmaFinPair_injective h)).symm
          _ ≤ ∑' k, |y k| := (hall y).sum_le_tsum _ fun _ _ ↦ abs_nonneg _
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hrow.tendsto_atTop_zero (1 / 2 : ℝ) (by norm_num)
    have hlt := hN N le_rfl; rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
    linarith [show (1 : ℝ) ≤ (m N : ℝ) * (t N : ℝ) from mod_cast hm_ge N]

private lemma norm_threshold_add_seqSingle_eq_one_ct {F : ℝ≥0 → ℝ≥0∞} (hF : IsYoungFunction F)
    {b c : ℝ≥0} (hb : youngFiniteThreshold F = (b : ℝ≥0∞)) (hsum : F b + F c ≤ 1)
    {i j : ℕ} (hij : i ≠ j) :
    ‖(b : ℝ) • seqSingle ℕ (OrliczSeqSpace F hF) i +
      (c : ℝ) • seqSingle ℕ (OrliczSeqSpace F hF) j‖ = 1 := by
  let e := seqSingle ℕ (OrliczSeqSpace F hF)
  let z : OrliczSeqSpace F hF := (b : ℝ) • e i + (c : ℝ) • e j
  have hzi : z.toFun i = (b : ℝ) := by classical simp [z, e, hij]
  have hzj : z.toFun j = (c : ℝ) := by classical simp [z, e, hij.symm]
  have hle1 : ‖z‖ ≤ 1 := (orliczSeqSpace_norm_le_iff_tsum_le_one (x := z) one_pos).mpr <| by
    classical simp_rw [div_one]; rw [tsum_eq_sum (s := ({i, j} : Finset ℕ)) fun k hk ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [show z.toFun k = 0 from by simp [z, e, hk.1, hk.2], hF.map_zero], Finset.sum_pair hij]
    simpa [hzi, hzj] using hsum
  refine le_antisymm hle1 ?_; by_contra! hlt1
  have hb0 : 0 < b := ENNReal.coe_pos.mp (hb ▸ youngFiniteThreshold_pos hF)
  let r : ℝ≥0 := ⟨(‖z‖ + 1) / 2, by positivity⟩
  have hr0 : 0 < r := NNReal.coe_pos.mp (by positivity : 0 < (‖z‖ + 1) / 2)
  have hr1 : r < 1 := NNReal.coe_lt_one.mp (by change (‖z‖ + 1) / 2 < 1; linarith)
  have htop : F (‖z.toFun i‖₊ / r) = ∞ := eq_top_of_youngFiniteThreshold_lt
    (hb ▸ ENNReal.coe_lt_coe.mpr (by
      rw [show ‖z.toFun i‖₊ = b by simp [hzi], lt_div_iff₀ hr0]
      simpa using mul_lt_mul_of_pos_left hr1 hb0))
  exact ENNReal.one_lt_top.not_ge ((htop ▸ le_tsum (fun k ↦ F (‖z.toFun k‖₊ / r)) i).trans <|
    (orliczSeqSpace_norm_le_iff_tsum_le_one (x := z) hr0).mp (by linarith : ‖z‖ ≤ (‖z‖ + 1) / 2))

/-- When `youngAtFiniteThreshold F < 1`, `OrliczSeqSpace F hF` fails `SM(n)` at every `n : ℕ`. -/
theorem not_isStrictlyMonotoneAt_of_youngAtFiniteThreshold_lt_one {F : ℝ≥0 → ℝ≥0∞}
    (hF : IsYoungFunction F) (hb_lt : youngAtFiniteThreshold F < 1) (n : ℕ) :
    ¬ IsStrictlyMonotoneAt ℕ (OrliczSeqSpace F hF) n := by
  lift youngFiniteThreshold F to ℝ≥0 using
    (fun htop ↦ hb_lt.not_ge (youngAtFiniteThreshold_eq_top_of_eq_top hF htop ▸ le_top))
    with b hb_eq
  have hFb : F b = youngAtFiniteThreshold F :=
    (youngAtFiniteThreshold_eq_apply hF hb_eq.symm).symm
  obtain ⟨η, hη, hFη_lt⟩ := exists_pos_apply_lt_young hF (tsub_pos_iff_lt.mpr (hFb ▸ hb_lt))
  let e := seqSingle ℕ (OrliczSeqSpace F hF)
  let x : OrliczSeqSpace F hF := (b : ℝ) • e (n + 1)
  let y : OrliczSeqSpace F hF := x + (η : ℝ) • e n
  have hx1 : ‖x‖ = 1 := by
    simpa [x, e] using norm_threshold_add_seqSingle_eq_one_ct hF hb_eq.symm (c := 0)
      (by rw [hF.map_zero, add_zero, hFb]; exact hb_lt.le) (i := n + 1) (j := n)
      (Nat.succ_ne_self n)
  have hy1 : ‖y‖ = 1 := norm_threshold_add_seqSingle_eq_one_ct hF hb_eq.symm (i := n + 1) (j := n)
    ((add_le_add le_rfl hFη_lt.le).trans_eq (add_tsub_cancel_of_le (hFb ▸ hb_lt.le)))
    (Nat.succ_ne_self n)
  rw [isStrictlyMonotoneAt_iff_zero]; push Not; classical
  exact ⟨x, y,
    isSeqNonneg_iff.mpr fun _ ↦ by dsimp [x, e]; rw [coe_smul, seqSingle_apply]; split_ifs <;>
      positivity,
    isSeqNonneg_iff.mpr fun _ ↦ by
      dsimp [y, x, e]; rw [coe_add, coe_smul, coe_smul, seqSingle_apply, seqSingle_apply]
      split_ifs <;> positivity,
    fun k hk ↦ by simp [y, e, seqSingle_apply, hk], by simp [x, e, seqSingle_apply],
    by simpa [y, x, e, seqSingle_apply] using hη, (hy1.trans hx1.symm).le⟩

private noncomputable def directSumOrliczEquivLpOne {F : ℝ≥0 → ℝ≥0∞} (hF : IsYoungFunction F)
    (hs : HasPosRightSlopeAtZero F) (X : ℕ → Type*) [∀ n, NormedAddCommGroup (X n)]
    [∀ n, NormedSpace ℝ (X n)] :
    DirectSumSeq ℕ (OrliczSeqSpace F hF) X ≃L[ℝ] DirectSumSeq ℕ (lp (fun _ : ℕ ↦ ℝ) 1) X := by
  let e := orliczSeqSpaceEquivLpOne hF hs
  let lin : DirectSumSeq ℕ (OrliczSeqSpace F hF) X ≃ₗ[ℝ]
      DirectSumSeq ℕ (lp (fun _ : ℕ ↦ ℝ) 1) X :=
    { toFun := fun x ↦ ⟨x.toFun, e (normProfile x), fun n ↦
        (orliczSeqSpaceEquivLpOne_apply hF hs (normProfile x) n).trans (normProfile_apply x n)⟩
      invFun := fun y ↦ ⟨y.toFun, e.symm (normProfile y), fun n ↦
        (orliczSeqSpaceEquivLpOne_symm_apply hF hs (normProfile y) n).trans
          (normProfile_apply y n)⟩
      left_inv := fun _ ↦ DirectSumSeq.ext rfl, right_inv := fun _ ↦ DirectSumSeq.ext rfl
      map_add' := fun _ _ ↦ DirectSumSeq.ext rfl
      map_smul' := fun _ _ ↦ DirectSumSeq.ext (funext fun _ ↦ rfl) }
  refine { lin with
    continuous_toFun := (lin.toLinearMap.mkContinuous ‖e.toContinuousLinearMap‖ fun x ↦ by
      have hp : normProfile (lin x) = e (normProfile x) := IsBanachSequenceSpace.ext (Γ := ℕ) _ _
        fun n ↦ (normProfile_apply (lin x) n).trans
          ((orliczSeqSpaceEquivLpOne_apply hF hs (normProfile x) n).trans
            (normProfile_apply x n)).symm
      change ‖lin x‖ ≤ _; rw [DirectSumSeq.norm_def, hp, DirectSumSeq.norm_def]
      exact e.toContinuousLinearMap.le_opNorm (normProfile x)).continuous
    continuous_invFun := (lin.symm.toLinearMap.mkContinuous ‖e.symm.toContinuousLinearMap‖
      fun y ↦ by
        have hp : normProfile (lin.symm y) = e.symm (normProfile y) :=
          IsBanachSequenceSpace.ext (Γ := ℕ) _ _ fun n ↦ (normProfile_apply (lin.symm y) n).trans
            ((orliczSeqSpaceEquivLpOne_symm_apply hF hs (normProfile y) n).trans
              (normProfile_apply y n)).symm
        change ‖lin.symm y‖ ≤ _; rw [DirectSumSeq.norm_def, hp, DirectSumSeq.norm_def]
        exact e.symm.toContinuousLinearMap.le_opNorm (normProfile y)).continuous }

private lemma hasAbstractSchur_of_continuousLinearEquiv {A B : Type*} [SeminormedAddCommGroup A]
    [NormedSpace ℝ A] [SeminormedAddCommGroup B] [NormedSpace ℝ B]
    (e : A ≃L[ℝ] B) (hS : HasAbstractSchur B (weakTop B)) : HasAbstractSchur A (weakTop A) :=
  hasAbstractSchur_iff.mpr fun _ x hu ↦ by
    have hwB := isSeqContinuousWRT_iff.mp
      (isSeqContinuousWRT_weakTop_of_continuousLinearMap (e : A →L[ℝ] B)) hu
    let _ : TopologicalSpace A := UniformSpace.toTopologicalSpace
    let _ : TopologicalSpace B := UniformSpace.toTopologicalSpace
    simpa [Function.comp_def] using
      (e.symm.continuous.tendsto (e x)).comp (hasAbstractSchur_iff.mp hS hwB)

private lemma hasAbstractSchur_directSumSeq_lp_one (X : ℕ → Type*) [∀ n, NormedAddCommGroup (X n)]
    [∀ n, NormedSpace ℝ (X n)] (hS : ∀ n, HasAbstractSchur (X n) (weakTop (X n))) :
    HasAbstractSchur (DirectSumSeq ℕ (lp (fun _ : ℕ ↦ ℝ) 1) X)
      (weakTop (DirectSumSeq ℕ (lp (fun _ : ℕ ↦ ℝ) 1) X)) :=
  hasAbstractSchur_iff.mpr fun u x hu ↦ by
    classical
    let v : ℕ → DirectSumSeq ℕ (lp (fun _ : ℕ ↦ ℝ) 1) X := fun n ↦ u n - x
    have hv_wk : Tendsto v atTop (@nhds _ (weakTop _) 0) := by
      simpa [v] using (isLinearCoarserTopology_weakTop _).tendsto_sub hu
        (IsLinearCoarserTopology.tendsto_const x)
    suffices hv0 : Tendsto v atTop (@nhds _ UniformSpace.toTopologicalSpace 0) by
      let _ : TopologicalSpace (DirectSumSeq ℕ (lp (fun _ : ℕ ↦ ℝ) 1) X) :=
        UniformSpace.toTopologicalSpace
      simpa [v] using hv0.add (tendsto_const_nhds (x := x))
    have hsum_v (m) : HasSum (fun n ↦ ‖v m n‖) ‖v m‖ := by
      have h := lp_one_hasSum_norm (normProfile (v m)); rw [norm_normProfile] at h
      convert h using 1; ext n; rw [← norm_norm (v m n)]
      exact congrArg norm (normProfile_apply (v m) n).symm
    by_contra hnt; rw [Metric.tendsto_atTop] at hnt; push Not at hnt; obtain ⟨ε, hε, hbad⟩ := hnt
    have hstep_ex : ∀ p : ℕ × ℕ, ∃ q : ℕ × ℕ, p.1 < q.1 ∧ p.2 < q.2 ∧ ε ≤ ‖v q.1‖ ∧
        ∑ n ∈ Finset.range p.2, ‖v q.1 n‖ < ε / 5 ∧
        ‖v q.1‖ - ∑ n ∈ Finset.range q.2, ‖v q.1 n‖ < ε / 5 := fun ⟨k₀, M₀⟩ ↦ by
      have hfin : Tendsto (fun m ↦ ∑ n ∈ Finset.range M₀, ‖v m n‖) atTop (𝓝 0) := by
        rw [show (0 : ℝ) = ∑ _ ∈ Finset.range M₀, 0 from Finset.sum_const_zero.symm]
        exact tendsto_sum_finset (Finset.range M₀) fun n _ ↦ by
          let _ : TopologicalSpace (X n) := UniformSpace.toTopologicalSpace
          simpa [coordProj_apply] using (hasAbstractSchur_iff.mp (hS n) (isSeqContinuousWRT_iff.mp
            (isSeqContinuousWRT_weakTop_of_continuousLinearMap (coordProj n)) hv_wk)).norm
      obtain ⟨m₀, hm₀⟩ := Metric.tendsto_atTop.mp hfin (ε / 5) (by linarith)
      obtain ⟨k, hk_ge, hk_bd⟩ := hbad (max (k₀ + 1) m₀); rw [dist_zero_right] at hk_bd
      have hk_fin : ∑ n ∈ Finset.range M₀, ‖v k n‖ < ε / 5 := by
        simpa [Real.dist_eq, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)] using
          hm₀ k ((le_max_right _ _).trans hk_ge)
      obtain ⟨M₁, hM₁⟩ := Metric.tendsto_atTop.mp (hsum_v k).tendsto_sum_nat (ε / 5) (by linarith)
      let M' := max (M₀ + 1) M₁
      have hsum_le : ∑ n ∈ Finset.range M', ‖v k n‖ ≤ ‖v k‖ :=
        ((hsum_v k).summable.sum_le_tsum (Finset.range M') fun _ _ ↦ norm_nonneg _).trans_eq
          (hsum_v k).tsum_eq
      have htail_lt : ‖v k‖ - ∑ n ∈ Finset.range M', ‖v k n‖ < ε / 5 := by
        have hd := hM₁ M' (le_max_right _ _)
        rwa [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hsum_le)] at hd
      exact ⟨⟨k, M'⟩, lt_of_lt_of_le (Nat.lt_succ_self k₀) ((le_max_left _ _).trans hk_ge),
        lt_of_lt_of_le (Nat.lt_succ_self M₀) (le_max_left _ _), hk_bd, hk_fin, htail_lt⟩
    choose step hstep_k hstep_M hstep_norm hstep_fin hstep_tail using hstep_ex
    let seq : ℕ → ℕ × ℕ := Nat.rec (step (0, 0)) fun _ p ↦ step p
    let k (j : ℕ) : ℕ := (seq j).1; let M : ℕ → ℕ | 0 => 0 | j + 1 => (seq j).2
    have hk_mono : StrictMono k := strictMono_nat_of_lt_succ fun j ↦ hstep_k (seq j)
    have hM_mono : StrictMono M := strictMono_nat_of_lt_succ
      fun | 0 => hstep_M (0, 0) | j + 1 => hstep_M (seq j)
    have hvk_ge : ∀ j, ε ≤ ‖v (k j)‖ | 0 => hstep_norm (0, 0) | j + 1 => hstep_norm (seq j)
    have hvk_fin : ∀ j, ∑ n ∈ Finset.range (M j), ‖v (k j) n‖ < ε / 5
      | 0 => by simp [M]; linarith | j + 1 => hstep_fin (seq j)
    have hvk_tail : ∀ j, ‖v (k j)‖ - ∑ n ∈ Finset.range (M (j + 1)), ‖v (k j) n‖ < ε / 5
      | 0 => hstep_tail (0, 0) | j + 1 => hstep_tail (seq j)
    have hj_ex (n : ℕ) : ∃ j, n < M (j + 1) :=
      ⟨n, lt_of_lt_of_le (Nat.lt_succ_self n) (hM_mono.id_le (n + 1))⟩
    let block (n : ℕ) : ℕ := Nat.find (hj_ex n)
    have hblock_mem (n) : M (block n) ≤ n ∧ n < M (block n + 1) :=
      ⟨by cases h : block n with
        | zero => simp [M]
        | succ j' => exact not_lt.mp (Nat.find_min (hj_ex n) (show j' < block n by rw [h]; omega)),
       Nat.find_spec (hj_ex n)⟩
    have hblock_eq {j n} (h1 : M j ≤ n) (h2 : n < M (j + 1)) : block n = j :=
      le_antisymm (not_lt.mp fun hlt ↦ h2.not_ge ((hM_mono.monotone hlt).trans (hblock_mem n).1))
        (not_lt.mp fun hlt ↦ h1.not_gt ((hblock_mem n).2.trans_le (hM_mono.monotone hlt)))
    choose g hg1 hgv using fun n : ℕ ↦
      if h0 : v (k (block n)) n = 0 then (⟨0, by simp, by simp [h0]⟩ : ∃ g : StrongDual ℝ (X n),
          ‖g‖ ≤ 1 ∧ g (v (k (block n)) n) = ‖v (k (block n)) n‖)
      else let ⟨g, hg1, hgv⟩ := exists_dual_vector ℝ (v (k (block n)) n) (norm_ne_zero_iff.mpr h0)
        ⟨g, hg1.le, hgv⟩
    let kd : KotheDual ℕ (lp (fun _ : ℕ ↦ ℝ) 1) := ⟨fun n ↦ ‖g n‖, fun y ↦
      Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun n ↦ by
        rw [abs_mul, abs_of_nonneg (norm_nonneg _)]
        exact mul_le_of_le_one_left (abs_nonneg _) (hg1 n))
        ((lp_one_hasSum_norm y).summable.congr fun n ↦ Real.norm_eq_abs _)⟩
    let Ψ := directSumDualPairing (⟨g, kd, fun _ ↦ rfl⟩ :
      DirectSumSeq ℕ (KotheDual ℕ (lp (fun _ : ℕ ↦ ℝ) 1)) (fun n ↦ StrongDual ℝ (X n)))
    have hΨ_lim : Tendsto (fun j ↦ Ψ (v (k j))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, map_zero] using
        (tendsto_weakTop_iff_forall_dual.mp hv_wk Ψ).comp hk_mono.tendsto_atTop
    have hΨ_gt (j) : ε / 5 < Ψ (v (k j)) := by
      let I := Finset.Ico (M j) (M (j + 1)); let P : ℕ → Prop := fun n ↦ n ∈ (I : Set ℕ)ᶜ
      have hsum_d := summable_apply_dual (v (k j)) ⟨g, kd, fun _ ↦ rfl⟩
      have hsum_n := (hsum_v (k j)).summable; have hsum_vk := (hsum_v (k j)).tsum_eq
      have hI_split := Finset.sum_range_add_sum_Ico (fun n ↦ ‖v (k j) n‖)
        (hM_mono.monotone (Nat.le_succ j))
      have hs := hsum_n.sum_add_tsum_compl (s := I); rw [hsum_vk] at hs
      have hI_compl : ∑' n : Subtype P, ‖v (k j) n.1‖ < 2 * ε / 5 := by
        linarith [hvk_fin j, hvk_tail j]
      have hI_mid : ∑ n ∈ I, g n (v (k j) n) = ∑ n ∈ I, ‖v (k j) n‖ := Finset.sum_congr rfl
        fun n hn ↦ by rw [Finset.mem_Ico] at hn; simpa [hblock_eq hn.1 hn.2] using hgv n
      have hI_tail :
          |∑' n : Subtype P, g n.1 (v (k j) n.1)| ≤ ∑' n : Subtype P, ‖v (k j) n.1‖ := by
        simpa [Real.norm_eq_abs] using (norm_tsum_le_tsum_norm (hsum_d.subtype P).norm).trans <|
          Summable.tsum_le_tsum (fun n ↦ ((g n.1).le_opNorm _).trans
            (mul_le_of_le_one_left (norm_nonneg _) (hg1 n.1)))
            (hsum_d.subtype P).norm (hsum_n.subtype P)
      rw [directSumDualPairing_apply, ← hsum_d.sum_add_tsum_compl (s := I), hI_mid]
      linarith [(abs_le.mp (hI_tail.trans hI_compl.le)).1, hvk_ge j]
    obtain ⟨J, hJ⟩ := Metric.tendsto_atTop.mp hΨ_lim (ε / 5) (by linarith)
    have hd := hJ J le_rfl; rw [Real.dist_eq, sub_zero] at hd
    exact ((le_abs_self _).trans_lt hd).not_ge (hΨ_gt J).le

/-- When `HasPosRightSlopeAtZero F` (so `ℓ_F = ℓ₁` up to equivalent norms) and every `X_n` has
the weak Schur property, `(⨁ X_n)_{ℓ_F}` has the weak Schur property. -/
theorem hasAbstractSchur_directSumSeq_orlicz_of_hasPosRightSlopeAtZero {F : ℝ≥0 → ℝ≥0∞}
    (hF : IsYoungFunction F) (hs : HasPosRightSlopeAtZero F) (X : ℕ → Type*)
    [∀ n, NormedAddCommGroup (X n)] [∀ n, NormedSpace ℝ (X n)]
    (hS : ∀ n, HasAbstractSchur (X n) (weakTop (X n))) :
    HasAbstractSchur (DirectSumSeq ℕ (OrliczSeqSpace F hF) X)
      (weakTop (DirectSumSeq ℕ (OrliczSeqSpace F hF) X)) :=
  hasAbstractSchur_of_continuousLinearEquiv (directSumOrliczEquivLpOne hF hs X)
    (hasAbstractSchur_directSumSeq_lp_one X hS)

/-- Unified repaired **Corollary 5.a.5** (`main.tex` lines 2123--2133): `(⨁ X_n)_{ℓ_F}` has
`H(weak)` iff all `X_n` have `H(weak)`, `F ∈ δ₂`, and either `1 ≤ F(b_F)` or
(`HasPosRightSlopeAtZero F` and every `X_n` has the weak Schur property). -/
theorem hasKadecKlee_directSumSeq_orlicz_iff {F : ℝ≥0 → ℝ≥0∞} (hF : IsYoungFunction F)
    {X : ℕ → Type*} [∀ n, NormedAddCommGroup (X n)] [∀ n, NormedSpace ℝ (X n)]
    [∀ n, Nontrivial (X n)] :
    NormedSpace.HasKadecKlee ℝ (DirectSumSeq ℕ (OrliczSeqSpace F hF) X) ↔
      (∀ n, NormedSpace.HasKadecKlee ℝ (X n)) ∧ SatisfiesDelta2AtZero F ∧
        (1 ≤ youngAtFiniteThreshold F ∨
          (HasPosRightSlopeAtZero F ∧ ∀ n, HasAbstractSchur (X n) (weakTop (X n)))) := by
  refine ⟨fun hKK ↦ ?_, fun ⟨hKKX, hΔ2, hcond⟩ ↦ ?_⟩
  · have hres := hereditary_of_hasAbstractKadecKlee (fun n ↦ isLinearCoarserTopology_weakTop (X n))
      (isDirectSumCompatible_weakTop ℕ (OrliczSeqSpace F hF) X)
      (hasAbstractKadecKlee_weakTop_iff.mpr hKK)
    have hE := (hasKadecKlee_orliczSeqSpace_iff hF).mp
      (hasAbstractKadecKlee_weakTop_iff.mp hres.1.2)
    refine ⟨fun n ↦ hasAbstractKadecKlee_weakTop_iff.mp (hres.1.1 n), hE.1, ?_⟩
    rcases le_or_gt 1 (youngAtFiniteThreshold F) with hb_ge | hb_lt
    · exact .inl hb_ge
    · refine .inr ⟨hE.2.resolve_right hb_lt.not_ge, fun n ↦
        (hasSchurStrictMonotoneSplit_iff.mp hres.2 n).resolve_right
          (not_isStrictlyMonotoneAt_of_youngAtFiniteThreshold_lt_one hF hb_lt n)⟩
  · rcases hcond with hb | ⟨hs, hS⟩
    · exact hasKadecKlee_directSumSeq_orlicz_of_one_le_threshold hF hΔ2 hb hKKX
    · exact hasAbstractKadecKlee_weakTop_iff.mp <| hasAbstractKadecKlee_of_hasAbstractSchur
        (hasAbstractSchur_directSumSeq_orlicz_of_hasPosRightSlopeAtZero hF hs X hS)

/-- **Corollary 5.a.5(1)** (`main.tex` lines 2126--2129): when `¬ HasPosRightSlopeAtZero F`
(so `ℓ_F ≠ ℓ₁`), `(⨁ X_n)_{ℓ_F}` has `H(weak)` iff all `X_n` have `H(weak)`, `F ∈ δ₂`, and
`1 ≤ F(b_F)`. -/
theorem hasKadecKlee_directSumSeq_orlicz_iff_of_not_posRightSlope {F : ℝ≥0 → ℝ≥0∞}
    (hF : IsYoungFunction F) (hns : ¬ HasPosRightSlopeAtZero F) {X : ℕ → Type*}
    [∀ n, NormedAddCommGroup (X n)] [∀ n, NormedSpace ℝ (X n)] [∀ n, Nontrivial (X n)] :
    NormedSpace.HasKadecKlee ℝ (DirectSumSeq ℕ (OrliczSeqSpace F hF) X) ↔
      (∀ n, NormedSpace.HasKadecKlee ℝ (X n)) ∧ SatisfiesDelta2AtZero F ∧
        1 ≤ youngAtFiniteThreshold F := by
  rw [hasKadecKlee_directSumSeq_orlicz_iff hF]
  exact ⟨fun ⟨hX, hΔ, h⟩ ↦ ⟨hX, hΔ, h.resolve_right fun ⟨hs, _⟩ ↦ hns hs⟩,
    fun ⟨hX, hΔ, hb⟩ ↦ ⟨hX, hΔ, .inl hb⟩⟩

/-- **Repaired Corollary 5.a.5(2)** (`main.tex` lines 2130--2132): under
`HasPosRightSlopeAtZero F` (i.e. `ℓ_F = ℓ₁` with equivalent norms) together with `1 ≤ F(b_F)`
(equivalently `SM`), `(⨁ X_n)_{ℓ_F}` has `H(weak)` iff every `X_n` has `H(weak)`. -/
theorem hasKadecKlee_directSumSeq_orlicz_iff_of_posRightSlope_of_one_le {F : ℝ≥0 → ℝ≥0∞}
    (hF : IsYoungFunction F) (hs : HasPosRightSlopeAtZero F)
    (hb : 1 ≤ youngAtFiniteThreshold F) {X : ℕ → Type*} [∀ n, NormedAddCommGroup (X n)]
    [∀ n, NormedSpace ℝ (X n)] [∀ n, Nontrivial (X n)] :
    NormedSpace.HasKadecKlee ℝ (DirectSumSeq ℕ (OrliczSeqSpace F hF) X) ↔
      ∀ n, NormedSpace.HasKadecKlee ℝ (X n) := by
  rw [hasKadecKlee_directSumSeq_orlicz_iff hF]
  exact ⟨fun ⟨hX, _⟩ ↦ hX, fun hX ↦ ⟨hX, hs.satisfiesDelta2AtZero hF, .inl hb⟩⟩

/-- Real `ℓ²` fails the weak Schur property (`HasAbstractSchur`). -/
theorem not_hasAbstractSchur_weakTop_lp_two :
    ¬ HasAbstractSchur (lp (fun _ : ℕ ↦ ℝ) 2) (weakTop (lp (fun _ : ℕ ↦ ℝ) 2)) := by
  intro hS; let u : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 := fun n ↦ lp.single 2 n (1 : ℝ)
  have huw : Tendsto u atTop (@nhds _ (weakTop _) 0) := by
    rw [tendsto_weakTop_iff_forall_dual]; intro g; rw [map_zero]
    have hsum : Summable (fun n : ℕ ↦ ‖g (lp.single 2 n 1)‖ ^ (2 : ℝ)) :=
      summable_of_sum_le (fun _ ↦ by positivity) fun s ↦ by
        simpa using g.sum_norm_lp_single_rpow_le (p := 2) (q := 2) (by simp) s
    have hsq := (Real.continuous_sqrt.tendsto 0).comp hsum.tendsto_atTop_zero
    rw [Real.sqrt_zero] at hsq
    exact tendsto_zero_iff_norm_tendsto_zero.mpr <| hsq.congr fun n ↦ by
      rw [Function.comp_apply, Real.rpow_two, Real.sqrt_sq (norm_nonneg _)]
  let _ : TopologicalSpace (lp (fun _ : ℕ ↦ ℝ) 2) := UniformSpace.toTopologicalSpace
  have h1 : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 0) :=
    (tendsto_zero_iff_norm_tendsto_zero.mp (hasAbstractSchur_iff.mp hS huw)).congr
      fun n ↦ by simp [u]
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h1)

/-- **Erratum counterexample to literal Corollary 5.a.5(2)** (`main.tex` lines 2130--2132):
`ℓ_F := OrliczSeqSpace halfTruncLinearYoung` equals `ℓ₁` as a sequence space with equivalent
norms (`Φ x n = x n`), and `X_n := ℓ²` has `H(weak)`, yet `(⨁_n ℓ²)_{ℓ_F}` fails `H(weak)`. -/
theorem errata_cor_5_a_5_2_counterexample :
    (∃ Φ : OrliczSeqSpace halfTruncLinearYoung isYoungFunction_halfTruncLinearYoung ≃L[ℝ]
        lp (fun _ : ℕ ↦ ℝ) 1, ∀ x n, Φ x n = x n) ∧
      (∀ _ : ℕ, NormedSpace.HasKadecKlee ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) ∧
      ¬ NormedSpace.HasKadecKlee ℝ (DirectSumSeq ℕ
        (OrliczSeqSpace halfTruncLinearYoung isYoungFunction_halfTruncLinearYoung)
        (fun _ : ℕ ↦ lp (fun _ : ℕ ↦ ℝ) 2)) := by
  have hnt : ∀ _ : ℕ, Nontrivial (lp (fun _ : ℕ ↦ ℝ) 2) := fun _ ↦ ⟨⟨lp.single 2 0 (1 : ℝ), 0,
    fun h ↦ (one_ne_zero : (1 : ℝ) ≠ 0)
      (by simpa using congrArg (fun f : lp (fun _ : ℕ ↦ ℝ) 2 ↦ f 0) h)⟩⟩
  refine ⟨⟨orliczSeqSpaceEquivLpOne isYoungFunction_halfTruncLinearYoung
      hasPosRightSlopeAtZero_halfTruncLinearYoung,
      fun x n ↦ orliczSeqSpaceEquivLpOne_apply _ _ x n⟩, fun _ ↦ inferInstance, fun hKK ↦ ?_⟩
  rcases (@hasKadecKlee_directSumSeq_orlicz_iff _ isYoungFunction_halfTruncLinearYoung _ _ _
    hnt).mp hKK |>.2.2 with hb | ⟨_, hS⟩
  · rw [youngAtFiniteThreshold_halfTruncLinearYoung] at hb; norm_num at hb
  · exact not_hasAbstractSchur_weakTop_lp_two (hS 0)

/-- **Corollary 5.a.6 (Krasowska--Płuciennik 1997)** (`main.tex` lines 2154--2159;
separability of `X` is not needed): if `E` has `H(point-wise)` and `IsStrictlyMonotone Γ E`,
then `E(X)` has `H(weak)` iff `X` has `H(weak)`. -/
theorem hasKadecKlee_kotheBochnerSeq_iff_of_strictlyMonotone {Γ E X : Type*} [Countable Γ]
    [Nonempty Γ] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [CoeFun E (fun _ ↦ Γ → ℝ)] [IsBanachSequenceSpace Γ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hKK_pt : HasAbstractKadecKlee E (pointwiseTop Γ E)) (hSM : IsStrictlyMonotone Γ E) :
    NormedSpace.HasKadecKlee ℝ (KotheBochnerSeq Γ E X) ↔ NormedSpace.HasKadecKlee ℝ X := by
  refine ⟨fun hKK ↦ ?_,
    fun hKKX ↦ hasKadecKlee_directSumSeq_of_pointwise_and_sm hKK_pt hSM fun _ ↦ hKKX⟩
  by_cases hnt : Nontrivial X
  · have hres := hereditary_of_hasAbstractKadecKlee (fun _ ↦ isLinearCoarserTopology_weakTop X)
      (isDirectSumCompatible_weakTop Γ E (fun _ ↦ X)) (hasAbstractKadecKlee_weakTop_iff.mpr hKK)
    exact hasAbstractKadecKlee_weakTop_iff.mp (hres.1.1 (Classical.arbitrary Γ))
  · rw [not_nontrivial_iff_subsingleton] at hnt
    exact NormedSpace.hasKadecKlee_iff.mpr fun u x _ _ ↦ by
      rw [show u = fun _ ↦ x from funext fun _ ↦ Subsingleton.elim _ _]; exact tendsto_const_nhds

/-- **Corollary 5.a.7** (`main.tex` lines 2163--2171, without requiring
`IsSeqMonotoneComplete`): when `E` has `H(point-wise)`, `E(X)` has `H(weak)` iff `X` has
`H(weak)` and either `X` has the weak Schur property or `E` is strictly monotone. -/
theorem hasKadecKlee_kotheBochnerSeq_iff {Γ E X : Type*} [Countable Γ] [Nonempty Γ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [CoeFun E (fun _ ↦ Γ → ℝ)]
    [IsBanachSequenceSpace Γ E] [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hKK_pt : HasAbstractKadecKlee E (pointwiseTop Γ E)) :
    NormedSpace.HasKadecKlee ℝ (KotheBochnerSeq Γ E X) ↔
      NormedSpace.HasKadecKlee ℝ X ∧
        (HasAbstractSchur X (weakTop X) ∨ IsStrictlyMonotone Γ E) := by
  refine ⟨fun hKK ↦ ?_, fun ⟨hKKX, hcond⟩ ↦ ?_⟩
  · by_cases hnt : Nontrivial X
    · have hres := (hasKadecKlee_directSumSeq_of_pointwise_iff hKK_pt).mp hKK
      refine ⟨hres.1 (Classical.arbitrary Γ), ?_⟩
      by_cases hS : HasAbstractSchur X (weakTop X)
      · exact .inl hS
      · exact .inr ((isStrictlyMonotone_iff_forall (Γ := Γ)).mpr fun γ ↦
          (hasSchurStrictMonotoneSplit_iff.mp hres.2 γ).resolve_left hS)
    · rw [not_nontrivial_iff_subsingleton] at hnt
      exact ⟨NormedSpace.hasKadecKlee_iff.mpr fun u x _ _ ↦
        (show u = fun _ ↦ x from funext fun _ ↦ Subsingleton.elim _ _) ▸ tendsto_const_nhds,
        .inl (hasAbstractSchur_iff.mpr fun u x _ ↦
        (show u = fun _ ↦ x from funext fun _ ↦ Subsingleton.elim _ _) ▸ tendsto_const_nhds)⟩
  · rcases hcond with hS | hSM
    · exact hasKadecKlee_directSumSeq_of_pointwise_and_split
        (agreesWithPointwiseOnNonnegSphere_of_hasAbstractKadecKlee_pointwiseTop
          (isLinearCoarserTopology_weakTop E)
          (fun _ _ h ↦ h.mono_right (nhds_mono (weakTop_le_pointwiseTop Γ E))) hKK_pt)
        (hasAbstractKadecKlee_weakTop_iff.mp (hKK_pt.mono (weakTop_le_pointwiseTop Γ E)))
        (fun _ ↦ hKKX) (hasSchurStrictMonotoneSplit_iff.mpr fun _ ↦ .inl hS)
    · exact hasKadecKlee_directSumSeq_of_pointwise_and_sm hKK_pt hSM fun _ ↦ hKKX

/-- Real `ℓ^p(Γ)` (`1 ≤ p < ∞`) has `H(point-wise)` for every index type `Γ`. -/
theorem hasAbstractKadecKlee_pointwiseTop_lp (Γ : Type*) {p : ℝ≥0∞} [hp : Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) : HasAbstractKadecKlee (lp (fun _ : Γ ↦ ℝ) p)
      (pointwiseTop Γ (lp (fun _ : Γ ↦ ℝ) p)) := by
  classical
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp.elim).ne' hp_top
  rw [hasAbstractKadecKlee_iff]; intro u x hu1 hx1 hpt
  let _ : TopologicalSpace (lp (fun _ : Γ ↦ ℝ) p) := UniformSpace.toTopologicalSpace
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  have hsum_x := lp_hasSum_norm_rpow hp_pos x; rw [hx1, Real.one_rpow] at hsum_x
  obtain ⟨F, hF⟩ := eventually_atTop.mp (hsum_x.eventually (Ioi_mem_nhds
    (sub_lt_self (1 : ℝ) (Real.rpow_pos_of_pos (by positivity : 0 < ε / 4) p.toReal))))
  have hrest (y : lp (fun _ : Γ ↦ ℝ) p) : ‖seqRestrictCLM Γ _ (F : Set Γ)ᶜ y‖ ^ p.toReal =
      ‖y‖ ^ p.toReal - ∑ γ ∈ F, ‖y γ‖ ^ p.toReal := by
    let z := seqRestrictCLM Γ (lp (fun _ : Γ ↦ ℝ) p) (F : Set Γ)ᶜ y
    have hfin := hasSum_sum_of_ne_finset_zero (L := .unconditional _) (s := F)
      (f := fun γ ↦ if γ ∈ F then ‖y γ‖ ^ p.toReal else 0) fun _ hγ ↦ ite_eq_right hγ
    rw [Finset.sum_congr rfl fun γ hγ ↦ ite_eq_left hγ] at hfin
    have hadd : (∑ γ ∈ F, ‖y γ‖ ^ p.toReal) + ‖z‖ ^ p.toReal = ‖y‖ ^ p.toReal :=
      (hfin.add (lp_hasSum_norm_rpow hp_pos z)).unique <| by
        convert lp_hasSum_norm_rpow hp_pos y using 1; ext γ; by_cases hγ : γ ∈ F
        · simp [show (z : Γ → ℝ) γ = 0 from seqRestrictCLM_apply_of_notMem y (by simpa using hγ),
            hγ, Real.zero_rpow hp_pos.ne']
        · simp [show (z : Γ → ℝ) γ = (y : Γ → ℝ) γ from
            seqRestrictCLM_apply_of_mem y (by simpa using hγ), hγ]
    change ‖z‖ ^ p.toReal = _; exact eq_sub_of_add_eq' hadd
  have htail_lt {y : lp (fun _ : Γ ↦ ℝ) p}
      (hlt : 1 - ∑ γ ∈ F, ‖y γ‖ ^ p.toReal < (ε / 4) ^ p.toReal) (hy1 : ‖y‖ = 1) :
      ‖seqRestrictCLM Γ _ (F : Set Γ)ᶜ y‖ < ε / 4 :=
    (Real.rpow_lt_rpow_iff (norm_nonneg _) (by positivity) hp_pos).mp <| by
      have hr := hrest y; rw [hy1, Real.one_rpow] at hr; linarith
  have htail_x := htail_lt (by linarith [hF F le_rfl]) hx1
  have hF_lim : Tendsto (fun n ↦ ∑ γ ∈ F, ‖u n γ‖ ^ p.toReal) atTop
      (𝓝 (∑ γ ∈ F, ‖x γ‖ ^ p.toReal)) := tendsto_sum_finset F fun γ _ ↦
    ((tendsto_pointwiseTop_iff.mp hpt γ).norm).rpow_const (.inr hp_pos.le)
  have htail_u : ∀ᶠ n in atTop, ‖seqRestrictCLM Γ _ (F : Set Γ)ᶜ (u n)‖ < ε / 4 :=
    (hF_lim.eventually (Ioi_mem_nhds (hF F le_rfl))).mono fun n hn ↦
      htail_lt (by linarith) (hu1 n)
  have hfin_lim : Tendsto (fun n ↦ seqRestrictCLM Γ _ (F : Set Γ) (u n - x)) atTop (𝓝 0) := by
    simp_rw [seqRestrictCLM_finset_eq_sum, coe_sub]
    rw [show (0 : lp (fun _ : Γ ↦ ℝ) p) =
      ∑ γ ∈ F, (x γ - x γ) • seqSingle Γ (lp (fun _ : Γ ↦ ℝ) p) γ by simp]
    exact tendsto_sum_finset F fun γ _ ↦ ((tendsto_pointwiseTop_iff.mp hpt γ).sub_const
      (x γ)).smul_const (seqSingle Γ (lp (fun _ : Γ ↦ ℝ) p) γ)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (htail_u.and
    (hfin_lim.eventually (Metric.ball_mem_nhds 0 (by positivity : 0 < ε / 4))))
  refine ⟨N, fun n hn ↦ ?_⟩; rw [dist_eq_norm]
  have h_id : u n - x = seqRestrictCLM Γ _ (F : Set Γ) (u n - x) +
      (seqRestrictCLM Γ _ (F : Set Γ)ᶜ (u n) - seqRestrictCLM Γ _ (F : Set Γ)ᶜ x) := by
    have h := congrArg (fun T : lp (fun _ : Γ ↦ ℝ) p →L[ℝ] lp (fun _ : Γ ↦ ℝ) p ↦
      T (u n - x)) (seqRestrictCLM_add_compl (Γ := Γ) (E := lp (fun _ : Γ ↦ ℝ) p) (F : Set Γ))
    rw [FunLike.coe_add, Pi.add_apply, ContinuousLinearMap.id_apply,
      map_sub (seqRestrictCLM Γ (lp (fun _ : Γ ↦ ℝ) p) (F : Set Γ)ᶜ)] at h; exact h.symm
  calc ‖u n - x‖
      = ‖seqRestrictCLM Γ _ (F : Set Γ) (u n - x) +
          (seqRestrictCLM Γ _ (F : Set Γ)ᶜ (u n) - seqRestrictCLM Γ _ (F : Set Γ)ᶜ x)‖ :=
        congrArg norm h_id
    _ ≤ ‖seqRestrictCLM Γ _ (F : Set Γ) (u n - x)‖ +
        (‖seqRestrictCLM Γ _ (F : Set Γ)ᶜ (u n)‖ + ‖seqRestrictCLM Γ _ (F : Set Γ)ᶜ x‖) :=
        (norm_add_le _ _).trans (by gcongr; exact norm_sub_le _ _)
    _ < ε / 4 + (ε / 4 + ε / 4) :=
        add_lt_add (by simpa using (hN n hn).2) (add_lt_add (hN n hn).1 htail_x)
    _ < ε := by linarith

/-- **Corollary 5.a.8 (Leonard 1976)** (`main.tex` lines 2176--2180): for `1 ≤ p < ∞`,
`ℓ_p(X)` has `H(weak)` iff `X` has `H(weak)`. -/
theorem hasKadecKlee_kotheBochnerSeq_lp_iff {Γ X : Type*} [Countable Γ] [Nonempty Γ]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    NormedSpace.HasKadecKlee ℝ (KotheBochnerSeq Γ (lp (fun _ : Γ ↦ ℝ) p) X) ↔
      NormedSpace.HasKadecKlee ℝ X :=
  hasKadecKlee_kotheBochnerSeq_iff_of_strictlyMonotone
    (hasAbstractKadecKlee_pointwiseTop_lp Γ hp_top) (isStrictlyMonotone_lp Γ hp_top)

section OrliczDirectSumWitnesses

private lemma satisfiesDelta2AtZero_powerYoung_two_local :
    SatisfiesDelta2AtZero (powerYoung 2) := by
  obtain ⟨K, hK⟩ := satisfiesDelta2_iff.mp (satisfiesDelta2_powerYoung (p := 2) (by norm_num))
  rw [satisfiesDelta2AtZero_iff]
  refine ⟨youngZeroThreshold_eq_zero_iff.mpr fun t ht ↦ ?_, K, 1, one_pos, ?_, fun t _ ↦ hK t⟩
  · rw [powerYoung_apply]
    exact ENNReal.rpow_pos (ENNReal.coe_pos.mpr ht) ENNReal.coe_ne_top
  · rw [powerYoung_apply, ENNReal.coe_one, ENNReal.one_rpow]
    exact ENNReal.one_lt_top

private lemma powerYoung_two_finite_local : ∀ t : ℝ≥0, powerYoung 2 t < ∞ := fun t ↦ by
  rw [powerYoung_apply]
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.coe_ne_top

private lemma one_le_youngAtFiniteThreshold_powerYoung_two_local :
    1 ≤ youngAtFiniteThreshold (powerYoung 2) := by
  rw [youngAtFiniteThreshold_def]
  refine le_iSup₂_of_le (1 : ℝ≥0) ?_ ?_ <;>
    simp [powerYoung_apply, ENNReal.one_lt_top]

private lemma nontrivial_lp_two : ∀ _ : ℕ, Nontrivial (lp (fun _ : ℕ ↦ ℝ) 2) := fun _ ↦
  ⟨⟨lp.single 2 0 (1 : ℝ), 0, fun h ↦ (one_ne_zero : (1 : ℝ) ≠ 0)
    (by simpa using congrArg (fun f : lp (fun _ : ℕ ↦ ℝ) 2 ↦ f 0) h)⟩⟩

/-- `powerYoung 2` fails `HasPosRightSlopeAtZero` since `powerYoung 2 t / t → 0` as `t → 0⁺`. -/
theorem not_hasPosRightSlopeAtZero_powerYoung_two : ¬ HasPosRightSlopeAtZero (powerYoung 2) := by
  rw [hasPosRightSlopeAtZero_iff]
  rintro ⟨c, hc, δ, hδ, hle⟩
  let t : ℝ≥0 := min δ (c / 2)
  have ht0 : 0 < t := lt_min hδ (half_pos hc)
  have hct : ((c * t : ℝ≥0) : ℝ≥0∞) ≤ ((t ^ 2 : ℝ≥0) : ℝ≥0∞) := by
    have h := hle t (min_le_left _ _)
    rwa [powerYoung_apply, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
      ← ENNReal.coe_pow] at h
  have hle_t : c ≤ t := by
    have hmul : c * t ≤ t * t := (ENNReal.coe_le_coe.mp hct).trans_eq (sq t)
    exact le_of_mul_le_mul_right hmul ht0
  exact (hle_t.trans (min_le_right _ _)).not_gt (half_lt_self hc)

/-- `powerYoung 1` has positive right-hand slope at zero (`powerYoung 1 t = 1 * t`). -/
theorem hasPosRightSlopeAtZero_powerYoung_one : HasPosRightSlopeAtZero (powerYoung 1) := by
  rw [hasPosRightSlopeAtZero_iff]
  refine ⟨1, one_pos, 1, one_pos, fun t _ ↦ ?_⟩
  rw [one_mul, powerYoung_apply, ENNReal.rpow_one]

/-- `1 ≤ youngAtFiniteThreshold (powerYoung 1)`. -/
theorem youngAtFiniteThreshold_powerYoung_one : 1 ≤ youngAtFiniteThreshold (powerYoung 1) := by
  rw [youngAtFiniteThreshold_def]
  refine le_iSup₂_of_le (1 : ℝ≥0) ?_ ?_ <;>
    simp [powerYoung_apply, ENNReal.one_lt_top]

/-- Unconditional witness instantiating `hasKadecKlee_directSumSeq_orlicz_of_finiteValued`
(Corollary 5.a.4) on `F = powerYoung 2` and `X_n = ℓ²`. -/
theorem hasKadecKlee_directSumSeq_powerYoung_two_lp_two :
    NormedSpace.HasKadecKlee ℝ (DirectSumSeq ℕ
      (OrliczSeqSpace (powerYoung 2) (isYoungFunction_powerYoung (by norm_num)))
      (fun _ : ℕ ↦ lp (fun _ : ℕ ↦ ℝ) 2)) :=
  hasKadecKlee_directSumSeq_orlicz_of_finiteValued
    (isYoungFunction_powerYoung (by norm_num)) powerYoung_two_finite_local
    satisfiesDelta2AtZero_powerYoung_two_local (fun _ ↦ inferInstance)

/-- Unconditional witness instantiating `hasKadecKlee_directSumSeq_orlicz_of_one_le_threshold`
(general Corollary 5.a.4) on `F = powerYoung 2` and `X_n = ℓ²`. -/
theorem hasKadecKlee_directSumSeq_powerYoung_two_lp_two_of_threshold :
    NormedSpace.HasKadecKlee ℝ (DirectSumSeq ℕ
      (OrliczSeqSpace (powerYoung 2) (isYoungFunction_powerYoung (by norm_num)))
      (fun _ : ℕ ↦ lp (fun _ : ℕ ↦ ℝ) 2)) :=
  hasKadecKlee_directSumSeq_orlicz_of_one_le_threshold
    (isYoungFunction_powerYoung (by norm_num)) satisfiesDelta2AtZero_powerYoung_two_local
    one_le_youngAtFiniteThreshold_powerYoung_two_local (fun _ ↦ inferInstance)

/-- Unconditional witness instantiating `hasKadecKlee_directSumSeq_orlicz_iff_of_not_posRightSlope`
(Corollary 5.a.5(1)) on `F = powerYoung 2` and `X_n = ℓ²`. -/
theorem hasKadecKlee_directSumSeq_powerYoung_two_lp_two_of_not_posRightSlope :
    NormedSpace.HasKadecKlee ℝ (DirectSumSeq ℕ
      (OrliczSeqSpace (powerYoung 2) (isYoungFunction_powerYoung (by norm_num)))
      (fun _ : ℕ ↦ lp (fun _ : ℕ ↦ ℝ) 2)) :=
  (@hasKadecKlee_directSumSeq_orlicz_iff_of_not_posRightSlope _
    (isYoungFunction_powerYoung (by norm_num)) not_hasPosRightSlopeAtZero_powerYoung_two
    (fun _ : ℕ ↦ lp (fun _ : ℕ ↦ ℝ) 2) _ _ nontrivial_lp_two).mpr
    ⟨fun _ ↦ inferInstance, satisfiesDelta2AtZero_powerYoung_two_local,
      one_le_youngAtFiniteThreshold_powerYoung_two_local⟩

/-- Unconditional witness instantiating
`hasKadecKlee_directSumSeq_orlicz_iff_of_posRightSlope_of_one_le` (repaired Corollary 5.a.5(2)) on
`F = powerYoung 1` and `X_n = ℓ²`. -/
theorem hasKadecKlee_directSumSeq_powerYoung_one_lp_two :
    NormedSpace.HasKadecKlee ℝ (DirectSumSeq ℕ
      (OrliczSeqSpace (powerYoung 1) (isYoungFunction_powerYoung le_rfl))
      (fun _ : ℕ ↦ lp (fun _ : ℕ ↦ ℝ) 2)) :=
  (@hasKadecKlee_directSumSeq_orlicz_iff_of_posRightSlope_of_one_le _
    (isYoungFunction_powerYoung le_rfl) hasPosRightSlopeAtZero_powerYoung_one
    youngAtFiniteThreshold_powerYoung_one (fun _ : ℕ ↦ lp (fun _ : ℕ ↦ ℝ) 2)
    _ _ nontrivial_lp_two).mpr (fun _ ↦ inferInstance)

end OrliczDirectSumWitnesses

end Corollaries

end Papers.arxiv_2411_09430
