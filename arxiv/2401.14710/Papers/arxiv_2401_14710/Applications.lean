module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uri Erez, Or Ordentlich, Shlomo Shamai,
   "Lower Bounds on Mutual Information for Linear Codes Transmitted over Binary Input Channels,
   and for Information Combining", arXiv:2401.14710 (v1), https://arxiv.org/abs/2401.14710.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_14710.GerberAndAppendix
public import Papers.arxiv_2401_14710.MainResult
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# BMS Channels, Corollaries 1–2, and Section IV Applications to BEC Capacity-Achieving Linear Codes

Formalizes the second half of Section II (Definition 1 `BmsChannel`, Mrs. Gerber's Lemma convexity,
Corollaries 1 and 2 `cor_bms1`, `cor_bec_t_bound`) and Section IV (Definition 2
`IsEpsInfoCapAchievingBEC` and Theorem 3 `thm_applications_bsc_lower_bound`) of Erez, Ordentlich,
and Shamai (`arXiv:2401.14710v1`).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Finset InformationTheory MeasureTheory ProbabilityTheory Real Set TauCeti

namespace Papers.arxiv_2401_14710

private lemma becChannel_def (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : becChannel t ht0 ht1 =
    erasureChannel (ZMod 2) (1 - t) (sub_nonneg.mpr ht1) (sub_le_self 1 ht0) := rfl

private lemma bscChannel_def (t : ℝ) : bscChannel t =
    bscCrossover (invBinEntropy2 (1 - t)) (invBinEntropy2_nonneg _) (invBinEntropy2_le_one _) := rfl

private lemma channelComp_apply {X Y Z : Type*} (W₁ : DiscreteChannel X Z)
    (W₂ : DiscreteChannel Z Y) (x : X) : channelComp W₁ W₂ x = (W₁ x).bind W₂ := rfl

/-! ### Section 1: Tensorization of channel partial orders and BEC degradedness -/

/-- Tensorization of sequential channel composition across `dmcExtend n`. -/
theorem dmcExtend_channelComp {X Y Z : Type*} [Finite Z] (n : ℕ)
    (W₁ : DiscreteChannel X Z) (W₂ : DiscreteChannel Z Y) :
    dmcExtend n (channelComp W₁ W₂) = channelComp (dmcExtend n W₁) (dmcExtend n W₂) := by
  cases nonempty_fintype Z
  ext x y
  simp only [dmcExtend_apply, channelComp_apply, PMF.pi_apply, PMF.bind_apply, tsum_fintype]
  rw [Fintype.prod_sum]; exact Finset.sum_congr rfl fun z _ ↦ Finset.prod_mul_distrib

/-- Tensorization of `IsDegraded` across $n$-fold discrete memoryless channels (line 161). -/
theorem IsDegraded.dmcExtend {X Y Z : Type*} [Finite Z] {P : DiscreteChannel X Y}
    {Q : DiscreteChannel X Z} (h : IsDegraded P Q) (n : ℕ) :
    IsDegraded (InformationTheory.dmcExtend n P) (InformationTheory.dmcExtend n Q) := by
  rcases h with ⟨W, rfl⟩; exact ⟨InformationTheory.dmcExtend n W, dmcExtend_channelComp n Q W⟩

/-- Conditional chain-rule expansion for `prodChannel W₁ W₂`. -/
theorem channelMutualInfo_prodChannel_eq_add_sum {X₁ X₂ Y₁ Y₂ : Type*} [Fintype X₁] [Fintype X₂]
    [Fintype Y₁] [Fintype Y₂] (p : PMF (X₁ × X₂)) (W₁ : DiscreteChannel X₁ Y₁)
    (W₂ : DiscreteChannel X₂ Y₂) : channelMutualInfo p (prodChannel W₁ W₂) =
      channelMutualInfo (p.map Prod.fst) W₁ +
        ∑ y₁ : Y₁, (channelOutputPMF (p.map Prod.fst) W₁ y₁).toReal *
          channelMutualInfo (posteriorSndChannel p W₁ y₁) W₂ := by
  rw [channelMutualInfo_prodChannel, channelMutualInfo_channelComp,
    channelOutputPMF_posteriorSndChannel]; ring

private lemma prodChannel_eq_map_swap {X₁ X₂ Y₁ Y₂ : Type*} (W₁ : DiscreteChannel X₁ Y₁)
    (W₂ : DiscreteChannel X₂ Y₂) (x : X₁ × X₂) : prodChannel W₁ W₂ x =
      (prodChannel W₂ W₁ (Equiv.prodComm X₁ X₂ x)).map (Equiv.prodComm Y₂ Y₁) := by
  classical
  ext ⟨y₁, y₂⟩; rw [PMF.map_apply, tsum_eq_single (y₂, y₁)]
  · simp [prodChannel_apply, mul_comm]
  · rintro ⟨y₂', y₁'⟩ hne; simp [show (y₁, y₂) ≠ (y₁', y₂') from fun h ↦
      hne (Prod.ext (Prod.ext_iff.mp h).2.symm (Prod.ext_iff.mp h).1.symm)]

private lemma channelMutualInfo_prodChannel_swap {X₁ X₂ Y₁ Y₂ : Type*} [Fintype X₁] [Fintype X₂]
    [Fintype Y₁] [Fintype Y₂] (p : PMF (X₁ × X₂)) (W₁ : DiscreteChannel X₁ Y₁)
    (W₂ : DiscreteChannel X₂ Y₂) : channelMutualInfo p (prodChannel W₁ W₂) =
      channelMutualInfo (p.map (Equiv.prodComm X₁ X₂)) (prodChannel W₂ W₁) := by
  rw [← channelMutualInfo_equiv (Equiv.prodComm X₁ X₂) (Equiv.prodComm Y₁ Y₂) p (prodChannel W₁ W₂)]
  congr 1; funext x'; rw [prodChannel_eq_map_swap, Equiv.apply_symm_apply, PMF.map_comp]
  exact PMF.map_id _

/-- Monotonicity of `prodChannel` under `IsLessCapable` in both factors. -/
theorem IsLessCapable.prodChannel {X₁ X₂ Y₁ Y₁' Y₂ Y₂' : Type*} [Fintype X₁] [Fintype X₂]
    [Fintype Y₁] [Fintype Y₁'] [Fintype Y₂] [Fintype Y₂'] {P₁ : DiscreteChannel X₁ Y₁}
    {Q₁ : DiscreteChannel X₁ Y₁'} {P₂ : DiscreteChannel X₂ Y₂} {Q₂ : DiscreteChannel X₂ Y₂'}
    (h₁ : IsLessCapable P₁ Q₁) (h₂ : IsLessCapable P₂ Q₂) :
    IsLessCapable (Papers.arxiv_2401_14710.prodChannel P₁ P₂)
      (Papers.arxiv_2401_14710.prodChannel Q₁ Q₂) := fun p ↦ by
  refine le_trans (b := channelMutualInfo p (Papers.arxiv_2401_14710.prodChannel P₁ Q₂)) ?_ ?_
  · rw [channelMutualInfo_prodChannel_eq_add_sum, channelMutualInfo_prodChannel_eq_add_sum]
    exact add_le_add_right (Finset.sum_le_sum fun y₁ _ ↦
      mul_le_mul_of_nonneg_left (h₂ _) ENNReal.toReal_nonneg) _
  · rw [channelMutualInfo_prodChannel_swap p P₁ Q₂, channelMutualInfo_prodChannel_swap p Q₁ Q₂,
      channelMutualInfo_prodChannel_eq_add_sum, channelMutualInfo_prodChannel_eq_add_sum]
    exact add_le_add_right (Finset.sum_le_sum fun y₂ _ ↦
      mul_le_mul_of_nonneg_left (h₁ _) ENNReal.toReal_nonneg) _

/-- Tensorization of `IsLessCapable` across $n$-fold discrete memoryless channels (line 161). -/
theorem IsLessCapable.dmcExtend {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    {P : DiscreteChannel X Y} {Q : DiscreteChannel X Z} (h : IsLessCapable P Q) (n : ℕ) :
    IsLessCapable (InformationTheory.dmcExtend n P) (InformationTheory.dmcExtend n Q) := by
  induction n with
  | zero => intro p; simp
  | succ m ih =>
    intro p; rw [channelMutualInfo_dmcExtend_succ_eq_prodChannel,
      channelMutualInfo_dmcExtend_succ_eq_prodChannel]
    exact (ih.prodChannel h) (p.map (initLastEquiv m X))

/-- For $0 \le t_1 \le t_2 \le 1$, $\mathrm{BEC}(t_1)$ is degraded with respect to
$\mathrm{BEC}(t_2)$ (Section II, line 289). -/
theorem isDegraded_becChannel {t₁ t₂ : ℝ} (ht₁0 : 0 ≤ t₁) (ht₂1 : t₂ ≤ 1) (hle : t₁ ≤ t₂) :
    IsDegraded (becChannel t₁ ht₁0 (hle.trans ht₂1)) (becChannel t₂ (ht₁0.trans hle) ht₂1) := by
  let r : ℝ := if t₂ = 0 then 0 else t₁ / t₂
  have hr0 : 0 ≤ r := by
    dsimp [r]; split_ifs with h <;> [exact le_rfl; exact div_nonneg ht₁0 (ht₁0.trans hle)]
  have hr1 : r ≤ 1 := by
    dsimp [r]
    split_ifs with h <;> [exact zero_le_one; exact div_le_one_of_le₀ hle (ht₁0.trans hle)]
  have hmul : t₂ * r = t₁ := by
    dsimp [r]; split_ifs with h <;> [linarith; exact mul_div_cancel₀ t₁ h]
  let D : DiscreteChannel (Option (ZMod 2)) (Option (ZMod 2)) :=
    fun z ↦ match z with | none => PMF.pure none | some x => becChannel r hr0 hr1 x
  refine ⟨D, ?_⟩; ext x y
  apply (ENNReal.toReal_eq_toReal_iff' ((becChannel _ _ _ x).apply_ne_top y)
    ((channelComp _ D x).apply_ne_top y)).mp
  change (becChannel t₁ ht₁0 (hle.trans ht₂1) x y).toReal =
    (channelOutputPMF (becChannel t₂ (ht₁0.trans hle) ht₂1 x) D y).toReal
  rw [toReal_channelOutputPMF_apply, Fintype.sum_option]; cases y with
  | none =>
    simp only [becChannel_def, toReal_erasureChannel_apply_none,
      toReal_erasureChannel_apply_some, D,
      PMF.pure_apply, ↓reduceIte, ENNReal.toReal_one, mul_one, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ]; linarith
  | some x₀ =>
    simp only [becChannel_def, toReal_erasureChannel_apply_none,
      toReal_erasureChannel_apply_some, D,
      PMF.pure_apply, reduceCtorEq, ↓reduceIte, ENNReal.toReal_zero, mul_zero, zero_add]
    rw [Finset.sum_eq_single x]
    · by_cases hx : x₀ = x <;> simp [hx, hmul]
    · intro x' _ hx'; simp [hx']
    · intro h; exact False.elim (h (Finset.mem_univ x))

/-! ### Section 2: Mrs. Gerber's Lemma convexity, Definition 1 (BMS channels), Corollaries 1–2 -/

private def logitReal (u : ℝ) : ℝ := Real.log (1 - u) - Real.log u

private lemma hasDerivAt_logitReal {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    HasDerivAt logitReal (-1 / (u * (1 - u))) u := by
  have h1 : 0 < 1 - u := sub_pos.mpr hu1
  refine ((((hasDerivAt_id u).const_sub 1).log h1.ne').sub
    (Real.hasDerivAt_log hu0.ne')).congr_deriv (by dsimp; field_simp [hu0.ne', h1.ne']; ring)

private lemma logitReal_pos {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1 / 2) : 0 < logitReal u :=
  sub_pos.mpr (Real.log_lt_log hu0 (by linarith))

private lemma two_mul_one_sub_two_le_logitReal {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1 / 2) :
    2 * (1 - 2 * u) ≤ logitReal u := by
  let k : ℝ → ℝ := fun y ↦ logitReal y - 2 * (1 - 2 * y)
  have hcont : ContinuousOn k (Icc u (1 / 2)) := fun z ⟨hzu, hz1⟩ ↦ by
    have : z ≠ 0 := by linarith
    have : 1 - z ≠ 0 := by linarith
    refine ContinuousAt.continuousWithinAt ?_; unfold k logitReal; fun_prop (disch := assumption)
  have hderiv : ∀ z ∈ interior (Icc u (1 / 2)),
      HasDerivAt k (-(1 - 2 * z) ^ 2 / (z * (1 - z))) z := fun z hz ↦ by
    rw [interior_Icc] at hz; have hz0 : 0 < z := hu0.trans hz.1
    have hz1 : 0 < 1 - z := by linarith [hz.2]
    refine ((hasDerivAt_logitReal hz0 (by linarith [hz.2])).sub
      (((hasDerivAt_id z).const_mul 2).const_sub 1 |>.const_mul 2)).congr_deriv ?_
    field_simp [hz0.ne', hz1.ne']; ring
  have hnp : ∀ z ∈ interior (Icc u (1 / 2)), deriv k z ≤ 0 := fun z hz ↦ by
    rw [(hderiv z hz).deriv]; rw [interior_Icc] at hz
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
      (mul_nonneg (hu0.trans hz.1).le (by linarith [hz.2]))
  have hant := antitoneOn_of_deriv_nonpos (convex_Icc u (1 / 2)) hcont
    (fun z hz ↦ (hderiv z hz).differentiableAt.differentiableWithinAt) hnp
    ⟨le_rfl, hu1⟩ ⟨hu1, le_rfl⟩ hu1
  have hk_half : k (1 / 2) = 0 := by unfold k logitReal; norm_num
  dsimp [k] at hant hk_half; linarith

private def mglAuxH (u : ℝ) : ℝ := u * (1 - u) * logitReal u / (1 - 2 * u)

private lemma mglAuxH_one_sub (u : ℝ) : mglAuxH (1 - u) = mglAuxH u := by
  unfold mglAuxH logitReal; have h1 : 1 - (1 - u) = u := by ring
  have h2 : (1 - u) * u * (Real.log u - Real.log (1 - u)) =
      -(u * (1 - u) * (Real.log (1 - u) - Real.log u)) := by ring
  have h3 : 1 - 2 * (1 - u) = -(1 - 2 * u) := by ring
  rw [h1, h2, h3, neg_div_neg_eq]

private lemma hasDerivAt_mglAuxH {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1 / 2) : HasDerivAt mglAuxH
      (((1 - 2 * u + 2 * u ^ 2) * logitReal u - (1 - 2 * u)) / (1 - 2 * u) ^ 2) u := by
  have h1 : 0 < 1 - u := by linarith
  have h2 : 1 - 2 * u ≠ 0 := by linarith
  refine ((((hasDerivAt_id u).mul ((hasDerivAt_id u).const_sub 1)).mul
    (hasDerivAt_logitReal hu0 (by linarith))).div
      (((hasDerivAt_id u).const_mul 2).const_sub 1) h2).congr_deriv ?_
  simp only [Pi.mul_apply, id_eq]; field_simp [hu0.ne', h1.ne', h2]; ring

private lemma monotoneOn_mglAuxH : MonotoneOn mglAuxH (Ioo 0 (1 / 2)) := by
  have hcont : ContinuousOn mglAuxH (Ioo 0 (1 / 2)) := fun u ⟨hu0, hu1⟩ ↦ by
    have : u ≠ 0 := hu0.ne'
    have : 1 - u ≠ 0 := by linarith
    have : 1 - 2 * u ≠ 0 := by linarith
    refine ContinuousAt.continuousWithinAt ?_; unfold mglAuxH logitReal
    fun_prop (disch := assumption)
  have hdiff : DifferentiableOn ℝ mglAuxH (interior (Ioo 0 (1 / 2))) := by
    rw [interior_Ioo]; exact fun u hu ↦
      (hasDerivAt_mglAuxH hu.1 hu.2).differentiableAt.differentiableWithinAt
  have hnn : ∀ u ∈ interior (Ioo 0 (1 / 2)), 0 ≤ deriv mglAuxH u := by
    rw [interior_Ioo]; intro u ⟨hu0, hu1⟩; rw [(hasDerivAt_mglAuxH hu0 hu1).deriv]
    refine div_nonneg ?_ (sq_nonneg _)
    have hL := two_mul_one_sub_two_le_logitReal hu0 hu1.le
    have hL_pos := logitReal_pos hu0 hu1
    have : 0 ≤ 2 * (u - 1 / 2) ^ 2 := by positivity
    nlinarith
  exact monotoneOn_of_deriv_nonneg (convex_Ioo 0 (1 / 2)) hcont hdiff hnn

private lemma mgl_slope_deriv_nonneg {r p : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    (1 - 2 * r) ^ 2 * (p * (1 - p) * logitReal p) ≤
      (1 - 2 * r) * (binConv r p * (1 - binConv r p) * logitReal (binConv r p)) := by
  rcases eq_or_ne r (1 / 2) with rfl | hr_ne; · norm_num
  have hH : mglAuxH p ≤ mglAuxH (binConv r p) := by
    rcases lt_or_gt_of_ne hr_ne with hr_lt | hr_gt
    · have hge : p ≤ binConv r p := by
        have : binConv r p - p = r * (1 - 2 * p) := by rw [binConv_def]; ring
        nlinarith
      have hlt : binConv r p < 1 / 2 := by
        have := one_sub_two_mul_binConv r p
        have : 0 < (1 - 2 * r) * (1 - 2 * p) := mul_pos (by linarith) (by linarith)
        linarith
      exact monotoneOn_mglAuxH ⟨hp0, hp1⟩ ⟨hp0.trans_le hge, hlt⟩ hge
    · rw [← mglAuxH_one_sub (binConv r p),
        show 1 - binConv r p = binConv (1 - r) p by simp only [binConv_def]; ring]
      have hge : p ≤ binConv (1 - r) p := by
        have : binConv (1 - r) p - p = (1 - r) * (1 - 2 * p) := by rw [binConv_def]; ring
        nlinarith
      have hlt : binConv (1 - r) p < 1 / 2 := by
        have := one_sub_two_mul_binConv (1 - r) p
        have : 0 < (1 - 2 * (1 - r)) * (1 - 2 * p) := mul_pos (by linarith) (by linarith)
        linarith
      exact monotoneOn_mglAuxH ⟨hp0, hp1⟩ ⟨hp0.trans_le hge, hlt⟩ hge
  unfold mglAuxH at hH
  have h2p : 0 < 1 - 2 * p := by linarith
  have hr2 : 1 - 2 * r ≠ 0 := by intro h; apply hr_ne; linarith
  have hmul := mul_le_mul_of_nonneg_left hH (mul_pos (sq_pos_of_ne_zero hr2) h2p).le
  have hLHS : (1 - 2 * r) ^ 2 * (1 - 2 * p) * (p * (1 - p) * logitReal p / (1 - 2 * p)) =
      (1 - 2 * r) ^ 2 * (p * (1 - p) * logitReal p) := by field_simp [h2p.ne']
  have hRHS : (1 - 2 * r) ^ 2 * (1 - 2 * p) *
      (binConv r p * (1 - binConv r p) * logitReal (binConv r p) / (1 - 2 * binConv r p)) =
      (1 - 2 * r) * (binConv r p * (1 - binConv r p) * logitReal (binConv r p)) := by
    rw [one_sub_two_mul_binConv]; field_simp [hr2, h2p.ne']
  rwa [hLHS, hRHS] at hmul

private lemma binConv_pos_of_pos {r p : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hp0 : 0 < p) (hp1 : p < 1 / 2) : 0 < binConv r p ∧ binConv r p < 1 := by
  constructor <;>
    (rw [binConv_def]; rcases eq_or_lt_of_le hr0 with rfl | hr_pos <;> [linarith; nlinarith])

private def mglSlope (r p : ℝ) : ℝ := (1 - 2 * r) * logitReal (binConv r p) / logitReal p

private lemma hasDerivAt_mglSlope {r p : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hp0 : 0 < p) (hp1 : p < 1 / 2) : HasDerivAt (mglSlope r)
      ((((1 - 2 * r) * (binConv r p * (1 - binConv r p) * logitReal (binConv r p)) -
          (1 - 2 * r) ^ 2 * (p * (1 - p) * logitReal p)) /
        (p * (1 - p) * (binConv r p * (1 - binConv r p)))) / (logitReal p) ^ 2) p := by
  obtain ⟨hc0, hc1⟩ := binConv_pos_of_pos hr0 hr1 hp0 hp1
  have hlin : HasDerivAt (binConv r) (1 - 2 * r) p := by
    rw [show binConv r = fun y : ℝ ↦ y * (1 - 2 * r) + r by funext y; rw [binConv_def]; ring]
    simpa using ((hasDerivAt_id p).mul_const (1 - 2 * r)).add_const r
  have hL_ne : logitReal p ≠ 0 := (logitReal_pos hp0 hp1).ne'
  have h1p : 0 < 1 - p := by linarith
  have h1c : 0 < 1 - binConv r p := sub_pos.mpr hc1
  refine ((((hasDerivAt_logitReal hc0 hc1).comp p hlin).const_mul (1 - 2 * r)).div
    (hasDerivAt_logitReal hp0 (hp1.trans (by norm_num))) hL_ne).congr_deriv ?_
  simp only [Function.comp_apply]; field_simp [hp0.ne', h1p.ne', hc0.ne', h1c.ne', hL_ne]; ring

private lemma monotoneOn_mglSlope {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    MonotoneOn (mglSlope r) (Ioo 0 (1 / 2)) := by
  have hcont : ContinuousOn (mglSlope r) (Ioo 0 (1 / 2)) := fun p ⟨hp0, hp1⟩ ↦ by
    obtain ⟨hc0, hc1⟩ := binConv_pos_of_pos hr0 hr1 hp0 hp1
    have : binConv r p ≠ 0 := hc0.ne'
    have : 1 - binConv r p ≠ 0 := (sub_pos.mpr hc1).ne'
    have : p ≠ 0 := hp0.ne'
    have : 1 - p ≠ 0 := by linarith
    have : logitReal p ≠ 0 := (logitReal_pos hp0 hp1).ne'
    refine ContinuousAt.continuousWithinAt ?_
    unfold mglSlope logitReal at *; simp_rw [binConv_def] at *
    fun_prop (disch := assumption)
  have hdiff : DifferentiableOn ℝ (mglSlope r) (interior (Ioo 0 (1 / 2))) := by
    rw [interior_Ioo]; exact fun p hp ↦
      (hasDerivAt_mglSlope hr0 hr1 hp.1 hp.2).differentiableAt.differentiableWithinAt
  have hnn : ∀ p ∈ interior (Ioo 0 (1 / 2)), 0 ≤ deriv (mglSlope r) p := by
    rw [interior_Ioo]; intro p ⟨hp0, hp1⟩; rw [(hasDerivAt_mglSlope hr0 hr1 hp0 hp1).deriv]
    obtain ⟨hc0, hc1⟩ := binConv_pos_of_pos hr0 hr1 hp0 hp1
    refine div_nonneg (div_nonneg (by linarith [mgl_slope_deriv_nonneg hr0 hr1 hp0 hp1])
      (mul_nonneg (mul_nonneg hp0.le (by linarith)) (mul_nonneg hc0.le (sub_pos.mpr hc1).le)))
      (sq_nonneg _)
  exact monotoneOn_of_deriv_nonneg (convex_Ioo 0 (1 / 2)) hcont hdiff hnn

private lemma binEntropy_binConv_supporting_line {r p₀ p : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hp₀0 : 0 < p₀) (hp₀1 : p₀ < 1 / 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) :
    Real.binEntropy (binConv r p₀) + mglSlope r p₀ * (Real.binEntropy p - Real.binEntropy p₀) ≤
      Real.binEntropy (binConv r p) := by
  let Φ : ℝ → ℝ := fun y ↦ Real.binEntropy (binConv r y) - Real.binEntropy (binConv r p₀) -
    mglSlope r p₀ * (Real.binEntropy y - Real.binEntropy p₀)
  have hΦ_cont : Continuous Φ := by unfold Φ; simp_rw [binConv_def]; fun_prop
  have hΦ_deriv : ∀ z ∈ Ioo (0 : ℝ) (1 / 2),
      HasDerivAt Φ ((mglSlope r z - mglSlope r p₀) * logitReal z) z := fun z ⟨hz0, hz1⟩ ↦ by
    obtain ⟨hc0, hc1⟩ := binConv_pos_of_pos hr0 hr1 hz0 hz1
    have hlin : HasDerivAt (binConv r) (1 - 2 * r) z := by
      rw [show binConv r = fun y : ℝ ↦ y * (1 - 2 * r) + r by funext y; rw [binConv_def]; ring]
      simpa using ((hasDerivAt_id z).mul_const (1 - 2 * r)).add_const r
    refine ((((Real.hasDerivAt_binEntropy hc0.ne' hc1.ne).comp z hlin).sub_const _).sub
      (((Real.hasDerivAt_binEntropy hz0.ne' (hz1.trans (by norm_num)).ne).sub_const _).const_mul
        (mglSlope r p₀))).congr_deriv ?_
    unfold mglSlope; field_simp [(logitReal_pos hz0 hz1).ne']; unfold logitReal; ring
  have hΦ0 : Φ p₀ = 0 := by simp [Φ]
  suffices 0 ≤ Φ p by dsimp [Φ] at this; linarith
  rcases le_total p p₀ with hle | hge
  · have hnp : ∀ z ∈ interior (Icc 0 p₀), deriv Φ z ≤ 0 := fun z hz ↦ by
      rw [interior_Icc] at hz; rw [(hΦ_deriv z ⟨hz.1, hz.2.trans hp₀1⟩).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (monotoneOn_mglSlope hr0 hr1 ⟨hz.1, hz.2.trans hp₀1⟩ ⟨hp₀0, hp₀1⟩ hz.2.le))
        (logitReal_pos hz.1 (hz.2.trans hp₀1)).le
    have hant := antitoneOn_of_deriv_nonpos (convex_Icc 0 p₀) hΦ_cont.continuousOn (fun z hz ↦ by
        rw [interior_Icc] at hz
        exact (hΦ_deriv z ⟨hz.1, hz.2.trans hp₀1⟩).differentiableAt.differentiableWithinAt)
      hnp ⟨hp0, hle⟩ ⟨hp₀0.le, le_rfl⟩ hle
    linarith
  · have hnn : ∀ z ∈ interior (Icc p₀ (1 / 2)), 0 ≤ deriv Φ z := fun z hz ↦ by
      rw [interior_Icc] at hz; rw [(hΦ_deriv z ⟨hp₀0.trans hz.1, hz.2⟩).deriv]; exact mul_nonneg
        (sub_nonneg.mpr (monotoneOn_mglSlope hr0 hr1 ⟨hp₀0, hp₀1⟩ ⟨hp₀0.trans hz.1, hz.2⟩ hz.1.le))
        (logitReal_pos (hp₀0.trans hz.1) hz.2).le
    have hmon := monotoneOn_of_deriv_nonneg (convex_Icc p₀ (1 / 2)) hΦ_cont.continuousOn
      (fun z hz ↦ by
        rw [interior_Icc] at hz
        exact (hΦ_deriv z ⟨hp₀0.trans hz.1, hz.2⟩).differentiableAt.differentiableWithinAt)
      hnn ⟨le_rfl, hp₀1.le⟩ ⟨hge, hp1⟩ hge
    linarith

/-- **Mrs. Gerber's Lemma (Jensen expectation form)**:
$h(r \star h^{-1}(\sum_u p_U(u) x(u))) \le \sum_u p_U(u) h(r \star h^{-1}(x(u)))$. -/
theorem binEntropy2_binConv_invBinEntropy2_sum_le {U : Type*} [Fintype U] {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) (pU : PMF U) (x : U → ℝ) (hx : ∀ u, x u ∈ Icc (0 : ℝ) 1) :
    binEntropy2 (binConv r (invBinEntropy2 (∑ u : U, (pU u).toReal * x u))) ≤
      ∑ u : U, (pU u).toReal * binEntropy2 (binConv r (invBinEntropy2 (x u))) := by
  let c : ℝ := ∑ u : U, (pU u).toReal * x u
  have hc0 : 0 ≤ c := Finset.sum_nonneg fun u _ ↦ mul_nonneg ENNReal.toReal_nonneg (hx u).1
  have hc1 : c ≤ 1 := (Finset.sum_le_sum fun u _ ↦
    mul_le_mul_of_nonneg_left (hx u).2 ENNReal.toReal_nonneg).trans_eq
    (by simp [pU.sum_toReal_eq_one])
  rcases eq_or_lt_of_le hc0 with hc_eq0 | hc_pos
  · have hterm : ∀ u : U, (pU u).toReal * binEntropy2 (binConv r (invBinEntropy2 (x u))) =
        (pU u).toReal * binEntropy2 (binConv r (invBinEntropy2 0)) := fun u ↦ by
      rcases mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun u' _ ↦
        mul_nonneg ENNReal.toReal_nonneg (hx u').1).mp hc_eq0.symm u (Finset.mem_univ u)) with
        hpu | hxu <;> [simp [hpu]; rw [hxu]]
    simp_rw [hterm, ← Finset.sum_mul, pU.sum_toReal_eq_one, one_mul]
    rw [show (∑ u : U, (pU u).toReal * x u) = 0 from hc_eq0.symm]
  rcases eq_or_lt_of_le hc1 with hc_eq1 | hc_lt1
  · have hdiff0 : ∑ u : U, (pU u).toReal * (1 - x u) = 0 := by
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, pU.sum_toReal_eq_one]
      dsimp [c] at hc_eq1; linarith
    have hterm : ∀ u : U, (pU u).toReal * binEntropy2 (binConv r (invBinEntropy2 (x u))) =
        (pU u).toReal * binEntropy2 (binConv r (invBinEntropy2 1)) := fun u ↦ by
      rcases mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun u' _ ↦
        mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr (hx u').2)).mp hdiff0 u
        (Finset.mem_univ u)) with hpu | hxu <;> [simp [hpu]; rw [(sub_eq_zero.mp hxu).symm]]
    simp_rw [hterm, ← Finset.sum_mul, pU.sum_toReal_eq_one, one_mul]
    rw [show (∑ u : U, (pU u).toReal * x u) = 1 from hc_eq1]
  · let p₀ := invBinEntropy2 c
    have hp₀0 : 0 < p₀ := by
      rw [← invBinEntropy2_zero]
      exact invBinEntropy2_strictMonoOn ⟨le_rfl, zero_le_one⟩ ⟨hc_pos.le, hc_lt1.le⟩ hc_pos
    have hp₀1 : p₀ < 1 / 2 := by
      rw [← invBinEntropy2_one]
      exact invBinEntropy2_strictMonoOn ⟨hc_pos.le, hc_lt1.le⟩ ⟨zero_le_one, le_rfl⟩ hc_lt1
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hpt : ∀ u : U, binEntropy2 (binConv r p₀) + mglSlope r p₀ * (x u - c) ≤
        binEntropy2 (binConv r (invBinEntropy2 (x u))) := fun u ↦ by
      have h1 := div_le_div_of_nonneg_right (binEntropy_binConv_supporting_line hr0 hr1 hp₀0 hp₀1
          (invBinEntropy2_nonneg (x u)) (invBinEntropy2_le_half (x u))) hlog2.le
      rw [add_div, mul_div_assoc, sub_div, ← binEntropy2_eq_binEntropy_div_log_two,
        ← binEntropy2_eq_binEntropy_div_log_two, ← binEntropy2_eq_binEntropy_div_log_two,
        ← binEntropy2_eq_binEntropy_div_log_two, binEntropy2_invBinEntropy2 (hx u).1 (hx u).2,
        binEntropy2_invBinEntropy2 hc_pos.le hc_lt1.le] at h1
      exact h1
    have hsum := Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) ↦
      mul_le_mul_of_nonneg_left (hpt u) (ENNReal.toReal_nonneg (a := pU u))
    have h1 : ∀ u : U, (pU u).toReal * (binEntropy2 (binConv r p₀) + mglSlope r p₀ * (x u - c)) =
          (pU u).toReal * binEntropy2 (binConv r p₀) +
            mglSlope r p₀ * ((pU u).toReal * x u - (pU u).toReal * c) := fun u ↦ by ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      Finset.sum_sub_distrib, ← Finset.sum_mul, pU.sum_toReal_eq_one] at hsum
    dsimp [c] at hsum; linarith

theorem binEntropy2_binConv_invBinEntropy2_binEntropy2 (r : ℝ) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    binEntropy2 (binConv r (invBinEntropy2 (binEntropy2 a))) = binEntropy2 (binConv r a) := by
  rcases le_total a (1 / 2) with ha | ha
  · rw [invBinEntropy2_binEntropy2 ha0 ha]
  · rw [← binEntropy2_one_sub a, invBinEntropy2_binEntropy2 (by linarith) (by linarith),
      ← binEntropy2_one_sub (binConv r (1 - a))]
    congr 1; simp only [binConv_def]; ring

/-- Canonical sufficient-statistic representation $x \mapsto (x \oplus Z_A, A)$ of a BMS channel
(Definition 1, `\label{def:BMS}`). -/
@[expose] def bmsCanonicalChannel {A : Type*} (pA : PMF A) (a : A → ℝ)
    (ha0 : ∀ i, 0 ≤ a i) (ha1 : ∀ i, a i ≤ 1) : DiscreteChannel (ZMod 2) (ZMod 2 × A) :=
  fun x ↦ pA.bind fun i ↦ (bscCrossover (a i) (ha0 i) (ha1 i) x).map fun z ↦ (z, i)

@[simp] theorem bmsCanonicalChannel_apply {A : Type*} (pA : PMF A) (a : A → ℝ)
    (ha0 : ∀ i, 0 ≤ a i) (ha1 : ∀ i, a i ≤ 1) (x z : ZMod 2) (i : A) :
    bmsCanonicalChannel pA a ha0 ha1 x (z, i) = pA i * bscCrossover (a i) (ha0 i) (ha1 i) x z := by
  classical
  rw [bmsCanonicalChannel, PMF.bind_apply, tsum_eq_single i]
  · rw [PMF.map_apply, tsum_eq_single z]
    · simp
    · intro z' hz'; simp [show (z, i) ≠ (z', i) from fun h ↦ hz' (Prod.ext_iff.mp h).1.symm]
  · intro i' hi'; rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun z' ↦ by
      simp [show (z, i) ≠ (z', i') from fun h ↦ hi' (Prod.ext_iff.mp h).2.symm], mul_zero]

private lemma pmfShannonEntropyReal_bmsMixture {A : Type*} [Fintype A] (pA : PMF A)
    (f : A → PMF (ZMod 2)) (q : PMF (ZMod 2 × A))
    (hq : ∀ z i, (q (z, i)).toReal = (pA i).toReal * (f i z).toReal) :
    pmfShannonEntropyReal q =
      pmfShannonEntropyReal pA + ∑ i : A, (pA i).toReal * pmfShannonEntropyReal (f i) := by
  rw [pmfShannonEntropyReal_def, Fintype.sum_prod_type_right]
  have hcol : ∀ i : A, (∑ z : ZMod 2, Real.negMulLog (q (z, i)).toReal) =
      Real.negMulLog (pA i).toReal + (pA i).toReal * pmfShannonEntropyReal (f i) := fun i ↦ by
    simp_rw [hq, Real.negMulLog_mul, Finset.sum_add_distrib, ← Finset.sum_mul,
      (f i).sum_toReal_eq_one, one_mul, ← Finset.mul_sum, ← pmfShannonEntropyReal_def]
  simp_rw [hcol, Finset.sum_add_distrib, ← pmfShannonEntropyReal_def]

theorem channelMutualInfo_bmsCanonicalChannel {A : Type*} [Fintype A]
    (pA : PMF A) (a : A → ℝ) (ha0 : ∀ i, 0 ≤ a i) (ha1 : ∀ i, a i ≤ 1) (q : PMF (ZMod 2)) :
    channelMutualInfo q (bmsCanonicalChannel pA a ha0 ha1) =
      ∑ i : A, (pA i).toReal * channelMutualInfo q (bscCrossover (a i) (ha0 i) (ha1 i)) := by
  let W := bmsCanonicalChannel pA a ha0 ha1
  have hent_out := pmfShannonEntropyReal_bmsMixture pA
    (fun i ↦ channelOutputPMF q (bscCrossover (a i) (ha0 i) (ha1 i))) (channelOutputPMF q W)
    fun z i ↦ by
      rw [toReal_channelOutputPMF_apply, toReal_channelOutputPMF_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ ↦ by
        rw [bmsCanonicalChannel_apply, ENNReal.toReal_mul]; ring
  have hent_row : ∀ x : ZMod 2, pmfShannonEntropyReal (W x) = pmfShannonEntropyReal pA +
      ∑ i : A, (pA i).toReal * pmfShannonEntropyReal (bscCrossover (a i) (ha0 i) (ha1 i) x) :=
    fun x ↦ pmfShannonEntropyReal_bmsMixture pA (fun i ↦ bscCrossover (a i) (ha0 i) (ha1 i) x)
      (W x) fun z i ↦ by simp [W, ENNReal.toReal_mul]
  have hcond : (∑ x : ZMod 2, (q x).toReal * pmfShannonEntropyReal (W x)) =
      pmfShannonEntropyReal pA + ∑ i : A, (pA i).toReal * ∑ x : ZMod 2, (q x).toReal *
        pmfShannonEntropyReal (bscCrossover (a i) (ha0 i) (ha1 i) x) := by
    simp_rw [hent_row, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, q.sum_toReal_eq_one,
      one_mul, Finset.mul_sum]; congr 1; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring
  simp only [channelMutualInfo_def]
  rw [hent_out, hcond, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- **Definition 1 (`\label{def:BMS}`, BMS channels)**: a binary-input memoryless output-symmetric
(BMS) channel with finite output alphabet `Y` and finite noise-index alphabet `A`. -/
structure BmsChannel (Y A : Type*) [Fintype Y] [Fintype A] where
  /-- Underlying binary-input discrete memoryless channel $W : \mathbb{Z}_2 \to \mathrm{PMF}\,Y$. -/
  W : DiscreteChannel (ZMod 2) Y
  /-- Subchannel index distribution $p_A : \mathrm{PMF}\,A$. -/
  pA : PMF A
  /-- Crossover probability $a_i \in [0, 1]$ of the $i$-th $\mathrm{BSC}(a_i)$ subchannel. -/
  a : A → ℝ
  /-- Nonnegativity $0 \le a_i$ for each subchannel index $i \in A$. -/
  ha0 : ∀ i, 0 ≤ a i
  /-- Upper bound $a_i \le 1$ for each subchannel index $i \in A$. -/
  ha1 : ∀ i, a i ≤ 1
  /-- Degradation from `W` to the canonical subchannel-mixture representation. -/
  degraded_to_canonical : IsDegraded (bmsCanonicalChannel pA a ha0 ha1) W
  /-- Degradation from the canonical subchannel-mixture representation to `W`. -/
  degraded_of_canonical : IsDegraded W (bmsCanonicalChannel pA a ha0 ha1)

/-- Shannon capacity $t = 1 - \sum_{i \in A} p_A(i) h(a_i) \in [0, 1]$ of a BMS channel $M$. -/
@[expose]
def BmsChannel.capacity {Y A : Type*} [Fintype Y] [Fintype A] (M : BmsChannel Y A) : ℝ :=
  1 - ∑ i : A, (M.pA i).toReal * binEntropy2 (M.a i)

theorem BmsChannel.capacity_nonneg {Y A : Type*} [Fintype Y] [Fintype A] (M : BmsChannel Y A) :
    0 ≤ M.capacity := by
  rw [BmsChannel.capacity, sub_nonneg]; exact (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
    (binEntropy2_le_one (M.ha0 i) (M.ha1 i)) ENNReal.toReal_nonneg).trans_eq
    (by simp [M.pA.sum_toReal_eq_one])

theorem BmsChannel.capacity_le_one {Y A : Type*} [Fintype Y] [Fintype A] (M : BmsChannel Y A) :
    M.capacity ≤ 1 := by
  rw [BmsChannel.capacity, sub_le_self_iff]; exact Finset.sum_nonneg fun i _ ↦
    mul_nonneg ENNReal.toReal_nonneg (binEntropy2_nonneg (M.ha0 i) (M.ha1 i))

/-- $n$-fold memoryless mutual information $I_{\mathrm{BMS}}^{(t)}(X^n; Y^n)$ of a BMS channel. -/
@[expose] def BmsChannel.mutualInfo {Y A : Type*} [Fintype Y] [Fintype A] (M : BmsChannel Y A)
    (n : ℕ) (p : PMF (Fin n → ZMod 2)) : ℝ :=
  channelMutualInfo p (dmcExtend n M.W)

theorem BmsChannel.mutualInfo_eq_canonical {Y A : Type*} [Fintype Y] [Fintype A]
    (M : BmsChannel Y A) (n : ℕ) (p : PMF (Fin n → ZMod 2)) :
    M.mutualInfo n p =
      channelMutualInfo p (dmcExtend n (bmsCanonicalChannel M.pA M.a M.ha0 M.ha1)) :=
  le_antisymm ((M.degraded_of_canonical.dmcExtend n).isLessCapable p)
    ((M.degraded_to_canonical.dmcExtend n).isLessCapable p)

/-- Among all BMS channels with capacity $t$, $\mathrm{BSC}^{(t)}$ is less capable than $M$. -/
theorem BmsChannel.isLessCapable_bscChannel {Y A : Type*} [Fintype Y] [Fintype A]
    (M : BmsChannel Y A) : IsLessCapable (bscChannel M.capacity) M.W := fun q ↦ by
  refine le_trans ?_ (M.degraded_to_canonical.isLessCapable q)
  rw [channelMutualInfo_bscChannel q M.capacity_nonneg M.capacity_le_one,
    channelMutualInfo_bmsCanonicalChannel]
  simp_rw [channelMutualInfo_bscCrossover, mul_sub, Finset.sum_sub_distrib]
  rw [show 1 - M.capacity = ∑ i : A, (M.pA i).toReal * binEntropy2 (M.a i) by
    unfold BmsChannel.capacity; ring]
  refine sub_le_sub_right ?_ _
  have hj := binEntropy2_binConv_invBinEntropy2_sum_le
    (pmf_zmod2_toReal_mem_Icc q 1).1 (pmf_zmod2_toReal_mem_Icc q 1).2 M.pA
    (fun i ↦ binEntropy2 (M.a i))
    (fun i ↦ ⟨binEntropy2_nonneg (M.ha0 i) (M.ha1 i), binEntropy2_le_one (M.ha0 i) (M.ha1 i)⟩)
  simp_rw [binEntropy2_binConv_invBinEntropy2_binEntropy2 (q 1).toReal (M.ha0 _) (M.ha1 _)] at hj
  exact hj

/-- Among all BMS channels with capacity $t$, $M$ is less capable than $\mathrm{BEC}(t)$. -/
theorem BmsChannel.isLessCapable_becChannel {Y A : Type*} [Fintype Y] [Fintype A]
    (M : BmsChannel Y A) :
    IsLessCapable M.W (becChannel M.capacity M.capacity_nonneg M.capacity_le_one) := fun q ↦ by
  refine (M.degraded_of_canonical.isLessCapable q).trans ?_
  have hq_ent : pmfEntropyBase 2 q = binEntropy2 (q 1).toReal := by
    rw [pmfEntropyBase_def, Nat.cast_ofNat, ← pmfShannonEntropyReal_def,
      pmfShannonEntropyReal_zmod2, binEntropy2_eq_binEntropy_div_log_two]
  rw [channelMutualInfo_becChannel, hq_ent, channelMutualInfo_bmsCanonicalChannel]
  simp_rw [channelMutualInfo_bscCrossover]
  refine (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ mul_le_mul_of_nonneg_left
    (binEntropy2_binConv_sub_le (pmf_zmod2_toReal_mem_Icc q 1).1
      (pmf_zmod2_toReal_mem_Icc q 1).2 (M.ha0 i) (M.ha1 i))
    ENNReal.toReal_nonneg).trans_eq ?_
  have hterm : ∀ i : A, (M.pA i).toReal * ((1 - binEntropy2 (M.a i)) * binEntropy2 (q 1).toReal) =
        ((M.pA i).toReal - (M.pA i).toReal * binEntropy2 (M.a i)) *
          binEntropy2 (q 1).toReal := fun i ↦ by ring
  simp_rw [hterm, ← Finset.sum_mul, Finset.sum_sub_distrib, M.pA.sum_toReal_eq_one, sub_mul,
    one_mul]
  unfold BmsChannel.capacity
  ring

/-- **$n$-letter BMS capability sandwich** (line 184 & line 278):
$I_{\mathrm{BSC}}^{(t)}(p) \le I(p, M.W^{\otimes n}) \le I_{\mathrm{BEC}}^{(t)}(p)$. -/
theorem BmsChannel.bscMutualInfo_le_and_le_becMutualInfo {Y A : Type*} [Fintype Y] [Fintype A]
    (M : BmsChannel Y A) (n : ℕ) (p : PMF (Fin n → ZMod 2)) :
    bscMutualInfo n M.capacity p ≤ M.mutualInfo n p ∧
      M.mutualInfo n p ≤ becMutualInfo n M.capacity M.capacity_nonneg M.capacity_le_one p :=
  ⟨(M.isLessCapable_bscChannel.dmcExtend n) p, (M.isLessCapable_becChannel.dmcExtend n) p⟩

/-- **Corollary 1 (`\label{cor:BMS1}`)**: for any shifted binary linear code
$C + u \subseteq \{0, 1\}^n$ and any BMS channel $M$ with capacity $t = M.\mathrm{capacity}$,
$\alpha_t \cdot I_{\mathrm{BEC}}^{(\eta_t)}(X^n_{C, u}; Y^n) \le
I_{\mathrm{BMS}}^{(t)}(X^n_{C, u}; Y^n) \le I_{\mathrm{BEC}}^{(t)}(X^n_{C, u}; Y^n)$. -/
theorem cor_bms1 {Y A : Type*} [Fintype Y] [Fintype A] (M : BmsChannel Y A)
    {n : ℕ} (C : LinearCode (ZMod 2) (Fin n)) (u : Fin n → ZMod 2) :
    bscCapSdpiRatio M.capacity *
        becMutualInfo n (bscSdpiCoeff M.capacity) (bscSdpiCoeff_nonneg M.capacity)
          (bscSdpiCoeff_le_one M.capacity) (shiftedLinearCodePMF C u) ≤
      M.mutualInfo n (shiftedLinearCodePMF C u) ∧
    M.mutualInfo n (shiftedLinearCodePMF C u) ≤
      becMutualInfo n M.capacity M.capacity_nonneg M.capacity_le_one
        (shiftedLinearCodePMF C u) := by
  have hmain := bscMutualInfo_shiftedLinearCodePMF_ge C u M.capacity_nonneg M.capacity_le_one
  have hsand := M.bscMutualInfo_le_and_le_becMutualInfo n (shiftedLinearCodePMF C u)
  exact ⟨hmain.trans hsand.1, hsand.2⟩

/-- **Corollary 2 (`\label{cor:BECtbound}`)**: for any shifted binary linear code
$C + u \subseteq \{0, 1\}^n$ and any BMS channel $M$ with capacity $t = M.\mathrm{capacity}$,
$\alpha_t \cdot I_{\mathrm{BEC}}^{(t)}(X^n_{C, u}; Y^n) \le
I_{\mathrm{BMS}}^{(t)}(X^n_{C, u}; Y^n) \le I_{\mathrm{BEC}}^{(t)}(X^n_{C, u}; Y^n)$, and
$\alpha_t > \frac{\log_2 e}{2}$ whenever $0 < t \le 1$. -/
theorem cor_bec_t_bound {Y A : Type*} [Fintype Y] [Fintype A] (M : BmsChannel Y A)
    {n : ℕ} (C : LinearCode (ZMod 2) (Fin n)) (u : Fin n → ZMod 2) :
    (bscCapSdpiRatio M.capacity * becMutualInfo n M.capacity M.capacity_nonneg M.capacity_le_one
          (shiftedLinearCodePMF C u) ≤ M.mutualInfo n (shiftedLinearCodePMF C u) ∧
      M.mutualInfo n (shiftedLinearCodePMF C u) ≤
        becMutualInfo n M.capacity M.capacity_nonneg M.capacity_le_one (shiftedLinearCodePMF C u)) ∧
    (0 < M.capacity → Real.logb 2 (Real.exp 1) / 2 < bscCapSdpiRatio M.capacity) := by
  have hcor1 := cor_bms1 M C u
  rcases eq_or_lt_of_le M.capacity_nonneg with hcap0 | hcap_pos
  · have hbec0 : becMutualInfo n M.capacity M.capacity_nonneg M.capacity_le_one
        (shiftedLinearCodePMF C u) = 0 := by
      rw [becMutualInfo_eq_sum_subsetEntropyBits, ← hcap0]
      refine Finset.sum_eq_zero fun S _ ↦ ?_
      by_cases hS : S = ∅
      · rw [hS, subsetEntropyBits_empty, mul_zero]
      · have hcard0 : S.card ≠ 0 :=
          Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hS)
        rw [bernoulliSubsetWeight_def, zero_pow hcard0, zero_mul, zero_mul]
    have hnn : 0 ≤ M.mutualInfo n (shiftedLinearCodePMF C u) :=
      channelMutualInfo_nonneg (shiftedLinearCodePMF C u) (dmcExtend n M.W)
    exact ⟨⟨by rw [hbec0, mul_zero]; exact hnn, hcor1.2⟩,
      fun hpos ↦ absurd hcap0.symm hpos.ne'⟩
  · have hmono := becMutualInfo_mono n (shiftedLinearCodePMF C u) M.capacity_nonneg
      (le_bscSdpiCoeff M.capacity_nonneg M.capacity_le_one) (bscSdpiCoeff_le_one M.capacity)
    have hle := mul_le_mul_of_nonneg_left hmono (bscCapSdpiRatio_nonneg hcap_pos M.capacity_le_one)
    exact ⟨⟨hle.trans hcor1.1, hcor1.2⟩,
      fun _ ↦ half_logb_exp_lt_bscCapSdpiRatio hcap_pos M.capacity_le_one⟩

/-- Concrete instantiation of `BmsChannel` for $\mathrm{BSC}^{(t)}$ with noise alphabet `Unit`. -/
def bscBmsChannel (t : ℝ) : BmsChannel (ZMod 2) Unit where
  W := bscChannel t
  pA := PMF.pure ()
  a _ := invBinEntropy2 (1 - t)
  ha0 _ := invBinEntropy2_nonneg (1 - t)
  ha1 _ := invBinEntropy2_le_one (1 - t)
  degraded_to_canonical := ⟨fun x ↦ PMF.pure (x, ()), by
    ext x ⟨z, u⟩; cases u
    simp [bmsCanonicalChannel, bscChannel_def, channelComp_apply, PMF.bind_apply]⟩
  degraded_of_canonical := ⟨fun p ↦ PMF.pure p.1, by
    ext x z; rw [channelComp_apply, bmsCanonicalChannel, PMF.pure_bind, PMF.bind_map]
    simp [bscChannel_def]⟩

@[simp] theorem bscBmsChannel_capacity {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (bscBmsChannel t).capacity = t := by
  simp [BmsChannel.capacity, bscBmsChannel,
    binEntropy2_invBinEntropy2 (sub_nonneg.mpr ht1) (sub_le_self 1 ht0)]

/-! ### Section 3: Section IV — Applications (Definition 2 and Theorem 3) -/

/-- Uniform distribution $X^n_C \sim \mathrm{Uniform}(C)$ on a nonempty binary code
$C \subseteq \{0, 1\}^n$. -/
def codePMF {n : ℕ} (C : Set (Fin n → ZMod 2)) (hC : C.Nonempty) : PMF (Fin n → ZMod 2) := by
  classical
  have : Nonempty C := hC.to_subtype
  exact (PMF.uniformFintype C).map Subtype.val

/-- Pointwise evaluation of `codePMF C hC` at `x : Fin n → ZMod 2`. -/
theorem codePMF_apply {n : ℕ} (C : Set (Fin n → ZMod 2)) (hC : C.Nonempty)
    [inst : DecidablePred (· ∈ C)] (x : Fin n → ZMod 2) :
    codePMF C hC x = if x ∈ C then (Nat.card C : ℝ≥0∞)⁻¹ else 0 := by
  classical
  rw [codePMF]; obtain rfl := Subsingleton.elim (Classical.decPred (· ∈ C)) inst
  rw [PMF.map_apply, Nat.card_eq_fintype_card]
  by_cases hx : x ∈ C
  · simp only [hx, ↓reduceIte]; rw [tsum_eq_single (⟨x, hx⟩ : C)]
    · simp
    · rintro ⟨c, hc⟩ hne; simp [show x ≠ c from fun h ↦ hne (Subtype.ext h.symm)]
  · simp only [hx, ↓reduceIte]; exact tsum_eq_zero_iff.mpr fun ⟨c, hc⟩ ↦ by
      simp [show x ≠ c from fun h ↦ hx (h ▸ hc)]

/-- Uniform distribution $X^n_C \sim \mathrm{Uniform}(C)$ on an unshifted binary linear code
$C \subseteq \{0, 1\}^n$ (`shiftedLinearCodePMF C 0`). -/
@[expose] def linearCodePMF {n : ℕ} (C : LinearCode (ZMod 2) (Fin n)) : PMF (Fin n → ZMod 2) :=
  shiftedLinearCodePMF C 0

/-- For a binary linear code $C$, `codePMF (C : Set _)` coincides with `linearCodePMF C`. -/
theorem codePMF_linearCode {n : ℕ} (C : LinearCode (ZMod 2) (Fin n))
    (hC : (C : Set (Fin n → ZMod 2)).Nonempty) :
    codePMF (C : Set (Fin n → ZMod 2)) hC = linearCodePMF C := by
  classical
  ext x; rw [codePMF_apply, linearCodePMF, shiftedLinearCodePMF_apply, sub_zero]
  have hcard : Nat.card (C : Set (Fin n → ZMod 2)) = Fintype.card C := by
    rw [← Nat.card_eq_fintype_card]; rfl
  rw [hcard]; by_cases hx : x ∈ C <;> simp [hx]

/-- For a binary linear code $C \subseteq \{0, 1\}^n$, $\frac{1}{n}\log_2 |C| =
\frac{\dim_{\mathbb{F}_2}(C)}{n}$. -/
theorem logb_natCard_linearCode_div {n : ℕ} (C : LinearCode (ZMod 2) (Fin n)) :
    Real.logb 2 (Nat.card (C : Set (Fin n → ZMod 2)) : ℝ) / n =
      (Module.finrank (ZMod 2) C : ℝ) / n := by
  have hcard : Nat.card (C : Set (Fin n → ZMod 2)) = 2 ^ Module.finrank (ZMod 2) C := by
    change Nat.card C = 2 ^ Module.finrank (ZMod 2) C
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
  rw [hcard, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num), mul_one]

/-- **Definition 2 (Section IV, line 481)**: a nonempty binary code $C \subseteq \{0, 1\}^n$
($n \ge 1$) of rate $R = \frac{1}{n} \log_2 |C| \in [0, 1)$ is
$\varepsilon$-information-capacity achieving for the BEC if for any $t \in (R, 1]$ we have
$I_{\mathrm{BEC}}^{(t)}(X^n_C; Y^n) \ge n(R - \varepsilon)$ where $X^n_C \sim \mathrm{Uniform}(C)$.
-/
@[expose] def IsEpsInfoCapAchievingBEC {n : ℕ} (C : Set (Fin n → ZMod 2)) (R ε : ℝ) : Prop :=
  ∃ (hC : C.Nonempty), 0 < n ∧ Real.logb 2 (Nat.card C : ℝ) / n = R ∧ R < 1 ∧
    ∀ (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1),
      R < t → (n : ℝ) * (R - ε) ≤ becMutualInfo n t ht0 ht1 (codePMF C hC)

/-- By polynomial continuity of $t \mapsto I_{\mathrm{BEC}}^{(t)}(X^n_C; Y^n)$, a code satisfying
Definition 2 (`IsEpsInfoCapAchievingBEC C R ε`) with $R \in [0, 1)$ also satisfies the lower bound
$I_{\mathrm{BEC}}^{(R)}(X^n_C; Y^n) \ge n(R - \varepsilon)$ at the threshold $t = R = \eta_{t^*}$
(Eq. (30), line 499). -/
theorem IsEpsInfoCapAchievingBEC.le_becMutualInfo_of_ge {n : ℕ}
    {C : Set (Fin n → ZMod 2)} {R ε : ℝ} (hC : IsEpsInfoCapAchievingBEC C R ε)
    (hne : C.Nonempty) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hRt : R ≤ t) :
    (n : ℝ) * (R - ε) ≤ becMutualInfo n t ht0 ht1 (codePMF C hne) := by
  rcases hC with ⟨_, _, _, hR1, hbound⟩
  rcases lt_or_eq_of_le hRt with hlt | rfl
  · exact hbound t ht0 ht1 hlt
  · let f : ℝ → ℝ := fun s ↦
      ∑ S : Finset (Fin n), bernoulliSubsetWeight s S * subsetEntropyBits (codePMF C hne) S
    have hf_closed : IsClosed {s : ℝ | (n : ℝ) * (R - ε) ≤ f s} :=
      isClosed_le continuous_const
        (continuous_sum_bernoulliSubsetWeight_subsetEntropyBits n (codePMF C hne))
    have hsub : Ioc R 1 ⊆ {s : ℝ | (n : ℝ) * (R - ε) ≤ f s} := fun s ⟨hst, hs1⟩ ↦ by
      have hs0 : 0 ≤ s := ht0.trans hst.le
      change (n : ℝ) * (R - ε) ≤ f s
      dsimp [f]
      rw [← becMutualInfo_eq_sum_subsetEntropyBits n hs0 hs1 (codePMF C hne)]
      exact hbound s hs0 hs1 hst
    have hcl := hf_closed.closure_subset_iff.mpr hsub
    rw [closure_Ioc hR1.ne] at hcl
    have hmem : R ∈ Icc R 1 := ⟨le_rfl, ht1⟩
    have hft := hcl hmem
    change (n : ℝ) * (R - ε) ≤ f R at hft
    dsimp [f] at hft
    rwa [← becMutualInfo_eq_sum_subsetEntropyBits n ht0 ht1 (codePMF C hne)] at hft

/-- Threshold capacity $t^*(R) = 1 - h\left(\frac{1 - \sqrt{R}}{2}\right)$ for rate $R$
(Section IV, line 497). -/
@[expose] def becRateThreshold (R : ℝ) : ℝ :=
  1 - binEntropy2 ((1 - Real.sqrt R) / 2)

theorem becRateThreshold_mem_Icc {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R ≤ 1) :
    becRateThreshold R ∈ Icc (0 : ℝ) 1 := by
  have hs0 : 0 ≤ Real.sqrt R := Real.sqrt_nonneg R
  have hsq : Real.sqrt R ^ 2 = R := Real.sq_sqrt hR0
  have hs1 : Real.sqrt R ≤ 1 := by nlinarith
  have hp0 : 0 ≤ (1 - Real.sqrt R) / 2 := by linarith
  have hp1 : (1 - Real.sqrt R) / 2 ≤ 1 := by linarith
  unfold becRateThreshold
  exact ⟨sub_nonneg.mpr (binEntropy2_le_one hp0 hp1),
    sub_le_self 1 (binEntropy2_nonneg hp0 hp1)⟩

@[simp] theorem bscSdpiCoeff_becRateThreshold {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R ≤ 1) :
    bscSdpiCoeff (becRateThreshold R) = R :=
  bscSdpiCoeff_one_sub_binEntropy2 hR0 hR1

/-- **Theorem 3 (Section IV, line 486, Eq. (29))**: for any binary linear code
$C \subseteq \{0, 1\}^n$ of rate $R \in (0, 1)$ that is $\varepsilon$-information-capacity
achieving for the BEC (`IsEpsInfoCapAchievingBEC (C : Set _) R ε`), and any BSC capacity
$t \in [0, 1]$,
$$I_{\mathrm{BSC}}^{(t)}(X^n_C; Y^n) \ge n\left(1 - \frac{\varepsilon}{R}\right) \cdot
\begin{cases} t & \text{if } t < 1 - h\left(\frac{1 - \sqrt{R}}{2}\right), \\
\frac{t R}{\eta_t} & \text{if } t \ge 1 - h\left(\frac{1 - \sqrt{R}}{2}\right). \end{cases}$$ -/
theorem thm_applications_bsc_lower_bound {n : ℕ} (C : LinearCode (ZMod 2) (Fin n))
    {R ε t : ℝ} (hR0 : 0 < R) (hR1 : R < 1)
    (hC : IsEpsInfoCapAchievingBEC (C : Set (Fin n → ZMod 2)) R ε)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (n : ℝ) * (1 - ε / R) *
        (if t < 1 - binEntropy2 ((1 - Real.sqrt R) / 2) then t
         else t * R / bscSdpiCoeff t) ≤
      bscMutualInfo n t (linearCodePMF C) := by
  let tStar := becRateThreshold R
  have htStar_mem : tStar ∈ Icc (0 : ℝ) 1 := becRateThreshold_mem_Icc hR0.le hR1.le
  have hη_tStar : bscSdpiCoeff tStar = R := bscSdpiCoeff_becRateThreshold hR0.le hR1.le
  have hmain := (thm_main C 0 ht0 ht1).1
  change t * (becMutualInfo n (bscSdpiCoeff t) (bscSdpiCoeff_nonneg t) (bscSdpiCoeff_le_one t)
      (linearCodePMF C) / bscSdpiCoeff t) ≤ bscMutualInfo n t (linearCodePMF C) at hmain
  have hR_rewrite : (n : ℝ) * (R - ε) = (n : ℝ) * (1 - ε / R) * R := by
    field_simp [hR0.ne']
  change (n : ℝ) * (1 - ε / R) * (if t < tStar then t else t * R / bscSdpiCoeff t) ≤ _
  split_ifs with hlt
  · rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · linarith
    · have hη_pos : 0 < bscSdpiCoeff t := bscSdpiCoeff_pos ht_pos ht1
      have hη_le : bscSdpiCoeff t ≤ R := by
        rw [← hη_tStar]
        exact bscSdpiCoeff_monoOn ⟨ht0, ht1⟩ htStar_mem hlt.le
      have hbec_R : (n : ℝ) * (1 - ε / R) ≤
          becMutualInfo n R hR0.le hR1.le (linearCodePMF C) / R := by
        rw [le_div_iff₀ hR0, ← hR_rewrite, ← codePMF_linearCode C ⟨0, C.zero_mem⟩]
        exact hC.le_becMutualInfo_of_ge ⟨0, C.zero_mem⟩ hR0.le hR1.le le_rfl
      have hmono := becMutualInfo_div_le_becMutualInfo_div n (linearCodePMF C) hη_pos hη_le hR1.le
      have hstep := mul_le_mul_of_nonneg_left (hbec_R.trans hmono) ht0
      linarith
  · have hge : tStar ≤ t := not_lt.mp hlt
    have hStar_pos : 0 < tStar := by
      by_contra! hle0
      have h0 : tStar = 0 := le_antisymm hle0 htStar_mem.1
      rw [h0, bscSdpiCoeff_zero] at hη_tStar
      linarith
    have ht_pos : 0 < t := hStar_pos.trans_le hge
    have hη_pos : 0 < bscSdpiCoeff t := bscSdpiCoeff_pos ht_pos ht1
    have hR_le_η : R ≤ bscSdpiCoeff t := by
      rw [← hη_tStar]
      exact bscSdpiCoeff_monoOn htStar_mem ⟨ht0, ht1⟩ hge
    have hbec_η : (n : ℝ) * (1 - ε / R) * R ≤
        becMutualInfo n (bscSdpiCoeff t) (bscSdpiCoeff_nonneg t) (bscSdpiCoeff_le_one t)
          (linearCodePMF C) := by
      rw [← hR_rewrite, ← codePMF_linearCode C ⟨0, C.zero_mem⟩]
      exact hC.le_becMutualInfo_of_ge ⟨0, C.zero_mem⟩
        (bscSdpiCoeff_nonneg t) (bscSdpiCoeff_le_one t) hR_le_η
    have hdiv := div_le_div_of_nonneg_right hbec_η hη_pos.le
    have hmul := mul_le_mul_of_nonneg_left hdiv ht0
    have halg : (n : ℝ) * (1 - ε / R) * (t * R / bscSdpiCoeff t) =
        t * ((n : ℝ) * (1 - ε / R) * R / bscSdpiCoeff t) := by ring
    linarith

/-- By monotonicity of $t \mapsto I_{\mathrm{BEC}}^{(t)}(X^n_C; Y^n)$, a nonempty binary code $C$
of length $n \ge 1$ and rate $R \in [0, 1)$ achieves `IsEpsInfoCapAchievingBEC C R ε` whenever
$n(R - \varepsilon) \le I_{\mathrm{BEC}}^{(R)}(X^n_C; Y^n)$. -/
theorem isEpsInfoCapAchievingBEC_of_becMutualInfo_ge {n : ℕ}
    (C : Set (Fin n → ZMod 2)) (hne : C.Nonempty) {R ε : ℝ} (hn : 0 < n)
    (hrate : Real.logb 2 (Nat.card C : ℝ) / n = R) (hR0 : 0 ≤ R) (hR1 : R < 1)
    (hge : (n : ℝ) * (R - ε) ≤ becMutualInfo n R hR0 hR1.le (codePMF C hne)) :
    IsEpsInfoCapAchievingBEC C R ε :=
  ⟨hne, hn, hrate, hR1, fun _ _ ht1 hRt ↦
    hge.trans (becMutualInfo_mono n (codePMF C hne) hR0 hRt.le ht1)⟩

/-- Characterization of `IsEpsInfoCapAchievingBEC` specialized to a binary linear code `C`. -/
theorem isEpsInfoCapAchievingBEC_linearCode_iff {n : ℕ}
    (C : LinearCode (ZMod 2) (Fin n)) {R ε : ℝ} :
    IsEpsInfoCapAchievingBEC (C : Set (Fin n → ZMod 2)) R ε ↔
      0 < n ∧ (Module.finrank (ZMod 2) C : ℝ) / n = R ∧ R < 1 ∧
        ∀ (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1),
          R < t → (n : ℝ) * (R - ε) ≤ becMutualInfo n t ht0 ht1 (linearCodePMF C) := by
  constructor
  · rintro ⟨hC, hn, hrate, hR1, hbound⟩
    refine ⟨hn, (logb_natCard_linearCode_div C).symm.trans hrate, hR1, fun t ht0 ht1 hRt ↦ ?_⟩
    rw [← codePMF_linearCode C hC]; exact hbound t ht0 ht1 hRt
  · rintro ⟨hn, hrate, hR1, hbound⟩
    refine ⟨⟨0, C.zero_mem⟩, hn, (logb_natCard_linearCode_div C).trans hrate, hR1,
      fun t ht0 ht1 hRt ↦ ?_⟩
    rw [codePMF_linearCode C ⟨0, C.zero_mem⟩]; exact hbound t ht0 ht1 hRt

/-- Non-degenerate joint-hypothesis witness for `IsEpsInfoCapAchievingBEC` and
`thm_applications_bsc_lower_bound` on the $[2, 1]$ binary repetition code. -/
example :
    ∃ (n : ℕ) (C : LinearCode (ZMod 2) (Fin n)) (R ε t : ℝ),
      C ≠ ⊥ ∧ C ≠ ⊤ ∧ 0 < R ∧ R < 1 ∧ 0 ≤ t ∧ t ≤ 1 ∧
        IsEpsInfoCapAchievingBEC (C : Set (Fin n → ZMod 2)) R ε ∧
        (n : ℝ) * (1 - ε / R) *
            (if t < 1 - binEntropy2 ((1 - Real.sqrt R) / 2) then t
             else t * R / bscSdpiCoeff t) ≤
          bscMutualInfo n t (linearCodePMF C) := by
  classical
  let v : Fin 2 → ZMod 2 := fun _ ↦ 1
  let C : LinearCode (ZMod 2) (Fin 2) := Submodule.span (ZMod 2) {v}
  have hv_ne : v ≠ 0 := fun h ↦ by simpa [v] using congrFun h 0
  have hv_mem : v ∈ C := Submodule.subset_span (Set.mem_singleton v)
  have hC_bot : C ≠ ⊥ := fun h ↦ hv_ne (by simpa [h] using hv_mem)
  have hC_top : C ≠ ⊤ := by
    intro h
    have hw : (fun i : Fin 2 ↦ if i = 0 then (1 : ZMod 2) else 0) ∈ C := by rw [h]; trivial
    rcases Submodule.mem_span_singleton.mp hw with ⟨a, ha⟩
    have h0 : a * 1 = 1 := by simpa [v] using congrFun ha 0
    have h1 : a * 1 = 0 := by simpa [v] using congrFun ha 1
    exact one_ne_zero (h0.symm.trans h1)
  have hrank : Module.finrank (ZMod 2) C = 1 := finrank_span_singleton hv_ne
  have hrate : (Module.finrank (ZMod 2) C : ℝ) / (2 : ℕ) = 1 / 2 := by
    rw [hrank]; norm_num
  let e : ZMod 2 ≃ C :=
    { toFun := fun a ↦ ⟨a • v, Submodule.smul_mem C a hv_mem⟩
      invFun := fun x ↦ x.1 0
      left_inv := fun a ↦ by simp [v]
      right_inv := fun ⟨x, hx⟩ ↦ by
        rcases Submodule.mem_span_singleton.mp hx with ⟨a, rfl⟩
        ext i; simp [v] }
  have hcard : ∀ [inst : Fintype C], @Fintype.card C inst = 2 := fun [inst : Fintype C] ↦
    (@Fintype.card_congr _ _ _ inst e).symm.trans (by decide)
  let p := linearCodePMF C
  have hS0 : subsetEntropyBits p {0} = 1 := by
    let ev0 : (({0} : Finset (Fin 2)) → ZMod 2) → ZMod 2 := fun f ↦ f ⟨0, by simp⟩
    have hev0 : Function.Injective ev0 := fun f g h ↦ funext fun ⟨i, hi⟩ ↦ by
      have hi0 : i = 0 := Finset.mem_singleton.mp hi
      subst hi0; exact h
    rw [subsetEntropyBits_eq_pmfShannonEntropyReal_div,
      ← pmfShannonEntropyReal_map_of_injective (p.map ({0} : Finset (Fin 2)).restrict) hev0,
      PMF.map_comp]
    have hcomp : ev0 ∘ ({0} : Finset (Fin 2)).restrict = fun x : Fin 2 → ZMod 2 ↦ x 0 := rfl
    rw [hcomp]
    dsimp [p]
    rw [linearCodePMF,
      map_coord_shiftedLinearCodePMF_of_exists_ne_zero C 0 0 ⟨v, hv_mem, by simp [v]⟩,
      ← pmfEntropyBase_two_uniformFintype_zmod2, pmfEntropyBase_def, Nat.cast_ofNat,
      ← pmfShannonEntropyReal_def]
  have hS1 : subsetEntropyBits p {1} = 1 := by
    let ev1 : (({1} : Finset (Fin 2)) → ZMod 2) → ZMod 2 := fun f ↦ f ⟨1, by simp⟩
    have hev1 : Function.Injective ev1 := fun f g h ↦ funext fun ⟨i, hi⟩ ↦ by
      have hi1 : i = 1 := Finset.mem_singleton.mp hi
      subst hi1; exact h
    rw [subsetEntropyBits_eq_pmfShannonEntropyReal_div,
      ← pmfShannonEntropyReal_map_of_injective (p.map ({1} : Finset (Fin 2)).restrict) hev1,
      PMF.map_comp]
    have hcomp : ev1 ∘ ({1} : Finset (Fin 2)).restrict = fun x : Fin 2 → ZMod 2 ↦ x 1 := rfl
    rw [hcomp]
    dsimp [p]
    rw [linearCodePMF,
      map_coord_shiftedLinearCodePMF_of_exists_ne_zero C 0 1 ⟨v, hv_mem, by simp [v]⟩,
      ← pmfEntropyBase_two_uniformFintype_zmod2, pmfEntropyBase_def, Nat.cast_ofNat,
      ← pmfShannonEntropyReal_def]
  have hSuniv : subsetEntropyBits p Finset.univ = 1 := by
    rw [subsetEntropyBits_univ, pmfEntropyBase_def, Nat.cast_ofNat, ← pmfShannonEntropyReal_def,
      pmfShannonEntropyReal_def]
    have hterm : ∀ x : Fin 2 → ZMod 2, Real.negMulLog (p x).toReal =
        if x ∈ C then Real.negMulLog (1 / 2) else 0 := fun x ↦ by
      dsimp [p]; rw [linearCodePMF, shiftedLinearCodePMF_apply]
      by_cases hx : x ∈ C
      · simp [hx, hcard, one_div]
      · simp [hx]
    simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      ← Fintype.card_subtype (· ∈ C), hcard, Nat.cast_ofNat, Real.negMulLog_def,
      one_div, Real.log_inv]
    have hlog2 : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
    field_simp [hlog2]
  have hsum_ge :
      ∑ S ∈ ({({0} : Finset (Fin 2)), {1}, Finset.univ} : Finset (Finset (Fin 2))),
          bernoulliSubsetWeight (1 / 2) S * subsetEntropyBits p S ≤
        becMutualInfo 2 (1 / 2) (by norm_num) (by norm_num) p := by
    rw [becMutualInfo_eq_sum_subsetEntropyBits]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun S _ _ ↦
      mul_nonneg (bernoulliSubsetWeight_nonneg (by norm_num) (by norm_num) S)
        (subsetEntropyBits_nonneg p S)
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    hS0, hS1, hSuniv] at hsum_ge
  have hw0 : bernoulliSubsetWeight (1 / 2 : ℝ) ({0} : Finset (Fin 2)) = 1 / 4 := by
    simp [bernoulliSubsetWeight_def]; norm_num
  have hw1 : bernoulliSubsetWeight (1 / 2 : ℝ) ({1} : Finset (Fin 2)) = 1 / 4 := by
    simp [bernoulliSubsetWeight_def]; norm_num
  have hwU : bernoulliSubsetWeight (1 / 2 : ℝ) (Finset.univ : Finset (Fin 2)) = 1 / 4 := by
    simp [bernoulliSubsetWeight_def]; norm_num
  rw [hw0, hw1, hwU] at hsum_ge
  have hge : ((2 : ℕ) : ℝ) * (1 / 2 - 1 / 8) ≤
      becMutualInfo 2 (1 / 2) (by norm_num) (by norm_num) p := by linarith
  have hC : IsEpsInfoCapAchievingBEC (C : Set (Fin 2 → ZMod 2)) (1 / 2) (1 / 8) :=
    (isEpsInfoCapAchievingBEC_linearCode_iff C).mpr
      ⟨by decide, hrate, by norm_num, fun _ _ ht1 hRt ↦
        hge.trans (becMutualInfo_mono 2 (linearCodePMF C) (by norm_num) hRt.le ht1)⟩
  exact ⟨2, C, 1 / 2, 1 / 8, 1 / 2, hC_bot, hC_top, by norm_num, by norm_num, by norm_num,
    by norm_num, hC,
    thm_applications_bsc_lower_bound C (by norm_num) (by norm_num) hC (by norm_num) (by norm_num)⟩

/-- Non-degenerate nonlinear-code witness for `IsEpsInfoCapAchievingBEC`:
$C = \{(0,0,0), (1,1,0), (1,0,1)\} \subseteq \{0,1\}^3$ of rate $R = \frac{\log_2 3}{3}$. -/
example :
    ∃ (C : Set (Fin 3 → ZMod 2)) (R ε : ℝ),
      (¬ ∃ L : LinearCode (ZMod 2) (Fin 3), (L : Set (Fin 3 → ZMod 2)) = C) ∧
      0 < R ∧ R < 1 ∧ 0 < ε ∧ ε < R ∧ IsEpsInfoCapAchievingBEC C R ε := by
  classical
  let S : Finset (Fin 3 → ZMod 2) := {![0, 0, 0], ![1, 1, 0], ![1, 0, 1]}
  let C : Set (Fin 3 → ZMod 2) := S
  have hScard : S.card = 3 := by decide
  have hCcard : C.ncard = 3 := by simpa [C] using hScard
  have hcard : Nat.card C = 3 := by rw [Nat.card_coe_set_eq]; exact hCcard
  have hne : C.Nonempty := ⟨![0, 0, 0], by simp [C, S]⟩
  have hnonlin : ¬ ∃ L : LinearCode (ZMod 2) (Fin 3), (L : Set (Fin 3 → ZMod 2)) = C := by
    rintro ⟨L, hL⟩
    have h1 : ![1, 1, 0] ∈ L := by rw [← SetLike.mem_coe, hL]; simp [C, S]
    have h2 : ![1, 0, 1] ∈ L := by rw [← SetLike.mem_coe, hL]; simp [C, S]
    have hsum : ![1, 1, 0] + ![1, 0, 1] ∈ L := L.add_mem h1 h2
    have hsumC : (![1, 1, 0] + ![1, 0, 1] : Fin 3 → ZMod 2) ∈ S := by
      rw [← SetLike.mem_coe, hL] at hsum; exact hsum
    revert hsumC; decide
  let R : ℝ := Real.logb 2 3 / 3
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_pos : 0 < Real.logb 2 3 := Real.logb_pos (by norm_num) (by norm_num)
  have hlog_gt : 3 / 2 < Real.logb 2 3 := by
    rw [Real.logb, lt_div_iff₀ hlog2]
    have hpow : (2 : ℝ) ^ (3 : ℕ) < (3 : ℝ) ^ (2 : ℕ) := by norm_num
    have hlogpow : Real.log ((2 : ℝ) ^ (3 : ℕ)) < Real.log ((3 : ℝ) ^ (2 : ℕ)) :=
      Real.log_lt_log (by positivity) hpow
    simp only [Real.log_pow, Nat.cast_ofNat] at hlogpow; linarith
  have hlog_lt : Real.logb 2 3 < 3 := by
    rw [Real.logb, div_lt_iff₀ hlog2]
    have hpow : (3 : ℝ) < (2 : ℝ) ^ (3 : ℕ) := by norm_num
    have hlogpow : Real.log (3 : ℝ) < Real.log ((2 : ℝ) ^ (3 : ℕ)) :=
      Real.log_lt_log (by positivity) hpow
    simp only [Real.log_pow, Nat.cast_ofNat] at hlogpow; linarith
  have hR0 : 0 < R := div_pos hlog_pos (by norm_num)
  have hR_gt_half : 1 / 2 < R := by dsimp [R]; linarith
  have hR1 : R < 1 := by dsimp [R]; linarith
  have hrate : Real.logb 2 (Nat.card C : ℝ) / (3 : ℕ) = R := by
    rw [hcard]; norm_num [R]
  let p := codePMF C hne
  have hSuniv : subsetEntropyBits p Finset.univ = Real.logb 2 3 := by
    rw [subsetEntropyBits_univ, pmfEntropyBase_def, Nat.cast_ofNat, ← pmfShannonEntropyReal_def,
      pmfShannonEntropyReal_def]
    have hterm : ∀ x : Fin 3 → ZMod 2, Real.negMulLog (p x).toReal =
        if x ∈ S then Real.negMulLog (1 / 3) else 0 := fun x ↦ by
      dsimp [p]; rw [codePMF_apply]
      by_cases hx : x ∈ S
      · have hxC : x ∈ C := hx
        simp [hx, hxC, hCcard, one_div]
      · have hxC : x ∉ C := hx
        simp [hx, hxC]
    simp_rw [hterm, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul, hScard, Nat.cast_ofNat, Real.negMulLog_def,
      one_div, Real.log_inv]
    rw [Real.logb]; field_simp [hlog2.ne']
  have hge : ((3 : ℕ) : ℝ) * (R - (R - 1 / 16)) ≤ becMutualInfo 3 R hR0.le hR1.le p := by
    have hle : bernoulliSubsetWeight R (Finset.univ : Finset (Fin 3)) *
          subsetEntropyBits p Finset.univ ≤
        becMutualInfo 3 R hR0.le hR1.le p := by
      rw [becMutualInfo_eq_sum_subsetEntropyBits]
      exact Finset.single_le_sum (fun T _ ↦
        mul_nonneg (bernoulliSubsetWeight_nonneg hR0.le hR1.le T) (subsetEntropyBits_nonneg p T))
        (Finset.mem_univ Finset.univ)
    have hwU : (1 / 8 : ℝ) ≤ bernoulliSubsetWeight R (Finset.univ : Finset (Fin 3)) := by
      rw [bernoulliSubsetWeight_def, Finset.card_univ, Fintype.card_fin, tsub_self, pow_zero,
        mul_one]
      have : (1 / 2 : ℝ) ^ 3 ≤ R ^ 3 := pow_le_pow_left₀ (by norm_num) hR_gt_half.le 3
      linarith
    have hprod : (1 / 8 : ℝ) * (3 / 2) ≤
        bernoulliSubsetWeight R (Finset.univ : Finset (Fin 3)) *
          subsetEntropyBits p Finset.univ := by
      rw [hSuniv]
      exact mul_le_mul hwU hlog_gt.le (by norm_num)
        (bernoulliSubsetWeight_nonneg hR0.le hR1.le _)
    have : ((3 : ℕ) : ℝ) * (R - (R - 1 / 16)) = 3 / 16 := by norm_num
    linarith
  exact ⟨C, R, R - 1 / 16, hnonlin, hR0, hR1, by linarith, by linarith,
    isEpsInfoCapAchievingBEC_of_becMutualInfo_ge C hne (by decide) hrate hR0.le hR1 hge⟩

end Papers.arxiv_2401_14710

end
