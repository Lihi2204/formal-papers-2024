module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Félix del Teso, Julio D. Rossi, "Game
   theoretical asymptotic mean value properties for non-homogeneous p-Laplace problems",
   arXiv:2412.19410, https://arxiv.org/abs/2412.19410, DOI:
   https://doi.org/10.1007/s00526-025-03181-5. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/
public import «Papers».arxiv_2412_19410.GameMeasure
import Mathlib.Probability.Martingale.OptionalStopping
import Mathlib.MeasureTheory.Integral.DominatedConvergence
/-! # The `p`-Laplacian Gambling House: Optimal Strategies and Game Value Characterization
Sections 2.2 (`main.tex` L751–812) and 6 (`main.tex` L1741–1867) of del Teso and Rossi
(`arXiv:2412.19410v1`): Borel measurable `δ`-optimal ball and parameter selectors, optional
stopping, and the game value characterization (`teo.valor.DPP` and the general sign-changing
Theorem of Section 2.2), proved under standard Lean axioms. -/
public section
noncomputable section
namespace Papers.arxiv_2412_19410
open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal Pointwise ProbabilityTheory Topology
local notation "Euc " d:max => EuclideanSpace ℝ (Fin d)
local notation "Hist(" d ", " k ")" => Finset.Iic k → EuclideanSpace ℝ (Fin d)
local notation "Traj(" d ", " κ ", " k ")" =>
  ProbabilityTheory.Kernel.traj (X := fun _ : ℕ ↦ EuclideanSpace ℝ (Fin d)) κ k
local notation "gball(" d ", " p ", " x ", " r ")" => ball x (gammaParam d p * r)
local notation "rPos(" p ", " ε ", " c ")" => ε ^ 2 * c ^ (1 - alphaParam p)
local notation "rTow(" p ", " ε ", " c ")" => ε * c ^ (-alphaParam p / 2)
local notation "posCand(" d ", " p ", " ε ", " φ ", " x ", " c ")" =>
  alphaParam p * sSup (Set.image φ (ball x rPos(p, ε, c))) +
    (1 - alphaParam p) * tugOfWarMean d p rTow(p, ε, c) φ x
local notation "negCand(" d ", " p ", " ε ", " φ ", " x ", " c ")" =>
  alphaParam p * sInf (Set.image φ (ball x rPos(p, ε, c))) +
    (1 - alphaParam p) * tugOfWarMean d p rTow(p, ε, c) φ x
/-! ### Section 3: Borel Measurable `δ`-Optimal Selectors and Optimal Player-I Strategy -/
private lemma lsc_sSup_ball {Z : Type*} [TopologicalSpace Z] {d : ℕ} {φ : Euc d → ℝ} {B : ℝ}
    (hB : ∀ y, |φ y| ≤ B) {x : Z → Euc d} (hx : Continuous x) {r : Z → ℝ} (hr : Continuous r)
    (hr_pos : ∀ z, 0 < r z) : LowerSemicontinuous (fun z ↦ sSup (φ '' ball (x z) (r z))) :=
  lowerSemicontinuous_iff_isOpen_preimage.mpr fun _ ↦ isOpen_iff_forall_mem_open.mpr fun z₀ hz₀ ↦
    let ⟨_, ⟨y, hy, rfl⟩, hty⟩ := (lt_csSup_iff
      ⟨B, by rintro _ ⟨y, _, rfl⟩; exact (le_abs_self _).trans (hB y)⟩
      ((nonempty_ball.mpr (hr_pos z₀)).image φ)).mp hz₀
    ⟨{z | dist y (x z) < r z}, fun _ hz ↦ hty.trans_le (le_csSup
      ⟨B, by rintro _ ⟨w, _, rfl⟩; exact (le_abs_self _).trans (hB w)⟩
      (mem_image_of_mem φ hz)), isOpen_lt (continuous_const.dist hx) hr, hy⟩
private lemma exists_measurable_ball_selector {d : ℕ} {φ : Euc d → ℝ}
    (hφ_bdd : ∃ B : ℝ, ∀ y : Euc d, |φ y| ≤ B) {r : ℝ → ℝ} (hr_cont : Continuous r)
    (hr_pos : ∀ c : ℝ, 0 < r c) {η : ℝ} (hη : 0 < η) :
    ∃ sel : Euc d × ℝ → Euc d, Measurable sel ∧ ∀ (x : Euc d) (c : ℝ),
      sel (x, c) ∈ ball x (r c) ∧ sSup (φ '' ball x (r c)) - η ≤ φ (sel (x, c)) := by
  classical
  obtain ⟨B, hB⟩ := hφ_bdd
  let s (q : ℚ) (y : Euc d) : Set (Euc d × ℝ) :=
    if (q : ℝ) < φ y then {z | dist y z.1 < r z.2} else ∅
  have hs_open (q : ℚ) (y : Euc d) : IsOpen (s q y) := by
    dsimp only [s]; split_ifs
    exacts [isOpen_lt (continuous_const.dist continuous_fst) (hr_cont.comp continuous_snd),
      isOpen_empty]
  choose T hTc hTe using fun q : ℚ ↦ TopologicalSpace.isOpen_iUnion_countable (s q) (hs_open q)
  obtain ⟨pts, hpts⟩ :=
    ((Set.countable_iUnion hTc).insert (0 : Euc d)).exists_eq_range (insert_nonempty 0 _)
  let supF : Euc d × ℝ → ℝ := fun z ↦ sSup (φ '' ball z.1 (r z.2))
  have hsupF_m : Measurable supF :=
    (lsc_sSup_ball hB continuous_fst (hr_cont.comp continuous_snd) fun z ↦ hr_pos z.2).measurable
  have hp : ∀ z : Euc d × ℝ, ∃ n : ℕ, dist (pts n) z.1 < r z.2 ∧ supF z - η ≤ φ (pts n) := by
    intro z; obtain ⟨_, ⟨y, hy, rfl⟩, hty⟩ := (lt_csSup_iff
      ⟨B, by rintro _ ⟨w, _, rfl⟩; exact (le_abs_self _).trans (hB w)⟩
      ((nonempty_ball (x := z.1).mpr (hr_pos z.2)).image φ)).mp (sub_lt_self (supF z) hη)
    obtain ⟨q, _, hq2⟩ := exists_rat_btwn hty
    have hz : z ∈ ⋃ y, s q y := mem_iUnion.mpr ⟨y, by simp [s, hq2, mem_ball.mp hy]⟩
    rw [← hTe q] at hz; obtain ⟨y', hy'T, hy's⟩ := mem_iUnion₂.mp hz
    have hqy' : (q : ℝ) < φ y' := by by_contra hn; simp [s, hn] at hy's
    simp only [s, hqy', ↓reduceIte, mem_ofPred_eq] at hy's
    obtain ⟨n, rfl⟩ := hpts ▸ mem_insert_of_mem _ (mem_iUnion.mpr ⟨q, hy'T⟩)
    exact ⟨n, hy's, by linarith⟩
  have hm (n : ℕ) : MeasurableSet {z : Euc d × ℝ | dist (pts n) z.1 < r z.2 ∧
      supF z - η ≤ φ (pts n)} := (isOpen_lt (continuous_const.dist continuous_fst)
    (hr_cont.comp continuous_snd)).measurableSet.inter ((hsupF_m.sub_const η) measurableSet_Iic)
  exact ⟨fun z ↦ pts (Nat.find (hp z)), (measurable_of_countable pts).comp
    (measurable_find hp hm), fun x c ↦ Nat.find_spec (hp (x, c))⟩
private lemma abs_posCand_le {d : ℕ} {p ε c B : ℝ} (hp : 2 < p) (hε : 0 < ε) (hc : 0 < c)
    {φ : Euc d → ℝ} (hφ : IsBoundedBorel φ) (hB : ∀ y, |φ y| ≤ B) (x : Euc d) :
    |posCand(d, p, ε, φ, x, c)| ≤ B := by
  have hr1 : 0 < rPos(p, ε, c) := mul_pos (sq_pos_of_pos hε) (Real.rpow_pos_of_pos hc _)
  have hr2 : 0 < rTow(p, ε, c) := mul_pos hε (Real.rpow_pos_of_pos hc _)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hne2 := nonempty_ball (x := x).mpr (mul_pos (gammaParam_pos d hp.le) hr2)
  have hconst : tugOfWarMean d p rTow(p, ε, c) (fun _ ↦ B) x = B := by
    rw [tugOfWarMean_def, hne2.image_const, csSup_singleton, csInf_singleton,
      setAverage_const (isOpen_ball.measure_ne_zero volume hne2) measure_ball_lt_top.ne]; ring
  have hle {ψ : Euc d → ℝ} (hψ : IsBoundedBorel ψ) (hb : ∀ y, |ψ y| ≤ B) :
      posCand(d, p, ε, ψ, x, c) ≤ B := by
    have hsup := csSup_le ((nonempty_ball (x := x).mpr hr1).image ψ)
      fun _ ⟨y, _, h⟩ ↦ h ▸ (abs_le.mp (hb y)).2
    have htow : tugOfWarMean d p rTow(p, ε, c) ψ x ≤ B := hconst ▸ tugOfWarMean_mono hp.le hr2
      hψ.aestronglyMeasurable aestronglyMeasurable_const ⟨B, fun y _ ↦ hb y⟩
      ⟨B, fun _ _ ↦ by rw [abs_of_nonneg hB0]⟩ fun y _ ↦ (abs_le.mp (hb y)).2
    nlinarith [alphaParam_pos hp, one_sub_alphaParam_pos (by linarith : 1 < p)]
  have hup := hle hφ hB; have hlo := hle hφ.neg fun y ↦ by simpa using hB y
  rw [show (-φ) '' ball x rPos(p, ε, c) = -(φ '' ball x rPos(p, ε, c)) by
    ext; simp [Set.mem_neg, neg_eq_iff_eq_neg], Real.sSup_neg, tugOfWarMean_neg] at hlo
  have hsi : sInf (φ '' ball x rPos(p, ε, c)) ≤ sSup (φ '' ball x rPos(p, ε, c)) :=
    (csInf_le ⟨-B, by rintro _ ⟨y, _, rfl⟩; exact (abs_le.mp (hB y)).1⟩
      (mem_image_of_mem φ (mem_ball_self hr1))).trans (le_csSup
      ⟨B, by rintro _ ⟨y, _, rfl⟩; exact (le_abs_self _).trans (hB y)⟩
      (mem_image_of_mem φ (mem_ball_self hr1)))
  exact abs_le.mpr ⟨by nlinarith [alphaParam_pos hp], hup⟩
private lemma tendsto_nhdsGT_sSup_ball {d : ℕ} {φ : Euc d → ℝ} {B : ℝ} (hB : ∀ y, |φ y| ≤ B)
    {r : ℝ → ℝ} (hr_cont : Continuous r) (hr_pos : ∀ c, 0 < r c) (hr_anti : Antitone r)
    (x : Euc d) (c₀ : ℝ) :
    Tendsto (fun c ↦ sSup (φ '' ball x (r c))) (𝓝[>] c₀) (𝓝 (sSup (φ '' ball x (r c₀)))) := by
  rw [Metric.tendsto_nhds]; intro η hη
  have hbdd (c) : BddAbove (φ '' ball x (r c)) :=
    ⟨B, by rintro _ ⟨y, _, rfl⟩; exact (le_abs_self _).trans (hB y)⟩
  obtain ⟨_, ⟨y, hy, rfl⟩, hty⟩ := (lt_csSup_iff (hbdd c₀)
    ((nonempty_ball.mpr (hr_pos c₀)).image φ)).mp (sub_lt_self _ hη)
  filter_upwards [nhdsWithin_le_nhds (hr_cont.continuousAt.eventually
      (Ioi_mem_nhds (mem_ball.mp hy))), self_mem_nhdsWithin] with c hcy hc_gt
  have hle := csSup_le ((nonempty_ball.mpr (hr_pos c)).image φ) fun _ ⟨w, hw, h⟩ ↦ h ▸
    le_csSup (hbdd c₀) (mem_image_of_mem φ (ball_subset_ball (hr_anti (mem_Ioi.mp hc_gt).le) hw))
  have hgt : sSup (φ '' ball x (r c₀)) - η < sSup (φ '' ball x (r c)) :=
    hty.trans_le (le_csSup (hbdd c) (mem_image_of_mem φ (mem_ball.mpr hcy)))
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
private lemma tendsto_nhdsGT_sInf_ball {d : ℕ} {φ : Euc d → ℝ} {B : ℝ} (hB : ∀ y, |φ y| ≤ B)
    {r : ℝ → ℝ} (hr_cont : Continuous r) (hr_pos : ∀ c, 0 < r c) (hr_anti : Antitone r)
    (x : Euc d) (c₀ : ℝ) :
    Tendsto (fun c ↦ sInf (φ '' ball x (r c))) (𝓝[>] c₀) (𝓝 (sInf (φ '' ball x (r c₀)))) := by
  simp_rw [show ∀ c, sInf (φ '' ball x (r c)) = -sSup ((-φ) '' ball x (r c)) from fun c ↦ by
    rw [show (-φ) '' ball x (r c) = -(φ '' ball x (r c)) by
      ext; simp [Set.mem_neg, neg_eq_iff_eq_neg], Real.sSup_neg, neg_neg]]
  exact (tendsto_nhdsGT_sSup_ball (φ := -φ) (fun y ↦ by simpa using hB y)
    hr_cont hr_pos hr_anti x c₀).neg
private lemma continuous_setAverage_ball_rad {d : ℕ} (hd : 0 < d) {φ : Euc d → ℝ}
    (hφ : IsBoundedBorel φ) {r : ℝ → ℝ} (hr_cont : Continuous r) (hr_pos : ∀ c, 0 < r c)
    (x : Euc d) : Continuous (fun c ↦ ⨍ y in ball x (r c), φ y) := by
  have := Fin.pos_iff_nonempty.mp hd; obtain ⟨B, hB⟩ := hφ.bdd
  have hv1 : 0 < volume.real (ball (0 : Euc d) 1) := ENNReal.toReal_pos
    (isOpen_ball.measure_ne_zero volume (nonempty_ball.mpr one_pos)) measure_ball_lt_top.ne
  have hvol : Continuous (fun c ↦ (volume.real (ball x (r c)))⁻¹) := by
    have hv (c : ℝ) : volume.real (ball x (r c)) =
        (r c) ^ d * volume.real (ball (0 : Euc d) 1) := by
      rw [Measure.real, Measure.addHaar_ball_of_pos volume x (hr_pos c),
        finrank_euclideanSpace_fin, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (pow_nonneg (hr_pos c).le d)]; rfl
    simp_rw [hv]; exact ((hr_cont.pow d).mul continuous_const).inv₀ fun c ↦
      (mul_pos (pow_pos (hr_pos c) d) hv1).ne'
  refine (hvol.mul (continuous_iff_continuousAt.mpr fun c₀ ↦ ?_)).congr fun c ↦ by
    rw [setAverage_eq, smul_eq_mul]; rfl
  rw [ContinuousAt]; simp_rw [← integral_indicator measurableSet_ball]; set Rb := r c₀ + 1
  have hsp : ∀ᵐ y ∂volume, y ∉ sphere x (r c₀) :=
    ae_iff.mpr <| by simpa only [not_notMem, ofPred_mem_eq] using
      Measure.addHaar_sphere volume x (r c₀)
  refine tendsto_integral_filter_of_dominated_convergence (fun y ↦ (ball x Rb).indicator
      (fun _ ↦ B) y) (Eventually.of_forall fun _ ↦ (hφ.measurable.indicator
      measurableSet_ball).aestronglyMeasurable) ?_ ((integrable_indicator_iff
      measurableSet_ball).mpr (integrableOn_const measure_ball_lt_top.ne))
    (hsp.mono fun y hy ↦ ?_)
  · filter_upwards [hr_cont.continuousAt.eventually (Iio_mem_nhds (by linarith : r c₀ < Rb))] with
      c hc
    refine Eventually.of_forall fun y ↦ ?_; by_cases hy : y ∈ ball x (r c)
    · simpa [hy, ball_subset_ball hc.le hy] using hB y
    · by_cases hy' : y ∈ ball x Rb <;> simp [hy, hy', (abs_nonneg _).trans (hB 0)]
  · rcases lt_or_gt_of_ne (mt mem_sphere.mpr hy) with hlt | hgt
    · exact (indicator_of_mem (mem_ball.mpr hlt) φ).symm ▸ tendsto_const_nhds.congr'
        ((hr_cont.continuousAt.eventually (Ioi_mem_nhds hlt)).mono fun _ hc ↦
          (indicator_of_mem (mem_ball.mpr hc) φ).symm)
    · exact (indicator_of_notMem (mt mem_ball.mp hgt.not_gt) φ).symm ▸ tendsto_const_nhds.congr'
        ((hr_cont.continuousAt.eventually (Iio_mem_nhds hgt)).mono fun _ hc ↦
          (indicator_of_notMem (mt mem_ball.mp hc.not_gt) φ).symm)
private def rPosMax (p ε m₀ c : ℝ) : ℝ := ε ^ 2 * (max c m₀) ^ (1 - alphaParam p)
private def rTowMax (d : ℕ) (p ε m₀ c : ℝ) : ℝ :=
  gammaParam d p * ε * (max c m₀) ^ (-alphaParam p / 2)
private lemma cont_rPosMax {p ε m₀ : ℝ} (hm : 0 < m₀) : Continuous (rPosMax p ε m₀) :=
  continuous_const.mul ((continuous_id.max continuous_const).rpow_const fun _ ↦
    Or.inl (lt_of_lt_of_le hm (le_max_right _ _)).ne')
private lemma cont_rTowMax (d : ℕ) {p ε m₀ : ℝ} (hm : 0 < m₀) : Continuous (rTowMax d p ε m₀) :=
  continuous_const.mul ((continuous_id.max continuous_const).rpow_const fun _ ↦
    Or.inl (lt_of_lt_of_le hm (le_max_right _ _)).ne')
private def bisecIdx {d : ℕ} (p : ℝ) (m M : ℝ → ℝ) (ε : ℝ) (φ : Euc d → ℝ) : ℕ → Euc d → ℕ
  | 0, _ => 0
  | n + 1, x =>
    let w := (M ε - m ε) / 2 ^ (n + 1); let k := bisecIdx p m M ε φ n x
    if avgOpPos d p (fun _ ↦ m ε + ((2 * k : ℕ) : ℝ) * w)
        (fun _ ↦ m ε + (((2 * k : ℕ) : ℝ) + 1) * w) ε φ x ≤ avgOpPos d p m M ε φ x
    then 2 * k else 2 * k + 1
private lemma exists_measurable_param_selector {d : ℕ} (hd : 0 < d) {p ε : ℝ} {m M : ℝ → ℝ}
    (hp : 2 < p) (hε : 0 < ε) (hm : 0 < m ε) (hmM : m ε ≤ M ε) {φ : Euc d → ℝ}
    (hφ : IsBoundedBorel φ) {η : ℝ} (hη : 0 < η) :
    ∃ sel : Euc d → ℝ, Measurable sel ∧ ∀ x : Euc d,
      sel x ∈ Icc (m ε) (M ε) ∧ posCand(d, p, ε, φ, x, sel x) ≤ avgOpPos d p m M ε φ x + η := by
  classical
  obtain ⟨B, hB⟩ := hφ.bdd; have hp1 : 1 < p := by linarith
  have hα0 := (alphaParam_pos hp).le; have hα1 := (one_sub_alphaParam_pos hp1).le
  by_cases hm_eq : m ε = M ε
  · refine ⟨fun _ ↦ m ε, measurable_const, fun x ↦ ⟨left_mem_Icc.mpr hmM, ?_⟩⟩
    rw [avgOpPos_def, hm_eq, Icc_self, image_singleton, csInf_singleton]; linarith
  have hm_lt : m ε < M ε := lt_of_le_of_ne hmM hm_eq
  let g := avgOpPos d p m M ε φ; have hg_m : Measurable g := measurable_avgOpPos hp hε hm hmM hφ
  let clamp (q : ℚ) : ℝ := max (m ε) (min (M ε) (q : ℝ))
  obtain ⟨d_seq, hd_range⟩ := (Set.countable_range clamp).exists_eq_range ⟨clamp 0, 0, rfl⟩
  have hd_mem (n : ℕ) : d_seq n ∈ Icc (m ε) (M ε) := by
    obtain ⟨q, hq⟩ := hd_range ▸ mem_range_self n
    exact hq ▸ ⟨le_max_left _ _, max_le hmM (min_le_left _ _)⟩
  have hd_dense {a b : ℝ} (ha : m ε ≤ a) (hb : b ≤ M ε) (hab : a < b) :
      ∃ n, d_seq n ∈ Ioo a b := by
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hab
    have hq : clamp q = (q : ℝ) := by
      dsimp only [clamp]; rw [min_eq_right (hq2.le.trans hb), max_eq_right (ha.trans hq1.le)]
    obtain ⟨n, hn⟩ := (Set.ext_iff.mp hd_range (q : ℝ)).mp ⟨q, hq⟩; exact ⟨n, hn ▸ ⟨hq1, hq2⟩⟩
  let r₁ := rPosMax p ε (m ε); let r₂ := rTowMax d p ε (m ε)
  have hr₁_c := cont_rPosMax (p := p) (ε := ε) hm
  have hr₂_c := cont_rTowMax d (p := p) (ε := ε) hm
  have hr₁_p (c) : 0 < r₁ c :=
    mul_pos (sq_pos_of_pos hε) (Real.rpow_pos_of_pos (lt_of_lt_of_le hm (le_max_right _ _)) _)
  have hr₂_p (c) : 0 < r₂ c := mul_pos (mul_pos (gammaParam_pos d hp.le) hε)
    (Real.rpow_pos_of_pos (lt_of_lt_of_le hm (le_max_right _ _)) _)
  have hr₁_m : Monotone r₁ := fun _ _ hab ↦ mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
    (lt_of_lt_of_le hm (le_max_right _ _)).le (max_le_max_right _ hab) hα1) (sq_nonneg ε)
  have hr₂_a : Antitone r₂ := fun _ _ hab ↦ mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hm (le_max_right _ _)) (max_le_max_right _ hab)
      (by linarith [alphaParam_pos hp])) (mul_nonneg (gammaParam_nonneg d p) hε.le)
  have hcand_m (c : ℝ) (hc : 0 < c) : Measurable (fun x : Euc d ↦ posCand(d, p, ε, φ, x, c)) :=
    (((lsc_sSup_ball hB continuous_id continuous_const fun _ ↦
      mul_pos (sq_pos_of_pos hε) (Real.rpow_pos_of_pos hc _)).measurable.const_mul _).add
      ((measurable_tugOfWarMean hp.le (mul_pos hε (Real.rpow_pos_of_pos hc _)) hφ).const_mul _))
  let U : Set (Euc d) := ⋃ n : ℕ, {x : Euc d | posCand(d, p, ε, φ, x, d_seq n) < g x + η}
  have hU_m : MeasurableSet U := MeasurableSet.iUnion fun n ↦
    measurableSet_lt (hcand_m (d_seq n) (hm.trans_le (hd_mem n).1)) (hg_m.add_const η)
  let pU (x : Euc d) (n : ℕ) : Prop := x ∈ U → posCand(d, p, ε, φ, x, d_seq n) < g x + η
  have hpU : ∀ x, ∃ n, pU x n := fun x ↦ (em (x ∈ U)).elim
    (fun hx ↦ let ⟨n, hn⟩ := mem_iUnion.mp hx; ⟨n, fun _ ↦ hn⟩) fun hx ↦ ⟨0, fun h ↦ (hx h).elim⟩
  have hpU_m (n : ℕ) : MeasurableSet {x | pU x n} := (show {x | pU x n} = Uᶜ ∪ {x |
      posCand(d, p, ε, φ, x, d_seq n) < g x + η} by ext x; simp [pU, or_iff_not_imp_left]) ▸
    hU_m.compl.union (measurableSet_lt (hcand_m (d_seq n) (hm.trans_le (hd_mem n).1))
      (hg_m.add_const η))
  let optU (x : Euc d) : ℝ := d_seq (Nat.find (hpU x))
  have hoptU_m : Measurable optU :=
    (measurable_of_countable d_seq).comp (measurable_find hpU hpU_m)
  let w (n : ℕ) : ℝ := (M ε - m ε) / 2 ^ n
  let lo (n k : ℕ) : ℝ := m ε + (k : ℝ) * w n; let hi (n k : ℕ) : ℝ := m ε + ((k : ℝ) + 1) * w n
  have hwp (n : ℕ) : 0 < w n := div_pos (sub_pos.mpr hm_lt) (by positivity)
  have hlh (n k : ℕ) : lo n k < hi n k := by dsimp only [lo, hi]; linarith [hwp n]
  have hl2 (n k : ℕ) : lo (n + 1) (2 * k) = lo n k := by
    dsimp [lo, w]; push_cast; rw [pow_succ']; ring
  have hh2 (n k : ℕ) : hi (n + 1) (2 * k) = lo (n + 1) (2 * k + 1) := by
    dsimp [lo, hi]; push_cast; ring
  have hh21 (n k : ℕ) : hi (n + 1) (2 * k + 1) = hi n k := by
    dsimp [hi, w]; push_cast; rw [pow_succ']; ring
  let idx : ℕ → Euc d → ℕ := bisecIdx p m M ε φ
  have hidx_s (n : ℕ) (x : Euc d) : idx (n + 1) x = if avgOpPos d p (fun _ ↦ lo (n + 1)
      (2 * idx n x)) (fun _ ↦ hi (n + 1) (2 * idx n x)) ε φ x ≤ g x then 2 * idx n x
      else 2 * idx n x + 1 := rfl
  have hidx_lt (n : ℕ) (x : Euc d) : idx n x < 2 ^ n := by
    induction n with
    | zero => simp [idx, bisecIdx]
    | succ n ih => rw [hidx_s]; split_ifs <;> omega
  have hidx_m (n : ℕ) : Measurable (idx n) := by
    induction n with
    | zero => exact show Measurable (fun _ : Euc d ↦ (0 : ℕ)) from measurable_const
    | succ n ih =>
      rw [funext (hidx_s n)]
      exact measurable_nat_comp (F := fun k (x : Euc d) ↦ if avgOpPos d p (fun _ ↦ lo (n + 1)
          (2 * k)) (fun _ ↦ hi (n + 1) (2 * k)) ε φ x ≤ g x then 2 * k else 2 * k + 1)
        (fun k ↦ Measurable.ite (measurableSet_le (measurable_avgOpPos (d := d)
          (m := fun _ ↦ lo (n + 1) (2 * k)) (M := fun _ ↦ hi (n + 1) (2 * k)) hp hε
          (lt_of_lt_of_le hm (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _)
            (hwp _).le))) (hlh _ _).le hφ) hg_m) measurable_const measurable_const) ih
  have hlo_ge (n : ℕ) (x : Euc d) : m ε ≤ lo n (idx n x) :=
    le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (hwp n).le)
  have hhi_le (n : ℕ) (x : Euc d) : hi n (idx n x) ≤ M ε := by
    have hlt : (idx n x : ℝ) + 1 ≤ (2 ^ n : ℝ) := by exact_mod_cast hidx_lt n x
    have h1 : hi n (idx n x) ≤ m ε + (2 ^ n : ℝ) * w n := by dsimp only [hi]; gcongr
    have h2 : m ε + (2 ^ n : ℝ) * w n = M ε := by dsimp only [w]; field_simp; ring
    linarith
  have hlo_mono (x) : Monotone (fun n ↦ lo n (idx n x)) := monotone_nat_of_le_succ fun n ↦ by
    rw [hidx_s]; split_ifs; exacts [(hl2 n _).symm.le,
      (by rw [← hh2, ← hl2 n]; exact (hlh (n + 1) (2 * idx n x)).le)]
  have hhi_anti (x) : Antitone (fun n ↦ hi n (idx n x)) := antitone_nat_of_succ_le fun n ↦ by
    rw [hidx_s]; split_ifs; exacts
      [(by rw [hh2, ← hh21]; exact (hlh (n + 1) (2 * idx n x + 1)).le), (hh21 n _).le]
  have hsub_eq (n : ℕ) (x : Euc d) :
      avgOpPos d p (fun _ ↦ lo n (idx n x)) (fun _ ↦ hi n (idx n x)) ε φ x = g x := by
    induction n with
    | zero =>
      have : lo 0 (idx 0 x) = m ε ∧ hi 0 (idx 0 x) = M ε := by simp [lo, hi, w, idx, bisecIdx]
      rw [this.1, this.2]; simp only [g, avgOpPos_def]
    | succ n ih =>
      set k := idx n x
      have hbdd (a b : ℝ) (ha : 0 < a) : BddBelow ((fun c ↦ posCand(d, p, ε, φ, x, c)) ''
          Icc a b) := ⟨-B, fun _ ⟨c, hc, h⟩ ↦ h ▸ (abs_le.mp (abs_posCand_le hp hε
        (ha.trans_le hc.1) hφ hB x)).1⟩
      have hsplit : Icc (lo n k) (hi n k) = Icc (lo (n + 1) (2 * k)) (hi (n + 1) (2 * k)) ∪
          Icc (lo (n + 1) (2 * k + 1)) (hi (n + 1) (2 * k + 1)) := by
        rw [← hl2 n k, ← hh21 n k, hh2 n k]
        exact (Icc_union_Icc_eq_Icc (by rw [← hh2]; exact (hlh _ _).le) (hlh _ _).le).symm
      have h2k_pos : 0 < lo (n + 1) (2 * k) := hm.trans_le (hl2 n k ▸ hlo_ge n x)
      have hinf_eq : g x = min (avgOpPos d p (fun _ ↦ lo (n + 1) (2 * k))
          (fun _ ↦ hi (n + 1) (2 * k)) ε φ x) (avgOpPos d p (fun _ ↦ lo (n + 1) (2 * k + 1))
          (fun _ ↦ hi (n + 1) (2 * k + 1)) ε φ x) := by
        rw [← ih, avgOpPos_def, hsplit, image_union, csInf_union (hbdd _ _ h2k_pos)
          ((nonempty_Icc.mpr (hlh _ _).le).image _) (hbdd _ _ (h2k_pos.trans ((hlh _ _).trans_eq
          (hh2 n k)))) ((nonempty_Icc.mpr (hlh _ _).le).image _)]; simp only [avgOpPos_def]
      rw [hidx_s]; split_ifs with hle
      · exact le_antisymm hle (hinf_eq ▸ min_le_left _ _)
      · refine (hinf_eq.trans (min_eq_right (le_of_not_ge fun h ↦ ?_))).symm
        rw [min_eq_left h] at hinf_eq; exact hle hinf_eq.ge
  let cStar (x : Euc d) : ℝ := ⨆ n : ℕ, lo n (idx n x)
  have hlo_bdd (x : Euc d) : BddAbove (range fun j ↦ lo j (idx j x)) :=
    ⟨M ε, by rintro _ ⟨j, rfl⟩; exact (hlh j _).le.trans (hhi_le j x)⟩
  have hcS_Icc (x : Euc d) : cStar x ∈ Icc (m ε) (M ε) :=
    ⟨(hlo_ge 0 x).trans (le_ciSup (hlo_bdd x) 0), (ciSup_le fun j ↦ (le_total 0 j).elim
      (fun h ↦ (hlh j _).le.trans (hhi_anti x h))
      (fun h ↦ (hlo_mono x h).trans (hlh 0 _).le)).trans (hhi_le 0 x)⟩
  have hcS_tend (x) : Tendsto (fun n ↦ lo n (idx n x)) atTop (𝓝 (cStar x)) :=
    tendsto_atTop_ciSup (hlo_mono x) (hlo_bdd x)
  have hcStar_m : Measurable cStar := measurable_of_tendsto_metrizable (fun n ↦
    measurable_const.add ((measurable_from_top.comp (hidx_m n)).mul_const _))
    (tendsto_pi_nhds.mpr hcS_tend)
  have hUc_le (x : Euc d) (hx : x ∉ U) : posCand(d, p, ε, φ, x, cStar x) ≤ g x + η := by
    have hnot (n : ℕ) : g x + η ≤ posCand(d, p, ε, φ, x, d_seq n) :=
      not_lt.mp fun hlt ↦ hx (mem_iUnion.mpr ⟨n, hlt⟩)
    let f₁ (c) := sSup (φ '' ball x (r₁ c)); let f₂ (c) := sSup (φ '' ball x (r₂ c))
    let f₃ (c) := sInf (φ '' ball x (r₂ c)); let f₄ (c) := ⨍ y in ball x (r₂ c), φ y
    have hba (r : ℝ) : BddAbove (φ '' ball x r) :=
      ⟨B, by rintro _ ⟨w, _, rfl⟩; exact (le_abs_self _).trans (hB w)⟩
    have hf₁_m : Monotone f₁ := fun a _ hab ↦ csSup_le ((nonempty_ball.mpr (hr₁_p a)).image φ)
      fun _ ⟨y, hy, h⟩ ↦
        h ▸ le_csSup (hba _) (mem_image_of_mem φ (ball_subset_ball (hr₁_m hab) hy))
    have hf₂_a : Antitone f₂ := fun _ b hab ↦ csSup_le ((nonempty_ball.mpr (hr₂_p b)).image φ)
      fun _ ⟨y, hy, h⟩ ↦
        h ▸ le_csSup (hba _) (mem_image_of_mem φ (ball_subset_ball (hr₂_a hab) hy))
    have hf₃_m : Monotone f₃ := fun _ b hab ↦ le_csInf ((nonempty_ball.mpr (hr₂_p b)).image φ)
      fun _ ⟨y, hy, h⟩ ↦ h ▸ csInf_le ⟨-B, by rintro _ ⟨w, _, rfl⟩; exact (abs_le.mp (hB w)).1⟩
        (mem_image_of_mem φ (ball_subset_ball (hr₂_a hab) hy))
    have hf₄_c : Continuous f₄ := continuous_setAverage_ball_rad hd hφ hr₂_c hr₂_p x
    let F (c : ℝ) : ℝ := alphaParam p * f₁ c + (1 - alphaParam p) *
      (betaParam d p * ((1 / 2) * f₂ c + (1 / 2) * f₃ c) + (1 - betaParam d p) * f₄ c)
    have hF_eq {c : ℝ} (hc : m ε ≤ c) : F c = posCand(d, p, ε, φ, x, c) := by
      simp only [F, f₁, f₂, f₃, f₄, r₁, r₂, rPosMax, rTowMax, max_eq_left hc, mul_assoc,
        tugOfWarMean_def]
    rw [← hF_eq (hcS_Icc x).1]
    have hgap : Tendsto (fun n : ℕ ↦ hi n (idx n x) - lo n (idx n x)) atTop (𝓝 0) := by
      simp_rw [show ∀ n, hi n (idx n x) - lo n (idx n x) = (M ε - m ε) * (1 / 2 : ℝ) ^ n from
        fun n ↦ by dsimp only [hi, lo, w]; rw [one_div, inv_pow]; ring]
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
        (by norm_num) (by norm_num)).const_mul (M ε - m ε)
    have hc_seq (n : ℕ) : ∃ c ∈ Icc (lo n (idx n x)) (hi n (idx n x)),
        posCand(d, p, ε, φ, x, c) < g x + η / 2 := by
      have hlt : avgOpPos d p (fun _ ↦ lo n (idx n x)) (fun _ ↦ hi n (idx n x)) ε φ x <
          g x + η / 2 := by linarith [hsub_eq n x]
      rw [avgOpPos_def, csInf_lt_iff ⟨-B, by
          rintro _ ⟨c', hc', rfl⟩
          exact (abs_le.mp (abs_posCand_le hp hε ((hm.trans_le (hlo_ge n x)).trans_le hc'.1)
            hφ hB x)).1⟩ ((nonempty_Icc.mpr (hlh n _).le).image _)] at hlt
      exact let ⟨_, ⟨c, hc, rfl⟩, hcl⟩ := hlt; ⟨c, hc, hcl⟩
    choose c hc_mem hc_lt using hc_seq
    have hc_tend : Tendsto c atTop (𝓝 (cStar x)) := tendsto_of_tendsto_of_tendsto_of_le_of_le
      (hcS_tend x) (by simpa using (hcS_tend x).add hgap) (fun n ↦ (hc_mem n).1)
      (fun n ↦ (hc_mem n).2)
    have hc_pos (n : ℕ) : m ε ≤ c n := (hlo_ge n x).trans (hc_mem n).1
    by_contra! hgt_eta
    have hev_le : ∀ᶠ n in atTop, c n ≤ cStar x := by
      by_contra hnot_le
      have hinf := (Filter.not_eventually.mp hnot_le).mono fun _ h ↦ lt_of_not_ge h
      let Mf (t : ℝ) : ℝ := (1 - alphaParam p) * (betaParam d p *
        ((1 / 2) * f₂ t + (1 / 2) * f₃ t) + (1 - betaParam d p) * f₄ t)
      have hM_t : Tendsto Mf (𝓝[>] (cStar x)) (𝓝 (Mf (cStar x))) :=
        ((((((tendsto_nhdsGT_sSup_ball hB hr₂_c hr₂_p hr₂_a x (cStar x)).const_mul _).add
          ((tendsto_nhdsGT_sInf_ball hB hr₂_c hr₂_p hr₂_a x (cStar x)).const_mul _)).const_mul
          _).add ((hf₄_c.continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds).const_mul _)).const_mul _)
      obtain ⟨δ₁, hδ₁, hδ₁_le⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
        (hM_t.eventually (Ioi_mem_nhds (sub_lt_self _ (half_pos hη)))))
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hc_tend δ₁ hδ₁
      obtain ⟨n, _, hngt⟩ := Filter.frequently_atTop.mp hinf N
      have hM_near := hδ₁_le (hN n ‹_›) hngt
      have hlt_g : F (c n) < g x + η / 2 := (hF_eq (hc_pos n)).symm ▸ hc_lt n
      have hf₁_le := mul_le_mul_of_nonneg_left (hf₁_m hngt.le) hα0
      linarith [show F (c n) = alphaParam p * f₁ (c n) + Mf (c n) from rfl,
        show F (cStar x) = alphaParam p * f₁ (cStar x) + Mf (cStar x) from rfl]
    have hinf_lt : ∃ᶠ n in atTop, c n < cStar x := by
      rw [Filter.frequently_atTop]; obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp hev_le
      intro a; refine ⟨max a M₀, le_max_left _ _, lt_of_le_of_ne (hM₀ _ (le_max_right _ _)) ?_⟩
      intro heq; have h1 := (hF_eq (hc_pos (max a M₀))).symm ▸ hc_lt (max a M₀)
      rw [heq] at h1; linarith
    let G₁ (t : ℝ) : ℝ := alphaParam p * f₁ t + (1 - alphaParam p) *
      (betaParam d p * (1 / 2) * f₃ t + (1 - betaParam d p) * f₄ t)
    let gLim : ℝ := alphaParam p * sSup (f₁ '' Iio (cStar x)) + (1 - alphaParam p) *
      (betaParam d p * (1 / 2) * sSup (f₃ '' Iio (cStar x)) + (1 - betaParam d p) * f₄ (cStar x))
    have hG₁_t : Tendsto G₁ (𝓝[<] (cStar x)) (𝓝 gLim) :=
      ((hf₁_m.tendsto_nhdsLT (cStar x)).const_mul _).add ((((hf₃_m.tendsto_nhdsLT
        (cStar x)).const_mul _).add ((hf₄_c.continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds).const_mul _)).const_mul _)
    obtain ⟨δ₀, hδ₀, hG₀⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
      (hG₁_t.eventually (Ioo_mem_nhds (by linarith : gLim - η / 4 < gLim)
        (by linarith : gLim < gLim + η / 4))))
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hc_tend δ₀ hδ₀
    obtain ⟨n, hnN, hn_lt⟩ := Filter.frequently_atTop.mp hinf_lt N
    obtain ⟨k, hk_mem⟩ := hd_dense (hc_pos n) (hcS_Icc x).2 hn_lt
    have hk_dist : dist (d_seq k) (cStar x) < δ₀ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hk_mem.2)]
      have hc_dist := hN n hnN; rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hn_lt)] at hc_dist
      linarith [hk_mem.1]
    have hGc := hG₀ (hN n hnN) hn_lt; have hGd := hG₀ hk_dist hk_mem.2
    have hFd : posCand(d, p, ε, φ, x, d_seq k) = G₁ (d_seq k) +
        (1 - alphaParam p) * (betaParam d p * (1 / 2)) * f₂ (d_seq k) := by
      rw [← hF_eq (hd_mem k).1]; dsimp only [F, G₁]; ring
    have hFc : posCand(d, p, ε, φ, x, c n) = G₁ (c n) +
        (1 - alphaParam p) * (betaParam d p * (1 / 2)) * f₂ (c n) := by
      rw [← hF_eq (hc_pos n)]; dsimp only [F, G₁]; ring
    have hw₂ : (1 - alphaParam p) * (betaParam d p * (1 / 2)) * (f₂ (d_seq k) - f₂ (c n)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hα1 (mul_nonneg (betaParam_nonneg d hp.le)
        (by norm_num))) (sub_nonpos.mpr (hf₂_a hk_mem.1.le))
    linarith [hnot k, hc_lt n, hGc.1, hGc.2, hGd.1, hGd.2]
  exact ⟨fun x ↦ if x ∈ U then optU x else cStar x, Measurable.ite hU_m hoptU_m hcStar_m, fun x ↦
    (em (x ∈ U)).elim (fun hx ↦ by
      simp only [hx, ↓reduceIte]; exact ⟨hd_mem _, (Nat.find_spec (hpU x) hx).le⟩)
      fun hx ↦ by simp only [hx, ↓reduceIte]; exact ⟨hcS_Icc x, hUc_le x hx⟩⟩
private lemma exists_optHead {d : ℕ} (p : ℝ) {ε : ℝ} {m : ℝ → ℝ} (hε : 0 < ε) (hm : 0 < m ε)
    {u : Euc d → ℝ} (hu : IsBoundedBorel u) {δ : ℝ} (hδ : 0 < δ) (k : ℕ) :
    ∃ sel : Euc d × ℝ → Euc d, Measurable sel ∧ ∀ (x : Euc d) {c : ℝ}, m ε ≤ c →
      sel (x, c) ∈ ball x rPos(p, ε, c) ∧
        sSup (u '' ball x rPos(p, ε, c)) - δ / 2 ^ (k + 2) ≤ u (sel (x, c)) := by
  obtain ⟨s, hm', hs⟩ := exists_measurable_ball_selector hu.bdd (cont_rPosMax (p := p) hm)
    (fun _ ↦ mul_pos (sq_pos_of_pos hε)
      (Real.rpow_pos_of_pos (lt_of_lt_of_le hm (le_max_right _ _)) _))
    (div_pos hδ (by positivity : (0 : ℝ) < 2 ^ (k + 2)))
  exact ⟨s, hm', fun x c hc ↦ by simpa [rPosMax, max_eq_left hc] using hs x c⟩
private lemma exists_optTow {d : ℕ} {p ε : ℝ} {m : ℝ → ℝ} (hp : 2 < p) (hε : 0 < ε) (hm : 0 < m ε)
    {u : Euc d → ℝ} (hu : IsBoundedBorel u) {δ : ℝ} (hδ : 0 < δ) (k : ℕ) :
    ∃ sel : Euc d × ℝ → Euc d, Measurable sel ∧ ∀ (x : Euc d) {c : ℝ}, m ε ≤ c →
      sel (x, c) ∈ gball(d, p, x, rTow(p, ε, c)) ∧
        sSup (u '' gball(d, p, x, rTow(p, ε, c))) - δ / 2 ^ (k + 2) ≤ u (sel (x, c)) := by
  obtain ⟨s, hm', hs⟩ := exists_measurable_ball_selector hu.bdd (cont_rTowMax d hm)
    (fun _ ↦ mul_pos (mul_pos (gammaParam_pos d hp.le) hε)
      (Real.rpow_pos_of_pos (lt_of_lt_of_le hm (le_max_right _ _)) _))
    (div_pos hδ (by positivity : (0 : ℝ) < 2 ^ (k + 2)))
  exact ⟨s, hm', fun x c hc ↦ by simpa [rTowMax, max_eq_left hc, mul_assoc] using hs x c⟩
private lemma exists_optParam {d : ℕ} (hd : 0 < d) {p ε : ℝ} {m M : ℝ → ℝ} (hp : 2 < p)
    (hε : 0 < ε) (hm : 0 < m ε) (hmM : m ε ≤ M ε) {u : Euc d → ℝ} (hu : IsBoundedBorel u)
    {δ : ℝ} (hδ : 0 < δ) (k : ℕ) : ∃ sel : Euc d → ℝ, Measurable sel ∧ ∀ x : Euc d,
      sel x ∈ Icc (m ε) (M ε) ∧ avgOpNeg d p m M ε u x - δ / 2 ^ (k + 2) ≤
        negCand(d, p, ε, u, x, sel x) := by
  obtain ⟨s, hm', hs⟩ := exists_measurable_param_selector hd hp hε hm hmM hu.neg
    (div_pos hδ (by positivity : (0 : ℝ) < 2 ^ (k + 2)))
  refine ⟨s, hm', fun x ↦ ⟨(hs x).1, ?_⟩⟩; have h2 := (hs x).2
  have hnc : posCand(d, p, ε, -u, x, s x) = -negCand(d, p, ε, u, x, s x) := by
    rw [show (-u) '' ball x rPos(p, ε, s x) = -(u '' ball x rPos(p, ε, s x)) by
      ext; simp [Set.mem_neg, neg_eq_iff_eq_neg], Real.sSup_neg, tugOfWarMean_neg]; ring
  rw [hnc, avgOpPos_neg] at h2; linarith
/-- Measurable $\delta$-optimal strategy $S_I^*$ for Player I built from a bounded Borel `u`. -/
def optStrategyI {d : ℕ} (hd : 0 < d) {p ε : ℝ} {m M : ℝ → ℝ} (hp : 2 < p) (hε : 0 < ε)
    (hm : 0 < m ε) (hmM : m ε ≤ M ε) {Ω : Set (Euc d)} {isPos : Euc d → Prop}
    (hisPos : MeasurableSet (Ω ∩ {y | isPos y})) {u : Euc d → ℝ} (hu : IsBoundedBorel u)
    {δ : ℝ} (hδ : 0 < δ) : GameStrategy d p m M ε where
  param k h := (by
    classical
    exact if lastPos h ∈ Ω ∩ {y | isPos y} then m ε else
      Classical.choose (exists_optParam hd hp hε hm hmM hu hδ k) (lastPos h))
  head k z := Classical.choose (exists_optHead p hε hm hu hδ k) (lastPos z.1, z.2)
  tow k z := Classical.choose (exists_optTow hp hε hm hu hδ k) (lastPos z.1, z.2)
  param_measurable k := (by
    classical
    exact Measurable.ite (measurable_lastPos hisPos) measurable_const
      ((Classical.choose_spec (exists_optParam hd hp hε hm hmM hu hδ k)).1.comp
        measurable_lastPos))
  param_mem k h := (by
    classical
    split_ifs; exacts [left_mem_Icc.mpr hmM,
      ((Classical.choose_spec (exists_optParam hd hp hε hm hmM hu hδ k)).2 (lastPos h)).1])
  head_measurable k := (Classical.choose_spec (exists_optHead p hε hm hu hδ k)).1.comp
    (measurable_lastPos.comp measurable_fst |>.prodMk measurable_snd)
  head_mem k h _ hc := ((Classical.choose_spec (exists_optHead p hε hm hu hδ k)).2 _ hc.1).1
  tow_measurable k := (Classical.choose_spec (exists_optTow hp hε hm hu hδ k)).1.comp
    (measurable_lastPos.comp measurable_fst |>.prodMk measurable_snd)
  tow_mem k h _ hc := ((Classical.choose_spec (exists_optTow hp hε hm hu hδ k)).2 _ hc.1).1
private lemma integral_gameKernel_optStrategyI {d : ℕ} (hd : 0 < d) {p ε : ℝ} {m M : ℝ → ℝ}
    (hp : 2 < p) (hε : 0 < ε) (hm : 0 < m ε) (hmM : m ε ≤ M ε) {Ω : Set (Euc d)}
    (hΩ : MeasurableSet Ω) {isPos : Euc d → Prop}
    (hisPos : MeasurableSet (Ω ∩ {y | isPos y})) {u : Euc d → ℝ} (hu : IsBoundedBorel u)
    {δ : ℝ} (hδ : 0 < δ) (S₂ : GameStrategy d p m M ε) (k : ℕ) (h : Hist(d, k))
    (hx : lastPos h ∈ Ω) :
    (by classical exact (if isPos (lastPos h) then avgOpPos d p m M ε u (lastPos h)
      else avgOpNeg d p m M ε u (lastPos h)) - δ / 2 ^ (k + 1)) ≤
      ∫ y, u y ∂(gameKernel Ω isPos (optStrategyI hd hp hε hm hmM hisPos hu hδ) S₂ k h) := by
  classical
  let S₁s := optStrategyI hd hp hε hm hmM hisPos hu hδ
  rw [integral_gameKernel hp hε hm hΩ hisPos S₁s S₂ k h hu]; simp only [hx, ↓reduceIte]
  set x := lastPos h; set η : ℝ := δ / 2 ^ (k + 2)
  have hη : 0 < η := div_pos hδ (by positivity); have hp1 : 1 < p := by linarith
  have hα0 := (alphaParam_pos hp).le; have hα1 := (one_sub_alphaParam_pos hp1).le
  have hβ0 := betaParam_nonneg d hp.le; have hβ1 := (one_sub_betaParam_pos d hp.le).le
  obtain ⟨B, hB⟩ := hu.bdd
  have hbi {s : Set (Euc d)} : BddBelow (u '' s) :=
    ⟨-B, by rintro _ ⟨y, _, rfl⟩; exact (abs_le.mp (hB y)).1⟩
  have htow (c : ℝ) (hc : c ∈ Icc (m ε) (M ε)) :
      tugOfWarMean d p rTow(p, ε, c) u x - betaParam d p * (1 / 2) * η ≤
        betaParam d p * ((1 / 2) * u (S₁s.tow k (h, c)) + (1 / 2) * u (S₂.tow k (h, c))) +
          (1 - betaParam d p) * (⨍ y in gball(d, p, x, rTow(p, ε, c)), u y) := by
    have h1 : sSup (u '' gball(d, p, x, rTow(p, ε, c))) - η ≤ u (S₁s.tow k (h, c)) :=
      ((Classical.choose_spec (exists_optTow hp hε hm hu hδ k)).2 x hc.1).2
    have h2 : sInf (u '' gball(d, p, x, rTow(p, ε, c))) ≤ u (S₂.tow k (h, c)) :=
      csInf_le hbi (mem_image_of_mem u (S₂.tow_mem k h c hc))
    rw [tugOfWarMean_def]; nlinarith
  have h2η : (1 + (1 - alphaParam p) * (betaParam d p * (1 / 2))) * η ≤ δ / 2 ^ (k + 1) :=
    (mul_le_mul_of_nonneg_right (show 1 + (1 - alphaParam p) * (betaParam d p * (1 / 2)) ≤ 2 by
      have := alphaParam_pos hp; have := betaParam_lt_one d hp.le; nlinarith) hη.le).trans_eq
      (by dsimp only [η]; rw [pow_succ']; ring)
  by_cases hpos : isPos x
  · simp only [hpos, ↓reduceIte]; set c := S₂.param k h; have hc := S₂.param_mem k h
    have hho : sSup (u '' ball x rPos(p, ε, c)) - η ≤ u (S₁s.head k (h, c)) :=
      ((Classical.choose_spec (exists_optHead p hε hm hu hδ k)).2 x hc.1).2
    have hcg : avgOpPos d p m M ε u x ≤ posCand(d, p, ε, u, x, c) := by
      rw [avgOpPos_def]; exact csInf_le ⟨-B, by rintro _ ⟨c', hc', rfl⟩; exact
        (abs_le.mp (abs_posCand_le hp hε (hm.trans_le hc'.1) hu hB x)).1⟩ (mem_image_of_mem _ hc)
    have := alphaParam_lt_one hp1; nlinarith [htow c hc]
  · simp only [hpos, ↓reduceIte]; set c := S₁s.param k h; have hc := S₁s.param_mem k h
    have heq : c = Classical.choose (exists_optParam hd hp hε hm hmM hu hδ k) x := by
      simp [c, S₁s, optStrategyI, x, hx, hpos]
    have hcs : avgOpNeg d p m M ε u x - η ≤ negCand(d, p, ε, u, x, c) := by
      simpa only [← heq] using
        ((Classical.choose_spec (exists_optParam hd hp hε hm hmM hu hδ k)).2 x).2
    have hhl : sInf (u '' ball x rPos(p, ε, c)) ≤ u (S₂.head k (h, c)) :=
      csInf_le hbi (mem_image_of_mem u (S₂.head_mem k h c hc))
    nlinarith [htow c hc]
/-! ### Section 4: Optimal Stopping, `teo.valor.DPP`, and Sign-Changing Game Values -/
theorem measurableSet_Ω_inter_nonneg {d : ℕ} {Ω : Set (Euc d)} (hΩ : IsOpen Ω) {f : Euc d → ℝ}
    (hf : ContinuousOn f (closure Ω)) : MeasurableSet (Ω ∩ {y | 0 ≤ f y}) :=
  (show Ω ∩ {y | 0 ≤ f y} = Ω ∩ {y | 0 ≤ (closure Ω).indicator f y} by
    ext y; by_cases hy : y ∈ Ω
    · simp [hy, indicator_of_mem (subset_closure hy)]
    · simp [hy]) ▸ hΩ.measurableSet.inter
    ((measurable_indicator_of_continuousOn isClosed_closure.measurableSet hf) measurableSet_Ici)
theorem measurableSet_Ω_inter_pos {d : ℕ} {Ω : Set (Euc d)} (hΩ : IsOpen Ω) {f : Euc d → ℝ}
    (hf : ContinuousOn f (closure Ω)) : MeasurableSet (Ω ∩ {y | 0 < f y}) :=
  (show Ω ∩ {y | 0 < f y} = Ω ∩ {y | 0 < (closure Ω).indicator f y} by
    ext y; by_cases hy : y ∈ Ω
    · simp [hy, indicator_of_mem (subset_closure hy)]
    · simp [hy]) ▸ hΩ.measurableSet.inter
    ((measurable_indicator_of_continuousOn isClosed_closure.measurableSet hf) measurableSet_Ioi)
private lemma gameMeasure_eq_traj {d : ℕ} {p : ℝ} {m M : ℝ → ℝ} {ε : ℝ} {Ω : Set (Euc d)}
    {isPos : Euc d → Prop} (hp : 2 < p) (hΩ : MeasurableSet Ω)
    (hisPos : MeasurableSet (Ω ∩ {y | isPos y})) (S₁ S₂ : GameStrategy d p m M ε)
    (x₀ : Euc d) [∀ k, IsMarkovKernel (gameKernel Ω isPos S₁ S₂ k)] :
    gameMeasure hp hΩ hisPos S₁ S₂ x₀ = Traj(d, gameKernel Ω isPos S₁ S₂, 0) (fun _ ↦ x₀) :=
  gameMeasure_def hp hΩ hisPos S₁ S₂ x₀
private lemma traj_submartingale_le_payoff {d : ℕ} {p ε : ℝ} {Ω : Set (Euc d)}
    (hΩ : MeasurableSet Ω) {κ : (k : ℕ) → Kernel (Hist(d, k)) (Euc d)} [∀ k, IsMarkovKernel (κ k)]
    {f g u fsp : Euc d → ℝ} (hfsp_bb : IsBoundedBorel fsp)
    (hfsp_eq : ∀ z ∈ Ω, fsp z = signedPower p (f z)) (hu : IsBoundedBorel u)
    {δ : ℝ} (hδ : 0 < δ) (hg_le : ∀ x ∈ Ωᶜ, u x ≤ g x)
    (hstep : ∀ (k : ℕ) (h : Hist(d, k)),
      u (lastPos h) - δ / 2 ^ k ≤ ∫ z, u z ∂(κ k h) - ε ^ 2 * fsp (lastPos h) - δ / 2 ^ (k + 1))
    (x₀ : Euc d) (hne : ∀ᵐ ω ∂(Traj(d, κ, 0) (fun _ ↦ x₀)), exitTime Ω ω ≠ ⊤)
    (hτ_int : Integrable (fun ω ↦ (((exitTime Ω ω).untopD 0 : ℕ) : ℝ))
      (Traj(d, κ, 0) (fun _ ↦ x₀)))
    (hpay_int : Integrable (gamePayoff p ε Ω f g) (Traj(d, κ, 0) (fun _ ↦ x₀))) :
    u x₀ - δ ≤ ∫ ω, gamePayoff p ε Ω f g ω ∂(Traj(d, κ, 0) (fun _ ↦ x₀)) := by
  set μ := Traj(d, κ, 0) (fun _ ↦ x₀)
  obtain ⟨Bu, hBu⟩ := hu.bdd; obtain ⟨Bf', hBf'⟩ := hfsp_bb.bdd
  let Mproc (k : ℕ) (ω : ℕ → Euc d) : ℝ :=
    u (ω k) - ε ^ 2 * ∑ i ∈ Finset.range k, fsp (ω i) - δ / 2 ^ k
  have hM_adp : StronglyAdapted (Filtration.piLE (X := fun _ : ℕ ↦ Euc d)) Mproc := fun k ↦ by
    let sLT := Finset.univ.filter (fun i : Finset.Iic k ↦ (i : ℕ) < k)
    let Mhist (h : Hist(d, k)) : ℝ := u (lastPos h) - ε ^ 2 * ∑ i ∈ sLT, fsp (h i) - δ / 2 ^ k
    have hMh_m : Measurable Mhist := ((hu.measurable.comp measurable_lastPos).sub
      ((Finset.measurable_sum sLT fun i _ ↦
        hfsp_bb.measurable.comp (measurable_pi_apply i)).const_mul _)).sub_const _
    have hMeq : Mproc k = Mhist ∘ Preorder.frestrictLe k := funext fun ω ↦ by
      have hs : (∑ i ∈ sLT, fsp (Preorder.frestrictLe k ω i)) =
          ∑ i ∈ Finset.range k, fsp (ω i) :=
        Finset.sum_bij (fun i _ ↦ (i : ℕ))
          (fun _ hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun j hj ↦ ⟨⟨j, Finset.mem_Iic.mpr (Finset.mem_range.mp hj).le⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hj⟩, rfl⟩)
          (fun _ _ ↦ rfl)
      dsimp only [Mproc, Mhist, Function.comp_apply]; rw [hs, lastPos_def]; rfl
    rw [hMeq, Filtration.piLE_eq_comap_frestrictLe]
    exact (hMh_m.comp (comap_measurable _)).stronglyMeasurable
  have hM_meas (i : ℕ) : Measurable (Mproc i) :=
    (hM_adp i).measurable.mono (Filtration.piLE.le i) le_rfl
  have hM_bound (k : ℕ) (ω : ℕ → Euc d) : |Mproc k ω| ≤ Bu + ε ^ 2 * Bf' * (k : ℝ) + δ := by
    have hsum : |∑ i ∈ Finset.range k, fsp (ω i)| ≤ (k : ℝ) * Bf' :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun i _ ↦ hBf' (ω i)).trans_eq (by simp [nsmul_eq_mul]))
    have hd_le : δ / 2 ^ k ≤ δ := div_le_self hδ.le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
    have h1 := abs_sub (u (ω k) - ε ^ 2 * ∑ i ∈ Finset.range k, fsp (ω i)) (δ / 2 ^ k)
    have h2 := abs_sub (u (ω k)) (ε ^ 2 * ∑ i ∈ Finset.range k, fsp (ω i))
    have h3 : |ε ^ 2 * ∑ i ∈ Finset.range k, fsp (ω i)| ≤ ε ^ 2 * Bf' * (k : ℝ) := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg ε)]
      exact (mul_le_mul_of_nonneg_left hsum (sq_nonneg ε)).trans_eq (by ring)
    have h4 : |δ / 2 ^ k| ≤ δ := by rwa [abs_of_nonneg (by positivity)]
    dsimp only [Mproc]; linarith [hBu (ω k)]
  have hM_int (k : ℕ) : Integrable (Mproc k) μ :=
    (integrable_const (Bu + ε ^ 2 * Bf' * (k : ℝ) + δ)).mono'
      (hM_meas k).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by simpa only [Real.norm_eq_abs] using hM_bound k ω)
  have hSub : Submartingale Mproc Filtration.piLE μ :=
    submartingale_nat hM_adp hM_int fun k ↦ by
      let U (ω : ℕ → Euc d) : ℝ := u (ω (k + 1))
      let R (ω : ℕ → Euc d) : ℝ := -(ε ^ 2) * ∑ i ∈ Finset.range (k + 1), fsp (ω i) -
        δ / 2 ^ (k + 1)
      have hUR : Mproc (k + 1) = U + R := funext fun ω ↦ by dsimp [Mproc, U, R]; ring
      have hU_int : Integrable U μ := Integrable.of_bound
        (hu.measurable.comp (measurable_pi_apply (k + 1))).aestronglyMeasurable Bu
        (Eventually.of_forall fun ω ↦ by simpa using hBu (ω (k + 1)))
      have hR_m : StronglyMeasurable[Filtration.piLE k] R := by
        let Rhist (h : Hist(d, k)) : ℝ := -(ε ^ 2) * ∑ i : Finset.Iic k, fsp (h i) -
          δ / 2 ^ (k + 1)
        have hRh_m : Measurable Rhist := ((Finset.measurable_sum Finset.univ fun i _ ↦
          hfsp_bb.measurable.comp (measurable_pi_apply i)).const_mul _).sub_const _
        have hReq : R = Rhist ∘ Preorder.frestrictLe k := funext fun ω ↦ by
          have hs : (∑ i : Finset.Iic k, fsp (Preorder.frestrictLe k ω i)) =
              ∑ i ∈ Finset.range (k + 1), fsp (ω i) :=
            Finset.sum_bij (fun i _ ↦ (i : ℕ))
              (fun i _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Iic.mp i.2)))
              (fun _ _ _ _ h ↦ Subtype.ext h)
              (fun j hj ↦ ⟨⟨j, Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp
                (Finset.mem_range.mp hj))⟩, Finset.mem_univ _, rfl⟩)
              (fun _ _ ↦ rfl)
          dsimp only [R, Rhist, Function.comp_apply]; rw [hs]
        rw [hReq, Filtration.piLE_eq_comap_frestrictLe]
        exact (hRh_m.comp (comap_measurable _)).stronglyMeasurable
      have hR_int : Integrable R μ := (hM_int (k + 1)).sub hU_int |>.congr
        (Eventually.of_forall fun ω ↦ by simp [Mproc, U, R]; ring)
      have hce_U := Kernel.condExp_traj (X := fun _ : ℕ ↦ Euc d) (κ := κ) (Nat.zero_le k)
        (x₀ := fun _ ↦ x₀) (f := U) hU_int
      have hce_add := condExp_add hU_int hR_int (Filtration.piLE (X := fun _ : ℕ ↦ Euc d) k)
      have hce_R := condExp_of_stronglyMeasurable (Filtration.piLE.le k) hR_m hR_int
      rw [hUR]; refine (hce_add.trans (EventuallyEq.add hce_U
        (EventuallyEq.of_eq hce_R))).mono fun ω hω ↦ ?_
      change Mproc k ω ≤ (μ[U + R | (Filtration.piLE (X := fun _ : ℕ ↦ Euc d) k : _)]) ω
      rw [hω]; dsimp only [Pi.add_apply]
      have hmap : ∫ y, U y ∂(Traj(d, κ, k) (Preorder.frestrictLe k ω)) =
          ∫ z, u z ∂(κ k (Preorder.frestrictLe k ω)) := by
        have hkm := congrArg (fun η : Kernel (Hist(d, k)) (Euc d) ↦ η (Preorder.frestrictLe k ω))
          (Kernel.map_traj_succ_self (X := fun _ : ℕ ↦ Euc d) (κ := κ) (a := k))
        rw [Kernel.map_apply _ (measurable_pi_apply (k + 1))] at hkm; rw [← hkm]
        exact (integral_map (measurable_pi_apply (k + 1)).aemeasurable
          hu.aestronglyMeasurable).symm
      rw [hmap]
      have hst := hstep k (Preorder.frestrictLe k ω)
      have hlast : lastPos (Preorder.frestrictLe k ω) = ω k :=
        (coord_eq_lastPos_of_frestrictLe rfl).symm
      rw [hlast] at hst; have hsum_s := Finset.sum_range_succ (fun i ↦ fsp (ω i)) k
      dsimp only [Mproc, R]; rw [hsum_s]; linarith [hst]
  let τ := exitTime Ω; let τN (n : ℕ) (ω : ℕ → Euc d) : WithTop ℕ := min (τ ω) (n : WithTop ℕ)
  have hτ := isStoppingTime_exitTime hΩ
  have hτN (n : ℕ) : IsStoppingTime Filtration.piLE (τN n) := hτ.min (isStoppingTime_const _ n)
  have hopt (n : ℕ) : ∫ ω, Mproc 0 ω ∂μ ≤ ∫ ω, stoppedValue Mproc (τN n) ω ∂μ := by
    rw [← stoppedValue_const Mproc (0 : ℕ)]
    exact hSub.expected_stoppedValue_mono (isStoppingTime_const _ 0) (hτN n)
      (fun _ ↦ le_min bot_le (WithTop.coe_le_coe.mpr (Nat.zero_le n)))
      fun _ ↦ min_le_right _ _
  have hM0_eq : ∫ ω, Mproc 0 ω ∂μ = u x₀ - δ := by
    have h0 : ∀ᵐ ω ∂μ, Mproc 0 ω = u x₀ - δ := (ae_frestrictLe_traj (κ := κ) 0
      (fun _ ↦ x₀)).mono fun ω hω ↦ by
      simp [Mproc, coord_eq_lastPos_of_frestrictLe hω, lastPos_def]
    rw [integral_congr_ae h0, integral_const, probReal_univ, smul_eq_mul, one_mul]
  let Mlim (ω : ℕ → Euc d) : ℝ := Mproc ((τ ω).untopD 0) ω
  have hdom_int :
      Integrable (fun ω ↦ Bu + ε ^ 2 * Bf' * (((τ ω).untopD 0 : ℕ) : ℝ) + δ) μ :=
    ((integrable_const Bu).add (hτ_int.const_mul (ε ^ 2 * Bf'))).add (integrable_const δ)
  have hτ_tend :
      Tendsto (fun n ↦ ∫ ω, stoppedValue Mproc (τN n) ω ∂μ) atTop (𝓝 (∫ ω, Mlim ω ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence _ (fun n ↦ ?_) hdom_int (fun n ↦ ?_) ?_
    · rw [stoppedValue_eq fun ω ↦ min_le_right (τ ω) (n : WithTop ℕ)]
      exact (Finset.measurable_sum (Finset.range (n + 1)) fun i _ ↦ (hM_meas i).indicator
        ((hτN n).measurable' (measurableSet_singleton (i : WithTop ℕ)))).aestronglyMeasurable.congr
        (Eventually.of_forall fun ω ↦ (Finset.sum_apply _ _ _).symm)
    · filter_upwards [hne] with ω hω
      cases hτw : τ ω with
      | top => exact (hω hτw).elim
      | coe k =>
        have hmin : τN n ω = ((min k n : ℕ) : WithTop ℕ) := by
          dsimp [τN]; rw [hτw]; exact (WithTop.coe_min k n).symm
        have hsv : stoppedValue Mproc (τN n) ω = Mproc (min k n) ω := by
          simp only [stoppedValue, hmin, WithTop.untopA]
          exact congrArg (Mproc · ω) (WithTop.untopD_coe (min k n) _)
        rw [hsv, Real.norm_eq_abs]; rw [WithTop.untopD_coe]
        have hle : ((min k n : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (min_le_left k n)
        have hBf0 : 0 ≤ Bf' := (abs_nonneg _).trans (hBf' 0)
        exact (hM_bound (min k n) ω).trans (by gcongr)
    · filter_upwards [hne] with ω hω
      cases hτw : τ ω with
      | top => exact (hω hτw).elim
      | coe k =>
        refine tendsto_const_nhds.congr' ((eventually_ge_atTop k).mono fun n hn ↦ ?_)
        have hmin : τN n ω = (k : WithTop ℕ) := by
          dsimp [τN]; rw [hτw]; exact min_eq_left (WithTop.coe_le_coe.mpr hn)
        simp only [stoppedValue, Mlim, hmin, hτw, WithTop.untopA]
        exact congrArg (Mproc · ω) (WithTop.untopD_coe k _).symm
  have hlim_le : u x₀ - δ ≤ ∫ ω, Mlim ω ∂μ :=
    hM0_eq ▸ ge_of_tendsto hτ_tend (Eventually.of_forall hopt)
  have hpay_le : Mlim ≤ᵐ[μ] gamePayoff p ε Ω f g := by
    filter_upwards [hne] with ω hω
    have hsum : ∑ i ∈ Finset.range ((τ ω).untopD 0), fsp (ω i) =
        ∑ i ∈ Finset.range ((τ ω).untopD 0), signedPower p (f (ω i)) :=
      Finset.sum_congr rfl fun i hi ↦
        hfsp_eq _ (mem_of_lt_exitTime (lt_exitTime_of_mem_range hω hi))
    have hgle : u (ω ((τ ω).untopD 0)) ≤ g (ω ((τ ω).untopD 0)) :=
      hg_le _ (notMem_at_exitTime hω)
    have hpow : 0 ≤ δ / 2 ^ ((τ ω).untopD 0) := by positivity
    dsimp only [Mlim, Mproc]; rw [hsum, gamePayoff_def]; linarith
  have hMlim_int : Integrable Mlim μ := hdom_int.mono'
    (measurable_nat_comp hM_meas (measurable_exitTime_untopD hΩ)).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ by
      simpa only [Real.norm_eq_abs] using hM_bound ((τ ω).untopD 0) ω)
  exact hlim_le.trans (integral_mono_ae hMlim_int hpay_int hpay_le)
/-- Step 1 of `teo.valor.DPP`: any bounded Borel DPP subsolution lies below $u_I^\varepsilon$. -/
theorem gameValueI_ge_of_dppSubsol {d : ℕ} (hd : 0 < d) {p ε : ℝ} (hp : 2 < p) (hε : 0 < ε)
    {m M : ℝ → ℝ} (hm : 0 < m ε) (hmM : m ε ≤ M ε) {Ω : Set (Euc d)} (hΩ : IsOpen Ω)
    (hbddΩ : Bornology.IsBounded Ω) {isPos : Euc d → Prop}
    (hisPos : MeasurableSet (Ω ∩ {y | isPos y})) {f g u : Euc d → ℝ}
    (hf_cont : ContinuousOn f (closure Ω)) (hg_meas : Measurable (Ωᶜ.indicator g))
    (hg_bdd : ∃ Bg : ℝ, ∀ x ∈ Ωᶜ, |g x| ≤ Bg) (hu : IsBoundedBorel u)
    (hsub : (∀ x ∈ Ω, u x ≤ (by
        classical
        exact if isPos x then avgOpPos d p m M ε u x else avgOpNeg d p m M ε u x) -
      ε ^ 2 * signedPower p (f x)) ∧ (∀ x ∈ Ωᶜ, u x ≤ g x))
    (x₀ : Euc d) : u x₀ ≤ gameValueI m M ε hp hΩ.measurableSet hisPos f g x₀ := by
  have : Nonempty (GameStrategy d p m M ε) := ⟨GameStrategy.stay hp hε hm hmM⟩
  obtain ⟨K, hK⟩ := exists_uniform_expectedPayoff_bound hd hp hε hm hmM hΩ hbddΩ hisPos
    hf_cont hg_meas hg_bdd
  have hbdd_hi : BddAbove (range fun S₁ ↦ ⨅ S₂ : GameStrategy d p m M ε,
      expectedPayoff hp hΩ.measurableSet hisPos f g S₁ S₂ x₀) := ⟨K, by
    rintro _ ⟨S₁, rfl⟩; exact (ciInf_le ⟨-K, by rintro _ ⟨S₂, rfl⟩; exact
      (abs_le.mp (hK S₁ S₂ x₀).2).1⟩ (GameStrategy.stay hp hε hm hmM)).trans
      (abs_le.mp (hK S₁ _ x₀).2).2⟩
  rw [gameValueI_def]; refine le_of_forall_pos_le_add fun δ hδ ↦ ?_; suffices u x₀ - δ ≤
    ⨅ S₂ : GameStrategy d p m M ε, expectedPayoff hp hΩ.measurableSet hisPos f g
      (optStrategyI hd hp hε hm hmM hisPos hu hδ) S₂ x₀ from
    by linarith [this.trans (le_ciSup hbdd_hi (optStrategyI hd hp hε hm hmM hisPos hu hδ))]
  refine le_ciInf fun S₂ ↦ ?_
  let S₁s := optStrategyI hd hp hε hm hmM hisPos hu hδ
  have : ∀ k, IsMarkovKernel (gameKernel Ω isPos S₁s S₂ k) :=
    fun k ↦ isMarkovKernel_gameKernel hp hΩ.measurableSet hisPos S₁s S₂ k
  have hne := ae_exitTime_ne_top hd hp hε hm hmM hΩ hbddΩ hisPos S₁s S₂ x₀
  obtain ⟨_, _, hCτ⟩ := exists_uniform_exitTime_bound hd hp hε hm hmM hΩ hbddΩ hisPos
  obtain ⟨hfsp_bb, hfsp_eq, _, _, _⟩ := isBoundedBorel_fsp (p := p) (by linarith) hΩ hbddΩ hf_cont
  let fsp := Ω.indicator fun z ↦ signedPower p ((closure Ω).indicator f z)
  have hstep (k : ℕ) (h : Hist(d, k)) : u (lastPos h) - δ / 2 ^ k ≤
      ∫ z, u z ∂(gameKernel Ω isPos S₁s S₂ k h) - ε ^ 2 * fsp (lastPos h) - δ / 2 ^ (k + 1) := by
    by_cases hx : lastPos h ∈ Ω
    · have hint := integral_gameKernel_optStrategyI hd hp hε hm hmM hΩ.measurableSet hisPos hu hδ
        S₂ k h hx
      have hsu := hsub.1 (lastPos h) hx; have hfe := hfsp_eq (lastPos h) hx
      have hpow : δ / 2 ^ k = δ / 2 ^ (k + 1) + δ / 2 ^ (k + 1) := by rw [pow_succ']; ring
      change _ ≤ ∫ y, u y ∂(gameKernel Ω isPos S₁s S₂ k) h at hint
      rw [show fsp (lastPos h) = signedPower p (f (lastPos h)) from hfe]
      by_cases hp' : isPos (lastPos h) <;>
        simp only [hp', ite_true, ite_false] at hint hsu <;> linarith
    · have hint := integral_gameKernel hp hε hm hΩ.measurableSet hisPos S₁s S₂ k h hu
      simp only [hx, ite_false] at hint
      have hpow : δ / 2 ^ (k + 1) ≤ δ / 2 ^ k := div_le_div_of_nonneg_left hδ.le (by positivity)
        (pow_le_pow_right₀ (by norm_num) (Nat.le_succ k))
      have hf0 : fsp (lastPos h) = 0 := indicator_of_notMem hx _
      rw [hint, hf0]; linarith
  have hK1 := (hK S₁s S₂ x₀).1; have hτ1 := (hCτ S₁s S₂ x₀).1
  rw [gameMeasure_eq_traj hp hΩ.measurableSet hisPos S₁s S₂ x₀] at hne hK1 hτ1
  rw [expectedPayoff_def, gameMeasure_eq_traj hp hΩ.measurableSet hisPos S₁s S₂ x₀]
  exact traj_submartingale_le_payoff hΩ.measurableSet hfsp_bb hfsp_eq hu hδ hsub.2 hstep x₀
    hne hτ1 hK1
/-- Step 2 of `teo.valor.DPP`: any bounded Borel DPP supersolution lies above $u_{II}^\varepsilon$.
-/
theorem gameValueII_le_of_dppSupersol {d : ℕ} (hd : 0 < d) {p ε : ℝ} (hp : 2 < p) (hε : 0 < ε)
    {m M : ℝ → ℝ} (hm : 0 < m ε) (hmM : m ε ≤ M ε) {Ω : Set (Euc d)} (hΩ : IsOpen Ω)
    (hbddΩ : Bornology.IsBounded Ω) {isPos : Euc d → Prop}
    (hisPos : MeasurableSet (Ω ∩ {y | isPos y})) {f g u : Euc d → ℝ}
    (hf_cont : ContinuousOn f (closure Ω)) (hg_meas : Measurable (Ωᶜ.indicator g))
    (hg_bdd : ∃ Bg : ℝ, ∀ x ∈ Ωᶜ, |g x| ≤ Bg) (hu : IsBoundedBorel u)
    (hsup : (∀ x ∈ Ω, (by
        classical
        exact if isPos x then avgOpPos d p m M ε u x else avgOpNeg d p m M ε u x) -
      ε ^ 2 * signedPower p (f x) ≤ u x) ∧ (∀ x ∈ Ωᶜ, g x ≤ u x))
    (x₀ : Euc d) : gameValueII m M ε hp hΩ.measurableSet hisPos f g x₀ ≤ u x₀ := by
  have hisPos' : MeasurableSet (Ω ∩ {y | ¬ isPos y}) :=
    (show Ω ∩ {y | ¬ isPos y} = Ω \ (Ω ∩ {y | isPos y}) by ext y; simp) ▸
      hΩ.measurableSet.diff hisPos
  have hge := gameValueI_ge_of_dppSubsol hd hp hε hm hmM hΩ hbddΩ hisPos' (f := -f) (g := -g)
    (u := -u) hf_cont.neg (Ωᶜ.indicator_neg g ▸ hg_meas.neg) ⟨hg_bdd.choose, fun x hx ↦ by
      simpa using hg_bdd.choose_spec x hx⟩
    hu.neg ⟨fun x hx ↦ ?_, fun x hx ↦ neg_le_neg (hsup.2 x hx)⟩ x₀
  · rw [gameValueI_neg_eq_neg_gameValueII m M ε hp hΩ.measurableSet hisPos hisPos'] at hge
    linarith [show (-u) x₀ = -u x₀ from rfl]
  · have h1 := hsup.1 x hx
    classical by_cases h : isPos x
    · simp only [Pi.neg_apply, h, not_true_eq_false, ite_false, ite_true, avgOpPos_neg,
        avgOpNeg_neg, signedPower_neg (by linarith : 1 < p)] at h1 ⊢; linarith
    · simp only [Pi.neg_apply, h, not_false_eq_true, ite_true, ite_false, avgOpPos_neg,
        avgOpNeg_neg, signedPower_neg (by linarith : 1 < p)] at h1 ⊢; linarith
/-- Exact game value characterization from any DPP solution with predicate `isPos`. -/
theorem gameValue_eq_of_dppSol {d : ℕ} (hd : 0 < d) {p ε : ℝ} (hp : 2 < p) (hε : 0 < ε)
    {m M : ℝ → ℝ} (hm : 0 < m ε) (hmM : m ε ≤ M ε) {Ω : Set (Euc d)} (hΩ : IsOpen Ω)
    (hbddΩ : Bornology.IsBounded Ω) {isPos : Euc d → Prop}
    (hisPos : MeasurableSet (Ω ∩ {y | isPos y})) {f g u : Euc d → ℝ}
    (hf_cont : ContinuousOn f (closure Ω)) (hg_meas : Measurable (Ωᶜ.indicator g))
    (hg_bdd : ∃ Bg : ℝ, ∀ x ∈ Ωᶜ, |g x| ≤ Bg) (hu : IsBoundedBorel u)
    (hsol : (∀ x ∈ Ω, u x = (by
        classical
        exact if isPos x then avgOpPos d p m M ε u x else avgOpNeg d p m M ε u x) -
      ε ^ 2 * signedPower p (f x)) ∧ (∀ x ∈ Ωᶜ, u x = g x))
    (x₀ : Euc d) :
    u x₀ = gameValueI m M ε hp hΩ.measurableSet hisPos f g x₀ ∧
      u x₀ = gameValueII m M ε hp hΩ.measurableSet hisPos f g x₀ := by
  have h1 := gameValueI_ge_of_dppSubsol hd hp hε hm hmM hΩ hbddΩ hisPos hf_cont hg_meas hg_bdd hu
    ⟨fun x hx ↦ (hsol.1 x hx).le, fun x hx ↦ (hsol.2 x hx).le⟩ x₀
  have h2 := gameValueI_le_gameValueII hd hp hε hm hmM hΩ hbddΩ hisPos hf_cont hg_meas hg_bdd x₀
  have h3 := gameValueII_le_of_dppSupersol hd hp hε hm hmM hΩ hbddΩ hisPos hf_cont hg_meas hg_bdd
    hu ⟨fun x hx ↦ (hsol.1 x hx).ge, fun x hx ↦ (hsol.2 x hx).ge⟩ x₀
  exact ⟨le_antisymm h1 (h2.trans h3), le_antisymm (h1.trans h2) h3⟩
/-- General sign-changing game value theorem (`main.tex` L804–806) for
$\overline{\mathcal{A}}_\varepsilon$. -/
theorem gameValue_eq_dppSol_upper {d : ℕ} (hd : 0 < d) {p ε : ℝ} (hp : 2 < p) (hε : 0 < ε)
    {m M : ℝ → ℝ} (hm : 0 < m ε) (hmM : m ε ≤ M ε) {Ω : Set (Euc d)} (hΩ : IsOpen Ω)
    (hbddΩ : Bornology.IsBounded Ω) {f g u : Euc d → ℝ} (hf_cont : ContinuousOn f (closure Ω))
    (hg_meas : Measurable (Ωᶜ.indicator g)) (hg_bdd : ∃ Bg : ℝ, ∀ x ∈ Ωᶜ, |g x| ≤ Bg)
    (hu : IsBoundedBorel u) (hsol : IsDPPSol (avgOpUpper d p m M ε) p ε Ω f g u) (x₀ : Euc d) :
    u x₀ = gameValueI m M ε hp hΩ.measurableSet
        (measurableSet_Ω_inter_nonneg hΩ hf_cont) f g x₀ ∧
      u x₀ = gameValueII m M ε hp hΩ.measurableSet
        (measurableSet_Ω_inter_nonneg hΩ hf_cont) f g x₀ :=
  have hsol' := (isDPPSol_def _ _ _ _).mp hsol
  gameValue_eq_of_dppSol hd hp hε hm hmM hΩ hbddΩ (measurableSet_Ω_inter_nonneg hΩ hf_cont)
    hf_cont hg_meas hg_bdd hu ⟨fun x hx ↦ by simpa [avgOpUpper_def] using hsol'.1 x hx, hsol'.2⟩
    x₀
/-- General sign-changing game value theorem (`main.tex` L804–806) for
$\underline{\mathcal{A}}_\varepsilon$. -/
theorem gameValue_eq_dppSol_lower {d : ℕ} (hd : 0 < d) {p ε : ℝ} (hp : 2 < p) (hε : 0 < ε)
    {m M : ℝ → ℝ} (hm : 0 < m ε) (hmM : m ε ≤ M ε) {Ω : Set (Euc d)} (hΩ : IsOpen Ω)
    (hbddΩ : Bornology.IsBounded Ω) {f g u : Euc d → ℝ} (hf_cont : ContinuousOn f (closure Ω))
    (hg_meas : Measurable (Ωᶜ.indicator g)) (hg_bdd : ∃ Bg : ℝ, ∀ x ∈ Ωᶜ, |g x| ≤ Bg)
    (hu : IsBoundedBorel u) (hsol : IsDPPSol (avgOpLower d p m M ε) p ε Ω f g u) (x₀ : Euc d) :
    u x₀ = gameValueI m M ε hp hΩ.measurableSet (measurableSet_Ω_inter_pos hΩ hf_cont) f g x₀ ∧
      u x₀ = gameValueII m M ε hp hΩ.measurableSet (measurableSet_Ω_inter_pos hΩ hf_cont) f g x₀ :=
  have hsol' := (isDPPSol_def _ _ _ _).mp hsol
  gameValue_eq_of_dppSol hd hp hε hm hmM hΩ hbddΩ (measurableSet_Ω_inter_pos hΩ hf_cont)
    hf_cont hg_meas hg_bdd hu ⟨fun x hx ↦ by simpa [avgOpLower_def] using hsol'.1 x hx, hsol'.2⟩
    x₀
/-- Existence and uniqueness of the sign-changing game value for
$\overline{\mathcal{A}}_\varepsilon$ with `(M-m)` truncation (`main.tex` L804–806). -/
theorem gameValue_eq_unique_dppSol_upper_trunc {d : ℕ} (hd : 0 < d) {p ε : ℝ} (hp : 2 < p)
    {Ω : Set (Euc d)} (hΩ : HasUniformExteriorBall Ω) (hε : ε ∈ Ioc (0 : ℝ) 1) {f g : Euc d → ℝ}
    (hf_cont : ContinuousOn f (closure Ω)) (hg_cont : ContinuousOn g Ωᶜ)
    (hg_bdd : ∃ Bg : ℝ, ∀ x ∈ Ωᶜ, |g x| ≤ Bg) :
    ∃! u : Euc d → ℝ, IsBoundedBorel u ∧
      IsDPPSol (avgOpUpper d p (truncLower p) (truncUpper p) ε) p ε Ω f g u ∧
      ∀ x₀ : Euc d,
        u x₀ = gameValueI (truncLower p) (truncUpper p) ε hp
            ((hasUniformExteriorBall_def Ω).mp hΩ).1.measurableSet
            (measurableSet_Ω_inter_nonneg ((hasUniformExteriorBall_def Ω).mp hΩ).1 hf_cont)
            f g x₀ ∧
          u x₀ = gameValueII (truncLower p) (truncUpper p) ε hp
            ((hasUniformExteriorBall_def Ω).mp hΩ).1.measurableSet
            (measurableSet_Ω_inter_nonneg ((hasUniformExteriorBall_def Ω).mp hΩ).1 hf_cont)
            f g x₀ := by
  have hΩ' := (hasUniformExteriorBall_def Ω).mp hΩ
  have hgm := measurable_indicator_of_continuousOn hΩ'.1.measurableSet.compl hg_cont
  obtain ⟨u, ⟨hu_bb, hu_sol⟩, hu_uniq⟩ := existsUnique_dppSol_trunc_upper hd hp hΩ'.1 hΩ'.2.1 hε
    hf_cont hgm hg_bdd
  exact ⟨u, ⟨hu_bb, hu_sol, fun x₀ ↦ gameValue_eq_dppSol_upper hd hp hε.1 (truncLower_pos p hε.1)
    (truncLower_le_truncUpper hp hε.1 hε.2) hΩ'.1 hΩ'.2.1 hf_cont hgm hg_bdd hu_bb hu_sol x₀⟩,
    fun v ⟨hv_bb, hv_sol, _⟩ ↦ hu_uniq v ⟨hv_bb, hv_sol⟩⟩
/-- Existence and uniqueness of the sign-changing game value for
$\underline{\mathcal{A}}_\varepsilon$ with `(M-m)` truncation (`main.tex` L804–806). -/
theorem gameValue_eq_unique_dppSol_lower_trunc {d : ℕ} (hd : 0 < d) {p ε : ℝ} (hp : 2 < p)
    {Ω : Set (Euc d)} (hΩ : HasUniformExteriorBall Ω) (hε : ε ∈ Ioc (0 : ℝ) 1) {f g : Euc d → ℝ}
    (hf_cont : ContinuousOn f (closure Ω)) (hg_cont : ContinuousOn g Ωᶜ)
    (hg_bdd : ∃ Bg : ℝ, ∀ x ∈ Ωᶜ, |g x| ≤ Bg) :
    ∃! u : Euc d → ℝ, IsBoundedBorel u ∧
      IsDPPSol (avgOpLower d p (truncLower p) (truncUpper p) ε) p ε Ω f g u ∧
      ∀ x₀ : Euc d,
        u x₀ = gameValueI (truncLower p) (truncUpper p) ε hp
            ((hasUniformExteriorBall_def Ω).mp hΩ).1.measurableSet
            (measurableSet_Ω_inter_pos ((hasUniformExteriorBall_def Ω).mp hΩ).1 hf_cont)
            f g x₀ ∧
          u x₀ = gameValueII (truncLower p) (truncUpper p) ε hp
            ((hasUniformExteriorBall_def Ω).mp hΩ).1.measurableSet
            (measurableSet_Ω_inter_pos ((hasUniformExteriorBall_def Ω).mp hΩ).1 hf_cont)
            f g x₀ := by
  have hΩ' := (hasUniformExteriorBall_def Ω).mp hΩ
  have hgm := measurable_indicator_of_continuousOn hΩ'.1.measurableSet.compl hg_cont
  obtain ⟨u, ⟨hu_bb, hu_sol⟩, hu_uniq⟩ := existsUnique_dppSol_trunc_lower hd hp hΩ'.1 hΩ'.2.1 hε
    hf_cont hgm hg_bdd
  exact ⟨u, ⟨hu_bb, hu_sol, fun x₀ ↦ gameValue_eq_dppSol_lower hd hp hε.1 (truncLower_pos p hε.1)
    (truncLower_le_truncUpper hp hε.1 hε.2) hΩ'.1 hΩ'.2.1 hf_cont hgm hg_bdd hu_bb hu_sol x₀⟩,
    fun v ⟨hv_bb, hv_sol, _⟩ ↦ hu_uniq v ⟨hv_bb, hv_sol⟩⟩
/-- **Theorem (`\label{teo.valor.DPP}`, `main.tex` L1777–1780)**: for $f \ge 0$ in $\Omega$, any
bounded Borel DPP solution coincides everywhere with both game values $u_I^\varepsilon$ and
$u_{II}^\varepsilon$. -/
theorem teo_valor_DPP {d : ℕ} (hd : 0 < d) {p ε : ℝ} (hp : 2 < p) (hε : 0 < ε) {m M : ℝ → ℝ}
    (hm : 0 < m ε) (hmM : m ε ≤ M ε) {Ω : Set (Euc d)} (hΩ : IsOpen Ω)
    (hbddΩ : Bornology.IsBounded Ω) {f g u : Euc d → ℝ} (hf_cont : ContinuousOn f (closure Ω))
    (hf_nonneg : ∀ x ∈ Ω, 0 ≤ f x) (hg_meas : Measurable (Ωᶜ.indicator g))
    (hg_bdd : ∃ Bg : ℝ, ∀ x ∈ Ωᶜ, |g x| ≤ Bg) (hu : IsBoundedBorel u)
    (hsol : IsDPPSol (avgOpUpper d p m M ε) p ε Ω f g u) (x₀ : Euc d) :
    u x₀ = gameValueI m M ε hp hΩ.measurableSet (hΩ.measurableSet.inter MeasurableSet.univ)
        f g x₀ ∧
      u x₀ = gameValueII m M ε hp hΩ.measurableSet (hΩ.measurableSet.inter MeasurableSet.univ)
        f g x₀ :=
  have hsol' := (isDPPSol_def _ _ _ _).mp hsol
  gameValue_eq_of_dppSol hd hp hε hm hmM hΩ hbddΩ (hΩ.measurableSet.inter MeasurableSet.univ)
    hf_cont hg_meas hg_bdd hu ⟨fun x hx ↦ by
      have h1 := hsol'.1 x hx
      rw [avgOpUpper_def, ite_eq_left_iff.mpr fun h ↦ absurd (hf_nonneg x hx) h] at h1
      simpa using h1, hsol'.2⟩ x₀
/-- **Theorem (`\label{teo.valor.DPP}`, `main.tex` L1777–1780)** with `(M-m)` truncation: unique
bounded Borel DPP solution characterization of the game value for $f \ge 0$. -/
theorem teo_valor_DPP_trunc {d : ℕ} (hd : 0 < d) {p ε : ℝ} (hp : 2 < p) {Ω : Set (Euc d)}
    (hΩ : HasUniformExteriorBall Ω) (hε : ε ∈ Ioc (0 : ℝ) 1) {f g : Euc d → ℝ}
    (hf_cont : ContinuousOn f (closure Ω)) (hf_nonneg : ∀ x ∈ Ω, 0 ≤ f x)
    (hg_cont : ContinuousOn g Ωᶜ) (hg_bdd : ∃ Bg : ℝ, ∀ x ∈ Ωᶜ, |g x| ≤ Bg) :
    ∃! u : Euc d → ℝ, IsBoundedBorel u ∧
      IsDPPSol (avgOpUpper d p (truncLower p) (truncUpper p) ε) p ε Ω f g u ∧
      ∀ x₀ : Euc d,
        u x₀ = gameValueI (truncLower p) (truncUpper p) ε hp
            ((hasUniformExteriorBall_def Ω).mp hΩ).1.measurableSet
            (((hasUniformExteriorBall_def Ω).mp hΩ).1.measurableSet.inter MeasurableSet.univ)
            f g x₀ ∧
          u x₀ = gameValueII (truncLower p) (truncUpper p) ε hp
            ((hasUniformExteriorBall_def Ω).mp hΩ).1.measurableSet
            (((hasUniformExteriorBall_def Ω).mp hΩ).1.measurableSet.inter MeasurableSet.univ)
            f g x₀ := by
  have hΩ' := (hasUniformExteriorBall_def Ω).mp hΩ
  have hgm := measurable_indicator_of_continuousOn hΩ'.1.measurableSet.compl hg_cont
  obtain ⟨u, ⟨hu_bb, hu_sol⟩, hu_uniq⟩ := existsUnique_dppSol_trunc_upper hd hp hΩ'.1 hΩ'.2.1 hε
    hf_cont hgm hg_bdd
  exact ⟨u, ⟨hu_bb, hu_sol, fun x₀ ↦ teo_valor_DPP hd hp hε.1 (truncLower_pos p hε.1)
    (truncLower_le_truncUpper hp hε.1 hε.2) hΩ'.1 hΩ'.2.1 hf_cont hf_nonneg hgm hg_bdd hu_bb
    hu_sol x₀⟩, fun v ⟨hv_bb, hv_sol, _⟩ ↦ hu_uniq v ⟨hv_bb, hv_sol⟩⟩
end Papers.arxiv_2412_19410
