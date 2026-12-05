module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Harold Alcantara, Akiko Takeda,
   "Theoretical Smoothing Frameworks for Nonsmooth Simple Bilevel Problems", arXiv:2401.17852,
   https://arxiv.org/abs/2401.17852, DOI: https://doi.org/10.1287/moor.2024.0405. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_17852.LevelBoundedness
public import Papers.arxiv_2401_17852.QuadraticRegularizationBase

/-!
# Quadratic Regularization Formalization Note Counterexample (Section 3.2)

Machine-checked counterexample for Section 3.2 smooth gradient consistency
(`smoothing_bilevel.tex:1250–1258`, part (a)): on `Y = [0, 1]`, there exist `g` and `{g_μ}`
satisfying all standing Section 3 assumptions (`\label{assume:quadreg}`, slice convexity
of `g(x, ·)`, global Lipschitzness, uniform gradient boundedness, and global gradient consistency
of `{g_μ}`), such that `∇_x g(x, y) = 0` exists and is continuous on `ℝ × Y`, yet
`quadRegValueFun Y g_μ` fails gradient consistency at `0` because `∇_x g` is not continuous on the
open neighborhood `ℝ × O_Y`.
-/

public section

noncomputable section

open Filter Metric Set
open scoped Topology NNReal Pointwise InnerProductSpace Gradient

namespace Papers.arxiv_2401_17852

private lemma prodLp_ext {E F : Type*} {p q : WithLp 2 (E × F)}
    (h1 : p.fst = q.fst) (h2 : p.snd = q.snd) : p = q :=
  WithLp.ofLp_injective 2 (Prod.ext h1 h2)

private lemma norm_fst_le_prodLp {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (z : WithLp 2 (E × F)) :
    ‖z.fst‖ ≤ ‖z‖ := by
  have hle : ‖z.fst‖ ^ 2 ≤ ‖z‖ ^ 2 := by rw [prodLp_norm_sq]; linarith [sq_nonneg ‖z.snd‖]
  simpa [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hle

/-! ### Formalization Note Counterexample: `Ω × Y` vs. `Ω × O_Y` in Smooth Quadratic
Regularization -/

section FormalizationNoteQuadRegOY

private noncomputable def hypotSmooth (μ t : ℝ) : ℝ := Real.sqrt (t ^ 2 + μ ^ 2)

private noncomputable def plusSmooth (μ s : ℝ) : ℝ := (s + hypotSmooth μ s) / 2

private noncomputable def quadErratumG (z : WithLp 2 (ℝ × ℝ)) : ℝ :=
  max (-z.snd - |z.fst|) 0 + 2 * z.snd

private noncomputable def quadErratumGμ (μ : ℝ) (z : WithLp 2 (ℝ × ℝ)) : ℝ :=
  plusSmooth μ (-z.snd + 2 * μ - hypotSmooth μ z.fst) + 2 * z.snd

private lemma hypotSmooth_eq_norm (μ t : ℝ) : hypotSmooth μ t = ‖WithLp.toLp 2 (t, μ)‖ := by
  rw [← Real.sqrt_sq (norm_nonneg _), prodLp_norm_sq]; simp [hypotSmooth]

private lemma hypotSmooth_pos {μ : ℝ} (hμ : 0 < μ) (t : ℝ) : 0 < hypotSmooth μ t :=
  Real.sqrt_pos.2 (by positivity)

private lemma abs_le_hypotSmooth (μ t : ℝ) : |t| ≤ hypotSmooth μ t := by
  rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg μ])

private lemma hypotSmooth_le_add {μ : ℝ} (hμ : 0 ≤ μ) (t : ℝ) : hypotSmooth μ t ≤ |t| + μ :=
  Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [abs_nonneg t, sq_abs t]⟩

private lemma abs_hypotSmooth_sub_le (μ a b : ℝ) :
    |hypotSmooth μ a - hypotSmooth μ b| ≤ |a - b| := by
  rw [hypotSmooth_eq_norm, hypotSmooth_eq_norm]
  refine (abs_norm_sub_norm_le _ _).trans_eq ?_
  have hsub : WithLp.toLp 2 (a, μ) - WithLp.toLp 2 (b, μ) = WithLp.toLp 2 (a - b, (0 : ℝ)) :=
    prodLp_ext rfl (sub_self μ)
  rw [hsub, ← Real.sqrt_sq (norm_nonneg _), prodLp_norm_sq]; simp [Real.sqrt_sq_eq_abs]

private lemma abs_plusSmooth_sub_le (μ a b : ℝ) :
    |plusSmooth μ a - plusSmooth μ b| ≤ |a - b| := by
  have heq : plusSmooth μ a - plusSmooth μ b =
      ((a - b) + (hypotSmooth μ a - hypotSmooth μ b)) / 2 := by dsimp [plusSmooth]; ring
  rw [heq, abs_div, Nat.abs_ofNat]
  linarith [abs_add_le (a - b) (hypotSmooth μ a - hypotSmooth μ b), abs_hypotSmooth_sub_le μ a b]

private lemma abs_plusSmooth_sub_max_le {μ : ℝ} (hμ : 0 ≤ μ) (s : ℝ) :
    |plusSmooth μ s - max s 0| ≤ μ / 2 := by
  have hmax : 2 * max s 0 = s + |s| := by
    rcases le_total s 0 with hs | hs
    · rw [max_eq_right hs, abs_of_nonpos hs]; ring
    · rw [max_eq_left hs, abs_of_nonneg hs]; ring
  have heq : plusSmooth μ s - max s 0 = (hypotSmooth μ s - |s|) / 2 := by
    dsimp [plusSmooth]; linarith
  rw [heq, abs_le]
  constructor <;> linarith [abs_le_hypotSmooth μ s, hypotSmooth_le_add hμ s]

private lemma abs_quadErratumGμ_sub_le {μ : ℝ} (hμ : 0 ≤ μ) (z : WithLp 2 (ℝ × ℝ)) :
    |quadErratumGμ μ z - quadErratumG z| ≤ 4 * μ := by
  let s₀ : ℝ := -z.snd - |z.fst|
  let s₁ : ℝ := -z.snd + 2 * μ - hypotSmooth μ z.fst
  have hdiff : quadErratumGμ μ z - quadErratumG z =
      (plusSmooth μ s₁ - plusSmooth μ s₀) + (plusSmooth μ s₀ - max s₀ 0) := by
    dsimp [quadErratumGμ, quadErratumG, s₀, s₁]; ring
  have hs : |s₁ - s₀| ≤ 3 * μ := by
    have heq : s₁ - s₀ = 2 * μ - (hypotSmooth μ z.fst - |z.fst|) := by dsimp [s₀, s₁]; ring
    rw [heq, abs_le]
    constructor <;> linarith [abs_le_hypotSmooth μ z.fst, hypotSmooth_le_add hμ z.fst]
  rw [hdiff]
  linarith [abs_add_le (plusSmooth μ s₁ - plusSmooth μ s₀) (plusSmooth μ s₀ - max s₀ 0),
    abs_plusSmooth_sub_le μ s₁ s₀, abs_plusSmooth_sub_max_le hμ s₀]

private lemma hasDerivAt_hypotSmooth {μ : ℝ} (hμ : 0 < μ) (t : ℝ) :
    HasDerivAt (hypotSmooth μ) (t / hypotSmooth μ t) t := by
  have h1 : HasDerivAt (fun u : ℝ ↦ u ^ 2 + μ ^ 2) (2 * t) t := by
    simpa using ((hasDerivAt_id t).pow 2).add_const (μ ^ 2)
  refine ((Real.hasDerivAt_sqrt (by positivity : t ^ 2 + μ ^ 2 ≠ 0)).comp t h1).congr_deriv ?_
  dsimp [hypotSmooth]; ring

private lemma hasDerivAt_plusSmooth {μ : ℝ} (hμ : 0 < μ) (s : ℝ) :
    HasDerivAt (plusSmooth μ) ((1 + s / hypotSmooth μ s) / 2) s := by
  refine (((hasDerivAt_id s).add (hasDerivAt_hypotSmooth hμ s)).div_const 2).congr_of_eventuallyEq
    (Eventually.of_forall fun u ↦ ?_)
  dsimp [plusSmooth]

private lemma hasGradientAt_quadErratumGμ {μ : ℝ} (hμ : 0 < μ) (z : WithLp 2 (ℝ × ℝ)) :
    let s : ℝ := -z.snd + 2 * μ - hypotSmooth μ z.fst
    let α : ℝ := (1 + s / hypotSmooth μ s) / 2
    let β : ℝ := z.fst / hypotSmooth μ z.fst
    HasGradientAt (quadErratumGμ μ) (WithLp.toLp 2 (-α * β, 2 - α)) z := by
  intro s α β
  rw [hasGradientAt_iff_hasFDerivAt]
  let fstL : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).toContinuousLinearMap
  let sndL : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).toContinuousLinearMap
  have hhyp : HasFDerivAt (fun w : WithLp 2 (ℝ × ℝ) ↦ hypotSmooth μ w.fst) (β • fstL) z :=
    (hasDerivAt_hypotSmooth hμ z.fst).comp_hasFDerivAt z fstL.hasFDerivAt
  have harg : HasFDerivAt (fun w : WithLp 2 (ℝ × ℝ) ↦ -w.snd + 2 * μ - hypotSmooth μ w.fst)
      (-sndL - β • fstL) z :=
    ((sndL.hasFDerivAt.neg.add_const (2 * μ)).sub hhyp)
  have hplus := (hasDerivAt_plusSmooth hμ s).comp_hasFDerivAt z harg
  refine ((hplus.add (sndL.hasFDerivAt.const_smul (2 : ℝ))).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)).congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, sub_apply, neg_apply,
    InnerProductSpace.toDual_apply_apply, WithLp.prod_inner_apply, fstL, sndL, smul_eq_mul]
  change α * (-v.snd - β * v.fst) + 2 * v.snd = v.fst * (-α * β) + v.snd * (2 - α)
  ring

private lemma lipschitzWith_quadErratumG : LipschitzWith 4 quadErratumG := by
  refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
  rw [NNReal.coe_ofNat, Real.dist_eq, dist_eq_norm]
  have hfst : |z₁.fst - z₂.fst| ≤ ‖z₁ - z₂‖ := by
    simpa [Real.norm_eq_abs] using norm_fst_le_prodLp (z₁ - z₂)
  have hsnd : |z₁.snd - z₂.snd| ≤ ‖z₁ - z₂‖ := by
    have hle : (z₁.snd - z₂.snd) ^ 2 ≤ ‖z₁ - z₂‖ ^ 2 := by
      rw [prodLp_norm_sq]
      have heq : ‖(z₁ - z₂).snd‖ ^ 2 = (z₁.snd - z₂.snd) ^ 2 := by
        change ‖z₁.snd - z₂.snd‖ ^ 2 = _
        rw [Real.norm_eq_abs, sq_abs]
      linarith [sq_nonneg ‖(z₁ - z₂).fst‖]
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg (z₁ - z₂))]
    exact Real.sqrt_le_sqrt hle
  have hmax : |max (-z₁.snd - |z₁.fst|) 0 - max (-z₂.snd - |z₂.fst|) 0| ≤
      |(-z₁.snd - |z₁.fst|) - (-z₂.snd - |z₂.fst|)| := by
    have h1 : ∀ a b : ℝ, max a 0 - max b 0 ≤ |a - b| := fun a b ↦ by
      rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb
      · rw [max_eq_right ha, max_eq_right hb, sub_self]; exact abs_nonneg _
      · rw [max_eq_right ha, max_eq_left hb]; linarith [abs_nonneg (a - b)]
      · rw [max_eq_left ha, max_eq_right hb]
        have : a - 0 ≤ a - b := by linarith
        exact this.trans (le_abs_self _)
      · rw [max_eq_left ha, max_eq_left hb]; exact le_abs_self _
    rw [abs_le]; refine ⟨?_, h1 _ _⟩
    have h2 := h1 (-z₂.snd - |z₂.fst|) (-z₁.snd - |z₁.fst|)
    rw [abs_sub_comm] at h2; linarith
  have habs_fst : |(|z₁.fst| - |z₂.fst|)| ≤ |z₁.fst - z₂.fst| :=
    abs_abs_sub_abs_le_abs_sub _ _
  have harg : |(-z₁.snd - |z₁.fst|) - (-z₂.snd - |z₂.fst|)| ≤ 2 * ‖z₁ - z₂‖ := by
    calc |(-z₁.snd - |z₁.fst|) - (-z₂.snd - |z₂.fst|)|
        = |-(z₁.snd - z₂.snd) - (|z₁.fst| - |z₂.fst|)| := by ring_nf
      _ ≤ |-(z₁.snd - z₂.snd)| + |(|z₁.fst| - |z₂.fst|)| := abs_sub _ _
      _ = |z₁.snd - z₂.snd| + |(|z₁.fst| - |z₂.fst|)| := by rw [abs_neg]
      _ ≤ ‖z₁ - z₂‖ + ‖z₁ - z₂‖ := add_le_add hsnd (habs_fst.trans hfst)
      _ = 2 * ‖z₁ - z₂‖ := by ring
  have hdiff : quadErratumG z₁ - quadErratumG z₂ =
      (max (-z₁.snd - |z₁.fst|) 0 - max (-z₂.snd - |z₂.fst|) 0) + 2 * (z₁.snd - z₂.snd) := by
    dsimp [quadErratumG]; ring
  rw [hdiff]
  calc |(max (-z₁.snd - |z₁.fst|) 0 - max (-z₂.snd - |z₂.fst|) 0) + 2 * (z₁.snd - z₂.snd)|
      ≤ |max (-z₁.snd - |z₁.fst|) 0 - max (-z₂.snd - |z₂.fst|) 0| + |2 * (z₁.snd - z₂.snd)| :=
        abs_add_le _ _
    _ ≤ 2 * ‖z₁ - z₂‖ + 2 * ‖z₁ - z₂‖ := by
        rw [abs_mul, Nat.abs_ofNat]
        exact add_le_add (hmax.trans harg) (mul_le_mul_of_nonneg_left hsnd (by norm_num))
    _ = 4 * ‖z₁ - z₂‖ := by ring

private lemma affine_mem_clarkeGradSubdiff_quadErratumG {z₀ : WithLp 2 (ℝ × ℝ)}
    {z : ℕ → WithLp 2 (ℝ × ℝ)} (hz : Tendsto z atTop (𝓝 z₀)) {a b c : ℝ}
    (hev : ∀ n, quadErratumG =ᶠ[𝓝 (z n)] fun w ↦ a * w.fst + b * w.snd + c) :
    WithLp.toLp 2 (a, b) ∈ VariationalAnalysis.clarkeGradSubdiff quadErratumG z₀ := by
  have hlip : VariationalAnalysis.IsLocallyLipschitzAt quadErratumG z₀ :=
    ⟨4, VariationalAnalysis.isLocallyLipschitzWithAt_coe_iff_exists_lipschitzOnWith.2
      ⟨Set.univ, univ_mem, lipschitzWith_quadErratumG.lipschitzOnWith⟩⟩
  refine VariationalAnalysis.mem_clarkeGradSubdiff_of_tendsto hlip hz tendsto_const_nhds
    (Eventually.of_forall fun n ↦ ?_)
  let L : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ := innerSL ℝ (WithLp.toLp 2 (a, b))
  have hfderiv : ∀ᶠ w in 𝓝 (z n), HasFDerivAt quadErratumG L w := by
    refine (hev n).eventually_nhds.mono fun w hw ↦ ?_
    have hL : HasFDerivAt (fun u : WithLp 2 (ℝ × ℝ) ↦ L u + c) L w := L.hasFDerivAt.add_const c
    refine hL.congr_of_eventuallyEq (hw.mono fun u hu ↦ ?_)
    dsimp only at hu ⊢
    rw [hu]; simp [L, innerSL_apply_apply, WithLp.prod_inner_apply]; ring
  rw [HasFDerivAt.clarkeGradSubdiff_eq_singleton_of_continuousAt hfderiv continuousAt_const]
  exact mem_singleton _

private lemma norm_gradient_quadErratumGμ_le {μ : ℝ} (hμ : 0 < μ) (z : WithLp 2 (ℝ × ℝ)) :
    ‖gradient (quadErratumGμ μ) z‖ ≤ 3 := by
  have hg := (hasGradientAt_quadErratumGμ hμ z).gradient
  rw [hg]
  set s : ℝ := -z.snd + 2 * μ - hypotSmooth μ z.fst
  set α : ℝ := (1 + s / hypotSmooth μ s) / 2
  set β : ℝ := z.fst / hypotSmooth μ z.fst
  have hα_abs : |s / hypotSmooth μ s| ≤ 1 := by
    rw [abs_div, abs_of_pos (hypotSmooth_pos hμ _), div_le_one (hypotSmooth_pos hμ _)]
    exact abs_le_hypotSmooth μ _
  have hα0 : 0 ≤ α := by dsimp [α]; linarith [(abs_le.1 hα_abs).1]
  have hα1 : α ≤ 1 := by dsimp [α]; linarith [(abs_le.1 hα_abs).2]
  have hβ_abs : |β| ≤ 1 := by
    dsimp [β]
    rw [abs_div, abs_of_pos (hypotSmooth_pos hμ _), div_le_one (hypotSmooth_pos hμ _)]
    exact abs_le_hypotSmooth μ _
  have h1 : |-α * β| ≤ 1 := by
    rw [abs_mul, abs_neg, abs_of_nonneg hα0]
    exact (mul_le_mul hα1 hβ_abs (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have h2 : |2 - α| ≤ 2 := abs_le.2 ⟨by linarith, by linarith⟩
  have hsq : ‖WithLp.toLp 2 (-α * β, 2 - α)‖ ^ 2 ≤ 3 ^ 2 := by
    rw [prodLp_norm_sq, WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs, Real.norm_eq_abs]
    nlinarith [abs_nonneg (-α * β), abs_nonneg (2 - α)]
  exact le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) hsq

private lemma isGradientConsistentOn_quadErratumG :
    IsGradientConsistentOn (prodLpSet Set.univ Set.univ) quadErratumG quadErratumGμ := by
  have hcont_g : Continuous quadErratumG := lipschitzWith_quadErratumG.continuous
  let sFun : ℝ → WithLp 2 (ℝ × ℝ) → ℝ := fun μ z ↦ -z.snd + 2 * μ - hypotSmooth μ z.fst
  let αFun : ℝ → WithLp 2 (ℝ × ℝ) → ℝ := fun μ z ↦ (1 + sFun μ z / hypotSmooth μ (sFun μ z)) / 2
  let βFun : ℝ → WithLp 2 (ℝ × ℝ) → ℝ := fun μ z ↦ z.fst / hypotSmooth μ z.fst
  let gradField : ℝ → WithLp 2 (ℝ × ℝ) → WithLp 2 (ℝ × ℝ) :=
    fun μ z ↦ WithLp.toLp 2 (-αFun μ z * βFun μ z, 2 - αFun μ z)
  have hcd_all : ∀ μ > 0, ContDiffOn ℝ 1 (quadErratumGμ μ) Set.univ ∧
      ∀ z ∈ (Set.univ : Set (WithLp 2 (ℝ × ℝ))), gradient (quadErratumGμ μ) z = gradField μ z := by
    intro μ hμ
    refine contDiffOn_one_of_hasGradientAt isOpen_univ
      (fun z _ ↦ hasGradientAt_quadErratumGμ hμ z) ?_
    have he := (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).continuous
    have hfst : Continuous (fun z : WithLp 2 (ℝ × ℝ) ↦ z.fst) := continuous_fst.comp he
    have hsnd : Continuous (fun z : WithLp 2 (ℝ × ℝ) ↦ z.snd) := continuous_snd.comp he
    have hhyp_fst : Continuous (fun z : WithLp 2 (ℝ × ℝ) ↦ hypotSmooth μ z.fst) :=
      Real.continuous_sqrt.comp ((hfst.pow 2).add continuous_const)
    have hs_cont : Continuous (sFun μ) := (hsnd.neg.add continuous_const).sub hhyp_fst
    have hhyp_s : Continuous (fun z : WithLp 2 (ℝ × ℝ) ↦ hypotSmooth μ (sFun μ z)) :=
      Real.continuous_sqrt.comp ((hs_cont.pow 2).add continuous_const)
    have hα_cont : Continuous (αFun μ) :=
      (continuous_const.add (hs_cont.div hhyp_s fun z ↦ (hypotSmooth_pos hμ _).ne')).div_const 2
    have hβ_cont : Continuous (βFun μ) :=
      hfst.div hhyp_fst fun z ↦ (hypotSmooth_pos hμ _).ne'
    exact (continuous_toLp_prod.comp
      ((hα_cont.neg.mul hβ_cont).prodMk (continuous_const.sub hα_cont))).continuousOn
  have huniv_eq : prodLpSet (Set.univ : Set ℝ) (Set.univ : Set ℝ) = Set.univ := by ext z; simp
  rw [huniv_eq]
  have hsm : IsSmoothApproxFamilyOn Set.univ quadErratumG quadErratumGμ := by
    refine isSmoothApproxFamilyOn_of_seq (fun μ hμ ↦ (hcd_all μ hμ).1)
      fun z₀ _ z μ hz hp hm ↦ ?_
    have hdiff : Tendsto (fun k ↦ quadErratumGμ (μ k) (z k) - quadErratumG (z k))
        atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.2 <| squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun k ↦ by simpa [Real.norm_eq_abs] using abs_quadErratumGμ_sub_le (hp k).le (z k))
        (by simpa using hm.const_mul 4)
    simpa [sub_add_cancel] using hdiff.add ((hcont_g.tendsto z₀).comp hz)
  refine ⟨isOpen_univ, hcont_g.continuousOn, hsm, fun z₀ _ ↦ ?_⟩
  have hα_mem : ∀ μ > 0, ∀ z, αFun μ z ∈ Icc (0 : ℝ) 1 := fun μ hμ z ↦ by
    have h : |sFun μ z / hypotSmooth μ (sFun μ z)| ≤ 1 := by
      rw [abs_div, abs_of_pos (hypotSmooth_pos hμ _), div_le_one (hypotSmooth_pos hμ _)]
      exact abs_le_hypotSmooth μ _
    dsimp [αFun]; constructor <;> linarith [(abs_le.1 h).1, (abs_le.1 h).2]
  have hβ_mem : ∀ μ > 0, ∀ z, βFun μ z ∈ Icc (-1 : ℝ) 1 := fun μ hμ z ↦ by
    refine Set.mem_Icc.2 (abs_le.1 ?_)
    dsimp [βFun]
    rw [abs_div, abs_of_pos (hypotSmooth_pos hμ _), div_le_one (hypotSmooth_pos hμ _)]
    exact abs_le_hypotSmooth μ _
  refine ⟨?_, ?_⟩
  · let μs : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
    have hcb : ∀ k, gradient (quadErratumGμ (μs k)) z₀ ∈ closedBall (0 : WithLp 2 (ℝ × ℝ)) 3 :=
      fun k ↦ by
        rw [mem_closedBall, dist_zero_right]
        exact norm_gradient_quadErratumGμ_le (by dsimp [μs]; positivity) z₀
    obtain ⟨ξ₀, _, ns, hns, hlim⟩ := (isCompact_closedBall _ 3).tendsto_subseq hcb
    exact ⟨ξ₀, mem_gradOuterLimit_iff.2 ⟨fun _ ↦ z₀, μs ∘ ns, tendsto_const_nhds,
      fun k ↦ by dsimp [μs]; positivity,
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hns.tendsto_atTop, hlim⟩⟩
  · intro ξ hξ
    obtain ⟨z, μ, hz, hp, hm, hg⟩ := mem_gradOuterLimit_iff.1 hξ
    have hpair_mem : ∀ k, (αFun (μ k) (z k), βFun (μ k) (z k)) ∈
        Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := fun k ↦ ⟨hα_mem (μ k) (hp k) (z k),
          hβ_mem (μ k) (hp k) (z k)⟩
    obtain ⟨⟨α₀, β₀⟩, ⟨hα₀, hβ₀⟩, ns, hns, hpair_lim⟩ :=
      (isCompact_Icc.prod isCompact_Icc).tendsto_subseq hpair_mem
    have hα_lim : Tendsto (fun j ↦ αFun (μ (ns j)) (z (ns j))) atTop (𝓝 α₀) :=
      continuous_fst.continuousAt.tendsto.comp hpair_lim
    have hβ_lim : Tendsto (fun j ↦ βFun (μ (ns j)) (z (ns j))) atTop (𝓝 β₀) :=
      continuous_snd.continuousAt.tendsto.comp hpair_lim
    have hξ_eq : ξ = WithLp.toLp 2 (-α₀ * β₀, 2 - α₀) := by
      have hg_sub : Tendsto (fun j ↦ gradient (quadErratumGμ (μ (ns j))) (z (ns j)))
          atTop (𝓝 ξ) := hg.comp hns.tendsto_atTop
      have hg_eq : (fun j ↦ gradient (quadErratumGμ (μ (ns j))) (z (ns j))) =
          fun j ↦ WithLp.toLp 2 (-αFun (μ (ns j)) (z (ns j)) * βFun (μ (ns j)) (z (ns j)),
            2 - αFun (μ (ns j)) (z (ns j))) :=
        funext fun j ↦ (hcd_all (μ (ns j)) (hp (ns j))).2 _ (mem_univ _)
      rw [hg_eq] at hg_sub
      exact tendsto_nhds_unique hg_sub ((continuous_toLp_prod.tendsto _).comp
        ((hα_lim.neg.mul hβ_lim).prodMk_nhds (tendsto_const_nhds.sub hα_lim)))
    have hratio_pos : ∀ {u : ℕ → ℝ} {u₀ : ℝ}, 0 < u₀ →
        Tendsto u atTop (𝓝 u₀) →
        Tendsto (fun j ↦ u j / hypotSmooth (μ (ns j)) (u j)) atTop (𝓝 1) := by
      intro u u₀ hu₀ hu
      have hden : Tendsto (fun j ↦ hypotSmooth (μ (ns j)) (u j)) atTop (𝓝 u₀) := by
        have h1 : Tendsto (fun j ↦ (u j) ^ 2 + (μ (ns j)) ^ 2) atTop (𝓝 (u₀ ^ 2 + 0 ^ 2)) :=
          (hu.pow 2).add ((hm.comp hns.tendsto_atTop).pow 2)
        have hsq : Real.sqrt (u₀ ^ 2 + 0 ^ 2) = u₀ := by
          rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq hu₀.le]
        rw [← hsq]
        exact (Real.continuous_sqrt.tendsto _).comp h1
      have hdiv : u₀ / u₀ = 1 := div_self hu₀.ne'
      rw [← hdiv]
      exact hu.div hden hu₀.ne'
    have hratio_neg : ∀ {u : ℕ → ℝ} {u₀ : ℝ}, u₀ < 0 →
        Tendsto u atTop (𝓝 u₀) →
        Tendsto (fun j ↦ u j / hypotSmooth (μ (ns j)) (u j)) atTop (𝓝 (-1)) := by
      intro u u₀ hu₀ hu
      have hden : Tendsto (fun j ↦ hypotSmooth (μ (ns j)) (u j)) atTop (𝓝 (-u₀)) := by
        have h1 : Tendsto (fun j ↦ (u j) ^ 2 + (μ (ns j)) ^ 2) atTop (𝓝 (u₀ ^ 2 + 0 ^ 2)) :=
          (hu.pow 2).add ((hm.comp hns.tendsto_atTop).pow 2)
        have hsq : Real.sqrt (u₀ ^ 2 + 0 ^ 2) = -u₀ := by
          rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs, abs_of_neg hu₀]
        rw [← hsq]
        exact (Real.continuous_sqrt.tendsto _).comp h1
      have hdiv : u₀ / -u₀ = -1 := by field_simp [hu₀.ne]
      rw [← hdiv]
      exact hu.div hden (neg_pos.2 hu₀).ne'
    have he := (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).continuous
    have hzfst : Tendsto (fun j ↦ (z (ns j)).fst) atTop (𝓝 z₀.fst) :=
      (continuous_fst.comp he).continuousAt.tendsto.comp (hz.comp hns.tendsto_atTop)
    have hzsnd : Tendsto (fun j ↦ (z (ns j)).snd) atTop (𝓝 z₀.snd) :=
      (continuous_snd.comp he).continuousAt.tendsto.comp (hz.comp hns.tendsto_atTop)
    have hs_lim : Tendsto (fun j ↦ sFun (μ (ns j)) (z (ns j))) atTop (𝓝 (-z₀.snd - |z₀.fst|)) := by
      have hhyp : Tendsto (fun j ↦ hypotSmooth (μ (ns j)) (z (ns j)).fst) atTop (𝓝 |z₀.fst|) := by
        have h1 : Tendsto (fun j ↦ ((z (ns j)).fst) ^ 2 + (μ (ns j)) ^ 2)
            atTop (𝓝 (z₀.fst ^ 2 + 0 ^ 2)) :=
          (hzfst.pow 2).add ((hm.comp hns.tendsto_atTop).pow 2)
        have hsq : Real.sqrt (z₀.fst ^ 2 + 0 ^ 2) = |z₀.fst| := by
          rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs]
        rw [← hsq]
        exact (Real.continuous_sqrt.tendsto _).comp h1
      have h2m : Tendsto (fun j ↦ (2 : ℝ) * μ (ns j)) atTop (𝓝 (2 * 0)) :=
        (hm.comp hns.tendsto_atTop).const_mul 2
      have hlim_eq : -z₀.snd + 2 * 0 - |z₀.fst| = -z₀.snd - |z₀.fst| := by ring
      rw [← hlim_eq]
      exact (hzsnd.neg.add h2m).sub hhyp
    have hβ_pos : 0 < z₀.fst → β₀ = 1 := fun hpos ↦
      tendsto_nhds_unique hβ_lim (hratio_pos hpos hzfst)
    have hβ_neg : z₀.fst < 0 → β₀ = -1 := fun hneg ↦
      tendsto_nhds_unique hβ_lim (hratio_neg hneg hzfst)
    have hopen_zero : ∀ {w : WithLp 2 (ℝ × ℝ)}, -w.snd - |w.fst| < 0 →
        quadErratumG =ᶠ[𝓝 w] fun u ↦ 0 * u.fst + 2 * u.snd + 0 := by
      intro w hw
      have hcont_s : Continuous (fun u : WithLp 2 (ℝ × ℝ) ↦ -u.snd - |u.fst|) :=
        (continuous_snd.comp he).neg.sub (continuous_abs.comp (continuous_fst.comp he))
      filter_upwards [hcont_s.continuousAt.eventually (gt_mem_nhds hw)] with u hu
      change max (-u.snd - |u.fst|) 0 + 2 * u.snd = _
      rw [max_eq_right (le_of_lt hu)]; ring
    have hopen_pos : ∀ {w : WithLp 2 (ℝ × ℝ)}, 0 < w.fst → 0 < -w.snd - w.fst →
        quadErratumG =ᶠ[𝓝 w] fun u ↦ (-1) * u.fst + 1 * u.snd + 0 := by
      intro w hw1 hw2
      have hc1 : Continuous (fun u : WithLp 2 (ℝ × ℝ) ↦ u.fst) := continuous_fst.comp he
      have hc2 : Continuous (fun u : WithLp 2 (ℝ × ℝ) ↦ -u.snd - u.fst) :=
        (continuous_snd.comp he).neg.sub hc1
      filter_upwards [hc1.continuousAt.eventually (lt_mem_nhds hw1),
        hc2.continuousAt.eventually (lt_mem_nhds hw2)] with u hu1 hu2
      change max (-u.snd - |u.fst|) 0 + 2 * u.snd = _
      have hu1' : 0 < u.fst := hu1
      have hu2' : 0 < -u.snd - u.fst := hu2
      rw [abs_of_pos hu1', max_eq_left hu2'.le]; ring
    have hopen_neg : ∀ {w : WithLp 2 (ℝ × ℝ)}, w.fst < 0 → 0 < -w.snd + w.fst →
        quadErratumG =ᶠ[𝓝 w] fun u ↦ 1 * u.fst + 1 * u.snd + 0 := by
      intro w hw1 hw2
      have hc1 : Continuous (fun u : WithLp 2 (ℝ × ℝ) ↦ u.fst) := continuous_fst.comp he
      have hc2 : Continuous (fun u : WithLp 2 (ℝ × ℝ) ↦ -u.snd + u.fst) :=
        (continuous_snd.comp he).neg.add hc1
      filter_upwards [hc1.continuousAt.eventually (gt_mem_nhds hw1),
        hc2.continuousAt.eventually (lt_mem_nhds hw2)] with u hu1 hu2
      change max (-u.snd - |u.fst|) 0 + 2 * u.snd = _
      have hu1' : u.fst < 0 := hu1
      have hu2' : 0 < -u.snd + u.fst := hu2
      rw [abs_of_neg hu1', sub_neg_eq_add, max_eq_left hu2'.le]; ring
    let invN : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
    have hinvN_pos : ∀ n, 0 < invN n := fun n ↦ by dsimp [invN]; positivity
    have hray : ∀ (dx dy : ℝ),
        Tendsto (fun n : ℕ ↦ WithLp.toLp 2 (z₀.fst + dx * invN n,
          z₀.snd + dy * invN n)) atTop (𝓝 z₀) := fun dx dy ↦ by
      have h0 : ∀ c : ℝ, Tendsto (fun n : ℕ ↦ c * invN n) atTop (𝓝 0) := fun c ↦ by
        rw [← mul_zero c]
        exact tendsto_one_div_add_atTop_nhds_zero_nat.const_mul c
      have hp1 := ((tendsto_const_nhds (x := z₀.fst)).add (h0 dx)).prodMk_nhds
        ((tendsto_const_nhds (x := z₀.snd)).add (h0 dy))
      have hz0 : WithLp.toLp 2 (z₀.fst + 0, z₀.snd + 0) = z₀ :=
        prodLp_ext (add_zero _) (add_zero _)
      have hc := (continuous_toLp_prod.tendsto _).comp hp1
      rwa [hz0] at hc
    have hsub_conv : Convex ℝ (VariationalAnalysis.clarkeGradSubdiff quadErratumG z₀) :=
      VariationalAnalysis.convex_clarkeGradSubdiff quadErratumG z₀
    have h_active_branch : 0 ≤ -z₀.snd - |z₀.fst| →
        WithLp.toLp 2 (-β₀, 1) ∈ VariationalAnalysis.clarkeGradSubdiff quadErratumG z₀ := by
      intro hge
      rcases lt_trichotomy z₀.fst 0 with hx_lt | hx_eq | hx_gt
      · rw [hβ_neg hx_lt, neg_neg]
        refine affine_mem_clarkeGradSubdiff_quadErratumG (hray (-1) (-2)) fun n ↦
          hopen_neg (by dsimp; linarith [hinvN_pos n]) ?_
        dsimp
        have habs : |z₀.fst| = -z₀.fst := abs_of_neg hx_lt
        linarith [hinvN_pos n]
      · have hm1 : WithLp.toLp 2 (-1, 1) ∈
            VariationalAnalysis.clarkeGradSubdiff quadErratumG z₀ :=
          affine_mem_clarkeGradSubdiff_quadErratumG (hray 1 (-2)) fun n ↦
            hopen_pos (by dsimp; rw [hx_eq]; linarith [hinvN_pos n]) (by
              dsimp; rw [hx_eq, abs_zero] at hge; rw [hx_eq]
              linarith [hinvN_pos n])
        have hp1 : WithLp.toLp 2 (1, 1) ∈
            VariationalAnalysis.clarkeGradSubdiff quadErratumG z₀ :=
          affine_mem_clarkeGradSubdiff_quadErratumG (hray (-1) (-2)) fun n ↦
            hopen_neg (by dsimp; rw [hx_eq]; linarith [hinvN_pos n]) (by
              dsimp; rw [hx_eq, abs_zero] at hge; rw [hx_eq]
              linarith [hinvN_pos n])
        have hcomb : ((1 + β₀) / 2) • WithLp.toLp 2 ((-1 : ℝ), (1 : ℝ)) +
            ((1 - β₀) / 2) • WithLp.toLp 2 ((1 : ℝ), (1 : ℝ)) = WithLp.toLp 2 (-β₀, 1) :=
          prodLp_ext (by simp; ring) (by simp; ring)
        rw [← hcomb]
        exact hsub_conv hm1 hp1 (by linarith [hβ₀.1]) (by linarith [hβ₀.2]) (by ring)
      · rw [hβ_pos hx_gt]
        refine affine_mem_clarkeGradSubdiff_quadErratumG (hray 1 (-2)) fun n ↦
          hopen_pos (by dsimp; linarith [hinvN_pos n]) ?_
        dsimp
        have habs : |z₀.fst| = z₀.fst := abs_of_pos hx_gt
        linarith [hinvN_pos n]
    rw [hξ_eq]
    rcases lt_trichotomy (-z₀.snd - |z₀.fst|) 0 with hs_lt | hs_eq | hs_gt
    · have hα0 : α₀ = 0 := by
        have hr := hratio_neg hs_lt hs_lim
        have h1 : Tendsto (fun j ↦ αFun (μ (ns j)) (z (ns j))) atTop (𝓝 ((1 + (-1)) / 2)) :=
          (tendsto_const_nhds.add hr).div_const 2
        simpa using tendsto_nhds_unique hα_lim h1
      rw [hα0, neg_zero, zero_mul, sub_zero]
      exact affine_mem_clarkeGradSubdiff_quadErratumG (z := fun _ ↦ z₀) tendsto_const_nhds
        fun _ ↦ hopen_zero hs_lt
    · have hz_zero : WithLp.toLp 2 (0, 2) ∈
          VariationalAnalysis.clarkeGradSubdiff quadErratumG z₀ :=
        affine_mem_clarkeGradSubdiff_quadErratumG (hray 0 1) fun n ↦
          hopen_zero (by
            dsimp
            rw [zero_mul, add_zero]
            linarith [hinvN_pos n])
      have hz_act := h_active_branch hs_eq.ge
      have hcomb : (1 - α₀) • WithLp.toLp 2 ((0 : ℝ), (2 : ℝ)) +
          α₀ • WithLp.toLp 2 (-β₀, (1 : ℝ)) = WithLp.toLp 2 (-α₀ * β₀, 2 - α₀) :=
        prodLp_ext (by simp) (by simp; ring)
      rw [← hcomb]
      exact hsub_conv hz_zero hz_act (by linarith [hα₀.2]) hα₀.1 (by ring)
    · have hα1 : α₀ = 1 := by
        have hr := hratio_pos hs_gt hs_lim
        have h1 : Tendsto (fun j ↦ αFun (μ (ns j)) (z (ns j))) atTop (𝓝 ((1 + 1) / 2)) :=
          (tendsto_const_nhds.add hr).div_const 2
        simpa using tendsto_nhds_unique hα_lim h1
      rw [hα1, neg_one_mul, show (2 : ℝ) - 1 = 1 by norm_num]
      exact h_active_branch hs_gt.le

/-- **Formalization note counterexample for Section 3.2 smooth gradient consistency
(`smoothing_bilevel.tex`, lines 1250–1258, part (a))**: on `Y = [0, 1]`, there exist `g` and
`{g_μ}` satisfying all standing Section 3 assumptions (`\label{assume:quadreg}`, convexity of
`g(x, ·)`, global Lipschitz continuity, uniform gradient boundedness, and global gradient
consistency on `ℝ × ℝ`), such that `∇_x g(x, y) = 0` exists and is continuous on all of `ℝ × Y`,
yet `quadRegValueFun Y g_μ` is **not** gradient consistent at `0` (demonstrating why `∇_x g` must
exist and be continuous on `Ω × O_Y` rather than merely `Ω × Y`). -/
theorem not_isGradientConsistentAt_quadRegValueFun_of_hasGradientAt_on_Y :
    let Y : Set ℝ := Icc 0 1
    ∃ (g : WithLp 2 (ℝ × ℝ) → ℝ) (gμ : ℝ → WithLp 2 (ℝ × ℝ) → ℝ),
      Y.Nonempty ∧ IsCompact Y ∧ IsClosed Y ∧ Convex ℝ Y ∧
      LipschitzWith 4 g ∧
      (∀ x : ℝ, ConvexOn ℝ Set.univ (fun y ↦ g (WithLp.toLp 2 (x, y)))) ∧
      IsGradientConsistentOn (prodLpSet (Set.univ : Set ℝ) Set.univ) g gμ ∧
      SatisfiesQuadRegAssumption Set.univ Y gμ ∧
      ContinuousOn (fun p : ℝ × WithLp 2 (ℝ × ℝ) ↦ gμ p.1 p.2) (Ioi 0 ×ˢ Set.univ) ∧
      IsLevelBoundedOn Y g ∧
      IsUniformSmoothApproxOn Set.univ Y g gμ ∧
      (∀ μ > 0, ∀ z, ‖gradient (gμ μ) z‖ ≤ 3) ∧
      (∀ x ∈ (Set.univ : Set ℝ), ∀ y ∈ Y,
        HasGradientAt (fun x' ↦ g (WithLp.toLp 2 (x', y))) 0 x) ∧
      ContinuousOn (fun _ : ℝ × ℝ ↦ (0 : ℝ)) (Set.univ ×ˢ Y) ∧
      ¬ IsGradientConsistentAt (bilevelValueFun Y g) (quadRegValueFun Y gμ) 0 := by
  dsimp only
  refine ⟨quadErratumG, quadErratumGμ, ?_⟩
  let Y : Set ℝ := Icc (0 : ℝ) 1
  have hY_ne : Y.Nonempty := ⟨0, le_rfl, zero_le_one⟩
  have hY_comp : IsCompact Y := isCompact_Icc
  have hg_conv_y : ∀ x : ℝ,
      ConvexOn ℝ Set.univ (fun y ↦ quadErratumG (WithLp.toLp 2 (x, y))) := fun x ↦ by
    refine ⟨convex_univ, fun y₁ _ y₂ _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul, quadErratumG, WithLp.toLp_fst, WithLp.toLp_snd]
    have hlin : -(a * y₁ + b * y₂) - |x| = a * (-y₁ - |x|) + b * (-y₂ - |x|) := by
      calc -(a * y₁ + b * y₂) - |x| = -(a * y₁ + b * y₂) - (a + b) * |x| := by rw [hab]; ring
        _ = a * (-y₁ - |x|) + b * (-y₂ - |x|) := by ring
    have hmax1 : a * (-y₁ - |x|) + b * (-y₂ - |x|) ≤
        a * max (-y₁ - |x|) 0 + b * max (-y₂ - |x|) 0 :=
      add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)
    have hmax2 : (0 : ℝ) ≤ a * max (-y₁ - |x|) 0 + b * max (-y₂ - |x|) 0 :=
      add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _))
    have hmax : max (-(a * y₁ + b * y₂) - |x|) 0 ≤
        a * max (-y₁ - |x|) 0 + b * max (-y₂ - |x|) 0 := by
      rw [hlin]; exact max_le hmax1 hmax2
    linarith
  have hgμ_joint_cont :
      ContinuousOn (fun p : ℝ × WithLp 2 (ℝ × ℝ) ↦ quadErratumGμ p.1 p.2)
        (Ioi 0 ×ˢ Set.univ) := by
    have he := (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).continuous
    have hμ : Continuous (fun p : ℝ × WithLp 2 (ℝ × ℝ) ↦ p.1) := continuous_fst
    have hx : Continuous (fun p : ℝ × WithLp 2 (ℝ × ℝ) ↦ p.2.fst) :=
      (continuous_fst.comp he).comp continuous_snd
    have hy : Continuous (fun p : ℝ × WithLp 2 (ℝ × ℝ) ↦ p.2.snd) :=
      (continuous_snd.comp he).comp continuous_snd
    have hhyp_x : Continuous (fun p : ℝ × WithLp 2 (ℝ × ℝ) ↦ hypotSmooth p.1 p.2.fst) :=
      Real.continuous_sqrt.comp ((hx.pow 2).add (hμ.pow 2))
    have hs : Continuous (fun p : ℝ × WithLp 2 (ℝ × ℝ) ↦
        -p.2.snd + 2 * p.1 - hypotSmooth p.1 p.2.fst) :=
      (hy.neg.add (continuous_const.mul hμ)).sub hhyp_x
    have hhyp_s : Continuous (fun p : ℝ × WithLp 2 (ℝ × ℝ) ↦
        hypotSmooth p.1 (-p.2.snd + 2 * p.1 - hypotSmooth p.1 p.2.fst)) :=
      Real.continuous_sqrt.comp ((hs.pow 2).add (hμ.pow 2))
    have hall : Continuous (fun p : ℝ × WithLp 2 (ℝ × ℝ) ↦ quadErratumGμ p.1 p.2) :=
      ((hs.add hhyp_s).div_const 2).add (continuous_const.mul hy)
    exact hall.continuousOn
  have hplus_conv : ∀ μ > 0, ConvexOn ℝ Set.univ (plusSmooth μ) := fun μ _ ↦ by
    refine ⟨convex_univ, fun s₁ _ s₂ _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul, plusSmooth, hypotSmooth_eq_norm]
    have hcomb : WithLp.toLp 2 (a * s₁ + b * s₂, μ) =
        a • WithLp.toLp 2 (s₁, μ) + b • WithLp.toLp 2 (s₂, μ) :=
      prodLp_ext (by simp) (by simp [← add_mul, hab])
    have hnorm : ‖WithLp.toLp 2 (a * s₁ + b * s₂, μ)‖ ≤
        a * ‖WithLp.toLp 2 (s₁, μ)‖ + b * ‖WithLp.toLp 2 (s₂, μ)‖ := by
      rw [hcomb]
      exact (norm_add_le _ _).trans_eq
        (by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
    linarith
  have hA : SatisfiesQuadRegAssumption Set.univ Y quadErratumGμ := by
    refine satisfiesQuadRegAssumption_of_isCompact hY_comp
      (fun μ hμ ↦ isGradientConsistentOn_quadErratumG.2.2.1.contDiffOn hμ |>.continuousOn.mono
        (fun _ _ ↦ mem_prodLpSet_iff.2 ⟨trivial, trivial⟩)) ?_
    intro x _ μ hμ
    refine ⟨convex_Icc 0 1, fun y₁ _ y₂ _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul, quadErratumGμ, WithLp.toLp_fst, WithLp.toLp_snd]
    have harg' : -(a * y₁ + b * y₂) + 2 * μ - hypotSmooth μ x =
        a * (-y₁ + 2 * μ - hypotSmooth μ x) + b * (-y₂ + 2 * μ - hypotSmooth μ x) := by
      calc -(a * y₁ + b * y₂) + 2 * μ - hypotSmooth μ x
          = -(a * y₁ + b * y₂) + (a + b) * (2 * μ - hypotSmooth μ x) := by rw [hab]; ring
        _ = a * (-y₁ + 2 * μ - hypotSmooth μ x) + b * (-y₂ + 2 * μ - hypotSmooth μ x) := by ring
    have hp := (hplus_conv μ hμ).2 (mem_univ (-y₁ + 2 * μ - hypotSmooth μ x))
      (mem_univ (-y₂ + 2 * μ - hypotSmooth μ x)) ha hb hab
    simp only [smul_eq_mul] at hp
    rw [harg']; linarith
  have hunif : IsUniformSmoothApproxOn Set.univ Y quadErratumG quadErratumGμ := by
    intro K _ _ ε hε
    refine ⟨ε / 5, by positivity, fun μ hμ x _ y _ ↦ ?_⟩
    calc |quadErratumGμ μ (WithLp.toLp 2 (x, y)) - quadErratumG (WithLp.toLp 2 (x, y))|
        ≤ 4 * μ := abs_quadErratumGμ_sub_le hμ.1.le _
      _ < 4 * (ε / 5) := mul_lt_mul_of_pos_left hμ.2 (by norm_num)
      _ < ε := by linarith
  have hgrad_Y : ∀ x ∈ (Set.univ : Set ℝ), ∀ y ∈ Y,
      HasGradientAt (fun x' ↦ quadErratumG (WithLp.toLp 2 (x', y))) 0 x := by
    intro x _ y hy
    have heq : (fun x' : ℝ ↦ quadErratumG (WithLp.toLp 2 (x', y))) = fun _ ↦ 2 * y := by
      ext x'; dsimp [quadErratumG]
      rw [max_eq_right (by linarith [hy.1, abs_nonneg x']), zero_add]
    rw [heq, hasGradientAt_iff_hasFDerivAt]
    refine (hasFDerivAt_const (2 * y) x).congr_fderiv ?_
    ext; simp
  refine ⟨hY_ne, hY_comp, hY_comp.isClosed, convex_Icc 0 1, lipschitzWith_quadErratumG,
    hg_conv_y, isGradientConsistentOn_quadErratumG, hA, hgμ_joint_cont,
    (isLevelBoundedOn_iff.2 fun x' _ ↦ ⟨1, zero_lt_one,
      (hY_comp.isBounded.prod Metric.isBounded_ball).subset fun _ hp ↦ ⟨hp.1, hp.2.1⟩⟩),
    hunif, fun μ hμ z ↦ norm_gradient_quadErratumGμ_le hμ z, hgrad_Y, continuousOn_const,
    fun hgc_v ↦ ?_⟩
  have hv_eq_zero : bilevelValueFun Y quadErratumG = fun _ ↦ 0 := by
    ext x
    have h0 : (0 : ℝ) ∈ bilevelArgminSet Y quadErratumG x := by
      refine mem_bilevelArgminSet_iff.2 ⟨⟨le_rfl, zero_le_one⟩, fun y hy ↦ ?_⟩
      change quadErratumG (WithLp.toLp 2 (x, 0)) ≤ quadErratumG (WithLp.toLp 2 (x, y))
      dsimp [quadErratumG]
      have hx0 : -0 - |x| ≤ 0 := by linarith [abs_nonneg x]
      have hxy : -y - |x| ≤ 0 := by linarith [hy.1, abs_nonneg x]
      rw [max_eq_right hx0, max_eq_right hxy]
      linarith [hy.1]
    rw [bilevelValueFun_eq_of_mem_bilevelArgminSet h0]
    dsimp [quadErratumG]
    rw [max_eq_right (by linarith [abs_nonneg x])]; ring
  have hvμ_eq : ∀ μ > 0, ∀ x : ℝ,
      quadRegValueFun Y quadErratumGμ μ x = plusSmooth μ (2 * μ - hypotSmooth μ x) := by
    intro μ hμ x
    have h0 : (0 : ℝ) ∈ bilevelArgminSet Y (quadRegObj quadErratumGμ μ) x := by
      refine mem_bilevelArgminSet_iff.2 ⟨⟨le_rfl, zero_le_one⟩, fun y hy ↦ ?_⟩
      change quadRegObj quadErratumGμ μ (WithLp.toLp 2 (x, 0)) ≤
        quadRegObj quadErratumGμ μ (WithLp.toLp 2 (x, y))
      simp only [quadRegObj_apply, quadErratumGμ, WithLp.toLp_fst, WithLp.toLp_snd,
        neg_zero, zero_add, norm_zero, mul_zero, add_zero]
      have hlip := abs_plusSmooth_sub_le μ (2 * μ - hypotSmooth μ x)
        (-y + 2 * μ - hypotSmooth μ x)
      have hsub : (2 * μ - hypotSmooth μ x) - (-y + 2 * μ - hypotSmooth μ x) = y := by ring
      rw [hsub, abs_of_nonneg hy.1] at hlip
      have hy_nn : 0 ≤ (μ / 2) * ‖y‖ ^ 2 := by positivity
      linarith [(abs_le.1 hlip).2, hy.1]
    simpa [quadRegValueFun_apply, quadRegObj_apply, quadErratumGμ] using
      bilevelValueFun_eq_of_mem_bilevelArgminSet h0
  have hvμ_grad : ∀ μ > 0,
      gradient (quadRegValueFun Y quadErratumGμ μ) μ ∈ Icc (-1 : ℝ) (-(1 / (2 * Real.sqrt 2))) := by
    intro μ hμ
    let s : ℝ := 2 * μ - hypotSmooth μ μ
    let α : ℝ := (1 + s / hypotSmooth μ s) / 2
    let β : ℝ := μ / hypotSmooth μ μ
    have hd : HasDerivAt (quadRegValueFun Y quadErratumGμ μ) (-α * β) μ := by
      have h1 : HasDerivAt (fun x : ℝ ↦ 2 * μ - hypotSmooth μ x) (-β) μ := by
        simpa [β] using (hasDerivAt_hypotSmooth hμ μ).const_sub (2 * μ)
      have hc := (hasDerivAt_plusSmooth hμ s).comp μ h1
      refine (hc.congr_deriv ?_).congr_of_eventuallyEq
        (Eventually.of_forall fun x ↦ hvμ_eq μ hμ x)
      dsimp [α, s]; ring
    have hg_eq : gradient (quadRegValueFun Y quadErratumGμ μ) μ = -α * β := by
      have hfd : HasGradientAt (quadRegValueFun Y quadErratumGμ μ) (-α * β) μ := by
        rw [hasGradientAt_iff_hasFDerivAt]
        refine hd.hasFDerivAt.congr_fderiv ?_
        ext; simp [InnerProductSpace.toDual_apply_apply, mul_comm]
      exact hfd.gradient
    rw [hg_eq]
    have hhyp_mu : hypotSmooth μ μ = Real.sqrt 2 * μ := by
      dsimp [hypotSmooth]
      rw [show μ ^ 2 + μ ^ 2 = 2 * μ ^ 2 by ring, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq hμ.le]
    have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 zero_lt_two
    have hsqrt2_lt2 : Real.sqrt 2 < 2 :=
      (Real.sqrt_lt' zero_lt_two).2 (by norm_num)
    have hβ_eq : β = 1 / Real.sqrt 2 := by
      dsimp [β]; rw [hhyp_mu]; field_simp [hμ.ne', hsqrt2_pos.ne']
    have hs_pos : 0 < s := by dsimp [s]; rw [hhyp_mu]; nlinarith
    have hα_gt : 1 / 2 < α := by
      dsimp [α]; have : 0 < s / hypotSmooth μ s := div_pos hs_pos (hypotSmooth_pos hμ s)
      linarith
    have hα_le1 : α ≤ 1 := by
      dsimp [α]
      have : s / hypotSmooth μ s ≤ 1 :=
        (div_le_one (hypotSmooth_pos hμ s)).2 ((le_abs_self s).trans (abs_le_hypotSmooth μ s))
      linarith
    have hβ_le1 : β ≤ 1 := by
      rw [hβ_eq, div_le_one hsqrt2_pos]
      exact (Real.le_sqrt zero_le_one zero_lt_two.le).2 (by norm_num)
    rw [hβ_eq]
    refine ⟨?_, ?_⟩
    · have : α * (1 / Real.sqrt 2) ≤ 1 * 1 :=
        mul_le_mul hα_le1 (by rwa [← hβ_eq]) (by positivity) zero_le_one
      linarith
    · have : 1 / 2 * (1 / Real.sqrt 2) < α * (1 / Real.sqrt 2) :=
        mul_lt_mul_of_pos_right hα_gt (by positivity)
      have heq : 1 / 2 * (1 / Real.sqrt 2) = 1 / (2 * Real.sqrt 2) := by ring
      linarith
  let μs : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hmem : ∀ k, gradient (quadRegValueFun Y quadErratumGμ (μs k)) (μs k) ∈
      Icc (-1 : ℝ) (-(1 / (2 * Real.sqrt 2))) :=
    fun k ↦ hvμ_grad (μs k) (by dsimp [μs]; positivity)
  obtain ⟨ξ, hξ_Icc, ns, hns, hξ_lim⟩ := isCompact_Icc.tendsto_subseq hmem
  have hξ_out : ξ ∈ gradOuterLimit (quadRegValueFun Y quadErratumGμ) 0 :=
    mem_gradOuterLimit_iff.2 ⟨μs ∘ ns, μs ∘ ns,
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hns.tendsto_atTop,
      fun k ↦ by dsimp [μs]; positivity,
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hns.tendsto_atTop, hξ_lim⟩
  have hξ0 : ξ = 0 := by
    have hzero : (fun _ : ℝ ↦ (0 : ℝ)) = innerSL ℝ (0 : ℝ) := by ext; simp
    have hstrict : HasStrictFDerivAt (fun _ : ℝ ↦ (0 : ℝ)) (innerSL ℝ (0 : ℝ)) 0 := by
      rw [hzero]; exact (innerSL ℝ (0 : ℝ)).hasStrictFDerivAt
    have hcl0 : VariationalAnalysis.clarkeGradSubdiff (fun _ : ℝ ↦ (0 : ℝ)) 0 = {0} :=
      hstrict.clarkeGradSubdiff_eq_singleton
    have hξ_cl' := hgc_v.2 hξ_out
    rw [hv_eq_zero, hcl0, mem_singleton_iff] at hξ_cl'
    exact hξ_cl'
  have hneg : ξ < 0 := lt_of_le_of_lt hξ_Icc.2 (neg_neg_of_pos (by positivity))
  linarith

end FormalizationNoteQuadRegOY

end Papers.arxiv_2401_17852
