module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaming Liang, "Primal-dual proximal bundle
   and conditional gradient methods for convex problems", arXiv:2412.00585,
   https://arxiv.org/abs/2412.00585, DOI: https://doi.org/10.1007/s10107-025-02307-z. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.VariationalAnalysis.ProximalCalculus
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Papers.arxiv_2412_00585.Basic

/-!
# Moreau–Yosida Conjugate Formula and Smoothness of `(h^\lambda)^*`

Establishes the exact Moreau–Yosida formula, Fréchet gradient
`\nabla (h^\lambda)^*(y) = \mathrm{prox}_{\lambda h}(x_0 + \lambda y)`, `\lambda`-smoothness
of `z ↦ (h^\lambda)^*(-z)`, and proximal optimality characterizations needed for the duality
between PDCP and conditional gradient in Section 3 of `arXiv:2412.00585`.

## Main declarations

* `Papers.arxiv_2412_00585.fenchelConjugate_proxRegularizer_eq`: Moreau–Yosida evaluation of
  `(h^\lambda)^*(y)`.
* `Papers.arxiv_2412_00585.hasGradientAt_toReal_fenchelConjugate_proxRegularizer`,
  `Papers.arxiv_2412_00585.hasGradientAt_toReal_fenchelConjugate_proxRegularizer_neg`:
  Fréchet gradient formulas for `(h^\lambda)^*` and `(h^\lambda)^*(-\cdot)`.
* `Papers.arxiv_2412_00585.hasLipschitzGrad_toReal_fenchelConjugate_proxRegularizer_neg`:
  `\lambda`-Lipschitz smoothness of `z ↦ ((h^\lambda)^*(-z)).toReal`.
* `Papers.arxiv_2412_00585.eq_proximalOp_iff_mem_subdifferential_proxRegularizer`,
  `Papers.arxiv_2412_00585.eq_proximalOp_iff_isMinOn_inner_add_proxRegularizer`,
  `Papers.arxiv_2412_00585.toReal_fenchelConjugate_proxRegularizer_neg_add`: optimality and
  Fenchel–Young identities at `x = \nabla (h^\lambda)^*(-z)`.

## Source correspondence

Read against `main.tex` (`arXiv:2412.00585`), Section 3.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2412_00585

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma toDual_eq_innerSL (v : H) : InnerProductSpace.toDual ℝ H v = innerSL ℝ v := by
  ext w
  simp [InnerProductSpace.toDual_apply_apply]

/-- Exact Moreau–Yosida identity for the Fenchel conjugate `(h^\lambda)^*`:
`(h^\lambda)^*(y) = \langle x_0, y \rangle + \frac{\lambda}{2} \|y\|^2 -
e_\lambda h(x_0 + \lambda y)`. -/
theorem fenchelConjugate_proxRegularizer_eq {h : H → EReal} (hh : IsClosedConvex h)
    {lam : ℝ} (hlam : 0 < lam) (x₀ y : H) :
    TauCeti.fenchelConjugate (innerₗ H) (proxRegularizer h lam x₀) y =
      ((⟪x₀, y⟫ + lam / 2 * ‖y‖ ^ 2 -
        (TauCeti.moreauYosida h lam.toNNReal (x₀ + lam • y)).toReal : ℝ) : EReal) := by
  set τ : ℝ≥0 := lam.toNNReal
  have hτ_val : (τ : ℝ) = lam := Real.coe_toNNReal lam (le_of_lt hlam)
  have hτ_pos : 0 < τ := Real.toNNReal_pos.mpr hlam
  have hmy_bot : TauCeti.moreauYosida h τ (x₀ + lam • y) ≠ ⊥ :=
    VariationalAnalysis.moreauYosida_ne_bot hh.proper hh.convex_epigraph hh.lowerSemicontinuous
      hτ_pos (x₀ + lam • y)
  have hmy_top : TauCeti.moreauYosida h τ (x₀ + lam • y) ≠ ⊤ :=
    VariationalAnalysis.moreauYosida_ne_top hh.proper hτ_pos (x₀ + lam • y)
  have hquad_id : ∀ u : H,
      ⟪u, y⟫ - ‖u - x₀‖ ^ 2 / (2 * lam) =
        ⟪x₀, y⟫ + lam / 2 * ‖y‖ ^ 2 - ‖u - (x₀ + lam • y)‖ ^ 2 / (2 * lam) := by
    intro u
    have hdiff : u - (x₀ + lam • y) = (u - x₀) - lam • y := by abel
    have hexp : ‖u - (x₀ + lam • y)‖ ^ 2 =
        ‖u - x₀‖ ^ 2 - 2 * lam * ⟪u - x₀, y⟫ + lam ^ 2 * ‖y‖ ^ 2 := by
      rw [hdiff, norm_sub_sq_real, inner_smul_right, norm_smul,
        Real.norm_of_nonneg (le_of_lt hlam)]
      ring
    rw [hexp, inner_sub_left]
    field_simp [ne_of_gt hlam]
    ring
  have hmy_eq : TauCeti.moreauYosida h τ (x₀ + lam • y) =
      ⨅ u : H, (h u + ((‖u - (x₀ + lam • y)‖ ^ 2 / (2 * lam) : ℝ) : EReal)) := by
    rw [TauCeti.moreauYosida_eq_iInf]
    congr 1; ext u
    have h1 : edist (x₀ + lam • y) u ^ 2 / (2 * (τ : ℝ≥0∞)) =
        ENNReal.ofReal (‖u - (x₀ + lam • y)‖ ^ 2 / (2 * lam)) := by
      rw [edist_dist, dist_comm, dist_eq_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
        ENNReal.ofReal_div_of_pos (by positivity)]
      congr 1
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ← hτ_val,
        ENNReal.ofReal_coe_nnreal]
    rw [h1, EReal.coe_ennreal_ofReal, max_eq_left (by positivity)]
  set c : ℝ := ⟪x₀, y⟫ + lam / 2 * ‖y‖ ^ 2
  have hterm : ∀ u : H,
      ((innerₗ H u y : ℝ) : EReal) - proxRegularizer h lam x₀ u =
        (c : EReal) - (h u + ((‖u - (x₀ + lam • y)‖ ^ 2 / (2 * lam) : ℝ) : EReal)) := by
    intro u
    rw [proxRegularizer_def]
    rcases eq_or_ne (h u) ⊤ with htop | htop
    · rw [htop, EReal.top_add_coe, EReal.top_add_coe]; simp [sub_eq_add_neg]
    · have hbot := hh.ne_bot u
      rw [← EReal.coe_toReal htop hbot, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_sub,
        ← EReal.coe_sub, EReal.coe_eq_coe_iff]
      have := hquad_id u
      simp only [innerₗ_apply_apply]
      linarith
  rw [TauCeti.fenchelConjugate_apply]
  simp_rw [hterm]
  apply le_antisymm
  · apply iSup_le
    intro u
    have hle : TauCeti.moreauYosida h τ (x₀ + lam • y) ≤
        h u + ((‖u - (x₀ + lam • y)‖ ^ 2 / (2 * lam) : ℝ) : EReal) := by
      rw [hmy_eq]; exact iInf_le _ u
    rw [EReal.coe_sub, EReal.coe_toReal hmy_top hmy_bot]
    exact EReal.sub_le_sub (le_refl _) hle
  · have hval := VariationalAnalysis.toReal_moreauYosida_eq hh.proper hh.convex_epigraph
      hh.lowerSemicontinuous hτ_pos (x₀ + lam • y)
    have hptop := VariationalAnalysis.apply_proximalOp_ne_top hh.proper hh.convex_epigraph
      hh.lowerSemicontinuous hτ_pos (x₀ + lam • y)
    set p := VariationalAnalysis.proximalOp h τ (x₀ + lam • y)
    have heq_p : (c : EReal) - (h p + ((‖p - (x₀ + lam • y)‖ ^ 2 / (2 * lam) : ℝ) : EReal)) =
        ((c - (TauCeti.moreauYosida h τ (x₀ + lam • y)).toReal : ℝ) : EReal) := by
      rw [← EReal.coe_toReal hptop (hh.ne_bot p), ← EReal.coe_add, ← EReal.coe_sub,
        EReal.coe_eq_coe_iff, hval, hτ_val, norm_sub_rev p (x₀ + lam • y)]
    rw [← heq_p]
    exact le_iSup
      (fun u ↦ (c : EReal) - (h u + ((‖u - (x₀ + lam • y)‖ ^ 2 / (2 * lam) : ℝ) : EReal))) p

theorem fenchelConjugate_proxRegularizer_ne_bot {h : H → EReal} (hh : IsClosedConvex h)
    {lam : ℝ} (hlam : 0 < lam) (x₀ y : H) :
    TauCeti.fenchelConjugate (innerₗ H) (proxRegularizer h lam x₀) y ≠ ⊥ := by
  rw [fenchelConjugate_proxRegularizer_eq hh hlam x₀ y]
  exact EReal.coe_ne_bot _

theorem fenchelConjugate_proxRegularizer_ne_top {h : H → EReal} (hh : IsClosedConvex h)
    {lam : ℝ} (hlam : 0 < lam) (x₀ y : H) :
    TauCeti.fenchelConjugate (innerₗ H) (proxRegularizer h lam x₀) y ≠ ⊤ := by
  rw [fenchelConjugate_proxRegularizer_eq hh hlam x₀ y]
  exact EReal.coe_ne_top _

theorem toReal_fenchelConjugate_proxRegularizer {h : H → EReal} (hh : IsClosedConvex h)
    {lam : ℝ} (hlam : 0 < lam) (x₀ y : H) :
    (TauCeti.fenchelConjugate (innerₗ H) (proxRegularizer h lam x₀) y).toReal =
      ⟪x₀, y⟫ + lam / 2 * ‖y‖ ^ 2 -
        (TauCeti.moreauYosida h lam.toNNReal (x₀ + lam • y)).toReal := by
  rw [fenchelConjugate_proxRegularizer_eq hh hlam x₀ y, EReal.toReal_coe]

/-- Fréchet gradient of `y ↦ ((h^\lambda)^*(y)).toReal` is
`y ↦ \mathrm{prox}_{\lambda h}(x_0 + \lambda y)`. -/
theorem hasGradientAt_toReal_fenchelConjugate_proxRegularizer {h : H → EReal}
    (hh : IsClosedConvex h) {lam : ℝ} (hlam : 0 < lam) (x₀ y : H) :
    HasGradientAt
      (fun z ↦ (TauCeti.fenchelConjugate (innerₗ H) (proxRegularizer h lam x₀) z).toReal)
      (VariationalAnalysis.proximalOp h lam.toNNReal (x₀ + lam • y)) y := by
  have hfun : (fun z ↦ (TauCeti.fenchelConjugate (innerₗ H) (proxRegularizer h lam x₀) z).toReal) =
      fun z ↦ ⟪x₀, z⟫ + lam / 2 * ‖z‖ ^ 2 -
        (TauCeti.moreauYosida h lam.toNNReal (x₀ + lam • z)).toReal := by
    ext z; exact toReal_fenchelConjugate_proxRegularizer hh hlam x₀ z
  rw [hfun]
  have hτ_val : (lam.toNNReal : ℝ) = lam := Real.coe_toNNReal lam (le_of_lt hlam)
  have hτ_pos : 0 < lam.toNNReal := Real.toNNReal_pos.mpr hlam
  have hd1 : HasFDerivAt (fun z : H ↦ ⟪x₀, z⟫) (innerSL ℝ x₀) y :=
    (innerSL ℝ x₀).hasFDerivAt
  have hd2 : HasFDerivAt (fun z : H ↦ lam / 2 * ‖z‖ ^ 2) (innerSL ℝ (lam • y)) y := by
    have hmul := ((TauCeti.hasLipschitzGrad_half_norm_sq (E := H)).hasFDerivAt y).const_mul lam
    have hfn : (fun z : H ↦ lam * (‖z‖ ^ 2 / 2)) = fun z ↦ lam / 2 * ‖z‖ ^ 2 := by ext z; ring
    have hdrv : lam • innerSL ℝ (id y) = innerSL ℝ (lam • y) := by ext v; simp
    rwa [hfn, hdrv] at hmul
  have hd_my : HasFDerivAt (fun w : H ↦ (TauCeti.moreauYosida h lam.toNNReal w).toReal)
      (innerSL ℝ ((lam.toNNReal : ℝ)⁻¹ •
        ((x₀ + lam • y) - VariationalAnalysis.proximalOp h lam.toNNReal (x₀ + lam • y))))
      (x₀ + lam • y) := by
    have hg := VariationalAnalysis.hasGradientAt_toReal_moreauYosida hh.proper hh.convex_epigraph
      hh.lowerSemicontinuous hτ_pos (x₀ + lam • y)
    rwa [hasGradientAt_iff_hasFDerivAt, toDual_eq_innerSL] at hg
  have hd_aff : HasFDerivAt (fun z : H ↦ x₀ + lam • z)
      (lam • ContinuousLinearMap.id ℝ H) y := by
    have h : HasFDerivAt (fun z : H ↦ x₀ + lam • z) (0 + lam • ContinuousLinearMap.id ℝ H) y :=
      (hasFDerivAt_const x₀ y).add ((hasFDerivAt_id (𝕜 := ℝ) y).const_smul lam)
    rwa [zero_add] at h
  have hd3 := hd_my.comp y hd_aff
  have hd_tot := (hd1.add hd2).sub hd3
  have hfderiv :
      (innerSL ℝ x₀ + innerSL ℝ (lam • y) -
        (innerSL ℝ ((lam.toNNReal : ℝ)⁻¹ •
          ((x₀ + lam • y) - VariationalAnalysis.proximalOp h lam.toNNReal (x₀ + lam • y)))).comp
          (lam • ContinuousLinearMap.id ℝ H)) =
        innerSL ℝ (VariationalAnalysis.proximalOp h lam.toNNReal (x₀ + lam • y)) := by
    ext v
    simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply, innerSL_apply_apply, inner_smul_left,
      inner_smul_right, inner_sub_left, inner_add_left, conj_trivial, hτ_val]
    field_simp [ne_of_gt hlam]
    ring
  rw [hasGradientAt_iff_hasFDerivAt, toDual_eq_innerSL, ← hfderiv]
  exact hd_tot

/-- Fréchet gradient of `z ↦ ((h^\lambda)^*(-z)).toReal` is
`z ↦ -\mathrm{prox}_{\lambda h}(x_0 - \lambda z)`. -/
theorem hasGradientAt_toReal_fenchelConjugate_proxRegularizer_neg {h : H → EReal}
    (hh : IsClosedConvex h) {lam : ℝ} (hlam : 0 < lam) (x₀ z : H) :
    HasGradientAt
      (fun w ↦ (TauCeti.fenchelConjugate (innerₗ H) (proxRegularizer h lam x₀) (-w)).toReal)
      (-(VariationalAnalysis.proximalOp h lam.toNNReal (x₀ - lam • z))) z := by
  have hg := hasGradientAt_toReal_fenchelConjugate_proxRegularizer hh hlam x₀ (-z)
  rw [hasGradientAt_iff_hasFDerivAt, toDual_eq_innerSL] at hg ⊢
  have hcomp := hg.comp z (hasFDerivAt_id (𝕜 := ℝ) z).neg
  have hfderiv :
      (innerSL ℝ (VariationalAnalysis.proximalOp h lam.toNNReal (x₀ + lam • (-z)))).comp
          (-(ContinuousLinearMap.id ℝ H)) =
        innerSL ℝ (-(VariationalAnalysis.proximalOp h lam.toNNReal (x₀ - lam • z))) := by
    ext v
    simp [smul_neg, sub_eq_add_neg]
  rw [← hfderiv]
  exact hcomp

/-- `\lambda`-Lipschitz smoothness of `z ↦ ((h^\lambda)^*(-z)).toReal` with gradient
`-\mathrm{prox}_{\lambda h}(x_0 - \lambda z)`. -/
theorem hasLipschitzGrad_toReal_fenchelConjugate_proxRegularizer_neg {h : H → EReal}
    (hh : IsClosedConvex h) {lam : ℝ} (hlam : 0 < lam) (x₀ : H) :
    TauCeti.HasLipschitzGrad lam
      (fun w ↦ (TauCeti.fenchelConjugate (innerₗ H) (proxRegularizer h lam x₀) (-w)).toReal)
      (fun w ↦ -(VariationalAnalysis.proximalOp h lam.toNNReal (x₀ - lam • w))) := by
  refine ⟨le_of_lt hlam, fun z ↦ ?_, fun z₁ z₂ ↦ ?_⟩
  · have hg := hasGradientAt_toReal_fenchelConjugate_proxRegularizer_neg hh hlam x₀ z
    rwa [hasGradientAt_iff_hasFDerivAt, toDual_eq_innerSL] at hg
  · have hτ_pos : 0 < lam.toNNReal := Real.toNNReal_pos.mpr hlam
    have hlip := VariationalAnalysis.lipschitzWith_one_proximalOp hh.proper hh.convex_epigraph
      hh.lowerSemicontinuous hτ_pos
    have hd := hlip.norm_sub_le (x₀ - lam • z₁) (x₀ - lam • z₂)
    have hneg : -(VariationalAnalysis.proximalOp h lam.toNNReal (x₀ - lam • z₁)) -
        -(VariationalAnalysis.proximalOp h lam.toNNReal (x₀ - lam • z₂)) =
        -(VariationalAnalysis.proximalOp h lam.toNNReal (x₀ - lam • z₁) -
          VariationalAnalysis.proximalOp h lam.toNNReal (x₀ - lam • z₂)) := by abel
    rw [hneg, norm_neg]
    have hsub : (x₀ - lam • z₁) - (x₀ - lam • z₂) = -(lam • (z₁ - z₂)) := by
      rw [smul_sub]; abel
    calc ‖VariationalAnalysis.proximalOp h lam.toNNReal (x₀ - lam • z₁) -
            VariationalAnalysis.proximalOp h lam.toNNReal (x₀ - lam • z₂)‖
        ≤ 1 * ‖(x₀ - lam • z₁) - (x₀ - lam • z₂)‖ := by simpa using hd
      _ = lam * ‖z₁ - z₂‖ := by
          rw [one_mul, hsub, norm_neg, norm_smul, Real.norm_of_nonneg (le_of_lt hlam)]

/-- Equivalence between `x = \mathrm{prox}_{\lambda h}(x_0 - \lambda z)` and
`-z ∈ \partial h^\lambda(x)`. -/
theorem eq_proximalOp_iff_mem_subdifferential_proxRegularizer {h : H → EReal}
    (hh : IsClosedConvex h) {lam : ℝ} (hlam : 0 < lam) (x₀ z x : H) :
    x = VariationalAnalysis.proximalOp h lam.toNNReal (x₀ - lam • z) ↔
      -z ∈ TauCeti.subdifferential (innerₗ H) (proxRegularizer h lam x₀) x := by
  have hτ_val : (lam.toNNReal : ℝ) = lam := Real.coe_toNNReal lam (le_of_lt hlam)
  have hτ_pos : 0 < lam.toNNReal := Real.toNNReal_pos.mpr hlam
  rw [VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential hh.proper hh.convex_epigraph
      hh.lowerSemicontinuous hτ_pos,
    mem_subdifferential_proxRegularizer_iff hh hlam x₀ x (-z), hτ_val]
  have heq : lam⁻¹ • (x₀ - lam • z - x) = -z + lam⁻¹ • (x₀ - x) := by
    have : x₀ - lam • z - x = -(lam • z) + (x₀ - x) := by abel
    rw [this, smul_add, smul_neg, inv_smul_smul₀ (ne_of_gt hlam)]
  rw [heq]

/-- Global minimizer characterization of `x = \mathrm{prox}_{\lambda h}(x_0 - \lambda z)`. -/
theorem eq_proximalOp_iff_isMinOn_inner_add_proxRegularizer {h : H → EReal}
    (hh : IsClosedConvex h) {lam : ℝ} (hlam : 0 < lam) (x₀ z x : H) :
    x = VariationalAnalysis.proximalOp h lam.toNNReal (x₀ - lam • z) ↔
      h x ≠ ⊤ ∧ ∀ u : H,
        ((⟪z, x⟫ : ℝ) : EReal) + proxRegularizer h lam x₀ x ≤
          ((⟪z, u⟫ : ℝ) : EReal) + proxRegularizer h lam x₀ u := by
  rw [eq_proximalOp_iff_mem_subdifferential_proxRegularizer hh hlam x₀ z x,
    TauCeti.mem_subdifferential_iff]
  constructor
  · rintro ⟨_, hx_top, hle⟩
    refine ⟨(proxRegularizer_ne_top_iff (hh.ne_bot x) lam x₀).mp hx_top, fun u ↦ ?_⟩
    have hu := hle u
    simp only [innerₗ_apply_apply, inner_neg_right, inner_sub_left] at hu
    rcases eq_or_ne (h u) ⊤ with hut | hut
    · rw [proxRegularizer_def h lam x₀ u, hut, EReal.top_add_coe, EReal.coe_add_top]
      exact le_top
    · have hx_bot := proxRegularizer_ne_bot (hh.ne_bot x) lam x₀
      have hu_bot := proxRegularizer_ne_bot (hh.ne_bot u) lam x₀
      have hu_top := (proxRegularizer_ne_top_iff (hh.ne_bot u) lam x₀).mpr hut
      rw [← EReal.coe_toReal hx_top hx_bot, ← EReal.coe_toReal hu_top hu_bot,
        ← EReal.coe_add, EReal.coe_le_coe_iff] at hu
      rw [← EReal.coe_toReal hx_top hx_bot, ← EReal.coe_toReal hu_top hu_bot,
        ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff,
        real_inner_comm x z, real_inner_comm u z]
      linarith
  · rintro ⟨hx, hmin⟩
    have hx_bot := proxRegularizer_ne_bot (hh.ne_bot x) lam x₀
    have hx_top := (proxRegularizer_ne_top_iff (hh.ne_bot x) lam x₀).mpr hx
    refine ⟨hx_bot, hx_top, fun u ↦ ?_⟩
    have hu := hmin u
    simp only [innerₗ_apply_apply, inner_neg_right, inner_sub_left]
    rcases eq_or_ne (h u) ⊤ with hut | hut
    · rw [proxRegularizer_def h lam x₀ u, hut, EReal.top_add_coe]; exact le_top
    · have hu_bot := proxRegularizer_ne_bot (hh.ne_bot u) lam x₀
      have hu_top := (proxRegularizer_ne_top_iff (hh.ne_bot u) lam x₀).mpr hut
      rw [← EReal.coe_toReal hx_top hx_bot, ← EReal.coe_toReal hu_top hu_bot,
        ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff,
        real_inner_comm x z, real_inner_comm u z] at hu
      rw [← EReal.coe_toReal hx_top hx_bot, ← EReal.coe_toReal hu_top hu_bot,
        ← EReal.coe_add, EReal.coe_le_coe_iff]
      linarith

/-- Fenchel–Young equality at the proximal point
`x = \mathrm{prox}_{\lambda h}(x_0 - \lambda z)`. -/
theorem toReal_fenchelConjugate_proxRegularizer_neg_add {h : H → EReal}
    (hh : IsClosedConvex h) {lam : ℝ} (hlam : 0 < lam) (x₀ z : H) :
    let x := VariationalAnalysis.proximalOp h lam.toNNReal (x₀ - lam • z)
    (proxRegularizer h lam x₀ x).toReal +
        (TauCeti.fenchelConjugate (innerₗ H) (proxRegularizer h lam x₀) (-z)).toReal =
      -⟪x, z⟫ := by
  intro x
  have hsub : -z ∈ TauCeti.subdifferential (innerₗ H) (proxRegularizer h lam x₀) x :=
    (eq_proximalOp_iff_mem_subdifferential_proxRegularizer hh hlam x₀ z x).mp rfl
  have hfy := TauCeti.toReal_add_toReal_fenchelConjugate_eq_of_mem_subdifferential (innerₗ H) hsub
  simpa only [innerₗ_apply_apply, inner_neg_right] using hfy

end Papers.arxiv_2412_00585
