module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chao Wang, Alexandre H Thiery, "Normalizing
   flow regularization for photoacoustic tomography", arXiv:2409.16564,
   https://arxiv.org/abs/2409.16564, DOI: https://doi.org/10.1088/1361-6420/ad7d30. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_16564.SelectionAndMetricDefs
public import Papers.arxiv_2409_16564.WellPosedness
import TauCeti.Topology.Algebra.Module.Determinant

/-!
# Counterexamples for Admissibility and Accumulation Statement Discrepancies

Self-contained counterexamples on genuine `NormalizingFlow` regularizers illustrating statement
discrepancies regarding regularizer-consistent admissibility and accumulation points in Section 3.3
of Chao Wang and Alexandre H. Thiery's *Normalizing flow regularization for photoacoustic
tomography* (`arXiv:2409.16564`, compiled source `glow_3rd_clean.tex`), proved under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2409_16564.counterexample_the_2_vacuous_y_zero`: vacuity of `‖η‖ < ‖F xStar‖`
  when `F xStar = 0` for `NormalizingFlow.scaleShift (c := 1 / 2)`, where `IsAdmissibleStrategy`
  fails under continuous, coercive, strictly positive `N.regularizer`
  (`Real.log 2 ≤ N.regularizer x`).
* `Papers.arxiv_2409_16564.nonuniqueAdmFlow`,
  `Papers.arxiv_2409_16564.counterexample_the_2_nonunique_admissibility`: non-uniqueness of
  regularized MAP minimizers for `nonuniqueAdmFlow : NormalizingFlow 2` under `projFstCLM`, where
  `R (x₁ η) = R xStar` while a second minimizer `x₂ η` stays `> 19 / 10` from `xStar` in
  `(ker projFstCLM)ᗮ`.
* `Papers.arxiv_2409_16564.nonCoerciveAccumFlow`,
  `Papers.arxiv_2409_16564.nonCoerciveAccumFlow_regularizer`,
  `Papers.arxiv_2409_16564.counterexample_the_2_no_accum_without_coercivity`: absence of
  convergent subsequences of minimizers with `R (xSeq k) = R xStar` for the non-coercive `C¹` flow
  `nonCoerciveAccumFlow : NormalizingFlow 2` (`Real.log 2 ≤ R x`).

## Source correspondence

* `sec:3.3`, `def:admissible`, `eq:admissible`, `the:2` (lines 540–567 of `glow_3rd_clean.tex`,
  `arXiv:2409.16564`).

## Formalization notes

Each theorem formalizes a compiled-source statement discrepancy for `the:2` documented in
`Papers/arxiv_2409_16564/README.md` (`## Formalization Notes`) on genuine `NormalizingFlow`
carriers: `F xStar = 0` makes `‖η‖ < ‖F xStar‖` vacuous, non-unique global minimizers of
`tikhonovMapObj` need not all approach `xStar`, and coercivity of `R` is needed to guarantee
accumulation points.
-/

public section

namespace Papers.arxiv_2409_16564

open Filter InnerProductSpace Metric Set
open scoped ContDiff InnerProductSpace Real Topology

/-! ### Private Helpers -/

private lemma norm_fin1 (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  rw [← sq_eq_sq₀ (norm_nonneg x) (abs_nonneg (x 0)),
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one, sq_abs]

private lemma isCoercive_of_quad_norm_bound {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {R : E → ℝ} {c a b : ℝ} (ha : 0 < a) (hbound : ∀ x : E, c ≤ ‖x‖ → a * (‖x‖ - b) ^ 2 ≤ R x) :
    IsCoercive R := by
  rw [isCoercive_iff]
  have hquad : Tendsto (fun r : ℝ ↦ a * (r - b) ^ 2) atTop atTop :=
    ((tendsto_pow_atTop two_ne_zero).comp
      (tendsto_id.atTop_add tendsto_const_nhds)).const_mul_atTop ha
  refine tendsto_atTop_mono' _ ?_ (hquad.comp tendsto_norm_cocompact_atTop)
  filter_upwards [tendsto_norm_cocompact_atTop.eventually (eventually_ge_atTop c)] with x hx
  exact hbound x hx

private lemma not_exists_subseq_tendsto_of_coord_nat {d : ℕ} (i : Fin d)
    {xSeq : ℕ → EuclideanSpace ℝ (Fin d)} (hcoord : ∀ k : ℕ, xSeq k i = (k : ℝ)) :
    ¬ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ xLim : EuclideanSpace ℝ (Fin d), Tendsto (xSeq ∘ φ) atTop (𝓝 xLim) := by
  rintro ⟨φ, hφ, xLim, hx⟩
  have ht : Tendsto (fun n ↦ (xSeq (φ n)) i) atTop (𝓝 (xLim i)) :=
    (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).continuousAt.tendsto.comp hx
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_order.1 ht).2 (xLim i + 1) (by linarith))
  obtain ⟨M, hM⟩ := exists_nat_gt (xLim i + 1)
  have h1 : (xSeq (φ (max N M))) i < xLim i + 1 := hN (max N M) (le_max_left N M)
  have h2 : ((max N M : ℕ) : ℝ) ≤ (φ (max N M) : ℝ) := Nat.cast_le.mpr (hφ.id_le (max N M))
  have h3 : (M : ℝ) ≤ ((max N M : ℕ) : ℝ) := Nat.cast_le.mpr (le_max_right N M)
  rw [hcoord] at h1; linarith

private lemma noiseAssumptions_id {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {R : E → ℝ} {xStar η : E} {m : ℝ} (hm : 0 < m) (hR_lb : ∀ x : E, m ≤ R x)
    (hR_le : R xStar ≤ R (xStar + η)) :
    NoiseAssumptions (ContinuousLinearMap.id ℝ E) R xStar η := by
  rw [noiseAssumptions_def]
  refine ⟨fun hη hmem ↦ ?_, ⟨m, hm, hR_lb⟩, fun xEta hxEta ↦ ?_⟩
  · rw [ContinuousLinearMap.coe_id, LinearMap.range_id] at hmem
    simp only [Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at hmem; exact hη hmem
  · have hle : ‖xEta - (xStar + η)‖ ^ 2 ≤ ‖(xStar + η) - (xStar + η)‖ ^ 2 :=
      hxEta (mem_univ (xStar + η))
    rw [sub_self, norm_zero, zero_pow two_ne_zero] at hle
    rwa [sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))))]

private lemma contDiff_one_if_le {f g : ℝ → ℝ} (c : ℝ) (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hval : f c = g c) (hder : deriv f c = deriv g c) :
    ContDiff ℝ 1 (fun t ↦ if t ≤ c then f t else g t) ∧
      ∀ t, deriv (fun s ↦ if s ≤ c then f s else g s) t =
        if t ≤ c then deriv f t else deriv g t := by
  let h : ℝ → ℝ := fun t ↦ if t ≤ c then f t else g t
  have hhas : ∀ t : ℝ, HasDerivAt h (if t ≤ c then deriv f t else deriv g t) t := fun t ↦ by
    rcases lt_trichotomy t c with hlt | rfl | hgt
    · rw [ite_eq_left hlt.le]
      exact ((hf.differentiable one_ne_zero t).hasDerivAt).congr_of_eventuallyEq
        (Filter.mem_of_superset (Iio_mem_nhds hlt) fun s hs ↦ ite_eq_left (le_of_lt hs))
    · rw [ite_eq_left le_rfl, ← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := t)]
      have hL : HasDerivWithinAt h (deriv f t) (Set.Iic t) t :=
        ((hf.differentiable one_ne_zero t).hasDerivAt.hasDerivWithinAt).congr
          (fun s hs ↦ ite_eq_left hs) (ite_eq_left le_rfl)
      have hR : HasDerivWithinAt h (deriv f t) (Set.Ici t) t := by
        rw [hder]
        exact ((hg.differentiable one_ne_zero t).hasDerivAt.hasDerivWithinAt).congr
          (fun s hs ↦ (eq_or_lt_of_le hs).elim (fun hsc ↦ by simp [h, ← hsc, hval])
            (fun hlt' ↦ ite_eq_right (not_le.mpr hlt'))) (by simp [h, hval])
      exact hL.union hR
    · rw [ite_eq_right (not_le.mpr hgt)]
      exact ((hg.differentiable one_ne_zero t).hasDerivAt).congr_of_eventuallyEq
        (Filter.mem_of_superset (Ioi_mem_nhds hgt) fun s hs ↦ ite_eq_right (not_le.mpr hs))
  have hderiv_eq : ∀ t, deriv h t = if t ≤ c then deriv f t else deriv g t := fun t ↦ (hhas t).deriv
  have hcont_deriv : Continuous (deriv h) := by
    rw [funext hderiv_eq]
    exact continuous_if_le continuous_id continuous_const
      (contDiff_one_iff_deriv.mp hf).2.continuousOn (contDiff_one_iff_deriv.mp hg).2.continuousOn
      fun t ht ↦ ht ▸ hder
  exact ⟨contDiff_one_iff_deriv.mpr ⟨fun t ↦ (hhas t).differentiableAt, hcont_deriv⟩, hderiv_eq⟩

private noncomputable def coordCLM (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).toContinuousLinearMap

private lemma contDiff_fin2_of_coords {n : ℕ∞ω} {g₀ g₁ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg₀ : ContDiff ℝ n g₀) (hg₁ : ContDiff ℝ n g₁) :
    ContDiff ℝ n (fun x : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 ![g₀ x, g₁ x]) := by
  refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.contDiff.comp
    (contDiff_pi.mpr fun i ↦ ?_)
  fin_cases i
  · simpa using hg₀
  · simpa using hg₁

private lemma det_fderiv_fin2 {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {g₀ g₁ : EuclideanSpace ℝ (Fin 2) → ℝ} {L₀ L₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hf : ∀ y, f y = WithLp.toLp 2 ![g₀ y, g₁ y])
    (hg₀ : HasFDerivAt g₀ L₀ x) (hg₁ : HasFDerivAt g₁ L₁ x) :
    (fderiv ℝ f x).det =
      L₀ (EuclideanSpace.single 0 1) * L₁ (EuclideanSpace.single 1 1) -
        L₀ (EuclideanSpace.single 1 1) * L₁ (EuclideanSpace.single 0 1) := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hfeq : f = fun y ↦ g₀ y • e₀ + g₁ y • e₁ := funext fun y ↦ by
    rw [hf y]
    ext i
    fin_cases i <;> simp [e₀, e₁, EuclideanSpace.single]
  have hfd : HasFDerivAt f (L₀.smulRight e₀ + L₁.smulRight e₁) x := by
    rw [hfeq]; exact (hg₀.smul_const e₀).add (hg₁.smul_const e₁)
  rw [hfd.fderiv, ContinuousLinearMap.det, ← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  have hb0 : b 0 = e₀ := by
    simp [b, e₀, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  have hb1 : b 1 = e₁ := by
    simp [b, e₁, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  have hrepr (v : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) : (b.repr v) i = v i := by
    simp [b, OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
  simp only [LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe, hrepr, hb0, hb1,
    add_apply, ContinuousLinearMap.smulRight_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  simp [e₀, e₁, EuclideanSpace.single]

/-! ### 1. Vacuous Threshold Counterexample (`NormalizingFlow.scaleShift`) -/

private lemma scaleShift_half_regularizer (x : EuclideanSpace ℝ (Fin 1)) :
    (NormalizingFlow.scaleShift (by norm_num : (1 / 2 : ℝ) ≠ 0)
        (WithLp.toLp 2 ![-(1 / 2 : ℝ)])).regularizer x =
      (1 / 8 : ℝ) * (x 0 - 1) ^ 2 + Real.log 2 := by
  let hc : (1 / 2 : ℝ) ≠ 0 := by norm_num
  let b : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-(1 / 2 : ℝ)]
  have hfun : (⇑(NormalizingFlow.scaleShift hc b).normMap : EuclideanSpace ℝ (Fin 1) → _) =
      fun y ↦ (1 / 2 : ℝ) • y + b := funext (NormalizingFlow.scaleShift_apply hc b)
  have hfd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) • y + b)
      ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) x :=
    ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))).hasFDerivAt.const_smul
      (1 / 2 : ℝ)).add_const b
  have hlog : (NormalizingFlow.scaleShift hc b).logDet x = -Real.log 2 := by
    rw [NormalizingFlow.logDet_def, hfun, hfd.fderiv, ContinuousLinearMap.det_smul,
      ContinuousLinearMap.det_id, finrank_euclideanSpace_fin, pow_one, mul_one,
      abs_of_pos (by norm_num), one_div, Real.log_inv]
  rw [NormalizingFlow.regularizer_def, NormalizingFlow.scaleShift_apply, hlog,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
  simp; ring

/-- When `F xStar = 0`, the bound `‖η‖ < ‖F xStar‖` is vacuous; for the affine normalizing flow
`N = NormalizingFlow.scaleShift (c := 1 / 2) ![-(1 / 2)]` with
`N.regularizer x = (1 / 8) * (x 0 - 1) ^ 2 + Real.log 2`, `F = id`, `xStar = 0`, and
`lamChoice _ = 4`, `IsAdmissibleStrategy` fails even though `N.regularizer` is continuous,
coercive, strictly positive (`Real.log 2 ≤ N.regularizer x`), and satisfies `NoiseAssumptions` at
`η = 0`. -/
theorem counterexample_the_2_vacuous_y_zero :
    let F := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))
    let N : NormalizingFlow 1 :=
      NormalizingFlow.scaleShift (by norm_num : (1 / 2 : ℝ) ≠ 0) (WithLp.toLp 2 ![-(1 / 2 : ℝ)])
    let R : EuclideanSpace ℝ (Fin 1) → ℝ := N.regularizer
    let xStar : EuclideanSpace ℝ (Fin 1) := 0
    let lamChoice : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 4
    Continuous R ∧ IsCoercive R ∧ 0 < Real.log 2 ∧ (∀ x, Real.log 2 ≤ R x) ∧
      F xStar = 0 ∧ IsDeepPriorSol F R (F xStar) xStar ∧ (∀ η, 0 < lamChoice η) ∧
      NoiseAssumptions F R xStar 0 ∧
      (∀ η : EuclideanSpace ℝ (Fin 1), ‖η‖ < ‖F xStar‖ →
        ∃ xLam, IsMinOn (tikhonovMapObj F R (lamChoice η) (F xStar + η)) Set.univ xLam ∧
          R xLam = R xStar) ∧
      ¬ IsAdmissibleStrategy F R xStar lamChoice := by
  intro F N R xStar lamChoice
  have hR_eq : ∀ x, R x = (1 / 8 : ℝ) * (x 0 - 1) ^ 2 + Real.log 2 := scaleShift_half_regularizer
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hcont : Continuous R := by
    rw [funext hR_eq]
    exact (continuous_const.mul (((PiLp.continuous_apply 2 _ 0).sub continuous_const).pow 2)).add
      continuous_const
  have hcoerc : IsCoercive R :=
    isCoercive_of_quad_norm_bound (c := 1) (a := 1 / 8) (b := 1) (by norm_num) fun x hx ↦ by
      have habs : ‖x‖ - 1 ≤ |x 0 - 1| := by
        rw [norm_fin1]; linarith [abs_sub_abs_le_abs_sub (x 0) 1, (abs_one : |(1 : ℝ)| = 1)]
      rw [hR_eq x, ← sq_abs (x 0 - 1)]
      linarith [pow_le_pow_left₀ (sub_nonneg.mpr hx) habs 2]
  have hlb : ∀ x, Real.log 2 ≤ R x := fun x ↦ by rw [hR_eq x]; linarith [sq_nonneg (x 0 - 1)]
  have hdeep : IsDeepPriorSol F R (F xStar) xStar := by
    rw [isDeepPriorSol_iff]; exact ⟨rfl, fun z hz ↦ by rw [show z = xStar from hz]⟩
  have hvac : ∀ η : EuclideanSpace ℝ (Fin 1), ‖η‖ < ‖F xStar‖ →
      ∃ xLam, IsMinOn (tikhonovMapObj F R (lamChoice η) (F xStar + η)) Set.univ xLam ∧
        R xLam = R xStar := fun η hη ↦ by
    rw [map_zero, norm_zero] at hη; exact absurd hη (not_lt.mpr (norm_nonneg η))
  have hnot_adm : ¬ IsAdmissibleStrategy F R xStar lamChoice := by
    rw [isAdmissibleStrategy_def]; intro hadm
    obtain ⟨δ, hδ, hstep⟩ := hadm (1 / 4) (by norm_num)
    let xMin : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1 / 2]
    have hmin : IsMinOn (tikhonovMapObj F R (lamChoice 0) (F xStar + 0)) Set.univ xMin :=
      fun z _ ↦ by
        change tikhonovMapObj F R 4 (F 0 + 0) xMin ≤ tikhonovMapObj F R 4 (F 0 + 0) z
        simp only [tikhonovMapObj_apply, F, ContinuousLinearMap.id_apply, map_zero, add_zero,
          zero_sub, norm_neg, norm_fin1, sq_abs, hR_eq]
        rw [show xMin 0 = 1 / 2 from rfl]; nlinarith [sq_nonneg (z 0 - 1 / 2)]
    have hlt := hstep 0 (by rw [norm_zero]; exact hδ) xMin hmin
    have hp : orthProjKerOrth F (xMin - xStar) = xMin := by
      simp [F, xStar, orthProjKerOrth_def, Submodule.starProjection_top]
    rw [hp, norm_fin1, show xMin 0 = 1 / 2 from rfl, abs_of_pos (by norm_num)] at hlt
    linarith
  exact ⟨hcont, hcoerc, hlog2, hlb, map_zero F, hdeep, fun _ ↦ by norm_num,
    noiseAssumptions_id hlog2 hlb (by rw [add_zero]), hvac, hnot_adm⟩

/-! ### 2. Non-Unique Minimizer Counterexample (`nonuniqueAdmFlow`) -/

private noncomputable def nonuniquePotential (t : ℝ) : ℝ :=
  if t ≤ 0 then 10 + 1000 * t ^ 2
  else if t ≤ 2 then 10
  else if t ≤ 11 / 4 then 10 + (t - 2) ^ 2 * (2968 / 3 - (31744 / 27) * (t - 2))
  else 8 + 1000 * (t - 3) ^ 2

private lemma contDiff_nonuniquePotential : ContDiff ℝ 1 nonuniquePotential := by
  let p3 : ℝ → ℝ := fun t ↦ 10 + (t - 2) ^ 2 * (2968 / 3 - (31744 / 27) * (t - 2))
  let p4 : ℝ → ℝ := fun t ↦ 8 + 1000 * (t - 3) ^ 2
  have hp3 : ContDiff ℝ 1 p3 := by dsimp [p3]; fun_prop
  have hp4 : ContDiff ℝ 1 p4 := by dsimp [p4]; fun_prop
  have hd3 (t : ℝ) : deriv p3 t = 2 * (t - 2) * (2968 / 3) - 3 * (t - 2) ^ 2 * (31744 / 27) := by
    have h : HasDerivAt (fun s : ℝ ↦ 10 + (2968 / 3) * (s - 2) ^ 2 - (31744 / 27) * (s - 2) ^ 3)
        (0 + (2968 / 3) * (2 * (t - 2) ^ (2 - 1) * 1) -
          (31744 / 27) * (3 * (t - 2) ^ (3 - 1) * 1)) t :=
      ((hasDerivAt_const t 10).add
        (((hasDerivAt_id t).sub_const 2).pow 2 |>.const_mul (2968 / 3))).sub
        (((hasDerivAt_id t).sub_const 2).pow 3 |>.const_mul (31744 / 27))
    have heq : p3 = fun s : ℝ ↦ 10 + (2968 / 3) * (s - 2) ^ 2 - (31744 / 27) * (s - 2) ^ 3 :=
      funext fun s ↦ by dsimp [p3]; ring
    rw [heq, h.deriv]; ring
  have hd4 (t : ℝ) : deriv p4 t = 2000 * (t - 3) := by
    have h : HasDerivAt p4 (0 + 1000 * (2 * (t - 3) ^ (2 - 1) * 1)) t :=
      (hasDerivAt_const t 8).add (((hasDerivAt_id t).sub_const 3).pow 2 |>.const_mul 1000)
    rw [h.deriv]; ring
  obtain ⟨hg34, hdg34⟩ := contDiff_one_if_le (11 / 4) hp3 hp4 (by dsimp [p3, p4]; norm_num)
    (by rw [hd3, hd4]; norm_num)
  obtain ⟨hg2, hdg2⟩ := contDiff_one_if_le 2 (contDiff_const (c := (10 : ℝ))) hg34
    (by dsimp [p3]; norm_num) (by rw [deriv_const, hdg34, ite_eq_left (by norm_num), hd3]; norm_num)
  have hd1 : deriv (fun t : ℝ ↦ 10 + 1000 * t ^ 2) 0 = 0 := by
    have h : HasDerivAt (fun t : ℝ ↦ 10 + 1000 * t ^ 2) (0 + 1000 * (2 * (0 : ℝ) ^ (2 - 1) * 1))
        0 := (hasDerivAt_const (0 : ℝ) 10).add ((hasDerivAt_id (0 : ℝ)).pow 2 |>.const_mul 1000)
    rw [h.deriv]; norm_num
  exact (contDiff_one_if_le 0 (by fun_prop) hg2 (by norm_num)
    (by rw [hd1, hdg2, ite_eq_left (by norm_num), deriv_const])).1

private noncomputable def nonuniqueScaleLog (t : ℝ) : ℝ :=
  5000 * t ^ 2 - nonuniquePotential t - Real.log 100

private lemma contDiff_nonuniqueScaleLog : ContDiff ℝ 1 nonuniqueScaleLog :=
  ((by fun_prop : ContDiff ℝ 1 fun t : ℝ ↦ 5000 * t ^ 2).sub contDiff_nonuniquePotential).sub
    contDiff_const

private lemma nonuniquePotential_ge_ten_of_le {t : ℝ} (ht : t ≤ 11 / 4) :
    10 ≤ nonuniquePotential t := by
  dsimp [nonuniquePotential]; split_ifs with h0 h2
  · linarith [sq_nonneg t]
  · linarith
  · have hlin : 0 ≤ 2968 / 3 - (31744 / 27) * (t - 2) := by linarith
    nlinarith [sq_nonneg (t - 2)]

private lemma nonuniquePotential_of_gt {t : ℝ} (ht : 11 / 4 < t) :
    nonuniquePotential t = 8 + 1000 * (t - 3) ^ 2 := by
  dsimp [nonuniquePotential]
  rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (not_le.mpr ht)]

private lemma nonuniquePotential_quad_bounds (t : ℝ) :
    (1 / 2 : ℝ) * t ^ 2 ≤ nonuniquePotential t ∧ nonuniquePotential t ≤ 5000 * t ^ 2 + 100 := by
  dsimp [nonuniquePotential]; split_ifs with h0 h2 h11
  · exact ⟨by nlinarith [sq_nonneg t], by nlinarith [sq_nonneg t]⟩
  · exact ⟨by nlinarith, by nlinarith [sq_nonneg t]⟩
  · have hlin : 0 ≤ 2968 / 3 - (31744 / 27) * (t - 2) := by linarith
    have hu1 : (t - 2) ^ 2 ≤ 1 := by nlinarith
    have hu2 : 2968 / 3 - (31744 / 27) * (t - 2) ≤ 1000 := by linarith
    exact ⟨by nlinarith [sq_nonneg (t - 2)], by nlinarith [sq_nonneg (t - 2)]⟩
  · exact ⟨by nlinarith [sq_nonneg (30 * (t - 3) - 1)], by nlinarith [sq_nonneg t]⟩

private lemma contDiff_nonuniqueAdm_toFun :
    ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦
      WithLp.toLp 2 ![100 * x 0, Real.exp (nonuniqueScaleLog (x 0)) * x 1]) :=
  contDiff_fin2_of_coords (contDiff_const.mul (coordCLM 0).contDiff)
    (((Real.contDiff_exp.of_le le_top).comp
      (contDiff_nonuniqueScaleLog.comp (coordCLM 0).contDiff)).mul (coordCLM 1).contDiff)

private lemma contDiff_nonuniqueAdm_invFun :
    ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin 2) ↦
      WithLp.toLp 2 ![(1 / 100 : ℝ) * z 0,
        Real.exp (-nonuniqueScaleLog ((1 / 100 : ℝ) * z 0)) * z 1]) :=
  contDiff_fin2_of_coords (contDiff_const.mul (coordCLM 0).contDiff)
    (((Real.contDiff_exp.of_le le_top).comp
      (contDiff_nonuniqueScaleLog.comp (contDiff_const.mul (coordCLM 0).contDiff)).neg).mul
      (coordCLM 1).contDiff)

/-- Two-dimensional `C¹` normalizing flow `(x₀, x₁) ↦ (100 x₀, exp(s(x₀)) x₁)` whose regularizer
exhibits two distinct global MAP minimizers under `projFstCLM` for every `‖η‖ < 1`. -/
noncomputable def nonuniqueAdmFlow : NormalizingFlow 2 :=
  let s : ℝ → ℝ := fun t ↦ 5000 * t ^ 2 -
    (if t ≤ 0 then 10 + 1000 * t ^ 2
     else if t ≤ 2 then 10
     else if t ≤ 11 / 4 then 10 + (t - 2) ^ 2 * (2968 / 3 - (31744 / 27) * (t - 2))
     else 8 + 1000 * (t - 3) ^ 2) - Real.log 100
  { normMap :=
      { toFun := fun x ↦ WithLp.toLp 2 ![100 * x 0, Real.exp (s (x 0)) * x 1]
        invFun := fun z ↦
          WithLp.toLp 2 ![(1 / 100 : ℝ) * z 0, Real.exp (-s ((1 / 100 : ℝ) * z 0)) * z 1]
        left_inv := fun x ↦ by
          ext i; fin_cases i
          · simp
          · simp only [Fin.isValue, one_div, Matrix.cons_val_zero, ne_eq, OfNat.ofNat_ne_zero,
              not_false_eq_true, inv_mul_cancel_left₀, Matrix.cons_val_one,
              Matrix.cons_val_fin_one, Fin.mk_one]
            rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
        right_inv := fun z ↦ by
          ext i; fin_cases i
          · simp
          · simp only [Fin.isValue, one_div, Matrix.cons_val_zero, ne_eq, OfNat.ofNat_ne_zero,
              not_false_eq_true, mul_inv_cancel_left₀, Matrix.cons_val_one,
              Matrix.cons_val_fin_one, Fin.mk_one]
            rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
        continuous_toFun := by exact contDiff_nonuniqueAdm_toFun.continuous
        continuous_invFun := by exact contDiff_nonuniqueAdm_invFun.continuous
        contDiff_toFun := by exact contDiff_nonuniqueAdm_toFun
        contDiff_invFun := by exact contDiff_nonuniqueAdm_invFun } }

private lemma nonuniqueAdmFlow_apply (x : EuclideanSpace ℝ (Fin 2)) :
    nonuniqueAdmFlow.normMap x =
      WithLp.toLp 2 ![100 * x 0, Real.exp (nonuniqueScaleLog (x 0)) * x 1] := rfl

private lemma nonuniqueAdmFlow_regularizer_eq (x : EuclideanSpace ℝ (Fin 2)) :
    nonuniqueAdmFlow.regularizer x =
      nonuniquePotential (x 0) +
        (1 / 2 : ℝ) * Real.exp (2 * nonuniqueScaleLog (x 0)) * (x 1) ^ 2 := by
  have hs := contDiff_nonuniqueScaleLog.differentiable one_ne_zero (x 0)
  have hexp := HasDerivAt.comp_hasFDerivAt x (Real.hasDerivAt_exp _)
    (HasDerivAt.comp_hasFDerivAt x hs.hasDerivAt ((coordCLM 0).hasFDerivAt (x := x)))
  have hg₀ : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ 100 * y 0) _ x :=
    ((coordCLM 0).hasFDerivAt (x := x)).const_mul (100 : ℝ)
  have hg₁ : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (nonuniqueScaleLog (y 0)) * y 1) _ x :=
    hexp.mul ((coordCLM 1).hasFDerivAt (x := x))
  have hdet : (fderiv ℝ nonuniqueAdmFlow.normMap x).det =
      100 * Real.exp (nonuniqueScaleLog (x 0)) := by
    rw [det_fderiv_fin2 nonuniqueAdmFlow_apply hg₀ hg₁]; simp [coordCLM, EuclideanSpace.single]
  have hlog : nonuniqueAdmFlow.logDet x = 5000 * (x 0) ^ 2 - nonuniquePotential (x 0) := by
    have hpos : 0 < 100 * Real.exp (nonuniqueScaleLog (x 0)) := by positivity
    rw [NormalizingFlow.logDet_def, hdet, abs_of_pos hpos,
      Real.log_mul (by norm_num) (Real.exp_ne_zero _), Real.log_exp]
    dsimp [nonuniqueScaleLog]; ring
  rw [NormalizingFlow.regularizer_def, hlog]
  have hnorm : ‖nonuniqueAdmFlow.normMap x‖ ^ 2 =
      (100 * x 0) ^ 2 + (Real.exp (nonuniqueScaleLog (x 0)) * x 1) ^ 2 := by
    rw [nonuniqueAdmFlow_apply, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp
  rw [hnorm, mul_pow, mul_pow, ← Real.exp_nat_mul]; push_cast; ring

private lemma continuous_nonuniqueAdmFlow_regularizer :
    Continuous nonuniqueAdmFlow.regularizer := by
  rw [funext nonuniqueAdmFlow_regularizer_eq]
  have h0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 := PiLp.continuous_apply 2 _ 0
  have h1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 := PiLp.continuous_apply 2 _ 1
  exact (contDiff_nonuniquePotential.continuous.comp h0).add
    ((continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (contDiff_nonuniqueScaleLog.continuous.comp h0)))).mul (h1.pow 2))

private lemma isCoercive_nonuniqueAdmFlow_regularizer :
    IsCoercive nonuniqueAdmFlow.regularizer := by
  let c₀ : ℝ := min (1 / 2) ((1 / 2) * Real.exp (-400))
  refine isCoercive_of_quad_norm_bound (c := 0) (a := c₀) (b := 0)
    (lt_min (by norm_num) (by positivity)) fun x _ ↦ ?_
  rw [sub_zero, nonuniqueAdmFlow_regularizer_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hlog : Real.log 100 ≤ 99 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 100)]
  have hs_ge : -200 ≤ nonuniqueScaleLog (x 0) := by
    dsimp [nonuniqueScaleLog]; linarith [(nonuniquePotential_quad_bounds (x 0)).2]
  have hexp : Real.exp (-400) ≤ Real.exp (2 * nonuniqueScaleLog (x 0)) :=
    Real.exp_le_exp.mpr (by linarith)
  have hterm0 : c₀ * (x 0) ^ 2 ≤ nonuniquePotential (x 0) :=
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans
      (nonuniquePotential_quad_bounds (x 0)).1
  have hterm1 : c₀ * (x 1) ^ 2 ≤
      (1 / 2 : ℝ) * Real.exp (2 * nonuniqueScaleLog (x 0)) * (x 1) ^ 2 :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
  linarith

private lemma nonuniqueAdmFlow_regularizer_ge_eight (x : EuclideanSpace ℝ (Fin 2)) :
    8 ≤ nonuniqueAdmFlow.regularizer x := by
  rw [nonuniqueAdmFlow_regularizer_eq]
  have hnn : 0 ≤ (1 / 2 : ℝ) * Real.exp (2 * nonuniqueScaleLog (x 0)) * (x 1) ^ 2 := by positivity
  rcases le_or_gt (x 0) (11 / 4) with ht | ht
  · linarith [nonuniquePotential_ge_ten_of_le ht]
  · rw [nonuniquePotential_of_gt ht]; linarith [sq_nonneg (x 0 - 3)]

private lemma nonuniqueAdmObj_ge {η : EuclideanSpace ℝ (Fin 1)} {z : EuclideanSpace ℝ (Fin 2)}
    (hη : ‖η‖ < 1) :
    let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let lam := (500 * (2 - η 0) ^ 2 - 1) / 2000
    10 * lam ≤ tikhonovMapObj projFstCLM nonuniqueAdmFlow.regularizer lam
      (projFstCLM xStar + η) z := by
  intro xStar lam
  obtain ⟨hη_gt, hη_lt⟩ := abs_lt.mp (norm_fin1 η ▸ hη)
  have hsq2 : 1 < (2 - η 0) ^ 2 := by nlinarith
  have hlam_pos : 0 < lam := by dsimp [lam]; linarith
  have hden_pos : 0 < 1 + 2000 * lam := by dsimp [lam]; linarith
  rw [tikhonovMapObj_apply, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one,
    nonuniqueAdmFlow_regularizer_eq,
    show (projFstCLM xStar + η - projFstCLM z) 0 = 1 + η 0 - z 0 by simp [xStar]]
  have hx1_nn : 0 ≤ lam * ((1 / 2 : ℝ) * Real.exp (2 * nonuniqueScaleLog (z 0)) * (z 1) ^ 2) := by
    positivity
  rcases le_or_gt (z 0) (11 / 4) with hz0 | hz0
  · nlinarith [nonuniquePotential_ge_ten_of_le hz0, sq_nonneg (1 + η 0 - z 0)]
  · rw [nonuniquePotential_of_gt hz0]
    have hid : (1 / 2 : ℝ) * (1 + η 0 - z 0) ^ 2 + lam * (8 + 1000 * (z 0 - 3) ^ 2) - 10 * lam =
        ((1 + 2000 * lam) / 2) * (z 0 - ((1 + η 0) + 6000 * lam) / (1 + 2000 * lam)) ^ 2 := by
      have hlam_def : lam = (500 * (2 - η 0) ^ 2 - 1) / 2000 := rfl
      field_simp [hden_pos.ne']; rw [hlam_def]; ring
    linarith [mul_nonneg (by positivity : 0 ≤ (1 + 2000 * lam) / 2)
      (sq_nonneg (z 0 - ((1 + η 0) + 6000 * lam) / (1 + 2000 * lam)))]

/-- When `tikhonovMapObj` has multiple minimizers at `lamChoice η` for the genuine `C¹` flow
`nonuniqueAdmFlow : NormalizingFlow 2` and `F = projFstCLM`, the existence of one minimizer
`x₁ η` satisfying `R (x₁ η) = R xStar` does not ensure admissibility: a second global minimizer
`x₂ η` stays bounded away from `xStar` in `(ker projFstCLM)ᗮ` by more than `19 / 10` for every
`η` with `‖η‖ < ‖F xStar‖ = 1`. -/
theorem counterexample_the_2_nonunique_admissibility :
    let F := projFstCLM
    let R : EuclideanSpace ℝ (Fin 2) → ℝ := nonuniqueAdmFlow.regularizer
    let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let lamChoice : EuclideanSpace ℝ (Fin 1) → ℝ := fun η ↦ (500 * (2 - η 0) ^ 2 - 1) / 2000
    let x₁ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) := fun η ↦
      WithLp.toLp 2 ![1 + η 0, 0]
    let x₂ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) := fun η ↦
      WithLp.toLp 2 ![((1 + η 0) + 6000 * lamChoice η) / (1 + 2000 * lamChoice η), 0]
    Continuous R ∧ IsCoercive R ∧ (∀ x, 8 ≤ R x) ∧ ‖F xStar‖ = 1 ∧
      IsDeepPriorSol F R (F xStar) xStar ∧
      (∀ η : EuclideanSpace ℝ (Fin 1), ‖η‖ < ‖F xStar‖ →
        0 < lamChoice η ∧ NoiseAssumptions F R xStar η ∧
          IsMinOn (tikhonovMapObj F R (lamChoice η) (F xStar + η)) Set.univ (x₁ η) ∧
          R (x₁ η) = R xStar ∧
          IsMinOn (tikhonovMapObj F R (lamChoice η) (F xStar + η)) Set.univ (x₂ η) ∧
          19 / 10 < ‖orthProjKerOrth F (x₂ η - xStar)‖) ∧
      ¬ IsAdmissibleStrategy F R xStar lamChoice := by
  intro F R xStar lamChoice x₁ x₂
  have hnorm_xStar : ‖F xStar‖ = 1 := by rw [projFstCLM_apply, norm_fin1]; simp [xStar]
  have hR_xStar : R xStar = 10 := by
    change nonuniqueAdmFlow.regularizer xStar = 10
    rw [nonuniqueAdmFlow_regularizer_eq, show xStar 0 = 1 from rfl, show xStar 1 = 0 from rfl]
    dsimp [nonuniquePotential]; norm_num
  have hdeep : IsDeepPriorSol F R (F xStar) xStar := by
    rw [isDeepPriorSol_iff]; refine ⟨rfl, fun z hz ↦ ?_⟩
    have hz0 : z 0 = 1 := by simpa [F, xStar] using congrArg (fun v ↦ v 0) hz
    rw [hR_xStar]; change 10 ≤ nonuniqueAdmFlow.regularizer z
    rw [nonuniqueAdmFlow_regularizer_eq, hz0, show nonuniquePotential 1 = 10 by
      dsimp [nonuniquePotential]; norm_num]
    have hnn : 0 ≤ (1 / 2 : ℝ) * Real.exp (2 * nonuniqueScaleLog 1) * (z 1) ^ 2 := by positivity
    linarith
  have hmain : ∀ η : EuclideanSpace ℝ (Fin 1), ‖η‖ < ‖F xStar‖ →
      0 < lamChoice η ∧ NoiseAssumptions F R xStar η ∧
        IsMinOn (tikhonovMapObj F R (lamChoice η) (F xStar + η)) Set.univ (x₁ η) ∧
        R (x₁ η) = R xStar ∧
        IsMinOn (tikhonovMapObj F R (lamChoice η) (F xStar + η)) Set.univ (x₂ η) ∧
        19 / 10 < ‖orthProjKerOrth F (x₂ η - xStar)‖ := by
    intro η hη
    obtain ⟨hη_gt, hη_lt⟩ := abs_lt.mp (norm_fin1 η ▸ hnorm_xStar ▸ hη)
    have hsq2 : 1 < (2 - η 0) ^ 2 := by nlinarith
    have hlam_pos : 0 < lamChoice η := by dsimp [lamChoice]; linarith
    have hden_eq : 1 + 2000 * lamChoice η = 500 * (2 - η 0) ^ 2 := by dsimp [lamChoice]; ring
    have hden_pos : 0 < 1 + 2000 * lamChoice η := by linarith
    have hw_eta : nonuniquePotential (1 + η 0) = 10 := by
      dsimp [nonuniquePotential]; rw [ite_eq_right (by linarith), ite_eq_left (by linarith)]
    have hRx1 : R (x₁ η) = 10 := by
      change nonuniqueAdmFlow.regularizer (x₁ η) = 10
      rw [nonuniqueAdmFlow_regularizer_eq, show (x₁ η) 0 = 1 + η 0 from rfl,
        show (x₁ η) 1 = 0 from rfl, hw_eta]; ring
    have hnoise : NoiseAssumptions F R xStar η := by
      rw [noiseAssumptions_def]
      refine ⟨fun hη0 hmem ↦ ?_, ⟨8, by norm_num, nonuniqueAdmFlow_regularizer_ge_eight⟩,
        fun xEta hxEta ↦ ?_⟩
      · have hFw : F (WithLp.toLp 2 ![η 0, 0]) = η := by ext i; fin_cases i; simp [F]
        have hinner := (Submodule.mem_orthogonal' _ η).mp hmem
          (F (WithLp.toLp 2 ![η 0, 0])) ⟨WithLp.toLp 2 ![η 0, 0], rfl⟩
        rw [hFw, real_inner_self_eq_norm_sq] at hinner
        exact hη0 (norm_eq_zero.mp (sq_eq_zero_iff.mp hinner))
      · have hle : ‖F xEta - (F xStar + η)‖ ^ 2 ≤ ‖F (x₁ η) - (F xStar + η)‖ ^ 2 :=
          hxEta (mem_univ (x₁ η))
        have hc0 : F (x₁ η) - (F xStar + η) = 0 := by ext i; fin_cases i; simp [F, x₁, xStar]
        rw [hc0, norm_zero, zero_pow two_ne_zero] at hle
        have heq :=
          sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))))
        have hxEta0 : xEta 0 = 1 + η 0 := by
          simpa [F, xStar] using congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) heq
        rw [hR_xStar]; change 10 ≤ nonuniqueAdmFlow.regularizer xEta
        rw [nonuniqueAdmFlow_regularizer_eq, hxEta0, hw_eta]
        have hnn : 0 ≤
            (1 / 2 : ℝ) * Real.exp (2 * nonuniqueScaleLog (1 + η 0)) * (xEta 1) ^ 2 := by
          positivity
        linarith
    have hmin1 : IsMinOn (tikhonovMapObj F R (lamChoice η) (F xStar + η)) Set.univ (x₁ η) :=
      fun z _ ↦ by
        have hc0 : (F xStar + η) - F (x₁ η) = 0 := by ext i; fin_cases i; simp [F, x₁, xStar]
        rw [tikhonovMapObj_apply, hc0, norm_zero, zero_pow two_ne_zero, mul_zero, zero_add,
          hRx1, mul_comm]
        exact nonuniqueAdmObj_ge (hnorm_xStar ▸ hη)
    have hx2_diff : (x₂ η) 0 - 1 = 2 - 1 / (500 * (2 - η 0)) := by
      rw [show (x₂ η) 0 = ((1 + η 0) + 6000 * lamChoice η) / (1 + 2000 * lamChoice η) from rfl,
        hden_eq]
      have h2e_ne : 2 - η 0 ≠ 0 := by linarith
      dsimp [lamChoice]; field_simp [h2e_ne]; ring
    have hinv_lt : 1 / (500 * (2 - η 0)) < 1 / 500 := by
      rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
    have hmin2 : IsMinOn (tikhonovMapObj F R (lamChoice η) (F xStar + η)) Set.univ (x₂ η) :=
      fun z _ ↦ by
        have hRx2 : R (x₂ η) = 8 + 1000 * ((x₂ η) 0 - 3) ^ 2 := by
          change nonuniqueAdmFlow.regularizer (x₂ η) = _
          rw [nonuniqueAdmFlow_regularizer_eq, show (x₂ η) 1 = 0 from rfl,
            nonuniquePotential_of_gt (by linarith)]; ring
        have hx2_val : tikhonovMapObj F R (lamChoice η) (F xStar + η) (x₂ η) =
            10 * lamChoice η := by
          rw [tikhonovMapObj_apply, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one, hRx2,
            show (F xStar + η - F (x₂ η)) 0 = 1 + η 0 - (x₂ η) 0 by simp [F, xStar],
            show (x₂ η) 0 = ((1 + η 0) + 6000 * lamChoice η) / (1 + 2000 * lamChoice η) from rfl]
          have hlam_def : lamChoice η = (500 * (2 - η 0) ^ 2 - 1) / 2000 := rfl
          field_simp [hden_pos.ne']; rw [hlam_def]; ring
        rw [hx2_val]; exact nonuniqueAdmObj_ge (hnorm_xStar ▸ hη)
    have hfar : 19 / 10 < ‖orthProjKerOrth F (x₂ η - xStar)‖ := by
      let p := orthProjKerOrth F (x₂ η - xStar)
      have hFp : F p = F (x₂ η - xStar) := by
        dsimp [p]; rw [orthProjKerOrth_def]
        exact DFunLike.congr_fun F.comp_starProjection_orthogonal_ker (x₂ η - xStar)
      have hp0 : p 0 = (x₂ η) 0 - 1 := by
        simpa [F, xStar] using congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hFp
      have habs : |p 0| ≤ ‖p‖ := by
        rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _), sq_abs, EuclideanSpace.real_norm_sq_eq,
          Fin.sum_univ_two]
        linarith [sq_nonneg (p 1)]
      exact (show 19 / 10 < p 0 by rw [hp0, hx2_diff]; linarith).trans_le
        ((le_abs_self _).trans habs)
    exact ⟨hlam_pos, hnoise, hmin1, hRx1.trans hR_xStar.symm, hmin2, hfar⟩
  have hnot_adm : ¬ IsAdmissibleStrategy F R xStar lamChoice := by
    rw [isAdmissibleStrategy_def]; intro hadm
    obtain ⟨δ, hδ, hstep⟩ := hadm 1 one_pos
    have h0 := hmain 0 (by rw [norm_zero, hnorm_xStar]; exact one_pos)
    linarith [hstep 0 (by rw [norm_zero]; exact hδ) (x₂ 0) h0.2.2.2.2.1, h0.2.2.2.2.2]
  exact ⟨continuous_nonuniqueAdmFlow_regularizer, isCoercive_nonuniqueAdmFlow_regularizer,
    nonuniqueAdmFlow_regularizer_ge_eight, hnorm_xStar, hdeep, hmain, hnot_adm⟩

/-! ### 3. Non-Coercive Accumulation Counterexample (`nonCoerciveAccumFlow`) -/

private lemma contDiff_nonCoerciveAccum_toFun :
    ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦
      WithLp.toLp 2 ![(1 / 2 : ℝ) * Real.exp ((x 1) ^ 2 / 2) * x 0, x 1]) :=
  contDiff_fin2_of_coords
    ((contDiff_const.mul ((Real.contDiff_exp.of_le le_top).comp
      (((coordCLM 1).contDiff.pow 2).div_const 2))).mul (coordCLM 0).contDiff)
    (coordCLM 1).contDiff

private lemma contDiff_nonCoerciveAccum_invFun :
    ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin 2) ↦
      WithLp.toLp 2 ![2 * Real.exp (-((z 1) ^ 2 / 2)) * z 0, z 1]) :=
  contDiff_fin2_of_coords
    ((contDiff_const.mul ((Real.contDiff_exp.of_le le_top).comp
      (((coordCLM 1).contDiff.pow 2).div_const 2).neg)).mul (coordCLM 0).contDiff)
    (coordCLM 1).contDiff

/-- Two-dimensional `C¹` normalizing flow
`(x₀, x₁) ↦ ((1 / 2) exp(x₁² / 2) x₀, x₁)` whose regularizer equals
`(1 / 8) exp(x₁²) x₀² + Real.log 2`: continuous and strictly bounded below by `Real.log 2 > 0`,
yet constant along the nullspace `{0} × ℝ` of `projFstCLM` and hence non-coercive. -/
noncomputable def nonCoerciveAccumFlow : NormalizingFlow 2 where
  normMap :=
    { toFun := fun x ↦ WithLp.toLp 2 ![(1 / 2 : ℝ) * Real.exp ((x 1) ^ 2 / 2) * x 0, x 1]
      invFun := fun z ↦ WithLp.toLp 2 ![2 * Real.exp (-((z 1) ^ 2 / 2)) * z 0, z 1]
      left_inv := fun x ↦ by
        ext i; fin_cases i
        · dsimp
          rw [show 2 * Real.exp (-((x 1) ^ 2 / 2)) * ((1 / 2 : ℝ) * Real.exp ((x 1) ^ 2 / 2) * x 0)
              = (Real.exp (-((x 1) ^ 2 / 2)) * Real.exp ((x 1) ^ 2 / 2)) * x 0 by ring,
            ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
        · dsimp
      right_inv := fun z ↦ by
        ext i; fin_cases i
        · dsimp
          rw [show (1 / 2 : ℝ) * Real.exp ((z 1) ^ 2 / 2) * (2 * Real.exp (-((z 1) ^ 2 / 2)) * z 0)
              = (Real.exp ((z 1) ^ 2 / 2) * Real.exp (-((z 1) ^ 2 / 2))) * z 0 by ring,
            ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
        · dsimp
      continuous_toFun := by exact contDiff_nonCoerciveAccum_toFun.continuous
      continuous_invFun := by exact contDiff_nonCoerciveAccum_invFun.continuous
      contDiff_toFun := by exact contDiff_nonCoerciveAccum_toFun
      contDiff_invFun := by exact contDiff_nonCoerciveAccum_invFun }

private lemma nonCoerciveAccumFlow_apply (x : EuclideanSpace ℝ (Fin 2)) :
    nonCoerciveAccumFlow.normMap x =
      WithLp.toLp 2 ![(1 / 2 : ℝ) * Real.exp ((x 1) ^ 2 / 2) * x 0, x 1] := rfl

/-- Exact closed-form regularizer of `nonCoerciveAccumFlow`:
`(1 / 8) * exp((x 1) ^ 2) * (x 0) ^ 2 + Real.log 2`. -/
theorem nonCoerciveAccumFlow_regularizer (x : EuclideanSpace ℝ (Fin 2)) :
    nonCoerciveAccumFlow.regularizer x =
      (1 / 8 : ℝ) * Real.exp ((x 1) ^ 2) * (x 0) ^ 2 + Real.log 2 := by
  have hpow : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) (x 1) (x 1) := by
    convert (hasDerivAt_pow 2 (x 1)).div_const 2 using 1; norm_num
  have ha := (HasDerivAt.comp_hasFDerivAt x (Real.hasDerivAt_exp _)
    (HasDerivAt.comp_hasFDerivAt x hpow ((coordCLM 1).hasFDerivAt (x := x)))).const_mul (1 / 2 : ℝ)
  have hg₀ : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * Real.exp ((y 1) ^ 2 / 2) * y 0) _ x :=
    ha.mul ((coordCLM 0).hasFDerivAt (x := x))
  have hdet : (fderiv ℝ nonCoerciveAccumFlow.normMap x).det =
      (1 / 2 : ℝ) * Real.exp ((x 1) ^ 2 / 2) := by
    rw [det_fderiv_fin2 nonCoerciveAccumFlow_apply hg₀ ((coordCLM 1).hasFDerivAt (x := x))]
    simp [coordCLM, EuclideanSpace.single]
  have hlog : nonCoerciveAccumFlow.logDet x = (x 1) ^ 2 / 2 - Real.log 2 := by
    have hpos : 0 < (1 / 2 : ℝ) * Real.exp ((x 1) ^ 2 / 2) := by positivity
    rw [NormalizingFlow.logDet_def, hdet, abs_of_pos hpos,
      Real.log_mul (by norm_num) (Real.exp_ne_zero _), one_div, Real.log_inv, Real.log_exp]; ring
  rw [NormalizingFlow.regularizer_def, hlog]
  have hnorm : ‖nonCoerciveAccumFlow.normMap x‖ ^ 2 =
      ((1 / 2 : ℝ) * Real.exp ((x 1) ^ 2 / 2) * x 0) ^ 2 + (x 1) ^ 2 := by
    rw [nonCoerciveAccumFlow_apply, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp
  rw [hnorm]
  have hexp_sq : (Real.exp ((x 1) ^ 2 / 2)) ^ 2 = Real.exp ((x 1) ^ 2) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  calc (1 / 2 : ℝ) * (((1 / 2 : ℝ) * Real.exp ((x 1) ^ 2 / 2) * x 0) ^ 2 + (x 1) ^ 2) -
        ((x 1) ^ 2 / 2 - Real.log 2)
      = (1 / 8 : ℝ) * (Real.exp ((x 1) ^ 2 / 2)) ^ 2 * (x 0) ^ 2 + Real.log 2 := by ring
    _ = (1 / 8 : ℝ) * Real.exp ((x 1) ^ 2) * (x 0) ^ 2 + Real.log 2 := by rw [hexp_sq]

/-- Without coercivity of `R`, the continuous strictly positive normalizing-flow regularizer
`R = nonCoerciveAccumFlow.regularizer` (`Real.log 2 ≤ R x`) admits a sequence of global minimizers
`xSeq k = ![0, k]` satisfying `R (xSeq k) = R xStar` for the deep-prior solution `xStar = 0`, with
`ηSeq = 0` and `lamSeq = 1`, while `xSeq` has no convergent subsequence. -/
theorem counterexample_the_2_no_accum_without_coercivity :
    let F := projFstCLM
    let R : EuclideanSpace ℝ (Fin 2) → ℝ := nonCoerciveAccumFlow.regularizer
    let xStar : EuclideanSpace ℝ (Fin 2) := 0
    let ηSeq : ℕ → EuclideanSpace ℝ (Fin 1) := 0
    let lamSeq : ℕ → ℝ := fun _ ↦ 1
    let xSeq : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ WithLp.toLp 2 ![0, (k : ℝ)]
    Continuous R ∧ ¬ IsCoercive R ∧ 0 < Real.log 2 ∧ (∀ x, Real.log 2 ≤ R x) ∧
      IsDeepPriorSol F R (F xStar) xStar ∧
      Tendsto ηSeq atTop (𝓝 0) ∧ (∀ k, 0 < lamSeq k) ∧
      (∀ k, NoiseAssumptions F R xStar (ηSeq k)) ∧
      (∀ k, IsMinOn (tikhonovMapObj F R (lamSeq k) (F xStar + ηSeq k)) Set.univ (xSeq k) ∧
        R (xSeq k) = R xStar) ∧
      ¬ ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∃ xLim : EuclideanSpace ℝ (Fin 2), Tendsto (xSeq ∘ φ) atTop (𝓝 xLim) := by
  intro F R xStar ηSeq lamSeq xSeq
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hcont : Continuous R := by
    change Continuous nonCoerciveAccumFlow.regularizer
    rw [funext nonCoerciveAccumFlow_regularizer]
    exact ((continuous_const.mul (Real.continuous_exp.comp
      ((PiLp.continuous_apply 2 _ 1).pow 2))).mul
      ((PiLp.continuous_apply 2 _ 0).pow 2)).add continuous_const
  have hlb : ∀ x, Real.log 2 ≤ R x := fun x ↦ by
    change Real.log 2 ≤ nonCoerciveAccumFlow.regularizer x
    rw [nonCoerciveAccumFlow_regularizer]
    have hnn : 0 ≤ (1 / 8 : ℝ) * Real.exp ((x 1) ^ 2) * (x 0) ^ 2 := by positivity
    linarith
  have hRxStar : R xStar = Real.log 2 := by
    change nonCoerciveAccumFlow.regularizer 0 = Real.log 2
    rw [nonCoerciveAccumFlow_regularizer]; simp
  have hRxk (k : ℕ) : R (xSeq k) = Real.log 2 := by
    change nonCoerciveAccumFlow.regularizer (xSeq k) = Real.log 2
    rw [nonCoerciveAccumFlow_regularizer, show (xSeq k) 0 = 0 from rfl]; ring
  have hnot_coerc : ¬ IsCoercive R := by
    intro hcoerc
    obtain ⟨C, hC⟩ := (isCoercive_iff_tendsto_norm R).mp hcoerc (Real.log 2 + 1)
    obtain ⟨k, hk⟩ := exists_nat_gt (max C 0)
    have hsq : (k : ℝ) ^ 2 ≤ ‖xSeq k‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, show (xSeq k) 1 = (k : ℝ) from rfl]
      linarith [sq_nonneg ((xSeq k) 0)]
    have hk_le : (k : ℝ) ≤ ‖xSeq k‖ := by
      nlinarith [Nat.cast_nonneg (α := ℝ) k, norm_nonneg (xSeq k)]
    linarith [hC (xSeq k) (((le_max_left C 0).trans hk.le).trans hk_le), hRxk k]
  have hdeep : IsDeepPriorSol F R (F xStar) xStar := by
    rw [isDeepPriorSol_iff]; exact ⟨rfl, fun z _ ↦ by rw [hRxStar]; exact hlb z⟩
  have hnoise (k : ℕ) : NoiseAssumptions F R xStar (ηSeq k) := by
    rw [noiseAssumptions_def]
    exact ⟨fun h0 ↦ absurd (rfl : ηSeq k = 0) h0, ⟨Real.log 2, hlog2, hlb⟩,
      fun xEta _ ↦ hRxStar ▸ hlb xEta⟩
  have hmin (k : ℕ) :
      IsMinOn (tikhonovMapObj F R (lamSeq k) (F xStar + ηSeq k)) Set.univ (xSeq k) ∧
        R (xSeq k) = R xStar := by
    refine ⟨fun z _ ↦ ?_, (hRxk k).trans hRxStar.symm⟩
    change tikhonovMapObj F R 1 (F 0 + 0) (xSeq k) ≤ tikhonovMapObj F R 1 (F 0 + 0) z
    rw [tikhonovMapObj_apply, tikhonovMapObj_apply, map_zero, add_zero, projFstCLM_apply,
      projFstCLM_apply, one_mul, one_mul,
      show ‖(0 : EuclideanSpace ℝ (Fin 1)) - WithLp.toLp 2 ![(xSeq k) 0]‖ ^ 2 = 0 by
        rw [show (xSeq k) 0 = 0 from rfl]; simp,
      mul_zero, zero_add, hRxk k]
    have hnz : 0 ≤ (1 / 2 : ℝ) * ‖(0 : EuclideanSpace ℝ (Fin 1)) - WithLp.toLp 2 ![z 0]‖ ^ 2 := by
      positivity
    linarith [hlb z]
  exact ⟨hcont, hnot_coerc, hlog2, hlb, hdeep, tendsto_const_nhds, fun _ ↦ one_pos, hnoise, hmin,
    not_exists_subseq_tendsto_of_coord_nat 1 fun _ ↦ rfl⟩

end Papers.arxiv_2409_16564
