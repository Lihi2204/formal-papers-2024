module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Frank Redig and Berend van Tol,
"Non-equilibrium steady states with a spatial Markov structure", arXiv:2411.11425 (v1),
https://arxiv.org/abs/2411.11425. Original paper copyright (c) 2025 Frank Redig and
Berend van Tol, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See Papers/arxiv_2411_11425/README.md.
-/

public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
public import Papers.arxiv_2411_11425.SliceFubini

import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.MeasureTheory.Function.L1Space.AEEqFun
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Marginal Transition Operators on $L^1(\mathbb{R})$

This module formalizes Subsection 3.1 (Proposition 3.1) of Frank Redig and Berend van Tol,
*"Non-equilibrium steady states with a spatial Markov structure"* (`arXiv:2411.11425v1`), under
standard Lean axioms: two-site marginals, pointwise and $L^1$ raising and lowering transition
operators acting on single-site marginals of two-sided spatial Markov density families.

## Main declarations

* `Papers.arxiv_2411_11425.twoSiteMarginal`: joint two-site marginal density obtained by
  integrating out all coordinates other than `i` and `j`.
* `Papers.arxiv_2411_11425.raisingOp`, `Papers.arxiv_2411_11425.loweringOp`: pointwise
  raising ($P_{n,i+1}$) and lowering ($Q_{n,i-1}$) integral transition operators on $\mathbb{R}$.
* `Papers.arxiv_2411_11425.IsSiteDensityFamily.integrable_twoSiteMarginal`,
  `Papers.arxiv_2411_11425.IsSiteDensityFamily.twoSiteMarginal_succ_eq`,
  `Papers.arxiv_2411_11425.IsSiteDensityFamily.twoSiteMarginal_succ_div_siteMarginal`,
  `Papers.arxiv_2411_11425.IsSiteDensityFamily.twoSiteMarginal_pred_eq`,
  `Papers.arxiv_2411_11425.IsSiteDensityFamily.twoSiteMarginal_pred_div_siteMarginal`:
  integrability and conditional adjacent two-site marginal factorizations.
* `Papers.arxiv_2411_11425.IsSiteDensityFamily.integrable_raising_integrand`,
  `Papers.arxiv_2411_11425.IsSiteDensityFamily.integrable_lowering_integrand`: pointwise
  integrability of the raising and lowering transition integrands.
* `Papers.arxiv_2411_11425.IsSiteDensityFamily.siteMarginal_succ_eq_raisingOp`,
  `Papers.arxiv_2411_11425.IsSiteDensityFamily.siteMarginal_pred_eq_loweringOp`: pointwise
  marginal transitions $\Lambda^{n,i+1}_{a,b} = P_{n,i+1}\Lambda^{n,i}_{a,b}$ and
  $\Lambda^{n,i-1}_{a,b} = Q_{n,i-1}\Lambda^{n,i}_{a,b}$.
* `Papers.arxiv_2411_11425.IsSiteDensityFamily.integrable_and_norm_raisingOp_le`,
  `Papers.arxiv_2411_11425.IsSiteDensityFamily.integrable_and_norm_loweringOp_le`: pointwise
  $L^1(\mathbb{R})$ integrability and contraction bounds for `raisingOp` and `loweringOp`.
* `Papers.arxiv_2411_11425.raisingLpCLM`, `Papers.arxiv_2411_11425.loweringLpCLM`,
  `Papers.arxiv_2411_11425.norm_raisingLpCLM_le_one`,
  `Papers.arxiv_2411_11425.norm_loweringLpCLM_le_one`,
  `Papers.arxiv_2411_11425.IsSiteDensityFamily.raisingLpCLM_siteMarginal`,
  `Papers.arxiv_2411_11425.IsSiteDensityFamily.loweringLpCLM_siteMarginal`: continuous linear
  operators on `Lp ℝ 1 volume` with operator norm at most $1$ mapping marginal classes.

## Source correspondence

* Section 3, Proposition 3.1 (`\label{prop:transition_op_marginals}`, `main.tex`, lines 474–539):
  `Papers.arxiv_2411_11425.twoSiteMarginal`, `Papers.arxiv_2411_11425.raisingOp`,
  `Papers.arxiv_2411_11425.loweringOp`,
  `Papers.arxiv_2411_11425.IsSiteDensityFamily.siteMarginal_succ_eq_raisingOp`,
  `Papers.arxiv_2411_11425.IsSiteDensityFamily.siteMarginal_pred_eq_loweringOp`,
  `Papers.arxiv_2411_11425.raisingLpCLM`, `Papers.arxiv_2411_11425.loweringLpCLM`,
  `Papers.arxiv_2411_11425.IsSiteDensityFamily.raisingLpCLM_siteMarginal`,
  `Papers.arxiv_2411_11425.IsSiteDensityFamily.loweringLpCLM_siteMarginal`.

## Source notes

None.
-/

public section

namespace Papers.arxiv_2411_11425

open MeasureTheory

private lemma pos_of_mem_uIoo' {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : x ∈ Set.uIoo a b) :
    0 < x := lt_trans (lt_min ha hb) hx.1

private lemma ne_left_of_mem_uIoo' {a b x : ℝ} (hx : x ∈ Set.uIoo a b) : a ≠ x :=
  fun h ↦ Set.left_notMem_uIoo (h ▸ hx)

private lemma ne_right_of_mem_uIoo' {a b x : ℝ} (hx : x ∈ Set.uIoo a b) : x ≠ b :=
  fun h ↦ Set.right_notMem_uIoo (h ▸ hx)

private noncomputable def kernelOp (K : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y : ℝ, f y * K y x

private lemma kernel_prod_integrable {K : ℝ → ℝ → ℝ}
    (hKm : Measurable (fun p : ℝ × ℝ ↦ K p.1 p.2))
    (hK : ∀ᵐ y ∂volume, Integrable (K y) volume ∧ ∫ x, |K y x| ≤ 1) {f : ℝ → ℝ}
    (hf : Integrable f volume) :
    Integrable (fun p : ℝ × ℝ ↦ f p.2 * K p.2 p.1) (volume.prod volume) := by
  have haesm : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ f p.2 * K p.2 p.1) (volume.prod volume) :=
    (hf.aestronglyMeasurable.comp_snd).mul (hKm.comp measurable_swap).aestronglyMeasurable
  refine ⟨haesm, ?_⟩; rw [hasFiniteIntegral_iff_eNorm, lintegral_prod_symm _ haesm.eNorm]
  refine lt_of_le_of_lt (lintegral_mono_ae (hK.mono fun y ⟨hi, hn⟩ ↦ ?_)) hf.hasFiniteIntegral
  simp_rw [eNorm_mul]; rw [lintegral_const_mul'' _ hi.aestronglyMeasurable.eNorm,
    ← ofReal_integral_norm_eq_lintegral_eNorm hi]
  exact mul_le_of_le_one_right'
    (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (by simpa [Real.norm_eq_abs] using hn))

private lemma kernelOp_integrable_and_norm_le {K : ℝ → ℝ → ℝ}
    (hKm : Measurable (fun p : ℝ × ℝ ↦ K p.1 p.2))
    (hK : ∀ᵐ y ∂volume, Integrable (K y) volume ∧ ∫ x, |K y x| ≤ 1) {f : ℝ → ℝ}
    (hf : Integrable f volume) :
    Integrable (kernelOp K f) volume ∧ ∫ x, |kernelOp K f x| ≤ ∫ y, |f y| := by
  have hF := kernel_prod_integrable hKm hK hf; refine ⟨hF.integral_prod_left, ?_⟩
  have hle1 : (∫ x, |kernelOp K f x|) ≤ ∫ x, ∫ y, |f y * K y x| :=
    integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
      hF.norm.integral_prod_left (Filter.Eventually.of_forall fun x ↦ by
        simpa [Real.norm_eq_abs, kernelOp] using
          norm_integral_le_integral_norm fun y ↦ f y * K y x)
  have hfub : (∫ x, ∫ y, |f y * K y x|) = ∫ y, ∫ x, |f y * K y x| := by
    simpa [Real.norm_eq_abs] using (integral_prod _ hF.norm).symm.trans
      (integral_prod_symm (fun p : ℝ × ℝ ↦ |f p.2 * K p.2 p.1|) hF.norm)
  refine hle1.trans (hfub.trans_le (integral_mono_ae hF.norm.integral_prod_right hf.abs
    (hK.mono fun y ⟨_, hle⟩ ↦ ?_)))
  simp_rw [abs_mul]; rw [integral_const_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hle

private lemma kernelOp_lp {K : ℝ → ℝ → ℝ} (hKm : Measurable (fun p : ℝ × ℝ ↦ K p.1 p.2))
    (hK : ∀ᵐ y ∂volume, Integrable (K y) volume ∧ ∫ x, |K y x| ≤ 1)
    (f : Lp ℝ 1 (volume : Measure ℝ)) :
    MemLp (kernelOp K f) 1 volume ∧ ∫ x, |kernelOp K f x| ≤ ∫ y, |(f : ℝ → ℝ) y| :=
  let hp := kernelOp_integrable_and_norm_le hKm hK (L1.integrable_coeFn f)
  ⟨memLp_one_iff_integrable.mpr hp.1, hp.2⟩

private noncomputable def kernelLpCLM (K : ℝ → ℝ → ℝ)
    (hKm : Measurable (fun p : ℝ × ℝ ↦ K p.1 p.2))
    (hK : ∀ᵐ y ∂volume, Integrable (K y) volume ∧ ∫ x, |K y x| ≤ 1) :
    Lp ℝ 1 (volume : Measure ℝ) →L[ℝ] Lp ℝ 1 (volume : Measure ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (kernelOp_lp hKm hK f).1.toLp (kernelOp K f)
      map_add' := fun f g ↦ by
        rw [Lp.ext_iff]; filter_upwards [(kernelOp_lp hKm hK (f + g)).1.coeFn_toLp,
          Lp.coeFn_add ((kernelOp_lp hKm hK f).1.toLp _) ((kernelOp_lp hKm hK g).1.toLp _),
          (kernelOp_lp hKm hK f).1.coeFn_toLp, (kernelOp_lp hKm hK g).1.coeFn_toLp,
          (kernel_prod_integrable hKm hK (L1.integrable_coeFn f)).prod_right_ae,
          (kernel_prod_integrable hKm hK (L1.integrable_coeFn g)).prod_right_ae]
          with x hx1 hx2 hx3 hx4 hfx hgx
        rw [hx1, hx2, Pi.add_apply, hx3, hx4]
        have hae : (fun y ↦ (f + g : Lp ℝ 1 volume) y * K y x) =ᵐ[volume]
            fun y ↦ f y * K y x + g y * K y x :=
          (Lp.coeFn_add f g).mono fun y hy ↦ by dsimp only; rw [hy, Pi.add_apply, add_mul]
        simpa [kernelOp] using (integral_congr_ae hae).trans (integral_add hfx hgx)
      map_smul' := fun c f ↦ by
        rw [RingHom.id_apply, Lp.ext_iff]
        filter_upwards [(kernelOp_lp hKm hK (c • f)).1.coeFn_toLp,
          Lp.coeFn_smul c ((kernelOp_lp hKm hK f).1.toLp _),
          (kernelOp_lp hKm hK f).1.coeFn_toLp] with x hx1 hx2 hx3
        rw [hx1, hx2, Pi.smul_apply, hx3, smul_eq_mul]
        have hae : (fun y ↦ (c • f : Lp ℝ 1 volume) y * K y x) =ᵐ[volume]
            fun y ↦ c * (f y * K y x) := (Lp.coeFn_smul c f).mono fun y hy ↦ by
          dsimp only; rw [hy, Pi.smul_apply, smul_eq_mul, mul_assoc]
        simpa [kernelOp] using (integral_congr_ae hae).trans (integral_const_mul c _) }
    1 fun f ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hae : (fun x ↦ ‖(((kernelOp_lp hKm hK f).1.toLp (kernelOp K f) : Lp ℝ 1 volume) :
          ℝ → ℝ) x‖) =ᵐ[volume] fun x ↦ |kernelOp K f x| :=
        ((kernelOp_lp hKm hK f).1.coeFn_toLp).mono fun _ hx ↦ by
          dsimp only; rw [hx, Real.norm_eq_abs]
      rw [one_mul, L1.norm_eq_integral_norm, L1.norm_eq_integral_norm, integral_congr_ae hae]
      simpa only [Real.norm_eq_abs] using (kernelOp_lp hKm hK f).2

/-- Joint two-site marginal density obtained by integrating out coordinates other than `i, j`. -/
noncomputable def twoSiteMarginal (Λ : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ)
    (n : ℕ) (i j : Fin n) (a b x y : ℝ) : ℝ :=
  ∫ rest2 : {r : Fin n // r ≠ i ∧ r ≠ j} → ℝ, Λ n a b (updateTwoCoords i j x y rest2)

/-- Definitional unfolding of `twoSiteMarginal`. -/
theorem twoSiteMarginal_def (Λ : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ)
    (n : ℕ) (i j : Fin n) (a b x y : ℝ) : twoSiteMarginal Λ n i j a b x y =
      ∫ rest2 : {r : Fin n // r ≠ i ∧ r ≠ j} → ℝ, Λ n a b (updateTwoCoords i j x y rest2) := by
  rfl

/-- Pointwise raising operator $P_{n,i+1} f(x) = \int f(y)\,\Lambda^{n-i,1}_{y,b}(x)\,dy$. -/
noncomputable def raisingOp (Λ : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ)
    (n : ℕ) (i : Fin n) (hi : i.val + 1 < n) (b : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y : ℝ, f y * siteMarginal Λ (n - 1 - i.val) ⟨0, by omega⟩ y b x

/-- Definitional unfolding of `raisingOp`. -/
theorem raisingOp_def (Λ : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ)
    (n : ℕ) (i : Fin n) (hi : i.val + 1 < n) (b : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    raisingOp Λ n i hi b f x =
      ∫ y : ℝ, f y * siteMarginal Λ (n - 1 - i.val) ⟨0, by omega⟩ y b x := by rfl

/-- Pointwise lowering operator $Q_{n,i-1} f(x) = \int f(y)\,\Lambda^{i-1,i-1}_{a,y}(x)\,dy$. -/
noncomputable def loweringOp (Λ : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ)
    (n : ℕ) (i : Fin n) (hi : 1 ≤ i.val) (a : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y : ℝ, f y * siteMarginal Λ i.val ⟨i.val - 1, by omega⟩ a y x

/-- Definitional unfolding of `loweringOp`. -/
theorem loweringOp_def (Λ : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ)
    (n : ℕ) (i : Fin n) (hi : 1 ≤ i.val) (a : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    loweringOp Λ n i hi a f x =
      ∫ y : ℝ, f y * siteMarginal Λ i.val ⟨i.val - 1, by omega⟩ a y x := by rfl

private def twoSliceIdxEquiv {n : ℕ} {j k : Fin n} (hjk : j ≠ k) :
    Unit ⊕ {r : Fin n // r ≠ j ∧ r ≠ k} ≃ {r : Fin n // r ≠ k} where
  toFun | Sum.inl () => ⟨j, hjk⟩ | Sum.inr r => ⟨r.1, r.2.2⟩
  invFun s := if hs : s.1 = j then Sum.inl () else Sum.inr ⟨s.1, hs, s.2⟩
  left_inv | Sum.inl () => by simp | Sum.inr r => by simp [r.2.1]
  right_inv s := by by_cases hs : s.1 = j <;> ext <;> simp [hs]

section TransitionOperators
variable {Λ : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ}

/-- Pointwise integrability in `x` of `twoSiteMarginal Λ n j k a b x y` for any `j ≠ k` and `y`. -/
theorem IsSiteDensityFamily.integrable_twoSiteMarginal (hΛ : IsSiteDensityFamily Λ)
    (hM : HasTwoSidedMarkovEq Λ) {n : ℕ} {j k : Fin n} (hjk : j ≠ k) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) (y : ℝ) :
    Integrable (fun x : ℝ ↦ twoSiteMarginal Λ n j k a b x y) volume := by
  let eFwd : ({r : Fin n // r ≠ k} → ℝ) ≃ᵐ (ℝ × ({r : Fin n // r ≠ j ∧ r ≠ k} → ℝ)) :=
    ((MeasurableEquiv.piCongrLeft (fun _ : {r : Fin n // r ≠ k} ↦ ℝ)
        (twoSliceIdxEquiv hjk)).symm.trans (MeasurableEquiv.sumPiEquivProdPi _)).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.funUnique Unit ℝ) (MeasurableEquiv.refl _))
  have hmp2 : MeasurePreserving (MeasurableEquiv.sumPiEquivProdPi
      (fun _ : Unit ⊕ {r : Fin n // r ≠ j ∧ r ≠ k} ↦ ℝ)) volume (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]; exact volume_measurePreserving_sumPiEquivProdPi _
  have hmp : MeasurePreserving eFwd.symm (volume.prod volume) volume :=
    ((((volume_preserving_funUnique Unit ℝ).prod (MeasurePreserving.id volume)).comp hmp2).comp
      (volume_measurePreserving_piCongrLeft (fun _ : {r : Fin n // r ≠ k} ↦ ℝ)
        (twoSliceIdxEquiv hjk)).symm).symm
  have heval : ∀ p : ℝ × ({r : Fin n // r ≠ j ∧ r ≠ k} → ℝ),
      updateCoord k y (eFwd.symm p) = updateTwoCoords j k p.1 y p.2 := fun ⟨x, rest2⟩ ↦ by
    have hinv : eFwd (fun s : {r : Fin n // r ≠ k} ↦
        if hs : s.1 = j then x else rest2 ⟨s.1, hs, s.2⟩) = (x, rest2) :=
      Prod.ext (by change (if hs : j = j then x else _) = x; simp) (funext fun r ↦ by
        change (if hs : r.1 = j then x else rest2 ⟨r.1, hs, r.2.2⟩) = rest2 r; simp [r.2.1])
    ext r; by_cases hrk : r = k
    · subst hrk; simp [updateTwoCoords_second hjk]
    · rw [updateCoord_of_ne k y _ hrk, eFwd.symm_apply_eq.mpr hinv.symm]
      by_cases hrj : r = j <;> simp [hrj, hrk]
  have hint := (hmp.integrable_comp_emb eFwd.symm.measurableEmbedding).mpr
    (hΛ.integrable_updateCoord_of_markov hM k ha hb hab y)
  simpa only [Function.comp_apply, heval, ← twoSiteMarginal_def] using hint.integral_prod_left

private lemma twoSiteMarginal_eq_mul_integral (hΛ : IsSiteDensityFamily Λ)
    (hM : HasTwoSidedMarkovEq Λ) {n : ℕ} (i k : Fin n) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a ≠ b) (y θ : ℝ) : twoSiteMarginal Λ n i k a b y θ = siteMarginal Λ n i a b y *
      ∫ r : {r : Fin n // r ≠ i ∧ r ≠ k} → ℝ,
        Λ i.val a y (prefixTuple i (updateTwoCoords i k y θ r)) *
          Λ (n - 1 - i.val) y b (suffixTuple i (updateTwoCoords i k y θ r)) := by
  rw [twoSiteMarginal_def, ← integral_const_mul]; congr 1; ext r
  simpa [mul_assoc] using hΛ.markov_eq_all hM i ha hb hab (updateTwoCoords i k y θ r)

/-- Multiplicative factorization of the adjacent two-site marginal `(i, i + 1)`. -/
theorem IsSiteDensityFamily.twoSiteMarginal_succ_eq (hΛ : IsSiteDensityFamily Λ)
    (hM : HasTwoSidedMarkovEq Λ) {n : ℕ} (i : Fin n) (hi : i.val + 1 < n) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) (y θ : ℝ) :
    twoSiteMarginal Λ n i ⟨i.val + 1, hi⟩ a b y θ =
      siteMarginal Λ n i a b y * siteMarginal Λ (n - 1 - i.val) ⟨0, by omega⟩ y b θ := by
  rw [twoSiteMarginal_eq_mul_integral hΛ hM i ⟨i.val + 1, hi⟩ ha hb hab y θ]
  by_cases hy : y ∈ Set.uIoo a b
  · let m : Fin (n - 1 - i.val) := ⟨0, by omega⟩
    simpa [m, hΛ.integral_eq_one_all i.val ha (pos_of_mem_uIoo' ha hb hy)
      (ne_left_of_mem_uIoo' hy), siteMarginal_def] using congrArg (siteMarginal Λ n i a b y * ·)
      (integral_prefixTuple_mul_suffixTuple_updateTwoCoords_gt i m (Λ i.val a y)
        (Λ (n - 1 - i.val) y b) y θ)
  · simp [hΛ.siteMarginal_eq_zero_of_notMem_uIoo i ha hb hab hy]

/-- Conditional adjacent two-site marginal identity for `(i, i + 1)`. -/
theorem IsSiteDensityFamily.twoSiteMarginal_succ_div_siteMarginal (hΛ : IsSiteDensityFamily Λ)
    (hM : HasTwoSidedMarkovEq Λ) {n : ℕ} (i : Fin n) (hi : i.val + 1 < n) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) {y : ℝ}
    (hy : y ∈ Function.support (siteMarginal Λ n i a b)) (θ : ℝ) :
    twoSiteMarginal Λ n i ⟨i.val + 1, hi⟩ a b y θ / siteMarginal Λ n i a b y =
      siteMarginal Λ (n - 1 - i.val) ⟨0, by omega⟩ y b θ := by
  rw [hΛ.twoSiteMarginal_succ_eq hM i hi ha hb hab y θ]
  exact mul_div_cancel_left₀ _ (Function.mem_support.mp hy)

/-- Multiplicative factorization of the adjacent two-site marginal `(i, i - 1)`. -/
theorem IsSiteDensityFamily.twoSiteMarginal_pred_eq (hΛ : IsSiteDensityFamily Λ)
    (hM : HasTwoSidedMarkovEq Λ) {n : ℕ} (i : Fin n) (hi : 1 ≤ i.val) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) (y θ : ℝ) :
    twoSiteMarginal Λ n i ⟨i.val - 1, by omega⟩ a b y θ =
      siteMarginal Λ n i a b y * siteMarginal Λ i.val ⟨i.val - 1, by omega⟩ a y θ := by
  rw [twoSiteMarginal_eq_mul_integral hΛ hM i ⟨i.val - 1, by omega⟩ ha hb hab y θ]
  by_cases hy : y ∈ Set.uIoo a b
  · let m : Fin i.val := ⟨i.val - 1, by omega⟩
    have hmul := congrArg (siteMarginal Λ n i a b y * ·)
      (integral_prefixTuple_mul_suffixTuple_updateTwoCoords_lt i m (Λ i.val a y)
        (Λ (n - 1 - i.val) y b) y θ)
    rwa [hΛ.integral_eq_one_all (n - 1 - i.val) (pos_of_mem_uIoo' ha hb hy) hb
      (ne_right_of_mem_uIoo' hy), mul_one, ← siteMarginal_def] at hmul
  · simp [hΛ.siteMarginal_eq_zero_of_notMem_uIoo i ha hb hab hy]

/-- Conditional adjacent two-site marginal identity for `(i, i - 1)`. -/
theorem IsSiteDensityFamily.twoSiteMarginal_pred_div_siteMarginal (hΛ : IsSiteDensityFamily Λ)
    (hM : HasTwoSidedMarkovEq Λ) {n : ℕ} (i : Fin n) (hi : 1 ≤ i.val) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) {y : ℝ}
    (hy : y ∈ Function.support (siteMarginal Λ n i a b)) (θ : ℝ) :
    twoSiteMarginal Λ n i ⟨i.val - 1, by omega⟩ a b y θ / siteMarginal Λ n i a b y =
      siteMarginal Λ i.val ⟨i.val - 1, by omega⟩ a y θ := by
  rw [hΛ.twoSiteMarginal_pred_eq hM i hi ha hb hab y θ]
  exact mul_div_cancel_left₀ _ (Function.mem_support.mp hy)

/-- Pointwise integrability in `y` of the raising-operator integrand on `siteMarginal Λ n i a b`. -/
theorem IsSiteDensityFamily.integrable_raising_integrand (hΛ : IsSiteDensityFamily Λ)
    (hM : HasTwoSidedMarkovEq Λ) {n : ℕ} (i : Fin n) (hi : i.val + 1 < n) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) (x : ℝ) :
    Integrable (fun y : ℝ ↦
      siteMarginal Λ n i a b y * siteMarginal Λ (n - 1 - i.val) ⟨0, by omega⟩ y b x) volume := by
  simpa only [hΛ.twoSiteMarginal_succ_eq hM i hi ha hb hab _ x] using hΛ.integrable_twoSiteMarginal
    hM (fun h : i = ⟨i.val + 1, hi⟩ ↦ by simp only [Fin.ext_iff] at h; omega) ha hb hab x

/-- Pointwise integrability in `y` of the lowering-operator integrand. -/
theorem IsSiteDensityFamily.integrable_lowering_integrand (hΛ : IsSiteDensityFamily Λ)
    (hM : HasTwoSidedMarkovEq Λ) {n : ℕ} (i : Fin n) (hi : 1 ≤ i.val) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) (x : ℝ) :
    Integrable (fun y : ℝ ↦
      siteMarginal Λ n i a b y * siteMarginal Λ i.val ⟨i.val - 1, by omega⟩ a y x) volume := by
  simpa only [hΛ.twoSiteMarginal_pred_eq hM i hi ha hb hab _ x] using hΛ.integrable_twoSiteMarginal
    hM (fun h : i = ⟨i.val - 1, by omega⟩ ↦ by simp only [Fin.ext_iff] at h; omega) ha hb hab x

/-- Pointwise raising transition identity $\Lambda^{n,i+1}_{a,b} = P_{n,i+1}\Lambda^{n,i}_{a,b}$. -/
theorem IsSiteDensityFamily.siteMarginal_succ_eq_raisingOp (hΛ : IsSiteDensityFamily Λ)
    (hM : HasTwoSidedMarkovEq Λ) {n : ℕ} (i : Fin n) (hi : i.val + 1 < n) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) (x : ℝ) :
    siteMarginal Λ n ⟨i.val + 1, hi⟩ a b x = raisingOp Λ n i hi b (siteMarginal Λ n i a b) x := by
  have hik : i ≠ ⟨i.val + 1, hi⟩ := fun h ↦ by simp only [Fin.ext_iff] at h; omega
  rw [hΛ.siteMarginal_eq_integral_updateTwoCoords hM hik ha hb hab x, raisingOp_def]
  simp_rw [← twoSiteMarginal_def, hΛ.twoSiteMarginal_succ_eq hM i hi ha hb hab _ x]

/-- Pointwise lowering identity $\Lambda^{n,i-1}_{a,b} = Q_{n,i-1}\Lambda^{n,i}_{a,b}$. -/
theorem IsSiteDensityFamily.siteMarginal_pred_eq_loweringOp (hΛ : IsSiteDensityFamily Λ)
    (hM : HasTwoSidedMarkovEq Λ) {n : ℕ} (i : Fin n) (hi : 1 ≤ i.val) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) (x : ℝ) :
    siteMarginal Λ n ⟨i.val - 1, by omega⟩ a b x =
      loweringOp Λ n i hi a (siteMarginal Λ n i a b) x := by
  have hik : i ≠ ⟨i.val - 1, by omega⟩ := fun h ↦ by simp only [Fin.ext_iff] at h; omega
  rw [hΛ.siteMarginal_eq_integral_updateTwoCoords hM hik ha hb hab x, loweringOp_def]
  simp_rw [← twoSiteMarginal_def, hΛ.twoSiteMarginal_pred_eq hM i hi ha hb hab _ x]

private lemma siteMarginal_int_and_abs_le_one (hΛ : IsSiteDensityFamily Λ)
    {m : ℕ} (j : Fin m) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (huv : u ≠ v) :
    Integrable (siteMarginal Λ m j u v) volume ∧ ∫ x, |siteMarginal Λ m j u v x| ≤ 1 := by
  refine ⟨hΛ.integrable_siteMarginal j hu hv huv, ?_⟩
  rw [show (fun x ↦ |siteMarginal Λ m j u v x|) = siteMarginal Λ m j u v from
    funext fun x ↦ abs_of_nonneg (hΛ.siteMarginal_nonneg j hu hv huv x),
    hΛ.integral_siteMarginal_eq_one j hu hv huv]

private lemma raising_pos_kernel_spec (hΛ : IsSiteDensityFamily Λ) {m : ℕ} (j : Fin m)
    {b : ℝ} (hb : 0 < b) :
    Measurable (fun p : ℝ × ℝ ↦ if 0 < p.1 then siteMarginal Λ m j p.1 b p.2 else 0) ∧
      ∀ᵐ y : ℝ ∂volume, Integrable (fun x ↦ if 0 < y then siteMarginal Λ m j y b x else 0) volume ∧
        ∫ x, |if 0 < y then siteMarginal Λ m j y b x else 0| ≤ 1 :=
  ⟨Measurable.ite (measurableSet_Ioi.preimage measurable_fst) ((hΛ.measurable_siteMarginal j).comp
    (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))) measurable_const,
    by filter_upwards [compl_mem_ae_iff.mpr (measure_singleton b)] with y hyb
       by_cases hy : 0 < y <;>
         [simpa [hy] using siteMarginal_int_and_abs_le_one hΛ j hy hb hyb; simp [hy]]⟩

private lemma lowering_pos_kernel_spec (hΛ : IsSiteDensityFamily Λ) {m : ℕ} (j : Fin m)
    {a : ℝ} (ha : 0 < a) :
    Measurable (fun p : ℝ × ℝ ↦ if 0 < p.1 then siteMarginal Λ m j a p.1 p.2 else 0) ∧
      ∀ᵐ y : ℝ ∂volume, Integrable (fun x ↦ if 0 < y then siteMarginal Λ m j a y x else 0) volume ∧
        ∫ x, |if 0 < y then siteMarginal Λ m j a y x else 0| ≤ 1 :=
  ⟨Measurable.ite (measurableSet_Ioi.preimage measurable_fst) ((hΛ.measurable_siteMarginal j).comp
    (measurable_const.prodMk (measurable_fst.prodMk measurable_snd))) measurable_const,
    by filter_upwards [compl_mem_ae_iff.mpr (measure_singleton a)] with y hya
       by_cases hy : 0 < y <;>
         [simpa [hy] using siteMarginal_int_and_abs_le_one hΛ j ha hy (Ne.symm hya); simp [hy]]⟩

private lemma kernelOp_eq_pos {K₀ : ℝ → ℝ → ℝ} {f : ℝ → ℝ}
    (hzero : ∀ y ≤ 0, ∀ x, f y = 0 ∨ K₀ y x = 0) :
    kernelOp K₀ f = kernelOp (fun y x ↦ if 0 < y then K₀ y x else 0) f := by
  ext x
  dsimp only [kernelOp]
  congr 1
  ext y
  by_cases hy : 0 < y
  · simp only [hy, ↓reduceIte]
  · rcases hzero y (not_lt.mp hy) x with hf0 | hK0
    · simp only [hf0, zero_mul]
    · simp only [hy, ↓reduceIte, hK0, mul_zero]

/-- $L^1$ integrability and contraction bound for `raisingOp` on `f ∈ L^1(ℝ)`. -/
theorem IsSiteDensityFamily.integrable_and_norm_raisingOp_le (hΛ : IsSiteDensityFamily Λ) {n : ℕ}
    (i : Fin n) (hi : i.val + 1 < n) {b : ℝ} (hb : 0 < b) {f : ℝ → ℝ} (hf : Integrable f volume)
    (hzero : ∀ y ≤ 0, ∀ x, f y = 0 ∨ siteMarginal Λ (n - 1 - i.val) ⟨0, by omega⟩ y b x = 0) :
    Integrable (raisingOp Λ n i hi b f) volume ∧
      ∫ x, |raisingOp Λ n i hi b f x| ≤ ∫ y, |f y| := by
  have hs := raising_pos_kernel_spec hΛ (⟨0, by omega⟩ : Fin (n - 1 - i.val)) hb
  have hr : raisingOp Λ n i hi b f =
      kernelOp (fun y x ↦ siteMarginal Λ (n - 1 - i.val) ⟨0, by omega⟩ y b x) f :=
    funext (raisingOp_def Λ n i hi b f)
  rw [hr, kernelOp_eq_pos hzero]
  exact kernelOp_integrable_and_norm_le hs.1 hs.2 hf

/-- $L^1$ integrability and contraction bound for `loweringOp` on `f ∈ L^1(ℝ)`. -/
theorem IsSiteDensityFamily.integrable_and_norm_loweringOp_le (hΛ : IsSiteDensityFamily Λ) {n : ℕ}
    (i : Fin n) (hi : 1 ≤ i.val) {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ} (hf : Integrable f volume)
    (hzero : ∀ y ≤ 0, ∀ x, f y = 0 ∨ siteMarginal Λ i.val ⟨i.val - 1, by omega⟩ a y x = 0) :
    Integrable (loweringOp Λ n i hi a f) volume ∧
      ∫ x, |loweringOp Λ n i hi a f x| ≤ ∫ y, |f y| := by
  have hs := lowering_pos_kernel_spec hΛ (⟨i.val - 1, by omega⟩ : Fin i.val) ha
  have hl : loweringOp Λ n i hi a f =
      kernelOp (fun y x ↦ siteMarginal Λ i.val ⟨i.val - 1, by omega⟩ a y x) f :=
    funext (loweringOp_def Λ n i hi a f)
  rw [hl, kernelOp_eq_pos hzero]
  exact kernelOp_integrable_and_norm_le hs.1 hs.2 hf

/-- Continuous linear raising operator $P_{n,i+1}$ on `Lp ℝ 1 volume`. -/
noncomputable def raisingLpCLM (hΛ : IsSiteDensityFamily Λ) (n : ℕ) (i : Fin n)
    (hi : i.val + 1 < n) {b : ℝ} (hb : 0 < b) :
    Lp ℝ 1 (volume : Measure ℝ) →L[ℝ] Lp ℝ 1 (volume : Measure ℝ) :=
  let hs := raising_pos_kernel_spec hΛ (⟨0, by omega⟩ : Fin (n - 1 - i.val)) hb
  kernelLpCLM _ hs.1 hs.2

/-- Continuous linear lowering operator $Q_{n,i-1}$ on `Lp ℝ 1 volume`. -/
noncomputable def loweringLpCLM (hΛ : IsSiteDensityFamily Λ) (n : ℕ) (i : Fin n)
    (hi : 1 ≤ i.val) {a : ℝ} (ha : 0 < a) :
    Lp ℝ 1 (volume : Measure ℝ) →L[ℝ] Lp ℝ 1 (volume : Measure ℝ) :=
  let hs := lowering_pos_kernel_spec hΛ (⟨i.val - 1, by omega⟩ : Fin i.val) ha
  kernelLpCLM _ hs.1 hs.2

/-- `raisingLpCLM` is a contraction (`‖raisingLpCLM ...‖ ≤ 1`) on `Lp ℝ 1 volume`. -/
theorem norm_raisingLpCLM_le_one (hΛ : IsSiteDensityFamily Λ) (n : ℕ) (i : Fin n)
    (hi : i.val + 1 < n) {b : ℝ} (hb : 0 < b) : ‖raisingLpCLM hΛ n i hi hb‖ ≤ 1 := by
  unfold raisingLpCLM kernelLpCLM; exact LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- `loweringLpCLM` is a contraction (`‖loweringLpCLM ...‖ ≤ 1`) on `Lp ℝ 1 volume`. -/
theorem norm_loweringLpCLM_le_one (hΛ : IsSiteDensityFamily Λ) (n : ℕ) (i : Fin n)
    (hi : 1 ≤ i.val) {a : ℝ} (ha : 0 < a) : ‖loweringLpCLM hΛ n i hi ha‖ ≤ 1 := by
  unfold loweringLpCLM kernelLpCLM; exact LinearMap.mkContinuous_norm_le _ zero_le_one _

private lemma kernelLpCLM_pos_toLp_eq {K₀ : ℝ → ℝ → ℝ}
    (hKm : Measurable (fun p : ℝ × ℝ ↦ if 0 < p.1 then K₀ p.1 p.2 else 0))
    (hK : ∀ᵐ y ∂volume, Integrable (fun x ↦ if 0 < y then K₀ y x else 0) volume ∧
      ∫ x, |if 0 < y then K₀ y x else 0| ≤ 1)
    {f g : ℝ → ℝ} (hf : Integrable f volume) (hg : Integrable g volume)
    (hfg : ∀ x, g x = ∫ y, f y * K₀ y x) (hf0 : ∀ {y}, ¬ 0 < y → f y = 0) :
    kernelLpCLM (fun y x ↦ if 0 < y then K₀ y x else 0) hKm hK
      ((memLp_one_iff_integrable.mpr hf).toLp f) = (memLp_one_iff_integrable.mpr hg).toLp g := by
  rw [Lp.ext_iff]; let fLp := (memLp_one_iff_integrable.mpr hf).toLp f
  filter_upwards [(kernelOp_lp hKm hK fLp).1.coeFn_toLp,
    (memLp_one_iff_integrable.mpr hg).coeFn_toLp] with x hx1 hx2
  dsimp only [kernelLpCLM]
  rw [LinearMap.mkContinuous_apply]
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [hx1, hx2, hfg x, kernelOp]
  refine integral_congr_ae (((memLp_one_iff_integrable.mpr hf).coeFn_toLp).mono fun y hy ↦ ?_)
  dsimp only [fLp]; rw [hy]; by_cases hypos : 0 < y <;> simp [hypos, hf0]

/-- In `Lp ℝ 1 volume`, `raisingLpCLM` maps the $i$-th marginal class to the $(i + 1)$-st. -/
theorem IsSiteDensityFamily.raisingLpCLM_siteMarginal (hΛ : IsSiteDensityFamily Λ)
    (hM : HasTwoSidedMarkovEq Λ) {n : ℕ} (i : Fin n) (hi : i.val + 1 < n) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    raisingLpCLM hΛ n i hi hb
        ((memLp_one_iff_integrable.mpr (hΛ.integrable_siteMarginal i ha hb hab)).toLp
          (siteMarginal Λ n i a b)) =
      (memLp_one_iff_integrable.mpr (hΛ.integrable_siteMarginal ⟨i.val + 1, hi⟩ ha hb hab)).toLp
        (siteMarginal Λ n ⟨i.val + 1, hi⟩ a b) := by
  unfold raisingLpCLM
  exact kernelLpCLM_pos_toLp_eq _ _ (hΛ.integrable_siteMarginal i ha hb hab)
    (hΛ.integrable_siteMarginal ⟨i.val + 1, hi⟩ ha hb hab)
    (fun x ↦ (hΛ.siteMarginal_succ_eq_raisingOp hM i hi ha hb hab x).trans
      (raisingOp_def _ _ _ _ _ _ _))
    fun hy ↦ hΛ.siteMarginal_eq_zero_of_notMem_uIoo i ha hb hab
      fun hm ↦ hy (pos_of_mem_uIoo' ha hb hm)

/-- In `Lp ℝ 1 volume`, `loweringLpCLM` maps the $i$-th marginal class to the $(i - 1)$-st. -/
theorem IsSiteDensityFamily.loweringLpCLM_siteMarginal (hΛ : IsSiteDensityFamily Λ)
    (hM : HasTwoSidedMarkovEq Λ) {n : ℕ} (i : Fin n) (hi : 1 ≤ i.val) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    loweringLpCLM hΛ n i hi ha
        ((memLp_one_iff_integrable.mpr (hΛ.integrable_siteMarginal i ha hb hab)).toLp
          (siteMarginal Λ n i a b)) =
      (memLp_one_iff_integrable.mpr
        (hΛ.integrable_siteMarginal ⟨i.val - 1, by omega⟩ ha hb hab)).toLp
        (siteMarginal Λ n ⟨i.val - 1, by omega⟩ a b) := by
  unfold loweringLpCLM
  exact kernelLpCLM_pos_toLp_eq _ _ (hΛ.integrable_siteMarginal i ha hb hab)
    (hΛ.integrable_siteMarginal ⟨i.val - 1, by omega⟩ ha hb hab)
    (fun x ↦ (hΛ.siteMarginal_pred_eq_loweringOp hM i hi ha hb hab x).trans
      (loweringOp_def _ _ _ _ _ _ _))
    fun hy ↦ hΛ.siteMarginal_eq_zero_of_notMem_uIoo i ha hb hab
      fun hm ↦ hy (pos_of_mem_uIoo' ha hb hm)

end TransitionOperators

end Papers.arxiv_2411_11425

end
