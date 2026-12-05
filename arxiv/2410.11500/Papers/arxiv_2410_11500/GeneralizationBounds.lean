module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lan V. Truong, "On Generalization Error
   Bounds for Transformers" ("On Generalisation Error Bounds for Transformers"),
   arXiv:2410.11500 (IT2026_Transformerv6.tex; metadata v1),
   https://arxiv.org/abs/2410.11500. Original paper copyright (c) 2026 Lan V. Truong,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Prod
public import Papers.arxiv_2410_11500.CoveringBounds
public import TauCeti.Probability.McDiarmid.Basic

/-!
# Generalization Bounds: PAC Rademacher Bounds and Attention Sensitivity

Formalization of Sections II-B and IV of Lan V. Truong,
*"On Generalization Error Bounds for Transformers"* (`arXiv:2410.11500v1`,
`IT2026_Transformerv6.tex`), under standard Lean axioms:

1. **PAC Rademacher generalization bounds (`rademacher_generalization_bound_of_measurable`,
   `rademacher_generalization_bound_of_separable`, `rademacher_loss_generalization_bound`,
   `rademacher_loss_generalization_bound_of_separable`)**:
   high-probability uniform deviation bounds via McDiarmid's bounded-differences inequality and
   coordinatewise Rademacher symmetrization, with automatic measurability discharge for separable
   continuous parameterizations.
2. **Softmax and single-head self-attention sensitivity (`softmax_frobenius_lipschitz`,
   `softmax_bilinear_qk_sensitivity`, `attention_value_sensitivity`, `attention_head_sensitivity`,
   `abs_mulVec_sub_le_rowL1LInfNorm`, `abs_transpose_mulVec_softmax_sub_le`,
   `clsRepresentation_eq_attentionHeadMatrix_row`, `cls_scalar_output_sensitivity`,
   `cls_scalar_output_sensitivity_opNorm`)**:
   Frobenius and scalar `[CLS]` perturbation bounds under weight variations.

## Main declarations

- `Papers.«arxiv-2410.11500».rademacher_generalization_bound_of_measurable`
- `Papers.«arxiv-2410.11500».rademacher_generalization_bound_of_separable`
- `Papers.«arxiv-2410.11500».rademacher_loss_generalization_bound`
- `Papers.«arxiv-2410.11500».rademacher_loss_generalization_bound_of_separable`
- `Papers.«arxiv-2410.11500».softmax_frobenius_lipschitz`
- `Papers.«arxiv-2410.11500».softmax_bilinear_qk_sensitivity`
- `Papers.«arxiv-2410.11500».attention_value_sensitivity`
- `Papers.«arxiv-2410.11500».attention_head_sensitivity`
- `Papers.«arxiv-2410.11500».abs_mulVec_sub_le_rowL1LInfNorm`
- `Papers.«arxiv-2410.11500».abs_transpose_mulVec_softmax_sub_le`
- `Papers.«arxiv-2410.11500».clsRepresentation_eq_attentionHeadMatrix_row`
- `Papers.«arxiv-2410.11500».cls_scalar_output_sensitivity`
- `Papers.«arxiv-2410.11500».cls_scalar_output_sensitivity_opNorm`

## Source correspondence

- `IT2026_Transformerv6.tex`:
  - Section II-B (Eq. 3, lines 184–197): `rademacher_generalization_bound_of_measurable`,
    `rademacher_generalization_bound_of_separable`, `rademacher_loss_generalization_bound`,
    `rademacher_loss_generalization_bound_of_separable`.
  - Section II-D & Section IV (lines 242–246 & 1280–1289):
    `Papers.«arxiv-2410.11500».clsRepresentation_eq_attentionHeadMatrix_row`.
  - Section IV (Eqs. 36–40, lines 1272–1410): `softmax_frobenius_lipschitz`,
    `softmax_bilinear_qk_sensitivity`, `attention_value_sensitivity`, `attention_head_sensitivity`,
    `abs_mulVec_sub_le_rowL1LInfNorm`, `abs_transpose_mulVec_softmax_sub_le`,
    `cls_scalar_output_sensitivity`, `cls_scalar_output_sensitivity_opNorm`.

## Formalization Notes

See `Papers/arxiv-2410.11500/README.md` (`## Formalization Notes`) for compiled-source
discrepancies documented with counterexamples and sharp repaired statements (`thm:main1`,
`lem:aux2`, `lem:aux2b`, `lem:small-epsilon-rank-entropyb`, and `thm:main` / `cor:18` /
`cor:18b`).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2410_11500

/-! ### 1. PAC Rademacher Generalization Bound -/

section PACGeneralization

private lemma continuous_finset_sum_aux {ι X : Type*} [TopologicalSpace X]
    (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma expect_fin_units_classical {n : ℕ} (f : (Fin n → ℤˣ) → ℝ) :
    (let _ := Classical.decEq (Fin n); 𝔼 ε : Fin n → ℤˣ, f ε) = 𝔼 ε : Fin n → ℤˣ, f ε :=
  congrArg (fun s : Finset (Fin n → ℤˣ) ↦ s.expect f) (by ext; simp)

private lemma abs_sSup_image_sub_le {α : Type*} {s : Set α} (hs : s.Nonempty)
    {g₁ g₂ : α → ℝ} {M α_bd : ℝ} (hM₁ : ∀ x ∈ s, g₁ x ≤ M) (hM₂ : ∀ x ∈ s, g₂ x ≤ M)
    (hdiff : ∀ x ∈ s, |g₁ x - g₂ x| ≤ α_bd) :
    |sSup (g₁ '' s) - sSup (g₂ '' s)| ≤ α_bd := by
  have hb₁ : BddAbove (g₁ '' s) := ⟨M, fun _ ⟨x, hx, h⟩ ↦ h ▸ hM₁ x hx⟩
  have hb₂ : BddAbove (g₂ '' s) := ⟨M, fun _ ⟨x, hx, h⟩ ↦ h ▸ hM₂ x hx⟩
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · refine sub_le_iff_le_add.mpr (csSup_le (hs.image g₁) ?_)
    rintro _ ⟨x, hx, rfl⟩
    linarith [le_csSup hb₂ (mem_image_of_mem g₂ hx), (abs_sub_le_iff.mp (hdiff x hx)).1]
  · refine sub_le_iff_le_add.mpr (csSup_le (hs.image g₂) ?_)
    rintro _ ⟨x, hx, rfl⟩
    linarith [le_csSup hb₁ (mem_image_of_mem g₁ hx), (abs_sub_le_iff.mp (hdiff x hx)).2]

private lemma sSup_abs_image_eq_max {α : Type*} {s : Set α} (hs : s.Nonempty)
    {g : α → ℝ} {M : ℝ} (hM : ∀ x ∈ s, |g x| ≤ M) :
    sSup ((fun x ↦ |g x|) '' s) = max (sSup (g '' s)) (sSup ((fun x ↦ -g x) '' s)) := by
  have hb_abs : BddAbove ((fun x ↦ |g x|) '' s) := ⟨M, fun _ ⟨x, hx, h⟩ ↦ h ▸ hM x hx⟩
  have hb_pos : BddAbove (g '' s) :=
    ⟨M, fun _ ⟨x, hx, h⟩ ↦ h ▸ (le_abs_self (g x)).trans (hM x hx)⟩
  have hb_neg : BddAbove ((fun x ↦ -g x) '' s) :=
    ⟨M, fun _ ⟨x, hx, h⟩ ↦ h ▸ (neg_le_abs (g x)).trans (hM x hx)⟩
  refine le_antisymm ?_ (max_le
    (csSup_le (hs.image g) fun _ ⟨x, hx, h⟩ ↦
      h ▸ (le_abs_self (g x)).trans (le_csSup hb_abs (mem_image_of_mem (fun x ↦ |g x|) hx)))
    (csSup_le (hs.image _) fun _ ⟨x, hx, h⟩ ↦
      h ▸ (neg_le_abs (g x)).trans (le_csSup hb_abs (mem_image_of_mem (fun x ↦ |g x|) hx))))
  refine csSup_le (hs.image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  dsimp only
  rcases le_total 0 (g x) with hgx | hgx
  · rw [abs_of_nonneg hgx]
    exact (le_csSup hb_pos (mem_image_of_mem g hx)).trans (le_max_left _ _)
  · rw [abs_of_nonpos hgx]
    exact (le_csSup hb_neg (mem_image_of_mem (fun x ↦ -g x) hx)).trans (le_max_right _ _)

private lemma integrable_sSup_image_of_bdd {Ω α : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] {s : Set α} (hs : s.Nonempty) {g : α → Ω → ℝ} {B : ℝ}
    (hmeas : Measurable (fun ω ↦ sSup ((fun a ↦ g a ω) '' s)))
    (hbdd : ∀ a ∈ s, ∀ ω : Ω, |g a ω| ≤ B) :
    Integrable (fun ω ↦ sSup ((fun a ↦ g a ω) '' s)) ν := by
  refine Integrable.of_bound hmeas.aestronglyMeasurable B (ae_of_all ν fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  obtain ⟨a₀, ha₀⟩ := hs
  have hb : BddAbove ((fun a ↦ g a ω) '' s) :=
    ⟨B, fun _ ⟨a, ha, h⟩ ↦ h ▸ (le_abs_self _).trans (hbdd a ha ω)⟩
  refine abs_le.mpr ⟨?_, csSup_le ⟨g a₀ ω, a₀, ha₀, rfl⟩ fun _ ⟨a, ha, h⟩ ↦
    h ▸ (le_abs_self _).trans (hbdd a ha ω)⟩
  linarith [(abs_le.mp (hbdd a₀ ha₀ ω)).1, le_csSup hb (mem_image_of_mem (fun a ↦ g a ω) ha₀)]

private lemma rad_mean_update_sub_le {Z : Type*} {n : ℕ} (hn : 0 < n) (ε : Fin n → ℤˣ)
    (f : Z → ℝ) {c : ℝ} (hf : ∀ z, |f z| ≤ c) (S : Fin n → Z) (i₀ : Fin n) (z : Z) :
    |((n : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * f (Function.update S i₀ z i)) -
      ((n : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * f (S i))| ≤ 2 * c / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.mpr hn_pos)]
  have hsum_eq : ∑ i : Fin n, (((ε i : ℤ) : ℝ) * f (Function.update S i₀ z i) -
      ((ε i : ℤ) : ℝ) * f (S i)) = ((ε i₀ : ℤ) : ℝ) * (f z - f (S i₀)) := by
    rw [Finset.sum_eq_single i₀]
    · simp [mul_sub]
    · intro i _ hi; simp [hi]
    · intro hi; exact False.elim (hi (Finset.mem_univ i₀))
  rw [hsum_eq, div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hn_pos.le)
  have hdiff : |f z - f (S i₀)| ≤ 2 * c := by
    linarith [abs_sub (f z) (f (S i₀)), hf z, hf (S i₀)]
  rcases Int.units_eq_one_or (ε i₀) with hε | hε <;>
    simpa [hε, abs_sub_comm] using hdiff

private lemma measureReal_mcdiarmid_one_sided {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n) {c δ : ℝ} (hc : 0 < c)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (F : (Fin n → Z) → ℝ) (hF_meas : Measurable F)
    (hF_osc : ∀ (S : Fin n → Z) (i : Fin n) (z : Z),
      |F (Function.update S i z) - F S| ≤ 2 * c / (n : ℝ)) :
    (Measure.pi fun _ : Fin n ↦ μ).real
      {S : Fin n → Z |
        c * Real.sqrt (2 * Real.log (4 / δ) / (n : ℝ)) ≤
          F S - ∫ S', F S' ∂Measure.pi (fun _ : Fin n ↦ μ)} ≤ δ / 4 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsubG := TauCeti.Probability.hasSubgaussianMGF_of_bounded_differences_fin
    (fun _ ↦ μ) F hF_meas (2 * c / (n : ℝ)) hF_osc
  let t : ℝ := c * Real.sqrt (2 * Real.log (4 / δ) / (n : ℝ))
  have hlog_nn : 0 ≤ Real.log (4 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr (by linarith))
  have ht_nn : 0 ≤ t := mul_nonneg hc.le (Real.sqrt_nonneg _)
  let v : ℝ≥0 := (n : ℝ≥0) * ((2 * c / (n : ℝ)).toNNReal / 2) ^ 2
  have hv_coe : (v : ℝ) = c ^ 2 / (n : ℝ) := by
    have hnn : 0 ≤ 2 * c / (n : ℝ) := by positivity
    simp only [v, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_div,
      NNReal.coe_ofNat, Real.coe_toNNReal _ hnn]
    field_simp [hn_pos.ne']
  have hexp_eq : Real.exp (-t ^ 2 / (2 * (v : ℝ))) = δ / 4 := by
    have harg : -t ^ 2 / (2 * (v : ℝ)) = -Real.log (4 / δ) := by
      dsimp only [t]
      rw [hv_coe, mul_pow, Real.sq_sqrt (div_nonneg (mul_nonneg zero_le_two hlog_nn) hn_pos.le)]
      field_simp [hn_pos.ne', hc.ne']
    rw [harg, Real.exp_neg, Real.exp_log (div_pos (by norm_num) hδ0)]
    field_simp [hδ0.ne']
  exact (hsubG.measure_ge_le ht_nn).trans_eq hexp_eq

private def coordSwapSample {Z : Type*} {n : ℕ} (ε : Fin n → ℤˣ)
    (p : (Fin n → Z) × (Fin n → Z)) : (Fin n → Z) × (Fin n → Z) :=
  (fun i ↦ if ε i = 1 then p.1 i else p.2 i, fun i ↦ if ε i = 1 then p.2 i else p.1 i)

private lemma measurePreserving_coordSwapSample {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) [IsProbabilityMeasure μ] {n : ℕ} (ε : Fin n → ℤˣ) :
    MeasurePreserving (coordSwapSample (Z := Z) ε)
      ((Measure.pi fun _ : Fin n ↦ μ).prod (Measure.pi fun _ : Fin n ↦ μ))
      ((Measure.pi fun _ : Fin n ↦ μ).prod (Measure.pi fun _ : Fin n ↦ μ)) := by
  let e1 := MeasurableEquiv.arrowProdEquivProdArrow Z Z (Fin n)
  let f (i : Fin n) : Z × Z → Z × Z := if ε i = 1 then id else Prod.swap
  have mp_f : ∀ i : Fin n, MeasurePreserving (f i) (μ.prod μ) (μ.prod μ) := fun i ↦ by
    by_cases h : ε i = 1 <;> simp [f, h, MeasurePreserving.id, Measure.measurePreserving_swap]
  have mp2 := measurePreserving_arrowProdEquivProdArrow Z Z (Fin n) (fun _ ↦ μ) (fun _ ↦ μ)
  rw [← show (e1 ∘ (fun (z : Fin n → Z × Z) i ↦ f i (z i)) ∘ e1.symm) = coordSwapSample ε by
    ext p i <;> by_cases h : ε i = 1 <;> simp [e1, f, coordSwapSample, h,
      MeasurableEquiv.arrowProdEquivProdArrow, Equiv.arrowProdEquivProdArrow]]
  exact mp2.comp ((measurePreserving_pi _ _ mp_f).comp mp2.symm)

private lemma integral_empiricalMean_pi {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n)
    {f : Z → ℝ} (hf : Measurable f) {c : ℝ} (hbdd : ∀ z : Z, |f z| ≤ c) :
    ∫ S : Fin n → Z, ((n : ℝ)⁻¹ * ∑ i : Fin n, f (S i)) ∂Measure.pi (fun _ : Fin n ↦ μ) =
      ∫ z, f z ∂μ := by
  let πμ : Measure (Fin n → Z) := Measure.pi fun _ : Fin n ↦ μ
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hMP : ∀ i : Fin n, MeasurePreserving (fun S : Fin n → Z ↦ S i) πμ μ := fun i ↦
    measurePreserving_eval (fun _ : Fin n ↦ μ) i
  have hint_f : Integrable f μ := Integrable.of_bound hf.aestronglyMeasurable c
    (ae_of_all μ fun z ↦ (Real.norm_eq_abs _).trans_le (hbdd z))
  have hcoord : ∀ i : Fin n, ∫ S : Fin n → Z, f (S i) ∂πμ = ∫ z, f z ∂μ := fun i ↦ by
    have heq := integral_map (measurable_pi_apply i).aemeasurable
      (by rw [(hMP i).map_eq]; exact hint_f.aestronglyMeasurable)
    rw [(hMP i).map_eq] at heq; exact heq.symm
  have hsum : ∫ S : Fin n → Z, (∑ i : Fin n, f (S i)) ∂πμ = (n : ℝ) * ∫ z, f z ∂μ := by
    rw [integral_finsetSum Finset.univ (f := fun (i : Fin n) (S : Fin n → Z) ↦ f (S i))
      (fun i _ ↦ (hMP i).integrable_comp_of_integrable hint_f)]
    simp only [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [integral_const_mul, hsum, inv_mul_cancel_left₀ hn_pos.ne']

private lemma sSup_image_eq_zero_of_eq_zero {α : Type*} {s : Set α} (hs : s.Nonempty)
    (g : α → ℝ) (hg : ∀ x ∈ s, g x = 0) : sSup (g '' s) = 0 := by
  obtain ⟨x₀, hx₀⟩ := hs
  have himg : g '' s = {0} := by
    ext y; simp only [mem_image, mem_singleton_iff]
    exact ⟨by rintro ⟨x, hx, rfl⟩; exact hg x hx, by rintro rfl; exact ⟨x₀, hx₀, hg x₀ hx₀⟩⟩
  rw [himg, csSup_singleton]

private lemma abs_rad_mean_le {Z : Type*} {n : ℕ} (hn : 0 < n) (ε : Fin n → ℤˣ)
    (f : Z → ℝ) {c : ℝ} (hf : ∀ z : Z, |f z| ≤ c) (S : Fin n → Z) :
    |(n : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * f (S i)| ≤ c := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [abs_mul, abs_of_pos (inv_pos.mpr hn_pos)]
  calc (n : ℝ)⁻¹ * |∑ i : Fin n, ((ε i : ℤ) : ℝ) * f (S i)|
      ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, |((ε i : ℤ) : ℝ) * f (S i)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hn_pos.le)
    _ ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, c := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun i _ ↦ by
          rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h, hf (S i)])
        (inv_nonneg.mpr hn_pos.le)
    _ = c := by simp [hn_pos.ne']

/-- **PAC Rademacher generalization bound for measurable classes**: with probability at least
$1 - \delta$ over an i.i.d.\ sample $S \sim \mu^n$, the uniform empirical-to-population deviation
$\sup_{f \in \mathcal{F}} |\mathbb{E}_\mu[f] - \hat{\mathbb{E}}_S(f)|$ is bounded above by
$2 \mathcal{R}_n(\mathcal{F}, S) + 4 c \sqrt{2 \log(4/\delta) / n}$. -/
theorem rademacher_generalization_bound_of_measurable
    {Z : Type*} [MeasurableSpace Z] (μ : Measure Z) [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 0 < n) {c δ : ℝ} (hc : 0 ≤ c) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (ℱ : Set (Z → ℝ)) (hℱ_ne : ℱ.Nonempty)
    (hℱ_meas : ∀ f ∈ ℱ, Measurable f)
    (hℱ_bdd : ∀ f ∈ ℱ, ∀ z : Z, |f z| ≤ c)
    (h_pos_meas : Measurable (fun S : Fin n → Z ↦
      sSup ((fun f : Z → ℝ ↦ (∫ z, f z ∂μ) - (n : ℝ)⁻¹ * ∑ i : Fin n, f (S i)) '' ℱ)))
    (h_neg_meas : Measurable (fun S : Fin n → Z ↦
      sSup ((fun f : Z → ℝ ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f (S i) - ∫ z, f z ∂μ) '' ℱ)))
    (h_sym_meas : Measurable (fun p : (Fin n → Z) × (Fin n → Z) ↦
      sSup ((fun f : Z → ℝ ↦
        (n : ℝ)⁻¹ * ∑ i : Fin n, f (p.2 i) - (n : ℝ)⁻¹ * ∑ i : Fin n, f (p.1 i)) '' ℱ)))
    (h_rad_meas : ∀ ε : Fin n → ℤˣ, Measurable (fun S : Fin n → Z ↦
      sSup ((fun f : Z → ℝ ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * f (S i)) '' ℱ))) :
    (Measure.pi (fun _ : Fin n ↦ μ)).real
      {S : Fin n → Z |
        2 * paperEmpiricalRademacher ℱ S +
          4 * c * Real.sqrt (2 * Real.log (4 / δ) / (n : ℝ)) <
        sSup ((fun f : Z → ℝ ↦
          |(∫ z, f z ∂μ) - (n : ℝ)⁻¹ * ∑ i : Fin n, f (S i)|) '' ℱ)} ≤ δ := by
  let πμ : Measure (Fin n → Z) := Measure.pi fun _ : Fin n ↦ μ
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · have hf0 : ∀ f ∈ ℱ, ∀ z : Z, f z = 0 := fun f hf z ↦ abs_nonpos_iff.mp (hℱ_bdd f hf z)
    have hemp : {S : Fin n → Z |
        2 * paperEmpiricalRademacher ℱ S +
          4 * 0 * Real.sqrt (2 * Real.log (4 / δ) / (n : ℝ)) <
        sSup ((fun f : Z → ℝ ↦
          |(∫ z, f z ∂μ) - (n : ℝ)⁻¹ * ∑ i : Fin n, f (S i)|) '' ℱ)} = ∅ := by
      ext S
      have hrad : paperEmpiricalRademacher ℱ S = 0 := by
        rw [paperEmpiricalRademacher_def, ProbabilityTheory.empiricalRademacherComplexity_def,
          expect_fin_units_classical]
        refine (Finset.expect_congr rfl fun ε _ ↦ sSup_image_eq_zero_of_eq_zero hℱ_ne _
          fun f hf ↦ by simp [hf0 f hf]).trans (Finset.expect_const Finset.univ_nonempty (0 : ℝ))
      have hsup : sSup ((fun f : Z → ℝ ↦
          |(∫ z, f z ∂μ) - (n : ℝ)⁻¹ * ∑ i : Fin n, f (S i)|) '' ℱ) = 0 :=
        sSup_image_eq_zero_of_eq_zero hℱ_ne _ fun f hf ↦ by simp [hf0 f hf]
      simp [hrad, hsup]
    rw [hemp, measureReal_empty]; exact hδ0.le
  · let supPos : (Fin n → Z) → ℝ := fun S ↦
      sSup ((fun f : Z → ℝ ↦ (∫ z, f z ∂μ) - (n : ℝ)⁻¹ * ∑ i : Fin n, f (S i)) '' ℱ)
    let supNeg : (Fin n → Z) → ℝ := fun S ↦
      sSup ((fun f : Z → ℝ ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f (S i) - ∫ z, f z ∂μ) '' ℱ)
    let supSym : (Fin n → Z) × (Fin n → Z) → ℝ := fun p ↦
      sSup ((fun f : Z → ℝ ↦
        (n : ℝ)⁻¹ * ∑ i : Fin n, f (p.2 i) - (n : ℝ)⁻¹ * ∑ i : Fin n, f (p.1 i)) '' ℱ)
    let radTerm : (Fin n → ℤˣ) → (Fin n → Z) → ℝ := fun ε S ↦
      sSup ((fun f : Z → ℝ ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * f (S i)) '' ℱ)
    have hmean_bd : ∀ f ∈ ℱ, ∀ S : Fin n → Z, |(n : ℝ)⁻¹ * ∑ i : Fin n, f (S i)| ≤ c :=
      fun f hf S ↦ by simpa using abs_rad_mean_le hn (fun _ ↦ 1) f (hℱ_bdd f hf) S
    have hint_bd : ∀ f ∈ ℱ, |∫ z, f z ∂μ| ≤ c := fun f hf ↦ by
      have hint_f := Integrable.of_bound (hℱ_meas f hf).aestronglyMeasurable c
        (ae_of_all μ fun z ↦ (Real.norm_eq_abs _).trans_le (hℱ_bdd f hf z))
      calc |∫ z, f z ∂μ|
          ≤ ∫ z, |f z| ∂μ := by simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm f
        _ ≤ ∫ _z : Z, c ∂μ := integral_mono hint_f.abs (integrable_const c) (hℱ_bdd f hf)
        _ = c := by simp
    have hdev_bd : ∀ f ∈ ℱ, ∀ S : Fin n → Z,
        |(∫ z, f z ∂μ) - (n : ℝ)⁻¹ * ∑ i : Fin n, f (S i)| ≤ 2 * c := fun f hf S ↦ by
      linarith [abs_sub (∫ z, f z ∂μ) ((n : ℝ)⁻¹ * ∑ i : Fin n, f (S i)),
        hint_bd f hf, hmean_bd f hf S]
    have hosc_one : ∀ (f : Z → ℝ) (hf : f ∈ ℱ) (S : Fin n → Z) (i₀ : Fin n) (z : Z),
        |((n : ℝ)⁻¹ * ∑ i : Fin n, f (Function.update S i₀ z i)) -
          ((n : ℝ)⁻¹ * ∑ i : Fin n, f (S i))| ≤ 2 * c / (n : ℝ) := fun f hf S i₀ z ↦ by
      simpa using rad_mean_update_sub_le hn (fun _ ↦ 1) f (hℱ_bdd f hf) S i₀ z
    have hpos_osc : ∀ (S : Fin n → Z) (i₀ : Fin n) (z : Z),
        |supPos (Function.update S i₀ z) - supPos S| ≤ 2 * c / (n : ℝ) := fun S i₀ z ↦
      abs_sSup_image_sub_le hℱ_ne (M := 2 * c)
        (fun f hf ↦ (le_abs_self _).trans (hdev_bd f hf _))
        (fun f hf ↦ (le_abs_self _).trans (hdev_bd f hf _)) fun f hf ↦ by
          have hsub : ((∫ w, f w ∂μ) - (n : ℝ)⁻¹ * ∑ i, f (Function.update S i₀ z i)) -
              ((∫ w, f w ∂μ) - (n : ℝ)⁻¹ * ∑ i, f (S i)) =
              -((n : ℝ)⁻¹ * ∑ i, f (Function.update S i₀ z i) - (n : ℝ)⁻¹ * ∑ i, f (S i)) := by ring
          rw [hsub, abs_neg]; exact hosc_one f hf S i₀ z
    have hneg_osc : ∀ (S : Fin n → Z) (i₀ : Fin n) (z : Z),
        |supNeg (Function.update S i₀ z) - supNeg S| ≤ 2 * c / (n : ℝ) := fun S i₀ z ↦
      abs_sSup_image_sub_le hℱ_ne (M := 2 * c)
        (fun f hf ↦ (le_abs_self _).trans (by simpa [abs_sub_comm] using hdev_bd f hf _))
        (fun f hf ↦ (le_abs_self _).trans (by simpa [abs_sub_comm] using hdev_bd f hf _))
        fun f hf ↦ by
          have hsub : (((n : ℝ)⁻¹ * ∑ i, f (Function.update S i₀ z i)) - ∫ w, f w ∂μ) -
              (((n : ℝ)⁻¹ * ∑ i, f (S i)) - ∫ w, f w ∂μ) =
              (n : ℝ)⁻¹ * ∑ i, f (Function.update S i₀ z i) - (n : ℝ)⁻¹ * ∑ i, f (S i) := by ring
          rw [hsub]; exact hosc_one f hf S i₀ z
    have hrad_eq_avg : ∀ S : Fin n → Z,
        paperEmpiricalRademacher ℱ S =
          (Fintype.card (Fin n → ℤˣ) : ℝ)⁻¹ * ∑ ε : Fin n → ℤˣ, radTerm ε S := fun S ↦ by
      rw [paperEmpiricalRademacher_def, ProbabilityTheory.empiricalRademacherComplexity_def,
        expect_fin_units_classical, Fintype.expect_eq_sum_div_card, div_eq_inv_mul]
      simp_rw [Fintype.card_fin]; rfl
    have hrad_meas_avg : Measurable (fun S : Fin n → Z ↦ paperEmpiricalRademacher ℱ S) := by
      rw [show (fun S : Fin n → Z ↦ paperEmpiricalRademacher ℱ S) =
          fun S ↦ (Fintype.card (Fin n → ℤˣ) : ℝ)⁻¹ * ∑ ε : Fin n → ℤˣ, radTerm ε S from
        funext hrad_eq_avg]
      exact (Finset.measurable_sum Finset.univ fun ε _ ↦ h_rad_meas ε).const_mul _
    have hrad_osc : ∀ (S : Fin n → Z) (i₀ : Fin n) (z : Z),
        |(-paperEmpiricalRademacher ℱ (Function.update S i₀ z)) -
          (-paperEmpiricalRademacher ℱ S)| ≤ 2 * c / (n : ℝ) := fun S i₀ z ↦ by
      rw [neg_sub_neg, abs_sub_comm, hrad_eq_avg, hrad_eq_avg, ← mul_sub,
        ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.mpr (by positivity))]
      have hcard_pos : (0 : ℝ) < Fintype.card (Fin n → ℤˣ) := by positivity
      calc (Fintype.card (Fin n → ℤˣ) : ℝ)⁻¹ *
            |∑ ε : Fin n → ℤˣ, (radTerm ε (Function.update S i₀ z) - radTerm ε S)|
          ≤ (Fintype.card (Fin n → ℤˣ) : ℝ)⁻¹ *
            ∑ ε : Fin n → ℤˣ, |radTerm ε (Function.update S i₀ z) - radTerm ε S| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hcard_pos.le)
        _ ≤ (Fintype.card (Fin n → ℤˣ) : ℝ)⁻¹ * ∑ _ε : Fin n → ℤˣ, (2 * c / (n : ℝ)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ε _ ↦
              abs_sSup_image_sub_le hℱ_ne (M := c)
                (fun f hf ↦ (le_abs_self _).trans (abs_rad_mean_le hn ε f (hℱ_bdd f hf) _))
                (fun f hf ↦ (le_abs_self _).trans (abs_rad_mean_le hn ε f (hℱ_bdd f hf) _))
                (fun f hf ↦ rad_mean_update_sub_le hn ε f (hℱ_bdd f hf) S i₀ z))
              (inv_nonneg.mpr hcard_pos.le)
        _ = 2 * c / (n : ℝ) := by simp
    have hsym_bd : ∀ f ∈ ℱ, ∀ p : (Fin n → Z) × (Fin n → Z),
        |(n : ℝ)⁻¹ * ∑ i : Fin n, f (p.2 i) - (n : ℝ)⁻¹ * ∑ i : Fin n, f (p.1 i)| ≤ 2 * c :=
      fun f hf p ↦ (abs_sub _ _).trans (by linarith [hmean_bd f hf p.2, hmean_bd f hf p.1])
    have hsym_int := integrable_sSup_image_of_bdd (πμ.prod πμ) hℱ_ne h_sym_meas hsym_bd
    have hrad_term_int : ∀ ε : Fin n → ℤˣ, Integrable (radTerm ε) πμ := fun ε ↦
      integrable_sSup_image_of_bdd πμ hℱ_ne (h_rad_meas ε)
        (fun f hf S ↦ abs_rad_mean_le hn ε f (hℱ_bdd f hf) S)
    have hmean_int : ∀ f ∈ ℱ,
        Integrable (fun S' : Fin n → Z ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f (S' i)) πμ :=
      fun f hf ↦ Integrable.of_bound
        ((Finset.measurable_sum Finset.univ fun i _ ↦
          (hℱ_meas f hf).comp (measurable_pi_apply i)).const_mul _).aestronglyMeasurable
        c (ae_of_all _ fun S' ↦ (Real.norm_eq_abs _).trans_le (hmean_bd f hf S'))
    have hsym_le_rad : ∫ p, supSym p ∂(πμ.prod πμ) ≤ 2 * ∫ S, paperEmpiricalRademacher ℱ S ∂πμ := by
      have hswap_le : ∀ ε : Fin n → ℤˣ,
          ∫ p, supSym p ∂(πμ.prod πμ) ≤
            ∫ S', radTerm ε S' ∂πμ + ∫ S, radTerm (-ε) S ∂πμ := fun ε ↦ by
        have hmp := measurePreserving_coordSwapSample μ ε
        have hi1 := (hrad_term_int ε).comp_snd πμ
        have hi2 := (hrad_term_int (-ε)).comp_fst πμ
        have hint_map := integral_map hmp.measurable.aemeasurable
          (by rw [hmp.map_eq]; exact hsym_int.aestronglyMeasurable)
        rw [hmp.map_eq] at hint_map
        calc ∫ p, supSym p ∂(πμ.prod πμ)
            = ∫ p, supSym (coordSwapSample ε p) ∂(πμ.prod πμ) := hint_map
          _ ≤ ∫ p, (radTerm ε p.2 + radTerm (-ε) p.1) ∂(πμ.prod πμ) :=
              integral_mono (hmp.integrable_comp_of_integrable hsym_int) (hi1.add hi2)
                fun p ↦ csSup_le (hℱ_ne.image _) ?_
          _ = ∫ S', radTerm ε S' ∂πμ + ∫ S, radTerm (-ε) S ∂πμ := by
              rw [integral_add hi1 hi2, integral_prod_symm _ hi1, integral_prod _ hi2]
              simp [probReal_univ]
        · rintro _ ⟨f, hf, rfl⟩; dsimp only
          have hsplit : (n : ℝ)⁻¹ * ∑ i : Fin n, f ((coordSwapSample ε p).2 i) -
              (n : ℝ)⁻¹ * ∑ i : Fin n, f ((coordSwapSample ε p).1 i) =
              ((n : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * f (p.2 i)) +
              ((n : ℝ)⁻¹ * ∑ i : Fin n, (((-ε) i : ℤ) : ℝ) * f (p.1 i)) := by
            rw [← mul_sub, ← mul_add, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
            congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
            rcases Int.units_eq_one_or (ε i) with h | h <;> simp [coordSwapSample, h] <;> ring
          rw [hsplit]
          exact add_le_add
            (le_csSup ⟨c, fun _ ⟨g, hg, h⟩ ↦ h ▸ (le_abs_self _).trans
              (abs_rad_mean_le hn ε g (hℱ_bdd g hg) p.2)⟩ (mem_image_of_mem _ hf))
            (le_csSup ⟨c, fun _ ⟨g, hg, h⟩ ↦ h ▸ (le_abs_self _).trans
              (abs_rad_mean_le hn (-ε) g (hℱ_bdd g hg) p.1)⟩ (mem_image_of_mem _ hf))
      have havg := Finset.le_expect Finset.univ_nonempty fun ε (_ : ε ∈ Finset.univ) ↦ hswap_le ε
      have hneg : (𝔼 ε : Fin n → ℤˣ, ∫ S, radTerm (-ε) S ∂πμ) =
          𝔼 ε : Fin n → ℤˣ, ∫ S, radTerm ε S ∂πμ :=
        Fintype.expect_equiv (Equiv.neg (Fin n → ℤˣ)) _ _ fun _ ↦ rfl
      have hexp_int : (𝔼 ε : Fin n → ℤˣ, ∫ S, radTerm ε S ∂πμ) =
          ∫ S, paperEmpiricalRademacher ℱ S ∂πμ := by
        simp_rw [hrad_eq_avg, Fintype.expect_eq_sum_div_card, div_eq_inv_mul]
        rw [← integral_finsetSum Finset.univ (fun ε _ ↦ hrad_term_int ε), integral_const_mul]
      rw [Finset.expect_add_distrib, hneg, hexp_int] at havg; linarith
    have hE_pos : ∫ S, supPos S ∂πμ ≤ 2 * ∫ S, paperEmpiricalRademacher ℱ S ∂πμ := by
      have hsec : ∀ S, Integrable (fun S' ↦ supSym (S, S')) πμ := fun S ↦
        integrable_sSup_image_of_bdd πμ hℱ_ne
          (h_sym_meas.comp (measurable_const.prodMk measurable_id))
          (fun f hf S' ↦ hsym_bd f hf (S, S'))
      have hj : ∀ S, supPos S ≤ ∫ S', supSym (S, S') ∂πμ := fun S ↦ csSup_le (hℱ_ne.image _)
        (by
          rintro _ ⟨f, hf, rfl⟩; dsimp only
          have heq_f : (∫ z, f z ∂μ) - (n : ℝ)⁻¹ * ∑ i : Fin n, f (S i) =
              ∫ S', ((n : ℝ)⁻¹ * ∑ i : Fin n, f (S' i) - (n : ℝ)⁻¹ * ∑ i : Fin n, f (S i)) ∂πμ := by
            rw [integral_sub (hmean_int f hf) (integrable_const _),
              integral_empiricalMean_pi μ hn (hℱ_meas f hf) (hℱ_bdd f hf),
              integral_const, probReal_univ, one_smul]
          rw [heq_f]
          exact integral_mono ((hmean_int f hf).sub (integrable_const _)) (hsec S) fun S' ↦
            le_csSup ⟨2 * c, fun _ ⟨g, hg, h⟩ ↦ h ▸ (le_abs_self _).trans (hsym_bd g hg (S, S'))⟩
              (mem_image_of_mem _ hf))
      exact (integral_mono (integrable_sSup_image_of_bdd πμ hℱ_ne h_pos_meas hdev_bd)
        hsym_int.integral_prod_left hj).trans
        ((integral_prod supSym hsym_int).symm.trans_le hsym_le_rad)
    have hE_neg : ∫ S, supNeg S ∂πμ ≤ 2 * ∫ S, paperEmpiricalRademacher ℱ S ∂πμ := by
      have hswap_mp := Measure.measurePreserving_swap (μ := πμ) (ν := πμ)
      have hswap_int : Integrable (fun p : (Fin n → Z) × (Fin n → Z) ↦ supSym (p.2, p.1))
          (πμ.prod πμ) := hswap_mp.integrable_comp_of_integrable hsym_int
      have hsec : ∀ S, Integrable (fun S' ↦ supSym (S', S)) πμ := fun S ↦
        integrable_sSup_image_of_bdd πμ hℱ_ne
          (h_sym_meas.comp (measurable_id.prodMk measurable_const))
          (fun f hf S' ↦ hsym_bd f hf (S', S))
      have hj : ∀ S, supNeg S ≤ ∫ S', supSym (S', S) ∂πμ := fun S ↦ csSup_le (hℱ_ne.image _)
        (by
          rintro _ ⟨f, hf, rfl⟩; dsimp only
          have heq_f : (n : ℝ)⁻¹ * ∑ i : Fin n, f (S i) - ∫ z, f z ∂μ =
              ∫ S', ((n : ℝ)⁻¹ * ∑ i : Fin n, f (S i) - (n : ℝ)⁻¹ * ∑ i : Fin n, f (S' i)) ∂πμ := by
            rw [integral_sub (integrable_const _) (hmean_int f hf),
              integral_empiricalMean_pi μ hn (hℱ_meas f hf) (hℱ_bdd f hf),
              integral_const, probReal_univ, one_smul]
          rw [heq_f]
          exact integral_mono ((integrable_const _).sub (hmean_int f hf)) (hsec S) fun S' ↦
            le_csSup ⟨2 * c, fun _ ⟨g, hg, h⟩ ↦ h ▸ (le_abs_self _).trans (hsym_bd g hg (S', S))⟩
              (mem_image_of_mem _ hf))
      exact (integral_mono (integrable_sSup_image_of_bdd πμ hℱ_ne h_neg_meas
        (fun f hf S ↦ by simpa [abs_sub_comm] using hdev_bd f hf S))
        hswap_int.integral_prod_left hj).trans
        ((integral_prod_symm supSym hsym_int).symm.trans_le hsym_le_rad)
    let t : ℝ := c * Real.sqrt (2 * Real.log (4 / δ) / (n : ℝ))
    have ht_nn : 0 ≤ t := mul_nonneg hc_pos.le (Real.sqrt_nonneg _)
    let E₁ : Set (Fin n → Z) := {S | t ≤ supPos S - ∫ S', supPos S' ∂πμ}
    let E₂ : Set (Fin n → Z) := {S | t ≤ supNeg S - ∫ S', supNeg S' ∂πμ}
    let E₃ : Set (Fin n → Z) :=
      {S | t ≤ (-paperEmpiricalRademacher ℱ S) - ∫ S', (-paperEmpiricalRademacher ℱ S') ∂πμ}
    have hE₁ := measureReal_mcdiarmid_one_sided μ hn hc_pos hδ0 hδ1 supPos h_pos_meas hpos_osc
    have hE₂ := measureReal_mcdiarmid_one_sided μ hn hc_pos hδ0 hδ1 supNeg h_neg_meas hneg_osc
    have hE₃ := measureReal_mcdiarmid_one_sided μ hn hc_pos hδ0 hδ1
      (fun S ↦ -paperEmpiricalRademacher ℱ S) hrad_meas_avg.neg hrad_osc
    have hsub : {S : Fin n → Z |
        2 * paperEmpiricalRademacher ℱ S +
          4 * c * Real.sqrt (2 * Real.log (4 / δ) / (n : ℝ)) <
        sSup ((fun f : Z → ℝ ↦
          |(∫ z, f z ∂μ) - (n : ℝ)⁻¹ * ∑ i : Fin n, f (S i)|) '' ℱ)} ⊆ E₁ ∪ E₂ ∪ E₃ := by
      intro S hS; by_contra hnot
      have h1 : supPos S - ∫ S', supPos S' ∂πμ < t := lt_of_not_ge fun h ↦ hnot (Or.inl (Or.inl h))
      have h2 : supNeg S - ∫ S', supNeg S' ∂πμ < t := lt_of_not_ge fun h ↦ hnot (Or.inl (Or.inr h))
      have h3 : (-paperEmpiricalRademacher ℱ S) - ∫ S', (-paperEmpiricalRademacher ℱ S') ∂πμ < t :=
        lt_of_not_ge fun h ↦ hnot (Or.inr h)
      rw [integral_neg] at h3
      have habs_eq : sSup ((fun f : Z → ℝ ↦
          |(∫ z, f z ∂μ) - (n : ℝ)⁻¹ * ∑ i : Fin n, f (S i)|) '' ℱ) =
          max (supPos S) (supNeg S) := by
        simpa [supPos, supNeg, neg_sub] using
          sSup_abs_image_eq_max hℱ_ne (g := fun f : Z → ℝ ↦
            (∫ z, f z ∂μ) - (n : ℝ)⁻¹ * ∑ i : Fin n, f (S i)) (fun f hf ↦ hdev_bd f hf S)
      have hS_lt : 2 * paperEmpiricalRademacher ℱ S + 4 * t < max (supPos S) (supNeg S) := by
        rw [← habs_eq]; simpa [t, mul_assoc] using hS
      have hmax : max (supPos S) (supNeg S) < 2 * paperEmpiricalRademacher ℱ S + 3 * t :=
        max_lt (by linarith) (by linarith)
      linarith
    calc πμ.real {S : Fin n → Z |
            2 * paperEmpiricalRademacher ℱ S +
              4 * c * Real.sqrt (2 * Real.log (4 / δ) / (n : ℝ)) <
            sSup ((fun f : Z → ℝ ↦
              |(∫ z, f z ∂μ) - (n : ℝ)⁻¹ * ∑ i : Fin n, f (S i)|) '' ℱ)}
        ≤ πμ.real (E₁ ∪ E₂ ∪ E₃) := measureReal_mono hsub
      _ ≤ (πμ.real E₁ + πμ.real E₂) + πμ.real E₃ :=
          (measureReal_union_le (E₁ ∪ E₂) E₃).trans
            (add_le_add (measureReal_union_le E₁ E₂) le_rfl)
      _ ≤ (δ / 4 + δ / 4) + δ / 4 := add_le_add (add_le_add hE₁ hE₂) hE₃
      _ ≤ δ := by linarith

private lemma sSup_range_eq_sSup_image_dense {P : Type*} [TopologicalSpace P]
    {D : Set P} (hD_ne : D.Nonempty) (hD_dense : Dense D)
    {g : P → ℝ} (hg_cont : Continuous g) (hg_bdd : BddAbove (Set.range g)) :
    sSup (Set.range g) = sSup (g '' D) := by
  have hbD : BddAbove (g '' D) := hg_bdd.mono (Set.image_subset_range g D)
  obtain ⟨d₀, hd₀⟩ := hD_ne
  refine le_antisymm ?_
    (csSup_le_csSup hg_bdd ⟨g d₀, d₀, hd₀, rfl⟩ (Set.image_subset_range g D))
  refine csSup_le ⟨g d₀, d₀, rfl⟩ ?_
  rintro _ ⟨p, rfl⟩
  have hmem : g p ∈ closure (g '' D) :=
    image_closure_subset_closure_image hg_cont
      ⟨p, by rw [hD_dense.closure_eq]; exact Set.mem_univ p, rfl⟩
  have hsub : closure (g '' D) ⊆ Set.Iic (sSup (g '' D)) :=
    isClosed_Iic.closure_subset_iff.mpr fun _ ⟨d, hd, h⟩ ↦ h ▸ le_csSup hbD (mem_image_of_mem g hd)
  exact hsub hmem

private lemma measurable_sSup_range_of_dense {Ω P : Type*} [MeasurableSpace Ω]
    [TopologicalSpace P] {D : Set P} (hD_ne : D.Nonempty) (hD_cnt : D.Countable)
    (hD_dense : Dense D) (g : P → Ω → ℝ) (hg_cont : ∀ ω : Ω, Continuous (fun p : P ↦ g p ω))
    (hg_meas : ∀ p : P, Measurable (g p)) (hg_bdd : ∀ ω : Ω, ∃ M : ℝ, ∀ p : P, g p ω ≤ M) :
    Measurable (fun ω : Ω ↦ sSup (Set.range fun p : P ↦ g p ω)) := by
  have heq : (fun ω : Ω ↦ sSup (Set.range fun p : P ↦ g p ω)) =
      fun ω : Ω ↦ sSup ((fun p : P ↦ g p ω) '' D) := by
    ext ω; obtain ⟨M, hM⟩ := hg_bdd ω
    exact sSup_range_eq_sSup_image_dense hD_ne hD_dense (hg_cont ω)
      ⟨M, by rintro _ ⟨p, rfl⟩; exact hM p⟩
  rw [heq]; exact Measurable.sSup hD_cnt fun p _ ↦ hg_meas p

private lemma measurable_sSup_image_range_of_dense {Z Ω P : Type*} [MeasurableSpace Ω]
    [TopologicalSpace P] {D : Set P} (hD_ne : D.Nonempty) (hD_cnt : D.Countable)
    (hD_dense : Dense D) (φ : P → Z → ℝ) (G : (Z → ℝ) → Ω → ℝ)
    (hGc : ∀ ω : Ω, Continuous (fun p : P ↦ G (φ p) ω))
    (hGm : ∀ p : P, Measurable (fun ω : Ω ↦ G (φ p) ω))
    (hGb : ∀ ω : Ω, ∃ M : ℝ, ∀ p : P, G (φ p) ω ≤ M) :
    Measurable (fun ω : Ω ↦ sSup ((fun f : Z → ℝ ↦ G f ω) '' Set.range φ)) := by
  have heq : (fun ω : Ω ↦ sSup ((fun f : Z → ℝ ↦ G f ω) '' Set.range φ)) =
      fun ω : Ω ↦ sSup (Set.range fun p : P ↦ G (φ p) ω) := by
    ext ω; congr 1; ext y; simp [eq_comm]
  rw [heq]; exact measurable_sSup_range_of_dense hD_ne hD_cnt hD_dense _ hGc hGm hGb

/-- **PAC Rademacher generalization bound for separable continuous parameterizations**: when
$\mathcal{F} = \{\varphi(p, \cdot) : p \in P\}$ is parameterized continuously by a separable
space $P$, all four sample-supremum measurability conditions hold automatically. -/
theorem rademacher_generalization_bound_of_separable
    {Z P : Type*} [MeasurableSpace Z] [TopologicalSpace P]
    [TopologicalSpace.SeparableSpace P] [FirstCountableTopology P]
    (μ : Measure Z) [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 0 < n) {c δ : ℝ} (hc : 0 ≤ c) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (φ : P → Z → ℝ)
    (hφ_meas : ∀ p : P, Measurable (φ p))
    (hφ_cont : ∀ z : Z, Continuous (fun p : P ↦ φ p z))
    (hφ_bdd : ∀ p : P, ∀ z : Z, |φ p z| ≤ c) :
    (Measure.pi (fun _ : Fin n ↦ μ)).real
      {S : Fin n → Z |
        2 * paperEmpiricalRademacher (Set.range φ) S +
          4 * c * Real.sqrt (2 * Real.log (4 / δ) / (n : ℝ)) <
        sSup ((fun f : Z → ℝ ↦
          |(∫ z, f z ∂μ) - (n : ℝ)⁻¹ * ∑ i : Fin n, f (S i)|) '' Set.range φ)} ≤ δ := by
  rcases isEmpty_or_nonempty P with hP | hP
  · have hrange : Set.range φ = ∅ := Set.range_eq_empty φ
    have hemp : {S : Fin n → Z |
        2 * paperEmpiricalRademacher (Set.range φ) S +
          4 * c * Real.sqrt (2 * Real.log (4 / δ) / (n : ℝ)) <
        sSup ((fun f : Z → ℝ ↦
          |(∫ z, f z ∂μ) - (n : ℝ)⁻¹ * ∑ i : Fin n, f (S i)|) '' Set.range φ)} = ∅ := by
      ext S
      simp only [hrange, paperEmpiricalRademacher_def,
        ProbabilityTheory.empiricalRademacherComplexity_empty, Set.image_empty, Real.sSup_empty,
        Set.mem_ofPred_eq, mul_zero, zero_add]
      have hnn : 0 ≤ 4 * c * Real.sqrt (2 * Real.log (4 / δ) / (n : ℝ)) :=
        mul_nonneg (mul_nonneg (by norm_num) hc) (Real.sqrt_nonneg _)
      simpa using not_lt.mpr hnn
    rw [hemp, measureReal_empty]; exact hδ0.le
  · obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense P
    have hD_ne : D.Nonempty := hD_dense.nonempty
    have h_int_cont : Continuous (fun p : P ↦ ∫ z, φ p z ∂μ) :=
      MeasureTheory.continuous_of_dominated
        (fun p ↦ (hφ_meas p).aestronglyMeasurable)
        (fun p ↦ ae_of_all μ fun z ↦ (Real.norm_eq_abs _).trans_le (hφ_bdd p z))
        (integrable_const c) (ae_of_all μ hφ_cont)
    have hmean_bd : ∀ p : P, ∀ S : Fin n → Z, |(n : ℝ)⁻¹ * ∑ i : Fin n, φ p (S i)| ≤ c :=
      fun p S ↦ by simpa using abs_rad_mean_le hn (fun _ ↦ 1) (φ p) (hφ_bdd p) S
    have hint_bd : ∀ p : P, |∫ z, φ p z ∂μ| ≤ c := fun p ↦ by
      have hint_p := Integrable.of_bound (hφ_meas p).aestronglyMeasurable c
        (ae_of_all μ fun z ↦ (Real.norm_eq_abs _).trans_le (hφ_bdd p z))
      calc |∫ z, φ p z ∂μ|
          ≤ ∫ z, |φ p z| ∂μ := by
            simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (φ p)
        _ ≤ ∫ _z : Z, c ∂μ := integral_mono hint_p.abs (integrable_const c) (hφ_bdd p)
        _ = c := by simp
    let h_img_meas := fun (Ω : Type _) [MeasurableSpace Ω] ↦
      measurable_sSup_image_range_of_dense hD_ne hD_cnt hD_dense φ (Ω := Ω)
    have h_pos_meas := h_img_meas (Fin n → Z)
      (fun (f : Z → ℝ) (S : Fin n → Z) ↦ (∫ z, f z ∂μ) - (n : ℝ)⁻¹ * ∑ i : Fin n, f (S i))
      (fun S ↦ h_int_cont.sub
        ((continuous_finset_sum_aux Finset.univ fun i _ ↦ hφ_cont (S i)).const_mul _))
      (fun p ↦ measurable_const.sub ((Finset.measurable_sum Finset.univ fun i _ ↦
        (hφ_meas p).comp (measurable_pi_apply i)).const_mul _))
      (fun S ↦ ⟨2 * c, fun p ↦ (le_abs_self _).trans ((abs_sub _ _).trans
        (by linarith [hint_bd p, hmean_bd p S]))⟩)
    have h_neg_meas := h_img_meas (Fin n → Z)
      (fun (f : Z → ℝ) (S : Fin n → Z) ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f (S i) - ∫ z, f z ∂μ)
      (fun S ↦ ((continuous_finset_sum_aux Finset.univ fun i _ ↦ hφ_cont (S i)).const_mul _).sub
        h_int_cont)
      (fun p ↦ ((Finset.measurable_sum Finset.univ fun i _ ↦
        (hφ_meas p).comp (measurable_pi_apply i)).const_mul _).sub measurable_const)
      (fun S ↦ ⟨2 * c, fun p ↦ (le_abs_self _).trans ((abs_sub _ _).trans
        (by linarith [hint_bd p, hmean_bd p S]))⟩)
    have h_sym_meas := h_img_meas ((Fin n → Z) × (Fin n → Z))
      (fun (f : Z → ℝ) (q : (Fin n → Z) × (Fin n → Z)) ↦
        (n : ℝ)⁻¹ * ∑ i : Fin n, f (q.2 i) - (n : ℝ)⁻¹ * ∑ i : Fin n, f (q.1 i))
      (fun q ↦ ((continuous_finset_sum_aux Finset.univ fun i _ ↦ hφ_cont (q.2 i)).const_mul _).sub
        ((continuous_finset_sum_aux Finset.univ fun i _ ↦ hφ_cont (q.1 i)).const_mul _))
      (fun p ↦ ((Finset.measurable_sum Finset.univ fun i _ ↦
        (hφ_meas p).comp ((measurable_pi_apply i).comp measurable_snd)).const_mul _).sub
        ((Finset.measurable_sum Finset.univ fun i _ ↦
          (hφ_meas p).comp ((measurable_pi_apply i).comp measurable_fst)).const_mul _))
      (fun q ↦ ⟨2 * c, fun p ↦ (le_abs_self _).trans ((abs_sub _ _).trans
        (by linarith [hmean_bd p q.2, hmean_bd p q.1]))⟩)
    have h_rad_meas : ∀ ε : Fin n → ℤˣ, Measurable (fun S : Fin n → Z ↦
        sSup ((fun f : Z → ℝ ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * f (S i)) ''
          Set.range φ)) := fun ε ↦ h_img_meas (Fin n → Z)
      (fun (f : Z → ℝ) (S : Fin n → Z) ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * f (S i))
      (fun S ↦ (continuous_finset_sum_aux Finset.univ fun i _ ↦
        (hφ_cont (S i)).const_mul _).const_mul _)
      (fun p ↦ (Finset.measurable_sum Finset.univ fun i _ ↦
        ((hφ_meas p).comp (measurable_pi_apply i)).const_mul _).const_mul _)
      (fun S ↦ ⟨c, fun p ↦ (le_abs_self _).trans (abs_rad_mean_le hn ε (φ p) (hφ_bdd p) S)⟩)
    exact rademacher_generalization_bound_of_measurable μ hn hc hδ0 hδ1 (Set.range φ)
      (Set.range_nonempty φ) (by rintro _ ⟨p, rfl⟩; exact hφ_meas p)
      (by rintro _ ⟨p, rfl⟩ z; exact hφ_bdd p z)
      h_pos_meas h_neg_meas h_sym_meas h_rad_meas

/-- **PAC Rademacher generalization bound for loss compositions**: specialization of
`rademacher_generalization_bound_of_measurable` to the loss-composed hypothesis class
$\ell \circ \mathcal{H} = \{(x, y) \mapsto \ell(h(x), y) : h \in \mathcal{H}\}$. -/
theorem rademacher_loss_generalization_bound
    {X Y₁ Y₂ : Type*} [MeasurableSpace X] [MeasurableSpace Y₂]
    (𝒟 : Measure (X × Y₂)) [IsProbabilityMeasure 𝒟]
    {n : ℕ} (hn : 0 < n) {c δ : ℝ} (hc : 0 ≤ c) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (ℋ : Set (X → Y₁)) (hℋ_ne : ℋ.Nonempty) (ℓ : Y₁ → Y₂ → ℝ)
    (hℓℋ_meas : ∀ h ∈ ℋ, Measurable (fun p : X × Y₂ ↦ ℓ (h p.1) p.2))
    (hℓ_bdd : ∀ y₁ : Y₁, ∀ y₂ : Y₂, |ℓ y₁ y₂| ≤ c)
    (h_pos_meas : Measurable (fun S : Fin n → X × Y₂ ↦
      sSup ((fun h : X → Y₁ ↦
        (∫ p, ℓ (h p.1) p.2 ∂𝒟) - (n : ℝ)⁻¹ * ∑ i : Fin n, ℓ (h (S i).1) (S i).2) '' ℋ)))
    (h_neg_meas : Measurable (fun S : Fin n → X × Y₂ ↦
      sSup ((fun h : X → Y₁ ↦
        (n : ℝ)⁻¹ * ∑ i : Fin n, ℓ (h (S i).1) (S i).2 - ∫ p, ℓ (h p.1) p.2 ∂𝒟) '' ℋ)))
    (h_sym_meas : Measurable (fun q : (Fin n → X × Y₂) × (Fin n → X × Y₂) ↦
      sSup ((fun h : X → Y₁ ↦
        (n : ℝ)⁻¹ * ∑ i : Fin n, ℓ (h (q.2 i).1) (q.2 i).2 -
          (n : ℝ)⁻¹ * ∑ i : Fin n, ℓ (h (q.1 i).1) (q.1 i).2) '' ℋ)))
    (h_rad_meas : ∀ ε : Fin n → ℤˣ, Measurable (fun S : Fin n → X × Y₂ ↦
      sSup ((fun h : X → Y₁ ↦
        (n : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * ℓ (h (S i).1) (S i).2) '' ℋ))) :
    (Measure.pi (fun _ : Fin n ↦ 𝒟)).real
      {S : Fin n → X × Y₂ |
        2 * paperEmpiricalRademacher
            {f : X × Y₂ → ℝ | ∃ h ∈ ℋ, f = fun p ↦ ℓ (h p.1) p.2} S +
          4 * c * Real.sqrt (2 * Real.log (4 / δ) / (n : ℝ)) <
        sSup ((fun h : X → Y₁ ↦
          |(∫ p, ℓ (h p.1) p.2 ∂𝒟) -
            (n : ℝ)⁻¹ * ∑ i : Fin n, ℓ (h (S i).1) (S i).2|) '' ℋ)} ≤ δ := by
  let ℱ : Set (X × Y₂ → ℝ) := {f : X × Y₂ → ℝ | ∃ h ∈ ℋ, f = fun p ↦ ℓ (h p.1) p.2}
  have hℱ_eq : ℱ = (fun (h : X → Y₁) (p : X × Y₂) ↦ ℓ (h p.1) p.2) '' ℋ := by
    ext f; simp [ℱ, eq_comm]
  have himg_eq : ∀ S : Fin n → X × Y₂,
      ((fun f : X × Y₂ → ℝ ↦
        |(∫ p, f p ∂𝒟) - (n : ℝ)⁻¹ * ∑ i : Fin n, f (S i)|) '' ℱ) =
      ((fun h : X → Y₁ ↦
        |(∫ p, ℓ (h p.1) p.2 ∂𝒟) -
          (n : ℝ)⁻¹ * ∑ i : Fin n, ℓ (h (S i).1) (S i).2|) '' ℋ) := fun S ↦ by
    rw [hℱ_eq, ← Set.image_comp]; rfl
  have hbound := rademacher_generalization_bound_of_measurable 𝒟 hn hc hδ0 hδ1 ℱ
    (hℱ_eq ▸ hℋ_ne.image _) (by rintro _ ⟨h, hh, rfl⟩; exact hℓℋ_meas h hh)
    (by rintro _ ⟨h, _, rfl⟩ p; exact hℓ_bdd (h p.1) p.2)
    (by convert h_pos_meas using 2 with S; rw [hℱ_eq, ← Set.image_comp]; rfl)
    (by convert h_neg_meas using 2 with S; rw [hℱ_eq, ← Set.image_comp]; rfl)
    (by convert h_sym_meas using 2 with q; rw [hℱ_eq, ← Set.image_comp]; rfl)
    (fun ε ↦ by convert h_rad_meas ε using 2 with S; rw [hℱ_eq, ← Set.image_comp]; rfl)
  simpa only [himg_eq] using hbound

/-- **PAC Rademacher generalization bound for separable loss-composed parameterizations**: when
$\mathcal{H} = \{\varphi(\theta, \cdot) : \theta \in P\}$ is parameterized by a separable
space $P$ and $\theta \mapsto \ell(\varphi(\theta, x), y)$ is continuous for each $(x, y)$,
all sample-supremum measurability conditions hold automatically. -/
theorem rademacher_loss_generalization_bound_of_separable
    {X Y₁ Y₂ P : Type*} [MeasurableSpace X] [MeasurableSpace Y₂]
    [TopologicalSpace P] [TopologicalSpace.SeparableSpace P] [FirstCountableTopology P]
    (𝒟 : Measure (X × Y₂)) [IsProbabilityMeasure 𝒟]
    {n : ℕ} (hn : 0 < n) {c δ : ℝ} (hc : 0 ≤ c) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (φ : P → X → Y₁) (ℓ : Y₁ → Y₂ → ℝ)
    (hℓφ_meas : ∀ θ : P, Measurable (fun z : X × Y₂ ↦ ℓ (φ θ z.1) z.2))
    (hℓφ_cont : ∀ z : X × Y₂, Continuous (fun θ : P ↦ ℓ (φ θ z.1) z.2))
    (hℓ_bdd : ∀ y₁ : Y₁, ∀ y₂ : Y₂, |ℓ y₁ y₂| ≤ c) :
    (Measure.pi (fun _ : Fin n ↦ 𝒟)).real
      {S : Fin n → X × Y₂ |
        2 * paperEmpiricalRademacher
            {f : X × Y₂ → ℝ | ∃ h ∈ Set.range φ, f = fun z ↦ ℓ (h z.1) z.2} S +
          4 * c * Real.sqrt (2 * Real.log (4 / δ) / (n : ℝ)) <
        sSup ((fun h : X → Y₁ ↦
          |(∫ z, ℓ (h z.1) z.2 ∂𝒟) -
            (n : ℝ)⁻¹ * ∑ i : Fin n, ℓ (h (S i).1) (S i).2|) '' Set.range φ)} ≤ δ := by
  let ψ : P → X × Y₂ → ℝ := fun θ z ↦ ℓ (φ θ z.1) z.2
  have hrange : Set.range ψ =
      {f : X × Y₂ → ℝ | ∃ h ∈ Set.range φ, f = fun z ↦ ℓ (h z.1) z.2} := by
    ext f
    simp only [Set.mem_range, Set.mem_ofPred_eq, ψ]
    exact ⟨by rintro ⟨θ, rfl⟩; exact ⟨φ θ, ⟨θ, rfl⟩, rfl⟩,
      by rintro ⟨_, ⟨θ, rfl⟩, rfl⟩; exact ⟨θ, rfl⟩⟩
  have himg : ∀ S : Fin n → X × Y₂,
      ((fun f : X × Y₂ → ℝ ↦
        |(∫ z, f z ∂𝒟) - (n : ℝ)⁻¹ * ∑ i : Fin n, f (S i)|) '' Set.range ψ) =
      ((fun h : X → Y₁ ↦
        |(∫ z, ℓ (h z.1) z.2 ∂𝒟) -
          (n : ℝ)⁻¹ * ∑ i : Fin n, ℓ (h (S i).1) (S i).2|) '' Set.range φ) := fun S ↦ by
    rw [← Set.range_comp, ← Set.range_comp]
    rfl
  have hbound := rademacher_generalization_bound_of_separable 𝒟 hn hc hδ0 hδ1 ψ
    hℓφ_meas hℓφ_cont (fun θ z ↦ hℓ_bdd (φ θ z.1) z.2)
  simp_rw [himg] at hbound
  simpa only [hrange] using hbound

end PACGeneralization

/-! ### 2. Softmax and Single-Head Self-Attention Sensitivity -/

section SoftmaxSensitivity

open scoped Matrix.Norms.Frobenius

/-- Row-wise softmax is `1`-Lipschitz in Frobenius norm. -/
theorem softmax_frobenius_lipschitz {T S : ℕ} (M M' : Matrix (Fin T) (Fin S) ℝ) :
    ‖Matrix.rowSoftmax M - Matrix.rowSoftmax M'‖ ≤ 1 * ‖M - M'‖ :=
  (Matrix.frobenius_norm_rowSoftmax_sub_le M M').trans_eq (one_mul _).symm

/-- Frobenius sensitivity of attention weights `rowSoftmax (X * W_qk * Xᵀ)` with respect to
query-key perturbations `W_qk - W_qk'`. -/
theorem softmax_bilinear_qk_sensitivity {T d : ℕ} (X : Matrix (Fin T) (Fin d) ℝ)
    (W_qk W_qk' : Matrix (Fin d) (Fin d) ℝ) :
    ‖Matrix.rowSoftmax (X * W_qk * Xᵀ) - Matrix.rowSoftmax (X * W_qk' * Xᵀ)‖ ≤
      1 * l2OpNorm X ^ 2 * ‖W_qk - W_qk'‖ := by
  rw [l2OpNorm_def, one_mul]
  exact NeuralNetwork.frobenius_norm_rowSoftmax_bilinear_sub_le X W_qk W_qk'

/-- Frobenius sensitivity of pre-activation attention outputs `rowSoftmax (X * W_qk * Xᵀ) * X * W_v`
under joint perturbations of `(W_qk, W_v)`. -/
theorem attention_value_sensitivity {T d k : ℕ} (X : Matrix (Fin T) (Fin d) ℝ)
    (W_qk W_qk' : Matrix (Fin d) (Fin d) ℝ) (W_v W_v' : Matrix (Fin d) (Fin k) ℝ) :
    ‖Matrix.rowSoftmax (X * W_qk * Xᵀ) * X * W_v -
        Matrix.rowSoftmax (X * W_qk' * Xᵀ) * X * W_v'‖ ≤
      (l2OpNorm X ^ 3 * l2OpNorm W_v) * ‖W_qk - W_qk'‖ +
        (Real.sqrt (T : ℝ) * l2OpNorm X) * ‖W_v - W_v'‖ := by
  rw [l2OpNorm_def X, l2OpNorm_def W_v]
  have hbase := NeuralNetwork.frobenius_norm_attention_value_sub_le X W_qk W_qk' W_v W_v'
  rw [Fintype.card_fin] at hbase
  exact hbase.trans_eq (by ring)

/-- Uniform Frobenius perturbation bound for single-head self-attention under simultaneous
variations of `(W_qk, W_v, W_c)` on bounded parameter sets. -/
theorem attention_head_sensitivity {T d k : ℕ} (X : Matrix (Fin T) (Fin d) ℝ)
    (W_qk W_qk' : Matrix (Fin d) (Fin d) ℝ)
    (W_v W_v' : Matrix (Fin d) (Fin k) ℝ)
    (W_c W_c' : Matrix (Fin k) (Fin d) ℝ)
    {BX BWv BWc L_σ : ℝ}
    (hX : l2OpNorm X ≤ BX) (hWv : l2OpNorm W_v ≤ BWv)
    (hWv' : l2OpNorm W_v' ≤ BWv) (hWc : l2OpNorm W_c ≤ BWc)
    {σ : ℝ → ℝ} (hL : 0 ≤ L_σ)
    (hσ : ∀ x y : ℝ, |σ x - σ y| ≤ L_σ * |x - y|) (hσ0 : σ 0 = 0) :
    ‖NeuralNetwork.attentionHeadMatrix X W_qk W_v W_c σ -
        NeuralNetwork.attentionHeadMatrix X W_qk' W_v' W_c' σ‖ ≤
      (L_σ * max (BX ^ 3 * BWv * BWc) (Real.sqrt (T : ℝ) * BX * max BWc BWv)) *
        (‖W_qk - W_qk'‖ + ‖W_v - W_v'‖ + ‖W_c - W_c'‖) := by
  have hBX : 0 ≤ BX := (l2OpNorm_nonneg X).trans hX
  have hBWv : 0 ≤ BWv := (l2OpNorm_nonneg W_v).trans hWv
  have hBWc : 0 ≤ BWc := (l2OpNorm_nonneg W_c).trans hWc
  have hbase := NeuralNetwork.frobenius_norm_attentionHeadMatrix_sub_le X W_qk W_qk' W_v W_v'
    W_c W_c' hL hσ hσ0
  rw [Fintype.card_fin, ← l2OpNorm_def X, ← l2OpNorm_def W_v, ← l2OpNorm_def W_v',
    ← l2OpNorm_def W_c] at hbase
  let M : ℝ := L_σ * max (BX ^ 3 * BWv * BWc) (Real.sqrt (T : ℝ) * BX * max BWc BWv)
  have hc1 : L_σ * l2OpNorm X ^ 3 * l2OpNorm W_v * l2OpNorm W_c ≤ M := by
    have h1 : l2OpNorm X ^ 3 * l2OpNorm W_v * l2OpNorm W_c ≤ BX ^ 3 * BWv * BWc := by
      have := l2OpNorm_nonneg X; have := l2OpNorm_nonneg W_v; have := l2OpNorm_nonneg W_c; gcongr
    exact ((mul_le_mul_of_nonneg_left h1 hL).trans_eq' (by ring)).trans
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hL)
  have hc2 : L_σ * Real.sqrt (T : ℝ) * l2OpNorm X * l2OpNorm W_c ≤ M := by
    have h1 : Real.sqrt (T : ℝ) * l2OpNorm X * l2OpNorm W_c ≤
        Real.sqrt (T : ℝ) * BX * max BWc BWv := by
      have := l2OpNorm_nonneg X; have := l2OpNorm_nonneg W_c
      have hsub : Real.sqrt (T : ℝ) * l2OpNorm X * l2OpNorm W_c ≤
          Real.sqrt (T : ℝ) * BX * BWc := by gcongr
      exact hsub.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))
    exact ((mul_le_mul_of_nonneg_left h1 hL).trans_eq' (by ring)).trans
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hL)
  have hc3 : L_σ * Real.sqrt (T : ℝ) * l2OpNorm X * l2OpNorm W_v' ≤ M := by
    have h1 : Real.sqrt (T : ℝ) * l2OpNorm X * l2OpNorm W_v' ≤
        Real.sqrt (T : ℝ) * BX * max BWc BWv := by
      have := l2OpNorm_nonneg X; have := l2OpNorm_nonneg W_v'
      have hsub : Real.sqrt (T : ℝ) * l2OpNorm X * l2OpNorm W_v' ≤
          Real.sqrt (T : ℝ) * BX * BWv := by gcongr
      exact hsub.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))
    exact ((mul_le_mul_of_nonneg_left h1 hL).trans_eq' (by ring)).trans
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hL)
  calc ‖NeuralNetwork.attentionHeadMatrix X W_qk W_v W_c σ -
          NeuralNetwork.attentionHeadMatrix X W_qk' W_v' W_c' σ‖
      ≤ L_σ * l2OpNorm X ^ 3 * l2OpNorm W_v * l2OpNorm W_c * ‖W_qk - W_qk'‖ +
          L_σ * Real.sqrt (T : ℝ) * l2OpNorm X * l2OpNorm W_c * ‖W_v - W_v'‖ +
          L_σ * Real.sqrt (T : ℝ) * l2OpNorm X * l2OpNorm W_v' * ‖W_c - W_c'‖ := hbase
    _ ≤ M * ‖W_qk - W_qk'‖ + M * ‖W_v - W_v'‖ + M * ‖W_c - W_c'‖ :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_right hc1 (norm_nonneg _))
          (mul_le_mul_of_nonneg_right hc2 (norm_nonneg _)))
          (mul_le_mul_of_nonneg_right hc3 (norm_nonneg _))
    _ = M * (‖W_qk - W_qk'‖ + ‖W_v - W_v'‖ + ‖W_c - W_c'‖) := by ring

end SoftmaxSensitivity

section CLSScalarSensitivity

/-- Row-wise $\ell_\infty \to \ell_\infty$ contraction bound
$|(A u)_r - (A u')_r| \le \|A\|_{1,\infty} \Delta$ under coordinatewise difference bound
$\Delta$. -/
lemma abs_mulVec_sub_le_rowL1LInfNorm {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ)
    {u u' : Fin k → ℝ} {Δ : ℝ} (hΔ : 0 ≤ Δ) (hu : ∀ j : Fin k, |u j - u' j| ≤ Δ) (r : Fin m) :
    |(A *ᵥ u) r - (A *ᵥ u') r| ≤ rowL1LInfNorm A * Δ := by
  have hmul : (A *ᵥ u) r - (A *ᵥ u') r = ∑ j : Fin k, A r j * (u j - u' j) := by
    simp only [Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib, mul_sub]
  rw [hmul]
  calc |∑ j : Fin k, A r j * (u j - u' j)|
      ≤ ∑ j : Fin k, |A r j| * |u j - u' j| :=
        (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ abs_mul _ _)
    _ ≤ ∑ j : Fin k, |A r j| * Δ :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hu j) (abs_nonneg _)
    _ = (∑ j : Fin k, |A r j|) * Δ := (Finset.sum_mul _ _ _).symm
    _ ≤ rowL1LInfNorm A * Δ :=
        mul_le_mul_of_nonneg_right (row_sum_abs_le_rowL1LInfNorm A r) hΔ

/-- Sensitivity of softmax-weighted column sums `Xᵀ *ᵥ softmax (X *ᵥ u)` with respect to
Euclidean score-vector perturbations `u - u'`. -/
lemma abs_transpose_mulVec_softmax_sub_le {T d : ℕ} (X : Matrix (Fin T) (Fin d) ℝ)
    {Bx : ℝ} (hBx : 0 ≤ Bx) (hX : ∀ t : Fin T, ∑ j : Fin d, |X t j| ≤ Bx)
    (u u' : Fin d → ℝ) (j : Fin d) :
    |(Xᵀ *ᵥ Finset.univ.softmax (X *ᵥ u)) j -
        (Xᵀ *ᵥ Finset.univ.softmax (X *ᵥ u')) j| ≤
      2 * Bx ^ 2 * ‖WithLp.toLp 2 (u - u')‖ := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp only [Matrix.mulVec, dotProduct, Finset.univ_eq_empty, Finset.sum_empty, sub_self,
      abs_zero]
    positivity
  · have hne : (Finset.univ : Finset (Fin T)).Nonempty := ⟨⟨0, hT⟩, Finset.mem_univ _⟩
    let p : Fin T → ℝ := Finset.univ.softmax (X *ᵥ u)
    let p' : Fin T → ℝ := Finset.univ.softmax (X *ᵥ u')
    have hrow_bd : ∀ t : Fin T, |X t j| ≤ Bx := fun t ↦
      (Finset.single_le_sum (f := fun l : Fin d ↦ |X t l|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_univ j)).trans (hX t)
    have hdiff_row : ∀ t : Fin T,
        |(X *ᵥ u) t - (X *ᵥ u') t| ≤ Bx * ‖WithLp.toLp 2 (u - u')‖ := by
      intro t
      have hsub : (X *ᵥ u) t - (X *ᵥ u') t = ∑ l : Fin d, X t l * (u l - u' l) := by
        simp only [Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib, mul_sub]
      rw [hsub]
      calc |∑ l : Fin d, X t l * (u l - u' l)|
          ≤ ∑ l : Fin d, |X t l| * |u l - u' l| :=
            (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun l _ ↦ abs_mul _ _)
        _ ≤ ∑ l : Fin d, |X t l| * ‖WithLp.toLp 2 (u - u')‖ := by
            refine Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            simpa only [Real.norm_eq_abs, Pi.sub_apply] using
              PiLp.norm_apply_le (WithLp.toLp 2 (u - u')) l
        _ = (∑ l : Fin d, |X t l|) * ‖WithLp.toLp 2 (u - u')‖ := (Finset.sum_mul _ _ _).symm
        _ ≤ Bx * ‖WithLp.toLp 2 (u - u')‖ :=
            mul_le_mul_of_nonneg_right (hX t) (norm_nonneg _)
    have hsm : ∑ t : Fin T, |p t - p' t| ≤ 2 * Bx * ‖WithLp.toLp 2 (u - u')‖ := by
      have hlip :=
        NeuralNetwork.sum_abs_softmax_sub_le_two_mul_sup Finset.univ hne (X *ᵥ u) (X *ᵥ u')
      have hsup : (Finset.univ : Finset (Fin T)).sup' hne (fun t ↦ |(X *ᵥ u) t - (X *ᵥ u') t|) ≤
          Bx * ‖WithLp.toLp 2 (u - u')‖ :=
        Finset.sup'_le hne _ fun t _ ↦ hdiff_row t
      exact hlip.trans ((mul_le_mul_of_nonneg_left hsup zero_le_two).trans_eq (by ring))
    have hdot : (Xᵀ *ᵥ p) j - (Xᵀ *ᵥ p') j = ∑ t : Fin T, X t j * (p t - p' t) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, ← Finset.sum_sub_distrib,
        mul_sub]
    rw [hdot]
    calc |∑ t : Fin T, X t j * (p t - p' t)|
        ≤ ∑ t : Fin T, |X t j| * |p t - p' t| :=
          (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun t _ ↦ abs_mul _ _)
      _ ≤ ∑ t : Fin T, Bx * |p t - p' t| :=
          Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_right (hrow_bd t) (abs_nonneg _)
      _ = Bx * ∑ t : Fin T, |p t - p' t| := (Finset.mul_sum _ _ _).symm
      _ ≤ Bx * (2 * Bx * ‖WithLp.toLp 2 (u - u')‖) := mul_le_mul_of_nonneg_left hsm hBx
      _ = 2 * Bx ^ 2 * ‖WithLp.toLp 2 (u - u')‖ := by ring

/-- For an input token matrix `X` with `[CLS]` token row `X t₀`, the `[CLS]` representation
`clsRepresentation` coincides with the `t₀`-th row of `NeuralNetwork.attentionHeadMatrix`. -/
theorem clsRepresentation_eq_attentionHeadMatrix_row {T d k : ℕ} (σ : ℝ → ℝ)
    (W_c : Matrix (Fin k) (Fin d) ℝ) (W_v : Matrix (Fin d) (Fin k) ℝ)
    (W_qk : Matrix (Fin d) (Fin d) ℝ) (X : Matrix (Fin T) (Fin d) ℝ)
    (t₀ : Fin T) (j : Fin d) :
    clsRepresentation σ W_c W_v W_qk (X t₀) X j =
      NeuralNetwork.attentionHeadMatrix X W_qk W_v W_c σ t₀ j := by
  have hscore : X *ᵥ (W_qkᵀ *ᵥ X t₀) = (X * W_qk * Xᵀ) t₀ := by
    ext t
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    ring
  have hval : ∀ r : Fin k,
      (W_vᵀ *ᵥ (Xᵀ *ᵥ Finset.univ.softmax (X *ᵥ (W_qkᵀ *ᵥ X t₀)))) r =
        ((X * W_qk * Xᵀ).rowSoftmax * X * W_v) t₀ r := by
    intro r
    rw [hscore]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.mul_apply,
      Matrix.rowSoftmax_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    ring
  rw [clsRepresentation_def, NeuralNetwork.attentionHeadMatrix_apply]
  simp_rw [hval]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm]

/-- Sensitivity of the scalar `[CLS]` Transformer output `clsScalarOutput` with respect to
query-key perturbations `W_qkᵀ *ᵥ x_cls - W_qk'ᵀ *ᵥ x_cls`. -/
theorem cls_scalar_output_sensitivity {T d k : ℕ} {σ : ℝ → ℝ}
    {w : Fin d → ℝ} {W_c : Matrix (Fin k) (Fin d) ℝ}
    {W_v : Matrix (Fin d) (Fin k) ℝ} {W_qk W_qk' : Matrix (Fin d) (Fin d) ℝ}
    {x_cls : Fin d → ℝ} {X : Matrix (Fin T) (Fin d) ℝ}
    {Bw BWc BWv L_σ Bx : ℝ}
    (hw : vecL1Norm w ≤ Bw) (hWc : rowL1LInfNorm W_cᵀ ≤ BWc)
    (hWv : rowL1LInfNorm W_vᵀ ≤ BWv) (hX : rowL1LInfNorm X ≤ Bx)
    (hL : 0 ≤ L_σ) (hσ : ∀ x y : ℝ, |σ x - σ y| ≤ L_σ * |x - y|) :
    |clsScalarOutput σ w W_c W_v W_qk x_cls X -
        clsScalarOutput σ w W_c W_v W_qk' x_cls X| ≤
      2 * Bw * BWc * L_σ * BWv * Bx ^ 2 * vecL2Norm (W_qkᵀ *ᵥ x_cls - W_qk'ᵀ *ᵥ x_cls) := by
  have hBx : 0 ≤ Bx := (rowL1LInfNorm_nonneg X).trans hX
  have hBWv : 0 ≤ BWv := (rowL1LInfNorm_nonneg W_vᵀ).trans hWv
  have hBWc : 0 ≤ BWc := (rowL1LInfNorm_nonneg W_cᵀ).trans hWc
  have hX_rows : ∀ t : Fin T, ∑ j : Fin d, |X t j| ≤ Bx := fun t ↦
    (row_sum_abs_le_rowL1LInfNorm X t).trans hX
  let u : Fin d → ℝ := W_qkᵀ *ᵥ x_cls
  let u' : Fin d → ℝ := W_qk'ᵀ *ᵥ x_cls
  let p : Fin d → ℝ := Xᵀ *ᵥ Finset.univ.softmax (X *ᵥ u)
  let p' : Fin d → ℝ := Xᵀ *ᵥ Finset.univ.softmax (X *ᵥ u')
  let Δ : ℝ := 2 * Bx ^ 2 * vecL2Norm (u - u')
  have hΔ_nn : 0 ≤ Δ := mul_nonneg (by positivity) (vecL2Norm_nonneg _)
  have hp_diff : ∀ j : Fin d, |p j - p' j| ≤ Δ := fun j ↦ by
    dsimp only [p, p', Δ]; rw [vecL2Norm_def]
    exact abs_transpose_mulVec_softmax_sub_le X hBx hX_rows u u' j
  let q : Fin k → ℝ := fun r ↦ σ ((W_vᵀ *ᵥ p) r)
  let q' : Fin k → ℝ := fun r ↦ σ ((W_vᵀ *ᵥ p') r)
  have hq_diff : ∀ r : Fin k, |q r - q' r| ≤ L_σ * BWv * Δ := fun r ↦
    (hσ _ _).trans ((mul_le_mul_of_nonneg_left
      ((abs_mulVec_sub_le_rowL1LInfNorm W_vᵀ hΔ_nn hp_diff r).trans
        (mul_le_mul_of_nonneg_right hWv hΔ_nn)) hL).trans_eq (by ring))
  have hy_diff : ∀ j : Fin d,
      |clsRepresentation σ W_c W_v W_qk x_cls X j -
        clsRepresentation σ W_c W_v W_qk' x_cls X j| ≤ BWc * (L_σ * BWv * Δ) := fun j ↦ by
    rw [clsRepresentation_def, clsRepresentation_def]
    exact (abs_mulVec_sub_le_rowL1LInfNorm W_cᵀ (by positivity) hq_diff j).trans
      (mul_le_mul_of_nonneg_right hWc (by positivity))
  rw [clsScalarOutput_def, clsScalarOutput_def]
  have hdot : dotProduct w (clsRepresentation σ W_c W_v W_qk x_cls X) -
      dotProduct w (clsRepresentation σ W_c W_v W_qk' x_cls X) =
      ∑ j : Fin d, w j * (clsRepresentation σ W_c W_v W_qk x_cls X j -
        clsRepresentation σ W_c W_v W_qk' x_cls X j) := by
    simp only [dotProduct, ← Finset.sum_sub_distrib, mul_sub]
  rw [hdot]
  calc |∑ j : Fin d, w j * (clsRepresentation σ W_c W_v W_qk x_cls X j -
          clsRepresentation σ W_c W_v W_qk' x_cls X j)|
      ≤ ∑ j : Fin d, |w j| * |clsRepresentation σ W_c W_v W_qk x_cls X j -
          clsRepresentation σ W_c W_v W_qk' x_cls X j| :=
        (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ abs_mul _ _)
    _ ≤ ∑ j : Fin d, |w j| * (BWc * (L_σ * BWv * Δ)) :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hy_diff j) (abs_nonneg _)
    _ = vecL1Norm w * (BWc * (L_σ * BWv * Δ)) := by rw [vecL1Norm_def, Finset.sum_mul]
    _ ≤ Bw * (BWc * (L_σ * BWv * Δ)) := mul_le_mul_of_nonneg_right hw (by positivity)
    _ = 2 * Bw * BWc * L_σ * BWv * Bx ^ 2 * vecL2Norm (W_qkᵀ *ᵥ x_cls - W_qk'ᵀ *ᵥ x_cls) := by
        dsimp only [Δ, u, u']; ring

/-- Operator-norm form of `cls_scalar_output_sensitivity` bounding the query-key perturbation by
`l2OpNorm (W_qk - W_qk') * vecL2Norm x_cls`. -/
theorem cls_scalar_output_sensitivity_opNorm {T d k : ℕ} {σ : ℝ → ℝ}
    {w : Fin d → ℝ} {W_c : Matrix (Fin k) (Fin d) ℝ}
    {W_v : Matrix (Fin d) (Fin k) ℝ} {W_qk W_qk' : Matrix (Fin d) (Fin d) ℝ}
    {x_cls : Fin d → ℝ} {X : Matrix (Fin T) (Fin d) ℝ}
    {Bw BWc BWv L_σ Bx : ℝ}
    (hw : vecL1Norm w ≤ Bw) (hWc : rowL1LInfNorm W_cᵀ ≤ BWc)
    (hWv : rowL1LInfNorm W_vᵀ ≤ BWv) (hX : rowL1LInfNorm X ≤ Bx)
    (hL : 0 ≤ L_σ) (hσ : ∀ x y : ℝ, |σ x - σ y| ≤ L_σ * |x - y|) :
    |clsScalarOutput σ w W_c W_v W_qk x_cls X -
        clsScalarOutput σ w W_c W_v W_qk' x_cls X| ≤
      2 * Bw * BWc * L_σ * BWv * Bx ^ 2 * l2OpNorm (W_qk - W_qk') * vecL2Norm x_cls := by
  have hvec : vecL2Norm (W_qkᵀ *ᵥ x_cls - W_qk'ᵀ *ᵥ x_cls) ≤
      l2OpNorm (W_qk - W_qk') * vecL2Norm x_cls := by
    rw [vecL2Norm_def, vecL2Norm_def, l2OpNorm_def, ← Matrix.sub_mulVec, ← Matrix.transpose_sub]
    have hmul := Matrix.l2_opNorm_mulVec (W_qk - W_qk')ᵀ (WithLp.toLp 2 x_cls)
    have hT : @Norm.norm (Matrix (Fin d) (Fin d) ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm
        (W_qk - W_qk')ᵀ =
        @Norm.norm (Matrix (Fin d) (Fin d) ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm
          (W_qk - W_qk') := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (Matrix.l2_opNorm_conjTranspose (A := W_qk - W_qk'))
    rwa [hT] at hmul
  have hcoeff : 0 ≤ 2 * Bw * BWc * L_σ * BWv * Bx ^ 2 := by
    have := (vecL1Norm_nonneg w).trans hw
    have := (rowL1LInfNorm_nonneg W_cᵀ).trans hWc
    have := (rowL1LInfNorm_nonneg W_vᵀ).trans hWv
    positivity
  calc |clsScalarOutput σ w W_c W_v W_qk x_cls X -
          clsScalarOutput σ w W_c W_v W_qk' x_cls X|
      ≤ 2 * Bw * BWc * L_σ * BWv * Bx ^ 2 * vecL2Norm (W_qkᵀ *ᵥ x_cls - W_qk'ᵀ *ᵥ x_cls) :=
        cls_scalar_output_sensitivity hw hWc hWv hX hL hσ
    _ ≤ 2 * Bw * BWc * L_σ * BWv * Bx ^ 2 * (l2OpNorm (W_qk - W_qk') * vecL2Norm x_cls) :=
        mul_le_mul_of_nonneg_left hvec hcoeff
    _ = 2 * Bw * BWc * L_σ * BWv * Bx ^ 2 * l2OpNorm (W_qk - W_qk') * vecL2Norm x_cls := by ring

end CLSScalarSensitivity

end Papers.arxiv_2410_11500
