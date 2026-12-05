module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tongtong Li, Guohuan Qiu, "Very weak
   solutions of the Dirichlet problem for 2-Hessian equation", arXiv:2403.09356,
   https://arxiv.org/abs/2403.09356, DOI: https://doi.org/10.1016/j.jde.2025.113577. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2403_09356.Defs
public import Papers.arxiv_2403_09356.Params
public import Papers.arxiv_2403_09356.MatrixDecomp
public import Papers.arxiv_2403_09356.Mollification
public import Papers.arxiv_2403_09356.CorrugationStep
import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
/-!
# One-Stage Convex Integration Induction for the 2-Hessian Equation

Formalizes the one-stage convex integration proposition from Section 3 of `arXiv:2403.09356`,
together with $C^2$-error estimates for mollified first derivatives and a multi-step corrugation
induction lemma `convexIntegration_stage_step`.

## Main declarations

* `Papers.«arxiv-2403.09356».norm_fderiv_mollifyScalar_sub_le_of_d2`,
  `Papers.«arxiv-2403.09356».norm_fderiv_mollifyVec_sub_le_of_d2`: first-derivative approximation
  estimates `‖D(f * \phi_l)(x) - Df(x)‖ ≤ M_2 l` from local $C^2$ bounds.
* `Papers.«arxiv-2403.09356».convexIntegration_stage_step`: multi-step induction along
  `corrugationStepPair` tracking $C^3$ estimates on $v_k$ and $C^2$ estimates on $w_k$.
* `Papers.«arxiv-2403.09356».prop1`: one-stage convex integration proposition producing universal
  constants `(\sigma, K_0, C_l, C_{\mathrm{err}, 0})` depending only on `n` that update any
  admissible stage-$q$ pair `(V_q, W_q)` to a stage-$(q+1)$ pair `(V_{q+1}, W_{q+1})`.

## Source correspondence

* `main.tex` (`arXiv:2403.09356`), Section 3, Proposition
  `\label{prop1}` (lines 584--782): `Papers.«arxiv-2403.09356».prop1`,
  `Papers.«arxiv-2403.09356».convexIntegration_stage_step`.

-/
public section
noncomputable section
namespace Papers.arxiv_2403_09356
open MeasureTheory Metric Set
open scoped ContDiff Matrix NNReal Topology
section FirstDerivativeMollification
private lemma norm_fderiv_fderiv_apply_le {n : ℕ} {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {Ω K : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → V}
    {M₂ : ℝ} {z : EuclideanSpace ℝ (Fin n)} (hΩ_open : IsOpen Ω) (hK_sub : K ⊆ Ω)
    (hf_cd : ContDiffOn ℝ 2 f Ω) (hM₂ : 0 ≤ M₂)
    (hf_bnd : ∀ w ∈ K, ‖iteratedFDeriv ℝ 2 f w‖ ≤ M₂) (hz : z ∈ K)
    (v : EuclideanSpace ℝ (Fin n)) : ‖fderiv ℝ (fun y ↦ fderiv ℝ f y v) z‖ ≤ M₂ * ‖v‖ := by
  have hdiff := ((hf_cd.fderiv_of_isOpen hΩ_open (m := 1) le_rfl).contDiffAt
    (hΩ_open.mem_nhds (hK_sub hz))).differentiableAt one_ne_zero
  let ev := ContinuousLinearMap.apply ℝ V v
  rw [show (fun y ↦ fderiv ℝ f y v) = ⇑ev ∘ fderiv ℝ f from rfl,
    (ev.hasFDerivAt.comp z hdiff.hasFDerivAt).fderiv]
  have hev : ‖ev‖ ≤ ‖v‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun L ↦ by
    simpa [ev, mul_comm] using L.le_opNorm v
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
    rw [← TauCeti.continuousMultilinearCurryFin2_iteratedFDeriv_two f z,
      LinearIsometryEquiv.norm_map, mul_comm]
    exact mul_le_mul (hf_bnd z hz) hev (norm_nonneg _) hM₂)
/-- First-derivative $C^2$ mollification error `‖D(f * \phi_l)(x) - Df(x)‖ ≤ M₂ * l` when
`Metric.closedBall x l ⊆ Ω`, `f ∈ C²(Ω)`, and `‖D² f‖ ≤ M₂` on `Metric.closedBall x l`. -/
theorem norm_fderiv_mollifyScalar_sub_le_of_d2 {n : ℕ} {l M₂ : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hl : 0 < l) (hΩ_open : IsOpen Ω)
    (hball : Metric.closedBall x l ⊆ Ω) (hf_cd : ContDiffOn ℝ 2 f Ω)
    (hf_bnd : ∀ z ∈ Metric.closedBall x l, ‖iteratedFDeriv ℝ 2 f z‖ ≤ M₂) :
    ‖fderiv ℝ (mollifyScalar l f) x - fderiv ℝ f x‖ ≤ M₂ * l := by
  have hM₂ := (norm_nonneg _).trans (hf_bnd x (Metric.mem_closedBall_self hl.le))
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hM₂ hl.le) fun v ↦ ?_
  rw [sub_apply, fderiv_mollifyScalar_eq_mollify hl hΩ_open hball (hf_cd.of_le one_le_two) v,
    Real.norm_eq_abs]
  exact (abs_mollifyScalar_sub_le_of_fderiv hl hΩ_open hball
    ((hf_cd.fderiv_of_isOpen hΩ_open (m := 1) le_rfl).clm_apply contDiffOn_const)
    fun z hz ↦ norm_fderiv_fderiv_apply_le hΩ_open hball hf_cd hM₂ hf_bnd hz v).trans_eq (by ring)
/-- First-derivative $C^2$ mollification error `‖D(w * \phi_l)(x) - Dw(x)‖ ≤ M₂ * l` for vector
fields when `Metric.closedBall x l ⊆ Ω`, `w ∈ C²(Ω)`, and `‖D² w‖ ≤ M₂` on `closedBall x l`. -/
theorem norm_fderiv_mollifyVec_sub_le_of_d2 {n : ℕ} {l M₂ : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hl : 0 < l) (hΩ_open : IsOpen Ω)
    (hball : Metric.closedBall x l ⊆ Ω) (hw_cd : ContDiffOn ℝ 2 w Ω)
    (hw_bnd : ∀ z ∈ Metric.closedBall x l, ‖iteratedFDeriv ℝ 2 w z‖ ≤ M₂) :
    ‖fderiv ℝ (mollifyVec l w) x - fderiv ℝ w x‖ ≤ M₂ * l := by
  have hM₂ := (norm_nonneg _).trans (hw_bnd x (Metric.mem_closedBall_self hl.le))
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hM₂ hl.le) fun v ↦ ?_
  rw [sub_apply, fderiv_mollifyVec_eq_mollify hl hΩ_open hball (hw_cd.of_le one_le_two) v]
  exact (norm_mollifyVec_sub_le_of_fderiv hl hΩ_open hball
    ((hw_cd.fderiv_of_isOpen hΩ_open (m := 1) le_rfl).clm_apply contDiffOn_const)
    fun z hz ↦ norm_fderiv_fderiv_apply_le hΩ_open hball hw_cd hM₂ hw_bnd hz v).trans_eq (by ring)
private lemma norm_fderiv_sub_triangle {n : ℕ} {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {f g h : EuclideanSpace ℝ (Fin n) → V} {x : EuclideanSpace ℝ (Fin n)}
    (hfg : ContDiffAt ℝ 1 (f - g) x) (hgh : ContDiffAt ℝ 1 (g - h) x) :
    ‖fderiv ℝ (fun y ↦ f y - h y) x‖ ≤
      ‖fderiv ℝ (fun y ↦ f y - g y) x‖ + ‖fderiv ℝ (fun y ↦ g y - h y) x‖ := by
  rw [show (fun y ↦ f y - h y) = (f - g) + (g - h) from funext fun _ ↦ by simp,
    fderiv_add (hfg.differentiableAt one_ne_zero) (hgh.differentiableAt one_ne_zero)]
  exact norm_add_le (fderiv ℝ (f - g) x) (fderiv ℝ (g - h) x)
end FirstDerivativeMollification
section MultiStepStageBounds
private lemma contDiffAt_corrugationStepPair_three_two {n N : ℕ}
    {a : Fin N → EuclideanSpace ℝ (Fin n) → ℝ} (ξ : Fin N → EuclideanSpace ℝ (Fin n))
    (μ : Fin N → ℝ) {v₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    {w₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (ha : ∀ i, ContDiffAt ℝ 3 (a i) x) (hv₀ : ContDiffAt ℝ 3 v₀ x) (hw₀ : ContDiffAt ℝ 2 w₀ x)
    (k : Fin (N + 1)) : ContDiffAt ℝ 3 (corrugationStepPair a ξ μ v₀ w₀ k).1 x ∧
      ContDiffAt ℝ 2 (corrugationStepPair a ξ μ v₀ w₀ k).2 x := by
  induction k using Fin.induction with
  | zero => rw [corrugationStepPair_zero]; exact ⟨hv₀, hw₀⟩
  | succ i ih =>
    obtain ⟨U₁, hU₁, haU⟩ := (ha i).contDiffOn (m := (3 : ℕ)) le_rfl (by simp)
    obtain ⟨U₂, hU₂, hvU⟩ := ih.1.contDiffOn (m := (3 : ℕ)) le_rfl (by simp)
    obtain ⟨U₃, hU₃, hwU⟩ := ih.2.contDiffOn (m := (2 : ℕ)) le_rfl (by simp)
    have hV : interior (U₁ ∩ U₂ ∩ U₃) ∈ 𝓝 x := isOpen_interior.mem_nhds
      (mem_interior_iff_mem_nhds.mpr (Filter.inter_mem (Filter.inter_mem hU₁ hU₂) hU₃))
    have hsub : interior (U₁ ∩ U₂ ∩ U₃) ⊆ U₁ ∩ U₂ ∩ U₃ := interior_subset
    rw [corrugationStepPair_succ]
    exact ⟨(contDiffOn_corrugationV (k := (3 : ℕ)) (ξ i) (μ i)
        (haU.mono fun _ hy ↦ (hsub hy).1.1) (hvU.mono fun _ hy ↦ (hsub hy).1.2)).contDiffAt hV,
      (contDiffOn_corrugationW (k := 2) (ξ i) (μ i) ((haU.mono fun _ hy ↦ (hsub hy).1.1).of_le
        (by norm_num)) (hvU.mono fun _ hy ↦ (hsub hy).1.2) (hwU.mono fun _ hy ↦ (hsub hy).2)
        isOpen_interior).contDiffAt hV⟩
private lemma convexIntegration_one_step {n : ℕ} {a_i : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ_i : EuclideanSpace ℝ (Fin n)} {μ_i : ℝ} {v_i : EuclideanSpace ℝ (Fin n) → ℝ}
    {w_i : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    {δ₁ l_inv C_a M_v1 C_v2 C_v3 μ_prev : ℝ} (hδ₁_pos : 0 < δ₁) (hδ₁_le : δ₁ ≤ 1)
    (hl_inv_nn : 0 ≤ l_inv) (hC_a : 0 ≤ C_a) (hM_v1 : 0 ≤ M_v1) (hC_v2 : 0 ≤ C_v2)
    (hC_v3 : 0 ≤ C_v3) (hξ : ‖ξ_i‖ ≤ 1) (hμ_ge : 1 ≤ μ_i) (hlinv_le : l_inv ≤ μ_i)
    (hμ_prev_nn : 0 ≤ μ_prev) (hμ_prev_le : μ_prev ≤ μ_i) (ha_cd : ContDiffAt ℝ 3 a_i x)
    (hv_cd : ContDiffAt ℝ 3 v_i x) (ha0 : |a_i x| ≤ C_a * δ₁ ^ (1 / 2 : ℝ))
    (ha1 : ‖fderiv ℝ a_i x‖ ≤ C_a * δ₁ ^ (1 / 2 : ℝ) * l_inv)
    (ha2 : ‖iteratedFDeriv ℝ 2 a_i x‖ ≤ C_a * δ₁ ^ (1 / 2 : ℝ) * l_inv ^ 2)
    (ha3 : ‖iteratedFDeriv ℝ 3 a_i x‖ ≤ C_a * δ₁ ^ (1 / 2 : ℝ) * l_inv ^ 3)
    (hv1 : ‖fderiv ℝ v_i x‖ ≤ M_v1)
    (hv2 : ‖iteratedFDeriv ℝ 2 v_i x‖ ≤ C_v2 * δ₁ ^ (1 / 2 : ℝ) * μ_prev)
    (hv3 : ‖iteratedFDeriv ℝ 3 v_i x‖ ≤ C_v3 * δ₁ ^ (1 / 2 : ℝ) * (μ_prev * l_inv + μ_prev ^ 2)) :
    let v_next := corrugationV a_i ξ_i μ_i v_i; let w_next := corrugationW a_i ξ_i μ_i v_i w_i
    |v_next x - v_i x| ≤ C_a * δ₁ ^ (1 / 2 : ℝ) ∧
    ‖fderiv ℝ (fun y ↦ v_next y - v_i y) x‖ ≤ 4 * C_a * δ₁ ^ (1 / 2 : ℝ) ∧
    ‖iteratedFDeriv ℝ 2 (fun y ↦ v_next y - v_i y) x‖ ≤ 48 * C_a * δ₁ ^ (1 / 2 : ℝ) * μ_i ∧
    ‖iteratedFDeriv ℝ 3 (fun y ↦ v_next y - v_i y) x‖ ≤ 512 * C_a * δ₁ ^ (1 / 2 : ℝ) * μ_i ^ 2 ∧
    ‖w_next x - w_i x‖ ≤ C_a * (M_v1 + C_a) * δ₁ ^ (1 / 2 : ℝ) ∧
    ‖fderiv ℝ (fun y ↦ w_next y - w_i y) x‖ ≤
      2 * (2 * C_a * M_v1 + C_a * C_v2 + 2 * C_a ^ 2) * δ₁ ^ (1 / 2 : ℝ) ∧
    ‖iteratedFDeriv ℝ 2 (fun y ↦ w_next y - w_i y) x‖ ≤
      16 * (3 * C_a * M_v1 + 2 * C_a * C_v2 + 2 * C_a * C_v3 + 4 * C_a ^ 2) *
        δ₁ ^ (1 / 2 : ℝ) * μ_i := by
  intro v_next w_next
  have hsq_nn := (Real.rpow_pos_of_pos hδ₁_pos (1 / 2 : ℝ)).le
  have hδ₁_sq : δ₁ ^ (1 / 2 : ℝ) * δ₁ ^ (1 / 2 : ℝ) = δ₁ :=
    (Real.rpow_add hδ₁_pos _ _).symm.trans (by norm_num)
  have hδ1_le : δ₁ ≤ δ₁ ^ (1 / 2 : ℝ) := hδ₁_sq.symm.trans_le
    (mul_le_of_le_one_left hsq_nn (Real.rpow_le_one hδ₁_pos.le hδ₁_le (by norm_num)))
  have hμ_pos := zero_lt_one.trans_le hμ_ge; have hμ_inv_le := inv_le_one_of_one_le₀ hμ_ge
  have hCa_sq_nn := mul_nonneg hC_a hsq_nn
  have hrot : ∀ a b c : ℝ, a * (b * c) = b * c * a := fun _ _ _ ↦ by ring
  have hrot2 : ∀ a b c d : ℝ, a * (b * c * d) = b * c * (a * d) := fun _ _ _ _ ↦ by ring
  have ha_div : ∀ (k : ℕ) {v : ℝ}, v ≤ C_a * δ₁ ^ (1 / 2 : ℝ) * l_inv ^ (k + 1) →
      μ_i⁻¹ * v ≤ C_a * δ₁ ^ (1 / 2 : ℝ) * μ_i ^ k := fun k v hv ↦
    ((mul_le_mul_of_nonneg_left (hv.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hl_inv_nn hlinv_le (k + 1)) hCa_sq_nn)) (by positivity)).trans_eq
      (by rw [pow_succ']; field_simp [hμ_pos.ne']))
  have ha1_div : μ_i⁻¹ * ‖fderiv ℝ a_i x‖ ≤ C_a * δ₁ ^ (1 / 2 : ℝ) := by
    simpa using ha_div 0 (by simpa using ha1)
  have ha1_μ := ha1.trans (mul_le_mul_of_nonneg_left hlinv_le hCa_sq_nn)
  have ha2_div : μ_i⁻¹ * ‖iteratedFDeriv ℝ 2 a_i x‖ ≤ C_a * δ₁ ^ (1 / 2 : ℝ) * μ_i := by
    simpa using ha_div 1 ha2
  have ha2_μ2 := ha2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl_inv_nn hlinv_le 2)
    hCa_sq_nn); have ha3_div := ha_div 2 ha3
  have ha0_sq : |a_i x| ^ 2 ≤ C_a ^ 2 * δ₁ ^ (1 / 2 : ℝ) :=
    ((pow_le_pow_left₀ (abs_nonneg _) ha0 2).trans_eq
      (by rw [mul_pow, sq (δ₁ ^ (1 / 2 : ℝ)), hδ₁_sq])).trans (by gcongr)
  have hd2_vi := hv2.trans (mul_le_mul_of_nonneg_left hμ_prev_le (mul_nonneg hC_v2 hsq_nn))
  have hd3_div : μ_i⁻¹ * ‖iteratedFDeriv ℝ 3 v_i x‖ ≤ (2 * C_v3) * δ₁ ^ (1 / 2 : ℝ) * μ_i := by
    have h3 : μ_prev * l_inv + μ_prev ^ 2 ≤ 2 * μ_i ^ 2 := by
      nlinarith [mul_le_mul hμ_prev_le hlinv_le hl_inv_nn hμ_pos.le,
        pow_le_pow_left₀ hμ_prev_nn hμ_prev_le 2]
    exact (mul_le_mul_of_nonneg_left (hv3.trans (mul_le_mul_of_nonneg_left h3 (by positivity)))
      (by positivity)).trans_eq (by field_simp [hμ_pos.ne'])
  have hprod : ∀ {C p q : ℝ}, 0 ≤ C → 0 ≤ q → p ≤ C_a * δ₁ ^ (1 / 2 : ℝ) →
      q ≤ C * δ₁ ^ (1 / 2 : ℝ) * μ_i → p * q ≤ C_a * C * δ₁ ^ (1 / 2 : ℝ) * μ_i :=
    fun {C p q} _ hq hp hqv ↦ ((mul_le_mul hp hqv hq hCa_sq_nn).trans_eq
      (by rw [show (C_a * δ₁ ^ (1 / 2 : ℝ)) * (C * δ₁ ^ (1 / 2 : ℝ) * μ_i) =
        C_a * C * (δ₁ ^ (1 / 2 : ℝ) * δ₁ ^ (1 / 2 : ℝ)) * μ_i by ring, hδ₁_sq])).trans (by gcongr)
  have hprod_inv : ∀ {C p q : ℝ}, 0 ≤ C → 0 ≤ q → p ≤ C_a * δ₁ ^ (1 / 2 : ℝ) →
      q ≤ C * δ₁ ^ (1 / 2 : ℝ) * μ_i → μ_i⁻¹ * p * q ≤ C_a * C * δ₁ ^ (1 / 2 : ℝ) :=
    fun {C p q} hC hq hp hqv ↦ (mul_assoc μ_i⁻¹ p q).symm ▸ ((mul_le_mul_of_nonneg_left
      (hprod hC hq hp hqv) (by positivity)).trans_eq (by field_simp [hμ_pos.ne']))
  have hmv : ∀ {p : ℝ}, 0 ≤ p → p ≤ C_a * δ₁ ^ (1 / 2 : ℝ) * μ_i →
      p * ‖fderiv ℝ v_i x‖ ≤ C_a * M_v1 * δ₁ ^ (1 / 2 : ℝ) * μ_i := fun _ hp ↦
    (mul_le_mul hp hv1 (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hmv0 : ∀ {p : ℝ}, p ≤ C_a * δ₁ ^ (1 / 2 : ℝ) →
      p * ‖fderiv ℝ v_i x‖ ≤ C_a * M_v1 * δ₁ ^ (1 / 2 : ℝ) := fun hp ↦
    (mul_le_mul hp hv1 (norm_nonneg _) hCa_sq_nn).trans_eq (by ring)
  have hw0_sum : |a_i x| * ‖fderiv ℝ v_i x‖ + |a_i x| ^ 2 ≤ C_a * (M_v1 + C_a) * δ₁ ^ (1 / 2 : ℝ) :=
    by linarith [hmv0 ha0, ha0_sq]
  have hw1_sum : |a_i x| * ‖fderiv ℝ v_i x‖ + μ_i⁻¹ * ‖fderiv ℝ a_i x‖ * ‖fderiv ℝ v_i x‖ +
      μ_i⁻¹ * |a_i x| * ‖iteratedFDeriv ℝ 2 v_i x‖ + |a_i x| ^ 2 +
      μ_i⁻¹ * |a_i x| * ‖fderiv ℝ a_i x‖ ≤
      (2 * C_a * M_v1 + C_a * C_v2 + 2 * C_a ^ 2) * δ₁ ^ (1 / 2 : ℝ) := by
    linarith [hmv0 ha0, hmv0 ha1_div, hprod_inv hC_v2 (norm_nonneg _) ha0 hd2_vi, ha0_sq,
      (by rw [sq]; exact hprod_inv hC_a (norm_nonneg _) ha0 ha1_μ :
        μ_i⁻¹ * |a_i x| * ‖fderiv ℝ a_i x‖ ≤ C_a ^ 2 * δ₁ ^ (1 / 2 : ℝ))]
  refine ⟨(abs_corrugationV_sub_le a_i ξ_i v_i x hμ_pos).trans ((mul_le_mul_of_nonneg_left ha0
      (by positivity)).trans (mul_le_of_le_one_left hCa_sq_nn hμ_inv_le)),
    (norm_fderiv_corrugationV_sub_le v_i (ha_cd.of_le (by norm_num)) hξ hμ_pos).trans
      (by linarith [ha0, ha1_div]),
    (norm_iteratedFDeriv_two_corrugationV_sub_le v_i (ha_cd.of_le (by norm_num)) hξ hμ_pos).trans
      (by linarith [(mul_le_mul_of_nonneg_left ha0 hμ_pos.le).trans_eq (hrot _ _ _), ha1_μ,
        ha2_div]),
    (norm_iteratedFDeriv_three_corrugationV_sub_le v_i ha_cd hξ hμ_pos).trans
      (by linarith [(mul_le_mul_of_nonneg_left ha0 (sq_nonneg μ_i)).trans_eq (hrot _ _ _),
        (mul_le_mul_of_nonneg_left ha1_μ hμ_pos.le).trans_eq (hrot2 _ _ _ _), ha2_μ2, ha3_div]),
    (norm_corrugationW_sub_le a_i v_i w_i x hξ hμ_pos).trans ((mul_le_mul_of_nonneg_left hw0_sum
      (by positivity)).trans (mul_le_of_le_one_left (by positivity) hμ_inv_le)),
    (norm_fderiv_corrugationW_sub_le w_i (ha_cd.of_le (by norm_num)) (hv_cd.of_le (by norm_num))
      hξ hμ_pos).trans (by linarith [hw1_sum]), ?_⟩
  have ht6 : μ_i⁻¹ * |a_i x| * ‖iteratedFDeriv ℝ 3 v_i x‖ ≤
      2 * (C_a * C_v3) * δ₁ ^ (1 / 2 : ℝ) * μ_i :=
    (by ring : μ_i⁻¹ * |a_i x| * ‖iteratedFDeriv ℝ 3 v_i x‖ =
      |a_i x| * (μ_i⁻¹ * ‖iteratedFDeriv ℝ 3 v_i x‖)) ▸
      ((hprod (by positivity) (by positivity) ha0 hd3_div).trans_eq (by ring))
  refine (norm_iteratedFDeriv_two_corrugationW_sub_le w_i (ha_cd.of_le (by norm_num))
    hv_cd hξ hμ_pos).trans ?_
  linarith [hmv (by positivity) ((mul_le_mul_of_nonneg_left ha0 hμ_pos.le).trans_eq (hrot _ _ _)),
    hmv (norm_nonneg _) ha1_μ, hprod hC_v2 (norm_nonneg _) ha0 hd2_vi,
    hmv (by positivity) ha2_div, hprod hC_v2 (norm_nonneg _) ha1_div hd2_vi, ht6,
    (mul_le_mul_of_nonneg_left ha0_sq hμ_pos.le).trans_eq (hrot _ _ _),
    (by rw [sq]; exact hprod hC_a (norm_nonneg _) ha0 ha1_μ :
      |a_i x| * ‖fderiv ℝ a_i x‖ ≤ C_a ^ 2 * δ₁ ^ (1 / 2 : ℝ) * μ_i),
    (by rw [sq, ← mul_assoc, sq]; exact hprod hC_a (norm_nonneg _) ha1_div ha1_μ :
      μ_i⁻¹ * ‖fderiv ℝ a_i x‖ ^ 2 ≤ C_a ^ 2 * δ₁ ^ (1 / 2 : ℝ) * μ_i),
    (by rw [mul_comm μ_i⁻¹, mul_assoc, sq]; exact hprod hC_a (by positivity) ha0 ha2_div :
      μ_i⁻¹ * |a_i x| * ‖iteratedFDeriv ℝ 2 a_i x‖ ≤ C_a ^ 2 * δ₁ ^ (1 / 2 : ℝ) * μ_i)]
/-- Multi-step pointwise induction along `corrugationStepPair` tracking $C^3$ regularity and
bounds on `v_k` and $C^2$ regularity and bounds on `w_k`. -/
theorem convexIntegration_stage_step {n N : ℕ}
    {a : Fin N → EuclideanSpace ℝ (Fin n) → ℝ} {ξ : Fin N → EuclideanSpace ℝ (Fin n)}
    {μ : Fin N → ℝ} {μ_step : Fin (N + 1) → ℝ} {v₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    {w₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    {δ₁ l_inv C_v0 C_a M_v0 μ_top : ℝ} (hδ₁_pos : 0 < δ₁) (hδ₁_le : δ₁ ≤ 1)
    (hl_inv_nn : 0 ≤ l_inv) (hC_v0 : 0 ≤ C_v0) (hC_a : 0 ≤ C_a) (hM_v0 : 0 ≤ M_v0)
    (hξ : ∀ i : Fin N, ‖ξ i‖ ≤ 1) (hμ_ge : ∀ i : Fin N, 1 ≤ μ i)
    (hμ_linv : ∀ i : Fin N, l_inv ≤ μ i) (hμ_succ : ∀ i : Fin N, μ_step i.succ = μ i)
    (hμ_le : ∀ i : Fin N, μ_step i.castSucc ≤ μ i) (hμ_step0 : 0 ≤ μ_step 0)
    (hμ_top : ∀ i : Fin N, μ i ≤ μ_top) (hμ0_top : μ_step 0 ≤ μ_top)
    (ha_cd : ∀ i : Fin N, ContDiffAt ℝ 3 (a i) x)
    (hv₀_cd : ContDiffAt ℝ 3 v₀ x) (hw₀_cd : ContDiffAt ℝ 2 w₀ x)
    (ha0 : ∀ i : Fin N, |a i x| ≤ C_a * δ₁ ^ (1 / 2 : ℝ))
    (ha1 : ∀ i : Fin N, ‖fderiv ℝ (a i) x‖ ≤ C_a * δ₁ ^ (1 / 2 : ℝ) * l_inv)
    (ha2 : ∀ i : Fin N, ‖iteratedFDeriv ℝ 2 (a i) x‖ ≤ C_a * δ₁ ^ (1 / 2 : ℝ) * l_inv ^ 2)
    (ha3 : ∀ i : Fin N, ‖iteratedFDeriv ℝ 3 (a i) x‖ ≤ C_a * δ₁ ^ (1 / 2 : ℝ) * l_inv ^ 3)
    (hv₀_1 : ‖fderiv ℝ v₀ x‖ ≤ M_v0)
    (hv₀_2 : ‖iteratedFDeriv ℝ 2 v₀ x‖ ≤ C_v0 * δ₁ ^ (1 / 2 : ℝ) * μ_step 0)
    (hv₀_3 : ‖iteratedFDeriv ℝ 3 v₀ x‖ ≤
      C_v0 * δ₁ ^ (1 / 2 : ℝ) * (μ_step 0 * l_inv + μ_step 0 ^ 2))
    (hw₀_2 : ‖iteratedFDeriv ℝ 2 w₀ x‖ ≤ C_v0 * δ₁ ^ (1 / 2 : ℝ) * μ_step 0) :
    let step := corrugationStepPair a ξ μ v₀ w₀
    let M_v1 := M_v0 + (N : ℝ) * (4 * C_a); let C_v2 := C_v0 + (N : ℝ) * 48 * C_a
    let C_v3 := C_v0 + (N : ℝ) * 512 * C_a
    let C_w1 := 2 * (2 * C_a * M_v1 + C_a * C_v2 + 2 * C_a ^ 2)
    let C_w2 := 16 * (3 * C_a * M_v1 + 2 * C_a * C_v2 + 2 * C_a * C_v3 + 4 * C_a ^ 2)
    ∀ k : Fin (N + 1),
      ContDiffAt ℝ 3 (step k).1 x ∧ ContDiffAt ℝ 2 (step k).2 x ∧
      |(step k).1 x - v₀ x| ≤ (k.1 : ℝ) * C_a * δ₁ ^ (1 / 2 : ℝ) ∧
      ‖fderiv ℝ (fun y ↦ (step k).1 y - v₀ y) x‖ ≤ (k.1 : ℝ) * (4 * C_a) * δ₁ ^ (1 / 2 : ℝ) ∧
      ‖iteratedFDeriv ℝ 2 (step k).1 x‖ ≤ (C_v0 + (k.1 : ℝ) * 48 * C_a) * δ₁ ^ (1 / 2 : ℝ) *
        μ_step k ∧
      ‖iteratedFDeriv ℝ 3 (step k).1 x‖ ≤ (C_v0 + (k.1 : ℝ) * 512 * C_a) * δ₁ ^ (1 / 2 : ℝ) *
        (μ_step k * l_inv + μ_step k ^ 2) ∧
      ‖(step k).2 x - w₀ x‖ ≤ (k.1 : ℝ) * C_a * (M_v1 + C_a) * δ₁ ^ (1 / 2 : ℝ) ∧
      ‖fderiv ℝ (fun y ↦ (step k).2 y - w₀ y) x‖ ≤ (k.1 : ℝ) * C_w1 * δ₁ ^ (1 / 2 : ℝ) ∧
      ‖iteratedFDeriv ℝ 2 (step k).2 x‖ ≤ (C_v0 + (k.1 : ℝ) * C_w2) * δ₁ ^ (1 / 2 : ℝ) * μ_top := by
  intro step M_v1 C_v2 C_v3 C_w1 C_w2 k
  have hsq_nn := (Real.rpow_pos_of_pos hδ₁_pos (1 / 2 : ℝ)).le
  have hsq_le_one : δ₁ ^ (1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one hδ₁_pos.le hδ₁_le (by norm_num)
  have hMv1_nn : 0 ≤ M_v1 := add_nonneg hM_v0 (by positivity)
  have hCv2_nn : 0 ≤ C_v2 := add_nonneg hC_v0 (by positivity)
  have hCv3_nn : 0 ≤ C_v3 := add_nonneg hC_v0 (by positivity)
  have hCw2_nn : 0 ≤ C_w2 := by dsimp only [C_w2]; positivity
  have hμ_step_nn : ∀ j : Fin (N + 1), 0 ≤ μ_step j := fun j ↦
    j.cases hμ_step0 fun i ↦ (hμ_succ i).symm ▸ zero_le_one.trans (hμ_ge i)
  have hreg_all := contDiffAt_corrugationStepPair_three_two ξ μ ha_cd hv₀_cd hw₀_cd
  induction k using Fin.induction with
  | zero =>
    have h0 := corrugationStepPair_zero a ξ μ v₀ w₀
    have hv₀_0 : (step 0).1 = v₀ := congrArg Prod.fst h0
    have hw₀_0 : (step 0).2 = w₀ := congrArg Prod.snd h0
    refine ⟨(hreg_all 0).1, (hreg_all 0).2, by simp [hv₀_0], by simp [hv₀_0],
      by simpa [hv₀_0] using hv₀_2, by simpa [hv₀_0] using hv₀_3, by simp [hw₀_0], by simp [hw₀_0],
      by simpa [hw₀_0] using (hw₀_2.trans (mul_le_mul_of_nonneg_left hμ0_top (by positivity)))⟩
  | succ i ih =>
    rcases ih with ⟨hv_prev_cd, hw_prev_cd, ih_v0, ih_v1, ih_v2, ih_v3, ih_w0, ih_w1, ih_w2⟩
    obtain ⟨hv_succ_cd, hw_succ_cd⟩ := hreg_all i.succ
    have hsucc_eq := corrugationStepPair_succ a ξ μ v₀ w₀ i
    have hv_succ_def : (step i.succ).1 = corrugationV (a i) (ξ i) (μ i) (step i.castSucc).1 :=
      congrArg Prod.fst hsucc_eq
    have hw_succ_def : (step i.succ).2 =
        corrugationW (a i) (ξ i) (μ i) (step i.castSucc).1 (step i.castSucc).2 :=
      congrArg Prod.snd hsucc_eq
    have hi_le_N : ((i.castSucc : Fin (N + 1)).1 : ℝ) ≤ (N : ℝ) := by
      simp only [Fin.val_castSucc]; exact_mod_cast i.isLt.le
    have hμprev_nn := hμ_step_nn i.castSucc; have hμprev_le := hμ_le i
    have hμi_pos := zero_lt_one.trans_le (hμ_ge i)
    have h_fderiv_vi : ‖fderiv ℝ (step i.castSucc).1 x‖ ≤ M_v1 := by
      rw [show (step i.castSucc).1 = (fun y ↦ (step i.castSucc).1 y - v₀ y) + v₀ from
          funext fun _ ↦ (sub_add_cancel _ _).symm,
        fderiv_add ((hv_prev_cd.sub hv₀_cd).differentiableAt (by norm_num))
          (hv₀_cd.differentiableAt (by norm_num))]
      have h1 := ih_v1.trans ((mul_le_mul (mul_le_mul_of_nonneg_right hi_le_N (by positivity))
        hsq_le_one hsq_nn (by positivity)).trans_eq (mul_one _))
      exact (norm_add_le _ _).trans (by dsimp only [M_v1]; linarith [h1, hv₀_1])
    obtain ⟨hv_step0, hv_step1, hv_step2, hv_step3, hw_step0, hw_step1, hw_step2⟩ :=
      convexIntegration_one_step (w_i := (step i.castSucc).2) (C_v2 := C_v2) (C_v3 := C_v3)
        hδ₁_pos hδ₁_le hl_inv_nn hC_a hMv1_nn hCv2_nn hCv3_nn (hξ i) (hμ_ge i) (hμ_linv i)
        hμprev_nn hμprev_le (ha_cd i) hv_prev_cd (ha0 i) (ha1 i) (ha2 i) (ha3 i) h_fderiv_vi
        (ih_v2.trans (by dsimp only [C_v2]; gcongr)) (ih_v3.trans (by dsimp only [C_v3]; gcongr))
    rw [← hv_succ_def] at hv_step0 hv_step1 hv_step2 hv_step3
    rw [← hw_succ_def] at hw_step0 hw_step1 hw_step2
    let dv := fun y ↦ (step i.succ).1 y - (step i.castSucc).1 y
    let dw := fun y ↦ (step i.succ).2 y - (step i.castSucc).2 y
    have hv_eq : (step i.succ).1 = (step i.castSucc).1 + dv := funext fun _ ↦ by dsimp [dv]; ring
    have hw_eq : (step i.succ).2 = (step i.castSucc).2 + dw := funext fun _ ↦ by dsimp [dw]; abel
    have hdv_cd := hv_succ_cd.sub hv_prev_cd; have hdw_cd := hw_succ_cd.sub hw_prev_cd
    have hi_cast : ((i.succ : Fin (N + 1)).1 : ℝ) = ((i.castSucc : Fin (N + 1)).1 : ℝ) + 1 := by
      push_cast [Fin.val_succ, Fin.val_castSucc]; rfl
    change ‖fderiv ℝ dw x‖ ≤ C_w1 * δ₁ ^ (1 / 2 : ℝ) at hw_step1
    change ‖iteratedFDeriv ℝ 2 dw x‖ ≤ C_w2 * δ₁ ^ (1 / 2 : ℝ) * μ i at hw_step2
    refine ⟨hv_succ_cd, hw_succ_cd, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [show (step i.succ).1 x - v₀ x = dv x + ((step i.castSucc).1 x - v₀ x) by dsimp [dv]; ring]
      exact (abs_add_le _ _).trans ((add_le_add hv_step0 ih_v0).trans_eq (by rw [hi_cast]; ring))
    · exact (norm_fderiv_sub_triangle (hdv_cd.of_le (by norm_num))
        ((hv_prev_cd.sub hv₀_cd).of_le (by norm_num))).trans
        ((add_le_add hv_step1 ih_v1).trans_eq (by rw [hi_cast]; ring))
    · rw [hv_eq, iteratedFDeriv_add_apply (hv_prev_cd.of_le (by norm_num))
        (hdv_cd.of_le (by norm_num)), hμ_succ i]
      exact (norm_add_le _ _).trans ((add_le_add (ih_v2.trans
        (mul_le_mul_of_nonneg_left hμprev_le (by positivity))) hv_step2).trans_eq
        (by rw [hi_cast]; ring))
    · rw [hv_eq, iteratedFDeriv_add_apply hv_prev_cd hdv_cd, hμ_succ i]
      have hμ_add := add_le_add (mul_le_mul_of_nonneg_right hμprev_le hl_inv_nn)
        (pow_le_pow_left₀ hμprev_nn hμprev_le 2)
      exact (norm_add_le _ _).trans ((add_le_add (ih_v3.trans (mul_le_mul_of_nonneg_left
        hμ_add (by positivity))) (hv_step3.trans (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (mul_nonneg hμi_pos.le hl_inv_nn)) (by positivity)))).trans_eq
        (by rw [hi_cast]; ring))
    · rw [show (step i.succ).2 x - w₀ x = dw x + ((step i.castSucc).2 x - w₀ x) by dsimp [dw]; abel]
      exact (norm_add_le _ _).trans ((add_le_add hw_step0 ih_w0).trans_eq (by rw [hi_cast]; ring))
    · exact (norm_fderiv_sub_triangle (hdw_cd.of_le (by norm_num))
        ((hw_prev_cd.sub hw₀_cd).of_le (by norm_num))).trans
        ((add_le_add hw_step1 ih_w1).trans_eq (by rw [hi_cast]; ring))
    · rw [hw_eq, iteratedFDeriv_add_apply hw_prev_cd hdw_cd]
      exact (norm_add_le _ _).trans ((add_le_add ih_w2 (hw_step2.trans (mul_le_mul_of_nonneg_left
        (hμ_top i) (mul_nonneg hCw2_nn hsq_nn)))).trans_eq (by rw [hi_cast]; ring))
end MultiStepStageBounds

section Proposition1
private abbrev bumpPhi (n m : ℕ) : ℝ :=
  MeasureTheory.mollifierDerivConst
    (MeasureTheory.normalizedRadialBump : EuclideanSpace ℝ (Fin n) → ℝ) m
private abbrev bumpComm (n m : ℕ) : ℝ :=
  MeasureTheory.mollifierCommutatorConst
    (MeasureTheory.normalizedRadialBump : EuclideanSpace ℝ (Fin n) → ℝ) m
private def bumpCl (n : ℕ) : ℝ := 1 + bumpComm n 0
private def bumpB0 (n : ℕ) : ℝ :=
  1 + max (bumpPhi n 1 + (1 / 2 : ℝ) * bumpComm n 1)
    (max (bumpPhi n 2 + (1 / 2 : ℝ) * bumpComm n 2) (bumpPhi n 3 + (1 / 2 : ℝ) * bumpComm n 3))
private def stageTildeD {n : ℕ} (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (Vq : EuclideanSpace ℝ (Fin n) → ℝ) (Wq : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (l δ₂ : ℝ) (y : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  mollifyMat l A y - (1 / 2 : ℝ) • gradOuter (mollifyScalar l Vq) y -
    symGrad (mollifyVec l Wq) y - δ₂ • (1 : Matrix (Fin n) (Fin n) ℝ)
private lemma bumpPhi_zero (n : ℕ) : bumpPhi n 0 = 1 :=
  MeasureTheory.mollifierDerivConst_zero_of_nonneg MeasureTheory.normalizedRadialBump_nonneg
    MeasureTheory.integral_normalizedRadialBump
private lemma one_le_bumpCl (n : ℕ) : 1 ≤ bumpCl n :=
  le_add_of_nonneg_right (MeasureTheory.mollifierCommutatorConst_nonneg _ 0)
private lemma one_le_bumpB0 (n : ℕ) : 1 ≤ bumpB0 n := le_add_of_nonneg_right (le_max_of_le_left
  (add_nonneg (MeasureTheory.mollifierDerivConst_nonneg _ 1)
    (mul_nonneg (by norm_num) (MeasureTheory.mollifierCommutatorConst_nonneg _ 1))))
private lemma bumpPhi_add_comm_le_bumpB0 {n m : ℕ} (hm1 : 1 ≤ m) (hm3 : m ≤ 3) :
    bumpPhi n m + (1 / 2 : ℝ) * bumpComm n m ≤ bumpB0 n := by
  dsimp only [bumpB0]; interval_cases m <;> grind
private lemma symGrad_entry_eq {n : ℕ}
    (W : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    (fun y ↦ symGrad W y i j) = fun y ↦ (1 / 2 : ℝ) *
      (partialDeriv i (fun z ↦ W z j) y + partialDeriv j (fun z ↦ W z i) y) :=
  funext fun y ↦ by simp [symGrad_apply, partialDeriv_apply]
private lemma contDiff_symGrad_entry {n : ℕ} {m : WithTop ℕ∞}
    {W : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hW : ContDiff ℝ (m + 1) W) (i j : Fin n) : ContDiff ℝ m (fun y ↦ symGrad W y i j) :=
  symGrad_entry_eq W i j ▸ contDiff_const.mul
    ((contDiff_partialDeriv ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp hW) i).add
      (contDiff_partialDeriv ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hW) j))
private lemma norm_iteratedFDeriv_toEntryFun_le {n m : ℕ}
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {x : EuclideanSpace ℝ (Fin n)}
    {B : ℝ} (hB : 0 ≤ B) (hM : ∀ i j, ContDiff ℝ m (fun y ↦ M y i j))
    (hbnd : ∀ i j, ‖iteratedFDeriv ℝ m (fun y ↦ M y i j) x‖ ≤ B) :
    ‖iteratedFDeriv ℝ m (fun y ↦ toEntryFun (M y)) x‖ ≤ B := by
  let F : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ := fun y ↦ toEntryFun (M y)
  have hF_cd : ContDiff ℝ m F := contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun j ↦ by
    simpa [F, toEntryFun_apply] using hM i j
  refine ContinuousMultilinearMap.opNorm_le_bound hB fun v ↦ ?_
  have hBprod := mul_nonneg hB (Finset.prod_nonneg (s := Finset.univ) fun i _ ↦ norm_nonneg (v i))
  rw [pi_norm_le_iff_of_nonneg hBprod]; intro i; rw [pi_norm_le_iff_of_nonneg hBprod]; intro j
  let p : (Fin n → Fin n → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ Fin n → ℝ) i)
  have hcomp := p.iteratedFDeriv_comp_left (hF_cd.contDiffAt (x := x)) le_rfl
  rw [show (⇑p ∘ F) = fun y ↦ M y i j from funext fun y ↦ by simp [p, F, toEntryFun_apply]] at hcomp
  rw [show (iteratedFDeriv ℝ m F x v) i j = iteratedFDeriv ℝ m (fun y ↦ M y i j) x v from by
    simpa [p] using (DFunLike.congr_fun hcomp v).symm]
  exact ((iteratedFDeriv ℝ m (fun y ↦ M y i j) x).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (hbnd i j) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))
private lemma tildeD_sub_eq_mollify {n : ℕ}
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} (hA_cont : Continuous A)
    {Vq : EuclideanSpace ℝ (Fin n) → ℝ} {Wq : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hVq_cd : ContDiff ℝ 2 Vq) (hWq_cd : ContDiff ℝ 2 Wq) {l δ₁ δ₂ : ℝ} (hl : 0 < l)
    (x : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    let Dq : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ := fun y ↦
      A y - (1 / 2 : ℝ) • gradOuter Vq y - symGrad Wq y - δ₁ • (1 : Matrix (Fin n) (Fin n) ℝ)
    stageTildeD A Vq Wq l δ₂ x i j - (δ₁ • (1 : Matrix (Fin n) (Fin n) ℝ)) i j =
      mollifyMat l Dq x i j +
        (1 / 2 : ℝ) * (mollifyScalar l (fun y ↦ partialDeriv i Vq y * partialDeriv j Vq y) x -
          mollifyScalar l (partialDeriv i Vq) x * mollifyScalar l (partialDeriv j Vq) x) -
        (δ₂ • (1 : Matrix (Fin n) (Fin n) ℝ)) i j := by
  intro Dq
  have hφ_c := (MeasureTheory.contDiff_normalizedRadialBump (n := 0)
    (E := EuclideanSpace ℝ (Fin n))).continuous
  have hφ_s : ∀ w : EuclideanSpace ℝ (Fin n), 1 ≤ ‖w‖ → MeasureTheory.normalizedRadialBump w = 0 :=
    fun _ ↦ MeasureTheory.normalizedRadialBump_eq_zero_of_one_le_norm
  let fA := fun y ↦ A y i j; let fsym := fun y ↦ symGrad Wq y i j
  let fgo := fun y ↦ (1 / 2 : ℝ) * (partialDeriv i Vq y * partialDeriv j Vq y)
  let id_ij : ℝ := (1 : Matrix (Fin n) (Fin n) ℝ) i j
  have hA_loc : LocallyIntegrable fA volume :=
    ((continuous_apply j).comp ((continuous_apply i).comp hA_cont)).locallyIntegrable
  have hdv_c := fun k ↦ (contDiff_partialDeriv (m := 1) hVq_cd k).continuous
  have hgo_loc : LocallyIntegrable fgo volume :=
    (continuous_const.mul ((hdv_c i).mul (hdv_c j))).locallyIntegrable
  have hdw_cd : ∀ k, ContDiff ℝ 2 (fun z ↦ Wq z k) := fun k ↦
    (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp hWq_cd
  have hsym_loc : LocallyIntegrable fsym volume :=
    (contDiff_symGrad_entry (m := 1) hWq_cd i j).continuous.locallyIntegrable
  have hpd : ∀ (g : EuclideanSpace ℝ (Fin n) → ℝ), ContDiff ℝ 2 g → ∀ k : Fin n,
      partialDeriv k (mollifyScalar l g) x = mollifyScalar l (partialDeriv k g) x := fun g hg k ↦ by
    rw [partialDeriv_apply, fderiv_mollifyScalar_eq_mollify hl isOpen_univ (subset_univ _)
      (hg.contDiffOn.of_le one_le_two)]; congr 1; ext z; exact (partialDeriv_apply k g z).symm
  have hmoll_Dq : mollifyMat l Dq x i j = mollifyMat l A x i j -
      (1 / 2 : ℝ) * mollifyScalar l (fun y ↦ partialDeriv i Vq y * partialDeriv j Vq y) x -
      mollifyScalar l fsym x - δ₁ * id_ij := by
    have hsplit : (fun y ↦ Dq y i j) = fun z ↦ (fA - fgo - fsym) z - (fun _ ↦ δ₁ * id_ij) z := by
      ext y; simp [Dq, fA, fgo, fsym, gradOuter_apply, id_ij]
    rw [mollifyMat_apply, hsplit, mollifyScalar_apply,
      MeasureTheory.radialMollification_sub hl hφ_c hφ_s ((hA_loc.sub hgo_loc).sub hsym_loc)
        (locallyIntegrable_const _) x,
      MeasureTheory.radialMollification_const_of_integral_eq_one hl
        MeasureTheory.integral_normalizedRadialBump _ x,
      show (fA - fgo - fsym) = fun z ↦ (fA - fgo) z - fsym z from rfl,
      MeasureTheory.radialMollification_sub hl hφ_c hφ_s (hA_loc.sub hgo_loc) hsym_loc x,
      show (fA - fgo) = fun z ↦ fA z - fgo z from rfl,
      MeasureTheory.radialMollification_sub hl hφ_c hφ_s hA_loc hgo_loc x]
    dsimp only [fA, fgo]; rw [MeasureTheory.radialMollification_const_mul, ← mollifyScalar_apply,
      ← mollifyMat_apply, ← mollifyScalar_apply, ← mollifyScalar_apply]
  have hmoll_sym : mollifyScalar l fsym x = symGrad (mollifyVec l Wq) x i j := by
    have hdw_loc : ∀ r s, LocallyIntegrable (partialDeriv r fun z ↦ Wq z s) volume := fun r s ↦
      (contDiff_partialDeriv (m := 1) (hdw_cd s) r).continuous.locallyIntegrable
    rw [show fsym = _ from symGrad_entry_eq Wq i j, mollifyScalar_apply,
      MeasureTheory.radialMollification_const_mul,
      MeasureTheory.radialMollification_add hl hφ_c hφ_s (hdw_loc i j) (hdw_loc j i) x,
      ← mollifyScalar_apply, ← mollifyScalar_apply, ← hpd _ (hdw_cd j) i, ← hpd _ (hdw_cd i) j]
    simp only [symGrad_apply, partialDeriv_apply, mollifyVec_apply]
  dsimp only [stageTildeD]; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    gradOuter_apply, hpd Vq hVq_cd i, hpd Vq hVq_cd j]
  rw [hmoll_Dq, hmoll_sym]; dsimp only [id_ij]; ring
private lemma tildeD_bounds {n : ℕ} {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hA_cont : Continuous A) (hA_symm : ∀ x, (A x).IsSymm)
    {Vq : EuclideanSpace ℝ (Fin n) → ℝ} {Wq : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hVq_cd : ContDiff ℝ 2 Vq) (hWq_cd : ContDiff ℝ 2 Wq)
    {σstar δ₁ δ₂ mu0 l : ℝ} (hσstar0 : 0 < σstar) (hσstar_half : σstar < 1 / 2)
    (hδ₁_pos : 0 < δ₁) (hδ₂_pos : 0 < δ₂) (hδ₂_le : δ₂ ≤ (σstar / 3) * δ₁)
    (hmu0_pos : 0 < mu0) (hl_def : l = (σstar / 3) / (bumpCl n * mu0))
    (hK_d2 : ∀ x, ‖iteratedFDeriv ℝ 2 Vq x‖ ≤ δ₁ ^ (1 / 2 : ℝ) * mu0)
    (hDq_bnd : ∀ x i j, |(A x - (1 / 2 : ℝ) • gradOuter Vq x - symGrad Wq x -
      δ₁ • (1 : Matrix (Fin n) (Fin n) ℝ)) i j| ≤ (σstar / 3) * δ₁) :
    let F : EuclideanSpace ℝ (Fin n) → (Fin n → Fin n → ℝ) :=
      fun y ↦ toEntryFun (δ₁⁻¹ • stageTildeD A Vq Wq l δ₂ y)
    ContDiff ℝ ∞ F ∧ (∀ x, (δ₁⁻¹ • stageTildeD A Vq Wq l δ₂ x).IsSymm) ∧
    (∀ x i j, |(δ₁⁻¹ • stageTildeD A Vq Wq l δ₂ x) i j -
      (1 : Matrix (Fin n) (Fin n) ℝ) i j| ≤ σstar) ∧
    (∀ x, ‖fderiv ℝ F x‖ ≤ bumpB0 n * (σstar / 3) * l⁻¹) ∧
    (∀ x, ‖iteratedFDeriv ℝ 2 F x‖ ≤ bumpB0 n * (σstar / 3) * l⁻¹ ^ 2) ∧
    (∀ x, ‖iteratedFDeriv ℝ 3 F x‖ ≤ bumpB0 n * (σstar / 3) * l⁻¹ ^ 3) := by
  intro F; set σ := σstar / 3; have hσ_pos : 0 < σ := by positivity
  have hσ_le_one : σ ≤ 1 := by dsimp only [σ]; linarith
  have hCl_ge := one_le_bumpCl n; have hCl_pos := zero_lt_one.trans_le hCl_ge
  have hl_pos : 0 < l := by rw [hl_def]; positivity
  have hmu0_l : mu0 * l = σ / bumpCl n := by rw [hl_def]; field_simp
  have hδ₁_sq : δ₁ ^ (1 / 2 : ℝ) * δ₁ ^ (1 / 2 : ℝ) = δ₁ :=
    (Real.rpow_add hδ₁_pos _ _).symm.trans (by norm_num)
  have hA_loc : ∀ i j, LocallyIntegrable (fun y ↦ A y i j) volume := fun i j ↦
    ((continuous_apply j).comp ((continuous_apply i).comp hA_cont)).locallyIntegrable
  have hv₀_cd := contDiff_mollifyScalar hl_pos hVq_cd.continuous.locallyIntegrable
  have hw₀_cd := contDiff_mollifyVec hl_pos hWq_cd.continuous.locallyIntegrable
  have hF_entry_cd : ∀ i j, ContDiff ℝ ∞ (fun y ↦ (δ₁⁻¹ • stageTildeD A Vq Wq l δ₂ y) i j) :=
    fun i j ↦ by
      rw [show (fun y ↦ (δ₁⁻¹ • stageTildeD A Vq Wq l δ₂ y) i j) = fun y ↦
          δ₁⁻¹ * (mollifyMat l A y i j - (1 / 2 : ℝ) * (partialDeriv i (mollifyScalar l Vq) y *
            partialDeriv j (mollifyScalar l Vq) y) - symGrad (mollifyVec l Wq) y i j -
            δ₂ * (1 : Matrix (Fin n) (Fin n) ℝ) i j) from funext fun y ↦ by
          simp [stageTildeD, gradOuter_apply]]
      exact contDiff_const.mul ((((contDiff_mollifyMat_entry hl_pos (hA_loc i j)).sub
        (contDiff_const.mul ((contDiff_partialDeriv (m := ∞) hv₀_cd i).mul
          (contDiff_partialDeriv (m := ∞) hv₀_cd j)))).sub
        (contDiff_symGrad_entry (m := ∞) (by simpa using hw₀_cd) i j)).sub contDiff_const)
  let Dq : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ := fun y ↦
    A y - (1 / 2 : ℝ) • gradOuter Vq y - symGrad Wq y - δ₁ • (1 : Matrix (Fin n) (Fin n) ℝ)
  let comm_fn : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ := fun i j y ↦
    mollifyScalar l (fun z ↦ partialDeriv i Vq z * partialDeriv j Vq z) y -
      mollifyScalar l (partialDeriv i Vq) y * mollifyScalar l (partialDeriv j Vq) y
  have hdv_cd := fun i ↦ contDiff_partialDeriv (m := 1) hVq_cd i
  have hDq_loc : ∀ i j, LocallyIntegrable (fun y ↦ Dq y i j) volume := fun i j ↦ by
    rw [show (fun y ↦ Dq y i j) = fun y ↦ A y i j - (1 / 2 : ℝ) * (partialDeriv i Vq y *
        partialDeriv j Vq y) - symGrad Wq y i j - δ₁ * (1 : Matrix (Fin n) (Fin n) ℝ) i j from
        funext fun y ↦ by simp [Dq, gradOuter_apply]]
    exact ((((continuous_apply j).comp ((continuous_apply i).comp hA_cont)).sub
      (continuous_const.mul ((hdv_cd i).continuous.mul (hdv_cd j).continuous))).sub
      (contDiff_symGrad_entry (m := 1) hWq_cd i j).continuous).sub continuous_const
      |>.locallyIntegrable
  have hdv_bnd : ∀ i z, ‖fderiv ℝ (partialDeriv i Vq) z‖ ≤ δ₁ ^ (1 / 2 : ℝ) * mu0 := fun i z ↦ by
    rw [show partialDeriv i Vq = fun y ↦ fderiv ℝ Vq y (EuclideanSpace.single i 1) from
      funext fun y ↦ partialDeriv_apply i Vq y]
    exact (norm_fderiv_fderiv_apply_le isOpen_univ (subset_univ _) hVq_cd.contDiffOn
      (by positivity) (fun w _ ↦ hK_d2 w) (mem_univ z) (EuclideanSpace.single i 1)).trans_eq
      (by simp [PiLp.norm_single])
  have hcomm_bnd : ∀ (m : ℕ) (x : EuclideanSpace ℝ (Fin n)) (i j : Fin n),
      ‖iteratedFDeriv ℝ m (comm_fn i j) x‖ ≤
        bumpComm n m * δ₁ * (σ / bumpCl n) ^ 2 * l ^ (-(m : ℝ)) := fun m x i j ↦
    (norm_iteratedFDeriv_mollifierCommutator_scalar_le (m := m) (x₀ := x) hl_pos
      (hdv_cd i).continuous.locallyIntegrable (hdv_cd j).continuous.locallyIntegrable
      ((hdv_cd i).continuous.mul (hdv_cd j).continuous).locallyIntegrable
      (fun z _ ↦ (hdv_cd i).differentiable one_ne_zero z)
      (fun z _ ↦ (hdv_cd j).differentiable one_ne_zero z)
      (fun z _ ↦ hdv_bnd i z) (fun z _ ↦ hdv_bnd j z)).trans_eq (by
        rw [sub_eq_add_neg, Real.rpow_add hl_pos, Real.rpow_two,
          show bumpComm n m * (δ₁ ^ (1 / 2 : ℝ) * mu0) * (δ₁ ^ (1 / 2 : ℝ) * mu0) *
            (l ^ 2 * l ^ (-(m : ℝ))) = bumpComm n m * (δ₁ ^ (1 / 2 : ℝ) * δ₁ ^ (1 / 2 : ℝ)) *
            (mu0 * l) ^ 2 * l ^ (-(m : ℝ)) by ring, hδ₁_sq, hmu0_l])
  have hball : ∀ x i j, |(δ₁⁻¹ • stageTildeD A Vq Wq l δ₂ x) i j -
      (1 : Matrix (Fin n) (Fin n) ℝ) i j| ≤ σstar := fun x i j ↦ by
    have hsplit := tildeD_sub_eq_mollify hA_cont hVq_cd hWq_cd (δ₁ := δ₁) (δ₂ := δ₂) hl_pos x i j
    have ht1 : |mollifyMat l Dq x i j| ≤ σ * δ₁ :=
      (mollifyMat_apply l Dq x i j).symm ▸ abs_mollifyScalar_le hl_pos fun y _ ↦ hDq_bnd y i j
    have hc0 : |comm_fn i j x| ≤ bumpComm n 0 * δ₁ * (σ / bumpCl n) ^ 2 := by
      simpa using hcomm_bnd 0 x i j
    have hc0_le : bumpComm n 0 / bumpCl n ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr
      ((le_add_of_nonneg_left zero_le_one).trans (le_self_pow₀ hCl_ge (by decide)))
    have ht2 : |(1 / 2 : ℝ) * comm_fn i j x| ≤ σ * δ₁ := by
      rw [abs_mul, abs_of_nonneg (by norm_num)]
      refine ((mul_le_mul_of_nonneg_left hc0 (by norm_num)).trans
        (((by ring : (1 / 2 : ℝ) * (bumpComm n 0 * δ₁ * (σ / bumpCl n) ^ 2) =
          (1 / 2 : ℝ) * (bumpComm n 0 / bumpCl n ^ 2) * σ * (σ * δ₁)) ▸
          (by gcongr : (1 / 2 : ℝ) * (bumpComm n 0 / bumpCl n ^ 2) * σ * (σ * δ₁) ≤
            (1 / 2 : ℝ) * 1 * 1 * (σ * δ₁))))).trans (by linarith [mul_nonneg hσ_pos.le hδ₁_pos.le])
    have ht3 : |(δ₂ • (1 : Matrix (Fin n) (Fin n) ℝ)) i j| ≤ σ * δ₁ := by
      rw [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hδ₂_pos]
      exact ((mul_le_mul_of_nonneg_left (by by_cases hij : i = j <;> simp [Matrix.one_apply, hij])
        hδ₂_pos.le).trans_eq (mul_one _)).trans hδ₂_le
    rw [show (δ₁⁻¹ • stageTildeD A Vq Wq l δ₂ x) i j - (1 : Matrix (Fin n) (Fin n) ℝ) i j =
        δ₁⁻¹ * (stageTildeD A Vq Wq l δ₂ x i j - (δ₁ • (1 : Matrix (Fin n) (Fin n) ℝ)) i j) by
        simp only [Matrix.smul_apply, smul_eq_mul]; field_simp,
      abs_mul, abs_of_pos (inv_pos.mpr hδ₁_pos)]
    dsimp only [Dq] at hsplit ht1 ⊢; rw [hsplit]
    have hsum3 := ((abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add ht1 ht2)) ht3)).trans_eq (by ring : σ * δ₁ + σ * δ₁ + σ * δ₁ = 3 * σ * δ₁)
    exact (mul_le_mul_of_nonneg_left hsum3 (by positivity)).trans_eq (by dsimp only [σ]; field_simp)
  have hm_bnd : ∀ (m : ℕ), 1 ≤ m → m ≤ 3 → ∀ x : EuclideanSpace ℝ (Fin n),
      ‖iteratedFDeriv ℝ m F x‖ ≤ bumpB0 n * σ * l⁻¹ ^ m := fun m hm1 hm3 x ↦ by
    refine norm_iteratedFDeriv_toEntryFun_le (mul_nonneg (mul_nonneg (zero_le_one.trans
      (one_le_bumpB0 n)) hσ_pos.le) (by positivity))
      (fun i j ↦ (hF_entry_cd i j).of_le (by simp)) fun i j ↦ ?_
    have hcomm_cd : ContDiff ℝ ∞ (comm_fn i j) := (contDiff_mollifyScalar hl_pos
      ((hdv_cd i).continuous.mul (hdv_cd j).continuous).locallyIntegrable).sub
      ((contDiff_mollifyScalar hl_pos (hdv_cd i).continuous.locallyIntegrable).mul
        (contDiff_mollifyScalar hl_pos (hdv_cd j).continuous.locallyIntegrable))
    let f1 := fun y ↦ mollifyMat l Dq y i j; let f2 := fun y ↦ (1 / 2 : ℝ) • comm_fn i j y
    have hsplit_fun : (fun y ↦ (δ₁⁻¹ • stageTildeD A Vq Wq l δ₂ y) i j) = (fun y ↦ δ₁⁻¹ •
        (f1 y + f2 y)) + fun _ ↦ (1 - δ₁⁻¹ * δ₂) * (1 : Matrix (Fin n) (Fin n) ℝ) i j := by
      ext y; have hsp := congrArg (δ₁⁻¹ * ·)
        (tildeD_sub_eq_mollify hA_cont hVq_cd hWq_cd (δ₁ := δ₁) (δ₂ := δ₂) hl_pos y i j)
      dsimp only [Dq, comm_fn, f1, f2] at hsp ⊢; simp only [Pi.add_apply, Matrix.smul_apply,
        smul_eq_mul] at hsp ⊢
      linarith [hsp, inv_mul_cancel_left₀ hδ₁_pos.ne' ((1 : Matrix (Fin n) (Fin n) ℝ) i j)]
    have hDq_at : ContDiffAt ℝ m f1 x :=
      ((contDiff_mollifyMat_entry hl_pos (hDq_loc i j)).of_le (by simp)).contDiffAt (x := x)
    have hcm_at : ContDiffAt ℝ m f2 x := ((hcomm_cd.of_le (by simp)).contDiffAt).const_smul _
    rw [hsplit_fun, iteratedFDeriv_add_apply ((hDq_at.add hcm_at).const_smul δ₁⁻¹) contDiffAt_const,
      iteratedFDeriv_const_of_ne (by omega : m ≠ 0), Pi.zero_apply, add_zero,
      iteratedFDeriv_const_smul_apply' (hDq_at.add hcm_at), norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hδ₁_pos), show (fun x ↦ f1 x + f2 x) = f1 + f2 from rfl,
      iteratedFDeriv_add_apply hDq_at hcm_at,
      show f2 = fun y ↦ (1 / 2 : ℝ) • comm_fn i j y from rfl,
      iteratedFDeriv_const_smul_apply' ((hcomm_cd.of_le (by simp)).contDiffAt (x := x))]
    have hDq_m := (show f1 = mollifyScalar l (fun y ↦ Dq y i j) from funext fun y ↦ by simp [f1]) ▸
      norm_iteratedFDeriv_mollifyScalar_le m hl_pos (hDq_loc i j) (fun y _ ↦ hDq_bnd y i j) (x := x)
    have hsq_sig := (pow_le_pow_left₀ (by positivity) (div_le_self hσ_pos.le hCl_ge) 2).trans
      ((sq σ).trans_le (mul_le_of_le_one_left hσ_pos.le hσ_le_one))
    have hcm_nn := MeasureTheory.mollifierCommutatorConst_nonneg
      (MeasureTheory.normalizedRadialBump : EuclideanSpace ℝ (Fin n) → ℝ) m
    have hcomm_m : (1 / 2 : ℝ) * ‖iteratedFDeriv ℝ m (comm_fn i j) x‖ ≤
        (1 / 2 : ℝ) * bumpComm n m * δ₁ * σ * l ^ (-(m : ℝ)) :=
      ((mul_le_mul_of_nonneg_left (hcomm_bnd m x i j) (by norm_num)).trans_eq (by ring)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_sig (by positivity))
          (by positivity))
    have hcoeff := bumpPhi_add_comm_le_bumpB0 (n := n) hm1 hm3
    refine (mul_le_mul_of_nonneg_left (((norm_add_le _ _).trans_eq
      (by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)])).trans
      (add_le_add hDq_m hcomm_m)) (by positivity)).trans ?_
    rw [show δ₁⁻¹ * (bumpPhi n m * (σ * δ₁) * l ^ (-(m : ℝ)) +
        (1 / 2 : ℝ) * bumpComm n m * δ₁ * σ * l ^ (-(m : ℝ))) =
        (bumpPhi n m + (1 / 2 : ℝ) * bumpComm n m) * σ * l⁻¹ ^ m by
      rw [Real.rpow_neg hl_pos.le, Real.rpow_natCast, inv_pow]; field_simp]; gcongr
  refine ⟨contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun j ↦ hF_entry_cd i j, fun x ↦
    (((mollifyMat_isSymm hA_symm x).sub ((gradOuter_isSymm (mollifyScalar l Vq) x).smul _)).sub
      (symGrad_isSymm (mollifyVec l Wq) x)).sub (Matrix.isSymm_one.smul _) |>.smul _,
    hball, ?_, hm_bnd 2 (by norm_num) (by norm_num), hm_bnd 3 (by norm_num) (by norm_num)⟩
  intro x; simpa [norm_iteratedFDeriv_one, pow_one] using hm_bnd 1 le_rfl (by norm_num) x
private def prop1_BK (N : ℕ) (C_a C_v0 : ℝ) : ℝ :=
  let C_v2 := C_v0 + (N : ℝ) * 48 * C_a; let C_v3 := C_v0 + (N : ℝ) * 512 * C_a
  ((N : ℝ) * C_a + 1) + ((N : ℝ) * (4 * C_a) + 1) + ((N : ℝ) * C_a * ((N : ℝ) * (4 * C_a) + C_a) +
  1) + (2 * (N : ℝ) * (2 * C_a * ((N : ℝ) * (4 * C_a)) + C_a * C_v2 + 2 * C_a ^ 2) + 1) + C_v2 +
  (C_v0 + 16 * (N : ℝ) * (3 * C_a * ((N : ℝ) * (4 * C_a)) + 2 * C_a * C_v2 + 2 * C_a * C_v3 +
    4 * C_a ^ 2))
private lemma prop1_K_bounds {N : ℕ} {C_a C_v0 K : ℝ} (hCa : 0 ≤ C_a) (hCv0 : 0 ≤ C_v0)
    (hK : (2 + 48 * (N : ℝ) * C_a + prop1_BK N C_a C_v0) ^ 2 ≤ K) :
    let C_v2 := C_v0 + (N : ℝ) * 48 * C_a; let C_v3 := C_v0 + (N : ℝ) * 512 * C_a
    (N : ℝ) * C_a + 1 ≤ K ∧ (N : ℝ) * (4 * C_a) + 1 ≤ K ∧
    (N : ℝ) * C_a * (Real.sqrt K + (N : ℝ) * (4 * C_a) + C_a) + 1 ≤ K ∧
    (N : ℝ) * (2 * (2 * C_a * (Real.sqrt K + (N : ℝ) * (4 * C_a)) + C_a * C_v2 + 2 * C_a ^ 2)) +
      1 ≤ K ∧ C_v2 ≤ K ∧ C_v0 + (N : ℝ) * (16 * (3 * C_a * (Real.sqrt K + (N : ℝ) * (4 * C_a)) +
      2 * C_a * C_v2 + 2 * C_a * C_v3 + 4 * C_a ^ 2)) ≤ K := by
  intro C_v2 C_v3; set B_K := prop1_BK N C_a C_v0
  have hBK_nn : 0 ≤ B_K := by dsimp only [B_K, prop1_BK]; positivity
  have h48_nn : 0 ≤ 48 * (N : ℝ) * C_a := by positivity
  have hK_pos := lt_of_lt_of_le (sq_pos_of_pos (by linarith)) hK; have := Real.le_sqrt_of_sq_le hK
  have hMK_sq : 48 * (N : ℝ) * C_a * Real.sqrt K + B_K ≤ K := by
    have := mul_le_mul_of_nonneg_right (by linarith : 48 * (N : ℝ) * C_a + B_K ≤ Real.sqrt K)
      (Real.sqrt_nonneg K)
    linarith [le_mul_of_one_le_right hBK_nn (by linarith : 1 ≤ Real.sqrt K),
      Real.mul_self_sqrt hK_pos.le]
  have hp1 := add_nonneg (by positivity : 0 ≤ (N : ℝ) * C_a) zero_le_one
  have hp2 := add_nonneg (by positivity : 0 ≤ (N : ℝ) * (4 * C_a)) zero_le_one
  have hp3 := add_nonneg (by positivity : 0 ≤ (N : ℝ) * C_a * ((N : ℝ) * (4 * C_a) + C_a))
    zero_le_one
  have hp4 : 0 ≤ 2 * (N : ℝ) * (2 * C_a * ((N : ℝ) * (4 * C_a)) + C_a * C_v2 + 2 * C_a ^ 2) + 1 :=
    by dsimp only [C_v2]; positivity
  have hp5 := add_nonneg hCv0 (by positivity : 0 ≤ (N : ℝ) * 48 * C_a)
  have hp6 : 0 ≤ C_v0 + 16 * (N : ℝ) * (3 * C_a * ((N : ℝ) * (4 * C_a)) + 2 * C_a * C_v2 +
    2 * C_a * C_v3 + 4 * C_a ^ 2) := by dsimp only [C_v2, C_v3]; positivity
  have hNC_nn := mul_nonneg (by positivity : 0 ≤ (N : ℝ) * C_a) (Real.sqrt_nonneg K)
  dsimp only [B_K, prop1_BK, C_v2] at hMK_sq hp5 ⊢
  exact ⟨by linarith, by linarith, by nlinarith, by nlinarith, by linarith, by nlinarith⟩
/-- One-stage convex integration proposition from Section 3 of `arXiv:2403.09356`:
for every dimension `n > 0`, there exist universal constants `σ, K₀, C_l, C_err₀` depending only on
`n` such that for any `K ≥ K₀`, Hölder exponent `β ∈ (0, 1]`, symmetric globally Hölder matrix
field `A`, admissible iteration stage parameters `(δ₀, δ₁, δ₂, lam0, lam1)`, and `C^2` pair
`(Vq, Wq)` satisfying the stage-`q` bounds, there exists an updated `C^2` pair `(Vq', Wq')`
satisfying the stage-`(q+1)` bounds. -/
theorem prop1 {n : ℕ} (hn : 0 < n) :
    ∃ (σ K₀ C_l C_err₀ : ℝ),
      0 < σ ∧ σ ≤ 1 / 6 ∧ 1 < K₀ ∧ 1 ≤ C_l ∧ 1 ≤ C_err₀ ∧
      ∀ (K : ℝ), K₀ ≤ K → ∀ (β : ℝ), 0 < β → β ≤ 1 → ∀ (K_A : ℝ), 0 ≤ K_A →
      ∀ (C_err : ℝ), C_err₀ * (1 + K_A) ≤ C_err →
      ∀ (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ),
        Continuous A → (∀ x, (A x).IsSymm) →
        (∀ x y i j, |A x i j - A y i j| ≤ K_A * dist x y ^ β) →
      ∀ (δ₀ δ₁ δ₂ lam0 lam1 : ℝ),
        0 < δ₀ → 0 < δ₁ → δ₁ ≤ 1 → 0 < δ₂ → δ₂ ≤ σ * δ₁ → 0 < lam0 → 0 < lam1 →
        let mu0 := K * δ₁ ^ (-(1 / 2 : ℝ)) * δ₀ ^ (1 / 2 : ℝ) * lam0
        let l := σ / (C_l * mu0)
        1 ≤ mu0 → mu0 ≤ lam1 → l ≤ 1 → l ^ β ≤ σ * δ₂ / C_err →
        C_l * mu0 / σ ≤ stepFreq mu0 lam1 (symDim n) 1 →
        mu0 / lam1 ≤ (σ * δ₂ / (C_err * δ₁)) ^ symDim n →
      ∀ (Vq : EuclideanSpace ℝ (Fin n) → ℝ)
        (Wq : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
        ContDiff ℝ 2 Vq → ContDiff ℝ 2 Wq →
        (∀ x, |Vq x| ≤ Real.sqrt K ∧ ‖fderiv ℝ Vq x‖ ≤ Real.sqrt K ∧
          ‖Wq x‖ ≤ Real.sqrt K ∧ ‖fderiv ℝ Wq x‖ ≤ Real.sqrt K) →
        (∀ x, ‖iteratedFDeriv ℝ 2 Vq x‖ ≤ K * δ₀ ^ (1 / 2 : ℝ) * lam0 ∧
          ‖iteratedFDeriv ℝ 2 Wq x‖ ≤ K * δ₀ ^ (1 / 2 : ℝ) * lam0) →
        (∀ x i j, |(A x - (1 / 2 : ℝ) • gradOuter Vq x - symGrad Wq x -
          δ₁ • (1 : Matrix (Fin n) (Fin n) ℝ)) i j| ≤ σ * δ₁) →
        ∃ (Vq' : EuclideanSpace ℝ (Fin n) → ℝ)
          (Wq' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
          ContDiff ℝ 2 Vq' ∧ ContDiff ℝ 2 Wq' ∧
          (∀ x, |Vq' x - Vq x| ≤ K * δ₁ ^ (1 / 2 : ℝ) ∧
            ‖fderiv ℝ (fun y ↦ Vq' y - Vq y) x‖ ≤ K * δ₁ ^ (1 / 2 : ℝ) ∧
            ‖Wq' x - Wq x‖ ≤ K * δ₁ ^ (1 / 2 : ℝ) ∧
            ‖fderiv ℝ (fun y ↦ Wq' y - Wq y) x‖ ≤ K * δ₁ ^ (1 / 2 : ℝ)) ∧
          (∀ x, ‖iteratedFDeriv ℝ 2 Vq' x‖ ≤ K * δ₁ ^ (1 / 2 : ℝ) * lam1 ∧
            ‖iteratedFDeriv ℝ 2 Wq' x‖ ≤ K * δ₁ ^ (1 / 2 : ℝ) * lam1) ∧
          (∀ x i j, |(A x - (1 / 2 : ℝ) • gradOuter Vq' x - symGrad Wq' x -
            δ₂ • (1 : Matrix (Fin n) (Fin n) ℝ)) i j| ≤ σ * δ₂) := by
  classical
  obtain ⟨σstar, cstar, Cstar, ξ, d, hσstar0, hσstar_half, hcstar0, hcstar_lt, hξ_norm,
    hd_smooth, hdecomp⟩ := exists_local_rankOne_decomp hn
  choose C_d hC_d_ge hC_d_bd using fun k : Fin (symDim n) ↦
    exists_comp_iteratedFDeriv_bounds_on_closedBall ((hd_smooth k).of_le (by simp)) hσstar0.le
  let N : ℕ := symDim n; have hN_pos := symDim_pos hn
  let C_comp : ℝ := Finset.univ.sup' ⟨⟨0, hN_pos⟩, Finset.mem_univ _⟩ C_d
  have hC_d_le : ∀ k, C_d k ≤ C_comp := fun k ↦ Finset.le_sup' C_d (Finset.mem_univ k)
  let σ : ℝ := σstar / 3; let C_l : ℝ := bumpCl n; let B₀ : ℝ := bumpB0 n
  let C_a : ℝ := max Cstar (C_comp * (B₀ + B₀ ^ 2 + B₀ ^ 3))
  let C_v0 : ℝ := max 1 (bumpPhi n 1); let C_v2 : ℝ := C_v0 + (N : ℝ) * 48 * C_a
  have hCa_nn : 0 ≤ C_a := (hcstar0.le.trans hcstar_lt.le).trans (le_max_left _ _)
  have hCv0_ge : 1 ≤ C_v0 := le_max_left _ _; have hCl_ge := one_le_bumpCl n
  have hCv2_nn : 0 ≤ C_v2 := add_nonneg (zero_le_one.trans hCv0_ge) (by positivity)
  let K₀ : ℝ := (2 + 48 * (N : ℝ) * C_a + prop1_BK N C_a C_v0) ^ 2
  let C_err₀ : ℝ := 1 + (N : ℝ) * (C_a * C_v2 + 2 * C_a * (C_a * C_l))
  refine ⟨σ, K₀, C_l, C_err₀, by dsimp only [σ]; linarith, by dsimp only [σ]; linarith,
    by have : 0 ≤ 48 * (N : ℝ) * C_a + prop1_BK N C_a C_v0 := by dsimp only [prop1_BK]; positivity
       dsimp only [K₀]; nlinarith, hCl_ge, le_add_of_nonneg_right (by positivity), ?_⟩
  intro K hK β hβ0 _ K_A hKA C_err hCerr A hA_cont hA_symm hA_hol
    δ₀ δ₁ δ₂ lam0 lam1 _ hδ₁_pos hδ₁_le hδ₂_pos hδ₂_le _ hlam1
    mu0 l hmu0_ge hmu0_le_lam hl_le_one hl_beta hstep1 hratio_Nstar
    Vq Wq hVq_cd hWq_cd hVW_1 hVW_2 hDq_bnd
  have hCerr₀_ge : 1 ≤ C_err₀ := le_add_of_nonneg_right (by positivity)
  have hCerr_pos := lt_of_lt_of_le (mul_pos (zero_lt_one.trans_le hCerr₀_ge) (by linarith)) hCerr
  have hσ_pos : 0 < σ := by dsimp only [σ]; linarith
  have hσ_le_one : σ ≤ 1 := by dsimp only [σ]; linarith
  have hmu0_pos := zero_lt_one.trans_le hmu0_ge; have hCl_pos := zero_lt_one.trans_le hCl_ge
  have hl_pos : 0 < l := by dsimp only [l]; positivity
  have hσl1 := (mul_le_mul_of_nonneg_right hσ_le_one (inv_nonneg.mpr hl_pos.le)).trans_eq
    (one_mul l⁻¹)
  have hsq_nn := (Real.rpow_pos_of_pos hδ₁_pos (1 / 2 : ℝ)).le
  have hδ₁_sq : δ₁ ^ (1 / 2 : ℝ) * δ₁ ^ (1 / 2 : ℝ) = δ₁ :=
    (Real.rpow_add hδ₁_pos _ _).symm.trans (by norm_num)
  have hmu0_d2 : K * δ₀ ^ (1 / 2 : ℝ) * lam0 = δ₁ ^ (1 / 2 : ℝ) * mu0 := by
    dsimp only [mu0]; rw [show δ₁ ^ (1 / 2 : ℝ) * (K * δ₁ ^ (-(1 / 2 : ℝ)) * δ₀ ^ (1 / 2 : ℝ) *
      lam0) = K * (δ₁ ^ (1 / 2 : ℝ) * δ₁ ^ (-(1 / 2 : ℝ))) * δ₀ ^ (1 / 2 : ℝ) * lam0 by ring,
      ← Real.rpow_add hδ₁_pos]; norm_num
  have hsigma_linv : σ * l⁻¹ = C_l * mu0 := by dsimp only [l]; field_simp
  have hml : mu0 * l ≤ 1 := ((by dsimp only [l]; field_simp : mu0 * l = σ / C_l)).trans_le
    ((div_le_one hCl_pos).mpr (by linarith))
  have hml_1 := (mul_assoc (δ₁ ^ (1 / 2 : ℝ)) mu0 l).trans_le (mul_le_of_le_one_right hsq_nn hml)
  have hml_sq : δ₁ ^ (1 / 2 : ℝ) * mu0 * l ^ 2 ≤ δ₁ ^ (1 / 2 : ℝ) :=
    (by ring : δ₁ ^ (1 / 2 : ℝ) * mu0 * l ^ 2 = (δ₁ ^ (1 / 2 : ℝ) * mu0 * l) * l) ▸
      ((mul_le_mul hml_1 hl_le_one hl_pos.le hsq_nn).trans_eq (mul_one _))
  have hK_d2_Vq := fun x ↦ (hVW_2 x).1.trans_eq hmu0_d2
  have hK_d2_Wq := fun x ↦ (hVW_2 x).2.trans_eq hmu0_d2
  rcases tildeD_bounds hA_cont hA_symm hVq_cd hWq_cd hσstar0 hσstar_half hδ₁_pos hδ₂_pos hδ₂_le
      hmu0_pos rfl hK_d2_Vq hDq_bnd with ⟨hF_cd, htildeD_symm, htildeD_ball, hF_d1, hF_d2, hF_d3⟩
  let v₀ := mollifyScalar l Vq; let w₀ := mollifyVec l Wq; let tildeD := stageTildeD A Vq Wq l δ₂
  let F := fun y ↦ toEntryFun (δ₁⁻¹ • tildeD y); let a : Fin N → _ → ℝ := fun k y ↦
    δ₁ ^ (1 / 2 : ℝ) * d k (F y)
  let μ : Fin N → ℝ := fun i ↦ stepFreq mu0 lam1 N (i.1 + 1)
  let μ_step : Fin (N + 1) → ℝ := fun k ↦ stepFreq mu0 lam1 N k.1
  have ha_cd : ∀ k : Fin N, ContDiff ℝ 3 (a k) := fun k ↦
    contDiff_const.mul (((hd_smooth k).comp hF_cd).of_le (by simp))
  have hv₀_cd := contDiff_mollifyScalar hl_pos hVq_cd.continuous.locallyIntegrable
  have hw₀_cd := contDiff_mollifyVec hl_pos hWq_cd.continuous.locallyIntegrable
  have hF_mem : ∀ x, F x ∈ Metric.closedBall (toEntryFun 1) σstar := fun x ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg hσstar0.le]; intro i
    rw [pi_norm_le_iff_of_nonneg hσstar0.le]; intro j
    simpa [F, toEntryFun_apply, Real.norm_eq_abs] using htildeD_ball x i j
  have ha_decomp : ∀ x, (∀ k : Fin N, |a k x| ≤ C_a * δ₁ ^ (1 / 2 : ℝ)) ∧
      tildeD x = ∑ k : Fin N, a k x ^ 2 • rankOneMat (ξ k) := fun x ↦ by
    obtain ⟨hdk_bnd, hD_eq⟩ := hdecomp (δ₁⁻¹ • tildeD x) (htildeD_symm x) (htildeD_ball x)
    refine ⟨fun k ↦ ((abs_of_nonneg (mul_nonneg hsq_nn (hcstar0.le.trans (hdk_bnd k).1))).trans_le
      (((mul_le_mul_of_nonneg_left (hdk_bnd k).2 hsq_nn).trans
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hsq_nn)).trans_eq (mul_comm _ _))), ?_⟩
    rw [show tildeD x = δ₁ • (δ₁⁻¹ • tildeD x) by rw [smul_smul, mul_inv_cancel₀ hδ₁_pos.ne',
      one_smul], hD_eq, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_smul]; congr 1; dsimp only [a, F]
    rw [mul_pow, show (δ₁ ^ (1 / 2 : ℝ)) ^ 2 = δ₁ by rw [sq, hδ₁_sq]]
  have ha_deriv : ∀ (k : Fin N) (x : EuclideanSpace ℝ (Fin n)),
      ‖fderiv ℝ (a k) x‖ ≤ C_a * δ₁ ^ (1 / 2 : ℝ) * (σ * l⁻¹) ∧
      ‖iteratedFDeriv ℝ 2 (a k) x‖ ≤ C_a * δ₁ ^ (1 / 2 : ℝ) * l⁻¹ ^ 2 ∧
      ‖iteratedFDeriv ℝ 3 (a k) x‖ ≤ C_a * δ₁ ^ (1 / 2 : ℝ) * l⁻¹ ^ 3 := fun k x ↦ by
    have hB₀_nn := zero_le_one.trans (one_le_bumpB0 n)
    have h1 := mul_le_of_le_one_right hB₀_nn hσ_le_one
    have hCa_ge := (mul_le_mul_of_nonneg_right (hC_d_le k) (by positivity)).trans
      (le_max_right Cstar (C_comp * (B₀ + B₀ ^ 2 + B₀ ^ 3)))
    have hbd := hC_d_bd k F x (hF_cd.contDiffAt.of_le (by simp)) (hF_mem x) (B₀ * σ * l⁻¹)
      (B₀ * σ * l⁻¹ ^ 2) (B₀ * σ * l⁻¹ ^ 3) (by positivity) (by positivity) (by positivity)
      (hF_d1 x) (hF_d2 x) (hF_d3 x)
    have hdn : ∀ m ≤ 3, ‖iteratedFDeriv ℝ m (a k) x‖ =
        δ₁ ^ (1 / 2 : ℝ) * ‖iteratedFDeriv ℝ m (d k ∘ F) x‖ := fun m hm ↦ by
      rw [show a k = fun y ↦ δ₁ ^ (1 / 2 : ℝ) • (d k ∘ F) y from rfl,
        iteratedFDeriv_const_smul_apply' ((((hd_smooth k).comp hF_cd).of_le
          (m := (3 : ℕ)) (by simp)).contDiffAt.of_le (by exact_mod_cast hm)),
        norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hδ₁_pos _)]
    have hstep : ∀ (T p : ℝ), T ≤ B₀ + B₀ ^ 2 + B₀ ^ 3 → 0 ≤ p →
        δ₁ ^ (1 / 2 : ℝ) * (C_d k * T * p) ≤ C_a * δ₁ ^ (1 / 2 : ℝ) * p := fun T p hTle hp ↦
      ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hTle
        (zero_le_one.trans (hC_d_ge k))) hp) hsq_nn).trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hCa_ge hp) hsq_nn)).trans_eq (by ring)
    refine ⟨?_, ?_, ?_⟩
    · rw [← norm_iteratedFDeriv_one, hdn 1 (by norm_num), norm_iteratedFDeriv_one]
      exact ((mul_le_mul_of_nonneg_left hbd.1 hsq_nn).trans_eq (by ring : δ₁ ^ (1 / 2 : ℝ) *
        (C_d k * (B₀ * σ * l⁻¹)) = δ₁ ^ (1 / 2 : ℝ) * (C_d k * B₀ * (σ * l⁻¹)))).trans
        (hstep B₀ (σ * l⁻¹) (by linarith [sq_nonneg B₀, pow_nonneg hB₀_nn 3]) (by positivity))
    · rw [hdn 2 (by norm_num)]
      exact ((mul_le_mul_of_nonneg_left hbd.2.1 hsq_nn).trans_eq
        (by ring : δ₁ ^ (1 / 2 : ℝ) * (C_d k * (B₀ * σ * l⁻¹ ^ 2 + (B₀ * σ * l⁻¹) ^ 2)) =
          δ₁ ^ (1 / 2 : ℝ) * (C_d k * (B₀ * σ + (B₀ * σ) ^ 2) * l⁻¹ ^ 2))).trans
        (hstep _ _ (by linarith [h1, pow_le_pow_left₀ (by positivity) h1 2, pow_nonneg hB₀_nn 3])
          (by positivity))
    · rw [hdn 3 le_rfl]
      exact ((mul_le_mul_of_nonneg_left hbd.2.2 hsq_nn).trans_eq (by ring : δ₁ ^ (1 / 2 : ℝ) *
          (C_d k * (B₀ * σ * l⁻¹ ^ 3 + B₀ * σ * l⁻¹ ^ 2 * (B₀ * σ * l⁻¹) + (B₀ * σ * l⁻¹) ^ 3)) =
        δ₁ ^ (1 / 2 : ℝ) * (C_d k * (B₀ * σ + (B₀ * σ) ^ 2 + (B₀ * σ) ^ 3) * l⁻¹ ^ 3))).trans
        (hstep _ _ (by linarith [h1, pow_le_pow_left₀ (by positivity) h1 2,
          pow_le_pow_left₀ (by positivity) h1 3]) (by positivity))
  have hμ_mono := stepFreq_mono hmu0_pos hmu0_le_lam N
  have hμ_step0_eq : μ_step 0 = mu0 := stepFreq_zero mu0 lam1 N
  have hμ_stepN_eq : μ_step (Fin.last N) = lam1 := stepFreq_end mu0 lam1 hN_pos
  have hμ_ge : ∀ i : Fin N, 1 ≤ μ i := fun i ↦
    hmu0_ge.trans (hμ_step0_eq.symm.trans_le (hμ_mono (Nat.zero_le _)))
  have hμ_linv : ∀ i : Fin N, l⁻¹ ≤ μ i := fun i ↦
    ((by dsimp only [l]; field_simp : l⁻¹ = C_l * mu0 / σ)).trans_le
      (hstep1.trans (hμ_mono (Nat.succ_le_succ (Nat.zero_le i.1))))
  have hμ_top : ∀ i : Fin N, μ i ≤ lam1 := fun i ↦
    (hμ_mono (Nat.succ_le_of_lt i.isLt)).trans_eq hμ_stepN_eq
  let step := corrugationStepPair a ξ μ v₀ w₀
  let Vq' := (step (Fin.last N)).1; let Wq' := (step (Fin.last N)).2
  have hreg_on := contDiffOn_corrugationStepPair_three_two isOpen_univ ξ μ
    (fun i ↦ (ha_cd i).contDiffOn) (hv₀_cd.contDiffOn.of_le (by simp))
    (hw₀_cd.contDiffOn.of_le (by simp)) (Fin.last N)
  have hCv0_mul : bumpPhi n 0 * (δ₁ ^ (1 / 2 : ℝ) * mu0) * l ^ (-(0 : ℕ) : ℝ) ≤
      C_v0 * δ₁ ^ (1 / 2 : ℝ) * mu0 := by
    rw [Nat.cast_zero, neg_zero, Real.rpow_zero, mul_one, bumpPhi_zero n, one_mul, mul_assoc]
    exact le_mul_of_one_le_left (mul_nonneg hsq_nn hmu0_pos.le) hCv0_ge
  have hmol : ∀ x, ‖fderiv ℝ v₀ x‖ ≤ Real.sqrt K ∧
      ‖iteratedFDeriv ℝ 2 v₀ x‖ ≤ C_v0 * δ₁ ^ (1 / 2 : ℝ) * mu0 ∧
      ‖iteratedFDeriv ℝ 3 v₀ x‖ ≤ C_v0 * δ₁ ^ (1 / 2 : ℝ) * (mu0 * l⁻¹ + mu0 ^ 2) ∧
      ‖iteratedFDeriv ℝ 2 w₀ x‖ ≤ C_v0 * δ₁ ^ (1 / 2 : ℝ) * mu0 ∧
      |v₀ x - Vq x| ≤ δ₁ ^ (1 / 2 : ℝ) ∧ ‖fderiv ℝ (fun y ↦ v₀ y - Vq y) x‖ ≤ δ₁ ^ (1 / 2 : ℝ) ∧
      ‖w₀ x - Wq x‖ ≤ δ₁ ^ (1 / 2 : ℝ) ∧ ‖fderiv ℝ (fun y ↦ w₀ y - Wq y) x‖ ≤ δ₁ ^ (1 / 2 : ℝ) :=
    fun x ↦ by
      refine ⟨?_, (norm_iteratedFDeriv_mollifyScalar_add_le 2 0 hl_pos isOpen_univ (subset_univ _)
          hVq_cd.contDiffOn (fun z _ ↦ hK_d2_Vq z) (x := x)).trans hCv0_mul, ?_,
        (norm_iteratedFDeriv_mollifyVec_add_le 2 0 hl_pos isOpen_univ (subset_univ _)
          hWq_cd.contDiffOn (fun z _ ↦ hK_d2_Wq z) (x := x)).trans hCv0_mul,
        (abs_mollifyScalar_sub_le_of_d2 hl_pos isOpen_univ (subset_univ _)
          hVq_cd.contDiffOn (fun z _ ↦ hK_d2_Vq z) (x := x)).trans hml_sq,
        (((hv₀_cd.differentiable (by simp) x).hasFDerivAt.sub
          (hVq_cd.differentiable (by norm_num) x).hasFDerivAt).fderiv).symm ▸
          (norm_fderiv_mollifyScalar_sub_le_of_d2 hl_pos isOpen_univ (subset_univ _)
            hVq_cd.contDiffOn (fun z _ ↦ hK_d2_Vq z) (x := x)).trans hml_1,
        (norm_mollifyVec_sub_le_of_d2 hl_pos isOpen_univ (subset_univ _)
          hWq_cd.contDiffOn (fun z _ ↦ hK_d2_Wq z) (x := x)).trans hml_sq,
        (((hw₀_cd.differentiable (by simp) x).hasFDerivAt.sub
          (hWq_cd.differentiable (by norm_num) x).hasFDerivAt).fderiv).symm ▸
          (norm_fderiv_mollifyVec_sub_le_of_d2 hl_pos isOpen_univ (subset_univ _)
            hWq_cd.contDiffOn (fun z _ ↦ hK_d2_Wq z) (x := x)).trans hml_1⟩
      · have h1 := norm_iteratedFDeriv_mollifyScalar_add_le 1 0 hl_pos isOpen_univ (subset_univ _)
          (hVq_cd.contDiffOn.of_le one_le_two)
          (fun z _ ↦ by rw [norm_iteratedFDeriv_one]; exact (hVW_1 z).2.1) (x := x)
        rwa [Nat.add_zero, Nat.cast_zero, neg_zero, Real.rpow_zero, mul_one,
          show MeasureTheory.mollifierDerivConst _ 0 = 1 from bumpPhi_zero n, one_mul,
          norm_iteratedFDeriv_one] at h1
      · have h1 := norm_iteratedFDeriv_mollifyScalar_add_le 2 1 hl_pos isOpen_univ (subset_univ _)
          hVq_cd.contDiffOn (fun z _ ↦ hK_d2_Vq z) (x := x)
        rw [Nat.cast_one, Real.rpow_neg hl_pos.le, Real.rpow_one] at h1
        exact h1.trans ((by ring : bumpPhi n 1 * (δ₁ ^ (1 / 2 : ℝ) * mu0) * l⁻¹ =
          bumpPhi n 1 * δ₁ ^ (1 / 2 : ℝ) * (mu0 * l⁻¹)) ▸
          (mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right 1 (bumpPhi n 1)) hsq_nn)
            (le_add_of_nonneg_right (sq_nonneg _)) (by positivity) (by positivity)))
  have hstage_all := fun x k ↦ convexIntegration_stage_step (μ_step := μ_step) hδ₁_pos hδ₁_le
    (inv_nonneg.mpr hl_pos.le) (zero_le_one.trans hCv0_ge) hCa_nn (Real.sqrt_nonneg K)
    (fun k ↦ (hξ_norm k).le) hμ_ge hμ_linv (fun _ ↦ rfl) (fun i ↦ hμ_mono (Nat.le_succ i.1))
    (by rw [hμ_step0_eq]; exact hmu0_pos.le) hμ_top (by rw [hμ_step0_eq]; exact hmu0_le_lam)
    (fun k ↦ (ha_cd k).contDiffAt) (hv₀_cd.contDiffAt.of_le (by simp))
    (hw₀_cd.contDiffAt.of_le (by simp)) (fun k ↦ (ha_decomp x).1 k)
    (fun k ↦ (ha_deriv k x).1.trans (mul_le_mul_of_nonneg_left hσl1 (by positivity)))
    (fun k ↦ (ha_deriv k x).2.1) (fun k ↦ (ha_deriv k x).2.2)
    (hmol x).1 (by rw [hμ_step0_eq]; exact (hmol x).2.1)
    (by rw [hμ_step0_eq]; exact (hmol x).2.2.1) (by rw [hμ_step0_eq]; exact (hmol x).2.2.2.1) k
  obtain ⟨hKb1, hKb2, hKb3, hKb4, _, _⟩ := prop1_K_bounds hCa_nn (zero_le_one.trans hCv0_ge) hK
  refine ⟨Vq', Wq', (contDiffOn_univ.mp hreg_on.1).of_le (by norm_num),
    contDiffOn_univ.mp hreg_on.2, fun x ↦ ?_, fun x ↦ ?_, fun x r s ↦ ?_⟩
  · rcases hstage_all x (Fin.last N) with
      ⟨hVq'_cd, hWq'_cd, hv_diff0, hv_diff1, _, _, hw_diff0, hw_diff1, _⟩
    simp only [Fin.val_last] at hv_diff0 hv_diff1 hw_diff0 hw_diff1
    obtain ⟨_, _, _, _, hv₀_0, hv₀_d1, hw₀_0, hw₀_d1⟩ := hmol x
    exact ⟨((by ring_nf : |Vq' x - Vq x| = |(Vq' x - v₀ x) + (v₀ x - Vq x)|) ▸
        (abs_add_le _ _).trans ((add_le_add hv_diff0 hv₀_0).trans_eq (by ring))).trans
        (mul_le_mul_of_nonneg_right hKb1 hsq_nn),
      (norm_fderiv_sub_triangle
        ((hVq'_cd.sub (hv₀_cd.contDiffAt.of_le (by simp))).of_le (by norm_num))
        (((hv₀_cd.of_le (by simp)).sub hVq_cd).contDiffAt.of_le (by norm_num))).trans
        (((add_le_add hv_diff1 hv₀_d1).trans_eq (by ring)).trans
          (mul_le_mul_of_nonneg_right hKb2 hsq_nn)),
      (by rw [show Wq' x - Wq x = (Wq' x - w₀ x) + (w₀ x - Wq x) by abel]
          exact (norm_add_le _ _).trans (((add_le_add hw_diff0 hw₀_0).trans_eq (by ring)).trans
            (mul_le_mul_of_nonneg_right hKb3 hsq_nn))),
      (norm_fderiv_sub_triangle
        ((hWq'_cd.sub (hw₀_cd.contDiffAt.of_le (by simp))).of_le (by norm_num))
        (((hw₀_cd.of_le (by simp)).sub hWq_cd).contDiffAt.of_le (by norm_num))).trans
        (((add_le_add hw_diff1 hw₀_d1).trans_eq (by ring)).trans
          (mul_le_mul_of_nonneg_right hKb4 hsq_nn))⟩
  · rcases hstage_all x (Fin.last N) with ⟨_, _, _, _, hv_d2, _, _, _, hw_d2⟩
    simp only [Fin.val_last] at hv_d2 hw_d2; rw [hμ_stepN_eq] at hv_d2
    exact ⟨hv_d2.trans (by gcongr), hw_d2.trans (by gcongr)⟩
  · set C_a_mu := C_a * C_l
    have hCa_mu_nn := mul_nonneg hCa_nn (zero_le_one.trans hCl_ge)
    have htel := corrugationStepPair_telescoping_identity (μ := μ) ξ
      (fun i ↦ (ha_cd i).contDiffAt.of_le (by norm_num))
      (hv₀_cd.contDiffAt.of_le (by simp)) (hw₀_cd.contDiffAt.of_le (by simp))
      (fun i ↦ (lt_of_lt_of_le zero_lt_one (hμ_ge i)).ne') (x := x)
    rw [← (ha_decomp x).2] at htel
    have hD_next := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ A x - mollifyMat l A x + M) htel
    rw [show A x - mollifyMat l A x + (tildeD x + ((1 / 2 : ℝ) • gradOuter v₀ x + symGrad w₀ x)
        - ((1 / 2 : ℝ) • gradOuter Vq' x + symGrad Wq' x)) = A x - (1 / 2 : ℝ) • gradOuter Vq' x
        - symGrad Wq' x - δ₂ • (1 : Matrix (Fin n) (Fin n) ℝ) by
      dsimp only [tildeD, stageTildeD, v₀, w₀]; abel] at hD_next
    have herr_i : ∀ i : Fin N, |corrugationError (a i) (ξ i) (μ i) (step i.castSucc).1 x r s| ≤
        (C_a * C_v2 + 2 * C_a * C_a_mu) * (σ * δ₂ / C_err) := fun i ↦ by
      have hμi_pos := zero_lt_one.trans_le (hμ_ge i)
      have hmu0_le := hμ_step0_eq.symm.trans_le (hμ_mono (Nat.zero_le i.1))
      have hratio_i : stepFreq mu0 lam1 N i.1 / μ i ≤ σ * δ₂ / (C_err * δ₁) := by
        dsimp only [μ]; rw [stepFreq_div_succ hN_pos hmu0_pos hlam1 i.1]
        exact (Real.rpow_le_rpow (by positivity) hratio_Nstar (by positivity)).trans_eq (by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
            mul_one_div_cancel (Nat.cast_ne_zero.mpr hN_pos.ne'), Real.rpow_one])
      have hai1_mu : ‖fderiv ℝ (a i) x‖ ≤ C_a_mu * δ₁ ^ (1 / 2 : ℝ) * mu0 :=
        (ha_deriv i x).1.trans_eq (by rw [hsigma_linv]; dsimp only [C_a_mu]; ring)
      have hai1_linv := (ha_deriv i x).1.trans (mul_le_mul_of_nonneg_left hσl1 (by positivity))
      have hi_le : ((i.castSucc : Fin (N + 1)).1 : ℝ) ≤ (N : ℝ) := by
        simp only [Fin.val_castSucc]; exact_mod_cast i.isLt.le
      have hCv2_le : C_v0 + ((i.castSucc : Fin (N + 1)).1 : ℝ) * 48 * C_a ≤ C_v2 :=
        add_le_add_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hi_le (by norm_num : (0 : ℝ) ≤ 48)) hCa_nn) C_v0
      have hstep_d2_i := (hstage_all x i.castSucc).2.2.2.2.1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCv2_le hsq_nn) (stepFreq_pos hmu0_pos hlam1 N _).le)
      have hsq_prod : ∀ {C₂ M p q : ℝ}, 0 ≤ C₂ → 0 ≤ q → p ≤ C_a * δ₁ ^ (1 / 2 : ℝ) →
          q ≤ C₂ * δ₁ ^ (1 / 2 : ℝ) * M → M ≤ stepFreq mu0 lam1 N i.1 →
          (μ i)⁻¹ * p * q ≤ C_a * C₂ * δ₁ * (stepFreq mu0 lam1 N i.1 / μ i) :=
        fun {C₂ M p q} _ hq0 hp hq hM ↦ by
          rw [mul_assoc (μ i)⁻¹, ← div_eq_inv_mul, ← mul_div_assoc]
          exact div_le_div_of_nonneg_right (((mul_le_mul hp hq hq0 (mul_nonneg hCa_nn
            hsq_nn)).trans_eq (by rw [show (C_a * δ₁ ^ (1 / 2 : ℝ)) * (C₂ * δ₁ ^ (1 / 2 : ℝ) * M) =
              C_a * C₂ * (δ₁ ^ (1 / 2 : ℝ) * δ₁ ^ (1 / 2 : ℝ)) * M by ring, hδ₁_sq])).trans
            (mul_le_mul_of_nonneg_left hM (by positivity))) hμi_pos.le
      have hp1_i : (μ i)⁻¹ * ‖fderiv ℝ (a i) x‖ ≤ C_a * δ₁ ^ (1 / 2 : ℝ) :=
        ((mul_le_mul_of_nonneg_left hai1_linv (inv_nonneg.mpr hμi_pos.le)).trans_eq
          (by ring : (μ i)⁻¹ * (C_a * δ₁ ^ (1 / 2 : ℝ) * l⁻¹) =
            C_a * δ₁ ^ (1 / 2 : ℝ) * (l⁻¹ / μ i))).trans
          (mul_le_of_le_one_right (mul_nonneg hCa_nn hsq_nn) ((div_le_one hμi_pos).mpr (hμ_linv i)))
      have ht3 := (by ring : (μ i)⁻¹ ^ 2 * ‖fderiv ℝ (a i) x‖ ^ 2 =
          (μ i)⁻¹ * ((μ i)⁻¹ * ‖fderiv ℝ (a i) x‖) * ‖fderiv ℝ (a i) x‖) ▸
        hsq_prod hCa_mu_nn (norm_nonneg _) hp1_i hai1_mu hmu0_le
      have hsum_i : |corrugationError (a i) (ξ i) (μ i) (step i.castSucc).1 x r s| ≤
          (C_a * C_v2 + 2 * C_a * C_a_mu) * δ₁ * (stepFreq mu0 lam1 N i.1 / μ i) :=
        (abs_corrugationError_le (a i) (step i.castSucc).1 x r s (hξ_norm i).le hμi_pos).trans
          ((add_le_add (add_le_add (hsq_prod hCv2_nn (norm_nonneg _) ((ha_decomp x).1 i)
            hstep_d2_i le_rfl) (hsq_prod hCa_mu_nn (norm_nonneg _) ((ha_decomp x).1 i) hai1_mu
            hmu0_le)) ht3).trans_eq (by dsimp only [C_a_mu, C_l]; ring))
      exact (hsum_i.trans (mul_le_mul_of_nonneg_left hratio_i (by positivity))).trans_eq
        (by field_simp)
    have hA_err : |A x r s - mollifyMat l A x r s| ≤ K_A * (σ * δ₂ / C_err) := by
      have hmoll_hol : |mollifyMat l A x r s - A x r s| ≤ K_A * l ^ β := by
        simpa only [Real.coe_toNNReal K_A hKA, Real.coe_toNNReal β hβ0.le] using
          abs_mollifyMat_sub_le_of_holderOnWith (K := K_A.toNNReal) (A := A) (x := x) (i := r)
            (j := s) hl_pos (Real.toNNReal_pos.mpr hβ0) fun y _ z _ ↦ by
            rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg
              β.toNNReal.coe_nonneg, ← ENNReal.ofReal_coe_nnreal,
              ← ENNReal.ofReal_mul NNReal.zero_le_coe]
            exact ENNReal.ofReal_le_ofReal (by
              rw [Real.coe_toNNReal K_A hKA, Real.coe_toNNReal β hβ0.le, Real.dist_eq]
              exact hA_hol y z r s)
      exact (abs_sub_comm _ _).trans_le (hmoll_hol.trans (mul_le_mul_of_nonneg_left hl_beta hKA))
    have hsum_err :
        |∑ i : Fin N, (Matrix.of (corrugationError (a i) (ξ i) (μ i) (step i.castSucc).1 x)) r s| ≤
          (N : ℝ) * (C_a * C_v2 + 2 * C_a * C_a_mu) * (σ * δ₂ / C_err) :=
      (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦ by
        simpa only [Matrix.of_apply] using herr_i i).trans_eq
          (by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]))
    have hcoeff_le : K_A + (N : ℝ) * (C_a * C_v2 + 2 * C_a * C_a_mu) ≤ C_err := by
      have := le_mul_of_one_le_left hKA hCerr₀_ge; linarith
    rw [hD_next]; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.sum_apply]
    exact ((abs_add_le _ _).trans (add_le_add hA_err hsum_err)).trans
      ((by ring : K_A * (σ * δ₂ / C_err) + (N : ℝ) * (C_a * C_v2 + 2 * C_a * C_a_mu) *
        (σ * δ₂ / C_err) = (K_A + (N : ℝ) * (C_a * C_v2 + 2 * C_a * C_a_mu)) * (σ * δ₂ / C_err)) ▸
        (mul_le_mul_of_nonneg_right hcoeff_le (by positivity)).trans_eq (by field_simp))
end Proposition1
end Papers.arxiv_2403_09356
end
end
