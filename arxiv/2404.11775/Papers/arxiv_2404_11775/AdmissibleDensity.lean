module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evan Habbershaw, Cory D. Hauck, Jingwei Hu,
   Jeffrey R. Haack, "A Nonlinear, Conservative, Entropic Fokker-Planck Model for Multi-Species
   Collisions", arXiv:2404.11775 (v1), https://arxiv.org/abs/2404.11775. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2404_11775.Defs
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Calculus.Gradient
/-!
# Admissible Kinetic Velocity Densities and Euclidean Integration by Parts
Divergence theorem on `Vel d`, exponential-decay integrability, smooth positive velocity densities,
Fokker-Planck flux integrability, Maxwellian/bimodal witnesses (`arXiv:2404.11775v1`, §§3–4).
## Main declarations
* `Papers.arxiv_2404_11775.HasZeroBoundaryFlux`, `integral_vecDivergence_eq_zero`,
  `IsAdmissibleVelocityDensity`, `isAdmissibleVelocityDensity_maxwellian`, `IsSmoothTimeEvolution`.
## Source correspondence
* `main.tex` (`arXiv:2404.11775v1`), Sections 3–4.
## Formalization Notes
None.
-/
@[expose] public section
noncomputable section
namespace Papers.arxiv_2404_11775
open EuclideanSpace Filter InnerProductSpace Laplacian MeasureTheory Real Set
open scoped ContDiff Gradient RealInnerProductSpace Topology
variable {d N : ℕ}
/-! ### 1. Euclidean Divergence Theorem and Integration by Parts -/
/-- Smoothness, partial-derivative integrability, and coordinate-slice decay at $\pm\infty$. -/
structure HasZeroBoundaryFlux (F : Vel d → Vel d) : Prop where
  /-- $C^1$ regularity of the velocity vector field. -/
  contDiff : ContDiff ℝ 1 F
  /-- Integrability of $\nabla_{\mathbf{v}} \cdot \mathbf{F}$ over $\mathbb{R}^d$. -/
  integrable_div : Integrable (vecDivergence F)
  /-- Integrability of each orthonormal directional partial derivative $\partial_{v_k} F_k$. -/
  integrable_partial : ∀ k : Fin d, Integrable (fun v ↦ ⟪single k 1, fderiv ℝ F v (single k 1)⟫)
  /-- Decay of the $k$-th component along each coordinate line as $r \to \pm\infty$. -/
  slice_tendsto : ∀ (k : Fin d) (w : Vel d),
    Tendsto (fun r : ℝ ↦ ⟪single k 1, F (w + r • single k 1)⟫) atTop (𝓝 0) ∧
    Tendsto (fun r : ℝ ↦ ⟪single k 1, F (w + r • single k 1)⟫) atBot (𝓝 0)
private lemma gradient_coord (k : Fin d) (v : Vel d) : ∇ (fun w : Vel d ↦ w k) v = single k 1 :=
  HasGradientAt.gradient <| by rw [hasGradientAt_iff_hasFDerivAt]; exact (proj (𝕜 := ℝ)
    (ι := Fin d) k).hasFDerivAt.congr_fderiv (by ext u; simp [PiLp.inner_apply])
private lemma integral_partial_eq_zero {n : ℕ} {F : Vel (n + 1) → Vel (n + 1)}
    (hF : HasZeroBoundaryFlux F) (k : Fin (n + 1)) :
    ∫ v : Vel (n + 1), ⟪single k 1, fderiv ℝ F v (single k 1)⟫ = 0 := by
  let ek : Vel (n + 1) := single k 1; let g : Vel (n + 1) → ℝ := fun v ↦ ⟪ek, fderiv ℝ F v ek⟫
  let Φ : ℝ × (Fin n → ℝ) ≃ᵐ Vel (n + 1) := ((MeasurableEquiv.piFinSuccAbove
    (fun _ : Fin (n + 1) ↦ ℝ) k).symm).trans (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ))
  have hΦ : MeasurePreserving Φ _ _ := ((volume_preserving_piFinSuccAbove (fun _ ↦ ℝ) k).symm).trans
    (volume_preserving_symm_measurableEquiv_toLp (Fin (n + 1))).symm
  have hΦ_line (r : ℝ) (y : Fin n → ℝ) : Φ (r, y) = Φ (0, y) + r • ek := by
    ext j; revert j; exact k.forall_iff_succAbove.mpr
      ⟨by simp [Φ, ek, MeasurableEquiv.piFinSuccAbove_symm_apply],
       fun i ↦ by simp [Φ, ek, MeasurableEquiv.piFinSuccAbove_symm_apply, k.succAbove_ne i]⟩
  have hgΦ := (hΦ.integrable_comp_emb Φ.measurableEmbedding).mpr (hF.integrable_partial k)
  rw [← hΦ.integral_comp Φ.measurableEmbedding g]
  change ∫ p, (g ∘ Φ) p ∂(volume.prod volume) = 0; rw [integral_prod_symm (g ∘ Φ) hgΦ]
  refine integral_eq_zero_of_ae (hgΦ.prod_left_ae.mono fun y hy ↦ ?_)
  let w : Vel (n + 1) := Φ (0, y); have hlim := hF.slice_tendsto k w
  have hderiv (r : ℝ) : HasDerivAt (fun s : ℝ ↦ ⟪ek, F (w + s • ek)⟫) (g (Φ (r, y))) r := by
    simpa [g, w, hΦ_line r y] using (hasDerivAt_const r ek).inner ℝ
      ((hF.contDiff.differentiable one_ne_zero (w + r • ek)).hasFDerivAt.comp_hasDerivAt r
        (by simpa using ((hasDerivAt_id r).smul_const ek).const_add w))
  simpa using integral_of_hasDerivAt_of_tendsto hderiv hy hlim.2 hlim.1
/-- Whole-space divergence theorem on $\mathbb{R}^d$ under zero boundary flux. -/
theorem integral_vecDivergence_eq_zero {F : Vel d → Vel d} (hF : HasZeroBoundaryFlux F) :
    ∫ v, vecDivergence F v = 0 := by
  rw [funext (vecDivergence_eq_sum F), integral_finsetSum _ fun k _ ↦ hF.integrable_partial k]
  exact Finset.sum_eq_zero fun k _ ↦ by
    rcases d with _ | n; exacts [k.elim0, integral_partial_eq_zero hF k]
private lemma ibp_aux {φ : Vel d → ℝ} {F : Vel d → Vel d} (hφ : Differentiable ℝ φ)
    (hF : Differentiable ℝ F) (hφF : HasZeroBoundaryFlux (fun v ↦ φ v • F v))
    (hi : Integrable (fun v ↦ φ v * vecDivergence F v)) :
    Integrable (fun v ↦ ⟪∇ φ v, F v⟫) ∧ ∫ v, φ v * vecDivergence F v = -∫ v, ⟪∇ φ v, F v⟫ := by
  have hd : vecDivergence (fun v ↦ φ v • F v) = fun v ↦ φ v * vecDivergence F v + ⟪∇ φ v, F v⟫ :=
    funext fun v ↦ vecDivergence_smul (hφ v) (hF v)
  have hsum := hφF.integrable_div; rw [hd] at hsum; have h0 := integral_vecDivergence_eq_zero hφF
  have hi' := (hsum.sub hi).congr (ae_of_all _ fun _ ↦ add_sub_cancel_left _ _)
  rw [hd, integral_add hi hi'] at h0; exact ⟨hi', by linarith⟩
/-- Scalar integration by parts on $\mathbb{R}^d$ under zero flux of $\varphi\mathbf{F}$. -/
theorem integral_mul_vecDivergence_eq_neg {φ : Vel d → ℝ} {F : Vel d → Vel d}
    (hφ : Differentiable ℝ φ) (hF : Differentiable ℝ F)
    (h0 : HasZeroBoundaryFlux fun v ↦ φ v • F v) (hi : Integrable fun v ↦ φ v * vecDivergence F v) :
    ∫ v, φ v * vecDivergence F v = -∫ v, ⟪∇ φ v, F v⟫ := (ibp_aux hφ hF h0 hi).2
/-- Vector integration by parts $\int (\nabla \cdot \mathbf{F})\mathbf{v} = -\int \mathbf{F}$. -/
theorem integral_vecDivergence_smul_id_eq_neg {F : Vel d → Vel d} (hF : Differentiable ℝ F)
    (hcoord : ∀ k : Fin d, HasZeroBoundaryFlux fun v ↦ v k • F v)
    (hi : Integrable fun v ↦ vecDivergence F v • v) : ∫ v, vecDivergence F v • v = -∫ v, F v := by
  let pr (k : Fin d) : Vel d →L[ℝ] ℝ := proj (𝕜 := ℝ) (ι := Fin d) k
  have hk (k : Fin d) := ibp_aux (show Differentiable ℝ fun w : Vel d ↦ w k from
    (pr k).differentiable) hF (hcoord k)
    (((pr k).integrable_comp hi).congr (ae_of_all _ fun v ↦ by simp [pr, mul_comm]))
  have hFk (k : Fin d) : (fun v ↦ ⟪∇ (fun w : Vel d ↦ w k) v, F v⟫) = fun v ↦ F v k :=
    funext fun v ↦ by rw [gradient_coord k v, inner_single_left]; simp
  have hint_F : Integrable F := (show F = fun v ↦ ∑ k : Fin d, F v k • single k 1 from
    funext fun v ↦ by ext k; simp [single, Pi.single_apply]) ▸
    integrable_finsetSum _ fun k _ ↦ (hFk k ▸ (hk k).1).smul_const _
  ext k; have hibp := (hk k).2; rw [hFk k] at hibp
  have hlhs : (∫ v, vecDivergence F v • v) k = ∫ v, v k * vecDivergence F v :=
    ((pr k).integral_comp_comm hi).symm.trans
      (integral_congr_ae (ae_of_all _ fun v ↦ by simp [pr, mul_comm]))
  rw [hlhs, PiLp.neg_apply, show -(∫ v, F v) k = -∫ v, F v k from
    congrArg Neg.neg ((pr k).integral_comp_comm hint_F).symm, hibp]
/-! ### 2. Exponential-Decay Integrability and Zero-Boundary-Flux Criterion -/
private lemma norm_sub_le_mul_one_add (w u : Vel d) : ‖w - u‖ ≤ (1 + ‖u‖) * (1 + ‖w‖) := by
  nlinarith [norm_sub_le w u, norm_nonneg w, norm_nonneg u]
/-- Algebraic bound $(1 + t)^m e^{-at} \le B e^{-(a/2)t}$ ($t \ge 0$, $a > 0$). -/
theorem exists_pow_mul_exp_le {a : ℝ} (ha : 0 < a) (m : ℕ) :
    ∃ B > 0, ∀ t : ℝ, 0 ≤ t → (1 + t) ^ m * exp (-a * t) ≤ B * exp (-(a / 2) * t) := by
  let c : ℝ := a / (2 * ((m : ℝ) + 1)); have hc : 0 < c := by positivity
  refine ⟨(1 + c⁻¹) ^ m, by positivity, fun t ht ↦ ?_⟩
  have h1 : 1 + t ≤ (1 + c⁻¹) * exp (c * t) := by
    have := (le_div_iff₀' hc).mpr (by linarith [add_one_le_exp (c * t)] : c * t ≤ exp (c * t))
    rw [div_eq_inv_mul] at this; linarith [one_le_exp (mul_nonneg hc.le ht)]
  have hpow : (1 + t) ^ m ≤ (1 + c⁻¹) ^ m * exp ((m : ℝ) * (c * t)) := by
    simpa [mul_pow, ← exp_nat_mul] using pow_le_pow_left₀ (by positivity) h1 m
  refine (mul_le_mul_of_nonneg_right hpow (exp_pos _).le).trans ?_; rw [mul_assoc, ← exp_add]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)
  linarith [mul_le_mul_of_nonneg_right (by linarith : (m : ℝ) ≤ m + 1) (mul_nonneg hc.le ht),
    show ((m : ℝ) + 1) * (c * t) = (a / 2) * t by simp only [c]; field_simp]
private lemma integrable_exp_neg_mul_abs {c : ℝ} (hc : 0 < c) :
    Integrable (fun r : ℝ ↦ exp (-c * |r|)) := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
  exact ⟨(integrableOn_exp_mul_Iic hc 0).congr_fun
      (fun r hr ↦ by rw [mem_Iic] at hr; rw [abs_of_nonpos hr]; ring_nf) measurableSet_Iic,
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0).congr_fun
      (fun r hr ↦ by rw [mem_Ioi] at hr; rw [abs_of_pos hr]) measurableSet_Ioi⟩
private lemma integrable_prod_exp_neg_mul_abs :
    ∀ (k : ℕ) {c : ℝ}, 0 < c → Integrable (fun x : Fin k → ℝ ↦ ∏ i : Fin k, exp (-c * |x i|))
  | 0, _, _ => by simp
  | n + 1, c, hc =>
    have he := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
    have hg := (integrable_exp_neg_mul_abs hc).mul_prod (integrable_prod_exp_neg_mul_abs n hc)
    ((he.integrable_comp_emb (MeasurableEquiv.piFinSuccAbove _ 0).measurableEmbedding).mpr hg
      ).congr (ae_of_all _ fun x ↦ by
        simp [Fin.prod_univ_succ, MeasurableEquiv.piFinSuccAbove_apply, Fin.tail])
/-- Exponentially decaying profile $e^{-b\|\mathbf{v}\|}$ is integrable on $\mathbb{R}^d$. -/
theorem integrable_exp_neg_mul_norm {b : ℝ} (hb : 0 < b) :
    Integrable (fun v : Vel d ↦ exp (-b * ‖v‖)) := by
  let e := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  have he := volume_preserving_symm_measurableEquiv_toLp (Fin d)
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact ((he.integrable_comp_emb e.measurableEmbedding).mpr (integrable_prod_exp_neg_mul_abs 0
      zero_lt_one)).congr (ae_of_all _ fun v ↦ by simp [Subsingleton.elim v 0])
  · let c := b / (d : ℝ); have hprod : Integrable fun v : Vel d ↦ ∏ k : Fin d, exp (-c * |v k|) :=
      (he.integrable_comp_emb e.measurableEmbedding).mpr
        (integrable_prod_exp_neg_mul_abs d (by positivity))
    refine hprod.mono' (by fun_prop) (ae_of_all _ fun v ↦ ?_)
    rw [Real.norm_of_nonneg (exp_pos _).le, ← exp_sum, ← Finset.mul_sum]; refine exp_le_exp.mpr ?_
    have hsum : ∑ k : Fin d, |v k| ≤ (d : ℝ) * ‖v‖ := by
      simpa using Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ PiLp.norm_apply_le v k
    linarith [mul_le_mul_of_nonpos_left hsum (neg_nonpos.mpr (by positivity : 0 ≤ c)),
      show -c * ((d : ℝ) * ‖v‖) = -b * ‖v‖ by
        simp only [c]; field_simp [Nat.cast_ne_zero.mpr hd.ne']]
/-- Integrability of $(1 + \|\mathbf{v}\|)^m e^{-a\|\mathbf{v}\|}$ on $\mathbb{R}^d$ ($a > 0$). -/
theorem integrable_pow_mul_exp_neg_norm {a : ℝ} (ha : 0 < a) (m : ℕ) :
    Integrable (fun v : Vel d ↦ (1 + ‖v‖) ^ m * exp (-a * ‖v‖)) := by
  obtain ⟨B, _, hB⟩ := exists_pow_mul_exp_le ha m
  refine ((integrable_exp_neg_mul_norm (d := d) (half_pos ha)).const_mul B).mono' (by fun_prop)
    (ae_of_all _ fun v ↦ ?_); rw [Real.norm_of_nonneg (by positivity)]; exact hB ‖v‖ (norm_nonneg v)
private lemma integrable_of_norm_le_pow_mul_exp {E : Type*} [NormedAddCommGroup E] {g : Vel d → E}
    (hg : Continuous g) (C : ℝ) {a : ℝ} (ha : 0 < a) (m : ℕ)
    (hbound : ∀ v, ‖g v‖ ≤ C * (1 + ‖v‖) ^ m * exp (-a * ‖v‖)) : Integrable g :=
  ((integrable_pow_mul_exp_neg_norm (d := d) ha m).const_mul C).mono' hg.aestronglyMeasurable
    (ae_of_all _ fun v ↦ by simpa [mul_assoc] using hbound v)
private lemma norm_inner_fderiv_single_le (F : Vel d → Vel d) (v : Vel d) (k : Fin d) :
    ‖⟪single k (1 : ℝ), fderiv ℝ F v (single k 1)⟫‖ ≤ ‖fderiv ℝ F v‖ := by
  let ek : Vel d := single k 1; have hek : ‖ek‖ = 1 := by simp [ek]
  simpa [hek] using (norm_inner_le_norm (𝕜 := ℝ) ek (fderiv ℝ F v ek)).trans
    (mul_le_mul_of_nonneg_left ((fderiv ℝ F v).le_opNorm ek) (norm_nonneg ek))
private lemma norm_smul_and_fderiv_le {φ : Vel d → ℝ} {G : Vel d → Vel d} {w : Vel d}
    (hφ : DifferentiableAt ℝ φ w) (hG : DifferentiableAt ℝ G w) : ‖φ w • G w‖ = |φ w| * ‖G w‖ ∧
    ‖fderiv ℝ (fun z ↦ φ z • G z) w‖ ≤ |φ w| * ‖fderiv ℝ G w‖ + ‖∇ φ w‖ * ‖G w‖ := by
  refine ⟨by rw [norm_smul, Real.norm_eq_abs], ?_⟩; rw [fderiv_fun_smul hφ hG]
  have h := norm_add_le (φ w • fderiv ℝ G w) ((fderiv ℝ φ w).smulRight (G w))
  rwa [norm_smul, Real.norm_eq_abs, ContinuousLinearMap.norm_smulRight_apply,
    ← TauCeti.norm_gradient_eq_norm_fderiv] at h
private lemma norm_fderiv_smul_affine_le {ψ : Vel d → ℝ} {w : Vel d}
    (hψ : DifferentiableAt ℝ ψ w) (c : ℝ) (u : Vel d) :
    ‖ψ w • (c • (w - u))‖ = |ψ w| * (|c| * ‖w - u‖) ∧
    ‖fderiv ℝ (fun z : Vel d ↦ ψ z • (c • (z - u))) w‖ ≤
      |ψ w| * |c| + ‖∇ ψ w‖ * (|c| * ‖w - u‖) := by
  let G : Vel d → Vel d := fun z ↦ c • (z - u)
  have hsub : DifferentiableAt ℝ _ w := differentiableAt_fun_id.fun_sub (differentiableAt_const u)
  have hG_op : ‖fderiv ℝ G w‖ ≤ |c| := by
    rw [show G = c • fun z : Vel d ↦ z - u from rfl, fderiv_const_smul hsub,
      fderiv_fun_sub differentiableAt_fun_id (differentiableAt_const u),
      fderiv_fun_id, fderiv_const_apply, sub_zero, norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg c) (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := _))
  have hn2 := (norm_smul_and_fderiv_le hψ (show DifferentiableAt ℝ G w from hsub.const_smul c)).2
  rw [show G w = c • (w - u) from rfl, norm_smul, Real.norm_eq_abs] at hn2
  exact ⟨by rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs],
    by linarith [mul_le_mul_of_nonneg_left hG_op (abs_nonneg (ψ w))]⟩
private lemma exp_decay_smul_affine {ψ : Vel d → ℝ} (hcd : ContDiff ℝ 1 ψ) {C a : ℝ} (hC : 0 ≤ C)
    (hψ : ∀ w, |ψ w| ≤ C * exp (-a * ‖w‖) ∧ ‖∇ ψ w‖ ≤ C * exp (-a * ‖w‖)) (c : ℝ) (u : Vel d) :
    ContDiff ℝ 1 (fun w ↦ ψ w • (c • (w - u))) ∧ ∀ w,
      ‖ψ w • (c • (w - u))‖ ≤ C * |c| * (2 + ‖u‖) * (1 + ‖w‖) * exp (-a * ‖w‖) ∧
      ‖fderiv ℝ (fun z ↦ ψ z • (c • (z - u))) w‖ ≤
        C * |c| * (2 + ‖u‖) * (1 + ‖w‖) * exp (-a * ‖w‖) := by
  refine ⟨hcd.smul ((contDiff_id.sub contDiff_const).const_smul c), fun w ↦ ?_⟩
  obtain ⟨hn1, hn2⟩ := norm_fderiv_smul_affine_le (hcd.differentiable one_ne_zero w) c u
  let E : ℝ := (1 + ‖w‖) * exp (-a * ‖w‖); have hE0 : 0 ≤ C * |c| * E := by positivity
  have hE : exp (-a * ‖w‖) ≤ E := le_mul_of_one_le_left (exp_pos _).le (by linarith [norm_nonneg w])
  have hbd {x : ℝ} (hx : x ≤ C * exp (-a * ‖w‖)) :
      x * |c| ≤ C * |c| * E ∧ x * (|c| * ‖w - u‖) ≤ C * |c| * (1 + ‖u‖) * E :=
    ⟨by simpa [mul_assoc, mul_comm |c|] using mul_le_mul_of_nonneg_right
          (hx.trans (mul_le_mul_of_nonneg_left hE hC)) (abs_nonneg c),
     by simpa [E, mul_assoc, mul_left_comm, mul_comm] using mul_le_mul_of_nonneg_left (mul_le_mul
          hx (norm_sub_le_mul_one_add w u) (norm_nonneg _) (by positivity)) (abs_nonneg c)⟩
  have h0 := (hbd (hψ w).1).1; have h1 := (hbd (hψ w).1).2; have h2 := (hbd (hψ w).2).2
  have halg : C * |c| * E + C * |c| * (1 + ‖u‖) * E = C * |c| * (2 + ‖u‖) * E := by ring
  exact ⟨by rw [hn1, mul_assoc _ _ (exp _)]; change _ ≤ _ * E; linarith,
    by rw [mul_assoc _ _ (exp _)]; change _ ≤ _ * E; linarith⟩
/-- Polynomial-exponential decay of $\mathbf{F}$ and $D\mathbf{F}$ yields zero boundary flux. -/
theorem hasZeroBoundaryFlux_of_exp_decay {F : Vel d → Vel d} (hcd : ContDiff ℝ 1 F)
    (hdecay : ∃ C > 0, ∃ a > 0, ∃ m : ℕ, ∀ v, ‖F v‖ ≤ C * (1 + ‖v‖) ^ m * exp (-a * ‖v‖) ∧
      ‖fderiv ℝ F v‖ ≤ C * (1 + ‖v‖) ^ m * exp (-a * ‖v‖)) :
    Integrable F ∧ HasZeroBoundaryFlux F := by
  obtain ⟨C, hC, a, ha, m, hb⟩ := hdecay
  have hiF := integrable_of_norm_le_pow_mul_exp hcd.continuous C ha m fun v ↦ (hb v).1
  have hpart (k : Fin d) : Integrable (fun v ↦ ⟪single k 1, fderiv ℝ F v (single k 1)⟫) :=
    integrable_of_norm_le_pow_mul_exp
      (continuous_const.inner ((hcd.continuous_fderiv one_ne_zero).clm_apply continuous_const))
      C ha m fun v ↦ (norm_inner_fderiv_single_le F v k).trans (hb v).2
  have hdiv : Integrable (vecDivergence F) := by
    rw [funext (vecDivergence_eq_sum F)]; exact integrable_finsetSum _ fun k _ ↦ hpart k
  refine ⟨hiF, ⟨hcd, hdiv, hpart, fun k w ↦ ?_⟩⟩; obtain ⟨B, hB, hB'⟩ := exists_pow_mul_exp_le ha m
  let ek : Vel d := single k 1; have hek : ‖ek‖ = 1 := by simp [ek]
  let M_w : ℝ := C * B * exp ((a / 2) * ‖w‖)
  have hslice (r : ℝ) : ‖⟪ek, F (w + r • ek)⟫‖ ≤ M_w * exp (-(a / 2) * |r|) := by
    let u := w + r • ek; have hin := norm_inner_le_norm (𝕜 := ℝ) ek (F u); rw [hek, one_mul] at hin
    have h1 : ‖⟪ek, F u⟫‖ ≤ C * B * exp (-(a / 2) * ‖u‖) := by
      linarith [hin, (hb u).1, mul_le_mul_of_nonneg_left (hB' _ (norm_nonneg u)) hC.le]
    have hsub := norm_sub_le (w + r • ek) w
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hek, mul_one] at hsub
    have hexp_r : -(a / 2) * ‖w + r • ek‖ ≤ (a / 2) * ‖w‖ + -(a / 2) * |r| := by nlinarith
    exact (h1.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hexp_r)
      (by positivity))).trans_eq (by dsimp [M_w]; rw [exp_add]; ring)
  have htend (l : Filter ℝ) (habs : Tendsto abs l atTop) :
      Tendsto (fun r : ℝ ↦ ⟪ek, F (w + r • ek)⟫) l (𝓝 0) := by
    have hexp0 : Tendsto (fun r : ℝ ↦ exp (-(a / 2) * |r|)) l (𝓝 0) :=
      tendsto_exp_atBot.comp (tendsto_const_nhds.neg_mul_atTop (by linarith) habs)
    exact squeeze_zero_norm hslice (by simpa only [mul_zero] using hexp0.const_mul M_w)
  exact ⟨htend atTop tendsto_abs_atTop_atTop, htend atBot tendsto_abs_atBot_atTop⟩
/-! ### 3. Intrinsic Admissible Velocity Densities and Fokker-Planck Flux Properties -/
/-- Intrinsic smooth, strictly positive, exponentially decaying single-species velocity density. -/
structure IsAdmissibleVelocityDensity (d : ℕ) (f : Vel d → ℝ) : Prop where
  /-- Smoothness ($C^\infty$) of the velocity distribution. -/
  contDiff : ContDiff ℝ ∞ f
  /-- Strict pointwise positivity $f(\mathbf{v}) > 0$ on $\mathbb{R}^d$. -/
  pos : ∀ v, 0 < f v
  /-- Uniform exponential decay of $f$, $\nabla f$, and $D(\nabla f)$. -/
  exp_decay : ∃ C > 0, ∃ a > 0, ∀ v, f v ≤ C * exp (-a * ‖v‖) ∧
    ‖∇ f v‖ ≤ C * exp (-a * ‖v‖) ∧ ‖fderiv ℝ (∇ f) v‖ ≤ C * exp (-a * ‖v‖)
  /-- At-most-polynomial growth of $|\log f|$ and $\|\nabla(\log \circ f)\|$. -/
  log_poly_growth : ∃ C ≥ 0, ∃ p : ℕ, ∀ v,
    |log (f v)| ≤ C * (1 + ‖v‖) ^ p ∧ ‖∇ (fun w ↦ log (f w)) v‖ ≤ C * (1 + ‖v‖) ^ p
private def HasPolyGrowth1 (φ : Vel d → ℝ) : Prop :=
  ContDiff ℝ 1 φ ∧ ∃ C ≥ 0, ∃ p : ℕ, ∀ w, |φ w| ≤ C * (1 + ‖w‖) ^ p ∧ ‖∇ φ w‖ ≤ C * (1 + ‖w‖) ^ p
private def HasExpDecay1 (J : Vel d → Vel d) : Prop := ContDiff ℝ 1 J ∧ ∃ C > 0, ∃ a > 0,
  ∃ m : ℕ, ∀ w, ‖J w‖ ≤ C * (1 + ‖w‖) ^ m * exp (-a * ‖w‖) ∧
    ‖fderiv ℝ J w‖ ≤ C * (1 + ‖w‖) ^ m * exp (-a * ‖w‖)
private abbrev fpFluxVec (n : ℝ) (u : Vel d) (θ : ℝ) (f : Vel d → ℝ) (w : Vel d) : Vel d :=
  maxwellian n u θ w • ∇ (fun z ↦ f z / maxwellian n u θ z) w
private lemma log_maxwellian_poly_growth {n θ : ℝ} (hn : 0 < n) (hθ : 0 < θ) (u : Vel d) :
    HasPolyGrowth1 (fun w ↦ log (maxwellian n u θ w)) := by
  have hcd : ContDiff ℝ 1 (fun w ↦ log (maxwellian n u θ w)) :=
    contDiff_iff_contDiffAt.mpr fun w ↦ (contDiffAt_log.mpr (maxwellian_pos hn hθ u w).ne').comp w
      ((maxwellian_contDiff u).of_le (by simp)).contDiffAt
  let c₀ : ℝ := log (n / (2 * π * θ) ^ ((d : ℝ) / 2))
  let C : ℝ := |c₀| + (1 + ‖u‖) ^ 2 / (2 * θ) + θ⁻¹ * (1 + ‖u‖)
  refine ⟨hcd, C, by positivity, 2, fun w ↦ ?_⟩; have hwu := norm_sub_le_mul_one_add w u
  have hwu_sq : ‖w - u‖ ^ 2 ≤ (1 + ‖u‖) ^ 2 * (1 + ‖w‖) ^ 2 := by
    simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hwu 2
  have h1w : 1 ≤ (1 + ‖w‖) ^ 2 ∧ 1 + ‖w‖ ≤ (1 + ‖w‖) ^ 2 :=
    ⟨by nlinarith [norm_nonneg w], by nlinarith [norm_nonneg w]⟩
  refine ⟨?_, ?_⟩
  · have hlog : log (maxwellian n u θ w) = c₀ - ‖w - u‖ ^ 2 / (2 * θ) := by
      rw [congrFun (maxwellian_def n u θ) w, log_mul (by positivity) (exp_pos _).ne', log_exp]; ring
    have habs : |c₀ - ‖w - u‖ ^ 2 / (2 * θ)| ≤ |c₀| + ‖w - u‖ ^ 2 / (2 * θ) :=
      (abs_sub _ _).trans (add_le_add le_rfl (by rw [abs_of_nonneg (by positivity)]))
    have hdiv : ‖w - u‖ ^ 2 / (2 * θ) ≤ ((1 + ‖u‖) ^ 2 / (2 * θ)) * (1 + ‖w‖) ^ 2 := by
      rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hwu_sq (by positivity)
    dsimp only; rw [hlog]; dsimp [C]; linarith [mul_le_mul_of_nonneg_left h1w.1 (abs_nonneg c₀),
      (by positivity : 0 ≤ (θ⁻¹ * (1 + ‖u‖)) * (1 + ‖w‖) ^ 2)]
  · rw [gradient_log_maxwellian hn hθ u w, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_pos (inv_pos.mpr hθ)]; dsimp [C]
    linarith [mul_le_mul_of_nonneg_left hwu (inv_nonneg.mpr hθ.le),
      mul_le_mul_of_nonneg_left h1w.2 (by positivity : 0 ≤ θ⁻¹ * (1 + ‖u‖)),
      (by positivity : 0 ≤ (|c₀| + (1 + ‖u‖) ^ 2 / (2 * θ)) * (1 + ‖w‖) ^ 2)]
private lemma weighted_exp_decay_flux {φ : Vel d → ℝ} {J : Vel d → Vel d}
    (hφ : HasPolyGrowth1 φ) (hJ : HasExpDecay1 J) :
    Integrable (fun w ↦ φ w • J w) ∧ HasZeroBoundaryFlux (fun w ↦ φ w • J w) ∧
    Integrable (fun w ↦ φ w * vecDivergence J w) ∧ Integrable (fun w ↦ ⟪∇ φ w, J w⟫) := by
  obtain ⟨hφ_cd, C₂, hC₂, p, hp⟩ := hφ; obtain ⟨hJ_cd, C₁, hC₁, a, ha, m, hx⟩ := hJ; let D := C₂ + 1
  have hφ_le (w : Vel d) : |φ w| ≤ D * (1 + ‖w‖) ^ p ∧ ‖∇ φ w‖ ≤ D * (1 + ‖w‖) ^ p :=
    ⟨(hp w).1.trans (mul_le_mul_of_nonneg_right (by dsimp [D]; linarith) (by positivity)),
      (hp w).2.trans (mul_le_mul_of_nonneg_right (by dsimp [D]; linarith) (by positivity))⟩
  let K : ℝ := 2 * D * C₁
  have hpd (w : Vel d) : ‖φ w • J w‖ ≤ K * (1 + ‖w‖) ^ (p + m) * exp (-a * ‖w‖) ∧
      ‖fderiv ℝ (fun z ↦ φ z • J z) w‖ ≤ K * (1 + ‖w‖) ^ (p + m) * exp (-a * ‖w‖) := by
    let P := (1 + ‖w‖) ^ (p + m) * exp (-a * ‖w‖); have : 0 ≤ D * C₁ * P := by positivity
    have hrw : (D * (1 + ‖w‖) ^ p) * (C₁ * (1 + ‖w‖) ^ m * exp (-a * ‖w‖)) = D * C₁ * P := by
      dsimp [P]; rw [pow_add]; ring
    have hm1 := hrw ▸ mul_le_mul (hφ_le w).1 (hx w).1 (norm_nonneg _) (by positivity)
    have hm2 := hrw ▸ mul_le_mul (hφ_le w).1 (hx w).2 (norm_nonneg _) (by positivity)
    have hm3 := hrw ▸ mul_le_mul (hφ_le w).2 (hx w).1 (norm_nonneg _) (by positivity)
    obtain ⟨hn1, hn2⟩ := norm_smul_and_fderiv_le
      (hφ_cd.differentiable one_ne_zero w) (hJ_cd.differentiable one_ne_zero w)
    exact ⟨by rw [hn1, mul_assoc]; change _ ≤ K * P; dsimp [K]; linarith,
      by rw [mul_assoc]; change _ ≤ K * P; dsimp [K]; linarith⟩
  have hf0 := hasZeroBoundaryFlux_of_exp_decay (hφ_cd.smul hJ_cd) ⟨K, by positivity, a, ha, _, hpd⟩
  have hdiv_cont : Continuous (vecDivergence J) := by
    rw [funext (vecDivergence_eq_sum J)]; have := hJ_cd.continuous_fderiv one_ne_zero; fun_prop
  have hint_div := integrable_of_norm_le_pow_mul_exp (hφ_cd.continuous.mul hdiv_cont)
    (D * (d : ℝ) * C₁) ha (p + m) fun w ↦ by
      have hdiv_le : |vecDivergence J w| ≤ (d : ℝ) * ‖fderiv ℝ J w‖ := by
        rw [vecDivergence_eq_sum, ← Real.norm_eq_abs]; refine (norm_sum_le _ _).trans ?_
        simpa using Finset.sum_le_sum (s := Finset.univ) fun k _ ↦ norm_inner_fderiv_single_le J w k
      have hm_div := mul_le_mul (hφ_le w).1
        (hdiv_le.trans (mul_le_mul_of_nonneg_left (hx w).2 (Nat.cast_nonneg d)))
        (abs_nonneg _) (by positivity)
      rw [Pi.mul_apply, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, pow_add]; linarith
  refine ⟨hf0.1, hf0.2, hint_div, integrable_of_norm_le_pow_mul_exp
    ((hφ_cd.continuous_gradient one_ne_zero).inner hJ_cd.continuous) (D * C₁) ha (p + m) fun w ↦ ?_⟩
  have hm_in := (norm_inner_le_norm (𝕜 := ℝ) (∇ φ w) (J w)).trans
    (mul_le_mul (hφ_le w).2 (hx w).1 (norm_nonneg _) (by positivity))
  rw [pow_add]; linarith
private lemma const_one_poly_growth : HasPolyGrowth1 (fun _ : Vel d ↦ (1 : ℝ)) :=
  ⟨contDiff_const, 1, zero_le_one, 0, fun w ↦ ⟨by simp, by
    rw [show (fun _ : Vel d ↦ (1 : ℝ)) = Function.const (Vel d) 1 from rfl, gradient_const]; simp⟩⟩
private lemma coord_poly_growth (k : Fin d) : HasPolyGrowth1 (fun w : Vel d ↦ w k) :=
  ⟨(proj (𝕜 := ℝ) (ι := Fin d) k).contDiff, 1, zero_le_one, 1, fun w ↦
    ⟨by simpa using (PiLp.norm_apply_le w k).trans (by linarith),
      by rw [gradient_coord k w]; simp [norm_nonneg w]⟩⟩
private lemma norm_sq_poly_growth : HasPolyGrowth1 (fun w : Vel d ↦ ‖w‖ ^ 2) := by
  refine ⟨contDiff_id.norm_sq ℝ, 2, zero_le_two, 2, fun w ↦ ⟨by
    rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [norm_nonneg w], ?_⟩⟩
  rw [show ∇ (fun z : Vel d ↦ ‖z‖ ^ 2) w = (2 : ℝ) • w by
    simpa using TauCeti.gradient_norm_sq_sub (0 : Vel d) w,
    norm_smul, Real.norm_of_nonneg zero_le_two]; nlinarith [norm_nonneg w]
namespace IsAdmissibleVelocityDensity
variable {f : Vel d → ℝ} (hf : IsAdmissibleVelocityDensity d f)
include hf
private lemma continuous : Continuous f := hf.contDiff.continuous
private lemma differentiable : Differentiable ℝ f := hf.contDiff.differentiable (by simp)
private lemma contDiff_gradient : ContDiff ℝ ∞ (∇ f) := hf.contDiff.gradient_right (by simp)
private lemma contDiff_log : ContDiff ℝ ∞ (fun v ↦ log (f v)) := contDiff_iff_contDiffAt.mpr
  fun v ↦ (contDiffAt_log.mpr (hf.pos v).ne').comp v hf.contDiff.contDiffAt
private lemma gradient_log_eq (w : Vel d) : ∇ (fun z ↦ log (f z)) w = (f w)⁻¹ • ∇ f w :=
  ((hasDerivAt_log (hf.pos w).ne').comp_hasGradientAt (hf.differentiable w).hasGradientAt).gradient
private lemma gradient_smul_log_eq (w : Vel d) : f w • ∇ (fun z ↦ log (f z)) w = ∇ f w := by
  rw [hf.gradient_log_eq w, smul_smul, mul_inv_cancel₀ (hf.pos w).ne', one_smul]
private lemma exp_decay_grad : HasExpDecay1 (∇ f) := let ⟨C, hC, a, ha, h⟩ := hf.exp_decay
  ⟨hf.contDiff_gradient.of_le (by simp), C, hC, a, ha, 0,
    fun v ↦ ⟨by simpa using (h v).2.1, by simpa using (h v).2.2⟩⟩
private lemma integrable_and_flux_gradient : Integrable (∇ f) ∧ HasZeroBoundaryFlux (∇ f) :=
  hasZeroBoundaryFlux_of_exp_decay hf.exp_decay_grad.1 hf.exp_decay_grad.2
private lemma integrable_of_le_mul_f {E : Type*} [NormedAddCommGroup E] {g : Vel d → E}
    (hg : Continuous g) (D : ℝ) (hD : 0 ≤ D) (p : ℕ)
    (h : ∀ v, ‖g v‖ ≤ D * (1 + ‖v‖) ^ p * f v) : Integrable g := by
  obtain ⟨C, _, a, ha, hx⟩ := hf.exp_decay; refine integrable_of_norm_le_pow_mul_exp hg (D * C) ha p
    fun v ↦ ((h v).trans (mul_le_mul_of_nonneg_left (hx v).1
      (mul_nonneg hD (pow_nonneg (add_nonneg zero_le_one (norm_nonneg v)) p)))).trans_eq (by ring)
/-- Zeroth-moment integrability of an admissible velocity density. -/
theorem integrable : Integrable f := hf.integrable_of_le_mul_f hf.continuous 1 zero_le_one 0
  fun v ↦ by simp [Real.norm_of_nonneg (hf.pos v).le]
/-- First-moment integrability $\mathbf{v} \mapsto f(\mathbf{v})\mathbf{v}$. -/
theorem integrable_smul_id : Integrable (fun v ↦ f v • v) :=
  hf.integrable_of_le_mul_f (hf.continuous.smul continuous_id) 1 zero_le_one 1 fun v ↦ by
    rw [norm_smul, Real.norm_of_nonneg (hf.pos v).le]; nlinarith [hf.pos v, norm_nonneg v]
/-- Second-moment integrability $\mathbf{v} \mapsto \|\mathbf{v}\|^2 f(\mathbf{v})$. -/
theorem integrable_norm_sq : Integrable (fun v ↦ ‖v‖ ^ 2 * f v) :=
  hf.integrable_of_le_mul_f ((continuous_norm.pow 2).mul hf.continuous) 1 zero_le_one 2 fun v ↦ by
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hf.pos v).le), one_mul]
    exact mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg v]) (hf.pos v).le
/-- Integrability of $f \log f$ over $\mathbb{R}^d$. -/
theorem integrable_mul_log : Integrable (fun v ↦ f v * log (f v)) :=
  let ⟨C₂, hC₂, p, hl⟩ := hf.log_poly_growth
  hf.integrable_of_le_mul_f (hf.continuous.mul hf.contDiff_log.continuous) C₂ hC₂ p fun v ↦ by
    rw [norm_mul, Real.norm_of_nonneg (hf.pos v).le, Real.norm_eq_abs, mul_comm (f v)]
    exact mul_le_mul_of_nonneg_right (hl v).1 (hf.pos v).le
/-- Integrability of the Boltzmann entropy integrand $f \log f - f$ over $\mathbb{R}^d$. -/
theorem integrable_speciesEntropy : Integrable (fun v ↦ f v * log (f v) - f v) :=
  hf.integrable_mul_log.sub hf.integrable
/-- Integrability of $\nabla f$ over $\mathbb{R}^d$. -/
theorem integrable_gradient : Integrable (∇ f) := hf.integrable_and_flux_gradient.1
/-- Zero-boundary-flux property for $\mathbf{v} \mapsto f(\mathbf{v})\mathbf{v}$. -/
theorem hasZeroBoundaryFlux_smul_id : HasZeroBoundaryFlux (fun v ↦ f v • v) := by
  obtain ⟨C, hC, a, ha, hexp⟩ := hf.exp_decay
  obtain ⟨hcd, hbd⟩ := exp_decay_smul_affine (hf.contDiff.of_le (by simp)) hC.le
    (fun v ↦ ⟨by simpa [abs_of_pos (hf.pos v)] using (hexp v).1, (hexp v).2.1⟩) 1 0
  simpa [one_smul, sub_zero] using (hasZeroBoundaryFlux_of_exp_decay hcd
    ⟨2 * C, by positivity, a, ha, 1, fun v ↦ by simpa [pow_one, mul_comm C 2] using hbd v⟩).2
/-- The integral of $\nabla f$ over $\mathbb{R}^d$ vanishes. -/
theorem integral_gradient_eq_zero : ∫ v, ∇ f v = 0 := by
  obtain ⟨C, hC, a, ha, hx⟩ := hf.exp_decay; ext k
  let ek : Vel d := single k 1; have hek : ‖ek‖ = 1 := by simp [ek]
  have hflux : HasZeroBoundaryFlux (fun v : Vel d ↦ f v • ek) := (hasZeroBoundaryFlux_of_exp_decay
    (show ContDiff ℝ 1 fun v : Vel d ↦ f v • ek from (hf.contDiff.of_le (by simp)).smul
      contDiff_const) ⟨C, hC, a, ha, 0, fun v ↦ by
      obtain ⟨h1, h2⟩ := norm_smul_and_fderiv_le (hf.differentiable v) (differentiableAt_const ek)
      rw [hek, mul_one, abs_of_pos (hf.pos v)] at h1
      rw [fderiv_const_apply, norm_zero, mul_zero, zero_add, hek, mul_one] at h2
      exact ⟨by simpa [h1] using (hx v).1, by simpa using h2.trans (hx v).2.1⟩⟩).2
  have h0 := integral_vecDivergence_eq_zero hflux
  rw [show vecDivergence (fun v : Vel d ↦ f v • ek) = fun v ↦ ⟪ek, ∇ f v⟫ from funext fun v ↦ by
    rw [vecDivergence_smul (hf.differentiable v) (differentiableAt_const _),
      show vecDivergence (fun _ : Vel d ↦ ek) v = 0 by simp [vecDivergence_def],
      mul_zero, zero_add, real_inner_comm]] at h0
  rw [PiLp.zero_apply, show (∫ v, ∇ f v) k = ⟪ek, ∫ v, ∇ f v⟫ by simp [ek, inner_single_left],
    ← integral_inner hf.integrable_gradient ek, h0]
/-- Scalar virial identity $\int \langle \mathbf{v}, \nabla f\rangle\,d\mathbf{v} = -d\,n$. -/
theorem integral_inner_gradient_eq : ∫ v, ⟪v, ∇ f v⟫ = -(d : ℝ) * numberDensity f := by
  have hdiv_id : vecDivergence (fun w : Vel d ↦ w) = fun _ ↦ (d : ℝ) := funext fun v ↦ by
    rw [vecDivergence_eq_sum]; have hterm (k : Fin d) :
        ⟪single k (1 : ℝ), fderiv ℝ (fun w : Vel d ↦ w) v (single k 1)⟫ = 1 := by
      rw [fderiv_fun_id, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq]; simp
    simp_rw [hterm]; simp
  have hibp := integral_mul_vecDivergence_eq_neg hf.differentiable differentiable_fun_id
    hf.hasZeroBoundaryFlux_smul_id (by rw [hdiv_id]; exact hf.integrable.mul_const (d : ℝ))
  rw [hdiv_id] at hibp; dsimp only at hibp; rw [integral_mul_const, ← numberDensity_def] at hibp
  linarith [show ∫ v, ⟪∇ f v, v⟫ = ∫ v, ⟪v, ∇ f v⟫ from
    integral_congr_ae (ae_of_all _ fun _ ↦ real_inner_comm _ _)]
/-- Strict positivity of the species number density $n > 0$. -/
theorem numberDensity_pos : 0 < numberDensity f := by
  rw [numberDensity_def, integral_pos_iff_support_of_nonneg (fun v ↦ (hf.pos v).le) hf.integrable]
  exact hf.continuous.isOpen_support.measure_pos volume ⟨0, (hf.pos 0).ne'⟩
/-- Strict positivity of the species temperature $T > 0$ in dimension $d \ge 1$ for $m > 0$. -/
theorem temperature_pos {m : ℝ} (hd : 0 < d) (hm : 0 < m) : 0 < temperature d m f := by
  let u := bulkVelocity m f; let g : Vel d → ℝ := fun v ↦ ‖v - u‖ ^ 2 * f v
  have hg_int : Integrable g := by
    have hin : Integrable (fun v ↦ ⟪f v • v, u⟫) := hf.integrable_smul_id.inner_const u
    rw [show g = fun v ↦ (‖v‖ ^ 2 * f v - 2 * ⟪f v • v, u⟫) + ‖u‖ ^ 2 * f v from
      funext fun v ↦ by dsimp [g]; rw [norm_sub_sq_real, real_inner_smul_left]; ring]
    exact (hf.integrable_norm_sq.sub (hin.const_mul 2)).add (hf.integrable.const_mul _)
  have hg_cont : Continuous g := ((continuous_id.sub continuous_const).norm.pow 2).mul hf.continuous
  let v₀ : Vel d := u + single ⟨0, hd⟩ 1
  have hint_pos : 0 < ∫ v, g v := (integral_pos_iff_support_of_nonneg
    (fun v ↦ mul_nonneg (sq_nonneg _) (hf.pos v).le) hg_int).mpr
    (hg_cont.isOpen_support.measure_pos volume ⟨v₀, (show 0 < g v₀ by simp [g, v₀, hf.pos v₀]).ne'⟩)
  have hn : 0 < numberDensity f := hf.numberDensity_pos; rw [temperature_def]; positivity
section MaxwellianFlux
variable {n θ : ℝ} (hn : 0 < n) (hθ : 0 < θ) (u : Vel d)
include hn hθ
private lemma fpFlux_weighted {φ : Vel d → ℝ} (hφ : HasPolyGrowth1 φ) :
    Integrable (fun w ↦ φ w • fpFluxVec n u θ f w) ∧
    HasZeroBoundaryFlux (fun w ↦ φ w • fpFluxVec n u θ f w) ∧
    Integrable (fun w ↦ φ w * linearFokkerPlanckOp (maxwellian n u θ) f w) ∧
    Integrable (fun w ↦ ⟪∇ φ w, fpFluxVec n u θ f w⟫) := by
  obtain ⟨C, hC, a, ha, hx⟩ := hf.exp_decay
  obtain ⟨hcd2, hbd2⟩ := exp_decay_smul_affine (hf.contDiff.of_le (by simp)) hC.le
    (fun w ↦ ⟨by simpa [abs_of_pos (hf.pos w)] using (hx w).1, (hx w).2.1⟩) θ⁻¹ u
  have heq : fpFluxVec n u θ f = ∇ f + fun w ↦ f w • (θ⁻¹ • (w - u)) := funext fun w ↦ by
    dsimp only [fpFluxVec]
    rw [maxwellian_smul_gradient_div_eq ((maxwellian_contDiff u).differentiable (by simp) w)
      (hf.differentiable w) (maxwellian_pos hn hθ u w), gradient_log_maxwellian hn hθ u w]
    simp only [Pi.add_apply, neg_smul, smul_neg, sub_neg_eq_add]
  have hJ_cd : ContDiff ℝ 1 (fpFluxVec n u θ f) :=
    heq ▸ (hf.contDiff_gradient.of_le (by simp)).add hcd2
  let K : ℝ := C + C * |θ⁻¹| * (2 + ‖u‖)
  have hJ_exp (w : Vel d) : ‖fpFluxVec n u θ f w‖ ≤ K * (1 + ‖w‖) ^ 1 * exp (-a * ‖w‖) ∧
      ‖fderiv ℝ (fpFluxVec n u θ f) w‖ ≤ K * (1 + ‖w‖) ^ 1 * exp (-a * ‖w‖) := by
    let E : ℝ := (1 + ‖w‖) * exp (-a * ‖w‖); have hw := norm_nonneg w
    have hE : exp (-a * ‖w‖) ≤ E := le_mul_of_one_le_left (exp_pos _).le (by linarith)
    have hb1 : ‖∇ f w‖ ≤ C * E := (hx w).2.1.trans (mul_le_mul_of_nonneg_left hE hC.le)
    have hb2 : ‖fderiv ℝ (∇ f) w‖ ≤ C * E := (hx w).2.2.trans (mul_le_mul_of_nonneg_left hE hC.le)
    obtain ⟨hd1, hd2⟩ := hbd2 w; rw [mul_assoc _ _ (exp _)] at hd1 hd2
    rw [heq, Pi.add_apply, fderiv_add (hf.contDiff_gradient.differentiable (by simp) w)
      (hcd2.differentiable one_ne_zero w), pow_one, mul_assoc]
    dsimp [K]; exact ⟨(norm_add_le _ _).trans (by linarith), (norm_add_le _ _).trans (by linarith)⟩
  simpa only [fpFluxVec, linearFokkerPlanckOp_def] using
    weighted_exp_decay_flux hφ ⟨hJ_cd, K, by positivity, a, ha, 1, hJ_exp⟩
private lemma log_div_maxwellian_poly_growth :
    HasPolyGrowth1 (fun w ↦ log (f w / maxwellian n u θ w)) := by
  let M := maxwellian n u θ; simp_rw [log_div (hf.pos _).ne' (maxwellian_pos hn hθ u _).ne']
  obtain ⟨hM_cd, C_M, hC_M, q, hM⟩ := log_maxwellian_poly_growth hn hθ u
  obtain ⟨C_f, hC_f, p, hl⟩ := hf.log_poly_growth
  have hf_cd : ContDiff ℝ 1 (fun w ↦ log (f w)) := hf.contDiff_log.of_le (by simp)
  refine ⟨hf_cd.sub hM_cd, C_f + C_M, by positivity, max p q, fun w ↦ ?_⟩
  have h1w : 1 ≤ 1 + ‖w‖ := by linarith [norm_nonneg w]
  have hp1 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1w (le_max_left p q)) hC_f
  have hp2 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1w (le_max_right p q)) hC_M
  refine ⟨by linarith [abs_sub (log (f w)) (log (M w)), (hl w).1, (hM w).1], ?_⟩
  rw [show (fun z ↦ log (f z) - log (M z)) = (fun z ↦ log (f z)) - fun z ↦ log (M z) from rfl,
    TauCeti.gradient_sub (hf_cd.differentiable one_ne_zero w) (hM_cd.differentiable one_ne_zero w)]
  linarith [norm_sub_le (∇ (fun z ↦ log (f z)) w) (∇ (fun z ↦ log (M z)) w), (hl w).2, (hM w).2]
/-- Zero-boundary-flux property for $M \nabla(f / M)$ against $M = M_{n, \mathbf{u}, \theta}$. -/
theorem hasZeroBoundaryFlux_fpFlux :
    HasZeroBoundaryFlux (fun w ↦ maxwellian n u θ w • ∇ (fun z ↦ f z / maxwellian n u θ z) w) := by
  simpa [one_smul] using (hf.fpFlux_weighted hn hθ u const_one_poly_growth).2.1
/-- Integrability of the Fokker-Planck flux $M \nabla(f / M)$ over $\mathbb{R}^d$. -/
theorem integrable_fpFlux :
    Integrable (fun w ↦ maxwellian n u θ w • ∇ (fun z ↦ f z / maxwellian n u θ z) w) := by
  simpa [one_smul] using (hf.fpFlux_weighted hn hθ u const_one_poly_growth).1
/-- Coordinate-weighted Fokker-Planck flux $w_k M\nabla(f/M)$ has zero boundary flux. -/
theorem hasZeroBoundaryFlux_coord_fpFlux (k : Fin d) : HasZeroBoundaryFlux
    (fun w ↦ w k • (maxwellian n u θ w • ∇ (fun z ↦ f z / maxwellian n u θ z) w)) :=
  (hf.fpFlux_weighted hn hθ u (coord_poly_growth k)).2.1
/-- Integrability of $\mathbf{v} \mapsto \mathcal{L}(f, M)(\mathbf{v})\mathbf{v}$. -/
theorem integrable_linearFokkerPlanckOp_smul_id :
    Integrable (fun v ↦ linearFokkerPlanckOp (maxwellian n u θ) f v • v) := by
  rw [show (fun v : Vel d ↦ linearFokkerPlanckOp (maxwellian n u θ) f v • v) = fun v ↦ ∑ k : Fin d,
      (v k * linearFokkerPlanckOp (maxwellian n u θ) f v) • single k 1 from
    funext fun v ↦ by ext k; simp [single, Pi.single_apply, mul_comm]]
  exact integrable_finsetSum _ fun k _ ↦
    ((hf.fpFlux_weighted hn hθ u (coord_poly_growth k)).2.2.1).smul_const _
/-- Squared-norm-weighted Fokker-Planck flux $\|\mathbf{w}\|^2 M\nabla(f/M)$ has zero flux. -/
theorem hasZeroBoundaryFlux_norm_sq_fpFlux : HasZeroBoundaryFlux
    (fun w ↦ ‖w‖ ^ 2 • (maxwellian n u θ w • ∇ (fun z ↦ f z / maxwellian n u θ z) w)) :=
  (hf.fpFlux_weighted hn hθ u norm_sq_poly_growth).2.1
/-- Integrability of $\|\mathbf{w}\|^2 \mathcal{L}(f, M_{n, \mathbf{u}, \theta})(\mathbf{w})$. -/
theorem integrable_norm_sq_linearFokkerPlanckOp :
    Integrable (fun w ↦ ‖w‖ ^ 2 * linearFokkerPlanckOp (maxwellian n u θ) f w) :=
  (hf.fpFlux_weighted hn hθ u norm_sq_poly_growth).2.2.1
/-- Integrability of $\langle \mathbf{w}, M(\mathbf{w})\nabla(f/M)(\mathbf{w})\rangle$. -/
theorem integrable_inner_fpFlux :
    Integrable (fun w ↦ ⟪w, maxwellian n u θ w • ∇ (fun z ↦ f z / maxwellian n u θ z) w⟫) :=
  (((hf.fpFlux_weighted hn hθ u norm_sq_poly_growth).2.2.2).const_mul (1 / 2 : ℝ)).congr
    (ae_of_all _ fun w ↦ by dsimp only [fpFluxVec]; rw [show ∇ (fun z : Vel d ↦ ‖z‖ ^ 2) w =
      (2 : ℝ) • w by simpa using TauCeti.gradient_norm_sq_sub (0 : Vel d) w,
      real_inner_smul_left]; ring)
/-- Relative-logarithm-weighted flux $\log(f/M) M\nabla(f/M)$ has zero boundary flux. -/
theorem hasZeroBoundaryFlux_log_div_fpFlux : HasZeroBoundaryFlux (fun w ↦
    log (f w / maxwellian n u θ w) • (maxwellian n u θ w • ∇ (fun z ↦ f z / maxwellian n u θ z) w))
    := (hf.fpFlux_weighted hn hθ u (hf.log_div_maxwellian_poly_growth hn hθ u)).2.1
/-- Integrability of $\log(f / M) \mathcal{L}(f, M)$ over $\mathbb{R}^d$. -/
theorem integrable_log_div_linearFokkerPlanckOp : Integrable (fun w ↦
    log (f w / maxwellian n u θ w) * linearFokkerPlanckOp (maxwellian n u θ) f w) :=
  (hf.fpFlux_weighted hn hθ u (hf.log_div_maxwellian_poly_growth hn hθ u)).2.2.1
/-- Integrability of the Fisher dissipation integrand $(M^2 / f) \|\nabla(f / M)\|^2$. -/
theorem integrable_fisherDissipation : Integrable (fun w ↦
    (maxwellian n u θ w ^ 2 / f w) * ‖∇ (fun z ↦ f z / maxwellian n u θ z) w‖ ^ 2) := by
  let M := maxwellian n u θ; refine ((hf.fpFlux_weighted hn hθ u
    (hf.log_div_maxwellian_poly_growth hn hθ u)).2.2.2).congr (ae_of_all _ fun w ↦ ?_)
  have hM_pos : 0 < M w := maxwellian_pos hn hθ u w; have hf_pos : 0 < f w := hf.pos w
  have hdiv_diff : DifferentiableAt ℝ (fun z ↦ f z / M z) w := by
    simp_rw [div_eq_mul_inv]; exact (hf.differentiable w).mul
      (((maxwellian_contDiff u).differentiable (by simp) w).inv hM_pos.ne')
  have hgrad_log : ∇ (fun z ↦ log (f z / M z)) w = (f w / M w)⁻¹ • ∇ (fun z ↦ f z / M z) w :=
    (HasDerivAt.comp_hasGradientAt (g := fun z ↦ f z / M z)
      (hasDerivAt_log (div_pos hf_pos hM_pos).ne') hdiv_diff.hasGradientAt).gradient
  dsimp only [M, fpFluxVec] at hgrad_log ⊢; rw [hgrad_log, real_inner_smul_left]
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq]; field_simp [hf_pos.ne', hM_pos.ne']
/-- Logarithm-weighted Fokker-Planck flux $\log(f) M\nabla(f/M)$ has zero boundary flux. -/
theorem hasZeroBoundaryFlux_log_fpFlux : HasZeroBoundaryFlux (fun w ↦
    log (f w) • (maxwellian n u θ w • ∇ (fun z ↦ f z / maxwellian n u θ z) w)) :=
  (hf.fpFlux_weighted hn hθ u ⟨hf.contDiff_log.of_le (by simp), hf.log_poly_growth⟩).2.1
/-- Integrability of $\log(f) \mathcal{L}(f, M_{n, \mathbf{u}, \theta})$ over $\mathbb{R}^d$. -/
theorem integrable_log_linearFokkerPlanckOp :
    Integrable (fun w ↦ log (f w) * linearFokkerPlanckOp (maxwellian n u θ) f w) :=
  (hf.fpFlux_weighted hn hθ u ⟨hf.contDiff_log.of_le (by simp), hf.log_poly_growth⟩).2.2.1
/-- Zero-boundary-flux property for $f \nabla(\log f - \log M_{n, \mathbf{u}, \theta})$. -/
theorem hasZeroBoundaryFlux_smul_grad_log_diff : HasZeroBoundaryFlux (fun w ↦
    f w • ∇ (fun z ↦ log (f z) - log (maxwellian n u θ z)) w) := by
  let M := maxwellian n u θ; refine (congrArg HasZeroBoundaryFlux (funext fun w ↦ ?_)).mpr
    (hf.hasZeroBoundaryFlux_fpFlux hn hθ u)
  have hM_d : DifferentiableAt ℝ M w := (maxwellian_contDiff u).differentiable (by simp) w
  have hlogM := (differentiableAt_log (maxwellian_pos hn hθ u w).ne').comp w hM_d
  rw [show (fun z ↦ log (f z) - log (M z)) = (fun z ↦ log (f z)) - log ∘ M from rfl,
    TauCeti.gradient_sub (hf.contDiff_log.differentiable (by simp) w) hlogM, smul_sub,
    hf.gradient_smul_log_eq w,
    maxwellian_smul_gradient_div_eq hM_d (hf.differentiable w) (maxwellian_pos hn hθ u w)]; rfl
/-- Integrability of $\langle \nabla f, \nabla(\log f - \log M_{n, \mathbf{u}, \theta})\rangle$. -/
theorem integrable_inner_grad_log_diff :
    Integrable (fun w ↦ ⟪∇ f w, ∇ (fun z ↦ log (f z) - log (maxwellian n u θ z)) w⟫) := by
  have hφ := hf.log_div_maxwellian_poly_growth hn hθ u
  simp_rw [HasPolyGrowth1, log_div (hf.pos _).ne' (maxwellian_pos hn hθ u _).ne'] at hφ
  exact (weighted_exp_decay_flux hφ hf.exp_decay_grad).2.2.2.congr
    (ae_of_all _ fun _ ↦ real_inner_comm _ _)
/-- Integrability of $f \Delta(\log f - \log M_{n, \mathbf{u}, \theta})$ over $\mathbb{R}^d$. -/
theorem integrable_mul_laplacian_log_diff :
    Integrable (fun w ↦ f w * Δ (fun z ↦ log (f z) - log (maxwellian n u θ z)) w) := by
  let M := maxwellian n u θ; have hlap_id (w : Vel d) :
      f w * Δ (fun z ↦ log (f z) - log (M z)) w =
        Δ f w - f w * ‖∇ (fun z ↦ log (f z)) w‖ ^ 2 + ((d : ℝ) / θ) * f w := by
    have hlogM_cd2 : ContDiffAt ℝ 2 (fun z ↦ log (M z)) w := (contDiffAt_log.mpr
      (maxwellian_pos hn hθ u w).ne').comp w ((maxwellian_contDiff u).of_le (by simp)).contDiffAt
    have hcomp := ContDiffAt.laplacian_comp (contDiffAt_log.mpr (hf.pos w).ne')
      (hf.contDiff.of_le (by simp)).contDiffAt
    rw [show (fun z ↦ log (f z) - log (M z)) = (fun z ↦ log (f z)) - fun z ↦ log (M z) from rfl,
      ContDiffAt.laplacian_sub (hf.contDiff_log.of_le (by simp)).contDiffAt hlogM_cd2,
      laplacian_log_maxwellian hn hθ u w, hf.gradient_log_eq w,
      show Δ (fun z ↦ log (f z)) w = Δ (log ∘ f) w from rfl, hcomp,
      show deriv (deriv log) (f w) = -((f w) ^ 2)⁻¹ by rw [deriv_log', deriv_inv],
      deriv_log, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hf.pos w).le)]
    field_simp [(hf.pos w).ne', hθ.ne']; ring
  obtain ⟨C₂, _, p, hl⟩ := hf.log_poly_growth
  have hlap_int : Integrable (Δ f) := hf.integrable_and_flux_gradient.2.integrable_div.congr
    (ae_of_all _ fun v ↦
      vecDivergence_gradient_eq_laplacian (hf.contDiff.of_le (by simp)).contDiffAt)
  have hgrad_sq_int : Integrable (fun w ↦ f w * ‖∇ (fun z ↦ log (f z)) w‖ ^ 2) :=
    hf.integrable_of_le_mul_f
      (hf.continuous.mul (((hf.contDiff_log.continuous_gradient (by simp)).norm).pow 2))
      (C₂ ^ 2) (sq_nonneg C₂) (2 * p) fun w ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (hf.pos w).le (sq_nonneg _)), mul_comm (f w)]
        have hsq : ‖∇ (fun z ↦ log (f z)) w‖ ^ 2 ≤ C₂ ^ 2 * (1 + ‖w‖) ^ (2 * p) := by
          simpa [mul_pow, ← pow_mul, mul_comm p 2] using
            pow_le_pow_left₀ (norm_nonneg _) (hl w).2 2
        exact mul_le_mul_of_nonneg_right hsq (hf.pos w).le
  rw [funext hlap_id]; exact (hlap_int.sub hgrad_sq_int).add (hf.integrable.const_mul ((d : ℝ) / θ))
end MaxwellianFlux
end IsAdmissibleVelocityDensity
/-! ### 4. Concrete Admissible Witnesses and Smooth Time Evolution -/
/-- Admissible velocity densities form a convex cone closed under pointwise addition. -/
theorem IsAdmissibleVelocityDensity.add {f₁ f₂ : Vel d → ℝ}
    (hf₁ : IsAdmissibleVelocityDensity d f₁) (hf₂ : IsAdmissibleVelocityDensity d f₂) :
    IsAdmissibleVelocityDensity d (fun v ↦ f₁ v + f₂ v) := by
  obtain ⟨C₁, hC₁, a₁, ha₁, hex₁⟩ := hf₁.exp_decay; obtain ⟨C₂, hC₂, a₂, ha₂, hex₂⟩ := hf₂.exp_decay
  obtain ⟨D₁, hD₁, p₁, hl₁⟩ := hf₁.log_poly_growth; obtain ⟨D₂, hD₂, p₂, hl₂⟩ := hf₂.log_poly_growth
  refine ⟨hf₁.contDiff.add hf₂.contDiff, fun v ↦ add_pos (hf₁.pos v) (hf₂.pos v), ?_, ?_⟩
  · let a := min a₁ a₂; refine ⟨C₁ + C₂, by positivity, a, lt_min ha₁ ha₂, fun v ↦ ?_⟩
    have he (x : ℝ) (hx : a ≤ x) :=
      exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hx) (norm_nonneg v))
    have hsum : C₁ * exp (-a₁ * ‖v‖) + C₂ * exp (-a₂ * ‖v‖) ≤ (C₁ + C₂) * exp (-a * ‖v‖) := by
      nlinarith [he a₁ (min_le_left _ _), he a₂ (min_le_right _ _)]
    have hg : ∇ (fun w ↦ f₁ w + f₂ w) = ∇ f₁ + ∇ f₂ :=
      funext fun w ↦ TauCeti.gradient_add (hf₁.differentiable w) (hf₂.differentiable w)
    refine ⟨(add_le_add (hex₁ v).1 (hex₂ v).1).trans hsum, ?_, ?_⟩
    · rw [hg]; exact ((norm_add_le _ _).trans (add_le_add (hex₁ v).2.1 (hex₂ v).2.1)).trans hsum
    · rw [hg, fderiv_add (hf₁.contDiff_gradient.differentiable (by simp) v)
        (hf₂.contDiff_gradient.differentiable (by simp) v)]
      exact ((norm_add_le _ _).trans (add_le_add (hex₁ v).2.2 (hex₂ v).2.2)).trans hsum
  · let cL := |log (C₁ + C₂)|; let K := D₁ + D₂ + cL; let q := max p₁ p₂
    have hcL : 0 ≤ cL := abs_nonneg _; refine ⟨K, by positivity, q, fun v ↦ ?_⟩
    have h1v : 1 ≤ 1 + ‖v‖ := le_add_of_nonneg_right (norm_nonneg v)
    have hp₁ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1v (le_max_left p₁ p₂)) hD₁
    have hp₂ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1v (le_max_right p₁ p₂)) hD₂
    have hp0 := mul_le_mul_of_nonneg_left (one_le_pow₀ h1v (n := q)) hcL
    have hpow_nn := pow_nonneg (zero_le_one.trans h1v) q; refine ⟨?_, ?_⟩
    · have hlow := log_le_log (hf₁.pos v) (by linarith [hf₂.pos v] : f₁ v ≤ f₁ v + f₂ v)
      have hhigh : log (f₁ v + f₂ v) ≤ log (C₁ + C₂) := log_le_log (add_pos (hf₁.pos v) (hf₂.pos v))
        (by nlinarith [(hex₁ v).1, (hex₂ v).1, exp_le_one_iff.mpr (by nlinarith [norm_nonneg v] :
          -a₁ * ‖v‖ ≤ 0), exp_le_one_iff.mpr (by nlinarith [norm_nonneg v] : -a₂ * ‖v‖ ≤ 0)])
      have habs : |log (f₁ v + f₂ v)| ≤ |log (f₁ v)| + cL := abs_le.mpr
        ⟨by linarith [neg_abs_le (log (f₁ v)), hcL],
          by linarith [le_abs_self (log (C₁ + C₂)), abs_nonneg (log (f₁ v))]⟩
      dsimp [K, q] at hp₁ hp0 ⊢; nlinarith [(hl₁ v).1]
    · let P : ℝ := K * (1 + ‖v‖) ^ q; have hpos : 0 < f₁ v + f₂ v := add_pos (hf₁.pos v) (hf₂.pos v)
      have hg : ∇ (fun w ↦ log (f₁ w + f₂ w)) v = (f₁ v + f₂ v)⁻¹ •
          (f₁ v • ∇ (fun w ↦ log (f₁ w)) v + f₂ v • ∇ (fun w ↦ log (f₂ w)) v) := by
        have h := (HasDerivAt.comp_hasGradientAt (g := fun w ↦ f₁ w + f₂ w)
          (hasDerivAt_log hpos.ne')
          ((hf₁.differentiable v).fun_add (hf₂.differentiable v)).hasGradientAt).gradient
        rwa [show (fun w ↦ f₁ w + f₂ w) = f₁ + f₂ from rfl,
          TauCeti.gradient_add (hf₁.differentiable v) (hf₂.differentiable v),
          ← hf₁.gradient_smul_log_eq v, ← hf₂.gradient_smul_log_eq v] at h
      have h1 : f₁ v * ‖∇ (fun w ↦ log (f₁ w)) v‖ ≤ f₁ v * P := mul_le_mul_of_nonneg_left
        (by dsimp [P, K, q] at hp₁ ⊢; nlinarith [(hl₁ v).2, hp₁, hD₂, hpow_nn, hcL]) (hf₁.pos v).le
      have h2 : f₂ v * ‖∇ (fun w ↦ log (f₂ w)) v‖ ≤ f₂ v * P := mul_le_mul_of_nonneg_left
        (by dsimp [P, K, q] at hp₂ ⊢; nlinarith [(hl₂ v).2, hp₂, hD₁, hpow_nn, hcL]) (hf₂.pos v).le
      have htri : ‖f₁ v • ∇ (fun w ↦ log (f₁ w)) v + f₂ v • ∇ (fun w ↦ log (f₂ w)) v‖ ≤
          (f₁ v + f₂ v) * P := by
        have hn := norm_add_le (f₁ v • ∇ (fun w ↦ log (f₁ w)) v) (f₂ v • ∇ (fun w ↦ log (f₂ w)) v)
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (hf₁.pos v).le,
          Real.norm_of_nonneg (hf₂.pos v).le] at hn; linarith
      rw [hg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
      exact (mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr hpos.le)).trans_eq
        (inv_mul_cancel_left₀ hpos.ne' P)
/-- Every isotropic Maxwellian $M_{n, \mathbf{u}, \theta}$ ($n > 0$, $\theta > 0$) is admissible. -/
theorem isAdmissibleVelocityDensity_maxwellian {n θ : ℝ} (hn : 0 < n) (hθ : 0 < θ) (u : Vel d) :
    IsAdmissibleVelocityDensity d (maxwellian n u θ) := by
  let M := maxwellian n u θ; let A : ℝ := n / (2 * π * θ) ^ ((d : ℝ) / 2)
  have hA : 0 < A := by positivity
  have hgradM : ∇ M = fun v ↦ M v • ((-θ⁻¹) • (v - u)) := funext fun v ↦ by
    have hM_diff : DifferentiableAt ℝ M v := (maxwellian_contDiff u).differentiable (by simp) v
    have hlog' : ∇ (fun z ↦ log (M z)) v = (M v)⁻¹ • ∇ M v := ((hasDerivAt_log
      (maxwellian_pos hn hθ u v).ne').comp_hasGradientAt hM_diff.hasGradientAt).gradient
    have hsmul := congrArg (M v • ·) (hlog'.symm.trans (gradient_log_maxwellian hn hθ u v))
    rwa [smul_smul, mul_inv_cancel₀ (maxwellian_pos hn hθ u v).ne', one_smul] at hsmul
  refine ⟨maxwellian_contDiff u, maxwellian_pos hn hθ u, ?_, (log_maxwellian_poly_growth hn hθ u).2⟩
  let C₀ : ℝ := A * exp ((9 / 2 : ℝ) * θ + ‖u‖); let K : ℝ := (1 + θ⁻¹ + θ⁻¹ ^ 2) * C₀
  refine ⟨K, by positivity, 1, zero_lt_one, fun v ↦ ?_⟩
  let r : ℝ := ‖v - u‖; let E : ℝ := C₀ * exp (-1 * ‖v‖); have hr : 0 ≤ r := norm_nonneg (v - u)
  have hpow_le : M v * (1 + r) ^ 2 ≤ E := by
    have h1r : (1 + r) ^ 2 ≤ exp (2 * r) := by
      simpa [add_comm, ← exp_nat_mul] using pow_le_pow_left₀ (by positivity) (add_one_le_exp r) 2
    have hq : -r ^ 2 / (2 * θ) ≤ (9 / 2 : ℝ) * θ - 3 * r := by
      rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg (r - 3 * θ)]
    rw [show M v = A * exp (-r ^ 2 / (2 * θ)) from congrFun (maxwellian_def n u θ) v, mul_assoc]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1r (exp_pos _).le) hA.le).trans ?_
    dsimp [E, C₀]; rw [← exp_add, mul_assoc, ← exp_add]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith [norm_sub_norm_le v u])) hA.le
  have hM_pos : 0 < M v := maxwellian_pos hn hθ u v
  have hmE {x : ℝ} (hx : x ≤ (1 + r) ^ 2) : M v * x ≤ E :=
    (mul_le_mul_of_nonneg_left hx hM_pos.le).trans hpow_le
  have h0 : M v ≤ E := by simpa using hmE (x := 1) (by nlinarith)
  have h1 : M v * r ≤ E := hmE (by nlinarith); have h2 : M v * r ^ 2 ≤ E := hmE (by nlinarith)
  obtain ⟨hn1, hn2⟩ := norm_fderiv_smul_affine_le
    ((maxwellian_contDiff u).differentiable (by simp) v) (-θ⁻¹) u
  rw [abs_of_pos hM_pos, abs_neg, abs_of_pos (inv_pos.mpr hθ)] at hn1 hn2
  have hgn : ‖∇ M v‖ = θ⁻¹ * (M v * r) := by rw [hgradM, hn1]; dsimp [r]; ring
  have hKE : (1 + θ⁻¹ + θ⁻¹ ^ 2) * E = K * exp (-1 * ‖v‖) := by dsimp [K, E]; ring
  refine ⟨by nlinarith [inv_pos.mpr hθ, sq_nonneg θ⁻¹],
    by rw [hgn]; nlinarith [mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hθ.le), sq_nonneg θ⁻¹], ?_⟩
  rw [hgradM]; rw [hgn, show (θ⁻¹ * (M v * r)) * (θ⁻¹ * ‖v - u‖) = θ⁻¹ ^ 2 * (M v * r ^ 2) by
    dsimp [r]; ring] at hn2
  linarith [mul_le_mul_of_nonneg_right h0 (inv_nonneg.mpr hθ.le),
    mul_le_mul_of_nonneg_left h2 (sq_nonneg θ⁻¹)]
/-- Any sum of two Maxwellians with positive densities and thermal speeds is admissible. -/
theorem isAdmissibleVelocityDensity_add_maxwellian {n₁ θ₁ n₂ θ₂ : ℝ}
    (hn₁ : 0 < n₁) (hθ₁ : 0 < θ₁) (hn₂ : 0 < n₂) (hθ₂ : 0 < θ₂) (u₁ u₂ : Vel d) :
    IsAdmissibleVelocityDensity d (fun v ↦ maxwellian n₁ u₁ θ₁ v + maxwellian n₂ u₂ θ₂ v) :=
  (isAdmissibleVelocityDensity_maxwellian hn₁ hθ₁ u₁).add
    (isAdmissibleVelocityDensity_maxwellian hn₂ hθ₂ u₂)
/-- Time-dependent regularity and differentiation under the integral sign for a kinetic family
on a time set `I : Set ℝ`. -/
structure IsSmoothTimeEvolution (d N : ℕ) (I : Set ℝ) (f : Fin N → ℝ → Vel d → ℝ) : Prop where
  /-- Velocity admissibility of $f_i(t, \cdot)$ for every species $i$ and time $t \in I$. -/
  admissible : ∀ (i : Fin N), ∀ t ∈ I, IsAdmissibleVelocityDensity d (f i t)
  /-- Pointwise time differentiability of $t \mapsto f_i(t, \mathbf{v})$ within $I$. -/
  differentiable_time : ∀ (i : Fin N), ∀ t ∈ I, ∀ v : Vel d,
    DifferentiableWithinAt ℝ (fun s ↦ f i s v) I t
  /-- Differentiation under the integral sign for the species number density $n_i(t)$. -/
  hasDerivWithinAt_numberDensity : ∀ (i : Fin N), ∀ t ∈ I,
    HasDerivWithinAt (fun s ↦ numberDensity (f i s))
      (∫ v, derivWithin (fun s ↦ f i s v) I t) I t
  /-- Differentiation under the integral sign for species momentum $\rho_i(t)\mathbf{u}_i(t)$. -/
  hasDerivWithinAt_momentum : ∀ (i : Fin N), ∀ t ∈ I, ∀ m : ℝ,
    HasDerivWithinAt (fun s ↦ massDensity m (f i s) • bulkVelocity m (f i s))
      (∫ v, (m * derivWithin (fun s ↦ f i s v) I t) • v) I t
  /-- Differentiation under the integral sign for the species kinetic energy density $E_i(t)$. -/
  hasDerivWithinAt_kineticEnergyDensity : ∀ (i : Fin N), ∀ t ∈ I, ∀ m : ℝ,
    HasDerivWithinAt (fun s ↦ kineticEnergyDensity m (f i s))
      ((1 / 2 : ℝ) * ∫ v, m * ‖v‖ ^ 2 * derivWithin (fun s ↦ f i s v) I t) I t
  /-- Differentiation under the integral sign for single-species Boltzmann entropy. -/
  hasDerivWithinAt_speciesEntropy : ∀ (i : Fin N), ∀ t ∈ I,
    HasDerivWithinAt (fun s ↦ speciesEntropy (f i s))
      (∫ v, log (f i t v) * derivWithin (fun s ↦ f i s v) I t) I t
/-- Stationary families of admissible velocity densities satisfy `IsSmoothTimeEvolution`. -/
theorem isSmoothTimeEvolution_const (I : Set ℝ) {g : Fin N → Vel d → ℝ}
    (hg : ∀ i, IsAdmissibleVelocityDensity d (g i)) :
    IsSmoothTimeEvolution d N I (fun i _ ↦ g i) :=
  ⟨fun i _ _ ↦ hg i, fun i _ _ v ↦ differentiableWithinAt_const (g i v),
    fun _ t _ ↦ by simpa [derivWithin_const] using hasDerivWithinAt_const t I _,
    fun _ t _ _ ↦ by simpa [derivWithin_const] using hasDerivWithinAt_const t I _,
    fun _ t _ _ ↦ by simpa [derivWithin_const] using hasDerivWithinAt_const t I _,
    fun _ t _ ↦ by simpa [derivWithin_const] using hasDerivWithinAt_const t I _⟩
end Papers.arxiv_2404_11775
