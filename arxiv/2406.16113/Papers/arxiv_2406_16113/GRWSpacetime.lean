module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uday Chand De, Krishnendu De, "Pseudo
   generalized Ricci-recurrent spacetimes with certain applications to modified gravity",
   arXiv:2406.16113 (v1), https://arxiv.org/abs/2406.16113, DOI:
   https://doi.org/10.1016/j.cjph.2024.05.025. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_16113.Defs
import all Papers.arxiv_2406_16113.Defs

import Mathlib.Tactic
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.LinearAlgebra.BilinearForm.Dual.Basis

/-!
# Section 3: Pseudo Generalized Ricci-Recurrent GRW Spacetimes (`arXiv:2406.16113v1`)

Formalization of Section 3 of U. C. De and K. De, "Pseudo generalized Ricci-recurrent spacetimes
with certain applications to modified gravity" (`arXiv:2406.16113v1`), proved under standard Lean
axioms.

## Main declarations

- `IsGRWTorseFormingData.contMDiff_φ`: smoothness of `\varphi` from
  `\mathrm{div}\,u = (n - 1)\varphi`.
- `pgr4_grw_covDerivRicci_contraction`, `pgr4_grw_covDerivRicci_eq`, `pgr4_grw_phi_mul_ricci`,
  `pgr4_grw_dtheta_wedge_u`, `pgr4_grw_mvfderiv_theta`, `pgr4_grw_ricci_eq`: eqs. (4.3)–(4.10).
- `pgr4_grw_f1_sub_f3_sub_theta_eq_zero`, `pgr4_grw_isRicciProportional`,
  `pgr4_grw_theta_const_and_v_eq_and_D_eq_zero`: `f_1 - f_3 - \theta = 0`, `Ric = \theta g`,
  constant `\theta`, `v = -\theta u^\flat`, and `D = 0` where `w \ne 0`.
- `pgr4_grw_isPerfectFluidSpacetime`, `pgr4_grw_efe_equations`, `pgr4_grw_cor1`,
  `pgr4_grw_cor1_vacuity`, `pgr4_grw_isDarkEnergyEpoch`: Theorem 1, eqs. (4.11)–(4.13),
  Corollary 1, and dark energy collapse.
- `pgr4_grw_riemann_u_y_z_u`, `pgr4_grw_mvfderiv_phi_add_sq`, `pgr4_grw_eq426_428_refutation`,
  `pgr4_grw_electricWeylPart_eq_zero`: eqs. (4.19)–(4.28) with exact `\varphi^2` term,
  refutation of eqs. (4.26)–(4.28), and Theorem 3 (`E_u = 0`).
- `pgr4_grw_mvfderiv_phi_eq_zero_of_ortho`, `pgr4_grw_indefiniteWeylTensor_ortho_eq_zero`,
  `pgr4_grw_indefiniteWeylTensor_eq_zero`, `pgr4_grw_every_vector_isRiemannCompatible`: Theorem 4
  (`W = 0`) and Theorem 2 (`IsRiemannCompatible`).
- `grwWarpedMetric_isGRWTorseFormingData`: GRW warped-product bridge.
-/

public section

namespace Papers.arxiv_2406_16113

open Bundle CovariantDerivative FiberBundle Module TauCeti TauCeti.Manifold TopologicalSpace
open VectorField TauCeti.Manifold.ContMDiffNondegenerateMetric
open scoped ContDiff Manifold Topology

noncomputable section

/-! ### 1. Torse-Forming Regularity and Curvature Identities -/

section TorseFormingCurvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

omit [T2Space M] in
private lemma divVec_eq_of_torseForming
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    {u : Π x : M, TangentSpace I x} {φ : M → ℝ} (hu : ∀ x : M, g x (u x) (u x) = -1)
    (hcov_u : ∀ (x : M) (k : TangentSpace I x), cov u x k = φ x • (k + g x (u x) k • u x))
    (x : M) : divVec cov u x = φ x * ((Module.finrank ℝ E : ℝ) - 1) := by
  have hlin : (cov u x).toLinearMap =
      φ x • (LinearMap.id + (g x (u x)).toLinearMap.smulRight (u x)) := by
    ext k; simp [hcov_u x k, smul_add, smul_smul]
  rw [divVec_def, hlin, map_smul, map_add, LinearMap.trace_id, LinearMap.trace_smulRight]
  change φ x * ((Module.finrank ℝ (TangentSpace I x) : ℝ) + g x (u x) (u x)) = _
  rw [hu x, show Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E from rfl]; ring

private lemma contMDiff_of_torseForming
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞] {u : Π x : M, TangentSpace I x} {φ : M → ℝ}
    (hu_sm : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, u x⟩ : TangentBundle I M)))
    (hu : ∀ x : M, g x (u x) (u x) = -1)
    (hcov_u : ∀ (x : M) (k : TangentSpace I x), cov u x k = φ x • (k + g x (u x) k • u x))
    (hdim : 2 ≤ Module.finrank ℝ E) : ContMDiff I 𝓘(ℝ) ∞ φ := by
  have hdiv_sm : ContMDiff I 𝓘(ℝ) ∞ (divVec cov u) := by
    intro x
    let e := trivializationAt E (TangentSpace I : M → Type _) x
    let b := Module.finBasis ℝ E
    have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
    obtain ⟨F, hF, hFeq⟩ := e.exists_contMDiff_eventuallyEq_localFrame (I := I) b hx
    have hcovF (i) : CMDiff ∞ (T% (fun y ↦ cov u y (F i y))) :=
      cov.contMDiff_apply (hF i) (by simpa using hu_sm)
    have hterm (i) : ContMDiffAt I 𝓘(ℝ) ∞
        (fun y ↦ e.localFrameCoeff I b i y (cov u y (F i y))) x :=
      contMDiffAt_localFrameCoeff b hx (hcovF i x) i
    have hev : divVec cov u =ᶠ[𝓝 x]
        fun y ↦ ∑ i, e.localFrameCoeff I b i y (cov u y (F i y)) := by
      filter_upwards [e.open_baseSet.mem_nhds hx, Filter.eventually_all.2 hFeq] with y hy hFy
      rw [divVec_def, TauCeti.Manifold.trace_eq_sum_localFrameCoeff I b hy]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [← hFy i]; rfl
    exact (ContMDiffAt.sum fun i _ ↦ hterm i).congr_of_eventuallyEq hev
  have hd_ne : (Module.finrank ℝ E : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hdim
    linarith
  have hφ_eq : φ = fun x ↦ divVec cov u x / ((Module.finrank ℝ E : ℝ) - 1) :=
    funext fun x ↦ by
      rw [divVec_eq_of_torseForming g cov hu hcov_u x, mul_div_cancel_right₀ _ hd_ne]
  rw [hφ_eq]; exact hdiv_sm.div_const _

/-- Automatic `C^∞` smoothness of the torse-forming factor `\varphi` in dimension `\ge 2`,
obtained from `\mathrm{div}\,u = (n - 1)\varphi`. -/
theorem IsGRWTorseFormingData.contMDiff_φ
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [ContMDiffCovariantDerivative cov ∞] {u : Π x : M, TangentSpace I x} {φ θ : M → ℝ}
    (hG : IsGRWTorseFormingData g cov u φ θ) (hdim : 2 ≤ Module.finrank ℝ E) :
    ContMDiff I 𝓘(ℝ) ∞ φ :=
  contMDiff_of_torseForming g cov hG.u_smooth hG.u_unit_timelike hG.cov_apply hdim

private lemma curvatureTensor_torseForming
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [ContMDiffCovariantDerivative cov ∞] (hcov : g.IsMetricCompatible cov) (ht : cov.torsion = 0)
    {u : Π x : M, TangentSpace I x} {φ : M → ℝ}
    (hu_sm : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, u x⟩ : TangentBundle I M)))
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (hcov_u : ∀ (x : M) (k : TangentSpace I x), cov u x k = φ x • (k + g x (u x) k • u x))
    (x : M) (a b : TangentSpace I x) :
    cov.curvatureTensor x a b (u x) =
      (mvfderiv I φ x a - φ x ^ 2 * g x (u x) a) • b -
        (mvfderiv I φ x b - φ x ^ 2 * g x (u x) b) • a +
        (mvfderiv I φ x a * g x (u x) b - mvfderiv I φ x b * g x (u x) a) • u x := by
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨A, hA, rfl⟩ := exists_contMDiff_section_eq I E ∞ a
  obtain ⟨B, hB, rfl⟩ := exists_contMDiff_section_eq I E ∞ b
  have hA_d := (hA x).mdifferentiableAt (by simp)
  have hB_d := (hB x).mdifferentiableAt (by simp)
  have hu_d := (hu_sm x).mdifferentiableAt (by simp)
  have hφ_d := (hφ x).mdifferentiableAt (by simp)
  have hterm (Z : Π y : M, TangentSpace I y) (hZ : CMDiff ∞ (T% Z)) (c : TangentSpace I x) :
      cov (fun y ↦ cov u y (Z y)) x c =
        mvfderiv I φ x c • Z x + φ x • cov Z x c +
          (mvfderiv I φ x c * g x (u x) (Z x) +
            φ x ^ 2 * (g x c (Z x) + g x (u x) c * g x (u x) (Z x)) +
            φ x * g x (u x) (cov Z x c)) • u x +
          (φ x ^ 2 * g x (u x) (Z x)) • c +
          (φ x ^ 2 * g x (u x) c * g x (u x) (Z x)) • u x := by
    let ψ : M → ℝ := fun y ↦ φ y * g y (u y) (Z y)
    have hZ_d := (hZ x).mdifferentiableAt (by simp)
    have hg_d := g.mdifferentiableAt_apply hu_d hZ_d
    have hψ_d : MDiffAt ψ x := hφ_d.mul hg_d
    have hfun : (fun y ↦ cov u y (Z y)) = φ • Z + ψ • u := by
      funext y; simp only [Pi.add_apply, ψ, hcov_u y (Z y), smul_add, smul_smul]; rfl
    have hφZ_d : MDiffAt (T% (φ • Z)) x := ((hφ.smul_section hZ) x).mdifferentiableAt (by simp)
    have hψu_d : MDiffAt (T% (ψ • u)) x :=
      (((hφ.mul (contMDiff_metric_apply g hu_sm hZ)).smul_section hu_sm) x).mdifferentiableAt
        (by simp)
    rw [hfun, cov.isCovariantDerivativeOnUniv.add hφZ_d hψu_d, add_apply,
      cov.isCovariantDerivativeOnUniv.leibniz hZ_d hφ_d trivial,
      cov.isCovariantDerivativeOnUniv.leibniz hu_d hψ_d trivial]
    have hdψ : mvfderiv I ψ x c =
        mvfderiv I φ x c * g x (u x) (Z x) +
          φ x * (g x (cov u x c) (Z x) + g x (u x) (cov Z x c)) := by
      have hm := congrArg (fun L ↦ L c) (mvfderiv_fun_mul hφ_d hg_d)
      simp only [add_apply, Pi.smul_apply, FunLike.coe_smul, smul_eq_mul,
        hcov.mvfderiv_eq hu_d hZ_d c] at hm
      rw [hm]; ring
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, hdψ,
      hcov_u x c, map_smul, map_add, smul_eq_mul, ψ]
    simp only [smul_add, smul_smul, add_smul]
    module
  rw [cov.curvatureTensor_apply x hA hB hu_sm, CovariantDerivative.curvatureOperator_apply,
    hterm B hB (A x), hterm A hA (B x), hcov_u x (mlieBracket I A B x),
    (cov.torsion_eq_zero_iff.mp ht) hA_d hB_d |>.symm]
  simp only [smul_add, smul_smul, map_sub, smul_sub, sub_smul]
  rw [g.apply_comm x (B x) (A x)]; module

private lemma ricciTensor_torseForming_self
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [ContMDiffCovariantDerivative cov ∞] (hcov : g.IsMetricCompatible cov) (ht : cov.torsion = 0)
    (hdim : Module.finrank ℝ E = 4) {u : Π x : M, TangentSpace I x} {φ : M → ℝ}
    (hu_sm : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, u x⟩ : TangentBundle I M)))
    (hu : ∀ x : M, g x (u x) (u x) = -1) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (hcov_u : ∀ (x : M) (k : TangentSpace I x), cov u x k = φ x • (k + g x (u x) k • u x))
    (x : M) : cov.ricciTensor x (u x) (u x) = -3 * (mvfderiv I φ x (u x) + φ x ^ 2) := by
  obtain ⟨b, ε, hb0, -, hε, hb, hb_ortho⟩ := g.exists_pseudoOrthonormalBasis_with_unit_timelike x
    (n := 3) (show Module.finrank ℝ (TangentSpace I x) = 3 + 1 from hdim) (u x) (hu x)
  have h0 : (0 : TangentSpace I x →L[ℝ] ℝ) (u x) = 0 := by rfl
  rw [g.ricciTensor_eq_sum_pseudoOrthonormal cov x b ε hε hb (u x) (u x), Fin.sum_univ_succ, hb0,
    cov.curvatureTensor_self, LinearMap.zero_apply, map_zero, h0, mul_zero, zero_add]
  have hterm (j : Fin 3) :
      ε j.succ * g x (cov.curvatureTensor x (b j.succ) (u x) (u x)) (b j.succ) =
        -(mvfderiv I φ x (u x) + φ x ^ 2) := by
    rw [cov.curvatureTensor_antisymm x (b j.succ) (u x), LinearMap.neg_apply,
      curvatureTensor_torseForming hcov ht hu_sm hφ hcov_u x (u x) (b j.succ),
      hu x, g.apply_comm x (u x) (b j.succ), hb_ortho j]
    simp only [map_neg, map_add, map_sub, map_smul, neg_apply, add_apply, sub_apply, smul_apply,
      smul_eq_mul, hb j.succ j.succ, ↓reduceIte]
    rw [g.apply_comm x (u x) (b j.succ), hb_ortho j]
    linear_combination -(mvfderiv I φ x (u x) + φ x ^ 2) * hε j.succ
  simp only [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring

private lemma ricciTensor_torseForming_ortho
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [ContMDiffCovariantDerivative cov ∞] (hcov : g.IsMetricCompatible cov) (ht : cov.torsion = 0)
    (hdim : Module.finrank ℝ E = 4) {u : Π x : M, TangentSpace I x} {φ : M → ℝ}
    (hu_sm : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, u x⟩ : TangentBundle I M)))
    (hu : ∀ x : M, g x (u x) (u x) = -1) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (hcov_u : ∀ (x : M) (k : TangentSpace I x), cov u x k = φ x • (k + g x (u x) k • u x))
    (x : M) {a : TangentSpace I x} (ha : g x a (u x) = 0) :
    cov.ricciTensor x a (u x) = -2 * mvfderiv I φ x a := by
  obtain ⟨b, ε, hb0, -, hε, hb, hb_ortho⟩ := g.exists_pseudoOrthonormalBasis_with_unit_timelike x
    (n := 3) (show Module.finrank ℝ (TangentSpace I x) = 3 + 1 from hdim) (u x) (hu x)
  have hdual : (g x).toBilinForm.dualBasis (g.nondegenerate x) b = fun i ↦ ε i • b i := by
    refine (LinearMap.BilinForm.dualBasis_eq_iff (g.nondegenerate x) b _).2 fun i j ↦ ?_
    simp only [ContinuousLinearMap.toBilinForm_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      hb i j]
    by_cases hij : i = j
    · subst hij; simp [← sq, hε i]
    · simp [hij, Ne.symm hij]
  have ha_exp : a = ∑ j : Fin 3, (ε j.succ * g x (b j.succ) a) • b j.succ := by
    have hs := LinearMap.BilinForm.sum_apply_dualBasis_smul (g.nondegenerate x) b a
    rw [hdual, Fin.sum_univ_succ] at hs
    simp only [hb0, map_smul, LinearMap.smul_apply, smul_eq_mul,
      ContinuousLinearMap.toBilinForm_apply] at hs
    rw [g.apply_comm x (u x) a, ha] at hs
    simp only [mul_zero, zero_smul, zero_add] at hs
    exact hs.symm
  have hdφ_exp : mvfderiv I φ x a =
      ∑ j : Fin 3, ε j.succ * g x a (b j.succ) * mvfderiv I φ x (b j.succ) := by
    conv_lhs => rw [ha_exp]
    simp only [map_sum, map_smul, smul_eq_mul, g.apply_comm x a]
  rw [g.ricciTensor_eq_sum_pseudoOrthonormal cov x b ε hε hb a (u x), Fin.sum_univ_succ, hb0]
  have h0 : ε 0 * g x (cov.curvatureTensor x (u x) a (u x)) (u x) = 0 := by
    rw [curvatureTensor_torseForming hcov ht hu_sm hφ hcov_u x (u x) a]
    simp only [map_add, map_sub, map_smul, add_apply, sub_apply, smul_apply, smul_eq_mul, hu x]
    rw [g.apply_comm x (u x) a, ha]; ring
  have hterm (j : Fin 3) :
      ε j.succ * g x (cov.curvatureTensor x (b j.succ) a (u x)) (b j.succ) =
        ε j.succ * g x a (b j.succ) * mvfderiv I φ x (b j.succ) - mvfderiv I φ x a := by
    rw [curvatureTensor_torseForming hcov ht hu_sm hφ hcov_u x (b j.succ) a,
      g.apply_comm x (u x) (b j.succ), hb_ortho j, g.apply_comm x (u x) a, ha]
    simp only [map_add, map_sub, map_smul, add_apply, sub_apply, smul_apply, smul_eq_mul,
      mul_zero, sub_zero, hb j.succ j.succ, ↓reduceIte]
    linear_combination -(mvfderiv I φ x a) * hε j.succ
  rw [h0, zero_add]
  simp_rw [hterm, Finset.sum_sub_distrib, ← hdφ_exp, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul]
  ring

end TorseFormingCurvature

/-! ### 2. `P(GR_4)` GRW Identities (Eqs. 4.3–4.10) and Contraction Collapse -/

section Section3And4

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
  {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
  [ContMDiffCovariantDerivative cov ∞]
  {u : Π x : M, TangentSpace I x} {v w : (x : M) → TangentSpace I x →L[ℝ] ℝ}
  {D : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)} {φ θ : M → ℝ}

/-- **Eq. (4.3)**: Contracting `\nabla_k \mathrm{Ric}_{ij}` with `u^i` kills `w_k D_{ij} u^i`. -/
theorem pgr4_grw_covDerivRicci_contraction
    (hP : IsPseudoGenRicciRecurrent g cov u v w D) (x : M) (j k : TangentSpace I x) :
    cov.derivRicciTensor x (u x) j k =
      g x (u x) k * cov.ricciTensor x (u x) j + v x k * g x (u x) j := by
  have hD : D x (u x) j = 0 := by rw [(hP.D_symm x).eq]; exact hP.D_ortho x j
  rw [hP.ricci_recurrence x (u x) j k, hD, mul_zero, add_zero]

/-- **Eq. (4.4)**: Expanding `(\nabla_k \mathrm{Ric})(u, j)` via the Leibniz rule and eqs.
(4.1)–(4.2). -/
theorem pgr4_grw_covDerivRicci_eq
    (hG : IsGRWTorseFormingData g cov u φ θ) (hcov : g.IsMetricCompatible cov)
    (ht : cov.torsion = 0) (x : M) (j k : TangentSpace I x) :
    cov.derivRicciTensor x (u x) j k =
      mvfderiv I θ x k * g x (u x) j + θ x * φ x * g x j k - φ x * cov.ricciTensor x j k := by
  obtain ⟨J, hJ, rfl⟩ := exists_contMDiff_section_eq I E ∞ j
  have hu_d := (hG.u_smooth x).mdifferentiableAt (by simp)
  have hJ_d := (hJ x).mdifferentiableAt (by simp)
  have hθ_d := (hG.contMDiff_θ x).mdifferentiableAt (by simp)
  have hric_fun : (fun y ↦ cov.ricciTensor y (u y) (J y)) =
      fun y ↦ θ y * g y (u y) (J y) := funext fun y ↦ by
    rw [hcov.ricciTensor_comm ht y (u y) (J y), hG.ricci_eigen y (J y)]
  rw [cov.derivRicciTensor_apply hu_d hJ_d k, hric_fun]
  have hmul := congrArg (fun L ↦ L k)
    (mvfderiv_fun_mul hθ_d (g.mdifferentiableAt_apply hu_d hJ_d))
  simp only [add_apply, Pi.smul_apply, FunLike.coe_smul, smul_eq_mul,
    hcov.mvfderiv_eq hu_d hJ_d k] at hmul
  have hric_uJ : cov.ricciTensor x (u x) (cov J x k) = θ x * g x (u x) (cov J x k) := by
    rw [hcov.ricciTensor_comm ht x (u x), hG.ricci_eigen x]
  have hric_cov_u : cov.ricciTensor x (cov u x k) (J x) =
      φ x * cov.ricciTensor x (J x) k + φ x * g x (u x) k * (θ x * g x (u x) (J x)) := by
    simp only [hG.cov_apply x k, map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply,
      smul_eq_mul, hcov.ricciTensor_comm ht x k (J x), hcov.ricciTensor_comm ht x (u x) (J x),
      hG.ricci_eigen x (J x)]
    ring
  rw [hmul, hric_uJ, hric_cov_u, hG.torse_forming x k (J x), g.apply_comm x k (J x)]
  ring

/-- **Eq. (4.5)**: Symmetric identity relating `\varphi \mathrm{Ric}_{jk}` to `g`, `u`, `d\theta`,
and `v`. -/
theorem pgr4_grw_phi_mul_ricci
    (hP : IsPseudoGenRicciRecurrent g cov u v w D) (hG : IsGRWTorseFormingData g cov u φ θ)
    (hcov : g.IsMetricCompatible cov) (ht : cov.torsion = 0)
    (x : M) (j k : TangentSpace I x) :
    φ x * cov.ricciTensor x j k =
      θ x * φ x * g x j k + mvfderiv I θ x k * g x (u x) j -
        θ x * g x (u x) k * g x (u x) j - v x k * g x (u x) j := by
  have h43 := pgr4_grw_covDerivRicci_contraction hP x j k
  have hric_uj : cov.ricciTensor x (u x) j = θ x * g x (u x) j := by
    rw [hcov.ricciTensor_comm ht x (u x) j, hG.ricci_eigen x j]
  rw [pgr4_grw_covDerivRicci_eq hG hcov ht x j k, hric_uj] at h43
  linarith

/-- **Eqs. (4.6)–(4.7)**: Antisymmetrizing eq. (4.5) in `(j, k)` yields
`d\theta \wedge u = v \wedge u`. -/
theorem pgr4_grw_dtheta_wedge_u
    (hP : IsPseudoGenRicciRecurrent g cov u v w D) (hG : IsGRWTorseFormingData g cov u φ θ)
    (hcov : g.IsMetricCompatible cov) (ht : cov.torsion = 0)
    (x : M) (j k : TangentSpace I x) :
    mvfderiv I θ x k * g x (u x) j =
      mvfderiv I θ x j * g x (u x) k + v x k * g x (u x) j - v x j * g x (u x) k := by
  have hjk := pgr4_grw_phi_mul_ricci hP hG hcov ht x j k
  have hkj := pgr4_grw_phi_mul_ricci hP hG hcov ht x k j
  rw [hcov.ricciTensor_comm ht x k j, g.apply_comm x k j] at hkj; linarith

/-- **Eqs. (4.8)–(4.9)**: Contracting eq. (4.7) with `u^j` gives
`\theta_k = (f_1 - f_3) u_k + v_k` where `f_1 = v(u)` and `f_3 = d\theta(u)`. -/
theorem pgr4_grw_mvfderiv_theta
    (hP : IsPseudoGenRicciRecurrent g cov u v w D) (hG : IsGRWTorseFormingData g cov u φ θ)
    (hcov : g.IsMetricCompatible cov) (ht : cov.torsion = 0)
    (x : M) (k : TangentSpace I x) :
    mvfderiv I θ x k = (v x (u x) - mvfderiv I θ x (u x)) * g x (u x) k + v x k := by
  have h := pgr4_grw_dtheta_wedge_u hP hG hcov ht x (u x) k
  rw [hG.u_unit_timelike x] at h; linarith

/-- **Eq. (4.10)**: Substituting eq. (4.9) into eq. (4.5) yields the perfect-fluid Ricci form. -/
theorem pgr4_grw_ricci_eq
    (hP : IsPseudoGenRicciRecurrent g cov u v w D) (hG : IsGRWTorseFormingData g cov u φ θ)
    (hcov : g.IsMetricCompatible cov) (ht : cov.torsion = 0)
    (x : M) (j k : TangentSpace I x) :
    cov.ricciTensor x j k =
      θ x * g x j k +
        ((v x (u x) - mvfderiv I θ x (u x) - θ x) / φ x) * (g x (u x) j * g x (u x) k) := by
  have h45 := pgr4_grw_phi_mul_ricci hP hG hcov ht x j k
  have hφ : φ x ≠ 0 := hG.φ_ne_zero x
  rw [pgr4_grw_mvfderiv_theta hP hG hcov ht x k] at h45
  refine mul_left_cancel₀ hφ ?_
  field_simp [hφ]; linear_combination h45

/-- Contracting eq. (4.5) with `u^j` directly yields `d\theta_k - v_k = \theta u_k`. -/
theorem pgr4_grw_mvfderiv_theta_sub_v
    (hP : IsPseudoGenRicciRecurrent g cov u v w D) (hG : IsGRWTorseFormingData g cov u φ θ)
    (hcov : g.IsMetricCompatible cov) (ht : cov.torsion = 0)
    (x : M) (k : TangentSpace I x) :
    mvfderiv I θ x k - v x k = θ x * g x (u x) k := by
  have h45 := pgr4_grw_phi_mul_ricci hP hG hcov ht x (u x) k
  have hric : cov.ricciTensor x (u x) k = θ x * g x (u x) k := by
    rw [hcov.ricciTensor_comm ht x (u x) k, hG.ricci_eigen x k]
  rw [hric, hG.u_unit_timelike x] at h45; linarith

/-- Contracting further with `u^k` gives the exact unconditional identity
`f_1 - f_3 - \theta = 0`. -/
theorem pgr4_grw_f1_sub_f3_sub_theta_eq_zero
    (hP : IsPseudoGenRicciRecurrent g cov u v w D) (hG : IsGRWTorseFormingData g cov u φ θ)
    (hcov : g.IsMetricCompatible cov) (ht : cov.torsion = 0) (x : M) :
    v x (u x) - mvfderiv I θ x (u x) - θ x = 0 := by
  have h := pgr4_grw_mvfderiv_theta_sub_v hP hG hcov ht x (u x)
  rw [hG.u_unit_timelike x] at h; linarith

/-- Unconditional Ricci proportionality `Ric = \theta g` for every `P(GR_n)` GRW spacetime. -/
theorem pgr4_grw_isRicciProportional
    (hP : IsPseudoGenRicciRecurrent g cov u v w D) (hG : IsGRWTorseFormingData g cov u φ θ)
    (hcov : g.IsMetricCompatible cov) (ht : cov.torsion = 0) :
    g.IsRicciProportional cov θ := by
  rw [g.isRicciProportional_iff]; intro x; rw [g.isPseudoEinsteinAt_iff]; intro j k
  rw [pgr4_grw_ricci_eq hP hG hcov ht x j k,
    pgr4_grw_f1_sub_f3_sub_theta_eq_zero hP hG hcov ht x, zero_div, zero_mul, add_zero]

/-- On a connected 4D `P(GR_4)` GRW spacetime, indefinite Schur's lemma forces `\theta` to be
globally constant (`IsPseudoEinstein`), `v_x = -\theta_x u^\flat`, and `D_x = 0` where
`w_x \ne 0`. -/
theorem pgr4_grw_theta_const_and_v_eq_and_D_eq_zero
    [ConnectedSpace M] (hdim : Module.finrank ℝ E = 4)
    (hP : IsPseudoGenRicciRecurrent g cov u v w D) (hG : IsGRWTorseFormingData g cov u φ θ)
    (hcov : g.IsMetricCompatible cov) (ht : cov.torsion = 0) :
    g.IsPseudoEinstein cov ∧ (∀ x y : M, θ x = θ y) ∧
      (∀ x : M, v x = (-θ x) • g x (u x)) ∧ (∀ x : M, w x ≠ 0 → D x = 0) := by
  have hRic := pgr4_grw_isRicciProportional hP hG hcov ht
  have hv : ∀ x : M, v x = (-θ x) • g x (u x) := fun x ↦ by
    ext k
    have hd := hcov.mvfderiv_einsteinFactor_eq_zero ht (by omega) hRic x k
    have hsub := pgr4_grw_mvfderiv_theta_sub_v hP hG hcov ht x k
    rw [hd, zero_sub] at hsub; simp only [smul_apply, smul_eq_mul]; linarith
  refine ⟨hcov.isConstant_of_isRicciProportional ht (by omega) hRic,
    fun x y ↦ hcov.schur_lemma ht (by omega) hRic x y, hv, fun x hwx ↦ ?_⟩
  obtain ⟨i, hi⟩ : ∃ i : TangentSpace I x, w x i ≠ 0 := by
    by_contra hnone; push Not at hnone; exact hwx (ContinuousLinearMap.ext hnone)
  ext l k
  have hrec := hP.ricci_recurrence x l k i
  have hnab := congrArg (fun T ↦ T l k i)
    (hcov.derivRicciTensor_eq_zero_of_isRicciProportional ht (by omega) hRic x)
  have hv_eq := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L i) (hv x)
  simp only [smul_apply, smul_eq_mul] at hv_eq
  rw [hnab, (g.isPseudoEinsteinAt_iff cov (θ x) x).mp
    ((g.isRicciProportional_iff cov θ).mp hRic x) l k, hv_eq] at hrec
  simp only [zero_apply] at hrec
  change D x l k = 0
  exact (mul_eq_zero.mp (by linear_combination -hrec : w x i * D x l k = 0)).resolve_left hi

/-! ### 3. Theorem 1 and Corollary 1 (Perfect Fluid and Einstein Field Equations) -/

/-- **Theorem 1**: Every `P(GR_4)` GRW spacetime represents a perfect fluid spacetime with
`\alpha = \theta` and `\beta = (f_1 - f_3 - \theta) / \varphi`. -/
theorem pgr4_grw_isPerfectFluidSpacetime
    (hP : IsPseudoGenRicciRecurrent g cov u v w D) (hG : IsGRWTorseFormingData g cov u φ θ)
    (hcov : g.IsMetricCompatible cov) (ht : cov.torsion = 0) :
    IsPerfectFluidSpacetime g cov u θ
      (fun x ↦ (v x (u x) - mvfderiv I θ x (u x) - θ x) / φ x) where
  u_smooth := hG.u_smooth
  u_unit_timelike := hG.u_unit_timelike
  nonvanishing := by obtain ⟨x₀, _⟩ := hP.v_ne_zero; exact ⟨x₀, Or.inl (hG.θ_ne_zero x₀)⟩
  ricci_eq := (isPerfectFluidRicci_iff _ _ _ _ _).mpr (pgr4_grw_ricci_eq hP hG hcov ht)

private lemma eq_of_isPerfectFluidRicci_eq
    (hdim : Module.finrank ℝ E = 4) {u : Π x : M, TangentSpace I x}
    (hu : ∀ x : M, g x (u x) (u x) = -1) {α₁ β₁ α₂ β₂ : M → ℝ}
    (h1 : IsPerfectFluidRicci g cov u α₁ β₁) (h2 : IsPerfectFluidRicci g cov u α₂ β₂)
    (x : M) : α₁ x = α₂ x ∧ β₁ x = β₂ x := by
  obtain ⟨b, ε, -, -, hε, hb, hb_ortho⟩ := g.exists_pseudoOrthonormalBasis_with_unit_timelike x
    (n := 3) (show Module.finrank ℝ (TangentSpace I x) = 3 + 1 from hdim) (u x) (hu x)
  have he1_ortho : g x (u x) (b 1) = 0 := by rw [g.apply_comm]; exact hb_ortho 0
  have he1_ne : ε 1 ≠ 0 := fun h0 ↦ by have hsq := hε 1; rw [h0] at hsq; norm_num at hsq
  have hsp := ((isPerfectFluidRicci_iff _ _ _ _ _).mp h1 x (b 1) (b 1)).symm.trans
    ((isPerfectFluidRicci_iff _ _ _ _ _).mp h2 x (b 1) (b 1))
  rw [hb 1 1, he1_ortho, mul_zero, mul_zero, add_zero, mul_zero, add_zero] at hsp
  have hα : α₁ x = α₂ x := mul_right_cancel₀ he1_ne hsp
  have huu := ((isPerfectFluidRicci_iff _ _ _ _ _).mp h1 x (u x) (u x)).symm.trans
    ((isPerfectFluidRicci_iff _ _ _ _ _).mp h2 x (u x) (u x))
  rw [hu x, hα] at huu; exact ⟨hα, by linarith⟩

/-- **Eqs. (4.11)–(4.12)**: Under Einstein's field equations for a perfect fluid in 4D,
`\kappa (\sigma - p)/2 = \theta` and `\kappa (\sigma + p) = (f_1 - f_3 - \theta)/\varphi`. -/
theorem pgr4_grw_efe_equations
    (hdim : Module.finrank ℝ E = 4) (hP : IsPseudoGenRicciRecurrent g cov u v w D)
    (hG : IsGRWTorseFormingData g cov u φ θ) (hcov : g.IsMetricCompatible cov)
    (ht : cov.torsion = 0) {σ p : M → ℝ} {κ : ℝ}
    (hEFE : SatisfiesEinsteinFieldEqs g cov (perfectFluidEMT g u σ p) κ) (x : M) :
    κ * ((σ x - p x) / 2) = θ x ∧
      κ * (σ x + p x) = (v x (u x) - mvfderiv I θ x (u x) - θ x) / φ x :=
  eq_of_isPerfectFluidRicci_eq hdim hG.u_unit_timelike
    ((perfectFluid_efe_iff g cov hdim hG.u_unit_timelike σ p κ).mp hEFE)
    ((isPerfectFluidRicci_iff _ _ _ _ _).mpr (pgr4_grw_ricci_eq hP hG hcov ht)) x

/-- **Corollary 1**: All four equation-of-state items derived from eqs. (4.11)–(4.12). -/
theorem pgr4_grw_cor1
    (hdim : Module.finrank ℝ E = 4) (hP : IsPseudoGenRicciRecurrent g cov u v w D)
    (hG : IsGRWTorseFormingData g cov u φ θ) (hcov : g.IsMetricCompatible cov)
    (ht : cov.torsion = 0) {σ p : M → ℝ} {κ : ℝ}
    (hEFE : SatisfiesEinsteinFieldEqs g cov (perfectFluidEMT g u σ p) κ) (x : M) :
    let f1 : M → ℝ := fun y ↦ v y (u y)
    let f3 : M → ℝ := fun y ↦ mvfderiv I θ y (u y)
    p x / σ x =
        (f1 x - f3 x - θ x - 2 * θ x * φ x) / (f1 x - f3 x - θ x + 2 * θ x * φ x) ∧
      (f1 x = f3 x + θ x * (1 + 2 * φ x) → p x = 0) ∧
      (f1 x = f3 x + θ x * (1 + 4 * φ x) → σ x = 3 * p x) ∧
      (f1 x = f3 x + θ x → σ x + p x = 0) := by
  obtain ⟨h11, h12⟩ := pgr4_grw_efe_equations hdim hP hG hcov ht hEFE x
  have hcol := pgr4_grw_f1_sub_f3_sub_theta_eq_zero hP hG hcov ht x
  have hφ := hG.φ_ne_zero x; have hθ := hG.θ_ne_zero x
  have hκ : κ ≠ 0 := fun h0 ↦ hθ (by simpa [h0] using h11.symm)
  have hsum : σ x + p x = 0 := by
    rw [hcol, zero_div] at h12; exact (mul_eq_zero.mp h12).resolve_left hκ
  have hp_eq : p x = -σ x := by linarith
  have hκσ : κ * σ x = θ x := by rw [hp_eq] at h11; linarith
  have hσ_ne : σ x ≠ 0 := fun h0 ↦ hθ (by simpa [h0] using hκσ.symm)
  refine ⟨?_, fun hc ↦ ?_, fun hc ↦ ?_, fun _ ↦ hsum⟩
  · rw [hp_eq, neg_div, div_self hσ_ne,
      show v x (u x) - mvfderiv I θ x (u x) - θ x = 0 from hcol]
    have hden : 0 + 2 * θ x * φ x ≠ 0 := by
      rw [zero_add]; exact mul_ne_zero (mul_ne_zero two_ne_zero hθ) hφ
    field_simp [hden]; ring
  · exact absurd (by linarith : 2 * θ x * φ x = 0) (mul_ne_zero (mul_ne_zero two_ne_zero hθ) hφ)
  · exact absurd (by linarith : 4 * θ x * φ x = 0)
      (mul_ne_zero (mul_ne_zero (show (4 : ℝ) ≠ 0 by norm_num) hθ) hφ)

/-- Vacuity note for Corollary 1 items (2) and (3): because `f_1 - f_3 - \theta = 0` holds
unconditionally while `\theta \ne 0` and `\varphi \ne 0`, neither condition can occur. -/
theorem pgr4_grw_cor1_vacuity
    (hP : IsPseudoGenRicciRecurrent g cov u v w D) (hG : IsGRWTorseFormingData g cov u φ θ)
    (hcov : g.IsMetricCompatible cov) (ht : cov.torsion = 0) (x : M) :
    v x (u x) ≠ mvfderiv I θ x (u x) + θ x * (1 + 2 * φ x) ∧
      v x (u x) ≠ mvfderiv I θ x (u x) + θ x * (1 + 4 * φ x) := by
  have hcol := pgr4_grw_f1_sub_f3_sub_theta_eq_zero hP hG hcov ht x
  refine ⟨fun h ↦ mul_ne_zero (mul_ne_zero two_ne_zero (hG.θ_ne_zero x)) (hG.φ_ne_zero x)
      (by linarith),
    fun h ↦ mul_ne_zero (mul_ne_zero (show (4 : ℝ) ≠ 0 by norm_num) (hG.θ_ne_zero x))
      (hG.φ_ne_zero x) (by linarith)⟩

/-- Unconditional dark energy epoch collapse: every `P(GR_4)` GRW spacetime satisfying Einstein's
field equations for a perfect fluid satisfies `\sigma + p = 0` everywhere. -/
theorem pgr4_grw_isDarkEnergyEpoch
    (hdim : Module.finrank ℝ E = 4) (hP : IsPseudoGenRicciRecurrent g cov u v w D)
    (hG : IsGRWTorseFormingData g cov u φ θ) (hcov : g.IsMetricCompatible cov)
    (ht : cov.torsion = 0) {σ p : M → ℝ} {κ : ℝ}
    (hEFE : SatisfiesEinsteinFieldEqs g cov (perfectFluidEMT g u σ p) κ) :
    IsDarkEnergyEpoch σ p := fun x ↦
  (pgr4_grw_cor1 hdim hP hG hcov ht hEFE x).2.2.2
    (by linarith [pgr4_grw_f1_sub_f3_sub_theta_eq_zero hP hG hcov ht x])

/-! ### 4. Theorems 3, 4, and 2 (Weyl Vanishing and Riemann Compatibility) -/

/-- **Eqs. (4.21)–(4.24) (with exact `\varphi^2` correction)**:
`R(u, y, z, u) = -(u(\varphi) + \varphi^2)(g(y, z) + g(u, y) g(u, z))`. -/
theorem pgr4_grw_riemann_u_y_z_u
    (hdim : Module.finrank ℝ E = 4) (hG : IsGRWTorseFormingData g cov u φ θ)
    (hcov : g.IsMetricCompatible cov) (ht : cov.torsion = 0)
    (x : M) (y z : TangentSpace I x) :
    g.indefiniteRiemannTensor cov x (u x) y z (u x) =
      -(mvfderiv I φ x (u x) + φ x ^ 2) * (g x y z + g x (u x) y * g x (u x) z) := by
  have hφ : ContMDiff I 𝓘(ℝ) ∞ φ := hG.contMDiff_φ (by omega)
  rw [indefiniteRiemannTensor_apply, hcov.apply_curvatureTensor_eq_neg x (u x) y z (u x),
    g.apply_comm x z,
    curvatureTensor_torseForming hcov ht hG.u_smooth hφ hG.cov_apply x (u x) y,
    hG.u_unit_timelike x]
  simp only [map_add, map_sub, map_smul, add_apply, sub_apply, smul_apply, smul_eq_mul]; ring

/-- **Eq. (4.28) (with exact `\varphi^2` correction)**: tracing `R(u, y, z, u)` against
`\mathrm{Ric}(u, u) = -\theta` gives `u(\varphi) + \varphi^2 = \theta / 3`. -/
theorem pgr4_grw_mvfderiv_phi_add_sq
    (hdim : Module.finrank ℝ E = 4) (hG : IsGRWTorseFormingData g cov u φ θ)
    (hcov : g.IsMetricCompatible cov) (ht : cov.torsion = 0) (x : M) :
    mvfderiv I φ x (u x) + φ x ^ 2 = θ x / 3 := by
  have hself := ricciTensor_torseForming_self hcov ht hdim hG.u_smooth hG.u_unit_timelike
    (hG.contMDiff_φ (by omega)) hG.cov_apply x
  have heig := hG.ricci_eigen x (u x); rw [hG.u_unit_timelike x] at heig; linarith

/-- Refutation of paper eqs. (4.26)–(4.28) (`\mathrm{Ric}(u, u) = 3 u(\varphi) =
-(\alpha - \beta)/3`): on any `P(GR_4)` GRW spacetime (`\alpha = \theta, \beta = 0`),
`\mathrm{Ric}(u, u) = -\theta \ne -\theta/3`, `u(\varphi) \ne \theta/3`, and whenever
`u(\varphi) = 0` (e.g. de Sitter with `\varphi \equiv 1`), `\mathrm{Ric}(u, u) \ne 3 u(\varphi)`
and `u(\varphi) \ne -\theta/3`. -/
theorem pgr4_grw_eq426_428_refutation
    (hdim : Module.finrank ℝ E = 4) (hG : IsGRWTorseFormingData g cov u φ θ)
    (hcov : g.IsMetricCompatible cov) (ht : cov.torsion = 0) (x : M) :
    cov.ricciTensor x (u x) (u x) = -θ x ∧
      cov.ricciTensor x (u x) (u x) ≠ -θ x / 3 ∧
      mvfderiv I φ x (u x) ≠ θ x / 3 ∧
      (mvfderiv I φ x (u x) = 0 →
        cov.ricciTensor x (u x) (u x) ≠ 3 * mvfderiv I φ x (u x) ∧
          mvfderiv I φ x (u x) ≠ -θ x / 3) := by
  have hric : cov.ricciTensor x (u x) (u x) = -θ x := by
    rw [hG.ricci_eigen x (u x), hG.u_unit_timelike x]; ring
  have h428 := pgr4_grw_mvfderiv_phi_add_sq hdim hG hcov ht x
  have hθ : θ x ≠ 0 := hG.θ_ne_zero x
  have hφ : φ x ≠ 0 := hG.φ_ne_zero x
  refine ⟨hric, fun h ↦ hθ (by linarith), fun h ↦ hφ (sq_eq_zero_iff.mp (by linarith)),
    fun h0 ↦ ?_⟩
  rw [h0]
  exact ⟨fun h ↦ hθ (by linarith), fun h ↦ hθ (by linarith)⟩

/-- **Theorem 3**: In a `P(GR_4)` GRW spacetime, the electric part of the Weyl tensor relative to
`u` vanishes (`E_u = 0`). -/
theorem pgr4_grw_electricWeylPart_eq_zero
    (hdim : Module.finrank ℝ E = 4) (hP : IsPseudoGenRicciRecurrent g cov u v w D)
    (hG : IsGRWTorseFormingData g cov u φ θ) (hcov : g.IsMetricCompatible cov)
    (ht : cov.torsion = 0) (x : M) : g.electricWeylPart cov x (u x) = 0 := by
  have hRic := (g.isRicciProportional_iff cov θ).mp
    (pgr4_grw_isRicciProportional hP hG hcov ht) x
  have hscal := g.scalarCurvature_eq_of_isPseudoEinsteinAt hRic
  have hf4 : (Module.finrank ℝ E : ℝ) = 4 := by exact_mod_cast hdim
  have htf : (Module.finrank ℝ (TangentSpace I x) : ℝ) = 4 := hf4
  ext y z
  rw [electricWeylPart_apply, indefiniteWeylTensor_apply,
    pgr4_grw_riemann_u_y_z_u hdim hG hcov ht x y z,
    pgr4_grw_mvfderiv_phi_add_sq hdim hG hcov ht x]
  simp only [LinearMap.BilinForm.kulkarniNomizu_apply, ContinuousLinearMap.toBilinForm_apply,
    indefiniteSchoutenTensor_apply, (g.isPseudoEinsteinAt_iff cov (θ x) x).mp hRic, hscal, hf4,
    htf, hG.u_unit_timelike x, g.apply_comm x y (u x), g.apply_comm x (u x) z,
    LinearMap.zero_apply]
  ring

/-- Spatial constancy of `\varphi`: `a(\varphi) = 0` for any `a` orthogonal to `u`, from
`\mathrm{Ric}(a, u) = -2 a(\varphi) = 0`. -/
theorem pgr4_grw_mvfderiv_phi_eq_zero_of_ortho
    (hdim : Module.finrank ℝ E = 4) (hG : IsGRWTorseFormingData g cov u φ θ)
    (hcov : g.IsMetricCompatible cov) (ht : cov.torsion = 0)
    (x : M) {a : TangentSpace I x} (ha : g x a (u x) = 0) : mvfderiv I φ x a = 0 := by
  have horth := ricciTensor_torseForming_ortho hcov ht hdim hG.u_smooth hG.u_unit_timelike
    (hG.contMDiff_φ (by omega)) hG.cov_apply x ha
  have heig := hG.ricci_eigen x a; rw [g.apply_comm x (u x) a, ha, mul_zero] at heig; linarith

/-- Vanishing of the mixed components `W(a, b, c, u) = 0` for `a, b \in u^\perp`. -/
theorem pgr4_grw_indefiniteWeylTensor_ortho_eq_zero
    (hdim : Module.finrank ℝ E = 4) (hG : IsGRWTorseFormingData g cov u φ θ)
    (hcov : g.IsMetricCompatible cov) (ht : cov.torsion = 0)
    (x : M) {a b c : TangentSpace I x}
    (ha : g x a (u x) = 0) (hb : g x b (u x) = 0) :
    g.indefiniteWeylTensor cov x a b c (u x) = 0 := by
  have hcurv : cov.curvatureTensor x a b (u x) = 0 := by
    rw [curvatureTensor_torseForming hcov ht hG.u_smooth (hG.contMDiff_φ (by omega))
        hG.cov_apply x a b, pgr4_grw_mvfderiv_phi_eq_zero_of_ortho hdim hG hcov ht x ha,
      pgr4_grw_mvfderiv_phi_eq_zero_of_ortho hdim hG hcov ht x hb,
      g.apply_comm x (u x) a, ha, g.apply_comm x (u x) b, hb]; simp
  have hRm : g.indefiniteRiemannTensor cov x a b c (u x) = 0 := by
    rw [indefiniteRiemannTensor_apply, hcov.apply_curvatureTensor_eq_neg x a b c (u x), hcurv,
      map_zero, neg_zero]
  have hPa : g.indefiniteSchoutenTensor cov x a (u x) = 0 := by
    simp [indefiniteSchoutenTensor_apply, hG.ricci_eigen x a, g.apply_comm x (u x) a, ha]
  have hPb : g.indefiniteSchoutenTensor cov x b (u x) = 0 := by
    simp [indefiniteSchoutenTensor_apply, hG.ricci_eigen x b, g.apply_comm x (u x) b, hb]
  rw [indefiniteWeylTensor_apply, hRm, zero_sub]
  simp only [LinearMap.BilinForm.kulkarniNomizu_apply, ContinuousLinearMap.toBilinForm_apply,
    hPa, hPb, ha, hb]; ring

/-- **Theorem 4**: Every `P(GR_4)` GRW spacetime is conformally flat (Petrov type O):
`g.indefiniteWeylTensor cov x = 0` everywhere. -/
theorem pgr4_grw_indefiniteWeylTensor_eq_zero
    (hdim : Module.finrank ℝ E = 4) (hP : IsPseudoGenRicciRecurrent g cov u v w D)
    (hG : IsGRWTorseFormingData g cov u φ θ) (hcov : g.IsMetricCompatible cov)
    (ht : cov.torsion = 0) : ∀ x : M, g.indefiniteWeylTensor cov x = 0 := fun x ↦
  hcov.indefiniteWeylTensor_eq_zero_of_electric_part_and_ortho ht x
    (show Module.finrank ℝ (TangentSpace I x) = 4 from hdim) (u x) (hG.u_unit_timelike x)
    (pgr4_grw_electricWeylPart_eq_zero hdim hP hG hcov ht x)
    (fun _ _ _ ha hb _ ↦ pgr4_grw_indefiniteWeylTensor_ortho_eq_zero hdim hG hcov ht x ha hb)

/-- **Theorem 2**: Every tangent vector of a `P(GR_4)` GRW spacetime is Riemann compatible. -/
theorem pgr4_grw_every_vector_isRiemannCompatible
    (hdim : Module.finrank ℝ E = 4) (hP : IsPseudoGenRicciRecurrent g cov u v w D)
    (hG : IsGRWTorseFormingData g cov u φ θ) (hcov : g.IsMetricCompatible cov)
    (ht : cov.torsion = 0) :
    ∀ (x : M) (v' : TangentSpace I x), IsRiemannCompatible g cov x v' := by
  intro x v'
  have hW := pgr4_grw_indefiniteWeylTensor_eq_zero hdim hP hG hcov ht x
  have hRic := (g.isPseudoEinsteinAt_iff cov (θ x) x).mp
    ((g.isRicciProportional_iff cov θ).mp (pgr4_grw_isRicciProportional hP hG hcov ht) x)
  refine (isRiemannCompatible_iff_isWeylCompatible_and_ricciCompat g cov hcov ht x
    (by rw [show Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E from rfl, hdim]
        norm_num) v').mpr ⟨fun a b c d ↦ ?_, fun a b ↦ ?_⟩
  · simp [hW]
  · rw [hRic v' b, hRic v' a]; ring

/-- Vector-field form of **Theorem 2**: every vector field on a `P(GR_4)` GRW spacetime is
pointwise Riemann compatible. -/
theorem pgr4_grw_every_vectorField_isRiemannCompatible
    (hdim : Module.finrank ℝ E = 4) (hP : IsPseudoGenRicciRecurrent g cov u v w D)
    (hG : IsGRWTorseFormingData g cov u φ θ) (hcov : g.IsMetricCompatible cov)
    (ht : cov.torsion = 0) (V : Π x : M, TangentSpace I x) (x : M) :
    IsRiemannCompatible g cov x (V x) :=
  pgr4_grw_every_vector_isRiemannCompatible hdim hP hG hcov ht x (V x)

end Section3And4

/-! ### 5. Warped-Product GRW Spacetime Bridge (`grwWarpedMetric`) -/

section WarpedProductBridge

/-- Any 4D generalized Robertson–Walker warped-product spacetime `U \times_f F` (with `f' \ne 0`
and `f'' \ne 0` pointwise on `U`) satisfies `IsGRWTorseFormingData` with velocity
`u = \partial_t`, `\varphi = f'/f`, and `\theta = 3 f''/f`. -/
theorem grwWarpedMetric_isGRWTorseFormingData
    {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF] [FiniteDimensional ℝ EF]
    {HF : Type*} [TopologicalSpace HF] {JF : ModelWithCorners ℝ EF HF}
    {F : Type*} [TopologicalSpace F] [ChartedSpace HF F] [T2Space F] [IsManifold JF ∞ F]
    (hdim : Module.finrank ℝ EF = 3)
    (U : Opens ℝ) (f : U → ℝ) (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ f) (hf_pos : ∀ t : U, 0 < f t)
    (hf' : ∀ t : U, timeDeriv U f t ≠ 0) (hf'' : ∀ t : U, timeDeriv U (timeDeriv U f) t ≠ 0)
    (gF : ContMDiffRiemannianMetric JF ∞ EF (fun y : F ↦ TangentSpace JF y)) :
    let g := grwWarpedMetric U f hf hf_pos gF
    let _ : ContMDiffCovariantDerivative g.leviCivitaConnection ∞ :=
      g.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl
    IsGRWTorseFormingData g g.leviCivitaConnection (grwUnitTimeField (JF := JF) U F)
      (fun p ↦ timeDeriv U f p.1 / f p.1)
      (fun p ↦ 3 * timeDeriv U (timeDeriv U f) p.1 / f p.1) := by
  let g := grwWarpedMetric U f hf hf_pos gF; let cov := g.leviCivitaConnection
  have hLC := g.isLeviCivitaConnection_leviCivitaConnection
  let _ : ContMDiffCovariantDerivative cov ∞ := hLC.contMDiffCovariantDerivative le_rfl
  let u := grwUnitTimeField (JF := JF) U F
  let φ₁ : U → ℝ := fun t ↦ timeDeriv U f t / f t
  let φ : U × F → ℝ := fun p ↦ φ₁ p.1
  let θ : U × F → ℝ := fun p ↦ 3 * timeDeriv U (timeDeriv U f) p.1 / f p.1
  have hu_sm := contMDiff_grwUnitTimeField (JF := JF) U (F := F)
  have hu_self := grwWarpedMetric_grwUnitTimeField_self U f hf hf_pos gF
  have hgp_u (p : U × F) (w : TangentSpace (𝓘(ℝ, ℝ).prod JF) p) :
      g p (u p) w = -(NormedSpace.fromTangentSpace p.1.1
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) p.1
          (TauCeti.Manifold.tangentSpaceProdEquiv p w).1)) := by
    change grwWarpedMetric U f hf hf_pos gF p (grwUnitTimeField U F p) w = _
    rw [grwWarpedMetric_apply, tangentSpaceProdEquiv_grwUnitTimeField,
      fromTangentSpace_openRealUnitField]; simp [map_zero]
  have htorse : ∀ (p : U × F) (k i : TangentSpace (𝓘(ℝ, ℝ).prod JF) p),
      g p (cov u p k) i = φ p * (g p k i + g p (u p) k * g p (u p) i) := by
    intro p k i
    change grwWarpedMetric U f hf hf_pos gF p (cov u p k) i =
      φ p * (grwWarpedMetric U f hf hf_pos gF p k i + g p (u p) k * g p (u p) i)
    rw [grwWarpedMetric_apply, leviCivitaConnection_grwUnitTimeField U f hf hf_pos gF p k,
      grwWarpedMetric_apply, hgp_u p k, hgp_u p i]
    simp only [map_zero, zero_mul, neg_zero, map_smul, smul_apply, smul_eq_mul, zero_add, φ, φ₁]
    ring
  have hcov_u : ∀ (p : U × F) (k : TangentSpace (𝓘(ℝ, ℝ).prod JF) p),
      cov u p k = φ p • (k + g p (u p) k • u p) := fun p k ↦ by
    rw [← sub_eq_zero]; refine (g.nondegenerate p).1 _ fun i ↦ ?_
    change g p (cov u p k - φ p • (k + g p (u p) k • u p)) i = 0
    rw [map_sub, sub_apply, htorse p k i, map_smul, map_add, map_smul, smul_apply, add_apply,
      smul_apply, smul_eq_mul, smul_eq_mul, g.apply_comm p (u p) k]; ring
  have hφ₁_sm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ φ₁ :=
    (contMDiff_timeDeriv hf).div₀ hf fun t ↦ (hf_pos t).ne'
  have hφ_sm : ContMDiff (𝓘(ℝ, ℝ).prod JF) 𝓘(ℝ) ∞ φ := hφ₁_sm.comp contMDiff_fst
  have hdim4 : Module.finrank ℝ (ℝ × EF) = 4 := by
    rw [Module.finrank_prod, Module.finrank_self, hdim]
  have htime_φ₁ (t : U) : timeDeriv U φ₁ t = timeDeriv U (timeDeriv U f) t / f t - φ₁ t ^ 2 := by
    have hmul : (fun s ↦ φ₁ s * f s) = timeDeriv U f :=
      funext fun s ↦ div_mul_cancel₀ _ (hf_pos s).ne'
    have hprod := congrArg (fun L ↦ L (openRealUnitField U t))
      (mvfderiv_fun_mul ((hφ₁_sm t).mdifferentiableAt (by simp))
        ((hf t).mdifferentiableAt (by simp)))
    rw [hmul] at hprod
    simp only [add_apply, Pi.smul_apply, FunLike.coe_smul, smul_eq_mul, ← timeDeriv_def] at hprod
    have hf0 : f t ≠ 0 := (hf_pos t).ne'
    refine mul_right_cancel₀ hf0 ?_
    dsimp only [φ₁] at hprod ⊢; field_simp [hf0] at hprod ⊢; linarith
  have hmv_φ (p : U × F) (a : TangentSpace (𝓘(ℝ, ℝ).prod JF) p) :
      mvfderiv (𝓘(ℝ, ℝ).prod JF) φ p a =
        -(g p (u p) a) * (timeDeriv U (timeDeriv U f) p.1 / f p.1 - φ p ^ 2) := by
    change mvfderiv (𝓘(ℝ, ℝ).prod JF) (φ₁ ∘ Prod.fst) p a = _
    have ha1 : a.1 = (TauCeti.Manifold.tangentSpaceProdEquiv p a).1 :=
      congrArg Prod.fst (TauCeti.Manifold.tangentSpaceProdEquiv_apply p a).symm
    rw [TauCeti.mvfderiv_comp_fst_apply φ₁ p a, ha1, mvfderiv_openReal_eq_mul_timeDeriv,
      htime_φ₁ p.1, hgp_u p a]; ring
  refine
    { u_smooth := hu_sm, u_unit_timelike := hu_self
      φ_ne_zero := fun p ↦ div_ne_zero (hf' p.1) (hf_pos p.1).ne'
      θ_ne_zero := fun p ↦ div_ne_zero (mul_ne_zero (by norm_num) (hf'' p.1)) (hf_pos p.1).ne'
      torse_forming := htorse, ricci_eigen := fun p a ↦ ?_ }
  let c : ℝ := -(g p (u p) a); let a' : TangentSpace (𝓘(ℝ, ℝ).prod JF) p := a - c • u p
  have huu : g p (u p) (u p) = -1 := hu_self p
  have ha' : g p a' (u p) = 0 := by
    simp only [a', c, map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul,
      g.apply_comm p a (u p), huu]; ring
  have ha_decomp : a = c • u p + a' := by simp [a']
  have hself := ricciTensor_torseForming_self hLC.isMetricCompatible hLC.torsion hdim4 hu_sm
    hu_self hφ_sm hcov_u p
  have horth := ricciTensor_torseForming_ortho hLC.isMetricCompatible hLC.torsion hdim4 hu_sm
    hu_self hφ_sm hcov_u p ha'
  have hmv_u : mvfderiv (𝓘(ℝ, ℝ).prod JF) φ p (u p) + φ p ^ 2 =
      timeDeriv U (timeDeriv U f) p.1 / f p.1 := by rw [hmv_φ p (u p), hu_self p]; ring
  have hmv_a' : mvfderiv (𝓘(ℝ, ℝ).prod JF) φ p a' = 0 := by
    rw [hmv_φ p a', g.apply_comm p (u p) a', ha', neg_zero, zero_mul]
  conv_lhs => rw [ha_decomp]
  rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    hself, horth, hmv_u, hmv_a']
  dsimp only [c, θ]; ring

end WarpedProductBridge

end

end Papers.arxiv_2406_16113
