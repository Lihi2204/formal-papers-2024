module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kuniyasu Misu, "A game-theoretic approach
   to the asymptotic behavior of solutions to an obstacle problem for the mean curvature flow
   equation", arXiv:2403.00358, https://arxiv.org/abs/2403.00358. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_00358.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Parabolic Semijet Closure Bridge for Obstacle Mean Curvature Flow

Semicontinuity, envelope, `d = 0` degeneracy, and quadratic test-function helpers together with
the one-sided parabolic semijet closure bridge (`subsol_of_mem_parabolicSuperjet1Closure` and
`supersol_of_mem_parabolicSubjet1Closure`) for Kuniyasu Misu, *"A game-theoretic approach to the
asymptotic behavior of solutions to an obstacle problem for the mean curvature flow equation"*
(`arXiv:2403.00358`).

## Main declarations

* `continuousOn_isLocallyBoundedOn`, `fUscEnv_zero`: local boundedness of continuous functions on
  `ℝ^d × [0, ∞)` and the `0` forcing envelope.
* `mcfOpUpper_d0`, `mcfOpLower_d0`, `lowerSemicontinuous_mcfOpLower_d0`,
  `mcfOpUpper_zero_nonpos_of_nonneg_hd`, `mcfOpLower_zero_nonneg_of_nonpos_hd`: zero-dimension
  degeneracy and sign monotonicity at zero gradient for `F^*` and `F_*`.
* `vecMulVec_toEuclideanCLM`: action of rank-one outer product matrices on `EuclideanSpace`.
* `subsol_of_mem_parabolicSuperjet1Closure_aux`, `subsol_of_mem_parabolicSuperjet1Closure`,
  `supersol_of_mem_parabolicSubjet1Closure_aux`, `supersol_of_mem_parabolicSubjet1Closure`:
  parabolic semijet closure inequalities away from active obstacles.

## Source correspondence

* `0_main.tex`:
  - `\label{def:vis}`: `subsol_of_mem_parabolicSuperjet1Closure`,
    `supersol_of_mem_parabolicSubjet1Closure`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2403_00358

open Filter Matrix Metric Set Topology
open scoped MatrixOrder RealInnerProductSpace

/-! ### Helper Lemmas: Semicontinuity, Envelopes, `d = 0` Degeneracy, and Quadratic Tests -/

/-- A function continuous on `ℝ^d × [0, ∞)` is locally bounded on `ℝ^d × [0, ∞)`. -/
theorem continuousOn_isLocallyBoundedOn {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hu : ContinuousOn (Function.uncurry u) (Set.univ ×ˢ Set.Ici (0 : ℝ))) :
    IsLocallyBoundedOn (Function.uncurry u) (Set.univ ×ˢ Set.Ici (0 : ℝ)) := by
  intro ⟨y, s⟩ hy
  obtain ⟨U, hU_sub, hU_open, hyU⟩ := _root_.mem_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp
      ((hu (y, s) hy).tendsto (Metric.ball_mem_nhds (u y s) one_pos)))
  refine ⟨U, hU_open.mem_nhds hyU, |u y s| + 1, fun ⟨z, r⟩ ⟨hzU, hzr⟩ ↦ ?_⟩
  have hlt : |u z r - u y s| < 1 := by
    simpa [Metric.mem_ball, Real.dist_eq] using hU_sub hzU hzr
  rw [Real.norm_eq_abs]
  dsimp only [Function.uncurry]
  linarith [(abs_sub_abs_le_abs_sub (u z r) (u y s)).trans_lt hlt]

private lemma uscOn_sub_continuous {α : Type*} [TopologicalSpace α] {s : Set α} {u φ : α → ℝ}
    (hu : UpperSemicontinuousOn u s) (hφ : Continuous φ) :
    UpperSemicontinuousOn (fun q ↦ u q - φ q) s := by
  intro q hq c hc
  change u q - φ q < c at hc
  let ε : ℝ := (c + φ q - u q) / 2
  have hε : 0 < ε := half_pos (by linarith)
  have h1 : ∀ᶠ y in 𝓝[s] q, u y < u q + ε := hu q hq (u q + ε) (by linarith)
  have h2 : ∀ᶠ y in 𝓝[s] q, φ q - ε < φ y :=
    ((hφ.continuousAt (x := q)).tendsto.mono_left nhdsWithin_le_nhds).eventually
      (Ioi_mem_nhds (by linarith))
  refine (h1.and h2).mono fun y ⟨hy1, hy2⟩ ↦ ?_
  change u y - φ y < c
  dsimp only [ε] at hy1 hy2
  linarith

/-- The upper semicontinuous envelope of the zero forcing function vanishes everywhere. -/
theorem fUscEnv_zero {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    fUscEnv (0 : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 := by
  rw [fUscEnv_def]
  exact congr_fun (uscEnvelope_const_of_dense dense_univ 0) x

/-- In dimension `d = 0`, `mcfOpUpper` vanishes identically. -/
theorem mcfOpUpper_d0 (p : EuclideanSpace ℝ (Fin 0)) (X : Matrix (Fin 0) (Fin 0) ℝ) :
    mcfOpUpper p X = 0 := by
  rw [mcfOpUpper_def, uscEnvelope_apply]
  have hempty : ({q : EuclideanSpace ℝ (Fin 0) | q ≠ 0} ×ˢ
      (Set.univ : Set (Matrix (Fin 0) (Fin 0) ℝ))) = ∅ := by
    ext ⟨q, _⟩; simp [Subsingleton.elim q 0]
  rw [hempty]
  have himg : ((fun V ↦ sSup (Function.uncurry (mcfOp (d := 0)) '' (V ∩ ∅))) ''
      uscNbhdSet ∅ (Function.uncurry (mcfOp (d := 0))) (p, X)) = {0} := by
    ext r
    simp only [inter_empty, image_empty, Real.sSup_empty, Set.mem_image, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, _, hr⟩ ↦ hr.symm, fun hr ↦
      ⟨Set.univ, ⟨isOpen_univ, mem_univ _, by simp [bddAbove_empty]⟩, hr.symm⟩⟩
  rw [himg, csInf_singleton]

/-- In dimension `d = 0`, `mcfOpLower` vanishes identically. -/
theorem mcfOpLower_d0 (p : EuclideanSpace ℝ (Fin 0)) (X : Matrix (Fin 0) (Fin 0) ℝ) :
    mcfOpLower p X = 0 := by
  have h := mcfOpUpper_neg p X
  rw [mcfOpUpper_d0] at h
  linarith

/-- In dimension `d = 0`, `Function.uncurry mcfOpLower` is lower semicontinuous. -/
theorem lowerSemicontinuous_mcfOpLower_d0 :
    LowerSemicontinuous (Function.uncurry (mcfOpLower (d := 0))) := by
  have heq : Function.uncurry (mcfOpLower (d := 0)) = fun _ ↦ (0 : ℝ) := by
    ext ⟨p, X⟩; exact mcfOpLower_d0 p X
  rw [heq]
  exact continuous_const.lowerSemicontinuous

private lemma mcfOpUpper_zero_zero {d : ℕ} (hd : 1 ≤ d) :
    mcfOpUpper (0 : EuclideanSpace ℝ (Fin d)) 0 = 0 := by
  rw [mcfOpUpper_zero_eq_sSup hd 0]
  have himg : ((fun ξ : EuclideanSpace ℝ (Fin d) ↦
      -((1 - Matrix.vecMulVec ξ.ofLp ξ.ofLp) * (0 : Matrix (Fin d) (Fin d) ℝ)).trace) ''
      {ξ | ‖ξ‖ = 1}) = {0} := by
    ext r
    simp only [Matrix.mul_zero, Matrix.trace_zero, neg_zero, Set.mem_image,
      Set.mem_singleton_iff]
    exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦
      ⟨EuclideanSpace.single ⟨0, hd⟩ 1, by simp, h.symm⟩⟩
  rw [himg, csSup_singleton]

/-- For `d ≥ 1` and `0 ≤ X`, `mcfOpUpper 0 X ≤ 0`. -/
theorem mcfOpUpper_zero_nonpos_of_nonneg_hd {d : ℕ} (hd : 1 ≤ d)
    {X : Matrix (Fin d) (Fin d) ℝ} (hX : 0 ≤ X) :
    mcfOpUpper (0 : EuclideanSpace ℝ (Fin d)) X ≤ 0 :=
  (mcfOpUpper_anti hd 0 hX).trans_eq (mcfOpUpper_zero_zero hd)

/-- For `d ≥ 1` and `Y ≤ 0`, `0 ≤ mcfOpLower 0 Y`. -/
theorem mcfOpLower_zero_nonneg_of_nonpos_hd {d : ℕ} (hd : 1 ≤ d)
    {Y : Matrix (Fin d) (Fin d) ℝ} (hY : Y ≤ 0) :
    0 ≤ mcfOpLower (0 : EuclideanSpace ℝ (Fin d)) Y := by
  have hneg : mcfOpUpper (0 : EuclideanSpace ℝ (Fin d)) 0 =
      -mcfOpLower (0 : EuclideanSpace ℝ (Fin d)) 0 := by
    simpa using mcfOpUpper_neg (0 : EuclideanSpace ℝ (Fin d)) 0
  have h0 : mcfOpLower (0 : EuclideanSpace ℝ (Fin d)) 0 = 0 := by
    linarith [mcfOpUpper_zero_zero hd]
  exact h0.symm.trans_le (mcfOpLower_anti hd 0 hY)

/-- The continuous linear map induced by `vecMulVec p p` acts as `v ↦ ⟪p, v⟫ • p`. -/
theorem vecMulVec_toEuclideanCLM {d : ℕ} (p v : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.vecMulVec p.ofLp p.ofLp) v = ⟪p, v⟫ • p := by
  ext i
  simp only [Matrix.toEuclideanCLM_apply_apply, Matrix.vecMulVec_apply, PiLp.smul_apply,
    smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum, mul_comm]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

private def quadPoly {d : ℕ} (c a : ℝ) (p : EuclideanSpace ℝ (Fin d))
    (A : Matrix (Fin d) (Fin d) ℝ) (C : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (t₀ : ℝ) :
    EuclideanSpace ℝ (Fin d) → ℝ → ℝ :=
  fun x t ↦
    c + a * (t - t₀) + ⟪p, x - x₀⟫ +
      (1 / 2 : ℝ) * ⟪x - x₀, Matrix.toEuclideanCLM (𝕜 := ℝ) A (x - x₀)⟫ +
      C * (t - t₀) ^ 2

private lemma quadPoly_props {d : ℕ} (c a : ℝ) (p : EuclideanSpace ℝ (Fin d))
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm) (C : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (t₀ : ℝ) :
    let ψ := quadPoly c a p A C x₀ t₀
    ContDiff ℝ ⊤ (Function.uncurry ψ) ∧
    (∀ x t,
      deriv (fun s ↦ ψ x s) t = a + 2 * C * (t - t₀) ∧
      gradient (fun y ↦ ψ y t) x = p + Matrix.toEuclideanCLM (𝕜 := ℝ) A (x - x₀) ∧
      spaceHess ψ x t = A) := by
  intro ψ
  set T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) A
  have hT_symm : ∀ u v, ⟪T u, v⟫ = ⟪u, T v⟫ := fun u v ↦ by
    change ⟪Matrix.toEuclideanLin A u, v⟫ = ⟪u, Matrix.toEuclideanLin A v⟫
    rw [← Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.isHermitian_iff_isSymm.mpr hA) u v]
  have hcd : ContDiff ℝ ⊤ (Function.uncurry ψ) := by
    change ContDiff ℝ ⊤ (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦
      c + a * (q.2 - t₀) + ⟪p, q.1 - x₀⟫ + (1 / 2 : ℝ) * ⟪q.1 - x₀, T (q.1 - x₀)⟫ +
        C * (q.2 - t₀) ^ 2)
    have hq1 : ContDiff ℝ ⊤ (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ q.1 - x₀) :=
      contDiff_fst.sub contDiff_const
    have hq2 : ContDiff ℝ ⊤ (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ q.2 - t₀) :=
      contDiff_snd.sub contDiff_const
    have hin1 : ContDiff ℝ ⊤ (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ ⟪p, q.1 - x₀⟫) :=
      ContDiff.inner ℝ contDiff_const hq1
    have hin2 : ContDiff ℝ ⊤ (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ ⟪q.1 - x₀, T (q.1 - x₀)⟫) :=
      ContDiff.inner ℝ hq1 (T.contDiff.comp hq1)
    exact ((((contDiff_const.add (contDiff_const.mul hq2)).add hin1).add
      (contDiff_const.mul hin2)).add (contDiff_const.mul (hq2.pow 2)))
  refine ⟨hcd, fun x t ↦ ?_⟩
  have hdt : HasDerivAt (fun s ↦ ψ x s) (a + 2 * C * (t - t₀)) t := by
    have h1 : HasDerivAt (fun s ↦ a * (s - t₀)) a t :=
      (((hasDerivAt_id' t).sub_const t₀).const_mul a).congr_deriv (mul_one _)
    have hsq : HasDerivAt (fun s : ℝ ↦ (s - t₀) ^ 2) (2 * (t - t₀)) t :=
      (((hasDerivAt_id' t).sub_const t₀).pow 2).congr_deriv (by simp)
    have h2 : HasDerivAt (fun s ↦ C * (s - t₀) ^ 2) (2 * C * (t - t₀)) t :=
      (hsq.const_mul C).congr_deriv (by ring)
    exact (((h1.const_add c).add_const
      (⟪p, x - x₀⟫ + (1 / 2 : ℝ) * ⟪x - x₀, T (x - x₀)⟫)).add h2).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ by simp only [ψ, quadPoly, T, Pi.add_apply]; ring)
  have hdx : ∀ y, HasFDerivAt (fun z ↦ ψ z t)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (p + T (y - x₀))) y := fun y ↦ by
    have hsub : HasFDerivAt (fun z ↦ z - x₀)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) y :=
      (hasFDerivAt_id y).sub_const x₀
    have hlin : HasFDerivAt (fun z ↦ ⟪p, z - x₀⟫)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) p) y := by
      refine ((hasFDerivAt_const p y).inner ℝ hsub).congr_fderiv ?_
      ext v; simp [fderivInnerCLM_apply, InnerProductSpace.toDual_apply_apply]
    have hquad : HasFDerivAt (fun z ↦ (1 / 2 : ℝ) * ⟪z - x₀, T (z - x₀)⟫)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (T (y - x₀))) y := by
      refine (((hsub.inner ℝ (T.hasFDerivAt.comp y hsub))).const_mul (1 / 2 : ℝ)).congr_fderiv ?_
      ext v
      simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.coe_comp,
        Function.comp_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
        fderivInnerCLM_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply]
      have hs1 : ⟪y - x₀, T v⟫ = ⟪T (y - x₀), v⟫ := (hT_symm (y - x₀) v).symm
      have hs2 : ⟪v, T (y - x₀)⟫ = ⟪T (y - x₀), v⟫ := real_inner_comm _ _
      rw [hs1, hs2]
      ring
    have heq : (fun z ↦ ψ z t) =
        fun z ↦ (c + a * (t - t₀) + ⟪p, z - x₀⟫ + (1 / 2 : ℝ) * ⟪z - x₀, T (z - x₀)⟫) +
          C * (t - t₀) ^ 2 := by
      ext z; simp only [ψ, quadPoly, T]
    rw [heq]
    refine (((hlin.const_add (c + a * (t - t₀))).add hquad).add_const
      (C * (t - t₀) ^ 2)).congr_fderiv ?_
    ext v
    simp [InnerProductSpace.toDual_apply_apply]
  have hgrad_eq : ∀ y, gradient (fun z ↦ ψ z t) y = p + T (y - x₀) := fun y ↦ by
    rw [gradient, (hdx y).fderiv, LinearIsometryEquiv.symm_apply_apply]
  refine ⟨hdt.deriv, hgrad_eq x, ?_⟩
  rw [spaceHess_def, ← TauCeti.fderiv_gradient]
  have hgrad_fn : gradient (fun y ↦ ψ y t) = fun y ↦ p + T (y - x₀) := funext hgrad_eq
  have hf_grad : HasFDerivAt (fun y ↦ p + T (y - x₀)) T x := by
    simpa only [map_sub] using (T.hasFDerivAt.sub_const (T x₀)).const_add p
  rw [hgrad_fn, hf_grad.fderiv]
  exact (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm_apply_apply A

/-! ### Part 1: `Fin d` Parabolic Semijet Closure Bridge -/

private lemma subsol_quadPoly_at_max {d : ℕ} {ν : ℝ}
    {ψMinus ψPlus u0 : EuclideanSpace ℝ (Fin d) → ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hu_sub : IsViscositySubsol ν ψMinus ψPlus u0 0 u)
    (hu_env : ∀ x, ∀ t ≥ 0, timeUscEnv u x t = u x t)
    {c a : ℝ} {p : EuclideanSpace ℝ (Fin d)} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsSymm) {C : ℝ} {x' : EuclideanSpace ℝ (Fin d)} {t' : ℝ}
    {q : EuclideanSpace ℝ (Fin d) × ℝ} (hq_pos : 0 < q.2)
    (hmax : IsLocalMaxOn (fun r : EuclideanSpace ℝ (Fin d) × ℝ ↦
        u r.1 r.2 - quadPoly c a p A C x' t' r.1 r.2) (Set.univ ×ˢ Set.Ioi (0 : ℝ)) q)
    (hstr : ψMinus q.1 < u q.1 q.2) :
    a + 2 * C * (q.2 - t') +
      (-ν * ‖p + Matrix.toEuclideanCLM (𝕜 := ℝ) A (q.1 - x')‖ +
        mcfOpLower (p + Matrix.toEuclideanCLM (𝕜 := ℝ) A (q.1 - x')) A) ≤ 0 := by
  let ψ := quadPoly c a p A C x' t'
  obtain ⟨hψ_cd, hψ_deriv⟩ := quadPoly_props c a p hA C x' t'
  have hmax_env : IsLocalMaxOn (fun r : EuclideanSpace ℝ (Fin d) × ℝ ↦
      timeUscEnv u r.1 r.2 - ψ r.1 r.2) (Set.univ ×ˢ Set.Ioi (0 : ℝ)) q := by
    rw [IsLocalMaxOn, IsMaxFilter, eventually_nhdsWithin_iff] at hmax ⊢
    refine hmax.mono fun r hr hr_dom ↦ ?_
    have hr1 := hr hr_dom
    rw [hu_env r.1 r.2 hr_dom.2.le, hu_env q.1 q.2 hq_pos.le]
    exact hr1
  have hstr_env : ψMinus q.1 < timeUscEnv u q.1 q.2 := by
    rwa [hu_env q.1 q.2 hq_pos.le]
  have hineq := (isViscositySubsol_iff.mp hu_sub).2.2.2 ψ hψ_cd q.1 q.2 hq_pos hmax_env hstr_env
  obtain ⟨hdt, hdx, hxx⟩ := hψ_deriv q.1 q.2
  rw [hdt, hdx, hxx, fUscEnv_zero] at hineq
  linarith

private lemma subsol_sphere_time_nhds {d : ℕ}
    {u ψ₀ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hdiff_usc : UpperSemicontinuousOn (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦
      u q.1 q.2 - ψ₀ q.1 q.2) (Set.univ ×ˢ Set.Ici (0 : ℝ)))
    {x' : EuclideanSpace ℝ (Fin d)} {t' δ : ℝ} (ht' : 0 ≤ t')
    (hsph_neg : ∀ x ∈ Metric.sphere x' δ, u x t' - ψ₀ x t' < 0) :
    ∃ δ_sph > 0, ∀ x ∈ Metric.sphere x' δ, ∀ t, 0 ≤ t → dist t t' < δ_sph →
      u x t - ψ₀ x t < 0 := by
  have hcov : ∀ x : EuclideanSpace ℝ (Fin d), ∃ r > 0,
      x ∈ Metric.sphere x' δ → ∀ y ∈ Metric.ball x r, ∀ t, 0 ≤ t → dist t t' < r →
        u y t - ψ₀ y t < 0 := fun x ↦ by
    by_cases hx : x ∈ Metric.sphere x' δ
    · have h1 := eventually_nhdsWithin_iff.mp
        (hdiff_usc (x, t') ⟨trivial, ht'⟩ 0 (hsph_neg x hx))
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp h1
      refine ⟨r, hr, fun _ y hy t htt hdt ↦ ?_⟩
      have hmem : (y, t) ∈ Metric.ball (x, t') r := by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
        exact ⟨hy, hdt⟩
      exact hball hmem ⟨trivial, Set.mem_Ici.mpr htt⟩
    · exact ⟨1, one_pos, fun h ↦ (hx h).elim⟩
  choose rx hrx_pos hrx using hcov
  obtain ⟨s, hs_sub, hs_cov⟩ := (isCompact_sphere x' δ).elim_nhds_subcover
    (fun x ↦ Metric.ball x (rx x)) fun x _ ↦
      Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (hrx_pos x))
  rcases s.eq_empty_or_nonempty with rfl | hs_ne
  · refine ⟨1, one_pos, fun x hx ↦ ?_⟩
    have hmem := hs_cov hx
    simp at hmem
  · refine ⟨s.inf' hs_ne rx, (Finset.lt_inf'_iff hs_ne).mpr fun x _ ↦ hrx_pos x,
        fun x hx t htt hdist ↦ ?_⟩
    obtain ⟨x_i, hx_i_s, hx_ball⟩ := mem_iUnion₂.mp (hs_cov hx)
    exact hrx x_i (hs_sub x_i hx_i_s) x hx_ball t htt (hdist.trans_le (Finset.inf'_le rx hx_i_s))

private lemma subsol_of_mem_parabolicSuperjet1_step {d : ℕ} {ν T : ℝ}
    {ψMinus ψPlus u0 : EuclideanSpace ℝ (Fin d) → ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hu_sub : IsViscositySubsol ν ψMinus ψPlus u0 0 u)
    (hu_usc : UpperSemicontinuousOn (Function.uncurry u) (Set.univ ×ˢ Set.Ici (0 : ℝ)))
    (hu_env : ∀ x, ∀ t ≥ 0, timeUscEnv u x t = u x t)
    {x' : EuclideanSpace ℝ (Fin d)} {t' a' : ℝ}
    {p' : EuclideanSpace ℝ (Fin d)} {X' : Matrix (Fin d) (Fin d) ℝ}
    (ht' : t' ∈ Set.Ioo 0 T) (hobs : ψMinus x' < u x' t')
    (hX'_symm : X'.IsSymm)
    {ε η δ₀ r_obs δ : ℝ} (hε : 0 < ε) (hη : 0 < η) (hδ₀ : 0 < δ₀) (hr_obs : 0 < r_obs)
    (hδ : 0 < δ) (hδ_le₀ : δ ≤ δ₀ / 2) (hδ_le_η : δ ≤ η / 2) (hδ_le_obs : δ ≤ r_obs / 2)
    (hG_pos_ball : ∀ x : EuclideanSpace ℝ (Fin d), ‖x - x'‖ < η →
      0 < (a' - ε) + (-ν * ‖p' + Matrix.toEuclideanCLM (𝕜 := ℝ)
        (X' + (3 * ε) • 1) (x - x')‖ +
        mcfOpLower (p' + Matrix.toEuclideanCLM (𝕜 := ℝ) (X' + (3 * ε) • 1) (x - x'))
          (X' + (3 * ε) • 1)))
    (hback : ∀ x t, t ∈ Set.Ioc 0 T → t ≤ t' → ‖x - x'‖ < δ₀ → t' - t < δ₀ →
      u x t - quadPoly (u x' t') (a' - ε) p' (X' + (3 * ε) • 1) 0 x' t' x t ≤
        -(ε / 2) * (t' - t) - ε * ‖x - x'‖ ^ 2)
    (hobs_ball : ∀ q : EuclideanSpace ℝ (Fin d) × ℝ, dist q (x', t') < r_obs →
      ψMinus q.1 < quadPoly (u x' t') (a' - ε) p' (X' + (3 * ε) • 1) 0 x' t' q.1 q.2) :
    False := by
  set A : Matrix (Fin d) (Fin d) ℝ := X' + (3 * ε) • (1 : Matrix (Fin d) (Fin d) ℝ)
  have hA_symm : A.IsSymm := hX'_symm.add (Matrix.isSymm_one.smul (3 * ε))
  let ψ₀ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ := quadPoly (u x' t') (a' - ε) p' A 0 x' t'
  obtain ⟨hψ₀_cd, _⟩ := quadPoly_props (u x' t') (a' - ε) p' hA_symm 0 x' t'
  have hdiff_usc : UpperSemicontinuousOn (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦
      u q.1 q.2 - ψ₀ q.1 q.2) (Set.univ ×ˢ Set.Ici (0 : ℝ)) :=
    uscOn_sub_continuous hu_usc hψ₀_cd.continuous
  have hsph_neg : ∀ x ∈ Metric.sphere x' δ, u x t' - ψ₀ x t' < 0 := fun x hx ↦ by
    have hnorm : ‖x - x'‖ = δ := by simpa [Metric.mem_sphere, dist_eq_norm] using hx
    have hb := hback x t' ⟨ht'.1, ht'.2.le⟩ le_rfl
      (by linarith [hnorm, hδ_le₀]) (by simpa using hδ₀)
    rw [sub_self, mul_zero, hnorm] at hb
    nlinarith [sq_pos_of_pos hδ]
  obtain ⟨δ_sph, hδ_sph, hsph_t⟩ := subsol_sphere_time_nhds hdiff_usc ht'.1.le hsph_neg
  set δ₁ : ℝ := min (min ((T - t') / 2) (δ₀ / 2)) (min (δ_sph / 2) (r_obs / 2))
  have hδ₁ : 0 < δ₁ := lt_min (lt_min (half_pos (sub_pos.mpr ht'.2)) (half_pos hδ₀))
    (lt_min (half_pos hδ_sph) (half_pos hr_obs))
  let K : Set (EuclideanSpace ℝ (Fin d) × ℝ) :=
    Metric.closedBall x' δ ×ˢ Set.Icc t' (t' + δ₁)
  have hK_sub : K ⊆ Set.univ ×ˢ Set.Ici (0 : ℝ) := fun _ hq ↦ ⟨trivial, ht'.1.le.trans hq.2.1⟩
  have hK_Ioo : ∀ q ∈ K, q.2 ∈ Set.Ioo 0 T := fun q hq ↦
    ⟨lt_of_lt_of_le ht'.1 hq.2.1, hq.2.2.trans_lt (by
      have h1 : δ₁ ≤ (T - t') / 2 := (min_le_left _ _).trans (min_le_left _ _)
      linarith [ht'.2])⟩
  have hK_comp : IsCompact K := (isCompact_closedBall x' δ).prod isCompact_Icc
  have hK_ne : K.Nonempty := ⟨(x', t'), Metric.mem_closedBall_self hδ.le, ⟨le_rfl, by linarith⟩⟩
  obtain ⟨qM, _, hqM_max⟩ := (hdiff_usc.mono hK_sub).exists_isMaxOn hK_ne hK_comp
  set M : ℝ := max 0 (u qM.1 qM.2 - ψ₀ qM.1 qM.2)
  set C : ℝ := (M + 1) / δ₁ ^ 2
  have hC : 0 < C := div_pos (by linarith [le_max_left 0 (u qM.1 qM.2 - ψ₀ qM.1 qM.2)])
    (sq_pos_of_pos hδ₁)
  let ψ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ := quadPoly (u x' t') (a' - ε) p' A C x' t'
  obtain ⟨hψ_cd, _⟩ := quadPoly_props (u x' t') (a' - ε) p' hA_symm C x' t'
  obtain ⟨qS, hqSK, hqS_max⟩ :=
    (uscOn_sub_continuous (hu_usc.mono hK_sub) hψ_cd.continuous).exists_isMaxOn hK_ne hK_comp
  have hqS_ge0 : 0 ≤ u qS.1 qS.2 - ψ qS.1 qS.2 := by
    have h0 : u x' t' - ψ x' t' = 0 := by simp [ψ, quadPoly]
    exact h0 ▸ @hqS_max (x', t') ⟨Metric.mem_closedBall_self hδ.le, ⟨le_rfl, by linarith⟩⟩
  have hψ_le_ψ₀ : ∀ q : EuclideanSpace ℝ (Fin d) × ℝ,
      u q.1 q.2 - ψ q.1 q.2 ≤ u q.1 q.2 - ψ₀ q.1 q.2 := fun q ↦ by
    dsimp only [ψ, ψ₀, quadPoly]; linarith [mul_nonneg hC.le (sq_nonneg (q.2 - t'))]
  have hqS_t_ne_top : qS.2 ≠ t' + δ₁ := fun htop ↦ by
    have h2 : u qS.1 qS.2 - ψ₀ qS.1 qS.2 ≤ M := (hqM_max hqSK).trans (le_max_right _ _)
    have h3 : u qS.1 qS.2 - ψ qS.1 qS.2 = (u qS.1 qS.2 - ψ₀ qS.1 qS.2) - C * δ₁ ^ 2 := by
      dsimp only [ψ, ψ₀, quadPoly]; rw [htop]; ring
    have hCeq : C * δ₁ ^ 2 = M + 1 := by simp only [C]; field_simp [hδ₁.ne']
    linarith
  have hqS_x_ball : qS.1 ∈ Metric.ball x' δ := by
    refine lt_of_le_of_ne (by simpa [Metric.mem_closedBall, dist_eq_norm] using hqSK.1) ?_
    intro heq
    have hdt_sph : dist qS.2 t' < δ_sph := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hqSK.2.1)]
      exact (by linarith [hqSK.2.2] : qS.2 - t' ≤ δ₁).trans_lt
        (((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hδ_sph))
    have hneg := hsph_t qS.1 (by simpa [Metric.mem_sphere, dist_eq_norm] using heq)
      qS.2 (ht'.1.le.trans hqSK.2.1) hdt_sph
    linarith [hψ_le_ψ₀ qS]
  have hobs_S : ψMinus qS.1 < ψ qS.1 qS.2 := by
    have hdist : dist qS (x', t') < r_obs := by
      rw [Prod.dist_eq, max_lt_iff]
      refine ⟨?_, ?_⟩
      · have h1 : dist qS.1 x' ≤ δ := by simpa [Metric.mem_closedBall] using hqSK.1
        exact h1.trans_lt (hδ_le_obs.trans_lt (half_lt_self hr_obs))
      · rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hqSK.2.1)]
        exact (by linarith [hqSK.2.2] : qS.2 - t' ≤ δ₁).trans_lt
          (((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hr_obs))
    have h0 := hobs_ball qS hdist
    have hle : ψ₀ qS.1 qS.2 ≤ ψ qS.1 qS.2 := by
      dsimp only [ψ, ψ₀, quadPoly]; linarith [mul_nonneg hC.le (sq_nonneg (qS.2 - t'))]
    linarith
  by_cases hqS_t_gt : t' < qS.2
  · have hK_nhds : K ∈ 𝓝 qS := by
      rw [nhds_prod_eq]
      exact Filter.prod_mem_prod
        (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hqS_x_ball)
          fun _ hz ↦ Metric.ball_subset_closedBall hz)
        (Icc_mem_nhds hqS_t_gt (lt_of_le_of_ne hqSK.2.2 hqS_t_ne_top))
    have hmaxS : IsLocalMaxOn (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ u q.1 q.2 - ψ q.1 q.2)
        (Set.univ ×ˢ Set.Ioi (0 : ℝ)) qS := by
      rw [IsLocalMaxOn, IsMaxFilter, eventually_nhdsWithin_iff]
      exact Filter.mem_of_superset hK_nhds fun q hqK _ ↦ hqS_max hqK
    have hineq := subsol_quadPoly_at_max hu_sub hu_env hA_symm (hK_Ioo qS hqSK).1 hmaxS
      (by linarith)
    have hGx := hG_pos_ball qS.1 (by
      have h1 : ‖qS.1 - x'‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hqS_x_ball
      exact h1.trans_le (hδ_le_η.trans (half_le_self hη.le)))
    have hCterm : 0 < 2 * C * (qS.2 - t') := by nlinarith
    linarith
  · push Not at hqS_t_gt
    have hqS_t_eq : qS.2 = t' := le_antisymm hqS_t_gt hqSK.2.1
    have hqS_val_le0 : u qS.1 qS.2 - ψ qS.1 qS.2 ≤ 0 := by
      rw [hqS_t_eq]
      have h1 : ‖qS.1 - x'‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hqS_x_ball
      have hdx_lt : ‖qS.1 - x'‖ < δ₀ := h1.trans_le (hδ_le₀.trans (half_le_self hδ₀.le))
      have hb := hback qS.1 t' ⟨ht'.1, ht'.2.le⟩ le_rfl hdx_lt (by simpa using hδ₀)
      dsimp only [ψ, ψ₀, quadPoly] at hb ⊢
      rw [sub_self, mul_zero, zero_pow (by norm_num), mul_zero, add_zero] at hb ⊢
      nlinarith [sq_nonneg ‖qS.1 - x'‖]
    have hmax_all : IsLocalMaxOn (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ u q.1 q.2 - ψ q.1 q.2)
        (Set.univ ×ˢ Set.Ioi (0 : ℝ)) (x', t') := by
      rw [IsLocalMaxOn, IsMaxFilter, eventually_nhdsWithin_iff]
      refine Metric.eventually_nhds_iff.mpr ⟨min δ δ₁, lt_min hδ hδ₁, fun q hq_dist hq_Ioi ↦ ?_⟩
      have hqx : ‖q.1 - x'‖ < min δ δ₁ := by
        simpa [Prod.dist_eq, dist_eq_norm] using (max_lt_iff.mp hq_dist).1
      have hqt : |q.2 - t'| < min δ δ₁ := by
        simpa [Prod.dist_eq, Real.dist_eq] using (max_lt_iff.mp hq_dist).2
      rw [show u x' t' - ψ x' t' = 0 by simp [ψ, quadPoly]]
      rcases le_or_gt q.2 t' with hle | hlt
      · have hdt0 : t' - q.2 < δ₀ := by
          have h1 := hqt.trans_le (min_le_right _ _)
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at h1
          exact h1.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans
            (half_le_self hδ₀.le)))
        have hdx0 : ‖q.1 - x'‖ < δ₀ :=
          (hqx.trans_le (min_le_left _ _)).trans_le (hδ_le₀.trans (half_le_self hδ₀.le))
        have hb := hback q.1 q.2 ⟨hq_Ioi.2, hle.trans ht'.2.le⟩ hle hdx0 hdt0
        dsimp only [ψ, ψ₀, quadPoly] at hb ⊢
        have hC0 : 0 ≤ C * (q.2 - t') ^ 2 := mul_nonneg hC.le (sq_nonneg _)
        nlinarith [sub_nonneg.mpr hle, sq_nonneg ‖q.1 - x'‖]
      · refine (hqS_max ⟨?_, ⟨hlt.le, ?_⟩⟩).trans hqS_val_le0
        · rw [Metric.mem_closedBall, dist_eq_norm]
          exact (hqx.trans_le (min_le_left _ _)).le
        · have h1 := (abs_lt.mp (hqt.trans_le (min_le_right _ _))).2; linarith
    have hineq := subsol_quadPoly_at_max hu_sub hu_env hA_symm ht'.1 hmax_all hobs
    have hGx := hG_pos_ball x' (by simpa using hη)
    simp only [sub_self, mul_zero, add_zero, map_zero] at hineq hGx
    linarith

private lemma subsol_of_mem_parabolicSuperjet1_aux {d : ℕ} {ν T : ℝ}
    {ψMinus ψPlus u0 : EuclideanSpace ℝ (Fin d) → ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hLsc : LowerSemicontinuous (Function.uncurry (mcfOpLower (d := d))))
    (hu_sub : IsViscositySubsol ν ψMinus ψPlus u0 0 u)
    (hu_usc : UpperSemicontinuousOn (Function.uncurry u) (Set.univ ×ˢ Set.Ici (0 : ℝ)))
    (hu_env : ∀ x, ∀ t ≥ 0, timeUscEnv u x t = u x t)
    (hψ_cont : Continuous ψMinus)
    {x' : EuclideanSpace ℝ (Fin d)} {t' a' : ℝ}
    {p' : EuclideanSpace ℝ (Fin d)} {X' : Matrix (Fin d) (Fin d) ℝ}
    (ht' : t' ∈ Set.Ioo 0 T) (hobs : ψMinus x' < u x' t')
    (hjet : (a', p', X') ∈ TauCeti.PDE.parabolicSuperjet1 Set.univ (Set.Ioc 0 T) u x' t') :
    a' - ν * ‖p'‖ + mcfOpLower p' X' ≤ 0 := by
  by_contra! hpos
  let G : EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ → ℝ :=
    fun q ↦ -ν * ‖q.1‖ + mcfOpLower q.1 q.2
  have hG_lsc : LowerSemicontinuous G :=
    (continuous_const.mul continuous_fst.norm).lowerSemicontinuous.add hLsc
  let L : ℝ := a' + G (p', X')
  have hL : 0 < L := by simpa only [L, G] using by linarith
  let g : ℝ × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ :=
    fun q ↦ (p' + Matrix.toEuclideanCLM (𝕜 := ℝ) (X' + (3 * q.1) • 1) q.2, X' + (3 * q.1) • 1)
  have hg_cont : Continuous g := by
    have hmat : Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        X' + (3 * q.1) • (1 : Matrix (Fin d) (Fin d) ℝ)) :=
      continuous_const.add ((continuous_const.mul continuous_fst).smul continuous_const)
    exact (continuous_const.add
      ((Matrix.continuous_toEuclideanCLM.comp hmat).clm_apply continuous_snd)).prodMk hmat
  have hg0 : g (0, 0) = (p', X') := by simp [g]
  have hG_ev : ∀ᶠ q : ℝ × EuclideanSpace ℝ (Fin d) in 𝓝 (0, 0), G (p', X') - L / 4 < G (g q) :=
    (hg_cont.continuousAt (x := (0, 0))).tendsto.eventually
      (by simpa [hg0] using hG_lsc (p', X') (G (p', X') - L / 4) (by linarith))
  obtain ⟨η, hη, hη_sub⟩ := Metric.eventually_nhds_iff.mp hG_ev
  set ε : ℝ := min (η / 4) (min (L / 4) 1)
  have hε : 0 < ε := lt_min (by positivity) (lt_min (by positivity) zero_lt_one)
  have hG_pos_ball : ∀ x : EuclideanSpace ℝ (Fin d), ‖x - x'‖ < η →
      0 < (a' - ε) + G (g (ε, x - x')) := fun x hx ↦ by
    have hdist : dist (ε, x - x') (0, 0) < η := by
      rw [Prod.dist_eq, max_lt_iff]
      refine ⟨?_, by simpa [dist_zero_right] using hx⟩
      rw [Real.dist_eq, sub_zero, abs_of_pos hε]
      exact (min_le_left _ _).trans_lt (by linarith)
    have h1 := hη_sub hdist
    have hε_le : ε ≤ L / 4 := (min_le_right _ _).trans (min_le_left _ _)
    linarith [hL, show L = a' + G (p', X') from rfl]
  obtain ⟨hX'_symm, hjet_est⟩ := TauCeti.PDE.mem_parabolicSuperjet1_iff.mp hjet
  obtain ⟨δ₀, hδ₀, hquad⟩ := hjet_est (ε / 2) (half_pos hε)
  set A : Matrix (Fin d) (Fin d) ℝ := X' + (3 * ε) • (1 : Matrix (Fin d) (Fin d) ℝ)
  have hA_symm : A.IsSymm := hX'_symm.add (Matrix.isSymm_one.smul (3 * ε))
  let ψ₀ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ := quadPoly (u x' t') (a' - ε) p' A 0 x' t'
  obtain ⟨hψ₀_cd, _⟩ := quadPoly_props (u x' t') (a' - ε) p' hA_symm 0 x' t'
  have hback : ∀ x t, t ∈ Set.Ioc 0 T → t ≤ t' → ‖x - x'‖ < δ₀ → t' - t < δ₀ →
      u x t - ψ₀ x t ≤ -(ε / 2) * (t' - t) - ε * ‖x - x'‖ ^ 2 := fun x t ht htle hdx hdt ↦ by
    have hq := hquad x trivial t ht htle hdx hdt
    have hA_quad : ⟪x - x', Matrix.toEuclideanCLM (𝕜 := ℝ) A (x - x')⟫ =
        (x - x').ofLp ⬝ᵥ (X' *ᵥ (x - x').ofLp) + (3 * ε) * ‖x - x'‖ ^ 2 := by
      dsimp only [A]
      rw [Matrix.inner_toEuclideanCLM, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec,
        Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, ← real_inner_self_eq_norm_sq,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    dsimp only [ψ₀, quadPoly]; rw [hA_quad]; linarith
  have hobs_ev : ∀ᶠ q : EuclideanSpace ℝ (Fin d) × ℝ in 𝓝 (x', t'),
      ψMinus q.1 < ψ₀ q.1 q.2 := by
    have hc : Continuous (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ ψ₀ q.1 q.2 - ψMinus q.1) :=
      hψ₀_cd.continuous.sub (hψ_cont.comp continuous_fst)
    have h0 : 0 < ψ₀ x' t' - ψMinus x' := by
      simpa only [ψ₀, quadPoly, sub_self, mul_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero,
        inner_zero_right, map_zero] using sub_pos.mpr hobs
    exact ((hc.continuousAt (x := (x', t'))).tendsto.eventually
      (Ioi_mem_nhds h0)).mono fun q hq ↦ sub_pos.mp hq
  obtain ⟨r_obs, hr_obs, hobs_ball⟩ := Metric.eventually_nhds_iff.mp hobs_ev
  set δ : ℝ := min (min (δ₀ / 2) (η / 2)) (r_obs / 2)
  exact subsol_of_mem_parabolicSuperjet1_step hu_sub hu_usc hu_env ht' hobs hX'_symm
    hε hη hδ₀ hr_obs (lt_min (lt_min (half_pos hδ₀) (half_pos hη)) (half_pos hr_obs))
    ((min_le_left _ _).trans (min_le_left _ _)) ((min_le_left _ _).trans (min_le_right _ _))
    (min_le_right _ _) hG_pos_ball hback hobs_ball

/-- Dimension-agnostic parabolic superjet closure inequality away from the lower obstacle,
taking lower semicontinuity of `mcfOpLower` as an explicit hypothesis to handle `d = 0`. -/
theorem subsol_of_mem_parabolicSuperjet1Closure_aux {d : ℕ} {ν T : ℝ}
    {ψMinus ψPlus u0 : EuclideanSpace ℝ (Fin d) → ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hLsc : LowerSemicontinuous (Function.uncurry (mcfOpLower (d := d))))
    (hu_sub : IsViscositySubsol ν ψMinus ψPlus u0 0 u)
    (hu_usc : UpperSemicontinuousOn (Function.uncurry u) (Set.univ ×ˢ Set.Ici (0 : ℝ)))
    (hu_env : ∀ x, ∀ t ≥ 0, timeUscEnv u x t = u x t)
    (hψ_cont : Continuous ψMinus)
    {x₀ : EuclideanSpace ℝ (Fin d)} {t₀ a : ℝ}
    {p : EuclideanSpace ℝ (Fin d)} {X : Matrix (Fin d) (Fin d) ℝ}
    (ht₀ : t₀ ∈ Set.Ioo 0 T) (hobs : ψMinus x₀ < u x₀ t₀)
    (hjet : (a, p, X) ∈ TauCeti.PDE.parabolicSuperjet1Closure Set.univ (Set.Ioc 0 T) u x₀ t₀) :
    a - ν * ‖p‖ + mcfOpLower p X ≤ 0 := by
  obtain ⟨_, xSeq, tSeq, aSeq, pSeq, XSeq, _, htI, htle, hjetSeq, hx, _, hu_lim, ha, hp,
    hX⟩ := TauCeti.PDE.mem_parabolicSuperjet1Closure_iff.mp hjet
  have hobs_ev : ∀ᶠ n in atTop, ψMinus (xSeq n) < u (xSeq n) (tSeq n) := by
    have hdiff_lim : Tendsto (fun n ↦ u (xSeq n) (tSeq n) - ψMinus (xSeq n)) atTop
        (𝓝 (u x₀ t₀ - ψMinus x₀)) :=
      hu_lim.sub ((hψ_cont.continuousAt).tendsto.comp hx)
    exact (hdiff_lim.eventually (Ioi_mem_nhds (sub_pos.mpr hobs))).mono fun n hn ↦ sub_pos.mp hn
  obtain ⟨N, hN⟩ := eventually_atTop.mp hobs_ev
  have hle : ∀ n, aSeq (n + N) - ν * ‖pSeq (n + N)‖ + mcfOpLower (pSeq (n + N)) (XSeq (n + N)) ≤
      0 := fun n ↦
    subsol_of_mem_parabolicSuperjet1_aux hLsc hu_sub hu_usc hu_env hψ_cont
      ⟨(htI (n + N)).1, (htle (n + N)).trans_lt ht₀.2⟩ (hN (n + N) (Nat.le_add_left N n))
      (hjetSeq (n + N))
  have hshift := Filter.tendsto_add_atTop_nat N
  let G : ℝ × EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ → ℝ :=
    fun q ↦ q.1 - ν * ‖q.2.1‖ + mcfOpLower q.2.1 q.2.2
  have hG_lsc : LowerSemicontinuous G :=
    (continuous_fst.sub
      (continuous_const.mul (continuous_fst.comp continuous_snd).norm)).lowerSemicontinuous.add
        (hLsc.comp ((continuous_fst.comp continuous_snd).prodMk
          (continuous_snd.comp continuous_snd)))
  by_contra! hpos
  have hlim : Tendsto (fun n ↦ (aSeq (n + N), pSeq (n + N), XSeq (n + N))) atTop
      (𝓝 (a, p, X)) :=
    (ha.comp hshift).prodMk_nhds ((hp.comp hshift).prodMk_nhds (hX.comp hshift))
  obtain ⟨n, hn⟩ := (hlim.eventually (hG_lsc (a, p, X) 0 hpos)).exists
  have hn' := hle n
  change 0 < aSeq (n + N) - ν * ‖pSeq (n + N)‖ + mcfOpLower (pSeq (n + N)) (XSeq (n + N)) at hn
  linarith

/-- Parabolic superjet closure inequality at a point strictly above the lower obstacle (`def:vis`
part 1). -/
theorem subsol_of_mem_parabolicSuperjet1Closure {d : ℕ} (hd : 1 ≤ d) {ν T : ℝ}
    {ψMinus ψPlus u0 : EuclideanSpace ℝ (Fin d) → ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hu_sub : IsViscositySubsol ν ψMinus ψPlus u0 0 u)
    (hu_usc : UpperSemicontinuousOn (Function.uncurry u) (Set.univ ×ˢ Set.Ici (0 : ℝ)))
    (hu_env : ∀ x, ∀ t ≥ 0, timeUscEnv u x t = u x t)
    (hψ_cont : Continuous ψMinus)
    {x₀ : EuclideanSpace ℝ (Fin d)} {t₀ a : ℝ}
    {p : EuclideanSpace ℝ (Fin d)} {X : Matrix (Fin d) (Fin d) ℝ}
    (ht₀ : t₀ ∈ Set.Ioo 0 T) (hobs : ψMinus x₀ < u x₀ t₀)
    (hjet : (a, p, X) ∈ TauCeti.PDE.parabolicSuperjet1Closure Set.univ (Set.Ioc 0 T) u x₀ t₀) :
    a - ν * ‖p‖ + mcfOpLower p X ≤ 0 :=
  subsol_of_mem_parabolicSuperjet1Closure_aux (lowerSemicontinuous_mcfOpLower hd)
    hu_sub hu_usc hu_env hψ_cont ht₀ hobs hjet

/-- Dimension-agnostic parabolic subjet closure inequality away from the upper obstacle,
taking lower semicontinuity of `mcfOpLower` as an explicit hypothesis to handle `d = 0`. -/
theorem supersol_of_mem_parabolicSubjet1Closure_aux {d : ℕ} {ν T : ℝ}
    {ψMinus ψPlus u0 : EuclideanSpace ℝ (Fin d) → ℝ}
    {v : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hLsc : LowerSemicontinuous (Function.uncurry (mcfOpLower (d := d))))
    (hv_sup : IsViscositySupersol ν ψMinus ψPlus u0 0 v)
    (hv_lsc : LowerSemicontinuousOn (Function.uncurry v) (Set.univ ×ˢ Set.Ici (0 : ℝ)))
    (hv_env : ∀ x, ∀ t ≥ 0, timeLscEnv v x t = v x t)
    (hψ_cont : Continuous ψPlus)
    {y₀ : EuclideanSpace ℝ (Fin d)} {s₀ b : ℝ}
    {q : EuclideanSpace ℝ (Fin d)} {Y : Matrix (Fin d) (Fin d) ℝ}
    (hs₀ : s₀ ∈ Set.Ioo 0 T) (hobs : v y₀ s₀ < ψPlus y₀)
    (hjet : (b, q, Y) ∈ TauCeti.PDE.parabolicSubjet1Closure Set.univ (Set.Ioc 0 T) v y₀ s₀) :
    0 ≤ b - ν * ‖q‖ + mcfOpUpper q Y := by
  have hneg_sub := isViscositySupersol_iff_neg.mp hv_sup
  rw [neg_zero] at hneg_sub
  have hneg_usc : UpperSemicontinuousOn (Function.uncurry (fun y s ↦ -v y s))
      (Set.univ ×ˢ Set.Ici (0 : ℝ)) := by
    have hfn : Function.uncurry (fun y s ↦ -v y s) = -Function.uncurry v := by ext ⟨y, s⟩; rfl
    rw [hfn]
    exact upperSemicontinuousOn_neg_iff.mpr hv_lsc
  have hneg_env : ∀ x, ∀ t ≥ 0, timeUscEnv (fun y s ↦ -v y s) x t = -v x t := fun x t ht ↦ by
    rw [timeUscEnv_neg, hv_env x t ht]
  have hle := subsol_of_mem_parabolicSuperjet1Closure_aux hLsc hneg_sub hneg_usc hneg_env
    hψ_cont.neg hs₀ (by simpa only [Pi.neg_apply, neg_lt_neg_iff] using hobs)
    (TauCeti.PDE.mem_parabolicSubjet1Closure_iff_neg.mp hjet)
  rw [norm_neg, mcfOpLower_neg] at hle
  linarith

/-- Parabolic subjet closure inequality at a point strictly below the upper obstacle (`def:vis`
part 2). -/
theorem supersol_of_mem_parabolicSubjet1Closure {d : ℕ} (hd : 1 ≤ d) {ν T : ℝ}
    {ψMinus ψPlus u0 : EuclideanSpace ℝ (Fin d) → ℝ}
    {v : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hv_sup : IsViscositySupersol ν ψMinus ψPlus u0 0 v)
    (hv_lsc : LowerSemicontinuousOn (Function.uncurry v) (Set.univ ×ˢ Set.Ici (0 : ℝ)))
    (hv_env : ∀ x, ∀ t ≥ 0, timeLscEnv v x t = v x t)
    (hψ_cont : Continuous ψPlus)
    {y₀ : EuclideanSpace ℝ (Fin d)} {s₀ b : ℝ}
    {q : EuclideanSpace ℝ (Fin d)} {Y : Matrix (Fin d) (Fin d) ℝ}
    (hs₀ : s₀ ∈ Set.Ioo 0 T) (hobs : v y₀ s₀ < ψPlus y₀)
    (hjet : (b, q, Y) ∈ TauCeti.PDE.parabolicSubjet1Closure Set.univ (Set.Ioc 0 T) v y₀ s₀) :
    0 ≤ b - ν * ‖q‖ + mcfOpUpper q Y :=
  supersol_of_mem_parabolicSubjet1Closure_aux (lowerSemicontinuous_mcfOpLower hd)
    hv_sup hv_lsc hv_env hψ_cont hs₀ hobs hjet

end Papers.arxiv_2403_00358
