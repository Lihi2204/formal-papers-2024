module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saee A. Joshi, Vinayak M. Sholapurkar,
   "Completely hyperexpansive operators with finite rank defect operator and de Branges-Rovnyak
   spaces", arXiv:2405.14694v1, https://arxiv.org/abs/2405.14694v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_14694.DeBrangesRovnyak

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Sarason's Range and Inner-Product Characterization of $\mathcal{H}(b)$

Formalizes Sarason's range characterization $f \in \mathcal{H}(b) \iff T_{\overline{b}} f \in
T_{\overline{a}} H^2$ and inner product identity $\langle f, g \rangle_b = \langle f, g
\rangle_{H^2} + \langle f^+, g^+ \rangle_{H^2}$ for a Pythagorean pair $(b, a)$, following
Section 1 of Joshi and Sholapurkar (`arXiv:2405.14694`).

## Main declarations

* `Papers.«arxiv-2405.14694».mem_deBrangesRovnyakSpace_iff_exists_mate`: Sarason's range
  characterization $f \in \mathcal{H}(b) \iff \exists! f^+ \in H^2,\, T_{\overline{b}} f =
  T_{\overline{a}} f^+$.
* `Papers.«arxiv-2405.14694».inner_deBrangesRovnyakSpace_eq_add_mate`: Sarason's inner product
  formula $\langle f, g \rangle_b = \langle f, g \rangle_{H^2} + \langle f^+, g^+ \rangle_{H^2}$.

## Source correspondence

* `CH_operators_and_deBR_spaces.tex` (Section 1, lines 237–238):
  - Sarason's characterization $f \in \mathcal{H}(b) \iff T_{\overline{b}} f \in
    T_{\overline{a}} H^2$: `mem_deBrangesRovnyakSpace_iff_exists_mate`,
    `inner_deBrangesRovnyakSpace_eq_add_mate`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Submodule Topology
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2405_14694

private abbrev μTSarason : Measure UnitAddCircle := AddCircle.haarAddCircle (T := 1)
private abbrev L2TSarason := Lp ℂ 2 μTSarason
private abbrev LinfTSarason := Lp ℂ ∞ μTSarason
private abbrev H2Sarason := TauCeti.HardySpace
private abbrev HInftySarason := TauCeti.hardyMultiplierAlgebra

section SarasonCharacterization

private lemma star_mul_add_star_mul_eq_one {b a : HInftySarason} (ha : IsPythagoreanMate b a) :
    star (a : LinfTSarason) * (a : LinfTSarason) +
      star (b : LinfTSarason) * (b : LinfTSarason) = 1 := by
  rcases ha with ⟨_, _, _, hae⟩; apply Lp.ext
  filter_upwards
    [Lp.coeFn_add (star (a : LinfTSarason) * (a : LinfTSarason))
        (star (b : LinfTSarason) * (b : LinfTSarason)),
      Lp.coeFn_mul (star (a : LinfTSarason)) (a : LinfTSarason),
      Lp.coeFn_mul (star (b : LinfTSarason)) (b : LinfTSarason),
      Lp.coeFn_star (a : LinfTSarason), Lp.coeFn_star (b : LinfTSarason),
      (Lp.coeFn_one : (1 : LinfTSarason) =ᵐ[μTSarason] 1), hae]
    with t hadd hma hmb hsa hsb h1 ht
  rw [hadd, Pi.add_apply, hma, hmb, Pi.mul_apply, Pi.mul_apply, hsa, hsb, Pi.star_apply,
    Pi.star_apply, h1, Pi.one_apply, RCLike.star_def, Complex.conj_mul', Complex.conj_mul']
  exact_mod_cast ht

private lemma mul_op_comp_mul_op (φ ψ : LinfTSarason) (x : L2TSarason) :
    Lp.multiplicationOperator φ (Lp.multiplicationOperator ψ x) =
      Lp.multiplicationOperator (φ * ψ) x := by
  rw [← ContinuousLinearMap.comp_apply, Lp.multiplicationOperator_comp_multiplicationOperator]

private lemma mul_op_one (x : L2TSarason) :
    Lp.multiplicationOperator (1 : LinfTSarason) x = x := by
  rw [← map_one (algebraMap ℂ LinfTSarason), Lp.multiplicationOperator_algebraMap, one_smul]; rfl

private lemma starProjection_eq_self_of_mem {G : Type*} [NormedAddCommGroup G]
    [InnerProductSpace ℂ G] (K : Submodule ℂ G) [K.HasOrthogonalProjection]
    {x : G} (hx : x ∈ K) : K.starProjection x = x := by
  have hs := Submodule.starProjection_add_starProjection_orthogonal (K := K) x
  have horth : ⟪Kᗮ.starProjection x, x⟫_ℂ = 0 :=
    inner_eq_zero_symm.mp
      ((Submodule.mem_orthogonal _ _).mp (Submodule.starProjection_apply_mem Kᗮ x) x hx)
  have horth2 : ⟪Kᗮ.starProjection x, K.starProjection x⟫_ℂ = 0 :=
    inner_eq_zero_symm.mp
      ((Submodule.mem_orthogonal _ _).mp (Submodule.starProjection_apply_mem Kᗮ x) _
        (Submodule.starProjection_apply_mem K x))
  have hnorm : ‖Kᗮ.starProjection x‖ ^ 2 = 0 := by
    have h1 : ⟪Kᗮ.starProjection x, K.starProjection x + Kᗮ.starProjection x⟫_ℂ = 0 := by
      rw [hs]; exact horth
    rw [inner_add_right, horth2, zero_add, inner_self_eq_norm_sq_to_K,
      ← RCLike.ofReal_pow, RCLike.ofReal_eq_zero] at h1
    exact h1
  have hzero : Kᗮ.starProjection x = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
  rwa [hzero, add_zero] at hs

private noncomputable def sarasonAuxOp (b a : HInftySarason) :
    H2Sarason →L[ℂ] WithLp 2 (H2Sarason × ↥TauCeti.hardySubmoduleᗮ) :=
  LinearMap.mkContinuous
    ({ toFun := fun u ↦ WithLp.toLp 2
        (TauCeti.toeplitz (a : _) u,
          TauCeti.hardySubmoduleᗮ.orthogonalProjectionOnto
            (Lp.multiplicationOperator (star (b : LinfTSarason)) (u : L2TSarason)))
       map_add' := fun u v ↦ by
         apply (WithLp.equiv 2 (H2Sarason × ↥TauCeti.hardySubmoduleᗮ)).injective
         ext <;> simp [map_add]
       map_smul' := fun c u ↦ by
         apply (WithLp.equiv 2 (H2Sarason × ↥TauCeti.hardySubmoduleᗮ)).injective
         ext <;> simp [map_smul] } :
      H2Sarason →ₗ[ℂ] WithLp 2 (H2Sarason × ↥TauCeti.hardySubmoduleᗮ))
    (‖(a : LinfTSarason)‖ + ‖(b : LinfTSarason)‖) fun u ↦ by
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      rw [WithLp.prod_norm_sq_eq_of_L2]
      change ‖TauCeti.toeplitz (a : _) u‖ ^ 2 +
        ‖TauCeti.hardySubmoduleᗮ.orthogonalProjectionOnto
          (Lp.multiplicationOperator (star (b : LinfTSarason)) (u : L2TSarason))‖ ^ 2 ≤ _
      have ha_le : ‖TauCeti.toeplitz (a : _) u‖ ≤ ‖(a : LinfTSarason)‖ * ‖u‖ := by
        simpa [TauCeti.norm_toeplitz] using
          ContinuousLinearMap.le_opNorm (TauCeti.toeplitz (a : _)) u
      have hb_le : ‖TauCeti.hardySubmoduleᗮ.orthogonalProjectionOnto
          (Lp.multiplicationOperator (star (b : LinfTSarason)) (u : L2TSarason))‖ ≤
          ‖(b : LinfTSarason)‖ * ‖u‖ := by
        calc _ ≤ ‖Lp.multiplicationOperator (star (b : LinfTSarason)) (u : L2TSarason)‖ :=
              Submodule.norm_orthogonalProjectionOnto_apply_le _ _
          _ ≤ ‖(Lp.multiplicationOperator (star (b : LinfTSarason)) :
                L2TSarason →L[ℂ] L2TSarason)‖ * ‖(u : L2TSarason)‖ :=
              ContinuousLinearMap.le_opNorm
                (Lp.multiplicationOperator (star (b : LinfTSarason)) :
                  L2TSarason →L[ℂ] L2TSarason) (u : L2TSarason)
          _ ≤ ‖star (b : LinfTSarason)‖ * ‖u‖ :=
              mul_le_mul_of_nonneg_right
                (Lp.norm_multiplicationOperator_le (star (b : LinfTSarason))) (norm_nonneg _)
          _ = ‖(b : LinfTSarason)‖ * ‖u‖ := by rw [norm_star]
      nlinarith [norm_nonneg (TauCeti.toeplitz (a : _) u),
        norm_nonneg (TauCeti.hardySubmoduleᗮ.orthogonalProjectionOnto
          (Lp.multiplicationOperator (star (b : LinfTSarason)) (u : L2TSarason))),
        norm_nonneg (a : LinfTSarason), norm_nonneg (b : LinfTSarason), norm_nonneg u]

private lemma norm_sarasonAuxOp_eq_norm_defectSqrtOp {b a : HInftySarason}
    (hb : ‖(b : LinfTSarason)‖ ≤ 1) (ha : IsPythagoreanMate b a) (u : H2Sarason) :
    ‖sarasonAuxOp b a u‖ = ‖defectSqrtOp b u‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have haux : ‖sarasonAuxOp b a u‖ ^ 2 =
      ‖TauCeti.toeplitz (a : _) u‖ ^ 2 +
        ‖TauCeti.hardySubmoduleᗮ.orthogonalProjectionOnto
          (Lp.multiplicationOperator (star (b : LinfTSarason)) (u : L2TSarason))‖ ^ 2 :=
    WithLp.prod_norm_sq_eq_of_L2 (sarasonAuxOp b a u)
  rw [haux]
  have horth_split :
      ‖Lp.multiplicationOperator (star (b : LinfTSarason)) (u : L2TSarason)‖ ^ 2 =
        ‖ContinuousLinearMap.adjoint (TauCeti.toeplitz (b : _)) u‖ ^ 2 +
          ‖TauCeti.hardySubmoduleᗮ.orthogonalProjectionOnto
            (Lp.multiplicationOperator (star (b : LinfTSarason)) (u : L2TSarason))‖ ^ 2 := by
    set w : L2TSarason := Lp.multiplicationOperator (star (b : LinfTSarason)) (u : L2TSarason)
    have horth : inner ℂ (TauCeti.hardySubmodule.starProjection w)
        (TauCeti.hardySubmoduleᗮ.starProjection w) = 0 :=
      (Submodule.mem_orthogonal _ _).mp
        (Submodule.starProjection_apply_mem TauCeti.hardySubmoduleᗮ w) _
        (Submodule.starProjection_apply_mem TauCeti.hardySubmodule w)
    have hpyth := norm_add_sq (𝕜 := ℂ) (TauCeti.hardySubmodule.starProjection w)
      (TauCeti.hardySubmoduleᗮ.starProjection w)
    rw [Submodule.starProjection_add_starProjection_orthogonal (K := TauCeti.hardySubmodule) w,
      horth, map_zero, mul_zero, add_zero,
      ← Submodule.coe_orthogonalProjectionOnto_apply TauCeti.hardySubmodule w,
      ← Submodule.coe_orthogonalProjectionOnto_apply TauCeti.hardySubmoduleᗮ w,
      Submodule.norm_coe, Submodule.norm_coe] at hpyth
    have hproj : TauCeti.hardySubmodule.orthogonalProjectionOnto w =
        ContinuousLinearMap.adjoint (TauCeti.toeplitz (b : _)) u := by
      rw [TauCeti.adjoint_toeplitz, TauCeti.toeplitz_apply]; rfl
    rw [hproj] at hpyth; linarith
  have hsum_ab : ‖TauCeti.toeplitz (a : _) u‖ ^ 2 +
      ‖Lp.multiplicationOperator (star (b : LinfTSarason)) (u : L2TSarason)‖ ^ 2 = ‖u‖ ^ 2 := by
    have hsq : RCLike.ofReal (‖TauCeti.toeplitz (a : _) u‖ ^ 2 +
        ‖Lp.multiplicationOperator (star (b : LinfTSarason)) (u : L2TSarason)‖ ^ 2) =
        (RCLike.ofReal (‖u‖ ^ 2) : ℂ) := by
      rw [RCLike.ofReal_add, RCLike.ofReal_pow, RCLike.ofReal_pow, RCLike.ofReal_pow,
        ← inner_self_eq_norm_sq_to_K, ← inner_self_eq_norm_sq_to_K,
        ← inner_self_eq_norm_sq_to_K]
      change ⟪(TauCeti.toeplitz (a : _) u : L2TSarason),
          (TauCeti.toeplitz (a : _) u : L2TSarason)⟫_ℂ +
        ⟪Lp.multiplicationOperator (star (b : LinfTSarason)) (u : L2TSarason),
          Lp.multiplicationOperator (star (b : LinfTSarason)) (u : L2TSarason)⟫_ℂ =
        ⟪(u : L2TSarason), (u : L2TSarason)⟫_ℂ
      rw [TauCeti.coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra a.property,
        ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.adjoint_inner_right,
        Lp.adjoint_multiplicationOperator, Lp.adjoint_multiplicationOperator, star_star,
        mul_op_comp_mul_op, mul_op_comp_mul_op, ← inner_add_right, ← add_apply,
        ← Lp.multiplicationOperator_add, mul_comm (b : LinfTSarason),
        star_mul_add_star_mul_eq_one ha, mul_op_one]
    exact RCLike.ofReal_injective hsq
  have hD_sq : ‖defectSqrtOp b u‖ ^ 2 =
      ‖u‖ ^ 2 - ‖ContinuousLinearMap.adjoint (TauCeti.toeplitz (b : _)) u‖ ^ 2 := by
    have hsq : RCLike.ofReal (‖defectSqrtOp b u‖ ^ 2) =
        (RCLike.ofReal (‖u‖ ^ 2 -
          ‖ContinuousLinearMap.adjoint (TauCeti.toeplitz (b : _)) u‖ ^ 2) : ℂ) := by
      rw [RCLike.ofReal_pow, ← inner_self_eq_norm_sq_to_K,
        (nonneg_defectSqrtOp b).isSelfAdjoint.isSymmetric.apply_clm u (defectSqrtOp b u),
        defectSqrtOp_defectSqrtOp_apply b hb u, defectContractionOp_def,
        sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
        inner_sub_right, ← ContinuousLinearMap.adjoint_inner_left,
        inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
        ← RCLike.ofReal_pow, ← RCLike.ofReal_pow, ← RCLike.ofReal_sub]
    exact RCLike.ofReal_injective hsq
  linarith

private lemma mul_star_mem_hardySubmodule_orthogonal {c : HInftySarason} {k : L2TSarason}
    (hk : k ∈ TauCeti.hardySubmoduleᗮ) :
    Lp.multiplicationOperator (star (c : LinfTSarason)) k ∈ TauCeti.hardySubmoduleᗮ := by
  rw [Submodule.mem_orthogonal] at hk ⊢; intro u hu
  have hinner : ⟪u, Lp.multiplicationOperator (star (c : LinfTSarason)) k⟫_ℂ =
      ⟪(TauCeti.toeplitz (c : _) (⟨u, hu⟩ : H2Sarason) : L2TSarason), k⟫_ℂ := by
    rw [TauCeti.coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra c.property,
      ← ContinuousLinearMap.adjoint_inner_right, Lp.adjoint_multiplicationOperator]
  rw [hinner]; exact hk _ (TauCeti.toeplitz (c : _) (⟨u, hu⟩ : H2Sarason)).property

private lemma sarason_pair_mem_orthogonal_iff {b a : HInftySarason} (f fPlus : H2Sarason) :
    ContinuousLinearMap.adjoint (TauCeti.toeplitz (b : _)) f =
      ContinuousLinearMap.adjoint (TauCeti.toeplitz (a : _)) fPlus ↔
      Lp.multiplicationOperator (star (b : LinfTSarason)) (f : L2TSarason) -
        Lp.multiplicationOperator (star (a : LinfTSarason)) (fPlus : L2TSarason) ∈
        TauCeti.hardySubmoduleᗮ := by
  rw [← Submodule.orthogonalProjectionOnto_eq_zero_iff, map_sub, sub_eq_zero,
    TauCeti.adjoint_toeplitz, TauCeti.adjoint_toeplitz,
    TauCeti.toeplitz_apply, TauCeti.toeplitz_apply]; rfl

private noncomputable def sarasonPairVec {b a : HInftySarason} {f fPlus : H2Sarason}
    (h : ContinuousLinearMap.adjoint (TauCeti.toeplitz (b : _)) f =
      ContinuousLinearMap.adjoint (TauCeti.toeplitz (a : _)) fPlus) :
    WithLp 2 (H2Sarason × ↥TauCeti.hardySubmoduleᗮ) :=
  WithLp.toLp 2
    (TauCeti.toeplitz (a : _) f + TauCeti.toeplitz (b : _) fPlus,
      ⟨Lp.multiplicationOperator (star (b : LinfTSarason)) (f : L2TSarason) -
          Lp.multiplicationOperator (star (a : LinfTSarason)) (fPlus : L2TSarason),
        (sarason_pair_mem_orthogonal_iff f fPlus).mp h⟩)

private lemma inner_sarasonAuxOp_sarasonPairVec {b a : HInftySarason}
    (ha : IsPythagoreanMate b a) {f fPlus : H2Sarason}
    (h : ContinuousLinearMap.adjoint (TauCeti.toeplitz (b : _)) f =
      ContinuousLinearMap.adjoint (TauCeti.toeplitz (a : _)) fPlus) (u : H2Sarason) :
    ⟪sarasonAuxOp b a u, sarasonPairVec h⟫_ℂ = ⟪u, f⟫_ℂ := by
  rw [WithLp.prod_inner_apply]
  let y2 : ↥TauCeti.hardySubmoduleᗮ :=
    ⟨Lp.multiplicationOperator (star (b : LinfTSarason)) (f : L2TSarason) -
        Lp.multiplicationOperator (star (a : LinfTSarason)) (fPlus : L2TSarason),
      (sarason_pair_mem_orthogonal_iff f fPlus).mp h⟩
  change ⟪TauCeti.toeplitz (a : _) u,
      TauCeti.toeplitz (a : _) f + TauCeti.toeplitz (b : _) fPlus⟫_ℂ +
    ⟪TauCeti.hardySubmoduleᗮ.orthogonalProjectionOnto
      (Lp.multiplicationOperator (star (b : LinfTSarason)) (u : L2TSarason)), y2⟫_ℂ =
    ⟪u, f⟫_ℂ
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right y2 _]
  change ⟪(TauCeti.toeplitz (a : _) u : L2TSarason),
      ((TauCeti.toeplitz (a : _) f + TauCeti.toeplitz (b : _) fPlus : H2Sarason) : L2TSarason)⟫_ℂ +
    ⟪Lp.multiplicationOperator (star (b : LinfTSarason)) (u : L2TSarason),
      Lp.multiplicationOperator (star (b : LinfTSarason)) (f : L2TSarason) -
        Lp.multiplicationOperator (star (a : LinfTSarason)) (fPlus : L2TSarason)⟫_ℂ =
    ⟪(u : L2TSarason), (f : L2TSarason)⟫_ℂ
  have hop : Lp.multiplicationOperator
      (star (a : LinfTSarason) * (a : LinfTSarason)) (f : L2TSarason) +
      Lp.multiplicationOperator (star (a : LinfTSarason) * (b : LinfTSarason))
        (fPlus : L2TSarason) +
      (Lp.multiplicationOperator ((b : LinfTSarason) * star (b : LinfTSarason)) (f : L2TSarason) -
        Lp.multiplicationOperator ((b : LinfTSarason) * star (a : LinfTSarason))
          (fPlus : L2TSarason)) = (f : L2TSarason) := by
    have h1 : star (a : LinfTSarason) * (a : LinfTSarason) +
        (b : LinfTSarason) * star (b : LinfTSarason) = 1 := by
      rw [mul_comm (b : LinfTSarason)]; exact star_mul_add_star_mul_eq_one ha
    have hcomm : Lp.multiplicationOperator (star (a : LinfTSarason) * (b : LinfTSarason))
        (fPlus : L2TSarason) =
        Lp.multiplicationOperator ((b : LinfTSarason) * star (a : LinfTSarason))
          (fPlus : L2TSarason) := by
      rw [mul_comm (star (a : LinfTSarason))]
    rw [hcomm, ← add_sub_assoc, add_right_comm, add_sub_cancel_right,
      ← add_apply
        (Lp.multiplicationOperator (star (a : LinfTSarason) * (a : LinfTSarason)))
        (Lp.multiplicationOperator ((b : LinfTSarason) * star (b : LinfTSarason))),
      ← Lp.multiplicationOperator_add, h1, mul_op_one]
  rw [Submodule.coe_add, TauCeti.coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra a.property,
    TauCeti.coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra a.property,
    TauCeti.coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra b.property,
    ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.adjoint_inner_right,
    Lp.adjoint_multiplicationOperator, Lp.adjoint_multiplicationOperator, star_star,
    map_add, map_sub, mul_op_comp_mul_op, mul_op_comp_mul_op,
    mul_op_comp_mul_op, mul_op_comp_mul_op, ← inner_add_right, hop]

private lemma inner_mul_op_left (φ : LinfTSarason) (x y : L2TSarason) :
    ⟪Lp.multiplicationOperator φ x, y⟫_ℂ = ⟪x, Lp.multiplicationOperator (star φ) y⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_right, Lp.adjoint_multiplicationOperator]

private lemma inner_sarasonPairVec {b a : HInftySarason} (ha : IsPythagoreanMate b a)
    {f fPlus g gPlus : H2Sarason}
    (hf : ContinuousLinearMap.adjoint (TauCeti.toeplitz (b : _)) f =
      ContinuousLinearMap.adjoint (TauCeti.toeplitz (a : _)) fPlus)
    (hg : ContinuousLinearMap.adjoint (TauCeti.toeplitz (b : _)) g =
      ContinuousLinearMap.adjoint (TauCeti.toeplitz (a : _)) gPlus) :
    ⟪sarasonPairVec hf, sarasonPairVec hg⟫_ℂ = ⟪f, g⟫_ℂ + ⟪fPlus, gPlus⟫_ℂ := by
  rw [WithLp.prod_inner_apply]
  change ⟪((TauCeti.toeplitz (a : _) f + TauCeti.toeplitz (b : _) fPlus : H2Sarason) : L2TSarason),
      ((TauCeti.toeplitz (a : _) g + TauCeti.toeplitz (b : _) gPlus : H2Sarason) : L2TSarason)⟫_ℂ +
    ⟪Lp.multiplicationOperator (star (b : LinfTSarason)) (f : L2TSarason) -
        Lp.multiplicationOperator (star (a : LinfTSarason)) (fPlus : L2TSarason),
      Lp.multiplicationOperator (star (b : LinfTSarason)) (g : L2TSarason) -
        Lp.multiplicationOperator (star (a : LinfTSarason)) (gPlus : L2TSarason)⟫_ℂ =
    ⟪(f : L2TSarason), (g : L2TSarason)⟫_ℂ + ⟪(fPlus : L2TSarason), (gPlus : L2TSarason)⟫_ℂ
  rw [Submodule.coe_add, Submodule.coe_add,
    TauCeti.coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra a.property,
    TauCeti.coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra b.property,
    TauCeti.coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra a.property,
    TauCeti.coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra b.property,
    inner_add_left, inner_add_right, inner_add_right,
    inner_sub_left, inner_sub_right, inner_sub_right]
  simp only [inner_mul_op_left, star_star, mul_op_comp_mul_op]
  have h1 :
      ⟪(f : L2TSarason),
        Lp.multiplicationOperator (star (a : LinfTSarason) * (a : LinfTSarason))
          (g : L2TSarason)⟫_ℂ +
      ⟪(f : L2TSarason),
        Lp.multiplicationOperator ((b : LinfTSarason) * star (b : LinfTSarason))
          (g : L2TSarason)⟫_ℂ =
      ⟪(f : L2TSarason), (g : L2TSarason)⟫_ℂ := by
    rw [← inner_add_right, ← add_apply, ← Lp.multiplicationOperator_add,
      mul_comm (b : LinfTSarason), star_mul_add_star_mul_eq_one ha, mul_op_one]
  have h2 :
      ⟪(fPlus : L2TSarason),
        Lp.multiplicationOperator (star (b : LinfTSarason) * (b : LinfTSarason))
          (gPlus : L2TSarason)⟫_ℂ +
      ⟪(fPlus : L2TSarason),
        Lp.multiplicationOperator ((a : LinfTSarason) * star (a : LinfTSarason))
          (gPlus : L2TSarason)⟫_ℂ =
      ⟪(fPlus : L2TSarason), (gPlus : L2TSarason)⟫_ℂ := by
    rw [← inner_add_right, ← add_apply, ← Lp.multiplicationOperator_add,
      mul_comm (a : LinfTSarason), add_comm, star_mul_add_star_mul_eq_one ha, mul_op_one]
  have hc1 : Lp.multiplicationOperator (star (a : LinfTSarason) * (b : LinfTSarason))
      (gPlus : L2TSarason) =
      Lp.multiplicationOperator ((b : LinfTSarason) * star (a : LinfTSarason))
        (gPlus : L2TSarason) := by
    rw [mul_comm (star (a : LinfTSarason))]
  have hc2 : Lp.multiplicationOperator (star (b : LinfTSarason) * (a : LinfTSarason))
      (g : L2TSarason) =
      Lp.multiplicationOperator ((a : LinfTSarason) * star (b : LinfTSarason))
        (g : L2TSarason) := by
    rw [mul_comm (star (b : LinfTSarason))]
  rw [hc1, hc2]; linear_combination h1 + h2

private lemma sarason_elim_id {b a : HInftySarason} (ha : IsPythagoreanMate b a)
    (x y : L2TSarason) :
    Lp.multiplicationOperator (star (b : LinfTSarason))
        (Lp.multiplicationOperator (star (a : LinfTSarason)) x +
          Lp.multiplicationOperator (b : LinfTSarason) y) -
      Lp.multiplicationOperator (star (a : LinfTSarason))
        (Lp.multiplicationOperator (star (b : LinfTSarason)) x -
          Lp.multiplicationOperator (a : LinfTSarason) y) =
      y := by
  simp only [map_add, map_sub, mul_op_comp_mul_op]
  rw [mul_comm (star (b : LinfTSarason)) (star (a : LinfTSarason))]
  calc Lp.multiplicationOperator (star (a : LinfTSarason) * star (b : LinfTSarason)) x +
        Lp.multiplicationOperator (star (b : LinfTSarason) * (b : LinfTSarason)) y -
        (Lp.multiplicationOperator (star (a : LinfTSarason) * star (b : LinfTSarason)) x -
          Lp.multiplicationOperator (star (a : LinfTSarason) * (a : LinfTSarason)) y)
      = Lp.multiplicationOperator (star (a : LinfTSarason) * (a : LinfTSarason)) y +
          Lp.multiplicationOperator (star (b : LinfTSarason) * (b : LinfTSarason)) y := by abel
    _ = ((Lp.multiplicationOperator (star (a : LinfTSarason) * (a : LinfTSarason)) +
          Lp.multiplicationOperator (star (b : LinfTSarason) * (b : LinfTSarason)) :
          L2TSarason →L[ℂ] L2TSarason)) y := rfl
    _ = y := by rw [← Lp.multiplicationOperator_add, star_mul_add_star_mul_eq_one ha, mul_op_one]

private lemma sarasonPairVec_mem_closure_range {b a : HInftySarason}
    (ha : IsPythagoreanMate b a) {f fPlus : H2Sarason}
    (h : ContinuousLinearMap.adjoint (TauCeti.toeplitz (b : _)) f =
      ContinuousLinearMap.adjoint (TauCeti.toeplitz (a : _)) fPlus) :
    sarasonPairVec h ∈ (sarasonAuxOp b a).range.topologicalClosure := by
  rw [← Submodule.orthogonal_orthogonal_eq_closure, Submodule.mem_orthogonal]; intro z hz
  have hz_orth (u : H2Sarason) : ⟪sarasonAuxOp b a u, z⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal _ _).mp hz _ ⟨u, rfl⟩
  obtain ⟨z₁, hz₁⟩ : ∃ z₁ : H2Sarason, z₁ = (WithLp.ofLp z).1 := ⟨_, rfl⟩
  obtain ⟨z₂, hz₂⟩ : ∃ z₂ : ↥TauCeti.hardySubmoduleᗮ, z₂ = (WithLp.ofLp z).2 := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : L2TSarason, w = Lp.multiplicationOperator (star (a : LinfTSarason))
      (z₁ : L2TSarason) + Lp.multiplicationOperator (b : LinfTSarason) (z₂ : L2TSarason) :=
    ⟨_, rfl⟩
  have hw_orth : w ∈ TauCeti.hardySubmoduleᗮ := by
    rw [Submodule.mem_orthogonal]; intro u hu
    have h0 := hz_orth (⟨u, hu⟩ : H2Sarason); rw [WithLp.prod_inner_apply] at h0
    change ⟪TauCeti.toeplitz (a : _) (⟨u, hu⟩ : H2Sarason), (WithLp.ofLp z).1⟫_ℂ +
      ⟪TauCeti.hardySubmoduleᗮ.orthogonalProjectionOnto
        (Lp.multiplicationOperator (star (b : LinfTSarason)) u), (WithLp.ofLp z).2⟫_ℂ = 0 at h0
    rw [← hz₁, ← hz₂, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right z₂ _] at h0
    have h1' : ⟪(TauCeti.toeplitz (a : _) (⟨u, hu⟩ : H2Sarason) : L2TSarason),
        (z₁ : L2TSarason)⟫_ℂ =
        ⟪u, Lp.multiplicationOperator (star (a : LinfTSarason)) (z₁ : L2TSarason)⟫_ℂ := by
      rw [TauCeti.coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra a.property,
        ← ContinuousLinearMap.adjoint_inner_right, Lp.adjoint_multiplicationOperator]
    have h2' : ⟪Lp.multiplicationOperator (star (b : LinfTSarason)) u, (z₂ : L2TSarason)⟫_ℂ =
        ⟪u, Lp.multiplicationOperator (b : LinfTSarason) (z₂ : L2TSarason)⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_right, Lp.adjoint_multiplicationOperator, star_star]
    rw [hw, inner_add_right, ← h1', ← h2']; exact h0
  obtain ⟨q, hq⟩ : ∃ q : L2TSarason, q = Lp.multiplicationOperator (star (b : LinfTSarason))
      (z₁ : L2TSarason) - Lp.multiplicationOperator (a : LinfTSarason) (z₂ : L2TSarason) :=
    ⟨_, rfl⟩
  obtain ⟨qPlus, hqPlus⟩ : ∃ qPlus : H2Sarason,
      qPlus = TauCeti.hardySubmodule.orthogonalProjectionOnto q := ⟨_, rfl⟩
  obtain ⟨qMinus, hqMinus⟩ : ∃ qMinus : L2TSarason,
      qMinus = TauCeti.hardySubmoduleᗮ.starProjection q := ⟨_, rfl⟩
  have hq_split : (qPlus : L2TSarason) + qMinus = q := by
    rw [hqPlus, hqMinus, Submodule.coe_orthogonalProjectionOnto_apply]
    exact Submodule.starProjection_add_starProjection_orthogonal (K := TauCeti.hardySubmodule) q
  have haq_rel : Lp.multiplicationOperator (star (a : LinfTSarason)) (qPlus : L2TSarason) =
      Lp.multiplicationOperator (star (b : LinfTSarason)) w -
        Lp.multiplicationOperator (star (a : LinfTSarason)) qMinus - (z₂ : L2TSarason) := by
    have h1 : Lp.multiplicationOperator (star (a : LinfTSarason)) ((qPlus : L2TSarason) + qMinus) =
        Lp.multiplicationOperator (star (a : LinfTSarason)) q := by rw [hq_split]
    have h2 : Lp.multiplicationOperator (star (b : LinfTSarason)) w -
        Lp.multiplicationOperator (star (a : LinfTSarason)) q = (z₂ : L2TSarason) := by
      rw [hw, hq]; exact sarason_elim_id ha (z₁ : L2TSarason) (z₂ : L2TSarason)
    calc Lp.multiplicationOperator (star (a : LinfTSarason)) (qPlus : L2TSarason)
        = Lp.multiplicationOperator (star (a : LinfTSarason)) ((qPlus : L2TSarason) + qMinus) -
            Lp.multiplicationOperator (star (a : LinfTSarason)) qMinus := by rw [map_add]; abel
      _ = Lp.multiplicationOperator (star (a : LinfTSarason)) q -
            Lp.multiplicationOperator (star (a : LinfTSarason)) qMinus := by rw [h1]
      _ = Lp.multiplicationOperator (star (b : LinfTSarason)) w -
            Lp.multiplicationOperator (star (a : LinfTSarason)) qMinus - (z₂ : L2TSarason) := by
          rw [← h2]; abel
  have haqPlus_orth : Lp.multiplicationOperator (star (a : LinfTSarason)) (qPlus : L2TSarason) ∈
      TauCeti.hardySubmoduleᗮ := by
    rw [haq_rel]
    exact TauCeti.hardySubmoduleᗮ.sub_mem
      (TauCeti.hardySubmoduleᗮ.sub_mem (mul_star_mem_hardySubmodule_orthogonal hw_orth)
        (mul_star_mem_hardySubmodule_orthogonal
          (hqMinus ▸ Submodule.starProjection_apply_mem TauCeti.hardySubmoduleᗮ q))) z₂.2
  have hqPlus_zero : qPlus = 0 := by
    apply adjoint_toeplitz_injective_of_isOuterHardy ha.1; rw [map_zero]
    refine ext_inner_left ℂ fun u ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right, inner_zero_right]
    change ⟪(TauCeti.toeplitz (a : _) u : L2TSarason), (qPlus : L2TSarason)⟫_ℂ = 0
    rw [TauCeti.coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra a.property,
      ← ContinuousLinearMap.adjoint_inner_right, Lp.adjoint_multiplicationOperator]
    exact (Submodule.mem_orthogonal _ _).mp haqPlus_orth (u : L2TSarason) u.2
  have hq_orth : q ∈ TauCeti.hardySubmoduleᗮ := by
    rw [← hq_split, hqPlus_zero, Submodule.coe_zero, zero_add, hqMinus]
    exact Submodule.starProjection_apply_mem TauCeti.hardySubmoduleᗮ q
  rw [WithLp.prod_inner_apply]
  change ⟪((WithLp.ofLp z).1 : L2TSarason),
      ((TauCeti.toeplitz (a : _) f + TauCeti.toeplitz (b : _) fPlus : H2Sarason) : L2TSarason)⟫_ℂ +
    ⟪((WithLp.ofLp z).2 : L2TSarason),
      Lp.multiplicationOperator (star (b : LinfTSarason)) (f : L2TSarason) -
        Lp.multiplicationOperator (star (a : LinfTSarason)) (fPlus : L2TSarason)⟫_ℂ = 0
  rw [← hz₁, ← hz₂]
  have hinner_eq :
      ⟪(z₁ : L2TSarason),
        ((TauCeti.toeplitz (a : _) f +
          TauCeti.toeplitz (b : _) fPlus : H2Sarason) : L2TSarason)⟫_ℂ +
    ⟪(z₂ : L2TSarason),
      Lp.multiplicationOperator (star (b : LinfTSarason)) (f : L2TSarason) -
        Lp.multiplicationOperator (star (a : LinfTSarason)) (fPlus : L2TSarason)⟫_ℂ =
    ⟪w, (f : L2TSarason)⟫_ℂ + ⟪q, (fPlus : L2TSarason)⟫_ℂ := by
    rw [hw, hq, Submodule.coe_add,
      TauCeti.coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra a.property,
      TauCeti.coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra b.property,
      inner_add_right, inner_sub_right, inner_add_left, inner_sub_left,
      inner_mul_op_left, inner_mul_op_left, inner_mul_op_left, inner_mul_op_left,
      star_star, star_star]
    ring
  rw [hinner_eq,
    inner_eq_zero_symm.mp ((Submodule.mem_orthogonal _ _).mp hw_orth (f : L2TSarason) f.2),
    inner_eq_zero_symm.mp
      ((Submodule.mem_orthogonal _ _).mp hq_orth (fPlus : L2TSarason) fPlus.2),
    add_zero]

/-- **Sarason's range characterization** of `ℋ(b)` for a Pythagorean pair `(b, a)`:
`f ∈ ℋ(b)` if and only if there exists a unique `f^+ ∈ H^2` with
`T_{\overline{b}} f = T_{\overline{a}} f^+`. -/
theorem mem_deBrangesRovnyakSpace_iff_exists_mate {b a : TauCeti.hardyMultiplierAlgebra}
    (hb : ‖(b : MeasureTheory.Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))‖ ≤ 1)
    (ha : IsPythagoreanMate b a) (f : TauCeti.HardySpace) :
    f ∈ LinearMap.range (defectSqrtOp b).toLinearMap ↔
      ∃! fPlus : TauCeti.HardySpace,
        ContinuousLinearMap.adjoint (TauCeti.toeplitz (b : _)) f =
          ContinuousLinearMap.adjoint (TauCeti.toeplitz (a : _)) fPlus := by
  let W := (sarasonAuxOp b a).factorThru (defectSqrtOp b)
  have hnorm : ∀ u : H2Sarason, ‖sarasonAuxOp b a u‖ = ‖defectSqrtOp b u‖ :=
    norm_sarasonAuxOp_eq_norm_defectSqrtOp hb ha
  constructor
  · rintro ⟨w0, rfl⟩
    let K := LinearMap.ker (defectSqrtOp b).toLinearMap
    let w : H2Sarason := Kᗮ.starProjection w0
    have hw_eq : defectSqrtOp b w = defectSqrtOp b w0 := by
      have hs := Submodule.starProjection_add_starProjection_orthogonal (K := K) w0
      have hk : K.starProjection w0 ∈ K := Submodule.starProjection_apply_mem K w0
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hk
      have hmap := congrArg (defectSqrtOp b) hs; rw [map_add, hk, zero_add] at hmap; exact hmap
    let h1 : H2Sarason := (WithLp.ofLp (W w)).1
    let h2 : ↥TauCeti.hardySubmoduleᗮ := (WithLp.ofLp (W w)).2
    have hinner (u : H2Sarason) : ⟪u, defectSqrtOp b w⟫_ℂ =
        ⟪(TauCeti.toeplitz (a : _) u : L2TSarason), (h1 : L2TSarason)⟫_ℂ +
          ⟪Lp.multiplicationOperator (star (b : LinfTSarason)) (u : L2TSarason),
            (h2 : L2TSarason)⟫_ℂ := by
      have hproj : ContinuousLinearMap.adjoint W (W (defectSqrtOp b u)) = defectSqrtOp b u := by
        have h := congrArg (fun T ↦ T (defectSqrtOp b u))
          (ContinuousLinearMap.adjoint_factorThru_comp_factorThru hnorm)
        rw [ContinuousLinearMap.comp_apply] at h
        exact h.trans (starProjection_eq_self_of_mem (defectSqrtOp b).range.topologicalClosure
          ((defectSqrtOp b).range.le_topologicalClosure ⟨u, rfl⟩))
      have hWu : W (defectSqrtOp b u) = sarasonAuxOp b a u :=
        ContinuousLinearMap.factorThru_apply_apply ⟨1, fun x ↦ by rw [one_mul, hnorm x]⟩ u
      rw [← (isSelfAdjoint_defectSqrtOp b).isSymmetric.apply_clm u w, ← hproj,
        ContinuousLinearMap.adjoint_inner_left, hWu, WithLp.prod_inner_apply]
      change ⟪TauCeti.toeplitz (a : _) u, (WithLp.ofLp (W w)).1⟫_ℂ +
        ⟪TauCeti.hardySubmoduleᗮ.orthogonalProjectionOnto
          (Lp.multiplicationOperator (star (b : LinfTSarason)) (u : L2TSarason)),
          (WithLp.ofLp (W w)).2⟫_ℂ = _
      rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right h2 _]; rfl
    let g1 : L2TSarason := Lp.multiplicationOperator (star (a : LinfTSarason)) (h1 : L2TSarason) +
      Lp.multiplicationOperator (b : LinfTSarason) (h2 : L2TSarason)
    let g2 : L2TSarason := -Lp.multiplicationOperator (star (b : LinfTSarason)) (h1 : L2TSarason) +
      Lp.multiplicationOperator (a : LinfTSarason) (h2 : L2TSarason)
    let k1 : L2TSarason := (defectSqrtOp b w : L2TSarason) - g1
    have hk1_orth : k1 ∈ TauCeti.hardySubmoduleᗮ := by
      rw [Submodule.mem_orthogonal]; intro u hu
      have h1' : ⟪(TauCeti.toeplitz (a : _) (⟨u, hu⟩ : H2Sarason) : L2TSarason),
          (h1 : L2TSarason)⟫_ℂ =
          ⟪u, Lp.multiplicationOperator (star (a : LinfTSarason)) (h1 : L2TSarason)⟫_ℂ := by
        rw [TauCeti.coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra a.property,
          ← ContinuousLinearMap.adjoint_inner_right, Lp.adjoint_multiplicationOperator]
      have h2' : ⟪Lp.multiplicationOperator (star (b : LinfTSarason)) u, (h2 : L2TSarason)⟫_ℂ =
          ⟪u, Lp.multiplicationOperator (b : LinfTSarason) (h2 : L2TSarason)⟫_ℂ := by
        rw [← ContinuousLinearMap.adjoint_inner_right, Lp.adjoint_multiplicationOperator, star_star]
      have hu_eq := hinner (⟨u, hu⟩ : H2Sarason); rw [h1', h2', ← inner_add_right] at hu_eq
      change ⟪(u : L2TSarason), (defectSqrtOp b w : L2TSarason) - g1⟫_ℂ = 0
      change ⟪u, (defectSqrtOp b w : L2TSarason)⟫_ℂ = _ at hu_eq
      rw [inner_sub_right, hu_eq, sub_self]
    let fPlus : H2Sarason := -TauCeti.hardySubmodule.orthogonalProjectionOnto g2
    let k2 : L2TSarason := g2 + (fPlus : L2TSarason)
    have hk2_orth : k2 ∈ TauCeti.hardySubmoduleᗮ := by
      have hs := Submodule.starProjection_add_starProjection_orthogonal
        (K := TauCeti.hardySubmodule) g2
      have hk2_eq : k2 = TauCeti.hardySubmoduleᗮ.starProjection g2 := by
        dsimp only [k2, fPlus]
        rw [Submodule.coe_neg, Submodule.coe_orthogonalProjectionOnto_apply, ← sub_eq_add_neg]
        exact sub_eq_of_eq_add' hs.symm
      rw [hk2_eq]; exact Submodule.starProjection_apply_mem TauCeti.hardySubmoduleᗮ g2
    have hrel :
        Lp.multiplicationOperator (star (b : LinfTSarason)) (defectSqrtOp b w : L2TSarason) -
          Lp.multiplicationOperator (star (a : LinfTSarason)) (fPlus : L2TSarason) =
        (h2 : L2TSarason) + Lp.multiplicationOperator (star (b : LinfTSarason)) k1 -
          Lp.multiplicationOperator (star (a : LinfTSarason)) k2 := by
      have h1 : Lp.multiplicationOperator (star (b : LinfTSarason) * (b : LinfTSarason))
          (h2 : L2TSarason) +
          Lp.multiplicationOperator (star (a : LinfTSarason) * (a : LinfTSarason))
            (h2 : L2TSarason) = (h2 : L2TSarason) := by
        rw [← add_apply, ← Lp.multiplicationOperator_add, add_comm,
          star_mul_add_star_mul_eq_one ha, mul_op_one]
      have hrel' :
          Lp.multiplicationOperator (star (b : LinfTSarason)) (defectSqrtOp b w : L2TSarason) -
            Lp.multiplicationOperator (star (a : LinfTSarason)) (fPlus : L2TSarason) -
          (Lp.multiplicationOperator (star (b : LinfTSarason)) k1 -
            Lp.multiplicationOperator (star (a : LinfTSarason)) k2) = (h2 : L2TSarason) := by
        dsimp only [k1, k2, g1, g2]
        simp only [map_sub, map_add, map_neg, mul_op_comp_mul_op]
        rw [mul_comm (star (b : LinfTSarason)) (star (a : LinfTSarason))]
        conv_rhs => rw [← h1]
        abel_nf
      rw [add_sub_assoc]
      exact eq_add_of_sub_eq hrel'
    have hmate : ContinuousLinearMap.adjoint (TauCeti.toeplitz (b : _)) (defectSqrtOp b w) =
        ContinuousLinearMap.adjoint (TauCeti.toeplitz (a : _)) fPlus := by
      rw [sarason_pair_mem_orthogonal_iff, hrel]
      exact TauCeti.hardySubmoduleᗮ.sub_mem
        (TauCeti.hardySubmoduleᗮ.add_mem h2.2 (mul_star_mem_hardySubmodule_orthogonal hk1_orth))
        (mul_star_mem_hardySubmodule_orthogonal hk2_orth)
    simp only [ContinuousLinearMap.coe_coe]; rw [← hw_eq]
    exact ⟨fPlus, hmate, fun g' hg' ↦
      adjoint_toeplitz_injective_of_isOuterHardy ha.1 (hg'.symm.trans hmate)⟩
  · rintro ⟨fPlus, hmate, -⟩
    refine ⟨ContinuousLinearMap.adjoint W (sarasonPairVec hmate), ?_⟩
    refine ext_inner_left ℂ fun u ↦ ?_
    have hWu : W (defectSqrtOp b u) = sarasonAuxOp b a u :=
      ContinuousLinearMap.factorThru_apply_apply ⟨1, fun x ↦ by rw [one_mul, hnorm x]⟩ u
    change ⟪u, defectSqrtOp b (ContinuousLinearMap.adjoint W (sarasonPairVec hmate))⟫_ℂ = ⟪u, f⟫_ℂ
    rw [← (isSelfAdjoint_defectSqrtOp b).isSymmetric.apply_clm u _,
      ContinuousLinearMap.adjoint_inner_right, hWu,
      inner_sarasonAuxOp_sarasonPairVec ha hmate u]

/-- **Sarason's inner product formula** on `ℋ(b)` for a Pythagorean pair `(b, a)`:
if `T_{\overline{b}} f = T_{\overline{a}} f^+` and `T_{\overline{b}} g = T_{\overline{a}} g^+`,
then `⟪f, g⟫_b = ⟪f, g⟫_{H^2} + ⟪f^+, g^+⟫_{H^2}`. -/
theorem inner_deBrangesRovnyakSpace_eq_add_mate {b a : TauCeti.hardyMultiplierAlgebra}
    (hb : ‖(b : MeasureTheory.Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))‖ ≤ 1)
    (ha : IsPythagoreanMate b a) (f g : DeBrangesRovnyakSpace b hb)
    {fPlus gPlus : TauCeti.HardySpace}
    (hf : ContinuousLinearMap.adjoint (TauCeti.toeplitz (b : _)) (f : TauCeti.HardySpace) =
      ContinuousLinearMap.adjoint (TauCeti.toeplitz (a : _)) fPlus)
    (hg : ContinuousLinearMap.adjoint (TauCeti.toeplitz (b : _)) (g : TauCeti.HardySpace) =
      ContinuousLinearMap.adjoint (TauCeti.toeplitz (a : _)) gPlus) :
    ⟪f, g⟫_ℂ = ⟪(f : TauCeti.HardySpace), (g : TauCeti.HardySpace)⟫_ℂ + ⟪fPlus, gPlus⟫_ℂ := by
  let W := (sarasonAuxOp b a).factorThru (defectSqrtOp b)
  have hnorm : ∀ u : H2Sarason, ‖sarasonAuxOp b a u‖ = ‖defectSqrtOp b u‖ :=
    norm_sarasonAuxOp_eq_norm_defectSqrtOp hb ha
  have hWu (u : H2Sarason) : W (defectSqrtOp b u) = sarasonAuxOp b a u :=
    ContinuousLinearMap.factorThru_apply_apply ⟨1, fun v ↦ by rw [one_mul, hnorm v]⟩ u
  have hW_mem_orth (y : WithLp 2 (H2Sarason × ↥TauCeti.hardySubmoduleᗮ)) :
      ContinuousLinearMap.adjoint W y ∈ (LinearMap.ker (defectSqrtOp b).toLinearMap)ᗮ := by
    rw [Submodule.mem_orthogonal]; intro k hk
    have hk_orth : k ∈ (defectSqrtOp b).rangeᗮ := by
      rwa [(defectSqrtOp b).orthogonal_range, (isSelfAdjoint_defectSqrtOp b).adjoint_eq]
    rw [ContinuousLinearMap.adjoint_inner_right,
      ContinuousLinearMap.factorThru_apply_of_mem_orthogonal hk_orth, inner_zero_left]
  let uf : H2Sarason := ContinuousLinearMap.adjoint W (sarasonPairVec hf)
  let ug : H2Sarason := ContinuousLinearMap.adjoint W (sarasonPairVec hg)
  have hDuf : defectSqrtOp b uf = (f : H2Sarason) := by
    refine ext_inner_left ℂ fun u ↦ ?_
    rw [← (isSelfAdjoint_defectSqrtOp b).isSymmetric.apply_clm u uf,
      ContinuousLinearMap.adjoint_inner_right, hWu,
      inner_sarasonAuxOp_sarasonPairVec ha hf u]
  have hDug : defectSqrtOp b ug = (g : H2Sarason) := by
    refine ext_inner_left ℂ fun u ↦ ?_
    rw [← (isSelfAdjoint_defectSqrtOp b).isSymmetric.apply_clm u ug,
      ContinuousLinearMap.adjoint_inner_right, hWu,
      inner_sarasonAuxOp_sarasonPairVec ha hg u]
  have hf_eq : f = ⟨defectSqrtOp b uf, ⟨uf, rfl⟩⟩ := DeBrangesRovnyakSpace.ext hDuf.symm
  have hg_eq : g = ⟨defectSqrtOp b ug, ⟨ug, rfl⟩⟩ := DeBrangesRovnyakSpace.ext hDug.symm
  have hWWadj : W (ContinuousLinearMap.adjoint W (sarasonPairVec hf)) = sarasonPairVec hf := by
    have hval := congrArg (fun T ↦ T (sarasonPairVec hf))
      (ContinuousLinearMap.factorThru_comp_adjoint_factorThru hnorm)
    rw [ContinuousLinearMap.comp_apply] at hval
    exact hval.trans (starProjection_eq_self_of_mem (sarasonAuxOp b a).range.topologicalClosure
      (sarasonPairVec_mem_closure_range ha hf))
  calc ⟪f, g⟫_ℂ
      = ⟪(⟨defectSqrtOp b uf, ⟨uf, rfl⟩⟩ : DeBrangesRovnyakSpace b hb),
          (⟨defectSqrtOp b ug, ⟨ug, rfl⟩⟩ : DeBrangesRovnyakSpace b hb)⟫_ℂ := by
        rw [← hf_eq, ← hg_eq]
    _ = ⟪uf, ug⟫_ℂ := inner_defectSqrtOp_eq b hb (hW_mem_orth _) (hW_mem_orth _)
    _ = ⟪W uf, sarasonPairVec hg⟫_ℂ := ContinuousLinearMap.adjoint_inner_right W _ _
    _ = ⟪sarasonPairVec hf, sarasonPairVec hg⟫_ℂ := by rw [hWWadj]
    _ = ⟪(f : TauCeti.HardySpace), (g : TauCeti.HardySpace)⟫_ℂ + ⟪fPlus, gPlus⟫_ℂ :=
        inner_sarasonPairVec ha hf hg

end SarasonCharacterization

end Papers.arxiv_2405_14694
