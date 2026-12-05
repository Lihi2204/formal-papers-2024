module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Emanuele Zappala, "Projection Methods for Operator Learning and Universal Approximation",
arXiv:2406.12264 (arXiv:2406.12264v5), https://arxiv.org/abs/2406.12264.
Original paper copyright (c) 2026 Emanuele Zappala, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Papers.arxiv_2406_12264.Ell2SharpnessHelpers
public import Papers.arxiv_2406_12264.GalerkinFixedPoint

/-!
# Degenerate-Hypothesis Non-Uniqueness Witness (`Theorem 5.3`, Part 1)

Constructs an infinite-dimensional `L²(ℕ, count)` (`ℓ²(ℕ, ℝ)`) sharpness witness complementing
`Theorem 5.3` Part 1 (`\label{thm:Galerkin}`, lines 493–513) of `arXiv:2406.12264v5`:

Without Hypothesis 5.1 (3)–(4), the nonlinear rank-2 operator
`T u = (u 0 - (u 0) ^ 3 + (1 / 3) * u 0 - ⟪v, u⟫) • e 0 + u 0 • v` satisfies all five clauses
of `PaperGalerkinDegHypothesis T 0 (Metric.ball 0 1)` (unique exact fixed point `0`,
Leray–Schauder index `1 ≠ 0`), yet for every `n : ℕ`, the orthogonal Galerkin projection onto
`span {e 0, ..., e n}` admits both `0` and a nonzero solution `x_n ∈ Metric.ball 0 1`.

## Main declarations

- `Papers.arxiv_2406_12264.exists_degHypothesis_nonUnique_galerkinFixedPoint`

## Source correspondence

From `Projection_operator_arXiv_v5.tex`
(`arXiv:2406.12264v5`, lines 473–513):
sharpness of Hypothesis 5.1 (3)–(4) for uniqueness of `x_n` in `Theorem 5.3` Part 1.
-/

public section

open scoped BigOperators ENNReal RealInnerProductSpace
open Filter MeasureTheory Topology

namespace Papers.arxiv_2406_12264

section DegHypothesisNonUniqueness

private noncomputable def orthoEll2Proj (n : ℕ) : L2Count →L[ℝ] L2Count :=
  ∑ k : Fin (n + 1), (innerSL ℝ (ell2Basis k)).smulRight (ell2Basis k)

private lemma orthoEll2Proj_apply (n : ℕ) (u : L2Count) :
    orthoEll2Proj n u = ∑ k : Fin (n + 1), ⟪ell2Basis k, u⟫ • ell2Basis k := by
  simp [orthoEll2Proj, sum_apply]

private noncomputable def orthoEll2Scheme : GalerkinProjectionScheme L2Count :=
  GalerkinProjectionScheme.ofNestedDense
    (fun n ↦ Submodule.span ℝ (Set.range fun k : Fin (n + 1) ↦ ell2Basis k))
    (fun _ ↦ FiniteDimensional.span_of_finite ℝ (Set.finite_range _))
    (fun _ _ hmn ↦ Submodule.span_mono <| by
      rintro _ ⟨k, rfl⟩
      exact ⟨⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.succ_le_succ hmn)⟩, rfl⟩)
    orthoEll2Proj
    (fun n u ↦ by
      rw [orthoEll2Proj_apply]
      exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩))
    (fun n y hy ↦ by
      induction hy using Submodule.span_induction with
      | mem _ hmem =>
          rcases hmem with ⟨j, rfl⟩
          rw [orthoEll2Proj_apply]
          simp only [ell2Basis_inner_eq, Fin.val_eq_val, ite_smul, one_smul, zero_smul,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      | zero => simp
      | add _ _ _ _ ih1 ih2 => rw [map_add, ih1, ih2]
      | smul c _ _ ih => rw [map_smul, ih])
    1 zero_lt_one
    (fun n ↦ ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
      rw [one_mul]
      set Pu := orthoEll2Proj n u
      have horth : ⟪Pu, u - Pu⟫ = 0 := by
        dsimp [Pu]
        rw [orthoEll2Proj_apply, sum_inner]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        rw [real_inner_smul_left, inner_sub_right, inner_sum]
        simp only [real_inner_smul_right, ell2Basis_inner_eq, Fin.val_eq_val, mul_ite, mul_one,
          mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, sub_self, mul_zero]
      have hpyth : ‖u‖ ^ 2 = ‖Pu‖ ^ 2 + ‖u - Pu‖ ^ 2 := by
        have h1 := norm_add_sq_real Pu (u - Pu)
        rw [add_sub_cancel, horth] at h1
        linarith
      nlinarith [norm_nonneg Pu, norm_nonneg u, sq_nonneg ‖u - Pu‖])
    dense_union_span_ell2Basis

private lemma orthoEll2Scheme_proj (n : ℕ) :
    orthoEll2Scheme.proj n = orthoEll2Proj n := by
  unfold orthoEll2Scheme
  exact GalerkinProjectionScheme.ofNestedDense_proj _ _ _ _ _ _ _ _ _ _ n

private lemma orthoEll2Scheme_subspace (n : ℕ) :
    orthoEll2Scheme.subspace n =
      Submodule.span ℝ (Set.range fun k : Fin (n + 1) ↦ ell2Basis k) := by
  unfold orthoEll2Scheme
  exact GalerkinProjectionScheme.ofNestedDense_subspace _ _ _ _ _ _ _ _ _ _ n

private lemma isSelfAdjoint_orthoEll2Scheme_proj (n : ℕ) :
    IsSelfAdjoint (orthoEll2Scheme.proj n) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u v
  simp only [ContinuousLinearMap.coe_coe, orthoEll2Scheme_proj, orthoEll2Proj_apply, sum_inner,
    inner_sum, real_inner_smul_left, real_inner_smul_right]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [real_inner_comm u (ell2Basis k), mul_comm]

private lemma inner_ell2TailVec_basis (k : ℕ) :
    ⟪ell2TailVec, ell2Basis k⟫ = ell2TailVec k :=
  ell2Basis_inner_right ell2TailVec k

private noncomputable def degNonUniqueOp (u : L2Count) : L2Count :=
  (u 0 - (u 0) ^ 3 + (1 / 3 : ℝ) * u 0 - ⟪ell2TailVec, u⟫) • ell2Basis 0 + u 0 • ell2TailVec

private lemma degNonUniqueHom_fix_zero (t : ℝ) (u : L2Count)
    (htu : (u 0 - (u 0) ^ 3 + (1 - t) ^ 2 * (1 / 3 : ℝ) * u 0 -
      (1 - t) * ⟪ell2TailVec, u⟫) • ell2Basis 0 + (1 - t) • (u 0 • ell2TailVec) = u) :
    u = 0 := by
  have hu_coord : ∀ m : ℕ, m ≠ 0 → u m = (1 - t) * u 0 * ell2TailVec m := fun m hm0 ↦ by
    have hm := congrArg (fun z : L2Count ↦ z m) htu
    simpa only [ell2_add_apply, ell2_smul_apply, ell2Basis_apply, hm0, ↓reduceIte, mul_zero,
      zero_add, mul_assoc] using hm.symm
  have hu_decomp : u = u 0 • ell2Basis 0 + ((1 - t) * u 0) • ell2TailVec := by
    refine ell2_ext fun m ↦ ?_
    by_cases hm0 : m = 0
    · subst hm0
      simp only [ell2_add_apply, ell2_smul_apply, ell2Basis_apply, ell2TailVec_apply, ↓reduceIte,
        mul_one, mul_zero, add_zero]
    · simp only [ell2_add_apply, ell2_smul_apply, ell2Basis_apply, hm0, ↓reduceIte, mul_zero,
        zero_add]
      exact hu_coord m hm0
  have hinner_u : ⟪ell2TailVec, u⟫ = (1 - t) * (1 / 3 : ℝ) * u 0 := by
    conv_lhs => rw [hu_decomp]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, inner_ell2TailVec_basis,
      ell2TailVec_apply]
    simp only [↓reduceIte, real_inner_self_eq_norm_sq, norm_sq_ell2TailVec]
    ring
  have h0 := congrArg (fun z : L2Count ↦ z 0) htu
  simp only [ell2_add_apply, ell2_smul_apply, ell2Basis_apply, ell2TailVec_apply, ↓reduceIte,
    mul_one, mul_zero, add_zero] at h0
  rw [hinner_u] at h0
  have hcube : (u 0) ^ 3 = 0 := by linarith
  have hu0 : u 0 = 0 := eq_zero_of_pow_eq_zero hcube
  rw [hu_decomp, hu0, zero_smul, mul_zero, zero_smul, add_zero]

/-- **Part-1 Non-Uniqueness Without Hypothesis 5.1 (3)–(4) (`Theorem 5.3`, Part 1)**:
on `H = Lp ℝ 2 (Measure.count : Measure ℕ)` (`ℓ²(ℕ, ℝ)`) equipped with the self-adjoint
orthonormal Galerkin projections onto `span {e 0, ..., e n}`, the nonlinear rank-2 operator `T`
satisfies `PaperGalerkinDegHypothesis` on `Metric.ball 0 1` (with unique exact fixed point `0` and
Leray–Schauder index `1 ≠ 0`), yet for every `n : ℕ` the projected Galerkin equation
`P_n T(x) + P_n 0 = x` admits both `0` and a nonzero solution `x_n ∈ Metric.ball 0 1`. -/
theorem exists_degHypothesis_nonUnique_galerkinFixedPoint :
    let H := Lp ℝ 2 (Measure.count : Measure ℕ)
    ∃ (S : GalerkinProjectionScheme H) (T : H → H),
      (∀ n : ℕ, IsSelfAdjoint (S.proj n)) ∧
      PaperGalerkinDegHypothesis T 0 (Metric.ball 0 1) ∧
      ∀ n : ℕ, IsProjectedFixedPoint (S.proj n) T 0 0 ∧
        ∃ x_n : H, x_n ≠ 0 ∧ x_n ∈ Metric.ball 0 1 ∧
          IsProjectedFixedPoint (S.proj n) T 0 x_n := by
  intro H
  let S := orthoEll2Scheme
  let T : H → H := degNonUniqueOp
  let φ0 : H →L[ℝ] ℝ := innerSL ℝ (ell2Basis 0)
  let φv : H →L[ℝ] ℝ := innerSL ℝ ell2TailVec
  have hφ0_apply : ∀ u : H, φ0 u = u 0 := fun u ↦ ell2Basis_inner_left 0 u
  have hφv_apply : ∀ u : H, φv u = ⟪ell2TailVec, u⟫ := fun _ ↦ rfl
  have hv_norm_le : ‖ell2TailVec‖ ≤ 1 := by
    have hsq : ‖ell2TailVec‖ ^ 2 = 1 / 3 := norm_sq_ell2TailVec
    nlinarith [norm_nonneg ell2TailVec]
  have hT_cont : Continuous T := by
    have h1 : Continuous fun u : H ↦ φ0 u - (φ0 u) ^ 3 + (1 / 3 : ℝ) * φ0 u - φv u :=
      ((φ0.continuous.sub (φ0.continuous.pow 3)).add (continuous_const.mul φ0.continuous)).sub
        φv.continuous
    change Continuous fun u : H ↦ degNonUniqueOp u
    simp only [degNonUniqueOp, ← hφ0_apply, ← hφv_apply]
    exact (h1.smul continuous_const).add (φ0.continuous.smul continuous_const)
  have hcc : IsCompletelyContinuousOp T := by
    let V : Submodule ℝ H := Submodule.span ℝ ({ell2Basis 0, ell2TailVec} : Set H)
    have _ : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (by simp)
    refine IsCompletelyContinuousOp.of_finiteDimensional_range hT_cont (V := V)
      (fun u ↦ V.add_mem (V.smul_mem _ (Submodule.subset_span (by simp)))
        (V.smul_mem _ (Submodule.subset_span (by simp))))
      (fun A hA ↦ ?_)
    rw [Metric.isBounded_iff] at hA ⊢
    obtain ⟨C, hC⟩ := hA
    have hpt : ∃ R : ℝ, ∀ u ∈ A, ‖T u‖ ≤ R := by
      by_cases hne : A.Nonempty
      · obtain ⟨u₀, hu₀⟩ := hne
        let R₀ : ℝ := ‖u₀‖ + max C 0
        have hu_norm : ∀ u ∈ A, ‖u‖ ≤ R₀ := fun u hu ↦ by
          have hd0 : ‖u - u₀‖ ≤ C := by simpa [dist_eq_norm] using hC hu hu₀
          have hd : ‖u - u₀‖ ≤ max C 0 := hd0.trans (le_max_left C 0)
          have htri : ‖u‖ ≤ ‖u - u₀‖ + ‖u₀‖ := by
            simpa only [sub_add_cancel] using norm_add_le (u - u₀) u₀
          linarith
        refine ⟨R₀ + R₀ ^ 3 + (1 / 3 : ℝ) * R₀ + R₀ + R₀, fun u hu ↦ ?_⟩
        have huR : ‖u‖ ≤ R₀ := hu_norm u hu
        have hu0 : |u 0| ≤ R₀ := (ell2_norm_apply_le u 0).trans huR
        have hvu : |⟪ell2TailVec, u⟫| ≤ R₀ := by
          have hcs := abs_real_inner_le_norm ell2TailVec u
          nlinarith [norm_nonneg u]
        have hcoeff : |u 0 - (u 0) ^ 3 + (1 / 3 : ℝ) * u 0 - ⟪ell2TailVec, u⟫| ≤
            R₀ + R₀ ^ 3 + (1 / 3 : ℝ) * R₀ + R₀ := by
          have hpow : |u 0| ^ 3 ≤ R₀ ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hu0 3
          have h1 : |u 0 - (u 0) ^ 3 + (1 / 3 : ℝ) * u 0 - ⟪ell2TailVec, u⟫| ≤
              |u 0 - (u 0) ^ 3 + (1 / 3 : ℝ) * u 0| + |⟪ell2TailVec, u⟫| := by
            simpa only [Real.norm_eq_abs] using
              norm_sub_le (u 0 - (u 0) ^ 3 + (1 / 3 : ℝ) * u 0) ⟪ell2TailVec, u⟫
          have h2 := abs_add_le (u 0 - (u 0) ^ 3) ((1 / 3 : ℝ) * u 0)
          have h3 : |u 0 - (u 0) ^ 3| ≤ |u 0| + |(u 0) ^ 3| := by
            simpa only [Real.norm_eq_abs] using norm_sub_le (u 0) ((u 0) ^ 3)
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)] at h2
          rw [abs_pow] at h3
          linarith
        dsimp [T, degNonUniqueOp]
        calc
          ‖(u 0 - (u 0) ^ 3 + (1 / 3 : ℝ) * u 0 - ⟪ell2TailVec, u⟫) • ell2Basis 0 +
              u 0 • ell2TailVec‖
            ≤ ‖(u 0 - (u 0) ^ 3 + (1 / 3 : ℝ) * u 0 - ⟪ell2TailVec, u⟫) • ell2Basis 0‖ +
                ‖u 0 • ell2TailVec‖ := norm_add_le _ _
          _ = |u 0 - (u 0) ^ 3 + (1 / 3 : ℝ) * u 0 - ⟪ell2TailVec, u⟫| + |u 0| * ‖ell2TailVec‖ := by
              rw [norm_smul, norm_smul, norm_ell2Basis, mul_one, Real.norm_eq_abs, Real.norm_eq_abs]
          _ ≤ (R₀ + R₀ ^ 3 + (1 / 3 : ℝ) * R₀ + R₀) + R₀ * 1 := by gcongr
          _ = R₀ + R₀ ^ 3 + (1 / 3 : ℝ) * R₀ + R₀ + R₀ := by ring
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        exact ⟨0, fun u hu ↦ by subst hne; simp at hu⟩
    obtain ⟨R, hR⟩ := hpt
    refine ⟨2 * max R 0, ?_⟩
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    rw [dist_eq_norm]
    have hRu : ‖T u‖ ≤ max R 0 := (hR u hu).trans (le_max_left _ _)
    have hRv : ‖T v‖ ≤ max R 0 := (hR v hv).trans (le_max_left _ _)
    linarith [norm_sub_le (T u) (T v)]
  have hfix0 : IsOperatorFixedPoint T 0 (0 : H) := by
    rw [isOperatorFixedPoint_iff]
    simp [T, degNonUniqueOp]
  have huniq : ∀ u : H, IsOperatorFixedPoint T 0 u → u = 0 := fun u hu ↦ by
    rw [isOperatorFixedPoint_iff, add_zero] at hu
    have htu : (u 0 - (u 0) ^ 3 + (1 - (0 : ℝ)) ^ 2 * (1 / 3 : ℝ) * u 0 -
        (1 - (0 : ℝ)) * ⟪ell2TailVec, u⟫) • ell2Basis 0 +
        (1 - (0 : ℝ)) • (u 0 • ell2TailVec) = u := by
      simpa only [T, degNonUniqueOp, sub_zero, one_pow, one_mul, one_smul] using hu
    exact degNonUniqueHom_fix_zero 0 u htu
  let H_hom₁ : ℝ → H → H := fun t u ↦
    (u 0 - (u 0) ^ 3 + (1 - t) ^ 2 * (1 / 3 : ℝ) * u 0 - (1 - t) * ⟪ell2TailVec, u⟫) •
      ell2Basis 0 + (1 - t) • (u 0 • ell2TailVec)
  have hadm₁ : Dynamics.IsCompactAdmissibleHomotopyOn H_hom₁ (Metric.ball 0 1) := by
    have hcont : Continuous fun p : ℝ × H ↦ H_hom₁ p.1 p.2 := by
      have hp0 : Continuous fun p : ℝ × H ↦ φ0 p.2 := φ0.continuous.comp continuous_snd
      have hpv : Continuous fun p : ℝ × H ↦ φv p.2 := φv.continuous.comp continuous_snd
      have h1mt : Continuous fun p : ℝ × H ↦ 1 - p.1 := continuous_const.sub continuous_fst
      have hc : Continuous fun p : ℝ × H ↦
          φ0 p.2 - (φ0 p.2) ^ 3 + (1 - p.1) ^ 2 * (1 / 3 : ℝ) * φ0 p.2 - (1 - p.1) * φv p.2 :=
        ((hp0.sub (hp0.pow 3)).add (((h1mt.pow 2).mul continuous_const).mul hp0)).sub
          (h1mt.mul hpv)
      have hsum : Continuous fun p : ℝ × H ↦
          (φ0 p.2 - (φ0 p.2) ^ 3 + (1 - p.1) ^ 2 * (1 / 3 : ℝ) * φ0 p.2 -
            (1 - p.1) * φv p.2) • (ell2Basis 0 : H) +
            (1 - p.1) • (φ0 p.2 • (ell2TailVec : H)) :=
        (hc.smul (continuous_const : Continuous fun _ : ℝ × H ↦ (ell2Basis 0 : H))).add
          (h1mt.smul (hp0.smul
            (continuous_const : Continuous fun _ : ℝ × H ↦ (ell2TailVec : H))))
      simpa only [H_hom₁, hφ0_apply, hφv_apply] using hsum
    let K₁ : Set H := (fun q : ℝ × ℝ ↦ q.1 • ell2Basis 0 + q.2 • ell2TailVec) ''
      (Set.Icc (-4 : ℝ) 4 ×ˢ Set.Icc (-1 : ℝ) 1)
    have hK₁ : IsCompact K₁ :=
      (isCompact_Icc.prod isCompact_Icc).image
        ((continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const))
    refine ⟨Metric.isOpen_ball, hcont.continuousOn,
      hK₁.of_isClosed_subset isClosed_closure (closure_minimal ?_ hK₁.isClosed), ?_⟩
    · rintro _ ⟨⟨t, u⟩, ⟨ht, hu⟩, rfl⟩
      have hu1 : ‖u‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hu
      have hu0 : |u 0| ≤ 1 := (ell2_norm_apply_le u 0).trans hu1.le
      have hvu : |⟪ell2TailVec, u⟫| ≤ 1 := by
        have hcs := abs_real_inner_le_norm ell2TailVec u
        nlinarith [norm_nonneg u]
      have h1mt : |1 - t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have ha : |u 0 - (u 0) ^ 3 + (1 - t) ^ 2 * (1 / 3 : ℝ) * u 0 -
          (1 - t) * ⟪ell2TailVec, u⟫| ≤ 4 := by
        have hpow : |u 0| ^ 3 ≤ 1 := pow_le_one₀ (abs_nonneg _) hu0
        have h1mt_sq : |1 - t| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (1 - t)]
        have h1 : |u 0 - (u 0) ^ 3 + (1 - t) ^ 2 * (1 / 3 : ℝ) * u 0 -
            (1 - t) * ⟪ell2TailVec, u⟫| ≤
            |u 0 - (u 0) ^ 3 + (1 - t) ^ 2 * (1 / 3 : ℝ) * u 0| +
              |(1 - t) * ⟪ell2TailVec, u⟫| := by
          simpa only [Real.norm_eq_abs] using norm_sub_le
            (u 0 - (u 0) ^ 3 + (1 - t) ^ 2 * (1 / 3 : ℝ) * u 0) ((1 - t) * ⟪ell2TailVec, u⟫)
        have h2 := abs_add_le (u 0 - (u 0) ^ 3) ((1 - t) ^ 2 * (1 / 3 : ℝ) * u 0)
        have h3 : |u 0 - (u 0) ^ 3| ≤ |u 0| + |(u 0) ^ 3| := by
          simpa only [Real.norm_eq_abs] using norm_sub_le (u 0) ((u 0) ^ 3)
        rw [abs_mul, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)] at h2
        rw [abs_mul] at h1
        rw [abs_pow] at h3
        have hprod1 : |1 - t| ^ 2 * (1 / 3 : ℝ) * |u 0| ≤ 1 := by
          nlinarith [abs_nonneg (1 - t), abs_nonneg (u 0)]
        have hprod2 : |1 - t| * |⟪ell2TailVec, u⟫| ≤ 1 := by
          nlinarith [abs_nonneg (1 - t), abs_nonneg ⟪ell2TailVec, u⟫]
        linarith
      have hb : |(1 - t) * u 0| ≤ 1 := by
        rw [abs_mul]
        nlinarith [abs_nonneg (1 - t), abs_nonneg (u 0)]
      refine ⟨(u 0 - (u 0) ^ 3 + (1 - t) ^ 2 * (1 / 3 : ℝ) * u 0 - (1 - t) * ⟪ell2TailVec, u⟫,
        (1 - t) * u 0), ⟨abs_le.mp ha, abs_le.mp hb⟩, ?_⟩
      simp [H_hom₁, smul_smul]
    · have hfix_set : {u ∈ Metric.ball (0 : H) 1 | ∃ t ∈ Set.Icc (0 : ℝ) 1, H_hom₁ t u = u} =
          ({0} : Set H) := by
        ext u
        simp only [Set.mem_singleton_iff]
        refine ⟨fun ⟨_, t, _, htu⟩ ↦ degNonUniqueHom_fix_zero t u htu, fun hu ↦ ?_⟩
        subst hu
        refine ⟨Metric.mem_ball_self zero_lt_one, 0, ⟨le_rfl, zero_le_one⟩, ?_⟩
        simp [H_hom₁]
      rw [hfix_set]
      exact isCompact_singleton
  let H_hom₂ : ℝ → H → H := fun s u ↦ (1 - s) • ((u 0 - (u 0) ^ 3) • ell2Basis 0)
  have hadm₂ : Dynamics.IsCompactAdmissibleHomotopyOn H_hom₂ (Metric.ball 0 1) := by
    have hcont : Continuous fun p : ℝ × H ↦ H_hom₂ p.1 p.2 := by
      have hp0 : Continuous fun p : ℝ × H ↦ φ0 p.2 := φ0.continuous.comp continuous_snd
      have h1ms : Continuous fun p : ℝ × H ↦ 1 - p.1 := continuous_const.sub continuous_fst
      have hc : Continuous fun p : ℝ × H ↦ (1 - p.1) • ((φ0 p.2 - (φ0 p.2) ^ 3) • ell2Basis 0) :=
        h1ms.smul ((hp0.sub (hp0.pow 3)).smul
          (continuous_const : Continuous fun _ : ℝ × H ↦ ell2Basis 0))
      simpa only [H_hom₂, hφ0_apply] using hc
    let K₂ : Set H := (fun c : ℝ ↦ c • ell2Basis 0) '' Set.Icc (-2 : ℝ) 2
    have hK₂ : IsCompact K₂ := isCompact_Icc.image (continuous_id.smul continuous_const)
    refine ⟨Metric.isOpen_ball, hcont.continuousOn,
      hK₂.of_isClosed_subset isClosed_closure (closure_minimal ?_ hK₂.isClosed), ?_⟩
    · rintro _ ⟨⟨s, u⟩, ⟨hs, hu⟩, rfl⟩
      have hu1 : ‖u‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hu
      have hu0 : |u 0| ≤ 1 := (ell2_norm_apply_le u 0).trans hu1.le
      have h1ms : |1 - s| ≤ 1 := abs_le.mpr ⟨by linarith [hs.2], by linarith [hs.1]⟩
      have hpow : |u 0| ^ 3 ≤ 1 := pow_le_one₀ (abs_nonneg _) hu0
      have hsub : |u 0 - (u 0) ^ 3| ≤ 2 := by
        have h1 : |u 0 - (u 0) ^ 3| ≤ |u 0| + |(u 0) ^ 3| := by
          simpa only [Real.norm_eq_abs] using norm_sub_le (u 0) ((u 0) ^ 3)
        rw [abs_pow] at h1
        linarith
      have hc : |(1 - s) * (u 0 - (u 0) ^ 3)| ≤ 2 := by
        rw [abs_mul]
        nlinarith [abs_nonneg (1 - s), abs_nonneg (u 0 - (u 0) ^ 3)]
      refine ⟨(1 - s) * (u 0 - (u 0) ^ 3), abs_le.mp hc, ?_⟩
      simp [H_hom₂, smul_smul]
    · have hfix_set : {u ∈ Metric.ball (0 : H) 1 | ∃ s ∈ Set.Icc (0 : ℝ) 1, H_hom₂ s u = u} =
          ({0} : Set H) := by
        ext u
        simp only [Set.mem_singleton_iff]
        refine ⟨fun ⟨_, s, hs, hsu⟩ ↦ ?_, fun hu ↦ ?_⟩
        · have h0 := congrArg (fun z : H ↦ z 0) hsu
          simp only [H_hom₂, ell2_smul_apply, ell2Basis_apply, ↓reduceIte, mul_one] at h0
          have hbal : s * (u 0) ^ 2 + (1 - s) * (u 0) ^ 4 = 0 := by
            have heq : s * u 0 + (1 - s) * (u 0) ^ 3 = 0 := by linarith
            calc
              s * (u 0) ^ 2 + (1 - s) * (u 0) ^ 4 = u 0 * (s * u 0 + (1 - s) * (u 0) ^ 3) := by
                  ring
              _ = 0 := by rw [heq, mul_zero]
          have hs_nonneg : 0 ≤ s := hs.1
          have h1ms_nonneg : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
          have hu0 : u 0 = 0 := by
            by_cases hs0 : s = 0
            · rw [hs0, sub_zero, one_mul, zero_mul, zero_add] at hbal
              exact eq_zero_of_pow_eq_zero hbal
            · have hs_pos : 0 < s := lt_of_le_of_ne hs_nonneg (Ne.symm hs0)
              have hterm2 : 0 ≤ (1 - s) * (u 0) ^ 4 := by positivity
              have hle0 : s * (u 0) ^ 2 ≤ 0 := by linarith
              have hsq0 : (u 0) ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hle0 hs_pos
              exact sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))
          rw [← hsu]
          dsimp [H_hom₂]
          rw [hu0]
          simp
        · subst hu
          refine ⟨Metric.mem_ball_self zero_lt_one, 0, ⟨le_rfl, zero_le_one⟩, ?_⟩
          simp [H_hom₂]
      rw [hfix_set]
      exact isCompact_singleton
  have hidx_ne : Dynamics.leraySchauderIndex (fun u ↦ T u + 0) (Metric.ball 0 1) ≠ 0 := by
    have h0 : H_hom₁ 0 = fun u ↦ T u + 0 := by
      funext u
      simp [H_hom₁, T, degNonUniqueOp]
    have h12 : H_hom₁ 1 = H_hom₂ 0 := by
      funext u
      simp [H_hom₁, H_hom₂]
    have h21 : H_hom₂ 1 = fun _ ↦ (0 : H) := by
      funext u
      simp [H_hom₂]
    have hhom₁ := Dynamics.leraySchauderIndex_homotopy hadm₁
    have hhom₂ := Dynamics.leraySchauderIndex_homotopy hadm₂
    rw [h0, h12] at hhom₁
    rw [h21, Dynamics.leraySchauderIndex_const_of_mem Metric.isOpen_ball
      (Metric.mem_ball_self zero_lt_one)] at hhom₂
    rw [hhom₁, hhom₂]
    exact one_ne_zero
  have hdeg : PaperGalerkinDegHypothesis T 0 (Metric.ball 0 1) := by
    rw [paperGalerkinDegHypothesis_iff]
    exact ⟨hcc, Metric.isOpen_ball, Metric.mem_ball_self zero_lt_one,
      ⟨0, ⟨Metric.mem_ball_self zero_lt_one, hfix0⟩, fun y hy ↦ huniq y hy.2⟩, hidx_ne⟩
  refine ⟨S, T, isSelfAdjoint_orthoEll2Scheme_proj, hdeg, fun n ↦ ?_⟩
  refine ⟨?_, ?_⟩
  · rw [isProjectedFixedPoint_iff]
    simp [T, degNonUniqueOp]
  · let v_n : H := ∑ k : Fin (n + 1), ell2TailVec k • ell2Basis k
    let c_n : ℝ := (2 : ℝ)⁻¹ ^ n / Real.sqrt 3
    let x_n : H := c_n • (ell2Basis 0 + v_n)
    have hc_pos : 0 < c_n := by positivity
    have hc_sq : c_n ^ 2 = (1 / 3 : ℝ) * (1 / 4 : ℝ) ^ n := by
      dsimp [c_n]
      have hq : ((2 : ℝ)⁻¹) ^ 2 = 1 / 4 := by norm_num
      rw [div_pow, Real.sq_sqrt (by norm_num), ← pow_mul, mul_comm n 2, pow_mul, hq]
      ring
    have hv_n_sq : ‖v_n‖ ^ 2 = (1 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ n) := by
      dsimp [v_n]
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      have hcongr : ∑ k : Fin (n + 1), ⟪ell2TailVec k • ell2Basis k,
          ∑ j : Fin (n + 1), ell2TailVec j • ell2Basis j⟫ =
          ∑ k : Fin (n + 1), (ell2TailVec k) ^ 2 := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [real_inner_smul_left, inner_sum]
        simp only [real_inner_smul_right, ell2Basis_inner_eq, Fin.val_eq_val, mul_ite, mul_one,
          mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, sq]
      rw [hcongr]
      exact sum_sq_ell2TailVec_fin n
    have hv_n0 : ⟪ell2Basis 0, v_n⟫ = 0 := by
      dsimp [v_n]
      rw [inner_sum]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [real_inner_smul_right, ell2Basis_inner_eq]
      by_cases hk0 : (k : ℕ) = 0
      · simp [hk0, ell2TailVec_apply]
      · simp [Ne.symm hk0]
    have hx_ne : x_n ≠ 0 := fun h0 ↦ by
      have hcoord0 := congrArg (fun z : L2Count ↦ z 0) h0
      have hv_n_apply0 : v_n 0 = 0 := by
        rw [← ell2Basis_inner_left 0 v_n, hv_n0]
      dsimp only [x_n] at hcoord0
      rw [ell2_smul_apply, ell2_add_apply, ell2Basis_apply, hv_n_apply0, ell2_zero_apply] at hcoord0
      simp only [↓reduceIte, add_zero, mul_one] at hcoord0
      exact hc_pos.ne' hcoord0
    have hx_ball : x_n ∈ Metric.ball (0 : H) 1 := by
      rw [Metric.mem_ball, dist_zero_right]
      have hnorm_sum_sq : ‖ell2Basis 0 + v_n‖ ^ 2 = 1 + ‖v_n‖ ^ 2 := by
        rw [norm_add_sq_real, norm_ell2Basis, hv_n0]
        ring
      have hx_norm_sq : ‖x_n‖ ^ 2 = c_n ^ 2 * (1 + ‖v_n‖ ^ 2) := by
        dsimp [x_n]
        rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hnorm_sum_sq]
      have hc_le : c_n ^ 2 ≤ 1 / 3 := by
        rw [hc_sq]
        nlinarith
          [pow_le_one₀ (n := n) (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1)]
      have hvn_lt : ‖v_n‖ ^ 2 < 1 / 3 := by
        rw [hv_n_sq]
        have hpos : 0 < (1 / 4 : ℝ) ^ n := by positivity
        linarith
      have hx_sq_lt : ‖x_n‖ ^ 2 < 1 := by
        rw [hx_norm_sq]
        nlinarith [hc_le, hvn_lt, sq_nonneg c_n]
      nlinarith [norm_nonneg x_n]
    have hx_fp : IsProjectedFixedPoint (S.proj n) T 0 x_n := by
      rw [isProjectedFixedPoint_iff, map_zero, add_zero]
      have hx0 : x_n 0 = c_n := by
        have hv_n_apply0 : v_n 0 = 0 := by
          rw [← ell2Basis_inner_left 0 v_n, hv_n0]
        dsimp only [x_n]
        rw [ell2_smul_apply, ell2_add_apply, ell2Basis_apply, hv_n_apply0]
        simp only [↓reduceIte, add_zero, mul_one]
      have hinner_vx : ⟪ell2TailVec, x_n⟫ = c_n * ((1 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ n)) := by
        dsimp [x_n]
        rw [real_inner_smul_right, inner_add_right, inner_ell2TailVec_basis, ell2TailVec_apply]
        simp only [↓reduceIte, zero_add]
        have hvn_inner : ⟪ell2TailVec, v_n⟫ = (1 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ n) := by
          dsimp [v_n]
          rw [inner_sum]
          have hcongr : ∑ k : Fin (n + 1), ⟪ell2TailVec, ell2TailVec k • ell2Basis k⟫ =
              ∑ k : Fin (n + 1), (ell2TailVec k) ^ 2 := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [real_inner_smul_right, inner_ell2TailVec_basis, sq]
          rw [hcongr]
          exact sum_sq_ell2TailVec_fin n
        rw [hvn_inner]
      have hPn_e0 : S.proj n (ell2Basis 0) = ell2Basis 0 := by
        have hmem : ell2Basis 0 ∈ S.subspace n := by
          dsimp [S]
          rw [orthoEll2Scheme_subspace]
          exact Submodule.subset_span ⟨⟨0, Nat.succ_pos n⟩, rfl⟩
        exact S.proj_idem n (ell2Basis 0) hmem
      have hPn_v : S.proj n ell2TailVec = v_n := by
        dsimp [S, v_n]
        rw [orthoEll2Scheme_proj, orthoEll2Proj_apply]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [ell2Basis_inner_left]
      have hcoeff : x_n 0 - (x_n 0) ^ 3 + (1 / 3 : ℝ) * x_n 0 - ⟪ell2TailVec, x_n⟫ = c_n := by
        rw [hx0, hinner_vx]
        have hcube : c_n ^ 3 = c_n * ((1 / 3 : ℝ) * (1 / 4 : ℝ) ^ n) := by
          rw [show c_n ^ 3 = c_n * c_n ^ 2 by ring, hc_sq]
        linarith
      dsimp [T, degNonUniqueOp]
      rw [hcoeff, hx0, map_add, map_smul, map_smul, hPn_e0, hPn_v, ← smul_add]
    exact ⟨x_n, hx_ne, hx_ball, hx_fp⟩

end DegHypothesisNonUniqueness

end Papers.arxiv_2406_12264
