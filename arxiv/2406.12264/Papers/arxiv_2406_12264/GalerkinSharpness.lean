module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Emanuele Zappala, "Projection Methods for Operator Learning and Universal Approximation",
arXiv:2406.12264 (arXiv:2406.12264v5), https://arxiv.org/abs/2406.12264.
Original paper copyright (c) 2026 Emanuele Zappala, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2406_12264.Ell2SharpnessHelpers
public import Papers.arxiv_2406_12264.GalerkinFixedPoint

/-!
# Sharpness Witness for Non-Self-Adjoint Galerkin Rate (`Theorem 5.3`, Part 2)

Constructs an infinite-dimensional `L²(ℕ, count)` (`ℓ²(ℕ, ℝ)`) sharpness witness complementing
`Theorem 5.3` Part 2 (`\label{thm:Galerkin}`, lines 493–513) of `arXiv:2406.12264v5`:

With the uniformly bounded (`bound = 2`) non-self-adjoint projections
`P_n x = (∑ k : Fin (n + 1), ⟪e k, x⟫ • e k) + x (n + 1) • e 0` and linear compact
operator `T x = (9 / 10) * x 0 • e 0` satisfying `LocalGalerkinHypothesis T f xStar L`,
for every `n : ℕ` the unique projected solution `x_n` satisfies
`6 * ‖xStar - P_n xStar‖ < ‖x_n - xStar‖`, ruling out any bound `(1 + ε n) * ‖xStar - P_n xStar‖`
with `ε n → 0`.

## Main declarations

- `Papers.arxiv_2406_12264.exists_nonSelfAdjoint_galerkin_rate_gt_six`

## Source correspondence

From `Projection_operator_arXiv_v5.tex`
(`arXiv:2406.12264v5`, lines 473–513):
sharpness of the Hilbert self-adjointness assumption for `(1 + ε_n)` convergence in
`Theorem 5.3` Part 2.
-/

public section

namespace Papers.arxiv_2406_12264

open scoped BigOperators ENNReal RealInnerProductSpace
open Filter MeasureTheory Topology

section NonSelfAdjointSharpness

private noncomputable def nsaProj (n : ℕ) : L2Count →L[ℝ] L2Count :=
  (∑ k : Fin (n + 1), (innerSL ℝ (ell2Basis k)).smulRight (ell2Basis k)) +
    (innerSL ℝ (ell2Basis (n + 1))).smulRight (ell2Basis 0)

private lemma nsaProj_apply (n : ℕ) (x : L2Count) :
    nsaProj n x = (∑ k : Fin (n + 1), ⟪ell2Basis k, x⟫ • ell2Basis k) +
      x (n + 1) • ell2Basis 0 := by
  simp [nsaProj, add_apply, sum_apply, ell2Basis_inner_left]

private lemma nsaProj_coord (n : ℕ) (x : L2Count) (m : ℕ) :
    nsaProj n x m =
      if m = 0 then x 0 + x (n + 1) else if m ≤ n then x m else 0 := by
  rw [nsaProj_apply, ell2_add_apply, ell2_sum_apply, ell2_smul_apply, ell2Basis_apply]
  have hsum : (∑ k : Fin (n + 1), (⟪ell2Basis k, x⟫ • ell2Basis k) m) =
      if m ≤ n then x m else 0 := by
    have hterm : ∀ k : Fin (n + 1), (⟪ell2Basis k, x⟫ • ell2Basis k) m =
        if (k : ℕ) = m then x m else 0 := fun k ↦ by
      rw [ell2_smul_apply, ell2Basis_apply, ell2Basis_inner_left]
      by_cases hk : (k : ℕ) = m
      · subst hk; simp
      · simp [hk, Ne.symm hk]
    simp_rw [hterm]
    split_ifs with hm
    · rw [Finset.sum_eq_single ⟨m, Nat.lt_succ_of_le hm⟩]
      · simp
      · intro k _ hkm
        have hne : (k : ℕ) ≠ m := fun h ↦ hkm (Fin.ext h)
        simp [hne]
      · intro hni
        exact False.elim (hni (Finset.mem_univ _))
    · refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hne : (k : ℕ) ≠ m := fun h ↦ hm (h ▸ Nat.le_of_lt_succ k.2)
      simp [hne]
  rw [hsum]
  by_cases hm0 : m = 0
  · subst hm0; simp
  · simp [hm0]

private noncomputable def nonSelfAdjointScheme : GalerkinProjectionScheme L2Count :=
  GalerkinProjectionScheme.ofNestedDense
    (fun n ↦ Submodule.span ℝ (Set.range fun k : Fin (n + 1) ↦ ell2Basis k))
    (fun _ ↦ FiniteDimensional.span_of_finite ℝ (Set.finite_range _))
    (fun _ _ hmn ↦ Submodule.span_mono <| by
      rintro _ ⟨k, rfl⟩
      exact ⟨⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.succ_le_succ hmn)⟩, rfl⟩)
    nsaProj
    (fun n x ↦ by
      rw [nsaProj_apply]
      refine Submodule.add_mem _
        (Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨0, Nat.succ_pos n⟩, rfl⟩)))
    (fun n y hy ↦ by
      induction hy using Submodule.span_induction with
      | mem _ hmem =>
          rcases hmem with ⟨j, rfl⟩
          refine ell2_ext fun m ↦ ?_
          rw [nsaProj_coord]
          have hj_ne : ell2Basis j (n + 1) = 0 := by
            simp [ell2Basis_apply, Nat.ne_of_gt j.2]
          rw [hj_ne, add_zero]
          split_ifs with hm0 hm_le
          · subst hm0; rfl
          · rfl
          · simp only [ell2Basis_apply]
            have hne : m ≠ (j : ℕ) := fun heq ↦
              hm_le (by rw [heq]; exact Nat.le_of_lt_succ j.2)
            simp [hne]
      | zero => simp
      | add _ _ _ _ ih1 ih2 => rw [map_add, ih1, ih2]
      | smul c _ _ ih => rw [map_smul, ih])
    2 (by norm_num)
    (fun n ↦ ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun u ↦ by
      rw [nsaProj_apply]
      let Pu : L2Count := ∑ k : Fin (n + 1), ⟪ell2Basis k, u⟫ • ell2Basis k
      have horth : ⟪Pu, u - Pu⟫ = 0 := by
        rw [sum_inner]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        rw [real_inner_smul_left, inner_sub_right, inner_sum]
        simp only [real_inner_smul_right, ell2Basis_inner_eq, Fin.val_eq_val, mul_ite, mul_one,
          mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, sub_self, mul_zero]
      have hpyth : ‖u‖ ^ 2 = ‖Pu‖ ^ 2 + ‖u - Pu‖ ^ 2 := by
        have h1 := norm_add_sq_real Pu (u - Pu)
        rw [add_sub_cancel, horth] at h1
        linarith
      have hPu_le : ‖Pu‖ ≤ ‖u‖ := by nlinarith [norm_nonneg Pu, norm_nonneg u, sq_nonneg ‖u - Pu‖]
      have hcoord_le : ‖u (n + 1) • ell2Basis 0‖ ≤ ‖u‖ := by
        rw [norm_smul, norm_ell2Basis, mul_one]
        exact ell2_norm_apply_le u (n + 1)
      calc
        ‖Pu + u (n + 1) • ell2Basis 0‖
          ≤ ‖Pu‖ + ‖u (n + 1) • ell2Basis 0‖ := norm_add_le _ _
        _ ≤ ‖u‖ + ‖u‖ := add_le_add hPu_le hcoord_le
        _ = 2 * ‖u‖ := by ring)
    dense_union_span_ell2Basis

private lemma nonSelfAdjointScheme_proj (n : ℕ) :
    nonSelfAdjointScheme.proj n = nsaProj n := by
  unfold nonSelfAdjointScheme
  exact GalerkinProjectionScheme.ofNestedDense_proj _ _ _ _ _ _ _ _ _ _ n

private lemma nonSelfAdjointScheme_subspace (n : ℕ) :
    nonSelfAdjointScheme.subspace n =
      Submodule.span ℝ (Set.range fun k : Fin (n + 1) ↦ ell2Basis k) := by
  unfold nonSelfAdjointScheme
  exact GalerkinProjectionScheme.ofNestedDense_subspace _ _ _ _ _ _ _ _ _ _ n

private noncomputable def nsaLinearOp : L2Count →L[ℝ] L2Count :=
  ((9 / 10 : ℝ) • innerSL ℝ (ell2Basis 0)).smulRight (ell2Basis 0)

private lemma nsaLinearOp_apply (x : L2Count) :
    nsaLinearOp x = ((9 / 10 : ℝ) * x 0) • ell2Basis 0 := by
  simp [nsaLinearOp, ell2Basis_inner_left]

/-- **Failure of the `(1 + ε_n)` Rate for Non-Self-Adjoint Projections (`Theorem 5.3`, Part 2)**:
on `H = Lp ℝ 2 (Measure.count : Measure ℕ)` (`ℓ²(ℕ, ℝ)`), there exist a uniformly bounded
(`bound = 2`) non-self-adjoint `GalerkinProjectionScheme S`, a rank-1 linear operator `T` with
`LocalGalerkinHypothesis T f xStar L`, and unique projected solutions `x n` converging to `xStar`,
such that for every `n : ℕ`, `6 * ‖xStar - S.proj n xStar‖ < ‖x n - xStar‖` (and
`0 < ‖xStar - S.proj n xStar‖`); hence no sequence `ε n → 0` satisfies
`‖x_n - xStar‖ ≤ (1 + ε n) * ‖xStar - S.proj n xStar‖` eventually. -/
theorem exists_nonSelfAdjoint_galerkin_rate_gt_six :
    let H := Lp ℝ 2 (Measure.count : Measure ℕ)
    ∃ (S : GalerkinProjectionScheme H) (T : H → H) (f xStar : H) (L : H →L[ℝ] H),
      LocalGalerkinHypothesis T f xStar L ∧
      (∃ x : ℕ → H,
        (∀ n : ℕ, IsProjectedFixedPoint (S.proj n) T f (x n) ∧
          (∀ y : H, IsProjectedFixedPoint (S.proj n) T f y → y = x n) ∧
          0 < ‖xStar - S.proj n xStar‖ ∧
          6 * ‖xStar - S.proj n xStar‖ < ‖x n - xStar‖) ∧
        Tendsto x atTop (𝓝 xStar)) ∧
      ¬ ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
        ∀ᶠ n in atTop, ∃ x_n : H, IsProjectedFixedPoint (S.proj n) T f x_n ∧
          ‖x_n - xStar‖ ≤ (1 + ε n) * ‖xStar - S.proj n xStar‖ := by
  intro H
  let S := nonSelfAdjointScheme
  let T : H → H := (nsaLinearOp : H → H)
  let xStar : H := ell2TailVec
  let f : H := xStar
  let L : H →L[ℝ] H := nsaLinearOp
  have hfix : IsOperatorFixedPoint T f xStar := by
    rw [isOperatorFixedPoint_iff]
    dsimp [T, f, xStar]
    simp [nsaLinearOp_apply, ell2TailVec_apply]
  have hcc : IsCompletelyContinuousOp T := by
    let V : Submodule ℝ H := Submodule.span ℝ ({ell2Basis 0} : Set H)
    have _ : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (by simp)
    refine IsCompletelyContinuousOp.of_finiteDimensional_range nsaLinearOp.continuous (V := V)
      (fun u ↦ ?_) (fun A hA ↦ ?_)
    · dsimp [T]
      rw [nsaLinearOp_apply]
      exact V.smul_mem _ (Submodule.subset_span (Set.mem_singleton _))
    · rw [Metric.isBounded_iff] at hA ⊢
      obtain ⟨C, hC⟩ := hA
      refine ⟨‖nsaLinearOp‖ * max C 0, ?_⟩
      rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
      rw [dist_eq_norm]
      dsimp [T]
      rw [← map_sub]
      have hdist : ‖u - v‖ ≤ C := by simpa [dist_eq_norm] using hC hu hv
      calc
        ‖nsaLinearOp (u - v)‖ ≤ ‖nsaLinearOp‖ * ‖u - v‖ := nsaLinearOp.le_opNorm _
        _ ≤ ‖nsaLinearOp‖ * max C 0 :=
            mul_le_mul_of_nonneg_left (hdist.trans (le_max_left _ _)) (norm_nonneg _)
  have heig : ∀ v : H, L v = v → v = 0 := fun v hv ↦ by
    have hv0 : (9 / 10 : ℝ) * v 0 = v 0 := by
      have h1 := congrArg (fun z : H ↦ z 0) hv
      dsimp [L] at h1
      rw [nsaLinearOp_apply, ell2_smul_apply, ell2Basis_apply] at h1
      simpa only [↓reduceIte, mul_one] using h1
    have hv0_eq : v 0 = 0 := by linarith
    rw [← hv]
    dsimp [L]
    rw [nsaLinearOp_apply, hv0_eq, mul_zero, zero_smul]
  have hloc : LocalGalerkinHypothesis T f xStar L :=
    (localGalerkinHypothesis_iff T f xStar L).mpr ⟨hfix, hcc, nsaLinearOp.hasStrictFDerivAt, heig⟩
  let x : ℕ → H := fun n ↦
    (9 * ((2 : ℝ)⁻¹ ^ (n + 1))) • ell2Basis 0 + S.proj n xStar
  have hx_fp : ∀ n : ℕ, IsProjectedFixedPoint (S.proj n) T f (x n) := fun n ↦ by
    rw [isProjectedFixedPoint_iff]
    set r : ℝ := (2 : ℝ)⁻¹ ^ (n + 1)
    have hx0 : x n 0 = 10 * r := by
      have hadd : x n = (9 * r) • ell2Basis 0 + nsaProj n ell2TailVec := by
        dsimp [x, S, xStar, r]
        rw [nonSelfAdjointScheme_proj]
      rw [hadd, ell2_add_apply, ell2_smul_apply, ell2Basis_apply, nsaProj_coord]
      simp only [↓reduceIte, mul_one, ell2TailVec_apply, Nat.succ_ne_zero, zero_add]
      dsimp [r]
      ring
    have hPn_e0 : S.proj n (ell2Basis 0) = ell2Basis 0 := by
      have hmem : ell2Basis 0 ∈ S.subspace n := by
        dsimp [S]
        rw [nonSelfAdjointScheme_subspace]
        exact Submodule.subset_span ⟨⟨0, Nat.succ_pos n⟩, rfl⟩
      exact S.proj_idem n (ell2Basis 0) hmem
    have hPT : S.proj n (T (x n)) = (9 * r) • ell2Basis 0 := by
      dsimp [T]
      rw [nsaLinearOp_apply, hx0, map_smul, hPn_e0]
      congr 1
      ring
    dsimp [f]
    rw [hPT]
  have hx_uniq : ∀ (n : ℕ) (y : H), IsProjectedFixedPoint (S.proj n) T f y → y = x n := by
    intro n y hy
    rw [isProjectedFixedPoint_iff] at hy
    set r : ℝ := (2 : ℝ)⁻¹ ^ (n + 1)
    have hPn_e0 : S.proj n (ell2Basis 0) = ell2Basis 0 := by
      have hmem : ell2Basis 0 ∈ S.subspace n := by
        dsimp [S]
        rw [nonSelfAdjointScheme_subspace]
        exact Submodule.subset_span ⟨⟨0, Nat.succ_pos n⟩, rfl⟩
      exact S.proj_idem n (ell2Basis 0) hmem
    have hy_eq : ((9 / 10 : ℝ) * y 0) • ell2Basis 0 + S.proj n xStar = y := by
      simpa only [T, f, nsaLinearOp_apply, map_smul, hPn_e0] using hy
    have hy0_eq : (9 / 10 : ℝ) * y 0 + r = y 0 := by
      have h0 := congrArg (fun z : H ↦ z 0) hy_eq
      have hproj : S.proj n xStar = nsaProj n ell2TailVec := by
        dsimp [S, xStar]
        rw [nonSelfAdjointScheme_proj]
      rw [hproj, ell2_add_apply, ell2_smul_apply, ell2Basis_apply, nsaProj_coord] at h0
      simp only [↓reduceIte, mul_one, ell2TailVec_apply, Nat.succ_ne_zero, zero_add] at h0
      exact h0
    have hy0 : y 0 = 10 * r := by linarith
    rw [← hy_eq, hy0]
    dsimp [x, r]
    congr 2
    simp only [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num]
    ring
  have hrem_pos : ∀ n : ℕ, 0 < ‖xStar - S.proj n xStar‖ := fun n ↦ by
    have hr_pos : 0 < (2 : ℝ)⁻¹ ^ (n + 1) := by positivity
    have h0_lt : 0 < |(xStar - S.proj n xStar) 0| := by
      have hsub : xStar - S.proj n xStar = ell2TailVec - nsaProj n ell2TailVec := by
        dsimp [S, xStar]
        rw [nonSelfAdjointScheme_proj]
      have h0_eq : (xStar - S.proj n xStar) 0 = -((2 : ℝ)⁻¹ ^ (n + 1)) := by
        rw [hsub, ell2_sub_apply, nsaProj_coord]
        simp [ell2TailVec_apply]
      rw [h0_eq, abs_neg, abs_of_pos hr_pos]
      exact hr_pos
    exact h0_lt.trans_le (ell2_norm_apply_le (xStar - S.proj n xStar) 0)
  have hgt_six : ∀ n : ℕ, 6 * ‖xStar - S.proj n xStar‖ < ‖x n - xStar‖ := fun n ↦ by
    set r : ℝ := (2 : ℝ)⁻¹ ^ (n + 1)
    have hr_pos : 0 < r := by positivity
    let b : ℕ → ℝ := fun m ↦
      if m = 0 then r ^ 2 else if m ≤ n then 0 else r ^ 2 * (1 / 4 : ℝ) ^ (m - (n + 1))
    have hcoord_sq : ∀ m : ℕ, ((xStar - S.proj n xStar) m) ^ 2 = b m := fun m ↦ by
      have hsub : xStar - S.proj n xStar = ell2TailVec - nsaProj n ell2TailVec := by
        dsimp [S, xStar]
        rw [nonSelfAdjointScheme_proj]
      rw [hsub, ell2_sub_apply, nsaProj_coord]
      simp only [ell2TailVec_apply]
      dsimp [b]
      by_cases hm0 : m = 0
      · subst hm0
        simp only [↓reduceIte, zero_add, zero_sub]
        dsimp [r]
        ring
      · simp only [hm0, ↓reduceIte]
        by_cases hmn : m ≤ n
        · simp [hmn]
        · simp only [hmn, ↓reduceIte, sub_zero]
          have hm_ge : n + 1 ≤ m := Nat.lt_of_not_ge hmn
          have hm_eq : m = (n + 1) + (m - (n + 1)) := (Nat.add_sub_cancel' hm_ge).symm
          conv_lhs => rw [hm_eq, pow_add]
          dsimp [r]
          rw [mul_pow]
          congr 1
          rw [← pow_mul, mul_comm (m - (n + 1)) 2, pow_mul]
          norm_num
    have hrem_sq : ‖xStar - S.proj n xStar‖ ^ 2 ≤ (7 / 3 : ℝ) * r ^ 2 := by
      rw [ell2_norm_sq_eq_tsum]
      refine Real.tsum_le_of_sum_le (fun _ ↦ sq_nonneg _) fun s ↦ ?_
      let K : ℕ := s.sup id + 1
      have hs_sub : s ⊆ Finset.range (n + 1 + K) := fun m hm ↦ by
        rw [Finset.mem_range]
        have hm_sup : m ≤ s.sup id := Finset.le_sup (f := id) hm
        omega
      have hsum_le : ∑ m ∈ s, ((xStar - S.proj n xStar) m) ^ 2 ≤
          ∑ m ∈ Finset.range (n + 1 + K), b m := by
        calc
          ∑ m ∈ s, ((xStar - S.proj n xStar) m) ^ 2
            = ∑ m ∈ s, b m := Finset.sum_congr rfl fun m _ ↦ hcoord_sq m
          _ ≤ ∑ m ∈ Finset.range (n + 1 + K), b m :=
              Finset.sum_le_sum_of_subset_of_nonneg hs_sub fun m _ _ ↦ by
                dsimp [b]; split_ifs <;> positivity
      have hhead : ∑ m ∈ Finset.range (n + 1), b m = r ^ 2 := by
        rw [Finset.sum_eq_single 0]
        · simp [b]
        · intro m hm hm0
          rw [Finset.mem_range] at hm
          have hmn : m ≤ n := Nat.lt_succ_iff.mp hm
          simp [b, hm0, hmn]
        · intro h0
          exact False.elim (h0 (Finset.mem_range.mpr (Nat.succ_pos n)))
      have htail : ∑ j ∈ Finset.range K, b (n + 1 + j) ≤ (4 / 3 : ℝ) * r ^ 2 := by
        have hcongr : ∑ j ∈ Finset.range K, b (n + 1 + j) =
            r ^ 2 * ∑ j ∈ Finset.range K, (1 / 4 : ℝ) ^ j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hnot_le : ¬ (n + 1 + j ≤ n) := by omega
          simp [b, hnot_le]
        rw [hcongr, geom_quarter_sum]
        have hpow_nonneg : 0 ≤ (1 / 4 : ℝ) ^ K := by positivity
        nlinarith [sq_nonneg r]
      have hsplit := Finset.sum_range_add b (n + 1) K
      linarith
    have hxn_lower : 10 * r ≤ ‖x n - xStar‖ := by
      have hsub : x n - xStar =
          ((9 * ((2 : ℝ)⁻¹ ^ (n + 1))) • ell2Basis 0 + nsaProj n ell2TailVec) - ell2TailVec := by
        dsimp [x, S, xStar]
        rw [nonSelfAdjointScheme_proj]
      have h0 : (x n - xStar) 0 = 10 * r := by
        rw [hsub, ell2_sub_apply, ell2_add_apply, ell2_smul_apply, ell2Basis_apply, nsaProj_coord]
        simp only [↓reduceIte, mul_one, ell2TailVec_apply, Nat.succ_ne_zero, zero_add, sub_zero]
        dsimp [r]
        ring
      have hle := ell2_norm_apply_le (x n - xStar) 0
      rw [h0, abs_of_pos (by positivity)] at hle
      exact hle
    have hsq_lt : (6 * ‖xStar - S.proj n xStar‖) ^ 2 < ‖x n - xStar‖ ^ 2 := by
      have h1 : (6 * ‖xStar - S.proj n xStar‖) ^ 2 ≤ 84 * r ^ 2 := by
        rw [mul_pow]
        linarith
      have h2 : 100 * r ^ 2 ≤ ‖x n - xStar‖ ^ 2 := by nlinarith [hr_pos]
      linarith [sq_pos_of_pos hr_pos, h1, h2]
    exact (sq_lt_sq₀ (by positivity) (norm_nonneg _)).mp hsq_lt
  have hx_tendsto : Tendsto x atTop (𝓝 xStar) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hproj_lim : Tendsto (fun n ↦ ‖S.proj n xStar - xStar‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp (S.tendsto_proj xStar)
    have hr_lim : Tendsto (fun n ↦ 9 * (2 : ℝ)⁻¹ ^ (n + 1)) atTop (𝓝 0) := by
      have hpow : Tendsto (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa only [Function.comp_def, mul_zero] using
        (hpow.comp (tendsto_add_atTop_nat 1)).const_mul 9
    refine squeeze_zero (g := fun n ↦ 9 * (2 : ℝ)⁻¹ ^ (n + 1) + ‖S.proj n xStar - xStar‖)
      (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) ?_
    · calc
        ‖x n - xStar‖ = ‖((9 * (2 : ℝ)⁻¹ ^ (n + 1)) • ell2Basis 0) + (S.proj n xStar - xStar)‖ := by
            dsimp [x]; congr 1; abel
        _ ≤ ‖(9 * (2 : ℝ)⁻¹ ^ (n + 1)) • ell2Basis 0‖ + ‖S.proj n xStar - xStar‖ :=
            norm_add_le _ _
        _ = 9 * (2 : ℝ)⁻¹ ^ (n + 1) + ‖S.proj n xStar - xStar‖ := by
            rw [norm_smul, norm_ell2Basis, mul_one, Real.norm_of_nonneg (by positivity)]
    · simpa only [add_zero] using hr_lim.add hproj_lim
  refine ⟨S, T, f, xStar, L, hloc, ⟨x, fun n ↦ ⟨hx_fp n, hx_uniq n, hrem_pos n, hgt_six n⟩,
    hx_tendsto⟩, ?_⟩
  rintro ⟨ε, hε_lim, hbound⟩
  have hlt5 : ∀ᶠ n in atTop, ε n < 5 := hε_lim.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨n, hεn, x_n, hfpn, hle⟩ := (hlt5.and hbound).exists
  have hxeq : x_n = x n := hx_uniq n x_n hfpn
  rw [hxeq] at hle
  have hrem_n := hrem_pos n
  have hgt_n := hgt_six n
  have hlt6 : (1 + ε n) * ‖xStar - S.proj n xStar‖ < 6 * ‖xStar - S.proj n xStar‖ :=
    mul_lt_mul_of_pos_right (by linarith) hrem_n
  linarith

end NonSelfAdjointSharpness

end Papers.arxiv_2406_12264
