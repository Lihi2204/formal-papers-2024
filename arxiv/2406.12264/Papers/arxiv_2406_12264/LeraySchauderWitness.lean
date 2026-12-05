module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emanuele Zappala, "Projection Methods for
   Operator Learning and Universal Approximation", arXiv:2406.12264 (v5),
   https://arxiv.org/abs/2406.12264. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Papers.arxiv_2406_12264.LeraySchauder

/-!
# Infinite-Dimensional Banach Space Witness for Leray–Schauder Operator Learning

This module instantiates the Leray–Schauder universal operator approximation theorems of
`Papers.arxiv_2406_12264.LeraySchauder` on the complete infinite-dimensional Hilbert sequence
space `lp (fun _ : ℕ ↦ ℝ) 2` for the nonlinear, non-uniformly-continuous coordinatewise squaring
operator `ell2SqOp` over the infinite-dimensional compact harmonic sequence set
`ell2HarmonicCompact`.

## Main declarations

- `Papers.arxiv_2406_12264.memℓp_sq`,
  `Papers.arxiv_2406_12264.ell2SqOp`,
  `Papers.arxiv_2406_12264.continuous_ell2SqOp`,
  `Papers.arxiv_2406_12264.not_uniformContinuous_ell2SqOp`:
  coordinatewise squaring operator on `ℓ²(ℕ, ℝ)` and proof of its continuity and failure of global
  uniform continuity.
- `Papers.arxiv_2406_12264.ell2HarmonicCompact`,
  `Papers.arxiv_2406_12264.isCompact_ell2HarmonicCompact`,
  `Papers.arxiv_2406_12264.not_finiteDimensional_span_ell2HarmonicCompact`:
  compact subset of `ℓ²(ℕ, ℝ)` spanning an infinite-dimensional subspace.
- `Papers.arxiv_2406_12264.exists_infinite_dim_leraySchauder_witness`:
  joint non-vacuity witness for `leraySchauderUniversal_singleHiddenLayer` on `ℓ²(ℕ, ℝ)`.

## Source correspondence

From `Projection_operator_arXiv_v5.tex`
(`arXiv:2406.12264v5`):

- Non-degenerate Banach-space instantiation of `Theorem 2.2` and
  `Corollary 2.3` (Section 2, lines 303–325): `exists_infinite_dim_leraySchauder_witness`.
-/

public section

open scoped BigOperators ENNReal
open NeuralNetwork

namespace Papers.arxiv_2406_12264

section InfiniteDimWitness

/-- Coordinatewise squaring preserves `ℓ²(ℕ, ℝ)` membership. -/
theorem memℓp_sq (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    Memℓp (fun k : ℕ ↦ (x k) ^ 2) 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  have hx := (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mp x.2
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hx ⊢
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_) (hx.mul_left (‖x‖ ^ 2))
  have hk : |x k| ≤ ‖x‖ := by
    simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) x k
  have hk_sq : |x k| ^ 2 ≤ ‖x‖ ^ 2 :=
    sq_le_sq.mpr (by simpa [abs_of_nonneg (norm_nonneg x)] using hk)
  rw [Real.norm_eq_abs, abs_pow, show (|x k| ^ 2) ^ 2 = |x k| ^ 2 * |x k| ^ 2 by ring]
  exact mul_le_mul_of_nonneg_right hk_sq (sq_nonneg _)

/-- Concrete nonlinear operator `T(x)_k = (x_k)^2` on the infinite-dimensional real Banach space
`lp (fun _ : ℕ ↦ ℝ) 2`. -/
@[expose] noncomputable def ell2SqOp (x : lp (fun _ : ℕ ↦ ℝ) 2) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  ⟨fun k ↦ (x k) ^ 2, memℓp_sq x⟩

lemma ell2SqOp_def (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    ell2SqOp x = ⟨fun k ↦ (x k) ^ 2, memℓp_sq x⟩ := rfl

@[simp, grind =]
lemma ell2SqOp_apply (x : lp (fun _ : ℕ ↦ ℝ) 2) (k : ℕ) :
    ell2SqOp x k = (x k) ^ 2 := rfl

/-- Local Lipschitz bound `‖ell2SqOp x - ell2SqOp y‖ ≤ ‖x + y‖ * ‖x - y‖` on `ℓ²(ℕ, ℝ)`. -/
theorem norm_ell2SqOp_sub_le (x y : lp (fun _ : ℕ ↦ ℝ) 2) :
    ‖ell2SqOp x - ell2SqOp y‖ ≤ ‖x + y‖ * ‖x - y‖ := by
  refine lp.norm_le_of_forall_sum_le (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun s ↦ ?_
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  have hterm : ∀ k : ℕ, ‖(ell2SqOp x - ell2SqOp y) k‖ ^ 2 ≤
      ‖x + y‖ ^ 2 * ‖(x - y) k‖ ^ 2 := fun k ↦ by
    have hsum_k : |(x + y) k| ≤ ‖x + y‖ := by
      simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (x + y) k
    have hsum_sq : |(x + y) k| ^ 2 ≤ ‖x + y‖ ^ 2 :=
      sq_le_sq.mpr (by simpa [abs_of_nonneg (norm_nonneg (x + y))] using hsum_k)
    simp only [lp.coeFn_sub, lp.coeFn_add, Pi.sub_apply, Pi.add_apply, ell2SqOp_apply,
      Real.norm_eq_abs] at hsum_sq ⊢
    rw [show x k ^ 2 - y k ^ 2 = (x k + y k) * (x k - y k) by ring, abs_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right hsum_sq (sq_nonneg _)
  calc
    ∑ k ∈ s, ‖(ell2SqOp x - ell2SqOp y) k‖ ^ 2
      ≤ ∑ k ∈ s, ‖x + y‖ ^ 2 * ‖(x - y) k‖ ^ 2 := Finset.sum_le_sum fun k _ ↦ hterm k
    _ = ‖x + y‖ ^ 2 * ∑ k ∈ s, ‖(x - y) k‖ ^ 2 := (Finset.mul_sum _ _ _).symm
    _ ≤ ‖x + y‖ ^ 2 * ‖x - y‖ ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        simpa [ENNReal.toReal_ofNat, Real.rpow_two] using
          lp.sum_rpow_le_norm_rpow (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (x - y) s
    _ = (‖x + y‖ * ‖x - y‖) ^ 2 := (mul_pow _ _ 2).symm

/-- `ell2SqOp` is continuous on the entire Banach space `lp (fun _ : ℕ ↦ ℝ) 2`. -/
theorem continuous_ell2SqOp : Continuous ell2SqOp := by
  rw [Metric.continuous_iff]
  intro x η hη
  let M : ℝ := 2 * ‖x‖ + 2
  have hM : 0 < M := by positivity
  refine ⟨min 1 (η / M), lt_min one_pos (div_pos hη hM), fun {y} hy ↦ ?_⟩
  rw [dist_eq_norm, norm_sub_rev] at hy
  have hy1 : ‖x - y‖ < 1 := hy.trans_le (min_le_left _ _)
  have hyη : ‖x - y‖ < η / M := hy.trans_le (min_le_right _ _)
  have hxy_sum : ‖x + y‖ ≤ M := by
    have hsplit : x + y = (x + x) - (x - y) := by abel
    have h1 : ‖x + y‖ ≤ ‖x + x‖ + ‖x - y‖ := hsplit ▸ norm_sub_le (x + x) (x - y)
    have h2 : ‖x + x‖ ≤ ‖x‖ + ‖x‖ := norm_add_le x x
    dsimp [M]
    linarith
  rw [dist_eq_norm, norm_sub_rev]
  calc
    ‖ell2SqOp x - ell2SqOp y‖ ≤ ‖x + y‖ * ‖x - y‖ := norm_ell2SqOp_sub_le x y
    _ ≤ M * ‖x - y‖ := mul_le_mul_of_nonneg_right hxy_sum (norm_nonneg _)
    _ < M * (η / M) := mul_lt_mul_of_pos_left hyη hM
    _ = η := mul_div_cancel₀ η hM.ne'

/-- `ell2SqOp` is genuinely nonlinear and not globally uniformly continuous on `ℓ²(ℕ, ℝ)`. -/
theorem not_uniformContinuous_ell2SqOp : ¬ UniformContinuous ell2SqOp := by
  rw [Metric.uniformContinuous_iff]
  push Not
  refine ⟨1, one_pos, fun δ hδ ↦ ?_⟩
  let e₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  let c : ℝ := 2 / δ
  let d : ℝ := δ / 2
  have hd_pos : 0 < d := half_pos hδ
  refine ⟨(c + d) • e₀, c • e₀, ?_, ?_⟩
  · rw [dist_eq_norm, ← sub_smul, norm_smul, he₀_norm, mul_one, add_sub_cancel_left,
      Real.norm_of_nonneg hd_pos.le]
    exact half_lt_self hδ
  · have hcoord : 1 ≤ |(ell2SqOp ((c + d) • e₀) - ell2SqOp (c • e₀)) 0| := by
      simp only [lp.coeFn_sub, Pi.sub_apply, ell2SqOp_apply, lp.coeFn_smul, Pi.smul_apply,
        smul_eq_mul, e₀, lp.single_apply_self, mul_one]
      have hpos : 1 ≤ (c + d) ^ 2 - c ^ 2 := by
        have hcd : 2 * c * d = 2 := by
          dsimp [c, d]
          field_simp [hδ.ne']
        have hexp : (c + d) ^ 2 - c ^ 2 = 2 * c * d + d ^ 2 := by ring
        rw [hexp, hcd]
        linarith [sq_nonneg d]
      exact hpos.trans (le_abs_self _)
    rw [dist_eq_norm]
    exact hcoord.trans (by
      simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
        (ell2SqOp ((c + d) • e₀) - ell2SqOp (c • e₀)) 0)

/-- Infinite-dimensional compact subset `{0} ∪ { (k + 1)⁻¹ e_k | k ∈ ℕ }` of `ℓ²(ℕ, ℝ)`. -/
@[expose] noncomputable def ell2HarmonicCompact : Set (lp (fun _ : ℕ ↦ ℝ) 2) :=
  insert 0 (Set.range fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ • lp.single 2 k (1 : ℝ))

lemma ell2HarmonicCompact_def :
    ell2HarmonicCompact =
      insert 0 (Set.range fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ • lp.single 2 k (1 : ℝ)) := rfl

/-- `ell2HarmonicCompact` is compact in `lp (fun _ : ℕ ↦ ℝ) 2`. -/
theorem isCompact_ell2HarmonicCompact : IsCompact ell2HarmonicCompact := by
  rw [ell2HarmonicCompact_def]
  refine Filter.Tendsto.isCompact_insert_range (x := 0) ?_
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hnorm :
      (fun k : ℕ ↦ ‖((k : ℝ) + 1)⁻¹ • (lp.single 2 k (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2) - 0‖) =
        fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ := by
    ext k
    have hpos : 0 < (k : ℝ) + 1 := by positivity
    have hek : ‖(lp.single 2 k (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2)‖ = 1 := by simp
    rw [sub_zero, norm_smul, hek, mul_one, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
  rw [hnorm]
  exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

/-- `ell2HarmonicCompact` spans an infinite-dimensional subspace of `lp (fun _ : ℕ ↦ ℝ) 2`, so it
is not contained in any finite-dimensional subspace. -/
theorem not_finiteDimensional_span_ell2HarmonicCompact :
    ¬ FiniteDimensional ℝ (Submodule.span ℝ ell2HarmonicCompact) := by
  let V := Submodule.span ℝ ell2HarmonicCompact
  have hsingle_mem : ∀ k : ℕ, lp.single 2 k (1 : ℝ) ∈ V := fun k ↦ by
    have hk_ne : (k : ℝ) + 1 ≠ 0 := by positivity
    have hmem : ((k : ℝ) + 1)⁻¹ • lp.single 2 k (1 : ℝ) ∈ ell2HarmonicCompact :=
      Set.mem_insert_of_mem 0 ⟨k, rfl⟩
    simpa [smul_smul, mul_inv_cancel₀ hk_ne] using
      Submodule.smul_mem V ((k : ℝ) + 1) (Submodule.subset_span hmem)
  let basisSeq : ℕ → V := fun k ↦ ⟨lp.single 2 k (1 : ℝ), hsingle_mem k⟩
  have hli : LinearIndependent ℝ basisSeq := by
    rw [linearIndependent_iff']
    intro s g hg i hi
    let ev : lp (fun _ : ℕ ↦ ℝ) 2 →+ ℝ :=
      { toFun := fun u ↦ u i
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl }
    have hsum0 : (∑ j ∈ s, g j • (basisSeq j : lp (fun _ : ℕ ↦ ℝ) 2)) = 0 := by
      simpa only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_zero] using
        congrArg Subtype.val hg
    have hval : ∑ j ∈ s, ev (g j • (basisSeq j : lp (fun _ : ℕ ↦ ℝ) 2)) = 0 := by
      rw [← map_sum, hsum0, map_zero]
    rw [Finset.sum_eq_single i] at hval
    · change g i * (lp.single 2 i (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2) i = 0 at hval
      rw [lp.single_apply_self, mul_one] at hval
      exact hval
    · intro j _ hji
      change g j * (lp.single 2 j (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2) i = 0
      rw [lp.single_apply, Pi.single_eq_of_ne hji.symm, mul_zero]
    · intro hni
      exact False.elim (hni hi)
  intro hfin
  have hli_fin : LinearIndependent ℝ (fun i : Fin (Module.finrank ℝ V + 1) ↦ basisSeq i) :=
    hli.comp (fun i : Fin (Module.finrank ℝ V + 1) ↦ (i : ℕ)) Fin.val_injective
  have hcard := hli_fin.fintype_card_le_finrank
  rw [Fintype.card_fin] at hcard
  omega

/-- **Infinite-Dimensional Banach Space Non-Vacuity Witness**: on the complete infinite-dimensional
sequence space `X = lp (fun _ : ℕ ↦ ℝ) 2`, the nonlinear, non-uniformly-continuous operator
`ell2SqOp` over the infinite-dimensional compact set `ell2HarmonicCompact` admits a
single-hidden-layer Leray–Schauder neural operator approximation within every `ε > 0`. -/
theorem exists_infinite_dim_leraySchauder_witness {ε : ℝ} (hε : 0 < ε) :
    CompleteSpace (lp (fun _ : ℕ ↦ ℝ) 2) ∧
    ¬ FiniteDimensional ℝ (Submodule.span ℝ ell2HarmonicCompact) ∧
    IsCompact ell2HarmonicCompact ∧
    Continuous ell2SqOp ∧
    ¬ UniformContinuous ell2SqOp ∧
    ∃ (n m : ℕ) (E_n E_m : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
      (V : Set (lp (fun _ : ℕ ↦ ℝ) 2)) (P_n : lp (fun _ : ℕ ↦ ℝ) 2 → E_n),
      FiniteDimensional ℝ E_n ∧ FiniteDimensional ℝ E_m ∧
      Nonempty (E_n ≃L[ℝ] EuclideanSpace ℝ (Fin n)) ∧
      Nonempty (E_m ≃L[ℝ] EuclideanSpace ℝ (Fin m)) ∧
      IsOpen V ∧ ell2HarmonicCompact ⊆ V ∧ ContinuousOn P_n V ∧
      ∀ (φ_n : E_n ≃L[ℝ] EuclideanSpace ℝ (Fin n))
        (φ_m : E_m ≃L[ℝ] EuclideanSpace ℝ (Fin m)),
        ∃ (f_nm : ANN) (hin : f_nm.inDim = n) (hout : f_nm.outDim = m),
          f_nm.hiddenLength = 1 ∧
          ∀ x ∈ ell2HarmonicCompact,
            ‖ell2SqOp x -
              (φ_m.symm (realizeEuclid f_nm Real.sigmoid hin hout (φ_n (P_n x))) :
                lp (fun _ : ℕ ↦ ℝ) 2)‖ < ε :=
  ⟨inferInstance, not_finiteDimensional_span_ell2HarmonicCompact, isCompact_ell2HarmonicCompact,
    continuous_ell2SqOp, not_uniformContinuous_ell2SqOp,
    leraySchauderUniversal_singleHiddenLayer isCompact_ell2HarmonicCompact continuous_ell2SqOp hε⟩

end InfiniteDimWitness

end Papers.arxiv_2406_12264
