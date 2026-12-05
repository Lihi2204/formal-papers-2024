module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Papers.arxiv_2404_17577.CorrelationDecay
public import Papers.arxiv_2404_17577.DecayBounds
public import Papers.arxiv_2404_17577.LocalAlgebra
public import Papers.arxiv_2404_17577.SemigroupAppendix
public import Papers.arxiv_2404_17577.Setup
public import Papers.arxiv_2404_17577.SpatiallyDecayingStates
public import Papers.arxiv_2404_17577.SpinSystem
public import Papers.arxiv_2404_17577.StrictlyLocalPoly
public import TauCeti.Analysis.CStarAlgebra.State.Space

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric B. Roon, Robert Sims, "On
   Quasi-Locality and Decay of Correlations for Long-Range Models of Open Quantum Spin Systems",
   arXiv:2404.17577, https://arxiv.org/abs/2404.17577, DOI:
   https://doi.org/10.1088/1751-8121/ad8609. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

/-!
# Dynamical Fixed-Point Correlation Decay (`arxiv-2404.17577`)

Section 3.2 steady-state definitions, Appendix Corollary, and correlation decay bounds:
- `IsLocalDynamicalFixedPoint` (`def:steadystate`, `(1059)-(1062)`) and
  `IsLocalDynamicalFixedPoint.unique`.
- `cor_exponential_local_steady_state` (Appendix Corollary, `L1216–1226`).
- `thm_steadystate1` (`thm:steadystate1`, `(1080)`).
- `lem_gen_fp_dec` (`lem:gen_fp_dec`, `(1116)-(1119)`) and `lem_gen_fp_dec_exp_bound` (`(1123)`).
- `lem_poly_cor_dec_2` (`lem:poly_cor_dec_2`, `(eqn:dss_power_law)`, `(1163)-(1169)`).

## Source correspondence

Cites `RoonSims_26.04.2024.tex` (`arXiv:2404.17577`):
- `\label{def:steadystate}`, `(1059)-(1062)`: `IsLocalDynamicalFixedPoint`.
- Appendix Corollary (`L1216–1226`): `cor_exponential_local_steady_state`.
- `\label{thm:steadystate1}`, `(1080)`: `thm_steadystate1`.
- `\label{lem:gen_fp_dec}`, `(1116)-(1124)`: `lem_gen_fp_dec`, `lem_gen_fp_dec_exp_bound`.
- `\label{lem:poly_cor_dec_2}`, `(1163)-(1169)`: `lem_poly_cor_dec_2`.

## Formalization Notes

In `lem_poly_cor_dec_2`, the constant `C = slPolyConst Γ κ ν α ε δ` inherits the `(840)` vs
`(880)` factor-of-`2` discrepancy from `thm:sl_app_poly_dec`, and the proof routes the product
evolution bound through `lem_poly_cor_dec_decoupled` and `thm_g_decaying_product_state`
(see `SpatiallyDecayingCounterexample.lean`).
-/

public section

noncomputable section

open scoped CStarAlgebra ComplexOrder MatrixOrder Topology
open Filter MeasureTheory

namespace Papers.arxiv_2404_17577

/-! ### 1. Dynamical fixed-points (`def:steadystate`), Appendix Corollary, and `thm:steadystate1` -/

section DynamicalFixedPoints

variable {Γ : Type*} [DecidableEq Γ] {S : Γ → Type*}
  [∀ x, Fintype (S x)] [∀ x, DecidableEq (S x)]

private lemma norm_localInclusion_le' {X Λ : Finset Γ} (h : X ⊆ Λ) (A : LocalAlg S X) :
    ‖localInclusion h A‖ ≤ ‖A‖ :=
  NonUnitalStarAlgHom.norm_apply_le (localInclusion h) A

/-- **Definition (`def:steadystate`, `(1059)-(1062)`)**: a state `π` on `LocalAlg S Λ` is a local
dynamical fixed-point of `ℒ` with convergence governed by `g : ℝ → ℝ` if `π ∘ T_t^Λ = π` for all
`t ≥ 0`, `g(t) ∈ [0, 2]`, and `|(π - ω)(T_t^Λ(A))| ≤ g(t) ‖A‖` for all states `ω`, `A`, `t ≥ 0`. -/
structure IsLocalDynamicalFixedPoint (ℒ : DissipativeInteraction S) (Λ : Finset Γ)
    (π : WeakDual ℂ (LocalAlg S Λ)) (g : ℝ → ℝ) : Prop where
  isState : π ∈ TauCeti.stateSpace (LocalAlg S Λ)
  invariant : ∀ t : ℝ, 0 ≤ t → ∀ A : LocalAlg S Λ, π (qdsSemigroup ℒ Λ t A) = π A
  mem_Icc : ∀ t : ℝ, 0 ≤ t → g t ∈ Set.Icc (0 : ℝ) 2
  conv_le : ∀ t : ℝ, 0 ≤ t → ∀ ω ∈ TauCeti.stateSpace (LocalAlg S Λ), ∀ A : LocalAlg S Λ,
    ‖π (qdsSemigroup ℒ Λ t A) - ω (qdsSemigroup ℒ Λ t A)‖ ≤ g t * ‖A‖

/-- Uniqueness remark (`L1069-1070`): if `g(t) → 0` as `t → ∞`, then `π` is the unique invariant
state of `T_t^Λ`. -/
lemma IsLocalDynamicalFixedPoint.unique {ℒ : DissipativeInteraction S} {Λ : Finset Γ}
    {π ω : WeakDual ℂ (LocalAlg S Λ)} {g : ℝ → ℝ}
    (hπ : IsLocalDynamicalFixedPoint ℒ Λ π g) (hg : Filter.Tendsto g Filter.atTop (𝓝 0))
    (hω_state : ω ∈ TauCeti.stateSpace (LocalAlg S Λ))
    (hω_inv : ∀ t : ℝ, 0 ≤ t → ∀ A : LocalAlg S Λ, ω (qdsSemigroup ℒ Λ t A) = ω A) :
    ω = π := by
  refine DFunLike.ext _ _ fun A ↦ ?_
  have hle : ∀ t : ℝ, 0 ≤ t → ‖π A - ω A‖ ≤ g t * ‖A‖ := fun t ht ↦ by
    rw [← hπ.invariant t ht A, ← hω_inv t ht A]
    exact hπ.conv_le t ht ω hω_state A
  have htend : Filter.Tendsto (fun t : ℝ ↦ g t * ‖A‖) Filter.atTop (𝓝 0) := by
    simpa using hg.mul_const ‖A‖
  have hnorm0 : ‖π A - ω A‖ ≤ 0 :=
    ge_of_tendsto htend (Filter.eventually_atTop.mpr ⟨0, fun t ht ↦ hle t ht⟩)
  have hzero : π A - ω A = 0 := norm_le_zero_iff.mp hnorm0
  exact (sub_eq_zero.mp hzero).symm

private def cbToCLM' {Λ : Finset Γ} :
    CompletelyBoundedMap ℂ (LocalAlg S Λ) (LocalAlg S Λ) →L[ℂ]
      (LocalAlg S Λ →L[ℂ] LocalAlg S Λ) :=
  LinearMap.mkContinuous
    { toFun := fun Φ ↦ Φ.toContinuousLinearMap
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp }
    1
    (fun Φ ↦ by simpa using CompletelyBoundedMap.norm_coe_le_norm Φ)

private lemma qdsSemigroup_toCLM_eq_exp (ℒ : DissipativeInteraction S) (Λ : Finset Γ) (t : ℝ) :
    (qdsSemigroup ℒ Λ t).toContinuousLinearMap =
      NormedSpace.exp ((t : ℂ) • (finVolGen ℒ Λ).toContinuousLinearMap) := by
  have hpow (k : ℕ) :
      ((((t : ℂ) • finVolGen ℒ Λ) ^ k).toContinuousLinearMap) =
        ((t : ℂ) • (finVolGen ℒ Λ).toContinuousLinearMap) ^ k := by
    induction k with
    | zero => ext A : 1; rfl
    | succ k ih =>
      rw [pow_succ', pow_succ']
      ext A : 1
      change ((t : ℂ) • finVolGen ℒ Λ) ((((t : ℂ) • finVolGen ℒ Λ) ^ k) A) =
        ((t : ℂ) • (finVolGen ℒ Λ).toContinuousLinearMap)
          ((((t : ℂ) • (finVolGen ℒ Λ).toContinuousLinearMap) ^ k) A)
      rw [← ih]; rfl
  have hsumL := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ)
    ((t : ℂ) • finVolGen ℒ Λ)).mapL (cbToCLM' (S := S) (Λ := Λ))
  have hsumR := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ)
    ((t : ℂ) • (finVolGen ℒ Λ).toContinuousLinearMap)
  have hcongr :
      (fun k : ℕ ↦ cbToCLM' ((k.factorial⁻¹ : ℂ) • ((t : ℂ) • finVolGen ℒ Λ) ^ k)) =
      fun k : ℕ ↦ (k.factorial⁻¹ : ℂ) • ((t : ℂ) • (finVolGen ℒ Λ).toContinuousLinearMap) ^ k := by
    funext k
    change ((k.factorial⁻¹ : ℂ) • ((t : ℂ) • finVolGen ℒ Λ) ^ k).toContinuousLinearMap = _
    rw [← hpow k]; ext A : 1; rfl
  rw [hcongr] at hsumL
  rw [qdsSemigroup_def, qdsSubSemigroup_def, ← finVolGen_def]
  exact hsumL.unique hsumR

private lemma qdsSemigroup_pos (ℒ : DissipativeInteraction S) (Λ : Finset Γ) {t : ℝ}
    (ht : 0 ≤ t) {A : LocalAlg S Λ} (hA : 0 ≤ A) :
    0 ≤ qdsSemigroup ℒ Λ t A := by
  let M : CStarMatrix (Fin 1) (Fin 1) (LocalAlg S Λ) :=
    CStarMatrix.ofMatrix <| Matrix.of fun _ _ ↦ A
  have hM : 0 ≤ M := by
    rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]
    intro x
    simp only [Fin.sum_univ_one, M, CStarMatrix.ofMatrix_apply, Matrix.of_apply]
    exact star_left_conjugate_nonneg hA (x 0)
  have hmap := qdsSubSemigroup_isCompletelyPositive ℒ Λ Λ.powerset ht 1 M hM
  have h1 := (CStarMatrix.nonneg_iff_forall_sum_nonneg.mp hmap) (fun _ ↦ (1 : LocalAlg S Λ))
  simpa [M, CStarMatrix.map_apply, CStarMatrix.ofMatrix_apply, Matrix.of_apply,
    qdsSemigroup_def] using h1

/-- **Appendix Corollary (`L1216-1226`)**: on a finite-volume spin algebra `LocalAlg S Λ`, `π` is
a local dynamical fixed-point with vanishing convergence function `g(t) → 0` if and only if `π` is
invariant and all states converge to `π` exponentially fast in norm. -/
theorem cor_exponential_local_steady_state
    (ℒ : DissipativeInteraction S) (Λ : Finset Γ)
    {π : WeakDual ℂ (LocalAlg S Λ)} (hπ_state : π ∈ TauCeti.stateSpace (LocalAlg S Λ)) :
    (∃ g : ℝ → ℝ, IsLocalDynamicalFixedPoint ℒ Λ π g ∧
        Filter.Tendsto g Filter.atTop (𝓝 0)) ↔
    ((∀ t : ℝ, 0 ≤ t → ∀ A : LocalAlg S Λ, π (qdsSemigroup ℒ Λ t A) = π A) ∧
      ∃ c : ℝ, 0 < c ∧ ∃ γ : ℝ, 0 < γ ∧
        ∀ t : ℝ, 0 ≤ t → ∀ ψ ∈ TauCeti.stateSpace (LocalAlg S Λ), ∀ A : LocalAlg S Λ,
          ‖π (qdsSemigroup ℒ Λ t A) - ψ (qdsSemigroup ℒ Λ t A)‖ ≤
            c * ‖A‖ * Real.exp (-γ * t)) := by
  let L : LocalAlg S Λ →L[ℂ] LocalAlg S Λ := (finVolGen ℒ Λ).toContinuousLinearMap
  have hT_eq : ∀ (t : ℝ) (A : LocalAlg S Λ),
      NormedSpace.exp ((t : ℂ) • L) A = qdsSemigroup ℒ Λ t A := fun t A ↦ by
    rw [← qdsSemigroup_toCLM_eq_exp ℒ Λ t]; rfl
  have h1 : ∀ t : ℝ, 0 ≤ t → NormedSpace.exp ((t : ℂ) • L) 1 = 1 := fun t _ ↦ by
    rw [hT_eq, qdsSemigroup_def, qdsSubSemigroup_one]
  have hpos : ∀ t : ℝ, 0 ≤ t → ∀ A : LocalAlg S Λ, 0 ≤ A →
      0 ≤ NormedSpace.exp ((t : ℂ) • L) A := fun t ht A hA ↦ by
    rw [hT_eq]; exact qdsSemigroup_pos ℒ Λ ht hA
  constructor
  · rintro ⟨g, hfp, hgtend⟩
    have hdfp : IsDynamicalFixedPoint (fun t : ℝ ↦ NormedSpace.exp ((t : ℂ) • L)) π := by
      rw [isDynamicalFixedPoint_iff]
      refine ⟨hfp.isState, fun t ht A ↦ by rw [hT_eq]; exact hfp.invariant t ht A,
        g, fun t ht ↦ (hfp.mem_Icc t ht).1, hgtend, fun t ht ψ hψ A ↦ ?_⟩
      rw [hT_eq, norm_sub_rev, mul_comm]
      exact hfp.conv_le t ht ψ hψ A
    obtain ⟨c, γ, P, hc, hγ, _, hPrank, hPbd⟩ :=
      (thm_exponential_steady_state L h1 hpos).mp ⟨π, hdfp⟩
    have hPtend : Filter.Tendsto (fun t : NNReal ↦ precompSemigroup L (t : ℝ))
        Filter.atTop (𝓝 P) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hexp0 : Filter.Tendsto (fun t : NNReal ↦ c * Real.exp (-γ * (t : ℝ)))
          Filter.atTop (𝓝 0) := by
        have hlin : Filter.Tendsto (fun t : NNReal ↦ -γ * (t : ℝ)) Filter.atTop Filter.atBot :=
          (Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hγ)
            (NNReal.tendsto_coe_atTop.mpr tendsto_id))
        simpa using (Real.tendsto_exp_atBot.comp hlin).const_mul c
      exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ hPbd t t.2) hexp0
    obtain ⟨π', hπ'_state, hπ'_inv, hP_eq⟩ :=
      rankOneProj_eq_apply_one_smul_of_tendsto_precompSemigroup h1 hpos hPrank hPtend
    have hπ'_eq : π' = π := hfp.unique hgtend hπ'_state fun t ht A ↦ by
      rw [← hT_eq]; exact hπ'_inv t ht A
    rw [hπ'_eq] at hP_eq
    refine ⟨hfp.invariant, c, hc, γ, hγ, fun t ht ψ hψ A ↦ ?_⟩
    have hdiff : ((precompSemigroup L t - P) (WeakDual.toStrongDual ψ)) A =
        ψ (qdsSemigroup ℒ Λ t A) - π (qdsSemigroup ℒ Λ t A) := by
      rw [hfp.invariant t ht A]
      simp only [sub_apply, precompSemigroup_apply, hT_eq, hP_eq,
        TauCeti.map_one_of_mem_stateSpace hψ, one_smul, WeakDual.toStrongDual_apply]
    rw [norm_sub_rev, ← hdiff]
    calc ‖((precompSemigroup L t - P) (WeakDual.toStrongDual ψ)) A‖
        ≤ ‖(precompSemigroup L t - P) (WeakDual.toStrongDual ψ)‖ * ‖A‖ :=
          ((precompSemigroup L t - P) (WeakDual.toStrongDual ψ)).le_opNorm A
      _ ≤ (‖precompSemigroup L t - P‖ * ‖WeakDual.toStrongDual ψ‖) * ‖A‖ :=
          mul_le_mul_of_nonneg_right ((precompSemigroup L t - P).le_opNorm _) (norm_nonneg A)
      _ = ‖precompSemigroup L t - P‖ * ‖A‖ := by
          rw [TauCeti.norm_toStrongDual_of_mem_stateSpace hψ, mul_one]
      _ ≤ (c * Real.exp (-γ * t)) * ‖A‖ := mul_le_mul_of_nonneg_right (hPbd t ht) (norm_nonneg A)
      _ = c * ‖A‖ * Real.exp (-γ * t) := by ring
  · rintro ⟨hinv, c, hc, γ, hγ, hbd⟩
    refine ⟨fun t ↦ min 2 (c * Real.exp (-γ * t)), ?_, ?_⟩
    · refine ⟨hπ_state, hinv, fun t _ ↦ ⟨le_min (by norm_num) (by positivity), min_le_left _ _⟩,
        fun t ht ψ hψ A ↦ ?_⟩
      rw [min_mul_of_nonneg _ _ (norm_nonneg A)]
      refine le_min ?_ ((hbd t ht ψ hψ A).trans_eq (by ring))
      calc ‖π (qdsSemigroup ℒ Λ t A) - ψ (qdsSemigroup ℒ Λ t A)‖
          ≤ ‖π (qdsSemigroup ℒ Λ t A)‖ + ‖ψ (qdsSemigroup ℒ Λ t A)‖ := norm_sub_le _ _
        _ ≤ ‖qdsSemigroup ℒ Λ t A‖ + ‖qdsSemigroup ℒ Λ t A‖ :=
            add_le_add (TauCeti.norm_apply_le_of_mem_stateSpace hπ_state _)
              (TauCeti.norm_apply_le_of_mem_stateSpace hψ _)
        _ ≤ ‖A‖ + ‖A‖ :=
            add_le_add (norm_qdsSemigroup_apply_le ℒ Λ ht A) (norm_qdsSemigroup_apply_le ℒ Λ ht A)
        _ = 2 * ‖A‖ := by ring
    · have hexp0 : Filter.Tendsto (fun t : ℝ ↦ c * Real.exp (-γ * t)) Filter.atTop (𝓝 0) := by
        have hlin : Filter.Tendsto (fun t : ℝ ↦ -γ * t) Filter.atTop Filter.atBot :=
          Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hγ) tendsto_id
        simpa using (Real.tendsto_exp_atBot.comp hlin).const_mul c
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).min hexp0

/-- **Theorem (`thm:steadystate1`, `(1080)`)**: correlation bound for a local dynamical fixed-point
`π` in terms of any reference state `ω` and the convergence function `g`. -/
theorem thm_steadystate1 (ℒ : DissipativeInteraction S) {Λ X Y : Finset Γ}
    (hX : X ⊆ Λ) (hY : Y ⊆ Λ) {π : WeakDual ℂ (LocalAlg S Λ)} {g : ℝ → ℝ}
    (hπ : IsLocalDynamicalFixedPoint ℒ Λ π g) {ω : WeakDual ℂ (LocalAlg S Λ)}
    (hω : ω ∈ TauCeti.stateSpace (LocalAlg S Λ)) (A : LocalAlg S X) (B : LocalAlg S Y)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖π (localInclusion hX A * localInclusion hY B) -
        π (localInclusion hX A) * π (localInclusion hY B)‖ ≤
      ‖ω (qdsSemigroup ℒ Λ t (localInclusion hX A * localInclusion hY B)) -
          ω (qdsSemigroup ℒ Λ t (localInclusion hX A)) *
            ω (qdsSemigroup ℒ Λ t (localInclusion hY B))‖ +
        3 * ‖A‖ * ‖B‖ * g t := by
  let A_loc : LocalAlg S Λ := localInclusion hX A
  let B_loc : LocalAlg S Λ := localInclusion hY B
  let Bπ : LocalAlg S Λ := B_loc - π B_loc • (1 : LocalAlg S Λ)
  let Bω : LocalAlg S Λ := B_loc - ω (qdsSemigroup ℒ Λ t B_loc) • (1 : LocalAlg S Λ)
  have hA_norm : ‖A_loc‖ ≤ ‖A‖ := norm_localInclusion_le' hX A
  have hB_norm : ‖B_loc‖ ≤ ‖B‖ := norm_localInclusion_le' hY B
  have hBπ_norm : ‖Bπ‖ ≤ 2 * ‖B‖ := by
    have h1_le : ‖(1 : LocalAlg S Λ)‖ ≤ 1 := by
      have hsq : ‖(1 : LocalAlg S Λ)‖ * ‖(1 : LocalAlg S Λ)‖ = ‖(1 : LocalAlg S Λ)‖ := by
        rw [← CStarRing.norm_star_mul_self, star_one, one_mul]
      nlinarith [norm_nonneg (1 : LocalAlg S Λ)]
    have hsmul : ‖π B_loc • (1 : LocalAlg S Λ)‖ ≤ ‖B_loc‖ := by
      rw [norm_smul]
      calc ‖π B_loc‖ * ‖(1 : LocalAlg S Λ)‖
          ≤ ‖π B_loc‖ * 1 := mul_le_mul_of_nonneg_left h1_le (norm_nonneg _)
        _ = ‖π B_loc‖ := mul_one _
        _ ≤ ‖B_loc‖ := TauCeti.norm_apply_le_of_mem_stateSpace hπ.isState B_loc
    calc ‖Bπ‖ ≤ ‖B_loc‖ + ‖π B_loc • (1 : LocalAlg S Λ)‖ := norm_sub_le _ _
      _ ≤ ‖B_loc‖ + ‖B_loc‖ := add_le_add_right hsmul _
      _ ≤ 2 * ‖B‖ := by linarith
  have hABπ_norm : ‖A_loc * Bπ‖ ≤ 2 * ‖A‖ * ‖B‖ := by
    calc ‖A_loc * Bπ‖ ≤ ‖A_loc‖ * ‖Bπ‖ := norm_mul_le _ _
      _ ≤ ‖A‖ * (2 * ‖B‖) := mul_le_mul hA_norm hBπ_norm (norm_nonneg _) (norm_nonneg _)
      _ = 2 * ‖A‖ * ‖B‖ := by ring
  have hπ_corr : π (A_loc * B_loc) - π A_loc * π B_loc = π (A_loc * Bπ) := by
    simp only [Bπ, mul_sub, mul_smul_comm, mul_one, map_sub, map_smul, smul_eq_mul, mul_comm]
  have hω_corr : ω (qdsSemigroup ℒ Λ t (A_loc * Bω)) =
      ω (qdsSemigroup ℒ Λ t (A_loc * B_loc)) -
        ω (qdsSemigroup ℒ Λ t A_loc) * ω (qdsSemigroup ℒ Λ t B_loc) := by
    simp only [Bω, mul_sub, mul_smul_comm, mul_one, map_sub, map_smul, smul_eq_mul, mul_comm]
  have hB_rel : Bπ = Bω - (π (qdsSemigroup ℒ Λ t B_loc) - ω (qdsSemigroup ℒ Λ t B_loc)) •
      (1 : LocalAlg S Λ) := by
    dsimp [Bπ, Bω]
    rw [hπ.invariant t ht B_loc, sub_smul]
    abel
  have hstep1 : ‖π (A_loc * Bπ)‖ ≤ ‖ω (qdsSemigroup ℒ Λ t (A_loc * Bπ))‖ +
      2 * ‖A‖ * ‖B‖ * g t := by
    rw [← hπ.invariant t ht (A_loc * Bπ)]
    have htri : ‖π (qdsSemigroup ℒ Λ t (A_loc * Bπ))‖ ≤
        ‖ω (qdsSemigroup ℒ Λ t (A_loc * Bπ))‖ +
          ‖π (qdsSemigroup ℒ Λ t (A_loc * Bπ)) - ω (qdsSemigroup ℒ Λ t (A_loc * Bπ))‖ := by
      simpa using norm_add_le (ω (qdsSemigroup ℒ Λ t (A_loc * Bπ)))
        (π (qdsSemigroup ℒ Λ t (A_loc * Bπ)) - ω (qdsSemigroup ℒ Λ t (A_loc * Bπ)))
    have hbd :
        ‖π (qdsSemigroup ℒ Λ t (A_loc * Bπ)) - ω (qdsSemigroup ℒ Λ t (A_loc * Bπ))‖ ≤
          2 * ‖A‖ * ‖B‖ * g t :=
      calc ‖π (qdsSemigroup ℒ Λ t (A_loc * Bπ)) - ω (qdsSemigroup ℒ Λ t (A_loc * Bπ))‖
          ≤ g t * ‖A_loc * Bπ‖ := hπ.conv_le t ht ω hω (A_loc * Bπ)
        _ ≤ g t * (2 * ‖A‖ * ‖B‖) := mul_le_mul_of_nonneg_left hABπ_norm (hπ.mem_Icc t ht).1
        _ = 2 * ‖A‖ * ‖B‖ * g t := by ring
    linarith
  have hstep2 : ‖ω (qdsSemigroup ℒ Λ t (A_loc * Bπ))‖ ≤
      ‖ω (qdsSemigroup ℒ Λ t (A_loc * Bω))‖ + ‖A‖ * ‖B‖ * g t := by
    have heq : ω (qdsSemigroup ℒ Λ t (A_loc * Bπ)) =
        ω (qdsSemigroup ℒ Λ t (A_loc * Bω)) -
          (π (qdsSemigroup ℒ Λ t B_loc) - ω (qdsSemigroup ℒ Λ t B_loc)) *
            ω (qdsSemigroup ℒ Λ t A_loc) := by
      rw [hB_rel, mul_sub, mul_smul_comm, mul_one, map_sub, map_smul, map_sub, map_smul,
        smul_eq_mul]
    rw [heq]
    have htri := norm_sub_le (ω (qdsSemigroup ℒ Λ t (A_loc * Bω)))
      ((π (qdsSemigroup ℒ Λ t B_loc) - ω (qdsSemigroup ℒ Λ t B_loc)) *
        ω (qdsSemigroup ℒ Λ t A_loc))
    have h1 := (hπ.conv_le t ht ω hω B_loc).trans
      (mul_le_mul_of_nonneg_left hB_norm (hπ.mem_Icc t ht).1)
    have h2 : ‖ω (qdsSemigroup ℒ Λ t A_loc)‖ ≤ ‖A‖ :=
      ((TauCeti.norm_apply_le_of_mem_stateSpace hω _).trans
        (norm_qdsSemigroup_apply_le ℒ Λ ht A_loc)).trans hA_norm
    have hprod_le :
        ‖(π (qdsSemigroup ℒ Λ t B_loc) - ω (qdsSemigroup ℒ Λ t B_loc)) *
            ω (qdsSemigroup ℒ Λ t A_loc)‖ ≤
          ‖A‖ * ‖B‖ * g t := by
      rw [norm_mul]
      calc ‖π (qdsSemigroup ℒ Λ t B_loc) - ω (qdsSemigroup ℒ Λ t B_loc)‖ *
              ‖ω (qdsSemigroup ℒ Λ t A_loc)‖
          ≤ (g t * ‖B‖) * ‖A‖ := mul_le_mul h1 h2 (norm_nonneg _)
              (mul_nonneg (hπ.mem_Icc t ht).1 (norm_nonneg B))
        _ = ‖A‖ * ‖B‖ * g t := by ring
    linarith
  rw [hπ_corr, ← hω_corr]
  linarith [hstep1, hstep2]

end DynamicalFixedPoints

/-! ### 2. `lem:gen_fp_dec` and `lem:poly_cor_dec_2`: Fixed-point correlation decay -/

section FixedPointDecay

variable {Γ : Type*} [MetricSpace Γ] [Countable Γ] [DecidableEq Γ]
  {S : Γ → Type*} [∀ x, Fintype (S x)] [∀ x, DecidableEq (S x)]

/-- **Lemma (`lem:gen_fp_dec`, `(1116)-(1119)`)**: correlation decay for a local dynamical
fixed-point under an exponentially weighted interaction `F_a(r) = exp(-a r) F_0(r)`. -/
theorem lem_gen_fp_dec [∀ x, Nonempty (S x)] {F₀ : ℝ → ℝ} (hF₀ : IsFFunction (Γ := Γ) F₀)
    {a : ℝ} (ha : 0 < a) {ℒ : DissipativeInteraction S}
    (hfin : HasFiniteFNorm ℒ (expTilt F₀ a)) {Λ X Y : Finset Γ}
    (hX : X ⊆ Λ) (hY : Y ⊆ Λ) (hdist : 2 < setDist X Y)
    {π : WeakDual ℂ (LocalAlg S Λ)} {g : ℝ → ℝ}
    (hπ : IsLocalDynamicalFixedPoint ℒ Λ π g) (A : LocalAlg S X) (B : LocalAlg S Y) :
    let Fa := expTilt F₀ a
    let v_a := fNormInteraction ℒ Fa * convConst (Γ := Γ) Fa
    let t_a := a * setDist X Y / (4 * v_a)
    ‖π (localInclusion hX A * localInclusion hY B) -
        π (localInclusion hX A) * π (localInclusion hY B)‖ ≤
      2 * ‖A‖ * ‖B‖ * ((X.card : ℝ) + (Y.card : ℝ)) * fNormInteraction ℒ Fa *
        fNorm (Γ := Γ) F₀ *
        (t_a + (convConst (Γ := Γ) Fa + fNorm (Γ := Γ) Fa) / convConst (Γ := Γ) Fa *
          ∫ s in (0 : ℝ)..t_a, (Real.exp (v_a * s) - 1)) *
        Real.exp (-(a * setDist X Y / 2)) +
      3 * ‖A‖ * ‖B‖ * g t_a := by
  intro Fa v_a t_a
  have hd_pos : 0 < setDist X Y := by linarith
  have hXY_ne : (X ×ˢ Y).Nonempty := by
    by_contra hne
    simp [setDist_def, hne] at hd_pos
  have : Nonempty Γ := ⟨hXY_ne.choose.1⟩
  have hFa : IsFFunction (Γ := Γ) Fa := isFFunction_expTilt hF₀ ha.le
  have hCFa_pos : 0 < convConst (Γ := Γ) Fa := convConst_pos hFa
  have hv_nn : 0 ≤ v_a := mul_nonneg (fNormInteraction_nonneg ℒ Fa) hCFa_pos.le
  have ht_nn : 0 ≤ t_a := div_nonneg (mul_nonneg ha.le hd_pos.le) (mul_nonneg (by norm_num) hv_nn)
  let ω := normalizedTraceState (S := S) Λ
  have hprod : IsProductState Λ ω := normalizedTraceState_isProductState Λ
  obtain ⟨hprod1, hprod2⟩ := (isProductState_iff Λ ω).mp hprod
  have hbase := thm_steadystate1 ℒ hX hY hπ hprod1 A B ht_nn
  refine hbase.trans (add_le_add_left ?_ _)
  rcases eq_or_lt_of_le hv_nn with hv0 | hv_pos
  · have ht0 : t_a = 0 := by dsimp [t_a]; rw [← hv0, mul_zero, div_zero]
    rw [ht0, qdsSemigroup_def, qdsSubSemigroup_zero, CompletelyBoundedMap.one_apply,
      CompletelyBoundedMap.one_apply, CompletelyBoundedMap.one_apply,
      hprod2 hX hY (disjoint_of_setDist_pos hd_pos) A B, sub_self, norm_zero]
    have hnormF0_nn : 0 ≤ fNorm (Γ := Γ) F₀ := fNorm_nonneg hF₀
    have hfNorm_nn : 0 ≤ fNormInteraction ℒ Fa := fNormInteraction_nonneg ℒ Fa
    simp only [intervalIntegral.integral_same, mul_zero, add_zero]
    positivity
  · let C0 : ℝ := 2 * ‖A‖ * ‖B‖ * ((X.card : ℝ) + (Y.card : ℝ)) * fNormInteraction ℒ Fa *
      fNorm (Γ := Γ) F₀ *
      (t_a + (convConst (Γ := Γ) Fa + fNorm (Γ := Γ) Fa) / convConst (Γ := Γ) Fa *
        ∫ s in (0 : ℝ)..t_a, (Real.exp (v_a * s) - 1))
    have hC0_bd : ∀ r : ℝ, 0 ≤ r → 2 * r < setDist X Y →
        ‖ω (qdsSemigroup ℒ Λ t_a (localInclusion hX A * localInclusion hY B)) -
            ω (qdsSemigroup ℒ Λ t_a (localInclusion hX A)) *
              ω (qdsSemigroup ℒ Λ t_a (localInclusion hY B))‖ ≤
          C0 * Real.exp (-a * r) := by
      intro r hr h2r
      have h1 := thm_g_decaying_product_state ℒ hX hY hprod A B ht_nn hr h2r
      have h2 := lem_gen_cor_dec_decoupled hFa hfin hX hY A B ht_nn hr h2r
      have hsumX : ∑ x ∈ X, ∑ y ∈ Λ \ localInflation Λ X r, Fa (dist x y) ≤
          (X.card : ℝ) * fNorm (Γ := Γ) F₀ * Real.exp (-a * r) := by
        have hpt : ∀ x ∈ X, ∑ y ∈ Λ \ localInflation Λ X r, Fa (dist x y) ≤
            fNorm (Γ := Γ) F₀ * Real.exp (-a * r) := fun x hx ↦ by
          calc ∑ y ∈ Λ \ localInflation Λ X r, Fa (dist x y)
              ≤ ∑ y ∈ Λ \ localInflation Λ X r, Real.exp (-a * r) * F₀ (dist x y) := by
                refine Finset.sum_le_sum fun y hy ↦ ?_
                have hyΛ : y ∈ Λ := (Finset.mem_sdiff.mp hy).1
                have hyNot : y ∉ localInflation Λ X r := (Finset.mem_sdiff.mp hy).2
                have hgt : r < dist x y := by
                  by_contra hle
                  push Not at hle
                  exact hyNot (mem_localInflation.mpr ⟨hyΛ, x, hx, by rwa [dist_comm]⟩)
                dsimp [Fa]
                rw [expTilt_def]
                exact mul_le_mul_of_nonneg_right
                  (Real.exp_le_exp.mpr (by nlinarith)) (hF₀.pos dist_nonneg).le
            _ = Real.exp (-a * r) * ∑ y ∈ Λ \ localInflation Λ X r, F₀ (dist x y) :=
                (Finset.mul_sum _ _ _).symm
            _ ≤ Real.exp (-a * r) * ∑' y : Γ, F₀ (dist x y) := by
                refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
                exact (hF₀.summable_dist x).sum_le_tsum _ fun _ _ ↦ (hF₀.pos dist_nonneg).le
            _ ≤ Real.exp (-a * r) * fNorm (Γ := Γ) F₀ :=
                mul_le_mul_of_nonneg_left (tsum_dist_le_fNorm hF₀ x) (Real.exp_pos _).le
            _ = fNorm (Γ := Γ) F₀ * Real.exp (-a * r) := mul_comm _ _
        calc ∑ x ∈ X, ∑ y ∈ Λ \ localInflation Λ X r, Fa (dist x y)
            ≤ ∑ _ ∈ X, fNorm (Γ := Γ) F₀ * Real.exp (-a * r) := Finset.sum_le_sum hpt
          _ = (X.card : ℝ) * fNorm (Γ := Γ) F₀ * Real.exp (-a * r) := by
              rw [Finset.sum_const, nsmul_eq_mul]; ring
      have hsumY : ∑ y ∈ Y, ∑ x ∈ Λ \ localInflation Λ Y r, Fa (dist x y) ≤
          (Y.card : ℝ) * fNorm (Γ := Γ) F₀ * Real.exp (-a * r) := by
        have hpt : ∀ y ∈ Y, ∑ x ∈ Λ \ localInflation Λ Y r, Fa (dist x y) ≤
            fNorm (Γ := Γ) F₀ * Real.exp (-a * r) := fun y hy ↦ by
          calc ∑ x ∈ Λ \ localInflation Λ Y r, Fa (dist x y)
              ≤ ∑ x ∈ Λ \ localInflation Λ Y r, Real.exp (-a * r) * F₀ (dist y x) := by
                refine Finset.sum_le_sum fun x hx ↦ ?_
                have hxΛ : x ∈ Λ := (Finset.mem_sdiff.mp hx).1
                have hxNot : x ∉ localInflation Λ Y r := (Finset.mem_sdiff.mp hx).2
                have hgt : r < dist x y := by
                  by_contra hle
                  push Not at hle
                  exact hxNot (mem_localInflation.mpr ⟨hxΛ, y, hy, hle⟩)
                dsimp [Fa]
                rw [expTilt_def, dist_comm x y]
                exact mul_le_mul_of_nonneg_right
                  (Real.exp_le_exp.mpr (by rw [dist_comm]; nlinarith)) (hF₀.pos dist_nonneg).le
            _ = Real.exp (-a * r) * ∑ x ∈ Λ \ localInflation Λ Y r, F₀ (dist y x) :=
                (Finset.mul_sum _ _ _).symm
            _ ≤ Real.exp (-a * r) * ∑' x : Γ, F₀ (dist y x) := by
                refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
                exact (hF₀.summable_dist y).sum_le_tsum _ fun _ _ ↦ (hF₀.pos dist_nonneg).le
            _ ≤ Real.exp (-a * r) * fNorm (Γ := Γ) F₀ :=
                mul_le_mul_of_nonneg_left (tsum_dist_le_fNorm hF₀ y) (Real.exp_pos _).le
            _ = fNorm (Γ := Γ) F₀ * Real.exp (-a * r) := mul_comm _ _
        calc ∑ y ∈ Y, ∑ x ∈ Λ \ localInflation Λ Y r, Fa (dist x y)
            ≤ ∑ _ ∈ Y, fNorm (Γ := Γ) F₀ * Real.exp (-a * r) := Finset.sum_le_sum hpt
          _ = (Y.card : ℝ) * fNorm (Γ := Γ) F₀ * Real.exp (-a * r) := by
              rw [Finset.sum_const, nsmul_eq_mul]; ring
      have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..t_a, (Real.exp (v_a * s) - 1) :=
        intervalIntegral.integral_nonneg ht_nn fun s hs ↦
          sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hv_nn hs.1))
      have hfac_nn : 0 ≤ 2 * ‖A‖ * ‖B‖ * fNormInteraction ℒ Fa *
          (t_a + (convConst (Γ := Γ) Fa + fNorm (Γ := Γ) Fa) / convConst (Γ := Γ) Fa *
            ∫ s in (0 : ℝ)..t_a, (Real.exp (v_a * s) - 1)) :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg A))
          (norm_nonneg B)) (fNormInteraction_nonneg ℒ Fa))
          (add_nonneg ht_nn (mul_nonneg
            (div_nonneg (add_nonneg hCFa_pos.le (fNorm_nonneg hFa)) hCFa_pos.le) hint_nn))
      calc _ ≤ 2 * ‖A‖ * ‖B‖ * fNormInteraction ℒ Fa *
              (t_a + (convConst (Γ := Γ) Fa + fNorm (Γ := Γ) Fa) / convConst (Γ := Γ) Fa *
                ∫ s in (0 : ℝ)..t_a, (Real.exp (v_a * s) - 1)) *
              (∑ x ∈ X, ∑ y ∈ Λ \ localInflation Λ X r, Fa (dist x y) +
                ∑ y ∈ Y, ∑ x ∈ Λ \ localInflation Λ Y r, Fa (dist x y)) := h1.trans h2
        _ ≤ 2 * ‖A‖ * ‖B‖ * fNormInteraction ℒ Fa *
              (t_a + (convConst (Γ := Γ) Fa + fNorm (Γ := Γ) Fa) / convConst (Γ := Γ) Fa *
                ∫ s in (0 : ℝ)..t_a, (Real.exp (v_a * s) - 1)) *
              ((X.card : ℝ) * fNorm (Γ := Γ) F₀ * Real.exp (-a * r) +
                (Y.card : ℝ) * fNorm (Γ := Γ) F₀ * Real.exp (-a * r)) :=
            mul_le_mul_of_nonneg_left (add_le_add hsumX hsumY) hfac_nn
        _ = C0 * Real.exp (-a * r) := by dsimp [C0]; ring
    let rSeq : ℕ → ℝ := fun n ↦ setDist X Y / 2 - 1 / ((n : ℝ) + 2)
    have hrSeq_tend : Filter.Tendsto rSeq Filter.atTop (𝓝 (setDist X Y / 2)) := by
      have h0 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) Filter.atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
      simpa [rSeq] using tendsto_const_nhds.sub h0
    have hrhs_tend : Filter.Tendsto (fun n : ℕ ↦ C0 * Real.exp (-a * rSeq n)) Filter.atTop
        (𝓝 (C0 * Real.exp (-(a * setDist X Y / 2)))) := by
      have harg : Filter.Tendsto (fun n : ℕ ↦ -a * rSeq n) Filter.atTop
          (𝓝 (-(a * setDist X Y / 2))) := by
        simpa [neg_mul, mul_div_assoc] using hrSeq_tend.const_mul (-a)
      exact (Real.continuous_exp.tendsto _ |>.comp harg).const_mul C0
    refine ge_of_tendsto hrhs_tend (Filter.Eventually.of_forall fun n ↦ ?_)
    have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hinv_le : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hr_nn : 0 ≤ rSeq n := by dsimp [rSeq]; linarith
    have h2r_lt : 2 * rSeq n < setDist X Y := by
      dsimp [rSeq]
      have hpos_inv : 0 < (1 : ℝ) / ((n : ℝ) + 2) := div_pos zero_lt_one hn_pos
      linarith
    exact hC0_bd (rSeq n) hr_nn h2r_lt

/-- Displayed remark bound (`(1123)`) following `lem:gen_fp_dec`: the time-integrated exponential
factor decays as `(ad / 4) * exp(-ad / 4)`. -/
lemma lem_gen_fp_dec_exp_bound {CF normF v ad : ℝ}
    (hCF : 0 < CF) (hnormF : 0 ≤ normF) (hv : 0 < v) (had : 0 ≤ ad) :
    let t := ad / (4 * v)
    (t + (CF + normF) / CF * ∫ s in (0 : ℝ)..t, (Real.exp (v * s) - 1)) *
        Real.exp (-(ad / 2)) ≤
      (2 * CF + normF) / (v * CF) * (ad / 4) * Real.exp (-(ad / 4)) := by
  intro t
  have ht : 0 ≤ t := div_nonneg had (mul_nonneg (by norm_num) hv.le)
  have hvt : v * t = ad / 4 := by dsimp [t]; field_simp [hv.ne']
  have hint_le : (∫ s in (0 : ℝ)..t, (Real.exp (v * s) - 1)) ≤ t * Real.exp (v * t) := by
    have hcont : Continuous fun s : ℝ ↦ Real.exp (v * s) - 1 :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub continuous_const
    have hmono :
        (∫ s in (0 : ℝ)..t, (Real.exp (v * s) - 1)) ≤ ∫ _ in (0 : ℝ)..t, Real.exp (v * t) :=
      intervalIntegral.integral_mono_on ht (hcont.intervalIntegrable 0 t)
        (continuous_const.intervalIntegrable 0 t) fun s hs ↦ by
          have h1 : Real.exp (v * s) ≤ Real.exp (v * t) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hv.le)
          linarith
    simpa [intervalIntegral.integral_const, sub_zero, smul_eq_mul] using hmono
  have h1_le_exp : (1 : ℝ) ≤ Real.exp (v * t) :=
    Real.one_le_exp (mul_nonneg hv.le ht)
  have hbracket :
      t + (CF + normF) / CF * ∫ s in (0 : ℝ)..t, (Real.exp (v * s) - 1) ≤
        ((2 * CF + normF) / (v * CF)) * (ad / 4) * Real.exp (ad / 4) := by
    have hcoef_nn : 0 ≤ (CF + normF) / CF := div_nonneg (by linarith) hCF.le
    calc t + (CF + normF) / CF * ∫ s in (0 : ℝ)..t, (Real.exp (v * s) - 1)
        ≤ t * Real.exp (v * t) + (CF + normF) / CF * (t * Real.exp (v * t)) :=
          add_le_add (by nlinarith) (mul_le_mul_of_nonneg_left hint_le hcoef_nn)
      _ = (1 + (CF + normF) / CF) * t * Real.exp (v * t) := by ring
      _ = ((2 * CF + normF) / (v * CF)) * (ad / 4) * Real.exp (ad / 4) := by
          rw [hvt]; dsimp [t]; field_simp [hCF.ne', hv.ne']; ring
  calc (t + (CF + normF) / CF * ∫ s in (0 : ℝ)..t, (Real.exp (v * s) - 1)) *
          Real.exp (-(ad / 2))
      ≤ (((2 * CF + normF) / (v * CF)) * (ad / 4) * Real.exp (ad / 4)) *
          Real.exp (-(ad / 2)) :=
        mul_le_mul_of_nonneg_right hbracket (Real.exp_pos _).le
    _ = (2 * CF + normF) / (v * CF) * (ad / 4) * (Real.exp (ad / 4) * Real.exp (-(ad / 2))) := by
        ring
    _ = (2 * CF + normF) / (v * CF) * (ad / 4) * Real.exp (-(ad / 4)) := by
        rw [← Real.exp_add]
        congr 2
        ring

/-- **Lemma (`lem:poly_cor_dec_2`, `(eqn:dss_power_law)`, `(1163)-(1169)`)**: polynomial-decay
correlation bound for a local dynamical fixed-point `π` when `d(X, Y) > 2` and
`0 < η < min δ ((1 - δ) α_ε - ν)`, using the explicit constant `slPolyConst` from `(880)`. -/
theorem lem_poly_cor_dec_2 [∀ x, Nonempty (S x)] {κ ν α ε δ η : ℝ}
    (hreg : IsNuRegular Γ κ ν) (hα : 2 * ν + 1 < α)
    (hε0 : 0 < ε) (hε1 : ε < α - 2 * ν - 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hδα : ν < (1 - δ) * (α - ν - 1 - ε))
    (hη0 : 0 < η) (hη_lt : η < min δ ((1 - δ) * (α - ν - 1 - ε) - ν))
    {ℒ : DissipativeInteraction S} (hfin : HasFiniteFNorm ℒ (powerLawF α))
    {Λ X Y : Finset Γ} (hX : X ⊆ Λ) (hY : Y ⊆ Λ) (hdist : 2 < setDist X Y)
    {π : WeakDual ℂ (LocalAlg S Λ)} {g : ℝ → ℝ}
    (hπ : IsLocalDynamicalFixedPoint ℒ Λ π g) (A : LocalAlg S X) (B : LocalAlg S Y) :
    let F : ℝ → ℝ := powerLawF α
    let αε : ℝ := α - ν - 1 - ε
    let v : ℝ := fNormInteraction ℒ F * convConst (Γ := Γ) F
    let C : ℝ := slPolyConst Γ κ ν α ε δ
    let C' : ℝ := 3 * C / (Real.exp 1 * v) * 2 ^ ((1 - δ) * αε - ν - η)
    ‖π (localInclusion hX A * localInclusion hY B) -
        π (localInclusion hX A) * π (localInclusion hY B)‖ ≤
      C' * ‖A‖ * ‖B‖ * ((X.card : ℝ) + (Y.card : ℝ)) * fNormInteraction ℒ F *
          (1 / (1 + setDist X Y) ^ ((1 - δ) * αε - ν - η)) +
        3 * ‖A‖ * ‖B‖ * g (setDist X Y ^ η / (Real.exp 1 * v * 2 ^ η)) := by
  intro F αε v C C'
  let d : ℝ := setDist X Y
  let β : ℝ := (1 - δ) * αε - ν
  have hd_pos : 0 < d := by dsimp [d]; linarith
  have hXY_ne : (X ×ˢ Y).Nonempty := by
    by_contra hne
    change 0 < setDist X Y at hd_pos
    simp [setDist_def, hne] at hd_pos
  have : Nonempty Γ := ⟨hXY_ne.choose.1⟩
  have hF : IsFFunction (Γ := Γ) F :=
    isFFunction_powerLaw_of_isNuRegular hreg (by linarith [hreg.nu_pos, hε0, hε1])
  have hCF_pos : 0 < convConst (Γ := Γ) F := convConst_pos hF
  have hC_pos : 0 < C := slPolyConst_pos hreg (by linarith [hreg.nu_pos, hα]) hε0
  have hv_nn : 0 ≤ v := mul_nonneg (fNormInteraction_nonneg ℒ F) hCF_pos.le
  let t : ℝ := d ^ η / (Real.exp 1 * v * 2 ^ η)
  have ht_nn : 0 ≤ t := by positivity
  let ω := normalizedTraceState (S := S) Λ
  have hprod : IsProductState Λ ω := normalizedTraceState_isProductState Λ
  obtain ⟨hprod1, hprod2⟩ := (isProductState_iff Λ ω).mp hprod
  have hbase := thm_steadystate1 ℒ hX hY hπ hprod1 A B ht_nn
  refine hbase.trans (add_le_add_left ?_ _)
  rcases eq_or_lt_of_le hv_nn with hv0 | hv_pos
  · have ht0 : t = 0 := by dsimp [t]; rw [← hv0]; simp
    have hC'0 : C' = 0 := by dsimp [C']; rw [← hv0]; simp
    rw [ht0, qdsSemigroup_def, qdsSubSemigroup_zero, CompletelyBoundedMap.one_apply,
      CompletelyBoundedMap.one_apply, CompletelyBoundedMap.one_apply,
      hprod2 hX hY (disjoint_of_setDist_pos hd_pos) A B, sub_self, norm_zero, hC'0]
    simp
  · have hd2 : 1 < d / 2 := by dsimp [d]; linarith
    have hηδ : η < δ := lt_of_lt_of_le hη_lt (min_le_left _ _)
    have hηβ : η < β := lt_of_lt_of_le hη_lt (min_le_right _ _)
    have hevt : Real.exp 1 * v * t = (d / 2) ^ η := by
      dsimp [t]
      rw [Real.div_rpow hd_pos.le (by norm_num)]
      field_simp [hv_pos.ne']
    let rSeq : ℕ → ℝ := fun n ↦ d / 2 - (d / 2 - 1) / ((n : ℝ) + 2)
    have hrSeq_ge1 : ∀ n : ℕ, 1 ≤ rSeq n := fun n ↦ by
      dsimp [rSeq]
      have hn : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hdiv : (d / 2 - 1) / ((n : ℝ) + 2) ≤ d / 2 - 1 :=
        div_le_self (by linarith) hn
      linarith
    have hrSeq_lt : ∀ n : ℕ, 2 * rSeq n < d := fun n ↦ by
      dsimp [rSeq]
      have hpos : 0 < (d / 2 - 1) / ((n : ℝ) + 2) :=
        div_pos (by linarith) (by positivity)
      linarith
    have hrSeq_tend : Filter.Tendsto rSeq Filter.atTop (𝓝 (d / 2)) := by
      have h0 : Filter.Tendsto (fun n : ℕ ↦ (d / 2 - 1) / ((n : ℝ) + 2)) Filter.atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
      simpa [rSeq] using tendsto_const_nhds.sub h0
    have hrpow_tend : Filter.Tendsto (fun n : ℕ ↦ rSeq n ^ δ) Filter.atTop (𝓝 ((d / 2) ^ δ)) :=
      (Real.continuousAt_rpow_const (d / 2) δ (Or.inl (by linarith))).tendsto.comp hrSeq_tend
    have hpow_lt : (d / 2) ^ η < (d / 2) ^ δ :=
      Real.rpow_lt_rpow_of_exponent_lt hd2 hηδ
    have hev : ∀ᶠ n : ℕ in Filter.atTop, Real.exp 1 * v * t ≤ rSeq n ^ δ := by
      filter_upwards [hrpow_tend.eventually (Ici_mem_nhds hpow_lt)] with n hn
      linarith [hevt, Set.mem_Ici.mp hn]
    have hL_nn : 0 ≤ fNormInteraction ℒ F := fNormInteraction_nonneg ℒ F
    let P0 : ℝ := 3 * C * ‖A‖ * ‖B‖ * ((X.card : ℝ) + (Y.card : ℝ)) * fNormInteraction ℒ F
    have hP0_nn : 0 ≤ P0 := by dsimp [P0]; positivity
    have hbd_ev : ∀ᶠ n : ℕ in Filter.atTop,
        ‖ω (qdsSemigroup ℒ Λ t (localInclusion hX A * localInclusion hY B)) -
            ω (qdsSemigroup ℒ Λ t (localInclusion hX A)) *
              ω (qdsSemigroup ℒ Λ t (localInclusion hY B))‖ ≤
          P0 * (t / (1 + rSeq n) ^ β) := by
      filter_upwards [hev] with n hnt
      have hr1 := hrSeq_ge1 n
      have h1 := thm_g_decaying_product_state ℒ hX hY hprod A B ht_nn
        (zero_le_one.trans hr1) (hrSeq_lt n)
      have h2 := lem_poly_cor_dec_decoupled hreg hα hε0 hε1 hδ0 hδ1 hδα hfin hX hY A B
        hr1 ht_nn (hrSeq_lt n) (by simpa [F, v] using hnt)
      exact h1.trans (h2.trans_eq (by dsimp [P0, C, F, β, αε]))
    have hlim_bd : Filter.Tendsto (fun n : ℕ ↦ P0 * (t / (1 + rSeq n) ^ β)) Filter.atTop
        (𝓝 (P0 * (t / (1 + d / 2) ^ β))) := by
      have hden_tend : Filter.Tendsto (fun n : ℕ ↦ (1 + rSeq n) ^ β) Filter.atTop
          (𝓝 ((1 + d / 2) ^ β)) :=
        ((Real.continuousAt_rpow_const (1 + d / 2) β
          (Or.inl (by linarith))).tendsto.comp (tendsto_const_nhds.add hrSeq_tend))
      have hfrac_tend : Filter.Tendsto (fun n : ℕ ↦ t / (1 + rSeq n) ^ β) Filter.atTop
          (𝓝 (t / (1 + d / 2) ^ β)) :=
        tendsto_const_nhds.div hden_tend (Real.rpow_pos_of_pos (by linarith) _).ne'
      exact hfrac_tend.const_mul P0
    have hhalf_bd :
        ‖ω (qdsSemigroup ℒ Λ t (localInclusion hX A * localInclusion hY B)) -
            ω (qdsSemigroup ℒ Λ t (localInclusion hX A)) *
              ω (qdsSemigroup ℒ Λ t (localInclusion hY B))‖ ≤
          P0 * (t / (1 + d / 2) ^ β) :=
      ge_of_tendsto hlim_bd hbd_ev
    have hpow_rewrite :
        C * (t / (1 + d / 2) ^ β) =
          (C / (Real.exp 1 * v) * 2 ^ (β - η)) * (d ^ η / (2 + d) ^ β) := by
      have h1d2 : 1 + d / 2 = (2 + d) / 2 := by ring
      rw [h1d2, Real.div_rpow (by linarith) (by norm_num)]
      have h2sub : (2 : ℝ) ^ (β - η) = 2 ^ β / 2 ^ η :=
        Real.rpow_sub (by norm_num : (0 : ℝ) < 2) β η
      rw [h2sub]
      have h2β_ne : (2 : ℝ) ^ β ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
      have h2η_ne : (2 : ℝ) ^ η ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
      have h2d_ne : (2 + d) ^ β ≠ 0 := (Real.rpow_pos_of_pos (by linarith) _).ne'
      dsimp [t]
      field_simp [hv_pos.ne', h2β_ne, h2η_ne, h2d_ne, Real.exp_ne_zero]
    have hd_mono : d ^ η / (2 + d) ^ β ≤ 1 / (1 + d) ^ (β - η) := by
      have hnum : d ^ η ≤ (1 + d) ^ η :=
        Real.rpow_le_rpow hd_pos.le (by linarith) hη0.le
      have hden : (1 + d) ^ β ≤ (2 + d) ^ β :=
        Real.rpow_le_rpow (by linarith) (by linarith) (by linarith : 0 ≤ β)
      have h1 : d ^ η / (2 + d) ^ β ≤ (1 + d) ^ η / (1 + d) ^ β :=
        div_le_div₀ (Real.rpow_nonneg (by linarith) _) hnum
          (Real.rpow_pos_of_pos (by linarith) _) hden
      have h2 : (1 + d) ^ η / (1 + d) ^ β = 1 / (1 + d) ^ (β - η) := by
        rw [Real.rpow_sub (by linarith : 0 < 1 + d) β η]
        have h1dβ_ne : (1 + d) ^ β ≠ 0 := (Real.rpow_pos_of_pos (by linarith) _).ne'
        have h1dη_ne : (1 + d) ^ η ≠ 0 := (Real.rpow_pos_of_pos (by linarith) _).ne'
        field_simp [h1dβ_ne, h1dη_ne]
      exact h1.trans_eq h2
    have hcoeff_nn : 0 ≤ 3 * ‖A‖ * ‖B‖ * ((X.card : ℝ) + (Y.card : ℝ)) * fNormInteraction ℒ F := by
      positivity
    have hCfac_nn : 0 ≤ C / (Real.exp 1 * v) * 2 ^ (β - η) := by positivity
    calc ‖ω (qdsSemigroup ℒ Λ t (localInclusion hX A * localInclusion hY B)) -
            ω (qdsSemigroup ℒ Λ t (localInclusion hX A)) *
              ω (qdsSemigroup ℒ Λ t (localInclusion hY B))‖
        ≤ P0 * (t / (1 + d / 2) ^ β) := hhalf_bd
      _ = (3 * ‖A‖ * ‖B‖ * ((X.card : ℝ) + (Y.card : ℝ)) * fNormInteraction ℒ F) *
            (C * (t / (1 + d / 2) ^ β)) := by dsimp [P0]; ring
      _ = (3 * ‖A‖ * ‖B‖ * ((X.card : ℝ) + (Y.card : ℝ)) * fNormInteraction ℒ F) *
            ((C / (Real.exp 1 * v) * 2 ^ (β - η)) * (d ^ η / (2 + d) ^ β)) := by
          rw [hpow_rewrite]
      _ ≤ (3 * ‖A‖ * ‖B‖ * ((X.card : ℝ) + (Y.card : ℝ)) * fNormInteraction ℒ F) *
            ((C / (Real.exp 1 * v) * 2 ^ (β - η)) * (1 / (1 + d) ^ (β - η))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd_mono hCfac_nn) hcoeff_nn
      _ = C' * ‖A‖ * ‖B‖ * ((X.card : ℝ) + (Y.card : ℝ)) * fNormInteraction ℒ F *
            (1 / (1 + d) ^ (β - η)) := by dsimp [C', β, αε]; ring

end FixedPointDecay

end Papers.arxiv_2404_17577
