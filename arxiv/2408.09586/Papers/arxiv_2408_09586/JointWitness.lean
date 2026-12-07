module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua M. Siktar, "Existence of Solutions
   for Fractional Optimal Control Problems with Superlinear-subcritical Controls",
   arXiv:2408.09586, https://arxiv.org/abs/2408.09586. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_09586.Existence

/-!
# Intended-Domain Joint Non-Vacuity Witness on `B_1(0) ⊂ ℝ^3` (`arXiv:2408.09586v2`)

Constructs an explicit joint non-vacuity witness on the open unit ball `Ω = B_1(0) ⊂ ℝ^3`
(`n = 3 > 2`, `s = 1 / 2`, `q = 5 / 2 ∈ (2, 2^*_s) = (2, 3)`, `μ = 5 / 2`, `r = 5 > n + 1 = 4`,
`K(x) = ‖x‖^{-4}`, nonzero `u_des = φ`, `λ = 1`, `S = 1`) showing that:
- `NonlocalAdmissiblePairs` (`\mathcal{A}`) and `LocalAdmissiblePairs` (`\mathcal{A}^{loc}`) are
  jointly inhabited by both trivial states `(0, g_0)` and nontrivial Mountain Pass states
  `(u_*, g_0)` (`u_* ≠ 0`);
- every hypothesis of Theorems 4.1–4.2 and Corollary 4.3 is jointly satisfiable on an actual
  intended-domain PDE configuration, and optimal state–control minimizers exist.
-/

public section

noncomputable section

namespace Papers.arxiv_2408_09586

open Bornology MeasureTheory Set TauCeti

section Ball3JointWitness

attribute [local instance] instFactXZeroBall3

private noncomputable def ball3Modulus : ℝ → ℝ :=
  fun ε ↦ (ε / (1 + 1)) ^ (1 / ((5 / 2 : ℝ) - 2))

private lemma ball3_isBoundedLipschitzDomain :
    IsBoundedLipschitzDomain (ball3 : Set (EuclideanSpace ℝ (Fin 3))) := by
  rw [coe_Ω_ball3]; exact MeasureTheory.isBoundedLipschitzDomain_ball3 0 zero_lt_one

private lemma ball3_isFiniteMeasure :
    IsFiniteMeasure (volume.restrict (ball3 : Set (EuclideanSpace ℝ (Fin 3)))) :=
  ⟨by rw [Measure.restrict_apply_univ, coe_Ω_ball3]; exact Metric.isBounded_ball.measure_lt_top⟩

private lemma ball3_memLp_one :
    MemLp (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (1 : ℝ))
      (ENNReal.ofReal ((5 / 2 : ℝ) - 1))
      (volume.restrict (ball3 : Set (EuclideanSpace ℝ (Fin 3)))) :=
  have _ := ball3_isFiniteMeasure
  memLp_const (1 : ℝ)

open scoped ENNReal NNReal in
private lemma ball3_g0_admissible :
    ∃ (C : ℝ → ℝ) (g₀ : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ),
      (∀ x : EuclideanSpace ℝ (Fin 3), g₀ x 0 = 0) ∧
      IsAdmissibleControlRepaired ball3 (1 / 2) 1 1 (5 / 2) 5 (5 / 2) 1 1
        ball3Modulus C g₀ ∧
      IsLocalAdmissibleControlRepaired ball3 1 1 (5 / 2) 5 (5 / 2) 1 1
        ball3Modulus C g₀ := by
  have hqs : (5 / 2 : ℝ) < sobolevCritFrac 3 (1 / 2) := by
    rw [sobolevCritFrac_def]; norm_num
  have hql : (5 / 2 : ℝ) < sobolevCritLoc 3 := by
    rw [sobolevCritLoc_def]; norm_num
  have hfact5 : Fact (1 ≤ ENNReal.ofReal 5) := ⟨ENNReal.one_le_ofReal.mpr (by norm_num)⟩
  let g₀ : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ := protoControl (fun _ ↦ 1) (5 / 2)
  have hex_w : ∀ M : ℝ, ∃ w : W1p volume (MeasureTheory.cylinderOpen ball3 M) (ENNReal.ofReal 5),
      W1p.value w =ᵐ[volume.restrict (MeasureTheory.cylinderOpen ball3 M : Set _)]
        fun z ↦ g₀ z.fst z.snd := fun M ↦
    @exists_w1p_cylinder_protoControl 3 ball3 Metric.isBounded_ball (fun _ ↦ 1) contDiff_const
      (5 / 2) 5 (by norm_num) hfact5 M
  let C : ℝ → ℝ := fun M ↦ ‖(hex_w M).choose‖ + 1
  have hC_pos : ∀ M > 0, 0 < C M := fun _ _ ↦ add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one
  have hC_w1p : ∀ hr1 : 1 ≤ (5 : ℝ), HasCylinderW1rBound ball3 5 hr1 C g₀ := fun _ M _ ↦
    ⟨(hex_w M).choose, le_add_of_nonneg_right zero_le_one, (hex_w M).choose_spec⟩
  refine ⟨C, g₀, fun x ↦ protoControl_zero_right (fun _ ↦ 1) (5 / 2) x, ?_, ?_⟩
  · exact protoControl_isAdmissibleControlRepaired contDiff_const zero_lt_one (fun _ _ ↦ le_rfl)
      (fun _ _ ↦ le_rfl) le_rfl zero_lt_one zero_lt_one (by norm_num) le_rfl
      (by norm_num) (by norm_num) hqs zero_lt_one zero_lt_one (by norm_num) hC_pos hC_w1p
  · exact protoControl_isLocalAdmissibleControlRepaired contDiff_const zero_lt_one
      (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) le_rfl zero_lt_one zero_lt_one (by norm_num) le_rfl
      (by norm_num) (by norm_num) hql zero_lt_one zero_lt_one (by norm_num) hC_pos hC_w1p

private lemma ball3_nl_nontrivial_witness {C : ℝ → ℝ}
    {g₀ : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ}
    (hg₀_nl :
      IsAdmissibleControlRepaired ball3 (1 / 2) 1 1 (5 / 2) 5 (5 / 2) 1 1 ball3Modulus C g₀) :
    ∃ u_nl_nt : XZeroSpace (n := 3) (ball3 : Set (EuclideanSpace ℝ (Fin 3))) kFrac3,
      u_nl_nt ≠ 0 ∧
      (u_nl_nt, g₀) ∈
        NonlocalAdmissiblePairs (n := 3) ball3 kFrac3 (1 / 2) 1 1 (5 / 2) 5 (5 / 2) 1 1
          ball3Modulus C := by
  have hΩ_ne : (ball3 : Set (EuclideanSpace ℝ (Fin 3))).Nonempty :=
    ⟨0, by rw [coe_Ω_ball3]; exact Metric.mem_ball_self zero_lt_one⟩
  exact exists_nontrivial_mem_nonlocalAdmissiblePairs (n := 3) (by decide) (by norm_num)
    (by norm_num) ball3_isBoundedLipschitzDomain hΩ_ne isAdmissibleKernel_K_frac3 hg₀_nl

private lemma ball3_nl_min_witness {C : ℝ → ℝ}
    (hA_ne :
      (NonlocalAdmissiblePairs (n := 3) ball3 kFrac3 (1 / 2) 1 1 (5 / 2) 5 (5 / 2) 1 1
        ball3Modulus C).Nonempty) :
    ∃ (u_nl_min : XZeroSpace (n := 3) (ball3 : Set (EuclideanSpace ℝ (Fin 3))) kFrac3)
      (g_nl_min : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ),
      (u_nl_min, g_nl_min) ∈
        NonlocalAdmissiblePairs (n := 3) ball3 kFrac3 (1 / 2) 1 1 (5 / 2) 5 (5 / 2) 1 1
          ball3Modulus C ∧
      (∀ p ∈ NonlocalAdmissiblePairs (n := 3) ball3 kFrac3 (1 / 2) 1 1 (5 / 2) 5
          (5 / 2) 1 1 ball3Modulus C,
        nonlocalCost (bumpXZero.val : _ → ℝ) 1 (fun _ ↦ 1) u_nl_min g_nl_min ≤
          nonlocalCost (bumpXZero.val : _ → ℝ) 1 (fun _ ↦ 1) p.1 p.2) := by
  have hu_des : MemXSpace kFrac3 (ball3 : Set (EuclideanSpace ℝ (Fin 3)))
      (bumpXZero.val : _ → ℝ) :=
    XZeroSpace.memXSpace_val (by decide) isAdmissibleKernel_K_frac3 bumpXZero
  exact exists_minimizer_nonlocalControl (n := 3) (by decide) (by norm_num) (by norm_num)
    ball3_isBoundedLipschitzDomain isAdmissibleKernel_K_frac3 hA_ne hu_des zero_le_one
    ball3_memLp_one

private lemma ball3_fr_min_witness {C : ℝ → ℝ}
    (hA_ne :
      (NonlocalAdmissiblePairs (n := 3) ball3 kFrac3 (1 / 2) 1 1 (5 / 2) 5 (5 / 2) 1 1
        ball3Modulus C).Nonempty) :
    ∃ (u_fr_min : XZeroSpace (n := 3) (ball3 : Set (EuclideanSpace ℝ (Fin 3))) kFrac3)
      (g_fr_min : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ),
      (u_fr_min, g_fr_min) ∈
        NonlocalAdmissiblePairs (n := 3) ball3 kFrac3 (1 / 2) 1 1 (5 / 2) 5 (5 / 2) 1 1
          ball3Modulus C ∧
      (u_fr_min.val : _ → ℝ) ∈
        HsSpace (n := 3) (ball3 : Set (EuclideanSpace ℝ (Fin 3))) (1 / 2) ∧
      (∀ p ∈ NonlocalAdmissiblePairs (n := 3) ball3 kFrac3 (1 / 2) 1 1 (5 / 2) 5
          (5 / 2) 1 1 ball3Modulus C,
        hsCost (1 / 2) (bumpXZero.val : _ → ℝ) 1 (fun _ ↦ 1) u_fr_min g_fr_min ≤
          hsCost (1 / 2) (bumpXZero.val : _ → ℝ) 1 (fun _ ↦ 1) p.1 p.2) := by
  have hu_des_x : MemXSpace (fractionalKernel 3 (1 / 2))
      (ball3 : Set (EuclideanSpace ℝ (Fin 3))) (bumpXZero.val : _ → ℝ) :=
    XZeroSpace.memXSpace_val (by decide) isAdmissibleKernel_K_frac3 bumpXZero
  have hu_des_hs : (bumpXZero.val : _ → ℝ) ∈
      HsSpace (n := 3) (ball3 : Set (EuclideanSpace ℝ (Fin 3))) (1 / 2) :=
    ((xSpace_continuousEmbedding_hsSpace (by decide)
      isAdmissibleKernel_K_frac3 (ball3 : Set (EuclideanSpace ℝ (Fin 3)))).choose_spec.2
      (bumpXZero.val : _ → ℝ) hu_des_x).1
  exact @exists_minimizer_fractionalKernel 3 (by decide) (1 / 2) (by norm_num) (by norm_num)
    ball3 ball3_isBoundedLipschitzDomain instFactXZeroBall3 1 1 (5 / 2) 5 (5 / 2) 1 1
    ball3Modulus C hA_ne (bumpXZero.val : _ → ℝ) hu_des_hs
    1 zero_le_one (fun _ ↦ 1) ball3_memLp_one

/-- **Intended-domain nonlocal joint non-vacuity witness**: on the open unit ball
`Ω = B_1(0) ⊂ ℝ^3` (`n = 3 > 2`, `s = 1 / 2`, `q = 5 / 2 ∈ (2, 2^*_s) = (2, 3)`, `μ = 5 / 2`,
`r = 5 > n + 1 = 4`, `K(x) = ‖x‖^{-4}`, nonzero `u_des = φ`, `λ = 1`, `S = 1`), the nonlocal
admissible set `\mathcal{A}` is inhabited by both `(0, g_0)` and a nontrivial Mountain Pass state
`(u_*, g_0)` with `u_* ≠ 0`, Theorem 4.1 yields an optimal state–control minimizer for
`nonlocalCost`, and Corollary 4.3 yields an optimal state–control minimizer for `hsCost` with
`u_bar ∈ H^{1/2}(B_1(0))`. -/
theorem exists_nonlocal_joint_witness_ball3 :
    ∃ (δ C : ℝ → ℝ)
      (g₀ : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
      (u_nl_nt : XZeroSpace (n := 3) (ball3 : Set (EuclideanSpace ℝ (Fin 3))) kFrac3),
      bumpXZero ≠ 0 ∧ u_nl_nt ≠ 0 ∧
      ((0 : XZeroSpace (n := 3) (ball3 : Set (EuclideanSpace ℝ (Fin 3))) kFrac3), g₀) ∈
        NonlocalAdmissiblePairs (n := 3) ball3 kFrac3 (1 / 2) 1 1 (5 / 2) 5 (5 / 2) 1 1 δ C ∧
      (u_nl_nt, g₀) ∈
        NonlocalAdmissiblePairs (n := 3) ball3 kFrac3 (1 / 2) 1 1 (5 / 2) 5 (5 / 2) 1 1 δ C ∧
      (∃ (u_nl_min : XZeroSpace (n := 3) (ball3 : Set (EuclideanSpace ℝ (Fin 3))) kFrac3)
        (g_nl_min : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ),
        (u_nl_min, g_nl_min) ∈
          NonlocalAdmissiblePairs (n := 3) ball3 kFrac3 (1 / 2) 1 1 (5 / 2) 5 (5 / 2) 1 1 δ C ∧
        (∀ p ∈ NonlocalAdmissiblePairs (n := 3) ball3 kFrac3 (1 / 2) 1 1 (5 / 2) 5
            (5 / 2) 1 1 δ C,
          nonlocalCost (bumpXZero.val : _ → ℝ) 1 (fun _ ↦ 1) u_nl_min g_nl_min ≤
            nonlocalCost (bumpXZero.val : _ → ℝ) 1 (fun _ ↦ 1) p.1 p.2)) ∧
      (∃ (u_fr_min : XZeroSpace (n := 3) (ball3 : Set (EuclideanSpace ℝ (Fin 3))) kFrac3)
        (g_fr_min : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ),
        (u_fr_min, g_fr_min) ∈
          NonlocalAdmissiblePairs (n := 3) ball3 kFrac3 (1 / 2) 1 1 (5 / 2) 5 (5 / 2) 1 1 δ C ∧
        (u_fr_min.val : _ → ℝ) ∈
          HsSpace (n := 3) (ball3 : Set (EuclideanSpace ℝ (Fin 3))) (1 / 2) ∧
        (∀ p ∈ NonlocalAdmissiblePairs (n := 3) ball3 kFrac3 (1 / 2) 1 1 (5 / 2) 5
            (5 / 2) 1 1 δ C,
          hsCost (1 / 2) (bumpXZero.val : _ → ℝ) 1 (fun _ ↦ 1) u_fr_min g_fr_min ≤
            hsCost (1 / 2) (bumpXZero.val : _ → ℝ) 1 (fun _ ↦ 1) p.1 p.2)) := by
  obtain ⟨C, g₀, _, hg₀_nl, _⟩ := ball3_g0_admissible
  obtain ⟨u_nl_nt, hu_nl_ne, hu_nl_mem⟩ := ball3_nl_nontrivial_witness hg₀_nl
  exact ⟨ball3Modulus, C, g₀, u_nl_nt, bumpXZero_ne_zero, hu_nl_ne,
    zero_mem_nonlocalAdmissiblePairs hg₀_nl, hu_nl_mem,
    ball3_nl_min_witness ⟨(u_nl_nt, g₀), hu_nl_mem⟩,
    ball3_fr_min_witness ⟨(u_nl_nt, g₀), hu_nl_mem⟩⟩

/-- **Intended-domain admissible control witness**: on `Ω = B_1(0) ⊂ ℝ^3`, there exist
an admissible control `g₀` (`g₀(x, 0) = 0`) and cylinder bound `C` satisfying both the nonlocal
and local repaired admissibility conditions (`IsAdmissibleControlRepaired` and
`IsLocalAdmissibleControlRepaired`) with `s = 1 / 2`, `q = 5 / 2`, `μ = 5 / 2`, `r = 5`. -/
theorem exists_ball3_admissible_control :
    ∃ (δ C : ℝ → ℝ) (g₀ : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ),
      (∀ x : EuclideanSpace ℝ (Fin 3), g₀ x 0 = 0) ∧
      IsAdmissibleControlRepaired ball3 (1 / 2) 1 1 (5 / 2) 5 (5 / 2) 1 1 δ C g₀ ∧
      IsLocalAdmissibleControlRepaired ball3 1 1 (5 / 2) 5 (5 / 2) 1 1 δ C g₀ := by
  obtain ⟨C, g₀, hg0, hnl, hloc⟩ := ball3_g0_admissible
  exact ⟨ball3Modulus, C, g₀, hg0, hnl, hloc⟩

/-- **Intended-domain local trivial-state witness**: for any admissible local control `g₀` on
`Ω = B_1(0) ⊂ ℝ^3`, `(0, g_0)` belongs to `\mathcal{A}^{loc}`. -/
theorem exists_local_zero_witness_ball3 {δ C : ℝ → ℝ}
    {g₀ : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ}
    (hg₀_loc :
      IsLocalAdmissibleControlRepaired ball3 1 1 (5 / 2) 5 (5 / 2) 1 1 δ C g₀) :
    ((0 : H1ZeroSpace (n := 3) ball3), g₀) ∈
      LocalAdmissiblePairs (n := 3) ball3 1 1 (5 / 2) 5 (5 / 2) 1 1 δ C :=
  zero_mem_localAdmissiblePairs hg₀_loc

/-- **Intended-domain local nontrivial-state witness**: for any admissible local control `g₀` on
`Ω = B_1(0) ⊂ ℝ^3` (`n = 3 > 2`, `q = 5 / 2 ∈ (2, 2^*) = (2, 6)`, `μ = 5 / 2`,
`r = 5 > n + 1 = 4`), `\mathcal{A}^{loc}` contains a nontrivial Mountain Pass state
`(u_*, g_0)` with `u_* ≠ 0`. -/
theorem exists_local_nontrivial_witness_ball3 {δ C : ℝ → ℝ}
    {g₀ : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ}
    (hg₀_loc :
      IsLocalAdmissibleControlRepaired ball3 1 1 (5 / 2) 5 (5 / 2) 1 1 δ C g₀) :
    ∃ u_loc_nt : H1ZeroSpace (n := 3) ball3,
      bumpH1Zero ≠ 0 ∧ u_loc_nt ≠ 0 ∧
      (u_loc_nt, g₀) ∈
        LocalAdmissiblePairs (n := 3) ball3 1 1 (5 / 2) 5 (5 / 2) 1 1 δ C := by
  have hΩ_ne : (ball3 : Set (EuclideanSpace ℝ (Fin 3))).Nonempty :=
    ⟨0, by rw [coe_Ω_ball3]; exact Metric.mem_ball_self zero_lt_one⟩
  obtain ⟨u_loc_nt, hu_loc_ne, hu_loc_mem⟩ :=
    exists_nontrivial_mem_localAdmissiblePairs (n := 3) (by decide)
      ball3_isBoundedLipschitzDomain hΩ_ne hg₀_loc
  exact ⟨u_loc_nt, bumpH1Zero_ne_zero, hu_loc_ne, hu_loc_mem⟩

/-- **Intended-domain local optimal control minimizer witness**: for any admissible local
control `g₀` on `Ω = B_1(0) ⊂ ℝ^3` with nonzero target `u_des = φ`, `λ = 1`, `S = 1`,
Theorem 4.2 yields an optimal local state–control minimizer `(u_bar, g_bar) ∈ \mathcal{A}^{loc}`. -/
theorem exists_local_minimizer_witness_ball3 {δ C : ℝ → ℝ}
    {g₀ : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ}
    (hg₀_loc :
      IsLocalAdmissibleControlRepaired ball3 1 1 (5 / 2) 5 (5 / 2) 1 1 δ C g₀) :
    ∃ (u_loc_min : H1ZeroSpace (n := 3) ball3)
      (g_loc_min : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ),
      (u_loc_min, g_loc_min) ∈
        LocalAdmissiblePairs (n := 3) ball3 1 1 (5 / 2) 5 (5 / 2) 1 1 δ C ∧
      (∀ p ∈ LocalAdmissiblePairs (n := 3) ball3 1 1 (5 / 2) 5 (5 / 2) 1 1 δ C,
        localCost (bumpH1Zero : H1Space (n := 3) ball3) 1 (fun _ ↦ 1) u_loc_min g_loc_min ≤
          localCost (bumpH1Zero : H1Space (n := 3) ball3) 1 (fun _ ↦ 1) p.1 p.2) :=
  exists_minimizer_localControl (n := 3) (by decide) ball3_isBoundedLipschitzDomain
    ⟨(0, g₀), zero_mem_localAdmissiblePairs hg₀_loc⟩
    (bumpH1Zero : H1Space (n := 3) ball3) zero_le_one ball3_memLp_one

end Ball3JointWitness

end Papers.arxiv_2408_09586

end
