module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martina Conte, Romina Travaglini, "A
   kinetic derivation of spatial distributed models for tumor-immune system interactions",
   arXiv:2410.17420 (v1), https://arxiv.org/abs/2410.17420, DOI:
   https://doi.org/10.1016/j.chaos.2025.116969. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_17420.MacroscopicDerivation

/-!
# Macroscopic PDE Non-Vacuity Witnesses and Section 3.3 Rate-Index Counterexample

Positive spatially uniform `UnitSphere 2` non-vacuity witnesses for all four macroscopic PDE
systems (`IsMacroLin1Sol`, `IsMacroCrossSol`, `IsMacroLin2Sol`, `IsMacroNonlinSol`) and the
`Manuscript.tex:509, 576` (`\bar{d}_{12}` vs. `\bar{d}_{21}`) counterexample for
`\eqref{NonLin_macro}` in Conte--Travaglini (`arXiv:2410.17420v1`).

- **Main declarations:** `exists_positive_isMacroLin1Sol`, `exists_positive_isMacroCrossSol`,
  `exists_positive_isMacroLin2Sol`, `exists_positive_isMacroNonlinSol`, and
  `erratum_eq576_d12_d21_counterexample`.
- **Source correspondence:** Section 3 (`\eqref{S1_Lin}`, `\eqref{S2_Lin}`, `\eqref{CrosDif_macro}`,
  `\eqref{NonLin_macro}`, `Manuscript.tex:380-580`).
- **Formalization notes:** All witnesses and counterexamples depend solely on standard Lean axioms
  (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section
noncomputable section

namespace Papers.arxiv_2410_17420

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff InnerProductSpace Laplacian Topology

/-! ### Positive Non-Degenerate Non-Vacuity Witnesses (`UnitSphere 2`) -/
section Witnesses

private lemma doubleDiv_const_matrix {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    doubleDiv (fun _ : EuclideanSpace ℝ (Fin n) ↦ M) x = 0 := by
  have hmd : matrixDiv (fun _ : EuclideanSpace ℝ (Fin n) ↦ M) = fun _ ↦ 0 := by
    ext y i
    simp only [matrixDiv_apply, fderivDivergence_apply, PiLp.toLp_apply, PiLp.zero_apply]
    simp_rw [show ∀ j, (fun _ : EuclideanSpace ℝ (Fin n) ↦ M i j) =
      Function.const _ (M i j) from fun _ ↦ rfl, fderiv_const]; simp
  rw [doubleDiv_apply, hmd, fderivDivergence_apply]
  simp [show (fun _ : EuclideanSpace ℝ (Fin n) ↦ (0 : ℝ)) = Function.const _ 0 from rfl]

private lemma const_diff_eq (c d : ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    deriv (fun _ : ℝ ↦ c) t -
      doubleDiv (fun _ ↦ d • (1 : Matrix (Fin 2) (Fin 2) ℝ)) x = 0 := by
  rw [doubleDiv_const_matrix, deriv_const, sub_zero]

private def pearsonD2 (s : ℝ) : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ :=
  diffusionTensor (KineticTransport.sphereMeasure 2) (fun v ↦ s • v.1) (fun _ ↦ 1)
    (fun _ ↦ pearsonWalkKernel 2)

private lemma pearsonD2_eq (s : ℝ) :
    pearsonD2 s = fun _ ↦ (s ^ 2 / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext x i j
  rw [pearsonD2, diffusionTensor_pearsonWalk (n := 2) (by norm_num) s (fun _ ↦ 1) x]; simp

private def wIuk (s : Set ℝ) (_ : KineticTransport.UnitSphere 2) (u : ℝ) : ℝ :=
  Set.indicator s (fun _ ↦ (KineticTransport.sphereArea 2)⁻¹) u

private lemma wIuk_nn (s : Set ℝ) (v : KineticTransport.UnitSphere 2) (u : ℝ) : 0 ≤ wIuk s v u :=
  Set.indicator_nonneg (fun _ _ ↦ inv_nonneg.mpr (KineticTransport.sphereArea_pos (n := 2) (by
    norm_num)).le) u

private lemma wIuk_int {s : Set ℝ} (hs : MeasurableSet s) :
    Integrable (Function.uncurry (wIuk s))
      (velActMeasure (KineticTransport.sphereMeasure 2)) := by
  have hfn : Function.uncurry (wIuk s) = (Set.univ ×ˢ s).indicator
      (fun _ ↦ (KineticTransport.sphereArea 2)⁻¹) := funext fun ⟨_, u⟩ ↦ by
    by_cases hu : u ∈ s <;> simp [wIuk, hu]
  rw [hfn]; exact (integrable_const _).indicator (MeasurableSet.univ.prod hs)

private lemma avg_wIuk {a b : ℝ} (hab : a ≤ b) (hsub : Set.Icc a b ⊆ activitySet)
    (hlen : b - a = 1) :
    avgCreatedInter (KineticTransport.sphereMeasure 2) (wIuk (Set.Icc a b)) = 1 := by
  rw [avgCreatedInter_apply]
  have hvol : ∀ v, ∫ u in activitySet, wIuk (Set.Icc a b) v u = (KineticTransport.sphereArea 2)⁻¹ :=
    fun _ ↦ by
      dsimp only [wIuk]; rw [setIntegral_indicator measurableSet_Icc, Set.inter_eq_right.mpr hsub,
        setIntegral_const, Measure.real_def, Real.volume_Icc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hab), hlen, one_smul]
  simp_rw [hvol]; rw [integral_const, smul_eq_mul, ← KineticTransport.sphereArea_def,
    mul_inv_cancel₀ (KineticTransport.sphereArea_pos (n := 2) (by norm_num)).ne']

private lemma wIuk_inter_active :
    avgCreatedInter (KineticTransport.sphereMeasure 2) (wIuk activeSet) = 1 :=
  activeSet_def ▸ avg_wIuk zero_le_one (activeSet_def ▸ activeSet_subset_activitySet) (by norm_num)

private lemma wIuk_inter_passive :
    avgCreatedInter (KineticTransport.sphereMeasure 2) (wIuk passiveSet) = 1 :=
  passiveSet_def ▸ avg_wIuk (by norm_num) (passiveSet_def ▸ passiveSet_subset_activitySet)
    (by norm_num)

private lemma wIuk_coll_active :
    avgCreatedColl (KineticTransport.sphereMeasure 2) (wIuk activeSet) = 1 :=
  (avgCreatedColl_apply (KineticTransport.sphereMeasure 2) (wIuk activeSet)).trans
    ((avgCreatedInter_apply (KineticTransport.sphereMeasure 2) (wIuk activeSet)).symm.trans
      wIuk_inter_active)

private lemma wIuk_coll_passive :
    avgCreatedColl (KineticTransport.sphereMeasure 2) (wIuk passiveSet) = 1 :=
  (avgCreatedColl_apply (KineticTransport.sphereMeasure 2) (wIuk passiveSet)).trans
    ((avgCreatedInter_apply (KineticTransport.sphereMeasure 2) (wIuk passiveSet)).symm.trans
      wIuk_inter_passive)

private def wConsParams : ConservativeKineticParams (KineticTransport.sphereMeasure 2) where
  d12 := 1; d21 := 1; d35 := 1; mu13 := 1; mu14 := 1; alpha235 := 1; alpha312 := 1
  eps13 := wIuk activeSet; eps14 := wIuk activeSet
  nu235 := wIuk activeSet; nu312 := wIuk passiveSet
  rates_nonneg := by norm_num
  kernels_nonneg := fun v u ↦ ⟨wIuk_nn _ v u, wIuk_nn _ v u, wIuk_nn _ v u, wIuk_nn _ v u⟩
  kernels_integrable := ⟨wIuk_int measurableSet_activeSet, wIuk_int measurableSet_activeSet,
    wIuk_int measurableSet_activeSet, wIuk_int measurableSet_passiveSet⟩
  nu235_support := fun _ _ hu ↦ Set.indicator_of_notMem hu _
  nu312_support := fun _ _ hu ↦ Set.indicator_of_notMem hu _
  cons_235 := by rw [one_mul]; exact wIuk_inter_active
  cons_312 := by rw [one_mul]; exact wIuk_inter_passive

private def wProlParams :
    ProliferativeKineticParams (KineticTransport.sphereMeasure 2) (EuclideanSpace ℝ (Fin 2)) where
  d12 := 1; d21 := 1; d35 := 1; mu13 := 1; mu14 := 1; mu32 := 1; alpha235 := 1; alpha322 := 1
  kappa2 := 1; eps13 := wIuk activeSet; eps14 := wIuk activeSet; eps32 := wIuk passiveSet
  nu235 := wIuk activeSet; nu322 := wIuk passiveSet; f2Star := fun _ _ ↦ wIuk activeSet
  rates_nonneg := by norm_num
  kernels_nonneg := fun v u ↦
    ⟨wIuk_nn _ v u, wIuk_nn _ v u, wIuk_nn _ v u, wIuk_nn _ v u, wIuk_nn _ v u⟩
  f2Star_nonneg := fun _ _ v u ↦ wIuk_nn _ v u
  kernels_integrable := ⟨wIuk_int measurableSet_activeSet, wIuk_int measurableSet_activeSet,
    wIuk_int measurableSet_passiveSet, wIuk_int measurableSet_activeSet,
    wIuk_int measurableSet_passiveSet⟩
  nu235_support := fun _ _ hu ↦ Set.indicator_of_notMem hu _
  nu322_support := fun _ _ hu ↦ Set.indicator_of_notMem hu _

private lemma const_smul_diff_eq (c d t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    deriv (fun _ : ℝ ↦ c) t -
      doubleDiv (fun _ : EuclideanSpace ℝ (Fin 2) ↦ c • (d • (1 : Matrix (Fin 2) (Fin 2) ℝ))) x =
    0 := by
  rw [show (fun _ : EuclideanSpace ℝ (Fin 2) ↦ c • (d • (1 : Matrix (Fin 2) (Fin 2) ℝ))) =
      fun _ ↦ (c * d) • (1 : Matrix (Fin 2) (Fin 2) ℝ) by ext; simp [mul_assoc]]
  exact const_diff_eq c (c * d) t x

private lemma const_scalar_mat_diff_eq (c t : ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hM : M = (M 0 0) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) (x : EuclideanSpace ℝ (Fin 2)) :
    deriv (fun _ : ℝ ↦ c) t -
      doubleDiv (fun _ : EuclideanSpace ℝ (Fin 2) ↦ c • M) x = 0 := by
  conv_lhs => rw [hM]
  exact const_smul_diff_eq c (M 0 0) t x

/-- Non-vacuity witness: spatially uniform positive equilibrium for `IsMacroLin1Sol` on
`UnitSphere 2` (`n = 2`, `Ω = Set.univ`). -/
theorem exists_positive_isMacroLin1Sol :
    ∃ (P : ConservativeKineticParams (KineticTransport.sphereMeasure 2))
      (D1 D2 D3 : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
      (n4 n5 : EuclideanSpace ℝ (Fin 2) → ℝ) (n1 n2 n3 : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ),
      IsMacroLin1Sol (KineticTransport.sphereMeasure 2) Set.univ D1 D2 D3 P n4 n5 n1 n2 n3 ∧
      (∀ x, 0 < n4 x ∧ 0 < n5 x) ∧ (∀ t x, 0 < n1 t x ∧ 0 < n2 t x ∧ 0 < n3 t x) := by
  refine ⟨wConsParams, pearsonD2 1, pearsonD2 2, pearsonD2 3,
    fun _ ↦ 1, fun _ ↦ 2, fun _ _ ↦ 1, fun _ _ ↦ 2, fun _ _ ↦ 1,
    ⟨fun t _ x _ ↦ ?_, fun t _ x _ ↦ ?_, fun t _ x _ ↦ ?_⟩,
    fun _ ↦ ⟨zero_lt_one, zero_lt_two⟩, fun _ _ ↦ ⟨zero_lt_one, zero_lt_two, zero_lt_one⟩⟩
  · simp only [pearsonD2_eq]; rw [const_smul_diff_eq]; dsimp [wConsParams]
    rw [wIuk_coll_active]; norm_num
  · simp only [pearsonD2_eq]; rw [const_smul_diff_eq]; dsimp [wConsParams]
    rw [wIuk_inter_active]; norm_num
  · simp only [pearsonD2_eq]; rw [const_smul_diff_eq]; dsimp [wConsParams]
    rw [wIuk_inter_passive]; norm_num

/-- Non-vacuity witness: spatially uniform positive equilibrium for `IsMacroCrossSol` on
`UnitSphere 2` with `𝔻₂ ≠ 𝔻₃`. -/
theorem exists_positive_isMacroCrossSol :
    ∃ (P : ConservativeKineticParams (KineticTransport.sphereMeasure 2))
      (D1 D2 D3 : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
      (n4 n5 : EuclideanSpace ℝ (Fin 2) → ℝ) (n1 N : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ),
      IsMacroCrossSol (KineticTransport.sphereMeasure 2) Set.univ D1 D2 D3 P n4 n5 n1 N ∧
      D2 ≠ D3 ∧ (∀ x, 0 < n4 x ∧ 0 < n5 x) ∧ (∀ t x, 0 < n1 t x ∧ 0 < N t x) := by
  refine ⟨wConsParams, pearsonD2 1, pearsonD2 2, pearsonD2 3,
    fun _ ↦ 1, fun _ ↦ 2, fun _ _ ↦ 1, fun _ _ ↦ 3,
    ⟨fun t _ x _ ↦ ?_, fun t _ x _ ↦ ?_⟩, fun h23 ↦ ?_,
    fun _ ↦ ⟨zero_lt_one, zero_lt_two⟩, fun _ _ ↦ ⟨zero_lt_one, by norm_num⟩⟩
  · simp only [pearsonD2_eq]; rw [const_smul_diff_eq]; dsimp [wConsParams]
    rw [wIuk_coll_active]; norm_num
  · simp only [pearsonD2_eq, crossEffectiveDiff_apply]
    exact const_scalar_mat_diff_eq 3 t _ (by ext i j; fin_cases i <;> fin_cases j <;> simp) x
  · rw [pearsonD2_eq, pearsonD2_eq] at h23
    have h0 := congrArg (fun M : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0 0) h23
    norm_num at h0

/-- Non-vacuity witness: spatially uniform positive equilibrium for `IsMacroLin2Sol` on
`UnitSphere 2` (`n = 2`, `Ω = Set.univ`, `n₂* ≡ 1`). -/
theorem exists_positive_isMacroLin2Sol :
    ∃ (P : ProliferativeKineticParams (KineticTransport.sphereMeasure 2) (EuclideanSpace ℝ (Fin 2)))
      (D1 D2 D3 : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
      (n4 n5 : EuclideanSpace ℝ (Fin 2) → ℝ)
      (n2Star n1 n2 n3 : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ),
      IsMacroLin2Sol (KineticTransport.sphereMeasure 2) Set.univ D1 D2 D3 P n4 n5 n2Star n1 n2 n3 ∧
      (∀ x, 0 < n4 x ∧ 0 < n5 x) ∧
      (∀ t x, 0 < n2Star t x ∧ 0 < n1 t x ∧ 0 < n2 t x ∧ 0 < n3 t x) := by
  refine ⟨wProlParams, pearsonD2 1, pearsonD2 2, pearsonD2 3,
    fun _ ↦ 1, fun _ ↦ 6, fun _ _ ↦ 1, fun _ _ ↦ 5 / 2, fun _ _ ↦ 2, fun _ _ ↦ 1,
    ⟨fun t _ x _ ↦ ?_, fun t _ x _ ↦ ?_, fun t _ x _ ↦ ?_⟩,
    fun _ ↦ ⟨zero_lt_one, by norm_num⟩,
    fun _ _ ↦ ⟨zero_lt_one, by norm_num, zero_lt_two, zero_lt_one⟩⟩
  · simp only [pearsonD2_eq]; rw [const_smul_diff_eq]; dsimp [wProlParams]
    rw [wIuk_coll_active]; norm_num
  · simp only [pearsonD2_eq]; rw [const_smul_diff_eq]; dsimp [wProlParams]
    rw [wIuk_inter_active]; norm_num
  · simp only [pearsonD2_eq]; rw [const_smul_diff_eq]; dsimp [wProlParams]
    rw [wIuk_coll_passive, wIuk_inter_passive]; norm_num

/-- Non-vacuity witness: spatially uniform positive equilibrium for `IsMacroNonlinSol` on
`UnitSphere 2` with `𝔻₂ ≠ 𝔻₃` and `n₂* ≡ 1`. -/
theorem exists_positive_isMacroNonlinSol :
    ∃ (P : ProliferativeKineticParams (KineticTransport.sphereMeasure 2) (EuclideanSpace ℝ (Fin 2)))
      (D1 D2 D3 : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
      (n4 n5 : EuclideanSpace ℝ (Fin 2) → ℝ)
      (n2Star n1 N : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ),
      IsMacroNonlinSol (KineticTransport.sphereMeasure 2) Set.univ D1 D2 D3 P n4 n5 n2Star n1 N ∧
      D2 ≠ D3 ∧ (∀ x, 0 < n4 x ∧ 0 < n5 x) ∧
      (∀ t x, 0 < n2Star t x ∧ 0 < n1 t x ∧ 0 < N t x) := by
  refine ⟨wProlParams, pearsonD2 1, pearsonD2 2, pearsonD2 3,
    fun _ ↦ 1, fun _ ↦ 6, fun _ _ ↦ 1, fun _ _ ↦ 5 / 2, fun _ _ ↦ 3,
    ⟨fun t _ x _ ↦ ?_, fun t _ x _ ↦ ?_⟩, fun h23 ↦ ?_,
    fun _ ↦ ⟨zero_lt_one, by norm_num⟩, fun _ _ ↦ ⟨zero_lt_one, by norm_num, by norm_num⟩⟩
  · simp only [pearsonD2_eq]; rw [const_smul_diff_eq]; dsimp [wProlParams]
    rw [wIuk_coll_active, wIuk_coll_passive]; norm_num
  · simp only [pearsonD2_eq, selfEffectiveDiff_apply]
    rw [const_scalar_mat_diff_eq 3 t _
      (by ext i j; fin_cases i <;> fin_cases j <;> simp) x]
    dsimp [wProlParams]; rw [wIuk_coll_passive, wIuk_inter_active]; norm_num
  · rw [pearsonD2_eq, pearsonD2_eq] at h23
    have h0 := congrArg (fun M : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0 0) h23
    norm_num at h0

/-- Counterexample to the printed `-\bar{d}_{12}\bar{d}_{35} n_5 n_1` term in `\eqref{NonLin_macro}`
(`Manuscript.tex:576`) when `\bar{d}_{12} ≠ \bar{d}_{21}`: all Section 3.3 Chapman--Enskog
hypotheses (`\eqref{self_TumorActive}`, `\eqref{self_pi_equa_4}`, `\eqref{rel_selfdiff}`) and
`IsMacroNonlinSol` (with exact `-\bar{d}_{21}`) hold on `UnitSphere 2` with `d₁₂ = 1 ≠ 2 = d₂₁`,
whereas the printed `-\bar{d}_{12}` `N`-equation evaluates to `0 ≠ 5`. -/
theorem erratum_eq576_d12_d21_counterexample :
    ∃ (P : ProliferativeKineticParams (KineticTransport.sphereMeasure 2) (EuclideanSpace ℝ (Fin 2)))
      (D1 D2 D3 : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
      (n4 n5 : EuclideanSpace ℝ (Fin 2) → ℝ) (n2Star n1 N : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ),
      P.d12 ≠ P.d21 ∧
      IsMacroNonlinSol (KineticTransport.sphereMeasure 2) Set.univ D1 D2 D3 P n4 n5 n2Star n1 N ∧
      deriv (fun s ↦ N s 0) 1 - doubleDiv (fun y ↦ N 1 y • selfEffectiveDiff D2 D3 P.d35
        P.mu32 (avgCreatedColl (KineticTransport.sphereMeasure 2) P.eps32) (N 1) n5 y) 0 ≠
        (N 1 0 / (P.d35 * n5 0 + N 1 0 * (P.mu32 *
            avgCreatedColl (KineticTransport.sphereMeasure 2) P.eps32))) *
          (-P.d12 * P.d35 * n5 0 * n1 1 0 + P.mu32 *
            avgCreatedColl (KineticTransport.sphereMeasure 2) P.eps32 * P.alpha235 *
            avgCreatedInter (KineticTransport.sphereMeasure 2) P.nu235 * n5 0 * N 1 0 -
            P.kappa2 * P.d35 * n5 0) + P.kappa2 * n2Star 1 0 := by
  let P : ProliferativeKineticParams (KineticTransport.sphereMeasure 2) (EuclideanSpace ℝ (Fin 2))
    :=
    { wProlParams with d21 := 2, rates_nonneg := by dsimp [wProlParams]; norm_num }
  refine ⟨P, pearsonD2 1, pearsonD2 2, pearsonD2 3,
    fun _ ↦ 1, fun _ ↦ 6, fun _ _ ↦ 6, fun _ _ ↦ 5 / 2, fun _ _ ↦ 3,
    by dsimp [P, wProlParams]; norm_num,
    isMacroNonlinSol_of_chapmanEnskog (KineticTransport.sphereMeasure 2) isOpen_univ
      (n2 := fun _ _ ↦ 2) (n3 := fun _ _ ↦ 1) (fun _ _ _ _ ↦ by norm_num)
      (fun _ _ _ _ ↦ by dsimp [P, wProlParams]; rw [wIuk_coll_passive]; norm_num)
      (fun t _ x _ ↦ by
        simp only [pearsonD2_eq]; rw [const_smul_diff_eq]; dsimp [P, wProlParams]
        rw [wIuk_coll_active]; norm_num)
      (fun t _ x _ ↦ by
        simp only [pearsonD2_eq]
        have hdd := doubleDiv_const_matrix ((2 : ℝ) • ((2 ^ 2 / 2 : ℝ) •
          (1 : Matrix (Fin 2) (Fin 2) ℝ))) x
        convert hasDerivAt_const t (2 : ℝ) using 1
        dsimp [P, wProlParams]; rw [hdd, wIuk_inter_active]; norm_num)
      (fun t _ x _ ↦ by
        simp only [pearsonD2_eq]
        rw [doubleDiv_const_matrix ((1 : ℝ) • ((3 ^ 2 / 2 : ℝ) •
          (1 : Matrix (Fin 2) (Fin 2) ℝ))) x]
        exact hasDerivAt_const t (1 : ℝ))
      (fun _ _ _ _ ↦ contDiffAt_const) (fun _ _ _ _ ↦ contDiffAt_const)
      (fun _ _ ↦ by
        rw [pearsonD2_eq]
        exact contDiffAt_pi.mpr fun _ ↦ contDiffAt_pi.mpr fun _ ↦ contDiffAt_const)
      (fun _ _ ↦ by
        rw [pearsonD2_eq]
        exact contDiffAt_pi.mpr fun _ ↦ contDiffAt_pi.mpr fun _ ↦ contDiffAt_const), ?_⟩
  simp only [pearsonD2_eq, selfEffectiveDiff_apply]
  rw [const_scalar_mat_diff_eq 3 1 _ (by ext i j; fin_cases i <;> fin_cases j <;> simp) 0]
  dsimp [P, wProlParams]; rw [wIuk_coll_passive, wIuk_inter_active]; norm_num

end Witnesses

end Papers.arxiv_2410_17420
