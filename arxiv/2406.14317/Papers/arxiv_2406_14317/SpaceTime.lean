module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florent Renac, "Maximum principle
   preserving time implicit DGSEM for nonlinear scalar conservation laws", arXiv:2406.14317,
   https://arxiv.org/abs/2406.14317. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_14317.Defs
public import Papers.arxiv_2406_14317.DGSEMAlgebra
public import Papers.arxiv_2406_14317.FluxLemmas
public import Papers.arxiv_2406_14317.SpaceTimeExist
public import Papers.arxiv_2406_14317.SpaceTimeUniq

/-!
# Space-Time Implicit DGSEM: Combined Well-Posedness, Maximum Principle, and Square Entropy

Combines Section 4 existence (`SpaceTimeExist`) and direct `ν = 0` uniqueness (`SpaceTimeUniq`)
for the space-time implicit DGSEM with local graph viscosity (`arXiv:2406.14317`), and establishes:

- **Interval monotonicity helpers**: `IsFluxLipschitzOn.mono`, `IsMonotoneInterfaceFlux.mono`.
- **Theorem 4.2 (`th:exist_uniq_sol_stDGSEM_GV`)**: `existsUnique_spaceTimeDGSEMSolution`.
- **Corollary 4.3 (`th:corollary_MP_st_DGSEM`)**: `spaceTimeDGSEMSolution_mem_Icc_of_sub` and
  `spaceTimeDGSEMSolution_min_max_fintype`.
- **Square entropy threshold (`rk:square_entropy2` and Section 5)**:
  `spaceTime_squareEntropy_threshold` and `spaceTime_squareEntropy_min_max_fintype`.

All theorems rely only on standard Lean axioms.

## Source correspondence

- `article_implicit_DGSEM_scalar_NL_eqn.tex` (`arXiv:2406.14317`):
  - Theorem 4.2 `th:exist_uniq_sol_stDGSEM_GV` (L878–886),
  - Corollary 4.3 `th:corollary_MP_st_DGSEM` (L965–971),
  - Remark `rk:square_entropy2` (L802–804) & Section 5 square-entropy setup (L1022).
-/

public section

namespace Papers.arxiv_2406_14317

open NumericalAnalysis.SummationByParts NumericalAnalysis.DiscontinuousGalerkin
open NumericalAnalysis.FiniteVolume

/-! ### 1. Sub-Interval Monotonicity of Flux and Entropy Ratio Bounds -/

section SubIntervalMono

/-- Restricting `[m', M'] ⊆ [m, M]` preserves `IsFluxLipschitzOn`. -/
theorem IsFluxLipschitzOn.mono {f : ℝ → EuclideanSpace ℝ (Fin 2)} {m' M' m M Lf : ℝ}
    (hf : IsFluxLipschitzOn f m M Lf) (hsub : Set.Icc m' M' ⊆ Set.Icc m M) :
    IsFluxLipschitzOn f m' M' Lf := by
  rw [isFluxLipschitzOn_iff] at hf ⊢
  exact ⟨hf.1, fun uL huL uR huR n hn ↦ hf.2 uL (hsub huL) uR (hsub huR) n hn⟩

/-- Restricting `[m', M'] ⊆ [m, M]` preserves `IsMonotoneInterfaceFlux`. -/
theorem IsMonotoneInterfaceFlux.mono {f : ℝ → EuclideanSpace ℝ (Fin 2)} {m' M' m M L₁ L₂ : ℝ}
    {hIf : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hMono : IsMonotoneInterfaceFlux f m M L₁ L₂ hIf) (hsub : Set.Icc m' M' ⊆ Set.Icc m M) :
    IsMonotoneInterfaceFlux f m' M' L₁ L₂ hIf := by
  rw [isMonotoneInterfaceFlux_iff] at hMono ⊢
  refine ⟨hMono.1, hMono.2.1, fun u hu n hn ↦ hMono.2.2.1 u (hsub hu) n hn,
    fun uL huL uR huR n hn ↦ hMono.2.2.2.1 uL (hsub huL) uR (hsub huR) n hn,
    fun n hn uR huR ↦ (hMono.2.2.2.2.1 n hn uR (hsub huR)).mono hsub,
    fun n hn uL huL ↦ (hMono.2.2.2.2.2.1 n hn uL (hsub huL)).mono hsub,
    fun n hn u₁ h1 u₂ h2 uR hR ↦
      hMono.2.2.2.2.2.2.1 n hn u₁ (hsub h1) u₂ (hsub h2) uR (hsub hR),
    fun n hn uL hL u₁ h1 u₂ h2 ↦
      hMono.2.2.2.2.2.2.2 n hn uL (hsub hL) u₁ (hsub h1) u₂ (hsub h2)⟩

private lemma spaceTime_entropyRatioBound_mono {ϑ : ℝ → ℝ} (hϑ : IsStrictConvexEntropy ϑ)
    {m' M' m M : ℝ} (hsub : Set.Icc m' M' ⊆ Set.Icc m M) :
    entropyRatioBound ϑ m' M' ≤ entropyRatioBound ϑ m M := by
  by_cases hmM : m' < M'
  · rw [entropyRatioBound_def, entropyRatioBound_def]
    refine csSup_le
      ⟨_, M', Set.right_mem_Icc.mpr hmM.le, m', Set.left_mem_Icc.mpr hmM.le, hmM.ne', rfl⟩
      fun r ⟨uR, huR, uL, huL, hne, hr⟩ ↦ ?_
    exact hr ▸ le_csSup (bddAbove_entropyRatioSet hϑ m M)
      ⟨uR, hsub huR, uL, hsub huL, hne, rfl⟩
  · have hempty : { r : ℝ | ∃ uR ∈ Set.Icc m' M', ∃ uL ∈ Set.Icc m' M', uR ≠ uL ∧
        r = deriv (deriv ϑ) uR * (uR - uL) / (entropyVar ϑ uR - entropyVar ϑ uL) } = ∅ := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro uR huR uL huL hne _
      exact hne (le_antisymm (huR.2.trans ((not_lt.mp hmM).trans huL.1))
        (huL.2.trans ((not_lt.mp hmM).trans huR.1)))
    rw [entropyRatioBound_def, hempty, Real.sSup_empty]
    exact entropyRatioBound_nonneg hϑ m M

end SubIntervalMono

/-! ### 2. Combined Theorem 4.2 and Corollary 4.3 (Discrete Maximum Principle) -/

section WellPosednessAndMP

/-- **Theorem 4.2 (`th:exist_uniq_sol_stDGSEM_GV`)**: for `0 < dt` and graph viscosities `d, dn`
satisfying the admissibility bounds, the space-time implicit DGSEM admits a unique `[m, M]`-valued
solution `U`. -/
theorem existsUnique_spaceTimeDGSEMSolution {K : Type*} {p q : ℕ} (mesh : DGSEMMesh K p)
    (hq : 1 ≤ q) {f : ℝ → EuclideanSpace ℝ (Fin 2)}
    {hIf : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} {ϑ : ℝ → ℝ}
    {m M Lf L₁ L₂ dt dn : ℝ} (hϑ : IsStrictConvexEntropy ϑ)
    (hf : IsFluxLipschitzOn f m M Lf) (hMono : IsMonotoneInterfaceFlux f m M L₁ L₂ hIf)
    (hdt : 0 < dt) (d : K → ℝ)
    (hd : ∀ κ, 4 * Lf * entropyRatioBound ϑ m M * maxOffDiagDiffRatio p ≤ d κ)
    (hdn : 2 * entropyRatioBound ϑ m M * maxOffDiagDiffRatio q ≤ dn)
    (UPrev : K → Fin (p + 1) → Fin (p + 1) → ℝ)
    (hUPrev : ∀ κ i j, UPrev κ i j ∈ Set.Icc m M) :
    ∃! U : K → Fin (p + 1) → Fin (p + 1) → Fin (q + 1) → ℝ,
      (∀ κ i j r, U κ i j r ∈ Set.Icc m M) ∧
        IsSpaceTimeDGSEMSolution mesh q f (ecFlux ϑ f) hIf (ecTimeFlux ϑ) dt dn d UPrev U := by
  obtain ⟨U, hU_mem, hU_sol⟩ := exists_spaceTimeDGSEMSolution_mem_Icc mesh hq hϑ hf hMono hdt.le
    d hd hdn UPrev hUPrev
  exact ⟨U, ⟨hU_mem, hU_sol⟩, fun W ⟨hW_mem, hW_sol⟩ ↦
    unique_spaceTimeDGSEMSolution_mem_Icc mesh hq hϑ hf hMono hdt d hd hdn UPrev W U hW_mem
      hU_mem hW_sol hU_sol⟩

/-- **Corollary 4.3 (`th:corollary_MP_st_DGSEM`, sub-interval form)**: if `[m', M'] ⊆ [m, M]` and
the previous slab state `UPrev` takes all values in `[m', M']`, then any `[m, M]`-valued solution
`U` to the space-time DGSEM takes all nodal values in `[m', M']`. -/
theorem spaceTimeDGSEMSolution_mem_Icc_of_sub {K : Type*} {p q : ℕ} (mesh : DGSEMMesh K p)
    (hq : 1 ≤ q) {f : ℝ → EuclideanSpace ℝ (Fin 2)}
    {hIf : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} {ϑ : ℝ → ℝ}
    {m M m' M' Lf L₁ L₂ dt dn : ℝ} (hϑ : IsStrictConvexEntropy ϑ)
    (hf : IsFluxLipschitzOn f m M Lf) (hMono : IsMonotoneInterfaceFlux f m M L₁ L₂ hIf)
    (hdt : 0 < dt) (d : K → ℝ)
    (hd : ∀ κ, 4 * Lf * entropyRatioBound ϑ m M * maxOffDiagDiffRatio p ≤ d κ)
    (hdn : 2 * entropyRatioBound ϑ m M * maxOffDiagDiffRatio q ≤ dn)
    (hsub : Set.Icc m' M' ⊆ Set.Icc m M)
    {UPrev : K → Fin (p + 1) → Fin (p + 1) → ℝ}
    (hUPrev : ∀ κ i j, UPrev κ i j ∈ Set.Icc m' M')
    {U : K → Fin (p + 1) → Fin (p + 1) → Fin (q + 1) → ℝ}
    (hU_mem : ∀ κ i j r, U κ i j r ∈ Set.Icc m M)
    (hSol : IsSpaceTimeDGSEMSolution mesh q f (ecFlux ϑ f) hIf (ecTimeFlux ϑ) dt dn d UPrev U) :
    ∀ κ i j r, U κ i j r ∈ Set.Icc m' M' := by
  have hLf : 0 ≤ Lf := ((isFluxLipschitzOn_iff f m M Lf).mp hf).1
  have hLu_mono : entropyRatioBound ϑ m' M' ≤ entropyRatioBound ϑ m M :=
    spaceTime_entropyRatioBound_mono hϑ hsub
  have hd' : ∀ κ, 4 * Lf * entropyRatioBound ϑ m' M' * maxOffDiagDiffRatio p ≤ d κ := fun κ ↦ by
    calc 4 * Lf * entropyRatioBound ϑ m' M' * maxOffDiagDiffRatio p
        ≤ 4 * Lf * entropyRatioBound ϑ m M * maxOffDiagDiffRatio p :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLu_mono (by positivity))
            (maxOffDiagDiffRatio_nonneg p)
      _ ≤ d κ := hd κ
  have hdn' : 2 * entropyRatioBound ϑ m' M' * maxOffDiagDiffRatio q ≤ dn := by
    calc 2 * entropyRatioBound ϑ m' M' * maxOffDiagDiffRatio q
        ≤ 2 * entropyRatioBound ϑ m M * maxOffDiagDiffRatio q :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLu_mono (by norm_num))
            (maxOffDiagDiffRatio_nonneg q)
      _ ≤ dn := hdn
  obtain ⟨W, hW_mem, hW_sol⟩ := exists_spaceTimeDGSEMSolution_mem_Icc mesh hq hϑ (hf.mono hsub)
    (hMono.mono hsub) hdt.le d hd' hdn' UPrev hUPrev
  have hUW := unique_spaceTimeDGSEMSolution_mem_Icc mesh hq hϑ hf hMono hdt d hd hdn UPrev U W
    hU_mem (fun κ i j r ↦ hsub (hW_mem κ i j r)) hSol hW_sol
  subst hUW
  exact hW_mem

/-- **Corollary 4.3 (`th:corollary_MP_st_DGSEM`, finite-mesh global min/max form)**: on a finite
nonempty mesh, every `[m, M]`-valued solution satisfies
`min_{κ', k, l} UPrev_{κ'}^{kl} ≤ U_κ^{ij, r} ≤ max_{κ', k, l} UPrev_{κ'}^{kl}`. -/
theorem spaceTimeDGSEMSolution_min_max_fintype {K : Type*} [Fintype K] [Nonempty K]
    {p q : ℕ} (mesh : DGSEMMesh K p) (hq : 1 ≤ q)
    {f : ℝ → EuclideanSpace ℝ (Fin 2)}
    {hIf : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} {ϑ : ℝ → ℝ}
    {m M Lf L₁ L₂ dt dn : ℝ} (hϑ : IsStrictConvexEntropy ϑ)
    (hf : IsFluxLipschitzOn f m M Lf) (hMono : IsMonotoneInterfaceFlux f m M L₁ L₂ hIf)
    (hdt : 0 < dt) (d : K → ℝ)
    (hd : ∀ κ, 4 * Lf * entropyRatioBound ϑ m M * maxOffDiagDiffRatio p ≤ d κ)
    (hdn : 2 * entropyRatioBound ϑ m M * maxOffDiagDiffRatio q ≤ dn)
    {UPrev : K → Fin (p + 1) → Fin (p + 1) → ℝ}
    (hUPrev : ∀ κ i j, UPrev κ i j ∈ Set.Icc m M)
    {U : K → Fin (p + 1) → Fin (p + 1) → Fin (q + 1) → ℝ}
    (hU_mem : ∀ κ i j r, U κ i j r ∈ Set.Icc m M)
    (hSol : IsSpaceTimeDGSEMSolution mesh q f (ecFlux ϑ f) hIf (ecTimeFlux ϑ) dt dn d UPrev U) :
    let m' : ℝ := Finset.univ.inf' Finset.univ_nonempty
      (fun t : K × Fin (p + 1) × Fin (p + 1) ↦ UPrev t.1 t.2.1 t.2.2)
    let M' : ℝ := Finset.univ.sup' Finset.univ_nonempty
      (fun t : K × Fin (p + 1) × Fin (p + 1) ↦ UPrev t.1 t.2.1 t.2.2)
    ∀ κ i j r, m' ≤ U κ i j r ∧ U κ i j r ≤ M' := by
  intro m' M'
  let fU : K × Fin (p + 1) × Fin (p + 1) → ℝ := fun t ↦ UPrev t.1 t.2.1 t.2.2
  have hm_le : m ≤ m' :=
    Finset.le_inf' Finset.univ_nonempty fU fun t _ ↦ (hUPrev t.1 t.2.1 t.2.2).1
  have hM_le : M' ≤ M :=
    Finset.sup'_le Finset.univ_nonempty fU fun t _ ↦ (hUPrev t.1 t.2.1 t.2.2).2
  have hsub : Set.Icc m' M' ⊆ Set.Icc m M := Set.Icc_subset_Icc hm_le hM_le
  have hUPrev' : ∀ κ i j, UPrev κ i j ∈ Set.Icc m' M' := fun κ i j ↦
    ⟨Finset.inf'_le fU (Finset.mem_univ (κ, i, j)),
      Finset.le_sup' fU (Finset.mem_univ (κ, i, j))⟩
  exact spaceTimeDGSEMSolution_mem_Icc_of_sub mesh hq hϑ hf hMono hdt d hd hdn hsub hUPrev'
    hU_mem hSol

end WellPosednessAndMP

/-! ### 3. Square Entropy Threshold for Space-Time DGSEM -/

section SquareEntropyThreshold

/-- **Square entropy threshold for space-time DGSEM (`rk:square_entropy2` and Section 5)**: for the
quadratic entropy `ϑ = halfSq` (`L_u ≤ 1`), the viscosity thresholds
`4 * Lf * maxOffDiagDiffRatio p ≤ d κ` and `2 * maxOffDiagDiffRatio q ≤ dn` suffice for
existence, uniqueness, the sharp discrete maximum principle, cellwise smooth convex entropy
stability, and cellwise Kružkov entropy stability. -/
theorem spaceTime_squareEntropy_threshold {K : Type*} {p q : ℕ} (mesh : DGSEMMesh K p)
    (hq : 1 ≤ q) {f : ℝ → EuclideanSpace ℝ (Fin 2)}
    {hIf : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {m M Lf L₁ L₂ dt dn : ℝ} (hf : IsFluxLipschitzOn f m M Lf)
    (hMono : IsMonotoneInterfaceFlux f m M L₁ L₂ hIf) (hdt : 0 < dt) (d : K → ℝ)
    (hd : ∀ κ, 4 * Lf * maxOffDiagDiffRatio p ≤ d κ)
    (hdn : 2 * maxOffDiagDiffRatio q ≤ dn)
    (UPrev : K → Fin (p + 1) → Fin (p + 1) → ℝ)
    (hUPrev : ∀ κ i j, UPrev κ i j ∈ Set.Icc m M) :
    (∃! U : K → Fin (p + 1) → Fin (p + 1) → Fin (q + 1) → ℝ,
      (∀ κ i j r, U κ i j r ∈ Set.Icc m M) ∧
        IsSpaceTimeDGSEMSolution mesh q f (ecFlux halfSq f) hIf (ecTimeFlux halfSq)
          dt dn d UPrev U) ∧
    (∀ U : K → Fin (p + 1) → Fin (p + 1) → Fin (q + 1) → ℝ,
      (∀ κ i j r, U κ i j r ∈ Set.Icc m M) →
      IsSpaceTimeDGSEMSolution mesh q f (ecFlux halfSq f) hIf (ecTimeFlux halfSq)
        dt dn d UPrev U →
      (∀ ⦃m' M' : ℝ⦄, Set.Icc m' M' ⊆ Set.Icc m M →
        (∀ κ i j, UPrev κ i j ∈ Set.Icc m' M') →
        ∀ κ i j r, U κ i j r ∈ Set.Icc m' M') ∧
      (∀ (η : ℝ → ℝ) (qFlux : ℝ → EuclideanSpace ℝ (Fin 2)),
        IsSmoothEntropyPair f m M η qFlux →
        ∀ κ : K,
          dgsemCellAverage mesh κ (fun κ' i j ↦ η (U κ' i j (Fin.last q))) ≤
            dgsemCellAverage mesh κ (fun κ' i j ↦ η (UPrev κ' i j)) -
              (dt / dgsemCellMeasure mesh κ) *
                ∑ r : Fin (q + 1), (gllRefWeights q r / 2) *
                  ∑ e : EdgeSide, ∑ k : Fin (p + 1), gllRefWeights p k * mesh.faceJac κ e k *
                    numericalEntropyFlux f qFlux hIf η m M
                      (U κ (edgeNode p e k).1 (edgeNode p e k).2 r)
                      (outerTrace mesh (fun κ' i' j' ↦ U κ' i' j' r) κ e k)
                      (mesh.faceNormal κ e k)) ∧
      (∀ (Kval : ℝ), Kval ∈ Set.Icc m M →
        ∀ κ : K,
          dgsemCellAverage mesh κ (fun κ' i j ↦ kruzkovEntropy Kval (U κ' i j (Fin.last q))) ≤
            dgsemCellAverage mesh κ (fun κ' i j ↦ kruzkovEntropy Kval (UPrev κ' i j)) -
              (dt / dgsemCellMeasure mesh κ) *
                ∑ r : Fin (q + 1), (gllRefWeights q r / 2) *
                  ∑ e : EdgeSide, ∑ k : Fin (p + 1), gllRefWeights p k * mesh.faceJac κ e k *
                    kruzkovNumericalFlux hIf Kval
                      (U κ (edgeNode p e k).1 (edgeNode p e k).2 r)
                      (outerTrace mesh (fun κ' i' j' ↦ U κ' i' j' r) κ e k)
                      (mesh.faceNormal κ e k))) := by
  have hLf : 0 ≤ Lf := ((isFluxLipschitzOn_iff f m M Lf).mp hf).1
  have hLu_le : entropyRatioBound halfSq m M ≤ 1 := entropyRatioBound_halfSq_le_one m M
  have hd' : ∀ κ, 4 * Lf * entropyRatioBound halfSq m M * maxOffDiagDiffRatio p ≤ d κ :=
    fun κ ↦ by
      calc 4 * Lf * entropyRatioBound halfSq m M * maxOffDiagDiffRatio p
          ≤ 4 * Lf * 1 * maxOffDiagDiffRatio p :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLu_le (by positivity))
              (maxOffDiagDiffRatio_nonneg p)
        _ = 4 * Lf * maxOffDiagDiffRatio p := by ring
        _ ≤ d κ := hd κ
  have hdn' : 2 * entropyRatioBound halfSq m M * maxOffDiagDiffRatio q ≤ dn := by
    calc 2 * entropyRatioBound halfSq m M * maxOffDiagDiffRatio q
        ≤ 2 * 1 * maxOffDiagDiffRatio q :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLu_le (by norm_num))
            (maxOffDiagDiffRatio_nonneg q)
      _ = 2 * maxOffDiagDiffRatio q := by ring
      _ ≤ dn := hdn
  refine ⟨existsUnique_spaceTimeDGSEMSolution mesh hq isStrictConvexEntropy_halfSq hf hMono hdt
    d hd' hdn' UPrev hUPrev, fun U hU_mem hSol ↦ ⟨fun m' M' hsub hUPrev' ↦
    spaceTimeDGSEMSolution_mem_Icc_of_sub mesh hq isStrictConvexEntropy_halfSq hf hMono hdt d hd'
      hdn' hsub hUPrev' hU_mem hSol, fun η qFlux hPair κ ↦
    spaceTimeDGSEMSolution_entropy_ineq mesh hq isStrictConvexEntropy_halfSq hf hMono hPair
      hdt.le d hd' hdn' hUPrev hU_mem hSol κ, fun Kval hK κ ↦
    spaceTimeDGSEMSolution_kruzkov_ineq mesh hq isStrictConvexEntropy_halfSq hf hMono hdt.le d hd'
      hdn' hUPrev hU_mem hSol hK κ⟩⟩

/-- Finite-mesh global min/max maximum principle under the square-entropy viscosity threshold. -/
theorem spaceTime_squareEntropy_min_max_fintype {K : Type*} [Fintype K] [Nonempty K]
    {p q : ℕ} (mesh : DGSEMMesh K p) (hq : 1 ≤ q)
    {f : ℝ → EuclideanSpace ℝ (Fin 2)}
    {hIf : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {m M Lf L₁ L₂ dt dn : ℝ} (hf : IsFluxLipschitzOn f m M Lf)
    (hMono : IsMonotoneInterfaceFlux f m M L₁ L₂ hIf) (hdt : 0 < dt) (d : K → ℝ)
    (hd : ∀ κ, 4 * Lf * maxOffDiagDiffRatio p ≤ d κ)
    (hdn : 2 * maxOffDiagDiffRatio q ≤ dn)
    {UPrev : K → Fin (p + 1) → Fin (p + 1) → ℝ}
    (hUPrev : ∀ κ i j, UPrev κ i j ∈ Set.Icc m M)
    {U : K → Fin (p + 1) → Fin (p + 1) → Fin (q + 1) → ℝ}
    (hU_mem : ∀ κ i j r, U κ i j r ∈ Set.Icc m M)
    (hSol : IsSpaceTimeDGSEMSolution mesh q f (ecFlux halfSq f) hIf (ecTimeFlux halfSq)
      dt dn d UPrev U) :
    let m' : ℝ := Finset.univ.inf' Finset.univ_nonempty
      (fun t : K × Fin (p + 1) × Fin (p + 1) ↦ UPrev t.1 t.2.1 t.2.2)
    let M' : ℝ := Finset.univ.sup' Finset.univ_nonempty
      (fun t : K × Fin (p + 1) × Fin (p + 1) ↦ UPrev t.1 t.2.1 t.2.2)
    ∀ κ i j r, m' ≤ U κ i j r ∧ U κ i j r ≤ M' := by
  intro m' M'
  let fU : K × Fin (p + 1) × Fin (p + 1) → ℝ := fun t ↦ UPrev t.1 t.2.1 t.2.2
  have hm_le : m ≤ m' :=
    Finset.le_inf' Finset.univ_nonempty fU fun t _ ↦ (hUPrev t.1 t.2.1 t.2.2).1
  have hM_le : M' ≤ M :=
    Finset.sup'_le Finset.univ_nonempty fU fun t _ ↦ (hUPrev t.1 t.2.1 t.2.2).2
  have hUPrev' : ∀ κ i j, UPrev κ i j ∈ Set.Icc m' M' := fun κ i j ↦
    ⟨Finset.inf'_le fU (Finset.mem_univ (κ, i, j)),
      Finset.le_sup' fU (Finset.mem_univ (κ, i, j))⟩
  exact (spaceTime_squareEntropy_threshold mesh hq hf hMono hdt d hd hdn UPrev hUPrev).2 U
    hU_mem hSol |>.1 (Set.Icc_subset_Icc hm_le hM_le) hUPrev'

end SquareEntropyThreshold

end Papers.arxiv_2406_14317
