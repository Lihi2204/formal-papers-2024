module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Lidard, Haimin Hu, Asher Hancock,
   Zixu Zhang, Albert Gimó Contreras, Vikash Modi, Jonathan DeCastro, Deepak Gopinath, Guy
   Rosman, Naomi Ehrich Leonard, María Santos, Jaime Fernández Fisac, "Blending Data-Driven
   Priors in Dynamic Games", arXiv:2402.14174 (v1), https://arxiv.org/abs/2402.14174. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_14174.GlobalNash

/-!
# Coupled KL-LQG Witness Game and Theorem 1 / Proposition 1 Errata Counterexamples

Non-degenerate intended-domain witness (`N = 2, n_x = 2, m_i = 1, T = 1`) jointly satisfying
`ClosedLoopKLLQGGame.WellPosed` and `ClosedLoopKLLQGGame.HasUniqueRiccatiSolution`, together with
compiling counterexamples for the omitted Riccati uniqueness assumption and printed sign errors in
Theorem 1 (`thm:global_nash`) and Proposition 1 (`prop:cl_guide`) of Lidard et al., *Blending
Data-Driven Priors in Dynamic Games* (`arXiv:2402.14174v1`).

## Main declarations

* `Papers.arxiv_2402_14174.coupledWitnessGame`,
  `Papers.arxiv_2402_14174.coupledWitnessGame_wellPosed`,
  `Papers.arxiv_2402_14174.coupledWitnessGame_hasUniqueRiccatiSolution_and_fbne`:
  non-degenerate two-player, two-state, two-stage coupled closed-loop KL-LQG game jointly
  satisfying `WellPosed`, `HasUniqueRiccatiSolution`, and existence/uniqueness of its FBNE.
* `Papers.arxiv_2402_14174.omittedUniquenessCounterexample`,
  `Papers.arxiv_2402_14174.omittedUniquenessCounterexample_wellPosed`,
  `Papers.arxiv_2402_14174.not_exists_fbne_omittedUniquenessCounterexample`: $N = 2, n_x = 2,
  T = 1$ well-posed KL-LQG game whose stage-0 coupled Riccati operator is singular and that admits
  no feedback Nash equilibrium.
* `Papers.arxiv_2402_14174.eqUpdateSignCounterexample`,
  `Papers.arxiv_2402_14174.eqUpdateSignCounterexample_z_ne`: counterexample to the printed sign
  $(\kappa_t^i - \tilde{\mu}_t^i)$ in Eq. `(11)`.
* `Papers.arxiv_2402_14174.eqClUpdateSignCounterexample`,
  `Papers.arxiv_2402_14174.eqClUpdateSignCounterexample_Z_z_ne`: counterexample to the printed
  signs $(K_t^i + \tilde{K}_t^i)$ and $(\kappa_t^i + \tilde{\kappa}_t^i)$ in Eq. `(14)`.

## Source correspondence

* `subtex/formulation.tex`:
  * Lines 442–497:
    `omittedUniquenessCounterexample`, `not_exists_fbne_omittedUniquenessCounterexample`,
    `eqUpdateSignCounterexample_z_ne`.
  * Lines 556–588:
    `coupledWitnessGame_hasUniqueRiccatiSolution_and_fbne`, `eqClUpdateSignCounterexample_Z_z_ne`.
* `subtex/appendix.tex`: lines 94–258 and 325–351.

## Formalization Notes

1. Theorem 1 (`\label{thm:global_nash}`, `subtex/formulation.tex` lines 442–497) omits the
   unique-solvability assumption on the stagewise coupled Riccati equations (`subtex/appendix.tex`
   line 257); `not_exists_fbne_omittedUniquenessCounterexample` shows no FBNE need exist without it.
2. Eq. `(11)` (`\label{eq:update}`, `subtex/formulation.tex` line 492) writes
   $(\kappa_t^i - \tilde{\mu}_t^i)$ instead of $(\kappa_t^i + \tilde{\mu}_t^i)$
   (`eqUpdateSignCounterexample_z_ne`).
3. Eq. `(14)` (`\label{eq:cl_update}`, `subtex/formulation.tex` lines 580–583) writes
   $(K_t^i + \tilde{K}_t^i)$ and $(\kappa_t^i + \tilde{\kappa}_t^i)$ instead of
   $(K_t^i - \tilde{K}_t^i)$ and $(\kappa_t^i - \tilde{\kappa}_t^i)$
   (`eqClUpdateSignCounterexample_Z_z_ne`).
-/

public section

open InformationTheory MeasureTheory Matrix ProbabilityTheory Set
open scoped ENNReal NNReal MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2402_14174

local postfix:1024 "ᴸ" => Matrix.toEuclideanLin
local prefix:max "𝔼 " => EuclideanSpace ℝ

/-! ### 1. Non-Degenerate Intended-Domain Witness (`N = 2, n_x = 2, T = 1`) -/

section Witness

private noncomputable def e2 (v : Fin 2 → ℝ) : 𝔼 (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm v
private noncomputable def e1 (x : ℝ) : 𝔼 (Fin 1) := EuclideanSpace.single 0 x

private lemma coupledQ_posDef :
    (Matrix.of ![![(2 : ℝ), 1], ![1, 2]]).PosDef := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 0]]
  have hEq : Matrix.of ![![(2 : ℝ), 1], ![1, 2]] = (1 : Matrix (Fin 2) (Fin 2) ℝ) + Mᵀ * M := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [M, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  rw [hEq]
  have hM : (Mᵀ * M).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.PosSemidef.one (n := Fin 2) (R := ℝ)).conjTranspose_mul_mul_same M
  exact Matrix.PosDef.one.add_posSemidef hM

/-- Non-degenerate coupled $N = 2, n_x = 2, m_i = 1, T = 1$ closed-loop KL-LQG game with
non-diagonal state costs, positive initial and disturbance covariances, and nontrivial closed-loop
reference gains and offsets. -/
noncomputable def coupledWitnessGame : ClosedLoopKLLQGGame (Fin 2) 1 (Fin 2) (fun _ ↦ Fin 1) where
  initMean := e2 ![1, -1]
  initCov := 1
  distCov := 1
  A _ := 1
  B i _ := if i = 0 then Matrix.of ![![1], ![0]] else Matrix.of ![![0], ![1]]
  Q _ _ := Matrix.of ![![2, 1], ![1, 2]]
  R _ _ _ := 1
  regWeight _ := 1
  refGain i t := if t = 0 then (if i = 0 then Matrix.of ![![1, -1]] else Matrix.of ![![0, 1]])
    else 0
  refOffset i t := if t = 0 then (if i = 0 then e1 1 else e1 (-1)) else 0
  refCov _ _ := 1

/-- `coupledWitnessGame` satisfies `ClosedLoopKLLQGGame.WellPosed`. -/
theorem coupledWitnessGame_wellPosed : coupledWitnessGame.WellPosed where
  initCov_psd := Matrix.PosSemidef.one
  distCov_psd := Matrix.PosSemidef.one
  Q_psd _ _ := coupledQ_posDef.posSemidef
  R_offDiag_psd _ _ _ _ := Matrix.PosSemidef.one
  R_diag_pd _ _ := Matrix.PosDef.one
  reg_pos _ := zero_lt_one
  refCov_pd _ _ := Matrix.PosDef.one

private lemma toEuclideanLin_single_apply {a b : Type*} [Fintype b] [DecidableEq b]
    (M : Matrix a b ℝ) (i : a) (j : b) : (Mᴸ (EuclideanSpace.single j 1)) i = M i j := by
  change (M.toLpLin 2 2 (PiLp.single 2 j 1)).ofLp i = M i j
  rw [Matrix.ofLp_toLpLin]
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

private lemma coupledWitnessGame_riccati_stage1 :
    Function.Bijective
      (coupledRiccatiLin coupledWitnessGame 1 (riccatiZ coupledWitnessGame (1 : Fin 2).succ)) ∧
    (∀ i, riccatiGain coupledWitnessGame 1 i = 0) ∧
    (∀ i, riccatiZ coupledWitnessGame (1 : Fin 2).castSucc i =
      Matrix.of ![![2, 1], ![1, 2]]) := by
  have hZ2 : ∀ i, riccatiZ coupledWitnessGame (1 : Fin 2).succ i = 0 := fun i ↦ by
    have hs : (1 : Fin 2).succ = Fin.last 2 := rfl
    rw [hs, riccatiZ_last]
  have hLin1 : ∀ v : ∀ j, 𝔼 (Fin 1),
      coupledRiccatiLin coupledWitnessGame 1 (riccatiZ coupledWitnessGame (1 : Fin 2).succ) v =
        fun i ↦ (2 : ℝ) • v i := by
    intro v
    funext i
    rw [coupledRiccatiLin_apply, hZ2 i]
    have hdiag : coupledWitnessGame.regWeight i • (coupledWitnessGame.refCov i 1)⁻¹ +
        coupledWitnessGame.R i i 1 +
        (coupledWitnessGame.B i 1)ᵀ * (0 : Matrix (Fin 2) (Fin 2) ℝ) *
          coupledWitnessGame.B i 1 =
        (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext a b; fin_cases a; fin_cases b; simp [coupledWitnessGame]; norm_num
    have hoff : ∀ j ∈ Finset.univ.erase i,
        (coupledWitnessGame.B i 1)ᵀ * (0 : Matrix (Fin 2) (Fin 2) ℝ) *
          coupledWitnessGame.B j 1 = 0 := fun j _ ↦ by simp
    rw [hdiag, Finset.sum_congr rfl fun j hj ↦ by rw [hoff j hj, map_zero, LinearMap.zero_apply],
      Finset.sum_const_zero, add_zero, map_smul, LinearMap.smul_apply]
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
  have hbij : Function.Bijective
      (coupledRiccatiLin coupledWitnessGame 1 (riccatiZ coupledWitnessGame (1 : Fin 2).succ)) := by
    refine Function.bijective_iff_has_inverse.mpr ⟨fun w i ↦ (2⁻¹ : ℝ) • w i, ?_, ?_⟩
    · intro v; funext i; rw [hLin1]; dsimp only; rw [smul_smul]; norm_num
    · intro w; funext i; rw [hLin1]; dsimp only; rw [smul_smul]; norm_num
  have hK1 : ∀ i, riccatiGain coupledWitnessGame 1 i = 0 := by
    intro i
    have hsol := isStageRiccatiSolution_stageGain_stageOffset
      (riccatiz coupledWitnessGame (1 : Fin 2).succ) hbij
    have hK := (isStageRiccatiSolution_iff_coupledRiccatiLin coupledWitnessGame 1 _ _ _ _).mp hsol
    ext a b
    have hx := hK.1 (EuclideanSpace.single b 1)
    rw [hLin1] at hx
    have hxi := congr_arg (fun f : (∀ j, 𝔼 (Fin 1)) ↦ (f i) a) hx
    have hrhs : (coupledWitnessGame.B i 1)ᵀ *
          riccatiZ coupledWitnessGame (1 : Fin 2).succ i * coupledWitnessGame.A 1 +
          coupledWitnessGame.regWeight i •
            ((coupledWitnessGame.refCov i 1)⁻¹ * coupledWitnessGame.refGain i 1) = 0 := by
      rw [hZ2 i]
      simp [coupledWitnessGame]
    rw [hrhs, map_zero, LinearMap.zero_apply] at hxi
    have hval : ((stageGain coupledWitnessGame 1 (riccatiZ coupledWitnessGame (1 : Fin 2).succ) i)ᴸ
        (EuclideanSpace.single b 1)) a = 0 := by
      have hmul : (2 : ℝ) * ((stageGain coupledWitnessGame 1
          (riccatiZ coupledWitnessGame (1 : Fin 2).succ) i)ᴸ (EuclideanSpace.single b 1)) a = 0 :=
        hxi
      linarith
    rw [toEuclideanLin_single_apply] at hval
    rw [riccatiGain_def]
    exact hval
  have hZ1 : ∀ i, riccatiZ coupledWitnessGame (1 : Fin 2).castSucc i =
      Matrix.of ![![2, 1], ![1, 2]] := by
    intro i
    rw [riccatiZ_castSucc, stepZ_def, hZ2 i]
    have hK1' : riccatiGain coupledWitnessGame 1 = 0 := funext hK1
    rw [hK1']
    simp [coupledWitnessGame]
  exact ⟨hbij, hK1, hZ1⟩

/-- Joint satisfaction of `WellPosed` and `HasUniqueRiccatiSolution` on `coupledWitnessGame`,
hence existence and uniqueness of its global Feedback Nash Equilibrium. -/
theorem coupledWitnessGame_hasUniqueRiccatiSolution_and_fbne :
    coupledWitnessGame.WellPosed ∧ coupledWitnessGame.HasUniqueRiccatiSolution ∧
      ∃! polStar : ∀ _ : Fin 2, Fin 2 → Kernel (𝔼 (Fin 2)) (𝔼 (Fin 1)),
        IsFeedbackNashEquilibrium coupledWitnessGame.toKLGame
          (fun _ ↦ admissibleLQGPolicies 1 (Fin 2) (Fin 1)) polStar := by
  obtain ⟨hbij1, _, hZ1⟩ := coupledWitnessGame_riccati_stage1
  have hLin0 : ∀ v : ∀ j, 𝔼 (Fin 1),
      coupledRiccatiLin coupledWitnessGame 0 (riccatiZ coupledWitnessGame (0 : Fin 2).succ) v =
        fun i ↦ (4 : ℝ) • v i + (1 : ℝ) • v (1 - i) := by
    intro v
    have hs0 : (0 : Fin 2).succ = (1 : Fin 2).castSucc := rfl
    funext i
    rw [coupledRiccatiLin_apply, hs0, hZ1 i]
    ext a
    fin_cases i <;> fin_cases a <;>
      simp [coupledWitnessGame, Fin.sum_univ_two, Matrix.toEuclideanLin, Matrix.ofLp_toLpLin,
        Matrix.mulVec, dotProduct] <;>
      ring
  have hbij0 : Function.Bijective
      (coupledRiccatiLin coupledWitnessGame 0 (riccatiZ coupledWitnessGame (0 : Fin 2).succ)) := by
    refine Function.bijective_iff_has_inverse.mpr
      ⟨fun w i ↦ ((4 / 15 : ℝ) • w i - (1 / 15 : ℝ) • w (1 - i)), ?_, ?_⟩
    · intro v
      funext i
      rw [hLin0]
      ext a
      fin_cases i <;> fin_cases a <;> simp <;> ring
    · intro w
      funext i
      rw [hLin0]
      ext a
      fin_cases i <;> fin_cases a <;> simp <;> ring
  have hsol : coupledWitnessGame.HasUniqueRiccatiSolution := by
    rw [ClosedLoopKLLQGGame.hasUniqueRiccatiSolution_iff]
    intro t
    fin_cases t
    · exact hbij0
    · exact hbij1
  exact ⟨coupledWitnessGame_wellPosed, hsol,
    closedLoop_existsUnique_feedbackNashEquilibrium coupledWitnessGame_wellPosed hsol⟩

end Witness

/-! ### 2. Source Discrepancy Counterexamples (Theorem 1, Eq. `(11)`, and Eq. `(14)`) -/

section ErrataCounterexamples

/-- $N = 2, n_x = 2, m_i = 1, T = 1$ well-posed open-loop `KLLQGGame` satisfying every printed
hypothesis of Theorem 1 (`thm:global_nash`) in `arXiv:2402.14174v1` while violating unique
solvability of the coupled Riccati operator at stage `0` and admitting no Feedback Nash
Equilibrium. -/
noncomputable def omittedUniquenessCounterexample :
    KLLQGGame (Fin 2) 1 (Fin 2) (fun _ ↦ Fin 1) where
  initMean := 0
  initCov := 1
  distCov := 1
  A _ := 1
  B i _ := if i = 0 then Matrix.of ![![1], ![0]] else Matrix.of ![![0], ![1]]
  Q i t := if t = 0 then 0
    else (if i = 0 then Matrix.of ![![1, 2], ![2, 4]] else Matrix.of ![![4, 2], ![2, 1]])
  R _ _ _ := (2⁻¹ : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  regWeight _ := (2⁻¹ : ℝ)
  refMean i t := if i = 0 ∧ t = 0 then EuclideanSpace.single 0 2 else 0
  refCov _ _ := 1

/-- `omittedUniquenessCounterexample` satisfies `KLLQGGame.WellPosed` (all printed assumptions of
Theorem 1 in `arXiv:2402.14174v1`). -/
theorem omittedUniquenessCounterexample_wellPosed :
    omittedUniquenessCounterexample.WellPosed where
  initCov_psd := Matrix.PosSemidef.one
  distCov_psd := Matrix.PosSemidef.one
  Q_psd i t := by
    by_cases ht : t = 0
    · simp [omittedUniquenessCounterexample, ht, Matrix.PosSemidef.zero]
    · by_cases hi : i = 0
      · let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 2], ![0, 0]]
        have hEq : omittedUniquenessCounterexample.Q i t = Mᵀ * M := by
          ext a b; fin_cases a <;> fin_cases b <;>
            simp [omittedUniquenessCounterexample, ht, hi, M, Matrix.mul_apply,
              Fin.sum_univ_two]; norm_num
        rw [hEq]
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
          (Matrix.PosSemidef.one (n := Fin 2) (R := ℝ)).conjTranspose_mul_mul_same M
      · let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![0, 0]]
        have hEq : omittedUniquenessCounterexample.Q i t = Mᵀ * M := by
          ext a b; fin_cases a <;> fin_cases b <;>
            simp [omittedUniquenessCounterexample, ht, hi, M, Matrix.mul_apply,
              Fin.sum_univ_two]; norm_num
        rw [hEq]
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
          (Matrix.PosSemidef.one (n := Fin 2) (R := ℝ)).conjTranspose_mul_mul_same M
  R_offDiag_psd _ _ _ _ := Matrix.PosSemidef.one.smul (by norm_num)
  R_diag_pd _ _ := Matrix.PosDef.one.smul (by norm_num)
  reg_pos _ := by norm_num [omittedUniquenessCounterexample]
  refCov_pd _ _ := Matrix.PosDef.one

private lemma omittedUniquenessCounterexample_stage1 :
    let G := omittedUniquenessCounterexample.toClosedLoop
    Function.Bijective (coupledRiccatiLin G 1 (riccatiZ G (1 : Fin 2).succ)) ∧
    (∀ i, riccatiZ G (1 : Fin 2).castSucc i =
      if i = 0 then Matrix.of ![![1, 2], ![2, 4]] else Matrix.of ![![4, 2], ![2, 1]]) ∧
    (∀ i, riccatiz G (1 : Fin 2).castSucc i = 0) := by
  let G := omittedUniquenessCounterexample.toClosedLoop
  have hZ2 : ∀ i, riccatiZ G (1 : Fin 2).succ i = 0 := fun i ↦ by
    have hs : (1 : Fin 2).succ = Fin.last 2 := rfl
    rw [hs, riccatiZ_last]
  have hz2 : ∀ i, riccatiz G (1 : Fin 2).succ i = 0 := fun i ↦ by
    have hs : (1 : Fin 2).succ = Fin.last 2 := rfl
    rw [hs, riccatiz_last]
  have hLin1 : ∀ v : ∀ j, 𝔼 (Fin 1),
      coupledRiccatiLin G 1 (riccatiZ G (1 : Fin 2).succ) v = v := by
    intro v
    funext i
    rw [coupledRiccatiLin_apply, hZ2 i]
    have hdiag : G.regWeight i • (G.refCov i 1)⁻¹ + G.R i i 1 +
        (G.B i 1)ᵀ * (0 : Matrix (Fin 2) (Fin 2) ℝ) * G.B i 1 =
        (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext a b; fin_cases a; fin_cases b
      simp [G, omittedUniquenessCounterexample]; norm_num
    have hoff : ∀ j ∈ Finset.univ.erase i,
        (G.B i 1)ᵀ * (0 : Matrix (Fin 2) (Fin 2) ℝ) * G.B j 1 = 0 := fun j _ ↦ by simp
    rw [hdiag, Finset.sum_congr rfl fun j hj ↦ by rw [hoff j hj, map_zero, LinearMap.zero_apply],
      Finset.sum_const_zero, add_zero]
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
  have hbij : Function.Bijective (coupledRiccatiLin G 1 (riccatiZ G (1 : Fin 2).succ)) :=
    Function.bijective_iff_has_inverse.mpr ⟨id, fun v ↦ hLin1 v, fun v ↦ hLin1 v⟩
  have hsol1 := isStageRiccatiSolution_stageGain_stageOffset (riccatiz G (1 : Fin 2).succ) hbij
  have hK1 : ∀ i, riccatiGain G 1 i = 0 := by
    intro i
    have hK := (isStageRiccatiSolution_iff_coupledRiccatiLin G 1 _ _ _ _).mp hsol1
    ext a b
    have hx := hK.1 (EuclideanSpace.single b 1)
    rw [hLin1] at hx
    have hxi := congr_arg (fun f : (∀ j, 𝔼 (Fin 1)) ↦ (f i) a) hx
    have hrhs : (G.B i 1)ᵀ * riccatiZ G (1 : Fin 2).succ i * G.A 1 +
        G.regWeight i • ((G.refCov i 1)⁻¹ * G.refGain i 1) = 0 := by
      rw [hZ2 i]
      simp [G]
    rw [hrhs, map_zero, LinearMap.zero_apply] at hxi
    dsimp only at hxi
    rw [toEuclideanLin_single_apply] at hxi
    rw [riccatiGain_def]
    exact hxi
  have hκ1 : ∀ i, riccatiOffset G 1 i = 0 := by
    intro i
    have hκ := (isStageRiccatiSolution_iff_coupledRiccatiLin G 1 _ _ _ _).mp hsol1
    have hi := congr_fun hκ.2 i
    rw [hLin1] at hi
    have hzero : (G.B i 1)ᵀᴸ (riccatiz G (1 : Fin 2).succ i) +
        G.regWeight i • (G.refCov i 1)⁻¹ᴸ (G.refOffset i 1) = 0 := by
      rw [hz2 i]
      simp [G, omittedUniquenessCounterexample]
    rw [riccatiOffset_def]
    exact hi.trans hzero
  have hZ1 : ∀ i, riccatiZ G (1 : Fin 2).castSucc i =
      if i = 0 then Matrix.of ![![1, 2], ![2, 4]] else Matrix.of ![![4, 2], ![2, 1]] := by
    intro i
    rw [riccatiZ_castSucc, stepZ_def, hZ2 i]
    have hK1' : riccatiGain G 1 = 0 := funext hK1
    rw [hK1']
    simp [G, omittedUniquenessCounterexample, closedLoopA_def]
  have hz1 : ∀ i, riccatiz G (1 : Fin 2).castSucc i = 0 := by
    intro i
    rw [riccatiz_castSucc, stepz_def, hz2 i, hZ2 i]
    have hK1' : riccatiGain G 1 = 0 := funext hK1
    have hκ1' : riccatiOffset G 1 = 0 := funext hκ1
    rw [hK1', hκ1']
    simp [G, omittedUniquenessCounterexample, closedLoopDrift_def]
  exact ⟨hbij, hZ1, hz1⟩

/-- The stage-0 coupled Riccati operator of `omittedUniquenessCounterexample` is singular, and
`omittedUniquenessCounterexample` admits **no** Feedback Nash Equilibrium over
`admissibleLQGPolicies` despite satisfying every printed hypothesis of Theorem 1. -/
theorem not_exists_fbne_omittedUniquenessCounterexample :
    ¬ Function.Bijective (coupledRiccatiLin omittedUniquenessCounterexample.toClosedLoop 0
        (riccatiZ omittedUniquenessCounterexample.toClosedLoop (0 : Fin 2).succ)) ∧
      ¬ ∃ polStar : ∀ _ : Fin 2, Fin 2 → Kernel (𝔼 (Fin 2)) (𝔼 (Fin 1)),
        IsFeedbackNashEquilibrium omittedUniquenessCounterexample.toKLGame
          (fun _ ↦ admissibleLQGPolicies 1 (Fin 2) (Fin 1)) polStar := by
  set G := omittedUniquenessCounterexample.toClosedLoop
  have hG_wp : G.WellPosed := omittedUniquenessCounterexample_wellPosed.toClosedLoop
  obtain ⟨hbij1, hZ1, hz1⟩ := omittedUniquenessCounterexample_stage1
  change Function.Bijective (coupledRiccatiLin G 1 (riccatiZ G (1 : Fin 2).succ)) at hbij1
  change ∀ i, riccatiZ G (1 : Fin 2).castSucc i =
    if i = 0 then Matrix.of ![![1, 2], ![2, 4]] else Matrix.of ![![4, 2], ![2, 1]] at hZ1
  change ∀ i, riccatiz G (1 : Fin 2).castSucc i = 0 at hz1
  have hs0 : (0 : Fin 2).succ = (1 : Fin 2).castSucc := rfl
  have hLin0 : ∀ v : ∀ j, 𝔼 (Fin 1),
      coupledRiccatiLin G 0 (riccatiZ G (0 : Fin 2).succ) v =
        fun _ ↦ (2 : ℝ) • v 0 + (2 : ℝ) • v 1 := by
    intro v
    funext i
    rw [coupledRiccatiLin_apply, hs0, hZ1 i]
    ext a
    fin_cases i <;> fin_cases a <;>
      simp [G, omittedUniquenessCounterexample, Fin.sum_univ_two, Matrix.toEuclideanLin,
        Matrix.ofLp_toLpLin, Matrix.mulVec, dotProduct] <;>
      ring
  have hnot_bij : ¬ Function.Bijective (coupledRiccatiLin G 0 (riccatiZ G (0 : Fin 2).succ)) := by
    intro hbij
    let v₁ : ∀ j : Fin 2, 𝔼 (Fin 1) := fun j ↦ if j = 0 then e1 1 else e1 (-1)
    have hv₁_0 : coupledRiccatiLin G 0 (riccatiZ G (0 : Fin 2).succ) v₁ = 0 := by
      rw [hLin0]
      funext i
      ext a
      fin_cases a
      simp [v₁, e1]
    have hv_eq : v₁ = 0 := hbij.injective (hv₁_0.trans (map_zero _).symm)
    have hcontra := congr_arg (fun v : ∀ j : Fin 2, 𝔼 (Fin 1) ↦ v 0 0) hv_eq
    simp [v₁, e1] at hcontra
  refine ⟨hnot_bij, ?_⟩
  rintro ⟨polStar, hfbne⟩
  have hfbne' : IsFeedbackNashEquilibrium G.toKLGame
      (fun _ ↦ admissibleLQGPolicies 1 (Fin 2) (Fin 1)) polStar := by
    simpa only [KLLQGGame.toKLGame_def] using hfbne
  have hnext2 : ∀ j (y : 𝔼 (Fin 2)), policyValue G.toKLGame j polStar (1 : Fin 2).succ y =
      (quadraticValue (riccatiZ G (1 : Fin 2).succ j) (riccatiz G (1 : Fin 2).succ j)
        (riccatiEta G (1 : Fin 2).succ j) y : EReal) := by
    intro j y
    have hs : (1 : Fin 2).succ = Fin.last 2 := rfl
    rw [hs, policyValue_last, riccatiZ_last, riccatiz_last, riccatiEta_last,
      quadraticValue_zero, EReal.coe_zero]
  have hstage1 : ∀ j, polStar j 1 = riccatiPolicy G j 1 :=
    stage_fbne_eq_riccatiPolicy_of_eq_next hG_wp hfbne' 1 hbij1 hnext2
  have hnext : ∀ j (y : 𝔼 (Fin 2)), policyValue G.toKLGame j polStar (0 : Fin 2).succ y =
      (quadraticValue (riccatiZ G (0 : Fin 2).succ j) (riccatiz G (0 : Fin 2).succ j)
        (riccatiEta G (0 : Fin 2).succ j) y : EReal) := by
    intro j y
    rw [hs0, ← policyValue_riccatiPolicy hG_wp j (1 : Fin 2).castSucc y]
    have hcongr : policyValue G.toKLGame j polStar (1 : Fin 2).castSucc =
        policyValue G.toKLGame j (riccatiPolicy G) (1 : Fin 2).castSucc := by
      refine policyValue_congr_of_le G.toKLGame j (1 : Fin 2).castSucc fun k r hr ↦ ?_
      fin_cases r
      · exact absurd hr (by decide)
      · exact hstage1 k
    rw [hcongr]
  obtain ⟨_, hlin0⟩ := stage_fbne_firstOrder_of_eq_next hG_wp hfbne' 0 hnext 0
  have h0 := congr_arg (fun f : (∀ j, 𝔼 (Fin 1)) ↦ (f 0) 0) hlin0
  have h1 := congr_arg (fun f : (∀ j, 𝔼 (Fin 1)) ↦ (f 1) 0) hlin0
  rw [hLin0] at h0 h1
  rw [hs0, hz1 0] at h0
  rw [hs0, hz1 1] at h1
  simp only [map_zero, zero_add, sub_zero, G, KLLQGGame.toClosedLoop_regWeight,
    KLLQGGame.toClosedLoop_refCov, KLLQGGame.toClosedLoop_refGain, KLLQGGame.toClosedLoop_refOffset,
    omittedUniquenessCounterexample, inv_one, neg_zero, ↓reduceIte, and_self, one_ne_zero,
    false_and] at h0 h1
  have hid1 : ∀ u : 𝔼 (Fin 1), (1 : Matrix (Fin 1) (Fin 1) ℝ)ᴸ u = u := fun u ↦ by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
  rw [hid1] at h0
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.neg_apply,
    PiLp.zero_apply, PiLp.single_apply, ↓reduceIte] at h0 h1
  linarith

/-- One-player open-loop KL-LQG game showing that the printed sign $(\kappa_t^i - \tilde{\mu}_t^i)$
in Eq. `(11)` (`\label{eq:update}`, `subtex/formulation.tex:492`) disagrees with the true value
vector `riccatiz`. -/
noncomputable def eqUpdateSignCounterexample :
    KLLQGGame (Fin 1) 1 (Fin 1) (fun _ ↦ Fin 1) where
  initMean := 0
  initCov := 1
  distCov := 1
  A _ := 1
  B _ _ := 1
  Q _ t := if t = 0 then 0 else 1
  R _ _ _ := 1
  regWeight _ := 1
  refMean _ t := if t = 0 then e1 1 else 0
  refCov _ _ := 1

/-- In `eqUpdateSignCounterexample`, the true linear value parameter `(riccatiz ... 0 0) 0 = 1 / 3`
strictly differs from `-1 / 3` produced by the printed $(\kappa_0 - \tilde{\mu}_0)$ sign in
Eq. `(11)`. -/
theorem eqUpdateSignCounterexample_z_ne :
    let G := eqUpdateSignCounterexample.toClosedLoop
    eqUpdateSignCounterexample.WellPosed ∧ G.HasUniqueRiccatiSolution ∧
      riccatiGain G 0 0 0 0 = (1 / 3 : ℝ) ∧ riccatiOffset G 0 0 0 = (-1 / 3 : ℝ) ∧
      (riccatiz G 0 0) 0 = (1 / 3 : ℝ) ∧
      let paperZ0 := ((riccatiGain G 0 0)ᵀ * eqUpdateSignCounterexample.R 0 0 0)ᴸ
          (riccatiOffset G 0 0) +
        (closedLoopA G 0 (riccatiGain G 0))ᵀᴸ
          (riccatiz G (0 : Fin 2).succ 0 +
            (riccatiZ G (0 : Fin 2).succ 0)ᴸ
              (closedLoopDrift G 0 (riccatiOffset G 0))) +
        eqUpdateSignCounterexample.regWeight 0 •
          (((riccatiGain G 0 0)ᵀ * (eqUpdateSignCounterexample.refCov 0 0)⁻¹)ᴸ
            (riccatiOffset G 0 0 - eqUpdateSignCounterexample.refMean 0 0))
      (paperZ0 0 = (-1 / 3 : ℝ) ∧ (riccatiz G 0 0) 0 ≠ paperZ0 0) := by
  let G₀ := eqUpdateSignCounterexample
  let G := G₀.toClosedLoop
  have hwp : G₀.WellPosed := {
    initCov_psd := Matrix.PosSemidef.one
    distCov_psd := Matrix.PosSemidef.one
    Q_psd := fun _ t ↦ by
      by_cases ht : t = 0
      · simp [G₀, eqUpdateSignCounterexample, ht, Matrix.PosSemidef.zero]
      · simp [G₀, eqUpdateSignCounterexample, ht, Matrix.PosSemidef.one]
    R_offDiag_psd := fun i j h _ ↦ absurd (Subsingleton.elim j i) h
    R_diag_pd := fun _ _ ↦ Matrix.PosDef.one
    reg_pos := fun _ ↦ zero_lt_one
    refCov_pd := fun _ _ ↦ Matrix.PosDef.one }
  have hZ2 : riccatiZ G (1 : Fin 2).succ 0 = 0 := by
    have hs : (1 : Fin 2).succ = Fin.last 2 := rfl
    rw [hs, riccatiZ_last]
  have hz2 : riccatiz G (1 : Fin 2).succ 0 = 0 := by
    have hs : (1 : Fin 2).succ = Fin.last 2 := rfl
    rw [hs, riccatiz_last]
  have hid1 : ∀ u : 𝔼 (Fin 1), (1 : Matrix (Fin 1) (Fin 1) ℝ)ᴸ u = u := fun u ↦ by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
  have hempty : (Finset.univ : Finset (Fin 1)).erase 0 = ∅ := by decide
  have hLin1 : ∀ v : ∀ _ : Fin 1, 𝔼 (Fin 1),
      coupledRiccatiLin G 1 (riccatiZ G (1 : Fin 2).succ) v = fun i ↦ (2 : ℝ) • v i := by
    intro v; funext i
    have hi0 : i = 0 := Fin.eq_zero i
    subst hi0
    rw [coupledRiccatiLin_apply, hZ2]
    have hdiag : G.regWeight 0 • (G.refCov 0 1)⁻¹ + G.R 0 0 1 +
        (G.B 0 1)ᵀ * (0 : Matrix (Fin 1) (Fin 1) ℝ) * G.B 0 1 =
        (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext a b; fin_cases a; fin_cases b; simp [G, G₀, eqUpdateSignCounterexample]; norm_num
    rw [hdiag, hempty, Finset.sum_empty, add_zero, map_smul, LinearMap.smul_apply, hid1]
  have hbij1 : Function.Bijective (coupledRiccatiLin G 1 (riccatiZ G (1 : Fin 2).succ)) :=
    Function.bijective_iff_has_inverse.mpr ⟨fun w i ↦ (2⁻¹ : ℝ) • w i,
      fun v ↦ by funext i; rw [hLin1]; dsimp only; rw [smul_smul]; norm_num,
      fun w ↦ by funext i; rw [hLin1]; dsimp only; rw [smul_smul]; norm_num⟩
  have hsol1 := isStageRiccatiSolution_stageGain_stageOffset (riccatiz G (1 : Fin 2).succ) hbij1
  have hK1 : riccatiGain G 1 0 = 0 := by
    have hK := (isStageRiccatiSolution_iff_coupledRiccatiLin G 1 _ _ _ _).mp hsol1
    ext a b
    have hx := hK.1 (EuclideanSpace.single b 1)
    rw [hLin1] at hx
    have hxi := congr_arg (fun f : (∀ _ : Fin 1, 𝔼 (Fin 1)) ↦ (f 0) a) hx
    have hrhs : (G.B 0 1)ᵀ * riccatiZ G (1 : Fin 2).succ 0 * G.A 1 +
        G.regWeight 0 • ((G.refCov 0 1)⁻¹ * G.refGain 0 1) = 0 := by
      rw [hZ2]; simp [G, G₀, eqUpdateSignCounterexample]
    rw [hrhs, map_zero, LinearMap.zero_apply] at hxi
    dsimp only at hxi
    rw [PiLp.zero_apply, PiLp.smul_apply, smul_eq_mul, toEuclideanLin_single_apply] at hxi
    rw [riccatiGain_def]
    change stageGain G 1 (riccatiZ G (1 : Fin 2).succ) 0 a b = (0 : Matrix (Fin 1) (Fin 1) ℝ) a b
    rw [Matrix.zero_apply]; linarith
  have hκ1 : riccatiOffset G 1 0 = 0 := by
    have hκ := (isStageRiccatiSolution_iff_coupledRiccatiLin G 1 _ _ _ _).mp hsol1
    have hx := congr_arg (fun f : (∀ _ : Fin 1, 𝔼 (Fin 1)) ↦ f 0) hκ.2
    rw [hLin1] at hx
    ext a; fin_cases a
    have ha := congr_arg (fun u : 𝔼 (Fin 1) ↦ u 0) hx
    have hrhs : (G.B 0 1)ᵀᴸ (riccatiz G (1 : Fin 2).succ 0) +
        G.regWeight 0 • (G.refCov 0 1)⁻¹ᴸ (G.refOffset 0 1) = 0 := by
      rw [hz2]; simp [G, G₀, eqUpdateSignCounterexample]
    rw [hrhs, PiLp.zero_apply] at ha
    dsimp only at ha
    rw [PiLp.smul_apply, smul_eq_mul] at ha
    rw [riccatiOffset_def]
    change (stageOffset G 1 (riccatiZ G (1 : Fin 2).succ) (riccatiz G (1 : Fin 2).succ) 0) 0 =
      (0 : 𝔼 (Fin 1)) 0
    rw [PiLp.zero_apply]; linarith
  have hs0 : (0 : Fin 2).succ = (1 : Fin 2).castSucc := rfl
  have hZ1 : riccatiZ G (0 : Fin 2).succ 0 = 1 := by
    rw [hs0, riccatiZ_castSucc, stepZ_def, hZ2]
    have hK1' : riccatiGain G 1 = 0 := funext fun j ↦ by rw [Fin.eq_zero j]; exact hK1
    rw [hK1']
    simp [G, G₀, eqUpdateSignCounterexample, closedLoopA_def]
  have hz1 : riccatiz G (0 : Fin 2).succ 0 = 0 := by
    rw [hs0, riccatiz_castSucc, stepz_def, hz2, hZ2]
    have hK1' : riccatiGain G 1 = 0 := funext fun j ↦ by rw [Fin.eq_zero j]; exact hK1
    have hκ1' : riccatiOffset G 1 = 0 := funext fun j ↦ by rw [Fin.eq_zero j]; exact hκ1
    rw [hK1', hκ1']
    simp [G, G₀, eqUpdateSignCounterexample, closedLoopDrift_def]
  have hLin0 : ∀ v : ∀ _ : Fin 1, 𝔼 (Fin 1),
      coupledRiccatiLin G 0 (riccatiZ G (0 : Fin 2).succ) v = fun i ↦ (3 : ℝ) • v i := by
    intro v; funext i
    have hi0 : i = 0 := Fin.eq_zero i
    subst hi0
    rw [coupledRiccatiLin_apply, hZ1]
    have hdiag : G.regWeight 0 • (G.refCov 0 0)⁻¹ + G.R 0 0 0 +
        (G.B 0 0)ᵀ * (1 : Matrix (Fin 1) (Fin 1) ℝ) * G.B 0 0 =
        (3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext a b; fin_cases a; fin_cases b; simp [G, G₀, eqUpdateSignCounterexample]; norm_num
    rw [hdiag, hempty, Finset.sum_empty, add_zero, map_smul, LinearMap.smul_apply, hid1]
  have hbij0 : Function.Bijective (coupledRiccatiLin G 0 (riccatiZ G (0 : Fin 2).succ)) :=
    Function.bijective_iff_has_inverse.mpr ⟨fun w i ↦ (3⁻¹ : ℝ) • w i,
      fun v ↦ by funext i; rw [hLin0]; dsimp only; rw [smul_smul]; norm_num,
      fun w ↦ by funext i; rw [hLin0]; dsimp only; rw [smul_smul]; norm_num⟩
  have hsol : G.HasUniqueRiccatiSolution := by
    rw [ClosedLoopKLLQGGame.hasUniqueRiccatiSolution_iff]
    intro t; fin_cases t <;> assumption
  have hsol0 := hsol.isStageRiccatiSolution 0
  have hK0_val : riccatiGain G 0 0 0 0 = (1 / 3 : ℝ) := by
    have hK := (isStageRiccatiSolution_iff_coupledRiccatiLin G 0 _ _ _ _).mp hsol0
    have hx := hK.1 (EuclideanSpace.single 0 1)
    rw [hLin0] at hx
    have hxi := congr_arg (fun f : (∀ _ : Fin 1, 𝔼 (Fin 1)) ↦ (f 0) 0) hx
    have hrhs : (((G.B 0 0)ᵀ * riccatiZ G (0 : Fin 2).succ 0 * G.A 0 +
        G.regWeight 0 • ((G.refCov 0 0)⁻¹ * G.refGain 0 0))ᴸ (EuclideanSpace.single 0 1)) 0 =
        1 := by
      rw [hZ1]
      simp [G, G₀, eqUpdateSignCounterexample]
    rw [hrhs] at hxi
    dsimp only at hxi
    rw [PiLp.smul_apply, smul_eq_mul, toEuclideanLin_single_apply] at hxi
    linarith
  have hκ0_val : riccatiOffset G 0 0 0 = (-1 / 3 : ℝ) := by
    have hκ := (isStageRiccatiSolution_iff_coupledRiccatiLin G 0 _ _ _ _).mp hsol0
    have hx := congr_arg (fun f : (∀ _ : Fin 1, 𝔼 (Fin 1)) ↦ f 0) hκ.2
    rw [hLin0] at hx
    have ha := congr_arg (fun u : 𝔼 (Fin 1) ↦ u 0) hx
    have hrhs : ((G.B 0 0)ᵀᴸ (riccatiz G (0 : Fin 2).succ 0) +
        G.regWeight 0 • (G.refCov 0 0)⁻¹ᴸ (G.refOffset 0 0)) 0 = -1 := by
      rw [hz1]
      simp [G, G₀, eqUpdateSignCounterexample, e1]
    rw [hrhs] at ha
    dsimp only at ha
    rw [PiLp.smul_apply, smul_eq_mul] at ha
    linarith
  have hK0_mat : riccatiGain G 0 0 = (1 / 3 : ℝ) • 1 := by
    ext a b; fin_cases a; fin_cases b; simp [hK0_val]
  have hκ0_vec : riccatiOffset G 0 0 = e1 (-1 / 3) := by
    ext a; fin_cases a; simp [e1, hκ0_val]
  have hz0_val : (riccatiz G 0 0) 0 = (1 / 3 : ℝ) := by
    have h0eq : (0 : Fin 3) = (0 : Fin 2).castSucc := rfl
    rw [h0eq, riccatiz_castSucc, stepz_toClosedLoop, hZ1, hz1, closedLoopA_def, closedLoopDrift_def,
      Fin.sum_univ_one, Fin.sum_univ_one]
    have hK0' : riccatiGain G 0 = fun _ ↦ (1 / 3 : ℝ) • 1 := funext fun j ↦ by
      rw [Fin.eq_zero j]; exact hK0_mat
    have hκ0' : riccatiOffset G 0 = fun _ ↦ e1 (-1 / 3) := funext fun j ↦ by
      rw [Fin.eq_zero j]; exact hκ0_vec
    rw [hK0', hκ0']
    simp [G₀, eqUpdateSignCounterexample, e1]
    norm_num
  have hpaper_val :
      (((riccatiGain G 0 0)ᵀ * G₀.R 0 0 0)ᴸ (riccatiOffset G 0 0) +
        (closedLoopA G 0 (riccatiGain G 0))ᵀᴸ
          (riccatiz G (0 : Fin 2).succ 0 +
            (riccatiZ G (0 : Fin 2).succ 0)ᴸ
              (closedLoopDrift G 0 (riccatiOffset G 0))) +
        G₀.regWeight 0 •
          (((riccatiGain G 0 0)ᵀ * (G₀.refCov 0 0)⁻¹)ᴸ
            (riccatiOffset G 0 0 - G₀.refMean 0 0))) 0 = (-1 / 3 : ℝ) := by
    rw [hZ1, hz1, closedLoopA_def, closedLoopDrift_def, Fin.sum_univ_one, Fin.sum_univ_one]
    have hK0' : riccatiGain G 0 = fun _ ↦ (1 / 3 : ℝ) • 1 := funext fun j ↦ by
      rw [Fin.eq_zero j]; exact hK0_mat
    have hκ0' : riccatiOffset G 0 = fun _ ↦ e1 (-1 / 3) := funext fun j ↦ by
      rw [Fin.eq_zero j]; exact hκ0_vec
    rw [hK0', hκ0']
    simp [G, G₀, eqUpdateSignCounterexample, e1]
    norm_num
  refine ⟨hwp, hsol, hK0_val, hκ0_val, hz0_val, hpaper_val, by rw [hz0_val, hpaper_val]; norm_num⟩

/-- One-player closed-loop KL-LQG game showing that the printed signs $(K_t^i + \tilde{K}_t^i)$
and $(\kappa_t^i + \tilde{\kappa}_t^i)$ in Eq. `(14)` (`\label{eq:cl_update}`,
`subtex/formulation.tex:580-583`) disagree with the true value matrices `riccatiZ` and `riccatiz`.
-/
noncomputable def eqClUpdateSignCounterexample :
    ClosedLoopKLLQGGame (Fin 1) 1 (Fin 1) (fun _ ↦ Fin 1) where
  initMean := 0
  initCov := 1
  distCov := 1
  A _ := 1
  B _ _ := 1
  Q _ _ := 1
  R _ _ _ := 1
  regWeight _ := 1
  refGain _ t := if t = 0 then 1 else 0
  refOffset _ t := if t = 0 then e1 1 else 0
  refCov _ _ := 1

/-- In `eqClUpdateSignCounterexample`, the true value entries `(riccatiZ ... 0 0) 0 0 = 5 / 3` and
`(riccatiz ... 0 0) 0 = 1 / 3` strictly differ from `13 / 3` and `7 / 3` produced by the printed
$(K_0 + \tilde{K}_0)$ and $(\kappa_0 + \tilde{\kappa}_0)$ signs in Eq. `(14)`. -/
theorem eqClUpdateSignCounterexample_Z_z_ne :
    let G := eqClUpdateSignCounterexample
    G.WellPosed ∧ G.HasUniqueRiccatiSolution ∧
      (riccatiZ G 0 0) 0 0 = (5 / 3 : ℝ) ∧ (riccatiz G 0 0) 0 = (1 / 3 : ℝ) ∧
      let paperZ0 := G.Q 0 0 +
        (riccatiGain G 0 0)ᵀ * G.R 0 0 0 * riccatiGain G 0 0 +
        (closedLoopA G 0 (riccatiGain G 0))ᵀ * riccatiZ G (0 : Fin 2).succ 0 *
          closedLoopA G 0 (riccatiGain G 0) +
        G.regWeight 0 • ((riccatiGain G 0 0 + G.refGain 0 0)ᵀ * (G.refCov 0 0)⁻¹ *
          (riccatiGain G 0 0 + G.refGain 0 0))
      let paperz0 := ((riccatiGain G 0 0)ᵀ * G.R 0 0 0)ᴸ (riccatiOffset G 0 0) +
        (closedLoopA G 0 (riccatiGain G 0))ᵀᴸ
          (riccatiz G (0 : Fin 2).succ 0 +
            (riccatiZ G (0 : Fin 2).succ 0)ᴸ (closedLoopDrift G 0 (riccatiOffset G 0))) +
        G.regWeight 0 • (((riccatiGain G 0 0 + G.refGain 0 0)ᵀ * (G.refCov 0 0)⁻¹)ᴸ
          (riccatiOffset G 0 0 + G.refOffset 0 0))
      paperZ0 0 0 = (13 / 3 : ℝ) ∧ paperz0 0 = (7 / 3 : ℝ) ∧
        (riccatiZ G 0 0) 0 0 ≠ paperZ0 0 0 ∧ (riccatiz G 0 0) 0 ≠ paperz0 0 := by
  let G := eqClUpdateSignCounterexample
  have hwp : G.WellPosed := {
    initCov_psd := Matrix.PosSemidef.one
    distCov_psd := Matrix.PosSemidef.one
    Q_psd := fun _ _ ↦ Matrix.PosSemidef.one
    R_offDiag_psd := fun i j h _ ↦ absurd (Subsingleton.elim j i) h
    R_diag_pd := fun _ _ ↦ Matrix.PosDef.one
    reg_pos := fun _ ↦ zero_lt_one
    refCov_pd := fun _ _ ↦ Matrix.PosDef.one }
  have hZ2 : riccatiZ G (1 : Fin 2).succ 0 = 0 := by
    have hs : (1 : Fin 2).succ = Fin.last 2 := rfl
    rw [hs, riccatiZ_last]
  have hz2 : riccatiz G (1 : Fin 2).succ 0 = 0 := by
    have hs : (1 : Fin 2).succ = Fin.last 2 := rfl
    rw [hs, riccatiz_last]
  have hid1 : ∀ u : 𝔼 (Fin 1), (1 : Matrix (Fin 1) (Fin 1) ℝ)ᴸ u = u := fun u ↦ by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
  have hempty : (Finset.univ : Finset (Fin 1)).erase 0 = ∅ := by decide
  have hLin1 : ∀ v : ∀ _ : Fin 1, 𝔼 (Fin 1),
      coupledRiccatiLin G 1 (riccatiZ G (1 : Fin 2).succ) v = fun i ↦ (2 : ℝ) • v i := by
    intro v; funext i
    have hi0 : i = 0 := Fin.eq_zero i
    subst hi0
    rw [coupledRiccatiLin_apply, hZ2]
    have hdiag : G.regWeight 0 • (G.refCov 0 1)⁻¹ + G.R 0 0 1 +
        (G.B 0 1)ᵀ * (0 : Matrix (Fin 1) (Fin 1) ℝ) * G.B 0 1 =
        (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext a b; fin_cases a; fin_cases b; simp [G, eqClUpdateSignCounterexample]; norm_num
    rw [hdiag, hempty, Finset.sum_empty, add_zero, map_smul, LinearMap.smul_apply, hid1]
  have hbij1 : Function.Bijective (coupledRiccatiLin G 1 (riccatiZ G (1 : Fin 2).succ)) :=
    Function.bijective_iff_has_inverse.mpr ⟨fun w i ↦ (2⁻¹ : ℝ) • w i,
      fun v ↦ by funext i; rw [hLin1]; dsimp only; rw [smul_smul]; norm_num,
      fun w ↦ by funext i; rw [hLin1]; dsimp only; rw [smul_smul]; norm_num⟩
  have hsol1 := isStageRiccatiSolution_stageGain_stageOffset (riccatiz G (1 : Fin 2).succ) hbij1
  have hK1 : riccatiGain G 1 0 = 0 := by
    have hK := (isStageRiccatiSolution_iff_coupledRiccatiLin G 1 _ _ _ _).mp hsol1
    ext a b
    have hx := hK.1 (EuclideanSpace.single b 1)
    rw [hLin1] at hx
    have hxi := congr_arg (fun f : (∀ _ : Fin 1, 𝔼 (Fin 1)) ↦ (f 0) a) hx
    have hrhs : (G.B 0 1)ᵀ * riccatiZ G (1 : Fin 2).succ 0 * G.A 1 +
        G.regWeight 0 • ((G.refCov 0 1)⁻¹ * G.refGain 0 1) = 0 := by
      rw [hZ2]; simp [G, eqClUpdateSignCounterexample]
    rw [hrhs, map_zero, LinearMap.zero_apply] at hxi
    dsimp only at hxi
    rw [PiLp.zero_apply, PiLp.smul_apply, smul_eq_mul, toEuclideanLin_single_apply] at hxi
    rw [riccatiGain_def]
    change stageGain G 1 (riccatiZ G (1 : Fin 2).succ) 0 a b = (0 : Matrix (Fin 1) (Fin 1) ℝ) a b
    rw [Matrix.zero_apply]; linarith
  have hκ1 : riccatiOffset G 1 0 = 0 := by
    have hκ := (isStageRiccatiSolution_iff_coupledRiccatiLin G 1 _ _ _ _).mp hsol1
    have hx := congr_arg (fun f : (∀ _ : Fin 1, 𝔼 (Fin 1)) ↦ f 0) hκ.2
    rw [hLin1] at hx
    ext a; fin_cases a
    have ha := congr_arg (fun u : 𝔼 (Fin 1) ↦ u 0) hx
    have hrhs : (G.B 0 1)ᵀᴸ (riccatiz G (1 : Fin 2).succ 0) +
        G.regWeight 0 • (G.refCov 0 1)⁻¹ᴸ (G.refOffset 0 1) = 0 := by
      rw [hz2]; simp [G, eqClUpdateSignCounterexample]
    rw [hrhs, PiLp.zero_apply] at ha
    dsimp only at ha
    rw [PiLp.smul_apply, smul_eq_mul] at ha
    rw [riccatiOffset_def]
    change (stageOffset G 1 (riccatiZ G (1 : Fin 2).succ) (riccatiz G (1 : Fin 2).succ) 0) 0 =
      (0 : 𝔼 (Fin 1)) 0
    rw [PiLp.zero_apply]; linarith
  have hs0 : (0 : Fin 2).succ = (1 : Fin 2).castSucc := rfl
  have hZ1 : riccatiZ G (0 : Fin 2).succ 0 = 1 := by
    rw [hs0, riccatiZ_castSucc, stepZ_def, hZ2]
    have hK1' : riccatiGain G 1 = 0 := funext fun j ↦ by rw [Fin.eq_zero j]; exact hK1
    rw [hK1']
    simp [G, eqClUpdateSignCounterexample, closedLoopA_def]
  have hz1 : riccatiz G (0 : Fin 2).succ 0 = 0 := by
    rw [hs0, riccatiz_castSucc, stepz_def, hz2, hZ2]
    have hK1' : riccatiGain G 1 = 0 := funext fun j ↦ by rw [Fin.eq_zero j]; exact hK1
    have hκ1' : riccatiOffset G 1 = 0 := funext fun j ↦ by rw [Fin.eq_zero j]; exact hκ1
    rw [hK1', hκ1']
    simp [G, eqClUpdateSignCounterexample, closedLoopDrift_def]
  have hLin0 : ∀ v : ∀ _ : Fin 1, 𝔼 (Fin 1),
      coupledRiccatiLin G 0 (riccatiZ G (0 : Fin 2).succ) v = fun i ↦ (3 : ℝ) • v i := by
    intro v; funext i
    have hi0 : i = 0 := Fin.eq_zero i
    subst hi0
    rw [coupledRiccatiLin_apply, hZ1]
    have hdiag : G.regWeight 0 • (G.refCov 0 0)⁻¹ + G.R 0 0 0 +
        (G.B 0 0)ᵀ * (1 : Matrix (Fin 1) (Fin 1) ℝ) * G.B 0 0 =
        (3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext a b; fin_cases a; fin_cases b; simp [G, eqClUpdateSignCounterexample]; norm_num
    rw [hdiag, hempty, Finset.sum_empty, add_zero, map_smul, LinearMap.smul_apply, hid1]
  have hbij0 : Function.Bijective (coupledRiccatiLin G 0 (riccatiZ G (0 : Fin 2).succ)) :=
    Function.bijective_iff_has_inverse.mpr ⟨fun w i ↦ (3⁻¹ : ℝ) • w i,
      fun v ↦ by funext i; rw [hLin0]; dsimp only; rw [smul_smul]; norm_num,
      fun w ↦ by funext i; rw [hLin0]; dsimp only; rw [smul_smul]; norm_num⟩
  have hsol : G.HasUniqueRiccatiSolution := by
    rw [ClosedLoopKLLQGGame.hasUniqueRiccatiSolution_iff]
    intro t; fin_cases t <;> assumption
  have hsol0 := hsol.isStageRiccatiSolution 0
  have hK0_val : riccatiGain G 0 0 0 0 = (2 / 3 : ℝ) := by
    have hK := (isStageRiccatiSolution_iff_coupledRiccatiLin G 0 _ _ _ _).mp hsol0
    have hx := hK.1 (EuclideanSpace.single 0 1)
    rw [hLin0] at hx
    have hxi := congr_arg (fun f : (∀ _ : Fin 1, 𝔼 (Fin 1)) ↦ (f 0) 0) hx
    have hrhs : (((G.B 0 0)ᵀ * riccatiZ G (0 : Fin 2).succ 0 * G.A 0 +
        G.regWeight 0 • ((G.refCov 0 0)⁻¹ * G.refGain 0 0))ᴸ (EuclideanSpace.single 0 1)) 0 =
        2 := by
      rw [hZ1]
      simp [G, eqClUpdateSignCounterexample]
      norm_num
    rw [hrhs] at hxi
    dsimp only at hxi
    rw [PiLp.smul_apply, smul_eq_mul, toEuclideanLin_single_apply] at hxi
    linarith
  have hκ0_val : riccatiOffset G 0 0 0 = (1 / 3 : ℝ) := by
    have hκ := (isStageRiccatiSolution_iff_coupledRiccatiLin G 0 _ _ _ _).mp hsol0
    have hx := congr_arg (fun f : (∀ _ : Fin 1, 𝔼 (Fin 1)) ↦ f 0) hκ.2
    rw [hLin0] at hx
    have ha := congr_arg (fun u : 𝔼 (Fin 1) ↦ u 0) hx
    have hrhs : ((G.B 0 0)ᵀᴸ (riccatiz G (0 : Fin 2).succ 0) +
        G.regWeight 0 • (G.refCov 0 0)⁻¹ᴸ (G.refOffset 0 0)) 0 = 1 := by
      rw [hz1]
      simp [G, eqClUpdateSignCounterexample, e1]
    rw [hrhs] at ha
    dsimp only at ha
    rw [PiLp.smul_apply, smul_eq_mul] at ha
    linarith
  have hK0_mat : riccatiGain G 0 0 = (2 / 3 : ℝ) • 1 := by
    ext a b; fin_cases a; fin_cases b; simp [hK0_val]
  have hκ0_vec : riccatiOffset G 0 0 = e1 (1 / 3) := by
    ext a; fin_cases a; simp [e1, hκ0_val]
  have hZ0_val : (riccatiZ G 0 0) 0 0 = (5 / 3 : ℝ) := by
    have h0eq : (0 : Fin 3) = (0 : Fin 2).castSucc := rfl
    rw [h0eq, riccatiZ_castSucc, stepZ_def, hZ1, closedLoopA_def, Fin.sum_univ_one]
    have hK0' : riccatiGain G 0 = fun _ ↦ (2 / 3 : ℝ) • 1 := funext fun j ↦ by
      rw [Fin.eq_zero j]; exact hK0_mat
    rw [hK0']
    simp [G, eqClUpdateSignCounterexample, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.mul_apply, Matrix.one_apply]
    norm_num
  have hz0_val : (riccatiz G 0 0) 0 = (1 / 3 : ℝ) := by
    have h0eq : (0 : Fin 3) = (0 : Fin 2).castSucc := rfl
    rw [h0eq, riccatiz_castSucc, stepz_def, hZ1, hz1, closedLoopA_def, closedLoopDrift_def,
      Fin.sum_univ_one, Fin.sum_univ_one]
    have hK0' : riccatiGain G 0 = fun _ ↦ (2 / 3 : ℝ) • 1 := funext fun j ↦ by
      rw [Fin.eq_zero j]; exact hK0_mat
    have hκ0' : riccatiOffset G 0 = fun _ ↦ e1 (1 / 3) := funext fun j ↦ by
      rw [Fin.eq_zero j]; exact hκ0_vec
    rw [hK0', hκ0']
    simp [G, eqClUpdateSignCounterexample, e1]
    norm_num
  have hpaperZ_val :
      (G.Q 0 0 + (riccatiGain G 0 0)ᵀ * G.R 0 0 0 * riccatiGain G 0 0 +
        (closedLoopA G 0 (riccatiGain G 0))ᵀ * riccatiZ G (0 : Fin 2).succ 0 *
          closedLoopA G 0 (riccatiGain G 0) +
        G.regWeight 0 • ((riccatiGain G 0 0 + G.refGain 0 0)ᵀ * (G.refCov 0 0)⁻¹ *
          (riccatiGain G 0 0 + G.refGain 0 0))) 0 0 = (13 / 3 : ℝ) := by
    rw [hZ1, closedLoopA_def, Fin.sum_univ_one]
    have hK0' : riccatiGain G 0 = fun _ ↦ (2 / 3 : ℝ) • 1 := funext fun j ↦ by
      rw [Fin.eq_zero j]; exact hK0_mat
    rw [hK0']
    simp [G, eqClUpdateSignCounterexample, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.mul_apply, Matrix.one_apply]
    norm_num
  have hpaperz_val :
      (((riccatiGain G 0 0)ᵀ * G.R 0 0 0)ᴸ (riccatiOffset G 0 0) +
        (closedLoopA G 0 (riccatiGain G 0))ᵀᴸ
          (riccatiz G (0 : Fin 2).succ 0 +
            (riccatiZ G (0 : Fin 2).succ 0)ᴸ (closedLoopDrift G 0 (riccatiOffset G 0))) +
        G.regWeight 0 • (((riccatiGain G 0 0 + G.refGain 0 0)ᵀ * (G.refCov 0 0)⁻¹)ᴸ
          (riccatiOffset G 0 0 + G.refOffset 0 0))) 0 = (7 / 3 : ℝ) := by
    rw [hZ1, hz1, closedLoopA_def, closedLoopDrift_def, Fin.sum_univ_one, Fin.sum_univ_one]
    have hK0' : riccatiGain G 0 = fun _ ↦ (2 / 3 : ℝ) • 1 := funext fun j ↦ by
      rw [Fin.eq_zero j]; exact hK0_mat
    have hκ0' : riccatiOffset G 0 = fun _ ↦ e1 (1 / 3) := funext fun j ↦ by
      rw [Fin.eq_zero j]; exact hκ0_vec
    rw [hK0', hκ0']
    simp [G, eqClUpdateSignCounterexample, e1]
    norm_num
  refine ⟨hwp, hsol, hZ0_val, hz0_val, hpaperZ_val, hpaperz_val,
    by rw [hZ0_val, hpaperZ_val]; norm_num, by rw [hz0_val, hpaperz_val]; norm_num⟩

end ErrataCounterexamples

end Papers.arxiv_2402_14174
