module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis Sanz, Rafael Bravo de la Parra, Marcos
   Marvá, Eva Sánchez, "Non-linear population discrete models with two time scales: re-scaling
   of part of the slow process", arXiv:2402.04803, https://arxiv.org/abs/2402.04803, DOI:
   https://doi.org/10.1186/s13662-019-2303-1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_04803.DispersalComparison
public import Papers.arxiv_2402_04803.MetapopulationReduction
public import Papers.arxiv_2402_04803.PerronMatrixSmoothness
public import Papers.arxiv_2402_04803.ThreeStageDefs
public import Papers.arxiv_2402_04803.ThreeStageSyncBifurcation

import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Three-Stage, Two-Patch Metapopulation Reduction and End-to-End Transfer

Formalization of the Section 4 metapopulation-to-reduced reduction (`\eqref{mod41}`–
`\eqref{mod42a}`, lines 854–1089 and 1260–1290) from Sanz, Bravo de la Parra, Marvá, and
Sánchez, *Non-linear population discrete models with two time scales: re-scaling of part of the
slow process* (`arXiv:2402.04803v1`, DOI `10.1186/s13662-019-2303-1`).

All results are proved unconditionally under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2402_04803.posOrthant`, `Papers.arxiv_2402_04803.threeStageD`,
  `Papers.arxiv_2402_04803.threeStageS`, `Papers.arxiv_2402_04803.twoPatchDispersal`:
  Section 4 three-stage, two-patch vital rates and canonical `2 × 2` dispersal matrix.
- `Papers.arxiv_2402_04803.threeStageMetapopulationModel`,
  `Papers.arxiv_2402_04803.threeStageMetapopulationModelCanonical`: unconditional construction of
  the `MetapopulationModel 3 2` structure on `posOrthant 6` and `posOrthant 3`.
- `Papers.arxiv_2402_04803.threeStage_mod1ReducedMap_eq_slowReducedMap`,
  `Papers.arxiv_2402_04803.threeStage_mod2ReducedMap_eq_fastReducedMap`: exact recovery of
  `\eqref{mod41a}` (`slowReducedMap`) and `\eqref{mod42a}` (`fastReducedMap`) from
  `mod1ReducedMap` and `mod2ReducedMap`.
- `Papers.arxiv_2402_04803.threeStage_mod1_theorem1_1a_nhds`,
  `Papers.arxiv_2402_04803.threeStage_mod2_theorem1_1a_nhds`,
  `Papers.arxiv_2402_04803.threeStage_mod1_theorem1_2_exists_escape_and_not_stable`,
  `Papers.arxiv_2402_04803.threeStage_mod2_theorem1_2_exists_escape_and_not_stable`,
  `Papers.arxiv_2402_04803.fig10_metapopulation_witness`: end-to-end Theorem 1 transfer between
  the 3D reduced systems and the 6D models `\eqref{mod41}`/`\eqref{mod42}`, plus Figure 10 witness.

## Source correspondence

Corresponds to `ADE2019.tex`, Section 4 (`\label{sec4}`, lines
854–1089, 1260–1290, 1317–1328).
-/

public section

noncomputable section

namespace Papers.arxiv_2402_04803

open Filter Matrix
open scoped Topology

section ThreeStageSpecialization

/-- Strictly positive orthant `{x ∈ ℝ^n | ∀ i, 0 < x i}` as an open nonempty subset of
`EuclideanSpace ℝ (Fin n)`. -/
@[expose] def posOrthant (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i, 0 < x i}

theorem isOpen_posOrthant (n : ℕ) : IsOpen (posOrthant n) := by
  have heq : posOrthant n = ⋂ i : Fin n, {x : EuclideanSpace ℝ (Fin n) | 0 < x i} := by
    ext x; simp [posOrthant]
  rw [heq]
  refine isOpen_iInter_of_finite fun i ↦ ?_
  have hcoord : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).comp
      (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap).continuous
  exact isOpen_lt continuous_const hcoord

theorem nonempty_posOrthant (n : ℕ) : (posOrthant n).Nonempty :=
  ⟨WithLp.toLp 2 (fun _ : Fin n ↦ 1), fun _ ↦ zero_lt_one⟩

/-- Stage- and patch-indexed demographic transition coefficients `d_{ij}^\alpha(X)` for Section 4
(`ADE2019.tex:945-958`). -/
@[expose] def threeStageD (p : ThreeStageTwoPatchRates) (X : Fin (3 * 2) → ℝ)
    (i j : Fin 3) (α : Fin 2) : ℝ :=
  match i, j with
  | 0, 1 => localFecundity p α (X (finProdFinEquiv (1, α))) * p.s 1 α
  | 1, 0 => p.s 0 α
  | 1, 2 => localActivation p α (X (finProdFinEquiv (1, α))) * p.s 2 α
  | 2, 1 => p.s 1 α
  | 2, 2 => (1 - localActivation p α (X (finProdFinEquiv (1, α)))) * p.s 2 α
  | _, _ => 0

/-- Constant survival rates `s_i^\alpha` for Section 4 (`ADE2019.tex:971-981`). -/
@[expose] def threeStageS (p : ThreeStageTwoPatchRates) (_Y : Fin 3 → ℝ)
    (i : Fin 3) (α : Fin 2) : ℝ :=
  p.s i α

/-- Canonical `2 × 2` primitive column-stochastic dispersal matrix realizing equilibrium
distribution `p.v i` via `p_i = v_i^2`, `q_i = v_i^1` (`ADE2019.tex:1323-1328`). -/
@[expose] def twoPatchDispersal (p : ThreeStageTwoPatchRates) (i : Fin 3) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  twoPatchDispersalMatrix (p.v i 1) (p.v i 0)

theorem isPrimitiveProbMatrix_twoPatchDispersal (p : ThreeStageTwoPatchRates) (i : Fin 3) :
    IsPrimitiveProbMatrix (twoPatchDispersal p i) :=
  isPrimitiveProbMatrix_twoPatchDispersalMatrix (p.hv_pos i 1) (p.hv_pos i 0)
    (p.hv_lt_one i 1).le (p.hv_lt_one i 0).le (by linarith [p.hv_sum i])

theorem perronProbVec_twoPatchDispersal (p : ThreeStageTwoPatchRates) (i : Fin 3) :
    perronProbVec (twoPatchDispersal p i) = p.v i := by
  rw [twoPatchDispersal, perronProbVec_twoPatchDispersalMatrix (p.hv_pos i 1) (p.hv_pos i 0)
    (p.hv_lt_one i 1).le (p.hv_lt_one i 0).le (by linarith [p.hv_sum i])]
  ext α
  have hsum : p.v i 1 + p.v i 0 = 1 := by linarith [p.hv_sum i]
  fin_cases α <;> simp [hsum]

/-- Compatibility of `demogMatrix (threeStageD p)` with `ThreeStageDefs.demographyMatrix p`. -/
theorem demogMatrix_threeStageD_eq (p : ThreeStageTwoPatchRates) (X : Fin (3 * 2) → ℝ) :
    demogMatrix (threeStageD p) X =
      (demographyMatrix p (X ∘ finProdFinEquiv)).reindex finProdFinEquiv finProdFinEquiv := by
  ext a b
  rw [demogMatrix_apply, Matrix.reindex_apply, Matrix.submatrix_apply, demographyMatrix_apply]
  rcases hpa : finProdFinEquiv.symm a with ⟨i, α⟩
  rcases hpb : finProdFinEquiv.symm b with ⟨j, β⟩
  dsimp only
  by_cases hαβ : α = β
  · subst hαβ; fin_cases i <;> fin_cases j <;> simp [threeStageD]
  · simp [hαβ]

/-- Compatibility of `rescaledDemogMatrix (threeStageD p) (threeStageS p)` with
`ThreeStageDefs.rescaledDemographyMatrix p`. -/
theorem rescaledDemogMatrix_threeStageD_eq (p : ThreeStageTwoPatchRates) (X : Fin (3 * 2) → ℝ) :
    rescaledDemogMatrix (threeStageD p) (threeStageS p) X =
      (rescaledDemographyMatrix p (X ∘ finProdFinEquiv)).reindex
        finProdFinEquiv finProdFinEquiv := by
  ext a b
  rw [rescaledDemogMatrix_def, demogMatrix_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    rescaledDemographyMatrix_apply]
  rcases hpa : finProdFinEquiv.symm a with ⟨i, α⟩
  rcases hpb : finProdFinEquiv.symm b with ⟨j, β⟩
  dsimp only
  by_cases hαβ : α = β
  · subst hαβ
    have hs0 := p.hs_ne_zero 0 α
    have hs1 := p.hs_ne_zero 1 α
    have hs2 := p.hs_ne_zero 2 α
    fin_cases i <;> fin_cases j <;>
      simp [rescaledDemogRates_def, threeStageD, threeStageS, hs0, hs1, hs2]
  · simp [hαβ]

private lemma exists_pos_in_row_of_isPrimitive {r : ℕ}
    {A : Matrix (Fin r) (Fin r) ℝ} (hA : A.IsPrimitive) (i : Fin r) : ∃ j : Fin r, 0 < A i j := by
  obtain ⟨k, hk_pos, hpos⟩ := hA.exists_pos_pow
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk_pos.ne'
  by_contra hnone
  push Not at hnone
  have hpow_nn : ∀ m a b, 0 ≤ (A ^ m) a b := fun m ↦ by
    induction m with
    | zero => intro a b; simp [Matrix.one_apply]; split_ifs <;> norm_num
    | succ m ihm =>
      intro a b
      rw [pow_succ', Matrix.mul_apply]
      exact Finset.sum_nonneg fun c _ ↦ mul_nonneg (hA.nonneg a c) (ihm c b)
  have hle : (A ^ (k' + 1)) i i ≤ 0 := by
    rw [pow_succ', Matrix.mul_apply]
    refine Finset.sum_nonpos fun l _ ↦ mul_nonpos_of_nonpos_of_nonneg (hnone l) (hpow_nn k' l i)
  have hlt : 0 < (A ^ (k' + 1)) i i := hpos i i
  linarith

private lemma blockDiagMatrix_pos_mulVec_pos {q r : ℕ}
    {B : Fin q → Matrix (Fin r) (Fin r) ℝ}
    (hB_nn : ∀ i α β, 0 ≤ B i α β) (hB_row : ∀ i α, ∃ β, 0 < B i α β)
    (k : ℕ) {X : Fin (q * r) → ℝ} (hX : ∀ a, 0 < X a) :
    ∀ a, 0 < (blockDiagMatrix B ^ k *ᵥ X) a := by
  induction k with
  | zero => simpa using hX
  | succ k ih =>
    intro a
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    have ha : a = finProdFinEquiv (finProdFinEquiv.symm a) :=
      (finProdFinEquiv.apply_symm_apply a).symm
    rw [ha, blockDiagMatrix_mulVec_equiv]
    obtain ⟨β₀, hβ₀⟩ := hB_row (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2
    refine Finset.sum_pos' (fun β _ ↦ mul_nonneg (hB_nn _ _ _) (ih _).le)
      ⟨β₀, Finset.mem_univ β₀, mul_pos hβ₀ (ih _)⟩

private lemma reindex_mulVec_apply {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (A : Matrix α α ℝ) (x : β → ℝ) (b : β) :
    (A.reindex e e *ᵥ x) b = ∑ a : α, A (e.symm b) a * x (e a) := by
  rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp e]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]

/-- Specialization (`q = 3, r = 2`) constructing an unconditional `MetapopulationModel 3 2` on
`posOrthant 6` and `posOrthant 3` for any `p : ThreeStageTwoPatchRates` and constant primitive
column-stochastic matrices `M` (`\eqref{mod41}` and `\eqref{mod42}`, `ADE2019.tex:945-1024`). -/
def threeStageMetapopulationModel (p : ThreeStageTwoPatchRates)
    (M : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ)
    (hM_prim : ∀ i, IsPrimitiveProbMatrix (M i)) : MetapopulationModel 3 2 where
  hq_pos := by omega
  hr_gt_one := by omega
  ΩN := posOrthant 6
  Ωq := posOrthant 3
  hΩN_open := isOpen_posOrthant 6
  hΩN_nonempty := nonempty_posOrthant 6
  hΩq_open := isOpen_posOrthant 3
  M _ := M
  hM_contDiff _ _ _ := contDiffOn_const
  hM_prim _ _ i := hM_prim i
  d := threeStageD p
  hd_contDiff i j α := by
    let coordCLM : EuclideanSpace ℝ (Fin 6) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ)
        (finProdFinEquiv ((1 : Fin 3), α))).comp
        (EuclideanSpace.equiv (Fin 6) ℝ).toContinuousLinearMap
    have hX : ContDiffOn ℝ 1 (fun x : EuclideanSpace ℝ (Fin 6) ↦
        x (finProdFinEquiv ((1 : Fin 3), α))) (posOrthant 6) := coordCLM.contDiff.contDiffOn
    fin_cases i <;> fin_cases j
    · exact contDiffOn_const
    · simp only [threeStageD, localFecundity_def]
      have hden : ContDiffOn ℝ 1 (fun x : EuclideanSpace ℝ (Fin 6) ↦
          1 + p.c α * x (finProdFinEquiv ((1 : Fin 3), α))) (posOrthant 6) :=
        ContDiffOn.add contDiffOn_const (contDiffOn_const.mul hX)
      refine (ContDiffOn.div contDiffOn_const hden fun x hx ↦ ?_).mul contDiffOn_const
      nlinarith [p.hc_pos α, hx (finProdFinEquiv ((1 : Fin 3), α))]
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact contDiffOn_const
    · simp only [threeStageD, localActivation_def]
      have hden : ContDiffOn ℝ 1 (fun x : EuclideanSpace ℝ (Fin 6) ↦
          1 + p.d α * x (finProdFinEquiv ((1 : Fin 3), α))) (posOrthant 6) :=
        ContDiffOn.add contDiffOn_const (contDiffOn_const.mul hX)
      refine (ContDiffOn.div contDiffOn_const hden fun x hx ↦ ?_).mul contDiffOn_const
      nlinarith [p.hd_pos α, hx (finProdFinEquiv ((1 : Fin 3), α))]
    · exact contDiffOn_const
    · exact contDiffOn_const
    · simp only [threeStageD, localActivation_def]
      have hden : ContDiffOn ℝ 1 (fun x : EuclideanSpace ℝ (Fin 6) ↦
          1 + p.d α * x (finProdFinEquiv ((1 : Fin 3), α))) (posOrthant 6) :=
        ContDiffOn.add contDiffOn_const (contDiffOn_const.mul hX)
      have hg : ContDiffOn ℝ 1 (fun x : EuclideanSpace ℝ (Fin 6) ↦
          1 / (1 + p.d α * x (finProdFinEquiv ((1 : Fin 3), α)))) (posOrthant 6) :=
        ContDiffOn.div contDiffOn_const hden fun x hx ↦ by
          nlinarith [p.hd_pos α, hx (finProdFinEquiv ((1 : Fin 3), α))]
      exact (ContDiffOn.sub contDiffOn_const hg).mul contDiffOn_const
  s := threeStageS p
  hs_pos _ _ i α := p.hs_pos i α
  hs_contDiff _ _ := contDiffOn_const
  hG_maps X hX i := by
    rw [aggMap_apply]
    exact Finset.sum_pos (fun α _ ↦ hX _) Finset.univ_nonempty
  hM_pow_maps k X hX a := by
    change 0 < (blockDiagMatrix M ^ k *ᵥ ⇑X) a
    exact blockDiagMatrix_pos_mulVec_pos (fun i α β ↦ (hM_prim i).isPrimitive.nonneg α β)
      (fun i α ↦ exists_pos_in_row_of_isPrimitive (hM_prim i).isPrimitive α) k hX a
  hSM_pow_maps k X hX a := by
    rw [blockRescaledSurvivalMatrix_def, blockDiagMatrix_mul]
    have hnn : ∀ i α β, 0 ≤ (Matrix.diagonal (fun α' ↦ p.s i α' ^ (1 / (k : ℝ))) * M i) α β :=
      fun i α β ↦ by
        simp only [Matrix.diagonal_mul]
        exact mul_nonneg (Real.rpow_nonneg (p.hs_nonneg i α) _) ((hM_prim i).isPrimitive.nonneg α β)
    have hrow : ∀ i α, ∃ β,
        0 < (Matrix.diagonal (fun α' ↦ p.s i α' ^ (1 / (k : ℝ))) * M i) α β := fun i α ↦ by
      obtain ⟨β, hβ⟩ := exists_pos_in_row_of_isPrimitive (hM_prim i).isPrimitive α
      refine ⟨β, ?_⟩
      simp only [Matrix.diagonal_mul]
      exact mul_pos (Real.rpow_pos_of_pos (p.hs_pos i α) _) hβ
    change 0 < (blockDiagMatrix (fun i ↦
      Matrix.diagonal (fun α' ↦ p.s i α' ^ (1 / (k : ℝ))) * M i) ^ k *ᵥ ⇑X) a
    exact blockDiagMatrix_pos_mulVec_pos hnn hrow k hX a
  hV_maps Y hY a := by
    have ha : a = @finProdFinEquiv 3 2 ((@finProdFinEquiv 3 2).symm a) :=
      ((@finProdFinEquiv 3 2).apply_symm_apply a).symm
    change 0 < (rankOneColBlockMatrix (fun i ↦ perronProbVec (M i)) *ᵥ ⇑Y) a
    rw [ha, rankOneColBlockMatrix_mulVec_equiv]
    exact mul_pos ((hM_prim _).perronProbVec_pos _) (hY _)
  hVTilde_maps Y hY a := by
    have ha : a = @finProdFinEquiv 3 2 ((@finProdFinEquiv 3 2).symm a) :=
      ((@finProdFinEquiv 3 2).apply_symm_apply a).symm
    change 0 < (rankOneColBlockMatrix (fun i ↦
      mod2Gamma (fun _ ↦ M) (threeStageS p) ⇑Y i • perronProbVec (M i)) *ᵥ ⇑Y) a
    rw [ha, rankOneColBlockMatrix_mulVec_equiv]
    exact mul_pos (mul_pos (Real.exp_pos _) ((hM_prim _).perronProbVec_pos _)) (hY _)
  hmod1_maps k X hX a := by
    have hZ : ∀ b : Fin 6, 0 < (blockDiagMatrix M ^ k *ᵥ ⇑X) b :=
      blockDiagMatrix_pos_mulVec_pos (fun i α β ↦ (hM_prim i).isPrimitive.nonneg α β)
        (fun i α ↦ exists_pos_in_row_of_isPrimitive (hM_prim i).isPrimitive α) k hX
    set Z := blockDiagMatrix M ^ k *ᵥ ⇑X
    change 0 < (demogMatrix (threeStageD p) Z *ᵥ Z) a
    rw [demogMatrix_threeStageD_eq, reindex_mulVec_apply]
    rcases hpa : (@finProdFinEquiv 3 2).symm a with ⟨i, α⟩
    rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single α]
    · have hZpos : ∀ i' α', 0 < Z (finProdFinEquiv (i', α')) := fun i' α' ↦ hZ _
      rcases (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) i with rfl | rfl | rfl
      · simp only [Fin.sum_univ_three, demographyMatrix_apply, ↓reduceIte, Function.comp_apply,
          zero_mul, zero_add, add_zero]
        exact mul_pos (mul_pos (localFecundity_pos p α (hZpos 1 α).le) (p.hs_pos 1 α))
          (hZpos 1 α)
      · simp only [Fin.sum_univ_three, demographyMatrix_apply, ↓reduceIte, Function.comp_apply]
        have h0 : 0 < p.s 0 α * Z (finProdFinEquiv (0, α)) :=
          mul_pos (p.hs_pos 0 α) (hZpos 0 α)
        have h2 : 0 < localActivation p α (Z (finProdFinEquiv (1, α))) * p.s 2 α *
            Z (finProdFinEquiv (2, α)) :=
          mul_pos (mul_pos (localActivation_pos p α (hZpos 1 α).le) (p.hs_pos 2 α))
            (hZpos 2 α)
        linarith
      · simp only [Fin.sum_univ_three, demographyMatrix_apply, ↓reduceIte, Function.comp_apply]
        have h1 : 0 < p.s 1 α * Z (finProdFinEquiv (1, α)) :=
          mul_pos (p.hs_pos 1 α) (hZpos 1 α)
        have h2 : 0 ≤ (1 - localActivation p α (Z (finProdFinEquiv (1, α)))) * p.s 2 α *
            Z (finProdFinEquiv (2, α)) :=
          mul_nonneg (mul_nonneg (sub_nonneg.mpr (localActivation_le_one p α (hZpos 1 α).le))
            (p.hs_pos 2 α).le) (hZpos 2 α).le
        linarith
    · intro β _ hβ
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp [demographyMatrix_apply, hβ.symm]
    · intro hmem; exact absurd (Finset.mem_univ α) hmem
  hT1_maps Y hY a := by
    have hZ : ∀ i α, 0 < (rankOneColBlockMatrix (fun i ↦ perronProbVec (M i)) *ᵥ ⇑Y)
        (finProdFinEquiv (i, α)) := fun i α ↦ by
      rw [rankOneColBlockMatrix_mulVec_equiv]
      exact mul_pos ((hM_prim i).perronProbVec_pos α) (hY i)
    set Z := rankOneColBlockMatrix (fun i ↦ perronProbVec (M i)) *ᵥ ⇑Y
    change 0 < (demogMatrix (threeStageD p) Z *ᵥ Z) a
    rw [demogMatrix_threeStageD_eq, reindex_mulVec_apply]
    rcases hpa : (@finProdFinEquiv 3 2).symm a with ⟨i, α⟩
    rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single α]
    · rcases (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) i with rfl | rfl | rfl
      · simp only [Fin.sum_univ_three, demographyMatrix_apply, ↓reduceIte, Function.comp_apply,
          zero_mul, zero_add, add_zero]
        exact mul_pos (mul_pos (localFecundity_pos p α (hZ 1 α).le) (p.hs_pos 1 α)) (hZ 1 α)
      · simp only [Fin.sum_univ_three, demographyMatrix_apply, ↓reduceIte, Function.comp_apply]
        have h0 := mul_pos (p.hs_pos 0 α) (hZ 0 α)
        have h2 := mul_pos (mul_pos (localActivation_pos p α (hZ 1 α).le) (p.hs_pos 2 α))
          (hZ 2 α)
        linarith
      · simp only [Fin.sum_univ_three, demographyMatrix_apply, ↓reduceIte, Function.comp_apply]
        have h1 := mul_pos (p.hs_pos 1 α) (hZ 1 α)
        have h2 := mul_nonneg (mul_nonneg (sub_nonneg.mpr (localActivation_le_one p α (hZ 1 α).le))
          (p.hs_pos 2 α).le) (hZ 2 α).le
        linarith
    · intro β _ hβ
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp [demographyMatrix_apply, hβ.symm]
    · intro hmem; exact absurd (Finset.mem_univ α) hmem
  hmod2_maps k X hX a := by
    have hZ_all : ∀ b : Fin 6, 0 <
        ((blockRescaledSurvivalMatrix (threeStageS p) k (aggMatrix 3 2 *ᵥ ⇑X) *
          blockDiagMatrix M) ^ k *ᵥ ⇑X) b := by
      rw [blockRescaledSurvivalMatrix_def, blockDiagMatrix_mul]
      refine blockDiagMatrix_pos_mulVec_pos (q := 3) (r := 2) ?_ ?_ k hX
      · intro j γ δ; simp only [Matrix.diagonal_mul]
        exact mul_nonneg (Real.rpow_nonneg (p.hs_nonneg j γ) _)
          ((hM_prim j).isPrimitive.nonneg γ δ)
      · intro j γ; obtain ⟨δ, hδ⟩ := exists_pos_in_row_of_isPrimitive (hM_prim j).isPrimitive γ
        exact ⟨δ, by
          simp only [Matrix.diagonal_mul]
          exact mul_pos (Real.rpow_pos_of_pos (p.hs_pos j γ) _) hδ⟩
    set Z := (blockRescaledSurvivalMatrix (threeStageS p) k (aggMatrix 3 2 *ᵥ ⇑X) *
      blockDiagMatrix M) ^ k *ᵥ ⇑X
    have hZ : ∀ i α, 0 < Z (finProdFinEquiv (i, α)) := fun i α ↦ hZ_all _
    change 0 < (rescaledDemogMatrix (threeStageD p) (threeStageS p) Z *ᵥ Z) a
    rw [rescaledDemogMatrix_threeStageD_eq, reindex_mulVec_apply]
    rcases hpa : (@finProdFinEquiv 3 2).symm a with ⟨i, α⟩
    rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single α]
    · rcases (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) i with rfl | rfl | rfl
      · simp only [Fin.sum_univ_three, rescaledDemographyMatrix_apply, ↓reduceIte,
          Function.comp_apply, zero_mul, zero_add, add_zero]
        exact mul_pos (localFecundity_pos p α (hZ 1 α).le) (hZ 1 α)
      · simp only [Fin.sum_univ_three, rescaledDemographyMatrix_apply, ↓reduceIte,
          Function.comp_apply]
        have h0 := hZ 0 α
        have h2 := mul_pos (localActivation_pos p α (hZ 1 α).le) (hZ 2 α)
        linarith
      · simp only [Fin.sum_univ_three, rescaledDemographyMatrix_apply, ↓reduceIte,
          Function.comp_apply]
        have h1 := hZ 1 α
        have h2 := mul_nonneg (sub_nonneg.mpr (localActivation_le_one p α (hZ 1 α).le))
          (hZ 2 α).le
        linarith
    · intro β _ hβ
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp [rescaledDemographyMatrix_apply, hβ.symm]
    · intro hmem; exact absurd (Finset.mem_univ α) hmem
  hT2_maps Y hY a := by
    have hZ : ∀ i α, 0 < (rankOneColBlockMatrix (fun i ↦
        mod2Gamma (fun _ ↦ M) (threeStageS p) ⇑Y i • perronProbVec (M i)) *ᵥ ⇑Y)
        (finProdFinEquiv (i, α)) := fun i α ↦ by
      rw [rankOneColBlockMatrix_mulVec_equiv]
      exact mul_pos (mul_pos (Real.exp_pos _) ((hM_prim i).perronProbVec_pos α)) (hY i)
    set Z := rankOneColBlockMatrix (fun i ↦
      mod2Gamma (fun _ ↦ M) (threeStageS p) ⇑Y i • perronProbVec (M i)) *ᵥ ⇑Y
    change 0 < (rescaledDemogMatrix (threeStageD p) (threeStageS p) Z *ᵥ Z) a
    rw [rescaledDemogMatrix_threeStageD_eq, reindex_mulVec_apply]
    rcases hpa : (@finProdFinEquiv 3 2).symm a with ⟨i, α⟩
    rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single α]
    · rcases (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) i with rfl | rfl | rfl
      · simp only [Fin.sum_univ_three, rescaledDemographyMatrix_apply, ↓reduceIte,
          Function.comp_apply, zero_mul, zero_add, add_zero]
        exact mul_pos (localFecundity_pos p α (hZ 1 α).le) (hZ 1 α)
      · simp only [Fin.sum_univ_three, rescaledDemographyMatrix_apply, ↓reduceIte,
          Function.comp_apply]
        have h0 := hZ 0 α
        have h2 := mul_pos (localActivation_pos p α (hZ 1 α).le) (hZ 2 α)
        linarith
      · simp only [Fin.sum_univ_three, rescaledDemographyMatrix_apply, ↓reduceIte,
          Function.comp_apply]
        have h1 := hZ 1 α
        have h2 := mul_nonneg (sub_nonneg.mpr (localActivation_le_one p α (hZ 1 α).le))
          (hZ 2 α).le
        linarith
    · intro β _ hβ
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp [rescaledDemographyMatrix_apply, hβ.symm]
    · intro hmem; exact absurd (Finset.mem_univ α) hmem

/-- Canonical Section 4 specialization constructed directly from `p : ThreeStageTwoPatchRates`
using `twoPatchDispersal p` (`ADE2019.tex:1323-1328`). -/
def threeStageMetapopulationModelCanonical (p : ThreeStageTwoPatchRates) :
    MetapopulationModel 3 2 :=
  threeStageMetapopulationModel p (twoPatchDispersal p)
    (isPrimitiveProbMatrix_twoPatchDispersal p)

/-- Exponential survival factor `mod2Gamma` in the 3-stage, 2-patch model equals `\tilde{s}_i`
(`ADE2019.tex:1078-1079`). -/
theorem threeStage_mod2Gamma_eq_sTilde (p : ThreeStageTwoPatchRates)
    (M : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ) (hM_vec : ∀ i, perronProbVec (M i) = p.v i)
    (Y : Fin 3 → ℝ) (i : Fin 3) :
    mod2Gamma (fun _ ↦ M) (threeStageS p) Y i = sTilde p i := by
  rw [mod2Gamma_def, Fin.sum_univ_two, hM_vec i]
  simp only [threeStageS, sTilde_def, Real.exp_add]
  rw [← Real.rpow_def_of_pos (p.hs_pos i 0), ← Real.rpow_def_of_pos (p.hs_pos i 1)]

/-- Exact recovery of `\eqref{mod41a}` (`slowReducedMap p`) from the general Section 3.1 reduced
map `mod1ReducedMap` (`ADE2019.tex:1038-1062`). -/
theorem threeStage_mod1ReducedMap_eq_slowReducedMap (p : ThreeStageTwoPatchRates)
    (M : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ) (hM_vec : ∀ i, perronProbVec (M i) = p.v i)
    (Y : EuclideanSpace ℝ (Fin 3)) :
    mod1ReducedMap (fun _ ↦ M) (threeStageD p) Y = WithLp.toLp 2 (slowReducedMap p ⇑Y) := by
  ext i
  rw [mod1ReducedMap_def, mod1DisaggMap_def, aggMap_apply]
  change ∑ α : Fin 2, (demogMatrix (threeStageD p)
      (rankOneColBlockMatrix (fun i ↦ perronProbVec (M i)) *ᵥ ⇑Y) *ᵥ
      (rankOneColBlockMatrix (fun i ↦ perronProbVec (M i)) *ᵥ ⇑Y)) (finProdFinEquiv (i, α)) =
    slowReducedMap p ⇑Y i
  set Z := rankOneColBlockMatrix (fun i ↦ perronProbVec (M i)) *ᵥ ⇑Y
  have hZ : ∀ j α, Z (finProdFinEquiv (j, α)) = p.v j α * Y j := fun j α ↦ by
    dsimp only [Z]
    rw [rankOneColBlockMatrix_mulVec_equiv, hM_vec j]
  have hrow : ∀ α : Fin 2, (demogMatrix (threeStageD p) Z *ᵥ Z) (finProdFinEquiv (i, α)) =
      ∑ j : Fin 3, threeStageD p Z i j α * Z (finProdFinEquiv (j, α)) := fun α ↦ by
    rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    simp only [demogMatrix_apply, Equiv.symm_apply_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single α]
    · simp
    · intro β _ hβ; simp [Ne.symm hβ]
    · intro ha; exact absurd (Finset.mem_univ α) ha
  simp_rw [hrow, Fin.sum_univ_two, Fin.sum_univ_three]
  have hb : bBar p ≠ 0 := (bBar_pos p).ne'
  have hs2 : sBar p 2 ≠ 0 := (sBar_pos p 2).ne'
  have hcancel_b : ∀ a d : ℝ, bBar p * (a / bBar p / d) = a / d := fun a d ↦ by
    simp only [div_eq_mul_inv]
    calc bBar p * (a * (bBar p)⁻¹ * d⁻¹)
        = a * d⁻¹ * (bBar p * (bBar p)⁻¹) := by ring
      _ = a * d⁻¹ * 1 := by rw [mul_inv_cancel₀ hb]
      _ = a * d⁻¹ := mul_one _
  have hcancel_s2 : ∀ a d : ℝ, sBar p 2 * (a / sBar p 2 / d) = a / d := fun a d ↦ by
    simp only [div_eq_mul_inv]
    calc sBar p 2 * (a * (sBar p 2)⁻¹ * d⁻¹)
        = a * d⁻¹ * (sBar p 2 * (sBar p 2)⁻¹) := by ring
      _ = a * d⁻¹ * 1 := by rw [mul_inv_cancel₀ hs2]
      _ = a * d⁻¹ := mul_one _
  rcases (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) i with rfl | rfl | rfl
  · rw [slowReducedMap_def, reducedThreeStageMap_zero, h1Bar_def]
    simp only [threeStageD, localFecundity_def, hZ]
    rw [mul_add, hcancel_b, hcancel_b]
    ring
  · rw [slowReducedMap_def, reducedThreeStageMap_one, h2Bar_def]
    simp only [threeStageD, localActivation_def, hZ]
    rw [mul_add, hcancel_s2, hcancel_s2, sBar_def]
    ring
  · rw [slowReducedMap_def, reducedThreeStageMap_two, h2Bar_def]
    simp only [threeStageD, localActivation_def, hZ]
    rw [mul_sub, mul_one, mul_add, hcancel_s2, hcancel_s2]
    simp only [sBar_def]
    ring

/-- Exact recovery of `\eqref{mod42a}` (`fastReducedMap p`) from the general Section 3.1 reduced
map `mod2ReducedMap` (`ADE2019.tex:1065-1088`). -/
theorem threeStage_mod2ReducedMap_eq_fastReducedMap (p : ThreeStageTwoPatchRates)
    (M : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ) (hM_vec : ∀ i, perronProbVec (M i) = p.v i)
    (Y : EuclideanSpace ℝ (Fin 3)) :
    mod2ReducedMap (fun _ ↦ M) (threeStageD p) (threeStageS p) Y =
      WithLp.toLp 2 (fastReducedMap p ⇑Y) := by
  ext i
  rw [mod2ReducedMap_def, mod2DisaggMap_def, aggMap_apply]
  change ∑ α : Fin 2, (rescaledDemogMatrix (threeStageD p) (threeStageS p)
      (rankOneColBlockMatrix
        (fun i ↦ mod2Gamma (fun _ ↦ M) (threeStageS p) ⇑Y i • perronProbVec (M i)) *ᵥ ⇑Y) *ᵥ
      (rankOneColBlockMatrix
        (fun i ↦ mod2Gamma (fun _ ↦ M) (threeStageS p) ⇑Y i • perronProbVec (M i)) *ᵥ ⇑Y))
      (finProdFinEquiv (i, α)) = fastReducedMap p ⇑Y i
  set Z := rankOneColBlockMatrix (fun i ↦
    mod2Gamma (fun _ ↦ M) (threeStageS p) ⇑Y i • perronProbVec (M i)) *ᵥ ⇑Y
  have hZ : ∀ j α, Z (finProdFinEquiv (j, α)) = sTilde p j * p.v j α * Y j := fun j α ↦ by
    dsimp only [Z]
    rw [rankOneColBlockMatrix_mulVec_equiv, Pi.smul_apply, smul_eq_mul,
      threeStage_mod2Gamma_eq_sTilde p M hM_vec, hM_vec j]
  have hrow : ∀ α : Fin 2,
      (rescaledDemogMatrix (threeStageD p) (threeStageS p) Z *ᵥ Z) (finProdFinEquiv (i, α)) =
        ∑ j : Fin 3, rescaledDemogRates (threeStageD p) (threeStageS p) Z i j α *
          Z (finProdFinEquiv (j, α)) := fun α ↦ by
    rw [rescaledDemogMatrix_def, Matrix.mulVec, dotProduct, ← Equiv.sum_comp finProdFinEquiv,
      Fintype.sum_prod_type]
    simp only [demogMatrix_apply, Equiv.symm_apply_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single α]
    · simp
    · intro β _ hβ; simp [Ne.symm hβ]
    · intro ha; exact absurd (Finset.mem_univ α) ha
  simp_rw [hrow, Fin.sum_univ_two, Fin.sum_univ_three]
  have hphi_v : p.phi 0 * p.v 1 0 + p.phi 1 * p.v 1 1 ≠ 0 :=
    (add_pos (mul_pos (p.hphi_pos 0) (p.hv_pos 1 0))
      (mul_pos (p.hphi_pos 1) (p.hv_pos 1 1))).ne'
  have hst1 : sTilde p 1 ≠ 0 := (sTilde_pos p 1).ne'
  have hs0 : ∀ α, p.s 0 α ≠ 0 := fun α ↦ p.hs_ne_zero 0 α
  have hs1 : ∀ α, p.s 1 α ≠ 0 := fun α ↦ p.hs_ne_zero 1 α
  have hs2 : ∀ α, p.s 2 α ≠ 0 := fun α ↦ p.hs_ne_zero 2 α
  rcases (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) i with rfl | rfl | rfl
  · rw [fastReducedMap_def, reducedThreeStageMap_zero, h1Tilde_def, bTilde_def]
    simp only [rescaledDemogRates_def, threeStageD, threeStageS, localFecundity_def, hZ]
    field_simp [hphi_v, hst1, hs1 0, hs1 1]
    ring
  · rw [fastReducedMap_def, reducedThreeStageMap_one, h2Tilde_def]
    simp only [rescaledDemogRates_def, threeStageD, threeStageS, localActivation_def, hZ]
    have hsum0 : p.v 0 0 = 1 - p.v 0 1 := by linarith [p.hv_sum 0]
    rw [hsum0]
    field_simp [hs0 0, hs0 1, hs2 0, hs2 1]
    ring
  · rw [fastReducedMap_def, reducedThreeStageMap_two, h2Tilde_def]
    simp only [rescaledDemogRates_def, threeStageD, threeStageS, localActivation_def, hZ]
    have hsum1 : p.v 1 0 = 1 - p.v 1 1 := by linarith [p.hv_sum 1]
    have hsum2 : p.v 2 0 = 1 - p.v 2 1 := by linarith [p.hv_sum 2]
    rw [hsum1, hsum2]
    field_simp [hs1 0, hs1 1, hs2 0, hs2 1]
    ring

/-! #### 3a. Theorem 1 transfer for `\eqref{mod41}` and `\eqref{mod42}` + Figure 10 witness -/

private lemma semiconj_iterate_of_semiconj {α β : Type*} {e : α → β} {f : α → α} {g : β → β}
    (h : Function.Semiconj e f g) (m : ℕ) : Function.Semiconj e (f^[m]) (g^[m]) :=
  h.iterate_right m

private lemma isDiscreteLocallyAsymptoticallyStable_of_equiv_fin3
    {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {g : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hconj : ∀ Y : EuclideanSpace ℝ (Fin 3), ⇑(f Y) = g ⇑Y)
    {Ystar : Fin 3 → ℝ} (hg : Dynamics.IsDiscreteLocallyAsymptoticallyStable g Ystar) :
    Dynamics.IsDiscreteLocallyAsymptoticallyStable f (WithLp.toLp 2 Ystar) := by
  let e := (EuclideanSpace.equiv (Fin 3) ℝ).toHomeomorph
  have hsc : Function.Semiconj (⇑e) f g := fun Y ↦ hconj Y
  have hiff := Dynamics.isDiscreteLocallyAsymptoticallyStableIn_homeomorph_iff
    (s := Set.univ) (xstar := WithLp.toLp 2 Ystar) e hsc
  change Dynamics.IsDiscreteLocallyAsymptoticallyStableIn f Set.univ (WithLp.toLp 2 Ystar)
  rw [← hiff, Set.image_univ, e.surjective.range_eq]
  exact hg

private lemma not_isDiscreteLyapunovStable_of_equiv_fin3
    {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {g : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hconj : ∀ Y : EuclideanSpace ℝ (Fin 3), ⇑(f Y) = g ⇑Y)
    {Ystar : Fin 3 → ℝ} (hg : ¬ Dynamics.IsDiscreteLyapunovStable g Ystar) :
    ¬ Dynamics.IsDiscreteLyapunovStable f (WithLp.toLp 2 Ystar) := by
  let e := (EuclideanSpace.equiv (Fin 3) ℝ).toHomeomorph
  have hsc : Function.Semiconj (⇑e) f g := fun Y ↦ hconj Y
  have hiff := Dynamics.isDiscreteLyapunovStableIn_homeomorph_iff
    (s := Set.univ) (xstar := WithLp.toLp 2 Ystar) e hsc
  change ¬ Dynamics.IsDiscreteLyapunovStableIn f Set.univ (WithLp.toLp 2 Ystar)
  rw [← hiff, Set.image_univ, e.surjective.range_eq]
  exact hg

private lemma isDiscreteHyperbolicPt_of_equiv_fin3
    {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {g : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hconj : ∀ Y : EuclideanSpace ℝ (Fin 3), ⇑(f Y) = g ⇑Y)
    {Ystar : Fin 3 → ℝ} (hg : Dynamics.IsDiscreteHyperbolicPt g Ystar) :
    Dynamics.IsDiscreteHyperbolicPt f (WithLp.toLp 2 Ystar) := by
  let e := EuclideanSpace.equiv (Fin 3) ℝ
  have hf_eq : f = fun Y ↦ e.symm (g (e Y)) := by
    ext Y i; exact congrFun (hconj Y) i
  have hfix : Function.IsFixedPt f (WithLp.toLp 2 Ystar) := by
    rw [Function.IsFixedPt, hf_eq]
    change e.symm (g (e (WithLp.toLp 2 Ystar))) = WithLp.toLp 2 Ystar
    have he : e (WithLp.toLp 2 Ystar) = Ystar := rfl
    rw [he, hg.isFixedPt.eq]; rfl
  have hdiff : DifferentiableAt ℝ f (WithLp.toLp 2 Ystar) := by
    rw [hf_eq]
    exact e.symm.differentiableAt.comp _ (hg.differentiableAt.comp _ e.differentiableAt)
  have hfderiv : fderiv ℝ f (WithLp.toLp 2 Ystar) =
      e.symm.toContinuousLinearMap.comp ((fderiv ℝ g Ystar).comp e.toContinuousLinearMap) := by
    have hg_at : HasFDerivAt g (fderiv ℝ g Ystar) (e (WithLp.toLp 2 Ystar)) :=
      hg.differentiableAt.hasFDerivAt
    have he_at : HasFDerivAt (fun Y ↦ g (e Y))
        ((fderiv ℝ g Ystar).comp e.toContinuousLinearMap) (WithLp.toLp 2 Ystar) :=
      hg_at.comp (WithLp.toLp 2 Ystar) e.toContinuousLinearMap.hasFDerivAt
    have hf1 : HasFDerivAt (fun Y ↦ e.symm (g (e Y)))
        (e.symm.toContinuousLinearMap.comp ((fderiv ℝ g Ystar).comp e.toContinuousLinearMap))
        (WithLp.toLp 2 Ystar) :=
      e.symm.toContinuousLinearMap.hasFDerivAt.comp (WithLp.toLp 2 Ystar) he_at
    rw [hf_eq]; exact hf1.fderiv
  refine ⟨hfix, hdiff, fun z hz ↦ ?_⟩
  rw [hfderiv] at hz
  rw [Dynamics.mem_complexifiedSpectrum_iff, spectrum.mem_iff] at hz
  apply hg.isDiscreteHyperbolic z
  rw [Dynamics.mem_complexifiedSpectrum_iff, spectrum.mem_iff]
  intro hunit
  apply hz
  let ψ : (TensorProduct ℝ ℂ (EuclideanSpace ℝ (Fin 3))) ≃ₗ[ℂ]
      (TensorProduct ℝ ℂ (Fin 3 → ℝ)) :=
    e.toLinearEquiv.baseChange ℝ ℂ
  let A : Module.End ℂ (TensorProduct ℝ ℂ (EuclideanSpace ℝ (Fin 3))) :=
    algebraMap ℂ _ z - ((e.symm.toContinuousLinearMap.comp ((fderiv ℝ g Ystar).comp
      e.toContinuousLinearMap)).toLinearMap.baseChange ℂ)
  let B : Module.End ℂ (TensorProduct ℝ ℂ (Fin 3 → ℝ)) :=
    algebraMap ℂ _ z - ((fderiv ℝ g Ystar).toLinearMap.baseChange ℂ)
  have hconj_AB : ∀ v, ψ (A v) = B (ψ v) := fun v ↦ by
    induction v using TensorProduct.inductionOn with
    | tmul c x =>
      simp only [A, B, ψ, LinearMap.sub_apply, Algebra.algebraMap_eq_smul_one,
        LinearMap.smul_apply, Module.End.one_eq_id, LinearMap.id_apply, map_sub, map_smul,
        LinearEquiv.baseChange_tmul, LinearMap.baseChange_tmul, ContinuousLinearMap.coe_comp,
        ContinuousLinearMap.coe_coe, ContinuousLinearEquiv.coe_toLinearEquiv,
        Function.comp_apply]
      change z • c ⊗ₜ[ℝ] e x - c ⊗ₜ[ℝ] e (e.symm ((fderiv ℝ g Ystar) (e x))) =
        z • c ⊗ₜ[ℝ] e x - c ⊗ₜ[ℝ] (fderiv ℝ g Ystar) (e x)
      rw [e.apply_symm_apply]
    | add x y hx hy => simp only [map_add, hx, hy]
  obtain ⟨u, hu⟩ := hunit
  have hB : B = u.val := hu.symm
  let Ainv : Module.End ℂ (TensorProduct ℝ ℂ (EuclideanSpace ℝ (Fin 3))) :=
    ψ.symm.toLinearMap ∘ₗ u.inv ∘ₗ ψ.toLinearMap
  refine ⟨⟨A, Ainv, ?_, ?_⟩, rfl⟩
  · refine LinearMap.ext fun v ↦ ?_
    change A (ψ.symm (u.inv (ψ v))) = v
    apply ψ.injective
    rw [hconj_AB, ψ.apply_symm_apply, hB]
    exact LinearMap.congr_fun u.val_inv (ψ v)
  · refine LinearMap.ext fun v ↦ ?_
    change ψ.symm (u.inv (ψ (A v))) = v
    rw [hconj_AB, hB]
    change ψ.symm ((u.inv * u.val) (ψ v)) = v
    rw [LinearMap.congr_fun u.inv_val (ψ v), one_apply_eq_self, ψ.symm_apply_apply]

/-- End-to-end Theorem 1(1.a) stability transfer from the 3-stage reduced model
`\eqref{mod41a}` (`slowReducedMap p`) to the full 6D slow-survival model `\eqref{mod41}`
(`ADE2019.tex:1260-1264`). -/
theorem threeStage_mod1_theorem1_1a_nhds (p : ThreeStageTwoPatchRates)
    (M : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ) (hM_prim : ∀ i, IsPrimitiveProbMatrix (M i))
    (hM_vec : ∀ i, perronProbVec (M i) = p.v i) {m : ℕ} (hm : 1 ≤ m)
    {Ystar : Fin 3 → ℝ} (hY_pos : ∀ i, 0 < Ystar i)
    (hY_hyp : Dynamics.IsDiscreteHyperbolicPt ((slowReducedMap p)^[m]) Ystar)
    (hY_las : Dynamics.IsDiscreteLocallyAsymptoticallyStable ((slowReducedMap p)^[m]) Ystar)
    {U : Set (EuclideanSpace ℝ (Fin 6))}
    (hU_nhds : U ∈ 𝓝 (mod1DisaggMap (fun _ ↦ M) (threeStageD p) (WithLp.toLp 2 Ystar))) :
    let mod := threeStageMetapopulationModel p M hM_prim
    ∃ C : Set (EuclideanSpace ℝ (Fin 6)),
      IsCompact C ∧ Convex ℝ C ∧ C ⊆ U ∧
      mod1DisaggMap (fun _ ↦ M) (threeStageD p) (WithLp.toLp 2 Ystar) ∈ interior C ∧
      ∃ k_U : ℕ, ∀ k ≥ k_U,
        IsTrappingRegion mod.ΩN ((mod1Map (fun _ ↦ M) (threeStageD p) k)^[m]) C ∧
        ∃ X_k ∈ interior C,
          Function.IsFixedPt ((mod1Map (fun _ ↦ M) (threeStageD p) k)^[m]) X_k := by
  let mod := threeStageMetapopulationModel p M hM_prim
  have hconj : ∀ Y : EuclideanSpace ℝ (Fin 3),
      ⇑((mod1ReducedMap (fun _ ↦ M) (threeStageD p))^[m] Y) = (slowReducedMap p)^[m] ⇑Y := by
    intro Y
    have h1 : Function.Semiconj (EuclideanSpace.equiv (Fin 3) ℝ)
        (mod1ReducedMap (fun _ ↦ M) (threeStageD p)) (slowReducedMap p) := fun Z ↦ by
      change ⇑(mod1ReducedMap (fun _ ↦ M) (threeStageD p) Z) = slowReducedMap p ⇑Z
      rw [threeStage_mod1ReducedMap_eq_slowReducedMap p M hM_vec Z]
    exact (semiconj_iterate_of_semiconj h1 m) Y
  have hY_int : WithLp.toLp 2 Ystar ∈ interior mod.Ωq := by
    change WithLp.toLp 2 Ystar ∈ interior (posOrthant 3)
    rw [(isOpen_posOrthant 3).interior_eq]; exact hY_pos
  have hX_int :
      mod1DisaggMap (fun _ ↦ M) (threeStageD p) (WithLp.toLp 2 Ystar) ∈ interior mod.ΩN := by
    change mod1DisaggMap (fun _ ↦ M) (threeStageD p) (WithLp.toLp 2 Ystar) ∈ interior (posOrthant 6)
    rw [(isOpen_posOrthant 6).interior_eq]
    exact mod.hT1_maps (WithLp.toLp 2 Ystar) hY_pos
  exact mod.mod1_theorem1_1a_nhds hm hY_int (isDiscreteHyperbolicPt_of_equiv_fin3 hconj hY_hyp)
    (isDiscreteLocallyAsymptoticallyStable_of_equiv_fin3 hconj hY_las) hX_int hU_nhds

/-- End-to-end Theorem 1(1.a) stability transfer from `\eqref{mod42a}`
(`fastReducedMap p`) to the full 6D fast-rescaled model `\eqref{mod42}`
(`ADE2019.tex:1260-1264`). -/
theorem threeStage_mod2_theorem1_1a_nhds (p : ThreeStageTwoPatchRates)
    (M : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ) (hM_prim : ∀ i, IsPrimitiveProbMatrix (M i))
    (hM_vec : ∀ i, perronProbVec (M i) = p.v i) {m : ℕ} (hm : 1 ≤ m)
    {Ystar : Fin 3 → ℝ} (hY_pos : ∀ i, 0 < Ystar i)
    (hY_hyp : Dynamics.IsDiscreteHyperbolicPt ((fastReducedMap p)^[m]) Ystar)
    (hY_las : Dynamics.IsDiscreteLocallyAsymptoticallyStable ((fastReducedMap p)^[m]) Ystar)
    {U : Set (EuclideanSpace ℝ (Fin 6))}
    (hU_nhds : U ∈ 𝓝 (mod2DisaggMap (fun _ ↦ M) (threeStageD p) (threeStageS p)
      (WithLp.toLp 2 Ystar))) :
    let mod := threeStageMetapopulationModel p M hM_prim
    ∃ C : Set (EuclideanSpace ℝ (Fin 6)),
      IsCompact C ∧ Convex ℝ C ∧ C ⊆ U ∧
      mod2DisaggMap (fun _ ↦ M) (threeStageD p) (threeStageS p) (WithLp.toLp 2 Ystar) ∈ interior C ∧
      ∃ k_U : ℕ, ∀ k ≥ k_U,
        IsTrappingRegion mod.ΩN ((mod2Map (fun _ ↦ M) (threeStageD p) (threeStageS p) k)^[m]) C ∧
        ∃ X_k ∈ interior C,
          Function.IsFixedPt ((mod2Map (fun _ ↦ M) (threeStageD p) (threeStageS p) k)^[m]) X_k := by
  let mod := threeStageMetapopulationModel p M hM_prim
  have hconj : ∀ Y : EuclideanSpace ℝ (Fin 3),
      ⇑((mod2ReducedMap (fun _ ↦ M) (threeStageD p) (threeStageS p))^[m] Y) =
        (fastReducedMap p)^[m] ⇑Y := by
    intro Y
    have h1 : Function.Semiconj (EuclideanSpace.equiv (Fin 3) ℝ)
        (mod2ReducedMap (fun _ ↦ M) (threeStageD p) (threeStageS p))
        (fastReducedMap p) := fun Z ↦ by
      change ⇑(mod2ReducedMap (fun _ ↦ M) (threeStageD p) (threeStageS p) Z) = fastReducedMap p ⇑Z
      rw [threeStage_mod2ReducedMap_eq_fastReducedMap p M hM_vec Z]
    exact (semiconj_iterate_of_semiconj h1 m) Y
  have hY_int : WithLp.toLp 2 Ystar ∈ interior mod.Ωq := by
    change WithLp.toLp 2 Ystar ∈ interior (posOrthant 3)
    rw [(isOpen_posOrthant 3).interior_eq]; exact hY_pos
  have hX_int : mod2DisaggMap (fun _ ↦ M) (threeStageD p) (threeStageS p)
      (WithLp.toLp 2 Ystar) ∈ interior mod.ΩN := by
    change mod2DisaggMap (fun _ ↦ M) (threeStageD p) (threeStageS p)
      (WithLp.toLp 2 Ystar) ∈ interior (posOrthant 6)
    rw [(isOpen_posOrthant 6).interior_eq]
    exact mod.hT2_maps (WithLp.toLp 2 Ystar) hY_pos
  exact mod.mod2_theorem1_1a_nhds hm hY_int (isDiscreteHyperbolicPt_of_equiv_fin3 hconj hY_hyp)
    (isDiscreteLocallyAsymptoticallyStable_of_equiv_fin3 hconj hY_las) hX_int hU_nhds

/-- End-to-end Theorem 1(2) instability transfer from `\eqref{mod41a}` to
`\eqref{mod41}`. -/
theorem threeStage_mod1_theorem1_2_exists_escape_and_not_stable (p : ThreeStageTwoPatchRates)
    (M : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ) (hM_prim : ∀ i, IsPrimitiveProbMatrix (M i))
    (hM_vec : ∀ i, perronProbVec (M i) = p.v i) {m : ℕ} (hm : 1 ≤ m)
    {Ystar : Fin 3 → ℝ} (hY_pos : ∀ i, 0 < Ystar i)
    (hY_hyp : Dynamics.IsDiscreteHyperbolicPt ((slowReducedMap p)^[m]) Ystar)
    (hY_unstab : ¬ Dynamics.IsDiscreteLyapunovStable ((slowReducedMap p)^[m]) Ystar) :
    let mod := threeStageMetapopulationModel p M hM_prim
    let Xstar := mod1DisaggMap (fun _ ↦ M) (threeStageD p) (WithLp.toLp 2 Ystar)
    (¬ Dynamics.IsDiscreteLyapunovStable ((mod1LimitMap (fun _ ↦ M) (threeStageD p))^[m]) Xstar) ∧
      ∃ δ₀ > 0, ∀ δ ∈ Set.Ioo (0 : ℝ) δ₀,
        ∃ X ∈ mod.ΩN, ‖X - Xstar‖ = δ ∧
          ∃ k_δ : ℕ, ∀ k ≥ k_δ,
            (mod1Map (fun _ ↦ M) (threeStageD p) k)^[m] X ∉ Metric.closedBall Xstar δ ∧
            ¬ Set.MapsTo ((mod1Map (fun _ ↦ M) (threeStageD p) k)^[m])
              (Metric.closedBall Xstar δ) (Metric.closedBall Xstar δ) := by
  let mod := threeStageMetapopulationModel p M hM_prim
  have hconj : ∀ Y : EuclideanSpace ℝ (Fin 3),
      ⇑((mod1ReducedMap (fun _ ↦ M) (threeStageD p))^[m] Y) = (slowReducedMap p)^[m] ⇑Y := by
    intro Y
    have h1 : Function.Semiconj (EuclideanSpace.equiv (Fin 3) ℝ)
        (mod1ReducedMap (fun _ ↦ M) (threeStageD p)) (slowReducedMap p) := fun Z ↦ by
      change ⇑(mod1ReducedMap (fun _ ↦ M) (threeStageD p) Z) = slowReducedMap p ⇑Z
      rw [threeStage_mod1ReducedMap_eq_slowReducedMap p M hM_vec Z]
    exact (semiconj_iterate_of_semiconj h1 m) Y
  have hY_int : WithLp.toLp 2 Ystar ∈ interior mod.Ωq := by
    change WithLp.toLp 2 Ystar ∈ interior (posOrthant 3)
    rw [(isOpen_posOrthant 3).interior_eq]; exact hY_pos
  have hX_int :
      mod1DisaggMap (fun _ ↦ M) (threeStageD p) (WithLp.toLp 2 Ystar) ∈ interior mod.ΩN := by
    change mod1DisaggMap (fun _ ↦ M) (threeStageD p) (WithLp.toLp 2 Ystar) ∈ interior (posOrthant 6)
    rw [(isOpen_posOrthant 6).interior_eq]
    exact mod.hT1_maps (WithLp.toLp 2 Ystar) hY_pos
  exact mod.mod1_theorem1_2_exists_escape_and_not_stable hm hY_int
    (isDiscreteHyperbolicPt_of_equiv_fin3 hconj hY_hyp)
    (not_isDiscreteLyapunovStable_of_equiv_fin3 hconj hY_unstab) hX_int

/-- End-to-end Theorem 1(2) instability transfer from `\eqref{mod42a}` to
`\eqref{mod42}`. -/
theorem threeStage_mod2_theorem1_2_exists_escape_and_not_stable (p : ThreeStageTwoPatchRates)
    (M : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ) (hM_prim : ∀ i, IsPrimitiveProbMatrix (M i))
    (hM_vec : ∀ i, perronProbVec (M i) = p.v i) {m : ℕ} (hm : 1 ≤ m)
    {Ystar : Fin 3 → ℝ} (hY_pos : ∀ i, 0 < Ystar i)
    (hY_hyp : Dynamics.IsDiscreteHyperbolicPt ((fastReducedMap p)^[m]) Ystar)
    (hY_unstab : ¬ Dynamics.IsDiscreteLyapunovStable ((fastReducedMap p)^[m]) Ystar) :
    let mod := threeStageMetapopulationModel p M hM_prim
    let Xstar := mod2DisaggMap (fun _ ↦ M) (threeStageD p) (threeStageS p) (WithLp.toLp 2 Ystar)
    (¬ Dynamics.IsDiscreteLyapunovStable
        ((mod2LimitMap (fun _ ↦ M) (threeStageD p) (threeStageS p))^[m]) Xstar) ∧
      ∃ δ₀ > 0, ∀ δ ∈ Set.Ioo (0 : ℝ) δ₀,
        ∃ X ∈ mod.ΩN, ‖X - Xstar‖ = δ ∧
          ∃ k_δ : ℕ, ∀ k ≥ k_δ,
            (mod2Map (fun _ ↦ M) (threeStageD p) (threeStageS p) k)^[m] X ∉
              Metric.closedBall Xstar δ ∧
            ¬ Set.MapsTo ((mod2Map (fun _ ↦ M) (threeStageD p) (threeStageS p) k)^[m])
              (Metric.closedBall Xstar δ) (Metric.closedBall Xstar δ) := by
  let mod := threeStageMetapopulationModel p M hM_prim
  have hconj : ∀ Y : EuclideanSpace ℝ (Fin 3),
      ⇑((mod2ReducedMap (fun _ ↦ M) (threeStageD p) (threeStageS p))^[m] Y) =
        (fastReducedMap p)^[m] ⇑Y := by
    intro Y
    have h1 : Function.Semiconj (EuclideanSpace.equiv (Fin 3) ℝ)
        (mod2ReducedMap (fun _ ↦ M) (threeStageD p) (threeStageS p))
        (fastReducedMap p) := fun Z ↦ by
      change ⇑(mod2ReducedMap (fun _ ↦ M) (threeStageD p) (threeStageS p) Z) = fastReducedMap p ⇑Z
      rw [threeStage_mod2ReducedMap_eq_fastReducedMap p M hM_vec Z]
    exact (semiconj_iterate_of_semiconj h1 m) Y
  have hY_int : WithLp.toLp 2 Ystar ∈ interior mod.Ωq := by
    change WithLp.toLp 2 Ystar ∈ interior (posOrthant 3)
    rw [(isOpen_posOrthant 3).interior_eq]; exact hY_pos
  have hX_int : mod2DisaggMap (fun _ ↦ M) (threeStageD p) (threeStageS p)
      (WithLp.toLp 2 Ystar) ∈ interior mod.ΩN := by
    change mod2DisaggMap (fun _ ↦ M) (threeStageD p) (threeStageS p)
      (WithLp.toLp 2 Ystar) ∈ interior (posOrthant 6)
    rw [(isOpen_posOrthant 6).interior_eq]
    exact mod.hT2_maps (WithLp.toLp 2 Ystar) hY_pos
  exact mod.mod2_theorem1_2_exists_escape_and_not_stable hm hY_int
    (isDiscreteHyperbolicPt_of_equiv_fin3 hconj hY_hyp)
    (not_isDiscreteLyapunovStable_of_equiv_fin3 hconj hY_unstab) hX_int

/-- Non-vacuity witness instantiating `threeStageMetapopulationModelCanonical` on Figure 10
(`fig10Rates`, `ADE2019.tex:1265-1290`), satisfying Hypotheses H1–H3 for both `\eqref{mod41}` and
`\eqref{mod42}`, exact reduction to `slowReducedMap`/`fastReducedMap`, and `1 < \tilde{R}_0` with
`0 < \tilde{a}_-`. -/
theorem fig10_metapopulation_witness :
    let mod := threeStageMetapopulationModelCanonical fig10Rates
    SatisfiesH1 mod.ΩN (mod1Map mod.M mod.d) (mod1LimitMap mod.M mod.d) ∧
      SatisfiesH3 mod.ΩN (mod1Map mod.M mod.d) (mod1LimitMap mod.M mod.d) ∧
      SatisfiesH1 mod.ΩN (mod2Map mod.M mod.d mod.s) (mod2LimitMap mod.M mod.d mod.s) ∧
      SatisfiesH3 mod.ΩN (mod2Map mod.M mod.d mod.s) (mod2LimitMap mod.M mod.d mod.s) ∧
      (∀ Y : EuclideanSpace ℝ (Fin 3),
        mod2ReducedMap mod.M mod.d mod.s Y = WithLp.toLp 2 (fastReducedMap fig10Rates ⇑Y)) ∧
      1 < fastR0 fig10Rates ∧ 0 < aTildeMinus fig10Rates := by
  let mod := threeStageMetapopulationModelCanonical fig10Rates
  obtain ⟨h1a, _, h3a⟩ := mod.mod1_satisfiesH1_H2_H3
  obtain ⟨h1b, _, h3b⟩ := mod.mod2_satisfiesH1_H2_H3
  exact ⟨h1a, h3a, h1b, h3b,
    fun Y ↦ threeStage_mod2ReducedMap_eq_fastReducedMap fig10Rates (twoPatchDispersal fig10Rates)
      (perronProbVec_twoPatchDispersal fig10Rates) Y,
    fig10_survival_and_synchrony.1, fig10_survival_and_synchrony.2⟩

end ThreeStageSpecialization

end Papers.arxiv_2402_04803

end

end
