/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleena Philip, Deepika Baweja, "A
   generalised mid summability in Banach spaces", arXiv:2405.16846,
   https://arxiv.org/abs/2405.16846. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Analysis.Normed.Module.ApproximationProperty.Basic
public import PaperLib.Analysis.Normed.Crossnorm
public import PaperLib.Analysis.Normed.UniformCrossnorm
public import PaperLib.Analysis.SequenceSpace.Basic
public import PaperLib.Analysis.SequenceSpace.BKSpace
public import PaperLib.Analysis.SequenceSpace.KoetheDual
public import PaperLib.Analysis.SequenceSpace.VectorSequenceCore
public import PaperLib.Analysis.SequenceSpace.VectorSequence
public import Papers.arxiv_2405_16846.MidSeqSpace
public import Papers.arxiv_2405_16846.AbsMidSumming

/-!
# The Tensor Norm $\gamma_\lambda^c$ and Duality with $\Pi_{\lambda^\times}^{\mathrm{mid}}$

Formalization of Section 5 (Definition of $\gamma_\lambda$ and $\gamma_\lambda^c$, Lemma 5.1,
Proposition 5.2, Proposition 5.3, and Theorem 5.4) of Aleena Philip and Deepika Baweja,
*"A generalised mid summability in Banach spaces"* (`arXiv:2405.16846v1`).

## Main declarations

* **Quasinorm $\gamma_\lambda$ and tensor seminorm $\gamma_\lambda^c$**:
  `Papers.arxiv_2405_16846.gammaLambdaCosts`,
  `Papers.arxiv_2405_16846.gammaLambda`,
  `Papers.arxiv_2405_16846.absConvHullUnitBallGammaLambda`,
  `Papers.arxiv_2405_16846.gammaLambdaMinkowskiGauge`,
  `Papers.arxiv_2405_16846.gammaLambdaCCosts`,
  `Papers.arxiv_2405_16846.gammaLambdaC`.
* **Lemma 5.1**:
  `Papers.arxiv_2405_16846.gammaLambdaMinkowskiGauge_eq_gammaLambdaC`,
  `Papers.arxiv_2405_16846.gammaLambdaC_le_gammaLambda`.
* **Proposition 5.2 (Reasonable crossnorm)**:
  `Papers.arxiv_2405_16846.isReasonableCrossnorm_gammaLambdaC`,
  `Papers.arxiv_2405_16846.gammaLambdaC_tmul`,
  `Papers.arxiv_2405_16846.gammaLambdaC_eq_zero_iff`.
* **Proposition 5.3 (Uniform and finitely generated tensor norm)**:
  `Papers.arxiv_2405_16846.gammaLambdaC_map_le`,
  `Papers.arxiv_2405_16846.instIsUniformCrossnormGammaLambdaC`,
  `Papers.arxiv_2405_16846.gammaLambdaC_le_sInf_finDim`,
  `Papers.arxiv_2405_16846.hasMetricApproximationProperty_of_isAKSpace`,
  `Papers.arxiv_2405_16846.gammaLambdaC_eq_sInf_finDim`,
  `Papers.arxiv_2405_16846.gammaLambdaC_eq_sInf_finDim_of_finiteDimensional`,
  `Papers.arxiv_2405_16846.gammaLambdaC_eq_sInf_finDim_of_isAKSpace`.
* **Theorem 5.4 (Isometric duality $(X \hat{\otimes}_{\gamma_\lambda^c} Y)^* \simeq
  \Pi_{\lambda^\times}^{\mathrm{mid}}(Y, X^*)$)**:
  `Papers.arxiv_2405_16846.absMidDualFunctional`,
  `Papers.arxiv_2405_16846.absMidDualFunctional_tmul`,
  `Papers.arxiv_2405_16846.opOfTensorDual`,
  `Papers.arxiv_2405_16846.absMidSummingEquivTensorDual`.

## Source correspondence

* Section 5, Definition of $\gamma_\lambda$ and $\gamma_\lambda^c$:
  `gammaLambdaCosts`, `gammaLambda`, `absConvHullUnitBallGammaLambda`,
  `gammaLambdaMinkowskiGauge`, `gammaLambdaCCosts`, `gammaLambdaC`.
* Section 5, Lemma 5.1: `gammaLambdaMinkowskiGauge_eq_gammaLambdaC`,
  `gammaLambdaC_le_gammaLambda`.
* Section 5, Proposition 5.2: `isReasonableCrossnorm_gammaLambdaC`, `gammaLambdaC_tmul`,
  `gammaLambdaC_eq_zero_iff`.
* Section 5, Proposition 5.3: `gammaLambdaC_map_le`, `instIsUniformCrossnormGammaLambdaC`,
  `gammaLambdaC_le_sInf_finDim`, `gammaLambdaC_eq_sInf_finDim`,
  `gammaLambdaC_eq_sInf_finDim_of_finiteDimensional`, `gammaLambdaC_eq_sInf_finDim_of_isAKSpace`.
* Section 5, Theorem 5.4:
  `absMidDualFunctional`, `absMidDualFunctional_tmul`, `opOfTensorDual`,
  `absMidSummingEquivTensorDual`.

## Formalization Notes

* In Proposition 5.3, the paper remarks that finite generation of $\gamma_\lambda^c$ follows
  immediately from finite decompositions $u = \sum_{i=1}^n \sum_{j=1}^m x_{ij} \otimes y_{ij}$,
  without accounting for the dependence of $\|(y_{ij})_j\|_{\lambda^\times}^{\mathrm{mid}}$ on
  the ambient space $Y$ when extending operators from $N \subset Y$ to $Y$. We prove the
  lower bound `gammaLambdaC_le_sInf_finDim` for arbitrary Banach spaces $X, Y$ and the exact
  finite-dimensional infimum identity `gammaLambdaC_eq_sInf_finDim` whenever `Y` satisfies
  `TauCeti.HasMetricApproximationProperty 𝕜 Y` (including all finite-dimensional spaces and all
  AK-BK spaces with monotone sequence norm, allowing arbitrary Banach spaces `X`).
-/

public section

open Filter Function SequenceSpace TauCeti TensorProduct Topology
open scoped ENNReal TensorProduct

namespace Papers.arxiv_2405_16846

/-! ### Section 1: Definitions of $\gamma_\lambda$ and $\gamma_\lambda^c$ and Lemma 5.1 -/

section GammaLambdaDefs

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  (ι : E →ₗ[𝕜] (ℕ → 𝕜)) [Fact (IsBKSpace ι)] [Fact (IsNormalSeqSpace ι)]
  [Fact (IsMonotoneSeqNorm ι)] [Fact (HasFinSpanSeq ι)]
  {X Y : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]

/-- Representation costs `‖(x_i)‖_λ^s * ‖(y_i)‖_{λ^×}^{mid}` over finite decompositions
`u = ∑ i, x_i ⊗ₜ y_i` in `X ⊗[𝕜] Y`. -/
def gammaLambdaCosts (u : X ⊗[𝕜] Y) : Set ℝ :=
  {c : ℝ | ∃ (n : ℕ) (x : Fin n → X) (y : Fin n → Y),
    ∑ i, x i ⊗ₜ[𝕜] y i = u ∧
      ‖StrongSeqSpace.ofFin ι x‖ * ‖MidSeqSpace.ofFin (ι := koetheDualToSeqLM ι) y‖ = c}

omit [CompleteSpace X] in
private lemma gammaLambdaCosts_nonempty (u : X ⊗[𝕜] Y) : (gammaLambdaCosts ι u).Nonempty := by
  obtain ⟨n, x, y, hu⟩ := _root_.TensorProduct.exists_sum_tmul_eq u
  exact ⟨_, n, x, y, hu.symm, rfl⟩

omit [CompleteSpace X] in
private lemma gammaLambdaCosts_bddBelow (u : X ⊗[𝕜] Y) : BddBelow (gammaLambdaCosts ι u) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨n, x, y, -, rfl⟩
  exact mul_nonneg (norm_nonneg _) (norm_nonneg _)

/-- The quasinorm $\gamma_\lambda(u) = \inf \{ \|(x_i)\|_{\lambda}^s
\|(y_i)\|_{\lambda^\times}^{\mathrm{mid}} : u = \sum_{i=1}^n x_i \otimes y_i \}$ on `X ⊗[𝕜] Y`. -/
noncomputable def gammaLambda (u : X ⊗[𝕜] Y) : ℝ :=
  sInf (gammaLambdaCosts ι u)

omit [CompleteSpace X] in
theorem gammaLambda_nonneg (u : X ⊗[𝕜] Y) : 0 ≤ gammaLambda ι u :=
  Real.sInf_nonneg <| by rintro _ ⟨_, _, _, -, rfl⟩; positivity

omit [CompleteSpace X] in
theorem gammaLambda_le_of_sum_tmul {n : ℕ} (x : Fin n → X) (y : Fin n → Y) :
    gammaLambda ι (∑ i, x i ⊗ₜ[𝕜] y i) ≤
      ‖StrongSeqSpace.ofFin ι x‖ * ‖MidSeqSpace.ofFin (ι := koetheDualToSeqLM ι) y‖ :=
  csInf_le (gammaLambdaCosts_bddBelow ι _) ⟨n, x, y, rfl, rfl⟩

omit [CompleteSpace X] in
theorem exists_sum_tmul_of_gammaLambda_lt {u : X ⊗[𝕜] Y} {c : ℝ}
    (h : gammaLambda ι u < c) :
    ∃ (n : ℕ) (x : Fin n → X) (y : Fin n → Y),
      ∑ i, x i ⊗ₜ[𝕜] y i = u ∧
        ‖StrongSeqSpace.ofFin ι x‖ * ‖MidSeqSpace.ofFin (ι := koetheDualToSeqLM ι) y‖ < c := by
  obtain ⟨_, ⟨n, x, y, hu, rfl⟩, hc⟩ := exists_lt_of_csInf_lt (gammaLambdaCosts_nonempty ι u) h
  exact ⟨n, x, y, hu, hc⟩

omit [CompleteSpace X] in
private lemma gammaLambda_zero_le : gammaLambda ι (0 : X ⊗[𝕜] Y) ≤ 0 := by
  have h0 : (0 : X ⊗[𝕜] Y) = ∑ j : Fin 0, (Fin.elim0 j : X) ⊗ₜ[𝕜] (Fin.elim0 j : Y) := by simp
  have hzero : StrongSeqSpace.ofFin ι (fun j : Fin 0 ↦ (Fin.elim0 j : X)) = 0 := by
    ext k; simp [StrongSeqSpace.ofFin_toSeq]
  rw [h0]
  exact (gammaLambda_le_of_sum_tmul ι _ _).trans_eq (by rw [hzero, norm_zero, zero_mul])

/-- The absolute convex hull $\mathrm{abs}(B_{X \otimes_{\gamma_\lambda} Y})$ of the closed unit
ball $\{ u \in X \otimes Y : \gamma_\lambda(u) \le 1 \}$. -/
def absConvHullUnitBallGammaLambda : Set (X ⊗[𝕜] Y) :=
  {u : X ⊗[𝕜] Y | ∃ (m : ℕ) (a : Fin m → 𝕜) (w : Fin m → X ⊗[𝕜] Y),
    (∑ i, ‖a i‖) ≤ 1 ∧ (∀ i, gammaLambda ι (w i) ≤ 1) ∧ ∑ i, a i • w i = u}

/-- The Minkowski functional of $\mathrm{abs}(B_{X \otimes_{\gamma_\lambda} Y})$. -/
noncomputable def gammaLambdaMinkowskiGauge (u : X ⊗[𝕜] Y) : ℝ :=
  sInf {r : ℝ | 0 < r ∧ ∃ (m : ℕ) (a : Fin m → 𝕜) (w : Fin m → X ⊗[𝕜] Y),
    (∑ i, ‖a i‖) ≤ r ∧ (∀ i, gammaLambda ι (w i) ≤ 1) ∧ ∑ i, a i • w i = u}

/-- Double-sum representation costs `∑ i, ‖(x_{ij})_j‖_λ^s * ‖(y_{ij})_j‖_{λ^×}^{mid}` over
finite double decompositions `u = ∑ i, ∑ j, x_{ij} ⊗ₜ y_{ij}`. -/
def gammaLambdaCCosts (u : X ⊗[𝕜] Y) : Set ℝ :=
  {c : ℝ | ∃ (n m : ℕ) (x : Fin n → Fin m → X) (y : Fin n → Fin m → Y),
    (∑ i, ∑ j, x i j ⊗ₜ[𝕜] y i j = u) ∧
      (∑ i, ‖StrongSeqSpace.ofFin ι (x i)‖ *
        ‖MidSeqSpace.ofFin (ι := koetheDualToSeqLM ι) (y i)‖ = c)}

omit [CompleteSpace X] in
private lemma gammaLambdaCCosts_nonempty (u : X ⊗[𝕜] Y) : (gammaLambdaCCosts ι u).Nonempty := by
  obtain ⟨m, x, y, hu⟩ := _root_.TensorProduct.exists_sum_tmul_eq u
  refine ⟨_, 1, m, fun _ ↦ x, fun _ ↦ y, ?_, rfl⟩
  simpa using hu.symm

omit [CompleteSpace X] in
private lemma gammaLambdaCCosts_bddBelow (u : X ⊗[𝕜] Y) : BddBelow (gammaLambdaCCosts ι u) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨n, m, x, y, -, rfl⟩
  exact Finset.sum_nonneg fun _ _ ↦ by positivity

omit [CompleteSpace X] in
private lemma sInf_gammaLambdaCCosts_le {n m : ℕ}
    (x : Fin n → Fin m → X) (y : Fin n → Fin m → Y) :
    sInf (gammaLambdaCCosts ι (∑ i, ∑ j, x i j ⊗ₜ[𝕜] y i j)) ≤
      ∑ i, ‖StrongSeqSpace.ofFin ι (x i)‖ *
        ‖MidSeqSpace.ofFin (ι := koetheDualToSeqLM ι) (y i)‖ :=
  csInf_le (gammaLambdaCCosts_bddBelow ι _) ⟨n, m, x, y, rfl, rfl⟩

omit [CompleteSpace E] [CompleteSpace X] in
private lemma norm_ofFin_strongSeq_pad {m m' : ℕ} (hm : m ≤ m') (v : Fin m → X) :
    ‖StrongSeqSpace.ofFin ι (fun j : Fin m' ↦ if hj : j.1 < m then v ⟨j.1, hj⟩ else 0)‖ =
      ‖StrongSeqSpace.ofFin ι v‖ := by
  congr 1; ext k; simp only [StrongSeqSpace.ofFin_toSeq]; split_ifs <;> first | rfl | omega

omit [Fact (IsNormalSeqSpace ι)] [Fact (IsMonotoneSeqNorm ι)] in
private lemma norm_ofFin_midSeq_pad {m m' : ℕ} (hm : m ≤ m') (v : Fin m → Y) :
    ‖MidSeqSpace.ofFin (ι := koetheDualToSeqLM ι)
      (fun j : Fin m' ↦ if hj : j.1 < m then v ⟨j.1, hj⟩ else 0)‖ =
      ‖MidSeqSpace.ofFin (ι := koetheDualToSeqLM ι) v‖ := by
  congr 1; ext k; simp only [MidSeqSpace.ofFin_toSeq]; split_ifs <;> first | rfl | omega

omit [CompleteSpace X] in
private lemma sInf_gammaLambdaCCosts_zero :
    sInf (gammaLambdaCCosts ι (0 : X ⊗[𝕜] Y)) = 0 := by
  refine le_antisymm ?_
    (Real.sInf_nonneg <| by
      rintro _ ⟨_, _, _, _, -, rfl⟩; exact Finset.sum_nonneg fun _ _ ↦ by positivity)
  simpa using sInf_gammaLambdaCCosts_le ι
    (fun _ _ : Fin 0 ↦ (0 : X)) (fun _ _ : Fin 0 ↦ (0 : Y))

omit [CompleteSpace E] [CompleteSpace X] [CompleteSpace Y] in
private lemma sum_tmul_pad {m m' : ℕ} (hm : m ≤ m') (x : Fin m → X) (y : Fin m → Y) :
    (∑ j : Fin m', (if hj : j.1 < m then x ⟨j.1, hj⟩ else 0) ⊗ₜ[𝕜]
        (if hj : j.1 < m then y ⟨j.1, hj⟩ else 0)) =
      ∑ j : Fin m, x j ⊗ₜ[𝕜] y j := by
  rw [← Finset.sum_subset (s₁ := Finset.univ.filter fun j : Fin m' ↦ j.1 < m)
    (Finset.subset_univ _)]
  · refine Finset.sum_bij (fun j hj ↦ ⟨j.1, (Finset.mem_filter.1 hj).2⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun a _ b _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun j _ ↦ ⟨⟨j.1, lt_of_lt_of_le j.2 hm⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
      fun j hj ↦ by simp [(Finset.mem_filter.1 hj).2]
  · intro j _ hj; have hj' : ¬ j.1 < m := by simpa using hj
    rw [dite_eq_right hj', _root_.TensorProduct.zero_tmul]

omit [CompleteSpace X] in
private lemma sInf_gammaLambdaCCosts_add_le (u v : X ⊗[𝕜] Y) :
    sInf (gammaLambdaCCosts ι (u + v)) ≤
      sInf (gammaLambdaCCosts ι u) + sInf (gammaLambdaCCosts ι v) := by
  rw [← sub_le_iff_le_add]
  refine le_csInf (gammaLambdaCCosts_nonempty ι u) ?_
  rintro _ ⟨n₁, m₁, x₁, y₁, rfl, rfl⟩
  rw [sub_le_comm]
  refine le_csInf (gammaLambdaCCosts_nonempty ι v) ?_
  rintro _ ⟨n₂, m₂, x₂, y₂, rfl, rfl⟩
  rw [sub_le_iff_le_add']
  let m := max m₁ m₂
  let x₁' : Fin n₁ → Fin m → X := fun i j ↦ if hj : j.1 < m₁ then x₁ i ⟨j.1, hj⟩ else 0
  let y₁' : Fin n₁ → Fin m → Y := fun i j ↦ if hj : j.1 < m₁ then y₁ i ⟨j.1, hj⟩ else 0
  let x₂' : Fin n₂ → Fin m → X := fun i j ↦ if hj : j.1 < m₂ then x₂ i ⟨j.1, hj⟩ else 0
  let y₂' : Fin n₂ → Fin m → Y := fun i j ↦ if hj : j.1 < m₂ then y₂ i ⟨j.1, hj⟩ else 0
  have hkey := sInf_gammaLambdaCCosts_le ι (Fin.append x₁' x₂') (Fin.append y₁' y₂')
  rw [Fin.sum_univ_add, Fin.sum_univ_add] at hkey
  have hL : (∑ i : Fin n₁, ∑ j : Fin m, Fin.append x₁' x₂' (Fin.castAdd n₂ i) j ⊗ₜ[𝕜]
      Fin.append y₁' y₂' (Fin.castAdd n₂ i) j) = ∑ i, ∑ j, x₁ i j ⊗ₜ[𝕜] y₁ i j :=
    Finset.sum_congr rfl fun i _ ↦ by
      simpa only [Fin.append_left] using sum_tmul_pad (le_max_left m₁ m₂) (x₁ i) (y₁ i)
  have hR : (∑ i : Fin n₂, ∑ j : Fin m, Fin.append x₁' x₂' (Fin.natAdd n₁ i) j ⊗ₜ[𝕜]
      Fin.append y₁' y₂' (Fin.natAdd n₁ i) j) = ∑ i, ∑ j, x₂ i j ⊗ₜ[𝕜] y₂ i j :=
    Finset.sum_congr rfl fun i _ ↦ by
      simpa only [Fin.append_right] using sum_tmul_pad (le_max_right m₁ m₂) (x₂ i) (y₂ i)
  rw [hL, hR] at hkey
  refine hkey.trans_eq ?_
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Fin.append_left]
    rw [norm_ofFin_strongSeq_pad ι (le_max_left m₁ m₂),
      norm_ofFin_midSeq_pad ι (le_max_left m₁ m₂)]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Fin.append_right]
    rw [norm_ofFin_strongSeq_pad ι (le_max_right m₁ m₂),
      norm_ofFin_midSeq_pad ι (le_max_right m₁ m₂)]

omit [CompleteSpace X] in
private lemma sInf_gammaLambdaCCosts_smul_le (a : 𝕜) (u : X ⊗[𝕜] Y) :
    sInf (gammaLambdaCCosts ι (a • u)) ≤ ‖a‖ * sInf (gammaLambdaCCosts ι u) := by
  rw [← smul_eq_mul, ← Real.sInf_smul_of_nonneg (norm_nonneg a)]
  refine csInf_le_csInf (gammaLambdaCCosts_bddBelow ι _)
    ((gammaLambdaCCosts_nonempty ι u).smul_set) ?_
  rintro _ ⟨_, ⟨n, m, x, y, rfl, rfl⟩, rfl⟩
  refine ⟨n, m, fun i j ↦ a • x i j, y, ?_, ?_⟩
  · simp [Finset.smul_sum, _root_.TensorProduct.smul_tmul']
  · simp only [smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsmul : StrongSeqSpace.ofFin ι (fun j ↦ a • x i j) = a • StrongSeqSpace.ofFin ι (x i) := by
      ext k; simp only [StrongSeqSpace.ofFin_toSeq, StrongSeqSpace.toSeq_smul, Pi.smul_apply]
      split_ifs <;> simp
    rw [hsmul, norm_smul, mul_assoc]

include ι in
variable (X Y) in
/-- The tensor seminorm $\gamma_\lambda^c$ on `X ⊗[𝕜] Y`, defined as the infimum of
$\sum_{i=1}^n \|(x_{ij})_j\|_{\lambda}^s \|(y_{ij})_j\|_{\lambda^\times}^{\mathrm{mid}}$ over
finite decompositions $u = \sum_{i=1}^n \sum_{j=1}^m x_{ij} \otimes y_{ij}$. -/
noncomputable def gammaLambdaC : Seminorm 𝕜 (X ⊗[𝕜] Y) :=
  .ofSMulLE (fun u ↦ sInf (gammaLambdaCCosts ι u))
    (sInf_gammaLambdaCCosts_zero ι)
    (sInf_gammaLambdaCCosts_add_le ι)
    (sInf_gammaLambdaCCosts_smul_le ι)

omit [CompleteSpace X] in
private theorem gammaLambdaC_eq_sInf (u : X ⊗[𝕜] Y) :
    gammaLambdaC ι X Y u = sInf (gammaLambdaCCosts ι u) := rfl

omit [CompleteSpace X] in
theorem gammaLambdaC_le_of_sum_sum_tmul {n m : ℕ}
    (x : Fin n → Fin m → X) (y : Fin n → Fin m → Y) :
    gammaLambdaC ι X Y (∑ i, ∑ j, x i j ⊗ₜ[𝕜] y i j) ≤
      ∑ i, ‖StrongSeqSpace.ofFin ι (x i)‖ *
        ‖MidSeqSpace.ofFin (ι := koetheDualToSeqLM ι) (y i)‖ := by
  rw [gammaLambdaC_eq_sInf]
  exact sInf_gammaLambdaCCosts_le ι x y

omit [CompleteSpace X] in
theorem exists_sum_sum_tmul_of_gammaLambdaC_lt {u : X ⊗[𝕜] Y} {c : ℝ}
    (h : gammaLambdaC ι X Y u < c) :
    ∃ (n m : ℕ) (x : Fin n → Fin m → X) (y : Fin n → Fin m → Y),
      (∑ i, ∑ j, x i j ⊗ₜ[𝕜] y i j = u) ∧
        (∑ i, ‖StrongSeqSpace.ofFin ι (x i)‖ *
          ‖MidSeqSpace.ofFin (ι := koetheDualToSeqLM ι) (y i)‖ < c) := by
  rw [gammaLambdaC_eq_sInf] at h
  obtain ⟨_, ⟨n, m, x, y, hu, rfl⟩, hc⟩ :=
    exists_lt_of_csInf_lt (gammaLambdaCCosts_nonempty ι u) h
  exact ⟨n, m, x, y, hu, hc⟩

omit [CompleteSpace E] [CompleteSpace X] in
private lemma ofFin_strongSeq_eq_zero_of_norm_eq_zero {m : ℕ} {v : Fin m → X}
    (hv : ‖StrongSeqSpace.ofFin ι v‖ = 0) (j : Fin m) : v j = 0 := by
  rw [norm_eq_zero] at hv
  have h := congrFun (congrArg StrongSeqSpace.toSeq hv) j.1
  simpa only [StrongSeqSpace.ofFin_toSeq, j.2, ↓reduceDIte, StrongSeqSpace.toSeq_zero,
    Pi.zero_apply] using h

omit [Fact (IsNormalSeqSpace ι)] [Fact (IsMonotoneSeqNorm ι)] in
private lemma ofFin_midSeq_eq_zero_of_norm_eq_zero {m : ℕ} {v : Fin m → Y}
    (hv : ‖MidSeqSpace.ofFin (ι := koetheDualToSeqLM ι) v‖ = 0) (j : Fin m) : v j = 0 := by
  rw [norm_eq_zero] at hv
  have h := congrFun (congrArg MidSeqSpace.toSeq hv) j.1
  simpa only [MidSeqSpace.ofFin_toSeq, j.2, ↓reduceDIte, MidSeqSpace.toSeq_zero,
    Pi.zero_apply] using h

omit [CompleteSpace X] in
/-- **Lemma 5.1 (Part 1)**: The Minkowski functional of
$\mathrm{abs}(B_{X \otimes_{\gamma_\lambda} Y})$ coincides with $\gamma_\lambda^c$. -/
theorem gammaLambdaMinkowskiGauge_eq_gammaLambdaC (u : X ⊗[𝕜] Y) :
    gammaLambdaMinkowskiGauge ι u = gammaLambdaC ι X Y u := by
  let S := {r : ℝ | 0 < r ∧ ∃ (m : ℕ) (a : Fin m → 𝕜) (w : Fin m → X ⊗[𝕜] Y),
    (∑ i, ‖a i‖) ≤ r ∧ (∀ i, gammaLambda ι (w i) ≤ 1) ∧ ∑ i, a i • w i = u}
  have hS_bdd : BddBelow S := ⟨0, fun _ hr ↦ hr.1.le⟩
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨n, m, x, y, hu, hcost⟩ :=
      exists_sum_sum_tmul_of_gammaLambdaC_lt ι
        (lt_add_of_pos_right (gammaLambdaC ι X Y u) (half_pos hε))
    let A : Fin n → ℝ := fun i ↦ ‖StrongSeqSpace.ofFin ι (x i)‖
    let B : Fin n → ℝ := fun i ↦ ‖MidSeqSpace.ofFin (ι := koetheDualToSeqLM ι) (y i)‖
    let a : Fin n → 𝕜 := fun i ↦ ((A i * B i : ℝ) : 𝕜)
    let w : Fin n → X ⊗[𝕜] Y := fun i ↦
      if hAi : A i = 0 then 0 else if hBi : B i = 0 then 0 else
        ∑ j : Fin m, ((((A i)⁻¹ : ℝ) : 𝕜) • x i j) ⊗ₜ[𝕜] ((((B i)⁻¹ : ℝ) : 𝕜) • y i j)
    have ha_norm (i : Fin n) : ‖a i‖ = A i * B i :=
      (RCLike.norm_ofReal _).trans (abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
    have hw_le (i : Fin n) : gammaLambda ι (w i) ≤ 1 := by
      dsimp only [w]
      split_ifs with hAi hBi
      · exact (gammaLambda_zero_le ι).trans zero_le_one
      · exact (gammaLambda_zero_le ι).trans zero_le_one
      · refine (gammaLambda_le_of_sum_tmul ι
          (fun j ↦ (((A i)⁻¹ : ℝ) : 𝕜) • x i j)
          (fun j ↦ (((B i)⁻¹ : ℝ) : 𝕜) • y i j)).trans_eq ?_
        have hx_smul : StrongSeqSpace.ofFin ι (fun j ↦ (((A i)⁻¹ : ℝ) : 𝕜) • x i j) =
            (((A i)⁻¹ : ℝ) : 𝕜) • StrongSeqSpace.ofFin ι (x i) := by
          ext k; simp only [StrongSeqSpace.ofFin_toSeq, StrongSeqSpace.toSeq_smul, Pi.smul_apply]
          split_ifs <;> simp
        have hy_smul : MidSeqSpace.ofFin (ι := koetheDualToSeqLM ι)
            (fun j ↦ (((B i)⁻¹ : ℝ) : 𝕜) • y i j) =
            (((B i)⁻¹ : ℝ) : 𝕜) • MidSeqSpace.ofFin (ι := koetheDualToSeqLM ι) (y i) := by
          ext k; simp only [MidSeqSpace.ofFin_toSeq, MidSeqSpace.toSeq_smul, Pi.smul_apply]
          split_ifs <;> simp
        rw [hx_smul, hy_smul, norm_smul, norm_smul, RCLike.norm_ofReal, RCLike.norm_ofReal,
          abs_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
          abs_of_nonneg (inv_nonneg.2 (norm_nonneg _))]
        change (A i)⁻¹ * A i * ((B i)⁻¹ * B i) = 1
        rw [inv_mul_cancel₀ hAi, inv_mul_cancel₀ hBi, mul_one]
    have hsum_aw : (∑ i : Fin n, a i • w i) = u := by
      rw [← hu]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [w]
      split_ifs with hAi hBi
      · simp only [smul_zero]
        exact (Finset.sum_eq_zero fun j _ ↦ by
          rw [ofFin_strongSeq_eq_zero_of_norm_eq_zero ι hAi j, _root_.TensorProduct.zero_tmul]).symm
      · simp only [smul_zero]
        exact (Finset.sum_eq_zero fun j _ ↦ by
          rw [ofFin_midSeq_eq_zero_of_norm_eq_zero ι hBi j, _root_.TensorProduct.tmul_zero]).symm
      · rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [a, _root_.TensorProduct.smul_tmul', _root_.TensorProduct.tmul_smul, smul_smul,
          ← RCLike.ofReal_mul]
        have h1 : A i * B i * ((B i)⁻¹ * (A i)⁻¹) = 1 := by
          calc A i * B i * ((B i)⁻¹ * (A i)⁻¹)
              = (A i * (A i)⁻¹) * (B i * (B i)⁻¹) := by ring
            _ = 1 := by rw [mul_inv_cancel₀ hAi, mul_inv_cancel₀ hBi, mul_one]
        rw [h1, RCLike.ofReal_one, one_smul]
    have hr_pos : 0 < (∑ i : Fin n, A i * B i) + ε / 2 :=
      add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ by positivity) (half_pos hε)
    have hmem : (∑ i : Fin n, A i * B i) + ε / 2 ∈ S :=
      ⟨hr_pos, n, a, w, by simp only [ha_norm]; linarith, hw_le, hsum_aw⟩
    exact (csInf_le hS_bdd hmem).trans (by linarith)
  · have hS_ne : S.Nonempty := by
      obtain ⟨m, x, y, hu⟩ := _root_.TensorProduct.exists_sum_tmul_eq u
      let C := ‖StrongSeqSpace.ofFin ι x‖ * ‖MidSeqSpace.ofFin (ι := koetheDualToSeqLM ι) y‖ + 1
      have hC_pos : 0 < C := by positivity
      refine ⟨C, hC_pos, 1, fun _ ↦ (C : 𝕜), fun _ ↦ ((C⁻¹ : ℝ) : 𝕜) • u, ?_, ?_, ?_⟩
      · simp [abs_of_nonneg hC_pos.le]
      · intro _
        have hdecomp : ((C⁻¹ : ℝ) : 𝕜) • u =
            ∑ j : Fin m, (((C⁻¹ : ℝ) : 𝕜) • x j) ⊗ₜ[𝕜] y j := by
          rw [hu, Finset.smul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [_root_.TensorProduct.smul_tmul']
        rw [hdecomp]
        refine (gammaLambda_le_of_sum_tmul ι _ _).trans ?_
        have hx_smul : StrongSeqSpace.ofFin ι (fun j ↦ ((C⁻¹ : ℝ) : 𝕜) • x j) =
            ((C⁻¹ : ℝ) : 𝕜) • StrongSeqSpace.ofFin ι x := by
          ext k; simp only [StrongSeqSpace.ofFin_toSeq, StrongSeqSpace.toSeq_smul, Pi.smul_apply]
          split_ifs <;> simp
        rw [hx_smul, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.2 hC_pos.le),
          mul_assoc]
        calc C⁻¹ * (‖StrongSeqSpace.ofFin ι x‖ * ‖MidSeqSpace.ofFin (ι := koetheDualToSeqLM ι) y‖)
            ≤ C⁻¹ * C := mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.2 hC_pos.le)
          _ = 1 := inv_mul_cancel₀ hC_pos.ne'
      · simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, smul_smul,
          ← map_mul, mul_inv_cancel₀ hC_pos.ne', map_one, one_smul]
    refine le_csInf hS_ne ?_
    rintro r ⟨hr_pos, n, a, w, ha_le, hw_le, rfl⟩
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · simp only [Finset.univ_eq_empty, Finset.sum_empty, map_zero]
      linarith
    · have hn_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn_pos
      have hex (i : Fin n) : ∃ (m_i : ℕ) (x_i : Fin m_i → X) (y_i : Fin m_i → Y),
          (∑ j, x_i j ⊗ₜ[𝕜] y_i j = w i) ∧
            ‖StrongSeqSpace.ofFin ι x_i‖ * ‖MidSeqSpace.ofFin (ι := koetheDualToSeqLM ι) y_i‖ <
              1 + ε / ((n : ℝ) * (‖a i‖ + 1)) := by
        refine exists_sum_tmul_of_gammaLambda_lt ι ?_
        have hpos : 0 < ε / ((n : ℝ) * (‖a i‖ + 1)) := by positivity
        linarith [hw_le i]
      choose m_i x_i y_i hw_eq hw_cost using hex
      let m := Finset.univ.sup m_i
      let X_mat : Fin n → Fin m → X := fun i j ↦
        a i • if hj : j.1 < m_i i then x_i i ⟨j.1, hj⟩ else 0
      let Y_mat : Fin n → Fin m → Y := fun i j ↦
        if hj : j.1 < m_i i then y_i i ⟨j.1, hj⟩ else 0
      have hmat_sum : (∑ i : Fin n, ∑ j : Fin m, X_mat i j ⊗ₜ[𝕜] Y_mat i j) =
          ∑ i : Fin n, a i • w i :=
        Finset.sum_congr rfl fun i _ ↦ by
          have hrow : (∑ j : Fin m, X_mat i j ⊗ₜ[𝕜] Y_mat i j) =
              a i • ∑ j : Fin m, (if hj : j.1 < m_i i then x_i i ⟨j.1, hj⟩ else 0) ⊗ₜ[𝕜]
                Y_mat i j := by
            rw [Finset.smul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by
              dsimp only [X_mat]; rw [_root_.TensorProduct.smul_tmul']
          rw [hrow, sum_tmul_pad (Finset.le_sup (Finset.mem_univ i)) (x_i i) (y_i i), hw_eq i]
      have hX_norm (i : Fin n) :
          ‖StrongSeqSpace.ofFin ι (X_mat i)‖ = ‖a i‖ * ‖StrongSeqSpace.ofFin ι (x_i i)‖ := by
        have heq : StrongSeqSpace.ofFin ι (X_mat i) =
            a i • StrongSeqSpace.ofFin ι (fun j : Fin m ↦
              if hj : j.1 < m_i i then x_i i ⟨j.1, hj⟩ else 0) := by
          ext k; simp only [StrongSeqSpace.ofFin_toSeq, StrongSeqSpace.toSeq_smul, Pi.smul_apply,
            X_mat]
          split_ifs <;> simp
        rw [heq, norm_smul,
          norm_ofFin_strongSeq_pad ι (Finset.le_sup (Finset.mem_univ i)) (x_i i)]
      have hY_norm (i : Fin n) :
          ‖MidSeqSpace.ofFin (ι := koetheDualToSeqLM ι) (Y_mat i)‖ =
            ‖MidSeqSpace.ofFin (ι := koetheDualToSeqLM ι) (y_i i)‖ :=
        norm_ofFin_midSeq_pad ι (Finset.le_sup (Finset.mem_univ i)) (y_i i)
      calc gammaLambdaC ι X Y (∑ i : Fin n, a i • w i)
          ≤ ∑ i : Fin n, ‖StrongSeqSpace.ofFin ι (X_mat i)‖ *
              ‖MidSeqSpace.ofFin (ι := koetheDualToSeqLM ι) (Y_mat i)‖ := by
              rw [← hmat_sum]; exact gammaLambdaC_le_of_sum_sum_tmul ι X_mat Y_mat
        _ = ∑ i : Fin n, ‖a i‖ *
              (‖StrongSeqSpace.ofFin ι (x_i i)‖ *
                ‖MidSeqSpace.ofFin (ι := koetheDualToSeqLM ι) (y_i i)‖) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [hX_norm i, hY_norm i, mul_assoc]
        _ ≤ ∑ i : Fin n, ‖a i‖ * (1 + ε / ((n : ℝ) * (‖a i‖ + 1))) :=
              Finset.sum_le_sum fun i _ ↦
                mul_le_mul_of_nonneg_left (hw_cost i).le (norm_nonneg _)
        _ ≤ ∑ i : Fin n, (‖a i‖ + ε / (n : ℝ)) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              rw [mul_add, mul_one]
              gcongr
              have hdiv : ‖a i‖ * (ε / ((n : ℝ) * (‖a i‖ + 1))) =
                  (ε / (n : ℝ)) * (‖a i‖ / (‖a i‖ + 1)) := by field_simp
              rw [hdiv]
              have hfrac : ‖a i‖ / (‖a i‖ + 1) ≤ 1 := by
                rw [div_le_one (by positivity)]; linarith
              exact mul_le_of_le_one_right (by positivity) hfrac
        _ = (∑ i : Fin n, ‖a i‖) + ε := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul, mul_div_cancel₀ _ hn_real.ne']
        _ ≤ r + ε := by linarith

omit [CompleteSpace X] in
/-- **Lemma 5.1 (Part 2)**: $\gamma_\lambda^c(u) \le \gamma_\lambda(u)$ for every
`u : X ⊗[𝕜] Y`. -/
theorem gammaLambdaC_le_gammaLambda (u : X ⊗[𝕜] Y) :
    gammaLambdaC ι X Y u ≤ gammaLambda ι u := by
  refine le_csInf (gammaLambdaCosts_nonempty ι u) ?_
  rintro _ ⟨m, x, y, rfl, rfl⟩
  have h := gammaLambdaC_le_of_sum_sum_tmul ι (fun _ : Fin 1 ↦ x) (fun _ : Fin 1 ↦ y)
  simpa using h

end GammaLambdaDefs

/-! ### Section 2: Reasonable Crossnorm Property (Proposition 5.2) -/

section ReasonableCrossnorm

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  (ι : E →ₗ[𝕜] (ℕ → 𝕜)) [Fact (IsBKSpace ι)] [Fact (IsNormalSeqSpace ι)]
  [Fact (IsMonotoneSeqNorm ι)] [Fact (HasFinSpanSeq ι)]
  {X Y : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]

omit [Fact (IsNormalSeqSpace ι)] in
/-- When `‖unitVec 0‖ = 1` in `(E, ι)`, the first standard unit vector in `KoetheDualSpace ι`
also has norm `1`. -/
theorem norm_koetheDual_unitVec_zero_eq_one
    (hUnit0 : ‖(Fact.out : HasFinSpanSeq ι).unitVec 0‖ = 1) :
    ‖(hasFinSpanSeq_koetheDualSpace ι).unitVec 0‖ = 1 := by
  have hBK : IsBKSpace ι := Fact.out
  have hSpan : HasFinSpanSeq ι := Fact.out
  let e₀Dual := (hasFinSpanSeq_koetheDualSpace ι).unitVec 0
  rw [KoetheDualSpace.norm_def]
  refine le_antisymm ?_ ?_
  · refine koetheDualNorm_le_of_forall fun e he ↦ ?_
    have he1 : ‖e‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using he
    have htsum : (∑' n, ‖ι e n‖ * ‖e₀Dual.toSeq n‖) = ‖ι e 0‖ := by
      rw [tsum_eq_single 0]
      · have h0 : koetheDualToSeqLM ι e₀Dual 0 = unitSeq 0 0 :=
          congrFun ((hasFinSpanSeq_koetheDualSpace ι).apply_unitVec 0) 0
        rw [koetheDualToSeqLM_apply] at h0
        rw [h0, unitSeq_self, norm_one, mul_one]
      · intro n hn
        have hn0 : koetheDualToSeqLM ι e₀Dual n = unitSeq 0 n :=
          congrFun ((hasFinSpanSeq_koetheDualSpace ι).apply_unitVec 0) n
        rw [koetheDualToSeqLM_apply] at hn0
        rw [hn0, unitSeq_ne hn, norm_zero, mul_zero]
    rw [htsum]
    have hc := (Fact.out : IsMonotoneSeqNorm ι).coord_mul_norm_unit_le (hSpan.apply_unitVec 0) e
    rw [hUnit0, mul_one] at hc
    exact hc.trans he1
  · have hmem : hSpan.unitVec 0 ∈ Metric.closedBall (0 : E) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, hUnit0]
    have htsum : (∑' n, ‖ι (hSpan.unitVec 0) n‖ * ‖e₀Dual.toSeq n‖) = 1 := by
      rw [tsum_eq_single 0]
      · have h0 : koetheDualToSeqLM ι e₀Dual 0 = unitSeq 0 0 :=
          congrFun ((hasFinSpanSeq_koetheDualSpace ι).apply_unitVec 0) 0
        rw [koetheDualToSeqLM_apply] at h0
        rw [hSpan.apply_unitVec, h0, unitSeq_self, norm_one, mul_one]
      · intro n hn; simp [hSpan.apply_unitVec, unitSeq_ne hn]
    rw [← htsum, koetheDualNorm_def]
    exact le_csSup (bddAbove_koetheDualNorm hBK e₀Dual.mem_koetheDual)
      ⟨hSpan.unitVec 0, hmem, rfl⟩

omit [CompleteSpace X] in
private lemma gammaLambdaC_tmul_le_unitVec_mul (x : X) (y : Y) :
    gammaLambdaC ι X Y (x ⊗ₜ[𝕜] y) ≤
      (‖(Fact.out : HasFinSpanSeq ι).unitVec 0‖ *
        ‖(hasFinSpanSeq_koetheDualSpace ι).unitVec 0‖) * (‖x‖ * ‖y‖) := by
  have hSpan : HasFinSpanSeq ι := Fact.out
  have h := gammaLambdaC_le_of_sum_sum_tmul ι
    (fun _ _ : Fin 1 ↦ x) (fun _ _ : Fin 1 ↦ y)
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at h
  have hx : ‖StrongSeqSpace.ofFin ι (fun _ : Fin 1 ↦ x)‖ = ‖x‖ * ‖hSpan.unitVec 0‖ := by
    rw [StrongSeqSpace.norm_def]
    have heq : (StrongSeqSpace.ofFin ι (fun _ : Fin 1 ↦ x)).normElem =
        (‖x‖ : 𝕜) • hSpan.unitVec 0 := by
      refine (Fact.out : IsBKSpace ι).injective (funext fun k ↦ ?_)
      rw [StrongSeqSpace.ι_normElem, map_smul, Pi.smul_apply, smul_eq_mul, hSpan.apply_unitVec]
      dsimp only
      rw [StrongSeqSpace.ofFin_toSeq]
      split_ifs with hk
      · rw [show k = 0 by omega, unitSeq_self, mul_one]
      · rw [unitSeq_ne (by omega), mul_zero, norm_zero, RCLike.ofReal_zero]
    rw [heq, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg x)]
  have hy : MidSeqSpace.ofFin (ι := koetheDualToSeqLM ι) (fun _ : Fin 1 ↦ y) =
      MidSeqSpace.singleVec (ι := koetheDualToSeqLM ι) y := by
    ext k; simp [MidSeqSpace.ofFin_toSeq, MidSeqSpace.singleVec_toSeq]
  rw [hx, hy, MidSeqSpace.norm_singleVec] at h
  exact h.trans_eq (by ring)

omit [CompleteSpace X] in
/-- Subcross bound $\gamma_\lambda^c(x \otimes y) \le \|x\|\|y\|$ when $\|e_0\|_\lambda = 1$. -/
theorem gammaLambdaC_tmul_le
    (hUnit0 : ‖(Fact.out : HasFinSpanSeq ι).unitVec 0‖ = 1) (x : X) (y : Y) :
    gammaLambdaC ι X Y (x ⊗ₜ[𝕜] y) ≤ ‖x‖ * ‖y‖ := by
  refine (gammaLambdaC_tmul_le_unitVec_mul ι x y).trans_eq ?_
  rw [hUnit0, norm_koetheDual_unitVec_zero_eq_one ι hUnit0, mul_one, one_mul]

omit [CompleteSpace X] in
/-- Dual pairing bound `‖dualPairing 𝕜 X Y (f ⊗ₜ g) u‖ ≤ ‖f‖ * ‖g‖ * gammaLambdaC ι X Y u`
when `‖unitVec 0‖ = 1`. -/
theorem norm_dualPairing_tmul_le_gammaLambdaC
    (hUnit0 : ‖(Fact.out : HasFinSpanSeq ι).unitVec 0‖ = 1)
    (f : StrongDual 𝕜 X) (g : StrongDual 𝕜 Y) (u : X ⊗[𝕜] Y) :
    ‖dualPairing 𝕜 X Y (f ⊗ₜ g) u‖ ≤ ‖f‖ * ‖g‖ * gammaLambdaC ι X Y u := by
  have hBK : IsBKSpace ι := Fact.out
  have hSpan : HasFinSpanSeq ι := Fact.out
  rw [gammaLambdaC_eq_sInf, ← smul_eq_mul, ← Real.sInf_smul_of_nonneg (by positivity)]
  refine le_csInf (gammaLambdaCCosts_nonempty ι u).smul_set ?_
  rintro _ ⟨_, ⟨n, m, x, y, rfl, rfl⟩, rfl⟩
  simp only [map_sum, dualPairing_tmul, smul_eq_mul, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  let u_i : StrongSeqSpace ι X := StrongSeqSpace.ofFin ι (x i)
  let v_i : MidSeqSpace (koetheDualToSeqLM ι) Y :=
    MidSeqSpace.ofFin (ι := koetheDualToSeqLM ι) (y i)
  let G := WeakStarSeqSpace.singleFunctional (koetheDualToSeqLM ι) g
  have hG_norm : ‖G‖ = ‖g‖ := by
    rw [WeakStarSeqSpace.norm_singleFunctional g,
      norm_koetheDual_unitVec_zero_eq_one ι hUnit0, mul_one]
  let b_i : KoetheDualSpace ι := (v_i.evalCLM G).normElem
  have hb_coord (k : ℕ) : koetheDualToSeqLM ι b_i k =
      if hk : k < m then (‖g (y i ⟨k, hk⟩)‖ : 𝕜) else 0 := by
    simp only [b_i, StrongSeqSpace.ι_normElem, MidSeqSpace.evalCLM_toSeq, v_i,
      MidSeqSpace.ofFin_toSeq]
    split_ifs with hk
    · have heval : G.evalCLM (y i ⟨k, hk⟩) =
          g (y i ⟨k, hk⟩) • (hasFinSpanSeq_koetheDualSpace ι).unitVec 0 := by
        refine (isBKSpace_koetheDualSpace (ι := ι)).injective (funext fun r ↦ ?_)
        simp only [G, WeakStarSeqSpace.ι_evalCLM, WeakStarSeqSpace.singleFunctional_toSeq,
          map_smul, Pi.smul_apply, (hasFinSpanSeq_koetheDualSpace ι).apply_unitVec,
          smul_eq_mul, unitSeq_apply]
        split_ifs <;> simp
      rw [heval, norm_smul, norm_koetheDual_unitVec_zero_eq_one ι hUnit0, mul_one]
    · simp
  have hb_norm : ‖b_i‖ ≤ ‖v_i‖ * ‖g‖ := by
    rw [← StrongSeqSpace.norm_def, ← hG_norm]
    exact v_i.norm_eval_le G
  let fx : E := ∑ j : Fin m, f (x i j) • hSpan.unitVec j.1
  have hfx_apply (k : ℕ) : ι fx k = if hk : k < m then f (x i ⟨k, hk⟩) else 0 := by
    simp only [fx, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, hSpan.apply_unitVec,
      smul_eq_mul]
    split_ifs with hk
    · rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp
      · intro j _ hjk
        have hne : k ≠ j.1 := fun h ↦ hjk (Fin.ext h.symm)
        rw [unitSeq_ne hne, mul_zero]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    · refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hj := j.2
      rw [unitSeq_ne (by omega), mul_zero]
  have hfx_norm : ‖fx‖ ≤ ‖u_i‖ * ‖f‖ := by
    have hle : ∀ k, ‖ι fx k‖ ≤ ‖ι ((‖f‖ : 𝕜) • u_i.normElem) k‖ := fun k ↦ by
      rw [hfx_apply, map_smul, Pi.smul_apply, smul_eq_mul, StrongSeqSpace.ι_normElem]
      dsimp only [u_i]
      rw [StrongSeqSpace.ofFin_toSeq]
      split_ifs with hk
      · rw [norm_mul, RCLike.norm_ofReal, RCLike.norm_ofReal,
          abs_of_nonneg (norm_nonneg f), abs_of_nonneg (norm_nonneg _)]
        exact f.le_opNorm _
      · simp
    refine ((Fact.out : IsMonotoneSeqNorm ι).norm_le_of_forall_le hle).trans_eq ?_
    rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg f), ← StrongSeqSpace.norm_def,
      mul_comm]
  have htsum : (∑ j : Fin m, ‖f (x i j)‖ * ‖g (y i j)‖) =
      ∑' k, ‖ι fx k‖ * ‖b_i.toSeq k‖ := by
    rw [tsum_eq_sum (s := Finset.range m)]
    · rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hbi : b_i.toSeq j.1 = koetheDualToSeqLM ι b_i j.1 :=
        (koetheDualToSeqLM_apply ι b_i j.1).symm
      rw [hfx_apply, dite_eq_left j.2, hbi, hb_coord j.1, dite_eq_left j.2, RCLike.norm_ofReal,
        abs_of_nonneg (norm_nonneg _)]
    · intro k hk; rw [Finset.mem_range] at hk
      have hbi : b_i.toSeq k = koetheDualToSeqLM ι b_i k :=
        (koetheDualToSeqLM_apply ι b_i k).symm
      rw [hbi, hb_coord k, dite_eq_right hk, norm_zero, mul_zero]
  calc ‖∑ j : Fin m, f (x i j) * g (y i j)‖
      ≤ ∑ j : Fin m, ‖f (x i j) * g (y i j)‖ := norm_sum_le _ _
    _ = ∑ j : Fin m, ‖f (x i j)‖ * ‖g (y i j)‖ :=
        Finset.sum_congr rfl fun _ _ ↦ norm_mul _ _
    _ = ∑' k, ‖ι fx k‖ * ‖b_i.toSeq k‖ := htsum
    _ ≤ ‖fx‖ * ‖b_i‖ :=
        sum_norm_mul_le_norm_mul_koetheDualNorm hBK b_i.mem_koetheDual fx
    _ ≤ (‖u_i‖ * ‖f‖) * (‖v_i‖ * ‖g‖) :=
        mul_le_mul hfx_norm hb_norm (norm_nonneg _) (by positivity)
    _ = ‖f‖ * ‖g‖ * (‖u_i‖ * ‖v_i‖) := by ring

variable (X Y) in
omit [CompleteSpace X] in
/-- **Proposition 5.2**: Under `‖unitVec 0‖ = 1`, `gammaLambdaC ι X Y` is a reasonable crossnorm
on `X ⊗[𝕜] Y`. -/
theorem isReasonableCrossnorm_gammaLambdaC
    (hUnit0 : ‖(Fact.out : HasFinSpanSeq ι).unitVec 0‖ = 1) :
    TensorProduct.IsReasonableCrossnorm (gammaLambdaC ι X Y) :=
  (isReasonableCrossnorm_iff_def.2
    ⟨gammaLambdaC_tmul_le ι hUnit0, norm_dualPairing_tmul_le_gammaLambdaC ι hUnit0⟩)

omit [CompleteSpace X] in
/-- Exact cross identity $\gamma_\lambda^c(x \otimes y) = \|x\|\|y\|$ on pure tensors. -/
theorem gammaLambdaC_tmul
    (hUnit0 : ‖(Fact.out : HasFinSpanSeq ι).unitVec 0‖ = 1) (x : X) (y : Y) :
    gammaLambdaC ι X Y (x ⊗ₜ[𝕜] y) = ‖x‖ * ‖y‖ :=
  (isReasonableCrossnorm_gammaLambdaC ι X Y hUnit0).tmul x y

omit [CompleteSpace X] in
/-- Definiteness: $\gamma_\lambda^c$ is a norm on `X ⊗[𝕜] Y`. -/
theorem gammaLambdaC_eq_zero_iff
    (hUnit0 : ‖(Fact.out : HasFinSpanSeq ι).unitVec 0‖ = 1) (u : X ⊗[𝕜] Y) :
    gammaLambdaC ι X Y u = 0 ↔ u = 0 :=
  (isReasonableCrossnorm_gammaLambdaC ι X Y hUnit0).eq_zero_iff

end ReasonableCrossnorm

/-- **Monotone AK-BK Metric Approximation Property**: Every AK-BK space `(E, ι)` with a
monotone sequence norm satisfies `TauCeti.HasMetricApproximationProperty 𝕜 E`. -/
theorem hasMetricApproximationProperty_of_isAKSpace
    {𝕜 F : Type*} [RCLike 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (ιF : F →ₗ[𝕜] (ℕ → 𝕜)) (hAK : IsAKSpace ιF) (hMono : IsMonotoneSeqNorm ιF) :
    TauCeti.HasMetricApproximationProperty 𝕜 F := by
  have hP_le (N : ℕ) (e : F) :
      ‖∑ k ∈ Finset.range N, ιF e k • hAK.unitVec k‖ ≤ 1 * ‖e‖ := by
    rw [one_mul]; refine hMono.norm_le_of_forall_le fun j ↦ ?_
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, hAK.apply_unitVec, smul_eq_mul]
    by_cases hj : j < N
    · rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; rw [unitSeq_ne hkj.symm, mul_zero]
      · intro hm; exact (hm (Finset.mem_range.2 hj)).elim
    · rw [Finset.sum_eq_zero]
      · simp
      · intro k hk; have := Finset.mem_range.1 hk; rw [unitSeq_ne (by omega), mul_zero]
  let P (N : ℕ) : F →L[𝕜] F :=
    ({ toFun e := ∑ k ∈ Finset.range N, ιF e k • hAK.unitVec k
       map_add' _ _ := by simp [map_add, add_smul, Finset.sum_add_distrib]
       map_smul' _ _ := by simp [map_smul, smul_smul, Finset.smul_sum] } : F →ₗ[𝕜] F).mkContinuous
      1 (hP_le N)
  refine TauCeti.hasMetricApproximationProperty_iff.2
    (TauCeti.HasBoundedApproximationPropertyWith.of_tendsto (l := atTop) P ?_ ?_
      hAK.tendsto_sum_unitVec)
  · intro N
    have hle : LinearMap.range (P N).toLinearMap ≤
        Submodule.span 𝕜 (Set.range fun k : Fin N ↦ hAK.unitVec k.1) := by
      rintro _ ⟨e, rfl⟩
      change ∑ k ∈ Finset.range N, ιF e k • hAK.unitVec k ∈ _
      exact Submodule.sum_mem _ fun k hk ↦ Submodule.smul_mem _ _
        (Submodule.subset_span ⟨⟨k, Finset.mem_range.1 hk⟩, rfl⟩)
    have : FiniteDimensional 𝕜
        (Submodule.span 𝕜 (Set.range fun k : Fin N ↦ hAK.unitVec k.1)) :=
      FiniteDimensional.span_of_finite 𝕜 (Set.finite_range _)
    exact LinearMap.hasFiniteRange_iff_range.2
      ((Submodule.fg_iff_finiteDimensional (LinearMap.range (P N).toLinearMap)).2
        (Submodule.finiteDimensional_of_le hle))
  · intro N; exact_mod_cast LinearMap.mkContinuous_norm_le _ zero_le_one (hP_le N)

/-! ### Section 3: Uniformity and Finite Generation (Proposition 5.3) -/

section UniformAndFinitelyGenerated

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  (ι : E →ₗ[𝕜] (ℕ → 𝕜)) [Fact (IsBKSpace ι)] [Fact (IsNormalSeqSpace ι)]
  [Fact (IsMonotoneSeqNorm ι)] [Fact (HasFinSpanSeq ι)]

omit [CompleteSpace E] in
private lemma norm_ofFin_strongSeq_map_le
    {X X₀ : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀]
    (A : X →L[𝕜] X₀) {m : ℕ} (v : Fin m → X) :
    ‖StrongSeqSpace.ofFin ι (fun j ↦ A (v j))‖ ≤ ‖A‖ * ‖StrongSeqSpace.ofFin ι v‖ := by
  have hle : ∀ n, ‖ι (StrongSeqSpace.ofFin ι (fun j ↦ A (v j))).normElem n‖ ≤
      ‖ι ((‖A‖ : 𝕜) • (StrongSeqSpace.ofFin ι v).normElem) n‖ := fun n ↦ by
    rw [StrongSeqSpace.ι_normElem, map_smul, Pi.smul_apply, smul_eq_mul,
      StrongSeqSpace.ι_normElem]
    dsimp only
    rw [StrongSeqSpace.ofFin_toSeq, StrongSeqSpace.ofFin_toSeq]
    split_ifs with hn
    · simp only [RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _), norm_mul]
      exact A.le_opNorm _
    · simp
  refine ((Fact.out : IsMonotoneSeqNorm ι).norm_le_of_forall_le hle).trans_eq ?_
  rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg A), ← StrongSeqSpace.norm_def]

omit [Fact (IsNormalSeqSpace ι)] [Fact (IsMonotoneSeqNorm ι)] in
private lemma norm_ofFin_midSeq_map_le
    {Y Y₀ : Type*} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    [NormedAddCommGroup Y₀] [NormedSpace 𝕜 Y₀] [CompleteSpace Y₀]
    (B : Y →L[𝕜] Y₀) {m : ℕ} (v : Fin m → Y) :
    ‖MidSeqSpace.ofFin (ι := koetheDualToSeqLM ι) (fun j ↦ B (v j))‖ ≤
      ‖B‖ * ‖MidSeqSpace.ofFin (ι := koetheDualToSeqLM ι) v‖ := by
  let ι' := koetheDualToSeqLM ι
  have hSpan' := hasFinSpanSeq_koetheDualSpace ι
  rw [MidSeqSpace.norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun F ↦ ?_
  let FB : WeakStarSeqSpace ι' Y :=
    { toSeq k := (F.toSeq k).comp B
      mem_weakStarSeq y := by
        simpa only [ContinuousLinearMap.comp_apply] using F.mem_weakStarSeq (B y) }
  have hFB_norm : ‖FB‖ ≤ ‖B‖ * ‖F‖ := by
    rw [WeakStarSeqSpace.norm_def, WeakStarSeqSpace.norm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
    have heq : FB.evalCLM y = F.evalCLM (B y) :=
      (isBKSpace_koetheDualSpace (ι := ι)).injective (funext fun k ↦ by
        simp [WeakStarSeqSpace.ι_evalCLM, FB])
    rw [heq]
    calc ‖F.evalCLM (B y)‖ ≤ ‖F.evalCLM‖ * ‖B y‖ := F.evalCLM.le_opNorm (B y)
      _ ≤ ‖F.evalCLM‖ * (‖B‖ * ‖y‖) :=
          mul_le_mul_of_nonneg_left (B.le_opNorm y) (norm_nonneg _)
      _ = ‖B‖ * ‖F.evalCLM‖ * ‖y‖ := by ring
  have heq : (MidSeqSpace.ofFin (ι := ι') (fun j ↦ B (v j))).evalCLM F =
      (MidSeqSpace.ofFin (ι := ι') v).evalCLM FB := by
    refine StrongSeqSpace.ext (funext fun k ↦ ?_)
    rw [MidSeqSpace.evalCLM_toSeq, MidSeqSpace.evalCLM_toSeq]
    refine (isBKSpace_koetheDualSpace (ι := ι)).injective (funext fun r ↦ ?_)
    rw [WeakStarSeqSpace.ι_evalCLM, WeakStarSeqSpace.ι_evalCLM, MidSeqSpace.ofFin_toSeq,
      MidSeqSpace.ofFin_toSeq]
    split_ifs <;> simp [FB]
  rw [heq]
  calc ‖(MidSeqSpace.ofFin (ι := ι') v).evalCLM FB‖
      ≤ ‖MidSeqSpace.ofFin (ι := ι') v‖ * ‖FB‖ := (MidSeqSpace.ofFin (ι := ι') v).norm_eval_le FB
    _ ≤ ‖MidSeqSpace.ofFin (ι := ι') v‖ * (‖B‖ * ‖F‖) :=
        mul_le_mul_of_nonneg_left hFB_norm (norm_nonneg _)
    _ = ‖B‖ * ‖MidSeqSpace.ofFin (ι := ι') v‖ * ‖F‖ := by ring

/-- **Uniformity (Proposition 5.3)**: $\gamma_\lambda^c((A \otimes B) u) \le
\|A\|\|B\|\gamma_\lambda^c(u)$ for bounded operators `A : X →L[𝕜] X₀` and `B : Y →L[𝕜] Y₀`. -/
theorem gammaLambdaC_map_le
    {X Y X₀ Y₀ : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀]
    [NormedAddCommGroup Y₀] [NormedSpace 𝕜 Y₀] [CompleteSpace Y₀]
    (A : X →L[𝕜] X₀) (B : Y →L[𝕜] Y₀) (u : X ⊗[𝕜] Y) :
    gammaLambdaC ι X₀ Y₀ (_root_.TensorProduct.map A.toLinearMap B.toLinearMap u) ≤
      ‖A‖ * ‖B‖ * gammaLambdaC ι X Y u := by
  rcases eq_or_ne (‖A‖ * ‖B‖) 0 with hAB | hAB
  · rw [hAB, zero_mul]
    rcases mul_eq_zero.1 hAB with hA0 | hB0
    · rw [norm_eq_zero.1 hA0]; simp
    · rw [norm_eq_zero.1 hB0]; simp
  · rw [gammaLambdaC_eq_sInf, gammaLambdaC_eq_sInf, ← smul_eq_mul,
      ← Real.sInf_smul_of_nonneg (by positivity)]
    refine le_csInf (gammaLambdaCCosts_nonempty ι u).smul_set ?_
    rintro _ ⟨_, ⟨n, m, x, y, rfl, rfl⟩, rfl⟩
    simp only [map_sum, _root_.TensorProduct.map_tmul, ContinuousLinearMap.coe_coe,
      smul_eq_mul, Finset.mul_sum]
    refine (sInf_gammaLambdaCCosts_le ι
      (fun i j ↦ A (x i j)) (fun i j ↦ B (y i j))).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    calc ‖StrongSeqSpace.ofFin ι (fun j ↦ A (x i j))‖ *
          ‖MidSeqSpace.ofFin (ι := koetheDualToSeqLM ι) (fun j ↦ B (y i j))‖
        ≤ (‖A‖ * ‖StrongSeqSpace.ofFin ι (x i)‖) *
            (‖B‖ * ‖MidSeqSpace.ofFin (ι := koetheDualToSeqLM ι) (y i)‖) :=
          mul_le_mul (norm_ofFin_strongSeq_map_le ι A (x i))
            (norm_ofFin_midSeq_map_le ι B (y i)) (norm_nonneg _) (by positivity)
      _ = ‖A‖ * ‖B‖ *
            (‖StrongSeqSpace.ofFin ι (x i)‖ *
              ‖MidSeqSpace.ofFin (ι := koetheDualToSeqLM ι) (y i)‖) := by ring

/-- **Proposition 5.3 (Uniform crossnorm instance)**: When `‖unitVec 0‖ = 1`, `gammaLambdaC ι X Y`
is a uniform crossnorm on `X ⊗[𝕜] Y`. -/
theorem instIsUniformCrossnormGammaLambdaC
    (X Y : Type*) [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    (hUnit0 : ‖(Fact.out : HasFinSpanSeq ι).unitVec 0‖ = 1) :
    TensorProduct.IsUniformCrossnorm (gammaLambdaC ι X Y) :=
  ⟨isReasonableCrossnorm_gammaLambdaC ι X Y hUnit0, gammaLambdaC_map_le ι⟩

/-- **Proposition 5.3 (Finite-dimensional lower bound)**: $\gamma_\lambda^c(u; X, Y)$ is bounded
above by the infimum of $\gamma_\lambda^c(u_0; M, N)$ over all finite-dimensional subspaces
$M \subset X$, $N \subset Y$ with $(i_M \otimes i_N)(u_0) = u$. -/
theorem gammaLambdaC_le_sInf_finDim
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    (u : X ⊗[𝕜] Y) :
    gammaLambdaC ι X Y u ≤
      sInf {c : ℝ | ∃ (M : Submodule 𝕜 X) (N : Submodule 𝕜 Y)
        (_ : FiniteDimensional 𝕜 M) (_ : FiniteDimensional 𝕜 N) (u₀ : M ⊗[𝕜] N),
          _root_.TensorProduct.map M.subtype N.subtype u₀ = u ∧ gammaLambdaC ι M N u₀ = c} := by
  let S := {c : ℝ | ∃ (M : Submodule 𝕜 X) (N : Submodule 𝕜 Y)
    (_ : FiniteDimensional 𝕜 M) (_ : FiniteDimensional 𝕜 N) (u₀ : M ⊗[𝕜] N),
      _root_.TensorProduct.map M.subtype N.subtype u₀ = u ∧ gammaLambdaC ι M N u₀ = c}
  have hS_ne : S.Nonempty := by
    obtain ⟨m, x, y, hu⟩ := _root_.TensorProduct.exists_sum_tmul_eq u
    let M : Submodule 𝕜 X := Submodule.span 𝕜 (Set.range x)
    let N : Submodule 𝕜 Y := Submodule.span 𝕜 (Set.range y)
    have hM_fin : FiniteDimensional 𝕜 M := FiniteDimensional.span_of_finite 𝕜 (Set.finite_range x)
    have hN_fin : FiniteDimensional 𝕜 N := FiniteDimensional.span_of_finite 𝕜 (Set.finite_range y)
    let u₀ : M ⊗[𝕜] N := ∑ j : Fin m,
      (⟨x j, Submodule.subset_span ⟨j, rfl⟩⟩ : M) ⊗ₜ[𝕜]
      (⟨y j, Submodule.subset_span ⟨j, rfl⟩⟩ : N)
    refine ⟨gammaLambdaC ι M N u₀, M, N, hM_fin, hN_fin, u₀, ?_, rfl⟩
    simpa [u₀] using hu.symm
  refine le_csInf hS_ne ?_
  rintro _ ⟨M, N, hM_fin, hN_fin, u₀, rfl, rfl⟩
  have hle := gammaLambdaC_map_le ι M.subtypeL N.subtypeL u₀
  have hM1 : ‖M.subtypeL‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one fun _ ↦ by simp
  have hN1 : ‖N.subtypeL‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one fun _ ↦ by simp
  exact hle.trans (mul_le_of_le_one_left (apply_nonneg _ _)
    ((mul_le_mul_of_nonneg_right hM1 (norm_nonneg _)).trans ((one_mul _).trans_le hN1)))


private lemma gammaLambdaC_sum_fin {X₀ Y₀ : Type*} [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀]
    [NormedAddCommGroup Y₀] [NormedSpace 𝕜 Y₀] [CompleteSpace Y₀]
    {k : ℕ} (f : Fin k → X₀ ⊗[𝕜] Y₀) :
    gammaLambdaC ι X₀ Y₀ (∑ a, f a) ≤ ∑ a, gammaLambdaC ι X₀ Y₀ (f a) := by
  induction k with
  | zero => simp [map_zero]
  | succ k ih =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    exact (map_add_le_add (gammaLambdaC ι X₀ Y₀) _ _).trans (add_le_add le_rfl (ih _))

/-- **Proposition 5.3 (Finite generation under MAP)**: When `Y` has the metric approximation
property (and `X` is an arbitrary Banach space), $\gamma_\lambda^c(u; X, Y)$ equals the infimum of
$\gamma_\lambda^c(u_0; M, N)$ over finite-dimensional subspaces $M \subset X$, $N \subset Y$
with $(i_M \otimes i_N)(u_0) = u$. -/
theorem gammaLambdaC_eq_sInf_finDim
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    (hMAP : TauCeti.HasMetricApproximationProperty 𝕜 Y)
    (u : X ⊗[𝕜] Y) :
    gammaLambdaC ι X Y u =
      sInf {c : ℝ | ∃ (M : Submodule 𝕜 X) (N : Submodule 𝕜 Y)
        (_ : FiniteDimensional 𝕜 M) (_ : FiniteDimensional 𝕜 N) (u₀ : M ⊗[𝕜] N),
          _root_.TensorProduct.map M.subtype N.subtype u₀ = u ∧ gammaLambdaC ι M N u₀ = c} := by
  let S := {c : ℝ | ∃ (M : Submodule 𝕜 X) (N : Submodule 𝕜 Y)
    (_ : FiniteDimensional 𝕜 M) (_ : FiniteDimensional 𝕜 N) (u₀ : M ⊗[𝕜] N),
      _root_.TensorProduct.map M.subtype N.subtype u₀ = u ∧ gammaLambdaC ι M N u₀ = c}
  have hS_bdd : BddBelow S := ⟨0, by rintro _ ⟨_, _, _, _, _, -, rfl⟩; exact apply_nonneg _ _⟩
  refine le_antisymm (gammaLambdaC_le_sInf_finDim ι u) (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  rw [← sub_le_iff_le_add, gammaLambdaC_eq_sInf]
  refine le_csInf (gammaLambdaCCosts_nonempty ι u) ?_
  rintro _ ⟨n, m, x, y, rfl, rfl⟩
  rw [sub_le_iff_le_add]
  let K₀ : ℝ :=
    ‖(Fact.out : HasFinSpanSeq ι).unitVec 0‖ * ‖(hasFinSpanSeq_koetheDualSpace ι).unitVec 0‖
  let B : ℝ := ∑ i : Fin n, ∑ j : Fin m, K₀ * ‖x i j‖
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  let δ : ℝ := ε / (B + 1); have hδ : 0 < δ := by positivity
  let K : Set Y := Set.range fun p : Fin n × Fin m ↦ y p.1 p.2
  have hK : IsCompact K := (Set.finite_range _).isCompact
  obtain ⟨P, hP_fin, hP_norm, hP_err⟩ :=
    (TauCeti.hasBoundedApproximationPropertyWith_iff.1
      (TauCeti.hasMetricApproximationProperty_iff.1 hMAP)) K hK δ hδ
  have hP1 : ‖P‖ ≤ 1 := by simpa using hP_norm
  let M : Submodule 𝕜 X := Submodule.span 𝕜 (Set.range fun p : Fin n × Fin m ↦ x p.1 p.2)
  have hM_fin : FiniteDimensional 𝕜 M :=
    FiniteDimensional.span_of_finite 𝕜 (Set.finite_range _)
  let N₁ : Submodule 𝕜 Y := LinearMap.range P.toLinearMap
  have hN₁_fin : FiniteDimensional 𝕜 N₁ :=
    (Submodule.fg_iff_finiteDimensional N₁).1 (LinearMap.hasFiniteRange_iff_range.1 hP_fin)
  let N₂ : Submodule 𝕜 Y := Submodule.span 𝕜 (Set.range fun p : Fin n × Fin m ↦ y p.1 p.2)
  have hN₂_fin : FiniteDimensional 𝕜 N₂ :=
    FiniteDimensional.span_of_finite 𝕜 (Set.finite_range _)
  let N : Submodule 𝕜 Y := N₁ ⊔ N₂
  have hN_fin : FiniteDimensional 𝕜 N := Submodule.finiteDimensional_sup N₁ N₂
  have : CompleteSpace M := FiniteDimensional.completeSpace 𝕜 M
  have : CompleteSpace N := FiniteDimensional.completeSpace 𝕜 N
  let x₀ : Fin n → Fin m → M := fun i j ↦ ⟨x i j, Submodule.subset_span ⟨(i, j), rfl⟩⟩
  let yP : Fin n → Fin m → N := fun i j ↦ ⟨P (y i j), Submodule.mem_sup_left ⟨y i j, rfl⟩⟩
  let yErr : Fin n → Fin m → N := fun i j ↦
    ⟨y i j - P (y i j),
      N.sub_mem (Submodule.mem_sup_right (Submodule.subset_span ⟨(i, j), rfl⟩))
        (Submodule.mem_sup_left ⟨y i j, rfl⟩)⟩
  let u₁ : M ⊗[𝕜] N := ∑ i : Fin n, ∑ j : Fin m, x₀ i j ⊗ₜ[𝕜] yP i j
  let u₂ : M ⊗[𝕜] N := ∑ i : Fin n, ∑ j : Fin m, x₀ i j ⊗ₜ[𝕜] yErr i j
  let u₀ : M ⊗[𝕜] N := u₁ + u₂
  have hu₀ : _root_.TensorProduct.map M.subtype N.subtype u₀ =
      ∑ i : Fin n, ∑ j : Fin m, x i j ⊗ₜ[𝕜] y i j := by
    simp only [u₀, u₁, u₂, map_add, map_sum, _root_.TensorProduct.map_tmul,
      Submodule.coe_subtype, x₀, yP, yErr]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← _root_.TensorProduct.tmul_add, add_sub_cancel]
  refine (csInf_le hS_bdd ⟨M, N, hM_fin, hN_fin, u₀, hu₀, rfl⟩).trans
    ((map_add_le_add (gammaLambdaC ι M N) u₁ u₂).trans ?_)
  have hu₁_le : gammaLambdaC ι M N u₁ ≤
      ∑ i : Fin n, ‖StrongSeqSpace.ofFin ι (x i)‖ *
        ‖MidSeqSpace.ofFin (ι := koetheDualToSeqLM ι) (y i)‖ := by
    refine (gammaLambdaC_le_of_sum_sum_tmul ι x₀ yP).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    have hX_eq : ‖StrongSeqSpace.ofFin ι (x₀ i)‖ = ‖StrongSeqSpace.ofFin ι (x i)‖ := by
      rw [StrongSeqSpace.norm_def, StrongSeqSpace.norm_def]
      congr 1; refine (Fact.out : IsBKSpace ι).injective (funext fun k ↦ ?_)
      simp only [StrongSeqSpace.ι_normElem, StrongSeqSpace.ofFin_toSeq]
      split_ifs <;> simp [x₀]
    have hPcod_le (v : Y) :
        ‖(P.toLinearMap.codRestrict N fun w ↦ Submodule.mem_sup_left ⟨w, rfl⟩) v‖ ≤ 1 * ‖v‖ := by
      simpa [one_mul] using (P.le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg v) hP1)
    let Pcod : Y →L[𝕜] N :=
      (P.toLinearMap.codRestrict N fun v ↦ Submodule.mem_sup_left ⟨v, rfl⟩).mkContinuous 1
        hPcod_le
    have hPcod1 : ‖Pcod‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one hPcod_le
    have hY_le : ‖MidSeqSpace.ofFin (ι := koetheDualToSeqLM ι) (yP i)‖ ≤
        ‖MidSeqSpace.ofFin (ι := koetheDualToSeqLM ι) (y i)‖ := by
      have heq : MidSeqSpace.ofFin (ι := koetheDualToSeqLM ι) (yP i) =
          MidSeqSpace.ofFin (ι := koetheDualToSeqLM ι) (fun j ↦ Pcod (y i j)) := rfl
      rw [heq]
      exact (norm_ofFin_midSeq_map_le ι Pcod (y i)).trans
        (mul_le_of_le_one_left (norm_nonneg _) hPcod1)
    rw [hX_eq]; exact mul_le_mul_of_nonneg_left hY_le (norm_nonneg _)
  have hu₂_le : gammaLambdaC ι M N u₂ ≤ ε := by
    refine ((gammaLambdaC_sum_fin ι fun i ↦ ∑ j : Fin m, x₀ i j ⊗ₜ[𝕜] yErr i j).trans
      (Finset.sum_le_sum fun i _ ↦
        gammaLambdaC_sum_fin ι fun j ↦ x₀ i j ⊗ₜ[𝕜] yErr i j)).trans ?_
    have hterm (i : Fin n) (j : Fin m) :
        gammaLambdaC ι M N (x₀ i j ⊗ₜ[𝕜] yErr i j) ≤ (K₀ * ‖x i j‖) * δ := by
      have h1 := gammaLambdaC_tmul_le_unitVec_mul ι (x₀ i j) (yErr i j)
      have herr_lt : ‖yErr i j‖ < δ := by
        change ‖y i j - P (y i j)‖ < δ; rw [norm_sub_rev]; exact hP_err (y i j) ⟨(i, j), rfl⟩
      have h2 : ‖x₀ i j‖ * ‖yErr i j‖ ≤ ‖x i j‖ * δ :=
        mul_le_mul_of_nonneg_left herr_lt.le (norm_nonneg _)
      exact h1.trans (calc K₀ * (‖x₀ i j‖ * ‖yErr i j‖)
          ≤ K₀ * (‖x i j‖ * δ) := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = (K₀ * ‖x i j‖) * δ := by ring)
    calc ∑ i : Fin n, ∑ j : Fin m, gammaLambdaC ι M N (x₀ i j ⊗ₜ[𝕜] yErr i j)
        ≤ ∑ i : Fin n, ∑ j : Fin m, (K₀ * ‖x i j‖) * δ :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j
      _ = B * δ := by simp_rw [← Finset.sum_mul]; rfl
      _ = ε * (B / (B + 1)) := by dsimp only [δ]; ring
      _ ≤ ε * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).2 (by linarith)) hε.le
      _ = ε := mul_one ε
  exact add_le_add hu₁_le hu₂_le

/-- **Proposition 5.3 (Finite-dimensional corollary)**: Finite generation of $\gamma_\lambda^c$
when `Y` is finite-dimensional. -/
theorem gammaLambdaC_eq_sInf_finDim_of_finiteDimensional
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y] [FiniteDimensional 𝕜 Y]
    (u : X ⊗[𝕜] Y) :
    gammaLambdaC ι X Y u =
      sInf {c : ℝ | ∃ (M : Submodule 𝕜 X) (N : Submodule 𝕜 Y)
        (_ : FiniteDimensional 𝕜 M) (_ : FiniteDimensional 𝕜 N) (u₀ : M ⊗[𝕜] N),
          _root_.TensorProduct.map M.subtype N.subtype u₀ = u ∧ gammaLambdaC ι M N u₀ = c} :=
  gammaLambdaC_eq_sInf_finDim ι TauCeti.hasMetricApproximationProperty_of_finiteDimensional u

/-- **Proposition 5.3 (Monotone AK-BK corollary)**: Finite generation of $\gamma_\lambda^c$
when `Y` is a monotone AK-BK sequence space. -/
theorem gammaLambdaC_eq_sInf_finDim_of_isAKSpace
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    (ιY : Y →ₗ[𝕜] (ℕ → 𝕜)) (hAK : IsAKSpace ιY) (hMono : IsMonotoneSeqNorm ιY)
    (u : X ⊗[𝕜] Y) :
    gammaLambdaC ι X Y u =
      sInf {c : ℝ | ∃ (M : Submodule 𝕜 X) (N : Submodule 𝕜 Y)
        (_ : FiniteDimensional 𝕜 M) (_ : FiniteDimensional 𝕜 N) (u₀ : M ⊗[𝕜] N),
          _root_.TensorProduct.map M.subtype N.subtype u₀ = u ∧ gammaLambdaC ι M N u₀ = c} :=
  gammaLambdaC_eq_sInf_finDim ι (hasMetricApproximationProperty_of_isAKSpace ιY hAK hMono) u

end UniformAndFinitelyGenerated

/-! ### Section 4: Isometric Duality Theorem 5.4 -/

section TensorDualityTheorem

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  (ι : E →ₗ[𝕜] (ℕ → 𝕜)) [Fact (IsBKSpace ι)] [Fact (IsNormalSeqSpace ι)]
  [Fact (IsMonotoneSeqNorm ι)] [Fact (HasFinSpanSeq ι)]

omit [CompleteSpace E] [Fact (IsBKSpace ι)] [Fact (IsNormalSeqSpace ι)]
  [Fact (IsMonotoneSeqNorm ι)] [Fact (HasFinSpanSeq ι)] in
/-- Algebraic linear functional on `X ⊗[𝕜] Y` induced by `T : Y →L[𝕜] StrongDual 𝕜 X`, sending
`x ⊗ₜ y ↦ T y x`. -/
noncomputable def absMidDualFunctionalAlg
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (T : Y →L[𝕜] StrongDual 𝕜 X) :
    X ⊗[𝕜] Y →ₗ[𝕜] 𝕜 :=
  _root_.TensorProduct.lift
    { toFun := fun x ↦
        ({ toFun := fun y ↦ T y x
           map_add' := fun y₁ y₂ ↦ by simp
           map_smul' := fun c y ↦ by simp } : Y →ₗ[𝕜] 𝕜)
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ by simp
      map_smul' := fun c x ↦ LinearMap.ext fun y ↦ by simp }

omit [CompleteSpace E] [Fact (IsBKSpace ι)] [Fact (IsNormalSeqSpace ι)]
  [Fact (IsMonotoneSeqNorm ι)] [Fact (HasFinSpanSeq ι)] in
@[simp] theorem absMidDualFunctionalAlg_tmul
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (T : Y →L[𝕜] StrongDual 𝕜 X) (x : X) (y : Y) :
    absMidDualFunctionalAlg (𝕜 := 𝕜) T (x ⊗ₜ[𝕜] y) = T y x := by
  simp [absMidDualFunctionalAlg]

variable (X Y : Type*) [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]

/-- Norm bound `‖Φ_T(u)‖ ≤ ‖T‖ * γ_λ^c(u)` for
`T : AbsMidSumming (koetheDualToSeqLM ι) Y (StrongDual 𝕜 X)`. -/
theorem norm_absMidDualFunctionalAlg_le
    (T : AbsMidSumming (koetheDualToSeqLM ι) Y (StrongDual 𝕜 X)) (u : X ⊗[𝕜] Y) :
    ‖absMidDualFunctionalAlg (𝕜 := 𝕜) T.toContinuousLinearMap u‖ ≤
      ‖T‖ * gammaLambdaC ι X Y u := by
  have : Fact (IsNormalSeqSpace (koetheDualToSeqLM ι)) := ⟨isNormalSeqSpace_koetheDualSpace ι⟩
  have : Fact (IsMonotoneSeqNorm (koetheDualToSeqLM ι)) :=
    ⟨isMonotoneSeqNorm_koetheDualSpace Fact.out⟩
  rw [gammaLambdaC_eq_sInf, ← smul_eq_mul, ← Real.sInf_smul_of_nonneg (norm_nonneg T)]
  refine le_csInf (gammaLambdaCCosts_nonempty ι u).smul_set ?_
  rintro _ ⟨_, ⟨n, m, x, y, rfl, rfl⟩, rfl⟩
  simp only [map_sum, absMidDualFunctionalAlg_tmul, smul_eq_mul, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  let u_i : StrongSeqSpace ι X := StrongSeqSpace.ofFin ι (x i)
  let w_i : StrongSeqSpace (koetheDualToSeqLM ι) (StrongDual 𝕜 X) :=
    StrongSeqSpace.ofFin (koetheDualToSeqLM ι) (fun j ↦ T.toContinuousLinearMap (y i j))
  have hw_le : ‖w_i‖ ≤ ‖T‖ * ‖MidSeqSpace.ofFin (ι := koetheDualToSeqLM ι) (y i)‖ :=
    norm_ofFin_le_of_absMidSumming (koetheDualToSeqLM ι) T (y i)
  have htsum : (∑ j : Fin m, ‖x i j‖ * ‖T.toContinuousLinearMap (y i j)‖) =
      ∑' k, ‖ι u_i.normElem k‖ * ‖w_i.normElem.toSeq k‖ := by
    rw [tsum_eq_sum (s := Finset.range m)]
    · rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hw_k : w_i.normElem.toSeq j.1 = koetheDualToSeqLM ι w_i.normElem j.1 :=
        (koetheDualToSeqLM_apply ι w_i.normElem j.1).symm
      rw [hw_k, StrongSeqSpace.ι_normElem, StrongSeqSpace.ι_normElem]
      dsimp only [u_i, w_i]
      rw [StrongSeqSpace.ofFin_toSeq, StrongSeqSpace.ofFin_toSeq, dite_eq_left j.2,
        dite_eq_left j.2, RCLike.norm_ofReal, RCLike.norm_ofReal,
        abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]
    · intro k hk; rw [Finset.mem_range] at hk
      have hw_k : w_i.normElem.toSeq k = koetheDualToSeqLM ι w_i.normElem k :=
        (koetheDualToSeqLM_apply ι w_i.normElem k).symm
      rw [hw_k, StrongSeqSpace.ι_normElem, StrongSeqSpace.ι_normElem]
      dsimp only [u_i, w_i]
      rw [StrongSeqSpace.ofFin_toSeq, StrongSeqSpace.ofFin_toSeq, dite_eq_right hk, norm_zero,
        RCLike.ofReal_zero, norm_zero, zero_mul]
  calc ‖∑ j : Fin m, T.toContinuousLinearMap (y i j) (x i j)‖
      ≤ ∑ j : Fin m, ‖T.toContinuousLinearMap (y i j) (x i j)‖ := norm_sum_le _ _
    _ ≤ ∑ j : Fin m, ‖x i j‖ * ‖T.toContinuousLinearMap (y i j)‖ :=
        Finset.sum_le_sum fun j _ ↦ by
          rw [mul_comm]; exact (T.toContinuousLinearMap (y i j)).le_opNorm (x i j)
    _ = ∑' k, ‖ι u_i.normElem k‖ * ‖w_i.normElem.toSeq k‖ := htsum
    _ ≤ ‖u_i.normElem‖ * ‖w_i.normElem‖ :=
        sum_norm_mul_le_norm_mul_koetheDualNorm Fact.out w_i.normElem.mem_koetheDual _
    _ = ‖u_i‖ * ‖w_i‖ := by
        rw [← StrongSeqSpace.norm_def, ← StrongSeqSpace.norm_def]
    _ ≤ ‖u_i‖ * (‖T‖ * ‖MidSeqSpace.ofFin (ι := koetheDualToSeqLM ι) (y i)‖) :=
        mul_le_mul_of_nonneg_left hw_le (norm_nonneg _)
    _ = ‖T‖ * (‖u_i‖ * ‖MidSeqSpace.ofFin (ι := koetheDualToSeqLM ι) (y i)‖) := by ring

private noncomputable def absMidDualFunctionalFin
    (hUnit0 : ‖(Fact.out : HasFinSpanSeq ι).unitVec 0‖ = 1)
    (T : AbsMidSumming (koetheDualToSeqLM ι) Y (StrongDual 𝕜 X)) :
    TensorProduct.WithCrossnorm (gammaLambdaC ι X Y) →L[𝕜] 𝕜 :=
  have : TensorProduct.IsUniformCrossnorm (gammaLambdaC ι X Y) :=
    instIsUniformCrossnormGammaLambdaC ι X Y hUnit0
  LinearMap.mkContinuous
    (absMidDualFunctionalAlg (𝕜 := 𝕜) T.toContinuousLinearMap ∘ₗ
      (TensorProduct.WithCrossnorm.linearEquiv (gammaLambdaC ι X Y)).toLinearMap)
    ‖T‖ fun u ↦ by
      rw [LinearMap.comp_apply, LinearEquiv.coe_coe,
        TensorProduct.WithCrossnorm.linearEquiv_apply, TensorProduct.WithCrossnorm.norm_def]
      exact norm_absMidDualFunctionalAlg_le ι X Y T u.toTensorProduct

/-- Continuous linear functional $\Phi_T \in (X \hat{\otimes}_{\gamma_\lambda^c} Y)^*$
corresponding to $T \in \Pi_{\lambda^\times}^{\mathrm{mid}}(Y, X^*)$ (Theorem 5.4). -/
noncomputable def absMidDualFunctional
    (hUnit0 : ‖(Fact.out : HasFinSpanSeq ι).unitVec 0‖ = 1)
    (T : AbsMidSumming (koetheDualToSeqLM ι) Y (StrongDual 𝕜 X)) :
    StrongDual 𝕜 (TensorProduct.CompletedCrossnorm (gammaLambdaC ι X Y)) :=
  (absMidDualFunctionalFin ι X Y hUnit0 T).fromCompletion

@[simp] theorem absMidDualFunctional_tmul
    (hUnit0 : ‖(Fact.out : HasFinSpanSeq ι).unitVec 0‖ = 1)
    (T : AbsMidSumming (koetheDualToSeqLM ι) Y (StrongDual 𝕜 X)) (x : X) (y : Y) :
    absMidDualFunctional ι X Y hUnit0 T
      (TensorProduct.CompletedCrossnorm.tmul (gammaLambdaC ι X Y) x y) =
        T.toContinuousLinearMap y x := by
  have : TensorProduct.IsUniformCrossnorm (gammaLambdaC ι X Y) :=
    instIsUniformCrossnormGammaLambdaC ι X Y hUnit0
  rw [absMidDualFunctional, TensorProduct.CompletedCrossnorm.tmul_def,
    ContinuousLinearMap.fromCompletion_apply_coe, absMidDualFunctionalFin,
    LinearMap.mkContinuous_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    TensorProduct.WithCrossnorm.linearEquiv_apply]
  exact absMidDualFunctionalAlg_tmul (𝕜 := 𝕜) T.toContinuousLinearMap x y

theorem norm_absMidDualFunctional_le
    (hUnit0 : ‖(Fact.out : HasFinSpanSeq ι).unitVec 0‖ = 1)
    (T : AbsMidSumming (koetheDualToSeqLM ι) Y (StrongDual 𝕜 X)) :
    ‖absMidDualFunctional ι X Y hUnit0 T‖ ≤ ‖T‖ := by
  have : TensorProduct.IsUniformCrossnorm (gammaLambdaC ι X Y) :=
    instIsUniformCrossnormGammaLambdaC ι X Y hUnit0
  refine (ContinuousLinearMap.norm_fromCompletion _).trans_le ?_
  dsimp only [absMidDualFunctionalFin]
  exact LinearMap.mkContinuous_norm_le _ (norm_nonneg T) _

/-- Bounded linear operator $T_\Phi : Y \to X^*$ defined by $\langle T_\Phi y, x \rangle =
\Phi(x \hat{\otimes} y)$ for $\Phi \in (X \hat{\otimes}_{\gamma_\lambda^c} Y)^*$. -/
noncomputable def opOfTensorDualCLM
    (hUnit0 : ‖(Fact.out : HasFinSpanSeq ι).unitVec 0‖ = 1)
    (Φ : StrongDual 𝕜 (TensorProduct.CompletedCrossnorm (gammaLambdaC ι X Y))) :
    Y →L[𝕜] StrongDual 𝕜 X :=
  have : TensorProduct.IsUniformCrossnorm (gammaLambdaC ι X Y) :=
    instIsUniformCrossnormGammaLambdaC ι X Y hUnit0
  let row : Y → X →ₗ[𝕜] 𝕜 := fun y ↦
    { toFun := fun x ↦ Φ (TensorProduct.CompletedCrossnorm.tmul (gammaLambdaC ι X Y) x y)
      map_add' := fun x₁ x₂ ↦ by simp
      map_smul' := fun c x ↦ by simp }
  have hrow_le (y : Y) (x : X) : ‖row y x‖ ≤ ‖Φ‖ * ‖y‖ * ‖x‖ := by
    calc ‖Φ (TensorProduct.CompletedCrossnorm.tmul (gammaLambdaC ι X Y) x y)‖
        ≤ ‖Φ‖ * ‖TensorProduct.CompletedCrossnorm.tmul (gammaLambdaC ι X Y) x y‖ :=
          Φ.le_opNorm _
      _ = ‖Φ‖ * (‖x‖ * ‖y‖) := by
          rw [TensorProduct.CompletedCrossnorm.norm_tmul_eq_apply,
            gammaLambdaC_tmul ι hUnit0 x y]
      _ = ‖Φ‖ * ‖y‖ * ‖x‖ := by ring
  LinearMap.mkContinuous
    { toFun := fun y ↦ LinearMap.mkContinuous (row y) (‖Φ‖ * ‖y‖) (hrow_le y)
      map_add' := fun y₁ y₂ ↦ ContinuousLinearMap.ext fun x ↦ by simp [row]
      map_smul' := fun c y ↦ ContinuousLinearMap.ext fun x ↦ by simp [row] }
    ‖Φ‖ fun y ↦ LinearMap.mkContinuous_norm_le (row y) (by positivity) (hrow_le y)

@[simp] theorem opOfTensorDualCLM_apply_apply
    (hUnit0 : ‖(Fact.out : HasFinSpanSeq ι).unitVec 0‖ = 1)
    (Φ : StrongDual 𝕜 (TensorProduct.CompletedCrossnorm (gammaLambdaC ι X Y)))
    (y : Y) (x : X) :
    opOfTensorDualCLM ι X Y hUnit0 Φ y x =
      Φ (TensorProduct.CompletedCrossnorm.tmul (gammaLambdaC ι X Y) x y) := by
  simp [opOfTensorDualCLM]

private theorem opOfTensorDualCLM_fin_bound
    (hUnit0 : ‖(Fact.out : HasFinSpanSeq ι).unitVec 0‖ = 1)
    (Φ : StrongDual 𝕜 (TensorProduct.CompletedCrossnorm (gammaLambdaC ι X Y)))
    (n : ℕ) (y : Fin n → Y) :
    ‖StrongSeqSpace.ofFin (koetheDualToSeqLM ι)
      (fun j ↦ opOfTensorDualCLM ι X Y hUnit0 Φ (y j))‖ ≤
      ‖Φ‖ * ‖MidSeqSpace.ofFin (ι := koetheDualToSeqLM ι) y‖ := by
  have : TensorProduct.IsUniformCrossnorm (gammaLambdaC ι X Y) :=
    instIsUniformCrossnormGammaLambdaC ι X Y hUnit0
  have : Fact (IsNormalSeqSpace (koetheDualToSeqLM ι)) := ⟨isNormalSeqSpace_koetheDualSpace ι⟩
  have : Fact (IsMonotoneSeqNorm (koetheDualToSeqLM ι)) :=
    ⟨isMonotoneSeqNorm_koetheDualSpace Fact.out⟩
  let w := StrongSeqSpace.ofFin (koetheDualToSeqLM ι)
    (fun j ↦ opOfTensorDualCLM ι X Y hUnit0 Φ (y j))
  rw [StrongSeqSpace.norm_def, KoetheDualSpace.norm_def]
  refine koetheDualNorm_le_of_forall fun e he ↦ ?_
  have he1 : ‖e‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using he
  have htsum : (∑' k, ‖ι e k‖ * ‖w.normElem.toSeq k‖) =
      ∑ j : Fin n, ‖ι e j.1‖ * ‖opOfTensorDualCLM ι X Y hUnit0 Φ (y j)‖ := by
    rw [tsum_eq_sum (s := Finset.range n)]
    · rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have h1 : w.normElem.toSeq j.1 = koetheDualToSeqLM ι w.normElem j.1 :=
        (koetheDualToSeqLM_apply ι w.normElem j.1).symm
      rw [h1, StrongSeqSpace.ι_normElem]
      dsimp only [w]
      rw [StrongSeqSpace.ofFin_toSeq, dite_eq_left j.2, RCLike.norm_ofReal,
        abs_of_nonneg (norm_nonneg _)]
    · intro k hk; rw [Finset.mem_range] at hk
      have h1 : w.normElem.toSeq k = koetheDualToSeqLM ι w.normElem k :=
        (koetheDualToSeqLM_apply ι w.normElem k).symm
      rw [h1, StrongSeqSpace.ι_normElem]
      dsimp only [w]
      rw [StrongSeqSpace.ofFin_toSeq, dite_eq_right hk, norm_zero, RCLike.ofReal_zero,
        norm_zero, mul_zero]
  rw [htsum]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp only [Finset.univ_eq_empty, Finset.sum_empty]; positivity
  · have hn_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn_pos
    have hex (j : Fin n) : ∃ xj : X, ‖xj‖ ≤ 1 ∧
        ‖opOfTensorDualCLM ι X Y hUnit0 Φ (y j)‖ ≤
          ‖opOfTensorDualCLM ι X Y hUnit0 Φ (y j) xj‖ +
            ε / ((n : ℝ) * (‖ι e j.1‖ + 1)) := by
      set δ := ε / ((n : ℝ) * (‖ι e j.1‖ + 1))
      have hδ : 0 < δ := by positivity
      rcases le_or_gt ‖opOfTensorDualCLM ι X Y hUnit0 Φ (y j)‖ δ with hsmall | hbig
      · exact ⟨0, by simp, by simp; linarith⟩
      · by_contra hnot; push Not at hnot
        have hle : ‖opOfTensorDualCLM ι X Y hUnit0 Φ (y j)‖ ≤
            ‖opOfTensorDualCLM ι X Y hUnit0 Φ (y j)‖ - δ := by
          refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun x ↦ ?_
          rcases eq_or_ne x 0 with rfl | hx0
          · simp
          · have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx0
            let u1 : X := ((‖x‖⁻¹ : ℝ) : 𝕜) • x
            have hu1 : ‖u1‖ ≤ 1 := by
              rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.2 hxpos.le),
                inv_mul_cancel₀ hxpos.ne']
            have hlt1 := hnot u1 hu1
            rw [map_smul, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.2 hxpos.le)]
              at hlt1
            have hlt2 : ‖x‖⁻¹ * ‖opOfTensorDualCLM ι X Y hUnit0 Φ (y j) x‖ <
                ‖opOfTensorDualCLM ι X Y hUnit0 Φ (y j)‖ - δ := lt_sub_iff_add_lt.2 hlt1
            rw [inv_mul_lt_iff₀ hxpos] at hlt2; linarith
        linarith
    choose xj hxj1 hxj_bound using hex
    let z : Fin n → 𝕜 := fun j ↦
      Φ (TensorProduct.CompletedCrossnorm.tmul (gammaLambdaC ι X Y) (xj j) (y j))
    let rot : Fin n → 𝕜 := fun j ↦
      if z j = 0 then (‖ι e j.1‖ : 𝕜) else ((‖ι e j.1‖ * ‖z j‖ : ℝ) : 𝕜) / z j
    have hrot_norm (j : Fin n) : ‖rot j‖ = ‖ι e j.1‖ := by
      dsimp only [rot]; split_ifs with hz
      · simp
      · rw [norm_div, RCLike.norm_ofReal, abs_of_nonneg (by positivity),
          mul_div_cancel_right₀ _ (norm_ne_zero_iff.2 hz)]
    have hrot_mul (j : Fin n) : rot j * z j = ((‖ι e j.1‖ * ‖z j‖ : ℝ) : 𝕜) := by
      dsimp only [rot]; split_ifs with hz
      · simp [hz]
      · rw [div_mul_cancel₀ _ hz]
    let x' : Fin n → X := fun j ↦ rot j • xj j
    have hx'_norm : ‖StrongSeqSpace.ofFin ι x'‖ ≤ 1 := by
      have hle : ∀ k, ‖ι (StrongSeqSpace.ofFin ι x').normElem k‖ ≤ ‖ι e k‖ := fun k ↦ by
        rw [StrongSeqSpace.ι_normElem]; dsimp only; rw [StrongSeqSpace.ofFin_toSeq]
        split_ifs with hk
        · simp only [x', RCLike.norm_ofReal, norm_smul, hrot_norm ⟨k, hk⟩]
          rw [abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
          exact mul_le_of_le_one_right (norm_nonneg _) (hxj1 ⟨k, hk⟩)
        · simp
      exact ((Fact.out : IsMonotoneSeqNorm ι).norm_le_of_forall_le hle).trans he1
    let u₀ : X ⊗[𝕜] Y := ∑ j : Fin n, x' j ⊗ₜ[𝕜] y j
    let u₀_compl : TensorProduct.CompletedCrossnorm (gammaLambdaC ι X Y) :=
      ∑ j : Fin n, TensorProduct.CompletedCrossnorm.tmul (gammaLambdaC ι X Y) (x' j) (y j)
    have hsum_coe (s : Finset (Fin n)) :
        (∑ j ∈ s, TensorProduct.CompletedCrossnorm.tmul (gammaLambdaC ι X Y) (x' j) (y j)) =
          ((⟨∑ j ∈ s, x' j ⊗ₜ[𝕜] y j⟩ : TensorProduct.WithCrossnorm (gammaLambdaC ι X Y)) :
            TensorProduct.CompletedCrossnorm (gammaLambdaC ι X Y)) := by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, ih,
          TensorProduct.CompletedCrossnorm.tmul_def, ← UniformSpace.Completion.coe_add,
          TensorProduct.WithCrossnorm.mk_add]
    have hu₀_norm : ‖u₀_compl‖ = gammaLambdaC ι X Y u₀ := by
      rw [show u₀_compl = ((⟨u₀⟩ : TensorProduct.WithCrossnorm (gammaLambdaC ι X Y)) :
          TensorProduct.CompletedCrossnorm (gammaLambdaC ι X Y)) from hsum_coe Finset.univ,
        UniformSpace.Completion.norm_coe, TensorProduct.WithCrossnorm.norm_def]
    have hsum_rot : (∑ j : Fin n, ‖ι e j.1‖ * ‖z j‖) ≤
        ‖Φ‖ * ‖MidSeqSpace.ofFin (ι := koetheDualToSeqLM ι) y‖ := by
      have hreal : ((∑ j : Fin n, ‖ι e j.1‖ * ‖z j‖ : ℝ) : 𝕜) = Φ u₀_compl := by
        rw [RCLike.ofReal_sum, map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← hrot_mul j]; simp [x', z, TensorProduct.CompletedCrossnorm.smul_tmul']
      calc ∑ j : Fin n, ‖ι e j.1‖ * ‖z j‖
          = ‖((∑ j : Fin n, ‖ι e j.1‖ * ‖z j‖ : ℝ) : 𝕜)‖ := by
              rw [RCLike.norm_ofReal, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)]
        _ = ‖Φ u₀_compl‖ := by rw [hreal]
        _ ≤ ‖Φ‖ * ‖u₀_compl‖ := Φ.le_opNorm u₀_compl
        _ = ‖Φ‖ * gammaLambdaC ι X Y u₀ := by rw [hu₀_norm]
        _ ≤ ‖Φ‖ * gammaLambda ι u₀ :=
            mul_le_mul_of_nonneg_left (gammaLambdaC_le_gammaLambda ι u₀) (norm_nonneg Φ)
        _ ≤ ‖Φ‖ * (‖StrongSeqSpace.ofFin ι x'‖ *
              ‖MidSeqSpace.ofFin (ι := koetheDualToSeqLM ι) y‖) :=
            mul_le_mul_of_nonneg_left (gammaLambda_le_of_sum_tmul ι x' y) (norm_nonneg Φ)
        _ ≤ ‖Φ‖ * (1 * ‖MidSeqSpace.ofFin (ι := koetheDualToSeqLM ι) y‖) := by gcongr
        _ = ‖Φ‖ * ‖MidSeqSpace.ofFin (ι := koetheDualToSeqLM ι) y‖ := by ring
    calc ∑ j : Fin n, ‖ι e j.1‖ * ‖opOfTensorDualCLM ι X Y hUnit0 Φ (y j)‖
        ≤ ∑ j : Fin n, ‖ι e j.1‖ *
            (‖opOfTensorDualCLM ι X Y hUnit0 Φ (y j) (xj j)‖ +
              ε / ((n : ℝ) * (‖ι e j.1‖ + 1))) :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hxj_bound j) (norm_nonneg _)
      _ ≤ (∑ j : Fin n, ‖ι e j.1‖ * ‖z j‖) + ∑ j : Fin n, ε / (n : ℝ) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [opOfTensorDualCLM_apply_apply, mul_add]
          gcongr
          have hdiv : ‖ι e j.1‖ * (ε / ((n : ℝ) * (‖ι e j.1‖ + 1))) =
              (ε / (n : ℝ)) * (‖ι e j.1‖ / (‖ι e j.1‖ + 1)) := by field_simp
          rw [hdiv]
          exact mul_le_of_le_one_right (by positivity)
            ((div_le_one (by positivity)).2 (by linarith))
      _ ≤ ‖Φ‖ * ‖MidSeqSpace.ofFin (ι := koetheDualToSeqLM ι) y‖ + ε := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            mul_div_cancel₀ _ hn_real.ne']
          exact add_le_add_left hsum_rot ε

/-- Every $\Phi \in (X \hat{\otimes}_{\gamma_\lambda^c} Y)^*$ induces an absolutely mid
$\lambda^\times$-summing operator $T_\Phi \in \Pi_{\lambda^\times}^{\mathrm{mid}}(Y, X^*)$
with $\pi_{\lambda^\times}^{\mathrm{mid}}(T_\Phi) \le \|\Phi\|$. -/
theorem opOfTensorDual_mem_absMidSummingOperators
    (hUnit0 : ‖(Fact.out : HasFinSpanSeq ι).unitVec 0‖ = 1)
    (Φ : StrongDual 𝕜 (TensorProduct.CompletedCrossnorm (gammaLambdaC ι X Y))) :
    opOfTensorDualCLM ι X Y hUnit0 Φ ∈
      absMidSummingOperators (koetheDualToSeqLM ι) Y (StrongDual 𝕜 X) ∧
      absMidSummingGauge (koetheDualToSeqLM ι) Y (StrongDual 𝕜 X)
        (opOfTensorDualCLM ι X Y hUnit0 Φ) ≤ ENNReal.ofReal ‖Φ‖ := by
  let ι' := koetheDualToSeqLM ι
  have : Fact (IsNormalSeqSpace ι') := ⟨isNormalSeqSpace_koetheDualSpace ι⟩
  have : Fact (IsMonotoneSeqNorm ι') := ⟨isMonotoneSeqNorm_koetheDualSpace Fact.out⟩
  have hFatou := hasFatouSeqProperty_koetheDualSpace (ι := ι)
  have hSpan' := hasFinSpanSeq_koetheDualSpace ι
  let T := opOfTensorDualCLM ι X Y hUnit0 Φ
  have hsN_bound (ySeq : MidSeqSpace ι' Y) (N : ℕ) :
      ‖StrongSeqSpace.ofFin ι' (fun i : Fin N ↦ T (ySeq.toSeq i))‖ ≤ ‖Φ‖ * ‖ySeq‖ := by
    have hyN : MidSeqSpace.ofFin (ι := ι') (fun i : Fin N ↦ ySeq.toSeq i) = ySeq.prefixSeq N := by
      ext k; simp [MidSeqSpace.ofFin_toSeq, MidSeqSpace.prefixSeq_toSeq]
    exact (opOfTensorDualCLM_fin_bound ι X Y hUnit0 Φ N (fun i : Fin N ↦ ySeq.toSeq i)).trans
      (mul_le_mul_of_nonneg_left (hyN ▸ ySeq.prefix_norm_le N) (norm_nonneg Φ))
  have hMaps : MapsMidToStrong ι' T := by
    rw [mapsMidToStrong_iff]; intro ySeq
    refine hFatou.mem_range_of_bddAbove hSpan' ⟨‖Φ‖ * ‖ySeq‖, ?_⟩
    rintro _ ⟨N, rfl⟩
    let sN : StrongSeqSpace ι' (StrongDual 𝕜 X) :=
      StrongSeqSpace.ofFin ι' (fun i : Fin N ↦ T (ySeq.toSeq i))
    have hsN_elem : sN.normElem =
        ∑ k ∈ Finset.range N, (‖T (ySeq.toSeq k)‖ : 𝕜) • hSpan'.unitVec k := by
      refine (isBKSpace_koetheDualSpace (ι := ι)).injective (funext fun k ↦ ?_)
      rw [StrongSeqSpace.ι_normElem, hSpan'.apply_sum_unitVec]; dsimp [sN]
      rw [StrongSeqSpace.ofFin_toSeq]; split_ifs <;> simp
    have hnorm_sN : ‖sN‖ = ‖∑ k ∈ Finset.range N, (‖T (ySeq.toSeq k)‖ : 𝕜) • hSpan'.unitVec k‖ := by
      rw [StrongSeqSpace.norm_def, hsN_elem]
    dsimp only; rw [← hnorm_sN]; exact hsN_bound ySeq N
  refine ⟨(mem_absMidSummingOperators_iff ι').2 hMaps, ?_⟩
  rw [absMidSummingGauge_eq_opENorm ι' hMaps]
  refine ContinuousLinearMap.opENorm_le_iff.2 fun ySeq ↦ ?_
  let sy := absMidSummingInducedCLM ι' hMaps ySeq
  have hbound_N (N : ℕ) :
      koetheDualNorm ι (fun k ↦ if k < N then sy.normElem.toSeq k else 0) ≤ ‖Φ‖ * ‖ySeq‖ := by
    let sN : StrongSeqSpace ι' (StrongDual 𝕜 X) :=
      StrongSeqSpace.ofFin ι' (fun i : Fin N ↦ T (ySeq.toSeq i))
    have hsN_eq : (fun k ↦ if k < N then sy.normElem.toSeq k else 0) = sN.normElem.toSeq := by
      ext k
      rw [← koetheDualToSeqLM_apply ι sy.normElem k, ← koetheDualToSeqLM_apply ι sN.normElem k,
        StrongSeqSpace.ι_normElem, StrongSeqSpace.ι_normElem]
      dsimp only [sy, sN]; rw [absMidSummingInducedCLM_toSeq, StrongSeqSpace.ofFin_toSeq]
      split_ifs <;> simp
    rw [hsN_eq, ← KoetheDualSpace.norm_def, ← StrongSeqSpace.norm_def]
    exact hsN_bound ySeq N
  have hsy_le : ‖sy‖ ≤ ‖Φ‖ * ‖ySeq‖ := by
    rw [StrongSeqSpace.norm_def, KoetheDualSpace.norm_def]
    exact (mem_koetheDual_and_norm_le_of_trunc Fact.out hbound_N).2
  calc ‖sy‖ₑ ≤ ENNReal.ofReal (‖Φ‖ * ‖ySeq‖) := by
        rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hsy_le
    _ = ENNReal.ofReal ‖Φ‖ * ‖ySeq‖ₑ := by
        rw [ENNReal.ofReal_mul (norm_nonneg Φ), ofReal_norm, ofReal_norm]

/-- The operator $T_\Phi \in \Pi_{\lambda^\times}^{\mathrm{mid}}(Y, X^*)$ associated to
$\Phi \in (X \hat{\otimes}_{\gamma_\lambda^c} Y)^*$ (Theorem 5.4). -/
noncomputable def opOfTensorDual
    (hUnit0 : ‖(Fact.out : HasFinSpanSeq ι).unitVec 0‖ = 1)
    (Φ : StrongDual 𝕜 (TensorProduct.CompletedCrossnorm (gammaLambdaC ι X Y))) :
    AbsMidSumming (koetheDualToSeqLM ι) Y (StrongDual 𝕜 X) :=
  { toContinuousLinearMap := opOfTensorDualCLM ι X Y hUnit0 Φ
    mem_finiteSubmodule :=
      OperatorGauge.mem_finiteSubmodule.2 <|
        (mem_absMidSummingOperators_iff_gauge_lt_top (koetheDualToSeqLM ι)
          (X := Y) (Y := StrongDual 𝕜 X)).1
          (opOfTensorDual_mem_absMidSummingOperators ι X Y hUnit0 Φ).1 }

theorem norm_opOfTensorDual_le
    (hUnit0 : ‖(Fact.out : HasFinSpanSeq ι).unitVec 0‖ = 1)
    (Φ : StrongDual 𝕜 (TensorProduct.CompletedCrossnorm (gammaLambdaC ι X Y))) :
    ‖opOfTensorDual ι X Y hUnit0 Φ‖ ≤ ‖Φ‖ := by
  dsimp only [opOfTensorDual]
  rw [norm_absMidSumming_def, ← ENNReal.toReal_ofReal (norm_nonneg Φ)]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (opOfTensorDual_mem_absMidSummingOperators ι X Y hUnit0 Φ).2

/-- **Theorem 5.4 (`Theorem \ref{gamma lambda and Pi lambda mid}`)**: Isometric isomorphism
$\Pi_{\lambda^\times}^{\mathrm{mid}}(Y, X^*) \simeq (X \hat{\otimes}_{\gamma_\lambda^c} Y)^*$
identifying $T$ with $\Phi_T(x \hat{\otimes} y) = \langle x, T y \rangle$ and preserving norms
$\|\Phi_T\| = \pi_{\lambda^\times}^{\mathrm{mid}}(T)$. -/
noncomputable def absMidSummingEquivTensorDual
    (hUnit0 : ‖(Fact.out : HasFinSpanSeq ι).unitVec 0‖ = 1) :
    AbsMidSumming (koetheDualToSeqLM ι) Y (StrongDual 𝕜 X) ≃ₗᵢ[𝕜]
      StrongDual 𝕜 (TensorProduct.CompletedCrossnorm (gammaLambdaC ι X Y)) :=
  have : TensorProduct.IsUniformCrossnorm (gammaLambdaC ι X Y) :=
    instIsUniformCrossnormGammaLambdaC ι X Y hUnit0
  { toFun := absMidDualFunctional ι X Y hUnit0
    invFun := opOfTensorDual ι X Y hUnit0
    left_inv T := by
      ext y x
      simp [opOfTensorDual, absMidDualFunctional_tmul]
    right_inv Φ := by
      refine TensorProduct.CompletedCrossnorm.continuousLinearMap_ext fun x y ↦ ?_
      simp [absMidDualFunctional_tmul, opOfTensorDual]
    map_add' T₁ T₂ := by
      refine TensorProduct.CompletedCrossnorm.continuousLinearMap_ext fun x y ↦ ?_
      simp [absMidDualFunctional_tmul]
    map_smul' c T := by
      refine TensorProduct.CompletedCrossnorm.continuousLinearMap_ext fun x y ↦ ?_
      simp [absMidDualFunctional_tmul]
    norm_map' T := by
      refine le_antisymm (norm_absMidDualFunctional_le ι X Y hUnit0 T) ?_
      have hleft : opOfTensorDual ι X Y hUnit0 (absMidDualFunctional ι X Y hUnit0 T) = T := by
        ext y x; simp [opOfTensorDual, absMidDualFunctional_tmul]
      calc ‖T‖ = ‖opOfTensorDual ι X Y hUnit0 (absMidDualFunctional ι X Y hUnit0 T)‖ := by
            rw [hleft]
        _ ≤ ‖absMidDualFunctional ι X Y hUnit0 T‖ :=
            norm_opOfTensorDual_le ι X Y hUnit0 _ }

end TensorDualityTheorem

end Papers.arxiv_2405_16846
