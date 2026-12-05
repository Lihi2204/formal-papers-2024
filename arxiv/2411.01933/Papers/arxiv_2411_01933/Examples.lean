/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filippo Bracci, Eva A. Gallardo-Gutiérrez,
   "Invariant subspaces for finite index shifts in Hardy spaces", arXiv:2411.01933,
   https://arxiv.org/abs/2411.01933. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_01933.SingularRank

/-!
# Worked Matrix Examples from Section 3

Examples 3.14, 3.18, and 3.19 of Bracci and Gallardo-Gutiérrez, *Invariant subspaces for finite
index shifts in Hardy spaces*, `arXiv:2411.01933`, illustrating `HasMatrixRank`, `IsGoodMultiIndex`,
`goodRowSet`, `goodMinorGcd`, `rankSubspace`, and `subspaceNAJ` on explicit $3 \times 3$ singular
matrices over $H^\infty(\mathbb{D})$.

## Main declarations

- `Papers.arxiv_2411_01933.ex314Matrix`, `Papers.arxiv_2411_01933.idx01`,
  `Papers.arxiv_2411_01933.idx02`, `Papers.arxiv_2411_01933.idx12`,
  `Papers.arxiv_2411_01933.idx0` (index embeddings in $\mathrm{Fin}\, 3$).
- `Papers.arxiv_2411_01933.example_3_14` (Example 3.14).
- `Papers.arxiv_2411_01933.ex318Matrix`, `Papers.arxiv_2411_01933.example_3_18` (Example 3.18).
- `Papers.arxiv_2411_01933.ex319Matrix`, `Papers.arxiv_2411_01933.example_3_19` (Example 3.19).
-/

public section
noncomputable section

namespace Papers.arxiv_2411_01933

open Complex DeBrangesRovnyak Matrix Metric Set Submodule TauCeti

/-! ### Helper multi-indices in $\mathrm{Fin}\, 3$ and inner-unit helpers -/

/-- The strictly increasing multi-index $\{0, 1\} \hookrightarrow_o \mathrm{Fin}\, 3$. -/
def idx01 : StrictlyInc 2 3 :=
  OrderEmbedding.ofStrictMono ![0, 1] (by decide)

/-- The strictly increasing multi-index $\{0, 2\} \hookrightarrow_o \mathrm{Fin}\, 3$. -/
def idx02 : StrictlyInc 2 3 :=
  OrderEmbedding.ofStrictMono ![0, 2] (by decide)

/-- The strictly increasing multi-index $\{1, 2\} \hookrightarrow_o \mathrm{Fin}\, 3$. -/
def idx12 : StrictlyInc 2 3 :=
  OrderEmbedding.ofStrictMono ![1, 2] (by decide)

/-- The strictly increasing multi-index $\{0\} \hookrightarrow_o \mathrm{Fin}\, 3$. -/
def idx0 : StrictlyInc 1 3 :=
  OrderEmbedding.ofStrictMono ![0] (by decide)

private lemma fin3_cases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  fin_cases x <;> simp

private lemma strictlyInc_two_three_cases (J : StrictlyInc 2 3) :
    J = idx01 ∨ J = idx02 ∨ J = idx12 := by
  have hlt : J 0 < J 1 := J.strictMono (by decide : (0 : Fin 2) < 1)
  rcases fin3_cases (J 0) with h0 | h0 | h0 <;> rcases fin3_cases (J 1) with h1 | h1 | h1
  · rw [h0, h1] at hlt; exact absurd hlt (by decide)
  · left; apply RelEmbedding.ext; intro i; fin_cases i <;> simp [idx01, h0, h1]
  · right; left; apply RelEmbedding.ext; intro i; fin_cases i <;> simp [idx02, h0, h1]
  · rw [h0, h1] at hlt; exact absurd hlt (by decide)
  · rw [h0, h1] at hlt; exact absurd hlt (by decide)
  · right; right; apply RelEmbedding.ext; intro i; fin_cases i <;> simp [idx12, h0, h1]
  · rw [h0, h1] at hlt; exact absurd hlt (by decide)
  · rw [h0, h1] at hlt; exact absurd hlt (by decide)
  · rw [h0, h1] at hlt; exact absurd hlt (by decide)

private lemma strictlyInc_one_three_cases (J : StrictlyInc 1 3) :
    J = idx0 ∨ J 0 = 1 ∨ J 0 = 2 := by
  rcases fin3_cases (J 0) with h0 | h0 | h0
  · left; apply RelEmbedding.ext; intro i; fin_cases i; simp [idx0, h0]
  · exact Or.inr (Or.inl h0)
  · exact Or.inr (Or.inr h0)

private lemma strictlyInc_three_eq_refl (S' : StrictlyInc 3 3) : S' = strictlyIncRefl 3 := by
  have h01 : (S' 0).val < (S' 1).val := S'.strictMono (by decide : (0 : Fin 3) < 1)
  have h12 : (S' 1).val < (S' 2).val := S'.strictMono (by decide : (1 : Fin 3) < 2)
  have h0 : (S' 0).val = 0 := by omega
  have h1 : (S' 1).val = 1 := by omega
  have h2 : (S' 2).val = 2 := by omega
  apply RelEmbedding.ext
  intro i
  fin_cases i <;> exact Fin.ext (by simp [h0, h1, h2])

private lemma isInner_ne_zero {φ : HInfty} (hφ : Complex.IsInnerElement φ) : φ ≠ 0 := by
  have := inner_pow_ne_zero hφ 1
  rwa [pow_one] at this

private lemma innerPart_of_isInner {φ : HInfty} (hφ : Complex.IsInnerElement φ) :
    ∃ u : Circle, innerPart (hInftyToHardy φ) = (u : ℂ) • φ := by
  have hne : hInftyToHardy φ ≠ 0 := mt hInftyToHardy_eq_zero_iff.mp (isInner_ne_zero hφ)
  have h1 : InnerDivides φ (innerPart (hInftyToHardy φ)) :=
    (innerDivides_innerPart_iff hne hφ).mpr
      (mem_innerRange_iff.mpr ⟨TauCeti.hardyBasis 0, (hInftyToHardy_def φ).symm⟩)
  have h2 : InnerDivides (innerPart (hInftyToHardy φ)) φ := by
    rw [innerDivides_iff_mem_innerRange (isInnerElement_innerPart hne) hφ]
    exact (innerDivides_innerPart_iff hne (isInnerElement_innerPart hne)).mp
      (InnerDivides.refl (isInnerElement_innerPart hne))
  exact (innerDivides_antisymm_iff hφ (isInnerElement_innerPart hne)).mp ⟨h1, h2⟩

private lemma reducedMatrix_eq_smul_of_isInvertible {d : ℕ} {A : MatrixHInfty d d}
    (hinv : IsInvertibleInner (matrixInnerGcd A)) :
    ∃ u : Circle, reducedMatrix A = (u : ℂ) • A := by
  rcases isInvertibleInner_iff.mp hinv with ⟨u, hu⟩
  refine ⟨u⁻¹, Matrix.ext fun j k ↦ ?_⟩
  have hmul := matrix_eq_matrixInnerGcd_mul_reducedMatrix A j k
  rw [hu, smul_mul_assoc, one_mul] at hmul
  rw [Matrix.smul_apply, hmul, smul_smul, Circle.coe_inv, inv_mul_cancel₀ (Circle.coe_ne_zero u),
    one_smul]

private lemma innerRange_smul_circle (u : Circle) (φ : HInfty) :
    innerRange ((u : ℂ) • φ) = innerRange φ := by
  ext f
  simp only [mem_innerRange_iff, analyticToeplitz_smul, smul_apply]
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨(u : ℂ) • h, map_smul (DeBrangesRovnyak.analyticToeplitz φ) (u : ℂ) h⟩
  · rintro ⟨h, rfl⟩
    refine ⟨((u⁻¹ : Circle) : ℂ) • h, ?_⟩
    rw [map_smul, smul_smul, Circle.coe_inv, mul_inv_cancel₀ (Circle.coe_ne_zero u), one_smul]

private lemma map_mulOp_smul_circle {d : ℕ} (u : Circle) (M : Submodule ℂ (HardySum d)) :
    M.map (mulOp d ((u : ℂ) • (1 : HInfty))).toLinearMap = M := by
  ext F
  simp only [Submodule.mem_map, ContinuousLinearMap.coe_coe, mulOp_smul, mulOp_one,
    smul_apply, one_apply_eq_self]
  constructor
  · rintro ⟨G, hG, rfl⟩; exact M.smul_mem _ hG
  · intro hF
    refine ⟨((u⁻¹ : Circle) : ℂ) • F, M.smul_mem _ hF, ?_⟩
    rw [smul_smul, Circle.coe_inv, mul_inv_cancel₀ (Circle.coe_ne_zero u), one_smul]

private lemma det_smul_circle_ne_zero_iff {m : ℕ} (u : Circle) (B : MatrixHInfty m m) :
    ((u : ℂ) • B).det ≠ 0 ↔ B.det ≠ 0 := by
  have hpow : ∀ n : ℕ, ((u : ℂ) • (1 : HInfty)) ^ n = ((u : ℂ) ^ n) • (1 : HInfty) := fun n ↦ by
    induction n with
    | zero => simp
    | succ k ih => rw [pow_succ, pow_succ, ih, smul_mul_smul_comm, mul_one]
  have hsmul : ((u : ℂ) • B).det = ((u : ℂ) ^ m) • B.det := by
    have h1 : (u : ℂ) • B = ((u : ℂ) • (1 : HInfty)) • B :=
      Matrix.ext fun i j ↦ by simp [Matrix.smul_apply]
    rw [h1, Matrix.det_smul, Fintype.card_fin, hpow m, smul_mul_assoc, one_mul]
  rw [hsmul, ne_eq, ne_eq]
  have hu : (u : ℂ) ^ m ≠ 0 := pow_ne_zero m (Circle.coe_ne_zero u)
  constructor
  · intro h h0; apply h; rw [h0, smul_zero]
  · intro h h0
    apply h
    have := congrArg (fun g : HInfty ↦ ((u : ℂ) ^ m)⁻¹ • g) h0
    simpa [smul_smul, inv_mul_cancel₀ hu] using this

private lemma hardySpace_ext_diskFunction {f g : TauCeti.HardySpace}
    (h : ∀ z ∈ Metric.ball (0 : ℂ) 1, f.diskFunction z = g.diskFunction z) : f = g :=
  sub_eq_zero.mp (by
    rw [← HardySpace.eqOn_diskFunction_zero_iff]
    intro z hz
    change (f - g).diskFunction z = 0
    rw [HardySpace.diskFunction_sub _ _ (mem_ball_zero_iff.mp hz), h z hz, sub_self])

/-! ### Example 3.14 -/

/-- The $3 \times 3$ matrix of Example 3.14:
$A = \begin{pmatrix} \phi & 0 & 0 \\ 0 & \varphi & \varphi \\ 0 & 1 & 1 \end{pmatrix}$. -/
def ex314Matrix (φ ψ : HInfty) : MatrixHInfty 3 3 :=
  !![φ, 0, 0; 0, ψ, ψ; 0, 1, 1]

/-- **Example 3.14** (`arXiv:2411.01933`): for inner $\phi, \varphi \in H^\infty(\mathbb{D})$, the
matrix $A = \mathrm{ex314Matrix}\, \phi\, \varphi$ has invertible inner gcd ($\hat A$ equals $A$
up to a unimodular constant), rank $2$, good multi-indices precisely $\{0, 1\}$ and $\{0, 2\}$,
and $\mathcal{J}_{J_1}(\hat A) = \mathcal{J}_{J_2}(\hat A) = \{\{0, 1\}, \{0, 2\}\}$. -/
theorem example_3_14 {φ ψ : HInfty} (hφ : Complex.IsInnerElement φ)
    (hψ : Complex.IsInnerElement ψ) :
    let A := ex314Matrix φ ψ
    IsInvertibleInner (matrixInnerGcd A) ∧
      HasMatrixRank A 2 ∧
      (∀ J : StrictlyInc 2 3, IsGoodMultiIndex A J ↔ J = idx01 ∨ J = idx02) ∧
      goodRowSet A idx01 = {idx01, idx02} ∧
      goodRowSet A idx02 = {idx01, idx02} := by
  intro A
  have h1_ne : (1 : HInfty) ≠ 0 := isInner_ne_zero isInnerElement_one
  have hA_ne : A ≠ 0 := fun h0 ↦ h1_ne (by
    have := congrFun (congrFun h0 2) 1
    simpa [A, ex314Matrix] using this)
  have hgcd_inv : IsInvertibleInner (matrixInnerGcd A) := by
    have hgcd := isInnerGcd_iff.mp (isInnerGcd_matrixInnerGcd hA_ne)
    have h21 : A 2 1 ≠ 0 := by simpa [A, ex314Matrix] using h1_ne
    have hdvd : InnerDivides (matrixInnerGcd A) (innerPart (hInftyToHardy (1 : HInfty))) := by
      have := hgcd.2.1 ⟨(2, 1), h21⟩
      simpa [A, ex314Matrix] using this
    obtain ⟨u, hu⟩ := innerPart_of_isInner isInnerElement_one
    have hdvd1 : InnerDivides (matrixInnerGcd A) 1 := by
      rw [innerDivides_iff_innerRange_le hgcd.1 isInnerElement_one]
      have hle := (innerDivides_iff_innerRange_le hgcd.1
        (isInnerElement_innerPart (mt hInftyToHardy_eq_zero_iff.mp h1_ne))).mp hdvd
      rw [hu, innerRange_smul_circle] at hle
      exact hle
    exact (isInvertibleInner_iff_innerRange_eq_top hgcd.1).mpr
      (top_le_iff.mp (((isInvertibleInner_iff_innerRange_eq_top isInnerElement_one).mp
        isInvertibleInner_one) ▸ (innerDivides_iff_innerRange_le hgcd.1 isInnerElement_one).mp
        hdvd1))
  obtain ⟨u, hred⟩ := reducedMatrix_eq_smul_of_isInvertible hgcd_inv
  have hdetA : A.det = 0 := Matrix.det_zero_of_column_eq (by decide : (1 : Fin 3) ≠ 2) (fun i ↦ by
    fin_cases i <;> simp [A, ex314Matrix])
  have hsub_01_01 : (A.submatrix idx01 idx01).det = φ * ψ := by
    rw [Matrix.det_fin_two]; simp [A, ex314Matrix, idx01]
  have hsub_01_02 : (A.submatrix idx01 idx02).det = φ * ψ := by
    rw [Matrix.det_fin_two]; simp [A, ex314Matrix, idx01, idx02]
  have hsub_02_01 : (A.submatrix idx02 idx01).det = φ := by
    rw [Matrix.det_fin_two]; simp [A, ex314Matrix, idx02, idx01]
  have hsub_02_02 : (A.submatrix idx02 idx02).det = φ := by
    rw [Matrix.det_fin_two]; simp [A, ex314Matrix, idx02]
  have hsub_12_01 : (A.submatrix idx12 idx01).det = 0 := by
    rw [Matrix.det_fin_two]; simp [A, ex314Matrix, idx12, idx01]
  have hsub_12_02 : (A.submatrix idx12 idx02).det = 0 := by
    rw [Matrix.det_fin_two]; simp [A, ex314Matrix, idx12, idx02]
  have hsub_any_12 : ∀ S : StrictlyInc 2 3, (A.submatrix S idx12).det = 0 := fun S ↦
    Matrix.det_zero_of_column_eq (by decide : (0 : Fin 2) ≠ 1) (fun i ↦ by
      rcases fin3_cases (S i) with h | h | h <;> simp [A, ex314Matrix, idx12, h])
  have hred_sub : ∀ S J : StrictlyInc 2 3,
      ((reducedMatrix A).submatrix S J).det ≠ 0 ↔ (A.submatrix S J).det ≠ 0 := fun S J ↦ by
    have heq : (reducedMatrix A).submatrix S J = (u : ℂ) • (A.submatrix S J) := by
      rw [hred]; exact Matrix.ext fun i j ↦ rfl
    rw [heq, det_smul_circle_ne_zero_iff]
  have hrank : HasMatrixRank A 2 := by
    rw [hasMatrixRank_iff_kronecker]
    refine ⟨idx02, idx01, ?_, fun S' J' _ _ ↦ ?_⟩
    · rw [hsub_02_01]; exact isInner_ne_zero hφ
    · rw [strictlyInc_three_eq_refl S', strictlyInc_three_eq_refl J']
      exact hdetA
  have hrow01 : goodRowSet A idx01 = {idx01, idx02} := by
    ext S
    rw [mem_goodRowSet_iff, hred_sub S idx01, Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases strictlyInc_two_three_cases S with rfl | rfl | rfl
    · simp [hsub_01_01, isInner_ne_zero (isInnerElement_mul hφ hψ)]
    · simp [hsub_02_01, isInner_ne_zero hφ]
    · have hne1 : idx12 ≠ idx01 := fun h ↦ by
        have := congrArg (fun e : StrictlyInc 2 3 ↦ e 0) h; simp [idx12, idx01] at this
      have hne2 : idx12 ≠ idx02 := fun h ↦ by
        have := congrArg (fun e : StrictlyInc 2 3 ↦ e 0) h; simp [idx12, idx02] at this
      simp [hsub_12_01, hne1, hne2]
  have hrow02 : goodRowSet A idx02 = {idx01, idx02} := by
    ext S
    rw [mem_goodRowSet_iff, hred_sub S idx02, Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases strictlyInc_two_three_cases S with rfl | rfl | rfl
    · simp [hsub_01_02, isInner_ne_zero (isInnerElement_mul hφ hψ)]
    · simp [hsub_02_02, isInner_ne_zero hφ]
    · have hne1 : idx12 ≠ idx01 := fun h ↦ by
        have := congrArg (fun e : StrictlyInc 2 3 ↦ e 0) h; simp [idx12, idx01] at this
      have hne2 : idx12 ≠ idx02 := fun h ↦ by
        have := congrArg (fun e : StrictlyInc 2 3 ↦ e 0) h; simp [idx12, idx02] at this
      simp [hsub_12_02, hne1, hne2]
  refine ⟨hgcd_inv, hrank, fun J ↦ ?_, hrow01, hrow02⟩
  rcases strictlyInc_two_three_cases J with rfl | rfl | rfl
  · rw [isGoodMultiIndex_def, hrow01]; simp
  · rw [isGoodMultiIndex_def, hrow02]; simp
  · have hne1 : idx12 ≠ idx01 := fun h ↦ by
      have := congrArg (fun e : StrictlyInc 2 3 ↦ e 0) h; simp [idx12, idx01] at this
    have hne2 : idx12 ≠ idx02 := fun h ↦ by
      have := congrArg (fun e : StrictlyInc 2 3 ↦ e 0) h; simp [idx12, idx02] at this
    simp only [isGoodMultiIndex_iff, hred_sub _ idx12, hsub_any_12, ne_eq, not_true_eq_false,
      exists_false, hne1, hne2, or_self]

/-! ### Example 3.18 -/

/-- The $3 \times 3$ diagonal matrix of Example 3.18:
$A = \mathrm{diag}(\phi, \varphi, 0)$. -/
def ex318Matrix (φ ψ : HInfty) : MatrixHInfty 3 3 :=
  !![φ, 0, 0; 0, ψ, 0; 0, 0, 0]

/-- **Example 3.18** (`arXiv:2411.01933`): for coprime inner
$\phi, \varphi \in H^\infty(\mathbb{D})$, the matrix $A = \mathrm{diag}(\phi, \varphi, 0)$ has rank
$2$, unique good multi-index $J = \{0, 1\}$, $\mathcal{J}_J(\hat A) = \{J\}$,
$\mathcal{R}(A) = H^2 e_1 \oplus H^2 e_2$, and
$\mathcal{N}_{A, J} = \phi H^2 e_1 \oplus \varphi H^2 e_2$. -/
theorem example_3_18 {φ ψ : HInfty} (hcop : AreCoprimeInner φ ψ) :
    let A := ex318Matrix φ ψ
    HasMatrixRank A 2 ∧
      (∀ J : StrictlyInc 2 3, IsGoodMultiIndex A J ↔ J = idx01) ∧
      goodRowSet A idx01 = {idx01} ∧
      (∀ F : HardySum 3, F ∈ rankSubspace A 2 ↔ F.ofLp 2 = 0) ∧
      (∀ F : HardySum 3, F ∈ subspaceNAJ A idx01 ↔
        F.ofLp 0 ∈ innerRange φ ∧ F.ofLp 1 ∈ innerRange ψ ∧ F.ofLp 2 = 0) := by
  intro A
  rcases areCoprimeInner_iff.mp hcop with ⟨hφ, hψ, hcop_gcd⟩
  have hcop_gcd' := isInnerGcd_iff.mp hcop_gcd
  have hφ_ne : φ ≠ 0 := isInner_ne_zero hφ
  have hψ_ne : ψ ≠ 0 := isInner_ne_zero hψ
  have hA_ne : A ≠ 0 := fun h0 ↦ hφ_ne (by
    have := congrFun (congrFun h0 0) 0; simpa [A, ex318Matrix] using this)
  have hgcd_inv : IsInvertibleInner (matrixInnerGcd A) := by
    have hgcd := isInnerGcd_iff.mp (isInnerGcd_matrixInnerGcd hA_ne)
    obtain ⟨u₁, hu₁⟩ := innerPart_of_isInner hφ
    obtain ⟨u₂, hu₂⟩ := innerPart_of_isInner hψ
    have hdvd_φ : InnerDivides (matrixInnerGcd A) φ := by
      have h00 : A 0 0 ≠ 0 := by simpa [A, ex318Matrix] using hφ_ne
      have hd := hgcd.2.1 ⟨(0, 0), h00⟩
      rw [innerDivides_iff_innerRange_le hgcd.1 hφ]
      have hle := (innerDivides_iff_innerRange_le hgcd.1
        (isInnerElement_innerPart (mt hInftyToHardy_eq_zero_iff.mp hφ_ne))).mp
        (by simpa [A, ex318Matrix] using hd)
      rwa [hu₁, innerRange_smul_circle] at hle
    have hdvd_ψ : InnerDivides (matrixInnerGcd A) ψ := by
      have h11 : A 1 1 ≠ 0 := by simpa [A, ex318Matrix] using hψ_ne
      have hd := hgcd.2.1 ⟨(1, 1), h11⟩
      rw [innerDivides_iff_innerRange_le hgcd.1 hψ]
      have hle := (innerDivides_iff_innerRange_le hgcd.1
        (isInnerElement_innerPart (mt hInftyToHardy_eq_zero_iff.mp hψ_ne))).mp
        (by simpa [A, ex318Matrix] using hd)
      rwa [hu₂, innerRange_smul_circle] at hle
    have hdvd1 : InnerDivides (matrixInnerGcd A) 1 :=
      hcop_gcd'.2.2 (matrixInnerGcd A) (fun i ↦ by fin_cases i <;> assumption)
    exact (isInvertibleInner_iff_innerRange_eq_top hgcd.1).mpr
      (top_le_iff.mp (((isInvertibleInner_iff_innerRange_eq_top isInnerElement_one).mp
        isInvertibleInner_one) ▸ (innerDivides_iff_innerRange_le hgcd.1 isInnerElement_one).mp
        hdvd1))
  obtain ⟨u, hred⟩ := reducedMatrix_eq_smul_of_isInvertible hgcd_inv
  have hdetA : A.det = 0 := by
    rw [Matrix.det_fin_three]; simp [A, ex318Matrix]
  have hsub_01_01 : (A.submatrix idx01 idx01).det = φ * ψ := by
    rw [Matrix.det_fin_two]; simp [A, ex318Matrix, idx01]
  have hsub_zero_of_ne : ∀ S J : StrictlyInc 2 3, (S ≠ idx01 ∨ J ≠ idx01) →
      (A.submatrix S J).det = 0 := by
    intro S J hne
    rcases strictlyInc_two_three_cases S with rfl | rfl | rfl <;>
      rcases strictlyInc_two_three_cases J with rfl | rfl | rfl
    · exact absurd rfl (by tauto)
    all_goals rw [Matrix.det_fin_two]; simp [A, ex318Matrix, idx01, idx02, idx12]
  have hred_sub : ∀ S J : StrictlyInc 2 3,
      ((reducedMatrix A).submatrix S J).det ≠ 0 ↔ (A.submatrix S J).det ≠ 0 := fun S J ↦ by
    have heq : (reducedMatrix A).submatrix S J = (u : ℂ) • (A.submatrix S J) := by
      rw [hred]; exact Matrix.ext fun i j ↦ rfl
    rw [heq, det_smul_circle_ne_zero_iff]
  have hrank : HasMatrixRank A 2 := by
    rw [hasMatrixRank_iff_kronecker]
    refine ⟨idx01, idx01, ?_, fun S' J' _ _ ↦ ?_⟩
    · rw [hsub_01_01]; exact isInner_ne_zero (isInnerElement_mul hφ hψ)
    · rw [strictlyInc_three_eq_refl S', strictlyInc_three_eq_refl J']; exact hdetA
  have hrow01 : goodRowSet A idx01 = {idx01} := by
    ext S
    rw [mem_goodRowSet_iff, hred_sub S idx01, Set.mem_singleton_iff]
    by_cases hS : S = idx01
    · subst hS; simp [hsub_01_01, isInner_ne_zero (isInnerElement_mul hφ hψ)]
    · simp [hS, hsub_zero_of_ne S idx01 (Or.inl hS)]
  have hgood : ∀ J : StrictlyInc 2 3, IsGoodMultiIndex A J ↔ J = idx01 := by
    intro J
    by_cases hJ : J = idx01
    · subst hJ; rw [isGoodMultiIndex_def, hrow01]; simp
    · simp only [isGoodMultiIndex_iff, hJ, iff_false, not_exists]
      intro S
      rw [hred_sub S J]
      simp [hsub_zero_of_ne S J (Or.inr hJ)]
  have hdet01_ne : ((reducedMatrix A).submatrix idx01 idx01).det ≠ 0 := by
    rw [hred_sub idx01 idx01, hsub_01_01]
    exact isInner_ne_zero (isInnerElement_mul hφ hψ)
  have hred_apply : ∀ i j : Fin 3, reducedMatrix A i j = (u : ℂ) • A i j := fun i j ↦ by
    rw [hred]; rfl
  have hdet_border : ∀ F : HardySum 3,
      detOp (minorBorderMatrix A idx01 (strictlyIncRefl 3)) 0 (strictlyIncRefl 3) F =
        ((u : ℂ) * (u : ℂ)) • DeBrangesRovnyak.analyticToeplitz (φ * ψ) (F.ofLp 2) := by
    intro F
    apply hardySpace_ext_diskFunction
    intro z hz
    have hw : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    rw [diskFunction_detOp _ _ _ _ hz, Matrix.det_fin_three, HardySpace.diskFunction_smul,
      diskFunction_analyticToeplitz _ _ hw, Complex.evalHInftyDisc_mul_of_mem _ _ hz]
    have h10 : minorBorderMatrix A idx01 (strictlyIncRefl 3) 1 0 = (u : ℂ) • φ := by
      change minorBorderMatrix A idx01 (strictlyIncRefl 3) (Fin.succ 0) 0 = _
      rw [minorBorderMatrix_succ, hred_apply]; simp [A, ex318Matrix, idx01]
    have h11 : minorBorderMatrix A idx01 (strictlyIncRefl 3) 1 1 = 0 := by
      change minorBorderMatrix A idx01 (strictlyIncRefl 3) (Fin.succ 0) 1 = _
      rw [minorBorderMatrix_succ, hred_apply]; simp [A, ex318Matrix, idx01]
    have h12 : minorBorderMatrix A idx01 (strictlyIncRefl 3) 1 2 = 0 := by
      change minorBorderMatrix A idx01 (strictlyIncRefl 3) (Fin.succ 0) 2 = _
      rw [minorBorderMatrix_succ, hred_apply]; simp [A, ex318Matrix, idx01]
    have h20 : minorBorderMatrix A idx01 (strictlyIncRefl 3) 2 0 = 0 := by
      change minorBorderMatrix A idx01 (strictlyIncRefl 3) (Fin.succ 1) 0 = _
      rw [minorBorderMatrix_succ, hred_apply]; simp [A, ex318Matrix, idx01]
    have h21 : minorBorderMatrix A idx01 (strictlyIncRefl 3) 2 1 = (u : ℂ) • ψ := by
      change minorBorderMatrix A idx01 (strictlyIncRefl 3) (Fin.succ 1) 1 = _
      rw [minorBorderMatrix_succ, hred_apply]; simp [A, ex318Matrix, idx01]
    have h22 : minorBorderMatrix A idx01 (strictlyIncRefl 3) 2 2 = 0 := by
      change minorBorderMatrix A idx01 (strictlyIncRefl 3) (Fin.succ 1) 2 = _
      rw [minorBorderMatrix_succ, hred_apply]; simp [A, ex318Matrix, idx01]
    simp only [Matrix.updateRow_self, Matrix.updateRow_ne (by decide : (1 : Fin 3) ≠ 0),
      Matrix.updateRow_ne (by decide : (2 : Fin 3) ≠ 0), matrixEval_apply,
      h10, h11, h12, h20, h21, h22, RelEmbedding.refl_apply,
      Complex.evalHInftyDisc_smul, Complex.evalHInftyDisc_zero]
    ring
  have hR : ∀ F : HardySum 3, F ∈ rankSubspace A 2 ↔ F.ofLp 2 = 0 := by
    intro F
    rw [mem_rankSubspace_iff_bordering hrank hdet01_ne]
    constructor
    · intro hbord
      have h0 := hbord (strictlyIncRefl 3) (by intro x _; exact ⟨x, rfl⟩)
      rw [hdet_border F] at h0
      have hu2 : ((u : ℂ) * (u : ℂ)) ≠ 0 :=
        mul_ne_zero (Circle.coe_ne_zero u) (Circle.coe_ne_zero u)
      have h1 : DeBrangesRovnyak.analyticToeplitz (φ * ψ) (F.ofLp 2) = 0 :=
        (smul_eq_zero.mp h0).resolve_left hu2
      by_contra hF2
      exact analyticToeplitz_apply_ne_zero (isInner_ne_zero (isInnerElement_mul hφ hψ)) hF2 h1
    · intro hF2 J _
      rw [strictlyInc_three_eq_refl J, hdet_border F, hF2, map_zero, smul_zero]
  have hgood_idx : IsGoodMultiIndex A idx01 := isGoodMultiIndex_iff.mpr ⟨idx01, hdet01_ne⟩
  have hmem_sing : idx01 ∈ goodRowSet A idx01 := mem_goodRowSet_iff.mpr hdet01_ne
  have hgcd_minor_range : innerRange (goodMinorGcd A idx01) = innerRange (φ * ψ) := by
    have hdet_red01 : ((reducedMatrix A).submatrix idx01 idx01).det =
        ((u : ℂ) * (u : ℂ)) • (φ * ψ) := by
      rw [Matrix.det_fin_two, Matrix.submatrix_apply, Matrix.submatrix_apply,
        Matrix.submatrix_apply, Matrix.submatrix_apply, hred_apply, hred_apply, hred_apply,
        hred_apply]
      simp [A, ex318Matrix, idx01, smul_smul]
    have hg := isInnerGcd_iff.mp (isInnerGcd_goodMinorGcd hgood_idx)
    have hφψ_in : Complex.IsInnerElement (φ * ψ) := isInnerElement_mul hφ hψ
    have hu2_in : Complex.IsInnerElement (((u : ℂ) * (u : ℂ)) • (φ * ψ)) := by
      have hsm : ((u : ℂ) * (u : ℂ)) • (φ * ψ) = ((u * u : Circle) : ℂ) • (φ * ψ) := by
        simp [Circle.coe_mul]
      rw [hsm]
      have h1 := IsInvertibleInner.isInnerElement
        (isInvertibleInner_iff.mpr ⟨u * u, rfl⟩)
      have h2 := isInnerElement_mul h1 hφψ_in
      simpa [smul_mul_assoc] using h2
    obtain ⟨v, hv⟩ := innerPart_of_isInner hu2_in
    have hdvd1 : InnerDivides (goodMinorGcd A idx01)
        (innerPart (hInftyToHardy ((reducedMatrix A).submatrix idx01 idx01).det)) :=
      hg.2.1 ⟨idx01, hmem_sing⟩
    have hdvd2 : InnerDivides
        (innerPart (hInftyToHardy ((reducedMatrix A).submatrix idx01 idx01).det))
        (goodMinorGcd A idx01) := by
      refine hg.2.2 _ fun S ↦ ?_
      have hS_eq : S.1 = idx01 := Set.mem_singleton_iff.mp (hrow01 ▸ S.2)
      have hSeq : S = ⟨idx01, hmem_sing⟩ := Subtype.ext hS_eq
      rw [hSeq]
      exact InnerDivides.refl (isInnerElement_innerPart (mt hInftyToHardy_eq_zero_iff.mp hdet01_ne))
    have hrange_eq : innerRange (goodMinorGcd A idx01) =
        innerRange (innerPart (hInftyToHardy ((reducedMatrix A).submatrix idx01 idx01).det)) :=
      le_antisymm
        ((innerDivides_iff_innerRange_le
          (isInnerElement_innerPart (mt hInftyToHardy_eq_zero_iff.mp hdet01_ne)) hg.1).mp hdvd2)
        ((innerDivides_iff_innerRange_le hg.1
          (isInnerElement_innerPart (mt hInftyToHardy_eq_zero_iff.mp hdet01_ne))).mp hdvd1)
    rw [hrange_eq, hdet_red01, hv, innerRange_smul_circle]
    have hsm : ((u : ℂ) * (u : ℂ)) • (φ * ψ) = ((u * u : Circle) : ℂ) • (φ * ψ) := by
      simp [Circle.coe_mul]
    rw [hsm, innerRange_smul_circle]
  have hdet_j0 : ∀ F : HardySum 3,
      detOp ((reducedMatrix A).submatrix idx01 idx01) 0 idx01 F =
        (u : ℂ) • DeBrangesRovnyak.analyticToeplitz ψ (F.ofLp 0) := by
    intro F
    apply hardySpace_ext_diskFunction
    intro z hz
    have hw : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    rw [diskFunction_detOp _ _ _ _ hz, Matrix.det_fin_two, HardySpace.diskFunction_smul,
      diskFunction_analyticToeplitz _ _ hw]
    have h10 : ((reducedMatrix A).submatrix idx01 idx01) 1 0 = 0 := by
      rw [Matrix.submatrix_apply, hred_apply]; simp [A, ex318Matrix, idx01]
    have h11 : ((reducedMatrix A).submatrix idx01 idx01) 1 1 = (u : ℂ) • ψ := by
      rw [Matrix.submatrix_apply, hred_apply]; simp [A, ex318Matrix, idx01]
    simp only [Matrix.updateRow_self, Matrix.updateRow_ne (by decide : (1 : Fin 2) ≠ 0),
      matrixEval_apply, h10, h11, Complex.evalHInftyDisc_smul, Complex.evalHInftyDisc_zero]
    simp only [idx01, OrderEmbedding.coe_ofStrictMono, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hdet_j1 : ∀ F : HardySum 3,
      detOp ((reducedMatrix A).submatrix idx01 idx01) 1 idx01 F =
        (u : ℂ) • DeBrangesRovnyak.analyticToeplitz φ (F.ofLp 1) := by
    intro F
    apply hardySpace_ext_diskFunction
    intro z hz
    have hw : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    rw [diskFunction_detOp _ _ _ _ hz, Matrix.det_fin_two, HardySpace.diskFunction_smul,
      diskFunction_analyticToeplitz _ _ hw]
    have h00 : ((reducedMatrix A).submatrix idx01 idx01) 0 0 = (u : ℂ) • φ := by
      rw [Matrix.submatrix_apply, hred_apply]; simp [A, ex318Matrix, idx01]
    have h01 : ((reducedMatrix A).submatrix idx01 idx01) 0 1 = 0 := by
      rw [Matrix.submatrix_apply, hred_apply]; simp [A, ex318Matrix, idx01]
    simp only [Matrix.updateRow_self, Matrix.updateRow_ne (by decide : (0 : Fin 2) ≠ 1),
      matrixEval_apply, h00, h01, Complex.evalHInftyDisc_smul, Complex.evalHInftyDisc_zero]
    simp only [idx01, OrderEmbedding.coe_ofStrictMono, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hNAJ : ∀ F : HardySum 3, F ∈ subspaceNAJ A idx01 ↔
      F.ofLp 0 ∈ innerRange φ ∧ F.ofLp 1 ∈ innerRange ψ ∧ F.ofLp 2 = 0 := by
    intro F
    rw [subspaceNAJ_def]
    rcases isInvertibleInner_iff.mp hgcd_inv with ⟨u₀, hu₀⟩
    rw [hu₀, map_mulOp_smul_circle, Submodule.mem_inf, hR F]
    simp only [Submodule.mem_iInf, Submodule.mem_comap, ContinuousLinearMap.coe_coe,
      hgcd_minor_range]
    have hsmul_mem : ∀ (V : Submodule ℂ TauCeti.HardySpace) (f : TauCeti.HardySpace),
        (u : ℂ) • f ∈ V ↔ f ∈ V := fun V f ↦
      ⟨fun h ↦ by
        have := V.smul_mem ((u⁻¹ : Circle) : ℂ) h
        rwa [smul_smul, Circle.coe_inv, inv_mul_cancel₀ (Circle.coe_ne_zero u), one_smul] at this,
      fun h ↦ V.smul_mem (u : ℂ) h⟩
    have hcancel_ψ : ∀ f : TauCeti.HardySpace,
        DeBrangesRovnyak.analyticToeplitz ψ f ∈ innerRange (φ * ψ) ↔ f ∈ innerRange φ := by
      intro f
      simp only [mem_innerRange_iff]
      constructor
      · rintro ⟨h, hh⟩
        refine ⟨h, (isometry_analyticToeplitz_of_isInner hψ).injective ?_⟩
        rw [← ContinuousLinearMap.comp_apply, ← analyticToeplitz_mul, mul_comm ψ φ]
        exact hh
      · rintro ⟨h, rfl⟩
        refine ⟨h, ?_⟩
        rw [mul_comm φ ψ, analyticToeplitz_mul, ContinuousLinearMap.comp_apply]
    have hcancel_φ : ∀ f : TauCeti.HardySpace,
        DeBrangesRovnyak.analyticToeplitz φ f ∈ innerRange (φ * ψ) ↔ f ∈ innerRange ψ := by
      intro f
      simp only [mem_innerRange_iff]
      constructor
      · rintro ⟨h, hh⟩
        refine ⟨h, (isometry_analyticToeplitz_of_isInner hφ).injective ?_⟩
        rw [← ContinuousLinearMap.comp_apply, ← analyticToeplitz_mul]
        exact hh
      · rintro ⟨h, rfl⟩
        refine ⟨h, ?_⟩
        rw [analyticToeplitz_mul, ContinuousLinearMap.comp_apply]
    constructor
    · rintro ⟨hall, hF2⟩
      have h0 := hall ⟨idx01, hmem_sing⟩ 0
      have h1 := hall ⟨idx01, hmem_sing⟩ 1
      rw [hdet_j0 F, hsmul_mem, hcancel_ψ] at h0
      rw [hdet_j1 F, hsmul_mem, hcancel_φ] at h1
      exact ⟨h0, h1, hF2⟩
    · rintro ⟨h0, h1, hF2⟩
      refine ⟨fun S j ↦ ?_, hF2⟩
      have hS_eq : S.1 = idx01 := Set.mem_singleton_iff.mp (hrow01 ▸ S.2)
      have hSeq : S = ⟨idx01, hmem_sing⟩ := Subtype.ext hS_eq
      rw [hSeq]
      fin_cases j
      · change detOp ((reducedMatrix A).submatrix idx01 idx01) 0 idx01 F ∈ innerRange (φ * ψ)
        rw [hdet_j0 F, hsmul_mem, hcancel_ψ]; exact h0
      · change detOp ((reducedMatrix A).submatrix idx01 idx01) 1 idx01 F ∈ innerRange (φ * ψ)
        rw [hdet_j1 F, hsmul_mem, hcancel_φ]; exact h1
  exact ⟨hrank, hgood, hrow01, hR, hNAJ⟩

/-! ### Example 3.19 -/

/-- The $3 \times 3$ rank-$1$ matrix of Example 3.19:
$A = \mathrm{diag}(1, 0, 0)$. -/
def ex319Matrix : MatrixHInfty 3 3 :=
  !![1, 0, 0; 0, 0, 0; 0, 0, 0]

/-- **Example 3.19** (`arXiv:2411.01933`): $A = \mathrm{diag}(1, 0, 0)$ has rank $1$, unique good
multi-index $J = \{0\}$, $\mathcal{J}_J(\hat A) = \{J\}$, invertible $\varphi_{J, A}$,
and $\mathcal{R}(A) = \mathcal{N}_{A, J} = H^2(\mathbb{D}) \e_1$. -/
theorem example_3_19 :
    let A := ex319Matrix
    HasMatrixRank A 1 ∧
      (∀ J : StrictlyInc 1 3, IsGoodMultiIndex A J ↔ J = idx0) ∧
      goodRowSet A idx0 = {idx0} ∧
      IsInvertibleInner (goodMinorGcd A idx0) ∧
      (∀ F : HardySum 3, F ∈ rankSubspace A 1 ↔ F.ofLp 1 = 0 ∧ F.ofLp 2 = 0) ∧
      (∀ F : HardySum 3, F ∈ subspaceNAJ A idx0 ↔ F.ofLp 1 = 0 ∧ F.ofLp 2 = 0) := by
  intro A
  have h1_ne : (1 : HInfty) ≠ 0 := isInner_ne_zero isInnerElement_one
  have hA_ne : A ≠ 0 := fun h0 ↦ h1_ne (by
    have := congrFun (congrFun h0 0) 0; simpa [A, ex319Matrix] using this)
  have hgcd_inv : IsInvertibleInner (matrixInnerGcd A) := by
    have hgcd := isInnerGcd_iff.mp (isInnerGcd_matrixInnerGcd hA_ne)
    have h00 : A 0 0 ≠ 0 := by simpa [A, ex319Matrix] using h1_ne
    have hdvd : InnerDivides (matrixInnerGcd A) (innerPart (hInftyToHardy (1 : HInfty))) := by
      have := hgcd.2.1 ⟨(0, 0), h00⟩
      simpa [A, ex319Matrix] using this
    obtain ⟨u, hu⟩ := innerPart_of_isInner isInnerElement_one
    have hdvd1 : InnerDivides (matrixInnerGcd A) 1 := by
      rw [innerDivides_iff_innerRange_le hgcd.1 isInnerElement_one]
      have hle := (innerDivides_iff_innerRange_le hgcd.1
        (isInnerElement_innerPart (mt hInftyToHardy_eq_zero_iff.mp h1_ne))).mp hdvd
      rwa [hu, innerRange_smul_circle] at hle
    exact (isInvertibleInner_iff_innerRange_eq_top hgcd.1).mpr
      (top_le_iff.mp (((isInvertibleInner_iff_innerRange_eq_top isInnerElement_one).mp
        isInvertibleInner_one) ▸ (innerDivides_iff_innerRange_le hgcd.1 isInnerElement_one).mp
        hdvd1))
  obtain ⟨u, hred⟩ := reducedMatrix_eq_smul_of_isInvertible hgcd_inv
  have hred_apply : ∀ i j : Fin 3, reducedMatrix A i j = (u : ℂ) • A i j := fun i j ↦ by
    rw [hred]; rfl
  have hsub1 : (A.submatrix idx0 idx0).det = 1 := by
    rw [Matrix.det_fin_one]; simp [A, ex319Matrix, idx0]
  have hsub2_zero : ∀ S' J' : StrictlyInc 2 3, (A.submatrix S' J').det = 0 := by
    intro S' J'
    rcases strictlyInc_two_three_cases S' with rfl | rfl | rfl <;>
      rcases strictlyInc_two_three_cases J' with rfl | rfl | rfl <;>
      (rw [Matrix.det_fin_two]; simp [A, ex319Matrix, idx01, idx02, idx12])
  have hrank : HasMatrixRank A 1 := by
    rw [hasMatrixRank_iff_kronecker]
    refine ⟨idx0, idx0, ?_, fun S' J' _ _ ↦ hsub2_zero S' J'⟩
    rw [hsub1]; exact h1_ne
  have hred_sub1 : ∀ S J : StrictlyInc 1 3,
      ((reducedMatrix A).submatrix S J).det ≠ 0 ↔ (A.submatrix S J).det ≠ 0 := fun S J ↦ by
    have heq : (reducedMatrix A).submatrix S J = (u : ℂ) • (A.submatrix S J) := by
      rw [hred]; exact Matrix.ext fun i j ↦ rfl
    rw [heq, det_smul_circle_ne_zero_iff]
  have hsub1_zero_of_ne : ∀ S J : StrictlyInc 1 3, (S ≠ idx0 ∨ J ≠ idx0) →
      (A.submatrix S J).det = 0 := by
    intro S J hne
    rw [Matrix.det_fin_one, Matrix.submatrix_apply]
    rcases strictlyInc_one_three_cases S with rfl | hS1 | hS2 <;>
      rcases strictlyInc_one_three_cases J with rfl | hJ1 | hJ2
    · exact absurd rfl (by tauto)
    · simp [A, ex319Matrix, idx0, hJ1]
    · simp [A, ex319Matrix, idx0, hJ2]
    · simp [A, ex319Matrix, idx0, hS1]
    · simp [A, ex319Matrix, hS1, hJ1]
    · simp [A, ex319Matrix, hS1, hJ2]
    · simp [A, ex319Matrix, idx0, hS2]
    · simp [A, ex319Matrix, hS2, hJ1]
    · simp [A, ex319Matrix, hS2, hJ2]
  have hrow0 : goodRowSet A idx0 = {idx0} := by
    ext S
    rw [mem_goodRowSet_iff, hred_sub1 S idx0, Set.mem_singleton_iff]
    by_cases hS : S = idx0
    · subst hS; rw [hsub1]; exact iff_of_true h1_ne rfl
    · rw [hsub1_zero_of_ne S idx0 (Or.inl hS)]; exact iff_of_false (not_not.mpr rfl) hS
  have hgood : ∀ J : StrictlyInc 1 3, IsGoodMultiIndex A J ↔ J = idx0 := by
    intro J
    by_cases hJ : J = idx0
    · subst hJ; rw [isGoodMultiIndex_def, hrow0]; simp
    · rw [isGoodMultiIndex_iff]
      refine iff_of_false ?_ hJ
      rintro ⟨S, hS⟩
      rw [hred_sub1 S J, hsub1_zero_of_ne S J (Or.inr hJ)] at hS
      exact hS rfl
  have hdet0_ne : ((reducedMatrix A).submatrix idx0 idx0).det ≠ 0 := by
    rw [hred_sub1 idx0 idx0, hsub1]; exact h1_ne
  have hgood_idx0 : IsGoodMultiIndex A idx0 := isGoodMultiIndex_iff.mpr ⟨idx0, hdet0_ne⟩
  have hmem_sing0 : idx0 ∈ goodRowSet A idx0 := mem_goodRowSet_iff.mpr hdet0_ne
  have hminor_inv : IsInvertibleInner (goodMinorGcd A idx0) := by
    have hg := isInnerGcd_iff.mp (isInnerGcd_goodMinorGcd hgood_idx0)
    have hdet_red0 : ((reducedMatrix A).submatrix idx0 idx0).det = (u : ℂ) • (1 : HInfty) := by
      rw [Matrix.det_fin_one, Matrix.submatrix_apply, hred_apply]
      simp [A, ex319Matrix, idx0]
    have hu_in : Complex.IsInnerElement ((u : ℂ) • (1 : HInfty)) :=
      IsInvertibleInner.isInnerElement (isInvertibleInner_iff.mpr ⟨u, rfl⟩)
    obtain ⟨v, hv⟩ := innerPart_of_isInner hu_in
    have hdvd := hg.2.1 ⟨idx0, hmem_sing0⟩
    have hle := (innerDivides_iff_innerRange_le hg.1
      (isInnerElement_innerPart (mt hInftyToHardy_eq_zero_iff.mp hdet0_ne))).mp hdvd
    rw [hdet_red0, hv, innerRange_smul_circle, innerRange_smul_circle,
      (isInvertibleInner_iff_innerRange_eq_top isInnerElement_one).mp isInvertibleInner_one] at hle
    exact (isInvertibleInner_iff_innerRange_eq_top hg.1).mpr (top_le_iff.mp hle)
  have hdet_01 : ∀ F : HardySum 3,
      detOp (minorBorderMatrix A idx0 idx01) 0 idx01 F = (-(u : ℂ)) • F.ofLp 1 := by
    intro F
    apply hardySpace_ext_diskFunction
    intro z hz
    rw [diskFunction_detOp _ _ _ _ hz, Matrix.det_fin_two, HardySpace.diskFunction_smul]
    have h10 : minorBorderMatrix A idx0 idx01 1 0 = (u : ℂ) • (1 : HInfty) := by
      change minorBorderMatrix A idx0 idx01 (Fin.succ 0) 0 = _
      rw [minorBorderMatrix_succ, hred_apply]
      simp [A, ex319Matrix, idx0, idx01]
    have h11 : minorBorderMatrix A idx0 idx01 1 1 = 0 := by
      change minorBorderMatrix A idx0 idx01 (Fin.succ 0) 1 = _
      rw [minorBorderMatrix_succ, hred_apply]
      simp [A, ex319Matrix, idx0, idx01]
    simp only [Matrix.updateRow_self, Matrix.updateRow_ne (by decide : (1 : Fin 2) ≠ 0),
      matrixEval_apply, h10, h11, Complex.evalHInftyDisc_smul,
      Complex.evalHInftyDisc_one_of_mem hz, Complex.evalHInftyDisc_zero]
    simp only [idx01, OrderEmbedding.coe_ofStrictMono, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hdet_02 : ∀ F : HardySum 3,
      detOp (minorBorderMatrix A idx0 idx02) 0 idx02 F = (-(u : ℂ)) • F.ofLp 2 := by
    intro F
    apply hardySpace_ext_diskFunction
    intro z hz
    rw [diskFunction_detOp _ _ _ _ hz, Matrix.det_fin_two, HardySpace.diskFunction_smul]
    have h10 : minorBorderMatrix A idx0 idx02 1 0 = (u : ℂ) • (1 : HInfty) := by
      change minorBorderMatrix A idx0 idx02 (Fin.succ 0) 0 = _
      rw [minorBorderMatrix_succ, hred_apply]
      simp [A, ex319Matrix, idx0, idx02]
    have h11 : minorBorderMatrix A idx0 idx02 1 1 = 0 := by
      change minorBorderMatrix A idx0 idx02 (Fin.succ 0) 1 = _
      rw [minorBorderMatrix_succ, hred_apply]
      simp [A, ex319Matrix, idx0, idx02]
    simp only [Matrix.updateRow_self, Matrix.updateRow_ne (by decide : (1 : Fin 2) ≠ 0),
      matrixEval_apply, h10, h11, Complex.evalHInftyDisc_smul,
      Complex.evalHInftyDisc_one_of_mem hz, Complex.evalHInftyDisc_zero]
    simp only [idx02, OrderEmbedding.coe_ofStrictMono, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hR : ∀ F : HardySum 3, F ∈ rankSubspace A 1 ↔ F.ofLp 1 = 0 ∧ F.ofLp 2 = 0 := by
    intro F
    rw [mem_rankSubspace_iff_bordering hrank hdet0_ne]
    have hnu : -(u : ℂ) ≠ 0 := neg_ne_zero.mpr (Circle.coe_ne_zero u)
    constructor
    · intro hbord
      have h1 := hbord idx01 (by rintro _ ⟨i, rfl⟩; fin_cases i; exact ⟨0, rfl⟩)
      have h2 := hbord idx02 (by rintro _ ⟨i, rfl⟩; fin_cases i; exact ⟨0, rfl⟩)
      rw [hdet_01 F] at h1
      rw [hdet_02 F] at h2
      exact ⟨(smul_eq_zero.mp h1).resolve_left hnu, (smul_eq_zero.mp h2).resolve_left hnu⟩
    · rintro ⟨h1, h2⟩ J hJ
      rcases strictlyInc_two_three_cases J with rfl | rfl | rfl
      · rw [hdet_01 F, h1, smul_zero]
      · rw [hdet_02 F, h2, smul_zero]
      · exfalso
        have h0_mem : (0 : Fin 3) ∈ Set.range idx12 := hJ ⟨0, rfl⟩
        rcases h0_mem with ⟨i, hi⟩
        fin_cases i <;> simp [idx12] at hi
  have hNAJ : ∀ F : HardySum 3, F ∈ subspaceNAJ A idx0 ↔ F.ofLp 1 = 0 ∧ F.ofLp 2 = 0 := by
    intro F
    rw [subspaceNAJ_def]
    rcases isInvertibleInner_iff.mp hgcd_inv with ⟨u₀, hu₀⟩
    have htop : innerRange (goodMinorGcd A idx0) = ⊤ :=
      (isInvertibleInner_iff_innerRange_eq_top (isInnerElement_goodMinorGcd hgood_idx0)).mp
        hminor_inv
    rw [hu₀, map_mulOp_smul_circle, Submodule.mem_inf, hR F]
    simp [htop]
  exact ⟨hrank, hgood, hrow0, hminor_inv, hR, hNAJ⟩

end Papers.arxiv_2411_01933

end
end
