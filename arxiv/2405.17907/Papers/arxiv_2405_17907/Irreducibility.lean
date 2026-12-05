module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viktor Abramov, "Biunits of ternary algebra
   of hypermatrices", arXiv:2405.17907v1, https://arxiv.org/abs/2405.17907v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_17907.Subspaces
public import Mathlib.RepresentationTheory.Irreducible

import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic

/-!
# Irreducibility of $\mathrm{SO}(3)$ Weight Subspaces on $\mathfrak{T}^3$

Proves that the $\mathrm{SO}(3)$-subrepresentations on $\mathfrak{T}^3_0$ ($\dim = 1$),
$\mathfrak{T}^{3,\bar q}_2$ ($\dim = 5$), $\mathfrak{T}^{3,q}_2$ ($\dim = 5$), and
$\mathfrak{T}^3_3$ ($\dim = 7$) are irreducible (`Representation.IsIrreducible`), and establishes
the threefold irreducible weight-$1$ decomposition of $\mathfrak{T}^3_1$ ($\dim = 9 = 3 + 3 + 3$)
into three copies of the standard $3$-dimensional $\mathrm{SO}(3)$ representation.

## Main declarations

* `tens3`, `vecHerm`: rank-one third-order tensors $u \otimes v \otimes w$ and standard
  Hermitian inner product on $\mathbb{C}^3$.
* `subspaceW0_isIrreducible`, `subspaceW2QConj_isIrreducible`, `subspaceW2Q_isIrreducible`,
  `subspaceW3_isIrreducible`: irreducibility of $\mathfrak{T}^3_0$, $\mathfrak{T}^{3,\bar q}_2$,
  $\mathfrak{T}^{3,q}_2$, and $\mathfrak{T}^3_3$.
* `so3StdRep`, `so3StdRep_isIrreducible`: standard $3$-dimensional complex $\mathrm{SO}(3)$
  representation on $\mathbb{C}^3$ and its irreducibility.
* `subspaceW1Comp₁`, `subspaceW1Comp₂`, `subspaceW1Comp₃`, `finrank_subspaceW1Comp₁`,
  `finrank_subspaceW1Comp₂`, `finrank_subspaceW1Comp₃`: the three $3$-dimensional irreducible
  weight-$1$ subrepresentations of $\mathfrak{T}^3_1$, their equivariant isomorphisms with
  `so3StdRep`, and the internal direct-sum decomposition `isInternal_w1CompInW1`.

## Source correspondence

* `Abramov_hypermatrices.tex`:
  - Invariants and irreducible representations (irreducibility of $\mathfrak{T}^3_0$,
    $\mathfrak{T}^{3,q}_2$, $\mathfrak{T}^{3,\bar q}_2$, and $\mathfrak{T}^3_3$; threefold
    irreducible weight-$1$ decomposition of $\mathfrak{T}^3_1$)

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_17907

open scoped BigOperators Matrix DirectSum

/-! ### 4. Rank-One Tensors, Exact Dimensions, and Irreducibility -/

section Irreducibility

/-- Rank-one third-order tensor $u \otimes v \otimes w \in \mathfrak{T}^3$ with entries
$u_i v_j w_k$. -/
def tens3 (u v w : Fin 3 → ℂ) : T3 := fun m ↦ u (m 0) * v (m 1) * w (m 2)
theorem tens3_def (u v w : Fin 3 → ℂ) (m : Fin 3 → Fin 3) :
    tens3 u v w m = u (m 0) * v (m 1) * w (m 2) := rfl
@[simp, grind =] theorem tens3_entry (u v w : Fin 3 → ℂ) (i j k : Fin 3) :
    entry (tens3 u v w) i j k = u i * v j * w k := rfl
theorem tens3_smul_left (c : ℂ) (u v w : Fin 3 → ℂ) : tens3 (c • u) v w = c • tens3 u v w :=
  hypermatrix3_ext fun _ _ _ ↦ by simp [mul_assoc]
theorem tens3_smul_mid (c : ℂ) (u v w : Fin 3 → ℂ) : tens3 u (c • v) w = c • tens3 u v w :=
  hypermatrix3_ext fun _ _ _ ↦ by simp; ring
theorem tens3_smul_right (c : ℂ) (u v w : Fin 3 → ℂ) : tens3 u v (c • w) = c • tens3 u v w :=
  hypermatrix3_ext fun _ _ _ ↦ by simp; ring

/-- Standard Hermitian inner product $\sum_i u_i \overline{v_i}$ on $\mathbb{C}^3$. -/
def vecHerm (u v : Fin 3 → ℂ) : ℂ := ∑ i, u i * starRingEnd ℂ (v i)
theorem vecHerm_def (u v : Fin 3 → ℂ) : vecHerm u v = ∑ i, u i * starRingEnd ℂ (v i) := rfl
theorem substCyclic_tens3 (u v w : Fin 3 → ℂ) : substCyclic (tens3 u v w) = tens3 w u v :=
  hypermatrix3_ext fun _ _ _ ↦ by simp only [substCyclic_apply, tens3_entry]; ring

theorem so3TensorRep_tens3 (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (u v w : Fin 3 → ℂ) :
    so3TensorRep g (tens3 u v w) =
      tens3 ((g.1.map Complex.ofReal) *ᵥ u) ((g.1.map Complex.ofReal) *ᵥ v)
        ((g.1.map Complex.ofReal) *ᵥ w) := by
  apply hypermatrix3_ext; intro p r s
  simp only [so3TensorRep_entry, tens3_entry, Matrix.mulVec, dotProduct, Matrix.map_apply]
  rw [Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem hermMetric_tens3 (u₁ v₁ w₁ u₂ v₂ w₂ : Fin 3 → ℂ) :
    hermMetric (tens3 u₁ v₁ w₁) (tens3 u₂ v₂ w₂) =
      vecHerm u₁ u₂ * vecHerm v₁ v₂ * vecHerm w₁ w₂ := by
  simp only [hermMetric_def, vecHerm_def, tens3_entry]
  rw [Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [map_mul]; ring

private noncomputable def rotZ : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  let M : Matrix (Fin 3) (Fin 3) ℝ := !![3 / 5, -4 / 5, 0; 4 / 5, 3 / 5, 0; 0, 0, 1]
  ⟨M, Matrix.mem_specialOrthogonalGroup_iff.mpr
    ⟨(Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mpr (by ext i j; fin_cases i <;> fin_cases j <;>
        simp [M, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num),
     by simp [M, Matrix.det_fin_three]; norm_num⟩⟩
private noncomputable def rotY : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  let M : Matrix (Fin 3) (Fin 3) ℝ := !![3 / 5, 0, 4 / 5; 0, 1, 0; -4 / 5, 0, 3 / 5]
  ⟨M, Matrix.mem_specialOrthogonalGroup_iff.mpr
    ⟨(Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mpr (by ext i j; fin_cases i <;> fin_cases j <;>
        simp [M, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num),
     by simp [M, Matrix.det_fin_three]; norm_num⟩⟩

private def epVec : Fin 3 → ℂ := ![1, -Complex.I, 0]
private def emVec : Fin 3 → ℂ := ![1, Complex.I, 0]
private def e0Vec : Fin 3 → ℂ := ![0, 0, 1]
private noncomputable def lamZ : ℂ := (3 + 4 * Complex.I) / 5
private noncomputable def lamZInv : ℂ := (3 - 4 * Complex.I) / 5

private lemma lamZ_ne_zero : lamZ ≠ 0 := fun h ↦ by
  have hre := congrArg Complex.re h; simp [lamZ] at hre
private lemma lamZ_mul_inv : lamZ * lamZInv = 1 := by
  apply Complex.ext <;> simp [lamZ, lamZInv] <;> norm_num
private lemma star_lamZ : starRingEnd ℂ lamZ = lamZInv := by
  apply Complex.ext <;> simp [lamZ, lamZInv, Complex.div_ofNat_re, Complex.div_ofNat_im, map_ofNat]
private lemma lamZ_inv_eq : lamZ⁻¹ = lamZInv := inv_eq_of_mul_eq_one_right lamZ_mul_inv
private lemma lamZ_inv_mul : lamZ⁻¹ * lamZ = 1 := inv_mul_cancel₀ lamZ_ne_zero
private lemma lamZ_mul_inv' : lamZ * lamZ⁻¹ = 1 := mul_inv_cancel₀ lamZ_ne_zero
private lemma qConj_eq_neg_one_sub : qConj = -1 - qRoot := by
  linear_combination one_add_qRoot_add_qConj

private lemma lamZ_pow_ne_one {d : ℕ} (hd1 : 1 ≤ d) (hd6 : d ≤ 6) : lamZ ^ d ≠ 1 := by
  interval_cases d <;> intro h <;> have hre := congrArg Complex.re h <;>
    norm_num [lamZ, pow_succ, Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im] at hre

private lemma lamZ_exp_ok {n : ℕ} (e : Fin n → ℤ) (hb : ∀ i, -3 ≤ e i ∧ e i ≤ 3)
    (hinj : Function.Injective e) :
    Function.Injective (fun i ↦ lamZ ^ e i) ∧
      (∀ i j, i ≠ j → lamZ ^ e i * starRingEnd ℂ (lamZ ^ e j) ≠ 1) := by
  have hlt_eq : ∀ {a b : ℤ}, -3 ≤ a → b ≤ 3 → a < b → lamZ ^ a = lamZ ^ b → False := by
    intro a b ha hb hlt h; lift (b - a) to ℕ using (by omega) with d hd
    have hd1 : 1 ≤ d := by
      cases d
      · omega
      · exact Nat.succ_pos _
    exact lamZ_pow_ne_one hd1 (by omega) (by
      rw [← zpow_natCast, hd, zpow_sub₀ lamZ_ne_zero, h, div_self (zpow_ne_zero b lamZ_ne_zero)])
  have hpow : ∀ {a b : ℤ}, -3 ≤ a → a ≤ 3 → -3 ≤ b → b ≤ 3 → lamZ ^ a = lamZ ^ b → a = b := by
    intro a b ha1 ha2 hb1 hb2 h; by_contra hab
    exact (lt_or_gt_of_ne hab).elim (fun h1 ↦ hlt_eq ha1 hb2 h1 h)
      (fun h1 ↦ hlt_eq hb1 ha2 h1 h.symm)
  refine ⟨fun i j h ↦ hinj (hpow (hb i).1 (hb i).2 (hb j).1 (hb j).2 h), fun i j hij h ↦ ?_⟩
  rw [map_zpow₀, star_lamZ, ← lamZ_inv_eq, inv_zpow, ← zpow_neg, ← zpow_add₀ lamZ_ne_zero] at h
  exact hij (hinj (hpow (hb i).1 (hb i).2 (hb j).1 (hb j).2 (by
    calc lamZ ^ e i = lamZ ^ (e i + -e j) * lamZ ^ e j := by
          rw [← zpow_add₀ lamZ_ne_zero, show e i + -e j + e j = e i by omega]
      _ = lamZ ^ e j := by rw [h, one_mul])))

private lemma mulVec_rotZ_ep : (rotZ.1.map Complex.ofReal) *ᵥ epVec = lamZ • epVec := by
  funext i; fin_cases i
  · apply Complex.ext <;>
      simp [rotZ, epVec, lamZ, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; norm_num
  · apply Complex.ext <;>
      simp [rotZ, epVec, lamZ, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · apply Complex.ext <;> simp [rotZ, epVec, lamZ, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
private lemma mulVec_rotZ_em : (rotZ.1.map Complex.ofReal) *ᵥ emVec = lamZ⁻¹ • emVec := by
  rw [lamZ_inv_eq]; funext i; fin_cases i
  · apply Complex.ext <;>
      simp [rotZ, emVec, lamZInv, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · apply Complex.ext <;>
      simp [rotZ, emVec, lamZInv, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; norm_num
  · apply Complex.ext <;>
      simp [rotZ, emVec, lamZInv, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
private lemma mulVec_rotZ_e0 : (rotZ.1.map Complex.ofReal) *ᵥ e0Vec = e0Vec := by
  funext i; fin_cases i <;> simp [rotZ, e0Vec, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma tr01_tens3 (u v w : Fin 3 → ℂ) (k : Fin 3) :
    tr01 (tens3 u v w) k = (∑ i, u i * v i) * w k := by
  simp only [tr01_def, tens3_entry, Finset.sum_mul]
private lemma tr02_tens3 (u v w : Fin 3 → ℂ) (j : Fin 3) :
    tr02 (tens3 u v w) j = (∑ i, u i * w i) * v j := by
  simp only [tr02_def, tens3_entry, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma tr12_tens3 (u v w : Fin 3 → ℂ) (i : Fin 3) :
    tr12 (tens3 u v w) i = (∑ j, v j * w j) * u i := by
  simp only [tr12_def, tens3_entry, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma dot_ep_ep : (∑ i, epVec i * epVec i) = 0 := by simp [epVec, Fin.sum_univ_three]
private lemma dot_em_em : (∑ i, emVec i * emVec i) = 0 := by simp [emVec, Fin.sum_univ_three]
private lemma dot_e0_e0 : (∑ i, e0Vec i * e0Vec i) = 1 := by simp [e0Vec, Fin.sum_univ_three]
private lemma dot_ep_em : (∑ i, epVec i * emVec i) = 2 := by
  simp [epVec, emVec, Fin.sum_univ_three]; ring
private lemma dot_em_ep : (∑ i, emVec i * epVec i) = 2 := by
  simp [emVec, epVec, Fin.sum_univ_three]; ring
private lemma dot_ep_e0 : (∑ i, epVec i * e0Vec i) = 0 := by simp [epVec, e0Vec, Fin.sum_univ_three]
private lemma dot_em_e0 : (∑ i, emVec i * e0Vec i) = 0 := by simp [emVec, e0Vec, Fin.sum_univ_three]

private lemma herm_rotY_ep_ep : vecHerm ((rotY.1.map Complex.ofReal) *ᵥ epVec) epVec = 8 / 5 := by
  simp [vecHerm_def, rotY, epVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; norm_num
private lemma herm_rotY_ep_em : vecHerm ((rotY.1.map Complex.ofReal) *ᵥ epVec) emVec = -2 / 5 := by
  simp [vecHerm_def, rotY, epVec, emVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; norm_num
private lemma herm_rotY_ep_e0 : vecHerm ((rotY.1.map Complex.ofReal) *ᵥ epVec) e0Vec = -4 / 5 := by
  simp [vecHerm_def, rotY, epVec, e0Vec, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
private lemma herm_rotY_em_ep : vecHerm ((rotY.1.map Complex.ofReal) *ᵥ emVec) epVec = -2 / 5 := by
  simp [vecHerm_def, rotY, emVec, epVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; norm_num
private lemma herm_rotY_em_em : vecHerm ((rotY.1.map Complex.ofReal) *ᵥ emVec) emVec = 8 / 5 := by
  simp [vecHerm_def, rotY, emVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; norm_num
private lemma herm_rotY_em_e0 : vecHerm ((rotY.1.map Complex.ofReal) *ᵥ emVec) e0Vec = -4 / 5 := by
  simp [vecHerm_def, rotY, emVec, e0Vec, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
private lemma herm_rotY_e0_ep : vecHerm ((rotY.1.map Complex.ofReal) *ᵥ e0Vec) epVec = 4 / 5 := by
  simp [vecHerm_def, rotY, e0Vec, epVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
private lemma herm_rotY_e0_em : vecHerm ((rotY.1.map Complex.ofReal) *ᵥ e0Vec) emVec = 4 / 5 := by
  simp [vecHerm_def, rotY, e0Vec, emVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
private lemma herm_rotY_e0_e0 : vecHerm ((rotY.1.map Complex.ofReal) *ᵥ e0Vec) e0Vec = 3 / 5 := by
  simp [vecHerm_def, rotY, e0Vec, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma isTraceless_of_isQCyclic_of_tr01 {T : T3} (hqc : IsQCyclic T)
    (htr : ∀ k, tr01 T k = 0) : IsTraceless T := by
  rw [isTraceless_iff]; refine ⟨htr, fun j ↦ ?_, fun i ↦ ?_⟩
  · have h1 : (∑ x, entry T x j x) = qConj * tr01 T j := by
      rw [tr01_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hx := congrArg (qConj * ·) (hqc x x j)
      rw [← mul_assoc, qConj_mul_qRoot, one_mul] at hx; exact hx.symm
    rw [h1, htr j, mul_zero]
  · have h2 : (∑ x, entry T i x x) = qRoot * tr01 T i := by
      rw [tr01_def, Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ hqc i x x
    rw [h2, htr i, mul_zero]

private lemma isTraceless_of_isTotallySymm_of_tr01 {T : T3} (hsym : IsTotallySymm T)
    (htr : ∀ k, tr01 T k = 0) : IsTraceless T := by
  rw [isTraceless_iff]; refine ⟨htr, fun j ↦ ?_, fun i ↦ ?_⟩
  · simpa only [tr01_def, hsym.swap_right] using htr j
  · simpa only [tr01_def, hsym.cyclic] using htr i

private lemma tr01_projQConj (T : T3) (k : Fin 3) :
    tr01 (projQConj T) k = (1 / 3 : ℂ) * (tr01 T k + qRoot * tr02 T k + qConj * tr12 T k) := by
  simp only [tr01_def, tr02_def, tr12_def, projQConj_entry, ← Finset.mul_sum,
    Finset.sum_add_distrib]

private lemma tr01_symmOp_tens3 (u v w : Fin 3 → ℂ) (k : Fin 3) :
    tr01 (symmOp (tens3 u v w)) k = (1 / 3 : ℂ) *
      ((∑ i, u i * v i) * w k + (∑ i, u i * w i) * v k + (∑ i, v i * w i) * u k) := by
  simp only [tr01_def, symmOp_entry, tens3_entry, ← Finset.mul_sum, Finset.sum_add_distrib]
  have s1 : (∑ i, u i * v i * w k) = (∑ i, u i * v i) * w k := (Finset.sum_mul ..).symm
  have s2 : (∑ i, u i * v k * w i) = (∑ i, u i * w i) * v k := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have s3 : (∑ i, u k * v i * w i) = (∑ i, v i * w i) * u k := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [s1, s2, s3]; ring

private noncomputable def w2qcRaw : Fin 5 → T3
  | 0 => tens3 epVec epVec e0Vec
  | 1 => (2 : ℂ) • tens3 epVec e0Vec e0Vec + qConj • tens3 epVec epVec emVec
  | 2 => tens3 epVec emVec e0Vec - tens3 emVec epVec e0Vec
  | 3 => (2 : ℂ) • tens3 emVec e0Vec e0Vec + qConj • tens3 emVec emVec epVec
  | 4 => tens3 emVec emVec e0Vec

private lemma w2qc_mix_tr01 {u v : Fin 3 → ℂ} (huu : ∑ i, u i * u i = 0)
    (hue0 : ∑ i, u i * e0Vec i = 0) (huv : ∑ i, u i * v i = 2) (k : Fin 3) :
    tr01 (projQConj ((2 : ℂ) • tens3 u e0Vec e0Vec + qConj • tens3 u u v)) k = 0 := by
  rw [tr01_projQConj]; simp only [tr01_def, tr02_def, tr12_def, entry_add, entry_smul,
    smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  change (1 / 3 : ℂ) * ((2 * tr01 (tens3 u e0Vec e0Vec) k + qConj * tr01 (tens3 u u v) k) +
    qRoot * (2 * tr02 (tens3 u e0Vec e0Vec) k + qConj * tr02 (tens3 u u v) k) +
    qConj * (2 * tr12 (tens3 u e0Vec e0Vec) k + qConj * tr12 (tens3 u u v) k)) = 0
  simp only [tr01_tens3, tr02_tens3, tr12_tens3, hue0, huu, dot_e0_e0, huv, zero_mul, one_mul,
    mul_zero, add_zero, zero_add]
  rw [show qRoot * (qConj * (2 * u k)) + qConj * (2 * u k + qConj * (2 * u k)) =
    2 * (qRoot * qConj + qConj + qConj * qConj) * u k by ring,
    qRoot_mul_qConj, ← pow_two, qConj_sq_eq_qRoot, add_right_comm 1 qConj qRoot,
    one_add_qRoot_add_qConj]; ring

private lemma w2qc_mem (a : Fin 5) : projQConj (w2qcRaw a) ∈ subspaceW2QConj.toSubmodule := by
  rw [mem_subspaceW2QConj_iff]
  have hqc : IsQCyclic (projQConj (w2qcRaw a)) :=
    (mem_eigenspaceQConj_iff_isQCyclic _).mp
      ((mem_eigenspaceQConj_iff _).mpr (substCyclic_projQConj _))
  refine ⟨isTraceless_of_isQCyclic_of_tr01 hqc fun k ↦ ?_, hqc⟩
  fin_cases a
  · simp [w2qcRaw, tr01_projQConj, tr01_tens3, tr02_tens3, tr12_tens3, dot_ep_ep, dot_ep_e0]
  · exact w2qc_mix_tr01 dot_ep_ep dot_ep_e0 dot_ep_em k
  · simp only [w2qcRaw]; rw [tr01_projQConj]
    simp only [tr01_def, tr02_def, tr12_def, entry_sub, tens3_entry, Finset.sum_sub_distrib,
      epVec, emVec, e0Vec, Fin.sum_univ_three]
    fin_cases k <;> simp
  · exact w2qc_mix_tr01 dot_em_em dot_em_e0 dot_em_ep k
  · simp [w2qcRaw, tr01_projQConj, tr01_tens3, tr02_tens3, tr12_tens3, dot_em_em, dot_em_e0]

private noncomputable def w2qcVec (a : Fin 5) : subspaceW2QConj.toSubmodule :=
  ⟨projQConj (w2qcRaw a), w2qc_mem a⟩
private def w2qcExp : Fin 5 → ℤ | 0 => 2 | 1 => 1 | 2 => 0 | 3 => -1 | 4 => -2

private lemma w2qcVec_eig (a : Fin 5) :
    so3TensorRep rotZ (w2qcVec a).1 = (lamZ ^ w2qcExp a) • (w2qcVec a).1 := by
  change so3TensorRep rotZ (projQConj (w2qcRaw a)) = (lamZ ^ w2qcExp a) • projQConj (w2qcRaw a)
  rw [← projQConj_so3TensorRep, ← map_smul]; congr 1
  fin_cases a <;>
    simp only [w2qcRaw, w2qcExp, map_add, map_sub, map_smul, so3TensorRep_tens3, mulVec_rotZ_ep,
      mulVec_rotZ_em, mulVec_rotZ_e0, tens3_smul_left, tens3_smul_mid, tens3_smul_right]
  · rw [zpow_two, smul_smul]
  · simp only [zpow_one, smul_add, smul_smul]
    refine congrArg₂ (· + ·) (by congr 1; ring) (by congr 1; field_simp [lamZ_ne_zero])
  · rw [zpow_zero, one_smul, smul_smul, smul_smul, lamZ_mul_inv', lamZ_inv_mul, one_smul,
      one_smul]
  · simp only [zpow_neg_one, smul_add, smul_smul]
    refine congrArg₂ (· + ·) (by congr 1; ring) (by congr 1; field_simp [lamZ_ne_zero])
  · rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast, ← inv_pow, _root_.sq,
      smul_smul]

private lemma hermMetric_projQConj_left {X Y : T3} (hY : Y ∈ eigenspaceQConj.toSubmodule) :
    hermMetric (projQConj X) Y = hermMetric X Y := by
  have h := hermMetric_add_left (projOne X + projQ X) (projQConj X) Y
  rw [projOne_add_projQ_add_projQConj] at h
  rw [hermMetric_add_left, hermMetric_eigenspaceOne_eigenspaceQConj
      ((mem_eigenspaceOne_iff _).mpr (substCyclic_projOne X)) hY,
    hermMetric_eigenspaceQ_eigenspaceQConj
      ((mem_eigenspaceQ_iff _).mpr (substCyclic_projQ X)) hY, zero_add, zero_add] at h
  exact h.symm
private lemma hermMetric_projQConj_right {X Y : T3} (hX : X ∈ eigenspaceQConj.toSubmodule) :
    hermMetric X (projQConj Y) = hermMetric X Y := by
  rw [← hermMetric_conj_symm, hermMetric_projQConj_left hX, hermMetric_conj_symm]
private lemma projQConj_w2qc0 :
    projQConj (w2qcRaw 0) = (1 / 3 : ℂ) •
      (tens3 epVec epVec e0Vec + qRoot • tens3 e0Vec epVec epVec +
        qConj • tens3 epVec e0Vec epVec) := by
  rw [projQConj_apply, show w2qcRaw 0 = tens3 epVec epVec e0Vec from rfl, substCyclic_tens3,
    substCyclic_tens3]

private lemma linear_qRoot_ne_zero (a b : ℝ) (h : a ≠ 0 ∨ b ≠ 0) :
    (a : ℂ) + (b : ℂ) * qRoot ≠ 0 := by
  intro hz; have him := congrArg Complex.im hz
  simp only [Complex.zero_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
    Complex.ofReal_re, zero_mul, add_zero, zero_add, qRoot_eq, Complex.add_re,
    Complex.mul_re, Complex.I_re, Complex.I_im, mul_one, mul_zero, Complex.div_ofNat_re] at him
  have hb : b = 0 := (mul_eq_zero.mp (by linear_combination him :
    b * (Real.sqrt 3 / 2) = 0)).resolve_right (by positivity)
  have hre := congrArg Complex.re hz
  simp only [hb, Complex.ofReal_zero, zero_mul, add_zero, Complex.ofReal_re, Complex.zero_re] at hre
  exact h.elim (fun ha ↦ ha hre) (fun hb' ↦ hb' hb)

private lemma herm_rotY_w2qc_v0 (a : Fin 5) :
    hermMetric (so3TensorRep rotY (w2qcVec a).1) (w2qcVec 0).1 ≠ 0 := by
  change hermMetric (so3TensorRep rotY (projQConj (w2qcRaw a))) (projQConj (w2qcRaw 0)) ≠ 0
  have h0 : projQConj (w2qcRaw 0) ∈ eigenspaceQConj.toSubmodule :=
    (mem_eigenspaceQConj_iff _).mpr (substCyclic_projQConj _)
  rw [← projQConj_so3TensorRep, hermMetric_projQConj_left h0, projQConj_w2qc0,
    hermMetric_smul_right, hermMetric_add_right, hermMetric_add_right,
    hermMetric_smul_right, hermMetric_smul_right, star_qRoot, star_qConj]
  fin_cases a <;>
    simp only [w2qcRaw, map_add, map_sub, map_smul, hermMetric_add_left, hermMetric_sub_left,
      hermMetric_smul_left, so3TensorRep_tens3, hermMetric_tens3, herm_rotY_ep_ep,
      herm_rotY_ep_e0, herm_rotY_em_ep, herm_rotY_em_e0, herm_rotY_e0_ep, herm_rotY_e0_e0,
      map_div₀, map_one, map_ofNat] <;>
    rw [qConj_eq_neg_one_sub] <;> ring_nf
  · exact ne_of_eq_of_ne (by push_cast; ring) (linear_qRoot_ne_zero (64 / 75) 0 (by norm_num))
  · exact ne_of_eq_of_ne (by push_cast; ring)
      (linear_qRoot_ne_zero (128 / 75) (128 / 75) (by norm_num))
  · exact ne_of_eq_of_ne (by push_cast; ring)
      (linear_qRoot_ne_zero (-32 / 75) (-64 / 75) (by norm_num))
  · exact ne_of_eq_of_ne (by push_cast; ring)
      (linear_qRoot_ne_zero (32 / 75) (32 / 75) (by norm_num))
  · exact ne_of_eq_of_ne (by push_cast; ring) (linear_qRoot_ne_zero (-4 / 75) 0 (by norm_num))

private lemma herm_rotY_v0_w2qc (a : Fin 5) :
    hermMetric (so3TensorRep rotY (w2qcVec 0).1) (w2qcVec a).1 ≠ 0 := by
  change hermMetric (so3TensorRep rotY (projQConj (w2qcRaw 0))) (projQConj (w2qcRaw a)) ≠ 0
  have hY0 : so3TensorRep rotY (projQConj (w2qcRaw 0)) ∈ eigenspaceQConj.toSubmodule := by
    rw [mem_eigenspaceQConj_iff, substCyclic_so3TensorRep, substCyclic_projQConj, map_smul]
  rw [hermMetric_projQConj_right hY0, projQConj_w2qc0, map_smul, map_add, map_add, map_smul,
    map_smul, hermMetric_smul_left, hermMetric_add_left, hermMetric_add_left,
    hermMetric_smul_left, hermMetric_smul_left]
  fin_cases a <;>
    simp only [w2qcRaw, hermMetric_add_right, hermMetric_sub_right, hermMetric_smul_right,
      so3TensorRep_tens3, hermMetric_tens3, herm_rotY_ep_ep, herm_rotY_ep_em, herm_rotY_ep_e0,
      herm_rotY_e0_ep, herm_rotY_e0_em, herm_rotY_e0_e0, star_qConj, map_ofNat] <;>
    rw [qConj_eq_neg_one_sub] <;> ring_nf
  · exact ne_of_eq_of_ne (by push_cast; ring) (linear_qRoot_ne_zero (64 / 75) 0 (by norm_num))
  · exact ne_of_eq_of_ne (by push_cast; ring) (linear_qRoot_ne_zero 0 (128 / 75) (by norm_num))
  · exact ne_of_eq_of_ne (by push_cast; ring)
      (linear_qRoot_ne_zero (32 / 75) (64 / 75) (by norm_num))
  · exact ne_of_eq_of_ne (by push_cast; ring) (linear_qRoot_ne_zero 0 (32 / 75) (by norm_num))
  · exact ne_of_eq_of_ne (by push_cast; ring) (linear_qRoot_ne_zero (-4 / 75) 0 (by norm_num))

private lemma linearIndependent_of_rotZ_eig {W : Subrepresentation so3TensorRep} {n : ℕ}
    (b : Fin n → W.toSubmodule) (rZ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (μ : Fin n → ℂ)
    (hμ_orth : ∀ i j, i ≠ j → μ i * starRingEnd ℂ (μ j) ≠ 1)
    (heig : ∀ i, so3TensorRep rZ (b i).1 = μ i • (b i).1)
    (hb_ne : ∀ i, (b i).1 ≠ 0) :
    LinearIndependent ℂ b ∧ (∀ i j, i ≠ j → hermMetric (b i).1 (b j).1 = 0) := by
  have horth : ∀ i j, i ≠ j → hermMetric (b i).1 (b j).1 = 0 := fun i j hij ↦ by
    have h1 := hermMetric_so3TensorRep rZ (b i).1 (b j).1
    rw [heig i, heig j, hermMetric_smul_left, hermMetric_smul_right] at h1
    exact (mul_eq_zero.mp (by linear_combination -h1 :
      (1 - μ i * starRingEnd ℂ (μ j)) * hermMetric (b i).1 (b j).1 = 0)).resolve_left
      (sub_ne_zero.mpr (Ne.symm (hμ_orth i j hij)))
  refine ⟨?_, horth⟩; rw [Fintype.linearIndependent_iff]; intro c hc i
  have hcT : ∑ k, c k • (b k).1 = 0 := by
    simpa [Submodule.coe_sum, Submodule.coe_smul] using congrArg Subtype.val hc
  have h0 : hermMetric (∑ k, c k • (b k).1) (b i).1 = 0 := by rw [hcT, hermMetric_zero_left]
  rw [hermMetric_sum_left, Finset.sum_eq_single i
    (fun k _ hki ↦ by rw [hermMetric_smul_left, horth k i hki, mul_zero])
    (fun hi ↦ absurd (Finset.mem_univ i) hi), hermMetric_smul_left] at h0
  exact (mul_eq_zero.mp h0).resolve_right (mt (hermMetric_self_eq_zero_iff (b i).1).mp (hb_ne i))

private def w2qcFwd : subspaceW2QConj.toSubmodule →ₗ[ℂ] (Fin 5 → ℂ) where
  toFun T := ![entry T.1 0 1 2, entry T.1 0 2 1, entry T.1 1 1 0, entry T.1 0 0 1, entry T.1 0 0 2]
  map_add' _ _ := by funext t; fin_cases t <;> simp [entry_add]
  map_smul' _ _ := by funext t; fin_cases t <;> simp [entry_smul]

private lemma w2qcFwd_injective : Function.Injective w2qcFwd := by
  rw [injective_iff_map_eq_zero]; rintro ⟨T, hT⟩ h; apply Subtype.ext; apply hypermatrix3_ext
  intro i j k; rw [mem_subspaceW2QConj_iff, isTraceless_iff, isQCyclic_iff] at hT
  rcases hT with ⟨htr, hqc⟩
  have hdiag : ∀ x, entry T x x x = 0 := fun x ↦
    (mul_eq_zero.mp (by linear_combination hqc x x x :
      (1 - qRoot) * entry T x x x = 0)).resolve_left (sub_ne_zero.mpr qRoot_ne_one.symm)
  have hf : ∀ t : Fin 5, w2qcFwd ⟨T, (mem_subspaceW2QConj_iff T).mpr ⟨htr, hqc⟩⟩ t = 0 :=
    fun t ↦ congrFun h t
  have h012 : entry T 0 1 2 = 0 := hf 0; have h021 : entry T 0 2 1 = 0 := hf 1
  have h110 : entry T 1 1 0 = 0 := hf 2; have h001 : entry T 0 0 1 = 0 := hf 3
  have h002 : entry T 0 0 2 = 0 := hf 4
  have h220 : entry T 2 2 0 = 0 := by
    have := htr.1 0; simp only [Fin.sum_univ_three, hdiag 0, h110, zero_add] at this; exact this
  have h221 : entry T 2 2 1 = 0 := by
    have := htr.1 1; simp only [Fin.sum_univ_three, h001, hdiag 1, zero_add] at this; exact this
  have h112 : entry T 1 1 2 = 0 := by
    have := htr.1 2; simp only [Fin.sum_univ_three, h002, hdiag 2, zero_add, add_zero] at this
    exact this
  have cyc0 : ∀ a b c, entry T a b c = 0 → entry T b c a = 0 := fun a b c hab ↦ by
    have := congrArg (qConj * ·) (hqc a b c)
    rw [hab, mul_zero, ← mul_assoc, qConj_mul_qRoot, one_mul] at this; exact this.symm
  simp only [Submodule.coe_zero, entry_zero]; fin_cases i <;> fin_cases j <;> fin_cases k <;>
    solve_by_elim [hdiag, h001, h002, h110, h220, h221, h112, h012, h021, cyc0]

theorem finrank_subspaceW2QConj : Module.finrank ℂ subspaceW2QConj.toSubmodule = 5 := by
  have hle : Module.finrank ℂ subspaceW2QConj.toSubmodule ≤ 5 := by
    simpa [Module.finrank_pi, Fintype.card_fin] using
      LinearMap.finrank_le_finrank_of_injective w2qcFwd_injective
  have hok := lamZ_exp_ok w2qcExp (fun a ↦ by fin_cases a <;> simp [w2qcExp])
    (fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp [w2qcExp] at h <;> rfl)
  have hli := (linearIndependent_of_rotZ_eig w2qcVec rotZ (fun a ↦ lamZ ^ w2qcExp a)
    hok.2 w2qcVec_eig
    (fun a h0 ↦ herm_rotY_w2qc_v0 a (by rw [h0, map_zero, hermMetric_zero_left]))).1
  have hge : 5 ≤ Module.finrank ℂ subspaceW2QConj.toSubmodule := by
    simpa [Fintype.card_fin] using hli.fintype_card_le_finrank
  omega

private lemma finrank_eq_of_starLinearEquiv {M N : Type*} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] (e : M ≃ₗ⋆[ℂ] N) :
    Module.finrank ℂ M = Module.finrank ℂ N := by
  let eR : M ≃ₗ[ℝ] N :=
    { toFun := e, invFun := e.symm, left_inv := e.left_inv, right_inv := e.right_inv,
      map_add' := e.map_add,
      map_smul' := fun r x ↦ by
        rw [RingHom.id_apply, ← IsScalarTower.algebraMap_smul ℂ r (e x),
          ← IsScalarTower.algebraMap_smul ℂ r x, map_smulₛₗ, Complex.coe_algebraMap,
          Complex.conj_ofReal] }
  have hR := eR.finrank_eq
  rw [← Module.finrank_mul_finrank ℝ ℂ M, ← Module.finrank_mul_finrank ℝ ℂ N] at hR
  exact Nat.eq_of_mul_eq_mul_left Module.finrank_pos hR

theorem finrank_subspaceW2Q : Module.finrank ℂ subspaceW2Q.toSubmodule = 5 := by
  rw [finrank_eq_of_starLinearEquiv conjW2QEquivW2QConj, finrank_subspaceW2QConj]
theorem finrank_subspaceW2 : Module.finrank ℂ subspaceW2.toSubmodule = 10 := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq
    subspaceW2Q.toSubmodule subspaceW2QConj.toSubmodule
  rw [subspaceW2Q_sup_W2QConj, disjoint_subspaceW2Q_W2QConj.eq_bot, finrank_bot, add_zero,
    finrank_subspaceW2Q, finrank_subspaceW2QConj] at h; omega
theorem finrank_subspaceW3 : Module.finrank ℂ subspaceW3.toSubmodule = 7 := by
  let e : (⨁ w : Fin 4, weightSubspace w) ≃ₗ[ℂ] T3 :=
    LinearEquiv.ofBijective (DirectSum.coeLinearMap weightSubspace) isInternal_weightSubspaces
  have h := e.finrank_eq
  rw [Module.finrank_directSum, Fin.sum_univ_four, finrank_T3, weightSubspace_zero,
    weightSubspace_one, weightSubspace_two, weightSubspace_three, finrank_subspaceW0,
    finrank_subspaceW1, finrank_subspaceW2] at h; omega

/-- Irreducibility of the $1$-dimensional weight-$0$ representation $\mathfrak{T}^3_0$. -/
theorem subspaceW0_isIrreducible : Representation.IsIrreducible subspaceW0.toRepresentation := by
  have hne : (leviCivita : T3) ∈ subspaceW0.toSubmodule :=
    (mem_subspaceW0_iff _).mpr leviCivita_isTotallySkewSymm
  have hnt : Nontrivial (Subrepresentation subspaceW0.toRepresentation) := ⟨⟨⊥, ⊤, fun h ↦ by
    have hmem : (⟨leviCivita, hne⟩ : subspaceW0.toSubmodule) ∈
        (⊤ : Subrepresentation subspaceW0.toRepresentation) := trivial
    rw [← h] at hmem
    have h012 := congrArg (fun X : T3 ↦ entry X 0 1 2) (congrArg Subtype.val hmem)
    rw [Submodule.coe_zero, leviCivita_012, entry_zero] at h012; exact one_ne_zero h012⟩⟩
  refine ⟨fun S ↦ ?_⟩; by_cases hbot : S.toSubmodule = ⊥
  · left; exact Subrepresentation.toSubmodule_injective hbot
  · right
    have hpos : 0 < Module.finrank ℂ S.toSubmodule :=
      Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hbot)
    have hle := Submodule.finrank_le S.toSubmodule; rw [finrank_subspaceW0] at hle
    exact Subrepresentation.toSubmodule_injective
      (Submodule.eq_top_of_finrank_eq (by rw [finrank_subspaceW0]; omega))

private lemma mem_of_eigenvector_decomp {V : Type*} [AddCommGroup V] [Module ℂ V] {n : ℕ}
    {T : V →ₗ[ℂ] V} {b : Fin n → V} {μ : Fin n → ℂ} (hμ : Function.Injective μ)
    (heig : ∀ i, T (b i) = μ i • b i) {S : Submodule ℂ V} (hS : ∀ v ∈ S, T v ∈ S)
    {s : Finset (Fin n)} {j : Fin n} (hj : j ∈ s) :
    ∀ {c : Fin n → ℂ}, (∑ i ∈ s, c i • b i) ∈ S → c j ≠ 0 → b j ∈ S := by
  induction s using Finset.strongInduction with | H s ih =>
  intro c hx hcj
  by_cases hother : ∃ k ∈ s, k ≠ j
  · rcases hother with ⟨k, hks, hkj⟩
    let c' : Fin n → ℂ := fun i ↦ c i * (μ i - μ k)
    have hx' : (∑ i ∈ s.erase k, c' i • b i) ∈ S := by
      have heq : ∑ i ∈ s.erase k, c' i • b i =
          T (∑ i ∈ s, c i • b i) - μ k • ∑ i ∈ s, c i • b i := by
        rw [map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib, ← Finset.add_sum_erase s _ hks]
        simp only [map_smul, heig, smul_smul, c', mul_sub, sub_smul]
        rw [mul_comm (μ k) (c k), sub_self, zero_add]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm (μ k) (c i)]
      exact heq ▸ S.sub_mem (hS _ hx) (S.smul_mem _ hx)
    exact ih (s.erase k) (Finset.erase_ssubset hks) (Finset.mem_erase.mpr ⟨hkj.symm, hj⟩)
      hx' (mul_ne_zero hcj (sub_ne_zero.mpr fun h ↦ hkj.symm (hμ h)))
  · have hsj : s = {j} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hj, fun k hk ↦ by
      by_contra hkj; exact hother ⟨k, hk, hkj⟩⟩
    rw [hsj, Finset.sum_singleton] at hx
    have hmem := S.smul_mem (c j)⁻¹ hx; rwa [smul_smul, inv_mul_cancel₀ hcj, one_smul] at hmem

private lemma coeff_ne_zero_of_herm {W : Subrepresentation so3TensorRep} {n : ℕ}
    (b : Fin n → W.toSubmodule) (horth : ∀ i j, i ≠ j → hermMetric (b i).1 (b j).1 = 0)
    {y : W.toSubmodule} {d : Fin n → ℂ} (hd : ∑ i, d i • b i = y) {j : Fin n}
    (hynz : hermMetric y.1 (b j).1 ≠ 0) : d j ≠ 0 := by
  intro hd0; apply hynz
  have hval : y.1 = ∑ i, d i • (b i).1 := by
    simpa [Submodule.coe_sum, Submodule.coe_smul] using congrArg Subtype.val hd.symm
  rw [hval, hermMetric_sum_left]; refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases hij : i = j
  · subst hij; rw [hd0, zero_smul, hermMetric_zero_left]
  · rw [hermMetric_smul_left, horth i j hij, mul_zero]

private lemma isIrreducible_of_rotZ_rotY {W : Subrepresentation so3TensorRep} {n : ℕ}
    (b : Fin n → W.toSubmodule) (j₀ : Fin n)
    (rZ rY : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (μ : Fin n → ℂ)
    (hμ_inj : Function.Injective μ)
    (hμ_orth : ∀ i j, i ≠ j → μ i * starRingEnd ℂ (μ j) ≠ 1)
    (hfin : Module.finrank ℂ W.toSubmodule = n)
    (heig : ∀ i, so3TensorRep rZ (b i).1 = μ i • (b i).1)
    (hY_to : ∀ i, hermMetric (so3TensorRep rY (b i).1) (b j₀).1 ≠ 0)
    (hY_from : ∀ i, hermMetric (so3TensorRep rY (b j₀).1) (b i).1 ≠ 0) :
    Representation.IsIrreducible W.toRepresentation := by
  have hb_ne : ∀ i, (b i).1 ≠ 0 := fun i h0 ↦
    hY_to i (by rw [h0, map_zero, hermMetric_zero_left])
  obtain ⟨hli, horth⟩ := linearIndependent_of_rotZ_eig b rZ μ hμ_orth heig hb_ne
  have : Nonempty (Fin n) := ⟨j₀⟩
  have hspan : Submodule.span ℂ (Set.range b) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank (by rw [Fintype.card_fin, hfin])
  have hnt : Nontrivial (Subrepresentation W.toRepresentation) := ⟨⟨⊥, ⊤, fun h ↦ by
    have hmem : b j₀ ∈ (⊤ : Subrepresentation W.toRepresentation) := trivial
    rw [← h] at hmem; exact hb_ne j₀ (congrArg Subtype.val hmem)⟩⟩
  have heigW : ∀ i, W.toRepresentation rZ (b i) = μ i • b i := fun i ↦ Subtype.ext (heig i)
  refine ⟨fun S ↦ ?_⟩; by_cases hbot : S.toSubmodule = ⊥
  · left; exact Subrepresentation.toSubmodule_injective hbot
  · right
    have hSrZ : ∀ v ∈ S.toSubmodule, W.toRepresentation rZ v ∈ S.toSubmodule :=
      fun v hv ↦ S.apply_mem_toSubmodule rZ hv
    obtain ⟨x, hxS, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp
      (hspan ▸ Submodule.mem_top : x ∈ Submodule.span ℂ (Set.range b))
    have hck : ∃ k, c k ≠ 0 := by
      by_contra hnone; push Not at hnone; apply hx0; rw [← hc]; simp [hnone]
    rcases hck with ⟨k, hck⟩
    have hbk := mem_of_eigenvector_decomp hμ_inj heigW hSrZ (Finset.mem_univ k) (hc.symm ▸ hxS) hck
    obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (hspan ▸ Submodule.mem_top :
      W.toRepresentation rY (b k) ∈ Submodule.span ℂ (Set.range b))
    have hbj₀ := mem_of_eigenvector_decomp hμ_inj heigW hSrZ (Finset.mem_univ j₀)
      (hd ▸ S.apply_mem_toSubmodule rY hbk) (coeff_ne_zero_of_herm b horth hd (hY_to k))
    obtain ⟨e, he⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (hspan ▸ Submodule.mem_top :
      W.toRepresentation rY (b j₀) ∈ Submodule.span ℂ (Set.range b))
    have hbi : ∀ i, b i ∈ S.toSubmodule := fun i ↦
      mem_of_eigenvector_decomp hμ_inj heigW hSrZ (Finset.mem_univ i)
        (he ▸ S.apply_mem_toSubmodule rY hbj₀) (coeff_ne_zero_of_herm b horth he (hY_from i))
    apply Subrepresentation.toSubmodule_injective
    change S.toSubmodule = ⊤; rw [eq_top_iff, ← hspan, Submodule.span_le]
    rintro _ ⟨i, rfl⟩; exact hbi i

/-- Irreducibility of the $5$-dimensional representation $\mathfrak{T}^{3,\bar q}_2$ of traceless
$q$-cyclic hypermatrices. -/
theorem subspaceW2QConj_isIrreducible :
    Representation.IsIrreducible subspaceW2QConj.toRepresentation :=
  have hok := lamZ_exp_ok w2qcExp (fun a ↦ by fin_cases a <;> simp [w2qcExp])
    (fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp [w2qcExp] at h <;> rfl)
  isIrreducible_of_rotZ_rotY w2qcVec 0 rotZ rotY (fun a ↦ lamZ ^ w2qcExp a)
    hok.1 hok.2 finrank_subspaceW2QConj w2qcVec_eig herm_rotY_w2qc_v0 herm_rotY_v0_w2qc

/-- Irreducibility of the $5$-dimensional representation $\mathfrak{T}^{3,q}_2$ of traceless
$\bar q$-cyclic hypermatrices, deduced from `subspaceW2QConj_isIrreducible` by conjugation. -/
theorem subspaceW2Q_isIrreducible : Representation.IsIrreducible subspaceW2Q.toRepresentation := by
  have hIrr := subspaceW2QConj_isIrreducible
  have hnt : Nontrivial (Subrepresentation subspaceW2Q.toRepresentation) := ⟨⟨⊥, ⊤, fun h ↦ by
    have hfin := congrArg (fun X : Subrepresentation subspaceW2Q.toRepresentation ↦
      Module.finrank ℂ X.toSubmodule) h
    change Module.finrank ℂ (⊥ : Submodule ℂ subspaceW2Q.toSubmodule) =
      Module.finrank ℂ (⊤ : Submodule ℂ subspaceW2Q.toSubmodule) at hfin
    rw [finrank_bot, finrank_top, finrank_subspaceW2Q] at hfin; omega⟩⟩
  refine ⟨fun S ↦ ?_⟩
  let S' : Subrepresentation subspaceW2QConj.toRepresentation :=
    { toSubmodule := Submodule.map conjW2QEquivW2QConj.toLinearMap S.toSubmodule
      apply_mem_toSubmodule := fun g y hy ↦ by
        rcases Submodule.mem_map.mp hy with ⟨x, hx, rfl⟩
        exact Submodule.mem_map.mpr ⟨subspaceW2Q.toRepresentation g x,
          S.apply_mem_toSubmodule g hx, by simpa using conjW2QEquivW2QConj_so3TensorRep g x⟩ }
  rcases hIrr.eq_bot_or_eq_top S' with hbot | htop
  · left; apply Subrepresentation.toSubmodule_injective
    change S.toSubmodule = ⊥; rw [eq_bot_iff]; intro x hx
    have hfx : conjW2QEquivW2QConj x ∈ S'.toSubmodule := Submodule.mem_map_of_mem hx
    rw [hbot] at hfx
    rw [conjW2QEquivW2QConj.injective ((hfx : conjW2QEquivW2QConj x = 0).trans (map_zero _).symm)]
    exact Submodule.zero_mem _
  · right; apply Subrepresentation.toSubmodule_injective
    change S.toSubmodule = ⊤; rw [eq_top_iff]; intro x _
    have hfx : conjW2QEquivW2QConj x ∈ S'.toSubmodule := by rw [htop]; trivial
    rcases Submodule.mem_map.mp hfx with ⟨y, hy, hyx⟩
    exact (conjW2QEquivW2QConj.injective hyx) ▸ hy

private noncomputable def w3Raw : Fin 7 → T3
  | 0 => tens3 epVec epVec epVec
  | 1 => tens3 epVec epVec e0Vec
  | 2 => tens3 epVec epVec emVec - (4 : ℂ) • tens3 epVec e0Vec e0Vec
  | 3 => (3 : ℂ) • tens3 epVec emVec e0Vec - (2 : ℂ) • tens3 e0Vec e0Vec e0Vec
  | 4 => tens3 emVec emVec epVec - (4 : ℂ) • tens3 emVec e0Vec e0Vec
  | 5 => tens3 emVec emVec e0Vec
  | 6 => tens3 emVec emVec emVec

private lemma w3_mix_tr01 {u v : Fin 3 → ℂ} (huu : ∑ i, u i * u i = 0)
    (hue0 : ∑ i, u i * e0Vec i = 0) (huv : ∑ i, u i * v i = 2) (k : Fin 3) :
    tr01 (symmOp (tens3 u u v - (4 : ℂ) • tens3 u e0Vec e0Vec)) k = 0 := by
  simp only [tr01_def, entry_sub, entry_smul, smul_eq_mul, map_sub, map_smul,
    Finset.sum_sub_distrib, ← Finset.mul_sum]
  change tr01 (symmOp (tens3 u u v)) k - 4 * tr01 (symmOp (tens3 u e0Vec e0Vec)) k = 0
  rw [tr01_symmOp_tens3, tr01_symmOp_tens3, huu, huv, hue0, dot_e0_e0]; ring

private lemma w3_mem (a : Fin 7) : symmOp (w3Raw a) ∈ subspaceW3.toSubmodule := by
  rw [mem_subspaceW3_iff]
  have hsym := symmOp_isTotallySymm (w3Raw a)
  refine ⟨isTraceless_of_isTotallySymm_of_tr01 hsym fun k ↦ ?_, hsym⟩
  fin_cases a
  · simp [w3Raw, tr01_symmOp_tens3, dot_ep_ep]
  · simp [w3Raw, tr01_symmOp_tens3, dot_ep_ep, dot_ep_e0]
  · exact w3_mix_tr01 dot_ep_ep dot_ep_e0 dot_ep_em k
  · simp only [w3Raw, tr01_def, entry_sub, entry_smul, smul_eq_mul, map_sub, map_smul,
      Finset.sum_sub_distrib, ← Finset.mul_sum]
    change 3 * tr01 (symmOp (tens3 epVec emVec e0Vec)) k -
      2 * tr01 (symmOp (tens3 e0Vec e0Vec e0Vec)) k = 0
    rw [tr01_symmOp_tens3, tr01_symmOp_tens3, dot_ep_em, dot_ep_e0, dot_em_e0, dot_e0_e0]; ring
  · exact w3_mix_tr01 dot_em_em dot_em_e0 dot_em_ep k
  · simp [w3Raw, tr01_symmOp_tens3, dot_em_em, dot_em_e0]
  · simp [w3Raw, tr01_symmOp_tens3, dot_em_em]

private noncomputable def w3Vec (a : Fin 7) : subspaceW3.toSubmodule :=
  ⟨symmOp (w3Raw a), w3_mem a⟩
private def w3Exp : Fin 7 → ℤ | 0 => 3 | 1 => 2 | 2 => 1 | 3 => 0 | 4 => -1 | 5 => -2 | 6 => -3

private lemma w3Vec_eig (a : Fin 7) :
    so3TensorRep rotZ (w3Vec a).1 = (lamZ ^ w3Exp a) • (w3Vec a).1 := by
  change so3TensorRep rotZ (symmOp (w3Raw a)) = (lamZ ^ w3Exp a) • symmOp (w3Raw a)
  rw [← symmOp_so3TensorRep, ← map_smul]; congr 1
  fin_cases a <;>
    simp only [w3Raw, w3Exp, map_sub, map_smul, so3TensorRep_tens3, mulVec_rotZ_ep, mulVec_rotZ_em,
      mulVec_rotZ_e0, tens3_smul_left, tens3_smul_mid, tens3_smul_right]
  · rw [show (3 : ℤ) = (3 : ℕ) from rfl, zpow_natCast, pow_succ, _root_.sq, smul_smul, smul_smul]
  · rw [zpow_two, smul_smul]
  · rw [zpow_one, smul_sub, smul_smul, smul_smul, smul_smul, smul_smul]; congr 2
    · field_simp [lamZ_ne_zero]
    · ring
  · rw [zpow_zero, one_smul, smul_smul, smul_smul]; congr 2; field_simp [lamZ_ne_zero]
  · rw [zpow_neg_one, smul_sub, smul_smul, smul_smul, smul_smul, smul_smul]; congr 2
    · field_simp [lamZ_ne_zero]
    · ring
  · rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast, ← inv_pow, _root_.sq,
      smul_smul]
  · rw [show (-3 : ℤ) = -((3 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast, ← inv_pow, pow_succ,
      _root_.sq, smul_smul, smul_smul]

private lemma symmOp_w3_0 : symmOp (w3Raw 0) = tens3 epVec epVec epVec :=
  symmOp_eq_of_isTotallySymm fun _ _ _ ↦ by simp only [w3Raw, tens3_entry]; constructor <;> ring

private lemma herm_rotY_w3_v0 (a : Fin 7) :
    hermMetric (so3TensorRep rotY (w3Vec a).1) (w3Vec 0).1 ≠ 0 := by
  change hermMetric (so3TensorRep rotY (symmOp (w3Raw a))) (symmOp (w3Raw 0)) ≠ 0
  rw [← symmOp_so3TensorRep, hermMetric_symmOp_left,
    symmOp_eq_of_isTotallySymm (symmOp_isTotallySymm _), symmOp_w3_0]
  fin_cases a <;>
    simp only [w3Raw, map_sub, map_smul, hermMetric_sub_left, hermMetric_smul_left,
      so3TensorRep_tens3, hermMetric_tens3, herm_rotY_ep_ep, herm_rotY_em_ep,
      herm_rotY_e0_ep] <;> norm_num

private lemma herm_rotY_v0_w3 (a : Fin 7) :
    hermMetric (so3TensorRep rotY (w3Vec 0).1) (w3Vec a).1 ≠ 0 := by
  change hermMetric (so3TensorRep rotY (symmOp (w3Raw 0))) (symmOp (w3Raw a)) ≠ 0
  rw [symmOp_w3_0, ← hermMetric_symmOp_left,
    symmOp_eq_of_isTotallySymm (IsTotallySymm.map_so3TensorRep rotY fun _ _ _ ↦ by
      simp only [tens3_entry]; constructor <;> ring)]
  fin_cases a <;>
    simp only [w3Raw, hermMetric_sub_right, hermMetric_smul_right,
      so3TensorRep_tens3, hermMetric_tens3, herm_rotY_ep_ep, herm_rotY_ep_em,
      herm_rotY_ep_e0, map_ofNat] <;> norm_num

/-- Irreducibility of the $7$-dimensional weight-$3$ representation $\mathfrak{T}^3_3$. -/
theorem subspaceW3_isIrreducible : Representation.IsIrreducible subspaceW3.toRepresentation :=
  have hok := lamZ_exp_ok w3Exp (fun a ↦ by fin_cases a <;> simp [w3Exp])
    (fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp [w3Exp] at h <;> rfl)
  isIrreducible_of_rotZ_rotY w3Vec 0 rotZ rotY (fun a ↦ lamZ ^ w3Exp a)
    hok.1 hok.2 finrank_subspaceW3 w3Vec_eig herm_rotY_w3_v0 herm_rotY_v0_w3

end Irreducibility

/-! ### 5. Threefold Irreducible Weight-1 Decomposition of $\mathfrak{T}^3_1$ -/

section WeightOneDecomposition

/-- Standard $3$-dimensional complex representation of $\mathrm{SO}(3)$ on $\mathbb{C}^3$,
acting by left matrix-vector multiplication $g \cdot u = g_{\mathbb{C}} u$. -/
noncomputable def so3StdRep :
    Representation ℂ (Matrix.specialOrthogonalGroup (Fin 3) ℝ) (Fin 3 → ℂ) where
  toFun g := Matrix.toLin' (g.1.map Complex.ofReal)
  map_one' := by
    apply LinearMap.ext; intro u; funext i
    simp
  map_mul' g₁ g₂ := by
    apply LinearMap.ext; intro u; funext i
    have hmap : (g₁.1 * g₂.1).map Complex.ofReal =
        g₁.1.map Complex.ofReal * g₂.1.map Complex.ofReal := by
      ext a b; simp [Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]
    change ((g₁.1 * g₂.1).map Complex.ofReal *ᵥ u) i =
      (g₁.1.map Complex.ofReal *ᵥ (g₂.1.map Complex.ofReal *ᵥ u)) i
    rw [hmap, Matrix.mulVec_mulVec]

theorem so3StdRep_def (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    so3StdRep g = Matrix.toLin' (g.1.map Complex.ofReal) := rfl

@[simp] theorem so3StdRep_apply (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (u : Fin 3 → ℂ) :
    so3StdRep g u = (g.1.map Complex.ofReal) *ᵥ u := rfl

private def stdBasis : Fin 3 → (Fin 3 → ℂ)
  | 0 => epVec
  | 1 => e0Vec
  | 2 => emVec

private def stdExp : Fin 3 → ℤ
  | 0 => 1
  | 1 => 0
  | 2 => -1

private lemma stdBasis_eig (i : Fin 3) :
    so3StdRep rotZ (stdBasis i) = (lamZ ^ stdExp i) • stdBasis i := by
  fin_cases i
  · simpa [stdBasis, stdExp, so3StdRep_apply] using mulVec_rotZ_ep
  · simpa [stdBasis, stdExp, so3StdRep_apply] using mulVec_rotZ_e0
  · simpa [stdBasis, stdExp, so3StdRep_apply] using mulVec_rotZ_em

private lemma vecHerm_sum_left {n : ℕ} (f : Fin n → (Fin 3 → ℂ)) (v : Fin 3 → ℂ) :
    vecHerm (∑ i, f i) v = ∑ i, vecHerm (f i) v := by
  simp only [vecHerm_def, Finset.sum_apply, Finset.sum_mul]; rw [Finset.sum_comm]

private lemma vecHerm_smul_left (c : ℂ) (u v : Fin 3 → ℂ) :
    vecHerm (c • u) v = c * vecHerm u v := by
  simp only [vecHerm_def, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

private lemma stdBasis_orth {i j : Fin 3} (hij : i ≠ j) :
    vecHerm (stdBasis i) (stdBasis j) = 0 := by
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd rfl hij
    | simp [stdBasis, vecHerm_def, epVec, emVec, e0Vec, Fin.sum_univ_three]

private lemma stdBasis_self_ne (i : Fin 3) : vecHerm (stdBasis i) (stdBasis i) ≠ 0 := by
  fin_cases i <;> simp [stdBasis, vecHerm_def, epVec, emVec, e0Vec, Fin.sum_univ_three]

private lemma stdBasis_linearIndependent : LinearIndependent ℂ stdBasis := by
  rw [Fintype.linearIndependent_iff]; intro c hc i
  have h0 : vecHerm (∑ k, c k • stdBasis k) (stdBasis i) = 0 := by
    rw [hc]; simp [vecHerm_def]
  rw [vecHerm_sum_left, Finset.sum_eq_single i
    (fun k _ hki ↦ by rw [vecHerm_smul_left, stdBasis_orth hki, mul_zero])
    (fun hi ↦ absurd (Finset.mem_univ i) hi), vecHerm_smul_left] at h0
  exact (mul_eq_zero.mp h0).resolve_right (stdBasis_self_ne i)

private lemma stdBasis_coeff_ne_zero {y : Fin 3 → ℂ} {d : Fin 3 → ℂ}
    (hd : ∑ i, d i • stdBasis i = y) {j : Fin 3} (hynz : vecHerm y (stdBasis j) ≠ 0) :
    d j ≠ 0 := by
  intro hd0; apply hynz
  rw [← hd, vecHerm_sum_left]; refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases hij : i = j
  · subst hij; rw [hd0, zero_smul, vecHerm_def]; simp
  · rw [vecHerm_smul_left, stdBasis_orth hij, mul_zero]

/-- Irreducibility of the standard $3$-dimensional complex $\mathrm{SO}(3)$ representation on
$\mathbb{C}^3$. -/
theorem so3StdRep_isIrreducible : Representation.IsIrreducible so3StdRep := by
  have hok := lamZ_exp_ok stdExp (fun i ↦ by fin_cases i <;> simp [stdExp])
    (fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp [stdExp] at h <;> rfl)
  have hspan : Submodule.span ℂ (Set.range stdBasis) = ⊤ :=
    stdBasis_linearIndependent.span_eq_top_of_card_eq_finrank (by simp)
  have hnt : Nontrivial (Subrepresentation so3StdRep) := ⟨⟨⊥, ⊤, fun h ↦ by
    have hmem : e0Vec ∈ (⊤ : Subrepresentation so3StdRep) := trivial
    rw [← h] at hmem
    have h2 := congrFun (hmem : e0Vec = 0) 2
    simp [e0Vec] at h2⟩⟩
  have hY_to : ∀ i : Fin 3, vecHerm (so3StdRep rotY (stdBasis i)) (stdBasis 0) ≠ 0 := fun i ↦ by
    fin_cases i <;>
      simp [stdBasis, so3StdRep_apply, herm_rotY_ep_ep, herm_rotY_e0_ep, herm_rotY_em_ep]
  have hY_from : ∀ i : Fin 3, vecHerm (so3StdRep rotY (stdBasis 0)) (stdBasis i) ≠ 0 := fun i ↦ by
    fin_cases i <;>
      simp [stdBasis, so3StdRep_apply, herm_rotY_ep_ep, herm_rotY_ep_e0, herm_rotY_ep_em]
  refine ⟨fun S ↦ ?_⟩; by_cases hbot : S.toSubmodule = ⊥
  · left; exact Subrepresentation.toSubmodule_injective hbot
  · right
    have hSrZ : ∀ v ∈ S.toSubmodule, so3StdRep rotZ v ∈ S.toSubmodule :=
      fun v hv ↦ S.apply_mem_toSubmodule rotZ hv
    obtain ⟨x, hxS, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp
      (hspan ▸ Submodule.mem_top : x ∈ Submodule.span ℂ (Set.range stdBasis))
    have hck : ∃ k, c k ≠ 0 := by
      by_contra hnone; push Not at hnone; apply hx0; rw [← hc]; simp [hnone]
    rcases hck with ⟨k, hck⟩
    have hbk := mem_of_eigenvector_decomp hok.1 stdBasis_eig hSrZ (Finset.mem_univ k)
      (hc.symm ▸ hxS) hck
    obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp
      (hspan ▸ Submodule.mem_top :
        so3StdRep rotY (stdBasis k) ∈ Submodule.span ℂ (Set.range stdBasis))
    have hb0 := mem_of_eigenvector_decomp hok.1 stdBasis_eig hSrZ (Finset.mem_univ 0)
      (hd ▸ S.apply_mem_toSubmodule rotY hbk) (stdBasis_coeff_ne_zero hd (hY_to k))
    obtain ⟨e, he⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp
      (hspan ▸ Submodule.mem_top :
        so3StdRep rotY (stdBasis 0) ∈ Submodule.span ℂ (Set.range stdBasis))
    have hbi : ∀ i, stdBasis i ∈ S.toSubmodule := fun i ↦
      mem_of_eigenvector_decomp hok.1 stdBasis_eig hSrZ (Finset.mem_univ i)
        (he ▸ S.apply_mem_toSubmodule rotY hb0) (stdBasis_coeff_ne_zero he (hY_from i))
    apply Subrepresentation.toSubmodule_injective
    change S.toSubmodule = ⊤; rw [eq_top_iff, ← hspan, Submodule.span_le]
    rintro _ ⟨i, rfl⟩; exact hbi i

private lemma isIrreducible_of_repEquiv {G V W : Type*} [Monoid G]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρV : Representation ℂ G V} {ρW : Representation ℂ G W}
    (e : V ≃ₗ[ℂ] W) (he : ∀ g v, e (ρV g v) = ρW g (e v))
    (hV : Representation.IsIrreducible ρV) : Representation.IsIrreducible ρW := by
  have hntV : Nontrivial (Subrepresentation ρV) := hV.toNontrivial
  have hntW : Nontrivial (Subrepresentation ρW) := by
    obtain ⟨A, B, hAB⟩ := hntV
    have hbot_ne_top : (⊥ : Subrepresentation ρV) ≠ ⊤ := fun h ↦ hAB (by
      have hA := hV.eq_bot_or_eq_top A; have hB := hV.eq_bot_or_eq_top B
      rcases hA with rfl | rfl <;> rcases hB with rfl | rfl <;> simp [h])
    refine ⟨⟨⊥, ⊤, fun h ↦ hbot_ne_top (Subrepresentation.toSubmodule_injective ?_)⟩⟩
    change (⊥ : Submodule ℂ V) = ⊤
    ext v; simp only [Submodule.mem_bot, Submodule.mem_top, iff_true]
    have hmem : e v ∈ (⊤ : Subrepresentation ρW) := trivial
    rw [← h] at hmem
    exact e.injective ((hmem : e v = 0).trans (map_zero e).symm)
  refine ⟨fun S ↦ ?_⟩
  let S' : Subrepresentation ρV :=
    { toSubmodule := Submodule.comap e.toLinearMap S.toSubmodule
      apply_mem_toSubmodule := fun g v hv ↦ by
        change e (ρV g v) ∈ S.toSubmodule
        rw [he g v]; exact S.apply_mem_toSubmodule g hv }
  rcases hV.eq_bot_or_eq_top S' with hbot | htop
  · left; apply Subrepresentation.toSubmodule_injective
    change S.toSubmodule = ⊥; rw [eq_bot_iff]; intro w hw
    have hv : e.symm w ∈ S'.toSubmodule := by
      change e (e.symm w) ∈ S.toSubmodule; simpa using hw
    rw [hbot] at hv
    have hv0 : e.symm w = 0 := hv
    simpa [hv0] using (e.apply_symm_apply w).symm
  · right; apply Subrepresentation.toSubmodule_injective
    change S.toSubmodule = ⊤; rw [eq_top_iff]; intro w _
    have hv : e.symm w ∈ S'.toSubmodule := by rw [htop]; trivial
    change e (e.symm w) ∈ S.toSubmodule at hv
    simpa using hv

private lemma sum_so3_row_orth_c (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (p r : Fin 3) :
    ∑ i, (g.1 p i : ℂ) * (g.1 r i : ℂ) = if p = r then 1 else 0 := by
  have horth := (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp
    (Matrix.mem_specialOrthogonalGroup_iff.mp g.2).1
  have hpr : ∑ i, g.1 p i * g.1 r i = if p = r then (1 : ℝ) else 0 := by
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using
      congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M p r) horth
  simpa [Complex.ofReal_sum, Complex.ofReal_mul, apply_ite Complex.ofReal] using
    congrArg (Complex.ofReal : ℝ → ℂ) hpr

private lemma so3TensorRep_weightOneLin (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (u v w : Fin 3 → ℂ) :
    so3TensorRep g (weightOneLin (u, v, w)) =
      weightOneLin (so3StdRep g u, so3StdRep g v, so3StdRep g w) := by
  have hdelta : ∀ (p r s : Fin 3) (a : Fin 3 → ℂ),
      (∑ i, ∑ j, ∑ k, (g.1 p i : ℂ) * (g.1 r j : ℂ) * (g.1 s k : ℂ) *
        ((if i = j then (1 : ℂ) else 0) * a k)) =
        (if p = r then (1 : ℂ) else 0) * (so3StdRep g a s) := fun p r s a ↦ by
    have hrot : (∑ i, ∑ j, ∑ k, (g.1 p i : ℂ) * (g.1 r j : ℂ) * (g.1 s k : ℂ) *
        ((if i = j then (1 : ℂ) else 0) * a k)) =
        ∑ k, ∑ i, ∑ j, (g.1 p i : ℂ) * (g.1 r j : ℂ) * (g.1 s k : ℂ) *
          ((if i = j then (1 : ℂ) else 0) * a k) :=
      (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
    rw [hrot]
    calc ∑ k, ∑ i, ∑ j, (g.1 p i : ℂ) * (g.1 r j : ℂ) * (g.1 s k : ℂ) *
            ((if i = j then (1 : ℂ) else 0) * a k)
        = ∑ k, (∑ i, (g.1 p i : ℂ) * (g.1 r i : ℂ)) * ((g.1 s k : ℂ) * a k) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [Ne.symm hj])
            (fun hi ↦ absurd (Finset.mem_univ i) hi)]; simp only [↓reduceIte, one_mul]; ring
      _ = (if p = r then (1 : ℂ) else 0) * (so3StdRep g a s) := by
          simp_rw [sum_so3_row_orth_c, ← Finset.mul_sum]; rfl
  apply hypermatrix3_ext; intro p r s
  rw [so3TensorRep_entry, weightOneLin_entry]
  simp_rw [weightOneLin_entry, mul_add, Finset.sum_add_distrib]
  have h2 : (∑ i, ∑ j, ∑ k, (g.1 p i : ℂ) * (g.1 r j : ℂ) * (g.1 s k : ℂ) *
      ((if i = k then (1 : ℂ) else 0) * v j)) =
      (if p = s then (1 : ℂ) else 0) * so3StdRep g v r := by
    have hsw : (∑ i, ∑ j, ∑ k, (g.1 p i : ℂ) * (g.1 r j : ℂ) * (g.1 s k : ℂ) *
        ((if i = k then (1 : ℂ) else 0) * v j)) =
        ∑ i, ∑ k, ∑ j, (g.1 p i : ℂ) * (g.1 s k : ℂ) * (g.1 r j : ℂ) *
          ((if i = k then (1 : ℂ) else 0) * v j) :=
      Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_comm).trans
        (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)
    rw [hsw]; exact hdelta p s r v
  have h3 : (∑ i, ∑ j, ∑ k, (g.1 p i : ℂ) * (g.1 r j : ℂ) * (g.1 s k : ℂ) *
      ((if j = k then (1 : ℂ) else 0) * w i)) =
      (if r = s then (1 : ℂ) else 0) * so3StdRep g w p := by
    have hsw : (∑ i, ∑ j, ∑ k, (g.1 p i : ℂ) * (g.1 r j : ℂ) * (g.1 s k : ℂ) *
        ((if j = k then (1 : ℂ) else 0) * w i)) =
        ∑ j, ∑ k, ∑ i, (g.1 r j : ℂ) * (g.1 s k : ℂ) * (g.1 p i : ℂ) *
          ((if j = k then (1 : ℂ) else 0) * w i) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_comm).trans
        (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)
    rw [hsw]; exact hdelta r s p w
  rw [hdelta p r s u, h2, h3]

/-- First irreducible weight-$1$ subrepresentation of $\mathfrak{T}^3_1$:
$\{T \in \mathfrak{T}^3 : \exists u \in \mathbb{C}^3,\ T_{ijk} = \delta_{ij} u_k\}$. -/
def subspaceW1Comp₁ : Subrepresentation so3TensorRep where
  toSubmodule :=
    { carrier := {T : T3 | ∃ u : Fin 3 → ℂ, ∀ i j k,
        entry T i j k = (if i = j then (1 : ℂ) else 0) * u k}
      zero_mem' := ⟨0, fun _ _ _ ↦ by simp⟩
      add_mem' := fun ⟨u₁, h1⟩ ⟨u₂, h2⟩ ↦ ⟨u₁ + u₂, fun i j k ↦ by
        simp only [entry_add, Pi.add_apply, h1 i j k, h2 i j k]; ring⟩
      smul_mem' := fun c _ ⟨u, hu⟩ ↦ ⟨c • u, fun i j k ↦ by
        simp only [entry_smul, Pi.smul_apply, smul_eq_mul, hu i j k]; ring⟩ }
  apply_mem_toSubmodule g T := fun ⟨u, hu⟩ ↦ by
    have hT : T = weightOneLin (u, 0, 0) :=
      hypermatrix3_ext fun i j k ↦ by simp [hu i j k, weightOneLin_entry]
    rw [hT, so3TensorRep_weightOneLin, map_zero]
    exact ⟨so3StdRep g u, fun i j k ↦ by simp [weightOneLin_entry]⟩

/-- Second irreducible weight-$1$ subrepresentation of $\mathfrak{T}^3_1$:
$\{T \in \mathfrak{T}^3 : \exists v \in \mathbb{C}^3,\ T_{ijk} = \delta_{ik} v_j\}$. -/
def subspaceW1Comp₂ : Subrepresentation so3TensorRep where
  toSubmodule :=
    { carrier := {T : T3 | ∃ v : Fin 3 → ℂ, ∀ i j k,
        entry T i j k = (if i = k then (1 : ℂ) else 0) * v j}
      zero_mem' := ⟨0, fun _ _ _ ↦ by simp⟩
      add_mem' := fun ⟨v₁, h1⟩ ⟨v₂, h2⟩ ↦ ⟨v₁ + v₂, fun i j k ↦ by
        simp only [entry_add, Pi.add_apply, h1 i j k, h2 i j k]; ring⟩
      smul_mem' := fun c _ ⟨v, hv⟩ ↦ ⟨c • v, fun i j k ↦ by
        simp only [entry_smul, Pi.smul_apply, smul_eq_mul, hv i j k]; ring⟩ }
  apply_mem_toSubmodule g T := fun ⟨v, hv⟩ ↦ by
    have hT : T = weightOneLin (0, v, 0) :=
      hypermatrix3_ext fun i j k ↦ by simp [hv i j k, weightOneLin_entry]
    rw [hT, so3TensorRep_weightOneLin, map_zero]
    exact ⟨so3StdRep g v, fun i j k ↦ by simp [weightOneLin_entry]⟩

/-- Third irreducible weight-$1$ subrepresentation of $\mathfrak{T}^3_1$:
$\{T \in \mathfrak{T}^3 : \exists w \in \mathbb{C}^3,\ T_{ijk} = \delta_{jk} w_i\}$. -/
def subspaceW1Comp₃ : Subrepresentation so3TensorRep where
  toSubmodule :=
    { carrier := {T : T3 | ∃ w : Fin 3 → ℂ, ∀ i j k,
        entry T i j k = (if j = k then (1 : ℂ) else 0) * w i}
      zero_mem' := ⟨0, fun _ _ _ ↦ by simp⟩
      add_mem' := fun ⟨w₁, h1⟩ ⟨w₂, h2⟩ ↦ ⟨w₁ + w₂, fun i j k ↦ by
        simp only [entry_add, Pi.add_apply, h1 i j k, h2 i j k]; ring⟩
      smul_mem' := fun c _ ⟨w, hw⟩ ↦ ⟨c • w, fun i j k ↦ by
        simp only [entry_smul, Pi.smul_apply, smul_eq_mul, hw i j k]; ring⟩ }
  apply_mem_toSubmodule g T := fun ⟨w, hw⟩ ↦ by
    have hT : T = weightOneLin (0, 0, w) :=
      hypermatrix3_ext fun i j k ↦ by simp [hw i j k, weightOneLin_entry]
    rw [hT, so3TensorRep_weightOneLin, map_zero]
    exact ⟨so3StdRep g w, fun i j k ↦ by simp [weightOneLin_entry]⟩

@[simp] theorem mem_subspaceW1Comp₁_iff (T : T3) :
    T ∈ subspaceW1Comp₁.toSubmodule ↔
      ∃ u : Fin 3 → ℂ, ∀ i j k, entry T i j k = (if i = j then (1 : ℂ) else 0) * u k := Iff.rfl

@[simp] theorem mem_subspaceW1Comp₂_iff (T : T3) :
    T ∈ subspaceW1Comp₂.toSubmodule ↔
      ∃ v : Fin 3 → ℂ, ∀ i j k, entry T i j k = (if i = k then (1 : ℂ) else 0) * v j := Iff.rfl

@[simp] theorem mem_subspaceW1Comp₃_iff (T : T3) :
    T ∈ subspaceW1Comp₃.toSubmodule ↔
      ∃ w : Fin 3 → ℂ, ∀ i j k, entry T i j k = (if j = k then (1 : ℂ) else 0) * w i := Iff.rfl

/-- $\mathrm{SO}(3)$-equivariant linear equivalence $\mathbb{C}^3 \simeq$ `subspaceW1Comp₁`. -/
noncomputable def w1Comp₁EquivStd : (Fin 3 → ℂ) ≃ₗ[ℂ] subspaceW1Comp₁.toSubmodule :=
  LinearEquiv.ofBijective
    ({ toFun := fun u ↦ ⟨weightOneLin (u, 0, 0), ⟨u, fun i j k ↦ by simp [weightOneLin_entry]⟩⟩
       map_add' := fun u₁ u₂ ↦ Subtype.ext (hypermatrix3_ext fun i j k ↦ by
         simp only [Submodule.coe_add, entry_add, weightOneLin_entry, Pi.add_apply, Pi.zero_apply]
         ring)
       map_smul' := fun c u ↦ Subtype.ext (hypermatrix3_ext fun i j k ↦ by
         simp only [RingHom.id_apply, SetLike.val_smul, entry_smul, weightOneLin_entry,
           Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
         ring) } : (Fin 3 → ℂ) →ₗ[ℂ] subspaceW1Comp₁.toSubmodule)
    ⟨fun u₁ u₂ h ↦ by
       have hval : weightOneLin (u₁, 0, 0) = weightOneLin (u₂, 0, 0) := congrArg Subtype.val h
       exact congrArg Prod.fst (weightOneLin_injective hval),
     fun ⟨T, ⟨u, hu⟩⟩ ↦ ⟨u, Subtype.ext (hypermatrix3_ext fun i j k ↦ by
       simp [weightOneLin_entry, hu i j k])⟩⟩

/-- $\mathrm{SO}(3)$-equivariant linear equivalence $\mathbb{C}^3 \simeq$ `subspaceW1Comp₂`. -/
noncomputable def w1Comp₂EquivStd : (Fin 3 → ℂ) ≃ₗ[ℂ] subspaceW1Comp₂.toSubmodule :=
  LinearEquiv.ofBijective
    ({ toFun := fun v ↦ ⟨weightOneLin (0, v, 0), ⟨v, fun i j k ↦ by simp [weightOneLin_entry]⟩⟩
       map_add' := fun v₁ v₂ ↦ Subtype.ext (hypermatrix3_ext fun i j k ↦ by
         simp only [Submodule.coe_add, entry_add, weightOneLin_entry, Pi.add_apply, Pi.zero_apply]
         ring)
       map_smul' := fun c v ↦ Subtype.ext (hypermatrix3_ext fun i j k ↦ by
         simp only [RingHom.id_apply, SetLike.val_smul, entry_smul, weightOneLin_entry,
           Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
         ring) } : (Fin 3 → ℂ) →ₗ[ℂ] subspaceW1Comp₂.toSubmodule)
    ⟨fun v₁ v₂ h ↦ by
       have hval : weightOneLin (0, v₁, 0) = weightOneLin (0, v₂, 0) := congrArg Subtype.val h
       exact congrArg (fun p ↦ p.2.1) (weightOneLin_injective hval),
     fun ⟨T, ⟨v, hv⟩⟩ ↦ ⟨v, Subtype.ext (hypermatrix3_ext fun i j k ↦ by
       simp [weightOneLin_entry, hv i j k])⟩⟩

/-- $\mathrm{SO}(3)$-equivariant linear equivalence $\mathbb{C}^3 \simeq$ `subspaceW1Comp₃`. -/
noncomputable def w1Comp₃EquivStd : (Fin 3 → ℂ) ≃ₗ[ℂ] subspaceW1Comp₃.toSubmodule :=
  LinearEquiv.ofBijective
    ({ toFun := fun w ↦ ⟨weightOneLin (0, 0, w), ⟨w, fun i j k ↦ by simp [weightOneLin_entry]⟩⟩
       map_add' := fun w₁ w₂ ↦ Subtype.ext (hypermatrix3_ext fun i j k ↦ by
         simp only [Submodule.coe_add, entry_add, weightOneLin_entry, Pi.add_apply, Pi.zero_apply]
         ring)
       map_smul' := fun c w ↦ Subtype.ext (hypermatrix3_ext fun i j k ↦ by
         simp only [RingHom.id_apply, SetLike.val_smul, entry_smul, weightOneLin_entry,
           Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
         ring) } : (Fin 3 → ℂ) →ₗ[ℂ] subspaceW1Comp₃.toSubmodule)
    ⟨fun w₁ w₂ h ↦ by
       have hval : weightOneLin (0, 0, w₁) = weightOneLin (0, 0, w₂) := congrArg Subtype.val h
       exact congrArg (fun p ↦ p.2.2) (weightOneLin_injective hval),
     fun ⟨T, ⟨w, hw⟩⟩ ↦ ⟨w, Subtype.ext (hypermatrix3_ext fun i j k ↦ by
       simp [weightOneLin_entry, hw i j k])⟩⟩

theorem w1Comp₁EquivStd_so3 (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (u : Fin 3 → ℂ) :
    w1Comp₁EquivStd (so3StdRep g u) = subspaceW1Comp₁.toRepresentation g (w1Comp₁EquivStd u) := by
  apply Subtype.ext
  change weightOneLin (so3StdRep g u, 0, 0) = so3TensorRep g (weightOneLin (u, 0, 0))
  rw [so3TensorRep_weightOneLin, map_zero]

theorem w1Comp₂EquivStd_so3 (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (v : Fin 3 → ℂ) :
    w1Comp₂EquivStd (so3StdRep g v) = subspaceW1Comp₂.toRepresentation g (w1Comp₂EquivStd v) := by
  apply Subtype.ext
  change weightOneLin (0, so3StdRep g v, 0) = so3TensorRep g (weightOneLin (0, v, 0))
  rw [so3TensorRep_weightOneLin, map_zero]

theorem w1Comp₃EquivStd_so3 (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (w : Fin 3 → ℂ) :
    w1Comp₃EquivStd (so3StdRep g w) = subspaceW1Comp₃.toRepresentation g (w1Comp₃EquivStd w) := by
  apply Subtype.ext
  change weightOneLin (0, 0, so3StdRep g w) = so3TensorRep g (weightOneLin (0, 0, w))
  rw [so3TensorRep_weightOneLin, map_zero]

theorem finrank_subspaceW1Comp₁ : Module.finrank ℂ subspaceW1Comp₁.toSubmodule = 3 := by
  rw [← w1Comp₁EquivStd.finrank_eq]; simp

theorem finrank_subspaceW1Comp₂ : Module.finrank ℂ subspaceW1Comp₂.toSubmodule = 3 := by
  rw [← w1Comp₂EquivStd.finrank_eq]; simp

theorem finrank_subspaceW1Comp₃ : Module.finrank ℂ subspaceW1Comp₃.toSubmodule = 3 := by
  rw [← w1Comp₃EquivStd.finrank_eq]; simp

/-- Irreducibility of the first $3$-dimensional weight-$1$ component `subspaceW1Comp₁`. -/
theorem subspaceW1Comp₁_isIrreducible :
    Representation.IsIrreducible subspaceW1Comp₁.toRepresentation :=
  isIrreducible_of_repEquiv w1Comp₁EquivStd w1Comp₁EquivStd_so3 so3StdRep_isIrreducible

/-- Irreducibility of the second $3$-dimensional weight-$1$ component `subspaceW1Comp₂`. -/
theorem subspaceW1Comp₂_isIrreducible :
    Representation.IsIrreducible subspaceW1Comp₂.toRepresentation :=
  isIrreducible_of_repEquiv w1Comp₂EquivStd w1Comp₂EquivStd_so3 so3StdRep_isIrreducible

/-- Irreducibility of the third $3$-dimensional weight-$1$ component `subspaceW1Comp₃`. -/
theorem subspaceW1Comp₃_isIrreducible :
    Representation.IsIrreducible subspaceW1Comp₃.toRepresentation :=
  isIrreducible_of_repEquiv w1Comp₃EquivStd w1Comp₃EquivStd_so3 so3StdRep_isIrreducible

/-- The family of three $3$-dimensional irreducible weight-$1$ submodules of `T3`. -/
def w1CompSubspace : Fin 3 → Submodule ℂ T3
  | 0 => subspaceW1Comp₁.toSubmodule
  | 1 => subspaceW1Comp₂.toSubmodule
  | 2 => subspaceW1Comp₃.toSubmodule

theorem w1CompSubspace_def (i : Fin 3) :
    w1CompSubspace i = match i with
      | 0 => subspaceW1Comp₁.toSubmodule
      | 1 => subspaceW1Comp₂.toSubmodule
      | 2 => subspaceW1Comp₃.toSubmodule := rfl

@[simp] theorem w1CompSubspace_zero : w1CompSubspace 0 = subspaceW1Comp₁.toSubmodule := rfl
@[simp] theorem w1CompSubspace_one : w1CompSubspace 1 = subspaceW1Comp₂.toSubmodule := rfl
@[simp] theorem w1CompSubspace_two : w1CompSubspace 2 = subspaceW1Comp₃.toSubmodule := rfl

/-- The three weight-$1$ components are linearly independent (`iSupIndep`). -/
theorem iSupIndep_w1CompSubspace : iSupIndep w1CompSubspace := by
  rw [iSupIndep_def]
  intro i
  rw [Submodule.disjoint_def]
  intro T hTi hTother
  have hmem_other : ∀ j : Fin 3,
      (⨆ (k : Fin 3) (_ : k ≠ j), w1CompSubspace k) ≤
        match j with
        | 0 => subspaceW1Comp₂.toSubmodule ⊔ subspaceW1Comp₃.toSubmodule
        | 1 => subspaceW1Comp₁.toSubmodule ⊔ subspaceW1Comp₃.toSubmodule
        | 2 => subspaceW1Comp₁.toSubmodule ⊔ subspaceW1Comp₂.toSubmodule := fun j ↦ by
    refine iSup_le fun k ↦ iSup_le fun hkj ↦ ?_
    fin_cases j <;> fin_cases k <;> simp_all [le_sup_left, le_sup_right]
  fin_cases i
  · rcases (mem_subspaceW1Comp₁_iff T).mp hTi with ⟨u, hu⟩
    have hsup := hmem_other 0 hTother
    rcases Submodule.mem_sup.mp hsup with ⟨T₂, hT₂, T₃, hT₃, hsum⟩
    rcases (mem_subspaceW1Comp₂_iff T₂).mp hT₂ with ⟨v, hv⟩
    rcases (mem_subspaceW1Comp₃_iff T₃).mp hT₃ with ⟨w, hw⟩
    have hEq : weightOneLin (u, -v, -w) = 0 := hypermatrix3_ext fun i j k ↦ by
      have hijk : entry T i j k = entry T₂ i j k + entry T₃ i j k := by
        rw [← hsum, entry_add]
      simp only [weightOneLin_entry, entry_zero, Pi.neg_apply, hu i j k, hv i j k, hw i j k] at *
      linear_combination hijk
    have hu0 : u = 0 := congrArg Prod.fst
      (weightOneLin_injective (hEq.trans (map_zero weightOneLin).symm))
    exact hypermatrix3_ext fun i j k ↦ by simp [hu i j k, hu0]
  · rcases (mem_subspaceW1Comp₂_iff T).mp hTi with ⟨v, hv⟩
    have hsup := hmem_other 1 hTother
    rcases Submodule.mem_sup.mp hsup with ⟨T₁, hT₁, T₃, hT₃, hsum⟩
    rcases (mem_subspaceW1Comp₁_iff T₁).mp hT₁ with ⟨u, hu⟩
    rcases (mem_subspaceW1Comp₃_iff T₃).mp hT₃ with ⟨w, hw⟩
    have hEq : weightOneLin (-u, v, -w) = 0 := hypermatrix3_ext fun i j k ↦ by
      have hijk : entry T i j k = entry T₁ i j k + entry T₃ i j k := by
        rw [← hsum, entry_add]
      simp only [weightOneLin_entry, entry_zero, Pi.neg_apply, hu i j k, hv i j k, hw i j k] at *
      linear_combination hijk
    have hv0 : v = 0 := congrArg (fun p ↦ p.2.1)
      (weightOneLin_injective (hEq.trans (map_zero weightOneLin).symm))
    exact hypermatrix3_ext fun i j k ↦ by simp [hv i j k, hv0]
  · rcases (mem_subspaceW1Comp₃_iff T).mp hTi with ⟨w, hw⟩
    have hsup := hmem_other 2 hTother
    rcases Submodule.mem_sup.mp hsup with ⟨T₁, hT₁, T₂, hT₂, hsum⟩
    rcases (mem_subspaceW1Comp₁_iff T₁).mp hT₁ with ⟨u, hu⟩
    rcases (mem_subspaceW1Comp₂_iff T₂).mp hT₂ with ⟨v, hv⟩
    have hEq : weightOneLin (-u, -v, w) = 0 := hypermatrix3_ext fun i j k ↦ by
      have hijk : entry T i j k = entry T₁ i j k + entry T₂ i j k := by
        rw [← hsum, entry_add]
      simp only [weightOneLin_entry, entry_zero, Pi.neg_apply, hu i j k, hv i j k, hw i j k] at *
      linear_combination hijk
    have hw0 : w = 0 := congrArg (fun p ↦ p.2.2)
      (weightOneLin_injective (hEq.trans (map_zero weightOneLin).symm))
    exact hypermatrix3_ext fun i j k ↦ by simp [hw i j k, hw0]

/-- The three weight-$1$ components span `subspaceW1`. -/
theorem iSup_w1CompSubspace : ⨆ i : Fin 3, w1CompSubspace i = subspaceW1.toSubmodule := by
  apply le_antisymm
  · refine iSup_le fun i ↦ ?_; fin_cases i <;> intro T hT
    · rcases (mem_subspaceW1Comp₁_iff T).mp hT with ⟨u, hu⟩
      exact (mem_subspaceW1_iff T).mpr ⟨u, 0, 0, fun i j k ↦ by simp [hu i j k]⟩
    · rcases (mem_subspaceW1Comp₂_iff T).mp hT with ⟨v, hv⟩
      exact (mem_subspaceW1_iff T).mpr ⟨0, v, 0, fun i j k ↦ by simp [hv i j k]⟩
    · rcases (mem_subspaceW1Comp₃_iff T).mp hT with ⟨w, hw⟩
      exact (mem_subspaceW1_iff T).mpr ⟨0, 0, w, fun i j k ↦ by simp [hw i j k]⟩
  · intro T hT
    rcases (mem_subspaceW1_iff T).mp hT with ⟨u, v, w, hT⟩
    have hsplit : T = weightOneLin (u, 0, 0) + weightOneLin (0, v, 0) + weightOneLin (0, 0, w) :=
      hypermatrix3_ext fun i j k ↦ by simp [hT i j k, weightOneLin_entry]
    rw [hsplit]
    exact Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.mem_iSup_of_mem 0 ⟨u, fun i j k ↦ by simp [weightOneLin_entry]⟩)
      (Submodule.mem_iSup_of_mem 1 ⟨v, fun i j k ↦ by simp [weightOneLin_entry]⟩))
      (Submodule.mem_iSup_of_mem 2 ⟨w, fun i j k ↦ by simp [weightOneLin_entry]⟩)

/-- The three weight-$1$ components viewed as submodules of `subspaceW1.toSubmodule`. -/
def w1CompInW1 (i : Fin 3) : Submodule ℂ subspaceW1.toSubmodule :=
  (w1CompSubspace i).comap subspaceW1.toSubmodule.subtype

theorem w1CompInW1_def (i : Fin 3) :
    w1CompInW1 i = (w1CompSubspace i).comap subspaceW1.toSubmodule.subtype := rfl

/-- Internal direct-sum decomposition of $\mathfrak{T}^3_1$ into three irreducible $3$-dimensional
weight-$1$ subrepresentations isomorphic to `so3StdRep`. -/
theorem isInternal_w1CompInW1 : DirectSum.IsInternal w1CompInW1 := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨?_, ?_⟩
  · rw [iSupIndep_def]
    intro i
    rw [Submodule.disjoint_def]
    intro x hx1 hx2
    have hle : ∀ j : Fin 3, Submodule.map subspaceW1.toSubmodule.subtype (w1CompInW1 j) ≤
        w1CompSubspace j := fun j _ ⟨y, hy, hyx⟩ ↦ hyx ▸ hy
    have hx1' : x.1 ∈ w1CompSubspace i := hx1
    have hmap_le : Submodule.map subspaceW1.toSubmodule.subtype
        (⨆ (j : Fin 3) (_ : j ≠ i), w1CompInW1 j) ≤
        ⨆ (j : Fin 3) (_ : j ≠ i), w1CompSubspace j := by
      rw [Submodule.map_iSup]
      refine iSup_le fun j ↦ ?_
      rw [Submodule.map_iSup]
      refine iSup_le fun hji ↦ (hle j).trans (le_iSup_of_le j (le_iSup_of_le hji le_rfl))
    have hx2' : x.1 ∈ ⨆ (j : Fin 3) (_ : j ≠ i), w1CompSubspace j :=
      hmap_le (Submodule.mem_map_of_mem hx2)
    have hdisj := iSupIndep_def.mp iSupIndep_w1CompSubspace i
    exact Subtype.ext (Submodule.disjoint_def.mp hdisj x.1 hx1' hx2')
  · rw [eq_top_iff]; rintro ⟨T, hT⟩ _
    rcases (mem_subspaceW1_iff T).mp hT with ⟨u, v, w, hTu⟩
    let t₁ : subspaceW1.toSubmodule :=
      ⟨weightOneLin (u, 0, 0), (mem_subspaceW1_iff _).mpr ⟨u, 0, 0, weightOneLin_entry u 0 0⟩⟩
    let t₂ : subspaceW1.toSubmodule :=
      ⟨weightOneLin (0, v, 0), (mem_subspaceW1_iff _).mpr ⟨0, v, 0, weightOneLin_entry 0 v 0⟩⟩
    let t₃ : subspaceW1.toSubmodule :=
      ⟨weightOneLin (0, 0, w), (mem_subspaceW1_iff _).mpr ⟨0, 0, w, weightOneLin_entry 0 0 w⟩⟩
    have hsplit : (⟨T, hT⟩ : subspaceW1.toSubmodule) = t₁ + t₂ + t₃ :=
      Subtype.ext (hypermatrix3_ext fun i j k ↦ by simp [t₁, t₂, t₃, hTu i j k, weightOneLin_entry])
    rw [hsplit]
    exact Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.mem_iSup_of_mem 0 ⟨u, fun i j k ↦ by simp [t₁, weightOneLin_entry]⟩)
      (Submodule.mem_iSup_of_mem 1 ⟨v, fun i j k ↦ by simp [t₂, weightOneLin_entry]⟩))
      (Submodule.mem_iSup_of_mem 2 ⟨w, fun i j k ↦ by simp [t₃, weightOneLin_entry]⟩)

end WeightOneDecomposition

end Papers.arxiv_2405_17907
