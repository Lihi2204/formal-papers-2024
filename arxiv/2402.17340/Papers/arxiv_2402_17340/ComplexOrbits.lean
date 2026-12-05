module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroyuki Ochiai, "A D-module approach to
   invariant distributions with finitely many orbits", arXiv:2402.17340 (v1),
   https://arxiv.org/abs/2402.17340. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Papers.arxiv_2402_17340.LieAlgebra

import Mathlib.Data.Set.Pairwise.Basic
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Complex Orbit Decompositions for $n = 2$

Formalization of Section 2.3.1 (and the complex part of the Remark in Section 2.3.2) of Hiroyuki
Ochiai, *A D-module approach to invariant distributions with finitely many orbits*
(`arXiv:2402.17340v1`), under standard Lean axioms:

- Algebraic subgroups $H_3 \le H_2 \le H_1 \le \mathrm{GL}(4, \mathbb{C})$, the involution
  $c \in \mathrm{GL}(4, \mathbb{C})$, and upper-triangular conjugates
  $\iota(H_3) \le \iota(H_2) \le \iota(H_1)$.
- Zariski locally closed strata $O_i, O'_j \subset \mathbb{C}^2$, $O_{ij} = O_i \times O'_j
  \subset \mathbb{C}^4$, and $O_{12c}, O_{21c}$ ($c \in \mathbb{C}^\times$), with disjoint
  partitions.
- Exact `MulAction.orbit` characterizations under $\iota(H_2)$, $\iota(H_3)$, and $\iota(H_1)$,
  and proof that $\iota(H_3)$ and $H_3$ have infinitely many orbits in $\mathbb{C}^4$.

## Main declarations

- `permCGL`, `iotaGrp`, `H1Grp`, `H2Grp`, `H3Grp`, `iotaH1Grp`, `iotaH2Grp`, `iotaH3Grp`,
  `instMulActionGL4`, `gl4_smul_eq_mulVec`: algebraic subgroups of $\mathrm{GL}(4, \mathbb{C})$,
  their $\iota$-conjugates, and the matrix-vector action on $\mathbb{C}^4$.
- `O`, `O'`, `Oij`, `O12c`, `O21c`, `iUnion_O_eq_univ`, `iUnion_O'_eq_univ`,
  `iUnion_Oij_eq_univ`, `iUnion_O12c_eq_O12`, `iUnion_O21c_eq_O21`: complex strata and disjoint
  partitions.
- `orbit_iotaH2Grp_eq_Oij`, `orbit_iotaH3Grp_eq_Oij`, `orbit_iotaH3Grp_eq_O12c`,
  `orbit_iotaH3Grp_eq_O21c`, `orbit_iotaH1Grp_eq`, `infinite_orbits_iotaH3Grp`,
  `infinite_orbits_H3Grp`: orbit decompositions and infinitude of $H_3$-orbits.

## Source correspondence

- `main.tex` (§2.3.1, lines 329–368; §2.3.2 Remark complex part,
  lines 397–402).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_17340

open Function

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Algebraic Subgroups of $\mathrm{GL}(4, \mathbb{C})$ and $\iota$-Conjugation -/

private lemma gl_mul_inv (g : Matrix.GeneralLinearGroup (Fin 4) ℂ) :
    g.1 * (g⁻¹ : Matrix.GeneralLinearGroup (Fin 4) ℂ).1 = 1 :=
  congrArg Units.val (mul_inv_cancel g)

private lemma gl_det_ne_zero (g : Matrix.GeneralLinearGroup (Fin 4) ℂ) : g.1.det ≠ 0 := by
  rw [← Matrix.GeneralLinearGroup.val_det_apply]; exact Units.ne_zero _

/-- Conjugation by `permC` preserves matrix determinants. -/
theorem det_iota (M : Matrix (Fin 4) (Fin 4) ℂ) : (iota M).det = M.det := by
  rw [iota_eq_mul, Matrix.det_mul, Matrix.det_mul, mul_comm (permC.det * M.det), ← mul_assoc,
    ← Matrix.det_mul, permC_mul_permC, Matrix.det_one, one_mul]

/-- Every matrix in $\iota(\mathfrak{h}_1)$ is upper triangular, so its determinant is the product
of its diagonal entries. -/
theorem det_eq_prod_diag_of_mem_iotaH1 {M : Matrix (Fin 4) (Fin 4) ℂ}
    (hM : M ∈ h1.map (iota : Matrix (Fin 4) (Fin 4) ℂ →ₗ⁅ℂ⁆ _)) :
    M.det = M 0 0 * M 1 1 * M 2 2 * M 3 3 := by
  rcases (mem_map_iota_h1_iff M).mp hM with ⟨h10, _, h20, h21, h30, h31, h32⟩
  have hut : M.IsUpperTriangular := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij <;> simp [h10, h20, h21, h30, h31, h32]
  rw [Matrix.det_of_isUpperTriangular hut, Fin.prod_univ_four]

/-- The determinant of any matrix in $\mathfrak{h}_1$ equals the product of its four diagonal
entries. -/
theorem det_eq_prod_diag_of_mem_h1 {M : Matrix (Fin 4) (Fin 4) ℂ} (hM : M ∈ h1) :
    M.det = M 0 0 * M 1 1 * M 2 2 * M 3 3 := by
  rw [← det_iota M, det_eq_prod_diag_of_mem_iotaH1 (M := iota M) ⟨M, hM, rfl⟩]
  simp only [iota_apply, show Equiv.swap (0 : Fin 4) 2 0 = 2 by decide,
    show Equiv.swap (0 : Fin 4) 2 1 = 1 by decide, show Equiv.swap (0 : Fin 4) 2 2 = 0 by decide,
    show Equiv.swap (0 : Fin 4) 2 3 = 3 by decide]
  ring

/-- The permutation matrix `permC` realized as an element of $\mathrm{GL}(4, \mathbb{C})$. -/
noncomputable def permCGL : Matrix.GeneralLinearGroup (Fin 4) ℂ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero permC <| left_ne_zero_of_mul_eq_one <| by
    rw [← Matrix.det_mul, permC_mul_permC, Matrix.det_one]

@[simp, grind =] theorem val_permCGL : (permCGL : Matrix (Fin 4) (Fin 4) ℂ) = permC := by rfl

/-- `permCGL` is involutive in $\mathrm{GL}(4, \mathbb{C})$. -/
@[simp] theorem permCGL_mul_permCGL : permCGL * permCGL = 1 := by
  ext i j; change (permC * permC) i j = (1 : Matrix (Fin 4) (Fin 4) ℂ) i j; rw [permC_mul_permC]

private lemma permC_conj_invol (A : Matrix (Fin 4) (Fin 4) ℂ) :
    permC * (permC * A * permC) * permC = A := by
  simp only [← Matrix.mul_assoc, permC_mul_permC, Matrix.one_mul]
  rw [Matrix.mul_assoc, permC_mul_permC, Matrix.mul_one]

/-- Conjugation by `permCGL` as a group automorphism of $\mathrm{GL}(4, \mathbb{C})$. -/
noncomputable def iotaGrp :
    Matrix.GeneralLinearGroup (Fin 4) ℂ ≃* Matrix.GeneralLinearGroup (Fin 4) ℂ where
  toFun g := permCGL * g * permCGL
  invFun g := permCGL * g * permCGL
  left_inv g := by ext i j; exact congrFun (congrFun (permC_conj_invol g.1) i) j
  right_inv g := by ext i j; exact congrFun (congrFun (permC_conj_invol g.1) i) j
  map_mul' g₁ g₂ := by
    ext i j
    have h : permC * (g₁.1 * g₂.1) * permC = (permC * g₁.1 * permC) * (permC * g₂.1 * permC) := by
      simp only [← Matrix.mul_assoc]; rw [Matrix.mul_assoc (permC * g₁.1) permC permC,
        permC_mul_permC, Matrix.mul_one]
    exact congrFun (congrFun h i) j

/-- Underlying matrix of `iotaGrp g` in terms of `iota`. -/
theorem val_iotaGrp (g : Matrix.GeneralLinearGroup (Fin 4) ℂ) :
    (iotaGrp g : Matrix (Fin 4) (Fin 4) ℂ) = iota g.1 := by rw [iota_eq_mul]; rfl

@[simp, grind =] theorem iotaGrp_apply (g : Matrix.GeneralLinearGroup (Fin 4) ℂ) (i j : Fin 4) :
    (iotaGrp g : Matrix (Fin 4) (Fin 4) ℂ) i j =
      (g : Matrix (Fin 4) (Fin 4) ℂ) (Equiv.swap (0 : Fin 4) 2 i)
        (Equiv.swap (0 : Fin 4) 2 j) := by rw [val_iotaGrp, iota_apply]

/-- `iotaGrp` is involutive: $\iota_G^{-1} = \iota_G$. -/
@[simp] theorem iotaGrp_symm : iotaGrp.symm = iotaGrp := by rfl

private lemma h1_mul_mem {A B : Matrix (Fin 4) (Fin 4) ℂ} (hA : A ∈ h1) (hB : B ∈ h1) :
    A * B ∈ h1 := by
  rcases (mem_h1_iff A).mp hA with ⟨h01, h02, h10, h12, h30, h31, h32⟩
  rcases (mem_h1_iff B).mp hB with ⟨g01, g02, g10, g12, g30, g31, g32⟩
  refine (mem_h1_iff _).mpr ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four,
      h01, h02, h10, h12, h30, h31, h32, g01, g02, g10, g12, g30, g31, g32]

private lemma h1_inv_mem {g : Matrix.GeneralLinearGroup (Fin 4) ℂ} (hg : g.1 ∈ h1) :
    (g⁻¹ : Matrix.GeneralLinearGroup (Fin 4) ℂ).1 ∈ h1 := by
  let gi := (g⁻¹ : Matrix.GeneralLinearGroup (Fin 4) ℂ).1
  have hgι := (mem_map_iota_h1_iff (iota g.1)).mp ⟨g.1, hg, rfl⟩
  have hmul : iota g.1 * iota gi = 1 := by
    rw [← val_iotaGrp, ← val_iotaGrp]
    exact congrArg Units.val (show iotaGrp g * iotaGrp g⁻¹ = 1 by
      rw [← map_mul, mul_inv_cancel, map_one])
  have hdet : (iota g.1).det ≠ 0 := by rw [det_iota]; exact gl_det_ne_zero g
  rw [det_eq_prod_diag_of_mem_iotaH1 (M := iota g.1) ⟨g.1, hg, rfl⟩] at hdet
  have hd1 : iota g.1 1 1 ≠ 0 := fun h ↦ hdet (by simp [h])
  have hd2 : iota g.1 2 2 ≠ 0 := fun h ↦ hdet (by simp [h])
  have hd3 : iota g.1 3 3 ≠ 0 := fun h ↦ hdet (by simp [h])
  rcases hgι with ⟨h10, h12, h20, h21, h30, h31, h32⟩
  have h3_row (j : Fin 4) (hj : j ≠ 3) : iota gi 3 j = 0 := by
    have hm := congrFun (congrFun hmul 3) j
    simp only [Matrix.mul_apply, Fin.sum_univ_four, Fin.isValue, h30, h31, h32, zero_mul,
      zero_add, Matrix.one_apply_ne hj.symm] at hm
    exact (mul_eq_zero.mp hm).resolve_left hd3
  have h_mid {i j : Fin 4} (hd : iota g.1 i i ≠ 0) (hij : i ≠ j) (hi0 : iota g.1 i 0 = 0)
      (hi1 : i ≠ 1 → iota g.1 i 1 = 0) (hi2 : i ≠ 2 → iota g.1 i 2 = 0) (hj3 : j ≠ 3) :
      iota gi i j = 0 := by
    have hm := congrFun (congrFun hmul i) j
    fin_cases i <;> simp_all [Matrix.mul_apply, Fin.sum_univ_four, h3_row j hj3,
      Matrix.one_apply_ne hij]
  rcases (mem_map_iota_h1_iff (iota gi)).mpr
      ⟨h_mid hd1 (by decide) h10 (fun h ↦ absurd rfl h) (fun _ ↦ h12) (by decide),
       h_mid hd1 (by decide) h10 (fun h ↦ absurd rfl h) (fun _ ↦ h12) (by decide),
       h_mid hd2 (by decide) h20 (fun _ ↦ h21) (fun h ↦ absurd rfl h) (by decide),
       h_mid hd2 (by decide) h20 (fun _ ↦ h21) (fun h ↦ absurd rfl h) (by decide),
       h3_row 0 (by decide), h3_row 1 (by decide), h3_row 2 (by decide)⟩ with ⟨A, hA, hAg⟩
  change gi ∈ h1; rw [← iota.injective hAg]; exact hA

/-- Algebraic subgroup $H_1 \le \mathrm{GL}(4, \mathbb{C})$ corresponding to $\mathfrak{h}_1$. -/
def H1Grp : Subgroup (Matrix.GeneralLinearGroup (Fin 4) ℂ) where
  carrier := {g | g.1 ∈ h1}
  one_mem' := by simp [mem_h1_iff]
  mul_mem' hA hB := h1_mul_mem hA hB
  inv_mem' hg := h1_inv_mem hg

@[simp, grind =]
theorem mem_H1Grp_iff (g : Matrix.GeneralLinearGroup (Fin 4) ℂ) : g ∈ H1Grp ↔ g.1 ∈ h1 := by rfl

private lemma h2_mul_mem {A B : Matrix (Fin 4) (Fin 4) ℂ} (hA : A ∈ h2) (hB : B ∈ h2) :
    A * B ∈ h2 := by
  rcases (mem_h2_iff A).mp hA with ⟨h01, h02, h10, h12, h13, h20, h23, h30, h31, h32⟩
  rcases (mem_h2_iff B).mp hB with ⟨g01, g02, g10, g12, g13, g20, g23, g30, g31, g32⟩
  refine (mem_h2_iff _).mpr ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four,
      h01, h02, h10, h12, h13, h20, h23, h30, h31, h32,
      g01, g02, g10, g12, g13, g20, g23, g30, g31, g32]

private lemma h2_inv_mem {g : Matrix.GeneralLinearGroup (Fin 4) ℂ} (hg : g.1 ∈ h2) :
    (g⁻¹ : Matrix.GeneralLinearGroup (Fin 4) ℂ).1 ∈ h2 := by
  let gi := (g⁻¹ : Matrix.GeneralLinearGroup (Fin 4) ℂ).1
  rcases (mem_h1_iff gi).mp (h1_inv_mem (h2_le_h1 hg)) with ⟨i01, i02, i10, i12, i30, i31, i32⟩
  rcases (mem_h2_iff g.1).mp hg with ⟨_, _, h10, h12, h13, h20, h23, _, _, _⟩
  have hmul : g.1 * gi = 1 := gl_mul_inv g
  have hdet := gl_det_ne_zero g
  rw [det_eq_prod_diag_of_mem_h1 (h2_le_h1 hg)] at hdet
  have hd1 : g.1 1 1 ≠ 0 := fun h ↦ hdet (by simp [h])
  have hd2 : g.1 2 2 ≠ 0 := fun h ↦ hdet (by simp [h])
  have i13 : gi 1 3 = 0 := by
    have hm := congrFun (congrFun hmul 1) 3
    simp only [Matrix.mul_apply, Fin.sum_univ_four, Fin.isValue, h10, h12, h13, zero_mul,
      zero_add, add_zero, Matrix.one_apply_ne (by decide : (1 : Fin 4) ≠ 3)] at hm
    exact (mul_eq_zero.mp hm).resolve_left hd1
  have i2_col (j : Fin 4) (hj : 2 ≠ j) (hij : gi 1 j = 0) : gi 2 j = 0 := by
    have hm := congrFun (congrFun hmul 2) j
    simp only [Matrix.mul_apply, Fin.sum_univ_four, Fin.isValue, h20, h23, hij, zero_mul,
      mul_zero, zero_add, add_zero, Matrix.one_apply_ne hj] at hm
    exact (mul_eq_zero.mp hm).resolve_left hd2
  exact (mem_h2_iff _).mpr ⟨i01, i02, i10, i12, i13, i2_col 0 (by decide) i10,
    i2_col 3 (by decide) i13, i30, i31, i32⟩

/-- Algebraic subgroup $H_2 \le H_1 \le \mathrm{GL}(4, \mathbb{C})$ corresponding to
$\mathfrak{h}_2$. -/
def H2Grp : Subgroup (Matrix.GeneralLinearGroup (Fin 4) ℂ) where
  carrier := {g | g.1 ∈ h2}
  one_mem' := by simp [mem_h2_iff]
  mul_mem' hA hB := h2_mul_mem hA hB
  inv_mem' hg := h2_inv_mem hg

@[simp, grind =] theorem mem_H2Grp_iff (g : Matrix.GeneralLinearGroup (Fin 4) ℂ) :
    g ∈ H2Grp ↔ g.1 ∈ h2 := by rfl

/-- Subgroup inclusion $H_2 \le H_1$. -/
theorem H2Grp_le_H1Grp : H2Grp ≤ H1Grp := fun _ hg ↦ h2_le_h1 hg

private lemma h3_mul_mem {A B : Matrix (Fin 4) (Fin 4) ℂ} (hA : A ∈ h3) (hB : B ∈ h3) :
    A * B ∈ h3 := by
  rcases (mem_h3_iff A).mp hA with ⟨hA2, h00, h22⟩
  rcases (mem_h2_iff A).mp hA2 with ⟨h01, h02, h10, h12, h13, h20, h23, h30, h31, h32⟩
  rcases (mem_h3_iff B).mp hB with ⟨hB2, g00, g22⟩
  rcases (mem_h2_iff B).mp hB2 with ⟨_, g02, g10, g12, _, g20, _, g30, _, g32⟩
  refine (mem_h3_iff _).mpr ⟨h2_mul_mem hA2 hB2, ?_, ?_⟩
  · simp [Matrix.mul_apply, Fin.sum_univ_four, h01, h02, h10, h12, h13, g10, g20, g30, h00, g00]
  · simp [Matrix.mul_apply, Fin.sum_univ_four, h20, h23, h30, h31, h32, g02, g12, g32, h22, g22]

private lemma h3_inv_mem {g : Matrix.GeneralLinearGroup (Fin 4) ℂ} (hg : g.1 ∈ h3) :
    (g⁻¹ : Matrix.GeneralLinearGroup (Fin 4) ℂ).1 ∈ h3 := by
  let gi := (g⁻¹ : Matrix.GeneralLinearGroup (Fin 4) ℂ).1
  have hg2 : gi ∈ h2 := h2_inv_mem (h3_le_h2 hg)
  have hmul : g.1 * gi = 1 := gl_mul_inv g
  rcases (mem_h3_iff g.1).mp hg with ⟨hA2, h00, h22⟩
  rcases (mem_h2_iff g.1).mp hA2 with ⟨h01, h02, h10, h12, h13, h20, h23, h30, h31, h32⟩
  rcases (mem_h2_iff gi).mp hg2 with ⟨_, _, _, i12, _, _, _, i30, _, _⟩
  refine (mem_h3_iff _).mpr ⟨hg2, ?_, ?_⟩
  · have hm0 := congrFun (congrFun hmul 0) 0; have hm1 := congrFun (congrFun hmul 1) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_four, Fin.isValue, h01, h02, i30, h10, h12, h13,
      h00, zero_mul, mul_zero, add_zero, zero_add, Matrix.one_apply_eq] at hm0 hm1
    exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one hm1) (hm0.trans hm1.symm)
  · have hm2 := congrFun (congrFun hmul 2) 2; have hm3 := congrFun (congrFun hmul 3) 3
    simp only [Matrix.mul_apply, Fin.sum_univ_four, Fin.isValue, h20, h23, i12, h30, h31, h32,
      h22, zero_mul, mul_zero, add_zero, zero_add, Matrix.one_apply_eq] at hm2 hm3
    exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one hm3) (hm2.trans hm3.symm)

/-- Algebraic subgroup $H_3 \le H_2 \le \mathrm{GL}(4, \mathbb{C})$ for $\mathfrak{h}_3$. -/
def H3Grp : Subgroup (Matrix.GeneralLinearGroup (Fin 4) ℂ) where
  carrier := {g | g.1 ∈ h3}
  one_mem' := by simp [mem_h3_iff, mem_h2_iff]
  mul_mem' hA hB := h3_mul_mem hA hB
  inv_mem' hg := h3_inv_mem hg

@[simp, grind =] theorem mem_H3Grp_iff (g : Matrix.GeneralLinearGroup (Fin 4) ℂ) :
    g ∈ H3Grp ↔ g.1 ∈ h3 := by rfl

/-- Subgroup inclusion $H_3 \le H_2$. -/
theorem H3Grp_le_H2Grp : H3Grp ≤ H2Grp := fun _ hg ↦ h3_le_h2 hg

/-- Upper-triangular conjugated subgroup $\iota(H_1) \le \mathrm{GL}(4, \mathbb{C})$. -/
noncomputable def iotaH1Grp : Subgroup (Matrix.GeneralLinearGroup (Fin 4) ℂ) :=
  H1Grp.map iotaGrp.toMonoidHom
/-- Block upper-triangular conjugated subgroup $\iota(H_2) \le \mathrm{GL}(4, \mathbb{C})$. -/
noncomputable def iotaH2Grp : Subgroup (Matrix.GeneralLinearGroup (Fin 4) ℂ) :=
  H2Grp.map iotaGrp.toMonoidHom
/-- Conjugated subgroup $\iota(H_3) \le \mathrm{GL}(4, \mathbb{C})$. -/
noncomputable def iotaH3Grp : Subgroup (Matrix.GeneralLinearGroup (Fin 4) ℂ) :=
  H3Grp.map iotaGrp.toMonoidHom

private lemma mem_map_iotaGrp_iff_of_sub {H : LieSubalgebra ℂ (Matrix (Fin 4) (Fin 4) ℂ)}
    {G : Subgroup (Matrix.GeneralLinearGroup (Fin 4) ℂ)}
    (hGH : ∀ x : Matrix.GeneralLinearGroup (Fin 4) ℂ, x ∈ G ↔ x.1 ∈ H)
    (g : Matrix.GeneralLinearGroup (Fin 4) ℂ) :
    g ∈ G.map iotaGrp.toMonoidHom ↔
      g.1 ∈ H.map (iota : Matrix (Fin 4) (Fin 4) ℂ →ₗ⁅ℂ⁆ _) := by
  refine ⟨fun ⟨a, ha, h⟩ ↦ h ▸ ⟨a.1, (hGH a).mp ha, (val_iotaGrp a).symm⟩, fun ⟨A, hA, hAg⟩ ↦
    ⟨iotaGrp.symm g, (hGH _).mpr ?_, iotaGrp.apply_symm_apply g⟩⟩
  have hA' : iota g.1 = A := (by rw [iota_symm, show iota A = g.1 from hAg] :
    iota g.1 = iota.symm (iota A)).trans (iota.symm_apply_apply A)
  rw [iotaGrp_symm, val_iotaGrp, hA']; exact hA

@[simp, grind =] theorem mem_iotaH1Grp_iff (g : Matrix.GeneralLinearGroup (Fin 4) ℂ) :
    g ∈ iotaH1Grp ↔ g.1 ∈ h1.map (iota : Matrix (Fin 4) (Fin 4) ℂ →ₗ⁅ℂ⁆ _) :=
  mem_map_iotaGrp_iff_of_sub mem_H1Grp_iff g

@[simp, grind =] theorem mem_iotaH2Grp_iff (g : Matrix.GeneralLinearGroup (Fin 4) ℂ) :
    g ∈ iotaH2Grp ↔ g.1 ∈ h2.map (iota : Matrix (Fin 4) (Fin 4) ℂ →ₗ⁅ℂ⁆ _) :=
  mem_map_iotaGrp_iff_of_sub mem_H2Grp_iff g

@[simp, grind =] theorem mem_iotaH3Grp_iff (g : Matrix.GeneralLinearGroup (Fin 4) ℂ) :
    g ∈ iotaH3Grp ↔ g.1 ∈ h3.map (iota : Matrix (Fin 4) (Fin 4) ℂ →ₗ⁅ℂ⁆ _) :=
  mem_map_iotaGrp_iff_of_sub mem_H3Grp_iff g

/-- Subgroup inclusion $\iota(H_2) \le \iota(H_1)$. -/
theorem iotaH2Grp_le_iotaH1Grp : iotaH2Grp ≤ iotaH1Grp := Subgroup.map_mono H2Grp_le_H1Grp

/-- Subgroup inclusion $\iota(H_3) \le \iota(H_2)$. -/
theorem iotaH3Grp_le_iotaH2Grp : iotaH3Grp ≤ iotaH2Grp := Subgroup.map_mono H3Grp_le_H2Grp

/-- Action of $\mathrm{GL}(4, \mathbb{C})$ on $\mathbb{C}^4$ by matrix-vector multiplication. -/
scoped instance instMulActionGL4 :
    MulAction (Matrix.GeneralLinearGroup (Fin 4) ℂ) (Fin 4 → ℂ) where
  smul g v := g.1.mulVec v
  one_smul v := Matrix.one_mulVec v
  mul_smul g₁ g₂ v := (Matrix.mulVec_mulVec v g₁.1 g₂.1).symm

/-- Scalar multiplication by $g \in \mathrm{GL}(4, \mathbb{C})$ on $\mathbb{C}^4$ is `mulVec`. -/
theorem gl4_smul_eq_mulVec (g : Matrix.GeneralLinearGroup (Fin 4) ℂ) (v : Fin 4 → ℂ) :
    g • v = g.1.mulVec v := by rfl

/-- Conjugation by `permCGL` transports `G.map iotaGrp`-orbits bijectively onto `G`-orbits. -/
theorem orbit_map_iotaGrp (G : Subgroup (Matrix.GeneralLinearGroup (Fin 4) ℂ)) (z : Fin 4 → ℂ) :
    MulAction.orbit G (permCGL • z) =
      (permCGL • ·) '' MulAction.orbit (G.map iotaGrp.toMonoidHom) z := by
  have hconj (h : Matrix.GeneralLinearGroup (Fin 4) ℂ) :
      permCGL • ((permCGL * h * permCGL) • z) = h • (permCGL • z) := by
    rw [← mul_smul, ← mul_assoc, ← mul_assoc, permCGL_mul_permCGL, one_mul, mul_smul]
  ext w; constructor
  · rintro ⟨h, rfl⟩
    exact ⟨(⟨iotaGrp h.1, h.1, h.2, rfl⟩ : G.map iotaGrp.toMonoidHom) • z, ⟨_, rfl⟩, hconj h.1⟩
  · rintro ⟨_, ⟨⟨_, h, hh, rfl⟩, rfl⟩, rfl⟩; exact ⟨⟨h, hh⟩, (hconj h).symm⟩

/-! ### Zariski Locally Closed Strata and Complex Orbit Characterizations -/

/-- The subsets $O_2, O_1, O_0 \subset \mathbb{C}^2$ in coordinates $(z_3, z_2)^T$. -/
def O : Fin 3 → Set (Fin 2 → ℂ)
  | 0 => {w | w 1 = 0 ∧ w 0 = 0} | 1 => {w | w 1 = 0 ∧ w 0 ≠ 0} | 2 => {w | w 1 ≠ 0}

@[simp, grind =] theorem mem_O_0_iff (w : Fin 2 → ℂ) : w ∈ O 0 ↔ w 1 = 0 ∧ w 0 = 0 := by rfl
@[simp, grind =] theorem mem_O_1_iff (w : Fin 2 → ℂ) : w ∈ O 1 ↔ w 1 = 0 ∧ w 0 ≠ 0 := by rfl
@[simp, grind =] theorem mem_O_2_iff (w : Fin 2 → ℂ) : w ∈ O 2 ↔ w 1 ≠ 0 := by rfl

/-- The subsets $O'_2, O'_1, O'_0 \subset \mathbb{C}^2$ in coordinates $(z_1, z_4)^T$. -/
def O' : Fin 3 → Set (Fin 2 → ℂ)
  | 0 => {w | w 1 = 0 ∧ w 0 = 0} | 1 => {w | w 1 = 0 ∧ w 0 ≠ 0} | 2 => {w | w 1 ≠ 0}

@[simp, grind =] theorem mem_O'_0_iff (w : Fin 2 → ℂ) : w ∈ O' 0 ↔ w 1 = 0 ∧ w 0 = 0 := by rfl
@[simp, grind =] theorem mem_O'_1_iff (w : Fin 2 → ℂ) : w ∈ O' 1 ↔ w 1 = 0 ∧ w 0 ≠ 0 := by rfl
@[simp, grind =] theorem mem_O'_2_iff (w : Fin 2 → ℂ) : w ∈ O' 2 ↔ w 1 ≠ 0 := by rfl

/-- The product strata $O_{ij} = O_i \times O'_j \subset \mathbb{C}^4$ in coordinates
$(z_3, z_2, z_1, z_4)^T$. -/
def Oij (i j : Fin 3) : Set (Fin 4 → ℂ) :=
  {z | (fun k : Fin 2 ↦ z (k.castAdd 2)) ∈ O i ∧ (fun k : Fin 2 ↦ z (k.natAdd 2)) ∈ O' j}

/-- Definitional expansion of `Oij i j`. -/
theorem Oij_def (i j : Fin 3) :
    Oij i j = {z | (fun k : Fin 2 ↦ z (k.castAdd 2)) ∈ O i ∧
      (fun k : Fin 2 ↦ z (k.natAdd 2)) ∈ O' j} := by rfl

@[simp, grind =] theorem mem_Oij_00_iff (z : Fin 4 → ℂ) :
    z ∈ Oij 0 0 ↔ (z 1 = 0 ∧ z 0 = 0) ∧ (z 3 = 0 ∧ z 2 = 0) := by rfl
@[simp, grind =] theorem mem_Oij_01_iff (z : Fin 4 → ℂ) :
    z ∈ Oij 0 1 ↔ (z 1 = 0 ∧ z 0 = 0) ∧ (z 3 = 0 ∧ z 2 ≠ 0) := by rfl
@[simp, grind =] theorem mem_Oij_02_iff (z : Fin 4 → ℂ) :
    z ∈ Oij 0 2 ↔ (z 1 = 0 ∧ z 0 = 0) ∧ z 3 ≠ 0 := by rfl
@[simp, grind =] theorem mem_Oij_10_iff (z : Fin 4 → ℂ) :
    z ∈ Oij 1 0 ↔ (z 1 = 0 ∧ z 0 ≠ 0) ∧ (z 3 = 0 ∧ z 2 = 0) := by rfl
@[simp, grind =] theorem mem_Oij_11_iff (z : Fin 4 → ℂ) :
    z ∈ Oij 1 1 ↔ (z 1 = 0 ∧ z 0 ≠ 0) ∧ (z 3 = 0 ∧ z 2 ≠ 0) := by rfl
@[simp, grind =] theorem mem_Oij_12_iff (z : Fin 4 → ℂ) :
    z ∈ Oij 1 2 ↔ (z 1 = 0 ∧ z 0 ≠ 0) ∧ z 3 ≠ 0 := by rfl
@[simp, grind =] theorem mem_Oij_20_iff (z : Fin 4 → ℂ) :
    z ∈ Oij 2 0 ↔ z 1 ≠ 0 ∧ (z 3 = 0 ∧ z 2 = 0) := by rfl
@[simp, grind =] theorem mem_Oij_21_iff (z : Fin 4 → ℂ) :
    z ∈ Oij 2 1 ↔ z 1 ≠ 0 ∧ (z 3 = 0 ∧ z 2 ≠ 0) := by rfl
@[simp, grind =] theorem mem_Oij_22_iff (z : Fin 4 → ℂ) :
    z ∈ Oij 2 2 ↔ z 1 ≠ 0 ∧ z 3 ≠ 0 := by rfl

/-- Disjoint-union partition $\mathbb{C}^2 = \bigsqcup_{i = 0, 1, 2} O_i$. -/
theorem iUnion_O_eq_univ : (⋃ i : Fin 3, O i) = Set.univ ∧ Pairwise (Disjoint on O) := by
  refine ⟨Set.eq_univ_iff_forall.mpr fun w ↦ Set.mem_iUnion.mpr ?_, fun i j hij ↦ ?_⟩
  · by_cases h1 : w 1 = 0
    · by_cases h0 : w 0 = 0
      · exact ⟨0, h1, h0⟩
      · exact ⟨1, h1, h0⟩
    · exact ⟨2, h1⟩
  · refine Set.disjoint_left.mpr fun w hi hj ↦ ?_
    fin_cases i <;> fin_cases j <;> simp_all [O]

/-- Disjoint-union partition $\mathbb{C}^2 = \bigsqcup_{j = 0, 1, 2} O'_j$. -/
theorem iUnion_O'_eq_univ : (⋃ j : Fin 3, O' j) = Set.univ ∧ Pairwise (Disjoint on O') :=
  iUnion_O_eq_univ

/-- Disjoint-union partition $\mathbb{C}^4 = \bigsqcup_{i, j = 0, 1, 2} O_{ij}$. -/
theorem iUnion_Oij_eq_univ : (⋃ p : Fin 3 × Fin 3, Oij p.1 p.2) = Set.univ ∧
    Pairwise (Disjoint on fun p : Fin 3 × Fin 3 ↦ Oij p.1 p.2) := by
  refine ⟨Set.eq_univ_iff_forall.mpr fun z ↦ Set.mem_iUnion.mpr ?_, fun p q hpq ↦ ?_⟩
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (iUnion_O_eq_univ.1 ▸ Set.mem_univ
      (fun k : Fin 2 ↦ z (k.castAdd 2)))
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (iUnion_O'_eq_univ.1 ▸ Set.mem_univ
      (fun k : Fin 2 ↦ z (k.natAdd 2)))
    exact ⟨(i, j), hi, hj⟩
  · refine Set.disjoint_left.mpr fun z ⟨hi₁, hj₁⟩ ⟨hi₂, hj₂⟩ ↦ ?_
    by_cases hpi : p.1 = q.1
    · exact Set.disjoint_left.mp (iUnion_O'_eq_univ.2 fun h ↦ hpq (Prod.ext hpi h)) hj₁ hj₂
    · exact Set.disjoint_left.mp (iUnion_O_eq_univ.2 hpi) hi₁ hi₂

/-- One-parameter stratum $O_{12c} = \{(z_3, z_2, z_1, z_4) \in O_{12} \mid z_3 = c z_4\}$. -/
def O12c (c : ℂˣ) : Set (Fin 4 → ℂ) := {z ∈ Oij 1 2 | z 0 = (c : ℂ) * z 3}

/-- Definitional expansion of `O12c c`. -/
theorem O12c_def (c : ℂˣ) : O12c c = {z ∈ Oij 1 2 | z 0 = (c : ℂ) * z 3} := by rfl

@[simp, grind =] theorem mem_O12c_iff (c : ℂˣ) (z : Fin 4 → ℂ) :
    z ∈ O12c c ↔ z ∈ Oij 1 2 ∧ z 0 = (c : ℂ) * z 3 := by rfl

/-- One-parameter stratum $O_{21c} = \{(z_3, z_2, z_1, z_4) \in O_{21} \mid z_1 = c z_2\}$. -/
def O21c (c : ℂˣ) : Set (Fin 4 → ℂ) := {z ∈ Oij 2 1 | z 2 = (c : ℂ) * z 1}

/-- Definitional expansion of `O21c c`. -/
theorem O21c_def (c : ℂˣ) : O21c c = {z ∈ Oij 2 1 | z 2 = (c : ℂ) * z 1} := by rfl

@[simp, grind =] theorem mem_O21c_iff (c : ℂˣ) (z : Fin 4 → ℂ) :
    z ∈ O21c c ↔ z ∈ Oij 2 1 ∧ z 2 = (c : ℂ) * z 1 := by rfl

/-- Disjoint decomposition $O_{12} = \bigsqcup_{c \in \mathbb{C}^\times} O_{12c}$. -/
theorem iUnion_O12c_eq_O12 :
    (⋃ c : ℂˣ, O12c c) = Oij 1 2 ∧ Pairwise (Disjoint on O12c) := by
  refine ⟨Set.ext fun z ↦ ⟨fun ⟨_, ⟨_, rfl⟩, hz, _⟩ ↦ hz, fun hz ↦ ?_⟩,
    fun c₁ c₂ hne ↦ Set.disjoint_left.mpr fun z ⟨hzO, h1⟩ ⟨_, h2⟩ ↦
      hne (Units.ext (mul_right_cancel₀ ((mem_Oij_12_iff z).mp hzO).2 (h1.symm.trans h2)))⟩
  rcases (mem_Oij_12_iff z).mp hz with ⟨⟨hz1, hz0⟩, hz3⟩
  exact Set.mem_iUnion.mpr ⟨Units.mk0 (z 0 / z 3) (div_ne_zero hz0 hz3),
    (mem_Oij_12_iff z).mpr ⟨⟨hz1, hz0⟩, hz3⟩, by simp [div_mul_cancel₀ _ hz3]⟩

/-- Disjoint decomposition $O_{21} = \bigsqcup_{c \in \mathbb{C}^\times} O_{21c}$. -/
theorem iUnion_O21c_eq_O21 :
    (⋃ c : ℂˣ, O21c c) = Oij 2 1 ∧ Pairwise (Disjoint on O21c) := by
  refine ⟨Set.ext fun z ↦ ⟨fun ⟨_, ⟨_, rfl⟩, hz, _⟩ ↦ hz, fun hz ↦ ?_⟩,
    fun c₁ c₂ hne ↦ Set.disjoint_left.mpr fun z ⟨hzO, h1⟩ ⟨_, h2⟩ ↦
      hne (Units.ext (mul_right_cancel₀ ((mem_Oij_21_iff z).mp hzO).1 (h1.symm.trans h2)))⟩
  rcases (mem_Oij_21_iff z).mp hz with ⟨hz1, hz3, hz2⟩
  exact Set.mem_iUnion.mpr ⟨Units.mk0 (z 2 / z 1) (div_ne_zero hz2 hz1),
    (mem_Oij_21_iff z).mpr ⟨hz1, hz3, hz2⟩, by simp [div_mul_cancel₀ _ hz1]⟩

private lemma diag_ne_zero_of_mem_iotaH1 {g : Matrix.GeneralLinearGroup (Fin 4) ℂ}
    (hg : g ∈ iotaH1Grp) :
    g.1 0 0 ≠ 0 ∧ g.1 1 1 ≠ 0 ∧ g.1 2 2 ≠ 0 ∧ g.1 3 3 ≠ 0 := by
  have hdet : g.1.det ≠ 0 := gl_det_ne_zero g
  rw [det_eq_prod_diag_of_mem_iotaH1 ((mem_iotaH1Grp_iff g).mp hg)] at hdet
  exact ⟨fun h ↦ hdet (by simp [h]), fun h ↦ hdet (by simp [h]),
    fun h ↦ hdet (by simp [h]), fun h ↦ hdet (by simp [h])⟩

private noncomputable def mkIotaH1 (a b c d e f g h k : ℂ) (ha : a ≠ 0) (he : e ≠ 0)
    (hg : g ≠ 0) (hk : k ≠ 0) : iotaH1Grp :=
  let M : Matrix (Fin 4) (Fin 4) ℂ :=
    ![![a, b, c, d], ![0, e, 0, f], ![0, 0, g, h], ![0, 0, 0, k]]
  have hM : M ∈ h1.map (iota : Matrix (Fin 4) (Fin 4) ℂ →ₗ⁅ℂ⁆ _) :=
    (mem_map_iota_h1_iff M).mpr (by simp [M])
  have hdet : M.det ≠ 0 := by
    rw [det_eq_prod_diag_of_mem_iotaH1 hM]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero ha he) hg) hk
  ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero M hdet, (mem_iotaH1Grp_iff _).mpr hM⟩

private lemma mkIotaH1_val (a b c d e f g h k : ℂ) (ha : a ≠ 0) (he : e ≠ 0)
    (hg : g ≠ 0) (hk : k ≠ 0) :
    (mkIotaH1 a b c d e f g h k ha he hg hk : Matrix.GeneralLinearGroup (Fin 4) ℂ).1 =
      ![![a, b, c, d], ![0, e, 0, f], ![0, 0, g, h], ![0, 0, 0, k]] := rfl

private lemma mkIotaH1_smul (a b c d e f g h k : ℂ) (ha : a ≠ 0) (he : e ≠ 0)
    (hg : g ≠ 0) (hk : k ≠ 0) (z : Fin 4 → ℂ) :
    mkIotaH1 a b c d e f g h k ha he hg hk • z =
      ![a * z 0 + b * z 1 + c * z 2 + d * z 3, e * z 1 + f * z 3,
        g * z 2 + h * z 3, k * z 3] := by
  change (mkIotaH1 a b c d e f g h k ha he hg hk :
    Matrix.GeneralLinearGroup (Fin 4) ℂ).1.mulVec z = _
  rw [mkIotaH1_val]; ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]

private lemma mkIotaH2_mem_orbit (a b e g h k : ℂ) (ha : a ≠ 0) (he : e ≠ 0)
    (hg : g ≠ 0) (hk : k ≠ 0) {v z : Fin 4 → ℂ}
    (hv : ![a * v 0 + b * v 1, e * v 1, g * v 2 + h * v 3, k * v 3] = z) :
    z ∈ MulAction.orbit iotaH2Grp v := by
  let U := (mkIotaH1 a b 0 0 e 0 g h k ha he hg hk).1
  have hU : U.1 = ![![a, b, 0, 0], ![0, e, 0, 0], ![0, 0, g, h], ![0, 0, 0, k]] :=
    mkIotaH1_val a b 0 0 e 0 g h k ha he hg hk
  refine MulAction.mem_orbit_iff.mpr ⟨⟨U, (mem_iotaH2Grp_iff U).mpr
    ((mem_map_iota_h2_iff U.1).mpr (by simp [hU]))⟩, ?_⟩
  change mkIotaH1 a b 0 0 e 0 g h k ha he hg hk • v = z
  rw [mkIotaH1_smul, ← hv]; simp

private lemma mkIotaH3_mem_orbit (k b a h : ℂ) (ha : a ≠ 0) (hk : k ≠ 0) {v z : Fin 4 → ℂ}
    (hv : ![k * v 0 + b * v 1, a * v 1, a * v 2 + h * v 3, k * v 3] = z) :
    z ∈ MulAction.orbit iotaH3Grp v := by
  let U := (mkIotaH1 k b 0 0 a 0 a h k hk ha ha hk).1
  have hU : U.1 = ![![k, b, 0, 0], ![0, a, 0, 0], ![0, 0, a, h], ![0, 0, 0, k]] :=
    mkIotaH1_val k b 0 0 a 0 a h k hk ha ha hk
  refine MulAction.mem_orbit_iff.mpr ⟨⟨U, (mem_iotaH3Grp_iff U).mpr
    ((mem_map_iota_h3_iff U.1).mpr ⟨(mem_map_iota_h2_iff U.1).mpr (by simp [hU]),
      by simp [hU], by simp [hU]⟩)⟩, ?_⟩
  change mkIotaH1 k b 0 0 a 0 a h k hk ha ha hk • v = z
  rw [mkIotaH1_smul, ← hv]; simp

/-- Standard representative vector for $O_i \subset \mathbb{C}^2$. -/
def repO : Fin 3 → (Fin 2 → ℂ) | 0 => ![0, 0] | 1 => ![1, 0] | 2 => ![0, 1]

/-- Standard representative vector for $O_{ij} \subset \mathbb{C}^4$. -/
def repOij (i j : Fin 3) : Fin 4 → ℂ := ![repO i 0, repO i 1, repO j 0, repO j 1]

private lemma iotaH2Grp_smul_repOij_mem (i j : Fin 3) (g : iotaH2Grp) :
    g • repOij i j ∈ Oij i j := by
  rcases (mem_map_iota_h2_iff g.1.1).mp ((mem_iotaH2Grp_iff g.1).mp g.2) with
    ⟨h02, h03, h10, h12, h13, h20, h21, h30, h31, h32⟩
  obtain ⟨ha, he, hg0, hk⟩ := diag_ne_zero_of_mem_iotaH1 (iotaH2Grp_le_iotaH1Grp g.2)
  change g.1.1.mulVec (repOij i j) ∈ Oij i j
  fin_cases i <;> fin_cases j <;>
    simp [Oij, O, O', repOij, repO, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      h02, h03, h10, h12, h13, h20, h21, h30, h31, h32, ha, he, hg0, hk]

/-- Every stratum $O_{ij}$ with $(i, j) \neq (1, 2), (2, 1)$ is a single $\iota(H_3)$-orbit. -/
theorem orbit_iotaH3Grp_eq_Oij (i j : Fin 3) (h12 : ¬ (i = 1 ∧ j = 2))
    (h21 : ¬ (i = 2 ∧ j = 1)) :
    MulAction.orbit iotaH3Grp (repOij i j) = Oij i j := by
  refine Set.Subset.antisymm (fun _ ⟨g, hg⟩ ↦ hg ▸
    iotaH2Grp_smul_repOij_mem i j ⟨g.1, iotaH3Grp_le_iotaH2Grp g.2⟩) fun z hz ↦ ?_
  fin_cases i <;> fin_cases j
  · rcases (mem_Oij_00_iff z).mp hz with ⟨⟨hz1, hz0⟩, hz3, hz2⟩
    exact mkIotaH3_mem_orbit 1 0 1 0 one_ne_zero one_ne_zero
      (by ext k; fin_cases k <;> simp [repOij, repO, hz0, hz1, hz2, hz3])
  · rcases (mem_Oij_01_iff z).mp hz with ⟨⟨hz1, hz0⟩, hz3, hz2⟩
    exact mkIotaH3_mem_orbit 1 0 (z 2) 0 hz2 one_ne_zero
      (by ext k; fin_cases k <;> simp [repOij, repO, hz0, hz1, hz3])
  · rcases (mem_Oij_02_iff z).mp hz with ⟨⟨hz1, hz0⟩, hz3⟩
    exact mkIotaH3_mem_orbit (z 3) 0 1 (z 2) one_ne_zero hz3
      (by ext k; fin_cases k <;> simp [repOij, repO, hz0, hz1])
  · rcases (mem_Oij_10_iff z).mp hz with ⟨⟨hz1, hz0⟩, hz3, hz2⟩
    exact mkIotaH3_mem_orbit (z 0) 0 1 0 one_ne_zero hz0
      (by ext k; fin_cases k <;> simp [repOij, repO, hz1, hz2, hz3])
  · rcases (mem_Oij_11_iff z).mp hz with ⟨⟨hz1, hz0⟩, hz3, hz2⟩
    exact mkIotaH3_mem_orbit (z 0) 0 (z 2) 0 hz2 hz0
      (by ext k; fin_cases k <;> simp [repOij, repO, hz1, hz3])
  · exact absurd ⟨rfl, rfl⟩ h12
  · rcases (mem_Oij_20_iff z).mp hz with ⟨hz1, hz3, hz2⟩
    exact mkIotaH3_mem_orbit 1 (z 0) (z 1) 0 hz1 one_ne_zero
      (by ext k; fin_cases k <;> simp [repOij, repO, hz2, hz3])
  · exact absurd ⟨rfl, rfl⟩ h21
  · rcases (mem_Oij_22_iff z).mp hz with ⟨hz1, hz3⟩
    exact mkIotaH3_mem_orbit (z 3) (z 0) (z 1) (z 2) hz1 hz3
      (by ext k; fin_cases k <;> simp [repOij, repO])

/-- Every stratum $O_{ij}$ ($i, j \in \{0, 1, 2\}$) is an $\iota(H_2)$-orbit in $\mathbb{C}^4$. -/
theorem orbit_iotaH2Grp_eq_Oij (i j : Fin 3) :
    MulAction.orbit iotaH2Grp (repOij i j) = Oij i j := by
  refine Set.Subset.antisymm (by rintro _ ⟨g, rfl⟩; exact iotaH2Grp_smul_repOij_mem i j g) ?_
  by_cases h12 : i = 1 ∧ j = 2
  · rcases h12 with ⟨rfl, rfl⟩; intro z hz
    rcases (mem_Oij_12_iff z).mp hz with ⟨⟨hz1, hz0⟩, hz3⟩
    exact mkIotaH2_mem_orbit (z 0) 0 1 1 (z 2) (z 3) hz0 one_ne_zero one_ne_zero hz3
      (by ext k; fin_cases k <;> simp [repOij, repO, hz1])
  · by_cases h21 : i = 2 ∧ j = 1
    · rcases h21 with ⟨rfl, rfl⟩; intro z hz
      rcases (mem_Oij_21_iff z).mp hz with ⟨hz1, hz3, hz2⟩
      exact mkIotaH2_mem_orbit 1 (z 0) (z 1) (z 2) 0 1 one_ne_zero hz1 hz2 one_ne_zero
        (by ext k; fin_cases k <;> simp [repOij, repO, hz3])
    · rw [← orbit_iotaH3Grp_eq_Oij i j h12 h21]
      rintro _ ⟨g, rfl⟩; exact ⟨⟨g.1, iotaH3Grp_le_iotaH2Grp g.2⟩, rfl⟩

private lemma mulVec_iotaH1_eq {g : Matrix.GeneralLinearGroup (Fin 4) ℂ} (hg : g ∈ iotaH1Grp)
    (v : Fin 4 → ℂ) :
    g.1.mulVec v = ![g.1 0 0 * v 0 + g.1 0 1 * v 1 + g.1 0 2 * v 2 + g.1 0 3 * v 3,
      g.1 1 1 * v 1 + g.1 1 3 * v 3, g.1 2 2 * v 2 + g.1 2 3 * v 3, g.1 3 3 * v 3] := by
  rcases (mem_map_iota_h1_iff g.1).mp ((mem_iotaH1Grp_iff g).mp hg) with
    ⟨h10, h12, h20, h21, h30, h31, h32⟩
  ext i; fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, h10, h12, h20, h21, h30, h31, h32]

/-- Each stratum $O_{12c}$ ($c \in \mathbb{C}^\times$) is an $\iota(H_3)$-orbit. -/
theorem orbit_iotaH3Grp_eq_O12c (c : ℂˣ) :
    MulAction.orbit iotaH3Grp ![(c : ℂ), 0, 0, 1] = O12c c := by
  refine Set.Subset.antisymm ?_ fun z hz ↦ ?_
  · rintro _ ⟨g, rfl⟩
    rcases (mem_map_iota_h3_iff g.1.1).mp ((mem_iotaH3Grp_iff g.1).mp g.2) with ⟨hg2, _, h00⟩
    rcases (mem_map_iota_h2_iff g.1.1).mp hg2 with ⟨_, h03, _, _, h13, _, _, _, _, _⟩
    have hg1 := iotaH2Grp_le_iotaH1Grp (iotaH3Grp_le_iotaH2Grp g.2)
    obtain ⟨_, _, _, hk⟩ := diag_ne_zero_of_mem_iotaH1 hg1
    change g.1.1.mulVec ![(c : ℂ), 0, 0, 1] ∈ O12c c
    rw [mulVec_iotaH1_eq hg1]
    exact (mem_O12c_iff c _).mpr ⟨(mem_Oij_12_iff _).mpr
      ⟨⟨by simp [h13], by simp [h03, h00, hk]⟩, by simp [hk]⟩, by simp [h03, h00, mul_comm]⟩
  · rcases (mem_O12c_iff c z).mp hz with ⟨hzO, hzc⟩
    rcases (mem_Oij_12_iff z).mp hzO with ⟨⟨hz1, _⟩, hz3⟩
    exact mkIotaH3_mem_orbit (z 3) 0 1 (z 2) one_ne_zero hz3
      (by ext k; fin_cases k <;> simp [hz1, hzc, mul_comm])

/-- Each stratum $O_{21c}$ ($c \in \mathbb{C}^\times$) is an $\iota(H_3)$-orbit. -/
theorem orbit_iotaH3Grp_eq_O21c (c : ℂˣ) :
    MulAction.orbit iotaH3Grp ![0, 1, (c : ℂ), 0] = O21c c := by
  refine Set.Subset.antisymm ?_ fun z hz ↦ ?_
  · rintro _ ⟨g, rfl⟩
    rcases (mem_map_iota_h3_iff g.1.1).mp ((mem_iotaH3Grp_iff g.1).mp g.2) with ⟨_, h11, _⟩
    have hg1 := iotaH2Grp_le_iotaH1Grp (iotaH3Grp_le_iotaH2Grp g.2)
    obtain ⟨_, ha, _, _⟩ := diag_ne_zero_of_mem_iotaH1 hg1
    change g.1.1.mulVec ![0, 1, (c : ℂ), 0] ∈ O21c c
    rw [mulVec_iotaH1_eq hg1]
    exact (mem_O21c_iff c _).mpr ⟨(mem_Oij_21_iff _).mpr
      ⟨by simp [ha], by simp, by simp [← h11, ha]⟩, by simp [h11, mul_comm]⟩
  · rcases (mem_O21c_iff c z).mp hz with ⟨hzO, hzc⟩
    rcases (mem_Oij_21_iff z).mp hzO with ⟨hz1, hz3, _⟩
    exact mkIotaH3_mem_orbit 1 (z 0) (z 1) 0 hz1 one_ne_zero
      (by ext k; fin_cases k <;> simp [hz3, hzc, mul_comm])

/-- The six $\iota(H_1)$-orbits in $\mathbb{C}^4$: $O_{22} \cup O_{12} \cup O_{02}$, $O_{21}$,
$O_{20}$, $O_{11} \cup O_{01}$, $O_{10}$, and $O_{00}$. -/
theorem orbit_iotaH1Grp_eq :
    MulAction.orbit iotaH1Grp ![0, 0, 0, 1] = Oij 2 2 ∪ Oij 1 2 ∪ Oij 0 2 ∧
    MulAction.orbit iotaH1Grp ![0, 1, 1, 0] = Oij 2 1 ∧
    MulAction.orbit iotaH1Grp ![0, 1, 0, 0] = Oij 2 0 ∧
    MulAction.orbit iotaH1Grp ![0, 0, 1, 0] = Oij 1 1 ∪ Oij 0 1 ∧
    MulAction.orbit iotaH1Grp ![1, 0, 0, 0] = Oij 1 0 ∧
    MulAction.orbit iotaH1Grp ![0, 0, 0, 0] = Oij 0 0 := by
  have sub_h2 (i j : Fin 3) : Oij i j ⊆ MulAction.orbit iotaH1Grp (repOij i j) := by
    rw [← orbit_iotaH2Grp_eq_Oij i j]
    rintro _ ⟨g, rfl⟩; exact ⟨⟨g.1, iotaH2Grp_le_iotaH1Grp g.2⟩, rfl⟩
  refine ⟨Set.Subset.antisymm ?_ ?_,
    Set.Subset.antisymm ?_ (by simpa [repOij, repO] using sub_h2 2 1),
    Set.Subset.antisymm ?_ (by simpa [repOij, repO] using sub_h2 2 0), Set.Subset.antisymm ?_ ?_,
    Set.Subset.antisymm ?_ (by simpa [repOij, repO] using sub_h2 1 0),
    Set.Subset.antisymm ?_ (by simpa [repOij, repO] using sub_h2 0 0)⟩
  · rintro _ ⟨g, rfl⟩
    obtain ⟨_, _, _, hk⟩ := diag_ne_zero_of_mem_iotaH1 g.2
    change g.1.1.mulVec ![0, 0, 0, 1] ∈ Oij 2 2 ∪ Oij 1 2 ∪ Oij 0 2
    rw [mulVec_iotaH1_eq g.2]
    by_cases h13 : g.1.1 1 3 = 0
    · by_cases h03 : g.1.1 0 3 = 0
      · exact Or.inr ((mem_Oij_02_iff _).mpr ⟨⟨by simp [h13], by simp [h03]⟩, by simp [hk]⟩)
      · exact Or.inl (Or.inr
          ((mem_Oij_12_iff _).mpr ⟨⟨by simp [h13], by simp [h03]⟩, by simp [hk]⟩))
    · exact Or.inl (Or.inl ((mem_Oij_22_iff _).mpr ⟨by simp [h13], by simp [hk]⟩))
  · intro z hz
    have hz3 : z 3 ≠ 0 := by
      rcases hz with (h | h) | h
      · exact ((mem_Oij_22_iff z).mp h).2
      · exact ((mem_Oij_12_iff z).mp h).2
      · exact ((mem_Oij_02_iff z).mp h).2
    exact MulAction.mem_orbit_iff.mpr
      ⟨mkIotaH1 1 0 0 (z 0) 1 (z 1) 1 (z 2) (z 3) one_ne_zero one_ne_zero one_ne_zero hz3, by
        rw [mkIotaH1_smul]; ext k; fin_cases k <;> simp⟩
  · rintro _ ⟨g, rfl⟩
    obtain ⟨_, he, hg0, _⟩ := diag_ne_zero_of_mem_iotaH1 g.2
    change g.1.1.mulVec ![0, 1, 1, 0] ∈ Oij 2 1; rw [mulVec_iotaH1_eq g.2]
    exact (mem_Oij_21_iff _).mpr ⟨by simp [he], by simp, by simp [hg0]⟩
  · rintro _ ⟨g, rfl⟩
    obtain ⟨_, he, _, _⟩ := diag_ne_zero_of_mem_iotaH1 g.2
    change g.1.1.mulVec ![0, 1, 0, 0] ∈ Oij 2 0; rw [mulVec_iotaH1_eq g.2]
    exact (mem_Oij_20_iff _).mpr ⟨by simp [he], by simp, by simp⟩
  · rintro _ ⟨g, rfl⟩
    obtain ⟨_, _, hg0, _⟩ := diag_ne_zero_of_mem_iotaH1 g.2
    change g.1.1.mulVec ![0, 0, 1, 0] ∈ Oij 1 1 ∪ Oij 0 1; rw [mulVec_iotaH1_eq g.2]
    by_cases h02 : g.1.1 0 2 = 0
    · exact Or.inr ((mem_Oij_01_iff _).mpr ⟨⟨by simp, by simp [h02]⟩, by simp, by simp [hg0]⟩)
    · exact Or.inl ((mem_Oij_11_iff _).mpr ⟨⟨by simp, by simp [h02]⟩, by simp, by simp [hg0]⟩)
  · rintro z (h | h)
    · rcases (mem_Oij_11_iff z).mp h with ⟨⟨hz1, _⟩, hz3, hz2⟩
      exact MulAction.mem_orbit_iff.mpr
        ⟨mkIotaH1 1 0 (z 0) 0 1 0 (z 2) 0 1 one_ne_zero one_ne_zero hz2 one_ne_zero, by
          rw [mkIotaH1_smul]; ext k; fin_cases k <;> simp [hz1, hz3]⟩
    · exact (show Oij 0 1 ⊆ _ by simpa [repOij, repO] using sub_h2 0 1) h
  · rintro _ ⟨g, rfl⟩
    obtain ⟨ha, _, _, _⟩ := diag_ne_zero_of_mem_iotaH1 g.2
    change g.1.1.mulVec ![1, 0, 0, 0] ∈ Oij 1 0; rw [mulVec_iotaH1_eq g.2]
    exact (mem_Oij_10_iff _).mpr ⟨⟨by simp, by simp [ha]⟩, by simp, by simp⟩
  · rintro _ ⟨g, rfl⟩; change g.1.1.mulVec (0 : Fin 4 → ℂ) ∈ Oij 0 0; simp [Oij, O, O']

/-! ### Infinitely Many Complex Orbits of $\iota(H_3)$ and $H_3$ -/

/-- $\iota(H_3)$ has infinitely many orbits in $\mathbb{C}^4$. -/
theorem infinite_orbits_iotaH3Grp :
    (Set.range (MulAction.orbit iotaH3Grp (α := Fin 4 → ℂ))).Infinite := by
  let u : ℕ → ℂˣ := fun n ↦ Units.mk0 ((n : ℂ) + 1) (Nat.cast_add_one_ne_zero n)
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ O12c (u n)) ?_ fun n ↦
    ⟨![(u n : ℂ), 0, 0, 1], orbit_iotaH3Grp_eq_O12c (u n)⟩
  intro m n (hmn : O12c (u m) = O12c (u n))
  have hmem : (![(u m : ℂ), 0, 0, 1] : Fin 4 → ℂ) ∈ O12c (u n) := by
    rw [← hmn, ← orbit_iotaH3Grp_eq_O12c (u m)]
    exact MulAction.mem_orbit_self _
  have heq : ((m : ℂ) + 1) = ((n : ℂ) + 1) := by simpa [u] using ((mem_O12c_iff _ _).mp hmem).2
  exact Nat.cast_injective (add_right_cancel heq)

/-- $H_3$ has infinitely many orbits in $\mathbb{C}^4$. -/
theorem infinite_orbits_H3Grp :
    (Set.range (MulAction.orbit H3Grp (α := Fin 4 → ℂ))).Infinite := by
  let u : ℕ → ℂˣ := fun n ↦ Units.mk0 ((n : ℂ) + 1) (Nat.cast_add_one_ne_zero n)
  let z : ℕ → (Fin 4 → ℂ) := fun n ↦ ![(u n : ℂ), 0, 0, 1]
  refine Set.infinite_of_injective_forall_mem
    (f := fun n : ℕ ↦ MulAction.orbit H3Grp (permCGL • z n)) ?_ fun n ↦ ⟨permCGL • z n, rfl⟩
  intro m n (hmn : MulAction.orbit H3Grp (permCGL • z m) = MulAction.orbit H3Grp (permCGL • z n))
  have hm : permCGL • z m ∈ MulAction.orbit H3Grp (permCGL • z n) := by
    rw [← hmn]; exact MulAction.mem_orbit_self _
  rw [orbit_map_iotaGrp H3Grp, ← show iotaH3Grp = H3Grp.map iotaGrp.toMonoidHom from rfl,
    orbit_iotaH3Grp_eq_O12c (u n)] at hm
  rcases hm with ⟨w, hw, hwm⟩
  have hwz : w = z m := by
    simpa [← mul_smul, permCGL_mul_permCGL] using congrArg (permCGL • ·) hwm
  rw [hwz] at hw
  have heq : ((m : ℂ) + 1) = ((n : ℂ) + 1) := by simpa [u, z] using ((mem_O12c_iff _ _).mp hw).2
  exact Nat.cast_injective (add_right_cancel heq)

end Papers.arxiv_2402_17340
