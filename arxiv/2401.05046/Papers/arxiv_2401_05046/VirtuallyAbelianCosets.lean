module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karel Dekimpe, Maarten Lathouwers, "The
   twisted conjugacy growth of virtually abelian groups", arXiv:2401.05046,
   https://arxiv.org/abs/2401.05046, DOI: https://doi.org/10.1016/j.jalgebra.2025.03.025.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_05046.FreeAbelian
public import PaperLib.GroupTheory.Subgroup.VirtuallyAbelian
public import PaperLib.Topology.MetricSpace.QuasiIsometry
public import Mathlib.GroupTheory.Torsion

import PaperLib.GroupTheory.Growth.SphericalNilpotent
import Mathlib.GroupTheory.FiniteAbelian.Basic
import TauCeti.GroupTheory.Finiteness
import TauCeti.GroupTheory.Schreier
import TauCeti.GroupTheory.FiniteAbelian.TorsionFree

/-!
# Coset Counting, Quasi-Isometries, and Twisted Conjugacy on Virtually Abelian Cosets

Formalization of the first part of Section 3 (Lemmas 3.1, 3.2, 3.5, Remarks 3.3 and 3.6,
Notation 3.4, and the commutation lemma from Theorem 3.7) of Dekimpe and Lathouwers,
*The twisted conjugacy growth of virtually abelian groups* (`arXiv:2401.05046`), in Lean with
standard axioms.

## Main declarations

- **Affine-matrix coset counting (`layerASet`, `layerACard`)**:
  `layerASet`, `layerACard`, `layerACard_bigTheta_finite`, `layerACard_bigTheta`.
- **Quasi-isometry of finite-index cosets (`rightMulMap`)**:
  `rightMulMap`, `rightMulMap_quasiIsometric_bounds`, `rightMulMap_isQuasiIsometry`,
  `rightMulMap_ball_sandwich`.
- **Fully characteristic torsion-free abelian subgroup**:
  `exists_fullyCharacteristic_finiteIndex_torsionFree_abelian`.
- **Coset twisted conjugacy structure**:
  `abelianRank`, `restrictEndo`, `twistedEndo`, `langEndRank`, `minLangEndRank`,
  `eSet`, `phiTwisted`, `isTwistedConj_rightMulMap_iff`,
  `isTwistedConj_rightMulMap_of_commLangHom`, `twistedEndo_commute_conjNormal`.

## Source correspondence

- `main.tex` (Section 3, lines 367–462 and 484–489):
  - `\label{lem:layer A}` (Lemma 3.1): `layerASet`, `layerACard`, `layerACard_bigTheta_finite`,
    `layerACard_bigTheta`.
  - `\label{lem:inclusion balls}` (Lemma 3.2): `rightMulMap`,
    `rightMulMap_quasiIsometric_bounds`, `rightMulMap_isQuasiIsometry`,
    `rightMulMap_ball_sandwich`.
  - Remark 3.3 on fully characteristic torsion-free abelian subgroups (lines 414–422):
    `exists_fullyCharacteristic_finiteIndex_torsionFree_abelian`.
  - `\label{not:set-up and definition Ea}` (Notation 3.4): `abelianRank`, `restrictEndo`,
    `twistedEndo`, `langEndRank`, `minLangEndRank`, `eSet`, `phiTwisted`,
    `phiTwisted_mem_of_mem_eSet`.
  - `\label{lem:virt ab finite union}` (Lemma 3.5): `isTwistedConj_rightMulMap_iff`.
  - `\label{rem:virt ab finite union}` (Remark 3.6): `isTwistedConj_rightMulMap_of_commLangHom`.
  - `\label{thm:twisted conjugacy growth virtually abelian}` (Theorem 3.7 commutation claim):
    `twistedEndo_commute_conjNormal`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter
open scoped Pointwise

namespace Papers.arxiv_2401_05046

/-! ### Affine-Matrix Coset Growth (Lemma 3.1) -/

section LayerACosetGrowth

/-- The set $V^S(r)$ of cosets $x + \mathrm{Im}(B)$ in $\mathbb{Z}^n / \mathrm{Im}(B)$ such that
$\bigcup_{i \in \iota} (M_i x + c_i + \mathrm{Im}(B))$ meets $B_{\mathbb{Z}^n}^S(r)$. -/
noncomputable def layerASet {n : ℕ} {ι : Type*} (B : Matrix (Fin n) (Fin n) ℤ)
    (M : ι → GL (Fin n) ℤ) (c : ι → Fin n → Multiplicative ℤ)
    (S : Finset (Fin n → Multiplicative ℤ)) (r : ℝ) :
    Set ((Fin n → Multiplicative ℤ) ⧸ (matrixMulHom B).range) :=
  {q | ∃ x : Fin n → Multiplicative ℤ, QuotientGroup.mk x = q ∧
    ∃ i : ι, ∃ y ∈ Group.symmUnit (S : Set _) ^ ⌊r⌋₊,
      QuotientGroup.mk y =
        (QuotientGroup.mk (matrixMulHom (M i : Matrix (Fin n) (Fin n) ℤ) x * c i) :
          (Fin n → Multiplicative ℤ) ⧸ (matrixMulHom B).range)}

/-- Definitional unfolding of `layerASet`. -/
theorem layerASet_def {n : ℕ} {ι : Type*} (B : Matrix (Fin n) (Fin n) ℤ)
    (M : ι → GL (Fin n) ℤ) (c : ι → Fin n → Multiplicative ℤ)
    (S : Finset (Fin n → Multiplicative ℤ)) (r : ℝ) :
    layerASet B M c S r =
      {q | ∃ x : Fin n → Multiplicative ℤ, QuotientGroup.mk x = q ∧
        ∃ i : ι, ∃ y ∈ Group.symmUnit (S : Set _) ^ ⌊r⌋₊,
          QuotientGroup.mk y =
            (QuotientGroup.mk (matrixMulHom (M i : Matrix (Fin n) (Fin n) ℤ) x * c i) :
              (Fin n → Multiplicative ℤ) ⧸ (matrixMulHom B).range)} := rfl

/-- Membership characterization for `layerASet`. -/
@[simp, grind =] theorem mem_layerASet_iff {n : ℕ} {ι : Type*} (B : Matrix (Fin n) (Fin n) ℤ)
    (M : ι → GL (Fin n) ℤ) (c : ι → Fin n → Multiplicative ℤ)
    (S : Finset (Fin n → Multiplicative ℤ)) (r : ℝ)
    (q : (Fin n → Multiplicative ℤ) ⧸ (matrixMulHom B).range) :
    q ∈ layerASet B M c S r ↔
      ∃ x : Fin n → Multiplicative ℤ, QuotientGroup.mk x = q ∧
        ∃ i : ι, ∃ y ∈ Group.symmUnit (S : Set _) ^ ⌊r⌋₊,
          QuotientGroup.mk y =
            (QuotientGroup.mk (matrixMulHom (M i : Matrix (Fin n) (Fin n) ℤ) x * c i) :
              (Fin n → Multiplicative ℤ) ⧸ (matrixMulHom B).range) := Iff.rfl

/-- Monotonicity of `layerASet` in the radius `r`. -/
theorem layerASet_mono {n : ℕ} {ι : Type*} (B : Matrix (Fin n) (Fin n) ℤ)
    (M : ι → GL (Fin n) ℤ) (c : ι → Fin n → Multiplicative ℤ)
    (S : Finset (Fin n → Multiplicative ℤ)) {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) :
    layerASet B M c S r₁ ⊆ layerASet B M c S r₂ := fun _ ⟨x, hx, i, y, hy, hyq⟩ ↦
  ⟨x, hx, i, y, Group.symmUnit_pow_mono (Nat.floor_mono h) hy, hyq⟩

/-- Real-valued cardinality $\#V^S(r)$ of `layerASet B M c S r`. -/
noncomputable def layerACard {n : ℕ} {ι : Type*} (B : Matrix (Fin n) (Fin n) ℤ)
    (M : ι → GL (Fin n) ℤ) (c : ι → Fin n → Multiplicative ℤ)
    (S : Finset (Fin n → Multiplicative ℤ)) (r : ℝ) : ℝ :=
  ((layerASet B M c S r).ncard : ℝ)

/-- Definitional unfolding of `layerACard`. -/
theorem layerACard_def {n : ℕ} {ι : Type*} (B : Matrix (Fin n) (Fin n) ℤ)
    (M : ι → GL (Fin n) ℤ) (c : ι → Fin n → Multiplicative ℤ)
    (S : Finset (Fin n → Multiplicative ℤ)) (r : ℝ) :
    layerACard B M c S r = ((layerASet B M c S r).ncard : ℝ) := rfl

/-- Nonnegativity of `layerACard`. -/
theorem layerACard_nonneg {n : ℕ} {ι : Type*} (B : Matrix (Fin n) (Fin n) ℤ)
    (M : ι → GL (Fin n) ℤ) (c : ι → Fin n → Multiplicative ℤ)
    (S : Finset (Fin n → Multiplicative ℤ)) (r : ℝ) :
    0 ≤ layerACard B M c S r :=
  Nat.cast_nonneg _

/-- `layerASet` depends only on `⌊r⌋₊`. -/
theorem layerASet_floor {n : ℕ} {ι : Type*} (B : Matrix (Fin n) (Fin n) ℤ)
    (M : ι → GL (Fin n) ℤ) (c : ι → Fin n → Multiplicative ℤ)
    (S : Finset (Fin n → Multiplicative ℤ)) (r : ℝ) :
    layerASet B M c S (⌊r⌋₊ : ℝ) = layerASet B M c S r := by
  rw [layerASet_def, layerASet_def, Nat.floor_natCast]

/-- `layerACard` depends only on `⌊r⌋₊`. -/
theorem layerACard_floor {n : ℕ} {ι : Type*} (B : Matrix (Fin n) (Fin n) ℤ)
    (M : ι → GL (Fin n) ℤ) (c : ι → Fin n → Multiplicative ℤ)
    (S : Finset (Fin n → Multiplicative ℤ)) (r : ℝ) :
    layerACard B M c S (⌊r⌋₊ : ℝ) = layerACard B M c S r := by
  rw [layerACard_def, layerACard_def, layerASet_floor]

private lemma inv_mul_comm_of_mul_comm {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
    (M : GL (Fin n) ℤ)
    (hcomm : B * (M : Matrix (Fin n) (Fin n) ℤ) = (M : Matrix (Fin n) (Fin n) ℤ) * B) :
    (↑M⁻¹ : Matrix (Fin n) (Fin n) ℤ) * B = B * (↑M⁻¹ : Matrix (Fin n) (Fin n) ℤ) := by
  calc (↑M⁻¹ : Matrix (Fin n) (Fin n) ℤ) * B
      = (↑M⁻¹ : Matrix (Fin n) (Fin n) ℤ) * (B * 1) := by rw [Matrix.mul_one]
    _ = (↑M⁻¹ : Matrix (Fin n) (Fin n) ℤ) *
          (B * ((M : Matrix (Fin n) (Fin n) ℤ) * (↑M⁻¹ : Matrix (Fin n) (Fin n) ℤ))) := by
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    _ = (↑M⁻¹ : Matrix (Fin n) (Fin n) ℤ) *
          ((B * (M : Matrix (Fin n) (Fin n) ℤ)) * (↑M⁻¹ : Matrix (Fin n) (Fin n) ℤ)) := by
        rw [Matrix.mul_assoc B]
    _ = (↑M⁻¹ : Matrix (Fin n) (Fin n) ℤ) *
          (((M : Matrix (Fin n) (Fin n) ℤ) * B) * (↑M⁻¹ : Matrix (Fin n) (Fin n) ℤ)) := by
        rw [hcomm]
    _ = ((↑M⁻¹ : Matrix (Fin n) (Fin n) ℤ) * (M : Matrix (Fin n) (Fin n) ℤ)) *
          (B * (↑M⁻¹ : Matrix (Fin n) (Fin n) ℤ)) := by
        simp only [Matrix.mul_assoc]
    _ = B * (↑M⁻¹ : Matrix (Fin n) (Fin n) ℤ) := by
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]

private lemma mk_eq_mk_of_comm {n : ℕ} {B A : Matrix (Fin n) (Fin n) ℤ}
    (hcomm : A * B = B * A) {x y : Fin n → Multiplicative ℤ}
    (hxy : (QuotientGroup.mk x : (Fin n → Multiplicative ℤ) ⧸ (matrixMulHom B).range) =
      QuotientGroup.mk y) :
    (QuotientGroup.mk (matrixMulHom A x) :
        (Fin n → Multiplicative ℤ) ⧸ (matrixMulHom B).range) =
      QuotientGroup.mk (matrixMulHom A y) := by
  rw [QuotientGroup.eq] at hxy ⊢
  obtain ⟨z, hz⟩ := hxy
  refine ⟨matrixMulHom A z, ?_⟩
  have hz' : matrixMulHom B z = x⁻¹ * y := hz
  rw [← map_inv (matrixMulHom A), ← map_mul (matrixMulHom A), ← hz']
  change ((matrixMulHom B).comp (matrixMulHom A)) z = ((matrixMulHom A).comp (matrixMulHom B)) z
  rw [← matrixMulHom_mul, ← matrixMulHom_mul, hcomm]

private lemma wordLength_matrixMulHom_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (v : Fin n → Multiplicative ℤ) :
    Group.wordLength (Group.freeAbelianStdGenFinset n) (matrixMulHom A v) ≤
      (∑ i : Fin n, ∑ j : Fin n, (A i j).natAbs) *
        Group.wordLength (Group.freeAbelianStdGenFinset n) v := by
  rw [Group.wordLength_freeAbelianStdGenFinset, Group.wordLength_freeAbelianStdGenFinset]
  have hrow : ∀ i : Fin n, ((matrixMulHom A v i).toAdd).natAbs ≤
      ∑ j : Fin n, (A i j).natAbs * (v j).toAdd.natAbs := fun i ↦ by
    rw [matrixMulHom_apply, toAdd_ofAdd, Matrix.mulVec, dotProduct]
    refine (Int.natAbs_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [Int.natAbs_mul]
  calc ∑ i : Fin n, ((matrixMulHom A v i).toAdd).natAbs
      ≤ ∑ i : Fin n, ∑ j : Fin n, (A i j).natAbs * (v j).toAdd.natAbs :=
        Finset.sum_le_sum fun i _ ↦ hrow i
    _ = ∑ j : Fin n, ∑ i : Fin n, (A i j).natAbs * (v j).toAdd.natAbs := Finset.sum_comm
    _ = ∑ j : Fin n, (∑ i : Fin n, (A i j).natAbs) * (v j).toAdd.natAbs :=
        Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ _).symm
    _ ≤ ∑ j : Fin n, (∑ i : Fin n, ∑ k : Fin n, (A i k).natAbs) * (v j).toAdd.natAbs := by
        refine Finset.sum_le_sum fun j _ ↦ Nat.mul_le_mul_right _ ?_
        exact Finset.sum_le_sum fun i _ ↦
          Finset.single_le_sum (fun (k : Fin n) _ ↦ Nat.zero_le (A i k).natAbs) (Finset.mem_univ j)
    _ = (∑ i : Fin n, ∑ k : Fin n, (A i k).natAbs) * ∑ j : Fin n, (v j).toAdd.natAbs :=
        (Finset.mul_sum _ _ _).symm

private lemma layerASet_finite_and_bounds {n : ℕ} {ι : Type*} [Finite ι] (i₀ : ι)
    (B : Matrix (Fin n) (Fin n) ℤ) (M : ι → GL (Fin n) ℤ)
    (hM₀ : M i₀ = 1)
    (hcomm : ∀ i : ι, B * (M i : Matrix (Fin n) (Fin n) ℤ) =
      (M i : Matrix (Fin n) (Fin n) ℤ) * B)
    (c : ι → Fin n → Multiplicative ℤ) (hc₀ : c i₀ = 1) :
    ∃ K : ℕ, 1 ≤ K ∧ ∃ C : ℕ, ∀ r : ℝ,
      matrixCosetSet B (Group.freeAbelianStdGenFinset n) r ⊆
        layerASet B M c (Group.freeAbelianStdGenFinset n) r ∧
      layerASet B M c (Group.freeAbelianStdGenFinset n) r ⊆
        matrixCosetSet B (Group.freeAbelianStdGenFinset n)
          ((K : ℝ) * max r 0 + ((K * C : ℕ) : ℝ)) := by
  classical
  let ε := Group.freeAbelianStdGenFinset n
  let _ : Fintype ι := Fintype.ofFinite ι
  let matNorm : ι → ℕ := fun i ↦
    ∑ p : Fin n, ∑ q : Fin n, ((↑(M i)⁻¹ : Matrix (Fin n) (Fin n) ℤ) p q).natAbs
  let vecNorm : ι → ℕ := fun i ↦ Group.wordLength ε (c i)
  let K : ℕ := max 1 (Finset.univ.sup matNorm)
  let C : ℕ := Finset.univ.sup vecNorm
  refine ⟨K, le_max_left 1 _, C, fun r ↦ ⟨?_, ?_⟩⟩
  · rintro q ⟨y, hy, rfl⟩
    refine ⟨y, rfl, i₀, y, hy, ?_⟩
    rw [hM₀, hc₀, Units.val_one, matrixMulHom_one, MonoidHom.id_apply, mul_one]
  · rintro q ⟨x, rfl, i, y, hy, hyq⟩
    have hy_len : Group.wordLength ε y ≤ ⌊max r 0⌋₊ := by
      rcases le_or_gt 0 r with hr | hr
      · rw [max_eq_left hr]; exact Group.wordLength_le_of_mem_symmUnit_pow hy
      · rw [max_eq_right hr.le, Nat.floor_zero]
        rw [Nat.floor_of_nonpos hr.le] at hy
        exact Group.wordLength_le_of_mem_symmUnit_pow hy
    have hinv_c : (matrixMulHom (M i : Matrix (Fin n) (Fin n) ℤ) x * c i) * (c i)⁻¹ =
        matrixMulHom (M i : Matrix (Fin n) (Fin n) ℤ) x := mul_inv_cancel_right _ _
    let w : Fin n → Multiplicative ℤ :=
      matrixMulHom (↑(M i)⁻¹ : Matrix (Fin n) (Fin n) ℤ) (y * (c i)⁻¹)
    have hq_w : (QuotientGroup.mk w :
        (Fin n → Multiplicative ℤ) ⧸ (matrixMulHom B).range) = QuotientGroup.mk x := by
      have hy_div : (QuotientGroup.mk (y * (c i)⁻¹) :
          (Fin n → Multiplicative ℤ) ⧸ (matrixMulHom B).range) =
          QuotientGroup.mk (matrixMulHom (M i : Matrix (Fin n) (Fin n) ℤ) x) := by
        calc (QuotientGroup.mk (y * (c i)⁻¹) :
              (Fin n → Multiplicative ℤ) ⧸ (matrixMulHom B).range)
            = QuotientGroup.mk y * QuotientGroup.mk (c i)⁻¹ := rfl
          _ = QuotientGroup.mk (matrixMulHom (M i : Matrix (Fin n) (Fin n) ℤ) x * c i) *
                QuotientGroup.mk (c i)⁻¹ := by rw [hyq]
          _ = QuotientGroup.mk ((matrixMulHom (M i : Matrix (Fin n) (Fin n) ℤ) x * c i) *
                (c i)⁻¹) := rfl
          _ = QuotientGroup.mk (matrixMulHom (M i : Matrix (Fin n) (Fin n) ℤ) x) := by
              rw [hinv_c]
      have hcomm_inv := inv_mul_comm_of_mul_comm (M i) (hcomm i)
      calc (QuotientGroup.mk w :
            (Fin n → Multiplicative ℤ) ⧸ (matrixMulHom B).range)
          = QuotientGroup.mk (matrixMulHom (↑(M i)⁻¹ : Matrix (Fin n) (Fin n) ℤ)
              (matrixMulHom (M i : Matrix (Fin n) (Fin n) ℤ) x)) :=
            mk_eq_mk_of_comm hcomm_inv hy_div
        _ = QuotientGroup.mk x := by
            congr 1
            change ((matrixMulHom (↑(M i)⁻¹ : Matrix (Fin n) (Fin n) ℤ)).comp
              (matrixMulHom (M i : Matrix (Fin n) (Fin n) ℤ))) x = x
            rw [← matrixMulHom_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
              matrixMulHom_one, MonoidHom.id_apply]
    have hw_len : Group.wordLength ε w ≤ K * (⌊max r 0⌋₊ + C) := by
      have htri : Group.wordLength ε (y * (c i)⁻¹) ≤
          Group.wordLength ε y + Group.wordLength ε (c i)⁻¹ :=
        Group.wordLength_mul_le (Group.closure_freeAbelianStdGenFinset_eq_top n) y (c i)⁻¹
      rw [Group.wordLength_inv] at htri
      have hmat : Group.wordLength ε w ≤ matNorm i * Group.wordLength ε (y * (c i)⁻¹) :=
        wordLength_matrixMulHom_le (↑(M i)⁻¹ : Matrix (Fin n) (Fin n) ℤ) (y * (c i)⁻¹)
      have hK_le : matNorm i ≤ K :=
        (Finset.le_sup (Finset.mem_univ i)).trans (le_max_right 1 _)
      have hC_le : vecNorm i ≤ C := Finset.le_sup (f := vecNorm) (Finset.mem_univ i)
      calc Group.wordLength ε w
          ≤ matNorm i * Group.wordLength ε (y * (c i)⁻¹) := hmat
        _ ≤ K * (Group.wordLength ε y + Group.wordLength ε (c i)) :=
            Nat.mul_le_mul hK_le htri
        _ ≤ K * (⌊max r 0⌋₊ + C) := Nat.mul_le_mul_left K (Nat.add_le_add hy_len hC_le)
    have hfl_le : K * (⌊max r 0⌋₊ + C) ≤ ⌊(K : ℝ) * max r 0 + ((K * C : ℕ) : ℝ)⌋₊ := by
      rw [mul_add]
      refine Nat.le_floor ?_
      have hfl : (⌊max r 0⌋₊ : ℝ) ≤ max r 0 := Nat.floor_le (le_max_right r 0)
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) K]
    refine ⟨w, Group.mem_symmUnit_pow_of_wordLength_le
      (Group.closure_freeAbelianStdGenFinset_eq_top n ▸ Subgroup.mem_top w)
      (hw_len.trans hfl_le), hq_w⟩

private noncomputable def layerACosetRep {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ)
    (q : (Fin n → Multiplicative ℤ) ⧸ (matrixMulHom B).range) :
    Fin n → Multiplicative ℤ :=
  Classical.choose (QuotientGroup.mk'_surjective (matrixMulHom B).range q)

private lemma mk_layerACosetRep {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ)
    (q : (Fin n → Multiplicative ℤ) ⧸ (matrixMulHom B).range) :
    (QuotientGroup.mk (layerACosetRep B q) :
        (Fin n → Multiplicative ℤ) ⧸ (matrixMulHom B).range) = q :=
  Classical.choose_spec (QuotientGroup.mk'_surjective (matrixMulHom B).range q)

private lemma layerACosetRep_injective {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) :
    Function.Injective (layerACosetRep B) := fun q₁ q₂ h ↦ by
  simpa only [mk_layerACosetRep] using
    congrArg (QuotientGroup.mk : (Fin n → Multiplicative ℤ) →
      (Fin n → Multiplicative ℤ) ⧸ (matrixMulHom B).range) h

private lemma vCard_layerA_eq {n : ℕ} {ι : Type*} (B : Matrix (Fin n) (Fin n) ℤ)
    (M : ι → GL (Fin n) ℤ)
    (hcomm : ∀ i : ι, B * (M i : Matrix (Fin n) (Fin n) ℤ) =
      (M i : Matrix (Fin n) (Fin n) ℤ) * B)
    (c : ι → Fin n → Multiplicative ℤ) (S : Finset (Fin n → Multiplicative ℤ)) :
    vCard S (Set.range (layerACosetRep B))
        (fun x ↦ {y : Fin n → Multiplicative ℤ |
          ∃ i : ι,
            (QuotientGroup.mk y : (Fin n → Multiplicative ℤ) ⧸ (matrixMulHom B).range) =
              QuotientGroup.mk (matrixMulHom (M i : Matrix (Fin n) (Fin n) ℤ) x * c i)}) =
      layerACard B M c S := by
  funext r
  have hvset : vSet S (Set.range (layerACosetRep B))
      (fun x ↦ {y : Fin n → Multiplicative ℤ |
        ∃ i : ι,
          (QuotientGroup.mk y : (Fin n → Multiplicative ℤ) ⧸ (matrixMulHom B).range) =
            QuotientGroup.mk (matrixMulHom (M i : Matrix (Fin n) (Fin n) ℤ) x * c i)}) r =
      layerACosetRep B '' layerASet B M c S r := by
    ext x
    simp only [mem_vSet_iff, Set.mem_range, Set.Nonempty, Set.mem_inter_iff, Set.mem_ofPred_eq,
      Set.mem_image, mem_layerASet_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨q, hq⟩, y, ⟨i, hyq⟩, hyB⟩
      refine ⟨q, ⟨layerACosetRep B q, mk_layerACosetRep B q, i, y, hyB, ?_⟩, hq⟩
      rw [hq]
      exact hyq
    · rintro ⟨q, ⟨x₀, hx₀, i, y, hyB, hyq⟩, hq⟩
      refine ⟨⟨q, hq⟩, y, ⟨i, ?_⟩, hyB⟩
      have hmk_eq : (QuotientGroup.mk x :
          (Fin n → Multiplicative ℤ) ⧸ (matrixMulHom B).range) = QuotientGroup.mk x₀ := by
        rw [← hq, mk_layerACosetRep B q, hx₀]
      have hM_eq := mk_eq_mk_of_comm (hcomm i).symm hmk_eq
      calc (QuotientGroup.mk y : (Fin n → Multiplicative ℤ) ⧸ (matrixMulHom B).range)
          = QuotientGroup.mk (matrixMulHom (M i : Matrix (Fin n) (Fin n) ℤ) x₀ * c i) := hyq
        _ = QuotientGroup.mk (matrixMulHom (M i : Matrix (Fin n) (Fin n) ℤ) x₀) *
              QuotientGroup.mk (c i) := rfl
        _ = QuotientGroup.mk (matrixMulHom (M i : Matrix (Fin n) (Fin n) ℤ) x) *
              QuotientGroup.mk (c i) := by rw [← hM_eq]
        _ = QuotientGroup.mk (matrixMulHom (M i : Matrix (Fin n) (Fin n) ℤ) x * c i) := rfl
  rw [vCard_def, layerACard_def, hvset,
    Set.ncard_image_of_injective _ (layerACosetRep_injective B)]

/-- Affine-matrix coset growth (finite index set): for any `n : ℕ`, matrix
`B : Matrix (Fin n) (Fin n) ℤ`, finite index type `ι` with distinguished element `i₀ : ι`,
matrices `M : ι → GL (Fin n) ℤ` commuting with `B` and `M i₀ = 1`, translation vectors
`c : ι → Fin n → Multiplicative ℤ` with `c i₀ = 1`, and finite generating set `S` of
`(Fin n → Multiplicative ℤ)`, `layerACard B M c S r = Θ(r ^ (n - B.rank))`. -/
theorem layerACard_bigTheta_finite {n : ℕ} {ι : Type*} [Finite ι] (i₀ : ι)
    (B : Matrix (Fin n) (Fin n) ℤ) (M : ι → GL (Fin n) ℤ)
    (hM₀ : M i₀ = 1)
    (hcomm : ∀ i : ι, B * (M i : Matrix (Fin n) (Fin n) ℤ) =
      (M i : Matrix (Fin n) (Fin n) ℤ) * B)
    (c : ι → Fin n → Multiplicative ℤ) (hc₀ : c i₀ = 1)
    {S : Finset (Fin n → Multiplicative ℤ)}
    (hS : Subgroup.closure (S : Set (Fin n → Multiplicative ℤ)) = ⊤) :
    BigTheta (layerACard B M c S) (fun r ↦ r ^ (n - B.rank)) := by
  let ε := Group.freeAbelianStdGenFinset n
  have hε : Subgroup.closure (ε : Set (Fin n → Multiplicative ℤ)) = ⊤ :=
    Group.closure_freeAbelianStdGenFinset_eq_top n
  obtain ⟨K, hK_pos, C, hbd⟩ := layerASet_finite_and_bounds i₀ B M hM₀ hcomm c hc₀
  have hθ_coset : BigTheta (matrixCosetCard B ε) (fun r ↦ r ^ (n - B.rank)) :=
    matrixCosetCard_bigTheta B hε
  obtain ⟨c₁, hc₁, c₂, hc₂, n₀, hn₀, hcoset_bd⟩ := hθ_coset
  have hK_posR : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
  have hKC_nn : (0 : ℝ) ≤ ((K * C : ℕ) : ℝ) := Nat.cast_nonneg _
  let N₀ : ℕ := max n₀ 1
  have hN₀_pos : 0 < N₀ := lt_of_lt_of_le hn₀ (le_max_left _ _)
  let d : ℕ := n - B.rank
  let c₂' : ℝ := c₂ * ((K : ℝ) + ((K * C : ℕ) : ℝ)) ^ d
  have hc₂'_pos : 0 < c₂' :=
    mul_pos hc₂ (pow_pos (add_pos_of_pos_of_nonneg hK_posR hKC_nn) d)
  have hθ_ε : BigTheta (layerACard B M c ε) (fun r ↦ r ^ (n - B.rank)) := by
    refine ⟨c₁, hc₁, c₂', hc₂'_pos, N₀, hN₀_pos, fun r hr ↦ ?_⟩
    have hr1 : 1 ≤ r :=
      le_trans (show (1 : ℝ) ≤ (N₀ : ℝ) by exact_mod_cast le_max_right n₀ 1) hr
    have hr0 : 0 ≤ r := zero_le_one.trans hr1
    have hrn₀ : (n₀ : ℝ) ≤ r :=
      le_trans (show (n₀ : ℝ) ≤ (N₀ : ℝ) by exact_mod_cast le_max_left n₀ 1) hr
    let R : ℝ := (K : ℝ) * r + ((K * C : ℕ) : ℝ)
    have hR_ge : (n₀ : ℝ) ≤ R := by
      have hKr : r ≤ (K : ℝ) * r := le_mul_of_one_le_left hr0 (by exact_mod_cast hK_pos)
      dsimp only [R]
      linarith
    have hfin_R : (matrixCosetSet B ε R).Finite := by
      rw [matrixCosetSet_def]
      exact Set.Finite.image _ (by rw [← Group.coe_wordBall]; exact Finset.finite_toSet _)
    have hsub₁ := (hbd r).1
    have hsub₂ : layerASet B M c ε r ⊆ matrixCosetSet B ε R := by
      simpa only [R, max_eq_left hr0] using (hbd r).2
    have hfin_layer : (layerASet B M c ε r).Finite := hfin_R.subset hsub₂
    have hcard_lo : matrixCosetCard B ε r ≤ layerACard B M c ε r := by
      rw [matrixCosetCard_def, layerACard_def]
      exact Nat.cast_le.mpr (Set.ncard_le_ncard hsub₁ hfin_layer)
    have hcard_hi : layerACard B M c ε r ≤ matrixCosetCard B ε R := by
      rw [matrixCosetCard_def, layerACard_def]
      exact Nat.cast_le.mpr (Set.ncard_le_ncard hsub₂ hfin_R)
    have hR_le : R ≤ ((K : ℝ) + ((K * C : ℕ) : ℝ)) * r := by
      dsimp only [R]
      have hmul : ((K * C : ℕ) : ℝ) ≤ ((K * C : ℕ) : ℝ) * r := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hr1 hKC_nn
      linarith
    have hpow_le : R ^ d ≤ (((K : ℝ) + ((K * C : ℕ) : ℝ)) * r) ^ d :=
      pow_le_pow_left₀ (by dsimp only [R]; positivity) hR_le d
    refine ⟨(hcoset_bd r hrn₀).1.trans hcard_lo, ?_⟩
    calc layerACard B M c ε r ≤ matrixCosetCard B ε R := hcard_hi
      _ ≤ c₂ * R ^ d := (hcoset_bd R hR_ge).2
      _ ≤ c₂ * (((K : ℝ) + ((K * C : ℕ) : ℝ)) * r) ^ d :=
          mul_le_mul_of_nonneg_left hpow_le hc₂.le
      _ = c₂' * r ^ d := by dsimp only [c₂']; rw [mul_pow]; ring
  rw [← vCard_layerA_eq B M hcomm c ε] at hθ_ε
  rw [← vCard_layerA_eq B M hcomm c S]
  exact vCard_bigTheta_pow_of_generating hε hS _ _ (n - B.rank) hθ_ε

/-- Affine-matrix coset growth (`Fin k`-indexed version): for `0 < k`, `n : ℕ`, matrix
`B : Matrix (Fin n) (Fin n) ℤ`, `M : Fin k → GL (Fin n) ℤ` commuting with `B` with `M 0 = 1`,
`c : Fin k → Fin n → Multiplicative ℤ` with `c 0 = 1`, and finite generating set `S` of
`(Fin n → Multiplicative ℤ)`, `layerACard B M c S r = Θ(r ^ (n - B.rank))`. -/
theorem layerACard_bigTheta {n k : ℕ} (hk : 0 < k) (B : Matrix (Fin n) (Fin n) ℤ)
    (M : Fin k → GL (Fin n) ℤ) (hM₀ : M ⟨0, hk⟩ = 1)
    (hcomm : ∀ i : Fin k, B * (M i : Matrix (Fin n) (Fin n) ℤ) =
      (M i : Matrix (Fin n) (Fin n) ℤ) * B)
    (c : Fin k → Fin n → Multiplicative ℤ) (hc₀ : c ⟨0, hk⟩ = 1)
    {S : Finset (Fin n → Multiplicative ℤ)}
    (hS : Subgroup.closure (S : Set (Fin n → Multiplicative ℤ)) = ⊤) :
    BigTheta (layerACard B M c S) (fun r ↦ r ^ (n - B.rank)) :=
  layerACard_bigTheta_finite ⟨0, hk⟩ B M hM₀ hcomm c hc₀ hS

/-- Finiteness of `layerASet B M c S r` under commuting `GL_n(ℤ)` actions. -/
theorem layerASet_finite {n : ℕ} {ι : Type*} [Finite ι] (i₀ : ι)
    (B : Matrix (Fin n) (Fin n) ℤ) (M : ι → GL (Fin n) ℤ)
    (hM₀ : M i₀ = 1)
    (hcomm : ∀ i : ι, B * (M i : Matrix (Fin n) (Fin n) ℤ) =
      (M i : Matrix (Fin n) (Fin n) ℤ) * B)
    (c : ι → Fin n → Multiplicative ℤ) (hc₀ : c i₀ = 1)
    {S : Finset (Fin n → Multiplicative ℤ)}
    (hS : Subgroup.closure (S : Set (Fin n → Multiplicative ℤ)) = ⊤) (r : ℝ) :
    (layerASet B M c S r).Finite := by
  let hθ := layerACard_bigTheta_finite i₀ B M hM₀ hcomm c hc₀ hS
  obtain ⟨c₁, hc₁, _, _, n₀, hn₀, hbd⟩ := hθ
  let m : ℕ := max ⌈r⌉₊ n₀
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hn₀ (le_max_right _ _))
  have hpos : 0 < layerACard B M c S (m : ℝ) :=
    lt_of_lt_of_le (mul_pos hc₁ (pow_pos hm_pos _))
      (hbd (m : ℝ) (Nat.cast_le.mpr (le_max_right _ _))).1
  rw [layerACard_def, Nat.cast_pos] at hpos
  have hrm : r ≤ (m : ℝ) :=
    (Nat.le_ceil r).trans (Nat.cast_le.mpr (le_max_left _ _))
  exact (Set.finite_of_ncard_pos hpos).subset (layerASet_mono B M c S hrm)

end LayerACosetGrowth

/-! ### Quasi-Isometry of Finite-Index Cosets (Lemma 3.2) -/

section CosetQuasiIsometry

/-- The right-multiplication inclusion $i^g : H \to G$, $h \mapsto h g$, of a subgroup `H`
into its right coset `H g`. -/
def rightMulMap {G : Type*} [Group G] (H : Subgroup G) (g : G) (h : H) : G := (h : G) * g

/-- Definitional unfolding of `rightMulMap`. -/
theorem rightMulMap_def {G : Type*} [Group G] (H : Subgroup G) (g : G) (h : H) :
    rightMulMap H g h = (h : G) * g := rfl

/-- Evaluation of `rightMulMap`. -/
@[simp, grind =] theorem rightMulMap_apply {G : Type*} [Group G] (H : Subgroup G) (g : G)
    (h : H) :
    rightMulMap H g h = (h : G) * g := rfl

/-- Injectivity of `rightMulMap H g`. -/
theorem rightMulMap_injective {G : Type*} [Group G] (H : Subgroup G) (g : G) :
    Function.Injective (rightMulMap H g) := fun _ _ h ↦
  Subtype.ext (mul_right_cancel h)

/-- Range characterization of `rightMulMap H g`: `y ∈ Set.range (rightMulMap H g) ↔ y * g⁻¹ ∈ H`.
-/
theorem range_rightMulMap {G : Type*} [Group G] (H : Subgroup G) (g : G) (y : G) :
    y ∈ Set.range (rightMulMap H g) ↔ y * g⁻¹ ∈ H := by
  refine ⟨?_, ?_⟩
  · rintro ⟨h, rfl⟩
    simp [rightMulMap_apply, h.2]
  · intro hy
    refine ⟨⟨y * g⁻¹, hy⟩, ?_⟩
    simp [rightMulMap_apply]

/-- Quasi-isometric embedding bounds for `rightMulMap`: for any finite-index subgroup `H ≤ G`,
finite generating sets `S` of `G` and `T` of `H`, and `g : G`, there exists `c ≥ 1` such that
for all `h₁ h₂ : H`,
`c⁻¹ * (wordDist T h₁ h₂ : ℝ) - c ≤ (wordDist S (rightMulMap H g h₁) (rightMulMap H g h₂) : ℝ)`
and `(wordDist S (rightMulMap H g h₁) (rightMulMap H g h₂) : ℝ) ≤ c * (wordDist T h₁ h₂ : ℝ) + c`,
while every `y : G` is within `wordDist S`-distance `c` of `Set.range (rightMulMap H g)`. -/
theorem rightMulMap_quasiIsometric_bounds {G : Type*} [Group G] {S : Finset G}
    (hS : Subgroup.closure (S : Set G) = ⊤) (H : Subgroup G) [H.FiniteIndex] {T : Finset H}
    (hT : Subgroup.closure (T : Set H) = ⊤) (g : G) :
    ∃ c : ℝ, 1 ≤ c ∧
      (∀ h₁ h₂ : H,
        c⁻¹ * (wordDist T h₁ h₂ : ℝ) - c ≤
          (wordDist S (rightMulMap H g h₁) (rightMulMap H g h₂) : ℝ) ∧
        (wordDist S (rightMulMap H g h₁) (rightMulMap H g h₂) : ℝ) ≤
          c * (wordDist T h₁ h₂ : ℝ) + c) ∧
      (∀ y : G, ∃ h : H, (wordDist S (rightMulMap H g h) y : ℝ) ≤ c) := by
  classical
  let L₁ : ℕ := max 1 (T.sup fun t ↦ Group.wordLength (S : Set G) (t : G))
  have hL₁_pos : 0 < L₁ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hsub_H : ∀ t ∈ Group.symmUnit (T : Set H),
      (t : G) ∈ Group.symmUnit (S : Set G) ^ L₁ := fun t ht ↦ by
    rcases Group.mem_symmUnit_iff.mp ht with htT | htinv | rfl
    · have hlen : Group.wordLength (S : Set G) (t : G) ≤ L₁ :=
        (Finset.le_sup (f := fun x : H ↦ Group.wordLength (S : Set G) (x : G)) htT).trans
          (le_max_right _ _)
      exact Group.mem_symmUnit_pow_of_wordLength_le (hS ▸ Subgroup.mem_top _) hlen
    · have hlen : Group.wordLength (S : Set G) ((t⁻¹ : H) : G) ≤ L₁ :=
        (Finset.le_sup (f := fun x : H ↦ Group.wordLength (S : Set G) (x : G)) htinv).trans
          (le_max_right _ _)
      rw [Subgroup.coe_inv, Group.wordLength_inv] at hlen
      exact Group.mem_symmUnit_pow_of_wordLength_le (hS ▸ Subgroup.mem_top _) hlen
    · exact Group.symmUnit_pow_mono (Nat.zero_le L₁) (by simp)
  have h_upper_H : ∀ h : H, Group.wordLength (S : Set G) (h : G) ≤
      L₁ * Group.wordLength (T : Set H) h := fun h ↦ by
    have hmem : h ∈ Group.symmUnit (T : Set H) ^ Group.wordLength (T : Set H) h :=
      Group.mem_symmUnit_pow_of_wordLength_le (hT ▸ Subgroup.mem_top h) le_rfl
    have hmemG : ∀ m : ℕ, ∀ x : H, x ∈ Group.symmUnit (T : Set H) ^ m →
        (x : G) ∈ Group.symmUnit (S : Set G) ^ (L₁ * m) := fun m ↦ by
      induction m with
      | zero =>
        intro x hx
        rw [pow_zero, Set.mem_one] at hx
        subst hx
        simp
      | succ m ih =>
        intro x hx
        rw [pow_succ] at hx
        obtain ⟨a, ha, b, hb, rfl⟩ := hx
        rw [mul_add, Nat.mul_one, pow_add]
        exact Set.mul_mem_mul (ih a ha) (hsub_H b hb)
    exact Group.wordLength_le_of_mem_symmUnit_pow (hmemG _ h hmem)
  obtain ⟨R, hR⟩ := H.exists_finset_isPredecessorTransversal hS
  let qRep : G → G := fun x ↦ (hR.isComplement.toRightFun x : G)
  have hqRep_mem : ∀ x : G, qRep x ∈ R := fun x ↦
    Finset.mem_coe.mp (hR.isComplement.toRightFun x).2
  have hqRep_H : ∀ x : G, x * (qRep x)⁻¹ ∈ H := fun x ↦
    hR.isComplement.mul_inv_toRightFun_mem x
  have hqRep_one : qRep 1 = 1 :=
    hR.isComplement.coe_toRightFun_of_mem hR.one_mem
  have hqRep_eq_of_mul_inv : ∀ x y : G, x * y⁻¹ ∈ H → qRep x = qRep y := fun x y hxy ↦ by
    dsimp only [qRep]
    apply congrArg Subtype.val
    let r₂ := hR.isComplement.toRightFun y
    have huniq := (Subgroup.isComplement_iff_existsUnique_mul_inv_mem.mp hR.isComplement x)
    have h1 : x * (r₂ : G)⁻¹ ∈ H := by
      have h2 := hR.isComplement.mul_inv_toRightFun_mem y
      have h3 : x * (r₂ : G)⁻¹ = (x * y⁻¹) * (y * (r₂ : G)⁻¹) := by group
      rw [h3]
      exact H.mul_mem hxy h2
    exact huniq.unique (hR.isComplement.mul_inv_toRightFun_mem x) h1
  let qH : G → H := fun x ↦ ⟨x * (qRep x)⁻¹, hqRep_H x⟩
  let U : Set G := Group.symmUnit (S : Set G)
  let genFin : Finset H :=
    (R.product (S ∪ S.image (·⁻¹) ∪ {1})).image fun p ↦ qH (p.1 * p.2)
  have h_genFin_sub : ∀ r ∈ R, ∀ u ∈ U, qH (r * u) ∈ genFin := fun r hr u hu ↦ by
    refine Finset.mem_image.mpr ⟨(r, u), Finset.mem_product.mpr ⟨hr, ?_⟩, rfl⟩
    rw [Group.mem_symmUnit_iff] at hu
    rcases hu with hu | hu | rfl
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hu)
    · exact Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u⁻¹, hu, inv_inv u⟩))
    · exact Finset.mem_union_right _ (Finset.mem_singleton_self 1)
  let L₂ : ℕ := max 1 (genFin.sup (Group.wordLength (T : Set H)))
  have hL₂_pos : 0 < L₂ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have h_word_H : ∀ m : ℕ, ∀ x : G, x ∈ U ^ m →
      ∃ t : H, Group.wordLength (T : Set H) t ≤ L₂ * m ∧
        (t : G) * qRep x = x := fun m ↦ by
    induction m with
    | zero =>
      intro x hx
      rw [pow_zero, Set.mem_one] at hx
      subst hx
      refine ⟨1, ?_, by simp [hqRep_one]⟩
      rw [Group.wordLength_one]
      exact Nat.zero_le _
    | succ m ih =>
      intro x hx
      rw [pow_succ] at hx
      obtain ⟨y, hy, u, hu, rfl⟩ := hx
      obtain ⟨t₁, ht₁_len, ht₁_eq⟩ := ih y hy
      let r : G := qRep y
      have hrR : r ∈ R := hqRep_mem y
      let t₂ : H := qH (r * u)
      have ht₂_gen : t₂ ∈ genFin := h_genFin_sub r hrR u hu
      have ht₂_len : Group.wordLength (T : Set H) t₂ ≤ L₂ :=
        (Finset.le_sup ht₂_gen).trans (le_max_right _ _)
      refine ⟨t₁ * t₂, ?_, ?_⟩
      · calc Group.wordLength (T : Set H) (t₁ * t₂)
            ≤ Group.wordLength (T : Set H) t₁ + Group.wordLength (T : Set H) t₂ :=
              Group.wordLength_mul_le hT t₁ t₂
          _ ≤ L₂ * m + L₂ := Nat.add_le_add ht₁_len ht₂_len
          _ = L₂ * (m + 1) := by ring
      · have h_step : (t₂ : G) * qRep (r * u) = r * u := by
          dsimp only [t₂, qH]
          exact inv_mul_cancel_right (r * u) (qRep (r * u))
        have h_qRep_eq : qRep (y * u) = qRep (r * u) := by
          refine hqRep_eq_of_mul_inv (y * u) (r * u) ?_
          have h1 : (y * u) * (r * u)⁻¹ = (t₁ : G) := by
            rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel_right, ← ht₁_eq]
            dsimp only [r]
            exact mul_inv_cancel_right (t₁ : G) (qRep y)
          rw [h1]
          exact t₁.2
        calc ((t₁ * t₂ : H) : G) * qRep (y * u)
            = (t₁ : G) * ((t₂ : G) * qRep (r * u)) := by rw [Subgroup.coe_mul, mul_assoc, h_qRep_eq]
          _ = (t₁ : G) * (r * u) := by rw [h_step]
          _ = ((t₁ : G) * qRep y) * u := by dsimp only [r]; rw [mul_assoc]
          _ = y * u := by rw [ht₁_eq]
  let D : ℕ := R.sup fun r ↦ Group.wordLength (S : Set G) r
  let C_g : ℕ := Group.wordLength (S : Set G) g
  have h_lower_H : ∀ h : H,
      Group.wordLength (T : Set H) h ≤ L₂ * Group.wordLength (S : Set G) (h : G) := by
    intro h
    let m := Group.wordLength (S : Set G) (h : G)
    have hmem : (h : G) ∈ U ^ m :=
      Group.mem_symmUnit_pow_of_wordLength_le (hS ▸ Subgroup.mem_top _) le_rfl
    obtain ⟨t, ht_len, ht_eq⟩ := h_word_H m (h : G) hmem
    have hq_one : qRep (h : G) = 1 := by
      rw [hqRep_eq_of_mul_inv (h : G) 1 (by simp [h.2]), hqRep_one]
    rw [hq_one, mul_one] at ht_eq
    have ht_eq_h : t = h := Subtype.ext ht_eq
    subst ht_eq_h
    exact ht_len
  let L : ℕ := max L₁ L₂
  have hL_pos : 0 < L := lt_of_lt_of_le hL₁_pos (le_max_left _ _)
  let c : ℝ := max (L : ℝ) ((D : ℝ) + 2 * (C_g : ℝ))
  have hc_ge1 : 1 ≤ c :=
    le_trans (by exact_mod_cast hL_pos) (le_max_left (L : ℝ) _)
  have hL_le_c : (L : ℝ) ≤ c := le_max_left (L : ℝ) _
  have hL₁_le_c : (L₁ : ℝ) ≤ c :=
    le_trans (Nat.cast_le.mpr (le_max_left _ _)) hL_le_c
  have hL₂_le_c : (L₂ : ℝ) ≤ c :=
    le_trans (Nat.cast_le.mpr (le_max_right _ _)) hL_le_c
  have hD2Cg_le_c : (D : ℝ) + 2 * (C_g : ℝ) ≤ c := le_max_right (L : ℝ) _
  have h2Cg_le_c : 2 * (C_g : ℝ) ≤ c :=
    le_trans (le_add_of_nonneg_left (Nat.cast_nonneg D)) hD2Cg_le_c
  refine ⟨c, hc_ge1, ?_, ?_⟩
  · intro h₁ h₂
    have h_dist_S : wordDist S (rightMulMap H g h₁) (rightMulMap H g h₂) =
        Group.wordLength (S : Set G) (g⁻¹ * ((h₁⁻¹ * h₂ : H) : G) * g) := by
      rw [wordDist_def, rightMulMap_apply, rightMulMap_apply, mul_inv_rev, Subgroup.coe_mul,
        Subgroup.coe_inv]
      group
    have h_dist_T : wordDist T h₁ h₂ = Group.wordLength (T : Set H) (h₁⁻¹ * h₂) := by
      rw [wordDist_def]
    have h_up : Group.wordLength (S : Set G) (g⁻¹ * ((h₁⁻¹ * h₂ : H) : G) * g) ≤
        L₁ * Group.wordLength (T : Set H) (h₁⁻¹ * h₂) + 2 * C_g := by
      have h1 := Group.wordLength_mul_le hS (g⁻¹ * ((h₁⁻¹ * h₂ : H) : G)) g
      have h2 := Group.wordLength_mul_le hS g⁻¹ ((h₁⁻¹ * h₂ : H) : G)
      have hinv : Group.wordLength (S : Set G) g⁻¹ = C_g := Group.wordLength_inv (S : Set G) g
      have hmid := h_upper_H (h₁⁻¹ * h₂)
      omega
    have h_lo_nat : Group.wordLength (T : Set H) (h₁⁻¹ * h₂) ≤
        L₂ * (Group.wordLength (S : Set G) (g⁻¹ * ((h₁⁻¹ * h₂ : H) : G) * g) + 2 * C_g) := by
      have h_inner : Group.wordLength (S : Set G) ((h₁⁻¹ * h₂ : H) : G) ≤
          Group.wordLength (S : Set G) (g⁻¹ * ((h₁⁻¹ * h₂ : H) : G) * g) + 2 * C_g := by
        have h1 := Group.wordLength_mul_le hS (g * (g⁻¹ * ((h₁⁻¹ * h₂ : H) : G) * g)) g⁻¹
        have h2 := Group.wordLength_mul_le hS g (g⁻¹ * ((h₁⁻¹ * h₂ : H) : G) * g)
        have hinv : Group.wordLength (S : Set G) g⁻¹ = C_g := Group.wordLength_inv (S : Set G) g
        have hrew : g * (g⁻¹ * ((h₁⁻¹ * h₂ : H) : G) * g) * g⁻¹ =
            ((h₁⁻¹ * h₂ : H) : G) := by group
        rw [hrew] at h1
        omega
      calc Group.wordLength (T : Set H) (h₁⁻¹ * h₂)
          ≤ L₂ * Group.wordLength (S : Set G) ((h₁⁻¹ * h₂ : H) : G) := h_lower_H _
        _ ≤ L₂ * (Group.wordLength (S : Set G) (g⁻¹ * ((h₁⁻¹ * h₂ : H) : G) * g) + 2 * C_g) :=
            Nat.mul_le_mul_left L₂ h_inner
    rw [h_dist_S, h_dist_T]
    refine ⟨?_, ?_⟩
    · have hloR : (Group.wordLength (T : Set H) (h₁⁻¹ * h₂) : ℝ) ≤
          (L₂ : ℝ) * ((Group.wordLength (S : Set G) (g⁻¹ * ((h₁⁻¹ * h₂ : H) : G) * g) : ℝ) +
            2 * (C_g : ℝ)) := by
        exact_mod_cast h_lo_nat
      have hdivL₂ : (L₂ : ℝ)⁻¹ * (Group.wordLength (T : Set H) (h₁⁻¹ * h₂) : ℝ) ≤
          (Group.wordLength (S : Set G) (g⁻¹ * ((h₁⁻¹ * h₂ : H) : G) * g) : ℝ) +
            2 * (C_g : ℝ) := by
        have hL₂_posR : (0 : ℝ) < (L₂ : ℝ) := Nat.cast_pos.mpr hL₂_pos
        rw [inv_mul_le_iff₀ hL₂_posR]
        exact hloR
      have hcinv : c⁻¹ ≤ (L₂ : ℝ)⁻¹ := inv_anti₀ (Nat.cast_pos.mpr hL₂_pos) hL₂_le_c
      have hmul_inv : c⁻¹ * (Group.wordLength (T : Set H) (h₁⁻¹ * h₂) : ℝ) ≤
          (L₂ : ℝ)⁻¹ * (Group.wordLength (T : Set H) (h₁⁻¹ * h₂) : ℝ) :=
        mul_le_mul_of_nonneg_right hcinv (Nat.cast_nonneg _)
      linarith
    · have hupR : (Group.wordLength (S : Set G) (g⁻¹ * ((h₁⁻¹ * h₂ : H) : G) * g) : ℝ) ≤
          (L₁ : ℝ) * (Group.wordLength (T : Set H) (h₁⁻¹ * h₂) : ℝ) + 2 * (C_g : ℝ) := by
        exact_mod_cast h_up
      have hmul_L₁ : (L₁ : ℝ) * (Group.wordLength (T : Set H) (h₁⁻¹ * h₂) : ℝ) ≤
          c * (Group.wordLength (T : Set H) (h₁⁻¹ * h₂) : ℝ) :=
        mul_le_mul_of_nonneg_right hL₁_le_c (Nat.cast_nonneg _)
      linarith
  · intro y
    let x : G := y * g⁻¹
    let h : H := qH x
    refine ⟨h, ?_⟩
    have hdiff : (rightMulMap H g h)⁻¹ * y = g⁻¹ * qRep x * g := by
      rw [rightMulMap_apply]
      dsimp only [h, qH, x]
      group
    rw [wordDist_def, hdiff]
    have h1 := Group.wordLength_mul_le hS (g⁻¹ * qRep x) g
    have h2 := Group.wordLength_mul_le hS g⁻¹ (qRep x)
    have hinv : Group.wordLength (S : Set G) g⁻¹ = C_g := Group.wordLength_inv (S : Set G) g
    have hq_le : Group.wordLength (S : Set G) (qRep x) ≤ D :=
      Finset.le_sup (f := fun r ↦ Group.wordLength (S : Set G) r) (hqRep_mem x)
    have hlen_le : Group.wordLength (S : Set G) (g⁻¹ * qRep x * g) ≤ D + 2 * C_g := by
      omega
    have hlenR : (Group.wordLength (S : Set G) (g⁻¹ * qRep x * g) : ℝ) ≤
        (D : ℝ) + 2 * (C_g : ℝ) := by
      exact_mod_cast hlen_le
    exact hlenR.trans hD2Cg_le_c

/-- Quasi-isometry wrapper for `rightMulMap`: under the `Group.WithWordDist` metric space
instances `(H, d_T)` and `(G, d_S)`, `rightMulMap H g` is a `Metric.IsQuasiIsometry`. -/
theorem rightMulMap_isQuasiIsometry {G : Type*} [Group G] {S : Finset G}
    (hS : Subgroup.closure (S : Set G) = ⊤) (H : Subgroup G) [H.FiniteIndex] {T : Finset H}
    (hT : Subgroup.closure (T : Set H) = ⊤) (g : G) :
    ∃ c : ℝ,
      @Metric.IsQuasiIsometry (Group.WithWordDist (T : Set H)) (Group.WithWordDist (S : Set G))
        (@Group.metricSpaceWithWordDist H _ (T : Set H) hT).toPseudoMetricSpace
        (@Group.metricSpaceWithWordDist G _ (S : Set G) hS).toPseudoMetricSpace
        c c (fun x ↦ Group.WithWordDist.ofGroup (rightMulMap H g x.toGroup)) := by
  obtain ⟨c, hc1, hbd, hcov⟩ := rightMulMap_quasiIsometric_bounds hS H hT g
  let mH := @Group.metricSpaceWithWordDist H _ (T : Set H) hT
  let mG := @Group.metricSpaceWithWordDist G _ (S : Set G) hS
  refine ⟨c, ⟨hc1, zero_le_one.trans hc1, ?_⟩, ?_⟩
  · intro h₁ h₂
    have hdH : @dist (Group.WithWordDist (T : Set H)) mH.toDist h₁ h₂ =
        (wordDist T h₁.toGroup h₂.toGroup : ℝ) := by
      rw [wordDist_def]
      exact @Group.dist_withWordDist H _ (T : Set H) (Fact.mk hT) h₁ h₂
    have hdG : @dist (Group.WithWordDist (S : Set G)) mG.toDist
          (Group.WithWordDist.ofGroup (rightMulMap H g h₁.toGroup))
          (Group.WithWordDist.ofGroup (rightMulMap H g h₂.toGroup)) =
        (wordDist S (rightMulMap H g h₁.toGroup) (rightMulMap H g h₂.toGroup) : ℝ) := by
      rw [wordDist_def]
      exact @Group.dist_withWordDist G _ (S : Set G) (Fact.mk hS)
        (Group.WithWordDist.ofGroup (rightMulMap H g h₁.toGroup))
        (Group.WithWordDist.ofGroup (rightMulMap H g h₂.toGroup))
    rw [hdH, hdG]
    exact hbd h₁.toGroup h₂.toGroup
  · intro y
    obtain ⟨h, hh⟩ := hcov y.toGroup
    refine ⟨Group.WithWordDist.ofGroup h, ?_⟩
    have hdG : @dist (Group.WithWordDist (S : Set G)) mG.toDist
          (Group.WithWordDist.ofGroup (rightMulMap H g h)) y =
        (wordDist S (rightMulMap H g h) y.toGroup : ℝ) := by
      rw [wordDist_def]
      exact @Group.dist_withWordDist G _ (S : Set G) (Fact.mk hS)
        (Group.WithWordDist.ofGroup (rightMulMap H g h)) y
    rw [hdG]
    exact hh

/-- Ball-sandwich lemma for finite-index cosets: for any finite-index subgroup `H ≤ G`, finite
generating sets `S` of `G` and `T` of `H`, and `g : G`, there exist `r₀ ≥ 0` and `c₁, c₂ > 0`
such that for all `r ≥ r₀`,
`i^g(B_H^T(c₁ r)) ⊆ B_G^S(r) ∩ i^g(H) ⊆ i^g(B_H^T(c₂ r))`. -/
theorem rightMulMap_ball_sandwich {G : Type*} [Group G] [DecidableEq G] {S : Finset G}
    (hS : Subgroup.closure (S : Set G) = ⊤) {H : Subgroup G} [H.FiniteIndex] [DecidableEq H]
    {T : Finset H} (hT : Subgroup.closure (T : Set H) = ⊤) (g : G) :
    ∃ r₀ ≥ 0, ∃ c₁ > 0, ∃ c₂ > 0, ∀ r ≥ r₀,
      rightMulMap H g '' (closedBall T (c₁ * r) : Set H) ⊆
        (closedBall S r : Set G) ∩ Set.range (rightMulMap H g) ∧
      (closedBall S r : Set G) ∩ Set.range (rightMulMap H g) ⊆
        rightMulMap H g '' (closedBall T (c₂ * r) : Set H) := by
  obtain ⟨c, hc1, hbd, _⟩ := rightMulMap_quasiIsometric_bounds hS H hT g
  have hc_pos : 0 < c := zero_lt_one.trans_le hc1
  let ng : ℝ := (wordDist S g 1 : ℝ)
  have hng_nn : 0 ≤ ng := Nat.cast_nonneg _
  let c₁ : ℝ := 1 / (2 * c)
  let c₂ : ℝ := c + 1
  have hc₁_pos : 0 < c₁ := by dsimp only [c₁]; positivity
  have hc₂_pos : 0 < c₂ := by dsimp only [c₂]; positivity
  let r₀ : ℝ := max (2 * (c + ng)) (c * (c + ng))
  have hr₀_nn : 0 ≤ r₀ := le_trans (by positivity) (le_max_left _ _)
  refine ⟨r₀, hr₀_nn, c₁, hc₁_pos, c₂, hc₂_pos, fun r hr ↦ ⟨?_, ?_⟩⟩
  · rintro _ ⟨h, hh, rfl⟩
    refine ⟨?_, ⟨h, rfl⟩⟩
    have hh_len : (wordDist T h 1 : ℝ) ≤ c₁ * r := by
      have h_mem : h ∈ closedBall T (c₁ * r) := Finset.mem_coe.mp hh
      rw [mem_closedBall_iff_of_nonneg hT (mul_nonneg hc₁_pos.le (hr₀_nn.trans hr)),
        wordLen_eq_wordDist] at h_mem
      exact h_mem
    have hr_ge1 : 2 * (c + ng) ≤ r := (le_max_left _ _).trans hr
    have htri : wordDist S (rightMulMap H g h) 1 ≤
        wordDist S (rightMulMap H g h) (rightMulMap H g 1) +
          wordDist S (rightMulMap H g 1) 1 :=
      wordDist_triangle hS _ _ _
    have hg1 : rightMulMap H g 1 = g := by simp [rightMulMap_apply]
    have htriR : (wordDist S (rightMulMap H g h) 1 : ℝ) ≤
        (wordDist S (rightMulMap H g h) (rightMulMap H g 1) : ℝ) + ng := by
      have hnat : wordDist S (rightMulMap H g h) 1 ≤
          wordDist S (rightMulMap H g h) (rightMulMap H g 1) + wordDist S g 1 := by
        simpa only [hg1] using htri
      have hcast : ((wordDist S (rightMulMap H g h) 1 : ℕ) : ℝ) ≤
          ((wordDist S (rightMulMap H g h) (rightMulMap H g 1) + wordDist S g 1 : ℕ) : ℝ) :=
        Nat.cast_le.mpr hnat
      simpa only [Nat.cast_add] using hcast
    have hlen_le : (wordLen S (rightMulMap H g h) : ℝ) ≤ r := by
      rw [wordLen_eq_wordDist]
      calc (wordDist S (rightMulMap H g h) 1 : ℝ)
          ≤ (wordDist S (rightMulMap H g h) (rightMulMap H g 1) : ℝ) + ng := htriR
        _ ≤ (c * (wordDist T h 1 : ℝ) + c) + ng := add_le_add_left (hbd h 1).2 ng
        _ ≤ c * (c₁ * r) + (c + ng) := by
            have := mul_le_mul_of_nonneg_left hh_len hc_pos.le
            linarith
        _ = r / 2 + (c + ng) := by dsimp only [c₁]; field_simp [hc_pos.ne']
        _ ≤ r / 2 + r / 2 := by linarith
        _ = r := by ring
    exact Finset.mem_coe.mpr
      ((mem_closedBall_iff_of_nonneg hS (hr₀_nn.trans hr)).mpr hlen_le)
  · rintro _ ⟨hyB, h, rfl⟩
    have hy_len : (wordDist S (rightMulMap H g h) 1 : ℝ) ≤ r := by
      have h_mem : rightMulMap H g h ∈ closedBall S r := Finset.mem_coe.mp hyB
      rw [mem_closedBall_iff_of_nonneg hS (hr₀_nn.trans hr), wordLen_eq_wordDist] at h_mem
      exact h_mem
    have hr_ge2 : c * (c + ng) ≤ r := (le_max_right _ _).trans hr
    have htri : wordDist S (rightMulMap H g h) (rightMulMap H g 1) ≤
        wordDist S (rightMulMap H g h) 1 + wordDist S 1 (rightMulMap H g 1) :=
      wordDist_triangle hS _ _ _
    have hg1_sym : wordDist S 1 (rightMulMap H g 1) = wordDist S g 1 := by
      rw [wordDist_comm, rightMulMap_apply, Subgroup.coe_one, one_mul]
    have htriR : (wordDist S (rightMulMap H g h) (rightMulMap H g 1) : ℝ) ≤
        (wordDist S (rightMulMap H g h) 1 : ℝ) + ng := by
      have hnat : wordDist S (rightMulMap H g h) (rightMulMap H g 1) ≤
          wordDist S (rightMulMap H g h) 1 + wordDist S g 1 := by
        simpa only [hg1_sym] using htri
      have hcast : ((wordDist S (rightMulMap H g h) (rightMulMap H g 1) : ℕ) : ℝ) ≤
          ((wordDist S (rightMulMap H g h) 1 + wordDist S g 1 : ℕ) : ℝ) :=
        Nat.cast_le.mpr hnat
      simpa only [Nat.cast_add] using hcast
    have h_lo_inv : c⁻¹ * (wordDist T h 1 : ℝ) - c ≤
        (wordDist S (rightMulMap H g h) (rightMulMap H g 1) : ℝ) := (hbd h 1).1
    have h_mul_c : (wordDist T h 1 : ℝ) ≤
        c * (wordDist S (rightMulMap H g h) (rightMulMap H g 1) : ℝ) + c ^ 2 := by
      have h1 : c⁻¹ * (wordDist T h 1 : ℝ) ≤
          (wordDist S (rightMulMap H g h) (rightMulMap H g 1) : ℝ) + c := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 hc_pos.le
      rw [← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul] at h2
      linarith [sq c]
    have hh_len : (wordLen T h : ℝ) ≤ c₂ * r := by
      rw [wordLen_eq_wordDist]
      calc (wordDist T h 1 : ℝ)
          ≤ c * (wordDist S (rightMulMap H g h) (rightMulMap H g 1) : ℝ) + c ^ 2 := h_mul_c
        _ ≤ c * (r + ng) + c ^ 2 := by
            have hle := htriR.trans (add_le_add_left hy_len ng)
            have := mul_le_mul_of_nonneg_left hle hc_pos.le
            linarith
        _ = c * r + c * (c + ng) := by ring
        _ ≤ c * r + r := by linarith
        _ = c₂ * r := by dsimp only [c₂]; ring
    refine ⟨h, Finset.mem_coe.mpr
      ((mem_closedBall_iff_of_nonneg hT
        (mul_nonneg hc₂_pos.le (hr₀_nn.trans hr))).mpr hh_len), rfl⟩

end CosetQuasiIsometry

/-! ### Fully Characteristic Torsion-Free Abelian Subgroup (Remark 3.3) -/

section FullyCharacteristicSubgroup

/-- Every finitely generated virtually abelian group `G` contains a fully characteristic (i.e.,
invariant under all endomorphisms `φ : G →* G`), finite-index, torsion-free abelian normal
subgroup `N`. -/
theorem exists_fullyCharacteristic_finiteIndex_torsionFree_abelian (G : Type*) [Group G]
    [Group.FG G] (hva : Group.IsVirtuallyAbelian G) :
    ∃ N : Subgroup G, N.Normal ∧ N.FiniteIndex ∧ IsMulCommutative N ∧ IsMulTorsionFree N ∧
      ∀ φ : G →* G, N.map φ ≤ N := by
  obtain ⟨N₁, _, hN₁_fi, hN₁_comm⟩ :=
    hva.exists_normal_finiteIndex_isMulCommutative
  have hN₁_fg : Group.FG N₁ := (Group.fg_iff_fg_of_finiteIndex N₁).mp inferInstance
  let instCommN₁ : CommGroup N₁ := { (inferInstance : Group N₁) with mul_comm := mul_comm' }
  obtain ⟨K, hK_fi, hK_tf⟩ :=
    @TauCeti.CommGroup.exists_finiteIndex_isMulTorsionFree N₁ instCommN₁ hN₁_fg
  let N₂ : Subgroup G := K.map N₁.subtype
  have hN₂_fi : N₂.FiniteIndex := ⟨by
    rw [Subgroup.index_map_subtype]
    exact mul_ne_zero hK_fi.index_ne_zero hN₁_fi.index_ne_zero⟩
  have hN₂_tf : IsMulTorsionFree N₂ := by
    let e : K ≃* N₂ := Subgroup.equivMapOfInjective K N₁.subtype N₁.subtype_injective
    have : IsMulTorsionFree K := hK_tf
    exact e.symm.injective.isMulTorsionFree e.symm.toMonoidHom
  have hN₂_comm : IsMulCommutative N₂ := by
    refine ⟨⟨fun a b ↦ Subtype.ext ?_⟩⟩
    obtain ⟨x, _, hx_eq⟩ := a.2
    obtain ⟨y, _, hy_eq⟩ := b.2
    have hxy := congrArg (fun z : N₁ ↦ (z : G)) (mul_comm' x y)
    simpa only [Subgroup.coe_mul, Subgroup.coe_subtype, ← hx_eq, ← hy_eq] using hxy
  let N₃ : Subgroup G := N₂.normalCore
  have hN₃_fi : N₃.FiniteIndex := inferInstance
  have hN₃_le : N₃ ≤ N₂ := N₂.normalCore_le
  have hN₃_norm : N₃.Normal := N₂.normalCore_normal
  have hN₃_comm : IsMulCommutative N₃ := by
    refine ⟨⟨fun a b ↦ Subtype.ext ?_⟩⟩
    have hxy := congrArg Subtype.val
      (@mul_comm' N₂ _ hN₂_comm ⟨a.1, hN₃_le a.2⟩ ⟨b.1, hN₃_le b.2⟩)
    simpa only [Subgroup.coe_mul] using hxy
  have hN₃_tf : IsMulTorsionFree N₃ := by
    let incl : N₃ →* N₂ := Subgroup.inclusion hN₃_le
    exact (Subgroup.inclusion_injective hN₃_le).isMulTorsionFree incl
  let k : ℕ := N₃.index
  have hk_pos : 0 < k := N₃.index_pos
  let N : Subgroup G := Subgroup.closure {x : G | ∃ g : G, g ^ k = x}
  have hN_le_N₃ : N ≤ N₃ := by
    rw [Subgroup.closure_le]
    rintro x ⟨g, rfl⟩
    exact Subgroup.pow_index_mem N₃ g
  have hN_char : ∀ φ : G →* G, N.map φ ≤ N := by
    intro φ
    rw [Subgroup.map_le_iff_le_comap, Subgroup.closure_le]
    rintro x ⟨g, rfl⟩
    rw [SetLike.mem_coe, Subgroup.mem_comap]
    refine Subgroup.subset_closure ⟨φ g, ?_⟩
    rw [map_pow]
  have hN_norm : N.Normal := by
    refine ⟨fun n hn g ↦ ?_⟩
    have h := hN_char (MulAut.conj g).toMonoidHom ⟨n, hn, rfl⟩
    simpa [MulAut.conj_apply] using h
  have hN_comm : IsMulCommutative N := by
    refine ⟨⟨fun a b ↦ Subtype.ext ?_⟩⟩
    have hxy := congrArg Subtype.val
      (@mul_comm' N₃ _ hN₃_comm ⟨a.1, hN_le_N₃ a.2⟩ ⟨b.1, hN_le_N₃ b.2⟩)
    simpa only [Subgroup.coe_mul] using hxy
  have hN_tf : IsMulTorsionFree N := by
    let incl : N →* N₃ := Subgroup.inclusion hN_le_N₃
    exact (Subgroup.inclusion_injective hN_le_N₃).isMulTorsionFree incl
  have hN_fg : Group.FG N₃ := (Group.fg_iff_fg_of_finiteIndex N₃).mp inferInstance
  let instCommN₃ : CommGroup N₃ := { (inferInstance : Group N₃) with mul_comm := mul_comm' }
  let powN₃ : N₃ →* N₃ := @powMonoidHom N₃ instCommN₃.toCommMonoid k
  have hpow_fi : powN₃.range.FiniteIndex :=
    @Subgroup.finiteIndex_range_powMonoidHom_of_fg N₃ instCommN₃ hN_fg k hk_pos.ne'
  have hpow_le_N : (powN₃.range.map N₃.subtype) ≤ N := by
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    refine Subgroup.subset_closure ⟨x.1, ?_⟩
    simp [powN₃, powMonoidHom_apply]
  have hpowG_fi : (powN₃.range.map N₃.subtype).FiniteIndex := ⟨by
    rw [Subgroup.index_map_subtype]
    exact mul_ne_zero hpow_fi.index_ne_zero hN₃_fi.index_ne_zero⟩
  have hN_fi : N.FiniteIndex := Subgroup.finiteIndex_of_le hpow_le_N
  exact ⟨N, hN_norm, hN_fi, hN_comm, hN_tf, hN_char⟩

end FullyCharacteristicSubgroup

/-! ### Coset Endomorphism Ranks and Finite Union (Notation 3.4, Lemma 3.5, Remark 3.6) -/

section CosetTwistedConj

/-- The rank $\mathrm{rank}(N)$ of a commutative group `N`, defined as
`Module.finrank ℤ (Additive N)`. -/
noncomputable def abelianRank (N : Type*) [Group N] [IsMulCommutative N] : ℕ :=
  let _ : CommGroup N := { (inferInstance : Group N) with mul_comm := mul_comm' }
  Module.finrank ℤ (Additive N)

/-- Definitional unfolding of `abelianRank`. -/
theorem abelianRank_def (N : Type*) [Group N] [IsMulCommutative N] :
    abelianRank N =
      let _ : CommGroup N := { (inferInstance : Group N) with mul_comm := mul_comm' }
      Module.finrank ℤ (Additive N) := rfl

/-- When `[CommGroup N]` is already available, `abelianRank N = Module.finrank ℤ (Additive N)`. -/
theorem abelianRank_eq_finrank (N : Type*) [CommGroup N] :
    abelianRank N = Module.finrank ℤ (Additive N) := rfl

/-- `abelianRank` is invariant under multiplicative group isomorphisms. -/
theorem abelianRank_congr_mulEquiv {N₁ N₂ : Type*} [Group N₁] [IsMulCommutative N₁]
    [Group N₂] [IsMulCommutative N₂] (e : N₁ ≃* N₂) :
    abelianRank N₁ = abelianRank N₂ := by
  let _ : CommGroup N₁ := { (inferInstance : Group N₁) with mul_comm := mul_comm' }
  let _ : CommGroup N₂ := { (inferInstance : Group N₂) with mul_comm := mul_comm' }
  exact LinearEquiv.finrank_eq e.toAdditive.toIntLinearEquiv

/-- The abelian rank of `(Fin n → Multiplicative ℤ)` is `n`. -/
theorem abelianRank_freeAbelian (n : ℕ) : abelianRank (Fin n → Multiplicative ℤ) = n := by
  let eAdd : Additive (Fin n → Multiplicative ℤ) ≃+ (Fin n → ℤ) :=
    { toFun := fun x i ↦ (Additive.toMul x i).toAdd
      invFun := fun v ↦ Additive.ofMul fun i ↦ Multiplicative.ofAdd (v i)
      left_inv := fun x ↦ by ext i; simp
      right_inv := fun v ↦ by ext i; simp
      map_add' := fun x y ↦ by ext i; simp }
  rw [abelianRank_eq_finrank]
  exact (LinearEquiv.finrank_eq eAdd.toIntLinearEquiv).trans (Module.finrank_fin_fun ℤ)

/-- Restriction of an endomorphism `φ : G →* G` to a `φ`-invariant subgroup `N`
(`N.map φ ≤ N`). -/
def restrictEndo {G : Type*} [Group G] (N : Subgroup G) (φ : G →* G) (hφ : N.map φ ≤ N) :
    N →* N where
  toFun x := ⟨φ x.1, hφ ⟨x.1, x.2, rfl⟩⟩
  map_one' := Subtype.ext (map_one φ)
  map_mul' x y := Subtype.ext (map_mul φ x.1 y.1)

/-- Definitional unfolding of `restrictEndo`. -/
theorem restrictEndo_def {G : Type*} [Group G] (N : Subgroup G) (φ : G →* G)
    (hφ : N.map φ ≤ N) :
    restrictEndo N φ hφ =
      { toFun := fun x ↦ ⟨φ x.1, hφ ⟨x.1, x.2, rfl⟩⟩
        map_one' := Subtype.ext (map_one φ)
        map_mul' := fun x y ↦ Subtype.ext (map_mul φ x.1 y.1) } := rfl

/-- Evaluation of `restrictEndo` on `N`. -/
@[simp, grind =] theorem coe_restrictEndo_apply {G : Type*} [Group G] (N : Subgroup G)
    (φ : G →* G) (hφ : N.map φ ≤ N) (x : N) :
    ((restrictEndo N φ hφ x : N) : G) = φ x.1 := rfl

/-- Twisted endomorphism $\tau_a \circ \varphi|_N : N \to N$,
sending $x \mapsto a \varphi(x) a^{-1}$. -/
def twistedEndo {G : Type*} [Group G] (N : Subgroup G) [N.Normal] (φ : G →* G)
    (hφ : N.map φ ≤ N) (a : G) : N →* N :=
  (MulAut.conjNormal a).toMonoidHom.comp (restrictEndo N φ hφ)

/-- Definitional unfolding of `twistedEndo`. -/
theorem twistedEndo_def {G : Type*} [Group G] (N : Subgroup G) [N.Normal] (φ : G →* G)
    (hφ : N.map φ ≤ N) (a : G) :
    twistedEndo N φ hφ a = (MulAut.conjNormal a).toMonoidHom.comp (restrictEndo N φ hφ) := rfl

/-- Coercion to `G` of `twistedEndo N φ hφ a x`. -/
@[simp, grind =] theorem coe_twistedEndo_apply {G : Type*} [Group G] (N : Subgroup G)
    [N.Normal] (φ : G →* G) (hφ : N.map φ ≤ N) (a : G) (x : N) :
    ((twistedEndo N φ hφ a x : N) : G) = a * φ x.1 * a⁻¹ := rfl

/-- `twistedEndo N φ hφ` shifts under left multiplication by an element of `N` via conjugation
on `N` (trivial when `N` is commutative). -/
theorem twistedEndo_mul_mem {G : Type*} [Group G] (N : Subgroup G) [hN : N.Normal]
    [IsMulCommutative N] (φ : G →* G) (hφ : N.map φ ≤ N) {n : G} (hn : n ∈ N) (a : G) :
    twistedEndo N φ hφ (n * a) = twistedEndo N φ hφ a := by
  refine MonoidHom.ext fun x ↦ Subtype.ext ?_
  simp only [coe_twistedEndo_apply]
  let nSub : N := ⟨n, hn⟩
  let axSub : N := ⟨a * φ x.1 * a⁻¹, hN.conj_mem _ (hφ ⟨x.1, x.2, rfl⟩) a⟩
  have hcomm := congrArg Subtype.val (mul_comm' nSub axSub)
  simp only [Subgroup.coe_mul, nSub, axSub] at hcomm
  calc n * a * φ x.1 * (n * a)⁻¹
      = n * (a * φ x.1 * a⁻¹) * n⁻¹ := by group
    _ = (a * φ x.1 * a⁻¹) * n * n⁻¹ := by rw [hcomm]
    _ = a * φ x.1 * a⁻¹ := mul_inv_cancel_right _ _

/-- `twistedEndo N φ hφ` shifts under right multiplication by an element of `N` as well. -/
theorem twistedEndo_mul_mem_right {G : Type*} [Group G] (N : Subgroup G) [hN : N.Normal]
    [IsMulCommutative N] (φ : G →* G) (hφ : N.map φ ≤ N) (a : G) {n : G} (hn : n ∈ N) :
    twistedEndo N φ hφ (a * n) = twistedEndo N φ hφ a := by
  have hconj : a * n * a⁻¹ ∈ N := hN.conj_mem _ hn a
  have heq : a * n = (a * n * a⁻¹) * a := by group
  rw [heq]
  exact twistedEndo_mul_mem N φ hφ hconj a

/-- `twistedEndo N φ hφ` depends only on the coset of `a` in `G ⧸ N`. -/
theorem twistedEndo_eq_of_mk'_eq {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    [IsMulCommutative N] (φ : G →* G) (hφ : N.map φ ≤ N) {a b : G}
    (hab : QuotientGroup.mk' N a = QuotientGroup.mk' N b) :
    twistedEndo N φ hφ a = twistedEndo N φ hφ b := by
  have hmem : a * b⁻¹ ∈ N := by
    have hq : (QuotientGroup.mk b : G ⧸ N) = QuotientGroup.mk a := hab.symm
    rw [QuotientGroup.eq] at hq
    simpa [mul_assoc] using (inferInstance : N.Normal).conj_mem _ hq b
  have heq : a = (a * b⁻¹) * b := by group
  rw [heq]
  exact twistedEndo_mul_mem N φ hφ hmem b

/-- The Lang-endomorphism rank $\mathrm{rank}(\mathrm{Id}_N - \tau_a \circ \varphi|_N)$. -/
noncomputable def langEndRank {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    [IsMulCommutative N] (φ : G →* G) (hφ : N.map φ ≤ N) (a : G) : ℕ :=
  let _ : CommGroup N := { (inferInstance : Group N) with mul_comm := mul_comm' }
  endRank (MonoidHom.commLangHom (twistedEndo N φ hφ a))

/-- Definitional unfolding of `langEndRank`. -/
theorem langEndRank_def {G : Type*} [Group G] (N : Subgroup G) [N.Normal] [IsMulCommutative N]
    (φ : G →* G) (hφ : N.map φ ≤ N) (a : G) :
    langEndRank N φ hφ a =
      let _ : CommGroup N := { (inferInstance : Group N) with mul_comm := mul_comm' }
      endRank (MonoidHom.commLangHom (twistedEndo N φ hφ a)) := rfl

/-- `langEndRank` is invariant under coset shifts by `N`. -/
theorem langEndRank_mul_mem {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    [IsMulCommutative N] (φ : G →* G) (hφ : N.map φ ≤ N) {n : G} (hn : n ∈ N) (a : G) :
    langEndRank N φ hφ (n * a) = langEndRank N φ hφ a := by
  rw [langEndRank_def, langEndRank_def, twistedEndo_mul_mem N φ hφ hn a]

/-- `langEndRank` depends only on the coset of `a` in `G ⧸ N`. -/
theorem langEndRank_eq_of_mk'_eq {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    [IsMulCommutative N] (φ : G →* G) (hφ : N.map φ ≤ N) {a b : G}
    (hab : QuotientGroup.mk' N a = QuotientGroup.mk' N b) :
    langEndRank N φ hφ a = langEndRank N φ hφ b := by
  rw [langEndRank_def, langEndRank_def, twistedEndo_eq_of_mk'_eq N φ hφ hab]

/-- `langEndRank N φ hφ a ≤ abelianRank N` for finitely generated `G` and finite-index `N`. -/
theorem langEndRank_le_abelianRank {G : Type*} [Group G] [Group.FG G] (N : Subgroup G) [N.Normal]
    [N.FiniteIndex] [IsMulCommutative N] (φ : G →* G) (hφ : N.map φ ≤ N) (a : G) :
    langEndRank N φ hφ a ≤ abelianRank N := by
  have hN_fg : Group.FG N := (Group.fg_iff_fg_of_finiteIndex N).mp inferInstance
  let _ : CommGroup N := { (inferInstance : Group N) with mul_comm := mul_comm' }
  exact endRank_le_finrank _

/-- The minimum $\min_{g \in G} \mathrm{rank}(\mathrm{Id}_N - \tau_g \circ \varphi|_N)$ over all
cosets of `N` in `G`. -/
noncomputable def minLangEndRank {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    [IsMulCommutative N] (φ : G →* G) (hφ : N.map φ ≤ N) : ℕ :=
  sInf (Set.range fun g : G ↦ langEndRank N φ hφ g)

/-- Definitional unfolding of `minLangEndRank`. -/
theorem minLangEndRank_def {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    [IsMulCommutative N] (φ : G →* G) (hφ : N.map φ ≤ N) :
    minLangEndRank N φ hφ = sInf (Set.range fun g : G ↦ langEndRank N φ hφ g) := rfl

/-- Every `langEndRank N φ hφ a` dominates `minLangEndRank N φ hφ`. -/
theorem minLangEndRank_le {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    [IsMulCommutative N] (φ : G →* G) (hφ : N.map φ ≤ N) (a : G) :
    minLangEndRank N φ hφ ≤ langEndRank N φ hφ a :=
  Nat.sInf_le ⟨a, rfl⟩

/-- `minLangEndRank N φ hφ` is attained by some element `g : G`. -/
theorem exists_langEndRank_eq_minLangEndRank {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    [IsMulCommutative N] (φ : G →* G) (hφ : N.map φ ≤ N) :
    ∃ g : G, langEndRank N φ hφ g = minLangEndRank N φ hφ :=
  Nat.sInf_mem (Set.range_nonempty _)

/-- `minLangEndRank N φ hφ ≤ abelianRank N` for finitely generated `G` and finite-index `N`. -/
theorem minLangEndRank_le_abelianRank {G : Type*} [Group G] [Group.FG G] (N : Subgroup G)
    [N.Normal] [N.FiniteIndex] [IsMulCommutative N] (φ : G →* G) (hφ : N.map φ ≤ N) :
    minLangEndRank N φ hφ ≤ abelianRank N :=
  (minLangEndRank_le N φ hφ 1).trans (langEndRank_le_abelianRank N φ hφ 1)

/-- The finite $\varphi$-stabilizer set
$E^a = \{b \in A \mid p(a) = p(b a \varphi(b)^{-1})\}$ inside a coset-representative finset `A`.
-/
noncomputable def eSet {G : Type*} [Group G] (N : Subgroup G) [N.Normal] (φ : G →* G)
    (A : Finset G) (a : G) : Finset G :=
  by classical exact A.filter fun b ↦ QuotientGroup.mk' N a = QuotientGroup.mk' N (b * a * (φ b)⁻¹)

/-- Definitional unfolding of `eSet`. -/
theorem eSet_def {G : Type*} [Group G] (N : Subgroup G) [N.Normal] (φ : G →* G)
    (A : Finset G) (a : G) :
    eSet N φ A a =
      by classical exact A.filter fun b ↦
        QuotientGroup.mk' N a = QuotientGroup.mk' N (b * a * (φ b)⁻¹) := rfl

/-- Membership characterization for `eSet`. -/
@[simp, grind =] theorem mem_eSet_iff {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    (φ : G →* G) {A : Finset G} {a b : G} :
    b ∈ eSet N φ A a ↔
      b ∈ A ∧ QuotientGroup.mk' N a = QuotientGroup.mk' N (b * a * (φ b)⁻¹) := by
  classical
  dsimp only [eSet]
  rw [Finset.mem_filter]

/-- If `1 ∈ A`, then `1 ∈ eSet N φ A a`. -/
theorem one_mem_eSet {G : Type*} [Group G] (N : Subgroup G) [N.Normal] (φ : G →* G)
    {A : Finset G} (hA : (1 : G) ∈ A) (a : G) :
    (1 : G) ∈ eSet N φ A a := by
  simp [hA]

/-- The twisted commutator inverse $\varphi^a(b) := \varphi(b) a^{-1} b^{-1} a$. -/
def phiTwisted {G : Type*} [Group G] (φ : G →* G) (a b : G) : G := φ b * a⁻¹ * b⁻¹ * a

/-- Definitional unfolding of `phiTwisted`. -/
theorem phiTwisted_def {G : Type*} [Group G] (φ : G →* G) (a b : G) :
    phiTwisted φ a b = φ b * a⁻¹ * b⁻¹ * a := rfl

/-- `phiTwisted φ a 1 = 1`. -/
@[simp, grind =] theorem phiTwisted_one {G : Type*} [Group G] (φ : G →* G) (a : G) :
    phiTwisted φ a 1 = 1 := by
  simp [phiTwisted]

/-- For every `b ∈ eSet N φ A a`, `phiTwisted φ a b ∈ N`. -/
theorem phiTwisted_mem_of_mem_eSet {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    (φ : G →* G) {A : Finset G} {a b : G} (hb : b ∈ eSet N φ A a) :
    phiTwisted φ a b ∈ N := by
  have hmk : QuotientGroup.mk' N a = QuotientGroup.mk' N (b * a * (φ b)⁻¹) :=
    (mem_eSet_iff N φ).mp hb |>.2
  have hq : (QuotientGroup.mk a : G ⧸ N) = QuotientGroup.mk (b * a * (φ b)⁻¹) := hmk
  rw [QuotientGroup.eq] at hq
  have hinv := N.inv_mem hq
  dsimp only [phiTwisted]
  simpa only [mul_inv_rev, inv_inv, mul_assoc] using hinv

/-- **Finite union characterization of twisted conjugacy within a coset**:
for any `a : G` and `x y : N`, `i^a(x) ~_φ i^a(y)` holds in `G` if and only if there exists
`c ∈ eSet N φ A a` such that `x` lies in `τ_c(y) * (τ_a(φ^a(c)))⁻¹ * Im(Id_N - τ_a ∘ φ|_N)`. -/
theorem isTwistedConj_rightMulMap_iff {G : Type*} [Group G] (N : Subgroup G) [hN : N.Normal]
    [IsMulCommutative N] (φ : G →* G) (hφ : N.map φ ≤ N) {A : Finset G}
    (hA_cover : ∀ g : G, ∃ c ∈ A, QuotientGroup.mk' N g = QuotientGroup.mk' N c)
    (a : G) (x y : N) :
    MonoidHom.IsTwistedConj φ (rightMulMap N a x) (rightMulMap N a y) ↔
      ∃ (c : G) (_ : c ∈ eSet N φ A a) (hc : phiTwisted φ a c ∈ N), ∃ z : N,
        x = MulAut.conjNormal c y *
          (MulAut.conjNormal a ⟨phiTwisted φ a c, hc⟩)⁻¹ *
          (z * (twistedEndo N φ hφ a z)⁻¹) := by
  have hsymm : MonoidHom.IsTwistedConj φ (rightMulMap N a x) (rightMulMap N a y) ↔
      MonoidHom.IsTwistedConj φ (rightMulMap N a y) (rightMulMap N a x) :=
    ⟨MonoidHom.IsTwistedConj.symm, MonoidHom.IsTwistedConj.symm⟩
  rw [hsymm]
  refine ⟨?_, ?_⟩
  · rintro ⟨g, hg⟩
    obtain ⟨c, hcA, hgc⟩ := hA_cover g
    have hgc' : (QuotientGroup.mk c : G ⧸ N) = QuotientGroup.mk g := hgc.symm
    rw [QuotientGroup.eq] at hgc'
    have hg_inv : g * c⁻¹ ∈ N := by
      have hconj := hN.conj_mem (c⁻¹ * g) hgc' c
      simpa [mul_assoc] using hconj
    let z : N := ⟨g * c⁻¹, hg_inv⟩
    have hgz : g = (z : G) * c := by
      dsimp only [z]
      exact (inv_mul_cancel_right g c).symm
    have hg_eq : (z : G) * c * ((y : G) * a) * (φ c)⁻¹ * (φ (z : G))⁻¹ = (x : G) * a := by
      have hg' : g * ((y : G) * a) * (φ g)⁻¹ = (x : G) * a := by
        simpa only [MonoidHom.twistedConj_def, rightMulMap_apply] using hg
      rw [hgz, map_mul, mul_inv_rev] at hg'
      simpa only [mul_assoc] using hg'
    have hc_eSet : c ∈ eSet N φ A a := by
      rw [mem_eSet_iff]
      refine ⟨hcA, ?_⟩
      change (QuotientGroup.mk a : G ⧸ N) = QuotientGroup.mk (c * a * (φ c)⁻¹)
      rw [QuotientGroup.eq]
      have h_ax : a⁻¹ * ((x : G) * a) ∈ N := by
        simpa [mul_assoc] using hN.conj_mem x.1 x.2 a⁻¹
      have h_z : (z : G) ∈ N := z.2
      have h_y : (y : G) ∈ N := y.2
      have h_φz : φ (z : G) ∈ N := hφ ⟨z.1, z.2, rfl⟩
      have h_lhs : a⁻¹ * ((z : G) * c * ((y : G) * a) * (φ c)⁻¹ * (φ (z : G))⁻¹) =
          (a⁻¹ * (z : G) * a) * (a⁻¹ * (c * (y : G) * c⁻¹) * a) *
            (a⁻¹ * (c * a * (φ c)⁻¹)) * (φ (z : G))⁻¹ := by
        group
      have h_lhs_mem : a⁻¹ * ((z : G) * c * ((y : G) * a) * (φ c)⁻¹ * (φ (z : G))⁻¹) ∈ N := by
        rw [hg_eq]
        exact h_ax
      have h1 : a⁻¹ * (z : G) * a ∈ N := by
        simpa only [inv_inv] using hN.conj_mem _ h_z a⁻¹
      have h2 : a⁻¹ * (c * (y : G) * c⁻¹) * a ∈ N := by
        simpa only [inv_inv] using hN.conj_mem _ (hN.conj_mem _ h_y c) a⁻¹
      have h3 : (φ (z : G))⁻¹ ∈ N := N.inv_mem h_φz
      rw [h_lhs] at h_lhs_mem
      have h_mid := N.mul_mem h_lhs_mem h_φz
      have h_mid2 := N.mul_mem (N.inv_mem (N.mul_mem h1 h2)) h_mid
      simpa [mul_assoc] using h_mid2
    have hcphi : phiTwisted φ a c ∈ N := phiTwisted_mem_of_mem_eSet N φ hc_eSet
    refine ⟨c, hc_eSet, hcphi, z, Subtype.ext ?_⟩
    have hφc_eq : (φ c)⁻¹ = a⁻¹ * c⁻¹ * a * (phiTwisted φ a c)⁻¹ := by
      dsimp only [phiTwisted]
      group
    let cy : N := MulAut.conjNormal c y
    let ap : N := (MulAut.conjNormal a ⟨phiTwisted φ a c, hcphi⟩)⁻¹
    let tz : N := (twistedEndo N φ hφ a z)⁻¹
    have hcomm_N : z * cy * ap * tz = cy * ap * (z * tz) := by
      rw [mul_assoc (z : N) cy ap, mul_comm' z (cy * ap)]
      simp only [mul_assoc]
    have hcoe_eq : (z : G) * (c * (y : G) * c⁻¹) * (a * (phiTwisted φ a c)⁻¹ * a⁻¹) *
        (a * (φ (z : G))⁻¹ * a⁻¹) = ((cy * ap * (z * tz) : N) : G) := by
      have h := congrArg Subtype.val hcomm_N
      simp only [cy, ap, tz, Subgroup.coe_mul, Subgroup.coe_inv, MulAut.conjNormal_apply,
        coe_twistedEndo_apply] at h
      have hinv_a : a * (phiTwisted φ a c)⁻¹ * a⁻¹ = (a * phiTwisted φ a c * a⁻¹)⁻¹ := by group
      have hinv_z : a * (φ (z : G))⁻¹ * a⁻¹ = (a * φ (z : G) * a⁻¹)⁻¹ := by group
      rw [hinv_a, hinv_z, h]
      rfl
    have hx_eq : ((x : G) * a) * a⁻¹ = (x : G) := mul_inv_cancel_right _ _
    calc (x : G) = ((x : G) * a) * a⁻¹ := hx_eq.symm
      _ = ((z : G) * c * ((y : G) * a) * (φ c)⁻¹ * (φ (z : G))⁻¹) * a⁻¹ := by rw [hg_eq]
      _ = (z : G) * (c * (y : G) * c⁻¹) * c * a * (φ c)⁻¹ * (φ (z : G))⁻¹ * a⁻¹ := by group
      _ = (z : G) * (c * (y : G) * c⁻¹) * c * a * (a⁻¹ * c⁻¹ * a * (phiTwisted φ a c)⁻¹) *
            (φ (z : G))⁻¹ * a⁻¹ := by rw [hφc_eq]
      _ = (z : G) * (c * (y : G) * c⁻¹) * (a * (phiTwisted φ a c)⁻¹ * a⁻¹) *
            (a * (φ (z : G))⁻¹ * a⁻¹) := by group
      _ = ((cy * ap * (z * tz) : N) : G) := hcoe_eq
  · rintro ⟨c, _, hc, z, hx⟩
    refine ⟨(z : G) * c, ?_⟩
    have hφc_eq : (φ c)⁻¹ = a⁻¹ * c⁻¹ * a * (phiTwisted φ a c)⁻¹ := by
      dsimp only [phiTwisted]
      group
    let cy : N := MulAut.conjNormal c y
    let ap : N := (MulAut.conjNormal a ⟨phiTwisted φ a c, hc⟩)⁻¹
    let tz : N := (twistedEndo N φ hφ a z)⁻¹
    have hcomm_N : z * cy * ap * tz = cy * ap * (z * tz) := by
      rw [mul_assoc (z : N) cy ap, mul_comm' z (cy * ap)]
      simp only [mul_assoc]
    have hcoe_eq : (z : G) * (c * (y : G) * c⁻¹) * (a * (phiTwisted φ a c)⁻¹ * a⁻¹) *
        (a * (φ (z : G))⁻¹ * a⁻¹) = ((cy * ap * (z * tz) : N) : G) := by
      have h := congrArg Subtype.val hcomm_N
      simp only [cy, ap, tz, Subgroup.coe_mul, Subgroup.coe_inv, MulAut.conjNormal_apply,
        coe_twistedEndo_apply] at h
      have hinv_a : a * (phiTwisted φ a c)⁻¹ * a⁻¹ = (a * phiTwisted φ a c * a⁻¹)⁻¹ := by group
      have hinv_z : a * (φ (z : G))⁻¹ * a⁻¹ = (a * φ (z : G) * a⁻¹)⁻¹ := by group
      rw [hinv_a, hinv_z, h]
      rfl
    change (z : G) * c * ((y : G) * a) * (φ ((z : G) * c))⁻¹ = ((x : N) : G) * a
    rw [hx]
    calc (z : G) * c * ((y : G) * a) * (φ ((z : G) * c))⁻¹
        = (z : G) * (c * (y : G) * c⁻¹) * c * a * (φ c)⁻¹ * (φ (z : G))⁻¹ := by
          rw [map_mul, mul_inv_rev]; group
      _ = (z : G) * (c * (y : G) * c⁻¹) * c * a * (a⁻¹ * c⁻¹ * a * (phiTwisted φ a c)⁻¹) *
            (φ (z : G))⁻¹ := by rw [hφc_eq]
      _ = ((z : G) * (c * (y : G) * c⁻¹) * (a * (phiTwisted φ a c)⁻¹ * a⁻¹) *
            (a * (φ (z : G))⁻¹ * a⁻¹)) * a := by group
      _ = ((cy * ap * (z * tz) : N) : G) * a := by rw [hcoe_eq]

/-- Containment of the identity coset: for any `a : G` and `x y : N` with `x * y⁻¹` in the
image of `Id_N - τ_a ∘ φ|_N`, we have `i^a(x) ~_φ i^a(y)`. -/
theorem isTwistedConj_rightMulMap_of_commLangHom {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    [IsMulCommutative N] (φ : G →* G) (hφ : N.map φ ≤ N) (a : G) {x y : N}
    (hmem : let _ : CommGroup N := { (inferInstance : Group N) with mul_comm := mul_comm' }
      x * y⁻¹ ∈ (MonoidHom.commLangHom (twistedEndo N φ hφ a)).range) :
    MonoidHom.IsTwistedConj φ (rightMulMap N a x) (rightMulMap N a y) := by
  let _ : CommGroup N := { (inferInstance : Group N) with mul_comm := mul_comm' }
  obtain ⟨z, hz⟩ := hmem
  have hx_eq : x = y * (z * (twistedEndo N φ hφ a z)⁻¹) := by
    have hz' : z * (twistedEndo N φ hφ a z)⁻¹ = x * y⁻¹ := by
      simpa [MonoidHom.commLangHom_apply, MonoidHom.commutatorMap_apply, div_eq_mul_inv] using hz
    rw [hz', mul_comm x y⁻¹, mul_inv_cancel_left]
  refine MonoidHom.IsTwistedConj.symm ⟨(z : G), ?_⟩
  change (z : G) * ((y : G) * a) * (φ (z : G))⁻¹ = (x : G) * a
  rw [hx_eq]
  have hyz : (z : G) * (y : G) = (y : G) * (z : G) := congrArg Subtype.val (mul_comm' z y)
  calc (z : G) * ((y : G) * a) * (φ (z : G))⁻¹
      = ((z : G) * (y : G)) * (a * (φ (z : G))⁻¹ * a⁻¹) * a := by group
    _ = ((y : G) * (z : G)) * (a * (φ (z : G))⁻¹ * a⁻¹) * a := by rw [hyz]
    _ = ((y * (z * (twistedEndo N φ hφ a z)⁻¹) : N) : G) * a := by
        simp [Subgroup.coe_mul, coe_twistedEndo_apply, mul_assoc]

/-- For every `c ∈ eSet N φ A a`, the twisted endomorphism `τ_a ∘ φ|_N` commutes with
conjugation `τ_c` on `N`. -/
theorem twistedEndo_commute_conjNormal {G : Type*} [Group G] (N : Subgroup G) [hN : N.Normal]
    [IsMulCommutative N] (φ : G →* G) (hφ : N.map φ ≤ N) {A : Finset G} {a c : G}
    (hc : c ∈ eSet N φ A a) :
    (twistedEndo N φ hφ a).comp (MulAut.conjNormal c).toMonoidHom =
      (MulAut.conjNormal c).toMonoidHom.comp (twistedEndo N φ hφ a) := by
  have hphi_mem : phiTwisted φ a c ∈ N := phiTwisted_mem_of_mem_eSet N φ hc
  have hφc : φ c = phiTwisted φ a c * a⁻¹ * c * a := by
    dsimp only [phiTwisted]
    group
  refine MonoidHom.ext fun x ↦ Subtype.ext ?_
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conjNormal_apply,
    coe_twistedEndo_apply]
  let u : N := ⟨a * phiTwisted φ a c * a⁻¹, hN.conj_mem _ hphi_mem a⟩
  let v : N := ⟨c * (a * φ x.1 * a⁻¹) * c⁻¹,
    hN.conj_mem _ (hN.conj_mem _ (hφ ⟨x.1, x.2, rfl⟩) a) c⟩
  have hcomm_N : (u : G) * (v : G) * (u : G)⁻¹ = (v : G) := by
    have h1 := congrArg Subtype.val (mul_comm' u v)
    rw [Subgroup.coe_mul, Subgroup.coe_mul] at h1
    rw [h1]
    exact mul_inv_cancel_right (v : G) (u : G)
  calc a * φ (c * x.1 * c⁻¹) * a⁻¹
      = a * (φ c * φ x.1 * (φ c)⁻¹) * a⁻¹ := by rw [map_mul, map_mul, map_inv]
    _ = a * ((phiTwisted φ a c * a⁻¹ * c * a) * φ x.1 *
          (phiTwisted φ a c * a⁻¹ * c * a)⁻¹) * a⁻¹ := by rw [hφc]
    _ = (a * phiTwisted φ a c * a⁻¹) * (c * (a * φ x.1 * a⁻¹) * c⁻¹) *
          (a * phiTwisted φ a c * a⁻¹)⁻¹ := by group
    _ = (u : G) * (v : G) * (u : G)⁻¹ := rfl
    _ = (v : G) := hcomm_N

end CosetTwistedConj

end Papers.arxiv_2401_05046

end

