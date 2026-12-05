module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yury A. Neretin, "A Lie group corresponding
   to the free Lie algebra and its universality", arXiv:2411.11184,
   https://arxiv.org/abs/2411.11184. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Lie.Unitary
public import PaperLib.Algebra.Lie.OrthogonalDecomposition.ClassicalKilling
public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Papers.arxiv_2411_11184.Universality

import Mathlib.Topology.Connected.Basic
import TauCeti.Algebra.Lie.Matrix.Single
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.Matrix.UnitaryGroup.Connected
import TauCeti.Geometry.Lie.Adjoint.Units.Basic
import TauCeti.Geometry.Lie.CliffordAlgebra.Spin.Projection
import TauCeti.Geometry.Lie.Exponential.Classification
import TauCeti.Geometry.Lie.Functor
import TauCeti.Geometry.Lie.Subgroup.Differential
import TauCeti.Geometry.Lie.Subgroup.LieAlgebra
import TauCeti.Geometry.Lie.Subgroup.Unitary.Basic
import TauCeti.Geometry.Manifold.Instances.Unitary
import TauCeti.Topology.Algebra.CliffordAlgebra.Spin.Real.Projection
import TauCeti.Topology.Algebra.OrthogonalGroup
import TauCeti.Topology.Algebra.QuadraticForm.RealSpecialOrthogonal
import TauCeti.Topology.Algebra.Star.Unitary

/-!
# Classical Matrix Lie Group Witnesses: $\mathrm{U}(k)$ and $\mathrm{SO}(k)$

This module formalizes the classical matrix group cases in §2.4 Remark (b) of
Yury A. Neretin, *A Lie group corresponding to the free Lie algebra and its universality*
(`arXiv:2411.11184`, `main.tex:1390-1392`): for every $k \in \mathbb{N}$ and every $n \ge 2$, both
the unitary group $\mathrm{U}(k) = \mathrm{Matrix.unitaryGroup}\ (\mathrm{Fin}\ k)\ \mathbb{C}$ and
the special orthogonal group
$\mathrm{SO}(k) = \mathrm{Matrix.specialOrthogonalGroup}\ (\mathrm{Fin}\ k)\ \mathbb{R}$ are
continuous homomorphic images (quotient groups) of the contractible groups $\mathrm{Fr}_n^\infty$
and $\mathrm{Fr}_n^\xi$ via explicit $2$-element generating systems of $\mathfrak{u}(k)$ and
$\mathfrak{so}(k)$.

## Main declarations

- `Papers.arxiv_2411_11184.soMatrixGenerators`,
  `Papers.arxiv_2411_11184.lieSpan_soMatrixGenerators_eq_top`: explicit $2$-generator family
  spanning $\mathfrak{so}(k)$ for every $k \in \mathbb{N}$ and $n \ge 2$.
- `Papers.arxiv_2411_11184.unitaryMatrixGenerators`,
  `Papers.arxiv_2411_11184.lieSpan_unitaryMatrixGenerators_eq_top`: explicit $2$-generator family
  spanning $\mathfrak{u}(k)$ for every $k \in \mathbb{N}$ and $n \ge 2$.
- `Papers.arxiv_2411_11184.theorem_2_10_specialOrthogonalGroup`,
  `Papers.arxiv_2411_11184.theorem_2_11_a_specialOrthogonalGroup`: $\mathrm{SO}(k)$ as a
  surjective continuous homomorphic image of $\mathrm{Fr}_n^\infty$ and $\mathrm{Fr}_n^\xi$ for all
  $k \in \mathbb{N}$ and $n \ge 2$.
- `Papers.arxiv_2411_11184.theorem_2_10_unitaryGroup`,
  `Papers.arxiv_2411_11184.theorem_2_11_a_unitaryGroup`: $\mathrm{U}(k)$ as a surjective
  continuous homomorphic image of $\mathrm{Fr}_n^\infty$ and $\mathrm{Fr}_n^\xi$ for all
  $k \in \mathbb{N}$ and $n \ge 2$.
-/

public section

noncomputable section

open Manifold NormedSpace
open scoped ContDiff Manifold Matrix

namespace Papers.arxiv_2411_11184

open PaperLib.LieAlgebra.Orthogonal

/-! ### Explicit $2$-generator spanning families for $\mathfrak{so}(k)$ and $\mathfrak{u}(k)$ -/

/-- Canonical $2$-generator family in `LieAlgebra.Orthogonal.so (Fin k) ℝ`:
for `k ≥ 2`, `0 ↦ E₀₁ - E₁₀` and `1 ↦ ∑_{r=0}^{k-2} (E_{r,r+1} - E_{r+1,r})`, and `0`
elsewhere. -/
def soMatrixGenerators (k n : ℕ) : Fin n → LieAlgebra.Orthogonal.so (Fin k) ℝ
  | ⟨0, _⟩ =>
      if h : 2 ≤ k then
        skewSingle (⟨0, by omega⟩ : Fin k) ⟨1, h⟩
      else 0
  | ⟨1, _⟩ =>
      ∑ r : Fin (k - 1),
        skewSingle (R := ℝ) ⟨r.1, by omega⟩ ⟨r.1 + 1, by omega⟩
  | ⟨_ + 2, _⟩ => 0

private theorem lieSpan_so_of_skewSingle01_and_sum {k : ℕ}
    (L : LieSubalgebra ℝ (LieAlgebra.Orthogonal.so (Fin k) ℝ))
    (h01 : ∀ h : 2 ≤ k,
      skewSingle (R := ℝ) (⟨0, by omega⟩ : Fin k) ⟨1, h⟩ ∈ L)
    (hsum : (∑ r : Fin (k - 1),
      skewSingle (R := ℝ) ⟨r.1, by omega⟩ ⟨r.1 + 1, by omega⟩) ∈ L) :
    L = ⊤ := by
  have h2 : IsUnit (2 : ℝ) := isUnit_iff_ne_zero.mpr two_ne_zero
  rcases Nat.lt_trichotomy k 1 with hk0 | hk1 | hk2
  · have : k = 0 := by omega
    subst this
    rw [eq_top_iff]
    intro A _
    have hA : A = 0 := Subtype.ext (Matrix.ext fun i ↦ i.elim0)
    rw [hA]
    exact L.zero_mem
  · subst hk1
    rw [eq_top_iff]
    intro A _
    have hA : A = 0 := by
      apply Subtype.ext
      ext i j
      fin_cases i; fin_cases j
      exact diag_eq_zero_of_mem_so h2 A.2 0
    rw [hA]
    exact L.zero_mem
  · have hk2' : 2 ≤ k := hk2
    let s : Fin (k - 1) → LieAlgebra.Orthogonal.so (Fin k) ℝ := fun r ↦
      skewSingle (R := ℝ) ⟨r.1, by omega⟩ ⟨r.1 + 1, by omega⟩
    let tailSum : ℕ → LieAlgebra.Orthogonal.so (Fin k) ℝ := fun m ↦
      ∑ r : Fin (k - 1), if m ≤ r.1 then s r else 0
    have htail0 : tailSum 0 = ∑ r : Fin (k - 1), s r := by
      simp [tailSum]
    have htail_step : ∀ m (hm : m < k - 1),
        tailSum (m + 1) = tailSum m - s ⟨m, hm⟩ := by
      intro m hm
      dsimp only [tailSum]
      rw [eq_sub_iff_add_eq]
      let fm : Fin (k - 1) := ⟨m, hm⟩
      rw [← Finset.add_sum_erase Finset.univ
        (fun r : Fin (k - 1) ↦ if m + 1 ≤ r.1 then s r else 0) (Finset.mem_univ fm)]
      have hterm0 : (if m + 1 ≤ fm.1 then s fm else 0) = 0 := by simp [fm]
      rw [hterm0, zero_add, add_comm]
      rw [← Finset.add_sum_erase Finset.univ
        (fun r : Fin (k - 1) ↦ if m ≤ r.1 then s r else 0) (Finset.mem_univ fm)]
      congr 1
      · simp [fm]
      · refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hne : r.1 ≠ m := fun h ↦ (Finset.mem_erase.mp hr).1 (Fin.ext h)
        by_cases hmle : m ≤ r.1
        · have hm1 : m + 1 ≤ r.1 := by omega
          simp [hmle, hm1]
        · have hm1 : ¬ (m + 1 ≤ r.1) := by omega
          simp [hmle, hm1]
    have hadj : ∀ m (hm : m < k - 1),
        skewSingle (R := ℝ) ⟨m, by omega⟩ ⟨m + 1, by omega⟩ ∈ L ∧
          tailSum (m + 1) ∈ L := by
      intro m
      induction m with
      | zero =>
        intro hm
        have hs0 :
            skewSingle (R := ℝ) (⟨0, by omega⟩ : Fin k) ⟨1, hk2'⟩ ∈ L :=
          h01 hk2'
        refine ⟨hs0, ?_⟩
        rw [htail_step 0 hm]
        exact L.sub_mem (htail0 ▸ hsum) hs0
      | succ m ih =>
        intro hm1
        obtain ⟨hm_mem, htail_mem⟩ := ih (by omega)
        let fm1 : Fin (k - 1) := ⟨m + 1, hm1⟩
        have hbr1 :
            ⁅skewSingle (R := ℝ) (⟨m, by omega⟩ : Fin k) ⟨m + 1, by omega⟩,
              tailSum (m + 1)⁆ =
              skewSingle (R := ℝ) (⟨m, by omega⟩ : Fin k)
                ⟨m + 2, by omega⟩ := by
          dsimp only [tailSum]
          rw [lie_sum, Finset.sum_eq_single fm1]
          · simp only [fm1, le_refl, ↓reduceIte, s]
            exact lie_skewSingle_skewSingle_of_eq
              (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
          · intro r _ hne
            by_cases hr : m + 1 ≤ r.1
            · have hrgt : m + 1 < r.1 := lt_of_le_of_ne hr (fun h ↦ hne (Fin.ext h.symm))
              simp only [hr, ↓reduceIte, s]
              exact lie_skewSingle_skewSingle_of_disjoint
                (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)
                (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)
            · simp [hr]
          · intro hnot; exact (hnot (Finset.mem_univ fm1)).elim
        have hm02_mem :
            skewSingle (R := ℝ) ⟨m, by omega⟩ ⟨m + 2, by omega⟩ ∈ L := by
          rw [← hbr1]
          exact L.lie_mem hm_mem htail_mem
        have hbr2 :
            -⁅skewSingle (R := ℝ) (⟨m, by omega⟩ : Fin k) ⟨m + 1, by omega⟩,
                skewSingle (R := ℝ) (⟨m, by omega⟩ : Fin k)
                  ⟨m + 2, by omega⟩⁆ =
              skewSingle (R := ℝ) (⟨m + 1, by omega⟩ : Fin k)
                ⟨m + 2, by omega⟩ := by
          rw [← neg_lie, ← skewSingle_swap]
          exact lie_skewSingle_skewSingle_of_eq
            (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
        have hs_mem :
            skewSingle (R := ℝ) ⟨m + 1, by omega⟩ ⟨m + 2, by omega⟩ ∈ L := by
          rw [← hbr2]
          exact L.neg_mem (L.lie_mem hm_mem hm02_mem)
        refine ⟨hs_mem, ?_⟩
        rw [htail_step (m + 1) hm1]
        exact L.sub_mem htail_mem hs_mem
    have hpair : ∀ d : ℕ, ∀ a b : Fin k, a < b → b.1 - a.1 = d →
        skewSingle (R := ℝ) a b ∈ L := by
      intro d
      induction d using Nat.strong_induction_on with
      | _ d ih =>
        intro a b hab hdiff
        rcases eq_or_ne d 1 with rfl | hd1
        · have hab_lt : a.1 < b.1 := Fin.lt_def.mp hab
          have hb1 : b = ⟨a.1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hb1]
          exact (hadj a.1 (by omega)).1
        · have hd2 : 2 ≤ d := by omega
          let c : Fin k := ⟨a.1 + 1, by omega⟩
          have hac : a < c := by simp [c, Fin.lt_def]
          have hcb : c < b := by simp [c, Fin.lt_def]; omega
          have h1 := ih 1 (by omega) a c hac (by simp [c])
          have hlt : b.1 - c.1 < d := by dsimp [c]; omega
          have h2' := ih (b.1 - c.1) hlt c b hcb rfl
          have hbr :
              ⁅skewSingle (R := ℝ) a c,
                skewSingle (R := ℝ) c b⁆ =
                skewSingle (R := ℝ) a b :=
            lie_skewSingle_skewSingle_of_eq hac.ne hcb.ne
          rw [← hbr]
          exact L.lie_mem h1 h2'
    rw [eq_top_iff]
    intro A _
    have hdecomp : A = ∑ p : {p : Fin k × Fin k // p.1 < p.2},
        ((soBasis (R := ℝ) (n := Fin k) h2).repr A p) •
          skewSingle (R := ℝ) p.1.1 p.1.2 := by
      conv_lhs => rw [← (soBasis (R := ℝ) (n := Fin k) h2).sum_repr A]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [soBasis_apply]
    rw [hdecomp]
    exact L.sum_mem fun p _ ↦ L.smul_mem _ (hpair (p.1.2.1 - p.1.1.1) p.1.1 p.1.2 p.2 rfl)

/-- For every `k : ℕ` and every `n ≥ 2`, `soMatrixGenerators k n` generates the whole orthogonal
Lie algebra `LieAlgebra.Orthogonal.so (Fin k) ℝ`. -/
theorem lieSpan_soMatrixGenerators_eq_top {k n : ℕ} (hn : 2 ≤ n) :
    LieSubalgebra.lieSpan ℝ (LieAlgebra.Orthogonal.so (Fin k) ℝ)
      (Set.range (soMatrixGenerators k n)) = ⊤ := by
  refine lieSpan_so_of_skewSingle01_and_sum _ (fun hk ↦ ?_) ?_
  · have hmem : soMatrixGenerators k n ⟨0, by omega⟩ ∈
        LieSubalgebra.lieSpan ℝ (LieAlgebra.Orthogonal.so (Fin k) ℝ)
          (Set.range (soMatrixGenerators k n)) :=
      LieSubalgebra.subset_lieSpan (Set.mem_range_self _)
    simpa [soMatrixGenerators, hk] using hmem
  · have hmem : soMatrixGenerators k n ⟨1, by omega⟩ ∈
        LieSubalgebra.lieSpan ℝ (LieAlgebra.Orthogonal.so (Fin k) ℝ)
          (Set.range (soMatrixGenerators k n)) :=
      LieSubalgebra.subset_lieSpan (Set.mem_range_self _)
    simpa [soMatrixGenerators] using hmem

section UnitaryGenerators

attribute [local instance 100] LieRing.ofAssociativeRing

private def soToU (k : ℕ) :
    LieAlgebra.Orthogonal.so (Fin k) ℝ →ₗ⁅ℝ⁆ LieAlgebra.Unitary.u (Fin k) where
  toFun A := ⟨A.1.map Complex.ofReal, by
    rw [LieAlgebra.Unitary.mem_u]
    ext i j
    have hA : A.1 j i = -A.1 i j := by
      have h := congrFun (congrFun ((LieAlgebra.Orthogonal.mem_so (Fin k) ℝ A.1).mp A.2) i) j
      simpa [Matrix.transpose_apply] using h
    simp [Matrix.conjTranspose_apply, Matrix.map_apply, hA]⟩
  map_add' A B := by apply Subtype.ext; ext i j; simp
  map_smul' r A := by apply Subtype.ext; ext i j; simp [Complex.real_smul]
  map_lie' {A B} := by
    apply Subtype.ext
    ext i j
    change ((A.1 * B.1 - B.1 * A.1).map Complex.ofReal) i j =
      ((A.1.map Complex.ofReal * B.1.map Complex.ofReal) -
        (B.1.map Complex.ofReal * A.1.map Complex.ofReal)) i j
    simp [Matrix.mul_apply]

private theorem soToU_skewSingle {k : ℕ} (a b : Fin k) :
    ((soToU k (skewSingle (R := ℝ) a b) : LieAlgebra.Unitary.u (Fin k)) :
        Matrix (Fin k) (Fin k) ℂ) =
      Matrix.single a b (1 : ℂ) - Matrix.single b a (1 : ℂ) := by
  ext i j
  simp only [soToU, LieHom.coe_mk, Matrix.map_apply, skewSingle_apply,
    Matrix.sub_apply, Matrix.single_apply, eq_comm, Complex.ofReal_sub]
  split_ifs <;> simp

private theorem soToU_apply {k : ℕ} (A : LieAlgebra.Orthogonal.so (Fin k) ℝ) (i j : Fin k) :
    ((soToU k A : Matrix (Fin k) (Fin k) ℂ)) i j = ((A.1 i j : ℝ) : ℂ) := rfl

private def diagI (k : ℕ) (a : Fin k) : LieAlgebra.Unitary.u (Fin k) :=
  ⟨Matrix.single a a Complex.I, by
    rw [LieAlgebra.Unitary.mem_u, Matrix.conjTranspose_single, Complex.star_def, Complex.conj_I,
      ← Matrix.single_neg]⟩

private theorem coe_diagI (k : ℕ) (a : Fin k) :
    ((diagI k a : LieAlgebra.Unitary.u (Fin k)) : Matrix (Fin k) (Fin k) ℂ) =
      Matrix.single a a Complex.I := rfl

private def symI (k : ℕ) (a b : Fin k) : LieAlgebra.Unitary.u (Fin k) :=
  ⟨Matrix.single a b Complex.I + Matrix.single b a Complex.I, by
    rw [LieAlgebra.Unitary.mem_u, Matrix.conjTranspose_add, Matrix.conjTranspose_single,
      Matrix.conjTranspose_single, Complex.star_def, Complex.conj_I, neg_add]
    simp only [← Matrix.single_neg]
    rw [add_comm]⟩

private theorem coe_symI (k : ℕ) (a b : Fin k) :
    ((symI k a b : LieAlgebra.Unitary.u (Fin k)) : Matrix (Fin k) (Fin k) ℂ) =
      Matrix.single a b Complex.I + Matrix.single b a Complex.I := rfl

private theorem lie_diagI_soToU_zero {k : ℕ} {a c d : Fin k}
    (hac : a ≠ c) (had : a ≠ d) :
    ⁅diagI k a, soToU k (skewSingle c d)⁆ = 0 := by
  apply Subtype.ext
  rw [LieSubalgebra.coe_bracket, coe_diagI, soToU_skewSingle, ZeroMemClass.coe_zero,
    lie_sub, Matrix.lie_single_single, Matrix.lie_single_single]
  simp [hac, hac.symm, had, had.symm]

private theorem lie_diagI_soToU_left {k : ℕ} {a b : Fin k} (hab : a ≠ b) :
    ⁅diagI k a, soToU k (skewSingle a b)⁆ = symI k a b := by
  apply Subtype.ext
  rw [LieSubalgebra.coe_bracket, coe_diagI, soToU_skewSingle, coe_symI,
    lie_sub, Matrix.lie_single_single, Matrix.lie_single_single]
  simp [hab, hab.symm]

private theorem lie_diagI_symI_left {k : ℕ} {a b : Fin k} (hab : a ≠ b) :
    ⁅diagI k a, symI k a b⁆ = -soToU k (skewSingle a b) := by
  apply Subtype.ext
  rw [LieSubalgebra.coe_bracket, coe_diagI, coe_symI, NegMemClass.coe_neg, soToU_skewSingle,
    lie_add, Matrix.lie_single_single, Matrix.lie_single_single]
  ext i j
  simp [hab, hab.symm, Matrix.single_apply]
  split_ifs <;> ring

private theorem lie_soToU_symI {k : ℕ} {a b : Fin k} (hab : a ≠ b) :
    ⁅soToU k (skewSingle a b), symI k a b⁆ =
      (2 : ℝ) • (diagI k a - diagI k b) := by
  apply Subtype.ext
  rw [LieSubalgebra.coe_bracket, soToU_skewSingle, coe_symI, SetLike.val_smul,
    AddSubgroupClass.coe_sub, coe_diagI, coe_diagI, sub_lie, lie_add, lie_add,
    Matrix.lie_single_single, Matrix.lie_single_single, Matrix.lie_single_single,
    Matrix.lie_single_single]
  ext i j
  simp [hab, hab.symm, Matrix.single_apply, Complex.real_smul]
  split_ifs <;> ring

private theorem u_decomp {k : ℕ} (A : LieAlgebra.Unitary.u (Fin k)) :
    A = (∑ a : Fin k, (A.1 a a).im • diagI k a) +
      ∑ p : {p : Fin k × Fin k // p.1 < p.2},
        ((A.1 p.1.1 p.1.2).re • soToU k (skewSingle p.1.1 p.1.2) +
          (A.1 p.1.1 p.1.2).im • symI k p.1.1 p.1.2) := by
  apply Subtype.ext
  ext i j
  rw [AddMemClass.coe_add, Matrix.add_apply,
    show ((∑ a : Fin k, (A.1 a a).im • diagI k a : LieAlgebra.Unitary.u (Fin k)) :
        Matrix (Fin k) (Fin k) ℂ) =
      ∑ a : Fin k, (((A.1 a a).im • diagI k a : LieAlgebra.Unitary.u (Fin k)) :
        Matrix (Fin k) (Fin k) ℂ) from
      map_sum (LieAlgebra.Unitary.u (Fin k)).incl _ _,
    show ((∑ p : {p : Fin k × Fin k // p.1 < p.2},
        ((A.1 p.1.1 p.1.2).re • soToU k (skewSingle p.1.1 p.1.2) +
          (A.1 p.1.1 p.1.2).im • symI k p.1.1 p.1.2) : LieAlgebra.Unitary.u (Fin k)) :
        Matrix (Fin k) (Fin k) ℂ) =
      ∑ p : {p : Fin k × Fin k // p.1 < p.2},
        (((A.1 p.1.1 p.1.2).re • soToU k (skewSingle p.1.1 p.1.2) +
          (A.1 p.1.1 p.1.2).im • symI k p.1.1 p.1.2 : LieAlgebra.Unitary.u (Fin k)) :
          Matrix (Fin k) (Fin k) ℂ) from
      map_sum (LieAlgebra.Unitary.u (Fin k)).incl _ _]
  simp only [AddMemClass.coe_add, SetLike.val_smul, Matrix.add_apply, Matrix.sum_apply,
    Matrix.smul_apply, Complex.real_smul]
  have hdiag :
      (∑ a : Fin k, ↑(A.1 a a).im * (diagI k a : Matrix (Fin k) (Fin k) ℂ) i j) =
        if i = j then ((A.1 i i).im : ℂ) * Complex.I else 0 := by
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single i]
      · simp [coe_diagI]
      · intro a _ ha; simp [coe_diagI, ha]
      · intro hnot; exact (hnot (Finset.mem_univ i)).elim
    · simp only [hij, ↓reduceIte]
      rw [Finset.sum_eq_zero]
      intro a _
      have : ¬ (a = i ∧ a = j) := fun ⟨h1, h2⟩ ↦ hij (h1.symm.trans h2)
      simp [coe_diagI, this]
  have hoff :
      (∑ p : {p : Fin k × Fin k // p.1 < p.2},
        (↑(A.1 p.1.1 p.1.2).re *
            (soToU k (skewSingle p.1.1 p.1.2) :
              Matrix (Fin k) (Fin k) ℂ) i j +
          ↑(A.1 p.1.1 p.1.2).im * (symI k p.1.1 p.1.2 : Matrix (Fin k) (Fin k) ℂ) i j)) =
        if i = j then 0 else A.1 i j := by
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp only [hij.ne, ↓reduceIte]
      rw [Finset.sum_eq_single ⟨(i, j), hij⟩]
      · have hnot : ¬ (j = i ∧ i = j) := fun ⟨h, _⟩ ↦ hij.ne h.symm
        simp only [soToU_skewSingle, coe_symI, Matrix.sub_apply, Matrix.add_apply,
          Matrix.single_apply, hnot, ite_false, ite_true, and_self, sub_zero, mul_one, add_zero]
        exact Complex.re_add_im (A.1 i j)
      · intro p _ hp
        have h1 : ¬ (p.1.1 = i ∧ p.1.2 = j) :=
          fun ⟨h1, h2⟩ ↦ hp (Subtype.ext (Prod.ext h1 h2))
        have h2 : ¬ (p.1.2 = i ∧ p.1.1 = j) := fun ⟨h1, h2⟩ ↦ lt_asymm hij (h1 ▸ h2 ▸ p.2)
        simp [soToU_skewSingle, coe_symI, h1, h2]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    · simp only [↓reduceIte]
      rw [Finset.sum_eq_zero]
      intro p _
      have h1 : ¬ (p.1.1 = i ∧ p.1.2 = i) := fun ⟨h1, h2⟩ ↦ p.2.ne (h1.trans h2.symm)
      have h2 : ¬ (p.1.2 = i ∧ p.1.1 = i) := fun ⟨h1, h2⟩ ↦ p.2.ne (h2.trans h1.symm)
      simp [soToU_skewSingle, coe_symI, h1, h2]
    · simp only [hji.ne', ↓reduceIte]
      rw [Finset.sum_eq_single ⟨(j, i), hji⟩]
      · have hnot : ¬ (j = i ∧ i = j) := fun ⟨h, _⟩ ↦ hji.ne h
        have hskew : A.1 i j = -star (A.1 j i) := by
          have h := LieAlgebra.Unitary.mem_u_iff_entry.mp A.2 i j
          rw [h, neg_neg]
        simp only [soToU_skewSingle, coe_symI, Matrix.sub_apply, Matrix.add_apply,
          Matrix.single_apply, hnot, ite_false, ite_true, and_self, zero_sub, zero_add]
        rw [hskew, Complex.star_def]
        apply Complex.ext <;> simp
      · intro p _ hp
        have h1 : ¬ (p.1.1 = i ∧ p.1.2 = j) := fun ⟨h1, h2⟩ ↦ lt_asymm hji (h1 ▸ h2 ▸ p.2)
        have h2 : ¬ (p.1.2 = i ∧ p.1.1 = j) :=
          fun ⟨h1, h2⟩ ↦ hp (Subtype.ext (Prod.ext h2 h1))
        simp [soToU_skewSingle, coe_symI, h1, h2]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  rw [hdiag, hoff]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, add_zero]
    exact Complex.ext (by simp [LieAlgebra.Unitary.diag_re_eq_zero_of_mem_u A.2 i]) (by simp)
  · simp only [hij, ↓reduceIte, zero_add]

end UnitaryGenerators

/-- Canonical $2$-generator family in `LieAlgebra.Unitary.u (Fin k)`:
for `k ≥ 1`, `0 ↦ i E₀₀` and `1 ↦ ∑_{r=0}^{k-2} (E_{r,r+1} - E_{r+1,r})`, and `0` elsewhere. -/
def unitaryMatrixGenerators (k n : ℕ) : Fin n → LieAlgebra.Unitary.u (Fin k)
  | ⟨0, _⟩ => if h : 0 < k then diagI k ⟨0, h⟩ else 0
  | ⟨1, _⟩ => soToU k (soMatrixGenerators k 2 ⟨1, by decide⟩)
  | ⟨_ + 2, _⟩ => 0

/-- For every `k : ℕ` and every `n ≥ 2`, `unitaryMatrixGenerators k n` generates the whole
unitary Lie algebra `LieAlgebra.Unitary.u (Fin k)`. -/
theorem lieSpan_unitaryMatrixGenerators_eq_top {k n : ℕ} (hn : 2 ≤ n) :
    LieSubalgebra.lieSpan ℝ (LieAlgebra.Unitary.u (Fin k))
      (Set.range (unitaryMatrixGenerators k n)) = ⊤ := by
  let L := LieSubalgebra.lieSpan ℝ (LieAlgebra.Unitary.u (Fin k))
    (Set.range (unitaryMatrixGenerators k n))
  rcases Nat.lt_trichotomy k 1 with hk0 | hk1 | hk2
  · have : k = 0 := by omega
    subst this
    rw [eq_top_iff]
    intro A _
    have hA : A = 0 := Subtype.ext (Matrix.ext fun i ↦ i.elim0)
    rw [hA]
    exact L.zero_mem
  · subst hk1
    have hd0 : diagI 1 0 ∈ L := by
      have hmem : unitaryMatrixGenerators 1 n ⟨0, by omega⟩ ∈ L :=
        LieSubalgebra.subset_lieSpan (Set.mem_range_self _)
      simpa [L, unitaryMatrixGenerators] using hmem
    rw [eq_top_iff]
    intro A _
    have hA := u_decomp A
    have hempty : IsEmpty {p : Fin 1 × Fin 1 // p.1 < p.2} :=
      ⟨fun p ↦ by have := p.2; omega⟩
    rw [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Finset.sum_eq_zero (fun p _ ↦ (hempty.false p).elim), add_zero] at hA
    rw [hA]
    exact L.smul_mem _ hd0
  · have hk2' : 2 ≤ k := hk2
    have hk0 : 0 < k := by omega
    have hd0 : diagI k ⟨0, hk0⟩ ∈ L := by
      have hmem : unitaryMatrixGenerators k n ⟨0, by omega⟩ ∈ L :=
        LieSubalgebra.subset_lieSpan (Set.mem_range_self _)
      simpa [L, unitaryMatrixGenerators, hk0] using hmem
    have hsum_so : (∑ r : Fin (k - 1),
        soToU k (skewSingle (R := ℝ) ⟨r.1, by omega⟩ ⟨r.1 + 1, by omega⟩)) ∈
        L := by
      have hmem : unitaryMatrixGenerators k n ⟨1, by omega⟩ ∈ L :=
        LieSubalgebra.subset_lieSpan (Set.mem_range_self _)
      simpa [L, unitaryMatrixGenerators, soMatrixGenerators, map_sum] using hmem
    have hsym01 : symI k ⟨0, hk0⟩ ⟨1, hk2'⟩ ∈ L := by
      have hbr :
          ⁅diagI k ⟨0, hk0⟩, ∑ r : Fin (k - 1),
              soToU k
                (skewSingle (R := ℝ) ⟨r.1, by omega⟩ ⟨r.1 + 1, by omega⟩)⁆ =
            symI k ⟨0, hk0⟩ ⟨1, hk2'⟩ := by
        rw [lie_sum, Finset.sum_eq_single (⟨0, by omega⟩ : Fin (k - 1))]
        · exact lie_diagI_soToU_left (by simp [Fin.ext_iff])
        · intro r _ hr
          have hr1 : 1 ≤ r.1 := Nat.pos_of_ne_zero (fun h ↦ hr (Fin.ext h))
          exact lie_diagI_soToU_zero (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff])
        · intro hnot; exact (hnot (Finset.mem_univ (⟨0, by omega⟩ : Fin (k - 1)))).elim
      rw [← hbr]
      exact L.lie_mem hd0 hsum_so
    have h01_so : soToU k (skewSingle (R := ℝ) ⟨0, hk0⟩ ⟨1, hk2'⟩) ∈ L := by
      have hbr := lie_diagI_symI_left (k := k) (a := ⟨0, hk0⟩) (b := ⟨1, hk2'⟩)
        (by simp [Fin.ext_iff])
      rw [← neg_neg (soToU k _), ← hbr]
      exact L.neg_mem (L.lie_mem hd0 hsym01)
    have hso_top : L.comap (soToU k) = ⊤ := by
      refine lieSpan_so_of_skewSingle01_and_sum (L.comap (soToU k)) (fun hk ↦ ?_) ?_
      · simpa [LieSubalgebra.mem_comap] using h01_so
      · simpa [LieSubalgebra.mem_comap, map_sum] using hsum_so
    have hskew_mem : ∀ a b : Fin k, soToU k (skewSingle (R := ℝ) a b) ∈ L :=
      fun a b ↦ (by
        have h : skewSingle (R := ℝ) a b ∈ L.comap (soToU k) :=
          hso_top ▸ trivial
        exact h : soToU k (skewSingle (R := ℝ) a b) ∈ L)
    have hsym0 : ∀ b : Fin k, (⟨0, hk0⟩ : Fin k) < b → symI k ⟨0, hk0⟩ b ∈ L := fun b hb ↦ by
      have hbr := lie_diagI_soToU_left (k := k) (a := ⟨0, hk0⟩) (b := b) hb.ne
      rw [← hbr]
      exact L.lie_mem hd0 (hskew_mem ⟨0, hk0⟩ b)
    have hdiag : ∀ b : Fin k, diagI k b ∈ L := fun b ↦ by
      rcases eq_or_lt_of_le (show (⟨0, hk0⟩ : Fin k) ≤ b from Nat.zero_le b.1) with hb0 | hbpos
      · rw [← hb0]
        exact hd0
      · have hbr := lie_soToU_symI (k := k) (a := ⟨0, hk0⟩) (b := b) hbpos.ne
        have h2diff : (2 : ℝ) • (diagI k ⟨0, hk0⟩ - diagI k b) ∈ L := by
          rw [← hbr]
          exact L.lie_mem (hskew_mem ⟨0, hk0⟩ b) (hsym0 b hbpos)
        have hdiff : diagI k ⟨0, hk0⟩ - diagI k b ∈ L := by
          have hs := L.smul_mem (2⁻¹ : ℝ) h2diff
          simpa [smul_smul] using hs
        have heq : diagI k b = diagI k ⟨0, hk0⟩ - (diagI k ⟨0, hk0⟩ - diagI k b) := by abel
        rw [heq]
        exact L.sub_mem hd0 hdiff
    have hsym : ∀ a b : Fin k, a < b → symI k a b ∈ L := fun a b hab ↦ by
      rw [← lie_diagI_soToU_left hab.ne]
      exact L.lie_mem (hdiag a) (hskew_mem a b)
    rw [eq_top_iff]
    intro A _
    rw [u_decomp A]
    refine L.add_mem (L.sum_mem fun a _ ↦ L.smul_mem _ (hdiag a)) ?_
    refine L.sum_mem fun p _ ↦ L.add_mem ?_ ?_
    · exact L.smul_mem _ (hskew_mem p.1.1 p.1.2)
    · exact L.smul_mem _ (hsym p.1.1 p.1.2 p.2)

private theorem lift_comp_lieEquiv {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra ℝ L₁]
    [LieRing L₂] [LieAlgebra ℝ L₂] (e : L₁ ≃ₗ⁅ℝ⁆ L₂) {n : ℕ} (f : Fin n → L₁)
    (z : frLie n) :
    e (FreeLieAlgebra.lift ℝ f z) = FreeLieAlgebra.lift ℝ (fun j ↦ e (f j)) z := by
  have hz :
      z ∈ LieSubalgebra.lieSpan ℝ (frLie n) (Set.range (FreeLieAlgebra.of ℝ)) := by
    rw [TauCeti.FreeLieAlgebra.lieSpan_range_of_eq_top]; trivial
  induction hz using LieSubalgebra.lieSpan_induction with
  | mem w hw =>
    obtain ⟨j, rfl⟩ := hw
    simp [FreeLieAlgebra.lift_of_apply]
  | zero => simp
  | add x y _ _ hx hy => simp [map_add, hx, hy]
  | smul r x _ hx => simp [map_smul, hx]
  | lie x y _ _ hx hy => simp [LieEquiv.map_lie, hx, hy]

private theorem lieSpan_lieEquiv_eq_top {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra ℝ L₁]
    [LieRing L₂] [LieAlgebra ℝ L₂] (e : L₁ ≃ₗ⁅ℝ⁆ L₂) {n : ℕ} {f : Fin n → L₁}
    (hf : LieSubalgebra.lieSpan ℝ L₁ (Set.range f) = ⊤) :
    LieSubalgebra.lieSpan ℝ L₂ (Set.range fun j ↦ e (f j)) = ⊤ := by
  let S := (LieSubalgebra.lieSpan ℝ L₂ (Set.range fun j ↦ e (f j))).comap e.toLieHom
  have hS : LieSubalgebra.lieSpan ℝ L₁ (Set.range f) ≤ S := by
    rw [LieSubalgebra.lieSpan_le]
    rintro _ ⟨j, rfl⟩
    exact LieSubalgebra.subset_lieSpan (Set.mem_range_self j)
  rw [hf, top_le_iff] at hS
  rw [eq_top_iff]
  intro y _
  have hy : e.symm y ∈ S := hS ▸ trivial
  simpa [S, LieSubalgebra.mem_comap] using hy

private def cmhOfEquiv {A B : Type*} [Group A] [Group B] [TopologicalSpace A] [TopologicalSpace B]
    (e : A ≃ₜ* B) : A →ₜ* B :=
  ⟨e.toMulEquiv.toMonoidHom, e.continuous⟩

/-! ### Classical Special Orthogonal Witnesses: $\mathrm{SO}(k)$ ($k \in \mathbb{N}$, $n \ge 2$) -/

section SpecialOrthogonalDefault

private abbrev soRange (k : ℕ) : Subgroup (Matrix.GeneralLinearGroup (Fin k) ℝ) :=
  MonoidHom.range (QuadraticMap.specialOrthogonalToGeneralLinear
    (show QuadraticForm ℝ (Fin k → ℝ) from TauCeti.realCliffordForm k 0))

private def soEquivRangeDefault (k : ℕ) :
    Matrix.specialOrthogonalGroup (Fin k) ℝ ≃ₜ* soRange k :=
  (TauCeti.QuadraticMap.matrixSpecialOrthogonalContinuousMulEquivRealCliffordForm k).trans
    (TauCeti.CliffordAlgebra.realCliffordSpecialOrthogonalContinuousMulEquivRange k)

private theorem soEquivRangeDefault_coe (k : ℕ) (A : Matrix.specialOrthogonalGroup (Fin k) ℝ) :
    ((soEquivRangeDefault k A : Matrix.GeneralLinearGroup (Fin k) ℝ) :
        Matrix (Fin k) (Fin k) ℝ) =
      (A : Matrix (Fin k) (Fin k) ℝ) := by
  dsimp only [soEquivRangeDefault, ContinuousMulEquiv.trans_apply]
  rw [TauCeti.CliffordAlgebra.realCliffordSpecialOrthogonalContinuousMulEquivRange_apply]
  rw [QuadraticMap.coe_specialOrthogonalToGeneralLinear]
  apply Matrix.toLin'.injective
  refine LinearMap.ext fun x ↦ ?_
  rw [Matrix.toLin'_toMatrix']
  exact TauCeti.QuadraticMap.matrixSpecialOrthogonalContinuousMulEquivRealCliffordForm_apply k A x

private theorem soEquivRangeDefault_symm_coe (k : ℕ) (g : soRange k) :
    (((soEquivRangeDefault k).symm g : Matrix.specialOrthogonalGroup (Fin k) ℝ) :
        Matrix (Fin k) (Fin k) ℝ) =
      ((g.1 : Matrix.GeneralLinearGroup (Fin k) ℝ) : Matrix (Fin k) (Fin k) ℝ) := by
  have h := soEquivRangeDefault_coe k ((soEquivRangeDefault k).symm g)
  simpa only [ContinuousMulEquiv.apply_symm_apply] using h.symm

private theorem connectedSpace_soRange_default (k : ℕ) : ConnectedSpace (soRange k) := by
  let _ : PathConnectedSpace (Matrix.specialOrthogonalGroup (Fin k) ℝ) :=
    TauCeti.Matrix.instPathConnectedSpaceSpecialOrthogonalGroup
  exact (soEquivRangeDefault k).toHomeomorph.surjective.connectedSpace
    (soEquivRangeDefault k).continuous

private def soEquivRangeOfTop (k : ℕ) [t : TopologicalSpace (Matrix (Fin k) (Fin k) ℝ)]
    (ht : t = Pi.topologicalSpace) :
    Matrix.specialOrthogonalGroup (Fin k) ℝ ≃ₜ* soRange k := by
  subst ht
  exact soEquivRangeDefault k

private theorem soEquivRangeOfTop_coe (k : ℕ) [t : TopologicalSpace (Matrix (Fin k) (Fin k) ℝ)]
    (ht : t = Pi.topologicalSpace) (A : Matrix.specialOrthogonalGroup (Fin k) ℝ) :
    (((soEquivRangeOfTop k ht) A : Matrix.GeneralLinearGroup (Fin k) ℝ) :
        Matrix (Fin k) (Fin k) ℝ) =
      (A : Matrix (Fin k) (Fin k) ℝ) := by
  subst ht
  exact soEquivRangeDefault_coe k A

private theorem soEquivRangeOfTop_symm_coe (k : ℕ)
    [t : TopologicalSpace (Matrix (Fin k) (Fin k) ℝ)] (ht : t = Pi.topologicalSpace)
    (g : soRange k) :
    (((soEquivRangeOfTop k ht).symm g : Matrix.specialOrthogonalGroup (Fin k) ℝ) :
        Matrix (Fin k) (Fin k) ℝ) =
      ((g.1 : Matrix.GeneralLinearGroup (Fin k) ℝ) : Matrix (Fin k) (Fin k) ℝ) := by
  subst ht
  exact soEquivRangeDefault_symm_coe k g

private theorem connectedSpace_soRange_of_top (k : ℕ)
    [t : TopologicalSpace (Matrix (Fin k) (Fin k) ℝ)] (ht : t = Pi.topologicalSpace) :
    ConnectedSpace (soRange k) := by
  subst ht
  exact connectedSpace_soRange_default k

private theorem soWitnessInfty_of_top {k n : ℕ}
    (t : TopologicalSpace (Matrix (Fin k) (Fin k) ℝ)) (ht : t = Pi.topologicalSpace)
    (hr : @IsTopologicalRing (Matrix (Fin k) (Fin k) ℝ) t _)
    (h : let _ : TopologicalSpace (Matrix (Fin k) (Fin k) ℝ) := t
      let _ : IsTopologicalRing (Matrix (Fin k) (Fin k) ℝ) := hr
      ∃! F : FrInfty n →ₜ* Matrix.specialOrthogonalGroup (Fin k) ℝ,
        (∀ z : frLie n,
          (F (expInfty n (frToInfty n z)) : Matrix (Fin k) (Fin k) ℝ) =
            NormedSpace.exp
              ((FreeLieAlgebra.lift ℝ (soMatrixGenerators k n) z :
                  LieAlgebra.Orthogonal.so (Fin k) ℝ) : Matrix (Fin k) (Fin k) ℝ)) ∧
        Function.Surjective F) :
    ∃! F : FrInfty n →ₜ* Matrix.specialOrthogonalGroup (Fin k) ℝ,
      (∀ z : frLie n,
        (F (expInfty n (frToInfty n z)) : Matrix (Fin k) (Fin k) ℝ) =
          NormedSpace.exp
            ((FreeLieAlgebra.lift ℝ (soMatrixGenerators k n) z :
                LieAlgebra.Orthogonal.so (Fin k) ℝ) : Matrix (Fin k) (Fin k) ℝ)) ∧
      Function.Surjective F := by
  subst ht
  exact h

private theorem soWitnessXi_of_top {k n : ℕ}
    (t : TopologicalSpace (Matrix (Fin k) (Fin k) ℝ)) (ht : t = Pi.topologicalSpace)
    (hr : @IsTopologicalRing (Matrix (Fin k) (Fin k) ℝ) t _)
    (h : let _ : TopologicalSpace (Matrix (Fin k) (Fin k) ℝ) := t
      let _ : IsTopologicalRing (Matrix (Fin k) (Fin k) ℝ) := hr
      ∃ (ξ : ℝ) (hξ : 0 < ξ) (F : FrXi n ξ hξ →ₜ* Matrix.specialOrthogonalGroup (Fin k) ℝ),
        (∀ z : frLie n,
          (F (expXi n ξ hξ (frToXi n ξ hξ z)) : Matrix (Fin k) (Fin k) ℝ) =
            NormedSpace.exp
              ((FreeLieAlgebra.lift ℝ (soMatrixGenerators k n) z :
                  LieAlgebra.Orthogonal.so (Fin k) ℝ) : Matrix (Fin k) (Fin k) ℝ)) ∧
        Function.Surjective F) :
    ∃ (ξ : ℝ) (hξ : 0 < ξ) (F : FrXi n ξ hξ →ₜ* Matrix.specialOrthogonalGroup (Fin k) ℝ),
      (∀ z : frLie n,
        (F (expXi n ξ hξ (frToXi n ξ hξ z)) : Matrix (Fin k) (Fin k) ℝ) =
          NormedSpace.exp
            ((FreeLieAlgebra.lift ℝ (soMatrixGenerators k n) z :
                LieAlgebra.Orthogonal.so (Fin k) ℝ) : Matrix (Fin k) (Fin k) ℝ)) ∧
      Function.Surjective F := by
  subst ht
  exact h

end SpecialOrthogonalDefault

section SpecialOrthogonalLinfty

open scoped Matrix.Norms.Operator

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] Matrix.linftyOpTopologicalSpace
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

private theorem linftyRealIsTopologicalRing (k : ℕ) :
    @IsTopologicalRing (Matrix (Fin k) (Fin k) ℝ)
      (Matrix.linftyOpTopologicalSpace (Fin k) (Fin k) ℝ) _ :=
  inferInstance

private noncomputable def soEquivRangeLinfty (k : ℕ) :
    Matrix.specialOrthogonalGroup (Fin k) ℝ ≃ₜ* soRange k :=
  soEquivRangeOfTop k (Matrix.linftyOpTopologicalSpace_eq (Fin k) (Fin k) ℝ)

private theorem soEquivRangeLinfty_coe (k : ℕ) (A : Matrix.specialOrthogonalGroup (Fin k) ℝ) :
    ((soEquivRangeLinfty k A : Matrix.GeneralLinearGroup (Fin k) ℝ) :
        Matrix (Fin k) (Fin k) ℝ) =
      (A : Matrix (Fin k) (Fin k) ℝ) :=
  soEquivRangeOfTop_coe k (Matrix.linftyOpTopologicalSpace_eq (Fin k) (Fin k) ℝ) A

private theorem soEquivRangeLinfty_symm_coe (k : ℕ) (g : soRange k) :
    (((soEquivRangeLinfty k).symm g : Matrix.specialOrthogonalGroup (Fin k) ℝ) :
        Matrix (Fin k) (Fin k) ℝ) =
      ((g.1 : Matrix.GeneralLinearGroup (Fin k) ℝ) : Matrix (Fin k) (Fin k) ℝ) :=
  soEquivRangeOfTop_symm_coe k (Matrix.linftyOpTopologicalSpace_eq (Fin k) (Fin k) ℝ) g

private theorem coe_lieExp_soRange (k : ℕ)
    (X : LeftInvariantDerivation _ (soRange k)) :
    (((lieExp X : soRange k).1 : Matrix.GeneralLinearGroup (Fin k) ℝ) :
        Matrix (Fin k) (Fin k) ℝ) =
      NormedSpace.exp
        ((TauCeti.CliffordAlgebra.realCliffordSpecialOrthogonalLieEquivSo k X :
            LieAlgebra.Orthogonal.so (Fin k) ℝ) : Matrix (Fin k) (Fin k) ℝ) := by
  have h := (TauCeti.CliffordAlgebra.realCliffordSpecialOrthogonalEmbeddedLieSubgroupData
    k).coe_lieExp_smul X 1
  simp only [one_smul] at h
  rw [TauCeti.Lie.EmbeddedLieSubgroupData.subtypeVal_apply] at h
  rw [← TauCeti.Lie.unitsLieAlgebraLieEquiv_apply,
    ← TauCeti.CliffordAlgebra.coe_realCliffordSpecialOrthogonalLieEquivSo_apply] at h
  exact h

private theorem theorem_2_10_specialOrthogonalGroup_linfty {k n : ℕ} (hn : 2 ≤ n) :
    ∃! F : FrInfty n →ₜ* Matrix.specialOrthogonalGroup (Fin k) ℝ,
      (∀ z : frLie n,
        (F (expInfty n (frToInfty n z)) : Matrix (Fin k) (Fin k) ℝ) =
          NormedSpace.exp
            ((FreeLieAlgebra.lift ℝ (soMatrixGenerators k n) z :
                LieAlgebra.Orthogonal.so (Fin k) ℝ) : Matrix (Fin k) (Fin k) ℝ)) ∧
      Function.Surjective F := by
  let _ : ConnectedSpace (soRange k) :=
    connectedSpace_soRange_of_top k (Matrix.linftyOpTopologicalSpace_eq (Fin k) (Fin k) ℝ)
  let e := TauCeti.CliffordAlgebra.realCliffordSpecialOrthogonalLieEquivSo k
  let X : Fin n → LeftInvariantDerivation _ (soRange k) :=
    fun j ↦ e.symm (soMatrixGenerators k n j)
  have hspan : LieSubalgebra.lieSpan ℝ (LeftInvariantDerivation _ (soRange k)) (Set.range X) = ⊤ :=
    lieSpan_lieEquiv_eq_top e.symm (lieSpan_soMatrixGenerators_eq_top hn)
  have h_lift : ∀ z : frLie n,
      (((lieExp (FreeLieAlgebra.lift ℝ X z) : soRange k).1 :
          Matrix.GeneralLinearGroup (Fin k) ℝ) : Matrix (Fin k) (Fin k) ℝ) =
        NormedSpace.exp
          ((FreeLieAlgebra.lift ℝ (soMatrixGenerators k n) z :
              LieAlgebra.Orthogonal.so (Fin k) ℝ) : Matrix (Fin k) (Fin k) ℝ) := fun z ↦ by
    rw [coe_lieExp_soRange k, lift_comp_lieEquiv e]
    congr 2
    simp only [X, LieEquiv.apply_symm_apply]
  obtain ⟨⟨F₀, hF₀, huniq⟩, hsurj⟩ := theorem_2_10 X
  let F : FrInfty n →ₜ* Matrix.specialOrthogonalGroup (Fin k) ℝ :=
    (cmhOfEquiv (soEquivRangeLinfty k).symm).comp F₀
  have hF : ∀ z : frLie n,
      (F (expInfty n (frToInfty n z)) : Matrix (Fin k) (Fin k) ℝ) =
        NormedSpace.exp
          ((FreeLieAlgebra.lift ℝ (soMatrixGenerators k n) z :
              LieAlgebra.Orthogonal.so (Fin k) ℝ) : Matrix (Fin k) (Fin k) ℝ) := fun z ↦ by
    change (((soEquivRangeLinfty k).symm (F₀ (expInfty n (frToInfty n z))) :
        Matrix.specialOrthogonalGroup (Fin k) ℝ) : Matrix (Fin k) (Fin k) ℝ) = _
    rw [soEquivRangeLinfty_symm_coe, hF₀ z, h_lift z]
  refine ⟨F, ⟨hF, (soEquivRangeLinfty k).symm.surjective.comp (hsurj hspan F₀ hF₀)⟩, ?_⟩
  rintro F' ⟨hF', _⟩
  let F₀' : FrInfty n →ₜ* soRange k := (cmhOfEquiv (soEquivRangeLinfty k)).comp F'
  have hF₀' : ∀ z : frLie n, F₀' (expInfty n (frToInfty n z)) =
      lieExp (FreeLieAlgebra.lift ℝ X z) := fun z ↦ by
    refine Subtype.ext (Units.ext ?_)
    have hl :
        ((soEquivRangeLinfty k (F' (expInfty n (frToInfty n z))) :
            Matrix.GeneralLinearGroup (Fin k) ℝ) : Matrix (Fin k) (Fin k) ℝ) =
          (((lieExp (FreeLieAlgebra.lift ℝ X z) : soRange k).1 :
            Matrix.GeneralLinearGroup (Fin k) ℝ) : Matrix (Fin k) (Fin k) ℝ) :=
      (soEquivRangeLinfty_coe k _).trans ((hF' z).trans (h_lift z).symm)
    exact hl
  have heq : F₀' = F₀ := huniq F₀' hF₀'
  ext g i j
  have hg := DFunLike.congr_fun heq g
  exact congrArg
    (fun M : Matrix.specialOrthogonalGroup (Fin k) ℝ ↦ (M : Matrix (Fin k) (Fin k) ℝ) i j)
    ((soEquivRangeLinfty k).symm_apply_apply (F' g) ▸ congrArg (soEquivRangeLinfty k).symm hg)

private theorem theorem_2_11_a_specialOrthogonalGroup_linfty {k n : ℕ} (hn : 2 ≤ n) :
    ∃ (ξ : ℝ) (hξ : 0 < ξ) (F : FrXi n ξ hξ →ₜ* Matrix.specialOrthogonalGroup (Fin k) ℝ),
      (∀ z : frLie n,
        (F (expXi n ξ hξ (frToXi n ξ hξ z)) : Matrix (Fin k) (Fin k) ℝ) =
          NormedSpace.exp
            ((FreeLieAlgebra.lift ℝ (soMatrixGenerators k n) z :
                LieAlgebra.Orthogonal.so (Fin k) ℝ) : Matrix (Fin k) (Fin k) ℝ)) ∧
      Function.Surjective F := by
  let _ : ConnectedSpace (soRange k) :=
    connectedSpace_soRange_of_top k (Matrix.linftyOpTopologicalSpace_eq (Fin k) (Fin k) ℝ)
  let e := TauCeti.CliffordAlgebra.realCliffordSpecialOrthogonalLieEquivSo k
  let X : Fin n → LeftInvariantDerivation _ (soRange k) :=
    fun j ↦ e.symm (soMatrixGenerators k n j)
  have hspan : LieSubalgebra.lieSpan ℝ (LeftInvariantDerivation _ (soRange k)) (Set.range X) = ⊤ :=
    lieSpan_lieEquiv_eq_top e.symm (lieSpan_soMatrixGenerators_eq_top hn)
  obtain ⟨ξ, hξ, F₀, hF₀, hsurj⟩ := theorem_2_11_a X
  let F : FrXi n ξ hξ →ₜ* Matrix.specialOrthogonalGroup (Fin k) ℝ :=
    (cmhOfEquiv (soEquivRangeLinfty k).symm).comp F₀
  refine ⟨ξ, hξ, F, fun z ↦ ?_, (soEquivRangeLinfty k).symm.surjective.comp (hsurj hspan)⟩
  change (((soEquivRangeLinfty k).symm (F₀ (expXi n ξ hξ (frToXi n ξ hξ z))) :
      Matrix.specialOrthogonalGroup (Fin k) ℝ) : Matrix (Fin k) (Fin k) ℝ) = _
  rw [soEquivRangeLinfty_symm_coe, hF₀ z, coe_lieExp_soRange k, lift_comp_lieEquiv e]
  congr 2
  simp only [X, LieEquiv.apply_symm_apply]

end SpecialOrthogonalLinfty

/-- **Remark (b) (`main.tex:1390-1392`), $\mathrm{SO}(k)$ over $\mathrm{Fr}_n^\infty$**:
for every `k : ℕ` and every `n ≥ 2`, `Matrix.specialOrthogonalGroup (Fin k) ℝ` is a continuous
homomorphic image of the contractible group `FrInfty n` via the canonical $2$-generator family
`soMatrixGenerators k n` of $\mathfrak{so}(k)$. -/
theorem theorem_2_10_specialOrthogonalGroup {k n : ℕ} (hn : 2 ≤ n) :
    ∃! F : FrInfty n →ₜ* Matrix.specialOrthogonalGroup (Fin k) ℝ,
      (∀ z : frLie n,
        (F (expInfty n (frToInfty n z)) : Matrix (Fin k) (Fin k) ℝ) =
          NormedSpace.exp
            ((FreeLieAlgebra.lift ℝ (soMatrixGenerators k n) z :
                LieAlgebra.Orthogonal.so (Fin k) ℝ) : Matrix (Fin k) (Fin k) ℝ)) ∧
      Function.Surjective F :=
  soWitnessInfty_of_top _ (Matrix.linftyOpTopologicalSpace_eq (Fin k) (Fin k) ℝ)
    (linftyRealIsTopologicalRing k) (theorem_2_10_specialOrthogonalGroup_linfty hn)

/-- **Remark (b) (`main.tex:1390-1392`), $\mathrm{SO}(k)$ over $\mathrm{Fr}_n^\xi$**:
for every `k : ℕ` and every `n ≥ 2`, there exists `ξ > 0` such that
`Matrix.specialOrthogonalGroup (Fin k) ℝ` is a continuous homomorphic image of `FrXi n ξ hξ`. -/
theorem theorem_2_11_a_specialOrthogonalGroup {k n : ℕ} (hn : 2 ≤ n) :
    ∃ (ξ : ℝ) (hξ : 0 < ξ) (F : FrXi n ξ hξ →ₜ* Matrix.specialOrthogonalGroup (Fin k) ℝ),
      (∀ z : frLie n,
        (F (expXi n ξ hξ (frToXi n ξ hξ z)) : Matrix (Fin k) (Fin k) ℝ) =
          NormedSpace.exp
            ((FreeLieAlgebra.lift ℝ (soMatrixGenerators k n) z :
                LieAlgebra.Orthogonal.so (Fin k) ℝ) : Matrix (Fin k) (Fin k) ℝ)) ∧
      Function.Surjective F :=
  soWitnessXi_of_top _ (Matrix.linftyOpTopologicalSpace_eq (Fin k) (Fin k) ℝ)
    (linftyRealIsTopologicalRing k) (theorem_2_11_a_specialOrthogonalGroup_linfty hn)

/-! ### Classical Unitary Witnesses: $\mathrm{U}(k)$ ($k \in \mathbb{N}$, $n \ge 2$) -/

section UnitaryDefault

private theorem pathConnectedSpace_unitary_of_top (k : ℕ)
    [t : TopologicalSpace (Matrix (Fin k) (Fin k) ℂ)] (ht : t = Pi.topologicalSpace) :
    PathConnectedSpace (Matrix.unitaryGroup (Fin k) ℂ) := by
  subst ht
  exact Matrix.UnitaryGroup.instPathConnectedSpace

private theorem unitaryWitnessInfty_of_top {k n : ℕ}
    (t : TopologicalSpace (Matrix (Fin k) (Fin k) ℂ)) (ht : t = Pi.topologicalSpace)
    (hr : @IsTopologicalRing (Matrix (Fin k) (Fin k) ℂ) t _)
    (h : let _ : TopologicalSpace (Matrix (Fin k) (Fin k) ℂ) := t
      let _ : IsTopologicalRing (Matrix (Fin k) (Fin k) ℂ) := hr
      ∃! F : FrInfty n →ₜ* Matrix.unitaryGroup (Fin k) ℂ,
        (∀ z : frLie n,
          (F (expInfty n (frToInfty n z)) : Matrix (Fin k) (Fin k) ℂ) =
            NormedSpace.exp
              ((FreeLieAlgebra.lift ℝ (unitaryMatrixGenerators k n) z :
                  LieAlgebra.Unitary.u (Fin k)) : Matrix (Fin k) (Fin k) ℂ)) ∧
        Function.Surjective F) :
    ∃! F : FrInfty n →ₜ* Matrix.unitaryGroup (Fin k) ℂ,
      (∀ z : frLie n,
        (F (expInfty n (frToInfty n z)) : Matrix (Fin k) (Fin k) ℂ) =
          NormedSpace.exp
            ((FreeLieAlgebra.lift ℝ (unitaryMatrixGenerators k n) z :
                LieAlgebra.Unitary.u (Fin k)) : Matrix (Fin k) (Fin k) ℂ)) ∧
      Function.Surjective F := by
  subst ht
  exact h

private theorem unitaryWitnessXi_of_top {k n : ℕ}
    (t : TopologicalSpace (Matrix (Fin k) (Fin k) ℂ)) (ht : t = Pi.topologicalSpace)
    (hr : @IsTopologicalRing (Matrix (Fin k) (Fin k) ℂ) t _)
    (h : let _ : TopologicalSpace (Matrix (Fin k) (Fin k) ℂ) := t
      let _ : IsTopologicalRing (Matrix (Fin k) (Fin k) ℂ) := hr
      ∃ (ξ : ℝ) (hξ : 0 < ξ) (F : FrXi n ξ hξ →ₜ* Matrix.unitaryGroup (Fin k) ℂ),
        (∀ z : frLie n,
          (F (expXi n ξ hξ (frToXi n ξ hξ z)) : Matrix (Fin k) (Fin k) ℂ) =
            NormedSpace.exp
              ((FreeLieAlgebra.lift ℝ (unitaryMatrixGenerators k n) z :
                  LieAlgebra.Unitary.u (Fin k)) : Matrix (Fin k) (Fin k) ℂ)) ∧
        Function.Surjective F) :
    ∃ (ξ : ℝ) (hξ : 0 < ξ) (F : FrXi n ξ hξ →ₜ* Matrix.unitaryGroup (Fin k) ℂ),
      (∀ z : frLie n,
        (F (expXi n ξ hξ (frToXi n ξ hξ z)) : Matrix (Fin k) (Fin k) ℂ) =
          NormedSpace.exp
            ((FreeLieAlgebra.lift ℝ (unitaryMatrixGenerators k n) z :
                LieAlgebra.Unitary.u (Fin k)) : Matrix (Fin k) (Fin k) ℂ)) ∧
      Function.Surjective F := by
  subst ht
  exact h

end UnitaryDefault

section UnitaryLinfty

open scoped Matrix.Norms.Operator

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar
  Matrix.linftyOpCompleteSpace TauCeti.normedAlgebraRatOfReal
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

private theorem linftyComplexIsTopologicalRing (k : ℕ) :
    @IsTopologicalRing (Matrix (Fin k) (Fin k) ℂ)
      (Matrix.linftyOpTopologicalSpace (Fin k) (Fin k) ℂ) _ :=
  inferInstance

private noncomputable def unitaryToUnitsMorph (k : ℕ) :
    ContMDiffMonoidMorphism
      (Unitary.model (Matrix (Fin k) (Fin k) ℂ))
      𝓘(ℝ, Matrix (Fin k) (Fin k) ℂ) ∞
      (Matrix.unitaryGroup (Fin k) ℂ) (Matrix (Fin k) (Fin k) ℂ)ˣ where
  toMonoidHom := Unitary.toUnits
  contMDiff_toFun := Unitary.contMDiff_toUnits

private theorem range_lieMap_unitaryToUnits (k : ℕ) :
    (_root_.lieMap (unitaryToUnitsMorph k)).range =
      TauCeti.Lie.lieSubalgebraOfSubgroup
        (I := 𝓘(ℝ, Matrix (Fin k) (Fin k) ℂ))
        (unitarySubgroup (Matrix (Fin k) (Fin k) ℂ)ˣ) := by
  let _ : FiniteDimensional ℝ
      (TauCeti.Lie.lieSubalgebraOfSubgroup
        (I := 𝓘(ℝ, Matrix (Fin k) (Fin k) ℂ))
        (unitarySubgroup (Matrix (Fin k) (Fin k) ℂ)ˣ)).toSubmodule :=
    inferInstanceAs (FiniteDimensional ℝ _)
  refine le_antisymm ?_ ?_
  · apply TauCeti.Lie.range_lieMap_le_lieSubalgebraOfSubgroup (unitaryToUnitsMorph k)
    rintro _ ⟨u, rfl⟩
    exact TauCeti.mem_unitary_units_iff.mpr u.property
  · apply TauCeti.Lie.lieSubalgebraOfSubgroup_le_iff.mpr
    intro X hX
    have hline : ∀ t : Multiplicative ℝ,
        oneParameterSubgroup X t ∈ unitarySubgroup (Matrix (Fin k) (Fin k) ℂ)ˣ := fun t ↦ by
      simpa only [← oneParameterSubgroup_apply, ofAdd_toAdd] using hX (Multiplicative.toAdd t)
    have heHom_cont :
        Continuous (unitarySubgroupUnitsEquiv (M := Matrix (Fin k) (Fin k) ℂ)) :=
      (TauCeti.unitarySubgroupUnitsHomeomorph (Matrix (Fin k) (Fin k) ℂ)).continuous.congr
        fun u ↦ TauCeti.unitarySubgroupUnitsHomeomorph_apply u
    let eHom :
        (unitarySubgroup (Matrix (Fin k) (Fin k) ℂ)ˣ) →ₜ* Matrix.unitaryGroup (Fin k) ℂ :=
      ⟨(unitarySubgroupUnitsEquiv (M := Matrix (Fin k) (Fin k) ℂ)).toMonoidHom, heHom_cont⟩
    let χ : ContinuousMonoidHom (Multiplicative ℝ) (Matrix.unitaryGroup (Fin k) ℂ) :=
      eHom.comp ⟨(oneParameterSubgroup X).toMonoidHom.codRestrict _ hline,
        (oneParameterSubgroup X).continuous.subtype_mk hline⟩
    obtain ⟨Y, hY⟩ := oneParameterSubgroup_surjective
      (I := Unitary.model (Matrix (Fin k) (Fin k) ℂ))
      (G := Matrix.unitaryGroup (Fin k) ℂ) χ
    refine ⟨Y, ?_⟩
    apply oneParameterSubgroup_injective (I := 𝓘(ℝ, Matrix (Fin k) (Fin k) ℂ))
      (G := (Matrix (Fin k) (Fin k) ℂ)ˣ)
    apply ContinuousMonoidHom.ext
    intro t
    apply Units.ext
    have h1 : (oneParameterSubgroup (_root_.lieMap (unitaryToUnitsMorph k) Y) t :
        (Matrix (Fin k) (Fin k) ℂ)ˣ) =
        unitaryToUnitsMorph k (oneParameterSubgroup Y t) := by
      simpa only [map_smul, ← oneParameterSubgroup_apply, ofAdd_toAdd] using
        (_root_.map_lieExp (unitaryToUnitsMorph k) (Multiplicative.toAdd t • Y)).symm
    have h2 : unitaryToUnitsMorph k (oneParameterSubgroup Y t) =
        oneParameterSubgroup X t := by
      have ht := DFunLike.congr_fun hY t
      apply Units.ext
      change ((oneParameterSubgroup Y t : Matrix.unitaryGroup (Fin k) ℂ) :
        Matrix (Fin k) (Fin k) ℂ) = ((oneParameterSubgroup X t : (Matrix (Fin k) (Fin k) ℂ)ˣ) :
          Matrix (Fin k) (Fin k) ℂ)
      rw [ht]
      exact unitarySubgroupUnitsEquiv_apply_coe _
    exact congrArg Units.val (h1.trans h2)

private noncomputable def unitaryLieEquiv (k : ℕ) :
    LeftInvariantDerivation (Unitary.model (Matrix (Fin k) (Fin k) ℂ))
        (Matrix.unitaryGroup (Fin k) ℂ) ≃ₗ⁅ℝ⁆
      LieAlgebra.Unitary.u (Fin k) :=
  let dU := _root_.lieMap (unitaryToUnitsMorph k)
  let hInj : Function.Injective dU :=
    ContMDiffMonoidMorphism.lieMap_injective_of_mfderiv_injective
      (unitaryToUnitsMorph k) (Unitary.isImmersion_toUnits.mfderiv_injective (by simp) 1)
  let e1 := (dU.equivRangeOfInjective hInj).trans
    (LieEquiv.ofEq dU.range
      (TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (Fin k) (Fin k) ℂ))
        (unitarySubgroup (Matrix (Fin k) (Fin k) ℂ)ˣ))
      (by rw [range_lieMap_unitaryToUnits k]))
  let e2 := LieEquiv.ofSubalgebras
    (TauCeti.Lie.lieSubalgebraOfSubgroup
      (I := 𝓘(ℝ, Matrix (Fin k) (Fin k) ℂ))
      (unitarySubgroup (Matrix (Fin k) (Fin k) ℂ)ˣ))
    (LieAlgebra.Unitary.u (Fin k))
    (TauCeti.Lie.unitsLieAlgebraLieEquiv (R := Matrix (Fin k) (Fin k) ℂ))
    (by
      ext A
      simp only [Submodule.mem_map_equiv, LieSubalgebra.mem_map_submodule]
      open TauCeti.Lie in
      exact (unitsLieAlgebraLieEquiv_symm_mem_lieSubalgebraOfSubgroup_iff_conjTranspose_eq_neg
        A).trans LieAlgebra.Unitary.mem_u.symm)
  e1.trans e2

private theorem coe_unitaryLieEquiv (k : ℕ)
    (X : LeftInvariantDerivation (Unitary.model (Matrix (Fin k) (Fin k) ℂ))
      (Matrix.unitaryGroup (Fin k) ℂ)) :
    ((unitaryLieEquiv k X : LieAlgebra.Unitary.u (Fin k)) : Matrix (Fin k) (Fin k) ℂ) =
      TauCeti.Lie.unitsLieAlgebraLieEquiv (_root_.lieMap (unitaryToUnitsMorph k) X) := by
  simp only [unitaryLieEquiv, LieEquiv.trans_apply, LieHom.equivRangeOfInjective_apply]
  rfl

private theorem coe_lieExp_unitary (k : ℕ)
    (X : LeftInvariantDerivation (Unitary.model (Matrix (Fin k) (Fin k) ℂ))
      (Matrix.unitaryGroup (Fin k) ℂ)) :
    ((lieExp (I := Unitary.model (Matrix (Fin k) (Fin k) ℂ)) X :
        Matrix.unitaryGroup (Fin k) ℂ) : Matrix (Fin k) (Fin k) ℂ) =
      NormedSpace.exp ((unitaryLieEquiv k X : LieAlgebra.Unitary.u (Fin k)) :
        Matrix (Fin k) (Fin k) ℂ) := by
  rw [coe_unitaryLieEquiv, TauCeti.Lie.unitsLieAlgebraLieEquiv_apply]
  have h1 : (unitaryToUnitsMorph k (lieExp X) : Matrix (Fin k) (Fin k) ℂ) =
      NormedSpace.exp (unitsLieAlgebraEquiv
        (_root_.lieMap (unitaryToUnitsMorph k) X)) := by
    rw [_root_.map_lieExp (unitaryToUnitsMorph k) X, lieExp_eq_expUnit,
      TauCeti.expUnit_coe (R := Matrix (Fin k) (Fin k) ℂ)]
  exact h1

private theorem theorem_2_10_unitaryGroup_linfty {k n : ℕ} (hn : 2 ≤ n) :
    ∃! F : FrInfty n →ₜ* Matrix.unitaryGroup (Fin k) ℂ,
      (∀ z : frLie n,
        (F (expInfty n (frToInfty n z)) : Matrix (Fin k) (Fin k) ℂ) =
          NormedSpace.exp
            ((FreeLieAlgebra.lift ℝ (unitaryMatrixGenerators k n) z :
                LieAlgebra.Unitary.u (Fin k)) : Matrix (Fin k) (Fin k) ℂ)) ∧
      Function.Surjective F := by
  let _ : PathConnectedSpace (Matrix.unitaryGroup (Fin k) ℂ) :=
    pathConnectedSpace_unitary_of_top k (Matrix.linftyOpTopologicalSpace_eq (Fin k) (Fin k) ℂ)
  let e := unitaryLieEquiv k
  let X : Fin n → LeftInvariantDerivation (Unitary.model (Matrix (Fin k) (Fin k) ℂ))
      (Matrix.unitaryGroup (Fin k) ℂ) :=
    fun j ↦ e.symm (unitaryMatrixGenerators k n j)
  have hspan : LieSubalgebra.lieSpan ℝ
      (LeftInvariantDerivation (Unitary.model (Matrix (Fin k) (Fin k) ℂ))
        (Matrix.unitaryGroup (Fin k) ℂ)) (Set.range X) = ⊤ :=
    lieSpan_lieEquiv_eq_top e.symm (lieSpan_unitaryMatrixGenerators_eq_top hn)
  have h_lift : ∀ z : frLie n,
      ((lieExp (I := Unitary.model (Matrix (Fin k) (Fin k) ℂ)) (FreeLieAlgebra.lift ℝ X z) :
          Matrix.unitaryGroup (Fin k) ℂ) : Matrix (Fin k) (Fin k) ℂ) =
        NormedSpace.exp
          ((FreeLieAlgebra.lift ℝ (unitaryMatrixGenerators k n) z :
              LieAlgebra.Unitary.u (Fin k)) : Matrix (Fin k) (Fin k) ℂ) := fun z ↦ by
    rw [coe_lieExp_unitary k, lift_comp_lieEquiv e]
    congr 2
    simp only [X, LieEquiv.apply_symm_apply]
  obtain ⟨⟨F, hF0, huniq⟩, hsurj⟩ := theorem_2_10 X
  have hF : ∀ z : frLie n,
      (F (expInfty n (frToInfty n z)) : Matrix (Fin k) (Fin k) ℂ) =
        NormedSpace.exp
          ((FreeLieAlgebra.lift ℝ (unitaryMatrixGenerators k n) z :
              LieAlgebra.Unitary.u (Fin k)) : Matrix (Fin k) (Fin k) ℂ) := fun z ↦ by
    rw [hF0 z, h_lift z]
  refine ⟨F, ⟨hF, hsurj hspan F hF0⟩, ?_⟩
  rintro F' ⟨hF', _⟩
  apply huniq
  intro z
  apply Subtype.ext
  rw [hF' z, h_lift z]

private theorem theorem_2_11_a_unitaryGroup_linfty {k n : ℕ} (hn : 2 ≤ n) :
    ∃ (ξ : ℝ) (hξ : 0 < ξ) (F : FrXi n ξ hξ →ₜ* Matrix.unitaryGroup (Fin k) ℂ),
      (∀ z : frLie n,
        (F (expXi n ξ hξ (frToXi n ξ hξ z)) : Matrix (Fin k) (Fin k) ℂ) =
          NormedSpace.exp
            ((FreeLieAlgebra.lift ℝ (unitaryMatrixGenerators k n) z :
                LieAlgebra.Unitary.u (Fin k)) : Matrix (Fin k) (Fin k) ℂ)) ∧
      Function.Surjective F := by
  let _ : PathConnectedSpace (Matrix.unitaryGroup (Fin k) ℂ) :=
    pathConnectedSpace_unitary_of_top k (Matrix.linftyOpTopologicalSpace_eq (Fin k) (Fin k) ℂ)
  let e := unitaryLieEquiv k
  let X : Fin n → LeftInvariantDerivation (Unitary.model (Matrix (Fin k) (Fin k) ℂ))
      (Matrix.unitaryGroup (Fin k) ℂ) :=
    fun j ↦ e.symm (unitaryMatrixGenerators k n j)
  have hspan : LieSubalgebra.lieSpan ℝ
      (LeftInvariantDerivation (Unitary.model (Matrix (Fin k) (Fin k) ℂ))
        (Matrix.unitaryGroup (Fin k) ℂ)) (Set.range X) = ⊤ :=
    lieSpan_lieEquiv_eq_top e.symm (lieSpan_unitaryMatrixGenerators_eq_top hn)
  obtain ⟨ξ, hξ, F, hF0, hsurj⟩ := theorem_2_11_a X
  refine ⟨ξ, hξ, F, fun z ↦ ?_, hsurj hspan⟩
  rw [hF0 z, coe_lieExp_unitary k, lift_comp_lieEquiv e]
  congr 2
  simp only [X, LieEquiv.apply_symm_apply]

end UnitaryLinfty

/-- **Remark (b) (`main.tex:1390-1392`), $\mathrm{U}(k)$ over $\mathrm{Fr}_n^\infty$**:
for every `k : ℕ` and every `n ≥ 2`, `Matrix.unitaryGroup (Fin k) ℂ` is a continuous
homomorphic image of the contractible group `FrInfty n` via the canonical $2$-generator family
`unitaryMatrixGenerators k n` of $\mathfrak{u}(k)$. -/
theorem theorem_2_10_unitaryGroup {k n : ℕ} (hn : 2 ≤ n) :
    ∃! F : FrInfty n →ₜ* Matrix.unitaryGroup (Fin k) ℂ,
      (∀ z : frLie n,
        (F (expInfty n (frToInfty n z)) : Matrix (Fin k) (Fin k) ℂ) =
          NormedSpace.exp
            ((FreeLieAlgebra.lift ℝ (unitaryMatrixGenerators k n) z :
                LieAlgebra.Unitary.u (Fin k)) : Matrix (Fin k) (Fin k) ℂ)) ∧
      Function.Surjective F :=
  unitaryWitnessInfty_of_top _ (Matrix.linftyOpTopologicalSpace_eq (Fin k) (Fin k) ℂ)
    (linftyComplexIsTopologicalRing k) (theorem_2_10_unitaryGroup_linfty hn)

/-- **Remark (b) (`main.tex:1390-1392`), $\mathrm{U}(k)$ over $\mathrm{Fr}_n^\xi$**:
for every `k : ℕ` and every `n ≥ 2`, there exists `ξ > 0` such that `Matrix.unitaryGroup (Fin k) ℂ`
is a continuous homomorphic image of `FrXi n ξ hξ`. -/
theorem theorem_2_11_a_unitaryGroup {k n : ℕ} (hn : 2 ≤ n) :
    ∃ (ξ : ℝ) (hξ : 0 < ξ) (F : FrXi n ξ hξ →ₜ* Matrix.unitaryGroup (Fin k) ℂ),
      (∀ z : frLie n,
        (F (expXi n ξ hξ (frToXi n ξ hξ z)) : Matrix (Fin k) (Fin k) ℂ) =
          NormedSpace.exp
            ((FreeLieAlgebra.lift ℝ (unitaryMatrixGenerators k n) z :
                LieAlgebra.Unitary.u (Fin k)) : Matrix (Fin k) (Fin k) ℂ)) ∧
      Function.Surjective F :=
  unitaryWitnessXi_of_top _ (Matrix.linftyOpTopologicalSpace_eq (Fin k) (Fin k) ℂ)
    (linftyComplexIsTopologicalRing k) (theorem_2_11_a_unitaryGroup_linfty hn)

end Papers.arxiv_2411_11184
