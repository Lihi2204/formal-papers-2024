module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Ashish Gupta and Sugata Mandal, "Linear Algebra and Galois Theory", arXiv:2405.18121,
   https://arxiv.org/abs/2405.18121. Original paper copyright (c) 2024 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Criteria for Linear Independence in a Cyclic Galois Extension

This module formalizes Subsection 1.4 (*Criteria for Linear Independence in a Cyclic Extension*) of
*Linear Algebra and Galois Theory* by Ashish Gupta and Sugata Mandal (`arXiv:2405.18121`).

## Main declarations

* `Matrix.cyclicGaloisMatrix`: the $k \times k$ matrix $S = (\sigma^{i}(b_j))_{0 \le i,j < k}$
  formed from a Galois automorphism $\sigma \in \mathrm{Gal}(L/K)$ and elements
  $b_0, \dots, b_{k-1} \in L$.
* `Algebra.linearIndependent_iff_det_cyclicGaloisMatrix_ne_zero`,
  `Algebra.not_linearIndependent_iff_det_cyclicGaloisMatrix_eq_zero`:
  for a cyclic Galois extension $L/K$ with $\mathrm{Gal}(L/K) = \langle \sigma \rangle$ and
  any family $b : \mathrm{Fin}\,k \to L$, the elements $b_0, \dots, b_{k-1}$ are linearly
  dependent over $K$ if and only if $\det S = 0$.
* `Algebra.cyclicGalois_linearIndependent_witness`,
  `Algebra.cyclicGalois_not_linearIndependent_witness`:
  concrete positive and negative examples over $\mathbb{F}_{27}/\mathbb{F}_3$.

## Source correspondence

* Subsection 1.4 (*Criteria for Linear Independence in a Cyclic Extension*, Theorem 1.4):
  `Matrix.cyclicGaloisMatrix`,
  `Algebra.not_linearIndependent_iff_det_cyclicGaloisMatrix_eq_zero`,
  `Algebra.linearIndependent_iff_det_cyclicGaloisMatrix_ne_zero`
  (all scoped under `namespace Papers.arxiv_2405_18121`).
-/

@[expose] public section

namespace Papers.arxiv_2405_18121

namespace Matrix

/-- The $k \times k$ matrix $S = (\sigma^{i}(b_j))_{0 \le i,j < k}$ associated to an automorphism
$\sigma \in \mathrm{Gal}(L/K)$ and a tuple $b : \mathrm{Fin}\,k \to L$. -/
def cyclicGaloisMatrix {K L : Type*} [CommSemiring K] [Semiring L] [Algebra K L] {k : ℕ}
    (σ : Gal(L/K)) (b : Fin k → L) : Matrix (Fin k) (Fin k) L :=
  Matrix.of fun i j ↦ (σ ^ (i : ℕ)) (b j)

/-- Entrywise evaluation of `Matrix.cyclicGaloisMatrix`. -/
@[simp, grind =]
theorem cyclicGaloisMatrix_apply {K L : Type*} [CommSemiring K] [Semiring L] [Algebra K L]
    {k : ℕ} (σ : Gal(L/K)) (b : Fin k → L) (i j : Fin k) :
    cyclicGaloisMatrix σ b i j = (σ ^ (i : ℕ)) (b j) :=
  rfl

end Matrix

namespace Algebra

section CyclicLinearIndependence

private lemma zpow_apply_eq_self_of_apply_eq_self {K L : Type*} [Field K] [Field L]
    [Algebra K L] {σ : Gal(L/K)} {y : L} (hy : σ y = y) (m : ℤ) : (σ ^ m) y = y := by
  have hinv : σ⁻¹ y = y := by
    calc σ⁻¹ y = σ⁻¹ (σ y) := by rw [hy]
      _ = y := σ.symm_apply_apply y
  induction m using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [zpow_add, zpow_one, AlgEquiv.mul_apply, hy, ih]
  | pred n ih =>
    rw [sub_eq_add_neg, zpow_add, zpow_neg_one, AlgEquiv.mul_apply, hinv, ih]

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]

private lemma mem_range_algebraMap_of_zpowers_eq_top {σ : Gal(L/K)}
    (hσ : Subgroup.zpowers σ = ⊤) {y : L} (hy : σ y = y) :
    y ∈ Set.range (algebraMap K L) := by
  refine (IsGalois.mem_range_algebraMap_iff_fixed y).mpr fun τ ↦ ?_
  have hmem : τ ∈ Subgroup.zpowers σ := hσ ▸ Subgroup.mem_top τ
  obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hmem
  exact zpow_apply_eq_self_of_apply_eq_self hy m

private lemma linearIndependent_rowReducedStep {k : ℕ} {σ : Gal(L/K)}
    (hσ : Subgroup.zpowers σ = ⊤) {b : Fin (k + 1) → L} (hb : LinearIndependent K b) :
    LinearIndependent K (fun j : Fin k ↦ b j.succ - (b 0 / σ (b 0)) * σ (b j.succ)) := by
  let r : L := b 0 / σ (b 0)
  have hb0 : b 0 ≠ 0 := hb.ne_zero 0
  have hσb0 : σ (b 0) ≠ 0 := by
    intro h0
    exact hb0 (σ.injective (by rw [h0, map_zero]))
  rw [Fintype.linearIndependent_iff]
  intro a ha
  let w : L := ∑ j : Fin k, a j • b j.succ
  have hrel : w - r * σ w = 0 := by
    calc w - r * σ w
        = (∑ j : Fin k, a j • b j.succ) - r * ∑ j : Fin k, a j • σ (b j.succ) := by
          simp [w, map_sum, map_smul]
      _ = ∑ j : Fin k, (a j • b j.succ - r * (a j • σ (b j.succ))) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      _ = ∑ j : Fin k, a j • (b j.succ - r * σ (b j.succ)) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [Algebra.smul_def]
          ring
      _ = 0 := ha
  have hw_eq : w = (b 0 / σ (b 0)) * σ w := sub_eq_zero.mp hrel
  have hfix : σ (w / b 0) = w / b 0 := by
    rw [map_div₀]
    calc σ w / σ (b 0)
        = ((b 0 / σ (b 0)) * σ w) / b 0 := by
          field_simp [hb0, hσb0]
      _ = w / b 0 := by rw [← hw_eq]
  obtain ⟨c, hc⟩ := mem_range_algebraMap_of_zpowers_eq_top hσ hfix
  have hsum_zero : (-c) • b 0 + ∑ j : Fin k, a j • b j.succ = 0 := by
    have hwc : w = c • b 0 := by
      rw [Algebra.smul_def, hc]
      field_simp [hb0]
    rw [show w = ∑ j : Fin k, a j • b j.succ from rfl] at hwc
    rw [hwc, neg_smul, neg_add_cancel]
  let d : Fin (k + 1) → K := Fin.cons (-c) a
  have hd_sum : ∑ i : Fin (k + 1), d i • b i = 0 := by
    rw [Fin.sum_univ_succ]
    simpa [d] using hsum_zero
  have hd0 := Fintype.linearIndependent_iff.mp hb d hd_sum
  intro j
  simpa [d] using hd0 j.succ

private lemma det_cyclicGaloisMatrix_ne_zero_of_linearIndependent {σ : Gal(L/K)}
    (hσ : Subgroup.zpowers σ = ⊤) :
    ∀ {k : ℕ} {b : Fin k → L}, LinearIndependent K b →
      (Matrix.cyclicGaloisMatrix σ b).det ≠ 0
  | 0, _, _ => by simp [Matrix.det_fin_zero]
  | k + 1, b, hb => by
    let r : L := b 0 / σ (b 0)
    let x : Fin k → L := fun j ↦ b j.succ - r * σ (b j.succ)
    have hx_li : LinearIndependent K x := linearIndependent_rowReducedStep hσ hb
    have hx_det : (Matrix.cyclicGaloisMatrix σ x).det ≠ 0 :=
      det_cyclicGaloisMatrix_ne_zero_of_linearIndependent hσ hx_li
    have hb0 : b 0 ≠ 0 := hb.ne_zero 0
    have hσb0 : σ (b 0) ≠ 0 := fun h0 ↦ hb0 (σ.injective (by rw [h0, map_zero]))
    have hσkb0 : (σ ^ k) (b 0) ≠ 0 := fun h0 ↦ hb0 ((σ ^ k).injective (by rw [h0, map_zero]))
    let E : Matrix (Fin (k + 1)) (Fin (k + 1)) L :=
      Matrix.of fun i j ↦
        if i = j then 1
        else if (i : ℕ) + 1 = (j : ℕ) then -((σ ^ (i : ℕ)) r)
        else 0
    have hE_tri : E.BlockTriangular _root_.id := by
      intro i j hij
      have hne : i ≠ j := ne_of_gt hij
      have hnot : (i : ℕ) + 1 ≠ (j : ℕ) := by
        change (j : ℕ) < (i : ℕ) at hij
        omega
      simp [E, hne, hnot]
    have hE_det : E.det = 1 := by
      rw [Matrix.det_of_isUpperTriangular hE_tri]
      exact Finset.prod_eq_one fun i _ ↦ by simp [E]
    let M : Matrix (Fin (k + 1)) (Fin (k + 1)) L := Matrix.cyclicGaloisMatrix σ b
    have hEM_last : ∀ j : Fin (k + 1), (E * M) (Fin.last k) j = M (Fin.last k) j := by
      intro j
      rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.last k)]
      · simp [E]
      · intro t _ ht
        have hnot : k + 1 ≠ (t : ℕ) := by omega
        simp [E, ht.symm, hnot]
      · intro hnot
        exact absurd (Finset.mem_univ _) hnot
    have hEM_cast (i : Fin k) (j : Fin (k + 1)) :
        (E * M) i.castSucc j =
          (σ ^ (i : ℕ)) (b j) - (σ ^ (i : ℕ)) r * (σ ^ ((i : ℕ) + 1)) (b j) := by
      rw [Matrix.mul_apply]
      have hi_ne : i.castSucc ≠ i.succ := Fin.ne_of_lt i.castSucc_lt_succ
      have hsplit : ∑ t : Fin (k + 1), E i.castSucc t * M t j =
          E i.castSucc i.castSucc * M i.castSucc j +
            E i.castSucc i.succ * M i.succ j := by
        have h1 : ∀ t ∈ Finset.univ,
            t ≠ i.castSucc → t ≠ i.succ → E i.castSucc t * M t j = 0 := by
          intro t _ ht1 ht2
          have hnot : (i : ℕ) + 1 ≠ (t : ℕ) := fun h ↦
            ht2 (Fin.ext (by simp [Fin.val_succ, h]))
          simp [E, ht1.symm, hnot]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i.castSucc),
          ← Finset.add_sum_erase (Finset.univ.erase i.castSucc) _
            (Finset.mem_erase.mpr ⟨hi_ne.symm, Finset.mem_univ i.succ⟩)]
        have hrest : ∑ t ∈ (Finset.univ.erase i.castSucc).erase i.succ,
            E i.castSucc t * M t j = 0 := by
          refine Finset.sum_eq_zero fun t ht ↦ ?_
          exact h1 t (Finset.mem_univ t)
            (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
            (Finset.mem_erase.mp ht).1
        rw [hrest, add_zero]
      rw [hsplit]
      simp [E, hi_ne, Fin.val_castSucc, Fin.val_succ, M, sub_eq_add_neg, neg_mul]
    have hEM_col0_cast (i : Fin k) : (E * M) i.castSucc 0 = 0 := by
      rw [hEM_cast i 0, pow_succ, AlgEquiv.mul_apply, ← map_mul, ← map_sub]
      have hmul : r * σ (b 0) = b 0 := div_mul_cancel₀ (b 0) hσb0
      rw [hmul, sub_self, map_zero]
    have hEM_sub (i j : Fin k) :
        (E * M) i.castSucc j.succ = Matrix.cyclicGaloisMatrix σ x i j := by
      rw [hEM_cast i j.succ, Matrix.cyclicGaloisMatrix_apply, pow_succ, AlgEquiv.mul_apply,
        ← map_mul, ← map_sub]
    have hdet_EM : (E * M).det =
        (-1 : L) ^ k * (σ ^ k) (b 0) * (Matrix.cyclicGaloisMatrix σ x).det := by
      rw [Matrix.det_succ_column_zero]
      rw [Finset.sum_eq_single (Fin.last k)]
      · have hsub : ((E * M).submatrix (Fin.last k).succAbove Fin.succ) =
            Matrix.cyclicGaloisMatrix σ x := by
          ext i j
          rw [Matrix.submatrix_apply, Fin.succAbove_last, hEM_sub i j]
        rw [hsub, hEM_last 0, Fin.val_last]
        simp [M]
      · intro i _ hi
        obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.mpr hi
        rw [hEM_col0_cast i', mul_zero, zero_mul]
      · intro hnot
        exact absurd (Finset.mem_univ _) hnot
    have hEM_ne : (E * M).det ≠ 0 := by
      rw [hdet_EM]
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero k (by norm_num)) hσkb0) hx_det
    rw [Matrix.det_mul, hE_det, one_mul] at hEM_ne
    exact hEM_ne

/-- **Linear independence criterion in a cyclic Galois extension** (Gupta–Mandal, Subsection 1.4):
if $L/K$ is a cyclic Galois extension with $\mathrm{Gal}(L/K) = \langle \sigma \rangle$ and
$b_0, \dots, b_{k-1} \in L$, then $b$ is $K$-linearly independent if and only if
$\det(\sigma^i(b_j)) \ne 0$. -/
theorem linearIndependent_iff_det_cyclicGaloisMatrix_ne_zero {k : ℕ} {σ : Gal(L/K)}
    (hσ : Subgroup.zpowers σ = ⊤) (b : Fin k → L) :
    LinearIndependent K b ↔ (Matrix.cyclicGaloisMatrix σ b).det ≠ 0 := by
  constructor
  · exact fun hb ↦ det_cyclicGaloisMatrix_ne_zero_of_linearIndependent hσ hb
  · intro hdet
    by_contra hb_dep
    apply hdet
    rw [Fintype.linearIndependent_iff] at hb_dep
    push Not at hb_dep
    obtain ⟨c, hc_sum, j₀, hj₀⟩ := hb_dep
    let v : Fin k → L := fun j ↦ algebraMap K L (c j)
    have hv_ne : v ≠ 0 := fun hv0 ↦ hj₀ ((algebraMap K L).injective (by
      simpa [v] using congrFun hv0 j₀))
    have hv_mul : Matrix.mulVec (Matrix.cyclicGaloisMatrix σ b) v = 0 := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Matrix.cyclicGaloisMatrix_apply, Pi.zero_apply, v]
      have hcomm : ∑ j : Fin k, (σ ^ (i : ℕ)) (b j) * algebraMap K L (c j) =
          (σ ^ (i : ℕ)) (∑ j : Fin k, c j • b j) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul, Algebra.smul_def, mul_comm]
      rw [hcomm, hc_sum, map_zero]
    exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv_ne, hv_mul⟩

/-- Equivalent formulation matching the source paper: in a cyclic Galois extension $L/K$ with
$\mathrm{Gal}(L/K) = \langle \sigma \rangle$, elements $b_0, \dots, b_{k-1} \in L$ are linearly
dependent over $K$ if and only if $\det(\sigma^i(b_j)) = 0$. -/
theorem not_linearIndependent_iff_det_cyclicGaloisMatrix_eq_zero {k : ℕ} {σ : Gal(L/K)}
    (hσ : Subgroup.zpowers σ = ⊤) (b : Fin k → L) :
    ¬ LinearIndependent K b ↔ (Matrix.cyclicGaloisMatrix σ b).det = 0 := by
  simpa only [ne_eq, not_not] using
    (linearIndependent_iff_det_cyclicGaloisMatrix_ne_zero hσ b).not

/-- Concrete example over $\mathbb{F}_{27}/\mathbb{F}_3$ (a nontrivial cyclic
Galois extension of degree $3$): the generator of the Galois group satisfies
`Subgroup.zpowers σ = ⊤` and a $K$-basis `b` gives $\det S \ne 0$. -/
theorem cyclicGalois_linearIndependent_witness :
    ∃ (σ : Gal(GaloisField 3 3 / ZMod 3)) (b : Fin 3 → GaloisField 3 3),
      Subgroup.zpowers σ = ⊤ ∧ LinearIndependent (ZMod 3) b ∧
        (Matrix.cyclicGaloisMatrix σ b).det ≠ 0 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨σ, hσ⟩ := IsCyclic.exists_generator (α := Gal(GaloisField 3 3 / ZMod 3))
  have hgen : Subgroup.zpowers σ = ⊤ := (Subgroup.eq_top_iff' _).mpr hσ
  have hfin : Module.finrank (ZMod 3) (GaloisField 3 3) = 3 :=
    GaloisField.finrank 3 (by decide)
  let b := (Module.finBasis (ZMod 3) (GaloisField 3 3)).reindex (finCongr hfin)
  refine ⟨σ, b, hgen, b.linearIndependent, ?_⟩
  exact (linearIndependent_iff_det_cyclicGaloisMatrix_ne_zero hgen b).mp b.linearIndependent

/-- Negative witness over $\mathbb{F}_{27}/\mathbb{F}_3$: a linearly dependent pair has
$\det S = 0$. -/
theorem cyclicGalois_not_linearIndependent_witness :
    ∃ (σ : Gal(GaloisField 3 3 / ZMod 3)) (b : Fin 2 → GaloisField 3 3),
      Subgroup.zpowers σ = ⊤ ∧ ¬ LinearIndependent (ZMod 3) b ∧
        (Matrix.cyclicGaloisMatrix σ b).det = 0 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨σ, hσ⟩ := IsCyclic.exists_generator (α := Gal(GaloisField 3 3 / ZMod 3))
  have hgen : Subgroup.zpowers σ = ⊤ := (Subgroup.eq_top_iff' _).mpr hσ
  let b : Fin 2 → GaloisField 3 3 := ![1, 1]
  have hdep : ¬ LinearIndependent (ZMod 3) b := fun hli ↦ by
    have h0 := Fintype.linearIndependent_iff.mp hli ![1, -1] (by
      rw [Fin.sum_univ_two]
      simp [b])
    have h00 := h0 0
    simp at h00
  exact ⟨σ, b, hgen, hdep,
    (not_linearIndependent_iff_det_cyclicGaloisMatrix_eq_zero hgen b).mp hdep⟩

end CyclicLinearIndependence

end Algebra

end Papers.arxiv_2405_18121
