module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Esme Bajo, Matthias Beck, Andrés R.
   Vindas-Meléndez, "$q$-Chromatic polynomials", arXiv:2403.19573,
   https://arxiv.org/abs/2403.19573. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.RatFunc.Basic
public import PaperLib.Combinatorics.OrderPolytope.Basic
public import Papers.arxiv_2403_19573.Defs
public import Papers.arxiv_2403_19573.QEhrhartOrderPolytope
public import Papers.arxiv_2403_19573.QEhrhartPolynomial

import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Integrality of $q$-Ehrhart Polynomials

This module proves Lemma `lem:ehrpolcoeff` of Bajo–Beck–Vindas-Meléndez: for any finite poset
$P$ and positive vertex weights $\lambda : P \to \mathbb{Z}_{>0}$ with $\Lambda = \sum_{p \in P}
\lambda_p$, both $[\Lambda]_q! \, \widetilde{\mathrm{ehr}}_{\mathcal{O}(P)}^\lambda(q, x)$ and
$[\Lambda]_q! \, \widetilde{\mathrm{ehr}}_{\mathcal{O}(P)^\circ}^\lambda(q, x)$ belong to
$\mathbb{Z}[q][x]$, with explicit $q$-degree bounds $\deg_q([\Lambda]_q! \, [x^m]
\widetilde{\mathrm{ehr}}_{\mathcal{O}(P)}^\lambda) \le \binom{\Lambda}{2} + m$.

## Source correspondence

- `qchromatic.tex` (`arXiv:2403.19573v3`):
  - Section 2, `lem:ehrpolcoeff` (lines 331–334).
-/

public section

open scoped Polynomial

namespace Papers.arxiv_2403_19573

section Integrality

/-- Canonical embedding $\mathbb{Z}[q] \hookrightarrow \mathbb{Q}(q)$. -/
noncomputable def intPolyToRatFunc : ℤ[X] →+* RatFunc ℚ :=
  (algebraMap ℚ[X] (RatFunc ℚ)).comp (Polynomial.mapRingHom (Int.castRingHom ℚ))

/-- Definitional unfolding of `intPolyToRatFunc`. -/
theorem intPolyToRatFunc_def :
    intPolyToRatFunc =
      (algebraMap ℚ[X] (RatFunc ℚ)).comp (Polynomial.mapRingHom (Int.castRingHom ℚ)) := by
  unfold intPolyToRatFunc; rfl

/-- `intPolyToRatFunc` maps `Polynomial.X` to `ratFuncQ`. -/
@[simp, grind =] theorem intPolyToRatFunc_X : intPolyToRatFunc Polynomial.X = ratFuncQ := by
  simp [intPolyToRatFunc_def, ratFuncQ_def]

/-- `intPolyToRatFunc` maps `QAnalogue.polyQInt ℤ n` to `ratFuncQInt n`. -/
theorem intPolyToRatFunc_polyQInt (n : ℕ) :
    intPolyToRatFunc (QAnalogue.polyQInt ℤ n) = ratFuncQInt n := by
  rw [ratFuncQInt_def, QAnalogue.polyQInt_def, QAnalogue.map_qInt, intPolyToRatFunc_X]

/-- `intPolyToRatFunc` maps `QAnalogue.polyQFactorial ℤ n` to `ratFuncQFactorial n`. -/
theorem intPolyToRatFunc_polyQFactorial (n : ℕ) :
    intPolyToRatFunc (QAnalogue.polyQFactorial ℤ n) = ratFuncQFactorial n := by
  rw [ratFuncQFactorial_def, QAnalogue.polyQFactorial_def, QAnalogue.map_qFactorial,
    intPolyToRatFunc_X]

/-- `intPolyToRatFunc` is injective. -/
theorem intPolyToRatFunc_injective : Function.Injective intPolyToRatFunc :=
  (RatFunc.algebraMap_injective ℚ).comp (Polynomial.map_injective _ Int.cast_injective)

private lemma intPolyToRatFunc_eq_eval₂ (p : ℤ[X]) :
    intPolyToRatFunc p = Polynomial.eval₂ (Int.castRingHom (RatFunc ℚ)) ratFuncQ p := by
  rw [intPolyToRatFunc_def, RingHom.comp_apply, Polynomial.coe_mapRingHom,
    algebraMap_poly_eq_aeval, Polynomial.aeval_def, Polynomial.eval₂_map]
  congr 1; exact RingHom.ext_int _ _

/-- Multiplying $\mathrm{invQ}(p(q))$ by $q^N$ for $\deg p \le N$ recovers `p.reflect N`. -/
theorem invQ_intPolyToRatFunc_mul_pow {p : ℤ[X]} {N : ℕ} (hp : p.natDegree ≤ N) :
    ratFuncQ ^ N * invQ (intPolyToRatFunc p) = intPolyToRatFunc (p.reflect N) := by
  have hi : invQ.toRingHom.comp (Int.castRingHom (RatFunc ℚ)) = Int.castRingHom (RatFunc ℚ) :=
    RingHom.ext_int _ _
  have : Invertible (ratFuncQ⁻¹ : RatFunc ℚ) := invertibleOfNonzero (inv_ne_zero ratFuncQ_ne_zero)
  have h1 : invQ (intPolyToRatFunc p) =
      Polynomial.eval₂ (Int.castRingHom (RatFunc ℚ)) ratFuncQ⁻¹ p := by
    change invQ.toRingHom (intPolyToRatFunc p) = _
    rw [intPolyToRatFunc_eq_eval₂, Polynomial.hom_eval₂, hi]
    exact congrArg (fun x ↦ Polynomial.eval₂ (Int.castRingHom (RatFunc ℚ)) x p) invQ_ratFuncQ
  have href := Polynomial.eval₂_reflect_mul_pow (Int.castRingHom (RatFunc ℚ))
    (ratFuncQ⁻¹ : RatFunc ℚ) N p hp
  rw [show ⅟(ratFuncQ⁻¹ : RatFunc ℚ) = ratFuncQ by rw [invOf_eq_inv, inv_inv]] at href
  rw [h1, ← href, mul_left_comm, ← mul_pow, mul_inv_cancel₀ ratFuncQ_ne_zero, one_pow, mul_one,
    intPolyToRatFunc_eq_eval₂]

private lemma sum_Icc_pred_eq_choose_two (n : ℕ) :
    ∑ i ∈ Finset.Icc 1 n, (i - 1) = n.choose 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext i; simp; omega
    rw [hIcc, Finset.sum_insert (by simp), ih, Nat.add_sub_cancel, add_comm,
      Nat.choose_succ_succ n 1, Nat.choose_one_right]
    change n.choose 2 + n = n + n.choose 2; omega

private lemma ratFuncQ_pow_mul_invQ_qFactorial (n : ℕ) :
    ratFuncQ ^ (n.choose 2) * invQ (ratFuncQFactorial n) = ratFuncQFactorial n := by
  rw [ratFuncQFactorial_def, QAnalogue.qFactorial_eq_prod_Icc]
  change ratFuncQ ^ (n.choose 2) *
      invQ.toRingHom (∏ i ∈ Finset.Icc 1 n, QAnalogue.qInt ratFuncQ i) = _
  rw [map_prod, ← sum_Icc_pred_eq_choose_two n, ← Finset.prod_pow_eq_pow_sum,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
  rw [← ratFuncQInt_def]
  change ratFuncQ ^ (i - 1) * invQ (ratFuncQInt i) = ratFuncQInt i
  rw [invQ_qInt, QAnalogue.qInt_def, ratFuncQInt_def, QAnalogue.qInt_def, Finset.mul_sum,
    ← Finset.sum_range_reflect (fun j ↦ ratFuncQ ^ j) i]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjlt : j < i := Finset.mem_range.mp hj
  rw [inv_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_neg,
    ← zpow_add₀ ratFuncQ_ne_zero]
  congr 1; omega

private lemma descentSet_tail_sum_bounds {d : ℕ} {a : Fin (d + 1) → ℕ} (ha : StrictAnti a)
    (σ : Equiv.Perm (Fin d)) (k : Fin (d + 1)) :
    (0 ≤ (∑ i ∈ σ.descentSet, ((a i.succ : ℤ) - (a k : ℤ))) +
        ∑ j ∈ Finset.univ.filter (fun j : Fin (d + 1) ↦ k < j), ((a k : ℤ) - (a j : ℤ))) ∧
      (∑ i ∈ σ.descentSet, ((a i.succ : ℤ) - (a k : ℤ)) ≤
        ∑ j ∈ Finset.univ.filter (fun j : Fin (d + 1) ↦ j < k), ((a j : ℤ) - (a k : ℤ))) := by
  have hsum_img : ∀ (D : Finset (Fin d)) (S : Finset (Fin (d + 1))) (f : Fin (d + 1) → ℤ),
      D.image Fin.succ ⊆ S → (∀ j ∈ S, 0 ≤ f j) → ∑ i ∈ D, f i.succ ≤ ∑ j ∈ S, f j := by
    intro D S f hsub hf
    rw [← Finset.sum_image (f := f) (fun _ _ _ _ h ↦ Fin.succ_injective _ h),
      ← Finset.sum_sdiff hsub]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun j hj ↦ hf j (Finset.sdiff_subset hj))
  refine ⟨?_, ?_⟩
  · have hsp := (Finset.sum_filter_add_sum_filter_not σ.descentSet
      (fun i : Fin d ↦ i.succ ≤ k) (fun i ↦ (a i.succ : ℤ) - (a k : ℤ))).symm
    have h1 : 0 ≤ ∑ i ∈ σ.descentSet with i.succ ≤ k, ((a i.succ : ℤ) - (a k : ℤ)) :=
      Finset.sum_nonneg fun i hi ↦ by
        have hle := ha.antitone (Finset.mem_filter.mp hi).2; omega
    have h2 := hsum_img (σ.descentSet.filter fun i : Fin d ↦ ¬ i.succ ≤ k)
      (Finset.univ.filter fun j : Fin (d + 1) ↦ k < j) (fun j ↦ (a k : ℤ) - (a j : ℤ))
      (fun j hj ↦ by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_not_ge (Finset.mem_filter.mp hi).2⟩)
      (fun j hj ↦ by have hlt := ha (Finset.mem_filter.mp hj).2; omega)
    have hneg : ∑ i ∈ σ.descentSet with ¬ i.succ ≤ k, ((a k : ℤ) - (a i.succ : ℤ)) =
        -∑ i ∈ σ.descentSet with ¬ i.succ ≤ k, ((a i.succ : ℤ) - (a k : ℤ)) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith
  · have hsp := (Finset.sum_filter_add_sum_filter_not σ.descentSet
      (fun i : Fin d ↦ k ≤ i.succ) (fun i ↦ (a i.succ : ℤ) - (a k : ℤ))).symm
    have h1 : ∑ i ∈ σ.descentSet with k ≤ i.succ, ((a i.succ : ℤ) - (a k : ℤ)) ≤ 0 :=
      Finset.sum_nonpos fun i hi ↦ by
        have hle := ha.antitone (Finset.mem_filter.mp hi).2; omega
    have h2 := hsum_img (σ.descentSet.filter fun i : Fin d ↦ ¬ k ≤ i.succ)
      (Finset.univ.filter fun j : Fin (d + 1) ↦ j < k) (fun j ↦ (a j : ℤ) - (a k : ℤ))
      (fun j hj ↦ by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_not_ge (Finset.mem_filter.mp hi).2⟩)
      (fun j hj ↦ by have hlt := ha (Finset.mem_filter.mp hj).2; omega)
    linarith

private lemma partialFrac_mul_qFactorial_coeff {P : Type*} [PartialOrder P] [Fintype P]
    {lam : P → ℕ} (hlam : ∀ p : P, 0 < lam p) (σ : Equiv.Perm (Fin (Fintype.card P)))
    (k : Fin (Fintype.card P + 1)) :
    ∃ c : ℤ[X], c.natDegree ≤ (∑ p : P, lam p).choose 2 + Fintype.card P ∧
      (1 - ratFuncQ) ^ Fintype.card P * ratFuncQFactorial (∑ p : P, lam p) *
          (ratFuncQ ^ weightedComaj (Order.naturalLabeling P) lam σ *
            (partialFracCoeff
                (fun j : Fin (Fintype.card P + 1) ↦
                  permWeightTail (Order.naturalLabeling P) lam σ (j : ℕ)) k *
              ratFuncQ ^ (-((σ.descentCount : ℤ) *
                (permWeightTail (Order.naturalLabeling P) lam σ (k : ℕ) : ℤ))))) =
        intPolyToRatFunc c := by
  let d := Fintype.card P
  let ω := Order.naturalLabeling P
  let Λ := ∑ p : P, lam p
  let a : Fin (d + 1) → ℕ := fun j ↦ permWeightTail ω lam σ (j : ℕ)
  have ha : StrictAnti a := fun i j hij ↦
    permWeightTail_strictAnti ω hlam σ (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt) hij
  have hleΛ : a k ≤ Λ := permWeightTail_le_sum ω lam σ (k : ℕ)
  let S_lt := Finset.univ.filter fun j : Fin (d + 1) ↦ j < k
  let S_gt := Finset.univ.filter fun j : Fin (d + 1) ↦ k < j
  have hsplit : Finset.univ.erase k = S_lt ∪ S_gt := by
    ext j; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
      Finset.mem_filter, true_and, S_lt, S_gt]; exact ne_iff_lt_or_gt
  have hdisj : Disjoint S_lt S_gt := Finset.disjoint_left.mpr fun j h1 h2 ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S_lt, S_gt] at h1 h2
    exact (h1.trans h2).false
  have hcard : S_lt.card + S_gt.card = d := by
    rw [← Finset.card_union_of_disjoint hdisj, ← hsplit,
      Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin,
      Nat.succ_sub_one]
  have hlt_mem : ∀ j ∈ S_lt, 1 ≤ a j - a k ∧ a j - a k ≤ Λ - a k := fun j hj ↦ by
    have h1 := ha (Finset.mem_filter.mp hj).2
    have h2 : a j ≤ Λ := permWeightTail_le_sum ω lam σ (j : ℕ); omega
  have hgt_mem : ∀ j ∈ S_gt, 1 ≤ a k - a j ∧ a k - a j ≤ a k := fun j hj ↦ by
    have h1 := ha (Finset.mem_filter.mp hj).2; omega
  have hlt_inj : Set.InjOn (fun j ↦ a j - a k) S_lt := fun j₁ h1 j₂ h2 hEq ↦ by
    dsimp only at hEq; have := (hlt_mem j₁ h1).1; have := (hlt_mem j₂ h2).1
    exact ha.injective (by omega)
  have hgt_inj : Set.InjOn (fun j ↦ a k - a j) S_gt := fun j₁ h1 j₂ h2 hEq ↦ by
    dsimp only at hEq; have := (hgt_mem j₁ h1).1; have := (hgt_mem j₂ h2).1
    exact ha.injective (by omega)
  let Q₁ : ℤ[X] := ∏ m ∈ Finset.Icc 1 (Λ - a k) \ S_lt.image (fun j ↦ a j - a k),
    QAnalogue.polyQInt ℤ m
  let Q₂ : ℤ[X] := ∏ m ∈ Finset.Icc 1 (a k) \ S_gt.image (fun j ↦ a k - a j),
    QAnalogue.polyQInt ℤ m
  let P₀ : ℤ[X] := QAnalogue.polyQBinom ℤ Λ (a k) * Q₁ * Q₂
  have hQ1 : Q₁ * ∏ j ∈ S_lt, QAnalogue.polyQInt ℤ (a j - a k) =
      QAnalogue.polyQFactorial ℤ (Λ - a k) := by
    rw [← Finset.prod_image hlt_inj, Finset.prod_sdiff (Finset.image_subset_iff.mpr fun j hj ↦
        Finset.mem_Icc.mpr (hlt_mem j hj)), QAnalogue.polyQFactorial_def,
      QAnalogue.qFactorial_eq_prod_Icc]; rfl
  have hQ2 : Q₂ * ∏ j ∈ S_gt, QAnalogue.polyQInt ℤ (a k - a j) =
      QAnalogue.polyQFactorial ℤ (a k) := by
    rw [← Finset.prod_image hgt_inj, Finset.prod_sdiff (Finset.image_subset_iff.mpr fun j hj ↦
        Finset.mem_Icc.mpr (hgt_mem j hj)), QAnalogue.polyQFactorial_def,
      QAnalogue.qFactorial_eq_prod_Icc]; rfl
  have hprod_eq : P₀ * (∏ j ∈ S_lt, QAnalogue.polyQInt ℤ (a j - a k)) *
      (∏ j ∈ S_gt, QAnalogue.polyQInt ℤ (a k - a j)) = QAnalogue.polyQFactorial ℤ Λ := by
    have hBin : QAnalogue.polyQBinom ℤ Λ (a k) *
        (QAnalogue.polyQFactorial ℤ (a k) * QAnalogue.polyQFactorial ℤ (Λ - a k)) =
        QAnalogue.polyQFactorial ℤ Λ := by
      simpa [QAnalogue.polyQBinom_def, QAnalogue.polyQFactorial_def] using
        QAnalogue.qBinom_mul_qFactorial (Polynomial.X : ℤ[X]) hleΛ
    calc
      P₀ * (∏ j ∈ S_lt, QAnalogue.polyQInt ℤ (a j - a k)) *
          (∏ j ∈ S_gt, QAnalogue.polyQInt ℤ (a k - a j))
          = QAnalogue.polyQBinom ℤ Λ (a k) *
              ((Q₂ * ∏ j ∈ S_gt, QAnalogue.polyQInt ℤ (a k - a j)) *
                (Q₁ * ∏ j ∈ S_lt, QAnalogue.polyQInt ℤ (a j - a k))) := by
              dsimp only [P₀]; ring
      _ = QAnalogue.polyQFactorial ℤ Λ := by rw [hQ1, hQ2, hBin]
  have hfac_ne : QAnalogue.polyQFactorial ℤ Λ ≠ 0 := (QAnalogue.monic_polyQFactorial ℤ Λ).ne_zero
  have hP0_ne : P₀ ≠ 0 := fun h ↦ hfac_ne (by simpa [h] using hprod_eq.symm)
  have hlt_ne : ∏ j ∈ S_lt, QAnalogue.polyQInt ℤ (a j - a k) ≠ 0 := fun h ↦
    hfac_ne (by simpa [h] using hprod_eq.symm)
  have hgt_ne : ∏ j ∈ S_gt, QAnalogue.polyQInt ℤ (a k - a j) ≠ 0 := fun h ↦
    hfac_ne (by simpa [h] using hprod_eq.symm)
  have hdeg_eq : (P₀ * ∏ j ∈ S_lt, QAnalogue.polyQInt ℤ (a j - a k)).natDegree +
      (∏ j ∈ S_gt, QAnalogue.polyQInt ℤ (a k - a j)).natDegree = Λ.choose 2 := by
    rw [← Polynomial.natDegree_mul (mul_ne_zero hP0_ne hlt_ne) hgt_ne, hprod_eq,
      QAnalogue.natDegree_polyQFactorial]
  rw [Polynomial.natDegree_mul hP0_ne hlt_ne,
    Polynomial.natDegree_prod S_lt _
      (fun j hj ↦ (QAnalogue.monic_polyQInt ℤ (hlt_mem j hj).1).ne_zero),
    Polynomial.natDegree_prod S_gt _
      (fun j hj ↦ (QAnalogue.monic_polyQInt ℤ (hgt_mem j hj).1).ne_zero)]
    at hdeg_eq
  have hP0_deg : (P₀.natDegree : ℤ) + ∑ j ∈ S_lt, ((a j : ℤ) - (a k : ℤ)) +
      ∑ j ∈ S_gt, ((a k : ℤ) - (a j : ℤ)) = (Λ.choose 2 : ℤ) + (d : ℤ) := by
    have hlt_d : ∑ j ∈ S_lt, (QAnalogue.polyQInt ℤ (a j - a k)).natDegree =
        ∑ j ∈ S_lt, (a j - a k - 1) :=
      Finset.sum_congr rfl fun j hj ↦ QAnalogue.natDegree_polyQInt ℤ (hlt_mem j hj).1
    have hgt_d : ∑ j ∈ S_gt, (QAnalogue.polyQInt ℤ (a k - a j)).natDegree =
        ∑ j ∈ S_gt, (a k - a j - 1) :=
      Finset.sum_congr rfl fun j hj ↦ QAnalogue.natDegree_polyQInt ℤ (hgt_mem j hj).1
    rw [hlt_d, hgt_d] at hdeg_eq
    have hs1 : ∑ j ∈ S_lt, ((a j : ℤ) - (a k : ℤ)) =
        (∑ j ∈ S_lt, ((a j - a k - 1 : ℕ) : ℤ)) + (S_lt.card : ℤ) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_; have := (hlt_mem j hj).1; simp; omega
    have hs2 : ∑ j ∈ S_gt, ((a k : ℤ) - (a j : ℤ)) =
        (∑ j ∈ S_gt, ((a k - a j - 1 : ℕ) : ℤ)) + (S_gt.card : ℤ) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_; have := (hgt_mem j hj).1; simp; omega
    have hdz : (P₀.natDegree : ℤ) + ∑ j ∈ S_lt, ((a j - a k - 1 : ℕ) : ℤ) +
        ∑ j ∈ S_gt, ((a k - a j - 1 : ℕ) : ℤ) = (Λ.choose 2 : ℤ) := by
      rw [← Nat.cast_sum, ← Nat.cast_sum]; exact_mod_cast hdeg_eq
    omega
  have hdes_eq : (weightedComaj ω lam σ : ℤ) - (σ.descentCount : ℤ) * (a k : ℤ) =
      ∑ i ∈ σ.descentSet, ((a i.succ : ℤ) - (a k : ℤ)) := by
    rw [weightedComaj_def, Equiv.Perm.descentCount_def, Nat.cast_sum, ← nsmul_eq_mul,
      ← Finset.sum_const, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [a, Fin.val_succ]
  let E : ℤ := (weightedComaj ω lam σ : ℤ) - (σ.descentCount : ℤ) * (a k : ℤ) +
    ∑ j ∈ S_gt, ((a k : ℤ) - (a j : ℤ))
  have ⟨hb1, hb2⟩ := descentSet_tail_sum_bounds ha σ k
  have hE_nonneg : 0 ≤ E := by dsimp only [E]; rw [hdes_eq]; exact hb1
  have hE_deg : E + (P₀.natDegree : ℤ) ≤ (Λ.choose 2 : ℤ) + (d : ℤ) := by
    dsimp only [E]; linarith [hb2, hdes_eq, hP0_deg]
  have hpfc_mul : (1 - ratFuncQ) ^ d * partialFracCoeff a k * ratFuncQFactorial Λ =
      (-1 : RatFunc ℚ) ^ S_gt.card * ratFuncQ ^ (∑ j ∈ S_gt, ((a k : ℤ) - (a j : ℤ))) *
        intPolyToRatFunc P₀ := by
    have hprod_rat : intPolyToRatFunc P₀ * (∏ j ∈ S_lt, ratFuncQInt (a j - a k)) *
        (∏ j ∈ S_gt, ratFuncQInt (a k - a j)) = ratFuncQFactorial Λ := by
      simpa [map_mul, map_prod, intPolyToRatFunc_polyQInt, intPolyToRatFunc_polyQFactorial] using
        congrArg intPolyToRatFunc hprod_eq
    have hpfc_split : (1 - ratFuncQ) ^ d * partialFracCoeff a k =
        (∏ j ∈ S_lt, (1 - ratFuncQ) * (1 - ratFuncQ ^ ((a j : ℤ) - (a k : ℤ)))⁻¹) *
          (∏ j ∈ S_gt, (1 - ratFuncQ) * (1 - ratFuncQ ^ ((a j : ℤ) - (a k : ℤ)))⁻¹) := by
      have hpow : (1 - ratFuncQ) ^ d =
          (∏ _ ∈ S_lt, (1 - ratFuncQ)) * (∏ _ ∈ S_gt, (1 - ratFuncQ)) := by
        rw [Finset.prod_const, Finset.prod_const, ← pow_add, hcard]
      rw [partialFracCoeff_def, hsplit, Finset.prod_union hdisj, hpow,
        Finset.prod_mul_distrib, Finset.prod_mul_distrib]; ring
    have hSlt_one : (∏ j ∈ S_lt, (1 - ratFuncQ) * (1 - ratFuncQ ^ ((a j : ℤ) - (a k : ℤ)))⁻¹) *
        (∏ j ∈ S_lt, ratFuncQInt (a j - a k)) = 1 := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun j hj ↦ ?_
      have h1 : (a j : ℤ) - (a k : ℤ) = ((a j - a k : ℕ) : ℤ) := by
        have := (hlt_mem j hj).1; omega
      rw [h1, zpow_natCast, mul_right_comm, ratFuncQInt_def,
        QAnalogue.one_sub_mul_qInt ratFuncQ (a j - a k),
        mul_inv_cancel₀ (one_sub_ratFuncQ_pow_ne_zero (hlt_mem j hj).1)]
    have hSgt_prod : (∏ j ∈ S_gt, (1 - ratFuncQ) * (1 - ratFuncQ ^ ((a j : ℤ) - (a k : ℤ)))⁻¹) *
        (∏ j ∈ S_gt, ratFuncQInt (a k - a j)) =
        (-1 : RatFunc ℚ) ^ S_gt.card * ratFuncQ ^ (∑ j ∈ S_gt, ((a k : ℤ) - (a j : ℤ))) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_const,
        ← prod_zpow_eq_zpow_sum S_gt ratFuncQ_ne_zero, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hmpos := (hgt_mem j hj).1
      have h1 : (a j : ℤ) - (a k : ℤ) = -((a k - a j : ℕ) : ℤ) := by omega
      have hne := one_sub_ratFuncQ_zpow_ne_zero (z := -((a k - a j : ℕ) : ℤ)) (by omega)
      rw [h1, mul_right_comm, ratFuncQInt_def, QAnalogue.one_sub_mul_qInt ratFuncQ (a k - a j),
        mul_inv_eq_iff_eq_mul₀ hne, show (a k : ℤ) - (a j : ℤ) = ((a k - a j : ℕ) : ℤ) by omega,
        mul_assoc, mul_sub, mul_one, ← zpow_natCast, ← zpow_add₀ ratFuncQ_ne_zero,
        add_neg_cancel, zpow_zero, zpow_natCast]
      ring
    calc
      (1 - ratFuncQ) ^ d * partialFracCoeff a k * ratFuncQFactorial Λ
          = ((∏ j ∈ S_lt, (1 - ratFuncQ) * (1 - ratFuncQ ^ ((a j : ℤ) - (a k : ℤ)))⁻¹) *
                (∏ j ∈ S_lt, ratFuncQInt (a j - a k))) *
              ((∏ j ∈ S_gt, (1 - ratFuncQ) * (1 - ratFuncQ ^ ((a j : ℤ) - (a k : ℤ)))⁻¹) *
                (∏ j ∈ S_gt, ratFuncQInt (a k - a j))) * intPolyToRatFunc P₀ := by
              rw [hpfc_split, ← hprod_rat]; ring
      _ = _ := by rw [hSlt_one, one_mul, hSgt_prod]
  let c : ℤ[X] := (-1 : ℤ[X]) ^ S_gt.card * Polynomial.X ^ E.toNat * P₀
  have hE_nat : (E.toNat : ℤ) = E := Int.toNat_of_nonneg hE_nonneg
  refine ⟨c, ?_, ?_⟩
  · have hc_eq : c = Polynomial.C ((-1 : ℤ) ^ S_gt.card) * (Polynomial.X ^ E.toNat * P₀) := by
      simp [c, mul_assoc]
    rw [hc_eq]
    refine (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_mul_le).trans ?_)
    have hX := (Polynomial.natDegree_X_pow E.toNat (R := ℤ)).le
    have hle_z : ((E.toNat + P₀.natDegree : ℕ) : ℤ) ≤ ((Λ.choose 2 + d : ℕ) : ℤ) := by
      push_cast; linarith [hE_deg, hE_nat]
    exact (Nat.add_le_add_right hX _).trans (Int.ofNat_le.mp hle_z)
  · have hc_map : intPolyToRatFunc c =
        (-1 : RatFunc ℚ) ^ S_gt.card * ratFuncQ ^ E * intPolyToRatFunc P₀ := by
      simp only [c, map_mul, map_pow, map_neg, map_one, intPolyToRatFunc_X,
        ← zpow_natCast ratFuncQ E.toNat, hE_nat]
    rw [hc_map]
    calc
      (1 - ratFuncQ) ^ d * ratFuncQFactorial Λ *
          (ratFuncQ ^ weightedComaj ω lam σ *
            (partialFracCoeff a k * ratFuncQ ^ (-((σ.descentCount : ℤ) * (a k : ℤ)))))
          = (((1 - ratFuncQ) ^ d * partialFracCoeff a k * ratFuncQFactorial Λ) *
              (ratFuncQ ^ (weightedComaj ω lam σ : ℤ) *
                ratFuncQ ^ (-((σ.descentCount : ℤ) * (a k : ℤ))))) := by
              rw [zpow_natCast]; ring
      _ = ((-1 : RatFunc ℚ) ^ S_gt.card *
              (ratFuncQ ^ (∑ j ∈ S_gt, ((a k : ℤ) - (a j : ℤ))) *
                (ratFuncQ ^ (weightedComaj ω lam σ : ℤ) *
                  ratFuncQ ^ (-((σ.descentCount : ℤ) * (a k : ℤ)))))) *
            intPolyToRatFunc P₀ := by
            rw [hpfc_mul]; ring
      _ = (-1 : RatFunc ℚ) ^ S_gt.card * ratFuncQ ^ E * intPolyToRatFunc P₀ := by
            rw [← zpow_add₀ ratFuncQ_ne_zero, ← zpow_add₀ ratFuncQ_ne_zero]
            congr 2; dsimp only [E]; ring

private lemma prime_pow_dvd_right_of_not_dvd {R : Type*} [CommRing R] [IsDomain R]
    {p a b : R} (hp : Prime p) (hna : ¬ p ∣ a) : ∀ d : ℕ, p ^ d ∣ a * b → p ^ d ∣ b
  | 0, _ => by simp
  | d + 1, hdvd => by
    obtain ⟨b', rfl⟩ := (hp.dvd_or_dvd (dvd_trans ⟨p ^ d, by ring⟩ hdvd)).resolve_left hna
    have h' : p * p ^ d ∣ p * (a * b') := by
      simpa [pow_succ', mul_assoc, mul_left_comm] using hdvd
    rw [pow_succ']
    exact mul_dvd_mul_left p
      (prime_pow_dvd_right_of_not_dvd hp hna d ((mul_dvd_mul_iff_left hp.ne_zero).mp h'))

private lemma vandermonde_one_sub_X_pow_dvd {n : ℕ} (d : ℕ) (f : Fin (n + 1) → ℤ[X])
    (hmul : ∀ i : Fin (n + 1),
      (1 - Polynomial.X : ℤ[X]) ^ d ∣
        (Matrix.vandermonde (fun k : Fin (n + 1) ↦ QAnalogue.polyQInt ℤ (k : ℕ))).mulVec f i)
    (r : Fin (n + 1)) : (1 - Polynomial.X : ℤ[X]) ^ d ∣ f r := by
  let A := Matrix.vandermonde (fun k : Fin (n + 1) ↦ QAnalogue.polyQInt ℤ (k : ℕ))
  have hdet_dvd : (1 - Polynomial.X : ℤ[X]) ^ d ∣ A.det * f r := by
    have hmv : A.det * f r = (A.adjugate.mulVec (A.mulVec f)) r := by
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]; simp
    rw [hmv]; simp only [Matrix.mulVec, dotProduct]
    exact Finset.dvd_sum fun i _ ↦ dvd_mul_of_dvd_right (hmul i) _
  have hX_dvd : (Polynomial.X - 1 : ℤ[X]) ^ d ∣ A.det * f r := by
    obtain ⟨q, hq⟩ := hdet_dvd
    have hsub : (1 - Polynomial.X : ℤ[X]) ^ d =
        (-1 : ℤ[X]) ^ d * (Polynomial.X - 1 : ℤ[X]) ^ d := by
      rw [← mul_pow]; ring
    exact ⟨(-1 : ℤ[X]) ^ d * q, by rw [hq, hsub]; ring⟩
  have hφ_dvd : (Polynomial.X - Polynomial.C (1 : ℚ)) ^ d ∣
      Polynomial.map (Int.castRingHom ℚ) A.det * Polynomial.map (Int.castRingHom ℚ) (f r) := by
    simpa [Polynomial.coe_mapRingHom] using
      map_dvd (Polynomial.mapRingHom (Int.castRingHom ℚ)) hX_dvd
  have hdet_eval : A.det.eval (1 : ℤ) ≠ 0 := by
    rw [Matrix.det_vandermonde]
    simp only [Polynomial.eval_prod, Polynomial.eval_sub, QAnalogue.eval_polyQInt,
      QAnalogue.qInt_one_left]
    rw [Finset.prod_ne_zero_iff]
    intro i _; rw [Finset.prod_ne_zero_iff]; intro j hj
    have hij := Fin.lt_def.mp (Finset.mem_Ioi.mp hj); omega
  have hna :
      ¬ (Polynomial.X - Polynomial.C (1 : ℚ)) ∣ Polynomial.map (Int.castRingHom ℚ) A.det := by
    intro hd
    have hev : (Polynomial.map (Int.castRingHom ℚ) A.det).eval (1 : ℚ) =
        ((A.det.eval (1 : ℤ) : ℤ) : ℚ) := by simp [Polynomial.eval_map]
    rw [Polynomial.dvd_iff_isRoot.mp hd] at hev
    exact hdet_eval (Int.cast_injective (α := ℚ) hev.symm)
  have hQ_dvd : (Polynomial.X - Polynomial.C (1 : ℚ)) ^ d ∣
      Polynomial.map (Int.castRingHom ℚ) (f r) :=
    prime_pow_dvd_right_of_not_dvd (Polynomial.irreducible_X_sub_C (1 : ℚ)).prime hna d hφ_dvd
  let D : ℤ[X] := (Polynomial.X - 1) ^ d
  have hD_monic : D.Monic := (Polynomial.monic_X_sub_C (1 : ℤ)).pow d
  have hmod : Polynomial.map (Int.castRingHom ℚ) (f r %ₘ D) = 0 := by
    rw [Polynomial.map_modByMonic (Int.castRingHom ℚ) hD_monic,
      Polynomial.modByMonic_eq_zero_iff_dvd (hD_monic.map (Int.castRingHom ℚ))]
    simpa [D] using hQ_dvd
  obtain ⟨q, hq⟩ := (Polynomial.modByMonic_eq_zero_iff_dvd hD_monic).mp
    (Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective (by simpa using hmod))
  refine ⟨(-1 : ℤ[X]) ^ d * q, ?_⟩
  rw [hq]; symm
  calc
    (1 - Polynomial.X : ℤ[X]) ^ d * ((-1 : ℤ[X]) ^ d * q)
        = ((1 - Polynomial.X : ℤ[X]) * -1) ^ d * q := by rw [← mul_assoc, ← mul_pow]
    _ = D * q := by simp [D]

private lemma one_add_C_sub_one_mul_X_pow_eq (r : ℕ) :
    (1 + (Polynomial.C ratFuncQ - 1) * Polynomial.X) ^ r =
      ∑ m ∈ Finset.range (r + 1),
        Polynomial.C (intPolyToRatFunc ((r.choose m : ℤ[X]) * (Polynomial.X - 1) ^ m)) *
          Polynomial.X ^ m := by
  rw [add_comm, add_pow]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [one_pow, mul_one, mul_pow, mul_comm _ (r.choose m : Polynomial (RatFunc ℚ)), ← mul_assoc]
  congr 1
  rw [map_mul, map_natCast, map_pow, map_sub, map_one, intPolyToRatFunc_X,
    Polynomial.C_mul, Polynomial.C_pow, Polynomial.C_sub, Polynomial.C_1, Polynomial.C_eq_natCast]

/-- Coefficient-wise $[\Lambda]_q!$-integrality of `qOrderEhrPoly` with explicit degree bound
$\deg_q([\Lambda]_q!\, [x^m] \widetilde{\mathrm{ehr}}_{\mathcal{O}(P)}^\lambda) \le
\binom{\Lambda}{2} + m$ (`lem:ehrpolcoeff` with degree bound). -/
theorem qOrderEhrPoly_coeff_mul_qFactorial_mem_intPoly_with_deg
    (P : Type*) [PartialOrder P] [Fintype P] {lam : P → ℕ} (hlam : ∀ p : P, 0 < lam p)
    (m : ℕ) :
    ∃ g : ℤ[X], g.natDegree ≤ (∑ p : P, lam p).choose 2 + m ∧
      ratFuncQFactorial (∑ p : P, lam p) * (qOrderEhrPoly P lam).coeff m =
        intPolyToRatFunc g := by
  classical
  let d := Fintype.card P
  let ω := Order.naturalLabeling P
  let Λ := ∑ p : P, lam p
  have hck : ∀ σ : Equiv.Perm (Fin d), ∀ k : Fin (d + 1),
      ∃ c : ℤ[X], c.natDegree ≤ Λ.choose 2 + d ∧
        (1 - ratFuncQ) ^ d * ratFuncQFactorial Λ *
            (ratFuncQ ^ weightedComaj ω lam σ *
              (partialFracCoeff
                  (fun j : Fin (d + 1) ↦ permWeightTail ω lam σ (j : ℕ)) k *
                ratFuncQ ^ (-((σ.descentCount : ℤ) *
                  (permWeightTail ω lam σ (k : ℕ) : ℤ))))) =
          intPolyToRatFunc c :=
    fun σ k ↦ partialFrac_mul_qFactorial_coeff hlam σ k
  choose c hc_deg hc_eq using hck
  let f : Fin (Λ + 1) → ℤ[X] := fun r ↦
    ∑ σ ∈ Order.jordanHolderSet P ω, ∑ k : Fin (d + 1),
      if (r : ℕ) ≤ permWeightTail ω lam σ (k : ℕ) then
        c σ k * ((permWeightTail ω lam σ (k : ℕ)).choose (r : ℕ) : ℤ[X]) *
          (Polynomial.X - 1) ^ (r : ℕ)
      else 0
  have hf_deg : ∀ r : Fin (Λ + 1), (f r).natDegree ≤ Λ.choose 2 + d + (r : ℕ) := by
    intro r
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ ↦
      Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ ↦ ?_
    split_ifs with hle
    · rw [mul_assoc]
      refine (Polynomial.natDegree_mul_le).trans (add_le_add (hc_deg σ k) ?_)
      rw [← Polynomial.C_eq_natCast]
      refine (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_pow_le.trans ?_)
      rw [← Polynomial.C_1, Polynomial.natDegree_X_sub_C (1 : ℤ), mul_one]
    · simp
  have hf_sum : Polynomial.C ((1 - ratFuncQ) ^ d * ratFuncQFactorial Λ) * qOrderEhrPoly P lam =
      ∑ r : Fin (Λ + 1), Polynomial.C (intPolyToRatFunc (f r)) * Polynomial.X ^ (r : ℕ) := by
    rw [qOrderEhrPoly_def]; dsimp only
    rw [Finset.mul_sum]
    have hlhs :
        (∑ σ ∈ Order.jordanHolderSet P ω,
            Polynomial.C ((1 - ratFuncQ) ^ d * ratFuncQFactorial Λ) *
              (Polynomial.C (ratFuncQ ^ weightedComaj ω lam σ) *
                ∑ k : Fin (d + 1),
                  Polynomial.C
                      (partialFracCoeff
                          (fun j : Fin (d + 1) ↦ permWeightTail ω lam σ (j : ℕ)) k *
                        ratFuncQ ^ (-((σ.descentCount : ℤ) *
                          (permWeightTail ω lam σ (k : ℕ) : ℤ)))) *
                    (1 + (Polynomial.C ratFuncQ - 1) * Polynomial.X) ^
                      permWeightTail ω lam σ (k : ℕ))) =
          ∑ σ ∈ Order.jordanHolderSet P ω, ∑ k : Fin (d + 1),
            ∑ r ∈ Finset.range (permWeightTail ω lam σ (k : ℕ) + 1),
              Polynomial.C (intPolyToRatFunc (c σ k *
                  ((permWeightTail ω lam σ (k : ℕ)).choose r : ℤ[X]) *
                  (Polynomial.X - 1) ^ r)) * Polynomial.X ^ r := by
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_assoc (Polynomial.C ((1 - ratFuncQ) ^ d * ratFuncQFactorial Λ)),
        ← mul_assoc (Polynomial.C (ratFuncQ ^ weightedComaj ω lam σ)),
        ← mul_assoc (Polynomial.C ((1 - ratFuncQ) ^ d * ratFuncQFactorial Λ)),
        ← Polynomial.C_mul, ← Polynomial.C_mul, hc_eq σ k,
        one_add_C_sub_one_mul_X_pow_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [← mul_assoc, ← Polynomial.C_mul, ← map_mul intPolyToRatFunc, mul_assoc (c σ k)]
    rw [hlhs]
    have hrhs_split :
        (∑ r : Fin (Λ + 1), Polynomial.C (intPolyToRatFunc (f r)) * Polynomial.X ^ (r : ℕ)) =
          ∑ σ ∈ Order.jordanHolderSet P ω, ∑ k : Fin (d + 1),
            ∑ r ∈ Finset.range (Λ + 1),
              if r ≤ permWeightTail ω lam σ (k : ℕ) then
                Polynomial.C (intPolyToRatFunc (c σ k *
                    ((permWeightTail ω lam σ (k : ℕ)).choose r : ℤ[X]) *
                    (Polynomial.X - 1) ^ r)) * Polynomial.X ^ r
              else 0 := by
      simp_rw [f, map_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun r _ ↦ by split_ifs <;> simp
    rw [hrhs_split]
    refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    have hle := permWeightTail_le_sum ω lam σ (k : ℕ)
    ext r; simp only [Finset.mem_filter, Finset.mem_range]; omega
  let u : Fin (Λ + 1) → ℤ[X] := fun i ↦ QAnalogue.polyQInt ℤ (i : ℕ)
  have hmulVec_dvd : ∀ i : Fin (Λ + 1),
      (1 - Polynomial.X : ℤ[X]) ^ d ∣ (Matrix.vandermonde u).mulVec f i := by
    intro i
    let countPoly : ℤ[X] :=
      ∑ z ∈ (Set.finite_coe_iff.mp (Order.finite_orderPolytopeLatticeSet P (i : ℕ))).toFinset,
        Polynomial.X ^ (∑ p : P, lam p * (z p).toNat)
    have hcount : intPolyToRatFunc countPoly = qOrderEhrCount P lam ratFuncQ (i : ℕ) := by
      rw [qOrderEhrCount_def]; simp [countPoly, map_sum, map_pow, intPolyToRatFunc_X]
    have hev_rat : intPolyToRatFunc ((Matrix.vandermonde u).mulVec f i) =
        intPolyToRatFunc ((1 - Polynomial.X : ℤ[X]) ^ d *
          QAnalogue.polyQFactorial ℤ Λ * countPoly) := by
      have hl : intPolyToRatFunc ((Matrix.vandermonde u).mulVec f i) =
          (Polynomial.C ((1 - ratFuncQ) ^ d * ratFuncQFactorial Λ) *
            qOrderEhrPoly P lam).eval (ratFuncQInt (i : ℕ)) := by
        rw [hf_sum, Polynomial.eval_finsetSum]
        change intPolyToRatFunc (∑ r : Fin (Λ + 1), Matrix.vandermonde u i r * f r) = _
        rw [map_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Matrix.vandermonde_apply, map_mul, map_pow, intPolyToRatFunc_polyQInt,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_comm]
      rw [hl, Polynomial.eval_mul, Polynomial.eval_C,
        qOrderEhrPoly_eval_ratFuncQInt P hlam (i : ℕ), ← hcount, map_mul, map_mul,
        map_pow, map_sub, map_one, intPolyToRatFunc_X, intPolyToRatFunc_polyQFactorial]
    exact ⟨QAnalogue.polyQFactorial ℤ Λ * countPoly, by
      rw [← mul_assoc]; exact intPolyToRatFunc_injective hev_rat⟩
  choose g hg_eq using fun r ↦ vandermonde_one_sub_X_pow_dvd d f hmulVec_dvd r
  have hg_deg : ∀ r : Fin (Λ + 1), (g r).natDegree ≤ Λ.choose 2 + (r : ℕ) := by
    intro r
    by_cases h0 : g r = 0
    · simp [h0]
    · have h1mX : ((1 - Polynomial.X : ℤ[X]) ^ d).natDegree = d := by
        have hmul : (1 - Polynomial.X : ℤ[X]) ^ d =
            Polynomial.C ((-1 : ℤ) ^ d) * (Polynomial.X - Polynomial.C 1) ^ d := by
          rw [map_pow, map_neg, map_one, ← mul_pow]; ring
        have hneC : Polynomial.C ((-1 : ℤ) ^ d) ≠ (0 : ℤ[X]) :=
          Polynomial.C_ne_zero.mpr (pow_ne_zero d (by decide))
        have hmon : (Polynomial.X - Polynomial.C (1 : ℤ)).Monic := Polynomial.monic_X_sub_C 1
        rw [hmul, Polynomial.natDegree_mul hneC (hmon.pow d).ne_zero, Polynomial.natDegree_C,
          zero_add, hmon.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
      have h1mX_ne : (1 - Polynomial.X : ℤ[X]) ^ d ≠ 0 := fun hz ↦ by
        have := congrArg (Polynomial.eval (0 : ℤ)) hz; simp at this
      have hm := Polynomial.natDegree_mul h1mX_ne h0
      rw [← hg_eq r, h1mX] at hm
      have hb := hf_deg r; omega
  have hmain : Polynomial.C (ratFuncQFactorial Λ) * qOrderEhrPoly P lam =
      ∑ r : Fin (Λ + 1), Polynomial.C (intPolyToRatFunc (g r)) * Polynomial.X ^ (r : ℕ) := by
    have hne : Polynomial.C ((1 - ratFuncQ) ^ d) ≠ (0 : Polynomial (RatFunc ℚ)) :=
      Polynomial.C_ne_zero.mpr
        (pow_ne_zero d (by simpa using one_sub_ratFuncQ_pow_ne_zero Nat.one_pos))
    apply mul_left_cancel₀ hne
    rw [← mul_assoc, ← Polynomial.C_mul, hf_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [hg_eq r, ← mul_assoc, ← Polynomial.C_mul]
    simp [map_mul, map_pow, map_sub, map_one, intPolyToRatFunc_X]
  by_cases hm : m < Λ + 1
  · refine ⟨g ⟨m, hm⟩, hg_deg ⟨m, hm⟩, ?_⟩
    rw [← Polynomial.coeff_C_mul, hmain, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single ⟨m, hm⟩
      (fun r _ hr ↦ by simp [show m ≠ (r : ℕ) from fun h ↦ hr (Fin.ext h.symm)])
      (fun hmem ↦ absurd (Finset.mem_univ _) hmem)]
    simp
  · refine ⟨0, by simp, ?_⟩
    have hlt : (Polynomial.C (ratFuncQFactorial Λ) * qOrderEhrPoly P lam).natDegree < m :=
      (Polynomial.natDegree_C_mul_le _ _).trans_lt
        ((qOrderEhrPoly_natDegree_le P lam).trans_lt (by omega))
    rw [← Polynomial.coeff_C_mul, Polynomial.coeff_eq_zero_of_natDegree_lt hlt, map_zero]

/-- Coefficient-wise $[\Lambda]_q!$-integrality of the closed $q$-Ehrhart polynomial
(`lem:ehrpolcoeff`). -/
theorem qOrderEhrPoly_coeff_mul_qFactorial_mem_intPoly
    (P : Type*) [PartialOrder P] [Fintype P] {lam : P → ℕ} (hlam : ∀ p : P, 0 < lam p)
    (m : ℕ) :
    ∃ g : ℤ[X], ratFuncQFactorial (∑ p : P, lam p) * (qOrderEhrPoly P lam).coeff m =
      intPolyToRatFunc g :=
  let ⟨g, _, hg⟩ := qOrderEhrPoly_coeff_mul_qFactorial_mem_intPoly_with_deg P hlam m
  ⟨g, hg⟩

private lemma qOrderEhrPoly_mul_qFactorial_eq_sum_intPoly
    (P : Type*) [PartialOrder P] [Fintype P] {lam : P → ℕ} (hlam : ∀ p : P, 0 < lam p) :
    ∃ g : ℕ → ℤ[X],
      (∀ m : ℕ, (g m).natDegree ≤ (∑ p : P, lam p).choose 2 + m) ∧
      Polynomial.C (ratFuncQFactorial (∑ p : P, lam p)) * qOrderEhrPoly P lam =
        ∑ m ∈ Finset.range ((∑ p : P, lam p) + 1),
          Polynomial.C (intPolyToRatFunc (g m)) * Polynomial.X ^ m := by
  let Λ := ∑ p : P, lam p
  choose g hg_deg hg using qOrderEhrPoly_coeff_mul_qFactorial_mem_intPoly_with_deg P hlam
  refine ⟨g, hg_deg, ?_⟩
  ext m
  rw [Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hm : m < Λ + 1
  · rw [Finset.sum_eq_single m (fun r _ hr ↦ by simp [hr.symm])
      (fun hmem ↦ absurd (Finset.mem_range.mpr hm) hmem)]
    simp [hg m]
  · have hlt : (qOrderEhrPoly P lam).natDegree < m :=
      (qOrderEhrPoly_natDegree_le P lam).trans_lt (by omega)
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, mul_zero, Finset.sum_eq_zero]
    intro r hr
    have hrlt := Finset.mem_range.mp hr
    simp [show m ≠ r by omega]

/-- Polynomial-level $[\Lambda]_q!$-integrality of `qOrderEhrPoly` (`lem:ehrpolcoeff`):
$[\Lambda]_q! \, \widetilde{\mathrm{ehr}}_{\mathcal{O}(P)}^\lambda(q, x) \in \mathbb{Z}[q][x]$. -/
theorem qOrderEhrPoly_mul_qFactorial_eq_map_intPoly
    (P : Type*) [PartialOrder P] [Fintype P] {lam : P → ℕ} (hlam : ∀ p : P, 0 < lam p) :
    ∃ F : Polynomial ℤ[X],
      Polynomial.C (ratFuncQFactorial (∑ p : P, lam p)) * qOrderEhrPoly P lam =
        F.map intPolyToRatFunc := by
  obtain ⟨g, _, hg⟩ := qOrderEhrPoly_mul_qFactorial_eq_sum_intPoly P hlam
  refine ⟨∑ m ∈ Finset.range ((∑ p : P, lam p) + 1), Polynomial.C (g m) * Polynomial.X ^ m, ?_⟩
  simpa [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
    Polynomial.map_X] using hg

/-- Polynomial-level $[\Lambda]_q!$-integrality of `openQOrderEhrPoly` (`lem:ehrpolcoeff`):
$[\Lambda]_q! \, \widetilde{\mathrm{ehr}}_{\mathcal{O}(P)^\circ}^\lambda(q, x) \in
\mathbb{Z}[q][x]$. -/
theorem openQOrderEhrPoly_mul_qFactorial_eq_map_intPoly
    (P : Type*) [PartialOrder P] [Fintype P] {lam : P → ℕ} (hlam : ∀ p : P, 0 < lam p) :
    ∃ F : Polynomial ℤ[X],
      Polynomial.C (ratFuncQFactorial (∑ p : P, lam p)) * openQOrderEhrPoly P lam =
        F.map intPolyToRatFunc := by
  let d := Fintype.card P
  let Λ := ∑ p : P, lam p
  obtain ⟨g, hg_deg, hclosed⟩ := qOrderEhrPoly_mul_qFactorial_eq_sum_intPoly P hlam
  have hmap_comp := congrArg (fun p : Polynomial (RatFunc ℚ) ↦
    Polynomial.C (ratFuncQ ^ (Λ.choose 2) * (-1 : RatFunc ℚ) ^ d) *
      (p.map invQ.toRingHom).comp (-Polynomial.C ratFuncQ * Polynomial.X)) hclosed
  have hlhs : Polynomial.C (ratFuncQ ^ (Λ.choose 2) * (-1 : RatFunc ℚ) ^ d) *
      ((Polynomial.C (ratFuncQFactorial Λ) * qOrderEhrPoly P lam).map invQ.toRingHom).comp
        (-Polynomial.C ratFuncQ * Polynomial.X) =
      Polynomial.C (ratFuncQFactorial Λ) * openQOrderEhrPoly P lam := by
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.mul_comp, Polynomial.C_comp,
      openQOrderEhrPoly_def, ← mul_assoc, ← mul_assoc, ← Polynomial.C_mul, ← Polynomial.C_mul]
    congr 2
    change ratFuncQ ^ Λ.choose 2 * (-1 : RatFunc ℚ) ^ d * invQ (ratFuncQFactorial Λ) = _
    rw [mul_right_comm, ratFuncQ_pow_mul_invQ_qFactorial Λ]
  have hrhs : Polynomial.C (ratFuncQ ^ (Λ.choose 2) * (-1 : RatFunc ℚ) ^ d) *
      ((∑ m ∈ Finset.range (Λ + 1),
          Polynomial.C (intPolyToRatFunc (g m)) * Polynomial.X ^ m).map invQ.toRingHom).comp
        (-Polynomial.C ratFuncQ * Polynomial.X) =
      (∑ m ∈ Finset.range (Λ + 1),
          Polynomial.C ((-1 : ℤ[X]) ^ (d + m) * (g m).reflect (Λ.choose 2 + m)) *
            Polynomial.X ^ m).map intPolyToRatFunc := by
    rw [Polynomial.map_sum, Polynomial.sum_comp, Finset.mul_sum, Polynomial.map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hpow : (-Polynomial.C ratFuncQ * Polynomial.X) ^ m =
        Polynomial.C ((-1 : RatFunc ℚ) ^ m * ratFuncQ ^ m) * Polynomial.X ^ m := by
      rw [show -Polynomial.C ratFuncQ * Polynomial.X =
          Polynomial.C (-1 * ratFuncQ) * Polynomial.X by simp, mul_pow, ← Polynomial.C_pow,
        mul_pow]
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
      Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
      hpow, ← mul_assoc, ← mul_assoc, ← Polynomial.C_mul, ← Polynomial.C_mul]
    congr 1
    change Polynomial.C (ratFuncQ ^ Λ.choose 2 * (-1 : RatFunc ℚ) ^ d *
        invQ (intPolyToRatFunc (g m)) * ((-1 : RatFunc ℚ) ^ m * ratFuncQ ^ m)) = _
    congr 1
    calc
      ratFuncQ ^ Λ.choose 2 * (-1 : RatFunc ℚ) ^ d * invQ (intPolyToRatFunc (g m)) *
          ((-1 : RatFunc ℚ) ^ m * ratFuncQ ^ m)
          = (-1 : RatFunc ℚ) ^ (d + m) * (ratFuncQ ^ (Λ.choose 2 + m) *
              invQ (intPolyToRatFunc (g m))) := by rw [pow_add, pow_add]; ring
      _ = (-1 : RatFunc ℚ) ^ (d + m) * intPolyToRatFunc ((g m).reflect (Λ.choose 2 + m)) := by
            rw [invQ_intPolyToRatFunc_mul_pow (hg_deg m)]
      _ = intPolyToRatFunc ((-1 : ℤ[X]) ^ (d + m) * (g m).reflect (Λ.choose 2 + m)) := by
            simp [map_mul, map_pow]
  exact ⟨_, hlhs.symm.trans (hmap_comp.trans hrhs)⟩

/-- Coefficient-wise $[\Lambda]_q!$-integrality of the open $q$-Ehrhart polynomial
(`lem:ehrpolcoeff` for $\mathcal{O}(P)^\circ$). -/
theorem openQOrderEhrPoly_coeff_mul_qFactorial_mem_intPoly
    (P : Type*) [PartialOrder P] [Fintype P] {lam : P → ℕ} (hlam : ∀ p : P, 0 < lam p)
    (m : ℕ) :
    ∃ g : ℤ[X], ratFuncQFactorial (∑ p : P, lam p) * (openQOrderEhrPoly P lam).coeff m =
      intPolyToRatFunc g := by
  obtain ⟨F, hF⟩ := openQOrderEhrPoly_mul_qFactorial_eq_map_intPoly P hlam
  refine ⟨F.coeff m, ?_⟩
  rw [← Polynomial.coeff_C_mul, hF, Polynomial.coeff_map]

end Integrality

end Papers.arxiv_2403_19573
