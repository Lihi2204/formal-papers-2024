module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taisuke Hosaka, Etsuo Segawa, "Pulsation of
   quantum walk on Johnson graph", arXiv:2411.01468 (v1), https://arxiv.org/abs/2411.01468.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_01468.Perturbation

import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic

/-!
# Equivalence of Recursive Rayleigh--Schrödinger and Kato Trace Coefficients

Proves `(katoSeriesPair k m n).1 = katoEigenCoeff k m n` (`\eqref{eq: lambda}`) for the simple
eigenvalue `1` of `perturbT0 k` from Section 4 (`\label{sec_proof}`, lines 819--845) of Taisuke
Hosaka and Etsuo Segawa, *Pulsation of quantum walk on Johnson graph* (`arXiv:2411.01468v1`).

## Main declarations

- `katoVecCoeff`, `katoScalarCoeff`, `katoSeriesPair_cauchy_coeff`: zero-padded formal power-series
  coefficients and Cauchy-product recurrence.
- `katoSeriesPair_fst_eq_katoEigenCoeff`: equality `(katoSeriesPair k m n).1 = katoEigenCoeff k m n`
  for `1 ≤ k` and `1 ≤ n` via the formal Laurent-series resolvent trace identity.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_01468

open scoped Matrix BigOperators PowerSeries LaurentSeries

/-- Zero-padded eigenvector power-series coefficient `u^{(n)}` (`u^{(0)} = [1, …, 1]ᵀ`). -/
noncomputable def katoVecCoeff (k : ℕ) (m : ℝ) (n : ℕ) : Fin (k + 1) → ℝ :=
  if n = 0 then (fun _ ↦ 1) else (katoSeriesPair k m n).2

/-- Definitional expansion of `katoVecCoeff`. -/
theorem katoVecCoeff_def (k : ℕ) (m : ℝ) (n : ℕ) :
    katoVecCoeff k m n = if n = 0 then (fun _ ↦ 1) else (katoSeriesPair k m n).2 := rfl

/-- Zero-padded eigenvalue power-series coefficient `λ^{(n)}` (`λ^{(0)} = 1`). -/
noncomputable def katoScalarCoeff (k : ℕ) (m : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 1 else (katoSeriesPair k m n).1

/-- Definitional expansion of `katoScalarCoeff`. -/
theorem katoScalarCoeff_def (k : ℕ) (m : ℝ) (n : ℕ) :
    katoScalarCoeff k m n = if n = 0 then 1 else (katoSeriesPair k m n).1 := rfl

/-- Order-by-order Cauchy-product relation
`∑_{q = 0}^N T^{(q)} u^{(N - q)} = ∑_{r = 0}^N λ^{(r)} u^{(N - r)}` satisfied by
`katoSeriesPair k m`. -/
theorem katoSeriesPair_cauchy_coeff {k : ℕ} (hk : 1 ≤ k) (m : ℝ) (N : ℕ) :
    ∑ q ∈ Finset.range (N + 1), katoTMat k m q *ᵥ katoVecCoeff k m (N - q) =
      ∑ r ∈ Finset.range (N + 1), katoScalarCoeff k m r • katoVecCoeff k m (N - r) := by
  rcases N with _ | n
  · simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, katoTMat_def, katoVecCoeff,
      katoScalarCoeff]
    have heig := perturbT0_mulVec_rightEigvecT0 hk (Fin.last k)
    rw [rightEigvecT0_last] at heig
    have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    simp only [Fin.val_last, div_self hk0] at heig
    exact heig
  · conv_lhs => rw [Finset.sum_range_succ']
    conv_rhs => rw [Finset.sum_range_succ', Finset.sum_range_succ]
    simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub, Nat.sub_self, katoVecCoeff,
      katoScalarCoeff, ↓reduceIte]
    have hq_eq : ∑ q ∈ Finset.range (n + 1),
        katoTMat k m (q + 1) *ᵥ
          (if n - q = 0 then (fun _ ↦ (1 : ℝ)) else (katoSeriesPair k m (n - q)).2) =
        ∑ q ∈ Finset.Icc 1 (n + 1),
          katoTMat k m q *ᵥ
            (if n + 1 - q = 0 then (fun _ ↦ (1 : ℝ)) else (katoSeriesPair k m (n + 1 - q)).2) := by
      refine Finset.sum_nbij (fun q ↦ q + 1)
        (fun q hq ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hq; omega⟩)
        (fun _ _ _ _ h ↦ by dsimp only at h; omega)
        (fun q hq ↦ ⟨q - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hq; omega),
          by have := Finset.mem_Icc.mp hq; dsimp only; omega⟩)
        (fun q _ ↦ by simp)
    have hr_eq : ∑ r ∈ Finset.range n,
        (if r + 1 = 0 then (1 : ℝ) else (katoSeriesPair k m (r + 1)).1) •
          (if n - r = 0 then (fun _ ↦ (1 : ℝ)) else (katoSeriesPair k m (n - r)).2) =
        ∑ r ∈ Finset.Icc 1 n,
          (katoSeriesPair k m r).1 • (katoSeriesPair k m (n + 1 - r)).2 := by
      refine Finset.sum_nbij (fun r ↦ r + 1)
        (fun r hr ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hr; omega⟩)
        (fun _ _ _ _ h ↦ by dsimp only at h; omega)
        (fun r hq ↦ ⟨r - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hq; omega),
          by have := Finset.mem_Icc.mp hq; dsimp only; omega⟩)
        (fun r hr ↦ by have := Finset.mem_range.mp hr; simp [show n - r ≠ 0 by omega])
    rw [hq_eq, hr_eq]
    set S := reducedResolventT0 k
    set R_vec : Fin (k + 1) → ℝ :=
      ∑ r ∈ Finset.Icc 1 n, (katoSeriesPair k m r).1 • (katoSeriesPair k m (n + 1 - r)).2
    set Q_vec : Fin (k + 1) → ℝ :=
      ∑ q ∈ Finset.Icc 1 (n + 1),
        katoTMat k m q *ᵥ
          (if n + 1 - q = 0 then (fun _ ↦ (1 : ℝ)) else (katoSeriesPair k m (n + 1 - q)).2)
    have hu_succ : (katoSeriesPair k m (n + 1)).2 = S *ᵥ (R_vec - Q_vec) := by
      rw [katoSeriesPair_succ]
      simp only [R_vec, Q_vec, S, Matrix.mulVec_sub, Matrix.mulVec_sum, Matrix.mulVec_smul]
    have hlam_succ : (katoSeriesPair k m (n + 1)).1 =
        dotProduct (Pi.single (Fin.last k) 1) Q_vec := by
      rw [katoSeriesPair_succ]
      simp only [Q_vec, dotProduct_sum]
    have hR_last : dotProduct (Pi.single (Fin.last k) 1) R_vec = 0 := by
      simp only [R_vec, dotProduct_sum, dotProduct_smul, single_dotProduct, one_mul, smul_eq_mul]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      rw [katoSeriesPair_last_eq_zero hk m (n + 1 - x), mul_zero]
    have hTS : (perturbT0 k - 1) *ᵥ (katoSeriesPair k m (n + 1)).2 =
        (R_vec - Q_vec) -
          (dotProduct (Pi.single (Fin.last k) 1) (R_vec - Q_vec)) • (fun _ ↦ 1) := by
      rw [hu_succ, Matrix.mulVec_mulVec, perturbT0_sub_one_mul_reducedResolventT0 hk,
        Matrix.sub_mulVec, Matrix.one_mulVec]
      congr 1; ext i; simp [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, hR_last, zero_sub, ← hlam_succ,
      neg_smul, sub_neg_eq_add] at hTS
    have h0 : perturbT0 k *ᵥ (katoSeriesPair k m (n + 1)).2 + Q_vec =
        (R_vec + (katoSeriesPair k m (n + 1)).2) +
          (katoSeriesPair k m (n + 1)).1 • (fun _ ↦ 1) := by
      ext i; have hi := congrFun hTS i
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢; linarith
    simp only [katoTMat_def, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, one_smul]
    ext i; have hi := congrFun h0 i; simp only [Pi.add_apply] at hi ⊢; linarith

private noncomputable def formalTMat (k : ℕ) (m : ℝ) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ⟦X⟧ :=
  Matrix.of fun i j ↦ PowerSeries.mk fun n ↦ katoTMat k m n i j

private noncomputable def formalVec (k : ℕ) (m : ℝ) : Fin (k + 1) → ℝ⟦X⟧ :=
  fun i ↦ PowerSeries.mk fun n ↦ katoVecCoeff k m n i

private noncomputable def formalLam (k : ℕ) (m : ℝ) : ℝ⟦X⟧ :=
  PowerSeries.mk fun n ↦ katoScalarCoeff k m n

private lemma formalTMat_mulVec_formalVec {k : ℕ} (hk : 1 ≤ k) (m : ℝ) :
    formalTMat k m *ᵥ formalVec k m = formalLam k m • formalVec k m := by
  ext i N
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, map_sum,
    PowerSeries.coeff_mul, formalTMat, formalVec, formalLam, Matrix.of_apply, PowerSeries.coeff_mk]
  have hN := congrFun (katoSeriesPair_cauchy_coeff hk m N) i
  simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hN ⊢
  rw [Finset.sum_comm]
  exact hN

private lemma formalVec_last {k : ℕ} (hk : 1 ≤ k) (m : ℝ) :
    formalVec k m (Fin.last k) = 1 := by
  ext N
  simp only [formalVec, PowerSeries.coeff_mk, katoVecCoeff]
  rcases N with _ | n
  · simp
  · simp [katoSeriesPair_last_eq_zero hk]

private lemma formalLam_constantCoeff (k : ℕ) (m : ℝ) :
    PowerSeries.constantCoeff (formalLam k m) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp [formalLam, katoScalarCoeff]

private lemma formalTMat_map_constantCoeff (k : ℕ) (m : ℝ) :
    (formalTMat k m).map PowerSeries.constantCoeff = perturbT0 k := by
  ext i j
  rw [Matrix.map_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp [formalTMat, katoTMat_def]

private lemma matrix_charpoly_map {n : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (M : Matrix (Fin n) (Fin n) R) :
    (M.map f).charpoly = M.charpoly.map f := by
  rw [Matrix.charpoly, Matrix.charpoly, ← Polynomial.coe_mapRingHom, RingHom.map_det]
  congr 1; ext i j
  by_cases hij : i = j <;> simp [Matrix.charmatrix, Matrix.map_apply, hij]

private lemma derivative_finset_prod {ι R : Type*} [DecidableEq ι] [CommRing R]
    (s : Finset ι) (f : ι → Polynomial R) :
    (∏ i ∈ s, f i).derivative =
      ∑ i ∈ s, (f i).derivative * ∏ j ∈ s.erase i, f j := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Polynomial.derivative_mul, ih, Finset.sum_insert ha,
      Finset.erase_insert ha, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hne : i ≠ a := ne_of_mem_of_not_mem hi ha
    rw [Finset.erase_insert_of_ne hne.symm, Finset.prod_insert (by simp [ha])]
    ring

private lemma exists_charpoly_quotient {k : ℕ} (hk : 1 ≤ k) (m : ℝ) :
    ∃ Q : Polynomial ℝ⟦X⟧,
      (formalTMat k m).charpoly = (Polynomial.X - Polynomial.C (formalLam k m)) * Q ∧
        (Q.map PowerSeries.constantCoeff).eval 1 ≠ 0 := by
  have heig : ((formalLam k m • (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ⟦X⟧) -
      formalTMat k m) *ᵥ formalVec k m) = 0 := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      formalTMat_mulVec_formalVec hk m, sub_self]
  have hdet : (formalLam k m • (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ⟦X⟧) -
      formalTMat k m).det = 0 := by
    have hsmul := Matrix.det_smul_eq_zero_of_sum_smul_eq_zero
      (formalLam k m • (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ⟦X⟧) - formalTMat k m)
      (fun i ↦ congrFun heig i) (Fin.last k)
    rw [formalVec_last hk m, smul_eq_mul, mul_one] at hsmul
    exact hsmul
  have hroot : (formalTMat k m).charpoly.IsRoot (formalLam k m) := by
    rw [Polynomial.IsRoot, Matrix.charpoly, ← Polynomial.coe_evalRingHom, RingHom.map_det]
    have hmap : (RingHom.mapMatrix (Polynomial.evalRingHom (formalLam k m)))
        (Matrix.charmatrix (formalTMat k m)) =
        formalLam k m • (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ⟦X⟧) - formalTMat k m := by
      ext i j
      by_cases hij : i = j <;>
        simp [Matrix.charmatrix, Matrix.sub_apply, Matrix.smul_apply, hij]
    rw [hmap]; exact hdet
  rcases Polynomial.dvd_iff_isRoot.mpr hroot with ⟨Q, hQ⟩
  refine ⟨Q, hQ, fun hQ1 ↦ ?_⟩
  have hP0 : (formalTMat k m).charpoly.map PowerSeries.constantCoeff = (perturbT0 k).charpoly := by
    rw [← matrix_charpoly_map, formalTMat_map_constantCoeff]
  have hfac0 := congrArg (Polynomial.map PowerSeries.constantCoeff) hQ
  rw [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
    formalLam_constantCoeff, hP0] at hfac0
  have hderiv := congrArg Polynomial.derivative hfac0
  rw [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
    Polynomial.derivative_C, sub_zero, one_mul] at hderiv
  have heval1 := congrArg (Polynomial.eval (1 : ℝ)) hderiv
  rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, sub_self, zero_mul, hQ1, add_zero] at heval1
  rw [charpoly_perturbT0 k, derivative_finset_prod, ← Polynomial.coe_evalRingHom, map_sum] at heval1
  simp only [Polynomial.coe_evalRingHom] at heval1
  have hsingle : ∑ i : Fin (k + 1),
      ((Polynomial.X - Polynomial.C ((i.1 : ℝ) / (k : ℝ))).derivative *
        ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C ((j.1 : ℝ) / (k : ℝ)))).eval 1 =
      ∏ j ∈ Finset.univ.erase (Fin.last k), (1 - (j.1 : ℝ) / (k : ℝ)) := by
    rw [Finset.sum_eq_single (Fin.last k)
      (fun i _ hi ↦ by
        rw [Polynomial.eval_mul, Polynomial.eval_prod]
        refine mul_eq_zero_of_right _ (Finset.prod_eq_zero
          (Finset.mem_erase.mpr ⟨hi.symm, Finset.mem_univ _⟩) ?_)
        simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Fin.val_last]
        rw [div_self (by positivity), sub_self])
      (fun h ↦ absurd (Finset.mem_univ _) h),
      Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C, sub_zero,
      one_mul, Polynomial.eval_prod]
    exact Finset.prod_congr rfl fun j _ ↦ by simp
  rw [hsingle] at heval1
  have hne : ∏ j ∈ Finset.univ.erase (Fin.last k), (1 - (j.1 : ℝ) / (k : ℝ)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro j hj
    have hjlt : j.1 < k := lt_of_le_of_ne (Nat.le_of_lt_succ j.2)
      (fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h))
    have hlt1 : (j.1 : ℝ) / (k : ℝ) < 1 := (div_lt_one (by positivity)).mpr (by exact_mod_cast hjlt)
    linarith
  exact hne heval1

private noncomputable def zVar : ℝ⸨X⸩ := HahnSeries.single (1 : ℤ) (1 : ℝ)

private noncomputable def zInvVar : ℝ⸨X⸩ := HahnSeries.single (-1 : ℤ) (1 : ℝ)

private lemma zVar_mul_zInvVar : zVar * zInvVar = 1 := by
  simp [zVar, zInvVar]

private noncomputable def unperturbedResLaurent (k : ℕ) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ⸨X⸩ :=
  Matrix.of fun i j ↦ HahnSeries.ofSuppBddBelow
    (fun d : ℤ ↦ if -1 ≤ d then -(katoSMat k (Int.natAbs (d + 1)) i j) else 0)
    ⟨-1, fun d hd ↦ by
      by_contra hlt; push Not at hlt
      have hd' : ¬ (-1 ≤ d) := by omega
      simp [Function.mem_support, hd'] at hd⟩

private lemma unperturbedResLaurent_coeff (k : ℕ) (i j : Fin (k + 1)) (d : ℤ) :
    (unperturbedResLaurent k i j).coeff d =
      if -1 ≤ d then -(katoSMat k (Int.natAbs (d + 1)) i j) else 0 := rfl

private lemma coeff_zVar_mul (f : ℝ⸨X⸩) (d : ℤ) : (zVar * f).coeff d = f.coeff (d - 1) := by
  rw [← sub_add_cancel d 1, zVar, HahnSeries.coeff_single_mul_add, sub_add_cancel, one_mul]

private noncomputable def unperturbedOpLaurent (k : ℕ) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ⸨X⸩ :=
  (1 + zVar) • (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ⸨X⸩) -
    (perturbT0 k).map (algebraMap ℝ ℝ⸨X⸩)

private lemma unperturbedOpLaurent_mul_res {k : ℕ} (hk : 1 ≤ k) :
    unperturbedOpLaurent k * unperturbedResLaurent k = 1 := by
  ext i j d
  have hone_coeff : ∀ z : ℤ,
      ((1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ⸨X⸩) i j).coeff z =
        if i = j then (if z = 0 then 1 else 0) else 0 := fun z ↦ by
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij, HahnSeries.coeff_one]
  have hC_coeff : ∀ (c : ℝ) (f : ℝ⸨X⸩) (z : ℤ),
      ((algebraMap ℝ ℝ⸨X⸩) c * f).coeff z = c * f.coeff z := fun c f z ↦ by
    rw [show (algebraMap ℝ ℝ⸨X⸩) c = HahnSeries.single 0 c from HahnSeries.ofPowerSeries_C c,
      ← sub_add_cancel z 0, HahnSeries.coeff_single_mul_add, sub_zero, add_zero]
  simp only [unperturbedOpLaurent, Matrix.sub_mul, Matrix.smul_mul,
    Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, add_mul, one_mul, HahnSeries.coeff_sub,
    HahnSeries.coeff_add, coeff_zVar_mul]
  have hT0 : ((perturbT0 k).map (algebraMap ℝ ℝ⸨X⸩) * unperturbedResLaurent k) i j =
      ∑ r : Fin (k + 1), (algebraMap ℝ ℝ⸨X⸩) (perturbT0 k i r) * unperturbedResLaurent k r j := rfl
  rw [hT0, HahnSeries.coeff_sum]
  simp only [hC_coeff, unperturbedResLaurent_coeff, hone_coeff]
  by_cases hd_lt : d < -1
  · have h1 : ¬ (-1 ≤ d) := by omega
    have h2 : ¬ (-1 ≤ d - 1) := by omega
    simp [h1, h2, show d ≠ 0 by omega]
  · by_cases hd_eq1 : d = -1
    · subst hd_eq1
      have h1 : (-1 : ℤ) ≤ -1 := le_rfl
      have h2 : ¬ (-1 ≤ (-1 : ℤ) - 1) := by omega
      simp only [h1, h2, ↓reduceIte, add_zero, Int.add_left_neg, Int.natAbs_zero, katoSMat_def,
        Matrix.neg_apply, neg_neg, show (-1 : ℤ) ≠ 0 by omega, ite_self]
      have hT0_P : ∑ r : Fin (k + 1), perturbT0 k i r *
          (Matrix.vecMulVec (fun _ : Fin (k + 1) ↦ (1 : ℝ)) (Pi.single (Fin.last k) 1)) r j =
          (Matrix.vecMulVec (fun _ : Fin (k + 1) ↦ (1 : ℝ)) (Pi.single (Fin.last k) 1)) i j := by
        have hmat : perturbT0 k *
            Matrix.vecMulVec (fun _ : Fin (k + 1) ↦ (1 : ℝ)) (Pi.single (Fin.last k) 1) =
            Matrix.vecMulVec (fun _ : Fin (k + 1) ↦ (1 : ℝ)) (Pi.single (Fin.last k) 1) := by
          ext a b
          simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.single_apply, mul_ite, mul_zero,
            mul_one]
          split_ifs with hb
          · have heig := congrFun (perturbT0_mulVec_rightEigvecT0 hk (Fin.last k)) a
            rw [rightEigvecT0_last] at heig
            have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
            simp only [Fin.val_last, div_self hk0, one_smul, Matrix.mulVec, dotProduct, mul_one]
              at heig
            exact heig
          · simp
        exact congrFun (congrFun hmat i) j
      simp only [hT0_P]; ring
    · by_cases hd_eq0 : d = 0
      · subst hd_eq0
        have h1 : (-1 : ℤ) ≤ 0 := by omega
        simp only [h1, le_rfl, ↓reduceIte, zero_add, Int.natAbs_one, zero_sub, Int.add_left_neg,
          Int.natAbs_zero, katoSMat_def, pow_one, Matrix.neg_apply, neg_neg]
        have hTS := congrFun (congrFun (perturbT0_sub_one_mul_reducedResolventT0 hk) i) j
        simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.one_apply, sub_mul, ite_mul,
          one_mul, zero_mul, Finset.sum_sub_distrib] at hTS
        by_cases hij : i = j <;> simp [hij] at hTS ⊢ <;> linarith
      · have hd_pos : 1 ≤ d := by omega
        obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ d - 1)
        have hd_eq : d = (r : ℤ) + 1 := by omega
        subst hd_eq
        have h1 : (-1 : ℤ) ≤ (r : ℤ) + 1 := by omega
        have h2 : (-1 : ℤ) ≤ (r : ℤ) + 1 - 1 := by omega
        have hnat1 : Int.natAbs ((r : ℤ) + 1 + 1) = (r + 1) + 1 := by omega
        have hnat2 : Int.natAbs ((r : ℤ) + 1 - 1 + 1) = r + 1 := by omega
        simp only [h1, h2, ↓reduceIte, hnat1, hnat2, katoSMat_def,
          show (r : ℤ) + 1 ≠ 0 by omega, ite_self]
        have hP_S : Matrix.vecMulVec (fun _ : Fin (k + 1) ↦ (1 : ℝ)) (Pi.single (Fin.last k) 1) *
            reducedResolventT0 k = 0 := by
          ext a b
          simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, one_mul, Matrix.zero_apply]
          have hv := congrFun (vecMul_reducedResolventT0_last hk) b
          simpa [Matrix.vecMul, dotProduct] using hv
        have hTS_pow : (perturbT0 k - 1) * reducedResolventT0 k ^ (r + 1 + 1) =
            reducedResolventT0 k ^ (r + 1) := by
          calc (perturbT0 k - 1) * reducedResolventT0 k ^ (r + 1 + 1)
              = (perturbT0 k - 1) * (reducedResolventT0 k *
                  (reducedResolventT0 k * reducedResolventT0 k ^ r)) := by
                rw [pow_succ' _ (r + 1), pow_succ' _ r]
            _ = ((perturbT0 k - 1) * reducedResolventT0 k) *
                  (reducedResolventT0 k * reducedResolventT0 k ^ r) := by
                simp only [Matrix.mul_assoc]
            _ = (1 - Matrix.vecMulVec (fun _ ↦ (1 : ℝ)) (Pi.single (Fin.last k) 1)) *
                  (reducedResolventT0 k * reducedResolventT0 k ^ r) := by
                rw [perturbT0_sub_one_mul_reducedResolventT0 hk]
            _ = (reducedResolventT0 k -
                  Matrix.vecMulVec (fun _ ↦ (1 : ℝ)) (Pi.single (Fin.last k) 1) *
                    reducedResolventT0 k) * reducedResolventT0 k ^ r := by
                simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
            _ = reducedResolventT0 k ^ (r + 1) := by
                rw [hP_S, sub_zero, ← pow_succ']
        have hentry := congrFun (congrFun hTS_pow i) j
        simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.one_apply, sub_mul, ite_mul,
          one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ,
          ↓reduceIte] at hentry
        simp only [mul_neg, Finset.sum_neg_distrib]
        linarith

private lemma res_mul_unperturbedOpLaurent {k : ℕ} (hk : 1 ≤ k) :
    unperturbedResLaurent k * unperturbedOpLaurent k = 1 := by
  have hleft := unperturbedOpLaurent_mul_res hk
  have hdet : (unperturbedOpLaurent k).det * (unperturbedResLaurent k).det = 1 := by
    rw [← Matrix.det_mul, hleft, Matrix.det_one]
  have hunit : IsUnit (unperturbedOpLaurent k).det := IsUnit.of_mul_eq_one _ hdet
  have hsmul : (unperturbedOpLaurent k).det •
      (unperturbedResLaurent k * unperturbedOpLaurent k) =
      (unperturbedOpLaurent k).det • (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ⸨X⸩) := by
    rw [← Matrix.smul_mul, ← Matrix.adjugate_eq_det_smul_of_mul_eq_one hleft, Matrix.adjugate_mul]
  exact (hunit.smul_left_cancel).mp hsmul

private noncomputable def dZ : ℝ⸨X⸩ →ₗ[ℝ] ℝ⸨X⸩ := LaurentSeries.derivative ℝ

private lemma dZ_coeff (f : ℝ⸨X⸩) (d : ℤ) :
    (dZ f).coeff d = ((d : ℝ) + 1) * f.coeff (d + 1) := by
  simp only [dZ, LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff,
    Ring.choose_one_right, zsmul_eq_mul, Int.cast_add]
  norm_num

private lemma dZ_mul (f g : ℝ⸨X⸩) : dZ (f * g) = dZ f * g + f * dZ g := by
  rw [← LaurentSeries.single_order_mul_powerSeriesPart f,
    ← LaurentSeries.single_order_mul_powerSeriesPart g]
  set a := f.order; set b := g.order
  set f₀ := f.powerSeriesPart; set g₀ := g.powerSeriesPart
  have hsingle_deriv : ∀ (n : ℤ) (h : ℝ⟦X⟧),
      dZ (HahnSeries.single n (1 : ℝ) * (h : ℝ⸨X⸩)) =
        HahnSeries.single (n - 1) (n : ℝ) * (h : ℝ⸨X⸩) +
          HahnSeries.single n (1 : ℝ) * ((PowerSeries.derivative h : ℝ⟦X⟧) : ℝ⸨X⸩) := by
    intro n h; ext d
    simp only [HahnSeries.coeff_add, dZ_coeff]
    conv_lhs =>
      rw [show d + 1 = (d + 1 - n) + n by ring, HahnSeries.coeff_single_mul_add, one_mul]
    conv_rhs =>
      arg 1; rw [show d = (d - (n - 1)) + (n - 1) by ring, HahnSeries.coeff_single_mul_add]
    conv_rhs =>
      arg 2; rw [show d = (d - n) + n by ring, HahnSeries.coeff_single_mul_add, one_mul]
    simp only [PowerSeries.coeff_coe]
    split_ifs with h1 h2 h3
    · simp
    · omega
    · omega
    · omega
    · omega
    · omega
    · have hd_eq : d = n - 1 := by omega
      subst hd_eq; simp
    · have hnat : Int.natAbs (d + 1 - n) = Int.natAbs (d - n) + 1 := by omega
      have hnat' : Int.natAbs (d - (n - 1)) = Int.natAbs (d - n) + 1 := by omega
      rw [hnat, hnat', PowerSeries.coeff_derivative]
      have habs : ((Int.natAbs (d - n) : ℕ) : ℤ) = d - n :=
        Int.ofNat_natAbs_of_nonneg (by omega)
      have hreal : ((Int.natAbs (d - n) : ℕ) : ℝ) = (d : ℝ) - (n : ℝ) := by
        simpa [Int.cast_sub] using congrArg (Int.cast (R := ℝ)) habs
      rw [show ((Int.natAbs (d - n) : ℝ) + 1) = (d : ℝ) + 1 - (n : ℝ) by linarith]; ring
  have hrearr : HahnSeries.single a (1 : ℝ) * (f₀ : ℝ⸨X⸩) *
      (HahnSeries.single b (1 : ℝ) * (g₀ : ℝ⸨X⸩)) =
      HahnSeries.single (a + b) (1 : ℝ) * ((f₀ * g₀ : ℝ⟦X⟧) : ℝ⸨X⸩) := by
    rw [map_mul, ← mul_one (1 : ℝ), ← HahnSeries.single_mul_single,
      mul_comm (f₀ : ℝ⸨X⸩) (g₀ : ℝ⸨X⸩)]
    ac_rfl
  rw [hrearr, hsingle_deriv, Derivation.leibniz]
  simp only [smul_eq_mul, map_add, map_mul, hsingle_deriv, add_mul, mul_add]
  have hs1 : HahnSeries.single (a + b - 1) ((a + b : ℤ) : ℝ) =
      HahnSeries.single (a - 1) (a : ℝ) * HahnSeries.single b (1 : ℝ) +
        HahnSeries.single a (1 : ℝ) * HahnSeries.single (b - 1) (b : ℝ) := by
    rw [HahnSeries.single_mul_single, HahnSeries.single_mul_single, mul_one, one_mul,
      show a - 1 + b = a + b - 1 by ring, show a + (b - 1) = a + b - 1 by ring,
      ← HahnSeries.single_add, Int.cast_add]
  have hs2 : HahnSeries.single (a + b) (1 : ℝ) =
      HahnSeries.single a (1 : ℝ) * HahnSeries.single b (1 : ℝ) := by
    rw [HahnSeries.single_mul_single, mul_one]
  rw [hs1, hs2]; ring

private noncomputable def dZMat {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ⸨X⸩) :
    Matrix (Fin n) (Fin n) ℝ⸨X⸩ :=
  M.map dZ

private lemma dZMat_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ⸨X⸩) :
    dZMat (A * B) = dZMat A * B + A * dZMat B := by
  ext i j
  simp only [dZMat, Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, map_sum, dZ_mul,
    Finset.sum_add_distrib]

private lemma dZMat_unperturbedResLaurent {k : ℕ} (hk : 1 ≤ k) :
    dZMat (unperturbedResLaurent k) = -(unperturbedResLaurent k ^ 2) := by
  have h0 := congrArg dZMat (unperturbedOpLaurent_mul_res hk)
  have h1 : dZMat (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ⸨X⸩) = 0 := by
    ext i j d
    simp only [dZMat, Matrix.map_apply, Matrix.one_apply, Matrix.zero_apply, apply_ite, map_zero,
      HahnSeries.coeff_zero]
    split_ifs
    · simp only [dZ_coeff, HahnSeries.coeff_one, mul_ite, mul_one, mul_zero, ite_eq_right_iff]
      intro h; have : d = -1 := by omega
      subst this; norm_num
    · rfl
  have hM0 : dZMat (unperturbedOpLaurent k) = 1 := by
    have hs_coeff : ∀ (a : ℤ) (r : ℝ) (z : ℤ),
        (HahnSeries.single a r).coeff z = if a = z then r else 0 := fun a r z ↦ by
      rw [← mul_one (HahnSeries.single a r), ← sub_add_cancel z a, HahnSeries.coeff_single_mul_add]
      by_cases haz : a = z <;> simp [haz, sub_eq_zero, eq_comm]
    have halg : ∀ (r : ℝ) (z : ℤ), ((algebraMap ℝ ℝ⸨X⸩) r).coeff z = if z = 0 then r else 0 :=
      fun r z ↦ by
        rw [show (algebraMap ℝ ℝ⸨X⸩) r = HahnSeries.single (0 : ℤ) r from
          HahnSeries.ofPowerSeries_C r, hs_coeff]
        simp [eq_comm]
    ext i j d
    dsimp only [dZMat, unperturbedOpLaurent]
    rw [Matrix.map_apply, dZ_coeff]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.map_apply,
      HahnSeries.coeff_sub, zVar, apply_ite, smul_eq_mul, mul_one, mul_zero]
    by_cases hij : i = j <;> simp only [hij, ↓reduceIte]
    · simp only [HahnSeries.coeff_add, HahnSeries.coeff_one, halg, hs_coeff]
      by_cases hd0 : d = 0
      · subst hd0; norm_num
      · by_cases hdm1 : d = -1
        · subst hdm1; norm_num
        · simp only [show d + 1 ≠ 0 by omega, show (1 : ℤ) ≠ d + 1 by omega, hd0, ↓reduceIte,
            add_zero, sub_self, mul_zero]
    · simp only [halg]
      by_cases hdm1 : d = -1
      · subst hdm1; norm_num
      · simp [show d + 1 ≠ 0 by omega]
  rw [dZMat_mul, hM0, Matrix.one_mul, h1] at h0
  have hmul := congrArg (fun M ↦ unperturbedResLaurent k * M) h0
  simp only [Matrix.mul_zero, Matrix.mul_add, ← Matrix.mul_assoc, res_mul_unperturbedOpLaurent hk,
    Matrix.one_mul] at hmul
  rw [← sq] at hmul
  exact eq_neg_of_add_eq_zero_right hmul

private noncomputable def pertOpB (k : ℕ) (m : ℝ) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ⸨X⸩⟦X⟧ :=
  Matrix.of fun i j ↦ PowerSeries.mk fun n ↦
    if n = 0 then (unperturbedOpLaurent k) i j else -algebraMap ℝ ℝ⸨X⸩ (katoTMat k m n i j)

private noncomputable def pertVecB (k : ℕ) (m : ℝ) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ⸨X⸩⟦X⟧ :=
  Matrix.of fun i j ↦ PowerSeries.mk fun n ↦
    if n = 0 then 0 else algebraMap ℝ ℝ⸨X⸩ (katoTMat k m n i j)

private lemma pertOpB_eq_sub (k : ℕ) (m : ℝ) :
    pertOpB k m = (unperturbedOpLaurent k).map PowerSeries.C - pertVecB k m := by
  ext i j n
  simp only [pertOpB, pertVecB, Matrix.sub_apply, Matrix.map_apply, map_sub]
  rcases n with _ | n <;> simp

private lemma pertVecB_constantCoeff_zero (k : ℕ) (m : ℝ) (i j : Fin (k + 1)) :
    PowerSeries.constantCoeff (pertVecB k m i j) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; simp [pertVecB]

private lemma coeff_pow_eq_zero_of_lt {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R⟦X⟧) (h0 : ∀ i j, PowerSeries.constantCoeff (M i j) = 0) :
    ∀ (p d : ℕ), d < p → ∀ i j, PowerSeries.coeff d ((M ^ p) i j) = 0 := by
  intro p; induction p with
  | zero => intro d hd; omega
  | succ p ih =>
    intro d hd i j
    rw [pow_succ, Matrix.mul_apply, map_sum]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun ab hab ↦ ?_
    have hab' : ab.1 + ab.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
    by_cases hb0 : ab.2 = 0
    · rw [hb0, PowerSeries.coeff_zero_eq_constantCoeff_apply, h0 r j, mul_zero]
    · rw [ih ab.1 (by omega) i r, zero_mul]

private noncomputable def neumannResB (k : ℕ) (m : ℝ) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ⸨X⸩⟦X⟧ :=
  let R₀ := (unperturbedResLaurent k).map PowerSeries.C
  let W := R₀ * pertVecB k m
  Matrix.of fun i j ↦ PowerSeries.mk fun n ↦
    ∑ p ∈ Finset.range (n + 1), PowerSeries.coeff n ((W ^ p * R₀) i j)

private lemma pertOpB_mul_neumannResB {k : ℕ} (hk : 1 ≤ k) (m : ℝ) :
    pertOpB k m * neumannResB k m = 1 := by
  let R₀ := (unperturbedResLaurent k).map PowerSeries.C
  let W := R₀ * pertVecB k m
  have hW0 : ∀ i j, PowerSeries.constantCoeff (W i j) = 0 := fun i j ↦ by
    simp only [W, R₀, Matrix.mul_apply, Matrix.map_apply, map_sum, map_mul,
      pertVecB_constantCoeff_zero, mul_zero, Finset.sum_const_zero]
  have hvan_pow : ∀ (p d : ℕ) (hdp : d < p) (a b : Fin (k + 1)),
      PowerSeries.coeff d ((W ^ p * R₀) a b) = 0 := by
    intro p d hdp a b
    rw [Matrix.mul_apply, map_sum]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun ab hab ↦ ?_
    have hab' : ab.1 + ab.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
    rw [coeff_pow_eq_zero_of_lt W hW0 p ab.1 (by omega) a r, zero_mul]
  have h1W : (1 - W) * neumannResB k m = R₀ := by
    ext i j n
    simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, map_sub]
    have hcoeff_neu_le : ∀ {d : ℕ} (hdn : d ≤ n) (a b : Fin (k + 1)),
        PowerSeries.coeff d (neumannResB k m a b) =
          ∑ p ∈ Finset.range (n + 1), PowerSeries.coeff d ((W ^ p * R₀) a b) := by
      intro d hdn a b
      simp only [neumannResB, Matrix.of_apply, PowerSeries.coeff_mk]
      refine Finset.sum_subset (Finset.range_mono (by omega : d + 1 ≤ n + 1)) fun p _ hpnot ↦ ?_
      have hdp : d < p := by simp only [Finset.mem_range, not_lt] at hpnot; omega
      exact hvan_pow p d hdp a b
    have hW_mul : PowerSeries.coeff n ((W * neumannResB k m) i j) =
        ∑ p ∈ Finset.range (n + 1), PowerSeries.coeff n ((W ^ (p + 1) * R₀) i j) := by
      rw [Matrix.mul_apply, map_sum]
      have hterm : ∀ r : Fin (k + 1),
          PowerSeries.coeff n (W i r * neumannResB k m r j) =
            ∑ p ∈ Finset.range (n + 1), PowerSeries.coeff n (W i r * (W ^ p * R₀) r j) := by
        intro r; rw [PowerSeries.coeff_mul]
        have h1 : ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal n,
            PowerSeries.coeff ab.1 (W i r) * PowerSeries.coeff ab.2 (neumannResB k m r j) =
            ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal n,
              ∑ p ∈ Finset.range (n + 1),
                PowerSeries.coeff ab.1 (W i r) * PowerSeries.coeff ab.2 ((W ^ p * R₀) r j) := by
          refine Finset.sum_congr rfl fun ab hab ↦ ?_
          have hab' : ab.1 + ab.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
          rw [hcoeff_neu_le (by omega : ab.2 ≤ n) r j, Finset.mul_sum]
        rw [h1, Finset.sum_comm]
        exact Finset.sum_congr rfl fun p _ ↦ (PowerSeries.coeff_mul _ _ _).symm
      simp_rw [hterm]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [pow_succ', Matrix.mul_assoc, Matrix.mul_apply, map_sum]
    rw [hcoeff_neu_le le_rfl i j, hW_mul, ← Finset.sum_sub_distrib,
      Finset.sum_range_sub' (fun p ↦ PowerSeries.coeff n ((W ^ p * R₀) i j)) (n + 1),
      hvan_pow (n + 1) n (by omega) i j, sub_zero, pow_zero, Matrix.one_mul]
  have hM0_R0 : (unperturbedOpLaurent k).map PowerSeries.C * R₀ = 1 := by
    ext i j n
    simp only [R₀, Matrix.mul_apply, Matrix.map_apply, ← map_mul, ← map_sum, PowerSeries.coeff_C]
    have h := congrFun (congrFun (unperturbedOpLaurent_mul_res hk) i) j
    simp only [Matrix.mul_apply] at h; rw [h]
    by_cases hij : i = j <;> by_cases hn0 : n = 0 <;> simp [hij, hn0, Matrix.one_apply]
  rw [pertOpB_eq_sub, sub_eq_add_neg,
    show (unperturbedOpLaurent k).map PowerSeries.C + -pertVecB k m =
      (unperturbedOpLaurent k).map PowerSeries.C * (1 - W) by
        rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hM0_R0, Matrix.one_mul,
          sub_eq_add_neg],
    Matrix.mul_assoc, h1W, hM0_R0]

private lemma polynomial_derivative_det {n : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin n) (Fin n) (Polynomial R)) :
    (M.det).derivative =
      ∑ i : Fin n, (M.updateRow i (fun j ↦ (M i j).derivative)).det := by
  simp only [Matrix.det_apply, Polynomial.derivative_sum, Units.smul_def, zsmul_eq_mul,
    ← Polynomial.C_eq_intCast, Polynomial.derivative_C_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [← Finset.mul_sum]; congr 1
  rw [derivative_finset_prod]
  conv_rhs => rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hupd : ∏ j : Fin n, (M.updateRow (σ i) (fun col ↦ (M (σ i) col).derivative)) (σ j) j =
      (M (σ i) i).derivative * ∏ j ∈ Finset.univ.erase i, M (σ j) j := by
    have hprod : ∏ x ∈ Finset.univ.erase i,
        (M.updateRow (σ i) (fun col ↦ (M (σ i) col).derivative)) (σ x) x =
        ∏ j ∈ Finset.univ.erase i, M (σ j) j :=
      Finset.prod_congr rfl fun j hj ↦ by
        have hne : σ j ≠ σ i := σ.injective.ne (Finset.mem_erase.mp hj).1
        rw [Matrix.updateRow_ne hne]
    rw [← Finset.mul_prod_erase (Finset.univ : Finset (Fin n))
        (fun j : Fin n ↦ (M.updateRow (σ i) (fun col ↦ (M (σ i) col).derivative)) (σ j) j)
        (Finset.mem_univ i),
      Matrix.updateRow_self, mul_comm, hprod, mul_comm]
  rw [hupd, mul_comm]

private lemma algebraMap_laurent_eq_single (c : ℝ) :
    (algebraMap ℝ ℝ⸨X⸩) c = HahnSeries.single (0 : ℤ) c :=
  HahnSeries.ofPowerSeries_C c

private lemma trace_adjugate_pertOpB {k : ℕ} (hk : 1 ≤ k) (m : ℝ) :
    ∃ (u₁ : ℝ⸨X⸩⟦X⟧ˣ) (r_reg : ℝ⸨X⸩⟦X⟧),
      (↑u₁ : ℝ⸨X⸩⟦X⟧) =
        (1 + PowerSeries.C zVar) - PowerSeries.map (algebraMap ℝ ℝ⸨X⸩) (formalLam k m) ∧
      (∀ n : ℕ, (PowerSeries.coeff n r_reg).coeff (-2) = 0) ∧
      (neumannResB k m).trace = (↑u₁⁻¹ : ℝ⸨X⸩⟦X⟧) + r_reg := by
  rcases exists_charpoly_quotient hk m with ⟨Q, hPQ, hQ1⟩
  let ι : ℝ⟦X⟧ →+* ℝ⸨X⸩⟦X⟧ := PowerSeries.map (algebraMap ℝ ℝ⸨X⸩)
  let T_B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ⸨X⸩⟦X⟧ := (formalTMat k m).map ι
  let lam_B : ℝ⸨X⸩⟦X⟧ := ι (formalLam k m)
  let y₀ : ℝ⸨X⸩⟦X⟧ := 1 + PowerSeries.C zVar
  have hy₀_sub : y₀ - lam_B =
      PowerSeries.C zVar * (1 - PowerSeries.C zInvVar * (lam_B - 1)) := by
    have h1 : PowerSeries.C zVar * PowerSeries.C zInvVar = (1 : ℝ⸨X⸩⟦X⟧) := by
      rw [← map_mul, zVar_mul_zInvVar, map_one]
    calc
      y₀ - lam_B = PowerSeries.C zVar - (lam_B - 1) := by dsimp only [y₀]; ring
      _ = PowerSeries.C zVar * 1 - (PowerSeries.C zVar * PowerSeries.C zInvVar) * (lam_B - 1) := by
            rw [mul_one, h1, one_mul]
      _ = PowerSeries.C zVar * (1 - PowerSeries.C zInvVar * (lam_B - 1)) := by ring
  have hlam_c0 : PowerSeries.constantCoeff (lam_B - 1) = 0 := by
    rw [map_sub, map_one, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [lam_B, ι, formalLam, katoScalarCoeff]
  rcases (show IsUnit (y₀ - lam_B) by
    rw [PowerSeries.isUnit_iff_constantCoeff, hy₀_sub, map_mul, map_sub, map_one, map_mul,
      PowerSeries.constantCoeff_C, hlam_c0, mul_zero, sub_zero, mul_one]
    exact Ne.isUnit (by simp [zVar])) with ⟨u₁, hu₁⟩
  let liftZ : ℝ⟦X⟧ →+* ℝ⸨X⸩ := HahnSeries.ofPowerSeries ℤ ℝ
  let lift : ℝ⟦X⟧⟦X⟧ →+* ℝ⸨X⸩⟦X⟧ := PowerSeries.map liftZ
  let y₀_Z : ℝ⟦X⟧⟦X⟧ := 1 + PowerSeries.C PowerSeries.X
  let ι_Z : ℝ⟦X⟧ →+* ℝ⟦X⟧⟦X⟧ := PowerSeries.map PowerSeries.C
  let Q_Z : Polynomial ℝ⟦X⟧⟦X⟧ := Q.map ι_Z
  rcases (show IsUnit (Q_Z.eval y₀_Z) by
    rw [PowerSeries.isUnit_iff_constantCoeff, PowerSeries.isUnit_iff_constantCoeff]
    have hc : PowerSeries.constantCoeff (PowerSeries.constantCoeff (Q_Z.eval y₀_Z)) =
        (Q.map PowerSeries.constantCoeff).eval 1 := by
      clear hPQ hQ1
      induction Q using Polynomial.induction_on' with
      | add p q ihp ihq =>
        simp only [Q_Z, Polynomial.map_add, Polynomial.eval_add, map_add, ihp, ihq]
      | monomial n a =>
        simp only [Q_Z, y₀_Z, ι_Z, Polynomial.map_monomial, Polynomial.eval_monomial, map_mul,
          map_pow, map_add, map_one, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X,
          add_zero, one_pow, mul_one]
        rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply
            (φ := (PowerSeries.map PowerSeries.C) a),
          PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply,
          PowerSeries.constantCoeff_C]
    rw [hc]; exact Ne.isUnit hQ1) with ⟨uQ_Z, huQ_Z⟩
  let r_reg_Z : ℝ⟦X⟧⟦X⟧ := Q_Z.derivative.eval y₀_Z * (↑uQ_Z⁻¹ : ℝ⟦X⟧⟦X⟧)
  let r_reg : ℝ⸨X⸩⟦X⟧ := lift r_reg_Z
  have hr_neg : ∀ n : ℕ, (PowerSeries.coeff n r_reg).coeff (-2) = 0 := fun n ↦ by
    simp only [r_reg, lift, PowerSeries.coeff_map, liftZ, PowerSeries.coeff_coe]; norm_num
  have hcomm_lift : lift.comp ((Polynomial.evalRingHom y₀_Z).comp (Polynomial.mapRingHom ι_Z)) =
      (Polynomial.evalRingHom y₀).comp (Polynomial.mapRingHom ι) := by
    refine Polynomial.ringHom_ext (fun r ↦ ?_) (by simp [lift, y₀_Z, y₀, liftZ, zVar])
    refine PowerSeries.ext fun d ↦ ?_
    simp only [lift, ι_Z, ι, liftZ, RingHom.coe_comp, Function.comp_apply,
      Polynomial.coe_mapRingHom, Polynomial.coe_evalRingHom, Polynomial.map_C,
      Polynomial.eval_C, PowerSeries.coeff_map, algebraMap_laurent_eq_single]
    simp
  have hQ_lift : lift (Q_Z.eval y₀_Z) = (Q.map ι).eval y₀ := by
    rw [← Polynomial.coe_evalRingHom, ← Polynomial.coe_evalRingHom]
    exact RingHom.congr_fun hcomm_lift Q
  have hQd_lift : lift (Q_Z.derivative.eval y₀_Z) = (Q.map ι).derivative.eval y₀ := by
    dsimp only [Q_Z]
    rw [← Polynomial.coe_evalRingHom, ← Polynomial.coe_evalRingHom,
      Polynomial.derivative_map, Polynomial.derivative_map]
    exact RingHom.congr_fun hcomm_lift Q.derivative
  have hPB : T_B.charpoly = (Polynomial.X - Polynomial.C lam_B) * (Q.map ι) := by
    rw [matrix_charpoly_map ι (formalTMat k m), hPQ, Polynomial.map_mul, Polynomial.map_sub,
      Polynomial.map_X, Polynomial.map_C]
  have hPB_deriv : T_B.charpoly.derivative =
      (Matrix.adjugate (Matrix.charmatrix T_B)).trace := by
    rw [Matrix.charpoly, polynomial_derivative_det]
    have hrow : ∀ i : Fin (k + 1),
        (Matrix.charmatrix T_B).updateRow i (fun j ↦ (Matrix.charmatrix T_B i j).derivative) =
        (Matrix.charmatrix T_B).updateRow i
          ((1 : Matrix (Fin (k + 1)) (Fin (k + 1)) (Polynomial ℝ⸨X⸩⟦X⟧)) i) := by
      intro i; congr 1; refine funext fun j ↦ ?_
      by_cases hij : i = j <;> simp [hij, Matrix.charmatrix, Matrix.one_apply]
    simp_rw [hrow]
    rw [Matrix.sum_det_updateRow_eq_trace_adjugate_mul, Matrix.mul_one]
  have hcharmat_eval :
      (Matrix.charmatrix T_B).map (Polynomial.evalRingHom y₀) = pertOpB k m := by
    ext i j n
    simp only [Matrix.charmatrix, Matrix.map_apply, Matrix.sub_apply,
      RingHom.mapMatrix_apply, Polynomial.coe_evalRingHom, apply_ite, Polynomial.eval_sub,
      Polynomial.eval_C, pertOpB, unperturbedOpLaurent,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, map_sub, T_B, ι, formalTMat, y₀]
    rcases n with _ | n
    · by_cases hij : i = j <;> simp [hij, katoTMat_def]
    · by_cases hij : i = j <;> simp [hij]
  have hadj_rel : Matrix.adjugate (pertOpB k m) * pertOpB k m =
      (T_B.charpoly.eval y₀) • (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ⸨X⸩⟦X⟧) := by
    have h := congrArg (RingHom.mapMatrix (Polynomial.evalRingHom y₀))
      (Matrix.adjugate_mul (Matrix.charmatrix T_B))
    rw [map_mul, RingHom.map_adjugate] at h
    change Matrix.adjugate ((Matrix.charmatrix T_B).map (Polynomial.evalRingHom y₀)) *
        (Matrix.charmatrix T_B).map (Polynomial.evalRingHom y₀) =
        ((Matrix.charmatrix T_B).det •
          (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) (Polynomial ℝ⸨X⸩⟦X⟧))).map
          (Polynomial.evalRingHom y₀) at h
    rw [hcharmat_eval] at h
    refine Matrix.ext fun i j ↦ ?_
    simpa [Matrix.smul_apply, Matrix.one_apply, apply_ite, Matrix.charpoly] using
      congrFun (congrFun h i) j
  have hadj_eq : Matrix.adjugate (pertOpB k m) = (T_B.charpoly.eval y₀) • neumannResB k m := by
    rw [← Matrix.mul_one (Matrix.adjugate (pertOpB k m)), ← pertOpB_mul_neumannResB hk m,
      ← Matrix.mul_assoc, hadj_rel, Matrix.smul_mul, Matrix.one_mul]
  have htr_eq : T_B.charpoly.derivative.eval y₀ =
      (T_B.charpoly.eval y₀) * (neumannResB k m).trace := by
    rw [hPB_deriv]
    have htr_map : (Matrix.adjugate (Matrix.charmatrix T_B)).trace.eval y₀ =
        (Matrix.adjugate (pertOpB k m)).trace := by
      have hadj_map : RingHom.mapMatrix (Polynomial.evalRingHom y₀)
          (Matrix.adjugate (Matrix.charmatrix T_B)) = Matrix.adjugate (pertOpB k m) := by
        rw [RingHom.map_adjugate]; exact congrArg Matrix.adjugate hcharmat_eval
      rw [← hadj_map]; simp [Matrix.trace, Matrix.diag, ← Polynomial.coe_evalRingHom, map_sum]
    rw [htr_map, hadj_eq, Matrix.trace_smul, smul_eq_mul]
  simp only [hPB, Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
    Polynomial.derivative_C, sub_zero, one_mul, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, ← hu₁, ← hQ_lift, ← hQd_lift]
    at htr_eq
  have hQ_unit_B : IsUnit (lift (Q_Z.eval y₀_Z)) :=
    huQ_Z ▸ (Units.map lift.toMonoidHom uQ_Z).isUnit
  have hcancel : (neumannResB k m).trace = (↑u₁⁻¹ : ℝ⸨X⸩⟦X⟧) + r_reg := by
    have hr_mul : lift (Q_Z.eval y₀_Z) * r_reg = lift (Q_Z.derivative.eval y₀_Z) := by
      rw [← map_mul]; congr 1; dsimp only [r_reg_Z]
      rw [mul_comm (Q_Z.eval y₀_Z), mul_assoc, ← huQ_Z, Units.inv_mul, mul_one]
    have h1 : (↑u₁ : ℝ⸨X⸩⟦X⟧) * (lift (Q_Z.eval y₀_Z) * (neumannResB k m).trace) =
        (↑u₁ : ℝ⸨X⸩⟦X⟧) * (lift (Q_Z.eval y₀_Z) * ((↑u₁⁻¹ : ℝ⸨X⸩⟦X⟧) + r_reg)) := by
      have hcomm_u : (↑u₁ : ℝ⸨X⸩⟦X⟧) * (lift (Q_Z.eval y₀_Z) * ↑u₁⁻¹) = lift (Q_Z.eval y₀_Z) := by
        rw [← mul_assoc, mul_comm (↑u₁ : ℝ⸨X⸩⟦X⟧), mul_assoc, Units.mul_inv, mul_one]
      calc (↑u₁ : ℝ⸨X⸩⟦X⟧) * (lift (Q_Z.eval y₀_Z) * (neumannResB k m).trace)
          = lift (Q_Z.eval y₀_Z) + ↑u₁ * (lift (Q_Z.eval y₀_Z) * r_reg) := by
              rw [← mul_assoc, ← htr_eq, ← hr_mul]
        _ = (↑u₁ : ℝ⸨X⸩⟦X⟧) * (lift (Q_Z.eval y₀_Z) * ↑u₁⁻¹) +
              ↑u₁ * (lift (Q_Z.eval y₀_Z) * r_reg) := by rw [hcomm_u]
        _ = (↑u₁ : ℝ⸨X⸩⟦X⟧) * (lift (Q_Z.eval y₀_Z) * ((↑u₁⁻¹ : ℝ⸨X⸩⟦X⟧) + r_reg)) := by ring
    exact hQ_unit_B.mul_left_cancel (u₁.isUnit.mul_left_cancel h1)
  exact ⟨u₁, r_reg, hu₁, hr_neg, hcancel⟩
private lemma algebraMap_laurent_coeff (c : ℝ) (z : ℤ) :
    ((algebraMap ℝ ℝ⸨X⸩) c).coeff z = if z = 0 then c else 0 := by
  rw [algebraMap_laurent_eq_single, HahnSeries.coeff_single]; simp
private lemma coeff_u1_inv_neg_two {k : ℕ} (m : ℝ) (u₁ : ℝ⸨X⸩⟦X⟧ˣ)
    (hu₁ : (↑u₁ : ℝ⸨X⸩⟦X⟧) =
      (1 + PowerSeries.C zVar) - PowerSeries.map (algebraMap ℝ ℝ⸨X⸩) (formalLam k m))
    {n : ℕ} (hn : 1 ≤ n) :
    (PowerSeries.coeff n (↑u₁⁻¹ : ℝ⸨X⸩⟦X⟧)).coeff (-2) = (katoSeriesPair k m n).1 := by
  let δ : ℝ⸨X⸩⟦X⟧ := PowerSeries.map (algebraMap ℝ ℝ⸨X⸩) (formalLam k m) - 1
  have hδ0 : PowerSeries.constantCoeff δ = 0 := by
    dsimp only [δ]; rw [map_sub, map_one, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_map, formalLam, PowerSeries.coeff_mk]
    simp [katoScalarCoeff]
  let W : ℝ⸨X⸩⟦X⟧ := PowerSeries.C zInvVar * δ
  have hW0 : PowerSeries.constantCoeff W = 0 := by simp [W, hδ0]
  have hu1_fac : (↑u₁ : ℝ⸨X⸩⟦X⟧) = PowerSeries.C zVar * (1 - W) := by
    have hC : PowerSeries.C zVar * PowerSeries.C zInvVar = (1 : ℝ⸨X⸩⟦X⟧) := by
      rw [← map_mul, zVar_mul_zInvVar, map_one]
    dsimp only [W, δ]; rw [hu₁]; linear_combination δ * hC
  have hW_van : ∀ s a : ℕ, a < s → PowerSeries.coeff a (W ^ s) = 0 := by
    intro s a has
    have hp := coeff_pow_eq_zero_of_lt (Matrix.of fun _ _ : Fin 1 ↦ W) (fun _ _ ↦ hW0) s a has 0 0
    have hpow_eq : ∀ q : ℕ, ((Matrix.of fun _ _ : Fin 1 ↦ W) ^ q) 0 0 = W ^ q := fun q ↦ by
      induction q with
      | zero => simp
      | succ q ih =>
        have h0def : (default : Fin 1) = 0 := rfl
        rw [pow_succ, Matrix.mul_apply, Finset.univ_unique, Finset.sum_singleton, h0def, ih]
        simp [pow_succ]
    rwa [hpow_eq s] at hp
  let geomW : ℝ⸨X⸩⟦X⟧ :=
    PowerSeries.mk fun d ↦ ∑ r ∈ Finset.range (d + 1), PowerSeries.coeff d (W ^ r)
  have hgeom : (1 - W) * geomW = 1 := by
    refine PowerSeries.ext fun d ↦ ?_
    simp only [sub_mul, one_mul, map_sub, PowerSeries.coeff_one]
    have hcoeff_g : ∀ {a : ℕ} (had : a ≤ d),
        PowerSeries.coeff a geomW = ∑ r ∈ Finset.range (d + 1), PowerSeries.coeff a (W ^ r) := by
      intro a had; simp only [geomW, PowerSeries.coeff_mk]
      refine Finset.sum_subset (Finset.range_mono (by omega : a + 1 ≤ d + 1)) fun r _ hrnot ↦ ?_
      have har : a < r := by simp only [Finset.mem_range, not_lt] at hrnot; omega
      exact hW_van r a har
    rw [hcoeff_g le_rfl, PowerSeries.coeff_mul]
    have hWg1 : ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal d,
        PowerSeries.coeff ab.1 W * PowerSeries.coeff ab.2 geomW =
        ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal d,
          ∑ r ∈ Finset.range (d + 1),
            PowerSeries.coeff ab.1 W * PowerSeries.coeff ab.2 (W ^ r) := by
      refine Finset.sum_congr rfl fun ab hab ↦ ?_
      have hab' : ab.1 + ab.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
      rw [hcoeff_g (by omega : ab.2 ≤ d), Finset.mul_sum]
    have hWg2 : ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal d,
        ∑ r ∈ Finset.range (d + 1),
          PowerSeries.coeff ab.1 W * PowerSeries.coeff ab.2 (W ^ r) =
        ∑ r ∈ Finset.range (d + 1), PowerSeries.coeff d (W ^ (r + 1)) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun r _ ↦ by rw [pow_succ', PowerSeries.coeff_mul]
    rw [hWg1, hWg2, ← Finset.sum_sub_distrib,
      Finset.sum_range_sub' (fun r ↦ PowerSeries.coeff d (W ^ r)) (d + 1),
      hW_van (d + 1) d (by omega), sub_zero, pow_zero, PowerSeries.coeff_one]
  have hinv_eq : (↑u₁⁻¹ : ℝ⸨X⸩⟦X⟧) = PowerSeries.C zInvVar * geomW := by
    have hmul : (↑u₁ : ℝ⸨X⸩⟦X⟧) * (PowerSeries.C zInvVar * geomW) = 1 := by
      rw [hu1_fac, mul_assoc, ← mul_assoc (1 - W), mul_comm (1 - W), mul_assoc,
        hgeom, mul_one, ← map_mul, zVar_mul_zInvVar, map_one]
    calc
      (↑u₁⁻¹ : ℝ⸨X⸩⟦X⟧) =
          (↑u₁⁻¹ : ℝ⸨X⸩⟦X⟧) * ((↑u₁ : ℝ⸨X⸩⟦X⟧) * (PowerSeries.C zInvVar * geomW)) := by
        rw [hmul, mul_one]
      _ = ((↑u₁⁻¹ : ℝ⸨X⸩⟦X⟧) * (↑u₁ : ℝ⸨X⸩⟦X⟧)) * (PowerSeries.C zInvVar * geomW) := by
        rw [mul_assoc]
      _ = PowerSeries.C zInvVar * geomW := by rw [Units.inv_mul, one_mul]
  rw [hinv_eq, PowerSeries.coeff_C_mul]
  have hzinv_coeff : ∀ (x : ℝ⸨X⸩) (m : ℤ), (zInvVar * x).coeff m = x.coeff (m + 1) := fun x m ↦ by
    rw [← sub_add_cancel m (-1), zInvVar, HahnSeries.coeff_single_mul_add]; ring_nf
  have hzpow : ∀ r : ℕ, zInvVar ^ r = HahnSeries.single (-(r : ℤ)) (1 : ℝ) := by
    intro r; induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ, ih, zInvVar, HahnSeries.single_mul_single, mul_one]
      congr 1; push_cast; ring_nf
  rw [hzinv_coeff]
  simp only [geomW, PowerSeries.coeff_mk, HahnSeries.coeff_sum]
  rw [Finset.sum_eq_single 1
    (fun r _ hr1 ↦ by
      have hWr : W ^ r = PowerSeries.C (zInvVar ^ r) * δ ^ r := by
        dsimp only [W]; rw [mul_pow, map_pow]
      rw [hWr, PowerSeries.coeff_C_mul, hzpow r,
        ← sub_add_cancel (-2 + 1 : ℤ) (-(r : ℤ)), HahnSeries.coeff_single_mul_add, one_mul]
      have hδ_in_R : ∀ (a d : ℕ), ∃ c : ℝ, PowerSeries.coeff d (δ ^ a) = algebraMap ℝ ℝ⸨X⸩ c := by
        intro a; induction a with
        | zero => intro d; refine ⟨if d = 0 then 1 else 0, ?_⟩; rcases d with _ | d <;> simp
        | succ a iha =>
          intro d; rw [pow_succ, PowerSeries.coeff_mul]; choose c hc using iha
          refine ⟨∑ ab ∈ Finset.HasAntidiagonal.antidiagonal d,
            c ab.1 * (if ab.2 = 0 then 0 else (katoSeriesPair k m ab.2).1), ?_⟩
          simp only [map_sum, map_mul, hc]
          refine Finset.sum_congr rfl fun ab _ ↦ ?_
          congr 1; rcases ab with ⟨a', b'⟩; dsimp only
          rcases b' with _ | b'
          · rw [PowerSeries.coeff_zero_eq_constantCoeff, hδ0]; simp
          · simp [δ, formalLam, katoScalarCoeff]
      rcases hδ_in_R r n with ⟨c, hc⟩
      rw [hc, algebraMap_laurent_coeff]
      split_ifs with hcond
      · omega
      · simp)
    (fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h)]
  simp only [pow_one, W, PowerSeries.coeff_C_mul, hzinv_coeff]
  have hδn : PowerSeries.coeff n δ = algebraMap ℝ ℝ⸨X⸩ (katoSeriesPair k m n).1 := by
    have hn0 : n ≠ 0 := by omega
    simp [δ, formalLam, katoScalarCoeff, hn0]
  rw [hδn, algebraMap_laurent_coeff]; simp

private lemma coeff_list_prod_matrix {R : Type*} [CommRing R] {m : ℕ} :
    ∀ (p d : ℕ) (M : Fin p → Matrix (Fin m) (Fin m) R⟦X⟧),
      (List.ofFn fun i : Fin p ↦ M i).prod.map (PowerSeries.coeff d) =
        ∑ ν ∈ (Fintype.piFinset fun _ : Fin p ↦ Finset.range (d + 1)).filter
            (fun ν ↦ ∑ i : Fin p, ν i = d),
          (List.ofFn fun i : Fin p ↦ (M i).map (PowerSeries.coeff (ν i))).prod := by
  intro p; induction p with
  | zero =>
    intro d M
    rw [Finset.sum_filter]
    simp only [List.ofFn_zero, List.prod_nil, Fin.sum_univ_zero]
    by_cases hd : 0 = d
    · subst hd
      rw [Finset.sum_eq_single Fin.elim0
        (fun ν _ hne ↦ absurd (Subsingleton.elim ν Fin.elim0) hne)
        (fun hnot ↦ absurd (Fintype.mem_piFinset.mpr fun i ↦ Fin.elim0 i) hnot)]
      simp only [↓reduceIte]
      ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    · simp only [hd, ↓reduceIte, Finset.sum_const_zero]
      ext i j; by_cases hij : i = j <;> simp [hij, Ne.symm hd]
  | succ p ih =>
    intro d M; rw [List.ofFn_succ, List.prod_cons]; ext i j
    simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, PowerSeries.coeff_mul]
    rw [Finset.sum_comm]
    have hstep : ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal d, ∑ r : Fin m,
          PowerSeries.coeff ab.1 (M 0 i r) *
            PowerSeries.coeff ab.2 ((List.ofFn fun s : Fin p ↦ M s.succ).prod r j) =
        ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal d,
          ∑ ν' ∈ (Fintype.piFinset fun _ : Fin p ↦ Finset.range (ab.2 + 1)).filter
              (fun ν' ↦ ∑ s : Fin p, ν' s = ab.2),
            ((M 0).map (PowerSeries.coeff ab.1) *
              (List.ofFn fun s : Fin p ↦ (M s.succ).map (PowerSeries.coeff (ν' s))).prod) i j := by
      refine Finset.sum_congr rfl fun ab _ ↦ ?_
      have hih := ih ab.2 (fun s : Fin p ↦ M s.succ)
      have hih' : ∀ r : Fin m,
          PowerSeries.coeff ab.2 ((List.ofFn fun s : Fin p ↦ M s.succ).prod r j) =
            ∑ ν' ∈ (Fintype.piFinset fun _ : Fin p ↦ Finset.range (ab.2 + 1)).filter
                (fun ν' ↦ ∑ s : Fin p, ν' s = ab.2),
              (List.ofFn fun s : Fin p ↦ (M s.succ).map (PowerSeries.coeff (ν' s))).prod r j := by
        intro r; have hr := congrFun (congrFun hih r) j
        simpa only [Matrix.map_apply, Matrix.sum_apply] using hr
      simp_rw [hih', Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun ν' _ ↦ by simp [Matrix.mul_apply]
    let S_lhs := (Finset.HasAntidiagonal.antidiagonal d).sigma fun ab ↦
      (Fintype.piFinset fun _ : Fin p ↦ Finset.range (ab.2 + 1)).filter
        (fun ν' ↦ ∑ s : Fin p, ν' s = ab.2)
    let S_rhs := (Fintype.piFinset fun _ : Fin (p + 1) ↦ Finset.range (d + 1)).filter
      (fun ν ↦ ∑ s : Fin (p + 1), ν s = d)
    have hsigma := (Finset.sum_sigma (Finset.HasAntidiagonal.antidiagonal d)
      (fun ab ↦ (Fintype.piFinset fun _ : Fin p ↦ Finset.range (ab.2 + 1)).filter
        (fun ν' ↦ ∑ s : Fin p, ν' s = ab.2))
      (fun x ↦ ((M 0).map (PowerSeries.coeff x.1.1) *
        (List.ofFn fun s : Fin p ↦ (M s.succ).map (PowerSeries.coeff (x.2 s))).prod) i j)).symm
    rw [hstep, hsigma]
    simp only [Matrix.sum_apply]
    refine Finset.sum_nbij (s := S_lhs) (t := S_rhs)
      (fun x : Σ _ : ℕ × ℕ, (Fin p → ℕ) ↦ (Fin.cons x.1.1 x.2 : Fin (p + 1) → ℕ))
      (fun x hx ↦ ?_) (fun x₁ hx₁ x₂ hx₂ h ↦ ?_) (fun ν hν ↦ ?_) (fun x _ ↦ ?_)
    · rcases Finset.mem_sigma.mp hx with ⟨hab, hν'⟩
      have hab' : x.1.1 + x.1.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
      rcases Finset.mem_filter.mp hν' with ⟨hmem, hsum⟩
      dsimp only [S_rhs]
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, Fin.sum_univ_succ,
        Fin.cons_zero, Fin.cons_succ]
      refine ⟨fun s ↦ Fin.cases (by simp only [Fin.cons_zero]; omega) (fun s' ↦ by
        simp only [Fin.cons_succ]
        have := Finset.mem_range.mp (Fintype.mem_piFinset.mp hmem s'); omega) s, by omega⟩
    · have h0 := congrFun h 0; simp only [Fin.cons_zero] at h0
      have htail : x₁.2 = x₂.2 := funext fun s ↦ by
        have hs := congrFun h s.succ; simpa using hs
      have hab₁ := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_sigma.mp hx₁).1
      have hab₂ := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_sigma.mp hx₂).1
      rcases x₁ with ⟨⟨a₁, b₁⟩, ν₁⟩; rcases x₂ with ⟨⟨a₂, b₂⟩, ν₂⟩
      dsimp only at h0 htail hab₁ hab₂; subst h0 htail; have hb : b₁ = b₂ := by omega
      subst hb; rfl
    · rw [Finset.mem_coe, Finset.mem_filter, Fintype.mem_piFinset, Fin.sum_univ_succ] at hν
      refine ⟨⟨⟨ν 0, ∑ s : Fin p, ν s.succ⟩, fun s : Fin p ↦ ν s.succ⟩, ?_, ?_⟩
      · dsimp only [S_lhs]
        rw [Finset.mem_coe, Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal,
          Finset.mem_filter, Fintype.mem_piFinset]
        simp only [Finset.mem_range]
        refine ⟨hν.2, fun s ↦ ?_, trivial⟩
        have hle : ν s.succ ≤ ∑ t : Fin p, ν t.succ :=
          Finset.single_le_sum (f := fun t : Fin p ↦ ν t.succ) (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_univ s)
        omega
      · ext s; refine Fin.cases ?_ (fun s' ↦ ?_) s <;> simp
    · simp [List.ofFn_succ, List.prod_cons]

private lemma coeff_laurent_list_prod {m : ℕ} :
    ∀ (p : ℕ) (d : ℤ) (M : Fin p → Matrix (Fin m) (Fin m) ℝ⸨X⸩)
      (_ : ∀ (i : Fin p) (a b : Fin m) (z : ℤ), z < -1 → (M i a b).coeff z = 0),
      (((List.ofFn fun i : Fin p ↦ M i).prod) : Matrix (Fin m) (Fin m) ℝ⸨X⸩).map
          (fun f ↦ f.coeff d) =
        ∑ ω ∈ (Fintype.piFinset fun _ : Fin p ↦ Finset.range (Int.natAbs (d + p) + 1)).filter
            (fun ω ↦ ∑ i : Fin p, ((ω i : ℤ) - 1) = d),
          (List.ofFn fun i : Fin p ↦ (M i).map (fun f ↦ f.coeff ((ω i : ℤ) - 1))).prod := by
  intro p; induction p with
  | zero =>
    intro d M _
    rw [Finset.sum_filter]
    simp only [List.ofFn_zero, List.prod_nil, Fin.sum_univ_zero, Nat.cast_zero]
    by_cases hd : 0 = d
    · subst hd
      rw [Finset.sum_eq_single Fin.elim0
        (fun ω _ hne ↦ absurd (Subsingleton.elim ω Fin.elim0) hne)
        (fun hnot ↦ absurd (Fintype.mem_piFinset.mpr fun i ↦ Fin.elim0 i) hnot)]
      ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    · simp only [hd, ↓reduceIte, Finset.sum_const_zero]
      ext i j; by_cases hij : i = j <;> simp [hij, Ne.symm hd]
  | succ p ih =>
    intro d M hsupp
    rw [List.ofFn_succ, List.prod_cons]; ext i j
    simp only [Matrix.map_apply, Matrix.mul_apply, HahnSeries.coeff_sum]
    have hprod_supp : ∀ (r : Fin m) (z : ℤ), z < -(p : ℤ) →
        (((List.ofFn fun s : Fin p ↦ M s.succ).prod) r j).coeff z = 0 := by
      clear i d ih; induction p with
      | zero => intro r z hz; by_cases hrj : r = j <;> simp [hrj, show z ≠ 0 by omega]
      | succ p ihp =>
        intro r z hz
        rw [List.ofFn_succ, List.prod_cons, Matrix.mul_apply, HahnSeries.coeff_sum]
        refine Finset.sum_eq_zero fun t _ ↦ ?_
        rw [HahnSeries.coeff_mul]
        refine Finset.sum_eq_zero fun ab hab ↦ ?_
        have hab' : ab.1 ∈ HahnSeries.support (M (Fin.succ 0) r t) ∧
            ab.2 ∈ HahnSeries.support ((List.ofFn fun i ↦ M i.succ.succ).prod t j) ∧
            ab.1 + ab.2 = z := Finset.mem_antidiagonal.mp hab
        by_cases ha : ab.1 < -1
        · rw [hsupp (Fin.succ 0) r t ab.1 ha, zero_mul]
        · have hb : ab.2 < -(p : ℤ) := by omega
          rw [ihp (fun s ↦ M s.succ) (fun s a b w hw ↦ hsupp s.succ a b w hw) t ab.2 hb, mul_zero]
    have hmul_sum : ∀ r : Fin m,
        ((M 0 i r) * ((List.ofFn fun s : Fin p ↦ M s.succ).prod r j)).coeff d =
          ∑ ω₀ ∈ Finset.range (Int.natAbs (d + (p + 1 : ℕ)) + 1),
            (M 0 i r).coeff ((ω₀ : ℤ) - 1) *
              (((List.ofFn fun s : Fin p ↦ M s.succ).prod r j)).coeff
                (d - ((ω₀ : ℤ) - 1)) := by
      intro r; rw [HahnSeries.coeff_mul]
      let S_f := Finset.image (fun ω₀ : ℕ ↦ ((ω₀ : ℤ) - 1, d - ((ω₀ : ℤ) - 1)))
        (Finset.range (Int.natAbs (d + (p + 1 : ℕ)) + 1))
      rw [Finset.sum_subset (s₂ := S_f)
        (fun ab hab ↦ by
          simp only [Finset.mem_antidiagonal] at hab
          rcases hab with ⟨ha_supp, hb_supp, _⟩
          have ha_ge : -1 ≤ ab.1 := by
            by_contra hlt; push Not at hlt
            exact Function.mem_support.mp ha_supp (hsupp 0 i r ab.1 (by omega))
          have hb_ge : -(p : ℤ) ≤ ab.2 := by
            by_contra hlt; push Not at hlt
            exact Function.mem_support.mp hb_supp (hprod_supp r ab.2 (by omega))
          have h1 : ((Int.natAbs (ab.1 + 1) : ℕ) : ℤ) = ab.1 + 1 :=
            Int.ofNat_natAbs_of_nonneg (by omega)
          have h4 : ((Int.natAbs (d + (p + 1 : ℕ)) : ℕ) : ℤ) = d + (p + 1 : ℕ) :=
            Int.ofNat_natAbs_of_nonneg (by omega)
          refine Finset.mem_image.mpr ⟨Int.natAbs (ab.1 + 1),
            Finset.mem_range.mpr (by push_cast at h4 ⊢; omega), ?_⟩
          ext <;> dsimp only <;> omega)
        (fun ab _ hnot ↦ by
          simp only [Finset.mem_antidiagonal] at hnot
          by_cases ha : ab.1 ∈ (M 0 i r).support
          · have hb : ab.2 ∉ (((List.ofFn fun s : Fin p ↦ M s.succ).prod r j)).support :=
              fun hb ↦ hnot ⟨ha, hb, by
                rcases Finset.mem_image.mp ‹ab ∈ S_f› with ⟨ω₀, _, rfl⟩; dsimp only; omega⟩
            simp [Function.notMem_support.mp hb]
          · simp [Function.notMem_support.mp ha]),
        Finset.sum_image (fun x _ y _ hxy ↦ by
          have := congrArg Prod.fst hxy; dsimp only at this; omega)]
    simp_rw [hmul_sum]; rw [Finset.sum_comm]
    have hstep : ∑ ω₀ ∈ Finset.range (Int.natAbs (d + (p + 1 : ℕ)) + 1),
        ∑ r : Fin m,
          (M 0 i r).coeff ((ω₀ : ℤ) - 1) *
            (((List.ofFn fun s : Fin p ↦ M s.succ).prod r j)).coeff
              (d - ((ω₀ : ℤ) - 1)) =
        ∑ ω₀ ∈ Finset.range (Int.natAbs (d + (p + 1 : ℕ)) + 1),
          ∑ ω' ∈ (Fintype.piFinset fun _ : Fin p ↦
              Finset.range (Int.natAbs ((d - ((ω₀ : ℤ) - 1)) + p) + 1)).filter
              (fun ω' ↦ ∑ s : Fin p, ((ω' s : ℤ) - 1) = d - ((ω₀ : ℤ) - 1)),
            ((M 0).map (fun f ↦ f.coeff ((ω₀ : ℤ) - 1)) *
              (List.ofFn fun s : Fin p ↦ (M s.succ).map
                (fun f ↦ f.coeff ((ω' s : ℤ) - 1))).prod) i j := by
      refine Finset.sum_congr rfl fun ω₀ _ ↦ ?_
      have hih := ih (d - ((ω₀ : ℤ) - 1)) (fun s ↦ M s.succ)
        (fun s a b w hw ↦ hsupp s.succ a b w hw)
      have hih' : ∀ r : Fin m,
          (((List.ofFn fun s : Fin p ↦ M s.succ).prod) r j).coeff (d - ((ω₀ : ℤ) - 1)) =
            ∑ ω' ∈ (Fintype.piFinset fun _ : Fin p ↦
                Finset.range (Int.natAbs ((d - ((ω₀ : ℤ) - 1)) + p) + 1)).filter
                (fun ω' ↦ ∑ s : Fin p, ((ω' s : ℤ) - 1) = d - ((ω₀ : ℤ) - 1)),
              (List.ofFn fun s : Fin p ↦ (M s.succ).map
                (fun f ↦ f.coeff ((ω' s : ℤ) - 1))).prod r j := by
        intro r; simpa only [Matrix.map_apply, Matrix.sum_apply] using congrFun (congrFun hih r) j
      simp_rw [hih', Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun ω' _ ↦ by simp [Matrix.mul_apply]
    let T_lhs := (Finset.range (Int.natAbs (d + (p + 1 : ℕ)) + 1)).sigma fun ω₀ ↦
      (Fintype.piFinset fun _ : Fin p ↦
        Finset.range (Int.natAbs ((d - ((ω₀ : ℤ) - 1)) + p) + 1)).filter
        (fun ω' ↦ ∑ s : Fin p, ((ω' s : ℤ) - 1) = d - ((ω₀ : ℤ) - 1))
    let T_rhs := (Fintype.piFinset fun _ : Fin (p + 1) ↦
      Finset.range (Int.natAbs (d + (p + 1 : ℕ)) + 1)).filter
      (fun ω ↦ ∑ i : Fin (p + 1), ((ω i : ℤ) - 1) = d)
    have hsigma := (Finset.sum_sigma (Finset.range (Int.natAbs (d + (p + 1 : ℕ)) + 1))
      (fun ω₀ ↦ (Fintype.piFinset fun _ : Fin p ↦
          Finset.range (Int.natAbs ((d - ((ω₀ : ℤ) - 1)) + p) + 1)).filter
        (fun ω' ↦ ∑ s : Fin p, ((ω' s : ℤ) - 1) = d - ((ω₀ : ℤ) - 1)))
      (fun x ↦ ((M 0).map (fun f ↦ f.coeff ((x.1 : ℤ) - 1)) *
        (List.ofFn fun s : Fin p ↦ (M s.succ).map
          (fun f ↦ f.coeff ((x.2 s : ℤ) - 1))).prod) i j)).symm
    rw [hstep, hsigma]
    simp only [Matrix.sum_apply]
    refine Finset.sum_nbij (s := T_lhs) (t := T_rhs)
      (fun x : Σ _ : ℕ, (Fin p → ℕ) ↦ (Fin.cons x.1 x.2 : Fin (p + 1) → ℕ))
      (fun x hx ↦ ?_) (fun x₁ _ x₂ _ h ↦ ?_) (fun ω hω ↦ ?_) (fun x _ ↦ ?_)
    · rcases Finset.mem_sigma.mp hx with ⟨hω₀, hω'⟩
      rcases Finset.mem_filter.mp hω' with ⟨hmem, hsum⟩
      dsimp only [T_rhs]
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
        Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      have hsum_eq : ((x.1 : ℤ) - 1) + ∑ s : Fin p, ((x.2 s : ℤ) - 1) = d := by linarith
      refine ⟨fun s ↦ Fin.cases (Finset.mem_range.mp hω₀)
        (fun s' ↦ by
          simp only [Fin.cons_succ]
          have hle : (x.2 s' : ℤ) ≤ ∑ t : Fin p, (x.2 t : ℤ) :=
            Finset.single_le_sum (f := fun t : Fin p ↦ (x.2 t : ℤ))
              (fun t _ ↦ Int.natCast_nonneg _) (Finset.mem_univ s')
          simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, mul_one] at hsum_eq
          have habs : ((Int.natAbs (d + (p + 1 : ℕ)) : ℕ) : ℤ) = d + (p + 1 : ℕ) :=
            Int.ofNat_natAbs_of_nonneg (by push_cast; omega)
          push_cast at habs; omega) s, hsum_eq⟩
    · have h0 := congrFun h 0; simp only [Fin.cons_zero] at h0
      have htail : x₁.2 = x₂.2 := funext fun s ↦ by
        have hs := congrFun h s.succ; simpa using hs
      rcases x₁ with ⟨a₁, ω₁⟩; rcases x₂ with ⟨a₂, ω₂⟩
      dsimp only at h0 htail; subst h0 htail; rfl
    · rw [Finset.mem_coe, Finset.mem_filter, Fintype.mem_piFinset, Fin.sum_univ_succ] at hω
      refine ⟨⟨ω 0, fun s : Fin p ↦ ω s.succ⟩, ?_, ?_⟩
      · dsimp only [T_lhs]
        rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, Fintype.mem_piFinset]
        simp only [Finset.mem_range]
        have hsum_sub : ∑ s : Fin p, ((ω s.succ : ℤ) - 1) = d - ((ω 0 : ℤ) - 1) := by linarith
        refine ⟨Finset.mem_range.mp (hω.1 0), fun s ↦ ?_, hsum_sub⟩
        have hle : (ω s.succ : ℤ) ≤ ∑ t : Fin p, (ω t.succ : ℤ) :=
          Finset.single_le_sum (f := fun t : Fin p ↦ (ω t.succ : ℤ))
            (fun t _ ↦ Int.natCast_nonneg _) (Finset.mem_univ s)
        simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_one] at hsum_sub
        have habs : ((Int.natAbs (d - ((ω 0 : ℤ) - 1) + p) : ℕ) : ℤ) =
            d - ((ω 0 : ℤ) - 1) + p := Int.ofNat_natAbs_of_nonneg (by omega)
        omega
      · ext s; refine Fin.cases ?_ (fun s' ↦ ?_) s <;> simp
    · simp [List.ofFn_succ, List.prod_cons]

private def cyclicShift (q : ℕ) (r i : Fin (q + 1)) : Fin (q + 1) :=
  ⟨(r.1 + i.1) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩

private def cyclicShiftEquiv (q : ℕ) (r : Fin (q + 1)) : Fin (q + 1) ≃ Fin (q + 1) where
  toFun := cyclicShift q r
  invFun := cyclicShift q ⟨(q + 1 - r.1) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩
  left_inv i := Fin.ext (by
    dsimp only [cyclicShift]
    rw [← Nat.add_mod, ← Nat.add_assoc, Nat.sub_add_cancel (Nat.le_of_lt r.2),
      Nat.add_mod_left, Nat.mod_eq_of_lt i.2])
  right_inv i := Fin.ext (by
    dsimp only [cyclicShift]
    have h1 : (r.1 + ((q + 1 - r.1) % (q + 1) + i.1) % (q + 1)) % (q + 1) =
        (r.1 + ((q + 1 - r.1) % (q + 1) + i.1)) % (q + 1) := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have h2 : (r.1 + ((q + 1 - r.1) % (q + 1) + i.1)) % (q + 1) =
        ((r.1 + (q + 1 - r.1) % (q + 1)) + i.1) % (q + 1) := by rw [Nat.add_assoc]
    have h3 : (r.1 + (q + 1 - r.1) % (q + 1)) % (q + 1) = 0 := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_sub_of_le (Nat.le_of_lt r.2),
        Nat.mod_self]
    rw [h1, h2, Nat.add_mod, h3, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt i.2])

private lemma coeff_neumannResB_trace_neg_two {k : ℕ} (hk : 1 ≤ k) (m : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (PowerSeries.coeff n (neumannResB k m).trace).coeff (-2) = katoEigenCoeff k m n := by
  let R₀ := (unperturbedResLaurent k).map PowerSeries.C
  let W := R₀ * pertVecB k m
  have htr_n : PowerSeries.coeff n (neumannResB k m).trace =
      ∑ p ∈ Finset.range (n + 1), PowerSeries.coeff n ((W ^ p * R₀).trace) := by
    simp only [Matrix.trace, Matrix.diag, map_sum, neumannResB, Matrix.of_apply,
      PowerSeries.coeff_mk]
    rw [Finset.sum_comm]
  have hrange_icc : ∀ f : ℕ → ℝ,
      ∑ p ∈ Finset.range (n + 1), f p = f 0 + ∑ p ∈ Finset.Icc 1 n, f p := fun f ↦ by
    rw [Finset.sum_range_succ', add_comm]; congr 1
    refine Finset.sum_nbij (· + 1)
      (fun a ha ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp ha; omega⟩)
      (fun _ _ _ _ h ↦ Nat.add_right_cancel h)
      (fun q hq ↦ ⟨q - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hq; omega),
        Nat.sub_add_cancel (Finset.mem_Icc.mp hq).1⟩) (fun _ _ ↦ rfl)
  rw [htr_n, HahnSeries.coeff_sum, hrange_icc]
  have hp0 : (PowerSeries.coeff n ((W ^ 0 * R₀).trace)).coeff (-2) = 0 := by
    rcases n with _ | n; · omega
    · simp [pow_zero, R₀, Matrix.trace, Matrix.diag]
  rw [hp0, zero_add]; simp only [katoEigenCoeff_def]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rcases Finset.mem_Icc.mp hp with ⟨hp1, hpn⟩
  obtain ⟨p', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
  have hW_pow : W ^ (p' + 1) = (List.ofFn fun _ : Fin (p' + 1) ↦ W).prod := by
    simp [List.ofFn_const, List.prod_replicate, pow_succ']
  have hW_coeff := coeff_list_prod_matrix (p' + 1) n (fun _ : Fin (p' + 1) ↦ W)
  rw [← hW_pow] at hW_coeff
  let S_nu := (Fintype.piFinset fun _ : Fin (p' + 1) ↦ Finset.Icc 1 n).filter
    (fun ν ↦ ∑ i : Fin (p' + 1), ν i = n)
  let T_nu (ν : Fin (p' + 1) → ℕ) (i : Fin (p' + 1)) :
      Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ⸨X⸩ :=
    (katoTMat k m (ν i)).map (algebraMap ℝ ℝ⸨X⸩)
  have hWR_n : PowerSeries.coeff n ((W ^ (p' + 1) * R₀).trace) =
      ∑ ν ∈ S_nu,
        ((List.ofFn fun i : Fin (p' + 1) ↦
          unperturbedResLaurent k * T_nu ν i).prod * unperturbedResLaurent k).trace := by
    have h1 : PowerSeries.coeff n ((W ^ (p' + 1) * R₀).trace) =
        ((W ^ (p' + 1)).map (PowerSeries.coeff n) * unperturbedResLaurent k).trace := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.map_apply, map_sum, R₀,
        PowerSeries.coeff_mul_C]
    rw [h1, hW_coeff, Matrix.sum_mul, Matrix.trace_sum, ← Finset.sum_subset (s₁ := S_nu)]
    · refine Finset.sum_congr rfl fun ν hν ↦ ?_
      rcases Finset.mem_filter.mp hν with ⟨hmem, _⟩
      have hW_entry : ∀ i : Fin (p' + 1),
          W.map (PowerSeries.coeff (ν i)) = unperturbedResLaurent k * T_nu ν i := by
        intro i; have hν0 : ν i ≠ 0 := by
          have := (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hmem i)).1; omega
        ext a b
        simp only [W, R₀, T_nu, Matrix.map_apply, Matrix.mul_apply, map_sum,
          PowerSeries.coeff_C_mul, pertVecB, Matrix.of_apply, PowerSeries.coeff_mk, hν0,
          ↓reduceIte]
      simp_rw [hW_entry]
    · intro ν hν
      rcases Finset.mem_filter.mp hν with ⟨hmem, hsum⟩
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
      refine ⟨fun i ↦ ?_, hsum⟩
      have h12 := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hmem i); omega
    · intro ν hν hnot
      rcases Finset.mem_filter.mp hν with ⟨hmem, hsum⟩
      have hex0 : ∃ i : Fin (p' + 1), ν i = 0 := by
        by_contra hall; push Not at hall; apply hnot
        simp only [S_nu, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
        refine ⟨fun i ↦ ⟨Nat.one_le_iff_ne_zero.mpr (hall i), ?_⟩, hsum⟩
        have := Finset.mem_range.mp (Fintype.mem_piFinset.mp hmem i); omega
      rcases hex0 with ⟨i₀, hi₀⟩
      have hzero : W.map (PowerSeries.coeff (ν i₀)) = 0 := by
        ext a b; simp [W, R₀, Matrix.map_apply, Matrix.mul_apply, pertVecB, hi₀]
      rw [List.prod_eq_zero (List.mem_ofFn.mpr ⟨i₀, hzero⟩), Matrix.zero_mul, Matrix.trace_zero]
  rw [hWR_n, HahnSeries.coeff_sum]
  have hT_dZ : ∀ (ν : Fin (p' + 1) → ℕ) (i : Fin (p' + 1)), dZMat (T_nu ν i) = 0 := fun ν i ↦ by
    ext a b d
    simp only [dZMat, T_nu, Matrix.map_apply, dZ_coeff, algebraMap_laurent_coeff,
      Matrix.zero_apply, HahnSeries.coeff_zero]
    split_ifs with hd1
    · simp [show ((d : ℝ) + 1) = 0 by exact_mod_cast hd1]
    · simp
  have hdZ_sum : ∑ ν ∈ S_nu,
      dZ ((List.ofFn fun i : Fin (p' + 1) ↦ T_nu ν i * unperturbedResLaurent k).prod.trace) =
      (-((p' + 1 : ℕ) : ℝ)) • ∑ ν ∈ S_nu,
        ((List.ofFn fun i : Fin (p' + 1) ↦
          unperturbedResLaurent k * T_nu ν i).prod * unperturbedResLaurent k).trace := by
    have hmat_dZ : ∀ (q : ℕ) (f : Fin q → Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ⸨X⸩),
        dZMat (List.ofFn f).prod = ∑ r : Fin q,
          (List.ofFn fun i : Fin q ↦ if i = r then dZMat (f i) else f i).prod := by
      intro q; induction q with
      | zero =>
        intro f; simp only [List.ofFn_zero, List.prod_nil, Finset.univ_eq_empty, Finset.sum_empty]
        ext a b d
        simp only [dZMat, Matrix.map_apply, Matrix.one_apply, dZ_coeff, Matrix.zero_apply,
          HahnSeries.coeff_zero]
        split_ifs with hab
        · by_cases hd1 : d + 1 = 0
          · have hd1' : ((d : ℝ) + 1) = 0 := by exact_mod_cast hd1
            simp [hd1']
          · simp [HahnSeries.coeff_one, hd1]
        · simp
      | succ q ihq =>
        intro f
        rw [List.ofFn_succ, List.prod_cons, dZMat_mul, ihq, Matrix.mul_sum, Fin.sum_univ_succ]
        congr 1
        · simp [List.ofFn_succ, List.prod_cons]
        · exact Finset.sum_congr rfl fun r _ ↦ by
            simp [List.ofFn_succ, List.prod_cons, (Fin.succ_ne_zero r).symm, Fin.succ_inj]
    have hprod_dZ : ∀ (q : ℕ) (f : Fin q → Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ⸨X⸩),
        dZ ((List.ofFn f).prod.trace) = ∑ r : Fin q,
          ((List.ofFn fun i : Fin q ↦ if i = r then dZMat (f i) else f i).prod).trace := by
      intro q f
      have h1 : dZ ((List.ofFn f).prod.trace) = (dZMat (List.ofFn f).prod).trace := by
        simp [Matrix.trace, dZMat, map_sum]
      rw [h1, hmat_dZ, Matrix.trace_sum]
    simp_rw [hprod_dZ]; rw [Finset.sum_comm]
    have hterm_r : ∀ r : Fin (p' + 1),
        ∑ ν ∈ S_nu,
          ((List.ofFn fun i : Fin (p' + 1) ↦
            if i = r then dZMat (T_nu ν i * unperturbedResLaurent k)
            else T_nu ν i * unperturbedResLaurent k).prod).trace =
        -∑ ν ∈ S_nu,
          ((List.ofFn fun i : Fin (p' + 1) ↦
            unperturbedResLaurent k * T_nu ν i).prod * unperturbedResLaurent k).trace := by
      intro r
      let r_next : Fin (p' + 1) := ⟨(r.1 + 1) % (p' + 1), Nat.mod_lt _ (Nat.succ_pos p')⟩
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_nbij (fun ν ↦ ν ∘ cyclicShiftEquiv p' r_next)
        (fun ν hν ↦ ?_) (fun ν₁ _ ν₂ _ h ↦ ?_) (fun ν' hν' ↦ ?_) (fun ν _ ↦ ?_)
      · rcases Finset.mem_filter.mp hν with ⟨hmem, hsum⟩
        refine Finset.mem_filter.mpr
          ⟨Fintype.mem_piFinset.mpr fun i ↦ Fintype.mem_piFinset.mp hmem _, ?_⟩
        change ∑ i, ν (cyclicShiftEquiv p' r_next i) = n
        rw [Equiv.sum_comp (cyclicShiftEquiv p' r_next) ν]; exact hsum
      · ext i; have hi := congrFun h ((cyclicShiftEquiv p' r_next).symm i); simpa using hi
      · rcases Finset.mem_filter.mp (Finset.mem_coe.mp hν') with ⟨hmem, hsum⟩
        refine ⟨ν' ∘ (cyclicShiftEquiv p' r_next).symm, Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Fintype.mem_piFinset.mpr fun i ↦ Fintype.mem_piFinset.mp hmem _, ?_⟩),
          funext fun _ ↦ by simp⟩
        change ∑ i, ν' ((cyclicShiftEquiv p' r_next).symm i) = n
        rw [Equiv.sum_comp (cyclicShiftEquiv p' r_next).symm ν']; exact hsum
      · let L_full := List.ofFn fun i : Fin (p' + 1) ↦ T_nu ν i * unperturbedResLaurent k
        have hdZ_i : dZMat (T_nu ν r * unperturbedResLaurent k) =
            -(T_nu ν r * unperturbedResLaurent k * unperturbedResLaurent k) := by
          rw [dZMat_mul, hT_dZ ν r, Matrix.zero_mul, zero_add, dZMat_unperturbedResLaurent hk,
            Matrix.mul_neg, sq, ← Matrix.mul_assoc]
        let L' := List.ofFn fun i : Fin (p' + 1) ↦
          if i = r then dZMat (T_nu ν i * unperturbedResLaurent k)
          else T_nu ν i * unperturbedResLaurent k
        have hr_lt : r.1 < L'.length := by simp only [L', List.length_ofFn]; exact r.2
        have hL'_eq : L' = L'.take r.1 ++ [L'[r.1]'hr_lt] ++ L'.drop (r.1 + 1) := by
          conv_lhs => rw [← List.take_append_drop (r.1 + 1) L', List.take_add_one,
            List.getElem?_eq_getElem hr_lt]
          rfl
        have htake : L'.take r.1 = L_full.take r.1 :=
          List.ext_getElem (by simp [L', L_full]) fun idx h1 _ ↦ by
            rw [List.getElem_take, List.getElem_take]; simp only [L', L_full, List.getElem_ofFn]
            simp [show (⟨idx, by simp [L'] at h1; omega⟩ : Fin (p' + 1)) ≠ r by
              intro h; have := congrArg Fin.val h; simp [L'] at this h1; omega]
        have hdrop : L'.drop (r.1 + 1) = L_full.drop (r.1 + 1) :=
          List.ext_getElem (by simp [L', L_full]) fun idx h1 _ ↦ by
            rw [List.getElem_drop, List.getElem_drop]; simp only [L', L_full, List.getElem_ofFn]
            simp [show (⟨r.1 + 1 + idx, by simp [L'] at h1; omega⟩ : Fin (p' + 1)) ≠ r by
              intro h; have := congrArg Fin.val h; simp [L'] at this h1; omega]
        have hget : L'[r.1]'hr_lt =
            -(T_nu ν r * unperturbedResLaurent k * unperturbedResLaurent k) := by
          simp only [L', List.getElem_ofFn, ↓reduceIte, hdZ_i]
        have hsplit : L'.prod = (L_full.take r.1).prod *
            (-(T_nu ν r * unperturbedResLaurent k * unperturbedResLaurent k)) *
            (L_full.drop (r.1 + 1)).prod := by
          rw [hL'_eq, htake, hdrop, hget, List.prod_append, List.prod_append, List.prod_singleton]
        change L'.prod.trace = _
        rw [hsplit, Matrix.mul_neg, Matrix.neg_mul, Matrix.trace_neg,
          Matrix.trace_mul_comm ((L_full.take r.1).prod *
            (T_nu ν r * unperturbedResLaurent k * unperturbedResLaurent k)),
          ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
          Matrix.trace_mul_comm _ (unperturbedResLaurent k)]
        congr 2
        let ν' := ν ∘ cyclicShiftEquiv p' r_next
        have hrot_last : cyclicShiftEquiv p' r_next (Fin.last p') = r := by
          ext; simp only [cyclicShiftEquiv, cyclicShift, r_next, Equiv.coe_fn_mk, Fin.val_last]
          rw [Nat.mod_add_mod, show r.1 + 1 + p' = r.1 + (p' + 1) by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt r.2]
        have hdrop_take : (L_full.drop (r.1 + 1)).prod * (L_full.take r.1).prod *
            (T_nu ν r * unperturbedResLaurent k) =
            (List.ofFn fun s : Fin (p' + 1) ↦ T_nu ν' s * unperturbedResLaurent k).prod := by
          have hsing : T_nu ν r * unperturbedResLaurent k =
              [T_nu ν r * unperturbedResLaurent k].prod := (List.prod_singleton).symm
          rw [← List.prod_append, hsing, ← List.prod_append]
          congr 1
          refine List.ext_getElem (by simp [L_full]; omega) fun idx h1 _ ↦ ?_
          simp only [List.length_append, List.length_drop, List.length_take, List.length_singleton,
            L_full, List.length_ofFn] at h1
          have hr_lt_p : r.1 < p' + 1 := r.2
          have hidx_lt : idx < p' + 1 := by omega
          rw [List.getElem_ofFn]
          by_cases hlast : idx = p'
          · subst idx
            rw [List.getElem_append_right (by simp [L_full]; omega)]
            have hsub0 : p' - (L_full.drop (r.1 + 1) ++ L_full.take r.1).length = 0 := by
              simp [L_full]; omega
            simp only [hsub0, List.getElem_singleton]
            change T_nu ν r * unperturbedResLaurent k =
              T_nu (fun s ↦ ν (cyclicShiftEquiv p' r_next s)) (Fin.last p') *
                unperturbedResLaurent k
            dsimp only [T_nu]; rw [hrot_last]
          · rw [List.getElem_append_left (by simp [L_full]; omega)]
            by_cases hlt : idx < p' + 1 - (r.1 + 1)
            · rw [List.getElem_append_left
                  (by simp only [L_full, List.length_drop, List.length_ofFn]; omega),
                List.getElem_drop, List.getElem_ofFn]
              congr 1; dsimp only [T_nu, ν', Function.comp_apply]; congr 3; ext
              simp only [cyclicShiftEquiv, cyclicShift, r_next, Equiv.coe_fn_mk]
              rw [Nat.mod_eq_of_lt (by omega : r.1 + 1 < p' + 1), Nat.mod_eq_of_lt (by omega)]
            · rw [List.getElem_append_right
                  (by simp only [L_full, List.length_drop, List.length_ofFn]; omega),
                List.getElem_take, List.getElem_ofFn]
              congr 1; dsimp only [T_nu, ν', Function.comp_apply]; congr 3; ext
              simp only [L_full, List.length_drop, List.length_ofFn, cyclicShiftEquiv,
                cyclicShift, r_next, Equiv.coe_fn_mk]
              by_cases hrp : r.1 = p'
              · simp only [hrp, Nat.mod_self, zero_add, Nat.sub_self, Nat.sub_zero]
                exact (Nat.mod_eq_of_lt hidx_lt).symm
              · rw [Nat.mod_eq_of_lt (by omega : r.1 + 1 < p' + 1),
                  show r.1 + 1 + idx = (p' + 1) + (idx - (p' + 1 - (r.1 + 1))) by omega,
                  Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        have hshift_list : ∀ (q : ℕ) (f : Fin q → Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ⸨X⸩),
            unperturbedResLaurent k *
              (List.ofFn fun s : Fin q ↦ f s * unperturbedResLaurent k).prod =
              (List.ofFn fun s : Fin q ↦ unperturbedResLaurent k * f s).prod *
                unperturbedResLaurent k := by
          intro q; induction q with
          | zero => simp
          | succ q ihq =>
            intro f; simp only [List.ofFn_succ, List.prod_cons, ← Matrix.mul_assoc]
            rw [Matrix.mul_assoc (unperturbedResLaurent k * f 0), ihq, ← Matrix.mul_assoc]
        rw [Matrix.mul_assoc ((L_full.drop (r.1 + 1)).prod * (L_full.take r.1).prod),
          hdrop_take, hshift_list (p' + 1) (fun s ↦ T_nu ν' s)]
    simp_rw [hterm_r]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_neg, ← neg_smul,
      ← Nat.cast_smul_eq_nsmul ℝ]
  have hdZ_coeff2 := congrArg (fun f : ℝ⸨X⸩ ↦ f.coeff (-2)) hdZ_sum
  rw [HahnSeries.coeff_sum, HahnSeries.coeff_smul, smul_eq_mul] at hdZ_coeff2
  simp_rw [dZ_coeff] at hdZ_coeff2
  rw [show ((-2 : ℤ) : ℝ) + 1 = -1 by norm_num, show (-2 : ℤ) + 1 = -1 by norm_num] at hdZ_coeff2
  simp only [neg_one_mul, Finset.sum_neg_distrib] at hdZ_coeff2
  have hp1_ne : ((p' + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hLHS_rel : (∑ ν ∈ S_nu, ((List.ofFn fun i : Fin (p' + 1) ↦
        unperturbedResLaurent k * T_nu ν i).prod * unperturbedResLaurent k).trace).coeff (-2) =
      (1 / ((p' + 1 : ℕ) : ℝ)) * (∑ ν ∈ S_nu, ((List.ofFn fun i : Fin (p' + 1) ↦
        T_nu ν i * unperturbedResLaurent k).prod.trace).coeff (-1)) := by
    have h2 := hdZ_coeff2.symm; field_simp [hp1_ne] at h2 ⊢; linarith
  have hC_mul : ∀ (c : ℝ) (f : ℝ⸨X⸩) (z : ℤ),
      ((algebraMap ℝ ℝ⸨X⸩) c * f).coeff z = c * f.coeff z := fun c f z ↦ by
    rw [algebraMap_laurent_eq_single, ← sub_add_cancel z 0, HahnSeries.coeff_single_mul_add,
      sub_zero, add_zero]
  simp only [Nat.succ_eq_add_one]
  rw [← HahnSeries.coeff_sum, hLHS_rel, one_div, div_eq_mul_inv, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [mul_comm ((-1 : ℝ) ^ (p' + 1)), mul_assoc, Finset.mul_sum]
  have hL_prod := coeff_laurent_list_prod (p' + 1) (-1)
    (fun i : Fin (p' + 1) ↦ T_nu ν i * unperturbedResLaurent k)
    (fun i a b z hz ↦ by
      simp only [T_nu, Matrix.mul_apply, Matrix.map_apply, HahnSeries.coeff_sum, hC_mul,
        unperturbedResLaurent_coeff]
      exact Finset.sum_eq_zero fun r _ ↦ by simp [show ¬ (-1 ≤ z) by omega])
  rw [show ((List.ofFn fun i : Fin (p' + 1) ↦ T_nu ν i * unperturbedResLaurent k).prod.trace).coeff
      (-1) = (((List.ofFn fun i : Fin (p' + 1) ↦ T_nu ν i * unperturbedResLaurent k).prod).map
      (fun f ↦ f.coeff (-1))).trace by simp [Matrix.trace], hL_prod, Matrix.trace_sum,
    show Int.natAbs ((-1 : ℤ) + (p' + 1 : ℕ)) = p' by omega]
  have hsum_eq_iff : ∀ ω : Fin (p' + 1) → ℕ,
      (∑ i : Fin (p' + 1), ((ω i : ℤ) - 1) = -1) ↔ ∑ i : Fin (p' + 1), ω i = p' := fun ω ↦ by
    simp only [Finset.sum_sub_distrib, ← Nat.cast_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]; omega
  simp_rw [hsum_eq_iff]
  have hdom : (Fintype.piFinset fun _ : Fin (p' + 1) ↦ Finset.range (p' + 1)).filter
        (fun ω ↦ ∑ i : Fin (p' + 1), ω i = p') =
      (Fintype.piFinset fun _ : Fin (p' + 1) ↦ Finset.Icc 0 (p' + 1)).filter
        (fun ω ↦ ∑ i : Fin (p' + 1), ω i = p' + 1 - 1) := by
    ext ω; simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, Finset.mem_Icc,
      Nat.add_sub_cancel]
    exact ⟨fun ⟨hm, hs⟩ ↦ ⟨fun s ↦ ⟨Nat.zero_le _, by have := hm s; omega⟩, hs⟩,
      fun ⟨_, hs⟩ ↦ ⟨fun s ↦ by
        have := Finset.single_le_sum (f := ω) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ s); omega,
        hs⟩⟩
  rw [hdom, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  have hω_le : ∀ i : Fin (p' + 1), (-1 : ℤ) ≤ (ω i : ℤ) - 1 := fun i ↦ by omega
  have h_entry : ∀ i : Fin (p' + 1),
      (T_nu ν i * unperturbedResLaurent k).map (fun f ↦ f.coeff ((ω i : ℤ) - 1)) =
        -(katoTMat k m (ν i) * katoSMat k (ω i)) := fun i ↦ by
    ext a b; have hnat : Int.natAbs ((ω i : ℤ) - 1 + 1) = ω i := by omega
    simp only [T_nu, Matrix.map_apply, Matrix.mul_apply, Matrix.neg_apply, HahnSeries.coeff_sum,
      hC_mul, unperturbedResLaurent_coeff, hω_le i, ↓reduceIte, hnat, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  have hprod_neg : ∀ (q : ℕ) (M : Fin q → Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ),
      (List.ofFn fun i : Fin q ↦ -M i).prod = (-1 : ℝ) ^ q • (List.ofFn M).prod := fun q ↦ by
    induction q with
    | zero => simp | succ q ihq => simp [List.ofFn_succ, List.prod_cons, ihq, pow_succ']
  simp_rw [h_entry]; rw [hprod_neg, Matrix.trace_smul, smul_eq_mul]

/-- Equality `(katoSeriesPair k m n).1 = katoEigenCoeff k m n` (`\eqref{eq: lambda}`). -/
theorem katoSeriesPair_fst_eq_katoEigenCoeff {k : ℕ} (hk : 1 ≤ k) (m : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (katoSeriesPair k m n).1 = katoEigenCoeff k m n := by
  rcases trace_adjugate_pertOpB hk m with ⟨u₁, r_reg, hu₁, hr_neg, htr⟩
  simpa [map_add, HahnSeries.coeff_add, hr_neg n, coeff_neumannResB_trace_neg_two hk m hn,
    coeff_u1_inv_neg_two m u₁ hu₁ hn, eq_comm] using
    congrArg (fun f ↦ (PowerSeries.coeff n f).coeff (-2)) htr
end Papers.arxiv_2411_01468
