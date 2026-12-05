module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathon Riddell, Curt von Keyserlingk,
   Tomaž Prosen, Bruno Bertini, "Structural Stability Hypothesis of Dual Unitary Quantum Chaos",
   arXiv:2402.19096 (v2), https://arxiv.org/abs/2402.19096, DOI:
   https://doi.org/10.1103/PhysRevResearch.6.033226. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_19096.Defs
public import Papers.arxiv_2402_19096.FoldedBoundary
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Nat.GCD.Basic

/-!
# Double-Momentum Symmetry, Dual-Unitary Fixed Vectors, and Shift-Averaged Overlaps

Formalizes the `\mathbb{Z}_t \times \mathbb{Z}_t` two-site translation symmetry of the SFF
transfer matrix `sffTransferMatrix`, the orthogonal projector algebra of `doubleMomentumProj`
(`Y^{(\nu)}`), the `t` exact unit-eigenvalue eigenvectors `opToState (doubleMomentumProj t \nu)`
in the dual-unitary limit, and the `(0, 0)` sector expectation formula `eq:appn2` /
`eq:expansionterm` of `arXiv:2402.19096v2`.

## Main declarations
- `siteShift_pow_two_mul_t`: periodicity `\Pi_{2t}^{2t} = 1` (Appendix C).
- `doubleMomentumProj_isHermitian`, `conjMat_doubleMomentumProj`,
  `doubleMomentumProj_mul_doubleMomentumProj`, `sum_doubleMomentumProj`,
  `doubleMomentumProj_trace_pos`: orthogonal resolution of the identity
  `Y^{(\nu)} Y^{(\nu')} = \delta_{\nu,\nu'} Y^{(\nu)}` (`\sum_\nu Y^{(\nu)} = 1`).
- `sffTransferMatrix_comm_doubleShift`: double translation symmetry
  `[\Pi_{2t}^{2\tau_1} \otimes \Pi_{2t}^{2\tau_2}, \mathcal{T}] = 0` (Eq. `eq:doubletranslation`).
- `sffTransferMatrix_comm_doubleMomentumProj`: sector invariance under
  `Y^{(\nu)} \otimes (Y^{(\nu')})^*` (and `Y^{(\nu)} \otimes Y^{(\nu')}`), plus sector
  dimension formula `N_{(\nu,\nu')} = \tr[Y^{(\nu)}] \tr[Y^{(\nu')}]` (Sec. 2.2).
- `sffTransferMatrix_dualUnitary_mulVec_doubleMomentumProj`,
  `sffTransferMatrix_dualUnitary_hasEigenvalue_one`: exact unit eigenvectors
  `T_0 |Y^{(\nu)}\rangle = |Y^{(\nu)}\rangle` (Eq. `eq:eigs`).
- `doubleMomentum_zero_expectation_eq_sum_shift`, `resolvent_complement_expectation_eq`:
  shift-averaged `(0, 0)` expectation identities (Eqs. `eq:expansionterm`, `eq:appn2`).

## Source correspondence
- `arxiv_2.tex` (`arXiv:2402.19096v2`), Sec. 2 (`sec:SFF`,
  Eqs. `eq:doubletranslation`, `eq:Yproj`, `eq:eigs`) and Sec. 5
  (`sec:discussion`, Eqs. `eq:appn2`, `eq:expansionterm`).
-/

public section

open Matrix Complex MeasureTheory
open scoped Kronecker

namespace Papers.arxiv_2402_19096

/-! ### 1. Cyclic Shift Powers and Periodicity -/

private def finShiftInv (n : ℕ) [NeZero n] (i : Fin n) (a : ℕ) : Fin n :=
  ⟨(i.1 + (n - a % n)) % n, Nat.mod_lt _ (NeZero.pos n)⟩

private lemma finShift_finShiftInv (n : ℕ) [NeZero n] (i : Fin n) (a : ℕ) :
    finShift n (finShiftInv n i a) a = i := by
  ext
  simp only [finShift_val, finShiftInv]
  have hpos : 0 < n := NeZero.pos n
  have hmod : a % n < n := Nat.mod_lt a hpos
  have hdiv := Nat.div_add_mod a n
  have heq : i.1 + (n - a % n) + a = i.1 + (a / n + 1) * n := by
    have hmul : (a / n + 1) * n = n * (a / n) + n := by ring
    omega
  rw [Nat.mod_add_mod, heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.2]

private lemma finShiftInv_finShift (n : ℕ) [NeZero n] (i : Fin n) (a : ℕ) :
    finShiftInv n (finShift n i a) a = i := by
  ext
  simp only [finShift_val, finShiftInv]
  have hpos : 0 < n := NeZero.pos n
  have hmod : a % n < n := Nat.mod_lt a hpos
  have hdiv := Nat.div_add_mod a n
  have heq : i.1 + a + (n - a % n) = i.1 + (a / n + 1) * n := by
    have hmul : (a / n + 1) * n = n * (a / n) + n := by ring
    omega
  rw [Nat.mod_add_mod, heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.2]

private lemma siteShift_pow_mul_apply (n : ℕ) [NeZero n] (a : ℕ)
    (M : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) (σ τ : Fin n → Fin 2) :
    (siteShift n ^ a * M) σ τ = M (fun i ↦ σ (finShiftInv n i a)) τ := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (fun i ↦ σ (finShiftInv n i a))]
  · have heq : σ = fun i ↦ σ (finShiftInv n (finShift n i a) a) :=
      funext fun i ↦ by rw [finShiftInv_finShift]
    rw [siteShift_pow_apply, ite_eq_left_iff.mpr fun h ↦ absurd heq h, one_mul]
  · intro ρ _ hne
    have hne' : σ ≠ fun i ↦ ρ (finShift n i a) := fun heq ↦ hne (funext fun i ↦ by
      have hcon := congr_fun heq (finShiftInv n i a)
      rw [finShift_finShiftInv] at hcon
      exact hcon.symm)
    simp only [siteShift_pow_apply, hne', ↓reduceIte, zero_mul]
  · exact fun h ↦ False.elim (h (Finset.mem_univ _))

private lemma mul_siteShift_pow_apply (n : ℕ) [NeZero n] (a : ℕ)
    (M : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) (σ τ : Fin n → Fin 2) :
    (M * siteShift n ^ a) σ τ = M σ (fun i ↦ τ (finShift n i a)) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (fun i ↦ τ (finShift n i a))]
  · simp only [siteShift_pow_apply, ↓reduceIte, mul_one]
  · intro ρ _ hne
    simp only [siteShift_pow_apply, hne, ↓reduceIte, mul_zero]
  · exact fun h ↦ False.elim (h (Finset.mem_univ _))

/-- Periodicity of the cyclic shift: `\Pi_n^n = 1` (so `\Pi_{2t}^{2t} = 1`, line 1709). -/
theorem siteShift_pow_self (n : ℕ) [NeZero n] : siteShift n ^ n = 1 := by
  ext σ τ
  rw [siteShift_pow_apply, Matrix.one_apply]
  have hfin : (fun i ↦ τ (finShift n i n)) = τ := funext fun i ↦ by
    congr 1
    ext
    simp [finShift_val, Nat.mod_eq_of_lt i.2]
  rw [hfin]

theorem siteShift_pow_two_mul_t (t : ℕ) [NeZero t] :
    let : NeZero (2 * t) := ⟨by simp [NeZero.ne t]⟩
    siteShift (2 * t) ^ (2 * t) = 1 :=
  siteShift_pow_self (2 * t)

private lemma siteShift_sq_pow_mod (t : ℕ) [NeZero t] (k : ℕ) :
    let : NeZero (2 * t) := ⟨by simp [NeZero.ne t]⟩
    siteShift (2 * t) ^ (2 * k) = siteShift (2 * t) ^ (2 * (k % t)) := by
  dsimp only
  have hcyc : siteShift (2 * t) ^ (2 * t) = 1 := siteShift_pow_two_mul_t t
  have hk : 2 * k = 2 * (k % t) + (2 * t) * (k / t) := by
    have hdiv := Nat.mod_add_div k t
    linarith
  rw [hk, pow_add, pow_mul (siteShift (2 * t)) (2 * t) (k / t), hcyc, one_pow, mul_one]

private lemma siteShift_two_mul_conjTranspose (t : ℕ) [NeZero t] (τ : Fin t) :
    let : NeZero (2 * t) := ⟨by simp [NeZero.ne t]⟩
    (siteShift (2 * t) ^ (2 * τ.1))ᴴ = siteShift (2 * t) ^ (2 * (-τ).1) := by
  dsimp only
  have hU : siteShift (2 * t) ^ (2 * τ.1) ∈ Matrix.unitaryGroup (Fin (2 * t) → Fin 2) ℂ :=
    Submonoid.pow_mem _ (siteShift_mem_unitaryGroup (2 * t)) (2 * τ.1)
  have h1 : (siteShift (2 * t) ^ (2 * τ.1))ᴴ * siteShift (2 * t) ^ (2 * τ.1) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp hU
  have hmod : (τ.1 + (-τ).1) % t = 0 := by
    rw [← Fin.val_add, add_neg_cancel, Fin.val_zero]
  have h2 : siteShift (2 * t) ^ (2 * τ.1) * siteShift (2 * t) ^ (2 * (-τ).1) = 1 := by
    rw [← pow_add, ← mul_add, siteShift_sq_pow_mod t (τ.1 + (-τ).1), hmod, mul_zero, pow_zero]
  calc (siteShift (2 * t) ^ (2 * τ.1))ᴴ
      = (siteShift (2 * t) ^ (2 * τ.1))ᴴ *
          (siteShift (2 * t) ^ (2 * τ.1) * siteShift (2 * t) ^ (2 * (-τ).1)) := by
          rw [h2, Matrix.mul_one]
    _ = ((siteShift (2 * t) ^ (2 * τ.1))ᴴ * siteShift (2 * t) ^ (2 * τ.1)) *
          siteShift (2 * t) ^ (2 * (-τ).1) := by simp only [Matrix.mul_assoc]
    _ = siteShift (2 * t) ^ (2 * (-τ).1) := by rw [h1, Matrix.one_mul]

private lemma conjMat_siteShift_pow (n : ℕ) [NeZero n] (a : ℕ) :
    conjMat (siteShift n ^ a) = siteShift n ^ a := by
  ext σ τ
  rw [conjMat_apply, siteShift_pow_apply]
  split_ifs <;> simp

/-! ### 2. Projector Algebra for `doubleMomentumProj` (`eq:Yproj`, lines 721–727) -/

private noncomputable def rootPow (t : ℕ) (k : ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * I * (k : ℂ) / (t : ℂ))

private lemma rootPow_add (t : ℕ) (a b : ℤ) :
    rootPow t (a + b) = rootPow t a * rootPow t b := by
  dsimp [rootPow]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma rootPow_neg (t : ℕ) (a : ℤ) :
    rootPow t (-a) = star (rootPow t a) := by
  dsimp [rootPow]
  rw [← Complex.exp_conj]
  congr 1
  simp [Complex.conj_I, Complex.conj_ofReal, map_ofNat]

private lemma rootPow_add_mul (t : ℕ) [NeZero t] (a m : ℤ) :
    rootPow t (a + (t : ℤ) * m) = rootPow t a := by
  have ht : (t : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne t)
  dsimp [rootPow]
  have heq : 2 * (Real.pi : ℂ) * I * ((a + (t : ℤ) * m : ℤ) : ℂ) / (t : ℂ) =
      2 * (Real.pi : ℂ) * I * (a : ℂ) / (t : ℂ) + (m : ℂ) * (2 * (Real.pi : ℂ) * I) := by
    push_cast
    field_simp [ht]
  rw [heq, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma rootPow_eq_one_iff (t : ℕ) [NeZero t] (d : ℤ) :
    rootPow t d = 1 ↔ (t : ℤ) ∣ d := by
  have ht : (t : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne t)
  dsimp [rootPow]
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨k, hk⟩
    have h2pi : (2 * (Real.pi : ℂ) * I) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hc : (d : ℂ) / (t : ℂ) = (k : ℂ) := by
      have hk' : (2 * (Real.pi : ℂ) * I) * ((d : ℂ) / (t : ℂ)) =
          (2 * (Real.pi : ℂ) * I) * (k : ℂ) := by
        calc (2 * (Real.pi : ℂ) * I) * ((d : ℂ) / (t : ℂ))
            = 2 * (Real.pi : ℂ) * I * (d : ℂ) / (t : ℂ) := by ring
          _ = (k : ℂ) * (2 * (Real.pi : ℂ) * I) := hk
          _ = (2 * (Real.pi : ℂ) * I) * (k : ℂ) := by ring
      exact mul_left_cancel₀ h2pi hk'
    have hdc : (d : ℂ) = ((t : ℤ) * k : ℤ) := by
      push_cast
      calc (d : ℂ) = (d : ℂ) / (t : ℂ) * (t : ℂ) := by field_simp [ht]
        _ = (k : ℂ) * (t : ℂ) := by rw [hc]
        _ = (t : ℂ) * (k : ℂ) := mul_comm _ _
    exact ⟨k, Int.cast_injective hdc⟩
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    push_cast
    field_simp [ht]

private lemma sum_rootPow_eq (t : ℕ) [NeZero t] (d : ℤ) :
    (∑ τ : Fin t, rootPow t ((τ.1 : ℤ) * d)) = if (t : ℤ) ∣ d then (t : ℂ) else 0 := by
  by_cases hd : (t : ℤ) ∣ d
  · simp only [hd, ↓reduceIte]
    have h1 : ∀ τ : Fin t, rootPow t ((τ.1 : ℤ) * d) = 1 := fun τ ↦
      (rootPow_eq_one_iff t _).mpr (dvd_mul_of_dvd_right hd _)
    simp [h1]
  · simp only [hd, ↓reduceIte]
    have hshift :
        rootPow t d * (∑ τ : Fin t, rootPow t ((τ.1 : ℤ) * d)) =
          ∑ τ : Fin t, rootPow t ((τ.1 : ℤ) * d) := by
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.addRight (1 : Fin t)) _ _ fun τ ↦ ?_
      change rootPow t d * rootPow t ((τ.1 : ℤ) * d) = rootPow t (((τ + 1).1 : ℤ) * d)
      rw [← rootPow_add]
      have hval : ((τ + 1 : Fin t).1 : ℤ) = (τ.1 : ℤ) + 1 - if τ.1 + 1 < t then 0 else (t : ℤ) := by
        have htpos : 0 < t := NeZero.pos t
        rw [Fin.val_add, Fin.val_one' t]
        by_cases ht1 : t = 1
        · subst ht1; have hτ : τ = 0 := Subsingleton.elim _ _; subst hτ; simp
        · rw [Nat.mod_eq_of_lt (by omega : 1 < t)]
          by_cases hlt : τ.1 + 1 < t
          · simp only [hlt, ↓reduceIte, Nat.mod_eq_of_lt hlt]; omega
          · have heq : τ.1 + 1 = t := by have := τ.2; omega
            simp only [hlt, ↓reduceIte]; rw [heq, Nat.mod_self]; simp; omega
      by_cases hlt : τ.1 + 1 < t
      · have hv : ((τ + 1 : Fin t).1 : ℤ) = (τ.1 : ℤ) + 1 := by
          simp only [hval, hlt, ↓reduceIte]; ring
        rw [hv]; congr 1; ring
      · have hv : ((τ + 1 : Fin t).1 : ℤ) = (τ.1 : ℤ) + 1 - (t : ℤ) := by
          simp only [hval, hlt, ↓reduceIte]
        have heq : d + (τ.1 : ℤ) * d = ((τ + 1 : Fin t).1 : ℤ) * d + (t : ℤ) * d := by
          rw [hv]; ring
        rw [heq, rootPow_add_mul]
    have hmul0 : (rootPow t d - 1) * ∑ τ : Fin t, rootPow t ((τ.1 : ℤ) * d) = 0 := by
      rw [sub_mul, one_mul, hshift, sub_self]
    have hne : rootPow t d - 1 ≠ 0 := sub_ne_zero.mpr ((rootPow_eq_one_iff t d).not.mpr hd)
    exact (mul_eq_zero.mp hmul0).resolve_left hne

private lemma doubleMomentumProj_eq_sum_rootPow (t : ℕ) [NeZero t] (ν : Fin t) :
    let : NeZero (2 * t) := ⟨by simp [NeZero.ne t]⟩
    doubleMomentumProj t ν =
      ((t : ℂ)⁻¹) • ∑ τ : Fin t, rootPow t ((τ.1 : ℤ) * (ν.1 : ℤ)) •
        siteShift (2 * t) ^ (2 * τ.1) := by
  dsimp only
  rw [doubleMomentumProj_def]
  dsimp only
  congr 1
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  congr 1
  dsimp [rootPow]
  congr 1
  push_cast
  ring

private lemma fin_val_neg_int (t : ℕ) [NeZero t] (a : Fin t) :
    ((-a).1 : ℤ) = -(a.1 : ℤ) + (t : ℤ) * (if a.1 = 0 then 0 else 1) := by
  rw [Fin.val_neg]
  by_cases h : a = 0
  · subst h; simp
  · have ha : a.1 < t := a.2
    have ha0 : a.1 ≠ 0 := fun h0 ↦ h (Fin.ext h0)
    simp only [h, ha0, ↓reduceIte]
    omega

/-- Each double-momentum projector `Y^{(\nu)}` is Hermitian (`(Y^{(\nu)})^\dag = Y^{(\nu)}`). -/
theorem doubleMomentumProj_isHermitian (t : ℕ) [NeZero t] (ν : Fin t) :
    (doubleMomentumProj t ν).IsHermitian := by
  have : NeZero (2 * t) := ⟨by simp [NeZero.ne t]⟩
  have hinv : (starRingEnd ℂ) ((t : ℂ)⁻¹) = (t : ℂ)⁻¹ := by
    rw [map_inv₀, Complex.conj_natCast]
  rw [Matrix.IsHermitian, doubleMomentumProj_eq_sum_rootPow]
  rw [Matrix.conjTranspose_smul, Complex.star_def, hinv, Matrix.conjTranspose_sum]
  congr 1
  refine (Fintype.sum_equiv (Equiv.neg (Fin t)) _ _ fun τ ↦ ?_).symm
  rw [Equiv.neg_apply, Matrix.conjTranspose_smul, ← rootPow_neg, siteShift_two_mul_conjTranspose]
  congr 1
  · rw [fin_val_neg_int t τ]
    have hexp : -((-(τ.1 : ℤ) + (t : ℤ) * (if τ.1 = 0 then 0 else 1)) * (ν.1 : ℤ)) =
        (τ.1 : ℤ) * (ν.1 : ℤ) + (t : ℤ) * -((if τ.1 = 0 then (0 : ℤ) else 1) * (ν.1 : ℤ)) := by
      ring
    rw [hexp, rootPow_add_mul]
  · rw [neg_neg]

/-- Entrywise complex conjugation of `Y^{(\nu)}` negates the momentum index:
`(Y^{(\nu)})^* = Y^{(-\nu \bmod t)}`. -/
theorem conjMat_doubleMomentumProj (t : ℕ) [NeZero t] (ν : Fin t) :
    conjMat (doubleMomentumProj t ν) = doubleMomentumProj t (-ν) := by
  have : NeZero (2 * t) := ⟨by simp [NeZero.ne t]⟩
  rw [doubleMomentumProj_eq_sum_rootPow, doubleMomentumProj_eq_sum_rootPow]
  have hsmul : ∀ (c : ℂ) (A : Matrix (Fin (2 * t) → Fin 2) (Fin (2 * t) → Fin 2) ℂ),
      conjMat (c • A) = star c • conjMat A := conjMat_smul
  have hsum : ∀ (f : Fin t → Matrix (Fin (2 * t) → Fin 2) (Fin (2 * t) → Fin 2) ℂ),
      conjMat (∑ τ : Fin t, f τ) = ∑ τ : Fin t, conjMat (f τ) := by
    intro f
    ext σ ρ
    simp [conjMat_apply, Matrix.sum_apply]
  rw [hsmul, Complex.star_def, map_inv₀, Complex.conj_natCast, hsum]
  congr 1
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [hsmul, ← rootPow_neg, conjMat_siteShift_pow]
  congr 1
  rw [fin_val_neg_int t ν, mul_add, ← mul_assoc, mul_comm ((τ.1 : ℤ)) (t : ℤ), mul_assoc,
    rootPow_add_mul, mul_neg]

/-- Orthogonality and idempotence of the double-momentum projectors (line 725):
`Y^{(\nu)} Y^{(\nu')} = \delta_{\nu,\nu'} Y^{(\nu)}`. -/
theorem doubleMomentumProj_mul_doubleMomentumProj (t : ℕ) [NeZero t] (ν ν' : Fin t) :
    doubleMomentumProj t ν * doubleMomentumProj t ν' =
      if ν = ν' then doubleMomentumProj t ν else 0 := by
  have : NeZero (2 * t) := ⟨by simp [NeZero.ne t]⟩
  have ht : (t : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne t)
  rw [doubleMomentumProj_eq_sum_rootPow, doubleMomentumProj_eq_sum_rootPow]
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.sum_mul]
  simp_rw [Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hshift :
      (∑ τ : Fin t, ∑ τ' : Fin t,
        (rootPow t ((τ.1 : ℤ) * (ν.1 : ℤ)) * rootPow t ((τ'.1 : ℤ) * (ν'.1 : ℤ))) •
          (siteShift (2 * t) ^ (2 * τ.1) * siteShift (2 * t) ^ (2 * τ'.1))) =
      ∑ σ : Fin t,
        (rootPow t ((σ.1 : ℤ) * (ν'.1 : ℤ)) *
          ∑ τ : Fin t, rootPow t ((τ.1 : ℤ) * ((ν.1 : ℤ) - (ν'.1 : ℤ)))) •
          siteShift (2 * t) ^ (2 * σ.1) := by
    have hreidx : ∀ τ : Fin t,
        (∑ τ' : Fin t,
          (rootPow t ((τ.1 : ℤ) * (ν.1 : ℤ)) * rootPow t ((τ'.1 : ℤ) * (ν'.1 : ℤ))) •
            (siteShift (2 * t) ^ (2 * τ.1) * siteShift (2 * t) ^ (2 * τ'.1))) =
        ∑ σ : Fin t,
          (rootPow t ((σ.1 : ℤ) * (ν'.1 : ℤ)) *
            rootPow t ((τ.1 : ℤ) * ((ν.1 : ℤ) - (ν'.1 : ℤ)))) •
            siteShift (2 * t) ^ (2 * σ.1) := fun τ ↦ by
      refine Fintype.sum_equiv (Equiv.addLeft τ) _ _ fun τ' ↦ ?_
      change _ =
        (rootPow t (((τ + τ').1 : ℤ) * (ν'.1 : ℤ)) *
          rootPow t ((τ.1 : ℤ) * ((ν.1 : ℤ) - (ν'.1 : ℤ)))) •
          siteShift (2 * t) ^ (2 * (τ + τ').1)
      rw [← pow_add, ← mul_add, siteShift_sq_pow_mod t (τ.1 + τ'.1)]
      have hmod : (τ.1 + τ'.1) % t = (τ + τ').1 := by simp [Fin.val_add]
      rw [hmod]
      congr 1
      have hdiv : ((τ + τ' : Fin t).1 : ℤ) =
          (τ.1 : ℤ) + (τ'.1 : ℤ) - if τ.1 + τ'.1 < t then 0 else (t : ℤ) := by
        rw [Fin.val_add]
        by_cases hlt : τ.1 + τ'.1 < t
        · simp only [hlt, ↓reduceIte, Nat.mod_eq_of_lt hlt]; omega
        · have hlt2 : τ.1 + τ'.1 < 2 * t := by omega
          simp only [hlt, ↓reduceIte]
          rw [show (τ.1 + τ'.1) % t = τ.1 + τ'.1 - t by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]]
          omega
      have hexp : ((τ + τ' : Fin t).1 : ℤ) * (ν'.1 : ℤ) +
          (τ.1 : ℤ) * ((ν.1 : ℤ) - (ν'.1 : ℤ)) =
          ((τ.1 : ℤ) * (ν.1 : ℤ) + (τ'.1 : ℤ) * (ν'.1 : ℤ)) +
            (t : ℤ) * -((if τ.1 + τ'.1 < t then (0 : ℤ) else 1) * (ν'.1 : ℤ)) := by
        rw [hdiv]
        split_ifs <;> ring
      rw [← rootPow_add, ← rootPow_add, hexp, rootPow_add_mul]
    simp_rw [hreidx]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [← Finset.sum_smul, Finset.mul_sum]
  rw [hshift]
  have hdvd : (t : ℤ) ∣ ((ν.1 : ℤ) - (ν'.1 : ℤ)) ↔ ν = ν' := by
    constructor
    · rintro ⟨k, hk⟩
      have hk0 : k = 0 := by
        have h1 : (-(t : ℤ)) < (ν.1 : ℤ) - (ν'.1 : ℤ) := by omega
        have h2 : (ν.1 : ℤ) - (ν'.1 : ℤ) < (t : ℤ) := by omega
        nlinarith [show (0 : ℤ) < t from by exact_mod_cast NeZero.pos t]
      subst hk0
      exact Fin.ext (by omega)
    · rintro rfl
      simp
  simp_rw [sum_rootPow_eq, hdvd]
  by_cases hν : ν = ν'
  · subst hν
    simp only [↓reduceIte]
    have hpull :
        (∑ σ : Fin t,
          (rootPow t ((σ.1 : ℤ) * (ν.1 : ℤ)) * (t : ℂ)) • siteShift (2 * t) ^ (2 * σ.1)) =
        (t : ℂ) • ∑ σ : Fin t,
          rootPow t ((σ.1 : ℤ) * (ν.1 : ℤ)) • siteShift (2 * t) ^ (2 * σ.1) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [mul_comm _ (t : ℂ), ← smul_smul]
    rw [hpull, smul_smul, mul_assoc, inv_mul_cancel₀ ht, mul_one]
  · simp [hν]

/-- Completeness of the double-momentum projectors: `\sum_{\nu=0}^{t-1} Y^{(\nu)} = 1`. -/
theorem sum_doubleMomentumProj (t : ℕ) [NeZero t] :
    ∑ ν : Fin t, doubleMomentumProj t ν = 1 := by
  have : NeZero (2 * t) := ⟨by simp [NeZero.ne t]⟩
  have ht : (t : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne t)
  simp_rw [doubleMomentumProj_eq_sum_rootPow]
  rw [← Finset.smul_sum, Finset.sum_comm]
  have hterm :
      (∑ τ : Fin t, ∑ ν : Fin t,
        rootPow t ((τ.1 : ℤ) * (ν.1 : ℤ)) • siteShift (2 * t) ^ (2 * τ.1)) =
      (t : ℂ) • (1 : Matrix (Fin (2 * t) → Fin 2) (Fin (2 * t) → Fin 2) ℂ) := by
    have hinner : ∀ τ : Fin t,
        (∑ ν : Fin t, rootPow t ((τ.1 : ℤ) * (ν.1 : ℤ)) • siteShift (2 * t) ^ (2 * τ.1)) =
          if τ = 0 then (t : ℂ) • (1 : Matrix _ _ ℂ) else 0 := fun τ ↦ by
      rw [← Finset.sum_smul]
      have hcomm : (∑ ν : Fin t, rootPow t ((τ.1 : ℤ) * (ν.1 : ℤ))) =
          ∑ ν : Fin t, rootPow t ((ν.1 : ℤ) * (τ.1 : ℤ)) := by
        refine Finset.sum_congr rfl fun ν _ ↦ ?_
        rw [mul_comm]
      rw [hcomm, sum_rootPow_eq]
      have hdvd : (t : ℤ) ∣ (τ.1 : ℤ) ↔ τ = 0 := by
        constructor
        · rintro ⟨k, hk⟩
          have hk0 : k = 0 := by
            have h1 : (0 : ℤ) ≤ τ.1 := Int.natCast_nonneg _
            have h2 : (τ.1 : ℤ) < t := Int.ofNat_lt.mpr τ.2
            nlinarith [show (0 : ℤ) < t from by exact_mod_cast NeZero.pos t]
          subst hk0
          simp only [mul_zero] at hk
          exact Fin.ext (Int.ofNat.inj hk)
        · rintro rfl; simp
      simp only [hdvd]
      by_cases h0 : τ = 0
      · subst h0; simp
      · simp [h0]
    simp only [hinner, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hterm, smul_smul, inv_mul_cancel₀ ht, one_smul]

/-- Two-site cyclic shift eigenvalue on sector `\nu` (line 1710):
`\Pi_{2t}^2 Y^{(\nu)} = e^{-2\pi i \nu / t} Y^{(\nu)}`. -/
theorem siteShift_sq_mul_doubleMomentumProj (t : ℕ) [NeZero t] (ν : Fin t) :
    let : NeZero (2 * t) := ⟨by simp [NeZero.ne t]⟩
    siteShift (2 * t) ^ 2 * doubleMomentumProj t ν =
      Complex.exp (-2 * Real.pi * I * (ν.1 : ℂ) / (t : ℂ)) • doubleMomentumProj t ν := by
  dsimp only
  rw [doubleMomentumProj_eq_sum_rootPow]
  rw [Matrix.mul_smul, Matrix.mul_sum]
  simp_rw [Matrix.mul_smul]
  have hreindex :
      (∑ τ : Fin t, rootPow t ((τ.1 : ℤ) * (ν.1 : ℤ)) •
        (siteShift (2 * t) ^ 2 * siteShift (2 * t) ^ (2 * τ.1))) =
      rootPow t (-(ν.1 : ℤ)) •
        ∑ σ : Fin t, rootPow t ((σ.1 : ℤ) * (ν.1 : ℤ)) • siteShift (2 * t) ^ (2 * σ.1) := by
    rw [Finset.smul_sum]
    refine Fintype.sum_equiv (Equiv.addRight (1 : Fin t)) _ _ fun τ ↦ ?_
    change rootPow t ((τ.1 : ℤ) * (ν.1 : ℤ)) •
        (siteShift (2 * t) ^ 2 * siteShift (2 * t) ^ (2 * τ.1)) =
      rootPow t (-(ν.1 : ℤ)) •
        (rootPow t (((τ + 1).1 : ℤ) * (ν.1 : ℤ)) • siteShift (2 * t) ^ (2 * (τ + 1).1))
    rw [← pow_add, show 2 + 2 * τ.1 = 2 * (τ.1 + 1) by ring,
      siteShift_sq_pow_mod t (τ.1 + 1)]
    have hmod : (τ.1 + 1) % t = (τ + 1).1 := by simp [Fin.val_add]
    rw [hmod, smul_smul, ← rootPow_add]
    congr 1
    have hval : ((τ + 1 : Fin t).1 : ℤ) =
        (τ.1 : ℤ) + 1 - if τ.1 + 1 < t then 0 else (t : ℤ) := by
      have htpos : 0 < t := NeZero.pos t
      rw [Fin.val_add, Fin.val_one' t]
      by_cases ht1 : t = 1
      · subst ht1; have hτ : τ = 0 := Subsingleton.elim _ _; subst hτ; simp
      · rw [Nat.mod_eq_of_lt (by omega : 1 < t)]
        by_cases hlt : τ.1 + 1 < t
        · simp only [hlt, ↓reduceIte, Nat.mod_eq_of_lt hlt]; omega
        · have heq : τ.1 + 1 = t := by have := τ.2; omega
          simp only [hlt, ↓reduceIte]; rw [heq, Nat.mod_self]; simp; omega
    by_cases hlt : τ.1 + 1 < t
    · have hv : ((τ + 1 : Fin t).1 : ℤ) = (τ.1 : ℤ) + 1 := by
        simp only [hval, hlt, ↓reduceIte]; ring
      rw [hv]; congr 1; ring
    · have hv : ((τ + 1 : Fin t).1 : ℤ) = (τ.1 : ℤ) + 1 - (t : ℤ) := by
        simp only [hval, hlt, ↓reduceIte]
      have heq : -(ν.1 : ℤ) + ((τ + 1 : Fin t).1 : ℤ) * (ν.1 : ℤ) + (t : ℤ) * (ν.1 : ℤ) =
          (τ.1 : ℤ) * (ν.1 : ℤ) := by
        rw [hv]; ring
      rw [← heq, rootPow_add_mul]
  rw [hreindex, smul_smul, mul_comm ((t : ℂ)⁻¹), ← smul_smul]
  congr 1
  dsimp [rootPow]
  congr 1
  push_cast
  ring

/-- Non-vanishing and strictly positive trace of every sector projector `Y^{(\nu)}` (`t \ge 1`). -/
theorem doubleMomentumProj_trace_pos (t : ℕ) [NeZero t] (ν : Fin t) :
    0 < (doubleMomentumProj t ν).trace.re ∧ opToState (doubleMomentumProj t ν) ≠ 0 := by
  have : NeZero (2 * t) := ⟨by simp [NeZero.ne t]⟩
  let f₀ : Fin (2 * t) → Fin 2 := fun i ↦ if i.1 = 0 then 1 else 0
  have hdiag : doubleMomentumProj t ν f₀ f₀ = (t : ℂ)⁻¹ := by
    rw [doubleMomentumProj_eq_sum_rootPow]
    rw [Matrix.smul_apply, Matrix.sum_apply]
    simp only [Matrix.smul_apply, siteShift_pow_apply, smul_eq_mul]
    have hterm : ∀ τ : Fin t,
        rootPow t ((τ.1 : ℤ) * (ν.1 : ℤ)) *
          (if f₀ = (fun i ↦ f₀ (finShift (2 * t) i (2 * τ.1))) then (1 : ℂ) else 0) =
        if τ = 0 then 1 else 0 := fun τ ↦ by
      by_cases h0 : τ = 0
      · subst h0
        simp [rootPow, finShift_zero]
      · have hne : f₀ ≠ (fun i ↦ f₀ (finShift (2 * t) i (2 * τ.1))) := by
          intro heq
          have hcon := congr_fun heq ⟨0, by omega⟩
          have hz : (finShift (2 * t) ⟨0, by omega⟩ (2 * τ.1)).1 ≠ 0 := by
            simp only [finShift_val, zero_add, Nat.mod_eq_of_lt (by omega : 2 * τ.1 < 2 * t)]
            intro hmul
            exact h0 (Fin.ext (by simp only [Fin.val_zero]; omega))
          have h1 : f₀ ⟨0, by omega⟩ = 1 := by simp [f₀]
          have h2 : f₀ (finShift (2 * t) ⟨0, by omega⟩ (2 * τ.1)) = 0 := by
            simp only [f₀, hz, ↓reduceIte]
          rw [h1, h2] at hcon
          exact absurd hcon (by decide)
        simp only [hne, h0, ↓reduceIte, mul_zero]
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_one]
  have hne : opToState (doubleMomentumProj t ν) ≠ 0 := by
    intro h0
    have := congrFun h0 (f₀, f₀)
    rw [opToState_apply, Pi.zero_apply, hdiag] at this
    exact inv_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne t)) this
  have htr_eq :
      star (opToState (doubleMomentumProj t ν)) ⬝ᵥ opToState (doubleMomentumProj t ν) =
        (doubleMomentumProj t ν).trace := by
    rw [star_opToState_dotProduct, (doubleMomentumProj_isHermitian t ν).eq,
      show doubleMomentumProj t ν * doubleMomentumProj t ν = doubleMomentumProj t ν from by
        simpa using doubleMomentumProj_mul_doubleMomentumProj t ν ν]
  have hsum :
      (doubleMomentumProj t ν).trace.re =
        ∑ p : (Fin (2 * t) → Fin 2) × (Fin (2 * t) → Fin 2),
          ‖opToState (doubleMomentumProj t ν) p‖ ^ 2 := by
    rw [← htr_eq]
    simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.re_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hpos : 0 < (doubleMomentumProj t ν).trace.re := by
    rw [hsum]
    obtain ⟨p₀, hp₀⟩ := Function.ne_iff.mp hne
    exact Finset.sum_pos' (fun p _ ↦ sq_nonneg _)
      ⟨p₀, Finset.mem_univ p₀, sq_pos_of_pos (norm_pos_iff.mpr hp₀)⟩
  exact ⟨hpos, hne⟩

/-- Sector dimension `N_{(\nu,\nu')}` (line 727):
`tr(Y^{(\nu)} \otimes (Y^{(\nu')})^*) = tr(Y^{(\nu)}) tr(Y^{(\nu')})` (matching
`tr(Y^{(\nu)} \otimes Y^{(\nu')})` because `Y^{(\nu')}` is Hermitian and has real trace). -/
theorem doubleMomentumSector_trace_eq (t : ℕ) [NeZero t] (ν ν' : Fin t) :
    (doubleMomentumProj t ν ⊗ₖ conjMat (doubleMomentumProj t ν')).trace =
      (doubleMomentumProj t ν).trace * (doubleMomentumProj t ν').trace ∧
    (doubleMomentumProj t ν ⊗ₖ doubleMomentumProj t ν').trace =
      (doubleMomentumProj t ν).trace * (doubleMomentumProj t ν').trace := by
  have hreal : (conjMat (doubleMomentumProj t ν')).trace = (doubleMomentumProj t ν').trace := by
    rw [trace_conjMat]
    have hH : (doubleMomentumProj t ν').IsHermitian := doubleMomentumProj_isHermitian t ν'
    have htrH : star (doubleMomentumProj t ν').trace = (doubleMomentumProj t ν').trace := by
      calc star (doubleMomentumProj t ν').trace
          = ((doubleMomentumProj t ν')ᴴ).trace := (Matrix.trace_conjTranspose _).symm
        _ = (doubleMomentumProj t ν').trace := by rw [hH.eq]
    exact htrH
  simp only [Matrix.trace_kronecker]
  exact ⟨by rw [hreal], trivial⟩

/-- Orthogonality of the doubled sector projector `Y^{(\nu)} \otimes (Y^{(\nu')})^*` against
operator states `|Y^{(\mu)}\rangle`: `(Y^{(\nu)} \otimes (Y^{(\nu')})^*) |Y^{(\mu)}\rangle =
|Y^{(\nu)}\rangle` iff `\nu = \mu` and `\nu' = \mu`, and `0` otherwise. -/
theorem doubleMomentumSector_mulVec_opToState (t : ℕ) [NeZero t] (ν ν' μ : Fin t) :
    (doubleMomentumProj t ν ⊗ₖ conjMat (doubleMomentumProj t ν')) *ᵥ
        opToState (doubleMomentumProj t μ) =
      if ν = μ ∧ ν' = μ then opToState (doubleMomentumProj t μ) else 0 := by
  rw [kronecker_mulVec_opToState, (doubleMomentumProj_isHermitian t ν').eq,
    doubleMomentumProj_mul_doubleMomentumProj]
  by_cases h1 : ν = μ
  · subst h1
    simp only [↓reduceIte, true_and, doubleMomentumProj_mul_doubleMomentumProj]
    by_cases h2 : ν = ν'
    · subst h2; simp
    · have hne : ν' ≠ ν := fun h ↦ h2 h.symm
      simp only [h2, hne, ↓reduceIte]
      ext ⟨a, b⟩
      simp [opToState_apply]
  · simp only [h1, false_and, ↓reduceIte]
    ext ⟨a, b⟩
    simp [opToState_apply]

/-! ### 3. Double Translation Symmetry (`eq:doubletranslation`) & Dual-Unitary Fixed Vectors -/

private lemma evenIdx_add_two {t : ℕ} [NeZero t] (j : Fin t) :
    (⟨2 * j.1, by omega⟩ : Fin (2 * t)) + 2 =
      ⟨2 * (j + 1).1, by have := (j + 1).isLt; omega⟩ := by
  ext
  have ht : 0 < t := NeZero.pos t
  have h2 : (2 : Fin (2 * t)).1 = 2 % (2 * t) := rfl
  simp only [Fin.val_add, h2]
  rw [Nat.add_mod_mod]
  by_cases ht1 : t = 1
  · subst ht1; omega
  · have h1 : (1 : Fin t).1 = 1 := Nat.mod_eq_of_lt (by omega : 1 < t)
    rw [h1, show 2 * j.1 + 2 = 2 * (j.1 + 1) by ring, Nat.mul_mod_mul_left]

private lemma oddIdx_add_two {t : ℕ} [NeZero t] (j : Fin t) :
    (⟨2 * j.1 + 1, by omega⟩ : Fin (2 * t)) + 2 =
      ⟨2 * (j + 1).1 + 1, by have := (j + 1).isLt; omega⟩ := by
  ext
  have ht : 0 < t := NeZero.pos t
  have h2 : (2 : Fin (2 * t)).1 = 2 % (2 * t) := rfl
  simp only [Fin.val_add, h2]
  rw [Nat.add_mod_mod]
  by_cases ht1 : t = 1
  · subst ht1; simp
  · have h1 : (1 : Fin t).1 = 1 := Nat.mod_eq_of_lt (by omega : 1 < t)
    rw [h1]
    have hdiv := Nat.mod_add_div (j.1 + 1) t
    have hmodlt : (j.1 + 1) % t < t := Nat.mod_lt _ ht
    have heq : 2 * j.1 + 1 + 2 = 2 * ((j.1 + 1) % t) + 1 + ((j.1 + 1) / t) * (2 * t) := by
      linarith
    rw [heq, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt (by omega : 2 * ((j.1 + 1) % t) + 1 < 2 * t)]

private lemma siteShift_sq_mul_evenBrickLayer (t : ℕ) [NeZero t]
    (G : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    let : NeZero (2 * t) := ⟨by simp [NeZero.ne t]⟩
    siteShift (2 * t) ^ 2 * evenBrickLayer (fun _ : Fin t ↦ G) =
      evenBrickLayer (fun _ : Fin t ↦ G) * siteShift (2 * t) ^ 2 := by
  dsimp only
  ext σ τ
  rw [siteShift_pow_mul_apply, mul_siteShift_pow_apply, evenBrickLayer_apply,
    evenBrickLayer_apply]
  refine (Fintype.prod_equiv (Equiv.addRight (1 : Fin t)) _ _ fun j ↦ ?_).symm
  have hR_eq : (Equiv.addRight (1 : Fin t)) j = j + 1 := rfl
  have hpairL : pairEquiv t (fun i ↦ σ (finShiftInv (2 * t) i 2)) (j + 1) = pairEquiv t σ j := by
    ext1
    · simp only [pairEquiv_apply]
      congr 1
      rw [← finShiftInv_finShift (2 * t) ⟨2 * j.1, by omega⟩ 2]
      congr 1
      have hsh : finShift (2 * t) ⟨2 * j.1, by omega⟩ 2 =
          (⟨2 * j.1, by omega⟩ : Fin (2 * t)) + 2 := by
        ext; simp [finShift_val, Fin.val_add]
      rw [hsh]
      exact (evenIdx_add_two j).symm
    · simp only [pairEquiv_apply]
      congr 1
      rw [← finShiftInv_finShift (2 * t) ⟨2 * j.1 + 1, by omega⟩ 2]
      congr 1
      have hsh : finShift (2 * t) ⟨2 * j.1 + 1, by omega⟩ 2 =
          (⟨2 * j.1 + 1, by omega⟩ : Fin (2 * t)) + 2 := by
        ext; simp [finShift_val, Fin.val_add]
      rw [hsh]
      exact (oddIdx_add_two j).symm
  have hpairR : pairEquiv t (fun i ↦ τ (finShift (2 * t) i 2)) j = pairEquiv t τ (j + 1) := by
    ext1
    · simp only [pairEquiv_apply]
      congr 1
      have hsh : finShift (2 * t) ⟨2 * j.1, by omega⟩ 2 =
          (⟨2 * j.1, by omega⟩ : Fin (2 * t)) + 2 := by
        ext; simp [finShift_val, Fin.val_add]
      rw [hsh]
      exact evenIdx_add_two j
    · simp only [pairEquiv_apply]
      congr 1
      have hsh : finShift (2 * t) ⟨2 * j.1 + 1, by omega⟩ 2 =
          (⟨2 * j.1 + 1, by omega⟩ : Fin (2 * t)) + 2 := by
        ext; simp [finShift_val, Fin.val_add]
      rw [hsh]
      exact oddIdx_add_two j
  rw [hR_eq, hpairL, hpairR]

/-- Any two-site shift power `\Pi_{2t}^{2\tau}` commutes with a time-translation-invariant
brickwork column `evenBrickLayer (fun _ ↦ G)`. -/
theorem siteShift_two_mul_comm_evenBrickLayer (t : ℕ) [NeZero t] (τ : ℕ)
    (G : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    let : NeZero (2 * t) := ⟨by simp [NeZero.ne t]⟩
    Commute (siteShift (2 * t) ^ (2 * τ)) (evenBrickLayer (fun _ : Fin t ↦ G)) := by
  dsimp only
  rw [Commute, SemiconjBy, pow_mul]
  exact Commute.pow_left (siteShift_sq_mul_evenBrickLayer t G) τ

private lemma matrixExpectation_comm_const {Ω m : Type*} [MeasurableSpace Ω] [Fintype m]
    (μ : Measure Ω) (C : Matrix m m ℂ) (F : Ω → Matrix m m ℂ)
    (hF : ∀ i j, Integrable (fun ω ↦ F ω i j) μ) (hcomm : ∀ ω, Commute C (F ω)) :
    Commute C (matrixExpectation μ F) := by
  ext i j
  change (C * matrixExpectation μ F) i j = (matrixExpectation μ F * C) i j
  simp only [Matrix.mul_apply, matrixExpectation_apply]
  have hL : (∑ k : m, C i k * ∫ ω, F ω k j ∂μ) = ∑ k : m, ∫ ω, C i k * F ω k j ∂μ := by
    refine Finset.sum_congr rfl fun k _ ↦ (integral_const_mul _ _).symm
  have hR : (∑ k : m, (∫ ω, F ω i k ∂μ) * C k j) = ∑ k : m, ∫ ω, F ω i k * C k j ∂μ := by
    refine Finset.sum_congr rfl fun k _ ↦ (integral_mul_const _ _).symm
  rw [hL, hR, ← MeasureTheory.integral_finsetSum _ fun k _ ↦ (hF k j).const_mul (C i k),
    ← MeasureTheory.integral_finsetSum _ fun k _ ↦ (hF i k).mul_const (C k j)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  exact congr_fun (congr_fun (hcomm ω) i) j

private lemma unitary_entry_norm_le_one {m : Type*} [Fintype m] [DecidableEq m]
    {U : Matrix m m ℂ} (hU : U ∈ Matrix.unitaryGroup m ℂ) (i j : m) :
    ‖U i j‖ ≤ 1 := by
  have hUU : U * Uᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
  have h1 : (U * Uᴴ) i i = 1 := by simp [hUU]
  have hre := congrArg Complex.re h1
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.one_re, Complex.re_sum,
    Complex.star_def] at hre
  have hsum : ∑ k : m, ‖U i k‖ ^ 2 = (1 : ℝ) := by
    refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans hre
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.mul_re, Complex.conj_re,
      Complex.conj_im]
    ring
  have hj : ‖U i j‖ ^ 2 ≤ (1 : ℝ) := by
    rw [← hsum]
    exact Finset.single_le_sum (fun k _ ↦ sq_nonneg ‖U i k‖) (Finset.mem_univ j)
  nlinarith [norm_nonneg (U i j)]

private lemma integrable_kron_evenBrick_left {Ω : Type*} [MeasurableSpace Ω] (t : ℕ)
    (μ : Measure Ω) [IsFiniteMeasure μ] (g : Ω → Matrix (Fin 2) (Fin 2) ℂ) (hg : Measurable g)
    (hg_u : ∀ ω, g ω ∈ Matrix.unitaryGroup (Fin 2) ℂ) (i j) :
    Integrable (fun ω ↦
      (evenBrickLayer (fun _ : Fin t ↦ g ω ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) ⊗ₖ
        conjMat (evenBrickLayer (fun _ : Fin t ↦ g ω ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))))
        i j) μ := by
  let L : Ω → Matrix (Fin (2 * t) → Fin 2) (Fin (2 * t) → Fin 2) ℂ :=
    fun ω ↦ evenBrickLayer (fun _ : Fin t ↦ g ω ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))
  have hm : Measurable (fun ω ↦ (L ω ⊗ₖ conjMat (L ω)) i j) := by
    simp only [L, Matrix.kroneckerMap_apply, conjMat_apply, Complex.star_def, evenBrickLayer_apply]
    exact (Finset.measurable_prod _ fun _ _ ↦
      (Matrix.measurable_apply.comp hg).mul measurable_const).mul
      (continuous_conj.measurable.comp (Finset.measurable_prod _ fun _ _ ↦
        (Matrix.measurable_apply.comp hg).mul measurable_const))
  have hbd : ∀ ω σ τ, ‖L ω σ τ‖ ≤ 1 := fun ω σ τ ↦ by
    refine unitary_entry_norm_le_one (evenBrickLayer_mem_unitaryGroup fun _ : Fin t ↦ ?_) σ τ
    rw [Matrix.mem_unitaryGroup_iff]
    change (g ω ⊗ₖ 1) * (g ω ⊗ₖ 1)ᴴ = 1
    have hconj : (g ω ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ = (g ω)ᴴ ⊗ₖ 1 := by
      ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩; simp [Matrix.one_apply, eq_comm, apply_ite star]
    have hg1 : g ω * (g ω)ᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp (hg_u ω)
    rw [hconj, ← Matrix.mul_kronecker_mul, hg1, Matrix.mul_one, Matrix.one_kronecker_one]
  refine Integrable.of_bound hm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω ↦ ?_)
  simp only [Matrix.kroneckerMap_apply, conjMat_apply, norm_mul, norm_star]
  have h1 := hbd ω i.1 j.1
  have h2 := hbd ω i.2 j.2
  nlinarith [norm_nonneg (L ω i.1 j.1), norm_nonneg (L ω i.2 j.2)]

private lemma integrable_kron_evenBrick_right {Ω : Type*} [MeasurableSpace Ω] (t : ℕ)
    (μ : Measure Ω) [IsFiniteMeasure μ] (g : Ω → Matrix (Fin 2) (Fin 2) ℂ) (hg : Measurable g)
    (hg_u : ∀ ω, g ω ∈ Matrix.unitaryGroup (Fin 2) ℂ) (i j) :
    Integrable (fun ω ↦
      (evenBrickLayer (fun _ : Fin t ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ g ω) ⊗ₖ
        conjMat (evenBrickLayer (fun _ : Fin t ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ g ω)))
        i j) μ := by
  let R : Ω → Matrix (Fin (2 * t) → Fin 2) (Fin (2 * t) → Fin 2) ℂ :=
    fun ω ↦ evenBrickLayer (fun _ : Fin t ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ g ω)
  have hm : Measurable (fun ω ↦ (R ω ⊗ₖ conjMat (R ω)) i j) := by
    simp only [R, Matrix.kroneckerMap_apply, conjMat_apply, Complex.star_def, evenBrickLayer_apply]
    exact (Finset.measurable_prod _ fun _ _ ↦
      measurable_const.mul (Matrix.measurable_apply.comp hg)).mul
      (continuous_conj.measurable.comp (Finset.measurable_prod _ fun _ _ ↦
        measurable_const.mul (Matrix.measurable_apply.comp hg)))
  have hbd : ∀ ω σ τ, ‖R ω σ τ‖ ≤ 1 := fun ω σ τ ↦ by
    refine unitary_entry_norm_le_one (evenBrickLayer_mem_unitaryGroup fun _ : Fin t ↦ ?_) σ τ
    rw [Matrix.mem_unitaryGroup_iff]
    change ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ g ω) *
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ g ω)ᴴ = 1
    have hconj : ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ g ω)ᴴ = 1 ⊗ₖ (g ω)ᴴ := by
      ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩; simp [Matrix.one_apply, eq_comm, apply_ite star]
    have hg1 : g ω * (g ω)ᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp (hg_u ω)
    rw [hconj, ← Matrix.mul_kronecker_mul, hg1, Matrix.mul_one, Matrix.one_kronecker_one]
  refine Integrable.of_bound hm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω ↦ ?_)
  simp only [Matrix.kroneckerMap_apply, conjMat_apply, norm_mul, norm_star]
  have h1 := hbd ω i.1 j.1
  have h2 := hbd ω i.2 j.2
  nlinarith [norm_nonneg (R ω i.1 j.1), norm_nonneg (R ω i.2 j.2)]

/-- Global `\mathbb{Z}_t \times \mathbb{Z}_t` two-site translation symmetry (`eq:doubletranslation`,
line 714): `[\Pi_{2t}^{2\tau_1} \otimes \Pi_{2t}^{2\tau_2}, \mathcal{T}] = 0`. -/
theorem sffTransferMatrix_comm_doubleShift {Ω : Type*} [MeasurableSpace Ω]
    (t : ℕ) [NeZero t] (V W : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (u v : Ω → Matrix (Fin 2) (Fin 2) ℂ) (hu : Measurable u) (hv : Measurable v)
    (hu_u : ∀ ω, u ω ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hv_u : ∀ ω, v ω ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (τ₁ τ₂ : ℕ) :
    let : NeZero (2 * t) := ⟨by simp [NeZero.ne t]⟩
    Commute ((siteShift (2 * t) ^ (2 * τ₁)) ⊗ₖ (siteShift (2 * t) ^ (2 * τ₂)))
      (sffTransferMatrix t V W μ u v) := by
  dsimp only
  let P := (siteShift (2 * t) ^ (2 * τ₁)) ⊗ₖ (siteShift (2 * t) ^ (2 * τ₂))
  have hcomm_kron : ∀ (A B : Matrix (Fin (2 * t) → Fin 2) (Fin (2 * t) → Fin 2) ℂ),
      Commute (siteShift (2 * t) ^ (2 * τ₁)) A →
      Commute (siteShift (2 * t) ^ (2 * τ₂)) B →
      Commute P (A ⊗ₖ B) := fun A B hA hB ↦ by
    dsimp [Commute, SemiconjBy, P] at hA hB ⊢
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hA, hB]
  have hcomm_S : ∀ k : ℕ, Commute (siteShift (2 * t) ^ k) (siteShift (2 * t)) := fun k ↦ by
    dsimp [Commute, SemiconjBy]; rw [← pow_succ', ← pow_succ]
  have hcomm_SH : ∀ k : ℕ, Commute (siteShift (2 * t) ^ k) (siteShift (2 * t))ᴴ := fun k ↦ by
    have hS := siteShift_mem_unitaryGroup (2 * t)
    have h1 : siteShift (2 * t) * (siteShift (2 * t))ᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hS
    have h2 : (siteShift (2 * t))ᴴ * siteShift (2 * t) = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hS
    have hstep : siteShift (2 * t) * (siteShift (2 * t))ᴴ =
        (siteShift (2 * t))ᴴ * siteShift (2 * t) := h1.trans h2.symm
    exact Commute.pow_left hstep k
  have hcomm_ST : ∀ k : ℕ, Commute (siteShift (2 * t) ^ k) (siteShift (2 * t))ᵀ := fun k ↦ by
    have heq : (siteShift (2 * t))ᵀ = (siteShift (2 * t))ᴴ := by
      ext σ τ; simp [Matrix.transpose_apply, Matrix.conjTranspose_apply, siteShift_apply]
    rw [heq]; exact hcomm_SH k
  have hcomm_O : ∀ a₁ a₂ : ℕ,
      Commute ((siteShift (2 * t) ^ (2 * a₁)) ⊗ₖ (siteShift (2 * t) ^ (2 * a₂)))
        (disorderChannel μ u v t) := fun a₁ a₂ ↦ by
    let Pa := (siteShift (2 * t) ^ (2 * a₁)) ⊗ₖ (siteShift (2 * t) ^ (2 * a₂))
    have hck : ∀ (A B : Matrix (Fin (2 * t) → Fin 2) (Fin (2 * t) → Fin 2) ℂ),
        Commute (siteShift (2 * t) ^ (2 * a₁)) A →
        Commute (siteShift (2 * t) ^ (2 * a₂)) B →
        Commute Pa (A ⊗ₖ B) := fun A B hA hB ↦ by
      dsimp [Commute, SemiconjBy, Pa] at hA hB ⊢
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hA, hB]
    rw [disorderChannel_def]
    refine Commute.mul_right ?_ ?_
    · refine matrixExpectation_comm_const μ Pa _
        (integrable_kron_evenBrick_left t μ u hu hu_u) fun ω ↦ hck _ _
        (siteShift_two_mul_comm_evenBrickLayer t a₁ _) ?_
      have hconj := congrArg conjMat (siteShift_two_mul_comm_evenBrickLayer t a₂
        (u ω ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))).eq
      rw [Commute, SemiconjBy]
      simpa [conjMat_mul, conjMat_siteShift_pow] using hconj
    · refine matrixExpectation_comm_const μ Pa _
        (integrable_kron_evenBrick_right t μ v hv hv_u) fun ω ↦ hck _ _
        (siteShift_two_mul_comm_evenBrickLayer t a₁ _) ?_
      have hconj := congrArg conjMat (siteShift_two_mul_comm_evenBrickLayer t a₂
        ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ v ω)).eq
      rw [Commute, SemiconjBy]
      simpa [conjMat_mul, conjMat_siteShift_pow] using hconj
  have hcomm_OH : Commute P (disorderChannel μ u v t)ᴴ := by
    let σ₁ : Fin t := ⟨τ₁ % t, Nat.mod_lt _ (NeZero.pos t)⟩
    let σ₂ : Fin t := ⟨τ₂ % t, Nat.mod_lt _ (NeZero.pos t)⟩
    have hP_H : Pᴴ = (siteShift (2 * t) ^ (2 * (-σ₁).1)) ⊗ₖ
        (siteShift (2 * t) ^ (2 * (-σ₂).1)) := by
      have hP1 : (siteShift (2 * t) ^ (2 * τ₁))ᴴ = siteShift (2 * t) ^ (2 * (-σ₁).1) := by
        rw [siteShift_sq_pow_mod t τ₁]
        exact siteShift_two_mul_conjTranspose t σ₁
      have hP2 : (siteShift (2 * t) ^ (2 * τ₂))ᴴ = siteShift (2 * t) ^ (2 * (-σ₂).1) := by
        rw [siteShift_sq_pow_mod t τ₂]
        exact siteShift_two_mul_conjTranspose t σ₂
      ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
      simp only [P, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, star_mul']
      rw [← Matrix.conjTranspose_apply (siteShift (2 * t) ^ (2 * τ₁)),
        ← Matrix.conjTranspose_apply (siteShift (2 * t) ^ (2 * τ₂)), hP1, hP2]
    have hcomm_neg : Commute (Pᴴ) (disorderChannel μ u v t) := by
      rw [hP_H]
      exact hcomm_O (-σ₁).1 (-σ₂).1
    have hct := congrArg Matrix.conjTranspose hcomm_neg.eq
    rw [Commute, SemiconjBy]
    simpa [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] using hct.symm
  have hcomm_V : Commute P
      (evenBrickLayer (fun _ : Fin t ↦ reshuffleGate V) ⊗ₖ
        conjMat (evenBrickLayer (fun _ : Fin t ↦ reshuffleGate V))) := by
    refine hcomm_kron _ _ (siteShift_two_mul_comm_evenBrickLayer t τ₁ _) ?_
    have hconj := congrArg conjMat (siteShift_two_mul_comm_evenBrickLayer t τ₂ (reshuffleGate V)).eq
    rw [Commute, SemiconjBy]
    simpa [conjMat_mul, conjMat_siteShift_pow] using hconj
  have hcomm_W : Commute P
      (evenBrickLayer (fun _ : Fin t ↦ reshuffleGate W) ⊗ₖ
        conjMat (evenBrickLayer (fun _ : Fin t ↦ reshuffleGate W))) := by
    refine hcomm_kron _ _ (siteShift_two_mul_comm_evenBrickLayer t τ₁ _) ?_
    have hconj := congrArg conjMat (siteShift_two_mul_comm_evenBrickLayer t τ₂ (reshuffleGate W)).eq
    rw [Commute, SemiconjBy]
    simpa [conjMat_mul, conjMat_siteShift_pow] using hconj
  have hcomm_S : Commute P (siteShift (2 * t) ⊗ₖ conjMat (siteShift (2 * t))) := by
    refine hcomm_kron _ _ (hcomm_S (2 * τ₁)) ?_
    have hconj : conjMat (siteShift (2 * t)) = siteShift (2 * t) := by
      simpa using conjMat_siteShift_pow (2 * t) 1
    rw [hconj]
    exact hcomm_S (2 * τ₂)
  have hcomm_SH : Commute P ((siteShift (2 * t))ᴴ ⊗ₖ (siteShift (2 * t))ᵀ) :=
    hcomm_kron _ _ (hcomm_SH (2 * τ₁)) (hcomm_ST (2 * τ₂))
  rw [sffTransferMatrix_def]
  dsimp only
  exact ((((hcomm_V.mul_right hcomm_OH).mul_right hcomm_S).mul_right hcomm_W).mul_right
    hcomm_SH).mul_right (hcomm_O τ₁ τ₂)

private lemma sum_kronecker {ι m n : Type*} (s : Finset ι)
    (A : ι → Matrix m m ℂ) (B : Matrix n n ℂ) :
    (∑ i ∈ s, A i) ⊗ₖ B = ∑ i ∈ s, (A i ⊗ₖ B) := by
  ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
  simp [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]

private lemma kronecker_sum {ι m n : Type*} (s : Finset ι)
    (A : Matrix m m ℂ) (B : ι → Matrix n n ℂ) :
    A ⊗ₖ (∑ i ∈ s, B i) = ∑ i ∈ s, (A ⊗ₖ B i) := by
  ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
  simp [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]

/-- Commutation with double-momentum sector projectors (`eq:doubletranslation`, line 720):
`sffTransferMatrix` commutes with both `Y^{(\nu)} \otimes (Y^{(\nu')})^*` and
`Y^{(\nu)} \otimes Y^{(\nu')}`, block-diagonalising `\mathcal{T}` across sectors. -/
theorem sffTransferMatrix_comm_doubleMomentumProj {Ω : Type*} [MeasurableSpace Ω]
    (t : ℕ) [NeZero t] (V W : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (u v : Ω → Matrix (Fin 2) (Fin 2) ℂ) (hu : Measurable u) (hv : Measurable v)
    (hu_u : ∀ ω, u ω ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hv_u : ∀ ω, v ω ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (ν ν' : Fin t) :
    Commute (doubleMomentumProj t ν ⊗ₖ conjMat (doubleMomentumProj t ν'))
      (sffTransferMatrix t V W μ u v) ∧
    Commute (doubleMomentumProj t ν ⊗ₖ doubleMomentumProj t ν')
      (sffTransferMatrix t V W μ u v) := by
  have hcomm_raw : ∀ a b : Fin t,
      Commute (doubleMomentumProj t a ⊗ₖ doubleMomentumProj t b)
        (sffTransferMatrix t V W μ u v) := fun a b ↦ by
    have : NeZero (2 * t) := ⟨by simp [NeZero.ne t]⟩
    have hdecomp :
        doubleMomentumProj t a ⊗ₖ doubleMomentumProj t b =
          ((t : ℂ)⁻¹ * (t : ℂ)⁻¹) •
            ∑ τ₁ : Fin t, ∑ τ₂ : Fin t,
              (rootPow t ((τ₁.1 : ℤ) * (a.1 : ℤ)) * rootPow t ((τ₂.1 : ℤ) * (b.1 : ℤ))) •
                ((siteShift (2 * t) ^ (2 * τ₁.1)) ⊗ₖ (siteShift (2 * t) ^ (2 * τ₂.1))) := by
      rw [doubleMomentumProj_eq_sum_rootPow, doubleMomentumProj_eq_sum_rootPow,
        Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]
      congr 1
      rw [sum_kronecker]
      refine Finset.sum_congr rfl fun τ₁ _ ↦ ?_
      rw [kronecker_sum]
      refine Finset.sum_congr rfl fun τ₂ _ ↦ ?_
      rw [Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]
    rw [hdecomp]
    refine Commute.smul_left (Commute.sum_left _ _ _ fun τ₁ _ ↦
      Commute.sum_left _ _ _ fun τ₂ _ ↦ Commute.smul_left ?_ _) _
    exact sffTransferMatrix_comm_doubleShift t V W μ u v hu hv hu_u hv_u τ₁.1 τ₂.1
  exact ⟨by rw [conjMat_doubleMomentumProj]; exact hcomm_raw ν (-ν'), hcomm_raw ν ν'⟩

private lemma unitary_comm_kron_conj_mulVec_opToState {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U A : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) (hcomm : Commute A U) :
    (U ⊗ₖ conjMat U) *ᵥ opToState A = opToState A := by
  have hU1 : U * Uᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
  rw [kronecker_mulVec_opToState, ← hcomm.eq, Matrix.mul_assoc, hU1, Matrix.mul_one]

private lemma unitary_comm_kron_conj_adj_mulVec_opToState {ι : Type*} [Fintype ι]
    [DecidableEq ι] {U A : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ)
    (hcomm : Commute A U) :
    ((U ⊗ₖ conjMat U)ᴴ) *ᵥ opToState A = opToState A := by
  have hconj : (U ⊗ₖ conjMat U)ᴴ = Uᴴ ⊗ₖ conjMat Uᴴ := by
    ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩; simp [Matrix.conjTranspose_apply, star_mul, mul_comm]
  rw [hconj, kronecker_mulVec_opToState, Matrix.conjTranspose_conjTranspose]
  have hUH : Commute A Uᴴ := by
    have hU1 : Uᴴ * U = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
    have hU2 : U * Uᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
    calc A * Uᴴ
        = (Uᴴ * U) * A * Uᴴ := by rw [hU1, Matrix.one_mul]
      _ = Uᴴ * (U * A) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = Uᴴ * (A * U) * Uᴴ := by rw [← hcomm.eq]
      _ = Uᴴ * A * (U * Uᴴ) := by simp only [Matrix.mul_assoc]
      _ = Uᴴ * A := by rw [hU2, Matrix.mul_one]
  rw [← hUH.eq, Matrix.mul_assoc,
    show Uᴴ * U = 1 by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU,
    Matrix.mul_one]

private lemma matrixExpectation_mulVec_fixed {Ω m : Type*} [MeasurableSpace Ω] [Fintype m]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Ω → Matrix m m ℂ) (v : m → ℂ)
    (hF_int : ∀ i j, Integrable (fun ω ↦ F ω i j) μ)
    (hfix : ∀ ω, F ω *ᵥ v = v) :
    matrixExpectation μ F *ᵥ v = v := by
  ext i
  simp only [Matrix.mulVec, dotProduct, matrixExpectation_apply]
  have hterm : ∀ j : m, (∫ ω, F ω i j ∂μ) * v j = ∫ ω, F ω i j * v j ∂μ := fun j ↦
    (integral_mul_const (v j) _).symm
  simp_rw [hterm]
  rw [← MeasureTheory.integral_finsetSum _ fun j _ ↦ (hF_int i j).mul_const (v j)]
  have hpt : (fun ω ↦ ∑ j : m, F ω i j * v j) = fun _ ↦ v i := funext fun ω ↦ by
    simpa [Matrix.mulVec, dotProduct] using congrFun (hfix ω) i
  rw [hpt, integral_const]
  simp

/-- Dual-unitary fixed-point eigenvectors (`eq:eigs`, line 731): when `V, W` are dual-unitary and
`u, v` are unitary-valued under a probability measure `μ`, every double-momentum operator state
`|Y^{(\nu)}\rangle` (`opToState (doubleMomentumProj t ν)`) is an exact eigenvector of
`sffTransferMatrix t V W μ u v` with eigenvalue `1`. -/
theorem sffTransferMatrix_dualUnitary_mulVec_doubleMomentumProj {Ω : Type*} [MeasurableSpace Ω]
    (t : ℕ) [NeZero t]
    {V W : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hV : IsDualUnitary V) (hW : IsDualUnitary W)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (u v : Ω → Matrix (Fin 2) (Fin 2) ℂ) (hu : Measurable u) (hv : Measurable v)
    (hu_u : ∀ ω, u ω ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hv_u : ∀ ω, v ω ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (ν : Fin t) :
    sffTransferMatrix t V W μ u v *ᵥ opToState (doubleMomentumProj t ν) =
      opToState (doubleMomentumProj t ν) := by
  have hne : NeZero (2 * t) := ⟨by simp [NeZero.ne t]⟩
  have hshift : ∀ τ : Fin t,
      sffTransferMatrix t V W μ u v *ᵥ opToState (siteShift (2 * t) ^ (2 * τ.1)) =
        opToState (siteShift (2 * t) ^ (2 * τ.1)) := by
    intro τ
    let A := siteShift (2 * t) ^ (2 * τ.1)
    let Vcol := evenBrickLayer (fun _ : Fin t ↦ reshuffleGate V)
    let Wcol := evenBrickLayer (fun _ : Fin t ↦ reshuffleGate W)
    let S := siteShift (2 * t)
    let FL : Ω → Matrix (Fin (2 * t) → Fin 2) (Fin (2 * t) → Fin 2) ℂ :=
      fun ω ↦ evenBrickLayer (fun _ : Fin t ↦ u ω ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))
    let FR : Ω → Matrix (Fin (2 * t) → Fin 2) (Fin (2 * t) → Fin 2) ℂ :=
      fun ω ↦ evenBrickLayer (fun _ : Fin t ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ v ω)
    have hFL_u : ∀ ω, FL ω ∈ Matrix.unitaryGroup _ ℂ := fun ω ↦
      evenBrickLayer_mem_unitaryGroup fun _ ↦ by
        rw [Matrix.mem_unitaryGroup_iff]
        change (u ω ⊗ₖ 1) * (u ω ⊗ₖ 1)ᴴ = 1
        have hc : (u ω ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ = (u ω)ᴴ ⊗ₖ 1 := by
          ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩; simp [Matrix.one_apply, eq_comm, apply_ite star]
        have hu1 : u ω * (u ω)ᴴ = 1 := by
          simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp (hu_u ω)
        rw [hc, ← Matrix.mul_kronecker_mul, hu1, Matrix.mul_one, Matrix.one_kronecker_one]
    have hFR_u : ∀ ω, FR ω ∈ Matrix.unitaryGroup _ ℂ := fun ω ↦
      evenBrickLayer_mem_unitaryGroup fun _ ↦ by
        rw [Matrix.mem_unitaryGroup_iff]
        change ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ v ω) *
          ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ v ω)ᴴ = 1
        have hc : ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ v ω)ᴴ = 1 ⊗ₖ (v ω)ᴴ := by
          ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩; simp [Matrix.one_apply, eq_comm, apply_ite star]
        have hv1 : v ω * (v ω)ᴴ = 1 := by
          simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp (hv_u ω)
        rw [hc, ← Matrix.mul_kronecker_mul, hv1, Matrix.mul_one, Matrix.one_kronecker_one]
    have hFL_int : ∀ i j, Integrable (fun ω ↦ (FL ω ⊗ₖ conjMat (FL ω)) i j) μ :=
      integrable_kron_evenBrick_left t μ u hu hu_u
    have hFR_int : ∀ i j, Integrable (fun ω ↦ (FR ω ⊗ₖ conjMat (FR ω)) i j) μ :=
      integrable_kron_evenBrick_right t μ v hv hv_u
    have hFLH_int : ∀ i j, Integrable (fun ω ↦ (FL ω ⊗ₖ conjMat (FL ω))ᴴ i j) μ := fun i j ↦ by
      have hc : Integrable (fun ω ↦ Complex.conjCLE ((FL ω ⊗ₖ conjMat (FL ω)) j i)) μ :=
        Complex.conjCLE.integrable_comp_iff.mpr (hFL_int j i)
      simpa only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conjCLE_apply] using hc
    have hFRH_int : ∀ i j, Integrable (fun ω ↦ (FR ω ⊗ₖ conjMat (FR ω))ᴴ i j) μ := fun i j ↦ by
      have hc : Integrable (fun ω ↦ Complex.conjCLE ((FR ω ⊗ₖ conjMat (FR ω)) j i)) μ :=
        Complex.conjCLE.integrable_comp_iff.mpr (hFR_int j i)
      simpa only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conjCLE_apply] using hc
    have hO_fix : disorderChannel μ u v t *ᵥ opToState A = opToState A := by
      rw [disorderChannel_def, ← Matrix.mulVec_mulVec]
      have hR : matrixExpectation μ (fun ω ↦ FR ω ⊗ₖ conjMat (FR ω)) *ᵥ opToState A =
          opToState A := matrixExpectation_mulVec_fixed μ _ _ hFR_int fun ω ↦
        unitary_comm_kron_conj_mulVec_opToState (hFR_u ω)
          (siteShift_two_mul_comm_evenBrickLayer t τ.1 _)
      dsimp only [FR] at hR
      rw [hR]
      exact matrixExpectation_mulVec_fixed μ _ _ hFL_int fun ω ↦
        unitary_comm_kron_conj_mulVec_opToState (hFL_u ω)
          (siteShift_two_mul_comm_evenBrickLayer t τ.1 _)
    have hOH_fix : (disorderChannel μ u v t)ᴴ *ᵥ opToState A = opToState A := by
      rw [disorderChannel_def, Matrix.conjTranspose_mul]
      change ((matrixExpectation μ (fun ω ↦ FR ω ⊗ₖ conjMat (FR ω)))ᴴ *
        (matrixExpectation μ (fun ω ↦ FL ω ⊗ₖ conjMat (FL ω)))ᴴ) *ᵥ opToState A = opToState A
      have hconj_eq :
          ∀ F : Ω → Matrix ((Fin (2 * t) → Fin 2) × (Fin (2 * t) → Fin 2))
            ((Fin (2 * t) → Fin 2) × (Fin (2 * t) → Fin 2)) ℂ,
          (∀ i j, Integrable (fun ω ↦ F ω i j) μ) →
          (matrixExpectation μ F)ᴴ = matrixExpectation μ (fun ω ↦ (F ω)ᴴ) := fun F hF ↦ by
        ext i j; simp only [Matrix.conjTranspose_apply, matrixExpectation_apply, Complex.star_def]
        exact (Complex.conjCLE.toContinuousLinearMap.integral_comp_comm (hF j i)).symm
      rw [hconj_eq (fun ω ↦ FR ω ⊗ₖ conjMat (FR ω)) hFR_int,
        hconj_eq (fun ω ↦ FL ω ⊗ₖ conjMat (FL ω)) hFL_int, ← Matrix.mulVec_mulVec]
      have hL : matrixExpectation μ (fun ω ↦ (FL ω ⊗ₖ conjMat (FL ω))ᴴ) *ᵥ opToState A =
          opToState A := matrixExpectation_mulVec_fixed μ _ _ hFLH_int fun ω ↦
        unitary_comm_kron_conj_adj_mulVec_opToState (hFL_u ω)
          (siteShift_two_mul_comm_evenBrickLayer t τ.1 _)
      rw [hL]
      exact matrixExpectation_mulVec_fixed μ _ _ hFRH_int fun ω ↦
        unitary_comm_kron_conj_adj_mulVec_opToState (hFR_u ω)
          (siteShift_two_mul_comm_evenBrickLayer t τ.1 _)
    have hS_comm : Commute A S := by
      dsimp [A, S, Commute, SemiconjBy]; rw [← pow_succ, ← pow_succ']
    have hSH_fix : (Sᴴ ⊗ₖ Sᵀ) *ᵥ opToState A = opToState A := by
      have hS_conj_H : conjMat (Sᴴ) = Sᵀ := by
        ext σ ρ; simp [conjMat_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply]
      rw [← hS_conj_H]
      have hSH_u : Sᴴ ∈ Matrix.unitaryGroup _ ℂ := by
        simpa [Matrix.star_eq_conjTranspose] using
          Unitary.star_mem (siteShift_mem_unitaryGroup (2 * t))
      have hcomm_SH : Commute A Sᴴ := by
        have hS := siteShift_mem_unitaryGroup (2 * t)
        have hstep : S * Sᴴ = Sᴴ * S := by
          have h1 : S * Sᴴ = 1 := by
            simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hS
          have h2 : Sᴴ * S = 1 := by
            simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hS
          exact h1.trans h2.symm
        exact Commute.pow_left hstep (2 * τ.1)
      exact unitary_comm_kron_conj_mulVec_opToState hSH_u hcomm_SH
    have hS_fix : (S ⊗ₖ conjMat S) *ᵥ opToState A = opToState A :=
      unitary_comm_kron_conj_mulVec_opToState (siteShift_mem_unitaryGroup (2 * t)) hS_comm
    have hV_fix : (Vcol ⊗ₖ conjMat Vcol) *ᵥ opToState A = opToState A :=
      unitary_comm_kron_conj_mulVec_opToState
        (evenBrickLayer_mem_unitaryGroup fun _ ↦ (isDualUnitary_iff.mp hV).2)
        (siteShift_two_mul_comm_evenBrickLayer t τ.1 _)
    have hW_fix : (Wcol ⊗ₖ conjMat Wcol) *ᵥ opToState A = opToState A :=
      unitary_comm_kron_conj_mulVec_opToState
        (evenBrickLayer_mem_unitaryGroup fun _ ↦ (isDualUnitary_iff.mp hW).2)
        (siteShift_two_mul_comm_evenBrickLayer t τ.1 _)
    rw [sffTransferMatrix_def]
    dsimp only
    simp only [← Matrix.mulVec_mulVec]
    rw [hO_fix, hSH_fix, hW_fix, hS_fix, hOH_fix, hV_fix]
  rw [doubleMomentumProj_eq_sum_rootPow]
  have hlin : opToState (((t : ℂ)⁻¹) • ∑ τ : Fin t, rootPow t ((τ.1 : ℤ) * (ν.1 : ℤ)) •
      siteShift (2 * t) ^ (2 * τ.1)) =
      ((t : ℂ)⁻¹) • ∑ τ : Fin t, rootPow t ((τ.1 : ℤ) * (ν.1 : ℤ)) •
        opToState (siteShift (2 * t) ^ (2 * τ.1)) := by
    rw [← opToStateLinearEquiv_apply, map_smul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [map_smul, opToStateLinearEquiv_apply]
  rw [hlin, Matrix.mulVec_smul, Matrix.mulVec_sum]
  congr 1
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [Matrix.mulVec_smul, hshift τ]

/-- In the dual-unitary limit, `1` is an eigenvalue of `sffTransferMatrix` with `t` pairwise
orthogonal nonzero eigenvectors `opToState (doubleMomentumProj t ν)` (`ν : Fin t`) (Eq. `eq:eigs`).
-/
theorem sffTransferMatrix_dualUnitary_hasEigenvalue_one {Ω : Type*} [MeasurableSpace Ω]
    (t : ℕ) [NeZero t]
    {V W : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hV : IsDualUnitary V) (hW : IsDualUnitary W)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (u v : Ω → Matrix (Fin 2) (Fin 2) ℂ) (hu : Measurable u) (hv : Measurable v)
    (hu_u : ∀ ω, u ω ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hv_u : ∀ ω, v ω ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    Module.End.HasEigenvalue (sffTransferMatrix t V W μ u v).mulVecLin 1 ∧
    ∀ ν ν' : Fin t,
      star (opToState (doubleMomentumProj t ν)) ⬝ᵥ opToState (doubleMomentumProj t ν') =
        if ν = ν' then (doubleMomentumProj t ν).trace else 0 := by
  have heig : Module.End.HasEigenvalue (sffTransferMatrix t V W μ u v).mulVecLin 1 := by
    refine Module.End.hasEigenvalue_of_hasEigenvector ⟨?_, (doubleMomentumProj_trace_pos t 0).2⟩
    simpa [Module.End.mem_eigenspace_iff, one_smul] using
      sffTransferMatrix_dualUnitary_mulVec_doubleMomentumProj t hV hW μ u v hu hv hu_u hv_u 0
  refine ⟨heig, fun ν ν' ↦ ?_⟩
  rw [star_opToState_dotProduct, (doubleMomentumProj_isHermitian t ν).eq,
    doubleMomentumProj_mul_doubleMomentumProj]
  split_ifs <;> simp

/-! ### 4. Shift-Averaged `(0, 0)` Sector Expectations (`eq:expansionterm`, `eq:appn2`) -/

/-- Exact `(0, 0)` expectation identity `eq:expansionterm` (line 1208):
for any matrix `M` commuting with `Y^{(0)} \otimes 1`,
`\frac{\langle Y^{(0)} | M | Y^{(0)} \rangle}{\langle Y^{(0)} | Y^{(0)} \rangle} =
\frac{\sum_{\tau=0}^{t-1} \langle \mathbf{1} | M | \Pi_{2t}^{2\tau} \rangle}{\sum_{\tau=0}^{t-1}
\langle \mathbf{1} | \Pi_{2t}^{2\tau} \rangle}`. -/
theorem doubleMomentum_zero_expectation_eq_sum_shift (t : ℕ) [NeZero t]
    (M : Matrix ((Fin (2 * t) → Fin 2) × (Fin (2 * t) → Fin 2))
      ((Fin (2 * t) → Fin 2) × (Fin (2 * t) → Fin 2)) ℂ)
    (hcomm : Commute (doubleMomentumProj t 0 ⊗ₖ (1 : Matrix (Fin (2 * t) → Fin 2) _ ℂ)) M) :
    let : NeZero (2 * t) := ⟨by simp [NeZero.ne t]⟩
    (star (opToState (doubleMomentumProj t 0)) ⬝ᵥ (M *ᵥ opToState (doubleMomentumProj t 0))) /
        (star (opToState (doubleMomentumProj t 0)) ⬝ᵥ opToState (doubleMomentumProj t 0)) =
      (∑ τ : Fin t,
          star (opToState (1 : Matrix (Fin (2 * t) → Fin 2) (Fin (2 * t) → Fin 2) ℂ)) ⬝ᵥ
            (M *ᵥ opToState (siteShift (2 * t) ^ (2 * τ.1)))) /
        (∑ τ : Fin t,
          star (opToState (1 : Matrix (Fin (2 * t) → Fin 2) (Fin (2 * t) → Fin 2) ℂ)) ⬝ᵥ
            opToState (siteShift (2 * t) ^ (2 * τ.1))) := by
  dsimp only
  have ht : (t : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne t)
  let Y₀ := doubleMomentumProj t 0
  let v₁ := opToState (1 : Matrix (Fin (2 * t) → Fin 2) (Fin (2 * t) → Fin 2) ℂ)
  let P₁ : Matrix ((Fin (2 * t) → Fin 2) × (Fin (2 * t) → Fin 2))
      ((Fin (2 * t) → Fin 2) × (Fin (2 * t) → Fin 2)) ℂ := Y₀ ⊗ₖ 1
  have hP1H : P₁ᴴ = P₁ := by
    ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
    dsimp only [P₁, Y₀]
    simp only [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, star_mul']
    rw [← Matrix.conjTranspose_apply (doubleMomentumProj t 0),
      (doubleMomentumProj_isHermitian t 0).eq]
    simp [Matrix.one_apply, eq_comm, apply_ite star, mul_comm]
  have hP1v : P₁ *ᵥ v₁ = opToState Y₀ := by
    have h1 : (1 : Matrix (Fin (2 * t) → Fin 2) (Fin (2 * t) → Fin 2) ℂ) = conjMat 1 := by
      ext i j; simp [conjMat_apply, Matrix.one_apply, apply_ite star]
    rw [show P₁ = Y₀ ⊗ₖ conjMat 1 from congrArg (Y₀ ⊗ₖ ·) h1, kronecker_mulVec_opToState,
      Matrix.conjTranspose_one, Matrix.mul_one, Matrix.mul_one]
  have hP1Y : P₁ *ᵥ opToState Y₀ = opToState Y₀ := by
    have h1 : (1 : Matrix (Fin (2 * t) → Fin 2) (Fin (2 * t) → Fin 2) ℂ) = conjMat 1 := by
      ext i j; simp [conjMat_apply, Matrix.one_apply, apply_ite star]
    rw [show P₁ = Y₀ ⊗ₖ conjMat 1 from congrArg (Y₀ ⊗ₖ ·) h1, kronecker_mulVec_opToState,
      Matrix.conjTranspose_one, Matrix.mul_one]
    exact congrArg opToState (by simpa [Y₀] using doubleMomentumProj_mul_doubleMomentumProj t 0 0)
  have hstar_mulVec : ∀ x : (Fin (2 * t) → Fin 2) × (Fin (2 * t) → Fin 2) → ℂ,
      star (P₁ *ᵥ v₁) ⬝ᵥ x = star v₁ ⬝ᵥ (P₁ *ᵥ x) := fun x ↦ by
    have hvec : star (P₁ *ᵥ v₁) = (star v₁) ᵥ* P₁ᴴ := by
      ext p
      simp only [Pi.star_apply, Matrix.mulVec, Matrix.vecMul, dotProduct,
        Matrix.conjTranspose_apply, star_sum, star_mul']
      exact Finset.sum_congr rfl fun q _ ↦ mul_comm _ _
    calc star (P₁ *ᵥ v₁) ⬝ᵥ x
        = ((star v₁) ᵥ* P₁ᴴ) ⬝ᵥ x := by rw [hvec]
      _ = star v₁ ⬝ᵥ (P₁ᴴ *ᵥ x) := (Matrix.dotProduct_mulVec (star v₁) P₁ᴴ x).symm
      _ = star v₁ ⬝ᵥ (P₁ *ᵥ x) := by rw [hP1H]
  have hnum_shift :
      star (opToState Y₀) ⬝ᵥ (M *ᵥ opToState Y₀) =
        star v₁ ⬝ᵥ (M *ᵥ opToState Y₀) := by
    calc star (opToState Y₀) ⬝ᵥ (M *ᵥ opToState Y₀)
        = star (P₁ *ᵥ v₁) ⬝ᵥ (M *ᵥ opToState Y₀) := by rw [hP1v]
      _ = star v₁ ⬝ᵥ (P₁ *ᵥ (M *ᵥ opToState Y₀)) := hstar_mulVec _
      _ = star v₁ ⬝ᵥ ((P₁ * M) *ᵥ opToState Y₀) := by rw [Matrix.mulVec_mulVec]
      _ = star v₁ ⬝ᵥ ((M * P₁) *ᵥ opToState Y₀) := by rw [hcomm.eq]
      _ = star v₁ ⬝ᵥ (M *ᵥ (P₁ *ᵥ opToState Y₀)) := by rw [← Matrix.mulVec_mulVec]
      _ = star v₁ ⬝ᵥ (M *ᵥ opToState Y₀) := by rw [hP1Y]
  have hY₀_sum :
      opToState Y₀ = ((t : ℂ)⁻¹) • ∑ τ : Fin t, opToState (siteShift (2 * t) ^ (2 * τ.1)) := by
    have heq : Y₀ = ((t : ℂ)⁻¹) • ∑ τ : Fin t, siteShift (2 * t) ^ (2 * τ.1) := by
      rw [show Y₀ = doubleMomentumProj t 0 from rfl, doubleMomentumProj_eq_sum_rootPow]
      simp [rootPow]
    rw [heq, ← opToStateLinearEquiv_apply, map_smul, map_sum]
    simp_rw [opToStateLinearEquiv_apply]
  have hnum_eq :
      star (opToState Y₀) ⬝ᵥ (M *ᵥ opToState Y₀) =
        (t : ℂ)⁻¹ * ∑ τ : Fin t, star v₁ ⬝ᵥ (M *ᵥ opToState (siteShift (2 * t) ^ (2 * τ.1))) := by
    rw [hnum_shift, hY₀_sum, Matrix.mulVec_smul, Matrix.mulVec_sum, dotProduct_smul, smul_eq_mul,
      dotProduct_sum]
  have hden_eq :
      star (opToState Y₀) ⬝ᵥ opToState Y₀ =
        (t : ℂ)⁻¹ * ∑ τ : Fin t, star v₁ ⬝ᵥ opToState (siteShift (2 * t) ^ (2 * τ.1)) := by
    have h1 : star (opToState Y₀) ⬝ᵥ opToState Y₀ = star v₁ ⬝ᵥ opToState Y₀ := by
      calc star (opToState Y₀) ⬝ᵥ opToState Y₀
          = star (P₁ *ᵥ v₁) ⬝ᵥ opToState Y₀ := by rw [hP1v]
        _ = star v₁ ⬝ᵥ (P₁ *ᵥ opToState Y₀) := hstar_mulVec _
        _ = star v₁ ⬝ᵥ opToState Y₀ := by rw [hP1Y]
    rw [h1, hY₀_sum, dotProduct_smul, smul_eq_mul, dotProduct_sum]
  rw [hnum_eq, hden_eq, mul_div_mul_left _ _ (inv_ne_zero ht)]

/-- Algebraic reduction in Eq. `eq:appn2` (line 1201): when `|1\rangle` is normalized and is a
left-and-right unit eigenvector of `T_0`, `Q = 1 - |1\rangle\langle 1|`, and `\bar{T}_\epsilon =
(T - T_0)/\epsilon`, then `\langle 1 | \bar{T}_\epsilon T_0^\ell Q \bar{T}_\epsilon | 1 \rangle
= \frac{1}{\epsilon^2}(\langle 1 | T T_0^\ell T | 1 \rangle - \langle 1 | T | 1 \rangle^2)`. -/
theorem resolvent_complement_expectation_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T T₀ : Matrix ι ι ℂ) (v : ι → ℂ) (hv : star v ⬝ᵥ v = 1)
    (hT₀R : T₀ *ᵥ v = v) (hT₀L : (T₀ᴴ) *ᵥ v = v) {ε : ℂ} (hε : ε ≠ 0) (ℓ : ℕ) :
    let Q : Matrix ι ι ℂ := 1 - Matrix.vecMulVec v (star v)
    let Tbar : Matrix ι ι ℂ := ε⁻¹ • (T - T₀)
    star v ⬝ᵥ ((Tbar * T₀ ^ ℓ * Q * Tbar) *ᵥ v) =
      (ε ^ 2)⁻¹ * (star v ⬝ᵥ ((T * T₀ ^ ℓ * T) *ᵥ v) - (star v ⬝ᵥ (T *ᵥ v)) ^ 2) := by
  intro Q Tbar
  have hstar_T₀ : ∀ x : ι → ℂ, star v ⬝ᵥ (T₀ *ᵥ x) = star v ⬝ᵥ x := fun x ↦ by
    have hadj : star (T₀ᴴ *ᵥ v) ⬝ᵥ x = star v ⬝ᵥ (T₀ *ᵥ x) := by
      simp only [dotProduct, Pi.star_apply, Matrix.mulVec, Matrix.conjTranspose_apply,
        star_sum, star_mul', star_star, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [← hadj, hT₀L]
  have hpowR : ∀ k : ℕ, (T₀ ^ k) *ᵥ v = v := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, hT₀R]
  have hpowL : ∀ (k : ℕ) (x : ι → ℂ), star v ⬝ᵥ ((T₀ ^ k) *ᵥ x) = star v ⬝ᵥ x := fun k x ↦ by
    induction k generalizing x with
    | zero => simp
    | succ k ih => rw [pow_succ', ← Matrix.mulVec_mulVec, hstar_T₀, ih]
  have hQ : ∀ x : ι → ℂ, Q *ᵥ x = x - (star v ⬝ᵥ x) • v := fun x ↦ by
    rw [show Q = 1 - Matrix.vecMulVec v (star v) from rfl, Matrix.sub_mulVec, Matrix.one_mulVec]
    ext i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, Matrix.vecMulVec_apply,
      dotProduct]
    have hsum : (∑ j : ι, v i * star v j * x j) = (∑ j : ι, star v j * x j) * v i := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hsum]
  have h1 : star v ⬝ᵥ ((Tbar * T₀ ^ ℓ * Q * Tbar) *ᵥ v) =
      star v ⬝ᵥ ((Tbar * T₀ ^ ℓ * Tbar) *ᵥ v) - (star v ⬝ᵥ (Tbar *ᵥ v)) ^ 2 := by
    have hstep1 : (Tbar * T₀ ^ ℓ * Q * Tbar) *ᵥ v =
        (Tbar * T₀ ^ ℓ) *ᵥ (Q *ᵥ (Tbar *ᵥ v)) := by
      simp only [← Matrix.mulVec_mulVec]
    rw [hstep1, hQ (Tbar *ᵥ v), Matrix.mulVec_sub, Matrix.mulVec_smul,
      dotProduct_sub, dotProduct_smul, smul_eq_mul,
      show (Tbar * T₀ ^ ℓ) *ᵥ v = Tbar *ᵥ (T₀ ^ ℓ *ᵥ v) from (Matrix.mulVec_mulVec _ _ _).symm,
      hpowR ℓ,
      show (Tbar * T₀ ^ ℓ) *ᵥ (Tbar *ᵥ v) = (Tbar * T₀ ^ ℓ * Tbar) *ᵥ v from
        Matrix.mulVec_mulVec _ _ _]
    ring
  rw [h1]
  have hsTbar : star v ⬝ᵥ (Tbar *ᵥ v) = ε⁻¹ * (star v ⬝ᵥ (T *ᵥ v) - 1) := by
    simp [Tbar, Matrix.smul_mulVec, Matrix.sub_mulVec, dotProduct_smul, dotProduct_sub, hT₀R, hv]
  have hsTTT : star v ⬝ᵥ ((Tbar * T₀ ^ ℓ * Tbar) *ᵥ v) =
      (ε ^ 2)⁻¹ * (star v ⬝ᵥ ((T * T₀ ^ ℓ * T) *ᵥ v) - 2 * (star v ⬝ᵥ (T *ᵥ v)) + 1) := by
    have hpow1L : T₀ ^ ℓ * T₀ = T₀ ^ (ℓ + 1) := (pow_succ T₀ ℓ).symm
    have hpow1R : T₀ * T₀ ^ ℓ = T₀ ^ (ℓ + 1) := (pow_succ' T₀ ℓ).symm
    have hpow2 : T₀ * T₀ ^ ℓ * T₀ = T₀ ^ (ℓ + 2) := by
      rw [hpow1R, ← pow_succ T₀ (ℓ + 1)]
    have hexp : Tbar * T₀ ^ ℓ * Tbar =
        (ε ^ 2)⁻¹ • (T * T₀ ^ ℓ * T - T * T₀ ^ (ℓ + 1) - T₀ ^ (ℓ + 1) * T + T₀ ^ (ℓ + 2)) := by
      have hfac : Tbar * T₀ ^ ℓ * Tbar = (ε⁻¹ * ε⁻¹) • ((T - T₀) * T₀ ^ ℓ * (T - T₀)) := by
        simp only [Tbar, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      rw [hfac, show ε⁻¹ * ε⁻¹ = (ε ^ 2)⁻¹ by rw [← mul_inv, sq]]
      congr 1
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
      have hT₀1 : T₀ * (T₀ ^ ℓ * T) = T₀ ^ (ℓ + 1) * T := by
        rw [← Matrix.mul_assoc, hpow1R]
      have hT₀2 : T * (T₀ ^ ℓ * T₀) = T * T₀ ^ (ℓ + 1) := by
        rw [hpow1L]
      have hT₀3 : T₀ * (T₀ ^ ℓ * T₀) = T₀ ^ (ℓ + 2) := by
        rw [← Matrix.mul_assoc, hpow2]
      rw [hT₀1, hT₀2, hT₀3]
      abel
    rw [hexp, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    congr 1
    simp only [Matrix.add_mulVec, Matrix.sub_mulVec, dotProduct_add, dotProduct_sub]
    have hA : star v ⬝ᵥ ((T * T₀ ^ (ℓ + 1)) *ᵥ v) = star v ⬝ᵥ (T *ᵥ v) := by
      rw [← Matrix.mulVec_mulVec, hpowR (ℓ + 1)]
    have hB : star v ⬝ᵥ ((T₀ ^ (ℓ + 1) * T) *ᵥ v) = star v ⬝ᵥ (T *ᵥ v) := by
      rw [← Matrix.mulVec_mulVec, hpowL (ℓ + 1)]
    have hC : star v ⬝ᵥ ((T₀ ^ (ℓ + 2)) *ᵥ v) = 1 := by
      rw [hpowR (ℓ + 2), hv]
    rw [hA, hB, hC]
    ring
  rw [hsTbar, hsTTT]
  field_simp [hε]
  ring

end Papers.arxiv_2402_19096

