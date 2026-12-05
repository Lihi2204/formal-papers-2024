module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Willy Hereman, Ünal Göktaş, "Using
   Symmetries to Investigate the Complete Integrability, Solitary Wave Solutions and Solitons of
   the Gardner Equation", arXiv:2408.07973 (v1), https://arxiv.org/abs/2408.07973v1, DOI:
   https://doi.org/10.3390/mca29050091. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_07973.Symmetries

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Recursion Operator for the Gardner, KdV, and mKdV Equations

This module formalizes Section 7 (together with the KdV and mKdV recursion-operator
specializations in Sections 11 and 12) of Hereman and Göktaş (*Using Symmetries to Investigate the
Complete Integrability, Solitary Wave Solutions and Solitons of the Gardner Equation*,
`arXiv:2408.07973v1`).

## Main declarations

- `Papers.arxiv_2408_07973.gardnerRecursionOp`: the Gardner recursion operator
  $\mathcal{R} = D_x^2 + \frac{2}{3}(\alpha u + \beta u^2)\,\mathrm{I} +
  \frac{1}{3}\alpha u_x D_x^{-1} + \frac{2}{3}\beta u_x D_x^{-1}(u\,\mathrm{I})$.
- `Papers.arxiv_2408_07973.homotopyOp_natShiftDerivation`,
  `Papers.arxiv_2408_07973.IntDiffOp.applyHomotopy`: algebraic realization of $D_x^{-1}$ via
  `MvPolynomial.homotopyOp`, with exact antiderivatives (`gardnerSym1_antiderivs`,
  `gardnerSym2_antiderivs`) and sequential symmetry generation
  $\mathcal{R} G^{(1)} = G^{(2)}$ (`gardnerRecursionOp_apply_gardnerSym1`) and
  $\mathcal{R} G^{(2)} = G^{(3)}$ (`gardnerRecursionOp_apply_gardnerSym2`).
- `Papers.arxiv_2408_07973.frechetOp_gardnerF`: explicit Fréchet derivative operator $F'$.
- `Papers.arxiv_2408_07973.lieDeriv_gardnerRecursionOp`: fundamental recursion-operator theorem
  $D_t \mathcal{R} + [\mathcal{R}, F'] = 0$.
- `Papers.arxiv_2408_07973.candidateRecursionOp`, `nl_lieDeriv_candidateRecursionOp`,
  `coeff_lieDeriv_candidateRecursionOp_eqs`, `lieDeriv_candidateRecursionOp_iff`, and
  `candidateRecursionOp_eq_gardnerRecursionOp`: complete derivation of $\mathcal{R}$ from the
  8-parameter rank-2 ansatz.
- `Papers.arxiv_2408_07973.lieDeriv_kdv_recursionOp`, `lieDeriv_mkdv_recursionOp`: KdV
  ($\beta = 0$) and mKdV ($\alpha = 0$) specializations.

## Source correspondence

- `arXiv:2408.07973v1`, Section 7 (`\ref{gardnerR}`–`\ref{gardnerRcomputed}`), Section 11
  ($\beta = 0$), Section 12 ($\alpha = 0$).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2408_07973

open MvPolynomial PaperLib.MvPolynomial
open scoped TensorProduct

/-! ### Private computation utilities -/

private structure Jet4 where
  x0 : ℕ
  x1 : ℕ
  x2 : ℕ
  x3 : ℕ
deriving DecidableEq

private noncomputable def Jet4.toFinsupp (v : Jet4) : ℕ →₀ ℕ :=
  Finsupp.single 0 v.x0 + Finsupp.single 1 v.x1 + Finsupp.single 2 v.x2 + Finsupp.single 3 v.x3

private lemma Jet4.toFinsupp_injective : Function.Injective Jet4.toFinsupp := by
  intro a b h
  have h0 := congr_arg (fun f : ℕ →₀ ℕ ↦ f 0) h
  have h1 := congr_arg (fun f : ℕ →₀ ℕ ↦ f 1) h
  have h2 := congr_arg (fun f : ℕ →₀ ℕ ↦ f 2) h
  have h3 := congr_arg (fun f : ℕ →₀ ℕ ↦ f 3) h
  simp [Jet4.toFinsupp] at h0 h1 h2 h3
  cases a; cases b
  congr

private lemma monomial_jet4 {R : Type*} [CommRing R] (v : Jet4) (a : R) :
    monomial v.toFinsupp a = C a * X 0 ^ v.x0 * X 1 ^ v.x1 * X 2 ^ v.x2 * X 3 ^ v.x3 := by
  have hxpow : ∀ (k n : ℕ), (X k : MvPolynomial ℕ R) ^ n = monomial (Finsupp.single k n) 1 :=
    fun _ _ ↦ X_pow_eq_monomial
  rw [hxpow, hxpow, hxpow, hxpow, C_apply]
  simp only [monomial_mul_monomial, mul_one, zero_add, Jet4.toFinsupp]

private noncomputable def evalJet4List {R : Type*} [CommRing R]
    (l : List (Jet4 × R)) : MvPolynomial ℕ R :=
  (l.map fun p ↦ monomial p.1.toFinsupp p.2).sum

private lemma coeff_evalJet4List {R : Type*} [CommRing R] (w : Jet4) (l : List (Jet4 × R)) :
    (evalJet4List l).coeff w.toFinsupp =
      ((l.filter fun p ↦ decide (p.1 = w)).map Prod.snd).sum := by
  induction l with
  | nil => simp [evalJet4List]
  | cons p tl ih =>
    simp only [evalJet4List, List.map_cons, List.sum_cons] at ih ⊢
    change (monomial p.1.toFinsupp p.2).coeff w.toFinsupp +
      (List.map (fun p ↦ monomial p.1.toFinsupp p.2) tl).sum.coeff w.toFinsupp = _
    rw [ih, coeff_monomial]
    by_cases h : p.1 = w
    · subst h; simp
    · have hne : p.1.toFinsupp ≠ w.toFinsupp := fun he ↦ h (Jet4.toFinsupp_injective he)
      simp [h, hne]

private lemma natShift_C {R : Type*} [CommRing R] (c : R) :
    natShiftDerivation R (C c) = 0 := by
  rw [← algebraMap_eq, Derivation.map_algebraMap]

private lemma natShift_one {R : Type*} [CommRing R] :
    natShiftDerivation R (1 : MvPolynomial ℕ R) = 0 := by
  rw [← map_one C, natShift_C]

private lemma natShift_ofNat {R : Type*} [CommRing R] (n : ℕ) [n.AtLeastTwo] :
    natShiftDerivation R (ofNat(n) : MvPolynomial ℕ R) = 0 := by
  rw [← Nat.cast_ofNat, Derivation.map_natCast]

private lemma mvCoeff_zero {R : Type*} [CommRing R] (d : ℕ →₀ ℕ) :
    (0 : MvPolynomial ℕ R).coeff d = 0 := by
  rfl

private lemma evo_C {R : Type*} [CommRing R] (F : MvPolynomial ℕ R) (c : R) :
    evolutionDeriv F (C c) = 0 := by
  rw [← algebraMap_eq, Derivation.map_algebraMap]

private lemma evo_ofNat {R : Type*} [CommRing R] (F : MvPolynomial ℕ R) (n : ℕ) [n.AtLeastTwo] :
    evolutionDeriv F (ofNat(n) : MvPolynomial ℕ R) = 0 := by
  rw [← Nat.cast_ofNat, Derivation.map_natCast]

private lemma ratCast_C_mul_twelve {R : Type*} [CommRing R] [Algebra ℚ R] :
    (12 : MvPolynomial ℕ R) * C (algebraMap ℚ R (1 / 12)) = 1 := by
  rw [show (12 : MvPolynomial ℕ R) = C 12 from (map_ofNat C 12).symm, ← map_mul]
  have h12 : (12 : R) * algebraMap ℚ R (1 / 12) = 1 := by
    rw [show (12 : R) = algebraMap ℚ R 12 from (map_ofNat (algebraMap ℚ R) 12).symm, ← map_mul]
    norm_num
  rw [h12, map_one]

/-! ### 1. Gardner recursion operator and action on $G^{(1)}, G^{(2)}$ (Section 7) -/

section RecursionAction

/-- The Gardner recursion operator:
$\mathcal{R} = D_x^2 + \frac{2}{3}(\alpha u + \beta u^2)\,\mathrm{I} +
\frac{1}{3}\alpha u_x D_x^{-1} + \frac{2}{3}\beta u_x D_x^{-1}(u\,\mathrm{I})$. -/
noncomputable def gardnerRecursionOp {R : Type*} [CommRing R] [Algebra ℚ R] (α β : R) :
    IntDiffOp R where
  loc := DiffOp.dxPow 2 + DiffOp.ofPoly (C (algebraMap ℚ R (2 / 3)) * (C α * X 0 + C β * X 0 ^ 2))
  nl := (C (algebraMap ℚ R (1 / 3) * α) * X 1) ⊗ₜ[R] 1 +
    (C (algebraMap ℚ R (2 / 3) * β) * X 1) ⊗ₜ[R] X 0

/-- Definitional characterization of `gardnerRecursionOp`. -/
lemma gardnerRecursionOp_def {R : Type*} [CommRing R] [Algebra ℚ R] (α β : R) :
    gardnerRecursionOp α β =
      ⟨DiffOp.dxPow 2 +
          DiffOp.ofPoly (C (algebraMap ℚ R (2 / 3)) * (C α * X 0 + C β * X 0 ^ 2)),
        (C (algebraMap ℚ R (1 / 3) * α) * X 1) ⊗ₜ[R] 1 +
          (C (algebraMap ℚ R (2 / 3) * β) * X 1) ⊗ₜ[R] X 0⟩ := by
  rfl

/-- Local part of `gardnerRecursionOp`. -/
lemma loc_gardnerRecursionOp {R : Type*} [CommRing R] [Algebra ℚ R] (α β : R) :
    (gardnerRecursionOp α β).loc =
      DiffOp.dxPow 2 +
        DiffOp.ofPoly (C (algebraMap ℚ R (2 / 3)) * (C α * X 0 + C β * X 0 ^ 2)) := by
  rfl

/-- Nonlocal part of `gardnerRecursionOp`. -/
lemma nl_gardnerRecursionOp {R : Type*} [CommRing R] [Algebra ℚ R] (α β : R) :
    (gardnerRecursionOp α β).nl =
      (C (algebraMap ℚ R (1 / 3) * α) * X 1) ⊗ₜ[R] 1 +
        (C (algebraMap ℚ R (2 / 3) * β) * X 1) ⊗ₜ[R] X 0 := by
  rfl

private lemma constantCoeff_natShiftDerivation {R : Type*} [CommRing R] (Q : MvPolynomial ℕ R) :
    constantCoeff (natShiftDerivation R Q) = 0 := by
  rw [natShiftDerivation_eq_sum_pderiv Finset.Subset.rfl, map_sum]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [map_mul, constantCoeff_X, mul_zero]

private lemma eq_C_constantCoeff_of_natShiftDerivation_eq_zero
    {R : Type*} [CommRing R] [Algebra ℚ R] {P : MvPolynomial ℕ R}
    (h : natShiftDerivation R P = 0) : P = C (constantCoeff P) := by
  classical
  set Q := P - C (constantCoeff P)
  suffices hQ : Q = 0 from sub_eq_zero.mp hQ
  have hD : natShiftDerivation R Q = 0 := by
    simp only [Q, map_sub, h, natShift_C, sub_self]
  by_contra hne
  have hvars : Q.vars.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hconst : Q = C (constantCoeff Q) := by
      ext s
      rw [coeff_C]
      by_cases hs : s = 0
      · subst hs; simp [constantCoeff_eq]
      · simp only [Ne.symm hs, ↓reduceIte]
        by_contra hcs
        have hmem : s ∈ Q.support := mem_support_iff.mpr hcs
        have hex : ∃ n, s n ≠ 0 := by
          by_contra hall
          push Not at hall
          exact hs (Finsupp.ext hall)
        obtain ⟨n, hn⟩ := hex
        have hnvars : n ∈ Q.vars := by
          rw [mem_vars_iff_mem_support]
          exact ⟨s, hmem, Finsupp.mem_support_iff.mpr hn⟩
        rw [hempty] at hnvars
        exact Finset.notMem_empty n hnvars
    have hc0 : constantCoeff Q = 0 := by simp [Q]
    rw [hc0, map_zero] at hconst
    exact hne hconst
  let m := Q.vars.max' hvars
  have hm_mem : m ∈ Q.vars := Finset.max'_mem Q.vars hvars
  have hm1 : m + 1 ∉ Q.vars := fun hmem ↦ by
    have hle : m + 1 ≤ m := Finset.le_max' Q.vars (m + 1) hmem
    omega
  have hp_zero : pderiv m Q = 0 := by
    have hcomm := pderiv_succ_natShiftDerivation m Q
    rw [hD, map_zero, pderiv_eq_zero_of_notMem_vars hm1, map_zero, zero_add] at hcomm
    exact hcomm.symm
  rw [mem_vars_iff_mem_support] at hm_mem
  obtain ⟨s, hs, hsm⟩ := hm_mem
  have hsm_pos : 0 < s m := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hsm)
  have hcoeff_pd : (pderiv m Q).coeff (s - Finsupp.single m 1) = (s m : R) * Q.coeff s := by
    rw [coeff_pderiv]
    have hadd : s - Finsupp.single m 1 + Finsupp.single m 1 = s :=
      tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hsm_pos)
    have hval : (s - Finsupp.single m 1 : ℕ →₀ ℕ) m + 1 = s m := by
      rw [Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
    rw [hadd, ← hval, Nat.cast_add, Nat.cast_one, mul_comm]
  rw [hp_zero, mvCoeff_zero] at hcoeff_pd
  have hinv : algebraMap ℚ R ((s m : ℚ)⁻¹) * (s m : R) = 1 := by
    rw [show (s m : R) = algebraMap ℚ R (s m : ℚ) from (map_natCast (algebraMap ℚ R) (s m)).symm,
      ← map_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hsm_pos)), map_one]
  have hcs0 : Q.coeff s = 0 := by
    calc Q.coeff s = (algebraMap ℚ R ((s m : ℚ)⁻¹) * (s m : R)) * Q.coeff s := by
          rw [hinv, one_mul]
      _ = algebraMap ℚ R ((s m : ℚ)⁻¹) * ((s m : R) * Q.coeff s) := by ring
      _ = 0 := by rw [← hcoeff_pd, mul_zero]
  exact (mem_support_iff.mp hs) hcs0

/-- On any commutative $\mathbb{Q}$-algebra, `homotopyOp` is a left inverse to
`natShiftDerivation` modulo constants: $\mathcal{H}_u(D_x Q) = Q - C(Q(0))$. -/
theorem homotopyOp_natShiftDerivation {R : Type*} [CommRing R] [Algebra ℚ R]
    (Q : MvPolynomial ℕ R) :
    homotopyOp (natShiftDerivation R Q) = Q - C (constantCoeff Q) := by
  have hD : natShiftDerivation R (homotopyOp (natShiftDerivation R Q) - Q) = 0 := by
    rw [map_sub, natShiftDerivation_homotopyOp (eulerOp_natShiftDerivation Q),
      constantCoeff_natShiftDerivation, map_zero, sub_zero, sub_self]
  have hconst := eq_C_constantCoeff_of_natShiftDerivation_eq_zero hD
  have hc0 : constantCoeff (homotopyOp (natShiftDerivation R Q)) = 0 := by
    rw [homotopyOp_def, constantCoeff_eq, coeff_invDegreeScale]
    simp
  rw [map_sub, hc0, zero_sub, map_neg] at hconst
  exact eq_sub_of_add_eq (by linear_combination hconst)

/-- Formal action of an integro-differential operator
$A = A_0 + \sum_j L_j D_x^{-1}(R_j \mathrm{I})$ on a differential polynomial $G$ over a
$\mathbb{Q}$-algebra, realizing $D_x^{-1}$ via `MvPolynomial.homotopyOp`. -/
noncomputable def IntDiffOp.applyHomotopy {R : Type*} [CommRing R] [Algebra ℚ R]
    (A : IntDiffOp R) (G : MvPolynomial ℕ R) : MvPolynomial ℕ R :=
  A.loc.applyPoly G +
    TensorProduct.lift
      { toFun := fun L ↦
          { toFun := fun R' ↦ L * homotopyOp (R' * G)
            map_add' := fun R₁ R₂ ↦ by
              have hhom : homotopyOp ((R₁ + R₂) * G) =
                  homotopyOp (R₁ * G) + homotopyOp (R₂ * G) := by
                rw [add_mul, homotopyOp_def, homotopyOp_def, homotopyOp_def]
                classical
                have hsub : (R₁ * G + R₂ * G).vars ⊆ (R₁ * G).vars ∪ (R₂ * G).vars :=
                  vars_add_subset _ _
                have hI : homotopyIntegrand (R₁ * G + R₂ * G) =
                    homotopyIntegrand (R₁ * G) + homotopyIntegrand (R₂ * G) := by
                  rw [homotopyIntegrand_eq_sum hsub,
                    homotopyIntegrand_eq_sum (Finset.subset_union_left (s₂ := (R₂ * G).vars)),
                    homotopyIntegrand_eq_sum (Finset.subset_union_right (s₁ := (R₁ * G).vars)),
                    ← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun k _ ↦ ?_
                  rw [← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun i _ ↦ ?_
                  have hiter : ∀ (n : ℕ) (a b : MvPolynomial ℕ R),
                      (⇑(natShiftDerivation R))^[n] (a + b) =
                        (⇑(natShiftDerivation R))^[n] a + (⇑(natShiftDerivation R))^[n] b := by
                    intro n; induction n with
                    | zero => intro _ _; rfl
                    | succ m ih =>
                      intro a b
                      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
                        Function.iterate_succ_apply', ih, map_add]
                  rw [map_add, hiter, smul_add, mul_add]
                rw [hI, invDegreeScale_add]
              rw [hhom, mul_add]
            map_smul' := fun r R' ↦ by
              have hhom : homotopyOp ((r • R') * G) = r • homotopyOp (R' * G) := by
                rw [smul_mul_assoc, homotopyOp_def, homotopyOp_def]
                have hsub : (r • (R' * G)).vars ⊆ (R' * G).vars := by
                  intro k hk
                  rw [mem_vars_iff_mem_support] at hk ⊢
                  obtain ⟨d, hd, hdk⟩ := hk
                  refine ⟨d, mem_support_iff.mpr fun h0 ↦ (mem_support_iff.mp hd) ?_, hdk⟩
                  rw [coeff_smul, h0, smul_zero]
                have hI : homotopyIntegrand (r • (R' * G)) = r • homotopyIntegrand (R' * G) := by
                  rw [homotopyIntegrand_eq_sum hsub, homotopyIntegrand_def, Finset.smul_sum]
                  refine Finset.sum_congr rfl fun k _ ↦ ?_
                  rw [Finset.smul_sum]
                  refine Finset.sum_congr rfl fun i _ ↦ ?_
                  have hiter : ∀ (n : ℕ) (a : MvPolynomial ℕ R),
                      (⇑(natShiftDerivation R))^[n] (r • a) =
                        r • (⇑(natShiftDerivation R))^[n] a := by
                    intro n; induction n with
                    | zero => intro _; rfl
                    | succ m ih =>
                      intro a
                      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
                      exact (natShiftDerivation R).toLinearMap.map_smul r _
                  have hpd : pderiv k (r • (R' * G)) = r • pderiv k (R' * G) :=
                    (pderiv (R := R) k).toLinearMap.map_smul r (R' * G)
                  rw [hpd, hiter, smul_comm, mul_smul_comm]
                rw [hI, invDegreeScale_smul]
              rw [RingHom.id_apply, hhom, mul_smul_comm] }
        map_add' := fun L₁ L₂ ↦ LinearMap.ext fun R' ↦ add_mul L₁ L₂ _
        map_smul' := fun r L ↦ LinearMap.ext fun R' ↦ smul_mul_assoc r L _ } A.nl

/-- Exact antiderivative identities for $G^{(1)}$ and $u G^{(1)}$:
$D_x(u) = G^{(1)}$ and $D_x(\frac{1}{2} u^2) = u G^{(1)}$. -/
theorem gardnerSym1_antiderivs {R : Type*} [CommRing R] [Algebra ℚ R] :
    natShiftDerivation R (X 0 : MvPolynomial ℕ R) = gardnerSym1 ∧
      natShiftDerivation R (C (algebraMap ℚ R (1 / 2)) * X 0 ^ 2) = X 0 * gardnerSym1 := by
  refine ⟨by rw [gardnerSym1_def, natShiftDerivation_X], ?_⟩
  rw [gardnerSym1_def]
  simp only [Derivation.leibniz, Derivation.leibniz_pow, natShiftDerivation_X, natShift_C,
    smul_eq_mul]
  have h2 : (2 : MvPolynomial ℕ R) * C (algebraMap ℚ R (1 / 2)) = 1 := by
    rw [show (2 : MvPolynomial ℕ R) = C 2 from (map_ofNat C 2).symm, ← map_mul]
    have h2' : (2 : R) * algebraMap ℚ R (1 / 2) = 1 := by
      rw [show (2 : R) = algebraMap ℚ R 2 from (map_ofNat (algebraMap ℚ R) 2).symm, ← map_mul]
      norm_num
    rw [h2', map_one]
  linear_combination (X 0 * X 1) * h2

private lemma ratCast_C_eq_mul_twelfth {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) (q : ℚ)
    (hq : q = (n : ℚ) * (1 / 12)) :
    C (algebraMap ℚ R q) = (n : MvPolynomial ℕ R) * C (algebraMap ℚ R (1 / 12)) := by
  rw [hq, map_mul, map_natCast, map_mul, map_natCast]

/-- Sequential generation $\mathcal{R} G^{(1)} = G^{(2)}$ of the second generalized symmetry. -/
theorem gardnerRecursionOp_apply_gardnerSym1 {R : Type*} [CommRing R] [Algebra ℚ R] (α β : R) :
    (gardnerRecursionOp α β).applyHomotopy gardnerSym1 = gardnerSym2 α β := by
  have ⟨ha1, ha2⟩ := gardnerSym1_antiderivs (R := R)
  have hloc : (gardnerRecursionOp α β).loc.applyPoly gardnerSym1 =
      X 3 + C (algebraMap ℚ R (2 / 3)) * (C α * X 0 + C β * X 0 ^ 2) * X 1 := by
    rw [loc_gardnerRecursionOp, JetDiffOp.applyPoly_add, JetDiffOp.applyPoly_dxPow,
      JetDiffOp.applyPoly_ofPoly, gardnerSym1_def]
    change natShiftDerivation R (natShiftDerivation R (X 1)) + _ = _
    rw [natShiftDerivation_X, natShiftDerivation_X]
  rw [IntDiffOp.applyHomotopy, hloc, nl_gardnerRecursionOp, map_add, TensorProduct.lift.tmul,
    TensorProduct.lift.tmul]
  simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
  rw [← ha2, ← ha1]
  simp only [homotopyOp_natShiftDerivation, map_mul, map_pow, constantCoeff_X, constantCoeff_C,
    zero_pow (by norm_num : 2 ≠ 0), mul_zero, map_zero, sub_zero]
  rw [gardnerSym2_def]
  set s12 : MvPolynomial ℕ R := C (algebraMap ℚ R (1 / 12))
  have hs12 : (12 : MvPolynomial ℕ R) * s12 = 1 := ratCast_C_mul_twelve
  rw [ratCast_C_eq_mul_twelfth 6 (1 / 2) (by norm_num),
    ratCast_C_eq_mul_twelfth 4 (1 / 3) (by norm_num),
    ratCast_C_eq_mul_twelfth 8 (2 / 3) (by norm_num)]
  push_cast
  have hmul : (12 : MvPolynomial ℕ R) *
      (X 3 + 8 * s12 * (C α * X 0 + C β * X 0 ^ 2) * X 1 +
        (4 * s12 * C α * X 1 * X 0 + 8 * s12 * C β * X 1 * (6 * s12 * X 0 ^ 2)) -
        (C α * X 0 * X 1 + C β * X 0 ^ 2 * X 1 + X 3)) = 0 := by
    have h48 : (12 : MvPolynomial ℕ R) * (8 * s12 * C β * X 1 * (6 * s12 * X 0 ^ 2)) =
        4 * C β * X 0 ^ 2 * X 1 := by
      calc (12 : MvPolynomial ℕ R) * (8 * s12 * C β * X 1 * (6 * s12 * X 0 ^ 2))
          = 4 * ((12 * s12) * (12 * s12)) * C β * X 0 ^ 2 * X 1 := by ring
        _ = 4 * C β * X 0 ^ 2 * X 1 := by rw [hs12]; ring
    linear_combination h48 + (8 * (C α * X 0 + C β * X 0 ^ 2) * X 1 + 4 * C α * X 1 * X 0) * hs12
  exact sub_eq_zero.mp (by
    calc _ = (s12 * 12) * _ := by rw [mul_comm s12 12, hs12, one_mul]
      _ = s12 * (12 * _) := by rw [mul_assoc]
      _ = 0 := by rw [hmul, mul_zero])

/-- Exact antiderivative identities for $G^{(2)}$ and $u G^{(2)}$:
$D_x(\frac{1}{2}\alpha u^2 + \frac{1}{3}\beta u^3 + u_{xx}) = G^{(2)}$ and
$D_x(\frac{1}{3}\alpha u^3 + \frac{1}{4}\beta u^4 + u u_{xx} - \frac{1}{2} u_x^2) = u G^{(2)}$.
-/
theorem gardnerSym2_antiderivs {R : Type*} [CommRing R] [Algebra ℚ R] (α β : R) :
    natShiftDerivation R
        (C (algebraMap ℚ R (1 / 2) * α) * X 0 ^ 2 + C (algebraMap ℚ R (1 / 3) * β) * X 0 ^ 3 +
          X 2) = gardnerSym2 α β ∧
      natShiftDerivation R
        (C (algebraMap ℚ R (1 / 3) * α) * X 0 ^ 3 + C (algebraMap ℚ R (1 / 4) * β) * X 0 ^ 4 +
          X 0 * X 2 - C (algebraMap ℚ R (1 / 2)) * X 1 ^ 2) = X 0 * gardnerSym2 α β := by
  have hs12 : (12 : MvPolynomial ℕ R) * C (algebraMap ℚ R (1 / 12)) = 1 := ratCast_C_mul_twelve
  have h12 : (C (algebraMap ℚ R (1 / 2)) : MvPolynomial ℕ R) = 6 * C (algebraMap ℚ R (1 / 12)) := by
    rw [ratCast_C_eq_mul_twelfth 6 (1 / 2) (by norm_num), Nat.cast_ofNat]
  have h13 : (C (algebraMap ℚ R (1 / 3)) : MvPolynomial ℕ R) = 4 * C (algebraMap ℚ R (1 / 12)) := by
    rw [ratCast_C_eq_mul_twelfth 4 (1 / 3) (by norm_num), Nat.cast_ofNat]
  have h14 : (C (algebraMap ℚ R (1 / 4)) : MvPolynomial ℕ R) = 3 * C (algebraMap ℚ R (1 / 12)) := by
    rw [ratCast_C_eq_mul_twelfth 3 (1 / 4) (by norm_num), Nat.cast_ofNat]
  constructor
  · simp only [gardnerSym2_def, map_add, Derivation.leibniz, Derivation.leibniz_pow,
      natShiftDerivation_X, natShift_C, natShift_ofNat, smul_eq_mul, map_mul, h12, h13]
    linear_combination (C α * X 0 * X 1 + C β * X 0 ^ 2 * X 1) * hs12
  · simp only [gardnerSym2_def, map_sub, map_add, Derivation.leibniz, Derivation.leibniz_pow,
      natShiftDerivation_X, natShift_C, natShift_ofNat, smul_eq_mul, map_mul, h12, h13, h14]
    linear_combination (C α * X 0 ^ 2 * X 1 + C β * X 0 ^ 3 * X 1 - X 1 * X 2) * hs12

/-- Sequential generation $\mathcal{R} G^{(2)} = G^{(3)}$ of the third generalized symmetry. -/
theorem gardnerRecursionOp_apply_gardnerSym2 {R : Type*} [CommRing R] [Algebra ℚ R] (α β : R) :
    (gardnerRecursionOp α β).applyHomotopy (gardnerSym2 α β) = gardnerSym3 α β := by
  have ⟨ha1, ha2⟩ := gardnerSym2_antiderivs α β
  have hh1 : homotopyOp (gardnerSym2 α β) =
      C (algebraMap ℚ R (1 / 2) * α) * X 0 ^ 2 + C (algebraMap ℚ R (1 / 3) * β) * X 0 ^ 3 +
        X 2 := by
    rw [← ha1, homotopyOp_natShiftDerivation]
    simp only [map_add, map_mul, map_pow, constantCoeff_X, constantCoeff_C,
      zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 3 ≠ 0), mul_zero, add_zero, map_zero,
      sub_zero]
  have hh2 : homotopyOp (X 0 * gardnerSym2 α β) =
      C (algebraMap ℚ R (1 / 3) * α) * X 0 ^ 3 + C (algebraMap ℚ R (1 / 4) * β) * X 0 ^ 4 +
        X 0 * X 2 - C (algebraMap ℚ R (1 / 2)) * X 1 ^ 2 := by
    rw [← ha2, homotopyOp_natShiftDerivation]
    simp only [map_sub, map_add, map_mul, map_pow, constantCoeff_X, constantCoeff_C,
      zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 3 ≠ 0),
      zero_pow (by norm_num : 4 ≠ 0), mul_zero, add_zero, sub_zero, map_zero]
  have hloc : (gardnerRecursionOp α β).loc.applyPoly (gardnerSym2 α β) =
      (⇑(natShiftDerivation R))^[2] (gardnerSym2 α β) +
        C (algebraMap ℚ R (2 / 3)) * (C α * X 0 + C β * X 0 ^ 2) * gardnerSym2 α β := by
    rw [loc_gardnerRecursionOp, JetDiffOp.applyPoly_add, JetDiffOp.applyPoly_dxPow,
      JetDiffOp.applyPoly_ofPoly]
  have hd2 : (⇑(natShiftDerivation R))^[2] (gardnerSym2 α β) =
      3 * C α * X 1 * X 2 + C α * X 0 * X 3 + 2 * C β * X 1 ^ 3 +
        6 * C β * X 0 * X 1 * X 2 + C β * X 0 ^ 2 * X 3 + X 5 := by
    rw [Function.iterate_succ_apply', Function.iterate_one, gardnerSym2_def]
    simp only [map_add, map_nsmul, Derivation.leibniz, Derivation.leibniz_pow, natShiftDerivation_X,
      natShift_C, map_zero, smul_eq_mul]
    ring
  rw [IntDiffOp.applyHomotopy, hloc, hd2, nl_gardnerRecursionOp, map_add,
    TensorProduct.lift.tmul, TensorProduct.lift.tmul]
  simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul, hh1, hh2]
  rw [gardnerSym2_def, gardnerSym3_def]
  set s12 : MvPolynomial ℕ R := C (algebraMap ℚ R (1 / 12))
  have hs12 : (12 : MvPolynomial ℕ R) * s12 = 1 := ratCast_C_mul_twelve
  simp only [map_mul, map_pow,
    ratCast_C_eq_mul_twelfth 6 (1 / 2) (by norm_num),
    ratCast_C_eq_mul_twelfth 4 (1 / 3) (by norm_num),
    ratCast_C_eq_mul_twelfth 3 (1 / 4) (by norm_num),
    ratCast_C_eq_mul_twelfth 8 (2 / 3) (by norm_num),
    ratCast_C_eq_mul_twelfth 10 (5 / 6) (by norm_num),
    ratCast_C_eq_mul_twelfth 20 (5 / 3) (by norm_num),
    ratCast_C_eq_mul_twelfth 40 (10 / 3) (by norm_num),
    ratCast_C_eq_mul_twelfth 80 (20 / 3) (by norm_num)]
  push_cast
  have h144 : (144 : MvPolynomial ℕ R) * s12 ^ 2 = 1 := by
    calc (144 : MvPolynomial ℕ R) * s12 ^ 2 = (12 * s12) ^ 2 := by ring
      _ = 1 := by rw [hs12, one_pow]
  have hmul : (144 : MvPolynomial ℕ R) *
      (3 * C α * X 1 * X 2 + C α * X 0 * X 3 + 2 * C β * X 1 ^ 3 +
          6 * C β * X 0 * X 1 * X 2 + C β * X 0 ^ 2 * X 3 + X 5 +
        8 * s12 * (C α * X 0 + C β * X 0 ^ 2) *
          (C α * X 0 * X 1 + C β * X 0 ^ 2 * X 1 + X 3) +
        (4 * s12 * C α * X 1 *
            (6 * s12 * C α * X 0 ^ 2 + 4 * s12 * C β * X 0 ^ 3 + X 2) +
          8 * s12 * C β * X 1 *
            (4 * s12 * C α * X 0 ^ 3 + 3 * s12 * C β * X 0 ^ 4 + X 0 * X 2 -
              6 * s12 * X 1 ^ 2)) -
        (10 * s12 * C α ^ 2 * X 0 ^ 2 * X 1 + 20 * s12 * C α * C β * X 0 ^ 3 * X 1 +
          10 * s12 * C β ^ 2 * X 0 ^ 4 * X 1 + 20 * s12 * C β * X 1 ^ 3 +
          40 * s12 * C α * X 1 * X 2 + 80 * s12 * C β * X 0 * X 1 * X 2 +
          20 * s12 * C α * X 0 * X 3 + 20 * s12 * C β * X 0 ^ 2 * X 3 + X 5)) = 0 := by
    linear_combination
      (96 * C α ^ 2 * X 0 ^ 2 * X 1 + 192 * C α * C β * X 0 ^ 3 * X 1 +
        96 * C β ^ 2 * X 0 ^ 4 * X 1 + 48 * C α * X 1 * X 2 + 96 * C β * X 0 * X 1 * X 2 +
        96 * C α * X 0 * X 3 + 96 * C β * X 0 ^ 2 * X 3 -
        (120 * C α ^ 2 * X 0 ^ 2 * X 1 + 240 * C α * C β * X 0 ^ 3 * X 1 +
          120 * C β ^ 2 * X 0 ^ 4 * X 1 + 240 * C β * X 1 ^ 3 + 480 * C α * X 1 * X 2 +
          960 * C β * X 0 * X 1 * X 2 + 240 * C α * X 0 * X 3 + 240 * C β * X 0 ^ 2 * X 3)) *
        hs12 +
      (24 * C α ^ 2 * X 0 ^ 2 * X 1 + 48 * C α * C β * X 0 ^ 3 * X 1 +
        24 * C β ^ 2 * X 0 ^ 4 * X 1 - 48 * C β * X 1 ^ 3) * h144
  exact sub_eq_zero.mp (by
    calc _ = (s12 ^ 2 * 144) * _ := by rw [mul_comm (s12 ^ 2) 144, h144, one_mul]
      _ = s12 ^ 2 * (144 * _) := by rw [mul_assoc]
      _ = 0 := by rw [hmul, mul_zero])

end RecursionAction

/-! ### 2. Fréchet operator, Lie derivative, and 8-parameter classification (Section 7) -/

section RecursionClassification

/-- Explicit formal Fréchet derivative operator of the Gardner evolution polynomial:
$F' = -(D_x^3 + (\alpha u + \beta u^2) D_x + (\alpha + 2\beta u) u_x\,\mathrm{I})$. -/
theorem frechetOp_gardnerF {R : Type*} [CommRing R] (α β : R) :
    DiffOp.frechetOp (gardnerF α β) =
      -(DiffOp.dxPow 3 + DiffOp.term 1 (C α * X 0 + C β * X 0 ^ 2) +
        DiffOp.ofPoly ((C α + 2 * C β * X 0) * X 1)) := by
  refine DiffOp.ext (Finsupp.ext fun k ↦ ?_)
  rw [DiffOp.coeff_frechetOp, DiffOp.coeff_neg, DiffOp.coeff_add, DiffOp.coeff_add,
    DiffOp.coeff_dxPow, DiffOp.coeff_term, DiffOp.coeff_ofPoly, gardnerF_def]
  have hpC : ∀ c : R, pderiv k (C c) = 0 := fun _ ↦ pderiv_C
  simp only [map_neg, map_add, Derivation.leibniz, Derivation.leibniz_pow, hpC, smul_eq_mul]
  rcases k with _ | _ | _ | _ | k
  · simp; ring
  · simp
  · simp
  · simp
  · simp [pderiv_X_of_ne (show 0 ≠ k + 4 by omega), pderiv_X_of_ne (show 1 ≠ k + 4 by omega),
      pderiv_X_of_ne (show 3 ≠ k + 4 by omega), Finsupp.single_eq_of_ne (show k + 4 ≠ 3 by omega),
      Finsupp.single_eq_of_ne (show k + 4 ≠ 1 by omega),
      Finsupp.single_eq_of_ne (show k + 4 ≠ 0 by omega)]

/-- The 8-parameter rank-2 candidate recursion operator:
$\mathcal{R} = c_1 D_x^2 + (c_2 u + \alpha c_3) D_x + (c_4 u^2 + \alpha c_5 u + c_6 u_x)\,\mathrm{I}
+ \alpha c_7 u_x D_x^{-1} + c_8 u_x D_x^{-1}(u\,\mathrm{I})$. -/
noncomputable def candidateRecursionOp {R : Type*} [CommRing R]
    (α c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ : R) : IntDiffOp R where
  loc := DiffOp.term 2 (C c₁) + DiffOp.term 1 (C c₂ * X 0 + C (α * c₃)) +
    DiffOp.ofPoly (C c₄ * X 0 ^ 2 + C (α * c₅) * X 0 + C c₆ * X 1)
  nl := (C (α * c₇) * X 1) ⊗ₜ[R] 1 + (C c₈ * X 1) ⊗ₜ[R] X 0

/-- Definitional characterization of `candidateRecursionOp`. -/
lemma candidateRecursionOp_def {R : Type*} [CommRing R] (α c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ : R) :
    candidateRecursionOp α c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ =
      ⟨DiffOp.term 2 (C c₁) + DiffOp.term 1 (C c₂ * X 0 + C (α * c₃)) +
          DiffOp.ofPoly (C c₄ * X 0 ^ 2 + C (α * c₅) * X 0 + C c₆ * X 1),
        (C (α * c₇) * X 1) ⊗ₜ[R] 1 + (C c₈ * X 1) ⊗ₜ[R] X 0⟩ := by
  rfl

private lemma frechetOp_gardnerF_support_sub {R : Type*} [CommRing R] (α β : R) :
    (DiffOp.frechetOp (gardnerF α β)).coeff.support ⊆ ({0, 1, 3} : Finset ℕ) := by
  intro k hk
  rw [Finsupp.mem_support_iff, frechetOp_gardnerF] at hk
  simp only [Finset.mem_insert, Finset.mem_singleton]
  by_contra h
  push Not at h
  rcases h with ⟨h0, h1, h3⟩
  exact hk (by
    simp [Finsupp.single_eq_of_ne h0, Finsupp.single_eq_of_ne h1, Finsupp.single_eq_of_ne h3])

private lemma frechetOp_gardnerF_coeffs {R : Type*} [CommRing R] (α β : R) :
    (DiffOp.frechetOp (gardnerF α β)).coeff 0 = -((C α + 2 * C β * X 0) * X 1) ∧
    (DiffOp.frechetOp (gardnerF α β)).coeff 1 = -(C α * X 0 + C β * X 0 ^ 2) ∧
    (DiffOp.frechetOp (gardnerF α β)).coeff 3 = -1 := by
  rw [frechetOp_gardnerF]
  refine ⟨?_, ?_, ?_⟩ <;> simp

private lemma candidateRecursionOp_loc_support_sub {R : Type*} [CommRing R]
    (α c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ : R) :
    (candidateRecursionOp α c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈).loc.coeff.support ⊆
      ({0, 1, 2} : Finset ℕ) := by
  intro k hk
  rw [Finsupp.mem_support_iff, candidateRecursionOp_def] at hk
  simp only [Finset.mem_insert, Finset.mem_singleton]
  by_contra h
  push Not at h
  rcases h with ⟨h0, h1, h2⟩
  exact hk (by
    simp [Finsupp.single_eq_of_ne h0, Finsupp.single_eq_of_ne h1, Finsupp.single_eq_of_ne h2])

/-- The nonlocal component of `IntDiffOp.lieDeriv (gardnerF α β)` vanishes identically for every
8-parameter candidate recursion operator (because $u_x$ is a symmetry and $1, u$ are cosymmetries
of the Gardner equation). -/
theorem nl_lieDeriv_candidateRecursionOp {R : Type*} [CommRing R]
    (α β c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ : R) :
    (IntDiffOp.lieDeriv (gardnerF α β)
      (candidateRecursionOp α c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈)).nl = 0 := by
  set F := gardnerF α β
  set A := candidateRecursionOp α c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈
  set Q := DiffOp.frechetOp F
  have hsub := frechetOp_gardnerF_support_sub α β
  have ⟨hq0, hq1, hq3⟩ := frechetOp_gardnerF_coeffs α β
  rw [IntDiffOp.lieDeriv_def, IntDiffOp.nl_sub, IntDiffOp.nl_add, IntDiffOp.nl_evoDeriv,
    IntDiffOp.nl_compRightDiff, IntDiffOp.nl_compLeftDiff]
  have hsumR : Q.coeff.sum (fun m b ↦ IntDiffOp.nlCompRightTermNl m b A.nl) =
      IntDiffOp.nlCompRightTermNl 0 (Q.coeff 0) A.nl +
        IntDiffOp.nlCompRightTermNl 1 (Q.coeff 1) A.nl +
        IntDiffOp.nlCompRightTermNl 3 (Q.coeff 3) A.nl := by
    rw [Finsupp.sum, Finset.sum_subset hsub]
    · simp only [Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1, 3} : Finset ℕ)),
        Finset.sum_insert (by decide : (1 : ℕ) ∉ ({3} : Finset ℕ)), Finset.sum_singleton]
      abel
    · intro k _ hk
      rw [Finsupp.notMem_support_iff.mp hk]
      have hz : IntDiffOp.nlCompRightTermNl k (0 : MvPolynomial ℕ R) = 0 := by
        refine TensorProduct.ext' fun L R' ↦ ?_
        have hiter0 : ∀ n : ℕ, (⇑(natShiftDerivation R))^[n] (0 : MvPolynomial ℕ R) = 0 := by
          intro n; induction n with
          | zero => rfl
          | succ m ih => rw [Function.iterate_succ_apply', ih, map_zero]
        simp [IntDiffOp.nlCompRightTermNl_tmul, hiter0 k]
      simp [hz]
  have hsumL : Q.coeff.sum (fun k a ↦ IntDiffOp.mulLeftTensor a (IntDiffOp.dxPowLeft k A).nl) =
      IntDiffOp.mulLeftTensor (Q.coeff 0) (IntDiffOp.dxPowLeft 0 A).nl +
        IntDiffOp.mulLeftTensor (Q.coeff 1) (IntDiffOp.dxPowLeft 1 A).nl +
        IntDiffOp.mulLeftTensor (Q.coeff 3) (IntDiffOp.dxPowLeft 3 A).nl := by
    rw [Finsupp.sum, Finset.sum_subset hsub]
    · simp only [Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1, 3} : Finset ℕ)),
        Finset.sum_insert (by decide : (1 : ℕ) ∉ ({3} : Finset ℕ)), Finset.sum_singleton]
      abel
    · intro k _ hk
      rw [Finsupp.notMem_support_iff.mp hk]
      have hz : IntDiffOp.mulLeftTensor (0 : MvPolynomial ℕ R) = 0 :=
        TensorProduct.ext' fun L R' ↦ by simp
      simp [hz]
  rw [hsumR, hsumL, hq0, hq1, hq3]
  have hAnl : A.nl = (C (α * c₇) * X 1) ⊗ₜ[R] 1 + (C c₈ * X 1) ⊗ₜ[R] X 0 := rfl
  have hdx1 : (IntDiffOp.dxPowLeft 1 A).nl =
      (C (α * c₇) * X 2) ⊗ₜ[R] 1 + (C c₈ * X 2) ⊗ₜ[R] X 0 := by
    simp [hAnl, Derivation.leibniz]
  have hdx3 : (IntDiffOp.dxPowLeft 3 A).nl =
      (C (α * c₇) * X 4) ⊗ₜ[R] 1 + (C c₈ * X 4) ⊗ₜ[R] X 0 := by
    simp [hAnl, Derivation.leibniz]
  rw [IntDiffOp.dxPowLeft_zero, hdx1, hdx3, hAnl]
  simp only [map_add, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, Derivation.coeFn_coe,
    IntDiffOp.nlCompRightTermNl_tmul, IntDiffOp.mulLeftTensor_tmul]
  have hL1 : evolutionDeriv F (C (α * c₇) * X 1) = C (α * c₇) * natShiftDerivation R F := by
    simp [Derivation.leibniz]
  have hL2 : evolutionDeriv F (C c₈ * X 1) = C c₈ * natShiftDerivation R F := by
    simp [Derivation.leibniz]
  have hR1 : evolutionDeriv F (1 : MvPolynomial ℕ R) = 0 := by
    rw [← map_one C, evo_C]
  have hR2 : evolutionDeriv F (X 0 : MvPolynomial ℕ R) = F := by simp
  rw [hL1, hL2, hR1, hR2, TensorProduct.tmul_zero, zero_add]
  set q₀ : MvPolynomial ℕ R := -((C α + 2 * C β * X 0) * X 1)
  set q₁ : MvPolynomial ℕ R := -(C α * X 0 + C β * X 0 ^ 2)
  set q₃ : MvPolynomial ℕ R := -1
  have h1_sym : C (α * c₇) * natShiftDerivation R F -
      (q₀ * (C (α * c₇) * X 1) + q₁ * (C (α * c₇) * X 2) + q₃ * (C (α * c₇) * X 4)) = 0 := by
    rw [show F = gardnerF α β from rfl, natShiftDerivation_gardnerF]; ring
  have h2_sym : C c₈ * natShiftDerivation R F -
      (q₀ * (C c₈ * X 1) + q₁ * (C c₈ * X 2) + q₃ * (C c₈ * X 4)) = 0 := by
    rw [show F = gardnerF α β from rfl, natShiftDerivation_gardnerF]; ring
  have h1_cosym : (-1 : R) ^ 0 • (⇑(natShiftDerivation R))^[0] (1 * q₀) +
      (-1 : R) ^ 1 • (⇑(natShiftDerivation R))^[1] (1 * q₁) +
      (-1 : R) ^ 3 • (⇑(natShiftDerivation R))^[3] (1 * q₃) = 0 := by
    simp only [q₀, q₁, q₃, pow_zero, one_smul, Function.iterate_zero, id_eq, one_mul, pow_one,
      neg_smul, Function.iterate_succ_apply', map_neg, map_add, Derivation.leibniz,
      Derivation.leibniz_pow, natShiftDerivation_X, natShift_C, smul_eq_mul,
      show (-1 : R) ^ 3 = -1 by ring]
    rw [show (1 : MvPolynomial ℕ R) = C 1 from (map_one C).symm, natShift_C]
    simp only [map_zero, neg_zero]; ring
  have h2_cosym : F + ((-1 : R) ^ 0 • (⇑(natShiftDerivation R))^[0] (X 0 * q₀) +
      (-1 : R) ^ 1 • (⇑(natShiftDerivation R))^[1] (X 0 * q₁) +
      (-1 : R) ^ 3 • (⇑(natShiftDerivation R))^[3] (X 0 * q₃)) = 0 := by
    simp only [F, q₀, q₁, q₃, gardnerF_def, pow_zero, one_smul, Function.iterate_zero, id_eq,
      pow_one, neg_smul, Function.iterate_succ_apply', map_neg, map_add,
      Derivation.leibniz, Derivation.leibniz_pow, natShiftDerivation_X, natShift_C, smul_eq_mul,
      show (-1 : R) ^ 3 = -1 by ring]
    rw [show (1 : MvPolynomial ℕ R) = C 1 from (map_one C).symm, natShift_C]
    simp only [map_zero, map_one, mul_zero, add_zero, neg_zero]; ring
  have hstep : ∀ {L₁ L₂ L₃ L₄ R₁ R₂ R₃ R₄ S₁ S₂ S₃ S₄ S₁' S₂' S₃' : MvPolynomial ℕ R},
      L₁ - (L₂ + L₃ + L₄) = 0 → R₁ - (R₂ + R₃ + R₄) = 0 →
      S₁ + S₂ + S₃ = 0 → S₄ + (S₁' + S₂' + S₃') = 0 →
      ∀ (a b c d : MvPolynomial ℕ R),
      ((L₁ ⊗ₜ[R] a + R₁ ⊗ₜ[R] b + d ⊗ₜ[R] S₄) +
        (((c ⊗ₜ[R] S₁ + d ⊗ₜ[R] S₁') + (c ⊗ₜ[R] S₂ + d ⊗ₜ[R] S₂')) +
          (c ⊗ₜ[R] S₃ + d ⊗ₜ[R] S₃'))) -
        ((L₂ ⊗ₜ[R] a + R₂ ⊗ₜ[R] b) + (L₃ ⊗ₜ[R] a + R₃ ⊗ₜ[R] b) +
          (L₄ ⊗ₜ[R] a + R₄ ⊗ₜ[R] b)) = 0 := by
    intro L₁ L₂ L₃ L₄ R₁ R₂ R₃ R₄ S₁ S₂ S₃ S₄ S₁' S₂' S₃' hL hR hS hS' a b c d
    have hrearr :
        ((L₁ ⊗ₜ[R] a + R₁ ⊗ₜ[R] b + d ⊗ₜ[R] S₄) +
          (((c ⊗ₜ[R] S₁ + d ⊗ₜ[R] S₁') + (c ⊗ₜ[R] S₂ + d ⊗ₜ[R] S₂')) +
            (c ⊗ₜ[R] S₃ + d ⊗ₜ[R] S₃'))) -
          ((L₂ ⊗ₜ[R] a + R₂ ⊗ₜ[R] b) + (L₃ ⊗ₜ[R] a + R₃ ⊗ₜ[R] b) +
            (L₄ ⊗ₜ[R] a + R₄ ⊗ₜ[R] b)) =
        (L₁ - (L₂ + L₃ + L₄)) ⊗ₜ[R] a + (R₁ - (R₂ + R₃ + R₄)) ⊗ₜ[R] b +
          c ⊗ₜ[R] (S₁ + S₂ + S₃) + d ⊗ₜ[R] (S₄ + (S₁' + S₂' + S₃')) := by
      simp only [TensorProduct.sub_tmul, TensorProduct.add_tmul, TensorProduct.tmul_add]
      abel
    rw [hrearr, hL, hR, hS, hS']
    simp
  exact hstep h1_sym h2_sym h1_cosym h2_cosym 1 (X 0) (C (α * c₇) * X 1) (C c₈ * X 1)

private def lieLocList0 {R : Type*} [CommRing R] (α β c₁ c₂ c₃ c₄ c₆ c₇ c₈ : R) :
    List (Jet4 × R) :=
  [ (⟨1, 2, 0, 0⟩, -2 * β * c₂ - 2 * β * c₆),
    (⟨1, 0, 1, 0⟩, -2 * α * β * c₃ - α * c₂),
    (⟨1, 0, 0, 1⟩, -2 * β * c₁ + 3 * c₈),
    (⟨2, 0, 1, 0⟩, -2 * β * c₂),
    (⟨0, 1, 1, 0⟩, -6 * β * c₁ + 6 * c₄ + 3 * c₈),
    (⟨0, 2, 0, 0⟩, -2 * α * β * c₃ - α * c₆),
    (⟨0, 0, 1, 0⟩, -α ^ 2 * c₃),
    (⟨0, 0, 0, 1⟩, -α * c₁ + 3 * α * c₇) ]

private def lieLocList1 {R : Type*} [CommRing R] (α β c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ : R) :
    List (Jet4 × R) :=
  [ (⟨1, 1, 0, 0⟩, -2 * α * β * c₃ - α * c₂),
    (⟨1, 0, 1, 0⟩, -6 * β * c₁ + 6 * c₄ + 3 * c₈),
    (⟨2, 1, 0, 0⟩, -2 * β * c₂),
    (⟨0, 1, 0, 0⟩, -α ^ 2 * c₃),
    (⟨0, 2, 0, 0⟩, -6 * β * c₁ + 6 * c₄ + 3 * c₈),
    (⟨0, 0, 1, 0⟩, -3 * α * c₁ + 3 * α * c₅ + 3 * α * c₇),
    (⟨0, 0, 0, 1⟩, 3 * c₆) ]

private def lieLocList2 {R : Type*} [CommRing R] (α β c₁ c₂ c₄ c₅ c₆ : R) :
    List (Jet4 × R) :=
  [ (⟨1, 1, 0, 0⟩, -4 * β * c₁ + 6 * c₄),
    (⟨0, 1, 0, 0⟩, -2 * α * c₁ + 3 * α * c₅),
    (⟨0, 0, 1, 0⟩, 3 * c₂ + 3 * c₆) ]

private lemma loc_coeff_lieDeriv_candidateRecursionOp {R : Type*} [CommRing R]
    (α β c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ : R) :
    let L := (IntDiffOp.lieDeriv (gardnerF α β)
      (candidateRecursionOp α c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈)).loc
    L.coeff 0 = evalJet4List (lieLocList0 α β c₁ c₂ c₃ c₄ c₆ c₇ c₈) ∧
    L.coeff 1 = evalJet4List (lieLocList1 α β c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈) ∧
    L.coeff 2 = evalJet4List (lieLocList2 α β c₁ c₂ c₄ c₅ c₆) ∧
    L.coeff 3 = C (3 * c₂) * X 1 ∧
    ∀ k ≥ 4, L.coeff k = 0 := by
  intro L
  set F := gardnerF α β
  set A := candidateRecursionOp α c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈
  set Q := DiffOp.frechetOp F
  have hQsub : Q.coeff.support ⊆ ({0, 1, 3} : Finset ℕ) := frechetOp_gardnerF_support_sub α β
  have hq0 : Q.coeff 0 = -((C α + 2 * C β * X 0) * X 1) := (frechetOp_gardnerF_coeffs α β).1
  have hq1 : Q.coeff 1 = -(C α * X 0 + C β * X 0 ^ 2) := (frechetOp_gardnerF_coeffs α β).2.1
  have hq3 : Q.coeff 3 = -1 := (frechetOp_gardnerF_coeffs α β).2.2
  have hAsub : A.loc.coeff.support ⊆ ({0, 1, 2} : Finset ℕ) :=
    candidateRecursionOp_loc_support_sub α c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈
  have ha0 : A.loc.coeff 0 = C c₄ * X 0 ^ 2 + C (α * c₅) * X 0 + C c₆ * X 1 := by
    simp [A, candidateRecursionOp_def]
  have ha1 : A.loc.coeff 1 = C c₂ * X 0 + C (α * c₃) := by
    simp [A, candidateRecursionOp_def]
  have ha2 : A.loc.coeff 2 = C c₁ := by
    simp [A, candidateRecursionOp_def]
  have hLcoeff : ∀ k : ℕ, L.coeff k =
      evolutionDeriv F (A.loc.coeff k) +
        (A.loc.coeff 0 * (DiffOp.dxPowLeft 0 Q).coeff k +
          A.loc.coeff 1 * (DiffOp.dxPowLeft 1 Q).coeff k +
          A.loc.coeff 2 * (DiffOp.dxPowLeft 2 Q).coeff k) +
        (IntDiffOp.nlCompRightTermLoc 0 (Q.coeff 0) A.nl k +
          IntDiffOp.nlCompRightTermLoc 1 (Q.coeff 1) A.nl k +
          IntDiffOp.nlCompRightTermLoc 3 (Q.coeff 3) A.nl k) -
        (Q.coeff 0 * (IntDiffOp.dxPowLeft 0 A).loc.coeff k +
          Q.coeff 1 * (IntDiffOp.dxPowLeft 1 A).loc.coeff k +
          Q.coeff 3 * (IntDiffOp.dxPowLeft 3 A).loc.coeff k) := by
    intro k
    dsimp only [L]
    rw [IntDiffOp.lieDeriv_def, IntDiffOp.loc_sub, IntDiffOp.loc_add, IntDiffOp.loc_evoDeriv,
      IntDiffOp.loc_compRightDiff, IntDiffOp.loc_compLeftDiff, DiffOp.coeff_sub, DiffOp.coeff_add,
      DiffOp.coeff_add, DiffOp.coeff_evoDeriv, DiffOp.coeff_comp]
    have hcompAQ : A.loc.coeff.sum (fun m a ↦ a * (DiffOp.dxPowLeft m Q).coeff k) =
        A.loc.coeff 0 * (DiffOp.dxPowLeft 0 Q).coeff k +
          A.loc.coeff 1 * (DiffOp.dxPowLeft 1 Q).coeff k +
          A.loc.coeff 2 * (DiffOp.dxPowLeft 2 Q).coeff k := by
      rw [Finsupp.sum, Finset.sum_subset hAsub]
      · simp only [Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1, 2} : Finset ℕ)),
          Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)), Finset.sum_singleton]
        ring
      · intro m _ hm; rw [Finsupp.notMem_support_iff.mp hm, zero_mul]
    have hsumFin : ∀ (s : Finset ℕ) (f : ℕ → ℕ →₀ MvPolynomial ℕ R),
        (∑ m ∈ s, f m) k = ∑ m ∈ s, f m k := by
      intro s f; classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, ih]
    have hnlR : (Q.coeff.sum fun m b ↦ IntDiffOp.nlCompRightTermLoc m b A.nl) k =
        IntDiffOp.nlCompRightTermLoc 0 (Q.coeff 0) A.nl k +
          IntDiffOp.nlCompRightTermLoc 1 (Q.coeff 1) A.nl k +
          IntDiffOp.nlCompRightTermLoc 3 (Q.coeff 3) A.nl k := by
      rw [Finsupp.sum, Finset.sum_subset hQsub]
      · rw [hsumFin]
        simp only [Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1, 3} : Finset ℕ)),
          Finset.sum_insert (by decide : (1 : ℕ) ∉ ({3} : Finset ℕ)), Finset.sum_singleton]
        ring
      · intro m _ hm
        rw [Finsupp.notMem_support_iff.mp hm]
        have hz : IntDiffOp.nlCompRightTermLoc m (0 : MvPolynomial ℕ R) = 0 := by
          refine TensorProduct.ext' fun L' R' ↦ ?_
          have hinv0 : ∀ n : ℕ,
              (IntDiffOp.invDxMulDxPow n (0 : MvPolynomial ℕ R)).loc.coeff = 0 := by
            intro n; induction n with
            | zero =>
              refine Finsupp.ext fun j ↦ ?_
              simp [IntDiffOp.invDxMulDxPow_zero]
            | succ n ih =>
              refine Finsupp.ext fun j ↦ ?_
              simp [IntDiffOp.invDxMulDxPow_succ, ih]
          rw [IntDiffOp.nlCompRightTermLoc_tmul]
          exact Finsupp.ext fun j ↦ by simp [hinv0]
        simp [hz]
    have hsumDiff : ∀ (s : Finset ℕ) (f : ℕ → DiffOp R),
        (∑ m ∈ s, f m).coeff k = ∑ m ∈ s, (f m).coeff k := by
      intro s f; classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, DiffOp.coeff_add, ih]
    have hcompQA : (Q.coeff.sum fun m a ↦ DiffOp.mulLeft a (IntDiffOp.dxPowLeft m A).loc).coeff k =
        Q.coeff 0 * (IntDiffOp.dxPowLeft 0 A).loc.coeff k +
          Q.coeff 1 * (IntDiffOp.dxPowLeft 1 A).loc.coeff k +
          Q.coeff 3 * (IntDiffOp.dxPowLeft 3 A).loc.coeff k := by
      rw [Finsupp.sum, Finset.sum_subset hQsub]
      · rw [hsumDiff]
        simp only [Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1, 3} : Finset ℕ)),
          Finset.sum_insert (by decide : (1 : ℕ) ∉ ({3} : Finset ℕ)), Finset.sum_singleton,
          DiffOp.coeff_mulLeft]
        ring
      · intro m _ hm
        rw [Finsupp.notMem_support_iff.mp hm]
        exact DiffOp.ext (Finsupp.ext fun j ↦ by simp)
    rw [hcompAQ, hnlR, hcompQA]; ring
  have hQ_other : ∀ k : ℕ, k ≠ 0 → k ≠ 1 → k ≠ 3 → Q.coeff k = 0 := by
    intro k h0 h1 h3; by_contra hne
    have hmem := hQsub (Finsupp.mem_support_iff.mpr hne); simp [h0, h1, h3] at hmem
  have hA_other : ∀ k : ℕ, k ≠ 0 → k ≠ 1 → k ≠ 2 → A.loc.coeff k = 0 := by
    intro k h0 h1 h2; by_contra hne
    have hmem := hAsub (Finsupp.mem_support_iff.mpr hne); simp [h0, h1, h2] at hmem
  have hq2 : Q.coeff 2 = 0 := hQ_other 2 (by omega) (by omega) (by omega)
  have hq4 : Q.coeff 4 = 0 := hQ_other 4 (by omega) (by omega) (by omega)
  have hq5 : Q.coeff 5 = 0 := hQ_other 5 (by omega) (by omega) (by omega)
  have ha3 : A.loc.coeff 3 = 0 := hA_other 3 (by omega) (by omega) (by omega)
  have ha4 : A.loc.coeff 4 = 0 := hA_other 4 (by omega) (by omega) (by omega)
  have ha5 : A.loc.coeff 5 = 0 := hA_other 5 (by omega) (by omega) (by omega)
  have hF1 := natShiftDerivation_gardnerF α β
  have hAnl : A.nl = (C (α * c₇) * X 1) ⊗ₜ[R] 1 + (C c₈ * X 1) ⊗ₜ[R] X 0 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hLcoeff 0]
    simp only [evalJet4List, lieLocList0, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      monomial_jet4, IntDiffOp.dxPowLeft_succ, IntDiffOp.dxPowLeft_zero, IntDiffOp.loc_dxLeft,
      IntDiffOp.nl_dxLeft, DiffOp.dxPowLeft_succ, DiffOp.dxPowLeft_zero, DiffOp.coeff_add,
      DiffOp.coeff_dxLeft_zero, DiffOp.coeff_ofPoly, Finsupp.single_eq_same, hAnl, map_add,
      IntDiffOp.nlCompRightTermLoc_tmul, IntDiffOp.invDxMulDxPow_succ,
      IntDiffOp.invDxMulDxPow_zero, IntDiffOp.loc_mulLeft, IntDiffOp.loc_sub,
      IntDiffOp.loc_ofDiffOp, IntDiffOp.loc_nonlocal, DiffOp.coeff_mulLeft, DiffOp.coeff_sub,
      DiffOp.coeff_term, DiffOp.coeff_zero, LinearMap.rTensor_tmul, Derivation.coeFn_coe,
      IntDiffOp.mulTensor_tmul, Finsupp.add_apply, Finsupp.single_eq_of_ne (by omega : 0 ≠ 1),
      Finsupp.single_eq_of_ne (by omega : 0 ≠ 2), ha0, ha1, ha2, hq0, hq1, hq3,
      Derivation.leibniz, Derivation.leibniz_pow, evolutionDeriv_X, natShiftDerivation_X,
      evo_C, natShift_C, natShift_ofNat, Function.iterate_zero, Function.iterate_one, id_eq,
      map_nsmul, smul_eq_mul, F, gardnerF_def, map_neg, map_sub, map_mul, map_pow, map_ofNat]
    rw [show (1 : MvPolynomial ℕ R) = C 1 from (map_one C).symm, natShift_C]
    simp only [map_zero, map_one]; ring
  · rw [hLcoeff 1]
    simp only [evalJet4List, lieLocList1, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      monomial_jet4, IntDiffOp.dxPowLeft_succ, IntDiffOp.dxPowLeft_zero, IntDiffOp.loc_dxLeft,
      IntDiffOp.nl_dxLeft, DiffOp.dxPowLeft_succ, DiffOp.dxPowLeft_zero, DiffOp.coeff_add,
      DiffOp.coeff_dxLeft_succ, DiffOp.coeff_dxLeft_zero, DiffOp.coeff_ofPoly,
      Finsupp.single_eq_of_ne (by omega : 1 ≠ 0), Finsupp.single_eq_of_ne (by omega : 1 ≠ 2),
      Finsupp.single_eq_same, hAnl, map_add, IntDiffOp.nlCompRightTermLoc_tmul,
      IntDiffOp.invDxMulDxPow_succ, IntDiffOp.invDxMulDxPow_zero, IntDiffOp.loc_mulLeft,
      IntDiffOp.loc_sub, IntDiffOp.loc_ofDiffOp, IntDiffOp.loc_nonlocal, DiffOp.coeff_mulLeft,
      DiffOp.coeff_sub, DiffOp.coeff_term, DiffOp.coeff_zero, LinearMap.rTensor_tmul,
      Derivation.coeFn_coe, IntDiffOp.mulTensor_tmul, Finsupp.add_apply, ha0, ha1, ha2, hq0,
      hq1, hq3, Derivation.leibniz, Derivation.leibniz_pow, evolutionDeriv_X,
      natShiftDerivation_X, evo_C, natShift_C, natShift_ofNat, Function.iterate_zero,
      id_eq, map_nsmul, smul_eq_mul, F, gardnerF_def, map_neg, map_sub,
      map_mul, map_pow, map_ofNat]
    rw [show (1 : MvPolynomial ℕ R) = C 1 from (map_one C).symm, natShift_C]
    simp only [map_zero, map_one]; ring
  · rw [hLcoeff 2]
    simp only [evalJet4List, lieLocList2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      monomial_jet4, IntDiffOp.dxPowLeft_succ, IntDiffOp.dxPowLeft_zero, IntDiffOp.loc_dxLeft,
      IntDiffOp.nl_dxLeft, DiffOp.dxPowLeft_succ, DiffOp.dxPowLeft_zero, DiffOp.coeff_add,
      DiffOp.coeff_dxLeft_succ, DiffOp.coeff_dxLeft_zero, DiffOp.coeff_ofPoly,
      Finsupp.single_eq_of_ne (by omega : 2 ≠ 0), Finsupp.single_eq_of_ne (by omega : 2 ≠ 1),
      Finsupp.single_eq_of_ne (by omega : 1 ≠ 0),
      Finsupp.single_eq_same, hAnl, map_add, IntDiffOp.nlCompRightTermLoc_tmul,
      IntDiffOp.invDxMulDxPow_succ, IntDiffOp.invDxMulDxPow_zero, IntDiffOp.loc_mulLeft,
      IntDiffOp.loc_sub, IntDiffOp.loc_ofDiffOp, IntDiffOp.loc_nonlocal, DiffOp.coeff_mulLeft,
      DiffOp.coeff_sub, DiffOp.coeff_term, DiffOp.coeff_zero, LinearMap.rTensor_tmul,
      Derivation.coeFn_coe, IntDiffOp.mulTensor_tmul, Finsupp.add_apply, ha0, ha1, ha2,
      hq0, hq1, hq2, hq3, Derivation.leibniz, Derivation.leibniz_pow,
      natShiftDerivation_X, evo_C, natShift_C, map_zero, smul_eq_mul, F,
      gardnerF_def, map_neg, map_mul, map_ofNat]
    ring
  · rw [hLcoeff 3]
    simp only [IntDiffOp.dxPowLeft_succ, IntDiffOp.dxPowLeft_zero, IntDiffOp.loc_dxLeft,
      IntDiffOp.nl_dxLeft, DiffOp.dxPowLeft_succ, DiffOp.dxPowLeft_zero, DiffOp.coeff_add,
      DiffOp.coeff_dxLeft_succ, DiffOp.coeff_ofPoly, Finsupp.single_eq_of_ne (by omega : 3 ≠ 0),
      Finsupp.single_eq_of_ne (by omega : 3 ≠ 1), Finsupp.single_eq_of_ne (by omega : 3 ≠ 2),
      Finsupp.single_eq_of_ne (by omega : 2 ≠ 0), Finsupp.single_eq_of_ne (by omega : 1 ≠ 0),
      hAnl, map_add, IntDiffOp.nlCompRightTermLoc_tmul, IntDiffOp.invDxMulDxPow_succ,
      IntDiffOp.invDxMulDxPow_zero, IntDiffOp.loc_mulLeft, IntDiffOp.loc_sub,
      IntDiffOp.loc_ofDiffOp, IntDiffOp.loc_nonlocal, DiffOp.coeff_mulLeft, DiffOp.coeff_sub,
      DiffOp.coeff_term, DiffOp.coeff_zero, LinearMap.rTensor_tmul, Derivation.coeFn_coe,
      IntDiffOp.mulTensor_tmul, Finsupp.add_apply, ha0, ha1, ha2, ha3, hq2, hq3,
      Derivation.leibniz, natShiftDerivation_X, natShift_C, natShift_one, map_zero, smul_eq_mul,
      map_neg, map_mul, map_ofNat]
    ring
  · intro k hk
    rw [hLcoeff k]
    rcases k with _ | _ | _ | _ | _ | k
    · omega
    · omega
    · omega
    · omega
    · simp only [IntDiffOp.dxPowLeft_succ, IntDiffOp.dxPowLeft_zero, IntDiffOp.loc_dxLeft,
        IntDiffOp.nl_dxLeft, DiffOp.dxPowLeft_succ, DiffOp.dxPowLeft_zero, DiffOp.coeff_add,
        DiffOp.coeff_dxLeft_succ, DiffOp.coeff_ofPoly,
        Finsupp.single_eq_of_ne (by omega : 4 ≠ 0), Finsupp.single_eq_of_ne (by omega : 4 ≠ 1),
        Finsupp.single_eq_of_ne (by omega : 4 ≠ 2), Finsupp.single_eq_of_ne (by omega : 3 ≠ 0),
        Finsupp.single_eq_of_ne (by omega : 2 ≠ 0), hAnl, map_add,
        IntDiffOp.nlCompRightTermLoc_tmul, IntDiffOp.invDxMulDxPow_succ,
        IntDiffOp.invDxMulDxPow_zero, IntDiffOp.loc_mulLeft, IntDiffOp.loc_sub,
        IntDiffOp.loc_ofDiffOp, IntDiffOp.loc_nonlocal, DiffOp.coeff_mulLeft, DiffOp.coeff_sub,
        DiffOp.coeff_term, DiffOp.coeff_zero, LinearMap.rTensor_tmul, Derivation.coeFn_coe,
        IntDiffOp.mulTensor_tmul, Finsupp.add_apply, ha1, ha2, ha3, ha4, hq0, hq1, hq2, hq3, hq4,
        Derivation.leibniz, natShiftDerivation_X, natShift_C, natShift_one, map_neg, map_zero,
        smul_eq_mul]
      ring
    · have hA_ge3 : ∀ m ≥ 3, A.loc.coeff m = 0 := fun m hm ↦
        hA_other m (by omega) (by omega) (by omega)
      have hQ_ge4 : ∀ m ≥ 4, Q.coeff m = 0 := fun m hm ↦
        hQ_other m (by omega) (by omega) (by omega)
      have hdxQ1 : (DiffOp.dxPowLeft 1 Q).coeff (k + 5) = 0 := by
        simp [DiffOp.dxPowLeft_succ, DiffOp.dxPowLeft_zero, DiffOp.coeff_dxLeft_succ,
          hQ_ge4 (k + 5) (by omega), hQ_ge4 (k + 4) (by omega)]
      have hdxQ2 : (DiffOp.dxPowLeft 2 Q).coeff (k + 5) = if k = 0 then Q.coeff 3 else 0 := by
        cases k with
        | zero =>
          simp [DiffOp.dxPowLeft_succ, DiffOp.dxPowLeft_zero, DiffOp.coeff_dxLeft_succ, hq4, hq5,
            hq3]
        | succ k' =>
          simp [DiffOp.dxPowLeft_succ, DiffOp.dxPowLeft_zero, DiffOp.coeff_dxLeft_succ,
            hQ_ge4 (k' + 6) (by omega), hQ_ge4 (k' + 5) (by omega), hQ_ge4 (k' + 4) (by omega)]
      have hdxA1 : (IntDiffOp.dxPowLeft 1 A).loc.coeff (k + 5) = 0 := by
        simp [IntDiffOp.dxPowLeft_succ, IntDiffOp.dxPowLeft_zero, IntDiffOp.loc_dxLeft,
          DiffOp.coeff_dxLeft_succ,
          Finsupp.single_eq_of_ne (by omega : k + 5 ≠ 0), hA_ge3 (k + 5) (by omega),
          hA_ge3 (k + 4) (by omega)]
      have hdxA3 : (IntDiffOp.dxPowLeft 3 A).loc.coeff (k + 5) =
          if k = 0 then A.loc.coeff 2 else 0 := by
        cases k with
        | zero =>
          simp [IntDiffOp.dxPowLeft_succ, IntDiffOp.dxPowLeft_zero, IntDiffOp.loc_dxLeft,
            DiffOp.coeff_dxLeft_succ,
            Finsupp.single_eq_of_ne (by omega : 5 ≠ 0),
            Finsupp.single_eq_of_ne (by omega : 4 ≠ 0),
            Finsupp.single_eq_of_ne (by omega : 3 ≠ 0), ha3, ha4, ha5, ha2]
        | succ k' =>
          simp [IntDiffOp.dxPowLeft_succ, IntDiffOp.dxPowLeft_zero, IntDiffOp.loc_dxLeft,
            DiffOp.coeff_dxLeft_succ,
            Finsupp.single_eq_of_ne (by omega : k' + 6 ≠ 0),
            Finsupp.single_eq_of_ne (by omega : k' + 5 ≠ 0),
            Finsupp.single_eq_of_ne (by omega : k' + 4 ≠ 0),
            hA_ge3 (k' + 6) (by omega), hA_ge3 (k' + 5) (by omega),
            hA_ge3 (k' + 4) (by omega), hA_ge3 (k' + 3) (by omega)]
      rw [hA_ge3 (k + 5) (by omega), map_zero, DiffOp.dxPowLeft_zero, hQ_ge4 (k + 5) (by omega),
        hdxQ1, hdxQ2, IntDiffOp.dxPowLeft_zero, hA_ge3 (k + 5) (by omega), hdxA1, hdxA3]
      simp only [hAnl, map_add, IntDiffOp.nlCompRightTermLoc_tmul, IntDiffOp.invDxMulDxPow_succ,
        IntDiffOp.invDxMulDxPow_zero, IntDiffOp.loc_mulLeft, IntDiffOp.loc_sub,
        IntDiffOp.loc_ofDiffOp, IntDiffOp.loc_nonlocal, DiffOp.coeff_mulLeft, DiffOp.coeff_sub,
        DiffOp.coeff_term, DiffOp.coeff_zero, Finsupp.add_apply,
        Finsupp.single_eq_of_ne (by omega : k + 5 ≠ 0),
        Finsupp.single_eq_of_ne (by omega : k + 5 ≠ 1),
        Finsupp.single_eq_of_ne (by omega : k + 5 ≠ 2)]
      cases k <;> simp [ha2, hq3]

/-- **Fundamental recursion operator theorem**: the Gardner recursion operator $\mathcal{R}$
satisfies $D_t \mathcal{R} + [\mathcal{R}, F'] = 0$. -/
theorem lieDeriv_gardnerRecursionOp {R : Type*} [CommRing R] [Algebra ℚ R] (α β : R) :
    IntDiffOp.lieDeriv (gardnerF α β) (gardnerRecursionOp α β) = 0 := by
  have heq : gardnerRecursionOp α β =
      candidateRecursionOp α 1 0 0 (algebraMap ℚ R (2 / 3) * β) (algebraMap ℚ R (2 / 3)) 0
        (algebraMap ℚ R (1 / 3)) (algebraMap ℚ R (2 / 3) * β) := by
    refine IntDiffOp.ext (DiffOp.ext (Finsupp.ext fun k ↦ ?_)) ?_
    · simp only [loc_gardnerRecursionOp, candidateRecursionOp_def, DiffOp.coeff_add,
        DiffOp.coeff_dxPow, DiffOp.coeff_ofPoly, DiffOp.coeff_term, map_zero, zero_mul, mul_zero,
        add_zero, map_one, map_mul]
      rcases k with _ | _ | _ | k
      · simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by omega : 0 ≠ 1),
          Finsupp.single_eq_of_ne (by omega : 0 ≠ 2), zero_add, add_zero]
        ring
      · simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by omega : 1 ≠ 0),
          Finsupp.single_eq_of_ne (by omega : 1 ≠ 2), zero_add, add_zero]
      · simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by omega : 2 ≠ 0),
          Finsupp.single_eq_of_ne (by omega : 2 ≠ 1), zero_add, add_zero]
      · simp only [Finsupp.single_eq_of_ne (by omega : k + 3 ≠ 0),
          Finsupp.single_eq_of_ne (by omega : k + 3 ≠ 1),
          Finsupp.single_eq_of_ne (by omega : k + 3 ≠ 2), add_zero]
    · simp only [nl_gardnerRecursionOp, candidateRecursionOp_def, mul_comm α]
  rw [heq]
  have hnl := nl_lieDeriv_candidateRecursionOp α β 1 0 0 (algebraMap ℚ R (2 / 3) * β)
    (algebraMap ℚ R (2 / 3)) 0 (algebraMap ℚ R (1 / 3)) (algebraMap ℚ R (2 / 3) * β)
  have ⟨h0, h1, h2, h3, hge⟩ := loc_coeff_lieDeriv_candidateRecursionOp α β 1 0 0
    (algebraMap ℚ R (2 / 3) * β) (algebraMap ℚ R (2 / 3)) 0 (algebraMap ℚ R (1 / 3))
    (algebraMap ℚ R (2 / 3) * β)
  have h3_13 : (3 : R) * algebraMap ℚ R (1 / 3) = 1 := by
    rw [show (3 : R) = algebraMap ℚ R 3 from (map_ofNat (algebraMap ℚ R) 3).symm, ← map_mul]
    norm_num
  have h3_23 : (3 : R) * algebraMap ℚ R (2 / 3) = 2 := by
    rw [show (3 : R) = algebraMap ℚ R 3 from (map_ofNat (algebraMap ℚ R) 3).symm, ← map_mul,
      show (3 : ℚ) * (2 / 3) = 2 by norm_num, map_ofNat]
  refine IntDiffOp.ext (DiffOp.ext (Finsupp.ext fun k ↦ ?_)) (hnl.trans IntDiffOp.nl_zero.symm)
  rw [IntDiffOp.loc_zero, DiffOp.coeff_zero]
  rcases k with _ | _ | _ | _ | k
  · rw [h0]
    have e1 : -2 * β * 1 + 3 * (algebraMap ℚ R (2 / 3) * β) = 0 := by linear_combination β * h3_23
    have e2 : -6 * β * 1 + 6 * (algebraMap ℚ R (2 / 3) * β) +
        3 * (algebraMap ℚ R (2 / 3) * β) = 0 := by linear_combination 3 * β * h3_23
    have e3 : -α * 1 + 3 * α * algebraMap ℚ R (1 / 3) = 0 := by linear_combination α * h3_13
    simp only [evalJet4List, lieLocList0, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      e1, e2, e3, mul_zero, sub_zero, map_zero, add_zero]
  · rw [h1]
    have e1 : -6 * β * 1 + 6 * (algebraMap ℚ R (2 / 3) * β) +
        3 * (algebraMap ℚ R (2 / 3) * β) = 0 := by linear_combination 3 * β * h3_23
    have e2 : -3 * α * 1 + 3 * α * algebraMap ℚ R (2 / 3) +
        3 * α * algebraMap ℚ R (1 / 3) = 0 := by linear_combination α * h3_23 + α * h3_13
    simp only [evalJet4List, lieLocList1, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      e1, e2, mul_zero, sub_zero, map_zero, add_zero]
  · rw [h2]
    have e1 : -4 * β * 1 + 6 * (algebraMap ℚ R (2 / 3) * β) = 0 := by
      linear_combination 2 * β * h3_23
    have e2 : -2 * α * 1 + 3 * α * algebraMap ℚ R (2 / 3) = 0 := by linear_combination α * h3_23
    simp only [evalJet4List, lieLocList2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      e1, e2, mul_zero, map_zero, add_zero]
  · rw [h3]; simp
  · exact hge (k + 4) (by omega)

/-- Six linear coefficient relations extracted directly from the local part of
$D_t \mathcal{R} + [\mathcal{R}, F']$ for the 8-parameter candidate recursion operator. -/
theorem coeff_lieDeriv_candidateRecursionOp_eqs {R : Type*} [CommRing R]
    (α β c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ : R) :
    let L := (IntDiffOp.lieDeriv (gardnerF α β)
      (candidateRecursionOp α c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈)).loc
    (L.coeff 2).coeff (Finsupp.single 0 1 + Finsupp.single 1 1) = 2 * (3 * c₄ - 2 * β * c₁) ∧
    (L.coeff 2).coeff (Finsupp.single 1 1) = α * (3 * c₅ - 2 * c₁) ∧
    (L.coeff 0).coeff (Finsupp.single 3 1) = α * (3 * c₇ - c₁) ∧
    (L.coeff 0).coeff (Finsupp.single 0 1 + Finsupp.single 3 1) = 3 * c₈ - 2 * β * c₁ ∧
    (L.coeff 1).coeff (Finsupp.single 2 1) = 3 * α * (c₇ + c₅ - c₁) ∧
    (L.coeff 1).coeff (Finsupp.single 0 1 + Finsupp.single 2 1) =
      3 * (c₈ + 2 * c₄ - 2 * β * c₁) := by
  intro L
  have ⟨h0, h1, h2, _, _⟩ := loc_coeff_lieDeriv_candidateRecursionOp α β c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hm : Finsupp.single 0 1 + Finsupp.single 1 1 = (⟨1, 1, 0, 0⟩ : Jet4).toFinsupp := by
      simp [Jet4.toFinsupp]
    rw [hm, h2, coeff_evalJet4List]
    have hr : (((lieLocList2 α β c₁ c₂ c₄ c₅ c₆).filter fun p ↦
        decide (p.1 = ⟨1, 1, 0, 0⟩)).map Prod.snd).sum = (-4 * β * c₁ + 6 * c₄) + 0 := rfl
    rw [hr]; ring
  · have hm : Finsupp.single 1 1 = (⟨0, 1, 0, 0⟩ : Jet4).toFinsupp := by simp [Jet4.toFinsupp]
    rw [hm, h2, coeff_evalJet4List]
    have hr : (((lieLocList2 α β c₁ c₂ c₄ c₅ c₆).filter fun p ↦
        decide (p.1 = ⟨0, 1, 0, 0⟩)).map Prod.snd).sum = (-2 * α * c₁ + 3 * α * c₅) + 0 := rfl
    rw [hr]; ring
  · have hm : Finsupp.single 3 1 = (⟨0, 0, 0, 1⟩ : Jet4).toFinsupp := by simp [Jet4.toFinsupp]
    rw [hm, h0, coeff_evalJet4List]
    have hr : (((lieLocList0 α β c₁ c₂ c₃ c₄ c₆ c₇ c₈).filter fun p ↦
        decide (p.1 = ⟨0, 0, 0, 1⟩)).map Prod.snd).sum = (-α * c₁ + 3 * α * c₇) + 0 := rfl
    rw [hr]; ring
  · have hm : Finsupp.single 0 1 + Finsupp.single 3 1 = (⟨1, 0, 0, 1⟩ : Jet4).toFinsupp := by
      simp [Jet4.toFinsupp]
    rw [hm, h0, coeff_evalJet4List]
    have hr : (((lieLocList0 α β c₁ c₂ c₃ c₄ c₆ c₇ c₈).filter fun p ↦
        decide (p.1 = ⟨1, 0, 0, 1⟩)).map Prod.snd).sum = (-2 * β * c₁ + 3 * c₈) + 0 := rfl
    rw [hr]; ring
  · have hm : Finsupp.single 2 1 = (⟨0, 0, 1, 0⟩ : Jet4).toFinsupp := by simp [Jet4.toFinsupp]
    rw [hm, h1, coeff_evalJet4List]
    have hr : (((lieLocList1 α β c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈).filter fun p ↦
        decide (p.1 = ⟨0, 0, 1, 0⟩)).map Prod.snd).sum =
        (-3 * α * c₁ + 3 * α * c₅ + 3 * α * c₇) + 0 := rfl
    rw [hr]; ring
  · have hm : Finsupp.single 0 1 + Finsupp.single 2 1 = (⟨1, 0, 1, 0⟩ : Jet4).toFinsupp := by
      simp [Jet4.toFinsupp]
    rw [hm, h1, coeff_evalJet4List]
    have hr : (((lieLocList1 α β c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈).filter fun p ↦
        decide (p.1 = ⟨1, 0, 1, 0⟩)).map Prod.snd).sum =
        (-6 * β * c₁ + 6 * c₄ + 3 * c₈) + 0 := rfl
    rw [hr]; ring

/-- Complete characterization of the 8-parameter candidate recursion operator: for
$\alpha \ne 0$ over a field of characteristic zero,
`IntDiffOp.lieDeriv (gardnerF α β) (candidateRecursionOp α c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈) = 0`
iff $c_2 = c_3 = c_6 = 0$ and $(c_4, c_5, c_7, c_8) = (\frac{2}{3}\beta c_1, \frac{2}{3} c_1,
\frac{1}{3} c_1, \frac{2}{3}\beta c_1)$. -/
theorem lieDeriv_candidateRecursionOp_iff {K : Type*} [Field K] [CharZero K]
    {α β : K} (hα : α ≠ 0) (c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ : K) :
    IntDiffOp.lieDeriv (gardnerF α β) (candidateRecursionOp α c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈) = 0 ↔
      c₂ = 0 ∧ c₃ = 0 ∧ c₆ = 0 ∧
        c₄ = (2 / 3 : K) * β * c₁ ∧ c₅ = (2 / 3 : K) * c₁ ∧
        c₇ = (1 / 3 : K) * c₁ ∧ c₈ = (2 / 3 : K) * β * c₁ := by
  have ⟨h0, h1, h2, h3, hge⟩ := loc_coeff_lieDeriv_candidateRecursionOp α β c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈
  have ⟨e1, e2, e3, e4, _, _⟩ :=
    coeff_lieDeriv_candidateRecursionOp_eqs α β c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈
  constructor
  · intro hlie
    have hloc0 : (IntDiffOp.lieDeriv (gardnerF α β)
        (candidateRecursionOp α c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈)).loc.coeff 0 = 0 := by
      rw [hlie, IntDiffOp.loc_zero, DiffOp.coeff_zero]
    have hloc1 : (IntDiffOp.lieDeriv (gardnerF α β)
        (candidateRecursionOp α c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈)).loc.coeff 1 = 0 := by
      rw [hlie, IntDiffOp.loc_zero, DiffOp.coeff_zero]
    have hloc2 : (IntDiffOp.lieDeriv (gardnerF α β)
        (candidateRecursionOp α c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈)).loc.coeff 2 = 0 := by
      rw [hlie, IntDiffOp.loc_zero, DiffOp.coeff_zero]
    have hloc3 : (IntDiffOp.lieDeriv (gardnerF α β)
        (candidateRecursionOp α c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈)).loc.coeff 3 = 0 := by
      rw [hlie, IntDiffOp.loc_zero, DiffOp.coeff_zero]
    rw [hloc2, mvCoeff_zero] at e1 e2
    rw [hloc0, mvCoeff_zero] at e3 e4
    have hc2 : c₂ = 0 := by
      have h3c := congr_arg (fun p : MvPolynomial ℕ K ↦ p.coeff (Finsupp.single 1 1))
        (hloc3.symm.trans h3)
      rw [mvCoeff_zero, show C (3 * c₂) * (X 1 : MvPolynomial ℕ K) =
        monomial (Finsupp.single 1 1) (3 * c₂) by rw [X, C_mul_monomial, mul_one]] at h3c
      simp only [coeff_monomial, ↓reduceIte] at h3c
      linear_combination -h3c / 3
    have hc6 : c₆ = 0 := by
      have hcoeff := congr_arg
        (fun p : MvPolynomial ℕ K ↦ p.coeff (⟨0, 0, 0, 1⟩ : Jet4).toFinsupp) (hloc1.symm.trans h1)
      rw [mvCoeff_zero, coeff_evalJet4List] at hcoeff
      have hr : (((lieLocList1 α β c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈).filter fun p ↦
          decide (p.1 = ⟨0, 0, 0, 1⟩)).map Prod.snd).sum = 3 * c₆ + 0 := rfl
      rw [hr] at hcoeff
      linear_combination -hcoeff / 3
    have hc3 : c₃ = 0 := by
      have hcoeff := congr_arg
        (fun p : MvPolynomial ℕ K ↦ p.coeff (⟨0, 1, 0, 0⟩ : Jet4).toFinsupp) (hloc1.symm.trans h1)
      rw [mvCoeff_zero, coeff_evalJet4List] at hcoeff
      have hr : (((lieLocList1 α β c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈).filter fun p ↦
          decide (p.1 = ⟨0, 1, 0, 0⟩)).map Prod.snd).sum = -α ^ 2 * c₃ + 0 := rfl
      rw [hr] at hcoeff
      have h2' := (mul_eq_zero.mp
        (show α ^ 2 * (-c₃) = 0 by linear_combination -hcoeff)).resolve_left (pow_ne_zero 2 hα)
      linear_combination -h2'
    have hc4 : c₄ = (2 / 3 : K) * β * c₁ := by linear_combination -e1 / 6
    have hc5 : c₅ = (2 / 3 : K) * c₁ := by
      have h' : 3 * c₅ - 2 * c₁ = 0 := (mul_eq_zero.mp e2.symm).resolve_left hα
      linear_combination h' / 3
    have hc7 : c₇ = (1 / 3 : K) * c₁ := by
      have h' : 3 * c₇ - c₁ = 0 := (mul_eq_zero.mp e3.symm).resolve_left hα
      linear_combination h' / 3
    have hc8 : c₈ = (2 / 3 : K) * β * c₁ := by linear_combination -e4 / 3
    exact ⟨hc2, hc3, hc6, hc4, hc5, hc7, hc8⟩
  · rintro ⟨hc2, hc3, hc6, hc4, hc5, hc7, hc8⟩
    refine IntDiffOp.ext (DiffOp.ext (Finsupp.ext fun k ↦ ?_))
      ((nl_lieDeriv_candidateRecursionOp α β c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈).trans IntDiffOp.nl_zero.symm)
    rw [IntDiffOp.loc_zero, DiffOp.coeff_zero]
    have h3_13 : (3 : MvPolynomial ℕ K) * C (1 / 3 : K) = 1 := by
      rw [show (3 : MvPolynomial ℕ K) = C 3 from (map_ofNat C 3).symm, ← map_mul]
      norm_num
    have h3_23 : (3 : MvPolynomial ℕ K) * C (2 / 3 : K) = 2 := by
      rw [show (3 : MvPolynomial ℕ K) = C 3 from (map_ofNat C 3).symm, ← map_mul]
      rw [show (3 : K) * (2 / 3 : K) = 2 by ring, map_ofNat]
    rcases k with _ | _ | _ | _ | k
    · rw [h0, hc2, hc3, hc6, hc4, hc7, hc8]
      simp only [evalJet4List, lieLocList0, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, monomial_jet4, map_sub, map_add, map_mul, map_neg, map_zero, map_ofNat]
      linear_combination (C β * C c₁ * X 0 * X 3 + 3 * C β * C c₁ * X 1 * X 2) * h3_23 +
        C α * C c₁ * X 3 * h3_13
    · rw [h1, hc2, hc3, hc6, hc4, hc5, hc7, hc8]
      simp only [evalJet4List, lieLocList1, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, monomial_jet4, map_sub, map_add, map_mul, map_neg, map_zero, map_ofNat]
      linear_combination (3 * C β * C c₁ * X 0 * X 2 + 3 * C β * C c₁ * X 1 ^ 2 +
          C α * C c₁ * X 2) * h3_23 + C α * C c₁ * X 2 * h3_13
    · rw [h2, hc2, hc6, hc4, hc5]
      simp only [evalJet4List, lieLocList2, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, monomial_jet4, map_add, map_mul, map_neg, map_zero, map_ofNat]
      linear_combination (2 * C β * C c₁ * X 0 * X 1 + C α * C c₁ * X 1) * h3_23
    · rw [h3, hc2]; simp
    · exact hge (k + 4) (by omega)

/-- Setting $c_1 = 1$ in the solved 8-parameter recursion operator recovers
`gardnerRecursionOp`. -/
theorem candidateRecursionOp_eq_gardnerRecursionOp {K : Type*} [Field K] [CharZero K] (α β : K) :
    candidateRecursionOp α 1 0 0 ((2 / 3 : K) * β) (2 / 3 : K) 0 (1 / 3 : K) ((2 / 3 : K) * β) =
      gardnerRecursionOp α β := by
  have hq : ∀ (a b : ℚ), algebraMap ℚ K (a / b) = algebraMap ℚ K a / algebraMap ℚ K b :=
    fun a b ↦ map_div₀ _ a b
  refine IntDiffOp.ext (DiffOp.ext (Finsupp.ext fun k ↦ ?_)) ?_
  · simp only [candidateRecursionOp_def, loc_gardnerRecursionOp, DiffOp.coeff_add,
      DiffOp.coeff_term, DiffOp.coeff_ofPoly, DiffOp.coeff_dxPow, hq, map_ofNat, map_zero,
      zero_mul, mul_zero, add_zero, map_one, map_mul]
    rcases k with _ | _ | _ | k
    · simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by omega : 0 ≠ 1),
        Finsupp.single_eq_of_ne (by omega : 0 ≠ 2), zero_add, add_zero]
      ring
    · simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by omega : 1 ≠ 0),
        Finsupp.single_eq_of_ne (by omega : 1 ≠ 2), zero_add, add_zero]
    · simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by omega : 2 ≠ 0),
        Finsupp.single_eq_of_ne (by omega : 2 ≠ 1), zero_add, add_zero]
    · simp only [Finsupp.single_eq_of_ne (by omega : k + 3 ≠ 0),
        Finsupp.single_eq_of_ne (by omega : k + 3 ≠ 1),
        Finsupp.single_eq_of_ne (by omega : k + 3 ≠ 2), add_zero]
  · simp only [candidateRecursionOp_def, nl_gardnerRecursionOp, hq, map_one, map_ofNat, mul_comm α]

end RecursionClassification

/-! ### 3. KdV ($\beta = 0$, Section 11) and mKdV ($\alpha = 0$, Section 12) specializations -/

section KdVAndMKdVRecursion

/-- Explicit KdV recursion operator identity ($\beta = 0$ specialization):
$\mathcal{R}_{\mathrm{KdV}} = D_x^2 + \frac{2}{3}\alpha u\,\mathrm{I} +
\frac{1}{3}\alpha u_x D_x^{-1}$. -/
theorem lieDeriv_kdv_recursionOp {R : Type*} [CommRing R] [Algebra ℚ R] (α : R) :
    gardnerRecursionOp α 0 =
        ⟨DiffOp.dxPow 2 + DiffOp.ofPoly (C (algebraMap ℚ R (2 / 3) * α) * X 0),
          (C (algebraMap ℚ R (1 / 3) * α) * X 1) ⊗ₜ[R] 1⟩ ∧
      IntDiffOp.lieDeriv (gardnerF α 0) (gardnerRecursionOp α 0) = 0 := by
  refine ⟨?_, lieDeriv_gardnerRecursionOp α 0⟩
  refine IntDiffOp.ext (DiffOp.ext (Finsupp.ext fun k ↦ ?_)) ?_
  · simp only [loc_gardnerRecursionOp, DiffOp.coeff_add, DiffOp.coeff_dxPow, DiffOp.coeff_ofPoly,
      map_zero, zero_mul, add_zero, map_mul]
    rcases k with _ | _ | _ | k
    · simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by omega : 0 ≠ 2), zero_add]
      ring
    · simp only [Finsupp.single_eq_of_ne (by omega : 1 ≠ 0),
        Finsupp.single_eq_of_ne (by omega : 1 ≠ 2), zero_add]
    · simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by omega : 2 ≠ 0), add_zero]
    · simp only [Finsupp.single_eq_of_ne (by omega : k + 3 ≠ 0),
        Finsupp.single_eq_of_ne (by omega : k + 3 ≠ 2), zero_add]
  · simp only [nl_gardnerRecursionOp, mul_zero, map_zero, zero_mul, TensorProduct.zero_tmul,
      add_zero]

/-- Explicit mKdV recursion operator identity ($\alpha = 0$ specialization):
$\mathcal{R}_{\mathrm{mKdV}} = D_x^2 + \frac{2}{3}\beta u^2\,\mathrm{I} +
\frac{2}{3}\beta u_x D_x^{-1}(u\,\mathrm{I})$. -/
theorem lieDeriv_mkdv_recursionOp {R : Type*} [CommRing R] [Algebra ℚ R] (β : R) :
    gardnerRecursionOp 0 β =
        ⟨DiffOp.dxPow 2 + DiffOp.ofPoly (C (algebraMap ℚ R (2 / 3) * β) * X 0 ^ 2),
          (C (algebraMap ℚ R (2 / 3) * β) * X 1) ⊗ₜ[R] X 0⟩ ∧
      IntDiffOp.lieDeriv (gardnerF 0 β) (gardnerRecursionOp 0 β) = 0 := by
  refine ⟨?_, lieDeriv_gardnerRecursionOp 0 β⟩
  refine IntDiffOp.ext (DiffOp.ext (Finsupp.ext fun k ↦ ?_)) ?_
  · simp only [loc_gardnerRecursionOp, DiffOp.coeff_add, DiffOp.coeff_dxPow, DiffOp.coeff_ofPoly,
      map_zero, zero_mul, zero_add, map_mul]
    rcases k with _ | _ | _ | k
    · simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by omega : 0 ≠ 2), zero_add]
      ring
    · simp only [Finsupp.single_eq_of_ne (by omega : 1 ≠ 0),
        Finsupp.single_eq_of_ne (by omega : 1 ≠ 2), zero_add]
    · simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by omega : 2 ≠ 0), add_zero]
    · simp only [Finsupp.single_eq_of_ne (by omega : k + 3 ≠ 0),
        Finsupp.single_eq_of_ne (by omega : k + 3 ≠ 2), zero_add]
  · simp only [nl_gardnerRecursionOp, mul_zero, map_zero, zero_mul, TensorProduct.zero_tmul,
      zero_add]

end KdVAndMKdVRecursion

end Papers.arxiv_2408_07973
