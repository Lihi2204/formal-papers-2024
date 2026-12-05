module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. A. Omirov, Sh. B. Redjepov, J. B.
   Usmonov, "2D Moore CA with new boundary conditions and its reversibility", arXiv:2406.06195,
   https://arxiv.org/abs/2406.06195. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Determinant.UpperHessenberg
public import PaperLib.LinearAlgebra.Matrix.BlockTriangularRank
public import Mathlib.RingTheory.Nilpotent.Defs
public import Papers.arxiv_2406_06195.GridCA

import PaperLib.RingTheory.Nilpotent.UpperTriangular
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Dynamics, Nilpotency, and Fixed Points of 2D Linear Cellular Automata

This module formalizes the discrete-time dynamical properties of two-dimensional finite linear
cellular automata under the mixed boundary configuration `phiBC` and von Neumann neighborhood
specialization (`a = c = e = g = 0`), together with the general determinant theory of
right-reflexive perturbed tridiagonal blocks over commutative rings and fields under standard Lean
axioms.

## Main declarations

* `reflexRightTridiag`: the `n × n` tridiagonal matrix with constant main diagonal `diag`,
  superdiagonal `sup`, interior subdiagonal `sub`, and right-reflexive bottom-left subdiagonal
  entry `sub + sup` at `(n - 1, n - 2)`, together with bridge identities
  `sub_one_phiDiagBlock_eq_reflexRightTridiag` and `phiSupBlock_eq_reflexRightTridiag`.
* `configToVec_iterate_mooreStep`, `ruleMatrix_pow_eq_zero_iff_iterate_mooreStep`,
  `ruleMatrix_phiBC_vonNeumann_zero_zero_apply_of_le`,
  `isNilpotent_ruleMatrix_phiBC_vonNeumann_zero_zero`,
  `iterate_mooreStep_phiBC_vonNeumann_zero_zero`: trajectory correspondence, strict lower
  triangularity, and nilpotency (`T^(mn) = 0`) when `d = f = 0`.
* `fixedPoints`, `ruleMatrix_phiBC_vonNeumann_sub_one_eq_blockTridiagCorner`,
  `det_ruleMatrix_phiBC_vonNeumann_zero_sub_one`: fixed-point locus of `ruleMatrix`, block
  tridiagonal decomposition of `T_R^φ - I`, and block-triangular determinant factorization
  `det(T_R^φ - I) = det(A_1 - I)^m` when `f = 0`.
* `constTridiagDet`, `twoPowDelta`, `paperDelta`, `det_reflexRightTridiag`,
  `two_pow_mul_constTridiagDet`, `constTridiagDet_eq_paperDelta`,
  `det_A1_sub_one_eq_paperDelta`: three-term continuant reduction, division-free and field-valued
  binomial continuant formulas, and all four parameter specializations for both `A_1 - I` and
  `B_1`.
* `fixedPoints_phiBC_vonNeumann_d_zero`, `fixedPoints_phiBC_vonNeumann_h_zero`,
  `fixedPoints_phiBC_vonNeumann_h_zero_iff`, `fixedPoints_phiBC_vonNeumann_add_eq_neg_one`:
  trivial fixed-point criteria and sharp characterization when `h = 0`.
* `det_reflexRightTridiag_three_zero_neg_one_one`,
  `det_ruleMatrix_three_phiBC_vonNeumann_one_sub_one`,
  `mem_fixedPoints_three_phiBC_vonNeumann_one_iff`: determinant and explicit row-constant
  fixed-point subspace for the `3 × 3` east-shift example.

## Source correspondence

Corresponds to `Aritcle.tex` (`arXiv:2406.06195`, Section 4 and
the `B_1` determinant specializations in Section 5):

* Section 4, nilpotency proposition (lines 929–935): `configToVec_iterate_mooreStep`,
  `isNilpotent_ruleMatrix_phiBC_vonNeumann_zero_zero`,
  `iterate_mooreStep_phiBC_vonNeumann_zero_zero`.
* Equations `\label{system}`, `\label{matrix}` and `f = 0` determinant reduction (lines 938–963):
  `fixedPoints`, `mem_fixedPoints_iff_sub_one_mulVec_eq_zero`,
  `sub_one_phiDiagBlock_eq_reflexRightTridiag`,
  `ruleMatrix_phiBC_vonNeumann_sub_one_eq_blockTridiagCorner`,
  `det_ruleMatrix_phiBC_vonNeumann_zero_sub_one`.
* Proposition `\label{detprop}` (lines 966–983) and Section 5 `B_1` cases (lines 1194–1215):
  `det_reflexRightTridiag`, `two_pow_mul_constTridiagDet`, `det_A1_sub_one_eq_paperDelta`,
  `det_reflexRightTridiag_sup_zero`, `det_reflexRightTridiag_sub_zero`,
  `det_reflexRightTridiag_of_diag_eq_add`, `det_A1_sub_one_of_d_zero`,
  `det_A1_sub_one_of_h_zero`, `det_A1_sub_one_of_add_eq_neg_one`,
  `det_A1_sub_one_of_add_eq_neg_one_of_eq`, `phiSupBlock_eq_reflexRightTridiag`,
  `det_B1_of_e_zero`, `det_B1_of_g_zero`, `det_B1_of_f_eq_add`, `det_B1_of_f_eq_add_of_eq`.
* Section 4, fixed-point proposition (lines 986–998): `fixedPoints_phiBC_vonNeumann_d_zero`,
  `fixedPoints_phiBC_vonNeumann_h_zero`, `fixedPoints_phiBC_vonNeumann_h_zero_iff`,
  `fixedPoints_phiBC_vonNeumann_add_eq_neg_one`,
  `fixedPoints_phiBC_vonNeumann_add_eq_neg_one_of_eq`.
* Section 4, `3 × 3` example (lines 1000–1014):
  `det_reflexRightTridiag_three_zero_neg_one_one`,
  `det_ruleMatrix_three_phiBC_vonNeumann_one_sub_one`,
  `mem_fixedPoints_three_phiBC_vonNeumann_one_iff`.

## Formalization Notes

1. In Proposition `\label{detprop}` (`Aritcle.tex` lines 978–980) and the analogous `B_1` list in
   Section 5 (lines 1212–1214), when `diag = sub + sup` (`d + h = -1` for `A_1 - I`, `f = e + g`
   for `B_1`), the Laplace expansion telescopes via `Δ_{n-1} - sup * Δ_{n-2} = sub^(n-1)`, giving
   `det(A_1 - I) = -h^(n-1)` (for both `d ≠ h` and `d = h`) instead of `((d^n - h^n)/(d - h)) h`
   and `n d^n`, and `det(B_1) = f * g^(n-1)` (`= 2 * e^n` when `e = g`) instead of
   `((e^n - g^n)/(e - g)) g` and `n e^n`.
2. In the fixed-point proposition (`Aritcle.tex` line 991), the case `h = 0` has
   `det(A_1 - I) = (-1)^(n-1) * (d^2 - 1)`, so excluding non-trivial fixed points in
   characteristic `≠ 2` requires both `d ≠ 1` and `d ≠ -1` (at `d = -1`, alternating row vectors
   `(1, -1, 1, -1, …)` on the last row are nonzero fixed points). By contrast, the third and
   fourth bullets (`d * h ≠ 0`, `d + h = -1`) hold unconditionally as stated in the paper because
   the true determinant `-h^(n-1)` is nonzero whenever `h ≠ 0`.
-/

public section

namespace Papers.arxiv_2406_06195

open scoped Matrix

/-! ### Perturbed right-reflexive tridiagonal matrices and block bridges -/

/-- The `n × n` tridiagonal matrix with constant main diagonal `diag`, superdiagonal `sup`,
interior subdiagonal `sub`, and bottom-right reflexive subdiagonal entry `sub + sup` at
`(n - 1, n - 2)` (when `2 ≤ n`). -/
def reflexRightTridiag {R : Type*} [Add R] [Zero R] (sub diag sup : R) (n : ℕ) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun (i j : Fin n) ↦
    if i = j then diag
    else if i.1 + 1 = j.1 then sup
    else if i.1 = j.1 + 1 then
      if i.1 + 1 = n then sub + sup else sub
    else 0

theorem reflexRightTridiag_def {R : Type*} [Add R] [Zero R] (sub diag sup : R) (n : ℕ) :
    reflexRightTridiag sub diag sup n =
      Matrix.of fun (i j : Fin n) ↦
        if i = j then diag
        else if i.1 + 1 = j.1 then sup
        else if i.1 = j.1 + 1 then
          if i.1 + 1 = n then sub + sup else sub
        else 0 := by rfl

@[simp]
theorem reflexRightTridiag_apply {R : Type*} [Add R] [Zero R] (sub diag sup : R) {n : ℕ}
    (i j : Fin n) :
    reflexRightTridiag sub diag sup n i j =
      if i = j then diag
      else if i.1 + 1 = j.1 then sup
      else if i.1 = j.1 + 1 then
        if i.1 + 1 = n then sub + sup else sub
      else 0 := by rfl

/-- Subtracting the identity matrix from `reflexRightTridiag sub 0 sup n` shifts the diagonal to
`-1`. -/
theorem reflexRightTridiag_zero_sub_one {R : Type*} [AddGroupWithOne R] (sub sup : R) (n : ℕ) :
    reflexRightTridiag sub 0 sup n - 1 = reflexRightTridiag sub (-1) sup n := by
  ext i j
  rw [Matrix.sub_apply, reflexRightTridiag_apply, reflexRightTridiag_apply, Matrix.one_apply]
  split_ifs <;> simp

/-- Bridge identifying the shifted diagonal block `(A + d ε_{n,n-1}) - I` under `phiBC` with
`reflexRightTridiag w.w (-1) w.e n` for `2 ≤ n`. -/
theorem sub_one_phiDiagBlock_eq_reflexRightTridiag {R : Type*} [Ring R] (w : MooreRule R)
    {n : ℕ} (hn : 2 ≤ n) :
    (blockA w n + w.e • unitMat R ⟨n - 1, by omega⟩ ⟨n - 2, by omega⟩) - 1 =
      reflexRightTridiag w.w (-1) w.e n := by
  ext i j
  have hi := i.isLt
  have hj := j.isLt
  rw [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, blockA_apply,
    unitMat_apply, Matrix.one_apply, reflexRightTridiag_apply]
  by_cases hij : i = j
  · subst hij
    have hne : ¬((⟨n - 1, by omega⟩ : Fin n) = i ∧ (⟨n - 2, by omega⟩ : Fin n) = i) := by
      rintro ⟨h1, h2⟩
      have h1' : n - 1 = i.1 := congrArg Fin.val h1
      have h2' : n - 2 = i.1 := congrArg Fin.val h2
      omega
    simp [hne]
  · have hij_val : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
    by_cases hsup : i.1 + 1 = j.1
    · have hne : ¬((⟨n - 1, by omega⟩ : Fin n) = i ∧ (⟨n - 2, by omega⟩ : Fin n) = j) := by
        rintro ⟨h1, _⟩
        have h1' : n - 1 = i.1 := congrArg Fin.val h1
        omega
      simp [hij, hsup, hne]
    · by_cases hsub : i.1 = j.1 + 1
      · by_cases hlast : i.1 + 1 = n
        · have hm_eq : (⟨n - 1, by omega⟩ : Fin n) = i ∧ (⟨n - 2, by omega⟩ : Fin n) = j :=
            ⟨Fin.ext (by dsimp; omega), Fin.ext (by dsimp; omega)⟩
          rw [ite_eq_right_iff.mpr (fun h1 ↦ absurd h1 hsup),
            ite_eq_left_iff.mpr (fun h1 ↦ absurd hsub h1),
            ite_eq_left_iff.mpr (fun h1 ↦ absurd hm_eq h1),
            ite_eq_right_iff.mpr (fun h1 ↦ absurd h1 hij),
            ite_eq_right_iff.mpr (fun h1 ↦ absurd h1 hij),
            ite_eq_right_iff.mpr (fun h1 ↦ absurd h1 hsup),
            ite_eq_left_iff.mpr (fun h1 ↦ absurd hsub h1),
            ite_eq_left_iff.mpr (fun h1 ↦ absurd hlast h1)]
          simp
        · have hne : ¬((⟨n - 1, by omega⟩ : Fin n) = i ∧ (⟨n - 2, by omega⟩ : Fin n) = j) := by
            rintro ⟨h1, _⟩
            have h1' : n - 1 = i.1 := congrArg Fin.val h1
            omega
          rw [ite_eq_right_iff.mpr (fun h1 ↦ absurd h1 hsup),
            ite_eq_left_iff.mpr (fun h1 ↦ absurd hsub h1),
            ite_eq_right_iff.mpr (fun h1 ↦ absurd h1 hne),
            ite_eq_right_iff.mpr (fun h1 ↦ absurd h1 hij),
            ite_eq_right_iff.mpr (fun h1 ↦ absurd h1 hij),
            ite_eq_right_iff.mpr (fun h1 ↦ absurd h1 hsup),
            ite_eq_left_iff.mpr (fun h1 ↦ absurd hsub h1),
            ite_eq_right_iff.mpr (fun h1 ↦ absurd h1 hlast)]
          simp
      · have hne : ¬((⟨n - 1, by omega⟩ : Fin n) = i ∧ (⟨n - 2, by omega⟩ : Fin n) = j) := by
          rintro ⟨h1, h2⟩
          have h1' : n - 1 = i.1 := congrArg Fin.val h1
          have h2' : n - 2 = j.1 := congrArg Fin.val h2
          omega
        simp [hij, hsup, hsub, hne]

/-- Bridge identifying the superdiagonal block `B_1 = B + e ε_{n,n-1}` under `phiBC` with
`reflexRightTridiag w.sw w.s w.se n` for `2 ≤ n`. -/
theorem phiSupBlock_eq_reflexRightTridiag {R : Type*} [Semiring R] (w : MooreRule R)
    {n : ℕ} (hn : 2 ≤ n) :
    blockB w n + w.se • unitMat R ⟨n - 1, by omega⟩ ⟨n - 2, by omega⟩ =
      reflexRightTridiag w.sw w.s w.se n := by
  ext i j
  have hi := i.isLt
  have hj := j.isLt
  rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, blockB_apply, unitMat_apply,
    reflexRightTridiag_apply]
  by_cases hij : i = j
  · subst hij
    have hne : ¬((⟨n - 1, by omega⟩ : Fin n) = i ∧ (⟨n - 2, by omega⟩ : Fin n) = i) := by
      rintro ⟨h1, h2⟩
      have h1' : n - 1 = i.1 := congrArg Fin.val h1
      have h2' : n - 2 = i.1 := congrArg Fin.val h2
      omega
    simp [hne]
  · by_cases hsup : i.1 + 1 = j.1
    · have hne : ¬((⟨n - 1, by omega⟩ : Fin n) = i ∧ (⟨n - 2, by omega⟩ : Fin n) = j) := by
        rintro ⟨h1, _⟩
        have h1' : n - 1 = i.1 := congrArg Fin.val h1
        omega
      simp [hij, hsup, hne]
    · by_cases hsub : i.1 = j.1 + 1
      · by_cases hlast : i.1 + 1 = n
        · have hm_eq : (⟨n - 1, by omega⟩ : Fin n) = i ∧ (⟨n - 2, by omega⟩ : Fin n) = j :=
            ⟨Fin.ext (by dsimp; omega), Fin.ext (by dsimp; omega)⟩
          rw [ite_eq_right_iff.mpr (fun h1 ↦ absurd h1 hij),
            ite_eq_right_iff.mpr (fun h1 ↦ absurd h1 hsup),
            ite_eq_left_iff.mpr (fun h1 ↦ absurd hsub h1),
            ite_eq_left_iff.mpr (fun h1 ↦ absurd hm_eq h1),
            ite_eq_right_iff.mpr (fun h1 ↦ absurd h1 hij),
            ite_eq_right_iff.mpr (fun h1 ↦ absurd h1 hsup),
            ite_eq_left_iff.mpr (fun h1 ↦ absurd hsub h1),
            ite_eq_left_iff.mpr (fun h1 ↦ absurd hlast h1)]
          simp
        · have hne : ¬((⟨n - 1, by omega⟩ : Fin n) = i ∧ (⟨n - 2, by omega⟩ : Fin n) = j) := by
            rintro ⟨h1, _⟩
            have h1' : n - 1 = i.1 := congrArg Fin.val h1
            omega
          rw [ite_eq_right_iff.mpr (fun h1 ↦ absurd h1 hij),
            ite_eq_right_iff.mpr (fun h1 ↦ absurd h1 hsup),
            ite_eq_left_iff.mpr (fun h1 ↦ absurd hsub h1),
            ite_eq_right_iff.mpr (fun h1 ↦ absurd h1 hne),
            ite_eq_right_iff.mpr (fun h1 ↦ absurd h1 hij),
            ite_eq_right_iff.mpr (fun h1 ↦ absurd h1 hsup),
            ite_eq_left_iff.mpr (fun h1 ↦ absurd hsub h1),
            ite_eq_right_iff.mpr (fun h1 ↦ absurd h1 hlast)]
          simp
      · have hne : ¬((⟨n - 1, by omega⟩ : Fin n) = i ∧ (⟨n - 2, by omega⟩ : Fin n) = j) := by
          rintro ⟨h1, h2⟩
          have h1' : n - 1 = i.1 := congrArg Fin.val h1
          have h2' : n - 2 = j.1 := congrArg Fin.val h2
          omega
        simp [hij, hsup, hsub, hne]

/-! ### Iterated trajectories and nilpotency under `d = f = 0` -/

/-- Flattening `t` iterations of `mooreStep` corresponds to left multiplication by the `t`-th
power of `ruleMatrix`. -/
theorem configToVec_iterate_mooreStep {R : Type*} [CommSemiring R] (m n : ℕ)
    (bc : BoundaryConfig) (w : MooreRule R) (t : ℕ) (C : Matrix (Fin m) (Fin n) R) :
    configToVec R m n ((mooreStep m n bc w)^[t] C) =
      (ruleMatrix m n bc w ^ t) *ᵥ configToVec R m n C := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ', Function.comp_apply, ← ruleMatrix_mulVec, ih,
      Matrix.mulVec_mulVec, pow_succ']

/-- `ruleMatrix` vanishes at power `t` if and only if every initial grid configuration reaches `0`
in `t` steps of `mooreStep`. -/
theorem ruleMatrix_pow_eq_zero_iff_iterate_mooreStep {R : Type*} [CommSemiring R] (m n : ℕ)
    (bc : BoundaryConfig) (w : MooreRule R) (t : ℕ) :
    ruleMatrix m n bc w ^ t = 0 ↔
      ∀ C : Matrix (Fin m) (Fin n) R, (mooreStep m n bc w)^[t] C = 0 := by
  constructor
  · intro hpow C
    apply (configToVec R m n).injective
    rw [configToVec_iterate_mooreStep, hpow, Matrix.zero_mulVec, map_zero]
  · intro hiter
    ext k l
    have hC := hiter (Matrix.single l.divNat l.modNat 1)
    have hvec := congrArg (fun v ↦ v k)
      (configToVec_iterate_mooreStep m n bc w t (Matrix.single l.divNat l.modNat 1))
    rw [hC, map_zero, Pi.zero_apply, configToVec_single,
      show finProdFinEquiv (l.divNat, l.modNat) = l from finProdFinEquiv.right_inv l,
      Matrix.mulVec_single_one] at hvec
    exact hvec.symm

/-- If `ruleMatrix m n bc w` is nilpotent, every initial configuration eventually converges to the
zero configuration in finitely many steps. -/
theorem exists_iterate_mooreStep_eq_zero_of_isNilpotent {R : Type*} [CommSemiring R] {m n : ℕ}
    {bc : BoundaryConfig} {w : MooreRule R} (hnil : IsNilpotent (ruleMatrix m n bc w)) :
    ∃ k : ℕ, ∀ C : Matrix (Fin m) (Fin n) R, (mooreStep m n bc w)^[k] C = 0 := by
  rcases hnil with ⟨k, hk⟩
  exact ⟨k, (ruleMatrix_pow_eq_zero_iff_iterate_mooreStep m n bc w k).mp hk⟩

/-- Under `phiBC` and the von Neumann specialization with `d = f = 0`, the transition matrix
`ruleMatrix m n phiBC (MooreRule.vonNeumann b 0 0 h)` is strictly lower triangular for all grid
dimensions `m, n : ℕ`. -/
theorem ruleMatrix_phiBC_vonNeumann_zero_zero_apply_of_le {R : Type*} [CommSemiring R]
    (m n : ℕ) (b h : R) {k l : Fin (m * n)} (hkl : k ≤ l) :
    ruleMatrix m n phiBC (MooreRule.vonNeumann b 0 0 h) k l = 0 := by
  have hk_eq : k.modNat.1 + n * k.divNat.1 = k.1 := Nat.mod_add_div k.1 n
  have hl_eq : l.modNat.1 + n * l.divNat.1 = l.1 := Nat.mod_add_div l.1 n
  have hkl_val : k.1 ≤ l.1 := hkl
  rw [ruleMatrix_apply, mooreStep_single_row]
  simp only [MooreRule.vonNeumann_nw, MooreRule.vonNeumann_n, MooreRule.vonNeumann_ne,
    MooreRule.vonNeumann_e, MooreRule.vonNeumann_se, MooreRule.vonNeumann_s,
    MooreRule.vonNeumann_sw, MooreRule.vonNeumann_w, ite_self, zero_add, add_zero]
  generalize k.divNat = ki, k.modNat = kj, l.divNat = li, l.modNat = lj at hk_eq hl_eq ⊢
  have hn_pos : 0 < n := Nat.pos_of_ne_zero fun hn0 ↦ by
    have := kj.isLt; omega
  have hnorth :
      ghostResolve m n phiBC ((ki : ℤ) - 1) (kj : ℤ) ≠ some (li, lj) := by
    by_cases hi0 : ki.1 = 0
    · rw [show ((ki : ℤ) - 1) = -1 by omega, ghostResolve_top, phiBC_top,
        axisResolve_neg_one_null]
      simp
    · let i₀ : Fin m := ⟨ki.1 - 1, by have := ki.isLt; omega⟩
      have hi_cast : ((ki : ℤ) - 1) = (i₀ : ℤ) :=
        (Int.ofNat_sub (Nat.pos_of_ne_zero hi0)).symm
      rw [hi_cast, ghostResolve_coe]
      intro heq
      have hpair := Option.some.inj heq
      have hi'_val : ki.1 - 1 = li.1 := congrArg Fin.val (congrArg Prod.fst hpair)
      have hj'_val : kj.1 = lj.1 := congrArg Fin.val (congrArg Prod.snd hpair)
      have hlt : n * li.1 < n * ki.1 :=
        Nat.mul_lt_mul_of_pos_left (by omega) hn_pos
      omega
  have hwest :
      ghostResolve m n phiBC (ki : ℤ) ((kj : ℤ) - 1) ≠ some (li, lj) := by
    by_cases hj0 : kj.1 = 0
    · rw [show ((kj : ℤ) - 1) = -1 by omega, ghostResolve_left, phiBC_left,
        axisResolve_neg_one_null]
      simp
    · let j₀ : Fin n := ⟨kj.1 - 1, by have := kj.isLt; omega⟩
      have hj_cast : ((kj : ℤ) - 1) = (j₀ : ℤ) :=
        (Int.ofNat_sub (Nat.pos_of_ne_zero hj0)).symm
      rw [hj_cast, ghostResolve_coe]
      intro heq
      have hpair := Option.some.inj heq
      have hi'_val : ki.1 = li.1 := congrArg Fin.val (congrArg Prod.fst hpair)
      have hj'_val : kj.1 - 1 = lj.1 := congrArg Fin.val (congrArg Prod.snd hpair)
      have hmul : n * ki.1 = n * li.1 := congrArg (n * ·) hi'_val
      omega
  rw [ite_eq_right_iff.mpr (fun h1 ↦ absurd h1 hnorth),
    ite_eq_right_iff.mpr (fun h2 ↦ absurd h2 hwest), add_zero]

/-- Sharp power bound `(T_R^φ)^(m * n) = 0` for the von Neumann rule with `d = f = 0` under
`phiBC`. -/
theorem ruleMatrix_phiBC_vonNeumann_zero_zero_pow_eq_zero {R : Type*} [CommSemiring R]
    (m n : ℕ) (b h : R) :
    ruleMatrix m n phiBC (MooreRule.vonNeumann b 0 0 h) ^ (m * n) = 0 := by
  have hstrict :
      (ruleMatrix m n phiBC (MooreRule.vonNeumann b 0 0 h)).IsStrictlyBlockTriangular
        OrderDual.toDual := by
    intro k l hnotlt
    have hkl : k ≤ l := not_lt.mp hnotlt
    exact ruleMatrix_phiBC_vonNeumann_zero_zero_apply_of_le m n b h hkl
  simpa [Fintype.card_fin] using hstrict.pow_card_eq_zero

/-- Nilpotency of `ruleMatrix m n phiBC (MooreRule.vonNeumann b 0 0 h)` (`d = f = 0`). -/
theorem isNilpotent_ruleMatrix_phiBC_vonNeumann_zero_zero {R : Type*} [CommSemiring R]
    (m n : ℕ) (b h : R) :
    IsNilpotent (ruleMatrix m n phiBC (MooreRule.vonNeumann b 0 0 h)) :=
  ⟨m * n, ruleMatrix_phiBC_vonNeumann_zero_zero_pow_eq_zero m n b h⟩

/-- Every initial `m × n` configuration converges to `0` after `m * n` steps under `phiBC` and
`MooreRule.vonNeumann b 0 0 h`. -/
theorem iterate_mooreStep_phiBC_vonNeumann_zero_zero {R : Type*} [CommSemiring R]
    (m n : ℕ) (b h : R) (C : Matrix (Fin m) (Fin n) R) :
    (mooreStep m n phiBC (MooreRule.vonNeumann b 0 0 h))^[m * n] C = 0 :=
  (ruleMatrix_pow_eq_zero_iff_iterate_mooreStep m n phiBC
    (MooreRule.vonNeumann b 0 0 h) (m * n)).mp
    (ruleMatrix_phiBC_vonNeumann_zero_zero_pow_eq_zero m n b h) C

/-! ### Fixed-point sets and block-tridiagonal structure of `T_R^φ - I` -/

/-- Set of flattened fixed-point configurations `{x | T_R x = x}` of the linear cellular
automaton. -/
def fixedPoints {R : Type*} [CommSemiring R] (m n : ℕ) (bc : BoundaryConfig)
    (w : MooreRule R) : Set (Fin (m * n) → R) :=
  {x | ruleMatrix m n bc w *ᵥ x = x}

theorem fixedPoints_def {R : Type*} [CommSemiring R] (m n : ℕ) (bc : BoundaryConfig)
    (w : MooreRule R) :
    fixedPoints m n bc w = {x | ruleMatrix m n bc w *ᵥ x = x} := by rfl

@[simp]
theorem mem_fixedPoints_iff {R : Type*} [CommSemiring R] {m n : ℕ} {bc : BoundaryConfig}
    {w : MooreRule R} {x : Fin (m * n) → R} :
    x ∈ fixedPoints m n bc w ↔ ruleMatrix m n bc w *ᵥ x = x := Iff.rfl

/-- The zero configuration vector is always a fixed point of `ruleMatrix`. -/
theorem zero_mem_fixedPoints {R : Type*} [CommSemiring R] (m n : ℕ) (bc : BoundaryConfig)
    (w : MooreRule R) : (0 : Fin (m * n) → R) ∈ fixedPoints m n bc w := by
  simp

/-- Flattened configuration `configToVec R m n C` is a fixed point if and only if
`mooreStep m n bc w C = C`. -/
theorem configToVec_mem_fixedPoints_iff {R : Type*} [CommSemiring R] {m n : ℕ}
    (bc : BoundaryConfig) (w : MooreRule R) (C : Matrix (Fin m) (Fin n) R) :
    configToVec R m n C ∈ fixedPoints m n bc w ↔ mooreStep m n bc w C = C := by
  rw [mem_fixedPoints_iff, ruleMatrix_mulVec, (configToVec R m n).injective.eq_iff]

/-- Over a commutative ring, `x ∈ fixedPoints m n bc w` is equivalent to the homogeneous linear
system `(ruleMatrix m n bc w - 1) *ᵥ x = 0`. -/
theorem mem_fixedPoints_iff_sub_one_mulVec_eq_zero {R : Type*} [CommRing R] {m n : ℕ}
    {bc : BoundaryConfig} {w : MooreRule R} {x : Fin (m * n) → R} :
    x ∈ fixedPoints m n bc w ↔ (ruleMatrix m n bc w - 1) *ᵥ x = 0 := by
  rw [mem_fixedPoints_iff, Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero]

/-- Over any commutative ring, if `det(ruleMatrix m n bc w - 1)` is a unit, then `0` is the unique
fixed point. -/
theorem fixedPoints_eq_singleton_zero_of_isUnit_det {R : Type*} [CommRing R] {m n : ℕ}
    {bc : BoundaryConfig} {w : MooreRule R}
    (hdet : IsUnit (ruleMatrix m n bc w - 1).det) :
    fixedPoints m n bc w = {0} := by
  ext x
  rw [mem_fixedPoints_iff_sub_one_mulVec_eq_zero, Set.mem_singleton_iff]
  constructor
  · intro hx
    have hadj :
        (ruleMatrix m n bc w - 1).adjugate *ᵥ ((ruleMatrix m n bc w - 1) *ᵥ x) = 0 := by
      rw [hx, Matrix.mulVec_zero]
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at hadj
    exact hdet.smul_eq_zero.mp hadj
  · rintro rfl
    exact Matrix.mulVec_zero _

/-- Over an integral domain, if `det(ruleMatrix m n bc w - 1) ≠ 0`, then `0` is the unique fixed
point. -/
theorem fixedPoints_eq_singleton_zero_of_det_ne_zero {R : Type*} [CommRing R] [IsDomain R]
    {m n : ℕ} {bc : BoundaryConfig} {w : MooreRule R}
    (hdet : (ruleMatrix m n bc w - 1).det ≠ 0) :
    fixedPoints m n bc w = {0} := by
  ext x
  rw [mem_fixedPoints_iff_sub_one_mulVec_eq_zero, Set.mem_singleton_iff]
  constructor
  · intro hx
    have hadj :
        (ruleMatrix m n bc w - 1).adjugate *ᵥ ((ruleMatrix m n bc w - 1) *ᵥ x) = 0 := by
      rw [hx, Matrix.mulVec_zero]
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at hadj
    ext k
    exact (mul_eq_zero.mp (congrFun hadj k)).resolve_left hdet
  · rintro rfl
    exact Matrix.mulVec_zero _

private theorem ghostResolve_phiBC_east_ne_of_row_ne {m n : ℕ} {bi bj : Fin m} (hne : bi ≠ bj)
    (ri rj : Fin n) :
    ghostResolve m n phiBC (bi : ℤ) ((ri : ℤ) + 1) ≠ some (bj, rj) := by
  by_cases hrin : ri.1 + 1 = n
  · rw [show ((ri : ℤ) + 1) = (n : ℤ) by have := ri.isLt; omega, ghostResolve_right]
    cases axisResolve phiBC.right n n with
    | none => simp
    | some c =>
      simp only [Option.map_some, ne_eq, Option.some.injEq, Prod.mk.injEq]
      exact fun h ↦ hne h.1
  · let ri' : Fin n := ⟨ri.1 + 1, by have := ri.isLt; omega⟩
    rw [show ((ri : ℤ) + 1) = (ri' : ℤ) from (Nat.cast_succ ri.1).symm, ghostResolve_coe]
    exact fun h ↦ hne (Prod.mk.inj (Option.some.inj h)).1

private theorem ghostResolve_phiBC_west_ne_of_row_ne {m n : ℕ} {bi bj : Fin m} (hne : bi ≠ bj)
    (ri rj : Fin n) :
    ghostResolve m n phiBC (bi : ℤ) ((ri : ℤ) - 1) ≠ some (bj, rj) := by
  by_cases hri0 : ri.1 = 0
  · rw [show ((ri : ℤ) - 1) = -1 by omega, ghostResolve_left, phiBC_left,
      axisResolve_neg_one_null]
    simp
  · let ri' : Fin n := ⟨ri.1 - 1, by have := ri.isLt; omega⟩
    rw [show ((ri : ℤ) - 1) = (ri' : ℤ) from (Int.ofNat_sub (Nat.pos_of_ne_zero hri0)).symm,
      ghostResolve_coe]
    exact fun h ↦ hne (Prod.mk.inj (Option.some.inj h)).1

private theorem phiBC_east_west_row {R : Type*} [AddCommMonoid R] {m n : ℕ} (hn : 2 ≤ n)
    (d h : R) (bi : Fin m) (ri rj : Fin n) :
    (if ghostResolve m n phiBC (bi : ℤ) ((ri : ℤ) + 1) = some (bi, rj) then d else 0) +
      (if ghostResolve m n phiBC (bi : ℤ) ((ri : ℤ) - 1) = some (bi, rj) then h else 0) =
      reflexRightTridiag h 0 d n ri rj := by
  rw [reflexRightTridiag_apply]
  have hri := ri.isLt
  have hrj := rj.isLt
  by_cases hrij : ri = rj
  · subst hrij
    have hE : ghostResolve m n phiBC (bi : ℤ) ((ri : ℤ) + 1) ≠ some (bi, ri) := by
      by_cases hrin : ri.1 + 1 = n
      · rw [show ((ri : ℤ) + 1) = (n : ℤ) by omega, ghostResolve_right, phiBC_right,
          axisResolve_length_reflexive (by omega)]
        intro heq
        have h1 : n - 2 = ri.1 := congrArg (fun p ↦ p.2.1) (Option.some.inj heq)
        omega
      · let ri' : Fin n := ⟨ri.1 + 1, by omega⟩
        rw [show ((ri : ℤ) + 1) = (ri' : ℤ) from (Nat.cast_succ ri.1).symm, ghostResolve_coe]
        intro heq
        have h1 : ri.1 + 1 = ri.1 := congrArg (fun p ↦ p.2.1) (Option.some.inj heq)
        omega
    have hW : ghostResolve m n phiBC (bi : ℤ) ((ri : ℤ) - 1) ≠ some (bi, ri) := by
      by_cases hri0 : ri.1 = 0
      · rw [show ((ri : ℤ) - 1) = -1 by omega, ghostResolve_left, phiBC_left,
          axisResolve_neg_one_null]
        simp
      · let ri' : Fin n := ⟨ri.1 - 1, by omega⟩
        rw [show ((ri : ℤ) - 1) = (ri' : ℤ) from (Int.ofNat_sub (Nat.pos_of_ne_zero hri0)).symm,
          ghostResolve_coe]
        intro heq
        have h1 : ri.1 - 1 = ri.1 := congrArg (fun p ↦ p.2.1) (Option.some.inj heq)
        omega
    rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc hE),
      ite_eq_right_iff.mpr (fun hc ↦ absurd hc hW)]
    simp
  · by_cases hsup : ri.1 + 1 = rj.1
    · let ri' : Fin n := ⟨ri.1 + 1, by omega⟩
      have hE : ghostResolve m n phiBC (bi : ℤ) ((ri : ℤ) + 1) = some (bi, rj) := by
        rw [show ((ri : ℤ) + 1) = (ri' : ℤ) from (Nat.cast_succ ri.1).symm, ghostResolve_coe]
        exact congrArg (fun x ↦ some (bi, x)) (Fin.ext hsup)
      have hW : ghostResolve m n phiBC (bi : ℤ) ((ri : ℤ) - 1) ≠ some (bi, rj) := by
        by_cases hri0 : ri.1 = 0
        · rw [show ((ri : ℤ) - 1) = -1 by omega, ghostResolve_left, phiBC_left,
            axisResolve_neg_one_null]
          simp
        · let ri'' : Fin n := ⟨ri.1 - 1, by omega⟩
          rw [show ((ri : ℤ) - 1) = (ri'' : ℤ) from
              (Int.ofNat_sub (Nat.pos_of_ne_zero hri0)).symm,
            ghostResolve_coe]
          intro heq
          have h1 : ri.1 - 1 = rj.1 := congrArg (fun p ↦ p.2.1) (Option.some.inj heq)
          omega
      simp [hrij, hsup, hE, hW]
    · by_cases hsub : ri.1 = rj.1 + 1
      · let ri'' : Fin n := ⟨ri.1 - 1, by omega⟩
        have hW : ghostResolve m n phiBC (bi : ℤ) ((ri : ℤ) - 1) = some (bi, rj) := by
          rw [show ((ri : ℤ) - 1) = (ri'' : ℤ) from
              (Int.ofNat_sub (m := 1) (n := ri.1) (by omega)).symm,
            ghostResolve_coe]
          exact congrArg (fun x ↦ some (bi, x)) (Fin.ext (by change ri.1 - 1 = rj.1; omega))
        by_cases hlast : ri.1 + 1 = n
        · have hE : ghostResolve m n phiBC (bi : ℤ) ((ri : ℤ) + 1) = some (bi, rj) := by
            rw [show ((ri : ℤ) + 1) = (n : ℤ) by omega, ghostResolve_right, phiBC_right,
              axisResolve_length_reflexive (by omega)]
            exact congrArg (fun x ↦ some (bi, x)) (Fin.ext (by change n - 2 = rj.1; omega))
          rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hE hn),
            ite_eq_left_iff.mpr (fun hn ↦ absurd hW hn),
            ite_eq_right_iff.mpr (fun h1 ↦ absurd h1 hrij),
            ite_eq_right_iff.mpr (fun h1 ↦ absurd h1 hsup),
            ite_eq_left_iff.mpr (fun hn ↦ absurd hsub hn),
            ite_eq_left_iff.mpr (fun hn ↦ absurd hlast hn), add_comm]
        · have hE : ghostResolve m n phiBC (bi : ℤ) ((ri : ℤ) + 1) ≠ some (bi, rj) := by
            let ri' : Fin n := ⟨ri.1 + 1, by omega⟩
            rw [show ((ri : ℤ) + 1) = (ri' : ℤ) from (Nat.cast_succ ri.1).symm, ghostResolve_coe]
            intro heq
            have h1 : ri.1 + 1 = rj.1 := congrArg (fun p ↦ p.2.1) (Option.some.inj heq)
            omega
          rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc hE),
            ite_eq_left_iff.mpr (fun hn ↦ absurd hW hn),
            ite_eq_right_iff.mpr (fun h1 ↦ absurd h1 hrij),
            ite_eq_right_iff.mpr (fun h1 ↦ absurd h1 hsup),
            ite_eq_left_iff.mpr (fun hn ↦ absurd hsub hn),
            ite_eq_right_iff.mpr (fun h1 ↦ absurd h1 hlast), zero_add]
      · have hE : ghostResolve m n phiBC (bi : ℤ) ((ri : ℤ) + 1) ≠ some (bi, rj) := by
          by_cases hrin : ri.1 + 1 = n
          · rw [show ((ri : ℤ) + 1) = (n : ℤ) by omega, ghostResolve_right, phiBC_right,
              axisResolve_length_reflexive (by omega)]
            intro heq
            have h1 : n - 2 = rj.1 := congrArg (fun p ↦ p.2.1) (Option.some.inj heq)
            omega
          · let ri' : Fin n := ⟨ri.1 + 1, by omega⟩
            rw [show ((ri : ℤ) + 1) = (ri' : ℤ) from (Nat.cast_succ ri.1).symm, ghostResolve_coe]
            intro heq
            have h1 : ri.1 + 1 = rj.1 := congrArg (fun p ↦ p.2.1) (Option.some.inj heq)
            omega
        have hW : ghostResolve m n phiBC (bi : ℤ) ((ri : ℤ) - 1) ≠ some (bi, rj) := by
          by_cases hri0 : ri.1 = 0
          · rw [show ((ri : ℤ) - 1) = -1 by omega, ghostResolve_left, phiBC_left,
              axisResolve_neg_one_null]
            simp
          · let ri'' : Fin n := ⟨ri.1 - 1, by omega⟩
            rw [show ((ri : ℤ) - 1) = (ri'' : ℤ) from
                (Int.ofNat_sub (Nat.pos_of_ne_zero hri0)).symm,
              ghostResolve_coe]
            intro heq
            have h1 : ri.1 - 1 = rj.1 := congrArg (fun p ↦ p.2.1) (Option.some.inj heq)
            omega
        simp [hrij, hsup, hsub, hE, hW]

private theorem mooreStep_phiBC_vonNeumann_single {R : Type*} [Semiring R] {m n : ℕ}
    (hm : 2 ≤ m) (hn : 2 ≤ n) (b d f h : R) (bi bj : Fin m) (ri rj : Fin n) :
    mooreStep m n phiBC (MooreRule.vonNeumann b d f h) (Matrix.single bj rj 1) bi ri =
      blockTridiagBlocks m n
        (reflexRightTridiag h 0 d n) (f • 1)
        (b • 1) (reflexRightTridiag h 0 d n) (f • 1)
        ((b + f) • 1) (reflexRightTridiag h 0 d n) 0 0 bi bj ri rj := by
  have hbi := bi.isLt
  have hbj := bj.isLt
  rw [mooreStep_single_row]
  simp only [MooreRule.vonNeumann_nw, MooreRule.vonNeumann_n, MooreRule.vonNeumann_ne,
    MooreRule.vonNeumann_e, MooreRule.vonNeumann_se, MooreRule.vonNeumann_s,
    MooreRule.vonNeumann_sw, MooreRule.vonNeumann_w, ite_self, zero_add, add_zero]
  by_cases hbibj : bi = bj
  · subst hbibj
    have hN : ghostResolve m n phiBC ((bi : ℤ) - 1) (ri : ℤ) ≠ some (bi, rj) := by
      by_cases hbi0 : bi.1 = 0
      · rw [show ((bi : ℤ) - 1) = -1 by omega, ghostResolve_top, phiBC_top,
          axisResolve_neg_one_null]
        simp
      · let bi' : Fin m := ⟨bi.1 - 1, by omega⟩
        rw [show ((bi : ℤ) - 1) = (bi' : ℤ) from (Int.ofNat_sub (Nat.pos_of_ne_zero hbi0)).symm,
          ghostResolve_coe]
        intro heq
        have h1 : bi.1 - 1 = bi.1 := congrArg (fun p ↦ p.1.1) (Option.some.inj heq)
        omega
    have hS : ghostResolve m n phiBC ((bi : ℤ) + 1) (ri : ℤ) ≠ some (bi, rj) := by
      by_cases hbim : bi.1 + 1 = m
      · rw [show ((bi : ℤ) + 1) = (m : ℤ) by omega, ghostResolve_bottom, phiBC_bottom,
          axisResolve_length_reflexive (by omega)]
        intro heq
        have h1 : m - 2 = bi.1 := congrArg (fun p ↦ p.1.1) (Option.some.inj heq)
        omega
      · let bi' : Fin m := ⟨bi.1 + 1, by omega⟩
        rw [show ((bi : ℤ) + 1) = (bi' : ℤ) from (Nat.cast_succ bi.1).symm, ghostResolve_coe]
        intro heq
        have h1 : bi.1 + 1 = bi.1 := congrArg (fun p ↦ p.1.1) (Option.some.inj heq)
        omega
    rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc hN),
      ite_eq_right_iff.mpr (fun hc ↦ absurd hc hS),
      zero_add, add_zero, phiBC_east_west_row hn d h bi ri rj, blockTridiagBlocks_def]
    split_ifs <;> first | rfl | (exfalso; omega)
  · have hbibj_val : bi.1 ≠ bj.1 := fun h1 ↦ hbibj (Fin.ext h1)
    rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc
          (ghostResolve_phiBC_east_ne_of_row_ne hbibj ri rj)),
      ite_eq_right_iff.mpr (fun hc ↦ absurd hc
        (ghostResolve_phiBC_west_ne_of_row_ne hbibj ri rj)),
      add_zero, add_zero]
    by_cases hbi0 : bi.1 = 0
    · rw [show ((bi : ℤ) - 1) = -1 by omega, ghostResolve_top, phiBC_top,
        axisResolve_neg_one_null]
      let oneRow : Fin m := ⟨1, by omega⟩
      rw [show ((bi : ℤ) + 1) = (oneRow : ℤ) by change (bi.1 : ℤ) + 1 = (1 : ℕ); omega,
        ghostResolve_coe]
      by_cases hbj1 : bj.1 = 1
      · rw [blockTridiagBlocks_zero_one _ _ _ _ _ _ _ _ _ hbi0 hbj1]
        have hbj_eq : oneRow = bj := Fin.ext hbj1.symm
        rw [hbj_eq]
        by_cases hrij : ri = rj <;> simp [hrij]
      · rw [blockTridiagBlocks_def]
        have hbj0 : bj.1 ≠ 0 := by omega
        have hne_pair : some (oneRow, ri) ≠ some (bj, rj) := by
          intro heq
          have h1 : 1 = bj.1 := congrArg (fun p ↦ p.1.1) (Option.some.inj heq)
          omega
        rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hbi0 hn),
          ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hbj0),
          ite_eq_right_iff.mpr (fun h1 ↦ absurd h1 hbj1),
          ite_self, Matrix.zero_apply,
          ite_eq_right_iff.mpr (fun hc ↦ absurd hc hne_pair)]
        simp
    · by_cases hbim : bi.1 + 1 = m
      · let prevRow : Fin m := ⟨m - 2, by omega⟩
        rw [show ((bi : ℤ) - 1) = (prevRow : ℤ) by
            change (bi.1 : ℤ) - 1 = ((m - 2 : ℕ) : ℤ); omega,
          ghostResolve_coe,
          show ((bi : ℤ) + 1) = (m : ℤ) by omega, ghostResolve_bottom, phiBC_bottom,
          axisResolve_length_reflexive (by omega), Option.map_some]
        change (if some (prevRow, ri) = some (bj, rj) then b else 0) +
            (if some (prevRow, ri) = some (bj, rj) then f else 0) = _
        by_cases hbjm2 : bj.1 + 2 = m
        · rw [blockTridiagBlocks_last_prev _ _ _ _ _ _ _ _ _ (by omega) hbim hbjm2]
          have hbj_eq : prevRow = bj := Fin.ext (by change m - 2 = bj.1; omega)
          rw [hbj_eq]
          by_cases hrij : ri = rj <;> simp [hrij]
        · rw [blockTridiagBlocks_def]
          have hbjm1 : bj.1 + 1 ≠ m := by omega
          have hne_pair : some (prevRow, ri) ≠ some (bj, rj) := by
            intro heq
            have h1 : m - 2 = bj.1 := congrArg (fun p ↦ p.1.1) (Option.some.inj heq)
            omega
          rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hbi0),
            ite_eq_left_iff.mpr (fun hm' ↦ absurd hbim hm'),
            ite_eq_right_iff.mpr (fun hm1 ↦ absurd hm1 hbjm1),
            ite_eq_right_iff.mpr (fun hm2 ↦ absurd hm2 hbjm2),
            ite_self, Matrix.zero_apply,
            ite_eq_right_iff.mpr (fun hc ↦ absurd hc hne_pair),
            ite_eq_right_iff.mpr (fun hc ↦ absurd hc hne_pair), add_zero]
      · let prevRow : Fin m := ⟨bi.1 - 1, by omega⟩
        let nextRow : Fin m := ⟨bi.1 + 1, by omega⟩
        rw [show ((bi : ℤ) - 1) = (prevRow : ℤ) from
            (Int.ofNat_sub (Nat.pos_of_ne_zero hbi0)).symm, ghostResolve_coe,
          show ((bi : ℤ) + 1) = (nextRow : ℤ) from (Nat.cast_succ bi.1).symm, ghostResolve_coe]
        by_cases hbjsub : bj.1 + 1 = bi.1
        · rw [blockTridiagBlocks_mid_sub _ _ _ _ _ _ _ _ _ hbim hbjsub]
          have hprev : prevRow = bj := Fin.ext (by change bi.1 - 1 = bj.1; omega)
          have hnext : some (nextRow, ri) ≠ some (bj, rj) := by
            intro heq
            have h1 : bi.1 + 1 = bj.1 := congrArg (fun p ↦ p.1.1) (Option.some.inj heq)
            omega
          rw [hprev, ite_eq_right_iff.mpr (fun hc ↦ absurd hc hnext), add_zero]
          by_cases hrij : ri = rj <;> simp [hrij]
        · by_cases hbjsup : bi.1 + 1 = bj.1
          · rw [blockTridiagBlocks_mid_sup _ _ _ _ _ _ _ _ _ hbi0 hbim hbjsup]
            have hnext : nextRow = bj := Fin.ext hbjsup
            have hprev : some (prevRow, ri) ≠ some (bj, rj) := by
              intro heq
              have h1 : bi.1 - 1 = bj.1 := congrArg (fun p ↦ p.1.1) (Option.some.inj heq)
              omega
            rw [hnext, ite_eq_right_iff.mpr (fun hc ↦ absurd hc hprev), zero_add]
            by_cases hrij : ri = rj <;> simp [hrij]
          · rw [blockTridiagBlocks_mid_zero _ _ _ _ _ _ _ _ _ hbi0 hbim hbjsub
              (Ne.symm hbibj_val) hbjsup, Matrix.zero_apply]
            have hprev : some (prevRow, ri) ≠ some (bj, rj) := by
              intro heq
              have h1 : bi.1 - 1 = bj.1 := congrArg (fun p ↦ p.1.1) (Option.some.inj heq)
              omega
            have hnext : some (nextRow, ri) ≠ some (bj, rj) := by
              intro heq
              have h1 : bi.1 + 1 = bj.1 := congrArg (fun p ↦ p.1.1) (Option.some.inj heq)
              omega
            rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc hprev),
              ite_eq_right_iff.mpr (fun hc ↦ absurd hc hnext), add_zero]

/-- Block-tridiagonal form of `ruleMatrix m n phiBC (MooreRule.vonNeumann b d f h)` for
`2 ≤ m`, `2 ≤ n`. -/
theorem ruleMatrix_phiBC_vonNeumann_eq_blockTridiagCorner {R : Type*} [CommSemiring R]
    {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (b d f h : R) :
    ruleMatrix m n phiBC (MooreRule.vonNeumann b d f h) =
      blockTridiagCorner m n
        (reflexRightTridiag h 0 d n) (f • 1)
        (b • 1) (reflexRightTridiag h 0 d n) (f • 1)
        ((b + f) • 1) (reflexRightTridiag h 0 d n) 0 0 :=
  (ruleMatrix_eq_blockTridiagCorner_iff phiBC _ _ _ _ _ _ _ _ _ _).mpr
    (mooreStep_phiBC_vonNeumann_single hm hn b d f h)

/-- Block-tridiagonal form of `ruleMatrix m n phiBC (MooreRule.vonNeumann b d f h) - 1` for
`2 ≤ m`, `2 ≤ n`. -/
theorem ruleMatrix_phiBC_vonNeumann_sub_one_eq_blockTridiagCorner {R : Type*} [CommRing R]
    {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (b d f h : R) :
    ruleMatrix m n phiBC (MooreRule.vonNeumann b d f h) - 1 =
      blockTridiagCorner m n
        (reflexRightTridiag h (-1) d n) (f • 1)
        (b • 1) (reflexRightTridiag h (-1) d n) (f • 1)
        ((b + f) • 1) (reflexRightTridiag h (-1) d n) 0 0 := by
  rw [ruleMatrix_phiBC_vonNeumann_eq_blockTridiagCorner hm hn b d f h]
  ext k l
  rw [Matrix.sub_apply, blockTridiagCorner_apply, blockTridiagCorner_apply,
    ← blockMatrixOf_one m n, blockMatrixOf_apply]
  by_cases hdiv : k.divNat = l.divNat
  · rw [hdiv, blockTridiagBlocks_def, blockTridiagBlocks_def]
    split_ifs <;>
      first
      | rw [← Matrix.sub_apply, reflexRightTridiag_zero_sub_one]
      | (exfalso; omega)
  · have hdiv_val : k.divNat.1 ≠ l.divNat.1 := fun h1 ↦ hdiv (Fin.ext h1)
    simp only [hdiv, ↓reduceIte, Matrix.zero_apply, sub_zero]
    rw [blockTridiagBlocks_def, blockTridiagBlocks_def]
    split_ifs <;> first | rfl | (exfalso; omega)

/-- Lower block-triangularity of `ruleMatrix m n phiBC (MooreRule.vonNeumann b d 0 h) - 1` with
respect to row grouping `Fin.divNat`. -/
theorem isLowerBlockTriangularBy_ruleMatrix_phiBC_vonNeumann_zero_sub_one {R : Type*}
    [CommRing R] (m n : ℕ) (b d h : R) :
    (ruleMatrix m n phiBC (MooreRule.vonNeumann b d 0 h) - 1).IsLowerBlockTriangularBy
      Fin.divNat Fin.divNat := by
  intro k l hlt
  have hkl : k ≠ l := fun heq ↦ lt_irrefl _ (heq ▸ hlt)
  have hrow_ne : k.divNat ≠ l.divNat := ne_of_lt hlt
  rw [Matrix.sub_apply, Matrix.one_apply, ite_eq_right_iff.mpr (fun heq ↦ absurd heq hkl),
    sub_zero, ruleMatrix_apply, mooreStep_single_row]
  simp only [MooreRule.vonNeumann_nw, MooreRule.vonNeumann_n, MooreRule.vonNeumann_ne,
    MooreRule.vonNeumann_e, MooreRule.vonNeumann_se, MooreRule.vonNeumann_s,
    MooreRule.vonNeumann_sw, MooreRule.vonNeumann_w, ite_self, zero_add, add_zero]
  have hlt_val : k.divNat.1 < l.divNat.1 := hlt
  generalize k.divNat = ki, k.modNat = kj, l.divNat = li, l.modNat = lj at hrow_ne hlt_val ⊢
  have hN : ghostResolve m n phiBC ((ki : ℤ) - 1) (kj : ℤ) ≠ some (li, lj) := by
    by_cases hi0 : ki.1 = 0
    · rw [show ((ki : ℤ) - 1) = -1 by omega, ghostResolve_top, phiBC_top,
        axisResolve_neg_one_null]
      simp
    · let i₀ : Fin m := ⟨ki.1 - 1, by have := ki.isLt; omega⟩
      rw [show ((ki : ℤ) - 1) = (i₀ : ℤ) from (Int.ofNat_sub (Nat.pos_of_ne_zero hi0)).symm,
        ghostResolve_coe]
      intro heq
      have hi' : ki.1 - 1 = li.1 := congrArg (fun p ↦ p.1.1) (Option.some.inj heq)
      omega
  rw [ite_eq_right_iff.mpr (fun h1 ↦ absurd h1 hN),
    ite_eq_right_iff.mpr (fun h2 ↦ absurd h2
      (ghostResolve_phiBC_east_ne_of_row_ne hrow_ne kj lj)),
    ite_eq_right_iff.mpr (fun h3 ↦ absurd h3
      (ghostResolve_phiBC_west_ne_of_row_ne hrow_ne kj lj)),
    add_zero, add_zero]

/-- When `f = 0` and `2 ≤ n`, the determinant of
`ruleMatrix m n phiBC (MooreRule.vonNeumann b d 0 h) - 1` factors as
`(reflexRightTridiag h (-1) d n).det ^ m`. -/
theorem det_ruleMatrix_phiBC_vonNeumann_zero_sub_one {R : Type*} [CommRing R] (m : ℕ) {n : ℕ}
    (hn : 2 ≤ n) (b d h : R) :
    (ruleMatrix m n phiBC (MooreRule.vonNeumann b d 0 h) - 1).det =
      (reflexRightTridiag h (-1) d n).det ^ m := by
  let M := ruleMatrix m n phiBC (MooreRule.vonNeumann b d 0 h) - 1
  rw [(isLowerBlockTriangularBy_ruleMatrix_phiBC_vonNeumann_zero_sub_one m n b d h).det_eq_prod]
  have hblock : ∀ bi : Fin m,
      (M.diagFiberBlock Fin.divNat Fin.divNat bi).det =
        (reflexRightTridiag h (-1) d n).det := by
    intro bi
    let e : Fin n ≃ {k : Fin (m * n) // k.divNat = bi} :=
      { toFun := fun r ↦ ⟨finProdFinEquiv (bi, r), divNat_finProdFinEquiv bi r⟩
        invFun := fun k ↦ k.1.modNat
        left_inv := fun r ↦ modNat_finProdFinEquiv bi r
        right_inv := fun ⟨k, hk⟩ ↦ Subtype.ext <| by
          change finProdFinEquiv (bi, k.modNat) = k
          rw [← hk]
          exact finProdFinEquiv.right_inv k }
    have hre : (M.diagFiberBlock Fin.divNat Fin.divNat bi).reindex e.symm e.symm =
        reflexRightTridiag h (-1) d n := by
      ext ri rj
      change M (finProdFinEquiv (bi, ri)) (finProdFinEquiv (bi, rj)) =
        reflexRightTridiag h (-1) d n ri rj
      dsimp only [M]
      rw [Matrix.sub_apply, ruleMatrix_entry, Matrix.one_apply, mooreStep_single_row]
      simp only [finProdFinEquiv.apply_eq_iff_eq, Prod.mk.injEq, true_and,
        MooreRule.vonNeumann_nw, MooreRule.vonNeumann_n, MooreRule.vonNeumann_ne,
        MooreRule.vonNeumann_e, MooreRule.vonNeumann_se, MooreRule.vonNeumann_s,
        MooreRule.vonNeumann_sw, MooreRule.vonNeumann_w, ite_self, zero_add, add_zero]
      have hN : ghostResolve m n phiBC ((bi : ℤ) - 1) (ri : ℤ) ≠ some (bi, rj) := by
        by_cases hbi0 : bi.1 = 0
        · rw [show ((bi : ℤ) - 1) = -1 by omega, ghostResolve_top, phiBC_top,
            axisResolve_neg_one_null]
          simp
        · let bi' : Fin m := ⟨bi.1 - 1, by have := bi.isLt; omega⟩
          rw [show ((bi : ℤ) - 1) = (bi' : ℤ) from
              (Int.ofNat_sub (Nat.pos_of_ne_zero hbi0)).symm,
            ghostResolve_coe]
          intro heq
          have h1 : bi.1 - 1 = bi.1 := congrArg (fun p ↦ p.1.1) (Option.some.inj heq)
          omega
      rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc hN), zero_add,
        phiBC_east_west_row hn d h bi ri rj, ← reflexRightTridiag_zero_sub_one,
        Matrix.sub_apply, Matrix.one_apply]
    have hdet := congrArg Matrix.det hre
    rwa [Matrix.det_reindex_self] at hdet
  simp [M, hblock]

/-! ### Continuant reduction, binomial continuant formula, and determinant specializations -/

/-- Determinant of the `k × k` constant-parameter tridiagonal matrix with subdiagonal `sub`,
main diagonal `diag`, and superdiagonal `sup`. -/
def constTridiagDet {R : Type*} [CommRing R] (sub diag sup : R) (k : ℕ) : R :=
  (Matrix.tridiagonalMatrix (fun _ ↦ sub) (fun _ ↦ diag) (fun _ ↦ sup) k).det

theorem constTridiagDet_def {R : Type*} [CommRing R] (sub diag sup : R) (k : ℕ) :
    constTridiagDet sub diag sup k =
      (Matrix.tridiagonalMatrix (fun _ ↦ sub) (fun _ ↦ diag) (fun _ ↦ sup) k).det := by rfl

@[simp]
theorem constTridiagDet_zero {R : Type*} [CommRing R] (sub diag sup : R) :
    constTridiagDet sub diag sup 0 = 1 :=
  Matrix.det_tridiagonalMatrix_zero _ _ _

@[simp]
theorem constTridiagDet_one {R : Type*} [CommRing R] (sub diag sup : R) :
    constTridiagDet sub diag sup 1 = diag :=
  Matrix.det_tridiagonalMatrix_one _ _ _

/-- Three-term recurrence for `constTridiagDet`. -/
theorem constTridiagDet_add_two {R : Type*} [CommRing R] (sub diag sup : R) (k : ℕ) :
    constTridiagDet sub diag sup (k + 2) =
      diag * constTridiagDet sub diag sup (k + 1) -
        sub * sup * constTridiagDet sub diag sup k :=
  Matrix.det_tridiagonalMatrix_add_two _ _ _ k

/-- Identification of `constTridiagDet sub diag sup k` with the Lucas sequence
`LinearRecurrence.lucasU diag (sub * sup) (k + 1)`. -/
theorem constTridiagDet_eq_lucasU {R : Type*} [CommRing R] (sub diag sup : R) (k : ℕ) :
    constTridiagDet sub diag sup k = LinearRecurrence.lucasU diag (sub * sup) (k + 1) := by
  rw [constTridiagDet_def]
  refine Matrix.det_tridiagonalMatrix_eq_of_threeTerm
    (u := fun m ↦ LinearRecurrence.lucasU diag (sub * sup) (m + 1)) ?_ ?_ fun m _ ↦ ?_
  · simp
  · intro _; simp
  · rw [LinearRecurrence.lucasU_add_two]

@[simp]
theorem constTridiagDet_zero_right {R : Type*} [CommRing R] (sub diag : R) (k : ℕ) :
    constTridiagDet sub diag 0 k = diag ^ k := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k _ ih1 => rw [constTridiagDet_add_two, ih1]; ring

@[simp]
theorem constTridiagDet_zero_left {R : Type*} [CommRing R] (diag sup : R) (k : ℕ) :
    constTridiagDet 0 diag sup k = diag ^ k := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k _ ih1 => rw [constTridiagDet_add_two, ih1]; ring

/-- Telescoping step `Δ_{k+1} - sup * Δ_k = sub^(k+1)` when `diag = sub + sup`. -/
theorem constTridiagDet_add_succ_sub_mul {R : Type*} [CommRing R] (sub sup : R) (k : ℕ) :
    constTridiagDet sub (sub + sup) sup (k + 1) -
      sup * constTridiagDet sub (sub + sup) sup k = sub ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      constTridiagDet sub (sub + sup) sup (k + 2) -
          sup * constTridiagDet sub (sub + sup) sup (k + 1)
        = ((sub + sup) * constTridiagDet sub (sub + sup) sup (k + 1) -
            sub * sup * constTridiagDet sub (sub + sup) sup k) -
          sup * constTridiagDet sub (sub + sup) sup (k + 1) := by
            rw [constTridiagDet_add_two]
      _ = sub * (constTridiagDet sub (sub + sup) sup (k + 1) -
            sup * constTridiagDet sub (sub + sup) sup k) := by ring
      _ = sub ^ (k + 2) := by rw [ih]; ring

/-- Last-row expansion of `reflexRightTridiag sub diag sup (k + 2)` in terms of
`constTridiagDet`. -/
theorem det_reflexRightTridiag_add_two {R : Type*} [CommRing R] (sub diag sup : R) (k : ℕ) :
    (reflexRightTridiag sub diag sup (k + 2)).det =
      diag * constTridiagDet sub diag sup (k + 1) -
        sup * (sub + sup) * constTridiagDet sub diag sup k := by
  let a : ℕ → R := fun j ↦ if j = k then sub + sup else sub
  have heq_main :
      reflexRightTridiag sub diag sup (k + 2) =
        Matrix.tridiagonalMatrix a (fun _ ↦ diag) (fun _ ↦ sup) (k + 2) := by
    ext i j
    rw [reflexRightTridiag_apply, Matrix.tridiagonalMatrix_apply]
    have hi := i.isLt
    have hj := j.isLt
    by_cases hij : i = j
    · subst hij; simp
    · have hij_val : i.1 ≠ j.1 := fun h1 ↦ hij (Fin.ext h1)
      by_cases hsup : i.1 + 1 = j.1
      · simp [hij, hij_val, hsup]
      · by_cases hsub : i.1 = j.1 + 1
        · have hiff : (i.1 + 1 = k + 2) ↔ (j.1 = k) := by omega
          rw [ite_eq_right_iff.mpr (fun h1 ↦ absurd h1 hij),
            ite_eq_right_iff.mpr (fun h1 ↦ absurd h1 hij_val),
            ite_eq_right_iff.mpr (fun h1 ↦ absurd h1 hsup),
            ite_eq_right_iff.mpr (fun h1 ↦ absurd h1 hsup),
            ite_eq_left_iff.mpr (fun h1 ↦ absurd hsub h1),
            ite_eq_left_iff.mpr (fun h1 ↦ absurd hsub h1)]
          dsimp [a]
          by_cases hk : j.1 = k
          · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd (hiff.mpr hk) hn),
              ite_eq_left_iff.mpr (fun hn ↦ absurd hk hn)]
          · rw [ite_eq_right_iff.mpr (fun h1 ↦ absurd (hiff.mp h1) hk),
              ite_eq_right_iff.mpr (fun h1 ↦ absurd h1 hk)]
        · simp [hij, hij_val, hsup, hsub]
  have heq_sub : ∀ m ≤ k + 1,
      Matrix.tridiagonalMatrix a (fun _ ↦ diag) (fun _ ↦ sup) m =
        Matrix.tridiagonalMatrix (fun _ ↦ sub) (fun _ ↦ diag) (fun _ ↦ sup) m := by
    intro m hm
    ext i j
    rw [Matrix.tridiagonalMatrix_apply, Matrix.tridiagonalMatrix_apply]
    have hi := i.isLt
    split_ifs with h1 h2 h3
    · rfl
    · rfl
    · have hjk : j.1 ≠ k := by omega
      simp [a, hjk]
    · rfl
  rw [heq_main, Matrix.det_tridiagonalMatrix_add_two, heq_sub (k + 1) le_rfl,
    heq_sub k (Nat.le_succ k), ← constTridiagDet_def, ← constTridiagDet_def]
  simp only [a, ↓reduceIte]
  ring

/-- General continuant formula for `(reflexRightTridiag sub diag sup n).det` when `2 ≤ n`. -/
theorem det_reflexRightTridiag {R : Type*} [CommRing R] (sub diag sup : R) {n : ℕ}
    (hn : 2 ≤ n) :
    (reflexRightTridiag sub diag sup n).det =
      diag * constTridiagDet sub diag sup (n - 1) -
        sup * (sub + sup) * constTridiagDet sub diag sup (n - 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa using det_reflexRightTridiag_add_two sub diag sup k

/-- Continuant reduction for `A_1 - I` (`diag = -1`, `sub = h`, `sup = d`) when `2 ≤ n`. -/
theorem det_A1_sub_one_eq_constTridiagDet {R : Type*} [CommRing R] (d h : R) {n : ℕ}
    (hn : 2 ≤ n) :
    (reflexRightTridiag h (-1) d n).det =
      -constTridiagDet h (-1) d (n - 1) - d * (h + d) * constTridiagDet h (-1) d (n - 2) := by
  rw [det_reflexRightTridiag h (-1) d hn]
  ring

/-- Division-free polynomial numerator `2^m Δ_m` of the binomial continuant formula. -/
def twoPowDelta {R : Type*} [CommRing R] (d h : R) (m : ℕ) : R :=
  ∑ k ∈ Finset.range (m / 2 + 1),
    (Nat.choose (m + 1) (2 * k + 1) : R) * (-1 : R) ^ (m - 2 * k) * (1 - 4 * h * d) ^ k

theorem twoPowDelta_def {R : Type*} [CommRing R] (d h : R) (m : ℕ) :
    twoPowDelta d h m =
      ∑ k ∈ Finset.range (m / 2 + 1),
        (Nat.choose (m + 1) (2 * k + 1) : R) * (-1 : R) ^ (m - 2 * k) *
          (1 - 4 * h * d) ^ k := by rfl

private def oddBinomSum {R : Type*} [CommRing R] (D : R) (n : ℕ) : R :=
  ∑ k ∈ Finset.range n, (Nat.choose n (2 * k + 1) : R) * D ^ k

private def evenBinomSum {R : Type*} [CommRing R] (D : R) (n : ℕ) : R :=
  ∑ k ∈ Finset.range (n + 1), (Nat.choose n (2 * k) : R) * D ^ k

private theorem oddBinomSum_succ {R : Type*} [CommRing R] (D : R) (n : ℕ) :
    oddBinomSum D (n + 1) = oddBinomSum D n + evenBinomSum D n := by
  dsimp [oddBinomSum, evenBinomSum]
  have hpas :
      (∑ k ∈ Finset.range (n + 1), (Nat.choose (n + 1) (2 * k + 1) : R) * D ^ k) =
        (∑ k ∈ Finset.range (n + 1), (Nat.choose n (2 * k + 1) : R) * D ^ k) +
          ∑ k ∈ Finset.range (n + 1), (Nat.choose n (2 * k) : R) * D ^ k := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show 2 * k + 1 = (2 * k) + 1 from rfl, Nat.choose_succ_succ n (2 * k), Nat.cast_add]
    ring
  rw [hpas]
  congr 1
  rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (by omega : n < 2 * n + 1)]
  simp

private theorem evenBinomSum_succ {R : Type*} [CommRing R] (D : R) (n : ℕ) :
    evenBinomSum D (n + 1) = evenBinomSum D n + D * oddBinomSum D n := by
  dsimp [oddBinomSum, evenBinomSum]
  rw [Finset.sum_range_succ']
  simp only [mul_zero, Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one]
  have hpas :
      (∑ k ∈ Finset.range (n + 1), (Nat.choose (n + 1) (2 * (k + 1)) : R) * D ^ (k + 1)) =
        (∑ k ∈ Finset.range (n + 1), (Nat.choose n (2 * (k + 1)) : R) * D ^ (k + 1)) +
          ∑ k ∈ Finset.range (n + 1), (Nat.choose n (2 * k + 1) : R) * D ^ (k + 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.choose_succ_succ n (2 * k + 1),
      Nat.cast_add]
    ring
  have hcomm : ∀ x y : R, (x + y) + 1 = (x + 1) + y := fun x y ↦ by ring
  rw [hpas, hcomm]
  have heven :
      (∑ k ∈ Finset.range (n + 1), (Nat.choose n (2 * (k + 1)) : R) * D ^ (k + 1)) + 1 =
        ∑ k ∈ Finset.range (n + 1), (Nat.choose n (2 * k) : R) * D ^ k := by
    have h1 := (Finset.sum_range_succ' (fun k ↦ (Nat.choose n (2 * k) : R) * D ^ k) (n + 1)).symm
    simp only [mul_zero, Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one] at h1
    rw [h1, Finset.sum_range_succ,
      Nat.choose_eq_zero_of_lt (by omega : n < 2 * (n + 1))]
    simp
  have hodd :
      (∑ k ∈ Finset.range (n + 1), (Nat.choose n (2 * k + 1) : R) * D ^ (k + 1)) =
        D * ∑ k ∈ Finset.range n, (Nat.choose n (2 * k + 1) : R) * D ^ k := by
    rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (by omega : n < 2 * n + 1)]
    simp only [Nat.cast_zero, zero_mul, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pow_succ']
    ring
  rw [heven, hodd]

private theorem oddBinomSum_add_two {R : Type*} [CommRing R] (D : R) (n : ℕ) :
    oddBinomSum D (n + 2) = 2 * oddBinomSum D (n + 1) + (D - 1) * oddBinomSum D n := by
  have h1 := oddBinomSum_succ D n
  have h2 := oddBinomSum_succ D (n + 1)
  have h3 := evenBinomSum_succ D n
  have he : evenBinomSum D n = oddBinomSum D (n + 1) - oddBinomSum D n :=
    eq_sub_of_add_eq' h1.symm
  rw [show n + 2 = (n + 1) + 1 from rfl, h2, h3, he]
  ring

private theorem twoPowDelta_eq_oddBinomSum {R : Type*} [CommRing R] (d h : R) (m : ℕ) :
    twoPowDelta d h m = (-1 : R) ^ m * oddBinomSum (1 - 4 * h * d) (m + 1) := by
  rw [twoPowDelta_def, oddBinomSum, Finset.mul_sum]
  have hsub : Finset.range (m / 2 + 1) ⊆ Finset.range (m + 1) :=
    Finset.range_mono (by omega)
  have h_align :
      (∑ k ∈ Finset.range (m / 2 + 1),
        (Nat.choose (m + 1) (2 * k + 1) : R) * (-1 : R) ^ (m - 2 * k) * (1 - 4 * h * d) ^ k) =
      ∑ k ∈ Finset.range (m / 2 + 1),
        (-1 : R) ^ m * ((Nat.choose (m + 1) (2 * k + 1) : R) * (1 - 4 * h * d) ^ k) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : k < m / 2 + 1 := Finset.mem_range.mp hk
    have hm_eq : m = (m - 2 * k) + 2 * k := by omega
    have hsign : (-1 : R) ^ m = (-1 : R) ^ (m - 2 * k) :=
      calc
        (-1 : R) ^ m = (-1 : R) ^ ((m - 2 * k) + 2 * k) := congrArg ((-1 : R) ^ ·) hm_eq
        _ = (-1 : R) ^ (m - 2 * k) * ((-1 : R) ^ 2) ^ k := by rw [pow_add, pow_mul]
        _ = (-1 : R) ^ (m - 2 * k) := by simp
    rw [hsign]
    ring
  rw [h_align]
  refine Finset.sum_subset hsub fun k hk hknot ↦ ?_
  have hk1 : k < m + 1 := Finset.mem_range.mp hk
  have hk2 : m / 2 + 1 ≤ k := Nat.le_of_not_lt (Finset.mem_range.not.mp hknot)
  rw [Nat.choose_eq_zero_of_lt (by omega : m + 1 < 2 * k + 1)]
  simp

/-- Division-free binomial continuant identity over any commutative ring `R`:
`2^m * constTridiagDet h (-1) d m = twoPowDelta d h m`. -/
theorem two_pow_mul_constTridiagDet {R : Type*} [CommRing R] (d h : R) (m : ℕ) :
    (2 : R) ^ m * constTridiagDet h (-1) d m = twoPowDelta d h m := by
  induction m using Nat.twoStepInduction with
  | zero => simp [twoPowDelta_def]
  | one => simp [twoPowDelta_def]
  | more m ih0 ih1 =>
    have hrec :
        twoPowDelta d h (m + 2) =
          -2 * twoPowDelta d h (m + 1) - 4 * h * d * twoPowDelta d h m := by
      rw [twoPowDelta_eq_oddBinomSum d h (m + 2), twoPowDelta_eq_oddBinomSum d h (m + 1),
        twoPowDelta_eq_oddBinomSum d h m, oddBinomSum_add_two (1 - 4 * h * d) (m + 1)]
      simp only [pow_succ]
      ring
    rw [hrec, ← ih0, ← ih1, constTridiagDet_add_two]
    simp only [pow_succ]
    ring

/-- The field-valued binomial continuant `Δ_m = twoPowDelta d h m / 2^m`. -/
def paperDelta {K : Type*} [Field K] (d h : K) (m : ℕ) : K :=
  twoPowDelta d h m / (2 : K) ^ m

theorem paperDelta_def {K : Type*} [Field K] (d h : K) (m : ℕ) :
    paperDelta d h m = twoPowDelta d h m / (2 : K) ^ m := by rfl

/-- Over any field of characteristic `≠ 2`, `constTridiagDet h (-1) d m = paperDelta d h m`. -/
theorem constTridiagDet_eq_paperDelta {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (d h : K)
    (m : ℕ) :
    constTridiagDet h (-1) d m = paperDelta d h m := by
  rw [paperDelta_def, eq_div_iff (pow_ne_zero m h2), mul_comm, two_pow_mul_constTridiagDet]

/-- Explicit binomial continuant formula for `det(A_1 - I)` (`2 ≤ n`, `(2 : K) ≠ 0`):
`det(A_1 - I) = -Δ_{n-1} - d(h + d) Δ_{n-2}`. -/
theorem det_A1_sub_one_eq_paperDelta {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (d h : K)
    {n : ℕ} (hn : 2 ≤ n) :
    (reflexRightTridiag h (-1) d n).det =
      -paperDelta d h (n - 1) - d * (h + d) * paperDelta d h (n - 2) := by
  rw [det_A1_sub_one_eq_constTridiagDet d h hn, constTridiagDet_eq_paperDelta h2,
    constTridiagDet_eq_paperDelta h2]

/-- Specialization 1 for `reflexRightTridiag`: when `sup = 0`, the matrix is lower triangular
with determinant `diag ^ n` for all `n : ℕ`. -/
@[simp]
theorem det_reflexRightTridiag_sup_zero {R : Type*} [CommRing R] (sub diag : R) (n : ℕ) :
    (reflexRightTridiag sub diag 0 n).det = diag ^ n := by
  cases n with
  | zero => simp
  | succ m =>
    cases m with
    | zero =>
      rw [Matrix.det_fin_one, reflexRightTridiag_apply]
      simp
    | succ k =>
      rw [det_reflexRightTridiag_add_two, constTridiagDet_zero_right]
      ring

/-- Specialization 2 for `reflexRightTridiag`: when `sub = 0` and `2 ≤ n`,
`(reflexRightTridiag 0 diag sup n).det = diag ^ (n - 2) * (diag ^ 2 - sup ^ 2)`. -/
theorem det_reflexRightTridiag_sub_zero {R : Type*} [CommRing R] (diag sup : R) {n : ℕ}
    (hn : 2 ≤ n) :
    (reflexRightTridiag 0 diag sup n).det = diag ^ (n - 2) * (diag ^ 2 - sup ^ 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [det_reflexRightTridiag_add_two, constTridiagDet_zero_left, constTridiagDet_zero_left]
  simp only [Nat.add_sub_cancel, zero_add]
  ring

/-- Repaired Specialization 3 & 4 for `reflexRightTridiag`: when `diag = sub + sup` and
`1 ≤ n`, `(reflexRightTridiag sub diag sup n).det = diag * sub ^ (n - 1)` unconditionally over
any commutative ring `R` (covering both `sub ≠ sup` and `sub = sup`). -/
theorem det_reflexRightTridiag_of_diag_eq_add {R : Type*} [CommRing R] {sub diag sup : R}
    (hdiag : diag = sub + sup) {n : ℕ} (hn : 1 ≤ n) :
    (reflexRightTridiag sub diag sup n).det = diag * sub ^ (n - 1) := by
  subst hdiag
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  cases m with
  | zero =>
    rw [Matrix.det_fin_one, reflexRightTridiag_apply]
    simp
  | succ k =>
    have htel := constTridiagDet_add_succ_sub_mul sub sup k
    calc
      (reflexRightTridiag sub (sub + sup) sup (k + 2)).det
        = (sub + sup) * constTridiagDet sub (sub + sup) sup (k + 1) -
            sup * (sub + sup) * constTridiagDet sub (sub + sup) sup k :=
          det_reflexRightTridiag_add_two sub (sub + sup) sup k
      _ = (sub + sup) * (constTridiagDet sub (sub + sup) sup (k + 1) -
            sup * constTridiagDet sub (sub + sup) sup k) := by ring
      _ = (sub + sup) * sub ^ (k + 1) := by rw [htel]

/-- Specialization 1 for `A_1 - I` (`d = 0`): `det(A_1 - I) = (-1)^n`. -/
theorem det_A1_sub_one_of_d_zero {R : Type*} [CommRing R] (h : R) (n : ℕ) :
    (reflexRightTridiag h (-1) 0 n).det = (-1 : R) ^ n :=
  det_reflexRightTridiag_sup_zero h (-1) n

/-- Specialization 2 for `A_1 - I` (`h = 0`, `2 ≤ n`):
`det(A_1 - I) = (-1)^(n - 1) * (d^2 - 1)`. -/
theorem det_A1_sub_one_of_h_zero {R : Type*} [CommRing R] (d : R) {n : ℕ} (hn : 2 ≤ n) :
    (reflexRightTridiag 0 (-1) d n).det = (-1 : R) ^ (n - 1) * (d ^ 2 - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [det_reflexRightTridiag_sub_zero (-1) d (by omega)]
  simp only [Nat.add_sub_cancel, show k + 2 - 1 = k + 1 by omega, pow_succ]
  ring

/-- Repaired Specialization 3 for `A_1 - I` (`d + h = -1`, `1 ≤ n`):
`det(A_1 - I) = -h^(n - 1)` over any commutative ring `R`. -/
theorem det_A1_sub_one_of_add_eq_neg_one {R : Type*} [CommRing R] {d h : R}
    (hsum : d + h = -1) {n : ℕ} (hn : 1 ≤ n) :
    (reflexRightTridiag h (-1) d n).det = -(h ^ (n - 1)) := by
  have hdiag : (-1 : R) = h + d := by rw [add_comm, hsum]
  rw [det_reflexRightTridiag_of_diag_eq_add hdiag hn]
  ring

/-- Repaired Specialization 4 for `A_1 - I` (`d + h = -1` and `d = h`, `1 ≤ n`):
`det(A_1 - I) = -d^(n - 1)` over any commutative ring `R`. -/
theorem det_A1_sub_one_of_add_eq_neg_one_of_eq {R : Type*} [CommRing R] {d h : R}
    (hsum : d + h = -1) (heq : d = h) {n : ℕ} (hn : 1 ≤ n) :
    (reflexRightTridiag h (-1) d n).det = -(d ^ (n - 1)) := by
  rw [det_A1_sub_one_of_add_eq_neg_one hsum hn, ← heq]

/-- Specialization 1 for `B_1` (`e = 0`): `det(B_1) = f^n`. -/
theorem det_B1_of_e_zero {R : Type*} [CommRing R] (f g : R) (n : ℕ) :
    (reflexRightTridiag g f 0 n).det = f ^ n :=
  det_reflexRightTridiag_sup_zero g f n

/-- Specialization 2 for `B_1` (`g = 0`, `2 ≤ n`): `det(B_1) = f^(n - 2) * (f^2 - e^2)`. -/
theorem det_B1_of_g_zero {R : Type*} [CommRing R] (e f : R) {n : ℕ} (hn : 2 ≤ n) :
    (reflexRightTridiag 0 f e n).det = f ^ (n - 2) * (f ^ 2 - e ^ 2) :=
  det_reflexRightTridiag_sub_zero f e hn

/-- Repaired Specialization 3 for `B_1` (`f = e + g`, `1 ≤ n`): `det(B_1) = f * g^(n - 1)`
over any commutative ring `R`. -/
theorem det_B1_of_f_eq_add {R : Type*} [CommRing R] {e f g : R} (hf : f = e + g) {n : ℕ}
    (hn : 1 ≤ n) :
    (reflexRightTridiag g f e n).det = f * g ^ (n - 1) := by
  have hdiag : f = g + e := by rw [add_comm, hf]
  exact det_reflexRightTridiag_of_diag_eq_add hdiag hn

/-- Repaired Specialization 4 for `B_1` (`f = e + g` and `e = g`, `1 ≤ n`):
`det(B_1) = 2 * e^n` over any commutative ring `R`. -/
theorem det_B1_of_f_eq_add_of_eq {R : Type*} [CommRing R] {e f g : R} (hf : f = e + g)
    (heq : e = g) {n : ℕ} (hn : 1 ≤ n) :
    (reflexRightTridiag g f e n).det = 2 * e ^ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [det_B1_of_f_eq_add hf (by omega), hf, ← heq]
  simp only [Nat.add_sub_cancel, pow_succ]
  ring

/-! ### Fixed-point classification under `phiBC` and `f = 0` -/

/-- Fixed-point Case 1 (`d = 0`, `f = 0`): over any commutative ring `R`, `0` is the unique fixed
point of `ruleMatrix m n phiBC (MooreRule.vonNeumann b 0 0 h)`. -/
theorem fixedPoints_phiBC_vonNeumann_d_zero {R : Type*} [CommRing R] (m : ℕ) {n : ℕ}
    (hn : 2 ≤ n) (b h : R) :
    fixedPoints m n phiBC (MooreRule.vonNeumann b 0 0 h) = {0} := by
  apply fixedPoints_eq_singleton_zero_of_isUnit_det
  rw [det_ruleMatrix_phiBC_vonNeumann_zero_sub_one m hn b 0 h, det_A1_sub_one_of_d_zero]
  exact (isUnit_one.neg.pow n).pow m

/-- Repaired Fixed-point Case 2 (`h = 0`, `f = 0`, `d ≠ 1`, `d ≠ -1`, `2 ≤ n`): over any integral
domain `R`, `0` is the unique fixed point of
`ruleMatrix m n phiBC (MooreRule.vonNeumann b d 0 0)`. -/
theorem fixedPoints_phiBC_vonNeumann_h_zero {R : Type*} [CommRing R] [IsDomain R] (m : ℕ)
    {n : ℕ} (hn : 2 ≤ n) (b : R) {d : R} (hd1 : d ≠ 1) (hd_neg1 : d ≠ -1) :
    fixedPoints m n phiBC (MooreRule.vonNeumann b d 0 0) = {0} := by
  apply fixedPoints_eq_singleton_zero_of_det_ne_zero
  rw [det_ruleMatrix_phiBC_vonNeumann_zero_sub_one m hn b d 0, det_A1_sub_one_of_h_zero d hn]
  refine pow_ne_zero m (mul_ne_zero (pow_ne_zero (n - 1) (neg_ne_zero.mpr one_ne_zero)) ?_)
  have hfac : d ^ 2 - 1 = (d - 1) * (d + 1) := by ring
  rw [hfac]
  exact mul_ne_zero (sub_ne_zero.mpr hd1) (fun hadd ↦ hd_neg1 (eq_neg_of_add_eq_zero_left hadd))

/-- Explicit nonzero fixed point supported on the last row `m - 1` whenever `d ^ 2 = 1`,
`h = 0`, `f = 0`, `1 ≤ m`, and `2 ≤ n`. -/
theorem exists_ne_zero_mem_fixedPoints_phiBC_vonNeumann_of_sq_eq_one {R : Type*}
    [CommRing R] [Nontrivial R] {m n : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n) (b : R) {d : R}
    (hd : d ^ 2 = 1) :
    ∃ x : Fin (m * n) → R,
      x ≠ 0 ∧ x ∈ fixedPoints m n phiBC (MooreRule.vonNeumann b d 0 0) := by
  let C : Matrix (Fin m) (Fin n) R :=
    Matrix.of fun i j ↦ if i.1 + 1 = m then d ^ j.1 else 0
  refine ⟨configToVec R m n C, ?_, ?_⟩
  · intro hzero
    have hC0 : C = 0 := (configToVec R m n).injective (by simpa using hzero)
    have hentry := congr_fun₂ hC0 ⟨m - 1, by omega⟩ ⟨0, by omega⟩
    simp only [C, Matrix.of_apply, Matrix.zero_apply] at hentry
    have hm1 : (m - 1) + 1 = m := by omega
    simp [hm1] at hentry
  · rw [configToVec_mem_fixedPoints_iff]
    ext i j
    rw [mooreStep_apply]
    simp only [MooreRule.vonNeumann_nw, MooreRule.vonNeumann_n, MooreRule.vonNeumann_ne,
      MooreRule.vonNeumann_e, MooreRule.vonNeumann_se, MooreRule.vonNeumann_s,
      MooreRule.vonNeumann_sw, MooreRule.vonNeumann_w, zero_mul, zero_add, add_zero]
    have hi := i.isLt
    have hj := j.isLt
    have hN : ghostEval m n phiBC C ((i : ℤ) - 1) (j : ℤ) = 0 := by
      by_cases hi0 : i.1 = 0
      · exact ghostEval_eq_of_resolve_none phiBC C (by
          rw [show ((i : ℤ) - 1) = -1 by omega, ghostResolve_top, phiBC_top,
            axisResolve_neg_one_null, Option.map_none])
      · let i' : Fin m := ⟨i.1 - 1, by omega⟩
        rw [ghostEval_eq_of_resolve_some phiBC C (i := i') (j := j) (by
          rw [show ((i : ℤ) - 1) = (i' : ℤ) from (Int.ofNat_sub (Nat.pos_of_ne_zero hi0)).symm,
            ghostResolve_coe])]
        have hnot : ¬(i'.1 + 1 = m) := by change ¬(i.1 - 1 + 1 = m); omega
        simp [C, hnot]
    rw [hN, mul_zero, zero_add]
    by_cases him : i.1 + 1 = m
    · by_cases hjn : j.1 + 1 = n
      · rw [ghostEval_eq_of_resolve_some phiBC C (i := i) (j := ⟨n - 2, by omega⟩) (by
          rw [show ((j : ℤ) + 1) = (n : ℤ) by omega, ghostResolve_right, phiBC_right,
            axisResolve_length_reflexive (by omega), Option.map_some])]
        simp only [C, Matrix.of_apply, him, ↓reduceIte]
        have hj_eq : j.1 = (n - 2) + 1 := by omega
        rw [hj_eq, pow_succ']
      · let j' : Fin n := ⟨j.1 + 1, by omega⟩
        rw [ghostEval_eq_of_resolve_some phiBC C (i := i) (j := j') (by
          rw [show ((j : ℤ) + 1) = (j' : ℤ) from (Nat.cast_succ j.1).symm, ghostResolve_coe])]
        simp only [C, Matrix.of_apply, him, ↓reduceIte, j']
        calc
          d * d ^ (j.1 + 1) = d ^ j.1 * d ^ 2 := by rw [pow_succ]; ring
          _ = d ^ j.1 := by rw [hd, mul_one]
    · by_cases hjn : j.1 + 1 = n
      · rw [ghostEval_eq_of_resolve_some phiBC C (i := i) (j := ⟨n - 2, by omega⟩) (by
          rw [show ((j : ℤ) + 1) = (n : ℤ) by omega, ghostResolve_right, phiBC_right,
            axisResolve_length_reflexive (by omega), Option.map_some])]
        simp [C, him]
      · let j' : Fin n := ⟨j.1 + 1, by omega⟩
        rw [ghostEval_eq_of_resolve_some phiBC C (i := i) (j := j') (by
          rw [show ((j : ℤ) + 1) = (j' : ℤ) from (Nat.cast_succ j.1).symm, ghostResolve_coe])]
        simp [C, him]

/-- Sharp necessary-and-sufficient fixed-point criterion for `h = 0`, `f = 0` (`1 ≤ m`, `2 ≤ n`)
over any integral domain `R`: `fixedPoints = {0}` if and only if `d ≠ 1 ∧ d ≠ -1`. -/
theorem fixedPoints_phiBC_vonNeumann_h_zero_iff {R : Type*} [CommRing R] [IsDomain R]
    {m n : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n) (b d : R) :
    fixedPoints m n phiBC (MooreRule.vonNeumann b d 0 0) = {0} ↔ d ≠ 1 ∧ d ≠ -1 := by
  constructor
  · intro hfix
    refine ⟨?_, ?_⟩
    · rintro rfl
      obtain ⟨x, hx0, hxm⟩ :=
        exists_ne_zero_mem_fixedPoints_phiBC_vonNeumann_of_sq_eq_one hm hn b
          (by norm_num : (1 : R) ^ 2 = 1)
      rw [hfix, Set.mem_singleton_iff] at hxm
      exact hx0 hxm
    · rintro rfl
      obtain ⟨x, hx0, hxm⟩ :=
        exists_ne_zero_mem_fixedPoints_phiBC_vonNeumann_of_sq_eq_one hm hn b
          (by ring : (-1 : R) ^ 2 = 1)
      rw [hfix, Set.mem_singleton_iff] at hxm
      exact hx0 hxm
  · rintro ⟨hd1, hd_neg1⟩
    exact fixedPoints_phiBC_vonNeumann_h_zero m hn b hd1 hd_neg1

/-- Unified Fixed-point Cases 3 & 4 (`d * h ≠ 0` and `d + h = -1`, `2 ≤ n`): over any integral
domain `R`, `0` is unconditionally the unique fixed point of
`ruleMatrix m n phiBC (MooreRule.vonNeumann b d 0 h)` (covering both `d ≠ h` and `d = h`). -/
theorem fixedPoints_phiBC_vonNeumann_add_eq_neg_one {R : Type*} [CommRing R] [IsDomain R]
    (m : ℕ) {n : ℕ} (hn : 2 ≤ n) (b : R) {d h : R} (hdh : d * h ≠ 0) (hsum : d + h = -1) :
    fixedPoints m n phiBC (MooreRule.vonNeumann b d 0 h) = {0} := by
  have hh0 : h ≠ 0 := right_ne_zero_of_mul hdh
  apply fixedPoints_eq_singleton_zero_of_det_ne_zero
  rw [det_ruleMatrix_phiBC_vonNeumann_zero_sub_one m hn b d h,
    det_A1_sub_one_of_add_eq_neg_one hsum (by omega)]
  exact pow_ne_zero m (neg_ne_zero.mpr (pow_ne_zero (n - 1) hh0))

/-- Fixed-point Case 4 (`d * h ≠ 0`, `d + h = -1`, and `d = h`, `2 ≤ n`): over any integral
domain `R`, `0` is the unique fixed point of
`ruleMatrix m n phiBC (MooreRule.vonNeumann b d 0 h)`. -/
theorem fixedPoints_phiBC_vonNeumann_add_eq_neg_one_of_eq {R : Type*} [CommRing R] [IsDomain R]
    (m : ℕ) {n : ℕ} (hn : 2 ≤ n) (b : R) {d h : R} (hdh : d * h ≠ 0) (hsum : d + h = -1)
    (heq : d = h) :
    fixedPoints m n phiBC (MooreRule.vonNeumann b d 0 h) = {0} := by
  subst heq
  exact fixedPoints_phiBC_vonNeumann_add_eq_neg_one m hn b hdh hsum

/-! ### `3 × 3` east-shift fixed-point example -/

/-- Determinant of the `3 × 3` block `A_1 - I` at `d = 1, h = 0` vanishes. -/
theorem det_reflexRightTridiag_three_zero_neg_one_one {R : Type*} [CommRing R] :
    (reflexRightTridiag (0 : R) (-1) 1 3).det = 0 := by
  rw [det_A1_sub_one_of_h_zero (1 : R) (by decide : 2 ≤ 3)]
  ring

/-- Determinant of `ruleMatrix 3 3 phiBC (MooreRule.vonNeumann 0 1 0 0) - 1` vanishes. -/
theorem det_ruleMatrix_three_phiBC_vonNeumann_one_sub_one {R : Type*} [CommRing R] :
    (ruleMatrix 3 3 phiBC (MooreRule.vonNeumann (0 : R) 1 0 0) - 1).det = 0 := by
  rw [det_ruleMatrix_phiBC_vonNeumann_zero_sub_one 3 (by decide : 2 ≤ 3) 0 1 0,
    det_reflexRightTridiag_three_zero_neg_one_one]
  simp

/-- Complete characterization of fixed points on the `3 × 3` grid for `d = 1`, `b = f = h = 0`
under `phiBC`: the fixed points are precisely the row-constant configurations
`(x_0, x_0, x_0, x_3, x_3, x_3, x_6, x_6, x_6)`. -/
theorem mem_fixedPoints_three_phiBC_vonNeumann_one_iff {R : Type*} [CommSemiring R]
    (x : Fin (3 * 3) → R) :
    x ∈ fixedPoints 3 3 phiBC (MooreRule.vonNeumann (0 : R) 1 0 0) ↔
      x 0 = x 1 ∧ x 1 = x 2 ∧ x 3 = x 4 ∧ x 4 = x 5 ∧ x 6 = x 7 ∧ x 7 = x 8 := by
  rw [mem_fixedPoints_iff, funext_iff]
  have fp : ∀ (i j : Fin 3) (k : Fin (3 * 3)),
      i.1 * 3 + j.1 = k.1 → finProdFinEquiv (i, j) = k := by
    intro i j k hk
    apply Fin.ext
    have hd : (finProdFinEquiv (i, j)).1 / 3 = i.1 :=
      congrArg Fin.val (divNat_finProdFinEquiv i j)
    have hm : (finProdFinEquiv (i, j)).1 % 3 = j.1 :=
      congrArg Fin.val (modNat_finProdFinEquiv i j)
    omega
  have col0 : ∀ i : Fin 3,
      (ruleMatrix 3 3 phiBC (MooreRule.vonNeumann (0 : R) 1 0 0) *ᵥ x)
          (finProdFinEquiv (i, 0)) = x (finProdFinEquiv (i, 1)) := by
    intro i
    rw [ruleMatrix_mulVec_eq, configToVec_apply_prod, mooreStep_apply]
    simp only [MooreRule.vonNeumann_nw, MooreRule.vonNeumann_n, MooreRule.vonNeumann_ne,
      MooreRule.vonNeumann_e, MooreRule.vonNeumann_se, MooreRule.vonNeumann_s,
      MooreRule.vonNeumann_sw, MooreRule.vonNeumann_w, zero_mul, one_mul, zero_add, add_zero]
    rw [ghostEval_eq_of_resolve_some phiBC _ (i := i) (j := 1) (by
        rw [show (((0 : Fin 3) : ℤ) + 1) = ((1 : Fin 3) : ℤ) from rfl, ghostResolve_coe]),
      configToVec_symm_apply]
  have col1 : ∀ i : Fin 3,
      (ruleMatrix 3 3 phiBC (MooreRule.vonNeumann (0 : R) 1 0 0) *ᵥ x)
          (finProdFinEquiv (i, 1)) = x (finProdFinEquiv (i, 2)) := by
    intro i
    rw [ruleMatrix_mulVec_eq, configToVec_apply_prod, mooreStep_apply]
    simp only [MooreRule.vonNeumann_nw, MooreRule.vonNeumann_n, MooreRule.vonNeumann_ne,
      MooreRule.vonNeumann_e, MooreRule.vonNeumann_se, MooreRule.vonNeumann_s,
      MooreRule.vonNeumann_sw, MooreRule.vonNeumann_w, zero_mul, one_mul, zero_add, add_zero]
    rw [ghostEval_eq_of_resolve_some phiBC _ (i := i) (j := 2) (by
        rw [show (((1 : Fin 3) : ℤ) + 1) = ((2 : Fin 3) : ℤ) from rfl, ghostResolve_coe]),
      configToVec_symm_apply]
  have col2 : ∀ i : Fin 3,
      (ruleMatrix 3 3 phiBC (MooreRule.vonNeumann (0 : R) 1 0 0) *ᵥ x)
          (finProdFinEquiv (i, 2)) = x (finProdFinEquiv (i, 1)) := by
    intro i
    rw [ruleMatrix_mulVec_eq, configToVec_apply_prod, mooreStep_apply]
    simp only [MooreRule.vonNeumann_nw, MooreRule.vonNeumann_n, MooreRule.vonNeumann_ne,
      MooreRule.vonNeumann_e, MooreRule.vonNeumann_se, MooreRule.vonNeumann_s,
      MooreRule.vonNeumann_sw, MooreRule.vonNeumann_w, zero_mul, one_mul, zero_add, add_zero]
    rw [ghostEval_eq_of_resolve_some phiBC _ (i := i) (j := 1) (by
        rw [show (((2 : Fin 3) : ℤ) + 1) = ((3 : ℕ) : ℤ) from rfl, ghostResolve_right,
          phiBC_right, axisResolve_length_reflexive (by decide : 1 < 3), Option.map_some]
        rfl),
      configToVec_symm_apply]
  have h00 := col0 0; rw [fp 0 0 0 rfl, fp 0 1 1 rfl] at h00
  have h01 := col1 0; rw [fp 0 1 1 rfl, fp 0 2 2 rfl] at h01
  have h02 := col2 0; rw [fp 0 2 2 rfl, fp 0 1 1 rfl] at h02
  have h10 := col0 1; rw [fp 1 0 3 rfl, fp 1 1 4 rfl] at h10
  have h11 := col1 1; rw [fp 1 1 4 rfl, fp 1 2 5 rfl] at h11
  have h12 := col2 1; rw [fp 1 2 5 rfl, fp 1 1 4 rfl] at h12
  have h20 := col0 2; rw [fp 2 0 6 rfl, fp 2 1 7 rfl] at h20
  have h21 := col1 2; rw [fp 2 1 7 rfl, fp 2 2 8 rfl] at h21
  have h22 := col2 2; rw [fp 2 2 8 rfl, fp 2 1 7 rfl] at h22
  constructor
  · intro hall
    exact ⟨(h00.symm.trans (hall 0)).symm, (h01.symm.trans (hall 1)).symm,
      (h10.symm.trans (hall 3)).symm, (h11.symm.trans (hall 4)).symm,
      (h20.symm.trans (hall 6)).symm, (h21.symm.trans (hall 7)).symm⟩
  · rintro ⟨c0, c1, c3, c4, c6, c7⟩ k
    fin_cases k
    · exact h00.trans c0.symm
    · exact h01.trans c1.symm
    · exact h02.trans c1
    · exact h10.trans c3.symm
    · exact h11.trans c4.symm
    · exact h12.trans c4
    · exact h20.trans c6.symm
    · exact h21.trans c7.symm
    · exact h22.trans c7

end Papers.arxiv_2406_06195
