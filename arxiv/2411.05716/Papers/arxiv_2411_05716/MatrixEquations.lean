module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Basdouri Imed, Bouzid Mosbahi,
   "Classification of ($\rho,\tau,\sigma$)-derivations of two-dimensional left-symmetric
   dialgebras", arXiv:2411.05716, https://arxiv.org/abs/2411.05716. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_05716.TwoDimAlgebras
import Mathlib.Tactic.LinearCombination

/-!
# Matrix-Entry Equations for $(\rho, \tau, \sigma)$-Derivations on $L^1_2$–$L^6_2$

Explicit scalar equations on the $2 \times 2$ matrix entries `(m11 d, m12 d, m21 d, m22 d)` of an
endomorphism `d` characterizing membership in $\mathrm{Der}_{(\rho,\tau,\sigma)}(L^k_2)$ for each
of the six two-dimensional left-symmetric dialgebra families $L^1_2$–$L^6_2$ (Section 4,
lines 345–349).

## Main declarations

- `Papers.arxiv_2411_05716.L1Algebra.mem_rhoTauSigmaDer_iff`
- `Papers.arxiv_2411_05716.L2Algebra.mem_rhoTauSigmaDer_iff`
- `Papers.arxiv_2411_05716.L3Algebra.mem_rhoTauSigmaDer_iff`
- `Papers.arxiv_2411_05716.L4Algebra.mem_rhoTauSigmaDer_iff`
- `Papers.arxiv_2411_05716.L5Algebra.mem_rhoTauSigmaDer_iff`
- `Papers.arxiv_2411_05716.L6Algebra.mem_rhoTauSigmaDer_iff`

## Source correspondence

- `main.tex` (`arXiv:2411.05716v1`):
  - Section 4, structure-constant matrix system (lines 341–349) specialized to the six families
    $L^1_2(a, b)$–$L^6_2(a)$ (lines 354–359).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_05716

open DialgebraModule DialgebraRing LeftSymmetricDialgebraRing TwoDimBase

universe u

section Helper

variable {K : Type u} {S : Type u} [CommRing K] [DialgebraRing S] [DialgebraModule K S]
  [TwoDimBase K S]

/-- Reduction of `d ∈ RhoTauSigmaDer K S ρ τ σ` to the eight basis-pair identities on `{e₁, e₂}`. -/
theorem mem_rhoTauSigmaDer_iff_basis_pairs (ρ τ σ : K) (d : Module.End K S) :
    d ∈ RhoTauSigmaDer K S ρ τ σ ↔
      (ρ • d (DialgebraRing.dashv (e₁ (K := K)) (e₁ (K := K))) =
          τ • DialgebraRing.dashv (d (e₁ (K := K))) (e₁ (K := K)) +
            σ • DialgebraRing.dashv (e₁ (K := K)) (d (e₁ (K := K)))) ∧
      (ρ • d (DialgebraRing.dashv (e₁ (K := K)) (e₂ (K := K))) =
          τ • DialgebraRing.dashv (d (e₁ (K := K))) (e₂ (K := K)) +
            σ • DialgebraRing.dashv (e₁ (K := K)) (d (e₂ (K := K)))) ∧
      (ρ • d (DialgebraRing.dashv (e₂ (K := K)) (e₁ (K := K))) =
          τ • DialgebraRing.dashv (d (e₂ (K := K))) (e₁ (K := K)) +
            σ • DialgebraRing.dashv (e₂ (K := K)) (d (e₁ (K := K)))) ∧
      (ρ • d (DialgebraRing.dashv (e₂ (K := K)) (e₂ (K := K))) =
          τ • DialgebraRing.dashv (d (e₂ (K := K))) (e₂ (K := K)) +
            σ • DialgebraRing.dashv (e₂ (K := K)) (d (e₂ (K := K)))) ∧
      (ρ • d (DialgebraRing.vdash (e₁ (K := K)) (e₁ (K := K))) =
          τ • DialgebraRing.vdash (d (e₁ (K := K))) (e₁ (K := K)) +
            σ • DialgebraRing.vdash (e₁ (K := K)) (d (e₁ (K := K)))) ∧
      (ρ • d (DialgebraRing.vdash (e₁ (K := K)) (e₂ (K := K))) =
          τ • DialgebraRing.vdash (d (e₁ (K := K))) (e₂ (K := K)) +
            σ • DialgebraRing.vdash (e₁ (K := K)) (d (e₂ (K := K)))) ∧
      (ρ • d (DialgebraRing.vdash (e₂ (K := K)) (e₁ (K := K))) =
          τ • DialgebraRing.vdash (d (e₂ (K := K))) (e₁ (K := K)) +
            σ • DialgebraRing.vdash (e₂ (K := K)) (d (e₁ (K := K)))) ∧
      (ρ • d (DialgebraRing.vdash (e₂ (K := K)) (e₂ (K := K))) =
          τ • DialgebraRing.vdash (d (e₂ (K := K))) (e₂ (K := K)) +
            σ • DialgebraRing.vdash (e₂ (K := K)) (d (e₂ (K := K)))) := by
  rw [mem_rhoTauSigmaDer_iff,
    TwoDimBase.bilin_eq_iff_basis_pairs DialgebraRing.dashv DialgebraRing.add_dashv
      DialgebraRing.dashv_add DialgebraModule.smul_dashv DialgebraModule.dashv_smul,
    TwoDimBase.bilin_eq_iff_basis_pairs DialgebraRing.vdash DialgebraRing.add_vdash
      DialgebraRing.vdash_add DialgebraModule.smul_vdash DialgebraModule.vdash_smul]
  tauto

end Helper

section Systems

variable {K : Type u} [CommRing K]

/-- Scalar system characterizing `d ∈ RhoTauSigmaDer K (L1Algebra K a b) ρ τ σ`. -/
theorem L1Algebra.mem_rhoTauSigmaDer_iff (a b ρ τ σ : K) (d : Module.End K (L1Algebra K a b)) :
    d ∈ RhoTauSigmaDer K (L1Algebra K a b) ρ τ σ ↔
      σ * m21 d = 0 ∧
      ρ * m11 d - τ * m11 d - σ * m22 d = 0 ∧
      ρ * m21 d - τ * m21 d = 0 ∧
      ρ * m12 d - τ * m12 d = 0 ∧
      ρ * m22 d - σ * m22 d - τ * m22 d = 0 ∧
      τ * m21 d = 0 ∧
      a * ρ * m11 d - a * σ * m11 d - a * τ * m22 d - b * σ * m21 d = 0 ∧
      a * ρ * m21 d - σ * m21 d = 0 ∧
      ρ * m12 d - a * σ * m12 d + b * ρ * m11 d - b * σ * m22 d - b * τ * m22 d = 0 := by
  rw [mem_rhoTauSigmaDer_iff_basis_pairs]
  have heq (x y : L1Algebra K a b) :
      x = y ↔ toInner x 0 = toInner y 0 ∧ toInner x 1 = toInner y 1 := by
    constructor
    · rintro rfl; exact ⟨rfl, rfl⟩
    · rintro ⟨h0, h1⟩; ext i; fin_cases i <;> assumption
  have he1_0 : toInner (e₁ (K := K) (S := L1Algebra K a b)) 0 = 1 :=
    coordEquiv_e₁_zero (K := K) (S := L1Algebra K a b)
  have he1_1 : toInner (e₁ (K := K) (S := L1Algebra K a b)) 1 = 0 :=
    coordEquiv_e₁_one (K := K) (S := L1Algebra K a b)
  have he2_0 : toInner (e₂ (K := K) (S := L1Algebra K a b)) 0 = 0 :=
    coordEquiv_e₂_zero (K := K) (S := L1Algebra K a b)
  have he2_1 : toInner (e₂ (K := K) (S := L1Algebra K a b)) 1 = 1 :=
    coordEquiv_e₂_one (K := K) (S := L1Algebra K a b)
  have hd1_0 : toInner (d (e₁ (K := K))) 0 = m11 d :=
    coordEquiv_d_e₁_zero (K := K) (S := L1Algebra K a b) d
  have hd1_1 : toInner (d (e₁ (K := K))) 1 = m21 d :=
    coordEquiv_d_e₁_one (K := K) (S := L1Algebra K a b) d
  have hd2_0 : toInner (d (e₂ (K := K))) 0 = m12 d :=
    coordEquiv_d_e₂_zero (K := K) (S := L1Algebra K a b) d
  have hd2_1 : toInner (d (e₂ (K := K))) 1 = m22 d :=
    coordEquiv_d_e₂_one (K := K) (S := L1Algebra K a b) d
  have h01 : (0 : L1Algebra K a b) = L1Algebra.of ![0, 0] := by ext i; fin_cases i <;> simp
  have hd0_0 : (d (L1Algebra.of ![0, 0])).toInner 0 = 0 := by
    rw [← h01, map_zero]
    exact congrFun L1Algebra.toInner_zero 0
  have hd0_1 : (d (L1Algebra.of ![0, 0])).toInner 1 = 0 := by
    rw [← h01, map_zero]
    exact congrFun L1Algebra.toInner_zero 1
  have hd_e1 : d (L1Algebra.of ![1, 0]) = d (e₁ (K := K)) := by
    congr 1; ext i; fin_cases i <;> simp [he1_0, he1_1]
  have hd_e2 : d (L1Algebra.of ![0, 1]) = d (e₂ (K := K)) := by
    congr 1; ext i; fin_cases i <;> simp [he2_0, he2_1]
  have hd_ve21 : d (L1Algebra.of ![a, 0]) = a • d (e₁ (K := K)) := by
    have hvec : (L1Algebra.of ![a, 0] : L1Algebra K a b) = a • e₁ (K := K) := by
      ext i; fin_cases i <;> simp [he1_0, he1_1]
    rw [hvec, map_smul]
  have hd_ve22 : d (L1Algebra.of ![b, 1]) = b • d (e₁ (K := K)) + d (e₂ (K := K)) := by
    have hvec : (L1Algebra.of ![b, 1] : L1Algebra K a b) = b • e₁ (K := K) + e₂ (K := K) := by
      ext i; fin_cases i <;> simp [he1_0, he1_1, he2_0, he2_1]
    rw [hvec, map_add, map_smul]
  simp only [heq, DialgebraRing.dashv, DialgebraRing.vdash,
    L1Algebra.toInner_of, L1Algebra.toInner_smul, L1Algebra.toInner_add,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    he1_0, he1_1, he2_0, he2_1, hd1_0, hd1_1, hd2_0, hd2_1,
    Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_zero, zero_mul, mul_one, one_mul,
    zero_add, add_zero, hd0_0, hd0_1, hd_e1, hd_e2, hd_ve21, hd_ve22]
  constructor
  · rintro ⟨⟨h1, _⟩, ⟨h2, h3⟩, ⟨_, h4⟩, ⟨h5, h6⟩, _, ⟨_, h7⟩, ⟨h8, h9⟩, ⟨h10, _⟩⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · linear_combination -h1
    · linear_combination h2
    · linear_combination h3
    · linear_combination h5
    · linear_combination h6
    · linear_combination -h7
    · linear_combination h8
    · linear_combination h9
    · linear_combination h10
  · rintro ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩
    refine ⟨⟨?_, trivial⟩, ⟨?_, ?_⟩, ⟨trivial, ?_⟩, ⟨?_, ?_⟩,
      ⟨?_, trivial⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · linear_combination -e1
    · linear_combination e2
    · linear_combination e3
    · linear_combination -e1
    · linear_combination e4
    · linear_combination e5
    · linear_combination -a * e6
    · linear_combination -b * e6
    · linear_combination -e6
    · linear_combination e7
    · linear_combination e8
    · linear_combination e9
    · linear_combination b * e3 + b * e6 + e5

/-- Scalar system characterizing `d ∈ RhoTauSigmaDer K (L2Algebra K b c) ρ τ σ`. -/
theorem L2Algebra.mem_rhoTauSigmaDer_iff (b c ρ τ σ : K) (d : Module.End K (L2Algebra K b c)) :
    d ∈ RhoTauSigmaDer K (L2Algebra K b c) ρ τ σ ↔
      σ * m21 d = 0 ∧
      τ * m21 d = 0 ∧
      ρ * m21 d = 0 ∧
      ρ * m11 d - τ * m11 d - σ * m22 d = 0 ∧
      ρ * m22 d - σ * m22 d - τ * m22 d = 0 ∧
      c * ρ * m11 d - c * σ * m22 d - c * τ * m22 d + ρ * m12 d - τ * m12 d = 0 ∧
      b * ρ * m11 d - b * σ * m22 d - b * τ * m22 d + ρ * m12 d = 0 := by
  rw [mem_rhoTauSigmaDer_iff_basis_pairs]
  have heq (x y : L2Algebra K b c) :
      x = y ↔ toInner x 0 = toInner y 0 ∧ toInner x 1 = toInner y 1 := by
    constructor
    · rintro rfl; exact ⟨rfl, rfl⟩
    · rintro ⟨h0, h1⟩; ext i; fin_cases i <;> assumption
  have he1_0 : toInner (e₁ (K := K) (S := L2Algebra K b c)) 0 = 1 :=
    coordEquiv_e₁_zero (K := K) (S := L2Algebra K b c)
  have he1_1 : toInner (e₁ (K := K) (S := L2Algebra K b c)) 1 = 0 :=
    coordEquiv_e₁_one (K := K) (S := L2Algebra K b c)
  have he2_0 : toInner (e₂ (K := K) (S := L2Algebra K b c)) 0 = 0 :=
    coordEquiv_e₂_zero (K := K) (S := L2Algebra K b c)
  have he2_1 : toInner (e₂ (K := K) (S := L2Algebra K b c)) 1 = 1 :=
    coordEquiv_e₂_one (K := K) (S := L2Algebra K b c)
  have hd1_0 : toInner (d (e₁ (K := K))) 0 = m11 d :=
    coordEquiv_d_e₁_zero (K := K) (S := L2Algebra K b c) d
  have hd1_1 : toInner (d (e₁ (K := K))) 1 = m21 d :=
    coordEquiv_d_e₁_one (K := K) (S := L2Algebra K b c) d
  have hd2_0 : toInner (d (e₂ (K := K))) 0 = m12 d :=
    coordEquiv_d_e₂_zero (K := K) (S := L2Algebra K b c) d
  have hd2_1 : toInner (d (e₂ (K := K))) 1 = m22 d :=
    coordEquiv_d_e₂_one (K := K) (S := L2Algebra K b c) d
  have h01 : (0 : L2Algebra K b c) = L2Algebra.of ![0, 0] := by ext i; fin_cases i <;> simp
  have hd0_0 : (d (L2Algebra.of ![0, 0])).toInner 0 = 0 := by
    rw [← h01, map_zero]
    exact congrFun L2Algebra.toInner_zero 0
  have hd0_1 : (d (L2Algebra.of ![0, 0])).toInner 1 = 0 := by
    rw [← h01, map_zero]
    exact congrFun L2Algebra.toInner_zero 1
  have hd_e1 : d (L2Algebra.of ![1, 0]) = d (e₁ (K := K)) := by
    congr 1; ext i; fin_cases i <;> simp [he1_0, he1_1]
  have hd_de22 : d (L2Algebra.of ![c, 1]) = c • d (e₁ (K := K)) + d (e₂ (K := K)) := by
    have hvec : (L2Algebra.of ![c, 1] : L2Algebra K b c) = c • e₁ (K := K) + e₂ (K := K) := by
      ext i; fin_cases i <;> simp [he1_0, he1_1, he2_0, he2_1]
    rw [hvec, map_add, map_smul]
  have hd_ve22 : d (L2Algebra.of ![b, 1]) = b • d (e₁ (K := K)) + d (e₂ (K := K)) := by
    have hvec : (L2Algebra.of ![b, 1] : L2Algebra K b c) = b • e₁ (K := K) + e₂ (K := K) := by
      ext i; fin_cases i <;> simp [he1_0, he1_1, he2_0, he2_1]
    rw [hvec, map_add, map_smul]
  simp only [heq, DialgebraRing.dashv, DialgebraRing.vdash,
    L2Algebra.toInner_of, L2Algebra.toInner_smul, L2Algebra.toInner_add,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    he1_0, he1_1, he2_0, he2_1, hd1_0, hd1_1, hd2_0, hd2_1,
    Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_zero, zero_mul, mul_one, one_mul,
    zero_add, add_zero, hd0_0, hd0_1, hd_e1, hd_de22, hd_ve22]
  constructor
  · rintro ⟨⟨h1, _⟩, ⟨h2, h3⟩, _, ⟨h4, h5⟩, _, ⟨_, h6⟩, _, ⟨h7, _⟩⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · linear_combination -h1
    · linear_combination -h6
    · linear_combination h3 - h6
    · linear_combination h2 - c * h6
    · linear_combination h5 - c * (h3 - h6)
    · linear_combination h4
    · linear_combination h7
  · rintro ⟨e1, e2, e3, e4, e5, e6, e7⟩
    refine ⟨⟨?_, trivial⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩,
      ⟨trivial, trivial⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · linear_combination -e1
    · linear_combination e4 - c * e2
    · linear_combination e3 - e2
    · linear_combination -c * e1
    · linear_combination -e1
    · linear_combination e6
    · linear_combination e5 + c * e3
    · linear_combination -b * e2
    · linear_combination -e2
    · linear_combination -b * e1
    · linear_combination -e1
    · linear_combination e7
    · linear_combination e5 + b * e3

/-- Scalar system characterizing `d ∈ RhoTauSigmaDer K (L3Algebra K b) ρ τ σ`. -/
theorem L3Algebra.mem_rhoTauSigmaDer_iff (b ρ τ σ : K) (d : Module.End K (L3Algebra K b)) :
    d ∈ RhoTauSigmaDer K (L3Algebra K b) ρ τ σ ↔
      σ * m21 d = 0 ∧
      τ * m21 d = 0 ∧
      ρ * m21 d = 0 ∧
      ρ * m11 d - τ * m11 d - σ * m22 d = 0 ∧
      ρ * m12 d - τ * m12 d = 0 ∧
      ρ * m22 d - σ * m22 d - τ * m22 d = 0 ∧
      b * ρ * m11 d - b * σ * m22 d - b * τ * m22 d + ρ * m12 d = 0 := by
  rw [mem_rhoTauSigmaDer_iff_basis_pairs]
  have heq (x y : L3Algebra K b) :
      x = y ↔ toInner x 0 = toInner y 0 ∧ toInner x 1 = toInner y 1 := by
    constructor
    · rintro rfl; exact ⟨rfl, rfl⟩
    · rintro ⟨h0, h1⟩; ext i; fin_cases i <;> assumption
  have he1_0 : toInner (e₁ (K := K) (S := L3Algebra K b)) 0 = 1 :=
    coordEquiv_e₁_zero (K := K) (S := L3Algebra K b)
  have he1_1 : toInner (e₁ (K := K) (S := L3Algebra K b)) 1 = 0 :=
    coordEquiv_e₁_one (K := K) (S := L3Algebra K b)
  have he2_0 : toInner (e₂ (K := K) (S := L3Algebra K b)) 0 = 0 :=
    coordEquiv_e₂_zero (K := K) (S := L3Algebra K b)
  have he2_1 : toInner (e₂ (K := K) (S := L3Algebra K b)) 1 = 1 :=
    coordEquiv_e₂_one (K := K) (S := L3Algebra K b)
  have hd1_0 : toInner (d (e₁ (K := K))) 0 = m11 d :=
    coordEquiv_d_e₁_zero (K := K) (S := L3Algebra K b) d
  have hd1_1 : toInner (d (e₁ (K := K))) 1 = m21 d :=
    coordEquiv_d_e₁_one (K := K) (S := L3Algebra K b) d
  have hd2_0 : toInner (d (e₂ (K := K))) 0 = m12 d :=
    coordEquiv_d_e₂_zero (K := K) (S := L3Algebra K b) d
  have hd2_1 : toInner (d (e₂ (K := K))) 1 = m22 d :=
    coordEquiv_d_e₂_one (K := K) (S := L3Algebra K b) d
  have h01 : (0 : L3Algebra K b) = L3Algebra.of ![0, 0] := by ext i; fin_cases i <;> simp
  have hd0_0 : (d (L3Algebra.of ![0, 0])).toInner 0 = 0 := by
    rw [← h01, map_zero]
    exact congrFun L3Algebra.toInner_zero 0
  have hd0_1 : (d (L3Algebra.of ![0, 0])).toInner 1 = 0 := by
    rw [← h01, map_zero]
    exact congrFun L3Algebra.toInner_zero 1
  have hd_e1 : d (L3Algebra.of ![1, 0]) = d (e₁ (K := K)) := by
    congr 1; ext i; fin_cases i <;> simp [he1_0, he1_1]
  have hd_e2 : d (L3Algebra.of ![0, 1]) = d (e₂ (K := K)) := by
    congr 1; ext i; fin_cases i <;> simp [he2_0, he2_1]
  have hd_ve22 : d (L3Algebra.of ![b, 1]) = b • d (e₁ (K := K)) + d (e₂ (K := K)) := by
    have hvec : (L3Algebra.of ![b, 1] : L3Algebra K b) = b • e₁ (K := K) + e₂ (K := K) := by
      ext i; fin_cases i <;> simp [he1_0, he1_1, he2_0, he2_1]
    rw [hvec, map_add, map_smul]
  simp only [heq, DialgebraRing.dashv, DialgebraRing.vdash,
    L3Algebra.toInner_of, L3Algebra.toInner_smul, L3Algebra.toInner_add,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    he1_0, he1_1, he2_0, he2_1, hd1_0, hd1_1, hd2_0, hd2_1,
    Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_zero, zero_mul, mul_one, one_mul,
    zero_add, add_zero, hd0_0, hd0_1, hd_e1, hd_e2, hd_ve22]
  constructor
  · rintro ⟨⟨h1, _⟩, ⟨h2, h3⟩, _, ⟨h4, h5⟩, _, ⟨_, h6⟩, _, ⟨h7, _⟩⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · linear_combination -h1
    · linear_combination -h6
    · linear_combination h3 - h6
    · linear_combination h2
    · linear_combination h4
    · linear_combination h5
    · linear_combination h7
  · rintro ⟨e1, e2, e3, e4, e5, e6, e7⟩
    refine ⟨⟨?_, trivial⟩, ⟨?_, ?_⟩, ⟨trivial, ?_⟩, ⟨?_, ?_⟩,
      ⟨trivial, trivial⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · linear_combination -e1
    · linear_combination e4
    · linear_combination e3 - e2
    · linear_combination -e1
    · linear_combination e5
    · linear_combination e6
    · linear_combination -b * e2
    · linear_combination -e2
    · linear_combination -b * e1
    · linear_combination -e1
    · linear_combination e7
    · linear_combination e6 + b * e3

/-- Scalar system characterizing `d ∈ RhoTauSigmaDer K (L4Algebra K c) ρ τ σ`. -/
theorem L4Algebra.mem_rhoTauSigmaDer_iff (c ρ τ σ : K) (d : Module.End K (L4Algebra K c)) :
    d ∈ RhoTauSigmaDer K (L4Algebra K c) ρ τ σ ↔
      σ * m21 d = 0 ∧
      τ * m21 d = 0 ∧
      ρ * m21 d = 0 ∧
      ρ * m11 d - σ * m11 d - τ * m22 d = 0 ∧
      ρ * m12 d - σ * m12 d = 0 ∧
      ρ * m22 d - σ * m22 d - τ * m22 d = 0 ∧
      c * ρ * m11 d - c * σ * m22 d - c * τ * m22 d + ρ * m12 d = 0 := by
  rw [mem_rhoTauSigmaDer_iff_basis_pairs]
  have heq (x y : L4Algebra K c) :
      x = y ↔ toInner x 0 = toInner y 0 ∧ toInner x 1 = toInner y 1 := by
    constructor
    · rintro rfl; exact ⟨rfl, rfl⟩
    · rintro ⟨h0, h1⟩; ext i; fin_cases i <;> assumption
  have he1_0 : toInner (e₁ (K := K) (S := L4Algebra K c)) 0 = 1 :=
    coordEquiv_e₁_zero (K := K) (S := L4Algebra K c)
  have he1_1 : toInner (e₁ (K := K) (S := L4Algebra K c)) 1 = 0 :=
    coordEquiv_e₁_one (K := K) (S := L4Algebra K c)
  have he2_0 : toInner (e₂ (K := K) (S := L4Algebra K c)) 0 = 0 :=
    coordEquiv_e₂_zero (K := K) (S := L4Algebra K c)
  have he2_1 : toInner (e₂ (K := K) (S := L4Algebra K c)) 1 = 1 :=
    coordEquiv_e₂_one (K := K) (S := L4Algebra K c)
  have hd1_0 : toInner (d (e₁ (K := K))) 0 = m11 d :=
    coordEquiv_d_e₁_zero (K := K) (S := L4Algebra K c) d
  have hd1_1 : toInner (d (e₁ (K := K))) 1 = m21 d :=
    coordEquiv_d_e₁_one (K := K) (S := L4Algebra K c) d
  have hd2_0 : toInner (d (e₂ (K := K))) 0 = m12 d :=
    coordEquiv_d_e₂_zero (K := K) (S := L4Algebra K c) d
  have hd2_1 : toInner (d (e₂ (K := K))) 1 = m22 d :=
    coordEquiv_d_e₂_one (K := K) (S := L4Algebra K c) d
  have h01 : (0 : L4Algebra K c) = L4Algebra.of ![0, 0] := by ext i; fin_cases i <;> simp
  have hd0_0 : (d (L4Algebra.of ![0, 0])).toInner 0 = 0 := by
    rw [← h01, map_zero]
    exact congrFun L4Algebra.toInner_zero 0
  have hd0_1 : (d (L4Algebra.of ![0, 0])).toInner 1 = 0 := by
    rw [← h01, map_zero]
    exact congrFun L4Algebra.toInner_zero 1
  have hd_e1 : d (L4Algebra.of ![1, 0]) = d (e₁ (K := K)) := by
    congr 1; ext i; fin_cases i <;> simp [he1_0, he1_1]
  have hd_e2 : d (L4Algebra.of ![0, 1]) = d (e₂ (K := K)) := by
    congr 1; ext i; fin_cases i <;> simp [he2_0, he2_1]
  have hd_de22 : d (L4Algebra.of ![c, 1]) = c • d (e₁ (K := K)) + d (e₂ (K := K)) := by
    have hvec : (L4Algebra.of ![c, 1] : L4Algebra K c) = c • e₁ (K := K) + e₂ (K := K) := by
      ext i; fin_cases i <;> simp [he1_0, he1_1, he2_0, he2_1]
    rw [hvec, map_add, map_smul]
  simp only [heq, DialgebraRing.dashv, DialgebraRing.vdash,
    L4Algebra.toInner_of, L4Algebra.toInner_smul, L4Algebra.toInner_add,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    he1_0, he1_1, he2_0, he2_1, hd1_0, hd1_1, hd2_0, hd2_1,
    Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_zero, zero_mul, mul_one, one_mul,
    zero_add, add_zero, hd0_0, hd0_1, hd_e1, hd_e2, hd_de22]
  constructor
  · rintro ⟨_, _, ⟨_, h1⟩, ⟨h7, _⟩, ⟨h2, _⟩, _, ⟨h4, h3⟩, ⟨h5, h6⟩⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · linear_combination -h1
    · linear_combination -h2
    · linear_combination h3 - h1
    · linear_combination h4
    · linear_combination h5
    · linear_combination h6
    · linear_combination h7
  · rintro ⟨e1, e2, e3, e4, e5, e6, e7⟩
    refine ⟨⟨trivial, trivial⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩,
      ⟨?_, trivial⟩, ⟨trivial, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · linear_combination -c * e2
    · linear_combination -e2
    · linear_combination -c * e1
    · linear_combination -e1
    · linear_combination e7
    · linear_combination e6 + c * e3
    · linear_combination -e2
    · linear_combination -e2
    · linear_combination e4
    · linear_combination e3 - e1
    · linear_combination e5
    · linear_combination e6

/-- Scalar system characterizing `d ∈ RhoTauSigmaDer K (L5Algebra K a c) ρ τ σ`. -/
theorem L5Algebra.mem_rhoTauSigmaDer_iff (a c ρ τ σ : K) (d : Module.End K (L5Algebra K a c)) :
    d ∈ RhoTauSigmaDer K (L5Algebra K a c) ρ τ σ ↔
      σ * m21 d = 0 ∧
      τ * m21 d = 0 ∧
      a * ρ * m21 d - σ * m21 d = 0 ∧
      c * ρ * m21 d + ρ * m22 d - σ * m22 d - τ * m22 d = 0 ∧
      c * ρ * m11 d - c * σ * m22 d - c * τ * m22 d + ρ * m12 d = 0 ∧
      a * ρ * m11 d - a * σ * m11 d - a * τ * m22 d = 0 ∧
      c * (1 - a) * (ρ * m11 d - σ * m22 d - τ * m22 d) + ρ * m12 d - a * σ * m12 d = 0 := by
  rw [mem_rhoTauSigmaDer_iff_basis_pairs]
  have heq (x y : L5Algebra K a c) :
      x = y ↔ toInner x 0 = toInner y 0 ∧ toInner x 1 = toInner y 1 := by
    constructor
    · rintro rfl; exact ⟨rfl, rfl⟩
    · rintro ⟨h0, h1⟩; ext i; fin_cases i <;> assumption
  have he1_0 : toInner (e₁ (K := K) (S := L5Algebra K a c)) 0 = 1 :=
    coordEquiv_e₁_zero (K := K) (S := L5Algebra K a c)
  have he1_1 : toInner (e₁ (K := K) (S := L5Algebra K a c)) 1 = 0 :=
    coordEquiv_e₁_one (K := K) (S := L5Algebra K a c)
  have he2_0 : toInner (e₂ (K := K) (S := L5Algebra K a c)) 0 = 0 :=
    coordEquiv_e₂_zero (K := K) (S := L5Algebra K a c)
  have he2_1 : toInner (e₂ (K := K) (S := L5Algebra K a c)) 1 = 1 :=
    coordEquiv_e₂_one (K := K) (S := L5Algebra K a c)
  have hd1_0 : toInner (d (e₁ (K := K))) 0 = m11 d :=
    coordEquiv_d_e₁_zero (K := K) (S := L5Algebra K a c) d
  have hd1_1 : toInner (d (e₁ (K := K))) 1 = m21 d :=
    coordEquiv_d_e₁_one (K := K) (S := L5Algebra K a c) d
  have hd2_0 : toInner (d (e₂ (K := K))) 0 = m12 d :=
    coordEquiv_d_e₂_zero (K := K) (S := L5Algebra K a c) d
  have hd2_1 : toInner (d (e₂ (K := K))) 1 = m22 d :=
    coordEquiv_d_e₂_one (K := K) (S := L5Algebra K a c) d
  have h01 : (0 : L5Algebra K a c) = L5Algebra.of ![0, 0] := by ext i; fin_cases i <;> simp
  have hd0_0 : (d (L5Algebra.of ![0, 0])).toInner 0 = 0 := by
    rw [← h01, map_zero]
    exact congrFun L5Algebra.toInner_zero 0
  have hd0_1 : (d (L5Algebra.of ![0, 0])).toInner 1 = 0 := by
    rw [← h01, map_zero]
    exact congrFun L5Algebra.toInner_zero 1
  have hd_de22 : d (L5Algebra.of ![c, 1]) = c • d (e₁ (K := K)) + d (e₂ (K := K)) := by
    have hvec : (L5Algebra.of ![c, 1] : L5Algebra K a c) = c • e₁ (K := K) + e₂ (K := K) := by
      ext i; fin_cases i <;> simp [he1_0, he1_1, he2_0, he2_1]
    rw [hvec, map_add, map_smul]
  have hd_ve21 : d (L5Algebra.of ![a, 0]) = a • d (e₁ (K := K)) := by
    have hvec : (L5Algebra.of ![a, 0] : L5Algebra K a c) = a • e₁ (K := K) := by
      ext i; fin_cases i <;> simp [he1_0, he1_1]
    rw [hvec, map_smul]
  have hd_ve22 : d (L5Algebra.of ![c * (1 - a), 1]) =
      (c * (1 - a)) • d (e₁ (K := K)) + d (e₂ (K := K)) := by
    have hvec : (L5Algebra.of ![c * (1 - a), 1] : L5Algebra K a c) =
        (c * (1 - a)) • e₁ (K := K) + e₂ (K := K) := by
      ext i; fin_cases i <;> simp [he1_0, he1_1, he2_0, he2_1]
    rw [hvec, map_add, map_smul]
  simp only [heq, DialgebraRing.dashv, DialgebraRing.vdash,
    L5Algebra.toInner_of, L5Algebra.toInner_smul, L5Algebra.toInner_add,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    he1_0, he1_1, he2_0, he2_1, hd1_0, hd1_1, hd2_0, hd2_1,
    Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_zero, zero_mul, mul_one, one_mul,
    zero_add, add_zero, hd0_0, hd0_1, hd_de22, hd_ve21, hd_ve22]
  constructor
  · rintro ⟨_, _, ⟨_, h1⟩, ⟨h5, h4⟩, _, ⟨_, h2⟩, ⟨h6, h3⟩, ⟨h7, _⟩⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · linear_combination -h1
    · linear_combination -h2
    · linear_combination h3
    · linear_combination h4
    · linear_combination h5
    · linear_combination h6 - c * (1 - a) * h1
    · linear_combination h7
  · rintro ⟨e1, e2, e3, e4, e5, e6, e7⟩
    refine ⟨⟨trivial, trivial⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩,
      ⟨?_, trivial⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · linear_combination -c * e2
    · linear_combination -e2
    · linear_combination -c * e1
    · linear_combination -e1
    · linear_combination e5
    · linear_combination e4
    · linear_combination -a * e2
    · linear_combination (a * c - c) * e2
    · linear_combination -e2
    · linear_combination e6 + (a * c - c) * e1
    · linear_combination e3
    · linear_combination e7
    · linear_combination e4 - c * e3 - c * e1

/-- Scalar system characterizing `d ∈ RhoTauSigmaDer K (L6Algebra K a) ρ τ σ`. -/
theorem L6Algebra.mem_rhoTauSigmaDer_iff (a ρ τ σ : K) (d : Module.End K (L6Algebra K a)) :
    d ∈ RhoTauSigmaDer K (L6Algebra K a) ρ τ σ ↔
      σ * m21 d = 0 ∧
      τ * m21 d = 0 ∧
      a * ρ * m21 d - σ * m21 d = 0 ∧
      ρ * m12 d = 0 ∧
      ρ * m22 d - σ * m22 d - τ * m22 d = 0 ∧
      a * ρ * m11 d - a * σ * m11 d - a * τ * m22 d = 0 ∧
      a * σ * m12 d = 0 := by
  rw [mem_rhoTauSigmaDer_iff_basis_pairs]
  have heq (x y : L6Algebra K a) :
      x = y ↔ x.toInner 0 = y.toInner 0 ∧ x.toInner 1 = y.toInner 1 := by
    constructor
    · rintro rfl; exact ⟨rfl, rfl⟩
    · rintro ⟨h0, h1⟩; ext i; fin_cases i <;> assumption
  have he1_0 : (e₁ (K := K) (S := L6Algebra K a)).toInner 0 = 1 :=
    coordEquiv_e₁_zero (K := K) (S := L6Algebra K a)
  have he1_1 : (e₁ (K := K) (S := L6Algebra K a)).toInner 1 = 0 :=
    coordEquiv_e₁_one (K := K) (S := L6Algebra K a)
  have he2_0 : (e₂ (K := K) (S := L6Algebra K a)).toInner 0 = 0 :=
    coordEquiv_e₂_zero (K := K) (S := L6Algebra K a)
  have he2_1 : (e₂ (K := K) (S := L6Algebra K a)).toInner 1 = 1 :=
    coordEquiv_e₂_one (K := K) (S := L6Algebra K a)
  have hd1_0 : (d (e₁ (K := K))).toInner 0 = m11 d :=
    coordEquiv_d_e₁_zero (K := K) (S := L6Algebra K a) d
  have hd1_1 : (d (e₁ (K := K))).toInner 1 = m21 d :=
    coordEquiv_d_e₁_one (K := K) (S := L6Algebra K a) d
  have hd2_0 : (d (e₂ (K := K))).toInner 0 = m12 d :=
    coordEquiv_d_e₂_zero (K := K) (S := L6Algebra K a) d
  have hd2_1 : (d (e₂ (K := K))).toInner 1 = m22 d :=
    coordEquiv_d_e₂_one (K := K) (S := L6Algebra K a) d
  have h01 : (0 : L6Algebra K a) = L6Algebra.of ![0, 0] := by ext i; fin_cases i <;> simp
  have hd0_0 : (d (L6Algebra.of ![0, 0])).toInner 0 = 0 := by
    rw [← h01, map_zero]
    exact congrFun L6Algebra.toInner_zero 0
  have hd0_1 : (d (L6Algebra.of ![0, 0])).toInner 1 = 0 := by
    rw [← h01, map_zero]
    exact congrFun L6Algebra.toInner_zero 1
  have hd_e2 : d (L6Algebra.of ![0, 1]) = d (e₂ (K := K)) := by
    congr 1; ext i; fin_cases i <;> simp [he2_0, he2_1]
  have hd_ve21 : d (L6Algebra.of ![a, 0]) = a • d (e₁ (K := K)) := by
    have hvec : (L6Algebra.of ![a, 0] : L6Algebra K a) = a • e₁ (K := K) := by
      ext i; fin_cases i <;> simp [he1_0, he1_1]
    rw [hvec, map_smul]
  simp only [heq, DialgebraRing.dashv, DialgebraRing.vdash,
    L6Algebra.toInner_of, L6Algebra.toInner_smul, L6Algebra.toInner_add,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    he1_0, he1_1, he2_0, he2_1, hd1_0, hd1_1, hd2_0, hd2_1,
    Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_zero, zero_mul, mul_one, one_mul,
    zero_add, add_zero, hd0_0, hd0_1, hd_e2, hd_ve21]
  constructor
  · rintro ⟨_, ⟨_, h2⟩, ⟨_, h1⟩, ⟨h4, h5⟩, _, _, ⟨h6, h3⟩, ⟨h7, _⟩⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · linear_combination -h1
    · linear_combination -h2
    · linear_combination h3
    · linear_combination h4
    · linear_combination h5
    · linear_combination h6
    · linear_combination h4 - h7
  · rintro ⟨e1, e2, e3, e4, e5, e6, e7⟩
    refine ⟨⟨trivial, trivial⟩, ⟨trivial, ?_⟩, ⟨trivial, ?_⟩, ⟨?_, ?_⟩,
      ⟨?_, trivial⟩, ⟨trivial, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · linear_combination -e2
    · linear_combination -e1
    · linear_combination e4
    · linear_combination e5
    · linear_combination -a * e2
    · linear_combination -e2
    · linear_combination e6
    · linear_combination e3
    · linear_combination e4 - e7
    · linear_combination e5

end Systems

end Papers.arxiv_2411_05716
