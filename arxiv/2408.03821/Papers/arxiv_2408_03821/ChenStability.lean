module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ionel-Dumitrel Ghiba, Franz Gmeineder,
   Sebastian Holthausen, Robert J. Martin, Patrizio Neff, "The Biot stress -- right stretch
   relation for the compressible Neo-Hooke-Ciarlet-Geymonat model and Rivlin's cube problem",
   arXiv:2408.03821v1, https://arxiv.org/abs/2408.03821. Original paper Copyright © 2024
   Ionel-Dumitrel Ghiba, Franz Gmeineder, Sebastian Holthausen, Robert J. Martin, Patrizio Neff,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors or copyright holders is implied. See README.md.
-/

public import Papers.arxiv_2408_03821.SectionThree
public import Papers.arxiv_2408_03821.SecondVarDecomposition

import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Chen (1987) Energetic Stability Criteria and Literal `\epsilon_{ij}` Counterexample

Formalization of Section 3.3 and Table 1 from `arXiv:2408.03821v1`:

1. **Energetic stability equivalences**:
   complete characterization of Eq. (3.12) (`∀ H, 0 ≤ secondVar W F H`) at diagonal and general
   `F = Q₁ * diagonal v * Q₂ ∈ GL⁺(3)` configurations, the distinct-singular-value equivalence
   (Eq. (3.12) ↔ corrected Eq. (3.13)), the two-equal-singular-values equivalence
   (Eq. (3.15)) for general `W` and for `cgEnergy M`, and positive semidefiniteness of `D^2 g`.
2. **Literal `\epsilon_{ij}` counterexample**:
   definition of `paperEpsilon` from Eq. (3.14) and Table 1, proof that
   `paperEpsilon i j = 1` for all `i ≠ j`, and concrete counterexample at `M = 1`,
   `v = ![1 / 2, 2 / 3, 3 / 4]` where `D T̂(v).PosDef` and all `paperEpsilon`-quotients are
   strictly positive yet `secondVar (cgEnergy 1) F Hskew = -553 / 112 < 0`.

## Main declarations

- `Papers.arxiv_2408_03821.chen_energeticStability_diag_iff`,
  `Papers.arxiv_2408_03821.chen_energeticStability_iff`,
  `Papers.arxiv_2408_03821.chen_energeticStability_distinct_iff`,
  `Papers.arxiv_2408_03821.chen_energeticStability_two_equal_iff`,
  `Papers.arxiv_2408_03821.cgEnergy_energeticStability_two_equal_iff`,
  `Papers.arxiv_2408_03821.chen_energeticStability_implies_hessian_posSemidef`.
- `Papers.arxiv_2408_03821.paperEpsilon`, `Papers.arxiv_2408_03821.paperEpsilon_def`,
  `Papers.arxiv_2408_03821.paperEpsilon_eq_one`,
  `Papers.arxiv_2408_03821.counterexample_chen_paperEpsilon`.

## Source correspondence

- `main-file2.tex` (`arXiv:2408.03821v1`), Section 3.3
  (Eqs. (3.12), (3.13), (3.15)) and Section 6.1 (Table 1).

## Formalization notes

- In `arXiv:2408.03821v1`, Section 3.3 (Eqs. (3.13)–(3.14)) and Table 1
  (lines 1900–1901) define `\epsilon_{ij} = 1` when `{i, j} = {1, 2}` or `{2, 3}` or `{3, 1}`
  and `-1` otherwise; since these three unordered pairs exhaust all distinct pairs `i ≠ j` in
  `{1, 2, 3}`, `\epsilon_{ij} = 1` identically and the `-1` branch `(T_i + T_j)/(λ_i + λ_j) ≥ 0`
  is omitted (`paperEpsilon_eq_one`, `counterexample_chen_paperEpsilon`).
-/

@[expose] public section

namespace Papers.arxiv_2408_03821

open Filter Finset Matrix Set Topology
open scoped ContDiff InnerProductSpace Matrix Matrix.Norms.Frobenius

/-! ### Section 1: Chen (1987) Energetic Stability Criteria -/

section EnergeticStabilityCriteria

/-- **Chen (1987) energetic stability criterion (arbitrary singular values)**: at `D = diagonal v`
(`∀ k, 0 < v k`), `0 ≤ secondVar W D H` for all `H` iff `D^2 g(v)` is positive semidefinite and
all `i ≠ j` shear and sum quotients are nonnegative. -/
theorem chen_energeticStability_diag_iff {W : Matrix (Fin 3) (Fin 3) ℝ → ℝ} {g : (Fin 3 → ℝ) → ℝ}
    (hW_cd : ContDiffOn ℝ 2 W {F : Matrix (Fin 3) (Fin 3) ℝ | 0 < F.det})
    (hW_iso : ∀ Q₁ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ Q₂ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ A : Matrix (Fin 3) (Fin 3) ℝ, 0 < A.det → W (Q₁ * A * Q₂) = W A)
    (hWg : ∀ v : Fin 3 → ℝ, (∀ k, 0 < v k) → W (Matrix.diagonal v) = g v)
    {v : Fin 3 → ℝ} (hv : ∀ k, 0 < v k) :
    (∀ H : Matrix (Fin 3) (Fin 3) ℝ, 0 ≤ secondVar W (Matrix.diagonal v) H) ↔
      (Elasticity.fderivMatrix (fun w r ↦ fderiv ℝ g w (Pi.single r 1)) v).PosSemidef ∧
        (∀ i j : Fin 3, i ≠ j → 0 ≤ chenShearQuotient g v i j) ∧
        (∀ i j : Fin 3, i ≠ j →
          0 ≤ (fderiv ℝ g v (Pi.single i 1) + fderiv ℝ g v (Pi.single j 1)) / (v i + v j)) := by
  have hhess_symm := chen_hessian_isHermitian hW_cd hWg hv
  have hshear_symm : ∀ i j : Fin 3, i ≠ j →
      chenShearQuotient g v i j = chenShearQuotient g v j i := fun _ _ hij ↦
    chenShearQuotient_symm hW_cd hW_iso hWg hv hij
  constructor
  · intro hstab
    refine ⟨?_, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
    · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨hhess_symm, fun h ↦ ?_⟩
      have h0 := hstab (Matrix.diagonal h)
      rw [chen_secondVar_eq hW_cd hW_iso hWg hv] at h0
      simpa only [Matrix.diagonal_apply_eq,
        Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 3) ≠ 1),
        Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 3) ≠ 0),
        Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 3) ≠ 2),
        Matrix.diagonal_apply_ne _ (by decide : (2 : Fin 3) ≠ 1),
        Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 3) ≠ 2),
        Matrix.diagonal_apply_ne _ (by decide : (2 : Fin 3) ≠ 0),
        add_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        star_trivial] using h0
    · have hp : ∀ a b : Fin 3, a < b → 0 ≤ chenShearQuotient g v a b := fun a b hab ↦ by
        have hstep : ∀ r s : Fin 3, r ≠ s →
            let H₀ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.single r s 1 + Matrix.single s r 1
            (fun k : Fin 3 ↦ H₀ k k) = 0 := fun r s hrs ↦ by
          ext k; fin_cases r <;> fin_cases s <;> try exact absurd rfl hrs
          all_goals fin_cases k <;> simp
        match a, b with
        | 0, 0 | 1, 0 | 1, 1 | 2, 0 | 2, 1 | 2, 2 => exact absurd hab (by decide)
        | 0, 1 =>
          have h0 := hstab (Matrix.single 0 1 1 + Matrix.single 1 0 1)
          rw [chen_secondVar_eq hW_cd hW_iso hWg hv, hstep 0 1 (by decide), zero_dotProduct,
            zero_add] at h0
          simp only [Matrix.add_apply, Matrix.single_apply, Fin.isValue] at h0; norm_num at h0
          linarith
        | 0, 2 =>
          have h0 := hstab (Matrix.single 0 2 1 + Matrix.single 2 0 1)
          rw [chen_secondVar_eq hW_cd hW_iso hWg hv, hstep 0 2 (by decide), zero_dotProduct,
            zero_add] at h0
          simp only [Matrix.add_apply, Matrix.single_apply, Fin.isValue] at h0; norm_num at h0
          linarith
        | 1, 2 =>
          have h0 := hstab (Matrix.single 1 2 1 + Matrix.single 2 1 1)
          rw [chen_secondVar_eq hW_cd hW_iso hWg hv, hstep 1 2 (by decide), zero_dotProduct,
            zero_add] at h0
          simp only [Matrix.add_apply, Matrix.single_apply, Fin.isValue] at h0; norm_num at h0
          linarith
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exact hp i j hlt
      · exact absurd rfl hij
      · rw [hshear_symm i j hij]; exact hp j i hgt
    · have hp : ∀ a b : Fin 3, a < b →
          0 ≤ (fderiv ℝ g v (Pi.single a 1) + fderiv ℝ g v (Pi.single b 1)) / (v a + v b) :=
        fun a b hab ↦ by
        have hstep : ∀ r s : Fin 3,
            let H₀ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.single r s 1 - Matrix.single s r 1
            (fun k : Fin 3 ↦ H₀ k k) = 0 := fun r s ↦ by
          ext k; fin_cases r <;> fin_cases s <;> fin_cases k <;> simp
        match a, b with
        | 0, 0 | 1, 0 | 1, 1 | 2, 0 | 2, 1 | 2, 2 => exact absurd hab (by decide)
        | 0, 1 =>
          have h0 := hstab (Matrix.single 0 1 1 - Matrix.single 1 0 1)
          rw [chen_secondVar_eq hW_cd hW_iso hWg hv, hstep 0 1, zero_dotProduct, zero_add] at h0
          simp only [Matrix.sub_apply, Matrix.single_apply, Fin.isValue] at h0; norm_num at h0
          linarith
        | 0, 2 =>
          have h0 := hstab (Matrix.single 0 2 1 - Matrix.single 2 0 1)
          rw [chen_secondVar_eq hW_cd hW_iso hWg hv, hstep 0 2, zero_dotProduct, zero_add] at h0
          simp only [Matrix.sub_apply, Matrix.single_apply, Fin.isValue] at h0; norm_num at h0
          linarith
        | 1, 2 =>
          have h0 := hstab (Matrix.single 1 2 1 - Matrix.single 2 1 1)
          rw [chen_secondVar_eq hW_cd hW_iso hWg hv, hstep 1 2, zero_dotProduct, zero_add] at h0
          simp only [Matrix.sub_apply, Matrix.single_apply, Fin.isValue] at h0; norm_num at h0
          linarith
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exact hp i j hlt
      · exact absurd rfl hij
      · rw [add_comm (fderiv ℝ g v (Pi.single i 1)), add_comm (v i)]
        exact hp j i hgt
  · rintro ⟨hpsd, hshear, hsum⟩ H
    rw [chen_secondVar_eq hW_cd hW_iso hWg hv]
    have hdiag_nn : 0 ≤ (fun k ↦ H k k) ⬝ᵥ
        (Elasticity.fderivMatrix (fun w r ↦ fderiv ℝ g w (Pi.single r 1)) v *ᵥ fun k ↦ H k k) := by
      simpa only [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2
        (fun k ↦ H k k)
    have hq01 := hshear 0 1 (by decide)
    have hq12 := hshear 1 2 (by decide)
    have hq02 := hshear 0 2 (by decide)
    have hs01 := hsum 0 1 (by decide)
    have hs12 := hsum 1 2 (by decide)
    have hs02 := hsum 0 2 (by decide)
    positivity

/-- **Chen (1987) energetic stability criterion at any `F ∈ GL⁺(3)`** with `SO(3) × SO(3)`
singular values `F = Q₁ * Matrix.diagonal v * Q₂`. -/
theorem chen_energeticStability_iff {W : Matrix (Fin 3) (Fin 3) ℝ → ℝ} {g : (Fin 3 → ℝ) → ℝ}
    (hW_cd : ContDiffOn ℝ 2 W {F : Matrix (Fin 3) (Fin 3) ℝ | 0 < F.det})
    (hW_iso : ∀ Q₁ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ Q₂ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ A : Matrix (Fin 3) (Fin 3) ℝ, 0 < A.det → W (Q₁ * A * Q₂) = W A)
    (hWg : ∀ v : Fin 3 → ℝ, (∀ k, 0 < v k) → W (Matrix.diagonal v) = g v)
    {F Q₁ Q₂ : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ₁ : Q₁ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hQ₂ : Q₂ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    {v : Fin 3 → ℝ} (hv : ∀ k, 0 < v k) (hF : F = Q₁ * Matrix.diagonal v * Q₂) :
    (∀ H : Matrix (Fin 3) (Fin 3) ℝ, 0 ≤ secondVar W F H) ↔
      (Elasticity.fderivMatrix (fun w r ↦ fderiv ℝ g w (Pi.single r 1)) v).PosSemidef ∧
        (∀ i j : Fin 3, i ≠ j → 0 ≤ chenShearQuotient g v i j) ∧
        (∀ i j : Fin 3, i ≠ j →
          0 ≤ (fderiv ℝ g v (Pi.single i 1) + fderiv ℝ g v (Pi.single j 1)) / (v i + v j)) := by
  have hD_pos : 0 < (Matrix.diagonal v).det := by
    rw [det_diagonal, Fin.prod_univ_three]; exact mul_pos (mul_pos (hv 0) (hv 1)) (hv 2)
  have heq : (∀ H : Matrix (Fin 3) (Fin 3) ℝ, 0 ≤ secondVar W F H) ↔
      (∀ H : Matrix (Fin 3) (Fin 3) ℝ, 0 ≤ secondVar W (Matrix.diagonal v) H) := by
    constructor
    · intro h H
      have h0 := h (Q₁ * H * Q₂)
      rw [hF, secondVar_conj_SO3 hW_iso hQ₁ hQ₂ hD_pos] at h0
      have hQ₁_L : Q₁ᵀ * Q₁ = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp hQ₁.1
      have hQ₂_R : Q₂ * Q₂ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).mp hQ₂.1
      have hid : Q₁ᵀ * (Q₁ * H * Q₂) * Q₂ᵀ = H := by
        calc Q₁ᵀ * (Q₁ * H * Q₂) * Q₂ᵀ
            = (Q₁ᵀ * Q₁) * H * (Q₂ * Q₂ᵀ) := by simp only [Matrix.mul_assoc]
          _ = H := by rw [hQ₁_L, hQ₂_R, Matrix.one_mul, Matrix.mul_one]
      rwa [hid] at h0
    · intro h H
      rw [hF, secondVar_conj_SO3 hW_iso hQ₁ hQ₂ hD_pos]
      exact h _
  exact heq.trans (chen_energeticStability_diag_iff hW_cd hW_iso hWg hv)

/-- **Corrected Section 3.3 equivalence Eq. (3.12) ↔ Eq. (3.13)** for distinct
singular values `v i ≠ v j` (`i ≠ j`): energetic stability holds iff both the `+1` difference
quotients `(T_i - T_j)/(v_i - v_j) ≥ 0` and `-1` sum quotients `(T_i + T_j)/(v_i + v_j) ≥ 0`
hold for all `i ≠ j` and `D^2 g(v)` is positive semidefinite. -/
theorem chen_energeticStability_distinct_iff {W : Matrix (Fin 3) (Fin 3) ℝ → ℝ}
    {g : (Fin 3 → ℝ) → ℝ}
    (hW_cd : ContDiffOn ℝ 2 W {F : Matrix (Fin 3) (Fin 3) ℝ | 0 < F.det})
    (hW_iso : ∀ Q₁ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ Q₂ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ A : Matrix (Fin 3) (Fin 3) ℝ, 0 < A.det → W (Q₁ * A * Q₂) = W A)
    (hWg : ∀ v : Fin 3 → ℝ, (∀ k, 0 < v k) → W (Matrix.diagonal v) = g v)
    {F Q₁ Q₂ : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ₁ : Q₁ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hQ₂ : Q₂ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    {v : Fin 3 → ℝ} (hv : ∀ k, 0 < v k) (hdist : Pairwise (fun i j ↦ v i ≠ v j))
    (hF : F = Q₁ * Matrix.diagonal v * Q₂) :
    (∀ H : Matrix (Fin 3) (Fin 3) ℝ, 0 ≤ secondVar W F H) ↔
      (Elasticity.fderivMatrix (fun w r ↦ fderiv ℝ g w (Pi.single r 1)) v).PosSemidef ∧
        (∀ i j : Fin 3, i ≠ j →
          0 ≤ (fderiv ℝ g v (Pi.single i 1) - fderiv ℝ g v (Pi.single j 1)) / (v i - v j)) ∧
        (∀ i j : Fin 3, i ≠ j →
          0 ≤ (fderiv ℝ g v (Pi.single i 1) + fderiv ℝ g v (Pi.single j 1)) / (v i + v j)) := by
  rw [chen_energeticStability_iff hW_cd hW_iso hWg hQ₁ hQ₂ hv hF]
  refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
  refine forall₃_congr fun i j hij ↦ ?_
  rw [chenShearQuotient_def, ite_eq_right (hdist hij)]

/-- **Section 3.3 specialization (Eq. (3.15))** for two equal singular values
`v = ![lam, lam, lam₃]` with `lam ≠ lam₃`: energetic stability holds iff `D^2 g(v)` is positive
semidefinite and the four inequalities of Eq. (3.15) hold. -/
theorem chen_energeticStability_two_equal_iff {W : Matrix (Fin 3) (Fin 3) ℝ → ℝ}
    {g : (Fin 3 → ℝ) → ℝ}
    (hW_cd : ContDiffOn ℝ 2 W {F : Matrix (Fin 3) (Fin 3) ℝ | 0 < F.det})
    (hW_iso : ∀ Q₁ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ Q₂ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ A : Matrix (Fin 3) (Fin 3) ℝ, 0 < A.det → W (Q₁ * A * Q₂) = W A)
    (hWg : ∀ v : Fin 3 → ℝ, (∀ k, 0 < v k) → W (Matrix.diagonal v) = g v)
    {lam lam₃ : ℝ} (hlam : 0 < lam) (hlam₃ : 0 < lam₃) (hne : lam ≠ lam₃) :
    let v : Fin 3 → ℝ := ![lam, lam, lam₃]
    let Hess := Elasticity.fderivMatrix (fun w r ↦ fderiv ℝ g w (Pi.single r 1)) v
    let T (i : Fin 3) := fderiv ℝ g v (Pi.single i 1)
    (∀ H : Matrix (Fin 3) (Fin 3) ℝ, 0 ≤ secondVar W (Matrix.diagonal v) H) ↔
      Hess.PosSemidef ∧
        0 ≤ Hess 0 0 - Hess 0 1 ∧
        0 ≤ (T 1 - T 2) / (lam - lam₃) ∧
        0 ≤ (T 1 + T 0) / (2 * lam) ∧
        0 ≤ (T 1 + T 2) / (lam + lam₃) := by
  dsimp only
  set v : Fin 3 → ℝ := ![lam, lam, lam₃]
  have hv0 : v 0 = lam := rfl
  have hv1 : v 1 = lam := rfl
  have hv2 : v 2 = lam₃ := rfl
  have hv : ∀ k : Fin 3, 0 < v k := fun k ↦ by fin_cases k <;> assumption
  obtain ⟨h10, hsym⟩ := chen_two_equal_symm hW_cd hW_iso hWg hv (by decide : (0 : Fin 3) ≠ 1) rfl
  rw [chen_energeticStability_diag_iff hW_cd hW_iso hWg hv]
  constructor
  · rintro ⟨hpsd, hshear, hsum⟩
    refine ⟨hpsd, ?_, ?_, ?_, ?_⟩
    · have h01 := hshear 0 1 (by decide)
      rwa [chenShearQuotient_def, hv0, hv1, ite_eq_left rfl] at h01
    · have h12 := hshear 1 2 (by decide)
      rwa [chenShearQuotient_def, hv1, hv2, ite_eq_right hne] at h12
    · have h10' := hsum 1 0 (by decide)
      rwa [hv1, hv0, ← two_mul] at h10'
    · have h12 := hsum 1 2 (by decide)
      rwa [hv1, hv2] at h12
  · rintro ⟨hpsd, hdiff, hq12, hsum10, hsum12⟩
    refine ⟨hpsd, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
    · match i, j with
      | 0, 0 | 1, 1 | 2, 2 => exact absurd rfl hij
      | 0, 1 => rwa [chenShearQuotient_def, hv0, hv1, ite_eq_left rfl]
      | 0, 2 => rwa [chenShearQuotient_def, hv0, hv2, ite_eq_right hne, h10]
      | 1, 0 => rwa [chenShearQuotient_def, hv1, hv0, ite_eq_left rfl, hsym]
      | 1, 2 => rwa [chenShearQuotient_def, hv1, hv2, ite_eq_right hne]
      | 2, 0 =>
        rw [chenShearQuotient_symm hW_cd hW_iso hWg hv (by decide : (2 : Fin 3) ≠ 0),
          chenShearQuotient_def, hv0, hv2, ite_eq_right hne, h10]
        exact hq12
      | 2, 1 =>
        rw [chenShearQuotient_symm hW_cd hW_iso hWg hv (by decide : (2 : Fin 3) ≠ 1),
          chenShearQuotient_def, hv1, hv2, ite_eq_right hne]
        exact hq12
    · match i, j with
      | 0, 0 | 1, 1 | 2, 2 => exact absurd rfl hij
      | 0, 1 => rw [hv0, hv1, ← two_mul, add_comm (fderiv ℝ g v (Pi.single 0 1))]; exact hsum10
      | 0, 2 => rw [hv0, hv2, h10]; exact hsum12
      | 1, 0 => rw [hv1, hv0, ← two_mul]; exact hsum10
      | 1, 2 => rw [hv1, hv2]; exact hsum12
      | 2, 0 =>
        rw [hv2, hv0, h10, add_comm (fderiv ℝ g v (Pi.single 2 1)), add_comm lam₃]; exact hsum12
      | 2, 1 =>
        rw [hv2, hv1, add_comm (fderiv ℝ g v (Pi.single 2 1)), add_comm lam₃]; exact hsum12

/-- Specialization of Eq. (3.15) to `cgEnergy M` at `diagonal ![lam, lam, lam₃]` (`lam ≠ lam₃`).
-/
theorem cgEnergy_energeticStability_two_equal_iff (M : ℝ) {lam lam₃ : ℝ} (hlam : 0 < lam)
    (hlam₃ : 0 < lam₃) (hne : lam ≠ lam₃) :
    let v : Fin 3 → ℝ := ![lam, lam, lam₃]
    let J := cgPrincipalBiotJac M v
    let T := cgPrincipalBiot M v
    (∀ H : Matrix (Fin 3) (Fin 3) ℝ, 0 ≤ secondVar (cgEnergy M) (Matrix.diagonal v) H) ↔
      J.PosSemidef ∧
        0 ≤ J 0 0 - J 0 1 ∧
        0 ≤ (T 1 - T 2) / (lam - lam₃) ∧
        0 ≤ (T 1 + T 0) / (2 * lam) ∧
        0 ≤ (T 1 + T 2) / (lam + lam₃) := by
  dsimp only
  have hW_iso : ∀ Q₁ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ Q₂ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ A : Matrix (Fin 3) (Fin 3) ℝ, 0 < A.det →
        cgEnergy M (Q₁ * A * Q₂) = cgEnergy M A := fun Q₁ hQ₁ Q₂ hQ₂ A _ ↦ by
    have h := neoHookeEnergy_specialOrthogonal_invariant 1 (hCGNormalized M) hQ₁ hQ₂ A
    simpa only [cgEnergy_def, neoHookeEnergy_apply] using h
  have hWg : ∀ w : Fin 3 → ℝ, (∀ k, 0 < w k) →
      cgEnergy M (Matrix.diagonal w) = cgPrincipalEnergy M w := fun w hw ↦ by
    simpa only [transpose_one, Matrix.one_mul, Matrix.mul_one] using
      cgEnergy_eq_cgPrincipalEnergy_of_pos M hw (Submonoid.one_mem _)
  have hv : ∀ k : Fin 3, 0 < (![lam, lam, lam₃] : Fin 3 → ℝ) k := fun k ↦ by
    fin_cases k <;> assumption
  have hgrad : ∀ w ∈ Elasticity.PosOrthant 3, ∀ k : Fin 3,
      fderiv ℝ (cgPrincipalEnergy M) w (Pi.single k 1) = cgPrincipalBiot M w k := fun w hw k ↦ by
    rw [(hasFDerivAt_cgPrincipalEnergy M hw).fderiv]
    simp [LinearMap.mk₂_apply, dotProduct_single]
  have hhess : Elasticity.fderivMatrix (fun w r ↦ fderiv ℝ (cgPrincipalEnergy M) w (Pi.single r 1))
      ![lam, lam, lam₃] = cgPrincipalBiotJac M ![lam, lam, lam₃] := by
    have hev : (fun w r ↦ fderiv ℝ (cgPrincipalEnergy M) w (Pi.single r 1)) =ᶠ[𝓝 ![lam, lam, lam₃]]
        cgPrincipalBiot M := by
      filter_upwards [(Elasticity.isOpen_posOrthant 3).mem_nhds hv] with w hw
      ext r; exact hgrad w hw r
    ext i j
    rw [Elasticity.fderivMatrix_apply, hev.fderiv_eq, ← Elasticity.fderivMatrix_apply,
      fderivMatrix_cgPrincipalBiot M hv]
  have hthm := chen_energeticStability_two_equal_iff (contDiffOn_cgEnergy M) hW_iso hWg
    hlam hlam₃ hne
  dsimp only at hthm
  simpa only [hhess, hgrad ![lam, lam, lam₃] hv] using hthm

/-- Section 3.3 remark (lines 1463–1467): energetic stability at `F = Q₁ * diagonal v * Q₂` implies
positive semidefiniteness of `D T̂(v) = D^2 g(v)`. -/
theorem chen_energeticStability_implies_hessian_posSemidef {W : Matrix (Fin 3) (Fin 3) ℝ → ℝ}
    {g : (Fin 3 → ℝ) → ℝ}
    (hW_cd : ContDiffOn ℝ 2 W {F : Matrix (Fin 3) (Fin 3) ℝ | 0 < F.det})
    (hW_iso : ∀ Q₁ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ Q₂ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ A : Matrix (Fin 3) (Fin 3) ℝ, 0 < A.det → W (Q₁ * A * Q₂) = W A)
    (hWg : ∀ v : Fin 3 → ℝ, (∀ k, 0 < v k) → W (Matrix.diagonal v) = g v)
    {F Q₁ Q₂ : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ₁ : Q₁ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hQ₂ : Q₂ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    {v : Fin 3 → ℝ} (hv : ∀ k, 0 < v k) (hF : F = Q₁ * Matrix.diagonal v * Q₂)
    (hstab : ∀ H : Matrix (Fin 3) (Fin 3) ℝ, 0 ≤ secondVar W F H) :
    (Elasticity.fderivMatrix (fun w r ↦ fderiv ℝ g w (Pi.single r 1)) v).PosSemidef :=
  ((chen_energeticStability_iff hW_cd hW_iso hWg hQ₁ hQ₂ hv hF).mp hstab).1

end EnergeticStabilityCriteria

/-! ### Section 2: Counterexample for the Literal `\epsilon_{ij}` Formula in Eq. (3.13) -/

section EpsilonErratum

/-- Literal sign function `\epsilon_{ij}` written in Section 3.3 (Eqs. (1446)–(1449)) and
Table 1 (lines 1900–1901) of `arXiv:2408.03821v1`: `1` if `{i, j} = {0, 1}`, `{1, 2}`, or
`{2, 0}`, and `-1` otherwise. -/
def paperEpsilon (i j : Fin 3) : ℝ :=
  if ({i, j} : Finset (Fin 3)) = {0, 1} ∨ ({i, j} : Finset (Fin 3)) = {1, 2} ∨
      ({i, j} : Finset (Fin 3)) = {2, 0} then 1 else -1

theorem paperEpsilon_def (i j : Fin 3) :
    paperEpsilon i j =
      if ({i, j} : Finset (Fin 3)) = {0, 1} ∨ ({i, j} : Finset (Fin 3)) = {1, 2} ∨
          ({i, j} : Finset (Fin 3)) = {2, 0} then 1 else -1 := rfl

/-- Because every distinct unordered pair `{i, j} ⊂ Fin 3` equals `{0, 1}`, `{1, 2}`, or
`{2, 0}`, `paperEpsilon i j = 1` for all `i ≠ j`. -/
@[simp, grind =]
theorem paperEpsilon_eq_one {i j : Fin 3} (hij : i ≠ j) : paperEpsilon i j = 1 := by
  rw [paperEpsilon_def, ite_eq_left]
  fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
  all_goals decide

/-- **Concrete counterexample to the literal `\epsilon_{ij}` formulation of Eq. (3.13) and
Table 1**: for `M = 1` (`cgEnergy 1`), at the strictly positive diagonal deformation
`F = diagonal ![1 / 2, 2 / 3, 3 / 4]`, `D T̂(v)` is positive definite and every literal
`paperEpsilon`-quotient `(T_i - \epsilon_{ij} T_j) / (v_i - \epsilon_{ij} v_j)` (`i ≠ j`) is
strictly positive, yet `secondVar (cgEnergy 1) F Hskew = -553 / 112 < 0` along the skew
perturbation `Hskew = Matrix.single 0 1 1 - Matrix.single 1 0 1`. -/
theorem counterexample_chen_paperEpsilon :
    let v : Fin 3 → ℝ := ![1 / 2, 2 / 3, 3 / 4]
    let F : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal v
    let Hskew : Matrix (Fin 3) (Fin 3) ℝ := Matrix.single 0 1 1 - Matrix.single 1 0 1
    (∀ i, 0 < v i) ∧ 0 < F.det ∧
      (cgPrincipalBiotJac 1 v).PosDef ∧
      (∀ i j : Fin 3, i ≠ j →
        0 < (cgPrincipalBiot 1 v i - paperEpsilon i j * cgPrincipalBiot 1 v j) /
          (v i - paperEpsilon i j * v j)) ∧
      secondVar (cgEnergy 1) F Hskew < 0 := by
  let v : Fin 3 → ℝ := ![1 / 2, 2 / 3, 3 / 4]
  let F : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal v
  let Hskew : Matrix (Fin 3) (Fin 3) ℝ := Matrix.single 0 1 1 - Matrix.single 1 0 1
  have hv : ∀ i, 0 < v i := fun i ↦ by fin_cases i <;> norm_num [v]
  have hFdet : 0 < F.det := by
    rw [det_diagonal, Fin.prod_univ_three]; norm_num [v]
  have hJpd : (cgPrincipalBiotJac 1 v).PosDef := by
    rw [Elasticity.posDef_iff_isSylvesterPosDef3, Elasticity.isSylvesterPosDef3_iff]
    refine ⟨cgPrincipalBiotJac_isSymm 1 v, ?_, ?_, ?_⟩
    · simp only [cgPrincipalBiotJac_def, Matrix.of_apply, v, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      norm_num
    · simp only [cgPrincipalBiotJac_def, Matrix.of_apply, v, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      norm_num
    · rw [det_fin_three]
      simp only [cgPrincipalBiotJac_def, Matrix.of_apply, v, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      norm_num
  have hquot : ∀ i j : Fin 3, i ≠ j →
      0 < (cgPrincipalBiot 1 v i - paperEpsilon i j * cgPrincipalBiot 1 v j) /
        (v i - paperEpsilon i j * v j) := by
    intro i j hij
    rw [paperEpsilon_eq_one hij, one_mul, one_mul]
    fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
    all_goals
      dsimp only [cgPrincipalBiot_def, v]
      norm_num
  have hW_iso : ∀ Q₁ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ Q₂ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ A : Matrix (Fin 3) (Fin 3) ℝ, 0 < A.det →
        cgEnergy 1 (Q₁ * A * Q₂) = cgEnergy 1 A := fun Q₁ hQ₁ Q₂ hQ₂ A _ ↦ by
    have h := neoHookeEnergy_specialOrthogonal_invariant 1 (hCGNormalized 1) hQ₁ hQ₂ A
    simpa only [cgEnergy_def, neoHookeEnergy_apply] using h
  have hWg : ∀ w : Fin 3 → ℝ, (∀ k, 0 < w k) →
      cgEnergy 1 (Matrix.diagonal w) = cgPrincipalEnergy 1 w := fun w hw ↦ by
    simpa only [transpose_one, Matrix.one_mul, Matrix.mul_one] using
      cgEnergy_eq_cgPrincipalEnergy_of_pos 1 hw (Submonoid.one_mem _)
  have hgrad : ∀ k : Fin 3, fderiv ℝ (cgPrincipalEnergy 1) v (Pi.single k 1) =
      cgPrincipalBiot 1 v k := fun k ↦ by
    rw [(hasFDerivAt_cgPrincipalEnergy 1 hv).fderiv]
    simp [LinearMap.mk₂_apply, dotProduct_single]
  have hsec := chen_secondVar_eq (contDiffOn_cgEnergy 1) hW_iso hWg hv Hskew
  have hdiag0 : (fun k : Fin 3 ↦ Hskew k k) = 0 := by
    ext k; fin_cases k <;> simp [Hskew]
  have hsec_neg : secondVar (cgEnergy 1) F Hskew < 0 := by
    change secondVar (cgEnergy 1) (Matrix.diagonal v) Hskew < 0
    rw [hsec, hdiag0, zero_dotProduct, hgrad 0, hgrad 1]
    dsimp only [Hskew, Matrix.sub_apply, Matrix.single_apply, cgPrincipalBiot_def, v]
    norm_num
  exact ⟨hv, hFdet, hJpd, hquot, hsec_neg⟩

end EpsilonErratum

end Papers.arxiv_2408_03821
