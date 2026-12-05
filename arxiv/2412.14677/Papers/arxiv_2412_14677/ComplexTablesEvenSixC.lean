module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Acus, A. Dargys, "Clifford geometric
   algebra: Real and complex spinor data tables", arXiv:2412.14677 (v1),
   https://arxiv.org/abs/2412.14677. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_14677.TableRepBasis

/-!
# Complex Spinor Data Table for Dimension $n = 6$, Part C ($Cl_{2,4}, Cl_{1,5}$)

This module formalizes every row (Items 1–7) of the remaining two complexified $8 \times 8$ spinor
data tables in Table XII (`complexSpinorTablesEven.tex`, lines 521–623) of
A. Acus and A. Dargys, `arXiv:2412.14677v1`, covering:

* $Cl_{2,4}[\mathbb{C}(8)]$,
* $Cl_{1,5}[\mathbb{C}(8)]$,

all under standard Lean axioms.

## Main declarations

* $Cl_{2,4}[\mathbb{C}(8)]$: `ccl24P`, `completeOrthogonalIdempotents_ccl24P`, `ccl24T`,
  `isIdempotentElem_ccl24T`, `isPrimitiveIdempotent_ccl24T`, `ccl24CornerRingEquiv`,
  `ccl24_corner_basis`, `ccl24IdealBasis`, `ccl24_ideal_span`, `ccl24GenMat`, `ccl24AlgEquiv`,
  `ccl24AlgEquiv_gen`, `ccl24Spinor`, `ccl24AlgEquiv_spinor`, `ccl24Spinor_normSq`.
* $Cl_{1,5}[\mathbb{C}(8)]$: `ccl15P`, `completeOrthogonalIdempotents_ccl15P`, `ccl15T`,
  `isIdempotentElem_ccl15T`, `isPrimitiveIdempotent_ccl15T`, `ccl15CornerRingEquiv`,
  `ccl15_corner_basis`, `ccl15IdealBasis`, `ccl15_ideal_span`, `ccl15GenMat`, `ccl15AlgEquiv`,
  `ccl15AlgEquiv_gen`, `ccl15Spinor`, `ccl15AlgEquiv_spinor`, `ccl15Spinor_normSq`.

## Source correspondence

* `complexSpinorTablesEven.tex` lines 521–570 (`Table XII`):
  $Cl_{2,4}[\mathbb{C}(8)]$.
* `complexSpinorTablesEven.tex` lines 573–623 (`Table XII`):
  $Cl_{1,5}[\mathbb{C}(8)]$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_14677

open scoped Matrix ComplexConjugate symmDiff

/-! ### Private shared helpers for $n = 6$ complex blades and Gaussian coefficients -/

private def gAdd (a b : ℤ × ℤ) : ℤ × ℤ := (a.1 + b.1, a.2 + b.2)

private def gMul (a b : ℤ × ℤ) : ℤ × ℤ :=
  (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)

private def gConj (a : ℤ × ℤ) : ℤ × ℤ := (a.1, -a.2)

private def gCast (a : ℤ × ℤ) : ℂ := ⟨(a.1 : ℝ), (a.2 : ℝ)⟩

private def gSingle {d : ℕ} (j r : Fin d) : ℤ × ℤ := if r = j then (1, 0) else (0, 0)

private lemma gCast_add (a b : ℤ × ℤ) : gCast (gAdd a b) = gCast a + gCast b := by
  apply Complex.ext <;> simp [gCast, gAdd]

private lemma gCast_mul (a b : ℤ × ℤ) : gCast (gMul a b) = gCast a * gCast b := by
  apply Complex.ext <;> simp [gCast, gMul]

private lemma gCast_conj (a : ℤ × ℤ) : gCast (gConj a) = star (gCast a) := by
  apply Complex.ext <;> simp [gCast, gConj]

private lemma gCast_int (n : ℤ) : gCast (n, 0) = (n : ℂ) := by apply Complex.ext <;> simp [gCast]
private lemma gCast_one : gCast (1, 0) = 1 := by apply Complex.ext <;> simp [gCast]
private lemma gCast_neg_one : gCast (-1, 0) = -1 := by apply Complex.ext <;> simp [gCast]
private lemma gCast_I : gCast (0, 1) = Complex.I := by apply Complex.ext <;> simp [gCast]
private lemma gCast_neg_I : gCast (0, -1) = -Complex.I := by apply Complex.ext <;> simp [gCast]

private def bladeSignInt6 (p q : ℕ) (s t : Finset (Fin (p + q))) : ℤ :=
  (-1 : ℤ) ^ (∑ i ∈ s, (t.filter (· < i)).card) *
    ∏ i ∈ s ∩ t, if (i : ℕ) < p then (1 : ℤ) else -1

private lemma complexBlade_mul_eq_signInt6 (p q : ℕ) (s t : Finset (Fin (p + q))) :
    complexBlade p q s * complexBlade p q t =
      (bladeSignInt6 p q s t : ℂ) • complexBlade p q (s ∆ t) := by
  rw [complexBlade_mul_complexBlade]; congr 1; rw [bladeSignInt6, bladeMulSign_def]; push_cast
  congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_
  by_cases hi : (i : ℕ) < p
  · simp [hi]
  · simp [hi, TauCeti.realCliffordWeight_of_le (Nat.le_of_not_lt hi)]

private lemma complexBlade_smul_sq_one {p q : ℕ} {g : ℤ × ℤ} {s : Finset (Fin (p + q))}
    (h : gMul (gMul g g) (bladeSignInt6 p q s s, 0) = (1, 0)) :
    (gCast g • complexBlade p q s) * (gCast g • complexBlade p q s) = 1 := by
  rw [smul_mul_smul_comm, complexBlade_mul_eq_signInt6, symmDiff_self, Finset.bot_eq_empty,
    complexBlade_empty, smul_smul, ← gCast_int, ← gCast_mul, ← gCast_mul, h, gCast_one,
    one_smul]

private lemma commute_complexBlade_smul {p q : ℕ} (z₁ z₂ : ℂ) {s t : Finset (Fin (p + q))}
    (h : bladeSignInt6 p q s t = bladeSignInt6 p q t s) :
    Commute (z₁ • complexBlade p q s) (z₂ • complexBlade p q t) := by
  rw [Commute, SemiconjBy, smul_mul_smul_comm, smul_mul_smul_comm,
    complexBlade_mul_eq_signInt6, complexBlade_mul_eq_signInt6, symmDiff_comm t s, h,
    mul_comm z₁ z₂]

private lemma involutionCube_three_eq {p q : ℕ} (u₀ u₁ u₂ : ComplexCl p q) (b₀ b₁ b₂ : Bool) :
    involutionCube ![u₀, u₁, u₂] ![b₀, b₁, b₂] =
      involutionFactor u₀ b₀ * involutionFactor u₁ b₁ * involutionFactor u₂ b₂ := by
  rw [involutionCube_def]
  change involutionFactor u₀ b₀ * (involutionFactor u₁ b₁ * (involutionFactor u₂ b₂ * 1)) = _
  rw [mul_one, mul_assoc]

private lemma completeOrthogonalIdempotents_three {p q : ℕ} {u₀ u₁ u₂ : ComplexCl p q}
    (h0 : u₀ * u₀ = 1) (h1 : u₁ * u₁ = 1) (h2 : u₂ * u₂ = 1)
    (h01 : Commute u₀ u₁) (h02 : Commute u₀ u₂) (h12 : Commute u₁ u₂) :
    CompleteOrthogonalIdempotents (involutionCube ![u₀, u₁, u₂]) := by
  refine completeOrthogonalIdempotents_involutionCube (fun i ↦ by fin_cases i <;> assumption)
    (fun i j hij ↦ ?_)
  fin_cases i <;> fin_cases j <;> first
    | exact absurd rfl hij
    | exact h01 | exact h01.symm
    | exact h02 | exact h02.symm
    | exact h12 | exact h12.symm

private lemma completeOrthogonalIdempotents_three_blade {p q : ℕ} (g₀ g₁ g₂ : ℤ × ℤ)
    {s₀ s₁ s₂ : Finset (Fin (p + q))}
    (h0 : gMul (gMul g₀ g₀) (bladeSignInt6 p q s₀ s₀, 0) = (1, 0))
    (h1 : gMul (gMul g₁ g₁) (bladeSignInt6 p q s₁ s₁, 0) = (1, 0))
    (h2 : gMul (gMul g₂ g₂) (bladeSignInt6 p q s₂ s₂, 0) = (1, 0))
    (h01 : bladeSignInt6 p q s₀ s₁ = bladeSignInt6 p q s₁ s₀)
    (h02 : bladeSignInt6 p q s₀ s₂ = bladeSignInt6 p q s₂ s₀)
    (h12 : bladeSignInt6 p q s₁ s₂ = bladeSignInt6 p q s₂ s₁) :
    CompleteOrthogonalIdempotents
      (involutionCube ![gCast g₀ • complexBlade p q s₀, gCast g₁ • complexBlade p q s₁,
        gCast g₂ • complexBlade p q s₂]) :=
  completeOrthogonalIdempotents_three (complexBlade_smul_sq_one h0)
    (complexBlade_smul_sq_one h1) (complexBlade_smul_sq_one h2)
    (commute_complexBlade_smul _ _ h01) (commute_complexBlade_smul _ _ h02)
    (commute_complexBlade_smul _ _ h12)

private lemma scalarTrace_involutionCube_three_ttt {p q : ℕ} (z₀ z₁ z₂ : ℂ)
    {s₀ s₁ s₂ : Finset (Fin (p + q))}
    (h₀ : s₀ ≠ ∅) (h₁ : s₁ ≠ ∅) (h₂ : s₂ ≠ ∅)
    (h₀₁ : s₀ ∆ s₁ ≠ ∅) (h₀₂ : s₀ ∆ s₂ ≠ ∅) (h₁₂ : s₁ ∆ s₂ ≠ ∅)
    (h₀₁₂ : (s₀ ∆ s₁) ∆ s₂ ≠ ∅) :
    CliffordAlgebra.scalarTrace ((TauCeti.realCliffordForm p q).baseChange ℂ)
      (involutionCube
        ![z₀ • complexBlade p q s₀, z₁ • complexBlade p q s₁, z₂ • complexBlade p q s₂]
        ![true, true, true]) = (2 : ℂ)⁻¹ ^ 3 := by
  rw [involutionCube_three_eq]
  exact scalarTrace_involutionFactor_mul3_complex z₀ z₁ z₂ h₀ h₁ h₂ h₀₁ h₀₂ h₁₂ h₀₁₂

private lemma int_weight_complex_cast (p q : ℕ) (i : Fin (p + q)) :
    ((if (i : ℕ) < p then (1 : ℤ) else -1 : ℤ) : ℂ) =
      (TauCeti.realCliffordWeight p q i : ℂ) := by
  by_cases hi : (i : ℕ) < p
  · simp [hi]
  · simp [hi, TauCeti.realCliffordWeight_of_le (Nat.le_of_not_lt hi)]

private lemma complex_sq_of_gauss {p q d : ℕ} {σ : Fin (p + q) → Fin d → Fin d}
    {cG : Fin (p + q) → Fin d → ℤ × ℤ} (c : Fin (p + q) → Fin d → ℂ)
    (h : ∀ i r, gMul (cG i r) (cG i (σ i r)) = (if (i : ℕ) < p then 1 else -1, 0))
    (hcast : ∀ i r, c i r = gCast (cG i r)) (i : Fin (p + q)) (r : Fin d) :
    c i r * c i (σ i r) = (TauCeti.realCliffordWeight p q i : ℂ) := by
  rw [hcast, hcast, ← gCast_mul, h i r, gCast_int, int_weight_complex_cast]

private lemma complex_anti_of_gauss {p q d : ℕ} {σ : Fin (p + q) → Fin d → Fin d}
    {cG : Fin (p + q) → Fin d → ℤ × ℤ} (c : Fin (p + q) → Fin d → ℂ)
    (h : ∀ i j, i ≠ j → ∀ r,
      gAdd (gMul (cG i r) (cG j (σ i r))) (gMul (cG j r) (cG i (σ j r))) = (0, 0))
    (hcast : ∀ i r, c i r = gCast (cG i r))
    (i j : Fin (p + q)) (hij : i ≠ j) (r : Fin d) :
    c i r * c j (σ i r) + c j r * c i (σ j r) = 0 := by
  rw [hcast, hcast, hcast, hcast, ← gCast_mul, ← gCast_mul, ← gCast_add, h i j hij r, gCast_int]
  simp

private lemma complex_adj_of_gauss {p q d : ℕ} {σ : Fin (p + q) → Fin d → Fin d}
    {cG : Fin (p + q) → Fin d → ℤ × ℤ} (c : Fin (p + q) → Fin d → ℂ)
    (h : ∀ i r, gConj (cG i (σ i r)) = gMul (if (i : ℕ) < p then 1 else -1, 0) (cG i r))
    (hcast : ∀ i r, c i r = gCast (cG i r)) (i : Fin (p + q)) (r : Fin d) :
    star (c i (σ i r)) = (TauCeti.realCliffordWeight p q i : ℂ) • c i r := by
  rw [hcast, hcast, ← gCast_conj, h i r, gCast_mul, gCast_int, int_weight_complex_cast,
    smul_eq_mul]

private lemma one_add_smul_monoMat_diag {d : ℕ} (z : ℂ) {σ : Fin d → Fin d} {c : Fin d → ℂ}
    (hσ : ∀ r, σ r = r) :
    (1 : Matrix (Fin d) (Fin d) ℂ) + z • monoMat σ c = monoMat id (fun r ↦ 1 + z * c r) := by
  ext r s
  simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, monoMat_apply, hσ r, id_eq,
    smul_eq_mul]
  by_cases h : r = s
  · subst h; simp
  · simp [h, Ne.symm h]

private lemma monoMat_diag_half_mul3_complex {d : ℕ} [NeZero d]
    {σ₀ σ₁ σ₂ σ₃ σ₄ : Fin d → Fin d} {cG₀ cG₁ cG₂ cG₃ cG₄ : Fin d → ℤ × ℤ} (g₀ g₁ g₂ : ℤ × ℤ)
    (hσ₀ : ∀ r, σ₀ r = r) (hσ₂₁ : ∀ r, σ₂ (σ₁ r) = r) (hσ₄₃ : ∀ r, σ₄ (σ₃ r) = r)
    (hdiag : ∀ r : Fin d,
      gMul (gMul (gAdd (1, 0) (gMul g₀ (cG₀ r)))
          (gAdd (1, 0) (gMul g₁ (gMul (cG₁ r) (cG₂ (σ₁ r))))))
        (gAdd (1, 0) (gMul g₂ (gMul (cG₃ r) (cG₄ (σ₃ r))))) = if r = 0 then (8, 0) else (0, 0)) :
    ((2⁻¹ : ℂ) • ((1 : Matrix (Fin d) (Fin d) ℂ) +
        gCast g₀ • monoMat σ₀ (fun r ↦ gCast (cG₀ r)))) *
      ((2⁻¹ : ℂ) • ((1 : Matrix (Fin d) (Fin d) ℂ) +
        gCast g₁ • (monoMat σ₁ (fun r ↦ gCast (cG₁ r)) *
          monoMat σ₂ (fun r ↦ gCast (cG₂ r))))) *
      ((2⁻¹ : ℂ) • ((1 : Matrix (Fin d) (Fin d) ℂ) +
        gCast g₂ • (monoMat σ₃ (fun r ↦ gCast (cG₃ r)) *
          monoMat σ₄ (fun r ↦ gCast (cG₄ r))))) = matE 0 0 := by
  have hσc₁ : ∀ r, (σ₂ ∘ σ₁) r = r := hσ₂₁
  have hσc₂ : ∀ r, (σ₄ ∘ σ₃) r = r := hσ₄₃
  rw [monoMat_mul_monoMat, monoMat_mul_monoMat, one_add_smul_monoMat_diag (gCast g₀) hσ₀,
    one_add_smul_monoMat_diag (gCast g₁) hσc₁, one_add_smul_monoMat_diag (gCast g₂) hσc₂]
  simp only [smul_mul_smul_comm, monoMat_mul_monoMat]
  ext r s
  simp only [Matrix.smul_apply, monoMat_apply, Function.comp_apply, id_eq, smul_eq_mul,
    matE_apply]
  have hterm : ∀ x : Fin d,
      (1 + gCast g₀ * gCast (cG₀ x)) *
        (1 + gCast g₁ * (gCast (cG₁ x) * gCast (cG₂ (σ₁ x)))) *
        (1 + gCast g₂ * (gCast (cG₃ x) * gCast (cG₄ (σ₃ x)))) =
        gCast (gMul (gMul (gAdd (1, 0) (gMul g₀ (cG₀ x)))
            (gAdd (1, 0) (gMul g₁ (gMul (cG₁ x) (cG₂ (σ₁ x))))))
          (gAdd (1, 0) (gMul g₂ (gMul (cG₃ x) (cG₄ (σ₃ x)))))) := fun x ↦ by
    simp only [gCast_mul, gCast_add, gCast_one]
  by_cases hr0 : r = 0
  · by_cases hrs : s = r
    · simp only [hr0, hrs, ↓reduceIte, and_self, hterm 0, hdiag 0, gCast_int]; norm_num
    · have hs0 : s ≠ 0 := fun h ↦ hrs (h.trans hr0.symm); simp [hr0, hs0, Ne.symm hs0]
  · by_cases hrs : s = r
    · simp [hrs, hterm r, hdiag r, hr0, gCast_int, Ne.symm hr0]
    · simp [hrs, Ne.symm hr0]

private lemma complex6_lift_T {p q : ℕ}
    (ρ : ComplexCl p q →ₐ[ℂ] Matrix (Fin 8) (Fin 8) ℂ)
    {σ : Fin (p + q) → Fin 8 → Fin 8} {cG : Fin (p + q) → Fin 8 → ℤ × ℤ}
    (hgen : ∀ k, ρ (complexGen p q k) = monoMat (σ k) fun r ↦ gCast (cG k r))
    (g₀ g₁ g₂ : ℤ × ℤ) {k₀ k₁ k₂ k₃ k₄ : Fin (p + q)} (hk₁₂ : k₁ < k₂) (hk₃₄ : k₃ < k₄)
    (hσ₀ : ∀ r, σ k₀ r = r) (hσ₂₁ : ∀ r, σ k₂ (σ k₁ r) = r) (hσ₄₃ : ∀ r, σ k₄ (σ k₃ r) = r)
    (hdiag : ∀ r : Fin 8,
      gMul (gMul (gAdd (1, 0) (gMul g₀ (cG k₀ r)))
          (gAdd (1, 0) (gMul g₁ (gMul (cG k₁ r) (cG k₂ (σ k₁ r))))))
        (gAdd (1, 0) (gMul g₂ (gMul (cG k₃ r) (cG k₄ (σ k₃ r))))) =
        if r = 0 then (8, 0) else (0, 0)) :
    ρ (involutionCube ![gCast g₀ • complexGen p q k₀, gCast g₁ • complexBlade p q {k₁, k₂},
        gCast g₂ • complexBlade p q {k₃, k₄}] ![true, true, true]) = matE 0 0 := by
  rw [involutionCube_three_eq, involutionFactor_true, involutionFactor_true,
    involutionFactor_true, complexBlade_pair hk₁₂, complexBlade_pair hk₃₄]
  simp_rw [invOf_two_complexCl, ← Algebra.smul_def]
  rw [map_mul, map_mul, map_smul, map_smul, map_smul, map_add, map_add, map_add, map_one,
    map_smul, map_smul, map_mul, map_smul, map_mul, hgen k₀, hgen k₁, hgen k₂, hgen k₃, hgen k₄]
  exact monoMat_diag_half_mul3_complex g₀ g₁ g₂ hσ₀ hσ₂₁ hσ₄₃ hdiag

private lemma colMat_ext {d : ℕ} {K : Type*} [Zero K] {j : Fin d} {u v : Fin d → K}
    (h : ∀ r : Fin d, u r = v r) :
    colMat j u = colMat j v :=
  congrArg (colMat j) (funext h)

private lemma pi_single_eq_gauss {d : ℕ} (j r : Fin d) :
    (Pi.single j (1 : ℂ) : Fin d → ℂ) r = gCast (gSingle j r) := by
  by_cases hr : r = j
  · subst hr; simp [gSingle, gCast_one]
  · simp [gSingle, hr, gCast_int]

private lemma monoLift_gen_T_col {p q d : ℕ} [NeZero d]
    (ρ : ComplexCl p q →ₐ[ℂ] Matrix (Fin d) (Fin d) ℂ)
    {σ : Fin (p + q) → Fin d → Fin d} {cG : Fin (p + q) → Fin d → ℤ × ℤ}
    (hgen : ∀ k, ρ (complexGen p q k) = monoMat (σ k) fun r ↦ gCast (cG k r))
    {t : ComplexCl p q} (ht : ρ t = matE 0 0) {k : Fin (p + q)} {i : Fin d}
    (hint : ∀ r : Fin d, gMul (cG k r) (gSingle 0 (σ k r)) = gSingle i r) :
    ρ (complexGen p q k * t) = colMat 0 (Pi.single i 1) := by
  rw [map_mul, hgen, ht, matE_eq_colMat, monoMat_mul_colMat]
  refine colMat_ext fun r ↦ ?_
  rw [pi_single_eq_gauss 0, pi_single_eq_gauss i, ← gCast_mul, hint r]

private lemma monoLift_smul_gen_T_col {p q d : ℕ} [NeZero d]
    (ρ : ComplexCl p q →ₐ[ℂ] Matrix (Fin d) (Fin d) ℂ)
    {σ : Fin (p + q) → Fin d → Fin d} {cG : Fin (p + q) → Fin d → ℤ × ℤ}
    (hgen : ∀ k, ρ (complexGen p q k) = monoMat (σ k) fun r ↦ gCast (cG k r))
    {t : ComplexCl p q} (ht : ρ t = matE 0 0) (g : ℤ × ℤ) {k : Fin (p + q)} {i : Fin d}
    (hint : ∀ r : Fin d, gMul g (gMul (cG k r) (gSingle 0 (σ k r))) = gSingle i r) :
    ρ (gCast g • complexGen p q k * t) = colMat 0 (Pi.single i 1) := by
  rw [map_mul, map_smul, hgen, ht, matE_eq_colMat, smul_mul_assoc, monoMat_mul_colMat,
    smul_colMat]
  refine colMat_ext fun r ↦ ?_
  rw [Pi.smul_apply, smul_eq_mul, pi_single_eq_gauss 0, pi_single_eq_gauss i, ← gCast_mul,
    ← gCast_mul, hint r]

private lemma monoLift_pair_T_col {p q d : ℕ} [NeZero d]
    (ρ : ComplexCl p q →ₐ[ℂ] Matrix (Fin d) (Fin d) ℂ)
    {σ : Fin (p + q) → Fin d → Fin d} {cG : Fin (p + q) → Fin d → ℤ × ℤ}
    (hgen : ∀ k, ρ (complexGen p q k) = monoMat (σ k) fun r ↦ gCast (cG k r))
    {t : ComplexCl p q} (ht : ρ t = matE 0 0) {a b : Fin (p + q)} (hab : a < b) {i : Fin d}
    (hint : ∀ r : Fin d,
      gMul (cG a r) (gMul (cG b (σ a r)) (gSingle 0 (σ b (σ a r)))) = gSingle i r) :
    ρ (complexBlade p q {a, b} * t) = colMat 0 (Pi.single i 1) := by
  rw [complexBlade_pair hab, map_mul, map_mul, hgen, hgen, ht, matE_eq_colMat, mul_assoc,
    monoMat_mul_colMat, monoMat_mul_colMat]
  refine colMat_ext fun r ↦ ?_
  rw [pi_single_eq_gauss 0, pi_single_eq_gauss i, ← gCast_mul, ← gCast_mul, hint r]

private lemma monoLift_smul_pair_T_col {p q d : ℕ} [NeZero d]
    (ρ : ComplexCl p q →ₐ[ℂ] Matrix (Fin d) (Fin d) ℂ)
    {σ : Fin (p + q) → Fin d → Fin d} {cG : Fin (p + q) → Fin d → ℤ × ℤ}
    (hgen : ∀ k, ρ (complexGen p q k) = monoMat (σ k) fun r ↦ gCast (cG k r))
    {t : ComplexCl p q} (ht : ρ t = matE 0 0) (g : ℤ × ℤ) {a b : Fin (p + q)} (hab : a < b)
    {i : Fin d}
    (hint : ∀ r : Fin d,
      gMul g (gMul (cG a r) (gMul (cG b (σ a r)) (gSingle 0 (σ b (σ a r))))) = gSingle i r) :
    ρ (gCast g • complexBlade p q {a, b} * t) = colMat 0 (Pi.single i 1) := by
  rw [complexBlade_pair hab, map_mul, map_smul, map_mul, hgen, hgen, ht, matE_eq_colMat,
    smul_mul_assoc, mul_assoc, monoMat_mul_colMat, monoMat_mul_colMat, smul_colMat]
  refine colMat_ext fun r ↦ ?_
  rw [Pi.smul_apply, smul_eq_mul, pi_single_eq_gauss 0, pi_single_eq_gauss i, ← gCast_mul,
    ← gCast_mul, ← gCast_mul, hint r]

private lemma monoLift_triple_T_col {p q d : ℕ} [NeZero d]
    (ρ : ComplexCl p q →ₐ[ℂ] Matrix (Fin d) (Fin d) ℂ)
    {σ : Fin (p + q) → Fin d → Fin d} {cG : Fin (p + q) → Fin d → ℤ × ℤ}
    (hgen : ∀ k, ρ (complexGen p q k) = monoMat (σ k) fun r ↦ gCast (cG k r))
    {t : ComplexCl p q} (ht : ρ t = matE 0 0) {a b m : Fin (p + q)}
    (hab : a < b) (hbm : b < m) {i : Fin d}
    (hint : ∀ r : Fin d,
      gMul (cG a r) (gMul (cG b (σ a r)) (gMul (cG m (σ b (σ a r)))
        (gSingle 0 (σ m (σ b (σ a r)))))) = gSingle i r) :
    ρ (complexBlade p q {a, b, m} * t) = colMat 0 (Pi.single i 1) := by
  rw [complexBlade_triple hab hbm, map_mul, map_mul, map_mul, hgen, hgen, hgen, ht,
    matE_eq_colMat, mul_assoc, mul_assoc, monoMat_mul_colMat, monoMat_mul_colMat,
    monoMat_mul_colMat]
  refine colMat_ext fun r ↦ ?_
  rw [pi_single_eq_gauss 0, pi_single_eq_gauss i, ← gCast_mul, ← gCast_mul, ← gCast_mul, hint r]

private lemma monoLift_smul_triple_T_col {p q d : ℕ} [NeZero d]
    (ρ : ComplexCl p q →ₐ[ℂ] Matrix (Fin d) (Fin d) ℂ)
    {σ : Fin (p + q) → Fin d → Fin d} {cG : Fin (p + q) → Fin d → ℤ × ℤ}
    (hgen : ∀ k, ρ (complexGen p q k) = monoMat (σ k) fun r ↦ gCast (cG k r))
    {t : ComplexCl p q} (ht : ρ t = matE 0 0) (g : ℤ × ℤ) {a b m : Fin (p + q)}
    (hab : a < b) (hbm : b < m) {i : Fin d}
    (hint : ∀ r : Fin d,
      gMul g (gMul (cG a r) (gMul (cG b (σ a r)) (gMul (cG m (σ b (σ a r)))
        (gSingle 0 (σ m (σ b (σ a r))))))) = gSingle i r) :
    ρ (gCast g • complexBlade p q {a, b, m} * t) = colMat 0 (Pi.single i 1) := by
  rw [complexBlade_triple hab hbm, map_mul, map_smul, map_mul, map_mul, hgen, hgen, hgen, ht,
    matE_eq_colMat, smul_mul_assoc, mul_assoc, mul_assoc, monoMat_mul_colMat, monoMat_mul_colMat,
    monoMat_mul_colMat, smul_colMat]
  refine colMat_ext fun r ↦ ?_
  rw [Pi.smul_apply, smul_eq_mul, pi_single_eq_gauss 0, pi_single_eq_gauss i, ← gCast_mul,
    ← gCast_mul, ← gCast_mul, ← gCast_mul, hint r]

private lemma sum_colMat_single_complex {d : ℕ} (j : Fin d) (s : Fin d → ℂ) :
    ∑ i : Fin d, s i • colMat j (Pi.single i (1 : ℂ)) = colMat j s := by
  ext r c
  simp only [Matrix.sum_apply, Matrix.smul_apply, colMat_apply, smul_eq_mul]
  by_cases hc : c = j
  · subst hc; simp [Pi.single_apply]
  · simp [hc]

private lemma complex8_algEquiv_spinor_of_col {p q : ℕ}
    (ρ : ComplexCl p q ≃ₐ[ℂ] Matrix (Fin 8) (Fin 8) ℂ) (S : Fin 8 → ComplexCl p q)
    {Ψ : ComplexCl p q} {s : Fin 8 → ℂ} (hsum : Ψ = ∑ i : Fin 8, s i • S i)
    (hcolS : ∀ i : Fin 8, ρ (S i) = colMat 0 (Pi.single i 1)) :
    ρ Ψ =
        s 0 • (matE 0 0 : Matrix (Fin 8) (Fin 8) ℂ) + s 1 • matE 1 0 + s 2 • matE 2 0 +
          s 3 • matE 3 0 + s 4 • matE 4 0 + s 5 • matE 5 0 + s 6 • matE 6 0 +
          s 7 • matE 7 0 ∧
      ρ Ψ = colMat 0 s := by
  have hcol : ρ Ψ = colMat 0 s := by
    rw [hsum, map_sum]
    simp_rw [map_smul, hcolS]
    exact sum_colMat_single_complex 0 s
  refine ⟨?_, hcol⟩
  rw [hcol, colMat_eq_sum_matE, Fin.sum_univ_eight, add_assoc, add_assoc, add_assoc, add_assoc,
    add_assoc, add_assoc]

private lemma linearIndependent_and_span_complex8 {p q : ℕ} (hpq : p + q = 6)
    (ρ : ComplexCl p q ≃ₐ[ℂ] Matrix (Fin 8) (Fin 8) ℂ) {S : Fin 8 → ComplexCl p q}
    {t : ComplexCl p q} (ht : IsIdempotentElem t)
    (htr : CliffordAlgebra.scalarTrace ((TauCeti.realCliffordForm p q).baseChange ℂ) t =
      (2 : ℂ)⁻¹ ^ 3)
    (hmem : ∀ i : Fin 8, S i ∈ (Ideal.span {t} : Ideal (ComplexCl p q)))
    (hcol : ∀ i : Fin 8, ρ (S i) = colMat 0 (Pi.single i 1)) :
    LinearIndependent ℂ S ∧
      Submodule.span ℂ (Set.range S) =
        (Ideal.span {t} : Ideal (ComplexCl p q)).restrictScalars ℂ ∧
      (Ideal.span (Set.range S) : Ideal (ComplexCl p q)) = Ideal.span {t} := by
  have hli : LinearIndependent ℂ S := Fintype.linearIndependent_iff.mpr fun g hg ↦ by
    have hsum : ρ (∑ i : Fin 8, g i • S i) = colMat 0 g := by
      rw [map_sum]
      simp_rw [map_smul, hcol]
      exact sum_colMat_single_complex 0 g
    rw [hg, map_zero, ← colMat_zero 0] at hsum
    exact fun i ↦ congrFun (colMat_injective 0 hsum.symm) i
  have hdim : Module.finrank ℂ (Ideal.span {t} : Ideal (ComplexCl p q)) = 8 := by
    rw [finrank_span_complexCl_of_scalarTrace (by omega : 3 ≤ p + q) ht htr, hpq]
    norm_num
  have hsp := ideal_span_eq_of_linearIndependent t S hmem hli hdim
  refine ⟨hli, hsp, le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)⟩
  · rintro _ ⟨i, rfl⟩; exact hmem i
  · intro x hx
    rw [Set.mem_singleton_iff.mp hx]
    have hp : t ∈ Submodule.span ℂ (Set.range S) := by
      rw [hsp, Submodule.restrictScalars_mem]
      exact Ideal.subset_span rfl
    have hsub : Submodule.span ℂ (Set.range S) ≤
        (Ideal.span (Set.range S) : Ideal (ComplexCl p q)).restrictScalars ℂ :=
      Submodule.span_le.mpr fun _ hy ↦ Ideal.subset_span hy
    exact hsub hp

private lemma complex8_spinor_normSq_of_col {p q : ℕ}
    {σ : Fin (p + q) → Fin 8 → Fin 8} {c : Fin (p + q) → Fin 8 → ℂ}
    (hinv : ∀ i r, σ i (σ i r) = r)
    (hsq : ∀ i r, c i r * c i (σ i r) = (TauCeti.realCliffordWeight p q i : ℂ))
    (hcomm : ∀ i j, i ≠ j → ∀ r, σ j (σ i r) = σ i (σ j r))
    (hanti : ∀ i j, i ≠ j → ∀ r, c i r * c j (σ i r) + c j r * c i (σ j r) = 0)
    (hadj : ∀ i r, star (c i (σ i r)) = (TauCeti.realCliffordWeight p q i : ℂ) • c i r)
    (hdim : 2 ^ (p + q) = 8 * 8)
    (hcol : ∀ v : Fin 8 → ℂ,
      ∃ x : ComplexCl p q, monoGenLiftComplex σ c hinv hsq hcomm hanti x = colMat 0 v)
    {t Ψ : ComplexCl p q} {v : Fin 8 → ℂ}
    (ht : monoGenEquivComplex 0 σ c hinv hsq hcomm hanti hadj hdim hcol t = matE 0 0)
    (htr : CliffordAlgebra.scalarTrace ((TauCeti.realCliffordForm p q).baseChange ℂ) t =
      (2 : ℂ)⁻¹ ^ 3)
    (hΨ : monoGenEquivComplex 0 σ c hinv hsq hcomm hanti hadj hdim hcol Ψ = colMat 0 v) :
    complexSpinorNormSq p q Ψ = (8⁻¹ : ℂ) * ∑ r : Fin 8, (Complex.normSq (v r) : ℂ) := by
  let ρ := monoGenEquivComplex 0 σ c hinv hsq hcomm hanti hadj hdim hcol
  have h_hadj : ∀ i : Fin (p + q),
      (ρ.toAlgHom (complexGen p q i))ᴴ =
        (TauCeti.realCliffordWeight p q i : ℂ) • ρ.toAlgHom (complexGen p q i) := fun i ↦ by
    change (ρ (complexGen p q i))ᴴ =
      (TauCeti.realCliffordWeight p q i : ℂ) • ρ (complexGen p q i)
    rw [monoGenEquivComplex_apply]
    exact monoGenLiftComplex_adj σ c hinv hsq hcomm hanti hadj i
  have hn := (complexSpinorNormSq_eq_two_inv_pow_mul_trace ρ.toAlgHom ρ.injective h_hadj ht htr
    hΨ).1
  rw [hn, show (2 : ℂ)⁻¹ ^ 3 = 8⁻¹ by norm_num]

private lemma ideal_mem_eight {A : Type*} [Ring A] (t a₁ a₂ a₃ a₄ a₅ a₆ a₇ : A) :
    ∀ i : Fin 8,
      (![t, a₁ * t, a₂ * t, a₃ * t, a₄ * t, a₅ * t, a₆ * t, a₇ * t] i : A) ∈
        (Ideal.span {t} : Ideal A) := fun i ↦ by
  fin_cases i
  · exact Ideal.subset_span rfl
  all_goals exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)

private lemma complex8_corner_basis {p q : ℕ}
    (ρ : ComplexCl p q ≃ₐ[ℂ] Matrix (Fin 8) (Fin 8) ℂ) {t : ComplexCl p q}
    (ht : IsIdempotentElem t) (hρ : ρ t = matE 0 0) :
    t * 1 * t = t ∧ ρ (t * 1 * t) = (matE 0 0 : Matrix (Fin 8) (Fin 8) ℂ) := by
  have h1 : t * 1 * t = t := by rw [mul_one, ht.eq]
  exact ⟨h1, by rw [h1, hρ]⟩

private def ccl6Sigma : Fin 6 → Fin 8 → Fin 8 :=
  ![![0, 1, 2, 3, 4, 5, 6, 7],
    ![1, 0, 3, 2, 5, 4, 7, 6],
    ![1, 0, 3, 2, 5, 4, 7, 6],
    ![2, 3, 0, 1, 6, 7, 4, 5],
    ![2, 3, 0, 1, 6, 7, 4, 5],
    ![4, 5, 6, 7, 0, 1, 2, 3]]

private lemma ccl6_hinv : ∀ i r, ccl6Sigma i (ccl6Sigma i r) = r := by decide

private lemma ccl6_hcomm :
    ∀ i j, i ≠ j → ∀ r, ccl6Sigma j (ccl6Sigma i r) = ccl6Sigma i (ccl6Sigma j r) := by decide

/-! ### $Cl_{2,4}[\mathbb{C}(8)]$ (Table XII, Part 5) -/

/-- Row 1 idempotent cube $\{t_1, \dots, t_8\}$ of $\mathbb{C} \otimes_{\mathbb{R}} Cl_{2,4}$
generated by $(\mathbf{e}_1, \mathbf{e}_{23}, \mathrm{i}\mathbf{e}_{45})$. -/
noncomputable def ccl24P (ε : Fin 3 → Bool) : ComplexCl 2 4 :=
  involutionCube ![complexGen 2 4 0, complexBlade 2 4 {1, 2},
    Complex.I • complexBlade 2 4 {3, 4}] ε

/-- Definitional unfolding of `ccl24P`. -/
theorem ccl24P_def (ε : Fin 3 → Bool) :
    ccl24P ε = involutionCube ![complexGen 2 4 0, complexBlade 2 4 {1, 2},
      Complex.I • complexBlade 2 4 {3, 4}] ε := by rfl

/-- `ccl24P` forms a complete family of 8 mutually annihilating idempotents summing to $1$. -/
theorem completeOrthogonalIdempotents_ccl24P : CompleteOrthogonalIdempotents ccl24P := by
  have hcl : ccl24P =
      involutionCube
        ![gCast (1, 0) • complexBlade 2 4 {0}, gCast (1, 0) • complexBlade 2 4 {1, 2},
          gCast (0, 1) • complexBlade 2 4 {3, 4}] := by
    funext ε; rw [ccl24P_def, gCast_one, gCast_I, one_smul, one_smul, complexBlade_singleton]
  rw [hcl]
  exact completeOrthogonalIdempotents_three_blade (1, 0) (1, 0) (0, 1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Row 1 primitive idempotent
$t = \frac{1}{8}(1 + \mathbf{e}_1)(1 + \mathbf{e}_{23})(1 + \mathrm{i}\mathbf{e}_{45})$
of $\mathbb{C} \otimes_{\mathbb{R}} Cl_{2,4}$. -/
noncomputable def ccl24T : ComplexCl 2 4 := ccl24P ![true, true, true]

/-- Definitional unfolding of `ccl24T`. -/
theorem ccl24T_def : ccl24T = ccl24P ![true, true, true] := by rfl

/-- Factorization of `ccl24T` into three commuting involution factors. -/
theorem ccl24T_eq_mul :
    ccl24T =
      involutionFactor (complexGen 2 4 0) true *
        involutionFactor (complexBlade 2 4 {1, 2}) true *
        involutionFactor (Complex.I • complexBlade 2 4 {3, 4}) true :=
  involutionCube_three_eq _ _ _ true true true

/-- `ccl24T` is an idempotent element in $\mathbb{C} \otimes_{\mathbb{R}} Cl_{2,4}$. -/
theorem isIdempotentElem_ccl24T : IsIdempotentElem ccl24T :=
  completeOrthogonalIdempotents_ccl24P.idem _

private def ccl24CoeffZ : Fin 6 → Fin 8 → ℤ × ℤ :=
  ![![(1, 0), (-1, 0), (-1, 0), (1, 0), (-1, 0), (1, 0), (1, 0), (-1, 0)],
    ![(0, 1), (0, -1), (0, -1), (0, 1), (0, -1), (0, 1), (0, 1), (0, -1)],
    ![(0, -1), (0, -1), (0, 1), (0, 1), (0, 1), (0, 1), (0, -1), (0, -1)],
    ![(0, -1), (0, -1), (0, -1), (0, -1), (0, 1), (0, 1), (0, 1), (0, 1)],
    ![(-1, 0), (-1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (-1, 0), (-1, 0)],
    ![(0, -1), (0, -1), (0, -1), (0, -1), (0, -1), (0, -1), (0, -1), (0, -1)]]

private def ccl24Coeff (i : Fin 6) (r : Fin 8) : ℂ := gCast (ccl24CoeffZ i r)

/-- Row 4 complex $8 \times 8$ generator matrices $\hat{e}_1, \dots, \hat{e}_6$ of
$\mathbb{C} \otimes_{\mathbb{R}} Cl_{2,4}$. -/
def ccl24GenMat : Fin 6 → Matrix (Fin 8) (Fin 8) ℂ :=
  fun i ↦ monoMat (ccl6Sigma i) (ccl24Coeff i)

/-- Explicit row-monomial matrix description of `ccl24GenMat`. -/
theorem ccl24GenMat_def :
    ccl24GenMat =
      ![monoMat ![0, 1, 2, 3, 4, 5, 6, 7] ![1, -1, -1, 1, -1, 1, 1, -1],
        monoMat ![1, 0, 3, 2, 5, 4, 7, 6]
          ![Complex.I, -Complex.I, -Complex.I, Complex.I,
            -Complex.I, Complex.I, Complex.I, -Complex.I],
        monoMat ![1, 0, 3, 2, 5, 4, 7, 6]
          ![-Complex.I, -Complex.I, Complex.I, Complex.I,
            Complex.I, Complex.I, -Complex.I, -Complex.I],
        monoMat ![2, 3, 0, 1, 6, 7, 4, 5]
          ![-Complex.I, -Complex.I, -Complex.I, -Complex.I,
            Complex.I, Complex.I, Complex.I, Complex.I],
        monoMat ![2, 3, 0, 1, 6, 7, 4, 5] ![-1, -1, 1, 1, 1, 1, -1, -1],
        monoMat ![4, 5, 6, 7, 0, 1, 2, 3]
          ![-Complex.I, -Complex.I, -Complex.I, -Complex.I,
            -Complex.I, -Complex.I, -Complex.I, -Complex.I]] := by
  funext i; fin_cases i <;>
    (dsimp [ccl24GenMat]; congr 1; funext r; fin_cases r <;>
      simp [ccl24Coeff, ccl24CoeffZ, gCast_one, gCast_neg_one, gCast_I, gCast_neg_I])

private lemma ccl24_hsq :
    ∀ i r, ccl24Coeff i r * ccl24Coeff i (ccl6Sigma i r) =
      (TauCeti.realCliffordWeight 2 4 i : ℂ) :=
  complex_sq_of_gauss (p := 2) (q := 4) ccl24Coeff (by decide) (fun _ _ ↦ rfl)

private lemma ccl24_hanti :
    ∀ i j, i ≠ j → ∀ r,
      ccl24Coeff i r * ccl24Coeff j (ccl6Sigma i r) +
        ccl24Coeff j r * ccl24Coeff i (ccl6Sigma j r) = 0 :=
  complex_anti_of_gauss (p := 2) (q := 4) ccl24Coeff (by decide) (fun _ _ ↦ rfl)

private lemma ccl24_hadj :
    ∀ i r, star (ccl24Coeff i (ccl6Sigma i r)) =
      (TauCeti.realCliffordWeight 2 4 i : ℂ) • ccl24Coeff i r :=
  complex_adj_of_gauss (p := 2) (q := 4) ccl24Coeff (by decide) (fun _ _ ↦ rfl)

private noncomputable def ccl24Lift : ComplexCl 2 4 →ₐ[ℂ] Matrix (Fin 8) (Fin 8) ℂ :=
  monoGenLiftComplex ccl6Sigma ccl24Coeff ccl6_hinv ccl24_hsq ccl6_hcomm ccl24_hanti

private lemma ccl24Lift_gen (i : Fin 6) : ccl24Lift (complexGen 2 4 i) = ccl24GenMat i :=
  monoGenLiftComplex_gen (p := 2) (q := 4)
    ccl6Sigma ccl24Coeff ccl6_hinv ccl24_hsq ccl6_hcomm ccl24_hanti i

private lemma ccl24Lift_ccl24T : ccl24Lift ccl24T = matE 0 0 := by
  rw [ccl24T_def, ccl24P_def, ← one_smul ℂ (complexGen 2 4 0),
    ← one_smul ℂ (complexBlade 2 4 {1, 2}), ← gCast_one, ← gCast_I]
  exact complex6_lift_T ccl24Lift ccl24Lift_gen (1, 0) (1, 0) (0, 1)
    (by decide : (1 : Fin 6) < 2) (by decide : (3 : Fin 6) < 4)
    (by decide) (by decide) (by decide) (by decide)

/-- Row 3 / Row 5 complex 8-element basis
$\{t, \mathrm{i}\mathbf{e}_2 t, \mathrm{i}\mathbf{e}_4 t, \mathbf{e}_{24} t,
\mathrm{i}\mathbf{e}_6 t, \mathbf{e}_{26} t, \mathbf{e}_{46} t,
\mathrm{i}\mathbf{e}_{246} t\}$ of the minimal left ideal
$(\mathbb{C} \otimes_{\mathbb{R}} Cl_{2,4}) t$. -/
noncomputable def ccl24IdealBasis : Fin 8 → ComplexCl 2 4 :=
  ![ccl24T, Complex.I • complexGen 2 4 1 * ccl24T, Complex.I • complexGen 2 4 3 * ccl24T,
    complexBlade 2 4 {1, 3} * ccl24T, Complex.I • complexGen 2 4 5 * ccl24T,
    complexBlade 2 4 {1, 5} * ccl24T, complexBlade 2 4 {3, 5} * ccl24T,
    Complex.I • complexBlade 2 4 {1, 3, 5} * ccl24T]

/-- Definitional unfolding of `ccl24IdealBasis`. -/
theorem ccl24IdealBasis_def :
    ccl24IdealBasis =
      ![ccl24T, Complex.I • complexGen 2 4 1 * ccl24T,
        Complex.I • complexGen 2 4 3 * ccl24T, complexBlade 2 4 {1, 3} * ccl24T,
        Complex.I • complexGen 2 4 5 * ccl24T, complexBlade 2 4 {1, 5} * ccl24T,
        complexBlade 2 4 {3, 5} * ccl24T, Complex.I • complexBlade 2 4 {1, 3, 5} * ccl24T] := by
  rfl

private lemma ccl24Lift_idealBasis (i : Fin 8) :
    ccl24Lift (ccl24IdealBasis i) = colMat 0 (Pi.single i 1) := by
  have hg : ∀ k,
      ccl24Lift (complexGen 2 4 k) = monoMat (ccl6Sigma k) fun r ↦ gCast (ccl24CoeffZ k r) :=
    ccl24Lift_gen
  fin_cases i <;> dsimp [ccl24IdealBasis]
  · exact ccl24Lift_ccl24T.trans (matE_eq_colMat 0 0)
  · rw [← gCast_I]; exact monoLift_smul_gen_T_col ccl24Lift hg ccl24Lift_ccl24T (0, 1) (by decide)
  · rw [← gCast_I]; exact monoLift_smul_gen_T_col ccl24Lift hg ccl24Lift_ccl24T (0, 1) (by decide)
  · exact monoLift_pair_T_col ccl24Lift hg ccl24Lift_ccl24T (by decide) (by decide)
  · rw [← gCast_I]; exact monoLift_smul_gen_T_col ccl24Lift hg ccl24Lift_ccl24T (0, 1) (by decide)
  · exact monoLift_pair_T_col ccl24Lift hg ccl24Lift_ccl24T (by decide) (by decide)
  · exact monoLift_pair_T_col ccl24Lift hg ccl24Lift_ccl24T (by decide) (by decide)
  · rw [← gCast_I]
    exact monoLift_smul_triple_T_col ccl24Lift hg ccl24Lift_ccl24T (0, 1) (by decide) (by decide)
      (by decide)

/-- Canonical $\mathbb{C}$-algebra isomorphism
$\mathbb{C} \otimes_{\mathbb{R}} Cl_{2,4} \simeq_{\mathbb{C}} M_8(\mathbb{C})$. -/
noncomputable def ccl24AlgEquiv : ComplexCl 2 4 ≃ₐ[ℂ] Matrix (Fin 8) (Fin 8) ℂ :=
  monoGenEquivComplex (p := 2) (q := 4) (d := 8) 0 ccl6Sigma ccl24Coeff ccl6_hinv ccl24_hsq
    ccl6_hcomm ccl24_hanti ccl24_hadj (by norm_num)
    (colSpan_of_basis_complex 0 ccl24Lift ccl24IdealBasis ccl24Lift_idealBasis)

private lemma ccl24AlgEquiv_apply_eq (x : ComplexCl 2 4) : ccl24AlgEquiv x = ccl24Lift x :=
  monoGenEquivComplex_apply (p := 2) (q := 4) (d := 8) 0 ccl6Sigma ccl24Coeff ccl6_hinv
    ccl24_hsq ccl6_hcomm ccl24_hanti ccl24_hadj _ _ x

/-- Image of `ccl24T` under `ccl24AlgEquiv` is `matE 0 0`. -/
@[simp]
theorem ccl24AlgEquiv_ccl24T : ccl24AlgEquiv ccl24T = matE 0 0 := by
  rw [ccl24AlgEquiv_apply_eq, ccl24Lift_ccl24T]

/-- Row 4 complex $8 \times 8$ generator matrices $\hat{e}_1, \dots, \hat{e}_6$ of
$\mathbb{C} \otimes_{\mathbb{R}} Cl_{2,4}$. -/
theorem ccl24AlgEquiv_gen :
    (∀ i : Fin 6, ccl24AlgEquiv (complexGen 2 4 i) = ccl24GenMat i) ∧
      ccl24AlgEquiv (complexGen 2 4 0) =
        (matE 0 0 : Matrix (Fin 8) (Fin 8) ℂ) - matE 1 1 - matE 2 2 + matE 3 3 -
          matE 4 4 + matE 5 5 + matE 6 6 - matE 7 7 ∧
      ccl24AlgEquiv (complexGen 2 4 1) =
        Complex.I • ((matE 0 1 : Matrix (Fin 8) (Fin 8) ℂ) - matE 1 0 - matE 2 3 + matE 3 2 -
          matE 4 5 + matE 5 4 + matE 6 7 - matE 7 6) ∧
      ccl24AlgEquiv (complexGen 2 4 2) =
        Complex.I • (-(matE 0 1 : Matrix (Fin 8) (Fin 8) ℂ) - matE 1 0 + matE 2 3 + matE 3 2 +
          matE 4 5 + matE 5 4 - matE 6 7 - matE 7 6) ∧
      ccl24AlgEquiv (complexGen 2 4 3) =
        Complex.I • (-(matE 0 2 : Matrix (Fin 8) (Fin 8) ℂ) - matE 1 3 - matE 2 0 - matE 3 1 +
          matE 4 6 + matE 5 7 + matE 6 4 + matE 7 5) ∧
      ccl24AlgEquiv (complexGen 2 4 4) =
        -(matE 0 2 : Matrix (Fin 8) (Fin 8) ℂ) - matE 1 3 + matE 2 0 + matE 3 1 +
          matE 4 6 + matE 5 7 - matE 6 4 - matE 7 5 ∧
      ccl24AlgEquiv (complexGen 2 4 5) =
        Complex.I • (-(matE 0 4 : Matrix (Fin 8) (Fin 8) ℂ) - matE 1 5 - matE 2 6 - matE 3 7 -
          matE 4 0 - matE 5 1 - matE 6 2 - matE 7 3) := by
  refine ⟨fun i ↦ by rw [ccl24AlgEquiv_apply_eq, ccl24Lift_gen], ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    rw [ccl24AlgEquiv_apply_eq, ccl24Lift_gen, ccl24GenMat, monoMat_eq_sum_matE,
      Fin.sum_univ_eight]
    simp only [ccl6Sigma, ccl24Coeff, ccl24CoeffZ, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, gCast_one, gCast_neg_one, gCast_I, gCast_neg_I, one_smul, neg_smul,
      smul_add, smul_sub, smul_neg]
  all_goals abel

/-- `ccl24T` is a primitive idempotent in $\mathbb{C} \otimes_{\mathbb{R}} Cl_{2,4}$. -/
theorem isPrimitiveIdempotent_ccl24T : TauCeti.IsPrimitiveIdempotent ccl24T :=
  isPrimitiveIdempotent_of_algEquiv_matE 0 ccl24AlgEquiv ccl24AlgEquiv_ccl24T

/-- Row 2 ring isomorphism $t (\mathbb{C} \otimes_{\mathbb{R}} Cl_{2,4}) t \simeq \mathbb{C}$. -/
noncomputable def ccl24CornerRingEquiv : isIdempotentElem_ccl24T.Corner ≃+* ℂ :=
  cornerRingEquivOfMapMatE 0 ccl24AlgEquiv.toRingEquiv isIdempotentElem_ccl24T
    ccl24AlgEquiv_ccl24T

/-- Evaluation of `ccl24CornerRingEquiv` at the `(0, 0)` matrix entry. -/
@[simp]
theorem ccl24CornerRingEquiv_apply (x : isIdempotentElem_ccl24T.Corner) :
    ccl24CornerRingEquiv x = ccl24AlgEquiv x.1 0 0 :=
  cornerRingEquivOfMapMatE_apply 0 ccl24AlgEquiv.toRingEquiv isIdempotentElem_ccl24T
    ccl24AlgEquiv_ccl24T x

/-- Row 2 two-sided corner basis $\{t 1 t\} = \{t\}$ mapping to $\{E_{11}\}$. -/
theorem ccl24_corner_basis :
    ccl24T * 1 * ccl24T = ccl24T ∧
      ccl24AlgEquiv (ccl24T * 1 * ccl24T) = (matE 0 0 : Matrix (Fin 8) (Fin 8) ℂ) :=
  complex8_corner_basis ccl24AlgEquiv isIdempotentElem_ccl24T ccl24AlgEquiv_ccl24T

/-- Row 5 general algebraic spinor $\Psi(s)$ in $(\mathbb{C} \otimes_{\mathbb{R}} Cl_{2,4}) t$. -/
noncomputable def ccl24Spinor (s : Fin 8 → ℂ) : ComplexCl 2 4 :=
  (s 0 • 1 + (Complex.I * s 1) • complexGen 2 4 1 + (Complex.I * s 2) • complexGen 2 4 3 +
      s 3 • complexBlade 2 4 {1, 3} + (Complex.I * s 4) • complexGen 2 4 5 +
      s 5 • complexBlade 2 4 {1, 5} + s 6 • complexBlade 2 4 {3, 5} +
      (Complex.I * s 7) • complexBlade 2 4 {1, 3, 5}) * ccl24T

/-- Definitional unfolding of `ccl24Spinor`. -/
theorem ccl24Spinor_def (s : Fin 8 → ℂ) :
    ccl24Spinor s =
      (s 0 • 1 + (Complex.I * s 1) • complexGen 2 4 1 + (Complex.I * s 2) • complexGen 2 4 3 +
          s 3 • complexBlade 2 4 {1, 3} + (Complex.I * s 4) • complexGen 2 4 5 +
          s 5 • complexBlade 2 4 {1, 5} + s 6 • complexBlade 2 4 {3, 5} +
          (Complex.I * s 7) • complexBlade 2 4 {1, 3, 5}) * ccl24T := by rfl

/-- Row 6 complex $8 \times 8$ column-matrix representation $\hat{\Psi}$ of `ccl24Spinor s`. -/
theorem ccl24AlgEquiv_spinor (s : Fin 8 → ℂ) :
    ccl24AlgEquiv (ccl24Spinor s) =
        s 0 • (matE 0 0 : Matrix (Fin 8) (Fin 8) ℂ) + s 1 • matE 1 0 + s 2 • matE 2 0 +
          s 3 • matE 3 0 + s 4 • matE 4 0 + s 5 • matE 5 0 + s 6 • matE 6 0 +
          s 7 • matE 7 0 ∧
      ccl24AlgEquiv (ccl24Spinor s) = colMat 0 s := by
  have hsum : ccl24Spinor s = ∑ i : Fin 8, s i • ccl24IdealBasis i := by
    rw [ccl24Spinor_def, Fin.sum_univ_eight]
    simp only [ccl24IdealBasis_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      add_mul, smul_mul_assoc, one_mul, add_assoc, smul_smul, mul_comm _ Complex.I]
  exact complex8_algEquiv_spinor_of_col ccl24AlgEquiv ccl24IdealBasis hsum
    (fun i ↦ by rw [ccl24AlgEquiv_apply_eq, ccl24Lift_idealBasis])

private lemma ccl24_scalarTrace_T :
    CliffordAlgebra.scalarTrace ((TauCeti.realCliffordForm 2 4).baseChange ℂ) ccl24T =
      (2 : ℂ)⁻¹ ^ 3 := by
  rw [ccl24T_def, ccl24P_def, ← complexBlade_singleton, ← one_smul ℂ (complexBlade 2 4 {0}),
    ← one_smul ℂ (complexBlade 2 4 {1, 2})]
  exact scalarTrace_involutionCube_three_ttt 1 1 Complex.I (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Row 3: `ccl24IdealBasis` is a $\mathbb{C}$-basis of the minimal left ideal
$(\mathbb{C} \otimes_{\mathbb{R}} Cl_{2,4}) t$. -/
theorem ccl24_ideal_span :
    LinearIndependent ℂ ccl24IdealBasis ∧
      Submodule.span ℂ (Set.range ccl24IdealBasis) =
        (Ideal.span {ccl24T} : Ideal (ComplexCl 2 4)).restrictScalars ℂ ∧
      (Ideal.span (Set.range ccl24IdealBasis) : Ideal (ComplexCl 2 4)) = Ideal.span {ccl24T} :=
  linearIndependent_and_span_complex8 (by norm_num) ccl24AlgEquiv isIdempotentElem_ccl24T
    ccl24_scalarTrace_T (ideal_mem_eight ccl24T _ _ _ _ _ _ _)
    (fun i ↦ by rw [ccl24AlgEquiv_apply_eq, ccl24Lift_idealBasis])

/-- Row 7 squared spinor norm in $\mathbb{C} \otimes_{\mathbb{R}} Cl_{2,4}$:
$-\langle \mathbf{e}_{12} \cliffordconjugate{\Psi}^* \mathbf{e}_{12} \Psi \rangle_0 =
\frac{1}{8}\sum_{i=1}^8 |s_i|^2$. -/
theorem ccl24Spinor_normSq (s : Fin 8 → ℂ) :
    complexSpinorNormSq 2 4 (ccl24Spinor s) =
        -CliffordAlgebra.scalarTrace ((TauCeti.realCliffordForm 2 4).baseChange ℂ)
          (complexBlade 2 4 {0, 1} *
            CliffordAlgebra.complexConj (TauCeti.realCliffordForm 2 4) (star (ccl24Spinor s)) *
            complexBlade 2 4 {0, 1} * ccl24Spinor s) ∧
      complexSpinorNormSq 2 4 (ccl24Spinor s) =
        (8⁻¹ : ℂ) * ∑ r : Fin 8, (Complex.normSq (s r) : ℂ) := by
  refine ⟨?_, ?_⟩
  · have hdag := complexDagger_eq_posBlade_star (p := 2) (q := 4) (by decide) (ccl24Spinor s)
    rw [posIndexFinset_two, show 2 * (2 - 1) / 2 = 1 by norm_num, pow_one, neg_one_smul] at hdag
    rw [complexSpinorNormSq_def, hdag, neg_mul, map_neg]
  · exact complex8_spinor_normSq_of_col ccl6_hinv ccl24_hsq ccl6_hcomm ccl24_hanti ccl24_hadj
      (by norm_num) (colSpan_of_basis_complex 0 ccl24Lift ccl24IdealBasis ccl24Lift_idealBasis)
      ccl24AlgEquiv_ccl24T ccl24_scalarTrace_T (ccl24AlgEquiv_spinor s).2

/-! ### $Cl_{1,5}[\mathbb{C}(8)]$ (Table XII, Part 6) -/

/-- Row 1 idempotent cube $\{t_1, \dots, t_8\}$ of $\mathbb{C} \otimes_{\mathbb{R}} Cl_{1,5}$
generated by $(\mathbf{e}_1, \mathrm{i}\mathbf{e}_{23}, \mathrm{i}\mathbf{e}_{45})$. -/
noncomputable def ccl15P (ε : Fin 3 → Bool) : ComplexCl 1 5 :=
  involutionCube ![complexGen 1 5 0, Complex.I • complexBlade 1 5 {1, 2},
    Complex.I • complexBlade 1 5 {3, 4}] ε

/-- Definitional unfolding of `ccl15P`. -/
theorem ccl15P_def (ε : Fin 3 → Bool) :
    ccl15P ε = involutionCube ![complexGen 1 5 0, Complex.I • complexBlade 1 5 {1, 2},
      Complex.I • complexBlade 1 5 {3, 4}] ε := by rfl

/-- `ccl15P` forms a complete family of 8 mutually annihilating idempotents summing to $1$. -/
theorem completeOrthogonalIdempotents_ccl15P : CompleteOrthogonalIdempotents ccl15P := by
  have hcl : ccl15P =
      involutionCube
        ![gCast (1, 0) • complexBlade 1 5 {0}, gCast (0, 1) • complexBlade 1 5 {1, 2},
          gCast (0, 1) • complexBlade 1 5 {3, 4}] := by
    funext ε; rw [ccl15P_def, gCast_one, gCast_I, one_smul, complexBlade_singleton]
  rw [hcl]
  exact completeOrthogonalIdempotents_three_blade (1, 0) (0, 1) (0, 1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Row 1 primitive idempotent
$t = \frac{1}{8}(1 + \mathbf{e}_1)(1 + \mathrm{i}\mathbf{e}_{23})(1 + \mathrm{i}\mathbf{e}_{45})$
of $\mathbb{C} \otimes_{\mathbb{R}} Cl_{1,5}$. -/
noncomputable def ccl15T : ComplexCl 1 5 := ccl15P ![true, true, true]

/-- Definitional unfolding of `ccl15T`. -/
theorem ccl15T_def : ccl15T = ccl15P ![true, true, true] := by rfl

/-- Factorization of `ccl15T` into three commuting involution factors. -/
theorem ccl15T_eq_mul :
    ccl15T =
      involutionFactor (complexGen 1 5 0) true *
        involutionFactor (Complex.I • complexBlade 1 5 {1, 2}) true *
        involutionFactor (Complex.I • complexBlade 1 5 {3, 4}) true :=
  involutionCube_three_eq _ _ _ true true true

/-- `ccl15T` is an idempotent element in $\mathbb{C} \otimes_{\mathbb{R}} Cl_{1,5}$. -/
theorem isIdempotentElem_ccl15T : IsIdempotentElem ccl15T :=
  completeOrthogonalIdempotents_ccl15P.idem _

private def ccl15CoeffZ : Fin 6 → Fin 8 → ℤ × ℤ :=
  ![![(1, 0), (-1, 0), (-1, 0), (1, 0), (-1, 0), (1, 0), (1, 0), (-1, 0)],
    ![(-1, 0), (1, 0), (-1, 0), (1, 0), (0, -1), (0, -1), (0, 1), (0, 1)],
    ![(0, 1), (0, 1), (0, 1), (0, 1), (-1, 0), (1, 0), (1, 0), (-1, 0)],
    ![(-1, 0), (1, 0), (1, 0), (-1, 0), (0, -1), (0, -1), (0, -1), (0, -1)],
    ![(0, 1), (0, -1), (0, 1), (0, -1), (-1, 0), (-1, 0), (1, 0), (1, 0)],
    ![(-1, 0), (0, 1), (0, 1), (-1, 0), (1, 0), (0, 1), (0, 1), (1, 0)]]

private def ccl15Coeff (i : Fin 6) (r : Fin 8) : ℂ := gCast (ccl15CoeffZ i r)

/-- Row 4 complex $8 \times 8$ generator matrices $\hat{e}_1, \dots, \hat{e}_6$ of
$\mathbb{C} \otimes_{\mathbb{R}} Cl_{1,5}$. -/
def ccl15GenMat : Fin 6 → Matrix (Fin 8) (Fin 8) ℂ :=
  fun i ↦ monoMat (ccl6Sigma i) (ccl15Coeff i)

/-- Explicit row-monomial matrix description of `ccl15GenMat`. -/
theorem ccl15GenMat_def :
    ccl15GenMat =
      ![monoMat ![0, 1, 2, 3, 4, 5, 6, 7] ![1, -1, -1, 1, -1, 1, 1, -1],
        monoMat ![1, 0, 3, 2, 5, 4, 7, 6]
          ![-1, 1, -1, 1, -Complex.I, -Complex.I, Complex.I, Complex.I],
        monoMat ![1, 0, 3, 2, 5, 4, 7, 6]
          ![Complex.I, Complex.I, Complex.I, Complex.I, -1, 1, 1, -1],
        monoMat ![2, 3, 0, 1, 6, 7, 4, 5]
          ![-1, 1, 1, -1, -Complex.I, -Complex.I, -Complex.I, -Complex.I],
        monoMat ![2, 3, 0, 1, 6, 7, 4, 5]
          ![Complex.I, -Complex.I, Complex.I, -Complex.I, -1, -1, 1, 1],
        monoMat ![4, 5, 6, 7, 0, 1, 2, 3]
          ![-1, Complex.I, Complex.I, -1, 1, Complex.I, Complex.I, 1]] := by
  funext i; fin_cases i <;>
    (dsimp [ccl15GenMat]; congr 1; funext r; fin_cases r <;>
      simp [ccl15Coeff, ccl15CoeffZ, gCast_one, gCast_neg_one, gCast_I, gCast_neg_I])

private lemma ccl15_hsq :
    ∀ i r, ccl15Coeff i r * ccl15Coeff i (ccl6Sigma i r) =
      (TauCeti.realCliffordWeight 1 5 i : ℂ) :=
  complex_sq_of_gauss (p := 1) (q := 5) ccl15Coeff (by decide) (fun _ _ ↦ rfl)

private lemma ccl15_hanti :
    ∀ i j, i ≠ j → ∀ r,
      ccl15Coeff i r * ccl15Coeff j (ccl6Sigma i r) +
        ccl15Coeff j r * ccl15Coeff i (ccl6Sigma j r) = 0 :=
  complex_anti_of_gauss (p := 1) (q := 5) ccl15Coeff (by decide) (fun _ _ ↦ rfl)

private lemma ccl15_hadj :
    ∀ i r, star (ccl15Coeff i (ccl6Sigma i r)) =
      (TauCeti.realCliffordWeight 1 5 i : ℂ) • ccl15Coeff i r :=
  complex_adj_of_gauss (p := 1) (q := 5) ccl15Coeff (by decide) (fun _ _ ↦ rfl)

private noncomputable def ccl15Lift : ComplexCl 1 5 →ₐ[ℂ] Matrix (Fin 8) (Fin 8) ℂ :=
  monoGenLiftComplex ccl6Sigma ccl15Coeff ccl6_hinv ccl15_hsq ccl6_hcomm ccl15_hanti

private lemma ccl15Lift_gen (i : Fin 6) : ccl15Lift (complexGen 1 5 i) = ccl15GenMat i :=
  monoGenLiftComplex_gen (p := 1) (q := 5)
    ccl6Sigma ccl15Coeff ccl6_hinv ccl15_hsq ccl6_hcomm ccl15_hanti i

private lemma ccl15Lift_ccl15T : ccl15Lift ccl15T = matE 0 0 := by
  rw [ccl15T_def, ccl15P_def, ← one_smul ℂ (complexGen 1 5 0), ← gCast_one, ← gCast_I]
  exact complex6_lift_T ccl15Lift ccl15Lift_gen (1, 0) (0, 1) (0, 1)
    (by decide : (1 : Fin 6) < 2) (by decide : (3 : Fin 6) < 4)
    (by decide) (by decide) (by decide) (by decide)

/-- Row 3 / Row 5 complex 8-element basis
$\{t, \mathbf{e}_2 t, \mathbf{e}_4 t, \mathbf{e}_{24} t, \mathbf{e}_6 t,
\mathrm{i}\mathbf{e}_{26} t, \mathrm{i}\mathbf{e}_{46} t, \mathbf{e}_{246} t\}$
of the minimal left ideal $(\mathbb{C} \otimes_{\mathbb{R}} Cl_{1,5}) t$. -/
noncomputable def ccl15IdealBasis : Fin 8 → ComplexCl 1 5 :=
  ![ccl15T, complexGen 1 5 1 * ccl15T, complexGen 1 5 3 * ccl15T,
    complexBlade 1 5 {1, 3} * ccl15T, complexGen 1 5 5 * ccl15T,
    Complex.I • complexBlade 1 5 {1, 5} * ccl15T,
    Complex.I • complexBlade 1 5 {3, 5} * ccl15T, complexBlade 1 5 {1, 3, 5} * ccl15T]

/-- Definitional unfolding of `ccl15IdealBasis`. -/
theorem ccl15IdealBasis_def :
    ccl15IdealBasis =
      ![ccl15T, complexGen 1 5 1 * ccl15T, complexGen 1 5 3 * ccl15T,
        complexBlade 1 5 {1, 3} * ccl15T, complexGen 1 5 5 * ccl15T,
        Complex.I • complexBlade 1 5 {1, 5} * ccl15T,
        Complex.I • complexBlade 1 5 {3, 5} * ccl15T, complexBlade 1 5 {1, 3, 5} * ccl15T] := by
  rfl

private lemma ccl15Lift_idealBasis (i : Fin 8) :
    ccl15Lift (ccl15IdealBasis i) = colMat 0 (Pi.single i 1) := by
  have hg : ∀ k,
      ccl15Lift (complexGen 1 5 k) = monoMat (ccl6Sigma k) fun r ↦ gCast (ccl15CoeffZ k r) :=
    ccl15Lift_gen
  fin_cases i <;> dsimp [ccl15IdealBasis]
  · exact ccl15Lift_ccl15T.trans (matE_eq_colMat 0 0)
  · exact monoLift_gen_T_col ccl15Lift hg ccl15Lift_ccl15T (by decide)
  · exact monoLift_gen_T_col ccl15Lift hg ccl15Lift_ccl15T (by decide)
  · exact monoLift_pair_T_col ccl15Lift hg ccl15Lift_ccl15T (by decide) (by decide)
  · exact monoLift_gen_T_col ccl15Lift hg ccl15Lift_ccl15T (by decide)
  · rw [← gCast_I]
    exact monoLift_smul_pair_T_col ccl15Lift hg ccl15Lift_ccl15T (0, 1) (by decide) (by decide)
  · rw [← gCast_I]
    exact monoLift_smul_pair_T_col ccl15Lift hg ccl15Lift_ccl15T (0, 1) (by decide) (by decide)
  · exact monoLift_triple_T_col ccl15Lift hg ccl15Lift_ccl15T (by decide) (by decide) (by decide)

/-- Canonical $\mathbb{C}$-algebra isomorphism
$\mathbb{C} \otimes_{\mathbb{R}} Cl_{1,5} \simeq_{\mathbb{C}} M_8(\mathbb{C})$. -/
noncomputable def ccl15AlgEquiv : ComplexCl 1 5 ≃ₐ[ℂ] Matrix (Fin 8) (Fin 8) ℂ :=
  monoGenEquivComplex (p := 1) (q := 5) (d := 8) 0 ccl6Sigma ccl15Coeff ccl6_hinv ccl15_hsq
    ccl6_hcomm ccl15_hanti ccl15_hadj (by norm_num)
    (colSpan_of_basis_complex 0 ccl15Lift ccl15IdealBasis ccl15Lift_idealBasis)

private lemma ccl15AlgEquiv_apply_eq (x : ComplexCl 1 5) : ccl15AlgEquiv x = ccl15Lift x :=
  monoGenEquivComplex_apply (p := 1) (q := 5) (d := 8) 0 ccl6Sigma ccl15Coeff ccl6_hinv
    ccl15_hsq ccl6_hcomm ccl15_hanti ccl15_hadj _ _ x

/-- Image of `ccl15T` under `ccl15AlgEquiv` is `matE 0 0`. -/
@[simp]
theorem ccl15AlgEquiv_ccl15T : ccl15AlgEquiv ccl15T = matE 0 0 := by
  rw [ccl15AlgEquiv_apply_eq, ccl15Lift_ccl15T]

/-- Row 4 complex $8 \times 8$ generator matrices $\hat{e}_1, \dots, \hat{e}_6$ of
$\mathbb{C} \otimes_{\mathbb{R}} Cl_{1,5}$. -/
theorem ccl15AlgEquiv_gen :
    (∀ i : Fin 6, ccl15AlgEquiv (complexGen 1 5 i) = ccl15GenMat i) ∧
      ccl15AlgEquiv (complexGen 1 5 0) =
        (matE 0 0 : Matrix (Fin 8) (Fin 8) ℂ) - matE 1 1 - matE 2 2 + matE 3 3 -
          matE 4 4 + matE 5 5 + matE 6 6 - matE 7 7 ∧
      ccl15AlgEquiv (complexGen 1 5 1) =
        -(matE 0 1 : Matrix (Fin 8) (Fin 8) ℂ) + matE 1 0 - matE 2 3 + matE 3 2 -
          Complex.I • matE 4 5 - Complex.I • matE 5 4 +
          Complex.I • matE 6 7 + Complex.I • matE 7 6 ∧
      ccl15AlgEquiv (complexGen 1 5 2) =
        Complex.I • (matE 0 1 : Matrix (Fin 8) (Fin 8) ℂ) + Complex.I • matE 1 0 +
          Complex.I • matE 2 3 + Complex.I • matE 3 2 - matE 4 5 + matE 5 4 +
          matE 6 7 - matE 7 6 ∧
      ccl15AlgEquiv (complexGen 1 5 3) =
        -(matE 0 2 : Matrix (Fin 8) (Fin 8) ℂ) + matE 1 3 + matE 2 0 - matE 3 1 -
          Complex.I • matE 4 6 - Complex.I • matE 5 7 -
          Complex.I • matE 6 4 - Complex.I • matE 7 5 ∧
      ccl15AlgEquiv (complexGen 1 5 4) =
        Complex.I • (matE 0 2 : Matrix (Fin 8) (Fin 8) ℂ) - Complex.I • matE 1 3 +
          Complex.I • matE 2 0 - Complex.I • matE 3 1 - matE 4 6 - matE 5 7 +
          matE 6 4 + matE 7 5 ∧
      ccl15AlgEquiv (complexGen 1 5 5) =
        -(matE 0 4 : Matrix (Fin 8) (Fin 8) ℂ) + Complex.I • matE 1 5 +
          Complex.I • matE 2 6 - matE 3 7 + matE 4 0 + Complex.I • matE 5 1 +
          Complex.I • matE 6 2 + matE 7 3 := by
  refine ⟨fun i ↦ by rw [ccl15AlgEquiv_apply_eq, ccl15Lift_gen], ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    rw [ccl15AlgEquiv_apply_eq, ccl15Lift_gen, ccl15GenMat, monoMat_eq_sum_matE,
      Fin.sum_univ_eight]
    simp only [ccl6Sigma, ccl15Coeff, ccl15CoeffZ, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, gCast_one, gCast_neg_one, gCast_I, gCast_neg_I, one_smul, neg_smul]
  all_goals abel

/-- `ccl15T` is a primitive idempotent in $\mathbb{C} \otimes_{\mathbb{R}} Cl_{1,5}$. -/
theorem isPrimitiveIdempotent_ccl15T : TauCeti.IsPrimitiveIdempotent ccl15T :=
  isPrimitiveIdempotent_of_algEquiv_matE 0 ccl15AlgEquiv ccl15AlgEquiv_ccl15T

/-- Row 2 ring isomorphism $t (\mathbb{C} \otimes_{\mathbb{R}} Cl_{1,5}) t \simeq \mathbb{C}$. -/
noncomputable def ccl15CornerRingEquiv : isIdempotentElem_ccl15T.Corner ≃+* ℂ :=
  cornerRingEquivOfMapMatE 0 ccl15AlgEquiv.toRingEquiv isIdempotentElem_ccl15T
    ccl15AlgEquiv_ccl15T

/-- Evaluation of `ccl15CornerRingEquiv` at the `(0, 0)` matrix entry. -/
@[simp]
theorem ccl15CornerRingEquiv_apply (x : isIdempotentElem_ccl15T.Corner) :
    ccl15CornerRingEquiv x = ccl15AlgEquiv x.1 0 0 :=
  cornerRingEquivOfMapMatE_apply 0 ccl15AlgEquiv.toRingEquiv isIdempotentElem_ccl15T
    ccl15AlgEquiv_ccl15T x

/-- Row 2 two-sided corner basis $\{t 1 t\} = \{t\}$ mapping to $\{E_{11}\}$. -/
theorem ccl15_corner_basis :
    ccl15T * 1 * ccl15T = ccl15T ∧
      ccl15AlgEquiv (ccl15T * 1 * ccl15T) = (matE 0 0 : Matrix (Fin 8) (Fin 8) ℂ) :=
  complex8_corner_basis ccl15AlgEquiv isIdempotentElem_ccl15T ccl15AlgEquiv_ccl15T

/-- Row 5 general algebraic spinor $\Psi(s)$ in $(\mathbb{C} \otimes_{\mathbb{R}} Cl_{1,5}) t$. -/
noncomputable def ccl15Spinor (s : Fin 8 → ℂ) : ComplexCl 1 5 :=
  (s 0 • 1 + s 1 • complexGen 1 5 1 + s 2 • complexGen 1 5 3 +
      s 3 • complexBlade 1 5 {1, 3} + s 4 • complexGen 1 5 5 +
      (Complex.I * s 5) • complexBlade 1 5 {1, 5} +
      (Complex.I * s 6) • complexBlade 1 5 {3, 5} +
      s 7 • complexBlade 1 5 {1, 3, 5}) * ccl15T

/-- Definitional unfolding of `ccl15Spinor`. -/
theorem ccl15Spinor_def (s : Fin 8 → ℂ) :
    ccl15Spinor s =
      (s 0 • 1 + s 1 • complexGen 1 5 1 + s 2 • complexGen 1 5 3 +
          s 3 • complexBlade 1 5 {1, 3} + s 4 • complexGen 1 5 5 +
          (Complex.I * s 5) • complexBlade 1 5 {1, 5} +
          (Complex.I * s 6) • complexBlade 1 5 {3, 5} +
          s 7 • complexBlade 1 5 {1, 3, 5}) * ccl15T := by rfl

/-- Row 6 complex $8 \times 8$ column-matrix representation $\hat{\Psi}$ of `ccl15Spinor s`. -/
theorem ccl15AlgEquiv_spinor (s : Fin 8 → ℂ) :
    ccl15AlgEquiv (ccl15Spinor s) =
        s 0 • (matE 0 0 : Matrix (Fin 8) (Fin 8) ℂ) + s 1 • matE 1 0 + s 2 • matE 2 0 +
          s 3 • matE 3 0 + s 4 • matE 4 0 + s 5 • matE 5 0 + s 6 • matE 6 0 +
          s 7 • matE 7 0 ∧
      ccl15AlgEquiv (ccl15Spinor s) = colMat 0 s := by
  have hsum : ccl15Spinor s = ∑ i : Fin 8, s i • ccl15IdealBasis i := by
    rw [ccl15Spinor_def, Fin.sum_univ_eight]
    simp only [ccl15IdealBasis_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      add_mul, smul_mul_assoc, one_mul, add_assoc, smul_smul, mul_comm _ Complex.I]
  exact complex8_algEquiv_spinor_of_col ccl15AlgEquiv ccl15IdealBasis hsum
    (fun i ↦ by rw [ccl15AlgEquiv_apply_eq, ccl15Lift_idealBasis])

private lemma ccl15_scalarTrace_T :
    CliffordAlgebra.scalarTrace ((TauCeti.realCliffordForm 1 5).baseChange ℂ) ccl15T =
      (2 : ℂ)⁻¹ ^ 3 := by
  rw [ccl15T_def, ccl15P_def, ← complexBlade_singleton, ← one_smul ℂ (complexBlade 1 5 {0})]
  exact scalarTrace_involutionCube_three_ttt 1 Complex.I Complex.I (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Row 3: `ccl15IdealBasis` is a $\mathbb{C}$-basis of the minimal left ideal
$(\mathbb{C} \otimes_{\mathbb{R}} Cl_{1,5}) t$. -/
theorem ccl15_ideal_span :
    LinearIndependent ℂ ccl15IdealBasis ∧
      Submodule.span ℂ (Set.range ccl15IdealBasis) =
        (Ideal.span {ccl15T} : Ideal (ComplexCl 1 5)).restrictScalars ℂ ∧
      (Ideal.span (Set.range ccl15IdealBasis) : Ideal (ComplexCl 1 5)) = Ideal.span {ccl15T} :=
  linearIndependent_and_span_complex8 (by norm_num) ccl15AlgEquiv isIdempotentElem_ccl15T
    ccl15_scalarTrace_T (ideal_mem_eight ccl15T _ _ _ _ _ _ _)
    (fun i ↦ by rw [ccl15AlgEquiv_apply_eq, ccl15Lift_idealBasis])

/-- Row 7 squared spinor norm in $\mathbb{C} \otimes_{\mathbb{R}} Cl_{1,5}$:
$\langle \mathbf{e}_1 \widetilde{\Psi}^* \mathbf{e}_1 \Psi \rangle_0 =
\frac{1}{8}\sum_{i=1}^8 |s_i|^2$. -/
theorem ccl15Spinor_normSq (s : Fin 8 → ℂ) :
    complexSpinorNormSq 1 5 (ccl15Spinor s) =
        CliffordAlgebra.scalarTrace ((TauCeti.realCliffordForm 1 5).baseChange ℂ)
          (complexGen 1 5 0 *
            CliffordAlgebra.complexConj (TauCeti.realCliffordForm 1 5)
              (CliffordAlgebra.reverse (ccl15Spinor s)) *
            complexGen 1 5 0 * ccl15Spinor s) ∧
      complexSpinorNormSq 1 5 (ccl15Spinor s) =
        (8⁻¹ : ℂ) * ∑ r : Fin 8, (Complex.normSq (s r) : ℂ) := by
  refine ⟨?_, ?_⟩
  · have hdag := complexDagger_eq_posBlade_reverse (p := 1) (q := 5) odd_one (ccl15Spinor s)
    rw [posIndexFinset_one, complexBlade_singleton] at hdag
    simp only [Nat.sub_self, mul_zero, Nat.zero_div, pow_zero, one_smul] at hdag
    rw [complexSpinorNormSq_def, hdag]
  · exact complex8_spinor_normSq_of_col ccl6_hinv ccl15_hsq ccl6_hcomm ccl15_hanti ccl15_hadj
      (by norm_num) (colSpan_of_basis_complex 0 ccl15Lift ccl15IdealBasis ccl15Lift_idealBasis)
      ccl15AlgEquiv_ccl15T ccl15_scalarTrace_T (ccl15AlgEquiv_spinor s).2

end Papers.arxiv_2412_14677
