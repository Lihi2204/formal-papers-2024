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
# Complex Spinor Data Table for Dimension $n = 6$, Part A ($Cl_{6,0}, Cl_{5,1}$)

This module formalizes every row (Items 1–7) of the first two complexified $8 \times 8$ spinor
data tables in dimension $n = 6$ of Table XII (`complexSpinorTablesEven.tex`, lines 317–416) in
A. Acus and A. Dargys, `arXiv:2412.14677v1`, covering:

* $Cl_{6,0}[\mathbb{C}(8)]$,
* $Cl_{5,1}[\mathbb{C}(8)]$,

all under standard Lean axioms.

## Main declarations

* $Cl_{6,0}[\mathbb{C}(8)]$: `ccl60P`, `completeOrthogonalIdempotents_ccl60P`, `ccl60T`,
  `isIdempotentElem_ccl60T`, `isPrimitiveIdempotent_ccl60T`, `ccl60CornerRingEquiv`,
  `ccl60_corner_basis`, `ccl60IdealBasis`, `ccl60_ideal_span`, `ccl60GenMat`, `ccl60AlgEquiv`,
  `ccl60AlgEquiv_gen`, `ccl60Spinor`, `ccl60AlgEquiv_spinor`, `ccl60Spinor_normSq`.
* $Cl_{5,1}[\mathbb{C}(8)]$: `ccl51P`, `completeOrthogonalIdempotents_ccl51P`, `ccl51T`,
  `isIdempotentElem_ccl51T`, `isPrimitiveIdempotent_ccl51T`, `ccl51CornerRingEquiv`,
  `ccl51_corner_basis`, `ccl51IdealBasis`, `ccl51_ideal_span`, `ccl51GenMat`, `ccl51AlgEquiv`,
  `ccl51AlgEquiv_gen`, `ccl51Spinor`, `ccl51AlgEquiv_spinor`, `ccl51Spinor_normSq`.

## Source correspondence

* `complexSpinorTablesEven.tex` lines 321–366 (`Table XII`):
  $Cl_{6,0}[\mathbb{C}(8)]$.
* `complexSpinorTablesEven.tex` lines 371–416 (`Table XII`):
  $Cl_{5,1}[\mathbb{C}(8)]$.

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
    (g₁ g₂ : ℤ × ℤ) {k₀ k₁ k₂ k₃ k₄ : Fin (p + q)} (hk₁₂ : k₁ < k₂) (hk₃₄ : k₃ < k₄)
    (hσ₀ : ∀ r, σ k₀ r = r) (hσ₂₁ : ∀ r, σ k₂ (σ k₁ r) = r) (hσ₄₃ : ∀ r, σ k₄ (σ k₃ r) = r)
    (hdiag : ∀ r : Fin 8,
      gMul (gMul (gAdd (1, 0) (gMul (1, 0) (cG k₀ r)))
          (gAdd (1, 0) (gMul g₁ (gMul (cG k₁ r) (cG k₂ (σ k₁ r))))))
        (gAdd (1, 0) (gMul g₂ (gMul (cG k₃ r) (cG k₄ (σ k₃ r))))) =
        if r = 0 then (8, 0) else (0, 0)) :
    ρ (involutionCube ![complexGen p q k₀, gCast g₁ • complexBlade p q {k₁, k₂},
        gCast g₂ • complexBlade p q {k₃, k₄}] ![true, true, true]) = matE 0 0 := by
  rw [involutionCube_three_eq, involutionFactor_true, involutionFactor_true,
    involutionFactor_true, complexBlade_pair hk₁₂, complexBlade_pair hk₃₄]
  simp_rw [invOf_two_complexCl, ← Algebra.smul_def]
  rw [map_mul, map_mul, map_smul, map_smul, map_smul, map_add, map_add, map_add, map_one,
    map_smul, map_mul, map_smul, map_mul, hgen k₀, hgen k₁, hgen k₂, hgen k₃, hgen k₄,
    ← one_smul ℂ (monoMat (σ k₀) _), ← gCast_one]
  exact monoMat_diag_half_mul3_complex (1, 0) g₁ g₂ hσ₀ hσ₂₁ hσ₄₃ hdiag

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

private def ccl60Sigma : Fin 6 → Fin 8 → Fin 8 :=
  ![![0, 1, 2, 3, 4, 5, 6, 7],
    ![1, 0, 3, 2, 5, 4, 7, 6],
    ![1, 0, 3, 2, 5, 4, 7, 6],
    ![2, 3, 0, 1, 6, 7, 4, 5],
    ![2, 3, 0, 1, 6, 7, 4, 5],
    ![4, 5, 6, 7, 0, 1, 2, 3]]

private lemma ccl60_hinv : ∀ i r, ccl60Sigma i (ccl60Sigma i r) = r := by decide

private lemma ccl60_hcomm :
    ∀ i j, i ≠ j → ∀ r, ccl60Sigma j (ccl60Sigma i r) = ccl60Sigma i (ccl60Sigma j r) := by decide

/-! ### $Cl_{6,0}[\mathbb{C}(8)]$ (Table XII, Part 1) -/

/-- Idempotent cube $\{t_1, \dots, t_8\}$ of $\mathbb{C} \otimes_{\mathbb{R}} Cl_{6,0}$ generated
by $(\mathbf{e}_1, \mathrm{i}\mathbf{e}_{23}, \mathrm{i}\mathbf{e}_{45})$. -/
noncomputable def ccl60P (ε : Fin 3 → Bool) : ComplexCl 6 0 :=
  involutionCube ![complexGen 6 0 0, Complex.I • complexBlade 6 0 {1, 2},
    Complex.I • complexBlade 6 0 {3, 4}] ε

/-- Definitional unfolding of `ccl60P`. -/
theorem ccl60P_def (ε : Fin 3 → Bool) :
    ccl60P ε = involutionCube ![complexGen 6 0 0, Complex.I • complexBlade 6 0 {1, 2},
      Complex.I • complexBlade 6 0 {3, 4}] ε := by rfl

/-- `ccl60P` forms a complete family of 8 mutually annihilating idempotents summing to $1$. -/
theorem completeOrthogonalIdempotents_ccl60P : CompleteOrthogonalIdempotents ccl60P := by
  have hcl : ccl60P =
      involutionCube
        ![gCast (1, 0) • complexBlade 6 0 {0}, gCast (0, 1) • complexBlade 6 0 {1, 2},
          gCast (0, 1) • complexBlade 6 0 {3, 4}] := by
    funext ε; rw [ccl60P_def, gCast_one, gCast_I, one_smul, complexBlade_singleton]
  rw [hcl]
  exact completeOrthogonalIdempotents_three_blade (1, 0) (0, 1) (0, 1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Primitive idempotent
$t = \frac{1}{8}(1 + \mathbf{e}_1)(1 + \mathrm{i}\mathbf{e}_{23})(1 + \mathrm{i}\mathbf{e}_{45})$
of $\mathbb{C} \otimes_{\mathbb{R}} Cl_{6,0}$. -/
noncomputable def ccl60T : ComplexCl 6 0 := ccl60P ![true, true, true]

/-- Definitional unfolding of `ccl60T`. -/
theorem ccl60T_def : ccl60T = ccl60P ![true, true, true] := by rfl

/-- Factorization of `ccl60T` into three commuting involution factors. -/
theorem ccl60T_eq_mul :
    ccl60T =
      involutionFactor (complexGen 6 0 0) true *
        involutionFactor (Complex.I • complexBlade 6 0 {1, 2}) true *
        involutionFactor (Complex.I • complexBlade 6 0 {3, 4}) true :=
  involutionCube_three_eq _ _ _ true true true

/-- `ccl60T` is an idempotent element in $\mathbb{C} \otimes_{\mathbb{R}} Cl_{6,0}$. -/
theorem isIdempotentElem_ccl60T : IsIdempotentElem ccl60T :=
  completeOrthogonalIdempotents_ccl60P.idem _

private def ccl60CoeffZ : Fin 6 → Fin 8 → ℤ × ℤ :=
  ![![(1, 0), (-1, 0), (-1, 0), (1, 0), (-1, 0), (1, 0), (1, 0), (-1, 0)],
    ![(1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)],
    ![(0, 1), (0, -1), (0, 1), (0, -1), (0, 1), (0, -1), (0, 1), (0, -1)],
    ![(1, 0), (-1, 0), (1, 0), (-1, 0), (1, 0), (-1, 0), (1, 0), (-1, 0)],
    ![(0, 1), (0, -1), (0, -1), (0, 1), (0, 1), (0, -1), (0, -1), (0, 1)],
    ![(1, 0), (-1, 0), (-1, 0), (1, 0), (1, 0), (-1, 0), (-1, 0), (1, 0)]]

private def ccl60Coeff (i : Fin 6) (r : Fin 8) : ℂ := gCast (ccl60CoeffZ i r)

/-- Complex $8 \times 8$ generator matrices $\hat{e}_1, \dots, \hat{e}_6$ of
$\mathbb{C} \otimes_{\mathbb{R}} Cl_{6,0}$. -/
def ccl60GenMat : Fin 6 → Matrix (Fin 8) (Fin 8) ℂ :=
  fun i ↦ monoMat (ccl60Sigma i) (ccl60Coeff i)

/-- Explicit row-monomial matrix description of `ccl60GenMat`. -/
theorem ccl60GenMat_def :
    ccl60GenMat =
      ![monoMat ![0, 1, 2, 3, 4, 5, 6, 7] ![1, -1, -1, 1, -1, 1, 1, -1],
        monoMat ![1, 0, 3, 2, 5, 4, 7, 6] ![1, 1, 1, 1, 1, 1, 1, 1],
        monoMat ![1, 0, 3, 2, 5, 4, 7, 6]
          ![Complex.I, -Complex.I, Complex.I, -Complex.I,
            Complex.I, -Complex.I, Complex.I, -Complex.I],
        monoMat ![2, 3, 0, 1, 6, 7, 4, 5] ![1, -1, 1, -1, 1, -1, 1, -1],
        monoMat ![2, 3, 0, 1, 6, 7, 4, 5]
          ![Complex.I, -Complex.I, -Complex.I, Complex.I,
            Complex.I, -Complex.I, -Complex.I, Complex.I],
        monoMat ![4, 5, 6, 7, 0, 1, 2, 3] ![1, -1, -1, 1, 1, -1, -1, 1]] := by
  funext i; fin_cases i <;>
    (dsimp [ccl60GenMat]; congr 1; funext r; fin_cases r <;>
      simp [ccl60Coeff, ccl60CoeffZ, gCast_one, gCast_neg_one, gCast_I, gCast_neg_I])

private lemma ccl60_hsq :
    ∀ i r, ccl60Coeff i r * ccl60Coeff i (ccl60Sigma i r) =
      (TauCeti.realCliffordWeight 6 0 i : ℂ) :=
  complex_sq_of_gauss (p := 6) (q := 0) ccl60Coeff (by decide) (fun _ _ ↦ rfl)

private lemma ccl60_hanti :
    ∀ i j, i ≠ j → ∀ r,
      ccl60Coeff i r * ccl60Coeff j (ccl60Sigma i r) +
        ccl60Coeff j r * ccl60Coeff i (ccl60Sigma j r) = 0 :=
  complex_anti_of_gauss (p := 6) (q := 0) ccl60Coeff (by decide) (fun _ _ ↦ rfl)

private lemma ccl60_hadj :
    ∀ i r, star (ccl60Coeff i (ccl60Sigma i r)) =
      (TauCeti.realCliffordWeight 6 0 i : ℂ) • ccl60Coeff i r :=
  complex_adj_of_gauss (p := 6) (q := 0) ccl60Coeff (by decide) (fun _ _ ↦ rfl)

private noncomputable def ccl60Lift : ComplexCl 6 0 →ₐ[ℂ] Matrix (Fin 8) (Fin 8) ℂ :=
  monoGenLiftComplex ccl60Sigma ccl60Coeff ccl60_hinv ccl60_hsq ccl60_hcomm ccl60_hanti

private lemma ccl60Lift_gen (i : Fin 6) : ccl60Lift (complexGen 6 0 i) = ccl60GenMat i :=
  monoGenLiftComplex_gen (p := 6) (q := 0)
    ccl60Sigma ccl60Coeff ccl60_hinv ccl60_hsq ccl60_hcomm ccl60_hanti i

private lemma ccl60Lift_ccl60T : ccl60Lift ccl60T = matE 0 0 := by
  rw [ccl60T_def, ccl60P_def, ← gCast_I]
  exact complex6_lift_T ccl60Lift ccl60Lift_gen (0, 1) (0, 1)
    (by decide : (1 : Fin 6) < 2) (by decide : (3 : Fin 6) < 4)
    (by decide) (by decide) (by decide) (by decide)

/-- Complex 8-element basis $\{t, \mathbf{e}_2 t, \mathbf{e}_4 t, \mathbf{e}_{24} t,
\mathbf{e}_6 t, \mathbf{e}_{26} t, \mathbf{e}_{46} t, \mathbf{e}_{246} t\}$ of the minimal
left ideal $(\mathbb{C} \otimes_{\mathbb{R}} Cl_{6,0}) t$. -/
noncomputable def ccl60IdealBasis : Fin 8 → ComplexCl 6 0 :=
  ![ccl60T, complexGen 6 0 1 * ccl60T, complexGen 6 0 3 * ccl60T,
    complexBlade 6 0 {1, 3} * ccl60T, complexGen 6 0 5 * ccl60T,
    complexBlade 6 0 {1, 5} * ccl60T, complexBlade 6 0 {3, 5} * ccl60T,
    complexBlade 6 0 {1, 3, 5} * ccl60T]

/-- Definitional unfolding of `ccl60IdealBasis`. -/
theorem ccl60IdealBasis_def :
    ccl60IdealBasis =
      ![ccl60T, complexGen 6 0 1 * ccl60T, complexGen 6 0 3 * ccl60T,
        complexBlade 6 0 {1, 3} * ccl60T, complexGen 6 0 5 * ccl60T,
        complexBlade 6 0 {1, 5} * ccl60T, complexBlade 6 0 {3, 5} * ccl60T,
        complexBlade 6 0 {1, 3, 5} * ccl60T] := by rfl

private lemma ccl60Lift_idealBasis (i : Fin 8) :
    ccl60Lift (ccl60IdealBasis i) = colMat 0 (Pi.single i 1) := by
  have hg : ∀ k,
      ccl60Lift (complexGen 6 0 k) = monoMat (ccl60Sigma k) fun r ↦ gCast (ccl60CoeffZ k r) :=
    ccl60Lift_gen
  fin_cases i <;> dsimp [ccl60IdealBasis]
  · exact ccl60Lift_ccl60T.trans (matE_eq_colMat 0 0)
  · exact monoLift_gen_T_col ccl60Lift hg ccl60Lift_ccl60T (by decide)
  · exact monoLift_gen_T_col ccl60Lift hg ccl60Lift_ccl60T (by decide)
  · exact monoLift_pair_T_col ccl60Lift hg ccl60Lift_ccl60T (by decide) (by decide)
  · exact monoLift_gen_T_col ccl60Lift hg ccl60Lift_ccl60T (by decide)
  · exact monoLift_pair_T_col ccl60Lift hg ccl60Lift_ccl60T (by decide) (by decide)
  · exact monoLift_pair_T_col ccl60Lift hg ccl60Lift_ccl60T (by decide) (by decide)
  · exact monoLift_triple_T_col ccl60Lift hg ccl60Lift_ccl60T (by decide) (by decide) (by decide)

/-- Canonical $\mathbb{C}$-algebra isomorphism
$\mathbb{C} \otimes_{\mathbb{R}} Cl_{6,0} \simeq_{\mathbb{C}} M_8(\mathbb{C})$. -/
noncomputable def ccl60AlgEquiv : ComplexCl 6 0 ≃ₐ[ℂ] Matrix (Fin 8) (Fin 8) ℂ :=
  monoGenEquivComplex (p := 6) (q := 0) (d := 8) 0 ccl60Sigma ccl60Coeff ccl60_hinv ccl60_hsq
    ccl60_hcomm ccl60_hanti ccl60_hadj (by norm_num)
    (colSpan_of_basis_complex 0 ccl60Lift ccl60IdealBasis ccl60Lift_idealBasis)

private lemma ccl60AlgEquiv_apply_eq (x : ComplexCl 6 0) : ccl60AlgEquiv x = ccl60Lift x :=
  monoGenEquivComplex_apply (p := 6) (q := 0) (d := 8) 0 ccl60Sigma ccl60Coeff ccl60_hinv
    ccl60_hsq ccl60_hcomm ccl60_hanti ccl60_hadj _ _ x

/-- Image of `ccl60T` under `ccl60AlgEquiv` is `matE 0 0`. -/
@[simp]
theorem ccl60AlgEquiv_ccl60T : ccl60AlgEquiv ccl60T = matE 0 0 := by
  rw [ccl60AlgEquiv_apply_eq, ccl60Lift_ccl60T]

/-- Complex $8 \times 8$ generator matrices $\hat{e}_1, \dots, \hat{e}_6$ of
$\mathbb{C} \otimes_{\mathbb{R}} Cl_{6,0}$. -/
theorem ccl60AlgEquiv_gen :
    (∀ i : Fin 6, ccl60AlgEquiv (complexGen 6 0 i) = ccl60GenMat i) ∧
      ccl60AlgEquiv (complexGen 6 0 0) =
        (matE 0 0 : Matrix (Fin 8) (Fin 8) ℂ) - matE 1 1 - matE 2 2 + matE 3 3 -
          matE 4 4 + matE 5 5 + matE 6 6 - matE 7 7 ∧
      ccl60AlgEquiv (complexGen 6 0 1) =
        (matE 0 1 : Matrix (Fin 8) (Fin 8) ℂ) + matE 1 0 + matE 2 3 + matE 3 2 +
          matE 4 5 + matE 5 4 + matE 6 7 + matE 7 6 ∧
      ccl60AlgEquiv (complexGen 6 0 2) =
        Complex.I • ((matE 0 1 : Matrix (Fin 8) (Fin 8) ℂ) - matE 1 0 + matE 2 3 - matE 3 2 +
          matE 4 5 - matE 5 4 + matE 6 7 - matE 7 6) ∧
      ccl60AlgEquiv (complexGen 6 0 3) =
        (matE 0 2 : Matrix (Fin 8) (Fin 8) ℂ) - matE 1 3 + matE 2 0 - matE 3 1 +
          matE 4 6 - matE 5 7 + matE 6 4 - matE 7 5 ∧
      ccl60AlgEquiv (complexGen 6 0 4) =
        Complex.I • ((matE 0 2 : Matrix (Fin 8) (Fin 8) ℂ) - matE 1 3 - matE 2 0 + matE 3 1 +
          matE 4 6 - matE 5 7 - matE 6 4 + matE 7 5) ∧
      ccl60AlgEquiv (complexGen 6 0 5) =
        (matE 0 4 : Matrix (Fin 8) (Fin 8) ℂ) - matE 1 5 - matE 2 6 + matE 3 7 +
          matE 4 0 - matE 5 1 - matE 6 2 + matE 7 3 := by
  refine ⟨fun i ↦ by rw [ccl60AlgEquiv_apply_eq, ccl60Lift_gen], ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    rw [ccl60AlgEquiv_apply_eq, ccl60Lift_gen, ccl60GenMat, monoMat_eq_sum_matE,
      Fin.sum_univ_eight]
    simp only [ccl60Sigma, ccl60Coeff, ccl60CoeffZ, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, gCast_one, gCast_neg_one, gCast_I, gCast_neg_I, one_smul, neg_smul,
      smul_add, smul_sub]
  all_goals abel

/-- `ccl60T` is a primitive idempotent in $\mathbb{C} \otimes_{\mathbb{R}} Cl_{6,0}$. -/
theorem isPrimitiveIdempotent_ccl60T : TauCeti.IsPrimitiveIdempotent ccl60T :=
  isPrimitiveIdempotent_of_algEquiv_matE 0 ccl60AlgEquiv ccl60AlgEquiv_ccl60T

/-- Ring isomorphism $t (\mathbb{C} \otimes_{\mathbb{R}} Cl_{6,0}) t \simeq \mathbb{C}$. -/
noncomputable def ccl60CornerRingEquiv : isIdempotentElem_ccl60T.Corner ≃+* ℂ :=
  cornerRingEquivOfMapMatE 0 ccl60AlgEquiv.toRingEquiv isIdempotentElem_ccl60T
    ccl60AlgEquiv_ccl60T

/-- Evaluation of `ccl60CornerRingEquiv` at the `(0, 0)` matrix entry. -/
@[simp]
theorem ccl60CornerRingEquiv_apply (x : isIdempotentElem_ccl60T.Corner) :
    ccl60CornerRingEquiv x = ccl60AlgEquiv x.1 0 0 :=
  cornerRingEquivOfMapMatE_apply 0 ccl60AlgEquiv.toRingEquiv isIdempotentElem_ccl60T
    ccl60AlgEquiv_ccl60T x

/-- Two-sided corner basis $\{t 1 t\} = \{t\}$ mapping to $\{E_{11}\}$. -/
theorem ccl60_corner_basis :
    ccl60T * 1 * ccl60T = ccl60T ∧
      ccl60AlgEquiv (ccl60T * 1 * ccl60T) = (matE 0 0 : Matrix (Fin 8) (Fin 8) ℂ) :=
  complex8_corner_basis ccl60AlgEquiv isIdempotentElem_ccl60T ccl60AlgEquiv_ccl60T

/-- General algebraic spinor $\Psi(s)$ in $(\mathbb{C} \otimes_{\mathbb{R}} Cl_{6,0}) t$. -/
noncomputable def ccl60Spinor (s : Fin 8 → ℂ) : ComplexCl 6 0 :=
  (s 0 • 1 + s 1 • complexGen 6 0 1 + s 2 • complexGen 6 0 3 +
      s 3 • complexBlade 6 0 {1, 3} + s 4 • complexGen 6 0 5 +
      s 5 • complexBlade 6 0 {1, 5} + s 6 • complexBlade 6 0 {3, 5} +
      s 7 • complexBlade 6 0 {1, 3, 5}) * ccl60T

/-- Definitional unfolding of `ccl60Spinor`. -/
theorem ccl60Spinor_def (s : Fin 8 → ℂ) :
    ccl60Spinor s =
      (s 0 • 1 + s 1 • complexGen 6 0 1 + s 2 • complexGen 6 0 3 +
          s 3 • complexBlade 6 0 {1, 3} + s 4 • complexGen 6 0 5 +
          s 5 • complexBlade 6 0 {1, 5} + s 6 • complexBlade 6 0 {3, 5} +
          s 7 • complexBlade 6 0 {1, 3, 5}) * ccl60T := by rfl

/-- Complex $8 \times 8$ column-matrix representation $\hat{\Psi}$ of `ccl60Spinor s`. -/
theorem ccl60AlgEquiv_spinor (s : Fin 8 → ℂ) :
    ccl60AlgEquiv (ccl60Spinor s) =
        s 0 • (matE 0 0 : Matrix (Fin 8) (Fin 8) ℂ) + s 1 • matE 1 0 + s 2 • matE 2 0 +
          s 3 • matE 3 0 + s 4 • matE 4 0 + s 5 • matE 5 0 + s 6 • matE 6 0 +
          s 7 • matE 7 0 ∧
      ccl60AlgEquiv (ccl60Spinor s) = colMat 0 s := by
  have hsum : ccl60Spinor s = ∑ i : Fin 8, s i • ccl60IdealBasis i := by
    rw [ccl60Spinor_def, Fin.sum_univ_eight]
    simp only [ccl60IdealBasis_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      add_mul, smul_mul_assoc, one_mul, add_assoc]
  exact complex8_algEquiv_spinor_of_col ccl60AlgEquiv ccl60IdealBasis hsum
    (fun i ↦ by rw [ccl60AlgEquiv_apply_eq, ccl60Lift_idealBasis])

private lemma ccl60_scalarTrace_T :
    CliffordAlgebra.scalarTrace ((TauCeti.realCliffordForm 6 0).baseChange ℂ) ccl60T =
      (2 : ℂ)⁻¹ ^ 3 := by
  rw [ccl60T_def, ccl60P_def, ← complexBlade_singleton, ← one_smul ℂ (complexBlade 6 0 {0})]
  exact scalarTrace_involutionCube_three_ttt 1 Complex.I Complex.I (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- `ccl60IdealBasis` is a $\mathbb{C}$-basis of the minimal left ideal
$(\mathbb{C} \otimes_{\mathbb{R}} Cl_{6,0}) t$. -/
theorem ccl60_ideal_span :
    LinearIndependent ℂ ccl60IdealBasis ∧
      Submodule.span ℂ (Set.range ccl60IdealBasis) =
        (Ideal.span {ccl60T} : Ideal (ComplexCl 6 0)).restrictScalars ℂ ∧
      (Ideal.span (Set.range ccl60IdealBasis) : Ideal (ComplexCl 6 0)) = Ideal.span {ccl60T} :=
  linearIndependent_and_span_complex8 (by norm_num) ccl60AlgEquiv isIdempotentElem_ccl60T
    ccl60_scalarTrace_T (ideal_mem_eight ccl60T _ _ _ _ _ _ _)
    (fun i ↦ by rw [ccl60AlgEquiv_apply_eq, ccl60Lift_idealBasis])

/-- Squared spinor norm in $\mathbb{C} \otimes_{\mathbb{R}} Cl_{6,0}$:
$\langle \widetilde{\Psi}^* \Psi \rangle_0 = \frac{1}{8}\sum_{i=1}^8 |s_i|^2$. -/
theorem ccl60Spinor_normSq (s : Fin 8 → ℂ) :
    complexSpinorNormSq 6 0 (ccl60Spinor s) =
        CliffordAlgebra.scalarTrace ((TauCeti.realCliffordForm 6 0).baseChange ℂ)
          (CliffordAlgebra.complexConj (TauCeti.realCliffordForm 6 0)
              (CliffordAlgebra.reverse (ccl60Spinor s)) *
            ccl60Spinor s) ∧
      complexSpinorNormSq 6 0 (ccl60Spinor s) =
        (8⁻¹ : ℂ) * ∑ r : Fin 8, (Complex.normSq (s r) : ℂ) := by
  refine ⟨?_, ?_⟩
  · have hdag := complexDagger_eq_negBlade_reverse (p := 6) (q := 0) (by decide) (ccl60Spinor s)
    rw [negIndexFinset_zero, complexBlade_empty, mul_one, one_mul] at hdag
    simp only [Nat.zero_mul, Nat.zero_div, pow_zero, one_smul] at hdag
    rw [complexSpinorNormSq_def, hdag]
  · exact complex8_spinor_normSq_of_col ccl60_hinv ccl60_hsq ccl60_hcomm ccl60_hanti ccl60_hadj
      (by norm_num) (colSpan_of_basis_complex 0 ccl60Lift ccl60IdealBasis ccl60Lift_idealBasis)
      ccl60AlgEquiv_ccl60T ccl60_scalarTrace_T (ccl60AlgEquiv_spinor s).2

/-! ### $Cl_{5,1}[\mathbb{C}(8)]$ (Table XII, Part 2) -/

/-- Idempotent cube $\{t_1, \dots, t_8\}$ of $\mathbb{C} \otimes_{\mathbb{R}} Cl_{5,1}$ generated
by $(\mathbf{e}_1, \mathrm{i}\mathbf{e}_{23}, \mathrm{i}\mathbf{e}_{45})$. -/
noncomputable def ccl51P (ε : Fin 3 → Bool) : ComplexCl 5 1 :=
  involutionCube ![complexGen 5 1 0, Complex.I • complexBlade 5 1 {1, 2},
    Complex.I • complexBlade 5 1 {3, 4}] ε

/-- Definitional unfolding of `ccl51P`. -/
theorem ccl51P_def (ε : Fin 3 → Bool) :
    ccl51P ε = involutionCube ![complexGen 5 1 0, Complex.I • complexBlade 5 1 {1, 2},
      Complex.I • complexBlade 5 1 {3, 4}] ε := by rfl

/-- `ccl51P` forms a complete family of 8 mutually annihilating idempotents summing to $1$. -/
theorem completeOrthogonalIdempotents_ccl51P : CompleteOrthogonalIdempotents ccl51P := by
  have hcl : ccl51P =
      involutionCube
        ![gCast (1, 0) • complexBlade 5 1 {0}, gCast (0, 1) • complexBlade 5 1 {1, 2},
          gCast (0, 1) • complexBlade 5 1 {3, 4}] := by
    funext ε; rw [ccl51P_def, gCast_one, gCast_I, one_smul, complexBlade_singleton]
  rw [hcl]
  exact completeOrthogonalIdempotents_three_blade (1, 0) (0, 1) (0, 1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Primitive idempotent
$t = \frac{1}{8}(1 + \mathbf{e}_1)(1 + \mathrm{i}\mathbf{e}_{23})(1 + \mathrm{i}\mathbf{e}_{45})$
of $\mathbb{C} \otimes_{\mathbb{R}} Cl_{5,1}$. -/
noncomputable def ccl51T : ComplexCl 5 1 := ccl51P ![true, true, true]

/-- Definitional unfolding of `ccl51T`. -/
theorem ccl51T_def : ccl51T = ccl51P ![true, true, true] := by rfl

/-- Factorization of `ccl51T` into three commuting involution factors. -/
theorem ccl51T_eq_mul :
    ccl51T =
      involutionFactor (complexGen 5 1 0) true *
        involutionFactor (Complex.I • complexBlade 5 1 {1, 2}) true *
        involutionFactor (Complex.I • complexBlade 5 1 {3, 4}) true :=
  involutionCube_three_eq _ _ _ true true true

/-- `ccl51T` is an idempotent element in $\mathbb{C} \otimes_{\mathbb{R}} Cl_{5,1}$. -/
theorem isIdempotentElem_ccl51T : IsIdempotentElem ccl51T :=
  completeOrthogonalIdempotents_ccl51P.idem _

private def ccl51CoeffZ : Fin 6 → Fin 8 → ℤ × ℤ :=
  ![![(1, 0), (-1, 0), (-1, 0), (1, 0), (-1, 0), (1, 0), (1, 0), (-1, 0)],
    ![(1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)],
    ![(0, 1), (0, -1), (0, 1), (0, -1), (0, 1), (0, -1), (0, 1), (0, -1)],
    ![(1, 0), (-1, 0), (1, 0), (-1, 0), (1, 0), (-1, 0), (1, 0), (-1, 0)],
    ![(0, 1), (0, -1), (0, -1), (0, 1), (0, 1), (0, -1), (0, -1), (0, 1)],
    ![(-1, 0), (1, 0), (1, 0), (-1, 0), (1, 0), (-1, 0), (-1, 0), (1, 0)]]

private def ccl51Coeff (i : Fin 6) (r : Fin 8) : ℂ := gCast (ccl51CoeffZ i r)

/-- Complex $8 \times 8$ generator matrices $\hat{e}_1, \dots, \hat{e}_6$ of
$\mathbb{C} \otimes_{\mathbb{R}} Cl_{5,1}$. -/
def ccl51GenMat : Fin 6 → Matrix (Fin 8) (Fin 8) ℂ :=
  fun i ↦ monoMat (ccl60Sigma i) (ccl51Coeff i)

/-- Explicit row-monomial matrix description of `ccl51GenMat`. -/
theorem ccl51GenMat_def :
    ccl51GenMat =
      ![monoMat ![0, 1, 2, 3, 4, 5, 6, 7] ![1, -1, -1, 1, -1, 1, 1, -1],
        monoMat ![1, 0, 3, 2, 5, 4, 7, 6] ![1, 1, 1, 1, 1, 1, 1, 1],
        monoMat ![1, 0, 3, 2, 5, 4, 7, 6]
          ![Complex.I, -Complex.I, Complex.I, -Complex.I,
            Complex.I, -Complex.I, Complex.I, -Complex.I],
        monoMat ![2, 3, 0, 1, 6, 7, 4, 5] ![1, -1, 1, -1, 1, -1, 1, -1],
        monoMat ![2, 3, 0, 1, 6, 7, 4, 5]
          ![Complex.I, -Complex.I, -Complex.I, Complex.I,
            Complex.I, -Complex.I, -Complex.I, Complex.I],
        monoMat ![4, 5, 6, 7, 0, 1, 2, 3] ![-1, 1, 1, -1, 1, -1, -1, 1]] := by
  funext i; fin_cases i <;>
    (dsimp [ccl51GenMat]; congr 1; funext r; fin_cases r <;>
      simp [ccl51Coeff, ccl51CoeffZ, gCast_one, gCast_neg_one, gCast_I, gCast_neg_I])

private lemma ccl51_hsq :
    ∀ i r, ccl51Coeff i r * ccl51Coeff i (ccl60Sigma i r) =
      (TauCeti.realCliffordWeight 5 1 i : ℂ) :=
  complex_sq_of_gauss (p := 5) (q := 1) ccl51Coeff (by decide) (fun _ _ ↦ rfl)

private lemma ccl51_hanti :
    ∀ i j, i ≠ j → ∀ r,
      ccl51Coeff i r * ccl51Coeff j (ccl60Sigma i r) +
        ccl51Coeff j r * ccl51Coeff i (ccl60Sigma j r) = 0 :=
  complex_anti_of_gauss (p := 5) (q := 1) ccl51Coeff (by decide) (fun _ _ ↦ rfl)

private lemma ccl51_hadj :
    ∀ i r, star (ccl51Coeff i (ccl60Sigma i r)) =
      (TauCeti.realCliffordWeight 5 1 i : ℂ) • ccl51Coeff i r :=
  complex_adj_of_gauss (p := 5) (q := 1) ccl51Coeff (by decide) (fun _ _ ↦ rfl)

private noncomputable def ccl51Lift : ComplexCl 5 1 →ₐ[ℂ] Matrix (Fin 8) (Fin 8) ℂ :=
  monoGenLiftComplex ccl60Sigma ccl51Coeff ccl60_hinv ccl51_hsq ccl60_hcomm ccl51_hanti

private lemma ccl51Lift_gen (i : Fin 6) : ccl51Lift (complexGen 5 1 i) = ccl51GenMat i :=
  monoGenLiftComplex_gen (p := 5) (q := 1)
    ccl60Sigma ccl51Coeff ccl60_hinv ccl51_hsq ccl60_hcomm ccl51_hanti i

private lemma ccl51Lift_ccl51T : ccl51Lift ccl51T = matE 0 0 := by
  rw [ccl51T_def, ccl51P_def, ← gCast_I]
  exact complex6_lift_T ccl51Lift ccl51Lift_gen (0, 1) (0, 1)
    (by decide : (1 : Fin 6) < 2) (by decide : (3 : Fin 6) < 4)
    (by decide) (by decide) (by decide) (by decide)

/-- Complex 8-element basis $\{t, \mathbf{e}_2 t, \mathbf{e}_4 t, \mathbf{e}_{24} t,
\mathbf{e}_6 t, \mathbf{e}_{26} t, \mathbf{e}_{46} t, \mathbf{e}_{246} t\}$ of the minimal
left ideal $(\mathbb{C} \otimes_{\mathbb{R}} Cl_{5,1}) t$. -/
noncomputable def ccl51IdealBasis : Fin 8 → ComplexCl 5 1 :=
  ![ccl51T, complexGen 5 1 1 * ccl51T, complexGen 5 1 3 * ccl51T,
    complexBlade 5 1 {1, 3} * ccl51T, complexGen 5 1 5 * ccl51T,
    complexBlade 5 1 {1, 5} * ccl51T, complexBlade 5 1 {3, 5} * ccl51T,
    complexBlade 5 1 {1, 3, 5} * ccl51T]

/-- Definitional unfolding of `ccl51IdealBasis`. -/
theorem ccl51IdealBasis_def :
    ccl51IdealBasis =
      ![ccl51T, complexGen 5 1 1 * ccl51T, complexGen 5 1 3 * ccl51T,
        complexBlade 5 1 {1, 3} * ccl51T, complexGen 5 1 5 * ccl51T,
        complexBlade 5 1 {1, 5} * ccl51T, complexBlade 5 1 {3, 5} * ccl51T,
        complexBlade 5 1 {1, 3, 5} * ccl51T] := by rfl

private lemma ccl51Lift_idealBasis (i : Fin 8) :
    ccl51Lift (ccl51IdealBasis i) = colMat 0 (Pi.single i 1) := by
  have hg : ∀ k,
      ccl51Lift (complexGen 5 1 k) = monoMat (ccl60Sigma k) fun r ↦ gCast (ccl51CoeffZ k r) :=
    ccl51Lift_gen
  fin_cases i <;> dsimp [ccl51IdealBasis]
  · exact ccl51Lift_ccl51T.trans (matE_eq_colMat 0 0)
  · exact monoLift_gen_T_col ccl51Lift hg ccl51Lift_ccl51T (by decide)
  · exact monoLift_gen_T_col ccl51Lift hg ccl51Lift_ccl51T (by decide)
  · exact monoLift_pair_T_col ccl51Lift hg ccl51Lift_ccl51T (by decide) (by decide)
  · exact monoLift_gen_T_col ccl51Lift hg ccl51Lift_ccl51T (by decide)
  · exact monoLift_pair_T_col ccl51Lift hg ccl51Lift_ccl51T (by decide) (by decide)
  · exact monoLift_pair_T_col ccl51Lift hg ccl51Lift_ccl51T (by decide) (by decide)
  · exact monoLift_triple_T_col ccl51Lift hg ccl51Lift_ccl51T (by decide) (by decide) (by decide)

/-- Canonical $\mathbb{C}$-algebra isomorphism
$\mathbb{C} \otimes_{\mathbb{R}} Cl_{5,1} \simeq_{\mathbb{C}} M_8(\mathbb{C})$. -/
noncomputable def ccl51AlgEquiv : ComplexCl 5 1 ≃ₐ[ℂ] Matrix (Fin 8) (Fin 8) ℂ :=
  monoGenEquivComplex (p := 5) (q := 1) (d := 8) 0 ccl60Sigma ccl51Coeff ccl60_hinv ccl51_hsq
    ccl60_hcomm ccl51_hanti ccl51_hadj (by norm_num)
    (colSpan_of_basis_complex 0 ccl51Lift ccl51IdealBasis ccl51Lift_idealBasis)

private lemma ccl51AlgEquiv_apply_eq (x : ComplexCl 5 1) : ccl51AlgEquiv x = ccl51Lift x :=
  monoGenEquivComplex_apply (p := 5) (q := 1) (d := 8) 0 ccl60Sigma ccl51Coeff ccl60_hinv
    ccl51_hsq ccl60_hcomm ccl51_hanti ccl51_hadj _ _ x

/-- Image of `ccl51T` under `ccl51AlgEquiv` is `matE 0 0`. -/
@[simp]
theorem ccl51AlgEquiv_ccl51T : ccl51AlgEquiv ccl51T = matE 0 0 := by
  rw [ccl51AlgEquiv_apply_eq, ccl51Lift_ccl51T]

/-- Complex $8 \times 8$ generator matrices $\hat{e}_1, \dots, \hat{e}_6$ of
$\mathbb{C} \otimes_{\mathbb{R}} Cl_{5,1}$. -/
theorem ccl51AlgEquiv_gen :
    (∀ i : Fin 6, ccl51AlgEquiv (complexGen 5 1 i) = ccl51GenMat i) ∧
      ccl51AlgEquiv (complexGen 5 1 0) =
        (matE 0 0 : Matrix (Fin 8) (Fin 8) ℂ) - matE 1 1 - matE 2 2 + matE 3 3 -
          matE 4 4 + matE 5 5 + matE 6 6 - matE 7 7 ∧
      ccl51AlgEquiv (complexGen 5 1 1) =
        (matE 0 1 : Matrix (Fin 8) (Fin 8) ℂ) + matE 1 0 + matE 2 3 + matE 3 2 +
          matE 4 5 + matE 5 4 + matE 6 7 + matE 7 6 ∧
      ccl51AlgEquiv (complexGen 5 1 2) =
        Complex.I • ((matE 0 1 : Matrix (Fin 8) (Fin 8) ℂ) - matE 1 0 + matE 2 3 - matE 3 2 +
          matE 4 5 - matE 5 4 + matE 6 7 - matE 7 6) ∧
      ccl51AlgEquiv (complexGen 5 1 3) =
        (matE 0 2 : Matrix (Fin 8) (Fin 8) ℂ) - matE 1 3 + matE 2 0 - matE 3 1 +
          matE 4 6 - matE 5 7 + matE 6 4 - matE 7 5 ∧
      ccl51AlgEquiv (complexGen 5 1 4) =
        Complex.I • ((matE 0 2 : Matrix (Fin 8) (Fin 8) ℂ) - matE 1 3 - matE 2 0 + matE 3 1 +
          matE 4 6 - matE 5 7 - matE 6 4 + matE 7 5) ∧
      ccl51AlgEquiv (complexGen 5 1 5) =
        -(matE 0 4 : Matrix (Fin 8) (Fin 8) ℂ) + matE 1 5 + matE 2 6 - matE 3 7 +
          matE 4 0 - matE 5 1 - matE 6 2 + matE 7 3 := by
  refine ⟨fun i ↦ by rw [ccl51AlgEquiv_apply_eq, ccl51Lift_gen], ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    rw [ccl51AlgEquiv_apply_eq, ccl51Lift_gen, ccl51GenMat, monoMat_eq_sum_matE,
      Fin.sum_univ_eight]
    simp only [ccl60Sigma, ccl51Coeff, ccl51CoeffZ, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, gCast_one, gCast_neg_one, gCast_I, gCast_neg_I, one_smul, neg_smul,
      smul_add, smul_sub]
  all_goals abel

/-- `ccl51T` is a primitive idempotent in $\mathbb{C} \otimes_{\mathbb{R}} Cl_{5,1}$. -/
theorem isPrimitiveIdempotent_ccl51T : TauCeti.IsPrimitiveIdempotent ccl51T :=
  isPrimitiveIdempotent_of_algEquiv_matE 0 ccl51AlgEquiv ccl51AlgEquiv_ccl51T

/-- Ring isomorphism $t (\mathbb{C} \otimes_{\mathbb{R}} Cl_{5,1}) t \simeq \mathbb{C}$. -/
noncomputable def ccl51CornerRingEquiv : isIdempotentElem_ccl51T.Corner ≃+* ℂ :=
  cornerRingEquivOfMapMatE 0 ccl51AlgEquiv.toRingEquiv isIdempotentElem_ccl51T
    ccl51AlgEquiv_ccl51T

/-- Evaluation of `ccl51CornerRingEquiv` at the `(0, 0)` matrix entry. -/
@[simp]
theorem ccl51CornerRingEquiv_apply (x : isIdempotentElem_ccl51T.Corner) :
    ccl51CornerRingEquiv x = ccl51AlgEquiv x.1 0 0 :=
  cornerRingEquivOfMapMatE_apply 0 ccl51AlgEquiv.toRingEquiv isIdempotentElem_ccl51T
    ccl51AlgEquiv_ccl51T x

/-- Two-sided corner basis $\{t 1 t\} = \{t\}$ mapping to $\{E_{11}\}$. -/
theorem ccl51_corner_basis :
    ccl51T * 1 * ccl51T = ccl51T ∧
      ccl51AlgEquiv (ccl51T * 1 * ccl51T) = (matE 0 0 : Matrix (Fin 8) (Fin 8) ℂ) :=
  complex8_corner_basis ccl51AlgEquiv isIdempotentElem_ccl51T ccl51AlgEquiv_ccl51T

/-- General algebraic spinor $\Psi(s)$ in $(\mathbb{C} \otimes_{\mathbb{R}} Cl_{5,1}) t$. -/
noncomputable def ccl51Spinor (s : Fin 8 → ℂ) : ComplexCl 5 1 :=
  (s 0 • 1 + s 1 • complexGen 5 1 1 + s 2 • complexGen 5 1 3 +
      s 3 • complexBlade 5 1 {1, 3} + s 4 • complexGen 5 1 5 +
      s 5 • complexBlade 5 1 {1, 5} + s 6 • complexBlade 5 1 {3, 5} +
      s 7 • complexBlade 5 1 {1, 3, 5}) * ccl51T

/-- Definitional unfolding of `ccl51Spinor`. -/
theorem ccl51Spinor_def (s : Fin 8 → ℂ) :
    ccl51Spinor s =
      (s 0 • 1 + s 1 • complexGen 5 1 1 + s 2 • complexGen 5 1 3 +
          s 3 • complexBlade 5 1 {1, 3} + s 4 • complexGen 5 1 5 +
          s 5 • complexBlade 5 1 {1, 5} + s 6 • complexBlade 5 1 {3, 5} +
          s 7 • complexBlade 5 1 {1, 3, 5}) * ccl51T := by rfl

/-- Complex $8 \times 8$ column-matrix representation $\hat{\Psi}$ of `ccl51Spinor s`. -/
theorem ccl51AlgEquiv_spinor (s : Fin 8 → ℂ) :
    ccl51AlgEquiv (ccl51Spinor s) =
        s 0 • (matE 0 0 : Matrix (Fin 8) (Fin 8) ℂ) + s 1 • matE 1 0 + s 2 • matE 2 0 +
          s 3 • matE 3 0 + s 4 • matE 4 0 + s 5 • matE 5 0 + s 6 • matE 6 0 +
          s 7 • matE 7 0 ∧
      ccl51AlgEquiv (ccl51Spinor s) = colMat 0 s := by
  have hsum : ccl51Spinor s = ∑ i : Fin 8, s i • ccl51IdealBasis i := by
    rw [ccl51Spinor_def, Fin.sum_univ_eight]
    simp only [ccl51IdealBasis_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      add_mul, smul_mul_assoc, one_mul, add_assoc]
  exact complex8_algEquiv_spinor_of_col ccl51AlgEquiv ccl51IdealBasis hsum
    (fun i ↦ by rw [ccl51AlgEquiv_apply_eq, ccl51Lift_idealBasis])

private lemma ccl51_scalarTrace_T :
    CliffordAlgebra.scalarTrace ((TauCeti.realCliffordForm 5 1).baseChange ℂ) ccl51T =
      (2 : ℂ)⁻¹ ^ 3 := by
  rw [ccl51T_def, ccl51P_def, ← complexBlade_singleton, ← one_smul ℂ (complexBlade 5 1 {0})]
  exact scalarTrace_involutionCube_three_ttt 1 Complex.I Complex.I (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- `ccl51IdealBasis` is a $\mathbb{C}$-basis of the minimal left ideal
$(\mathbb{C} \otimes_{\mathbb{R}} Cl_{5,1}) t$. -/
theorem ccl51_ideal_span :
    LinearIndependent ℂ ccl51IdealBasis ∧
      Submodule.span ℂ (Set.range ccl51IdealBasis) =
        (Ideal.span {ccl51T} : Ideal (ComplexCl 5 1)).restrictScalars ℂ ∧
      (Ideal.span (Set.range ccl51IdealBasis) : Ideal (ComplexCl 5 1)) = Ideal.span {ccl51T} :=
  linearIndependent_and_span_complex8 (by norm_num) ccl51AlgEquiv isIdempotentElem_ccl51T
    ccl51_scalarTrace_T (ideal_mem_eight ccl51T _ _ _ _ _ _ _)
    (fun i ↦ by rw [ccl51AlgEquiv_apply_eq, ccl51Lift_idealBasis])

/-- Squared spinor norm in $\mathbb{C} \otimes_{\mathbb{R}} Cl_{5,1}$:
$-\langle \mathbf{e}_6 \widetilde{\widehat{\Psi}}^* \mathbf{e}_6 \Psi \rangle_0 =
\frac{1}{8}\sum_{i=1}^8 |s_i|^2$. -/
theorem ccl51Spinor_normSq (s : Fin 8 → ℂ) :
    complexSpinorNormSq 5 1 (ccl51Spinor s) =
        -CliffordAlgebra.scalarTrace ((TauCeti.realCliffordForm 5 1).baseChange ℂ)
          (complexGen 5 1 5 *
            CliffordAlgebra.complexConj (TauCeti.realCliffordForm 5 1) (star (ccl51Spinor s)) *
            complexGen 5 1 5 * ccl51Spinor s) ∧
      complexSpinorNormSq 5 1 (ccl51Spinor s) =
        (8⁻¹ : ℂ) * ∑ r : Fin 8, (Complex.normSq (s r) : ℂ) := by
  refine ⟨?_, ?_⟩
  · have hdag := complexDagger_eq_negBlade_star (p := 5) (q := 1) (by decide) (ccl51Spinor s)
    have h5 : (⟨5, by omega⟩ : Fin 6) = 5 := rfl
    rw [negIndexFinset_one 5, h5, complexBlade_singleton, show 1 * (1 + 1) / 2 = 1 by norm_num,
      pow_one, neg_one_smul] at hdag
    rw [complexSpinorNormSq_def, hdag, neg_mul, map_neg]
  · exact complex8_spinor_normSq_of_col ccl60_hinv ccl51_hsq ccl60_hcomm ccl51_hanti ccl51_hadj
      (by norm_num) (colSpan_of_basis_complex 0 ccl51Lift ccl51IdealBasis ccl51Lift_idealBasis)
      ccl51AlgEquiv_ccl51T ccl51_scalarTrace_T (ccl51AlgEquiv_spinor s).2

end Papers.arxiv_2412_14677
