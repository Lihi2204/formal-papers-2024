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
# Complex Spinor Data Table for Dimension $n = 4$, Part A ($Cl_{4,0}, Cl_{3,1}, Cl_{2,2}$)

This module formalizes every row (Items 1–7) of the first three complexified $4 \times 4$
spinor data tables in dimension $n = 4$ of Table XI (`complexSpinorTablesEven.tex`, lines
106–266) in A. Acus and A. Dargys, `arXiv:2412.14677v1`, covering:

* $Cl_{4,0}[\mathbb{C}(4)]$,
* $Cl_{3,1}[\mathbb{C}(4)]$,
* $Cl_{2,2}[\mathbb{C}(4)]$,

all under standard Lean axioms.

## Main declarations

* $Cl_{4,0}[\mathbb{C}(4)]$: `ccl40P`, `completeOrthogonalIdempotents_ccl40P`, `ccl40T`,
  `isIdempotentElem_ccl40T`, `isPrimitiveIdempotent_ccl40T`, `ccl40CornerRingEquiv`,
  `ccl40_corner_basis`, `ccl40IdealBasis`, `ccl40_ideal_span`, `ccl40GenMat`, `ccl40AlgEquiv`,
  `ccl40AlgEquiv_gen`, `ccl40Spinor`, `ccl40AlgEquiv_spinor`, `ccl40Spinor_normSq`.
* $Cl_{3,1}[\mathbb{C}(4)]$: `ccl31P`, `completeOrthogonalIdempotents_ccl31P`, `ccl31T`,
  `isIdempotentElem_ccl31T`, `isPrimitiveIdempotent_ccl31T`, `ccl31CornerRingEquiv`,
  `ccl31_corner_basis`, `ccl31IdealBasis`, `ccl31_ideal_span`, `ccl31GenMat`, `ccl31AlgEquiv`,
  `ccl31AlgEquiv_gen`, `ccl31Spinor`, `ccl31AlgEquiv_spinor`, `ccl31Spinor_normSq`.
* $Cl_{2,2}[\mathbb{C}(4)]$: `ccl22P`, `completeOrthogonalIdempotents_ccl22P`, `ccl22T`,
  `isIdempotentElem_ccl22T`, `isPrimitiveIdempotent_ccl22T`, `ccl22CornerRingEquiv`,
  `ccl22_corner_basis`, `ccl22IdealBasis`, `ccl22_ideal_span`, `ccl22GenMat`, `ccl22AlgEquiv`,
  `ccl22AlgEquiv_gen`, `ccl22Spinor`, `ccl22AlgEquiv_spinor`, `ccl22Spinor_normSq`.

## Source correspondence

* `complexSpinorTablesEven.tex` lines 110–183 (`Table XI`):
  $Cl_{4,0}[\mathbb{C}(4)]$ and $Cl_{3,1}[\mathbb{C}(4)]$.
* `complexSpinorTablesEven.tex` lines 188–265 (`Table XI`):
  $Cl_{2,2}[\mathbb{C}(4)]$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_14677

open scoped Matrix ComplexConjugate symmDiff

/-! ### Private shared helpers for $n = 4$ complex blades and Gaussian coefficients -/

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

private def bladeSignInt4 (p q : ℕ) (s t : Finset (Fin (p + q))) : ℤ :=
  (-1 : ℤ) ^ (∑ i ∈ s, (t.filter (· < i)).card) *
    ∏ i ∈ s ∩ t, if (i : ℕ) < p then (1 : ℤ) else -1

private lemma complexBlade_mul_eq_signInt4 (p q : ℕ) (s t : Finset (Fin (p + q))) :
    complexBlade p q s * complexBlade p q t =
      (bladeSignInt4 p q s t : ℂ) • complexBlade p q (s ∆ t) := by
  rw [complexBlade_mul_complexBlade]; congr 1; rw [bladeSignInt4, bladeMulSign_def]; push_cast
  congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_
  by_cases hi : (i : ℕ) < p
  · simp [hi]
  · simp [hi, TauCeti.realCliffordWeight_of_le (Nat.le_of_not_lt hi)]

private lemma complexBlade_smul_sq_one {p q : ℕ} {g : ℤ × ℤ} {s : Finset (Fin (p + q))}
    (h : gMul (gMul g g) (bladeSignInt4 p q s s, 0) = (1, 0)) :
    (gCast g • complexBlade p q s) * (gCast g • complexBlade p q s) = 1 := by
  rw [smul_mul_smul_comm, complexBlade_mul_eq_signInt4, symmDiff_self, Finset.bot_eq_empty,
    complexBlade_empty, smul_smul, ← gCast_int, ← gCast_mul, ← gCast_mul, h, gCast_one,
    one_smul]

private lemma commute_complexBlade_smul {p q : ℕ} (z₁ z₂ : ℂ) {s t : Finset (Fin (p + q))}
    (h : bladeSignInt4 p q s t = bladeSignInt4 p q t s) :
    Commute (z₁ • complexBlade p q s) (z₂ • complexBlade p q t) := by
  rw [Commute, SemiconjBy, smul_mul_smul_comm, smul_mul_smul_comm,
    complexBlade_mul_eq_signInt4, complexBlade_mul_eq_signInt4, symmDiff_comm t s, h,
    mul_comm z₁ z₂]

private lemma involutionCube_two_eq {p q : ℕ} (u₀ u₁ : ComplexCl p q) (b₀ b₁ : Bool) :
    involutionCube ![u₀, u₁] ![b₀, b₁] = involutionFactor u₀ b₀ * involutionFactor u₁ b₁ := by
  rw [involutionCube_def]
  change involutionFactor u₀ b₀ * (involutionFactor u₁ b₁ * 1) = _
  rw [mul_one]

private lemma completeOrthogonalIdempotents_two {p q : ℕ} {u₀ u₁ : ComplexCl p q}
    (h0 : u₀ * u₀ = 1) (h1 : u₁ * u₁ = 1) (h01 : Commute u₀ u₁) :
    CompleteOrthogonalIdempotents (involutionCube ![u₀, u₁]) := by
  refine completeOrthogonalIdempotents_involutionCube (fun i ↦ by fin_cases i <;> assumption)
    (fun i j hij ↦ ?_)
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | exact h01 | exact h01.symm

private lemma completeOrthogonalIdempotents_two_blade {p q : ℕ} (g₀ g₁ : ℤ × ℤ)
    {s₀ s₁ : Finset (Fin (p + q))}
    (h0 : gMul (gMul g₀ g₀) (bladeSignInt4 p q s₀ s₀, 0) = (1, 0))
    (h1 : gMul (gMul g₁ g₁) (bladeSignInt4 p q s₁ s₁, 0) = (1, 0))
    (h01 : bladeSignInt4 p q s₀ s₁ = bladeSignInt4 p q s₁ s₀) :
    CompleteOrthogonalIdempotents
      (involutionCube ![gCast g₀ • complexBlade p q s₀, gCast g₁ • complexBlade p q s₁]) :=
  completeOrthogonalIdempotents_two (complexBlade_smul_sq_one h0) (complexBlade_smul_sq_one h1)
    (commute_complexBlade_smul _ _ h01)

private lemma scalarTrace_involutionCube_two_tt {p q : ℕ} (z₀ z₁ : ℂ)
    {s₀ s₁ : Finset (Fin (p + q))} (h₀ : s₀ ≠ ∅) (h₁ : s₁ ≠ ∅) (h₀₁ : s₀ ∆ s₁ ≠ ∅) :
    CliffordAlgebra.scalarTrace ((TauCeti.realCliffordForm p q).baseChange ℂ)
      (involutionCube ![z₀ • complexBlade p q s₀, z₁ • complexBlade p q s₁] ![true, true]) =
      (2 : ℂ)⁻¹ ^ 2 := by
  rw [involutionCube_two_eq]
  exact scalarTrace_involutionFactor_mul2_complex z₀ z₁ h₀ h₁ h₀₁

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

private lemma monoMat_diag_quarter_mul2 {d : ℕ} [NeZero d]
    {σ₀ σ₁ σ₂ : Fin d → Fin d} {c₀ c₁ c₂ : Fin d → ℂ}
    (g₀ g₁ : ℤ × ℤ) {cG₀ cG₁ cG₂ : Fin d → ℤ × ℤ}
    (hc₀ : ∀ r, c₀ r = gCast (cG₀ r))
    (hc₁ : ∀ r, c₁ r = gCast (cG₁ r))
    (hc₂ : ∀ r, c₂ r = gCast (cG₂ r))
    (hσ₀ : ∀ r, σ₀ r = r) (hσ₂₁ : ∀ r, σ₂ (σ₁ r) = r)
    (h0 : gMul (gAdd (1, 0) (gMul g₀ (cG₀ 0)))
        (gAdd (1, 0) (gMul g₁ (gMul (cG₁ 0) (cG₂ (σ₁ 0))))) = (4, 0))
    (hne : ∀ r : Fin d, r ≠ 0 →
      gMul (gAdd (1, 0) (gMul g₀ (cG₀ r)))
        (gAdd (1, 0) (gMul g₁ (gMul (cG₁ r) (cG₂ (σ₁ r))))) = (0, 0)) :
    ((2⁻¹ : ℂ) • ((1 : Matrix (Fin d) (Fin d) ℂ) + gCast g₀ • monoMat σ₀ c₀)) *
        ((2⁻¹ : ℂ) • ((1 : Matrix (Fin d) (Fin d) ℂ) +
          gCast g₁ • (monoMat σ₁ c₁ * monoMat σ₂ c₂))) =
      matE 0 0 := by
  have hσc : ∀ r, (σ₂ ∘ σ₁) r = r := hσ₂₁
  rw [monoMat_mul_monoMat, one_add_smul_monoMat_diag (gCast g₀) hσ₀,
    one_add_smul_monoMat_diag (gCast g₁) hσc]
  simp only [smul_mul_smul_comm, monoMat_mul_monoMat]
  ext r s
  simp only [Matrix.smul_apply, monoMat_apply, Function.comp_apply, id_eq, smul_eq_mul,
    matE_apply]
  have hterm : ∀ x : Fin d,
      (1 + gCast g₀ * c₀ x) * (1 + gCast g₁ * (c₁ x * c₂ (σ₁ x))) =
        gCast (gMul (gAdd (1, 0) (gMul g₀ (cG₀ x)))
          (gAdd (1, 0) (gMul g₁ (gMul (cG₁ x) (cG₂ (σ₁ x)))))) := fun x ↦ by
    simp only [hc₀ x, hc₁ x, hc₂ (σ₁ x), gCast_mul, gCast_add, gCast_one]
  by_cases hr0 : r = 0
  · by_cases hrs : s = r
    · simp only [hr0, hrs, ↓reduceIte, and_self, hterm 0, h0, gCast_int]
      norm_num
    · have hs0 : s ≠ 0 := fun h ↦ hrs (h.trans hr0.symm)
      simp [hr0, hs0, Ne.symm hs0]
  · by_cases hrs : s = r
    · simp [hrs, hterm r, hne r hr0, gCast_int, Ne.symm hr0]
    · simp [hrs, Ne.symm hr0]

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

private lemma sum_colMat_single_complex {d : ℕ} (j : Fin d) (s : Fin d → ℂ) :
    ∑ i : Fin d, s i • colMat j (Pi.single i (1 : ℂ)) = colMat j s := by
  ext r c
  simp only [Matrix.sum_apply, Matrix.smul_apply, colMat_apply, smul_eq_mul]
  by_cases hc : c = j
  · subst hc; simp [Pi.single_apply]
  · simp [hc]

private lemma complex4_algEquiv_spinor_of_col {p q : ℕ}
    (ρ : ComplexCl p q ≃ₐ[ℂ] Matrix (Fin 4) (Fin 4) ℂ) (S : Fin 4 → ComplexCl p q)
    {Ψ : ComplexCl p q} {s : Fin 4 → ℂ} (hsum : Ψ = ∑ i : Fin 4, s i • S i)
    (hcolS : ∀ i : Fin 4, ρ (S i) = colMat 0 (Pi.single i 1)) :
    ρ Ψ =
        s 0 • (matE 0 0 : Matrix (Fin 4) (Fin 4) ℂ) + s 1 • matE 1 0 + s 2 • matE 2 0 +
          s 3 • matE 3 0 ∧
      ρ Ψ = colMat 0 s := by
  have hcol : ρ Ψ = colMat 0 s := by
    rw [hsum, map_sum]
    simp_rw [map_smul, hcolS]
    exact sum_colMat_single_complex 0 s
  refine ⟨?_, hcol⟩
  rw [hcol, colMat_eq_sum_matE, Fin.sum_univ_four, add_assoc, add_assoc]

private lemma linearIndependent_and_span_complex4 {p q : ℕ} (hpq : p + q = 4)
    (ρ : ComplexCl p q ≃ₐ[ℂ] Matrix (Fin 4) (Fin 4) ℂ) {S : Fin 4 → ComplexCl p q}
    {t : ComplexCl p q} (ht : IsIdempotentElem t)
    (htr : CliffordAlgebra.scalarTrace ((TauCeti.realCliffordForm p q).baseChange ℂ) t =
      (2 : ℂ)⁻¹ ^ 2)
    (hmem : ∀ i : Fin 4, S i ∈ (Ideal.span {t} : Ideal (ComplexCl p q)))
    (hcol : ∀ i : Fin 4, ρ (S i) = colMat 0 (Pi.single i 1)) :
    LinearIndependent ℂ S ∧
      Submodule.span ℂ (Set.range S) =
        (Ideal.span {t} : Ideal (ComplexCl p q)).restrictScalars ℂ ∧
      (Ideal.span (Set.range S) : Ideal (ComplexCl p q)) = Ideal.span {t} := by
  have hli : LinearIndependent ℂ S := Fintype.linearIndependent_iff.mpr fun g hg ↦ by
    have hsum : ρ (∑ i : Fin 4, g i • S i) = colMat 0 g := by
      rw [map_sum]
      simp_rw [map_smul, hcol]
      exact sum_colMat_single_complex 0 g
    rw [hg, map_zero, ← colMat_zero 0] at hsum
    exact fun i ↦ congrFun (colMat_injective 0 hsum.symm) i
  have hdim : Module.finrank ℂ (Ideal.span {t} : Ideal (ComplexCl p q)) = 4 := by
    rw [finrank_span_complexCl_of_scalarTrace (by omega : 2 ≤ p + q) ht htr, hpq]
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

private lemma complex4_spinor_normSq_of_col {p q : ℕ}
    {σ : Fin (p + q) → Fin 4 → Fin 4} {c : Fin (p + q) → Fin 4 → ℂ}
    (hinv : ∀ i r, σ i (σ i r) = r)
    (hsq : ∀ i r, c i r * c i (σ i r) = (TauCeti.realCliffordWeight p q i : ℂ))
    (hcomm : ∀ i j, i ≠ j → ∀ r, σ j (σ i r) = σ i (σ j r))
    (hanti : ∀ i j, i ≠ j → ∀ r, c i r * c j (σ i r) + c j r * c i (σ j r) = 0)
    (hadj : ∀ i r, star (c i (σ i r)) = (TauCeti.realCliffordWeight p q i : ℂ) • c i r)
    (hdim : 2 ^ (p + q) = 4 * 4)
    (hcol : ∀ v : Fin 4 → ℂ,
      ∃ x : ComplexCl p q, monoGenLiftComplex σ c hinv hsq hcomm hanti x = colMat 0 v)
    {t Ψ : ComplexCl p q} {v : Fin 4 → ℂ}
    (ht : monoGenEquivComplex 0 σ c hinv hsq hcomm hanti hadj hdim hcol t = matE 0 0)
    (htr : CliffordAlgebra.scalarTrace ((TauCeti.realCliffordForm p q).baseChange ℂ) t =
      (2 : ℂ)⁻¹ ^ 2)
    (hΨ : monoGenEquivComplex 0 σ c hinv hsq hcomm hanti hadj hdim hcol Ψ = colMat 0 v) :
    complexSpinorNormSq p q Ψ = (4⁻¹ : ℂ) * ∑ r : Fin 4, (Complex.normSq (v r) : ℂ) := by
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
  rw [hn, show (2 : ℂ)⁻¹ ^ 2 = 4⁻¹ by norm_num]

private lemma ideal_mem_four {A : Type*} [Ring A] (t a b c : A) :
    ∀ i : Fin 4, (![t, a * t, b * t, c * t] i : A) ∈ (Ideal.span {t} : Ideal A) := fun i ↦ by
  fin_cases i
  · exact Ideal.subset_span rfl
  all_goals exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)

private lemma complex4_lift_T {p q : ℕ}
    (ρ : ComplexCl p q →ₐ[ℂ] Matrix (Fin 4) (Fin 4) ℂ)
    {σ : Fin (p + q) → Fin 4 → Fin 4} {cG : Fin (p + q) → Fin 4 → ℤ × ℤ}
    (hgen : ∀ k, ρ (complexGen p q k) = monoMat (σ k) fun r ↦ gCast (cG k r))
    (g : ℤ × ℤ) {k₀ k₁ k₂ : Fin (p + q)} (hk₁₂ : k₁ < k₂)
    (hσ₀ : ∀ r, σ k₀ r = r) (hσ₂₁ : ∀ r, σ k₂ (σ k₁ r) = r)
    (h0 : gMul (gAdd (1, 0) (gMul (1, 0) (cG k₀ 0)))
        (gAdd (1, 0) (gMul g (gMul (cG k₁ 0) (cG k₂ (σ k₁ 0))))) = (4, 0))
    (hne : ∀ r : Fin 4, r ≠ 0 →
      gMul (gAdd (1, 0) (gMul (1, 0) (cG k₀ r)))
        (gAdd (1, 0) (gMul g (gMul (cG k₁ r) (cG k₂ (σ k₁ r))))) = (0, 0)) :
    ρ (involutionFactor (complexGen p q k₀) true *
        involutionFactor (gCast g • complexBlade p q {k₁, k₂}) true) = matE 0 0 := by
  rw [involutionFactor_true, involutionFactor_true, complexBlade_pair hk₁₂]
  simp_rw [invOf_two_complexCl, ← Algebra.smul_def]
  rw [map_mul, map_smul, map_smul, map_add, map_add, map_one, map_smul, map_mul,
    hgen k₀, hgen k₁, hgen k₂, ← one_smul ℂ (monoMat (σ k₀) _), ← gCast_one]
  exact monoMat_diag_quarter_mul2 (1, 0) g (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
    hσ₀ hσ₂₁ h0 hne

private lemma complex4_corner_basis {p q : ℕ}
    (ρ : ComplexCl p q ≃ₐ[ℂ] Matrix (Fin 4) (Fin 4) ℂ) {t : ComplexCl p q}
    (ht : IsIdempotentElem t) (hρ : ρ t = matE 0 0) :
    t * 1 * t = t ∧ ρ (t * 1 * t) = (matE 0 0 : Matrix (Fin 4) (Fin 4) ℂ) := by
  have h1 : t * 1 * t = t := by rw [mul_one, ht.eq]
  exact ⟨h1, by rw [h1, hρ]⟩

private def ccl4Sigma : Fin 4 → Fin 4 → Fin 4 :=
  ![![0, 1, 2, 3], ![1, 0, 3, 2], ![1, 0, 3, 2], ![2, 3, 0, 1]]

private lemma ccl4_hinv : ∀ i r, ccl4Sigma i (ccl4Sigma i r) = r := by decide

private lemma ccl4_hcomm :
    ∀ i j, i ≠ j → ∀ r, ccl4Sigma j (ccl4Sigma i r) = ccl4Sigma i (ccl4Sigma j r) := by decide

/-! ### $Cl_{4,0}[\mathbb{C}(4)]$ (Table XI, Part 1) -/

/-- Row 1 idempotent cube $\{t_1, \dots, t_4\}$ of $\mathbb{C} \otimes_{\mathbb{R}} Cl_{4,0}$
generated by $(\mathbf{e}_1, \mathrm{i}\mathbf{e}_{23})$. -/
noncomputable def ccl40P (ε : Fin 2 → Bool) : ComplexCl 4 0 :=
  involutionCube ![complexGen 4 0 0, Complex.I • complexBlade 4 0 {1, 2}] ε

theorem ccl40P_def (ε : Fin 2 → Bool) :
    ccl40P ε = involutionCube ![complexGen 4 0 0, Complex.I • complexBlade 4 0 {1, 2}] ε := by rfl

/-- `ccl40P` forms a complete family of 4 mutually annihilating idempotents summing to $1$. -/
theorem completeOrthogonalIdempotents_ccl40P : CompleteOrthogonalIdempotents ccl40P := by
  have hcl : ccl40P =
      involutionCube
        ![gCast (1, 0) • complexBlade 4 0 {0}, gCast (0, 1) • complexBlade 4 0 {1, 2}] := by
    funext ε; rw [ccl40P_def, gCast_one, gCast_I, one_smul, complexBlade_singleton]
  rw [hcl]
  exact completeOrthogonalIdempotents_two_blade (1, 0) (0, 1) (by decide) (by decide) (by decide)

/-- Row 1 primitive idempotent
$t = \frac{1}{4}(1 + \mathbf{e}_1)(1 + \mathrm{i}\mathbf{e}_{23})$ of
$\mathbb{C} \otimes_{\mathbb{R}} Cl_{4,0}$. -/
noncomputable def ccl40T : ComplexCl 4 0 := ccl40P ![true, true]

theorem ccl40T_def : ccl40T = ccl40P ![true, true] := by rfl

theorem ccl40T_eq_mul :
    ccl40T =
      involutionFactor (complexGen 4 0 0) true *
        involutionFactor (Complex.I • complexBlade 4 0 {1, 2}) true :=
  involutionCube_two_eq _ _ true true

theorem isIdempotentElem_ccl40T : IsIdempotentElem ccl40T :=
  completeOrthogonalIdempotents_ccl40P.idem _

private def ccl40CoeffG : Fin 4 → Fin 4 → ℤ × ℤ :=
  ![![(1, 0), (-1, 0), (-1, 0), (1, 0)],
    ![(0, 1), (0, -1), (0, -1), (0, 1)],
    ![(-1, 0), (-1, 0), (1, 0), (1, 0)],
    ![(0, 1), (0, 1), (0, -1), (0, -1)]]

private def ccl40Coeff (i : Fin 4) (r : Fin 4) : ℂ := gCast (ccl40CoeffG i r)

/-- Row 4 complex $4 \times 4$ generator matrices $\hat{e}_1, \dots, \hat{e}_4$ of
$\mathbb{C} \otimes_{\mathbb{R}} Cl_{4,0}$. -/
def ccl40GenMat : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ :=
  fun i ↦ monoMat (ccl4Sigma i) (ccl40Coeff i)

theorem ccl40GenMat_def :
    ccl40GenMat =
      ![monoMat ![0, 1, 2, 3] ![1, -1, -1, 1],
        monoMat ![1, 0, 3, 2] ![Complex.I, -Complex.I, -Complex.I, Complex.I],
        monoMat ![1, 0, 3, 2] ![-1, -1, 1, 1],
        monoMat ![2, 3, 0, 1] ![Complex.I, Complex.I, -Complex.I, -Complex.I]] := by
  funext i; fin_cases i <;>
    (dsimp [ccl40GenMat]; congr 1; funext r; fin_cases r <;>
      simp [ccl40Coeff, ccl40CoeffG, gCast_one, gCast_neg_one, gCast_I, gCast_neg_I])

private lemma ccl40_hsq :
    ∀ i r, ccl40Coeff i r * ccl40Coeff i (ccl4Sigma i r) =
      (TauCeti.realCliffordWeight 4 0 i : ℂ) :=
  complex_sq_of_gauss (p := 4) (q := 0) ccl40Coeff (by decide) (fun _ _ ↦ rfl)

private lemma ccl40_hanti :
    ∀ i j, i ≠ j → ∀ r,
      ccl40Coeff i r * ccl40Coeff j (ccl4Sigma i r) +
        ccl40Coeff j r * ccl40Coeff i (ccl4Sigma j r) = 0 :=
  complex_anti_of_gauss (p := 4) (q := 0) ccl40Coeff (by decide) (fun _ _ ↦ rfl)

private lemma ccl40_hadj :
    ∀ i r, star (ccl40Coeff i (ccl4Sigma i r)) =
      (TauCeti.realCliffordWeight 4 0 i : ℂ) • ccl40Coeff i r :=
  complex_adj_of_gauss (p := 4) (q := 0) ccl40Coeff (by decide) (fun _ _ ↦ rfl)

private noncomputable def ccl40Lift : ComplexCl 4 0 →ₐ[ℂ] Matrix (Fin 4) (Fin 4) ℂ :=
  monoGenLiftComplex ccl4Sigma ccl40Coeff ccl4_hinv ccl40_hsq ccl4_hcomm ccl40_hanti

private lemma ccl40Lift_gen (i : Fin 4) : ccl40Lift (complexGen 4 0 i) = ccl40GenMat i :=
  monoGenLiftComplex_gen (p := 4) (q := 0)
    ccl4Sigma ccl40Coeff ccl4_hinv ccl40_hsq ccl4_hcomm ccl40_hanti i

private lemma ccl40Lift_ccl40T : ccl40Lift ccl40T = matE 0 0 := by
  rw [ccl40T_eq_mul, ← gCast_I]
  exact complex4_lift_T ccl40Lift ccl40Lift_gen (0, 1) (by decide : (1 : Fin 4) < 2)
    (by decide) (by decide) (by decide) fun r hr ↦ by
      fin_cases r <;> first | exact absurd rfl hr | decide

/-- Row 3 / Row 5 complex 4-element basis $\{t, \mathrm{i}\mathbf{e}_2 t,
\mathrm{i}\mathbf{e}_4 t, \mathbf{e}_{24} t\}$ of the minimal left ideal
$(\mathbb{C} \otimes_{\mathbb{R}} Cl_{4,0}) t$. -/
noncomputable def ccl40IdealBasis : Fin 4 → ComplexCl 4 0 :=
  ![ccl40T, Complex.I • complexGen 4 0 1 * ccl40T, Complex.I • complexGen 4 0 3 * ccl40T,
    complexBlade 4 0 {1, 3} * ccl40T]

theorem ccl40IdealBasis_def :
    ccl40IdealBasis = ![ccl40T, Complex.I • complexGen 4 0 1 * ccl40T,
      Complex.I • complexGen 4 0 3 * ccl40T, complexBlade 4 0 {1, 3} * ccl40T] := by rfl

private lemma ccl40Lift_idealBasis (i : Fin 4) :
    ccl40Lift (ccl40IdealBasis i) = colMat 0 (Pi.single i 1) := by
  have hg : ∀ k,
      ccl40Lift (complexGen 4 0 k) = monoMat (ccl4Sigma k) fun r ↦ gCast (ccl40CoeffG k r) :=
    ccl40Lift_gen
  fin_cases i <;> dsimp [ccl40IdealBasis]
  · exact ccl40Lift_ccl40T.trans (matE_eq_colMat 0 0)
  · rw [← gCast_I]; exact monoLift_smul_gen_T_col ccl40Lift hg ccl40Lift_ccl40T (0, 1) (by decide)
  · rw [← gCast_I]; exact monoLift_smul_gen_T_col ccl40Lift hg ccl40Lift_ccl40T (0, 1) (by decide)
  · exact monoLift_pair_T_col ccl40Lift hg ccl40Lift_ccl40T (by decide) (by decide)

/-- Canonical $\mathbb{C}$-algebra isomorphism
$\mathbb{C} \otimes_{\mathbb{R}} Cl_{4,0} \simeq_{\mathbb{C}} M_4(\mathbb{C})$. -/
noncomputable def ccl40AlgEquiv : ComplexCl 4 0 ≃ₐ[ℂ] Matrix (Fin 4) (Fin 4) ℂ :=
  monoGenEquivComplex (p := 4) (q := 0) (d := 4) 0 ccl4Sigma ccl40Coeff ccl4_hinv ccl40_hsq
    ccl4_hcomm ccl40_hanti ccl40_hadj (by norm_num)
    (colSpan_of_basis_complex 0 ccl40Lift ccl40IdealBasis ccl40Lift_idealBasis)

private lemma ccl40AlgEquiv_apply_eq (x : ComplexCl 4 0) : ccl40AlgEquiv x = ccl40Lift x :=
  monoGenEquivComplex_apply (p := 4) (q := 0) (d := 4) 0 ccl4Sigma ccl40Coeff ccl4_hinv
    ccl40_hsq ccl4_hcomm ccl40_hanti ccl40_hadj _ _ x

@[simp]
theorem ccl40AlgEquiv_ccl40T : ccl40AlgEquiv ccl40T = matE 0 0 := by
  rw [ccl40AlgEquiv_apply_eq, ccl40Lift_ccl40T]

/-- Row 4 complex $4 \times 4$ generator matrices $\hat{e}_1, \dots, \hat{e}_4$ of
$\mathbb{C} \otimes_{\mathbb{R}} Cl_{4,0}$. -/
theorem ccl40AlgEquiv_gen :
    (∀ i : Fin 4, ccl40AlgEquiv (complexGen 4 0 i) = ccl40GenMat i) ∧
      ccl40AlgEquiv (complexGen 4 0 0) =
        (matE 0 0 : Matrix (Fin 4) (Fin 4) ℂ) - matE 1 1 - matE 2 2 + matE 3 3 ∧
      ccl40AlgEquiv (complexGen 4 0 1) =
        Complex.I • ((matE 0 1 : Matrix (Fin 4) (Fin 4) ℂ) - matE 1 0 - matE 2 3 + matE 3 2) ∧
      ccl40AlgEquiv (complexGen 4 0 2) =
        -(matE 0 1 : Matrix (Fin 4) (Fin 4) ℂ) - matE 1 0 + matE 2 3 + matE 3 2 ∧
      ccl40AlgEquiv (complexGen 4 0 3) =
        Complex.I • ((matE 0 2 : Matrix (Fin 4) (Fin 4) ℂ) + matE 1 3 - matE 2 0 - matE 3 1) := by
  refine ⟨fun i ↦ by rw [ccl40AlgEquiv_apply_eq, ccl40Lift_gen], ?_, ?_, ?_, ?_⟩
  all_goals
    rw [ccl40AlgEquiv_apply_eq, ccl40Lift_gen, ccl40GenMat, monoMat_eq_sum_matE,
      Fin.sum_univ_four]
    simp only [ccl4Sigma, ccl40Coeff, ccl40CoeffG, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, gCast_one, gCast_neg_one, gCast_I, gCast_neg_I, one_smul, neg_smul,
      smul_add, smul_sub]
  all_goals abel

/-- `ccl40T` is a primitive idempotent in $\mathbb{C} \otimes_{\mathbb{R}} Cl_{4,0}$. -/
theorem isPrimitiveIdempotent_ccl40T : TauCeti.IsPrimitiveIdempotent ccl40T :=
  isPrimitiveIdempotent_of_algEquiv_matE 0 ccl40AlgEquiv ccl40AlgEquiv_ccl40T

/-- Row 2 ring isomorphism $t (\mathbb{C} \otimes_{\mathbb{R}} Cl_{4,0}) t \simeq \mathbb{C}$. -/
noncomputable def ccl40CornerRingEquiv : isIdempotentElem_ccl40T.Corner ≃+* ℂ :=
  cornerRingEquivOfMapMatE 0 ccl40AlgEquiv.toRingEquiv isIdempotentElem_ccl40T
    ccl40AlgEquiv_ccl40T

@[simp]
theorem ccl40CornerRingEquiv_apply (x : isIdempotentElem_ccl40T.Corner) :
    ccl40CornerRingEquiv x = ccl40AlgEquiv x.1 0 0 :=
  cornerRingEquivOfMapMatE_apply 0 ccl40AlgEquiv.toRingEquiv isIdempotentElem_ccl40T
    ccl40AlgEquiv_ccl40T x

/-- Row 2 two-sided corner basis $\{t 1 t\} = \{t\}$ mapping to $\{E_{11}\}$. -/
theorem ccl40_corner_basis :
    ccl40T * 1 * ccl40T = ccl40T ∧
      ccl40AlgEquiv (ccl40T * 1 * ccl40T) = (matE 0 0 : Matrix (Fin 4) (Fin 4) ℂ) :=
  complex4_corner_basis ccl40AlgEquiv isIdempotentElem_ccl40T ccl40AlgEquiv_ccl40T

/-- Row 5 general algebraic spinor $\Psi(s)$ in $(\mathbb{C} \otimes_{\mathbb{R}} Cl_{4,0}) t$. -/
noncomputable def ccl40Spinor (s : Fin 4 → ℂ) : ComplexCl 4 0 :=
  (s 0 • 1 + (Complex.I * s 1) • complexGen 4 0 1 + (Complex.I * s 2) • complexGen 4 0 3 +
      s 3 • complexBlade 4 0 {1, 3}) * ccl40T

theorem ccl40Spinor_def (s : Fin 4 → ℂ) :
    ccl40Spinor s = (s 0 • 1 + (Complex.I * s 1) • complexGen 4 0 1 +
      (Complex.I * s 2) • complexGen 4 0 3 + s 3 • complexBlade 4 0 {1, 3}) * ccl40T := by rfl

/-- Row 6 complex $4 \times 4$ column-matrix representation $\hat{\Psi}$ of `ccl40Spinor s`. -/
theorem ccl40AlgEquiv_spinor (s : Fin 4 → ℂ) :
    ccl40AlgEquiv (ccl40Spinor s) =
        s 0 • (matE 0 0 : Matrix (Fin 4) (Fin 4) ℂ) + s 1 • matE 1 0 + s 2 • matE 2 0 +
          s 3 • matE 3 0 ∧
      ccl40AlgEquiv (ccl40Spinor s) = colMat 0 s := by
  have hsum : ccl40Spinor s = ∑ i : Fin 4, s i • ccl40IdealBasis i := by
    rw [ccl40Spinor_def, Fin.sum_univ_four]
    simp only [ccl40IdealBasis_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      add_mul, smul_mul_assoc, one_mul, add_assoc, smul_smul, mul_comm _ Complex.I]
  exact complex4_algEquiv_spinor_of_col ccl40AlgEquiv ccl40IdealBasis hsum
    (fun i ↦ by rw [ccl40AlgEquiv_apply_eq, ccl40Lift_idealBasis])

private lemma ccl40_scalarTrace_T :
    CliffordAlgebra.scalarTrace ((TauCeti.realCliffordForm 4 0).baseChange ℂ) ccl40T =
      (2 : ℂ)⁻¹ ^ 2 := by
  rw [ccl40T_def, ccl40P_def, ← complexBlade_singleton, ← one_smul ℂ (complexBlade 4 0 {0})]
  exact scalarTrace_involutionCube_two_tt 1 Complex.I (by decide) (by decide) (by decide)

/-- Row 3: `ccl40IdealBasis` is a $\mathbb{C}$-basis of the minimal left ideal
$(\mathbb{C} \otimes_{\mathbb{R}} Cl_{4,0}) t$. -/
theorem ccl40_ideal_span :
    LinearIndependent ℂ ccl40IdealBasis ∧
      Submodule.span ℂ (Set.range ccl40IdealBasis) =
        (Ideal.span {ccl40T} : Ideal (ComplexCl 4 0)).restrictScalars ℂ ∧
      (Ideal.span (Set.range ccl40IdealBasis) : Ideal (ComplexCl 4 0)) = Ideal.span {ccl40T} :=
  linearIndependent_and_span_complex4 (by norm_num) ccl40AlgEquiv isIdempotentElem_ccl40T
    ccl40_scalarTrace_T (ideal_mem_four ccl40T _ _ _)
    (fun i ↦ by rw [ccl40AlgEquiv_apply_eq, ccl40Lift_idealBasis])

/-- Row 7 squared spinor norm in $\mathbb{C} \otimes_{\mathbb{R}} Cl_{4,0}$:
$\langle \widetilde{\Psi}^* \Psi \rangle_0 = \frac{1}{4}\sum_{i=1}^4 |s_i|^2$. -/
theorem ccl40Spinor_normSq (s : Fin 4 → ℂ) :
    complexSpinorNormSq 4 0 (ccl40Spinor s) =
        CliffordAlgebra.scalarTrace ((TauCeti.realCliffordForm 4 0).baseChange ℂ)
          (CliffordAlgebra.complexConj (TauCeti.realCliffordForm 4 0)
              (CliffordAlgebra.reverse (ccl40Spinor s)) *
            ccl40Spinor s) ∧
      complexSpinorNormSq 4 0 (ccl40Spinor s) =
        (4⁻¹ : ℂ) * ∑ r : Fin 4, (Complex.normSq (s r) : ℂ) := by
  refine ⟨?_, ?_⟩
  · have hdag := complexDagger_eq_negBlade_reverse (p := 4) (q := 0) (by decide) (ccl40Spinor s)
    rw [negIndexFinset_zero, complexBlade_empty, mul_one, one_mul] at hdag
    simp only [Nat.zero_mul, Nat.zero_div, pow_zero, one_smul] at hdag
    rw [complexSpinorNormSq_def, hdag]
  · exact complex4_spinor_normSq_of_col ccl4_hinv ccl40_hsq ccl4_hcomm ccl40_hanti ccl40_hadj
      (by norm_num) (colSpan_of_basis_complex 0 ccl40Lift ccl40IdealBasis ccl40Lift_idealBasis)
      ccl40AlgEquiv_ccl40T ccl40_scalarTrace_T (ccl40AlgEquiv_spinor s).2

/-! ### $Cl_{3,1}[\mathbb{C}(4)]$ (Table XI, Part 2) -/

/-- Row 1 idempotent cube $\{t_1, \dots, t_4\}$ of $\mathbb{C} \otimes_{\mathbb{R}} Cl_{3,1}$
generated by $(\mathbf{e}_1, \mathrm{i}\mathbf{e}_{23})$. -/
noncomputable def ccl31P (ε : Fin 2 → Bool) : ComplexCl 3 1 :=
  involutionCube ![complexGen 3 1 0, Complex.I • complexBlade 3 1 {1, 2}] ε

theorem ccl31P_def (ε : Fin 2 → Bool) :
    ccl31P ε = involutionCube ![complexGen 3 1 0, Complex.I • complexBlade 3 1 {1, 2}] ε := by rfl

/-- `ccl31P` forms a complete family of 4 mutually annihilating idempotents summing to $1$. -/
theorem completeOrthogonalIdempotents_ccl31P : CompleteOrthogonalIdempotents ccl31P := by
  have hcl : ccl31P =
      involutionCube
        ![gCast (1, 0) • complexBlade 3 1 {0}, gCast (0, 1) • complexBlade 3 1 {1, 2}] := by
    funext ε; rw [ccl31P_def, gCast_one, gCast_I, one_smul, complexBlade_singleton]
  rw [hcl]
  exact completeOrthogonalIdempotents_two_blade (1, 0) (0, 1) (by decide) (by decide) (by decide)

/-- Row 1 primitive idempotent
$t = \frac{1}{4}(1 + \mathbf{e}_1)(1 + \mathrm{i}\mathbf{e}_{23})$ of
$\mathbb{C} \otimes_{\mathbb{R}} Cl_{3,1}$. -/
noncomputable def ccl31T : ComplexCl 3 1 := ccl31P ![true, true]

theorem ccl31T_def : ccl31T = ccl31P ![true, true] := by rfl

theorem ccl31T_eq_mul :
    ccl31T =
      involutionFactor (complexGen 3 1 0) true *
        involutionFactor (Complex.I • complexBlade 3 1 {1, 2}) true :=
  involutionCube_two_eq _ _ true true

theorem isIdempotentElem_ccl31T : IsIdempotentElem ccl31T :=
  completeOrthogonalIdempotents_ccl31P.idem _

private def ccl31CoeffG : Fin 4 → Fin 4 → ℤ × ℤ :=
  ![![(1, 0), (-1, 0), (-1, 0), (1, 0)],
    ![(0, 1), (0, -1), (0, -1), (0, 1)],
    ![(-1, 0), (-1, 0), (1, 0), (1, 0)],
    ![(0, -1), (0, -1), (0, -1), (0, -1)]]

private def ccl31Coeff (i : Fin 4) (r : Fin 4) : ℂ := gCast (ccl31CoeffG i r)

/-- Row 4 complex $4 \times 4$ generator matrices $\hat{e}_1, \dots, \hat{e}_4$ of
$\mathbb{C} \otimes_{\mathbb{R}} Cl_{3,1}$. -/
def ccl31GenMat : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ :=
  fun i ↦ monoMat (ccl4Sigma i) (ccl31Coeff i)

theorem ccl31GenMat_def :
    ccl31GenMat =
      ![monoMat ![0, 1, 2, 3] ![1, -1, -1, 1],
        monoMat ![1, 0, 3, 2] ![Complex.I, -Complex.I, -Complex.I, Complex.I],
        monoMat ![1, 0, 3, 2] ![-1, -1, 1, 1],
        monoMat ![2, 3, 0, 1] ![-Complex.I, -Complex.I, -Complex.I, -Complex.I]] := by
  funext i; fin_cases i <;>
    (dsimp [ccl31GenMat]; congr 1; funext r; fin_cases r <;>
      simp [ccl31Coeff, ccl31CoeffG, gCast_one, gCast_neg_one, gCast_I, gCast_neg_I])

private lemma ccl31_hsq :
    ∀ i r, ccl31Coeff i r * ccl31Coeff i (ccl4Sigma i r) =
      (TauCeti.realCliffordWeight 3 1 i : ℂ) :=
  complex_sq_of_gauss (p := 3) (q := 1) ccl31Coeff (by decide) (fun _ _ ↦ rfl)

private lemma ccl31_hanti :
    ∀ i j, i ≠ j → ∀ r,
      ccl31Coeff i r * ccl31Coeff j (ccl4Sigma i r) +
        ccl31Coeff j r * ccl31Coeff i (ccl4Sigma j r) = 0 :=
  complex_anti_of_gauss (p := 3) (q := 1) ccl31Coeff (by decide) (fun _ _ ↦ rfl)

private lemma ccl31_hadj :
    ∀ i r, star (ccl31Coeff i (ccl4Sigma i r)) =
      (TauCeti.realCliffordWeight 3 1 i : ℂ) • ccl31Coeff i r :=
  complex_adj_of_gauss (p := 3) (q := 1) ccl31Coeff (by decide) (fun _ _ ↦ rfl)

private noncomputable def ccl31Lift : ComplexCl 3 1 →ₐ[ℂ] Matrix (Fin 4) (Fin 4) ℂ :=
  monoGenLiftComplex ccl4Sigma ccl31Coeff ccl4_hinv ccl31_hsq ccl4_hcomm ccl31_hanti

private lemma ccl31Lift_gen (i : Fin 4) : ccl31Lift (complexGen 3 1 i) = ccl31GenMat i :=
  monoGenLiftComplex_gen (p := 3) (q := 1)
    ccl4Sigma ccl31Coeff ccl4_hinv ccl31_hsq ccl4_hcomm ccl31_hanti i

private lemma ccl31Lift_ccl31T : ccl31Lift ccl31T = matE 0 0 := by
  rw [ccl31T_eq_mul, ← gCast_I]
  exact complex4_lift_T ccl31Lift ccl31Lift_gen (0, 1) (by decide : (1 : Fin 4) < 2)
    (by decide) (by decide) (by decide) fun r hr ↦ by
      fin_cases r <;> first | exact absurd rfl hr | decide

/-- Row 3 / Row 5 complex 4-element basis $\{t, \mathrm{i}\mathbf{e}_2 t,
\mathrm{i}\mathbf{e}_4 t, \mathbf{e}_{24} t\}$ of the minimal left ideal
$(\mathbb{C} \otimes_{\mathbb{R}} Cl_{3,1}) t$. -/
noncomputable def ccl31IdealBasis : Fin 4 → ComplexCl 3 1 :=
  ![ccl31T, Complex.I • complexGen 3 1 1 * ccl31T, Complex.I • complexGen 3 1 3 * ccl31T,
    complexBlade 3 1 {1, 3} * ccl31T]

theorem ccl31IdealBasis_def :
    ccl31IdealBasis = ![ccl31T, Complex.I • complexGen 3 1 1 * ccl31T,
      Complex.I • complexGen 3 1 3 * ccl31T, complexBlade 3 1 {1, 3} * ccl31T] := by rfl

private lemma ccl31Lift_idealBasis (i : Fin 4) :
    ccl31Lift (ccl31IdealBasis i) = colMat 0 (Pi.single i 1) := by
  have hg : ∀ k,
      ccl31Lift (complexGen 3 1 k) = monoMat (ccl4Sigma k) fun r ↦ gCast (ccl31CoeffG k r) :=
    ccl31Lift_gen
  fin_cases i <;> dsimp [ccl31IdealBasis]
  · exact ccl31Lift_ccl31T.trans (matE_eq_colMat 0 0)
  · rw [← gCast_I]; exact monoLift_smul_gen_T_col ccl31Lift hg ccl31Lift_ccl31T (0, 1) (by decide)
  · rw [← gCast_I]; exact monoLift_smul_gen_T_col ccl31Lift hg ccl31Lift_ccl31T (0, 1) (by decide)
  · exact monoLift_pair_T_col ccl31Lift hg ccl31Lift_ccl31T (by decide) (by decide)

/-- Canonical $\mathbb{C}$-algebra isomorphism
$\mathbb{C} \otimes_{\mathbb{R}} Cl_{3,1} \simeq_{\mathbb{C}} M_4(\mathbb{C})$. -/
noncomputable def ccl31AlgEquiv : ComplexCl 3 1 ≃ₐ[ℂ] Matrix (Fin 4) (Fin 4) ℂ :=
  monoGenEquivComplex (p := 3) (q := 1) (d := 4) 0 ccl4Sigma ccl31Coeff ccl4_hinv ccl31_hsq
    ccl4_hcomm ccl31_hanti ccl31_hadj (by norm_num)
    (colSpan_of_basis_complex 0 ccl31Lift ccl31IdealBasis ccl31Lift_idealBasis)

private lemma ccl31AlgEquiv_apply_eq (x : ComplexCl 3 1) : ccl31AlgEquiv x = ccl31Lift x :=
  monoGenEquivComplex_apply (p := 3) (q := 1) (d := 4) 0 ccl4Sigma ccl31Coeff ccl4_hinv
    ccl31_hsq ccl4_hcomm ccl31_hanti ccl31_hadj _ _ x

@[simp]
theorem ccl31AlgEquiv_ccl31T : ccl31AlgEquiv ccl31T = matE 0 0 := by
  rw [ccl31AlgEquiv_apply_eq, ccl31Lift_ccl31T]

/-- Row 4 complex $4 \times 4$ generator matrices $\hat{e}_1, \dots, \hat{e}_4$ of
$\mathbb{C} \otimes_{\mathbb{R}} Cl_{3,1}$. -/
theorem ccl31AlgEquiv_gen :
    (∀ i : Fin 4, ccl31AlgEquiv (complexGen 3 1 i) = ccl31GenMat i) ∧
      ccl31AlgEquiv (complexGen 3 1 0) =
        (matE 0 0 : Matrix (Fin 4) (Fin 4) ℂ) - matE 1 1 - matE 2 2 + matE 3 3 ∧
      ccl31AlgEquiv (complexGen 3 1 1) =
        Complex.I • ((matE 0 1 : Matrix (Fin 4) (Fin 4) ℂ) - matE 1 0 - matE 2 3 + matE 3 2) ∧
      ccl31AlgEquiv (complexGen 3 1 2) =
        -(matE 0 1 : Matrix (Fin 4) (Fin 4) ℂ) - matE 1 0 + matE 2 3 + matE 3 2 ∧
      ccl31AlgEquiv (complexGen 3 1 3) =
        -(Complex.I •
          ((matE 0 2 : Matrix (Fin 4) (Fin 4) ℂ) + matE 1 3 + matE 2 0 + matE 3 1)) := by
  refine ⟨fun i ↦ by rw [ccl31AlgEquiv_apply_eq, ccl31Lift_gen], ?_, ?_, ?_, ?_⟩
  all_goals
    rw [ccl31AlgEquiv_apply_eq, ccl31Lift_gen, ccl31GenMat, monoMat_eq_sum_matE,
      Fin.sum_univ_four]
    simp only [ccl4Sigma, ccl31Coeff, ccl31CoeffG, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, gCast_one, gCast_neg_one, gCast_I, gCast_neg_I, one_smul, neg_smul,
      smul_add, smul_sub, neg_add]
  all_goals abel

/-- `ccl31T` is a primitive idempotent in $\mathbb{C} \otimes_{\mathbb{R}} Cl_{3,1}$. -/
theorem isPrimitiveIdempotent_ccl31T : TauCeti.IsPrimitiveIdempotent ccl31T :=
  isPrimitiveIdempotent_of_algEquiv_matE 0 ccl31AlgEquiv ccl31AlgEquiv_ccl31T

/-- Row 2 ring isomorphism $t (\mathbb{C} \otimes_{\mathbb{R}} Cl_{3,1}) t \simeq \mathbb{C}$. -/
noncomputable def ccl31CornerRingEquiv : isIdempotentElem_ccl31T.Corner ≃+* ℂ :=
  cornerRingEquivOfMapMatE 0 ccl31AlgEquiv.toRingEquiv isIdempotentElem_ccl31T
    ccl31AlgEquiv_ccl31T

@[simp]
theorem ccl31CornerRingEquiv_apply (x : isIdempotentElem_ccl31T.Corner) :
    ccl31CornerRingEquiv x = ccl31AlgEquiv x.1 0 0 :=
  cornerRingEquivOfMapMatE_apply 0 ccl31AlgEquiv.toRingEquiv isIdempotentElem_ccl31T
    ccl31AlgEquiv_ccl31T x

/-- Row 2 two-sided corner basis $\{t 1 t\} = \{t\}$ mapping to $\{E_{11}\}$. -/
theorem ccl31_corner_basis :
    ccl31T * 1 * ccl31T = ccl31T ∧
      ccl31AlgEquiv (ccl31T * 1 * ccl31T) = (matE 0 0 : Matrix (Fin 4) (Fin 4) ℂ) :=
  complex4_corner_basis ccl31AlgEquiv isIdempotentElem_ccl31T ccl31AlgEquiv_ccl31T

/-- Row 5 general algebraic spinor $\Psi(s)$ in $(\mathbb{C} \otimes_{\mathbb{R}} Cl_{3,1}) t$. -/
noncomputable def ccl31Spinor (s : Fin 4 → ℂ) : ComplexCl 3 1 :=
  (s 0 • 1 + (Complex.I * s 1) • complexGen 3 1 1 + (Complex.I * s 2) • complexGen 3 1 3 +
      s 3 • complexBlade 3 1 {1, 3}) * ccl31T

theorem ccl31Spinor_def (s : Fin 4 → ℂ) :
    ccl31Spinor s = (s 0 • 1 + (Complex.I * s 1) • complexGen 3 1 1 +
      (Complex.I * s 2) • complexGen 3 1 3 + s 3 • complexBlade 3 1 {1, 3}) * ccl31T := by rfl

/-- Row 6 complex $4 \times 4$ column-matrix representation $\hat{\Psi}$ of `ccl31Spinor s`. -/
theorem ccl31AlgEquiv_spinor (s : Fin 4 → ℂ) :
    ccl31AlgEquiv (ccl31Spinor s) =
        s 0 • (matE 0 0 : Matrix (Fin 4) (Fin 4) ℂ) + s 1 • matE 1 0 + s 2 • matE 2 0 +
          s 3 • matE 3 0 ∧
      ccl31AlgEquiv (ccl31Spinor s) = colMat 0 s := by
  have hsum : ccl31Spinor s = ∑ i : Fin 4, s i • ccl31IdealBasis i := by
    rw [ccl31Spinor_def, Fin.sum_univ_four]
    simp only [ccl31IdealBasis_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      add_mul, smul_mul_assoc, one_mul, add_assoc, smul_smul, mul_comm _ Complex.I]
  exact complex4_algEquiv_spinor_of_col ccl31AlgEquiv ccl31IdealBasis hsum
    (fun i ↦ by rw [ccl31AlgEquiv_apply_eq, ccl31Lift_idealBasis])

private lemma ccl31_scalarTrace_T :
    CliffordAlgebra.scalarTrace ((TauCeti.realCliffordForm 3 1).baseChange ℂ) ccl31T =
      (2 : ℂ)⁻¹ ^ 2 := by
  rw [ccl31T_def, ccl31P_def, ← complexBlade_singleton, ← one_smul ℂ (complexBlade 3 1 {0})]
  exact scalarTrace_involutionCube_two_tt 1 Complex.I (by decide) (by decide) (by decide)

/-- Row 3: `ccl31IdealBasis` is a $\mathbb{C}$-basis of the minimal left ideal
$(\mathbb{C} \otimes_{\mathbb{R}} Cl_{3,1}) t$. -/
theorem ccl31_ideal_span :
    LinearIndependent ℂ ccl31IdealBasis ∧
      Submodule.span ℂ (Set.range ccl31IdealBasis) =
        (Ideal.span {ccl31T} : Ideal (ComplexCl 3 1)).restrictScalars ℂ ∧
      (Ideal.span (Set.range ccl31IdealBasis) : Ideal (ComplexCl 3 1)) = Ideal.span {ccl31T} :=
  linearIndependent_and_span_complex4 (by norm_num) ccl31AlgEquiv isIdempotentElem_ccl31T
    ccl31_scalarTrace_T (ideal_mem_four ccl31T _ _ _)
    (fun i ↦ by rw [ccl31AlgEquiv_apply_eq, ccl31Lift_idealBasis])

/-- Row 7 squared spinor norm in $\mathbb{C} \otimes_{\mathbb{R}} Cl_{3,1}$:
$-\langle \mathbf{e}_4 \widetilde{\widehat{\Psi}}^* \mathbf{e}_4 \Psi \rangle_0 =
\frac{1}{4}\sum_{i=1}^4 |s_i|^2$. -/
theorem ccl31Spinor_normSq (s : Fin 4 → ℂ) :
    complexSpinorNormSq 3 1 (ccl31Spinor s) =
        -CliffordAlgebra.scalarTrace ((TauCeti.realCliffordForm 3 1).baseChange ℂ)
          (complexGen 3 1 3 *
            CliffordAlgebra.complexConj (TauCeti.realCliffordForm 3 1) (star (ccl31Spinor s)) *
            complexGen 3 1 3 * ccl31Spinor s) ∧
      complexSpinorNormSq 3 1 (ccl31Spinor s) =
        (4⁻¹ : ℂ) * ∑ r : Fin 4, (Complex.normSq (s r) : ℂ) := by
  refine ⟨?_, ?_⟩
  · have hdag := complexDagger_eq_negBlade_star (p := 3) (q := 1) (by decide) (ccl31Spinor s)
    have h3 : (⟨3, by omega⟩ : Fin 4) = 3 := by rfl
    rw [negIndexFinset_one 3, h3, complexBlade_singleton, show 1 * (1 + 1) / 2 = 1 by norm_num,
      pow_one, neg_one_smul] at hdag
    rw [complexSpinorNormSq_def, hdag, neg_mul, map_neg]
  · exact complex4_spinor_normSq_of_col ccl4_hinv ccl31_hsq ccl4_hcomm ccl31_hanti ccl31_hadj
      (by norm_num) (colSpan_of_basis_complex 0 ccl31Lift ccl31IdealBasis ccl31Lift_idealBasis)
      ccl31AlgEquiv_ccl31T ccl31_scalarTrace_T (ccl31AlgEquiv_spinor s).2

/-! ### $Cl_{2,2}[\mathbb{C}(4)]$ (Table XI, Part 3) -/

/-- Row 1 idempotent cube $\{t_1, \dots, t_4\}$ of $\mathbb{C} \otimes_{\mathbb{R}} Cl_{2,2}$
generated by $(\mathbf{e}_1, \mathbf{e}_{23})$. -/
noncomputable def ccl22P (ε : Fin 2 → Bool) : ComplexCl 2 2 :=
  involutionCube ![complexGen 2 2 0, complexBlade 2 2 {1, 2}] ε

theorem ccl22P_def (ε : Fin 2 → Bool) :
    ccl22P ε = involutionCube ![complexGen 2 2 0, complexBlade 2 2 {1, 2}] ε := by rfl

/-- `ccl22P` forms a complete family of 4 mutually annihilating idempotents summing to $1$. -/
theorem completeOrthogonalIdempotents_ccl22P : CompleteOrthogonalIdempotents ccl22P := by
  have hcl : ccl22P =
      involutionCube
        ![gCast (1, 0) • complexBlade 2 2 {0}, gCast (1, 0) • complexBlade 2 2 {1, 2}] := by
    funext ε; simp only [ccl22P_def, gCast_one, one_smul, complexBlade_singleton]
  rw [hcl]
  exact completeOrthogonalIdempotents_two_blade (1, 0) (1, 0) (by decide) (by decide) (by decide)

/-- Row 1 primitive idempotent
$t = \frac{1}{4}(1 + \mathbf{e}_1)(1 + \mathbf{e}_{23})$ of
$\mathbb{C} \otimes_{\mathbb{R}} Cl_{2,2}$. -/
noncomputable def ccl22T : ComplexCl 2 2 := ccl22P ![true, true]

theorem ccl22T_def : ccl22T = ccl22P ![true, true] := by rfl

theorem ccl22T_eq_mul :
    ccl22T =
      involutionFactor (complexGen 2 2 0) true *
        involutionFactor (complexBlade 2 2 {1, 2}) true :=
  involutionCube_two_eq _ _ true true

theorem isIdempotentElem_ccl22T : IsIdempotentElem ccl22T :=
  completeOrthogonalIdempotents_ccl22P.idem _

private def ccl22CoeffG : Fin 4 → Fin 4 → ℤ × ℤ :=
  ![![(1, 0), (-1, 0), (-1, 0), (1, 0)],
    ![(1, 0), (1, 0), (1, 0), (1, 0)],
    ![(-1, 0), (1, 0), (-1, 0), (1, 0)],
    ![(-1, 0), (1, 0), (1, 0), (-1, 0)]]

private def ccl22Coeff (i : Fin 4) (r : Fin 4) : ℂ := gCast (ccl22CoeffG i r)

/-- Row 4 complex $4 \times 4$ generator matrices $\hat{e}_1, \dots, \hat{e}_4$ of
$\mathbb{C} \otimes_{\mathbb{R}} Cl_{2,2}$. -/
def ccl22GenMat : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ :=
  fun i ↦ monoMat (ccl4Sigma i) (ccl22Coeff i)

theorem ccl22GenMat_def :
    ccl22GenMat =
      ![monoMat ![0, 1, 2, 3] ![1, -1, -1, 1],
        monoMat ![1, 0, 3, 2] ![1, 1, 1, 1],
        monoMat ![1, 0, 3, 2] ![-1, 1, -1, 1],
        monoMat ![2, 3, 0, 1] ![-1, 1, 1, -1]] := by
  funext i; fin_cases i <;>
    (dsimp [ccl22GenMat]; congr 1; funext r; fin_cases r <;>
      simp [ccl22Coeff, ccl22CoeffG, gCast_one, gCast_neg_one])

private lemma ccl22_hsq :
    ∀ i r, ccl22Coeff i r * ccl22Coeff i (ccl4Sigma i r) =
      (TauCeti.realCliffordWeight 2 2 i : ℂ) :=
  complex_sq_of_gauss (p := 2) (q := 2) ccl22Coeff (by decide) (fun _ _ ↦ rfl)

private lemma ccl22_hanti :
    ∀ i j, i ≠ j → ∀ r,
      ccl22Coeff i r * ccl22Coeff j (ccl4Sigma i r) +
        ccl22Coeff j r * ccl22Coeff i (ccl4Sigma j r) = 0 :=
  complex_anti_of_gauss (p := 2) (q := 2) ccl22Coeff (by decide) (fun _ _ ↦ rfl)

private lemma ccl22_hadj :
    ∀ i r, star (ccl22Coeff i (ccl4Sigma i r)) =
      (TauCeti.realCliffordWeight 2 2 i : ℂ) • ccl22Coeff i r :=
  complex_adj_of_gauss (p := 2) (q := 2) ccl22Coeff (by decide) (fun _ _ ↦ rfl)

private noncomputable def ccl22Lift : ComplexCl 2 2 →ₐ[ℂ] Matrix (Fin 4) (Fin 4) ℂ :=
  monoGenLiftComplex ccl4Sigma ccl22Coeff ccl4_hinv ccl22_hsq ccl4_hcomm ccl22_hanti

private lemma ccl22Lift_gen (i : Fin 4) : ccl22Lift (complexGen 2 2 i) = ccl22GenMat i :=
  monoGenLiftComplex_gen (p := 2) (q := 2)
    ccl4Sigma ccl22Coeff ccl4_hinv ccl22_hsq ccl4_hcomm ccl22_hanti i

private lemma ccl22Lift_ccl22T : ccl22Lift ccl22T = matE 0 0 := by
  rw [ccl22T_eq_mul, ← one_smul ℂ (complexBlade 2 2 {1, 2}), ← gCast_one]
  exact complex4_lift_T ccl22Lift ccl22Lift_gen (1, 0) (by decide : (1 : Fin 4) < 2)
    (by decide) (by decide) (by decide) fun r hr ↦ by
      fin_cases r <;> first | exact absurd rfl hr | decide

/-- Row 3 / Row 5 complex 4-element basis $\{t, \mathbf{e}_2 t,
\mathbf{e}_4 t, \mathbf{e}_{24} t\}$ of the minimal left ideal
$(\mathbb{C} \otimes_{\mathbb{R}} Cl_{2,2}) t$. -/
noncomputable def ccl22IdealBasis : Fin 4 → ComplexCl 2 2 :=
  ![ccl22T, complexGen 2 2 1 * ccl22T, complexGen 2 2 3 * ccl22T,
    complexBlade 2 2 {1, 3} * ccl22T]

theorem ccl22IdealBasis_def :
    ccl22IdealBasis = ![ccl22T, complexGen 2 2 1 * ccl22T, complexGen 2 2 3 * ccl22T,
      complexBlade 2 2 {1, 3} * ccl22T] := by rfl

private lemma ccl22Lift_idealBasis (i : Fin 4) :
    ccl22Lift (ccl22IdealBasis i) = colMat 0 (Pi.single i 1) := by
  have hg : ∀ k,
      ccl22Lift (complexGen 2 2 k) = monoMat (ccl4Sigma k) fun r ↦ gCast (ccl22CoeffG k r) :=
    ccl22Lift_gen
  fin_cases i <;> dsimp [ccl22IdealBasis]
  · exact ccl22Lift_ccl22T.trans (matE_eq_colMat 0 0)
  · exact monoLift_gen_T_col ccl22Lift hg ccl22Lift_ccl22T (by decide)
  · exact monoLift_gen_T_col ccl22Lift hg ccl22Lift_ccl22T (by decide)
  · exact monoLift_pair_T_col ccl22Lift hg ccl22Lift_ccl22T (by decide) (by decide)

/-- Canonical $\mathbb{C}$-algebra isomorphism
$\mathbb{C} \otimes_{\mathbb{R}} Cl_{2,2} \simeq_{\mathbb{C}} M_4(\mathbb{C})$. -/
noncomputable def ccl22AlgEquiv : ComplexCl 2 2 ≃ₐ[ℂ] Matrix (Fin 4) (Fin 4) ℂ :=
  monoGenEquivComplex (p := 2) (q := 2) (d := 4) 0 ccl4Sigma ccl22Coeff ccl4_hinv ccl22_hsq
    ccl4_hcomm ccl22_hanti ccl22_hadj (by norm_num)
    (colSpan_of_basis_complex 0 ccl22Lift ccl22IdealBasis ccl22Lift_idealBasis)

private lemma ccl22AlgEquiv_apply_eq (x : ComplexCl 2 2) : ccl22AlgEquiv x = ccl22Lift x :=
  monoGenEquivComplex_apply (p := 2) (q := 2) (d := 4) 0 ccl4Sigma ccl22Coeff ccl4_hinv
    ccl22_hsq ccl4_hcomm ccl22_hanti ccl22_hadj _ _ x

@[simp]
theorem ccl22AlgEquiv_ccl22T : ccl22AlgEquiv ccl22T = matE 0 0 := by
  rw [ccl22AlgEquiv_apply_eq, ccl22Lift_ccl22T]

/-- Row 4 complex $4 \times 4$ generator matrices $\hat{e}_1, \dots, \hat{e}_4$ of
$\mathbb{C} \otimes_{\mathbb{R}} Cl_{2,2}$. -/
theorem ccl22AlgEquiv_gen :
    (∀ i : Fin 4, ccl22AlgEquiv (complexGen 2 2 i) = ccl22GenMat i) ∧
      ccl22AlgEquiv (complexGen 2 2 0) =
        (matE 0 0 : Matrix (Fin 4) (Fin 4) ℂ) - matE 1 1 - matE 2 2 + matE 3 3 ∧
      ccl22AlgEquiv (complexGen 2 2 1) =
        (matE 0 1 : Matrix (Fin 4) (Fin 4) ℂ) + matE 1 0 + matE 2 3 + matE 3 2 ∧
      ccl22AlgEquiv (complexGen 2 2 2) =
        -(matE 0 1 : Matrix (Fin 4) (Fin 4) ℂ) + matE 1 0 - matE 2 3 + matE 3 2 ∧
      ccl22AlgEquiv (complexGen 2 2 3) =
        -(matE 0 2 : Matrix (Fin 4) (Fin 4) ℂ) + matE 1 3 + matE 2 0 - matE 3 1 := by
  refine ⟨fun i ↦ by rw [ccl22AlgEquiv_apply_eq, ccl22Lift_gen], ?_, ?_, ?_, ?_⟩
  all_goals
    rw [ccl22AlgEquiv_apply_eq, ccl22Lift_gen, ccl22GenMat, monoMat_eq_sum_matE,
      Fin.sum_univ_four]
    simp only [ccl4Sigma, ccl22Coeff, ccl22CoeffG, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, gCast_one, gCast_neg_one, one_smul, neg_one_smul]
  all_goals abel

/-- `ccl22T` is a primitive idempotent in $\mathbb{C} \otimes_{\mathbb{R}} Cl_{2,2}$. -/
theorem isPrimitiveIdempotent_ccl22T : TauCeti.IsPrimitiveIdempotent ccl22T :=
  isPrimitiveIdempotent_of_algEquiv_matE 0 ccl22AlgEquiv ccl22AlgEquiv_ccl22T

/-- Row 2 ring isomorphism $t (\mathbb{C} \otimes_{\mathbb{R}} Cl_{2,2}) t \simeq \mathbb{C}$. -/
noncomputable def ccl22CornerRingEquiv : isIdempotentElem_ccl22T.Corner ≃+* ℂ :=
  cornerRingEquivOfMapMatE 0 ccl22AlgEquiv.toRingEquiv isIdempotentElem_ccl22T
    ccl22AlgEquiv_ccl22T

@[simp]
theorem ccl22CornerRingEquiv_apply (x : isIdempotentElem_ccl22T.Corner) :
    ccl22CornerRingEquiv x = ccl22AlgEquiv x.1 0 0 :=
  cornerRingEquivOfMapMatE_apply 0 ccl22AlgEquiv.toRingEquiv isIdempotentElem_ccl22T
    ccl22AlgEquiv_ccl22T x

/-- Row 2 two-sided corner basis $\{t 1 t\} = \{t\}$ mapping to $\{E_{11}\}$. -/
theorem ccl22_corner_basis :
    ccl22T * 1 * ccl22T = ccl22T ∧
      ccl22AlgEquiv (ccl22T * 1 * ccl22T) = (matE 0 0 : Matrix (Fin 4) (Fin 4) ℂ) :=
  complex4_corner_basis ccl22AlgEquiv isIdempotentElem_ccl22T ccl22AlgEquiv_ccl22T

/-- Row 5 general algebraic spinor $\Psi(s)$ in $(\mathbb{C} \otimes_{\mathbb{R}} Cl_{2,2}) t$. -/
noncomputable def ccl22Spinor (s : Fin 4 → ℂ) : ComplexCl 2 2 :=
  (s 0 • 1 + s 1 • complexGen 2 2 1 + s 2 • complexGen 2 2 3 + s 3 • complexBlade 2 2 {1, 3}) *
    ccl22T

theorem ccl22Spinor_def (s : Fin 4 → ℂ) :
    ccl22Spinor s = (s 0 • 1 + s 1 • complexGen 2 2 1 + s 2 • complexGen 2 2 3 +
      s 3 • complexBlade 2 2 {1, 3}) * ccl22T := by rfl

/-- Row 6 complex $4 \times 4$ column-matrix representation $\hat{\Psi}$ of `ccl22Spinor s`. -/
theorem ccl22AlgEquiv_spinor (s : Fin 4 → ℂ) :
    ccl22AlgEquiv (ccl22Spinor s) =
        s 0 • (matE 0 0 : Matrix (Fin 4) (Fin 4) ℂ) + s 1 • matE 1 0 + s 2 • matE 2 0 +
          s 3 • matE 3 0 ∧
      ccl22AlgEquiv (ccl22Spinor s) = colMat 0 s := by
  have hsum : ccl22Spinor s = ∑ i : Fin 4, s i • ccl22IdealBasis i := by
    rw [ccl22Spinor_def, Fin.sum_univ_four]
    simp only [ccl22IdealBasis_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      add_mul, smul_mul_assoc, one_mul, add_assoc]
  exact complex4_algEquiv_spinor_of_col ccl22AlgEquiv ccl22IdealBasis hsum
    (fun i ↦ by rw [ccl22AlgEquiv_apply_eq, ccl22Lift_idealBasis])

private lemma ccl22_scalarTrace_T :
    CliffordAlgebra.scalarTrace ((TauCeti.realCliffordForm 2 2).baseChange ℂ) ccl22T =
      (2 : ℂ)⁻¹ ^ 2 := by
  rw [ccl22T_def, ccl22P_def, ← complexBlade_singleton, ← one_smul ℂ (complexBlade 2 2 {0}),
    ← one_smul ℂ (complexBlade 2 2 {1, 2})]
  exact scalarTrace_involutionCube_two_tt 1 1 (by decide) (by decide) (by decide)

/-- Row 3: `ccl22IdealBasis` is a $\mathbb{C}$-basis of the minimal left ideal
$(\mathbb{C} \otimes_{\mathbb{R}} Cl_{2,2}) t$. -/
theorem ccl22_ideal_span :
    LinearIndependent ℂ ccl22IdealBasis ∧
      Submodule.span ℂ (Set.range ccl22IdealBasis) =
        (Ideal.span {ccl22T} : Ideal (ComplexCl 2 2)).restrictScalars ℂ ∧
      (Ideal.span (Set.range ccl22IdealBasis) : Ideal (ComplexCl 2 2)) = Ideal.span {ccl22T} :=
  linearIndependent_and_span_complex4 (by norm_num) ccl22AlgEquiv isIdempotentElem_ccl22T
    ccl22_scalarTrace_T (ideal_mem_four ccl22T _ _ _)
    (fun i ↦ by rw [ccl22AlgEquiv_apply_eq, ccl22Lift_idealBasis])

/-- Row 7 squared spinor norm in $\mathbb{C} \otimes_{\mathbb{R}} Cl_{2,2}$:
$-\langle \mathbf{e}_{34} \widetilde{\Psi}^* \mathbf{e}_{34} \Psi \rangle_0 =
\frac{1}{4}\sum_{i=1}^4 |s_i|^2$. -/
theorem ccl22Spinor_normSq (s : Fin 4 → ℂ) :
    complexSpinorNormSq 2 2 (ccl22Spinor s) =
        -CliffordAlgebra.scalarTrace ((TauCeti.realCliffordForm 2 2).baseChange ℂ)
          (complexBlade 2 2 {2, 3} *
            CliffordAlgebra.complexConj (TauCeti.realCliffordForm 2 2)
              (CliffordAlgebra.reverse (ccl22Spinor s)) *
            complexBlade 2 2 {2, 3} * ccl22Spinor s) ∧
      complexSpinorNormSq 2 2 (ccl22Spinor s) =
        (4⁻¹ : ℂ) * ∑ r : Fin 4, (Complex.normSq (s r) : ℂ) := by
  refine ⟨?_, ?_⟩
  · have hdag := complexDagger_eq_negBlade_reverse (p := 2) (q := 2) (by decide) (ccl22Spinor s)
    have h2 : (⟨2, by omega⟩ : Fin 4) = 2 := rfl
    have h3 : (⟨2 + 1, by omega⟩ : Fin 4) = 3 := rfl
    rw [negIndexFinset_two 2, h2, h3, show 2 * (2 + 1) / 2 = 3 by norm_num,
      show (-1 : ℂ) ^ 3 = -1 by norm_num, neg_one_smul] at hdag
    rw [complexSpinorNormSq_def, hdag, neg_mul, map_neg]
  · exact complex4_spinor_normSq_of_col ccl4_hinv ccl22_hsq ccl4_hcomm ccl22_hanti ccl22_hadj
      (by norm_num) (colSpan_of_basis_complex 0 ccl22Lift ccl22IdealBasis ccl22Lift_idealBasis)
      ccl22AlgEquiv_ccl22T ccl22_scalarTrace_T (ccl22AlgEquiv_spinor s).2

end Papers.arxiv_2412_14677
