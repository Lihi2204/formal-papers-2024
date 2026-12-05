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
# Complex Spinor Data Table for Dimension $n = 4$, Part B ($Cl_{1,3}, Cl_{0,4}$)

This module formalizes every row (Items 1–7) of the remaining two complexified $4 \times 4$
spinor data tables in dimension $n = 4$ of Table XI (`complexSpinorTablesEven.tex`, lines
186–314) in A. Acus and A. Dargys, `arXiv:2412.14677v1`, covering:

* $Cl_{1,3}[\mathbb{C}(4)]$,
* $Cl_{0,4}[\mathbb{C}(4)]$,

all under standard Lean axioms.

## Main declarations

* $Cl_{1,3}[\mathbb{C}(4)]$: `ccl13P`, `completeOrthogonalIdempotents_ccl13P`, `ccl13T`,
  `isIdempotentElem_ccl13T`, `isPrimitiveIdempotent_ccl13T`, `ccl13CornerRingEquiv`,
  `ccl13_corner_basis`, `ccl13IdealBasis`, `ccl13_ideal_span`, `ccl13GenMat`, `ccl13AlgEquiv`,
  `ccl13AlgEquiv_gen`, `ccl13Spinor`, `ccl13AlgEquiv_spinor`, `ccl13Spinor_normSq`.
* $Cl_{0,4}[\mathbb{C}(4)]$: `ccl04P`, `completeOrthogonalIdempotents_ccl04P`, `ccl04T`,
  `isIdempotentElem_ccl04T`, `isPrimitiveIdempotent_ccl04T`, `ccl04CornerRingEquiv`,
  `ccl04_corner_basis`, `ccl04IdealBasis`, `ccl04_ideal_span`, `ccl04GenMat`, `ccl04AlgEquiv`,
  `ccl04AlgEquiv_gen`, `ccl04Spinor`, `ccl04AlgEquiv_spinor`, `ccl04Spinor_normSq`.

## Source correspondence

* `complexSpinorTablesEven.tex` lines 188–265 (`Table XI`):
  $Cl_{1,3}[\mathbb{C}(4)]$.
* `complexSpinorTablesEven.tex` lines 270–312 (`Table XI`):
  $Cl_{0,4}[\mathbb{C}(4)]$.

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

private lemma monoMat_diag_half_mul2 {d : ℕ} [NeZero d]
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

/-! ### $Cl_{1,3}[\mathbb{C}(4)]$ (Table XI, Part 4) -/

/-- Row 1 idempotent cube $\{t_1, \dots, t_4\}$ of $\mathbb{C} \otimes_{\mathbb{R}} Cl_{1,3}$
generated by $(\mathbf{e}_1, \mathrm{i}\mathbf{e}_{23})$. -/
noncomputable def ccl13P (ε : Fin 2 → Bool) : ComplexCl 1 3 :=
  involutionCube ![complexGen 1 3 0, Complex.I • complexBlade 1 3 {1, 2}] ε

/-- Definitional unfolding of `ccl13P`. -/
theorem ccl13P_def (ε : Fin 2 → Bool) :
    ccl13P ε = involutionCube ![complexGen 1 3 0, Complex.I • complexBlade 1 3 {1, 2}] ε := by
  rfl

/-- `ccl13P` forms a complete family of 4 mutually annihilating idempotents summing to $1$. -/
theorem completeOrthogonalIdempotents_ccl13P : CompleteOrthogonalIdempotents ccl13P := by
  have hcl : ccl13P =
      involutionCube
        ![gCast (1, 0) • complexBlade 1 3 {0}, gCast (0, 1) • complexBlade 1 3 {1, 2}] := by
    funext ε
    rw [ccl13P_def, gCast_one, gCast_I, one_smul, complexBlade_singleton]
  rw [hcl]
  exact completeOrthogonalIdempotents_two
    (complexBlade_smul_sq_one (p := 1) (q := 3) (g := (1, 0)) (s := {0}) (by decide))
    (complexBlade_smul_sq_one (p := 1) (q := 3) (g := (0, 1)) (s := {1, 2}) (by decide))
    (commute_complexBlade_smul (p := 1) (q := 3) (gCast (1, 0)) (gCast (0, 1))
      (s := {0}) (t := {1, 2}) (by decide))

/-- Row 1 primitive idempotent
$t = \frac{1}{4}(1 + \mathbf{e}_1)(1 + \mathrm{i}\mathbf{e}_{23})$ of
$\mathbb{C} \otimes_{\mathbb{R}} Cl_{1,3}$. -/
noncomputable def ccl13T : ComplexCl 1 3 := ccl13P ![true, true]

/-- Definitional unfolding of `ccl13T`. -/
theorem ccl13T_def : ccl13T = ccl13P ![true, true] := by rfl

/-- Factorization of `ccl13T` into two commuting involution factors. -/
theorem ccl13T_eq_mul :
    ccl13T =
      involutionFactor (complexGen 1 3 0) true *
        involutionFactor (Complex.I • complexBlade 1 3 {1, 2}) true :=
  involutionCube_two_eq _ _ true true

/-- `ccl13T` is an idempotent element in $\mathbb{C} \otimes_{\mathbb{R}} Cl_{1,3}$. -/
theorem isIdempotentElem_ccl13T : IsIdempotentElem ccl13T :=
  completeOrthogonalIdempotents_ccl13P.idem _

private def ccl13Sigma : Fin 4 → Fin 4 → Fin 4 :=
  ![![0, 1, 2, 3], ![1, 0, 3, 2], ![1, 0, 3, 2], ![2, 3, 0, 1]]

private def ccl13CoeffG : Fin 4 → Fin 4 → ℤ × ℤ :=
  ![![(1, 0), (-1, 0), (-1, 0), (1, 0)],
    ![(0, -1), (0, -1), (0, 1), (0, 1)],
    ![(-1, 0), (1, 0), (1, 0), (-1, 0)],
    ![(0, -1), (0, -1), (0, -1), (0, -1)]]

private def ccl13Coeff (i : Fin 4) (r : Fin 4) : ℂ := gCast (ccl13CoeffG i r)

/-- Row 4 complex $4 \times 4$ generator matrices $\hat{e}_1, \dots, \hat{e}_4$ of
$\mathbb{C} \otimes_{\mathbb{R}} Cl_{1,3}$. -/
def ccl13GenMat : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ :=
  fun i ↦ monoMat (ccl13Sigma i) (ccl13Coeff i)

/-- Explicit row-monomial matrix description of `ccl13GenMat`. -/
theorem ccl13GenMat_def :
    ccl13GenMat =
      ![monoMat ![0, 1, 2, 3] ![1, -1, -1, 1],
        monoMat ![1, 0, 3, 2] ![-Complex.I, -Complex.I, Complex.I, Complex.I],
        monoMat ![1, 0, 3, 2] ![-1, 1, 1, -1],
        monoMat ![2, 3, 0, 1] ![-Complex.I, -Complex.I, -Complex.I, -Complex.I]] := by
  funext i; fin_cases i <;>
    (dsimp [ccl13GenMat]; congr 1; funext r; fin_cases r <;>
      simp [ccl13Coeff, ccl13CoeffG, gCast_one, gCast_neg_one, gCast_I, gCast_neg_I])

private lemma ccl13_hinv : ∀ i r, ccl13Sigma i (ccl13Sigma i r) = r := by decide

private lemma ccl13_hsq :
    ∀ i r, ccl13Coeff i r * ccl13Coeff i (ccl13Sigma i r) =
      (TauCeti.realCliffordWeight 1 3 i : ℂ) :=
  complex_sq_of_gauss (p := 1) (q := 3) ccl13Coeff (by decide) (fun _ _ ↦ rfl)

private lemma ccl13_hcomm :
    ∀ i j, i ≠ j → ∀ r, ccl13Sigma j (ccl13Sigma i r) = ccl13Sigma i (ccl13Sigma j r) := by
  decide

private lemma ccl13_hanti :
    ∀ i j, i ≠ j → ∀ r,
      ccl13Coeff i r * ccl13Coeff j (ccl13Sigma i r) +
        ccl13Coeff j r * ccl13Coeff i (ccl13Sigma j r) = 0 :=
  complex_anti_of_gauss (p := 1) (q := 3) ccl13Coeff (by decide) (fun _ _ ↦ rfl)

private lemma ccl13_hadj :
    ∀ i r, star (ccl13Coeff i (ccl13Sigma i r)) =
      (TauCeti.realCliffordWeight 1 3 i : ℂ) • ccl13Coeff i r :=
  complex_adj_of_gauss (p := 1) (q := 3) ccl13Coeff (by decide) (fun _ _ ↦ rfl)

private noncomputable def ccl13Lift : ComplexCl 1 3 →ₐ[ℂ] Matrix (Fin 4) (Fin 4) ℂ :=
  monoGenLiftComplex ccl13Sigma ccl13Coeff ccl13_hinv ccl13_hsq ccl13_hcomm ccl13_hanti

private lemma ccl13Lift_gen (i : Fin 4) : ccl13Lift (complexGen 1 3 i) = ccl13GenMat i :=
  monoGenLiftComplex_gen (p := 1) (q := 3)
    ccl13Sigma ccl13Coeff ccl13_hinv ccl13_hsq ccl13_hcomm ccl13_hanti i

private lemma ccl13Lift_ccl13T : ccl13Lift ccl13T = matE 0 0 := by
  rw [ccl13T_eq_mul, involutionFactor_true, involutionFactor_true,
    complexBlade_pair (by decide : (1 : Fin 4) < 2)]
  simp_rw [invOf_two_complexCl, ← Algebra.smul_def]
  rw [map_mul, map_smul, map_smul, map_add, map_add, map_one, map_smul, map_mul,
    ccl13Lift_gen 0, ccl13Lift_gen 1, ccl13Lift_gen 2, ← one_smul ℂ (ccl13GenMat 0), ← gCast_one,
    ← gCast_I]
  exact monoMat_diag_half_mul2 (1, 0) (0, 1) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (by decide) (by decide) (by decide) fun r hr ↦ by
      fin_cases r <;> first | exact absurd rfl hr | decide

/-- Row 3 / Row 5 complex 4-element basis $\{t, \mathrm{i}\mathbf{e}_2 t,
\mathrm{i}\mathbf{e}_4 t, \mathbf{e}_{24} t\}$ of the minimal left ideal
$(\mathbb{C} \otimes_{\mathbb{R}} Cl_{1,3}) t$. -/
noncomputable def ccl13IdealBasis : Fin 4 → ComplexCl 1 3 :=
  ![ccl13T, Complex.I • complexGen 1 3 1 * ccl13T, Complex.I • complexGen 1 3 3 * ccl13T,
    complexBlade 1 3 {1, 3} * ccl13T]

/-- Definitional unfolding of `ccl13IdealBasis`. -/
theorem ccl13IdealBasis_def :
    ccl13IdealBasis = ![ccl13T, Complex.I • complexGen 1 3 1 * ccl13T,
      Complex.I • complexGen 1 3 3 * ccl13T, complexBlade 1 3 {1, 3} * ccl13T] := by rfl

private lemma ccl13Lift_idealBasis (i : Fin 4) :
    ccl13Lift (ccl13IdealBasis i) = colMat 0 (Pi.single i 1) := by
  have hg : ∀ k,
      ccl13Lift (complexGen 1 3 k) = monoMat (ccl13Sigma k) fun r ↦ gCast (ccl13CoeffG k r) :=
    ccl13Lift_gen
  fin_cases i <;> dsimp [ccl13IdealBasis]
  · exact ccl13Lift_ccl13T.trans (matE_eq_colMat 0 0)
  · rw [← gCast_I]; exact monoLift_smul_gen_T_col ccl13Lift hg ccl13Lift_ccl13T (0, 1) (by decide)
  · rw [← gCast_I]; exact monoLift_smul_gen_T_col ccl13Lift hg ccl13Lift_ccl13T (0, 1) (by decide)
  · exact monoLift_pair_T_col ccl13Lift hg ccl13Lift_ccl13T (by decide) (by decide)

/-- Canonical $\mathbb{C}$-algebra isomorphism
$\mathbb{C} \otimes_{\mathbb{R}} Cl_{1,3} \simeq_{\mathbb{C}} M_4(\mathbb{C})$. -/
noncomputable def ccl13AlgEquiv : ComplexCl 1 3 ≃ₐ[ℂ] Matrix (Fin 4) (Fin 4) ℂ :=
  monoGenEquivComplex (p := 1) (q := 3) (d := 4) 0 ccl13Sigma ccl13Coeff ccl13_hinv ccl13_hsq
    ccl13_hcomm ccl13_hanti ccl13_hadj (by norm_num)
    (colSpan_of_basis_complex 0 ccl13Lift ccl13IdealBasis ccl13Lift_idealBasis)

private lemma ccl13AlgEquiv_apply_eq (x : ComplexCl 1 3) : ccl13AlgEquiv x = ccl13Lift x :=
  monoGenEquivComplex_apply (p := 1) (q := 3) (d := 4) 0 ccl13Sigma ccl13Coeff ccl13_hinv
    ccl13_hsq ccl13_hcomm ccl13_hanti ccl13_hadj _ _ x

/-- Image of `ccl13T` under `ccl13AlgEquiv` is `matE 0 0`. -/
@[simp]
theorem ccl13AlgEquiv_ccl13T : ccl13AlgEquiv ccl13T = matE 0 0 := by
  rw [ccl13AlgEquiv_apply_eq, ccl13Lift_ccl13T]

/-- Row 4 complex $4 \times 4$ generator matrices $\hat{e}_1, \dots, \hat{e}_4$ of
$\mathbb{C} \otimes_{\mathbb{R}} Cl_{1,3}$. -/
theorem ccl13AlgEquiv_gen :
    (∀ i : Fin 4, ccl13AlgEquiv (complexGen 1 3 i) = ccl13GenMat i) ∧
      ccl13AlgEquiv (complexGen 1 3 0) =
        (matE 0 0 : Matrix (Fin 4) (Fin 4) ℂ) - matE 1 1 - matE 2 2 + matE 3 3 ∧
      ccl13AlgEquiv (complexGen 1 3 1) =
        Complex.I •
          (-(matE 0 1 : Matrix (Fin 4) (Fin 4) ℂ) - matE 1 0 + matE 2 3 + matE 3 2) ∧
      ccl13AlgEquiv (complexGen 1 3 2) =
        -(matE 0 1 : Matrix (Fin 4) (Fin 4) ℂ) + matE 1 0 + matE 2 3 - matE 3 2 ∧
      ccl13AlgEquiv (complexGen 1 3 3) =
        -(Complex.I •
          ((matE 0 2 : Matrix (Fin 4) (Fin 4) ℂ) + matE 1 3 + matE 2 0 + matE 3 1)) := by
  refine ⟨fun i ↦ by rw [ccl13AlgEquiv_apply_eq, ccl13Lift_gen], ?_, ?_, ?_, ?_⟩
  all_goals
    rw [ccl13AlgEquiv_apply_eq, ccl13Lift_gen, ccl13GenMat, monoMat_eq_sum_matE,
      Fin.sum_univ_four]
    simp only [ccl13Sigma, ccl13Coeff, ccl13CoeffG, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, gCast_one, gCast_neg_one, gCast_I, gCast_neg_I, one_smul, neg_smul,
      smul_add, smul_sub, smul_neg, neg_add]
  all_goals abel

/-- `ccl13T` is a primitive idempotent in $\mathbb{C} \otimes_{\mathbb{R}} Cl_{1,3}$. -/
theorem isPrimitiveIdempotent_ccl13T : TauCeti.IsPrimitiveIdempotent ccl13T :=
  isPrimitiveIdempotent_of_algEquiv_matE 0 ccl13AlgEquiv ccl13AlgEquiv_ccl13T

/-- Row 2 ring isomorphism $t (\mathbb{C} \otimes_{\mathbb{R}} Cl_{1,3}) t \simeq \mathbb{C}$. -/
noncomputable def ccl13CornerRingEquiv : isIdempotentElem_ccl13T.Corner ≃+* ℂ :=
  cornerRingEquivOfMapMatE 0 ccl13AlgEquiv.toRingEquiv isIdempotentElem_ccl13T
    ccl13AlgEquiv_ccl13T

/-- Evaluation of `ccl13CornerRingEquiv` at the `(0, 0)` matrix entry. -/
@[simp]
theorem ccl13CornerRingEquiv_apply (x : isIdempotentElem_ccl13T.Corner) :
    ccl13CornerRingEquiv x = ccl13AlgEquiv x.1 0 0 :=
  cornerRingEquivOfMapMatE_apply 0 ccl13AlgEquiv.toRingEquiv isIdempotentElem_ccl13T
    ccl13AlgEquiv_ccl13T x

/-- Row 2 two-sided corner basis $\{t 1 t\} = \{t\}$ mapping to $\{E_{11}\}$. -/
theorem ccl13_corner_basis :
    ccl13T * 1 * ccl13T = ccl13T ∧
      ccl13AlgEquiv (ccl13T * 1 * ccl13T) = (matE 0 0 : Matrix (Fin 4) (Fin 4) ℂ) := by
  have h1 : ccl13T * 1 * ccl13T = ccl13T := by rw [mul_one, isIdempotentElem_ccl13T.eq]
  exact ⟨h1, by rw [h1, ccl13AlgEquiv_ccl13T]⟩

/-- Row 5 general algebraic spinor $\Psi(s)$ in $(\mathbb{C} \otimes_{\mathbb{R}} Cl_{1,3}) t$. -/
noncomputable def ccl13Spinor (s : Fin 4 → ℂ) : ComplexCl 1 3 :=
  (s 0 • 1 + (Complex.I * s 1) • complexGen 1 3 1 + (Complex.I * s 2) • complexGen 1 3 3 +
      s 3 • complexBlade 1 3 {1, 3}) * ccl13T

/-- Definitional unfolding of `ccl13Spinor`. -/
theorem ccl13Spinor_def (s : Fin 4 → ℂ) :
    ccl13Spinor s = (s 0 • 1 + (Complex.I * s 1) • complexGen 1 3 1 +
      (Complex.I * s 2) • complexGen 1 3 3 + s 3 • complexBlade 1 3 {1, 3}) * ccl13T := by rfl

/-- Row 6 complex $4 \times 4$ column-matrix representation $\hat{\Psi}$ of `ccl13Spinor s`. -/
theorem ccl13AlgEquiv_spinor (s : Fin 4 → ℂ) :
    ccl13AlgEquiv (ccl13Spinor s) =
        s 0 • (matE 0 0 : Matrix (Fin 4) (Fin 4) ℂ) + s 1 • matE 1 0 + s 2 • matE 2 0 +
          s 3 • matE 3 0 ∧
      ccl13AlgEquiv (ccl13Spinor s) = colMat 0 s := by
  have hsum : ccl13Spinor s = ∑ i : Fin 4, s i • ccl13IdealBasis i := by
    rw [ccl13Spinor_def, Fin.sum_univ_four]
    simp only [ccl13IdealBasis_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      add_mul, smul_mul_assoc, one_mul, add_assoc, smul_smul, mul_comm _ Complex.I]
  exact complex4_algEquiv_spinor_of_col ccl13AlgEquiv ccl13IdealBasis hsum
    (fun i ↦ by rw [ccl13AlgEquiv_apply_eq, ccl13Lift_idealBasis])

private lemma ccl13_scalarTrace_T :
    CliffordAlgebra.scalarTrace ((TauCeti.realCliffordForm 1 3).baseChange ℂ) ccl13T =
      (2 : ℂ)⁻¹ ^ 2 := by
  rw [ccl13T_def, ccl13P_def, ← complexBlade_singleton, ← one_smul ℂ (complexBlade 1 3 {0})]
  exact scalarTrace_involutionCube_two_tt 1 Complex.I (by decide) (by decide) (by decide)

/-- Row 3: `ccl13IdealBasis` is a $\mathbb{C}$-basis of the minimal left ideal
$(\mathbb{C} \otimes_{\mathbb{R}} Cl_{1,3}) t$. -/
theorem ccl13_ideal_span :
    LinearIndependent ℂ ccl13IdealBasis ∧
      Submodule.span ℂ (Set.range ccl13IdealBasis) =
        (Ideal.span {ccl13T} : Ideal (ComplexCl 1 3)).restrictScalars ℂ ∧
      (Ideal.span (Set.range ccl13IdealBasis) : Ideal (ComplexCl 1 3)) = Ideal.span {ccl13T} :=
  linearIndependent_and_span_complex4 (by norm_num) ccl13AlgEquiv isIdempotentElem_ccl13T
    ccl13_scalarTrace_T (fun i ↦ by
      fin_cases i <;> dsimp [ccl13IdealBasis] <;>
        first | exact Ideal.subset_span rfl |
          exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))
    (fun i ↦ by rw [ccl13AlgEquiv_apply_eq, ccl13Lift_idealBasis])

/-- Row 7 squared spinor norm in $\mathbb{C} \otimes_{\mathbb{R}} Cl_{1,3}$:
$\langle \mathbf{e}_1 \widetilde{\Psi}^* \mathbf{e}_1 \Psi \rangle_0 =
\frac{1}{4}\sum_{i=1}^4 |s_i|^2$. -/
theorem ccl13Spinor_normSq (s : Fin 4 → ℂ) :
    complexSpinorNormSq 1 3 (ccl13Spinor s) =
        CliffordAlgebra.scalarTrace ((TauCeti.realCliffordForm 1 3).baseChange ℂ)
          (complexGen 1 3 0 *
            CliffordAlgebra.complexConj (TauCeti.realCliffordForm 1 3)
              (CliffordAlgebra.reverse (ccl13Spinor s)) *
            complexGen 1 3 0 * ccl13Spinor s) ∧
      complexSpinorNormSq 1 3 (ccl13Spinor s) =
        (4⁻¹ : ℂ) * ∑ r : Fin 4, (Complex.normSq (s r) : ℂ) := by
  refine ⟨?_, ?_⟩
  · have hdag := complexDagger_eq_posBlade_reverse (p := 1) (q := 3) odd_one (ccl13Spinor s)
    rw [posIndexFinset_one, complexBlade_singleton] at hdag
    simp only [Nat.sub_self, mul_zero, Nat.zero_div, pow_zero, one_smul] at hdag
    rw [complexSpinorNormSq_def, hdag]
  · exact complex4_spinor_normSq_of_col ccl13_hinv ccl13_hsq ccl13_hcomm ccl13_hanti ccl13_hadj
      (by norm_num) (colSpan_of_basis_complex 0 ccl13Lift ccl13IdealBasis ccl13Lift_idealBasis)
      ccl13AlgEquiv_ccl13T ccl13_scalarTrace_T (ccl13AlgEquiv_spinor s).2

/-! ### $Cl_{0,4}[\mathbb{C}(4)]$ (Table XI, Part 5) -/

/-- Row 1 idempotent cube $\{t_1, \dots, t_4\}$ of $\mathbb{C} \otimes_{\mathbb{R}} Cl_{0,4}$
generated by $(\mathrm{i}\mathbf{e}_1, \mathrm{i}\mathbf{e}_{23})$. -/
noncomputable def ccl04P (ε : Fin 2 → Bool) : ComplexCl 0 4 :=
  involutionCube ![Complex.I • complexGen 0 4 0, Complex.I • complexBlade 0 4 {1, 2}] ε

/-- Definitional unfolding of `ccl04P`. -/
theorem ccl04P_def (ε : Fin 2 → Bool) :
    ccl04P ε =
      involutionCube ![Complex.I • complexGen 0 4 0, Complex.I • complexBlade 0 4 {1, 2}] ε := by
  rfl

/-- `ccl04P` forms a complete family of 4 mutually annihilating idempotents summing to $1$. -/
theorem completeOrthogonalIdempotents_ccl04P : CompleteOrthogonalIdempotents ccl04P := by
  have hcl : ccl04P =
      involutionCube
        ![gCast (0, 1) • complexBlade 0 4 {0}, gCast (0, 1) • complexBlade 0 4 {1, 2}] := by
    funext ε
    rw [ccl04P_def, gCast_I, complexBlade_singleton]
  rw [hcl]
  exact completeOrthogonalIdempotents_two
    (complexBlade_smul_sq_one (p := 0) (q := 4) (g := (0, 1)) (s := {0}) (by decide))
    (complexBlade_smul_sq_one (p := 0) (q := 4) (g := (0, 1)) (s := {1, 2}) (by decide))
    (commute_complexBlade_smul (p := 0) (q := 4) (gCast (0, 1)) (gCast (0, 1))
      (s := {0}) (t := {1, 2}) (by decide))

/-- Row 1 primitive idempotent
$t = \frac{1}{4}(1 + \mathrm{i}\mathbf{e}_1)(1 + \mathrm{i}\mathbf{e}_{23})$ of
$\mathbb{C} \otimes_{\mathbb{R}} Cl_{0,4}$. -/
noncomputable def ccl04T : ComplexCl 0 4 := ccl04P ![true, true]

/-- Definitional unfolding of `ccl04T`. -/
theorem ccl04T_def : ccl04T = ccl04P ![true, true] := by rfl

/-- Factorization of `ccl04T` into two commuting involution factors. -/
theorem ccl04T_eq_mul :
    ccl04T =
      involutionFactor (Complex.I • complexGen 0 4 0) true *
        involutionFactor (Complex.I • complexBlade 0 4 {1, 2}) true :=
  involutionCube_two_eq _ _ true true

/-- `ccl04T` is an idempotent element in $\mathbb{C} \otimes_{\mathbb{R}} Cl_{0,4}$. -/
theorem isIdempotentElem_ccl04T : IsIdempotentElem ccl04T :=
  completeOrthogonalIdempotents_ccl04P.idem _

private def ccl04Sigma : Fin 4 → Fin 4 → Fin 4 :=
  ![![0, 1, 2, 3], ![1, 0, 3, 2], ![1, 0, 3, 2], ![2, 3, 0, 1]]

private def ccl04CoeffG : Fin 4 → Fin 4 → ℤ × ℤ :=
  ![![(0, -1), (0, 1), (0, 1), (0, -1)],
    ![(-1, 0), (1, 0), (-1, 0), (1, 0)],
    ![(0, 1), (0, 1), (0, 1), (0, 1)],
    ![(0, -1), (0, 1), (0, -1), (0, 1)]]

private def ccl04Coeff (i : Fin 4) (r : Fin 4) : ℂ := gCast (ccl04CoeffG i r)

/-- Row 4 complex $4 \times 4$ generator matrices $\hat{e}_1, \dots, \hat{e}_4$ of
$\mathbb{C} \otimes_{\mathbb{R}} Cl_{0,4}$. -/
def ccl04GenMat : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ :=
  fun i ↦ monoMat (ccl04Sigma i) (ccl04Coeff i)

/-- Explicit row-monomial matrix description of `ccl04GenMat`. -/
theorem ccl04GenMat_def :
    ccl04GenMat =
      ![monoMat ![0, 1, 2, 3] ![-Complex.I, Complex.I, Complex.I, -Complex.I],
        monoMat ![1, 0, 3, 2] ![-1, 1, -1, 1],
        monoMat ![1, 0, 3, 2] ![Complex.I, Complex.I, Complex.I, Complex.I],
        monoMat ![2, 3, 0, 1] ![-Complex.I, Complex.I, -Complex.I, Complex.I]] := by
  funext i; fin_cases i <;>
    (dsimp [ccl04GenMat]; congr 1; funext r; fin_cases r <;>
      simp [ccl04Coeff, ccl04CoeffG, gCast_one, gCast_neg_one, gCast_I, gCast_neg_I])

private lemma ccl04_hinv : ∀ i r, ccl04Sigma i (ccl04Sigma i r) = r := by decide

private lemma ccl04_hsq :
    ∀ i r, ccl04Coeff i r * ccl04Coeff i (ccl04Sigma i r) =
      (TauCeti.realCliffordWeight 0 4 i : ℂ) :=
  complex_sq_of_gauss (p := 0) (q := 4) ccl04Coeff (by decide) (fun _ _ ↦ rfl)

private lemma ccl04_hcomm :
    ∀ i j, i ≠ j → ∀ r, ccl04Sigma j (ccl04Sigma i r) = ccl04Sigma i (ccl04Sigma j r) := by
  decide

private lemma ccl04_hanti :
    ∀ i j, i ≠ j → ∀ r,
      ccl04Coeff i r * ccl04Coeff j (ccl04Sigma i r) +
        ccl04Coeff j r * ccl04Coeff i (ccl04Sigma j r) = 0 :=
  complex_anti_of_gauss (p := 0) (q := 4) ccl04Coeff (by decide) (fun _ _ ↦ rfl)

private lemma ccl04_hadj :
    ∀ i r, star (ccl04Coeff i (ccl04Sigma i r)) =
      (TauCeti.realCliffordWeight 0 4 i : ℂ) • ccl04Coeff i r :=
  complex_adj_of_gauss (p := 0) (q := 4) ccl04Coeff (by decide) (fun _ _ ↦ rfl)

private noncomputable def ccl04Lift : ComplexCl 0 4 →ₐ[ℂ] Matrix (Fin 4) (Fin 4) ℂ :=
  monoGenLiftComplex ccl04Sigma ccl04Coeff ccl04_hinv ccl04_hsq ccl04_hcomm ccl04_hanti

private lemma ccl04Lift_gen (i : Fin 4) : ccl04Lift (complexGen 0 4 i) = ccl04GenMat i :=
  monoGenLiftComplex_gen (p := 0) (q := 4)
    ccl04Sigma ccl04Coeff ccl04_hinv ccl04_hsq ccl04_hcomm ccl04_hanti i

private lemma ccl04Lift_ccl04T : ccl04Lift ccl04T = matE 0 0 := by
  rw [ccl04T_eq_mul, involutionFactor_true, involutionFactor_true,
    complexBlade_pair (by decide : (1 : Fin 4) < 2)]
  simp_rw [invOf_two_complexCl, ← Algebra.smul_def]
  rw [map_mul, map_smul, map_smul, map_add, map_add, map_one, map_smul, map_smul, map_mul,
    ccl04Lift_gen 0, ccl04Lift_gen 1, ccl04Lift_gen 2, ← gCast_I]
  exact monoMat_diag_half_mul2 (0, 1) (0, 1) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (by decide) (by decide) (by decide) fun r hr ↦ by
      fin_cases r <;> first | exact absurd rfl hr | decide

/-- Row 3 / Row 5 complex 4-element basis $\{t, \mathbf{e}_2 t,
\mathrm{i}\mathbf{e}_4 t, \mathrm{i}\mathbf{e}_{24} t\}$ of the minimal left ideal
$(\mathbb{C} \otimes_{\mathbb{R}} Cl_{0,4}) t$. -/
noncomputable def ccl04IdealBasis : Fin 4 → ComplexCl 0 4 :=
  ![ccl04T, complexGen 0 4 1 * ccl04T, Complex.I • complexGen 0 4 3 * ccl04T,
    Complex.I • complexBlade 0 4 {1, 3} * ccl04T]

/-- Definitional unfolding of `ccl04IdealBasis`. -/
theorem ccl04IdealBasis_def :
    ccl04IdealBasis = ![ccl04T, complexGen 0 4 1 * ccl04T,
      Complex.I • complexGen 0 4 3 * ccl04T, Complex.I • complexBlade 0 4 {1, 3} * ccl04T] := by
  rfl

private lemma ccl04Lift_idealBasis (i : Fin 4) :
    ccl04Lift (ccl04IdealBasis i) = colMat 0 (Pi.single i 1) := by
  have hg : ∀ k,
      ccl04Lift (complexGen 0 4 k) = monoMat (ccl04Sigma k) fun r ↦ gCast (ccl04CoeffG k r) :=
    ccl04Lift_gen
  fin_cases i <;> dsimp [ccl04IdealBasis]
  · exact ccl04Lift_ccl04T.trans (matE_eq_colMat 0 0)
  · exact monoLift_gen_T_col ccl04Lift hg ccl04Lift_ccl04T (by decide)
  · rw [← gCast_I]; exact monoLift_smul_gen_T_col ccl04Lift hg ccl04Lift_ccl04T (0, 1) (by decide)
  · rw [← gCast_I]
    exact monoLift_smul_pair_T_col ccl04Lift hg ccl04Lift_ccl04T (0, 1) (by decide) (by decide)

/-- Canonical $\mathbb{C}$-algebra isomorphism
$\mathbb{C} \otimes_{\mathbb{R}} Cl_{0,4} \simeq_{\mathbb{C}} M_4(\mathbb{C})$. -/
noncomputable def ccl04AlgEquiv : ComplexCl 0 4 ≃ₐ[ℂ] Matrix (Fin 4) (Fin 4) ℂ :=
  monoGenEquivComplex (p := 0) (q := 4) (d := 4) 0 ccl04Sigma ccl04Coeff ccl04_hinv ccl04_hsq
    ccl04_hcomm ccl04_hanti ccl04_hadj (by norm_num)
    (colSpan_of_basis_complex 0 ccl04Lift ccl04IdealBasis ccl04Lift_idealBasis)

private lemma ccl04AlgEquiv_apply_eq (x : ComplexCl 0 4) : ccl04AlgEquiv x = ccl04Lift x :=
  monoGenEquivComplex_apply (p := 0) (q := 4) (d := 4) 0 ccl04Sigma ccl04Coeff ccl04_hinv
    ccl04_hsq ccl04_hcomm ccl04_hanti ccl04_hadj _ _ x

/-- Image of `ccl04T` under `ccl04AlgEquiv` is `matE 0 0`. -/
@[simp]
theorem ccl04AlgEquiv_ccl04T : ccl04AlgEquiv ccl04T = matE 0 0 := by
  rw [ccl04AlgEquiv_apply_eq, ccl04Lift_ccl04T]

/-- Row 4 complex $4 \times 4$ generator matrices $\hat{e}_1, \dots, \hat{e}_4$ of
$\mathbb{C} \otimes_{\mathbb{R}} Cl_{0,4}$. -/
theorem ccl04AlgEquiv_gen :
    (∀ i : Fin 4, ccl04AlgEquiv (complexGen 0 4 i) = ccl04GenMat i) ∧
      ccl04AlgEquiv (complexGen 0 4 0) =
        Complex.I •
          (-(matE 0 0 : Matrix (Fin 4) (Fin 4) ℂ) + matE 1 1 + matE 2 2 - matE 3 3) ∧
      ccl04AlgEquiv (complexGen 0 4 1) =
        -(matE 0 1 : Matrix (Fin 4) (Fin 4) ℂ) + matE 1 0 - matE 2 3 + matE 3 2 ∧
      ccl04AlgEquiv (complexGen 0 4 2) =
        Complex.I •
          ((matE 0 1 : Matrix (Fin 4) (Fin 4) ℂ) + matE 1 0 + matE 2 3 + matE 3 2) ∧
      ccl04AlgEquiv (complexGen 0 4 3) =
        Complex.I •
          (-(matE 0 2 : Matrix (Fin 4) (Fin 4) ℂ) + matE 1 3 - matE 2 0 + matE 3 1) := by
  refine ⟨fun i ↦ by rw [ccl04AlgEquiv_apply_eq, ccl04Lift_gen], ?_, ?_, ?_, ?_⟩
  all_goals
    rw [ccl04AlgEquiv_apply_eq, ccl04Lift_gen, ccl04GenMat, monoMat_eq_sum_matE,
      Fin.sum_univ_four]
    simp only [ccl04Sigma, ccl04Coeff, ccl04CoeffG, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, gCast_one, gCast_neg_one, gCast_I, gCast_neg_I, one_smul, neg_smul,
      smul_add, smul_sub, smul_neg]
  all_goals abel

/-- `ccl04T` is a primitive idempotent in $\mathbb{C} \otimes_{\mathbb{R}} Cl_{0,4}$. -/
theorem isPrimitiveIdempotent_ccl04T : TauCeti.IsPrimitiveIdempotent ccl04T :=
  isPrimitiveIdempotent_of_algEquiv_matE 0 ccl04AlgEquiv ccl04AlgEquiv_ccl04T

/-- Row 2 ring isomorphism $t (\mathbb{C} \otimes_{\mathbb{R}} Cl_{0,4}) t \simeq \mathbb{C}$. -/
noncomputable def ccl04CornerRingEquiv : isIdempotentElem_ccl04T.Corner ≃+* ℂ :=
  cornerRingEquivOfMapMatE 0 ccl04AlgEquiv.toRingEquiv isIdempotentElem_ccl04T
    ccl04AlgEquiv_ccl04T

/-- Evaluation of `ccl04CornerRingEquiv` at the `(0, 0)` matrix entry. -/
@[simp]
theorem ccl04CornerRingEquiv_apply (x : isIdempotentElem_ccl04T.Corner) :
    ccl04CornerRingEquiv x = ccl04AlgEquiv x.1 0 0 :=
  cornerRingEquivOfMapMatE_apply 0 ccl04AlgEquiv.toRingEquiv isIdempotentElem_ccl04T
    ccl04AlgEquiv_ccl04T x

/-- Row 2 two-sided corner basis $\{t 1 t\} = \{t\}$ mapping to $\{E_{11}\}$. -/
theorem ccl04_corner_basis :
    ccl04T * 1 * ccl04T = ccl04T ∧
      ccl04AlgEquiv (ccl04T * 1 * ccl04T) = (matE 0 0 : Matrix (Fin 4) (Fin 4) ℂ) := by
  have h1 : ccl04T * 1 * ccl04T = ccl04T := by rw [mul_one, isIdempotentElem_ccl04T.eq]
  exact ⟨h1, by rw [h1, ccl04AlgEquiv_ccl04T]⟩

/-- Row 5 general algebraic spinor $\Psi(s)$ in $(\mathbb{C} \otimes_{\mathbb{R}} Cl_{0,4}) t$. -/
noncomputable def ccl04Spinor (s : Fin 4 → ℂ) : ComplexCl 0 4 :=
  (s 0 • 1 + s 1 • complexGen 0 4 1 + (Complex.I * s 2) • complexGen 0 4 3 +
      (Complex.I * s 3) • complexBlade 0 4 {1, 3}) * ccl04T

/-- Definitional unfolding of `ccl04Spinor`. -/
theorem ccl04Spinor_def (s : Fin 4 → ℂ) :
    ccl04Spinor s = (s 0 • 1 + s 1 • complexGen 0 4 1 +
      (Complex.I * s 2) • complexGen 0 4 3 + (Complex.I * s 3) • complexBlade 0 4 {1, 3}) *
      ccl04T := by rfl

/-- Row 6 complex $4 \times 4$ column-matrix representation $\hat{\Psi}$ of `ccl04Spinor s`. -/
theorem ccl04AlgEquiv_spinor (s : Fin 4 → ℂ) :
    ccl04AlgEquiv (ccl04Spinor s) =
        s 0 • (matE 0 0 : Matrix (Fin 4) (Fin 4) ℂ) + s 1 • matE 1 0 + s 2 • matE 2 0 +
          s 3 • matE 3 0 ∧
      ccl04AlgEquiv (ccl04Spinor s) = colMat 0 s := by
  have hsum : ccl04Spinor s = ∑ i : Fin 4, s i • ccl04IdealBasis i := by
    rw [ccl04Spinor_def, Fin.sum_univ_four]
    simp only [ccl04IdealBasis_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      add_mul, smul_mul_assoc, one_mul, add_assoc, smul_smul, mul_comm _ Complex.I]
  exact complex4_algEquiv_spinor_of_col ccl04AlgEquiv ccl04IdealBasis hsum
    (fun i ↦ by rw [ccl04AlgEquiv_apply_eq, ccl04Lift_idealBasis])

private lemma ccl04_scalarTrace_T :
    CliffordAlgebra.scalarTrace ((TauCeti.realCliffordForm 0 4).baseChange ℂ) ccl04T =
      (2 : ℂ)⁻¹ ^ 2 := by
  rw [ccl04T_def, ccl04P_def, ← complexBlade_singleton]
  exact scalarTrace_involutionCube_two_tt Complex.I Complex.I (by decide) (by decide) (by decide)

/-- Row 3: `ccl04IdealBasis` is a $\mathbb{C}$-basis of the minimal left ideal
$(\mathbb{C} \otimes_{\mathbb{R}} Cl_{0,4}) t$. -/
theorem ccl04_ideal_span :
    LinearIndependent ℂ ccl04IdealBasis ∧
      Submodule.span ℂ (Set.range ccl04IdealBasis) =
        (Ideal.span {ccl04T} : Ideal (ComplexCl 0 4)).restrictScalars ℂ ∧
      (Ideal.span (Set.range ccl04IdealBasis) : Ideal (ComplexCl 0 4)) = Ideal.span {ccl04T} :=
  linearIndependent_and_span_complex4 (by norm_num) ccl04AlgEquiv isIdempotentElem_ccl04T
    ccl04_scalarTrace_T (fun i ↦ by
      fin_cases i <;> dsimp [ccl04IdealBasis] <;>
        first | exact Ideal.subset_span rfl |
          exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))
    (fun i ↦ by rw [ccl04AlgEquiv_apply_eq, ccl04Lift_idealBasis])

/-- Row 7 squared spinor norm in $\mathbb{C} \otimes_{\mathbb{R}} Cl_{0,4}$:
$\langle \cliffordconjugate{\Psi}^* \Psi \rangle_0 = \frac{1}{4}\sum_{i=1}^4 |s_i|^2$. -/
theorem ccl04Spinor_normSq (s : Fin 4 → ℂ) :
    complexSpinorNormSq 0 4 (ccl04Spinor s) =
        CliffordAlgebra.scalarTrace ((TauCeti.realCliffordForm 0 4).baseChange ℂ)
          (CliffordAlgebra.complexConj (TauCeti.realCliffordForm 0 4) (star (ccl04Spinor s)) *
            ccl04Spinor s) ∧
      complexSpinorNormSq 0 4 (ccl04Spinor s) =
        (4⁻¹ : ℂ) * ∑ r : Fin 4, (Complex.normSq (s r) : ℂ) := by
  refine ⟨?_, ?_⟩
  · have hdag := complexDagger_eq_posBlade_star (p := 0) (q := 4) Even.zero (ccl04Spinor s)
    rw [posIndexFinset_zero, complexBlade_empty, one_mul, mul_one] at hdag
    simp only [Nat.zero_mul, Nat.zero_div, pow_zero, one_smul] at hdag
    rw [complexSpinorNormSq_def, hdag]
  · exact complex4_spinor_normSq_of_col ccl04_hinv ccl04_hsq ccl04_hcomm ccl04_hanti ccl04_hadj
      (by norm_num) (colSpan_of_basis_complex 0 ccl04Lift ccl04IdealBasis ccl04Lift_idealBasis)
      ccl04AlgEquiv_ccl04T ccl04_scalarTrace_T (ccl04AlgEquiv_spinor s).2

end Papers.arxiv_2412_14677
