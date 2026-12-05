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
# Odd Complex Spinor Data Tables for Vector Space Dimension $n = 5$, Part C ($Cl_{1,4}, Cl_{0,5}$)

This module formalizes all seven rows (Items 1–7) of the final two five-dimensional odd complex
spinor data tables of Table XV (`complexSpinorTablesOdd.tex`, lines 362–450) in
A. Acus and A. Dargys, `arXiv:2412.14677v1`, all under standard Lean axioms:

* $\mathbb{C} \otimes_{\mathbb{R}} Cl_{1,4} \cong \mathbb{C}(4) \oplus \mathbb{C}(4)$
* $\mathbb{C} \otimes_{\mathbb{R}} Cl_{0,5} \cong \mathbb{C}(4) \oplus \mathbb{C}(4)$

## Main declarations

* $Cl_{1,4}$: `ccl14P`, `completeOrthogonalIdempotents_ccl14P`, `ccl14T`, `ccl14T₁`, `ccl14T₂`,
  `isIdempotentElem_ccl14T`, `isIdempotentElem_ccl14T₁`, `isIdempotentElem_ccl14T₂`,
  `isPrimitiveIdempotent_ccl14T₁`, `isPrimitiveIdempotent_ccl14T₂`, `ccl14AlgEquiv`,
  `ccl14_blockDiag_gen`, `ccl14CornerBasis`, `ccl14CornerRingEquiv`, `ccl14_corner_basis`,
  `ccl14IdealBasis`, `ccl14_ideal_span`, `ccl14Spinor`, `ccl14_blockDiag_spinor`,
  `ccl14Spinor_normSq`.
* $Cl_{0,5}$: `ccl05P`, `completeOrthogonalIdempotents_ccl05P`, `ccl05T`, `ccl05T₁`, `ccl05T₂`,
  `isIdempotentElem_ccl05T`, `isIdempotentElem_ccl05T₁`, `isIdempotentElem_ccl05T₂`,
  `isPrimitiveIdempotent_ccl05T₁`, `isPrimitiveIdempotent_ccl05T₂`, `ccl05AlgEquiv`,
  `ccl05_blockDiag_gen`, `ccl05CornerBasis`, `ccl05CornerRingEquiv`, `ccl05_corner_basis`,
  `ccl05IdealBasis`, `ccl05_ideal_span`, `ccl05Spinor`, `ccl05_blockDiag_spinor`,
  `ccl05Spinor_normSq`.

## Source correspondence

* `complexSpinorTablesOdd.tex` lines 362–450 (`Table XV`):
  $Cl_{1,4}[\mathbb{C}(4) \oplus \mathbb{C}(4)]$ and
  $Cl_{0,5}[\mathbb{C}(4) \oplus \mathbb{C}(4)]$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_14677

open scoped Matrix ComplexConjugate symmDiff

/-! ### Shared private Gaussian-pair, matrix-unit, and corner helpers -/

private def gAdd (a b : ℤ × ℤ) : ℤ × ℤ := (a.1 + b.1, a.2 + b.2)
private def gMul (a b : ℤ × ℤ) : ℤ × ℤ := (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)
private def gConj (a : ℤ × ℤ) : ℤ × ℤ := (a.1, -a.2)
private def gCast (a : ℤ × ℤ) : ℂ := ⟨(a.1 : ℝ), (a.2 : ℝ)⟩
private def gSingle {d : ℕ} (j r : Fin d) : ℤ × ℤ := if r = j then (1, 0) else (0, 0)

private lemma gMul_one_left (a : ℤ × ℤ) : gMul (1, 0) a = a := by cases a; simp [gMul]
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

private lemma gCast_vec4 (a b c d : ℤ × ℤ) :
    (fun r : Fin 4 ↦ gCast (![a, b, c, d] r)) = ![gCast a, gCast b, gCast c, gCast d] :=
  funext fun r ↦ by fin_cases r <;> rfl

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

private lemma one_add_smul_monoMat_diag {d : ℕ} (z : ℂ) {σ : Fin d → Fin d} {c : Fin d → ℂ}
    (hσ : ∀ r, σ r = r) :
    (1 : Matrix (Fin d) (Fin d) ℂ) + z • monoMat σ c = monoMat id (fun r ↦ 1 + z * c r) := by
  ext r s
  simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, monoMat_apply, hσ r, id_eq,
    smul_eq_mul]
  by_cases h : r = s <;> simp [h, eq_comm]

private lemma monoMat_diag_half_mul2 {d : ℕ} [NeZero d]
    {σ₀ σ₁ σ₂ : Fin d → Fin d} {c₀ c₁ c₂ : Fin d → ℂ}
    (g₀ g₁ : ℤ × ℤ) {cG₀ cG₁ cG₂ : Fin d → ℤ × ℤ}
    (hc₀ : ∀ r, c₀ r = gCast (cG₀ r)) (hc₁ : ∀ r, c₁ r = gCast (cG₁ r))
    (hc₂ : ∀ r, c₂ r = gCast (cG₂ r)) (hσ₀ : ∀ r, σ₀ r = r) (hσ₂₁ : ∀ r, σ₂ (σ₁ r) = r)
    (h0 : gMul (gAdd (1, 0) (gMul g₀ (cG₀ 0)))
        (gAdd (1, 0) (gMul g₁ (gMul (cG₁ 0) (cG₂ (σ₁ 0))))) = (4, 0))
    (hne : ∀ r : Fin d, r ≠ 0 →
      gMul (gAdd (1, 0) (gMul g₀ (cG₀ r)))
        (gAdd (1, 0) (gMul g₁ (gMul (cG₁ r) (cG₂ (σ₁ r))))) = (0, 0)) :
    ((2⁻¹ : ℂ) • ((1 : Matrix (Fin d) (Fin d) ℂ) + gCast g₀ • monoMat σ₀ c₀)) *
        ((2⁻¹ : ℂ) • ((1 : Matrix (Fin d) (Fin d) ℂ) +
          gCast g₁ • (monoMat σ₁ c₁ * monoMat σ₂ c₂))) = matE 0 0 := by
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
    · simp only [hr0, hrs, ↓reduceIte, and_self, hterm 0, h0, gCast_int]; norm_num
    · have hs0 : s ≠ 0 := fun h ↦ hrs (h.trans hr0.symm); simp [hr0, hs0, Ne.symm hs0]
  · by_cases hrs : s = r
    · simp [hrs, hterm r, hne r hr0, gCast_int, Ne.symm hr0]
    · simp [hrs, Ne.symm hr0]

private lemma colMat_ext {d : ℕ} {K : Type*} [Zero K] {j : Fin d} {u v : Fin d → K}
    (h : ∀ r : Fin d, u r = v r) : colMat j u = colMat j v :=
  congrArg (colMat j) (funext h)

private lemma pi_single_eq_gauss {d : ℕ} (j r : Fin d) :
    (Pi.single j (1 : ℂ) : Fin d → ℂ) r = gCast (gSingle j r) := by
  by_cases hr : r = j
  · subst hr; simp [gSingle, gCast_one]
  · simp [gSingle, hr, gCast_int]

private lemma monoLift_smul_gen_T_col {p q d : ℕ} [NeZero d]
    (ρ : ComplexCl p q →ₐ[ℂ] Matrix (Fin d) (Fin d) ℂ)
    {σ : Fin (p + q) → Fin d → Fin d} {cG : Fin (p + q) → Fin d → ℤ × ℤ}
    (hgen : ∀ k, ρ (complexGen p q k) = monoMat (σ k) fun r ↦ gCast (cG k r))
    {t : ComplexCl p q} (ht : ρ t = matE 0 0) (g val : ℤ × ℤ) {k : Fin (p + q)} {i : Fin d}
    (hint : ∀ r : Fin d, gMul g (gMul (cG k r) (gSingle 0 (σ k r))) = gMul val (gSingle i r)) :
    ρ ((gCast g • complexGen p q k) * t) = gCast val • (matE i 0 : Matrix (Fin d) (Fin d) ℂ) := by
  rw [map_mul, map_smul, hgen, ht, matE_eq_colMat, smul_mul_assoc, monoMat_mul_colMat,
    smul_colMat, matE_eq_colMat, smul_colMat]
  refine colMat_ext fun r ↦ ?_
  rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, pi_single_eq_gauss 0,
    pi_single_eq_gauss i, ← gCast_mul, ← gCast_mul, ← gCast_mul, hint r]

private lemma monoLift_smul_pair_T_col {p q d : ℕ} [NeZero d]
    (ρ : ComplexCl p q →ₐ[ℂ] Matrix (Fin d) (Fin d) ℂ)
    {σ : Fin (p + q) → Fin d → Fin d} {cG : Fin (p + q) → Fin d → ℤ × ℤ}
    (hgen : ∀ k, ρ (complexGen p q k) = monoMat (σ k) fun r ↦ gCast (cG k r))
    {t : ComplexCl p q} (ht : ρ t = matE 0 0) (g val : ℤ × ℤ) {a b : Fin (p + q)} (hab : a < b)
    {i : Fin d}
    (hint : ∀ r : Fin d,
      gMul g (gMul (cG a r) (gMul (cG b (σ a r)) (gSingle 0 (σ b (σ a r))))) =
        gMul val (gSingle i r)) :
    ρ ((gCast g • complexBlade p q {a, b}) * t) =
      gCast val • (matE i 0 : Matrix (Fin d) (Fin d) ℂ) := by
  rw [complexBlade_pair hab, map_mul, map_smul, map_mul, hgen, hgen, ht, matE_eq_colMat,
    smul_mul_assoc, mul_assoc, monoMat_mul_colMat, monoMat_mul_colMat, smul_colMat,
    matE_eq_colMat, smul_colMat]
  refine colMat_ext fun r ↦ ?_
  rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, pi_single_eq_gauss 0,
    pi_single_eq_gauss i, ← gCast_mul, ← gCast_mul, ← gCast_mul, ← gCast_mul, hint r]

private lemma monoLift_smul_triple_T_col {p q d : ℕ} [NeZero d]
    (ρ : ComplexCl p q →ₐ[ℂ] Matrix (Fin d) (Fin d) ℂ)
    {σ : Fin (p + q) → Fin d → Fin d} {cG : Fin (p + q) → Fin d → ℤ × ℤ}
    (hgen : ∀ k, ρ (complexGen p q k) = monoMat (σ k) fun r ↦ gCast (cG k r))
    {t : ComplexCl p q} (ht : ρ t = matE 0 0) (g val : ℤ × ℤ) {a b m : Fin (p + q)}
    (hab : a < b) (hbm : b < m) {i : Fin d}
    (hint : ∀ r : Fin d,
      gMul g (gMul (cG a r) (gMul (cG b (σ a r)) (gMul (cG m (σ b (σ a r)))
        (gSingle 0 (σ m (σ b (σ a r))))))) = gMul val (gSingle i r)) :
    ρ ((gCast g • complexBlade p q {a, b, m}) * t) =
      gCast val • (matE i 0 : Matrix (Fin d) (Fin d) ℂ) := by
  rw [complexBlade_triple hab hbm, map_mul, map_smul, map_mul, map_mul, hgen, hgen, hgen, ht,
    matE_eq_colMat, smul_mul_assoc, mul_assoc, mul_assoc, monoMat_mul_colMat, monoMat_mul_colMat,
    monoMat_mul_colMat, smul_colMat, matE_eq_colMat, smul_colMat]
  refine colMat_ext fun r ↦ ?_
  rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, pi_single_eq_gauss 0,
    pi_single_eq_gauss i, ← gCast_mul, ← gCast_mul, ← gCast_mul, ← gCast_mul, ← gCast_mul,
    hint r]

private lemma blockDiag_monoMat4 (σ₁ σ₂ : Fin 4 → Fin 4) (c₁ c₂ : Fin 4 → ℂ) :
    blockDiagAlgHom ℂ 4 (monoMat σ₁ c₁, monoMat σ₂ c₂) =
      c₁ 0 • (matE 0 (Fin.castAdd 4 (σ₁ 0)) : Matrix (Fin 8) (Fin 8) ℂ) +
        c₁ 1 • matE 1 (Fin.castAdd 4 (σ₁ 1)) +
        c₁ 2 • matE 2 (Fin.castAdd 4 (σ₁ 2)) +
        c₁ 3 • matE 3 (Fin.castAdd 4 (σ₁ 3)) +
        c₂ 0 • matE 4 (Fin.natAdd 4 (σ₂ 0)) +
        c₂ 1 • matE 5 (Fin.natAdd 4 (σ₂ 1)) +
        c₂ 2 • matE 6 (Fin.natAdd 4 (σ₂ 2)) +
        c₂ 3 • matE 7 (Fin.natAdd 4 (σ₂ 3)) := by
  rw [blockDiagAlgHom_monoMat, monoMat_eq_sum_matE, Fin.sum_univ_eight]
  simp [Fin.isValue, add_assoc]

private lemma odd5_blockDiag_diag (a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : ℂ) :
    blockDiagAlgHom ℂ 4
        (monoMat ![0, 1, 2, 3] ![a₀, a₁, a₂, a₃],
         monoMat ![0, 1, 2, 3] ![b₀, b₁, b₂, b₃]) =
      a₀ • (matE 0 0 : Matrix (Fin 8) (Fin 8) ℂ) + a₁ • matE 1 1 +
        a₂ • matE 2 2 + a₃ • matE 3 3 + b₀ • matE 4 4 +
        b₁ • matE 5 5 + b₂ • matE 6 6 + b₃ • matE 7 7 := by
  rw [blockDiag_monoMat4]; simp [Fin.castAdd, Fin.natAdd]

private lemma odd5_blockDiag_swap12 (a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : ℂ) :
    blockDiagAlgHom ℂ 4
        (monoMat ![1, 0, 3, 2] ![a₀, a₁, a₂, a₃],
         monoMat ![1, 0, 3, 2] ![b₀, b₁, b₂, b₃]) =
      a₀ • (matE 0 1 : Matrix (Fin 8) (Fin 8) ℂ) + a₁ • matE 1 0 +
        a₂ • matE 2 3 + a₃ • matE 3 2 + b₀ • matE 4 5 +
        b₁ • matE 5 4 + b₂ • matE 6 7 + b₃ • matE 7 6 := by
  rw [blockDiag_monoMat4]; simp [Fin.castAdd, Fin.natAdd]

private lemma odd5_blockDiag_swap13 (a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : ℂ) :
    blockDiagAlgHom ℂ 4
        (monoMat ![2, 3, 0, 1] ![a₀, a₁, a₂, a₃],
         monoMat ![2, 3, 0, 1] ![b₀, b₁, b₂, b₃]) =
      a₀ • (matE 0 2 : Matrix (Fin 8) (Fin 8) ℂ) + a₁ • matE 1 3 +
        a₂ • matE 2 0 + a₃ • matE 3 1 + b₀ • matE 4 6 +
        b₁ • matE 5 7 + b₂ • matE 6 4 + b₃ • matE 7 5 := by
  rw [blockDiag_monoMat4]; simp [Fin.castAdd, Fin.natAdd]

private lemma mem_corner_single_of_map {A D : Type*} [Ring A] [Ring D] {d : ℕ} (j : Fin d)
    (ρ : A ≃+* Matrix (Fin d) (Fin d) D × Matrix (Fin d) (Fin d) D) {T : A}
    (he : IsIdempotentElem T) (hT : ρ T = (matE j j, matE j j)) (x : he.Corner) :
    (ρ x.1).1 ∈ Subsemigroup.corner (Matrix.single j j (1 : D)) ∧
      (ρ x.1).2 ∈ Subsemigroup.corner (Matrix.single j j (1 : D)) := by
  obtain ⟨hl, hr⟩ := (Subsemigroup.mem_corner_iff he).mp x.2
  have hl' := congrArg ρ hl; have hr' := congrArg ρ hr; rw [map_mul, hT] at hl' hr'
  rw [Subsemigroup.mem_corner_iff (Matrix.isIdempotentElem_single_one j),
    Subsemigroup.mem_corner_iff (Matrix.isIdempotentElem_single_one j), ← matE_def]
  exact ⟨⟨congrArg Prod.fst hl', congrArg Prod.fst hr'⟩,
    ⟨congrArg Prod.snd hl', congrArg Prod.snd hr'⟩⟩

private lemma corner_single_mul_apply {D : Type*} [Ring D] {d : ℕ} (j : Fin d)
    {M : Matrix (Fin d) (Fin d) D} (hm : M ∈ Subsemigroup.corner (Matrix.single j j (1 : D)))
    (N : Matrix (Fin d) (Fin d) D) : (M * N) j j = M j j * N j j := by
  rw [← Matrix.single_apply_eq_of_mem_corner hm, Matrix.mul_apply, Finset.sum_eq_single j]
  · intro k _ hkj; simp [Ne.symm hkj]
  · intro hj; exact absurd (Finset.mem_univ j) hj

private def cornerRingEquivOfMapProdDiagMatE {A D : Type*} [Ring A] [Ring D] {d : ℕ} (j : Fin d)
    (ρ : A ≃+* Matrix (Fin d) (Fin d) D × Matrix (Fin d) (Fin d) D) {T : A}
    (he : IsIdempotentElem T) (hT : ρ T = (matE j j, matE j j)) :
    he.Corner ≃+* D × D where
  toFun x := ((ρ x.1).1 j j, (ρ x.1).2 j j)
  invFun a := ⟨ρ.symm (Matrix.single j j a.1, Matrix.single j j a.2), by
    rw [Subsemigroup.mem_corner_iff he]
    constructor <;>
    · apply ρ.injective; rw [map_mul, ρ.apply_symm_apply, hT]
      ext <;> simp [matE_def, Matrix.single_mul_single_same]⟩
  left_inv x := Subtype.ext <| by
    apply ρ.injective; rw [ρ.apply_symm_apply]
    have ⟨hm1, hm2⟩ := mem_corner_single_of_map j ρ he hT x
    exact Prod.ext (Matrix.single_apply_eq_of_mem_corner hm1)
      (Matrix.single_apply_eq_of_mem_corner hm2)
  right_inv a := by simp
  map_mul' x y := by
    have ⟨hm1, hm2⟩ := mem_corner_single_of_map j ρ he hT x
    exact Prod.ext
      (by change (ρ (x.1 * y.1)).1 j j = _
          rw [map_mul, Prod.fst_mul, corner_single_mul_apply j hm1]; rfl)
      (by change (ρ (x.1 * y.1)).2 j j = _
          rw [map_mul, Prod.snd_mul, corner_single_mul_apply j hm2]; rfl)
  map_add' x y := Prod.ext
    (by change (ρ (x.1 + y.1)).1 j j = _; rw [map_add, Prod.fst_add, Matrix.add_apply]; rfl)
    (by change (ρ (x.1 + y.1)).2 j j = _; rw [map_add, Prod.snd_add, Matrix.add_apply]; rfl)

private lemma odd_polarize_normSq (u w : ℂ) :
    (Complex.normSq (u + Complex.I * w) : ℂ) + (Complex.normSq (u - Complex.I * w) : ℂ) =
      2 * ((Complex.normSq u : ℂ) + (Complex.normSq w : ℂ)) := by
  have hc : ∀ z : ℂ, (Complex.normSq z : ℂ) = star z * z := fun z ↦ by
    rw [Complex.star_def, mul_comm, Complex.mul_conj]
  rw [hc, hc, hc, hc]; simp only [star_add, star_sub, star_mul, Complex.star_def, Complex.conj_I]
  ring_nf; rw [Complex.I_sq]; ring

/-! ### Shared private machinery for $n = 5$ complex two-block representations -/

private def oddSigma5 : Fin 5 → Fin 4 → Fin 4 :=
  ![![0, 1, 2, 3], ![1, 0, 3, 2], ![1, 0, 3, 2], ![2, 3, 0, 1], ![2, 3, 0, 1]]

private lemma oddSigma5_inv : ∀ i : Fin 5, ∀ r : Fin 4, oddSigma5 i (oddSigma5 i r) = r := by
  decide

private lemma oddSigma5_comm :
    ∀ i j : Fin 5, ∀ r : Fin 4, oddSigma5 j (oddSigma5 i r) = oddSigma5 i (oddSigma5 j r) := by
  decide

private def odd5E {p q : ℕ} (hpq : p + q = 5) (k : Fin 5) : Fin (p + q) := Fin.cast hpq.symm k

private lemma odd5E_cast {p q : ℕ} (hpq : p + q = 5) (k : Fin 5) :
    Fin.cast hpq (odd5E hpq k) = k := by simp [odd5E]

private lemma odd5E_lt {p q : ℕ} (hpq : p + q = 5) {a b : Fin 5} (hab : a < b) :
    odd5E hpq a < odd5E hpq b := by rw [Fin.lt_def]; exact hab

private lemma odd5E_ne {p q : ℕ} (hpq : p + q = 5) {a b : Fin 5} (hab : a ≠ b) :
    odd5E hpq a ≠ odd5E hpq b :=
  fun h ↦ hab ((odd5E_cast hpq a).symm.trans ((congrArg (Fin.cast hpq) h).trans
    (odd5E_cast hpq b)))

private structure OddComplex4Spec (p q : ℕ) where
  hpq : p + q = 5
  w : Fin 5 → ℤ
  hw : ∀ i : Fin 5, TauCeti.realCliffordWeight p q (odd5E hpq i) = (w i : ℝ)
  hw12 : w 1 * w 2 = 1
  cG : Bool → Fin 5 → Fin 4 → ℤ × ℤ
  hsq : ∀ b i r, gMul (cG b i r) (cG b i (oddSigma5 i r)) = (w i, 0)
  hanti : ∀ b i j, i ≠ j → ∀ r,
    gAdd (gMul (cG b i r) (cG b j (oddSigma5 i r)))
      (gMul (cG b j r) (cG b i (oddSigma5 j r))) = (0, 0)
  hadj : ∀ b i r, gConj (cG b i (oddSigma5 i r)) = gMul (w i, 0) (cG b i r)
  z₀G : ℤ × ℤ
  hz₀ : gMul (gMul z₀G z₀G) (w 0, 0) = (1, 0)
  a₂G : ℤ × ℤ
  a₄G : ℤ × ℤ
  a₅G : ℤ × ℤ
  a₆G : ℤ × ℤ
  a₇G : ℤ × ℤ
  d₁ : ℤ
  d₂ : ℤ
  d₃ : ℤ
  hd₁ : d₁ = 1 ∨ d₁ = -1
  hd₂ : d₂ = 1 ∨ d₂ = -1
  hd₃ : d₃ = 1 ∨ d₃ = -1
  hT0 : ∀ b, gMul (gAdd (1, 0) (gMul z₀G (cG b 0 0)))
      (gAdd (1, 0) (gMul (0, 1) (gMul (cG b 1 0) (cG b 2 (oddSigma5 1 0))))) = (4, 0)
  hTne : ∀ b, ∀ r : Fin 4, r ≠ 0 →
    gMul (gAdd (1, 0) (gMul z₀G (cG b 0 r)))
      (gAdd (1, 0) (gMul (0, 1) (gMul (cG b 1 r) (cG b 2 (oddSigma5 1 r))))) = (0, 0)
  hc : ∀ b r, gMul (cG b 3 r) (gMul (cG b 4 (oddSigma5 3 r))
      (gSingle 0 (oddSigma5 4 (oddSigma5 3 r)))) =
    gMul (if b then (0, -1) else (0, 1)) (gSingle 0 r)
  hb₂ : ∀ b r, gMul a₂G (gMul (cG b 1 r) (gSingle 0 (oddSigma5 1 r))) =
    gMul (if b then (d₁, 0) else (1, 0)) (gSingle 1 r)
  hb₃ : ∀ b r, gMul a₂G (gMul (cG b 1 r) (gMul (cG b 3 (oddSigma5 1 r))
      (gMul (cG b 4 (oddSigma5 3 (oddSigma5 1 r)))
        (gSingle 0 (oddSigma5 4 (oddSigma5 3 (oddSigma5 1 r))))))) =
    gMul (if b then (0, -d₁) else (0, 1)) (gSingle 1 r)
  hb₄ : ∀ b r, gMul a₄G (gMul (cG b 3 r) (gSingle 0 (oddSigma5 3 r))) =
    gMul (if b then (d₂, 0) else (1, 0)) (gSingle 2 r)
  hb₅ : ∀ b r, gMul a₅G (gMul (cG b 4 r) (gSingle 0 (oddSigma5 4 r))) =
    gMul (if b then (0, d₂) else (0, -1)) (gSingle 2 r)
  hb₆ : ∀ b r, gMul a₆G (gMul (cG b 1 r) (gMul (cG b 3 (oddSigma5 1 r))
      (gSingle 0 (oddSigma5 3 (oddSigma5 1 r))))) =
    gMul (if b then (d₃, 0) else (1, 0)) (gSingle 3 r)
  hb₇ : ∀ b r, gMul a₇G (gMul (cG b 1 r) (gMul (cG b 4 (oddSigma5 1 r))
      (gSingle 0 (oddSigma5 4 (oddSigma5 1 r))))) =
    gMul (if b then (0, d₃) else (0, -1)) (gSingle 3 r)

private noncomputable def oddP {p q : ℕ} (S : OddComplex4Spec p q) :
    (Fin 2 → Bool) → ComplexCl p q :=
  involutionCube ![gCast S.z₀G • complexGen p q (odd5E S.hpq 0),
    Complex.I • complexBlade p q {odd5E S.hpq 1, odd5E S.hpq 2}]

private noncomputable def oddT {p q : ℕ} (S : OddComplex4Spec p q) : ComplexCl p q :=
  oddP S ![true, true]

private noncomputable def oddC {p q : ℕ} (S : OddComplex4Spec p q) : ComplexCl p q :=
  oddT S * complexBlade p q {odd5E S.hpq 3, odd5E S.hpq 4} * oddT S

private noncomputable def oddT₁ {p q : ℕ} (S : OddComplex4Spec p q) : ComplexCl p q :=
  (2⁻¹ : ℂ) • (oddT S - Complex.I • oddC S)

private noncomputable def oddT₂ {p q : ℕ} (S : OddComplex4Spec p q) : ComplexCl p q :=
  (2⁻¹ : ℂ) • (oddT S + Complex.I • oddC S)

private noncomputable def oddB {p q : ℕ} (S : OddComplex4Spec p q) : Fin 8 → ComplexCl p q :=
  ![oddT S, complexBlade p q {odd5E S.hpq 3, odd5E S.hpq 4} * oddT S,
    (gCast S.a₂G • complexGen p q (odd5E S.hpq 1)) * oddT S,
    (gCast S.a₂G • complexBlade p q {odd5E S.hpq 1, odd5E S.hpq 3, odd5E S.hpq 4}) * oddT S,
    (gCast S.a₄G • complexGen p q (odd5E S.hpq 3)) * oddT S,
    (gCast S.a₅G • complexGen p q (odd5E S.hpq 4)) * oddT S,
    (gCast S.a₆G • complexBlade p q {odd5E S.hpq 1, odd5E S.hpq 3}) * oddT S,
    (gCast S.a₇G • complexBlade p q {odd5E S.hpq 1, odd5E S.hpq 4}) * oddT S]

private lemma odd_completeOrthogonalIdempotents {p q : ℕ} (S : OddComplex4Spec p q) :
    CompleteOrthogonalIdempotents (oddP S) := by
  have h12 : odd5E S.hpq 1 < odd5E S.hpq 2 := odd5E_lt S.hpq (by decide)
  have hcast : ∀ k : Fin 5, ((S.w k : ℝ) : ℂ) = gCast (S.w k, 0) := fun k ↦ by
    apply Complex.ext <;> simp [gCast]
  have hu0 : (gCast S.z₀G • complexGen p q (odd5E S.hpq 0)) *
      (gCast S.z₀G • complexGen p q (odd5E S.hpq 0)) = 1 := by
    rw [smul_mul_smul_comm, complexGen_mul_self, S.hw 0, Algebra.smul_def, ← map_mul,
      hcast 0, ← gCast_mul, ← gCast_mul, S.hz₀, gCast_one, map_one]
  have hu1 : (Complex.I • complexBlade p q {odd5E S.hpq 1, odd5E S.hpq 2}) *
      (Complex.I • complexBlade p q {odd5E S.hpq 1, odd5E S.hpq 2}) = 1 := by
    rw [complexBlade_pair h12, smul_mul_smul_comm, Complex.I_mul_I, neg_one_smul]
    have hanti := complexGen_mul_complexGen_of_ne h12.ne'
    have hsq12 : (complexGen p q (odd5E S.hpq 1) * complexGen p q (odd5E S.hpq 2)) *
        (complexGen p q (odd5E S.hpq 1) * complexGen p q (odd5E S.hpq 2)) =
        -(algebraMap ℂ (ComplexCl p q) ((S.w 1 : ℂ) * (S.w 2 : ℂ))) := by
      calc (complexGen p q (odd5E S.hpq 1) * complexGen p q (odd5E S.hpq 2)) *
            (complexGen p q (odd5E S.hpq 1) * complexGen p q (odd5E S.hpq 2))
          = complexGen p q (odd5E S.hpq 1) *
              (complexGen p q (odd5E S.hpq 2) * complexGen p q (odd5E S.hpq 1)) *
              complexGen p q (odd5E S.hpq 2) := by
            simp only [mul_assoc]
        _ = -(complexGen p q (odd5E S.hpq 1) * complexGen p q (odd5E S.hpq 1) *
              (complexGen p q (odd5E S.hpq 2) * complexGen p q (odd5E S.hpq 2))) := by
            rw [hanti, mul_neg, neg_mul]; simp only [mul_assoc]
        _ = _ := by
            rw [complexGen_mul_self, complexGen_mul_self, S.hw 1, S.hw 2, ← map_mul]
            simp
    rw [hsq12, neg_neg, ← Int.cast_mul, S.hw12, Int.cast_one, map_one]
  have hcomm : Commute (gCast S.z₀G • complexGen p q (odd5E S.hpq 0))
      (Complex.I • complexBlade p q {odd5E S.hpq 1, odd5E S.hpq 2}) := by
    have h01 := complexGen_mul_complexGen_of_ne (odd5E_ne S.hpq (by decide : (0 : Fin 5) ≠ 1))
    have h02 := complexGen_mul_complexGen_of_ne (odd5E_ne S.hpq (by decide : (0 : Fin 5) ≠ 2))
    rw [Commute, SemiconjBy, complexBlade_pair h12, smul_mul_smul_comm, smul_mul_smul_comm,
      mul_comm (gCast S.z₀G)]
    congr 1
    calc complexGen p q (odd5E S.hpq 0) *
          (complexGen p q (odd5E S.hpq 1) * complexGen p q (odd5E S.hpq 2))
        = -(complexGen p q (odd5E S.hpq 1) *
            (complexGen p q (odd5E S.hpq 0) * complexGen p q (odd5E S.hpq 2))) := by
          rw [← mul_assoc, h01, neg_mul, mul_assoc]
      _ = complexGen p q (odd5E S.hpq 1) * complexGen p q (odd5E S.hpq 2) *
            complexGen p q (odd5E S.hpq 0) := by rw [h02, mul_neg, neg_neg, mul_assoc]
  exact completeOrthogonalIdempotents_two hu0 hu1 hcomm

private noncomputable def oddLift {p q : ℕ} (S : OddComplex4Spec p q) (b : Bool) :
    ComplexCl p q →ₐ[ℂ] Matrix (Fin 4) (Fin 4) ℂ :=
  monoGenLiftComplex (fun i ↦ oddSigma5 (Fin.cast S.hpq i))
    (fun i r ↦ gCast (S.cG b (Fin.cast S.hpq i) r))
    (fun i r ↦ oddSigma5_inv (Fin.cast S.hpq i) r)
    (fun i r ↦ by
      rw [← gCast_mul, S.hsq b (Fin.cast S.hpq i) r, gCast_int, ← Complex.ofReal_intCast,
        ← S.hw (Fin.cast S.hpq i), odd5E, Fin.cast_cast, Fin.cast_eq_self])
    (fun i j _ r ↦ oddSigma5_comm (Fin.cast S.hpq i) (Fin.cast S.hpq j) r)
    (fun i j hij r ↦ by
      rw [← gCast_mul, ← gCast_mul, ← gCast_add,
        S.hanti b _ _ (mt (Fin.cast_injective S.hpq).eq_iff.mp hij) r, gCast_int, Int.cast_zero])

private lemma oddLift_gen {p q : ℕ} (S : OddComplex4Spec p q) (b : Bool) (i : Fin (p + q)) :
    oddLift S b (complexGen p q i) =
      monoMat (oddSigma5 (Fin.cast S.hpq i)) fun r ↦ gCast (S.cG b (Fin.cast S.hpq i) r) :=
  monoGenLiftComplex_gen _ _ _ _ _ _ i

private lemma oddLift_gen_odd5E {p q : ℕ} (S : OddComplex4Spec p q) (b : Bool) (k : Fin 5) :
    oddLift S b (complexGen p q (odd5E S.hpq k)) =
      monoMat (oddSigma5 k) fun r ↦ gCast (S.cG b k r) := by
  rw [oddLift_gen, odd5E_cast]

private lemma oddLift_adj {p q : ℕ} (S : OddComplex4Spec p q) (b : Bool) (i : Fin (p + q)) :
    (oddLift S b (complexGen p q i))ᴴ =
      (TauCeti.realCliffordWeight p q i : ℂ) • oddLift S b (complexGen p q i) :=
  monoGenLiftComplex_adj _ _ _ _ _ _ (fun j r ↦ by
    rw [← gCast_conj, S.hadj b (Fin.cast S.hpq j) r, gCast_mul, gCast_int,
      ← Complex.ofReal_intCast, ← S.hw (Fin.cast S.hpq j), odd5E, Fin.cast_cast, Fin.cast_eq_self,
      smul_eq_mul]) i

private lemma odd_T_lifts {p q : ℕ} (S : OddComplex4Spec p q) (b : Bool) :
    oddLift S b (oddT S) = matE 0 0 := by
  rw [oddT, oddP, involutionCube_two_eq, involutionFactor_true, involutionFactor_true,
    complexBlade_pair (odd5E_lt S.hpq (by decide : (1 : Fin 5) < 2))]
  simp_rw [invOf_two_complexCl, ← Algebra.smul_def]
  rw [map_mul, map_smul, map_smul, map_add, map_add, map_one, map_smul, map_smul, map_mul,
    oddLift_gen_odd5E S b 0, oddLift_gen_odd5E S b 1, oddLift_gen_odd5E S b 2, ← gCast_I]
  exact monoMat_diag_half_mul2 S.z₀G (0, 1) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun r ↦ by fin_cases r <;> decide) (fun r ↦ by fin_cases r <;> decide)
    (S.hT0 b) (S.hTne b)

private lemma odd_e34T_lifts {p q : ℕ} (S : OddComplex4Spec p q) (b : Bool) :
    oddLift S b (complexBlade p q {odd5E S.hpq 3, odd5E S.hpq 4} * oddT S) =
      (if b then -Complex.I else Complex.I) • matE 0 0 := by
  have h := monoLift_smul_pair_T_col (oddLift S b) (oddLift_gen S b) (odd_T_lifts S b) (1, 0)
    (if b then (0, -1) else (0, 1)) (odd5E_lt S.hpq (by decide : (3 : Fin 5) < 4)) (i := 0)
    (fun r ↦ by rw [gMul_one_left]; simpa only [odd5E_cast] using S.hc b r)
  rw [gCast_one, one_smul] at h
  cases b <;> simpa [gCast_I, gCast_neg_I] using h

private lemma odd_c_lifts {p q : ℕ} (S : OddComplex4Spec p q) (b : Bool) :
    oddLift S b (oddC S) = (if b then -Complex.I else Complex.I) • matE 0 0 := by
  rw [oddC, mul_assoc, map_mul, odd_T_lifts, odd_e34T_lifts, mul_smul_comm,
    (isIdempotentElem_matE (0 : Fin 4)).eq]

private lemma odd_sub_lifts {p q : ℕ} (S : OddComplex4Spec p q) :
    (oddLift S false (oddT₁ S) = matE 0 0 ∧ oddLift S true (oddT₁ S) = 0) ∧
      (oddLift S false (oddT₂ S) = 0 ∧ oddLift S true (oddT₂ S) = matE 0 0) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [oddT₁, map_smul, map_sub, map_smul, odd_T_lifts, odd_c_lifts]
    simp only [Bool.false_eq_true, ↓reduceIte, smul_smul, Complex.I_mul_I, neg_one_smul,
      sub_neg_eq_add]
    rw [← two_smul ℂ, smul_smul]; norm_num
  · rw [oddT₁, map_smul, map_sub, map_smul, odd_T_lifts, odd_c_lifts]
    simp only [↓reduceIte, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul, sub_self,
      smul_zero]
  · rw [oddT₂, map_smul, map_add, map_smul, odd_T_lifts, odd_c_lifts]
    simp only [Bool.false_eq_true, ↓reduceIte, smul_smul, Complex.I_mul_I, neg_one_smul,
      add_neg_cancel, smul_zero]
  · rw [oddT₂, map_smul, map_add, map_smul, odd_T_lifts, odd_c_lifts]
    simp only [↓reduceIte, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
    rw [← two_smul ℂ, smul_smul]; norm_num

private lemma odd_B_lifts {p q : ℕ} (S : OddComplex4Spec p q) :
    (oddLift S false (oddB S 0) = matE 0 0 ∧ oddLift S true (oddB S 0) = matE 0 0) ∧
      (oddLift S false (oddB S 1) = Complex.I • matE 0 0 ∧
        oddLift S true (oddB S 1) = (-Complex.I) • matE 0 0) ∧
      (oddLift S false (oddB S 2) = matE 1 0 ∧
        oddLift S true (oddB S 2) = (S.d₁ : ℂ) • matE 1 0) ∧
      (oddLift S false (oddB S 3) = Complex.I • matE 1 0 ∧
        oddLift S true (oddB S 3) = (-(S.d₁ : ℂ) * Complex.I) • matE 1 0) ∧
      (oddLift S false (oddB S 4) = matE 2 0 ∧
        oddLift S true (oddB S 4) = (S.d₂ : ℂ) • matE 2 0) ∧
      (oddLift S false (oddB S 5) = (-Complex.I) • matE 2 0 ∧
        oddLift S true (oddB S 5) = ((S.d₂ : ℂ) * Complex.I) • matE 2 0) ∧
      (oddLift S false (oddB S 6) = matE 3 0 ∧
        oddLift S true (oddB S 6) = (S.d₃ : ℂ) • matE 3 0) ∧
      (oddLift S false (oddB S 7) = (-Complex.I) • matE 3 0 ∧
        oddLift S true (oddB S 7) = ((S.d₃ : ℂ) * Complex.I) • matE 3 0) := by
  have hg := oddLift_gen S
  have h01 : odd5E S.hpq 1 < odd5E S.hpq 3 := odd5E_lt S.hpq (by decide)
  have h14 : odd5E S.hpq 1 < odd5E S.hpq 4 := odd5E_lt S.hpq (by decide)
  have h34 : odd5E S.hpq 3 < odd5E S.hpq 4 := odd5E_lt S.hpq (by decide)
  have hc0 : ∀ n : ℤ, gCast (0, n) = (n : ℂ) * Complex.I := fun n ↦ by
    apply Complex.ext <;> simp [gCast]
  refine ⟨⟨odd_T_lifts S false, odd_T_lifts S true⟩,
    ⟨by dsimp [oddB]; simpa only [Bool.false_eq_true, ↓reduceIte] using odd_e34T_lifts S false,
     by dsimp [oddB]; simpa only [↓reduceIte] using odd_e34T_lifts S true⟩,
    ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · simpa [oddB, gCast_one] using monoLift_smul_gen_T_col (oddLift S false) (hg false)
      (odd_T_lifts S false) S.a₂G (1, 0) (k := odd5E S.hpq 1) (i := 1)
      (fun r ↦ by simpa [odd5E_cast] using S.hb₂ false r)
  · simpa [oddB, gCast_int] using monoLift_smul_gen_T_col (oddLift S true) (hg true)
      (odd_T_lifts S true) S.a₂G (S.d₁, 0) (k := odd5E S.hpq 1) (i := 1)
      (fun r ↦ by simpa [odd5E_cast] using S.hb₂ true r)
  · simpa [oddB, gCast_I] using monoLift_smul_triple_T_col (oddLift S false) (hg false)
      (odd_T_lifts S false) S.a₂G (0, 1) h01 h34 (i := 1)
      (fun r ↦ by simpa [odd5E_cast] using S.hb₃ false r)
  · simpa [oddB, hc0] using monoLift_smul_triple_T_col (oddLift S true) (hg true)
      (odd_T_lifts S true) S.a₂G (0, -S.d₁) h01 h34 (i := 1)
      (fun r ↦ by simpa [odd5E_cast] using S.hb₃ true r)
  · simpa [oddB, gCast_one] using monoLift_smul_gen_T_col (oddLift S false) (hg false)
      (odd_T_lifts S false) S.a₄G (1, 0) (k := odd5E S.hpq 3) (i := 2)
      (fun r ↦ by simpa [odd5E_cast] using S.hb₄ false r)
  · simpa [oddB, gCast_int] using monoLift_smul_gen_T_col (oddLift S true) (hg true)
      (odd_T_lifts S true) S.a₄G (S.d₂, 0) (k := odd5E S.hpq 3) (i := 2)
      (fun r ↦ by simpa [odd5E_cast] using S.hb₄ true r)
  · simpa [oddB, gCast_neg_I] using monoLift_smul_gen_T_col (oddLift S false) (hg false)
      (odd_T_lifts S false) S.a₅G (0, -1) (k := odd5E S.hpq 4) (i := 2)
      (fun r ↦ by simpa [odd5E_cast] using S.hb₅ false r)
  · simpa [oddB, hc0] using monoLift_smul_gen_T_col (oddLift S true) (hg true)
      (odd_T_lifts S true) S.a₅G (0, S.d₂) (k := odd5E S.hpq 4) (i := 2)
      (fun r ↦ by simpa [odd5E_cast] using S.hb₅ true r)
  · simpa [oddB, gCast_one] using monoLift_smul_pair_T_col (oddLift S false) (hg false)
      (odd_T_lifts S false) S.a₆G (1, 0) h01 (i := 3)
      (fun r ↦ by simpa [odd5E_cast] using S.hb₆ false r)
  · simpa [oddB, gCast_int] using monoLift_smul_pair_T_col (oddLift S true) (hg true)
      (odd_T_lifts S true) S.a₆G (S.d₃, 0) h01 (i := 3)
      (fun r ↦ by simpa [odd5E_cast] using S.hb₆ true r)
  · simpa [oddB, gCast_neg_I] using monoLift_smul_pair_T_col (oddLift S false) (hg false)
      (odd_T_lifts S false) S.a₇G (0, -1) h14 (i := 3)
      (fun r ↦ by simpa [odd5E_cast] using S.hb₇ false r)
  · simpa [oddB, hc0] using monoLift_smul_pair_T_col (oddLift S true) (hg true)
      (odd_T_lifts S true) S.a₇G (0, S.d₃) h14 (i := 3)
      (fun r ↦ by simpa [odd5E_cast] using S.hb₇ true r)

private noncomputable def oddAlgEquiv {p q : ℕ} (S : OddComplex4Spec p q) :
    ComplexCl p q ≃ₐ[ℂ] Matrix (Fin 4) (Fin 4) ℂ × Matrix (Fin 4) (Fin 4) ℂ :=
  have hsub := odd_sub_lifts S
  have hB := odd_B_lifts S
  have hswap1 : ∀ x : ComplexCl p q,
      oddLift S false (x * oddT₁ S) = oddLift S false (x * oddT S) := fun x ↦ by
    rw [map_mul, map_mul, hsub.1.1, odd_T_lifts]
  have hswap2 : ∀ x : ComplexCl p q,
      oddLift S true (x * oddT₂ S) = oddLift S true (x * oddT S) := fun x ↦ by
    rw [map_mul, map_mul, hsub.2.2, odd_T_lifts]
  have hd12 : (S.d₁ : ℂ) * (S.d₁ : ℂ) = 1 := by rcases S.hd₁ with h | h <;> simp [h]
  have hd22 : (S.d₂ : ℂ) * (S.d₂ : ℂ) = 1 := by rcases S.hd₂ with h | h <;> simp [h]
  have hd32 : (S.d₃ : ℂ) * (S.d₃ : ℂ) = 1 := by rcases S.hd₃ with h | h <;> simp [h]
  complexClProdAlgEquivOfColSpan 0 (oddLift S false) (oddLift S true) (by rw [S.hpq]; norm_num)
    (oddLift_adj S false) (oddLift_adj S true)
    (colSpan_prod_of_basis_complex 0 (oddLift S false) (oddLift S true)
      ![oddT₁ S, (gCast S.a₂G • complexGen p q (odd5E S.hpq 1)) * oddT₁ S,
        (gCast S.a₄G • complexGen p q (odd5E S.hpq 3)) * oddT₁ S,
        (gCast S.a₆G • complexBlade p q {odd5E S.hpq 1, odd5E S.hpq 3}) * oddT₁ S]
      ![oddT₂ S, (S.d₁ : ℂ) • ((gCast S.a₂G • complexGen p q (odd5E S.hpq 1)) * oddT₂ S),
        (S.d₂ : ℂ) • ((gCast S.a₄G • complexGen p q (odd5E S.hpq 3)) * oddT₂ S),
        (S.d₃ : ℂ) • ((gCast S.a₆G • complexBlade p q {odd5E S.hpq 1, odd5E S.hpq 3}) * oddT₂ S)]
      (fun i ↦ by
        fin_cases i
        · exact ⟨hsub.1.1.trans (matE_eq_colMat 0 0), hsub.1.2⟩
        · exact ⟨(hswap1 _).trans (hB.2.2.1.1.trans (matE_eq_colMat 1 0)),
            by dsimp; rw [map_mul, hsub.1.2, mul_zero]⟩
        · exact ⟨(hswap1 _).trans (hB.2.2.2.2.1.1.trans (matE_eq_colMat 2 0)),
            by dsimp; rw [map_mul, hsub.1.2, mul_zero]⟩
        · exact ⟨(hswap1 _).trans (hB.2.2.2.2.2.2.1.1.trans (matE_eq_colMat 3 0)),
            by dsimp; rw [map_mul, hsub.1.2, mul_zero]⟩)
      (fun i ↦ by
        fin_cases i
        · exact ⟨hsub.2.1, hsub.2.2.trans (matE_eq_colMat 0 0)⟩
        · exact ⟨by dsimp; rw [map_smul, map_mul, hsub.2.1, mul_zero, smul_zero],
            by dsimp; rw [map_smul, hswap2 _]
               change (S.d₁ : ℂ) • oddLift S true (oddB S 2) = colMat 0 (Pi.single 1 1)
               rw [hB.2.2.1.2, smul_smul, hd12, one_smul, matE_eq_colMat]⟩
        · exact ⟨by dsimp; rw [map_smul, map_mul, hsub.2.1, mul_zero, smul_zero],
            by dsimp; rw [map_smul, hswap2 _]
               change (S.d₂ : ℂ) • oddLift S true (oddB S 4) = colMat 0 (Pi.single 2 1)
               rw [hB.2.2.2.2.1.2, smul_smul, hd22, one_smul, matE_eq_colMat]⟩
        · exact ⟨by dsimp; rw [map_smul, map_mul, hsub.2.1, mul_zero, smul_zero],
            by dsimp; rw [map_smul, hswap2 _]
               change (S.d₃ : ℂ) • oddLift S true (oddB S 6) = colMat 0 (Pi.single 3 1)
               rw [hB.2.2.2.2.2.2.1.2, smul_smul, hd32, one_smul, matE_eq_colMat]⟩))

private lemma oddAlgEquiv_apply {p q : ℕ} (S : OddComplex4Spec p q) (x : ComplexCl p q) :
    oddAlgEquiv S x = (oddLift S false x, oddLift S true x) :=
  complexClProdAlgEquivOfColSpan_apply 0 (oddLift S false) (oddLift S true) _ _ _ _ x

private lemma oddAlgEquiv_gen {p q : ℕ} (S : OddComplex4Spec p q) (i : Fin (p + q)) :
    oddAlgEquiv S (complexGen p q i) =
      (monoMat (oddSigma5 (Fin.cast S.hpq i)) (fun r ↦ gCast (S.cG false (Fin.cast S.hpq i) r)),
        monoMat (oddSigma5 (Fin.cast S.hpq i))
          (fun r ↦ gCast (S.cG true (Fin.cast S.hpq i) r))) := by
  rw [oddAlgEquiv_apply, oddLift_gen, oddLift_gen]

private lemma odd_subIdemp_summary {p q : ℕ} (S : OddComplex4Spec p q) :
    IsIdempotentElem (oddT S) ∧ IsIdempotentElem (oddT₁ S) ∧ IsIdempotentElem (oddT₂ S) ∧
      TauCeti.IsPrimitiveIdempotent (oddT₁ S) ∧ TauCeti.IsPrimitiveIdempotent (oddT₂ S) ∧
      oddAlgEquiv S (oddT S) = (matE 0 0, matE 0 0) ∧
      oddAlgEquiv S (oddT₁ S) = (matE 0 0, 0) ∧
      oddAlgEquiv S (oddT₂ S) = (0, matE 0 0) := by
  have hsub := odd_sub_lifts S
  have heT : oddAlgEquiv S (oddT S) = (matE 0 0, matE 0 0) := by
    rw [oddAlgEquiv_apply]; exact Prod.ext (odd_T_lifts S false) (odd_T_lifts S true)
  have heT₁ : oddAlgEquiv S (oddT₁ S) = (matE 0 0, 0) := by
    rw [oddAlgEquiv_apply]; exact Prod.ext hsub.1.1 hsub.1.2
  have heT₂ : oddAlgEquiv S (oddT₂ S) = (0, matE 0 0) := by
    rw [oddAlgEquiv_apply]; exact Prod.ext hsub.2.1 hsub.2.2
  exact ⟨(oddAlgEquiv S).injective <| by
      rw [map_mul, heT, Prod.mk_mul_mk, (isIdempotentElem_matE (0 : Fin 4)).eq],
    (oddAlgEquiv S).injective <| by
      rw [map_mul, heT₁, Prod.mk_mul_mk, (isIdempotentElem_matE (0 : Fin 4)).eq, mul_zero],
    (oddAlgEquiv S).injective <| by
      rw [map_mul, heT₂, Prod.mk_mul_mk, (isIdempotentElem_matE (0 : Fin 4)).eq, mul_zero],
    isPrimitiveIdempotent_of_algEquiv_prod_matE 0 (oddAlgEquiv S) heT₁,
    isPrimitiveIdempotent_of_algEquiv_prod_matE_snd 0 (oddAlgEquiv S) heT₂,
    heT, heT₁, heT₂⟩

private lemma odd_corner_summary {p q : ℕ} (S : OddComplex4Spec p q) :
    oddT S * 1 * oddT S = oddT S ∧
      oddC S = complexBlade p q {odd5E S.hpq 3, odd5E S.hpq 4} * oddT S ∧
      blockDiagAlgHom ℂ 4 (oddAlgEquiv S (oddT S * 1 * oddT S)) =
        (matE 0 0 : Matrix (Fin 8) (Fin 8) ℂ) + matE 4 4 ∧
      blockDiagAlgHom ℂ 4 (oddAlgEquiv S (oddC S)) =
        Complex.I • (matE 0 0 : Matrix (Fin 8) (Fin 8) ℂ) - Complex.I • matE 4 4 := by
  have hsum := odd_subIdemp_summary S
  have h1 : oddT S * 1 * oddT S = oddT S := by rw [mul_one]; exact hsum.1.eq
  have hec : oddAlgEquiv S (oddC S) = (Complex.I • matE 0 0, (-Complex.I) • matE 0 0) := by
    rw [oddAlgEquiv_apply, odd_c_lifts, odd_c_lifts]; simp
  have hekc : oddAlgEquiv S (complexBlade p q {odd5E S.hpq 3, odd5E S.hpq 4} * oddT S) =
      (Complex.I • matE 0 0, (-Complex.I) • matE 0 0) := by
    rw [oddAlgEquiv_apply, odd_e34T_lifts, odd_e34T_lifts]; simp
  exact ⟨h1, (oddAlgEquiv S).injective (hec.trans hekc.symm),
    by rw [h1, hsum.2.2.2.2.2.1, matE_eq_colMat 0 0, blockDiagAlgHom_colMat_four]; simp,
    by rw [hec, matE_eq_colMat 0 0, smul_colMat, smul_colMat, blockDiagAlgHom_colMat_four]
       simp [sub_eq_add_neg]⟩

private lemma odd_spinor_prod_eq {p q : ℕ} (S : OddComplex4Spec p q) (s : Fin 8 → ℂ) :
    oddAlgEquiv S (∑ i : Fin 8, s i • oddB S i) =
      (colMat 0 ![s 0 + Complex.I * s 1, s 2 + Complex.I * s 3,
          s 4 - Complex.I * s 5, s 6 - Complex.I * s 7],
       colMat 0 ![s 0 - Complex.I * s 1, (S.d₁ : ℂ) * (s 2 - Complex.I * s 3),
          (S.d₂ : ℂ) * (s 4 + Complex.I * s 5), (S.d₃ : ℂ) * (s 6 + Complex.I * s 7)]) := by
  have hB := odd_B_lifts S
  rw [map_sum, Fin.sum_univ_eight]
  simp only [map_smul, oddAlgEquiv_apply, hB.1.1, hB.1.2, hB.2.1.1, hB.2.1.2, hB.2.2.1.1,
    hB.2.2.1.2, hB.2.2.2.1.1, hB.2.2.2.1.2, hB.2.2.2.2.1.1, hB.2.2.2.2.1.2, hB.2.2.2.2.2.1.1,
    hB.2.2.2.2.2.1.2, hB.2.2.2.2.2.2.1.1, hB.2.2.2.2.2.2.1.2, hB.2.2.2.2.2.2.2.1,
    hB.2.2.2.2.2.2.2.2, Prod.smul_mk, Prod.mk_add_mk, matE_eq_colMat, smul_colMat, colMat_add]
  refine Prod.ext (colMat_ext fun r ↦ ?_) (colMat_ext fun r ↦ ?_) <;>
  · fin_cases r <;> simp <;> ring

private lemma odd_scalarTrace_T {p q : ℕ} (S : OddComplex4Spec p q) :
    CliffordAlgebra.scalarTrace ((TauCeti.realCliffordForm p q).baseChange ℂ) (oddT S) =
      (2 : ℂ)⁻¹ ^ 2 := by
  have hne0 : ({odd5E S.hpq 0} : Finset (Fin (p + q))) ≠ ∅ := Finset.singleton_ne_empty _
  have hne12 : ({odd5E S.hpq 1, odd5E S.hpq 2} : Finset (Fin (p + q))) ≠ ∅ := by simp
  have hne012 : ({odd5E S.hpq 0} : Finset (Fin (p + q))) ∆ {odd5E S.hpq 1, odd5E S.hpq 2} ≠
      ∅ := fun h ↦ Finset.notMem_empty (odd5E S.hpq 0) <| h ▸
    Finset.mem_symmDiff.mpr (Or.inl ⟨by simp, by
      simp [odd5E_ne S.hpq (by decide : (0 : Fin 5) ≠ 1),
        odd5E_ne S.hpq (by decide : (0 : Fin 5) ≠ 2)]⟩)
  rw [oddT, oddP, ← complexBlade_singleton]
  exact scalarTrace_involutionCube_two_tt (gCast S.z₀G) Complex.I hne0 hne12 hne012

private lemma odd_ideal_span {p q : ℕ} (S : OddComplex4Spec p q) :
    LinearIndependent ℂ (oddB S) ∧
      Submodule.span ℂ (Set.range (oddB S)) =
        (Ideal.span {oddT S} : Ideal (ComplexCl p q)).restrictScalars ℂ ∧
      (Ideal.span {oddB S 0, oddB S 2, oddB S 4, oddB S 6} : Ideal (ComplexCl p q)) =
        Ideal.span {oddT S} := by
  have hsum := odd_subIdemp_summary S
  have hli : LinearIndependent ℂ (oddB S) := by
    refine Fintype.linearIndependent_iff.mpr fun g hg ↦ ?_
    have h0 := congrArg (oddAlgEquiv S) hg
    rw [odd_spinor_prod_eq S g, map_zero] at h0
    have h10 := congrFun (congrFun (congrArg Prod.fst h0) 0) 0
    have h20 := congrFun (congrFun (congrArg Prod.snd h0) 0) 0
    have h11 := congrFun (congrFun (congrArg Prod.fst h0) 1) 0
    have h21 := congrFun (congrFun (congrArg Prod.snd h0) 1) 0
    have h12 := congrFun (congrFun (congrArg Prod.fst h0) 2) 0
    have h22 := congrFun (congrFun (congrArg Prod.snd h0) 2) 0
    have h13 := congrFun (congrFun (congrArg Prod.fst h0) 3) 0
    have h23 := congrFun (congrFun (congrArg Prod.snd h0) 3) 0
    simp only [colMat_apply, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Prod.fst_zero, Prod.snd_zero, Matrix.zero_apply] at h10 h20 h11 h21 h12 h22 h13 h23
    have h21' : g 2 - Complex.I * g 3 = 0 := by
      rcases S.hd₁ with h | h <;> simp only [h, Int.cast_one, Int.cast_neg] at h21
      · linear_combination h21
      · linear_combination -h21
    have h22' : g 4 + Complex.I * g 5 = 0 := by
      rcases S.hd₂ with h | h <;> simp only [h, Int.cast_one, Int.cast_neg] at h22
      · linear_combination h22
      · linear_combination -h22
    have h23' : g 6 + Complex.I * g 7 = 0 := by
      rcases S.hd₃ with h | h <;> simp only [h, Int.cast_one, Int.cast_neg] at h23
      · linear_combination h23
      · linear_combination -h23
    have hg0 : g 0 = 0 := (mul_eq_zero.mp
      (by linear_combination h10 + h20 : (2 : ℂ) * g 0 = 0)).resolve_left two_ne_zero
    have hg1 : g 1 = 0 := (mul_eq_zero.mp
      (by linear_combination h10 - hg0 : Complex.I * g 1 = 0)).resolve_left Complex.I_ne_zero
    have hg2 : g 2 = 0 := (mul_eq_zero.mp
      (by linear_combination h11 + h21' : (2 : ℂ) * g 2 = 0)).resolve_left two_ne_zero
    have hg3 : g 3 = 0 := (mul_eq_zero.mp
      (by linear_combination h11 - hg2 : Complex.I * g 3 = 0)).resolve_left Complex.I_ne_zero
    have hg4 : g 4 = 0 := (mul_eq_zero.mp
      (by linear_combination h12 + h22' : (2 : ℂ) * g 4 = 0)).resolve_left two_ne_zero
    have hg5 : g 5 = 0 := (mul_eq_zero.mp
      (by linear_combination h22' - hg4 : Complex.I * g 5 = 0)).resolve_left Complex.I_ne_zero
    have hg6 : g 6 = 0 := (mul_eq_zero.mp
      (by linear_combination h13 + h23' : (2 : ℂ) * g 6 = 0)).resolve_left two_ne_zero
    have hg7 : g 7 = 0 := (mul_eq_zero.mp
      (by linear_combination h23' - hg6 : Complex.I * g 7 = 0)).resolve_left Complex.I_ne_zero
    intro i; fin_cases i <;> assumption
  have hmem : ∀ i : Fin 8, oddB S i ∈ (Ideal.span {oddT S} : Ideal (ComplexCl p q)) := fun i ↦ by
    fin_cases i <;> first
      | exact Ideal.subset_span rfl | exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  have hdim : Module.finrank ℂ (Ideal.span {oddT S} : Ideal (ComplexCl p q)) = 8 := by
    simpa [S.hpq] using finrank_span_complexCl_of_scalarTrace (p := p) (q := q) (k := 2)
      (by rw [S.hpq]; omega) hsum.1 (odd_scalarTrace_T S)
  have hid : (Ideal.span {oddB S 0, oddB S 2, oddB S 4, oddB S 6} : Ideal (ComplexCl p q)) =
      Ideal.span {oddT S} := le_antisymm
    (Ideal.span_le.mpr fun _ h ↦ by
      rcases h with rfl | rfl | rfl | rfl
      exacts [hmem 0, hmem 2, hmem 4, hmem 6])
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.subset_span (Set.mem_insert _ _))))
  exact ⟨hli, ideal_span_eq_of_linearIndependent (oddT S) (oddB S) hmem hli hdim, hid⟩

private lemma matE_mul_matE_zero (i : Fin 4) :
    (matE i 0 : Matrix (Fin 4) (Fin 4) ℂ) * matE 0 0 = matE i 0 := by
  rw [matE_def, matE_def, Matrix.single_mul_single_same, mul_one]

private lemma odd_corner_mul {p q : ℕ} (S : OddComplex4Spec p q) :
    oddB S 0 * (oddT S * 1 * oddT S) = oddB S 0 ∧ oddB S 0 * oddC S = oddB S 1 ∧
      oddB S 2 * (oddT S * 1 * oddT S) = oddB S 2 ∧ oddB S 2 * oddC S = oddB S 3 ∧
      oddB S 4 * (oddT S * 1 * oddT S) = oddB S 4 ∧ oddB S 4 * oddC S = -oddB S 5 ∧
      oddB S 6 * (oddT S * 1 * oddT S) = oddB S 6 ∧ oddB S 6 * oddC S = -oddB S 7 := by
  have hsum := odd_subIdemp_summary S
  have hcor := odd_corner_summary S
  have hB := odd_B_lifts S
  have hec : oddAlgEquiv S (oddC S) = (Complex.I • matE 0 0, (-Complex.I) • matE 0 0) := by
    rw [oddAlgEquiv_apply, odd_c_lifts, odd_c_lifts]; simp
  have heT : oddAlgEquiv S (oddT S * 1 * oddT S) = (matE 0 0, matE 0 0) := by
    rw [hcor.1]; exact hsum.2.2.2.2.2.1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcor.1]; exact (oddAlgEquiv S).injective <| by
      rw [map_mul, oddAlgEquiv_apply, oddAlgEquiv_apply, hB.1.1, hB.1.2, odd_T_lifts, odd_T_lifts,
        Prod.mk_mul_mk, matE_mul_matE_zero]
  · apply (oddAlgEquiv S).injective
    rw [map_mul, hec, oddAlgEquiv_apply, hB.1.1, hB.1.2, oddAlgEquiv_apply, hB.2.1.1, hB.2.1.2,
      Prod.mk_mul_mk, mul_smul_comm, mul_smul_comm, matE_mul_matE_zero]
  · apply (oddAlgEquiv S).injective; rw [map_mul, heT, oddAlgEquiv_apply, hB.2.2.1.1,
      hB.2.2.1.2, Prod.mk_mul_mk, matE_mul_matE_zero, smul_mul_assoc, matE_mul_matE_zero]
  · apply (oddAlgEquiv S).injective; rw [map_mul, hec, oddAlgEquiv_apply, oddAlgEquiv_apply,
      hB.2.2.1.1, hB.2.2.1.2, hB.2.2.2.1.1, hB.2.2.2.1.2, Prod.mk_mul_mk, mul_smul_comm,
      smul_mul_smul_comm, matE_mul_matE_zero,
      show (S.d₁ : ℂ) * -Complex.I = -(S.d₁ : ℂ) * Complex.I by ring]
  · apply (oddAlgEquiv S).injective; rw [map_mul, heT, oddAlgEquiv_apply, hB.2.2.2.2.1.1,
      hB.2.2.2.2.1.2, Prod.mk_mul_mk, matE_mul_matE_zero, smul_mul_assoc, matE_mul_matE_zero]
  · apply (oddAlgEquiv S).injective; rw [map_mul, map_neg, hec, oddAlgEquiv_apply,
      oddAlgEquiv_apply, hB.2.2.2.2.1.1, hB.2.2.2.2.1.2, hB.2.2.2.2.2.1.1, hB.2.2.2.2.2.1.2,
      Prod.mk_mul_mk, mul_smul_comm, smul_mul_smul_comm, matE_mul_matE_zero, Prod.neg_mk,
      ← neg_smul, neg_neg, show (S.d₂ : ℂ) * -Complex.I = -((S.d₂ : ℂ) * Complex.I) by ring,
      neg_smul]
  · apply (oddAlgEquiv S).injective; rw [map_mul, heT, oddAlgEquiv_apply, hB.2.2.2.2.2.2.1.1,
      hB.2.2.2.2.2.2.1.2, Prod.mk_mul_mk, matE_mul_matE_zero, smul_mul_assoc, matE_mul_matE_zero]
  · apply (oddAlgEquiv S).injective; rw [map_mul, map_neg, hec, oddAlgEquiv_apply,
      oddAlgEquiv_apply, hB.2.2.2.2.2.2.1.1, hB.2.2.2.2.2.2.1.2, hB.2.2.2.2.2.2.2.1,
      hB.2.2.2.2.2.2.2.2, Prod.mk_mul_mk, mul_smul_comm, smul_mul_smul_comm, matE_mul_matE_zero,
      Prod.neg_mk, ← neg_smul, neg_neg,
      show (S.d₃ : ℂ) * -Complex.I = -((S.d₃ : ℂ) * Complex.I) by ring, neg_smul]

private lemma odd_blockDiag_spinor {p q : ℕ} (S : OddComplex4Spec p q) (s : Fin 8 → ℂ) :
    blockDiagAlgHom ℂ 4 (oddAlgEquiv S (∑ i : Fin 8, s i • oddB S i)) =
      (s 0 + Complex.I * s 1) • (matE 0 0 : Matrix (Fin 8) (Fin 8) ℂ) +
        (s 2 + Complex.I * s 3) • matE 1 0 + (s 4 - Complex.I * s 5) • matE 2 0 +
        (s 6 - Complex.I * s 7) • matE 3 0 + (s 0 - Complex.I * s 1) • matE 4 4 +
        ((S.d₁ : ℂ) * (s 2 - Complex.I * s 3)) • matE 5 4 +
        ((S.d₂ : ℂ) * (s 4 + Complex.I * s 5)) • matE 6 4 +
        ((S.d₃ : ℂ) * (s 6 + Complex.I * s 7)) • matE 7 4 := by
  rw [odd_spinor_prod_eq S s, blockDiagAlgHom_colMat_four]; simp

private lemma odd_spinor_normSq {p q : ℕ} (S : OddComplex4Spec p q) (s : Fin 8 → ℂ) :
    complexSpinorNormSq p q (∑ i : Fin 8, s i • oddB S i) =
      (4⁻¹ : ℂ) * ∑ i : Fin 8, (Complex.normSq (s i) : ℂ) := by
  have htrc : CliffordAlgebra.scalarTrace ((TauCeti.realCliffordForm p q).baseChange ℂ)
      (oddC S) = 0 := by
    rw [(odd_corner_summary S).2.1, oddT, oddP, involutionCube_two_eq, involutionFactor_true,
      involutionFactor_true, ← complexBlade_singleton]
    simp_rw [invOf_two_complexCl, ← Algebra.smul_def]
    set e₀ := odd5E S.hpq 0; set e₁ := odd5E S.hpq 1; set e₂ := odd5E S.hpq 2
    set e₃ := odd5E S.hpq 3; set e₄ := odd5E S.hpq 4
    have hexp : complexBlade p q {e₃, e₄} *
        (((2⁻¹ : ℂ) • (1 + gCast S.z₀G • complexBlade p q {e₀})) *
          ((2⁻¹ : ℂ) • (1 + Complex.I • complexBlade p q {e₁, e₂}))) =
        (2⁻¹ * 2⁻¹ : ℂ) • (complexBlade p q {e₃, e₄} +
          (Complex.I * (bladeMulSign p q {e₃, e₄} {e₁, e₂} : ℂ)) •
            complexBlade p q ({e₃, e₄} ∆ {e₁, e₂}) +
          (gCast S.z₀G * (bladeMulSign p q {e₃, e₄} {e₀} : ℂ)) •
            complexBlade p q ({e₃, e₄} ∆ {e₀}) +
          (gCast S.z₀G * Complex.I * (bladeMulSign p q {e₀} {e₁, e₂} : ℂ) *
            (bladeMulSign p q {e₃, e₄} ({e₀} ∆ {e₁, e₂}) : ℂ)) •
            complexBlade p q ({e₃, e₄} ∆ ({e₀} ∆ {e₁, e₂}))) := by
      have h12 : (1 + gCast S.z₀G • complexBlade p q {e₀}) *
          (1 + Complex.I • complexBlade p q {e₁, e₂}) =
          1 + Complex.I • complexBlade p q {e₁, e₂} + gCast S.z₀G • complexBlade p q {e₀} +
          (gCast S.z₀G * Complex.I * (bladeMulSign p q {e₀} {e₁, e₂} : ℂ)) •
            complexBlade p q ({e₀} ∆ {e₁, e₂}) := by
        rw [add_mul, one_mul, mul_add, mul_one, smul_mul_smul_comm, complexBlade_mul_complexBlade,
          smul_smul, mul_assoc]; abel
      rw [smul_mul_smul_comm, mul_smul_comm, h12, mul_add, mul_add, mul_add, mul_one,
        mul_smul_comm, mul_smul_comm, mul_smul_comm, complexBlade_mul_complexBlade,
        complexBlade_mul_complexBlade, complexBlade_mul_complexBlade, smul_smul, smul_smul,
        smul_smul, mul_assoc, mul_assoc]
    have h30 : e₃ ≠ e₀ := odd5E_ne S.hpq (by decide)
    have h31 : e₃ ≠ e₁ := odd5E_ne S.hpq (by decide)
    have h32 : e₃ ≠ e₂ := odd5E_ne S.hpq (by decide)
    have hne1 : ({e₃, e₄} : Finset (Fin (p + q))) ≠ ∅ := by simp
    have hne2 : ({e₃, e₄} : Finset (Fin (p + q))) ∆ {e₁, e₂} ≠ ∅ := fun h ↦
      Finset.notMem_empty e₃ <| h ▸ Finset.mem_symmDiff.mpr (Or.inl ⟨by simp, by simp [h31, h32]⟩)
    have hne3 : ({e₃, e₄} : Finset (Fin (p + q))) ∆ {e₀} ≠ ∅ := fun h ↦
      Finset.notMem_empty e₃ <| h ▸ Finset.mem_symmDiff.mpr (Or.inl ⟨by simp, by simp [h30]⟩)
    have hne4 : ({e₃, e₄} : Finset (Fin (p + q))) ∆ ({e₀} ∆ {e₁, e₂}) ≠ ∅ := fun h ↦
      Finset.notMem_empty e₃ <| h ▸ Finset.mem_symmDiff.mpr
        (Or.inl ⟨by simp, by simp [Finset.mem_symmDiff, h30, h31, h32]⟩)
    rw [hexp, map_smul, map_add, map_add, map_add, map_smul, map_smul, map_smul,
      scalarTrace_complexBlade, scalarTrace_complexBlade, scalarTrace_complexBlade,
      scalarTrace_complexBlade]
    simp [hne1, hne2, hne3, hne4]
  have htr₁ : CliffordAlgebra.scalarTrace ((TauCeti.realCliffordForm p q).baseChange ℂ)
      (oddT₁ S) = (2 : ℂ)⁻¹ ^ (2 + 1) := by
    rw [oddT₁, map_smul, map_sub, map_smul, odd_scalarTrace_T S, htrc]; norm_num
  have htr₂ : CliffordAlgebra.scalarTrace ((TauCeti.realCliffordForm p q).baseChange ℂ)
      (oddT₂ S) = (2 : ℂ)⁻¹ ^ (2 + 1) := by
    rw [oddT₂, map_smul, map_add, map_smul, odd_scalarTrace_T S, htrc]; norm_num
  have hsub := odd_sub_lifts S
  have hsp := odd_spinor_prod_eq S s
  rw [oddAlgEquiv_apply] at hsp
  have hval := complexSpinorNormSq_odd_of_colMat (oddLift S false) (oddLift S true)
    (fun x y h ↦ (oddAlgEquiv S).injective (by simpa [oddAlgEquiv_apply] using h))
    (oddLift_adj S false) (oddLift_adj S true) hsub.1 hsub.2 htr₁ htr₂ (Prod.ext_iff.mp hsp)
  rw [hval, Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_eight]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hns : ∀ (d : ℤ) (hd : d = 1 ∨ d = -1) (z : ℂ), Complex.normSq ((d : ℂ) * z) =
      Complex.normSq z := fun d hd z ↦ by
    rcases hd with rfl | rfl
    · rw [Int.cast_one, one_mul]
    · rw [Int.cast_neg, Int.cast_one, neg_one_mul, Complex.normSq_neg]
  rw [hns S.d₁ S.hd₁ _, hns S.d₂ S.hd₂ _, hns S.d₃ S.hd₃ _]
  have hre : (Complex.normSq (s 0 + Complex.I * s 1) : ℂ) +
      Complex.normSq (s 2 + Complex.I * s 3) +
      Complex.normSq (s 4 - Complex.I * s 5) +
      Complex.normSq (s 6 - Complex.I * s 7) +
      (Complex.normSq (s 0 - Complex.I * s 1) + Complex.normSq (s 2 - Complex.I * s 3) +
        Complex.normSq (s 4 + Complex.I * s 5) + Complex.normSq (s 6 + Complex.I * s 7)) =
      ((Complex.normSq (s 0 + Complex.I * s 1) : ℂ) + Complex.normSq (s 0 - Complex.I * s 1)) +
      ((Complex.normSq (s 2 + Complex.I * s 3) : ℂ) + Complex.normSq (s 2 - Complex.I * s 3)) +
      ((Complex.normSq (s 4 + Complex.I * s 5) : ℂ) + Complex.normSq (s 4 - Complex.I * s 5)) +
      ((Complex.normSq (s 6 + Complex.I * s 7) : ℂ) + Complex.normSq (s 6 - Complex.I * s 7)) := by
    ring
  rw [hre, odd_polarize_normSq (s 0) (s 1), odd_polarize_normSq (s 2) (s 3),
    odd_polarize_normSq (s 4) (s 5), odd_polarize_normSq (s 6) (s 7)]
  ring

/-! ### $\mathbb{C} \otimes_{\mathbb{R}} Cl_{1,4} [\mathbb{C}(4) \oplus \mathbb{C}(4)]$ -/

private def ccl14Spec : OddComplex4Spec 1 4 where
  hpq := rfl
  w := ![1, -1, -1, -1, -1]
  hw i := by fin_cases i <;> simp [odd5E]
  hw12 := by decide
  cG b := if b then
      ![![(1, 0), (-1, 0), (-1, 0), (1, 0)], ![(0, -1), (0, -1), (0, 1), (0, 1)],
        ![(-1, 0), (1, 0), (1, 0), (-1, 0)], ![(0, 1), (0, 1), (0, 1), (0, 1)],
        ![(1, 0), (1, 0), (-1, 0), (-1, 0)]]
    else
      ![![(1, 0), (-1, 0), (-1, 0), (1, 0)], ![(0, -1), (0, -1), (0, 1), (0, 1)],
        ![(-1, 0), (1, 0), (1, 0), (-1, 0)], ![(0, -1), (0, -1), (0, -1), (0, -1)],
        ![(1, 0), (1, 0), (-1, 0), (-1, 0)]]
  hsq := by decide
  hanti := by decide
  hadj := by decide
  z₀G := (1, 0)
  hz₀ := by decide
  a₂G := (0, 1)
  a₄G := (0, 1)
  a₅G := (0, 1)
  a₆G := (1, 0)
  a₇G := (1, 0)
  d₁ := 1
  d₂ := -1
  d₃ := -1
  hd₁ := Or.inl rfl
  hd₂ := Or.inr rfl
  hd₃ := Or.inr rfl
  hT0 := by decide
  hTne := by decide
  hc := by decide
  hb₂ := by decide
  hb₃ := by decide
  hb₄ := by decide
  hb₅ := by decide
  hb₆ := by decide
  hb₇ := by decide

/-- Row 1: orthogonal idempotent cube $P_\varepsilon$ generated by
$(\mathbf{e}_1, \mathrm{i}\mathbf{e}_{23})$ in $\mathbb{C} \otimes_{\mathbb{R}} Cl_{1,4}$. -/
noncomputable def ccl14P (ε : Fin 2 → Bool) : ComplexCl 1 4 :=
  involutionCube ![complexGen 1 4 0, Complex.I • complexBlade 1 4 {1, 2}] ε
theorem ccl14P_def (ε : Fin 2 → Bool) :
    ccl14P ε = involutionCube ![complexGen 1 4 0, Complex.I • complexBlade 1 4 {1, 2}] ε := by rfl
theorem completeOrthogonalIdempotents_ccl14P : CompleteOrthogonalIdempotents ccl14P := by
  have heq : ccl14P = oddP ccl14Spec := by
    funext ε; simp [ccl14P_def, oddP, ccl14Spec, odd5E, gCast_one]
  rw [heq]; exact odd_completeOrthogonalIdempotents ccl14Spec

/-- Row 1: table minimal left-ideal generator
$t = \frac{1}{4}(1 + \mathbf{e}_1)(1 + \mathrm{i}\mathbf{e}_{23})$ in
$\mathbb{C} \otimes_{\mathbb{R}} Cl_{1,4}$. -/
noncomputable def ccl14T : ComplexCl 1 4 := ccl14P ![true, true]
theorem ccl14T_def : ccl14T = ccl14P ![true, true] := by rfl

/-- Row 1: first primitive sub-idempotent $t_1 = \frac{1}{2}(t - \mathrm{i} t \mathbf{e}_{45} t)$
in $\mathbb{C} \otimes_{\mathbb{R}} Cl_{1,4}$. -/
noncomputable def ccl14T₁ : ComplexCl 1 4 :=
  (2⁻¹ : ℂ) • (ccl14T - Complex.I • (ccl14T * complexBlade 1 4 {3, 4} * ccl14T))
/-- Row 1: second primitive sub-idempotent $t_2 = \frac{1}{2}(t + \mathrm{i} t \mathbf{e}_{45} t)$
in $\mathbb{C} \otimes_{\mathbb{R}} Cl_{1,4}$. -/
noncomputable def ccl14T₂ : ComplexCl 1 4 :=
  (2⁻¹ : ℂ) • (ccl14T + Complex.I • (ccl14T * complexBlade 1 4 {3, 4} * ccl14T))
theorem ccl14T₁_def :
    ccl14T₁ = (2⁻¹ : ℂ) • (ccl14T - Complex.I • (ccl14T * complexBlade 1 4 {3, 4} * ccl14T)) :=
  by rfl
theorem ccl14T₂_def :
    ccl14T₂ = (2⁻¹ : ℂ) • (ccl14T + Complex.I • (ccl14T * complexBlade 1 4 {3, 4} * ccl14T)) :=
  by rfl

private lemma ccl14T_eq : ccl14T = oddT ccl14Spec := by
  rw [ccl14T_def, ccl14P_def, oddT, oddP]; simp [ccl14Spec, odd5E, gCast_one]
private lemma ccl14T₁_eq : ccl14T₁ = oddT₁ ccl14Spec := by
  rw [ccl14T₁_def, oddT₁, oddC, ccl14T_eq]; simp [odd5E]
private lemma ccl14T₂_eq : ccl14T₂ = oddT₂ ccl14Spec := by
  rw [ccl14T₂_def, oddT₂, oddC, ccl14T_eq]; simp [odd5E]

/-- Row 4: canonical $\mathbb{C}$-algebra isomorphism
$\mathbb{C} \otimes_{\mathbb{R}} Cl_{1,4} \simeq_{\mathbb{C}} M_4(\mathbb{C}) \times
M_4(\mathbb{C})$. -/
noncomputable def ccl14AlgEquiv :
    ComplexCl 1 4 ≃ₐ[ℂ] Matrix (Fin 4) (Fin 4) ℂ × Matrix (Fin 4) (Fin 4) ℂ :=
  oddAlgEquiv ccl14Spec
private lemma ccl14AlgEquiv_eq (x : ComplexCl 1 4) :
    ccl14AlgEquiv x = oddAlgEquiv ccl14Spec x := rfl

theorem isIdempotentElem_ccl14T : IsIdempotentElem ccl14T :=
  ccl14T_eq ▸ (odd_subIdemp_summary ccl14Spec).1
theorem isIdempotentElem_ccl14T₁ : IsIdempotentElem ccl14T₁ :=
  ccl14T₁_eq ▸ (odd_subIdemp_summary ccl14Spec).2.1
theorem isIdempotentElem_ccl14T₂ : IsIdempotentElem ccl14T₂ :=
  ccl14T₂_eq ▸ (odd_subIdemp_summary ccl14Spec).2.2.1
/-- Row 1: `ccl14T₁` and `ccl14T₂` are primitive idempotents splitting `ccl14T`. -/
theorem isPrimitiveIdempotent_ccl14T₁ : TauCeti.IsPrimitiveIdempotent ccl14T₁ :=
  ccl14T₁_eq ▸ (odd_subIdemp_summary ccl14Spec).2.2.2.1
theorem isPrimitiveIdempotent_ccl14T₂ : TauCeti.IsPrimitiveIdempotent ccl14T₂ :=
  ccl14T₂_eq ▸ (odd_subIdemp_summary ccl14Spec).2.2.2.2.1
@[simp] theorem ccl14AlgEquiv_ccl14T : ccl14AlgEquiv ccl14T = (matE 0 0, matE 0 0) :=
  ccl14T_eq ▸ (odd_subIdemp_summary ccl14Spec).2.2.2.2.2.1
@[simp] theorem ccl14AlgEquiv_ccl14T₁ : ccl14AlgEquiv ccl14T₁ = (matE 0 0, 0) :=
  ccl14T₁_eq ▸ (odd_subIdemp_summary ccl14Spec).2.2.2.2.2.2.1
@[simp] theorem ccl14AlgEquiv_ccl14T₂ : ccl14AlgEquiv ccl14T₂ = (0, matE 0 0) :=
  ccl14T₂_eq ▸ (odd_subIdemp_summary ccl14Spec).2.2.2.2.2.2.2

/-- Row 4: $8 \times 8$ block-diagonal generator matrices for
$\mathbb{C} \otimes_{\mathbb{R}} Cl_{1,4}$ (`complexSpinorTablesOdd.tex` lines 398–403). -/
theorem ccl14_blockDiag_gen :
    blockDiagAlgHom ℂ 4 (ccl14AlgEquiv (complexGen 1 4 0)) =
        (matE 0 0 : Matrix (Fin 8) (Fin 8) ℂ) - matE 1 1 - matE 2 2 + matE 3 3 +
          matE 4 4 - matE 5 5 - matE 6 6 + matE 7 7 ∧
      blockDiagAlgHom ℂ 4 (ccl14AlgEquiv (complexGen 1 4 1)) =
        Complex.I • (-(matE 0 1 : Matrix (Fin 8) (Fin 8) ℂ) - matE 1 0 + matE 2 3 + matE 3 2 -
          matE 4 5 - matE 5 4 + matE 6 7 + matE 7 6) ∧
      blockDiagAlgHom ℂ 4 (ccl14AlgEquiv (complexGen 1 4 2)) =
        -(matE 0 1 : Matrix (Fin 8) (Fin 8) ℂ) + matE 1 0 + matE 2 3 - matE 3 2 -
          matE 4 5 + matE 5 4 + matE 6 7 - matE 7 6 ∧
      blockDiagAlgHom ℂ 4 (ccl14AlgEquiv (complexGen 1 4 3)) =
        Complex.I • (-(matE 0 2 : Matrix (Fin 8) (Fin 8) ℂ) - matE 1 3 - matE 2 0 - matE 3 1 +
          matE 4 6 + matE 5 7 + matE 6 4 + matE 7 5) ∧
      blockDiagAlgHom ℂ 4 (ccl14AlgEquiv (complexGen 1 4 4)) =
        (matE 0 2 : Matrix (Fin 8) (Fin 8) ℂ) + matE 1 3 - matE 2 0 - matE 3 1 +
          matE 4 6 + matE 5 7 - matE 6 4 - matE 7 5 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [ccl14AlgEquiv_eq, oddAlgEquiv_gen]
  · simpa [ccl14Spec, oddSigma5, gCast_vec4, gCast_one, gCast_neg_one, sub_eq_add_neg,
      add_assoc] using odd5_blockDiag_diag 1 (-1) (-1) 1 1 (-1) (-1) 1
  · simpa [ccl14Spec, oddSigma5, gCast_vec4, gCast_I, gCast_neg_I, smul_add, smul_sub,
      sub_eq_add_neg, add_assoc] using
      odd5_blockDiag_swap12 (-Complex.I) (-Complex.I) Complex.I Complex.I
        (-Complex.I) (-Complex.I) Complex.I Complex.I
  · simpa [ccl14Spec, oddSigma5, gCast_vec4, gCast_one, gCast_neg_one, sub_eq_add_neg,
      add_assoc] using odd5_blockDiag_swap12 (-1) 1 1 (-1) (-1) 1 1 (-1)
  · simpa [ccl14Spec, oddSigma5, gCast_vec4, gCast_I, gCast_neg_I, smul_add, smul_sub,
      sub_eq_add_neg, add_assoc] using
      odd5_blockDiag_swap13 (-Complex.I) (-Complex.I) (-Complex.I) (-Complex.I)
        Complex.I Complex.I Complex.I Complex.I
  · simpa [ccl14Spec, oddSigma5, gCast_vec4, gCast_one, gCast_neg_one, sub_eq_add_neg,
      add_assoc] using odd5_blockDiag_swap13 1 1 (-1) (-1) 1 1 (-1) (-1)

/-- Row 2: two-sided corner basis $\{t 1 t, t \mathbf{e}_{45} t\}$ of
$\mathbb{C} \otimes_{\mathbb{R}} Cl_{1,4}$. -/
noncomputable def ccl14CornerBasis : Fin 2 → ComplexCl 1 4 :=
  ![ccl14T * 1 * ccl14T, ccl14T * complexBlade 1 4 {3, 4} * ccl14T]
theorem ccl14CornerBasis_def :
    ccl14CornerBasis = ![ccl14T * 1 * ccl14T, ccl14T * complexBlade 1 4 {3, 4} * ccl14T] :=
  by rfl

/-- Row 2: corner ring isomorphism
$t (\mathbb{C} \otimes_{\mathbb{R}} Cl_{1,4}) t \simeq \mathbb{C} \times \mathbb{C}$. -/
noncomputable def ccl14CornerRingEquiv : isIdempotentElem_ccl14T.Corner ≃+* ℂ × ℂ :=
  cornerRingEquivOfMapProdDiagMatE 0 ccl14AlgEquiv.toRingEquiv isIdempotentElem_ccl14T
    ccl14AlgEquiv_ccl14T
@[simp] theorem ccl14CornerRingEquiv_apply (x : isIdempotentElem_ccl14T.Corner) :
    ccl14CornerRingEquiv x = ((ccl14AlgEquiv x.1).1 0 0, (ccl14AlgEquiv x.1).2 0 0) := by rfl

/-- Row 2: corner basis evaluations in $M_8(\mathbb{C})$ for
$\mathbb{C} \otimes_{\mathbb{R}} Cl_{1,4}$. -/
theorem ccl14_corner_basis :
    ccl14CornerBasis 0 = ccl14T ∧
      ccl14CornerBasis 1 = complexBlade 1 4 {3, 4} * ccl14T ∧
      blockDiagAlgHom ℂ 4 (ccl14AlgEquiv (ccl14CornerBasis 0)) =
        (matE 0 0 : Matrix (Fin 8) (Fin 8) ℂ) + matE 4 4 ∧
      blockDiagAlgHom ℂ 4 (ccl14AlgEquiv (ccl14CornerBasis 1)) =
        Complex.I • (matE 0 0 : Matrix (Fin 8) (Fin 8) ℂ) - Complex.I • matE 4 4 := by
  have hc := odd_corner_summary ccl14Spec
  rw [oddC, ← ccl14T_eq] at hc
  simpa [ccl14CornerBasis_def, ccl14AlgEquiv_eq, odd5E] using hc

/-- Row 3 & 5: 8-element $\mathbb{C}$-basis of the minimal left ideal generated by `ccl14T`. -/
noncomputable def ccl14IdealBasis : Fin 8 → ComplexCl 1 4 :=
  ![ccl14T, complexBlade 1 4 {3, 4} * ccl14T, Complex.I • complexGen 1 4 1 * ccl14T,
    Complex.I • complexBlade 1 4 {1, 3, 4} * ccl14T, Complex.I • complexGen 1 4 3 * ccl14T,
    Complex.I • complexGen 1 4 4 * ccl14T, complexBlade 1 4 {1, 3} * ccl14T,
    complexBlade 1 4 {1, 4} * ccl14T]
theorem ccl14IdealBasis_def :
    ccl14IdealBasis =
      ![ccl14T, complexBlade 1 4 {3, 4} * ccl14T, Complex.I • complexGen 1 4 1 * ccl14T,
        Complex.I • complexBlade 1 4 {1, 3, 4} * ccl14T, Complex.I • complexGen 1 4 3 * ccl14T,
        Complex.I • complexGen 1 4 4 * ccl14T, complexBlade 1 4 {1, 3} * ccl14T,
        complexBlade 1 4 {1, 4} * ccl14T] := by rfl
private lemma ccl14IdealBasis_eq : ccl14IdealBasis = oddB ccl14Spec := by
  ext i; fin_cases i <;>
    simp [ccl14IdealBasis_def, oddB, ccl14T_eq, ccl14Spec, odd5E, gCast_one, gCast_I]

/-- Row 3: linear independence, full left-ideal span, and corner generation for
$\mathbb{C} \otimes_{\mathbb{R}} Cl_{1,4}$. -/
theorem ccl14_ideal_span :
    LinearIndependent ℂ ccl14IdealBasis ∧
      Submodule.span ℂ (Set.range ccl14IdealBasis) =
        (Ideal.span {ccl14T} : Ideal (ComplexCl 1 4)).restrictScalars ℂ ∧
      (Ideal.span {ccl14T, Complex.I • complexGen 1 4 1 * ccl14T,
          Complex.I • complexGen 1 4 3 * ccl14T, complexBlade 1 4 {1, 3} * ccl14T} :
          Ideal (ComplexCl 1 4)) = Ideal.span {ccl14T} ∧
      ccl14T * ccl14CornerBasis 0 = ccl14T ∧
      ccl14T * ccl14CornerBasis 1 = complexBlade 1 4 {3, 4} * ccl14T ∧
      (Complex.I • complexGen 1 4 1 * ccl14T) * ccl14CornerBasis 0 =
        Complex.I • complexGen 1 4 1 * ccl14T ∧
      (Complex.I • complexGen 1 4 1 * ccl14T) * ccl14CornerBasis 1 =
        Complex.I • complexBlade 1 4 {1, 3, 4} * ccl14T ∧
      (Complex.I • complexGen 1 4 3 * ccl14T) * ccl14CornerBasis 0 =
        Complex.I • complexGen 1 4 3 * ccl14T ∧
      (Complex.I • complexGen 1 4 3 * ccl14T) * ccl14CornerBasis 1 =
        -(Complex.I • complexGen 1 4 4 * ccl14T) ∧
      (complexBlade 1 4 {1, 3} * ccl14T) * ccl14CornerBasis 0 =
        complexBlade 1 4 {1, 3} * ccl14T ∧
      (complexBlade 1 4 {1, 3} * ccl14T) * ccl14CornerBasis 1 =
        -(complexBlade 1 4 {1, 4} * ccl14T) := by
  have hs := odd_ideal_span ccl14Spec
  have hm := odd_corner_mul ccl14Spec
  rw [← ccl14IdealBasis_eq, ← ccl14T_eq] at hs hm
  simp only [ccl14IdealBasis_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    oddC, ← ccl14T_eq, odd5E] at hs hm
  refine ⟨hs.1, hs.2.1, hs.2.2, hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1,
    hm.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2⟩

/-- Row 5: general algebraic spinor
$\Psi = (s_1 + s_2 \mathbf{e}_{45} + \mathrm{i} s_3 \mathbf{e}_2 +
\mathrm{i} s_4 \mathbf{e}_{245} + \mathrm{i} s_5 \mathbf{e}_4 + \mathrm{i} s_6 \mathbf{e}_5 +
s_7 \mathbf{e}_{24} + s_8 \mathbf{e}_{25}) t$ in
$\mathbb{C} \otimes_{\mathbb{R}} Cl_{1,4}$. -/
noncomputable def ccl14Spinor (s : Fin 8 → ℂ) : ComplexCl 1 4 :=
  (s 0 • 1 + s 1 • complexBlade 1 4 {3, 4} + (Complex.I * s 2) • complexGen 1 4 1 +
    (Complex.I * s 3) • complexBlade 1 4 {1, 3, 4} + (Complex.I * s 4) • complexGen 1 4 3 +
    (Complex.I * s 5) • complexGen 1 4 4 + s 6 • complexBlade 1 4 {1, 3} +
    s 7 • complexBlade 1 4 {1, 4}) * ccl14T
theorem ccl14Spinor_def (s : Fin 8 → ℂ) :
    ccl14Spinor s =
      (s 0 • 1 + s 1 • complexBlade 1 4 {3, 4} + (Complex.I * s 2) • complexGen 1 4 1 +
        (Complex.I * s 3) • complexBlade 1 4 {1, 3, 4} + (Complex.I * s 4) • complexGen 1 4 3 +
        (Complex.I * s 5) • complexGen 1 4 4 + s 6 • complexBlade 1 4 {1, 3} +
        s 7 • complexBlade 1 4 {1, 4}) * ccl14T := by rfl
private lemma ccl14Spinor_eq_sum (s : Fin 8 → ℂ) :
    ccl14Spinor s = ∑ i : Fin 8, s i • ccl14IdealBasis i := by
  simp only [ccl14Spinor_def, ccl14IdealBasis_def, Fin.sum_univ_eight, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, add_mul, smul_mul_assoc, one_mul, smul_smul,
    mul_comm _ Complex.I]

/-- Row 6: $8 \times 8$ block-diagonal matrix expansion of `ccl14Spinor s`. -/
theorem ccl14_blockDiag_spinor (s : Fin 8 → ℂ) :
    blockDiagAlgHom ℂ 4 (ccl14AlgEquiv (ccl14Spinor s)) =
      (s 0 + Complex.I * s 1) • (matE 0 0 : Matrix (Fin 8) (Fin 8) ℂ) +
        (s 2 + Complex.I * s 3) • matE 1 0 + (s 4 - Complex.I * s 5) • matE 2 0 +
        (s 6 - Complex.I * s 7) • matE 3 0 + (s 0 - Complex.I * s 1) • matE 4 4 +
        (s 2 - Complex.I * s 3) • matE 5 4 + (-s 4 - Complex.I * s 5) • matE 6 4 +
        (-s 6 - Complex.I * s 7) • matE 7 4 := by
  have hs := odd_blockDiag_spinor ccl14Spec s
  rw [← ccl14IdealBasis_eq, ← ccl14Spinor_eq_sum] at hs
  rw [ccl14AlgEquiv_eq, hs]
  simp only [ccl14Spec, Int.cast_one, Int.cast_neg, one_mul, neg_one_mul]
  module

/-- Row 7: squared Hermitian spinor norm
$\langle \mathbf{e}_1 \widetilde{\Psi}^* \mathbf{e}_1 \Psi \rangle_0 =
\frac{1}{4}\sum_{i=0}^7 |s_i|^2$ in $\mathbb{C} \otimes_{\mathbb{R}} Cl_{1,4}$. -/
theorem ccl14Spinor_normSq (s : Fin 8 → ℂ) :
    complexSpinorNormSq 1 4 (ccl14Spinor s) =
        CliffordAlgebra.scalarTrace ((TauCeti.realCliffordForm 1 4).baseChange ℂ)
          (complexGen 1 4 0 * CliffordAlgebra.complexConj (TauCeti.realCliffordForm 1 4)
            (CliffordAlgebra.reverse (ccl14Spinor s)) *
            complexGen 1 4 0 * ccl14Spinor s) ∧
      complexSpinorNormSq 1 4 (ccl14Spinor s) =
        (4⁻¹ : ℂ) * ∑ i : Fin 8, (Complex.normSq (s i) : ℂ) := by
  refine ⟨?_, ?_⟩
  · have hdag := complexDagger_eq_posBlade_reverse (p := 1) (q := 4) odd_one (ccl14Spinor s)
    rw [posIndexFinset_one, complexBlade_singleton] at hdag
    simp only [Nat.sub_self, mul_zero, Nat.zero_div, pow_zero, one_smul] at hdag
    rw [complexSpinorNormSq_def, hdag]
  · have hs := odd_spinor_normSq ccl14Spec s
    rwa [← ccl14IdealBasis_eq, ← ccl14Spinor_eq_sum] at hs

/-! ### $\mathbb{C} \otimes_{\mathbb{R}} Cl_{0,5} [\mathbb{C}(4) \oplus \mathbb{C}(4)]$ -/

private def ccl05Spec : OddComplex4Spec 0 5 where
  hpq := rfl
  w := ![-1, -1, -1, -1, -1]
  hw i := by fin_cases i <;> simp [odd5E]
  hw12 := by decide
  cG b := if b then
      ![![(0, -1), (0, 1), (0, 1), (0, -1)], ![(1, 0), (-1, 0), (1, 0), (-1, 0)],
        ![(0, -1), (0, -1), (0, -1), (0, -1)], ![(0, 1), (0, -1), (0, 1), (0, -1)],
        ![(1, 0), (-1, 0), (-1, 0), (1, 0)]]
    else
      ![![(0, -1), (0, 1), (0, 1), (0, -1)], ![(-1, 0), (1, 0), (-1, 0), (1, 0)],
        ![(0, 1), (0, 1), (0, 1), (0, 1)], ![(0, -1), (0, 1), (0, -1), (0, 1)],
        ![(1, 0), (-1, 0), (-1, 0), (1, 0)]]
  hsq := by decide
  hanti := by decide
  hadj := by decide
  z₀G := (0, 1)
  hz₀ := by decide
  a₂G := (1, 0)
  a₄G := (0, 1)
  a₅G := (0, 1)
  a₆G := (0, 1)
  a₇G := (0, 1)
  d₁ := -1
  d₂ := -1
  d₃ := 1
  hd₁ := Or.inr rfl
  hd₂ := Or.inr rfl
  hd₃ := Or.inl rfl
  hT0 := by decide
  hTne := by decide
  hc := by decide
  hb₂ := by decide
  hb₃ := by decide
  hb₄ := by decide
  hb₅ := by decide
  hb₆ := by decide
  hb₇ := by decide

/-- Row 1: orthogonal idempotent cube $P_\varepsilon$ generated by
$(\mathrm{i}\mathbf{e}_1, \mathrm{i}\mathbf{e}_{23})$ in
$\mathbb{C} \otimes_{\mathbb{R}} Cl_{0,5}$. -/
noncomputable def ccl05P (ε : Fin 2 → Bool) : ComplexCl 0 5 :=
  involutionCube ![Complex.I • complexGen 0 5 0, Complex.I • complexBlade 0 5 {1, 2}] ε
theorem ccl05P_def (ε : Fin 2 → Bool) :
    ccl05P ε =
      involutionCube ![Complex.I • complexGen 0 5 0, Complex.I • complexBlade 0 5 {1, 2}] ε := by
  rfl
theorem completeOrthogonalIdempotents_ccl05P : CompleteOrthogonalIdempotents ccl05P := by
  have heq : ccl05P = oddP ccl05Spec := by
    funext ε; simp [ccl05P_def, oddP, ccl05Spec, odd5E, gCast_I]
  rw [heq]; exact odd_completeOrthogonalIdempotents ccl05Spec

/-- Row 1: table minimal left-ideal generator
$t = \frac{1}{4}(1 + \mathrm{i}\mathbf{e}_1)(1 + \mathrm{i}\mathbf{e}_{23})$ in
$\mathbb{C} \otimes_{\mathbb{R}} Cl_{0,5}$. -/
noncomputable def ccl05T : ComplexCl 0 5 := ccl05P ![true, true]
theorem ccl05T_def : ccl05T = ccl05P ![true, true] := by rfl

/-- Row 1: first primitive sub-idempotent $t_1 = \frac{1}{2}(t - \mathrm{i} t \mathbf{e}_{45} t)$
in $\mathbb{C} \otimes_{\mathbb{R}} Cl_{0,5}$. -/
noncomputable def ccl05T₁ : ComplexCl 0 5 :=
  (2⁻¹ : ℂ) • (ccl05T - Complex.I • (ccl05T * complexBlade 0 5 {3, 4} * ccl05T))
/-- Row 1: second primitive sub-idempotent $t_2 = \frac{1}{2}(t + \mathrm{i} t \mathbf{e}_{45} t)$
in $\mathbb{C} \otimes_{\mathbb{R}} Cl_{0,5}$. -/
noncomputable def ccl05T₂ : ComplexCl 0 5 :=
  (2⁻¹ : ℂ) • (ccl05T + Complex.I • (ccl05T * complexBlade 0 5 {3, 4} * ccl05T))
theorem ccl05T₁_def :
    ccl05T₁ = (2⁻¹ : ℂ) • (ccl05T - Complex.I • (ccl05T * complexBlade 0 5 {3, 4} * ccl05T)) :=
  by rfl
theorem ccl05T₂_def :
    ccl05T₂ = (2⁻¹ : ℂ) • (ccl05T + Complex.I • (ccl05T * complexBlade 0 5 {3, 4} * ccl05T)) :=
  by rfl

private lemma ccl05T_eq : ccl05T = oddT ccl05Spec := by
  rw [ccl05T_def, ccl05P_def, oddT, oddP]; simp [ccl05Spec, odd5E, gCast_I]
private lemma ccl05T₁_eq : ccl05T₁ = oddT₁ ccl05Spec := by
  rw [ccl05T₁_def, oddT₁, oddC, ccl05T_eq]; simp [odd5E]
private lemma ccl05T₂_eq : ccl05T₂ = oddT₂ ccl05Spec := by
  rw [ccl05T₂_def, oddT₂, oddC, ccl05T_eq]; simp [odd5E]

/-- Row 4: canonical $\mathbb{C}$-algebra isomorphism
$\mathbb{C} \otimes_{\mathbb{R}} Cl_{0,5} \simeq_{\mathbb{C}} M_4(\mathbb{C}) \times
M_4(\mathbb{C})$. -/
noncomputable def ccl05AlgEquiv :
    ComplexCl 0 5 ≃ₐ[ℂ] Matrix (Fin 4) (Fin 4) ℂ × Matrix (Fin 4) (Fin 4) ℂ :=
  oddAlgEquiv ccl05Spec
private lemma ccl05AlgEquiv_eq (x : ComplexCl 0 5) :
    ccl05AlgEquiv x = oddAlgEquiv ccl05Spec x := rfl

theorem isIdempotentElem_ccl05T : IsIdempotentElem ccl05T :=
  ccl05T_eq ▸ (odd_subIdemp_summary ccl05Spec).1
theorem isIdempotentElem_ccl05T₁ : IsIdempotentElem ccl05T₁ :=
  ccl05T₁_eq ▸ (odd_subIdemp_summary ccl05Spec).2.1
theorem isIdempotentElem_ccl05T₂ : IsIdempotentElem ccl05T₂ :=
  ccl05T₂_eq ▸ (odd_subIdemp_summary ccl05Spec).2.2.1
/-- Row 1: `ccl05T₁` and `ccl05T₂` are primitive idempotents splitting `ccl05T`. -/
theorem isPrimitiveIdempotent_ccl05T₁ : TauCeti.IsPrimitiveIdempotent ccl05T₁ :=
  ccl05T₁_eq ▸ (odd_subIdemp_summary ccl05Spec).2.2.2.1
theorem isPrimitiveIdempotent_ccl05T₂ : TauCeti.IsPrimitiveIdempotent ccl05T₂ :=
  ccl05T₂_eq ▸ (odd_subIdemp_summary ccl05Spec).2.2.2.2.1
@[simp] theorem ccl05AlgEquiv_ccl05T : ccl05AlgEquiv ccl05T = (matE 0 0, matE 0 0) :=
  ccl05T_eq ▸ (odd_subIdemp_summary ccl05Spec).2.2.2.2.2.1
@[simp] theorem ccl05AlgEquiv_ccl05T₁ : ccl05AlgEquiv ccl05T₁ = (matE 0 0, 0) :=
  ccl05T₁_eq ▸ (odd_subIdemp_summary ccl05Spec).2.2.2.2.2.2.1
@[simp] theorem ccl05AlgEquiv_ccl05T₂ : ccl05AlgEquiv ccl05T₂ = (0, matE 0 0) :=
  ccl05T₂_eq ▸ (odd_subIdemp_summary ccl05Spec).2.2.2.2.2.2.2

/-- Row 4: $8 \times 8$ block-diagonal generator matrices for
$\mathbb{C} \otimes_{\mathbb{R}} Cl_{0,5}$ (`complexSpinorTablesOdd.tex` lines 408–413). -/
theorem ccl05_blockDiag_gen :
    blockDiagAlgHom ℂ 4 (ccl05AlgEquiv (complexGen 0 5 0)) =
        Complex.I • (-(matE 0 0 : Matrix (Fin 8) (Fin 8) ℂ) + matE 1 1 + matE 2 2 - matE 3 3 -
          matE 4 4 + matE 5 5 + matE 6 6 - matE 7 7) ∧
      blockDiagAlgHom ℂ 4 (ccl05AlgEquiv (complexGen 0 5 1)) =
        -(matE 0 1 : Matrix (Fin 8) (Fin 8) ℂ) + matE 1 0 - matE 2 3 + matE 3 2 +
          matE 4 5 - matE 5 4 + matE 6 7 - matE 7 6 ∧
      blockDiagAlgHom ℂ 4 (ccl05AlgEquiv (complexGen 0 5 2)) =
        Complex.I • ((matE 0 1 : Matrix (Fin 8) (Fin 8) ℂ) + matE 1 0 + matE 2 3 + matE 3 2 -
          matE 4 5 - matE 5 4 - matE 6 7 - matE 7 6) ∧
      blockDiagAlgHom ℂ 4 (ccl05AlgEquiv (complexGen 0 5 3)) =
        Complex.I • (-(matE 0 2 : Matrix (Fin 8) (Fin 8) ℂ) + matE 1 3 - matE 2 0 + matE 3 1 +
          matE 4 6 - matE 5 7 + matE 6 4 - matE 7 5) ∧
      blockDiagAlgHom ℂ 4 (ccl05AlgEquiv (complexGen 0 5 4)) =
        (matE 0 2 : Matrix (Fin 8) (Fin 8) ℂ) - matE 1 3 - matE 2 0 + matE 3 1 +
          matE 4 6 - matE 5 7 - matE 6 4 + matE 7 5 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [ccl05AlgEquiv_eq, oddAlgEquiv_gen]
  · simpa [ccl05Spec, oddSigma5, gCast_vec4, gCast_I, gCast_neg_I, smul_add, smul_sub,
      sub_eq_add_neg, add_assoc] using
      odd5_blockDiag_diag (-Complex.I) Complex.I Complex.I (-Complex.I)
        (-Complex.I) Complex.I Complex.I (-Complex.I)
  · simpa [ccl05Spec, oddSigma5, gCast_vec4, gCast_one, gCast_neg_one, sub_eq_add_neg,
      add_assoc] using odd5_blockDiag_swap12 (-1) 1 (-1) 1 1 (-1) 1 (-1)
  · simpa [ccl05Spec, oddSigma5, gCast_vec4, gCast_I, gCast_neg_I, smul_add, smul_sub,
      sub_eq_add_neg, add_assoc] using
      odd5_blockDiag_swap12 Complex.I Complex.I Complex.I Complex.I
        (-Complex.I) (-Complex.I) (-Complex.I) (-Complex.I)
  · simpa [ccl05Spec, oddSigma5, gCast_vec4, gCast_I, gCast_neg_I, smul_add, smul_sub,
      sub_eq_add_neg, add_assoc] using
      odd5_blockDiag_swap13 (-Complex.I) Complex.I (-Complex.I) Complex.I
        Complex.I (-Complex.I) Complex.I (-Complex.I)
  · simpa [ccl05Spec, oddSigma5, gCast_vec4, gCast_one, gCast_neg_one, sub_eq_add_neg,
      add_assoc] using odd5_blockDiag_swap13 1 (-1) (-1) 1 1 (-1) (-1) 1

/-- Row 2: two-sided corner basis $\{t 1 t, t \mathbf{e}_{45} t\}$ of
$\mathbb{C} \otimes_{\mathbb{R}} Cl_{0,5}$. -/
noncomputable def ccl05CornerBasis : Fin 2 → ComplexCl 0 5 :=
  ![ccl05T * 1 * ccl05T, ccl05T * complexBlade 0 5 {3, 4} * ccl05T]
theorem ccl05CornerBasis_def :
    ccl05CornerBasis = ![ccl05T * 1 * ccl05T, ccl05T * complexBlade 0 5 {3, 4} * ccl05T] :=
  by rfl

/-- Row 2: corner ring isomorphism
$t (\mathbb{C} \otimes_{\mathbb{R}} Cl_{0,5}) t \simeq \mathbb{C} \times \mathbb{C}$. -/
noncomputable def ccl05CornerRingEquiv : isIdempotentElem_ccl05T.Corner ≃+* ℂ × ℂ :=
  cornerRingEquivOfMapProdDiagMatE 0 ccl05AlgEquiv.toRingEquiv isIdempotentElem_ccl05T
    ccl05AlgEquiv_ccl05T
@[simp] theorem ccl05CornerRingEquiv_apply (x : isIdempotentElem_ccl05T.Corner) :
    ccl05CornerRingEquiv x = ((ccl05AlgEquiv x.1).1 0 0, (ccl05AlgEquiv x.1).2 0 0) := by rfl

/-- Row 2: corner basis evaluations in $M_8(\mathbb{C})$ for
$\mathbb{C} \otimes_{\mathbb{R}} Cl_{0,5}$. -/
theorem ccl05_corner_basis :
    ccl05CornerBasis 0 = ccl05T ∧
      ccl05CornerBasis 1 = complexBlade 0 5 {3, 4} * ccl05T ∧
      blockDiagAlgHom ℂ 4 (ccl05AlgEquiv (ccl05CornerBasis 0)) =
        (matE 0 0 : Matrix (Fin 8) (Fin 8) ℂ) + matE 4 4 ∧
      blockDiagAlgHom ℂ 4 (ccl05AlgEquiv (ccl05CornerBasis 1)) =
        Complex.I • (matE 0 0 : Matrix (Fin 8) (Fin 8) ℂ) - Complex.I • matE 4 4 := by
  have hc := odd_corner_summary ccl05Spec
  rw [oddC, ← ccl05T_eq] at hc
  simpa [ccl05CornerBasis_def, ccl05AlgEquiv_eq, odd5E] using hc

/-- Row 3 & 5: 8-element $\mathbb{C}$-basis of the minimal left ideal generated by `ccl05T`. -/
noncomputable def ccl05IdealBasis : Fin 8 → ComplexCl 0 5 :=
  ![ccl05T, complexBlade 0 5 {3, 4} * ccl05T, complexGen 0 5 1 * ccl05T,
    complexBlade 0 5 {1, 3, 4} * ccl05T, Complex.I • complexGen 0 5 3 * ccl05T,
    Complex.I • complexGen 0 5 4 * ccl05T, Complex.I • complexBlade 0 5 {1, 3} * ccl05T,
    Complex.I • complexBlade 0 5 {1, 4} * ccl05T]
theorem ccl05IdealBasis_def :
    ccl05IdealBasis =
      ![ccl05T, complexBlade 0 5 {3, 4} * ccl05T, complexGen 0 5 1 * ccl05T,
        complexBlade 0 5 {1, 3, 4} * ccl05T, Complex.I • complexGen 0 5 3 * ccl05T,
        Complex.I • complexGen 0 5 4 * ccl05T, Complex.I • complexBlade 0 5 {1, 3} * ccl05T,
        Complex.I • complexBlade 0 5 {1, 4} * ccl05T] := by rfl
private lemma ccl05IdealBasis_eq : ccl05IdealBasis = oddB ccl05Spec := by
  ext i; fin_cases i <;>
    simp [ccl05IdealBasis_def, oddB, ccl05T_eq, ccl05Spec, odd5E, gCast_one, gCast_I]

/-- Row 3: linear independence, full left-ideal span, and corner generation for
$\mathbb{C} \otimes_{\mathbb{R}} Cl_{0,5}$. -/
theorem ccl05_ideal_span :
    LinearIndependent ℂ ccl05IdealBasis ∧
      Submodule.span ℂ (Set.range ccl05IdealBasis) =
        (Ideal.span {ccl05T} : Ideal (ComplexCl 0 5)).restrictScalars ℂ ∧
      (Ideal.span {ccl05T, complexGen 0 5 1 * ccl05T,
          Complex.I • complexGen 0 5 3 * ccl05T,
          Complex.I • complexBlade 0 5 {1, 3} * ccl05T} :
          Ideal (ComplexCl 0 5)) = Ideal.span {ccl05T} ∧
      ccl05T * ccl05CornerBasis 0 = ccl05T ∧
      ccl05T * ccl05CornerBasis 1 = complexBlade 0 5 {3, 4} * ccl05T ∧
      (complexGen 0 5 1 * ccl05T) * ccl05CornerBasis 0 = complexGen 0 5 1 * ccl05T ∧
      (complexGen 0 5 1 * ccl05T) * ccl05CornerBasis 1 =
        complexBlade 0 5 {1, 3, 4} * ccl05T ∧
      (Complex.I • complexGen 0 5 3 * ccl05T) * ccl05CornerBasis 0 =
        Complex.I • complexGen 0 5 3 * ccl05T ∧
      (Complex.I • complexGen 0 5 3 * ccl05T) * ccl05CornerBasis 1 =
        -(Complex.I • complexGen 0 5 4 * ccl05T) ∧
      (Complex.I • complexBlade 0 5 {1, 3} * ccl05T) * ccl05CornerBasis 0 =
        Complex.I • complexBlade 0 5 {1, 3} * ccl05T ∧
      (Complex.I • complexBlade 0 5 {1, 3} * ccl05T) * ccl05CornerBasis 1 =
        -(Complex.I • complexBlade 0 5 {1, 4} * ccl05T) := by
  have hs := odd_ideal_span ccl05Spec
  have hm := odd_corner_mul ccl05Spec
  rw [← ccl05IdealBasis_eq, ← ccl05T_eq] at hs hm
  simp only [ccl05IdealBasis_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    oddC, ← ccl05T_eq, odd5E] at hs hm
  refine ⟨hs.1, hs.2.1, hs.2.2, hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1,
    hm.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2⟩

/-- Row 5: general algebraic spinor
$\Psi = (s_1 + s_2 \mathbf{e}_{45} + s_3 \mathbf{e}_2 + s_4 \mathbf{e}_{245} +
\mathrm{i} s_5 \mathbf{e}_4 + \mathrm{i} s_6 \mathbf{e}_5 +
\mathrm{i} s_7 \mathbf{e}_{24} + \mathrm{i} s_8 \mathbf{e}_{25}) t$ in
$\mathbb{C} \otimes_{\mathbb{R}} Cl_{0,5}$. -/
noncomputable def ccl05Spinor (s : Fin 8 → ℂ) : ComplexCl 0 5 :=
  (s 0 • 1 + s 1 • complexBlade 0 5 {3, 4} + s 2 • complexGen 0 5 1 +
    s 3 • complexBlade 0 5 {1, 3, 4} + (Complex.I * s 4) • complexGen 0 5 3 +
    (Complex.I * s 5) • complexGen 0 5 4 + (Complex.I * s 6) • complexBlade 0 5 {1, 3} +
    (Complex.I * s 7) • complexBlade 0 5 {1, 4}) * ccl05T
theorem ccl05Spinor_def (s : Fin 8 → ℂ) :
    ccl05Spinor s =
      (s 0 • 1 + s 1 • complexBlade 0 5 {3, 4} + s 2 • complexGen 0 5 1 +
        s 3 • complexBlade 0 5 {1, 3, 4} + (Complex.I * s 4) • complexGen 0 5 3 +
        (Complex.I * s 5) • complexGen 0 5 4 + (Complex.I * s 6) • complexBlade 0 5 {1, 3} +
        (Complex.I * s 7) • complexBlade 0 5 {1, 4}) * ccl05T := by rfl
private lemma ccl05Spinor_eq_sum (s : Fin 8 → ℂ) :
    ccl05Spinor s = ∑ i : Fin 8, s i • ccl05IdealBasis i := by
  simp only [ccl05Spinor_def, ccl05IdealBasis_def, Fin.sum_univ_eight, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, add_mul, smul_mul_assoc, one_mul, smul_smul,
    mul_comm _ Complex.I]

/-- Row 6: $8 \times 8$ block-diagonal matrix expansion of `ccl05Spinor s`. -/
theorem ccl05_blockDiag_spinor (s : Fin 8 → ℂ) :
    blockDiagAlgHom ℂ 4 (ccl05AlgEquiv (ccl05Spinor s)) =
      (s 0 + Complex.I * s 1) • (matE 0 0 : Matrix (Fin 8) (Fin 8) ℂ) +
        (s 2 + Complex.I * s 3) • matE 1 0 + (s 4 - Complex.I * s 5) • matE 2 0 +
        (s 6 - Complex.I * s 7) • matE 3 0 + (s 0 - Complex.I * s 1) • matE 4 4 +
        (-s 2 + Complex.I * s 3) • matE 5 4 + (-s 4 - Complex.I * s 5) • matE 6 4 +
        (s 6 + Complex.I * s 7) • matE 7 4 := by
  have hs := odd_blockDiag_spinor ccl05Spec s
  rw [← ccl05IdealBasis_eq, ← ccl05Spinor_eq_sum] at hs
  rw [ccl05AlgEquiv_eq, hs]
  simp only [ccl05Spec, Int.cast_one, Int.cast_neg, one_mul, neg_one_mul]
  module

/-- Row 7: squared Hermitian spinor norm
$\langle \cliffordconjugate{\Psi}^* \Psi \rangle_0 = \frac{1}{4}\sum_{i=0}^7 |s_i|^2$ in
$\mathbb{C} \otimes_{\mathbb{R}} Cl_{0,5}$. -/
theorem ccl05Spinor_normSq (s : Fin 8 → ℂ) :
    complexSpinorNormSq 0 5 (ccl05Spinor s) =
        CliffordAlgebra.scalarTrace ((TauCeti.realCliffordForm 0 5).baseChange ℂ)
          (CliffordAlgebra.complexConj (TauCeti.realCliffordForm 0 5)
            (star (ccl05Spinor s)) * ccl05Spinor s) ∧
      complexSpinorNormSq 0 5 (ccl05Spinor s) =
        (4⁻¹ : ℂ) * ∑ i : Fin 8, (Complex.normSq (s i) : ℂ) := by
  refine ⟨?_, ?_⟩
  · have hdag := complexDagger_eq_posBlade_star (p := 0) (q := 5) Even.zero (ccl05Spinor s)
    rw [posIndexFinset_zero, complexBlade_empty, one_mul, mul_one,
      show 0 * (0 - 1) / 2 = 0 by norm_num, pow_zero, one_smul] at hdag
    rw [complexSpinorNormSq_def, hdag]
  · have hs := odd_spinor_normSq ccl05Spec s
    rwa [← ccl05IdealBasis_eq, ← ccl05Spinor_eq_sum] at hs

end Papers.arxiv_2412_14677
