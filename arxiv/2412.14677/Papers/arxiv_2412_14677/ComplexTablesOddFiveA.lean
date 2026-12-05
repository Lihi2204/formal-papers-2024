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
# Odd Complex Spinor Data Tables for Vector Space Dimension $n = 5$ ($Cl_{5,0}, Cl_{4,1}$)

This module formalizes all seven rows (Items 1–7) of the first two five-dimensional odd complex
spinor data tables (`complexSpinorTablesOdd.tex`, lines 171–268, Table XV) in
A. Acus and A. Dargys, `arXiv:2412.14677v1`, all under standard Lean axioms:

* $\mathbb{C} \otimes_{\mathbb{R}} Cl_{5,0} \cong \mathbb{C}(4) \oplus \mathbb{C}(4)$
* $\mathbb{C} \otimes_{\mathbb{R}} Cl_{4,1} \cong \mathbb{C}(4) \oplus \mathbb{C}(4)$

## Main declarations

* $Cl_{5,0}$: `ccl50P`, `completeOrthogonalIdempotents_ccl50P`, `ccl50T`, `ccl50T₁`, `ccl50T₂`,
  `isIdempotentElem_ccl50T`, `isPrimitiveIdempotent_ccl50T₁`, `isPrimitiveIdempotent_ccl50T₂`,
  `ccl50AlgEquiv`, `ccl50_blockDiag_gen`, `ccl50CornerBasis`, `ccl50CornerRingEquiv`,
  `ccl50_corner_basis`, `ccl50IdealBasis`, `ccl50_ideal_span`, `ccl50Spinor`,
  `ccl50_blockDiag_spinor`, `ccl50Spinor_normSq`.
* $Cl_{4,1}$: `ccl41P`, `completeOrthogonalIdempotents_ccl41P`, `ccl41T`, `ccl41T₁`, `ccl41T₂`,
  `isIdempotentElem_ccl41T`, `isPrimitiveIdempotent_ccl41T₁`, `isPrimitiveIdempotent_ccl41T₂`,
  `ccl41AlgEquiv`, `ccl41_blockDiag_gen`, `ccl41CornerBasis`, `ccl41CornerRingEquiv`,
  `ccl41_corner_basis`, `ccl41IdealBasis`, `ccl41_ideal_span`, `ccl41Spinor`,
  `ccl41_blockDiag_spinor`, `ccl41Spinor_normSq`.

## Source correspondence

* `complexSpinorTablesOdd.tex` lines 171–268 (`Table XV`):
  $Cl_{5,0}[\mathbb{C}(4) \oplus \mathbb{C}(4)]$ and
  $Cl_{4,1}[\mathbb{C}(4) \oplus \mathbb{C}(4)]$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_14677

open scoped Matrix ComplexConjugate symmDiff

/-! ### Private Gaussian-integer, blade-sign, and block-diagonal helpers -/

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

private lemma gCast_int (n : ℤ) : gCast (n, 0) = (n : ℂ) := by
  apply Complex.ext <;> simp [gCast]

private lemma gCast_one : gCast (1, 0) = 1 := by
  apply Complex.ext <;> simp [gCast]

private lemma gCast_neg_one : gCast (-1, 0) = -1 := by
  apply Complex.ext <;> simp [gCast]

private lemma gCast_I : gCast (0, 1) = Complex.I := by
  apply Complex.ext <;> simp [gCast]

private lemma gCast_neg_I : gCast (0, -1) = -Complex.I := by
  apply Complex.ext <;> simp [gCast]

private lemma gCast_vec4 (a b c d : ℤ × ℤ) :
    (fun r : Fin 4 ↦ gCast (![a, b, c, d] r)) = ![gCast a, gCast b, gCast c, gCast d] :=
  funext fun r ↦ by fin_cases r <;> rfl

private def bladeSignInt5 (p q : ℕ) (s t : Finset (Fin (p + q))) : ℤ :=
  (-1 : ℤ) ^ (∑ i ∈ s, (t.filter (· < i)).card) *
    ∏ i ∈ s ∩ t, if (i : ℕ) < p then (1 : ℤ) else -1

private lemma complexBlade_mul_eq_signInt5 (p q : ℕ) (s t : Finset (Fin (p + q))) :
    complexBlade p q s * complexBlade p q t =
      (bladeSignInt5 p q s t : ℂ) • complexBlade p q (s ∆ t) := by
  rw [complexBlade_mul_complexBlade]; congr 1; rw [bladeSignInt5, bladeMulSign_def]; push_cast
  congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_
  by_cases hi : (i : ℕ) < p
  · simp [hi]
  · simp [hi, TauCeti.realCliffordWeight_of_le (Nat.le_of_not_lt hi)]

private lemma complexBlade_smul_sq_one {p q : ℕ} {g : ℤ × ℤ} {s : Finset (Fin (p + q))}
    (h : gMul (gMul g g) (bladeSignInt5 p q s s, 0) = (1, 0)) :
    (gCast g • complexBlade p q s) * (gCast g • complexBlade p q s) = 1 := by
  rw [smul_mul_smul_comm, complexBlade_mul_eq_signInt5, symmDiff_self, Finset.bot_eq_empty,
    complexBlade_empty, smul_smul, ← gCast_int, ← gCast_mul, ← gCast_mul, h, gCast_one,
    one_smul]

private lemma commute_complexBlade_smul {p q : ℕ} (z₁ z₂ : ℂ) {s t : Finset (Fin (p + q))}
    (h : bladeSignInt5 p q s t = bladeSignInt5 p q t s) :
    Commute (z₁ • complexBlade p q s) (z₂ • complexBlade p q t) := by
  rw [Commute, SemiconjBy, smul_mul_smul_comm, smul_mul_smul_comm,
    complexBlade_mul_eq_signInt5, complexBlade_mul_eq_signInt5, symmDiff_comm t s, h,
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

private lemma odd_scalarTrace_blade_mul_two_factors {p q : ℕ} (z₀ z₁ k : ℂ)
    {s₀ s₁ s₂ : Finset (Fin (p + q))}
    (h₂ : s₂ ≠ ∅) (h₂₀ : s₂ ∆ s₀ ≠ ∅) (h₂₁ : s₂ ∆ s₁ ≠ ∅) (h₂₀₁ : s₂ ∆ (s₀ ∆ s₁) ≠ ∅) :
    CliffordAlgebra.scalarTrace ((TauCeti.realCliffordForm p q).baseChange ℂ)
      ((k • complexBlade p q s₂) *
        involutionCube ![z₀ • complexBlade p q s₀, z₁ • complexBlade p q s₁] ![true, true]) =
      0 := by
  rw [involutionCube_two_eq, involutionFactor_true, involutionFactor_true, invOf_two_complexCl,
    ← Algebra.smul_def, ← Algebra.smul_def, smul_mul_smul_comm, mul_smul_comm, smul_mul_assoc]
  have hexp :
      ((1 : ComplexCl p q) + z₀ • complexBlade p q s₀) * (1 + z₁ • complexBlade p q s₁) =
        1 + z₀ • complexBlade p q s₀ + z₁ • complexBlade p q s₁ +
          (z₀ * z₁ * (bladeMulSign p q s₀ s₁ : ℂ)) • complexBlade p q (s₀ ∆ s₁) := by
    rw [mul_add, mul_one, add_mul, one_mul, smul_mul_smul_comm, complexBlade_mul_complexBlade,
      smul_smul, mul_assoc]; abel
  rw [hexp, mul_add, mul_add, mul_add, mul_one]
  simp only [mul_smul_comm, complexBlade_mul_complexBlade, smul_smul, map_smul, map_add,
    scalarTrace_complexBlade, h₂, h₂₀, h₂₁, h₂₀₁, ↓reduceIte, smul_zero, add_zero]

private lemma int_weight_complex_cast (p q : ℕ) (i : Fin (p + q)) :
    ((if (i : ℕ) < p then (1 : ℤ) else -1 : ℤ) : ℂ) =
      (TauCeti.realCliffordWeight p q i : ℂ) := by
  by_cases hi : (i : ℕ) < p
  · simp [hi]
  · simp [hi, TauCeti.realCliffordWeight_of_le (Nat.le_of_not_lt hi)]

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

private lemma colMat_gScale_single (z : ℤ × ℤ) (i : Fin 4) :
    (colMat 0 fun r ↦ gCast (gMul z (gSingle i r))) =
      gCast z • (matE i 0 : Matrix (Fin 4) (Fin 4) ℂ) := by
  rw [matE_eq_colMat, smul_colMat]
  refine colMat_ext fun r ↦ ?_
  rw [Pi.smul_apply, smul_eq_mul, pi_single_eq_gauss i, ← gCast_mul]

private lemma monoLift_smul_gen_mul_matE {p q d : ℕ} [NeZero d]
    (ρ : ComplexCl p q →ₐ[ℂ] Matrix (Fin d) (Fin d) ℂ)
    {σ : Fin (p + q) → Fin d → Fin d} {cG : Fin (p + q) → Fin d → ℤ × ℤ}
    (hgen : ∀ k, ρ (complexGen p q k) = monoMat (σ k) fun r ↦ gCast (cG k r))
    {t : ComplexCl p q} (ht : ρ t = matE 0 0) (g : ℤ × ℤ) (k : Fin (p + q))
    (u : Fin d → ℤ × ℤ)
    (hint : ∀ r : Fin d, gMul g (gMul (cG k r) (gSingle 0 (σ k r))) = u r) :
    ρ ((gCast g • complexGen p q k) * t) = colMat 0 fun r ↦ gCast (u r) := by
  rw [map_mul, map_smul, hgen, ht, matE_eq_colMat, smul_mul_assoc, monoMat_mul_colMat,
    smul_colMat]
  refine colMat_ext fun r ↦ ?_
  rw [Pi.smul_apply, smul_eq_mul, pi_single_eq_gauss 0, ← gCast_mul, ← gCast_mul, hint r]

private lemma monoLift_smul_pair_mul_matE {p q d : ℕ} [NeZero d]
    (ρ : ComplexCl p q →ₐ[ℂ] Matrix (Fin d) (Fin d) ℂ)
    {σ : Fin (p + q) → Fin d → Fin d} {cG : Fin (p + q) → Fin d → ℤ × ℤ}
    (hgen : ∀ k, ρ (complexGen p q k) = monoMat (σ k) fun r ↦ gCast (cG k r))
    {t : ComplexCl p q} (ht : ρ t = matE 0 0) (g : ℤ × ℤ) {a b : Fin (p + q)} (hab : a < b)
    (u : Fin d → ℤ × ℤ)
    (hint : ∀ r : Fin d,
      gMul g (gMul (cG a r) (gMul (cG b (σ a r)) (gSingle 0 (σ b (σ a r))))) = u r) :
    ρ ((gCast g • complexBlade p q {a, b}) * t) = colMat 0 fun r ↦ gCast (u r) := by
  rw [complexBlade_pair hab, map_mul, map_smul, map_mul, hgen, hgen, ht, matE_eq_colMat,
    smul_mul_assoc, mul_assoc, monoMat_mul_colMat, monoMat_mul_colMat, smul_colMat]
  refine colMat_ext fun r ↦ ?_
  rw [Pi.smul_apply, smul_eq_mul, pi_single_eq_gauss 0, ← gCast_mul, ← gCast_mul, ← gCast_mul,
    hint r]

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

private def cornerRingEquivOfMapProdDiagMatE {A D : Type*} [Ring A] [Ring D] {d : ℕ}
    (j : Fin d) (ρ : A ≃+* Matrix (Fin d) (Fin d) D × Matrix (Fin d) (Fin d) D) {T : A}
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

private lemma eq_zero_of_add_sub_I {a b : ℂ}
    (h1 : a + Complex.I * b = 0) (h2 : a - Complex.I * b = 0) : a = 0 ∧ b = 0 := by
  have ha : a = 0 := (mul_eq_zero.mp
    (by linear_combination h1 + h2 : (2 : ℂ) * a = 0)).resolve_left two_ne_zero
  have hb : b = 0 := (mul_eq_zero.mp
    (by linear_combination h1 - ha : Complex.I * b = 0)).resolve_left Complex.I_ne_zero
  exact ⟨ha, hb⟩

private lemma blockDiag_diag4 (c₁ c₂ : Fin 4 → ℂ) :
    blockDiagAlgHom ℂ 4 (monoMat ![0, 1, 2, 3] c₁, monoMat ![0, 1, 2, 3] c₂) =
      c₁ 0 • (matE 0 0 : Matrix (Fin 8) (Fin 8) ℂ) + c₁ 1 • matE 1 1 +
        c₁ 2 • matE 2 2 + c₁ 3 • matE 3 3 + c₂ 0 • matE 4 4 +
        c₂ 1 • matE 5 5 + c₂ 2 • matE 6 6 + c₂ 3 • matE 7 7 := by
  rw [blockDiagAlgHom_monoMat, monoMat_eq_sum_matE, Fin.sum_univ_eight]
  simp [add_assoc]

private lemma blockDiag_swap12_4 (c₁ c₂ : Fin 4 → ℂ) :
    blockDiagAlgHom ℂ 4 (monoMat ![1, 0, 3, 2] c₁, monoMat ![1, 0, 3, 2] c₂) =
      c₁ 0 • (matE 0 1 : Matrix (Fin 8) (Fin 8) ℂ) + c₁ 1 • matE 1 0 +
        c₁ 2 • matE 2 3 + c₁ 3 • matE 3 2 + c₂ 0 • matE 4 5 +
        c₂ 1 • matE 5 4 + c₂ 2 • matE 6 7 + c₂ 3 • matE 7 6 := by
  rw [blockDiagAlgHom_monoMat, monoMat_eq_sum_matE, Fin.sum_univ_eight]
  simp [add_assoc]

private lemma blockDiag_swap13_4 (c₁ c₂ : Fin 4 → ℂ) :
    blockDiagAlgHom ℂ 4 (monoMat ![2, 3, 0, 1] c₁, monoMat ![2, 3, 0, 1] c₂) =
      c₁ 0 • (matE 0 2 : Matrix (Fin 8) (Fin 8) ℂ) + c₁ 1 • matE 1 3 +
        c₁ 2 • matE 2 0 + c₁ 3 • matE 3 1 + c₂ 0 • matE 4 6 +
        c₂ 1 • matE 5 7 + c₂ 2 • matE 6 4 + c₂ 3 • matE 7 5 := by
  rw [blockDiagAlgHom_monoMat, monoMat_eq_sum_matE, Fin.sum_univ_eight]
  simp [add_assoc]

/-! ### Shared private framework for two-block $\mathbb{C}(4) \oplus \mathbb{C}(4)$ tables -/

private def oddSigma4 : Fin 5 → Fin 4 → Fin 4 :=
  ![![0, 1, 2, 3], ![1, 0, 3, 2], ![1, 0, 3, 2], ![2, 3, 0, 1], ![2, 3, 0, 1]]

private lemma oddSigma4_inv (i : Fin 5) (r : Fin 4) : oddSigma4 i (oddSigma4 i r) = r := by
  fin_cases i <;> fin_cases r <;> decide

private lemma oddSigma4_comm (i j : Fin 5) (_hij : i ≠ j) (r : Fin 4) :
    oddSigma4 j (oddSigma4 i r) = oddSigma4 i (oddSigma4 j r) := by
  fin_cases i <;> fin_cases j <;> fin_cases r <;> decide

private structure OddComplex4Spec (p q : ℕ) where
  hpq : p + q = 5
  w : Fin 5 → ℤ
  hw : ∀ i : Fin 5, (if (Fin.cast hpq.symm i : ℕ) < p then (1 : ℤ) else -1) = w i
  cG : Bool → Fin 5 → Fin 4 → ℤ × ℤ
  hsq : ∀ b i r, gMul (cG b i r) (cG b i (oddSigma4 i r)) = (w i, 0)
  hanti : ∀ b i j, i ≠ j → ∀ r,
    gAdd (gMul (cG b i r) (cG b j (oddSigma4 i r)))
      (gMul (cG b j r) (cG b i (oddSigma4 j r))) = (0, 0)
  hadj : ∀ b i r, gConj (cG b i (oddSigma4 i r)) = gMul (w i, 0) (cG b i r)
  kG : ℤ × ℤ
  a₅G : ℤ × ℤ
  a₂₅G : ℤ × ℤ
  hT : ∀ b,
    gMul (gAdd (1, 0) (gMul (1, 0) (cG b 0 0)))
      (gAdd (1, 0) (gMul (0, 1) (gMul (cG b 1 0) (cG b 2 (oddSigma4 1 0))))) = (4, 0) ∧
    ∀ r : Fin 4, r ≠ 0 →
      gMul (gAdd (1, 0) (gMul (1, 0) (cG b 0 r)))
        (gAdd (1, 0) (gMul (0, 1) (gMul (cG b 1 r) (cG b 2 (oddSigma4 1 r))))) = (0, 0)
  hc : ∀ b r,
    gMul kG (gMul (cG b 3 r) (gMul (cG b 4 (oddSigma4 3 r))
      (gSingle 0 (oddSigma4 4 (oddSigma4 3 r))))) =
      gMul (if b then (0, -1) else (0, 1)) (gSingle 0 r)
  he1 : ∀ b r, gMul (0, 1) (gMul (cG b 1 r) (gSingle 0 (oddSigma4 1 r))) = gSingle 1 r
  he3 : ∀ b r, gMul (0, 1) (gMul (cG b 3 r) (gSingle 0 (oddSigma4 3 r))) = gSingle 2 r
  he4 : ∀ b r, gMul a₅G (gMul (cG b 4 r) (gSingle 0 (oddSigma4 4 r))) =
    gMul (if b then (0, 1) else (0, -1)) (gSingle 2 r)
  he13 : ∀ b r,
    gMul (1, 0) (gMul (cG b 1 r) (gMul (cG b 3 (oddSigma4 1 r))
      (gSingle 0 (oddSigma4 3 (oddSigma4 1 r))))) = gSingle 3 r
  he14 : ∀ b r,
    gMul a₂₅G (gMul (cG b 1 r) (gMul (cG b 4 (oddSigma4 1 r))
      (gSingle 0 (oddSigma4 4 (oddSigma4 1 r))))) =
      gMul (if b then (0, 1) else (0, -1)) (gSingle 3 r)

private def oddE5 {p q : ℕ} (hpq : p + q = 5) (i : Fin 5) : Fin (p + q) :=
  Fin.cast hpq.symm i

private lemma oddE5_cast {p q : ℕ} (hpq : p + q = 5) (i : Fin 5) :
    Fin.cast hpq (oddE5 hpq i) = i := by
  simp [oddE5]

private lemma oddE5_lt {p q : ℕ} (hpq : p + q = 5) {i j : Fin 5} (h : i < j) :
    oddE5 hpq i < oddE5 hpq j := h

private lemma oddE5_ne {p q : ℕ} (hpq : p + q = 5) {i j : Fin 5} (h : i ≠ j) :
    oddE5 hpq i ≠ oddE5 hpq j :=
  fun he ↦ h ((oddE5_cast hpq i).symm.trans ((congrArg (Fin.cast hpq) he).trans
    (oddE5_cast hpq j)))

private noncomputable def oddT5 {p q : ℕ} (S : OddComplex4Spec p q) : ComplexCl p q :=
  involutionCube ![complexGen p q (oddE5 S.hpq 0),
    Complex.I • complexBlade p q {oddE5 S.hpq 1, oddE5 S.hpq 2}] ![true, true]

private noncomputable def oddC5 {p q : ℕ} (S : OddComplex4Spec p q) : ComplexCl p q :=
  oddT5 S * (gCast S.kG • complexBlade p q {oddE5 S.hpq 3, oddE5 S.hpq 4}) * oddT5 S

private noncomputable def oddT5₁ {p q : ℕ} (S : OddComplex4Spec p q) : ComplexCl p q :=
  (2⁻¹ : ℂ) • (oddT5 S - Complex.I • oddC5 S)

private noncomputable def oddT5₂ {p q : ℕ} (S : OddComplex4Spec p q) : ComplexCl p q :=
  (2⁻¹ : ℂ) • (oddT5 S + Complex.I • oddC5 S)

private noncomputable def oddB5 {p q : ℕ} (S : OddComplex4Spec p q) : Fin 8 → ComplexCl p q :=
  ![oddT5 S,
    (gCast S.kG • complexBlade p q {oddE5 S.hpq 3, oddE5 S.hpq 4}) * oddT5 S,
    (Complex.I • complexGen p q (oddE5 S.hpq 1)) * oddT5 S,
    ((Complex.I * gCast S.kG) • complexBlade p q
      {oddE5 S.hpq 1, oddE5 S.hpq 3, oddE5 S.hpq 4}) * oddT5 S,
    (Complex.I • complexGen p q (oddE5 S.hpq 3)) * oddT5 S,
    (gCast S.a₅G • complexGen p q (oddE5 S.hpq 4)) * oddT5 S,
    complexBlade p q {oddE5 S.hpq 1, oddE5 S.hpq 3} * oddT5 S,
    (gCast S.a₂₅G • complexBlade p q {oddE5 S.hpq 1, oddE5 S.hpq 4}) * oddT5 S]

private lemma odd_spec_sq {p q : ℕ} (S : OddComplex4Spec p q) (b : Bool) (i : Fin (p + q))
    (r : Fin 4) :
    gCast (S.cG b (Fin.cast S.hpq i) r) *
        gCast (S.cG b (Fin.cast S.hpq i) (oddSigma4 (Fin.cast S.hpq i) r)) =
      (TauCeti.realCliffordWeight p q i : ℂ) := by
  rw [← gCast_mul, S.hsq b (Fin.cast S.hpq i) r, gCast_int, ← S.hw (Fin.cast S.hpq i)]
  simp only [Fin.val_cast, int_weight_complex_cast]

private lemma odd_spec_anti {p q : ℕ} (S : OddComplex4Spec p q) (b : Bool)
    (i j : Fin (p + q)) (hij : i ≠ j) (r : Fin 4) :
    gCast (S.cG b (Fin.cast S.hpq i) r) *
        gCast (S.cG b (Fin.cast S.hpq j) (oddSigma4 (Fin.cast S.hpq i) r)) +
      gCast (S.cG b (Fin.cast S.hpq j) r) *
        gCast (S.cG b (Fin.cast S.hpq i) (oddSigma4 (Fin.cast S.hpq j) r)) = 0 := by
  rw [← gCast_mul, ← gCast_mul, ← gCast_add,
    S.hanti b _ _ (mt (Fin.cast_injective S.hpq).eq_iff.mp hij) r, gCast_int, Int.cast_zero]

private lemma odd_spec_adj {p q : ℕ} (S : OddComplex4Spec p q) (b : Bool) (i : Fin (p + q))
    (r : Fin 4) :
    star (gCast (S.cG b (Fin.cast S.hpq i) (oddSigma4 (Fin.cast S.hpq i) r))) =
      (TauCeti.realCliffordWeight p q i : ℂ) • gCast (S.cG b (Fin.cast S.hpq i) r) := by
  rw [← gCast_conj, S.hadj b (Fin.cast S.hpq i) r, gCast_mul, gCast_int, ← S.hw (Fin.cast S.hpq i)]
  simp only [Fin.val_cast, int_weight_complex_cast, smul_eq_mul]

private noncomputable def oddLift5 {p q : ℕ} (S : OddComplex4Spec p q) (b : Bool) :
    ComplexCl p q →ₐ[ℂ] Matrix (Fin 4) (Fin 4) ℂ :=
  monoGenLiftComplex (fun i ↦ oddSigma4 (Fin.cast S.hpq i))
    (fun i r ↦ gCast (S.cG b (Fin.cast S.hpq i) r))
    (fun i r ↦ oddSigma4_inv (Fin.cast S.hpq i) r)
    (odd_spec_sq S b)
    (fun i j hij r ↦
      oddSigma4_comm (Fin.cast S.hpq i) (Fin.cast S.hpq j)
        (mt (Fin.cast_injective S.hpq).eq_iff.mp hij) r)
    (odd_spec_anti S b)

private lemma oddLift5_gen {p q : ℕ} (S : OddComplex4Spec p q) (b : Bool) (i : Fin (p + q)) :
    oddLift5 S b (complexGen p q i) =
      monoMat (oddSigma4 (Fin.cast S.hpq i)) (fun r ↦ gCast (S.cG b (Fin.cast S.hpq i) r)) := by
  dsimp [oddLift5]
  exact monoGenLiftComplex_gen _ _ _ _ _ _ i

private lemma oddLift5_adj {p q : ℕ} (S : OddComplex4Spec p q) (b : Bool) (i : Fin (p + q)) :
    (oddLift5 S b (complexGen p q i))ᴴ =
      (TauCeti.realCliffordWeight p q i : ℂ) • oddLift5 S b (complexGen p q i) := by
  dsimp [oddLift5]
  exact monoGenLiftComplex_adj _ _ _ _ _ _ (odd_spec_adj S b) i

private lemma odd5_T_lifts {p q : ℕ} (S : OddComplex4Spec p q) (b : Bool) :
    oddLift5 S b (oddT5 S) = matE 0 0 := by
  rw [oddT5, involutionCube_two_eq, involutionFactor_true, involutionFactor_true,
    complexBlade_pair (oddE5_lt S.hpq (by decide : (1 : Fin 5) < 2))]
  simp_rw [invOf_two_complexCl, ← Algebra.smul_def]
  rw [map_mul, map_smul, map_smul, map_add, map_add, map_one, map_smul, map_mul,
    oddLift5_gen, oddLift5_gen, oddLift5_gen, oddE5_cast, oddE5_cast, oddE5_cast,
    ← one_smul ℂ (monoMat (oddSigma4 0) fun r ↦ gCast (S.cG b 0 r)), ← gCast_one, ← gCast_I]
  exact monoMat_diag_half_mul2 (1, 0) (0, 1) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun r ↦ by fin_cases r <;> rfl) (fun r ↦ by fin_cases r <;> rfl)
    (S.hT b).1 (S.hT b).2

private lemma odd5_kc_lifts {p q : ℕ} (S : OddComplex4Spec p q) (b : Bool) :
    oddLift5 S b ((gCast S.kG • complexBlade p q {oddE5 S.hpq 3, oddE5 S.hpq 4}) * oddT5 S) =
      gCast (if b then (0, -1) else (0, 1)) • (matE 0 0 : Matrix (Fin 4) (Fin 4) ℂ) := by
  rw [monoLift_smul_pair_mul_matE (oddLift5 S b) (oddLift5_gen S b) (odd5_T_lifts S b) S.kG
    (oddE5_lt S.hpq (by decide : (3 : Fin 5) < 4)) _
    (fun r ↦ by simpa only [oddE5_cast] using S.hc b r), colMat_gScale_single]

private lemma odd5_c_lifts {p q : ℕ} (S : OddComplex4Spec p q) (b : Bool) :
    oddLift5 S b (oddC5 S) =
      (if b then (-Complex.I) else Complex.I) • (matE 0 0 : Matrix (Fin 4) (Fin 4) ℂ) := by
  have hc := odd5_kc_lifts S b
  rw [oddC5, mul_assoc, map_mul, odd5_T_lifts, hc, mul_smul_comm,
    (isIdempotentElem_matE (0 : Fin 4)).eq]
  cases b <;> simp [gCast_I, gCast_neg_I]

private lemma odd5_sub_lifts {p q : ℕ} (S : OddComplex4Spec p q) :
    (oddLift5 S false (oddT5₁ S) = matE 0 0 ∧ oddLift5 S true (oddT5₁ S) = 0) ∧
      (oddLift5 S false (oddT5₂ S) = 0 ∧ oddLift5 S true (oddT5₂ S) = matE 0 0) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  all_goals
    first | rw [oddT5₁, map_smul, map_sub, map_smul, odd5_T_lifts, odd5_c_lifts]
          | rw [oddT5₂, map_smul, map_add, map_smul, odd5_T_lifts, odd5_c_lifts]
    ext r s; fin_cases r <;> fin_cases s <;> simp [matE_apply, Complex.I_mul_I]
  · norm_num
  · norm_num

private lemma odd5_basis_lifts {p q : ℕ} (S : OddComplex4Spec p q) (b : Bool) :
    oddLift5 S b (oddB5 S 0) = matE 0 0 ∧
      oddLift5 S b (oddB5 S 1) = (if b then (-Complex.I) else Complex.I) • matE 0 0 ∧
      oddLift5 S b (oddB5 S 2) = matE 1 0 ∧
      oddLift5 S b (oddB5 S 3) = (if b then (-Complex.I) else Complex.I) • matE 1 0 ∧
      oddLift5 S b (oddB5 S 4) = matE 2 0 ∧
      oddLift5 S b (oddB5 S 5) = (if b then Complex.I else (-Complex.I)) • matE 2 0 ∧
      oddLift5 S b (oddB5 S 6) = matE 3 0 ∧
      oddLift5 S b (oddB5 S 7) = (if b then Complex.I else (-Complex.I)) • matE 3 0 := by
  have h0 : oddLift5 S b (oddB5 S 0) = matE 0 0 := odd5_T_lifts S b
  have h1 : oddLift5 S b (oddB5 S 1) = (if b then (-Complex.I) else Complex.I) • matE 0 0 := by
    dsimp [oddB5]; rw [odd5_kc_lifts]; cases b <;> simp [gCast_I, gCast_neg_I]
  have h2 : oddLift5 S b (oddB5 S 2) = matE 1 0 := by
    dsimp [oddB5]; rw [← gCast_I]
    rw [monoLift_smul_gen_mul_matE (oddLift5 S b) (oddLift5_gen S b) (odd5_T_lifts S b) (0, 1)
      (oddE5 S.hpq 1) (gSingle 1) (fun r ↦ by simpa only [oddE5_cast] using S.he1 b r)]
    rw [colMat_ext fun r ↦ (pi_single_eq_gauss 1 r).symm, ← matE_eq_colMat]
  have h3 : oddLift5 S b (oddB5 S 3) = (if b then (-Complex.I) else Complex.I) • matE 1 0 := by
    have hmul : oddB5 S 3 = (Complex.I • complexGen p q (oddE5 S.hpq 1)) * oddB5 S 1 := by
      dsimp [oddB5]
      rw [complexBlade_triple (oddE5_lt S.hpq (by decide : (1 : Fin 5) < 3))
        (oddE5_lt S.hpq (by decide : (3 : Fin 5) < 4)),
        mul_assoc (complexGen p q (oddE5 S.hpq 1)),
        ← complexBlade_pair (oddE5_lt S.hpq (by decide : (3 : Fin 5) < 4))]
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc, mul_comm Complex.I]
    have h2' : oddLift5 S b (Complex.I • complexGen p q (oddE5 S.hpq 1)) * matE 0 0 = matE 1 0 := by
      have hh := h2; dsimp [oddB5] at hh; rwa [map_mul, odd5_T_lifts] at hh
    rw [hmul, map_mul, h1, mul_smul_comm, h2']
  have h4 : oddLift5 S b (oddB5 S 4) = matE 2 0 := by
    dsimp [oddB5]; rw [← gCast_I]
    rw [monoLift_smul_gen_mul_matE (oddLift5 S b) (oddLift5_gen S b) (odd5_T_lifts S b) (0, 1)
      (oddE5 S.hpq 3) (gSingle 2) (fun r ↦ by simpa only [oddE5_cast] using S.he3 b r)]
    rw [colMat_ext fun r ↦ (pi_single_eq_gauss 2 r).symm, ← matE_eq_colMat]
  have h5 : oddLift5 S b (oddB5 S 5) = (if b then Complex.I else (-Complex.I)) • matE 2 0 := by
    dsimp [oddB5]
    rw [monoLift_smul_gen_mul_matE (oddLift5 S b) (oddLift5_gen S b) (odd5_T_lifts S b) S.a₅G
      (oddE5 S.hpq 4) _ (fun r ↦ by simpa only [oddE5_cast] using S.he4 b r),
      colMat_gScale_single]
    cases b <;> simp [gCast_I, gCast_neg_I]
  have h6 : oddLift5 S b (oddB5 S 6) = matE 3 0 := by
    dsimp [oddB5]; rw [← one_smul ℂ (complexBlade p q {oddE5 S.hpq 1, oddE5 S.hpq 3}), ← gCast_one]
    rw [monoLift_smul_pair_mul_matE (oddLift5 S b) (oddLift5_gen S b) (odd5_T_lifts S b) (1, 0)
      (oddE5_lt S.hpq (by decide : (1 : Fin 5) < 3)) (gSingle 3)
      (fun r ↦ by simpa only [oddE5_cast] using S.he13 b r)]
    rw [colMat_ext fun r ↦ (pi_single_eq_gauss 3 r).symm, ← matE_eq_colMat]
  have h7 : oddLift5 S b (oddB5 S 7) = (if b then Complex.I else (-Complex.I)) • matE 3 0 := by
    dsimp [oddB5]
    rw [monoLift_smul_pair_mul_matE (oddLift5 S b) (oddLift5_gen S b) (odd5_T_lifts S b) S.a₂₅G
      (oddE5_lt S.hpq (by decide : (1 : Fin 5) < 4)) _
      (fun r ↦ by simpa only [oddE5_cast] using S.he14 b r), colMat_gScale_single]
    cases b <;> simp [gCast_I, gCast_neg_I]
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩

private noncomputable def oddAlgEquiv5 {p q : ℕ} (S : OddComplex4Spec p q) :
    ComplexCl p q ≃ₐ[ℂ] Matrix (Fin 4) (Fin 4) ℂ × Matrix (Fin 4) (Fin 4) ℂ :=
  have hsub := odd5_sub_lifts S
  have hl0 : ∀ b, oddLift5 S b (Complex.I • complexGen p q (oddE5 S.hpq 1)) * matE 0 0 =
      matE 1 0 := fun b ↦ by
    have h := (odd5_basis_lifts S b).2.2.1
    dsimp [oddB5] at h; rwa [map_mul, odd5_T_lifts] at h
  have hl2 : ∀ b, oddLift5 S b (Complex.I • complexGen p q (oddE5 S.hpq 3)) * matE 0 0 =
      matE 2 0 := fun b ↦ by
    have h := (odd5_basis_lifts S b).2.2.2.2.1
    dsimp [oddB5] at h; rwa [map_mul, odd5_T_lifts] at h
  have hl3 : ∀ b, oddLift5 S b (complexBlade p q {oddE5 S.hpq 1, oddE5 S.hpq 3}) * matE 0 0 =
      matE 3 0 := fun b ↦ by
    have h := (odd5_basis_lifts S b).2.2.2.2.2.2.1
    dsimp [oddB5] at h; rwa [map_mul, odd5_T_lifts] at h
  complexClProdAlgEquivOfColSpan 0 (oddLift5 S false) (oddLift5 S true)
    (by rw [S.hpq]; norm_num) (oddLift5_adj S false) (oddLift5_adj S true)
    (colSpan_prod_of_basis_complex 0 (oddLift5 S false) (oddLift5 S true)
      ![oddT5₁ S, (Complex.I • complexGen p q (oddE5 S.hpq 1)) * oddT5₁ S,
        (Complex.I • complexGen p q (oddE5 S.hpq 3)) * oddT5₁ S,
        complexBlade p q {oddE5 S.hpq 1, oddE5 S.hpq 3} * oddT5₁ S]
      ![oddT5₂ S, (Complex.I • complexGen p q (oddE5 S.hpq 1)) * oddT5₂ S,
        (Complex.I • complexGen p q (oddE5 S.hpq 3)) * oddT5₂ S,
        complexBlade p q {oddE5 S.hpq 1, oddE5 S.hpq 3} * oddT5₂ S]
      (fun i ↦ by
        fin_cases i
        · exact ⟨hsub.1.1.trans (matE_eq_colMat 0 0), hsub.1.2⟩
        · exact ⟨by dsimp; rw [map_mul, hsub.1.1, hl0 false, matE_eq_colMat 1 0],
            by dsimp; rw [map_mul, hsub.1.2, mul_zero]⟩
        · exact ⟨by dsimp; rw [map_mul, hsub.1.1, hl2 false, matE_eq_colMat 2 0],
            by dsimp; rw [map_mul, hsub.1.2, mul_zero]⟩
        · exact ⟨by dsimp; rw [map_mul, hsub.1.1, hl3 false, matE_eq_colMat 3 0],
            by dsimp; rw [map_mul, hsub.1.2, mul_zero]⟩)
      (fun i ↦ by
        fin_cases i
        · exact ⟨hsub.2.1, hsub.2.2.trans (matE_eq_colMat 0 0)⟩
        · exact ⟨by dsimp; rw [map_mul, hsub.2.1, mul_zero],
            by dsimp; rw [map_mul, hsub.2.2, hl0 true, matE_eq_colMat 1 0]⟩
        · exact ⟨by dsimp; rw [map_mul, hsub.2.1, mul_zero],
            by dsimp; rw [map_mul, hsub.2.2, hl2 true, matE_eq_colMat 2 0]⟩
        · exact ⟨by dsimp; rw [map_mul, hsub.2.1, mul_zero],
            by dsimp; rw [map_mul, hsub.2.2, hl3 true, matE_eq_colMat 3 0]⟩))

private lemma oddAlgEquiv5_apply {p q : ℕ} (S : OddComplex4Spec p q) (x : ComplexCl p q) :
    oddAlgEquiv5 S x = (oddLift5 S false x, oddLift5 S true x) :=
  complexClProdAlgEquivOfColSpan_apply 0 (oddLift5 S false) (oddLift5 S true) _ _ _ _ x

private lemma oddAlgEquiv5_gen {p q : ℕ} (S : OddComplex4Spec p q) (i : Fin (p + q)) :
    oddAlgEquiv5 S (complexGen p q i) =
      (monoMat (oddSigma4 (Fin.cast S.hpq i)) (fun r ↦ gCast (S.cG false (Fin.cast S.hpq i) r)),
        monoMat (oddSigma4 (Fin.cast S.hpq i))
          (fun r ↦ gCast (S.cG true (Fin.cast S.hpq i) r))) := by
  rw [oddAlgEquiv5_apply, oddLift5_gen, oddLift5_gen]

private lemma odd5_subIdemp_summary {p q : ℕ} (S : OddComplex4Spec p q) :
    IsIdempotentElem (oddT5 S) ∧ IsIdempotentElem (oddT5₁ S) ∧ IsIdempotentElem (oddT5₂ S) ∧
      TauCeti.IsPrimitiveIdempotent (oddT5₁ S) ∧ TauCeti.IsPrimitiveIdempotent (oddT5₂ S) ∧
      oddAlgEquiv5 S (oddT5 S) = (matE 0 0, matE 0 0) ∧
      oddAlgEquiv5 S (oddT5₁ S) = (matE 0 0, 0) ∧
      oddAlgEquiv5 S (oddT5₂ S) = (0, matE 0 0) := by
  have hsub := odd5_sub_lifts S
  have heT : oddAlgEquiv5 S (oddT5 S) = (matE 0 0, matE 0 0) := by
    rw [oddAlgEquiv5_apply]; exact Prod.ext (odd5_T_lifts S false) (odd5_T_lifts S true)
  have heT₁ : oddAlgEquiv5 S (oddT5₁ S) = (matE 0 0, 0) := by
    rw [oddAlgEquiv5_apply]; exact Prod.ext hsub.1.1 hsub.1.2
  have heT₂ : oddAlgEquiv5 S (oddT5₂ S) = (0, matE 0 0) := by
    rw [oddAlgEquiv5_apply]; exact Prod.ext hsub.2.1 hsub.2.2
  exact ⟨(oddAlgEquiv5 S).injective <| by
      rw [map_mul, heT, Prod.mk_mul_mk, (isIdempotentElem_matE (0 : Fin 4)).eq],
    (oddAlgEquiv5 S).injective <| by
      rw [map_mul, heT₁, Prod.mk_mul_mk, (isIdempotentElem_matE (0 : Fin 4)).eq, mul_zero],
    (oddAlgEquiv5 S).injective <| by
      rw [map_mul, heT₂, Prod.mk_mul_mk, (isIdempotentElem_matE (0 : Fin 4)).eq, mul_zero],
    isPrimitiveIdempotent_of_algEquiv_prod_matE 0 (oddAlgEquiv5 S) heT₁,
    isPrimitiveIdempotent_of_algEquiv_prod_matE_snd 0 (oddAlgEquiv5 S) heT₂,
    heT, heT₁, heT₂⟩

private lemma odd5_corner_summary {p q : ℕ} (S : OddComplex4Spec p q) :
    oddT5 S * 1 * oddT5 S = oddT5 S ∧
      oddC5 S = (gCast S.kG • complexBlade p q {oddE5 S.hpq 3, oddE5 S.hpq 4}) * oddT5 S ∧
      blockDiagAlgHom ℂ 4 (oddAlgEquiv5 S (oddT5 S * 1 * oddT5 S)) =
        (matE 0 0 : Matrix (Fin 8) (Fin 8) ℂ) + matE 4 4 ∧
      blockDiagAlgHom ℂ 4 (oddAlgEquiv5 S (oddC5 S)) =
        Complex.I • (matE 0 0 : Matrix (Fin 8) (Fin 8) ℂ) - Complex.I • matE 4 4 := by
  have hsum := odd5_subIdemp_summary S
  have h1 : oddT5 S * 1 * oddT5 S = oddT5 S := by rw [mul_one]; exact hsum.1.eq
  have hec : oddAlgEquiv5 S (oddC5 S) = (Complex.I • matE 0 0, (-Complex.I) • matE 0 0) := by
    rw [oddAlgEquiv5_apply, odd5_c_lifts, odd5_c_lifts]; simp
  have hekc :
      oddAlgEquiv5 S ((gCast S.kG • complexBlade p q {oddE5 S.hpq 3, oddE5 S.hpq 4}) *
        oddT5 S) = (Complex.I • matE 0 0, (-Complex.I) • matE 0 0) := by
    rw [oddAlgEquiv5_apply]; exact Prod.ext (odd5_basis_lifts S false).2.1
      (odd5_basis_lifts S true).2.1
  exact ⟨h1, (oddAlgEquiv5 S).injective (hec.trans hekc.symm),
    by rw [h1, hsum.2.2.2.2.2.1, matE_eq_colMat 0 0, blockDiagAlgHom_colMat_four]; simp,
    by rw [hec, matE_eq_colMat 0 0, smul_colMat, smul_colMat, blockDiagAlgHom_colMat_four]
       simp [sub_eq_add_neg]⟩

private lemma odd5_ideal_and_spinor_summary {p q : ℕ} (S : OddComplex4Spec p q) :
    LinearIndependent ℂ (oddB5 S) ∧
      Submodule.span ℂ (Set.range (oddB5 S)) =
        (Ideal.span {oddT5 S} : Ideal (ComplexCl p q)).restrictScalars ℂ ∧
      (Ideal.span {oddT5 S, (Complex.I • complexGen p q (oddE5 S.hpq 1)) * oddT5 S,
        (Complex.I • complexGen p q (oddE5 S.hpq 3)) * oddT5 S,
        complexBlade p q {oddE5 S.hpq 1, oddE5 S.hpq 3} * oddT5 S} :
        Ideal (ComplexCl p q)) = Ideal.span {oddT5 S} ∧
      (oddB5 S 0 * oddC5 S = oddB5 S 1 ∧
        oddB5 S 2 * (oddT5 S * 1 * oddT5 S) = oddB5 S 2 ∧ oddB5 S 2 * oddC5 S = oddB5 S 3 ∧
        oddB5 S 4 * (oddT5 S * 1 * oddT5 S) = oddB5 S 4 ∧ oddB5 S 4 * oddC5 S = -(oddB5 S 5) ∧
        oddB5 S 6 * (oddT5 S * 1 * oddT5 S) = oddB5 S 6 ∧ oddB5 S 6 * oddC5 S = -(oddB5 S 7)) ∧
      (∀ s : Fin 8 → ℂ,
        blockDiagAlgHom ℂ 4 (oddAlgEquiv5 S (∑ i : Fin 8, s i • oddB5 S i)) =
          (s 0 + Complex.I * s 1) • (matE 0 0 : Matrix (Fin 8) (Fin 8) ℂ) +
            (s 2 + Complex.I * s 3) • matE 1 0 +
            (s 4 - Complex.I * s 5) • matE 2 0 +
            (s 6 - Complex.I * s 7) • matE 3 0 +
            (s 0 - Complex.I * s 1) • matE 4 4 +
            (s 2 - Complex.I * s 3) • matE 5 4 +
            (s 4 + Complex.I * s 5) • matE 6 4 +
            (s 6 + Complex.I * s 7) • matE 7 4) ∧
      (∀ s : Fin 8 → ℂ,
        complexSpinorNormSq p q (∑ i : Fin 8, s i • oddB5 S i) =
          (4⁻¹ : ℂ) * ∑ i : Fin 8, (Complex.normSq (s i) : ℂ)) := by
  have hsum := odd5_subIdemp_summary S
  have hcor := odd5_corner_summary S
  have hf := odd5_basis_lifts S false
  have ht := odd5_basis_lifts S true
  simp only [Bool.false_eq_true, ↓reduceIte] at hf ht
  have hB : ∀ i : Fin 8, oddAlgEquiv5 S (oddB5 S i) =
      match i with
      | 0 => (matE 0 0, matE 0 0)
      | 1 => (Complex.I • matE 0 0, (-Complex.I) • matE 0 0)
      | 2 => (matE 1 0, matE 1 0)
      | 3 => (Complex.I • matE 1 0, (-Complex.I) • matE 1 0)
      | 4 => (matE 2 0, matE 2 0)
      | 5 => ((-Complex.I) • matE 2 0, Complex.I • matE 2 0)
      | 6 => (matE 3 0, matE 3 0)
      | 7 => ((-Complex.I) • matE 3 0, Complex.I • matE 3 0) := fun i ↦ by
    fin_cases i <;> rw [oddAlgEquiv5_apply]
    · exact Prod.ext hf.1 ht.1
    · exact Prod.ext hf.2.1 ht.2.1
    · exact Prod.ext hf.2.2.1 ht.2.2.1
    · exact Prod.ext hf.2.2.2.1 ht.2.2.2.1
    · exact Prod.ext hf.2.2.2.2.1 ht.2.2.2.2.1
    · exact Prod.ext hf.2.2.2.2.2.1 ht.2.2.2.2.2.1
    · exact Prod.ext hf.2.2.2.2.2.2.1 ht.2.2.2.2.2.2.1
    · exact Prod.ext hf.2.2.2.2.2.2.2 ht.2.2.2.2.2.2.2
  have hsp : ∀ s : Fin 8 → ℂ,
      oddAlgEquiv5 S (∑ i : Fin 8, s i • oddB5 S i) =
        (colMat 0 ![s 0 + Complex.I * s 1, s 2 + Complex.I * s 3,
            s 4 - Complex.I * s 5, s 6 - Complex.I * s 7],
          colMat 0 ![s 0 - Complex.I * s 1, s 2 - Complex.I * s 3,
            s 4 + Complex.I * s 5, s 6 + Complex.I * s 7]) := fun s ↦ by
    rw [map_sum, Fin.sum_univ_eight]
    simp only [map_smul, hB 0, hB 1, hB 2, hB 3, hB 4, hB 5, hB 6, hB 7, Prod.smul_mk,
      Prod.mk_add_mk, matE_eq_colMat, smul_colMat, colMat_add]
    refine Prod.ext (colMat_ext fun r ↦ ?_) (colMat_ext fun r ↦ ?_) <;>
      fin_cases r <;> simp <;> ring
  have hli : LinearIndependent ℂ (oddB5 S) := by
    refine Fintype.linearIndependent_iff.mpr fun g hg ↦ ?_
    have h0 := congrArg (oddAlgEquiv5 S) hg
    rw [hsp g, map_zero] at h0
    have hc1 := colMat_injective 0 ((Prod.ext_iff.mp h0).1.trans (colMat_zero 0).symm)
    have hc2 := colMat_injective 0 ((Prod.ext_iff.mp h0).2.trans (colMat_zero 0).symm)
    have hp0 := eq_zero_of_add_sub_I (congrFun hc1 0) (congrFun hc2 0)
    have hp1 := eq_zero_of_add_sub_I (congrFun hc1 1) (congrFun hc2 1)
    have hp2 := eq_zero_of_add_sub_I (congrFun hc2 2) (congrFun hc1 2)
    have hp3 := eq_zero_of_add_sub_I (congrFun hc2 3) (congrFun hc1 3)
    intro i; fin_cases i
    · exact hp0.1
    · exact hp0.2
    · exact hp1.1
    · exact hp1.2
    · exact hp2.1
    · exact hp2.2
    · exact hp3.1
    · exact hp3.2
  have hmem : ∀ i : Fin 8, oddB5 S i ∈ (Ideal.span {oddT5 S} : Ideal (ComplexCl p q)) := fun i ↦ by
    fin_cases i <;>
      first | exact Ideal.subset_span rfl | exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  have hdim : Module.finrank ℂ (Ideal.span {oddT5 S} : Ideal (ComplexCl p q)) = 8 := by
    have htr : CliffordAlgebra.scalarTrace ((TauCeti.realCliffordForm p q).baseChange ℂ)
        (oddT5 S) = (2 : ℂ)⁻¹ ^ 2 := by
      rw [oddT5, ← complexBlade_singleton, ← one_smul ℂ (complexBlade p q {oddE5 S.hpq 0})]
      refine scalarTrace_involutionCube_two_tt 1 Complex.I (by simp) (by simp) (fun h ↦ ?_)
      have hmem0 := Finset.ext_iff.mp h (oddE5 S.hpq 0)
      simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert,
        Finset.notMem_empty, iff_false] at hmem0
      exact hmem0 (Or.inl ⟨by simp, by
        simp [oddE5_ne S.hpq (by decide : (0 : Fin 5) ≠ 1),
          oddE5_ne S.hpq (by decide : (0 : Fin 5) ≠ 2)]⟩)
    simpa [S.hpq] using finrank_span_complexCl_of_scalarTrace (p := p) (q := q) (k := 2)
      (by rw [S.hpq]; omega) hsum.1 htr
  have hid : (Ideal.span {oddT5 S, (Complex.I • complexGen p q (oddE5 S.hpq 1)) * oddT5 S,
      (Complex.I • complexGen p q (oddE5 S.hpq 3)) * oddT5 S,
      complexBlade p q {oddE5 S.hpq 1, oddE5 S.hpq 3} * oddT5 S} :
      Ideal (ComplexCl p q)) = Ideal.span {oddT5 S} := le_antisymm
    (Ideal.span_le.mpr fun x hx ↦ by
      rcases hx with rfl | rfl | rfl | rfl
      · exact Ideal.subset_span rfl
      · exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
      · exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
      · exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.subset_span (Set.mem_insert _ _))))
  have hrc : oddB5 S 0 * oddC5 S = oddB5 S 1 ∧
      oddB5 S 2 * (oddT5 S * 1 * oddT5 S) = oddB5 S 2 ∧ oddB5 S 2 * oddC5 S = oddB5 S 3 ∧
      oddB5 S 4 * (oddT5 S * 1 * oddT5 S) = oddB5 S 4 ∧ oddB5 S 4 * oddC5 S = -(oddB5 S 5) ∧
      oddB5 S 6 * (oddT5 S * 1 * oddT5 S) = oddB5 S 6 ∧ oddB5 S 6 * oddC5 S = -(oddB5 S 7) := by
    have hec : oddAlgEquiv5 S (oddC5 S) = (Complex.I • matE 0 0, (-Complex.I) • matE 0 0) :=
      hcor.2.1 ▸ hB 1
    have hmul0 : ∀ m : Fin 4, (matE m 0 : Matrix (Fin 4) (Fin 4) ℂ) * matE 0 0 = matE m 0 :=
      fun m ↦ by rw [matE_def, matE_def, Matrix.single_mul_single_same, mul_one]
    have h2 : oddB5 S 2 * (oddT5 S * 1 * oddT5 S) = oddB5 S 2 := by
      rw [hcor.1]; dsimp [oddB5]; rw [mul_assoc, hsum.1.eq]
    have h4 : oddB5 S 4 * (oddT5 S * 1 * oddT5 S) = oddB5 S 4 := by
      rw [hcor.1]; dsimp [oddB5]; rw [mul_assoc, hsum.1.eq]
    have h6 : oddB5 S 6 * (oddT5 S * 1 * oddT5 S) = oddB5 S 6 := by
      rw [hcor.1]; dsimp [oddB5]; rw [mul_assoc, hsum.1.eq]
    refine ⟨(oddAlgEquiv5 S).injective ?_, h2, (oddAlgEquiv5 S).injective ?_, h4,
        (oddAlgEquiv5 S).injective ?_, h6, (oddAlgEquiv5 S).injective ?_⟩ <;>
      simp [map_mul, map_neg, hB 0, hB 1, hB 2, hB 3, hB 4, hB 5, hB 6, hB 7, hec, hmul0]
  have hnorm : ∀ s : Fin 8 → ℂ, complexSpinorNormSq p q (∑ i : Fin 8, s i • oddB5 S i) =
      (4⁻¹ : ℂ) * ∑ i : Fin 8, (Complex.normSq (s i) : ℂ) := fun s ↦ by
    have htrT : CliffordAlgebra.scalarTrace ((TauCeti.realCliffordForm p q).baseChange ℂ)
        (oddT5 S) = (2 : ℂ)⁻¹ ^ 2 := by
      rw [oddT5, ← complexBlade_singleton, ← one_smul ℂ (complexBlade p q {oddE5 S.hpq 0})]
      refine scalarTrace_involutionCube_two_tt 1 Complex.I (by simp) (by simp) (fun h ↦ ?_)
      have hmem0 := Finset.ext_iff.mp h (oddE5 S.hpq 0)
      simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert,
        Finset.notMem_empty, iff_false] at hmem0
      exact hmem0 (Or.inl ⟨by simp, by
        simp [oddE5_ne S.hpq (by decide : (0 : Fin 5) ≠ 1),
          oddE5_ne S.hpq (by decide : (0 : Fin 5) ≠ 2)]⟩)
    have hne : ∀ s' : Finset (Fin (p + q)),
        (∀ x ∈ s', x = oddE5 S.hpq 0 ∨ x = oddE5 S.hpq 1 ∨ x = oddE5 S.hpq 2) →
        ({oddE5 S.hpq 3, oddE5 S.hpq 4} : Finset (Fin (p + q))) ∆ s' ≠ ∅ := by
      intro s' hs' h
      have h3 := Finset.ext_iff.mp h (oddE5 S.hpq 3)
      simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton,
        Finset.notMem_empty, iff_false] at h3
      have h3s : oddE5 S.hpq 3 ∈ s' := by
        by_contra hn
        exact h3 (Or.inl ⟨by simp, hn⟩)
      rcases hs' _ h3s with he | he | he
      · exact oddE5_ne S.hpq (by decide : (3 : Fin 5) ≠ 0) he
      · exact oddE5_ne S.hpq (by decide : (3 : Fin 5) ≠ 1) he
      · exact oddE5_ne S.hpq (by decide : (3 : Fin 5) ≠ 2) he
    have htrc : CliffordAlgebra.scalarTrace ((TauCeti.realCliffordForm p q).baseChange ℂ)
        (oddC5 S) = 0 := by
      rw [hcor.2.1, oddT5, ← complexBlade_singleton,
        ← one_smul ℂ (complexBlade p q {oddE5 S.hpq 0})]
      refine odd_scalarTrace_blade_mul_two_factors 1 Complex.I (gCast S.kG) (by simp)
        (hne _ fun x hx ↦ Or.inl (Finset.mem_singleton.mp hx))
        (hne _ fun x hx ↦ by
          rcases Finset.mem_insert.mp hx with rfl | h'
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Finset.mem_singleton.mp h')))
        (hne _ fun x hx ↦ by
          rcases Finset.mem_symmDiff.mp hx with ⟨hx, _⟩ | ⟨hx, _⟩
          · exact Or.inl (Finset.mem_singleton.mp hx)
          · rcases Finset.mem_insert.mp hx with rfl | h'
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Finset.mem_singleton.mp h')))
    have htr₁ : CliffordAlgebra.scalarTrace ((TauCeti.realCliffordForm p q).baseChange ℂ)
        (oddT5₁ S) = (2 : ℂ)⁻¹ ^ (2 + 1) := by
      rw [oddT5₁, map_smul, map_sub, map_smul, htrT, htrc]; norm_num
    have htr₂ : CliffordAlgebra.scalarTrace ((TauCeti.realCliffordForm p q).baseChange ℂ)
        (oddT5₂ S) = (2 : ℂ)⁻¹ ^ (2 + 1) := by
      rw [oddT5₂, map_smul, map_add, map_smul, htrT, htrc]; norm_num
    have hsub := odd5_sub_lifts S
    have hsp' := hsp s
    rw [oddAlgEquiv5_apply] at hsp'
    have hval := complexSpinorNormSq_odd_of_colMat (oddLift5 S false) (oddLift5 S true)
      (fun x y h ↦ (oddAlgEquiv5 S).injective (by simpa [oddAlgEquiv5_apply] using h))
      (oddLift5_adj S false) (oddLift5_adj S true) hsub.1 hsub.2 htr₁ htr₂ (Prod.ext_iff.mp hsp')
    rw [hval, Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_eight]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hgroup :
        (Complex.normSq (s 0 + Complex.I * s 1) : ℂ) +
            Complex.normSq (s 2 + Complex.I * s 3) +
            Complex.normSq (s 4 - Complex.I * s 5) +
            Complex.normSq (s 6 - Complex.I * s 7) +
            (Complex.normSq (s 0 - Complex.I * s 1) +
            Complex.normSq (s 2 - Complex.I * s 3) +
            Complex.normSq (s 4 + Complex.I * s 5) +
            Complex.normSq (s 6 + Complex.I * s 7)) =
          ((Complex.normSq (s 0 + Complex.I * s 1) : ℂ) +
              Complex.normSq (s 0 - Complex.I * s 1)) +
            ((Complex.normSq (s 2 + Complex.I * s 3) : ℂ) +
              Complex.normSq (s 2 - Complex.I * s 3)) +
            ((Complex.normSq (s 4 + Complex.I * s 5) : ℂ) +
              Complex.normSq (s 4 - Complex.I * s 5)) +
            ((Complex.normSq (s 6 + Complex.I * s 7) : ℂ) +
              Complex.normSq (s 6 - Complex.I * s 7)) := by ring
    rw [hgroup, odd_polarize_normSq (s 0) (s 1), odd_polarize_normSq (s 2) (s 3),
      odd_polarize_normSq (s 4) (s 5), odd_polarize_normSq (s 6) (s 7)]
    ring
  refine ⟨hli, ideal_span_eq_of_linearIndependent (oddT5 S) (oddB5 S) hmem hli hdim, hid, hrc,
    fun s ↦ by rw [hsp s, blockDiagAlgHom_colMat_four]; simp [add_assoc], hnorm⟩

/-! ### $\mathbb{C} \otimes_{\mathbb{R}} Cl_{5,0} [\mathbb{C}(4) \oplus \mathbb{C}(4)]$ -/

private def ccl50Spec : OddComplex4Spec 5 0 where
  hpq := rfl
  w := ![1, 1, 1, 1, 1]
  hw := by decide
  cG b := if b then
    ![![(1, 0), (-1, 0), (-1, 0), (1, 0)],
      ![(0, 1), (0, -1), (0, -1), (0, 1)],
      ![(-1, 0), (-1, 0), (1, 0), (1, 0)],
      ![(0, 1), (0, 1), (0, -1), (0, -1)],
      ![(-1, 0), (-1, 0), (-1, 0), (-1, 0)]]
  else
    ![![(1, 0), (-1, 0), (-1, 0), (1, 0)],
      ![(0, 1), (0, -1), (0, -1), (0, 1)],
      ![(-1, 0), (-1, 0), (1, 0), (1, 0)],
      ![(0, 1), (0, 1), (0, -1), (0, -1)],
      ![(1, 0), (1, 0), (1, 0), (1, 0)]]
  hsq := by decide
  hanti := by decide
  hadj := by decide
  kG := (1, 0)
  a₅G := (0, -1)
  a₂₅G := (-1, 0)
  hT := by decide
  hc := by decide
  he1 := by decide
  he3 := by decide
  he4 := by decide
  he13 := by decide
  he14 := by decide

/-- Row 1 idempotent cube of four mutually annihilating idempotents in
$\mathbb{C} \otimes_{\mathbb{R}} Cl_{5,0}$. -/
noncomputable def ccl50P (ε : Fin 2 → Bool) : ComplexCl 5 0 :=
  involutionCube ![complexGen 5 0 0, Complex.I • complexBlade 5 0 {1, 2}] ε
theorem ccl50P_def (ε : Fin 2 → Bool) :
    ccl50P ε = involutionCube ![complexGen 5 0 0, Complex.I • complexBlade 5 0 {1, 2}] ε := by
  rfl
theorem completeOrthogonalIdempotents_ccl50P : CompleteOrthogonalIdempotents ccl50P := by
  have hcl : ccl50P =
      involutionCube
        ![gCast (1, 0) • complexBlade 5 0 {0}, gCast (0, 1) • complexBlade 5 0 {1, 2}] := by
    funext ε; rw [ccl50P_def, gCast_one, gCast_I, one_smul, complexBlade_singleton]
  rw [hcl]
  exact completeOrthogonalIdempotents_two
    (complexBlade_smul_sq_one (p := 5) (q := 0) (g := (1, 0)) (s := {0}) (by decide))
    (complexBlade_smul_sq_one (p := 5) (q := 0) (g := (0, 1)) (s := {1, 2}) (by decide))
    (commute_complexBlade_smul (p := 5) (q := 0) (gCast (1, 0)) (gCast (0, 1))
      (s := {0}) (t := {1, 2}) (by decide))

/-- Row 1 minimal left-ideal generator
$t = \frac{1}{4}(1 + \mathbf{e}_1)(1 + \mathrm{i}\mathbf{e}_{23})$ in
$\mathbb{C} \otimes_{\mathbb{R}} Cl_{5,0}$. -/
noncomputable def ccl50T : ComplexCl 5 0 := ccl50P ![true, true]
theorem ccl50T_def : ccl50T = ccl50P ![true, true] := by rfl

/-- Row 1 first primitive sub-idempotent $t_1 = \frac{1}{2}(t - \mathrm{i} t \mathbf{e}_{45} t)$
splitting `ccl50T`. -/
noncomputable def ccl50T₁ : ComplexCl 5 0 :=
  (2⁻¹ : ℂ) • (ccl50T - Complex.I • (ccl50T * complexBlade 5 0 {3, 4} * ccl50T))
/-- Row 1 second primitive sub-idempotent $t_2 = \frac{1}{2}(t + \mathrm{i} t \mathbf{e}_{45} t)$
splitting `ccl50T`. -/
noncomputable def ccl50T₂ : ComplexCl 5 0 :=
  (2⁻¹ : ℂ) • (ccl50T + Complex.I • (ccl50T * complexBlade 5 0 {3, 4} * ccl50T))
theorem ccl50T₁_def :
    ccl50T₁ = (2⁻¹ : ℂ) • (ccl50T - Complex.I • (ccl50T * complexBlade 5 0 {3, 4} * ccl50T)) :=
  by rfl
theorem ccl50T₂_def :
    ccl50T₂ = (2⁻¹ : ℂ) • (ccl50T + Complex.I • (ccl50T * complexBlade 5 0 {3, 4} * ccl50T)) :=
  by rfl

private lemma ccl50T_eq : ccl50T = oddT5 ccl50Spec := by
  change ccl50P ![true, true] = _; rw [ccl50P_def, oddT5]; simp [oddE5]
private lemma ccl50T₁_eq : ccl50T₁ = oddT5₁ ccl50Spec := by
  rw [ccl50T₁_def, oddT5₁, oddC5, ccl50T_eq]; simp [ccl50Spec, oddE5, gCast_one]
private lemma ccl50T₂_eq : ccl50T₂ = oddT5₂ ccl50Spec := by
  rw [ccl50T₂_def, oddT5₂, oddC5, ccl50T_eq]; simp [ccl50Spec, oddE5, gCast_one]

/-- Row 4 canonical $\mathbb{C}$-algebra isomorphism
$\mathbb{C} \otimes_{\mathbb{R}} Cl_{5,0} \simeq_{\mathbb{C}} M_4(\mathbb{C}) \times
M_4(\mathbb{C})$. -/
noncomputable def ccl50AlgEquiv :
    ComplexCl 5 0 ≃ₐ[ℂ] Matrix (Fin 4) (Fin 4) ℂ × Matrix (Fin 4) (Fin 4) ℂ :=
  oddAlgEquiv5 ccl50Spec
private lemma ccl50AlgEquiv_eq (x : ComplexCl 5 0) :
    ccl50AlgEquiv x = oddAlgEquiv5 ccl50Spec x := rfl

theorem isIdempotentElem_ccl50T : IsIdempotentElem ccl50T :=
  ccl50T_eq ▸ (odd5_subIdemp_summary ccl50Spec).1
theorem isIdempotentElem_ccl50T₁ : IsIdempotentElem ccl50T₁ :=
  ccl50T₁_eq ▸ (odd5_subIdemp_summary ccl50Spec).2.1
theorem isIdempotentElem_ccl50T₂ : IsIdempotentElem ccl50T₂ :=
  ccl50T₂_eq ▸ (odd5_subIdemp_summary ccl50Spec).2.2.1
/-- Row 1: `ccl50T₁` and `ccl50T₂` are primitive idempotents in
$\mathbb{C} \otimes_{\mathbb{R}} Cl_{5,0}$. -/
theorem isPrimitiveIdempotent_ccl50T₁ : TauCeti.IsPrimitiveIdempotent ccl50T₁ :=
  ccl50T₁_eq ▸ (odd5_subIdemp_summary ccl50Spec).2.2.2.1
theorem isPrimitiveIdempotent_ccl50T₂ : TauCeti.IsPrimitiveIdempotent ccl50T₂ :=
  ccl50T₂_eq ▸ (odd5_subIdemp_summary ccl50Spec).2.2.2.2.1
@[simp] theorem ccl50AlgEquiv_ccl50T : ccl50AlgEquiv ccl50T = (matE 0 0, matE 0 0) :=
  ccl50T_eq ▸ (odd5_subIdemp_summary ccl50Spec).2.2.2.2.2.1
@[simp] theorem ccl50AlgEquiv_ccl50T₁ : ccl50AlgEquiv ccl50T₁ = (matE 0 0, 0) :=
  ccl50T₁_eq ▸ (odd5_subIdemp_summary ccl50Spec).2.2.2.2.2.2.1
@[simp] theorem ccl50AlgEquiv_ccl50T₂ : ccl50AlgEquiv ccl50T₂ = (0, matE 0 0) :=
  ccl50T₂_eq ▸ (odd5_subIdemp_summary ccl50Spec).2.2.2.2.2.2.2

/-- Row 4 block-diagonal $8 \times 8$ generator matrices for
$\mathbb{C} \otimes_{\mathbb{R}} Cl_{5,0}$. -/
theorem ccl50_blockDiag_gen :
    blockDiagAlgHom ℂ 4 (ccl50AlgEquiv (complexGen 5 0 0)) =
        (matE 0 0 : Matrix (Fin 8) (Fin 8) ℂ) - matE 1 1 - matE 2 2 + matE 3 3 +
          matE 4 4 - matE 5 5 - matE 6 6 + matE 7 7 ∧
      blockDiagAlgHom ℂ 4 (ccl50AlgEquiv (complexGen 5 0 1)) =
        Complex.I • ((matE 0 1 : Matrix (Fin 8) (Fin 8) ℂ) - matE 1 0 - matE 2 3 + matE 3 2 +
          matE 4 5 - matE 5 4 - matE 6 7 + matE 7 6) ∧
      blockDiagAlgHom ℂ 4 (ccl50AlgEquiv (complexGen 5 0 2)) =
        -(matE 0 1 : Matrix (Fin 8) (Fin 8) ℂ) - matE 1 0 + matE 2 3 + matE 3 2 -
          matE 4 5 - matE 5 4 + matE 6 7 + matE 7 6 ∧
      blockDiagAlgHom ℂ 4 (ccl50AlgEquiv (complexGen 5 0 3)) =
        Complex.I • ((matE 0 2 : Matrix (Fin 8) (Fin 8) ℂ) + matE 1 3 - matE 2 0 - matE 3 1 +
          matE 4 6 + matE 5 7 - matE 6 4 - matE 7 5) ∧
      blockDiagAlgHom ℂ 4 (ccl50AlgEquiv (complexGen 5 0 4)) =
        (matE 0 2 : Matrix (Fin 8) (Fin 8) ℂ) + matE 1 3 + matE 2 0 + matE 3 1 -
          matE 4 6 - matE 5 7 - matE 6 4 - matE 7 5 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [ccl50AlgEquiv_eq, oddAlgEquiv5_gen]
  · simpa [ccl50Spec, oddSigma4, gCast_vec4, gCast_one, gCast_neg_one, sub_eq_add_neg,
      add_assoc] using blockDiag_diag4 ![1, -1, -1, 1] ![1, -1, -1, 1]
  · simpa [ccl50Spec, oddSigma4, gCast_vec4, gCast_I, gCast_neg_I, smul_add, smul_sub, smul_neg,
      sub_eq_add_neg, add_assoc] using
      blockDiag_swap12_4 ![Complex.I, -Complex.I, -Complex.I, Complex.I]
        ![Complex.I, -Complex.I, -Complex.I, Complex.I]
  · simpa [ccl50Spec, oddSigma4, gCast_vec4, gCast_one, gCast_neg_one, sub_eq_add_neg,
      add_assoc] using blockDiag_swap12_4 ![-1, -1, 1, 1] ![-1, -1, 1, 1]
  · simpa [ccl50Spec, oddSigma4, gCast_vec4, gCast_I, gCast_neg_I, smul_add, smul_sub, smul_neg,
      sub_eq_add_neg, add_assoc] using
      blockDiag_swap13_4 ![Complex.I, Complex.I, -Complex.I, -Complex.I]
        ![Complex.I, Complex.I, -Complex.I, -Complex.I]
  · simpa [ccl50Spec, oddSigma4, gCast_vec4, gCast_one, gCast_neg_one, sub_eq_add_neg,
      add_assoc] using blockDiag_swap13_4 ![1, 1, 1, 1] ![-1, -1, -1, -1]

/-- Row 2 two-sided corner basis $\{t 1 t, t \mathbf{e}_{45} t\}$ of
$\mathbb{C} \otimes_{\mathbb{R}} Cl_{5,0}$. -/
noncomputable def ccl50CornerBasis : Fin 2 → ComplexCl 5 0 :=
  ![ccl50T * 1 * ccl50T, ccl50T * complexBlade 5 0 {3, 4} * ccl50T]
theorem ccl50CornerBasis_def :
    ccl50CornerBasis = ![ccl50T * 1 * ccl50T, ccl50T * complexBlade 5 0 {3, 4} * ccl50T] := by
  rfl

/-- Row 2 corner ring isomorphism $t (\mathbb{C} \otimes_{\mathbb{R}} Cl_{5,0}) t \simeq
\mathbb{C} \times \mathbb{C}$. -/
noncomputable def ccl50CornerRingEquiv : isIdempotentElem_ccl50T.Corner ≃+* ℂ × ℂ :=
  cornerRingEquivOfMapProdDiagMatE 0 ccl50AlgEquiv.toRingEquiv isIdempotentElem_ccl50T
    ccl50AlgEquiv_ccl50T
@[simp] theorem ccl50CornerRingEquiv_apply (x : isIdempotentElem_ccl50T.Corner) :
    ccl50CornerRingEquiv x = ((ccl50AlgEquiv x.1).1 0 0, (ccl50AlgEquiv x.1).2 0 0) := by rfl

/-- Row 2 corner basis simplifications and $8 \times 8$ block-diagonal matrix images for
$\mathbb{C} \otimes_{\mathbb{R}} Cl_{5,0}$. -/
theorem ccl50_corner_basis :
    ccl50CornerBasis 0 = ccl50T ∧
      ccl50CornerBasis 1 = complexBlade 5 0 {3, 4} * ccl50T ∧
      blockDiagAlgHom ℂ 4 (ccl50AlgEquiv (ccl50CornerBasis 0)) =
        (matE 0 0 : Matrix (Fin 8) (Fin 8) ℂ) + matE 4 4 ∧
      blockDiagAlgHom ℂ 4 (ccl50AlgEquiv (ccl50CornerBasis 1)) =
        Complex.I • (matE 0 0 : Matrix (Fin 8) (Fin 8) ℂ) - Complex.I • matE 4 4 := by
  have hc := odd5_corner_summary ccl50Spec
  rw [oddC5, ← ccl50T_eq] at hc
  simpa [ccl50CornerBasis_def, ccl50AlgEquiv_eq, ccl50Spec, oddE5, gCast_one] using hc

/-- Row 5 eight-element $\mathbb{C}$-basis of the minimal left ideal generated by `ccl50T`. -/
noncomputable def ccl50IdealBasis : Fin 8 → ComplexCl 5 0 :=
  ![ccl50T, complexBlade 5 0 {3, 4} * ccl50T, (Complex.I • complexGen 5 0 1) * ccl50T,
    (Complex.I • complexBlade 5 0 {1, 3, 4}) * ccl50T, (Complex.I • complexGen 5 0 3) * ccl50T,
    ((-Complex.I) • complexGen 5 0 4) * ccl50T, complexBlade 5 0 {1, 3} * ccl50T,
    -(complexBlade 5 0 {1, 4} * ccl50T)]
theorem ccl50IdealBasis_def :
    ccl50IdealBasis =
      ![ccl50T, complexBlade 5 0 {3, 4} * ccl50T, (Complex.I • complexGen 5 0 1) * ccl50T,
        (Complex.I • complexBlade 5 0 {1, 3, 4}) * ccl50T,
        (Complex.I • complexGen 5 0 3) * ccl50T, ((-Complex.I) • complexGen 5 0 4) * ccl50T,
        complexBlade 5 0 {1, 3} * ccl50T, -(complexBlade 5 0 {1, 4} * ccl50T)] := by rfl
private lemma ccl50IdealBasis_eq : ccl50IdealBasis = oddB5 ccl50Spec := by
  ext i; fin_cases i <;>
    simp [ccl50IdealBasis_def, oddB5, ccl50T_eq, ccl50Spec, oddE5, gCast_one, gCast_neg_one,
      gCast_neg_I]

/-- Row 3 linear independence, full left-ideal span, four-element generator equality, and right
corner action producing Row 5 from Row 3 in $\mathbb{C} \otimes_{\mathbb{R}} Cl_{5,0}$. -/
theorem ccl50_ideal_span :
    LinearIndependent ℂ ccl50IdealBasis ∧
      Submodule.span ℂ (Set.range ccl50IdealBasis) =
        (Ideal.span {ccl50T} : Ideal (ComplexCl 5 0)).restrictScalars ℂ ∧
      (Ideal.span {ccl50T, (Complex.I • complexGen 5 0 1) * ccl50T,
        (Complex.I • complexGen 5 0 3) * ccl50T,
        complexBlade 5 0 {1, 3} * ccl50T} : Ideal (ComplexCl 5 0)) = Ideal.span {ccl50T} ∧
      ccl50T * ccl50CornerBasis 0 = ccl50T ∧
      ccl50T * ccl50CornerBasis 1 = complexBlade 5 0 {3, 4} * ccl50T ∧
      ((Complex.I • complexGen 5 0 1) * ccl50T) * ccl50CornerBasis 0 =
        (Complex.I • complexGen 5 0 1) * ccl50T ∧
      ((Complex.I • complexGen 5 0 1) * ccl50T) * ccl50CornerBasis 1 =
        (Complex.I • complexBlade 5 0 {1, 3, 4}) * ccl50T ∧
      ((Complex.I • complexGen 5 0 3) * ccl50T) * ccl50CornerBasis 0 =
        (Complex.I • complexGen 5 0 3) * ccl50T ∧
      ((Complex.I • complexGen 5 0 3) * ccl50T) * ccl50CornerBasis 1 =
        (Complex.I • complexGen 5 0 4) * ccl50T ∧
      (complexBlade 5 0 {1, 3} * ccl50T) * ccl50CornerBasis 0 =
        complexBlade 5 0 {1, 3} * ccl50T ∧
      (complexBlade 5 0 {1, 3} * ccl50T) * ccl50CornerBasis 1 =
        complexBlade 5 0 {1, 4} * ccl50T := by
  have hs := odd5_ideal_and_spinor_summary ccl50Spec
  rw [← ccl50IdealBasis_eq, ← ccl50T_eq] at hs
  rcases hs with ⟨hli, hsp, hid, ⟨h01, h20, h21, h40, h41, h60, h61⟩, _, _⟩
  rw [oddC5, ← ccl50T_eq] at h01 h21 h41 h61
  simp only [ccl50Spec, oddE5, gCast_one, one_smul] at hid h01 h20 h21 h40 h41 h60 h61
  have h5 : -(ccl50IdealBasis 5) = (Complex.I • complexGen 5 0 4) * ccl50T := by
    simp [ccl50IdealBasis_def]
  have h7 : -(ccl50IdealBasis 7) = complexBlade 5 0 {1, 4} * ccl50T := by
    simp [ccl50IdealBasis_def]
  refine ⟨hli, hsp, hid,
    by rw [ccl50_corner_basis.1, isIdempotentElem_ccl50T.eq],
    by rw [ccl50CornerBasis_def]; dsimp; rw [← mul_assoc, ← mul_assoc,
      isIdempotentElem_ccl50T.eq]; exact ccl50_corner_basis.2.1,
    by simpa [ccl50CornerBasis_def, ccl50IdealBasis_def] using h20,
    by simpa [ccl50CornerBasis_def, ccl50IdealBasis_def] using h21,
    by simpa [ccl50CornerBasis_def, ccl50IdealBasis_def] using h40,
    by simpa [ccl50CornerBasis_def, ccl50IdealBasis_def, h5] using h41,
    by simpa [ccl50CornerBasis_def, ccl50IdealBasis_def] using h60,
    by simpa [ccl50CornerBasis_def, ccl50IdealBasis_def, h7] using h61⟩

/-- Row 5 general algebraic spinor $\Psi(s)$ in
$(\mathbb{C} \otimes_{\mathbb{R}} Cl_{5,0}) t$. -/
noncomputable def ccl50Spinor (s : Fin 8 → ℂ) : ComplexCl 5 0 :=
  (s 0 • 1 + s 1 • complexBlade 5 0 {3, 4} + (Complex.I * s 2) • complexGen 5 0 1 +
    (Complex.I * s 3) • complexBlade 5 0 {1, 3, 4} + (Complex.I * s 4) • complexGen 5 0 3 -
    (Complex.I * s 5) • complexGen 5 0 4 + s 6 • complexBlade 5 0 {1, 3} -
    s 7 • complexBlade 5 0 {1, 4}) * ccl50T
theorem ccl50Spinor_def (s : Fin 8 → ℂ) :
    ccl50Spinor s =
      (s 0 • 1 + s 1 • complexBlade 5 0 {3, 4} + (Complex.I * s 2) • complexGen 5 0 1 +
        (Complex.I * s 3) • complexBlade 5 0 {1, 3, 4} + (Complex.I * s 4) • complexGen 5 0 3 -
        (Complex.I * s 5) • complexGen 5 0 4 + s 6 • complexBlade 5 0 {1, 3} -
        s 7 • complexBlade 5 0 {1, 4}) * ccl50T := by rfl
private lemma ccl50Spinor_eq_sum (s : Fin 8 → ℂ) :
    ccl50Spinor s = ∑ i : Fin 8, s i • ccl50IdealBasis i := by
  simp only [ccl50Spinor_def, ccl50IdealBasis_def, Fin.sum_univ_eight, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, sub_eq_add_neg, add_mul, neg_mul, smul_mul_assoc,
    one_mul]
  module

/-- Row 6 block-diagonal $8 \times 8$ spinor matrix expansion of `ccl50Spinor s`. -/
theorem ccl50_blockDiag_spinor (s : Fin 8 → ℂ) :
    blockDiagAlgHom ℂ 4 (ccl50AlgEquiv (ccl50Spinor s)) =
      (s 0 + Complex.I * s 1) • (matE 0 0 : Matrix (Fin 8) (Fin 8) ℂ) +
        (s 2 + Complex.I * s 3) • matE 1 0 + (s 4 - Complex.I * s 5) • matE 2 0 +
        (s 6 - Complex.I * s 7) • matE 3 0 + (s 0 - Complex.I * s 1) • matE 4 4 +
        (s 2 - Complex.I * s 3) • matE 5 4 + (s 4 + Complex.I * s 5) • matE 6 4 +
        (s 6 + Complex.I * s 7) • matE 7 4 := by
  have hs := (odd5_ideal_and_spinor_summary ccl50Spec).2.2.2.2.1 s
  rw [← ccl50IdealBasis_eq, ← ccl50Spinor_eq_sum] at hs
  simpa [ccl50AlgEquiv_eq] using hs

/-- Row 7 squared Hermitian spinor norm
$\langle \widetilde{\Psi}^* \Psi \rangle_0 = \frac{1}{4}\sum_{i=1}^8 |s_i|^2$ in
$\mathbb{C} \otimes_{\mathbb{R}} Cl_{5,0}$. -/
theorem ccl50Spinor_normSq (s : Fin 8 → ℂ) :
    complexSpinorNormSq 5 0 (ccl50Spinor s) =
        CliffordAlgebra.scalarTrace ((TauCeti.realCliffordForm 5 0).baseChange ℂ)
          (CliffordAlgebra.complexConj (TauCeti.realCliffordForm 5 0)
            (CliffordAlgebra.reverse (ccl50Spinor s)) * ccl50Spinor s) ∧
      complexSpinorNormSq 5 0 (ccl50Spinor s) =
        (4⁻¹ : ℂ) * ∑ i : Fin 8, (Complex.normSq (s i) : ℂ) := by
  refine ⟨?_, ?_⟩
  · have hdag := complexDagger_eq_negBlade_reverse (p := 5) (q := 0) Even.zero (ccl50Spinor s)
    rw [negIndexFinset_zero, complexBlade_empty, one_mul, mul_one,
      show 0 * (0 + 1) / 2 = 0 by norm_num, pow_zero, one_smul] at hdag
    rw [complexSpinorNormSq_def, hdag]
  · have hs := (odd5_ideal_and_spinor_summary ccl50Spec).2.2.2.2.2 s
    rwa [← ccl50IdealBasis_eq, ← ccl50Spinor_eq_sum] at hs

/-! ### $\mathbb{C} \otimes_{\mathbb{R}} Cl_{4,1} [\mathbb{C}(4) \oplus \mathbb{C}(4)]$ -/

private def ccl41Spec : OddComplex4Spec 4 1 where
  hpq := rfl
  w := ![1, 1, 1, 1, -1]
  hw := by decide
  cG b := if b then
    ![![(1, 0), (-1, 0), (-1, 0), (1, 0)],
      ![(0, 1), (0, -1), (0, -1), (0, 1)],
      ![(-1, 0), (-1, 0), (1, 0), (1, 0)],
      ![(0, 1), (0, 1), (0, -1), (0, -1)],
      ![(0, 1), (0, 1), (0, 1), (0, 1)]]
  else
    ![![(1, 0), (-1, 0), (-1, 0), (1, 0)],
      ![(0, 1), (0, -1), (0, -1), (0, 1)],
      ![(-1, 0), (-1, 0), (1, 0), (1, 0)],
      ![(0, 1), (0, 1), (0, -1), (0, -1)],
      ![(0, -1), (0, -1), (0, -1), (0, -1)]]
  hsq := by decide
  hanti := by decide
  hadj := by decide
  kG := (0, 1)
  a₅G := (1, 0)
  a₂₅G := (0, -1)
  hT := by decide
  hc := by decide
  he1 := by decide
  he3 := by decide
  he4 := by decide
  he13 := by decide
  he14 := by decide

/-- Row 1 idempotent cube of four mutually annihilating idempotents in
$\mathbb{C} \otimes_{\mathbb{R}} Cl_{4,1}$. -/
noncomputable def ccl41P (ε : Fin 2 → Bool) : ComplexCl 4 1 :=
  involutionCube ![complexGen 4 1 0, Complex.I • complexBlade 4 1 {1, 2}] ε
theorem ccl41P_def (ε : Fin 2 → Bool) :
    ccl41P ε = involutionCube ![complexGen 4 1 0, Complex.I • complexBlade 4 1 {1, 2}] ε := by
  rfl
theorem completeOrthogonalIdempotents_ccl41P : CompleteOrthogonalIdempotents ccl41P := by
  have hcl : ccl41P =
      involutionCube
        ![gCast (1, 0) • complexBlade 4 1 {0}, gCast (0, 1) • complexBlade 4 1 {1, 2}] := by
    funext ε; rw [ccl41P_def, gCast_one, gCast_I, one_smul, complexBlade_singleton]
  rw [hcl]
  exact completeOrthogonalIdempotents_two
    (complexBlade_smul_sq_one (p := 4) (q := 1) (g := (1, 0)) (s := {0}) (by decide))
    (complexBlade_smul_sq_one (p := 4) (q := 1) (g := (0, 1)) (s := {1, 2}) (by decide))
    (commute_complexBlade_smul (p := 4) (q := 1) (gCast (1, 0)) (gCast (0, 1))
      (s := {0}) (t := {1, 2}) (by decide))

/-- Row 1 minimal left-ideal generator
$t = \frac{1}{4}(1 + \mathbf{e}_1)(1 + \mathrm{i}\mathbf{e}_{23})$ in
$\mathbb{C} \otimes_{\mathbb{R}} Cl_{4,1}$. -/
noncomputable def ccl41T : ComplexCl 4 1 := ccl41P ![true, true]
theorem ccl41T_def : ccl41T = ccl41P ![true, true] := by rfl

/-- Row 1 first primitive sub-idempotent
$t_1 = \frac{1}{2}(t - \mathrm{i} t (\mathrm{i}\mathbf{e}_{45}) t)$ splitting `ccl41T`. -/
noncomputable def ccl41T₁ : ComplexCl 4 1 :=
  (2⁻¹ : ℂ) •
    (ccl41T - Complex.I • (ccl41T * (Complex.I • complexBlade 4 1 {3, 4}) * ccl41T))
/-- Row 1 second primitive sub-idempotent
$t_2 = \frac{1}{2}(t + \mathrm{i} t (\mathrm{i}\mathbf{e}_{45}) t)$ splitting `ccl41T`. -/
noncomputable def ccl41T₂ : ComplexCl 4 1 :=
  (2⁻¹ : ℂ) •
    (ccl41T + Complex.I • (ccl41T * (Complex.I • complexBlade 4 1 {3, 4}) * ccl41T))
theorem ccl41T₁_def :
    ccl41T₁ = (2⁻¹ : ℂ) •
      (ccl41T - Complex.I • (ccl41T * (Complex.I • complexBlade 4 1 {3, 4}) * ccl41T)) := by
  rfl
theorem ccl41T₂_def :
    ccl41T₂ = (2⁻¹ : ℂ) •
      (ccl41T + Complex.I • (ccl41T * (Complex.I • complexBlade 4 1 {3, 4}) * ccl41T)) := by
  rfl

private lemma ccl41T_eq : ccl41T = oddT5 ccl41Spec := by
  change ccl41P ![true, true] = _; rw [ccl41P_def, oddT5]; simp [oddE5]
private lemma ccl41T₁_eq : ccl41T₁ = oddT5₁ ccl41Spec := by
  rw [ccl41T₁_def, oddT5₁, oddC5, ccl41T_eq]; simp [ccl41Spec, oddE5, gCast_I]
private lemma ccl41T₂_eq : ccl41T₂ = oddT5₂ ccl41Spec := by
  rw [ccl41T₂_def, oddT5₂, oddC5, ccl41T_eq]; simp [ccl41Spec, oddE5, gCast_I]

/-- Row 4 canonical $\mathbb{C}$-algebra isomorphism
$\mathbb{C} \otimes_{\mathbb{R}} Cl_{4,1} \simeq_{\mathbb{C}} M_4(\mathbb{C}) \times
M_4(\mathbb{C})$. -/
noncomputable def ccl41AlgEquiv :
    ComplexCl 4 1 ≃ₐ[ℂ] Matrix (Fin 4) (Fin 4) ℂ × Matrix (Fin 4) (Fin 4) ℂ :=
  oddAlgEquiv5 ccl41Spec
private lemma ccl41AlgEquiv_eq (x : ComplexCl 4 1) :
    ccl41AlgEquiv x = oddAlgEquiv5 ccl41Spec x := rfl

theorem isIdempotentElem_ccl41T : IsIdempotentElem ccl41T :=
  ccl41T_eq ▸ (odd5_subIdemp_summary ccl41Spec).1
theorem isIdempotentElem_ccl41T₁ : IsIdempotentElem ccl41T₁ :=
  ccl41T₁_eq ▸ (odd5_subIdemp_summary ccl41Spec).2.1
theorem isIdempotentElem_ccl41T₂ : IsIdempotentElem ccl41T₂ :=
  ccl41T₂_eq ▸ (odd5_subIdemp_summary ccl41Spec).2.2.1
/-- Row 1: `ccl41T₁` and `ccl41T₂` are primitive idempotents in
$\mathbb{C} \otimes_{\mathbb{R}} Cl_{4,1}$. -/
theorem isPrimitiveIdempotent_ccl41T₁ : TauCeti.IsPrimitiveIdempotent ccl41T₁ :=
  ccl41T₁_eq ▸ (odd5_subIdemp_summary ccl41Spec).2.2.2.1
theorem isPrimitiveIdempotent_ccl41T₂ : TauCeti.IsPrimitiveIdempotent ccl41T₂ :=
  ccl41T₂_eq ▸ (odd5_subIdemp_summary ccl41Spec).2.2.2.2.1
@[simp] theorem ccl41AlgEquiv_ccl41T : ccl41AlgEquiv ccl41T = (matE 0 0, matE 0 0) :=
  ccl41T_eq ▸ (odd5_subIdemp_summary ccl41Spec).2.2.2.2.2.1
@[simp] theorem ccl41AlgEquiv_ccl41T₁ : ccl41AlgEquiv ccl41T₁ = (matE 0 0, 0) :=
  ccl41T₁_eq ▸ (odd5_subIdemp_summary ccl41Spec).2.2.2.2.2.2.1
@[simp] theorem ccl41AlgEquiv_ccl41T₂ : ccl41AlgEquiv ccl41T₂ = (0, matE 0 0) :=
  ccl41T₂_eq ▸ (odd5_subIdemp_summary ccl41Spec).2.2.2.2.2.2.2

/-- Row 4 block-diagonal $8 \times 8$ generator matrices for
$\mathbb{C} \otimes_{\mathbb{R}} Cl_{4,1}$. -/
theorem ccl41_blockDiag_gen :
    blockDiagAlgHom ℂ 4 (ccl41AlgEquiv (complexGen 4 1 0)) =
        (matE 0 0 : Matrix (Fin 8) (Fin 8) ℂ) - matE 1 1 - matE 2 2 + matE 3 3 +
          matE 4 4 - matE 5 5 - matE 6 6 + matE 7 7 ∧
      blockDiagAlgHom ℂ 4 (ccl41AlgEquiv (complexGen 4 1 1)) =
        Complex.I • ((matE 0 1 : Matrix (Fin 8) (Fin 8) ℂ) - matE 1 0 - matE 2 3 + matE 3 2 +
          matE 4 5 - matE 5 4 - matE 6 7 + matE 7 6) ∧
      blockDiagAlgHom ℂ 4 (ccl41AlgEquiv (complexGen 4 1 2)) =
        -(matE 0 1 : Matrix (Fin 8) (Fin 8) ℂ) - matE 1 0 + matE 2 3 + matE 3 2 -
          matE 4 5 - matE 5 4 + matE 6 7 + matE 7 6 ∧
      blockDiagAlgHom ℂ 4 (ccl41AlgEquiv (complexGen 4 1 3)) =
        Complex.I • ((matE 0 2 : Matrix (Fin 8) (Fin 8) ℂ) + matE 1 3 - matE 2 0 - matE 3 1 +
          matE 4 6 + matE 5 7 - matE 6 4 - matE 7 5) ∧
      blockDiagAlgHom ℂ 4 (ccl41AlgEquiv (complexGen 4 1 4)) =
        Complex.I • (-(matE 0 2 : Matrix (Fin 8) (Fin 8) ℂ) - matE 1 3 - matE 2 0 - matE 3 1 +
          matE 4 6 + matE 5 7 + matE 6 4 + matE 7 5) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [ccl41AlgEquiv_eq, oddAlgEquiv5_gen]
  · simpa [ccl41Spec, oddSigma4, gCast_vec4, gCast_one, gCast_neg_one, sub_eq_add_neg,
      add_assoc] using blockDiag_diag4 ![1, -1, -1, 1] ![1, -1, -1, 1]
  · simpa [ccl41Spec, oddSigma4, gCast_vec4, gCast_I, gCast_neg_I, smul_add, smul_sub, smul_neg,
      sub_eq_add_neg, add_assoc] using
      blockDiag_swap12_4 ![Complex.I, -Complex.I, -Complex.I, Complex.I]
        ![Complex.I, -Complex.I, -Complex.I, Complex.I]
  · simpa [ccl41Spec, oddSigma4, gCast_vec4, gCast_one, gCast_neg_one, sub_eq_add_neg,
      add_assoc] using blockDiag_swap12_4 ![-1, -1, 1, 1] ![-1, -1, 1, 1]
  · simpa [ccl41Spec, oddSigma4, gCast_vec4, gCast_I, gCast_neg_I, smul_add, smul_sub, smul_neg,
      sub_eq_add_neg, add_assoc] using
      blockDiag_swap13_4 ![Complex.I, Complex.I, -Complex.I, -Complex.I]
        ![Complex.I, Complex.I, -Complex.I, -Complex.I]
  · simpa [ccl41Spec, oddSigma4, gCast_vec4, gCast_I, gCast_neg_I, smul_add, smul_sub, smul_neg,
      sub_eq_add_neg, add_assoc] using
      blockDiag_swap13_4 ![-Complex.I, -Complex.I, -Complex.I, -Complex.I]
        ![Complex.I, Complex.I, Complex.I, Complex.I]

/-- Row 2 two-sided corner basis $\{t 1 t, t (\mathrm{i}\mathbf{e}_{45}) t\}$ of
$\mathbb{C} \otimes_{\mathbb{R}} Cl_{4,1}$. -/
noncomputable def ccl41CornerBasis : Fin 2 → ComplexCl 4 1 :=
  ![ccl41T * 1 * ccl41T, ccl41T * (Complex.I • complexBlade 4 1 {3, 4}) * ccl41T]
theorem ccl41CornerBasis_def :
    ccl41CornerBasis =
      ![ccl41T * 1 * ccl41T, ccl41T * (Complex.I • complexBlade 4 1 {3, 4}) * ccl41T] := by
  rfl

/-- Row 2 corner ring isomorphism $t (\mathbb{C} \otimes_{\mathbb{R}} Cl_{4,1}) t \simeq
\mathbb{C} \times \mathbb{C}$. -/
noncomputable def ccl41CornerRingEquiv : isIdempotentElem_ccl41T.Corner ≃+* ℂ × ℂ :=
  cornerRingEquivOfMapProdDiagMatE 0 ccl41AlgEquiv.toRingEquiv isIdempotentElem_ccl41T
    ccl41AlgEquiv_ccl41T
@[simp] theorem ccl41CornerRingEquiv_apply (x : isIdempotentElem_ccl41T.Corner) :
    ccl41CornerRingEquiv x = ((ccl41AlgEquiv x.1).1 0 0, (ccl41AlgEquiv x.1).2 0 0) := by rfl

/-- Row 2 corner basis simplifications and $8 \times 8$ block-diagonal matrix images for
$\mathbb{C} \otimes_{\mathbb{R}} Cl_{4,1}$. -/
theorem ccl41_corner_basis :
    ccl41CornerBasis 0 = ccl41T ∧
      ccl41CornerBasis 1 = (Complex.I • complexBlade 4 1 {3, 4}) * ccl41T ∧
      blockDiagAlgHom ℂ 4 (ccl41AlgEquiv (ccl41CornerBasis 0)) =
        (matE 0 0 : Matrix (Fin 8) (Fin 8) ℂ) + matE 4 4 ∧
      blockDiagAlgHom ℂ 4 (ccl41AlgEquiv (ccl41CornerBasis 1)) =
        Complex.I • (matE 0 0 : Matrix (Fin 8) (Fin 8) ℂ) - Complex.I • matE 4 4 := by
  have hc := odd5_corner_summary ccl41Spec
  rw [oddC5, ← ccl41T_eq] at hc
  simpa [ccl41CornerBasis_def, ccl41AlgEquiv_eq, ccl41Spec, oddE5, gCast_I] using hc

/-- Row 5 eight-element $\mathbb{C}$-basis of the minimal left ideal generated by `ccl41T`. -/
noncomputable def ccl41IdealBasis : Fin 8 → ComplexCl 4 1 :=
  ![ccl41T, (Complex.I • complexBlade 4 1 {3, 4}) * ccl41T,
    (Complex.I • complexGen 4 1 1) * ccl41T, -(complexBlade 4 1 {1, 3, 4} * ccl41T),
    (Complex.I • complexGen 4 1 3) * ccl41T, complexGen 4 1 4 * ccl41T,
    complexBlade 4 1 {1, 3} * ccl41T, ((-Complex.I) • complexBlade 4 1 {1, 4}) * ccl41T]
theorem ccl41IdealBasis_def :
    ccl41IdealBasis =
      ![ccl41T, (Complex.I • complexBlade 4 1 {3, 4}) * ccl41T,
        (Complex.I • complexGen 4 1 1) * ccl41T, -(complexBlade 4 1 {1, 3, 4} * ccl41T),
        (Complex.I • complexGen 4 1 3) * ccl41T, complexGen 4 1 4 * ccl41T,
        complexBlade 4 1 {1, 3} * ccl41T, ((-Complex.I) • complexBlade 4 1 {1, 4}) * ccl41T] :=
  by rfl
private lemma ccl41IdealBasis_eq : ccl41IdealBasis = oddB5 ccl41Spec := by
  ext i; fin_cases i <;>
    simp [ccl41IdealBasis_def, oddB5, ccl41T_eq, ccl41Spec, oddE5, gCast_I, gCast_one,
      gCast_neg_I, Complex.I_mul_I]

/-- Row 3 linear independence, full left-ideal span, four-element generator equality, and right
corner action producing Row 5 from Row 3 in $\mathbb{C} \otimes_{\mathbb{R}} Cl_{4,1}$. -/
theorem ccl41_ideal_span :
    LinearIndependent ℂ ccl41IdealBasis ∧
      Submodule.span ℂ (Set.range ccl41IdealBasis) =
        (Ideal.span {ccl41T} : Ideal (ComplexCl 4 1)).restrictScalars ℂ ∧
      (Ideal.span {ccl41T, (Complex.I • complexGen 4 1 1) * ccl41T,
        (Complex.I • complexGen 4 1 3) * ccl41T,
        complexBlade 4 1 {1, 3} * ccl41T} : Ideal (ComplexCl 4 1)) = Ideal.span {ccl41T} ∧
      ccl41T * ccl41CornerBasis 0 = ccl41T ∧
      ccl41T * ccl41CornerBasis 1 = (Complex.I • complexBlade 4 1 {3, 4}) * ccl41T ∧
      ((Complex.I • complexGen 4 1 1) * ccl41T) * ccl41CornerBasis 0 =
        (Complex.I • complexGen 4 1 1) * ccl41T ∧
      ((Complex.I • complexGen 4 1 1) * ccl41T) * ccl41CornerBasis 1 =
        -(complexBlade 4 1 {1, 3, 4} * ccl41T) ∧
      ((Complex.I • complexGen 4 1 3) * ccl41T) * ccl41CornerBasis 0 =
        (Complex.I • complexGen 4 1 3) * ccl41T ∧
      ((Complex.I • complexGen 4 1 3) * ccl41T) * ccl41CornerBasis 1 =
        -(complexGen 4 1 4 * ccl41T) ∧
      (complexBlade 4 1 {1, 3} * ccl41T) * ccl41CornerBasis 0 =
        complexBlade 4 1 {1, 3} * ccl41T ∧
      (complexBlade 4 1 {1, 3} * ccl41T) * ccl41CornerBasis 1 =
        (Complex.I • complexBlade 4 1 {1, 4}) * ccl41T := by
  have hs := odd5_ideal_and_spinor_summary ccl41Spec
  rw [← ccl41IdealBasis_eq, ← ccl41T_eq] at hs
  rcases hs with ⟨hli, hsp, hid, ⟨h01, h20, h21, h40, h41, h60, h61⟩, _, _⟩
  rw [oddC5, ← ccl41T_eq] at h01 h21 h41 h61
  simp only [ccl41Spec, oddE5, gCast_I] at hid h01 h20 h21 h40 h41 h60 h61
  have h5 : -(ccl41IdealBasis 5) = -(complexGen 4 1 4 * ccl41T) := by
    simp [ccl41IdealBasis_def]
  have h7 : -(ccl41IdealBasis 7) = (Complex.I • complexBlade 4 1 {1, 4}) * ccl41T := by
    simp [ccl41IdealBasis_def]
  refine ⟨hli, hsp, hid,
    by rw [ccl41_corner_basis.1, isIdempotentElem_ccl41T.eq],
    by rw [ccl41CornerBasis_def]; dsimp; rw [← mul_assoc, ← mul_assoc,
      isIdempotentElem_ccl41T.eq]; exact ccl41_corner_basis.2.1,
    by simpa [ccl41CornerBasis_def, ccl41IdealBasis_def] using h20,
    by simpa [ccl41CornerBasis_def, ccl41IdealBasis_def] using h21,
    by simpa [ccl41CornerBasis_def, ccl41IdealBasis_def] using h40,
    by simpa [ccl41CornerBasis_def, ccl41IdealBasis_def, h5] using h41,
    by simpa [ccl41CornerBasis_def, ccl41IdealBasis_def] using h60,
    by simpa [ccl41CornerBasis_def, ccl41IdealBasis_def, h7] using h61⟩

/-- Row 5 general algebraic spinor $\Psi(s)$ in
$(\mathbb{C} \otimes_{\mathbb{R}} Cl_{4,1}) t$. -/
noncomputable def ccl41Spinor (s : Fin 8 → ℂ) : ComplexCl 4 1 :=
  (s 0 • 1 + (Complex.I * s 1) • complexBlade 4 1 {3, 4} +
    (Complex.I * s 2) • complexGen 4 1 1 - s 3 • complexBlade 4 1 {1, 3, 4} +
    (Complex.I * s 4) • complexGen 4 1 3 + s 5 • complexGen 4 1 4 +
    s 6 • complexBlade 4 1 {1, 3} - (Complex.I * s 7) • complexBlade 4 1 {1, 4}) * ccl41T
theorem ccl41Spinor_def (s : Fin 8 → ℂ) :
    ccl41Spinor s =
      (s 0 • 1 + (Complex.I * s 1) • complexBlade 4 1 {3, 4} +
        (Complex.I * s 2) • complexGen 4 1 1 - s 3 • complexBlade 4 1 {1, 3, 4} +
        (Complex.I * s 4) • complexGen 4 1 3 + s 5 • complexGen 4 1 4 +
        s 6 • complexBlade 4 1 {1, 3} - (Complex.I * s 7) • complexBlade 4 1 {1, 4}) * ccl41T := by
  rfl
private lemma ccl41Spinor_eq_sum (s : Fin 8 → ℂ) :
    ccl41Spinor s = ∑ i : Fin 8, s i • ccl41IdealBasis i := by
  simp only [ccl41Spinor_def, ccl41IdealBasis_def, Fin.sum_univ_eight, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, sub_eq_add_neg, add_mul, neg_mul, smul_mul_assoc,
    one_mul]
  module

/-- Row 6 block-diagonal $8 \times 8$ spinor matrix expansion of `ccl41Spinor s`. -/
theorem ccl41_blockDiag_spinor (s : Fin 8 → ℂ) :
    blockDiagAlgHom ℂ 4 (ccl41AlgEquiv (ccl41Spinor s)) =
      (s 0 + Complex.I * s 1) • (matE 0 0 : Matrix (Fin 8) (Fin 8) ℂ) +
        (s 2 + Complex.I * s 3) • matE 1 0 + (s 4 - Complex.I * s 5) • matE 2 0 +
        (s 6 - Complex.I * s 7) • matE 3 0 + (s 0 - Complex.I * s 1) • matE 4 4 +
        (s 2 - Complex.I * s 3) • matE 5 4 + (s 4 + Complex.I * s 5) • matE 6 4 +
        (s 6 + Complex.I * s 7) • matE 7 4 := by
  have hs := (odd5_ideal_and_spinor_summary ccl41Spec).2.2.2.2.1 s
  rw [← ccl41IdealBasis_eq, ← ccl41Spinor_eq_sum] at hs
  simpa [ccl41AlgEquiv_eq] using hs

/-- Row 7 squared Hermitian spinor norm
$-\langle \mathbf{e}_5 \cliffordconjugate{\Psi}^* \mathbf{e}_5 \Psi \rangle_0 =
\frac{1}{4}\sum_{i=1}^8 |s_i|^2$ in $\mathbb{C} \otimes_{\mathbb{R}} Cl_{4,1}$. -/
theorem ccl41Spinor_normSq (s : Fin 8 → ℂ) :
    complexSpinorNormSq 4 1 (ccl41Spinor s) =
        -CliffordAlgebra.scalarTrace ((TauCeti.realCliffordForm 4 1).baseChange ℂ)
          (complexGen 4 1 4 * CliffordAlgebra.complexConj (TauCeti.realCliffordForm 4 1)
            (star (ccl41Spinor s)) * complexGen 4 1 4 * ccl41Spinor s) ∧
      complexSpinorNormSq 4 1 (ccl41Spinor s) =
        (4⁻¹ : ℂ) * ∑ i : Fin 8, (Complex.normSq (s i) : ℂ) := by
  refine ⟨?_, ?_⟩
  · have hdag := complexDagger_eq_negBlade_star (p := 4) (q := 1) odd_one (ccl41Spinor s)
    have h4 : (⟨4, by omega⟩ : Fin 5) = 4 := rfl
    rw [negIndexFinset_one 4, h4, complexBlade_singleton,
      show 1 * (1 + 1) / 2 = 1 by norm_num, pow_one, neg_one_smul] at hdag
    rw [complexSpinorNormSq_def, hdag, neg_mul, map_neg]
  · have hs := (odd5_ideal_and_spinor_summary ccl41Spec).2.2.2.2.2 s
    rwa [← ccl41IdealBasis_eq, ← ccl41Spinor_eq_sum] at hs

end Papers.arxiv_2412_14677
