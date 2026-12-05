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
# Odd Complex Spinor Data Tables for Dimension $n = 5$, Part B ($Cl_{3,2}, Cl_{2,3}$)

This module formalizes all seven rows (Items 1–7) of the two neutral-signature five-dimensional
odd complex spinor data tables (`complexSpinorTablesOdd.tex`, lines 271–358, Table XV) in A.
Acus and A. Dargys, `arXiv:2412.14677v1`, all under standard Lean axioms:

* $\mathbb{C} \otimes_{\mathbb{R}} Cl_{3,2} \cong \mathbb{C}(4) \oplus \mathbb{C}(4)$
* $\mathbb{C} \otimes_{\mathbb{R}} Cl_{2,3} \cong \mathbb{C}(4) \oplus \mathbb{C}(4)$

## Main declarations

* $Cl_{3,2}$: `ccl32P`, `completeOrthogonalIdempotents_ccl32P`, `ccl32T`, `ccl32T₁`, `ccl32T₂`,
  `isIdempotentElem_ccl32T`, `isPrimitiveIdempotent_ccl32T₁`, `isPrimitiveIdempotent_ccl32T₂`,
  `ccl32AlgEquiv`, `ccl32_blockDiag_gen`, `ccl32CornerBasis`, `ccl32CornerRingEquiv`,
  `ccl32_corner_basis`, `ccl32IdealBasis`, `ccl32_ideal_span`, `ccl32Spinor`,
  `ccl32_blockDiag_spinor`, `ccl32Spinor_normSq`.
* $Cl_{2,3}$: `ccl23P`, `completeOrthogonalIdempotents_ccl23P`, `ccl23T`, `ccl23T₁`, `ccl23T₂`,
  `isIdempotentElem_ccl23T`, `isPrimitiveIdempotent_ccl23T₁`, `isPrimitiveIdempotent_ccl23T₂`,
  `ccl23AlgEquiv`, `ccl23_blockDiag_gen`, `ccl23CornerBasis`, `ccl23CornerRingEquiv`,
  `ccl23_corner_basis`, `ccl23IdealBasis`, `ccl23_ideal_span`, `ccl23Spinor`,
  `ccl23_blockDiag_spinor`, `ccl23Spinor_normSq`.

## Source correspondence

* `complexSpinorTablesOdd.tex` lines 271–358 (`Table XV`):
  $Cl_{3,2}[\mathbb{C}(4) \oplus \mathbb{C}(4)]$ and
  $Cl_{2,3}[\mathbb{C}(4) \oplus \mathbb{C}(4)]$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_14677

open scoped Matrix ComplexConjugate symmDiff

/-! ### Shared private helpers for $n = 5$ two-block $\mathbb{C}(4) \oplus \mathbb{C}(4)$ tables -/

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

private lemma gCast_one : gCast (1, 0) = 1 := by apply Complex.ext <;> simp [gCast]

private lemma gCast_neg_one : gCast (-1, 0) = -1 := by apply Complex.ext <;> simp [gCast]

private lemma gCast_I : gCast (0, 1) = Complex.I := by apply Complex.ext <;> simp [gCast]

private lemma gCast_neg_I : gCast (0, -1) = -Complex.I := by apply Complex.ext <;> simp [gCast]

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

private lemma colMat_ext {d : ℕ} {K : Type*} [Zero K] {j : Fin d} {u v : Fin d → K}
    (h : ∀ r : Fin d, u r = v r) : colMat j u = colMat j v :=
  congrArg (colMat j) (funext h)

private lemma pi_single_eq_gauss {d : ℕ} (j r : Fin d) :
    (Pi.single j (1 : ℂ) : Fin d → ℂ) r = gCast (gSingle j r) := by
  by_cases hr : r = j
  · subst hr; simp [gSingle, gCast_one]
  · simp [gSingle, hr, gCast_int]

private lemma odd5_blockDiag_monoMat (σ₁ σ₂ : Fin 4 → Fin 4) (c₁ c₂ : Fin 4 → ℂ) :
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
  rw [odd5_blockDiag_monoMat]
  simp [Fin.castAdd, Fin.natAdd]

private lemma odd5_blockDiag_swap12 (a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : ℂ) :
    blockDiagAlgHom ℂ 4
        (monoMat ![1, 0, 3, 2] ![a₀, a₁, a₂, a₃],
         monoMat ![1, 0, 3, 2] ![b₀, b₁, b₂, b₃]) =
      a₀ • (matE 0 1 : Matrix (Fin 8) (Fin 8) ℂ) + a₁ • matE 1 0 +
        a₂ • matE 2 3 + a₃ • matE 3 2 + b₀ • matE 4 5 +
        b₁ • matE 5 4 + b₂ • matE 6 7 + b₃ • matE 7 6 := by
  rw [odd5_blockDiag_monoMat]
  simp [Fin.castAdd, Fin.natAdd]

private lemma odd5_blockDiag_swap13 (a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : ℂ) :
    blockDiagAlgHom ℂ 4
        (monoMat ![2, 3, 0, 1] ![a₀, a₁, a₂, a₃],
         monoMat ![2, 3, 0, 1] ![b₀, b₁, b₂, b₃]) =
      a₀ • (matE 0 2 : Matrix (Fin 8) (Fin 8) ℂ) + a₁ • matE 1 3 +
        a₂ • matE 2 0 + a₃ • matE 3 1 + b₀ • matE 4 6 +
        b₁ • matE 5 7 + b₂ • matE 6 4 + b₃ • matE 7 5 := by
  rw [odd5_blockDiag_monoMat]
  simp [Fin.castAdd, Fin.natAdd]

private def odd5Sigma : Fin 5 → Fin 4 → Fin 4 :=
  ![![0, 1, 2, 3], ![1, 0, 3, 2], ![1, 0, 3, 2], ![2, 3, 0, 1], ![2, 3, 0, 1]]

private lemma odd5Sigma_inv (i : Fin 5) (r : Fin 4) : odd5Sigma i (odd5Sigma i r) = r := by
  fin_cases i <;> fin_cases r <;> decide

private lemma odd5Sigma_comm (i j : Fin 5) (_hij : i ≠ j) (r : Fin 4) :
    odd5Sigma j (odd5Sigma i r) = odd5Sigma i (odd5Sigma j r) := by
  fin_cases i <;> fin_cases j <;> fin_cases r <;> decide

private structure OddComplex4Spec (p q : ℕ) where
  hpq : p + q = 5
  cG : Bool → Fin 5 → Fin 4 → ℤ × ℤ
  hsq : ∀ b i r, gMul (cG b i r) (cG b i (odd5Sigma i r)) = (if (i : ℕ) < p then 1 else -1, 0)
  hanti : ∀ b i j, i ≠ j → ∀ r,
    gAdd (gMul (cG b i r) (cG b j (odd5Sigma i r)))
      (gMul (cG b j r) (cG b i (odd5Sigma j r))) = (0, 0)
  hadj : ∀ b i r,
    gConj (cG b i (odd5Sigma i r)) = gMul (if (i : ℕ) < p then 1 else -1, 0) (cG b i r)
  g₁ : ℤ × ℤ
  a₂ : ℤ × ℤ
  a₄ : ℤ × ℤ
  δ₁ : ℤ
  δ₂ : ℤ
  hδ₁ : δ₁ = 1 ∨ δ₁ = -1
  hδ₂ : δ₂ = 1 ∨ δ₂ = -1
  hT0 : ∀ b, gMul (gAdd (1, 0) (cG b 0 0))
    (gAdd (1, 0) (gMul g₁ (gMul (cG b 1 0) (cG b 2 (odd5Sigma 1 0))))) = (4, 0)
  hTr : ∀ b, ∀ r : Fin 4, r ≠ 0 → gMul (gAdd (1, 0) (cG b 0 r))
    (gAdd (1, 0) (gMul g₁ (gMul (cG b 1 r) (cG b 2 (odd5Sigma 1 r))))) = (0, 0)
  hc45 : ∀ b r,
    gMul (cG b 3 r) (gMul (cG b 4 (odd5Sigma 3 r)) (gSingle 0 (odd5Sigma 4 (odd5Sigma 3 r)))) =
      gMul (0, if b then -1 else 1) (gSingle 0 r)
  he2 : ∀ b r, gMul a₂ (gMul (cG b 1 r) (gSingle 0 (odd5Sigma 1 r))) =
    gMul (if b then (δ₁, 0) else (1, 0)) (gSingle 1 r)
  he4 : ∀ b r, gMul a₄ (gMul (cG b 3 r) (gSingle 0 (odd5Sigma 3 r))) =
    gMul (if b then (δ₂, 0) else (1, 0)) (gSingle 2 r)
  he5 : ∀ b r, gMul a₄ (gMul (cG b 4 r) (gSingle 0 (odd5Sigma 4 r))) =
    gMul (if b then (0, δ₂) else (0, -1)) (gSingle 2 r)
  he24 : ∀ b r,
    gMul (cG b 1 r) (gMul (cG b 3 (odd5Sigma 1 r)) (gSingle 0 (odd5Sigma 3 (odd5Sigma 1 r)))) =
      gMul (if b then (δ₁ * δ₂, 0) else (1, 0)) (gSingle 3 r)
  he25 : ∀ b r,
    gMul (cG b 1 r) (gMul (cG b 4 (odd5Sigma 1 r)) (gSingle 0 (odd5Sigma 4 (odd5Sigma 1 r)))) =
      gMul (if b then (0, δ₁ * δ₂) else (0, -1)) (gSingle 3 r)

private def oddE {p q : ℕ} (hpq : p + q = 5) (i : Fin 5) : Fin (p + q) :=
  Fin.cast hpq.symm i

private lemma oddE_cast {p q : ℕ} (hpq : p + q = 5) (i : Fin 5) :
    Fin.cast hpq (oddE hpq i) = i := by simp [oddE]

private lemma oddE_lt {p q : ℕ} (hpq : p + q = 5) {i j : Fin 5} (hij : i < j) :
    oddE hpq i < oddE hpq j := hij

private noncomputable def oddT {p q : ℕ} (S : OddComplex4Spec p q) : ComplexCl p q :=
  involutionCube ![complexGen p q (oddE S.hpq 0),
    gCast S.g₁ • complexBlade p q {oddE S.hpq 1, oddE S.hpq 2}] ![true, true]

private noncomputable def oddC {p q : ℕ} (S : OddComplex4Spec p q) : ComplexCl p q :=
  oddT S * complexBlade p q {oddE S.hpq 3, oddE S.hpq 4} * oddT S

private noncomputable def oddT₁ {p q : ℕ} (S : OddComplex4Spec p q) : ComplexCl p q :=
  (2⁻¹ : ℂ) • (oddT S - Complex.I • oddC S)

private noncomputable def oddT₂ {p q : ℕ} (S : OddComplex4Spec p q) : ComplexCl p q :=
  (2⁻¹ : ℂ) • (oddT S + Complex.I • oddC S)

private noncomputable def oddB {p q : ℕ} (S : OddComplex4Spec p q) : Fin 8 → ComplexCl p q :=
  ![oddT S, complexBlade p q {oddE S.hpq 3, oddE S.hpq 4} * oddT S,
    gCast S.a₂ • complexGen p q (oddE S.hpq 1) * oddT S,
    gCast S.a₂ • complexBlade p q {oddE S.hpq 1, oddE S.hpq 3, oddE S.hpq 4} * oddT S,
    gCast S.a₄ • complexGen p q (oddE S.hpq 3) * oddT S,
    gCast S.a₄ • complexGen p q (oddE S.hpq 4) * oddT S,
    complexBlade p q {oddE S.hpq 1, oddE S.hpq 3} * oddT S,
    complexBlade p q {oddE S.hpq 1, oddE S.hpq 4} * oddT S]

private noncomputable def oddLift {p q : ℕ} (S : OddComplex4Spec p q) (b : Bool) :
    ComplexCl p q →ₐ[ℂ] Matrix (Fin 4) (Fin 4) ℂ :=
  monoGenLiftComplex (fun i ↦ odd5Sigma (Fin.cast S.hpq i))
    (fun i r ↦ gCast (S.cG b (Fin.cast S.hpq i) r))
    (fun i r ↦ odd5Sigma_inv (Fin.cast S.hpq i) r)
    (fun i r ↦ by
      rw [← gCast_mul, S.hsq b (Fin.cast S.hpq i) r, gCast_int]
      simp only [Fin.val_cast, int_weight_complex_cast])
    (fun i j hij r ↦ odd5Sigma_comm _ _ (mt (Fin.cast_injective S.hpq).eq_iff.mp hij) r)
    (fun i j hij r ↦ by
      rw [← gCast_mul, ← gCast_mul, ← gCast_add,
        S.hanti b _ _ (mt (Fin.cast_injective S.hpq).eq_iff.mp hij) r, gCast_int, Int.cast_zero])

private lemma oddLift_gen {p q : ℕ} (S : OddComplex4Spec p q) (b : Bool) (i : Fin (p + q)) :
    oddLift S b (complexGen p q i) =
      monoMat (odd5Sigma (Fin.cast S.hpq i)) (fun r ↦ gCast (S.cG b (Fin.cast S.hpq i) r)) :=
  monoGenLiftComplex_gen _ _ _ _ _ _ i

private lemma oddLift_adj {p q : ℕ} (S : OddComplex4Spec p q) (b : Bool) (i : Fin (p + q)) :
    (oddLift S b (complexGen p q i))ᴴ =
      (TauCeti.realCliffordWeight p q i : ℂ) • oddLift S b (complexGen p q i) :=
  monoGenLiftComplex_adj _ _ _ _ _ _ (fun j r ↦ by
    rw [← gCast_conj, S.hadj b (Fin.cast S.hpq j) r, gCast_mul, gCast_int]
    simp only [Fin.val_cast, int_weight_complex_cast, smul_eq_mul]) i

private lemma odd_T_lifts {p q : ℕ} (S : OddComplex4Spec p q) (b : Bool) :
    oddLift S b (oddT S) = matE 0 0 := by
  rw [oddT, involutionCube_two_eq, involutionFactor_true, involutionFactor_true,
    complexBlade_pair (oddE_lt S.hpq (by decide : (1 : Fin 5) < 2))]
  simp_rw [invOf_two_complexCl, ← Algebra.smul_def]
  rw [map_mul, map_smul, map_smul, map_add, map_add, map_one, map_smul, map_mul,
    oddLift_gen, oddLift_gen, oddLift_gen, oddE_cast, oddE_cast, oddE_cast,
    ← one_smul ℂ (monoMat (odd5Sigma 0) fun r ↦ gCast (S.cG b 0 r)), ← gCast_one]
  exact monoMat_diag_half_mul2 (1, 0) S.g₁ (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun r ↦ by fin_cases r <;> decide)
    (fun r ↦ by fin_cases r <;> decide)
    (by simpa [gMul, gAdd] using S.hT0 b)
    (fun r hr ↦ by simpa [gMul, gAdd] using S.hTr b r hr)

private lemma odd_e45_T_lifts {p q : ℕ} (S : OddComplex4Spec p q) (b : Bool) :
    oddLift S b (complexBlade p q {oddE S.hpq 3, oddE S.hpq 4} * oddT S) =
      (if b then -Complex.I else Complex.I) • matE 0 0 := by
  rw [complexBlade_pair (oddE_lt S.hpq (by decide : (3 : Fin 5) < 4)), map_mul, map_mul,
    oddLift_gen, oddLift_gen, oddE_cast, oddE_cast, odd_T_lifts, matE_eq_colMat, mul_assoc,
    monoMat_mul_colMat, monoMat_mul_colMat, smul_colMat]
  refine colMat_ext fun r ↦ ?_
  rw [Pi.smul_apply, smul_eq_mul, pi_single_eq_gauss 0, pi_single_eq_gauss 0, ← gCast_mul,
    ← gCast_mul, S.hc45 b r, gCast_mul]
  cases b <;> simp [gCast_I, gCast_neg_I]

private lemma odd_c_lifts {p q : ℕ} (S : OddComplex4Spec p q) (b : Bool) :
    oddLift S b (oddC S) = (if b then -Complex.I else Complex.I) • matE 0 0 := by
  rw [oddC, mul_assoc, map_mul, odd_T_lifts, odd_e45_T_lifts, mul_smul_comm,
    (isIdempotentElem_matE (0 : Fin 4)).eq]

private lemma odd_sub_lifts {p q : ℕ} (S : OddComplex4Spec p q) :
    (oddLift S false (oddT₁ S) = matE 0 0 ∧ oddLift S true (oddT₁ S) = 0) ∧
      (oddLift S false (oddT₂ S) = 0 ∧ oddLift S true (oddT₂ S) = matE 0 0) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  all_goals
    first | rw [oddT₁, map_smul, map_sub, map_smul, odd_T_lifts, odd_c_lifts]
          | rw [oddT₂, map_smul, map_add, map_smul, odd_T_lifts, odd_c_lifts]
    ext r s; fin_cases r <;> fin_cases s <;> simp [matE_apply, Complex.I_mul_I]
  · norm_num
  · norm_num

private lemma odd_basis_cols_lifts {p q : ℕ} (S : OddComplex4Spec p q) (b : Bool) :
    oddLift S b (oddB S 2) = colMat 0 (Pi.single 1 (if b then (S.δ₁ : ℂ) else 1)) ∧
      oddLift S b (oddB S 3) =
        colMat 0 (Pi.single 1 (if b then -((S.δ₁ : ℂ) * Complex.I) else Complex.I)) ∧
      oddLift S b (oddB S 4) = colMat 0 (Pi.single 2 (if b then (S.δ₂ : ℂ) else 1)) ∧
      oddLift S b (oddB S 5) =
        colMat 0 (Pi.single 2 (if b then (S.δ₂ : ℂ) * Complex.I else -Complex.I)) ∧
      oddLift S b (oddB S 6) =
        colMat 0 (Pi.single 3 (if b then ((S.δ₁ * S.δ₂ : ℤ) : ℂ) else 1)) ∧
      oddLift S b (oddB S 7) =
        colMat 0 (Pi.single 3 (if b then ((S.δ₁ * S.δ₂ : ℤ) : ℂ) * Complex.I else -Complex.I)) := by
  have h0c : ∀ z : ℤ, gCast (0, z) = (z : ℂ) * Complex.I := fun z ↦ by
    apply Complex.ext <;> simp [gCast]
  have h2 : oddLift S b (oddB S 2) =
      colMat 0 (Pi.single 1 (if b then (S.δ₁ : ℂ) else 1)) := by
    dsimp [oddB]
    rw [map_mul, map_smul, oddLift_gen, oddE_cast, odd_T_lifts, matE_eq_colMat, smul_mul_assoc,
      monoMat_mul_colMat, smul_colMat]
    refine colMat_ext fun r ↦ ?_
    rw [Pi.smul_apply, smul_eq_mul, pi_single_eq_gauss 0, ← gCast_mul, ← gCast_mul, S.he2 b r,
      gCast_mul, ← pi_single_eq_gauss 1, Pi.single_apply, Pi.single_apply]
    cases b <;> split_ifs <;> simp [gCast_int]
  have h3 : oddLift S b (oddB S 3) =
      colMat 0 (Pi.single 1 (if b then -((S.δ₁ : ℂ) * Complex.I) else Complex.I)) := by
    have hsplit : oddB S 3 =
        (gCast S.a₂ • complexGen p q (oddE S.hpq 1)) *
          (complexBlade p q {oddE S.hpq 3, oddE S.hpq 4} * oddT S) := by
      dsimp [oddB]
      have ht := complexBlade_triple (oddE_lt S.hpq (by decide : (1 : Fin 5) < 3))
        (oddE_lt S.hpq (by decide : (3 : Fin 5) < 4))
      have hp := complexBlade_pair (oddE_lt S.hpq (by decide : (3 : Fin 5) < 4))
      rw [ht, mul_assoc (complexGen p q (oddE S.hpq 1)), ← hp, ← smul_mul_assoc, mul_assoc]
    rw [hsplit, map_mul, odd_e45_T_lifts, mul_smul_comm, ← odd_T_lifts S b, ← map_mul,
      show gCast S.a₂ • complexGen p q (oddE S.hpq 1) * oddT S = oddB S 2 from rfl, h2,
      smul_colMat]
    refine colMat_ext fun r ↦ ?_
    rw [Pi.smul_apply, smul_eq_mul, Pi.single_apply, Pi.single_apply]
    cases b <;> split_ifs <;> simp [mul_comm]
  have h4 : oddLift S b (oddB S 4) =
      colMat 0 (Pi.single 2 (if b then (S.δ₂ : ℂ) else 1)) := by
    dsimp [oddB]
    rw [map_mul, map_smul, oddLift_gen, oddE_cast, odd_T_lifts, matE_eq_colMat, smul_mul_assoc,
      monoMat_mul_colMat, smul_colMat]
    refine colMat_ext fun r ↦ ?_
    rw [Pi.smul_apply, smul_eq_mul, pi_single_eq_gauss 0, ← gCast_mul, ← gCast_mul, S.he4 b r,
      gCast_mul, ← pi_single_eq_gauss 2, Pi.single_apply, Pi.single_apply]
    cases b <;> split_ifs <;> simp [gCast_int]
  have h5 : oddLift S b (oddB S 5) =
      colMat 0 (Pi.single 2 (if b then (S.δ₂ : ℂ) * Complex.I else -Complex.I)) := by
    dsimp [oddB]
    rw [map_mul, map_smul, oddLift_gen, oddE_cast, odd_T_lifts, matE_eq_colMat, smul_mul_assoc,
      monoMat_mul_colMat, smul_colMat]
    refine colMat_ext fun r ↦ ?_
    rw [Pi.smul_apply, smul_eq_mul, pi_single_eq_gauss 0, ← gCast_mul, ← gCast_mul, S.he5 b r,
      gCast_mul, ← pi_single_eq_gauss 2, Pi.single_apply, Pi.single_apply]
    cases b <;> split_ifs <;> simp [h0c]
  have h6 : oddLift S b (oddB S 6) =
      colMat 0 (Pi.single 3 (if b then ((S.δ₁ * S.δ₂ : ℤ) : ℂ) else 1)) := by
    dsimp [oddB]
    rw [complexBlade_pair (oddE_lt S.hpq (by decide : (1 : Fin 5) < 3)), map_mul, map_mul,
      oddLift_gen, oddLift_gen, oddE_cast, oddE_cast, odd_T_lifts, matE_eq_colMat, mul_assoc,
      monoMat_mul_colMat, monoMat_mul_colMat]
    refine colMat_ext fun r ↦ ?_
    rw [pi_single_eq_gauss 0, ← gCast_mul, ← gCast_mul, S.he24 b r, gCast_mul,
      ← pi_single_eq_gauss 3, Pi.single_apply, Pi.single_apply]
    cases b <;> split_ifs <;> simp [gCast_int]
  have h7 : oddLift S b (oddB S 7) =
      colMat 0 (Pi.single 3 (if b then ((S.δ₁ * S.δ₂ : ℤ) : ℂ) * Complex.I else -Complex.I)) := by
    dsimp [oddB]
    rw [complexBlade_pair (oddE_lt S.hpq (by decide : (1 : Fin 5) < 4)), map_mul, map_mul,
      oddLift_gen, oddLift_gen, oddE_cast, oddE_cast, odd_T_lifts, matE_eq_colMat, mul_assoc,
      monoMat_mul_colMat, monoMat_mul_colMat]
    refine colMat_ext fun r ↦ ?_
    rw [pi_single_eq_gauss 0, ← gCast_mul, ← gCast_mul, S.he25 b r, gCast_mul,
      ← pi_single_eq_gauss 3, Pi.single_apply, Pi.single_apply]
    cases b <;> split_ifs <;> simp [h0c]
  exact ⟨h2, h3, h4, h5, h6, h7⟩

private noncomputable def oddAlgEquiv {p q : ℕ} (S : OddComplex4Spec p q) :
    ComplexCl p q ≃ₐ[ℂ] Matrix (Fin 4) (Fin 4) ℂ × Matrix (Fin 4) (Fin 4) ℂ :=
  have hsub := odd_sub_lifts S
  have hδ₁2 : (S.δ₁ : ℂ) * (S.δ₁ : ℂ) = 1 := by rcases S.hδ₁ with h | h <;> simp [h]
  have hδ₂2 : (S.δ₂ : ℂ) * (S.δ₂ : ℂ) = 1 := by rcases S.hδ₂ with h | h <;> simp [h]
  have hbF := odd_basis_cols_lifts S false
  have hbT := odd_basis_cols_lifts S true
  let x₁ : ComplexCl p q := gCast S.a₂ • complexGen p q (oddE S.hpq 1)
  let x₂ : ComplexCl p q := gCast S.a₄ • complexGen p q (oddE S.hpq 3)
  let x₃ : ComplexCl p q := complexBlade p q {oddE S.hpq 1, oddE S.hpq 3}
  have hx₁F : oddLift S false x₁ * matE 0 0 = colMat 0 (Pi.single 1 1) := by
    have h := hbF.1; dsimp [oddB] at h; rw [map_mul, odd_T_lifts] at h; exact h
  have hx₂F : oddLift S false x₂ * matE 0 0 = colMat 0 (Pi.single 2 1) := by
    have h := hbF.2.2.1; dsimp [oddB] at h; rw [map_mul, odd_T_lifts] at h; exact h
  have hx₃F : oddLift S false x₃ * matE 0 0 = colMat 0 (Pi.single 3 1) := by
    have h := hbF.2.2.2.2.1; dsimp [oddB] at h; rw [map_mul, odd_T_lifts] at h; exact h
  have hx₁T : oddLift S true x₁ * matE 0 0 = colMat 0 (Pi.single 1 (S.δ₁ : ℂ)) := by
    have h := hbT.1; dsimp [oddB] at h; rw [map_mul, odd_T_lifts] at h; exact h
  have hx₂T : oddLift S true x₂ * matE 0 0 = colMat 0 (Pi.single 2 (S.δ₂ : ℂ)) := by
    have h := hbT.2.2.1; dsimp [oddB] at h; rw [map_mul, odd_T_lifts] at h; exact h
  have hx₃T : oddLift S true x₃ * matE 0 0 =
      colMat 0 (Pi.single 3 ((S.δ₁ * S.δ₂ : ℤ) : ℂ)) := by
    have h := hbT.2.2.2.2.1; dsimp [oddB] at h; rw [map_mul, odd_T_lifts] at h; exact h
  complexClProdAlgEquivOfColSpan 0 (oddLift S false) (oddLift S true) (by rw [S.hpq]; norm_num)
    (oddLift_adj S false) (oddLift_adj S true)
    (colSpan_prod_of_basis_complex 0 (oddLift S false) (oddLift S true)
      ![oddT₁ S, x₁ * oddT₁ S, x₂ * oddT₁ S, x₃ * oddT₁ S]
      ![oddT₂ S, (S.δ₁ : ℂ) • (x₁ * oddT₂ S), (S.δ₂ : ℂ) • (x₂ * oddT₂ S),
        ((S.δ₁ * S.δ₂ : ℤ) : ℂ) • (x₃ * oddT₂ S)]
      (fun i ↦ by
        fin_cases i
        · exact ⟨hsub.1.1.trans (matE_eq_colMat 0 0), hsub.1.2⟩
        · exact ⟨by dsimp; rw [map_mul, hsub.1.1, hx₁F], by dsimp; rw [map_mul, hsub.1.2, mul_zero]⟩
        · exact ⟨by dsimp; rw [map_mul, hsub.1.1, hx₂F], by dsimp; rw [map_mul, hsub.1.2, mul_zero]⟩
        · exact ⟨by dsimp; rw [map_mul, hsub.1.1, hx₃F],
            by dsimp; rw [map_mul, hsub.1.2, mul_zero]⟩)
      (fun i ↦ by
        fin_cases i
        · exact ⟨hsub.2.1, hsub.2.2.trans (matE_eq_colMat 0 0)⟩
        · exact ⟨by dsimp; rw [map_smul, map_mul, hsub.2.1, mul_zero, smul_zero],
            by dsimp; rw [map_smul, map_mul, hsub.2.2, hx₁T, smul_colMat]
               refine colMat_ext fun r ↦ ?_
               fin_cases r
               · simp
               · rcases S.hδ₁ with h1 | h1 <;> simp [h1]
               · simp
               · simp⟩
        · exact ⟨by dsimp; rw [map_smul, map_mul, hsub.2.1, mul_zero, smul_zero],
            by dsimp; rw [map_smul, map_mul, hsub.2.2, hx₂T, smul_colMat]
               refine colMat_ext fun r ↦ ?_
               fin_cases r
               · simp
               · simp
               · rcases S.hδ₂ with h2 | h2 <;> simp [h2]
               · simp⟩
        · exact ⟨by dsimp; rw [map_smul, map_mul, hsub.2.1, mul_zero, smul_zero],
            by dsimp; rw [map_smul, map_mul, hsub.2.2, hx₃T, smul_colMat]
               refine colMat_ext fun r ↦ ?_
               fin_cases r
               · simp
               · simp
               · simp
               · rcases S.hδ₁ with h1 | h1 <;> rcases S.hδ₂ with h2 | h2 <;> simp [h1, h2]⟩))

private lemma oddAlgEquiv_apply {p q : ℕ} (S : OddComplex4Spec p q) (x : ComplexCl p q) :
    oddAlgEquiv S x = (oddLift S false x, oddLift S true x) :=
  complexClProdAlgEquivOfColSpan_apply 0 (oddLift S false) (oddLift S true) _ _ _ _ x

private lemma oddAlgEquiv_gen {p q : ℕ} (S : OddComplex4Spec p q) (i : Fin (p + q)) :
    oddAlgEquiv S (complexGen p q i) =
      (monoMat (odd5Sigma (Fin.cast S.hpq i)) (fun r ↦ gCast (S.cG false (Fin.cast S.hpq i) r)),
       monoMat (odd5Sigma (Fin.cast S.hpq i)) (fun r ↦ gCast (S.cG true (Fin.cast S.hpq i) r))) :=
  by rw [oddAlgEquiv_apply, oddLift_gen, oddLift_gen]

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
      oddC S = complexBlade p q {oddE S.hpq 3, oddE S.hpq 4} * oddT S ∧
      blockDiagAlgHom ℂ 4 (oddAlgEquiv S (oddT S * 1 * oddT S)) =
        (matE 0 0 : Matrix (Fin 8) (Fin 8) ℂ) + matE 4 4 ∧
      blockDiagAlgHom ℂ 4 (oddAlgEquiv S (oddC S)) =
        Complex.I • (matE 0 0 : Matrix (Fin 8) (Fin 8) ℂ) - Complex.I • matE 4 4 := by
  have hsum := odd_subIdemp_summary S
  have h1 : oddT S * 1 * oddT S = oddT S := by rw [mul_one]; exact hsum.1.eq
  have hec : oddAlgEquiv S (oddC S) = (Complex.I • matE 0 0, (-Complex.I) • matE 0 0) := by
    rw [oddAlgEquiv_apply, odd_c_lifts, odd_c_lifts]; simp
  have he45 : oddAlgEquiv S (complexBlade p q {oddE S.hpq 3, oddE S.hpq 4} * oddT S) =
      (Complex.I • matE 0 0, (-Complex.I) • matE 0 0) := by
    rw [oddAlgEquiv_apply, odd_e45_T_lifts, odd_e45_T_lifts]; simp
  exact ⟨h1, (oddAlgEquiv S).injective (hec.trans he45.symm),
    by rw [h1, hsum.2.2.2.2.2.1, matE_eq_colMat 0 0, blockDiagAlgHom_colMat_four]; simp,
    by rw [hec, matE_eq_colMat 0 0, smul_colMat, smul_colMat, blockDiagAlgHom_colMat_four]
       simp [sub_eq_add_neg]⟩

private lemma odd_scalarTrace_T {p q : ℕ} (S : OddComplex4Spec p q) :
    CliffordAlgebra.scalarTrace ((TauCeti.realCliffordForm p q).baseChange ℂ) (oddT S) =
      (2 : ℂ)⁻¹ ^ 2 := by
  have h0 : ({oddE S.hpq 0} : Finset (Fin (p + q))) ≠ ∅ := by simp
  have h12 : ({oddE S.hpq 1, oddE S.hpq 2} : Finset (Fin (p + q))) ≠ ∅ := by simp
  have h012 : ({oddE S.hpq 0} : Finset (Fin (p + q))) ∆ {oddE S.hpq 1, oddE S.hpq 2} ≠ ∅ := by
    intro h
    have hx := Finset.ext_iff.mp h (oddE S.hpq 0)
    simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert,
      Finset.notMem_empty, iff_false] at hx
    exact hx (Or.inl ⟨by simp, by simp [oddE, Fin.ext_iff]⟩)
  rw [oddT, ← complexBlade_singleton, ← one_smul ℂ (complexBlade p q {oddE S.hpq 0})]
  exact scalarTrace_involutionCube_two_tt 1 (gCast S.g₁) h0 h12 h012

private lemma odd_scalarTrace_C {p q : ℕ} (S : OddComplex4Spec p q) :
    CliffordAlgebra.scalarTrace ((TauCeti.realCliffordForm p q).baseChange ℂ) (oddC S) = 0 := by
  rw [(odd_corner_summary S).2.1]
  have hT : oddT S = (2⁻¹ : ℂ) • (1 + complexBlade p q {oddE S.hpq 0}) *
      ((2⁻¹ : ℂ) • (1 + gCast S.g₁ • complexBlade p q {oddE S.hpq 1, oddE S.hpq 2})) := by
    rw [oddT, involutionCube_two_eq, involutionFactor_true, involutionFactor_true,
      invOf_two_complexCl, ← Algebra.smul_def, ← Algebra.smul_def, complexBlade_singleton]
  have hne : ∀ t : Finset (Fin (p + q)), oddE S.hpq 3 ∉ t →
      ({oddE S.hpq 3, oddE S.hpq 4} : Finset (Fin (p + q))) ∆ t ≠ ∅ := fun t ht h ↦
    Finset.notMem_empty (oddE S.hpq 3) <|
      h ▸ Finset.mem_symmDiff.mpr (Or.inl ⟨by simp, ht⟩)
  have h3_0 : oddE S.hpq 3 ∉ ({oddE S.hpq 0} : Finset (Fin (p + q))) := by
    simp [oddE, Fin.ext_iff]
  have h3_12 : oddE S.hpq 3 ∉ ({oddE S.hpq 1, oddE S.hpq 2} : Finset (Fin (p + q))) := by
    simp [oddE, Fin.ext_iff]
  have h3_012 : oddE S.hpq 3 ∉
      ({oddE S.hpq 0} : Finset (Fin (p + q))) ∆ {oddE S.hpq 1, oddE S.hpq 2} := by
    simp only [Finset.mem_symmDiff, not_or, not_and, not_not]
    exact ⟨fun h ↦ absurd h h3_0, fun h ↦ absurd h h3_12⟩
  rw [hT, smul_mul_smul_comm, mul_smul_comm]
  have h12 : (1 + complexBlade p q {oddE S.hpq 0}) *
      (1 + gCast S.g₁ • complexBlade p q {oddE S.hpq 1, oddE S.hpq 2}) =
      1 + gCast S.g₁ • complexBlade p q {oddE S.hpq 1, oddE S.hpq 2} +
        complexBlade p q {oddE S.hpq 0} +
        (gCast S.g₁ * (bladeMulSign p q {oddE S.hpq 0} {oddE S.hpq 1, oddE S.hpq 2} : ℂ)) •
          complexBlade p q ({oddE S.hpq 0} ∆ {oddE S.hpq 1, oddE S.hpq 2}) := by
    rw [add_mul, one_mul, mul_add, mul_one, mul_smul_comm, complexBlade_mul_complexBlade,
      smul_smul]; abel
  have hexp : complexBlade p q {oddE S.hpq 3, oddE S.hpq 4} *
      ((1 + complexBlade p q {oddE S.hpq 0}) *
        (1 + gCast S.g₁ • complexBlade p q {oddE S.hpq 1, oddE S.hpq 2})) =
      complexBlade p q {oddE S.hpq 3, oddE S.hpq 4} +
        (gCast S.g₁ *
          (bladeMulSign p q {oddE S.hpq 3, oddE S.hpq 4} {oddE S.hpq 1, oddE S.hpq 2} : ℂ)) •
          complexBlade p q ({oddE S.hpq 3, oddE S.hpq 4} ∆ {oddE S.hpq 1, oddE S.hpq 2}) +
        (bladeMulSign p q {oddE S.hpq 3, oddE S.hpq 4} {oddE S.hpq 0} : ℂ) •
          complexBlade p q ({oddE S.hpq 3, oddE S.hpq 4} ∆ {oddE S.hpq 0}) +
        (gCast S.g₁ * (bladeMulSign p q {oddE S.hpq 0} {oddE S.hpq 1, oddE S.hpq 2} : ℂ) *
          (bladeMulSign p q {oddE S.hpq 3, oddE S.hpq 4}
            ({oddE S.hpq 0} ∆ {oddE S.hpq 1, oddE S.hpq 2}) : ℂ)) •
          complexBlade p q ({oddE S.hpq 3, oddE S.hpq 4} ∆
            ({oddE S.hpq 0} ∆ {oddE S.hpq 1, oddE S.hpq 2})) := by
    rw [h12, mul_add, mul_add, mul_add, mul_one, mul_smul_comm, mul_smul_comm,
      complexBlade_mul_complexBlade, complexBlade_mul_complexBlade,
      complexBlade_mul_complexBlade, smul_smul, smul_smul, mul_assoc]
  rw [hexp, map_smul, map_add, map_add, map_add, map_smul, map_smul, map_smul,
    scalarTrace_complexBlade, scalarTrace_complexBlade, scalarTrace_complexBlade,
    scalarTrace_complexBlade]
  simp [hne _ h3_0, hne _ h3_12, hne _ h3_012]

private lemma eq_zero_of_add_sub_mul_I {a b : ℂ}
    (h1 : a + Complex.I * b = 0) (h2 : a - Complex.I * b = 0) : a = 0 ∧ b = 0 := by
  have ha : a = 0 :=
    (mul_eq_zero.mp (by linear_combination h1 + h2 : (2 : ℂ) * a = 0)).resolve_left two_ne_zero
  have hb : b = 0 :=
    (mul_eq_zero.mp (by linear_combination h1 - ha : Complex.I * b = 0)).resolve_left
      Complex.I_ne_zero
  exact ⟨ha, hb⟩

private lemma odd_ideal_and_spinor_summary {p q : ℕ} (S : OddComplex4Spec p q) :
    LinearIndependent ℂ (oddB S) ∧
      Submodule.span ℂ (Set.range (oddB S)) =
        (Ideal.span {oddT S} : Ideal (ComplexCl p q)).restrictScalars ℂ ∧
      (Ideal.span {oddT S, gCast S.a₂ • complexGen p q (oddE S.hpq 1) * oddT S,
          gCast S.a₄ • complexGen p q (oddE S.hpq 3) * oddT S,
          complexBlade p q {oddE S.hpq 1, oddE S.hpq 3} * oddT S} :
          Ideal (ComplexCl p q)) = Ideal.span {oddT S} ∧
      (oddT S * (oddT S * 1 * oddT S) = oddT S ∧
        oddT S * oddC S = oddB S 1 ∧
        oddB S 2 * (oddT S * 1 * oddT S) = oddB S 2 ∧
        oddB S 2 * oddC S = oddB S 3 ∧
        oddB S 4 * (oddT S * 1 * oddT S) = oddB S 4 ∧
        oddB S 4 * oddC S = -oddB S 5 ∧
        oddB S 6 * (oddT S * 1 * oddT S) = oddB S 6 ∧
        oddB S 6 * oddC S = -oddB S 7) ∧
      (∀ s : Fin 8 → ℂ,
        blockDiagAlgHom ℂ 4 (oddAlgEquiv S (∑ i : Fin 8, s i • oddB S i)) =
          (s 0 + Complex.I * s 1) • (matE 0 0 : Matrix (Fin 8) (Fin 8) ℂ) +
            (s 2 + Complex.I * s 3) • matE 1 0 +
            (s 4 - Complex.I * s 5) • matE 2 0 +
            (s 6 - Complex.I * s 7) • matE 3 0 +
            (s 0 - Complex.I * s 1) • matE 4 4 +
            ((S.δ₁ : ℂ) * s 2 - (S.δ₁ : ℂ) * Complex.I * s 3) • matE 5 4 +
            ((S.δ₂ : ℂ) * s 4 + (S.δ₂ : ℂ) * Complex.I * s 5) • matE 6 4 +
            (((S.δ₁ * S.δ₂ : ℤ) : ℂ) * s 6 +
              ((S.δ₁ * S.δ₂ : ℤ) : ℂ) * Complex.I * s 7) • matE 7 4) ∧
      (∀ s : Fin 8 → ℂ,
        complexSpinorNormSq p q (∑ i : Fin 8, s i • oddB S i) =
          (4⁻¹ : ℂ) * ∑ i : Fin 8, (Complex.normSq (s i) : ℂ)) := by
  have hsum := odd_subIdemp_summary S; have hcor := odd_corner_summary S
  have hbF := odd_basis_cols_lifts S false; have hbT := odd_basis_cols_lifts S true
  have hB0F : oddLift S false (oddB S 0) = colMat 0 (Pi.single 0 1) :=
    (odd_T_lifts S false).trans (matE_eq_colMat 0 0)
  have hB0T : oddLift S true (oddB S 0) = colMat 0 (Pi.single 0 1) :=
    (odd_T_lifts S true).trans (matE_eq_colMat 0 0)
  have hB1F : oddLift S false (oddB S 1) = colMat 0 (Pi.single 0 Complex.I) := by
    dsimp [oddB]; rw [odd_e45_T_lifts]; simp only [Bool.false_eq_true, ↓reduceIte, matE_eq_colMat]
    rw [smul_colMat]
    exact colMat_ext fun r ↦ by fin_cases r <;> simp
  have hB1T : oddLift S true (oddB S 1) = colMat 0 (Pi.single 0 (-Complex.I)) := by
    dsimp [oddB]; rw [odd_e45_T_lifts]; simp only [↓reduceIte, matE_eq_colMat]
    rw [smul_colMat]
    exact colMat_ext fun r ↦ by fin_cases r <;> simp
  have hsp : ∀ s : Fin 8 → ℂ,
      oddAlgEquiv S (∑ i : Fin 8, s i • oddB S i) =
        (colMat 0 ![s 0 + Complex.I * s 1, s 2 + Complex.I * s 3,
            s 4 - Complex.I * s 5, s 6 - Complex.I * s 7],
         colMat 0 ![s 0 - Complex.I * s 1, (S.δ₁ : ℂ) * s 2 - (S.δ₁ : ℂ) * Complex.I * s 3,
            (S.δ₂ : ℂ) * s 4 + (S.δ₂ : ℂ) * Complex.I * s 5,
            ((S.δ₁ * S.δ₂ : ℤ) : ℂ) * s 6 + ((S.δ₁ * S.δ₂ : ℤ) : ℂ) * Complex.I * s 7]) := by
    intro s; rw [map_sum, Fin.sum_univ_eight]
    simp only [map_smul, oddAlgEquiv_apply, hB0F, hB0T, hB1F, hB1T,
      hbF.1, hbF.2.1, hbF.2.2.1, hbF.2.2.2.1, hbF.2.2.2.2.1, hbF.2.2.2.2.2,
      hbT.1, hbT.2.1, hbT.2.2.1, hbT.2.2.2.1, hbT.2.2.2.2.1, hbT.2.2.2.2.2,
      Prod.smul_mk, Prod.mk_add_mk, smul_colMat, colMat_add]
    refine Prod.ext (colMat_ext fun r ↦ ?_) (colMat_ext fun r ↦ ?_) <;>
    · fin_cases r <;> simp <;> ring
  have hli : LinearIndependent ℂ (oddB S) := by
    refine Fintype.linearIndependent_iff.mpr fun g hg ↦ ?_
    have h0 := congrArg (oddAlgEquiv S) hg; rw [hsp g, map_zero] at h0
    have hf : ∀ r : Fin 4,
        (colMat 0 ![g 0 + Complex.I * g 1, g 2 + Complex.I * g 3,
          g 4 - Complex.I * g 5, g 6 - Complex.I * g 7] : Matrix (Fin 4) (Fin 4) ℂ) r 0 = 0 :=
      fun r ↦ congrFun (congrFun (congrArg Prod.fst h0) r) 0
    have ht : ∀ r : Fin 4,
        (colMat 0 ![g 0 - Complex.I * g 1, (S.δ₁ : ℂ) * g 2 - (S.δ₁ : ℂ) * Complex.I * g 3,
          (S.δ₂ : ℂ) * g 4 + (S.δ₂ : ℂ) * Complex.I * g 5,
          ((S.δ₁ * S.δ₂ : ℤ) : ℂ) * g 6 +
            ((S.δ₁ * S.δ₂ : ℤ) : ℂ) * Complex.I * g 7] : Matrix (Fin 4) (Fin 4) ℂ) r 0 = 0 :=
      fun r ↦ congrFun (congrFun (congrArg Prod.snd h0) r) 0
    have h0f := hf 0; have h1f := hf 1; have h2f := hf 2; have h3f := hf 3
    have h0t := ht 0; have h1t := ht 1; have h2t := ht 2; have h3t := ht 3
    simp only [colMat_apply, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at h0f h1f h2f h3f h0t h1t h2t h3t
    obtain ⟨hg0, hg1⟩ := eq_zero_of_add_sub_mul_I h0f h0t
    have h1t' : g 2 - Complex.I * g 3 = 0 := by
      rcases S.hδ₁ with h | h <;> rw [h] at h1t
      · linear_combination h1t
      · linear_combination -h1t
    obtain ⟨hg2, hg3⟩ := eq_zero_of_add_sub_mul_I h1f h1t'
    have h2t' : g 4 + Complex.I * g 5 = 0 := by
      rcases S.hδ₂ with h | h <;> rw [h] at h2t
      · linear_combination h2t
      · linear_combination -h2t
    obtain ⟨hg4, hg5⟩ := eq_zero_of_add_sub_mul_I h2t' h2f
    have h3t' : g 6 + Complex.I * g 7 = 0 := by
      rcases S.hδ₁ with h1 | h1 <;> rcases S.hδ₂ with h2 | h2 <;> rw [h1, h2] at h3t
      · linear_combination h3t
      · linear_combination -h3t
      · linear_combination -h3t
      · linear_combination h3t
    obtain ⟨hg6, hg7⟩ := eq_zero_of_add_sub_mul_I h3t' h3f
    intro i; fin_cases i <;> assumption
  have hmem : ∀ i : Fin 8, oddB S i ∈ (Ideal.span {oddT S} : Ideal (ComplexCl p q)) := fun i ↦ by
    fin_cases i <;>
      first | exact Ideal.subset_span rfl | exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  have hdim : Module.finrank ℂ (Ideal.span {oddT S} : Ideal (ComplexCl p q)) = 8 := by
    simpa [S.hpq] using finrank_span_complexCl_of_scalarTrace (p := p) (q := q) (k := 2)
      (by rw [S.hpq]; omega) hsum.1 (odd_scalarTrace_T S)
  have hid : (Ideal.span {oddT S, gCast S.a₂ • complexGen p q (oddE S.hpq 1) * oddT S,
      gCast S.a₄ • complexGen p q (oddE S.hpq 3) * oddT S,
      complexBlade p q {oddE S.hpq 1, oddE S.hpq 3} * oddT S} : Ideal (ComplexCl p q)) =
      Ideal.span {oddT S} := le_antisymm
    (Ideal.span_le.mpr fun _ h ↦ by
      rcases h with rfl | rfl | rfl | rfl
      · exact Ideal.subset_span rfl
      all_goals exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.subset_span (Set.mem_insert _ _))))
  have hcor_mul :
      oddT S * (oddT S * 1 * oddT S) = oddT S ∧
        oddT S * oddC S = oddB S 1 ∧
        oddB S 2 * (oddT S * 1 * oddT S) = oddB S 2 ∧
        oddB S 2 * oddC S = oddB S 3 ∧
        oddB S 4 * (oddT S * 1 * oddT S) = oddB S 4 ∧
        oddB S 4 * oddC S = -oddB S 5 ∧
        oddB S 6 * (oddT S * 1 * oddT S) = oddB S 6 ∧
        oddB S 6 * oddC S = -oddB S 7 := by
    refine ⟨by rw [hcor.1, hsum.1.eq], ?_,
      by rw [hcor.1]; dsimp [oddB]; rw [mul_assoc, hsum.1.eq], ?_,
      by rw [hcor.1]; dsimp [oddB]; rw [mul_assoc, hsum.1.eq], ?_,
      by rw [hcor.1]; dsimp [oddB]; rw [mul_assoc, hsum.1.eq], ?_⟩
    · apply (oddAlgEquiv S).injective
      simp only [map_mul, oddAlgEquiv_apply, odd_T_lifts, odd_c_lifts, Bool.false_eq_true,
        ↓reduceIte]
      change (matE 0 0 * (Complex.I • matE 0 0), matE 0 0 * ((-Complex.I) • matE 0 0)) =
        (oddLift S false (oddB S 1), oddLift S true (oddB S 1))
      dsimp [oddB]
      rw [odd_e45_T_lifts, odd_e45_T_lifts]
      simp [(isIdempotentElem_matE (0 : Fin 4)).eq]
    · apply (oddAlgEquiv S).injective
      simp only [map_mul, oddAlgEquiv_apply, odd_c_lifts, hbF.1, hbT.1, hbF.2.1, hbT.2.1]
      refine Prod.ext (Matrix.ext fun r u ↦ ?_) (Matrix.ext fun r u ↦ ?_)
      · fin_cases r <;> fin_cases u <;> simp [Matrix.mul_apply, colMat_apply, matE_apply]
      · fin_cases r <;> fin_cases u <;> simp [Matrix.mul_apply, colMat_apply, matE_apply]; ring
    · apply (oddAlgEquiv S).injective
      simp only [map_mul, map_neg, oddAlgEquiv_apply, odd_c_lifts, hbF.2.2.1, hbT.2.2.1,
        hbF.2.2.2.1, hbT.2.2.2.1]
      refine Prod.ext (Matrix.ext fun r u ↦ ?_) (Matrix.ext fun r u ↦ ?_)
      · fin_cases r <;> fin_cases u <;> simp [Matrix.mul_apply, colMat_apply, matE_apply]
      · fin_cases r <;> fin_cases u <;> simp [Matrix.mul_apply, colMat_apply, matE_apply]; ring
    · apply (oddAlgEquiv S).injective
      simp only [map_mul, map_neg, oddAlgEquiv_apply, odd_c_lifts, hbF.2.2.2.2.1, hbT.2.2.2.2.1,
        hbF.2.2.2.2.2, hbT.2.2.2.2.2]
      refine Prod.ext (Matrix.ext fun r u ↦ ?_) (Matrix.ext fun r u ↦ ?_)
      · fin_cases r <;> fin_cases u <;> simp [Matrix.mul_apply, colMat_apply, matE_apply]
      · fin_cases r <;> fin_cases u <;> simp [Matrix.mul_apply, colMat_apply, matE_apply]; ring
  have hnorm : ∀ s : Fin 8 → ℂ, complexSpinorNormSq p q (∑ i : Fin 8, s i • oddB S i) =
      (4⁻¹ : ℂ) * ∑ i : Fin 8, (Complex.normSq (s i) : ℂ) := fun s ↦ by
    have htr₁ : CliffordAlgebra.scalarTrace ((TauCeti.realCliffordForm p q).baseChange ℂ)
        (oddT₁ S) = (2 : ℂ)⁻¹ ^ (2 + 1) := by
      rw [oddT₁, map_smul, map_sub, map_smul, odd_scalarTrace_T, odd_scalarTrace_C]; norm_num
    have htr₂ : CliffordAlgebra.scalarTrace ((TauCeti.realCliffordForm p q).baseChange ℂ)
        (oddT₂ S) = (2 : ℂ)⁻¹ ^ (2 + 1) := by
      rw [oddT₂, map_smul, map_add, map_smul, odd_scalarTrace_T, odd_scalarTrace_C]; norm_num
    have hsub := odd_sub_lifts S; have hsp' := hsp s; rw [oddAlgEquiv_apply] at hsp'
    have hval := complexSpinorNormSq_odd_of_colMat (oddLift S false) (oddLift S true)
      (fun x y h ↦ (oddAlgEquiv S).injective (by simpa [oddAlgEquiv_apply] using h))
      (oddLift_adj S false) (oddLift_adj S true) hsub.1 hsub.2 htr₁ htr₂ (Prod.ext_iff.mp hsp')
    rw [hval, Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_eight]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hnsδ₁ : Complex.normSq
        ((S.δ₁ : ℂ) * s 2 - (S.δ₁ : ℂ) * Complex.I * s 3) =
        Complex.normSq (s 2 - Complex.I * s 3) := by
      rcases S.hδ₁ with h | h <;> rw [h]
      · simp
      · rw [show ((-1 : ℤ) : ℂ) * s 2 - ((-1 : ℤ) : ℂ) * Complex.I * s 3 =
            -(s 2 - Complex.I * s 3) by push_cast; ring, Complex.normSq_neg]
    have hnsδ₂ : Complex.normSq
        ((S.δ₂ : ℂ) * s 4 + (S.δ₂ : ℂ) * Complex.I * s 5) =
        Complex.normSq (s 4 + Complex.I * s 5) := by
      rcases S.hδ₂ with h | h <;> rw [h]
      · simp
      · rw [show ((-1 : ℤ) : ℂ) * s 4 + ((-1 : ℤ) : ℂ) * Complex.I * s 5 =
            -(s 4 + Complex.I * s 5) by push_cast; ring, Complex.normSq_neg]
    have hnsδ₁₂ : Complex.normSq
        (((S.δ₁ * S.δ₂ : ℤ) : ℂ) * s 6 + ((S.δ₁ * S.δ₂ : ℤ) : ℂ) * Complex.I * s 7) =
        Complex.normSq (s 6 + Complex.I * s 7) := by
      rcases S.hδ₁ with h1 | h1 <;> rcases S.hδ₂ with h2 | h2 <;> rw [h1, h2]
      · simp
      · rw [show ((1 * -1 : ℤ) : ℂ) * s 6 + ((1 * -1 : ℤ) : ℂ) * Complex.I * s 7 =
            -(s 6 + Complex.I * s 7) by push_cast; ring, Complex.normSq_neg]
      · rw [show ((-1 * 1 : ℤ) : ℂ) * s 6 + ((-1 * 1 : ℤ) : ℂ) * Complex.I * s 7 =
            -(s 6 + Complex.I * s 7) by push_cast; ring, Complex.normSq_neg]
      · simp
    rw [hnsδ₁, hnsδ₂, hnsδ₁₂]
    have hsum :
        ((Complex.normSq (s 0 + Complex.I * s 1) : ℂ) + Complex.normSq (s 2 + Complex.I * s 3) +
          Complex.normSq (s 4 - Complex.I * s 5) + Complex.normSq (s 6 - Complex.I * s 7)) +
        (Complex.normSq (s 0 - Complex.I * s 1) + Complex.normSq (s 2 - Complex.I * s 3) +
          Complex.normSq (s 4 + Complex.I * s 5) + Complex.normSq (s 6 + Complex.I * s 7)) =
        (Complex.normSq (s 0 + Complex.I * s 1) + Complex.normSq (s 0 - Complex.I * s 1)) +
        (Complex.normSq (s 2 + Complex.I * s 3) + Complex.normSq (s 2 - Complex.I * s 3)) +
        (Complex.normSq (s 4 + Complex.I * s 5) + Complex.normSq (s 4 - Complex.I * s 5)) +
        (Complex.normSq (s 6 + Complex.I * s 7) + Complex.normSq (s 6 - Complex.I * s 7)) := by
      ring
    rw [hsum, odd_polarize_normSq (s 0) (s 1), odd_polarize_normSq (s 2) (s 3),
      odd_polarize_normSq (s 4) (s 5), odd_polarize_normSq (s 6) (s 7)]
    norm_num; ring
  refine ⟨hli, ideal_span_eq_of_linearIndependent (oddT S) (oddB S) hmem hli hdim, hid, hcor_mul,
    fun s ↦ by rw [hsp s, blockDiagAlgHom_colMat_four]; simp, hnorm⟩

/-! ### $\mathbb{C} \otimes_{\mathbb{R}} Cl_{3,2} [\mathbb{C}(4) \oplus \mathbb{C}(4)]$ -/

private noncomputable def ccl32Spec : OddComplex4Spec 3 2 where
  hpq := rfl
  cG b := if b then
      ![![(1, 0), (-1, 0), (-1, 0), (1, 0)],
        ![(0, 1), (0, -1), (0, -1), (0, 1)],
        ![(-1, 0), (-1, 0), (1, 0), (1, 0)],
        ![(0, 1), (0, 1), (0, 1), (0, 1)],
        ![(1, 0), (1, 0), (-1, 0), (-1, 0)]]
    else
      ![![(1, 0), (-1, 0), (-1, 0), (1, 0)],
        ![(0, 1), (0, -1), (0, -1), (0, 1)],
        ![(-1, 0), (-1, 0), (1, 0), (1, 0)],
        ![(0, -1), (0, -1), (0, -1), (0, -1)],
        ![(1, 0), (1, 0), (-1, 0), (-1, 0)]]
  hsq := by decide
  hanti := by decide
  hadj := by decide
  g₁ := (0, 1); a₂ := (0, 1); a₄ := (0, 1); δ₁ := 1; δ₂ := -1
  hδ₁ := Or.inl rfl; hδ₂ := Or.inr rfl
  hT0 := by decide
  hTr := by decide
  hc45 := by decide
  he2 := by decide
  he4 := by decide
  he5 := by decide
  he24 := by decide
  he25 := by decide

/-- Row 1: orthogonal idempotent cube of $\mathbb{C} \otimes_{\mathbb{R}} Cl_{3,2}$
generated by $(\mathbf{e}_1, \mathrm{i}\mathbf{e}_{23})$. -/
noncomputable def ccl32P (ε : Fin 2 → Bool) : ComplexCl 3 2 :=
  involutionCube ![complexGen 3 2 0, Complex.I • complexBlade 3 2 {1, 2}] ε
theorem ccl32P_def (ε : Fin 2 → Bool) :
    ccl32P ε = involutionCube ![complexGen 3 2 0, Complex.I • complexBlade 3 2 {1, 2}] ε :=
  by rfl
theorem completeOrthogonalIdempotents_ccl32P : CompleteOrthogonalIdempotents ccl32P := by
  have hcl : ccl32P =
      involutionCube
        ![gCast (1, 0) • complexBlade 3 2 {0}, gCast (0, 1) • complexBlade 3 2 {1, 2}] := by
    funext ε; rw [ccl32P_def, gCast_one, gCast_I, one_smul, complexBlade_singleton]
  rw [hcl]
  exact completeOrthogonalIdempotents_two
    (complexBlade_smul_sq_one (p := 3) (q := 2) (g := (1, 0)) (s := {0}) (by decide))
    (complexBlade_smul_sq_one (p := 3) (q := 2) (g := (0, 1)) (s := {1, 2}) (by decide))
    (commute_complexBlade_smul (p := 3) (q := 2) (gCast (1, 0)) (gCast (0, 1))
      (s := {0}) (t := {1, 2}) (by decide))

/-- Row 1: table minimal left-ideal generator
$t = \frac{1}{4}(1 + \mathbf{e}_1)(1 + \mathrm{i}\mathbf{e}_{23})$ in
$\mathbb{C} \otimes_{\mathbb{R}} Cl_{3,2}$. -/
noncomputable def ccl32T : ComplexCl 3 2 := ccl32P ![true, true]
theorem ccl32T_def : ccl32T = ccl32P ![true, true] := by rfl

/-- Row 1: first primitive sub-idempotent $t_1 = \frac{1}{2}(t - \mathrm{i} t \mathbf{e}_{45} t)$
in $\mathbb{C} \otimes_{\mathbb{R}} Cl_{3,2}$. -/
noncomputable def ccl32T₁ : ComplexCl 3 2 :=
  (2⁻¹ : ℂ) • (ccl32T - Complex.I • (ccl32T * complexBlade 3 2 {3, 4} * ccl32T))
/-- Row 1: second primitive sub-idempotent $t_2 = \frac{1}{2}(t + \mathrm{i} t \mathbf{e}_{45} t)$
in $\mathbb{C} \otimes_{\mathbb{R}} Cl_{3,2}$. -/
noncomputable def ccl32T₂ : ComplexCl 3 2 :=
  (2⁻¹ : ℂ) • (ccl32T + Complex.I • (ccl32T * complexBlade 3 2 {3, 4} * ccl32T))
theorem ccl32T₁_def :
    ccl32T₁ = (2⁻¹ : ℂ) • (ccl32T - Complex.I • (ccl32T * complexBlade 3 2 {3, 4} * ccl32T)) :=
  by rfl
theorem ccl32T₂_def :
    ccl32T₂ = (2⁻¹ : ℂ) • (ccl32T + Complex.I • (ccl32T * complexBlade 3 2 {3, 4} * ccl32T)) :=
  by rfl

private lemma ccl32T_eq : ccl32T = oddT ccl32Spec := by
  change ccl32P ![true, true] = _; rw [ccl32P_def, oddT]
  simp [ccl32Spec, oddE, gCast_I]
private lemma ccl32T₁_eq : ccl32T₁ = oddT₁ ccl32Spec := by
  rw [ccl32T₁_def, oddT₁, oddC, ccl32T_eq]; simp [oddE]
private lemma ccl32T₂_eq : ccl32T₂ = oddT₂ ccl32Spec := by
  rw [ccl32T₂_def, oddT₂, oddC, ccl32T_eq]; simp [oddE]

/-- Row 4: canonical $\mathbb{C}$-algebra isomorphism
$\mathbb{C} \otimes_{\mathbb{R}} Cl_{3,2} \simeq_{\mathbb{C}} M_4(\mathbb{C}) \times
M_4(\mathbb{C})$. -/
noncomputable def ccl32AlgEquiv :
    ComplexCl 3 2 ≃ₐ[ℂ] Matrix (Fin 4) (Fin 4) ℂ × Matrix (Fin 4) (Fin 4) ℂ :=
  oddAlgEquiv ccl32Spec
private lemma ccl32AlgEquiv_eq (x : ComplexCl 3 2) :
    ccl32AlgEquiv x = oddAlgEquiv ccl32Spec x := rfl

theorem isIdempotentElem_ccl32T : IsIdempotentElem ccl32T :=
  ccl32T_eq ▸ (odd_subIdemp_summary ccl32Spec).1
theorem isIdempotentElem_ccl32T₁ : IsIdempotentElem ccl32T₁ :=
  ccl32T₁_eq ▸ (odd_subIdemp_summary ccl32Spec).2.1
theorem isIdempotentElem_ccl32T₂ : IsIdempotentElem ccl32T₂ :=
  ccl32T₂_eq ▸ (odd_subIdemp_summary ccl32Spec).2.2.1
/-- Row 1: `ccl32T₁` and `ccl32T₂` are primitive idempotents splitting `ccl32T`. -/
theorem isPrimitiveIdempotent_ccl32T₁ : TauCeti.IsPrimitiveIdempotent ccl32T₁ :=
  ccl32T₁_eq ▸ (odd_subIdemp_summary ccl32Spec).2.2.2.1
theorem isPrimitiveIdempotent_ccl32T₂ : TauCeti.IsPrimitiveIdempotent ccl32T₂ :=
  ccl32T₂_eq ▸ (odd_subIdemp_summary ccl32Spec).2.2.2.2.1
@[simp] theorem ccl32AlgEquiv_ccl32T : ccl32AlgEquiv ccl32T = (matE 0 0, matE 0 0) :=
  ccl32T_eq ▸ (odd_subIdemp_summary ccl32Spec).2.2.2.2.2.1
@[simp] theorem ccl32AlgEquiv_ccl32T₁ : ccl32AlgEquiv ccl32T₁ = (matE 0 0, 0) :=
  ccl32T₁_eq ▸ (odd_subIdemp_summary ccl32Spec).2.2.2.2.2.2.1
@[simp] theorem ccl32AlgEquiv_ccl32T₂ : ccl32AlgEquiv ccl32T₂ = (0, matE 0 0) :=
  ccl32T₂_eq ▸ (odd_subIdemp_summary ccl32Spec).2.2.2.2.2.2.2

/-- Row 4: $8 \times 8$ block-diagonal generator matrices for
$\mathbb{C} \otimes_{\mathbb{R}} Cl_{3,2}$ (`complexSpinorTablesOdd.tex` lines 307–314). -/
theorem ccl32_blockDiag_gen :
    blockDiagAlgHom ℂ 4 (ccl32AlgEquiv (complexGen 3 2 0)) =
        (matE 0 0 : Matrix (Fin 8) (Fin 8) ℂ) - matE 1 1 - matE 2 2 + matE 3 3 +
          matE 4 4 - matE 5 5 - matE 6 6 + matE 7 7 ∧
      blockDiagAlgHom ℂ 4 (ccl32AlgEquiv (complexGen 3 2 1)) =
        Complex.I • ((matE 0 1 : Matrix (Fin 8) (Fin 8) ℂ) - matE 1 0 - matE 2 3 + matE 3 2 +
          matE 4 5 - matE 5 4 - matE 6 7 + matE 7 6) ∧
      blockDiagAlgHom ℂ 4 (ccl32AlgEquiv (complexGen 3 2 2)) =
        -(matE 0 1 : Matrix (Fin 8) (Fin 8) ℂ) - matE 1 0 + matE 2 3 + matE 3 2 -
          matE 4 5 - matE 5 4 + matE 6 7 + matE 7 6 ∧
      blockDiagAlgHom ℂ 4 (ccl32AlgEquiv (complexGen 3 2 3)) =
        Complex.I • (-(matE 0 2 : Matrix (Fin 8) (Fin 8) ℂ) - matE 1 3 - matE 2 0 - matE 3 1 +
          matE 4 6 + matE 5 7 + matE 6 4 + matE 7 5) ∧
      blockDiagAlgHom ℂ 4 (ccl32AlgEquiv (complexGen 3 2 4)) =
        (matE 0 2 : Matrix (Fin 8) (Fin 8) ℂ) + matE 1 3 - matE 2 0 - matE 3 1 +
          matE 4 6 + matE 5 7 - matE 6 4 - matE 7 5 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [ccl32AlgEquiv_eq, oddAlgEquiv_gen]
  · simpa [ccl32Spec, odd5Sigma, gCast_vec4, gCast_one, gCast_neg_one, sub_eq_add_neg,
      add_assoc] using odd5_blockDiag_diag 1 (-1) (-1) 1 1 (-1) (-1) 1
  · simpa [ccl32Spec, odd5Sigma, gCast_vec4, gCast_I, gCast_neg_I, smul_add, smul_sub,
      sub_eq_add_neg, add_assoc] using
      odd5_blockDiag_swap12 Complex.I (-Complex.I) (-Complex.I) Complex.I
        Complex.I (-Complex.I) (-Complex.I) Complex.I
  · simpa [ccl32Spec, odd5Sigma, gCast_vec4, gCast_one, gCast_neg_one, sub_eq_add_neg,
      add_assoc] using odd5_blockDiag_swap12 (-1) (-1) 1 1 (-1) (-1) 1 1
  · simpa [ccl32Spec, odd5Sigma, gCast_vec4, gCast_I, gCast_neg_I, smul_add, smul_sub,
      sub_eq_add_neg, add_assoc] using
      odd5_blockDiag_swap13 (-Complex.I) (-Complex.I) (-Complex.I) (-Complex.I)
        Complex.I Complex.I Complex.I Complex.I
  · simpa [ccl32Spec, odd5Sigma, gCast_vec4, gCast_one, gCast_neg_one, sub_eq_add_neg,
      add_assoc] using odd5_blockDiag_swap13 1 1 (-1) (-1) 1 1 (-1) (-1)

/-- Row 2: two-sided corner basis $\{t 1 t, t \mathbf{e}_{45} t\}$ of
$\mathbb{C} \otimes_{\mathbb{R}} Cl_{3,2}$. -/
noncomputable def ccl32CornerBasis : Fin 2 → ComplexCl 3 2 :=
  ![ccl32T * 1 * ccl32T, ccl32T * complexBlade 3 2 {3, 4} * ccl32T]
theorem ccl32CornerBasis_def :
    ccl32CornerBasis = ![ccl32T * 1 * ccl32T, ccl32T * complexBlade 3 2 {3, 4} * ccl32T] := by
  rfl

/-- Row 2: corner ring isomorphism $t (\mathbb{C} \otimes_{\mathbb{R}} Cl_{3,2}) t \simeq
\mathbb{C} \times \mathbb{C}$. -/
noncomputable def ccl32CornerRingEquiv : isIdempotentElem_ccl32T.Corner ≃+* ℂ × ℂ :=
  cornerRingEquivOfMapProdDiagMatE 0 ccl32AlgEquiv.toRingEquiv isIdempotentElem_ccl32T
    ccl32AlgEquiv_ccl32T
@[simp] theorem ccl32CornerRingEquiv_apply (x : isIdempotentElem_ccl32T.Corner) :
    ccl32CornerRingEquiv x = ((ccl32AlgEquiv x.1).1 0 0, (ccl32AlgEquiv x.1).2 0 0) := by rfl

/-- Row 2: corner basis evaluations in $M_8(\mathbb{C})$ for
$\mathbb{C} \otimes_{\mathbb{R}} Cl_{3,2}$. -/
theorem ccl32_corner_basis :
    ccl32CornerBasis 0 = ccl32T ∧
      ccl32CornerBasis 1 = complexBlade 3 2 {3, 4} * ccl32T ∧
      blockDiagAlgHom ℂ 4 (ccl32AlgEquiv (ccl32CornerBasis 0)) =
        (matE 0 0 : Matrix (Fin 8) (Fin 8) ℂ) + matE 4 4 ∧
      blockDiagAlgHom ℂ 4 (ccl32AlgEquiv (ccl32CornerBasis 1)) =
        Complex.I • (matE 0 0 : Matrix (Fin 8) (Fin 8) ℂ) - Complex.I • matE 4 4 := by
  have hc := odd_corner_summary ccl32Spec
  rw [oddC, ← ccl32T_eq] at hc
  simpa [ccl32CornerBasis_def, ccl32AlgEquiv_eq, oddE] using hc

/-- Row 3 & 5: 8-element $\mathbb{C}$-basis of the minimal left ideal generated by `ccl32T`. -/
noncomputable def ccl32IdealBasis : Fin 8 → ComplexCl 3 2 :=
  ![ccl32T, complexBlade 3 2 {3, 4} * ccl32T, Complex.I • complexGen 3 2 1 * ccl32T,
    Complex.I • complexBlade 3 2 {1, 3, 4} * ccl32T, Complex.I • complexGen 3 2 3 * ccl32T,
    Complex.I • complexGen 3 2 4 * ccl32T, complexBlade 3 2 {1, 3} * ccl32T,
    complexBlade 3 2 {1, 4} * ccl32T]
theorem ccl32IdealBasis_def :
    ccl32IdealBasis = ![ccl32T, complexBlade 3 2 {3, 4} * ccl32T,
      Complex.I • complexGen 3 2 1 * ccl32T, Complex.I • complexBlade 3 2 {1, 3, 4} * ccl32T,
      Complex.I • complexGen 3 2 3 * ccl32T, Complex.I • complexGen 3 2 4 * ccl32T,
      complexBlade 3 2 {1, 3} * ccl32T, complexBlade 3 2 {1, 4} * ccl32T] := by rfl
private lemma ccl32IdealBasis_eq : ccl32IdealBasis = oddB ccl32Spec := by
  ext i; fin_cases i <;>
    simp [ccl32IdealBasis_def, oddB, ccl32T_eq, ccl32Spec, oddE, gCast_I]

/-- Row 3: linear independence, full left-ideal span, and corner generation for
$\mathbb{C} \otimes_{\mathbb{R}} Cl_{3,2}$. -/
theorem ccl32_ideal_span :
    LinearIndependent ℂ ccl32IdealBasis ∧
      Submodule.span ℂ (Set.range ccl32IdealBasis) =
        (Ideal.span {ccl32T} : Ideal (ComplexCl 3 2)).restrictScalars ℂ ∧
      (Ideal.span {ccl32T, Complex.I • complexGen 3 2 1 * ccl32T,
          Complex.I • complexGen 3 2 3 * ccl32T,
          complexBlade 3 2 {1, 3} * ccl32T} : Ideal (ComplexCl 3 2)) =
        Ideal.span {ccl32T} ∧
      ccl32T * ccl32CornerBasis 0 = ccl32T ∧
      ccl32T * ccl32CornerBasis 1 = complexBlade 3 2 {3, 4} * ccl32T ∧
      (Complex.I • complexGen 3 2 1 * ccl32T) * ccl32CornerBasis 0 =
        Complex.I • complexGen 3 2 1 * ccl32T ∧
      (Complex.I • complexGen 3 2 1 * ccl32T) * ccl32CornerBasis 1 =
        Complex.I • complexBlade 3 2 {1, 3, 4} * ccl32T ∧
      (Complex.I • complexGen 3 2 3 * ccl32T) * ccl32CornerBasis 0 =
        Complex.I • complexGen 3 2 3 * ccl32T ∧
      (Complex.I • complexGen 3 2 3 * ccl32T) * ccl32CornerBasis 1 =
        -(Complex.I • complexGen 3 2 4 * ccl32T) ∧
      (complexBlade 3 2 {1, 3} * ccl32T) * ccl32CornerBasis 0 =
        complexBlade 3 2 {1, 3} * ccl32T ∧
      (complexBlade 3 2 {1, 3} * ccl32T) * ccl32CornerBasis 1 =
        -(complexBlade 3 2 {1, 4} * ccl32T) := by
  have hs := odd_ideal_and_spinor_summary ccl32Spec
  rw [← ccl32IdealBasis_eq, ← ccl32T_eq] at hs
  have hm := hs.2.2.2.1
  rw [oddC, ← ccl32T_eq] at hm
  refine ⟨hs.1, hs.2.1, ?_, hm.1, hm.2.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [ccl32Spec, oddE, gCast_I] using hs.2.2.1
  · simpa [ccl32CornerBasis_def, ccl32IdealBasis_def, ccl32Spec, oddE, gCast_I] using hm.2.2.1
  · simpa [ccl32CornerBasis_def, ccl32IdealBasis_def, ccl32Spec, oddE, gCast_I] using hm.2.2.2.1
  · simpa [ccl32CornerBasis_def, ccl32IdealBasis_def, ccl32Spec, oddE, gCast_I] using hm.2.2.2.2.1
  · simpa [ccl32CornerBasis_def, ccl32IdealBasis_def, ccl32Spec, oddE, gCast_I] using
      hm.2.2.2.2.2.1
  · simpa [ccl32CornerBasis_def, ccl32IdealBasis_def, ccl32Spec, oddE, gCast_I] using
      hm.2.2.2.2.2.2.1
  · simpa [ccl32CornerBasis_def, ccl32IdealBasis_def, ccl32Spec, oddE, gCast_I] using
      hm.2.2.2.2.2.2.2

/-- Row 5: general algebraic spinor $\Psi(s)$ in
$(\mathbb{C} \otimes_{\mathbb{R}} Cl_{3,2}) t$. -/
noncomputable def ccl32Spinor (s : Fin 8 → ℂ) : ComplexCl 3 2 :=
  (s 0 • 1 + s 1 • complexBlade 3 2 {3, 4} + (Complex.I * s 2) • complexGen 3 2 1 +
    (Complex.I * s 3) • complexBlade 3 2 {1, 3, 4} + (Complex.I * s 4) • complexGen 3 2 3 +
    (Complex.I * s 5) • complexGen 3 2 4 + s 6 • complexBlade 3 2 {1, 3} +
    s 7 • complexBlade 3 2 {1, 4}) * ccl32T
theorem ccl32Spinor_def (s : Fin 8 → ℂ) :
    ccl32Spinor s = (s 0 • 1 + s 1 • complexBlade 3 2 {3, 4} +
      (Complex.I * s 2) • complexGen 3 2 1 + (Complex.I * s 3) • complexBlade 3 2 {1, 3, 4} +
      (Complex.I * s 4) • complexGen 3 2 3 + (Complex.I * s 5) • complexGen 3 2 4 +
      s 6 • complexBlade 3 2 {1, 3} + s 7 • complexBlade 3 2 {1, 4}) * ccl32T := by rfl
private lemma ccl32Spinor_eq_sum (s : Fin 8 → ℂ) :
    ccl32Spinor s = ∑ i : Fin 8, s i • ccl32IdealBasis i := by
  simp only [ccl32Spinor_def, ccl32IdealBasis_def, Fin.sum_univ_eight, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, add_mul, smul_mul_assoc, one_mul, add_assoc,
    smul_smul, mul_comm _ Complex.I]

/-- Row 6: $8 \times 8$ block-diagonal matrix expansion of `ccl32Spinor s`. -/
theorem ccl32_blockDiag_spinor (s : Fin 8 → ℂ) :
    blockDiagAlgHom ℂ 4 (ccl32AlgEquiv (ccl32Spinor s)) =
      (s 0 + Complex.I * s 1) • (matE 0 0 : Matrix (Fin 8) (Fin 8) ℂ) +
        (s 2 + Complex.I * s 3) • matE 1 0 +
        (s 4 - Complex.I * s 5) • matE 2 0 +
        (s 6 - Complex.I * s 7) • matE 3 0 +
        (s 0 - Complex.I * s 1) • matE 4 4 +
        (s 2 - Complex.I * s 3) • matE 5 4 +
        (-s 4 - Complex.I * s 5) • matE 6 4 +
        (-s 6 - Complex.I * s 7) • matE 7 4 := by
  have hs := (odd_ideal_and_spinor_summary ccl32Spec).2.2.2.2.1 s
  rw [← ccl32IdealBasis_eq, ← ccl32Spinor_eq_sum] at hs
  simpa [ccl32AlgEquiv_eq, ccl32Spec, sub_eq_add_neg] using hs

/-- Row 7: squared Hermitian spinor norm
$-\langle \mathbf{e}_{45} \widetilde{\Psi}^* \mathbf{e}_{45} \Psi \rangle_0 =
\frac{1}{4}\sum_{i=1}^8 |s_i|^2$ in $\mathbb{C} \otimes_{\mathbb{R}} Cl_{3,2}$. -/
theorem ccl32Spinor_normSq (s : Fin 8 → ℂ) :
    complexSpinorNormSq 3 2 (ccl32Spinor s) =
        -CliffordAlgebra.scalarTrace ((TauCeti.realCliffordForm 3 2).baseChange ℂ)
          (complexBlade 3 2 {3, 4} *
            CliffordAlgebra.complexConj (TauCeti.realCliffordForm 3 2)
              (CliffordAlgebra.reverse (ccl32Spinor s)) *
            complexBlade 3 2 {3, 4} * ccl32Spinor s) ∧
      complexSpinorNormSq 3 2 (ccl32Spinor s) =
        (4⁻¹ : ℂ) * ∑ i : Fin 8, (Complex.normSq (s i) : ℂ) := by
  refine ⟨?_, ?_⟩
  · have hdag := complexDagger_eq_negBlade_reverse (p := 3) (q := 2) (by decide) (ccl32Spinor s)
    have h3 : (⟨3, by omega⟩ : Fin 5) = 3 := rfl
    have h4 : (⟨3 + 1, by omega⟩ : Fin 5) = 4 := rfl
    rw [negIndexFinset_two 3, h3, h4, show 2 * (2 + 1) / 2 = 3 by norm_num,
      show (-1 : ℂ) ^ 3 = -1 by norm_num, neg_one_smul] at hdag
    rw [complexSpinorNormSq_def, hdag, neg_mul, map_neg]
  · have hs := (odd_ideal_and_spinor_summary ccl32Spec).2.2.2.2.2 s
    rwa [← ccl32IdealBasis_eq, ← ccl32Spinor_eq_sum] at hs

/-! ### $\mathbb{C} \otimes_{\mathbb{R}} Cl_{2,3} [\mathbb{C}(4) \oplus \mathbb{C}(4)]$ -/

private noncomputable def ccl23Spec : OddComplex4Spec 2 3 where
  hpq := rfl
  cG b := if b then
      ![![(1, 0), (-1, 0), (-1, 0), (1, 0)],
        ![(-1, 0), (-1, 0), (-1, 0), (-1, 0)],
        ![(1, 0), (-1, 0), (1, 0), (-1, 0)],
        ![(-1, 0), (1, 0), (1, 0), (-1, 0)],
        ![(0, 1), (0, -1), (0, 1), (0, -1)]]
    else
      ![![(1, 0), (-1, 0), (-1, 0), (1, 0)],
        ![(1, 0), (1, 0), (1, 0), (1, 0)],
        ![(-1, 0), (1, 0), (-1, 0), (1, 0)],
        ![(-1, 0), (1, 0), (1, 0), (-1, 0)],
        ![(0, -1), (0, 1), (0, -1), (0, 1)]]
  hsq := by decide
  hanti := by decide
  hadj := by decide
  g₁ := (1, 0); a₂ := (1, 0); a₄ := (1, 0); δ₁ := -1; δ₂ := 1
  hδ₁ := Or.inr rfl; hδ₂ := Or.inl rfl
  hT0 := by decide
  hTr := by decide
  hc45 := by decide
  he2 := by decide
  he4 := by decide
  he5 := by decide
  he24 := by decide
  he25 := by decide

/-- Row 1: orthogonal idempotent cube of $\mathbb{C} \otimes_{\mathbb{R}} Cl_{2,3}$
generated by $(\mathbf{e}_1, \mathbf{e}_{23})$. -/
noncomputable def ccl23P (ε : Fin 2 → Bool) : ComplexCl 2 3 :=
  involutionCube ![complexGen 2 3 0, complexBlade 2 3 {1, 2}] ε
theorem ccl23P_def (ε : Fin 2 → Bool) :
    ccl23P ε = involutionCube ![complexGen 2 3 0, complexBlade 2 3 {1, 2}] ε := by rfl
theorem completeOrthogonalIdempotents_ccl23P : CompleteOrthogonalIdempotents ccl23P := by
  have hcl : ccl23P =
      involutionCube
        ![gCast (1, 0) • complexBlade 2 3 {0}, gCast (1, 0) • complexBlade 2 3 {1, 2}] := by
    funext ε; rw [ccl23P_def, gCast_one, one_smul, one_smul, complexBlade_singleton]
  rw [hcl]
  exact completeOrthogonalIdempotents_two
    (complexBlade_smul_sq_one (p := 2) (q := 3) (g := (1, 0)) (s := {0}) (by decide))
    (complexBlade_smul_sq_one (p := 2) (q := 3) (g := (1, 0)) (s := {1, 2}) (by decide))
    (commute_complexBlade_smul (p := 2) (q := 3) (gCast (1, 0)) (gCast (1, 0))
      (s := {0}) (t := {1, 2}) (by decide))

/-- Row 1: table minimal left-ideal generator
$t = \frac{1}{4}(1 + \mathbf{e}_1)(1 + \mathbf{e}_{23})$ in
$\mathbb{C} \otimes_{\mathbb{R}} Cl_{2,3}$. -/
noncomputable def ccl23T : ComplexCl 2 3 := ccl23P ![true, true]
theorem ccl23T_def : ccl23T = ccl23P ![true, true] := by rfl

/-- Row 1: first primitive sub-idempotent $t_1 = \frac{1}{2}(t - \mathrm{i} t \mathbf{e}_{45} t)$
in $\mathbb{C} \otimes_{\mathbb{R}} Cl_{2,3}$. -/
noncomputable def ccl23T₁ : ComplexCl 2 3 :=
  (2⁻¹ : ℂ) • (ccl23T - Complex.I • (ccl23T * complexBlade 2 3 {3, 4} * ccl23T))
/-- Row 1: second primitive sub-idempotent $t_2 = \frac{1}{2}(t + \mathrm{i} t \mathbf{e}_{45} t)$
in $\mathbb{C} \otimes_{\mathbb{R}} Cl_{2,3}$. -/
noncomputable def ccl23T₂ : ComplexCl 2 3 :=
  (2⁻¹ : ℂ) • (ccl23T + Complex.I • (ccl23T * complexBlade 2 3 {3, 4} * ccl23T))
theorem ccl23T₁_def :
    ccl23T₁ = (2⁻¹ : ℂ) • (ccl23T - Complex.I • (ccl23T * complexBlade 2 3 {3, 4} * ccl23T)) :=
  by rfl
theorem ccl23T₂_def :
    ccl23T₂ = (2⁻¹ : ℂ) • (ccl23T + Complex.I • (ccl23T * complexBlade 2 3 {3, 4} * ccl23T)) :=
  by rfl

private lemma ccl23T_eq : ccl23T = oddT ccl23Spec := by
  change ccl23P ![true, true] = _; rw [ccl23P_def, oddT]
  simp [ccl23Spec, oddE, gCast_one]
private lemma ccl23T₁_eq : ccl23T₁ = oddT₁ ccl23Spec := by
  rw [ccl23T₁_def, oddT₁, oddC, ccl23T_eq]; simp [oddE]
private lemma ccl23T₂_eq : ccl23T₂ = oddT₂ ccl23Spec := by
  rw [ccl23T₂_def, oddT₂, oddC, ccl23T_eq]; simp [oddE]

/-- Row 4: canonical $\mathbb{C}$-algebra isomorphism
$\mathbb{C} \otimes_{\mathbb{R}} Cl_{2,3} \simeq_{\mathbb{C}} M_4(\mathbb{C}) \times
M_4(\mathbb{C})$. -/
noncomputable def ccl23AlgEquiv :
    ComplexCl 2 3 ≃ₐ[ℂ] Matrix (Fin 4) (Fin 4) ℂ × Matrix (Fin 4) (Fin 4) ℂ :=
  oddAlgEquiv ccl23Spec
private lemma ccl23AlgEquiv_eq (x : ComplexCl 2 3) :
    ccl23AlgEquiv x = oddAlgEquiv ccl23Spec x := rfl

theorem isIdempotentElem_ccl23T : IsIdempotentElem ccl23T :=
  ccl23T_eq ▸ (odd_subIdemp_summary ccl23Spec).1
theorem isIdempotentElem_ccl23T₁ : IsIdempotentElem ccl23T₁ :=
  ccl23T₁_eq ▸ (odd_subIdemp_summary ccl23Spec).2.1
theorem isIdempotentElem_ccl23T₂ : IsIdempotentElem ccl23T₂ :=
  ccl23T₂_eq ▸ (odd_subIdemp_summary ccl23Spec).2.2.1
/-- Row 1: `ccl23T₁` and `ccl23T₂` are primitive idempotents splitting `ccl23T`. -/
theorem isPrimitiveIdempotent_ccl23T₁ : TauCeti.IsPrimitiveIdempotent ccl23T₁ :=
  ccl23T₁_eq ▸ (odd_subIdemp_summary ccl23Spec).2.2.2.1
theorem isPrimitiveIdempotent_ccl23T₂ : TauCeti.IsPrimitiveIdempotent ccl23T₂ :=
  ccl23T₂_eq ▸ (odd_subIdemp_summary ccl23Spec).2.2.2.2.1
@[simp] theorem ccl23AlgEquiv_ccl23T : ccl23AlgEquiv ccl23T = (matE 0 0, matE 0 0) :=
  ccl23T_eq ▸ (odd_subIdemp_summary ccl23Spec).2.2.2.2.2.1
@[simp] theorem ccl23AlgEquiv_ccl23T₁ : ccl23AlgEquiv ccl23T₁ = (matE 0 0, 0) :=
  ccl23T₁_eq ▸ (odd_subIdemp_summary ccl23Spec).2.2.2.2.2.2.1
@[simp] theorem ccl23AlgEquiv_ccl23T₂ : ccl23AlgEquiv ccl23T₂ = (0, matE 0 0) :=
  ccl23T₂_eq ▸ (odd_subIdemp_summary ccl23Spec).2.2.2.2.2.2.2

/-- Row 4: $8 \times 8$ block-diagonal generator matrices for
$\mathbb{C} \otimes_{\mathbb{R}} Cl_{2,3}$ (`complexSpinorTablesOdd.tex` lines 317–324). -/
theorem ccl23_blockDiag_gen :
    blockDiagAlgHom ℂ 4 (ccl23AlgEquiv (complexGen 2 3 0)) =
        (matE 0 0 : Matrix (Fin 8) (Fin 8) ℂ) - matE 1 1 - matE 2 2 + matE 3 3 +
          matE 4 4 - matE 5 5 - matE 6 6 + matE 7 7 ∧
      blockDiagAlgHom ℂ 4 (ccl23AlgEquiv (complexGen 2 3 1)) =
        (matE 0 1 : Matrix (Fin 8) (Fin 8) ℂ) + matE 1 0 + matE 2 3 + matE 3 2 -
          matE 4 5 - matE 5 4 - matE 6 7 - matE 7 6 ∧
      blockDiagAlgHom ℂ 4 (ccl23AlgEquiv (complexGen 2 3 2)) =
        -(matE 0 1 : Matrix (Fin 8) (Fin 8) ℂ) + matE 1 0 - matE 2 3 + matE 3 2 +
          matE 4 5 - matE 5 4 + matE 6 7 - matE 7 6 ∧
      blockDiagAlgHom ℂ 4 (ccl23AlgEquiv (complexGen 2 3 3)) =
        -(matE 0 2 : Matrix (Fin 8) (Fin 8) ℂ) + matE 1 3 + matE 2 0 - matE 3 1 -
          matE 4 6 + matE 5 7 + matE 6 4 - matE 7 5 ∧
      blockDiagAlgHom ℂ 4 (ccl23AlgEquiv (complexGen 2 3 4)) =
        Complex.I • (-(matE 0 2 : Matrix (Fin 8) (Fin 8) ℂ) + matE 1 3 - matE 2 0 + matE 3 1 +
          matE 4 6 - matE 5 7 + matE 6 4 - matE 7 5) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [ccl23AlgEquiv_eq, oddAlgEquiv_gen]
  · simpa [ccl23Spec, odd5Sigma, gCast_vec4, gCast_one, gCast_neg_one, sub_eq_add_neg,
      add_assoc] using odd5_blockDiag_diag 1 (-1) (-1) 1 1 (-1) (-1) 1
  · simpa [ccl23Spec, odd5Sigma, gCast_vec4, gCast_one, gCast_neg_one, sub_eq_add_neg,
      add_assoc] using odd5_blockDiag_swap12 1 1 1 1 (-1) (-1) (-1) (-1)
  · simpa [ccl23Spec, odd5Sigma, gCast_vec4, gCast_one, gCast_neg_one, sub_eq_add_neg,
      add_assoc] using odd5_blockDiag_swap12 (-1) 1 (-1) 1 1 (-1) 1 (-1)
  · simpa [ccl23Spec, odd5Sigma, gCast_vec4, gCast_one, gCast_neg_one, sub_eq_add_neg,
      add_assoc] using odd5_blockDiag_swap13 (-1) 1 1 (-1) (-1) 1 1 (-1)
  · simpa [ccl23Spec, odd5Sigma, gCast_vec4, gCast_I, gCast_neg_I, smul_add, smul_sub,
      sub_eq_add_neg, add_assoc] using
      odd5_blockDiag_swap13 (-Complex.I) Complex.I (-Complex.I) Complex.I
        Complex.I (-Complex.I) Complex.I (-Complex.I)

/-- Row 2: two-sided corner basis $\{t 1 t, t \mathbf{e}_{45} t\}$ of
$\mathbb{C} \otimes_{\mathbb{R}} Cl_{2,3}$. -/
noncomputable def ccl23CornerBasis : Fin 2 → ComplexCl 2 3 :=
  ![ccl23T * 1 * ccl23T, ccl23T * complexBlade 2 3 {3, 4} * ccl23T]
theorem ccl23CornerBasis_def :
    ccl23CornerBasis = ![ccl23T * 1 * ccl23T, ccl23T * complexBlade 2 3 {3, 4} * ccl23T] := by
  rfl

/-- Row 2: corner ring isomorphism $t (\mathbb{C} \otimes_{\mathbb{R}} Cl_{2,3}) t \simeq
\mathbb{C} \times \mathbb{C}$. -/
noncomputable def ccl23CornerRingEquiv : isIdempotentElem_ccl23T.Corner ≃+* ℂ × ℂ :=
  cornerRingEquivOfMapProdDiagMatE 0 ccl23AlgEquiv.toRingEquiv isIdempotentElem_ccl23T
    ccl23AlgEquiv_ccl23T
@[simp] theorem ccl23CornerRingEquiv_apply (x : isIdempotentElem_ccl23T.Corner) :
    ccl23CornerRingEquiv x = ((ccl23AlgEquiv x.1).1 0 0, (ccl23AlgEquiv x.1).2 0 0) := by rfl

/-- Row 2: corner basis evaluations in $M_8(\mathbb{C})$ for
$\mathbb{C} \otimes_{\mathbb{R}} Cl_{2,3}$. -/
theorem ccl23_corner_basis :
    ccl23CornerBasis 0 = ccl23T ∧
      ccl23CornerBasis 1 = complexBlade 2 3 {3, 4} * ccl23T ∧
      blockDiagAlgHom ℂ 4 (ccl23AlgEquiv (ccl23CornerBasis 0)) =
        (matE 0 0 : Matrix (Fin 8) (Fin 8) ℂ) + matE 4 4 ∧
      blockDiagAlgHom ℂ 4 (ccl23AlgEquiv (ccl23CornerBasis 1)) =
        Complex.I • (matE 0 0 : Matrix (Fin 8) (Fin 8) ℂ) - Complex.I • matE 4 4 := by
  have hc := odd_corner_summary ccl23Spec
  rw [oddC, ← ccl23T_eq] at hc
  simpa [ccl23CornerBasis_def, ccl23AlgEquiv_eq, oddE] using hc

/-- Row 3 & 5: 8-element $\mathbb{C}$-basis of the minimal left ideal generated by `ccl23T`. -/
noncomputable def ccl23IdealBasis : Fin 8 → ComplexCl 2 3 :=
  ![ccl23T, complexBlade 2 3 {3, 4} * ccl23T, complexGen 2 3 1 * ccl23T,
    complexBlade 2 3 {1, 3, 4} * ccl23T, complexGen 2 3 3 * ccl23T,
    complexGen 2 3 4 * ccl23T, complexBlade 2 3 {1, 3} * ccl23T,
    complexBlade 2 3 {1, 4} * ccl23T]
theorem ccl23IdealBasis_def :
    ccl23IdealBasis = ![ccl23T, complexBlade 2 3 {3, 4} * ccl23T, complexGen 2 3 1 * ccl23T,
      complexBlade 2 3 {1, 3, 4} * ccl23T, complexGen 2 3 3 * ccl23T,
      complexGen 2 3 4 * ccl23T, complexBlade 2 3 {1, 3} * ccl23T,
      complexBlade 2 3 {1, 4} * ccl23T] := by rfl
private lemma ccl23IdealBasis_eq : ccl23IdealBasis = oddB ccl23Spec := by
  ext i; fin_cases i <;>
    simp [ccl23IdealBasis_def, oddB, ccl23T_eq, ccl23Spec, oddE, gCast_one]

/-- Row 3: linear independence, full left-ideal span, and corner generation for
$\mathbb{C} \otimes_{\mathbb{R}} Cl_{2,3}$. -/
theorem ccl23_ideal_span :
    LinearIndependent ℂ ccl23IdealBasis ∧
      Submodule.span ℂ (Set.range ccl23IdealBasis) =
        (Ideal.span {ccl23T} : Ideal (ComplexCl 2 3)).restrictScalars ℂ ∧
      (Ideal.span {ccl23T, complexGen 2 3 1 * ccl23T, complexGen 2 3 3 * ccl23T,
          complexBlade 2 3 {1, 3} * ccl23T} : Ideal (ComplexCl 2 3)) =
        Ideal.span {ccl23T} ∧
      ccl23T * ccl23CornerBasis 0 = ccl23T ∧
      ccl23T * ccl23CornerBasis 1 = complexBlade 2 3 {3, 4} * ccl23T ∧
      (complexGen 2 3 1 * ccl23T) * ccl23CornerBasis 0 = complexGen 2 3 1 * ccl23T ∧
      (complexGen 2 3 1 * ccl23T) * ccl23CornerBasis 1 =
        complexBlade 2 3 {1, 3, 4} * ccl23T ∧
      (complexGen 2 3 3 * ccl23T) * ccl23CornerBasis 0 = complexGen 2 3 3 * ccl23T ∧
      (complexGen 2 3 3 * ccl23T) * ccl23CornerBasis 1 = -(complexGen 2 3 4 * ccl23T) ∧
      (complexBlade 2 3 {1, 3} * ccl23T) * ccl23CornerBasis 0 =
        complexBlade 2 3 {1, 3} * ccl23T ∧
      (complexBlade 2 3 {1, 3} * ccl23T) * ccl23CornerBasis 1 =
        -(complexBlade 2 3 {1, 4} * ccl23T) := by
  have hs := odd_ideal_and_spinor_summary ccl23Spec
  rw [← ccl23IdealBasis_eq, ← ccl23T_eq] at hs
  have hm := hs.2.2.2.1
  rw [oddC, ← ccl23T_eq] at hm
  refine ⟨hs.1, hs.2.1, ?_, hm.1, hm.2.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [ccl23Spec, oddE, gCast_one] using hs.2.2.1
  · simpa [ccl23CornerBasis_def, ccl23IdealBasis_def, ccl23Spec, oddE, gCast_one] using hm.2.2.1
  · simpa [ccl23CornerBasis_def, ccl23IdealBasis_def, ccl23Spec, oddE, gCast_one] using
      hm.2.2.2.1
  · simpa [ccl23CornerBasis_def, ccl23IdealBasis_def, ccl23Spec, oddE, gCast_one] using
      hm.2.2.2.2.1
  · simpa [ccl23CornerBasis_def, ccl23IdealBasis_def, ccl23Spec, oddE, gCast_one] using
      hm.2.2.2.2.2.1
  · simpa [ccl23CornerBasis_def, ccl23IdealBasis_def, ccl23Spec, oddE, gCast_one] using
      hm.2.2.2.2.2.2.1
  · simpa [ccl23CornerBasis_def, ccl23IdealBasis_def, ccl23Spec, oddE, gCast_one] using
      hm.2.2.2.2.2.2.2

/-- Row 5: general algebraic spinor $\Psi(s)$ in
$(\mathbb{C} \otimes_{\mathbb{R}} Cl_{2,3}) t$. -/
noncomputable def ccl23Spinor (s : Fin 8 → ℂ) : ComplexCl 2 3 :=
  (s 0 • 1 + s 1 • complexBlade 2 3 {3, 4} + s 2 • complexGen 2 3 1 +
    s 3 • complexBlade 2 3 {1, 3, 4} + s 4 • complexGen 2 3 3 +
    s 5 • complexGen 2 3 4 + s 6 • complexBlade 2 3 {1, 3} +
    s 7 • complexBlade 2 3 {1, 4}) * ccl23T
theorem ccl23Spinor_def (s : Fin 8 → ℂ) :
    ccl23Spinor s = (s 0 • 1 + s 1 • complexBlade 2 3 {3, 4} + s 2 • complexGen 2 3 1 +
      s 3 • complexBlade 2 3 {1, 3, 4} + s 4 • complexGen 2 3 3 +
      s 5 • complexGen 2 3 4 + s 6 • complexBlade 2 3 {1, 3} +
      s 7 • complexBlade 2 3 {1, 4}) * ccl23T := by rfl
private lemma ccl23Spinor_eq_sum (s : Fin 8 → ℂ) :
    ccl23Spinor s = ∑ i : Fin 8, s i • ccl23IdealBasis i := by
  simp only [ccl23Spinor_def, ccl23IdealBasis_def, Fin.sum_univ_eight, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, add_mul, smul_mul_assoc, one_mul, add_assoc]

/-- Row 6: $8 \times 8$ block-diagonal matrix expansion of `ccl23Spinor s`. -/
theorem ccl23_blockDiag_spinor (s : Fin 8 → ℂ) :
    blockDiagAlgHom ℂ 4 (ccl23AlgEquiv (ccl23Spinor s)) =
      (s 0 + Complex.I * s 1) • (matE 0 0 : Matrix (Fin 8) (Fin 8) ℂ) +
        (s 2 + Complex.I * s 3) • matE 1 0 +
        (s 4 - Complex.I * s 5) • matE 2 0 +
        (s 6 - Complex.I * s 7) • matE 3 0 +
        (s 0 - Complex.I * s 1) • matE 4 4 +
        (-s 2 + Complex.I * s 3) • matE 5 4 +
        (s 4 + Complex.I * s 5) • matE 6 4 +
        (-s 6 - Complex.I * s 7) • matE 7 4 := by
  have hs := (odd_ideal_and_spinor_summary ccl23Spec).2.2.2.2.1 s
  rw [← ccl23IdealBasis_eq, ← ccl23Spinor_eq_sum] at hs
  simpa [ccl23AlgEquiv_eq, ccl23Spec, sub_eq_add_neg] using hs

/-- Row 7: squared Hermitian spinor norm
$-\langle \mathbf{e}_{12} \cliffordconjugate{\Psi}^* \mathbf{e}_{12} \Psi \rangle_0 =
\frac{1}{4}\sum_{i=1}^8 |s_i|^2$ in $\mathbb{C} \otimes_{\mathbb{R}} Cl_{2,3}$. -/
theorem ccl23Spinor_normSq (s : Fin 8 → ℂ) :
    complexSpinorNormSq 2 3 (ccl23Spinor s) =
        -CliffordAlgebra.scalarTrace ((TauCeti.realCliffordForm 2 3).baseChange ℂ)
          (complexBlade 2 3 {0, 1} *
            CliffordAlgebra.complexConj (TauCeti.realCliffordForm 2 3) (star (ccl23Spinor s)) *
            complexBlade 2 3 {0, 1} * ccl23Spinor s) ∧
      complexSpinorNormSq 2 3 (ccl23Spinor s) =
        (4⁻¹ : ℂ) * ∑ i : Fin 8, (Complex.normSq (s i) : ℂ) := by
  refine ⟨?_, ?_⟩
  · have hdag := complexDagger_eq_posBlade_star (p := 2) (q := 3) (by decide) (ccl23Spinor s)
    rw [posIndexFinset_two, show 2 * (2 - 1) / 2 = 1 by norm_num, pow_one, neg_one_smul] at hdag
    rw [complexSpinorNormSq_def, hdag, neg_mul, map_neg]
  · have hs := (odd_ideal_and_spinor_summary ccl23Spec).2.2.2.2.2 s
    rwa [← ccl23IdealBasis_eq, ← ccl23Spinor_eq_sum] at hs

end Papers.arxiv_2412_14677
