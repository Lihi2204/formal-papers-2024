module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Onorati, J. Kitzinger, J. Helsen, M.
   Ioannou, A. H. Werner, I. Roth, J. Eisert, "Noise-mitigated randomized measurements and
   self-calibrating shadow estimation", arXiv:2403.04751 (v1), https://arxiv.org/abs/2403.04751.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_04751.Defs

/-!
# Clifford Group Calibration, Noise Examples, and Local Clifford Shadows (`arXiv:2403.04751v1`)

Formalizes Section "Clifford group calibration" (`RobustShadowPRLFinal.tex:1842-2325`) from
E. Onorati, J. Kitzinger, J. Helsen, M. Ioannou, A. H. Werner, I. Roth, and J. Eisert,
*Noise-mitigated randomized measurements and self-calibrating shadow estimation*,
`arXiv:2403.04751v1`:

* **Lemma 5** (`thm:diff_calibrated_inv_app`, `eq:self-calibrated_Clifford`): exact bias of the
  global-Clifford RB-calibrated frame operator and its self-calibrated length-`m` circuit variant.
* **Product channels** (`tensorChannel`): `n`-qubit tensor product of a single-qubit channel,
  preserving trace and complete positivity, with multiplicative diagonal-sum and superoperator
  trace formulas.
* **Noise examples (Lemmas 6–9)**: global depolarizing, local depolarizing, bit-flip, and
  amplitude damping noise channels, including the Case-1 counterexample to the literal `λ_Z`
  expression in `ex:amp_damp_noise` (`RobustShadowPRLFinal.tex:2133`) together with its sharp
  repair.
* **Lemma 10** (`sec:local_Clifford`): local-Clifford physical frame operator, computational-basis
  formula for `c_w`, probe operator `B_w = Π_w B Π_w`, fidelity identity `p_{w,B}(Λ) = c_w`,
  trace identity `Tr[B_w B_w†] = Tr[B_w] = 1`, and exactness of the truncated calibrated frame
  operator on observables supported in `W`.

## Main declarations
* `Papers.arxiv_2403_04751.lemma_diff_calibrated_inv`,
  `Papers.arxiv_2403_04751.lambdaZ_div_lambdaAdj_sub_one`,
  `Papers.arxiv_2403_04751.cliffordCircuitPhysicalFrameOp`,
  `Papers.arxiv_2403_04751.cliffordCircuitPhysicalFrameOp_eq`,
  `Papers.arxiv_2403_04751.selfCalibrated_clifford_bias`: Lemma 5 and self-calibrated bias.
* `Papers.arxiv_2403_04751.tensorChannel`,
  `Papers.arxiv_2403_04751.isQuantumChannel_tensorChannel`,
  `Papers.arxiv_2403_04751.sum_diag_tensorChannel`,
  `Papers.arxiv_2403_04751.superopTrace_tensorChannel`: `n`-qubit product channel API.
* `Papers.arxiv_2403_04751.globalDepolarizingChannel`,
  `Papers.arxiv_2403_04751.lemma_global_depolarizing_calibration`: Lemma 6.
* `Papers.arxiv_2403_04751.localDepolarizingChannel`,
  `Papers.arxiv_2403_04751.lambdaZ_localDepolarizingChannel`,
  `Papers.arxiv_2403_04751.lambdaAdj_localDepolarizingChannel`,
  `Papers.arxiv_2403_04751.lemma_local_depolarizing_bias`: Lemma 7.
* `Papers.arxiv_2403_04751.bitFlipChannel`,
  `Papers.arxiv_2403_04751.lambdaZ_bitFlipChannel`,
  `Papers.arxiv_2403_04751.lambdaAdj_bitFlipChannel`,
  `Papers.arxiv_2403_04751.lemma_bitFlip_bias`: Lemma 8.
* `Papers.arxiv_2403_04751.ampDampChannel`,
  `Papers.arxiv_2403_04751.lambdaZ_ampDampChannel`,
  `Papers.arxiv_2403_04751.lambdaAdj_ampDampChannel`,
  `Papers.arxiv_2403_04751.lemma_ampDamp_literal_lambdaZ_counterexample`: Lemma 9 (repair and
  counterexample to literal L2133 formula).
* `Papers.arxiv_2403_04751.localCliffordCoeff`, `Papers.arxiv_2403_04751.localProbeOp`,
  `Papers.arxiv_2403_04751.localFidelityParam`,
  `Papers.arxiv_2403_04751.localCalibratedFrameOp`,
  `Papers.arxiv_2403_04751.lemma_localClifford_frameOp`,
  `Papers.arxiv_2403_04751.lemma_localClifford_coeff_eq`,
  `Papers.arxiv_2403_04751.localProbeOp_eq`,
  `Papers.arxiv_2403_04751.localFidelityParam_eq_coeff`,
  `Papers.arxiv_2403_04751.superopTrace_localProbeOp_sq`,
  `Papers.arxiv_2403_04751.localCalibratedFrameOp_agrees_on_support`: Lemma 10.
-/

public section
noncomputable section

open scoped Matrix ComplexOrder
open Matrix

namespace Papers.arxiv_2403_04751

/-! ### Private arithmetic and channel helpers -/

section Helpers

private lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 :=
  match x with | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl

private lemma sum_zmod2 {M : Type*} [AddCommMonoid M] (f : ZMod 2 → M) :
    ∑ k : ZMod 2, f k = f 0 + f 1 :=
  Fintype.sum_eq_add (0 : ZMod 2) 1 (by decide) fun k ↦ by
    rcases zmod2_cases k with rfl | rfl <;> simp

private lemma two_pow_card_add_one_ne_zero {ι : Type*} [Fintype ι] :
    ((2 ^ Fintype.card ι : ℕ) : ℂ) + 1 ≠ 0 := by
  have h : (0 : ℕ) < 2 ^ Fintype.card ι + 1 := Nat.succ_pos _
  exact_mod_cast h.ne'

private lemma two_pow_card_sub_one_ne_zero {ι : Type*} [Fintype ι] [Nonempty ι] :
    ((2 ^ Fintype.card ι : ℕ) : ℂ) - 1 ≠ 0 := by
  have h1 : 1 ≤ Fintype.card ι := Fintype.card_pos
  have h2 : 2 ≤ 2 ^ Fintype.card ι :=
    le_trans (by norm_num) (Nat.pow_le_pow_right (by omega) h1)
  intro h0
  have heq : (2 ^ Fintype.card ι : ℕ) = 1 :=
    Nat.cast_injective (by
      simpa [sub_eq_zero] using h0 : ((2 ^ Fintype.card ι : ℕ) : ℂ) = (1 : ℕ))
  omega

private lemma two_pow_card_sq_sub_one_ne_zero {ι : Type*} [Fintype ι] [Nonempty ι] :
    ((2 ^ Fintype.card ι : ℕ) : ℂ) ^ 2 - 1 ≠ 0 := by
  rw [show ((2 ^ Fintype.card ι : ℕ) : ℂ) ^ 2 - 1 =
      (((2 ^ Fintype.card ι : ℕ) : ℂ) - 1) * (((2 ^ Fintype.card ι : ℕ) : ℂ) + 1) by ring]
  exact mul_ne_zero two_pow_card_sub_one_ne_zero two_pow_card_add_one_ne_zero

private lemma isQuantumChannel_convex_comb {d : Type*} [Fintype d]
    {Φ Ψ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ} (hΦ : IsQuantumChannel Φ) (hΨ : IsQuantumChannel Ψ)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsQuantumChannel (((1 - p : ℝ) : ℂ) • Φ + (p : ℂ) • Ψ) := by
  refine ⟨fun k X hX ↦ ?_, fun A ↦ ?_⟩
  · have hlin : idTensorMap (Fin k) (((1 - p : ℝ) : ℂ) • Φ + (p : ℂ) • Ψ) X =
        ((1 - p : ℝ) : ℂ) • idTensorMap (Fin k) Φ X + (p : ℂ) • idTensorMap (Fin k) Ψ X := by
      ext ⟨a, i⟩ ⟨b, j⟩
      simp [idTensorMap_apply]
    rw [hlin]
    have h1 : (((1 - p : ℝ) : ℂ) • idTensorMap (Fin k) Φ X).PosSemidef :=
      (hΦ.1 k hX).smul (by rw [Complex.le_def]; simp [hp1])
    have h2 : ((p : ℂ) • idTensorMap (Fin k) Ψ X).PosSemidef :=
      (hΨ.1 k hX).smul (by rw [Complex.le_def]; simp [hp0])
    exact h1.add h2
  · simp only [LinearMap.add_apply, LinearMap.smul_apply, trace_add, trace_smul,
      hΦ.isTracePreservingMap A, hΨ.isTracePreservingMap A, smul_eq_mul]
    push_cast; ring

private lemma isQuantumChannel_trivProj {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d] :
    IsQuantumChannel (trivProj d) := by
  have hc : (Fintype.card d : ℝ) > 0 := Nat.cast_pos.mpr Fintype.card_pos
  have hstar : star ((Real.sqrt (Fintype.card d : ℝ) : ℂ)⁻¹) =
      (Real.sqrt (Fintype.card d : ℝ) : ℂ)⁻¹ := by
    simp
  have hsq : ((Real.sqrt (Fintype.card d : ℝ) : ℂ)⁻¹) *
      ((Real.sqrt (Fintype.card d : ℝ) : ℂ)⁻¹) = (Fintype.card d : ℂ)⁻¹ := by
    rw [← mul_inv]; congr 1; exact_mod_cast Real.mul_self_sqrt hc.le
  let K : d × d → Matrix d d ℂ := fun p ↦
    (Real.sqrt (Fintype.card d : ℝ) : ℂ)⁻¹ • Matrix.single p.1 p.2 1
  have hEq : trivProj d = krausChannel K := by
    ext X i j
    simp only [trivProj_apply, krausChannel_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.sum_apply, Fintype.sum_prod_type, K, Matrix.smul_mul, Matrix.mul_smul,
      conjTranspose_smul, hstar, smul_smul, hsq, smul_eq_mul, div_eq_inv_mul]
    have hterm : ∀ a b : d,
        (Matrix.single a b (1 : ℂ) * X * (Matrix.single a b (1 : ℂ))ᴴ) i j =
          if i = a ∧ j = a then X b b else 0 := fun a b ↦ by
      simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.single_apply]
      rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ _)
        (fun k _ hkb ↦ by simp [hkb.symm])]
      rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ _)
        (fun k _ hkb ↦ by simp [hkb.symm])]
      by_cases hi : i = a <;> by_cases hj : j = a <;> simp [hi, hj, Ne.symm]
    simp_rw [hterm, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ b : d, (∑ a : d, if i = a ∧ j = a then X b b else 0) =
        if i = j then X b b else 0 := fun b ↦ by
      by_cases hij : i = j
      · subst hij; simp only [and_self, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      · simp only [hij, ↓reduceIte]
        refine Finset.sum_eq_zero fun a _ ↦ ?_
        split_ifs with h
        · exact absurd (h.1.trans h.2.symm) hij
        · rfl
    simp_rw [hinner]
    by_cases hij : i = j
    · subst hij; simp [Matrix.trace, mul_comm]
    · simp [hij]
  rw [hEq]
  apply isQuantumChannel_krausChannel
  ext i j
  simp only [Matrix.sum_apply, Fintype.sum_prod_type, K, conjTranspose_smul, hstar, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, hsq, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  have hterm : ∀ a b : d,
      ((Matrix.single a b (1 : ℂ))ᴴ * Matrix.single a b (1 : ℂ)) i j =
        if i = b ∧ j = b then 1 else 0 := fun a b ↦ by
    simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.single_apply]
    rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _)
      (fun k _ hka ↦ by simp [hka.symm])]
    by_cases hi : i = b <;> by_cases hj : j = b <;> simp [hi, hj, Ne.symm]
  have hsum_step :
      (∑ a : d, ∑ b : d,
        (Fintype.card d : ℂ)⁻¹ * ((Matrix.single a b (1 : ℂ))ᴴ * Matrix.single a b (1 : ℂ)) i j) =
      (Fintype.card d : ℂ)⁻¹ * ∑ b : d, ∑ _a : d, if i = b ∧ j = b then (1 : ℂ) else 0 := by
    simp_rw [hterm, ← Finset.mul_sum]; congr 1; exact Finset.sum_comm
  rw [hsum_step]
  have hsum : ∀ b : d, (∑ _a : d, if i = b ∧ j = b then (1 : ℂ) else 0) =
      if i = b ∧ j = b then (Fintype.card d : ℂ) else 0 := fun b ↦ by
    split_ifs <;> simp
  simp_rw [hsum]
  by_cases hij : i = j
  · subst hij
    simp only [and_self, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  · rw [Finset.sum_eq_zero (fun b _ ↦ by
      split_ifs with h
      · exact absurd (h.1.trans h.2.symm) hij
      · rfl), mul_zero]
    simp [hij]

private def submatrixEquiv {m n : Type*} (e : m ≃ n) :
    Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ where
  toFun X := X.submatrix e e
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma submatrixEquiv_apply {m n : Type*} (e : m ≃ n) (X : Matrix n n ℂ) :
    submatrixEquiv e X = X.submatrix e e := rfl

private lemma submatrixEquiv_isQuantumChannel {m n : Type*} [Fintype m] [Fintype n]
    (e : m ≃ n) : IsQuantumChannel (submatrixEquiv e) := by
  refine ⟨fun k X hX ↦ ?_, fun A ↦ ?_⟩
  · have heq : idTensorMap (Fin k) (submatrixEquiv e) X =
        X.submatrix (Equiv.prodCongr (Equiv.refl (Fin k)) e)
          (Equiv.prodCongr (Equiv.refl (Fin k)) e) := by
      ext ⟨a, i⟩ ⟨b, j⟩; rfl
    rw [heq]
    exact hX.submatrix _
  · change (A.submatrix e e).trace = A.trace
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
    exact Equiv.sum_comp e fun j ↦ A j j

private lemma idTensorMap_isQuantumChannel {m n : Type*} [Fintype m] [Fintype n]
    {Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} (hΦ : IsQuantumChannel Φ) :
    IsQuantumChannel (idTensorMap m Φ) := by
  refine ⟨fun k X hX ↦ ?_, fun A ↦ ?_⟩
  · let e : Fin k × (m × n) ≃ (Fin k × m) × n := (Equiv.prodAssoc (Fin k) m n).symm
    have heq : idTensorMap (Fin k) (idTensorMap m Φ) X =
        (idTensorMap (Fin k × m) Φ (X.submatrix e.symm e.symm)).submatrix e e := by
      ext ⟨a, ⟨b, i⟩⟩ ⟨c, ⟨d, j⟩⟩
      simp only [idTensorMap_apply, Matrix.submatrix_apply]
      congr 1
    rw [heq]
    exact (hΦ.1.isPositiveMap_idTensorMap (Fin k × m) (hX.submatrix e.symm)).submatrix e
  · simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, idTensorMap_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simpa [Matrix.trace, Matrix.diag_apply] using
      hΦ.isTracePreservingMap (A.submatrix (a, ·) (a, ·))

end Helpers

/-! ### 1. Lemma 5: Bias for the calibrated frame operator and self-calibrated Clifford circuits -/

section Lemma5

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Second equality of **Lemma 5** (`thm:diff_calibrated_inv_app`, `RobustShadowPRLFinal.tex:1898`):
`λ_Z(Λ) / λ_adj(Λ) - 1 = (d + 1) * (Tr[Π_adj B Λ] / Tr[Π_adj Λ]) - 1`. -/
theorem lambdaZ_div_lambdaAdj_sub_one [Nonempty ι] (Λ : SuperOp ι) :
    lambdaZ Λ / lambdaAdj Λ - 1 =
      (((2 ^ Fintype.card ι : ℕ) : ℂ) + 1) *
        (superopTrace (adjProj (ι → ZMod 2) ∘ₗ computationalDephasing (ι → ZMod 2) ∘ₗ Λ) /
          superopTrace (adjProj (ι → ZMod 2) ∘ₗ Λ)) - 1 := by
  rw [lambdaZ_eq_adj_dephasing, lambdaAdj_def, superopTrace_adjProj, Fintype.card_fun, ZMod.card]
  have hsub : ((2 ^ Fintype.card ι : ℕ) : ℂ) - 1 ≠ 0 := two_pow_card_sub_one_ne_zero
  have hadd : ((2 ^ Fintype.card ι : ℕ) : ℂ) + 1 ≠ 0 := two_pow_card_add_one_ne_zero
  rw [show ((2 ^ Fintype.card ι : ℕ) : ℂ) ^ 2 - 1 =
      (((2 ^ Fintype.card ι : ℕ) : ℂ) - 1) * (((2 ^ Fintype.card ι : ℕ) : ℂ) + 1) by ring]
  by_cases hB : superopTrace (adjProj (ι → ZMod 2) ∘ₗ Λ) = 0
  · simp [hB]
  · field_simp

/-- **Lemma 5** (`thm:diff_calibrated_inv_app`, `RobustShadowPRLFinal.tex:1891-1900`,
`eq:calibrated_bias`): for any trace-preserving noise channel `Λ` with `λ_adj(Λ) ≠ 0`, the bias of
the global-Clifford RB-calibrated frame operator is
`ℳ̂_adj⁻¹ ℳ♮ - 1 = (λ_Z(Λ) / λ_adj(Λ) - 1) Π_adj`. -/
theorem lemma_diff_calibrated_inv [Nonempty ι] {Λ : SuperOp ι} (hΛ : IsTracePreservingMap Λ)
    (hlam : lambdaAdj Λ ≠ 0) :
    calibratedFrameOpInv (ι := ι) (lambdaAdj Λ) ∘ₗ physicalFrameOp (cliffordFinset ι) Λ -
        LinearMap.id =
      (lambdaZ Λ / lambdaAdj Λ - 1) • adjProj (ι → ZMod 2) := by
  rw [physicalFrameOp_clifford hΛ, calibratedFrameOpInv_def, calibratedFrameOp_def]
  simp only [LinearMap.add_comp, LinearMap.comp_add, LinearMap.smul_comp, LinearMap.comp_smul,
    trivProj_comp_trivProj, trivProj_comp_adjProj, adjProj_comp_trivProj, adjProj_comp_adjProj,
    smul_zero, add_zero, zero_add, smul_smul]
  have hmul : lambdaZ Λ / (((2 ^ Fintype.card ι : ℕ) : ℂ) + 1) *
      ((((2 ^ Fintype.card ι : ℕ) : ℂ) + 1) / lambdaAdj Λ) = lambdaZ Λ / lambdaAdj Λ := by
    have hd : ((2 ^ Fintype.card ι : ℕ) : ℂ) + 1 ≠ 0 := two_pow_card_add_one_ne_zero
    field_simp
  rw [hmul, ← trivProj_add_adjProj (d := ι → ZMod 2), sub_smul, one_smul]
  abel

/-- Trace-ratio form of **Lemma 5** (`RobustShadowPRLFinal.tex:1898`). -/
theorem lemma_diff_calibrated_inv_trace [Nonempty ι] {Λ : SuperOp ι} (hΛ : IsTracePreservingMap Λ)
    (hlam : lambdaAdj Λ ≠ 0) :
    calibratedFrameOpInv (ι := ι) (lambdaAdj Λ) ∘ₗ physicalFrameOp (cliffordFinset ι) Λ -
        LinearMap.id =
      ((((2 ^ Fintype.card ι : ℕ) : ℂ) + 1) *
        (superopTrace (adjProj (ι → ZMod 2) ∘ₗ computationalDephasing (ι → ZMod 2) ∘ₗ Λ) /
          superopTrace (adjProj (ι → ZMod 2) ∘ₗ Λ)) - 1) • adjProj (ι → ZMod 2) := by
  rw [lemma_diff_calibrated_inv hΛ hlam, lambdaZ_div_lambdaAdj_sub_one]

/-- Ordered product `c m * ⋯ * c 0` of a length-`(m + 1)` gate sequence
(`g_end = c_m ⋯ c_1` in `eq:self-calibrated_shadows`, `RobustShadowPRLFinal.tex:1917`). -/
def cliffordCircuitProd : (m : ℕ) →
    (Fin (m + 1) → Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) → Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ
  | 0, c => c 0
  | m + 1, c => cliffordCircuitProd m (fun i ↦ c i.succ) * c 0

/-- Noisy gate-sequence implementation `φ(c m) ∘ ⋯ ∘ φ(c 0)` under gate-independent noise `Λ`. -/
def cliffordCircuitNoisyImpl (Λ : SuperOp ι) : (m : ℕ) →
    (Fin (m + 1) → Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) → SuperOp ι
  | 0, c => noisyImpl Λ (c 0)
  | m + 1, c => cliffordCircuitNoisyImpl Λ m (fun i ↦ c i.succ) ∘ₗ noisyImpl Λ (c 0)

/-- Physical shadow frame operator for a length-`(m + 1)` random global-Clifford circuit
(`eq:self-calibrated_Clifford`, `eq:self-calibrated_shadows`, `RobustShadowPRLFinal.tex:1909-1917`):
`𝔼_{c_0,…,c_m ∈ C} Ad†(c_m ⋯ c_0) ∘ B ∘ φ(c_m) ∘ ⋯ ∘ φ(c_0)`. -/
def cliffordCircuitPhysicalFrameOp (m : ℕ) (Λ : SuperOp ι) : SuperOp ι :=
  (((cliffordFinset ι).card : ℂ) ^ (m + 1))⁻¹ •
    ∑ c ∈ Fintype.piFinset (fun _ : Fin (m + 1) ↦ cliffordFinset ι),
      unitaryChannel (cliffordCircuitProd m c)ᴴ ∘ₗ
        computationalDephasing (ι → ZMod 2) ∘ₗ cliffordCircuitNoisyImpl Λ m c

/-- Definitional expansion of `cliffordCircuitPhysicalFrameOp`. -/
theorem cliffordCircuitPhysicalFrameOp_def (m : ℕ) (Λ : SuperOp ι) :
    cliffordCircuitPhysicalFrameOp m Λ =
      (((cliffordFinset ι).card : ℂ) ^ (m + 1))⁻¹ •
        ∑ c ∈ Fintype.piFinset (fun _ : Fin (m + 1) ↦ cliffordFinset ι),
          unitaryChannel (cliffordCircuitProd m c)ᴴ ∘ₗ
            computationalDephasing (ι → ZMod 2) ∘ₗ cliffordCircuitNoisyImpl Λ m c := by rfl

private lemma cliffordCircuitPhysicalFrameOp_zero (Λ : SuperOp ι) :
    cliffordCircuitPhysicalFrameOp 0 Λ = physicalFrameOp (cliffordFinset ι) Λ := by
  rw [cliffordCircuitPhysicalFrameOp_def, physicalFrameOp_def]
  apply LinearMap.ext; intro X
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply,
    fourierTransformAd_apply, cliffordCircuitProd, cliffordCircuitNoisyImpl,
    unitaryChannel_apply, conjTranspose_conjTranspose]
  congr 1
  · simp
  · refine Finset.sum_bij (fun c _ ↦ c 0) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro c hc; exact Fintype.mem_piFinset.mp hc 0
    · intro c₁ _ c₂ _ h; funext i; fin_cases i; exact h
    · intro U hU
      exact ⟨fun _ ↦ U, Fintype.mem_piFinset.mpr fun _ ↦ hU, rfl⟩

private lemma cliffordCircuitPhysicalFrameOp_succ (m : ℕ) (Λ : SuperOp ι) :
    cliffordCircuitPhysicalFrameOp (m + 1) Λ =
      channelTwirl (cliffordFinset ι) (cliffordCircuitPhysicalFrameOp m Λ ∘ₗ Λ) := by
  apply LinearMap.ext; intro X
  rw [cliffordCircuitPhysicalFrameOp_def, channelTwirl_apply]
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply,
    cliffordCircuitPhysicalFrameOp_def, Matrix.mul_smul, Matrix.smul_mul, ← Finset.smul_sum,
    smul_smul, pow_succ, mul_inv]
  congr 1
  · ring
  · simp_rw [Matrix.mul_sum, Matrix.sum_mul]
    rw [← Finset.sum_product']
    refine Finset.sum_bij
      (fun c _ ↦ (c 0, fun i : Fin (m + 1) ↦ c i.succ)) ?_ ?_ ?_ ?_
    · intro c hc
      refine Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mp hc 0,
        Fintype.mem_piFinset.mpr fun i ↦ Fintype.mem_piFinset.mp hc i.succ⟩
    · intro c₁ _ c₂ _ h
      have h0 := congrArg Prod.fst h
      have h1 := congrArg Prod.snd h
      funext i; refine Fin.cases h0 (fun j ↦ congrFun h1 j) i
    · intro p hp
      rcases Finset.mem_product.mp hp with ⟨h0, h1⟩
      refine ⟨Fin.cons p.1 p.2, Fintype.mem_piFinset.mpr fun i ↦ ?_, by simp⟩
      exact Fin.cases h0 (fun j ↦ Fintype.mem_piFinset.mp h1 j) i
    · intro c _
      simp only [cliffordCircuitProd, cliffordCircuitNoisyImpl, LinearMap.comp_apply,
        noisyImpl_apply, unitaryChannel_apply, conjTranspose_mul, conjTranspose_conjTranspose,
        Matrix.mul_assoc]

/-- Exact formula for the length-`(m + 1)` global-Clifford physical frame operator:
`ℳ♮_{m+1} = Π_triv + (λ_Z(Λ) * λ_adj(Λ)^m / (d + 1)) Π_adj`. -/
theorem cliffordCircuitPhysicalFrameOp_eq [Nonempty ι] (m : ℕ) {Λ : SuperOp ι}
    (hΛ : IsTracePreservingMap Λ) :
    cliffordCircuitPhysicalFrameOp m Λ =
      trivProj (ι → ZMod 2) +
        (lambdaZ Λ * (lambdaAdj Λ) ^ m / (((2 ^ Fintype.card ι : ℕ) : ℂ) + 1)) •
          adjProj (ι → ZMod 2) := by
  induction m with
  | zero =>
    rw [cliffordCircuitPhysicalFrameOp_zero, physicalFrameOp_clifford hΛ, calibratedFrameOp_def,
      pow_zero, mul_one]
  | succ m ih =>
    rw [cliffordCircuitPhysicalFrameOp_succ, ih, channelTwirl_cliffordFinset]
    have htriv : superopTrace (trivProj (ι → ZMod 2) ∘ₗ
        ((trivProj (ι → ZMod 2) +
          (lambdaZ Λ * lambdaAdj Λ ^ m / (((2 ^ Fintype.card ι : ℕ) : ℂ) + 1)) •
            adjProj (ι → ZMod 2)) ∘ₗ Λ)) = 1 := by
      have hcomp : trivProj (ι → ZMod 2) ∘ₗ
          ((trivProj (ι → ZMod 2) +
            (lambdaZ Λ * lambdaAdj Λ ^ m / (((2 ^ Fintype.card ι : ℕ) : ℂ) + 1)) •
              adjProj (ι → ZMod 2)) ∘ₗ Λ) = trivProj (ι → ZMod 2) ∘ₗ Λ := by
        rw [← LinearMap.comp_assoc, LinearMap.comp_add, LinearMap.comp_smul,
          trivProj_comp_trivProj, trivProj_comp_adjProj, smul_zero, add_zero]
      rw [hcomp, superopTrace_trivProj_comp_of_tp hΛ]
    have hadj : superopTrace (adjProj (ι → ZMod 2) ∘ₗ
        ((trivProj (ι → ZMod 2) +
          (lambdaZ Λ * lambdaAdj Λ ^ m / (((2 ^ Fintype.card ι : ℕ) : ℂ) + 1)) •
            adjProj (ι → ZMod 2)) ∘ₗ Λ)) / superopTrace (adjProj (ι → ZMod 2)) =
        lambdaZ Λ * lambdaAdj Λ ^ (m + 1) / (((2 ^ Fintype.card ι : ℕ) : ℂ) + 1) := by
      have hcomp : adjProj (ι → ZMod 2) ∘ₗ
          ((trivProj (ι → ZMod 2) +
            (lambdaZ Λ * lambdaAdj Λ ^ m / (((2 ^ Fintype.card ι : ℕ) : ℂ) + 1)) •
              adjProj (ι → ZMod 2)) ∘ₗ Λ) =
          (lambdaZ Λ * lambdaAdj Λ ^ m / (((2 ^ Fintype.card ι : ℕ) : ℂ) + 1)) •
            (adjProj (ι → ZMod 2) ∘ₗ Λ) := by
        rw [← LinearMap.comp_assoc, LinearMap.comp_add, LinearMap.comp_smul,
          adjProj_comp_trivProj, adjProj_comp_adjProj, zero_add, LinearMap.smul_comp]
      rw [hcomp, superopTrace_smul, mul_div_assoc, ← lambdaAdj_def, pow_succ]
      ring
    rw [htriv, one_smul, hadj]

/-- **Self-calibrated global-Clifford bias** (`eq:self-calibrated_Clifford`,
`RobustShadowPRLFinal.tex:1909-1917`): calibrating a length-`(m + 1)` global-Clifford circuit
with `ℳ̂_{adj,m+1} = calibratedFrameOp (λ_adj(Λ)^(m+1))` yields the exact same error bias
`(λ_Z(Λ) / λ_adj(Λ) - 1) Π_adj` as Lemma 5. -/
theorem selfCalibrated_clifford_bias [Nonempty ι] (m : ℕ) {Λ : SuperOp ι}
    (hΛ : IsTracePreservingMap Λ) (hlam : lambdaAdj Λ ≠ 0) :
    calibratedFrameOpInv (ι := ι) ((lambdaAdj Λ) ^ (m + 1)) ∘ₗ
        cliffordCircuitPhysicalFrameOp m Λ - LinearMap.id =
      (lambdaZ Λ / lambdaAdj Λ - 1) • adjProj (ι → ZMod 2) := by
  rw [cliffordCircuitPhysicalFrameOp_eq m hΛ, calibratedFrameOpInv_def]
  simp only [LinearMap.add_comp, LinearMap.comp_add, LinearMap.smul_comp, LinearMap.comp_smul,
    trivProj_comp_trivProj, trivProj_comp_adjProj, adjProj_comp_trivProj, adjProj_comp_adjProj,
    smul_zero, add_zero, zero_add, smul_smul]
  have hmul : lambdaZ Λ * lambdaAdj Λ ^ m / (((2 ^ Fintype.card ι : ℕ) : ℂ) + 1) *
      ((((2 ^ Fintype.card ι : ℕ) : ℂ) + 1) / lambdaAdj Λ ^ (m + 1)) =
      lambdaZ Λ / lambdaAdj Λ := by
    have hd : ((2 ^ Fintype.card ι : ℕ) : ℂ) + 1 ≠ 0 := two_pow_card_add_one_ne_zero
    have hpow : lambdaAdj Λ ^ m ≠ 0 := pow_ne_zero m hlam
    rw [pow_succ]
    field_simp
  rw [hmul, ← trivProj_add_adjProj (d := ι → ZMod 2), sub_smul, one_smul]
  abel

end Lemma5

/-! ### 2. Product channel helper `tensorChannel` for local noise models -/

section TensorChannel

/-- The `n`-fold tensor product superoperator `E^{⊗|ι|}` acting independently as `E` on every
qubit `i : ι`. -/
def tensorChannel (ι : Type*) [Fintype ι] [DecidableEq ι]
    (E : Matrix (ZMod 2) (ZMod 2) ℂ →ₗ[ℂ] Matrix (ZMod 2) (ZMod 2) ℂ) : SuperOp ι where
  toFun X := Matrix.of fun y x ↦
    ∑ a : ι → ZMod 2, ∑ b : ι → ZMod 2,
      (∏ i : ι, E (Matrix.single (a i) (b i) 1) (y i) (x i)) * X a b
  map_add' X Y := by
    ext y x
    simp only [Matrix.of_apply, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c X := by
    ext y x
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

/-- Definitional expansion of `tensorChannel`. -/
theorem tensorChannel_def (ι : Type*) [Fintype ι] [DecidableEq ι]
    (E : Matrix (ZMod 2) (ZMod 2) ℂ →ₗ[ℂ] Matrix (ZMod 2) (ZMod 2) ℂ) :
    tensorChannel ι E =
      { toFun := fun X ↦ Matrix.of fun y x ↦
          ∑ a : ι → ZMod 2, ∑ b : ι → ZMod 2,
            (∏ i : ι, E (Matrix.single (a i) (b i) 1) (y i) (x i)) * X a b
        map_add' := fun X Y ↦ by
          ext y x
          simp only [Matrix.of_apply, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
        map_smul' := fun c X ↦ by
          ext y x
          simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring } := by rfl

/-- Entrywise evaluation of `tensorChannel`. -/
@[simp]
theorem tensorChannel_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : Matrix (ZMod 2) (ZMod 2) ℂ →ₗ[ℂ] Matrix (ZMod 2) (ZMod 2) ℂ)
    (X : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) (y x : ι → ZMod 2) :
    tensorChannel ι E X y x =
      ∑ a : ι → ZMod 2, ∑ b : ι → ZMod 2,
        (∏ i : ι, E (Matrix.single (a i) (b i) 1) (y i) (x i)) * X a b := by rfl

/-- Action of `tensorChannel ι E` on a computational-basis matrix unit `Matrix.single a b 1`. -/
theorem tensorChannel_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : Matrix (ZMod 2) (ZMod 2) ℂ →ₗ[ℂ] Matrix (ZMod 2) (ZMod 2) ℂ)
    (a b : ι → ZMod 2) :
    tensorChannel ι E (Matrix.single a b 1) =
      piKronecker (fun i ↦ E (Matrix.single (a i) (b i) 1)) := by
  ext y x
  simp only [tensorChannel_apply, piKronecker_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
  · rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ _)]
    · simp
    · intro b' _ hb'; simp [hb'.symm]
  · intro a' _ ha'
    exact Finset.sum_eq_zero fun b' _ ↦ by simp [ha'.symm]

private lemma matrix_eq_sum_single {d : Type*} [Fintype d] [DecidableEq d] (X : Matrix d d ℂ) :
    X = ∑ a : d, ∑ b : d, X a b • Matrix.single a b (1 : ℂ) := by
  ext r c
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
  rw [Finset.sum_eq_single_of_mem r (Finset.mem_univ _)
    (fun a _ ha ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [ha])]
  rw [Finset.sum_eq_single_of_mem c (Finset.mem_univ _) (fun b _ hb ↦ by simp [hb])]
  simp

/-- Action of `tensorChannel ι E` on a product matrix `piKronecker M`. -/
theorem tensorChannel_piKronecker {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : Matrix (ZMod 2) (ZMod 2) ℂ →ₗ[ℂ] Matrix (ZMod 2) (ZMod 2) ℂ)
    (M : ι → Matrix (ZMod 2) (ZMod 2) ℂ) :
    tensorChannel ι E (piKronecker M) = piKronecker (fun i ↦ E (M i)) := by
  ext y x
  simp only [tensorChannel_apply, piKronecker_apply]
  have hM : ∀ i : ι, E (M i) (y i) (x i) =
      ∑ p : ZMod 2 × ZMod 2, E (Matrix.single p.1 p.2 1) (y i) (x i) * M i p.1 p.2 := fun i ↦ by
    conv_lhs => rw [matrix_eq_sum_single (M i)]
    simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ mul_comm _ _
  simp_rw [hM, Fintype.prod_sum, Finset.prod_mul_distrib]
  let e : ((ι → ZMod 2) × (ι → ZMod 2)) ≃ (ι → ZMod 2 × ZMod 2) :=
    ⟨fun ab i ↦ (ab.1 i, ab.2 i), fun f ↦ (fun i ↦ (f i).1, fun i ↦ (f i).2),
      fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩
  rw [← Fintype.sum_prod_type']
  exact Equiv.sum_comp e fun f ↦
    (∏ i, E (Matrix.single (f i).1 (f i).2 1) (y i) (x i)) * ∏ i, M i (f i).1 (f i).2

/-- `tensorChannel ι E` preserves trace whenever `E` preserves trace. -/
theorem isTracePreservingMap_tensorChannel {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E : Matrix (ZMod 2) (ZMod 2) ℂ →ₗ[ℂ] Matrix (ZMod 2) (ZMod 2) ℂ}
    (hE : IsTracePreservingMap E) :
    IsTracePreservingMap (tensorChannel ι E) := by
  intro X
  conv_lhs => rw [matrix_eq_sum_single X]
  conv_rhs => rw [matrix_eq_sum_single X]
  simp only [map_sum, map_smul, trace_sum, trace_smul]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  congr 1
  rw [tensorChannel_single, trace_piKronecker]
  have htr : ∀ i : ι, (E (Matrix.single (a i) (b i) 1)).trace =
      if a i = b i then 1 else 0 := fun i ↦ by
    rw [hE]
    by_cases h : a i = b i
    · rw [h]; simp [Matrix.trace_single_eq_same]
    · simp [h, Matrix.trace_single_eq_of_ne _ _ _ h]
  simp_rw [htr]
  by_cases hab : a = b
  · subst hab; simp [Matrix.trace_single_eq_same]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hab
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]),
      Matrix.trace_single_eq_of_ne _ _ _ hab]

private lemma linearMap_eq_of_single {d : Type*} [Finite d] [DecidableEq d]
    {Φ Ψ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ}
    (h : ∀ a b : d, Φ (Matrix.single a b 1) = Ψ (Matrix.single a b 1)) : Φ = Ψ := by
  have := Fintype.ofFinite d
  apply LinearMap.ext; intro X
  conv_lhs => rw [matrix_eq_sum_single X]
  conv_rhs => rw [matrix_eq_sum_single X]
  simp only [map_sum, map_smul, h]

/-- `tensorChannel ι E` is a quantum channel (CPTP) whenever `E` is a quantum channel. -/
theorem isQuantumChannel_tensorChannel {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E : Matrix (ZMod 2) (ZMod 2) ℂ →ₗ[ℂ] Matrix (ZMod 2) (ZMod 2) ℂ}
    (hE : IsQuantumChannel E) :
    IsQuantumChannel (tensorChannel ι E) := by
  induction hn : Fintype.card ι generalizing ι with
  | zero =>
    have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hn
    have hid : tensorChannel ι E = LinearMap.id := by
      apply linearMap_eq_of_single; intro a b
      ext y x
      have hy : y = a := funext fun i ↦ (IsEmpty.false i).elim
      have hx : x = b := funext fun i ↦ (IsEmpty.false i).elim
      rw [tensorChannel_single, piKronecker_apply, LinearMap.id_apply, Matrix.single_apply]
      simp [hy, hx]
    rw [hid]; exact IsQuantumChannel.id
  | succ n ih =>
    obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card ι)
    let ι' := {j : ι // j ≠ i₀}
    have hcard' : Fintype.card ι' = n := by
      rw [Fintype.card_subtype_compl, hn]; simp
    have hIH : IsQuantumChannel (tensorChannel ι' E) := ih hcard'
    let e : (ι → ZMod 2) ≃ (ι' → ZMod 2) × ZMod 2 := piSplitRight i₀ (fun _ ↦ ZMod 2)
    let swap : ((ι' → ZMod 2) × ZMod 2) ≃ (ZMod 2 × (ι' → ZMod 2)) := Equiv.prodComm _ _
    have hfact : tensorChannel ι E =
        submatrixEquiv e ∘ₗ idTensorMap (ι' → ZMod 2) E ∘ₗ submatrixEquiv swap ∘ₗ
          idTensorMap (ZMod 2) (tensorChannel ι' E) ∘ₗ submatrixEquiv swap.symm ∘ₗ
            submatrixEquiv e.symm := by
      apply linearMap_eq_of_single; intro a b
      ext y x
      rw [tensorChannel_single, piKronecker_apply]
      simp only [LinearMap.comp_apply, submatrixEquiv_apply, Matrix.submatrix_apply,
        idTensorMap_apply]
      have ha2 : (e a).2 = a i₀ := piSplitRight_apply_snd (α := fun _ ↦ ZMod 2) i₀ a
      have hb2 : (e b).2 = b i₀ := piSplitRight_apply_snd (α := fun _ ↦ ZMod 2) i₀ b
      have hy2 : (e y).2 = y i₀ := piSplitRight_apply_snd (α := fun _ ↦ ZMod 2) i₀ y
      have hx2 : (e x).2 = x i₀ := piSplitRight_apply_snd (α := fun _ ↦ ZMod 2) i₀ x
      have hinner :
          (((idTensorMap (ZMod 2) (tensorChannel ι' E)
              (((Matrix.single a b (1 : ℂ)).submatrix e.symm e.symm).submatrix swap.symm
                swap.symm)).submatrix swap swap).submatrix ((e y).1, ·) ((e x).1, ·)) =
          (∏ j : ι', E (Matrix.single (a j.1) (b j.1) 1) (y j.1) (x j.1)) •
            Matrix.single (a i₀) (b i₀) (1 : ℂ) := by
        ext u v
        simp only [Matrix.submatrix_apply, idTensorMap_apply, Matrix.smul_apply,
          Matrix.single_apply, smul_eq_mul, swap, Equiv.prodComm_apply, Equiv.prodComm_symm,
          Prod.swap_prod_mk]
        have hsub :
            ((Matrix.single a b (1 : ℂ)).submatrix e.symm e.symm).submatrix
              (fun r : ι' → ZMod 2 ↦ (r, u)) (fun c : ι' → ZMod 2 ↦ (c, v)) =
            if a i₀ = u ∧ b i₀ = v then Matrix.single (e a).1 (e b).1 (1 : ℂ) else 0 := by
          ext r c
          simp only [Matrix.submatrix_apply, Matrix.single_apply]
          have hiff : (a = e.symm (r, u) ∧ b = e.symm (c, v)) ↔
              (a i₀ = u ∧ b i₀ = v) ∧ ((e a).1 = r ∧ (e b).1 = c) := by
            rw [eq_comm (a := a), eq_comm (a := b), e.symm_apply_eq, e.symm_apply_eq,
              Prod.ext_iff, Prod.ext_iff, ha2, hb2]
            exact ⟨fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ ⟨⟨h2.symm, h4.symm⟩, ⟨h1.symm, h3.symm⟩⟩,
              fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ ⟨⟨h3.symm, h1.symm⟩, ⟨h4.symm, h2.symm⟩⟩⟩
          by_cases huv : a i₀ = u ∧ b i₀ = v
          · rw [ite_eq_left_of_eq_true _ _ (eq_true huv), Matrix.single_apply]
            by_cases hrc : (e a).1 = r ∧ (e b).1 = c
            · have h1 : a = e.symm (r, u) ∧ b = e.symm (c, v) := hiff.mpr ⟨huv, hrc⟩
              rw [ite_eq_left_of_eq_true _ _ (eq_true h1),
                ite_eq_left_of_eq_true _ _ (eq_true hrc)]
            · have h1 : ¬(a = e.symm (r, u) ∧ b = e.symm (c, v)) := fun h ↦ hrc (hiff.mp h).2
              rw [ite_eq_right_of_eq_false _ _ (eq_false h1),
                ite_eq_right_of_eq_false _ _ (eq_false hrc)]
          · have h1 : ¬(a = e.symm (r, u) ∧ b = e.symm (c, v)) := fun h ↦ huv (hiff.mp h).1
            rw [ite_eq_right_of_eq_false _ _ (eq_false huv),
              ite_eq_right_of_eq_false _ _ (eq_false h1), Matrix.zero_apply]
        change (tensorChannel ι' E
          (((Matrix.single a b (1 : ℂ)).submatrix e.symm e.symm).submatrix
            (fun r ↦ (r, u)) (fun c ↦ (c, v)))) (e y).1 (e x).1 = _
        rw [hsub]
        by_cases huv : a i₀ = u ∧ b i₀ = v
        · rw [ite_eq_left_of_eq_true _ _ (eq_true huv), ite_eq_left_of_eq_true _ _ (eq_true huv),
            mul_one, tensorChannel_single, piKronecker_apply]
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          rw [congrFun (piSplitRight_apply_fst (α := fun _ ↦ ZMod 2) i₀ a) j,
            congrFun (piSplitRight_apply_fst (α := fun _ ↦ ZMod 2) i₀ b) j,
            congrFun (piSplitRight_apply_fst (α := fun _ ↦ ZMod 2) i₀ y) j,
            congrFun (piSplitRight_apply_fst (α := fun _ ↦ ZMod 2) i₀ x) j]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false huv),
            ite_eq_right_of_eq_false _ _ (eq_false huv), map_zero, Matrix.zero_apply, mul_zero]
      rw [hinner, map_smul, Matrix.smul_apply, smul_eq_mul,
        Fintype.prod_eq_mul_prod_subtype_ne _ i₀, mul_comm, hy2, hx2]
    rw [hfact]
    exact (submatrixEquiv_isQuantumChannel e).comp
      ((idTensorMap_isQuantumChannel hE).comp
        ((submatrixEquiv_isQuantumChannel swap).comp
          ((idTensorMap_isQuantumChannel hIH).comp
            ((submatrixEquiv_isQuantumChannel swap.symm).comp
              (submatrixEquiv_isQuantumChannel e.symm)))))

/-- Diagonal computational-basis sum of a tensor-product channel factorizes as a power. -/
theorem sum_diag_tensorChannel {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : Matrix (ZMod 2) (ZMod 2) ℂ →ₗ[ℂ] Matrix (ZMod 2) (ZMod 2) ℂ) :
    ∑ b : ι → ZMod 2, tensorChannel ι E (Matrix.single b b 1) b b =
      (∑ b : ZMod 2, E (Matrix.single b b 1) b b) ^ Fintype.card ι := by
  simp_rw [tensorChannel_single, piKronecker_apply]
  exact (Fintype.prod_sum
    (fun (_ : ι) (b : ZMod 2) ↦ E (Matrix.single b b 1) b b)).symm.trans (by simp)

/-- Superoperator trace of a tensor-product channel factorizes as a power. -/
theorem superopTrace_tensorChannel {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : Matrix (ZMod 2) (ZMod 2) ℂ →ₗ[ℂ] Matrix (ZMod 2) (ZMod 2) ℂ) :
    superopTrace (tensorChannel ι E) = (superopTrace E) ^ Fintype.card ι := by
  rw [superopTrace_eq_sum_single, superopTrace_eq_sum_single]
  simp_rw [tensorChannel_single, piKronecker_apply]
  let e : ((ι → ZMod 2) × (ι → ZMod 2)) ≃ (ι → ZMod 2 × ZMod 2) :=
    ⟨fun ab i ↦ (ab.1 i, ab.2 i), fun f ↦ (fun i ↦ (f i).1, fun i ↦ (f i).2),
      fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩
  rw [← Fintype.sum_prod_type']
  trans ∑ f : ι → ZMod 2 × ZMod 2,
      ∏ i : ι, E (Matrix.single (f i).1 (f i).2 1) (f i).1 (f i).2
  · exact Equiv.sum_comp e fun f ↦
      ∏ i : ι, E (Matrix.single (f i).1 (f i).2 1) (f i).1 (f i).2
  · exact (Fintype.prod_sum
      (fun (_ : ι) (p : ZMod 2 × ZMod 2) ↦
        E (Matrix.single p.1 p.2 1) p.1 p.2)).symm.trans
      (by simp [Fintype.sum_prod_type])

end TensorChannel

/-! ### 3. Noise Examples (Lemmas 6–9) -/

section NoiseExamples

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! #### Lemma 6: Global depolarizing noise -/

/-- `n`-qubit global depolarizing channel `Λ_dep(X) = (1 - p) X + p (Tr(X) / d) 1`
(`RobustShadowPRLFinal.tex:1980`). -/
def globalDepolarizingChannel (p : ℂ) : SuperOp ι :=
  (1 - p) • LinearMap.id + p • trivProj (ι → ZMod 2)

/-- Definitional expansion of `globalDepolarizingChannel`. -/
theorem globalDepolarizingChannel_def (p : ℂ) :
    globalDepolarizingChannel (ι := ι) p =
      (1 - p) • LinearMap.id + p • trivProj (ι → ZMod 2) := by rfl

/-- Evaluation of `globalDepolarizingChannel` on a matrix `X`. -/
@[simp]
theorem globalDepolarizingChannel_apply (p : ℂ) (X : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) :
    globalDepolarizingChannel p X = (1 - p) • X + p • trivProj (ι → ZMod 2) X := by rfl

/-- `globalDepolarizingChannel p` is trace-preserving for every `p : ℂ`. -/
theorem isTracePreservingMap_globalDepolarizingChannel (p : ℂ) :
    IsTracePreservingMap (globalDepolarizingChannel (ι := ι) p) := by
  intro X
  have hc : (Fintype.card (ι → ZMod 2) : ℂ) ≠ 0 := by
    rw [Fintype.card_fun, ZMod.card]; exact Nat.cast_ne_zero.mpr (pow_ne_zero _ (by omega))
  simp only [globalDepolarizingChannel_apply, trivProj_apply, trace_add, trace_smul, trace_one,
    smul_eq_mul, div_mul_cancel₀ _ hc]
  ring

/-- `globalDepolarizingChannel p` is a quantum channel for `0 ≤ p ≤ 1`. -/
theorem isQuantumChannel_globalDepolarizingChannel {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsQuantumChannel (globalDepolarizingChannel (ι := ι) (p : ℂ)) := by
  have heq : globalDepolarizingChannel (ι := ι) (p : ℂ) =
      ((1 - p : ℝ) : ℂ) • LinearMap.id + (p : ℂ) • trivProj (ι → ZMod 2) := by
    rw [globalDepolarizingChannel_def]; push_cast; rfl
  rw [heq]
  exact isQuantumChannel_convex_comb IsQuantumChannel.id isQuantumChannel_trivProj hp0 hp1

/-- Superoperator trace of the global depolarizing channel:
`Tr[Λ_dep] = 1 + (d² - 1)(1 - p)` (`RobustShadowPRLFinal.tex:1993`). -/
theorem superopTrace_globalDepolarizingChannel (p : ℂ) :
    superopTrace (globalDepolarizingChannel (ι := ι) p) =
      1 + (((2 ^ Fintype.card ι : ℕ) : ℂ) ^ 2 - 1) * (1 - p) := by
  rw [globalDepolarizingChannel_def, superopTrace_add, superopTrace_smul, superopTrace_smul,
    superopTrace_id, superopTrace_trivProj, Fintype.card_fun, ZMod.card]
  ring

/-- `λ_Z(Λ_dep) = 1 - p` (`RobustShadowPRLFinal.tex:1995`). -/
theorem lambdaZ_globalDepolarizingChannel [Nonempty ι] (p : ℂ) :
    lambdaZ (globalDepolarizingChannel (ι := ι) p) = 1 - p := by
  rw [lambdaZ_def, globalDepolarizingChannel_def, LinearMap.comp_add, LinearMap.comp_smul,
    LinearMap.comp_smul, LinearMap.comp_id, pauliZProj_comp_trivProj, smul_zero, add_zero,
    superopTrace_smul, mul_div_cancel_right₀]
  rw [superopTrace_pauliZProj, Fintype.card_fun, ZMod.card]
  exact two_pow_card_sub_one_ne_zero

/-- `λ_adj(Λ_dep) = 1 - p` (`RobustShadowPRLFinal.tex:1998`). -/
theorem lambdaAdj_globalDepolarizingChannel [Nonempty ι] (p : ℂ) :
    lambdaAdj (globalDepolarizingChannel (ι := ι) p) = 1 - p := by
  rw [lambdaAdj_def, globalDepolarizingChannel_def, LinearMap.comp_add, LinearMap.comp_smul,
    LinearMap.comp_smul, LinearMap.comp_id, adjProj_comp_trivProj, smul_zero, add_zero,
    superopTrace_smul, mul_div_cancel_right₀]
  rw [superopTrace_adjProj, Fintype.card_fun, ZMod.card]
  exact two_pow_card_sq_sub_one_ne_zero

/-- **Lemma 6** (`RobustShadowPRLFinal.tex:1976-2000`): for the global depolarizing channel with
`p ≠ 1`, the Clifford RB-calibrated frame operator is exact (`ℳ̂_adj⁻¹ ℳ♮ - 1 = 0`). -/
theorem lemma_global_depolarizing_calibration [Nonempty ι] {p : ℂ} (hp : p ≠ 1) :
    calibratedFrameOpInv (ι := ι) (lambdaAdj (globalDepolarizingChannel (ι := ι) p)) ∘ₗ
        physicalFrameOp (cliffordFinset ι) (globalDepolarizingChannel (ι := ι) p) -
      LinearMap.id = 0 := by
  have h1p : 1 - p ≠ 0 := sub_ne_zero.mpr hp.symm
  have hlam : lambdaAdj (globalDepolarizingChannel (ι := ι) p) ≠ 0 := by
    rw [lambdaAdj_globalDepolarizingChannel]; exact h1p
  rw [lemma_diff_calibrated_inv (isTracePreservingMap_globalDepolarizingChannel p) hlam,
    lambdaZ_globalDepolarizingChannel, lambdaAdj_globalDepolarizingChannel, div_self h1p, sub_self,
    zero_smul]

/-! #### Lemma 7: Local depolarizing noise -/

/-- Single-qubit depolarizing channel `X ↦ (1 - p) X + p (Tr(X) / 2) 1`. -/
def singleDepol (p : ℂ) :
    Matrix (ZMod 2) (ZMod 2) ℂ →ₗ[ℂ] Matrix (ZMod 2) (ZMod 2) ℂ :=
  (1 - p) • LinearMap.id + p • trivProj (ZMod 2)

/-- Definitional expansion of `singleDepol`. -/
theorem singleDepol_def (p : ℂ) :
    singleDepol p = (1 - p) • LinearMap.id + p • trivProj (ZMod 2) := by rfl

/-- `n`-qubit local depolarizing channel `Λ_{dep,loc} = singleDepol(p)^{⊗n}`
(`RobustShadowPRLFinal.tex:2017`). -/
def localDepolarizingChannel (p : ℂ) : SuperOp ι :=
  tensorChannel ι (singleDepol p)

/-- Definitional expansion of `localDepolarizingChannel`. -/
theorem localDepolarizingChannel_def (p : ℂ) :
    localDepolarizingChannel (ι := ι) p = tensorChannel ι (singleDepol p) := by rfl

private lemma isTracePreservingMap_singleDepol (p : ℂ) :
    IsTracePreservingMap (singleDepol p) := by
  intro X
  simp only [singleDepol_def, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
    trivProj_apply, trace_add, trace_smul, trace_one, ZMod.card, smul_eq_mul]
  ring

/-- `localDepolarizingChannel p` is a quantum channel for `0 ≤ p ≤ 1`. -/
theorem isQuantumChannel_localDepolarizingChannel {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsQuantumChannel (localDepolarizingChannel (ι := ι) (p : ℂ)) := by
  rw [localDepolarizingChannel_def]
  apply isQuantumChannel_tensorChannel
  have heq : singleDepol (p : ℂ) =
      ((1 - p : ℝ) : ℂ) • LinearMap.id + (p : ℂ) • trivProj (ZMod 2) := by
    rw [singleDepol_def]; push_cast; rfl
  rw [heq]
  exact isQuantumChannel_convex_comb IsQuantumChannel.id isQuantumChannel_trivProj hp0 hp1

private lemma sum_diag_singleDepol (p : ℂ) :
    ∑ b : ZMod 2, singleDepol p (Matrix.single b b 1) b b = 2 - p := by
  rw [sum_zmod2]
  simp only [singleDepol_def, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
    trivProj_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.single_apply, Matrix.one_apply,
    Matrix.trace_single_eq_same, ZMod.card, smul_eq_mul, and_self, ↓reduceIte, mul_one]
  norm_num; ring

private lemma superopTrace_singleDepol (p : ℂ) :
    superopTrace (singleDepol p) = 4 - 3 * p := by
  rw [singleDepol_def, superopTrace_add, superopTrace_smul, superopTrace_smul, superopTrace_id,
    superopTrace_trivProj, ZMod.card]
  norm_num; ring

/-- **Lemma 7 (`λ_Z`)** (`eq:local_depol_values`, `RobustShadowPRLFinal.tex:2019`):
`λ_Z(Λ_{dep,loc}) = ((2 - p)^n - 1) / (d - 1)`. -/
theorem lambdaZ_localDepolarizingChannel (p : ℂ) :
    lambdaZ (localDepolarizingChannel (ι := ι) p) =
      ((2 - p) ^ Fintype.card ι - 1) / (((2 ^ Fintype.card ι : ℕ) : ℂ) - 1) := by
  rw [localDepolarizingChannel_def,
    lambdaZ_of_tp (isTracePreservingMap_tensorChannel (isTracePreservingMap_singleDepol p)),
    sum_diag_tensorChannel, sum_diag_singleDepol]

/-- **Lemma 7 (`λ_adj`)** (`eq:local_depol_values`, `RobustShadowPRLFinal.tex:2019`):
`λ_adj(Λ_{dep,loc}) = ((4 - 3p)^n - 1) / (d² - 1)`. -/
theorem lambdaAdj_localDepolarizingChannel (p : ℂ) :
    lambdaAdj (localDepolarizingChannel (ι := ι) p) =
      ((4 - 3 * p) ^ Fintype.card ι - 1) / (((2 ^ Fintype.card ι : ℕ) : ℂ) ^ 2 - 1) := by
  rw [localDepolarizingChannel_def,
    lambdaAdj_of_tp (isTracePreservingMap_tensorChannel (isTracePreservingMap_singleDepol p)),
    superopTrace_tensorChannel, superopTrace_singleDepol]

/-- **Lemma 7 (calibrated bias)** (`RobustShadowPRLFinal.tex:2024-2026`):
for `(4 - 3p)^n - 1 ≠ 0`,
`ℳ̂_adj⁻¹ ℳ♮ - 1 = ((d + 1) * ((2 - p)^n - 1) / ((4 - 3p)^n - 1) - 1) Π_adj`. -/
theorem lemma_local_depolarizing_bias [Nonempty ι] {p : ℂ}
    (hp : (4 - 3 * p) ^ Fintype.card ι - 1 ≠ 0) :
    calibratedFrameOpInv (ι := ι) (lambdaAdj (localDepolarizingChannel (ι := ι) p)) ∘ₗ
        physicalFrameOp (cliffordFinset ι) (localDepolarizingChannel (ι := ι) p) -
      LinearMap.id =
      ((((2 ^ Fintype.card ι : ℕ) : ℂ) + 1) *
        (((2 - p) ^ Fintype.card ι - 1) / ((4 - 3 * p) ^ Fintype.card ι - 1)) - 1) •
        adjProj (ι → ZMod 2) := by
  have htp : IsTracePreservingMap (localDepolarizingChannel (ι := ι) p) := by
    rw [localDepolarizingChannel_def]
    exact isTracePreservingMap_tensorChannel (isTracePreservingMap_singleDepol p)
  have hlam : lambdaAdj (localDepolarizingChannel (ι := ι) p) ≠ 0 := by
    rw [lambdaAdj_localDepolarizingChannel]
    exact div_ne_zero hp two_pow_card_sq_sub_one_ne_zero
  rw [lemma_diff_calibrated_inv htp hlam, lambdaZ_localDepolarizingChannel,
    lambdaAdj_localDepolarizingChannel]
  congr 1
  have hsub : ((2 ^ Fintype.card ι : ℕ) : ℂ) - 1 ≠ 0 := two_pow_card_sub_one_ne_zero
  have hadd : ((2 ^ Fintype.card ι : ℕ) : ℂ) + 1 ≠ 0 := two_pow_card_add_one_ne_zero
  rw [show ((2 ^ Fintype.card ι : ℕ) : ℂ) ^ 2 - 1 =
      (((2 ^ Fintype.card ι : ℕ) : ℂ) - 1) * (((2 ^ Fintype.card ι : ℕ) : ℂ) + 1) by ring]
  field_simp

/-! #### Lemma 8: Bit-flip noise -/

/-- Single-qubit bit-flip channel `X ↦ (1 - p) X + p (σ_X X σ_X)`. -/
def singleBitFlip (p : ℂ) :
    Matrix (ZMod 2) (ZMod 2) ℂ →ₗ[ℂ] Matrix (ZMod 2) (ZMod 2) ℂ :=
  (1 - p) • LinearMap.id + p • unitaryChannel pauliX

/-- Definitional expansion of `singleBitFlip`. -/
theorem singleBitFlip_def (p : ℂ) :
    singleBitFlip p = (1 - p) • LinearMap.id + p • unitaryChannel pauliX := by rfl

/-- `n`-qubit local bit-flip channel `Λ_flip = singleBitFlip(p)^{⊗n}`
(`RobustShadowPRLFinal.tex:2075`). -/
def bitFlipChannel (p : ℂ) : SuperOp ι :=
  tensorChannel ι (singleBitFlip p)

/-- Definitional expansion of `bitFlipChannel`. -/
theorem bitFlipChannel_def (p : ℂ) :
    bitFlipChannel (ι := ι) p = tensorChannel ι (singleBitFlip p) := by rfl

private lemma pauliX_conjTranspose_eq : pauliXᴴ = pauliX := by
  ext y x
  rcases zmod2_cases y with rfl | rfl <;> rcases zmod2_cases x with rfl | rfl <;>
    simp [show (1 : ZMod 2) + 1 = 0 by decide]

private lemma isQuantumChannel_pauliX : IsQuantumChannel (unitaryChannel pauliX) :=
  isQuantumChannel_unitaryChannel (by rw [pauliX_conjTranspose_eq, pauliX_mul_self])

private lemma isTracePreservingMap_singleBitFlip (p : ℂ) :
    IsTracePreservingMap (singleBitFlip p) := by
  intro X
  simp only [singleBitFlip_def, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
    trace_add, trace_smul, isQuantumChannel_pauliX.isTracePreservingMap X, smul_eq_mul]
  ring

/-- `bitFlipChannel p` is a quantum channel for `0 ≤ p ≤ 1`. -/
theorem isQuantumChannel_bitFlipChannel {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsQuantumChannel (bitFlipChannel (ι := ι) (p : ℂ)) := by
  rw [bitFlipChannel_def]
  apply isQuantumChannel_tensorChannel
  have heq : singleBitFlip (p : ℂ) =
      ((1 - p : ℝ) : ℂ) • LinearMap.id + (p : ℂ) • unitaryChannel pauliX := by
    rw [singleBitFlip_def]; push_cast; rfl
  rw [heq]
  exact isQuantumChannel_convex_comb IsQuantumChannel.id isQuantumChannel_pauliX hp0 hp1

private lemma pauliX_mul_single_mul_pauliX (a b y x : ZMod 2) :
    (pauliX * Matrix.single a b (1 : ℂ) * pauliXᴴ) y x =
      if y = a + 1 ∧ x = b + 1 then 1 else 0 := by
  rw [pauliX_conjTranspose_eq]
  simp only [Matrix.mul_apply, pauliX_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ _)]
  · rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
    · have hxb : (b = x + 1) ↔ (x = b + 1) := by
        rcases zmod2_cases b with rfl | rfl <;> rcases zmod2_cases x with rfl | rfl <;> decide
      simp only [hxb]; by_cases hy : y = a + 1 <;> by_cases hx : x = b + 1 <;> simp [hy, hx]
    · intro k _ hka; simp [hka.symm]
  · intro l _ hlb
    rw [Finset.sum_eq_zero (fun k _ ↦ by simp [hlb.symm]), zero_mul]

private lemma sum_diag_singleBitFlip (p : ℂ) :
    ∑ b : ZMod 2, singleBitFlip p (Matrix.single b b 1) b b = 2 * (1 - p) := by
  rw [sum_zmod2]
  simp only [singleBitFlip_def, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
    unitaryChannel_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.single_apply,
    pauliX_mul_single_mul_pauliX, smul_eq_mul]
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  simp [h01, h10, h11]; ring

private lemma superopTrace_singleBitFlip (p : ℂ) :
    superopTrace (singleBitFlip p) = 4 * (1 - p) := by
  rw [singleBitFlip_def, superopTrace_add, superopTrace_smul, superopTrace_smul, superopTrace_id,
    ZMod.card]
  have hX : superopTrace (unitaryChannel pauliX) = 0 := by
    rw [superopTrace_eq_sum_single]
    refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
    rw [unitaryChannel_apply, pauliX_mul_single_mul_pauliX]
    have hne : a ≠ a + 1 := by rcases zmod2_cases a with rfl | rfl <;> decide
    simp [hne]
  rw [hX]; norm_num; ring

/-- **Lemma 8 (`λ_Z`)** (`RobustShadowPRLFinal.tex:2077`):
`λ_Z(Λ_flip) = (d (1 - p)^n - 1) / (d - 1)`. -/
theorem lambdaZ_bitFlipChannel (p : ℂ) :
    lambdaZ (bitFlipChannel (ι := ι) p) =
      (((2 ^ Fintype.card ι : ℕ) : ℂ) * (1 - p) ^ Fintype.card ι - 1) /
        (((2 ^ Fintype.card ι : ℕ) : ℂ) - 1) := by
  rw [bitFlipChannel_def,
    lambdaZ_of_tp (isTracePreservingMap_tensorChannel (isTracePreservingMap_singleBitFlip p)),
    sum_diag_tensorChannel, sum_diag_singleBitFlip, mul_pow]
  norm_cast

/-- **Lemma 8 (`λ_adj`)** (`RobustShadowPRLFinal.tex:2077`):
`λ_adj(Λ_flip) = (d² (1 - p)^n - 1) / (d² - 1)`. -/
theorem lambdaAdj_bitFlipChannel (p : ℂ) :
    lambdaAdj (bitFlipChannel (ι := ι) p) =
      (((2 ^ Fintype.card ι : ℕ) : ℂ) ^ 2 * (1 - p) ^ Fintype.card ι - 1) /
        (((2 ^ Fintype.card ι : ℕ) : ℂ) ^ 2 - 1) := by
  rw [bitFlipChannel_def,
    lambdaAdj_of_tp (isTracePreservingMap_tensorChannel (isTracePreservingMap_singleBitFlip p)),
    superopTrace_tensorChannel, superopTrace_singleBitFlip, mul_pow]
  have h4 : (4 : ℂ) ^ Fintype.card ι = ((2 ^ Fintype.card ι : ℕ) : ℂ) ^ 2 := by
    rw [show (4 : ℂ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]; push_cast; rfl
  rw [h4]

/-- **Lemma 8 (calibrated bias)** (`RobustShadowPRLFinal.tex:2081-2083`):
for `d² (1 - p)^n - 1 ≠ 0`,
`ℳ̂_adj⁻¹ ℳ♮ - 1 = ((d + 1) * (d (1 - p)^n - 1) / (d² (1 - p)^n - 1) - 1) Π_adj`. -/
theorem lemma_bitFlip_bias [Nonempty ι] {p : ℂ}
    (hp : ((2 ^ Fintype.card ι : ℕ) : ℂ) ^ 2 * (1 - p) ^ Fintype.card ι - 1 ≠ 0) :
    calibratedFrameOpInv (ι := ι) (lambdaAdj (bitFlipChannel (ι := ι) p)) ∘ₗ
        physicalFrameOp (cliffordFinset ι) (bitFlipChannel (ι := ι) p) - LinearMap.id =
      ((((2 ^ Fintype.card ι : ℕ) : ℂ) + 1) *
        ((((2 ^ Fintype.card ι : ℕ) : ℂ) * (1 - p) ^ Fintype.card ι - 1) /
          (((2 ^ Fintype.card ι : ℕ) : ℂ) ^ 2 * (1 - p) ^ Fintype.card ι - 1)) - 1) •
        adjProj (ι → ZMod 2) := by
  have htp : IsTracePreservingMap (bitFlipChannel (ι := ι) p) := by
    rw [bitFlipChannel_def]
    exact isTracePreservingMap_tensorChannel (isTracePreservingMap_singleBitFlip p)
  have hlam : lambdaAdj (bitFlipChannel (ι := ι) p) ≠ 0 := by
    rw [lambdaAdj_bitFlipChannel]
    exact div_ne_zero hp two_pow_card_sq_sub_one_ne_zero
  rw [lemma_diff_calibrated_inv htp hlam, lambdaZ_bitFlipChannel, lambdaAdj_bitFlipChannel]
  congr 1
  have hsub : ((2 ^ Fintype.card ι : ℕ) : ℂ) - 1 ≠ 0 := two_pow_card_sub_one_ne_zero
  have hadd : ((2 ^ Fintype.card ι : ℕ) : ℂ) + 1 ≠ 0 := two_pow_card_add_one_ne_zero
  rw [show ((2 ^ Fintype.card ι : ℕ) : ℂ) ^ 2 - 1 =
      (((2 ^ Fintype.card ι : ℕ) : ℂ) - 1) * (((2 ^ Fintype.card ι : ℕ) : ℂ) + 1) by ring]
  field_simp

/-! #### Lemma 9: Amplitude damping noise (sharp repair and Case-1 counterexample) -/

/-- First amplitude-damping Kraus operator `E₀ = diag(1, √(1 - γ))`. -/
def ampDampKraus0 (γ : ℝ) : Matrix (ZMod 2) (ZMod 2) ℂ :=
  Matrix.diagonal fun x : ZMod 2 ↦ if x = 0 then 1 else (Real.sqrt (1 - γ) : ℂ)

/-- Second amplitude-damping Kraus operator `E₁ = √γ |0⟩⟨1|`. -/
def ampDampKraus1 (γ : ℝ) : Matrix (ZMod 2) (ZMod 2) ℂ :=
  (Real.sqrt γ : ℂ) • Matrix.single (0 : ZMod 2) 1 1

/-- Definitional expansion of `ampDampKraus0`. -/
theorem ampDampKraus0_def (γ : ℝ) :
    ampDampKraus0 γ =
      Matrix.diagonal fun x : ZMod 2 ↦ if x = 0 then 1 else (Real.sqrt (1 - γ) : ℂ) := by rfl

/-- Definitional expansion of `ampDampKraus1`. -/
theorem ampDampKraus1_def (γ : ℝ) :
    ampDampKraus1 γ = (Real.sqrt γ : ℂ) • Matrix.single (0 : ZMod 2) 1 1 := by rfl

/-- Single-qubit amplitude damping channel `X ↦ E₀ X E₀ᴴ + E₁ X E₁ᴴ` with damping parameter `γ`. -/
def singleAmpDamp (γ : ℝ) :
    Matrix (ZMod 2) (ZMod 2) ℂ →ₗ[ℂ] Matrix (ZMod 2) (ZMod 2) ℂ :=
  krausChannel ![ampDampKraus0 γ, ampDampKraus1 γ]

/-- Definitional expansion of `singleAmpDamp`. -/
theorem singleAmpDamp_def (γ : ℝ) :
    singleAmpDamp γ = krausChannel ![ampDampKraus0 γ, ampDampKraus1 γ] := by rfl

/-- Single-qubit noisy amplitude damping channel `p • id + (1 - p) • singleAmpDamp γ`
(`RobustShadowPRLFinal.tex:2131`). -/
def singleNoisyAmpDamp (p γ : ℝ) :
    Matrix (ZMod 2) (ZMod 2) ℂ →ₗ[ℂ] Matrix (ZMod 2) (ZMod 2) ℂ :=
  (p : ℂ) • LinearMap.id + ((1 - p : ℝ) : ℂ) • singleAmpDamp γ

/-- Definitional expansion of `singleNoisyAmpDamp`. -/
theorem singleNoisyAmpDamp_def (p γ : ℝ) :
    singleNoisyAmpDamp p γ = (p : ℂ) • LinearMap.id + ((1 - p : ℝ) : ℂ) • singleAmpDamp γ := by
  rfl

/-- `n`-qubit amplitude damping noise channel `Λ_AD = singleNoisyAmpDamp(p, γ)^{⊗n}`
(`ex:amp_damp_noise`, `RobustShadowPRLFinal.tex:2131`). -/
def ampDampChannel (p γ : ℝ) : SuperOp ι :=
  tensorChannel ι (singleNoisyAmpDamp p γ)

/-- Definitional expansion of `ampDampChannel`. -/
theorem ampDampChannel_def (p γ : ℝ) :
    ampDampChannel (ι := ι) p γ = tensorChannel ι (singleNoisyAmpDamp p γ) := by rfl

private lemma isQuantumChannel_singleAmpDamp {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    IsQuantumChannel (singleAmpDamp γ) := by
  rw [singleAmpDamp_def]
  apply isQuantumChannel_krausChannel
  ext y x
  simp only [Fin.sum_univ_two, Matrix.add_apply, Matrix.mul_apply, conjTranspose_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, ampDampKraus0_def,
    ampDampKraus1_def, Matrix.diagonal_apply, Matrix.smul_apply, Matrix.single_apply,
    Matrix.one_apply, smul_eq_mul, sum_zmod2]
  have hsq1 : (Real.sqrt (1 - γ) : ℂ) * (Real.sqrt (1 - γ) : ℂ) = (1 - γ : ℝ) := by
    exact_mod_cast Real.mul_self_sqrt (sub_nonneg.mpr hγ1)
  have hsq2 : (Real.sqrt γ : ℂ) * (Real.sqrt γ : ℂ) = (γ : ℝ) := by
    exact_mod_cast Real.mul_self_sqrt hγ0
  rcases zmod2_cases y with rfl | rfl <;> rcases zmod2_cases x with rfl | rfl <;>
    simp [Complex.conj_ofReal, hsq1, hsq2]

/-- `ampDampChannel p γ` is a quantum channel for `0 ≤ p ≤ 1` and `0 ≤ γ ≤ 1`. -/
theorem isQuantumChannel_ampDampChannel {p γ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    IsQuantumChannel (ampDampChannel (ι := ι) p γ) := by
  rw [ampDampChannel_def]
  apply isQuantumChannel_tensorChannel
  have heq : singleNoisyAmpDamp p γ =
      ((1 - (1 - p) : ℝ) : ℂ) • LinearMap.id + ((1 - p : ℝ) : ℂ) • singleAmpDamp γ := by
    rw [singleNoisyAmpDamp_def]; simp
  rw [heq]
  exact isQuantumChannel_convex_comb IsQuantumChannel.id
    (isQuantumChannel_singleAmpDamp hγ0 hγ1) (sub_nonneg.mpr hp1) (by linarith)

private lemma isTracePreservingMap_singleNoisyAmpDamp (p : ℝ) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    IsTracePreservingMap (singleNoisyAmpDamp p γ) := by
  intro X
  have htp := (isQuantumChannel_singleAmpDamp hγ0 hγ1).isTracePreservingMap X
  simp only [singleNoisyAmpDamp_def, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
    trace_add, trace_smul, htp, smul_eq_mul]
  push_cast; ring

private lemma singleAmpDamp_single_apply {γ : ℝ} (hγ1 : γ ≤ 1) (a b : ZMod 2) :
    singleAmpDamp γ (Matrix.single a b 1) a b =
      if a = 0 ∧ b = 0 then 1
      else if a = 1 ∧ b = 1 then ((1 - γ : ℝ) : ℂ)
      else (Real.sqrt (1 - γ) : ℂ) := by
  simp only [singleAmpDamp_def, krausChannel_apply, Fin.sum_univ_two, Matrix.add_apply,
    Matrix.mul_apply, conjTranspose_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    ampDampKraus0_def, ampDampKraus1_def, Matrix.diagonal_apply,
    Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, sum_zmod2]
  have hsq1 : (Real.sqrt (1 - γ) : ℂ) * (Real.sqrt (1 - γ) : ℂ) = (1 - γ : ℝ) := by
    exact_mod_cast Real.mul_self_sqrt (sub_nonneg.mpr hγ1)
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [Complex.conj_ofReal, hsq1]

private lemma sum_diag_singleNoisyAmpDamp (p : ℝ) {γ : ℝ} (hγ1 : γ ≤ 1) :
    ∑ b : ZMod 2, singleNoisyAmpDamp p γ (Matrix.single b b 1) b b =
      ((2 - (1 - p) * γ : ℝ) : ℂ) := by
  rw [sum_zmod2]
  simp only [singleNoisyAmpDamp_def, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
    Matrix.add_apply, Matrix.smul_apply, Matrix.single_apply, singleAmpDamp_single_apply hγ1,
    smul_eq_mul]
  norm_num; ring

private lemma superopTrace_singleNoisyAmpDamp (p : ℝ) {γ : ℝ} (hγ1 : γ ≤ 1) :
    superopTrace (singleNoisyAmpDamp p γ) =
      ((2 - γ + 2 * Real.sqrt (1 - γ) + p * (2 + γ - 2 * Real.sqrt (1 - γ)) : ℝ) : ℂ) := by
  rw [singleNoisyAmpDamp_def, superopTrace_add, superopTrace_smul, superopTrace_smul,
    superopTrace_id, ZMod.card, superopTrace_eq_sum_single]
  simp_rw [singleAmpDamp_single_apply hγ1, sum_zmod2]
  norm_num; ring

/-- **Sharp repair of Lemma 9 (`λ_Z`)** (`ex:amp_damp_noise`, `RobustShadowPRLFinal.tex:2133`):
for `0 ≤ γ ≤ 1`, `λ_Z(Λ_AD) = ((2 - (1 - p) γ)^n - 1) / (d - 1)`. -/
theorem lambdaZ_ampDampChannel (p : ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    lambdaZ (ampDampChannel (ι := ι) p γ) =
      (((2 - (1 - p) * γ : ℝ) : ℂ) ^ Fintype.card ι - 1) /
        (((2 ^ Fintype.card ι : ℕ) : ℂ) - 1) := by
  rw [ampDampChannel_def,
    lambdaZ_of_tp (isTracePreservingMap_tensorChannel
      (isTracePreservingMap_singleNoisyAmpDamp p hγ0 hγ1)),
    sum_diag_tensorChannel, sum_diag_singleNoisyAmpDamp p hγ1]

/-- **Lemma 9 (`λ_adj`)** (`ex:amp_damp_noise`, `RobustShadowPRLFinal.tex:2137`):
for `0 ≤ γ ≤ 1`,
`λ_adj(Λ_AD) = ((2 - γ + 2√(1-γ) + p(2 + γ - 2√(1-γ)))^n - 1) / (d² - 1)`. -/
theorem lambdaAdj_ampDampChannel (p : ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    lambdaAdj (ampDampChannel (ι := ι) p γ) =
      ((((2 - γ + 2 * Real.sqrt (1 - γ) + p * (2 + γ - 2 * Real.sqrt (1 - γ))) : ℝ) : ℂ) ^
          Fintype.card ι - 1) /
        (((2 ^ Fintype.card ι : ℕ) : ℂ) ^ 2 - 1) := by
  rw [ampDampChannel_def,
    lambdaAdj_of_tp (isTracePreservingMap_tensorChannel
      (isTracePreservingMap_singleNoisyAmpDamp p hγ0 hγ1)),
    superopTrace_tensorChannel, superopTrace_singleNoisyAmpDamp p hγ1]

/-- **Case-1 counterexample to the literal `λ_Z` formula in Lemma 9**
(`ex:amp_damp_noise`, `RobustShadowPRLFinal.tex:2133`): on `2` qubits (`Fin 2`) with `p = 1/2`
and `γ = 1`, `Λ_AD` is a valid quantum channel with true value `λ_Z(Λ_AD) = 5 / 12`, whereas the
literal expression `(d + (2 - p + (p - 1) γ)^n - (2 - p)^n - 1) / (d - 1)` evaluates to `7 / 12`.
-/
theorem lemma_ampDamp_literal_lambdaZ_counterexample :
    IsQuantumChannel (ampDampChannel (ι := Fin 2) (1 / 2) 1) ∧
      lambdaZ (ampDampChannel (ι := Fin 2) (1 / 2) 1) = (5 / 12 : ℂ) ∧
      ((4 : ℂ) + (2 - (1 / 2 : ℂ) + ((1 / 2 : ℂ) - 1) * 1) ^ 2 -
          (2 - (1 / 2 : ℂ)) ^ 2 - 1) / ((4 : ℂ) - 1) = (7 / 12 : ℂ) ∧
      lambdaZ (ampDampChannel (ι := Fin 2) (1 / 2) 1) ≠
        ((4 : ℂ) + (2 - (1 / 2 : ℂ) + ((1 / 2 : ℂ) - 1) * 1) ^ 2 -
          (2 - (1 / 2 : ℂ)) ^ 2 - 1) / ((4 : ℂ) - 1) := by
  have hch : IsQuantumChannel (ampDampChannel (ι := Fin 2) (1 / 2) 1) :=
    isQuantumChannel_ampDampChannel (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htrue : lambdaZ (ampDampChannel (ι := Fin 2) (1 / 2) 1) = (5 / 12 : ℂ) := by
    rw [lambdaZ_ampDampChannel (1 / 2) (by norm_num) (by norm_num), Fintype.card_fin]
    norm_num
  have hlit : ((4 : ℂ) + (2 - (1 / 2 : ℂ) + ((1 / 2 : ℂ) - 1) * 1) ^ 2 -
      (2 - (1 / 2 : ℂ)) ^ 2 - 1) / ((4 : ℂ) - 1) = (7 / 12 : ℂ) := by norm_num
  refine ⟨hch, htrue, hlit, ?_⟩
  rw [htrue, hlit]; norm_num

end NoiseExamples

/-! ### 4. Lemma 10: Local Clifford shadow estimation -/

section LocalClifford

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Local-Clifford frame coefficient `c_w = Tr[Π_w B Λ] / 3^|w|`
(`eq:natM_local_Clifford`, `RobustShadowPRLFinal.tex:2196`). -/
def localCliffordCoeff (w : ι → Bool) (Λ : SuperOp ι) : ℂ :=
  superopTrace (localCliffordProj w ∘ₗ computationalDephasing (ι → ZMod 2) ∘ₗ Λ) /
    ((3 : ℂ) ^ (Finset.univ.filter fun i ↦ w i = true).card)

/-- Definitional expansion of `localCliffordCoeff`. -/
theorem localCliffordCoeff_def (w : ι → Bool) (Λ : SuperOp ι) :
    localCliffordCoeff w Λ =
      superopTrace (localCliffordProj w ∘ₗ computationalDephasing (ι → ZMod 2) ∘ₗ Λ) /
        ((3 : ℂ) ^ (Finset.univ.filter fun i ↦ w i = true).card) := by rfl

/-- Local-Clifford probe superoperator `B_w = Π_w B Π_w` (`RobustShadowPRLFinal.tex:2256`). -/
def localProbeOp (w : ι → Bool) : SuperOp ι :=
  localCliffordProj w ∘ₗ computationalDephasing (ι → ZMod 2) ∘ₗ localCliffordProj w

/-- Definitional expansion of `localProbeOp`. -/
theorem localProbeOp_def (w : ι → Bool) :
    localProbeOp w =
      localCliffordProj w ∘ₗ computationalDephasing (ι → ZMod 2) ∘ₗ localCliffordProj w := by rfl

/-- Local-Clifford fidelity parameter `p_{w,B}(Λ) = Tr[B_w Λ] / 3^|w|`
(`eq:loc_fidelities`, `RobustShadowPRLFinal.tex:2252-2254`). -/
def localFidelityParam (w : ι → Bool) (Λ : SuperOp ι) : ℂ :=
  superopTrace (localProbeOp w ∘ₗ Λ) /
    ((3 : ℂ) ^ (Finset.univ.filter fun i ↦ w i = true).card)

/-- Definitional expansion of `localFidelityParam`. -/
theorem localFidelityParam_def (w : ι → Bool) (Λ : SuperOp ι) :
    localFidelityParam w Λ =
      superopTrace (localProbeOp w ∘ₗ Λ) /
        ((3 : ℂ) ^ (Finset.univ.filter fun i ↦ w i = true).card) := by rfl

/-- Calibrated local-Clifford frame operator `ℳ̂_loc = ∑_{w ∈ W} p_{w,B}(Λ) Π_w`
(`eq:loc_frame_operator`, `RobustShadowPRLFinal.tex:2282`). -/
def localCalibratedFrameOp (W : Finset (ι → Bool)) (Λ : SuperOp ι) : SuperOp ι :=
  ∑ w ∈ W, localFidelityParam w Λ • localCliffordProj w

/-- Definitional expansion of `localCalibratedFrameOp`. -/
theorem localCalibratedFrameOp_def (W : Finset (ι → Bool)) (Λ : SuperOp ι) :
    localCalibratedFrameOp W Λ = ∑ w ∈ W, localFidelityParam w Λ • localCliffordProj w := by rfl

/-- **Lemma 10 (frame operator)** (`eq:natM_local_Clifford`, `RobustShadowPRLFinal.tex:2194-2197`):
`ℳ♮ = ∑_w c_w Π_w` for the local Clifford group. -/
theorem lemma_localClifford_frameOp (Λ : SuperOp ι) :
    physicalFrameOp (localCliffordFinset ι) Λ =
      ∑ w : ι → Bool, localCliffordCoeff w Λ • localCliffordProj w := by
  rw [physicalFrameOp_eq_channelTwirl, channelTwirl_localCliffordFinset]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [localCliffordCoeff_def]

/-- **Lemma 10 (coefficient formula)** (`coeff_c_w`, `RobustShadowPRLFinal.tex:2200`):
`c_w = (2^n 3^|w|)⁻¹ ∑_{x,y} (-1)^{w · (x ⊕ y)} ⟨y,y| Λ |x,x⟩`. -/
theorem lemma_localClifford_coeff_eq (w : ι → Bool) (Λ : SuperOp ι) :
    localCliffordCoeff w Λ =
      (((2 ^ Fintype.card ι : ℕ) : ℂ) *
        (3 : ℂ) ^ (Finset.univ.filter fun i ↦ w i = true).card)⁻¹ *
        ∑ x : ι → ZMod 2, ∑ y : ι → ZMod 2,
          (-1 : ℂ) ^ (∑ i : ι, if w i then (x i + y i).val else 0) *
            Λ (Matrix.single x x 1) y y := by
  rw [localCliffordCoeff_def, superopTrace_localCliffordProj_comp_computationalDephasing_comp,
    div_eq_mul_inv, mul_inv]
  ring

/-- `B_w = Π_w B Π_w = Π_w B` (`RobustShadowPRLFinal.tex:2265`). -/
theorem localProbeOp_eq (w : ι → Bool) :
    localProbeOp w = localCliffordProj w ∘ₗ computationalDephasing (ι → ZMod 2) :=
  localCliffordProj_comp_computationalDephasing_comp_self w

/-- `p_{w,B}(Λ) = c_w` (`RobustShadowPRLFinal.tex:2267`). -/
theorem localFidelityParam_eq_coeff (w : ι → Bool) (Λ : SuperOp ι) :
    localFidelityParam w Λ = localCliffordCoeff w Λ := by
  rw [localFidelityParam_def, localProbeOp_eq, LinearMap.comp_assoc, localCliffordCoeff_def]

/-- `B_w` is Hilbert–Schmidt self-adjoint: `B_w† = B_w` (`RobustShadowPRLFinal.tex:2274`). -/
theorem adjointMap_localProbeOp (w : ι → Bool) :
    adjointMap (localProbeOp w) = localProbeOp w := by
  apply LinearMap.ext; intro A
  ext i j
  rw [adjointMap_apply, localProbeOp_def]
  simp only [LinearMap.comp_apply]
  rw [trace_mul_localCliffordProj, trace_mul_computationalDephasing, trace_mul_localCliffordProj]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · simp
    · intro k _ hkj; simp [hkj.symm]
  · intro r _ hri
    exact Finset.sum_eq_zero fun k _ ↦ by simp [hri.symm]

/-- `Tr[B_w²] = 1` and `Tr[B_w] = 1` (and since `B_w† = B_w`, `Tr[B_w B_w†] = Tr[B_w] = 1`;
`RobustShadowPRLFinal.tex:2274`). -/
theorem superopTrace_localProbeOp_sq (w : ι → Bool) :
    superopTrace (localProbeOp w ∘ₗ localProbeOp w) = 1 ∧
      superopTrace (localProbeOp w) = 1 := by
  have hidem : localProbeOp w ∘ₗ localProbeOp w = localProbeOp w := by
    calc localProbeOp w ∘ₗ localProbeOp w
        = (localCliffordProj w ∘ₗ computationalDephasing (ι → ZMod 2) ∘ₗ localCliffordProj w) ∘ₗ
            computationalDephasing (ι → ZMod 2) := by
          rw [localProbeOp_eq]; rfl
      _ = localCliffordProj w ∘ₗ
            (computationalDephasing (ι → ZMod 2) ∘ₗ computationalDephasing (ι → ZMod 2)) := by
          rw [localCliffordProj_comp_computationalDephasing_comp_self]; rfl
      _ = localProbeOp w := by
          rw [computationalDephasing_comp_self, localProbeOp_eq]
  have htr : superopTrace (localProbeOp w) = 1 := by
    rw [localProbeOp_eq]
    exact superopTrace_localCliffordProj_comp_computationalDephasing w
  exact ⟨by rw [hidem, htr], htr⟩

/-- Exactness of the truncated calibrated local-Clifford frame operator on observables supported
in `W` (`eq:loc_frame_operator`, `RobustShadowPRLFinal.tex:2278-2284`): if
`∑ w ∈ W, Π_w(O) = O`, then `ℳ̂_loc(W)(O) = ℳ♮(O)`. -/
theorem localCalibratedFrameOp_agrees_on_support (W : Finset (ι → Bool)) (Λ : SuperOp ι)
    {O : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ}
    (hO : ∑ w ∈ W, localCliffordProj w O = O) :
    localCalibratedFrameOp W Λ O = physicalFrameOp (localCliffordFinset ι) Λ O := by
  rw [localCalibratedFrameOp_def, lemma_localClifford_frameOp]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, localFidelityParam_eq_coeff]
  refine Finset.sum_subset (Finset.subset_univ W) fun w _ hwW ↦ ?_
  have hzero : localCliffordProj w O = 0 := by
    rw [← hO, map_sum]
    refine Finset.sum_eq_zero fun w' hw'W ↦ ?_
    have hne : w ≠ w' := fun h ↦ hwW (h ▸ hw'W)
    have hcomp := congrArg (fun f ↦ f O) (localCliffordProj_comp_localCliffordProj w w')
    simpa [hne] using hcomp
  rw [hzero, smul_zero]

end LocalClifford

end Papers.arxiv_2403_04751
