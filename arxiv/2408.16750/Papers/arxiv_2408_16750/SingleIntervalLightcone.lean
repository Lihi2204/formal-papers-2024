module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Foligno, Bruno Bertini,
   "Entanglement of Disjoint Intervals in Dual-Unitary Circuits: Exact Results",
   arXiv:2408.16750 (v3), https://arxiv.org/abs/2408.16750, DOI:
   https://doi.org/10.22331/q-2025-03-26-1678. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_16750.LightconeReduction

/-!
# Single-Interval Dual-Unitary Peeling, Exact Entropy, and Gap-Trace Reduction

This module proves exact dual-unitary peeling of `pyramidIter` into `triangleUnitary` and
`coreState`, deduces the exact single-interval entanglement entropy and full thermalization from
`arXiv:2408.16750v3`, and reduces the disjoint-interval reduced density matrix to `traceGap` on
the enclosing contiguous interval under standard Lean axioms.

## Source correspondence

* Single-interval exact entanglement and thermalization: `\label{sec:entanglementdisjoint}`,
  `\label{eq:rmdinitial2}`.
* Gap partial-trace reduction for two disjoint intervals: `\label{fig:rhoA}`, `\label{fig:rhoA2}`.
-/

public section

namespace Papers.arxiv_2408_16750

open scoped Kronecker Matrix ComplexOrder

/-- Triangular causal unitary built from `r` shifted layers of `U` on `n` cells. -/
noncomputable def triangleUnitary {d : ℕ}
    (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    ∀ (n _ : ℕ), Matrix (CellConfig n d) (CellConfig n d) ℂ
  | _, 0 => 1
  | 0, _ + 1 => 1
  | m + 1, r + 1 =>
      evenLayerMatrix U (m + 1) *
        (triangleUnitary U m r ⊗ₖ (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)).submatrix
          (innerShiftEquiv (Fin d) m) (innerShiftEquiv (Fin d) m)
@[simp] theorem triangleUnitary_zero_right {d : ℕ}
    (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (n : ℕ) :
    triangleUnitary U n 0 = 1 := by cases n <;> rfl
@[simp] theorem triangleUnitary_zero_left {d : ℕ}
    (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (r : ℕ) :
    triangleUnitary U 0 (r + 1) = 1 := by rfl
@[simp] theorem triangleUnitary_succ {d : ℕ}
    (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (m r : ℕ) :
    triangleUnitary U (m + 1) (r + 1) =
      evenLayerMatrix U (m + 1) *
        (triangleUnitary U m r ⊗ₖ (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)).submatrix
          (innerShiftEquiv (Fin d) m) (innerShiftEquiv (Fin d) m) := by rfl

/-- Core mixed-plus-Bell-pair product state remaining after `r` dual-unitary peelings. -/
noncomputable def coreState (d : ℕ) :
    ∀ (n _ : ℕ), Matrix (CellConfig n d) (CellConfig n d) ℂ
  | n, 0 => Matrix.piKronecker fun _ : Fin n ↦ bellPairState d
  | 0, _ + 1 => 1
  | m + 1, r + 1 =>
      (coreState d m r ⊗ₖ
        (((d : ℝ) ^ 2)⁻¹ • (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ))).submatrix
        (innerShiftEquiv (Fin d) m) (innerShiftEquiv (Fin d) m)
@[simp] theorem coreState_zero_right (d n : ℕ) :
    coreState d n 0 = Matrix.piKronecker fun _ : Fin n ↦ bellPairState d := by cases n <;> rfl
@[simp] theorem coreState_zero_left (d r : ℕ) :
    coreState d 0 (r + 1) = 1 := by rfl
@[simp] theorem coreState_succ (d m r : ℕ) :
    coreState d (m + 1) (r + 1) =
      (coreState d m r ⊗ₖ
        (((d : ℝ) ^ 2)⁻¹ • (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ))).submatrix
        (innerShiftEquiv (Fin d) m) (innerShiftEquiv (Fin d) m) := by rfl

/-- `triangleUnitary U n r` is unitary whenever `U` is unitary. -/
theorem triangleUnitary_mem_unitaryGroup {d : ℕ}
    {U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin d × Fin d) ℂ) :
    ∀ (n r : ℕ), triangleUnitary U n r ∈ Matrix.unitaryGroup (CellConfig n d) ℂ
  | n, 0 => by simp only [triangleUnitary_zero_right]; exact one_mem _
  | 0, _ + 1 => by simp only [triangleUnitary_zero_left]; exact one_mem _
  | m + 1, r + 1 => by
      simp only [triangleUnitary_succ]
      refine mul_mem
        (evenLayerMatrix_def U (m + 1) ▸ Matrix.piKronecker_mem_unitaryGroup fun _ ↦ hU) ?_
      have ih := triangleUnitary_mem_unitaryGroup hU m r
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at ih ⊢
      have hk : (triangleUnitary U m r ⊗ₖ (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)) *
          (triangleUnitary U m r ⊗ₖ (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ))ᴴ = 1 := by
        rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
          ih, mul_one, Matrix.one_kronecker_one]
      have hct :
          ((triangleUnitary U m r ⊗ₖ (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)).submatrix
            (innerShiftEquiv (Fin d) m) (innerShiftEquiv (Fin d) m))ᴴ =
          (triangleUnitary U m r ⊗ₖ (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ))ᴴ.submatrix
            (innerShiftEquiv (Fin d) m) (innerShiftEquiv (Fin d) m) := by ext; simp
      rw [hct, Matrix.submatrix_mul_equiv, hk]
      ext i j; simp only [Matrix.submatrix_apply, Matrix.one_apply, Equiv.apply_eq_iff_eq]

private lemma traceOuter_coreState_zero {d : ℕ} (hd : 1 ≤ d) :
    ∀ n : ℕ, traceOuter n (Matrix.piKronecker fun _ : Fin (n + 1) ↦ bellPairState d) =
      coreState d n 1
  | 0 => by
      ext σ τ; rw [Subsingleton.elim σ default, Subsingleton.elim τ default]
      simp only [coreState, Matrix.one_apply_eq, traceOuter_def, Matrix.partialTraceRight_apply,
        Matrix.submatrix_apply, Matrix.piKronecker_apply]
      have htr := (isDensityMatrix_bellPairState hd).trace
      simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type] at htr
      rw [Fintype.sum_prod_type, ← htr]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Fin.prod_univ_one]
      have h0 : (innerShiftEquiv (Fin d) 0).symm (default, (a, b)) 0 = (a, b) := by
        ext <;> simp
      rw [h0]
  | m + 1 => by
      ext σ τ
      obtain ⟨⟨σ', b₁, c₁⟩, hσ⟩ := (innerShiftEquiv (Fin d) m).symm.surjective σ
      obtain ⟨⟨τ', b₂, c₂⟩, hτ⟩ := (innerShiftEquiv (Fin d) m).symm.surjective τ
      rw [← hσ, ← hτ]
      simp only [coreState, Matrix.submatrix_apply, Equiv.apply_symm_apply,
        Matrix.kroneckerMap_apply, Matrix.smul_apply, Matrix.one_apply,
        RCLike.real_smul_eq_coe_mul, traceOuter_def, Matrix.partialTraceRight_apply]
      have hprod : ∀ (ρ : CellConfig (m + 1) d) (ae : Fin d × Fin d) (ν : CellConfig (m + 2) d),
          (Matrix.piKronecker fun _ : Fin (m + 2) ↦ bellPairState d)
            ((innerShiftEquiv (Fin d) (m + 1)).symm (ρ, ae)) ν =
          bellPairState d (ae.1, (ρ 0).1) (ν 0) *
            (∏ i : Fin m, bellPairState d ((innerShiftEquiv (Fin d) m ρ).1 i) (ν i.castSucc.succ)) *
            bellPairState d ((ρ (Fin.last m)).2, ae.2) (ν (Fin.last (m + 1))) := by
        intro ρ ae ν
        rw [Matrix.piKronecker_apply, Fin.prod_univ_succ, Fin.prod_univ_castSucc]
        have h0 : (innerShiftEquiv (Fin d) (m + 1)).symm (ρ, ae) 0 = (ae.1, (ρ 0).1) := by
          simp
        have hl : (innerShiftEquiv (Fin d) (m + 1)).symm (ρ, ae) (Fin.last (m + 1)) =
            ((ρ (Fin.last m)).2, ae.2) := by
          rw [innerShiftEquiv_symm_last]; simp [Fin.last]
        have hmid : ∀ i : Fin m,
            (innerShiftEquiv (Fin d) (m + 1)).symm (ρ, ae) i.castSucc.succ =
              (innerShiftEquiv (Fin d) m ρ).1 i := fun i ↦
          innerShiftEquiv_symm_castSucc_succ m (ρ, ae) i
        have hlast : (Fin.last m).succ = Fin.last (m + 1) := Fin.succ_last m
        rw [h0, hlast, hl, Finset.prod_congr rfl fun i _ ↦ by rw [hmid i]]
        ring
      simp_rw [hprod, Equiv.apply_symm_apply, Fintype.sum_prod_type]
      have h0_app : ∀ (a : Fin d) (ρ : CellConfig (m + 1) d) (e : Fin d),
          (innerShiftEquiv (Fin d) (m + 1)).symm (ρ, (a, e)) 0 = (a, (ρ 0).1) :=
        fun _ _ _ ↦ by simp
      have hl_app : ∀ (a : Fin d) (ρ : CellConfig (m + 1) d) (e : Fin d),
          (innerShiftEquiv (Fin d) (m + 1)).symm (ρ, (a, e)) (Fin.last (m + 1)) =
            ((ρ (Fin.last m)).2, e) := fun a ρ e ↦ by
        rw [innerShiftEquiv_symm_last]; simp [Fin.last]
      have hm_app : ∀ (a : Fin d) (ρ : CellConfig (m + 1) d) (e : Fin d) (i : Fin m),
          (innerShiftEquiv (Fin d) (m + 1)).symm (ρ, (a, e)) i.castSucc.succ =
            (innerShiftEquiv (Fin d) m ρ).1 i := fun a ρ e i ↦
        innerShiftEquiv_symm_castSucc_succ m (ρ, (a, e)) i
      simp_rw [h0_app, hl_app, hm_app, Equiv.apply_symm_apply]
      have hb₁ : ((innerShiftEquiv (Fin d) m).symm (σ', (b₁, c₁)) 0).1 = b₁ := by
        rw [innerShiftEquiv_symm_zero]
      have hb₂ : ((innerShiftEquiv (Fin d) m).symm (τ', (b₂, c₂)) 0).1 = b₂ := by
        rw [innerShiftEquiv_symm_zero]
      have hc₁ : ((innerShiftEquiv (Fin d) m).symm (σ', (b₁, c₁)) (Fin.last m)).2 = c₁ := by
        rw [innerShiftEquiv_symm_last]
      have hc₂ : ((innerShiftEquiv (Fin d) m).symm (τ', (b₂, c₂)) (Fin.last m)).2 = c₂ := by
        rw [innerShiftEquiv_symm_last]
      simp_rw [hb₁, hb₂, hc₁, hc₂]
      have hre : ∀ a e : Fin d,
          bellPairState d (a, b₁) (a, b₂) * (∏ i : Fin m, bellPairState d (σ' i) (τ' i)) *
            bellPairState d (c₁, e) (c₂, e) =
          (∏ i : Fin m, bellPairState d (σ' i) (τ' i)) *
            bellPairState d (a, b₁) (a, b₂) * bellPairState d (c₁, e) (c₂, e) :=
        fun _ _ ↦ by ring
      simp_rw [hre, ← Finset.mul_sum]; rw [← Finset.sum_mul]
      have hL : (∑ a : Fin d, bellPairState d (a, b₁) (a, b₂)) =
          if b₁ = b₂ then (d : ℂ)⁻¹ else 0 := by
        simp only [bellPairState_eq_ite]
        by_cases hb : b₁ = b₂
        · subst hb; simp
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hb)]
          refine Finset.sum_eq_zero fun a _ ↦ ?_
          by_cases ha : a = b₁ <;> simp [ha, hb]
      have hR : (∑ e : Fin d, bellPairState d (c₁, e) (c₂, e)) =
          if c₁ = c₂ then (d : ℂ)⁻¹ else 0 := by
        simp only [bellPairState_eq_ite]
        by_cases hc : c₁ = c₂
        · subst hc; simp
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hc)]
          refine Finset.sum_eq_zero fun e _ ↦ ?_
          by_cases he : c₁ = e
          · subst he; simp [Ne.symm hc]
          · simp [he]
      have hL' : (∑ a : Fin d, (∏ i : Fin m, bellPairState d (σ' i) (τ' i)) *
          bellPairState d (a, b₁) (a, b₂)) =
          (∏ i : Fin m, bellPairState d (σ' i) (τ' i)) *
            (if b₁ = b₂ then (d : ℂ)⁻¹ else 0) := by
        rw [← Finset.mul_sum, hL]
      rw [hL', hR, Matrix.piKronecker_apply]
      by_cases hb : b₁ = b₂ <;> by_cases hc : c₁ = c₂
      · simp [hb, hc, sq]; ring
      · simp [hb, hc]
      · simp [hb, hc]
      · simp [hb, hc]

private lemma evenLayerMatrix_innerShift_apply {d : ℕ}
    (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (k : ℕ)
    (ρ₁ μ₁ : CellConfig k d) (bc ae qp pf : Fin d × Fin d) :
    evenLayerMatrix U (k + 2)
        ((innerShiftEquiv (Fin d) (k + 1)).symm ((innerShiftEquiv (Fin d) k).symm (ρ₁, bc), ae))
        ((innerShiftEquiv (Fin d) (k + 1)).symm
          ((innerShiftEquiv (Fin d) k).symm (μ₁, qp), pf)) =
      U (ae.1, bc.1) (pf.1, qp.1) * (evenLayerMatrix U k ρ₁ μ₁) *
        U (bc.2, ae.2) (qp.2, pf.2) := by
  rw [evenLayerMatrix_apply, evenLayerMatrix_apply, Fin.prod_univ_succ, Fin.prod_univ_castSucc]
  have h0 (φ : CellConfig k d) (x y : Fin d × Fin d) :
      (innerShiftEquiv (Fin d) (k + 1)).symm ((innerShiftEquiv (Fin d) k).symm (φ, x), y) 0 =
        (y.1, x.1) := by
    simp
  have hl (φ : CellConfig k d) (x y : Fin d × Fin d) :
      (innerShiftEquiv (Fin d) (k + 1)).symm
          ((innerShiftEquiv (Fin d) k).symm (φ, x), y) (Fin.last (k + 1)) = (x.2, y.2) := by
    ext <;> simp
  have hm (φ : CellConfig k d) (x y : Fin d × Fin d) (i : Fin k) :
      (innerShiftEquiv (Fin d) (k + 1)).symm
          ((innerShiftEquiv (Fin d) k).symm (φ, x), y) i.castSucc.succ = φ i := by
    rw [innerShiftEquiv_symm_castSucc_succ, Equiv.apply_symm_apply]
  have hlast : (Fin.last k).succ = Fin.last (k + 1) := Fin.succ_last k
  rw [h0, h0, hlast, hl, hl, Finset.prod_congr rfl fun i _ ↦ by rw [hm ρ₁ bc ae i, hm μ₁ qp pf i]]
  ring

private lemma traceOuter_evenLayer_conj {d : ℕ}
    {U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ} (hU : IsDualUnitary U) (k : ℕ)
    (Y : Matrix (CellConfig (k + 1) d) (CellConfig (k + 1) d) ℂ) :
    traceOuter (k + 1)
      (evenLayerMatrix U (k + 2) *
        (Y ⊗ₖ (((d : ℝ) ^ 2)⁻¹ • (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ))).submatrix
          (innerShiftEquiv (Fin d) (k + 1)) (innerShiftEquiv (Fin d) (k + 1)) *
        (evenLayerMatrix U (k + 2))ᴴ) =
    (halfPyramidStep U k Y ⊗ₖ
      (((d : ℝ) ^ 2)⁻¹ • (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ))).submatrix
      (innerShiftEquiv (Fin d) k) (innerShiftEquiv (Fin d) k) := by
  let splitMid : (CellConfig k d × (Fin d × Fin d)) × (Fin d × Fin d) ≃ CellConfig (k + 2) d :=
    (Equiv.prodCongr (innerShiftEquiv (Fin d) k).symm (Equiv.refl _)).trans
      (innerShiftEquiv (Fin d) (k + 1)).symm
  have hsplitMid : ∀ (φ : CellConfig k d) (x y : Fin d × Fin d),
      splitMid ((φ, x), y) =
        (innerShiftEquiv (Fin d) (k + 1)).symm ((innerShiftEquiv (Fin d) k).symm (φ, x), y) :=
    fun _ _ _ ↦ rfl
  have hinv : ∀ p, (innerShiftEquiv (Fin d) (k + 1)) (splitMid p) =
      ((innerShiftEquiv (Fin d) k).symm p.1, p.2) := fun p ↦
    (innerShiftEquiv (Fin d) (k + 1)).apply_symm_apply _
  let c : ℂ := (((d : ℝ) ^ 2)⁻¹ : ℂ)
  have hduL (b₁ b₂ q₀ q₀' : Fin d) :
      (∑ a : Fin d, ∑ p₀ : Fin d, U (a, b₁) (p₀, q₀) * star (U (a, b₂) (p₀, q₀'))) =
        bulletVec d (b₁, b₂) * bulletVec d (q₀, q₀') := by
    rw [← hU.sum_foldedGate_left_bulletVec (b₁, b₂) (q₀, q₀'), Finset.sum_comm]
    simp [Fintype.sum_prod_type]
  have hduR (c₁ c₂ p₁ p₁' : Fin d) :
      (∑ e : Fin d, ∑ q₁ : Fin d, U (c₁, e) (p₁, q₁) * star (U (c₂, e) (p₁', q₁))) =
        bulletVec d (c₁, c₂) * bulletVec d (p₁, p₁') := by
    rw [← hU.sum_foldedGate_right_bulletVec (c₁, c₂) (p₁, p₁'), Finset.sum_comm]
    simp [Fintype.sum_prod_type]
  ext σ τ
  obtain ⟨⟨σ', b₁, c₁⟩, hσ⟩ := (innerShiftEquiv (Fin d) k).symm.surjective σ
  obtain ⟨⟨τ', b₂, c₂⟩, hτ⟩ := (innerShiftEquiv (Fin d) k).symm.surjective τ
  rw [← hσ, ← hτ]
  have hrow (ae : Fin d × Fin d) :
      ((evenLayerMatrix U (k + 2) *
        (Y ⊗ₖ (c • (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ))).submatrix
          (innerShiftEquiv (Fin d) (k + 1)) (innerShiftEquiv (Fin d) (k + 1)) *
        (evenLayerMatrix U (k + 2))ᴴ)
        (splitMid ((σ', (b₁, c₁)), ae)) (splitMid ((τ', (b₂, c₂)), ae))) =
      c * ∑ μ₁ : CellConfig k d, ∑ ν₁ : CellConfig k d, ∑ qp₁ : Fin d × Fin d,
        ∑ qp₂ : Fin d × Fin d,
          evenLayerMatrix U k σ' μ₁ *
            Y ((innerShiftEquiv (Fin d) k).symm (μ₁, qp₁))
              ((innerShiftEquiv (Fin d) k).symm (ν₁, qp₂)) *
            star (evenLayerMatrix U k τ' ν₁) *
            (∑ p₀ : Fin d, U (ae.1, b₁) (p₀, qp₁.1) * star (U (ae.1, b₂) (p₀, qp₂.1))) *
            (∑ q₁ : Fin d, U (c₁, ae.2) (qp₁.2, q₁) * star (U (c₂, ae.2) (qp₂.2, q₁))) := by
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.conjTranspose_apply,
      Matrix.kroneckerMap_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    rw [← splitMid.sum_comp]; simp_rw [← splitMid.sum_comp, hinv]
    rw [Fintype.sum_prod_type (α₁ := CellConfig k d × (Fin d × Fin d)) (α₂ := Fin d × Fin d)]
    simp_rw [Fintype.sum_prod_type (α₁ := CellConfig k d × (Fin d × Fin d)) (α₂ := Fin d × Fin d),
      Finset.sum_mul, Finset.mul_sum]
    have hcol (p₁ q₁ : CellConfig k d × (Fin d × Fin d)) (pf' pf : Fin d × Fin d) :
        evenLayerMatrix U (k + 2) (splitMid ((σ', (b₁, c₁)), ae)) (splitMid (p₁, pf')) *
          (Y ((innerShiftEquiv (Fin d) k).symm p₁) ((innerShiftEquiv (Fin d) k).symm q₁) *
            (c * if pf' = pf then 1 else 0)) *
          star (evenLayerMatrix U (k + 2) (splitMid ((τ', (b₂, c₂)), ae)) (splitMid (q₁, pf))) =
        if pf' = pf then
          c * (evenLayerMatrix U (k + 2) (splitMid ((σ', (b₁, c₁)), ae)) (splitMid (p₁, pf)) *
            Y ((innerShiftEquiv (Fin d) k).symm p₁) ((innerShiftEquiv (Fin d) k).symm q₁) *
            star (evenLayerMatrix U (k + 2) (splitMid ((τ', (b₂, c₂)), ae)) (splitMid (q₁, pf))))
        else 0 := by by_cases h : pf' = pf <;> simp [h]; ring
    simp_rw [hcol _ _ _ _]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext p₁; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext q₁; rw [Finset.sum_comm]
    rw [Fintype.sum_prod_type (α₁ := CellConfig k d) (α₂ := Fin d × Fin d)]
    refine Finset.sum_congr rfl fun μ₁ _ ↦ ?_
    rw [Finset.sum_comm, Fintype.sum_prod_type (α₁ := CellConfig k d) (α₂ := Fin d × Fin d)]
    refine Finset.sum_congr rfl fun ν₁ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun qp₁ _ ↦ Finset.sum_congr rfl fun qp₂ _ ↦ ?_
    simp_rw [hsplitMid, evenLayerMatrix_innerShift_apply, star_mul']
    rw [Fintype.sum_prod_type (α₁ := Fin d) (α₂ := Fin d), Finset.sum_comm]
    simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun p₀ _ ↦ Finset.sum_congr rfl fun q₁ _ ↦ by ring
  simp only [Matrix.submatrix_apply, Equiv.apply_symm_apply, traceOuter_def,
    Matrix.partialTraceRight_apply, Matrix.kroneckerMap_apply, Matrix.smul_apply, Matrix.one_apply,
    RCLike.real_smul_eq_coe_mul]
  change (∑ ae : Fin d × Fin d, _) = _
  have hrow' (ae : Fin d × Fin d) :
      ((evenLayerMatrix U (k + 2) *
        (Y ⊗ₖ (((d : ℝ) ^ 2)⁻¹ • (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ))).submatrix
          (innerShiftEquiv (Fin d) (k + 1)) (innerShiftEquiv (Fin d) (k + 1)) *
        (evenLayerMatrix U (k + 2))ᴴ)
        ((innerShiftEquiv (Fin d) (k + 1)).symm ((innerShiftEquiv (Fin d) k).symm (σ', b₁, c₁), ae))
        ((innerShiftEquiv (Fin d) (k + 1)).symm
          ((innerShiftEquiv (Fin d) k).symm (τ', b₂, c₂), ae))) =
      c * ∑ μ₁ : CellConfig k d, ∑ ν₁ : CellConfig k d, ∑ qp₁ : Fin d × Fin d,
        ∑ qp₂ : Fin d × Fin d,
          evenLayerMatrix U k σ' μ₁ *
            Y ((innerShiftEquiv (Fin d) k).symm (μ₁, qp₁))
              ((innerShiftEquiv (Fin d) k).symm (ν₁, qp₂)) *
            star (evenLayerMatrix U k τ' ν₁) *
            (∑ p₀ : Fin d, U (ae.1, b₁) (p₀, qp₁.1) * star (U (ae.1, b₂) (p₀, qp₂.1))) *
            (∑ q₁ : Fin d, U (c₁, ae.2) (qp₁.2, q₁) * star (U (c₂, ae.2) (qp₂.2, q₁))) := by
    have hsm : (((d : ℝ) ^ 2)⁻¹ • (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)) = c • 1 := by
      ext p q; simp [c, RCLike.real_smul_eq_coe_mul]
    rw [hsm]; exact hrow ae
  simp_rw [hrow', ← Finset.mul_sum]
  rw [Fintype.sum_prod_type]
  have hsum_ae :
      (∑ a : Fin d, ∑ e : Fin d, ∑ μ₁ : CellConfig k d, ∑ ν₁ : CellConfig k d,
        ∑ qp₁ : Fin d × Fin d, ∑ qp₂ : Fin d × Fin d,
          evenLayerMatrix U k σ' μ₁ *
            Y ((innerShiftEquiv (Fin d) k).symm (μ₁, qp₁))
              ((innerShiftEquiv (Fin d) k).symm (ν₁, qp₂)) *
            star (evenLayerMatrix U k τ' ν₁) *
            (∑ p₀ : Fin d, U (a, b₁) (p₀, qp₁.1) * star (U (a, b₂) (p₀, qp₂.1))) *
            (∑ q₁ : Fin d, U (c₁, e) (qp₁.2, q₁) * star (U (c₂, e) (qp₂.2, q₁)))) =
      ∑ μ₁ : CellConfig k d, ∑ ν₁ : CellConfig k d, ∑ qp₁ : Fin d × Fin d,
        ∑ qp₂ : Fin d × Fin d,
          evenLayerMatrix U k σ' μ₁ *
            Y ((innerShiftEquiv (Fin d) k).symm (μ₁, qp₁))
              ((innerShiftEquiv (Fin d) k).symm (ν₁, qp₂)) *
            star (evenLayerMatrix U k τ' ν₁) *
            (bulletVec d (b₁, b₂) * bulletVec d (qp₁.1, qp₂.1)) *
            (bulletVec d (c₁, c₂) * bulletVec d (qp₁.2, qp₂.2)) := by
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext e; rw [Finset.sum_comm]
      arg 2; ext μ₁; rw [Finset.sum_comm]
      arg 2; ext ν₁; rw [Finset.sum_comm]
      arg 2; ext qp₁; rw [Finset.sum_comm]
    rw [Finset.sum_comm]; conv_lhs => arg 2; ext μ₁; rw [Finset.sum_comm]
    conv_lhs => arg 2; ext μ₁; arg 2; ext ν₁; rw [Finset.sum_comm]
    conv_lhs => arg 2; ext μ₁; arg 2; ext ν₁; arg 2; ext qp₁; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ₁ _ ↦ Finset.sum_congr rfl fun ν₁ _ ↦
      Finset.sum_congr rfl fun qp₁ _ ↦ Finset.sum_congr rfl fun qp₂ _ ↦ ?_
    simp_rw [← Finset.sum_mul, ← Finset.mul_sum, hduL, hduR]
  rw [hsum_ae]
  by_cases hbc : (b₁, c₁) = (b₂, c₂)
  · rcases Prod.mk.inj hbc with ⟨rfl, rfl⟩
    simp only [↓reduceIte, mul_one, bulletVec_apply]
    rw [mul_comm]; refine congrArg₂ (· * ·) ?_ (by simp [c])
    simp only [halfPyramidStep_def, traceOuter_def, Matrix.mul_apply,
      Matrix.partialTraceRight_apply, Matrix.submatrix_apply, Matrix.conjTranspose_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ν₁ _ ↦ ?_
    simp only [Finset.sum_mul]
    refine Finset.sum_congr rfl fun μ₁ _ ↦ ?_
    have hqp :
        (∑ qp₁ : Fin d × Fin d, ∑ qp₂ : Fin d × Fin d,
          evenLayerMatrix U k σ' μ₁ *
            Y ((innerShiftEquiv (Fin d) k).symm (μ₁, qp₁))
              ((innerShiftEquiv (Fin d) k).symm (ν₁, qp₂)) *
            star (evenLayerMatrix U k τ' ν₁) *
            (1 * if qp₁.1 = qp₂.1 then 1 else 0) *
            (1 * if qp₁.2 = qp₂.2 then 1 else 0)) =
        ∑ qp₁ : Fin d × Fin d,
          evenLayerMatrix U k σ' μ₁ *
            Y ((innerShiftEquiv (Fin d) k).symm (μ₁, qp₁))
              ((innerShiftEquiv (Fin d) k).symm (ν₁, qp₁)) *
            star (evenLayerMatrix U k τ' ν₁) := by
      refine Finset.sum_congr rfl fun qp₁ _ ↦ ?_
      rw [Finset.sum_eq_single qp₁ (fun qp₂ _ hne ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)]
      · simp
      · rcases qp₁ with ⟨a₁, a₂⟩; rcases qp₂ with ⟨d₁, d₂⟩
        by_cases h1 : a₁ = d₁
        · have h2 : a₂ ≠ d₂ := fun h2 ↦ hne (Prod.ext h1 h2).symm
          simp [h2]
        · simp [h1]
    rw [hqp, ← Finset.sum_mul, ← Finset.mul_sum]
  · simp only [hbc, ↓reduceIte, mul_zero, bulletVec_apply]
    have h0 : (∑ μ₁ : CellConfig k d, ∑ ν₁ : CellConfig k d, ∑ qp₁ : Fin d × Fin d,
        ∑ qp₂ : Fin d × Fin d,
          evenLayerMatrix U k σ' μ₁ *
            Y ((innerShiftEquiv (Fin d) k).symm (μ₁, qp₁))
              ((innerShiftEquiv (Fin d) k).symm (ν₁, qp₂)) *
            star (evenLayerMatrix U k τ' ν₁) *
            ((if b₁ = b₂ then 1 else 0) * (if qp₁.1 = qp₂.1 then 1 else 0)) *
            ((if c₁ = c₂ then 1 else 0) * (if qp₁.2 = qp₂.2 then 1 else 0))) = 0 := by
      refine Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
        Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ ?_
      by_cases hb : b₁ = b₂
      · have hc : c₁ ≠ c₂ := fun hc ↦ hbc (Prod.ext hb hc)
        simp [hc]
      · simp [hb]
    rw [h0, mul_zero]

/-- Exact dual-unitary peeling of `pyramidIter U n r` into `triangleUnitary` conjugating
`coreState`. -/
theorem pyramidIter_eq_triangleUnitary_conj {d : ℕ} (hd : 1 ≤ d)
    {U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ} (hU : IsDualUnitary U) :
    ∀ (r n : ℕ), pyramidIter U n r =
      triangleUnitary U n r * coreState d n r * (triangleUnitary U n r)ᴴ
  | 0, n => by simp [pyramidIter_zero]
  | r + 1, 0 => by
      simp only [pyramidIter_succ, triangleUnitary, Matrix.conjTranspose_one, Matrix.mul_one,
        halfPyramidStep_def, evenLayerMatrix_def]
      have hone : (Matrix.piKronecker fun _ : Fin 0 ↦ U) = 1 := by
        ext σ τ; rw [Subsingleton.elim σ τ]; simp [Matrix.piKronecker_apply]
      rw [hone, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]
      have ih := pyramidIter_eq_triangleUnitary_conj hd hU r 1
      have hWW : (triangleUnitary U 1 r)ᴴ * triangleUnitary U 1 r = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using
          Matrix.mem_unitaryGroup_iff'.mp (triangleUnitary_mem_unitaryGroup hU.mem_unitaryGroup 1 r)
      have hcore_tr : ∀ m s : ℕ, (coreState d m s).trace = 1 := by
        intro m s; induction s generalizing m with
        | zero =>
          rw [coreState_zero_right, Matrix.trace_piKronecker]
          exact Finset.prod_eq_one fun _ _ ↦ (isDensityMatrix_bellPairState hd).trace
        | succ s ihs =>
          cases m with
          | zero => simp [coreState, Matrix.trace, Matrix.diag_apply]
          | succ m' =>
            have hteq : (coreState d (m' + 1) (s + 1)).trace =
                ((coreState d m' s) ⊗ₖ
                  (((d : ℝ) ^ 2)⁻¹ • (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ))).trace := by
              let f : (CellConfig m' d × (Fin d × Fin d)) → ℂ := fun p ↦
                ((coreState d m' s) ⊗ₖ
                  (((d : ℝ) ^ 2)⁻¹ • (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ))) p p
              change ∑ x, f (innerShiftEquiv (Fin d) m' x) = ∑ x, f x
              exact (innerShiftEquiv (Fin d) m').sum_comp f
            rw [hteq, Matrix.trace_kronecker, ihs m', one_mul, Matrix.trace_smul,
              Matrix.trace_one, Fintype.card_prod, Fintype.card_fin, RCLike.real_smul_eq_coe_mul]
            have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            push_cast; rw [sq]; field_simp [hd_ne]
      have htr : (pyramidIter U 1 r).trace = 1 := by
        rw [ih, Matrix.trace_conj_of_conjTranspose_mul_self hWW, hcore_tr 1 r]
      ext σ τ; rw [Subsingleton.elim σ default, Subsingleton.elim τ default]
      simp only [coreState, Matrix.one_mul, Matrix.one_apply_eq]
      simp only [traceOuter_def, Matrix.partialTraceRight_apply, Matrix.submatrix_apply]
      rw [← htr, Matrix.trace, Fintype.sum_prod_type]
      change ∑ a : Fin d, ∑ b : Fin d,
          pyramidIter U 1 r ((innerShiftEquiv (Fin d) 0).symm (default, (a, b)))
            ((innerShiftEquiv (Fin d) 0).symm (default, (a, b))) =
        ∑ σ₀ : CellConfig 1 d, pyramidIter U 1 r σ₀ σ₀
      have hsub : ∀ a b : Fin d,
          (innerShiftEquiv (Fin d) 0).symm (default, (a, b)) = fun _ ↦ (a, b) := fun a b ↦ by
        funext i; rw [Fin.eq_zero i]; ext <;> simp
      simp_rw [hsub]
      rw [← Fintype.sum_prod_type (α₁ := Fin d) (α₂ := Fin d)
          (f := fun p : Fin d × Fin d ↦ pyramidIter U 1 r (fun _ ↦ p) (fun _ ↦ p)),
        ← (Equiv.funUnique (Fin 1) (Fin d × Fin d)).symm.sum_comp]
      rfl
  | r + 1, k + 1 => by
      cases r with
      | zero =>
        simp only [pyramidIter_succ, pyramidIter_zero, halfPyramidStep_def,
          traceOuter_coreState_zero hd (k + 1), triangleUnitary_succ, triangleUnitary_zero_right,
          Matrix.one_kronecker_one]
        have hsub1 : ((1 : Matrix (CellConfig k d × (Fin d × Fin d)) _ ℂ).submatrix
            (innerShiftEquiv (Fin d) k) (innerShiftEquiv (Fin d) k)) = 1 := by
          ext i j; simp only [Matrix.submatrix_apply, Matrix.one_apply, Equiv.apply_eq_iff_eq]
        rw [hsub1, Matrix.mul_one]
      | succ r' =>
        rw [pyramidIter_succ, pyramidIter_eq_triangleUnitary_conj hd hU (r' + 1) (k + 2)]
        simp only [triangleUnitary_succ, coreState_succ]
        set W := triangleUnitary U (k + 1) r'
        set C := coreState d (k + 1) r'
        set M₂ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ := ((d : ℝ) ^ 2)⁻¹ • 1
        have hsub_ct : ∀ {n : ℕ} (A : Matrix (CellConfig n d) (CellConfig n d) ℂ),
            ((A ⊗ₖ (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)).submatrix
              (innerShiftEquiv (Fin d) n) (innerShiftEquiv (Fin d) n))ᴴ =
            ((Aᴴ) ⊗ₖ (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)).submatrix
              (innerShiftEquiv (Fin d) n) (innerShiftEquiv (Fin d) n) := by
          intro n A; ext p q
          simp only [Matrix.conjTranspose_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
            Matrix.one_apply, mul_ite, mul_one, mul_zero, eq_comm]
          split_ifs <;> simp
        have hinner :
            (W ⊗ₖ (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)).submatrix
              (innerShiftEquiv (Fin d) (k + 1)) (innerShiftEquiv (Fin d) (k + 1)) *
            (C ⊗ₖ M₂).submatrix
              (innerShiftEquiv (Fin d) (k + 1)) (innerShiftEquiv (Fin d) (k + 1)) *
            ((W ⊗ₖ (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)).submatrix
              (innerShiftEquiv (Fin d) (k + 1)) (innerShiftEquiv (Fin d) (k + 1)))ᴴ =
            ((W * C * Wᴴ) ⊗ₖ M₂).submatrix
              (innerShiftEquiv (Fin d) (k + 1)) (innerShiftEquiv (Fin d) (k + 1)) := by
          rw [hsub_ct W,
            Matrix.submatrix_mul_equiv (M := W ⊗ₖ 1) (e₂ := innerShiftEquiv (Fin d) (k + 1)),
            Matrix.submatrix_mul_equiv (M := (W ⊗ₖ 1) * (C ⊗ₖ M₂))
              (e₂ := innerShiftEquiv (Fin d) (k + 1)),
            ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
        have hassoc :
            evenLayerMatrix U (k + 2) *
              (W ⊗ₖ (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)).submatrix
                (innerShiftEquiv (Fin d) (k + 1)) (innerShiftEquiv (Fin d) (k + 1)) *
              (C ⊗ₖ M₂).submatrix
                (innerShiftEquiv (Fin d) (k + 1)) (innerShiftEquiv (Fin d) (k + 1)) *
              (evenLayerMatrix U (k + 2) *
                (W ⊗ₖ (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)).submatrix
                  (innerShiftEquiv (Fin d) (k + 1)) (innerShiftEquiv (Fin d) (k + 1)))ᴴ =
            evenLayerMatrix U (k + 2) *
              ((W * C * Wᴴ) ⊗ₖ M₂).submatrix
                (innerShiftEquiv (Fin d) (k + 1)) (innerShiftEquiv (Fin d) (k + 1)) *
              (evenLayerMatrix U (k + 2))ᴴ := by
          rw [Matrix.conjTranspose_mul, ← hinner]; simp only [Matrix.mul_assoc]
        have ih1 := pyramidIter_eq_triangleUnitary_conj hd hU r' (k + 1)
        have ih2 : halfPyramidStep U k (pyramidIter U (k + 1) r') =
            triangleUnitary U k (r' + 1) * coreState d k (r' + 1) *
              (triangleUnitary U k (r' + 1))ᴴ := by
          rw [← pyramidIter_succ]
          exact pyramidIter_eq_triangleUnitary_conj hd hU (r' + 1) k
        rw [halfPyramidStep_def, hassoc, traceOuter_evenLayer_conj hU k (W * C * Wᴴ), ← ih1, ih2]
        set W' := triangleUnitary U k (r' + 1)
        set C' := coreState d k (r' + 1)
        rw [Matrix.conjTranspose_mul, hsub_ct W']
        have hinner' : ((W' * C' * W'ᴴ) ⊗ₖ M₂).submatrix
            (innerShiftEquiv (Fin d) k) (innerShiftEquiv (Fin d) k) =
            (W' ⊗ₖ (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)).submatrix
              (innerShiftEquiv (Fin d) k) (innerShiftEquiv (Fin d) k) *
            (C' ⊗ₖ M₂).submatrix
              (innerShiftEquiv (Fin d) k) (innerShiftEquiv (Fin d) k) *
            ((W'ᴴ) ⊗ₖ (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)).submatrix
              (innerShiftEquiv (Fin d) k) (innerShiftEquiv (Fin d) k) := by
          rw [Matrix.submatrix_mul_equiv (M := W' ⊗ₖ 1) (e₂ := innerShiftEquiv (Fin d) k),
            Matrix.submatrix_mul_equiv (M := (W' ⊗ₖ 1) * (C' ⊗ₖ M₂))
              (e₂ := innerShiftEquiv (Fin d) k),
            ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
        rw [hinner']; simp only [Matrix.mul_assoc]

/-! #### 1.3 Single-Interval Canonical Form, Exact Entropy, and Thermalization -/

/-- Canonical single-interval tensor-product reference state with `min (4 * t) (2 * n)` single-qudit
maximally mixed factors and `n - min (2 * t) n` pure Bell-pair states (Eq. (8)). -/
noncomputable def singleIntervalModelState (d n t : ℕ) :
    Matrix ((Fin (min (4 * t) (2 * n)) → Fin d) × (Fin (n - min (2 * t) n) → Fin d × Fin d))
      ((Fin (min (4 * t) (2 * n)) → Fin d) × (Fin (n - min (2 * t) n) → Fin d × Fin d)) ℂ :=
  (Matrix.piKronecker fun _ : Fin (min (4 * t) (2 * n)) ↦
      (d : ℝ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℂ)) ⊗ₖ
    (Matrix.piKronecker fun _ : Fin (n - min (2 * t) n) ↦ bellPairState d)
theorem singleIntervalModelState_def (d n t : ℕ) :
    singleIntervalModelState d n t =
      (Matrix.piKronecker fun _ : Fin (min (4 * t) (2 * n)) ↦
          (d : ℝ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℂ)) ⊗ₖ
        (Matrix.piKronecker fun _ : Fin (n - min (2 * t) n) ↦ bellPairState d) := by rfl

private def coreModelEquiv (d : ℕ) :
    ∀ (n r : ℕ),
      ((Fin (min (2 * r) (2 * n)) → Fin d) × (Fin (n - min r n) → Fin d × Fin d)) ≃
        CellConfig n d
  | n, 0 =>
      { toFun := fun p ↦ p.2
        invFun := fun σ ↦ (Fin.elim0, σ)
        left_inv := fun ⟨p₁, _⟩ ↦ Prod.ext (funext fun i ↦ Fin.elim0 i) rfl
        right_inv := fun _ ↦ rfl }
  | 0, _ + 1 =>
      { toFun := fun _ ↦ Fin.elim0
        invFun := fun _ ↦ (Fin.elim0, Fin.elim0)
        left_inv := fun ⟨p₁, p₂⟩ ↦ Prod.ext (funext fun i ↦ Fin.elim0 i)
          (funext fun j ↦ Fin.elim0 j)
        right_inv := fun σ ↦ funext fun i ↦ Fin.elim0 i }
  | m + 1, r + 1 =>
      let h1 : min (2 * (r + 1)) (2 * (m + 1)) = min (2 * r) (2 * m) + 2 := by omega
      let h2 : (m + 1) - min (r + 1) (m + 1) = m - min r m := by omega
      let split2 : (Fin (min (2 * (r + 1)) (2 * (m + 1))) → Fin d) ≃
          (Fin (min (2 * r) (2 * m)) → Fin d) × (Fin d × Fin d) :=
        (Equiv.arrowCongr (finCongr h1) (Equiv.refl _)).trans
          ((Fin.appendEquiv (min (2 * r) (2 * m)) 2).symm.trans
            (Equiv.prodCongr (Equiv.refl _) (finTwoArrowEquiv (Fin d))))
      (Equiv.prodCongr split2 (Equiv.arrowCongr (finCongr h2) (Equiv.refl _))).trans
        (((Equiv.prodAssoc _ _ _).trans
          (Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _))).trans
          ((Equiv.prodAssoc _ _ _).symm.trans
            ((Equiv.prodCongr (coreModelEquiv d m r) (Equiv.refl _)).trans
              (innerShiftEquiv (Fin d) m).symm)))

private lemma coreState_submatrix_coreModelEquiv (d : ℕ) :
    ∀ (n r : ℕ),
      (coreState d n r).submatrix (coreModelEquiv d n r) (coreModelEquiv d n r) =
      (Matrix.piKronecker fun _ : Fin (min (2 * r) (2 * n)) ↦
          (d : ℝ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℂ)) ⊗ₖ
        (Matrix.piKronecker fun _ : Fin (n - min r n) ↦ bellPairState d)
  | n, 0 => by
      ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
      have hpq : p₁ = q₁ := funext fun i ↦ Fin.elim0 i
      subst hpq
      simp only [coreState, coreModelEquiv, Matrix.submatrix_apply,
        Matrix.kroneckerMap_apply, Matrix.piKronecker_apply]
      have : (∏ i : Fin (min (2 * 0) (2 * n)),
          ((d : ℝ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℂ)) (p₁ i) (p₁ i)) = 1 :=
        Finset.prod_eq_one fun i _ ↦ Fin.elim0 ⟨i.1, by omega⟩
      rw [this, one_mul]; rfl
  | 0, _ + 1 => by
      ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
      have h1 : p₁ = q₁ := funext fun i ↦ Fin.elim0 i
      have h2 : p₂ = q₂ := funext fun i ↦ Fin.elim0 i
      subst h1 h2
      simp only [coreState, coreModelEquiv, Matrix.submatrix_apply,
        Matrix.one_apply_eq, Matrix.kroneckerMap_apply, Matrix.piKronecker_apply]
      have ha : (∏ i : Fin (min _ (2 * 0)),
          ((d : ℝ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℂ)) (p₁ i) (p₁ i)) = 1 :=
        Finset.prod_eq_one fun i _ ↦ Fin.elim0 ⟨i.1, by omega⟩
      have hb : (∏ i : Fin (0 - min _ 0), bellPairState d (p₂ i) (p₂ i)) = 1 :=
        Finset.prod_eq_one fun i _ ↦ Fin.elim0 ⟨i.1, by omega⟩
      rw [ha, hb, one_mul]
  | m + 1, r + 1 => by
      have h1 : min (2 * (r + 1)) (2 * (m + 1)) = min (2 * r) (2 * m) + 2 := by omega
      have h2 : (m + 1) - min (r + 1) (m + 1) = m - min r m := by omega
      let split2 : (Fin (min (2 * (r + 1)) (2 * (m + 1))) → Fin d) ≃
          (Fin (min (2 * r) (2 * m)) → Fin d) × (Fin d × Fin d) :=
        (Equiv.arrowCongr (finCongr h1) (Equiv.refl _)).trans
          ((Fin.appendEquiv (min (2 * r) (2 * m)) 2).symm.trans
            (Equiv.prodCongr (Equiv.refl _) (finTwoArrowEquiv (Fin d))))
      ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
      set pA := (split2 p₁).1
      set pB := (split2 p₁).2
      set qA := (split2 q₁).1
      set qB := (split2 q₁).2
      set p₂' := Equiv.arrowCongr (finCongr h2) (Equiv.refl _) p₂
      set q₂' := Equiv.arrowCongr (finCongr h2) (Equiv.refl _) q₂
      have ih := congr_fun (congr_fun (coreState_submatrix_coreModelEquiv d m r) (pA, p₂'))
        (qA, q₂')
      simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply] at ih
      have hbell : (Matrix.piKronecker fun _ : Fin (m - min r m) ↦ bellPairState d) p₂' q₂' =
          (Matrix.piKronecker fun _ : Fin ((m + 1) - min (r + 1) (m + 1)) ↦ bellPairState d)
            p₂ q₂ := by
        simp only [Matrix.piKronecker_apply, p₂', q₂', Equiv.arrowCongr_apply, Function.comp_apply,
          Equiv.refl_apply]
        exact (finCongr h2).symm.prod_comp fun x ↦ bellPairState d (p₂ x) (q₂ x)
      rw [piKronecker_inv_smul_one] at ih ⊢
      simp only [Matrix.smul_apply, Matrix.one_apply, RCLike.real_smul_eq_coe_mul] at ih ⊢
      have hsub : coreModelEquiv d (m + 1) (r + 1) (p₁, p₂) =
          (innerShiftEquiv (Fin d) m).symm (coreModelEquiv d m r (pA, p₂'), pB) := rfl
      have hsubq : coreModelEquiv d (m + 1) (r + 1) (q₁, q₂) =
          (innerShiftEquiv (Fin d) m).symm (coreModelEquiv d m r (qA, q₂'), qB) := rfl
      simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
      rw [hsub, hsubq, coreState, Matrix.submatrix_apply, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply, Matrix.kroneckerMap_apply]
      simp only [Matrix.smul_apply, Matrix.one_apply, RCLike.real_smul_eq_coe_mul]
      rw [ih, hbell]
      by_cases hpq : p₁ = q₁
      · have hpA : pA = qA := by simp [pA, qA, hpq]
        have hpB : pB = qB := by simp [pB, qB, hpq]
        simp only [hpq, ↓reduceIte, hpA, hpB, mul_one, h1, pow_add]
        push_cast; simp only [mul_inv]; ring
      · have hnot : ¬ (pA = qA ∧ pB = qB) := fun ⟨hA, hB⟩ ↦
          hpq (split2.injective (Prod.ext hA hB))
        have hrhs : (if p₁ = q₁ then (1 : ℂ) else 0) = 0 :=
          ite_eq_right_iff.mpr fun h ↦ absurd h hpq
        rw [hrhs, mul_zero, zero_mul]
        by_cases hA : pA = qA
        · have hB : pB ≠ qB := fun hB ↦ hnot ⟨hA, hB⟩
          simp [hB]
        · simp [hA]

/-- **Single-interval dual-unitary lightcone reduction (Eq. (8))**: for `d ≥ 1`, any dual-unitary
gate `U`, and `n + 2 * t ≤ L`, `intervalReducedDensity U L a n t` is unitarily equivalent to the
tensor product of `min (4 * t) (2 * n)` single-qudit maximally mixed states and
`n - min (2 * t) n` pure Bell-pair states. -/
theorem exists_unitary_conj_intervalReducedDensity {d : ℕ} (hd : 1 ≤ d)
    {U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ} (hU : IsDualUnitary U)
    (L : ℕ) [NeZero L] (a n t : ℕ) (hL : n + 2 * t ≤ L) :
    ∃ (e : ((Fin (min (4 * t) (2 * n)) → Fin d) ×
          (Fin (n - min (2 * t) n) → Fin d × Fin d)) ≃
        (intervalCells L a n → Fin d × Fin d))
      (W : Matrix (intervalCells L a n → Fin d × Fin d)
        (intervalCells L a n → Fin d × Fin d) ℂ),
      W ∈ Matrix.unitaryGroup (intervalCells L a n → Fin d × Fin d) ℂ ∧
        W * intervalReducedDensity U L a n t * Wᴴ =
          (singleIntervalModelState d n t).submatrix e.symm e.symm := by
  let ea := Equiv.arrowCongr (intervalFinEquiv (L := L) a (by omega : n ≤ L))
    (Equiv.refl (Fin d × Fin d))
  let hmin : min (4 * t) (2 * n) = min (2 * (2 * t)) (2 * n) := by omega
  let em : ((Fin (min (4 * t) (2 * n)) → Fin d) ×
        (Fin (n - min (2 * t) n) → Fin d × Fin d)) ≃
      (intervalCells L a n → Fin d × Fin d) :=
    (Equiv.prodCongr (Equiv.arrowCongr (finCongr hmin) (Equiv.refl _)) (Equiv.refl _)).trans
      ((coreModelEquiv d n (2 * t)).trans ea)
  have h1 := intervalReducedDensity_eq_pyramidIter hd hU.mem_unitaryGroup a n t hL
  rw [pyramidIter_eq_triangleUnitary_conj hd hU (2 * t) n] at h1
  let V := (triangleUnitary U n (2 * t))ᴴ.submatrix ea.symm ea.symm
  have hTT : (triangleUnitary U n (2 * t))ᴴ * triangleUnitary U n (2 * t) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.mp
        (triangleUnitary_mem_unitaryGroup hU.mem_unitaryGroup n (2 * t))
  have hV_mem : V ∈ Matrix.unitaryGroup (intervalCells L a n → Fin d × Fin d) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    have hct : Vᴴ = (triangleUnitary U n (2 * t)).submatrix ea.symm ea.symm := by ext; simp [V]
    rw [hct, Matrix.submatrix_mul_equiv (M := (triangleUnitary U n (2 * t))ᴴ), hTT]
    ext; simp [Matrix.one_apply]
  refine ⟨em, V, hV_mem, ?_⟩
  have hrho : intervalReducedDensity U L a n t =
      (triangleUnitary U n (2 * t) * coreState d n (2 * t) *
        (triangleUnitary U n (2 * t))ᴴ).submatrix ea.symm ea.symm := by
    ext σ τ
    have h1' := congr_fun (congr_fun h1 (ea.symm σ)) (ea.symm τ)
    simpa only [Matrix.submatrix_apply, Equiv.apply_symm_apply, ea] using h1'
  have hVct : Vᴴ = (triangleUnitary U n (2 * t)).submatrix ea.symm ea.symm := by ext; simp [V]
  rw [hrho, hVct, Matrix.submatrix_mul_equiv (M := (triangleUnitary U n (2 * t))ᴴ),
    Matrix.submatrix_mul_equiv (M := _ * _)]
  have hcancel : (triangleUnitary U n (2 * t))ᴴ *
      (triangleUnitary U n (2 * t) * coreState d n (2 * t) *
        (triangleUnitary U n (2 * t))ᴴ) * triangleUnitary U n (2 * t) =
      coreState d n (2 * t) := by
    calc (triangleUnitary U n (2 * t))ᴴ *
          (triangleUnitary U n (2 * t) * coreState d n (2 * t) *
            (triangleUnitary U n (2 * t))ᴴ) * triangleUnitary U n (2 * t)
        = ((triangleUnitary U n (2 * t))ᴴ * triangleUnitary U n (2 * t)) *
            coreState d n (2 * t) *
            ((triangleUnitary U n (2 * t))ᴴ * triangleUnitary U n (2 * t)) := by
          simp only [Matrix.mul_assoc]
      _ = coreState d n (2 * t) := by rw [hTT, Matrix.one_mul, Matrix.mul_one]
  rw [hcancel]
  have hmodel := coreState_submatrix_coreModelEquiv d n (2 * t)
  ext σ τ
  simp only [Matrix.submatrix_apply, singleIntervalModelState_def]
  set p := em.symm σ
  set q := em.symm τ
  have hσp : σ = em p := (em.apply_symm_apply σ).symm
  have hτq : τ = em q := (em.apply_symm_apply τ).symm
  rw [hσp, hτq]
  have hmem : ∀ x, ea.symm (em x) = coreModelEquiv d n (2 * t)
      (Equiv.arrowCongr (finCongr hmin) (Equiv.refl _) x.1, x.2) := fun x ↦ by
    change ea.symm (ea (coreModelEquiv d n (2 * t)
      (Equiv.arrowCongr (finCongr hmin) (Equiv.refl _) x.1, x.2))) = _
    rw [ea.symm_apply_apply]
  rw [hmem p, hmem q]
  have heq := congr_fun
    (congr_fun hmodel (Equiv.arrowCongr (finCongr hmin) (Equiv.refl _) p.1, p.2))
    (Equiv.arrowCongr (finCongr hmin) (Equiv.refl _) q.1, q.2)
  simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply] at heq
  rw [heq]; congr 1
  simp only [Matrix.piKronecker_apply, Equiv.arrowCongr_apply, Function.comp_apply,
    Equiv.refl_apply]
  exact (finCongr hmin).symm.prod_comp fun x ↦
    ((d : ℝ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℂ)) (p.1 x) (q.1 x)

/-- **Single-interval von Neumann entanglement entropy**: whenever `n + 2 * t ≤ L`,
`(intervalReducedDensity U L a n t).vonNeumannEntropy = 2 * min (2 * t) n * log d`. -/
theorem vonNeumannEntropy_intervalReducedDensity {d : ℕ} (hd : 1 ≤ d)
    {U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ} (hU : IsDualUnitary U)
    (L : ℕ) [NeZero L] (a n t : ℕ) (hL : n + 2 * t ≤ L) :
    (intervalReducedDensity U L a n t).vonNeumannEntropy =
      2 * (min (2 * t) n : ℝ) * Real.log d := by
  obtain ⟨e, W, hW, hconj⟩ := exists_unitary_conj_intervalReducedDensity hd hU L a n t hL
  have hWW : Wᴴ * W = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hW
  rw [← Matrix.vonNeumannEntropy_conj_of_conjTranspose_mul_self hWW, hconj,
    Matrix.vonNeumannEntropy_submatrix_equiv, singleIntervalModelState_def]
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hdm1 : (Matrix.piKronecker fun _ : Fin (min (4 * t) (2 * n)) ↦
      (d : ℝ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℂ)).IsDensityMatrix :=
    isDensityMatrix_piKronecker fun _ ↦ by
      simpa using (Matrix.isDensityMatrix_inv_card_smul_one (m := Fin d) (𝕜 := ℂ))
  have hdm2 : (Matrix.piKronecker fun _ : Fin (n - min (2 * t) n) ↦
      bellPairState d).IsDensityMatrix :=
    isDensityMatrix_piKronecker fun _ ↦ isDensityMatrix_bellPairState hd
  rw [vonNeumannEntropy_kronecker_of_isDensityMatrix hdm1 hdm2,
    vonNeumannEntropy_piKronecker_of_isDensityMatrix fun _ ↦ by
      simpa using (Matrix.isDensityMatrix_inv_card_smul_one (m := Fin d) (𝕜 := ℂ)),
    vonNeumannEntropy_piKronecker_of_isDensityMatrix fun _ ↦ isDensityMatrix_bellPairState hd]
  have hbell0 : (bellPairState d).vonNeumannEntropy = 0 :=
    bellPairState_def d ▸ vonNeumannEntropy_vecMulVec_eq_zero (dotProduct_bellPairVec hd)
  have hmix : ((d : ℝ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℂ)).vonNeumannEntropy = Real.log d := by
    simpa using (Matrix.vonNeumannEntropy_inv_card_smul_one (m := Fin d) (𝕜 := ℂ))
  simp only [hbell0, hmix, Finset.sum_const_zero, add_zero, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul]
  congr 1
  exact_mod_cast (by omega : min (4 * t) (2 * n) = 2 * min (2 * t) n)

/-- **Single-interval full thermalization**: when `n ≤ 2 * t` and `n + 2 * t ≤ L`, the `n`-cell
reduced density matrix equals the infinite-temperature state `((d : ℝ) ^ (2 * n))⁻¹ • 1`. -/
theorem intervalReducedDensity_of_le_two_mul {d : ℕ} (hd : 1 ≤ d)
    {U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ} (hU : IsDualUnitary U)
    (L : ℕ) [NeZero L] (a n t : ℕ) (hnt : n ≤ 2 * t) (hL : n + 2 * t ≤ L) :
    intervalReducedDensity U L a n t = ((d : ℝ) ^ (2 * n))⁻¹ • 1 := by
  obtain ⟨e, W, hW, hconj⟩ := exists_unitary_conj_intervalReducedDensity hd hU L a n t hL
  have hmin1 : min (4 * t) (2 * n) = 2 * n := by omega
  have hmin2 : n - min (2 * t) n = 0 := by omega
  have : IsEmpty (Fin (n - min (2 * t) n)) := by rw [hmin2]; infer_instance
  have hmodel_one : singleIntervalModelState d n t = ((d : ℝ) ^ (2 * n))⁻¹ • 1 := by
    rw [singleIntervalModelState_def, piKronecker_inv_smul_one, hmin1]
    ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
    have hp₂ : p₂ = q₂ := Subsingleton.elim p₂ q₂
    subst hp₂
    simp [Matrix.kroneckerMap_apply, Matrix.smul_apply, Matrix.one_apply,
      RCLike.real_smul_eq_coe_mul, Matrix.piKronecker_apply]
  rw [hmodel_one] at hconj
  have hsub : (((d : ℝ) ^ (2 * n))⁻¹ • (1 : Matrix _ _ ℂ)).submatrix e.symm e.symm =
      ((d : ℝ) ^ (2 * n))⁻¹ • 1 := by ext σ τ; simp [Matrix.one_apply]
  rw [hsub] at hconj
  have hW1 : Wᴴ * W = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hW
  calc intervalReducedDensity U L a n t
      = (Wᴴ * W) * intervalReducedDensity U L a n t * (Wᴴ * W) := by
        rw [hW1, Matrix.one_mul, Matrix.mul_one]
    _ = Wᴴ * (W * intervalReducedDensity U L a n t * Wᴴ) * W := by simp only [Matrix.mul_assoc]
    _ = Wᴴ * (((d : ℝ) ^ (2 * n))⁻¹ • 1) * W := by rw [hconj]
    _ = ((d : ℝ) ^ (2 * n))⁻¹ • (Wᴴ * W) := by
        rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    _ = ((d : ℝ) ^ (2 * n))⁻¹ • 1 := by rw [hW1]

/-! ### 2. Early-Time and Late-Time Regimes for Two Disjoint Intervals -/

/-- When `2 * l + x ≤ L`, `disjointIntervalCells L l x` is contained in the contiguous enclosing
interval `intervalCells L 0 (2 * l + x)`. -/
theorem disjointIntervalCells_subset_intervalCells {L l x : ℕ} (hL : 2 * l + x ≤ L) :
    disjointIntervalCells L l x ⊆ intervalCells L 0 (2 * l + x) := by
  intro m hm
  rw [mem_intervalCells_of_add_le (a := 0) (n := 2 * l + x) (by omega)]
  have hm' := mem_disjointIntervalCells_iff.mp hm; omega

/-- Canonical equivalence splitting configurations on `disjointIntervalCells L l x` into
configurations on `intervalCells L 0 l` and `intervalCells L (l + x) l` when `2 * l + x ≤ L`. -/
def disjointIntervalSplitEquiv {L l x : ℕ} (hL : 2 * l + x ≤ L) (α : Type*) :
    (disjointIntervalCells L l x → α) ≃
      (intervalCells L 0 l → α) × (intervalCells L (l + x) l → α) where
  toFun σ :=
    (fun m ↦ σ ⟨m.1, mem_disjointIntervalCells_iff.mpr <|
        Or.inl (by have := (mem_intervalCells_of_add_le (by omega) m.1).mp m.2; omega)⟩,
     fun m ↦ σ ⟨m.1, mem_disjointIntervalCells_iff.mpr <|
        Or.inr (by have := (mem_intervalCells_of_add_le (by omega) m.1).mp m.2; omega)⟩)
  invFun p m :=
    if hml : m.1.1 < l then
      p.1 ⟨m.1, (mem_intervalCells_of_add_le (a := 0) (n := l) (by omega) m.1).mpr
        ⟨Nat.zero_le _, by omega⟩⟩
    else
      p.2 ⟨m.1, (mem_intervalCells_of_add_le (a := l + x) (n := l) (by omega) m.1).mpr <| by
        rcases mem_disjointIntervalCells_iff.mp m.2 with h1 | h2
        · exfalso; omega
        · omega⟩
  left_inv σ := by funext m; dsimp only; split_ifs <;> rfl
  right_inv := by
    rintro ⟨σ₁, σ₂⟩; ext m
    · have hm := (mem_intervalCells_of_add_le (a := 0) (n := l) (by omega) m.1).mp m.2
      dsimp only; split_ifs with h
      · rfl
      · exfalso; omega
    · have hm := (mem_intervalCells_of_add_le (a := l + x) (n := l) (by omega) m.1).mp m.2
      dsimp only; split_ifs with h
      · omega
      · rfl
@[simp] theorem disjointIntervalSplitEquiv_apply_fst {L l x : ℕ} (hL : 2 * l + x ≤ L) {α : Type*}
    (σ : disjointIntervalCells L l x → α) (m : intervalCells L 0 l) :
    (disjointIntervalSplitEquiv hL α σ).1 m =
      σ ⟨m.1, mem_disjointIntervalCells_iff.mpr <|
        Or.inl (by have := (mem_intervalCells_of_add_le (by omega) m.1).mp m.2; omega)⟩ := by rfl
@[simp] theorem disjointIntervalSplitEquiv_apply_snd {L l x : ℕ} (hL : 2 * l + x ≤ L) {α : Type*}
    (σ : disjointIntervalCells L l x → α) (m : intervalCells L (l + x) l) :
    (disjointIntervalSplitEquiv hL α σ).2 m =
      σ ⟨m.1, mem_disjointIntervalCells_iff.mpr <|
        Or.inr (by have := (mem_intervalCells_of_add_le (by omega) m.1).mp m.2; omega)⟩ := by rfl

/-- Equivalence partitioning `n₁ + g + n₂` cells into outer intervals `(n₁, n₂)` and a
middle gap of `g` cells. -/
def threeBlockEquiv (n₁ g n₂ : ℕ) (α : Type*) :
    ((Fin n₁ → α) × (Fin n₂ → α)) × (Fin g → α) ≃ (Fin (n₁ + g + n₂) → α) where
  toFun := fun ⟨⟨σ₁, σ₂⟩, μ⟩ k ↦
    if h1 : k.1 < n₁ then σ₁ ⟨k.1, h1⟩
    else if h2 : k.1 < n₁ + g then μ ⟨k.1 - n₁, by omega⟩
    else σ₂ ⟨k.1 - (n₁ + g), by omega⟩
  invFun σ :=
    ((fun i ↦ σ ⟨i.1, by omega⟩, fun j ↦ σ ⟨n₁ + g + j.1, by omega⟩),
     fun m ↦ σ ⟨n₁ + m.1, by omega⟩)
  left_inv := by
    rintro ⟨⟨σ₁, σ₂⟩, μ⟩
    refine Prod.ext (Prod.ext ?_ ?_) ?_ <;> funext i <;> dsimp only
    · split_ifs with h1 h2
      · rfl
      · exact absurd i.2 h1
      · exact absurd i.2 h1
    · split_ifs with h1 h2
      · omega
      · omega
      · exact congrArg σ₂ (Fin.ext (by dsimp; omega))
    · split_ifs with h1 h2
      · omega
      · exact congrArg μ (Fin.ext (by dsimp; omega))
      · omega
  right_inv σ := by
    funext k; dsimp only; split_ifs with h1 h2
    · rfl
    · exact congrArg σ (Fin.ext (by dsimp; omega))
    · exact congrArg σ (Fin.ext (by dsimp; omega))
@[simp] theorem threeBlockEquiv_apply {n₁ g n₂ : ℕ} {α : Type*}
    (p : ((Fin n₁ → α) × (Fin n₂ → α)) × (Fin g → α)) (k : Fin (n₁ + g + n₂)) :
    threeBlockEquiv n₁ g n₂ α p k =
      if h1 : k.1 < n₁ then p.1.1 ⟨k.1, h1⟩
      else if h2 : k.1 < n₁ + g then p.2 ⟨k.1 - n₁, by omega⟩
      else p.1.2 ⟨k.1 - (n₁ + g), by omega⟩ := by rfl
@[simp] theorem threeBlockEquiv_symm_apply {n₁ g n₂ : ℕ} {α : Type*}
    (σ : Fin (n₁ + g + n₂) → α) :
    (threeBlockEquiv n₁ g n₂ α).symm σ =
      ((fun i ↦ σ ⟨i.1, by omega⟩, fun j ↦ σ ⟨n₁ + g + j.1, by omega⟩),
       fun m ↦ σ ⟨n₁ + m.1, by omega⟩) := by rfl

/-- Partial trace over the middle `g` gap cells of an `(n₁ + g + n₂)`-cell operator. -/
noncomputable def traceGap {d : ℕ} (n₁ g n₂ : ℕ)
    (X : Matrix (CellConfig (n₁ + g + n₂) d) (CellConfig (n₁ + g + n₂) d) ℂ) :
    Matrix (CellConfig n₁ d × CellConfig n₂ d) (CellConfig n₁ d × CellConfig n₂ d) ℂ :=
  Matrix.partialTraceRight
    (X.submatrix (threeBlockEquiv n₁ g n₂ (Fin d × Fin d))
      (threeBlockEquiv n₁ g n₂ (Fin d × Fin d)))
theorem traceGap_def {d : ℕ} (n₁ g n₂ : ℕ)
    (X : Matrix (CellConfig (n₁ + g + n₂) d) (CellConfig (n₁ + g + n₂) d) ℂ) :
    traceGap n₁ g n₂ X = Matrix.partialTraceRight
      (X.submatrix (threeBlockEquiv n₁ g n₂ (Fin d × Fin d))
        (threeBlockEquiv n₁ g n₂ (Fin d × Fin d))) := by rfl

/-- Reduction of the disjoint-interval reduced density matrix to `traceGap` applied to the
enclosing contiguous interval. -/
theorem reducedDensityMatrix_eq_traceGap {d L : ℕ} [NeZero L]
    (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (l x t : ℕ) (hL : 2 * l + x ≤ L) :
    let eL := Equiv.arrowCongr (intervalFinEquiv (L := L) 0 (by omega : l ≤ L)) (Equiv.refl _)
    let eR := Equiv.arrowCongr (intervalFinEquiv (L := L) (l + x) (by omega : l ≤ L))
      (Equiv.refl _)
    let eAll := Equiv.arrowCongr (intervalFinEquiv (L := L) 0 (by omega : 2 * l + x ≤ L))
      (Equiv.refl _)
    let hlen : l + x + l = 2 * l + x := by omega
    ((reducedDensityMatrix U L l x t).submatrix
        (disjointIntervalSplitEquiv hL (Fin d × Fin d)).symm
        (disjointIntervalSplitEquiv hL (Fin d × Fin d)).symm).submatrix
      (Equiv.prodCongr eL eR) (Equiv.prodCongr eL eR) =
    traceGap l x l
      (((intervalReducedDensity U L 0 (2 * l + x) t).submatrix eAll eAll).submatrix
        (Equiv.arrowCongr (finCongr hlen) (Equiv.refl _))
        (Equiv.arrowCongr (finCongr hlen) (Equiv.refl _))) := by
  intro eL eR eAll hlen
  rw [reducedDensityMatrix_def,
    ← TauCeti.QuantumSpin.partialTrace_partialTrace
      (disjointIntervalCells_subset_intervalCells hL)
      (Finset.subset_univ (intervalCells L 0 (2 * l + x)))]
  ext ⟨σ₁, σ₂⟩ ⟨τ₁, τ₂⟩
  simp only [Matrix.submatrix_apply, Equiv.prodCongr_apply, Prod.map_apply, traceGap,
    TauCeti.QuantumSpin.partialTrace_apply, Matrix.partialTraceRight_apply,
    intervalReducedDensity_def]
  let S_A := disjointIntervalCells L l x
  let S_M := intervalCells L 0 (2 * l + x)
  let gapEq : CellConfig x d ≃
      ({i : ↥S_M // (i : Fin L) ∉ S_A} → Fin d × Fin d) :=
    { toFun := fun μ j ↦ μ ⟨j.1.1.1 - l, by
        have hmM := (mem_intervalCells_of_add_le (a := 0) (n := 2 * l + x) (by omega) j.1.1).mp
          j.1.2
        have hmA : ¬ ((j.1.1.1 < l) ∨ (l + x ≤ j.1.1.1 ∧ j.1.1.1 < 2 * l + x)) := fun h ↦
          j.2 (mem_disjointIntervalCells_iff.mpr h)
        omega⟩
      invFun := fun ζ k ↦ ζ ⟨⟨⟨l + k.1, by have := k.2; omega⟩,
        (mem_intervalCells_of_add_le (a := 0) (n := 2 * l + x) (by omega)
          ⟨l + k.1, by have := k.2; omega⟩).mpr ⟨Nat.zero_le _, by
            change l + k.1 < 0 + (2 * l + x); have := k.2; omega⟩⟩,
        fun h ↦ by
          have hk := k.2
          rcases mem_disjointIntervalCells_iff.mp h with h1 | h2
          · change l + k.1 < l at h1; omega
          · change l + x ≤ l + k.1 ∧ l + k.1 < 2 * l + x at h2; omega⟩
      left_inv := fun μ ↦ by funext k; apply congrArg μ; ext; dsimp; omega
      right_inv := fun ζ ↦ by
        funext j; apply congrArg ζ; ext; dsimp
        have hmM := (mem_intervalCells_of_add_le (a := 0) (n := 2 * l + x) (by omega) j.1.1).mp
          j.1.2
        have hmA : ¬ ((j.1.1.1 < l) ∨ (l + x ≤ j.1.1.1 ∧ j.1.1.1 < 2 * l + x)) := fun h ↦
          j.2 (mem_disjointIntervalCells_iff.mpr h)
        omega }
  rw [← gapEq.sum_comp]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  have hcfg : ∀ ρ₁ ρ₂ : CellConfig l d,
      (TauCeti.QuantumSpin.configurationEquiv
        (disjointIntervalCells_subset_intervalCells hL)).symm
        ((disjointIntervalSplitEquiv hL (Fin d × Fin d)).symm (eL ρ₁, eR ρ₂), gapEq μ) =
      eAll (Equiv.arrowCongr (finCongr hlen) (Equiv.refl _)
        (threeBlockEquiv l x l (Fin d × Fin d) ((ρ₁, ρ₂), μ))) := fun ρ₁ ρ₂ ↦ by
    funext m
    have hmM := (mem_intervalCells_of_add_le (a := 0) (n := 2 * l + x) (by omega) m.1).mp m.2
    have hidx : (m.1.1 + L - 0 % L) % L = m.1.1 := by
      rw [Nat.zero_mod, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt m.1.2]
    by_cases hmA : m.1 ∈ S_A
    · rw [TauCeti.QuantumSpin.configurationEquiv_symm_apply_of_mem _ _ hmA]
      rcases mem_disjointIntervalCells_iff.mp hmA with h1 | h2
      · simp only [disjointIntervalSplitEquiv, Equiv.coe_fn_symm_mk]
        split_ifs
        simp only [eL, eAll, threeBlockEquiv, Equiv.arrowCongr_apply, Function.comp_apply,
          Equiv.refl_apply, Equiv.coe_fn_mk, finCongr_symm, finCongr_apply, Fin.val_cast,
          intervalFinEquiv_symm_apply, hidx, h1, ↓reduceDIte]
        congr 1; exact Fin.ext (by simpa using Nat.mod_eq_of_lt m.1.2)
      · simp only [disjointIntervalSplitEquiv, Equiv.coe_fn_symm_mk]
        split_ifs
        · exfalso; omega
        · simp only [eR, eAll, threeBlockEquiv, Equiv.arrowCongr_apply, Function.comp_apply,
            Equiv.refl_apply, Equiv.coe_fn_mk, finCongr_symm, finCongr_apply, Fin.val_cast,
            intervalFinEquiv_symm_apply, hidx]
          have h1 : ¬ m.1.1 < l := by omega
          have h2' : ¬ m.1.1 < l + x := by omega
          simp only [h1, h2', ↓reduceDIte]
          congr 1; apply Fin.ext
          simp only [intervalFinEquiv_symm_apply]
          rw [Nat.mod_eq_of_lt (by omega : l + x < L),
            show m.1.1 + L - (l + x) = (m.1.1 - (l + x)) + L by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : m.1.1 - (l + x) < L)]
    · rw [TauCeti.QuantumSpin.configurationEquiv_symm_apply_of_notMem _ _ hmA]
      have hmA' : ¬ ((m.1.1 < l) ∨ (l + x ≤ m.1.1 ∧ m.1.1 < 2 * l + x)) := fun h ↦
        hmA (mem_disjointIntervalCells_iff.mpr h)
      simp only [gapEq, eAll, threeBlockEquiv, Equiv.arrowCongr_apply, Function.comp_apply,
        Equiv.refl_apply, Equiv.coe_fn_mk, finCongr_symm, finCongr_apply, Fin.val_cast,
        intervalFinEquiv_symm_apply, hidx]
      split_ifs <;> first | exfalso; omega | rfl
  rw [hcfg σ₁ σ₂, hcfg τ₁ τ₂]

end Papers.arxiv_2408_16750
