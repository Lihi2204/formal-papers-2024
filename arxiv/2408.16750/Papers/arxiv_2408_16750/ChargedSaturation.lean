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

public import Papers.arxiv_2408_16750.ChargedBlockConvergence
public import Papers.arxiv_2408_16750.ChargedSectorProjection
public import Papers.arxiv_2408_16750.IntermediateCoreDephase
public import Papers.arxiv_2408_16750.IntermediateLightcone
public import Papers.arxiv_2408_16750.StaircaseChannel
public import PaperLib.InformationTheory.QuantumChannel.UnitalEntropy
public import TauCeti.Analysis.Matrix.L2OpNorm

import PaperLib.Analysis.Matrix.HadamardProduct

/-!
# Almost-Sure Saturation for Charged Dual-Unitary Circuits (Theorem 3)

This module proves **Theorem 3** (Section IV, Eq. (28) saturation and Appendix C,
Eqs. (62)–(64) of `arXiv:2408.16750v3`) under standard Lean axioms: for generic
qubit-block charged dual-unitary circuits (`genericBlockedGate UL UR bp` under
`genericChargedBlockMeasure m`), the intermediate-time disjoint-interval reduced density matrix
converges exponentially in `L²` operator norm (up to product-unitary equivalence and wire
reindexing) to the dephased target product state, and the entanglement entropy saturates
`4 * l * log (2 * m) - k * bellChargeMutualInfo (rankTwoProj UL) (rankTwoProj UR)` as `x → ∞`.
When all right-moving projectors satisfy `(PR β)ᵀ = PR β`, this matches `chargeMutualInfo`.

## Source correspondence

* Section IV, Theorem 3, Eq. (28),
  and Appendix C, Eqs. (62)–(64) of `arXiv:2408.16750v3`.
-/

public section

namespace Papers.arxiv_2408_16750

/-! ### 1. Continuity and Operator-Norm Helpers -/

private lemma exists_delta_vonNeumannEntropy_entrywise {n : Type*} [Fintype n] [DecidableEq n]
    {σ : Matrix n n ℂ} (hσ : σ.IsHermitian) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ ρ : Matrix n n ℂ, ρ.IsHermitian → (∀ i j, ‖ρ i j - σ i j‖ < δ) →
      |ρ.vonNeumannEntropy - σ.vonNeumannEntropy| < ε := by
  have hcont : ContinuousWithinAt (Matrix.vonNeumannEntropy : Matrix n n ℂ → ℝ)
      {A | A.IsHermitian} σ :=
    Matrix.continuousOn_vonNeumannEntropy_unital_entropy σ hσ
  have hmem : (Matrix.vonNeumannEntropy : Matrix n n ℂ → ℝ) ⁻¹'
        Metric.ball σ.vonNeumannEntropy ε ∈ nhdsWithin σ {A | A.IsHermitian} :=
    hcont.preimage_mem_nhdsWithin (Metric.ball_mem_nhds _ hε)
  rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at hmem
  obtain ⟨U, hU, hsub⟩ := hmem
  let U' : Set (n → n → ℂ) := U
  have hU' : U' ∈ Filter.pi fun i : n ↦ nhds (σ i) := by
    rwa [← @nhds_pi n (fun _ ↦ n → ℂ) _ (fun i ↦ σ i)]
  rw [Filter.mem_pi'] at hU'
  obtain ⟨I, s, hs1, hs2⟩ := hU'
  have hrow : ∀ i : n, ∃ δi > 0, ∀ x : n → ℂ, (∀ j, ‖x j - σ i j‖ < δi) → x ∈ s i := fun i ↦ by
    have hi := hs1 i
    rw [nhds_pi, Filter.mem_pi'] at hi
    obtain ⟨J, t, ht1, ht2⟩ := hi
    have hti : ∀ j : n, ∃ r > 0, Metric.ball (σ i j) r ⊆ t j :=
      fun j ↦ Metric.mem_nhds_iff.mp (ht1 j)
    choose r hr hrb using hti
    by_cases hne : (Finset.univ : Finset n).Nonempty
    · refine ⟨Finset.univ.inf' hne r, (Finset.lt_inf'_iff hne).mpr fun j _ ↦ hr j,
        fun x hx ↦ ht2 fun j _ ↦ hrb j ?_⟩
      rw [Metric.mem_ball, dist_eq_norm]
      exact lt_of_lt_of_le (hx j) (Finset.inf'_le r (Finset.mem_univ j))
    · exact ⟨1, one_pos, fun x _ ↦ ht2 fun j _ ↦ absurd ⟨j, Finset.mem_univ j⟩ hne⟩
  choose δi hδi hδi_sub using hrow
  by_cases hne : (Finset.univ : Finset n).Nonempty
  · refine ⟨Finset.univ.inf' hne δi, (Finset.lt_inf'_iff hne).mpr fun i _ ↦ hδi i,
      fun ρ hρ hclose ↦ ?_⟩
    have hρU : ρ ∈ U := hs2 fun i _ ↦ hδi_sub i (ρ i) fun j ↦
      lt_of_lt_of_le (hclose i j) (Finset.inf'_le δi (Finset.mem_univ i))
    simpa [Metric.mem_ball, Real.dist_eq] using hsub ⟨hρU, hρ⟩
  · refine ⟨1, one_pos, fun ρ hρ _ ↦ ?_⟩
    have hρU : ρ ∈ U := hs2 fun i _ ↦ absurd ⟨i, Finset.mem_univ i⟩ hne
    simpa [Metric.mem_ball, Real.dist_eq] using hsub ⟨hρU, hρ⟩

open scoped ComplexOrder Kronecker Matrix Matrix.Norms.L2Operator

private lemma exists_delta_vonNeumannEntropy_l2 {n : Type*} [Fintype n] [DecidableEq n]
    {σ : Matrix n n ℂ} (hσ : σ.IsHermitian) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ ρ : Matrix n n ℂ, ρ.IsHermitian → ‖ρ - σ‖ < δ →
      |ρ.vonNeumannEntropy - σ.vonNeumannEntropy| < ε := by
  obtain ⟨δ, hδ, h⟩ := exists_delta_vonNeumannEntropy_entrywise hσ hε
  refine ⟨δ, hδ, fun ρ hρ hnorm ↦ h ρ hρ fun i j ↦ ?_⟩
  have hle : ‖ρ i j - σ i j‖ ≤ ‖ρ - σ‖ := by
    simpa [Matrix.sub_apply] using Matrix.norm_apply_le_l2_opNorm (ρ - σ) i j
  exact lt_of_le_of_lt hle hnorm

private lemma l2_opNorm_submatrix_equiv_le {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) (M : Matrix β β ℂ) : ‖M.submatrix e e‖ ≤ ‖M‖ := by
  rw [Matrix.l2_opNorm_def, Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
  let w : EuclideanSpace ℂ β := WithLp.toLp 2 (fun b ↦ v.ofLp (e.symm b))
  have hnorm_w : ‖w‖ = ‖v‖ := by
    simp only [EuclideanSpace.norm_eq]
    congr 1; exact e.symm.sum_comp fun a ↦ ‖v.ofLp a‖ ^ 2
  have hnorm_out :
      ‖((Matrix.toEuclideanLin (𝕜 := ℂ) (m := α) (n := α)).trans
          LinearMap.toContinuousLinearMap) (M.submatrix e e) v‖ =
      ‖((Matrix.toEuclideanLin (𝕜 := ℂ) (m := β) (n := β)).trans
          LinearMap.toContinuousLinearMap) M w‖ := by
    simp only [EuclideanSpace.norm_eq, LinearEquiv.trans_apply,
      LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply]
    congr 1
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    congr 1; congr 1
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
    rw [← e.sum_comp (fun x ↦ M (e a) x * w.ofLp x)]
    refine Finset.sum_congr rfl fun a' _ ↦ ?_
    simp [w]
  rw [hnorm_out, ← hnorm_w]
  exact ContinuousLinearMap.le_opNorm _ w

private lemma l2_opNorm_submatrix_equiv {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) (M : Matrix β β ℂ) : ‖M.submatrix e e‖ = ‖M‖ := by
  refine le_antisymm (l2_opNorm_submatrix_equiv_le e M) ?_
  have hback := l2_opNorm_submatrix_equiv_le e.symm (M.submatrix e e)
  simpa [Matrix.submatrix_submatrix] using hback

private lemma l2_opNorm_smul_one_kronecker_le {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (Δ : Matrix β β ℂ) :
    ‖(c • (1 : Matrix α α ℂ)) ⊗ₖ Δ‖ ≤ ‖Δ‖ := by
  rw [Matrix.l2_opNorm_kronecker, norm_smul, Real.norm_of_nonneg hc0]
  calc c * ‖(1 : Matrix α α ℂ)‖ * ‖Δ‖
      ≤ 1 * 1 * ‖Δ‖ := by gcongr; exact Matrix.l2_opNorm_one_le
    _ = ‖Δ‖ := by ring

/-- The `z`-fold folded soliton dephasing projector has `L²` operator norm at most `1`. -/
theorem norm_piKronecker_foldedDephase_le_one {d m : ℕ}
    {P : Fin m → Matrix (Fin d) (Fin d) ℂ} (hP : IsCompleteProjSet P) (z : ℕ) :
    ‖Matrix.piKronecker fun _ : Fin z ↦ foldedDephase P‖ ≤ 1 := by
  set D := Matrix.piKronecker fun _ : Fin z ↦ foldedDephase P
  obtain ⟨hDmul, hDh⟩ := piKronecker_foldedDephase_proj hP z
  have hsq : ‖D‖ * ‖D‖ = ‖D‖ := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, hDh, hDmul]
  nlinarith [norm_nonneg D]

private lemma norm_pow_sub_proj_le {d l : ℕ} (hd : 1 ≤ d)
    {T D : Matrix (Fin l → FoldedSite d) (Fin l → FoldedSite d) ℂ}
    {lam C₀ : ℝ} (hgap : ∀ p : ℕ, ‖T ^ p - (d : ℂ) ^ p • D‖ ≤ C₀ * lam ^ p) (p : ℕ) :
    ‖((d : ℂ)⁻¹ • T) ^ p - D‖ ≤ C₀ * (lam / (d : ℝ)) ^ p := by
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hscale : ((d : ℂ)⁻¹ • T) ^ p - D =
      (((d : ℂ) ^ p)⁻¹) • (T ^ p - (d : ℂ) ^ p • D) := by
    rw [smul_pow, smul_sub, smul_smul, inv_pow, inv_mul_cancel₀ (pow_ne_zero p hd_ne), one_smul]
  rw [hscale, norm_smul, norm_inv, norm_pow, Complex.norm_natCast, div_pow, div_eq_inv_mul]
  calc ((d : ℝ) ^ p)⁻¹ * ‖T ^ p - (d : ℂ) ^ p • D‖
      ≤ ((d : ℝ) ^ p)⁻¹ * (C₀ * lam ^ p) :=
        mul_le_mul_of_nonneg_left (hgap p) (by positivity)
    _ = C₀ * (((d : ℝ) ^ p)⁻¹ * lam ^ p) := by ring

/-- Reindexing isomorphism merging the `2l` stripped unpaired sites with the `2l - 2k` core
unpaired sites to match the canonical dephased target product state. -/
theorem submatrix_stripped_to_dephasedTarget {d mL mR l k : ℕ}
    (PL : Fin mL → Matrix (Fin d) (Fin d) ℂ) (PR : Fin mR → Matrix (Fin d) (Fin d) ℂ)
    (hk : k ≤ l)
    (e_k : ((Fin l → Fin d) × (Fin l → Fin d)) ≃
      (Fin (2 * l - 2 * k) → Fin d) × (Fin k → Fin d × Fin d))
    (Y : Matrix ((Fin l → Fin d) × (Fin l → Fin d)) ((Fin l → Fin d) × (Fin l → Fin d)) ℂ)
    (hY : Y.submatrix e_k.symm e_k.symm =
      (Matrix.piKronecker fun _ : Fin (2 * l - 2 * k) ↦
        ((d : ℝ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℂ))) ⊗ₖ
      (Matrix.piKronecker fun _ : Fin k ↦ dephasedPairState PL PR)) :
    ∃ e₂ : StrippedConfig l d ≃ (Fin (4 * l - 2 * k) → Fin d) × (Fin k → Fin d × Fin d),
      ((((d : ℝ) ^ (2 * l))⁻¹ •
          (1 : Matrix ((Fin l → Fin d) × (Fin l → Fin d)) _ ℂ)) ⊗ₖ Y).submatrix e₂.symm e₂.symm =
        (Matrix.piKronecker fun _ : Fin (4 * l - 2 * k) ↦
          ((d : ℝ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℂ))) ⊗ₖ
        (Matrix.piKronecker fun _ : Fin k ↦ dephasedPairState PL PR) := by
  let idx2l : Fin l ⊕ Fin l ≃ Fin (2 * l) :=
    finSumFinEquiv.trans (finCongr (by omega : l + l = 2 * l))
  let e2l : ((Fin l → Fin d) × (Fin l → Fin d)) ≃ (Fin (2 * l) → Fin d) :=
    (Equiv.sumArrowEquivProdArrow (Fin l) (Fin l) (Fin d)).symm.trans
      (Equiv.arrowCongr idx2l (Equiv.refl (Fin d)))
  let idxAll : Fin (2 * l) ⊕ Fin (2 * l - 2 * k) ≃ Fin (4 * l - 2 * k) :=
    finSumFinEquiv.trans (finCongr (by omega : 2 * l + (2 * l - 2 * k) = 4 * l - 2 * k))
  let eUnp : ((Fin (2 * l) → Fin d) × (Fin (2 * l - 2 * k) → Fin d)) ≃
      (Fin (4 * l - 2 * k) → Fin d) :=
    (Equiv.sumArrowEquivProdArrow (Fin (2 * l)) (Fin (2 * l - 2 * k)) (Fin d)).symm.trans
      (Equiv.arrowCongr idxAll (Equiv.refl (Fin d)))
  let e₂ : StrippedConfig l d ≃ (Fin (4 * l - 2 * k) → Fin d) × (Fin k → Fin d × Fin d) :=
    ((Equiv.prodCongr e2l e_k).trans (Equiv.prodAssoc _ _ _).symm).trans
      (Equiv.prodCongr eUnp (Equiv.refl _))
  refine ⟨e₂, ?_⟩
  have hpi_one : ∀ (n : ℕ) (f g : Fin n → Fin d),
      (Matrix.piKronecker fun _ : Fin n ↦
          ((d : ℝ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℂ))) f g =
        if f = g then ((((d : ℝ) ^ n)⁻¹ : ℝ) : ℂ) else 0 := fun n f g ↦ by
    simp only [Matrix.piKronecker_apply, Matrix.smul_apply, Matrix.one_apply,
      RCLike.real_smul_eq_coe_mul]
    by_cases hfg : f = g
    · subst hfg
      simp only [↓reduceIte, mul_one, Finset.prod_const, Finset.card_fin]
      push_cast; rw [inv_pow]
    · simp only [hfg, ↓reduceIte]
      have ⟨i, hi⟩ : ∃ i, f i ≠ g i := by
        by_contra h; push Not at h; exact hfg (funext h)
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  ext ⟨u1, p1⟩ ⟨u2, p2⟩
  set w1 := eUnp.symm u1; set w2 := eUnp.symm u2
  have hYent := congrArg (fun M ↦ M (w1.2, p1) (w2.2, p2)) hY
  simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply] at hYent
  have he2_apply : ∀ (u : Fin (4 * l - 2 * k) → Fin d) (p : Fin k → Fin d × Fin d),
      e₂.symm (u, p) = (e2l.symm (eUnp.symm u).1, e_k.symm ((eUnp.symm u).2, p)) := fun u p ↦ rfl
  simp only [Matrix.submatrix_apply, he2_apply, Matrix.kroneckerMap_apply, Matrix.smul_apply,
    Matrix.one_apply, RCLike.real_smul_eq_coe_mul, Equiv.apply_eq_iff_eq]
  change ((((d : ℝ) ^ (2 * l))⁻¹ : ℝ) * if w1.1 = w2.1 then (1 : ℂ) else 0) *
      Y (e_k.symm (w1.2, p1)) (e_k.symm (w2.2, p2)) = _
  rw [mul_ite, mul_one, mul_zero, hYent, ← hpi_one (2 * l) w1.1 w2.1, ← mul_assoc]
  congr 1
  simp only [Matrix.piKronecker_apply]
  rw [← idxAll.prod_comp, Fintype.prod_sum_type]
  congr 1

/-! ### 2. Deterministic and Almost-Sure Saturation for Charged Blocked Circuits (Theorem 3) -/

/-- Canonical dephased target product state with `4 * l - 2 * k` maximally mixed qudits and `k`
dephased Bell pairs (Appendix B, Eq. (48)). -/
noncomputable def dephasedProductTarget {d mL mR : ℕ}
    (PL : Fin mL → Matrix (Fin d) (Fin d) ℂ) (PR : Fin mR → Matrix (Fin d) (Fin d) ℂ)
    (l k : ℕ) :
    Matrix ((Fin (4 * l - 2 * k) → Fin d) × (Fin k → Fin d × Fin d))
      ((Fin (4 * l - 2 * k) → Fin d) × (Fin k → Fin d × Fin d)) ℂ :=
  (Matrix.piKronecker fun _ : Fin (4 * l - 2 * k) ↦
      ((d : ℝ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℂ))) ⊗ₖ
    (Matrix.piKronecker fun _ : Fin k ↦ dephasedPairState PL PR)

theorem dephasedProductTarget_def {d mL mR : ℕ}
    (PL : Fin mL → Matrix (Fin d) (Fin d) ℂ) (PR : Fin mR → Matrix (Fin d) (Fin d) ℂ)
    (l k : ℕ) :
    dephasedProductTarget PL PR l k =
      (Matrix.piKronecker fun _ : Fin (4 * l - 2 * k) ↦
          ((d : ℝ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℂ))) ⊗ₖ
        (Matrix.piKronecker fun _ : Fin k ↦ dephasedPairState PL PR) := by rfl

/-- Exponential `L²`-operator-norm convergence of the unitarily stripped intermediate-time
reduced density matrix `reducedDensityMatrix U L l x t` to `dephasedProductTarget PL PR l k`
with `k = l - |2 * t - (x + l)|`. -/
abbrev ChargedTargetStateClose {d mL mR : ℕ}
    (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (PL : Fin mL → Matrix (Fin d) (Fin d) ℂ)
    (PR : Fin mR → Matrix (Fin d) (Fin d) ℂ)
    (l : ℕ) (lam₂ C : ℝ) : Prop :=
  ∀ (x t L : ℕ) [NeZero L], l ≤ x → x < 2 * t → 2 * t < x + 2 * l → 2 * l + x + 2 * t ≤ L →
    ∃ (e : (disjointIntervalCells L l x → Fin d × Fin d) ≃
        (Fin (4 * l - 2 * (l - Int.natAbs ((2 * t : ℤ) - (x + l : ℤ)))) → Fin d) ×
        (Fin (l - Int.natAbs ((2 * t : ℤ) - (x + l : ℤ))) → Fin d × Fin d))
      (W : Matrix.unitaryGroup (disjointIntervalCells L l x → Fin d × Fin d) ℂ),
      ‖((W : Matrix _ _ ℂ) * reducedDensityMatrix U L l x t *
          (W : Matrix _ _ ℂ)ᴴ).submatrix e.symm e.symm -
        dephasedProductTarget PL PR l (l - Int.natAbs ((2 * t : ℤ) - (x + l : ℤ)))‖ ≤
        C * (lam₂ / (d : ℝ)) ^ x

private lemma dephasedProductTarget_isHermitian {d mL mR : ℕ} (hd : 1 ≤ d)
    {PL : Fin mL → Matrix (Fin d) (Fin d) ℂ} (hPL : IsCompleteProjSet PL)
    {PR : Fin mR → Matrix (Fin d) (Fin d) ℂ} (hPR : IsCompleteProjSet PR)
    (l k : ℕ) : (dephasedProductTarget PL PR l k).IsHermitian := by
  have h1 : ∀ _ : Fin (4 * l - 2 * k),
      ((d : ℝ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℂ)).IsDensityMatrix := fun _ ↦ by
    refine Matrix.isDensityMatrix_iff.mpr
      ⟨Matrix.PosSemidef.one.smul (inv_nonneg.mpr (Nat.cast_nonneg d)), ?_⟩
    rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, RCLike.real_smul_eq_coe_mul]
    have hd_ne : ((d : ℝ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    exact inv_mul_cancel₀ hd_ne
  have h2 : ∀ _ : Fin k, (dephasedPairState PL PR).IsDensityMatrix :=
    fun _ ↦ isDensityMatrix_dephasedPairState hd hPL hPR
  rw [dephasedProductTarget_def]
  exact (isDensityMatrix_kronecker (isDensityMatrix_piKronecker h1)
    (isDensityMatrix_piKronecker h2)).posSemidef.isHermitian

private lemma dephasedProductTarget_vonNeumannEntropy {d mL mR : ℕ} (hd : 1 ≤ d)
    {PL : Fin mL → Matrix (Fin d) (Fin d) ℂ} (hPL : IsCompleteProjSet PL)
    {PR : Fin mR → Matrix (Fin d) (Fin d) ℂ} (hPR : IsCompleteProjSet PR)
    {l k : ℕ} (hk : k ≤ l) :
    (dephasedProductTarget PL PR l k).vonNeumannEntropy =
      4 * (l : ℝ) * Real.log d - (k : ℝ) * bellChargeMutualInfo PL PR := by
  rw [dephasedProductTarget_def]
  exact vonNeumannEntropy_dephasedTarget hd hPL hPR (by omega : k ≤ 2 * l)

private lemma exists_delta_dephasedProductTarget {d mL mR : ℕ} (hd : 1 ≤ d)
    {PL : Fin mL → Matrix (Fin d) (Fin d) ℂ} (hPL : IsCompleteProjSet PL)
    {PR : Fin mR → Matrix (Fin d) (Fin d) ℂ} (hPR : IsCompleteProjSet PR)
    (l k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ ρ, ρ.IsHermitian → ‖ρ - dephasedProductTarget PL PR l k‖ < δ →
      |ρ.vonNeumannEntropy - (dephasedProductTarget PL PR l k).vonNeumannEntropy| < ε :=
  exists_delta_vonNeumannEntropy_l2 (dephasedProductTarget_isHermitian hd hPL hPR l k) hε

private lemma dephasedProductTarget_delta_uniform {d mL mR : ℕ} (hd : 1 ≤ d)
    {PL : Fin mL → Matrix (Fin d) (Fin d) ℂ} (hPL : IsCompleteProjSet PL)
    {PR : Fin mR → Matrix (Fin d) (Fin d) ℂ} (hPR : IsCompleteProjSet PR)
    (l : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ > 0, ∀ k ≤ l, ∀ ρ, ρ.IsHermitian →
      ‖ρ - dephasedProductTarget PL PR l k‖ < δ₀ →
      |ρ.vonNeumannEntropy - (dephasedProductTarget PL PR l k).vonNeumannEntropy| < ε := by
  have hδ_ex : ∀ k : Fin (l + 1), ∃ δ > 0,
      ∀ ρ, ρ.IsHermitian → ‖ρ - dephasedProductTarget PL PR l k.1‖ < δ →
        |ρ.vonNeumannEntropy - (dephasedProductTarget PL PR l k.1).vonNeumannEntropy| < ε :=
    fun k ↦ exists_delta_dephasedProductTarget hd hPL hPR l k.1 hε
  choose δ hδ_pos hδ_cont using hδ_ex
  refine ⟨Finset.univ.inf' Finset.univ_nonempty δ,
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun k _ ↦ hδ_pos k,
    fun k hk ρ hρ hnorm ↦ ?_⟩
  let kFin : Fin (l + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
  exact hδ_cont kFin ρ hρ
    (lt_of_lt_of_le hnorm (Finset.inf'_le δ (Finset.mem_univ kFin)))

private lemma charged_saturation_state_of_gap {m : ℕ} (hm : 1 ≤ m)
    (UL UR : Matrix.unitaryGroup (Fin (2 * m)) ℂ) (bp : ChargedBlockParams m) (l : ℕ)
    {lamL C_L lamR C_R : ℝ}
    (hlamL : lamL ∈ Set.Ico (0 : ℝ) ((2 * m : ℕ) : ℝ)) (hCL : 0 < C_L)
    (hgapL : ∀ p : ℕ,
      ‖(leftTransferMatrix (genericBlockedGate UL UR bp) l) ^ p -
          ((2 * m : ℕ) : ℂ) ^ p •
            Matrix.piKronecker (fun _ : Fin l ↦ foldedDephase (rankTwoProj UL))‖ ≤
        C_L * lamL ^ p)
    (hlamR : lamR ∈ Set.Ico (0 : ℝ) ((2 * m : ℕ) : ℝ)) (hCR : 0 < C_R)
    (hgapR : ∀ p : ℕ,
      ‖(rightTransferMatrix (genericBlockedGate UL UR bp) l) ^ p -
          ((2 * m : ℕ) : ℂ) ^ p •
            Matrix.piKronecker (fun _ : Fin l ↦ foldedDephase (rankTwoProj UR))‖ ≤
        C_R * lamR ^ p) :
    let U := genericBlockedGate UL UR bp
    let PL := rankTwoProj UL
    let PR := rankTwoProj UR
    ∃ lam₂ ∈ Set.Ico (0 : ℝ) ((2 * m : ℕ) : ℝ), ∃ C > 0,
      ChargedTargetStateClose U PL PR l lam₂ C := by
  intro U PL PR
  have hd : 1 ≤ 2 * m := by omega
  have hd_pos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hC : IsChargedDualUnitary U PL PR := isChargedDualUnitary_genericBlockedGate UL UR bp
  have hU : IsDualUnitary U := hC.isDualUnitary
  have hPL : IsCompleteProjSet PL := hC.projLeft
  have hPR : IsCompleteProjSet PR := hC.projRight
  set D_L : Matrix (Fin l → FoldedSite (2 * m)) (Fin l → FoldedSite (2 * m)) ℂ :=
    Matrix.piKronecker fun _ : Fin l ↦ foldedDephase PL
  set D_R : Matrix (Fin l → FoldedSite (2 * m)) (Fin l → FoldedSite (2 * m)) ℂ :=
    Matrix.piKronecker fun _ : Fin l ↦ foldedDephase PR
  set lam₂ : ℝ := max lamL lamR
  have hlam₂ : lam₂ ∈ Set.Ico (0 : ℝ) ((2 * m : ℕ) : ℝ) :=
    ⟨le_trans hlamL.1 (le_max_left _ _), max_lt hlamL.2 hlamR.2⟩
  have hq_nonneg : 0 ≤ lam₂ / ((2 * m : ℕ) : ℝ) := div_nonneg hlam₂.1 hd_pos.le
  have hq_lt : lam₂ / ((2 * m : ℕ) : ℝ) < 1 := (div_lt_one hd_pos).mpr hlam₂.2
  let factor : ℝ := if lam₂ = 0 then 1 else ((lam₂ / ((2 * m : ℕ) : ℝ)) ^ l)⁻¹
  have hfac_pos : 0 < factor := by
    dsimp only [factor]; split_ifs with h0
    · norm_num
    · have hlam_pos : 0 < lam₂ := lt_of_le_of_ne hlam₂.1 (Ne.symm h0)
      positivity
  let C : ℝ := (C_L + C_R) * factor
  have hC_pos : 0 < C := mul_pos (add_pos hCL hCR) hfac_pos
  refine ⟨lam₂, hlam₂, C, hC_pos, fun x t L _ hlx ht1 ht2 hL ↦ ?_⟩
  set k := l - Int.natAbs ((2 * t : ℤ) - (x + l : ℤ))
  have hk_le : k ≤ l := Nat.sub_le _ _
  set p := min x (2 * t - l)
  have hp_pos : 0 < p := by dsimp only [p]; omega
  have hx_le : x ≤ p + l := by dsimp only [p]; omega
  obtain ⟨e₁, W, hW, hfac, _, _⟩ :=
    exists_intermediate_transfer_factorization hd hU L l x t hlx ht1 ht2 hL
  obtain ⟨e_k, hdeph⟩ := bipartiteMap_dephase_coreTwoIntervalState hd hC hlx ht1 ht2
  obtain ⟨e₂, htarget⟩ := submatrix_stripped_to_dephasedTarget PL PR hk_le e_k
    (bipartiteMap D_L D_R (coreTwoIntervalState U l x t)) hdeph
  refine ⟨e₁.trans e₂, ⟨W, hW⟩, ?_⟩
  rw [dephasedProductTarget_def]
  set M₁ := ((2 * m : ℕ) : ℂ)⁻¹ • leftTransferMatrix U l
  set M₂ := ((2 * m : ℕ) : ℂ)⁻¹ • rightTransferMatrix U l
  set σ := coreTwoIntervalState U l x t
  have hσ : σ.IsDensityMatrix :=
    isDensityMatrix_coreTwoIntervalState hd hU.mem_unitaryGroup l x t
  have hM₂_le : ‖M₂ ^ p‖ ≤ 1 := by
    have h1 : ‖M₂‖ ≤ 1 := by
      dsimp only [M₂]; rw [norm_smul, norm_inv, Complex.norm_natCast]
      calc (((2 * m : ℕ) : ℝ))⁻¹ * ‖rightTransferMatrix U l‖
          ≤ (((2 * m : ℕ) : ℝ))⁻¹ * ((2 * m : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left (norm_rightTransferMatrix_le hU.mem_unitaryGroup l)
              (by positivity)
        _ = 1 := inv_mul_cancel₀ hd_pos.ne'
    calc ‖M₂ ^ p‖ ≤ ‖M₂‖ ^ p := norm_pow_le' _ hp_pos
      _ ≤ 1 ^ p := pow_le_pow_left₀ (norm_nonneg _) h1 p
      _ = 1 := one_pow p
  have hDL_le : ‖D_L‖ ≤ 1 := norm_piKronecker_foldedDephase_le_one hPL l
  have hM₁_err : ‖M₁ ^ p - D_L‖ ≤ C_L * (lam₂ / ((2 * m : ℕ) : ℝ)) ^ p :=
    (norm_pow_sub_proj_le hd hgapL p).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (div_nonneg hlamL.1 hd_pos.le)
        (div_le_div_of_nonneg_right (le_max_left _ _) hd_pos.le) p) hCL.le)
  have hM₂_err : ‖M₂ ^ p - D_R‖ ≤ C_R * (lam₂ / ((2 * m : ℕ) : ℝ)) ^ p :=
    (norm_pow_sub_proj_le hd hgapR p).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (div_nonneg hlamR.1 hd_pos.le)
        (div_le_div_of_nonneg_right (le_max_right _ _) hd_pos.le) p) hCR.le)
  have hbip_err : ‖bipartiteMap (M₁ ^ p) (M₂ ^ p) σ - bipartiteMap D_L D_R σ‖ ≤
      (C_L + C_R) * (lam₂ / ((2 * m : ℕ) : ℝ)) ^ p := by
    have htri := norm_sub_le_norm_sub_add_norm_sub
      (bipartiteMap (M₁ ^ p) (M₂ ^ p) σ) (bipartiteMap D_L (M₂ ^ p) σ) (bipartiteMap D_L D_R σ)
    have h1 : ‖bipartiteMap (M₁ ^ p) (M₂ ^ p) σ - bipartiteMap D_L (M₂ ^ p) σ‖ ≤
        C_L * (lam₂ / ((2 * m : ℕ) : ℝ)) ^ p := by
      calc ‖bipartiteMap (M₁ ^ p) (M₂ ^ p) σ - bipartiteMap D_L (M₂ ^ p) σ‖
          ≤ ‖M₁ ^ p - D_L‖ * ‖M₂ ^ p‖ :=
            norm_bipartiteMap_sub_le (M₁ ^ p) D_L (M₂ ^ p) hσ
        _ ≤ (C_L * (lam₂ / ((2 * m : ℕ) : ℝ)) ^ p) * 1 :=
            mul_le_mul hM₁_err hM₂_le (norm_nonneg _) (by positivity)
        _ = C_L * (lam₂ / ((2 * m : ℕ) : ℝ)) ^ p := mul_one _
    have h2 : ‖bipartiteMap D_L (M₂ ^ p) σ - bipartiteMap D_L D_R σ‖ ≤
        C_R * (lam₂ / ((2 * m : ℕ) : ℝ)) ^ p := by
      calc ‖bipartiteMap D_L (M₂ ^ p) σ - bipartiteMap D_L D_R σ‖
          ≤ ‖D_L‖ * ‖M₂ ^ p - D_R‖ :=
            norm_bipartiteMap_sub_right_le D_L (M₂ ^ p) D_R hσ
        _ ≤ 1 * (C_R * (lam₂ / ((2 * m : ℕ) : ℝ)) ^ p) :=
            mul_le_mul hDL_le hM₂_err (norm_nonneg _) zero_le_one
        _ = C_R * (lam₂ / ((2 * m : ℕ) : ℝ)) ^ p := one_mul _
    linarith
  have hpow_shift : (lam₂ / ((2 * m : ℕ) : ℝ)) ^ p ≤
      factor * (lam₂ / ((2 * m : ℕ) : ℝ)) ^ x := by
    dsimp only [factor]; split_ifs with h0
    · rw [h0, zero_div, zero_pow (by omega : p ≠ 0), zero_pow (by omega : x ≠ 0), mul_zero]
    · have hq_pos : 0 < lam₂ / ((2 * m : ℕ) : ℝ) :=
        div_pos (lt_of_le_of_ne hlam₂.1 (Ne.symm h0)) hd_pos
      have h1 : (lam₂ / ((2 * m : ℕ) : ℝ)) ^ (p + l) ≤ (lam₂ / ((2 * m : ℕ) : ℝ)) ^ x :=
        pow_le_pow_of_le_one hq_nonneg hq_lt.le hx_le
      rw [pow_add] at h1
      have hql : 0 < (lam₂ / ((2 * m : ℕ) : ℝ)) ^ l := pow_pos hq_pos l
      calc (lam₂ / ((2 * m : ℕ) : ℝ)) ^ p
          = ((lam₂ / ((2 * m : ℕ) : ℝ)) ^ l)⁻¹ *
              ((lam₂ / ((2 * m : ℕ) : ℝ)) ^ p * (lam₂ / ((2 * m : ℕ) : ℝ)) ^ l) := by
            field_simp [hql.ne']
        _ ≤ ((lam₂ / ((2 * m : ℕ) : ℝ)) ^ l)⁻¹ * (lam₂ / ((2 * m : ℕ) : ℝ)) ^ x :=
            mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hql.le)
  have hsub_eq :
      ((W * reducedDensityMatrix U L l x t * Wᴴ).submatrix (e₁.trans e₂).symm
          (e₁.trans e₂).symm) -
        ((Matrix.piKronecker fun _ : Fin (4 * l - 2 * k) ↦
            (((2 * m : ℕ) : ℝ)⁻¹ • (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ))) ⊗ₖ
          (Matrix.piKronecker fun _ : Fin k ↦ dephasedPairState PL PR)) =
      (((((2 * m : ℕ) : ℝ) ^ (2 * l))⁻¹ •
          (1 : Matrix ((Fin l → Fin (2 * m)) × (Fin l → Fin (2 * m))) _ ℂ)) ⊗ₖ
        (bipartiteMap (M₁ ^ p) (M₂ ^ p) σ - bipartiteMap D_L D_R σ)).submatrix
          e₂.symm e₂.symm := by
    have hsub1 : (W * reducedDensityMatrix U L l x t * Wᴴ).submatrix (e₁.trans e₂).symm
          (e₁.trans e₂).symm =
        ((W * reducedDensityMatrix U L l x t * Wᴴ).submatrix e₁.symm e₁.symm).submatrix
          e₂.symm e₂.symm := by
      ext i j; simp
    rw [hsub1, hfac, ← htarget]
    ext i j
    simp [p, Matrix.kroneckerMap_apply, mul_sub]
  have hc1 : ((((2 * m : ℕ) : ℝ) ^ (2 * l))⁻¹) ≤ 1 := by
    have h1 : (1 : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by exact_mod_cast hd
    exact inv_le_one_of_one_le₀ (one_le_pow₀ h1)
  calc ‖(W * reducedDensityMatrix U L l x t * Wᴴ).submatrix (e₁.trans e₂).symm
            (e₁.trans e₂).symm -
          ((Matrix.piKronecker fun _ : Fin (4 * l - 2 * k) ↦
              (((2 * m : ℕ) : ℝ)⁻¹ • (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ))) ⊗ₖ
            (Matrix.piKronecker fun _ : Fin k ↦ dephasedPairState PL PR))‖
      = ‖(((((2 * m : ℕ) : ℝ) ^ (2 * l))⁻¹ •
            (1 : Matrix ((Fin l → Fin (2 * m)) × (Fin l → Fin (2 * m))) _ ℂ)) ⊗ₖ
          (bipartiteMap (M₁ ^ p) (M₂ ^ p) σ - bipartiteMap D_L D_R σ)).submatrix
            e₂.symm e₂.symm‖ := by rw [hsub_eq]
    _ = ‖((((2 * m : ℕ) : ℝ) ^ (2 * l))⁻¹ •
            (1 : Matrix ((Fin l → Fin (2 * m)) × (Fin l → Fin (2 * m))) _ ℂ)) ⊗ₖ
          (bipartiteMap (M₁ ^ p) (M₂ ^ p) σ - bipartiteMap D_L D_R σ)‖ :=
        l2_opNorm_submatrix_equiv e₂.symm _
    _ ≤ ‖bipartiteMap (M₁ ^ p) (M₂ ^ p) σ - bipartiteMap D_L D_R σ‖ :=
        l2_opNorm_smul_one_kronecker_le (by positivity) hc1 _
    _ ≤ (C_L + C_R) * (lam₂ / ((2 * m : ℕ) : ℝ)) ^ p := hbip_err
    _ ≤ (C_L + C_R) * (factor * (lam₂ / ((2 * m : ℕ) : ℝ)) ^ x) :=
        mul_le_mul_of_nonneg_left hpow_shift (add_pos hCL hCR).le
    _ = C * (lam₂ / ((2 * m : ℕ) : ℝ)) ^ x := by dsimp only [C]; ring

private lemma submatrix_unitary_conj_isHermitian {α β : Type*}
    [Fintype α] [DecidableEq α]
    {ρ : Matrix α α ℂ} (hρ : ρ.IsHermitian) (W : Matrix.unitaryGroup α ℂ) (e : α ≃ β) :
    (((W : Matrix α α ℂ) * ρ * (W : Matrix α α ℂ)ᴴ).submatrix e.symm e.symm).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hρ.eq, ← Matrix.mul_assoc]

private lemma submatrix_unitary_conj_vonNeumannEntropy {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (ρ : Matrix α α ℂ) (W : Matrix.unitaryGroup α ℂ) (e : α ≃ β) :
    (((W : Matrix α α ℂ) * ρ * (W : Matrix α α ℂ)ᴴ).submatrix e.symm e.symm).vonNeumannEntropy =
      ρ.vonNeumannEntropy := by
  have hWW : (W : Matrix α α ℂ)ᴴ * (W : Matrix α α ℂ) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp W.2
  rw [Matrix.vonNeumannEntropy_submatrix_equiv,
    Matrix.vonNeumannEntropy_conj_of_conjTranspose_mul_self hWW]

private lemma charged_saturation_entropy_of_state {d mL mR : ℕ} (hd : 1 ≤ d)
    {U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ} (hU : IsDualUnitary U)
    {PL : Fin mL → Matrix (Fin d) (Fin d) ℂ} (hPL : IsCompleteProjSet PL)
    {PR : Fin mR → Matrix (Fin d) (Fin d) ℂ} (hPR : IsCompleteProjSet PR)
    (l : ℕ) {lam₂ C : ℝ} (hlam₂ : lam₂ ∈ Set.Ico (0 : ℝ) (d : ℝ))
    (hstate : ChargedTargetStateClose U PL PR l lam₂ C) :
    ∀ ε > 0, ∃ X₀ : ℕ, ∀ (x t L : ℕ) [NeZero L],
      X₀ ≤ x → l ≤ x → x < 2 * t → 2 * t < x + 2 * l → 2 * l + x + 2 * t ≤ L →
        |entanglementEntropy U L l x t -
          (4 * (l : ℝ) * Real.log d -
            ((l - Int.natAbs ((2 * t : ℤ) - (x + l : ℤ)) : ℕ) : ℝ) *
              bellChargeMutualInfo PL PR)| < ε := by
  intro ε hε
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_nonneg : 0 ≤ lam₂ / (d : ℝ) := div_nonneg hlam₂.1 hd_pos.le
  have hq_lt : lam₂ / (d : ℝ) < 1 := (div_lt_one hd_pos).mpr hlam₂.2
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := dephasedProductTarget_delta_uniform hd hPL hPR l hε
  have htend : Filter.Tendsto (fun x : ℕ ↦ C * (lam₂ / (d : ℝ)) ^ x)
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nonneg hq_lt).const_mul C
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp (htend.eventually (gt_mem_nhds hδ₀_pos))
  refine ⟨X₀, fun x t L _ hxX hlx ht1 ht2 hL ↦ ?_⟩
  obtain ⟨e, W, hnorm⟩ := hstate x t L hlx ht1 ht2 hL
  have hk_le : l - Int.natAbs ((2 * t : ℤ) - (x + l : ℤ)) ≤ l := Nat.sub_le _ _
  have hρh : (reducedDensityMatrix U L l x t).IsHermitian :=
    (isDensityMatrix_reducedDensityMatrix hd hU.mem_unitaryGroup L l x t).posSemidef.isHermitian
  have hρ'_herm := submatrix_unitary_conj_isHermitian hρh W e
  have hρ'_ent := submatrix_unitary_conj_vonNeumannEntropy (reducedDensityMatrix U L l x t) W e
  have hclose :
      ‖((W : Matrix _ _ ℂ) * reducedDensityMatrix U L l x t *
          (W : Matrix _ _ ℂ)ᴴ).submatrix e.symm e.symm -
        dephasedProductTarget PL PR l (l - Int.natAbs ((2 * t : ℤ) - (x + l : ℤ)))‖ < δ₀ :=
    lt_of_le_of_lt hnorm (hX₀ x hxX)
  have hcont := hδ₀ (l - Int.natAbs ((2 * t : ℤ) - (x + l : ℤ))) hk_le _ hρ'_herm hclose
  rw [hρ'_ent, ← entanglementEntropy_def,
    dephasedProductTarget_vonNeumannEntropy hd hPL hPR hk_le] at hcont
  exact hcont

/-- **Deterministic saturation from left and right transfer-matrix spectral gaps**: given
exponential decay bounds for both `leftTransferMatrix U l` and `rightTransferMatrix U l` toward
`D_L` and `D_R`, the intermediate-time reduced density matrix approaches the dephased target
product state at rate `(max lamL lamR / (2 * m)) ^ x`, and the entanglement entropy approaches
`4 * l * log (2 * m) - k * bellChargeMutualInfo PL PR` uniformly in `(t, L)` as `x → ∞`. -/
theorem charged_saturation_of_gap {m : ℕ} (hm : 1 ≤ m)
    (UL UR : Matrix.unitaryGroup (Fin (2 * m)) ℂ) (bp : ChargedBlockParams m) (l : ℕ)
    {lamL C_L lamR C_R : ℝ}
    (hlamL : lamL ∈ Set.Ico (0 : ℝ) ((2 * m : ℕ) : ℝ)) (hCL : 0 < C_L)
    (hgapL : ∀ p : ℕ,
      ‖(leftTransferMatrix (genericBlockedGate UL UR bp) l) ^ p -
          ((2 * m : ℕ) : ℂ) ^ p •
            Matrix.piKronecker (fun _ : Fin l ↦ foldedDephase (rankTwoProj UL))‖ ≤
        C_L * lamL ^ p)
    (hlamR : lamR ∈ Set.Ico (0 : ℝ) ((2 * m : ℕ) : ℝ)) (hCR : 0 < C_R)
    (hgapR : ∀ p : ℕ,
      ‖(rightTransferMatrix (genericBlockedGate UL UR bp) l) ^ p -
          ((2 * m : ℕ) : ℂ) ^ p •
            Matrix.piKronecker (fun _ : Fin l ↦ foldedDephase (rankTwoProj UR))‖ ≤
        C_R * lamR ^ p) :
    let U := genericBlockedGate UL UR bp
    let PL := rankTwoProj UL
    let PR := rankTwoProj UR
    (∃ lam₂ ∈ Set.Ico (0 : ℝ) ((2 * m : ℕ) : ℝ), ∃ C > 0,
      ChargedTargetStateClose U PL PR l lam₂ C) ∧
    (∀ ε > 0, ∃ X₀ : ℕ, ∀ (x t L : ℕ) [NeZero L],
      X₀ ≤ x → l ≤ x → x < 2 * t → 2 * t < x + 2 * l → 2 * l + x + 2 * t ≤ L →
        |entanglementEntropy U L l x t -
          (4 * (l : ℝ) * Real.log (2 * m) -
            ((l - Int.natAbs ((2 * t : ℤ) - (x + l : ℤ)) : ℕ) : ℝ) *
              bellChargeMutualInfo PL PR)| < ε) := by
  intro U PL PR
  have hd : 1 ≤ 2 * m := by omega
  have hC : IsChargedDualUnitary U PL PR := isChargedDualUnitary_genericBlockedGate UL UR bp
  obtain ⟨lam₂, hlam₂, C, hC_pos, hstate⟩ :=
    charged_saturation_state_of_gap hm UL UR bp l hlamL hCL hgapL hlamR hCR hgapR
  refine ⟨⟨lam₂, hlam₂, C, hC_pos, hstate⟩, fun ε hε ↦ ?_⟩
  obtain ⟨X₀, hX₀⟩ := charged_saturation_entropy_of_state hd hC.isDualUnitary
    hC.projLeft hC.projRight l hlam₂ hstate ε hε
  refine ⟨X₀, fun x t L _ hxX hlx ht1 ht2 hL ↦ ?_⟩
  have hcast : (2 * (m : ℝ)) = ((2 * m : ℕ) : ℝ) := by push_cast; rfl
  rw [hcast]
  exact hX₀ x t L hxX hlx ht1 ht2 hL

/-- **Theorem 3 (Almost-sure saturation for generic qubit-block charged dual-unitary circuits,
Section IV, Eq. (28) & Appendix C, Eqs. (62)–(64))**: for `1 ≤ m` and any left/right rank-2
soliton bases `UL, UR : U(2m)`, for `genericChargedBlockMeasure m`-a.e. `bp` and every interval
width `l`, the intermediate-time disjoint-interval reduced density matrix converges exponentially
in `L²` operator norm to the dephased target product state, and the entanglement entropy saturates
`4 * l * log (2 * m) - k * bellChargeMutualInfo PL PR` as `x → ∞`. -/
theorem theorem3_charged_saturation {m : ℕ} (hm : 1 ≤ m)
    (UL UR : Matrix.unitaryGroup (Fin (2 * m)) ℂ) :
    ∀ᵐ bp : ChargedBlockParams m ∂genericChargedBlockMeasure m,
      let U := genericBlockedGate UL UR bp
      let PL := rankTwoProj UL
      let PR := rankTwoProj UR
      ∀ l : ℕ,
        (∃ lam₂ ∈ Set.Ico (0 : ℝ) ((2 * m : ℕ) : ℝ), ∃ C > 0,
          ChargedTargetStateClose U PL PR l lam₂ C) ∧
        (∀ ε > 0, ∃ X₀ : ℕ, ∀ (x t L : ℕ) [NeZero L],
          X₀ ≤ x → l ≤ x → x < 2 * t → 2 * t < x + 2 * l → 2 * l + x + 2 * t ≤ L →
            |entanglementEntropy U L l x t -
              (4 * (l : ℝ) * Real.log (2 * m) -
                ((l - Int.natAbs ((2 * t : ℤ) - (x + l : ℤ)) : ℕ) : ℝ) *
                  bellChargeMutualInfo PL PR)| < ε) := by
  filter_upwards [ae_spectralGap_leftTransferMatrix_genericBlockedGate hm UL UR,
    ae_spectralGap_rightTransferMatrix_genericBlockedGate hm UL UR] with bp hL hR
  intro U PL PR l
  obtain ⟨lamL, hlamL, C_L, hCL, hgapL⟩ := (hL l).2.2.1
  obtain ⟨lamR, hlamR, C_R, hCR, hgapR⟩ := (hR l).2.2.1
  exact charged_saturation_of_gap hm UL UR bp l hlamL hCL hgapL hlamR hCR hgapR

/-- Corollary of `theorem3_charged_saturation` for symmetric right-moving projectors
`(rankTwoProj UR β)ᵀ = rankTwoProj UR β`, where `bellChargeMutualInfo` coincides with
`chargeMutualInfo`. -/
theorem theorem3_charged_saturation_of_transpose_eq {m : ℕ} (hm : 1 ≤ m)
    (UL UR : Matrix.unitaryGroup (Fin (2 * m)) ℂ)
    (hPR : ∀ β : Fin m, (rankTwoProj UR β)ᵀ = rankTwoProj UR β) :
    ∀ᵐ bp : ChargedBlockParams m ∂genericChargedBlockMeasure m,
      let U := genericBlockedGate UL UR bp
      let PL := rankTwoProj UL
      let PR := rankTwoProj UR
      ∀ l : ℕ,
        ∀ ε > 0, ∃ X₀ : ℕ, ∀ (x t L : ℕ) [NeZero L],
          X₀ ≤ x → l ≤ x → x < 2 * t → 2 * t < x + 2 * l → 2 * l + x + 2 * t ≤ L →
            |entanglementEntropy U L l x t -
              (4 * (l : ℝ) * Real.log (2 * m) -
                ((l - Int.natAbs ((2 * t : ℤ) - (x + l : ℤ)) : ℕ) : ℝ) *
                  chargeMutualInfo PL PR)| < ε := by
  filter_upwards [theorem3_charged_saturation hm UL UR] with bp hbp
  intro U PL PR l
  simpa only [bellChargeMutualInfo_eq_chargeMutualInfo_of_transpose_eq hPR] using (hbp l).2


end Papers.arxiv_2408_16750
