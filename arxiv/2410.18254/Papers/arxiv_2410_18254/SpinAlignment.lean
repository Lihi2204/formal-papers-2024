module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad A. Alhejji, "Refining Ky Fan's
   majorization relation with linear programming", arXiv:2410.18254 (v1),
   https://arxiv.org/abs/2410.18254v1, DOI: https://doi.org/10.1007/s00023-025-01592-w. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_18254.ChannelEntropy
public import Papers.arxiv_2410_18254.PlatypusChannel
public import Papers.arxiv_2410_18254.TensorMajorization
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Order.Prod.Lex.Basic

/-!
# Two-Letter Spin Alignment and Platypus Channel Additivity

Proof of the 2-letter spin alignment majorization theorem (`prop: spin alignment n=2`,
`maj: n=2`), the 2-letter spin alignment entropy inequality (`eq: align entropy` at $n = 2$), and
2-letter additivity of the coherent information of generalized platypus channels
(`cor: platypus channel additivity`) from Mohammad A. Alhejji, "Refining Ky Fan's majorization
relation with linear programming", `arXiv:2410.18254v1` (2025), formalized under standard Lean
axioms.

## Main declarations

- `spin_alignment_n2`: 2-letter spin alignment majorization
  `∑_{J ⊆ {0, 1}} p_J ψ_J ⊗ M^{⊗ J^c} ⪯ ∑_{J ⊆ {0, 1}} p_J (v_M v_M^*)^{⊗ J} ⊗ M^{⊗ J^c}`
  (`prop: spin alignment n=2`, `maj: n=2`).
- `spin_alignment_n2_entropy`: 2-letter spin alignment entropy inequality (`eq: align entropy` at
  $n = 2$).
- `platypus_channel_additivity`: 2-letter coherent information additivity
  `I^{(coh)}(M^{⊗ 2}) = 2 I^{(coh)}(M)` for any platypus channel `M`
  (`cor: platypus channel additivity`).
- `exists_spin_alignment_n2_nontrivial`, `exists_platypus_channel_additivity_nontrivial`:
  non-degenerate joint satisfiability checks on `ℂ²` and `ℂ³`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2410.18254v1`):
- `eq: align entropy` at $n = 2$ (L80-85).
- `prop: spin alignment n=2` and `maj: n=2` (L756-800).
- `cor: platypus channel additivity` (L803-807).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_18254

open scoped ComplexOrder InnerProductSpace Kronecker Matrix

/-! ### 1. Pure-State Alignment, Diagonal Majorization, and Two-Letter Spin Alignment -/

section SpinAlignmentTwo

private lemma isHermitian_real_smul_gen {n : Type*} {A : Matrix n n ℂ}
    (hA : A.IsHermitian) (c : ℝ) : (c • A).IsHermitian := by
  change (c • A)ᴴ = c • A
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), Matrix.conjTranspose_smul, hA.eq]
  simp

private lemma posSemidef_of_isPureState {n : Type*} [Fintype n] {ψ : Matrix n n ℂ}
    (hψ : IsPureState ψ) : ψ.PosSemidef := by
  obtain ⟨u, _, rfl⟩ := isPureState_iff.mp hψ
  exact Matrix.pureStateDensity_posSemidef u

private lemma sortedEigenvalues_pureStateDensity {d : ℕ} [NeZero d]
    {u : EuclideanSpace ℂ (Fin d)} (hu : ‖u‖ = 1) :
    sortedEigenvalues (Matrix.pureStateDensity_isHermitian u) =
      fun i : Fin d ↦ if i = 0 then 1 else 0 := by
  have hzero : sortedEigenvalues
      (Matrix.isHermitian_zero : (0 : Matrix (Fin d) (Fin d) ℂ).IsHermitian) = 0 :=
    sortedEigenvalues_eq_of_orthonormal_eigenvectors Matrix.isHermitian_zero
      (EuclideanSpace.basisFun (Fin d) ℂ).orthonormal antitone_const fun _ ↦ by
        rw [Matrix.zero_mulVec, Pi.zero_apply, Complex.ofReal_zero, zero_smul]
  obtain ⟨w, _, hw_orth, _, hw_P⟩ := exists_spectralFlag_vec_zero_eq Matrix.isHermitian_zero hu
    (by rw [Matrix.zero_mulVec, hzero, Pi.zero_apply, Complex.ofReal_zero, zero_smul])
  refine sortedEigenvalues_eq_of_orthonormal_eigenvectors
    (Matrix.pureStateDensity_isHermitian u) hw_orth (fun i j hij ↦ ?_) hw_P
  by_cases hj : j = 0
  · subst hj; rw [le_antisymm hij (Fin.zero_le i)]
  · by_cases hi : i = 0 <;> simp [hi, hj]

private lemma alignmentMap_pureStateDensity_eq {d : ℕ} [NeZero d]
    {u : EuclideanSpace ℂ (Fin d)} (hu : ‖u‖ = 1) :
    alignmentMap (Matrix.pureStateDensity u) = Matrix.diagonal (Pi.single 0 1) := by
  rw [alignmentMap_of_isHermitian (Matrix.pureStateDensity_isHermitian u),
    sortedEigenvalues_pureStateDensity hu]
  ext i j
  by_cases hij : i = j
  · subst hij; by_cases hi : i = 0 <;> simp [hi]
  · simp [hij]

private lemma alignmentMap_eq_of_isPureState {d : ℕ} [NeZero d] {ψ : Matrix (Fin d) (Fin d) ℂ}
    (hψ : IsPureState ψ) :
    alignmentMap ψ = Matrix.diagonal (Pi.single 0 1) := by
  obtain ⟨u, hu, rfl⟩ := isPureState_iff.mp hψ
  rw [alignmentMap_pureStateDensity_eq hu]

private lemma isMatrixMajorizedBy_alignmentMap_left {d : ℕ} {X : Matrix (Fin d) (Fin d) ℂ}
    (hX : X.IsHermitian) : IsMatrixMajorizedBy (alignmentMap X) X := by
  rw [isMatrixMajorizedBy_iff_of_isHermitian (isHermitian_alignmentMap X) hX,
    sortedEigenvalues_alignmentMap hX]
  exact TauCeti.MajorizedBy.refl _

private lemma isMatrixMajorizedBy_unitary_conj_left {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ)
    {X : Matrix n n ℂ} (hX : X.IsHermitian) :
    IsMatrixMajorizedBy (U * X * Uᴴ) X := by
  let e := Fintype.equivFin n
  rw [← isMatrixMajorizedBy_reindex_iff e]
  have hUe : U.reindex e e ∈ Matrix.unitaryGroup (Fin (Fintype.card n)) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff] at hU ⊢
    ext i j
    simpa [Matrix.mul_apply, Matrix.one_apply, ← e.sum_comp] using
      congrFun (congrFun hU (e.symm i)) (e.symm j)
  have hre : (U * X * Uᴴ).reindex e e =
      (U.reindex e e) * (X.reindex e e) * (U.reindex e e)ᴴ := by
    ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply]
    rw [← e.sum_comp]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [← e.sum_comp]; simp
  rw [hre]
  exact (isMatrixMajorizedBy_of_unitary_conj (hX.reindex e) hUe).1

private lemma isMatrixMajorizedBy_smul_of_nonneg {d : ℕ} {X Y : Matrix (Fin d) (Fin d) ℂ}
    (hXY : IsMatrixMajorizedBy X Y) {c : ℝ} (hc : 0 ≤ c) :
    IsMatrixMajorizedBy (c • X) (c • Y) := by
  rw [isMatrixMajorizedBy_def] at hXY
  obtain ⟨hX, hY, hmaj₀⟩ := hXY
  have hmaj := (isMatrixMajorizedBy_iff_of_isHermitian hX hY).mp
    ((isMatrixMajorizedBy_iff_eigenvalues₀ hX hY).mpr hmaj₀)
  rw [isMatrixMajorizedBy_iff_of_isHermitian (isHermitian_real_smul hX c)
      (isHermitian_real_smul hY c),
    sortedEigenvalues_smul_of_nonneg hX hc, sortedEigenvalues_smul_of_nonneg hY hc]
  exact hmaj.smul c

private lemma isMatrixMajorizedBy_alignmentMap_add_right {d : ℕ}
    {X₁ X₂ Z : Matrix (Fin d) (Fin d) ℂ} (h12 : IsMatrixMajorizedBy X₁ X₂)
    (hZ : Z.IsHermitian) :
    IsMatrixMajorizedBy (alignmentMap X₁ + alignmentMap Z) (alignmentMap X₂ + alignmentMap Z) := by
  rw [isMatrixMajorizedBy_def] at h12
  obtain ⟨hX₁, hX₂, hmaj₀⟩ := h12
  have hmaj := (isMatrixMajorizedBy_iff_of_isHermitian hX₁ hX₂).mp
    ((isMatrixMajorizedBy_iff_eigenvalues₀ hX₁ hX₂).mpr hmaj₀)
  rw [TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq,
    TauCeti.weaklySubmajorizedBy_def] at hmaj
  rw [isMatrixMajorizedBy_iff_of_isHermitian
      ((isHermitian_alignmentMap X₁).add (isHermitian_alignmentMap Z))
      ((isHermitian_alignmentMap X₂).add (isHermitian_alignmentMap Z)),
    TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq,
    TauCeti.weaklySubmajorizedBy_def,
    sortedEigenvalues_alignmentMap_add hX₁ hZ, sortedEigenvalues_alignmentMap_add hX₂ hZ]
  have ha₁ : Antitone (sortedEigenvalues hX₁ + sortedEigenvalues hZ) :=
    (sortedEigenvalues_antitone hX₁).add (sortedEigenvalues_antitone hZ)
  have ha₂ : Antitone (sortedEigenvalues hX₂ + sortedEigenvalues hZ) :=
    (sortedEigenvalues_antitone hX₂).add (sortedEigenvalues_antitone hZ)
  rw [TauCeti.decSort_eq_self_of_antitone ha₁, TauCeti.decSort_eq_self_of_antitone ha₂]
  have h1d := decSort_sortedEigenvalues hX₁
  have h2d := decSort_sortedEigenvalues hX₂
  refine ⟨fun k ↦ ?_, ?_⟩
  · simp only [TauCeti.prefixSum_def, Pi.add_apply, Finset.sum_add_distrib]
    have hk := hmaj.1 k
    simp only [TauCeti.prefixSum_def, h1d, h2d] at hk
    linarith
  · simp only [Pi.add_apply, Finset.sum_add_distrib]
    linarith [hmaj.2]

private lemma alignmentMap_comb_alignmentMap_eq {d : ℕ} [NeZero d]
    {M : Matrix (Fin d) (Fin d) ℂ} (hM : M.IsHermitian) {vM : EuclideanSpace ℂ (Fin d)}
    (hvM : ‖vM‖ = 1) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    alignmentMap (a • alignmentMap M + b • alignmentMap (Matrix.pureStateDensity vM)) =
      a • alignmentMap M + b • alignmentMap (Matrix.pureStateDensity vM) := by
  let μ : Fin d → ℝ := fun i ↦ a * sortedEigenvalues hM i + b * (if i = 0 then 1 else 0)
  have hμ_anti : Antitone μ := fun i j hij ↦ by
    have h1 : a * sortedEigenvalues hM j ≤ a * sortedEigenvalues hM i :=
      mul_le_mul_of_nonneg_left (sortedEigenvalues_antitone hM hij) ha
    have h2 : (if j = 0 then (1 : ℝ) else 0) ≤ (if i = 0 then 1 else 0) := by
      by_cases hj : j = 0
      · subst hj; rw [le_antisymm hij (Fin.zero_le i)]
      · by_cases hi : i = 0 <;> simp [hi, hj]
    exact add_le_add h1 (mul_le_mul_of_nonneg_left h2 hb)
  have heq : a • alignmentMap M + b • alignmentMap (Matrix.pureStateDensity vM) =
      Matrix.diagonal fun i : Fin d ↦ (μ i : ℂ) := by
    rw [alignmentMap_of_isHermitian hM, alignmentMap_pureStateDensity_eq hvM]
    ext i j
    by_cases hij : i = j
    · subst hij; by_cases hi : i = 0 <;> simp [μ, hi, Complex.real_smul]
    · simp [hij]
  rw [heq, alignmentMap_diagonal_of_antitone hμ_anti]

private lemma isPureState_reindex {m n : Type*} [Fintype m] [Fintype n] (e : m ≃ n)
    {ψ : Matrix m m ℂ} (hψ : IsPureState ψ) : IsPureState (ψ.reindex e e) := by
  obtain ⟨u, hu, rfl⟩ := isPureState_iff.mp hψ
  let v : EuclideanSpace ℂ n := WithLp.toLp 2 (u.ofLp ∘ e.symm)
  have hv_sq : ‖v‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hu_sq : ∑ i : m, ‖u.ofLp i‖ ^ 2 = 1 := by
      rw [← EuclideanSpace.norm_sq_eq, hu, one_pow]
    simpa [v, Function.comp_apply, ← e.symm.sum_comp (fun i ↦ ‖u.ofLp i‖ ^ 2)] using hu_sq
  have hv : ‖v‖ = 1 := (sq_eq_one_iff.mp hv_sq).resolve_right (by linarith [norm_nonneg v])
  refine isPureState_iff.mpr ⟨v, hv, ?_⟩
  ext i j
  simp [v, Matrix.reindex_apply, Matrix.pureStateDensity_apply]

private lemma isPureState_kronecker_pureStateDensity {d : ℕ} {v : EuclideanSpace ℂ (Fin d)}
    (hv : ‖v‖ = 1) : IsPureState (Matrix.pureStateDensity v ⊗ₖ Matrix.pureStateDensity v) := by
  let w : EuclideanSpace ℂ (Fin d × Fin d) := WithLp.toLp 2 fun p ↦ v.ofLp p.1 * v.ofLp p.2
  have hw_sq : ‖w‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [w, Fintype.sum_prod_type, norm_mul, mul_pow]
    have hprod : (∑ i : Fin d, ∑ j : Fin d, ‖v.ofLp i‖ ^ 2 * ‖v.ofLp j‖ ^ 2) =
        (∑ i : Fin d, ‖v.ofLp i‖ ^ 2) * (∑ j : Fin d, ‖v.ofLp j‖ ^ 2) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
    rw [hprod, ← EuclideanSpace.norm_sq_eq, hv, one_pow, mul_one]
  have hw : ‖w‖ = 1 := (sq_eq_one_iff.mp hw_sq).resolve_right (by linarith [norm_nonneg w])
  refine isPureState_iff.mpr ⟨w, hw, ?_⟩
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  simp only [Matrix.kroneckerMap_apply, Matrix.pureStateDensity_apply, w, star_mul]
  ring

private lemma isMatrixMajorizedBy_three_terms {d : ℕ} [NeZero d]
    {M ψ₁ ψ₂ : Matrix (Fin d) (Fin d) ℂ}
    (hM : M.PosSemidef) (hψ₁ : IsPureState ψ₁) (hψ₂ : IsPureState ψ₂)
    {vM : EuclideanSpace ℂ (Fin d)} (hvM : ‖vM‖ = 1)
    (heig : M *ᵥ vM.ofLp = (sortedEigenvalues hM.isHermitian 0 : ℂ) • vM.ofLp)
    {p : Finset (Fin 2) → ℝ} (hp : ∀ J : Finset (Fin 2), 0 ≤ p J) :
    IsMatrixMajorizedBy
      (p ∅ • (M ⊗ₖ M) + p {0} • (ψ₁ ⊗ₖ M) + p {1} • (M ⊗ₖ ψ₂))
      (p ∅ • (M ⊗ₖ M) + p {0} • (Matrix.pureStateDensity vM ⊗ₖ M) +
        p {1} • (M ⊗ₖ Matrix.pureStateDensity vM)) := by
  have hψ₁_psd : ψ₁.PosSemidef := posSemidef_of_isPureState hψ₁
  have hψ₂_psd : ψ₂.PosSemidef := posSemidef_of_isPureState hψ₂
  let B₁ := p ∅ • M + p {0} • ψ₁
  let B₂ := p {1} • M
  have hB₁_psd : B₁.PosSemidef := (hM.smul (hp ∅)).add (hψ₁_psd.smul (hp {0}))
  have hB₂_psd : B₂.PosSemidef := hM.smul (hp {1})
  have hL_eq : p ∅ • (M ⊗ₖ M) + p {0} • (ψ₁ ⊗ₖ M) + p {1} • (M ⊗ₖ ψ₂) =
      B₁ ⊗ₖ M + B₂ ⊗ₖ ψ₂ := by
    simp [B₁, B₂, Matrix.add_kronecker, Matrix.smul_kronecker]
  have hstep1 := sep_fan_majorization hB₁_psd hB₂_psd hM hψ₂_psd
  rw [← hL_eq] at hstep1
  obtain ⟨U, hU, hUM, hUP⟩ :=
    exists_unitary_alignmentMap_and_pureStateDensity hM.isHermitian hvM heig
  have hU_pure : alignmentMap ψ₂ = U * Matrix.pureStateDensity vM * Uᴴ := by
    rw [hUP, alignmentMap_eq_of_isPureState hψ₂]
  let W : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ := (1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ U
  have hW : W ∈ Matrix.unitaryGroup (Fin d × Fin d) ℂ := by
    have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, mul_one, hUU, Matrix.one_kronecker_one]
  have hW_conj : ∀ X Y : Matrix (Fin d) (Fin d) ℂ,
      W * (X ⊗ₖ Y) * Wᴴ = X ⊗ₖ (U * Y * Uᴴ) := fun X Y ↦ by
    simp [W, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
  let M₁ := alignmentMap B₁ ⊗ₖ M + alignmentMap B₂ ⊗ₖ Matrix.pureStateDensity vM
  have hWM₁ : W * M₁ * Wᴴ =
      alignmentMap B₁ ⊗ₖ alignmentMap M + alignmentMap B₂ ⊗ₖ alignmentMap ψ₂ := by
    simp only [M₁, Matrix.mul_add, Matrix.add_mul, hW_conj, hUM, hU_pure]
  have hstep2 : IsMatrixMajorizedBy
      (p ∅ • (M ⊗ₖ M) + p {0} • (ψ₁ ⊗ₖ M) + p {1} • (M ⊗ₖ ψ₂)) M₁ :=
    isMatrixMajorizedBy_trans hstep1 <| by
      rw [← hWM₁]
      exact isMatrixMajorizedBy_unitary_conj_left hW
        (((isHermitian_alignmentMap B₁).kronecker hM.isHermitian).add
          ((isHermitian_alignmentMap B₂).kronecker (Matrix.pureStateDensity_isHermitian vM)))
  let lam0 : ℝ := sortedEigenvalues hM.isHermitian 0
  have hlam0 : 0 ≤ lam0 := sortedEigenvalues_nonneg_of_posSemidef hM 0
  have hM_split : M = remState M hM vM + lam0 • Matrix.pureStateDensity vM := by
    simpa [lam0, RCLike.real_smul_eq_coe_smul] using
      eq_remState_add_smul_pureStateDensity M hM vM
  have hM₁_split : M₁ =
      alignmentMap B₁ ⊗ₖ remState M hM vM +
        (lam0 • alignmentMap B₁ + alignmentMap B₂) ⊗ₖ Matrix.pureStateDensity vM := by
    dsimp only [M₁]
    conv_lhs => rw [hM_split]
    rw [Matrix.kronecker_add, Matrix.kronecker_smul, Matrix.add_kronecker, Matrix.smul_kronecker]
    abel
  let B₁_tgt := p ∅ • alignmentMap M + p {0} • alignmentMap (Matrix.pureStateDensity vM)
  have hB₁_tgt_maj : IsMatrixMajorizedBy B₁ B₁_tgt := by
    have hky := kyFan_majorization_conic hM.isHermitian hψ₁_psd.isHermitian (hp ∅) (hp {0})
    have halign_p1 : alignmentMap ψ₁ = alignmentMap (Matrix.pureStateDensity vM) := by
      rw [alignmentMap_eq_of_isPureState hψ₁, alignmentMap_pureStateDensity_eq hvM]
    simpa [B₁, B₁_tgt, halign_p1] using hky
  have hB₁_maj : IsMatrixMajorizedBy (alignmentMap B₁) B₁_tgt :=
    isMatrixMajorizedBy_trans (isMatrixMajorizedBy_alignmentMap_left hB₁_psd.isHermitian)
      hB₁_tgt_maj
  have hB₂_maj : IsMatrixMajorizedBy
      (lam0 • alignmentMap B₁ + alignmentMap B₂) (lam0 • B₁_tgt + alignmentMap B₂) := by
    have h1 := isMatrixMajorizedBy_alignmentMap_add_right
      (isMatrixMajorizedBy_smul_of_nonneg hB₁_tgt_maj hlam0) hB₂_psd.isHermitian
    rw [alignmentMap_smul_of_nonneg hB₁_psd.isHermitian hlam0] at h1
    have hfix : alignmentMap (lam0 • B₁_tgt) = lam0 • B₁_tgt := by
      rw [show lam0 • B₁_tgt = (lam0 * p ∅) • alignmentMap M +
          (lam0 * p {0}) • alignmentMap (Matrix.pureStateDensity vM)
        by simp [B₁_tgt, smul_add, smul_smul]]
      exact alignmentMap_comb_alignmentMap_eq hM.isHermitian hvM
        (mul_nonneg hlam0 (hp ∅)) (mul_nonneg hlam0 (hp {0}))
    rwa [← hfix]
  let M₂ := B₁_tgt ⊗ₖ remState M hM vM +
    (lam0 • B₁_tgt + alignmentMap B₂) ⊗ₖ Matrix.pureStateDensity vM
  have hstep3 : IsMatrixMajorizedBy M₁ M₂ := by
    rw [hM₁_split]
    exact isMatrixMajorizedBy_remState_add_pureStateDensity hM hvM heig hB₁_maj hB₂_maj
  let R₁ := p ∅ • M + p {0} • Matrix.pureStateDensity vM
  let W₁ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ := U ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)
  have hW₁ : W₁ ∈ Matrix.unitaryGroup (Fin d × Fin d) ℂ := by
    have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, hUU, mul_one, Matrix.one_kronecker_one]
  have hW₁_conj : ∀ X Y : Matrix (Fin d) (Fin d) ℂ,
      W₁ * (X ⊗ₖ Y) * W₁ᴴ = (U * X * Uᴴ) ⊗ₖ Y := fun X Y ↦ by
    simp [W₁, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
  have hUR₁ : U * R₁ * Uᴴ = B₁_tgt := by
    simp only [R₁, B₁_tgt, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul, hUM, hUP, alignmentMap_pureStateDensity_eq hvM]
  have hUB₂ : U * B₂ * Uᴴ = alignmentMap B₂ := by
    rw [alignmentMap_smul_of_nonneg hM.isHermitian (hp {1})]
    simp only [B₂, Matrix.mul_smul, Matrix.smul_mul, hUM]
  let R₃ := p ∅ • (M ⊗ₖ M) + p {0} • (Matrix.pureStateDensity vM ⊗ₖ M) +
    p {1} • (M ⊗ₖ Matrix.pureStateDensity vM)
  have hR₃_split : R₃ = R₁ ⊗ₖ remState M hM vM +
      (lam0 • R₁ + B₂) ⊗ₖ Matrix.pureStateDensity vM := by
    have h1 : R₁ ⊗ₖ remState M hM vM + (lam0 • R₁ + B₂) ⊗ₖ Matrix.pureStateDensity vM =
        R₁ ⊗ₖ M + B₂ ⊗ₖ Matrix.pureStateDensity vM := by
      conv_lhs => rhs; rw [Matrix.add_kronecker, Matrix.smul_kronecker]
      conv_rhs => lhs; rw [hM_split, Matrix.kronecker_add, Matrix.kronecker_smul]
      abel
    rw [h1]
    simp [R₃, R₁, B₂, Matrix.add_kronecker, Matrix.smul_kronecker]
  have hW₁R₃ : W₁ * R₃ * W₁ᴴ = M₂ := by
    rw [hR₃_split]
    simp only [M₂, Matrix.mul_add, Matrix.add_mul, hW₁_conj, hUR₁]
    congr 2
    simp only [Matrix.mul_smul, Matrix.smul_mul]
    rw [hUR₁, hUB₂]
  have hR₃_herm : R₃.IsHermitian :=
    (((isHermitian_real_smul_gen (hM.isHermitian.kronecker hM.isHermitian) (p ∅)).add
      (isHermitian_real_smul_gen
        ((Matrix.pureStateDensity_isHermitian vM).kronecker hM.isHermitian) (p {0}))).add
      (isHermitian_real_smul_gen
        (hM.isHermitian.kronecker (Matrix.pureStateDensity_isHermitian vM)) (p {1})))
  have hstep4 : IsMatrixMajorizedBy M₂ R₃ :=
    hW₁R₃ ▸ isMatrixMajorizedBy_unitary_conj_left hW₁ hR₃_herm
  exact isMatrixMajorizedBy_trans hstep2 (isMatrixMajorizedBy_trans hstep3 hstep4)

/-- Two-letter spin alignment majorization (`prop: spin alignment n=2`, `maj: n=2`,
`main.tex:756-763`): for any positive semidefinite `M` on `ℂ^d`, unit top eigenvector `vM` of
`M`, nonnegative subset weights `p : Finset (Fin 2) → ℝ`, and pure states `ψ₁, ψ₂, ψ₁₂`,
`∑_{J ⊆ {0, 1}} p_J ψ_J ⊗ M^{⊗ J^c} ⪯ ∑_{J ⊆ {0, 1}} p_J (v_M v_M^*)^{⊗ J} ⊗ M^{⊗ J^c}`. -/
theorem spin_alignment_n2 {d : ℕ} [NeZero d]
    {M ψ₁ ψ₂ : Matrix (Fin d) (Fin d) ℂ}
    {ψ₁₂ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    {vM : EuclideanSpace ℂ (Fin d)} {p : Finset (Fin 2) → ℝ}
    (hM : M.PosSemidef) (hψ₁ : IsPureState ψ₁) (hψ₂ : IsPureState ψ₂) (hψ₁₂ : IsPureState ψ₁₂)
    (hvM : ‖vM‖ = 1)
    (heig : M *ᵥ vM.ofLp = (sortedEigenvalues hM.isHermitian 0 : ℂ) • vM.ofLp)
    (hp : ∀ J : Finset (Fin 2), 0 ≤ p J) :
    IsMatrixMajorizedBy (spinAlignmentTwo M ψ₁ ψ₂ ψ₁₂ p) (alignedSpinMixtureTwo M vM p) := by
  have : NeZero (d * d) := NeZero.mul
  let e : Fin d × Fin d ≃ Fin (d * d) := finProdFinEquiv
  let L₃ := p ∅ • (M ⊗ₖ M) + p {0} • (ψ₁ ⊗ₖ M) + p {1} • (M ⊗ₖ ψ₂)
  let R₃ := p ∅ • (M ⊗ₖ M) + p {0} • (Matrix.pureStateDensity vM ⊗ₖ M) +
    p {1} • (M ⊗ₖ Matrix.pureStateDensity vM)
  let P₁₂ := Matrix.pureStateDensity vM ⊗ₖ Matrix.pureStateDensity vM
  let L₃' := L₃.reindex e e
  let R₃' := R₃.reindex e e
  let Q' := (p {0, 1} • ψ₁₂).reindex e e
  let P' := (p {0, 1} • P₁₂).reindex e e
  have hψ₁_psd : ψ₁.PosSemidef := posSemidef_of_isPureState hψ₁
  have hψ₂_psd : ψ₂.PosSemidef := posSemidef_of_isPureState hψ₂
  have hψ₁₂_psd : ψ₁₂.PosSemidef := posSemidef_of_isPureState hψ₁₂
  have hL₃_herm : L₃.IsHermitian :=
    (((isHermitian_real_smul_gen (hM.isHermitian.kronecker hM.isHermitian) (p ∅)).add
      (isHermitian_real_smul_gen (hψ₁_psd.isHermitian.kronecker hM.isHermitian) (p {0}))).add
      (isHermitian_real_smul_gen (hM.isHermitian.kronecker hψ₂_psd.isHermitian) (p {1})))
  have hR₃_herm : R₃.IsHermitian :=
    (((isHermitian_real_smul_gen (hM.isHermitian.kronecker hM.isHermitian) (p ∅)).add
      (isHermitian_real_smul_gen
        ((Matrix.pureStateDensity_isHermitian vM).kronecker hM.isHermitian) (p {0}))).add
      (isHermitian_real_smul_gen
        (hM.isHermitian.kronecker (Matrix.pureStateDensity_isHermitian vM)) (p {1})))
  have hL₃'_herm : L₃'.IsHermitian := hL₃_herm.reindex e
  have hR₃'_herm : R₃'.IsHermitian := hR₃_herm.reindex e
  have hQ'_herm : Q'.IsHermitian :=
    (isHermitian_real_smul_gen hψ₁₂_psd.isHermitian (p {0, 1})).reindex e
  have hP₁₂_pure : IsPureState P₁₂ := isPureState_kronecker_pureStateDensity hvM
  have hP₁₂_psd : P₁₂.PosSemidef := posSemidef_of_isPureState hP₁₂_pure
  have hP'_herm : P'.IsHermitian :=
    (isHermitian_real_smul_gen hP₁₂_psd.isHermitian (p {0, 1})).reindex e
  have hLHS_re : (spinAlignmentTwo M ψ₁ ψ₂ ψ₁₂ p).reindex e e = L₃' + Q' := by
    rw [spinAlignmentTwo_def]; ext i j; rfl
  have hRHS_re : (alignedSpinMixtureTwo M vM p).reindex e e = R₃' + P' := by
    rw [alignedSpinMixtureTwo_def, spinAlignmentTwo_def]; ext i j; rfl
  rw [← isMatrixMajorizedBy_reindex_iff e, hLHS_re, hRHS_re]
  have hstep1 : IsMatrixMajorizedBy (L₃' + Q') (alignmentMap L₃' + alignmentMap Q') :=
    kyFan_majorization hL₃'_herm hQ'_herm
  have hQ'_eq : Q' = p {0, 1} • (ψ₁₂.reindex e e) := by
    ext i j; simp [Q', Matrix.reindex_apply]
  have hP'_eq : P' = p {0, 1} • (P₁₂.reindex e e) := by
    ext i j; simp [P', Matrix.reindex_apply]
  have halign_QP : alignmentMap Q' = alignmentMap P' := by
    have hQe : (ψ₁₂.reindex e e).IsHermitian := hψ₁₂_psd.isHermitian.reindex e
    have hPe : (P₁₂.reindex e e).IsHermitian := hP₁₂_psd.isHermitian.reindex e
    rw [hQ'_eq, hP'_eq, alignmentMap_smul_of_nonneg hQe (hp {0, 1}),
      alignmentMap_smul_of_nonneg hPe (hp {0, 1}),
      alignmentMap_eq_of_isPureState (isPureState_reindex e hψ₁₂),
      alignmentMap_eq_of_isPureState (isPureState_reindex e hP₁₂_pure)]
  have hL₃R₃' : IsMatrixMajorizedBy L₃' R₃' :=
    (isMatrixMajorizedBy_reindex_iff e L₃ R₃).mpr
      (isMatrixMajorizedBy_three_terms hM hψ₁ hψ₂ hvM heig hp)
  have hstep2 : IsMatrixMajorizedBy
      (alignmentMap L₃' + alignmentMap Q') (alignmentMap R₃' + alignmentMap P') := by
    rw [halign_QP]
    exact isMatrixMajorizedBy_alignmentMap_add_right hL₃R₃' hP'_herm
  obtain ⟨v, hv0, hv_orth, hv_M, hv_P⟩ := exists_spectralFlag_vec_zero_eq hM.isHermitian hvM heig
  let lam : Fin d → ℝ := sortedEigenvalues hM.isHermitian
  let δ : Fin d → ℝ := fun i ↦ if i = 0 then 1 else 0
  let ν : Fin d × Fin d → ℝ := fun q ↦
    p ∅ * (lam q.1 * lam q.2) + p {0} * (δ q.1 * lam q.2) + p {1} * (lam q.1 * δ q.2)
  have hlam_nn : ∀ i : Fin d, 0 ≤ lam i := sortedEigenvalues_nonneg_of_posSemidef hM
  have hlam_le0 : ∀ i : Fin d, lam i ≤ lam 0 := fun i ↦
    sortedEigenvalues_antitone hM.isHermitian (Fin.zero_le i)
  have hδ_nn : ∀ i : Fin d, 0 ≤ δ i := fun i ↦ by by_cases hi : i = 0 <;> simp [δ, hi]
  have hδ_le0 : ∀ i : Fin d, δ i ≤ δ 0 := fun i ↦ by by_cases hi : i = 0 <;> simp [δ, hi]
  have hν_le0 : ∀ q : Fin d × Fin d, ν q ≤ ν (0, 0) := fun q ↦ by
    dsimp only [ν]
    have h1 : lam q.1 * lam q.2 ≤ lam 0 * lam 0 :=
      mul_le_mul (hlam_le0 q.1) (hlam_le0 q.2) (hlam_nn q.2) (hlam_nn 0)
    have h2 : δ q.1 * lam q.2 ≤ δ 0 * lam 0 :=
      mul_le_mul (hδ_le0 q.1) (hlam_le0 q.2) (hlam_nn q.2) (hδ_nn 0)
    have h3 : lam q.1 * δ q.2 ≤ lam 0 * δ 0 :=
      mul_le_mul (hlam_le0 q.1) (hδ_le0 q.2) (hδ_nn q.2) (hlam_nn 0)
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left h1 (hp ∅))
      (mul_le_mul_of_nonneg_left h2 (hp {0}))) (mul_le_mul_of_nonneg_left h3 (hp {1}))
  let key : Fin (d * d) → OrderDual ℝ ×ₗ Fin d ×ₗ Fin d := fun k ↦
    let q := e.symm k
    toLex (OrderDual.toDual (ν q), toLex q)
  let τ : Equiv.Perm (Fin (d * d)) := Tuple.sort key
  let σ : Fin (d * d) ≃ Fin d × Fin d := τ.trans e.symm
  have hσ_anti : Antitone (fun k : Fin (d * d) ↦ ν (σ k)) := fun k₁ k₂ hk ↦ by
    have hle : key (τ k₁) ≤ key (τ k₂) := Tuple.monotone_sort key hk
    rcases Prod.Lex.le_iff.mp hle with hlt | ⟨heq, _⟩
    · exact le_of_lt hlt
    · exact le_of_eq (congrArg OrderDual.ofDual heq).symm
  have hσ0 : σ 0 = (0, 0) := by
    let k₀ : Fin (d * d) := σ.symm (0, 0)
    have hτk₀ : e.symm (τ k₀) = (0, 0) := σ.apply_symm_apply (0, 0)
    have hkey_le : key (τ k₀) ≤ key (τ 0) := by
      change toLex (OrderDual.toDual (ν (e.symm (τ k₀))), toLex (e.symm (τ k₀))) ≤
        toLex (OrderDual.toDual (ν (e.symm (τ 0))), toLex (e.symm (τ 0)))
      rw [hτk₀]
      have hν0 : OrderDual.toDual (ν (0, 0)) ≤ OrderDual.toDual (ν (e.symm (τ 0))) :=
        hν_le0 (e.symm (τ 0))
      rcases lt_or_eq_of_le hν0 with hlt | heq
      · exact Prod.Lex.toLex_le_toLex.mpr (Or.inl hlt)
      · exact Prod.Lex.toLex_le_toLex.mpr
          (Or.inr ⟨heq, Prod.Lex.toLex_le_toLex.mpr <| by
            rcases lt_or_eq_of_le (Fin.zero_le (e.symm (τ 0)).1) with h1 | h1
            · exact Or.inl h1
            · exact Or.inr ⟨h1, Fin.zero_le _⟩⟩)
    have hkey_ge : key (τ 0) ≤ key (τ k₀) := Tuple.monotone_sort key (Fin.zero_le k₀)
    have hkey_eq : key (τ 0) = key (τ k₀) := le_antisymm hkey_ge hkey_le
    have hq_eq : toLex (e.symm (τ 0)) = toLex (e.symm (τ k₀)) :=
      congrArg (fun x ↦ (ofLex x).2) hkey_eq
    simpa [σ, hτk₀] using congrArg ofLex hq_eq
  let w : Fin (d * d) → EuclideanSpace ℂ (Fin (d * d)) := fun k ↦ vecKron (v (σ k).1) (v (σ k).2)
  have hw_orth : Orthonormal ℂ w :=
    (orthonormal_vecKron hv_orth hv_orth).comp σ σ.injective
  have hw_R₃ : ∀ k : Fin (d * d), R₃' *ᵥ (w k).ofLp = (ν (σ k) : ℂ) • (w k).ofLp := fun k ↦ by
    have hre : R₃' =
        p ∅ • ((M ⊗ₖ M).reindex e e) +
          p {0} • ((Matrix.pureStateDensity vM ⊗ₖ M).reindex e e) +
          p {1} • ((M ⊗ₖ Matrix.pureStateDensity vM).reindex e e) := by
      ext a b; rfl
    have h1 := mulVec_reindex_kronecker_vecKron_of_eigenvector (hv_M (σ k).1) (hv_M (σ k).2)
    have h2 := mulVec_reindex_kronecker_vecKron_of_eigenvector (hv_P (σ k).1) (hv_M (σ k).2)
    have h3 := mulVec_reindex_kronecker_vecKron_of_eigenvector (hv_M (σ k).1) (hv_P (σ k).2)
    rw [hre, Matrix.add_mulVec, Matrix.add_mulVec, RCLike.real_smul_eq_coe_smul (K := ℂ),
      RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.real_smul_eq_coe_smul (K := ℂ),
      Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec]
    change (p ∅ : ℂ) • ((M ⊗ₖ M).reindex finProdFinEquiv finProdFinEquiv *ᵥ (w k).ofLp) +
        (p {0} : ℂ) •
          ((Matrix.pureStateDensity vM ⊗ₖ M).reindex
            finProdFinEquiv finProdFinEquiv *ᵥ (w k).ofLp) +
        (p {1} : ℂ) •
          ((M ⊗ₖ Matrix.pureStateDensity vM).reindex
            finProdFinEquiv finProdFinEquiv *ᵥ (w k).ofLp) =
      (ν (σ k) : ℂ) • (w k).ofLp
    rw [h1, h2, h3]
    simp only [ν, lam, δ, Complex.ofReal_add, Complex.ofReal_mul]
    ext t; simp [w, smul_eq_mul]; ring
  have hσ_iff : ∀ k : Fin (d * d), σ k = (0, 0) ↔ k = 0 := fun k ↦
    ⟨fun h ↦ σ.injective (h.trans hσ0.symm), fun h ↦ h ▸ hσ0⟩
  have hw_P' : ∀ k : Fin (d * d),
      P' *ᵥ (w k).ofLp = ((if k = 0 then p {0, 1} else 0 : ℝ) : ℂ) • (w k).ofLp := fun k ↦ by
    have h1 := mulVec_reindex_kronecker_vecKron_of_eigenvector (hv_P (σ k).1) (hv_P (σ k).2)
    rw [hP'_eq, RCLike.real_smul_eq_coe_smul (K := ℂ), Matrix.smul_mulVec]
    change (p {0, 1} : ℂ) •
        ((Matrix.pureStateDensity vM ⊗ₖ Matrix.pureStateDensity vM).reindex
          finProdFinEquiv finProdFinEquiv *ᵥ (w k).ofLp) = _
    rw [h1]
    by_cases hk : k = 0
    · subst hk; simp [hσ0, w]
    · have hne : σ k ≠ (0, 0) := fun h ↦ hk ((hσ_iff k).mp h)
      have hcases : (σ k).1 ≠ 0 ∨ (σ k).2 ≠ 0 := by
        by_contra h
        push Not at h
        exact hne (Prod.ext h.1 h.2)
      rcases hcases with h1 | h2
      · simp [hk, h1]
      · simp [hk, h2]
  have hR₃'_spec : sortedEigenvalues hR₃'_herm = fun k ↦ ν (σ k) :=
    sortedEigenvalues_eq_of_orthonormal_eigenvectors hR₃'_herm hw_orth hσ_anti hw_R₃
  have hP'_spec : sortedEigenvalues hP'_herm = fun k ↦ if k = 0 then p {0, 1} else 0 :=
    sortedEigenvalues_eq_of_orthonormal_eigenvectors hP'_herm hw_orth (fun i j hij ↦ by
      by_cases hj : j = 0
      · subst hj; rw [le_antisymm hij (Fin.zero_le i)]
      · by_cases hi : i = 0 <;> simp [hi, hj, hp {0, 1}]) hw_P'
  have hsum_eq : sortedEigenvalues (hR₃'_herm.add hP'_herm) =
      sortedEigenvalues hR₃'_herm + sortedEigenvalues hP'_herm :=
    (sortedEigenvalues_add_eq_iff_exists_orthonormal hR₃'_herm hP'_herm).mpr
      ⟨w, hw_orth, fun k ↦ ⟨by rw [hR₃'_spec]; exact hw_R₃ k, by rw [hP'_spec]; exact hw_P' k⟩⟩
  have hstep3 : IsMatrixMajorizedBy (alignmentMap R₃' + alignmentMap P') (R₃' + P') := by
    rw [isMatrixMajorizedBy_iff_of_isHermitian
        ((isHermitian_alignmentMap R₃').add (isHermitian_alignmentMap P'))
        (hR₃'_herm.add hP'_herm),
      sortedEigenvalues_alignmentMap_add hR₃'_herm hP'_herm, hsum_eq]
    exact TauCeti.MajorizedBy.refl _
  exact isMatrixMajorizedBy_trans hstep1 (isMatrixMajorizedBy_trans hstep2 hstep3)

/-- Two-letter spin alignment entropy inequality (`eq: align entropy` at `n = 2`,
`main.tex:80-85`). -/
theorem spin_alignment_n2_entropy {d : ℕ} [NeZero d]
    {M ψ₁ ψ₂ : Matrix (Fin d) (Fin d) ℂ}
    {ψ₁₂ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    {vM : EuclideanSpace ℂ (Fin d)} {p : Finset (Fin 2) → ℝ}
    (hM : M.PosSemidef) (hψ₁ : IsPureState ψ₁) (hψ₂ : IsPureState ψ₂) (hψ₁₂ : IsPureState ψ₁₂)
    (hvM : ‖vM‖ = 1)
    (heig : M *ᵥ vM.ofLp = (sortedEigenvalues hM.isHermitian 0 : ℂ) • vM.ofLp)
    (hp : ∀ J : Finset (Fin 2), 0 ≤ p J) :
    (alignedSpinMixtureTwo M vM p).vonNeumannEntropyTwo ≤
      (spinAlignmentTwo M ψ₁ ψ₂ ψ₁₂ p).vonNeumannEntropyTwo := by
  have hψ₁_psd : ψ₁.PosSemidef := posSemidef_of_isPureState hψ₁
  have hψ₂_psd : ψ₂.PosSemidef := posSemidef_of_isPureState hψ₂
  have hψ₁₂_psd : ψ₁₂.PosSemidef := posSemidef_of_isPureState hψ₁₂
  have hP_psd : (Matrix.pureStateDensity vM).PosSemidef := Matrix.pureStateDensity_posSemidef vM
  have hLHS_psd : (spinAlignmentTwo M ψ₁ ψ₂ ψ₁₂ p).PosSemidef := by
    rw [spinAlignmentTwo_def]
    exact ((((posSemidef_kronecker hM hM).smul (hp ∅)).add
      ((posSemidef_kronecker hψ₁_psd hM).smul (hp {0}))).add
      ((posSemidef_kronecker hM hψ₂_psd).smul (hp {1}))).add
      (hψ₁₂_psd.smul (hp {0, 1}))
  have hRHS_psd : (alignedSpinMixtureTwo M vM p).PosSemidef := by
    rw [alignedSpinMixtureTwo_def, spinAlignmentTwo_def]
    exact ((((posSemidef_kronecker hM hM).smul (hp ∅)).add
      ((posSemidef_kronecker hP_psd hM).smul (hp {0}))).add
      ((posSemidef_kronecker hM hP_psd).smul (hp {1}))).add
      ((posSemidef_kronecker hP_psd hP_psd).smul (hp {0, 1}))
  exact vonNeumannEntropyTwo_le_of_isMatrixMajorizedBy hLHS_psd hRHS_psd
    (spin_alignment_n2 hM hψ₁ hψ₂ hψ₁₂ hvM heig hp)

/-- Two-letter additivity of the coherent information of any platypus channel
(`cor: platypus channel additivity`, `main.tex:804-807`):
`I^{(coh)}(M^{⊗ 2}) = 2 I^{(coh)}(M)`. -/
theorem platypus_channel_additivity {d : ℕ} [NeZero d]
    {N : StinespringChannel (Fin (d + 1)) (Fin (d + 1)) (Fin d)}
    (hN : IsPlatypusChannel N) :
    coherentInfo N.tensorTwo = 2 * coherentInfo N := by
  obtain ⟨s, hs, rfl⟩ := isPlatypusChannel_iff.mp hN
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ s Finset.univ_nonempty
  have hi₀' : ∀ i : Fin d, s i ≤ s i₀ := fun i ↦ hi₀ i (Finset.mem_univ i)
  have hnorm : ‖(EuclideanSpace.single i₀ (1 : ℂ))‖ = 1 := by simp
  exact le_antisymm
    (platypus_coherentInfo_tensorTwo_le_of_spinAlignment s hs i₀
      fun ψ₁ ψ₂ ψ₁₂ p hψ₁ hψ₂ hψ₁₂ hp _ ↦
        spin_alignment_n2_entropy (posSemidef_platypusAssociatedState hs) hψ₁ hψ₂ hψ₁₂
          hnorm (mulVec_platypusAssociatedState_single hs hi₀') hp)
    (coherentInfo_tensorTwo_ge (platypusChannel s hs))

/-- Concrete non-degenerate joint satisfiability check for `spin_alignment_n2` and
`spin_alignment_n2_entropy` using a non-degenerate density matrix `M` and non-commuting pure
states on `ℂ²`. -/
theorem exists_spin_alignment_n2_nontrivial :
    ∃ (M ψ : Matrix (Fin 2) (Fin 2) ℂ)
      (ψ₁₂ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
      (vM : EuclideanSpace ℂ (Fin 2)) (p : Finset (Fin 2) → ℝ)
      (hM : M.IsDensityMatrix),
      IsPureState ψ ∧ IsPureState ψ₁₂ ∧ ψ * M ≠ M * ψ ∧
      ‖vM‖ = 1 ∧
      M *ᵥ vM.ofLp = (sortedEigenvalues hM.posSemidef.isHermitian 0 : ℂ) • vM.ofLp ∧
      (∀ J : Finset (Fin 2), 0 < p J) ∧ (∑ J : Finset (Fin 2), p J = 1) ∧
      IsMatrixMajorizedBy (spinAlignmentTwo M ψ ψ ψ₁₂ p) (alignedSpinMixtureTwo M vM p) ∧
      (alignedSpinMixtureTwo M vM p).vonNeumannEntropyTwo ≤
        (spinAlignmentTwo M ψ ψ ψ₁₂ p).vonNeumannEntropyTwo := by
  let s : Fin 2 → ℝ := ![3 / 4, 1 / 4]
  have hs : IsPlatypusWeight s := isPlatypusWeight_iff.mpr
    ⟨fun i ↦ by fin_cases i <;> norm_num [s],
     by simp [Fin.sum_univ_two, s]; norm_num⟩
  let M : Matrix (Fin 2) (Fin 2) ℂ := platypusAssociatedState s
  have hM_dens : M.IsDensityMatrix := isDensityMatrix_platypusAssociatedState hs
  let vM : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  have hvM : ‖vM‖ = 1 := by simp [vM]
  have heig : M *ᵥ vM.ofLp = (sortedEigenvalues hM_dens.posSemidef.isHermitian 0 : ℂ) • vM.ofLp :=
    mulVec_platypusAssociatedState_single hs (fun i ↦ by fin_cases i <;> norm_num [s])
  let r2 : ℝ := (Real.sqrt 2)⁻¹
  let u : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![(r2 : ℂ), (r2 : ℂ)]
  have hr2 : r2 ^ 2 = 1 / 2 := by
    dsimp [r2]; rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hu_sq : ‖u‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
    linarith
  have hu : ‖u‖ = 1 := (sq_eq_one_iff.mp hu_sq).resolve_right (by linarith [norm_nonneg u])
  let ψ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.pureStateDensity u
  have hψ : IsPureState ψ := isPureState_iff.mpr ⟨u, hu, rfl⟩
  let ψ₁₂ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := ψ ⊗ₖ ψ
  have hψ₁₂ : IsPureState ψ₁₂ := isPureState_kronecker_pureStateDensity hu
  have hcomm : ψ * M ≠ M * ψ := by
    intro h
    have h01 := congrFun (congrFun h 0) 1
    have h01' : (r2 : ℂ) * (r2 : ℂ) * 4⁻¹ = (3 / 4 : ℂ) * ((r2 : ℂ) * (r2 : ℂ)) := by
      simpa [ψ, M, platypusAssociatedState_def, s, u, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.pureStateDensity_apply] using h01
    have hr2c : (r2 : ℂ) * (r2 : ℂ) = 1 / 2 := by
      rw [← sq, ← Complex.ofReal_pow, hr2]
      norm_num
    rw [hr2c] at h01'
    norm_num at h01'
  let p : Finset (Fin 2) → ℝ := fun _ ↦ 1 / 4
  have hp_pos : ∀ J : Finset (Fin 2), 0 < p J := fun _ ↦ by norm_num [p]
  have hp_nn : ∀ J : Finset (Fin 2), 0 ≤ p J := fun J ↦ le_of_lt (hp_pos J)
  have hp_sum : ∑ J : Finset (Fin 2), p J = 1 := by
    simp [p, Finset.sum_const, Finset.card_univ]
  exact ⟨M, ψ, ψ₁₂, vM, p, hM_dens, hψ, hψ₁₂, hcomm, hvM, heig, hp_pos, hp_sum,
    spin_alignment_n2 hM_dens.posSemidef hψ hψ hψ₁₂ hvM heig hp_nn,
    spin_alignment_n2_entropy hM_dens.posSemidef hψ hψ hψ₁₂ hvM heig hp_nn⟩

/-- Concrete non-degenerate joint satisfiability check for `platypus_channel_additivity` on `ℂ³`
with non-`0`-maximal weight vector `s = ![1 / 3, 2 / 3]`. -/
theorem exists_platypus_channel_additivity_nontrivial :
    ∃ (N : StinespringChannel (Fin 3) (Fin 3) (Fin 2)) (s : Fin 2 → ℝ)
      (hs : IsPlatypusWeight s),
      s 0 < s 1 ∧ N = platypusChannel s hs ∧ IsPlatypusChannel N ∧
        coherentInfo N.tensorTwo = 2 * coherentInfo N := by
  let s : Fin 2 → ℝ := ![1 / 3, 2 / 3]
  have hs : IsPlatypusWeight s := isPlatypusWeight_iff.mpr
    ⟨fun i ↦ by fin_cases i <;> norm_num [s],
     by simp [Fin.sum_univ_two, s]; norm_num⟩
  let N := platypusChannel s hs
  have hN : IsPlatypusChannel N := isPlatypusChannel_iff.mpr ⟨s, hs, rfl⟩
  exact ⟨N, s, hs, by norm_num [s], rfl, hN, platypus_channel_additivity hN⟩

end SpinAlignmentTwo

end Papers.arxiv_2410_18254
