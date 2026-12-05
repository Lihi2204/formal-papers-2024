module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng Wang, Shi-Hao Li, Kang-Ya Lu,
   Jian-Qing Sun, "Discrete non-commutative hungry Toda lattice and its application in matrix
   computation", arXiv:2404.13492, https://arxiv.org/abs/2404.13492. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2404.13492/README.md.
-/

public import Papers.arxiv_2404_13492.BlockLU
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Convergence of the Generalized Block qd-Algorithm

This module formalizes the asymptotic convergence theory of the finite non-commutative hungry
Toda-II lattice and its generalized block qd-algorithm from `arXiv:2404.13492v1` over any
`RCLike` scalar field `𝕜` (`ℝ` or `ℂ`):

1. **Non-vanishing of the first `(n - 1) * p` eigenvalues**: whenever the initial flattened
   spectral matrix `𝒥_n^(0)` is diagonalizable with eigenvalues ordered by descending modulus,
   the superdiagonal identity blocks of `𝒥_n^(0)` force at least `(n - 1) * p` eigenvalues to be
   nonzero (`eigenvalue_ne_zero_of_blockRowIndex_succ_lt`), even if the final `p` eigenvalues
   contain zeros.
2. **Eigenvalue multiplicity blocks and equal-eigenvalue lower factor**: given `s` distinct-modulus
   eigenvalues `lam : Fin s → 𝕜` with multiplicities `η : Fin s → ℕ` summing to `n * p`, we
   construct `eigenvalueBlockCumulative`, `expandedEigenvalues`, the equal-eigenvalue unit block
   lower factor `equalEigenvalueLowerFactor` (`\tilde{L}`), its canonical `X⁻¹`-indexed wrapper
   `inverseEigenvalueLowerFactor`, and the asymptotic splitting
   `D^α L_Y = (\tilde{L} + \tilde{F}^(α)) D^α` with `\tilde{F}^(α) → 0`.
3. **Convergence under repeated and distinct eigenvalue moduli**: under unit leading principal
   block minors of `X⁻¹` and `X \tilde{L}` (reducing to `X` and `X⁻¹` when all `n * p` eigenvalues
   have strictly distinct moduli), the cumulative similarity factors `P_n^(θ α)` converge to a
   unit block lower triangular limit, `𝒥_n^(θ α) - ℛ_n(q^(θ α)) → 0`, every diagonal block
   `q_k^(θ α)` converges to a limit `q_{∞, k}` with `𝒥_n^(θ α) → ℛ_n(q_∞)`, and the characteristic
   polynomial factors as `∏ k, (q_{∞, k}).charpoly`.
4. **Joint non-vacuity witnesses**: two concrete `n = 2, p = 2, θ = 2` non-commuting block-matrix
   trajectories over `ℝ` generated for all `α : ℕ` by `generalizedBlockQdSweep`, jointly
   inhabiting all hypotheses of both main convergence theorems (including genuine multiplicity
   `η = ![1, 2, 1]` with `\tilde{L} ≠ 1`).

Note that formulating the polynomial identity `D_n^α L_Y = (\tilde{L} + \tilde{F}_n^(α)) D_n^α`
together with `eigenvalue_ne_zero_of_blockRowIndex_succ_lt` and partial-pivot uniqueness
(`eq_of_blockLU_eq_of_isUnit_init_diagBlocks`) avoids inverting the final block of `D_n`, so both
convergence theorems hold even when the smallest eigenvalue vanishes; moreover,
`hungryToda_tendsto_of_multiplicities` slightly generalizes the source statement by requiring unit
leading principal block minors only on `X_n⁻¹` and `X_n \tilde{L}` (since `X_n` itself need not be
factored separately).

## Main declarations

* `eigenvalue_ne_zero_of_blockRowIndex_succ_lt`, `eigenvalue_ne_zero_of_val_lt`: non-vanishing of
  the first `(n - 1) * p` descending-modulus eigenvalues of `𝒥_n^(0)`.
* `eigenvalueBlockCumulative`, `expandedEigenvalues`,
  `charpoly_diagonal_expandedEigenvalues`: cumulative multiplicity offsets, expanded eigenvalue
  tuple, and characteristic polynomial `∏ v, (X - C (lam v)) ^ (η v)`.
* `equalEigenvalueLowerFactor`, `inverseEigenvalueLowerFactor`, `equalEigenvalueRemainder`,
  `diagonal_pow_mul_eq_equalEigenvalueLowerFactor_add_remainder`,
  `tendsto_equalEigenvalueRemainder`: the equal-eigenvalue unit block lower factor `\tilde{L}` and
  asymptotic decomposition of `D^α L_Y`.
* `hungryToda_tendsto_of_multiplicities`: full convergence of `P_n^(θ α)`, `q_k^(θ α)`, and
  `𝒥_n^(θ α)` together with characteristic-polynomial recovery under eigenvalue multiplicities.
* `hungryToda_tendsto_of_distinct_moduli`: convergence when all `n * p` eigenvalues have strictly
  descending moduli.
* `exists_noncomm_hungryToda_distinct_moduli_witness`,
  `exists_noncomm_hungryToda_multiplicities_witness`: joint non-vacuity witnesses over `ℝ` with
  non-commuting `2 × 2` blocks generated globally by `generalizedBlockQdSweep`.

## Source correspondence

* Section 4.2, `\label{th.1}` and eq. `\eqref{limit_j1}`:
  `hungryToda_tendsto_of_distinct_moduli`,
  `exists_noncomm_hungryToda_distinct_moduli_witness`.
* Section 4.2, `\label{th.2}`, eq. `\eqref{limit_j2}`, and eq. `\eqref{iii}`:
  `eigenvalueBlockCumulative`, `expandedEigenvalues`, `equalEigenvalueLowerFactor`,
  `inverseEigenvalueLowerFactor`, `equalEigenvalueRemainder`,
  `diagonal_pow_mul_eq_equalEigenvalueLowerFactor_add_remainder`,
  `tendsto_equalEigenvalueRemainder`, `hungryToda_tendsto_of_multiplicities`,
  `exists_noncomm_hungryToda_multiplicities_witness`.
-/

public section

namespace Papers.arxiv_2404_13492

open Matrix Filter Topology OrderDual

/-! ### Non-vanishing of the first `(n - 1) * p` eigenvalues of `𝒥_n^(0)` -/

section NonzeroPrefixEigenvalues

/-- If the flattened initial spectral matrix `𝒥_n^(0)` factors as `X * diagonal d * Y` with
eigenvalue norms arranged in non-increasing order (`r ≤ c → ‖d c‖ ≤ ‖d r‖`), then every index `c`
in the first `n - 1` blocks (`(blockRowIndex n p c).val + 1 < n`) satisfies `d c ≠ 0`. -/
theorem eigenvalue_ne_zero_of_blockRowIndex_succ_lt {θ n p : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {q : ℕ → Fin n → Matrix (Fin p) (Fin p) 𝕜}
    {e : ℕ → Fin (n + 1) → Matrix (Fin p) (Fin p) 𝕜}
    {X Y : Matrix (Fin (n * p)) (Fin (n * p)) 𝕜} {d : Fin (n * p) → 𝕜}
    (hJ0 : blockToFlatAlgEquiv n p 𝕜 (finiteTodaJ θ q e 0) = X * Matrix.diagonal d * Y)
    (hanti : ∀ r c : Fin (n * p), r ≤ c → ‖d c‖ ≤ ‖d r‖)
    {c₀ : Fin (n * p)} (hc₀ : (blockRowIndex n p c₀).val + 1 < n) :
    d c₀ ≠ 0 := by
  intro hd0
  set m : ℕ := n - 1
  have hm : m + 1 = n := by omega
  have hc₀_lt : c₀.val < m * p :=
    (blockRowIndex_lt_iff_val_lt_mul c₀ m).mp (by omega)
  let rowEmb : Fin (m * p) → Fin (n * p) := fun t ↦
    let p₀ := finProdFinEquiv.symm t
    finProdFinEquiv (⟨p₀.1.val, by omega⟩, p₀.2)
  let colEmb : Fin (m * p) → Fin (n * p) := fun t ↦
    let p₀ := finProdFinEquiv.symm t
    finProdFinEquiv (⟨p₀.1.val + 1, by omega⟩, p₀.2)
  set J0 : Matrix (Fin (n * p)) (Fin (n * p)) 𝕜 :=
    blockToFlatAlgEquiv n p 𝕜 (finiteTodaJ θ q e 0)
  set S : Matrix (Fin (m * p)) (Fin (m * p)) 𝕜 := J0.submatrix rowEmb colEmb
  let NB : Matrix (Fin m) (Fin m) (Matrix (Fin p) (Fin p) 𝕜) :=
    Matrix.of fun i j ↦ finiteTodaJ θ q e 0 ⟨i.val, by omega⟩ ⟨j.val + 1, by omega⟩
  have hS_eq : S = blockToFlatAlgEquiv m p 𝕜 NB := by
    ext r s
    obtain ⟨⟨i, a⟩, rfl⟩ := finProdFinEquiv.surjective r
    obtain ⟨⟨j, b⟩, rfl⟩ := finProdFinEquiv.surjective s
    dsimp only [S, J0, NB, rowEmb, colEmb, submatrix_apply]
    rw [blockToFlatAlgEquiv_apply, blockToFlatAlgEquiv_apply, of_apply]
    simp only [Equiv.symm_apply_apply]
  have hS_uni : S.BlockUnitriangular (toDual ∘ blockRowIndex m p) := by
    rw [hS_eq, blockUnitriangular_toDual_blockToFlatAlgEquiv_iff]
    refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · simp only [NB, of_apply]
      exact finiteTodaJ_apply_eq_zero_of_gt_succ θ q e 0 (by dsimp; omega)
    · simp only [NB, of_apply]
      exact finiteTodaJ_apply_superdiag θ q e 0 rfl
  have hS_det : S.det = 1 := hS_uni.det_eq_one
  have hd_zero : ∀ r : Fin (n * p), c₀.val ≤ r.val → d r = 0 := by
    intro r hr
    have hle : ‖d r‖ ≤ 0 := by
      have h1 := hanti c₀ r hr
      rwa [hd0, norm_zero] at h1
    exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
  let E₁ : Matrix (Fin (n * p)) (Fin (m * p)) 𝕜 :=
    Matrix.of fun r t ↦ if t.val < c₀.val ∧ r.val = t.val then d r else 0
  let E₂ : Matrix (Fin (m * p)) (Fin (n * p)) 𝕜 :=
    Matrix.of fun t c ↦ if t.val < c₀.val ∧ t.val = c.val then 1 else 0
  have hdiag_fact : Matrix.diagonal d = E₁ * E₂ := by
    ext r c
    rw [Matrix.mul_apply]
    by_cases hrc : r = c
    · subst hrc
      rw [Matrix.diagonal_apply_eq]
      by_cases hlt : r.val < c₀.val
      · symm
        rw [Finset.sum_eq_single (⟨r.val, lt_trans hlt hc₀_lt⟩ : Fin (m * p))]
        · simp [E₁, E₂, hlt]
        · intro t _ hne
          have hval : r.val ≠ t.val := fun hv ↦ hne (Fin.ext hv.symm)
          simp [E₁, hval]
        · simp
      · rw [hd_zero r (Nat.le_of_not_lt hlt)]
        symm
        refine Finset.sum_eq_zero fun t _ ↦ ?_
        have hfalse : ¬(t.val < c₀.val ∧ r.val = t.val) := by omega
        simp [E₁, hfalse]
    · rw [Matrix.diagonal_apply_ne _ hrc]
      symm
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      by_cases hrt : r.val = t.val
      · have htc : t.val ≠ c.val := fun h ↦ hrc (Fin.ext (hrt.trans h))
        simp [E₂, htc]
      · simp [E₁, hrt]
  have hJ0_fact : J0 = (X * E₁) * (E₂ * Y) := by
    rw [hJ0, hdiag_fact]
    simp only [Matrix.mul_assoc]
  have hS_prod : S = (X * E₁).submatrix rowEmb id * (E₂ * Y).submatrix id colEmb := by
    ext u v
    dsimp only [S]
    rw [submatrix_apply, hJ0_fact]
    simp [Matrix.mul_apply]
  let t₀ : Fin (m * p) := ⟨c₀.val, hc₀_lt⟩
  have hcol_zero : ∀ u : Fin (m * p), ((X * E₁).submatrix rowEmb id) u t₀ = 0 := by
    intro u
    simp only [submatrix_apply, id_eq, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    have hfalse : ¬(t₀.val < c₀.val ∧ r.val = t₀.val) := by
      dsimp [t₀]; omega
    simp [E₁, hfalse]
  have hdet_zero : ((X * E₁).submatrix rowEmb id).det = 0 :=
    Matrix.det_eq_zero_of_column_eq_zero t₀ hcol_zero
  have h10 : (1 : 𝕜) = 0 := by
    rw [← hS_det, hS_prod, Matrix.det_mul, hdet_zero, zero_mul]
  exact one_ne_zero h10

/-- Index-value reformulation of `eigenvalue_ne_zero_of_blockRowIndex_succ_lt`: every `c` with
`c.val < (n - 1) * p` has `d c ≠ 0`. -/
theorem eigenvalue_ne_zero_of_val_lt {θ n p : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {q : ℕ → Fin n → Matrix (Fin p) (Fin p) 𝕜}
    {e : ℕ → Fin (n + 1) → Matrix (Fin p) (Fin p) 𝕜}
    {X Y : Matrix (Fin (n * p)) (Fin (n * p)) 𝕜} {d : Fin (n * p) → 𝕜}
    (hJ0 : blockToFlatAlgEquiv n p 𝕜 (finiteTodaJ θ q e 0) = X * Matrix.diagonal d * Y)
    (hanti : ∀ r c : Fin (n * p), r ≤ c → ‖d c‖ ≤ ‖d r‖)
    {c : Fin (n * p)} (hc : c.val < (n - 1) * p) :
    d c ≠ 0 := by
  have hn1 : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp at hc
    · exact hn
  have hlt : (blockRowIndex n p c).val < n - 1 :=
    (blockRowIndex_lt_iff_val_lt_mul c (n - 1)).mpr hc
  exact eigenvalue_ne_zero_of_blockRowIndex_succ_lt hJ0 hanti (by omega)

end NonzeroPrefixEigenvalues

/-! ### Multiplicity setup, expanded eigenvalues, and equal-eigenvalue lower factor `\tilde{L}` -/

section MultiplicitySetup

/-- Cumulative multiplicity offset `σ_v = ∑_{u < v} η_u` preceding the `v`-th distinct eigenvalue
block. -/
def eigenvalueBlockCumulative {s : ℕ} (η : Fin s → ℕ) (v : Fin s) : ℕ :=
  ∑ u ∈ Finset.univ.filter (· < v), η u

/-- Definitional unfolding of `eigenvalueBlockCumulative`. -/
theorem eigenvalueBlockCumulative_def {s : ℕ} (η : Fin s → ℕ) (v : Fin s) :
    eigenvalueBlockCumulative η v = ∑ u ∈ Finset.univ.filter (· < v), η u := by rfl

private lemma eigenvalueBlockCumulative_add_le_of_lt {s : ℕ} (η : Fin s → ℕ) {v₁ v₂ : Fin s}
    (h : v₁ < v₂) :
    eigenvalueBlockCumulative η v₁ + η v₁ ≤ eigenvalueBlockCumulative η v₂ := by
  rw [eigenvalueBlockCumulative_def, eigenvalueBlockCumulative_def]
  have hnotmem : v₁ ∉ Finset.univ.filter (· < v₁) := by simp
  rw [add_comm, ← Finset.sum_insert hnotmem]
  refine Finset.sum_le_sum_of_subset fun u hu ↦ ?_
  simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
  rcases hu with rfl | hu
  · exact h
  · exact lt_trans hu h

private lemma eigenvalueBlockCumulative_add_le_sum {s : ℕ} (η : Fin s → ℕ) (v : Fin s) :
    eigenvalueBlockCumulative η v + η v ≤ ∑ u : Fin s, η u := by
  rw [eigenvalueBlockCumulative_def]
  have hnotmem : v ∉ Finset.univ.filter (· < v) := by simp
  rw [add_comm, ← Finset.sum_insert hnotmem]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

private noncomputable def eigenvalueMultiplicityEquiv {s n p : ℕ} (η : Fin s → ℕ)
    (hsum : ∑ v : Fin s, η v = n * p) : (Σ v : Fin s, Fin (η v)) ≃ Fin (n * p) := by
  let f : (Σ v : Fin s, Fin (η v)) → Fin (n * p) := fun ⟨v, j⟩ ↦
    ⟨eigenvalueBlockCumulative η v + j.val, by
      have h1 := eigenvalueBlockCumulative_add_le_sum η v
      have h2 := j.isLt
      omega⟩
  have hinj : Function.Injective f := by
    rintro ⟨v₁, j₁⟩ ⟨v₂, j₂⟩ hEq
    have hval : eigenvalueBlockCumulative η v₁ + j₁.val =
        eigenvalueBlockCumulative η v₂ + j₂.val := congrArg Fin.val hEq
    rcases lt_trichotomy v₁ v₂ with hlt | rfl | hgt
    · have hle := eigenvalueBlockCumulative_add_le_of_lt η hlt
      have hj₁ := j₁.isLt
      omega
    · refine Sigma.ext rfl (heq_of_eq (Fin.ext (Nat.add_left_cancel hval)))
    · have hle := eigenvalueBlockCumulative_add_le_of_lt η hgt
      have hj₂ := j₂.isLt
      omega
  have hcard : Fintype.card (Σ v : Fin s, Fin (η v)) = Fintype.card (Fin (n * p)) := by
    simp [hsum]
  exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard⟩)

private lemma eigenvalueMultiplicityEquiv_apply_val {s n p : ℕ} (η : Fin s → ℕ)
    (hsum : ∑ v : Fin s, η v = n * p) (v : Fin s) (j : Fin (η v)) :
    (eigenvalueMultiplicityEquiv η hsum ⟨v, j⟩).val =
      eigenvalueBlockCumulative η v + j.val := rfl

/-- Expands `s` eigenvalues `lam : Fin s → 𝕜` with multiplicities `η : Fin s → ℕ` summing to
`n * p` into the length-`n * p` diagonal sequence assigning `lam v` to indices in
`[σ_v, σ_v + η v)`. -/
noncomputable def expandedEigenvalues {s n p : ℕ} {𝕜 : Type*} (lam : Fin s → 𝕜)
    (η : Fin s → ℕ) (hsum : ∑ v : Fin s, η v = n * p) (r : Fin (n * p)) : 𝕜 :=
  lam ((eigenvalueMultiplicityEquiv η hsum).symm r).1

/-- Evaluation of `expandedEigenvalues` on any index `r` lying in the `v`-th multiplicity block
`[σ_v, σ_v + η v)`. -/
theorem expandedEigenvalues_apply_offset {s n p : ℕ} {𝕜 : Type*} (lam : Fin s → 𝕜)
    (η : Fin s → ℕ) (hsum : ∑ v : Fin s, η v = n * p) {r : Fin (n * p)} {v : Fin s}
    (hlo : eigenvalueBlockCumulative η v ≤ r.val)
    (hhi : r.val < eigenvalueBlockCumulative η v + η v) :
    expandedEigenvalues lam η hsum r = lam v := by
  let j : Fin (η v) := ⟨r.val - eigenvalueBlockCumulative η v, by omega⟩
  have hr : eigenvalueMultiplicityEquiv η hsum ⟨v, j⟩ = r := by
    ext
    rw [eigenvalueMultiplicityEquiv_apply_val]
    dsimp [j]
    omega
  rw [expandedEigenvalues, ← hr, Equiv.symm_apply_apply]

/-- Evaluation of `expandedEigenvalues` at the `j`-th slot `σ_v + j` of the `v`-th multiplicity
block. -/
@[simp]
theorem expandedEigenvalues_mk_add {s n p : ℕ} {𝕜 : Type*} (lam : Fin s → 𝕜)
    (η : Fin s → ℕ) (hsum : ∑ v : Fin s, η v = n * p) (v : Fin s) (j : Fin (η v))
    (hbound : eigenvalueBlockCumulative η v + j.val < n * p) :
    expandedEigenvalues lam η hsum ⟨eigenvalueBlockCumulative η v + j.val, hbound⟩ = lam v :=
  expandedEigenvalues_apply_offset lam η hsum (Nat.le_add_right _ _)
    (Nat.add_lt_add_left j.isLt _)

/-- When all multiplicities equal `1` (`s = n * p`), `expandedEigenvalues` recovers `lam`
identically. -/
@[simp]
theorem expandedEigenvalues_const_one {n p : ℕ} {𝕜 : Type*} (lam : Fin (n * p) → 𝕜)
    (hsum : ∑ _v : Fin (n * p), 1 = n * p) :
    expandedEigenvalues lam (fun _ ↦ 1) hsum = lam := by
  ext r
  have hcum : eigenvalueBlockCumulative (fun _ : Fin (n * p) ↦ 1) r = r.val := by
    rw [eigenvalueBlockCumulative_def, Finset.sum_const, smul_eq_mul, mul_one]
    have heq : Finset.univ.filter (· < r) = Finset.Iio r := by ext; simp
    rw [heq, Fin.card_Iio]
  exact expandedEigenvalues_apply_offset lam (fun _ ↦ 1) hsum
    (by rw [hcum]) (by rw [hcum]; omega)

private lemma blockIndex_monotone {s n p : ℕ} (η : Fin s → ℕ)
    (hsum : ∑ v : Fin s, η v = n * p) {c r : Fin (n * p)} (hcr : c ≤ r) :
    ((eigenvalueMultiplicityEquiv η hsum).symm c).1 ≤
      ((eigenvalueMultiplicityEquiv η hsum).symm r).1 := by
  by_contra! hlt
  set pc := (eigenvalueMultiplicityEquiv η hsum).symm c
  set pr := (eigenvalueMultiplicityEquiv η hsum).symm r
  have hc_val : c.val = eigenvalueBlockCumulative η pc.1 + pc.2.val := by
    have := congrArg Fin.val ((eigenvalueMultiplicityEquiv η hsum).apply_symm_apply c)
    exact this.symm
  have hr_val : r.val = eigenvalueBlockCumulative η pr.1 + pr.2.val := by
    have := congrArg Fin.val ((eigenvalueMultiplicityEquiv η hsum).apply_symm_apply r)
    exact this.symm
  have hle := eigenvalueBlockCumulative_add_le_of_lt η hlt
  have hpr := pr.2.isLt
  have hcr_val : c.val ≤ r.val := hcr
  omega

/-- If `StrictAnti (fun v ↦ ‖lam v‖)` holds, then `expandedEigenvalues lam η hsum` has
non-increasing norms (`c ≤ r → ‖d r‖ ≤ ‖d c‖`). -/
theorem norm_expandedEigenvalues_antitone {s n p : ℕ} {𝕜 : Type*} [NormedRing 𝕜]
    {lam : Fin s → 𝕜} (η : Fin s → ℕ) (hsum : ∑ v : Fin s, η v = n * p)
    (hmod : StrictAnti (fun v : Fin s ↦ ‖lam v‖)) {c r : Fin (n * p)} (hcr : c ≤ r) :
    ‖expandedEigenvalues lam η hsum r‖ ≤ ‖expandedEigenvalues lam η hsum c‖ :=
  hmod.antitone (blockIndex_monotone η hsum hcr)

/-- If `StrictAnti (fun v ↦ ‖lam v‖)`, `c ≤ r`, and `expandedEigenvalues lam η hsum r ≠
expandedEigenvalues lam η hsum c`, then `‖expandedEigenvalues lam η hsum r‖ <
‖expandedEigenvalues lam η hsum c‖`. -/
theorem norm_expandedEigenvalues_lt_of_le_of_ne {s n p : ℕ} {𝕜 : Type*} [NormedRing 𝕜]
    {lam : Fin s → 𝕜} (η : Fin s → ℕ) (hsum : ∑ v : Fin s, η v = n * p)
    (hmod : StrictAnti (fun v : Fin s ↦ ‖lam v‖)) {c r : Fin (n * p)}
    (hcr : c ≤ r) (hne : expandedEigenvalues lam η hsum r ≠ expandedEigenvalues lam η hsum c) :
    ‖expandedEigenvalues lam η hsum r‖ < ‖expandedEigenvalues lam η hsum c‖ := by
  have hle := blockIndex_monotone η hsum hcr
  have hv_ne : ((eigenvalueMultiplicityEquiv η hsum).symm c).1 ≠
      ((eigenvalueMultiplicityEquiv η hsum).symm r).1 := fun heq ↦
    hne (congrArg lam heq.symm)
  exact hmod (lt_of_le_of_ne hle hv_ne)

/-- The characteristic polynomial of `diagonal (expandedEigenvalues lam η hsum)` factors with
the prescribed multiplicities as `∏ v, (X - C (lam v)) ^ (η v)`. -/
theorem charpoly_diagonal_expandedEigenvalues {s n p : ℕ} {𝕜 : Type*} [CommRing 𝕜]
    (lam : Fin s → 𝕜) (η : Fin s → ℕ) (hsum : ∑ v : Fin s, η v = n * p) :
    (Matrix.diagonal (expandedEigenvalues lam η hsum)).charpoly =
      ∏ v : Fin s, (Polynomial.X - Polynomial.C (lam v)) ^ η v := by
  rw [Matrix.charpoly_diagonal]
  rw [← (eigenvalueMultiplicityEquiv η hsum).prod_comp]
  have hsimp : ∀ x : Σ v : Fin s, Fin (η v),
      expandedEigenvalues lam η hsum (eigenvalueMultiplicityEquiv η hsum x) = lam x.1 := by
    intro x
    simp [expandedEigenvalues]
  simp_rw [hsimp]
  rw [Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  simp

/-- The unit block lower triangular matrix `\tilde{L}` extracted from a unit block lower
triangular factor `L_Y` by retaining strictly lower-block entries `(r, c)` precisely where the
expanded eigenvalues at `r` and `c` coincide. -/
noncomputable def equalEigenvalueLowerFactor (n p : ℕ) {s : ℕ} {𝕜 : Type*} [Zero 𝕜] [One 𝕜]
    (lam : Fin s → 𝕜) (η : Fin s → ℕ) (hsum : ∑ v : Fin s, η v = n * p)
    (L_Y : Matrix (Fin (n * p)) (Fin (n * p)) 𝕜) :
    Matrix (Fin (n * p)) (Fin (n * p)) 𝕜 :=
  Matrix.of fun r c ↦
    if blockRowIndex n p r = blockRowIndex n p c then
      (1 : Matrix (Fin (n * p)) (Fin (n * p)) 𝕜) r c
    else if blockRowIndex n p c < blockRowIndex n p r then
      @ite _ (expandedEigenvalues lam η hsum r = expandedEigenvalues lam η hsum c)
        (Classical.propDecidable _) (L_Y r c) 0
    else 0

/-- Entrywise evaluation of `equalEigenvalueLowerFactor`. -/
theorem equalEigenvalueLowerFactor_apply (n p : ℕ) {s : ℕ} {𝕜 : Type*} [Zero 𝕜] [One 𝕜]
    (lam : Fin s → 𝕜) (η : Fin s → ℕ) (hsum : ∑ v : Fin s, η v = n * p)
    (L_Y : Matrix (Fin (n * p)) (Fin (n * p)) 𝕜) (r c : Fin (n * p)) :
    equalEigenvalueLowerFactor n p lam η hsum L_Y r c =
      if blockRowIndex n p r = blockRowIndex n p c then
        (1 : Matrix (Fin (n * p)) (Fin (n * p)) 𝕜) r c
      else if blockRowIndex n p c < blockRowIndex n p r then
        @ite _ (expandedEigenvalues lam η hsum r = expandedEigenvalues lam η hsum c)
          (Classical.propDecidable _) (L_Y r c) 0
      else 0 := by rfl

/-- `equalEigenvalueLowerFactor` is always unit block lower triangular for `blockRowIndex n p`. -/
theorem blockUnitriangular_equalEigenvalueLowerFactor (n p : ℕ) {s : ℕ} {𝕜 : Type*}
    [Zero 𝕜] [One 𝕜] (lam : Fin s → 𝕜) (η : Fin s → ℕ) (hsum : ∑ v : Fin s, η v = n * p)
    (L_Y : Matrix (Fin (n * p)) (Fin (n * p)) 𝕜) :
    (equalEigenvalueLowerFactor n p lam η hsum L_Y).BlockUnitriangular
      (toDual ∘ blockRowIndex n p) := by
  rw [Matrix.blockUnitriangular_iff]
  refine ⟨fun r c hcr ↦ ?_, fun r c hrc ↦ ?_⟩
  · have hlt : blockRowIndex n p r < blockRowIndex n p c := toDual_lt_toDual.mp hcr
    rw [equalEigenvalueLowerFactor_apply, ite_eq_right (ne_of_lt hlt),
      ite_eq_right (not_lt_of_gt hlt)]
  · have heq : blockRowIndex n p r = blockRowIndex n p c := toDual.injective hrc
    rw [equalEigenvalueLowerFactor_apply, ite_eq_left heq]

/-- `equalEigenvalueLowerFactor` commutes with `diagonal (expandedEigenvalues lam η hsum)`. -/
theorem diagonal_mul_equalEigenvalueLowerFactor (n p : ℕ) {s : ℕ} {𝕜 : Type*} [CommSemiring 𝕜]
    (lam : Fin s → 𝕜) (η : Fin s → ℕ) (hsum : ∑ v : Fin s, η v = n * p)
    (L_Y : Matrix (Fin (n * p)) (Fin (n * p)) 𝕜) :
    Matrix.diagonal (expandedEigenvalues lam η hsum) *
        equalEigenvalueLowerFactor n p lam η hsum L_Y =
      equalEigenvalueLowerFactor n p lam η hsum L_Y *
        Matrix.diagonal (expandedEigenvalues lam η hsum) := by
  classical
  ext r c
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, equalEigenvalueLowerFactor_apply]
  split_ifs with h1 h2 h3
  · by_cases hrc : r = c
    · subst hrc; simp
    · simp [Matrix.one_apply_ne hrc]
  · rw [h3, mul_comm]
  · simp
  · simp

/-- Conjugating `diagonal (expandedEigenvalues lam η hsum)` by `equalEigenvalueLowerFactor`
leaves the diagonal matrix unchanged. -/
theorem inv_equalEigenvalueLowerFactor_mul_diagonal_mul (n p : ℕ) {s : ℕ} {𝕜 : Type*}
    [CommRing 𝕜] (lam : Fin s → 𝕜) (η : Fin s → ℕ) (hsum : ∑ v : Fin s, η v = n * p)
    (L_Y : Matrix (Fin (n * p)) (Fin (n * p)) 𝕜) :
    (equalEigenvalueLowerFactor n p lam η hsum L_Y)⁻¹ *
        Matrix.diagonal (expandedEigenvalues lam η hsum) *
        equalEigenvalueLowerFactor n p lam η hsum L_Y =
      Matrix.diagonal (expandedEigenvalues lam η hsum) := by
  have huni := blockUnitriangular_equalEigenvalueLowerFactor n p lam η hsum L_Y
  rw [mul_assoc, diagonal_mul_equalEigenvalueLowerFactor]
  exact Matrix.nonsing_inv_mul_cancel_left _ _ huni.isUnit_det

/-- When `s = n * p`, `η ≡ 1`, and `lam` is injective, `equalEigenvalueLowerFactor` reduces to
the identity matrix `1`. -/
theorem equalEigenvalueLowerFactor_const_one_of_injective (n p : ℕ) {𝕜 : Type*}
    [Zero 𝕜] [One 𝕜] {lam : Fin (n * p) → 𝕜} (hinj : Function.Injective lam)
    (hsum : ∑ _v : Fin (n * p), 1 = n * p)
    (L_Y : Matrix (Fin (n * p)) (Fin (n * p)) 𝕜) :
    equalEigenvalueLowerFactor n p lam (fun _ ↦ 1) hsum L_Y = 1 := by
  classical
  ext r c
  rw [equalEigenvalueLowerFactor_apply, expandedEigenvalues_const_one]
  by_cases h1 : blockRowIndex n p r = blockRowIndex n p c
  · rw [ite_eq_left h1]
  · rw [ite_eq_right h1]
    have hrc : r ≠ c := fun h ↦ h1 (congrArg (blockRowIndex n p) h)
    rw [Matrix.one_apply_ne hrc]
    split_ifs with h2 h3
    · exact absurd (hinj h3) hrc
    · rfl
    · rfl

/-- Canonical equal-eigenvalue unit block lower factor `\tilde{L}` associated directly to an
eigenvector matrix `X`, obtained from the unique unit block lower factor `L_Y` of `X⁻¹` when
`HasUnitLeadingBlockMinors X⁻¹` holds (and defaulting to `1` otherwise). -/
noncomputable def inverseEigenvalueLowerFactor (n p : ℕ) {s : ℕ} {𝕜 : Type*} [CommRing 𝕜]
    (lam : Fin s → 𝕜) (η : Fin s → ℕ) (hsum : ∑ v : Fin s, η v = n * p)
    (X : Matrix (Fin (n * p)) (Fin (n * p)) 𝕜) :
    Matrix (Fin (n * p)) (Fin (n * p)) 𝕜 := by
  classical
  exact if h : HasUnitLeadingBlockMinors X⁻¹ then
    equalEigenvalueLowerFactor n p lam η hsum
      (exists_blockLU_of_hasUnitLeadingBlockMinors h).choose
  else 1

/-- Uniqueness characterization of `inverseEigenvalueLowerFactor`: whenever `IsUnit X`,
`HasUnitLeadingBlockMinors X⁻¹`, and `X⁻¹ = L_Y * U_Y` is any block `LU` decomposition of `X⁻¹`,
`inverseEigenvalueLowerFactor n p lam η hsum X` agrees with
`equalEigenvalueLowerFactor n p lam η hsum L_Y`. -/
theorem inverseEigenvalueLowerFactor_eq_of_blockLU {n p s : ℕ} {𝕜 : Type*} [CommRing 𝕜]
    (lam : Fin s → 𝕜) (η : Fin s → ℕ) (hsum : ∑ v : Fin s, η v = n * p)
    {X L_Y U_Y : Matrix (Fin (n * p)) (Fin (n * p)) 𝕜}
    (hX : IsUnit X) (hXinv : HasUnitLeadingBlockMinors X⁻¹)
    (hLY : L_Y.BlockUnitriangular (toDual ∘ blockRowIndex n p))
    (hUY : U_Y.BlockTriangular (blockRowIndex n p))
    (hfact : X⁻¹ = L_Y * U_Y) :
    inverseEigenvalueLowerFactor n p lam η hsum X =
      equalEigenvalueLowerFactor n p lam η hsum L_Y := by
  classical
  dsimp [inverseEigenvalueLowerFactor]
  rw [dite_eq_left hXinv]
  set L₀ := (exists_blockLU_of_hasUnitLeadingBlockMinors hXinv).choose
  obtain ⟨U₀, hL₀, hU₀, hEq₀⟩ :=
    (exists_blockLU_of_hasUnitLeadingBlockMinors hXinv).choose_spec
  have hY_unit : IsUnit X⁻¹ := Matrix.isUnit_nonsing_inv_iff.mpr hX
  have hUY_unit : IsUnit U_Y := by
    rw [Matrix.isUnit_iff_isUnit_det] at hY_unit ⊢
    rwa [hfact, Matrix.det_mul, hLY.det_eq_one, one_mul] at hY_unit
  have hL_eq : L_Y = L₀ :=
    (eq_of_blockLU_eq_of_isUnit_init_diagBlocks hLY hL₀ hUY hU₀
      (hfact.symm.trans hEq₀)
      (fun k _ ↦ isUnit_diagBlock_of_blockTriangular hUY hUY_unit k)).1
  rw [hL_eq]

/-- When `s = n * p`, `η ≡ 1`, and `lam` is injective, `inverseEigenvalueLowerFactor` equals `1`. -/
@[simp]
theorem inverseEigenvalueLowerFactor_const_one_of_injective (n p : ℕ) {𝕜 : Type*} [CommRing 𝕜]
    {lam : Fin (n * p) → 𝕜} (hinj : Function.Injective lam)
    (hsum : ∑ _v : Fin (n * p), 1 = n * p)
    (X : Matrix (Fin (n * p)) (Fin (n * p)) 𝕜) :
    inverseEigenvalueLowerFactor n p lam (fun _ ↦ 1) hsum X = 1 := by
  classical
  dsimp [inverseEigenvalueLowerFactor]
  split_ifs with h
  · exact equalEigenvalueLowerFactor_const_one_of_injective n p hinj hsum _
  · rfl

/-- The decaying strictly lower-block remainder `\tilde{F}_n^(α)` at step `α`, holding the entries
`(d_r / d_c)^α * L_Y r c` where `blockRowIndex c < blockRowIndex r` and `d_r ≠ d_c`. -/
noncomputable def equalEigenvalueRemainder (n p : ℕ) {s : ℕ} {𝕜 : Type*} [Field 𝕜]
    (lam : Fin s → 𝕜) (η : Fin s → ℕ) (hsum : ∑ v : Fin s, η v = n * p)
    (L_Y : Matrix (Fin (n * p)) (Fin (n * p)) 𝕜) (α : ℕ) :
    Matrix (Fin (n * p)) (Fin (n * p)) 𝕜 :=
  Matrix.of fun r c ↦
    if blockRowIndex n p c < blockRowIndex n p r then
      @ite _ (expandedEigenvalues lam η hsum r = expandedEigenvalues lam η hsum c)
        (Classical.propDecidable _) 0
        ((expandedEigenvalues lam η hsum r / expandedEigenvalues lam η hsum c) ^ α * L_Y r c)
    else 0

/-- Entrywise evaluation of `equalEigenvalueRemainder`. -/
theorem equalEigenvalueRemainder_apply (n p : ℕ) {s : ℕ} {𝕜 : Type*} [Field 𝕜]
    (lam : Fin s → 𝕜) (η : Fin s → ℕ) (hsum : ∑ v : Fin s, η v = n * p)
    (L_Y : Matrix (Fin (n * p)) (Fin (n * p)) 𝕜) (α : ℕ) (r c : Fin (n * p)) :
    equalEigenvalueRemainder n p lam η hsum L_Y α r c =
      if blockRowIndex n p c < blockRowIndex n p r then
        @ite _ (expandedEigenvalues lam η hsum r = expandedEigenvalues lam η hsum c)
          (Classical.propDecidable _) 0
          ((expandedEigenvalues lam η hsum r / expandedEigenvalues lam η hsum c) ^ α * L_Y r c)
      else 0 := by rfl

/-- Polynomial decomposition `(diagonal d)^α * L_Y = (\tilde{L} + \tilde{F}_n^(α)) * (diagonal d)^α`
valid for all `α : ℕ` whenever `L_Y` is unit block lower triangular and the first `(n - 1) * p`
eigenvalues are nonzero. -/
theorem diagonal_pow_mul_eq_equalEigenvalueLowerFactor_add_remainder {n p s : ℕ} {𝕜 : Type*}
    [Field 𝕜] (lam : Fin s → 𝕜) (η : Fin s → ℕ) (hsum : ∑ v : Fin s, η v = n * p)
    {L_Y : Matrix (Fin (n * p)) (Fin (n * p)) 𝕜}
    (hLY : L_Y.BlockUnitriangular (toDual ∘ blockRowIndex n p))
    (hd_ne : ∀ c : Fin (n * p),
      (blockRowIndex n p c).val + 1 < n → expandedEigenvalues lam η hsum c ≠ 0)
    (α : ℕ) :
    (Matrix.diagonal (expandedEigenvalues lam η hsum)) ^ α * L_Y =
      (equalEigenvalueLowerFactor n p lam η hsum L_Y +
        equalEigenvalueRemainder n p lam η hsum L_Y α) *
        (Matrix.diagonal (expandedEigenvalues lam η hsum)) ^ α := by
  classical
  rw [Matrix.diagonal_pow]
  ext r c
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.add_apply,
    equalEigenvalueLowerFactor_apply, equalEigenvalueRemainder_apply]
  simp only [Pi.pow_apply]
  rcases lt_trichotomy (blockRowIndex n p c) (blockRowIndex n p r) with hlt | heq | hgt
  · have hne_blk : blockRowIndex n p r ≠ blockRowIndex n p c := ne_of_gt hlt
    rw [ite_eq_right hne_blk, ite_eq_left hlt, ite_eq_left hlt]
    have hdc : expandedEigenvalues lam η hsum c ≠ 0 := by
      refine hd_ne c ?_
      have : (blockRowIndex n p c).val < (blockRowIndex n p r).val := hlt
      have := (blockRowIndex n p r).isLt
      omega
    split_ifs with hd_eq
    · rw [add_zero, hd_eq, mul_comm]
    · rw [zero_add, mul_right_comm, ← mul_pow, div_mul_cancel₀ _ hdc, mul_comm]
  · have hnlt : ¬blockRowIndex n p c < blockRowIndex n p r := by rw [heq]; exact lt_irrefl _
    rw [ite_eq_left heq.symm, ite_eq_right hnlt, add_zero]
    have hLY_diag : L_Y r c = (1 : Matrix (Fin (n * p)) (Fin (n * p)) 𝕜) r c :=
      hLY.apply_of_eq (congrArg toDual heq.symm)
    rw [hLY_diag]
    by_cases hrc : r = c
    · subst hrc; simp
    · simp [Matrix.one_apply_ne hrc]
  · rw [ite_eq_right (ne_of_lt hgt), ite_eq_right (not_lt_of_gt hgt),
      ite_eq_right (not_lt_of_gt hgt), add_zero, zero_mul]
    rw [hLY.blockTriangular (toDual_lt_toDual.mpr hgt), mul_zero]

/-- Under strictly descending eigenvalue norms `StrictAnti (fun v ↦ ‖lam v‖)`, the remainder
sequence `equalEigenvalueRemainder n p lam η hsum L_Y α` converges to `0` as `α → ∞`. -/
theorem tendsto_equalEigenvalueRemainder {n p s : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {lam : Fin s → 𝕜} (η : Fin s → ℕ) (hsum : ∑ v : Fin s, η v = n * p)
    (hmod : StrictAnti (fun v : Fin s ↦ ‖lam v‖))
    (L_Y : Matrix (Fin (n * p)) (Fin (n * p)) 𝕜) :
    Tendsto (equalEigenvalueRemainder n p lam η hsum L_Y) atTop (nhds 0) := by
  rw [tendsto_matrix_iff]
  intro r c
  have hzero : (0 : Matrix (Fin (n * p)) (Fin (n * p)) 𝕜) r c = 0 := Matrix.zero_apply r c
  rw [hzero]
  simp_rw [equalEigenvalueRemainder_apply]
  by_cases hlt : blockRowIndex n p c < blockRowIndex n p r
  · simp_rw [ite_eq_left hlt]
    by_cases hd_eq : expandedEigenvalues lam η hsum r = expandedEigenvalues lam η hsum c
    · simp_rw [ite_eq_left hd_eq]
      exact tendsto_const_nhds
    · simp_rw [ite_eq_right hd_eq]
      have hcr : c ≤ r := le_of_lt (lt_of_blockRowIndex_lt hlt)
      have hnorm_lt : ‖expandedEigenvalues lam η hsum r‖ <
          ‖expandedEigenvalues lam η hsum c‖ :=
        norm_expandedEigenvalues_lt_of_le_of_ne η hsum hmod hcr hd_eq
      have hpos : 0 < ‖expandedEigenvalues lam η hsum c‖ :=
        lt_of_le_of_lt (norm_nonneg _) hnorm_lt
      have hdiv_lt : ‖expandedEigenvalues lam η hsum r /
          expandedEigenvalues lam η hsum c‖ < 1 := by
        rw [norm_div]
        exact (div_lt_one hpos).mpr hnorm_lt
      have hpow := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hdiv_lt
      simpa using hpow.mul_const (L_Y r c)
  · simp_rw [ite_eq_right hlt]
    exact tendsto_const_nhds

end MultiplicitySetup

/-! ### Main convergence theorems under repeated and distinct eigenvalue moduli -/

section MainConvergence

/-- Convergence of the generalized block qd-algorithm under eigenvalues with multiplicities
`η : Fin s → ℕ` arranged in strictly descending order of modulus:
1. the flattened cumulative lower factors `P_n^(θ α)` converge to a unit block lower triangular
   matrix `L_lim`;
2. `𝒥_n^(θ α) - ℛ_n(q^(θ α)) → 0` both at the block level and after flattening;
3. each `p × p` diagonal block `q^(θ α)_k` converges to a limit `qLim k`, and `𝒥_n^(θ α)`
   converges to `ℛ_n(qLim)`;
4. the characteristic polynomial of the initial flattened spectral matrix `𝒥_n^(0)` equals
   `∏ k, (qLim k).charpoly`. -/
theorem hungryToda_tendsto_of_multiplicities {θ n p s : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {q : ℕ → Fin n → Matrix (Fin p) (Fin p) 𝕜}
    {e : ℕ → Fin (n + 1) → Matrix (Fin p) (Fin p) 𝕜}
    (hToda : IsFiniteHungryTodaII θ n q e)
    {lam : Fin s → 𝕜} {η : Fin s → ℕ} (hsum : ∑ v : Fin s, η v = n * p)
    (hmod : StrictAnti (fun v : Fin s ↦ ‖lam v‖))
    {X : Matrix (Fin (n * p)) (Fin (n * p)) 𝕜} (hX : IsUnit X)
    (hJ0 : blockToFlatAlgEquiv n p 𝕜 (finiteTodaJ θ q e 0) =
      X * Matrix.diagonal (expandedEigenvalues lam η hsum) * X⁻¹)
    (hXinv_minors : HasUnitLeadingBlockMinors X⁻¹)
    (hXtilde_minors :
      HasUnitLeadingBlockMinors (X * inverseEigenvalueLowerFactor n p lam η hsum X)) :
    (∃ L_lim : Matrix (Fin (n * p)) (Fin (n * p)) 𝕜,
      L_lim.BlockUnitriangular (toDual ∘ blockRowIndex n p) ∧
        Tendsto (fun α ↦ blockToFlatAlgEquiv n p 𝕜 (finiteTodaP e (θ * α)))
          atTop (nhds L_lim)) ∧
      Tendsto (fun α ↦ finiteTodaJ θ q e (θ * α) - finiteTodaR (q (θ * α)))
        atTop (nhds 0) ∧
      Tendsto (fun α ↦ blockToFlatAlgEquiv n p 𝕜 (finiteTodaJ θ q e (θ * α)) -
        blockToFlatAlgEquiv n p 𝕜 (finiteTodaR (q (θ * α)))) atTop (nhds 0) ∧
      ∃ qLim : Fin n → Matrix (Fin p) (Fin p) 𝕜,
        (∀ k : Fin n, Tendsto (fun α ↦ q (θ * α) k) atTop (nhds (qLim k))) ∧
          Tendsto (fun α ↦ finiteTodaJ θ q e (θ * α)) atTop (nhds (finiteTodaR qLim)) ∧
          (blockToFlatAlgEquiv n p 𝕜 (finiteTodaJ θ q e 0)).charpoly =
            ∏ k : Fin n, (qLim k).charpoly := by
  let φ := blockToFlatAlgEquiv n p 𝕜
  set d : Fin (n * p) → 𝕜 := expandedEigenvalues lam η hsum
  have hXdet : IsUnit X.det := (Matrix.isUnit_iff_isUnit_det X).mp hX
  have hY_unit : IsUnit X⁻¹ := Matrix.isUnit_nonsing_inv_iff.mpr hX
  obtain ⟨L_Y, U_Y, hLY, hUY, hY_eq, -, hUY_diag⟩ :=
    exists_blockLU_isUnit_of_hasUnitLeadingBlockMinors hXinv_minors hY_unit
  set tildeL := equalEigenvalueLowerFactor n p lam η hsum L_Y
  have htilde_eq : inverseEigenvalueLowerFactor n p lam η hsum X = tildeL :=
    inverseEigenvalueLowerFactor_eq_of_blockLU lam η hsum hX hXinv_minors hLY hUY hY_eq
  rw [htilde_eq] at hXtilde_minors
  have htildeL_uni : tildeL.BlockUnitriangular (toDual ∘ blockRowIndex n p) :=
    blockUnitriangular_equalEigenvalueLowerFactor n p lam η hsum L_Y
  have htildeL_unit : IsUnit tildeL :=
    (Matrix.isUnit_iff_isUnit_det tildeL).mpr htildeL_uni.isUnit_det
  obtain ⟨L_lim, U_X, hLlim, hUX, hXtilde_eq, hUX_unit, hUX_diag⟩ :=
    exists_blockLU_isUnit_of_hasUnitLeadingBlockMinors hXtilde_minors (hX.mul htildeL_unit)
  have hUX_det : IsUnit U_X.det := (Matrix.isUnit_iff_isUnit_det U_X).mp hUX_unit
  have hd_anti : ∀ r c : Fin (n * p), r ≤ c → ‖d c‖ ≤ ‖d r‖ :=
    fun _ _ hrc ↦ norm_expandedEigenvalues_antitone η hsum hmod hrc
  have hd_ne : ∀ c : Fin (n * p), (blockRowIndex n p c).val + 1 < n → d c ≠ 0 :=
    fun _ hc ↦ eigenvalue_ne_zero_of_blockRowIndex_succ_lt hJ0 hd_anti hc
  set Ftilde := equalEigenvalueRemainder n p lam η hsum L_Y
  have hFtilde_lim : Tendsto Ftilde atTop (nhds 0) :=
    tendsto_equalEigenvalueRemainder η hsum hmod L_Y
  have hEq414 : ∀ α, (Matrix.diagonal d) ^ α * L_Y =
      (tildeL + Ftilde α) * (Matrix.diagonal d) ^ α :=
    diagonal_pow_mul_eq_equalEigenvalueLowerFactor_add_remainder lam η hsum hLY hd_ne
  set G : ℕ → Matrix (Fin (n * p)) (Fin (n * p)) 𝕜 :=
    fun α ↦ U_X * tildeL⁻¹ * Ftilde α * U_X⁻¹
  have hG_lim : Tendsto G atTop (nhds 0) := by
    have h1 : Tendsto (fun α ↦ (U_X * tildeL⁻¹) * Ftilde α) atTop
        (nhds ((U_X * tildeL⁻¹) * 0)) := tendsto_const_nhds.mul hFtilde_lim
    rw [mul_zero] at h1
    simpa [G, mul_assoc] using h1.mul_const U_X⁻¹
  obtain ⟨LG, UG, hLG_uni, hUG_tri, hev_LU, hLG_lim, -⟩ :=
    exists_tendsto_blockLU_one_add hG_lim
  have hJ0_pow : ∀ α : ℕ, (φ (finiteTodaJ θ q e 0)) ^ α =
      X * (Matrix.diagonal d) ^ α * X⁻¹ := by
    intro α
    induction α with
    | zero =>
        rw [pow_zero, pow_zero, mul_one, Matrix.mul_nonsing_inv X hXdet]
    | succ α ih =>
        rw [pow_succ, ih, show φ (finiteTodaJ θ q e 0) = X * Matrix.diagonal d * X⁻¹ from hJ0]
        calc
          (X * (Matrix.diagonal d) ^ α * X⁻¹) * (X * Matrix.diagonal d * X⁻¹)
              = X * (Matrix.diagonal d) ^ α * (X⁻¹ * X) * Matrix.diagonal d * X⁻¹ := by
                  simp only [mul_assoc]
          _ = X * (Matrix.diagonal d) ^ (α + 1) * X⁻¹ := by
                  rw [Matrix.nonsing_inv_mul X hXdet, mul_one, mul_assoc X, ← pow_succ]
  have hPow_alg : ∀ α : ℕ, (φ (finiteTodaJ θ q e 0)) ^ α =
      L_lim * (1 + G α) * U_X * (Matrix.diagonal d) ^ α * U_Y := by
    intro α
    have hstep1 : tildeL * (1 + tildeL⁻¹ * Ftilde α) = tildeL + Ftilde α := by
      rw [mul_add, mul_one, Matrix.mul_nonsing_inv_cancel_left tildeL (Ftilde α)
        htildeL_uni.isUnit_det]
    have hstep2 : (1 + G α) * U_X = U_X * (1 + tildeL⁻¹ * Ftilde α) := by
      dsimp [G]
      rw [add_mul, one_mul, Matrix.nonsing_inv_mul_cancel_right U_X _ hUX_det,
        mul_add, mul_one, mul_assoc]
    calc
      (φ (finiteTodaJ θ q e 0)) ^ α
          = X * ((Matrix.diagonal d) ^ α * L_Y) * U_Y := by
              rw [hJ0_pow α, hY_eq]; simp only [mul_assoc]
      _ = X * (tildeL + Ftilde α) * (Matrix.diagonal d) ^ α * U_Y := by
              rw [hEq414 α]; simp only [mul_assoc]
      _ = (X * tildeL) * (1 + tildeL⁻¹ * Ftilde α) * (Matrix.diagonal d) ^ α * U_Y := by
              rw [mul_assoc X tildeL, hstep1]
      _ = L_lim * (U_X * (1 + tildeL⁻¹ * Ftilde α)) * (Matrix.diagonal d) ^ α * U_Y := by
              rw [hXtilde_eq, mul_assoc L_lim]
      _ = L_lim * (1 + G α) * U_X * (Matrix.diagonal d) ^ α * U_Y := by
              rw [← hstep2]; simp only [mul_assoc]
  have hev_P : ∀ᶠ α in atTop, φ (finiteTodaP e (θ * α)) = L_lim * LG α := by
    filter_upwards [hev_LU] with α ⟨hLU_α, hUG_unit⟩
    let L₁ := L_lim * LG α
    let U₁ := UG α * U_X * (Matrix.diagonal d) ^ α * U_Y
    have hL₁ : L₁.BlockUnitriangular (toDual ∘ blockRowIndex n p) :=
      hLlim.mul (hLG_uni α)
    have hDpow_tri : ((Matrix.diagonal d) ^ α).BlockTriangular (blockRowIndex n p) := by
      rw [Matrix.diagonal_pow]
      exact Matrix.blockTriangular_diagonal (d ^ α)
    have hU₁ : U₁.BlockTriangular (blockRowIndex n p) :=
      (((hUG_tri α).mul hUX).mul hDpow_tri).mul hUY
    have hL₂ : (φ (finiteTodaP e (θ * α))).BlockUnitriangular (toDual ∘ blockRowIndex n p) :=
      blockUnitriangular_blockToFlatAlgEquiv_finiteTodaP e (θ * α)
    have hU₂ : (φ (finiteTodaQ θ q α)).BlockTriangular (blockRowIndex n p) :=
      blockTriangular_blockToFlatAlgEquiv_finiteTodaQ θ q α
    have hProdEq : L₁ * U₁ = φ (finiteTodaP e (θ * α)) * φ (finiteTodaQ θ q α) := by
      have hpow_toda := congrArg φ (hToda.finiteTodaJ_zero_pow α)
      rw [map_pow, map_mul] at hpow_toda
      rw [← hpow_toda, hPow_alg α, hLU_α]
      simp only [L₁, U₁, mul_assoc]
    have hInit : ∀ k : Fin n, k.val + 1 < n → IsUnit (φ.symm U₁ k k) := by
      intro k hk
      dsimp only [U₁]
      rw [blockToFlatAlgEquiv_symm_mul_diag_of_blockTriangular
          (((hUG_tri α).mul hUX).mul hDpow_tri) hUY,
        blockToFlatAlgEquiv_symm_mul_diag_of_blockTriangular
          ((hUG_tri α).mul hUX) hDpow_tri,
        blockToFlatAlgEquiv_symm_mul_diag_of_blockTriangular (hUG_tri α) hUX]
      have hu1 := isUnit_diagBlock_of_blockTriangular (hUG_tri α) hUG_unit k
      have hu2 := hUX_diag k
      have hu4 := hUY_diag k
      have hu3 : IsUnit (φ.symm ((Matrix.diagonal d) ^ α) k k) := by
        rw [Matrix.diagonal_pow]
        have hblk : φ.symm (Matrix.diagonal (d ^ α)) k k =
            Matrix.diagonal (fun a : Fin p ↦ (d (finProdFinEquiv (k, a))) ^ α) := by
          ext a b
          rw [blockToFlatAlgEquiv_symm_apply]
          by_cases hab : a = b
          · subst hab; simp
          · have hne : finProdFinEquiv (k, a) ≠ finProdFinEquiv (k, b) :=
              fun h ↦ hab (Prod.mk.inj (finProdFinEquiv.injective h)).2
            simp [Matrix.diagonal_apply_ne _ hne, Matrix.diagonal_apply_ne _ hab]
        rw [Matrix.isUnit_iff_isUnit_det, hblk, Matrix.det_diagonal, IsUnit.prod_univ_iff]
        intro a
        rw [isUnit_iff_ne_zero]
        refine pow_ne_zero α (hd_ne (finProdFinEquiv (k, a)) ?_)
        simpa using hk
      exact ((hu1.mul hu2).mul hu3).mul hu4
    exact (eq_of_blockLU_eq_of_isUnit_init_diagBlocks hL₁ hL₂ hU₁ hU₂ hProdEq hInit).1.symm
  have hP_lim : Tendsto (fun α ↦ φ (finiteTodaP e (θ * α))) atTop (nhds L_lim) := by
    have h1 : Tendsto (fun α ↦ L_lim * LG α) atTop (nhds (L_lim * 1)) :=
      tendsto_const_nhds.mul hLG_lim
    rw [mul_one] at h1
    exact h1.congr' (hev_P.mono fun _ h ↦ h.symm)
  have hPinv_lim : Tendsto (fun α ↦ (φ (finiteTodaP e (θ * α)))⁻¹) atTop (nhds L_lim⁻¹) := by
    have hprod : Tendsto (fun α ↦ L_lim⁻¹ * φ (finiteTodaP e (θ * α))) atTop (nhds 1) := by
      have h1 := (tendsto_const_nhds (x := L_lim⁻¹)).mul hP_lim
      rwa [Matrix.nonsing_inv_mul L_lim hLlim.isUnit_det] at h1
    have hinv := (tendsto_matrix_inv_one hprod).2
    have h1 : Tendsto (fun α ↦ (L_lim⁻¹ * φ (finiteTodaP e (θ * α)))⁻¹ * L_lim⁻¹)
        atTop (nhds (1 * L_lim⁻¹)) := hinv.mul_const L_lim⁻¹
    rw [one_mul] at h1
    refine h1.congr fun α ↦ ?_
    have hP_uni := blockUnitriangular_blockToFlatAlgEquiv_finiteTodaP e (θ * α)
    have hLP_det : IsUnit (L_lim⁻¹ * φ (finiteTodaP e (θ * α))).det :=
      (hLlim.inv.mul hP_uni).isUnit_det
    calc
      (L_lim⁻¹ * φ (finiteTodaP e (θ * α)))⁻¹ * L_lim⁻¹
          = (L_lim⁻¹ * φ (finiteTodaP e (θ * α)))⁻¹ * L_lim⁻¹ *
              (φ (finiteTodaP e (θ * α)) * (φ (finiteTodaP e (θ * α)))⁻¹) := by
              rw [Matrix.mul_nonsing_inv _ hP_uni.isUnit_det, mul_one]
      _ = ((L_lim⁻¹ * φ (finiteTodaP e (θ * α)))⁻¹ *
            (L_lim⁻¹ * φ (finiteTodaP e (θ * α)))) * (φ (finiteTodaP e (θ * α)))⁻¹ := by
              simp only [mul_assoc]
      _ = (φ (finiteTodaP e (θ * α)))⁻¹ := by
              rw [Matrix.nonsing_inv_mul _ hLP_det, one_mul]
  set J_lim_flat : Matrix (Fin (n * p)) (Fin (n * p)) 𝕜 := U_X * Matrix.diagonal d * U_X⁻¹
  have hJ_lim_alg : L_lim⁻¹ * φ (finiteTodaJ θ q e 0) * L_lim = J_lim_flat := by
    have hX_expr : X = L_lim * U_X * tildeL⁻¹ := by
      rw [← hXtilde_eq, Matrix.mul_nonsing_inv_cancel_right tildeL X htildeL_uni.isUnit_det]
    have hXinv_expr : X⁻¹ = tildeL * U_X⁻¹ * L_lim⁻¹ := by
      have hprod : X * (tildeL * U_X⁻¹ * L_lim⁻¹) = 1 := by
        calc
          X * (tildeL * U_X⁻¹ * L_lim⁻¹)
              = (X * tildeL) * U_X⁻¹ * L_lim⁻¹ := by simp only [mul_assoc]
          _ = (L_lim * U_X) * U_X⁻¹ * L_lim⁻¹ := by rw [hXtilde_eq]
          _ = L_lim * L_lim⁻¹ := by
                rw [Matrix.mul_nonsing_inv_cancel_right U_X L_lim hUX_det]
          _ = 1 := Matrix.mul_nonsing_inv L_lim hLlim.isUnit_det
      calc
        X⁻¹ = X⁻¹ * (X * (tildeL * U_X⁻¹ * L_lim⁻¹)) := by rw [hprod, mul_one]
        _ = tildeL * U_X⁻¹ * L_lim⁻¹ :=
              Matrix.nonsing_inv_mul_cancel_left X _ hXdet
    have hcomm := inv_equalEigenvalueLowerFactor_mul_diagonal_mul n p lam η hsum L_Y
    change L_lim⁻¹ * φ (finiteTodaJ θ q e 0) * L_lim = _
    rw [hJ0, hXinv_expr, hX_expr]
    calc
      L_lim⁻¹ * ((L_lim * U_X * tildeL⁻¹) * Matrix.diagonal d *
          (tildeL * U_X⁻¹ * L_lim⁻¹)) * L_lim
          = (L_lim⁻¹ * (L_lim * U_X)) * (tildeL⁻¹ * Matrix.diagonal d * tildeL) *
              U_X⁻¹ * (L_lim⁻¹ * L_lim) := by simp only [mul_assoc]
      _ = J_lim_flat := by
            rw [Matrix.nonsing_inv_mul_cancel_left L_lim U_X hLlim.isUnit_det, hcomm,
              Matrix.nonsing_inv_mul L_lim hLlim.isUnit_det, mul_one]
  have hJflat_conj : ∀ α : ℕ,
      φ (finiteTodaJ θ q e (θ * α)) =
        (φ (finiteTodaP e (θ * α)))⁻¹ * φ (finiteTodaJ θ q e 0) *
          φ (finiteTodaP e (θ * α)) := by
    intro α
    have hconj := congrArg φ (hToda.finiteTodaJ_eq_conj_finiteTodaP (θ * α))
    rw [map_mul, map_mul] at hconj
    have hinv_eq : φ (Ring.inverse (finiteTodaP e (θ * α))) =
        (φ (finiteTodaP e (θ * α)))⁻¹ := by
      have hP_uni := blockUnitriangular_blockToFlatAlgEquiv_finiteTodaP e (θ * α)
      have h1 : φ (finiteTodaP e (θ * α)) * φ (Ring.inverse (finiteTodaP e (θ * α))) = 1 := by
        rw [← map_mul, Ring.mul_inverse_cancel _ (isUnit_finiteTodaP e (θ * α)), map_one]
      calc
        φ (Ring.inverse (finiteTodaP e (θ * α)))
            = (φ (finiteTodaP e (θ * α)))⁻¹ *
                (φ (finiteTodaP e (θ * α)) * φ (Ring.inverse (finiteTodaP e (θ * α)))) :=
                (Matrix.nonsing_inv_mul_cancel_left _ _ hP_uni.isUnit_det).symm
        _ = (φ (finiteTodaP e (θ * α)))⁻¹ := by rw [h1, mul_one]
    rwa [hinv_eq] at hconj
  have hJflat_lim : Tendsto (fun α ↦ φ (finiteTodaJ θ q e (θ * α))) atTop (nhds J_lim_flat) := by
    have h1 : Tendsto (fun α ↦ (φ (finiteTodaP e (θ * α)))⁻¹ * φ (finiteTodaJ θ q e 0) *
        φ (finiteTodaP e (θ * α))) atTop
        (nhds (L_lim⁻¹ * φ (finiteTodaJ θ q e 0) * L_lim)) :=
      (hPinv_lim.mul_const _).mul hP_lim
    rw [hJ_lim_alg] at h1
    exact h1.congr fun α ↦ (hJflat_conj α).symm
  have hJ_lim_tri : J_lim_flat.BlockTriangular (blockRowIndex n p) := by
    let _ := U_X.invertibleOfIsUnitDet hUX_det
    exact (hUX.mul (Matrix.blockTriangular_diagonal d)).mul
      (Matrix.blockTriangular_inv_of_blockTriangular hUX)
  set J_lim := φ.symm J_lim_flat
  have hJ_lim : Tendsto (fun α ↦ finiteTodaJ θ q e (θ * α)) atTop (nhds J_lim) := by
    have h1 := ((continuous_blockToFlatAlgEquiv_symm n p 𝕜).tendsto J_lim_flat).comp hJflat_lim
    exact h1.congr fun α ↦ φ.symm_apply_apply _
  set qLim : Fin n → Matrix (Fin p) (Fin p) 𝕜 := fun k ↦ J_lim k k
  have hJlim_eq_R : J_lim = finiteTodaR qLim := by
    refine Matrix.ext fun i j ↦ ?_
    by_cases hij : i = j
    · subst hij
      rw [finiteTodaR_apply_self]
    · by_cases hsup : j.val = i.val + 1
      · have hconst : ∀ α, finiteTodaJ θ q e (θ * α) i j = 1 :=
          fun α ↦ finiteTodaJ_apply_superdiag θ q e (θ * α) hsup
        have hlim1 : Tendsto (fun α ↦ finiteTodaJ θ q e (θ * α) i j) atTop (nhds (J_lim i j)) :=
          (tendsto_matrix_iff.mp hJ_lim) i j
        have hlim2 : Tendsto (fun α ↦ finiteTodaJ θ q e (θ * α) i j) atTop (nhds 1) := by
          simp_rw [hconst]; exact tendsto_const_nhds
        rw [tendsto_nhds_unique hlim1 hlim2, finiteTodaR_apply_superdiag qLim hsup]
      · rw [finiteTodaR_apply_eq_zero qLim hij hsup]
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · have hgt1 : j.val > i.val + 1 := by
            have : i.val < j.val := hlt
            omega
          have hconst : ∀ α, finiteTodaJ θ q e (θ * α) i j = 0 :=
            fun α ↦ finiteTodaJ_apply_eq_zero_of_gt_succ θ q e (θ * α) hgt1
          have hlim1 : Tendsto (fun α ↦ finiteTodaJ θ q e (θ * α) i j)
              atTop (nhds (J_lim i j)) := (tendsto_matrix_iff.mp hJ_lim) i j
          have hlim2 : Tendsto (fun α ↦ finiteTodaJ θ q e (θ * α) i j) atTop (nhds 0) := by
            simp_rw [hconst]; exact tendsto_const_nhds
          rw [tendsto_nhds_unique hlim1 hlim2]
        · exact blockToFlatAlgEquiv_symm_eq_zero_of_lt hJ_lim_tri hgt
  rw [hJlim_eq_R] at hJ_lim
  have hLProd_lim : Tendsto (fun α ↦ φ (finiteTodaLProd θ e (θ * α))) atTop (nhds 1) := by
    have hP_succ : Tendsto (fun α ↦ φ (finiteTodaP e (θ * (α + 1)))) atTop (nhds L_lim) :=
      (tendsto_add_atTop_iff_nat 1).mpr hP_lim
    have h1 : Tendsto (fun α ↦ (φ (finiteTodaP e (θ * α)))⁻¹ *
        φ (finiteTodaP e (θ * (α + 1)))) atTop (nhds (L_lim⁻¹ * L_lim)) :=
      hPinv_lim.mul hP_succ
    rw [Matrix.nonsing_inv_mul L_lim hLlim.isUnit_det] at h1
    refine h1.congr fun α ↦ ?_
    have hP_uni := blockUnitriangular_blockToFlatAlgEquiv_finiteTodaP e (θ * α)
    rw [finiteTodaP_mul_succ, map_mul,
      Matrix.nonsing_inv_mul_cancel_left _ _ hP_uni.isUnit_det]
  have hLProd_inv_lim : Tendsto (fun α ↦ (φ (finiteTodaLProd θ e (θ * α)))⁻¹)
      atTop (nhds 1) := (tendsto_matrix_inv_one hLProd_lim).2
  have hRflat_lim : Tendsto (fun α ↦ φ (finiteTodaR (q (θ * α))))
      atTop (nhds (φ (finiteTodaR qLim))) := by
    have hJ_lim_R : φ (finiteTodaR qLim) = J_lim_flat := by
      rw [← hJlim_eq_R]; exact φ.apply_symm_apply J_lim_flat
    have h1 : Tendsto (fun α ↦ (φ (finiteTodaLProd θ e (θ * α)))⁻¹ *
        φ (finiteTodaJ θ q e (θ * α))) atTop (nhds (1 * J_lim_flat)) :=
      hLProd_inv_lim.mul hJflat_lim
    rw [one_mul, ← hJ_lim_R] at h1
    refine h1.congr fun α ↦ ?_
    have hLP_uni := blockUnitriangular_blockToFlatAlgEquiv_finiteTodaLProd θ e (θ * α)
    rw [finiteTodaJ_def, map_mul,
      Matrix.nonsing_inv_mul_cancel_left _ _ hLP_uni.isUnit_det]
  have hR_lim : Tendsto (fun α ↦ finiteTodaR (q (θ * α))) atTop (nhds (finiteTodaR qLim)) := by
    have h1 := ((continuous_blockToFlatAlgEquiv_symm n p 𝕜).tendsto
      (φ (finiteTodaR qLim))).comp hRflat_lim
    rw [φ.symm_apply_apply] at h1
    exact h1.congr fun α ↦ φ.symm_apply_apply _
  have hq_lim : ∀ k : Fin n, Tendsto (fun α ↦ q (θ * α) k) atTop (nhds (qLim k)) := by
    intro k
    have h1 := (tendsto_matrix_iff.mp hR_lim) k k
    simpa only [finiteTodaR_apply_self] using h1
  have hDiff_lim : Tendsto (fun α ↦ finiteTodaJ θ q e (θ * α) - finiteTodaR (q (θ * α)))
      atTop (nhds 0) := by
    simpa only [sub_self] using hJ_lim.sub hR_lim
  have hDiffFlat_lim : Tendsto
      (fun α ↦ φ (finiteTodaJ θ q e (θ * α)) - φ (finiteTodaR (q (θ * α)))) atTop (nhds 0) := by
    have hJ_lim_R : J_lim_flat = φ (finiteTodaR qLim) := by
      rw [← hJlim_eq_R, φ.apply_symm_apply]
    have h1 := hJflat_lim.sub hRflat_lim
    rwa [hJ_lim_R, sub_self] at h1
  have hchar : (φ (finiteTodaJ θ q e 0)).charpoly = ∏ k : Fin n, (qLim k).charpoly := by
    have hc1 : (φ (finiteTodaJ θ q e 0)).charpoly = (Matrix.diagonal d).charpoly := by
      change (blockToFlatAlgEquiv n p 𝕜 (finiteTodaJ θ q e 0)).charpoly = _
      rw [hJ0, mul_assoc X, Matrix.charpoly_mul_comm, mul_assoc,
        Matrix.nonsing_inv_mul X hXdet, mul_one]
    have hc2 : J_lim_flat.charpoly = (Matrix.diagonal d).charpoly := by
      dsimp [J_lim_flat]
      rw [mul_assoc U_X, Matrix.charpoly_mul_comm, mul_assoc,
        Matrix.nonsing_inv_mul U_X hUX_det, mul_one]
    have hJ_lim_R : J_lim_flat = φ (finiteTodaR qLim) := by
      rw [← hJlim_eq_R, φ.apply_symm_apply]
    rw [hc1, ← hc2, hJ_lim_R, charpoly_blockToFlatAlgEquiv_finiteTodaR]
  exact ⟨⟨L_lim, hLlim, hP_lim⟩, hDiff_lim, hDiffFlat_lim, ⟨qLim, hq_lim, hJ_lim, hchar⟩⟩

/-- Convergence of the generalized block qd-algorithm when all `n * p` eigenvalues of `𝒥_n^(0)`
have strictly descending moduli `StrictAnti (fun i ↦ ‖lam i‖)` and `X`, `X⁻¹` have unit dominant
leading principal block minors. -/
theorem hungryToda_tendsto_of_distinct_moduli {θ n p : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {q : ℕ → Fin n → Matrix (Fin p) (Fin p) 𝕜}
    {e : ℕ → Fin (n + 1) → Matrix (Fin p) (Fin p) 𝕜}
    (hToda : IsFiniteHungryTodaII θ n q e)
    {lam : Fin (n * p) → 𝕜} (hmod : StrictAnti (fun i : Fin (n * p) ↦ ‖lam i‖))
    {X : Matrix (Fin (n * p)) (Fin (n * p)) 𝕜} (hX : IsUnit X)
    (hJ0 : blockToFlatAlgEquiv n p 𝕜 (finiteTodaJ θ q e 0) =
      X * Matrix.diagonal lam * X⁻¹)
    (hX_minors : HasUnitLeadingBlockMinors X)
    (hXinv_minors : HasUnitLeadingBlockMinors X⁻¹) :
    (∃ L_lim : Matrix (Fin (n * p)) (Fin (n * p)) 𝕜,
      L_lim.BlockUnitriangular (toDual ∘ blockRowIndex n p) ∧
        Tendsto (fun α ↦ blockToFlatAlgEquiv n p 𝕜 (finiteTodaP e (θ * α)))
          atTop (nhds L_lim)) ∧
      Tendsto (fun α ↦ finiteTodaJ θ q e (θ * α) - finiteTodaR (q (θ * α)))
        atTop (nhds 0) ∧
      Tendsto (fun α ↦ blockToFlatAlgEquiv n p 𝕜 (finiteTodaJ θ q e (θ * α)) -
        blockToFlatAlgEquiv n p 𝕜 (finiteTodaR (q (θ * α)))) atTop (nhds 0) ∧
      ∃ qLim : Fin n → Matrix (Fin p) (Fin p) 𝕜,
        (∀ k : Fin n, Tendsto (fun α ↦ q (θ * α) k) atTop (nhds (qLim k))) ∧
          Tendsto (fun α ↦ finiteTodaJ θ q e (θ * α)) atTop (nhds (finiteTodaR qLim)) ∧
          (blockToFlatAlgEquiv n p 𝕜 (finiteTodaJ θ q e 0)).charpoly =
            ∏ k : Fin n, (qLim k).charpoly := by
  have hsum : ∑ _v : Fin (n * p), 1 = n * p := by simp
  have hinj : Function.Injective lam := fun i j hij ↦
    hmod.injective (congrArg norm hij)
  have hJ0' : blockToFlatAlgEquiv n p 𝕜 (finiteTodaJ θ q e 0) =
      X * Matrix.diagonal (expandedEigenvalues lam (fun _ ↦ 1) hsum) * X⁻¹ := by
    rwa [expandedEigenvalues_const_one]
  have hXtilde : HasUnitLeadingBlockMinors
      (X * inverseEigenvalueLowerFactor n p lam (fun _ ↦ 1) hsum X) := by
    rwa [inverseEigenvalueLowerFactor_const_one_of_injective n p hinj hsum X, mul_one]
  exact hungryToda_tendsto_of_multiplicities hToda hsum hmod hX hJ0' hXinv_minors hXtilde

end MainConvergence

/-! ### Joint non-vacuity witnesses (`n = 2, p = 2, θ = 2` over `ℝ`) -/

section NonVacuityWitnesses

private def IsPosUpperTwo (A : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  A 1 0 = 0 ∧ 0 < A 0 0 ∧ 0 < A 1 1

private def IsNonnegUpperTwo (B : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  B 1 0 = 0 ∧ 0 ≤ B 0 0 ∧ 0 ≤ B 1 1

private lemma isUnit_of_isPosUpperTwo {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : IsPosUpperTwo A) :
    IsUnit A := by
  rcases hA with ⟨h10, h00, h11⟩
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_fin_two, h10, mul_zero,
    sub_zero]
  exact ne_of_gt (mul_pos h00 h11)

private lemma ringInverse_entries_of_isPosUpperTwo {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : IsPosUpperTwo A) :
    Ring.inverse A 1 0 = 0 ∧
      Ring.inverse A 0 0 = (A 0 0)⁻¹ ∧
      Ring.inverse A 1 1 = (A 1 1)⁻¹ := by
  rcases hA with ⟨h10, h00, h11⟩
  rw [← Matrix.nonsing_inv_eq_ringInverse, Matrix.inv_def, Matrix.det_fin_two, h10, mul_zero,
    sub_zero, Ring.inverse_eq_inv, Matrix.adjugate_fin_two]
  have hne00 : A 0 0 ≠ 0 := ne_of_gt h00
  have hne11 : A 1 1 ≠ 0 := ne_of_gt h11
  refine ⟨?_, ?_, ?_⟩
  · simp [h10]
  · simp
    field_simp
  · simp
    field_simp

private lemma sweep_preserves_posUpperTwo {q : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ}
    {e : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ}
    (hq0 : IsPosUpperTwo (q 0)) (hq1 : IsPosUpperTwo (q 1))
    (he0 : e 0 = 0) (he2 : e (Fin.last 2) = 0) (he1 : IsNonnegUpperTwo (e 1)) :
    IsPosUpperTwo ((generalizedBlockQdSweep q e).1 0) ∧
      IsPosUpperTwo ((generalizedBlockQdSweep q e).1 1) ∧
      (generalizedBlockQdSweep q e).2 0 = 0 ∧
      (generalizedBlockQdSweep q e).2 (Fin.last 2) = 0 ∧
      IsNonnegUpperTwo ((generalizedBlockQdSweep q e).2 1) := by
  have hq'0_eq : (generalizedBlockQdSweep q e).1 0 = q 0 + e 1 := by
    have h := generalizedBlockQdSweep_fst_zero q e (by omega : 0 < 2)
    simpa [he0] using h
  have hq'0 : IsPosUpperTwo ((generalizedBlockQdSweep q e).1 0) := by
    rw [hq'0_eq]
    exact ⟨by simp [hq0.1, he1.1], add_pos_of_pos_of_nonneg hq0.2.1 he1.2.1,
      add_pos_of_pos_of_nonneg hq0.2.2 he1.2.2⟩
  obtain ⟨hinv10, hinv00, hinv11⟩ := ringInverse_entries_of_isPosUpperTwo hq'0
  have hqe10 : (q 1 * e 1) 1 0 = 0 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two, hq1.1, he1.1]
  have hqe00 : (q 1 * e 1) 0 0 = q 1 0 0 * e 1 0 0 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two, he1.1]
  have hqe11 : (q 1 * e 1) 1 1 = q 1 1 1 * e 1 1 1 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two, hq1.1]
  have he'1_eq : (generalizedBlockQdSweep q e).2 1 =
      (q 1 * e 1) * Ring.inverse ((generalizedBlockQdSweep q e).1 0) :=
    generalizedBlockQdSweep_snd_succ q e (i := 0) (by omega)
  have he'1_10 : (generalizedBlockQdSweep q e).2 1 1 0 = 0 := by
    rw [he'1_eq, Matrix.mul_apply, Fin.sum_univ_two, hqe10, zero_mul, zero_add, hinv10, mul_zero]
  have he'1_00 : (generalizedBlockQdSweep q e).2 1 0 0 =
      q 1 0 0 * e 1 0 0 * (q 0 0 0 + e 1 0 0)⁻¹ := by
    rw [he'1_eq, Matrix.mul_apply, Fin.sum_univ_two, hqe00, hinv10, mul_zero, add_zero,
      hinv00, hq'0_eq, Matrix.add_apply]
  have he'1_11 : (generalizedBlockQdSweep q e).2 1 1 1 =
      q 1 1 1 * e 1 1 1 * (q 0 1 1 + e 1 1 1)⁻¹ := by
    rw [he'1_eq, Matrix.mul_apply, Fin.sum_univ_two, hqe10, zero_mul, zero_add, hqe11,
      hinv11, hq'0_eq, Matrix.add_apply]
  have he'1 : IsNonnegUpperTwo ((generalizedBlockQdSweep q e).2 1) := by
    refine ⟨he'1_10, ?_, ?_⟩
    · rw [he'1_00]
      have hpos : 0 < q 0 0 0 + e 1 0 0 := add_pos_of_pos_of_nonneg hq0.2.1 he1.2.1
      exact mul_nonneg (mul_nonneg (le_of_lt hq1.2.1) he1.2.1) (inv_nonneg.mpr (le_of_lt hpos))
    · rw [he'1_11]
      have hpos : 0 < q 0 1 1 + e 1 1 1 := add_pos_of_pos_of_nonneg hq0.2.2 he1.2.2
      exact mul_nonneg (mul_nonneg (le_of_lt hq1.2.2) he1.2.2) (inv_nonneg.mpr (le_of_lt hpos))
  have hq'1_eq : (generalizedBlockQdSweep q e).1 1 =
      q 1 - (generalizedBlockQdSweep q e).2 1 := by
    have h := generalizedBlockQdSweep_fst_succ q e (i := 0) (by omega)
    have hi1 : (⟨(0 : Fin 2).val + 1, by omega⟩ : Fin 2) = 1 := rfl
    have hi2 : (⟨(0 : Fin 2).val + 2, by omega⟩ : Fin 3) = Fin.last 2 := rfl
    rw [hi1, hi2, he2, add_zero] at h
    exact h
  have hq'1 : IsPosUpperTwo ((generalizedBlockQdSweep q e).1 1) := by
    rw [hq'1_eq]
    refine ⟨by simp [hq1.1, he'1_10], ?_, ?_⟩
    · simp only [Matrix.sub_apply, he'1_00]
      have hpos : 0 < q 0 0 0 + e 1 0 0 := add_pos_of_pos_of_nonneg hq0.2.1 he1.2.1
      have hident : q 1 0 0 - q 1 0 0 * e 1 0 0 * (q 0 0 0 + e 1 0 0)⁻¹ =
          (q 1 0 0 * q 0 0 0) / (q 0 0 0 + e 1 0 0) := by
        have hne : q 0 0 0 + e 1 0 0 ≠ 0 := ne_of_gt hpos
        field_simp
        ring
      rw [hident]
      exact div_pos (mul_pos hq1.2.1 hq0.2.1) hpos
    · simp only [Matrix.sub_apply, he'1_11]
      have hpos : 0 < q 0 1 1 + e 1 1 1 := add_pos_of_pos_of_nonneg hq0.2.2 he1.2.2
      have hident : q 1 1 1 - q 1 1 1 * e 1 1 1 * (q 0 1 1 + e 1 1 1)⁻¹ =
          (q 1 1 1 * q 0 1 1) / (q 0 1 1 + e 1 1 1) := by
        have hne : q 0 1 1 + e 1 1 1 ≠ 0 := ne_of_gt hpos
        field_simp
        ring
      rw [hident]
      exact div_pos (mul_pos hq1.2.2 hq0.2.2) hpos
  exact ⟨hq'0, hq'1, generalizedBlockQdSweep_snd_zero q e,
    generalizedBlockQdSweep_snd_last q e, he'1⟩

private noncomputable def qdTrajectoryTwo (q₀ : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
    (e₀ e₁ : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ) :
    ℕ → (Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) ×
      (Fin 3 → Matrix (Fin 2) (Fin 2) ℝ) × (Fin 3 → Matrix (Fin 2) (Fin 2) ℝ)
  | 0 => (q₀, e₀, e₁)
  | α + 1 =>
      let st := qdTrajectoryTwo q₀ e₀ e₁ α
      let res := generalizedBlockQdSweep st.1 st.2.1
      (res.1, st.2.2, res.2)

private lemma isFiniteHungryTodaII_qdTrajectoryTwo {q₀ : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ}
    {e₀ e₁ : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ}
    (hq0 : IsPosUpperTwo (q₀ 0)) (hq1 : IsPosUpperTwo (q₀ 1))
    (hb0 : e₀ 0 = 0 ∧ e₀ (Fin.last 2) = 0) (he0 : IsNonnegUpperTwo (e₀ 1))
    (hb1 : e₁ 0 = 0 ∧ e₁ (Fin.last 2) = 0) (he1 : IsNonnegUpperTwo (e₁ 1)) :
    let q : ℕ → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun α ↦ (qdTrajectoryTwo q₀ e₀ e₁ α).1
    let e : ℕ → Fin 3 → Matrix (Fin 2) (Fin 2) ℝ := fun α ↦ (qdTrajectoryTwo q₀ e₀ e₁ α).2.1
    (∀ α, (q (α + 1), e (α + 2)) = generalizedBlockQdSweep (q α) (e α)) ∧
      IsFiniteHungryTodaII 2 2 q e := by
  intro q e
  have hinv : ∀ α,
      IsPosUpperTwo (q α 0) ∧ IsPosUpperTwo (q α 1) ∧
        (e α 0 = 0 ∧ e α (Fin.last 2) = 0) ∧ IsNonnegUpperTwo (e α 1) ∧
        ((qdTrajectoryTwo q₀ e₀ e₁ α).2.2 0 = 0 ∧
          (qdTrajectoryTwo q₀ e₀ e₁ α).2.2 (Fin.last 2) = 0) ∧
        IsNonnegUpperTwo ((qdTrajectoryTwo q₀ e₀ e₁ α).2.2 1) := by
    intro α
    induction α with
    | zero => exact ⟨hq0, hq1, hb0, he0, hb1, he1⟩
    | succ α ih =>
        rcases ih with ⟨hqa0, hqa1, ⟨hea0, hea2⟩, hea1, hnext_b, hnext_1⟩
        obtain ⟨hq'0, hq'1, he'0, he'2, he'1⟩ :=
          sweep_preserves_posUpperTwo hqa0 hqa1 hea0 hea2 hea1
        exact ⟨hq'0, hq'1, hnext_b, hnext_1, ⟨he'0, he'2⟩, he'1⟩
  have hstep : ∀ α, (q (α + 1), e (α + 2)) = generalizedBlockQdSweep (q α) (e α) :=
    fun α ↦ (Prod.eta _).symm
  refine ⟨hstep, isFiniteHungryTodaII_of_generalizedBlockQdSweep ?_ hstep ?_⟩
  · intro r hr
    exact (hinv r).2.2.1
  · intro α i hi
    have hi0 : i = 0 := Fin.ext (by omega)
    subst hi0
    exact isUnit_of_isPosUpperTwo (hinv (α + 1)).1

private lemma hasUnitLeadingBlockMinors_two_two_iff (M : Matrix (Fin 4) (Fin 4) ℝ) :
    HasUnitLeadingBlockMinors (n := 2) (p := 2) M ↔ M 0 0 * M 1 1 - M 0 1 * M 1 0 ≠ 0 := by
  rw [hasUnitLeadingBlockMinors_iff_det_ne_zero]
  constructor
  · intro h
    have h1 := h 1 (by omega) (by omega)
    simpa [Matrix.det_fin_two] using h1
  · intro h k hk hk0
    have hk1 : k = 1 := by omega
    subst hk1
    simpa [Matrix.det_fin_two] using h

/-- Joint non-vacuity witness for `hungryToda_tendsto_of_distinct_moduli` (`n = 2, p = 2, θ = 2`
over `ℝ`): constructs a genuinely non-commuting `2 × 2` block trajectory generated globally for
all `α : ℕ` by `generalizedBlockQdSweep` whose initial spectral matrix has `4` strictly descending
real eigenvalues `![8, 6, 2, 1]` and an explicit eigenvector matrix `X` satisfying `IsUnit X`,
`HasUnitLeadingBlockMinors X`, and `HasUnitLeadingBlockMinors X⁻¹`. -/
theorem exists_noncomm_hungryToda_distinct_moduli_witness :
    ∃ (q : ℕ → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
      (e : ℕ → Fin 3 → Matrix (Fin 2) (Fin 2) ℝ)
      (lam : Fin 4 → ℝ) (X : Matrix (Fin 4) (Fin 4) ℝ),
      (∀ α, (q (α + 1), e (α + 2)) = generalizedBlockQdSweep (q α) (e α)) ∧
        IsFiniteHungryTodaII 2 2 q e ∧
        q 0 0 * e 0 1 ≠ e 0 1 * q 0 0 ∧
        e 0 1 ≠ 0 ∧
        StrictAnti (fun i : Fin 4 ↦ ‖lam i‖) ∧
        IsUnit X ∧
        blockToFlatAlgEquiv 2 2 ℝ (finiteTodaJ 2 q e 0) = X * Matrix.diagonal lam * X⁻¹ ∧
        HasUnitLeadingBlockMinors (n := 2) (p := 2) X ∧
        HasUnitLeadingBlockMinors (n := 2) (p := 2) X⁻¹ := by
  let q₀ : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ
    | 0 => Matrix.of ![![4, 1], ![0, 3]]
    | 1 => Matrix.of ![![4, 0], ![0, 2]]
  let e₀ : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ
    | 1 => Matrix.of ![![1, 1], ![0, 2]]
    | _ => 0
  let e₁ : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ
    | 1 => Matrix.of ![![1, 0], ![0, 0]]
    | _ => 0
  let q : ℕ → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun α ↦ (qdTrajectoryTwo q₀ e₀ e₁ α).1
  let e : ℕ → Fin 3 → Matrix (Fin 2) (Fin 2) ℝ := fun α ↦ (qdTrajectoryTwo q₀ e₀ e₁ α).2.1
  have htraj := isFiniteHungryTodaII_qdTrajectoryTwo (q₀ := q₀) (e₀ := e₀) (e₁ := e₁)
    ⟨by norm_num [q₀], by norm_num [q₀], by norm_num [q₀]⟩
    ⟨by norm_num [q₀], by norm_num [q₀], by norm_num [q₀]⟩
    ⟨rfl, rfl⟩ ⟨by norm_num [e₀], by norm_num [e₀], by norm_num [e₀]⟩
    ⟨rfl, rfl⟩ ⟨by norm_num [e₁], by norm_num [e₁], by norm_num [e₁]⟩
  let lam : Fin 4 → ℝ := ![8, 6, 2, 1]
  let X : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of ![![1, -1, -1, 2], ![0, 1, 0, -7], ![4, -3, 2, 1], ![0, 3, 0, 14]]
  let Y : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of ![![1 / 3, 17 / 42, 1 / 6, 1 / 7], ![0, 2 / 5, 0, 1 / 5],
      ![-2 / 3, -1 / 6, 1 / 6, 0], ![0, -3 / 35, 0, 1 / 35]]
  have hXY : X * Y = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [X, Y, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  have hYX : Y * X = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [X, Y, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  have hX_unit : IsUnit X := ⟨⟨X, Y, hXY, hYX⟩, rfl⟩
  have hXdet : IsUnit X.det := (Matrix.isUnit_iff_isUnit_det X).mp hX_unit
  have hXinv_eq : X⁻¹ = Y := by
    calc
      X⁻¹ = X⁻¹ * (X * Y) := by rw [hXY, mul_one]
      _ = Y := Matrix.nonsing_inv_mul_cancel_left X Y hXdet
  have hJ0 : blockToFlatAlgEquiv 2 2 ℝ (finiteTodaJ 2 q e 0) =
      X * Matrix.diagonal lam * X⁻¹ := by
    rw [hXinv_eq]
    ext r c
    obtain ⟨⟨i, a⟩, rfl⟩ := finProdFinEquiv.surjective r
    obtain ⟨⟨j, b⟩, rfl⟩ := finProdFinEquiv.surjective c
    rw [blockToFlatAlgEquiv_apply, finiteTodaJ_def, finiteTodaLProd_succ, finiteTodaLProd_succ,
      finiteTodaLProd_zero, one_mul]
    simp only [Nat.zero_add, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_four]
    fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;>
      simp [q, e, qdTrajectoryTwo, q₀, e₀, e₁, X, Y, lam, finProdFinEquiv] <;> norm_num
  refine ⟨q, e, lam, X, htraj.1, htraj.2, ?_, ?_, ?_, hX_unit, hJ0, ?_, ?_⟩
  · intro hcomm
    have h01 := congrFun (congrFun hcomm 0) 1
    simp [q, e, qdTrajectoryTwo, q₀, e₀, Matrix.mul_apply, Fin.sum_univ_two] at h01
    norm_num at h01
  · intro hez
    have h00 := congrFun (congrFun hez 0) 0
    simp [e, qdTrajectoryTwo, e₀] at h00
  · intro u v huv
    fin_cases u <;> fin_cases v <;> simp [lam] at huv ⊢ <;> norm_num
  · rw [hasUnitLeadingBlockMinors_two_two_iff]
    norm_num [X]
  · rw [hXinv_eq, hasUnitLeadingBlockMinors_two_two_iff]
    norm_num [Y]

/-- Joint non-vacuity witness for `hungryToda_tendsto_of_multiplicities` (`n = 2, p = 2, θ = 2,
s = 3 < 4` over `ℝ`): constructs a genuinely non-commuting `2 × 2` block trajectory generated
globally for all `α : ℕ` by `generalizedBlockQdSweep` whose initial spectral matrix has repeated
eigenvalues `lam = ![12, 6, 1]` with multiplicities `η = ![1, 2, 1]`, non-identity
`inverseEigenvalueLowerFactor 2 2 lam η hsum X ≠ 1`, and unit dominant leading principal block
minors on `X`, `X⁻¹`, and `X * inverseEigenvalueLowerFactor 2 2 lam η hsum X`. -/
theorem exists_noncomm_hungryToda_multiplicities_witness :
    ∃ (q : ℕ → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
      (e : ℕ → Fin 3 → Matrix (Fin 2) (Fin 2) ℝ)
      (lam : Fin 3 → ℝ) (η : Fin 3 → ℕ) (hsum : ∑ v : Fin 3, η v = 2 * 2)
      (X : Matrix (Fin 4) (Fin 4) ℝ),
      (∀ α, (q (α + 1), e (α + 2)) = generalizedBlockQdSweep (q α) (e α)) ∧
        IsFiniteHungryTodaII 2 2 q e ∧
        q 0 0 * e 0 1 ≠ e 0 1 * q 0 0 ∧
        e 0 1 ≠ 0 ∧
        η 1 = 2 ∧
        StrictAnti (fun v : Fin 3 ↦ ‖lam v‖) ∧
        IsUnit X ∧
        blockToFlatAlgEquiv 2 2 ℝ (finiteTodaJ 2 q e 0) =
          X * Matrix.diagonal (expandedEigenvalues lam η hsum) * X⁻¹ ∧
        inverseEigenvalueLowerFactor 2 2 lam η hsum X ≠ 1 ∧
        HasUnitLeadingBlockMinors (n := 2) (p := 2) X ∧
        HasUnitLeadingBlockMinors (n := 2) (p := 2) X⁻¹ ∧
        HasUnitLeadingBlockMinors (n := 2) (p := 2)
          (X * inverseEigenvalueLowerFactor 2 2 lam η hsum X) := by
  let q₀ : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ
    | 0 => Matrix.of ![![9, 0], ![0, 3]]
    | 1 => Matrix.of ![![8, -2], ![0, 2]]
  let e₀ : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ
    | 1 => Matrix.of ![![1, -1], ![0, 2]]
    | _ => 0
  let e₁ : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ
    | 1 => Matrix.of ![![0, 2], ![0, 0]]
    | _ => 0
  let q : ℕ → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun α ↦ (qdTrajectoryTwo q₀ e₀ e₁ α).1
  let e : ℕ → Fin 3 → Matrix (Fin 2) (Fin 2) ℝ := fun α ↦ (qdTrajectoryTwo q₀ e₀ e₁ α).2.1
  have htraj := isFiniteHungryTodaII_qdTrajectoryTwo (q₀ := q₀) (e₀ := e₀) (e₁ := e₁)
    ⟨by norm_num [q₀], by norm_num [q₀], by norm_num [q₀]⟩
    ⟨by norm_num [q₀], by norm_num [q₀], by norm_num [q₀]⟩
    ⟨rfl, rfl⟩ ⟨by norm_num [e₀], by norm_num [e₀], by norm_num [e₀]⟩
    ⟨rfl, rfl⟩ ⟨by norm_num [e₁], by norm_num [e₁], by norm_num [e₁]⟩
  let lam : Fin 3 → ℝ := ![12, 6, 1]
  let η : Fin 3 → ℕ := ![1, 2, 1]
  have hsum : ∑ v : Fin 3, η v = 2 * 2 := by decide
  let d₄ : Fin 4 → ℝ := ![12, 6, 6, 1]
  have hd_eq : expandedEigenvalues lam η hsum = d₄ := by
    have hcum0 : eigenvalueBlockCumulative η 0 = 0 := by decide
    have hcum1 : eigenvalueBlockCumulative η 1 = 1 := by decide
    have hcum2 : eigenvalueBlockCumulative η 2 = 3 := by decide
    ext r
    fin_cases r
    · exact expandedEigenvalues_apply_offset lam η hsum (v := 0)
        (by simp [hcum0]) (by simp [hcum0, η])
    · exact expandedEigenvalues_apply_offset lam η hsum (v := 1)
        (by simp [hcum1]) (by simp [hcum1, η])
    · exact expandedEigenvalues_apply_offset lam η hsum (v := 1)
        (by simp [hcum1]) (by simp [hcum1, η])
    · exact expandedEigenvalues_apply_offset lam η hsum (v := 2)
        (by simp [hcum2]) (by simp [hcum2, η])
  let X : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of ![![1, 0, -1, -1], ![0, 1, 0, -11], ![3, 0, 3, 8], ![0, 3, 0, 22]]
  let Y : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of ![![1 / 2, 1 / 22, 1 / 6, -1 / 66], ![0, 2 / 5, 0, 1 / 5],
      ![-1 / 2, 1 / 10, 1 / 6, -1 / 30], ![0, -3 / 55, 0, 1 / 55]]
  let L_Y : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0], ![-1, 4 / 11, 1, 0], ![0, -3 / 22, 0, 1]]
  let U_Y : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of ![![1 / 2, 1 / 22, 1 / 6, -1 / 66], ![0, 2 / 5, 0, 1 / 5],
      ![0, 0, 1 / 3, -4 / 33], ![0, 0, 0, 1 / 22]]
  have hXY : X * Y = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [X, Y, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  have hYX : Y * X = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [X, Y, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  have hX_unit : IsUnit X := ⟨⟨X, Y, hXY, hYX⟩, rfl⟩
  have hXdet : IsUnit X.det := (Matrix.isUnit_iff_isUnit_det X).mp hX_unit
  have hXinv_eq : X⁻¹ = Y := by
    calc
      X⁻¹ = X⁻¹ * (X * Y) := by rw [hXY, mul_one]
      _ = Y := Matrix.nonsing_inv_mul_cancel_left X Y hXdet
  have hXinv_minors : HasUnitLeadingBlockMinors (n := 2) (p := 2) X⁻¹ := by
    rw [hXinv_eq, hasUnitLeadingBlockMinors_two_two_iff]
    norm_num [Y]
  have hb0 : blockRowIndex 2 2 0 = 0 := blockRowIndex_finProdFinEquiv 2 2 0 0
  have hb1 : blockRowIndex 2 2 1 = 0 := blockRowIndex_finProdFinEquiv 2 2 0 1
  have hb2 : blockRowIndex 2 2 2 = 1 := blockRowIndex_finProdFinEquiv 2 2 1 0
  have hb3 : blockRowIndex 2 2 3 = 1 := blockRowIndex_finProdFinEquiv 2 2 1 1
  have hLY_uni : L_Y.BlockUnitriangular (toDual ∘ blockRowIndex 2 2) := by
    rw [Matrix.blockUnitriangular_iff]
    refine ⟨fun r c hcr ↦ ?_, fun r c hrc ↦ ?_⟩
    · have hlt : blockRowIndex 2 2 r < blockRowIndex 2 2 c := toDual_lt_toDual.mp hcr
      fin_cases r <;> fin_cases c <;> simp [hb0, hb1, hb2, hb3, L_Y] at hlt ⊢
    · have heq : blockRowIndex 2 2 r = blockRowIndex 2 2 c := toDual.injective hrc
      fin_cases r <;> fin_cases c <;> simp [hb0, hb1, hb2, hb3, L_Y] at heq ⊢
  have hUY_tri : U_Y.BlockTriangular (blockRowIndex 2 2) := by
    intro r c hcr
    fin_cases r <;> fin_cases c <;> simp [hb0, hb1, hb2, hb3, U_Y] at hcr ⊢
  have hY_LU : X⁻¹ = L_Y * U_Y := by
    rw [hXinv_eq]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Y, L_Y, U_Y, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  have htilde_eq : inverseEigenvalueLowerFactor 2 2 lam η hsum X =
      Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 4 / 11, 1, 0], ![0, 0, 0, 1]] := by
    rw [inverseEigenvalueLowerFactor_eq_of_blockLU lam η hsum hX_unit hXinv_minors
      hLY_uni hUY_tri hY_LU]
    ext r c
    rw [equalEigenvalueLowerFactor_apply, hd_eq]
    fin_cases r <;> fin_cases c <;>
      simp [hb0, hb1, hb2, hb3, L_Y, d₄]
  have hJ0 : blockToFlatAlgEquiv 2 2 ℝ (finiteTodaJ 2 q e 0) =
      X * Matrix.diagonal (expandedEigenvalues lam η hsum) * X⁻¹ := by
    rw [hd_eq, hXinv_eq]
    change blockToFlatAlgEquiv 2 2 ℝ (finiteTodaJ 2 q e 0) =
      (X * (Matrix.diagonal d₄ : Matrix (Fin 4) (Fin 4) ℝ) * Y : Matrix (Fin 4) (Fin 4) ℝ)
    ext r c
    obtain ⟨⟨i, a⟩, rfl⟩ := finProdFinEquiv.surjective r
    obtain ⟨⟨j, b⟩, rfl⟩ := finProdFinEquiv.surjective c
    rw [blockToFlatAlgEquiv_apply, finiteTodaJ_def, finiteTodaLProd_succ, finiteTodaLProd_succ,
      finiteTodaLProd_zero, one_mul]
    simp only [Nat.zero_add, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_four]
    fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;>
      simp [q, e, qdTrajectoryTwo, q₀, e₀, e₁, X, Y, d₄, finProdFinEquiv] <;> norm_num
  refine ⟨q, e, lam, η, hsum, X, htraj.1, htraj.2, ?_, ?_, rfl, ?_,
    hX_unit, hJ0, ?_, ?_, hXinv_minors, ?_⟩
  · intro hcomm
    have h01 := congrFun (congrFun hcomm 0) 1
    simp [q, e, qdTrajectoryTwo, q₀, e₀, Matrix.mul_apply, Fin.sum_univ_two] at h01
  · intro hez
    have h00 := congrFun (congrFun hez 0) 0
    simp [e, qdTrajectoryTwo, e₀] at h00
  · intro u v huv
    fin_cases u <;> fin_cases v <;> simp [lam] at huv ⊢; norm_num
  · intro h1
    have h21 := congrFun (congrFun h1 2) 1
    rw [htilde_eq] at h21
    norm_num at h21
  · rw [hasUnitLeadingBlockMinors_two_two_iff]
    norm_num [X]
  · rw [htilde_eq, hasUnitLeadingBlockMinors_two_two_iff]
    simp [X, Matrix.mul_apply, Fin.sum_univ_four]

end NonVacuityWitnesses

end Papers.arxiv_2404_13492
