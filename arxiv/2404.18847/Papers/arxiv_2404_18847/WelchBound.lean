module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Gonzalez Avella, Jakub Czartowski,
   Dardo Goyeneche, Karol Życzkowski, "Cyclic measurements and simplified quantum state
   tomography", arXiv:2404.18847 (v4), https://arxiv.org/abs/2404.18847, DOI:
   https://doi.org/10.22331/q-2025-06-04-1763. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_18847.Defs

/-!
# Welch Bound, Design Characterizations, Qubit Cyclic MUB, and Non-Vacuity Witnesses

Foundational structural theorems, polynomial and Welch-bound characterizations, symmetry and
monotonicity properties, the single-qubit cyclic MUB benchmark, and positive/negative non-vacuity
witnesses for the definitions in `Papers.arxiv_2404_18847.Defs`:

1. **Symmetric subspace dimension and Welch bound**: `trace_symSubspaceProj`,
   `welchBound_le_framePotential`, `isComplexProjectiveDesign_iff_welchBound_eq`,
   `isComplexProjectiveDesign_mono`, `isWeightedComplexProjectiveDesign_mono`,
   `isComplexProjectiveDesign_unitary_image`, `isComplexProjectiveDesign_phase_mul`,
   `isWeightedComplexProjectiveDesign_const_iff`, `isApproxComplexProjectiveDesign_zero_iff`,
   `IsApproxComplexProjectiveDesign.nonneg_eps`.
2. **Balanced homogeneous polynomial characterization**: `balancedPolyEval`,
   `balancedPolyEval_eq_trace`, `isComplexProjectiveDesign_iff_balancedPoly`,
   `isWeightedComplexProjectiveDesign_iff_balancedPoly`.
3. **Simplex and cyclic design equivalences and monotonicity**: `isSimplexDesign_iff_monomials`,
   `isSimplexDesign_mono`, `isCyclicDesign_iff_welchBound_eq`, `isCyclicDesign_mono`.
4. **Robust and skew complex Hadamard matrices**: `isRobustComplexHadamard_iff_entries`,
   `IsSkewHadamard.isRobustComplexHadamard`.
5. **Single-qubit cyclic MUB and closed cycle**: `qubitCyclicMUBMat`,
   `qubitCyclicMUBMat_mem_unitaryGroup`, `qubitCyclicMUBMat_isCyclicMUB`,
   `qubitCyclicMUBMat_isCyclicDesign_two`, `qubitCyclicMUBMat_pow_three`,
   `qubitCyclicMUBMat_rephased_pow_three`, `qubitCyclicMUBMat_rephased_isCyclicMUB`.
6. **Positive and negative non-vacuity witnesses**: `stdBasisVec_isComplexProjectiveDesign_one`,
   `not_isComplexProjectiveDesign_stdBasisVec_two`, `not_isCyclicMUB_one_two`,
   `not_isCyclicDesign_one_two`, `uniformProbVec_isSimplexDesign_one`,
   `not_uniformProbVec_isSimplexDesign_two`, `not_mem_doublyStochastic_zero_two`,
   `not_isUnistochastic_zero_two`, `skewHadamardTwo`, `skewHadamardTwo_isSkewHadamard`,
   `skewHadamardTwo_isRobustComplexHadamard`, `not_isComplexHadamard_zero_two`.

## Main declarations

In `Papers.arxiv_2404_18847`: `trace_symSubspaceProj`, `welchBound_le_framePotential`,
`isComplexProjectiveDesign_iff_welchBound_eq`, `isComplexProjectiveDesign_mono`,
`isComplexProjectiveDesign_unitary_image`, `isComplexProjectiveDesign_phase_mul`,
`balancedPolyEval`, `balancedPolyEval_eq_trace`, `isComplexProjectiveDesign_iff_balancedPoly`,
`isWeightedComplexProjectiveDesign_iff_balancedPoly`, `isSimplexDesign_iff_monomials`,
`isSimplexDesign_mono`, `isCyclicDesign_iff_welchBound_eq`, `isCyclicDesign_mono`,
`isRobustComplexHadamard_iff_entries`, `IsSkewHadamard.isRobustComplexHadamard`,
`qubitCyclicMUBMat`, `qubitCyclicMUBMat_mem_unitaryGroup`, `qubitCyclicMUBMat_isCyclicMUB`,
`qubitCyclicMUBMat_isCyclicDesign_two`, `qubitCyclicMUBMat_pow_three`, `skewHadamardTwo`,
`skewHadamardTwo_isSkewHadamard`, `skewHadamardTwo_isRobustComplexHadamard`.

## Source correspondence

- `Paper.tex`, Section 2 (`sec:setting`): single-qubit cyclic MUB
  (`U1`) and closed-cycle remark, balanced-polynomial and $t$-copy projective design equivalence,
  Welch bound and saturation (`WB`), monomial characterization of simplex $t$-designs
  (`eq:general_simplex_av`), robust and skew complex Hadamard matrices; Section 3.2 (`res2`):
  $\varepsilon$-approximate projective designs (`dfn:epsilon_des`).

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace Matrix ComplexConjugate

namespace Papers.arxiv_2404_18847

private lemma mul_star_self_complex (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma sum_star_mul_self_eq_norm_sq {d : ℕ} (ψ : EuclideanSpace ℂ (Fin d)) :
    (∑ α : Fin d, star (ψ α) * ψ α) = (‖ψ‖ ^ 2 : ℂ) := by
  rw [← Complex.ofReal_pow, EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [mul_comm, mul_star_self_complex]

private lemma inner_eq_sum_star {d : ℕ} (φ ψ : EuclideanSpace ℂ (Fin d)) :
    ⟪φ, ψ⟫_ℂ = ∑ α : Fin d, star (φ α) * ψ α := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun α _ ↦ by rw [RCLike.inner_apply, Complex.star_def, mul_comm]

private lemma one_le_dim_of_norm_eq_one {d : ℕ} {ψ : EuclideanSpace ℂ (Fin d)} (hψ : ‖ψ‖ = 1) :
    1 ≤ d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have h0 : ψ = 0 := by ext α; exact Fin.elim0 α
    rw [h0, norm_zero] at hψ
    exact absurd hψ zero_ne_one
  · exact hd

/-! ### 1. Symmetric Subspace Dimension, Welch Bound, Saturation, and Symmetries -/

section WelchBoundAndSymmetries

private noncomputable def partialTraceLast {d t : ℕ}
    (M : Matrix (Fin (t + 1) → Fin d) (Fin (t + 1) → Fin d) ℂ) :
    Matrix (Fin t → Fin d) (Fin t → Fin d) ℂ :=
  Matrix.of fun i j ↦ ∑ α : Fin d, M (Fin.snoc i α) (Fin.snoc j α)

private lemma partialTraceLast_smul {d t : ℕ} (c : ℂ)
    (M : Matrix (Fin (t + 1) → Fin d) (Fin (t + 1) → Fin d) ℂ) :
    partialTraceLast (c • M) = c • partialTraceLast M := by
  ext i j
  simp [partialTraceLast, Finset.mul_sum]

private lemma partialTraceLast_sum {d t : ℕ} {ι : Type*} (s : Finset ι)
    (F : ι → Matrix (Fin (t + 1) → Fin d) (Fin (t + 1) → Fin d) ℂ) :
    partialTraceLast (∑ x ∈ s, F x) = ∑ x ∈ s, partialTraceLast (F x) := by
  ext i j
  simp only [partialTraceLast, Matrix.of_apply, Matrix.sum_apply]
  exact Finset.sum_comm

private lemma trace_partialTraceLast {d t : ℕ}
    (M : Matrix (Fin (t + 1) → Fin d) (Fin (t + 1) → Fin d) ℂ) :
    (partialTraceLast M).trace = M.trace := by
  rw [Matrix.trace, Matrix.trace]
  change (∑ i : Fin t → Fin d, ∑ α : Fin d, M (Fin.snoc i α) (Fin.snoc i α)) = ∑ k, M k k
  rw [← Fintype.sum_prod_type
    (fun p : (Fin t → Fin d) × Fin d ↦ M (Fin.snoc p.1 p.2) (Fin.snoc p.1 p.2))]
  let e : (Fin t → Fin d) × Fin d ≃ (Fin (t + 1) → Fin d) :=
    { toFun := fun p ↦ Fin.snoc p.1 p.2
      invFun := fun f ↦ (Fin.init f, f (Fin.last t))
      left_inv := fun ⟨i, α⟩ ↦ Prod.ext (by ext x; simp [Fin.init]) (by simp)
      right_inv := Fin.snoc_init_self }
  exact Fintype.sum_equiv e _ _ (fun _ ↦ rfl)

private lemma partialTraceLast_tensorPowerProj {d : ℕ} (t : ℕ) (ψ : EuclideanSpace ℂ (Fin d)) :
    partialTraceLast (tensorPowerProj (t + 1) ψ) =
      ((‖ψ‖ ^ 2 : ℝ) : ℂ) • tensorPowerProj t ψ := by
  ext i j
  simp only [partialTraceLast, Matrix.of_apply, tensorPowerProj_apply, Fin.prod_univ_castSucc,
    Fin.snoc_castSucc, Fin.snoc_last, star_mul', Matrix.smul_apply, smul_eq_mul]
  have hterm : ∀ α ∈ Finset.univ,
      ((∏ r : Fin t, ψ (i r)) * ψ α) * (star (∏ r : Fin t, ψ (j r)) * star (ψ α)) =
        (ψ α * star (ψ α)) * ((∏ r : Fin t, ψ (i r)) * star (∏ r : Fin t, ψ (j r))) :=
    fun α _ ↦ by ring
  have hsum : (∑ α : Fin d, ψ α * star (ψ α)) = ((‖ψ‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_pow, ← sum_star_mul_self_eq_norm_sq ψ]
    exact Finset.sum_congr rfl fun α _ ↦ mul_comm _ _
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, hsum]

private def liftPerm {t : ℕ} (τ : Equiv.Perm (Fin t)) : Equiv.Perm (Fin (t + 1)) where
  toFun := Fin.lastCases (Fin.last t) (fun x ↦ (τ x).castSucc)
  invFun := Fin.lastCases (Fin.last t) (fun x ↦ (τ.symm x).castSucc)
  left_inv r := by refine Fin.lastCases ?_ (fun x ↦ ?_) r <;> simp
  right_inv r := by refine Fin.lastCases ?_ (fun x ↦ ?_) r <;> simp

private def restrictPerm {t : ℕ} (σ : Equiv.Perm (Fin (t + 1)))
    (hσ : σ (Fin.last t) = Fin.last t) : Equiv.Perm (Fin t) where
  toFun x := (σ x.castSucc).castPred fun h ↦
    Fin.castSucc_ne_last x (σ.injective (h.trans hσ.symm))
  invFun x := (σ.symm x.castSucc).castPred fun h ↦ by
    have hsymm : σ.symm (Fin.last t) = Fin.last t := by
      conv_lhs => rw [← hσ]
      exact σ.symm_apply_apply (Fin.last t)
    exact Fin.castSucc_ne_last x (σ.symm.injective (h.trans hsymm.symm))
  left_inv x := by ext; simp
  right_inv x := by ext; simp

private def permSuccEquiv (t : ℕ) :
    Fin (t + 1) × Equiv.Perm (Fin t) ≃ Equiv.Perm (Fin (t + 1)) where
  toFun p := Equiv.swap (Fin.last t) p.1 * liftPerm p.2
  invFun σ := (σ (Fin.last t),
    restrictPerm (Equiv.swap (Fin.last t) (σ (Fin.last t)) * σ) (by simp))
  left_inv := fun ⟨y, τ⟩ ↦ by
    have hy : (Equiv.swap (Fin.last t) y * liftPerm τ) (Fin.last t) = y := by
      dsimp [liftPerm]
      simp
    refine Prod.ext hy (Equiv.ext fun x ↦ Fin.castSucc_inj.mp ?_)
    simp only [restrictPerm, Equiv.coe_fn_mk, Fin.castSucc_castPred]
    rw [hy, ← mul_assoc, Equiv.swap_mul_self, one_mul]
    dsimp [liftPerm]
    simp
  right_inv σ := by
    ext r
    refine Fin.lastCases ?_ (fun x ↦ ?_) r <;> simp [liftPerm, restrictPerm]

private lemma snoc_swap_eq {d t : ℕ} (j : Fin t → Fin d) (α : Fin d) (y : Fin (t + 1))
    (hy : α = (Fin.snoc j α : Fin (t + 1) → Fin d) y) (z : Fin (t + 1)) :
    (Fin.snoc j α : Fin (t + 1) → Fin d) (Equiv.swap (Fin.last t) y z) =
      (Fin.snoc j α : Fin (t + 1) → Fin d) z := by
  by_cases h1 : z = Fin.last t
  · subst h1
    rw [Equiv.swap_apply_left, ← hy, Fin.snoc_last]
  · by_cases h2 : z = y
    · subst h2
      rw [Equiv.swap_apply_right, Fin.snoc_last]
      exact hy
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

private lemma partialTraceLast_permMatrix_succ (d t : ℕ) (y : Fin (t + 1))
    (τ : Equiv.Perm (Fin t)) :
    partialTraceLast (permMatrix d (t + 1) (permSuccEquiv t (y, τ))) =
      (if y = Fin.last t then (d : ℂ) else 1) • permMatrix d t τ := by
  ext i j
  simp only [partialTraceLast, Matrix.of_apply, permMatrix_apply, permSuccEquiv,
    Equiv.coe_fn_mk, Matrix.smul_apply, smul_eq_mul]
  let σ : Equiv.Perm (Fin (t + 1)) := Equiv.swap (Fin.last t) y * liftPerm τ
  have hiff : ∀ α : Fin d,
      (∀ r : Fin (t + 1), (Fin.snoc i α : Fin (t + 1) → Fin d) r =
        (Fin.snoc j α : Fin (t + 1) → Fin d) (σ r)) ↔
        (α = (Fin.snoc j α : Fin (t + 1) → Fin d) y ∧ ∀ x : Fin t, i x = j (τ x)) := fun α ↦ by
    have hlast_eq : σ (Fin.last t) = y := by
      dsimp [σ, liftPerm]
      simp
    refine ⟨fun h ↦ ⟨by simpa [hlast_eq] using h (Fin.last t), fun x ↦ ?_⟩,
      fun ⟨hy, hτ⟩ r ↦ ?_⟩
    · have hy : α = (Fin.snoc j α : Fin (t + 1) → Fin d) y := by
        simpa [hlast_eq] using h (Fin.last t)
      have hx := h x.castSucc
      have hcast : σ x.castSucc = Equiv.swap (Fin.last t) y (τ x).castSucc := by
        dsimp [σ, liftPerm]
        simp
      rw [hcast, snoc_swap_eq j α y hy] at hx
      simpa using hx
    · change (Fin.snoc i α : Fin (t + 1) → Fin d) r =
        (Fin.snoc j α : Fin (t + 1) → Fin d) (Equiv.swap (Fin.last t) y (liftPerm τ r))
      rw [snoc_swap_eq j α y hy]
      refine Fin.lastCases ?_ (fun x ↦ ?_) r <;> dsimp [liftPerm] <;> simp [hτ]
  have hcongr : ∀ α ∈ Finset.univ,
      (if (∀ r, (Fin.snoc i α : Fin (t + 1) → Fin d) r =
        (Fin.snoc j α : Fin (t + 1) → Fin d) (σ r)) then (1 : ℂ) else 0) =
        if (α = (Fin.snoc j α : Fin (t + 1) → Fin d) y ∧ ∀ x, i x = j (τ x)) then 1 else 0 := by
    intro α _
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd ((hiff α).mp h1) h2
    · exact absurd ((hiff α).mpr h2) h1
    · rfl
  rw [Finset.sum_congr rfl hcongr]
  by_cases hτ : ∀ x, i x = j (τ x)
  · simp only [hτ]
    refine Fin.lastCases ?_ (fun b ↦ ?_) y <;> simp [Fin.snoc_castSucc]
  · simp [hτ]

private lemma partialTraceLast_symSubspaceProj (d t : ℕ) :
    partialTraceLast (symSubspaceProj d (t + 1)) =
      (((d : ℂ) + (t : ℂ)) / ((t : ℂ) + 1)) • symSubspaceProj d t := by
  rw [symSubspaceProj_def, partialTraceLast_smul, partialTraceLast_sum]
  rw [← Fintype.sum_equiv (permSuccEquiv t)
    (fun p ↦ partialTraceLast (permMatrix d (t + 1) (permSuccEquiv t p)))
    (fun σ ↦ partialTraceLast (permMatrix d (t + 1) σ)) (fun _ ↦ rfl), Fintype.sum_prod_type]
  simp_rw [partialTraceLast_permMatrix_succ, ← Finset.smul_sum, Fin.sum_univ_castSucc]
  simp only [Fin.castSucc_ne_last, ↓reduceIte, one_smul, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, ← add_smul, symSubspaceProj_def, smul_smul,
    add_comm ((t : ℂ))]
  congr 1
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have ht : (t : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero t
  have hfac : (Nat.factorial t : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero t)
  rw [add_comm (1 : ℂ) (t : ℂ)]
  field_simp [ht, hfac]

/-- The trace of the symmetric-subspace projector $\Pi_{\mathrm{sym}}$ on
$(\mathbb{C}^d)^{\otimes t}$ equals $\binom{d + t - 1}{t}$. -/
@[simp] theorem trace_symSubspaceProj (d t : ℕ) :
    (symSubspaceProj d t).trace = (Nat.choose (d + t - 1) t : ℂ) := by
  induction t with
  | zero =>
    have h0 : symSubspaceProj d 0 = 1 := by
      ext i j
      rw [symSubspaceProj_def]
      have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 0))) = {1} := Finset.univ_unique
      rw [huniv, Finset.sum_singleton]
      simp [Matrix.one_apply, Subsingleton.elim i j]
    rw [h0, Matrix.trace_one]
    simp
  | succ t ih =>
    rw [← trace_partialTraceLast, partialTraceLast_symSubspaceProj, Matrix.trace_smul, ih,
      smul_eq_mul]
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp only [Nat.cast_zero, zero_add]
      rcases Nat.eq_zero_or_pos t with rfl | ht
      · simp
      · simp [Nat.choose_eq_zero_of_lt (Nat.sub_lt ht Nat.one_pos)]
    · have hsub1 : d + t - 1 + 1 = d + t := by omega
      have hsub2 : d + (t + 1) - 1 = d + t := by omega
      have hchoose : ((d : ℂ) + (t : ℂ)) * (Nat.choose (d + t - 1) t : ℂ) =
          ((t : ℂ) + 1) * (Nat.choose (d + t) (t + 1) : ℂ) := by
        exact_mod_cast (by simpa [hsub1, mul_comm] using Nat.add_one_mul_choose_eq (d + t - 1) t)
      have ht : (t : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero t
      rw [hsub2, div_mul_eq_mul_div, hchoose, mul_div_cancel_left₀ _ ht]

private lemma trace_empiricalTensorProj_sq {d : ℕ} (t : ℕ) {ι : Type*} (s : Finset ι)
    (ψ : ι → EuclideanSpace ℂ (Fin d)) :
    (empiricalTensorProj t s ψ * empiricalTensorProj t s ψ).trace = (framePotential t s ψ : ℂ) := by
  rw [empiricalTensorProj_def, Matrix.smul_mul, mul_smul_comm, smul_smul,
    Matrix.trace_smul, smul_eq_mul, Finset.sum_mul]
  have hinner : ∀ i ∈ s,
      (tensorPowerProj t (ψ i) * ∑ j ∈ s, tensorPowerProj t (ψ j)).trace =
        ∑ j ∈ s, ((‖⟪ψ i, ψ j⟫_ℂ‖ ^ (2 * t) : ℝ) : ℂ) := fun i _ ↦ by
    rw [Matrix.mul_sum, Matrix.trace_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [trace_tensorPowerProj_mul, Complex.ofReal_pow]
  rw [Matrix.trace_sum, Finset.sum_congr rfl hinner, framePotential_def]
  push_cast
  ring

private lemma trace_sub_proj_sq {α : Type*} [Fintype α]
    (S P : Matrix α α ℂ) (c : ℂ) (hP2 : P * P = P) (hSP : S * P = S) (hPS : P * S = S)
    (htrS : S.trace = 1) (hc : c * P.trace = 1) :
    ((S - c • P) * (S - c • P)).trace = (S * S).trace - c := by
  have h1 : S * (c • P) = c • S := by rw [mul_smul_comm, hSP]
  have h2 : (c • P) * S = c • S := by rw [Matrix.smul_mul, hPS]
  have h3 : (c • P) * (c • P) = (c * c) • P := by
    rw [Matrix.smul_mul, mul_smul_comm, smul_smul, hP2]
  have hexp : (S - c • P) * (S - c • P) =
      S * S - S * (c • P) - (c • P) * S + (c • P) * (c • P) := by
    simp only [sub_mul, mul_sub]
    abel
  rw [hexp, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, h1, h2, h3, Matrix.trace_smul,
    Matrix.trace_smul, htrS, smul_eq_mul, smul_eq_mul, mul_one, mul_assoc, hc, mul_one]
  ring

private lemma trace_diff_sq_eq_sum_norm_sq {d t : ℕ} (hd : 1 ≤ d) {ι : Type*} {s : Finset ι}
    (hs : s.Nonempty) {ψ : ι → EuclideanSpace ℂ (Fin d)} (hψ : ∀ i ∈ s, ‖ψ i‖ = 1) :
    let D := empiricalTensorProj t s ψ -
      (1 / (Nat.choose (d + t - 1) t : ℂ)) • symSubspaceProj d t
    (∑ a : Fin t → Fin d, ∑ b : Fin t → Fin d, ‖D a b‖ ^ 2) =
      framePotential t s ψ - welchBound d t := by
  intro D
  have htrS : (empiricalTensorProj t s ψ).trace = 1 := by
    rw [empiricalTensorProj_def, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul]
    have hsum : ∑ i ∈ s, (tensorPowerProj t (ψ i)).trace = (s.card : ℂ) := by
      have h1 : ∀ i ∈ s, (tensorPowerProj t (ψ i)).trace = 1 := fun i hi ↦ by
        rw [trace_tensorPowerProj, hψ i hi]
        simp
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hsum]
    exact one_div_mul_cancel (Nat.cast_ne_zero.mpr hs.card_ne_zero)
  have hSP : empiricalTensorProj t s ψ * symSubspaceProj d t = empiricalTensorProj t s ψ := by
    rw [empiricalTensorProj_def, Matrix.smul_mul, Finset.sum_mul]
    exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ tensorPowerProj_mul_symSubspaceProj t (ψ i))
  have hPS : symSubspaceProj d t * empiricalTensorProj t s ψ = empiricalTensorProj t s ψ := by
    rw [empiricalTensorProj_def, mul_smul_comm, Matrix.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ symSubspaceProj_mul_tensorPowerProj t (ψ i))
  have hc : (1 / (Nat.choose (d + t - 1) t : ℂ)) * (symSubspaceProj d t).trace = 1 := by
    rw [trace_symSubspaceProj]
    exact one_div_mul_cancel (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne')
  have htr := trace_sub_proj_sq (empiricalTensorProj t s ψ) (symSubspaceProj d t)
    (1 / (Nat.choose (d + t - 1) t : ℂ)) (symSubspaceProj_mul_self d t) hSP hPS htrS hc
  have hdiff_herm : Dᴴ = D := by
    dsimp [D]
    rw [Matrix.conjTranspose_sub, empiricalTensorProj_conjTranspose,
      Matrix.conjTranspose_smul, symSubspaceProj_conjTranspose]
    simp
  have htr2 : (D * D).trace = ∑ a, ∑ b, ((‖D a b‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.trace]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hba : D b a = star (D a b) := by
      simpa [Matrix.conjTranspose_apply] using
        (congrArg (fun N : Matrix (Fin t → Fin d) (Fin t → Fin d) ℂ ↦ N b a) hdiff_herm).symm
    rw [hba, mul_star_self_complex]
  rw [trace_empiricalTensorProj_sq] at htr
  change (D * D).trace = _ at htr
  rw [htr2, show (1 : ℂ) / (Nat.choose (d + t - 1) t : ℂ) = ((welchBound d t : ℝ) : ℂ) by
    simp [welchBound_def], ← Complex.ofReal_sub] at htr
  have hre := congrArg Complex.re htr
  simp only [Complex.re_sum, Complex.ofReal_re] at hre
  exact hre

/-- **Welch lower bound**: for any nonempty finite family of unit vectors in dimension $d \ge 1$
and any $t \in \mathbb{N}$, `welchBound d t ≤ framePotential t s ψ`. -/
theorem welchBound_le_framePotential {d t : ℕ} (hd : 1 ≤ d) {ι : Type*} {s : Finset ι}
    (hs : s.Nonempty) {ψ : ι → EuclideanSpace ℂ (Fin d)} (hψ : ∀ i ∈ s, ‖ψ i‖ = 1) :
    welchBound d t ≤ framePotential t s ψ := by
  have h := trace_diff_sq_eq_sum_norm_sq (t := t) hd hs hψ
  have hnonneg : 0 ≤ ∑ a : Fin t → Fin d, ∑ b : Fin t → Fin d,
      ‖(empiricalTensorProj t s ψ -
        (1 / (Nat.choose (d + t - 1) t : ℂ)) • symSubspaceProj d t) a b‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith

/-- **Welch bound saturation characterization**: a nonempty finite family of unit vectors in
dimension $d \ge 1$ saturates the $t$-th order Welch bound if and only if it is a complex
projective $t$-design. -/
theorem isComplexProjectiveDesign_iff_welchBound_eq {d t : ℕ} (hd : 1 ≤ d) {ι : Type*}
    {s : Finset ι} (hs : s.Nonempty) {ψ : ι → EuclideanSpace ℂ (Fin d)}
    (hψ : ∀ i ∈ s, ‖ψ i‖ = 1) :
    IsComplexProjectiveDesign d t s ψ ↔ framePotential t s ψ = welchBound d t := by
  have h := trace_diff_sq_eq_sum_norm_sq (t := t) hd hs hψ
  dsimp only at h
  set D := empiricalTensorProj t s ψ -
    (1 / (Nat.choose (d + t - 1) t : ℂ)) • symSubspaceProj d t
  rw [isComplexProjectiveDesign_iff]
  constructor
  · rintro ⟨_, _, hmat⟩
    have hD0 : D = 0 := by
      dsimp [D]
      rw [empiricalTensorProj_def, hmat, sub_self]
    simp only [hD0, Matrix.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, Finset.sum_const_zero] at h
    linarith
  · intro hsat
    refine ⟨hs, hψ, ?_⟩
    rw [hsat, sub_self] at h
    have hzero : ∀ a ∈ Finset.univ, (∑ b : Fin t → Fin d, ‖D a b‖ ^ 2) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun (_ : Fin t → Fin d) _ ↦
        Finset.sum_nonneg (fun (_ : Fin t → Fin d) _ ↦ sq_nonneg _))).mp h
    have hDeq : empiricalTensorProj t s ψ =
        (1 / (Nat.choose (d + t - 1) t : ℂ)) • symSubspaceProj d t :=
      sub_eq_zero.mp (by
        ext a b
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp
          ((Finset.sum_eq_zero_iff_of_nonneg (fun (_ : Fin t → Fin d) _ ↦ sq_nonneg _)).mp
            (hzero a (Finset.mem_univ a)) b (Finset.mem_univ b))))
    rwa [empiricalTensorProj_def] at hDeq

private lemma choose_partialTrace_scalar_eq {d t : ℕ} (hd : 1 ≤ d) :
    (1 / (Nat.choose (d + (t + 1) - 1) (t + 1) : ℂ)) * (((d : ℂ) + (t : ℂ)) / ((t : ℂ) + 1)) =
      1 / (Nat.choose (d + t - 1) t : ℂ) := by
  have hsub1 : d + (t + 1) - 1 = d + t := by omega
  have hsub2 : d + t - 1 + 1 = d + t := by omega
  have hne1 : (Nat.choose (d + t - 1) t : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hne2 : (Nat.choose (d + t) (t + 1) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have ht : (t : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero t
  have hchooseC : ((d : ℂ) + (t : ℂ)) * (Nat.choose (d + t - 1) t : ℂ) =
      (Nat.choose (d + t) (t + 1) : ℂ) * ((t : ℂ) + 1) := by
    exact_mod_cast (by simpa [hsub2] using Nat.add_one_mul_choose_eq (d + t - 1) t)
  rw [hsub1]
  field_simp [hne1, hne2, ht]
  exact hchooseC

private lemma isComplexProjectiveDesign_pred {d t : ℕ} {ι : Type*} {s : Finset ι}
    {ψ : ι → EuclideanSpace ℂ (Fin d)} (h : IsComplexProjectiveDesign d (t + 1) s ψ) :
    IsComplexProjectiveDesign d t s ψ := by
  rw [isComplexProjectiveDesign_iff] at h ⊢
  rcases h with ⟨hs, hnorm, hmat⟩
  obtain ⟨i₀, hi₀⟩ := id hs
  have hd : 1 ≤ d := one_le_dim_of_norm_eq_one (hnorm i₀ hi₀)
  refine ⟨hs, hnorm, ?_⟩
  have hpt := congrArg partialTraceLast hmat
  have hlhs : (∑ i ∈ s, partialTraceLast (tensorPowerProj (t + 1) (ψ i))) =
      ∑ i ∈ s, tensorPowerProj t (ψ i) := Finset.sum_congr rfl fun i hi ↦ by
    rw [partialTraceLast_tensorPowerProj, hnorm i hi, one_pow, Complex.ofReal_one, one_smul]
  rw [partialTraceLast_smul, partialTraceLast_sum, hlhs, partialTraceLast_smul,
    partialTraceLast_symSubspaceProj, smul_smul, choose_partialTrace_scalar_eq hd] at hpt
  exact hpt

/-- **Monotonicity of complex projective designs**: every complex projective $t$-design is a
complex projective $s'$-design for all $s' \le t$. -/
theorem isComplexProjectiveDesign_mono {d s' t : ℕ} {ι : Type*} {s : Finset ι}
    {ψ : ι → EuclideanSpace ℂ (Fin d)} (hst : s' ≤ t)
    (hψ : IsComplexProjectiveDesign d t s ψ) : IsComplexProjectiveDesign d s' s ψ := by
  induction t, hst using Nat.le_induction with
  | base => exact hψ
  | succ _ _ ih => exact ih (isComplexProjectiveDesign_pred hψ)

private lemma isWeightedComplexProjectiveDesign_pred {d t : ℕ} {ι : Type*} {s : Finset ι}
    {w : ι → ℝ} {ψ : ι → EuclideanSpace ℂ (Fin d)}
    (h : IsWeightedComplexProjectiveDesign d (t + 1) s w ψ) :
    IsWeightedComplexProjectiveDesign d t s w ψ := by
  rw [isWeightedComplexProjectiveDesign_iff] at h ⊢
  rcases h with ⟨hwnn, hwsum, hnorm, hmat⟩
  have hs : s.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    subst hemp
    simp at hwsum
  obtain ⟨i₀, hi₀⟩ := hs
  have hd : 1 ≤ d := one_le_dim_of_norm_eq_one (hnorm i₀ hi₀)
  refine ⟨hwnn, hwsum, hnorm, ?_⟩
  have hpt := congrArg partialTraceLast hmat
  have hlhs : (∑ i ∈ s, partialTraceLast ((w i : ℂ) • tensorPowerProj (t + 1) (ψ i))) =
      ∑ i ∈ s, (w i : ℂ) • tensorPowerProj t (ψ i) := Finset.sum_congr rfl fun i hi ↦ by
    rw [partialTraceLast_smul, partialTraceLast_tensorPowerProj, hnorm i hi,
      one_pow, Complex.ofReal_one, one_smul]
  rw [partialTraceLast_sum, hlhs, partialTraceLast_smul, partialTraceLast_symSubspaceProj,
    smul_smul, choose_partialTrace_scalar_eq hd] at hpt
  exact hpt

/-- **Monotonicity of weighted complex projective designs**: every weighted complex projective
$t$-design is a weighted complex projective $s'$-design for all $s' \le t$. -/
theorem isWeightedComplexProjectiveDesign_mono {d s' t : ℕ} {ι : Type*} {s : Finset ι}
    {w : ι → ℝ} {ψ : ι → EuclideanSpace ℂ (Fin d)} (hst : s' ≤ t)
    (hψ : IsWeightedComplexProjectiveDesign d t s w ψ) :
    IsWeightedComplexProjectiveDesign d s' s w ψ := by
  induction t, hst using Nat.le_induction with
  | base => exact hψ
  | succ _ _ ih => exact ih (isWeightedComplexProjectiveDesign_pred hψ)

/-- A weighted complex projective $t$-design with uniform weights $w_i = 1 / |s|$ coincides with
an unweighted complex projective $t$-design. -/
theorem isWeightedComplexProjectiveDesign_const_iff {d t : ℕ} {ι : Type*} {s : Finset ι}
    {ψ : ι → EuclideanSpace ℂ (Fin d)} :
    IsWeightedComplexProjectiveDesign d t s (fun _ ↦ 1 / (s.card : ℝ)) ψ ↔
      IsComplexProjectiveDesign d t s ψ := by
  rw [isWeightedComplexProjectiveDesign_iff, isComplexProjectiveDesign_iff]
  constructor
  · rintro ⟨_, hwsum, hnorm, hmat⟩
    have hs : s.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      subst hemp
      simp at hwsum
    refine ⟨hs, hnorm, ?_⟩
    simpa [← Finset.smul_sum] using hmat
  · rintro ⟨hs, hnorm, hmat⟩
    have hcard : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_ne_zero
    refine ⟨fun _ _ ↦ by positivity, ?_, hnorm, ?_⟩
    · simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard]
    · simpa [← Finset.smul_sum] using hmat

/-- **Unitary invariance of complex projective $t$-designs**: applying $U \in \mathcal{U}(d)$ to
every state in a $t$-design yields a $t$-design. -/
theorem isComplexProjectiveDesign_unitary_image {d t : ℕ} {ι : Type*} {s : Finset ι}
    {ψ : ι → EuclideanSpace ℂ (Fin d)} (hψ : IsComplexProjectiveDesign d t s ψ)
    {U : Matrix (Fin d) (Fin d) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) :
    IsComplexProjectiveDesign d t s (fun i ↦ Matrix.toEuclideanLin U (ψ i)) := by
  have hdes := (isComplexProjectiveDesign_iff d t s ψ).mp hψ
  obtain ⟨i₀, hi₀⟩ := hdes.1
  have hd : 1 ≤ d := one_le_dim_of_norm_eq_one (hdes.2.1 i₀ hi₀)
  have hnorm : ∀ i ∈ s, ‖Matrix.toEuclideanLin U (ψ i)‖ = 1 := fun i hi ↦ by
    have h1 : (‖Matrix.toEuclideanLin U (ψ i)‖ ^ 2 : ℂ) = 1 := by
      rw [← sum_star_mul_self_eq_norm_sq, ← inner_eq_sum_star, inner_toEuclideanLin_of_unitary hU,
        inner_eq_sum_star, sum_star_mul_self_eq_norm_sq, hdes.2.1 i hi]
      simp
    nlinarith [norm_nonneg (Matrix.toEuclideanLin U (ψ i)),
      Complex.ofReal_injective (by simpa [Complex.ofReal_pow] using h1 :
        ((‖Matrix.toEuclideanLin U (ψ i)‖ ^ 2 : ℝ) : ℂ) = ((1 : ℝ) : ℂ))]
  rw [isComplexProjectiveDesign_iff_welchBound_eq hd hdes.1 hnorm,
    ← (isComplexProjectiveDesign_iff_welchBound_eq hd hdes.1 hdes.2.1).mp hψ,
    framePotential_def, framePotential_def]
  simp_rw [inner_toEuclideanLin_of_unitary hU]

/-- **Phase invariance of complex projective $t$-designs**: scaling each state by a unit-modulus
complex phase $c_i$ ($\|c_i\| = 1$) preserves the $t$-design property. -/
theorem isComplexProjectiveDesign_phase_mul {d t : ℕ} {ι : Type*} {s : Finset ι}
    {ψ : ι → EuclideanSpace ℂ (Fin d)} (hψ : IsComplexProjectiveDesign d t s ψ)
    {c : ι → ℂ} (hc : ∀ i ∈ s, ‖c i‖ = 1) :
    IsComplexProjectiveDesign d t s (fun i ↦ c i • ψ i) := by
  have hdes := (isComplexProjectiveDesign_iff d t s ψ).mp hψ
  obtain ⟨i₀, hi₀⟩ := hdes.1
  have hd : 1 ≤ d := one_le_dim_of_norm_eq_one (hdes.2.1 i₀ hi₀)
  have hnorm : ∀ i ∈ s, ‖c i • ψ i‖ = 1 :=
    fun i hi ↦ by rw [norm_smul, hc i hi, hdes.2.1 i hi, mul_one]
  rw [isComplexProjectiveDesign_iff_welchBound_eq hd hdes.1 hnorm,
    ← (isComplexProjectiveDesign_iff_welchBound_eq hd hdes.1 hdes.2.1).mp hψ,
    framePotential_def, framePotential_def]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_
  rw [inner_smul_left, inner_smul_right, norm_mul, norm_mul, RCLike.norm_conj,
    hc i hi, hc j hj, one_mul, one_mul]

/-- An $\varepsilon$-approximate complex projective $t$-design with $\varepsilon = 0$ is an exact
complex projective $t$-design. -/
theorem isApproxComplexProjectiveDesign_zero_iff {d t : ℕ} {ι : Type*} {s : Finset ι}
    {ψ : ι → EuclideanSpace ℂ (Fin d)} :
    IsApproxComplexProjectiveDesign d t 0 s ψ ↔ IsComplexProjectiveDesign d t s ψ := by
  constructor
  · intro h
    rcases (isApproxComplexProjectiveDesign_iff d t 0 s ψ).mp h with ⟨hs, hnorm, hfp⟩
    obtain ⟨i₀, hi₀⟩ := id hs
    have hd : 1 ≤ d := one_le_dim_of_norm_eq_one (hnorm i₀ hi₀)
    rw [isComplexProjectiveDesign_iff_welchBound_eq hd hs hnorm]
    linarith
  · intro h
    have hdes := (isComplexProjectiveDesign_iff d t s ψ).mp h
    obtain ⟨i₀, hi₀⟩ := hdes.1
    have hd : 1 ≤ d := one_le_dim_of_norm_eq_one (hdes.2.1 i₀ hi₀)
    have hsat := (isComplexProjectiveDesign_iff_welchBound_eq hd hdes.1 hdes.2.1).mp h
    rw [isApproxComplexProjectiveDesign_iff]
    exact ⟨hdes.1, hdes.2.1, by linarith⟩

/-- By the Welch bound, every $\varepsilon$-approximate complex projective $t$-design has
$\varepsilon \ge 0$. -/
theorem IsApproxComplexProjectiveDesign.nonneg_eps {d t : ℕ} {ε : ℝ} {ι : Type*} {s : Finset ι}
    {ψ : ι → EuclideanSpace ℂ (Fin d)} (h : IsApproxComplexProjectiveDesign d t ε s ψ) :
    0 ≤ ε := by
  rcases (isApproxComplexProjectiveDesign_iff d t ε s ψ).mp h with ⟨hs, hnorm, hfp⟩
  obtain ⟨i₀, hi₀⟩ := id hs
  have hd : 1 ≤ d := one_le_dim_of_norm_eq_one (hnorm i₀ hi₀)
  have hle := welchBound_le_framePotential (t := t) hd hs hnorm
  have hwpos : 0 < welchBound d t := by
    rw [welchBound_def]
    exact div_pos one_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
  rw [hfp] at hle
  nlinarith

end WelchBoundAndSymmetries

/-! ### 2. Balanced Homogeneous Polynomial Characterization of Projective $t$-Designs -/

section BalancedPolynomials

/-- Evaluation of a balanced homogeneous bi-degree $(r, r)$ polynomial with coefficient tensor
$C : (\mathrm{Fin}\,r \to \mathrm{Fin}\,d) \to (\mathrm{Fin}\,r \to \mathrm{Fin}\,d) \to \mathbb{C}$
on $\psi \in \mathbb{C}^d$:
$f_C(\psi) = \sum_{\alpha, \beta} C_{\alpha, \beta} \bigl(\prod_{u=1}^r \psi_{\alpha_u}\bigr)
\overline{\bigl(\prod_{u=1}^r \psi_{\beta_u}\bigr)}$. -/
noncomputable def balancedPolyEval {d : ℕ} (r : ℕ)
    (C : (Fin r → Fin d) → (Fin r → Fin d) → ℂ) (ψ : EuclideanSpace ℂ (Fin d)) : ℂ :=
  ∑ α : Fin r → Fin d, ∑ β : Fin r → Fin d,
    C α β * (∏ u : Fin r, ψ (α u)) * star (∏ u : Fin r, ψ (β u))

lemma balancedPolyEval_def {d : ℕ} (r : ℕ)
    (C : (Fin r → Fin d) → (Fin r → Fin d) → ℂ) (ψ : EuclideanSpace ℂ (Fin d)) :
    balancedPolyEval r C ψ =
      ∑ α : Fin r → Fin d, ∑ β : Fin r → Fin d,
        C α β * (∏ u : Fin r, ψ (α u)) * star (∏ u : Fin r, ψ (β u)) := by rfl

/-- Balanced homogeneous bi-degree $(r, r)$ polynomial evaluation equals the trace pairing
$\mathrm{Tr}(C^\top |\psi\rangle\langle\psi|^{\otimes r})$. -/
theorem balancedPolyEval_eq_trace {d : ℕ} (r : ℕ)
    (C : Matrix (Fin r → Fin d) (Fin r → Fin d) ℂ) (ψ : EuclideanSpace ℂ (Fin d)) :
    balancedPolyEval r C ψ = (Cᵀ * tensorPowerProj r ψ).trace := by
  rw [balancedPolyEval_def r (fun α β ↦ C α β) ψ, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, tensorPowerProj_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ by ring

private lemma sum_mul_matrix_eq_iff {I J : Type*} [Fintype I] [Fintype J]
    (A B : Matrix I J ℂ) :
    (∀ C : I → J → ℂ, ∑ α : I, ∑ β : J, C α β * A α β = ∑ α : I, ∑ β : J, C α β * B α β) ↔
      A = B := by
  refine ⟨fun h ↦ ?_, fun h _ ↦ by rw [h]⟩
  ext α₀ β₀
  classical
  have hsingle : ∀ M : Matrix I J ℂ,
      (∑ α : I, ∑ β : J, (if α = α₀ ∧ β = β₀ then (1 : ℂ) else 0) * M α β) = M α₀ β₀ := by
    intro M
    rw [Finset.sum_eq_single α₀]
    · rw [Finset.sum_eq_single β₀]
      · simp
      · intro β _ hβ
        simp [hβ]
      · intro hmem
        exact absurd (Finset.mem_univ β₀) hmem
    · intro α _ hα
      exact Finset.sum_eq_zero fun β _ ↦ by simp [hα]
    · intro hmem
      exact absurd (Finset.mem_univ α₀) hmem
  have hA := hsingle A
  have hB := hsingle B
  have h0 := h (fun α β ↦ if α = α₀ ∧ β = β₀ then 1 else 0)
  rw [hA, hB] at h0
  exact h0

private lemma sum_balancedPolyEval_eq {d r : ℕ} {ι : Type*} (s : Finset ι)
    (w : ι → ℂ) (C : (Fin r → Fin d) → (Fin r → Fin d) → ℂ)
    (ψ : ι → EuclideanSpace ℂ (Fin d)) :
    (∑ k ∈ s, w k * balancedPolyEval r C (ψ k)) =
      ∑ α : Fin r → Fin d, ∑ β : Fin r → Fin d,
        C α β * ((∑ k ∈ s, w k • tensorPowerProj r (ψ k)) α β) := by
  simp_rw [balancedPolyEval_def, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  simp only [Matrix.sum_apply, Matrix.smul_apply, tensorPowerProj_apply, smul_eq_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- **Balanced-polynomial characterization of complex projective $t$-designs**: a nonempty finite
family of unit vectors in `EuclideanSpace ℂ (Fin d)` is a complex projective $t$-design if and
only if for every degree $r \le t$ and every balanced bi-degree $(r, r)$ coefficient tensor $C$,
its uniform empirical average equals the Haar / symmetric-subspace expectation
$\binom{d+r-1}{r}^{-1}\sum_{\alpha,\beta}C_{\alpha,\beta}(\Pi_{\mathrm{sym}})_{\alpha,\beta}$. -/
theorem isComplexProjectiveDesign_iff_balancedPoly {d t : ℕ} {ι : Type*} {s : Finset ι}
    (hs : s.Nonempty) {ψ : ι → EuclideanSpace ℂ (Fin d)} (hψ : ∀ i ∈ s, ‖ψ i‖ = 1) :
    IsComplexProjectiveDesign d t s ψ ↔
      ∀ (r : ℕ), r ≤ t → ∀ C : (Fin r → Fin d) → (Fin r → Fin d) → ℂ,
        (1 / (s.card : ℂ)) * ∑ k ∈ s, balancedPolyEval r C (ψ k) =
          (1 / (Nat.choose (d + r - 1) r : ℂ)) *
            ∑ α : Fin r → Fin d, ∑ β : Fin r → Fin d, C α β * symSubspaceProj d r α β := by
  have hlhs : ∀ (r : ℕ) (C : (Fin r → Fin d) → (Fin r → Fin d) → ℂ),
      (1 / (s.card : ℂ)) * (∑ k ∈ s, balancedPolyEval r C (ψ k)) =
        ∑ α : Fin r → Fin d, ∑ β : Fin r → Fin d,
          C α β * (((1 / (s.card : ℂ)) • ∑ k ∈ s, tensorPowerProj r (ψ k)) α β) := by
    intro r C
    rw [Finset.mul_sum, sum_balancedPolyEval_eq s (fun _ ↦ 1 / (s.card : ℂ)) C ψ,
      ← Finset.smul_sum]
  have hrhs : ∀ (r : ℕ) (C : (Fin r → Fin d) → (Fin r → Fin d) → ℂ),
      (1 / (Nat.choose (d + r - 1) r : ℂ)) *
        (∑ α : Fin r → Fin d, ∑ β : Fin r → Fin d, C α β * symSubspaceProj d r α β) =
        ∑ α : Fin r → Fin d, ∑ β : Fin r → Fin d,
          C α β * (((1 / (Nat.choose (d + r - 1) r : ℂ)) • symSubspaceProj d r) α β) := by
    intro r C
    simp_rw [Finset.mul_sum, Matrix.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ by ring
  constructor
  · intro hdes r hr C
    have hr_mat := ((isComplexProjectiveDesign_iff d r s ψ).mp
      (isComplexProjectiveDesign_mono hr hdes)).2.2
    rw [hlhs r C, hrhs r C, hr_mat]
  · intro hpoly
    rw [isComplexProjectiveDesign_iff]
    refine ⟨hs, hψ, (sum_mul_matrix_eq_iff _ _).mp fun C ↦ ?_⟩
    have hC := hpoly t le_rfl C
    rwa [hlhs t C, hrhs t C] at hC

/-- **Balanced-polynomial characterization of weighted complex projective $t$-designs**: for
probability weights $w$ on $s$ and unit vectors $\psi$, `IsWeightedComplexProjectiveDesign` holds
if and only if the $w$-weighted empirical average of every balanced bi-degree $(r, r)$ polynomial
($r \le t$) matches its Haar / symmetric-subspace expectation. -/
theorem isWeightedComplexProjectiveDesign_iff_balancedPoly {d t : ℕ} {ι : Type*} {s : Finset ι}
    {w : ι → ℝ} (hw_nonneg : ∀ i ∈ s, 0 ≤ w i) (hw_sum : ∑ i ∈ s, w i = 1)
    {ψ : ι → EuclideanSpace ℂ (Fin d)} (hψ : ∀ i ∈ s, ‖ψ i‖ = 1) :
    IsWeightedComplexProjectiveDesign d t s w ψ ↔
      ∀ (r : ℕ), r ≤ t → ∀ C : (Fin r → Fin d) → (Fin r → Fin d) → ℂ,
        ∑ k ∈ s, (w k : ℂ) * balancedPolyEval r C (ψ k) =
          (1 / (Nat.choose (d + r - 1) r : ℂ)) *
            ∑ α : Fin r → Fin d, ∑ β : Fin r → Fin d, C α β * symSubspaceProj d r α β := by
  have hrhs : ∀ (r : ℕ) (C : (Fin r → Fin d) → (Fin r → Fin d) → ℂ),
      (1 / (Nat.choose (d + r - 1) r : ℂ)) *
        (∑ α : Fin r → Fin d, ∑ β : Fin r → Fin d, C α β * symSubspaceProj d r α β) =
        ∑ α : Fin r → Fin d, ∑ β : Fin r → Fin d,
          C α β * (((1 / (Nat.choose (d + r - 1) r : ℂ)) • symSubspaceProj d r) α β) := by
    intro r C
    simp_rw [Finset.mul_sum, Matrix.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ by ring
  constructor
  · intro hdes r hr C
    have hr_mat := ((isWeightedComplexProjectiveDesign_iff d r s w ψ).mp
      (isWeightedComplexProjectiveDesign_mono hr hdes)).2.2.2
    rw [sum_balancedPolyEval_eq s (fun k ↦ (w k : ℂ)) C ψ, hrhs r C, hr_mat]
  · intro hpoly
    rw [isWeightedComplexProjectiveDesign_iff]
    refine ⟨hw_nonneg, hw_sum, hψ, (sum_mul_matrix_eq_iff _ _).mp fun C ↦ ?_⟩
    have hC := hpoly t le_rfl C
    rwa [sum_balancedPolyEval_eq s (fun k ↦ (w k : ℂ)) C ψ, hrhs t C] at hC

end BalancedPolynomials

/-! ### 3. Simplex and Cyclic Design Equivalences and Monotonicity -/

section SimplexAndCyclicDesigns

/-- **Monomial characterization of simplex $t$-designs**: a nonempty family of probability
distributions on `Fin d` is a simplex $t$-design if and only if its empirical average matches
`simplexMonomialExpectation d κ` for all $\kappa : \mathrm{Fin}\,d \to \mathbb{N}$ with
$\sum_\alpha \kappa_\alpha \le t$. -/
theorem isSimplexDesign_iff_monomials (d t : ℕ) {ι : Type*} (s : Finset ι) (p : ι → Fin d → ℝ) :
    IsSimplexDesign d t s p ↔
      s.Nonempty ∧ (∀ i ∈ s, ProbabilityTheory.IsProbDist (p i)) ∧
        ∀ κ : Fin d → ℕ, (∑ α, κ α) ≤ t →
          (1 / (s.card : ℝ)) * ∑ i ∈ s, (∏ α, p i α ^ κ α) =
            simplexMonomialExpectation d κ := by
  rw [isSimplexDesign_iff]
  constructor
  · rintro ⟨hs, hp, hpoly⟩
    refine ⟨hs, hp, fun κ hκ ↦ ?_⟩
    let u : Fin d →₀ ℕ := Finsupp.equivFunOnFinite.symm κ
    have hev := hpoly (MvPolynomial.monomial u (1 : ℝ))
      ((MvPolynomial.totalDegree_monomial_le u (1 : ℝ)).trans
        (by rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]; simpa [u] using hκ))
    have hlhs : ∀ i ∈ s, MvPolynomial.eval (p i) (MvPolynomial.monomial u (1 : ℝ)) =
        ∏ α, p i α ^ κ α := fun i _ ↦ by
      rw [MvPolynomial.eval_monomial, one_mul, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
      simp [u]
    rw [Finset.sum_congr rfl hlhs, simplexExpectation_monomial, one_mul] at hev
    exact hev
  · rintro ⟨hs, hp, hmon⟩
    refine ⟨hs, hp, fun f hf ↦ ?_⟩
    have hsum_f : ∀ i ∈ s, MvPolynomial.eval (p i) f =
        ∑ u ∈ f.support, f.coeff u * ∏ α, p i α ^ u α := fun i _ ↦ by
      conv_lhs => rw [MvPolynomial.as_sum f, map_sum]
      exact Finset.sum_congr rfl fun u _ ↦ by
        rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
    have hexp : simplexExpectation d f =
        ∑ u ∈ f.support, f.coeff u * simplexMonomialExpectation d u := by
      conv_lhs => rw [MvPolynomial.as_sum f, map_sum]
      exact Finset.sum_congr rfl fun u _ ↦ simplexExpectation_monomial d u (f.coeff u)
    rw [Finset.sum_congr rfl hsum_f, Finset.sum_comm, Finset.mul_sum, hexp]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hdeg_u : (∑ α : Fin d, u α) ≤ t := by
      have hle := MvPolynomial.le_totalDegree hu
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at hle
      exact hle.trans hf
    rw [show (1 / (s.card : ℝ)) * ∑ i ∈ s, f.coeff u * (∏ α, p i α ^ u α) =
        f.coeff u * ((1 / (s.card : ℝ)) * ∑ i ∈ s, (∏ α, p i α ^ u α)) by
      rw [← Finset.mul_sum]; ring, hmon (fun α ↦ u α) hdeg_u]

/-- **Monotonicity of simplex designs**: every simplex $t$-design is a simplex $s'$-design for
$s' \le t$. -/
theorem isSimplexDesign_mono {d s' t : ℕ} {ι : Type*} {s : Finset ι} {p : ι → Fin d → ℝ}
    (hst : s' ≤ t) (hp : IsSimplexDesign d t s p) : IsSimplexDesign d s' s p := by
  rw [isSimplexDesign_iff] at hp ⊢
  exact ⟨hp.1, hp.2.1, fun f hf ↦ hp.2.2 f (hf.trans hst)⟩

private lemma cyclicMeasurementVectors_norm_eq_one {d k : ℕ} {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) (p : Fin (k + 1) × Fin d) :
    ‖cyclicMeasurementVectors d k U p‖ = 1 := by
  rw [cyclicMeasurementVectors_apply]
  exact (unitary_pow_col_orthonormal hU (p.1 : ℕ)).norm_eq_one p.2

/-- Welch-bound saturation characterization of cyclic $t$-designs for $1 \le d$. -/
theorem isCyclicDesign_iff_welchBound_eq {d k t : ℕ} (hd : 1 ≤ d)
    (U : Matrix (Fin d) (Fin d) ℂ) :
    IsCyclicDesign d k t U ↔
      U ∈ Matrix.unitaryGroup (Fin d) ℂ ∧
        framePotential t Finset.univ (cyclicMeasurementVectors d k U) = welchBound d t := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [isCyclicDesign_iff]
  exact ⟨fun h ↦ ⟨h.1, (isComplexProjectiveDesign_iff_welchBound_eq hd Finset.univ_nonempty
      (fun p _ ↦ cyclicMeasurementVectors_norm_eq_one h.1 p)).mp h.2⟩,
    fun ⟨hU, hsat⟩ ↦ ⟨hU, (isComplexProjectiveDesign_iff_welchBound_eq hd Finset.univ_nonempty
      (fun p _ ↦ cyclicMeasurementVectors_norm_eq_one hU p)).mpr hsat⟩⟩

/-- Monotonicity of cyclic designs in $t$: every cyclic $t$-design is a cyclic $s'$-design for
$s' \le t$. -/
theorem isCyclicDesign_mono {d k s' t : ℕ} {U : Matrix (Fin d) (Fin d) ℂ}
    (hst : s' ≤ t) (hU : IsCyclicDesign d k t U) : IsCyclicDesign d k s' U := by
  rw [isCyclicDesign_iff] at hU ⊢
  exact ⟨hU.1, isComplexProjectiveDesign_mono hst hU.2⟩

end SimplexAndCyclicDesigns

/-! ### 4. Robust and Skew Complex Hadamard Characterizations -/

section HadamardCharacterizations

/-- Entrywise characterization of robust complex Hadamard matrices: $H$ is robust if and only if
$H$ is complex Hadamard and
$H_{\alpha\alpha}\overline{H_{\beta\alpha}} + H_{\alpha\beta}\overline{H_{\beta\beta}} = 0$
for all $\alpha \ne \beta$. -/
theorem isRobustComplexHadamard_iff_entries {d : ℕ} (H : Matrix (Fin d) (Fin d) ℂ) :
    IsRobustComplexHadamard H ↔
      IsComplexHadamard H ∧
        ∀ ⦃α β : Fin d⦄, α ≠ β → H α α * star (H β α) + H α β * star (H β β) = 0 := by
  rw [isRobustComplexHadamard_iff]
  refine ⟨fun ⟨hH, hsub⟩ ↦ ⟨hH, fun α β hαβ ↦ ?_⟩,
    fun ⟨hH, hentry⟩ ↦ ⟨hH, fun α β hαβ ↦ (isComplexHadamard_iff).mpr ⟨?_, fun i j ↦ ?_⟩⟩⟩
  · have hsub' := (isComplexHadamard_iff).mp (hsub hαβ)
    simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] using
      congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) hsub'.1
  · have hH' := (isComplexHadamard_iff).mp hH
    ext i j
    have hnorm : ∀ x y : Fin d, H x y * starRingEnd ℂ (H x y) = 1 :=
      fun x y ↦ by rw [← Complex.star_def, mul_star_self_complex, hH'.2 x y]; norm_num
    have hconj : H β α * starRingEnd ℂ (H α α) + H β β * starRingEnd ℂ (H α β) = 0 := by
      simpa [add_comm, mul_comm, Complex.star_def] using congrArg star (hentry hαβ)
    have hentry' : H α α * starRingEnd ℂ (H β α) + H α β * starRingEnd ℂ (H β β) = 0 := by
      simpa [Complex.star_def] using hentry hαβ
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, hnorm, hentry', hconj]
  · have hH' := (isComplexHadamard_iff).mp hH
    fin_cases i <;> fin_cases j <;> simp [hH'.2]

/-- Every real skew Hadamard matrix embeds over $\mathbb{C}$ as a robust complex Hadamard
matrix. -/
theorem IsSkewHadamard.isRobustComplexHadamard {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : IsSkewHadamard H) : IsRobustComplexHadamard (H.map Complex.ofReal) := by
  rcases (isSkewHadamard_iff).mp hH with ⟨horth, hpm, hskew⟩
  rw [isRobustComplexHadamard_iff_entries, isComplexHadamard_iff]
  refine ⟨⟨?_, fun α β ↦ ?_⟩, fun α β hαβ ↦ ?_⟩
  · ext α β
    simpa [Matrix.mul_apply, Matrix.one_apply, apply_ite] using
      congrArg (fun M : Matrix (Fin d) (Fin d) ℝ ↦ (M α β : ℂ)) horth
  · rcases hpm α β with h | h <;> simp [h]
  · have hdiag : ∀ γ : Fin d, H γ γ = 1 := fun γ ↦ by
      have h := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M γ γ) hskew
      simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply_eq,
        smul_eq_mul, mul_one] at h
      linarith
    have hoff : H β α = -H α β := by
      have h := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M α β) hskew
      simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.smul_apply,
        Matrix.one_apply_ne hαβ, smul_eq_mul, mul_zero] at h
      linarith
    simp [hdiag α, hdiag β, hoff]

end HadamardCharacterizations

/-! ### 5. Single-Qubit Cyclic MUB and Closed-Cycle Identity -/

section QubitCyclicMUB

private lemma inv_sqrt_mul_self_real {r : ℝ} (hr : 0 < r) :
    1 / Real.sqrt r * (1 / Real.sqrt r) = 1 / r := by
  calc 1 / Real.sqrt r * (1 / Real.sqrt r) = 1 / (Real.sqrt r * Real.sqrt r) := by ring
    _ = 1 / r := by rw [Real.mul_self_sqrt hr.le]

/-- The single-qubit enphased Hadamard unitary
$U_1 = \frac{1}{\sqrt{2}} \begin{pmatrix} 1 & -i \\ 1 & i \end{pmatrix}$ generating a maximal
cyclic MUB in dimension $d = 2$. -/
noncomputable def qubitCyclicMUBMat : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then 1 else -Complex.I) else (if j = 0 then 1 else Complex.I)

lemma qubitCyclicMUBMat_def :
    qubitCyclicMUBMat = ((1 / Real.sqrt 2 : ℝ) : ℂ) • Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then 1 else -Complex.I)
      else (if j = 0 then 1 else Complex.I) := by rfl

@[simp, grind =] lemma qubitCyclicMUBMat_apply (i j : Fin 2) :
    qubitCyclicMUBMat i j = ((1 / Real.sqrt 2 : ℝ) : ℂ) *
      (if i = 0 then (if j = 0 then 1 else -Complex.I)
        else (if j = 0 then 1 else Complex.I)) := by rfl

/-- `qubitCyclicMUBMat` belongs to the $2 \times 2$ unitary group $\mathcal{U}(2)$. -/
theorem qubitCyclicMUBMat_mem_unitaryGroup :
    qubitCyclicMUBMat ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, qubitCyclicMUBMat_def,
    Matrix.conjTranspose_smul, Matrix.smul_mul, mul_smul_comm, smul_smul]
  have hsqrt : ((1 / Real.sqrt 2 : ℝ) : ℂ) * star ((1 / Real.sqrt 2 : ℝ) : ℂ) = 1 / 2 := by
    simp only [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
    rw [inv_sqrt_mul_self_real (by norm_num)]
    simp
  rw [hsqrt]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private lemma qubitCyclicMUBMat_pow_one_entry_norm_sq (α β : Fin 2) :
    ‖(qubitCyclicMUBMat ^ 1) α β‖ ^ 2 = 1 / 2 := by
  rw [pow_one, qubitCyclicMUBMat_apply, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), one_div_pow, Real.sq_sqrt (by norm_num)]
  have hentry : ‖(if α = 0 then (if β = 0 then (1 : ℂ) else -Complex.I)
      else (if β = 0 then 1 else Complex.I))‖ ^ 2 = 1 := by
    fin_cases α <;> fin_cases β <;> simp
  rw [hentry, mul_one]

private lemma qubitCyclicMUBMat_pow_two_entry_norm_sq (α β : Fin 2) :
    ‖(qubitCyclicMUBMat ^ 2) α β‖ ^ 2 = 1 / 2 := by
  rw [sq qubitCyclicMUBMat, qubitCyclicMUBMat_def, Matrix.smul_mul, mul_smul_comm, smul_smul,
    show ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = 1 / 2 by
      rw [← Complex.ofReal_mul, inv_sqrt_mul_self_real (by norm_num)]; simp]
  have hmat : ‖((Matrix.of fun i j : Fin 2 ↦ if i = 0 then (if j = 0 then (1 : ℂ) else -Complex.I)
        else (if j = 0 then 1 else Complex.I)) * (Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then (1 : ℂ) else -Complex.I)
        else (if j = 0 then 1 else Complex.I))) α β‖ ^ 2 = 2 := by
    fin_cases α <;> fin_cases β <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Complex.sq_norm, Complex.normSq_apply] <;> norm_num
  rw [Matrix.smul_apply, smul_eq_mul, norm_mul, mul_pow, hmat]
  norm_num

/-- `qubitCyclicMUBMat` generates a maximal cyclic MUB of $3$ bases in dimension $d = 2$. -/
theorem qubitCyclicMUBMat_isCyclicMUB : IsCyclicMUB 2 qubitCyclicMUBMat := by
  have hU := qubitCyclicMUBMat_mem_unitaryGroup
  have hle_case : ∀ a b : Fin 3, (a : ℕ) < (b : ℕ) → ∀ x y : Fin 2,
      ‖⟪matColState (qubitCyclicMUBMat ^ (a : ℕ)) x,
        matColState (qubitCyclicMUBMat ^ (b : ℕ)) y⟫_ℂ‖ ^ 2 = 1 / 2 := fun a b hab x y ↦ by
    have hinner := inner_cyclicMeasurementVectors_of_le (k := 2) hU hab.le x y
    simp only [cyclicMeasurementVectors_apply] at hinner
    rw [hinner]
    rcases (by omega : (b : ℕ) - (a : ℕ) = 1 ∨ (b : ℕ) - (a : ℕ) = 2) with h1 | h2
    · rw [h1]
      exact qubitCyclicMUBMat_pow_one_entry_norm_sq x y
    · rw [h2]
      exact qubitCyclicMUBMat_pow_two_entry_norm_sq x y
  rw [isCyclicMUB_iff]
  refine ⟨hU, ?_⟩
  rw [isMUB_iff]
  refine ⟨fun j ↦ unitary_pow_col_orthonormal hU (j : ℕ), fun j₁ j₂ hij ↦ ?_⟩
  rw [isUnbiasedBasisPair_iff]
  refine ⟨unitary_pow_col_orthonormal hU (j₁ : ℕ),
    unitary_pow_col_orthonormal hU (j₂ : ℕ), fun α β ↦ ?_⟩
  rcases lt_trichotomy (j₁ : ℕ) (j₂ : ℕ) with hlt | heq | hgt
  · exact hle_case j₁ j₂ hlt α β
  · exact absurd (Fin.ext heq) hij
  · rw [norm_inner_symm]
    exact hle_case j₂ j₁ hgt β α

/-- `qubitCyclicMUBMat` generates a cyclic $2$-design with $k = 2$ ($3$ bases) in $d = 2$. -/
theorem qubitCyclicMUBMat_isCyclicDesign_two : IsCyclicDesign 2 2 2 qubitCyclicMUBMat := by
  have hMUB := (isCyclicMUB_iff 2 qubitCyclicMUBMat).mp qubitCyclicMUBMat_isCyclicMUB
  have hMUB' := (isMUB_iff).mp hMUB.2
  rw [isCyclicDesign_iff_welchBound_eq (by omega) qubitCyclicMUBMat]
  refine ⟨hMUB.1, ?_⟩
  rw [framePotential_def, welchBound_def]
  have hsame : ∀ j : Fin 3, (∑ α : Fin 2, ∑ β : Fin 2,
      ‖⟪matColState (qubitCyclicMUBMat ^ (j : ℕ)) α,
        matColState (qubitCyclicMUBMat ^ (j : ℕ)) β⟫_ℂ‖ ^ 4) = 2 := fun j ↦ by
    have hj_ite := orthonormal_iff_ite.mp (hMUB'.1 j)
    simp_rw [show ∀ α β : Fin 2, ‖⟪matColState (qubitCyclicMUBMat ^ (j : ℕ)) α,
        matColState (qubitCyclicMUBMat ^ (j : ℕ)) β⟫_ℂ‖ ^ 4 = if α = β then 1 else 0 from
      fun α β ↦ by rw [hj_ite α β]; split_ifs <;> norm_num]
    simp
  have hdiff : ∀ j₁ j₂ : Fin 3, j₁ ≠ j₂ → (∑ α : Fin 2, ∑ β : Fin 2,
      ‖⟪matColState (qubitCyclicMUBMat ^ (j₁ : ℕ)) α,
        matColState (qubitCyclicMUBMat ^ (j₂ : ℕ)) β⟫_ℂ‖ ^ 4) = 1 := fun j₁ j₂ hij ↦ by
    have hub := ((isUnbiasedBasisPair_iff).mp (hMUB'.2 hij)).2.2
    simp_rw [show ∀ α β : Fin 2, ‖⟪matColState (qubitCyclicMUBMat ^ (j₁ : ℕ)) α,
        matColState (qubitCyclicMUBMat ^ (j₂ : ℕ)) β⟫_ℂ‖ ^ 4 = 1 / 4 from fun α β ↦ by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hub α β]; norm_num]
    simp
    norm_num
  have hcomm : ∀ j₁ : Fin 3, (∑ α : Fin 2, ∑ q : Fin 3 × Fin 2,
      ‖⟪cyclicMeasurementVectors 2 2 qubitCyclicMUBMat (j₁, α),
        cyclicMeasurementVectors 2 2 qubitCyclicMUBMat q⟫_ℂ‖ ^ (2 * 2)) =
      ∑ j₂ : Fin 3, ∑ α : Fin 2, ∑ β : Fin 2, ‖⟪matColState (qubitCyclicMUBMat ^ (j₁ : ℕ)) α,
        matColState (qubitCyclicMUBMat ^ (j₂ : ℕ)) β⟫_ℂ‖ ^ 4 := fun j₁ ↦ by
    simp_rw [Fintype.sum_prod_type, cyclicMeasurementVectors_apply]
    exact Finset.sum_comm
  rw [show ((Finset.univ : Finset (Fin 3 × Fin 2)).card : ℝ) = 6 by simp [Fintype.card_prod],
    show (1 : ℝ) / (Nat.choose (2 + 2 - 1) 2 : ℝ) = 1 / 3 by norm_num, Fintype.sum_prod_type]
  simp_rw [hcomm]
  rw [Fin.sum_univ_three]
  simp only [Fin.sum_univ_three]
  rw [hsame 0, hdiff 0 1 (by decide), hdiff 0 2 (by decide), hdiff 1 0 (by decide), hsame 1,
    hdiff 1 2 (by decide), hdiff 2 0 (by decide), hdiff 2 1 (by decide), hsame 2]
  norm_num

/-- **Closed-cycle identity** for the single-qubit cyclic MUB generator:
$U_1^3 = \frac{1 - i}{\sqrt{2}}\,\mathbb{I}_2$, so $U_1^3$ is proportional to the identity up to
the global phase $e^{-i\pi/4}$. -/
theorem qubitCyclicMUBMat_pow_three :
    qubitCyclicMUBMat ^ 3 =
      ((1 - Complex.I) / (Real.sqrt 2 : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then 1 else -Complex.I) else (if j = 0 then 1 else Complex.I)
  have hA3 : A * (A * A) = (2 * (1 - Complex.I)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp [Complex.I_sq] <;> ring
  have hpow : qubitCyclicMUBMat ^ 3 = (((1 / Real.sqrt 2 : ℝ) : ℂ) ^ 3) • (A * (A * A)) := by
    have hAdef : (Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then (1 : ℂ) else -Complex.I)
        else (if j = 0 then 1 else Complex.I)) = A := rfl
    rw [pow_succ, pow_succ, pow_one, qubitCyclicMUBMat_def, hAdef, mul_assoc]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1; ring
  have hscalar : (((1 / Real.sqrt 2 : ℝ) : ℂ) ^ 3) * (2 * (1 - Complex.I)) =
      (1 - Complex.I) / (Real.sqrt 2 : ℂ) := by
    have hsq : ((Real.sqrt 2 : ℂ) ^ 2) = 2 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hne : (Real.sqrt 2 : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
    push_cast
    calc (1 / (Real.sqrt 2 : ℂ)) ^ 3 * (2 * (1 - Complex.I))
        = (2 * (1 - Complex.I)) / ((Real.sqrt 2 : ℂ) ^ 2 * (Real.sqrt 2 : ℂ)) := by ring
      _ = (2 * (1 - Complex.I)) / (2 * (Real.sqrt 2 : ℂ)) := by rw [hsq]
      _ = (1 - Complex.I) / (Real.sqrt 2 : ℂ) := by field_simp [hne]
  rw [hpow, hA3, smul_smul, hscalar]

/-- Rephasing `qubitCyclicMUBMat` by the unit-modulus phase $\frac{-1 + i}{\sqrt{2}}$ yields an
exact order-$3$ closed cycle $\tilde U_1^3 = \mathbb{I}_2$. -/
theorem qubitCyclicMUBMat_rephased_pow_three :
    (((-1 + Complex.I) / (Real.sqrt 2 : ℂ)) • qubitCyclicMUBMat) ^ 3 = 1 := by
  rw [smul_pow, qubitCyclicMUBMat_pow_three, smul_smul]
  have hsq : ((Real.sqrt 2 : ℂ) ^ 2) = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hne : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hprod : ((-1 + Complex.I) / (Real.sqrt 2 : ℂ)) ^ 3 *
      ((1 - Complex.I) / (Real.sqrt 2 : ℂ)) = 1 := by
    have hnum : (-1 + Complex.I) ^ 3 * (1 - Complex.I) = 4 := by
      calc (-1 + Complex.I) ^ 3 * (1 - Complex.I)
          = ((-1 + Complex.I) * (-1 + Complex.I)) * ((-1 + Complex.I) * (1 - Complex.I)) := by ring
        _ = (-2 * Complex.I) * (2 * Complex.I) := by
            have h1 : (-1 + Complex.I) * (-1 + Complex.I) = -2 * Complex.I := by
              ring_nf; simp [Complex.I_sq]; ring
            have h2 : (-1 + Complex.I) * (1 - Complex.I) = 2 * Complex.I := by
              ring_nf; simp [Complex.I_sq]
            rw [h1, h2]
        _ = 4 := by ring_nf; simp [Complex.I_sq]
    have hden : (Real.sqrt 2 : ℂ) ^ 3 * (Real.sqrt 2 : ℂ) = 4 := by
      calc (Real.sqrt 2 : ℂ) ^ 3 * (Real.sqrt 2 : ℂ)
          = ((Real.sqrt 2 : ℂ) ^ 2) * ((Real.sqrt 2 : ℂ) ^ 2) := by ring
        _ = 4 := by rw [hsq]; norm_num
    rw [div_pow, div_mul_div_comm, hnum, hden, div_self (by norm_num)]
  rw [hprod, one_smul]

/-- The closed-cycle rephased unitary $\frac{-1 + i}{\sqrt{2}}\,U_1$ also generates a maximal
cyclic MUB in dimension $d = 2$. -/
theorem qubitCyclicMUBMat_rephased_isCyclicMUB :
    IsCyclicMUB 2 (((-1 + Complex.I) / (Real.sqrt 2 : ℂ)) • qubitCyclicMUBMat) := by
  let c : ℂ := (-1 + Complex.I) / (Real.sqrt 2 : ℂ)
  have hc_norm : ‖c‖ = 1 := by
    dsimp [c]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
    have h1 : ‖-1 + Complex.I‖ = Real.sqrt 2 := by
      rw [← Real.sqrt_sq (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply]
      norm_num
    rw [h1, div_self (Real.sqrt_ne_zero'.mpr (by norm_num))]
  have hc_star : c * star c = 1 := by
    rw [mul_star_self_complex, hc_norm]
    simp
  have hU_mem : (c • qubitCyclicMUBMat) ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
      Matrix.smul_mul, mul_smul_comm, smul_smul, hc_star, one_smul,
      ← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff.mp qubitCyclicMUBMat_mem_unitaryGroup
  have hMUB := ((isMUB_iff).mp ((isCyclicMUB_iff 2 qubitCyclicMUBMat).mp
    qubitCyclicMUBMat_isCyclicMUB).2)
  rw [isCyclicMUB_iff]
  refine ⟨hU_mem, (isMUB_iff).mpr ⟨fun j ↦ unitary_pow_col_orthonormal hU_mem (j : ℕ),
    fun j₁ j₂ hij ↦ (isUnbiasedBasisPair_iff).mpr
      ⟨unitary_pow_col_orthonormal hU_mem (j₁ : ℕ),
        unitary_pow_col_orthonormal hU_mem (j₂ : ℕ), fun α β ↦ ?_⟩⟩⟩
  have hcol : ∀ (m : ℕ) (x : Fin 2),
      matColState ((c • qubitCyclicMUBMat) ^ m) x =
        (c ^ m) • matColState (qubitCyclicMUBMat ^ m) x := by
    intro m x
    ext γ
    simp [smul_pow]
  rw [hcol (j₁ : ℕ) α, hcol (j₂ : ℕ) β, inner_smul_left, inner_smul_right,
    norm_mul, norm_mul, RCLike.norm_conj, norm_pow, norm_pow, hc_norm, one_pow, one_pow,
    one_mul, one_mul]
  exact ((isUnbiasedBasisPair_iff).mp (hMUB.2 hij)).2.2 α β

end QubitCyclicMUB

/-! ### 6. Positive and Negative Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Positive witness: for $1 \le d$, `stdBasisVec d` forms a complex projective $1$-design. -/
theorem stdBasisVec_isComplexProjectiveDesign_one {d : ℕ} (hd : 1 ≤ d) :
    IsComplexProjectiveDesign d 1 Finset.univ (stdBasisVec d) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [isComplexProjectiveDesign_iff_welchBound_eq hd Finset.univ_nonempty
    (fun α _ ↦ norm_stdBasisVec α)]
  have hite := orthonormal_iff_ite.mp (stdBasisVec_orthonormal d)
  have hsum : (∑ α : Fin d, ∑ β : Fin d, ‖⟪stdBasisVec d α, stdBasisVec d β⟫_ℂ‖ ^ (2 * 1)) =
      (d : ℝ) := by
    simp_rw [show ∀ α β : Fin d, ‖⟪stdBasisVec d α, stdBasisVec d β⟫_ℂ‖ ^ (2 * 1) =
        if α = β then 1 else 0 from
      fun α β ↦ by rw [hite α β]; split_ifs <;> norm_num]
    simp
  rw [framePotential_def, hsum, welchBound_def, show d + 1 - 1 = d by omega, Nat.choose_one_right]
  simp only [Finset.card_univ, Fintype.card_fin]
  field_simp [Nat.cast_ne_zero.mpr (by omega : d ≠ 0)]

private lemma inner_stdBasisVec_zero_one :
    ⟪stdBasisVec 2 0, stdBasisVec 2 1⟫_ℂ = 0 ∧ ⟪stdBasisVec 2 1, stdBasisVec 2 0⟫_ℂ = 0 := by
  have hite := orthonormal_iff_ite.mp (stdBasisVec_orthonormal 2)
  exact ⟨by simpa using hite 0 1, by simpa using hite 1 0⟩

/-- Negative witness: in $d = 2$, the computational basis `stdBasisVec 2` is not a complex
projective $2$-design. -/
theorem not_isComplexProjectiveDesign_stdBasisVec_two :
    ¬ IsComplexProjectiveDesign 2 2 Finset.univ (stdBasisVec 2) := by
  rw [isComplexProjectiveDesign_iff_welchBound_eq (by omega) Finset.univ_nonempty
    (fun α _ ↦ norm_stdBasisVec α)]
  have hfp : framePotential 2 Finset.univ (stdBasisVec 2) = 1 / 2 := by
    rw [framePotential_def]
    simp [Fin.sum_univ_two, inner_stdBasisVec_zero_one.1, inner_stdBasisVec_zero_one.2]
    norm_num
  rw [hfp, show welchBound 2 2 = 1 / 3 by rw [welchBound_def]; norm_num]
  norm_num

/-- Negative witness: the $2 \times 2$ identity matrix does not generate a cyclic MUB in
$d = 2$. -/
theorem not_isCyclicMUB_one_two : ¬ IsCyclicMUB 2 (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  intro h
  have hMUB := (isMUB_iff).mp ((isCyclicMUB_iff 2 _).mp h).2
  have hub := ((isUnbiasedBasisPair_iff).mp (hMUB.2 (by decide : (0 : Fin 3) ≠ 1))).2.2 0 0
  simp at hub

/-- Negative witness: the $2 \times 2$ identity matrix does not generate a cyclic $2$-design with
$k = 2$ in $d = 2$. -/
theorem not_isCyclicDesign_one_two : ¬ IsCyclicDesign 2 2 2 (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  intro h
  have hsat := ((isCyclicDesign_iff_welchBound_eq (by omega)
    (1 : Matrix (Fin 2) (Fin 2) ℂ)).mp h).2
  have hfp : framePotential 2 Finset.univ
      (cyclicMeasurementVectors 2 2 (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 / 2 := by
    rw [framePotential_def, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    simp [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, cyclicMeasurementVectors_apply,
      one_pow, Fin.sum_univ_two, inner_stdBasisVec_zero_one.1, inner_stdBasisVec_zero_one.2]
    norm_num
  rw [hfp, show welchBound 2 2 = 1 / 3 by rw [welchBound_def]; norm_num] at hsat
  norm_num at hsat

/-- Positive witness: for $1 \le d$, `uniformProbVec d` forms a $1$-point simplex $1$-design. -/
theorem uniformProbVec_isSimplexDesign_one {d : ℕ} (hd : 1 ≤ d) :
    IsSimplexDesign d 1 ({()} : Finset Unit) (fun _ ↦ uniformProbVec d) := by
  rw [isSimplexDesign_iff_monomials]
  refine ⟨Finset.singleton_nonempty (), fun _ _ ↦ uniformProbVec_isProbDist hd, fun κ hκ ↦ ?_⟩
  simp only [Finset.card_singleton, Nat.cast_one, div_one, one_mul, Finset.sum_singleton]
  by_cases hzero : ∀ α : Fin d, κ α = 0
  · have hκ0 : κ = 0 := funext hzero
    subst hκ0
    rw [simplexMonomialExpectation_def]
    simp only [uniformProbVec_apply, Pi.zero_apply, pow_zero, Finset.prod_const_one,
      Nat.factorial_zero, Nat.cast_one, mul_one, Finset.sum_const_zero, add_zero]
    exact (div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (d - 1)))).symm
  · push Not at hzero
    obtain ⟨α₀, hα₀⟩ := hzero
    have hle0 := Finset.single_le_sum (fun α _ ↦ Nat.zero_le (κ α)) (Finset.mem_univ α₀)
    have hκ_single : κ = Pi.single α₀ 1 := by
      ext β
      by_cases hβ : β = α₀
      · subst hβ
        simp [show κ β = 1 by omega]
      · have hle := Finset.add_le_sum (fun α _ ↦ Nat.zero_le (κ α))
          (Finset.mem_univ α₀) (Finset.mem_univ β) (Ne.symm hβ)
        simp [Pi.single_eq_of_ne hβ, show κ β = 0 by omega]
    subst hκ_single
    rw [simplexMonomialExpectation_single_one α₀,
      Finset.prod_eq_single α₀ (fun β _ hβα ↦ by simp [Pi.single_eq_of_ne hβα])
        (fun hmem ↦ absurd (Finset.mem_univ α₀) hmem)]
    simp

/-- Negative witness: `uniformProbVec 2` does not form a $1$-point simplex $2$-design in $d = 2$. -/
theorem not_uniformProbVec_isSimplexDesign_two :
    ¬ IsSimplexDesign 2 2 ({()} : Finset Unit) (fun _ ↦ uniformProbVec 2) := by
  rw [isSimplexDesign_iff_monomials]
  rintro ⟨_, _, hmon⟩
  have h := hmon (Pi.single 0 2) (by simp)
  rw [simplexMonomialExpectation_single_two (0 : Fin 2)] at h
  simp [Fin.prod_univ_two] at h
  norm_num at h

/-- Negative witness: the $2 \times 2$ zero matrix is not doubly stochastic. -/
theorem not_mem_doublyStochastic_zero_two :
    (0 : Matrix (Fin 2) (Fin 2) ℝ) ∉ doublyStochastic ℝ (Fin 2) := by
  rw [mem_doublyStochastic_iff_sum]
  rintro ⟨_, hrow, _⟩
  have h0 := hrow 0
  simp at h0

/-- Negative witness: the $2 \times 2$ zero matrix is not unistochastic. -/
theorem not_isUnistochastic_zero_two :
    ¬ IsUnistochastic (0 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [isUnistochastic_iff]
  rintro ⟨hds, _⟩
  exact not_mem_doublyStochastic_zero_two hds

/-- The $2 \times 2$ skew Hadamard matrix $\begin{pmatrix} 1 & 1 \\ -1 & 1 \end{pmatrix}$. -/
def skewHadamardTwo : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 0 then -1 else 1

lemma skewHadamardTwo_def :
    skewHadamardTwo = Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 0 then -1 else 1 := by rfl

@[simp, grind =] lemma skewHadamardTwo_apply (i j : Fin 2) :
    skewHadamardTwo i j = if i = 1 ∧ j = 0 then -1 else 1 := by rfl

/-- Positive witness: `skewHadamardTwo` is a skew Hadamard matrix in $d = 2$. -/
theorem skewHadamardTwo_isSkewHadamard : IsSkewHadamard skewHadamardTwo := by
  rw [isSkewHadamard_iff]
  refine ⟨?_, fun i j ↦ ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, one_add_one_eq_two]
  · fin_cases i <;> fin_cases j <;> simp
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [one_add_one_eq_two]

/-- Positive witness: `skewHadamardTwo` embeds over $\mathbb{C}$ as a robust complex Hadamard
matrix in $d = 2$. -/
theorem skewHadamardTwo_isRobustComplexHadamard :
    IsRobustComplexHadamard (skewHadamardTwo.map Complex.ofReal) :=
  skewHadamardTwo_isSkewHadamard.isRobustComplexHadamard

/-- Negative witness: the $2 \times 2$ zero matrix is not a complex Hadamard matrix. -/
theorem not_isComplexHadamard_zero_two : ¬ IsComplexHadamard (0 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [isComplexHadamard_iff]
  rintro ⟨_, hnorm⟩
  have h0 := hnorm 0 0
  simp at h0

end NonVacuityWitnesses

end Papers.arxiv_2404_18847
