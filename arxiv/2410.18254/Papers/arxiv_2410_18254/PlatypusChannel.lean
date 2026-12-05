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

/-!
# Platypus Channel Reduction to Two-Letter Spin Alignment

Formalization of the Leditzky et al. Section V reduction of 2-letter coherent information
additivity for generalized platypus channels to the 2-letter spin-alignment entropy inequality,
supporting Mohammad A. Alhejji, "Refining Ky Fan's majorization relation with linear programming",
`arXiv:2410.18254v1` (2025), under standard Lean axioms.

## Main declarations

- `posSemidef_platypusAssociatedState`, `isDensityMatrix_platypusAssociatedState`,
  `sortedEigenvalues_zero_platypusAssociatedState`, `mulVec_platypusAssociatedState_single`,
  `exists_max_platypusWeight_eigenvector`: spectral properties of `platypusAssociatedState s`.
- `platypus_coherentInfo_tensorTwo_le_of_spinAlignment`: complete reduction of 2-letter coherent
  information additivity for platypus channels to the 2-letter spin-alignment entropy inequality.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2410.18254v1`):
- `eq: align entropy` (L80-85).
- `cor: platypus channel additivity` (L803-807; Leditzky et al., IEEE Trans. Inf. Theory 69 (2023),
  Sec. V).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_18254

open scoped ComplexOrder InnerProductSpace Kronecker Matrix

/-! ### 1. Platypus Channel Reduction to Two-Letter Spin Alignment -/

section PlatypusReduction

private lemma isPlatypusWeight_parts {d : ℕ} {s : Fin d → ℝ}
    (hs : IsPlatypusWeight s) :
    (∀ i : Fin d, 0 ≤ s i) ∧ ∑ i : Fin d, s i = 1 :=
  isPlatypusWeight_iff.mp hs

/-- `platypusAssociatedState s` is positive semidefinite for any `IsPlatypusWeight s`. -/
theorem posSemidef_platypusAssociatedState {d : ℕ} {s : Fin d → ℝ}
    (hs : IsPlatypusWeight s) : (platypusAssociatedState s).PosSemidef := by
  rw [platypusAssociatedState_def, Matrix.posSemidef_diagonal_iff]
  exact fun i ↦ RCLike.ofReal_nonneg.mpr ((isPlatypusWeight_parts hs).1 i)

/-- `platypusAssociatedState s` is a density matrix for any `IsPlatypusWeight s`. -/
theorem isDensityMatrix_platypusAssociatedState {d : ℕ} {s : Fin d → ℝ}
    (hs : IsPlatypusWeight s) : (platypusAssociatedState s).IsDensityMatrix := by
  rw [Matrix.isDensityMatrix_iff]
  refine ⟨posSemidef_platypusAssociatedState hs, ?_⟩
  rw [platypusAssociatedState_def, Matrix.trace_diagonal, ← Complex.ofReal_sum,
    (isPlatypusWeight_parts hs).2, Complex.ofReal_one]

/-- Top eigenvalue `sortedEigenvalues _ 0` of `platypusAssociatedState s` equals `s i₀` at any
maximizing coordinate `i₀ : Fin d`. -/
theorem sortedEigenvalues_zero_platypusAssociatedState {d : ℕ} [NeZero d] {s : Fin d → ℝ}
    (hs : IsPlatypusWeight s) {i₀ : Fin d} (hi₀ : ∀ i : Fin d, s i ≤ s i₀) :
    sortedEigenvalues (posSemidef_platypusAssociatedState hs).isHermitian 0 = s i₀ := by
  let hM := (posSemidef_platypusAssociatedState hs).isHermitian
  have hspec : sortedEigenvalues hM = TauCeti.decSort s := by
    refine sortedEigenvalues_eq_decSort_of_orthonormal_eigenvectors hM
      (EuclideanSpace.basisFun (Fin d) ℂ).orthonormal fun i ↦ ?_
    ext a
    simp only [platypusAssociatedState_def, EuclideanSpace.basisFun_apply, Matrix.mulVec_diagonal,
      PiLp.ofLp_single, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    split_ifs with h <;> simp [h]
  rw [hspec]
  obtain ⟨σ, hσ⟩ := TauCeti.exists_perm_decSort s
  exact le_antisymm (by rw [hσ]; exact hi₀ (σ 0))
    (TauCeti.le_decSort_zero s (Nat.pos_of_ne_zero (NeZero.ne d)) i₀)

/-- `EuclideanSpace.single i₀ 1` is a top eigenvector of `platypusAssociatedState s` whenever
`i₀ : Fin d` maximizes `s`. -/
theorem mulVec_platypusAssociatedState_single {d : ℕ} [NeZero d] {s : Fin d → ℝ}
    (hs : IsPlatypusWeight s) {i₀ : Fin d} (hi₀ : ∀ i : Fin d, s i ≤ s i₀) :
    platypusAssociatedState s *ᵥ (EuclideanSpace.single i₀ (1 : ℂ)).ofLp =
      (sortedEigenvalues (posSemidef_platypusAssociatedState hs).isHermitian 0 : ℂ) •
        (EuclideanSpace.single i₀ (1 : ℂ)).ofLp := by
  rw [sortedEigenvalues_zero_platypusAssociatedState hs hi₀, platypusAssociatedState_def]
  ext i
  simp only [Matrix.mulVec_diagonal, PiLp.ofLp_single, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  by_cases hi : i = i₀ <;> simp [hi]

/-- Every `IsPlatypusWeight s` admits a maximizing index `i₀ : Fin d` whose basis vector
`EuclideanSpace.single i₀ 1` is a top eigenvector of `platypusAssociatedState s`. -/
theorem exists_max_platypusWeight_eigenvector {d : ℕ} [NeZero d] {s : Fin d → ℝ}
    (hs : IsPlatypusWeight s) :
    ∃ i₀ : Fin d, (∀ i : Fin d, s i ≤ s i₀) ∧
      platypusAssociatedState s *ᵥ (EuclideanSpace.single i₀ (1 : ℂ)).ofLp =
        (sortedEigenvalues (posSemidef_platypusAssociatedState hs).isHermitian 0 : ℂ) •
          (EuclideanSpace.single i₀ (1 : ℂ)).ofLp := by
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ s Finset.univ_nonempty
  have hi₀' : ∀ i : Fin d, s i ≤ s i₀ := fun i ↦ hi₀ i (Finset.mem_univ i)
  exact ⟨i₀, hi₀', mulVec_platypusAssociatedState_single hs hi₀'⟩

private lemma vonNeumannEntropy_diagonal_ofReal {α : Type*} [Fintype α] [DecidableEq α]
    (f : α → ℝ) :
    (Matrix.diagonal fun a : α ↦ (f a : ℂ)).vonNeumannEntropy = ∑ a : α, Real.negMulLog (f a) := by
  let e := Fintype.equivFin α
  have hsub : (Matrix.diagonal fun a : α ↦ (f a : ℂ)).submatrix e.symm e.symm =
      Matrix.diagonal fun i : Fin (Fintype.card α) ↦ (f (e.symm i) : ℂ) := by
    ext i j; simp [Matrix.diagonal_apply, e.symm.injective.eq_iff]
  have hD : (Matrix.diagonal fun i : Fin (Fintype.card α) ↦ (f (e.symm i) : ℂ)).IsHermitian :=
    Matrix.isHermitian_diagonal_ofReal _
  have hspec : sortedEigenvalues hD = TauCeti.decSort (f ∘ e.symm) := by
    refine sortedEigenvalues_eq_decSort_of_orthonormal_eigenvectors hD
      (EuclideanSpace.basisFun _ ℂ).orthonormal fun i ↦ ?_
    ext k
    simp only [EuclideanSpace.basisFun_apply, Matrix.mulVec_diagonal, PiLp.ofLp_single,
      Pi.smul_apply, smul_eq_mul, Pi.single_apply, Function.comp_apply]
    split_ifs with h <;> simp [h]
  rw [← Matrix.vonNeumannEntropy_submatrix_equiv e.symm, hsub,
    vonNeumannEntropy_eq_sum_sortedEigenvalues hD, hspec]
  obtain ⟨π, hπ⟩ := TauCeti.exists_perm_decSort (f ∘ e.symm)
  rw [hπ]
  simp only [Function.comp_apply]
  rw [Equiv.sum_comp π (fun i ↦ Real.negMulLog (f (e.symm i))),
    Equiv.sum_comp e.symm (fun a ↦ Real.negMulLog (f a))]

private lemma shannonEntropy_ssa {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    {P : α × β × γ → ℝ} (hP : ∀ x, 0 ≤ P x) :
    (∑ a : α, ∑ b : β, ∑ c : γ, Real.negMulLog (P (a, b, c))) +
      (∑ b : β, Real.negMulLog (∑ a : α, ∑ c : γ, P (a, b, c))) ≤
      (∑ a : α, ∑ b : β, Real.negMulLog (∑ c : γ, P (a, b, c))) +
        (∑ b : β, ∑ c : γ, Real.negMulLog (∑ a : α, P (a, b, c))) := by
  classical
  rw [Finset.sum_comm (s := Finset.univ (α := α)),
    Finset.sum_comm (s := Finset.univ (α := α)) (t := Finset.univ (α := β))
      (f := fun a b ↦ Real.negMulLog (∑ c : γ, P (a, b, c))),
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun b _ ↦ ?_
  let w : ℝ := ∑ a : α, ∑ c : γ, P (a, b, c)
  change (∑ a : α, ∑ c : γ, Real.negMulLog (P (a, b, c))) + Real.negMulLog w ≤
    (∑ a : α, Real.negMulLog (∑ c : γ, P (a, b, c))) +
      (∑ c : γ, Real.negMulLog (∑ a : α, P (a, b, c)))
  have hw_nonneg : 0 ≤ w :=
    Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun c _ ↦ hP (a, b, c)
  by_cases hw0 : w = 0
  · have hP0 : ∀ a c, P (a, b, c) = 0 := fun a c ↦ by
      have ha : ∑ c' : γ, P (a, b, c') = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun a' _ ↦
          Finset.sum_nonneg fun c' _ ↦ hP (a', b, c')).mp hw0 a (Finset.mem_univ a)
      exact (Finset.sum_eq_zero_iff_of_nonneg fun c' _ ↦ hP (a, b, c')).mp ha c (Finset.mem_univ c)
    simp [hw0, hP0]
  · let Q : α × γ → ℝ := fun p ↦ w⁻¹ * P (p.1, b, p.2)
    have hQ_nonneg : ∀ p, 0 ≤ Q p := fun _ ↦ mul_nonneg (inv_nonneg.mpr hw_nonneg) (hP _)
    have hQ_sum : ∑ a : α, ∑ c : γ, Q (a, c) = 1 := by
      simp only [Q, ← Finset.mul_sum]; exact inv_mul_cancel₀ hw0
    let DQ : Matrix (α × γ) (α × γ) ℂ := Matrix.diagonal fun p ↦ (Q p : ℂ)
    have hDQ_psd : DQ.PosSemidef :=
      Matrix.posSemidef_diagonal_iff.mpr fun p ↦ RCLike.ofReal_nonneg.mpr (hQ_nonneg p)
    have hDQ_tr : DQ.trace = 1 := by
      rw [Matrix.trace_diagonal, ← Complex.ofReal_sum, Fintype.sum_prod_type, hQ_sum,
        Complex.ofReal_one]
    have hptR : DQ.partialTraceRight =
        Matrix.diagonal fun a : α ↦ ((∑ c : γ, Q (a, c) : ℝ) : ℂ) := by
      ext a₁ a₂; by_cases ha : a₁ = a₂ <;>
        simp [DQ, Matrix.partialTraceRight_apply, Complex.ofReal_sum, ha]
    have hptL : DQ.partialTraceLeft =
        Matrix.diagonal fun c : γ ↦ ((∑ a : α, Q (a, c) : ℝ) : ℂ) := by
      ext c₁ c₂; by_cases hc : c₁ = c₂ <;>
        simp [DQ, Matrix.partialTraceLeft_apply, Complex.ofReal_sum, hc]
    have hsub := Matrix.PosSemidef.vonNeumannEntropy_le_partialTraceRight_add_partialTraceLeft
      hDQ_psd hDQ_tr
    rw [vonNeumannEntropy_diagonal_ofReal, Fintype.sum_prod_type, hptR, hptL,
      vonNeumannEntropy_diagonal_ofReal, vonNeumannEntropy_diagonal_ofReal] at hsub
    have hmul_ac : (∑ a : α, ∑ c : γ, Real.negMulLog (P (a, b, c))) =
        Real.negMulLog w + w * ∑ a : α, ∑ c : γ, Real.negMulLog (Q (a, c)) := by
      simp_rw [show ∀ a c, P (a, b, c) = w * Q (a, c) from
          fun a c ↦ by simp [Q, mul_inv_cancel_left₀ hw0],
        Real.negMulLog_mul, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      rw [hQ_sum, one_mul]
    have hmul_a : (∑ a : α, Real.negMulLog (∑ c : γ, P (a, b, c))) =
        Real.negMulLog w + w * ∑ a : α, Real.negMulLog (∑ c : γ, Q (a, c)) := by
      simp_rw [show ∀ a, (∑ c : γ, P (a, b, c)) = w * ∑ c : γ, Q (a, c) from
          fun a ↦ by simp [Q, ← Finset.mul_sum, mul_inv_cancel_left₀ hw0],
        Real.negMulLog_mul, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      rw [hQ_sum, one_mul]
    have hmul_c : (∑ c : γ, Real.negMulLog (∑ a : α, P (a, b, c))) =
        Real.negMulLog w + w * ∑ c : γ, Real.negMulLog (∑ a : α, Q (a, c)) := by
      have hQ_comm : (∑ c : γ, ∑ a : α, Q (a, c)) = 1 := by rw [Finset.sum_comm]; exact hQ_sum
      simp_rw [show ∀ c, (∑ a : α, P (a, b, c)) = w * ∑ a : α, Q (a, c) from
          fun c ↦ by simp [Q, ← Finset.mul_sum, mul_inv_cancel_left₀ hw0],
        Real.negMulLog_mul, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      rw [hQ_comm, one_mul]
    rw [hmul_ac, hmul_a, hmul_c]
    nlinarith

private lemma eval_add {a b e : Type*} [Fintype a] [DecidableEq a] [Fintype b] [Fintype e]
    (N : StinespringChannel a b e) (ρ σ : Matrix a a ℂ) :
    N.eval (ρ + σ) = N.eval ρ + N.eval σ := by
  simp [StinespringChannel.eval_def, Matrix.mul_add, Matrix.add_mul, Matrix.partialTraceRight_add]

private lemma eval_smul_real {a b e : Type*} [Fintype a] [DecidableEq a] [Fintype b] [Fintype e]
    (N : StinespringChannel a b e) (c : ℝ) (ρ : Matrix a a ℂ) :
    N.eval (c • ρ) = c • N.eval ρ := by
  simp [StinespringChannel.eval_def, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.partialTraceRight_smul]

private lemma comp_add {a b e : Type*} [Fintype a] [DecidableEq a] [Fintype b] [Fintype e]
    (N : StinespringChannel a b e) (ρ σ : Matrix a a ℂ) :
    N.comp (ρ + σ) = N.comp ρ + N.comp σ := by
  simp [StinespringChannel.comp_def, Matrix.mul_add, Matrix.add_mul, Matrix.partialTraceLeft_add]

private lemma comp_smul_real {a b e : Type*} [Fintype a] [DecidableEq a] [Fintype b] [Fintype e]
    (N : StinespringChannel a b e) (c : ℝ) (ρ : Matrix a a ℂ) :
    N.comp (c • ρ) = c • N.comp ρ := by
  simp [StinespringChannel.comp_def, Matrix.mul_smul, Matrix.smul_mul, Matrix.partialTraceLeft_smul]

private lemma eval_sum_smul {a b e ι : Type*} [Fintype a] [DecidableEq a] [Fintype b] [Fintype e]
    (N : StinespringChannel a b e) (S : Finset ι) (c : ι → ℝ) (σ : ι → Matrix a a ℂ) :
    N.eval (∑ u ∈ S, c u • σ u) = ∑ u ∈ S, c u • N.eval (σ u) := by
  induction S using Finset.cons_induction with
  | empty => simp [StinespringChannel.eval_def, Matrix.partialTraceRight_zero]
  | cons u S hu ih => rw [Finset.sum_cons, Finset.sum_cons, eval_add, eval_smul_real, ih]

private lemma comp_sum_smul {a b e ι : Type*} [Fintype a] [DecidableEq a] [Fintype b] [Fintype e]
    (N : StinespringChannel a b e) (S : Finset ι) (c : ι → ℝ) (σ : ι → Matrix a a ℂ) :
    N.comp (∑ u ∈ S, c u • σ u) = ∑ u ∈ S, c u • N.comp (σ u) := by
  induction S using Finset.cons_induction with
  | empty => simp [StinespringChannel.comp_def, Matrix.partialTraceLeft_zero]
  | cons u S hu ih => rw [Finset.sum_cons, Finset.sum_cons, comp_add, comp_smul_real, ih]

private def IsSectorPinched {d : ℕ}
    (ρ : Matrix (Fin (d + 1) × Fin (d + 1)) (Fin (d + 1) × Fin (d + 1)) ℂ) : Prop :=
  ∀ a₁ a₂ a₁' a₂',
    ¬((a₁ = Fin.last d ↔ a₁' = Fin.last d) ∧ (a₂ = Fin.last d ↔ a₂' = Fin.last d)) →
      ρ (a₁, a₂) (a₁', a₂') = 0

private lemma exists_sectorPinched_coherent_ge {d : ℕ}
    (s : Fin d → ℝ) (hs : IsPlatypusWeight s)
    {ρ : Matrix (Fin (d + 1) × Fin (d + 1)) (Fin (d + 1) × Fin (d + 1)) ℂ}
    (hρ : ρ.IsDensityMatrix) :
    ∃ ρ_bar : Matrix (Fin (d + 1) × Fin (d + 1)) (Fin (d + 1) × Fin (d + 1)) ℂ,
      ρ_bar.IsDensityMatrix ∧ IsSectorPinched ρ_bar ∧
        ((platypusChannel s hs).tensorTwo.eval ρ).vonNeumannEntropyTwo -
          ((platypusChannel s hs).tensorTwo.comp ρ).vonNeumannEntropyTwo ≤
        ((platypusChannel s hs).tensorTwo.eval ρ_bar).vonNeumannEntropyTwo -
          ((platypusChannel s hs).tensorTwo.comp ρ_bar).vonNeumannEntropyTwo := by
  let F := platypusChannel s hs
  let dIn : Bool → Fin (d + 1) → ℂ := fun ε a ↦ if ε ∧ a = Fin.last d then -1 else 1
  let dOut : Bool → Fin (d + 1) → ℂ := fun ε b ↦ if ε ∧ b ≠ Fin.last d then -1 else 1
  have hdIn_star : ∀ ε a, star (dIn ε a) = dIn ε a := fun ε a ↦ by
    by_cases h : ε ∧ a = Fin.last d <;> simp [dIn, h]
  have hdIn_sq : ∀ ε a, dIn ε a * dIn ε a = 1 := fun ε a ↦ by
    by_cases h : ε ∧ a = Fin.last d <;> simp [dIn, h]
  have hdOut_star : ∀ ε b, star (dOut ε b) = dOut ε b := fun ε b ↦ by
    by_cases h : ε ∧ b ≠ Fin.last d <;> simp [dOut, h]
  have hdOut_sq : ∀ ε b, dOut ε b * dOut ε b = 1 := fun ε b ↦ by
    by_cases h : ε ∧ b ≠ Fin.last d <;> simp [dOut, h]
  have hiso_sym : ∀ ε b e a, F.iso (b, e) a * dIn ε a = dOut ε b * F.iso (b, e) a := by
    intro ε b e a
    cases ε with
    | false => simp [dIn, dOut]
    | true =>
      by_cases ha : a = Fin.last d
      · subst ha
        by_cases hbe : b = Fin.castSucc e
        · subst hbe; simp [F, dIn, dOut, Fin.castSucc_ne_last e]
        · simp [F, dIn, dOut, hbe]
      · by_cases hba : b = Fin.last d ∧ a = Fin.castSucc e
        · rcases hba with ⟨rfl, rfl⟩; simp [F, dIn, dOut, ha]
        · simp [F, dIn, dOut, ha, hba]
  let Gin : Bool × Bool → Matrix (Fin (d + 1) × Fin (d + 1)) (Fin (d + 1) × Fin (d + 1)) ℂ :=
    fun u ↦ Matrix.diagonal fun p ↦ dIn u.1 p.1 * dIn u.2 p.2
  let Gout : Bool × Bool → Matrix (Fin (d + 1) × Fin (d + 1)) (Fin (d + 1) × Fin (d + 1)) ℂ :=
    fun u ↦ Matrix.diagonal fun p ↦ dOut u.1 p.1 * dOut u.2 p.2
  have hGin_iso : ∀ u, (Gin u)ᴴ * Gin u = 1 := fun u ↦ by
    ext p q; by_cases hpq : p = q
    · subst hpq; simp [Gin, hdIn_star, mul_mul_mul_comm, hdIn_sq]
    · simp [Gin, hpq]
  have hGout_iso : ∀ u, (Gout u)ᴴ * Gout u = 1 := fun u ↦ by
    ext p q; by_cases hpq : p = q
    · subst hpq; simp [Gout, hdOut_star, mul_mul_mul_comm, hdOut_sq]
    · simp [Gout, hpq]
  have hk_diag : ∀ u, (Gout u ⊗ₖ (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)) =
      Matrix.diagonal fun p : (Fin (d + 1) × Fin (d + 1)) × (Fin d × Fin d) ↦
        dOut u.1 p.1.1 * dOut u.2 p.1.2 := fun u ↦ by
    ext ⟨p₁, q₁⟩ ⟨p₂, q₂⟩
    by_cases hp : p₁ = p₂ <;> by_cases hq : q₁ = q₂ <;>
      simp [Gout, Matrix.kroneckerMap_apply, hp, hq]
  have hconj_iso : ∀ u, F.tensorTwo.iso * Gin u =
      (Gout u ⊗ₖ (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)) * F.tensorTwo.iso := by
    intro u; ext ⟨⟨b₁, b₂⟩, ⟨e₁, e₂⟩⟩ ⟨a₁, a₂⟩
    rw [hk_diag u, Matrix.mul_diagonal, Matrix.diagonal_mul, tensorTwo_iso_apply]
    calc (F.iso (b₁, e₁) a₁ * F.iso (b₂, e₂) a₂) * (dIn u.1 a₁ * dIn u.2 a₂)
        = (F.iso (b₁, e₁) a₁ * dIn u.1 a₁) * (F.iso (b₂, e₂) a₂ * dIn u.2 a₂) := by ring
      _ = (dOut u.1 b₁ * F.iso (b₁, e₁) a₁) * (dOut u.2 b₂ * F.iso (b₂, e₂) a₂) := by
          rw [hiso_sym, hiso_sym]
      _ = (dOut u.1 b₁ * dOut u.2 b₂) *
            (F.iso (b₁, e₁) a₁ * F.iso (b₂, e₂) a₂) := by ring
  let σ : Bool × Bool → Matrix (Fin (d + 1) × Fin (d + 1)) (Fin (d + 1) × Fin (d + 1)) ℂ :=
    fun u ↦ Gin u * ρ * (Gin u)ᴴ
  have hσ_dens : ∀ u, (σ u).IsDensityMatrix :=
    fun u ↦ hρ.conj_of_conjTranspose_mul_self (hGin_iso u)
  have hdil : ∀ u, F.tensorTwo.iso * σ u * F.tensorTwo.isoᴴ =
      (Gout u ⊗ₖ (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)) *
        (F.tensorTwo.iso * ρ * F.tensorTwo.isoᴴ) *
        (Gout u ⊗ₖ (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ))ᴴ := fun u ↦ by
    have hc := hconj_iso u
    have hcH : (Gin u)ᴴ * F.tensorTwo.isoᴴ =
        F.tensorTwo.isoᴴ * (Gout u ⊗ₖ (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ))ᴴ := by
      simpa [Matrix.conjTranspose_mul] using congrArg Matrix.conjTranspose hc
    calc F.tensorTwo.iso * (Gin u * ρ * (Gin u)ᴴ) * F.tensorTwo.isoᴴ
        = (F.tensorTwo.iso * Gin u) * ρ * ((Gin u)ᴴ * F.tensorTwo.isoᴴ) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hc, hcH]; simp only [Matrix.mul_assoc]
  have heval_u : ∀ u, F.tensorTwo.eval (σ u) = Gout u * F.tensorTwo.eval ρ * (Gout u)ᴴ := fun u ↦ by
    rw [StinespringChannel.eval_def, StinespringChannel.eval_def, hdil u,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      Matrix.partialTraceRight_mul_kronecker_one, Matrix.partialTraceRight_kronecker_one_mul]
  have hcomp_u : ∀ u, F.tensorTwo.comp (σ u) = F.tensorTwo.comp ρ := fun u ↦ by
    rw [StinespringChannel.comp_def, StinespringChannel.comp_def, hdil u]
    ext e₁ e₂
    simp only [Matrix.partialTraceLeft_apply]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hkH : (Gout u ⊗ₖ (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ))ᴴ =
        Matrix.diagonal fun p : (Fin (d + 1) × Fin (d + 1)) × (Fin d × Fin d) ↦
          dOut u.1 p.1.1 * dOut u.2 p.1.2 := by
      rw [hk_diag u]; ext p q
      by_cases hpq : p = q
      · subst hpq; simp [hdOut_star]
      · simp [Matrix.conjTranspose_apply, hpq, Ne.symm hpq]
    rw [hkH, hk_diag u, Matrix.mul_diagonal, Matrix.diagonal_mul]
    have hsq : (dOut u.1 b.1 * dOut u.2 b.2) * (dOut u.1 b.1 * dOut u.2 b.2) = 1 := by
      rw [mul_mul_mul_comm, hdOut_sq, hdOut_sq, mul_one]
    calc (dOut u.1 b.1 * dOut u.2 b.2) * (F.tensorTwo.iso * ρ * F.tensorTwo.isoᴴ) (b, e₁) (b, e₂) *
          (dOut u.1 b.1 * dOut u.2 b.2)
        = ((dOut u.1 b.1 * dOut u.2 b.2) * (dOut u.1 b.1 * dOut u.2 b.2)) *
            (F.tensorTwo.iso * ρ * F.tensorTwo.isoᴴ) (b, e₁) (b, e₂) := by ring
      _ = _ := by rw [hsq, one_mul]
  let ρ_bar := ∑ u : Bool × Bool, (4⁻¹ : ℝ) • σ u
  have hw_sum : ∑ _u : Bool × Bool, (4⁻¹ : ℝ) = 1 := by
    norm_num [Finset.sum_const, Finset.card_univ]
  have hρ_bar_dens : ρ_bar.IsDensityMatrix := by
    rw [Matrix.isDensityMatrix_iff]
    refine ⟨?_, ?_⟩
    · refine Finset.sum_induction (fun u ↦ (4⁻¹ : ℝ) • σ u) Matrix.PosSemidef
        (fun _ _ ha hb ↦ ha.add hb) Matrix.PosSemidef.zero fun u _ ↦
        (hσ_dens u).posSemidef.smul (by norm_num)
    · dsimp only [ρ_bar]
      rw [Matrix.trace_sum]
      simp_rw [Matrix.trace_smul, (hσ_dens _).trace, Complex.real_smul, mul_one]
      norm_num [Finset.sum_const, Finset.card_univ]
  have hpinch : IsSectorPinched ρ_bar := fun a₁ a₂ a₁' a₂' hsec ↦ by
    have hGinH : ∀ u, (Gin u)ᴴ = Gin u := fun u ↦ by
      ext p q; by_cases hpq : p = q
      · subst hpq; simp [Gin, hdIn_star]
      · simp [Gin, Matrix.conjTranspose_apply, hpq, Ne.symm hpq]
    have hentry : ∀ u, σ u (a₁, a₂) (a₁', a₂') =
        (dIn u.1 a₁ * dIn u.1 a₁') * (dIn u.2 a₂ * dIn u.2 a₂') * ρ (a₁, a₂) (a₁', a₂') :=
      fun u ↦ by
        simp only [σ, hGinH u, Gin, Matrix.diagonal_mul, Matrix.mul_diagonal]; ring
    simp only [ρ_bar, Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul, hentry,
      Fintype.sum_prod_type]
    have h1d : ∀ x x' : Fin (d + 1), ¬(x = Fin.last d ↔ x' = Fin.last d) →
        ∑ ε : Bool, dIn ε x * dIn ε x' = 0 := fun x x' hx ↦ by
      rw [Fintype.sum_bool]
      by_cases h1 : x = Fin.last d <;> by_cases h2 : x' = Fin.last d
      · exact absurd (iff_of_true h1 h2) hx
      · simp [dIn, h1, h2]
      · simp [dIn, h1, h2]
      · exact absurd (iff_of_false h1 h2) hx
    have hfac : (∑ ε₁ : Bool, ∑ ε₂ : Bool,
        ((4⁻¹ : ℝ) : ℂ) * ((dIn ε₁ a₁ * dIn ε₁ a₁') * (dIn ε₂ a₂ * dIn ε₂ a₂') *
          ρ (a₁, a₂) (a₁', a₂'))) =
        ((4⁻¹ : ℝ) : ℂ) * (∑ ε₁ : Bool, dIn ε₁ a₁ * dIn ε₁ a₁') *
          (∑ ε₂ : Bool, dIn ε₂ a₂ * dIn ε₂ a₂') * ρ (a₁, a₂) (a₁', a₂') := by
      calc (∑ ε₁ : Bool, ∑ ε₂ : Bool,
            ((4⁻¹ : ℝ) : ℂ) * ((dIn ε₁ a₁ * dIn ε₁ a₁') * (dIn ε₂ a₂ * dIn ε₂ a₂') *
              ρ (a₁, a₂) (a₁', a₂')))
          = ∑ ε₁ : Bool, ∑ ε₂ : Bool,
              (((4⁻¹ : ℝ) : ℂ) * (dIn ε₁ a₁ * dIn ε₁ a₁') * ρ (a₁, a₂) (a₁', a₂')) *
                (dIn ε₂ a₂ * dIn ε₂ a₂') := by
              refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = ∑ ε₁ : Bool, (((4⁻¹ : ℝ) : ℂ) * (dIn ε₁ a₁ * dIn ε₁ a₁') * ρ (a₁, a₂) (a₁', a₂')) *
              (∑ ε₂ : Bool, dIn ε₂ a₂ * dIn ε₂ a₂') := by
              refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.mul_sum]
        _ = ∑ ε₁ : Bool, (dIn ε₁ a₁ * dIn ε₁ a₁') *
              (((4⁻¹ : ℝ) : ℂ) * (∑ ε₂ : Bool, dIn ε₂ a₂ * dIn ε₂ a₂') *
                ρ (a₁, a₂) (a₁', a₂')) := by
              refine Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = (∑ ε₁ : Bool, dIn ε₁ a₁ * dIn ε₁ a₁') *
              (((4⁻¹ : ℝ) : ℂ) * (∑ ε₂ : Bool, dIn ε₂ a₂ * dIn ε₂ a₂') *
                ρ (a₁, a₂) (a₁', a₂')) := by
              rw [Finset.sum_mul]
        _ = ((4⁻¹ : ℝ) : ℂ) * (∑ ε₁ : Bool, dIn ε₁ a₁ * dIn ε₁ a₁') *
              (∑ ε₂ : Bool, dIn ε₂ a₂ * dIn ε₂ a₂') * ρ (a₁, a₂) (a₁', a₂') := by ring
    rw [hfac]
    by_cases hs₁ : (a₁ = Fin.last d ↔ a₁' = Fin.last d)
    · rw [h1d a₂ a₂' (fun h ↦ hsec ⟨hs₁, h⟩)]; ring
    · rw [h1d a₁ a₁' hs₁]; ring
  refine ⟨ρ_bar, hρ_bar_dens, hpinch, ?_⟩
  have heval_bar : (F.tensorTwo.eval ρ).vonNeumannEntropyTwo ≤
      (F.tensorTwo.eval ρ_bar).vonNeumannEntropyTwo := by
    rw [show F.tensorTwo.eval ρ_bar = ∑ u ∈ Finset.univ, (4⁻¹ : ℝ) • F.tensorTwo.eval (σ u) from
      eval_sum_smul F.tensorTwo Finset.univ _ σ]
    have hconc := sum_mul_vonNeumannEntropyTwo_le Finset.univ
      (p := fun _ : Bool × Bool ↦ (4⁻¹ : ℝ)) (ρ := fun u ↦ F.tensorTwo.eval (σ u))
      (fun _ _ ↦ by norm_num) hw_sum
      (fun u _ ↦ (isDensityMatrix_eval F.tensorTwo (hσ_dens u)).posSemidef)
    have heq : ∀ u : Bool × Bool,
        (F.tensorTwo.eval (σ u)).vonNeumannEntropyTwo =
          (F.tensorTwo.eval ρ).vonNeumannEntropyTwo :=
      fun u ↦ by
        rw [heval_u u, vonNeumannEntropyTwo_conj_of_conjTranspose_mul_self (hGout_iso u)]
    simpa [heq, ← Finset.sum_mul, hw_sum] using hconc
  have hcomp_bar : F.tensorTwo.comp ρ_bar = F.tensorTwo.comp ρ := by
    rw [show F.tensorTwo.comp ρ_bar = ∑ u ∈ Finset.univ, (4⁻¹ : ℝ) • F.tensorTwo.comp (σ u) from
      comp_sum_smul F.tensorTwo Finset.univ _ σ]
    simp_rw [hcomp_u, ← Finset.sum_smul, hw_sum, one_smul]
  rw [hcomp_bar]; linarith

private lemma exists_pureState_convex_decomp {ι : Type*} [Fintype ι] [Nonempty ι]
    {B : Matrix ι ι ℂ} (hB : B.PosSemidef) {w : ℝ} (hw : RCLike.re B.trace = w) :
    ∃ (μ : ι → ℝ) (ψ : ι → Matrix ι ι ℂ),
      (∀ k, 0 ≤ μ k) ∧ (∑ k, μ k = 1) ∧ (∀ k, IsPureState (ψ k)) ∧
        B = ∑ k : ι, (w * μ k) • ψ k := by
  classical
  have hH : B.IsHermitian := hB.isHermitian
  let ψ : ι → Matrix ι ι ℂ := fun k ↦ Matrix.pureStateDensity (hH.eigenvectorBasis k)
  have hψ_pure : ∀ k, IsPureState (ψ k) := fun k ↦
    isPureState_iff.mpr ⟨hH.eigenvectorBasis k, hH.eigenvectorBasis.orthonormal.1 k, rfl⟩
  by_cases hw0 : w = 0
  · subst hw0
    have hB0 : B = 0 := hB.re_trace_eq_zero_iff.mp hw
    let i₀ : ι := Classical.arbitrary ι
    refine ⟨Pi.single i₀ 1, ψ, fun k ↦ by by_cases hk : k = i₀ <;> simp [hk],
      by simp, hψ_pure, by simp [hB0]⟩
  · refine ⟨fun k ↦ w⁻¹ * hH.eigenvalues k, ψ, ?_, ?_, hψ_pure, ?_⟩
    · intro k
      have hw_nonneg : 0 ≤ w := by
        rw [← hw, hH.trace_eq_sum_eigenvalues, map_sum]
        exact Finset.sum_nonneg fun j _ ↦ by simpa using hB.eigenvalues_nonneg j
      exact mul_nonneg (inv_nonneg.mpr hw_nonneg) (hB.eigenvalues_nonneg k)
    · rw [← Finset.mul_sum, show (∑ k : ι, hH.eigenvalues k) = w by
        rw [← hw, hH.trace_eq_sum_eigenvalues, map_sum]; simp, inv_mul_cancel₀ hw0]
    · ext i j
      conv_lhs => rw [hH.spectral_theorem, Unitary.conjStarAlgAut_apply]
      rw [Matrix.mul_apply, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [ψ]
      rw [Matrix.mul_diagonal, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_apply, Function.comp_apply, Matrix.smul_apply, Complex.real_smul,
        mul_inv_cancel_left₀ hw0, Matrix.pureStateDensity_apply,
        ← hH.eigenvectorUnitary_apply i k, ← hH.eigenvectorUnitary_apply j k]
      change ((hH.eigenvectorUnitary : Matrix ι ι ℂ) i k) * (hH.eigenvalues k : ℂ) *
          star ((hH.eigenvectorUnitary : Matrix ι ι ℂ) j k) =
        (hH.eigenvalues k : ℂ) * (((hH.eigenvectorUnitary : Matrix ι ι ℂ) i k) *
          star ((hH.eigenvectorUnitary : Matrix ι ι ℂ) j k))
      ring

private def platypusLastProj (d : ℕ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ :=
  Matrix.diagonal (Pi.single (Fin.last d) 1)

private def embedCastSucc {d : ℕ} (B : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ :=
  Matrix.of fun a a' ↦ Fin.lastCases 0 (fun i ↦ Fin.lastCases 0 (fun i' ↦ B i i') a') a

private def embedCastSuccTwo {d : ℕ} (B : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    Matrix (Fin (d + 1) × Fin (d + 1)) (Fin (d + 1) × Fin (d + 1)) ℂ :=
  Matrix.of fun p q ↦ Fin.lastCases 0 (fun i₁ ↦ Fin.lastCases 0 (fun i₂ ↦
    Fin.lastCases 0 (fun i₁' ↦ Fin.lastCases 0 (fun i₂' ↦ B (i₁, i₂) (i₁', i₂')) q.2) q.1)
      p.2) p.1

private lemma trace_platypusLastProj (d : ℕ) : (platypusLastProj d).trace = 1 := by
  simp [platypusLastProj, Matrix.trace_diagonal]

private lemma platypus_dilated_lastProj {d : ℕ}
    (s : Fin d → ℝ) (hs : IsPlatypusWeight s) :
    (platypusChannel s hs).iso * platypusLastProj d * (platypusChannel s hs).isoᴴ =
      Matrix.of fun p q : Fin (d + 1) × Fin d ↦
        (if p.1 = Fin.castSucc p.2 then (Real.sqrt (s p.2) : ℂ) else 0) *
          (if q.1 = Fin.castSucc q.2 then (Real.sqrt (s q.2) : ℂ) else 0) := by
  ext ⟨b, e⟩ ⟨b', e'⟩
  have hL : ∀ a' : Fin (d + 1),
      ((platypusChannel s hs).iso * platypusLastProj d) (b, e) a' =
        if a' = Fin.last d ∧ b = Fin.castSucc e then (Real.sqrt (s e) : ℂ) else 0 := fun a' ↦ by
    simp only [platypusLastProj, Matrix.mul_diagonal, Pi.single_apply]
    by_cases ha' : a' = Fin.last d
    · subst ha'; simp [platypusChannel_iso_apply]
    · simp [ha']
  rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.last d)
    (fun a' _ ha' ↦ by simp [hL a', ha']) (by simp), hL (Fin.last d)]
  simp only [true_and, Matrix.conjTranspose_apply, Matrix.of_apply, platypusChannel_iso_apply,
    ↓reduceIte]
  by_cases hb : b = Fin.castSucc e <;> by_cases hb' : b' = Fin.castSucc e' <;>
    simp [hb, hb', Complex.conj_ofReal]

private lemma platypus_eval_lastProj {d : ℕ} (s : Fin d → ℝ) (hs : IsPlatypusWeight s) :
    (platypusChannel s hs).eval (platypusLastProj d) =
      Matrix.diagonal (Fin.lastCases 0 fun e ↦ (s e : ℂ)) := by
  ext b b'
  rw [StinespringChannel.eval_def, platypus_dilated_lastProj, Matrix.partialTraceRight_apply]
  simp only [Matrix.of_apply]
  cases b using Fin.lastCases <;> cases b' using Fin.lastCases
  · simp [(Fin.castSucc_ne_last _).symm]
  · rename_i j'; simp [(Fin.castSucc_ne_last _).symm]
  · rename_i j; simp [(Fin.castSucc_ne_last _).symm]
  · rename_i j j'
    simp only [Fin.castSucc_inj]
    by_cases hjj : j = j'
    · subst hjj
      rw [Finset.sum_eq_single j (fun e _ he ↦ by simp [he.symm]) (by simp)]
      simp [← Complex.ofReal_mul, Real.mul_self_sqrt ((isPlatypusWeight_parts hs).1 j)]
    · simp only [Matrix.diagonal_apply, Fin.castSucc_inj, hjj, ↓reduceIte]
      refine Finset.sum_eq_zero fun e _ ↦ ?_
      by_cases hj : j = e <;> by_cases hj' : j' = e
      · exact absurd (hj.trans hj'.symm) hjj
      · simp [hj, hj']
      · simp [hj, hj']
      · simp [hj, hj']

private lemma platypus_comp_lastProj {d : ℕ} (s : Fin d → ℝ) (hs : IsPlatypusWeight s) :
    (platypusChannel s hs).comp (platypusLastProj d) = platypusAssociatedState s := by
  ext e e'
  rw [StinespringChannel.comp_def, platypus_dilated_lastProj, Matrix.partialTraceLeft_apply,
    platypusAssociatedState_def]
  simp only [Matrix.of_apply]
  by_cases hee : e = e'
  · subst hee
    rw [Finset.sum_eq_single (Fin.castSucc e) (fun b _ hb ↦ by simp [hb]) (by simp)]
    simp [← Complex.ofReal_mul, Real.mul_self_sqrt ((isPlatypusWeight_parts hs).1 e)]
  · rw [Matrix.diagonal_apply_ne _ hee]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    by_cases hb : b = Fin.castSucc e <;> by_cases hb' : b = Fin.castSucc e'
    · exact absurd (Fin.castSucc_injective _ (hb.symm.trans hb')) hee
    · have hne : Fin.castSucc e ≠ Fin.castSucc e' := fun h ↦ hee (Fin.castSucc_injective _ h)
      simp [hb, hne]
    · have hne : Fin.castSucc e' ≠ Fin.castSucc e := fun h ↦ hee (Fin.castSucc_injective _ h.symm)
      simp [hb', hne]
    · simp [hb, hb']

private lemma platypus_dilated_embedCastSucc {d : ℕ}
    (s : Fin d → ℝ) (hs : IsPlatypusWeight s) (B : Matrix (Fin d) (Fin d) ℂ) :
    (platypusChannel s hs).iso * embedCastSucc B * (platypusChannel s hs).isoᴴ =
      platypusLastProj d ⊗ₖ B := by
  let F := platypusChannel s hs
  have hL : F.iso * embedCastSucc B =
      Matrix.of fun (b, e) a' ↦
        if b = Fin.last d then Fin.lastCases 0 (fun i' ↦ B e i') a' else 0 := by
    ext ⟨b, e⟩ a'
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    simp only [embedCastSucc, Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc,
      mul_zero, add_zero, F, platypusChannel_iso_apply, Fin.castSucc_ne_last, ↓reduceIte,
      Fin.castSucc_inj]
    by_cases hb : b = Fin.last d
    · subst hb; simp only [true_and, ↓reduceIte]
      rw [Finset.sum_eq_single e (fun i _ hi ↦ by simp [hi]) (by simp)]
      simp
    · simp [hb]
  ext ⟨b, e⟩ ⟨b', e'⟩
  rw [hL, Matrix.mul_apply, Fin.sum_univ_castSucc]
  simp only [Matrix.of_apply, Matrix.conjTranspose_apply, Fin.lastCases_last,
    Fin.lastCases_castSucc, platypusChannel_iso_apply,
    Fin.castSucc_ne_last, ↓reduceIte, Fin.castSucc_inj, platypusLastProj,
    Matrix.kroneckerMap_apply, Matrix.diagonal_apply, Pi.single_apply]
  by_cases hb : b = Fin.last d <;> by_cases hb' : b' = Fin.last d
  · subst hb hb'; simp only [↓reduceIte, true_and, one_mul]
    rw [Finset.sum_eq_single e' (fun i' _ hi' ↦ by simp [hi']) (by simp)]
    simp
  · simp [hb, hb', Ne.symm hb']
  · simp [hb]
  · simp [hb]

private lemma platypus_eval_embedCastSucc {d : ℕ}
    (s : Fin d → ℝ) (hs : IsPlatypusWeight s) (B : Matrix (Fin d) (Fin d) ℂ) :
    (platypusChannel s hs).eval (embedCastSucc B) = B.trace • platypusLastProj d := by
  rw [StinespringChannel.eval_def, platypus_dilated_embedCastSucc,
    Matrix.partialTraceRight_kronecker]

private lemma platypus_comp_embedCastSucc {d : ℕ}
    (s : Fin d → ℝ) (hs : IsPlatypusWeight s) (B : Matrix (Fin d) (Fin d) ℂ) :
    (platypusChannel s hs).comp (embedCastSucc B) = B := by
  rw [StinespringChannel.comp_def, platypus_dilated_embedCastSucc,
    Matrix.partialTraceLeft_kronecker, trace_platypusLastProj, one_smul]

private lemma platypus_dilated_embedCastSuccTwo {d : ℕ}
    (s : Fin d → ℝ) (hs : IsPlatypusWeight s)
    (B : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    (platypusChannel s hs).tensorTwo.iso * embedCastSuccTwo B *
        (platypusChannel s hs).tensorTwo.isoᴴ =
      (platypusLastProj d ⊗ₖ platypusLastProj d) ⊗ₖ B := by
  let F := platypusChannel s hs
  have hL : F.tensorTwo.iso * embedCastSuccTwo B =
      Matrix.of fun ((b₁, b₂), (e₁, e₂)) (a₁', a₂') ↦
        if b₁ = Fin.last d ∧ b₂ = Fin.last d then
          Fin.lastCases 0 (fun i₁' ↦ Fin.lastCases 0 (fun i₂' ↦ B (e₁, e₂) (i₁', i₂')) a₂') a₁'
        else 0 := by
    ext ⟨⟨b₁, b₂⟩, ⟨e₁, e₂⟩⟩ ⟨a₁', a₂'⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp_rw [Fin.sum_univ_castSucc]
    simp only [embedCastSuccTwo, Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc,
      mul_zero, add_zero, Finset.sum_const_zero, tensorTwo_iso_apply, F, platypusChannel_iso_apply,
      Fin.castSucc_ne_last, ↓reduceIte, Fin.castSucc_inj]
    by_cases hb : b₁ = Fin.last d ∧ b₂ = Fin.last d
    · rcases hb with ⟨rfl, rfl⟩; simp only [true_and, and_self, ↓reduceIte]
      rw [Finset.sum_eq_single e₁ (fun i₁ _ hi₁ ↦ by simp [hi₁]) (by simp),
        Finset.sum_eq_single e₂ (fun i₂ _ hi₂ ↦ by simp [hi₂]) (by simp)]
      simp
    · simp only [hb, ↓reduceIte]
      refine Finset.sum_eq_zero fun i₁ _ ↦ Finset.sum_eq_zero fun i₂ _ ↦ ?_
      by_cases h1 : b₁ = Fin.last d <;> by_cases h2 : b₂ = Fin.last d
      · exact absurd ⟨h1, h2⟩ hb
      · simp [h1, h2]
      · simp [h1]
      · simp [h1]
  ext ⟨⟨b₁, b₂⟩, ⟨e₁, e₂⟩⟩ ⟨⟨b₁', b₂'⟩, ⟨e₁', e₂'⟩⟩
  rw [hL, Matrix.mul_apply, Fintype.sum_prod_type]
  simp_rw [Fin.sum_univ_castSucc]
  simp only [Matrix.of_apply, Matrix.conjTranspose_apply, Fin.lastCases_last,
    Fin.lastCases_castSucc, tensorTwo_iso_apply,
    platypusChannel_iso_apply, Fin.castSucc_ne_last, ↓reduceIte, Fin.castSucc_inj,
    platypusLastProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply, Pi.single_apply]
  by_cases hb : b₁ = Fin.last d ∧ b₂ = Fin.last d
  · rcases hb with ⟨rfl, rfl⟩; simp only [and_self, ↓reduceIte]
    by_cases hb' : b₁' = Fin.last d ∧ b₂' = Fin.last d
    · rcases hb' with ⟨rfl, rfl⟩; simp only [↓reduceIte, true_and, mul_one, one_mul]
      rw [Finset.sum_eq_single e₁' (fun i₁' _ hi₁' ↦ by simp [hi₁']) (by simp),
        Finset.sum_eq_single e₂' (fun i₂' _ hi₂' ↦ by simp [hi₂']) (by simp)]
      simp
    · have hmul0 : (if Fin.last d = b₁' then (1 : ℂ) else 0) *
          (if Fin.last d = b₂' then 1 else 0) = 0 := by
        by_cases h1 : b₁' = Fin.last d <;> by_cases h2 : b₂' = Fin.last d
        · exact absurd ⟨h1, h2⟩ hb'
        · simp [Ne.symm h2]
        · simp [Ne.symm h1]
        · simp [Ne.symm h1]
      rw [hmul0, zero_mul, zero_mul]
      simp only [zero_mul, add_zero, Finset.sum_const_zero]
      refine Finset.sum_eq_zero fun i₁' _ ↦ Finset.sum_eq_zero fun i₂' _ ↦ ?_
      by_cases h1 : b₁' = Fin.last d <;> by_cases h2 : b₂' = Fin.last d
      · exact absurd ⟨h1, h2⟩ hb'
      · simp [h1, h2]
      · simp [h1]
      · simp [h1]
  · have hmul0 : (if b₁ = b₁' then if b₁ = Fin.last d then (1 : ℂ) else 0 else 0) *
        (if b₂ = b₂' then if b₂ = Fin.last d then 1 else 0 else 0) = 0 := by
      by_cases h1 : b₁ = Fin.last d <;> by_cases h2 : b₂ = Fin.last d
      · exact absurd ⟨h1, h2⟩ hb
      · simp [h2]
      · simp [h1]
      · simp [h1]
    simp [hb, hmul0]

private lemma platypus_tensorTwo_eval_embedCastSuccTwo {d : ℕ}
    (s : Fin d → ℝ) (hs : IsPlatypusWeight s)
    (B : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    (platypusChannel s hs).tensorTwo.eval (embedCastSuccTwo B) =
      B.trace • (platypusLastProj d ⊗ₖ platypusLastProj d) := by
  rw [StinespringChannel.eval_def, platypus_dilated_embedCastSuccTwo,
    Matrix.partialTraceRight_kronecker]

private lemma platypus_tensorTwo_comp_embedCastSuccTwo {d : ℕ}
    (s : Fin d → ℝ) (hs : IsPlatypusWeight s)
    (B : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    (platypusChannel s hs).tensorTwo.comp (embedCastSuccTwo B) = B := by
  rw [StinespringChannel.comp_def, platypus_dilated_embedCastSuccTwo,
    Matrix.partialTraceLeft_kronecker, Matrix.trace_kronecker, trace_platypusLastProj,
    one_mul, one_smul]

private def platypusSectorWeight {d : ℕ}
    (ρ : Matrix (Fin (d + 1) × Fin (d + 1)) (Fin (d + 1) × Fin (d + 1)) ℂ)
    (J : Finset (Fin 2)) : ℝ :=
  if (0 : Fin 2) ∈ J then
    if (1 : Fin 2) ∈ J then
      ∑ i : Fin d, ∑ j : Fin d, RCLike.re (ρ (Fin.castSucc i, Fin.castSucc j)
        (Fin.castSucc i, Fin.castSucc j))
    else
      ∑ i : Fin d, RCLike.re (ρ (Fin.castSucc i, Fin.last d) (Fin.castSucc i, Fin.last d))
  else
    if (1 : Fin 2) ∈ J then
      ∑ j : Fin d, RCLike.re (ρ (Fin.last d, Fin.castSucc j) (Fin.last d, Fin.castSucc j))
    else
      RCLike.re (ρ (Fin.last d, Fin.last d) (Fin.last d, Fin.last d))

private lemma psd_diag_eq_ofReal_re {n : Type*} {A : Matrix n n ℂ} (hA : A.PosSemidef) (i : n) :
    A i i = ((RCLike.re (A i i) : ℝ) : ℂ) := by
  have h := congrFun (congrFun hA.isHermitian.eq i) i
  simp only [Matrix.conjTranspose_apply, Complex.star_def] at h
  exact (Complex.conj_eq_iff_re.mp h).symm

private lemma psd_re_diag_nonneg {n : Type*} {A : Matrix n n ℂ} (hA : A.PosSemidef) (i : n) :
    0 ≤ RCLike.re (A i i) := by
  have h := hA.diag_nonneg (i := i)
  rw [psd_diag_eq_ofReal_re hA i] at h
  exact RCLike.ofReal_nonneg.mp h

private lemma eq_sector_decomp_of_isSectorPinched {d : ℕ}
    {ρ : Matrix (Fin (d + 1) × Fin (d + 1)) (Fin (d + 1) × Fin (d + 1)) ℂ}
    (hρ : ρ.PosSemidef) (hpinch : IsSectorPinched ρ) :
    ρ = platypusSectorWeight ρ ∅ • (platypusLastProj d ⊗ₖ platypusLastProj d) +
      embedCastSucc (ρ.submatrix (fun i : Fin d ↦ (Fin.castSucc i, Fin.last d))
        (fun i : Fin d ↦ (Fin.castSucc i, Fin.last d))) ⊗ₖ platypusLastProj d +
      platypusLastProj d ⊗ₖ embedCastSucc
        (ρ.submatrix (fun j : Fin d ↦ (Fin.last d, Fin.castSucc j))
          (fun j : Fin d ↦ (Fin.last d, Fin.castSucc j))) +
      embedCastSuccTwo (ρ.submatrix
        (fun q : Fin d × Fin d ↦ (Fin.castSucc q.1, Fin.castSucc q.2))
        (fun q : Fin d × Fin d ↦ (Fin.castSucc q.1, Fin.castSucc q.2))) := by
  ext ⟨a₁, a₂⟩ ⟨a₁', a₂'⟩
  have hp_cl1 : ∀ x y z, ρ (Fin.castSucc x, y) (Fin.last d, z) = 0 := fun x y z ↦
    hpinch _ _ _ _ fun h ↦ Fin.castSucc_ne_last x (h.1.mpr rfl)
  have hp_lc1 : ∀ x y z, ρ (Fin.last d, y) (Fin.castSucc x, z) = 0 := fun x y z ↦
    hpinch _ _ _ _ fun h ↦ Fin.castSucc_ne_last x (h.1.mp rfl)
  have hp_cl2 : ∀ x y z, ρ (x, Fin.castSucc y) (z, Fin.last d) = 0 := fun x y z ↦
    hpinch _ _ _ _ fun h ↦ Fin.castSucc_ne_last y (h.2.mpr rfl)
  have hp_lc2 : ∀ x y z, ρ (x, Fin.last d) (z, Fin.castSucc y) = 0 := fun x y z ↦
    hpinch _ _ _ _ fun h ↦ Fin.castSucc_ne_last y (h.2.mp rfl)
  cases a₁ using Fin.lastCases <;> cases a₁' using Fin.lastCases <;>
    cases a₂ using Fin.lastCases <;> cases a₂' using Fin.lastCases
  all_goals simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul,
    Matrix.kroneckerMap_apply, platypusLastProj, embedCastSucc, embedCastSuccTwo,
    Matrix.of_apply, Matrix.diagonal_apply, Pi.single_apply, Fin.lastCases_last,
    Fin.lastCases_castSucc, platypusSectorWeight, Finset.notMem_empty, ↓reduceIte,
    Fin.castSucc_ne_last, (Fin.castSucc_ne_last _).symm, Fin.castSucc_inj, Matrix.submatrix_apply,
    mul_zero, zero_mul, add_zero, mul_one, one_mul, hp_cl1, hp_lc1, hp_cl2, hp_lc2]
  · exact psd_diag_eq_ofReal_re hρ (Fin.last d, Fin.last d)
  · simp
  · simp
  · simp

private lemma platypus_eval_pinched_eq {d : ℕ}
    (s : Fin d → ℝ) (hs : IsPlatypusWeight s)
    {ρ : Matrix (Fin (d + 1) × Fin (d + 1)) (Fin (d + 1) × Fin (d + 1)) ℂ}
    (hρ : ρ.PosSemidef) (hpinch : IsSectorPinched ρ) :
    (platypusChannel s hs).tensorTwo.eval ρ =
      platypusSectorWeight ρ ∅ •
          ((platypusChannel s hs).eval (platypusLastProj d) ⊗ₖ
            (platypusChannel s hs).eval (platypusLastProj d)) +
        platypusSectorWeight ρ {0} •
          (platypusLastProj d ⊗ₖ (platypusChannel s hs).eval (platypusLastProj d)) +
        platypusSectorWeight ρ {1} •
          ((platypusChannel s hs).eval (platypusLastProj d) ⊗ₖ platypusLastProj d) +
        platypusSectorWeight ρ {0, 1} • (platypusLastProj d ⊗ₖ platypusLastProj d) := by
  let B₁ := ρ.submatrix (fun i : Fin d ↦ (Fin.castSucc i, Fin.last d))
    (fun i : Fin d ↦ (Fin.castSucc i, Fin.last d))
  let B₂ := ρ.submatrix (fun j : Fin d ↦ (Fin.last d, Fin.castSucc j))
    (fun j : Fin d ↦ (Fin.last d, Fin.castSucc j))
  let B₁₂ := ρ.submatrix (fun q : Fin d × Fin d ↦ (Fin.castSucc q.1, Fin.castSucc q.2))
    (fun q : Fin d × Fin d ↦ (Fin.castSucc q.1, Fin.castSucc q.2))
  have htr₁ : B₁.trace = (platypusSectorWeight ρ {0} : ℂ) := by
    have h0 : (0 : Fin 2) ∈ ({0} : Finset (Fin 2)) := by decide
    have h1 : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by decide
    simp only [B₁, platypusSectorWeight, h0, h1, ↓reduceIte, Complex.ofReal_sum, Matrix.trace,
      Matrix.diag, Matrix.submatrix_apply]
    exact Finset.sum_congr rfl fun i _ ↦ psd_diag_eq_ofReal_re hρ _
  have htr₂ : B₂.trace = (platypusSectorWeight ρ {1} : ℂ) := by
    have h0 : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
    have h1 : (1 : Fin 2) ∈ ({1} : Finset (Fin 2)) := by decide
    simp only [B₂, platypusSectorWeight, h0, h1, ↓reduceIte, Complex.ofReal_sum, Matrix.trace,
      Matrix.diag, Matrix.submatrix_apply]
    exact Finset.sum_congr rfl fun j _ ↦ psd_diag_eq_ofReal_re hρ _
  have htr₁₂ : B₁₂.trace = (platypusSectorWeight ρ {0, 1} : ℂ) := by
    have h0 : (0 : Fin 2) ∈ ({0, 1} : Finset (Fin 2)) := by decide
    have h1 : (1 : Fin 2) ∈ ({0, 1} : Finset (Fin 2)) := by decide
    simp only [B₁₂, platypusSectorWeight, h0, h1, ↓reduceIte, Complex.ofReal_sum]
    rw [Matrix.trace, Fintype.sum_prod_type]
    simp only [Matrix.diag, Matrix.submatrix_apply]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ psd_diag_eq_ofReal_re hρ _
  conv_lhs => rw [eq_sector_decomp_of_isSectorPinched hρ hpinch]
  rw [eval_add, eval_add, eval_add, eval_smul_real, tensorTwo_eval_kronecker,
    tensorTwo_eval_kronecker, tensorTwo_eval_kronecker, platypus_eval_embedCastSucc,
    platypus_eval_embedCastSucc, platypus_tensorTwo_eval_embedCastSuccTwo,
    htr₁, htr₂, htr₁₂, Matrix.smul_kronecker, Matrix.kronecker_smul]
  rfl

private lemma platypus_comp_pinched_eq {d : ℕ}
    (s : Fin d → ℝ) (hs : IsPlatypusWeight s)
    {ρ : Matrix (Fin (d + 1) × Fin (d + 1)) (Fin (d + 1) × Fin (d + 1)) ℂ}
    (hρ : ρ.PosSemidef) (hpinch : IsSectorPinched ρ) :
    (platypusChannel s hs).tensorTwo.comp ρ =
      platypusSectorWeight ρ ∅ • (platypusAssociatedState s ⊗ₖ platypusAssociatedState s) +
        (ρ.submatrix (fun i : Fin d ↦ (Fin.castSucc i, Fin.last d))
          (fun i : Fin d ↦ (Fin.castSucc i, Fin.last d))) ⊗ₖ platypusAssociatedState s +
        platypusAssociatedState s ⊗ₖ
          (ρ.submatrix (fun j : Fin d ↦ (Fin.last d, Fin.castSucc j))
            (fun j : Fin d ↦ (Fin.last d, Fin.castSucc j))) +
        ρ.submatrix (fun q : Fin d × Fin d ↦ (Fin.castSucc q.1, Fin.castSucc q.2))
          (fun q : Fin d × Fin d ↦ (Fin.castSucc q.1, Fin.castSucc q.2)) := by
  conv_lhs => rw [eq_sector_decomp_of_isSectorPinched hρ hpinch]
  rw [comp_add, comp_add, comp_add, comp_smul_real, tensorTwo_comp_kronecker,
    tensorTwo_comp_kronecker, tensorTwo_comp_kronecker, platypus_comp_lastProj,
    platypus_comp_embedCastSucc, platypus_comp_embedCastSucc,
    platypus_tensorTwo_comp_embedCastSuccTwo]

private lemma platypus_classical_ssa_bound {d : ℕ}
    (s : Fin d → ℝ) (hs : IsPlatypusWeight s) (i₀ : Fin d)
    {p : Finset (Fin 2) → ℝ} (hp_nonneg : ∀ J, 0 ≤ p J) (hp_sum : ∑ J, p J = 1) :
    Matrix.vonNeumannEntropyTwo
        (p ∅ • ((platypusChannel s hs).eval (platypusLastProj d) ⊗ₖ
            (platypusChannel s hs).eval (platypusLastProj d)) +
          p {0} • (platypusLastProj d ⊗ₖ (platypusChannel s hs).eval (platypusLastProj d)) +
          p {1} • ((platypusChannel s hs).eval (platypusLastProj d) ⊗ₖ platypusLastProj d) +
          p {0, 1} • (platypusLastProj d ⊗ₖ platypusLastProj d)) -
      Matrix.vonNeumannEntropyTwo
        (alignedSpinMixtureTwo (platypusAssociatedState s) (EuclideanSpace.single i₀ 1) p) ≤
      2 * coherentInfo (platypusChannel s hs) := by
  let F := platypusChannel s hs
  let vM : EuclideanSpace ℂ (Fin d) := EuclideanSpace.single i₀ 1
  let q : Bool × Bool → ℝ := fun x ↦
    p ((if x.1 then ∅ else {0}) ∪ (if x.2 then ∅ else {1}))
  have hsum_fin2 : ∀ f : Finset (Fin 2) → ℝ,
      ∑ J : Finset (Fin 2), f J = f ∅ + f {0} + f {1} + f {0, 1} := fun f ↦ by
    rw [show (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    ring
  have h01 : ({0} ∪ {1} : Finset (Fin 2)) = {0, 1} := rfl
  have hq_nonneg : ∀ x, 0 ≤ q x := fun _ ↦ hp_nonneg _
  have hq_sum : ∑ x : Bool × Bool, q x = 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_bool]
    rw [← hp_sum, hsum_fin2]
    simp only [q, ↓reduceIte, Bool.false_eq_true, Finset.empty_union, Finset.union_empty]
    rw [h01]; ring
  let W : Bool → Fin d → ℝ := fun x e ↦ if x then s e else if e = i₀ then 1 else 0
  have hW_nonneg : ∀ x e, 0 ≤ W x e := fun x e ↦ by
    cases x
    · by_cases he : e = i₀ <;> simp [W, he]
    · exact (isPlatypusWeight_parts hs).1 e
  have hW_sum : ∀ x, ∑ e : Fin d, W x e = 1 := fun x ↦ by
    cases x
    · simp [W]
    · simpa [W] using (isPlatypusWeight_parts hs).2
  have hP0_diag : Matrix.pureStateDensity vM = Matrix.diagonal fun e : Fin d ↦ (W false e : ℂ) := by
    ext i j
    by_cases hij : i = j
    · subst hij; by_cases hi : i = i₀ <;> simp [vM, Matrix.pureStateDensity_apply, W, hi]
    · rw [Matrix.diagonal_apply_ne _ hij]
      by_cases hi : i = i₀ <;> by_cases hj : j = i₀
      · exact absurd (hi.trans hj.symm) hij
      · simp [vM, Matrix.pureStateDensity_apply, hi, hj]
      · simp [vM, Matrix.pureStateDensity_apply, hi, hj]
      · simp [vM, Matrix.pureStateDensity_apply, hi]
  let P : Bool → Bool → Fin d → Fin d → ℝ := fun x₁ x₂ e₁ e₂ ↦
    q (x₁, x₂) * W x₁ e₁ * W x₂ e₂
  have hP_nonneg : ∀ x₁ x₂ e₁ e₂, 0 ≤ P x₁ x₂ e₁ e₂ := fun _ _ _ _ ↦
    mul_nonneg (mul_nonneg (hq_nonneg _) (hW_nonneg _ _)) (hW_nonneg _ _)
  have heval_diag :
      p ∅ • (F.eval (platypusLastProj d) ⊗ₖ F.eval (platypusLastProj d)) +
        p {0} • (platypusLastProj d ⊗ₖ F.eval (platypusLastProj d)) +
        p {1} • (F.eval (platypusLastProj d) ⊗ₖ platypusLastProj d) +
        p {0, 1} • (platypusLastProj d ⊗ₖ platypusLastProj d) =
      Matrix.diagonal fun b : Fin (d + 1) × Fin (d + 1) ↦
        ((Fin.lastCases
          (Fin.lastCases (p {0, 1}) (fun j ↦ s j * p {0}) b.2)
          (fun i ↦ Fin.lastCases (s i * p {1}) (fun j ↦ s i * s j * p ∅) b.2) b.1 : ℝ) : ℂ) := by
    rw [platypus_eval_lastProj]
    ext ⟨b₁, b₂⟩ ⟨b₁', b₂'⟩
    by_cases hb : (b₁, b₂) = (b₁', b₂')
    · rcases Prod.mk.inj hb with ⟨rfl, rfl⟩
      cases b₁ using Fin.lastCases <;> cases b₂ using Fin.lastCases <;>
        simp [platypusLastProj, Matrix.kroneckerMap_apply, Fin.castSucc_ne_last,
          Complex.real_smul] <;> ring
    · rw [Matrix.diagonal_apply_ne _ hb]
      by_cases h1 : b₁ = b₁' <;> by_cases h2 : b₂ = b₂'
      · exact absurd (Prod.ext h1 h2) hb
      · simp [platypusLastProj, Matrix.kroneckerMap_apply, h1, h2]
      · simp [platypusLastProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply, h1]
      · simp [platypusLastProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply, h1]
  have heval_ent :
      (p ∅ • (F.eval (platypusLastProj d) ⊗ₖ F.eval (platypusLastProj d)) +
        p {0} • (platypusLastProj d ⊗ₖ F.eval (platypusLastProj d)) +
        p {1} • (F.eval (platypusLastProj d) ⊗ₖ platypusLastProj d) +
        p {0, 1} • (platypusLastProj d ⊗ₖ platypusLastProj d)).vonNeumannEntropy =
      ∑ x₁ : Bool, ∑ x₂ : Bool, ∑ e₁ : Fin d, ∑ e₂ : Fin d, Real.negMulLog (P x₁ x₂ e₁ e₂) := by
    rw [heval_diag, vonNeumannEntropy_diagonal_ofReal, Fintype.sum_prod_type]
    simp_rw [Fin.sum_univ_castSucc, Fin.lastCases_castSucc, Fin.lastCases_last]
    rw [Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
    have hff : (∑ e₁ : Fin d, ∑ e₂ : Fin d, Real.negMulLog (P false false e₁ e₂)) =
        Real.negMulLog (p {0, 1}) := by
      rw [Finset.sum_eq_single i₀ (fun e₁ _ he₁ ↦ by simp [P, W, he₁]) (by simp),
        Finset.sum_eq_single i₀ (fun e₂ _ he₂ ↦ by simp [P, W, he₂]) (by simp)]
      simp [P, q, W, h01]
    have hft : (∑ e₁ : Fin d, ∑ e₂ : Fin d, Real.negMulLog (P false true e₁ e₂)) =
        ∑ e₂ : Fin d, Real.negMulLog (s e₂ * p {0}) := by
      rw [Finset.sum_eq_single i₀ (fun e₁ _ he₁ ↦ by simp [P, W, he₁]) (by simp)]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp [P, q, W, mul_comm]
    have htf : (∑ e₁ : Fin d, ∑ e₂ : Fin d, Real.negMulLog (P true false e₁ e₂)) =
        ∑ e₁ : Fin d, Real.negMulLog (s e₁ * p {1}) :=
      Finset.sum_congr rfl fun e₁ _ ↦ by
        rw [Finset.sum_eq_single i₀ (fun e₂ _ he₂ ↦ by simp [P, W, he₂]) (by simp)]
        simp [P, q, W, mul_comm]
    have htt : (∑ e₁ : Fin d, ∑ e₂ : Fin d, Real.negMulLog (P true true e₁ e₂)) =
        ∑ e₁ : Fin d, ∑ e₂ : Fin d, Real.negMulLog (s e₁ * s e₂ * p ∅) :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
        simp only [P, q, W, ↓reduceIte, Finset.empty_union]; congr 1; ring
    have hsplit : (∑ i : Fin d, ((∑ j : Fin d, Real.negMulLog (s i * s j * p ∅)) +
          Real.negMulLog (s i * p {1}))) =
        (∑ i : Fin d, ∑ j : Fin d, Real.negMulLog (s i * s j * p ∅)) +
          ∑ i : Fin d, Real.negMulLog (s i * p {1}) := Finset.sum_add_distrib
    rw [htt, htf, hft, hff, hsplit]
  have hcomp_diag : alignedSpinMixtureTwo (platypusAssociatedState s) vM p =
      Matrix.diagonal fun e : Fin d × Fin d ↦
        ((∑ x₁ : Bool, ∑ x₂ : Bool, P x₁ x₂ e.1 e.2 : ℝ) : ℂ) := by
    ext ⟨e₁, e₂⟩ ⟨e₁', e₂'⟩
    rw [alignedSpinMixtureTwo_def, spinAlignmentTwo_def, hP0_diag, platypusAssociatedState_def]
    by_cases he : (e₁, e₂) = (e₁', e₂')
    · rcases Prod.mk.inj he with ⟨rfl, rfl⟩
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
        Matrix.diagonal_apply_eq, Complex.real_smul, Fintype.sum_bool, P, q, W, Bool.false_eq_true,
        ↓reduceIte, Finset.empty_union, Finset.union_empty]
      rw [h01]; push_cast; ring
    · rw [Matrix.diagonal_apply_ne _ he]
      by_cases h1 : e₁ = e₁' <;> by_cases h2 : e₂ = e₂'
      · exact absurd (Prod.ext h1 h2) he
      · simp [Matrix.kroneckerMap_apply, h1, h2]
      · simp [Matrix.kroneckerMap_apply, Matrix.diagonal_apply, h1]
      · simp [Matrix.kroneckerMap_apply, Matrix.diagonal_apply, h1]
  have hcomp_ent : (alignedSpinMixtureTwo (platypusAssociatedState s) vM p).vonNeumannEntropy =
      ∑ e₁ : Fin d, ∑ e₂ : Fin d,
        Real.negMulLog (∑ x₁ : Bool, ∑ x₂ : Bool, P x₁ x₂ e₁ e₂) := by
    rw [hcomp_diag, vonNeumannEntropy_diagonal_ofReal, Fintype.sum_prod_type]
  have hsingle_le : ∀ r : Bool → ℝ, (∀ x, 0 ≤ r x) → r false + r true = 1 →
      ((∑ x : Bool, ∑ e : Fin d, Real.negMulLog (r x * W x e)) -
        ∑ e : Fin d, Real.negMulLog (∑ x : Bool, r x * W x e)) / Real.log 2 ≤
        coherentInfo F := by
    intro r hr_nonneg hr_sum
    let σr := r true • platypusLastProj d + r false • embedCastSucc (Matrix.pureStateDensity vM)
    have htr_P0 : (Matrix.pureStateDensity vM).trace = 1 := by
      rw [hP0_diag, Matrix.trace_diagonal, ← Complex.ofReal_sum, hW_sum false, Complex.ofReal_one]
    have hσr_diag : σr = Matrix.diagonal fun a : Fin (d + 1) ↦
        ((Fin.lastCases (r true) (fun e ↦ r false * W false e) a : ℝ) : ℂ) := by
      ext a a'
      simp only [σr, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, hP0_diag]
      cases a using Fin.lastCases <;> cases a' using Fin.lastCases <;>
        simp only [platypusLastProj, embedCastSucc, Matrix.of_apply, Fin.lastCases_last,
          Fin.lastCases_castSucc, Matrix.diagonal_apply, Pi.single_apply, Fin.castSucc_ne_last,
          (Fin.castSucc_ne_last _).symm, Fin.castSucc_inj, ↓reduceIte]
      · ring
      · simp
      · simp
      · rename_i i i'; by_cases hii : i = i' <;> simp [hii]
    have hσr_dens : σr.IsDensityMatrix := by
      rw [hσr_diag, Matrix.isDensityMatrix_iff]
      have hdiag_nn : ∀ a : Fin (d + 1),
          (0 : ℝ) ≤ Fin.lastCases (motive := fun _ ↦ ℝ)
            (r true) (fun e ↦ r false * W false e) a := by
        intro a
        cases a using Fin.lastCases with
        | last => simp only [Fin.lastCases_last]; exact hr_nonneg true
        | cast e =>
            simp only [Fin.lastCases_castSucc]
            exact mul_nonneg (hr_nonneg false) (hW_nonneg false e)
      refine ⟨Matrix.posSemidef_diagonal_iff.mpr fun a ↦ RCLike.ofReal_nonneg.mpr (hdiag_nn a), ?_⟩
      rw [Matrix.trace_diagonal, Fin.sum_univ_castSucc]
      simp only [Fin.lastCases_castSucc, Fin.lastCases_last, ← Complex.ofReal_sum,
        ← Complex.ofReal_add, ← Finset.mul_sum, hW_sum false, mul_one]
      rw [hr_sum, Complex.ofReal_one]
    have heval_r : F.eval σr = Matrix.diagonal fun b : Fin (d + 1) ↦
        ((Fin.lastCases (r false) (fun e ↦ r true * s e) b : ℝ) : ℂ) := by
      rw [eval_add, eval_smul_real, eval_smul_real, platypus_eval_lastProj,
        platypus_eval_embedCastSucc, htr_P0, one_smul]
      ext b b'
      by_cases hbb : b = b'
      · subst hbb; cases b using Fin.lastCases <;>
          simp [platypusLastProj, Fin.castSucc_ne_last, Complex.real_smul]
      · simp [platypusLastProj, hbb]
    have hcomp_r : F.comp σr = Matrix.diagonal fun e : Fin d ↦
        ((∑ x : Bool, r x * W x e : ℝ) : ℂ) := by
      rw [comp_add, comp_smul_real, comp_smul_real, platypus_comp_lastProj,
        platypus_comp_embedCastSucc, hP0_diag, platypusAssociatedState_def]
      ext e e'
      by_cases hee : e = e'
      · subst hee
        simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul,
          Matrix.diagonal_apply_eq, Fintype.sum_bool, W, ↓reduceIte, Complex.ofReal_add,
          Complex.ofReal_mul]
      · simp [hee]
    have hle := le_coherentInfo F hσr_dens
    rw [Matrix.vonNeumannEntropyTwo_def, Matrix.vonNeumannEntropyTwo_def, ← sub_div, heval_r,
      hcomp_r, vonNeumannEntropy_diagonal_ofReal, vonNeumannEntropy_diagonal_ofReal,
      Fin.sum_univ_castSucc] at hle
    simp only [Fin.lastCases_castSucc, Fin.lastCases_last] at hle
    have heval_sum : (∑ x : Bool, ∑ e : Fin d, Real.negMulLog (r x * W x e)) =
        (∑ i : Fin d, Real.negMulLog (r true * s i)) + Real.negMulLog (r false) := by
      rw [Fintype.sum_bool]
      have hff : (∑ e : Fin d, Real.negMulLog (r false * W false e)) =
          Real.negMulLog (r false) := by
        rw [Finset.sum_eq_single i₀ (fun e _ he ↦ by simp [W, he]) (by simp)]
        simp [W]
      rw [hff]
      simp [W]
    rwa [heval_sum]
  let q₁ : Bool → ℝ := fun x₁ ↦ ∑ x₂ : Bool, q (x₁, x₂)
  let q₂ : Bool → ℝ := fun x₂ ↦ ∑ x₁ : Bool, q (x₁, x₂)
  have hq₁_sum : q₁ false + q₁ true = 1 := by
    have h := hq_sum; rw [Fintype.sum_prod_type, Fintype.sum_bool] at h
    linarith [show q₁ true + q₁ false = 1 from h]
  have hq₂_sum : q₂ false + q₂ true = 1 := by
    have h := hq_sum; rw [Fintype.sum_prod_type, Finset.sum_comm, Fintype.sum_bool] at h
    linarith [show q₂ true + q₂ false = 1 from h]
  have hssa1 := shannonEntropy_ssa (α := Bool) (β := Fin d) (γ := Fin d)
    (P := fun t ↦ ∑ x₂ : Bool, P t.1 x₂ t.2.1 t.2.2)
    (fun t ↦ Finset.sum_nonneg fun _ _ ↦ hP_nonneg _ _ _ _)
  have hssa2 := shannonEntropy_ssa (α := Bool × Fin d) (β := Fin d) (γ := Bool)
    (P := fun t ↦ P t.1.1 t.2.2 t.1.2 t.2.1)
    (fun t ↦ hP_nonneg _ _ _ _)
  have hmarg1 : ∀ x₁ e₁, (∑ e₂ : Fin d, ∑ x₂ : Bool, P x₁ x₂ e₁ e₂) = q₁ x₁ * W x₁ e₁ := by
    intro x₁ e₁; rw [Finset.sum_comm]
    simp only [P, ← Finset.mul_sum, hW_sum, mul_one, ← Finset.sum_mul, q₁]
  have hmarg2 : ∀ e₂ x₂, (∑ u : Bool × Fin d, P u.1 x₂ u.2 e₂) = q₂ x₂ * W x₂ e₂ := by
    intro e₂ x₂; rw [Fintype.sum_prod_type]
    have hrew : ∀ x₁ e₁, P x₁ x₂ e₁ e₂ = (q (x₁, x₂) * W x₂ e₂) * W x₁ e₁ :=
      fun x₁ e₁ ↦ by simp only [P]; ring
    simp_rw [hrew, ← Finset.mul_sum, hW_sum, mul_one, ← Finset.sum_mul, q₂]
  have hmarg2_e : ∀ e₂, (∑ u : Bool × Fin d, ∑ x₂ : Bool, P u.1 x₂ u.2 e₂) =
      ∑ x₂ : Bool, q₂ x₂ * W x₂ e₂ := fun e₂ ↦ by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x₂ _ ↦ hmarg2 e₂ x₂
  have hrew_full : (∑ u : Bool × Fin d, ∑ e₂ : Fin d, ∑ x₂ : Bool,
      Real.negMulLog (P u.1 x₂ u.2 e₂)) =
      ∑ x₁ : Bool, ∑ x₂ : Bool, ∑ e₁ : Fin d, ∑ e₂ : Fin d, Real.negMulLog (P x₁ x₂ e₁ e₂) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
    trans (∑ e₁ : Fin d, ∑ x₂ : Bool, ∑ e₂ : Fin d, Real.negMulLog (P x₁ x₂ e₁ e₂))
    · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    · exact Finset.sum_comm
  have hrew_mid : (∑ u : Bool × Fin d, ∑ e₂ : Fin d,
      Real.negMulLog (∑ x₂ : Bool, P u.1 x₂ u.2 e₂)) =
      ∑ x₁ : Bool, ∑ e₁ : Fin d, ∑ e₂ : Fin d,
        Real.negMulLog (∑ x₂ : Bool, P x₁ x₂ e₁ e₂) := Fintype.sum_prod_type _
  have hrew_x2 : (∑ e₂ : Fin d, ∑ x₂ : Bool, Real.negMulLog (q₂ x₂ * W x₂ e₂)) =
      ∑ x₂ : Bool, ∑ e₂ : Fin d, Real.negMulLog (q₂ x₂ * W x₂ e₂) := Finset.sum_comm
  dsimp only at hssa1 hssa2
  simp_rw [hmarg1] at hssa1
  rw [hrew_full, hrew_mid] at hssa2
  simp_rw [hmarg2, hmarg2_e] at hssa2
  rw [hrew_x2] at hssa2
  have hcomb :
      (∑ x₁ : Bool, ∑ x₂ : Bool, ∑ e₁ : Fin d, ∑ e₂ : Fin d, Real.negMulLog (P x₁ x₂ e₁ e₂)) -
        (∑ e₁ : Fin d, ∑ e₂ : Fin d, Real.negMulLog (∑ x₁ : Bool, ∑ x₂ : Bool, P x₁ x₂ e₁ e₂)) ≤
      ((∑ x₁ : Bool, ∑ e₁ : Fin d, Real.negMulLog (q₁ x₁ * W x₁ e₁)) -
        ∑ e₁ : Fin d, Real.negMulLog (∑ x₁ : Bool, q₁ x₁ * W x₁ e₁)) +
      ((∑ x₂ : Bool, ∑ e₂ : Fin d, Real.negMulLog (q₂ x₂ * W x₂ e₂)) -
        ∑ e₂ : Fin d, Real.negMulLog (∑ x₂ : Bool, q₂ x₂ * W x₂ e₂)) := by linarith
  have hdiv := div_le_div_of_nonneg_right hcomb
    (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
  rw [add_div] at hdiv
  have h1 := hsingle_le q₁ (fun x₁ ↦ Finset.sum_nonneg fun _ _ ↦ hq_nonneg _) hq₁_sum
  have h2 := hsingle_le q₂ (fun x₂ ↦ Finset.sum_nonneg fun _ _ ↦ hq_nonneg _) hq₂_sum
  rw [Matrix.vonNeumannEntropyTwo_def, Matrix.vonNeumannEntropyTwo_def, heval_ent, hcomp_ent,
    ← sub_div]
  linarith

/-- Complete Leditzky et al. Sec. V reduction (`main.tex:80-85, 803-807`): if the 2-letter spin
alignment entropy inequality holds for `platypusAssociatedState s` and basis vector
`EuclideanSpace.single i₀ 1`, then the coherent information of `platypusChannel s hs` is
2-letter subadditive (`I^{(coh)}(M_s^{⊗ 2}) ≤ 2 I^{(coh)}(M_s)`). -/
theorem platypus_coherentInfo_tensorTwo_le_of_spinAlignment {d : ℕ}
    (s : Fin d → ℝ) (hs : IsPlatypusWeight s) (i₀ : Fin d)
    (halign : ∀ (ψ₁ ψ₂ : Matrix (Fin d) (Fin d) ℂ)
        (ψ₁₂ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (p : Finset (Fin 2) → ℝ),
        IsPureState ψ₁ → IsPureState ψ₂ → IsPureState ψ₁₂ →
        (∀ J : Finset (Fin 2), 0 ≤ p J) → (∑ J : Finset (Fin 2), p J = 1) →
        (alignedSpinMixtureTwo (platypusAssociatedState s)
          (EuclideanSpace.single i₀ 1) p).vonNeumannEntropyTwo ≤
          (spinAlignmentTwo (platypusAssociatedState s) ψ₁ ψ₂ ψ₁₂ p).vonNeumannEntropyTwo) :
    coherentInfo (platypusChannel s hs).tensorTwo ≤ 2 * coherentInfo (platypusChannel s hs) := by
  let F := platypusChannel s hs
  let M := platypusAssociatedState s
  let vM : EuclideanSpace ℂ (Fin d) := EuclideanSpace.single i₀ 1
  have hM_psd : M.PosSemidef := posSemidef_platypusAssociatedState hs
  have hpure_psd : ∀ {ι : Type} [Fintype ι] {ψ : Matrix ι ι ℂ}, IsPureState ψ → ψ.PosSemidef := by
    intro ι _ ψ hψ
    obtain ⟨u, _, hu⟩ := isPureState_iff.mp hψ
    rw [hu]
    exact Matrix.pureStateDensity_posSemidef u
  refine coherentInfo_le F.tensorTwo fun ρ hρ ↦ ?_
  obtain ⟨ρ_bar, hρ_bar, hpinch, hcoh_ge⟩ := exists_sectorPinched_coherent_ge s hs hρ
  let p : Finset (Fin 2) → ℝ := platypusSectorWeight ρ_bar
  have hp_nonneg : ∀ J : Finset (Fin 2), 0 ≤ p J := fun J ↦ by
    dsimp [p, platypusSectorWeight]
    split_ifs
    · exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        psd_re_diag_nonneg hρ_bar.posSemidef _
    · exact Finset.sum_nonneg fun _ _ ↦ psd_re_diag_nonneg hρ_bar.posSemidef _
    · exact Finset.sum_nonneg fun _ _ ↦ psd_re_diag_nonneg hρ_bar.posSemidef _
    · exact psd_re_diag_nonneg hρ_bar.posSemidef _
  have h0e : (0 : Fin 2) ∉ (∅ : Finset (Fin 2)) := by decide
  have h1e : (1 : Fin 2) ∉ (∅ : Finset (Fin 2)) := by decide
  have h0_0 : (0 : Fin 2) ∈ ({0} : Finset (Fin 2)) := by decide
  have h1_0 : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by decide
  have h0_1 : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
  have h1_1 : (1 : Fin 2) ∈ ({1} : Finset (Fin 2)) := by decide
  have h0_01 : (0 : Fin 2) ∈ ({0, 1} : Finset (Fin 2)) := by decide
  have h1_01 : (1 : Fin 2) ∈ ({0, 1} : Finset (Fin 2)) := by decide
  have hp0 : p ∅ = RCLike.re (ρ_bar (Fin.last d, Fin.last d) (Fin.last d, Fin.last d)) := by
    simp only [p, platypusSectorWeight, h0e, h1e, ↓reduceIte]
  have hp1 : p {0} = ∑ i : Fin d, RCLike.re (ρ_bar (Fin.castSucc i, Fin.last d)
      (Fin.castSucc i, Fin.last d)) := by
    simp only [p, platypusSectorWeight, h0_0, h1_0, ↓reduceIte]
  have hp2 : p {1} = ∑ j : Fin d, RCLike.re (ρ_bar (Fin.last d, Fin.castSucc j)
      (Fin.last d, Fin.castSucc j)) := by
    simp only [p, platypusSectorWeight, h0_1, h1_1, ↓reduceIte]
  have hp12 : p {0, 1} = ∑ i : Fin d, ∑ j : Fin d,
      RCLike.re (ρ_bar (Fin.castSucc i, Fin.castSucc j)
        (Fin.castSucc i, Fin.castSucc j)) := by
    simp only [p, platypusSectorWeight, h0_01, h1_01, ↓reduceIte]
  have hp_sum : ∑ J : Finset (Fin 2), p J = 1 := by
    have huniv : (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} := by decide
    rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    have htr := hρ_bar.re_trace
    rw [Matrix.trace, Fintype.sum_prod_type, map_sum] at htr
    simp_rw [map_sum, Fin.sum_univ_castSucc] at htr
    simp only [Matrix.diag] at htr
    rw [Finset.sum_add_distrib] at htr
    rw [hp0, hp1, hp2, hp12]; linarith
  let B₁ := ρ_bar.submatrix (fun i : Fin d ↦ (Fin.castSucc i, Fin.last d))
    (fun i : Fin d ↦ (Fin.castSucc i, Fin.last d))
  let B₂ := ρ_bar.submatrix (fun j : Fin d ↦ (Fin.last d, Fin.castSucc j))
    (fun j : Fin d ↦ (Fin.last d, Fin.castSucc j))
  let B₁₂ := ρ_bar.submatrix (fun q : Fin d × Fin d ↦ (Fin.castSucc q.1, Fin.castSucc q.2))
    (fun q : Fin d × Fin d ↦ (Fin.castSucc q.1, Fin.castSucc q.2))
  have hB₁_psd : B₁.PosSemidef := hρ_bar.posSemidef.submatrix _
  have hB₂_psd : B₂.PosSemidef := hρ_bar.posSemidef.submatrix _
  have hB₁₂_psd : B₁₂.PosSemidef := hρ_bar.posSemidef.submatrix _
  have : Nonempty (Fin d) := ⟨i₀⟩
  obtain ⟨μ₁, ψ₁, hμ₁_nn, hμ₁_sum, hψ₁_pure, hB₁_eq⟩ :=
    exists_pureState_convex_decomp hB₁_psd (w := p {0}) (by
      rw [hp1]; simp only [B₁, Matrix.trace, Matrix.diag, Matrix.submatrix_apply, map_sum])
  obtain ⟨μ₂, ψ₂, hμ₂_nn, hμ₂_sum, hψ₂_pure, hB₂_eq⟩ :=
    exists_pureState_convex_decomp hB₂_psd (w := p {1}) (by
      rw [hp2]; simp only [B₂, Matrix.trace, Matrix.diag, Matrix.submatrix_apply, map_sum])
  obtain ⟨μ₁₂, ψ₁₂, hμ₁₂_nn, hμ₁₂_sum, hψ₁₂_pure, hB₁₂_eq⟩ :=
    exists_pureState_convex_decomp hB₁₂_psd (w := p {0, 1}) (by
      rw [hp12]; simp only [B₁₂, Matrix.trace, Matrix.diag, Matrix.submatrix_apply, map_sum]
      exact Fintype.sum_prod_type _)
  have hsum_kron : ∀ (S : Finset (Fin d)) (f : Fin d → Matrix (Fin d) (Fin d) ℂ)
      (B : Matrix (Fin d) (Fin d) ℂ), (∑ k ∈ S, f k) ⊗ₖ B = ∑ k ∈ S, (f k ⊗ₖ B) := by
    intro S f B; induction S using Finset.induction_on with
    | empty => ext; simp
    | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.add_kronecker, ih]
  have hkron_sum : ∀ (S : Finset (Fin d)) (A : Matrix (Fin d) (Fin d) ℂ)
      (f : Fin d → Matrix (Fin d) (Fin d) ℂ), A ⊗ₖ (∑ k ∈ S, f k) = ∑ k ∈ S, (A ⊗ₖ f k) := by
    intro S A f; induction S using Finset.induction_on with
    | empty => ext; simp
    | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.kronecker_add, ih]
  let κ := Fin d × Fin d × (Fin d × Fin d)
  let μ : κ → ℝ := fun k ↦ μ₁ k.1 * μ₂ k.2.1 * μ₁₂ k.2.2
  have hμ_nn : ∀ k : κ, 0 ≤ μ k := fun k ↦
    mul_nonneg (mul_nonneg (hμ₁_nn k.1) (hμ₂_nn k.2.1)) (hμ₁₂_nn k.2.2)
  have hμ_sum : ∑ k : κ, μ k = 1 := by
    have hinner : ∀ k₁ : Fin d, (∑ p : Fin d × (Fin d × Fin d), μ₁ k₁ * μ₂ p.1 * μ₁₂ p.2) =
        μ₁ k₁ := fun k₁ ↦ by
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, hμ₁₂_sum, mul_one]
      rw [← Finset.mul_sum, hμ₂_sum, mul_one]
    dsimp only [κ, μ]
    rw [Fintype.sum_prod_type]
    simp_rw [hinner, hμ₁_sum]
  have hcomp_conv : F.tensorTwo.comp ρ_bar =
      ∑ k : κ, μ k • spinAlignmentTwo M (ψ₁ k.1) (ψ₂ k.2.1) (ψ₁₂ k.2.2) p := by
    rw [platypus_comp_pinched_eq s hs hρ_bar.posSemidef hpinch]
    simp only [spinAlignmentTwo_def, smul_add, Finset.sum_add_distrib]
    have h0 : p ∅ • (M ⊗ₖ M) = ∑ k : κ, μ k • p ∅ • (M ⊗ₖ M) := by
      rw [← Finset.sum_smul, hμ_sum, one_smul]
    have h1 : B₁ ⊗ₖ M = ∑ k : κ, μ k • p {0} • (ψ₁ k.1 ⊗ₖ M) := by
      calc B₁ ⊗ₖ M = (∑ k₁ : Fin d, (p {0} * μ₁ k₁) • ψ₁ k₁) ⊗ₖ M := by rw [hB₁_eq]
        _ = ∑ k₁ : Fin d, ((p {0} * μ₁ k₁) • ψ₁ k₁) ⊗ₖ M := hsum_kron _ _ _
        _ = ∑ k₁ : Fin d, ∑ k₂ : Fin d, ∑ k₁₂ : Fin d × Fin d,
              (μ₁ k₁ * μ₂ k₂ * μ₁₂ k₁₂ * p {0}) • (ψ₁ k₁ ⊗ₖ M) := by
            refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
            rw [Matrix.smul_kronecker]
            simp_rw [← Finset.sum_smul]
            congr 1
            calc p {0} * μ₁ k₁
                = (μ₁ k₁ * p {0}) *
                    (∑ k₂ : Fin d, μ₂ k₂ * ∑ k₁₂ : Fin d × Fin d, μ₁₂ k₁₂) := by
                  simp_rw [hμ₁₂_sum, mul_one, hμ₂_sum, mul_one]; ring
              _ = ∑ k₂ : Fin d, ∑ k₁₂ : Fin d × Fin d, μ₁ k₁ * μ₂ k₂ * μ₁₂ k₁₂ * p {0} := by
                  simp_rw [Finset.mul_sum]
                  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = ∑ k : κ, μ k • p {0} • (ψ₁ k.1 ⊗ₖ M) := by
            dsimp only [κ]
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
            rw [Fintype.sum_prod_type]
            exact Finset.sum_congr rfl fun k₂ _ ↦ Finset.sum_congr rfl fun k₁₂ _ ↦ by
              simp only [μ, smul_smul]
    have h2 : M ⊗ₖ B₂ = ∑ k : κ, μ k • p {1} • (M ⊗ₖ ψ₂ k.2.1) := by
      calc M ⊗ₖ B₂ = M ⊗ₖ (∑ k₂ : Fin d, (p {1} * μ₂ k₂) • ψ₂ k₂) := by rw [hB₂_eq]
        _ = ∑ k₂ : Fin d, M ⊗ₖ ((p {1} * μ₂ k₂) • ψ₂ k₂) := hkron_sum _ _ _
        _ = ∑ k₂ : Fin d, ∑ k₁ : Fin d, ∑ k₁₂ : Fin d × Fin d,
              (μ₁ k₁ * μ₂ k₂ * μ₁₂ k₁₂ * p {1}) • (M ⊗ₖ ψ₂ k₂) := by
            refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
            rw [Matrix.kronecker_smul]
            simp_rw [← Finset.sum_smul]
            congr 1
            calc p {1} * μ₂ k₂
                = (μ₂ k₂ * p {1}) *
                    (∑ k₁ : Fin d, μ₁ k₁ * ∑ k₁₂ : Fin d × Fin d, μ₁₂ k₁₂) := by
                  simp_rw [hμ₁₂_sum, mul_one, hμ₁_sum, mul_one]; ring
              _ = ∑ k₁ : Fin d, ∑ k₁₂ : Fin d × Fin d, μ₁ k₁ * μ₂ k₂ * μ₁₂ k₁₂ * p {1} := by
                  simp_rw [Finset.mul_sum]
                  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = ∑ k₁ : Fin d, ∑ k₂ : Fin d, ∑ k₁₂ : Fin d × Fin d,
              (μ₁ k₁ * μ₂ k₂ * μ₁₂ k₁₂ * p {1}) • (M ⊗ₖ ψ₂ k₂) := Finset.sum_comm
        _ = ∑ k : κ, μ k • p {1} • (M ⊗ₖ ψ₂ k.2.1) := by
            dsimp only [κ]
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
            rw [Fintype.sum_prod_type]
            exact Finset.sum_congr rfl fun k₂ _ ↦ Finset.sum_congr rfl fun k₁₂ _ ↦ by
              simp only [μ, smul_smul]
    have h12 : B₁₂ = ∑ k : κ, μ k • p {0, 1} • ψ₁₂ k.2.2 := by
      calc B₁₂ = ∑ k₁₂ : Fin d × Fin d, (p {0, 1} * μ₁₂ k₁₂) • ψ₁₂ k₁₂ := hB₁₂_eq
        _ = ∑ k₁₂ : Fin d × Fin d, ∑ k₁ : Fin d, ∑ k₂ : Fin d,
              (μ₁ k₁ * μ₂ k₂ * μ₁₂ k₁₂ * p {0, 1}) • ψ₁₂ k₁₂ := by
            refine Finset.sum_congr rfl fun k₁₂ _ ↦ ?_
            simp_rw [← Finset.sum_smul]
            congr 1
            calc p {0, 1} * μ₁₂ k₁₂
                = (∑ k₁ : Fin d, μ₁ k₁ * ∑ k₂ : Fin d, μ₂ k₂) * (μ₁₂ k₁₂ * p {0, 1}) := by
                  simp_rw [hμ₂_sum, mul_one, hμ₁_sum, one_mul]; ring
              _ = ∑ k₁ : Fin d, ∑ k₂ : Fin d, μ₁ k₁ * μ₂ k₂ * μ₁₂ k₁₂ * p {0, 1} := by
                  rw [Finset.sum_mul]
                  refine Finset.sum_congr rfl fun _ _ ↦ ?_
                  rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
                  exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = ∑ k₁ : Fin d, ∑ k₂ : Fin d, ∑ k₁₂ : Fin d × Fin d,
              (μ₁ k₁ * μ₂ k₂ * μ₁₂ k₁₂ * p {0, 1}) • ψ₁₂ k₁₂ := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ k : κ, μ k • p {0, 1} • ψ₁₂ k.2.2 := by
            dsimp only [κ]
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
            rw [Fintype.sum_prod_type]
            exact Finset.sum_congr rfl fun k₂ _ ↦ Finset.sum_congr rfl fun k₁₂ _ ↦ by
              simp only [μ, smul_smul]
    change p ∅ • (M ⊗ₖ M) + B₁ ⊗ₖ M + M ⊗ₖ B₂ + B₁₂ = _
    conv_lhs => rw [h0, h1, h2, h12]
  have hspin_psd : ∀ k : κ, (spinAlignmentTwo M (ψ₁ k.1) (ψ₂ k.2.1) (ψ₁₂ k.2.2) p).PosSemidef :=
    fun k ↦ by
      rw [spinAlignmentTwo_def]
      exact ((((posSemidef_kronecker hM_psd hM_psd).smul (hp_nonneg ∅)).add
        ((posSemidef_kronecker (hpure_psd (hψ₁_pure k.1)) hM_psd).smul (hp_nonneg {0}))).add
        ((posSemidef_kronecker hM_psd (hpure_psd (hψ₂_pure k.2.1))).smul (hp_nonneg {1}))).add
        ((hpure_psd (hψ₁₂_pure k.2.2)).smul (hp_nonneg {0, 1}))
  have hcomp_ge : (alignedSpinMixtureTwo M vM p).vonNeumannEntropyTwo ≤
      (F.tensorTwo.comp ρ_bar).vonNeumannEntropyTwo := by
    rw [hcomp_conv]
    refine le_trans ?_ (sum_mul_vonNeumannEntropyTwo_le Finset.univ
      (fun k _ ↦ hμ_nn k) hμ_sum (fun k _ ↦ hspin_psd k))
    calc (alignedSpinMixtureTwo M vM p).vonNeumannEntropyTwo
        = ∑ k : κ, μ k * (alignedSpinMixtureTwo M vM p).vonNeumannEntropyTwo := by
          rw [← Finset.sum_mul, hμ_sum, one_mul]
      _ ≤ ∑ k : κ, μ k *
            (spinAlignmentTwo M (ψ₁ k.1) (ψ₂ k.2.1) (ψ₁₂ k.2.2) p).vonNeumannEntropyTwo :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
            (halign _ _ _ p (hψ₁_pure k.1) (hψ₂_pure k.2.1) (hψ₁₂_pure k.2.2) hp_nonneg hp_sum)
            (hμ_nn k)
  have heval_eq : F.tensorTwo.eval ρ_bar =
      p ∅ • (F.eval (platypusLastProj d) ⊗ₖ F.eval (platypusLastProj d)) +
        p {0} • (platypusLastProj d ⊗ₖ F.eval (platypusLastProj d)) +
        p {1} • (F.eval (platypusLastProj d) ⊗ₖ platypusLastProj d) +
        p {0, 1} • (platypusLastProj d ⊗ₖ platypusLastProj d) :=
    platypus_eval_pinched_eq s hs hρ_bar.posSemidef hpinch
  have hssa := platypus_classical_ssa_bound s hs i₀ hp_nonneg hp_sum
  change (F.tensorTwo.eval ρ).vonNeumannEntropyTwo - (F.tensorTwo.comp ρ).vonNeumannEntropyTwo ≤
    2 * coherentInfo F
  rw [heval_eq] at hcoh_ge
  linarith

end PlatypusReduction

end Papers.arxiv_2410_18254
