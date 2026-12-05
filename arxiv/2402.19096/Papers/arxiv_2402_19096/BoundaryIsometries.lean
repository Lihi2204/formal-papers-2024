module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathon Riddell, Curt von Keyserlingk,
   Tomaž Prosen, Bruno Bertini, "Structural Stability Hypothesis of Dual Unitary Quantum Chaos",
   arXiv:2402.19096 (v2), https://arxiv.org/abs/2402.19096, DOI:
   https://doi.org/10.1103/PhysRevResearch.6.033226. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_19096.FoldedBoundary
public import TauCeti.LinearAlgebra.Matrix.Trace.Partial

import Mathlib.Tactic.FinCases

/-!
# Boundary Non-Integrability Conditions and Channel Isometries

Formalizes the left and right boundary non-integrability conditions (`eq:leftcondition`,
`eq:rightcondition`), the channel actions and Pythagorean contraction bounds for the boundary
operators `m_0` (`leftBoundaryMat`), `m_n` (`rightBoundaryMat`), `b_\tau` (`cornerBoundaryMat`),
and folded two-qubit gates `foldedTwoQubitGate`, and their isometric characterizations in
`arXiv:2402.19096v2` under standard Lean axioms.

## Main declarations
- `SatisfiesLeftCondition`, `SatisfiesRightCondition`: left/right non-integrability conditions
  (`eq:leftcondition`, `eq:rightcondition`), plus `swapMat` conjugation equivalence and
  unitary invariance (`unitary_mul_ct`, `unitary_ct_mul`).
- `normSq`, `IsContraction`, `IsIsometry`, `dotProduct_mulVec_star`: Hilbert-Schmidt inner
  product and contraction helpers.
- `leftBoundaryMat_pythagoras`, `rightBoundaryMat_pythagoras`, `cornerBoundaryMat_pythagoras`,
  `leftBoundaryMat_norm_eq_implies`, `rightBoundaryMat_norm_eq_implies`,
  `cornerBoundaryMat_norm_eq_circVec_opToState`: Pythagorean identities and isometric
  characterizations of `m_0`, `m_n`, and `b_\tau`.

## Source correspondence
- `arxiv_2.tex` (`arXiv:2402.19096v2`), Sec. 5
  (`sec:discussion`, Eqs. `eq:leftcondition`, `eq:rightcondition`) and
  Appendix B (`app:proofBtau`).
-/

public section

namespace Papers.arxiv_2402_19096

open Matrix Complex
open scoped Kronecker

private abbrev M2 := Matrix (Fin 2) (Fin 2) ℂ
private abbrev M4 := Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ

/-! ### 1. Left and Right Non-Integrability Conditions (`eq:leftcondition`, `eq:rightcondition`) -/

/-- Left non-integrability / soliton condition `eq:leftcondition` (line 1446): `U` maps a
non-scalar right-supported operator `1 \otimes a` (`a \neq c I`) to `1 \otimes a'`. -/
def SatisfiesLeftCondition (U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : Prop :=
  ∃ a a' : Matrix (Fin 2) (Fin 2) ℂ,
    (∀ c : ℂ, a ≠ c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∧
    U * ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ a) * Uᴴ = (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ a'

theorem satisfiesLeftCondition_def (U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    SatisfiesLeftCondition U = (∃ a a' : Matrix (Fin 2) (Fin 2) ℂ,
      (∀ c : ℂ, a ≠ c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∧
      U * ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ a) * Uᴴ =
        (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ a') := by rfl

@[simp]
theorem satisfiesLeftCondition_iff {U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} :
    SatisfiesLeftCondition U ↔ ∃ a a' : Matrix (Fin 2) (Fin 2) ℂ,
      (∀ c : ℂ, a ≠ c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∧
      U * ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ a) * Uᴴ =
        (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ a' := Iff.rfl

/-- Right non-integrability / soliton condition `eq:rightcondition` (line 1447): `U` maps a
non-scalar left-supported operator `b \otimes 1` (`b \neq c I`) to `b' \otimes 1`. -/
def SatisfiesRightCondition (U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : Prop :=
  ∃ b b' : Matrix (Fin 2) (Fin 2) ℂ,
    (∀ c : ℂ, b ≠ c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∧
    U * (b ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * Uᴴ = b' ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)

theorem satisfiesRightCondition_def (U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    SatisfiesRightCondition U = (∃ b b' : Matrix (Fin 2) (Fin 2) ℂ,
      (∀ c : ℂ, b ≠ c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∧
      U * (b ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * Uᴴ =
        b' ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by rfl

@[simp]
theorem satisfiesRightCondition_iff {U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} :
    SatisfiesRightCondition U ↔ ∃ b b' : Matrix (Fin 2) (Fin 2) ℂ,
      (∀ c : ℂ, b ≠ c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∧
      U * (b ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * Uᴴ =
        b' ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) := Iff.rfl

private lemma conjTranspose_kronecker' {m n : Type*} (A : Matrix m m ℂ) (B : Matrix n n ℂ) :
    (A ⊗ₖ B)ᴴ = Aᴴ ⊗ₖ Bᴴ := by ext ⟨_, _⟩ ⟨_, _⟩; simp

lemma unitary_mul_ct {ι : Type*} [Fintype ι] [DecidableEq ι] {U : Matrix ι ι ℂ}
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU

lemma unitary_ct_mul {ι : Type*} [Fintype ι] [DecidableEq ι] {U : Matrix ι ι ℂ}
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU

/-- Two-qubit SWAP matrix swapping the tensor factors of `Fin 2 × Fin 2`. -/
def swapMat : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun p q ↦ if (p.2, p.1) = q then 1 else 0

lemma swapMat_def :
    swapMat = Matrix.of fun p q ↦ if (p.2, p.1) = q then 1 else 0 := by rfl

@[simp]
lemma swapMat_apply (p q : Fin 2 × Fin 2) :
    swapMat p q = if (p.2, p.1) = q then 1 else 0 := by rfl

lemma swapMat_conjTranspose : swapMatᴴ = swapMat := by
  ext ⟨a, b⟩ ⟨c, d⟩; fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp [swapMat]

lemma swapMat_mul_self : swapMat * swapMat = 1 := by
  ext ⟨a, b⟩ ⟨c, d⟩; fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [swapMat, Matrix.mul_apply, Fintype.sum_prod_type]

lemma swapMat_mul_mul_swapMat_apply (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (a b c d : Fin 2) : (swapMat * M * swapMat) (a, b) (c, d) = M (b, a) (d, c) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [swapMat, Matrix.mul_apply, Fintype.sum_prod_type]

lemma swapMat_conj_kronecker (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    swapMat * (A ⊗ₖ B) * swapMat = B ⊗ₖ A := by
  ext ⟨a, b⟩ ⟨c, d⟩; simp [swapMat_mul_mul_swapMat_apply, mul_comm]

lemma swapMat_conj_mem_unitaryGroup {U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ) :
    swapMat * U * swapMat ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ := by
  have hS : swapMat ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]; change swapMat * swapMatᴴ = 1
    rw [swapMat_conjTranspose, swapMat_mul_self]
  exact Submonoid.mul_mem _ (Submonoid.mul_mem _ hS hU) hS

lemma satisfiesRightCondition_iff_left_swap (U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    SatisfiesRightCondition U ↔ SatisfiesLeftCondition (swapMat * U * swapMat) := by
  have hS (M : M4) : (swapMat * U * swapMat) * M * (swapMat * U * swapMat)ᴴ =
      swapMat * (U * (swapMat * M * swapMat) * Uᴴ) * swapMat := by
    simp only [Matrix.conjTranspose_mul, swapMat_conjTranspose, Matrix.mul_assoc]
  constructor <;> rintro ⟨b, b', hb, hEq⟩ <;> refine ⟨b, b', hb, ?_⟩
  · rw [hS, swapMat_conj_kronecker, hEq, swapMat_conj_kronecker]
  · rw [← swapMat_conj_kronecker 1 b', ← hEq, hS, swapMat_conj_kronecker]
    simp only [← Matrix.mul_assoc, swapMat_mul_self, Matrix.one_mul]
    simp only [Matrix.mul_assoc, swapMat_mul_self, Matrix.mul_one]

private lemma unitary_conj_eq_smul_one_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U A : Matrix ι ι ℂ} (h1 : U * Uᴴ = 1) (h2 : Uᴴ * U = 1) (c : ℂ) :
    U * A * Uᴴ = c • (1 : Matrix ι ι ℂ) ↔ A = c • (1 : Matrix ι ι ℂ) := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, h1]⟩
  have h' := congrArg (fun M ↦ Uᴴ * M * U) h
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, h2, Matrix.mul_assoc] at h'
  simpa only [← Matrix.mul_assoc, h2, Matrix.one_mul] using h'

theorem satisfiesLeftCondition_conjTranspose_iff
    {U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ) :
    SatisfiesLeftCondition Uᴴ ↔ SatisfiesLeftCondition U := by
  have step : ∀ {W : M4},
      W ∈ Matrix.unitaryGroup _ ℂ → SatisfiesLeftCondition W → SatisfiesLeftCondition Wᴴ := by
    rintro W hW ⟨a, a', ha, hEq⟩
    have hW1 := unitary_mul_ct hW; have hW2 := unitary_ct_mul hW
    have hconj : Wᴴ * ((1 : M2) ⊗ₖ a') * (Wᴴ)ᴴ = 1 ⊗ₖ a := by
      rw [Matrix.conjTranspose_conjTranspose, ← hEq]; simp only [Matrix.mul_assoc]
      simp only [← Matrix.mul_assoc Wᴴ W, hW2, Matrix.one_mul, Matrix.mul_one]
    refine ⟨a', a, fun c hc ↦ ha c ?_, hconj⟩
    have hW' := unitary_conj_eq_smul_one_iff (U := Wᴴ) (A := (1 : M2) ⊗ₖ a')
      (by simpa using hW2) (by simpa using hW1) c
    have h1a : (1 : M2) ⊗ₖ a = 1 ⊗ₖ (c • 1) := by
      rw [← hconj, hW'.mpr (by rw [hc, Matrix.kronecker_smul, Matrix.one_kronecker_one]),
        Matrix.kronecker_smul, Matrix.one_kronecker_one]
    have hpt := congrArg Matrix.partialTraceLeft h1a
    simp only [Matrix.partialTraceLeft_kronecker, Matrix.trace_one, Fintype.card_fin,
      Nat.cast_ofNat] at hpt
    exact smul_right_injective M2 (by norm_num : (2 : ℂ) ≠ 0) hpt
  exact ⟨fun h ↦ by simpa using step (by simpa [star_eq_conjTranspose] using Unitary.star_mem hU) h,
    step hU⟩

theorem satisfiesRightCondition_conjTranspose_iff
    {U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ) :
    SatisfiesRightCondition Uᴴ ↔ SatisfiesRightCondition U := by
  rw [satisfiesRightCondition_iff_left_swap, satisfiesRightCondition_iff_left_swap,
    show swapMat * Uᴴ * swapMat = (swapMat * U * swapMat)ᴴ by
      simp [Matrix.conjTranspose_mul, swapMat_conjTranspose, Matrix.mul_assoc]]
  exact satisfiesLeftCondition_conjTranspose_iff (swapMat_conj_mem_unitaryGroup hU)

theorem satisfiesLeftCondition_mul_kronecker_iff
    {U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} {u v : Matrix (Fin 2) (Fin 2) ℂ}
    (hu : u ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hv : v ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    SatisfiesLeftCondition (U * (u ⊗ₖ v)) ↔ SatisfiesLeftCondition U := by
  have hu1 := unitary_mul_ct hu; have hv1 := unitary_mul_ct hv; have hv2 := unitary_ct_mul hv
  have hconj (a : M2) : (U * (u ⊗ₖ v)) * ((1 : M2) ⊗ₖ a) * (U * (u ⊗ₖ v))ᴴ =
      U * (1 ⊗ₖ (v * a * vᴴ)) * Uᴴ := by
    calc (U * (u ⊗ₖ v)) * ((1 : M2) ⊗ₖ a) * (U * (u ⊗ₖ v))ᴴ
        = U * (((u ⊗ₖ v) * ((1 : M2) ⊗ₖ a)) * (uᴴ ⊗ₖ vᴴ)) * Uᴴ := by
          rw [Matrix.conjTranspose_mul, conjTranspose_kronecker']; simp only [Matrix.mul_assoc]
      _ = U * (1 ⊗ₖ (v * a * vᴴ)) * Uᴴ := by
          rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hu1,
            Matrix.mul_assoc]
  constructor <;> rintro ⟨a, a', ha, hEq⟩
  · exact ⟨v * a * vᴴ, a', fun c hc ↦ ha c ((unitary_conj_eq_smul_one_iff hv1 hv2 c).mp hc),
      by rwa [hconj] at hEq⟩
  · refine ⟨vᴴ * a * v, a', fun c hc ↦ ha c ((unitary_conj_eq_smul_one_iff
        (U := vᴴ) (by simpa using hv2) (by simpa using hv1) c).mp (by simpa using hc)), ?_⟩
    rw [hconj, show v * (vᴴ * a * v) * vᴴ = (v * vᴴ) * a * (v * vᴴ) by
      simp only [Matrix.mul_assoc], hv1, Matrix.one_mul, Matrix.mul_one, hEq]

theorem satisfiesRightCondition_mul_kronecker_iff
    {U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} {u v : Matrix (Fin 2) (Fin 2) ℂ}
    (hu : u ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hv : v ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    SatisfiesRightCondition (U * (u ⊗ₖ v)) ↔ SatisfiesRightCondition U := by
  have hS : swapMat * (U * (u ⊗ₖ v)) * swapMat = (swapMat * U * swapMat) * (v ⊗ₖ u) := by
    simp only [Matrix.mul_assoc, ← swapMat_conj_kronecker u v]
    rw [← Matrix.mul_assoc swapMat swapMat, swapMat_mul_self, Matrix.one_mul]
  rw [satisfiesRightCondition_iff_left_swap, satisfiesRightCondition_iff_left_swap, hS]
  exact satisfiesLeftCondition_mul_kronecker_iff hv hu

/-! ### 2. L2 Contractions, Channel Actions, and Isometric Characterizations -/

/-- Squared Euclidean norm `(star v ⬝ᵥ v).re` of a finite complex vector `v`. -/
abbrev normSq {ι : Type*} [Fintype ι] (v : ι → ℂ) : ℝ := (star v ⬝ᵥ v).re

lemma normSq_def {ι : Type*} [Fintype ι] (v : ι → ℂ) : normSq v = (star v ⬝ᵥ v).re := by rfl

/-- Predicate asserting that `M` is an `ℓ²` contraction: `normSq (M *ᵥ x) ≤ normSq x`. -/
abbrev IsContraction {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) : Prop :=
  ∀ x, normSq (M *ᵥ x) ≤ normSq x

/-- Predicate asserting that `M` is an `ℓ²` isometry: `normSq (M *ᵥ x) = normSq x`. -/
abbrev IsIsometry {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) : Prop :=
  ∀ x, normSq (M *ᵥ x) = normSq x

private lemma dotProduct_star_self_eq_ofReal {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    star v ⬝ᵥ v = ((∑ i : ι, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
  simp [dotProduct, Complex.conj_mul']

lemma dotProduct_star_self_re {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    normSq v = ∑ i : ι, ‖v i‖ ^ 2 := by
  rw [normSq, dotProduct_star_self_eq_ofReal, Complex.ofReal_re]

lemma dotProduct_star_self_nonneg {ι : Type*} [Fintype ι] (v : ι → ℂ) : 0 ≤ normSq v := by
  rw [dotProduct_star_self_re]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

lemma dotProduct_star_self_re_eq_zero_iff {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    normSq v = 0 ↔ v = 0 := by
  rw [dotProduct_star_self_re, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp [funext_iff]

lemma normSq_smul {ι : Type*} [Fintype ι] (c : ℂ) (v : ι → ℂ) :
    normSq (c • v) = ‖c‖ ^ 2 * normSq v := by
  simp only [dotProduct_star_self_re, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow,
    ← Finset.mul_sum]

private lemma dotProduct_star_mulVec {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix ι κ ℂ) (v : κ → ℂ) (w : ι → ℂ) : star (M *ᵥ v) ⬝ᵥ w = star v ⬝ᵥ (Mᴴ *ᵥ w) := by
  simp only [dotProduct, Pi.star_apply, Matrix.mulVec, Matrix.conjTranspose_apply,
    star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

lemma dotProduct_mulVec_star {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix ι κ ℂ) (u : ι → ℂ) (v : κ → ℂ) : star u ⬝ᵥ (M *ᵥ v) = star (Mᴴ *ᵥ u) ⬝ᵥ v := by
  simpa only [Matrix.conjTranspose_conjTranspose] using (dotProduct_star_mulVec Mᴴ u v).symm

lemma dotProduct_star_prod_mul {α β : Type*} [Fintype α] [Fintype β] (f : α → ℂ)
    (g : β → ℂ) : star (fun p : α × β ↦ f p.1 * g p.2) ⬝ᵥ (fun p ↦ f p.1 * g p.2) =
      (star f ⬝ᵥ f) * (star g ⬝ᵥ g) := by
  simp only [dotProduct, Pi.star_apply, star_mul, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma unitary_mulVec_dotProduct {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M ∈ Matrix.unitaryGroup ι ℂ) (v : ι → ℂ) :
    star (M *ᵥ v) ⬝ᵥ (M *ᵥ v) = star v ⬝ᵥ v := by
  rw [dotProduct_star_mulVec, Matrix.mulVec_mulVec, unitary_ct_mul hM, Matrix.one_mulVec]

lemma normSq_unitary {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℂ}
    (hM : M ∈ Matrix.unitaryGroup ι ℂ) (v : ι → ℂ) : normSq (M *ᵥ v) = normSq v :=
  congrArg Complex.re (unitary_mulVec_dotProduct hM v)

lemma eigval_norm_le_one_of_contraction {ι : Type*} [Fintype ι] {M : Matrix ι ι ℂ}
    (hM : IsContraction M) {v : ι → ℂ} {μ : ℂ} (hv : v ≠ 0) (heig : M *ᵥ v = μ • v) :
    ‖μ‖ ≤ 1 := by
  have hpos : 0 < normSq v := lt_of_le_of_ne (dotProduct_star_self_nonneg v)
    (Ne.symm (mt (dotProduct_star_self_re_eq_zero_iff v).mp hv))
  have hle : normSq (μ • v) ≤ normSq v := heig ▸ hM v
  rw [normSq_smul] at hle
  nlinarith [norm_nonneg μ,
    le_of_mul_le_mul_right (by linarith : ‖μ‖ ^ 2 * normSq v ≤ 1 * normSq v) hpos]

theorem leftBoundaryMat_mulVec_opToState
    (U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    leftBoundaryMat U *ᵥ opToState A =
      opToState ((1 / 2 : ℂ) •
        Matrix.partialTraceLeft (U * ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ A) * Uᴴ)) := by
  ext ⟨i₁, i₂⟩
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, leftBoundaryMat_apply, opToState_apply,
    Matrix.partialTraceLeft_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.kroneckerMap_apply, Fin.sum_univ_two]; ring

private lemma rightBoundaryMat_eq_leftBoundaryMat_swap (U : M4) :
    rightBoundaryMat U = leftBoundaryMat (swapMat * U * swapMat) := by
  ext ⟨_, _⟩ ⟨_, _⟩
  simp [rightBoundaryMat_apply, leftBoundaryMat_apply, swapMat_mul_mul_swapMat_apply]

private lemma partialTraceLeft_swapMat_conj (X : M4) :
    Matrix.partialTraceLeft (swapMat * X * swapMat) = Matrix.partialTraceRight X := by
  ext _ _; simp [Matrix.partialTraceLeft_apply, Matrix.partialTraceRight_apply,
    swapMat_mul_mul_swapMat_apply]

theorem rightBoundaryMat_mulVec_opToState
    (U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (B : Matrix (Fin 2) (Fin 2) ℂ) :
    rightBoundaryMat U *ᵥ opToState B =
      opToState ((1 / 2 : ℂ) •
        Matrix.partialTraceRight (U * (B ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * Uᴴ)) := by
  ext ⟨i₁, i₂⟩
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, rightBoundaryMat_apply, opToState_apply,
    Matrix.partialTraceRight_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.kroneckerMap_apply, Fin.sum_univ_two]; ring

theorem leftBoundaryMat_mulVec_circVec
    {U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ) :
    leftBoundaryMat U *ᵥ circVec = circVec ∧ (leftBoundaryMat U)ᴴ *ᵥ circVec = circVec := by
  have step : ∀ {W : M4}, W ∈ Matrix.unitaryGroup _ ℂ → leftBoundaryMat W *ᵥ circVec = circVec :=
    fun hW ↦ by
    rw [circVec_def, leftBoundaryMat_mulVec_opToState, Matrix.kronecker_smul,
      Matrix.one_kronecker_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, unitary_mul_ct hW,
      Matrix.partialTraceLeft_smul, Matrix.partialTraceLeft_one, Fintype.card_fin, Nat.cast_ofNat,
      smul_smul, smul_smul]
    congr 1; ext i j; simp only [Matrix.smul_apply, smul_eq_mul]; ring
  exact ⟨step hU, by rw [leftBoundaryMat_conjTranspose]; exact step (Unitary.star_mem hU)⟩

theorem rightBoundaryMat_mulVec_circVec
    {U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ) :
    rightBoundaryMat U *ᵥ circVec = circVec ∧ (rightBoundaryMat U)ᴴ *ᵥ circVec = circVec := by
  rw [rightBoundaryMat_eq_leftBoundaryMat_swap]
  exact leftBoundaryMat_mulVec_circVec (swapMat_conj_mem_unitaryGroup hU)

private lemma dotProduct_opToState_unitary_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : Uᴴ * U = 1) (M : Matrix ι ι ℂ) :
    star (opToState (U * M)) ⬝ᵥ opToState (U * M) = star (opToState M) ⬝ᵥ opToState M := by
  rw [star_opToState_dotProduct, star_opToState_dotProduct, Matrix.conjTranspose_mul,
    Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, hU, Matrix.one_mul]

private lemma dotProduct_opToState_mul_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : Uᴴ * U = 1) (M : Matrix ι ι ℂ) :
    star (opToState (M * Uᴴ)) ⬝ᵥ opToState (M * Uᴴ) = star (opToState M) ⬝ᵥ opToState M := by
  rw [star_opToState_dotProduct, star_opToState_dotProduct, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc U, Matrix.trace_mul_comm U,
    Matrix.mul_assoc Mᴴ, Matrix.mul_assoc M, hU, Matrix.mul_one]

private lemma eq_of_opToState_sub_dotProduct_zero {ι : Type*} [Fintype ι] {X Y : Matrix ι ι ℂ}
    (h : normSq (opToState (X - Y)) = 0) : X = Y :=
  sub_eq_zero.mp (opToStateLinearEquiv.injective (by
    simpa [← opToStateLinearEquiv_apply] using (dotProduct_star_self_re_eq_zero_iff _).mp h))

private lemma trace_one_kronecker (M : M2) : ((1 : M2) ⊗ₖ M).trace = 2 * M.trace := by
  simpa [Matrix.partialTraceLeft_kronecker, Matrix.trace_one, Fintype.card_fin] using
    (Matrix.trace_partialTraceLeft ((1 : M2) ⊗ₖ M)).symm

private lemma trace_kronecker_one (M : M2) : (M ⊗ₖ (1 : M2)).trace = 2 * M.trace := by
  simpa [Matrix.partialTraceRight_kronecker, Matrix.trace_one, Fintype.card_fin] using
    (Matrix.trace_partialTraceRight (M ⊗ₖ (1 : M2))).symm

private lemma opToState_sub_pythagoras {ι κ : Type*} [Fintype ι] [Fintype κ]
    (X Y : Matrix ι ι ℂ) (A C : Matrix κ κ ℂ)
    (hXX : star (opToState X) ⬝ᵥ opToState X = 2 * (star (opToState A) ⬝ᵥ opToState A))
    (hYX : star (opToState Y) ⬝ᵥ opToState X = 2 * (star (opToState C) ⬝ᵥ opToState C))
    (hXY : star (opToState X) ⬝ᵥ opToState Y = 2 * (star (opToState C) ⬝ᵥ opToState C))
    (hYY : star (opToState Y) ⬝ᵥ opToState Y = 2 * (star (opToState C) ⬝ᵥ opToState C)) :
    normSq (opToState A) - normSq (opToState C) = (1 / 2 : ℝ) * normSq (opToState (X - Y)) := by
  have hdot : star (opToState (X - Y)) ⬝ᵥ opToState (X - Y) =
      2 * (star (opToState A) ⬝ᵥ opToState A - star (opToState C) ⬝ᵥ opToState C) := by
    rw [show opToState (X - Y) = opToState X - opToState Y by ext ⟨_, _⟩; simp,
      star_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct, hXX, hYX, hXY, hYY]; ring
  have hre := congrArg Complex.re hdot
  simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero,
    Complex.sub_re] at hre
  linarith

theorem leftBoundaryMat_pythagoras
    {U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    let X := U * ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ A) * Uᴴ
    let M_diff := X - (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ ((1 / 2 : ℂ) • Matrix.partialTraceLeft X)
    (star (opToState A) ⬝ᵥ opToState A).re -
        (star (leftBoundaryMat U *ᵥ opToState A) ⬝ᵥ
          (leftBoundaryMat U *ᵥ opToState A)).re =
      (1 / 2 : ℝ) * (star (opToState M_diff) ⬝ᵥ opToState M_diff).re := by
  intro X M_diff; let C : M2 := (1 / 2 : ℂ) • Matrix.partialTraceLeft X
  have hptX : Matrix.partialTraceLeft X = (2 : ℂ) • C := by dsimp [C]; rw [smul_smul]; norm_num
  have hUU := unitary_ct_mul hU
  rw [leftBoundaryMat_mulVec_opToState]
  refine opToState_sub_pythagoras X ((1 : M2) ⊗ₖ C) A C ?_ ?_ ?_ ?_
  · rw [show X = U * (1 ⊗ₖ A) * Uᴴ from rfl, dotProduct_opToState_mul_unitary hUU,
      dotProduct_opToState_unitary_mul hUU, star_opToState_dotProduct, star_opToState_dotProduct,
      conjTranspose_kronecker', Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, trace_one_kronecker]
  · rw [star_opToState_dotProduct, star_opToState_dotProduct, conjTranspose_kronecker',
      Matrix.conjTranspose_one, ← Matrix.trace_partialTraceLeft,
      Matrix.partialTraceLeft_one_kronecker_mul, hptX, Matrix.mul_smul, Matrix.trace_smul,
      smul_eq_mul]
  · rw [star_opToState_dotProduct, star_opToState_dotProduct, ← Matrix.trace_partialTraceLeft,
      Matrix.partialTraceLeft_mul_one_kronecker, Matrix.partialTraceLeft_conjTranspose, hptX,
      Matrix.conjTranspose_smul, star_ofNat, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  · rw [star_opToState_dotProduct, star_opToState_dotProduct, conjTranspose_kronecker',
      Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul, trace_one_kronecker]

theorem rightBoundaryMat_pythagoras
    {U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ) (B : Matrix (Fin 2) (Fin 2) ℂ) :
    let X := U * (B ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * Uᴴ
    let M_diff :=
      X - ((1 / 2 : ℂ) • Matrix.partialTraceRight X) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)
    (star (opToState B) ⬝ᵥ opToState B).re -
        (star (rightBoundaryMat U *ᵥ opToState B) ⬝ᵥ
          (rightBoundaryMat U *ᵥ opToState B)).re =
      (1 / 2 : ℝ) * (star (opToState M_diff) ⬝ᵥ opToState M_diff).re := by
  intro X M_diff
  have hpy := leftBoundaryMat_pythagoras (swapMat_conj_mem_unitaryGroup hU) B
  have hSS : swapMatᴴ * swapMat = 1 := by rw [swapMat_conjTranspose, swapMat_mul_self]
  have hX' : (swapMat * U * swapMat) * ((1 : M2) ⊗ₖ B) * (swapMat * U * swapMat)ᴴ =
      swapMat * X * swapMat := by
    calc (swapMat * U * swapMat) * ((1 : M2) ⊗ₖ B) * (swapMat * U * swapMat)ᴴ
        = swapMat * (U * ((swapMat * ((1 : M2) ⊗ₖ B) * swapMat) * (Uᴴ * swapMat))) := by
          simp only [Matrix.conjTranspose_mul, swapMat_conjTranspose, Matrix.mul_assoc]
      _ = swapMat * X * swapMat := by rw [swapMat_conj_kronecker]; simp only [X, Matrix.mul_assoc]
  have hM' : swapMat * X * swapMat - (1 : M2) ⊗ₖ
      ((1 / 2 : ℂ) • Matrix.partialTraceLeft (swapMat * X * swapMat)) =
      swapMat * M_diff * swapMat := by
    rw [partialTraceLeft_swapMat_conj, ← swapMat_conj_kronecker ((1 / 2 : ℂ) •
      Matrix.partialTraceRight X) 1, Matrix.mul_sub, Matrix.sub_mul]
  have hdot : star (opToState (swapMat * M_diff * swapMat)) ⬝ᵥ
      opToState (swapMat * M_diff * swapMat) = star (opToState M_diff) ⬝ᵥ opToState M_diff := by
    rw [show swapMat * M_diff * swapMat = (swapMat * M_diff) * swapMatᴴ by
        rw [swapMat_conjTranspose],
      dotProduct_opToState_mul_unitary hSS, dotProduct_opToState_unitary_mul hSS]
  rw [rightBoundaryMat_eq_leftBoundaryMat_swap]; simpa only [hX', hM', hdot] using hpy

theorem leftBoundaryMat_norm_sq_le
    {U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ) (v : (Fin 2 × Fin 2) → ℂ) :
    (star (leftBoundaryMat U *ᵥ v) ⬝ᵥ (leftBoundaryMat U *ᵥ v)).re ≤ (star v ⬝ᵥ v).re := by
  let A : M2 := opToStateLinearEquiv.symm v
  have hv : v = opToState A := by ext ⟨_, _⟩; simp [A]
  have hpy := leftBoundaryMat_pythagoras hU A; dsimp only at hpy; rw [hv]
  have hnn : 0 ≤ normSq (opToState A) - normSq (leftBoundaryMat U *ᵥ opToState A) := by
    rw [hpy]; exact mul_nonneg (by norm_num) (dotProduct_star_self_nonneg _)
  linarith

theorem rightBoundaryMat_norm_sq_le
    {U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ) (v : (Fin 2 × Fin 2) → ℂ) :
    (star (rightBoundaryMat U *ᵥ v) ⬝ᵥ (rightBoundaryMat U *ᵥ v)).re ≤ (star v ⬝ᵥ v).re := by
  rw [rightBoundaryMat_eq_leftBoundaryMat_swap]
  exact leftBoundaryMat_norm_sq_le (swapMat_conj_mem_unitaryGroup hU) v

theorem leftBoundaryMat_norm_eq_implies
    {U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ) (hfail : ¬ SatisfiesLeftCondition U)
    {v : (Fin 2 × Fin 2) → ℂ}
    (heq : (star (leftBoundaryMat U *ᵥ v) ⬝ᵥ (leftBoundaryMat U *ᵥ v)).re =
      (star v ⬝ᵥ v).re) :
    ∃ c : ℂ, v = c • circVec := by
  let A : M2 := opToStateLinearEquiv.symm v
  have hv : v = opToState A := by ext ⟨_, _⟩; simp [A]
  rw [hv] at heq ⊢
  have hpy := leftBoundaryMat_pythagoras hU A; dsimp only at hpy; rw [heq, sub_self] at hpy
  have hM0 : U * ((1 : M2) ⊗ₖ A) * Uᴴ =
      (1 : M2) ⊗ₖ ((1 / 2 : ℂ) • Matrix.partialTraceLeft (U * ((1 : M2) ⊗ₖ A) * Uᴴ)) :=
    eq_of_opToState_sub_dotProduct_zero (by linarith)
  have hsc : ¬ ∀ c : ℂ, A ≠ c • (1 : M2) := fun hall ↦ hfail ⟨A, _, hall, hM0⟩
  push Not at hsc; rcases hsc with ⟨c, hcA⟩
  refine ⟨c * (Real.sqrt 2 : ℂ), ?_⟩; ext ⟨i, j⟩
  simp only [hcA, opToState_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Pi.smul_apply,
    circVec_apply]
  split_ifs with h
  · have hs : (Real.sqrt 2 : ℂ) ≠ 0 := by norm_num
    field_simp [hs]
  · simp

theorem rightBoundaryMat_norm_eq_implies
    {U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ) (hfail : ¬ SatisfiesRightCondition U)
    {v : (Fin 2 × Fin 2) → ℂ}
    (heq : (star (rightBoundaryMat U *ᵥ v) ⬝ᵥ (rightBoundaryMat U *ᵥ v)).re =
      (star v ⬝ᵥ v).re) :
    ∃ c : ℂ, v = c • circVec := by
  rw [rightBoundaryMat_eq_leftBoundaryMat_swap] at heq
  rw [satisfiesRightCondition_iff_left_swap] at hfail
  exact leftBoundaryMat_norm_eq_implies (swapMat_conj_mem_unitaryGroup hU) hfail heq

theorem foldedTwoQubitGate_norm_sq
    {U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ)
    (v : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) → ℂ) :
    star (foldedTwoQubitGate U *ᵥ v) ⬝ᵥ (foldedTwoQubitGate U *ᵥ v) = star v ⬝ᵥ v :=
  unitary_mulVec_dotProduct (foldedTwoQubitGate_mem_unitaryGroup hU) v

lemma inv_sqrt_two_sq : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
  have hs : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    norm_cast; exact Real.mul_self_sqrt (by norm_num)
  rw [← mul_inv, hs]

theorem foldedTwoQubitGate_bell_contract_left
    (U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (v : (Fin 2 × Fin 2) → ℂ) (b : Fin 2 × Fin 2) :
    ∑ a : Fin 2 × Fin 2,
      star (circVec a) * (foldedTwoQubitGate U *ᵥ (fun p ↦ circVec p.1 * v p.2)) (a, b) =
      (leftBoundaryMat U *ᵥ v) b := by
  rcases b with ⟨b₁, b₂⟩
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, foldedTwoQubitGate_apply,
    leftBoundaryMat_apply, circVec_apply, Fin.sum_univ_two]
  have h : (Real.sqrt 2 : ℂ)⁻¹ ^ 2 = (2 : ℂ)⁻¹ := by rw [sq, inv_sqrt_two_sq]
  ring_nf; simp [h]; ring

theorem foldedTwoQubitGate_bell_contract_right
    (U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (v : (Fin 2 × Fin 2) → ℂ) (a : Fin 2 × Fin 2) :
    ∑ b : Fin 2 × Fin 2,
      star (circVec b) * (foldedTwoQubitGate U *ᵥ (fun p ↦ v p.1 * circVec p.2)) (a, b) =
      (rightBoundaryMat U *ᵥ v) a := by
  rcases a with ⟨a₁, a₂⟩
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, foldedTwoQubitGate_apply,
    rightBoundaryMat_apply, circVec_apply, Fin.sum_univ_two]
  have h : (Real.sqrt 2 : ℂ)⁻¹ ^ 2 = (2 : ℂ)⁻¹ := by rw [sq, inv_sqrt_two_sq]
  ring_nf; simp [h]; ring

theorem cornerBoundaryMat_norm_sq_le
    {U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ)
    (v : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) → ℂ) :
    (star (cornerBoundaryMat U *ᵥ v) ⬝ᵥ (cornerBoundaryMat U *ᵥ v)).re ≤ (star v ⬝ᵥ v).re := by
  let F (j₁ j₃ j₄ i₂ i₃ i₄ : Fin 2) : ℂ :=
    ∑ j₂ : Fin 2, star (U (i₂, i₄) (j₂, i₃)) * v ((j₁, j₂), (j₃, j₄))
  let S (j₄ i₁ i₂ i₃ i₄ : Fin 2) : ℂ :=
    (U *ᵥ fun p : Fin 2 × Fin 2 ↦ F p.1 p.2 j₄ i₂ i₃ i₄) (i₁, j₄)
  have hS_norm (j₄ i₂ i₃ i₄) : ∑ i₁ : Fin 2, ‖S j₄ i₁ i₂ i₃ i₄‖ ^ 2 ≤
      ∑ j₁ : Fin 2, ∑ j₃ : Fin 2, ‖F j₁ j₃ j₄ i₂ i₃ i₄‖ ^ 2 := by
    have hx := normSq_unitary hU fun p ↦ F p.1 p.2 j₄ i₂ i₃ i₄
    simp only [dotProduct_star_self_re, Fintype.sum_prod_type] at hx; rw [Finset.sum_comm] at hx
    exact (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ j₄)).trans hx.le
  have hF_norm (j₁ j₃ j₄ i₃) : ∑ i₂ : Fin 2, ∑ i₄ : Fin 2, ‖F j₁ j₃ j₄ i₂ i₃ i₄‖ ^ 2 =
      ∑ j₂ : Fin 2, ‖v ((j₁, j₂), (j₃, j₄))‖ ^ 2 := by
    let y : Fin 2 × Fin 2 → ℂ := fun q ↦ if q.2 = i₃ then v ((j₁, q.1), (j₃, j₄)) else 0
    have hy := normSq_unitary (conjMat_mem_unitaryGroup hU) y
    have hFy (i₂ i₄) : (conjMat U *ᵥ y) (i₂, i₄) = F j₁ j₃ j₄ i₂ i₃ i₄ := by
      simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, y, F]
    simp only [dotProduct_star_self_re, Fintype.sum_prod_type, hFy] at hy
    rw [hy]; refine Finset.sum_congr rfl fun _ _ ↦ ?_; fin_cases i₃ <;> simp [y, Fin.sum_univ_two]
  have hpt (i₁ i₂ i₃ i₄) : ‖(cornerBoundaryMat U *ᵥ v) ((i₁, i₂), (i₃, i₄))‖ ^ 2 ≤
      (1 / 2 : ℝ) * ∑ j₄ : Fin 2, ‖S j₄ i₁ i₂ i₃ i₄‖ ^ 2 := by
    have hmv : (cornerBoundaryMat U *ᵥ v) ((i₁, i₂), (i₃, i₄)) =
        (1 / 2 : ℂ) * (S 0 i₁ i₂ i₃ i₄ + S 1 i₁ i₂ i₃ i₄) := by
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, cornerBoundaryMat_apply, S, F,
        Fin.sum_univ_two]; ring
    rw [hmv, norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num, Fin.sum_univ_two]
    nlinarith [norm_add_le (S 0 i₁ i₂ i₃ i₄) (S 1 i₁ i₂ i₃ i₄),
      norm_nonneg (S 0 i₁ i₂ i₃ i₄ + S 1 i₁ i₂ i₃ i₄),
      sq_nonneg (‖S 0 i₁ i₂ i₃ i₄‖ - ‖S 1 i₁ i₂ i₃ i₄‖)]
  change normSq (cornerBoundaryMat U *ᵥ v) ≤ normSq v
  rw [dotProduct_star_self_re, dotProduct_star_self_re]; simp only [Fintype.sum_prod_type]
  calc ∑ i₁, ∑ i₂, ∑ i₃, ∑ i₄, ‖(cornerBoundaryMat U *ᵥ v) ((i₁, i₂), (i₃, i₄))‖ ^ 2
      ≤ ∑ i₁, ∑ i₂, ∑ i₃, ∑ i₄, (1 / 2 : ℝ) * ∑ j₄, ‖S j₄ i₁ i₂ i₃ i₄‖ ^ 2 :=
        Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦
          Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ hpt _ _ _ _
    _ = (1 / 2 : ℝ) * ∑ j₄, ∑ i₂, ∑ i₃, ∑ i₄, ∑ i₁, ‖S j₄ i₁ i₂ i₃ i₄‖ ^ 2 := by
        simp only [Fin.sum_univ_two]; ring
    _ ≤ (1 / 2 : ℝ) * ∑ j₄, ∑ i₂, ∑ i₃, ∑ i₄, ∑ j₁, ∑ j₃, ‖F j₁ j₃ j₄ i₂ i₃ i₄‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦
          Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ hS_norm _ _ _ _) (by norm_num)
    _ = (1 / 2 : ℝ) * ∑ j₁, ∑ j₃, ∑ j₄, ∑ i₃, ∑ i₂, ∑ i₄, ‖F j₁ j₃ j₄ i₂ i₃ i₄‖ ^ 2 := by
        simp only [Fin.sum_univ_two]; ring
    _ = ∑ j₁, ∑ j₂, ∑ j₃, ∑ j₄, ‖v ((j₁, j₂), (j₃, j₄))‖ ^ 2 := by
        simp_rw [hF_norm]; simp only [Fin.sum_univ_two]; ring

theorem cornerBoundaryMat_pythagoras
    {U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    let v : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) → ℂ := fun p ↦ circVec p.1 * opToState A p.2
    let X := U * ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ A)
    let B := (1 / 2 : ℂ) • Matrix.partialTraceRight X
    let M_diff := X - B ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)
    (star v ⬝ᵥ v).re - (star (cornerBoundaryMat U *ᵥ v) ⬝ᵥ (cornerBoundaryMat U *ᵥ v)).re =
      (1 / 2 : ℝ) * (star (opToState M_diff) ⬝ᵥ opToState M_diff).re := by
  intro v X B M_diff; have hUU := unitary_ct_mul hU
  have hptX : Matrix.partialTraceRight X = (2 : ℂ) • B := by dsimp [B]; rw [smul_smul]; norm_num
  have hv_dot : star v ⬝ᵥ v = star (opToState A) ⬝ᵥ opToState A := by
    rw [show v = fun p ↦ circVec p.1 * opToState A p.2 from rfl,
      dotProduct_star_prod_mul, star_circVec_dotProduct_circVec, one_mul]
  let Y : M4 := (B ⊗ₖ (1 : M2)) * Uᴴ
  let e : ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ≃ ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) :=
    { toFun := fun p ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2)),
      invFun := fun q ↦ ((q.1.1, q.2.1), (q.1.2, q.2.2)),
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl, right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
  have hcb_eq : cornerBoundaryMat U *ᵥ v = fun p ↦ (1 / (Real.sqrt 2 : ℂ)) * opToState Y (e p) := by
    ext ⟨⟨i₁, i₂⟩, ⟨i₃, i₄⟩⟩
    fin_cases i₃ <;> simp [v, e, Y, B, X, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      cornerBoundaryMat_apply, circVec_apply, opToState_apply, Matrix.mul_apply,
      Matrix.kroneckerMap_apply, Matrix.partialTraceRight_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two] <;> ring
  have hsq : star (1 / (Real.sqrt 2 : ℂ)) * (1 / (Real.sqrt 2 : ℂ)) = (1 / 2 : ℂ) := by
    simpa [Complex.star_def, Complex.conj_ofReal] using inv_sqrt_two_sq
  have hcb_dot : star (cornerBoundaryMat U *ᵥ v) ⬝ᵥ (cornerBoundaryMat U *ᵥ v) =
      star (opToState B) ⬝ᵥ opToState B := by
    have hterm (x) : star (opToState Y (e x)) * star (1 / (Real.sqrt 2 : ℂ)) *
        ((1 / (Real.sqrt 2 : ℂ)) * opToState Y (e x)) =
        (1 / 2 : ℂ) * (star (opToState Y (e x)) * opToState Y (e x)) := by
      rw [← hsq]; ring
    have h1 : star (cornerBoundaryMat U *ᵥ v) ⬝ᵥ (cornerBoundaryMat U *ᵥ v) =
        (1 / 2 : ℂ) * (star (opToState Y) ⬝ᵥ opToState Y) := by
      simp only [dotProduct, Pi.star_apply, hcb_eq, star_mul]
      simp_rw [hterm, ← Finset.mul_sum]; congr 1
      exact e.sum_comp fun q ↦ star (opToState Y q) * opToState Y q
    rw [h1, show Y = (B ⊗ₖ 1) * Uᴴ from rfl, dotProduct_opToState_mul_unitary hUU,
      star_opToState_dotProduct, star_opToState_dotProduct, conjTranspose_kronecker',
      Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.mul_one, trace_kronecker_one]
    ring
  rw [hv_dot, hcb_dot]; refine opToState_sub_pythagoras X (B ⊗ₖ (1 : M2)) A B ?_ ?_ ?_ ?_
  · rw [show X = U * (1 ⊗ₖ A) from rfl, dotProduct_opToState_unitary_mul hUU,
      star_opToState_dotProduct, star_opToState_dotProduct, conjTranspose_kronecker',
      Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul, trace_one_kronecker]
  · rw [star_opToState_dotProduct, star_opToState_dotProduct, conjTranspose_kronecker',
      Matrix.conjTranspose_one, ← Matrix.trace_partialTraceRight,
      Matrix.partialTraceRight_kronecker_one_mul, hptX, Matrix.mul_smul, Matrix.trace_smul,
      smul_eq_mul]
  · rw [star_opToState_dotProduct, star_opToState_dotProduct, ← Matrix.trace_partialTraceRight,
      Matrix.partialTraceRight_mul_kronecker_one, Matrix.partialTraceRight_conjTranspose, hptX,
      Matrix.conjTranspose_smul, star_ofNat, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  · rw [star_opToState_dotProduct, star_opToState_dotProduct, conjTranspose_kronecker',
      Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul, trace_kronecker_one]

lemma pauli0_ne_smul_one : ∀ k : ℂ, pauliMat 0 ≠ k • (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
  fun k hk ↦ by
  have h01 := congr_fun (congr_fun hk 0) 1
  simp [pauliMat_def, TauCeti.pauli_apply, pauliVec_apply] at h01

theorem cornerBoundaryMat_norm_eq_circVec_opToState
    {U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ) {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A ≠ 0)
    (heq : (star (cornerBoundaryMat U *ᵥ
          (fun p : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) ↦ circVec p.1 * opToState A p.2)) ⬝ᵥ
        (cornerBoundaryMat U *ᵥ
          (fun p : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) ↦ circVec p.1 * opToState A p.2))).re =
      (star (fun p : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) ↦ circVec p.1 * opToState A p.2) ⬝ᵥ
        (fun p : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) ↦ circVec p.1 * opToState A p.2)).re) :
    let B := (1 / 2 : ℂ) • Matrix.partialTraceRight (U * ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ A))
    U * ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ A) = B ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
    (∃ a₀ b₀ : Matrix (Fin 2) (Fin 2) ℂ, a₀ ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
      b₀ ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧ U = b₀ ⊗ₖ a₀ᴴ) ∧
    SatisfiesLeftCondition U ∧ SatisfiesRightCondition U := by
  intro B
  have hpy := cornerBoundaryMat_pythagoras hU A; dsimp only at hpy; rw [heq, sub_self] at hpy
  have hUB : U * ((1 : M2) ⊗ₖ A) = B ⊗ₖ 1 := eq_of_opToState_sub_dotProduct_zero (by linarith)
  refine ⟨hUB, ?_⟩
  have hUU := unitary_ct_mul hU
  have hgram : (1 : M2) ⊗ₖ (Aᴴ * A) = (Bᴴ * B) ⊗ₖ (1 : M2) := by
    calc (1 : M2) ⊗ₖ (Aᴴ * A) = (U * (1 ⊗ₖ A))ᴴ * (U * (1 ⊗ₖ A)) := by
          rw [Matrix.conjTranspose_mul, conjTranspose_kronecker', Matrix.conjTranspose_one,
            Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, hUU, Matrix.one_mul,
            ← Matrix.mul_kronecker_mul, Matrix.one_mul]
      _ = (Bᴴ * B) ⊗ₖ 1 := by
          rw [hUB, conjTranspose_kronecker', Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
            Matrix.mul_one]
  set c : ℂ := (Bᴴ * B) 0 0
  have hAA : Aᴴ * A = c • (1 : M2) := by
    ext i j; simpa [Matrix.kroneckerMap_apply, Matrix.one_apply] using
      congr_fun (congr_fun hgram (0, i)) (0, j)
  have hBB : Bᴴ * B = c • (1 : M2) := by
    have h00 : (Aᴴ * A) 0 0 = c := by simpa using congr_fun (congr_fun hAA 0) 0
    ext i j; have hij := congr_fun (congr_fun hgram (i, 0)) (j, 0)
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, ↓reduceIte, mul_one] at hij
    rw [← hij, h00]; simp [Matrix.one_apply]
  have hApos : 0 < normSq (opToState A) := lt_of_le_of_ne (dotProduct_star_self_nonneg _)
    (Ne.symm fun hz ↦ hA (opToStateLinearEquiv.injective (by
      simpa [← opToStateLinearEquiv_apply] using (dotProduct_star_self_re_eq_zero_iff _).mp hz)))
  have hc_eq : c = (1 / 2 : ℂ) * (star (opToState A) ⬝ᵥ opToState A) := by
    have htr : star (opToState A) ⬝ᵥ opToState A = 2 * c := by
      rw [star_opToState_dotProduct, hAA, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
        Nat.cast_ofNat, smul_eq_mul]; ring
    rw [htr]; ring
  let r : ℝ := (1 / 2 : ℝ) * normSq (opToState A)
  have hr_pos : 0 < r := mul_pos (by norm_num) hApos
  have hc_ofReal : c = (r : ℂ) := by
    rw [hc_eq, dotProduct_star_self_eq_ofReal, ← dotProduct_star_self_re]
    dsimp [r]; push_cast; rfl
  have hsqrt_sq : ((Real.sqrt r : ℂ)⁻¹) * ((Real.sqrt r : ℂ)⁻¹) * (r : ℂ) = 1 := by
    have hsr : (Real.sqrt r : ℂ) * (Real.sqrt r : ℂ) = (r : ℂ) := by
      norm_cast; exact Real.mul_self_sqrt hr_pos.le
    rw [← mul_inv, hsr, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hr_pos.ne')]
  have mk_unit : ∀ {M : M2}, Mᴴ * M = c • 1 → ((Real.sqrt r : ℂ)⁻¹ • M) ∈ Matrix.unitaryGroup _ ℂ :=
    fun {M} hMM ↦ by
    rw [Matrix.mem_unitaryGroup_iff']; change (((Real.sqrt r : ℂ)⁻¹ • M)ᴴ * _) = 1
    rw [Matrix.conjTranspose_smul, star_inv₀, Complex.star_def, Complex.conj_ofReal,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, hMM, smul_smul, hc_ofReal, hsqrt_sq, one_smul]
  let a₀ : M2 := (Real.sqrt r : ℂ)⁻¹ • A; let b₀ : M2 := (Real.sqrt r : ℂ)⁻¹ • B
  have ha₀_unit := mk_unit hAA; have hb₀_unit := mk_unit hBB
  have ha₀_mul := unitary_mul_ct ha₀_unit; have hb1 := unitary_mul_ct hb₀_unit
  have ha2 := unitary_ct_mul ha₀_unit
  have hU_eq : U = b₀ ⊗ₖ a₀ᴴ := by
    have hUa : U * ((1 : M2) ⊗ₖ a₀) = b₀ ⊗ₖ (1 : M2) := by
      dsimp [a₀, b₀]; rw [Matrix.kronecker_smul, Matrix.mul_smul, Matrix.smul_kronecker, hUB]
    calc U = (U * (1 ⊗ₖ a₀)) * (1 ⊗ₖ a₀ᴴ) := by
          rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, ha₀_mul,
            Matrix.one_kronecker_one, Matrix.mul_one]
      _ = b₀ ⊗ₖ a₀ᴴ := by rw [hUa, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  refine ⟨⟨a₀, b₀, ha₀_unit, hb₀_unit, hU_eq⟩,
    ⟨pauliMat 0, a₀ᴴ * pauliMat 0 * a₀, pauli0_ne_smul_one, ?_⟩,
    ⟨pauliMat 0, b₀ * pauliMat 0 * b₀ᴴ, pauli0_ne_smul_one, ?_⟩⟩ <;>
    rw [hU_eq, conjTranspose_kronecker', Matrix.conjTranspose_conjTranspose,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  · rw [hb1, Matrix.mul_assoc a₀ᴴ]
  · rw [ha2, Matrix.mul_assoc b₀]

end Papers.arxiv_2402_19096
