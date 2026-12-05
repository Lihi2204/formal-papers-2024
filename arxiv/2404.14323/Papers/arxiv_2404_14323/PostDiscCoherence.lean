module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiping Liu, Chengkai Zhu, Hua-Lei Yin, Xin
   Wang, "Quantum Coherence and Distinguishability as Complementary Resources: A
   Resource-Theoretic Perspective from Wave-Particle Duality", arXiv:2404.14323 (v1),
   https://arxiv.org/abs/2404.14323, DOI: https://doi.org/10.1103/PhysRevA.111.062215. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2404_14323.Discrimination
public import Papers.arxiv_2404_14323.MaxRelEntropy

import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.MatrixOrder
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Pure-State Ensembles, Orthogonal Discrimination, and Post-Discrimination Coherence

Formalization of pure-state ensembles, perfect POVM discrimination of mutually orthogonal quantum
state ensembles, subspace orthogonal-complement projections, post-discrimination coherence under
maximally incoherent operations, and its classical-quantum factorization and $C_{\max}$
representation.

## Main declarations

- `Papers.arxiv_2404_14323.PureStateEnsemble`,
  `Papers.arxiv_2404_14323.PureStateEnsemble.uniform`,
  `Papers.arxiv_2404_14323.PureStateEnsemble.card_le_of_isMutuallyOrthogonal`
- `Papers.arxiv_2404_14323.povmSuccessProb_eq_one_of_isMutuallyOrthogonal`,
  `Papers.arxiv_2404_14323.one_sub_sum_pureState_nonneg`,
  `Papers.arxiv_2404_14323.trace_one_sub_sum_pureState`,
  `Papers.arxiv_2404_14323.sum_pureState_eq_one_of_card_eq`
- `Papers.arxiv_2404_14323.mioOptimalDiscSet`, `Papers.arxiv_2404_14323.postDiscCoherenceObj`,
  `Papers.arxiv_2404_14323.postDiscCoherenceEta`, `Papers.arxiv_2404_14323.postDiscCoherence`
- `Papers.arxiv_2404_14323.eq_stdBasis_kronecker_partialTraceLeft_of_trace_eq_one`,
  `Papers.arxiv_2404_14323.postDiscCoherence_obj_eq_maxRelEntropyCoherence`,
  `Papers.arxiv_2404_14323.postDiscCoherence_eq_maxRelEntropyCoherence_of_achieves`,
  `Papers.arxiv_2404_14323.postDiscCoherence_le_maxRelEntropyCoherence_averageState`

## Source correspondence

- `Main.tex` (`arXiv:2404.14323v1`), Section IV (Definition 1,
  lines 501–516) and Appendix D (`\label{appendix: trade_off}`, Lemma S7
  `\label{lem: roc_ensemble}`, lines 816–840).

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open scoped CStarAlgebra ComplexOrder InnerProductSpace Kronecker Matrix MatrixOrder
open QuantumInformation

namespace Papers.arxiv_2404_14323

/-! ### 1. Pure-state ensembles -/

section PureStateEnsemble

/-- A finite-outcome pure-state ensemble $\Omega = \{(p_j, |\psi_j\rangle)\}_{j \in \kappa}$ on
Hilbert-space basis `n`. -/
@[ext] structure PureStateEnsemble (n κ : Type*) [Fintype n] [Fintype κ] where
  /-- Prior probability $p_j$ of preparing pure state $j$. -/
  prob : κ → ℝ
  /-- Normalized state vector $|\psi_j\rangle$ prepared for index $j$. -/
  vec : κ → n → ℂ
  /-- Prior probabilities are nonnegative. -/
  prob_nonneg : ∀ j, 0 ≤ prob j
  /-- Prior probabilities sum to `1`. -/
  sum_prob_eq_one : ∑ j, prob j = 1
  /-- Every state vector has unit `ℓ²` norm $\sum_a |\psi_{j,a}|^2 = 1$. -/
  unit_norm : ∀ j, ∑ a : n, vec j a * star (vec j a) = 1

variable {n κ : Type*} [Fintype n] [Fintype κ]

/-- Embed a `PureStateEnsemble` into `StateEnsemble` via rank-one projectors
$|\psi_j\rangle\langle\psi_j|$. -/
def PureStateEnsemble.toStateEnsemble (Ω : PureStateEnsemble n κ) : StateEnsemble n κ where
  prob := Ω.prob
  state j := CStarMatrix.pureState (Ω.vec j)
  prob_nonneg := Ω.prob_nonneg
  sum_prob_eq_one := Ω.sum_prob_eq_one
  isDensityMatrix j := CStarMatrix.isDensityMatrix_pureState (Ω.unit_norm j)

/-- Prior probabilities of `Ω.toStateEnsemble`. -/
@[simp] theorem PureStateEnsemble.toStateEnsemble_prob (Ω : PureStateEnsemble n κ) :
    Ω.toStateEnsemble.prob = Ω.prob := rfl

/-- Member density matrix of `Ω.toStateEnsemble` at index `j`. -/
@[simp] theorem PureStateEnsemble.toStateEnsemble_state (Ω : PureStateEnsemble n κ) (j : κ) :
    Ω.toStateEnsemble.state j = CStarMatrix.pureState (Ω.vec j) := rfl

/-- Pairwise vector orthogonality $\langle \psi_i \mid \psi_j \rangle = 0$ ($i \ne j$). -/
def PureStateEnsemble.IsMutuallyOrthogonal (Ω : PureStateEnsemble n κ) : Prop :=
  Pairwise fun i j ↦ ∑ a : n, star (Ω.vec i a) * Ω.vec j a = 0

/-- Characterization of `PureStateEnsemble.IsMutuallyOrthogonal`. -/
@[simp] theorem PureStateEnsemble.isMutuallyOrthogonal_iff (Ω : PureStateEnsemble n κ) :
    Ω.IsMutuallyOrthogonal ↔
      Pairwise fun i j ↦ ∑ a : n, star (Ω.vec i a) * Ω.vec j a = 0 := Iff.rfl

/-- Hilbert–Schmidt inner product of two rank-one pure-state operators:
$\mathrm{Tr}(|u\rangle\langle u|\,|w\rangle\langle w|) = |\langle u \mid w \rangle|^2$. -/
theorem trace_pureState_mul_pureState (u w : n → ℂ) :
    CStarMatrix.trace (CStarMatrix.pureState u * CStarMatrix.pureState w) =
      star (∑ a : n, star (u a) * w a) * (∑ b : n, star (u b) * w b) := by
  have hstar : star (∑ a : n, star (u a) * w a) = ∑ a : n, star (w a) * u a := by
    rw [star_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by simp [mul_comm]
  rw [hstar, CStarMatrix.trace_def, Matrix.trace, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [CStarMatrix.ofMatrix_symm_apply, Matrix.diag_apply, CStarMatrix.mul_apply,
    CStarMatrix.pureState_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ ↦ by ring

/-- Vector mutual orthogonality of `Ω` is equivalent to Hilbert–Schmidt mutual orthogonality of
`Ω.toStateEnsemble`. -/
theorem PureStateEnsemble.isMutuallyOrthogonal_iff_toStateEnsemble (Ω : PureStateEnsemble n κ) :
    Ω.IsMutuallyOrthogonal ↔ Ω.toStateEnsemble.IsMutuallyOrthogonal := by
  simp only [PureStateEnsemble.isMutuallyOrthogonal_iff, StateEnsemble.isMutuallyOrthogonal_iff,
    PureStateEnsemble.toStateEnsemble_state, Pairwise]
  refine forall_congr' fun i ↦ forall_congr' fun j ↦ forall_congr' fun _ ↦ ?_
  rw [trace_pureState_mul_pureState, mul_eq_zero, star_eq_zero, or_self]

/-- `Ω.IsMutuallyOrthogonal` is equivalent to `Orthonormal ℂ` of the `EuclideanSpace ℂ n` vectors
`WithLp.toLp 2 (Ω.vec j)`. -/
theorem PureStateEnsemble.orthonormal_toLp (Ω : PureStateEnsemble n κ) :
    Ω.IsMutuallyOrthogonal ↔ Orthonormal ℂ (fun j ↦ WithLp.toLp 2 (Ω.vec j)) := by
  classical
  rw [orthonormal_iff_ite, PureStateEnsemble.isMutuallyOrthogonal_iff]
  have hinner (i j : κ) :
      ⟪WithLp.toLp 2 (Ω.vec i), WithLp.toLp 2 (Ω.vec j)⟫_ℂ =
        ∑ a : n, star (Ω.vec i a) * Ω.vec j a := by
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun a _ ↦ by simp [mul_comm]
  refine ⟨fun horth i j ↦ ?_, fun hon i j hij ↦ ?_⟩
  · rw [hinner]
    by_cases hij : i = j
    · subst hij; simpa [mul_comm] using Ω.unit_norm i
    · simp only [hij, ↓reduceIte]; exact horth hij
  · simpa [hinner, hij] using hon i j

/-- In a mutually orthogonal pure-state ensemble, $|\kappa| \le |n|$. -/
theorem PureStateEnsemble.card_le_of_isMutuallyOrthogonal {Ω : PureStateEnsemble n κ}
    (h : Ω.IsMutuallyOrthogonal) :
    Fintype.card κ ≤ Fintype.card n := by
  have hli := (Ω.orthonormal_toLp.mp h).linearIndependent.fintype_card_le_finrank
  rwa [finrank_euclideanSpace] at hli

/-- Uniform pure-state ensemble $\{(1/|\kappa|, |\psi_j\rangle)\}_{j \in \kappa}$ on a nonempty
index set. -/
def PureStateEnsemble.uniform [Nonempty κ] (vec : κ → n → ℂ)
    (hunit : ∀ j, ∑ a : n, vec j a * star (vec j a) = 1) : PureStateEnsemble n κ where
  prob _ := (Fintype.card κ : ℝ)⁻¹
  vec := vec
  prob_nonneg _ := inv_nonneg.mpr (Nat.cast_nonneg _)
  sum_prob_eq_one := by
    have hk : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp [Finset.sum_const, nsmul_eq_mul, hk]
  unit_norm := hunit

/-- Prior probability of `PureStateEnsemble.uniform` at any index. -/
@[simp] theorem PureStateEnsemble.uniform_prob [Nonempty κ] (vec : κ → n → ℂ)
    (hunit : ∀ j, ∑ a : n, vec j a * star (vec j a) = 1) (j : κ) :
    (PureStateEnsemble.uniform vec hunit).prob j = (Fintype.card κ : ℝ)⁻¹ := rfl

/-- State vectors of `PureStateEnsemble.uniform`. -/
@[simp] theorem PureStateEnsemble.uniform_vec [Nonempty κ] (vec : κ → n → ℂ)
    (hunit : ∀ j, ∑ a : n, vec j a * star (vec j a) = 1) :
    (PureStateEnsemble.uniform vec hunit).vec = vec := rfl

end PureStateEnsemble

/-! ### 2. Perfect discrimination of mutually orthogonal ensembles and subspace projections -/

section OrthogonalDiscrimination

private lemma eq_zero_of_trace_star_mul_self_eq_zero {n : Type*} [Fintype n]
    {A : CStarMatrix n n ℂ} (hA : CStarMatrix.trace (star A * A) = 0) : A = 0 := by
  have hre : (CStarMatrix.trace (star A * A)).re = 0 := by rw [hA]; rfl
  have hsum : ∑ j : n, ∑ i : n, Complex.normSq (A i j) = 0 := by
    have hrewrite : (CStarMatrix.trace (star A * A)).re =
        ∑ j : n, ∑ i : n, Complex.normSq (A i j) := by
      change (∑ j : n, ∑ i : n, star (A i j) * A i j).re = _
      simp only [Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
    exact hrewrite.symm.trans hre
  ext i j
  have houter := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
    Finset.sum_nonneg fun l _ ↦ Complex.normSq_nonneg (A l k)).mp hsum j (Finset.mem_univ j)
  exact Complex.normSq_eq_zero.mp <|
    (Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦
      Complex.normSq_nonneg (A l j)).mp houter i (Finset.mem_univ i)

private lemma mul_eq_zero_of_nonneg_of_trace_mul_eq_zero {n : Type*} [Fintype n]
    {A B : CStarMatrix n n ℂ} (hA : 0 ≤ A) (hB : 0 ≤ B) (htr : CStarMatrix.trace (A * B) = 0) :
    A * B = 0 := by
  obtain ⟨R, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA
  obtain ⟨S, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB
  have hcyc : CStarMatrix.trace (star (R * star S) * (R * star S)) = 0 := by
    calc CStarMatrix.trace (star (R * star S) * (R * star S))
        = CStarMatrix.trace ((S * star R) * (R * star S)) := by rw [star_mul, star_star]
      _ = CStarMatrix.trace ((R * star S) * (S * star R)) :=
          CStarMatrix.trace_mul_comm (S * star R) (R * star S)
      _ = CStarMatrix.trace (((R * star S) * S) * star R) := by congr 1; simp only [mul_assoc]
      _ = CStarMatrix.trace (star R * ((R * star S) * S)) :=
          CStarMatrix.trace_mul_comm ((R * star S) * S) (star R)
      _ = CStarMatrix.trace ((star R * R) * (star S * S)) := by
          congr 1; simp only [mul_assoc]
      _ = 0 := htr
  have hRS : R * star S = 0 := eq_zero_of_trace_star_mul_self_eq_zero hcyc
  calc (star R * R) * (star S * S)
      = star R * ((R * star S) * S) := by simp only [mul_assoc]
    _ = 0 := by rw [hRS, zero_mul, mul_zero]

private lemma one_sub_nonneg_of_star_eq_of_idem {n : Type*} [Fintype n] [DecidableEq n]
    {Q : CStarMatrix n n ℂ} (hstar : star Q = Q) (hidem : Q * Q = Q) : 0 ≤ 1 - Q := by
  have hsq : star (1 - Q) * (1 - Q) = 1 - Q := by
    rw [star_sub, star_one, hstar, mul_sub, mul_one, sub_mul, one_mul, hidem, sub_self, sub_zero]
  rw [← hsq]
  exact star_mul_self_nonneg (1 - Q)

/-- Every mutually orthogonal quantum state ensemble admits perfect POVM discrimination:
$P_{\mathrm{suc}}(\Omega) = 1$. -/
theorem povmSuccessProb_eq_one_of_isMutuallyOrthogonal {n κ : Type*} [Fintype n] [Fintype κ]
    [DecidableEq n] {Ω : StateEnsemble n κ} (h : Ω.IsMutuallyOrthogonal) :
    povmSuccessProb Ω = 1 := by
  classical
  obtain ⟨j₀⟩ := Ω.nonempty_index
  let ind : ℝ → ℝ := fun x ↦ if x = 0 then 0 else 1
  let ginv : ℝ → ℝ := fun x ↦ if x = 0 then 0 else x⁻¹
  let M (j : κ) : Matrix n n ℂ := CStarMatrix.ofMatrix.symm (Ω.state j)
  have hM_herm (j : κ) : (M j).IsHermitian := (Ω.isDensityMatrix j).isHermitian
  let P (j : κ) : CStarMatrix n n ℂ := CStarMatrix.ofMatrix (cfc ind (M j))
  have hP_star (j : κ) : star (P j) = P j :=
    CStarMatrix.ofMatrix.symm.injective <|
      (CStarMatrix.ofMatrix_symm_star _).trans
        (Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate ind (M j)))
  have hP_idem (j : κ) : P j * P j = P j := by
    apply CStarMatrix.ofMatrix.symm.injective
    rw [CStarMatrix.ofMatrix_symm_mul]
    change cfc ind (M j) * cfc ind (M j) = cfc ind (M j)
    rw [← cfc_mul ind ind (M j) ((M j).finite_real_spectrum.continuousOn _)
      ((M j).finite_real_spectrum.continuousOn _)]
    exact cfc_congr fun x _ ↦ by by_cases hx : x = 0 <;> simp [ind, hx]
  have hP_nonneg (j : κ) : 0 ≤ P j := by
    have hsq : star (P j) * P j = P j := by rw [hP_star j, hP_idem j]
    rw [← hsq]; exact star_mul_self_nonneg (P j)
  have hstate_mul_P (j : κ) : Ω.state j * P j = Ω.state j := by
    apply CStarMatrix.ofMatrix.symm.injective
    rw [CStarMatrix.ofMatrix_symm_mul]
    change M j * cfc ind (M j) = M j
    rw [(hM_herm j).mul_cfc ind]
    have hcongr : cfc (fun x : ℝ ↦ x * ind x) (M j) = cfc (fun x : ℝ ↦ x) (M j) :=
      cfc_congr fun x _ ↦ by by_cases hx : x = 0 <;> simp [ind, hx]
    rw [hcongr, cfc_id' ℝ (M j) (hM_herm j).isSelfAdjoint]
  have hP_orth : Pairwise fun i j ↦ P i * P j = 0 := by
    intro i j hij
    have hM_zero : M i * M j = 0 := by
      rw [← CStarMatrix.ofMatrix_symm_mul,
        mul_eq_zero_of_nonneg_of_trace_mul_eq_zero (Ω.isDensityMatrix i).nonneg
          (Ω.isDensityMatrix j).nonneg (h hij)]
      rfl
    apply CStarMatrix.ofMatrix.symm.injective
    rw [CStarMatrix.ofMatrix_symm_mul]
    change cfc ind (M i) * cfc ind (M j) = 0
    have hL : cfc ind (M i) = cfc ginv (M i) * M i := by
      rw [(hM_herm i).cfc_mul ginv]
      exact cfc_congr fun x _ ↦ by by_cases hx : x = 0 <;> simp [ind, ginv, hx]
    have hR : cfc ind (M j) = M j * cfc ginv (M j) := by
      rw [(hM_herm j).mul_cfc ginv]
      exact cfc_congr fun x _ ↦ by by_cases hx : x = 0 <;> simp [ind, ginv, hx]
    rw [hL, hR, Matrix.mul_assoc (cfc ginv (M i)) (M i), ← Matrix.mul_assoc (M i) (M j), hM_zero,
      Matrix.zero_mul, Matrix.mul_zero]
  let Q : CStarMatrix n n ℂ := ∑ j : κ, P j
  have hQ_star : star Q = Q := by
    dsimp [Q]; rw [star_sum]; exact Finset.sum_congr rfl fun j _ ↦ hP_star j
  have hQ_idem : Q * Q = Q := by
    dsimp [Q]; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_eq_single i]
    · exact hP_idem i
    · intro j _ hji; exact hP_orth (Ne.symm hji)
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have h1Q_nonneg : 0 ≤ 1 - Q := one_sub_nonneg_of_star_eq_of_idem hQ_star hQ_idem
  let E : QuantumObservable n κ :=
    QuantumObservable.mk (fun j ↦ P j + if j = j₀ then 1 - Q else 0)
      (fun j ↦ by by_cases hj : j = j₀ <;> simp [hj, hP_nonneg, add_nonneg, h1Q_nonneg])
      (by rw [Finset.sum_add_distrib, Finset.sum_ite_eq']; simp [Q])
  have hdisc_one : povmDiscProb Ω E = 1 := by
    refine le_antisymm (povmDiscProb_mem_Icc Ω E).2 ?_
    have hge (j : κ) : 1 ≤ (CStarMatrix.trace (Ω.state j * E j)).re := by
      have hextra : 0 ≤ (CStarMatrix.trace (Ω.state j * (if j = j₀ then 1 - Q else 0))).re := by
        refine (Complex.nonneg_iff.mp (CStarMatrix.trace_mul_nonneg (Ω.isDensityMatrix j).nonneg
          ?_)).1
        by_cases hj : j = j₀ <;> simp [hj, h1Q_nonneg]
      have hexp : CStarMatrix.trace (Ω.state j * E j) =
          CStarMatrix.trace (Ω.state j) +
            CStarMatrix.trace (Ω.state j * (if j = j₀ then 1 - Q else 0)) := by
        change CStarMatrix.trace (Ω.state j * (P j + if j = j₀ then 1 - Q else 0)) = _
        rw [mul_add, trace_add, hstate_mul_P j]
      rw [hexp, (Ω.isDensityMatrix j).trace_eq_one, Complex.add_re, Complex.one_re]
      linarith
    calc (1 : ℝ) = ∑ j : κ, Ω.prob j * 1 := by simp [Ω.sum_prob_eq_one]
      _ ≤ ∑ j : κ, Ω.prob j * (CStarMatrix.trace (Ω.state j * E j)).re :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hge j) (Ω.prob_nonneg j)
      _ = povmDiscProb Ω E := rfl
  refine le_antisymm (csSup_le (bddAbove_range_povmDiscProb Ω).1 ?_) ?_
  · rintro _ ⟨F, rfl⟩; exact (povmDiscProb_mem_Icc Ω F).2
  · rw [← hdisc_one]; exact le_csSup (bddAbove_range_povmDiscProb Ω).2 ⟨E, rfl⟩

/-- For any finite subset `S` of pairwise orthogonal unit vectors, the complementary operator
$I - \sum_{i \in S} |\psi_i\rangle\langle\psi_i|$ is positive semidefinite. -/
theorem one_sub_sum_pureState_nonneg {n κ : Type*} [Fintype n] [DecidableEq n] (S : Finset κ)
    {vec : κ → n → ℂ} (hunit : ∀ i ∈ S, ∑ a : n, vec i a * star (vec i a) = 1)
    (horth : (S : Set κ).Pairwise fun i j ↦ ∑ a : n, star (vec i a) * vec j a = 0) :
    0 ≤ (1 : CStarMatrix n n ℂ) - ∑ i ∈ S, CStarMatrix.pureState (vec i) := by
  let Q : CStarMatrix n n ℂ := ∑ i ∈ S, CStarMatrix.pureState (vec i)
  have hmul (i j : κ) :
      CStarMatrix.pureState (vec i) * CStarMatrix.pureState (vec j) =
        (∑ c : n, star (vec i c) * vec j c) •
          CStarMatrix.ofMatrix (Matrix.of fun a b ↦ vec i a * star (vec j b)) := by
    ext a b
    simp only [CStarMatrix.mul_apply, CStarMatrix.pureState_apply, CStarMatrix.smul_apply,
      CStarMatrix.ofMatrix_apply, Matrix.of_apply, smul_eq_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun c _ ↦ by ring
  have hQ_star : star Q = Q := by
    dsimp [Q]; rw [star_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ext a b; simp [CStarMatrix.star_apply, mul_comm]
  have hQ_idem : Q * Q = Q := by
    dsimp [Q]; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mul_sum, Finset.sum_eq_single i]
    · rw [hmul i i]
      have hii : ∑ c : n, star (vec i c) * vec i c = 1 := by simpa [mul_comm] using hunit i hi
      rw [hii, one_smul]; rfl
    · intro j hj hji; rw [hmul i j, horth hi hj (Ne.symm hji), zero_smul]
    · intro hi'; exact (hi' hi).elim
  exact one_sub_nonneg_of_star_eq_of_idem hQ_star hQ_idem

/-- Trace of the orthogonal-complement operator
$I - \sum_{i \in S} |\psi_i\rangle\langle\psi_i|$ for unit vectors. -/
theorem trace_one_sub_sum_pureState {n κ : Type*} [Fintype n] [DecidableEq n] (S : Finset κ)
    {vec : κ → n → ℂ} (hunit : ∀ i ∈ S, ∑ a : n, vec i a * star (vec i a) = 1) :
    CStarMatrix.trace ((1 : CStarMatrix n n ℂ) - ∑ i ∈ S, CStarMatrix.pureState (vec i)) =
      (Fintype.card n : ℂ) - (S.card : ℂ) := by
  rw [trace_sub, CStarMatrix.trace_one, trace_sum]
  have hsum : ∑ i ∈ S, CStarMatrix.trace (CStarMatrix.pureState (vec i)) = (S.card : ℂ) := by
    calc ∑ i ∈ S, CStarMatrix.trace (CStarMatrix.pureState (vec i))
        = ∑ _i ∈ S, (1 : ℂ) := Finset.sum_congr rfl fun i hi ↦ by
            rw [CStarMatrix.trace_pureState, hunit i hi]
      _ = (S.card : ℂ) := by simp
  rw [hsum]

/-- Completeness relation $\sum_{i} |\psi_i\rangle\langle\psi_i| = I$ for a mutually orthogonal
unit-norm family of size $|\kappa| = |n|$. -/
theorem sum_pureState_eq_one_of_card_eq {n κ : Type*} [Fintype n] [Fintype κ] [DecidableEq n]
    {vec : κ → n → ℂ} (hunit : ∀ i : κ, ∑ a : n, vec i a * star (vec i a) = 1)
    (horth : Pairwise fun i j ↦ ∑ a : n, star (vec i a) * vec j a = 0)
    (hcard : Fintype.card κ = Fintype.card n) :
    ∑ i : κ, CStarMatrix.pureState (vec i) = 1 := by
  have hnn := one_sub_sum_pureState_nonneg Finset.univ (fun i _ ↦ hunit i)
    fun i _ j _ hij ↦ horth hij
  have htr := trace_one_sub_sum_pureState Finset.univ (vec := vec) (fun i _ ↦ hunit i)
  rw [Finset.card_univ, hcard, sub_self] at htr
  exact (sub_eq_zero.mp (eq_zero_of_nonneg_of_trace_eq_zero hnn htr)).symm

end OrthogonalDiscrimination

/-! ### 3. Post-discrimination coherence $\mathbf{C}_{\mathrm{MIO}}(\Omega)$ -/

section PostDiscCoherence

/-- Every quantum channel maps density matrices to density matrices. -/
theorem isDensityMatrix_map {m n : Type*} [Fintype m] [Fintype n]
    (Φ : QuantumChannel m n) {ρ : CStarMatrix m m ℂ} (hρ : CStarMatrix.IsDensityMatrix ρ) :
    CStarMatrix.IsDensityMatrix (Φ ρ) :=
  (CStarMatrix.isDensityMatrix_iff _).mpr
    ⟨_root_.map_nonneg Φ hρ.nonneg, (Φ.trace_map ρ).trans hρ.trace_eq_one⟩

/-- Set of bipartite maximally incoherent operations achieving optimal state discrimination
$P_{\mathrm{suc}}(\Omega)$. -/
def mioOptimalDiscSet {n κ : Type*} [Fintype n] [Fintype κ] [DecidableEq n] [DecidableEq κ]
    (Ω : StateEnsemble n κ) : Set (QuantumChannel n (κ × n)) :=
  { Φ | IsMIO Φ ∧ bipartiteChannelDiscProb Ω Φ = povmSuccessProb Ω }

/-- Definitional unfolding of `mioOptimalDiscSet`. -/
theorem mioOptimalDiscSet_def {n κ : Type*} [Fintype n] [Fintype κ] [DecidableEq n]
    [DecidableEq κ] (Ω : StateEnsemble n κ) :
    mioOptimalDiscSet Ω = { Φ | IsMIO Φ ∧ bipartiteChannelDiscProb Ω Φ = povmSuccessProb Ω } := rfl

/-- Membership characterization for `mioOptimalDiscSet`. -/
@[simp] theorem mem_mioOptimalDiscSet_iff {n κ : Type*} [Fintype n] [Fintype κ] [DecidableEq n]
    [DecidableEq κ] {Ω : StateEnsemble n κ} {Φ : QuantumChannel n (κ × n)} :
    Φ ∈ mioOptimalDiscSet Ω ↔ IsMIO Φ ∧ bipartiteChannelDiscProb Ω Φ = povmSuccessProb Ω := Iff.rfl

/-- `mioOptimalDiscSet Ω` is nonempty for every quantum state ensemble `Ω`. -/
theorem mioOptimalDiscSet_nonempty {n κ : Type*} [Fintype n] [Fintype κ] [DecidableEq n]
    [DecidableEq κ] (Ω : StateEnsemble n κ) :
    (mioOptimalDiscSet Ω).Nonempty := by
  obtain ⟨Φ, hIO, hopt⟩ := exists_bipartite_isIO_eq_povmSuccessProb Ω
  exact ⟨Φ, hIO.isMIO, hopt⟩

/-- Average post-measurement robustness of coherence
$\sum_{j} p_j C_R(\mathrm{Tr}_B[\Phi(\rho_j)])$ on the residual quantum register. -/
def postDiscCoherenceObj {n κ : Type*} [Fintype n] [Fintype κ] [DecidableEq n]
    (Ω : StateEnsemble n κ) (Φ : QuantumChannel n (κ × n)) : ℝ :=
  ∑ j : κ, Ω.prob j *
    robustnessOfCoherence (QuantumChannel.partialTraceLeft κ n (Φ (Ω.state j)))

/-- Definitional unfolding of `postDiscCoherenceObj`. -/
theorem postDiscCoherenceObj_def {n κ : Type*} [Fintype n] [Fintype κ] [DecidableEq n]
    (Ω : StateEnsemble n κ) (Φ : QuantumChannel n (κ × n)) :
    postDiscCoherenceObj Ω Φ =
      ∑ j : κ, Ω.prob j *
        robustnessOfCoherence (QuantumChannel.partialTraceLeft κ n (Φ (Ω.state j))) := rfl

/-- Nonnegativity of `postDiscCoherenceObj Ω Φ`. -/
theorem postDiscCoherenceObj_nonneg {n κ : Type*} [Fintype n] [Fintype κ] [DecidableEq n]
    (Ω : StateEnsemble n κ) (Φ : QuantumChannel n (κ × n)) :
    0 ≤ postDiscCoherenceObj Ω Φ :=
  Finset.sum_nonneg fun j _ ↦ mul_nonneg (Ω.prob_nonneg j) (robustnessOfCoherence_nonneg _)

/-- Dimension upper bound `postDiscCoherenceObj Ω Φ ≤ d - 1`. -/
theorem postDiscCoherenceObj_le_card_sub_one {n κ : Type*} [Fintype n] [Fintype κ] [DecidableEq n]
    (Ω : StateEnsemble n κ) (Φ : QuantumChannel n (κ × n)) :
    postDiscCoherenceObj Ω Φ ≤ (Fintype.card n : ℝ) - 1 := by
  calc postDiscCoherenceObj Ω Φ
      ≤ ∑ j : κ, Ω.prob j * ((Fintype.card n : ℝ) - 1) :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
          (robustnessOfCoherence_le_card_sub_one
            (isDensityMatrix_map (QuantumChannel.partialTraceLeft κ n)
              (isDensityMatrix_map Φ (Ω.isDensityMatrix j))))
          (Ω.prob_nonneg j)
    _ = (∑ j : κ, Ω.prob j) * ((Fintype.card n : ℝ) - 1) := (Finset.sum_mul _ _ _).symm
    _ = (Fintype.card n : ℝ) - 1 := by rw [Ω.sum_prob_eq_one, one_mul]

/-- The image `postDiscCoherenceObj Ω '' mioOptimalDiscSet Ω` is bounded above. -/
theorem bddAbove_postDiscCoherenceObj {n κ : Type*} [Fintype n] [Fintype κ] [DecidableEq n]
    [DecidableEq κ] (Ω : StateEnsemble n κ) :
    BddAbove (postDiscCoherenceObj Ω '' mioOptimalDiscSet Ω) :=
  ⟨(Fintype.card n : ℝ) - 1, by
    rintro _ ⟨Φ, _, rfl⟩; exact postDiscCoherenceObj_le_card_sub_one Ω Φ⟩

/-- Optimal average post-discrimination robustness $\eta(\Omega)$ over `mioOptimalDiscSet Ω`. -/
def postDiscCoherenceEta {n κ : Type*} [Fintype n] [Fintype κ] [DecidableEq n] [DecidableEq κ]
    (Ω : StateEnsemble n κ) : ℝ :=
  sSup (postDiscCoherenceObj Ω '' mioOptimalDiscSet Ω)

/-- Definitional unfolding of `postDiscCoherenceEta`. -/
theorem postDiscCoherenceEta_def {n κ : Type*} [Fintype n] [Fintype κ] [DecidableEq n]
    [DecidableEq κ] (Ω : StateEnsemble n κ) :
    postDiscCoherenceEta Ω = sSup (postDiscCoherenceObj Ω '' mioOptimalDiscSet Ω) := rfl

/-- Every optimal MIO discrimination channel bounds `postDiscCoherenceEta Ω` from below. -/
theorem le_postDiscCoherenceEta_of_mem {n κ : Type*} [Fintype n] [Fintype κ] [DecidableEq n]
    [DecidableEq κ] {Ω : StateEnsemble n κ} {Φ : QuantumChannel n (κ × n)}
    (hΦ : Φ ∈ mioOptimalDiscSet Ω) :
    postDiscCoherenceObj Ω Φ ≤ postDiscCoherenceEta Ω :=
  le_csSup (bddAbove_postDiscCoherenceObj Ω) ⟨Φ, hΦ, rfl⟩

/-- Nonnegativity of `postDiscCoherenceEta Ω`. -/
theorem postDiscCoherenceEta_nonneg {n κ : Type*} [Fintype n] [Fintype κ] [DecidableEq n]
    [DecidableEq κ] (Ω : StateEnsemble n κ) :
    0 ≤ postDiscCoherenceEta Ω := by
  obtain ⟨Φ, hΦ⟩ := mioOptimalDiscSet_nonempty Ω
  exact (postDiscCoherenceObj_nonneg Ω Φ).trans (le_postDiscCoherenceEta_of_mem hΦ)

/-- Post-discrimination coherence $\mathbf{C}_{\mathrm{MIO}}(\Omega) = \log_2(1 + \eta(\Omega))$
under maximally incoherent operations. -/
def postDiscCoherence {n κ : Type*} [Fintype n] [Fintype κ] [DecidableEq n] [DecidableEq κ]
    (Ω : StateEnsemble n κ) : ℝ :=
  Real.logb 2 (1 + postDiscCoherenceEta Ω)

/-- Definitional unfolding of `postDiscCoherence`. -/
theorem postDiscCoherence_def {n κ : Type*} [Fintype n] [Fintype κ] [DecidableEq n]
    [DecidableEq κ] (Ω : StateEnsemble n κ) :
    postDiscCoherence Ω = Real.logb 2 (1 + postDiscCoherenceEta Ω) := rfl

/-- Nonnegativity of post-discrimination coherence $\mathbf{C}_{\mathrm{MIO}}(\Omega) \ge 0$. -/
theorem postDiscCoherence_nonneg {n κ : Type*} [Fintype n] [Fintype κ] [DecidableEq n]
    [DecidableEq κ] (Ω : StateEnsemble n κ) :
    0 ≤ postDiscCoherence Ω :=
  Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (by linarith [postDiscCoherenceEta_nonneg Ω])

end PostDiscCoherence

/-! ### 4. Bipartite unit-outcome factorization and $C_{\max}$ representation -/

section ClassicalQuantumFactorization

private lemma trace_mul_stdBasis_kronecker_one {n κ : Type*} [Fintype n] [Fintype κ]
    [DecidableEq n] [DecidableEq κ] (ω : CStarMatrix (κ × n) (κ × n) ℂ) (j : κ) :
    CStarMatrix.trace (ω *
      CStarMatrix.ofMatrix (CStarMatrix.ofMatrix.symm (CStarMatrix.stdBasis j j) ⊗ₖ 1)) =
      ∑ a : n, ω (j, a) (j, a) := by
  rw [CStarMatrix.trace_def, Matrix.trace]
  simp only [CStarMatrix.ofMatrix_symm_apply, Matrix.diag_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single j]
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [CStarMatrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hba; simp [hba]
      · intro ha; exact (ha (Finset.mem_univ a)).elim
    · intro q _ hqj; exact Finset.sum_eq_zero fun b _ ↦ by simp [Ne.symm hqj]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  · intro q _ hqj; refine Finset.sum_eq_zero fun a _ ↦ ?_
    rw [CStarMatrix.mul_apply, Fintype.sum_prod_type]
    exact Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun b _ ↦ by simp [Ne.symm hqj]
  · intro hj; exact (hj (Finset.mem_univ j)).elim

private lemma entry_eq_zero_of_nonneg_of_diag_re_eq_zero {ι : Type*} [Fintype ι]
    {M : CStarMatrix ι ι ℂ} (hM : 0 ≤ M) {p : ι} (hp : (M p p).re = 0) (r : ι) :
    M p r = 0 ∧ M r p = 0 := by
  obtain ⟨R, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM
  have hsum : ∑ s : ι, Complex.normSq (R s p) = 0 := by
    have hre : ((star R * R) p p).re = ∑ s : ι, Complex.normSq (R s p) := by
      change (∑ s : ι, star (R s p) * R s p).re = _
      simp only [Complex.re_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
    exact hre.symm.trans hp
  have hcol (s : ι) : R s p = 0 :=
    Complex.normSq_eq_zero.mp <|
      (Finset.sum_eq_zero_iff_of_nonneg fun t _ ↦ Complex.normSq_nonneg (R t p)).mp
        hsum s (Finset.mem_univ s)
  exact ⟨show ∑ s : ι, star (R s p) * R s r = 0 from Finset.sum_eq_zero fun s _ ↦ by simp [hcol s],
    show ∑ s : ι, star (R s r) * R s p = 0 from Finset.sum_eq_zero fun s _ ↦ by simp [hcol s]⟩

/-- If a bipartite density matrix $\omega \in \mathcal{D}(\mathcal{H}_\kappa \otimes \mathcal{H}_n)$
gives outcome $j$ with unit probability $\mathrm{Re}\,\mathrm{Tr}(\omega (|j\rangle\langle j|
\otimes I)) = 1$, then $\omega = |j\rangle\langle j| \otimes \mathrm{Tr}_1(\omega)$. -/
theorem eq_stdBasis_kronecker_partialTraceLeft_of_trace_eq_one {n κ : Type*} [Fintype n]
    [Fintype κ] [DecidableEq n] [DecidableEq κ] {ω : CStarMatrix (κ × n) (κ × n) ℂ}
    (hω : CStarMatrix.IsDensityMatrix ω) {j : κ}
    (htr : (CStarMatrix.trace (ω *
      CStarMatrix.ofMatrix (CStarMatrix.ofMatrix.symm (CStarMatrix.stdBasis j j) ⊗ₖ 1))).re = 1) :
    ω = CStarMatrix.ofMatrix
      (CStarMatrix.ofMatrix.symm (CStarMatrix.stdBasis j j) ⊗ₖ
        CStarMatrix.ofMatrix.symm (QuantumChannel.partialTraceLeft κ n ω)) := by
  rw [trace_mul_stdBasis_kronecker_one, Complex.re_sum] at htr
  have htot : ∑ q : κ, ∑ a : n, (ω (q, a) (q, a)).re = 1 := by
    have h := congrArg Complex.re hω.trace_eq_one
    rw [CStarMatrix.trace_def, Matrix.trace, Fintype.sum_prod_type] at h
    simpa [Complex.re_sum] using h
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), htr] at htot
  have herase : ∑ q ∈ Finset.univ.erase j, ∑ a : n, (ω (q, a) (q, a)).re = 0 := by linarith
  have hdiag_zero (q : κ) (hq : q ≠ j) (a : n) : (ω (q, a) (q, a)).re = 0 := by
    have hq_sum := (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦
      Finset.sum_nonneg fun b _ ↦ diag_re_nonneg_of_nonneg hω.nonneg (r, b)).mp
        herase q (Finset.mem_erase.mpr ⟨hq, Finset.mem_univ q⟩)
    exact (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦
      diag_re_nonneg_of_nonneg hω.nonneg (q, b)).mp hq_sum a (Finset.mem_univ a)
  have hpt (a b : n) : ∑ q : κ, ω (q, a) (q, b) = ω (j, a) (j, b) := by
    rw [Finset.sum_eq_single j]
    · intro q _ hqj
      exact (entry_eq_zero_of_nonneg_of_diag_re_eq_zero hω.nonneg (hdiag_zero q hqj a) (q, b)).1
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  ext ⟨q₁, a₁⟩ ⟨q₂, a₂⟩
  change ω (q₁, a₁) (q₂, a₂) =
    CStarMatrix.stdBasis j j q₁ q₂ * QuantumChannel.partialTraceLeft κ n ω a₁ a₂
  rw [QuantumChannel.partialTraceLeft_apply, CStarMatrix.partialTraceLeftCP_apply, hpt a₁ a₂,
    CStarMatrix.stdBasis_apply]
  by_cases h1 : q₁ = j <;> by_cases h2 : q₂ = j
  · subst h1 h2; simp
  · simp only [Ne.symm h2, and_false, ↓reduceIte, zero_mul]
    exact (entry_eq_zero_of_nonneg_of_diag_re_eq_zero hω.nonneg (hdiag_zero q₂ h2 a₂) (q₁, a₁)).2
  · simp only [Ne.symm h1, false_and, ↓reduceIte, zero_mul]
    exact (entry_eq_zero_of_nonneg_of_diag_re_eq_zero hω.nonneg (hdiag_zero q₁ h1 a₁) (q₂, a₂)).1
  · simp only [Ne.symm h1, false_and, ↓reduceIte, zero_mul]
    exact (entry_eq_zero_of_nonneg_of_diag_re_eq_zero hω.nonneg (hdiag_zero q₁ h1 a₁) (q₂, a₂)).1

private lemma trace_outcome_le_one {n κ : Type*} [Fintype n] [Fintype κ] [DecidableEq n]
    [DecidableEq κ] {ω : CStarMatrix (κ × n) (κ × n) ℂ} (hω : CStarMatrix.IsDensityMatrix ω)
    (j : κ) :
    (CStarMatrix.trace (ω *
      CStarMatrix.ofMatrix (CStarMatrix.ofMatrix.symm (CStarMatrix.stdBasis j j) ⊗ₖ 1))).re
      ≤ 1 := by
  rw [trace_mul_stdBasis_kronecker_one, Complex.re_sum]
  have htot : ∑ q : κ, ∑ a : n, (ω (q, a) (q, a)).re = 1 := by
    have h := congrArg Complex.re hω.trace_eq_one
    rw [CStarMatrix.trace_def, Matrix.trace, Fintype.sum_prod_type] at h
    simpa [Complex.re_sum] using h
  rw [← htot]
  exact Finset.single_le_sum
    (fun q _ ↦ Finset.sum_nonneg fun a _ ↦ diag_re_nonneg_of_nonneg hω.nonneg (q, a))
    (Finset.mem_univ j)

/-- For a mutually orthogonal ensemble $\Omega$ and any optimal MIO discrimination channel
$\Phi \in \mathrm{mioOptimalDiscSet}(\Omega)$, every state $\rho_j$ with positive prior probability
$p_j > 0$ factors under $\Phi$ as $|j\rangle\langle j| \otimes \mathrm{Tr}_B[\Phi(\rho_j)]$. -/
theorem mem_mioOptimalDiscSet_factorization {n κ : Type*} [Fintype n] [Fintype κ]
    [DecidableEq n] [DecidableEq κ] {Ω : StateEnsemble n κ} (horth : Ω.IsMutuallyOrthogonal)
    {Φ : QuantumChannel n (κ × n)} (hΦ : Φ ∈ mioOptimalDiscSet Ω) {j : κ} (hp : 0 < Ω.prob j) :
    Φ (Ω.state j) = CStarMatrix.ofMatrix
      (CStarMatrix.ofMatrix.symm (CStarMatrix.stdBasis j j) ⊗ₖ
        CStarMatrix.ofMatrix.symm (QuantumChannel.partialTraceLeft κ n (Φ (Ω.state j)))) := by
  have hdisc1 : bipartiteChannelDiscProb Ω Φ = 1 :=
    hΦ.2.trans (povmSuccessProb_eq_one_of_isMutuallyOrthogonal horth)
  let r (q : κ) : ℝ :=
    (CStarMatrix.trace (Φ (Ω.state q) *
      CStarMatrix.ofMatrix (CStarMatrix.ofMatrix.symm (CStarMatrix.stdBasis q q) ⊗ₖ 1))).re
  have hr_le (q : κ) : r q ≤ 1 :=
    trace_outcome_le_one (isDensityMatrix_map Φ (Ω.isDensityMatrix q)) q
  have hdiff_zero : ∑ q : κ, Ω.prob q * (1 - r q) = 0 := by
    calc ∑ q : κ, Ω.prob q * (1 - r q)
        = (∑ q : κ, Ω.prob q) - bipartiteChannelDiscProb Ω Φ := by
          simp only [bipartiteChannelDiscProb_def, mul_sub, mul_one, Finset.sum_sub_distrib, r]
      _ = 0 := by rw [Ω.sum_prob_eq_one, hdisc1, sub_self]
  have hj_zero := (Finset.sum_eq_zero_iff_of_nonneg fun q _ ↦
    mul_nonneg (Ω.prob_nonneg q) (sub_nonneg.mpr (hr_le q))).mp hdiff_zero j (Finset.mem_univ j)
  have hrj : r j = 1 := by
    have hsub0 : 1 - r j = 0 := (mul_eq_zero.mp hj_zero).resolve_left (ne_of_gt hp)
    linarith
  exact eq_stdBasis_kronecker_partialTraceLeft_of_trace_eq_one
    (isDensityMatrix_map Φ (Ω.isDensityMatrix j)) hrj

/-- For any mutually orthogonal ensemble $\Omega$ and any optimal MIO discrimination channel
$\Phi \in \mathrm{mioOptimalDiscSet}(\Omega)$,
$$\log_2\big(1 + \sum_j p_j C_R(\sigma_j)\big) = C_{\max}(\Phi(\hat{\omega})).$$ -/
theorem postDiscCoherence_obj_eq_maxRelEntropyCoherence {n κ : Type*} [Fintype n] [Fintype κ]
    [DecidableEq n] [DecidableEq κ] {Ω : StateEnsemble n κ} (horth : Ω.IsMutuallyOrthogonal)
    {Φ : QuantumChannel n (κ × n)} (hΦ : Φ ∈ mioOptimalDiscSet Ω) :
    Real.logb 2 (1 + postDiscCoherenceObj Ω Φ) = maxRelEntropyCoherence (Φ Ω.averageState) := by
  let σ (j : κ) : CStarMatrix n n ℂ := QuantumChannel.partialTraceLeft κ n (Φ (Ω.state j))
  have hσ (j : κ) : CStarMatrix.IsDensityMatrix (σ j) :=
    isDensityMatrix_map (QuantumChannel.partialTraceLeft κ n)
      (isDensityMatrix_map Φ (Ω.isDensityMatrix j))
  have hsmul (r : ℝ) (X : CStarMatrix n n ℂ) : Φ (r • X) = r • Φ X := by
    change Φ ((r : ℂ) • X) = (r : ℂ) • Φ X
    exact map_smul Φ (r : ℂ) X
  have havg : Φ Ω.averageState =
      ∑ j : κ, Ω.prob j • CStarMatrix.ofMatrix
        (CStarMatrix.ofMatrix.symm (CStarMatrix.stdBasis j j) ⊗ₖ
          CStarMatrix.ofMatrix.symm (σ j)) := by
    rw [StateEnsemble.averageState_def, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hsmul]
    rcases (Ω.prob_nonneg j).eq_or_lt with hp0 | hp_pos
    · simp [← hp0]
    · rw [mem_mioOptimalDiscSet_factorization horth hΦ hp_pos]
  rw [maxRelEntropyCoherence_eq_log_two_one_add
      (isDensityMatrix_map Φ Ω.isDensityMatrix_averageState),
    havg, robustnessOfCoherence_cq_sum Ω.prob Ω.prob_nonneg Ω.sum_prob_eq_one σ hσ]
  rfl

/-- If an optimal MIO discrimination channel $\Phi$ attains the supremum defining
$\mathbf{C}_{\mathrm{MIO}}(\Omega)$ on a mutually orthogonal ensemble $\Omega$, then
$\mathbf{C}_{\mathrm{MIO}}(\Omega) = C_{\max}(\Phi(\hat{\omega}))$. -/
theorem postDiscCoherence_eq_maxRelEntropyCoherence_of_achieves {n κ : Type*} [Fintype n]
    [Fintype κ] [DecidableEq n] [DecidableEq κ] {Ω : StateEnsemble n κ}
    (horth : Ω.IsMutuallyOrthogonal) {Φ : QuantumChannel n (κ × n)}
    (hΦ : Φ ∈ mioOptimalDiscSet Ω) (hach : postDiscCoherenceObj Ω Φ = postDiscCoherenceEta Ω) :
    postDiscCoherence Ω = maxRelEntropyCoherence (Φ Ω.averageState) := by
  rw [postDiscCoherence_def, ← hach, postDiscCoherence_obj_eq_maxRelEntropyCoherence horth hΦ]

/-- For every mutually orthogonal quantum state ensemble $\Omega$, post-discrimination coherence is
bounded above by the maximum relative entropy of coherence of the average state:
$\mathbf{C}_{\mathrm{MIO}}(\Omega) \le C_{\max}(\hat{\omega})$. -/
theorem postDiscCoherence_le_maxRelEntropyCoherence_averageState {n κ : Type*} [Fintype n]
    [Fintype κ] [DecidableEq n] [DecidableEq κ] {Ω : StateEnsemble n κ}
    (horth : Ω.IsMutuallyOrthogonal) :
    postDiscCoherence Ω ≤ maxRelEntropyCoherence Ω.averageState := by
  have heta_le : postDiscCoherenceEta Ω ≤ robustnessOfCoherence Ω.averageState := by
    refine csSup_le ((mioOptimalDiscSet_nonempty Ω).image _) ?_
    rintro _ ⟨Φ, hΦ, rfl⟩
    have hobj := postDiscCoherence_obj_eq_maxRelEntropyCoherence horth hΦ
    rw [maxRelEntropyCoherence_eq_log_two_one_add
      (isDensityMatrix_map Φ Ω.isDensityMatrix_averageState)] at hobj
    have h1 : 0 < 1 + postDiscCoherenceObj Ω Φ := by linarith [postDiscCoherenceObj_nonneg Ω Φ]
    have h2 : 0 < 1 + robustnessOfCoherence (Φ Ω.averageState) := by
      linarith [robustnessOfCoherence_nonneg (Φ Ω.averageState)]
    have hrpow := congrArg ((2 : ℝ) ^ ·) hobj
    rw [Real.rpow_logb (by norm_num) (by norm_num) h1,
      Real.rpow_logb (by norm_num) (by norm_num) h2] at hrpow
    linarith [robustnessOfCoherence_map_le_of_isMIO hΦ.1 Ω.isDensityMatrix_averageState]
  rw [postDiscCoherence_def,
    maxRelEntropyCoherence_eq_log_two_one_add Ω.isDensityMatrix_averageState]
  exact Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (by linarith [postDiscCoherenceEta_nonneg Ω]) (by linarith)

end ClassicalQuantumFactorization

end Papers.arxiv_2404_14323
