module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohabat Tarkeshian, "On the geometry of
   exponential random graphs and applications", arXiv:2404.09680,
   https://arxiv.org/abs/2404.09680. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_09680.Defs
import PaperLib.Analysis.Complex.HalfPlaneStability.JumpSystem
import PaperLib.Analysis.Complex.HalfPlaneStability.Preservers
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-!
# Section 5: Lorentzian Markov Random Graphs

This module formalizes Section 5 (`\label{sec:lorentzian_markov_random_graphs}`,
`extensions--ergms.tex`, lines 303–367) of Mohabat Tarkeshian, *On the geometry of exponential
random graphs and applications* (`arXiv:2404.09680`):

- **Definition 5.1**: Normalized polynomial coefficients `normalizedCoeff` and
  support `normalizedSupport`, with `normalizedSupport_eq_support`.
- **Definition 5.2**: M-convexity (`IsMConvex`) and the symmetric exchange
  property (`IsSymmetricMConvex`, `IsSymmetricMConvex.isMConvex`).
- **Definition 5.3**: Lorentzian polynomials (`MvPolynomial.IsLorentzian`).
- **Definition 5.4**: Homogenized generating polynomials
  (`homogenizedGeneratingPoly`, `eval_homogenizedGeneratingPoly_of_ne_zero`) and Lorentzian
  probability distributions (`IsLorentzianDist`).
- **Proposition 5.5** (`\label{prop:bhstableimplieslorentzian}`, Brändén–Huh Proposition 4.24):
  Every homogeneous real-stable polynomial with nonnegative coefficients is Lorentzian
  (`isLorentzian_of_isRealStable_of_isHomogeneous`), and every strongly Rayleigh probability
  distribution is Lorentzian (`IsStronglyRayleigh.isLorentzianDist`).
- **Proposition 5.6**: The cubic edge-triangle Markov
  random graph on `K_3` is Lorentzian if and only if `β ≤ 0`
  (`isLorentzianDist_cubicMarkov_edgeTriangle_iff`).
- **Proposition 5.7**: The cubic Markov random graph on `K_3` is
  Lorentzian if and only if `β_2 ≤ 0` and `β ≤ 0` (`isLorentzianDist_cubicMarkov_iff`).
-/

public section

open Finset SimpleGraph MvPolynomial

namespace Papers.arxiv_2404_09680

/-! ### 1. Definitions 5.1–5.4: Support, M-Convexity, and Lorentzian Distributions -/

section LorentzianDefinitions

variable {I E : Type*}

/-- **Definition 5.1** (`\label{def:supp}`, lines 310–314): The normalized coefficient `c_α` of a
polynomial `f = ∑_{α ∈ ℕ^n} (c_α / α!) z^α`, where `α! = ∏_i α_i!`. -/
noncomputable def normalizedCoeff (f : MvPolynomial I ℝ) (α : I →₀ ℕ) : ℝ :=
  f.coeff α * (α.prod fun _ k ↦ (k.factorial : ℝ))

@[simp]
theorem normalizedCoeff_apply (f : MvPolynomial I ℝ) (α : I →₀ ℕ) :
    normalizedCoeff f α = f.coeff α * (α.prod fun _ k ↦ (k.factorial : ℝ)) := by rfl

/-- **Definition 5.1** (`\label{def:supp}`, lines 310–314): The support
`supp(f) := {α ∈ ℕ^n : c_α ≠ 0}` of a polynomial `f`. -/
def normalizedSupport (f : MvPolynomial I ℝ) : Set (I →₀ ℕ) :=
  {α | normalizedCoeff f α ≠ 0}

@[simp]
theorem mem_normalizedSupport_iff (f : MvPolynomial I ℝ) (α : I →₀ ℕ) :
    α ∈ normalizedSupport f ↔ normalizedCoeff f α ≠ 0 := by rfl

theorem normalizedSupport_eq_support (f : MvPolynomial I ℝ) :
    normalizedSupport f = (f.support : Set (I →₀ ℕ)) := by
  ext α
  rw [mem_normalizedSupport_iff, normalizedCoeff_apply, Finset.mem_coe, mem_support_iff]
  have hfact : (α.prod fun _ k ↦ (k.factorial : ℝ)) ≠ 0 := by
    rw [Finsupp.prod]
    exact prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  exact mul_ne_zero_iff_right hfact

/-- **Definition 5.2(2)** (`\label{def:Mconvex}`, lines 322–323): The symmetric exchange property
for a subset `J ⊆ ℕ^I`: for any `α, β ∈ J` and `i : I` with `α_i > β_i`, there is some `j : I`
such that `α_j < β_j`, `α - e_i + e_j ∈ J`, and `β - e_j + e_i ∈ J`. -/
def IsSymmetricMConvex (J : Set (I →₀ ℕ)) : Prop :=
  ∀ α ∈ J, ∀ β ∈ J, ∀ i : I, β i < α i →
    ∃ j : I, α j < β j ∧
      α - Finsupp.single i 1 + Finsupp.single j 1 ∈ J ∧
      β - Finsupp.single j 1 + Finsupp.single i 1 ∈ J

theorem isSymmetricMConvex_iff {J : Set (I →₀ ℕ)} :
    IsSymmetricMConvex J ↔
      ∀ α ∈ J, ∀ β ∈ J, ∀ i : I, β i < α i →
        ∃ j : I, α j < β j ∧
          α - Finsupp.single i 1 + Finsupp.single j 1 ∈ J ∧
          β - Finsupp.single j 1 + Finsupp.single i 1 ∈ J := by rfl

theorem IsSymmetricMConvex.isMConvex {J : Set (I →₀ ℕ)} (h : IsSymmetricMConvex J) :
    IsMConvex J := by
  rw [isMConvex_iff]
  intro α hα β hβ i hi
  obtain ⟨j, hj, h1, _⟩ := h α hα β hβ i hi
  exact ⟨j, hj, h1⟩

private noncomputable def setFinsupp (S : Finset E) : E →₀ ℕ :=
  ∑ e ∈ S, Finsupp.single e 1

private lemma setFinsupp_apply [DecidableEq E] (S : Finset E) (e : E) :
    setFinsupp S e = if e ∈ S then 1 else 0 := by
  unfold setFinsupp
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, Finsupp.add_apply, ih, Finsupp.single_apply]
    by_cases h : a = e
    · subst h; simp [ha]
    · simp [h, Ne.symm h]

private lemma setFinsupp_insert [DecidableEq E] {e : E} {S : Finset E} (he : e ∉ S) :
    setFinsupp (insert e S) = Finsupp.single e 1 + setFinsupp S := by
  unfold setFinsupp; exact sum_insert he

private lemma setMonomial_eq_monomial (S : Finset E) :
    setMonomial S = monomial (setFinsupp S) (1 : ℝ) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have h0 : setFinsupp (∅ : Finset E) = 0 := sum_empty
    rw [setMonomial_empty, h0, monomial_zero', C_1]
  | insert a s ha ih =>
    rw [setMonomial_insert ha, setFinsupp_insert ha, ih, X, monomial_mul_monomial, one_mul]

private lemma totalDegree_setMonomial_le (S : Finset E) :
    (setMonomial S).totalDegree ≤ S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [setMonomial_insert ha, card_insert_of_notMem ha]
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X]
    omega

private lemma totalDegree_sum_le {α : Type*} (s : Finset α) (f : α → MvPolynomial E ℝ) (n : ℕ)
    (h : ∀ a ∈ s, (f a).totalDegree ≤ n) :
    (∑ a ∈ s, f a).totalDegree ≤ n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact (totalDegree_add _ _).trans
      (max_le (h a (mem_insert_self a s)) (ih fun b hb ↦ h b (mem_insert_of_mem hb)))

private lemma totalDegree_generatingPoly_le [Fintype E] (P : Finset E → ℝ) :
    (generatingPoly P).totalDegree ≤ Fintype.card E := by
  rw [generatingPoly_def]
  refine totalDegree_sum_le univ _ _ fun S _ ↦ ?_
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  exact (totalDegree_setMonomial_le S).trans (card_le_univ S)

private lemma coeff_generatingPoly_nonneg [Fintype E] {P : Finset E → ℝ}
    (hP : ∀ S, 0 ≤ P S) (m : E →₀ ℕ) :
    0 ≤ (generatingPoly P).coeff m := by
  classical
  rw [generatingPoly_def, coeff_sum]
  refine sum_nonneg fun S _ ↦ ?_
  rw [coeff_C_mul, setMonomial_eq_monomial, coeff_monomial]
  split_ifs
  · simpa using hP S
  · simp

/-- **Definition 5.4** (`\label{def:lorentzprob}`, lines 335–338):
For `z ≠ 0`, `h_P(z, x_1, …, x_n) = z^n g_P(x_1 / z, …, x_n / z)`. -/
theorem eval_homogenizedGeneratingPoly_of_ne_zero [Fintype E] (P : Finset E → ℝ)
    (x : E → ℝ) {z : ℝ} (hz : z ≠ 0) :
    eval (Option.elim' z x) (homogenizedGeneratingPoly P) =
      z ^ Fintype.card E * eval (fun e ↦ x e / z) (generatingPoly P) := by
  rw [homogenizedGeneratingPoly_def]
  exact eval_optionHomogenize_of_ne_zero (totalDegree_generatingPoly_le P) x hz

end LorentzianDefinitions

/-! ### 2. Proposition 5.5: Strongly Rayleigh Implies Lorentzian -/

section StronglyRayleighImpliesLorentzian

variable {I E : Type*}

private lemma isRealStable_iff_eq_zero_or_isHalfPlaneStable (f : MvPolynomial I ℝ) :
    f.IsRealStable ↔ f = 0 ∨ (f.map (algebraMap ℝ ℂ)).IsHalfPlaneStable := by
  rw [isRealStable_iff, isHalfPlaneStable_iff_forall]
  refine or_congr Iff.rfl (forall_congr' fun z ↦ imp_congr_right fun _ ↦ ?_)
  rw [eval_map, aeval_def]

private lemma iterPDeriv_eq_multiPDeriv (α : I →₀ ℕ) (f : MvPolynomial I ℝ) :
    iterPDeriv α f = multiPDeriv α f := by
  induction f using MvPolynomial.induction_on' with
  | monomial m a =>
    rw [iterPDeriv_monomial, multiPDeriv_monomial]
    congr 1
    rw [nsmul_eq_mul, mul_comm, Finsupp.prod, Finsupp.prod, Nat.cast_prod]
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq]

private lemma map_multiPDeriv (α : I →₀ ℕ) (f : MvPolynomial I ℝ) :
    (multiPDeriv α f).map (algebraMap ℝ ℂ) = multiPDeriv α (f.map (algebraMap ℝ ℂ)) := by
  ext m
  rw [coeff_map, coeff_multiPDeriv, coeff_multiPDeriv, coeff_map, map_nsmul]

private lemma IsRealStable.iterPDeriv {f : MvPolynomial I ℝ} (hf : f.IsRealStable)
    (α : I →₀ ℕ) : (_root_.MvPolynomial.iterPDeriv α f).IsRealStable := by
  rw [iterPDeriv_eq_multiPDeriv, isRealStable_iff_eq_zero_or_isHalfPlaneStable]
  rw [isRealStable_iff_eq_zero_or_isHalfPlaneStable] at hf
  rcases hf with rfl | hf
  · left; exact map_zero _
  · rw [map_multiPDeriv]
    rcases hf.multiPDeriv_eq_zero_or_isHalfPlaneStable α with h0 | hstab
    · left
      rw [← map_multiPDeriv] at h0
      exact map_injective (algebraMap ℝ ℂ) (RingHom.injective _) (by simpa using h0)
    · exact Or.inr hstab

private lemma coeff_iterPDeriv_nonneg {f : MvPolynomial I ℝ} (hnn : ∀ m, 0 ≤ f.coeff m)
    (α m : I →₀ ℕ) : 0 ≤ (iterPDeriv α f).coeff m := by
  rw [iterPDeriv_eq_multiPDeriv, coeff_multiPDeriv]
  exact nsmul_nonneg (hnn (m + α)) _

private lemma pderiv_pderiv_eq_C_scalarHessian {q : MvPolynomial I ℝ}
    (hq : q.IsHomogeneous 2) (i j : I) :
    pderiv i (pderiv j q) = C (scalarHessian q i j) := by
  classical
  have hh : (pderiv i (pderiv j q)).IsHomogeneous 0 :=
    (hq.pderiv (i := j)).pderiv (i := i)
  ext m
  rw [coeff_C, scalarHessian_apply, constantCoeff_eq]
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · obtain ⟨k, hk⟩ := Finsupp.ne_iff.mp hm
    have hdeg : m.degree ≠ 0 := by
      have hk_mem : k ∈ m.support := Finsupp.mem_support_iff.mpr hk
      have hpos : 0 < m.sum fun _ n ↦ n :=
        Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨k, hk_mem, Nat.pos_of_ne_zero hk⟩
      exact hpos.ne'
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm hm, hh.coeff_eq_zero hdeg]

private lemma two_mul_aeval_eq_sum_scalarHessian [Fintype I] {q : MvPolynomial I ℝ}
    (hq : q.IsHomogeneous 2) (z : I → ℂ) :
    2 * aeval z q = ∑ i : I, ∑ j : I, z i * z j * ((scalarHessian q i j : ℝ) : ℂ) := by
  have heuler := congrArg (aeval z) (sum_X_mul_X_mul_pderiv_pderiv_eq hq)
  simp only [Nat.add_one_sub_one, mul_one, two_smul, map_add, map_sum] at heuler
  rw [two_mul, ← heuler]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  rw [pderiv_pderiv_eq_C_scalarHessian hq i j, map_mul, map_mul, aeval_X, aeval_X, aeval_C]
  rfl

private lemma two_mul_eval_eq_sum_scalarHessian [Fintype I] {q : MvPolynomial I ℝ}
    (hq : q.IsHomogeneous 2) (x : I → ℝ) :
    2 * eval x q = ∑ i : I, ∑ j : I, x i * x j * scalarHessian q i j := by
  have heuler := congrArg (eval x) (sum_X_mul_X_mul_pderiv_pderiv_eq hq)
  simp only [Nat.add_one_sub_one, mul_one, two_smul, map_add, map_sum] at heuler
  rw [two_mul, ← heuler]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  rw [pderiv_pderiv_eq_C_scalarHessian hq i j, map_mul, map_mul, eval_X, eval_X, eval_C]

private lemma eval_one_pderiv_eq_sum_scalarHessian [Fintype I] {q : MvPolynomial I ℝ}
    (hq : q.IsHomogeneous 2) (j : I) :
    eval (fun _ : I ↦ (1 : ℝ)) (pderiv j q) = ∑ i : I, scalarHessian q i j := by
  have hj : (pderiv j q).IsHomogeneous 1 := hq.pderiv (i := j)
  have heuler := congrArg (eval (fun _ : I ↦ (1 : ℝ))) (sum_X_mul_pderiv_eq hj)
  simp only [one_smul, map_sum] at heuler
  rw [← heuler]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [pderiv_pderiv_eq_C_scalarHessian hq i j, map_mul, eval_X, eval_C, one_mul]

private lemma aeval_add_const_of_isHomogeneous_two [Fintype I] {q : MvPolynomial I ℝ}
    (hq : q.IsHomogeneous 2) (w : I → ℝ) (t : ℂ) :
    aeval (fun i ↦ (w i : ℂ) + t) q =
      (eval w q : ℂ) +
        t * (∑ i : I, (eval (fun _ : I ↦ (1 : ℝ)) (pderiv i q) : ℂ) * (w i : ℂ)) +
        t ^ 2 * (eval (fun _ : I ↦ (1 : ℝ)) q : ℂ) := by
  have hsymm : ∀ i j : I, scalarHessian q i j = scalarHessian q j i :=
    fun i j ↦ (scalarHessian_isSymm q).apply j i
  apply mul_left_cancel₀ (two_ne_zero' ℂ)
  rw [two_mul_aeval_eq_sum_scalarHessian hq]
  have hw_eq : (2 : ℂ) * (eval w q : ℂ) =
      ∑ i : I, ∑ j : I, (w i : ℂ) * (w j : ℂ) * ((scalarHessian q i j : ℝ) : ℂ) := by
    have h := congrArg (algebraMap ℝ ℂ) (two_mul_eval_eq_sum_scalarHessian hq w)
    simpa [map_sum] using h
  have h1_eq : (2 : ℂ) * (eval (fun _ : I ↦ (1 : ℝ)) q : ℂ) =
      ∑ i : I, ∑ j : I, ((scalarHessian q i j : ℝ) : ℂ) := by
    have h := congrArg (algebraMap ℝ ℂ) (two_mul_eval_eq_sum_scalarHessian hq (fun _ ↦ 1))
    simpa [map_sum] using h
  have hlin1 : (∑ i : I, (eval (fun _ : I ↦ (1 : ℝ)) (pderiv i q) : ℂ) * (w i : ℂ)) =
      ∑ i : I, ∑ j : I, (w i : ℂ) * ((scalarHessian q i j : ℝ) : ℂ) := by
    refine sum_congr rfl fun i _ ↦ ?_
    rw [eval_one_pderiv_eq_sum_scalarHessian hq i, Complex.ofReal_sum, sum_mul]
    exact sum_congr rfl fun j _ ↦ by rw [hsymm j i]; ring
  have hlin2 : (∑ i : I, (eval (fun _ : I ↦ (1 : ℝ)) (pderiv i q) : ℂ) * (w i : ℂ)) =
      ∑ i : I, ∑ j : I, (w j : ℂ) * ((scalarHessian q i j : ℝ) : ℂ) := by
    rw [hlin1, Finset.sum_comm]
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
    rw [hsymm i j]
  have hexp : ∀ i j : I,
      ((w i : ℂ) + t) * ((w j : ℂ) + t) * ((scalarHessian q i j : ℝ) : ℂ) =
        (w i : ℂ) * (w j : ℂ) * ((scalarHessian q i j : ℝ) : ℂ) +
        t * ((w i : ℂ) * ((scalarHessian q i j : ℝ) : ℂ)) +
        t * ((w j : ℂ) * ((scalarHessian q i j : ℝ) : ℂ)) +
        t ^ 2 * ((scalarHessian q i j : ℝ) : ℂ) := fun i j ↦ by ring
  simp_rw [hexp, sum_add_distrib]
  have hm1 : (∑ i : I, ∑ j : I, t * ((w i : ℂ) * ((scalarHessian q i j : ℝ) : ℂ))) =
      t * ∑ i : I, ∑ j : I, (w i : ℂ) * ((scalarHessian q i j : ℝ) : ℂ) := by
    simp_rw [← mul_sum]
  have hm2 : (∑ i : I, ∑ j : I, t * ((w j : ℂ) * ((scalarHessian q i j : ℝ) : ℂ))) =
      t * ∑ i : I, ∑ j : I, (w j : ℂ) * ((scalarHessian q i j : ℝ) : ℂ) := by
    simp_rw [← mul_sum]
  have hm3 : (∑ i : I, ∑ j : I, t ^ 2 * ((scalarHessian q i j : ℝ) : ℂ)) =
      t ^ 2 * ∑ i : I, ∑ j : I, ((scalarHessian q i j : ℝ) : ℂ) := by
    simp_rw [← mul_sum]
  rw [hm1, hm2, hm3, ← hw_eq, ← hlin1, ← hlin2, ← h1_eq]
  ring

private lemma hasLorentzianSignature_scalarHessian_of_isRealStable [Fintype I]
    {q : MvPolynomial I ℝ} (hq : q.IsHomogeneous 2) (hnn : ∀ m, 0 ≤ q.coeff m)
    (hst : q.IsRealStable) : (scalarHessian q).HasLorentzianSignature := by
  classical
  rcases (isRealStable_iff_eq_zero_or_isHalfPlaneStable q).mp hst with rfl | hstab
  · exact (isLorentzian_two_iff.mp (isLorentzian_zero (I := I) (K := ℝ) 2)).2.2.1
  · have hq_ne : q ≠ 0 := by
      rintro rfl
      have h0 := (isHalfPlaneStable_iff_forall.mp hstab) (fun _ ↦ Complex.I) (fun _ ↦ by simp)
      simp at h0
    have hq1_pos : 0 < eval (fun _ : I ↦ (1 : ℝ)) q := by
      rw [eval_eq']
      have hne : q.support.Nonempty := MvPolynomial.support_nonempty.mpr hq_ne
      refine sum_pos (fun m hm ↦ ?_) hne
      have hc : 0 < q.coeff m := lt_of_le_of_ne (hnn m) (mem_support_iff.mp hm).symm
      simpa using hc
    let φ : (I → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun w ↦ ∑ i : I, eval (fun _ : I ↦ (1 : ℝ)) (pderiv i q) * w i
        map_add' := fun u v ↦ by simp [mul_add, sum_add_distrib]
        map_smul' := fun c u ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
          exact sum_congr rfl fun i _ ↦ by ring }
    rw [Matrix.hasLorentzianSignature_iff, ← QuadraticForm.hasLorentzianBound_iff,
      QuadraticForm.hasLorentzianBound_iff_exists_ker]
    refine ⟨φ, fun w hw ↦ ?_⟩
    rw [scalarHessian_toQuadraticForm'_eq_two_mul_eval hq w]
    by_contra hlt
    push Not at hlt
    have hw_pos : 0 < eval w q := by linarith
    let s : ℝ := Real.sqrt (eval w q / eval (fun _ : I ↦ (1 : ℝ)) q)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (div_pos hw_pos hq1_pos)
    have hs_sq : s ^ 2 = eval w q / eval (fun _ : I ↦ (1 : ℝ)) q :=
      Real.sq_sqrt (div_pos hw_pos hq1_pos).le
    let z : I → ℂ := fun i ↦ (w i : ℂ) + (s : ℂ) * Complex.I
    have hz : ∀ i : I, 0 < (z i).im := fun i ↦ by
      simp [z, hs_pos]
    have hne0 : aeval z q ≠ 0 := by
      have h := (isHalfPlaneStable_iff_forall.mp hstab) z hz
      rwa [eval_map, ← aeval_def] at h
    have hφw : (∑ i : I, (eval (fun _ : I ↦ (1 : ℝ)) (pderiv i q) : ℂ) * (w i : ℂ)) = 0 := by
      have h0 : φ w = 0 := hw
      have hcast := congrArg (algebraMap ℝ ℂ) h0
      simpa [φ, map_sum] using hcast
    have heval0 : aeval z q = 0 := by
      rw [aeval_add_const_of_isHomogeneous_two hq w ((s : ℂ) * Complex.I), hφw, mul_zero, add_zero]
      have hsqC : ((s : ℂ) * Complex.I) ^ 2 = -((s ^ 2 : ℝ) : ℂ) := by
        rw [mul_pow, Complex.I_sq]; push_cast; ring
      rw [hsqC, hs_sq]
      have hq1_ne : (eval (fun _ : I ↦ (1 : ℝ)) q : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr hq1_pos.ne'
      push_cast
      field_simp [hq1_ne]
      ring
    exact hne0 heval0

/-- **Proposition 5.5 (homogeneous real-stable form)** (`\label{prop:bhstableimplieslorentzian}`,
Brändén–Huh Proposition 4.24): Every degree-`d` homogeneous real-stable polynomial with nonnegative
coefficients is Lorentzian. -/
theorem isLorentzian_of_isRealStable_of_isHomogeneous [Fintype I] {d : ℕ} {h : MvPolynomial I ℝ}
    (hhom : h.IsHomogeneous d) (hnn : ∀ m, 0 ≤ h.coeff m) (hst : h.IsRealStable) :
    h.IsLorentzian d := by
  rcases (isRealStable_iff_eq_zero_or_isHalfPlaneStable h).mp hst with rfl | hstab
  · exact isLorentzian_zero d
  · rw [isLorentzian_iff, hasLorentzianQuadDerivs_iff]
    refine ⟨⟨hhom, hnn, fun α hα ↦ ?_⟩, ?_⟩
    · have hq_hom : (iterPDeriv α h).IsHomogeneous 2 := by
        have hsub : d - (α.sum fun _ k ↦ k) = 2 := by omega
        simpa [hsub] using hhom.iterPDeriv α
      exact hasLorentzianSignature_scalarHessian_of_isRealStable hq_hom
        (coeff_iterPDeriv_nonneg hnn α) (IsRealStable.iterPDeriv hst α)
    · rw [isMConvex_iff]
      intro α hα β hβ i hi
      have hsupp : ∀ m : I →₀ ℕ, m ∈ (h.map (algebraMap ℝ ℂ)).support ↔ m ∈ h.support := fun m ↦ by
        rw [mem_support_iff, mem_support_iff, coeff_map]
        exact (map_ne_zero_iff (algebraMap ℝ ℂ) (RingHom.injective _))
      have hhomC : (h.map (algebraMap ℝ ℂ)).IsHomogeneous d := hhom.map (algebraMap ℝ ℂ)
      obtain ⟨j, hj, h1⟩ := hstab.exchange_of_isHomogeneous hhomC
        ((hsupp α).mpr hα) ((hsupp β).mpr hβ) hi
      exact ⟨j, hj, (hsupp _).mp h1⟩

/-- **Proposition 5.5** (`\label{prop:bhstableimplieslorentzian}`, `extensions--ergms.tex`,
lines 344–348; Brändén–Huh Proposition 4.24):
If `P` is a strongly Rayleigh probability distribution on `P(E)` with `P(S) ≥ 0` for all `S`, then
`P` is Lorentzian. -/
theorem IsStronglyRayleigh.isLorentzianDist [Fintype E] {P : Finset E → ℝ}
    (hP : ∀ S, 0 ≤ P S) (hSR : IsStronglyRayleigh P) :
    IsLorentzianDist P := by
  rw [isLorentzianDist_iff, homogenizedGeneratingPoly_def]
  rw [isStronglyRayleigh_iff] at hSR
  have hst_hom : (optionHomogenize (Fintype.card E) (generatingPoly P)).IsRealStable := by
    rcases (isRealStable_iff_eq_zero_or_isHalfPlaneStable _).mp hSR with h0 | hstab
    · rw [h0, optionHomogenize_zero]; exact isRealStable_zero
    · exact (isRealStable_iff_eq_zero_or_isHalfPlaneStable _).mpr
        (Or.inr (hstab.optionHomogenize_of_nonneg_coeff
          (coeff_generatingPoly_nonneg hP) (totalDegree_generatingPoly_le P)))
  have hnn_hom :
      ∀ m, 0 ≤ (optionHomogenize (Fintype.card E) (generatingPoly P)).coeff m := fun m ↦ by
    rw [coeff_optionHomogenize]
    split_ifs
    · exact coeff_generatingPoly_nonneg hP _
    · exact le_rfl
  exact isLorentzian_of_isRealStable_of_isHomogeneous
    (isHomogeneous_optionHomogenize _ _) hnn_hom hst_hom

end StronglyRayleighImpliesLorentzian

/-! ### 3. Propositions 5.6 & 5.7: Lorentzian Cubic Markov Random Graphs on `K_3` -/

section CubicLorentzian

/-- Rescaled homogenized cubic Markov generating polynomial on `Fin 4`
`z^3 + z^2 (x_1 + x_2 + x_3) + b z (x_1 x_2 + x_1 x_3 + x_2 x_3) + b^2 c x_1 x_2 x_3`. -/
noncomputable def cubicLorentzModel (b c : ℝ) : MvPolynomial (Fin 4) ℝ :=
  X 0 ^ 3 + X 0 ^ 2 * (X 1 + X 2 + X 3) +
    C b * X 0 * (X 1 * X 2 + X 1 * X 3 + X 2 * X 3) +
    C (b ^ 2 * c) * X 1 * X 2 * X 3

theorem cubicLorentzModel_def (b c : ℝ) :
    cubicLorentzModel b c =
      X 0 ^ 3 + X 0 ^ 2 * (X 1 + X 2 + X 3) +
        C b * X 0 * (X 1 * X 2 + X 1 * X 3 + X 2 * X 3) +
        C (b ^ 2 * c) * X 1 * X 2 * X 3 := by rfl

private lemma eval_cubicLorentzModel (b c : ℝ) (y : Fin 4 → ℝ) :
    eval y (cubicLorentzModel b c) =
      y 0 ^ 3 + y 0 ^ 2 * (y 1 + y 2 + y 3) +
        b * y 0 * (y 1 * y 2 + y 1 * y 3 + y 2 * y 3) +
        b ^ 2 * c * y 1 * y 2 * y 3 := by
  rw [cubicLorentzModel_def]; simp [map_add, map_mul, map_pow]

private def eK3 : Option K3.edgeSet ≃ Fin 4 where
  toFun
    | none => 0
    | some e => if e = k3Edge1 then 1 else if e = k3Edge2 then 2 else 3
  invFun
    | 0 => none
    | 1 => some k3Edge1
    | 2 => some k3Edge2
    | 3 => some k3Edge3
  left_inv := by
    rintro (_ | e)
    · rfl
    · have he : e ∈ ({k3Edge1, k3Edge2, k3Edge3} : Finset K3.edgeSet) := by
        rw [← univ_k3_edgeSet]; exact mem_univ e
      simp only [mem_insert, mem_singleton] at he
      rcases he with rfl | rfl | rfl <;>
        simp [k3Edge1_ne_k3Edge2.symm, k3Edge1_ne_k3Edge3.symm, k3Edge2_ne_k3Edge3.symm]
  right_inv := by
    intro i
    fin_cases i <;>
      simp [k3Edge1_ne_k3Edge2.symm, k3Edge1_ne_k3Edge3.symm, k3Edge2_ne_k3Edge3.symm]

private lemma rename_some_setMonomial {E : Type*} (S : Finset E) :
    rename Option.some (setMonomial S) = ∏ e ∈ S, X (some e) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [setMonomial_insert ha, map_mul, rename_X, ih, prod_insert ha]

private lemma optionHomogenize_setMonomial {E : Type*} [Fintype E] (a : ℝ) (S : Finset E) :
    optionHomogenize (Fintype.card E) (C a * setMonomial S) =
      C a * (∏ e ∈ S, X (some e)) * X none ^ (Fintype.card E - S.card) := by
  classical
  have hhom : (rename Option.some (C a * setMonomial S)).IsHomogeneous S.card := by
    rw [setMonomial_eq_monomial, C_mul_monomial, mul_one, rename_monomial]
    have hdeg : ((setFinsupp S).mapDomain Option.some).degree = S.card := by
      rw [Finsupp.degree_eq_sum]
      calc ∑ x : Option E, (setFinsupp S).mapDomain Option.some x
          = ∑ e : E, setFinsupp S e := by
            rw [Fintype.sum_option,
              Finsupp.mapDomain_of_notMem_range _ _ (by simp), zero_add]
            exact sum_congr rfl fun e _ ↦
              Finsupp.mapDomain_apply_of_injective (Option.some_injective E) _ _
        _ = S.card := by
            simp_rw [setFinsupp_apply]
            simp
    exact isHomogeneous_monomial a hdeg
  rw [optionHomogenize_def]
  rw [sum_eq_single S.card]
  · rw [MvPolynomial.homogeneousComponent_eq_self hhom, map_mul, rename_C,
      rename_some_setMonomial]
  · intro j _ hj
    have hzero : homogeneousComponent j (rename Option.some (C a * setMonomial S)) = 0 := by
      ext m
      rw [coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      split_ifs with hm
      · exact hhom.coeff_eq_zero (hm ▸ hj)
      · rfl
    rw [hzero, zero_mul]
  · intro h
    exact absurd (mem_range.mpr (Nat.lt_succ_of_le (card_le_univ S))) h

private lemma optionHomogenize_sum {E α : Type*} (d : ℕ) (s : Finset α)
    (f : α → MvPolynomial E ℝ) :
    optionHomogenize d (∑ a ∈ s, f a) = ∑ a ∈ s, optionHomogenize d (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [optionHomogenize_zero]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, optionHomogenize_add, ih]

private lemma homogenizedGeneratingPoly_eq_sum {E : Type*} [Fintype E] (P : Finset E → ℝ) :
    homogenizedGeneratingPoly P =
      ∑ S : Finset E, C (P S) * (∏ e ∈ S, X (some e)) * X none ^ (Fintype.card E - S.card) := by
  rw [homogenizedGeneratingPoly_def, generatingPoly_def, optionHomogenize_sum]
  exact sum_congr rfl fun S _ ↦ optionHomogenize_setMonomial (P S) S

private lemma sum_powerset_insert {α M : Type*} [DecidableEq α] [AddCommMonoid M]
    {a : α} {s : Finset α} (ha : a ∉ s) (f : Finset α → M) :
    ∑ S ∈ (insert a s).powerset, f S =
      (∑ S ∈ s.powerset, f S) + ∑ S ∈ s.powerset, f (insert a S) := by
  rw [powerset_insert, sum_union, sum_image]
  · intro S₁ h₁ S₂ h₂ hEq
    have h1 : a ∉ S₁ := fun h ↦ ha (mem_powerset.mp h₁ h)
    have h2 : a ∉ S₂ := fun h ↦ ha (mem_powerset.mp h₂ h)
    have := congrArg (fun t ↦ t.erase a) hEq
    simpa [erase_insert h1, erase_insert h2] using this
  · rw [Finset.disjoint_left]
    intro S hS himg
    obtain ⟨T, _, rfl⟩ := mem_image.mp himg
    exact ha (mem_powerset.mp hS (mem_insert_self a T))

private lemma cubic_homogenized_transform (params : MarkovGraphParams) :
    let a := Real.exp (2 / (9 * params.T) * params.βStar 1)
    let b := Real.exp (2 / (9 * params.T) * params.βStar 2)
    let c := Real.exp (2 / (9 * params.T) * params.β)
    scaleVars ![1, a⁻¹, a⁻¹, a⁻¹]
      (markovGraphZ K3 params •
        rename eK3 (homogenizedGeneratingPoly (markovGraphProb K3 params))) =
      cubicLorentzModel b c := by
  intro a b c
  have ha_ne : a ≠ 0 := (Real.exp_pos _).ne'
  have hZ_ne : markovGraphZ K3 params ≠ 0 := (markovGraphZ_pos K3 params).ne'
  rw [homogenizedGeneratingPoly_eq_sum, map_sum, smul_sum, map_sum]
  have hpow : (univ : Finset (Finset K3.edgeSet)) =
      ({k3Edge1, k3Edge2, k3Edge3} : Finset K3.edgeSet).powerset := by
    ext S; simp [← univ_k3_edgeSet]
  rw [hpow]
  have h1_notMem : k3Edge1 ∉ ({k3Edge2, k3Edge3} : Finset K3.edgeSet) := by
    simp [k3Edge1_ne_k3Edge2, k3Edge1_ne_k3Edge3]
  have h2_notMem : k3Edge2 ∉ ({k3Edge3} : Finset K3.edgeSet) := by
    simp [k3Edge2_ne_k3Edge3]
  have h3_notMem : k3Edge3 ∉ (∅ : Finset K3.edgeSet) := notMem_empty _
  rw [sum_powerset_insert h1_notMem, sum_powerset_insert h2_notMem, sum_powerset_insert h2_notMem,
    show ({k3Edge3} : Finset K3.edgeSet) = insert k3Edge3 ∅ from rfl,
    sum_powerset_insert h3_notMem, sum_powerset_insert h3_notMem, sum_powerset_insert h3_notMem,
    sum_powerset_insert h3_notMem]
  simp_rw [powerset_empty, sum_singleton, insert_empty_eq]
  have hterm : ∀ S : Finset K3.edgeSet,
      scaleVars ![1, a⁻¹, a⁻¹, a⁻¹]
        (markovGraphZ K3 params •
          rename eK3 (C (markovGraphProb K3 params S) * (∏ e ∈ S, X (some e)) *
            X none ^ (Fintype.card K3.edgeSet - S.card))) =
        C (markovGraphWeight K3 params S) *
          (∏ e ∈ S, scaleVars ![1, a⁻¹, a⁻¹, a⁻¹] (X (eK3 (some e)))) *
          X 0 ^ (3 - S.card) := fun S ↦ by
    rw [card_k3_edgeSet, map_mul, map_mul, rename_C, map_prod, map_pow, rename_X,
      show eK3 none = 0 from rfl, ← smul_mul_assoc, ← smul_mul_assoc, smul_eq_C_mul, ← map_mul,
      markovGraphProb_def, mul_div_cancel₀ _ hZ_ne, map_mul, map_mul, algHom_C,
      ← C_eq_algebraMap, map_prod, map_pow, scaleVars_X]
    simp only [Matrix.cons_val_zero, map_one, one_mul]
    congr 1; congr 1
    exact prod_congr rfl fun e _ ↦ by rw [rename_X]
  have he1 : eK3 (some k3Edge1) = 1 := by simp [eK3]
  have he2 : eK3 (some k3Edge2) = 2 := by simp [eK3, k3Edge1_ne_k3Edge2.symm]
  have he3 : eK3 (some k3Edge3) = 3 := by
    simp [eK3, k3Edge1_ne_k3Edge3.symm, k3Edge2_ne_k3Edge3.symm]
  have hw0 : markovGraphWeight K3 params ∅ = 1 := markovGraphWeight_empty K3 params
  have hw1 : ∀ S : Finset K3.edgeSet, S.card = 1 → markovGraphWeight K3 params S = a :=
    fun S hS ↦ markovGraphWeight_K3_card_one params hS
  have hw2 : ∀ S : Finset K3.edgeSet, S.card = 2 → markovGraphWeight K3 params S = a ^ 2 * b := by
    intro S hS
    rw [markovGraphWeight_K3_card_two params hS]
    change Real.exp _ = Real.exp _ ^ 2 * Real.exp _
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  have hw3 : ∀ S : Finset K3.edgeSet, S.card = 3 →
      markovGraphWeight K3 params S = a ^ 3 * b ^ 2 * c := by
    intro S hS
    rw [markovGraphWeight_K3_card_three params hS]
    change Real.exp _ = Real.exp _ ^ 3 * Real.exp _ ^ 2 * Real.exp _
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hcard123 : ({k3Edge1, k3Edge2, k3Edge3} : Finset K3.edgeSet).card = 3 := by
    rw [card_insert_of_notMem h1_notMem, card_pair k3Edge2_ne_k3Edge3]
  simp_rw [hterm]
  rw [hw0, hw1 {k3Edge1} (card_singleton _), hw1 {k3Edge2} (card_singleton _),
    hw1 {k3Edge3} (card_singleton _), hw2 {k3Edge1, k3Edge2} (card_pair k3Edge1_ne_k3Edge2),
    hw2 {k3Edge1, k3Edge3} (card_pair k3Edge1_ne_k3Edge3),
    hw2 {k3Edge2, k3Edge3} (card_pair k3Edge2_ne_k3Edge3),
    hw3 {k3Edge1, k3Edge2, k3Edge3} hcard123]
  have hvec3 : (![1, a⁻¹, a⁻¹, a⁻¹] : Fin 4 → ℝ) 3 = a⁻¹ := rfl
  simp only [card_empty, card_singleton, card_pair k3Edge1_ne_k3Edge2,
    card_pair k3Edge1_ne_k3Edge3, card_pair k3Edge2_ne_k3Edge3, hcard123,
    prod_empty, prod_singleton, prod_pair k3Edge1_ne_k3Edge2, prod_pair k3Edge1_ne_k3Edge3,
    prod_pair k3Edge2_ne_k3Edge3, prod_insert h1_notMem,
    he1, he2, he3, scaleVars_X, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, hvec3, Nat.sub_zero, Nat.sub_self,
    show (3 : ℕ) - 1 = 2 from rfl, show (3 : ℕ) - 2 = 1 from rfl,
    pow_zero, pow_one, map_one, one_mul, mul_one]
  rw [cubicLorentzModel_def]
  have ha1 : C a * C a⁻¹ = (1 : MvPolynomial (Fin 4) ℝ) := by
    rw [← map_mul, mul_inv_cancel₀ ha_ne, map_one]
  have ha2 : C (a ^ 2 * b) * C a⁻¹ * C a⁻¹ = (C b : MvPolynomial (Fin 4) ℝ) := by
    rw [← map_mul, ← map_mul]; congr 1; field_simp [ha_ne]
  have ha3 : C (a ^ 3 * b ^ 2 * c) * C a⁻¹ * C a⁻¹ * C a⁻¹ =
      (C (b ^ 2 * c) : MvPolynomial (Fin 4) ℝ) := by
    rw [← map_mul, ← map_mul, ← map_mul]; congr 1; field_simp [ha_ne]
  calc (X (0 : Fin 4) : MvPolynomial (Fin 4) ℝ) ^ 3 + C a * (C a⁻¹ * X 3) * X 0 ^ 2 +
        (C a * (C a⁻¹ * X 2) * X 0 ^ 2 +
          C (a ^ 2 * b) * (C a⁻¹ * X 2 * (C a⁻¹ * X 3)) * X 0) +
        (C a * (C a⁻¹ * X 1) * X 0 ^ 2 +
          C (a ^ 2 * b) * (C a⁻¹ * X 1 * (C a⁻¹ * X 3)) * X 0 +
          (C (a ^ 2 * b) * (C a⁻¹ * X 1 * (C a⁻¹ * X 2)) * X 0 +
            C (a ^ 3 * b ^ 2 * c) * (C a⁻¹ * X 1 * (C a⁻¹ * X 2 * (C a⁻¹ * X 3)))))
      = X 0 ^ 3 +
        (C a * C a⁻¹) * (X 0 ^ 2 * (X 1 + X 2 + X 3)) +
        (C (a ^ 2 * b) * C a⁻¹ * C a⁻¹) * X 0 * (X 1 * X 2 + X 1 * X 3 + X 2 * X 3) +
        (C (a ^ 3 * b ^ 2 * c) * C a⁻¹ * C a⁻¹ * C a⁻¹) * X 1 * X 2 * X 3 := by ring
    _ = X 0 ^ 3 + X 0 ^ 2 * (X 1 + X 2 + X 3) +
        C b * X 0 * (X 1 * X 2 + X 1 * X 3 + X 2 * X 3) +
        C (b ^ 2 * c) * X 1 * X 2 * X 3 := by rw [ha1, ha2, ha3, one_mul]

private lemma isLorentzianDist_K3_iff_cubicLorentzModel (params : MarkovGraphParams) :
    IsLorentzianDist (markovGraphProb K3 params) ↔
      (cubicLorentzModel
        (Real.exp (2 / (9 * params.T) * params.βStar 2))
        (Real.exp (2 / (9 * params.T) * params.β))).IsLorentzian 3 := by
  let a := Real.exp (2 / (9 * params.T) * params.βStar 1)
  let b := Real.exp (2 / (9 * params.T) * params.βStar 2)
  let c := Real.exp (2 / (9 * params.T) * params.β)
  let Z := markovGraphZ K3 params
  have ha_pos : 0 < a := Real.exp_pos _
  have hZ_pos : 0 < Z := markovGraphZ_pos K3 params
  have htr : scaleVars ![1, a⁻¹, a⁻¹, a⁻¹]
      (Z • rename eK3 (homogenizedGeneratingPoly (markovGraphProb K3 params))) =
      cubicLorentzModel b c := cubic_homogenized_transform params
  rw [isLorentzianDist_iff, card_k3_edgeSet]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← htr]
    refine ((h.rename_equiv eK3).smul_of_nonneg hZ_pos.le).scaleVars fun i ↦ ?_
    fin_cases i <;> simp [ha_pos.le]
  · have hinv : scaleVars ![1, a, a, a] (cubicLorentzModel b c) =
        Z • rename eK3 (homogenizedGeneratingPoly (markovGraphProb K3 params)) := by
      rw [← htr]
      have hcomp : ∀ f : MvPolynomial (Fin 4) ℝ,
          scaleVars ![1, a, a, a] (scaleVars ![1, a⁻¹, a⁻¹, a⁻¹] f) = f := fun f ↦ by
        induction f using MvPolynomial.induction_on with
        | C r => simp
        | add p q hp hq => rw [map_add, map_add, hp, hq]
        | mul_X p i hp =>
          rw [map_mul, map_mul, hp, scaleVars_X, map_mul, algHom_C, ← C_eq_algebraMap,
            scaleVars_X, ← mul_assoc (C _), ← map_mul]
          fin_cases i <;> simp [inv_mul_cancel₀ ha_pos.ne']
      exact hcomp _
    have h1 :
        (Z • rename eK3 (homogenizedGeneratingPoly (markovGraphProb K3 params))).IsLorentzian 3 :=
      by
        rw [← hinv]
        refine h.scaleVars fun i ↦ ?_
        fin_cases i <;> simp [ha_pos.le]
    have h2 :
        (rename eK3 (homogenizedGeneratingPoly (markovGraphProb K3 params))).IsLorentzian 3 := by
      simpa [smul_smul, inv_mul_cancel₀ hZ_pos.ne'] using
        h1.smul_of_nonneg (inv_nonneg.mpr hZ_pos.le)
    have h3 := h2.rename_equiv eK3.symm
    have hcomp_id : (eK3.symm ∘ eK3) = id := funext eK3.symm_apply_apply
    rw [rename_rename, hcomp_id, rename_id] at h3
    exact h3

private lemma isHomogeneous_cubicLorentzModel (b c : ℝ) :
    (cubicLorentzModel b c).IsHomogeneous 3 := by
  rw [cubicLorentzModel_def]
  have hX : ∀ i : Fin 4, (X i : MvPolynomial (Fin 4) ℝ).IsHomogeneous 1 := isHomogeneous_X ℝ
  have hC : ∀ r : ℝ, (C r : MvPolynomial (Fin 4) ℝ).IsHomogeneous 0 := isHomogeneous_C _
  have h03 : (X 0 ^ 3 : MvPolynomial (Fin 4) ℝ).IsHomogeneous 3 := by
    simpa only [mul_one] using (hX 0).pow 3
  have h02 : (X 0 ^ 2 * (X 1 + X 2 + X 3) : MvPolynomial (Fin 4) ℝ).IsHomogeneous 3 := by
    simpa only [mul_one] using ((hX 0).pow 2).mul (((hX 1).add (hX 2)).add (hX 3))
  have h01 :
      (C b * X 0 * (X 1 * X 2 + X 1 * X 3 + X 2 * X 3) : MvPolynomial (Fin 4) ℝ).IsHomogeneous 3 :=
    by
      have h1 : (C b * X 0 : MvPolynomial (Fin 4) ℝ).IsHomogeneous 1 := by
        simpa only [zero_add] using (hC b).mul (hX 0)
      have h2 : (X 1 * X 2 + X 1 * X 3 + X 2 * X 3 : MvPolynomial (Fin 4) ℝ).IsHomogeneous 2 :=
        (((hX 1).mul (hX 2)).add ((hX 1).mul (hX 3))).add ((hX 2).mul (hX 3))
      exact h1.mul h2
  have h123 : (C (b ^ 2 * c) * X 1 * X 2 * X 3 : MvPolynomial (Fin 4) ℝ).IsHomogeneous 3 := by
    simpa only [zero_add] using ((((hC (b ^ 2 * c)).mul (hX 1)).mul (hX 2)).mul (hX 3))
  exact ((h03.add h02).add h01).add h123

private lemma support_cubicLorentzModel {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    ((cubicLorentzModel b c).support : Set (Fin 4 →₀ ℕ)) =
      {m : Fin 4 →₀ ℕ | m 0 + m 1 + m 2 + m 3 = 3 ∧ m 1 ≤ 1 ∧ m 2 ≤ 1 ∧ m 3 ≤ 1} := by
  let e0 : Fin 4 →₀ ℕ := Finsupp.single 0 1
  let e1 : Fin 4 →₀ ℕ := Finsupp.single 1 1
  let e2 : Fin 4 →₀ ℕ := Finsupp.single 2 1
  let e3 : Fin 4 →₀ ℕ := Finsupp.single 3 1
  have hform : cubicLorentzModel b c =
      monomial (3 • e0) 1 +
      monomial (2 • e0 + e1) 1 + monomial (2 • e0 + e2) 1 + monomial (2 • e0 + e3) 1 +
      monomial (e0 + e1 + e2) b + monomial (e0 + e1 + e3) b + monomial (e0 + e2 + e3) b +
      monomial (e1 + e2 + e3) (b ^ 2 * c) := by
    rw [cubicLorentzModel_def]
    simp only [mul_add, C_apply, X, monomial_pow, monomial_mul_monomial,
      one_pow, mul_one, zero_add, e0, e1, e2, e3]
    simp only [add_assoc]
  have hcoeff : ∀ m : Fin 4 →₀ ℕ,
      (cubicLorentzModel b c).coeff m =
        (if 3 • e0 = m then (1 : ℝ) else 0) +
        (if 2 • e0 + e1 = m then 1 else 0) +
        (if 2 • e0 + e2 = m then 1 else 0) +
        (if 2 • e0 + e3 = m then 1 else 0) +
        (if e0 + e1 + e2 = m then b else 0) +
        (if e0 + e1 + e3 = m then b else 0) +
        (if e0 + e2 + e3 = m then b else 0) +
        (if e1 + e2 + e3 = m then b ^ 2 * c else 0) := fun m ↦ by
    rw [hform]
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_monomial]
  ext m
  rw [Finset.mem_coe, mem_support_iff, hcoeff m, Set.mem_ofPred_eq]
  have hbc : 0 < b ^ 2 * c := by positivity
  have hiff : (3 • e0 = m ∨ 2 • e0 + e1 = m ∨ 2 • e0 + e2 = m ∨ 2 • e0 + e3 = m ∨
      e0 + e1 + e2 = m ∨ e0 + e1 + e3 = m ∨ e0 + e2 + e3 = m ∨ e1 + e2 + e3 = m) ↔
      m 0 + m 1 + m 2 + m 3 = 3 ∧ m 1 ≤ 1 ∧ m 2 ≤ 1 ∧ m 3 ≤ 1 := by
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
        simp [e0, e1, e2, e3]
    · rintro ⟨hsum, h1, h2, h3⟩
      have heq : ∀ n : Fin 4 →₀ ℕ, n 0 = m 0 → n 1 = m 1 → n 2 = m 2 → n 3 = m 3 → n = m :=
        fun n h0 h1' h2' h3' ↦ by ext i; fin_cases i <;> assumption
      have hm1 : m 1 = 0 ∨ m 1 = 1 := by omega
      have hm2 : m 2 = 0 ∨ m 2 = 1 := by omega
      have hm3 : m 3 = 0 ∨ m 3 = 1 := by omega
      rcases hm1 with h1' | h1' <;> rcases hm2 with h2' | h2' <;> rcases hm3 with h3' | h3'
      · left
        exact heq _ (by simp [e0]; omega) (by simp [e0, h1']) (by simp [e0, h2'])
          (by simp [e0, h3'])
      · right; right; right; left
        exact heq _ (by simp [e0, e3]; omega) (by simp [e0, e3, h1']) (by simp [e0, e3, h2'])
          (by simp [e0, e3, h3'])
      · right; right; left
        exact heq _ (by simp [e0, e2]; omega) (by simp [e0, e2, h1']) (by simp [e0, e2, h2'])
          (by simp [e0, e2, h3'])
      · right; right; right; right; right; right; left
        exact heq _ (by simp [e0, e2, e3]; omega) (by simp [e0, e2, e3, h1'])
          (by simp [e0, e2, e3, h2']) (by simp [e0, e2, e3, h3'])
      · right; left
        exact heq _ (by simp [e0, e1]; omega) (by simp [e0, e1, h1']) (by simp [e0, e1, h2'])
          (by simp [e0, e1, h3'])
      · right; right; right; right; right; left
        exact heq _ (by simp [e0, e1, e3]; omega) (by simp [e0, e1, e3, h1'])
          (by simp [e0, e1, e3, h2']) (by simp [e0, e1, e3, h3'])
      · right; right; right; right; left
        exact heq _ (by simp [e0, e1, e2]; omega) (by simp [e0, e1, e2, h1'])
          (by simp [e0, e1, e2, h2']) (by simp [e0, e1, e2, h3'])
      · right; right; right; right; right; right; right
        exact heq _ (by simp [e1, e2, e3]; omega) (by simp [e1, e2, e3, h1'])
          (by simp [e1, e2, e3, h2']) (by simp [e1, e2, e3, h3'])
  rw [← hiff]
  have hnn : ∀ {p : Prop} [Decidable p] {r : ℝ}, 0 ≤ r → 0 ≤ (if p then r else 0) := by
    intro p _ r hr; split_ifs <;> linarith
  have hpos_of : ∀ (a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ : ℝ),
      0 ≤ a₁ → 0 ≤ a₂ → 0 ≤ a₃ → 0 ≤ a₄ → 0 ≤ a₅ → 0 ≤ a₆ → 0 ≤ a₇ → 0 ≤ a₈ →
      (0 < a₁ ∨ 0 < a₂ ∨ 0 < a₃ ∨ 0 < a₄ ∨ 0 < a₅ ∨ 0 < a₆ ∨ 0 < a₇ ∨ 0 < a₈) →
      a₁ + a₂ + a₃ + a₄ + a₅ + a₆ + a₇ + a₈ ≠ 0 := by
    intro a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ h1 h2 h3 h4 h5 h6 h7 h8 hor
    rcases hor with h | h | h | h | h | h | h | h <;> linarith
  constructor
  · intro hne
    by_contra hnot
    push Not at hnot
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hnot
    simp [h1, h2, h3, h4, h5, h6, h7, h8] at hne
  · intro hor
    refine hpos_of _ _ _ _ _ _ _ _ (hnn zero_le_one) (hnn zero_le_one) (hnn zero_le_one)
      (hnn zero_le_one) (hnn hb.le) (hnn hb.le) (hnn hb.le) (hnn hbc.le) ?_
    rcases hor with h | h | h | h | h | h | h | h
    · exact Or.inl (by simp [h])
    · exact Or.inr (Or.inl (by simp [h]))
    · exact Or.inr (Or.inr (Or.inl (by simp [h])))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by simp [h]))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp [h, hb])))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp [h, hb]))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp [h, hb])))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by simp [h, hbc])))))))

private lemma isMConvex_support_cubicLorentzModel {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    IsMConvex ((cubicLorentzModel b c).support : Set (Fin 4 →₀ ℕ)) := by
  rw [support_cubicLorentzModel hb hc, isMConvex_iff]
  rintro α ⟨hαsum, hα1, hα2, hα3⟩ β ⟨hβsum, hβ1, hβ2, hβ3⟩ i hi
  have hex : ∃ j : Fin 4, α j < β j := by
    by_contra h
    push Not at h
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
    have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
    rcases hcases with rfl | rfl | rfl | rfl <;> omega
  obtain ⟨j, hj⟩ := hex
  have hij : i ≠ j := fun h ↦ by subst h; omega
  refine ⟨j, hj, ?_⟩
  have hval : ∀ k : Fin 4,
      ((α - Finsupp.single i 1 + Finsupp.single j 1 : Fin 4 →₀ ℕ) k) =
        (α k - if i = k then 1 else 0) + if j = k then 1 else 0 := fun k ↦ by
    simp [Finsupp.single_apply]
  rw [Set.mem_ofPred_eq, hval 0, hval 1, hval 2, hval 3]
  have hi_cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
  have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by fin_cases j <;> simp
  rcases hi_cases with rfl | rfl | rfl | rfl <;>
    rcases hj_cases with rfl | rfl | rfl | rfl <;>
    simp at hij ⊢ <;> omega

private lemma coeff_cubicLorentzModel_nonneg {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (m : Fin 4 →₀ ℕ) : 0 ≤ (cubicLorentzModel b c).coeff m := by
  rw [cubicLorentzModel_def]
  have h0 : ∀ p q : MvPolynomial (Fin 4) ℝ,
      (∀ n, 0 ≤ p.coeff n) → (∀ n, 0 ≤ q.coeff n) → ∀ n, 0 ≤ (p + q).coeff n :=
    fun p q hp hq n ↦ by
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]; exact add_nonneg (hp n) (hq n)
  have hmul : ∀ p q : MvPolynomial (Fin 4) ℝ,
      (∀ n, 0 ≤ p.coeff n) → (∀ n, 0 ≤ q.coeff n) → ∀ n, 0 ≤ (p * q).coeff n :=
    fun p q hp hq n ↦ by
      rw [coeff_mul]
      exact sum_nonneg fun x _ ↦ mul_nonneg (hp x.1) (hq x.2)
  have hX : ∀ i : Fin 4, ∀ n, 0 ≤ (X i : MvPolynomial (Fin 4) ℝ).coeff n := fun i n ↦ by
    rw [MvPolynomial.coeff_X]; split_ifs <;> norm_num
  have hC : ∀ r : ℝ, 0 ≤ r → ∀ n, 0 ≤ (C r : MvPolynomial (Fin 4) ℝ).coeff n := fun r hr n ↦ by
    rw [coeff_C]; split_ifs <;> linarith
  have hpow : ∀ (p : MvPolynomial (Fin 4) ℝ) (k : ℕ),
      (∀ n, 0 ≤ p.coeff n) → ∀ n, 0 ≤ (p ^ k).coeff n := fun p k hp ↦ by
    induction k with
    | zero => intro n; rw [pow_zero, coeff_one]; split_ifs <;> norm_num
    | succ k ih => rw [pow_succ]; exact hmul _ _ ih hp
  exact h0 _ _ (h0 _ _ (h0 _ _ (hpow _ 3 (hX 0))
    (hmul _ _ (hpow _ 2 (hX 0)) (h0 _ _ (h0 _ _ (hX 1) (hX 2)) (hX 3))))
    (hmul _ _ (hmul _ _ (hC b hb.le) (hX 0))
      (h0 _ _ (h0 _ _ (hmul _ _ (hX 1) (hX 2)) (hmul _ _ (hX 1) (hX 3)))
        (hmul _ _ (hX 2) (hX 3)))))
    (hmul _ _ (hmul _ _ (hmul _ _ (hC (b ^ 2 * c) (by positivity)) (hX 1)) (hX 2)) (hX 3)) m

private lemma eval_pderiv_zero_cubicLorentzModel (b c : ℝ) (y : Fin 4 → ℝ) :
    eval y (pderiv 0 (cubicLorentzModel b c)) =
      3 * y 0 ^ 2 + 2 * y 0 * (y 1 + y 2 + y 3) +
        b * (y 1 * y 2 + y 1 * y 3 + y 2 * y 3) := by
  rw [cubicLorentzModel_def]
  simp only [map_add, pderiv_mul, pderiv_pow, pderiv_C, pderiv_X_self,
    pderiv_X_of_ne (show (1 : Fin 4) ≠ 0 by decide),
    pderiv_X_of_ne (show (2 : Fin 4) ≠ 0 by decide),
    pderiv_X_of_ne (show (3 : Fin 4) ≠ 0 by decide),
    map_mul, map_pow, map_ofNat, eval_X, eval_C, map_zero, map_one,
    Nat.cast_ofNat]
  ring

private lemma eval_pderiv_one_cubicLorentzModel (b c : ℝ) (y : Fin 4 → ℝ) :
    eval y (pderiv 1 (cubicLorentzModel b c)) =
      y 0 ^ 2 + b * y 0 * (y 2 + y 3) + b ^ 2 * c * y 2 * y 3 := by
  rw [cubicLorentzModel_def]
  simp only [map_add, pderiv_mul, pderiv_pow, pderiv_C, pderiv_X_self,
    pderiv_X_of_ne (show (0 : Fin 4) ≠ 1 by decide),
    pderiv_X_of_ne (show (2 : Fin 4) ≠ 1 by decide),
    pderiv_X_of_ne (show (3 : Fin 4) ≠ 1 by decide),
    map_mul, map_pow, eval_X, eval_C, map_zero, map_one,
    Nat.cast_ofNat]
  ring

private lemma eval_pderiv_two_cubicLorentzModel (b c : ℝ) (y : Fin 4 → ℝ) :
    eval y (pderiv 2 (cubicLorentzModel b c)) =
      y 0 ^ 2 + b * y 0 * (y 1 + y 3) + b ^ 2 * c * y 1 * y 3 := by
  rw [cubicLorentzModel_def]
  simp only [map_add, pderiv_mul, pderiv_pow, pderiv_C, pderiv_X_self,
    pderiv_X_of_ne (show (0 : Fin 4) ≠ 2 by decide),
    pderiv_X_of_ne (show (1 : Fin 4) ≠ 2 by decide),
    pderiv_X_of_ne (show (3 : Fin 4) ≠ 2 by decide),
    map_mul, map_pow, eval_X, eval_C, map_zero, map_one,
    Nat.cast_ofNat]
  ring

private lemma eval_pderiv_three_cubicLorentzModel (b c : ℝ) (y : Fin 4 → ℝ) :
    eval y (pderiv 3 (cubicLorentzModel b c)) =
      y 0 ^ 2 + b * y 0 * (y 1 + y 2) + b ^ 2 * c * y 1 * y 2 := by
  rw [cubicLorentzModel_def]
  simp only [map_add, pderiv_mul, pderiv_pow, pderiv_C, pderiv_X_self,
    pderiv_X_of_ne (show (0 : Fin 4) ≠ 3 by decide),
    pderiv_X_of_ne (show (1 : Fin 4) ≠ 3 by decide),
    pderiv_X_of_ne (show (2 : Fin 4) ≠ 3 by decide),
    map_mul, map_pow, eval_X, eval_C, map_zero, map_one,
    Nat.cast_ofNat]
  ring

private lemma hasLorentzianSignature_pderiv_zero_iff {b c : ℝ} (hb : 0 < b) :
    (scalarHessian (pderiv 0 (cubicLorentzModel b c))).HasLorentzianSignature ↔ b ≤ 1 := by
  have hhom : (pderiv 0 (cubicLorentzModel b c)).IsHomogeneous 2 :=
    (isHomogeneous_cubicLorentzModel b c).pderiv (i := 0)
  rw [Matrix.hasLorentzianSignature_iff, ← QuadraticForm.hasLorentzianBound_iff,
    QuadraticForm.hasLorentzianBound_iff_exists_ker]
  simp_rw [scalarHessian_toQuadraticForm'_eq_two_mul_eval hhom, eval_pderiv_zero_cubicLorentzModel]
  constructor
  · rintro ⟨φ, hφ⟩
    let v₁ : Fin 4 → ℝ := ![1, 0, 0, 0]
    let v₂ : Fin 4 → ℝ := ![-1, 1, 1, 1]
    have hv1_ne : φ v₁ ≠ 0 := by
      intro h0
      have hle := hφ v₁ h0
      simp [v₁] at hle
      linarith
    let w : Fin 4 → ℝ := φ v₂ • v₁ - φ v₁ • v₂
    have hw : w ∈ LinearMap.ker φ := by
      simp [w, LinearMap.mem_ker, mul_comm]
    have hle := hφ w hw
    have hid : 2 * (3 * w 0 ^ 2 + 2 * w 0 * (w 1 + w 2 + w 3) +
        b * (w 1 * w 2 + w 1 * w 3 + w 2 * w 3)) =
        6 * φ v₂ ^ 2 - 6 * (1 - b) * φ v₁ ^ 2 := by
      simp [w, v₁, v₂]; ring
    rw [hid] at hle
    have hv1_sq : 0 < φ v₁ ^ 2 := sq_pos_of_ne_zero hv1_ne
    nlinarith [sq_nonneg (φ v₂)]
  · intro hb1
    let φ₀ : (Fin 4 → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun y ↦ y 0 + (y 1 + y 2 + y 3) / 3
        map_add' := fun u v ↦ by simp; ring
        map_smul' := fun r u ↦ by simp; ring }
    refine ⟨φ₀, fun y hy ↦ ?_⟩
    have hy0 : y 0 + (y 1 + y 2 + y 3) / 3 = 0 := hy
    have hid : 3 * y 0 ^ 2 + 2 * y 0 * (y 1 + y 2 + y 3) +
        b * (y 1 * y 2 + y 1 * y 3 + y 2 * y 3) =
        3 * (y 0 + (y 1 + y 2 + y 3) / 3) ^ 2 -
        ((1 - b) / 3) * (y 1 + y 2 + y 3) ^ 2 -
        (b / 6) * ((y 1 - y 2) ^ 2 + (y 1 - y 3) ^ 2 + (y 2 - y 3) ^ 2) := by ring
    rw [hid, hy0]
    nlinarith [sq_nonneg (y 1 + y 2 + y 3), sq_nonneg (y 1 - y 2),
      sq_nonneg (y 1 - y 3), sq_nonneg (y 2 - y 3)]

private lemma hasLorentzianSignature_of_pair_quad {q : MvPolynomial (Fin 4) ℝ}
    (hq : q.IsHomogeneous 2) {b c : ℝ} (hc : 0 < c) {p r : Fin 4}
    (heval : ∀ y : Fin 4 → ℝ,
      eval y q = y 0 ^ 2 + b * y 0 * (y p + y r) + b ^ 2 * c * y p * y r)
    (hc1 : c ≤ 1) : (scalarHessian q).HasLorentzianSignature := by
  rw [Matrix.hasLorentzianSignature_iff, ← QuadraticForm.hasLorentzianBound_iff,
    QuadraticForm.hasLorentzianBound_iff_exists_ker]
  simp_rw [scalarHessian_toQuadraticForm'_eq_two_mul_eval hq, heval]
  let φ : (Fin 4 → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun y ↦ y 0 + b * (y p + y r) / 2
      map_add' := fun u v ↦ by simp; ring
      map_smul' := fun k u ↦ by simp; ring }
  refine ⟨φ, fun y hy ↦ ?_⟩
  have hy0 : y 0 + b * (y p + y r) / 2 = 0 := hy
  have hid : y 0 ^ 2 + b * y 0 * (y p + y r) + b ^ 2 * c * y p * y r =
      (y 0 + b * (y p + y r) / 2) ^ 2 -
      b ^ 2 * (1 - c) * ((y p + y r) / 2) ^ 2 -
      b ^ 2 * c * ((y p - y r) / 2) ^ 2 := by ring
  rw [hid, hy0]
  have ht1 : 0 ≤ b ^ 2 * (1 - c) * ((y p + y r) / 2) ^ 2 :=
    mul_nonneg (mul_nonneg (sq_nonneg b) (sub_nonneg.mpr hc1)) (sq_nonneg _)
  have ht2 : 0 ≤ b ^ 2 * c * ((y p - y r) / 2) ^ 2 :=
    mul_nonneg (mul_nonneg (sq_nonneg b) hc.le) (sq_nonneg _)
  linarith

private lemma le_one_of_hasLorentzianSignature_pderiv_three {b c : ℝ} (hb : 0 < b)
    (h : (scalarHessian (pderiv 3 (cubicLorentzModel b c))).HasLorentzianSignature) : c ≤ 1 := by
  have hhom : (pderiv 3 (cubicLorentzModel b c)).IsHomogeneous 2 :=
    (isHomogeneous_cubicLorentzModel b c).pderiv (i := 3)
  rw [Matrix.hasLorentzianSignature_iff, ← QuadraticForm.hasLorentzianBound_iff,
    QuadraticForm.hasLorentzianBound_iff_exists_ker] at h
  simp_rw [scalarHessian_toQuadraticForm'_eq_two_mul_eval hhom,
    eval_pderiv_three_cubicLorentzModel] at h
  obtain ⟨φ, hφ⟩ := h
  let v₁ : Fin 4 → ℝ := ![1, 0, 0, 0]
  let v₂ : Fin 4 → ℝ := ![-b, 1, 1, 0]
  have hv1_ne : φ v₁ ≠ 0 := by
    intro h0
    have hle := hφ v₁ h0
    simp [v₁] at hle
    linarith
  let w : Fin 4 → ℝ := φ v₂ • v₁ - φ v₁ • v₂
  have hw : w ∈ LinearMap.ker φ := by
    simp [w, LinearMap.mem_ker, mul_comm]
  have hle := hφ w hw
  have hid : 2 * (w 0 ^ 2 + b * w 0 * (w 1 + w 2) + b ^ 2 * c * w 1 * w 2) =
      2 * φ v₂ ^ 2 - 2 * b ^ 2 * (1 - c) * φ v₁ ^ 2 := by
    simp [w, v₁, v₂]; ring
  rw [hid] at hle
  have hpos : 0 < b ^ 2 * φ v₁ ^ 2 := mul_pos (sq_pos_of_pos hb) (sq_pos_of_ne_zero hv1_ne)
  nlinarith [sq_nonneg (φ v₂)]

private lemma isLorentzian_cubicLorentzModel_iff {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    (cubicLorentzModel b c).IsLorentzian 3 ↔ b ≤ 1 ∧ c ≤ 1 := by
  have hhom := isHomogeneous_cubicLorentzModel b c
  have hmc := isMConvex_support_cubicLorentzModel hb hc
  have hnn := coeff_cubicLorentzModel_nonneg hb hc
  rw [show (3 : ℕ) = 0 + 3 from rfl, isLorentzian_succ_succ_succ_iff]
  have hpderiv_iff : ∀ i : Fin 4,
      (pderiv i (cubicLorentzModel b c)).IsLorentzian 2 ↔
        (scalarHessian (pderiv i (cubicLorentzModel b c))).HasLorentzianSignature := fun i ↦ by
    rw [isLorentzian_two_iff]
    refine ⟨fun h ↦ h.2.2.1, fun hsig ↦
      ⟨hhom.pderiv (i := i), fun m ↦ ?_, hsig, hmc.pderiv i⟩⟩
    rw [coeff_pderiv]
    exact mul_nonneg (hnn _) (by positivity)
  constructor
  · rintro ⟨_, _, hall⟩
    exact ⟨(hasLorentzianSignature_pderiv_zero_iff hb).mp ((hpderiv_iff 0).mp (hall 0)),
      le_one_of_hasLorentzianSignature_pderiv_three hb ((hpderiv_iff 3).mp (hall 3))⟩
  · rintro ⟨hb1, hc1⟩
    refine ⟨hhom, hmc, fun i ↦ (hpderiv_iff i).mpr ?_⟩
    fin_cases i
    · exact (hasLorentzianSignature_pderiv_zero_iff hb).mpr hb1
    · exact hasLorentzianSignature_of_pair_quad (hhom.pderiv (i := 1))
        hc (eval_pderiv_one_cubicLorentzModel b c) hc1
    · exact hasLorentzianSignature_of_pair_quad (hhom.pderiv (i := 2))
        hc (eval_pderiv_two_cubicLorentzModel b c) hc1
    · exact hasLorentzianSignature_of_pair_quad (hhom.pderiv (i := 3))
        hc (eval_pderiv_three_cubicLorentzModel b c) hc1

/-- **Proposition 5.7** (`\label{prop:cubiclorentzgen}`, `extensions--ergms.tex`, lines 360–364;
`\cite{mthesis}`, Theorem 6.2):
The cubic Markov random graph on `K_3` is Lorentzian if and only if `β_2 ≤ 0` and `β ≤ 0`. -/
theorem isLorentzianDist_cubicMarkov_iff (params : MarkovGraphParams) :
    IsLorentzianDist (markovGraphProb K3 params) ↔ params.βStar 2 ≤ 0 ∧ params.β ≤ 0 := by
  rw [isLorentzianDist_K3_iff_cubicLorentzModel,
    isLorentzian_cubicLorentzModel_iff (Real.exp_pos _) (Real.exp_pos _),
    Real.exp_le_one_iff, Real.exp_le_one_iff]
  have hc_pos : 0 < 2 / (9 * params.T) := by
    have := params.hT; positivity
  exact ⟨fun ⟨h1, h2⟩ ↦
      ⟨nonpos_of_mul_nonpos_right h1 hc_pos, nonpos_of_mul_nonpos_right h2 hc_pos⟩,
    fun ⟨h1, h2⟩ ↦
      ⟨mul_nonpos_of_nonneg_of_nonpos hc_pos.le h1,
        mul_nonpos_of_nonneg_of_nonpos hc_pos.le h2⟩⟩

/-- **Proposition 5.6** (`\label{prop:cubicedgetrianglelorentz}`, `extensions--ergms.tex`,
lines 354–358; `\cite{mthesis}`, Theorem 6.1):
The cubic edge-triangle Markov random graph (`β_2 = 0`) on `K_3` is Lorentzian if and only if
`β ≤ 0`. -/
theorem isLorentzianDist_cubicMarkov_edgeTriangle_iff (params : MarkovGraphParams)
    (hβ2 : params.βStar 2 = 0) :
    IsLorentzianDist (markovGraphProb K3 params) ↔ params.β ≤ 0 := by
  rw [isLorentzianDist_cubicMarkov_iff, hβ2]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨le_rfl, h⟩⟩

end CubicLorentzian

end Papers.arxiv_2404_09680
