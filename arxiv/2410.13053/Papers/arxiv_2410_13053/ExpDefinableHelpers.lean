module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toghrul Karimov, "Verification of Linear
   Dynamical Systems via O-Minimality of the Real Numbers", arXiv:2410.13053,
   https://arxiv.org/abs/2410.13053. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_13053.Defs

import Papers.arxiv_2410_13053.ScalingParamMat
import Papers.arxiv_2410_13053.OMinimality
import Papers.arxiv_2410_13053.RotationDynamics

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Baire.Lemmas

/-!
# `langExp` Definability, Rotation Group, and Baire-Category Helpers

This module provides foundational lemmas for `Papers.arxiv_2410_13053.InvariantNecessity`:

1. Group closure and topological continuity lemmas for `rotClosure D` and matrix inversion.
2. `langExp` definability combinators and the continuous-time polynomial-exponential scaling matrix
   `contScalingMat C ρ E t`.
3. 1D o-minimal asymptotic dichotomy lemmas and a Baire-category argument ruling out a `langExp`-
   definable subset of `(0, ε) × U_m` whose slices have empty interior yet accumulate on all of
   `U_m` as `u → 0⁺`.
-/

namespace Papers.arxiv_2410_13053

open Filter FirstOrder FirstOrder.Language Set
open scoped Topology Matrix

public section

/-! ### Helper lemmas for `rotClosure` group operations and matrix norms -/

private theorem abs_matrix_entry_le_matOpNorm {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (i k : Fin d) : |A i k| ≤ matOpNorm A := by
  let ek : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Pi.single k (1 : ℝ))
  have hek_norm : ‖ek‖ = 1 := by
    have hsq : ‖ek‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [ek, Real.norm_eq_abs, Pi.single_apply]
    nlinarith [norm_nonneg ek]
  have hle : ‖Matrix.toEuclideanLin A ek‖ ≤ matOpNorm A * ‖ek‖ :=
    norm_toEuclideanLin_le A ek
  rw [hek_norm, mul_one] at hle
  have hcomp : |(Matrix.toEuclideanLin A ek).ofLp i| ≤ ‖Matrix.toEuclideanLin A ek‖ := by
    simpa [Real.norm_eq_abs] using
      (PiLp.norm_apply_le (Matrix.toEuclideanLin A ek) i :
        ‖(Matrix.toEuclideanLin A ek).ofLp i‖ ≤ ‖Matrix.toEuclideanLin A ek‖)
  have hval : (Matrix.toEuclideanLin A ek).ofLp i = A i k := by
    rw [toEuclideanLin_apply_ofLp, Matrix.mulVec, dotProduct]
    simp [ek, Pi.single_apply]
  rw [hval] at hcomp
  exact hcomp.trans hle

theorem dist_flattenMatrix_mul_le {d : ℕ} (A B B' : Matrix (Fin d) (Fin d) ℝ) :
    dist (flattenMatrix (A * B)) (flattenMatrix (A * B')) ≤
      (d : ℝ) * matOpNorm A * dist (flattenMatrix B) (flattenMatrix B') := by
  have hnn : 0 ≤ (d : ℝ) * matOpNorm A * dist (flattenMatrix B) (flattenMatrix B') :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg d) (matOpNorm_nonneg A)) dist_nonneg
  rw [dist_pi_le_iff hnn]
  intro k
  let i := (finProdFinEquiv.symm k).1
  let j := (finProdFinEquiv.symm k).2
  change |(A * B) i j - (A * B') i j| ≤ _
  rw [Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib]
  calc |∑ l : Fin d, (A i l * B l j - A i l * B' l j)|
      ≤ ∑ l : Fin d, |A i l * (B l j - B' l j)| := by
        simpa [mul_sub] using
          Finset.abs_sum_le_sum_abs (fun l : Fin d ↦ A i l * (B l j - B' l j)) Finset.univ
    _ = ∑ l : Fin d, |A i l| * |B l j - B' l j| := by
        refine Finset.sum_congr rfl fun l _ ↦ abs_mul _ _
    _ ≤ ∑ _l : Fin d, matOpNorm A * dist (flattenMatrix B) (flattenMatrix B') := by
        refine Finset.sum_le_sum fun l _ ↦ mul_le_mul (abs_matrix_entry_le_matOpNorm A i l) ?_
          (abs_nonneg _) (matOpNorm_nonneg A)
        have hcomp := dist_le_pi_dist (flattenMatrix B) (flattenMatrix B') (finProdFinEquiv (l, j))
        simpa [flattenMatrix_finProdFinEquiv, Real.dist_eq] using hcomp
    _ = (d : ℝ) * matOpNorm A * dist (flattenMatrix B) (flattenMatrix B') := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

theorem rotClosure_inv_mul_mem {d : ℕ} {D : Matrix (Fin d) (Fin d) ℝ}
    (hD : IsRotationMatrix D) {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA : A ∈ rotClosure D) (hB : B ∈ rotClosure D) :
    A⁻¹ * B ∈ rotClosure D := by
  obtain ⟨r, l, h, β, P, hβ, hP⟩ := exists_sorted_rotBlockDiag hD
  have hrot := rotClosure_eq_conj_image hβ hP
  rw [hrot] at hA hB ⊢
  obtain ⟨z, hzK, rfl⟩ := hA
  obtain ⟨w, hwK, rfl⟩ := hB
  have hunit_mul_star : ∀ c : ℂ, c ∈ unitCircle → c * star c = 1 := fun c hc ↦ by
    rw [mem_unitCircle] at hc
    change c * starRingEnd ℂ c = 1
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hc, one_pow, Complex.ofReal_one]
  have hre : ∀ {u : Fin (r + l) → ℂ}, u ∈ kroneckerSet β →
      ∀ i : Fin r, (u (Fin.castAdd l i)).im = 0 := fun hu i ↦ by
    rcases mem_kroneckerSet_real_sign hβ hu i with hsign | hsign <;> simp [hsign]
  have hz_im : ∀ i : Fin r, (z (Fin.castAdd l i)).im = 0 := hre hzK
  have hw_im : ∀ i : Fin r, (w (Fin.castAdd l i)).im = 0 := hre hwK
  have hstar_im : ∀ i : Fin r, (star (z (Fin.castAdd l i))).im = 0 := fun i ↦ by
    change (starRingEnd ℂ (z (Fin.castAdd l i))).im = 0
    rw [Complex.conj_im, hz_im i, neg_zero]
  let q : Fin (r + l) → ℂ := fun i ↦ star (z i) * w i
  have hqK : q ∈ kroneckerSet β := by
    refine ⟨fun i ↦ ?_, fun k hk ↦ ?_⟩
    · rw [mem_unitCircle, norm_mul, norm_star, mem_unitCircle.mp (hzK.1 i),
        mem_unitCircle.mp (hwK.1 i), mul_one]
    · simp only [q, mem_multRelSet]
      have hz_nz : ∀ i, z i ≠ 0 := fun i h0 ↦ by
        have := mem_unitCircle.mp (hzK.1 i); rw [h0, norm_zero] at this; norm_num at this
      have hstar_inv : ∀ i, star (z i) = (z i)⁻¹ := fun i ↦ by
        apply mul_left_cancel₀ (hz_nz i)
        rw [hunit_mul_star _ (hzK.1 i), mul_inv_cancel₀ (hz_nz i)]
      simp_rw [hstar_inv, mul_zpow, inv_zpow, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
      rw [hzK.2 hk, hwK.2 hk, inv_one, mul_one]
  have hinv_eq : (P.1 * rotBlockDiag r l h z * P⁻¹.1)⁻¹ =
      P.1 * rotBlockDiag r l h (fun i ↦ star (z i)) * P⁻¹.1 := by
    apply Matrix.inv_eq_right_inv
    calc (P.1 * rotBlockDiag r l h z * P⁻¹.1) *
          (P.1 * rotBlockDiag r l h (fun i ↦ star (z i)) * P⁻¹.1)
        = P.1 * (rotBlockDiag r l h z * (P⁻¹.1 * P.1) *
            rotBlockDiag r l h (fun i ↦ star (z i))) * P⁻¹.1 := by simp only [Matrix.mul_assoc]
      _ = P.1 * (rotBlockDiag r l h z * rotBlockDiag r l h (fun i ↦ star (z i))) * P⁻¹.1 := by
          simp only [P.inv_mul, Matrix.mul_one]
      _ = P.1 * rotBlockDiag r l h (fun i ↦ z i * star (z i)) * P⁻¹.1 := by
          rw [rotBlockDiag_mul r l h hz_im hstar_im]
      _ = P.1 * rotBlockDiag r l h (fun _ ↦ 1) * P⁻¹.1 := by
          rw [show (fun i ↦ z i * star (z i)) = (fun _ ↦ (1 : ℂ)) from
            funext fun i ↦ hunit_mul_star _ (hzK.1 i)]
      _ = P.1 * 1 * P⁻¹.1 := by rw [rotBlockDiag_one]
      _ = 1 := by simp
  refine ⟨q, hqK, Eq.symm ?_⟩
  rw [hinv_eq]
  dsimp only
  calc P.1 * rotBlockDiag r l h (fun i ↦ star (z i)) * P⁻¹.1 *
        (P.1 * rotBlockDiag r l h w * P⁻¹.1)
      = P.1 * (rotBlockDiag r l h (fun i ↦ star (z i)) * (P⁻¹.1 * P.1) *
          rotBlockDiag r l h w) * P⁻¹.1 := by simp only [Matrix.mul_assoc]
    _ = P.1 * (rotBlockDiag r l h (fun i ↦ star (z i)) * rotBlockDiag r l h w) * P⁻¹.1 := by
        simp only [P.inv_mul, Matrix.mul_one]
    _ = P.1 * rotBlockDiag r l h q * P⁻¹.1 := by
        rw [rotBlockDiag_mul r l h hstar_im hw_im]

private theorem rotClosure_mul_mem {d : ℕ} {D : Matrix (Fin d) (Fin d) ℝ}
    (hD : IsRotationMatrix D) {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA : A ∈ rotClosure D) (hB : B ∈ rotClosure D) :
    A * B ∈ rotClosure D := by
  have hone : (1 : Matrix (Fin d) (Fin d) ℝ) ∈ rotClosure D := by
    simpa [pow_zero] using pow_mem_rotClosure D 0
  have h1 : A⁻¹ ∈ rotClosure D := by
    simpa using rotClosure_inv_mul_mem hD hA hone
  have h2 : (A⁻¹)⁻¹ * B ∈ rotClosure D := rotClosure_inv_mul_mem hD h1 hB
  have hA_det : IsUnit A.det :=
    (Matrix.isUnit_iff_isUnit_det A).mp ((rotation_matrix_closure_det_norm hD).1 A hA).2
  rwa [Matrix.nonsing_inv_nonsing_inv A hA_det] at h2

private theorem continuousOn_matrix_inv {d : ℕ} :
    ContinuousOn (Inv.inv : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ)
      { A : Matrix (Fin d) (Fin d) ℝ | A.det ≠ 0 } := by
  have hdet_cont : Continuous (fun A : Matrix (Fin d) (Fin d) ℝ ↦ A.det) :=
    Continuous.matrix_det (continuous_matrix fun a b ↦
      (continuous_apply b).comp (continuous_apply a))
  have hadj_cont : Continuous (fun A : Matrix (Fin d) (Fin d) ℝ ↦ A.adjugate) := by
    refine continuous_matrix fun i j ↦ ?_
    simp only [Matrix.adjugate_apply]
    refine Continuous.matrix_det (continuous_matrix fun a b ↦ ?_)
    by_cases h : a = j
    · subst h
      have : (fun x : Matrix (Fin d) (Fin d) ℝ ↦
          (x.updateRow a (Pi.single i (1 : ℝ))) a b) =
          fun _ ↦ ((Pi.single i (1 : ℝ) : Fin d → ℝ) b) := by
        ext x; simp
      rw [this]
      exact continuous_const
    · have : (fun x : Matrix (Fin d) (Fin d) ℝ ↦
          (x.updateRow j (Pi.single i (1 : ℝ))) a b) = fun x ↦ x a b := by
        ext x; simp [Matrix.updateRow_ne h]
      rw [this]
      exact (continuous_apply b).comp (continuous_apply a)
  have hcont : ContinuousOn (fun A : Matrix (Fin d) (Fin d) ℝ ↦ (A.det)⁻¹ • A.adjugate)
      { A | A.det ≠ 0 } :=
    (hdet_cont.continuousOn.inv₀ fun _ h ↦ h).smul hadj_cont.continuousOn
  refine hcont.congr fun A hA ↦ ?_
  rw [Matrix.inv_def, Ring.inverse_eq_inv A.det]

theorem exists_pow_inv_mul_mem_of_open_ge {d : ℕ} {D : Matrix (Fin d) (Fin d) ℝ}
    (hD : IsRotationMatrix D) {A₀ : Matrix (Fin d) (Fin d) ℝ} (hA₀ : A₀ ∈ rotClosure D)
    {U : Set (Matrix (Fin d) (Fin d) ℝ)} (hU : IsOpen U) (hne : (U ∩ rotClosure D).Nonempty)
    (N : ℕ) :
    ∃ n ≥ N, (D ^ n)⁻¹ * A₀ ∈ U := by
  obtain ⟨A₁, hA₁U, hA₁D⟩ := hne
  have hA₁_det : IsUnit A₁.det :=
    (Matrix.isUnit_iff_isUnit_det A₁).mp ((rotation_matrix_closure_det_norm hD).1 A₁ hA₁D).2
  have hA₀_det : IsUnit A₀.det :=
    (Matrix.isUnit_iff_isUnit_det A₀).mp ((rotation_matrix_closure_det_norm hD).1 A₀ hA₀).2
  have hone : (1 : Matrix (Fin d) (Fin d) ℝ) ∈ rotClosure D := by
    simpa [pow_zero] using pow_mem_rotClosure D 0
  have hA₁_inv : A₁⁻¹ ∈ rotClosure D := by
    simpa using rotClosure_inv_mul_mem hD hA₁D hone
  let C₀ : Matrix (Fin d) (Fin d) ℝ := A₀ * A₁⁻¹
  have hC₀_mem : C₀ ∈ rotClosure D := rotClosure_mul_mem hD hA₀ hA₁_inv
  let O : Set (Matrix (Fin d) (Fin d) ℝ) := { C | C.det ≠ 0 ∧ C⁻¹ * A₀ ∈ U }
  have hO_open : IsOpen O := by
    have hdet_cont : Continuous (fun A : Matrix (Fin d) (Fin d) ℝ ↦ A.det) :=
      Continuous.matrix_det (continuous_matrix fun a b ↦
        (continuous_apply b).comp (continuous_apply a))
    have hdet_open : IsOpen { C : Matrix (Fin d) (Fin d) ℝ | C.det ≠ 0 } :=
      isOpen_ne.preimage hdet_cont
    have hcont : ContinuousOn (fun C : Matrix (Fin d) (Fin d) ℝ ↦ C⁻¹ * A₀) { C | C.det ≠ 0 } :=
      continuousOn_matrix_inv.mul continuousOn_const
    exact hcont.isOpen_inter_preimage hdet_open hU
  have hC₀_unit : IsUnit C₀ := ((rotation_matrix_closure_det_norm hD).1 C₀ hC₀_mem).2
  have hC₀_det : C₀.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det C₀).mp hC₀_unit |>.ne_zero
  have hC₀_inv_eq : C₀⁻¹ * A₀ = A₁ := by
    have hinv : C₀⁻¹ = A₁ * A₀⁻¹ := by
      apply Matrix.inv_eq_right_inv
      calc (A₀ * A₁⁻¹) * (A₁ * A₀⁻¹)
          = A₀ * (A₁⁻¹ * A₁) * A₀⁻¹ := by simp only [Matrix.mul_assoc]
        _ = A₀ * A₀⁻¹ := by rw [Matrix.nonsing_inv_mul A₁ hA₁_det, Matrix.mul_one]
        _ = 1 := Matrix.mul_nonsing_inv A₀ hA₀_det
    rw [hinv, Matrix.mul_assoc, Matrix.nonsing_inv_mul A₀ hA₀_det, Matrix.mul_one]
  have hO_ne : (O ∩ rotClosure D).Nonempty :=
    ⟨C₀, ⟨hC₀_det, by rwa [hC₀_inv_eq]⟩, hC₀_mem⟩
  have hinf := rotation_matrix_closure_infinitely_often hD hO_open hO_ne
  obtain ⟨n, hnO, hnN⟩ := hinf.exists_gt N
  exact ⟨n, le_of_lt hnN, hnO.2⟩

/-! ### `langExp` definability combinators and continuous scaling matrix -/

private theorem mvPolynomial_term_exists_or (n : ℕ) (p : MvPolynomial (Fin n) ℝ) :
    ∃ t : langOR.Term (((Set.univ : Set ℝ) ⊕ Fin n) ⊕ Fin 0),
      ∀ (x : Fin n → ℝ) (xs : Fin 0 → ℝ),
        RealizeTermOR t (Sum.elim (Sum.elim (↑) x) xs) = MvPolynomial.eval x p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    exact ⟨Term.var (Sum.inl (Sum.inl ⟨a, trivial⟩)), fun x xs ↦ by simp⟩
  | add p q hp hq =>
    obtain ⟨tp, htp⟩ := hp
    obtain ⟨tq, htq⟩ := hq
    refine ⟨orAdd tp tq, fun x xs ↦ ?_⟩
    simp [realizeTermOR_orAdd, htp x xs, htq x xs]
  | mul_X p i hp =>
    obtain ⟨tp, htp⟩ := hp
    refine ⟨orMul tp (Term.var (Sum.inl (Sum.inr i))), fun x xs ↦ ?_⟩
    simp [realizeTermOR_orMul, htp x xs]

theorem isSemialgebraic_definable_langExp {n : ℕ} {K : Set (Fin n → ℝ)}
    (hK : TauCeti.IsSemialgebraic K) :
    @Set.Definable ℝ Set.univ langExp realExpStructure (Fin n) K := by
  let _ : langOR.Structure ℝ := realORStructure
  let _ : langExp.Structure ℝ := realExpStructure
  let _ : (LHom.sumInl : langOR →ᴸ langExp).IsExpansionOn ℝ := isExpansionOn_langExp_sumInl
  have hK_OR : (Set.univ : Set ℝ).Definable langOR K := by
    let ℬ : Set (Set (Fin n → ℝ)) := { s | (Set.univ : Set ℝ).Definable langOR s }
    have hℬ : MeasureTheory.IsSetAlgebra ℬ :=
      { empty_mem := Set.definable_empty
        compl_mem := fun _ hs ↦ hs.compl
        union_mem := fun _ _ hs ht ↦ hs.union ht }
    have hgen : (Set.range (fun p : MvPolynomial (Fin n) ℝ ↦ {x | MvPolynomial.eval x p = 0}) ∪
        Set.range (fun p : MvPolynomial (Fin n) ℝ ↦ {x | 0 < MvPolynomial.eval x p})) ⊆ ℬ := by
      rintro s (⟨p, rfl⟩ | ⟨p, rfl⟩)
      · obtain ⟨t, ht⟩ := mvPolynomial_term_exists_or n p
        change (Set.univ : Set ℝ).Definable langOR {x | MvPolynomial.eval x p = 0}
        rw [Set.definable_iff_exists_formula_sum]
        refine ⟨orEq t orZero, ?_⟩
        ext x
        have hreal : RealizeOR (orEq t orZero) (Sum.elim (↑) x) ↔ MvPolynomial.eval x p = 0 := by
          simpa [realizeOR_orEq, realizeTermOR_orZero] using
            iff_of_eq (congrArg (· = 0) (ht x default))
        exact hreal.symm.trans (realizeOR_iff_formula_realize _ _)
      · obtain ⟨t, ht⟩ := mvPolynomial_term_exists_or n p
        change (Set.univ : Set ℝ).Definable langOR {x | 0 < MvPolynomial.eval x p}
        rw [Set.definable_iff_exists_formula_sum]
        refine ⟨orLt orZero t, ?_⟩
        ext x
        have hreal : RealizeOR (orLt orZero t) (Sum.elim (↑) x) ↔ 0 < MvPolynomial.eval x p := by
          simpa [realizeOR_orLt, realizeTermOR_orZero] using
            iff_of_eq (congrArg (0 < ·) (ht x default))
        exact hreal.symm.trans (realizeOR_iff_formula_realize _ _)
    exact hℬ.generateSetAlgebra_subset hgen (TauCeti.isSemialgebraic_def.mp hK)
  exact hK_OR.map_expansion LHom.sumInl

theorem definable_exists_elim (L : FirstOrder.Language) [L.Structure ℝ]
    {α β : Type*} [Finite α] [Finite β] (S : Set (α ⊕ β → ℝ))
    (hS : (Set.univ : Set ℝ).Definable L S) :
    (Set.univ : Set ℝ).Definable L { x : α → ℝ | ∃ y : β → ℝ, Sum.elim x y ∈ S } := by
  have heq : { x : α → ℝ | ∃ y : β → ℝ, Sum.elim x y ∈ S } =
      (fun z : α ⊕ β → ℝ ↦ z ∘ Sum.inl) '' S := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨Sum.elim x y, hy, Sum.elim_comp_inl x y⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z ∘ Sum.inr, by simpa [Sum.elim_comp_inl_inr] using hz⟩
  rw [heq]
  exact hS.image_comp Sum.inl

theorem definable_forall_elim (L : FirstOrder.Language) [L.Structure ℝ]
    {α β : Type*} [Finite α] [Finite β] (S : Set (α ⊕ β → ℝ))
    (hS : (Set.univ : Set ℝ).Definable L S) :
    (Set.univ : Set ℝ).Definable L { x : α → ℝ | ∀ y : β → ℝ, Sum.elim x y ∈ S } := by
  have heq : { x : α → ℝ | ∀ y : β → ℝ, Sum.elim x y ∈ S } =
      ({ x : α → ℝ | ∃ y : β → ℝ, Sum.elim x y ∈ Sᶜ })ᶜ := by
    ext x
    simp
  rw [heq]
  exact (definable_exists_elim L Sᶜ hS.compl).compl

theorem definable_equiv_comp (L : FirstOrder.Language) [L.Structure ℝ]
    {α β : Type*} [Finite α] [Finite β] (e : α ≃ β) (S : Set (β → ℝ))
    (hS : (Set.univ : Set ℝ).Definable L S) :
    (Set.univ : Set ℝ).Definable L { x : α → ℝ | x ∘ e.symm ∈ S } := by
  have heq : { x : α → ℝ | x ∘ e.symm ∈ S } = (fun x : α → ℝ ↦ x ∘ e.symm) ⁻¹' S := rfl
  have heq2 : (fun x : α → ℝ ↦ x ∘ e.symm) ⁻¹' S = (fun y : β → ℝ ↦ y ∘ e) '' S := by
    ext x
    simp only [Set.mem_preimage, Set.mem_image]
    constructor
    · intro hx; exact ⟨x ∘ e.symm, hx, by ext i; simp⟩
    · rintro ⟨y, hy, rfl⟩; simpa [Function.comp_assoc] using hy
  rw [heq, heq2]
  exact hS.image_comp e

/-- Real constant term in `langExp` with parameters in `Set.univ : Set ℝ`. -/
@[expose] def expConstTerm {α : Type*} (c : ℝ) :
    langExp.Term (((Set.univ : Set ℝ) ⊕ α) ⊕ Fin 0) :=
  Term.var (Sum.inl (Sum.inl ⟨c, trivial⟩))

/-- Free variable term in `langExp`. -/
@[expose] def expVarTerm {α : Type*} (i : α) :
    langExp.Term (((Set.univ : Set ℝ) ⊕ α) ⊕ Fin 0) :=
  Term.var (Sum.inl (Sum.inr i))

/-- Addition of two `langExp` terms. -/
@[expose] def expAddTerm {α : Type*} (t₁ t₂ : langExp.Term α) : langExp.Term α :=
  Term.func (Sum.inl (Sum.inl FirstOrder.Ring.addFunc)) ![t₁, t₂]

/-- Subtraction of two `langExp` terms. -/
@[expose] def expSubTerm {α : Type*} (t₁ t₂ : langExp.Term α) : langExp.Term α :=
  Term.func (Sum.inl (Sum.inl FirstOrder.Ring.addFunc))
    ![t₁, Term.func (Sum.inl (Sum.inl FirstOrder.Ring.negFunc)) ![t₂] ]

/-- Multiplication of two `langExp` terms. -/
@[expose] def expMulTerm {α : Type*} (t₁ t₂ : langExp.Term α) : langExp.Term α :=
  Term.func (Sum.inl (Sum.inl FirstOrder.Ring.mulFunc)) ![t₁, t₂]

/-- Exponential `exp(t)` of a `langExp` term. -/
@[expose] def expExpTerm {α : Type*} (t : langExp.Term α) : langExp.Term α :=
  Term.func (Sum.inr expFunc.exp) ![t]

theorem realize_expConstTerm {α : Type*} (c : ℝ) (v : α → ℝ) (xs : Fin 0 → ℝ) :
    @FirstOrder.Language.Term.realize langExp ℝ realExpStructure _
      (Sum.elim (Sum.elim (↑) v) xs) (expConstTerm c) = c := by
  simp [expConstTerm]

theorem realize_expVarTerm {α : Type*} (i : α) (v : α → ℝ) (xs : Fin 0 → ℝ) :
    @FirstOrder.Language.Term.realize langExp ℝ realExpStructure _
      (Sum.elim (Sum.elim (↑) v) xs) (expVarTerm i) = v i := by
  simp [expVarTerm]

theorem realize_expAddTerm {α : Type*} (t₁ t₂ : langExp.Term α) (w : α → ℝ) :
    @FirstOrder.Language.Term.realize langExp ℝ realExpStructure _ w (expAddTerm t₁ t₂) =
      @FirstOrder.Language.Term.realize langExp ℝ realExpStructure _ w t₁ +
      @FirstOrder.Language.Term.realize langExp ℝ realExpStructure _ w t₂ := by
  simp [expAddTerm]

theorem realize_expSubTerm {α : Type*} (t₁ t₂ : langExp.Term α) (w : α → ℝ) :
    @FirstOrder.Language.Term.realize langExp ℝ realExpStructure _ w (expSubTerm t₁ t₂) =
      @FirstOrder.Language.Term.realize langExp ℝ realExpStructure _ w t₁ -
      @FirstOrder.Language.Term.realize langExp ℝ realExpStructure _ w t₂ := by
  simp [expSubTerm, sub_eq_add_neg]

theorem realize_expMulTerm {α : Type*} (t₁ t₂ : langExp.Term α) (w : α → ℝ) :
    @FirstOrder.Language.Term.realize langExp ℝ realExpStructure _ w (expMulTerm t₁ t₂) =
      @FirstOrder.Language.Term.realize langExp ℝ realExpStructure _ w t₁ *
      @FirstOrder.Language.Term.realize langExp ℝ realExpStructure _ w t₂ := by
  simp [expMulTerm]

theorem realize_expExpTerm {α : Type*} (t : langExp.Term α) (w : α → ℝ) :
    @FirstOrder.Language.Term.realize langExp ℝ realExpStructure _ w (expExpTerm t) =
      Real.exp (@FirstOrder.Language.Term.realize langExp ℝ realExpStructure _ w t) := by
  simp [expExpTerm]

/-- Finite sum over `Fin k` of `langExp` terms. -/
@[expose] def expFinSumTerm {α : Type*} :
    (k : ℕ) → (Fin k → langExp.Term (((Set.univ : Set ℝ) ⊕ α) ⊕ Fin 0)) →
    langExp.Term (((Set.univ : Set ℝ) ⊕ α) ⊕ Fin 0)
  | 0, _ => expConstTerm 0
  | k + 1, f => expAddTerm (expFinSumTerm k (fun i ↦ f i.castSucc)) (f (Fin.last k))

theorem realize_expFinSumTerm {α : Type*} (k : ℕ)
    (f : Fin k → langExp.Term (((Set.univ : Set ℝ) ⊕ α) ⊕ Fin 0))
    (v : α → ℝ) (xs : Fin 0 → ℝ) :
    @FirstOrder.Language.Term.realize langExp ℝ realExpStructure _
      (Sum.elim (Sum.elim (↑) v) xs) (expFinSumTerm k f) =
      ∑ i : Fin k, @FirstOrder.Language.Term.realize langExp ℝ realExpStructure _
        (Sum.elim (Sum.elim (↑) v) xs) (f i) := by
  induction k with
  | zero => simp [expFinSumTerm, realize_expConstTerm]
  | succ k ih =>
    rw [expFinSumTerm, realize_expAddTerm, ih (fun i ↦ f i.castSucc), Fin.sum_univ_castSucc]

/-- Rising/falling factorial `t * (t - 1) * ... * (t - r + 1)` encoded as a `langExp` term. -/
@[expose] def expFallFactTerm {α : Type*}
    (tVar : langExp.Term (((Set.univ : Set ℝ) ⊕ α) ⊕ Fin 0)) :
    ℕ → langExp.Term (((Set.univ : Set ℝ) ⊕ α) ⊕ Fin 0)
  | 0 => expConstTerm 1
  | r + 1 => expMulTerm (expFallFactTerm tVar r) (expSubTerm tVar (expConstTerm (r : ℝ)))

private theorem realize_expFallFactTerm {α : Type*}
    (tVar : langExp.Term (((Set.univ : Set ℝ) ⊕ α) ⊕ Fin 0)) (r : ℕ)
    (v : α → ℝ) (xs : Fin 0 → ℝ) :
    @FirstOrder.Language.Term.realize langExp ℝ realExpStructure _
      (Sum.elim (Sum.elim (↑) v) xs) (expFallFactTerm tVar r) =
      fallFactR (@FirstOrder.Language.Term.realize langExp ℝ realExpStructure _
        (Sum.elim (Sum.elim (↑) v) xs) tVar) r := by
  induction r with
  | zero => simp [expFallFactTerm, realize_expConstTerm]; rfl
  | succ r ih =>
    rw [expFallFactTerm, realize_expMulTerm, realize_expSubTerm, realize_expConstTerm, ih]
    rfl

/-- Continuous-time analytic interpolation of `C^t` for real `t`, matching `C^n` at integers
`n ≥ d` when `(ρ, E)` is the positive spectral decomposition of `C`. -/
noncomputable def contScalingMat {d m : ℕ} (C : Matrix (Fin d) (Fin d) ℝ)
    (ρ : Fin m → ℝ) (E : Fin (m + 1) → Matrix (Fin d) (Fin d) ℝ) (t : ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  scalingParamMat C ρ E (fun j ↦ Real.exp (t * Real.log (ρ j))) t

/-- `langExp` term encoding the `(p, q)` entry of `contScalingMat C ρ E t`. -/
noncomputable def contScalingEntryTerm {d m : ℕ} (C : Matrix (Fin d) (Fin d) ℝ)
    (ρ : Fin m → ℝ) (E : Fin (m + 1) → Matrix (Fin d) (Fin d) ℝ)
    {α : Type*} (tVar : langExp.Term (((Set.univ : Set ℝ) ⊕ α) ⊕ Fin 0))
    (p q : Fin d) : langExp.Term (((Set.univ : Set ℝ) ⊕ α) ⊕ Fin 0) :=
  expFinSumTerm m fun j ↦
    expMulTerm (expExpTerm (expMulTerm tVar (expConstTerm (Real.log (ρ j)))))
      (expFinSumTerm d fun r ↦
        let c : ℝ := ((Nat.factorial r.val : ℝ)⁻¹ * (ρ j)⁻¹ ^ r.val) *
          (((C - ρ j • (1 : Matrix (Fin d) (Fin d) ℝ)) ^ r.val * E j.succ) p q)
        expMulTerm (expConstTerm c) (expFallFactTerm tVar r.val))

theorem realize_contScalingEntryTerm {d m : ℕ} (C : Matrix (Fin d) (Fin d) ℝ)
    (ρ : Fin m → ℝ) (E : Fin (m + 1) → Matrix (Fin d) (Fin d) ℝ)
    {α : Type*} (tVar : langExp.Term (((Set.univ : Set ℝ) ⊕ α) ⊕ Fin 0))
    (p q : Fin d) (v : α → ℝ) (xs : Fin 0 → ℝ) :
    @FirstOrder.Language.Term.realize langExp ℝ realExpStructure _
      (Sum.elim (Sum.elim (↑) v) xs) (contScalingEntryTerm C ρ E tVar p q) =
      contScalingMat C ρ E
        (@FirstOrder.Language.Term.realize langExp ℝ realExpStructure _
          (Sum.elim (Sum.elim (↑) v) xs) tVar) p q := by
  simp only [contScalingEntryTerm, contScalingMat, scalingParamMat_eq_sum,
    realize_expFinSumTerm, realize_expMulTerm, realize_expExpTerm, realize_expConstTerm,
    realize_expFallFactTerm]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hbin : binomR
      (@FirstOrder.Language.Term.realize langExp ℝ realExpStructure _
        (Sum.elim (Sum.elim (↑) v) xs) tVar) r.val =
      (Nat.factorial r.val : ℝ)⁻¹ * fallFactR
        (@FirstOrder.Language.Term.realize langExp ℝ realExpStructure _
          (Sum.elim (Sum.elim (↑) v) xs) tVar) r.val := by
    have hfac := binomR_mul_factorial
      (@FirstOrder.Language.Term.realize langExp ℝ realExpStructure _
        (Sum.elim (Sum.elim (↑) v) xs) tVar) r.val
    have hne : (Nat.factorial r.val : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r.val)
    calc binomR _ r.val
        = (binomR _ r.val * (Nat.factorial r.val : ℝ)) * (Nat.factorial r.val : ℝ)⁻¹ := by
          field_simp [hne]
      _ = _ := by rw [hfac, mul_comm]
  rw [hbin]
  ring

theorem definable_langExp_termEq {α : Type*}
    (t₁ t₂ : langExp.Term (((Set.univ : Set ℝ) ⊕ α) ⊕ Fin 0)) :
    @Set.Definable ℝ Set.univ langExp realExpStructure α
      { v : α → ℝ |
        @FirstOrder.Language.Term.realize langExp ℝ realExpStructure _
          (Sum.elim (Sum.elim (↑) v) default) t₁ =
        @FirstOrder.Language.Term.realize langExp ℝ realExpStructure _
          (Sum.elim (Sum.elim (↑) v) default) t₂ } := by
  let _ : langExp.Structure ℝ := realExpStructure
  rw [Set.definable_iff_exists_formula_sum]
  refine ⟨BoundedFormula.equal t₁ t₂, ?_⟩
  ext v
  simp only [Set.mem_ofPred_eq, Formula.Realize, BoundedFormula.Realize]
  exact iff_of_eq (congrArg₂ (· = ·)
    (congrArg (fun f ↦ Term.realize (Sum.elim (Sum.elim (↑) v) f) t₁) (Subsingleton.elim _ _))
    (congrArg (fun f ↦ Term.realize (Sum.elim (Sum.elim (↑) v) f) t₂) (Subsingleton.elim _ _)))

theorem definable_langExp_termLe {α : Type*}
    (t₁ t₂ : langExp.Term (((Set.univ : Set ℝ) ⊕ α) ⊕ Fin 0)) :
    @Set.Definable ℝ Set.univ langExp realExpStructure α
      { v : α → ℝ |
        @FirstOrder.Language.Term.realize langExp ℝ realExpStructure _
          (Sum.elim (Sum.elim (↑) v) default) t₁ ≤
        @FirstOrder.Language.Term.realize langExp ℝ realExpStructure _
          (Sum.elim (Sum.elim (↑) v) default) t₂ } := by
  let _ : langExp.Structure ℝ := realExpStructure
  rw [Set.definable_iff_exists_formula_sum]
  refine ⟨BoundedFormula.rel (Sum.inl (Sum.inr FirstOrder.Language.orderRel.le)) ![t₁, t₂], ?_⟩
  ext v
  simp only [Set.mem_ofPred_eq, Formula.Realize]
  refine Iff.trans ?_ (realizeBoundedExp_rel_le ![t₁, t₂] (Sum.elim (↑) v)
    (@default (Fin 0 → ℝ) Unique.instInhabited)).symm
  exact iff_of_eq (congrArg₂ (· ≤ ·)
    (congrArg (fun f ↦ Term.realize (Sum.elim (Sum.elim (↑) v) f) t₁) (Subsingleton.elim _ _))
    (congrArg (fun f ↦ Term.realize (Sum.elim (Sum.elim (↑) v) f) t₂) (Subsingleton.elim _ _)))

theorem definable_langExp_termLt {α : Type*}
    (t₁ t₂ : langExp.Term (((Set.univ : Set ℝ) ⊕ α) ⊕ Fin 0)) :
    @Set.Definable ℝ Set.univ langExp realExpStructure α
      { v : α → ℝ |
        @FirstOrder.Language.Term.realize langExp ℝ realExpStructure _
          (Sum.elim (Sum.elim (↑) v) default) t₁ <
        @FirstOrder.Language.Term.realize langExp ℝ realExpStructure _
          (Sum.elim (Sum.elim (↑) v) default) t₂ } := by
  let _ : langExp.Structure ℝ := realExpStructure
  have heq : { v : α → ℝ |
        @FirstOrder.Language.Term.realize langExp ℝ realExpStructure _
          (Sum.elim (Sum.elim (↑) v) default) t₁ <
        @FirstOrder.Language.Term.realize langExp ℝ realExpStructure _
          (Sum.elim (Sum.elim (↑) v) default) t₂ } =
      { v : α → ℝ |
        @FirstOrder.Language.Term.realize langExp ℝ realExpStructure _
          (Sum.elim (Sum.elim (↑) v) default) t₁ ≤
        @FirstOrder.Language.Term.realize langExp ℝ realExpStructure _
          (Sum.elim (Sum.elim (↑) v) default) t₂ } ∩
      ({ v : α → ℝ |
        @FirstOrder.Language.Term.realize langExp ℝ realExpStructure _
          (Sum.elim (Sum.elim (↑) v) default) t₁ =
        @FirstOrder.Language.Term.realize langExp ℝ realExpStructure _
          (Sum.elim (Sum.elim (↑) v) default) t₂ })ᶜ := by
    ext v; simp [lt_iff_le_and_ne]
  rw [heq]
  exact (definable_langExp_termLe t₁ t₂).inter (definable_langExp_termEq t₁ t₂).compl

theorem contScalingMat_pow_eq {d m : ℕ} {C : Matrix (Fin d) (Fin d) ℝ}
    {ρ : Fin m → ℝ} {E : Fin (m + 1) → Matrix (Fin d) (Fin d) ℝ}
    (hρ_pos : ∀ j, 0 < ρ j) (hsum : (∑ i : Fin (m + 1), E i) = 1)
    (hidem : ∀ i, E i * E i = E i) (horth : ∀ i j, i ≠ j → E i * E j = 0)
    (hcomm : ∀ i, C * E i = E i * C) (hnilp0 : (C * E 0) ^ d = 0)
    (hnilp : ∀ j : Fin m, ((C - ρ j • (1 : Matrix (Fin d) (Fin d) ℝ)) * E j.succ) ^ d = 0)
    {n : ℕ} (hn : d ≤ n) :
    contScalingMat C ρ E (n : ℝ) = C ^ n := by
  have heq : (fun j : Fin m ↦ Real.exp ((n : ℝ) * Real.log (ρ j))) = fun j ↦ ρ j ^ n := by
    ext j
    rw [mul_comm (n : ℝ), ← Real.rpow_def_of_pos (hρ_pos j), Real.rpow_natCast]
  rw [contScalingMat, heq]
  exact scalingParamMat_pow_eq hρ_pos hsum hidem horth hcomm hnilp0 hnilp hn

theorem pow_mul_contScalingMat {d m : ℕ} {C : Matrix (Fin d) (Fin d) ℝ}
    {ρ : Fin m → ℝ} {E : Fin (m + 1) → Matrix (Fin d) (Fin d) ℝ}
    (hρ_pos : ∀ j, 0 < ρ j) (hidem : ∀ i, E i * E i = E i) (hcomm : ∀ i, C * E i = E i * C)
    (hnilp : ∀ j : Fin m, ((C - ρ j • (1 : Matrix (Fin d) (Fin d) ℝ)) * E j.succ) ^ d = 0)
    (t : ℝ) (k : ℕ) :
    C ^ k * contScalingMat C ρ E t = contScalingMat C ρ E (t + (k : ℝ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Matrix.mul_assoc, ih]
    have hstep := mul_scalingParamMat hρ_pos hidem hcomm hnilp
      (fun j ↦ Real.exp ((t + (k : ℝ)) * Real.log (ρ j))) (t + (k : ℝ))
    have hexp : (fun j : Fin m ↦ ρ j * Real.exp ((t + (k : ℝ)) * Real.log (ρ j))) =
        fun j : Fin m ↦ Real.exp ((t + ((k + 1 : ℕ) : ℝ)) * Real.log (ρ j)) := by
      ext j
      calc ρ j * Real.exp ((t + (k : ℝ)) * Real.log (ρ j))
          = Real.exp (Real.log (ρ j)) * Real.exp ((t + (k : ℝ)) * Real.log (ρ j)) := by
            rw [Real.exp_log (hρ_pos j)]
        _ = Real.exp (Real.log (ρ j) + (t + (k : ℝ)) * Real.log (ρ j)) := by
            rw [← Real.exp_add]
        _ = Real.exp ((t + ((k + 1 : ℕ) : ℝ)) * Real.log (ρ j)) := by
            congr 1; push_cast; ring
    simpa [contScalingMat, hexp, add_assoc] using hstep

theorem contScalingMat_comm_pow {d m : ℕ} {C D : Matrix (Fin d) (Fin d) ℝ}
    {ρ : Fin m → ℝ} {E : Fin (m + 1) → Matrix (Fin d) (Fin d) ℝ}
    (hρ_st : StrictMono ρ) (hρ_pos : ∀ j, 0 < ρ j)
    (hsum : (∑ i : Fin (m + 1), E i) = 1) (hidem : ∀ i, E i * E i = E i)
    (hcomm : ∀ i, C * E i = E i * C) (hnilp0 : (C * E 0) ^ d = 0)
    (hnilp : ∀ j : Fin m, ((C - ρ j • (1 : Matrix (Fin d) (Fin d) ℝ)) * E j.succ) ^ d = 0)
    (hCD : C * D = D * C) (t : ℝ) (k : ℕ) :
    D ^ k * contScalingMat C ρ E t = contScalingMat C ρ E t * D ^ k := by
  have hDkC : D ^ k * C = C * D ^ k := (Commute.pow_left hCD.symm k).eq
  exact scalingParamMat_comm_of_comm_C hρ_st hρ_pos hsum hidem hcomm hnilp0 hnilp hDkC _ t

/-! ### 1D O-Minimal & Baire-Category Dichotomy Lemmas -/

theorem exists_Ici_subset_of_unbounded_definable₁ (L : FirstOrder.Language) [L.Structure ℝ]
    (ι : langOR →ᴸ L) (homin : IsOMinimalExpansion L ι)
    {P : Set ℝ} (hP_def : (Set.univ : Set ℝ).Definable L { v : Fin 1 → ℝ | v 0 ∈ P })
    (hP_unbdd : ∀ M : ℝ, ∃ t ∈ P, M ≤ t) :
    ∃ T₀ : ℝ, Set.Ici T₀ ⊆ P := by
  let e : ℝ ≃ₜ (Fin 1 → ℝ) := (Homeomorph.funUnique (Fin 1) ℝ).symm
  let T : Set (Fin 1 → ℝ) := { v : Fin 1 → ℝ | v 0 ∈ P }
  let S : Set ℝ := e ⁻¹' T
  have hS_eq : S = P := by ext t; simp [S, T, e]
  rw [← hS_eq]
  have hT_fin := homin.2 1 T hP_def
  have hS_fin : (connectedComponentIn S '' S).Finite := by
    have hmap : ∀ t ∈ S, connectedComponentIn S t = e ⁻¹' connectedComponentIn T (e t) := by
      intro t ht
      have heq : e '' connectedComponentIn S t = connectedComponentIn T (e t) := by
        have h := Homeomorph.image_connectedComponentIn e (s := S) (x := t) ht
        rwa [e.image_preimage] at h
      rw [← heq, Set.preimage_image_eq _ e.injective]
    have hsub : connectedComponentIn S '' S ⊆
        (Set.preimage e) '' (connectedComponentIn T '' T) := by
      rintro _ ⟨t, ht, rfl⟩
      exact ⟨connectedComponentIn T (e t), ⟨e t, ht, rfl⟩, (hmap t ht).symm⟩
    exact (hT_fin.image (Set.preimage e)).subset hsub
  have hS_unbdd : ∀ M : ℝ, ∃ t ∈ S, M ≤ t := by rwa [hS_eq]
  have hex_unbdd : ∃ C ∈ connectedComponentIn S '' S, ∀ M : ℝ, ∃ t ∈ C, M ≤ t := by
    by_contra hall
    push Not at hall
    have hbd : ∀ C : Set ℝ, ∃ M : ℝ, C ∈ connectedComponentIn S '' S → ∀ t ∈ C, t < M :=
      fun C ↦ by
        by_cases hC : C ∈ connectedComponentIn S '' S
        · obtain ⟨M, hM⟩ := hall C hC; exact ⟨M, fun _ ↦ hM⟩
        · exact ⟨0, fun h ↦ absurd h hC⟩
    choose Mf hMf using hbd
    let Mmax : ℝ := hS_fin.toFinset.sup'
      (by
        obtain ⟨t0, ht0, _⟩ := hS_unbdd 0
        exact ⟨connectedComponentIn S t0, hS_fin.mem_toFinset.mpr ⟨t0, ht0, rfl⟩⟩) Mf
    obtain ⟨t, htS, htM⟩ := hS_unbdd Mmax
    have hC_mem : connectedComponentIn S t ∈ connectedComponentIn S '' S := ⟨t, htS, rfl⟩
    have hlt : t < Mf (connectedComponentIn S t) :=
      hMf _ hC_mem t (mem_connectedComponentIn htS)
    have hle : Mf (connectedComponentIn S t) ≤ Mmax :=
      Finset.le_sup' Mf (hS_fin.mem_toFinset.mpr hC_mem)
    linarith
  obtain ⟨_, ⟨t₀, ht₀S, rfl⟩, hC₀_unbdd⟩ := hex_unbdd
  have hC₀_ord : (connectedComponentIn S t₀).OrdConnected :=
    isPreconnected_iff_ordConnected.mp isPreconnected_connectedComponentIn
  refine ⟨t₀, fun t ht ↦ ?_⟩
  obtain ⟨t₁, ht₁C, ht₁⟩ := hC₀_unbdd t
  exact connectedComponentIn_subset S t₀
    (hC₀_ord.out (mem_connectedComponentIn ht₀S) ht₁C ⟨ht, ht₁⟩)

theorem tendsto_of_bounded_definable_graph (L : FirstOrder.Language) [L.Structure ℝ]
    (ι : langOR →ᴸ L) (homin : IsOMinimalExpansion L ι)
    {T₀ R : ℝ} {f : ℝ → ℝ}
    (hgraph : (Set.univ : Set ℝ).Definable L
      { v : Fin 2 → ℝ | T₀ ≤ v 0 ∧ v 1 = f (v 0) })
    (hf_bdd : ∀ t ≥ T₀, |f t| ≤ R) :
    ∃ a : ℝ, Filter.Tendsto f Filter.atTop (𝓝 a) := by
  let _ : langOR.Structure ℝ := realORStructure
  let _ : ι.IsExpansionOn ℝ := homin.1
  let G : Set (Fin 1 ⊕ Fin 1 → ℝ) :=
    (fun w : Fin 1 ⊕ Fin 1 → ℝ ↦ ![w (Sum.inl 0), w (Sum.inr 0)]) ⁻¹'
      { v : Fin 2 → ℝ | T₀ ≤ v 0 ∧ v 1 = f (v 0) }
  have hG_def : (Set.univ : Set ℝ).Definable L G := by
    let e : Fin 1 ⊕ Fin 1 ≃ Fin 2 :=
      { toFun := fun | Sum.inl _ => 0 | Sum.inr _ => 1
        invFun := fun | ⟨0, _⟩ => Sum.inl 0 | ⟨1, _⟩ => Sum.inr 0
        left_inv := fun | Sum.inl ⟨0, _⟩ => rfl | Sum.inr ⟨0, _⟩ => rfl
        right_inv := fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl }
    have hcomp := definable_equiv_comp L e { v : Fin 2 → ℝ | T₀ ≤ v 0 ∧ v 1 = f (v 0) } hgraph
    have hset : G = { w : Fin 1 ⊕ Fin 1 → ℝ |
        w ∘ e.symm ∈ { v : Fin 2 → ℝ | T₀ ≤ v 0 ∧ v 1 = f (v 0) } } := by
      ext w
      simp only [G, Set.mem_preimage, Set.mem_ofPred_eq]
      refine iff_of_eq (congrArg (fun u : Fin 2 → ℝ ↦ T₀ ≤ u 0 ∧ u 1 = f (u 0)) ?_)
      ext i; fin_cases i <;> rfl
    rw [hset]
    exact hcomp
  have hupper_def : ∀ c : ℝ,
      (Set.univ : Set ℝ).Definable L { v : Fin 1 → ℝ | v 0 ∈ { t : ℝ | T₀ ≤ t ∧ c < f t } } := by
    intro c
    let Hc : Set (Fin 1 ⊕ Fin 1 → ℝ) := G ∩ { w : Fin 1 ⊕ Fin 1 → ℝ | c < w (Sum.inr 0) }
    have hHc : (Set.univ : Set ℝ).Definable L Hc := by
      refine hG_def.inter ?_
      apply Set.Definable.map_expansion _ ι
      rw [Set.definable_iff_exists_formula_sum]
      let tc : langOR.Term (((Set.univ : Set ℝ) ⊕ (Fin 1 ⊕ Fin 1)) ⊕ Fin 0) :=
        Term.var (Sum.inl (Sum.inl ⟨c, trivial⟩))
      let tr : langOR.Term (((Set.univ : Set ℝ) ⊕ (Fin 1 ⊕ Fin 1)) ⊕ Fin 0) :=
        Term.var (Sum.inl (Sum.inr (Sum.inr 0)))
      refine ⟨orLt tc tr, ?_⟩
      ext w
      have hreal : RealizeOR (orLt tc tr) (Sum.elim (↑) w) ↔ c < w (Sum.inr 0) := by
        simp [tc, tr, realizeOR_orLt, realizeTermOR_var]
      exact hreal.symm.trans (realizeOR_iff_formula_realize _ _)
    have hex := definable_exists_elim L Hc hHc
    have hset : { v : Fin 1 → ℝ | v 0 ∈ { t : ℝ | T₀ ≤ t ∧ c < f t } } =
        { x : Fin 1 → ℝ | ∃ y : Fin 1 → ℝ, Sum.elim x y ∈ Hc } := by
      ext v
      simp only [Set.mem_ofPred_eq, Hc, G, Set.mem_inter_iff, Set.mem_preimage]
      constructor
      · rintro ⟨hT, hf⟩
        exact ⟨fun _ ↦ f (v 0), ⟨hT, rfl⟩, hf⟩
      · rintro ⟨y, ⟨hT, hy⟩, hcy⟩
        exact ⟨hT, hy ▸ hcy⟩
    rw [hset]
    exact hex
  let S_ub : Set ℝ := { c : ℝ | ∃ Tc : ℝ, ∀ t ≥ Tc, f t ≤ c }
  have hS_ne : S_ub.Nonempty := ⟨R, T₀, fun t ht ↦ (abs_le.mp (hf_bdd t ht)).2⟩
  have hS_bdd : BddBelow S_ub := by
    refine ⟨-R, fun c ⟨Tc, hTc⟩ ↦ ?_⟩
    have h1 : -R ≤ f (max T₀ Tc) := (abs_le.mp (hf_bdd _ (le_max_left _ _))).1
    have h2 : f (max T₀ Tc) ≤ c := hTc _ (le_max_right _ _)
    linarith
  let a : ℝ := sInf S_ub
  refine ⟨a, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨c, ⟨Tc, hTc⟩, hc_lt⟩ := exists_lt_of_csInf_lt hS_ne (by linarith : a < a + ε)
  have hnot_mem : a - ε / 2 ∉ S_ub := by
    intro hmem
    have hle := csInf_le hS_bdd hmem
    linarith
  have hunbdd : ∀ M : ℝ, ∃ t ∈ { t : ℝ | T₀ ≤ t ∧ a - ε / 2 < f t }, M ≤ t := by
    intro M
    by_contra hnone
    push Not at hnone
    apply hnot_mem
    refine ⟨max T₀ M, fun t ht ↦ ?_⟩
    by_contra hgt
    push Not at hgt
    exact absurd (hnone t ⟨le_trans (le_max_left _ _) ht, hgt⟩)
      (not_lt.mpr (le_trans (le_max_right _ _) ht))
  obtain ⟨T', hT'⟩ := exists_Ici_subset_of_unbounded_definable₁ L ι homin
    (hupper_def (a - ε / 2)) hunbdd
  refine ⟨max Tc (max T₀ T'), fun t ht ↦ ?_⟩
  have ht1 : f t ≤ c := hTc t (le_trans (le_max_left _ _) ht)
  have ht2 : a - ε / 2 < f t :=
    (hT' (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) ht)).2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

private theorem exists_open_subset_of_iUnion_definable (L : FirstOrder.Language) [L.Structure ℝ]
    (ι : langOR →ᴸ L) (homin : IsOMinimalExpansion L ι) {m₀ : ℕ}
    {V₁ : Set (Fin m₀ → ℝ)} (hV₁o : IsOpen V₁) (hV₁ne : V₁.Nonempty)
    (C : ℕ → Set (Fin m₀ → ℝ)) (hC_def : ∀ k : ℕ, (Set.univ : Set ℝ).Definable L (C k))
    (hcov : V₁ ⊆ ⋃ k : ℕ, C k) :
    ∃ k : ℕ, ∃ V₂ ⊆ V₁, IsOpen V₂ ∧ V₂.Nonempty ∧ V₂ ⊆ C k := by
  by_contra hnone
  push Not at hnone
  have hO_dense : ∀ k : ℕ, IsOpen ((V₁ ∩ (closure (C k))ᶜ) ∪ (closure V₁)ᶜ) ∧
      Dense ((V₁ ∩ (closure (C k))ᶜ) ∪ (closure V₁)ᶜ) := by
    intro k
    refine ⟨(hV₁o.inter isClosed_closure.isOpen_compl).union isClosed_closure.isOpen_compl, ?_⟩
    rw [dense_iff_inter_open]
    intro W hWo hWne
    by_cases hWV : (W ∩ V₁).Nonempty
    · have hnot_sub : ¬ (W ∩ V₁ ⊆ closure (C k)) := by
        intro hsub
        have hopen : IsOpen (W ∩ V₁) := hWo.inter hV₁o
        obtain ⟨V₂, hV₂sub, hV₂o, hV₂ne, hV₂case⟩ :=
          exists_open_subset_or_disjoint_of_definable L ι homin m₀ (C k) (W ∩ V₁)
            (hC_def k) hopen hWV
        rcases hV₂case with hsubC | hdisjC
        · exact hnone k V₂ (hV₂sub.trans Set.inter_subset_right) hV₂o hV₂ne hsubC
        · obtain ⟨z, hz⟩ := hV₂ne
          have hzc : z ∈ closure (C k) := hsub (hV₂sub hz)
          obtain ⟨w, hwV₂, hwC⟩ := (mem_closure_iff_nhds.mp hzc) V₂ (hV₂o.mem_nhds hz)
          exact Set.disjoint_left.mp hdisjC hwV₂ hwC
      rw [Set.not_subset] at hnot_sub
      obtain ⟨z, ⟨hzW, hzV₁⟩, hz_ncl⟩ := hnot_sub
      exact ⟨z, hzW, Or.inl ⟨hzV₁, hz_ncl⟩⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hWV
      have hdisj : Disjoint W V₁ := Set.disjoint_iff_inter_eq_empty.mpr hWV
      have hdisj_cl : Disjoint W (closure V₁) := hdisj.closure_right hWo
      obtain ⟨z, hzW⟩ := hWne
      exact ⟨z, hzW, Or.inr (Set.disjoint_left.mp hdisj_cl hzW)⟩
  have hdense_iInter : Dense (⋂ k : ℕ, ((V₁ ∩ (closure (C k))ᶜ) ∪ (closure V₁)ᶜ)) :=
    dense_iInter_of_isOpen_nat (fun k ↦ (hO_dense k).1) (fun k ↦ (hO_dense k).2)
  obtain ⟨y, hyV₁, hy_inter⟩ := hdense_iInter.inter_open_nonempty V₁ hV₁o hV₁ne
  obtain ⟨k, hyCk⟩ := Set.mem_iUnion.mp (hcov hyV₁)
  have hy_mem := Set.mem_iInter.mp hy_inter k
  rcases hy_mem with ⟨_, hy_ncl⟩ | hy_nclV
  · exact hy_ncl (subset_closure hyCk)
  · exact hy_nclV (subset_closure hyV₁)

theorem no_dense_compl_and_accumulate_zero
    {m₀ : ℕ} {ε : ℝ} (hε : 0 < ε)
    (homin : @IsOMinimalExpansion langExp realExpStructure LHom.sumInl)
    {U_m : Set (Fin m₀ → ℝ)} (hUm_o : IsOpen U_m) (hUm_ne : U_m.Nonempty)
    {S₁ : Set (Fin (1 + m₀) → ℝ)}
    (hS₁_def : @Set.Definable ℝ Set.univ langExp realExpStructure (Fin (1 + m₀)) S₁)
    (hno_open : ∀ u ∈ Set.Ioo 0 ε,
      ¬ ∃ V₂ ⊆ U_m, IsOpen V₂ ∧ V₂.Nonempty ∧ ∀ y ∈ V₂, Fin.addCases (fun _ ↦ u) y ∈ S₁)
    (haccum : ∀ y ∈ U_m, ∀ δ > 0, ∀ η ∈ Set.Ioo 0 ε,
      ∃ u ∈ Set.Ioo 0 η, ∃ y' ∈ Metric.ball y δ ∩ U_m, Fin.addCases (fun _ ↦ u) y' ∈ S₁) :
    False := by
  let _ : langExp.Structure ℝ := realExpStructure
  have hS₁_swap : (Set.univ : Set ℝ).Definable langExp
      { w : Fin m₀ ⊕ Fin 1 → ℝ | Fin.addCases (fun _ ↦ w (Sum.inr 0)) (w ∘ Sum.inl) ∈ S₁ } := by
    let esw : Fin m₀ ⊕ Fin 1 ≃ Fin (1 + m₀) :=
      { toFun := Sum.elim (Fin.natAdd 1) (Fin.castAdd m₀)
        invFun := fun i ↦ if h : i.val < 1 then Sum.inr 0 else Sum.inl ⟨i.val - 1, by omega⟩
        left_inv := fun x ↦ by
          rcases x with ⟨j, hj⟩ | ⟨i, hi⟩
          · simp
          · have : i = 0 := by omega
            subst this; rfl
        right_inv := fun ⟨i, hi⟩ ↦ by
          dsimp only
          split_ifs with h
          · apply Fin.ext; dsimp; omega
          · apply Fin.ext; dsimp; omega }
    have hcomp := definable_equiv_comp langExp esw S₁ hS₁_def
    have hset : { w : Fin m₀ ⊕ Fin 1 → ℝ |
        Fin.addCases (fun _ ↦ w (Sum.inr 0)) (w ∘ Sum.inl) ∈ S₁ } =
        { w : Fin m₀ ⊕ Fin 1 → ℝ | w ∘ esw.symm ∈ S₁ } := by
      ext w
      simp only [Set.mem_ofPred_eq]
      refine iff_of_eq (congrArg (· ∈ S₁) ?_)
      ext ⟨i, hi⟩
      by_cases h : i < 1
      · have hi0_val : i = 0 := by omega
        subst hi0_val
        rfl
      · have hij : (⟨i, hi⟩ : Fin (1 + m₀)) = Fin.natAdd 1 ⟨i - 1, by omega⟩ := by
          apply Fin.ext; dsimp; omega
        rw [hij, Fin.addCases_right]
        dsimp [esw]
        split_ifs with hlt
        · exfalso; omega
        · exact congrArg (w ∘ Sum.inl) (Fin.ext (by dsimp; omega))
    rw [hset]
    exact hcomp
  have hbound_def : ∀ b : ℝ, (Set.univ : Set ℝ).Definable langExp
      { y : Fin m₀ → ℝ | ∀ u : ℝ, 0 < u → u < b → Fin.addCases (fun _ ↦ u) y ∈ S₁ } := by
    intro b
    let Tb : Set (Fin m₀ ⊕ Fin 1 → ℝ) :=
      { w | (0 < w (Sum.inr 0) ∧ w (Sum.inr 0) < b) →
          Fin.addCases (fun _ ↦ w (Sum.inr 0)) (w ∘ Sum.inl) ∈ S₁ }
    have hcond_def : (Set.univ : Set ℝ).Definable langExp
        { w : Fin m₀ ⊕ Fin 1 → ℝ | 0 < w (Sum.inr 0) ∧ w (Sum.inr 0) < b } := by
      let t0 : langExp.Term (((Set.univ : Set ℝ) ⊕ (Fin m₀ ⊕ Fin 1)) ⊕ Fin 0) := expConstTerm 0
      let tu : langExp.Term (((Set.univ : Set ℝ) ⊕ (Fin m₀ ⊕ Fin 1)) ⊕ Fin 0) :=
        expVarTerm (Sum.inr 0)
      let tb : langExp.Term (((Set.univ : Set ℝ) ⊕ (Fin m₀ ⊕ Fin 1)) ⊕ Fin 0) := expConstTerm b
      have h1 := definable_langExp_termLt t0 tu
      have h2 := definable_langExp_termLt tu tb
      have hset : { w : Fin m₀ ⊕ Fin 1 → ℝ | 0 < w (Sum.inr 0) ∧ w (Sum.inr 0) < b } =
          { w | @FirstOrder.Language.Term.realize langExp ℝ realExpStructure _
              (Sum.elim (Sum.elim (↑) w) default) t0 <
            @FirstOrder.Language.Term.realize langExp ℝ realExpStructure _
              (Sum.elim (Sum.elim (↑) w) default) tu } ∩
          { w | @FirstOrder.Language.Term.realize langExp ℝ realExpStructure _
              (Sum.elim (Sum.elim (↑) w) default) tu <
            @FirstOrder.Language.Term.realize langExp ℝ realExpStructure _
              (Sum.elim (Sum.elim (↑) w) default) tb } := by
        ext w; simp [t0, tu, tb, realize_expConstTerm, realize_expVarTerm]
      rw [hset]
      exact h1.inter h2
    have hTb_def : (Set.univ : Set ℝ).Definable langExp Tb := by
      have heq : Tb = ({ w : Fin m₀ ⊕ Fin 1 → ℝ | 0 < w (Sum.inr 0) ∧ w (Sum.inr 0) < b }ᶜ ∪
          { w : Fin m₀ ⊕ Fin 1 → ℝ |
            Fin.addCases (fun _ ↦ w (Sum.inr 0)) (w ∘ Sum.inl) ∈ S₁ }) := by
        ext w; simp [Tb, imp_iff_not_or]
      rw [heq]
      exact hcond_def.compl.union hS₁_swap
    have hfa := definable_forall_elim langExp Tb hTb_def
    have hset : { y : Fin m₀ → ℝ | ∀ u : ℝ, 0 < u → u < b → Fin.addCases (fun _ ↦ u) y ∈ S₁ } =
        { y : Fin m₀ → ℝ | ∀ f : Fin 1 → ℝ, Sum.elim y f ∈ Tb } := by
      ext y
      simp only [Set.mem_ofPred_eq, Tb, Sum.elim_inr, Sum.elim_comp_inl]
      exact ⟨fun h f h0 ↦ h (f 0) h0.1 h0.2, fun h u h0 hb ↦ h (fun _ ↦ u) ⟨h0, hb⟩⟩
    rw [hset]
    exact hfa
  have hnot_bound_def : ∀ b : ℝ, (Set.univ : Set ℝ).Definable langExp
      { y : Fin m₀ → ℝ | ∀ u : ℝ, 0 < u → u < b → Fin.addCases (fun _ ↦ u) y ∉ S₁ } := by
    intro b
    let Tb : Set (Fin m₀ ⊕ Fin 1 → ℝ) :=
      { w | (0 < w (Sum.inr 0) ∧ w (Sum.inr 0) < b) →
          Fin.addCases (fun _ ↦ w (Sum.inr 0)) (w ∘ Sum.inl) ∉ S₁ }
    have hcond_def : (Set.univ : Set ℝ).Definable langExp
        { w : Fin m₀ ⊕ Fin 1 → ℝ | 0 < w (Sum.inr 0) ∧ w (Sum.inr 0) < b } := by
      let t0 : langExp.Term (((Set.univ : Set ℝ) ⊕ (Fin m₀ ⊕ Fin 1)) ⊕ Fin 0) := expConstTerm 0
      let tu : langExp.Term (((Set.univ : Set ℝ) ⊕ (Fin m₀ ⊕ Fin 1)) ⊕ Fin 0) :=
        expVarTerm (Sum.inr 0)
      let tb : langExp.Term (((Set.univ : Set ℝ) ⊕ (Fin m₀ ⊕ Fin 1)) ⊕ Fin 0) := expConstTerm b
      have hset : { w : Fin m₀ ⊕ Fin 1 → ℝ | 0 < w (Sum.inr 0) ∧ w (Sum.inr 0) < b } =
          { w | @FirstOrder.Language.Term.realize langExp ℝ realExpStructure _
              (Sum.elim (Sum.elim (↑) w) default) t0 <
            @FirstOrder.Language.Term.realize langExp ℝ realExpStructure _
              (Sum.elim (Sum.elim (↑) w) default) tu } ∩
          { w | @FirstOrder.Language.Term.realize langExp ℝ realExpStructure _
              (Sum.elim (Sum.elim (↑) w) default) tu <
            @FirstOrder.Language.Term.realize langExp ℝ realExpStructure _
              (Sum.elim (Sum.elim (↑) w) default) tb } := by
        ext w; simp [t0, tu, tb, realize_expConstTerm, realize_expVarTerm]
      rw [hset]
      exact (definable_langExp_termLt t0 tu).inter (definable_langExp_termLt tu tb)
    have hTb_def : (Set.univ : Set ℝ).Definable langExp Tb := by
      have heq : Tb = ({ w : Fin m₀ ⊕ Fin 1 → ℝ | 0 < w (Sum.inr 0) ∧ w (Sum.inr 0) < b }ᶜ ∪
          { w : Fin m₀ ⊕ Fin 1 → ℝ |
            Fin.addCases (fun _ ↦ w (Sum.inr 0)) (w ∘ Sum.inl) ∈ S₁ }ᶜ) := by
        ext w; simp [Tb, imp_iff_not_or]
      rw [heq]
      exact hcond_def.compl.union hS₁_swap.compl
    have hfa := definable_forall_elim langExp Tb hTb_def
    have hset : { y : Fin m₀ → ℝ | ∀ u : ℝ, 0 < u → u < b → Fin.addCases (fun _ ↦ u) y ∉ S₁ } =
        { y : Fin m₀ → ℝ | ∀ f : Fin 1 → ℝ, Sum.elim y f ∈ Tb } := by
      ext y
      simp only [Set.mem_ofPred_eq, Tb, Sum.elim_inr, Sum.elim_comp_inl]
      exact ⟨fun h f h0 ↦ h (f 0) h0.1 h0.2, fun h u h0 hb ↦ h (fun _ ↦ u) ⟨h0, hb⟩⟩
    rw [hset]
    exact hfa
  let H₀ : Set (Fin m₀ → ℝ) :=
    { y | ∀ η : ℝ, 0 < η → ∃ u : ℝ, 0 < u ∧ u < η ∧ u < ε ∧ Fin.addCases (fun _ ↦ u) y ∈ S₁ }
  have hH₀_def : (Set.univ : Set ℝ).Definable langExp H₀ := by
    let J : Set ((Fin m₀ ⊕ Fin 1) ⊕ Fin 1 → ℝ) :=
      { z | 0 < z (Sum.inr 0) ∧ z (Sum.inr 0) < z (Sum.inl (Sum.inr 0)) ∧
          z (Sum.inr 0) < ε ∧
          Fin.addCases (fun _ ↦ z (Sum.inr 0)) (fun i ↦ z (Sum.inl (Sum.inl i))) ∈ S₁ }
    have hJ_def : (Set.univ : Set ℝ).Definable langExp J := by
      let t0 : langExp.Term (((Set.univ : Set ℝ) ⊕ ((Fin m₀ ⊕ Fin 1) ⊕ Fin 1)) ⊕ Fin 0) :=
        expConstTerm 0
      let tu : langExp.Term (((Set.univ : Set ℝ) ⊕ ((Fin m₀ ⊕ Fin 1) ⊕ Fin 1)) ⊕ Fin 0) :=
        expVarTerm (Sum.inr 0)
      let tη : langExp.Term (((Set.univ : Set ℝ) ⊕ ((Fin m₀ ⊕ Fin 1) ⊕ Fin 1)) ⊕ Fin 0) :=
        expVarTerm (Sum.inl (Sum.inr 0))
      let tε : langExp.Term (((Set.univ : Set ℝ) ⊕ ((Fin m₀ ⊕ Fin 1) ⊕ Fin 1)) ⊕ Fin 0) :=
        expConstTerm ε
      have hc1 : (Set.univ : Set ℝ).Definable langExp
          { z : (Fin m₀ ⊕ Fin 1) ⊕ Fin 1 → ℝ | 0 < z (Sum.inr 0) } := by
        rw [show { z : (Fin m₀ ⊕ Fin 1) ⊕ Fin 1 → ℝ | 0 < z (Sum.inr 0) } =
            { z | @FirstOrder.Language.Term.realize langExp ℝ realExpStructure _
                (Sum.elim (Sum.elim (↑) z) default) t0 <
              @FirstOrder.Language.Term.realize langExp ℝ realExpStructure _
                (Sum.elim (Sum.elim (↑) z) default) tu } from by
          ext z; simp [t0, tu, realize_expConstTerm, realize_expVarTerm] ]
        exact definable_langExp_termLt t0 tu
      have hc2 : (Set.univ : Set ℝ).Definable langExp
          { z : (Fin m₀ ⊕ Fin 1) ⊕ Fin 1 → ℝ | z (Sum.inr 0) < z (Sum.inl (Sum.inr 0)) } := by
        rw [show { z : (Fin m₀ ⊕ Fin 1) ⊕ Fin 1 → ℝ | z (Sum.inr 0) < z (Sum.inl (Sum.inr 0)) } =
            { z | @FirstOrder.Language.Term.realize langExp ℝ realExpStructure _
                (Sum.elim (Sum.elim (↑) z) default) tu <
              @FirstOrder.Language.Term.realize langExp ℝ realExpStructure _
                (Sum.elim (Sum.elim (↑) z) default) tη } from by
          ext z; simp [tu, tη, realize_expVarTerm] ]
        exact definable_langExp_termLt tu tη
      have hc3 : (Set.univ : Set ℝ).Definable langExp
          { z : (Fin m₀ ⊕ Fin 1) ⊕ Fin 1 → ℝ | z (Sum.inr 0) < ε } := by
        rw [show { z : (Fin m₀ ⊕ Fin 1) ⊕ Fin 1 → ℝ | z (Sum.inr 0) < ε } =
            { z | @FirstOrder.Language.Term.realize langExp ℝ realExpStructure _
                (Sum.elim (Sum.elim (↑) z) default) tu <
              @FirstOrder.Language.Term.realize langExp ℝ realExpStructure _
                (Sum.elim (Sum.elim (↑) z) default) tε } from by
          ext z; simp [tu, tε, realize_expConstTerm, realize_expVarTerm] ]
        exact definable_langExp_termLt tu tε
      have hc4 : (Set.univ : Set ℝ).Definable langExp
          { z : (Fin m₀ ⊕ Fin 1) ⊕ Fin 1 → ℝ |
            Fin.addCases (fun _ ↦ z (Sum.inr 0)) (fun i ↦ z (Sum.inl (Sum.inl i))) ∈ S₁ } := by
        have hcomp := hS₁_swap.preimage_comp
          (Sum.elim (fun i ↦ Sum.inl (Sum.inl i)) (fun j ↦ Sum.inr j) :
            Fin m₀ ⊕ Fin 1 → (Fin m₀ ⊕ Fin 1) ⊕ Fin 1)
        have hset : { z : (Fin m₀ ⊕ Fin 1) ⊕ Fin 1 → ℝ |
            Fin.addCases (fun _ ↦ z (Sum.inr 0)) (fun i ↦ z (Sum.inl (Sum.inl i))) ∈ S₁ } =
            (fun z : (Fin m₀ ⊕ Fin 1) ⊕ Fin 1 → ℝ ↦
              z ∘ Sum.elim (fun i ↦ Sum.inl (Sum.inl i)) (fun j ↦ Sum.inr j)) ⁻¹'
              { w : Fin m₀ ⊕ Fin 1 → ℝ |
                Fin.addCases (fun _ ↦ w (Sum.inr 0)) (w ∘ Sum.inl) ∈ S₁ } := by
          ext z; rfl
        rw [hset]
        exact hcomp
      have hJeq : J = { z | 0 < z (Sum.inr 0) } ∩
          ({ z | z (Sum.inr 0) < z (Sum.inl (Sum.inr 0)) } ∩
            ({ z | z (Sum.inr 0) < ε } ∩
              { z | Fin.addCases (fun _ ↦ z (Sum.inr 0))
                  (fun i ↦ z (Sum.inl (Sum.inl i))) ∈ S₁ })) := by
        ext z; simp [J]
      rw [hJeq]
      exact hc1.inter (hc2.inter (hc3.inter hc4))
    let Eη : Set (Fin m₀ ⊕ Fin 1 → ℝ) :=
      { w | 0 < w (Sum.inr 0) → ∃ u : ℝ, 0 < u ∧ u < w (Sum.inr 0) ∧ u < ε ∧
          Fin.addCases (fun _ ↦ u) (w ∘ Sum.inl) ∈ S₁ }
    have hEη_def : (Set.univ : Set ℝ).Definable langExp Eη := by
      have hexJ := definable_exists_elim langExp J hJ_def
      have hpos : (Set.univ : Set ℝ).Definable langExp
          { w : Fin m₀ ⊕ Fin 1 → ℝ | 0 < w (Sum.inr 0) } := by
        let t0 : langExp.Term (((Set.univ : Set ℝ) ⊕ (Fin m₀ ⊕ Fin 1)) ⊕ Fin 0) := expConstTerm 0
        let tη : langExp.Term (((Set.univ : Set ℝ) ⊕ (Fin m₀ ⊕ Fin 1)) ⊕ Fin 0) :=
          expVarTerm (Sum.inr 0)
        rw [show { w : Fin m₀ ⊕ Fin 1 → ℝ | 0 < w (Sum.inr 0) } =
            { w | @FirstOrder.Language.Term.realize langExp ℝ realExpStructure _
                (Sum.elim (Sum.elim (↑) w) default) t0 <
              @FirstOrder.Language.Term.realize langExp ℝ realExpStructure _
                (Sum.elim (Sum.elim (↑) w) default) tη } from by
          ext w; simp [t0, tη, realize_expConstTerm, realize_expVarTerm] ]
        exact definable_langExp_termLt t0 tη
      have hEη_eq : Eη = { w : Fin m₀ ⊕ Fin 1 → ℝ | 0 < w (Sum.inr 0) }ᶜ ∪
          { w : Fin m₀ ⊕ Fin 1 → ℝ | ∃ u : Fin 1 → ℝ, Sum.elim w u ∈ J } := by
        ext w
        simp only [Eη, J, Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq, Sum.elim_inl,
          Sum.elim_inr, imp_iff_not_or]
        constructor
        · rintro (h | ⟨u, h0, hη, hεu, hS⟩)
          · exact Or.inl h
          · exact Or.inr ⟨fun _ ↦ u, h0, hη, hεu, hS⟩
        · rintro (h | ⟨u, h0, hη, hεu, hS⟩)
          · exact Or.inl h
          · exact Or.inr ⟨u 0, h0, hη, hεu, hS⟩
      rw [hEη_eq]
      exact hpos.compl.union hexJ
    have hfa := definable_forall_elim langExp Eη hEη_def
    have hset : H₀ = { y : Fin m₀ → ℝ | ∀ f : Fin 1 → ℝ, Sum.elim y f ∈ Eη } := by
      ext y
      simp only [H₀, Eη, Set.mem_ofPred_eq, Sum.elim_inr, Sum.elim_comp_inl]
      exact ⟨fun h f hf ↦ h (f 0) hf, fun h η hη ↦ h (fun _ ↦ η) hη⟩
    rw [hset]
    exact hfa
  obtain ⟨V₁, hV₁_sub, hV₁o, hV₁ne, hV₁_case⟩ :=
    exists_open_subset_or_disjoint_of_definable langExp LHom.sumInl homin m₀ H₀ U_m hH₀_def
      hUm_o hUm_ne
  rcases hV₁_case with hV₁_H₀ | hV₁_disj
  · let C : ℕ → Set (Fin m₀ → ℝ) := fun k ↦
      { y : Fin m₀ → ℝ | ∀ u : ℝ, 0 < u → u < min ε (1 / (k + 1 : ℝ)) →
          Fin.addCases (fun _ ↦ u) y ∈ S₁ }
    have hC_def : ∀ k : ℕ, (Set.univ : Set ℝ).Definable langExp (C k) := fun k ↦
      hbound_def (min ε (1 / (k + 1 : ℝ)))
    have hcov : V₁ ⊆ ⋃ k : ℕ, C k := by
      intro y hyV₁
      have hyH₀ := hV₁_H₀ hyV₁
      let Qy : Set (Fin 1 → ℝ) := { v : Fin 1 → ℝ | 0 < v 0 ∧
        ∀ u : ℝ, v 0 * u = 1 → u < ε → Fin.addCases (fun _ ↦ u) y ∈ S₁ }
      have hQy_def : (Set.univ : Set ℝ).Definable langExp Qy := by
        let R : Set (Fin 1 ⊕ Fin 1 → ℝ) :=
          { w | (w (Sum.inl 0) * w (Sum.inr 0) = 1 ∧ w (Sum.inr 0) < ε) →
              Fin.addCases (fun _ ↦ w (Sum.inr 0)) y ∈ S₁ }
        have hcond : (Set.univ : Set ℝ).Definable langExp
            { w : Fin 1 ⊕ Fin 1 → ℝ |
              w (Sum.inl 0) * w (Sum.inr 0) = 1 ∧ w (Sum.inr 0) < ε } := by
          let tt : langExp.Term (((Set.univ : Set ℝ) ⊕ (Fin 1 ⊕ Fin 1)) ⊕ Fin 0) :=
            expVarTerm (Sum.inl 0)
          let tu : langExp.Term (((Set.univ : Set ℝ) ⊕ (Fin 1 ⊕ Fin 1)) ⊕ Fin 0) :=
            expVarTerm (Sum.inr 0)
          let t1 : langExp.Term (((Set.univ : Set ℝ) ⊕ (Fin 1 ⊕ Fin 1)) ⊕ Fin 0) :=
            expConstTerm 1
          let tε : langExp.Term (((Set.univ : Set ℝ) ⊕ (Fin 1 ⊕ Fin 1)) ⊕ Fin 0) :=
            expConstTerm ε
          have h1 := definable_langExp_termEq (expMulTerm tt tu) t1
          have h2 := definable_langExp_termLt tu tε
          have hset : { w : Fin 1 ⊕ Fin 1 → ℝ |
              w (Sum.inl 0) * w (Sum.inr 0) = 1 ∧ w (Sum.inr 0) < ε } =
              { w | @FirstOrder.Language.Term.realize langExp ℝ realExpStructure _
                  (Sum.elim (Sum.elim (↑) w) default) (expMulTerm tt tu) =
                @FirstOrder.Language.Term.realize langExp ℝ realExpStructure _
                  (Sum.elim (Sum.elim (↑) w) default) t1 } ∩
              { w | @FirstOrder.Language.Term.realize langExp ℝ realExpStructure _
                  (Sum.elim (Sum.elim (↑) w) default) tu <
                @FirstOrder.Language.Term.realize langExp ℝ realExpStructure _
                  (Sum.elim (Sum.elim (↑) w) default) tε } := by
            ext w
            simp [tt, tu, t1, tε, realize_expMulTerm, realize_expVarTerm, realize_expConstTerm]
          rw [hset]
          exact h1.inter h2
        have hmemS : (Set.univ : Set ℝ).Definable langExp
            { w : Fin 1 ⊕ Fin 1 → ℝ | Fin.addCases (fun _ ↦ w (Sum.inr 0)) y ∈ S₁ } := by
          have hslice : (Set.univ : Set ℝ).Definable langExp
              { u : Fin 1 → ℝ | Fin.addCases (fun _ ↦ u 0) y ∈ S₁ } := by
            have hsw : (Set.univ : Set ℝ).Definable langExp
                { z : Fin 1 ⊕ Fin m₀ → ℝ |
                  Fin.addCases (fun _ ↦ z (Sum.inl 0)) (z ∘ Sum.inr) ∈ S₁ } := by
              have hcmp := hS₁_swap.preimage_comp
                (Sum.elim (fun i ↦ Sum.inr i) (fun j ↦ Sum.inl j) :
                  Fin m₀ ⊕ Fin 1 → Fin 1 ⊕ Fin m₀)
              have hset : { z : Fin 1 ⊕ Fin m₀ → ℝ |
                  Fin.addCases (fun _ ↦ z (Sum.inl 0)) (z ∘ Sum.inr) ∈ S₁ } =
                  (fun z : Fin 1 ⊕ Fin m₀ → ℝ ↦
                    z ∘ Sum.elim (fun i ↦ Sum.inr i) (fun j ↦ Sum.inl j)) ⁻¹'
                    { w : Fin m₀ ⊕ Fin 1 → ℝ |
                      Fin.addCases (fun _ ↦ w (Sum.inr 0)) (w ∘ Sum.inl) ∈ S₁ } := by
                ext z; rfl
              rw [hset]
              exact hcmp
            have hyeq : (Set.univ : Set ℝ).Definable langExp
                { z : Fin 1 ⊕ Fin m₀ → ℝ | ∀ i : Fin m₀, z (Sum.inr i) = y i } := by
              have hset : { z : Fin 1 ⊕ Fin m₀ → ℝ | ∀ i : Fin m₀, z (Sum.inr i) = y i } =
                  ⋂ i : Fin m₀, { z : Fin 1 ⊕ Fin m₀ → ℝ | z (Sum.inr i) = y i } := by
                ext z; simp
              rw [hset]
              refine Set.definable_iInter_of_finite fun i ↦ ?_
              let tz : langExp.Term (((Set.univ : Set ℝ) ⊕ (Fin 1 ⊕ Fin m₀)) ⊕ Fin 0) :=
                expVarTerm (Sum.inr i)
              let ty : langExp.Term (((Set.univ : Set ℝ) ⊕ (Fin 1 ⊕ Fin m₀)) ⊕ Fin 0) :=
                expConstTerm (y i)
              rw [show { z : Fin 1 ⊕ Fin m₀ → ℝ | z (Sum.inr i) = y i } =
                  { z | @FirstOrder.Language.Term.realize langExp ℝ realExpStructure _
                      (Sum.elim (Sum.elim (↑) z) default) tz =
                    @FirstOrder.Language.Term.realize langExp ℝ realExpStructure _
                      (Sum.elim (Sum.elim (↑) z) default) ty } from by
                ext z; simp [tz, ty, realize_expVarTerm, realize_expConstTerm] ]
              exact definable_langExp_termEq tz ty
            have himg := definable_exists_elim langExp _ (hsw.inter hyeq)
            have hset : { u : Fin 1 → ℝ | Fin.addCases (fun _ ↦ u 0) y ∈ S₁ } =
                { u : Fin 1 → ℝ | ∃ z : Fin m₀ → ℝ,
                  Sum.elim u z ∈ ({ w : Fin 1 ⊕ Fin m₀ → ℝ |
                    Fin.addCases (fun _ ↦ w (Sum.inl 0)) (w ∘ Sum.inr) ∈ S₁ } ∩
                    { w | ∀ i : Fin m₀, w (Sum.inr i) = y i }) } := by
              ext u
              simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Sum.elim_inl, Sum.elim_inr]
              constructor
              · intro hu
                exact ⟨y, by simpa [Sum.elim_comp_inr] using hu, fun _ ↦ rfl⟩
              · rintro ⟨z, hzS, hzy⟩
                have hz_eq : z = y := funext hzy
                simpa [Sum.elim_comp_inr, hz_eq] using hzS
            rw [hset]
            exact himg
          have hcmp := hslice.preimage_comp (Sum.inr : Fin 1 → Fin 1 ⊕ Fin 1)
          have hset : { w : Fin 1 ⊕ Fin 1 → ℝ | Fin.addCases (fun _ ↦ w (Sum.inr 0)) y ∈ S₁ } =
              (fun w : Fin 1 ⊕ Fin 1 → ℝ ↦ w ∘ Sum.inr) ⁻¹'
                { u : Fin 1 → ℝ | Fin.addCases (fun _ ↦ u 0) y ∈ S₁ } := by
            ext w; rfl
          rw [hset]
          exact hcmp
        have hR_def : (Set.univ : Set ℝ).Definable langExp R := by
          have hReq : R = { w : Fin 1 ⊕ Fin 1 → ℝ |
              w (Sum.inl 0) * w (Sum.inr 0) = 1 ∧ w (Sum.inr 0) < ε }ᶜ ∪
              { w : Fin 1 ⊕ Fin 1 → ℝ | Fin.addCases (fun _ ↦ w (Sum.inr 0)) y ∈ S₁ } := by
            ext w; simp [R, imp_iff_not_or]
          rw [hReq]
          exact hcond.compl.union hmemS
        have hpos0 : (Set.univ : Set ℝ).Definable langExp { v : Fin 1 → ℝ | 0 < v 0 } := by
          let t0 : langExp.Term (((Set.univ : Set ℝ) ⊕ Fin 1) ⊕ Fin 0) := expConstTerm 0
          let tv : langExp.Term (((Set.univ : Set ℝ) ⊕ Fin 1) ⊕ Fin 0) := expVarTerm 0
          rw [show { v : Fin 1 → ℝ | 0 < v 0 } =
              { v | @FirstOrder.Language.Term.realize langExp ℝ realExpStructure _
                  (Sum.elim (Sum.elim (↑) v) default) t0 <
                @FirstOrder.Language.Term.realize langExp ℝ realExpStructure _
                  (Sum.elim (Sum.elim (↑) v) default) tv } from by
            ext v; simp [t0, tv, realize_expConstTerm, realize_expVarTerm] ]
          exact definable_langExp_termLt t0 tv
        have hfaR := definable_forall_elim langExp R hR_def
        have hset : Qy = { v : Fin 1 → ℝ | 0 < v 0 } ∩
            { x : Fin 1 → ℝ | ∀ w : Fin 1 → ℝ, Sum.elim x w ∈ R } := by
          ext v
          simp only [Qy, R, Set.mem_inter_iff, Set.mem_ofPred_eq, Sum.elim_inl, Sum.elim_inr]
          exact ⟨fun ⟨h0, h⟩ ↦ ⟨h0, fun f hf ↦ h (f 0) hf.1 hf.2⟩,
            fun ⟨h0, h⟩ ↦ ⟨h0, fun u hu1 huε ↦ h (fun _ ↦ u) ⟨hu1, huε⟩⟩⟩
        rw [hset]
        exact hpos0.inter hfaR
      have hQy_unbdd : ∀ M : ℝ, ∃ t ∈ { t : ℝ | (fun _ : Fin 1 ↦ t) ∈ Qy }, M ≤ t := by
        intro M
        let η := 1 / max 1 M
        have hη : 0 < η := by positivity
        obtain ⟨u, hu0, huη, huε, huS⟩ := hyH₀ η hη
        refine ⟨1 / u, ⟨by positivity, fun u' hu' _ ↦ ?_⟩, ?_⟩
        · have hu'_eq : u' = u := by
            have hinv : (1 / u) * u = 1 := one_div_mul_cancel hu0.ne'
            exact mul_left_cancel₀ (by positivity : 1 / u ≠ 0) (hu'.trans hinv.symm)
          rwa [hu'_eq]
        · rw [le_div_iff₀ hu0]
          have h1 : u * M ≤ u * max 1 M := mul_le_mul_of_nonneg_left (le_max_right _ _) hu0.le
          have h2 : u * max 1 M < 1 := by
            have := mul_lt_mul_of_pos_right huη (by positivity : 0 < max 1 M)
            dsimp only [η] at this
            rwa [one_div_mul_cancel (by positivity : max 1 M ≠ 0)] at this
          linarith
      obtain ⟨T₀, hT₀⟩ :=
        exists_Ici_subset_of_unbounded_definable₁ langExp LHom.sumInl homin hQy_def hQy_unbdd
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (by positivity : 0 < 1 / max 1 T₀)
      refine Set.mem_iUnion.mpr ⟨k, fun u hu0 hub ↦ ?_⟩
      have hu_lt_T : 1 / u ≥ max 1 T₀ := by
        have hu_lt : u < 1 / max 1 T₀ := lt_of_lt_of_le hub (le_trans (min_le_right _ _) hk.le)
        rw [ge_iff_le, le_div_iff₀ hu0]
        have := mul_lt_mul_of_pos_right hu_lt (by positivity : 0 < max 1 T₀)
        rw [one_div_mul_cancel (by positivity : max 1 T₀ ≠ 0)] at this
        rw [mul_comm]
        exact this.le
      have hmemQ := hT₀ (le_trans (le_max_right _ _) hu_lt_T)
      have huε : u < ε := lt_of_lt_of_le hub (min_le_left _ _)
      exact hmemQ.2 u (one_div_mul_cancel hu0.ne') huε
    obtain ⟨k, V₂, hV₂V₁, hV₂o, hV₂ne, hV₂C⟩ :=
      exists_open_subset_of_iUnion_definable langExp LHom.sumInl homin hV₁o hV₁ne C hC_def hcov
    let u₀ : ℝ := min (ε / 2) (1 / (2 * (k + 1 : ℝ)))
    have hu₀ : u₀ ∈ Set.Ioo 0 ε :=
      ⟨by positivity, lt_of_le_of_lt (min_le_left _ _) (by linarith)⟩
    have hu₀_lt : u₀ < min ε (1 / (k + 1 : ℝ)) := by
      rw [lt_min_iff]
      exact ⟨hu₀.2, lt_of_le_of_lt (min_le_right _ _) (by
        rw [one_div_lt_one_div (by positivity) (by positivity)]; linarith)⟩
    exact hno_open u₀ hu₀ ⟨V₂, hV₂V₁.trans hV₁_sub, hV₂o, hV₂ne, fun y hy ↦ hV₂C hy u₀ hu₀.1 hu₀_lt⟩
  · let D : ℕ → Set (Fin m₀ → ℝ) := fun k ↦
      { y : Fin m₀ → ℝ | ∀ u : ℝ, 0 < u → u < min ε (1 / (k + 1 : ℝ)) →
          Fin.addCases (fun _ ↦ u) y ∉ S₁ }
    have hD_def : ∀ k : ℕ, (Set.univ : Set ℝ).Definable langExp (D k) := fun k ↦
      hnot_bound_def (min ε (1 / (k + 1 : ℝ)))
    have hcov : V₁ ⊆ ⋃ k : ℕ, D k := by
      intro y hyV₁
      have hnotH : y ∉ H₀ := Set.disjoint_left.mp hV₁_disj hyV₁
      simp only [H₀, Set.mem_ofPred_eq, not_forall, not_exists, not_and] at hnotH
      obtain ⟨η, hη, hnone⟩ := hnotH
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (lt_min hη hε)
      refine Set.mem_iUnion.mpr ⟨k, fun u hu0 hub huS ↦ ?_⟩
      have huη : u < η := lt_of_lt_of_le (lt_of_lt_of_le hub (min_le_right _ _))
        (le_trans hk.le (min_le_left _ _))
      have huε : u < ε := lt_of_lt_of_le hub (min_le_left _ _)
      exact hnone u hu0 huη huε huS
    obtain ⟨k, V₂, hV₂V₁, hV₂o, hV₂ne, hV₂D⟩ :=
      exists_open_subset_of_iUnion_definable langExp LHom.sumInl homin hV₁o hV₁ne D hD_def hcov
    obtain ⟨y₀, hy₀V₂⟩ := hV₂ne
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hV₂o y₀ hy₀V₂
    let η : ℝ := min (ε / 2) (1 / (2 * (k + 1 : ℝ)))
    have hη_mem : η ∈ Set.Ioo 0 ε :=
      ⟨by positivity, lt_of_le_of_lt (min_le_left _ _) (by linarith)⟩
    obtain ⟨u, ⟨hu0, huη⟩, y', ⟨hy'b, _⟩, hy'S⟩ :=
      haccum y₀ (hV₁_sub (hV₂V₁ hy₀V₂)) δ hδ η hη_mem
    have hu_lt : u < min ε (1 / (k + 1 : ℝ)) := by
      rw [lt_min_iff]
      refine ⟨lt_trans huη hη_mem.2, lt_trans huη (lt_of_le_of_lt (min_le_right _ _) ?_)⟩
      rw [one_div_lt_one_div (by positivity) (by positivity)]
      linarith
    exact hV₂D (hball hy'b) u hu0 hu_lt hy'S

end

end Papers.arxiv_2410_13053
