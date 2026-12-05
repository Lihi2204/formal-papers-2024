module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas Rios, Jie Xu, "Experimental
   Designs for Optimizing Last-Mile Delivery", arXiv:2410.17392 (v1),
   https://arxiv.org/abs/2410.17392. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_17392.FullDesignOptimality
public import PaperLib.Analysis.Matrix.LogDet
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Distinct Hamiltonian Circuits, Bayesian $D$-Optimality, Uniqueness, and Anisotropic Prior

Formalization of the remaining structural results of Section 2, Section 3.1, Section 4.1, and
Section 6.1 of Nicholas Rios and Jie Xu, *Experimental Designs for Optimizing Last-Mile Delivery*
(`arXiv:2410.17392v1`), proved under standard Lean axioms:

1. **Canonical Set $\mathcal{A}^*$ of $(m - 1)!/2$ Distinct Hamiltonian Circuits**:
   The canonical representative finset `distinctCircuitsFinset hm` fixing the depot at index `0`
   with orientation `a 1 < a (m - 1)`, its cardinality `(m - 1)! / 2`, and the equivalence of its
   uniform moment matrix with `fullDesignMomentMatrix m` and `fullMomentFormula m`.
2. **Corollary 1 for Arbitrary Discrete Design Measures (`ProbabilityTheory.DiscreteDesign`)**:
   Group-averaging identity `avg_conj_edgePermMatrix_infoMatrix` and universal optimality
   `cor_fulloptimal_discreteDesign` for any discrete design measure `w`.
3. **Bayesian $D$-Optimality Specialization and Relative $D$-Efficiency**:
   Orthogonality of `edgePermMatrix π`, strict concavity and edge-permutation invariance of
   `M ↦ Real.log (M + c • 1).det` on positive semidefinite matrices for `c > 0`, optimality of the
   full design under `momentBayesDCriterion (c • 1)` for both discrete and $n$-run exact designs,
   and the efficiency bound `relativeDEfficiency ∈ [0, 1]`.
4. **Strict Concavity Uniqueness of the Optimal Moment Matrix**:
   Any design maximizing a strictly concave edge-permutation-invariant criterion (in particular
   `momentBayesDCriterion (c • 1)` for `c > 0`) must have moment matrix equal to
   `fullDesignMomentMatrix m`.
5. **Anisotropic Diagonal-$R$ Counterexample**:
   Explicit positive-definite diagonal prior `anisotropicPriorFin4` on $K_4$ for which a single
   circuit achieves strictly higher Bayesian $D$-optimality than the full design.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2410_17392

/-! ### 1. Canonical Set $\mathcal{A}^*$ of $(m - 1)!/2$ Distinct Hamiltonian Circuits -/

/-- Canonical set $\mathcal{A}^*$ of distinct undirected Hamiltonian circuits on `Fin m`
(`3 ≤ m`), represented by permutations fixing the depot `0` at position `0` and breaking reversal
symmetry via `a 1 < a (m - 1)` (Section 2 & Theorem 2). -/
def distinctCircuitsFinset {m : ℕ} (hm : 3 ≤ m) : Finset (Equiv.Perm (Fin m)) :=
  Finset.univ.filter fun a : Equiv.Perm (Fin m) ↦
    a ⟨0, by omega⟩ = ⟨0, by omega⟩ ∧ a ⟨1, by omega⟩ < a ⟨m - 1, by omega⟩

theorem distinctCircuitsFinset_def {m : ℕ} (hm : 3 ≤ m) :
    distinctCircuitsFinset hm =
      Finset.univ.filter fun a : Equiv.Perm (Fin m) ↦
        a ⟨0, by omega⟩ = ⟨0, by omega⟩ ∧ a ⟨1, by omega⟩ < a ⟨m - 1, by omega⟩ := by
  rfl

@[simp]
theorem mem_distinctCircuitsFinset_iff {m : ℕ} (hm : 3 ≤ m) (a : Equiv.Perm (Fin m)) :
    a ∈ distinctCircuitsFinset hm ↔
      a ⟨0, by omega⟩ = ⟨0, by omega⟩ ∧ a ⟨1, by omega⟩ < a ⟨m - 1, by omega⟩ := by
  simp [distinctCircuitsFinset_def]

private def revPerm (m : ℕ) : Equiv.Perm (Fin m) where
  toFun r := ⟨(m - r.1) % m, Nat.mod_lt _ r.pos⟩
  invFun r := ⟨(m - r.1) % m, Nat.mod_lt _ r.pos⟩
  left_inv r := by
    ext
    dsimp only
    have hr : r.1 < m := r.2
    by_cases h0 : r.1 = 0
    · simp [h0]
    · rw [Nat.mod_eq_of_lt (by omega : m - r.1 < m),
        show m - (m - r.1) = r.1 by omega, Nat.mod_eq_of_lt hr]
  right_inv r := by
    ext
    dsimp only
    have hr : r.1 < m := r.2
    by_cases h0 : r.1 = 0
    · simp [h0]
    · rw [Nat.mod_eq_of_lt (by omega : m - r.1 < m),
        show m - (m - r.1) = r.1 by omega, Nat.mod_eq_of_lt hr]

private lemma revPerm_mul_self (m : ℕ) : revPerm m * revPerm m = 1 := by
  ext r : 1
  exact (revPerm m).left_inv r

private lemma revPerm_zero {m : ℕ} (hm : 3 ≤ m) :
    revPerm m ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
  ext
  simp [revPerm]

private lemma revPerm_one {m : ℕ} (hm : 3 ≤ m) :
    revPerm m ⟨1, by omega⟩ = ⟨m - 1, by omega⟩ := by
  ext
  simp [revPerm, Nat.mod_eq_of_lt (by omega : m - 1 < m)]

private lemma revPerm_last {m : ℕ} (hm : 3 ≤ m) :
    revPerm m ⟨m - 1, by omega⟩ = ⟨1, by omega⟩ := by
  ext
  simp only [revPerm, Equiv.coe_fn_mk]
  rw [show m - (m - 1) = 1 by omega, Nat.mod_eq_of_lt (by omega : 1 < m)]

private lemma coe_mul_revPerm {m : ℕ} (a : Equiv.Perm (Fin m)) :
    ((a * revPerm m : Equiv.Perm (Fin m)) : Fin m → Fin m) =
      tourReverse (a : Fin m → Fin m) := by
  funext r
  rw [tourReverse_apply]
  rfl

private def shiftPerm {m : ℕ} (k : Fin m) : Equiv.Perm (Fin m) where
  toFun r := ⟨(r.1 + k.1) % m, Nat.mod_lt _ r.pos⟩
  invFun r := ⟨(r.1 + (m - k.1)) % m, Nat.mod_lt _ r.pos⟩
  left_inv r := by
    ext
    dsimp only
    have hr : r.1 < m := r.2
    have hk : k.1 < m := k.2
    rw [Nat.mod_add_mod, show r.1 + k.1 + (m - k.1) = r.1 + m by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hr]
  right_inv r := by
    ext
    dsimp only
    have hr : r.1 < m := r.2
    have hk : k.1 < m := k.2
    rw [Nat.mod_add_mod, show r.1 + (m - k.1) + k.1 = r.1 + m by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hr]

private lemma shiftPerm_zero {m : ℕ} (k : Fin m) :
    shiftPerm k ⟨0, k.pos⟩ = k := by
  ext
  simp [shiftPerm, Nat.mod_eq_of_lt k.2]

private lemma shiftPerm_symm_self {m : ℕ} (k : Fin m) :
    (shiftPerm k)⁻¹ k = ⟨0, k.pos⟩ := by
  change (shiftPerm k).symm k = ⟨0, k.pos⟩
  rw [Equiv.symm_apply_eq]
  exact (shiftPerm_zero k).symm

private lemma coe_mul_shiftPerm_inv {m : ℕ} (a : Equiv.Perm (Fin m)) (k : Fin m) :
    ((a * (shiftPerm k)⁻¹ : Equiv.Perm (Fin m)) : Fin m → Fin m) =
      tourShift (m - k.1) (a : Fin m → Fin m) := by
  funext r
  rw [tourShift_apply]
  rfl

private def circuitOrbitMap {m : ℕ} :
    Equiv.Perm (Fin m) × Fin m × Bool → Equiv.Perm (Fin m) :=
  fun x ↦ (if x.2.2 then x.1 * revPerm m else x.1) * (shiftPerm x.2.1)⁻¹

private lemma codeVec_circuitOrbitMap {m : ℕ} (x : Equiv.Perm (Fin m) × Fin m × Bool) :
    codeVec (circuitOrbitMap x : Fin m → Fin m) = codeVec (x.1 : Fin m → Fin m) := by
  rcases x with ⟨a, k, rev⟩
  simp only [circuitOrbitMap, coe_mul_shiftPerm_inv, codeVec_tourShift]
  cases rev
  · rfl
  · simp only [↓reduceIte]
    rw [coe_mul_revPerm, codeVec_tourReverse]

private lemma circuitOrbitMap_injOn {m : ℕ} (hm : 3 ≤ m) :
    ∀ x ∈ distinctCircuitsFinset hm ×ˢ
        ((Finset.univ : Finset (Fin m)) ×ˢ (Finset.univ : Finset Bool)),
      ∀ y ∈ distinctCircuitsFinset hm ×ˢ
        ((Finset.univ : Finset (Fin m)) ×ˢ (Finset.univ : Finset Bool)),
      circuitOrbitMap x = circuitOrbitMap y → x = y := by
  rintro ⟨a₁, k₁, r₁⟩ hx ⟨a₂, k₂, r₂⟩ hy hxy
  rw [Finset.mem_product, mem_distinctCircuitsFinset_iff] at hx hy
  rcases hx with ⟨⟨ha₁0, ha₁lt⟩, _⟩
  rcases hy with ⟨⟨ha₂0, ha₂lt⟩, _⟩
  have hk : k₁ = k₂ := by
    have h1 : circuitOrbitMap (a₁, k₁, r₁) k₁ = ⟨0, by omega⟩ := by
      simp only [circuitOrbitMap, Equiv.Perm.coe_mul, Function.comp_apply, shiftPerm_symm_self]
      cases r₁
      · simpa using ha₁0
      · simp [revPerm_zero hm, ha₁0]
    have h2 : circuitOrbitMap (a₂, k₂, r₂) k₂ = ⟨0, by omega⟩ := by
      simp only [circuitOrbitMap, Equiv.Perm.coe_mul, Function.comp_apply, shiftPerm_symm_self]
      cases r₂
      · simpa using ha₂0
      · simp [revPerm_zero hm, ha₂0]
    rw [hxy] at h1
    exact (circuitOrbitMap (a₂, k₂, r₂)).injective (h1.trans h2.symm)
  subst hk
  have hc : (if r₁ then a₁ * revPerm m else a₁) = (if r₂ then a₂ * revPerm m else a₂) :=
    mul_right_cancel hxy
  have hrev : r₁ = r₂ := by
    cases r₁ <;> cases r₂
    · rfl
    · simp only [Bool.false_eq_true, ↓reduceIte] at hc
      have h1 : a₁ ⟨1, by omega⟩ = a₂ ⟨m - 1, by omega⟩ := by
        have := congrArg (fun p : Equiv.Perm (Fin m) ↦ p ⟨1, by omega⟩) hc
        simpa [revPerm_one hm] using this
      have h2 : a₁ ⟨m - 1, by omega⟩ = a₂ ⟨1, by omega⟩ := by
        have := congrArg (fun p : Equiv.Perm (Fin m) ↦ p ⟨m - 1, by omega⟩) hc
        simpa [revPerm_last hm] using this
      rw [h1, h2] at ha₁lt
      exact absurd ha₁lt (not_lt_of_gt ha₂lt)
    · simp only [Bool.false_eq_true, ↓reduceIte] at hc
      have h1 : a₁ ⟨m - 1, by omega⟩ = a₂ ⟨1, by omega⟩ := by
        have := congrArg (fun p : Equiv.Perm (Fin m) ↦ p ⟨1, by omega⟩) hc
        simpa [revPerm_one hm] using this
      have h2 : a₁ ⟨1, by omega⟩ = a₂ ⟨m - 1, by omega⟩ := by
        have := congrArg (fun p : Equiv.Perm (Fin m) ↦ p ⟨m - 1, by omega⟩) hc
        simpa [revPerm_last hm] using this
      rw [h1, h2] at ha₁lt
      exact absurd ha₁lt (not_lt_of_gt ha₂lt)
    · rfl
  subst hrev
  have ha : a₁ = a₂ := by
    cases r₁
    · simpa using hc
    · simp only [↓reduceIte] at hc
      exact mul_right_cancel hc
  subst ha
  rfl

private lemma circuitOrbitMap_surjOn {m : ℕ} (hm : 3 ≤ m) :
    ∀ b ∈ (Finset.univ : Finset (Equiv.Perm (Fin m))),
      ∃ x ∈ distinctCircuitsFinset hm ×ˢ
        ((Finset.univ : Finset (Fin m)) ×ˢ (Finset.univ : Finset Bool)),
      circuitOrbitMap x = b := by
  intro b _
  let k : Fin m := b.symm ⟨0, by omega⟩
  let c : Equiv.Perm (Fin m) := b * shiftPerm k
  have hc0 : c ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
    simp only [c, Equiv.Perm.coe_mul, Function.comp_apply, shiftPerm_zero, k,
      Equiv.apply_symm_apply]
  have h1ne : (⟨1, by omega⟩ : Fin m) ≠ ⟨m - 1, by omega⟩ := by
    intro h
    have : 1 = m - 1 := congrArg Fin.val h
    omega
  have hcne : c ⟨1, by omega⟩ ≠ c ⟨m - 1, by omega⟩ := c.injective.ne h1ne
  rcases lt_or_gt_of_ne hcne with hlt | hgt
  · refine ⟨(c, k, false), ?_, ?_⟩
    · rw [Finset.mem_product, mem_distinctCircuitsFinset_iff]
      exact ⟨⟨hc0, hlt⟩, Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩
    · simp [circuitOrbitMap, c]
  · refine ⟨(c * revPerm m, k, true), ?_, ?_⟩
    · rw [Finset.mem_product, mem_distinctCircuitsFinset_iff]
      refine ⟨⟨?_, ?_⟩, Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩
      · simp [revPerm_zero hm, hc0]
      · simpa [revPerm_one hm, revPerm_last hm] using hgt
    · simp [circuitOrbitMap, c, mul_assoc, revPerm_mul_self]

/-- Twice the cardinality of `distinctCircuitsFinset hm` equals `(m - 1)!` (Section 2). -/
theorem two_mul_card_distinctCircuitsFinset {m : ℕ} (hm : 3 ≤ m) :
    2 * (distinctCircuitsFinset hm).card = (m - 1).factorial := by
  have hbij :
      (distinctCircuitsFinset hm ×ˢ
        ((Finset.univ : Finset (Fin m)) ×ˢ (Finset.univ : Finset Bool))).card =
        (Finset.univ : Finset (Equiv.Perm (Fin m))).card :=
    Finset.card_bij (fun x _ ↦ circuitOrbitMap x)
      (fun _ _ ↦ Finset.mem_univ _)
      (circuitOrbitMap_injOn hm)
      (fun b hb ↦ by
        obtain ⟨x, hx, hxb⟩ := circuitOrbitMap_surjOn hm b hb
        exact ⟨x, hx, hxb⟩)
  simp only [Finset.card_product, Finset.card_univ, Fintype.card_fin, Fintype.card_bool,
    Fintype.card_perm] at hbij
  have hfac : m.factorial = m * (m - 1).factorial := by
    have h1 : m - 1 + 1 = m := by omega
    rw [← h1, Nat.factorial_succ, h1]
  rw [hfac] at hbij
  have hm0 : 0 < m := by omega
  have hmul : m * (2 * (distinctCircuitsFinset hm).card) = m * (m - 1).factorial := by
    linarith
  exact Nat.eq_of_mul_eq_mul_left hm0 hmul

/-- There are exactly `(m - 1)! / 2` distinct undirected Hamiltonian circuits in
`distinctCircuitsFinset hm` (Section 2 & Theorem 2). -/
theorem card_distinctCircuitsFinset {m : ℕ} (hm : 3 ≤ m) :
    (distinctCircuitsFinset hm).card = (m - 1).factorial / 2 := by
  rw [← two_mul_card_distinctCircuitsFinset hm, Nat.mul_div_right _ (by decide)]

/-- Averaging the elementary information matrices over the `(m - 1)! / 2` canonical distinct
circuits in `distinctCircuitsFinset hm` produces `fullDesignMomentMatrix m` (Theorem 2). -/
theorem distinctCircuits_momentMatrix_eq_fullDesignMomentMatrix {m : ℕ} (hm : 3 ≤ m) :
    (2 / ((m - 1).factorial : ℝ)) •
        (∑ a ∈ distinctCircuitsFinset hm,
          ProbabilityTheory.elemInfoMatrix (codeVec (a : Fin m → Fin m))) =
      fullDesignMomentMatrix m := by
  have hsum :
      (∑ x ∈ distinctCircuitsFinset hm ×ˢ
          ((Finset.univ : Finset (Fin m)) ×ˢ (Finset.univ : Finset Bool)),
        ProbabilityTheory.elemInfoMatrix (codeVec (circuitOrbitMap x : Fin m → Fin m))) =
        ∑ b : Equiv.Perm (Fin m),
          ProbabilityTheory.elemInfoMatrix (codeVec (b : Fin m → Fin m)) :=
    Finset.sum_bij (fun x _ ↦ circuitOrbitMap x)
      (fun _ _ ↦ Finset.mem_univ _)
      (circuitOrbitMap_injOn hm)
      (fun b hb ↦ by
        obtain ⟨x, hx, hxb⟩ := circuitOrbitMap_surjOn hm b hb
        exact ⟨x, hx, hxb⟩)
      (fun _ _ ↦ rfl)
  have hlhs :
      (∑ x ∈ distinctCircuitsFinset hm ×ˢ
          ((Finset.univ : Finset (Fin m)) ×ˢ (Finset.univ : Finset Bool)),
        ProbabilityTheory.elemInfoMatrix (codeVec (circuitOrbitMap x : Fin m → Fin m))) =
        ((2 * m : ℕ) : ℝ) •
          ∑ a ∈ distinctCircuitsFinset hm,
            ProbabilityTheory.elemInfoMatrix (codeVec (a : Fin m → Fin m)) := by
    simp_rw [codeVec_circuitOrbitMap, Finset.sum_product, Finset.sum_const, Finset.card_univ,
      Fintype.card_bool, Fintype.card_fin, ← Finset.smul_sum, smul_smul,
      Nat.cast_smul_eq_nsmul ℝ]
    rw [mul_comm]
  rw [fullDesignMomentMatrix_def, ← hsum, hlhs, smul_smul]
  congr 1
  have hcard : Fintype.card (Equiv.Perm (Fin m)) = m * (m - 1).factorial := by
    rw [Fintype.card_perm, Fintype.card_fin]
    have h1 : m - 1 + 1 = m := by omega
    rw [← h1, Nat.factorial_succ, h1]
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfac_ne : ((m - 1).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [hcard]
  push_cast
  field_simp [hm_ne, hfac_ne]

/-- **Theorem 2 on $\mathcal{A}^*$**: the normalized moment matrix over the `(m - 1)! / 2`
distinct undirected Hamiltonian circuits equals `fullMomentFormula m`
($M_f = \frac{2}{m - 1} I + \frac{2}{(m - 1)(m - 2)} Q$). -/
theorem thm_fullmomentmat_distinctCircuits {m : ℕ} (hm : 3 ≤ m) :
    (2 / ((m - 1).factorial : ℝ)) •
        (∑ a ∈ distinctCircuitsFinset hm,
          ProbabilityTheory.elemInfoMatrix (codeVec (a : Fin m → Fin m))) =
      fullMomentFormula m := by
  rw [distinctCircuits_momentMatrix_eq_fullDesignMomentMatrix hm, thm_fullmomentmat hm]

/-! ### 2. Corollary 1 for Arbitrary Discrete Design Measures -/

/-- Group-averaging identity for any discrete probability design measure `w` on Hamiltonian
circuits `Equiv.Perm (Fin m)`: averaging the conjugated Fisher information matrices
$(R_\pi)^{\mathsf{T}} M(w) R_\pi$ over all $\pi \in S_m$ recovers `fullDesignMomentMatrix m`. -/
theorem avg_conj_edgePermMatrix_infoMatrix {m : ℕ}
    (w : ProbabilityTheory.DiscreteDesign (Equiv.Perm (Fin m))) :
    (Fintype.card (Equiv.Perm (Fin m)) : ℝ)⁻¹ •
        ∑ π : Equiv.Perm (Fin m),
          (edgePermMatrix π)ᵀ *
            ProbabilityTheory.infoMatrix
              (fun a : Equiv.Perm (Fin m) ↦ codeVec (a : Fin m → Fin m)) w *
            edgePermMatrix π =
      fullDesignMomentMatrix m := by
  rw [ProbabilityTheory.infoMatrix_def]
  simp_rw [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [Finset.sum_comm, Finset.smul_sum]
  have hterm :
      ∀ a ∈ w.support,
        (Fintype.card (Equiv.Perm (Fin m)) : ℝ)⁻¹ •
            ∑ π : Equiv.Perm (Fin m),
              w a • ((edgePermMatrix π)ᵀ *
                ProbabilityTheory.elemInfoMatrix (codeVec (a : Fin m → Fin m)) *
                edgePermMatrix π) =
          w a • fullDesignMomentMatrix m := by
    intro a _
    rw [← Finset.smul_sum, smul_comm, avg_conj_edgePermMatrix_elemInfoMatrix a]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_smul, w.sum_support_eq_one, one_smul]

/-- **Corollary 1 for Arbitrary Design Measures**: for any convex set `S` of moment matrices closed
under edge-permutation conjugation and any concave, edge-permutation-invariant criterion `ϕ` on
`S`, the full-design moment matrix maximizes `ϕ` over all discrete design measures `w` whose
information matrix lies in `S`. -/
theorem cor_fulloptimal_discreteDesign {m : ℕ}
    (S : Set (Matrix (EdgePair m) (EdgePair m) ℝ))
    (ϕ : Matrix (EdgePair m) (EdgePair m) ℝ → ℝ)
    (hconv : ConcaveOn ℝ S ϕ)
    (hinv : IsEdgePermInvariant ϕ)
    (hS : ∀ (π : Equiv.Perm (Fin m)) {M : Matrix (EdgePair m) (EdgePair m) ℝ},
      M ∈ S → (edgePermMatrix π)ᵀ * M * edgePermMatrix π ∈ S)
    (w : ProbabilityTheory.DiscreteDesign (Equiv.Perm (Fin m)))
    (hw : ProbabilityTheory.infoMatrix
      (fun a : Equiv.Perm (Fin m) ↦ codeVec (a : Fin m → Fin m)) w ∈ S) :
    ϕ (ProbabilityTheory.infoMatrix
        (fun a : Equiv.Perm (Fin m) ↦ codeVec (a : Fin m → Fin m)) w) ≤
      ϕ (fullDesignMomentMatrix m) := by
  rw [isEdgePermInvariant_iff] at hinv
  let M := ProbabilityTheory.infoMatrix
    (fun a : Equiv.Perm (Fin m) ↦ codeVec (a : Fin m → Fin m)) w
  let wt : Equiv.Perm (Fin m) → ℝ := fun _ ↦ (Fintype.card (Equiv.Perm (Fin m)) : ℝ)⁻¹
  let p : Equiv.Perm (Fin m) → Matrix (EdgePair m) (EdgePair m) ℝ :=
    fun π ↦ (edgePermMatrix π)ᵀ * M * edgePermMatrix π
  have hcard : (Fintype.card (Equiv.Perm (Fin m)) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hw₀ : ∀ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin m))), 0 ≤ wt π :=
    fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)
  have hw₁ : (∑ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin m))), wt π) = 1 := by
    simp [wt, hcard]
  have hp : ∀ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin m))), p π ∈ S :=
    fun π _ ↦ hS π hw
  have hjensen := hconv.le_map_sum hw₀ hw₁ hp
  have hlhs : (∑ π : Equiv.Perm (Fin m), wt π • ϕ (p π)) = ϕ M := by
    simp_rw [p, hinv _ M, smul_eq_mul, ← Finset.sum_mul, hw₁, one_mul]
  have hrhs : (∑ π : Equiv.Perm (Fin m), wt π • p π) = fullDesignMomentMatrix m := by
    rw [← Finset.smul_sum]
    exact avg_conj_edgePermMatrix_infoMatrix w
  rwa [hlhs, hrhs] at hjensen

/-! ### 3. Bayesian $D$-Optimality Specialization and Relative $D$-Efficiency -/

/-- Orthogonality of the edge-permutation matrix $R_\pi$: $R_\pi^{\mathsf{T}} R_\pi = I$. -/
theorem edgePermMatrix_transpose_mul_self {m : ℕ} (π : Equiv.Perm (Fin m)) :
    (edgePermMatrix π)ᵀ * edgePermMatrix π = 1 := by
  ext e₁ e₂
  have h := conj_edgePermMatrix_apply π (1 : Matrix (EdgePair m) (EdgePair m) ℝ) e₁ e₂
  rw [Matrix.mul_one] at h
  rw [h]
  simp only [Matrix.one_apply, (edgePerm π.symm).injective.eq_iff]

/-- The determinant of `edgePermMatrix π` satisfies $\det(R_\pi)^2 = 1$. -/
theorem det_edgePermMatrix_sq {m : ℕ} (π : Equiv.Perm (Fin m)) :
    (edgePermMatrix π).det ^ 2 = 1 := by
  rw [sq]
  conv_lhs => arg 1; rw [← Matrix.det_transpose]
  rw [← Matrix.det_mul, edgePermMatrix_transpose_mul_self, Matrix.det_one]

/-- Conjugation by `edgePermMatrix π` preserves the matrix determinant. -/
theorem det_conj_edgePermMatrix {m : ℕ} (π : Equiv.Perm (Fin m))
    (A : Matrix (EdgePair m) (EdgePair m) ℝ) :
    ((edgePermMatrix π)ᵀ * A * edgePermMatrix π).det = A.det := by
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  calc
    (edgePermMatrix π).det * A.det * (edgePermMatrix π).det =
        (edgePermMatrix π).det ^ 2 * A.det := by ring
    _ = 1 * A.det := by rw [det_edgePermMatrix_sq]
    _ = A.det := one_mul _

private lemma conj_edgePermMatrix_posSemidef {m : ℕ} (π : Equiv.Perm (Fin m))
    {M : Matrix (EdgePair m) (EdgePair m) ℝ} (hM : M.PosSemidef) :
    ((edgePermMatrix π)ᵀ * M * edgePermMatrix π).PosSemidef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hM.conjTranspose_mul_mul_same (edgePermMatrix π)

/-- Adding a positive scalar multiple `c • 1` (`0 < c`) of the identity matrix to any positive
semidefinite matrix yields a positive definite matrix. -/
theorem posDef_add_scalar_of_posSemidef {m : ℕ}
    {M : Matrix (EdgePair m) (EdgePair m) ℝ} (hM : M.PosSemidef)
    {c : ℝ} (hc : 0 < c) :
    (M + c • (1 : Matrix (EdgePair m) (EdgePair m) ℝ)).PosDef :=
  Matrix.PosDef.posSemidef_add hM (Matrix.PosDef.one.smul hc)

/-- For an isotropic scalar prior $R = c I$, the Bayesian $D$-optimality criterion
`momentBayesDCriterion (c • 1)` is edge-permutation invariant. -/
theorem isEdgePermInvariant_momentBayesDCriterion_scalar {m : ℕ} (c : ℝ) :
    IsEdgePermInvariant
      (momentBayesDCriterion (c • (1 : Matrix (EdgePair m) (EdgePair m) ℝ))) := by
  rw [isEdgePermInvariant_iff]
  intro π M
  rw [momentBayesDCriterion_apply, momentBayesDCriterion_apply]
  have hconj :
      (edgePermMatrix π)ᵀ * M * edgePermMatrix π + c • 1 =
        (edgePermMatrix π)ᵀ * (M + c • 1) * edgePermMatrix π := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      edgePermMatrix_transpose_mul_self]
  rw [hconj, det_conj_edgePermMatrix]

/-- For an isotropic scalar prior $R = c I$, the log-determinant criterion
$M \mapsto \log \det(M + c I)$ is edge-permutation invariant. -/
theorem isEdgePermInvariant_log_det_add_scalar {m : ℕ} (c : ℝ) :
    IsEdgePermInvariant
      (fun M : Matrix (EdgePair m) (EdgePair m) ℝ ↦ Real.log (M + c • 1).det) := by
  rw [isEdgePermInvariant_iff]
  intro π M
  have h := (isEdgePermInvariant_iff _).mp
    (isEdgePermInvariant_momentBayesDCriterion_scalar (m := m) c) π M
  rw [momentBayesDCriterion_apply, momentBayesDCriterion_apply] at h
  rw [h]

private lemma convex_posSemidef (m : ℕ) :
    Convex ℝ {M : Matrix (EdgePair m) (EdgePair m) ℝ | M.PosSemidef} := by
  intro M₁ hM₁ M₂ hM₂ a b ha hb _
  exact (hM₁.smul ha).add (hM₂.smul hb)

/-- Strict concavity of $M \mapsto \log \det(M + c I)$ on positive semidefinite matrices for
`0 < c`. -/
theorem strictConcaveOn_log_det_add_scalar {m : ℕ} {c : ℝ} (hc : 0 < c) :
    StrictConcaveOn ℝ {M : Matrix (EdgePair m) (EdgePair m) ℝ | M.PosSemidef}
      (fun M ↦ Real.log (M + c • 1).det) := by
  refine ⟨convex_posSemidef m, fun M₁ hM₁ M₂ hM₂ hne a b ha hb hab ↦ ?_⟩
  have h1 : (M₁ + c • (1 : Matrix (EdgePair m) (EdgePair m) ℝ)).PosDef :=
    posDef_add_scalar_of_posSemidef hM₁ hc
  have h2 : (M₂ + c • (1 : Matrix (EdgePair m) (EdgePair m) ℝ)).PosDef :=
    posDef_add_scalar_of_posSemidef hM₂ hc
  have hne' :
      M₁ + c • (1 : Matrix (EdgePair m) (EdgePair m) ℝ) ≠
        M₂ + c • (1 : Matrix (EdgePair m) (EdgePair m) ℝ) :=
    fun h ↦ hne (add_right_cancel h)
  have hcomb :
      a • M₁ + b • M₂ + c • (1 : Matrix (EdgePair m) (EdgePair m) ℝ) =
        a • (M₁ + c • 1) + b • (M₂ + c • 1) := by
    rw [smul_add, smul_add]
    calc
      a • M₁ + b • M₂ + c • (1 : Matrix (EdgePair m) (EdgePair m) ℝ) =
          a • M₁ + b • M₂ + (a + b) • (c • 1) := by rw [hab, one_smul]
      _ = a • M₁ + b • M₂ + (a • (c • 1) + b • (c • 1)) := by rw [add_smul]
      _ = a • M₁ + a • (c • 1) + (b • M₂ + b • (c • 1)) := by abel
  dsimp only
  rw [hcomb]
  simpa [smul_eq_mul] using Matrix.log_det_convex_combination_gt h1 h2 hne' ha hb hab

/-- Concavity of $M \mapsto \log \det(M + c I)$ on positive semidefinite matrices for `0 < c`. -/
theorem concaveOn_log_det_add_scalar {m : ℕ} {c : ℝ} (hc : 0 < c) :
    ConcaveOn ℝ {M : Matrix (EdgePair m) (EdgePair m) ℝ | M.PosSemidef}
      (fun M ↦ Real.log (M + c • 1).det) :=
  (strictConcaveOn_log_det_add_scalar hc).concaveOn

/-- **Bayesian $D$-Optimality for Arbitrary Discrete Designs**: under an isotropic prior precision
$R = c I$ (`0 < c`), the full-design moment matrix maximizes `momentBayesDCriterion (c • 1)` over
all discrete probability design measures `w` on Hamiltonian circuits. -/
theorem cor_fulloptimal_bayesD_discreteDesign {m : ℕ} {c : ℝ} (hc : 0 < c)
    (w : ProbabilityTheory.DiscreteDesign (Equiv.Perm (Fin m))) :
    momentBayesDCriterion (c • 1)
        (ProbabilityTheory.infoMatrix
          (fun a : Equiv.Perm (Fin m) ↦ codeVec (a : Fin m → Fin m)) w) ≤
      momentBayesDCriterion (c • 1) (fullDesignMomentMatrix m) := by
  have hlog := cor_fulloptimal_discreteDesign
    {M : Matrix (EdgePair m) (EdgePair m) ℝ | M.PosSemidef}
    (fun M ↦ Real.log (M + c • 1).det)
    (concaveOn_log_det_add_scalar hc)
    (isEdgePermInvariant_log_det_add_scalar c)
    (fun π _ hM ↦ conj_edgePermMatrix_posSemidef π hM)
    w
    (ProbabilityTheory.infoMatrix_posSemidef _ w)
  have hpos₁ :
      0 < (ProbabilityTheory.infoMatrix
        (fun a : Equiv.Perm (Fin m) ↦ codeVec (a : Fin m → Fin m)) w + c • 1).det :=
    (posDef_add_scalar_of_posSemidef (ProbabilityTheory.infoMatrix_posSemidef _ w) hc).det_pos
  have hpos₂ : 0 < (fullDesignMomentMatrix m + c • 1).det :=
    (posDef_add_scalar_of_posSemidef (fullDesignMomentMatrix_posSemidef m) hc).det_pos
  rw [momentBayesDCriterion_apply, momentBayesDCriterion_apply]
  exact (Real.log_le_log_iff hpos₁ hpos₂).mp hlog

/-- **Bayesian $D$-Optimality for Exact $n$-Run Designs**: under an isotropic prior precision
$R = c I$ (`0 < c`), the full-design moment matrix maximizes `momentBayesDCriterion (c • 1)` over
all $n$-run Hamiltonian circuit designs `D : Fin n → Equiv.Perm (Fin m)` (`0 < n`). -/
theorem cor_fulloptimal_bayesD {n m : ℕ} (hn : 0 < n) {c : ℝ} (hc : 0 < c)
    (D : Fin n → Equiv.Perm (Fin m)) :
    momentBayesDCriterion (c • 1) (designMomentMatrix (fun i ↦ (D i : Fin m → Fin m))) ≤
      momentBayesDCriterion (c • 1) (fullDesignMomentMatrix m) := by
  have hbridge :
      designMomentMatrix (fun i ↦ (D i : Fin m → Fin m)) =
        ProbabilityTheory.infoMatrix
          (fun a : Equiv.Perm (Fin m) ↦ codeVec (a : Fin m → Fin m))
          (ProbabilityTheory.DiscreteDesign.empiricalFin hn D) := by
    rw [designMomentMatrix_def, designGramMatrix_eq_sum_elemInfoMatrix,
      ProbabilityTheory.infoMatrix_empiricalFin hn]
  rw [hbridge]
  exact cor_fulloptimal_bayesD_discreteDesign hc
    (ProbabilityTheory.DiscreteDesign.empiricalFin hn D)

/-- Exact scaling relation between the unnormalized Eq. (4) criterion
`bayesDOptimality R D = |X_Dᵀ X_D + R|` and the normalized moment criterion
`momentBayesDCriterion ((n : ℝ)⁻¹ • R) (designMomentMatrix D)` for any `n`-run design (`0 < n`). -/
theorem bayesDOptimality_eq_pow_mul_momentBayesDCriterion {n m : ℕ} (hn : 0 < n)
    (R : Matrix (EdgePair m) (EdgePair m) ℝ) (D : Fin n → (Fin m → Fin m)) :
    bayesDOptimality R D =
      (n : ℝ) ^ (Fintype.card (EdgePair m)) *
        momentBayesDCriterion ((n : ℝ)⁻¹ • R) (designMomentMatrix D) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  rw [bayesDOptimality_apply, momentBayesDCriterion_apply, designMomentMatrix_def]
  have hmat :
      designGramMatrix D + R =
        (n : ℝ) • ((n : ℝ)⁻¹ • designGramMatrix D + (n : ℝ)⁻¹ • R) := by
    simp only [smul_add, smul_smul, mul_inv_cancel₀ hn0, one_smul]
  rw [hmat, Matrix.det_smul]

/-- **Fixed-Run-Size Eq. (4) Bayesian $D$-Optimality**: for fixed run size `n > 0` and isotropic
prior precision $R = c I$ (`0 < c`), any `n`-run design `D_opt` whose moment matrix equals
`fullDesignMomentMatrix m` maximizes the unnormalized Eq. (4) criterion
`bayesDOptimality (c • 1)` over all `n`-run Hamiltonian circuit designs `D`. -/
theorem cor_fulloptimal_bayesDOptimality {n m : ℕ} (hn : 0 < n) {c : ℝ} (hc : 0 < c)
    (D_opt : Fin n → (Fin m → Fin m))
    (hopt : designMomentMatrix D_opt = fullDesignMomentMatrix m)
    (D : Fin n → Equiv.Perm (Fin m)) :
    bayesDOptimality (c • 1) (fun i ↦ (D i : Fin m → Fin m)) ≤
      bayesDOptimality (c • 1) D_opt := by
  rw [bayesDOptimality_eq_pow_mul_momentBayesDCriterion hn,
    bayesDOptimality_eq_pow_mul_momentBayesDCriterion hn, hopt, smul_smul]
  have hc' : 0 < (n : ℝ)⁻¹ * c := mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hn)) hc
  exact mul_le_mul_of_nonneg_left (cor_fulloptimal_bayesD hn hc' D) (by positivity)

/-- **Relative $D$-Efficiency Bound**: under an isotropic prior precision $R = c I$ (`0 < c`),
the relative Bayesian $D$-efficiency of every $n$-run Hamiltonian circuit design `D` (`0 < n`)
relative to `fullDesignMomentMatrix m` lies in `[0, 1]`. -/
theorem relativeDEfficiency_mem_Icc {n m : ℕ} (hn : 0 < n) {c : ℝ} (hc : 0 < c)
    (D : Fin n → Equiv.Perm (Fin m)) :
    0 ≤ relativeDEfficiency (c • 1) (fullDesignMomentMatrix m)
        (fun i ↦ (D i : Fin m → Fin m)) ∧
      relativeDEfficiency (c • 1) (fullDesignMomentMatrix m)
        (fun i ↦ (D i : Fin m → Fin m)) ≤ 1 := by
  have hpos₁ : 0 < (designMomentMatrix (fun i ↦ (D i : Fin m → Fin m)) + c • 1).det :=
    (posDef_add_scalar_of_posSemidef (designMomentMatrix_posSemidef _) hc).det_pos
  have hpos₂ : 0 < (fullDesignMomentMatrix m + c • 1).det :=
    (posDef_add_scalar_of_posSemidef (fullDesignMomentMatrix_posSemidef m) hc).det_pos
  refine ⟨relativeDEfficiency_nonneg _ _ _ hpos₁.le hpos₂.le, ?_⟩
  rw [relativeDEfficiency_apply]
  have hle :
      (designMomentMatrix (fun i ↦ (D i : Fin m → Fin m)) + c • 1).det ≤
        (fullDesignMomentMatrix m + c • 1).det := by
    simpa [momentBayesDCriterion_apply] using cor_fulloptimal_bayesD hn hc D
  exact Real.rpow_le_one (div_nonneg hpos₁.le hpos₂.le) (div_le_one_of_le₀ hle hpos₂.le)
    (by positivity)

/-! ### 4. Strict Concavity Uniqueness of the Optimal Moment Matrix -/

/-- Under any strictly concave, edge-permutation-invariant criterion `ϕ` on a conjugation-closed
set `S`, any $n$-run Hamiltonian circuit design (`0 < n`) attaining at least the full-design value
`ϕ (fullDesignMomentMatrix m)` must have moment matrix equal to `fullDesignMomentMatrix m`. -/
theorem eq_fullDesignMomentMatrix_of_strictConcave_optimal {n m : ℕ} (hn : 0 < n)
    (S : Set (Matrix (EdgePair m) (EdgePair m) ℝ))
    (ϕ : Matrix (EdgePair m) (EdgePair m) ℝ → ℝ)
    (hconv : StrictConcaveOn ℝ S ϕ)
    (hinv : IsEdgePermInvariant ϕ)
    (hS : ∀ (π : Equiv.Perm (Fin m)) {M : Matrix (EdgePair m) (EdgePair m) ℝ},
      M ∈ S → (edgePermMatrix π)ᵀ * M * edgePermMatrix π ∈ S)
    (D : Fin n → Equiv.Perm (Fin m))
    (hD : designMomentMatrix (fun i ↦ (D i : Fin m → Fin m)) ∈ S)
    (hopt : ϕ (fullDesignMomentMatrix m) ≤
      ϕ (designMomentMatrix (fun i ↦ (D i : Fin m → Fin m)))) :
    designMomentMatrix (fun i ↦ (D i : Fin m → Fin m)) = fullDesignMomentMatrix m := by
  rw [isEdgePermInvariant_iff] at hinv
  let M := designMomentMatrix (fun i ↦ (D i : Fin m → Fin m))
  let M_f := fullDesignMomentMatrix m
  let wt : Equiv.Perm (Fin m) → ℝ := fun _ ↦ (Fintype.card (Equiv.Perm (Fin m)) : ℝ)⁻¹
  have hcard : (Fintype.card (Equiv.Perm (Fin m)) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hw₀ : ∀ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin m))), 0 ≤ wt π :=
    fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)
  have hw₁ : (∑ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin m))), wt π) = 1 := by
    simp [wt, hcard]
  have hMf_mem : M_f ∈ S := by
    have hsum_mem := hconv.1.sum_mem hw₀ hw₁
      (fun π _ ↦ hS π hD)
    rwa [← Finset.smul_sum, avg_conj_edgePermMatrix_designMomentMatrix hn D] at hsum_mem
  by_contra hne
  let M_mid : Matrix (EdgePair m) (EdgePair m) ℝ := (1 / 2 : ℝ) • M + (1 / 2 : ℝ) • M_f
  have hmid_mem : M_mid ∈ S :=
    hconv.1 hD hMf_mem (by norm_num) (by norm_num) (by norm_num)
  have hstrict : (1 / 2 : ℝ) • ϕ M + (1 / 2 : ℝ) • ϕ M_f < ϕ M_mid :=
    hconv.2 hD hMf_mem hne (by norm_num) (by norm_num) (by norm_num)
  have havg_mid :
      (∑ π : Equiv.Perm (Fin m),
        wt π • ((edgePermMatrix π)ᵀ * M_mid * edgePermMatrix π)) = M_f := by
    rw [← Finset.smul_sum]
    have hdist :
        ∀ π : Equiv.Perm (Fin m),
          (edgePermMatrix π)ᵀ * M_mid * edgePermMatrix π =
            (1 / 2 : ℝ) • ((edgePermMatrix π)ᵀ * M * edgePermMatrix π) +
              (1 / 2 : ℝ) • M_f := by
      intro π
      simp only [M_mid, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
      rw [fullDesignMomentMatrix_conj_edgePermMatrix π]
    have hconst :
        (Fintype.card (Equiv.Perm (Fin m)) : ℝ)⁻¹ •
            (∑ _π : Equiv.Perm (Fin m), M_f) = M_f := by
      rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
        inv_mul_cancel₀ hcard, one_smul]
    simp_rw [hdist]
    rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum, smul_add,
      smul_comm (Fintype.card (Equiv.Perm (Fin m)) : ℝ)⁻¹ (1 / 2 : ℝ),
      smul_comm (Fintype.card (Equiv.Perm (Fin m)) : ℝ)⁻¹ (1 / 2 : ℝ),
      avg_conj_edgePermMatrix_designMomentMatrix hn D, hconst]
    change (1 / 2 : ℝ) • M_f + (1 / 2 : ℝ) • M_f = M_f
    rw [← add_smul]
    norm_num
  have hjensen := hconv.concaveOn.le_map_sum hw₀ hw₁ (fun π _ ↦ hS π hmid_mem)
  have hlhs :
      (∑ π : Equiv.Perm (Fin m), wt π • ϕ ((edgePermMatrix π)ᵀ * M_mid * edgePermMatrix π)) =
        ϕ M_mid := by
    simp_rw [hinv _ M_mid, smul_eq_mul, ← Finset.sum_mul, hw₁, one_mul]
  rw [hlhs, havg_mid] at hjensen
  simp only [smul_eq_mul] at hstrict
  linarith

/-- Any $n$-run Hamiltonian circuit design (`0 < n`) attaining optimal Bayesian $D$-optimality
under an isotropic prior precision $R = c I$ (`0 < c`) must have moment matrix equal to
`fullDesignMomentMatrix m`. -/
theorem eq_fullDesignMomentMatrix_of_bayesD_optimal {n m : ℕ} (hn : 0 < n) {c : ℝ} (hc : 0 < c)
    (D : Fin n → Equiv.Perm (Fin m))
    (hopt : momentBayesDCriterion (c • 1) (fullDesignMomentMatrix m) ≤
      momentBayesDCriterion (c • 1) (designMomentMatrix (fun i ↦ (D i : Fin m → Fin m)))) :
    designMomentMatrix (fun i ↦ (D i : Fin m → Fin m)) = fullDesignMomentMatrix m := by
  rw [momentBayesDCriterion_apply, momentBayesDCriterion_apply] at hopt
  have hpos : 0 < (fullDesignMomentMatrix m + c • 1).det :=
    (posDef_add_scalar_of_posSemidef (fullDesignMomentMatrix_posSemidef m) hc).det_pos
  have hlog :
      Real.log (fullDesignMomentMatrix m + c • 1).det ≤
        Real.log (designMomentMatrix (fun i ↦ (D i : Fin m → Fin m)) + c • 1).det :=
    Real.log_le_log hpos hopt
  exact eq_fullDesignMomentMatrix_of_strictConcave_optimal hn
    {M : Matrix (EdgePair m) (EdgePair m) ℝ | M.PosSemidef}
    (fun M ↦ Real.log (M + c • 1).det)
    (strictConcaveOn_log_det_add_scalar hc)
    (isEdgePermInvariant_log_det_add_scalar c)
    (fun π _ hM ↦ conj_edgePermMatrix_posSemidef π hM)
    D
    (designMomentMatrix_posSemidef _)
    hlog

/-! ### 5. Anisotropic Diagonal-$R$ Counterexample on $K_4$ -/

/-- Anisotropic positive-definite diagonal prior precision matrix on `EdgePair 4` assigning weight
`1` to edge `(0, 1)` and weight `100` to the other five edges of $K_4$. -/
def anisotropicPriorFin4 : Matrix (EdgePair 4) (EdgePair 4) ℝ :=
  Matrix.diagonal fun e ↦ if e = ⟨(0, 1), by decide⟩ then (1 : ℝ) else 100

theorem anisotropicPriorFin4_def :
    anisotropicPriorFin4 =
      Matrix.diagonal fun e ↦ if e = ⟨(0, 1), by decide⟩ then (1 : ℝ) else 100 := by
  rfl

@[simp]
theorem anisotropicPriorFin4_apply (e₁ e₂ : EdgePair 4) :
    anisotropicPriorFin4 e₁ e₂ =
      if e₁ = e₂ then (if e₁ = ⟨(0, 1), by decide⟩ then (1 : ℝ) else 100) else 0 := by
  simp [anisotropicPriorFin4_def, Matrix.diagonal_apply]

private def edgePair4ToFin6 (e : EdgePair 4) : Fin 6 :=
  match e.1.1.1, e.1.2.1 with
  | 0, 1 => 0
  | 0, 2 => 1
  | 0, 3 => 2
  | 1, 2 => 3
  | 1, 3 => 4
  | _, _ => 5

private def fin6ToEdgePair4 : Fin 6 → EdgePair 4
  | 0 => ⟨(0, 1), by decide⟩
  | 1 => ⟨(0, 2), by decide⟩
  | 2 => ⟨(0, 3), by decide⟩
  | 3 => ⟨(1, 2), by decide⟩
  | 4 => ⟨(1, 3), by decide⟩
  | 5 => ⟨(2, 3), by decide⟩

private def edgePair4Equiv : EdgePair 4 ≃ Fin 6 where
  toFun := edgePair4ToFin6
  invFun := fin6ToEdgePair4
  left_inv e := by
    rcases e with ⟨⟨a, b⟩, hab⟩
    fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | rfl
  right_inv i := by
    fin_cases i <;> rfl

private def anisoPriorFin6Q : Matrix (Fin 6) (Fin 6) ℚ :=
  Matrix.diagonal fun i ↦ if i = 0 then 1 else 100

private def idTourCodeFin6Q (i : Fin 6) : ℚ :=
  if i = 0 ∨ i = 2 ∨ i = 3 ∨ i = 5 then 1 else 0

private def idTourMomentFin6Q : Matrix (Fin 6) (Fin 6) ℚ :=
  Matrix.vecMulVec idTourCodeFin6Q idTourCodeFin6Q

private def fullMomentFin6Q : Matrix (Fin 6) (Fin 6) ℚ :=
  Matrix.of fun i j ↦
    if i = j then 2 / 3 else if i.1 + j.1 = 5 then 2 / 3 else 1 / 3

private lemma tourHasEdge_id_fin4_iff (i : Fin 6) :
    tourHasEdge ((1 : Equiv.Perm (Fin 4)) : Fin 4 → Fin 4) (edgePair4Equiv.symm i) ↔
      (i = 0 ∨ i = 2 ∨ i = 3 ∨ i = 5) := by
  fin_cases i <;>
    (rw [tourHasEdge_iff]; simp_rw [cyclicNext_def]; decide)

private lemma edgePair4_disjoint_iff (i j : Fin 6) :
    (edgePair4Equiv.symm i).Disjoint (edgePair4Equiv.symm j) ↔ i.1 + j.1 = 5 := by
  fin_cases i <;> fin_cases j <;>
    (rw [EdgePair.disjoint_iff]; decide)

private lemma reindex_aniso_idTour :
    Matrix.reindex edgePair4Equiv edgePair4Equiv
        (designMomentMatrix (fun _ : Fin 1 ↦ ((1 : Equiv.Perm (Fin 4)) : Fin 4 → Fin 4)) +
          anisotropicPriorFin4) =
      (Rat.castHom ℝ).mapMatrix (idTourMomentFin6Q + anisoPriorFin6Q) := by
  ext i j
  have he0 : edgePair4Equiv.symm i = ⟨(0, 1), by decide⟩ ↔ i = 0 := by
    change edgePair4Equiv.symm i = edgePair4Equiv.symm 0 ↔ i = 0
    exact edgePair4Equiv.symm.injective.eq_iff
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.add_apply,
    RingHom.mapMatrix_apply, Matrix.map_apply, Rat.coe_castHom,
    designMomentMatrix_apply, anisotropicPriorFin4_apply, idTourMomentFin6Q,
    Matrix.vecMulVec_apply, idTourCodeFin6Q, anisoPriorFin6Q, Matrix.diagonal_apply,
    Finset.univ_unique, Finset.sum_singleton, Nat.cast_one, inv_one, one_mul,
    edgeIndicator_apply, tourHasEdge_id_fin4_iff, edgePair4Equiv.symm.injective.eq_iff, he0]
  push_cast
  split_ifs <;> norm_num

private lemma reindex_aniso_fullDesign :
    Matrix.reindex edgePair4Equiv edgePair4Equiv
        (fullDesignMomentMatrix 4 + anisotropicPriorFin4) =
      (Rat.castHom ℝ).mapMatrix (fullMomentFin6Q + anisoPriorFin6Q) := by
  rw [thm_fullmomentmat (by omega : 3 ≤ 4)]
  ext i j
  have he0 : edgePair4Equiv.symm i = ⟨(0, 1), by decide⟩ ↔ i = 0 := by
    change edgePair4Equiv.symm i = edgePair4Equiv.symm 0 ↔ i = 0
    exact edgePair4Equiv.symm.injective.eq_iff
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.add_apply,
    RingHom.mapMatrix_apply, Matrix.map_apply, Rat.coe_castHom,
    fullMomentFormula_apply, edgeOverlapMatrix_apply, anisotropicPriorFin4_apply,
    fullMomentFin6Q, Matrix.of_apply, anisoPriorFin6Q, Matrix.diagonal_apply,
    edgePair4_disjoint_iff, edgePair4Equiv.symm.injective.eq_iff, he0]
  push_cast
  split_ifs <;> norm_num

private lemma det_eq_of_lu {A L U : Matrix (Fin 6) (Fin 6) ℚ}
    (hLU : L * U = A)
    (hL : ∀ i j : Fin 6, i < j → L i j = 0)
    (hU : ∀ i j : Fin 6, j < i → U i j = 0) :
    A.det = (∏ i : Fin 6, L i i) * (∏ i : Fin 6, U i i) := by
  rw [← hLU, Matrix.det_mul,
    Matrix.det_of_isLowerTriangular L (fun i j hij ↦ hL i j hij),
    Matrix.det_of_isUpperTriangular (fun i j hij ↦ hU i j hij)]

private def anisoIdL : Matrix (Fin 6) (Fin 6) ℚ :=
  !![1, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0;
     1 / 2, 0, 1, 0, 0, 0;
     1 / 2, 0, 1 / 201, 1, 0, 0;
     0, 0, 0, 0, 1, 0;
     1 / 2, 0, 1 / 201, 1 / 202, 0, 1]

private def anisoIdU : Matrix (Fin 6) (Fin 6) ℚ :=
  !![2, 0, 1, 1, 0, 1;
     0, 100, 0, 0, 0, 0;
     0, 0, 201 / 2, 1 / 2, 0, 1 / 2;
     0, 0, 0, 20200 / 201, 0, 100 / 201;
     0, 0, 0, 0, 100, 0;
     0, 0, 0, 0, 0, 10150 / 101]

private def anisoFullL : Matrix (Fin 6) (Fin 6) ℚ :=
  !![1, 0, 0, 0, 0, 0;
     1 / 5, 1, 0, 0, 0, 0;
     1 / 5, 4 / 1509, 1, 0, 0, 0;
     1 / 5, 4 / 1509, 2713 / 455413, 1, 0, 0;
     1 / 5, 3 / 503, 1200 / 455413, 600 / 229063, 1, 0;
     2 / 5, 1 / 503, 3 / 1513, 903 / 458126, 3 / 1526, 1]

private def anisoFullU : Matrix (Fin 6) (Fin 6) ℚ :=
  !![5 / 3, 1 / 3, 1 / 3, 1 / 3, 1 / 3, 2 / 3;
     0, 503 / 5, 4 / 15, 4 / 15, 3 / 5, 1 / 5;
     0, 0, 455413 / 4527, 2713 / 4527, 400 / 1509, 301 / 1509;
     0, 0, 0, 45812600 / 455413, 120000 / 455413, 300 / 1513;
     0, 0, 0, 0, 23042600 / 229063, 45300 / 229063;
     0, 0, 0, 0, 0, 76604 / 763]

private lemma det_aniso_idTour_Q :
    (idTourMomentFin6Q + anisoPriorFin6Q).det = 20300000000 := by
  have hLU : anisoIdL * anisoIdU = idTourMomentFin6Q + anisoPriorFin6Q := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_six, anisoIdL, anisoIdU, idTourMomentFin6Q,
        Matrix.vecMulVec_apply, idTourCodeFin6Q, anisoPriorFin6Q] <;> norm_num
  have hL : ∀ i j : Fin 6, i < j → anisoIdL i j = 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | simp [anisoIdL]
  have hU : ∀ i j : Fin 6, j < i → anisoIdU i j = 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | simp [anisoIdU]
  rw [det_eq_of_lu hLU hL hU]
  simp [Fin.prod_univ_six, anisoIdL, anisoIdU]
  norm_num

private lemma det_aniso_fullDesign_Q :
    (fullMomentFin6Q + anisoPriorFin6Q).det = 462688160000 / 27 := by
  have hLU : anisoFullL * anisoFullU = fullMomentFin6Q + anisoPriorFin6Q := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_six, anisoFullL, anisoFullU, fullMomentFin6Q,
        anisoPriorFin6Q] <;> norm_num
  have hL : ∀ i j : Fin 6, i < j → anisoFullL i j = 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | simp [anisoFullL]
  have hU : ∀ i j : Fin 6, j < i → anisoFullU i j = 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | simp [anisoFullU]
  rw [det_eq_of_lu hLU hL hU]
  simp [Fin.prod_univ_six, anisoFullL, anisoFullU]
  norm_num

/-- **Anisotropic Prior Counterexample**: when the diagonal prior precision matrix `R` is not
isotropic (scalar), `fullDesignMomentMatrix 4` need not maximize `momentBayesDCriterion R`;
specifically, for `anisotropicPriorFin4`, the single-circuit design using the identity tour
achieves strictly larger determinant than the full design. -/
theorem not_fulloptimal_bayesD_anisotropic_fin4 :
    anisotropicPriorFin4.PosDef ∧
      momentBayesDCriterion anisotropicPriorFin4 (fullDesignMomentMatrix 4) <
        momentBayesDCriterion anisotropicPriorFin4
          (designMomentMatrix (fun _ : Fin 1 ↦ ((1 : Equiv.Perm (Fin 4)) : Fin 4 → Fin 4))) := by
  refine ⟨?_, ?_⟩
  · rw [anisotropicPriorFin4_def, Matrix.posDef_diagonal_iff]
    intro e
    split_ifs <;> norm_num
  · rw [momentBayesDCriterion_apply, momentBayesDCriterion_apply]
    have hdet₁ :
        (fullDesignMomentMatrix 4 + anisotropicPriorFin4).det =
          ((462688160000 / 27 : ℚ) : ℝ) := by
      rw [← Matrix.det_reindex_self edgePair4Equiv, reindex_aniso_fullDesign,
        ← RingHom.map_det (Rat.castHom ℝ), det_aniso_fullDesign_Q]
      rfl
    have hdet₂ :
        (designMomentMatrix (fun _ : Fin 1 ↦ ((1 : Equiv.Perm (Fin 4)) : Fin 4 → Fin 4)) +
            anisotropicPriorFin4).det =
          ((20300000000 : ℚ) : ℝ) := by
      rw [← Matrix.det_reindex_self edgePair4Equiv, reindex_aniso_idTour,
        ← RingHom.map_det (Rat.castHom ℝ), det_aniso_idTour_Q]
      rfl
    rw [hdet₁, hdet₂]
    norm_num

end Papers.arxiv_2410_17392
