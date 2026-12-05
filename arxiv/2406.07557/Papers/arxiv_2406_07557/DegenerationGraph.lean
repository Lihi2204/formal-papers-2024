module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Kaygorodov, Yury Volkov,
   "Degenerations of noncommutative Heisenberg algebras", arXiv:2406.07557,
   https://arxiv.org/abs/2406.07557, DOI: https://doi.org/10.1080/00927872.2023.2202752. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2406_07557/README.md.
-/

public import Papers.arxiv_2406_07557.GraphCompleteness
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Degeneration Graph, Theorem 4, and Non-Rigidity of $\mathfrak{H}_{13}^{\lambda;\mu}$

This module brings together the variety definition (`Variety`), the Figure 1 primary degeneration
digraph and soundness (`PrimaryGraph`), and completeness (`GraphCompleteness`) to state and prove
Theorem 4 (`theorem2_degeneration_graph` and `theorem2_variety_degeneration_iff`) on
`noncommHeisenbergVariety ℂ 5`, and establishes the non-rigidity note `not_isRigidIn_h13` for
the two-parameter family $\mathfrak{H}_{13}^{\lambda;\mu}$ from Ivan Kaygorodov and Yury Volkov,
*Degenerations of noncommutative Heisenberg algebras*, Communications in Algebra (2023)
(`arXiv:2406.07557v1`). Every theorem is proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2406_07557.theorem2_degeneration_graph`,
  `Papers.arxiv_2406_07557.theorem2_variety_degeneration_iff`: full iff characterization of
  Zariski degenerations via Figure 1 digraph reachability on canonical models
  `Option Heisenberg5Model` and arbitrary algebras in `noncommHeisenbergVariety ℂ 5` (Theorem 4).
* `Papers.arxiv_2406_07557.not_isRigidIn_h13`: formal proof that no single algebra
  $\mathfrak{H}_{13}^{\lambda;\mu}$ is rigid (has a Zariski-open orbit) in
  `noncommHeisenbergVariety ℂ 5`.

## Source correspondence

* `main.tex`, lines 486–990 (Theorem 4 and Figure 1).
-/

@[expose] public section

namespace Papers.arxiv_2406_07557

open AlgebraVariety
open scoped Matrix

/-! ### Theorem 4: Full Degeneration Graph Equivalence -/

section Theorem2

/-- **Theorem 4** (`arXiv:2406.07557v1`, lines 486–990): For canonical models
`u, v : Option Heisenberg5Model`, `modelStruct u` Zariski-degenerates to `modelStruct v` if and
only if `v` is reachable from `u` in the Figure 1 primary degeneration digraph `PrimaryDegEdge`. -/
theorem theorem2_degeneration_graph {u v : Option Heisenberg5Model} (hu : modelIsCanonical u)
    (hv : modelIsCanonical v) :
    DegeneratesTo (modelStruct u) (modelStruct v) ↔ GraphReachable u v :=
  ⟨graphReachable_of_degeneratesTo hu hv, degeneratesTo_of_graphReachable⟩

private lemma exists_canonical_model_isomorphic {A : AlgStruct ℂ 5}
    (hA : A ∈ noncommHeisenbergVariety ℂ 5) :
    ∃ u : Option Heisenberg5Model, modelIsCanonical u ∧ Isomorphic A (modelStruct u) := by
  by_cases h0 : A = 0
  · subst h0; exact ⟨none, trivial, Isomorphic.refl 0⟩
  · obtain ⟨m, ⟨hm, hiso, _⟩, _⟩ := theorem1_classification A hA h0
    exact ⟨.some m, hm, hiso⟩

/-- **Theorem 4 (Variety Form)**: Arbitrary five-dimensional complex noncommutative Heisenberg
algebras `A, B ∈ noncommHeisenbergVariety ℂ 5` admit canonical models `u, v` such that
`DegeneratesTo A B ↔ GraphReachable u v`. -/
theorem theorem2_variety_degeneration_iff {A B : AlgStruct ℂ 5}
    (hA : A ∈ noncommHeisenbergVariety ℂ 5) (hB : B ∈ noncommHeisenbergVariety ℂ 5) :
    ∃ u v : Option Heisenberg5Model, modelIsCanonical u ∧ modelIsCanonical v ∧
      Isomorphic A (modelStruct u) ∧ Isomorphic B (modelStruct v) ∧
      (DegeneratesTo A B ↔ GraphReachable u v) := by
  obtain ⟨u, hu, hAu⟩ := exists_canonical_model_isomorphic hA
  obtain ⟨v, hv, hBv⟩ := exists_canonical_model_isomorphic hB
  refine ⟨u, v, hu, hv, hAu, hBv, ?_⟩
  rw [degeneratesTo_congr hAu hBv, theorem2_degeneration_graph hu hv]

end Theorem2

/-! ### Figure 1 Non-Rigidity Erratum (`not_isRigidIn_h13`) -/

section NonRigidityErratum

private lemma heisenbergStruct_matH13_add_eq (lam mu t : ℂ) (p : Fin 5 × Fin 5 × Fin 5) :
    heisenbergStructOfMatrix (matH13 (lam + t) mu) p =
      if p = (3, 2, 4) then lam + t else heisenbergStructOfMatrix (matH13 lam mu) p := by
  rcases p with ⟨i, j, k⟩
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i
  · rw [ite_eq_right (by intro h; injection h with h1; exact absurd h1 (by decide))]
    change heisenbergStructOfMatrix (matH13 (lam + t) mu) (Fin.last 4, j, k) =
      heisenbergStructOfMatrix (matH13 lam mu) (Fin.last 4, j, k)
    rw [heisenbergStructOfMatrix_last_left, heisenbergStructOfMatrix_last_left]
  · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · rw [ite_eq_right (by
        intro h; injection h with _ h2; injection h2 with h2'; exact absurd h2' (by decide))]
      change heisenbergStructOfMatrix (matH13 (lam + t) mu) (i'.castSucc, Fin.last 4, k) =
        heisenbergStructOfMatrix (matH13 lam mu) (i'.castSucc, Fin.last 4, k)
      rw [heisenbergStructOfMatrix_last_right, heisenbergStructOfMatrix_last_right]
    · refine Fin.lastCases ?_ (fun k' ↦ ?_) k
      · change heisenbergStructOfMatrix (matH13 (lam + t) mu)
          (i'.castSucc, j'.castSucc, Fin.last 4) = _
        rw [heisenbergStructOfMatrix_castSucc_castSucc_last]
        have h' : (if (i'.castSucc, j'.castSucc, Fin.last 4) = (3, 2, 4) then lam + t
            else heisenbergStructOfMatrix (matH13 lam mu)
              (i'.castSucc, j'.castSucc, Fin.last 4)) =
            if i' = 3 ∧ j' = 2 then lam + t else matH13 lam mu i' j' := by
          rw [heisenbergStructOfMatrix_castSucc_castSucc_last]
          fin_cases i' <;> fin_cases j' <;> simp
        rw [h']
        fin_cases i' <;> fin_cases j' <;> simp [matH13_apply]
      · have hne : (i'.castSucc, j'.castSucc, k'.castSucc) ≠ (3, 2, 4) :=
          fun h ↦ Fin.castSucc_ne_last k' (congrArg (fun x ↦ x.2.2) h)
        simp [heisenbergStructOfMatrix_of_ne_last _ _ _ (Fin.castSucc_ne_last k'), hne]

/-- Source erratum (`main.tex:519`, `arXiv:2406.07557v1`): no individual algebra
$\mathfrak{H}_{13}^{\lambda;\mu}$ is rigid (has a Zariski-open orbit) in
`noncommHeisenbergVariety ℂ 5`. -/
theorem not_isRigidIn_h13 (lam mu : ℂ) :
    ¬ IsRigidIn (noncommHeisenbergVariety ℂ 5) (heisenbergStructOfMatrix (matH13 lam mu)) := by
  let V := noncommHeisenbergVariety ℂ 5
  let c (t : ℂ) := heisenbergStructOfMatrix (matH13 (lam + t) mu)
  have hc0 : c 0 = heisenbergStructOfMatrix (matH13 lam mu) := by simp [c]
  rw [← hc0]
  rintro ⟨_, U, hU, hVU⟩
  let _ : TopologicalSpace (AlgStruct ℂ 5) := zariskiTopology ℂ 5
  have hUc : IsZariskiClosed Uᶜ :=
    isClosed_zariskiTopology_iff.mp (@IsOpen.isClosed_compl _ (zariskiTopology ℂ 5) U hU)
  have hWcl : IsZariskiClosed (V ∩ Uᶜ) := by
    rw [← Set.sInter_pair]
    exact isZariskiClosed_sInter fun T hT ↦ by
      rcases hT with rfl | rfl
      · exact isZariskiClosed_noncommHeisenbergVariety ℂ 5
      · exact hUc
  obtain ⟨I, hI⟩ := isZariskiClosed_iff_exists_ideal.mp hWcl
  let S : Finset ℂ := {0, mu - lam, lam⁻¹ - lam, mu⁻¹ - lam}
  have hcW : ∀ t : ℂ, t ∉ S → c t ∈ MvPolynomial.zeroLocus ℂ I := by
    intro t ht
    rw [hI]
    refine ⟨heisenbergStructOfMatrix_mem_noncommHeisenbergVariety _, fun htU ↦ ?_⟩
    have hmem : c t ∈ orbit (c 0) :=
      hVU ▸ ⟨heisenbergStructOfMatrix_mem_noncommHeisenbergVariety _, htU⟩
    have hiso : Isomorphic (c 0) (c t) := hmem
    obtain ⟨P, hP⟩ := (isomorphic_heisenbergStructOfMatrix_iff _ _).mp hiso
    have hpoly := matrixPencilPoly_congr P.val (matH13 (lam + 0) mu)
    rw [hP] at hpoly
    simp only [add_zero, matrixPencilPoly_matH13] at hpoly
    have hev := congrArg (Polynomial.eval (lam + t)) hpoly
    have hdet : P.val.det ^ 2 ≠ 0 :=
      pow_ne_zero 2 ((Matrix.isUnit_iff_isUnit_det P.val).mp P.isUnit).ne_zero
    simp only [Polynomial.eval_mul, Polynomial.eval_C, eval_pencilQuadFactor, sub_self, mul_zero,
      zero_mul] at hev
    rcases mul_eq_zero.mp hev.symm with h0 | hfac
    · exact absurd h0 hdet
    · simp only [mul_eq_zero] at hfac
      have htS : t ∈ S := by
        simp only [S, Finset.mem_insert, Finset.mem_singleton]
        rcases hfac with (h1 | h2) | (h3 | h4)
        · exact Or.inr (Or.inr (Or.inl (eq_sub_of_add_eq' (eq_inv_of_mul_eq_one_right
            (sub_eq_zero.mp h1).symm))))
        · exact Or.inl (by linear_combination -h2)
        · exact Or.inr (Or.inr (Or.inr (eq_sub_of_add_eq' (eq_inv_of_mul_eq_one_right
            (sub_eq_zero.mp h3).symm))))
        · exact Or.inr (Or.inl (by linear_combination -h4))
      exact ht htS
  let P : (Fin 5 × Fin 5 × Fin 5) → Polynomial ℂ :=
    fun p ↦ if p = (3, 2, 4) then Polynomial.C lam + Polynomial.X else Polynomial.C (c 0 p)
  have hcP (t : ℂ) (p : Fin 5 × Fin 5 × Fin 5) : (P p).eval t = c t p := by
    dsimp only [P, c]
    rw [heisenbergStruct_matH13_add_eq lam mu t p]
    by_cases hp : p = (3, 2, 4) <;> simp [hp]
  have hc0_mem : c 0 ∈ MvPolynomial.zeroLocus ℂ I := by
    rw [MvPolynomial.mem_zeroLocus_iff]
    intro f hf
    let Q : Polynomial ℂ := MvPolynomial.aeval P f
    have hQ (t : ℂ) : Q.eval t = MvPolynomial.aeval (fun p ↦ (P p).eval t) f := by
      have hcomp := congrArg (· f) (MvPolynomial.comp_aeval (R := ℂ) P (Polynomial.aeval t))
      simpa [Q, Polynomial.coe_aeval_eq_eval] using hcomp
    have hQ0 : Q = 0 := by
      refine Polynomial.eq_zero_of_infinite_isRoot Q
        (S.finite_toSet.infinite_compl.mono fun t ht ↦ ?_)
      rw [Set.mem_ofPred_eq, Polynomial.IsRoot, hQ,
        show (fun p ↦ (P p).eval t) = c t from funext (hcP t)]
      exact (MvPolynomial.mem_zeroLocus_iff.mp (hcW t ht)) f hf
    have h0 := hQ 0
    rw [hQ0, Polynomial.eval_zero, show (fun p ↦ (P p).eval 0) = c 0 from funext (hcP 0)] at h0
    exact h0.symm
  rw [hI] at hc0_mem
  exact hc0_mem.2 (hVU.symm ▸ self_mem_orbit (c 0)).2

end NonRigidityErratum

end Papers.arxiv_2406_07557
