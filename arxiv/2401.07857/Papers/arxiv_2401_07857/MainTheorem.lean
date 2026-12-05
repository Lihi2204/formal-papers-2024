module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Borobia, Roberto Canogar, "A
   simplification of the C-realizability criterion for the Nonnegative Inverse Eigenvalue
   Problem for integers", arXiv:2401.07857 (v1), https://arxiv.org/abs/2401.07857v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_07857.StateRealizability
public import Papers.arxiv_2401_07857.MoveElimination
public import Papers.arxiv_2401_07857.RationalScaling

/-!
# Equivalence of Six-Rule and Three-Rule `C`-Realizability over `ℤ` and `ℚ`

Headline multiset equivalence of Borobia and Canogar (`arXiv:2401.07857v1`):
1. Equivalence of $C_{\mathbb{Z},6}$-realizability and $C_{\mathbb{Z},3}$-realizability for integer
   multisets (`isCZ6Realizable_iff_isCZ3Realizable`,
   `isCZ6Realizable_ofFn_iff_isCZ3Realizable_ofFn`, `isCS6Realizable_int_iff_isCS3Realizable`,
   `isCRealizable_int_iff_isCZ3Realizable`, and `isCRealizable_int_iff_isCS3Realizable`), proved by
   combining the multiset-to-state permutation correspondences (`StateRealizability`) with the
   elimination of state moves of types 4, 5, and 6 (`MoveElimination`) under standard Lean axioms.
2. Unconditional extension of the six-rule vs. three-rule equivalence to rational multisets
   (`isCS6Realizable_rat_iff_isCS3Realizable` and `isCRealizable_rat_iff_isCS3Realizable`),
   combining common-denominator clearing of $C_{\mathbb{Q},6}$-derivations, integer three-rule
   reduction, and positive integer rescaling back to `ℚ`.
3. Equivalence of `Matrix.CompensationIntegerDescentConjecture` with integer $C_{\mathbb{Z},3}$
   homogeneous descent and the rational entry-denominator-LCM criterion (`RationalScaling`),
   together with conditional specializations under `Matrix.CompensationIntegerDescentConjecture`.

## Main declarations

* `Papers.arxiv_2401_07857.isCZ6Realizable_iff_isCZ3Realizable`,
  `Papers.arxiv_2401_07857.isCZ6Realizable_ofFn_iff_isCZ3Realizable_ofFn`,
  `Papers.arxiv_2401_07857.isCS6Realizable_int_iff_isCS3Realizable`,
  `Papers.arxiv_2401_07857.isCRealizable_int_iff_isCZ3Realizable`,
  `Papers.arxiv_2401_07857.isCRealizable_int_iff_isCS3Realizable`
* `Papers.arxiv_2401_07857.isCS6Realizable_rat_iff_isCS3Realizable`,
  `Papers.arxiv_2401_07857.isCRealizable_rat_iff_isCS3Realizable`
* `Papers.arxiv_2401_07857.compensationIntegerDescentConjecture_iff_cz3_int_descent`,
  `Papers.arxiv_2401_07857.compensationIntegerDescentConjecture_iff_rat_lcm`,
  `Papers.arxiv_2401_07857.compensationIntegerDescentConjecture_iff_ratDen_lcm`,
  `Papers.arxiv_2401_07857.isCS3Realizable_rat_iff_isCZ3Realizable_lcm_of_conjecture`,
  `Papers.arxiv_2401_07857.isCS3Realizable_rat_iff_isCZ3Realizable_ratDen_lcm_of_conjecture`

## Source correspondence

* Section 7 (`main.tex:1118-1699`, ):
  `isCZ6Realizable_iff_isCZ3Realizable`, `isCZ6Realizable_ofFn_iff_isCZ3Realizable_ofFn`,
  `isCS6Realizable_int_iff_isCS3Realizable`, `isCRealizable_int_iff_isCZ3Realizable`,
  `isCRealizable_int_iff_isCS3Realizable`.
* Subsection 8.1 (`main.tex:1720-1755`, ,
  ):
  `isCS6Realizable_rat_iff_isCS3Realizable`, `isCRealizable_rat_iff_isCS3Realizable`,
  `compensationIntegerDescentConjecture_iff_cz3_int_descent`,
  `compensationIntegerDescentConjecture_iff_rat_lcm`,
  `compensationIntegerDescentConjecture_iff_ratDen_lcm`,
  `isCS3Realizable_rat_iff_isCZ3Realizable_lcm_of_conjecture`,
  `isCS3Realizable_rat_iff_isCZ3Realizable_ratDen_lcm_of_conjecture`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_07857

/-! ### 1. Equivalence of $C_{\mathbb{Z},6}$- and $C_{\mathbb{Z},3}$-Realizability -/

/-- A multiset of integers is $C_{\mathbb{Z},6}$-realizable if and only if it is
$C_{\mathbb{Z},3}$-realizable. -/
theorem isCZ6Realizable_iff_isCZ3Realizable (Λ : Multiset ℤ) :
    IsCZ6Realizable Λ ↔ IsCZ3Realizable Λ := by
  rw [isCZ6Realizable_iff_exists_list, isCZ3Realizable_iff_exists_list]
  exact exists_congr fun l ↦ and_congr_right fun _ ↦
    isCStarZ6RealizableList_iff_isCStarZ3RealizableList l

/-- Tuple-indexed form of the integer $C_{\mathbb{Z},6} \iff C_{\mathbb{Z},3}$ equivalence via
permutation reductions to $C^*_{\mathbb{Z},6}$ and $C^*_{\mathbb{Z},3}$. -/
theorem isCZ6Realizable_ofFn_iff_isCZ3Realizable_ofFn {n : ℕ} (v : Fin n → ℤ) :
    IsCZ6Realizable (List.ofFn v : Multiset ℤ) ↔
      IsCZ3Realizable (List.ofFn v : Multiset ℤ) := by
  rw [isCZ6Realizable_ofFn_iff_exists_perm, isCZ3Realizable_ofFn_iff_exists_perm]
  exact exists_congr fun σ ↦ isCStarZ6Realizable_iff_isCStarZ3Realizable (v ∘ σ)

/-- Over `ℤ`, general-shift six-rule realizability `IsCS6Realizable` is equivalent to three-rule
realizability `IsCS3Realizable`. -/
theorem isCS6Realizable_int_iff_isCS3Realizable (Λ : Multiset ℤ) :
    IsCS6Realizable Λ ↔ IsCS3Realizable Λ := by
  rw [isCS6Realizable_int_iff_isCZ6Realizable, isCS3Realizable_int_iff_isCZ3Realizable,
    isCZ6Realizable_iff_isCZ3Realizable]

/-- Over `ℤ`, Borobia--Moro--Soto `C`-realizability `Matrix.IsCRealizable` is equivalent to unit
three-rule realizability `IsCZ3Realizable`. -/
theorem isCRealizable_int_iff_isCZ3Realizable (Λ : Multiset ℤ) :
    Matrix.IsCRealizable Λ ↔ IsCZ3Realizable Λ := by
  rw [isCRealizable_iff_isCS6Realizable, isCS6Realizable_int_iff_isCZ6Realizable,
    isCZ6Realizable_iff_isCZ3Realizable]

/-- Over `ℤ`, Borobia--Moro--Soto `C`-realizability `Matrix.IsCRealizable` is equivalent to
three-rule realizability `IsCS3Realizable`. -/
theorem isCRealizable_int_iff_isCS3Realizable (Λ : Multiset ℤ) :
    Matrix.IsCRealizable Λ ↔ IsCS3Realizable Λ := by
  rw [isCRealizable_int_iff_isCZ3Realizable, isCS3Realizable_int_iff_isCZ3Realizable]

/-! ### 2. Unconditional Rational Equivalence ($C_{\mathbb{Q},6} \iff C_{\mathbb{Q},3}$) -/

/-- Every multiset of rational numbers is $C_{\mathbb{Q},6}$-realizable if and only if it is
$C_{\mathbb{Q},3}$-realizable. -/
theorem isCS6Realizable_rat_iff_isCS3Realizable (Λ : Multiset ℚ) :
    IsCS6Realizable Λ ↔ IsCS3Realizable Λ := by
  refine ⟨fun h6 ↦ ?_, IsCS3Realizable.isCS6Realizable⟩
  obtain ⟨q, Λ', hq, hmap, hCZ6⟩ := h6.exists_pos_mul_isCZ6Realizable
  have hCZ3 : IsCZ3Realizable Λ' := (isCZ6Realizable_iff_isCZ3Realizable Λ').mp hCZ6
  have hdiv : IsCS3Realizable (Λ'.map fun z : ℤ ↦ (z : ℚ) / (q : ℚ)) := hCZ3.div_int_pos hq
  have hq_ne : (q : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hq.ne'
  have heq : (Λ'.map fun z : ℤ ↦ (z : ℚ) / (q : ℚ)) = Λ := by
    calc
      (Λ'.map fun z : ℤ ↦ (z : ℚ) / (q : ℚ))
        = (Λ'.map ((↑) : ℤ → ℚ)).map (fun y : ℚ ↦ y / (q : ℚ)) := by
            rw [Multiset.map_map]; rfl
      _ = (Λ.map ((q : ℚ) * ·)).map (fun y : ℚ ↦ y / (q : ℚ)) := by rw [hmap]
      _ = Λ := by
            rw [Multiset.map_map]
            refine (Multiset.map_congr rfl fun x _ ↦ ?_).trans (Multiset.map_id' Λ)
            exact mul_div_cancel_left₀ x hq_ne
  rwa [heq] at hdiv

/-- Over `ℚ`, Borobia--Moro--Soto `C`-realizability `Matrix.IsCRealizable` is equivalent to
three-rule realizability `IsCS3Realizable`. -/
theorem isCRealizable_rat_iff_isCS3Realizable (Λ : Multiset ℚ) :
    Matrix.IsCRealizable Λ ↔ IsCS3Realizable Λ := by
  rw [isCRealizable_iff_isCS6Realizable, isCS6Realizable_rat_iff_isCS3Realizable]

/-! ### 3. Integer Homogeneous Descent Conjecture and Rational Denominator-LCM Characterizations -/

/-- `Matrix.CompensationIntegerDescentConjecture` is equivalent to positive-integer homogeneous
descent for `IsCZ3Realizable`. -/
theorem compensationIntegerDescentConjecture_iff_cz3_int_descent :
    Matrix.CompensationIntegerDescentConjecture ↔
      ∀ ⦃m : ℤ⦄, 0 < m → ∀ ⦃Λ : Multiset ℤ⦄, IsCZ3Realizable (Λ.map (m * ·)) →
        IsCZ3Realizable Λ := by
  rw [compensationIntegerDescentConjecture_iff_cz6_int_descent]
  simp_rw [isCZ6Realizable_iff_isCZ3Realizable]

/-- `Matrix.CompensationIntegerDescentConjecture` is equivalent to the rational
entry-denominator-LCM characterization of `IsCS3Realizable` in tuple form. -/
theorem compensationIntegerDescentConjecture_iff_rat_lcm :
    Matrix.CompensationIntegerDescentConjecture ↔
      ∀ (n : ℕ) (lam α : Fin n → ℤ), (∀ i, α i ≠ 0) →
        let p : ℤ := posIntListLcm (List.ofFn α)
        IsCS3Realizable (List.ofFn (fun i ↦ (lam i : ℚ) / (α i : ℚ)) : Multiset ℚ) ↔
          IsCZ3Realizable (List.ofFn (fun i ↦ lam i * (p / α i)) : Multiset ℤ) :=
  compensationIntegerDescentConjecture_iff_cz3_int_descent.trans
    cz3_int_descent_iff_rat_lcm_conjecture

/-- `Matrix.CompensationIntegerDescentConjecture` is equivalent to the reduced-denominator-LCM
characterization of `IsCS3Realizable` on `Multiset ℚ`. -/
theorem compensationIntegerDescentConjecture_iff_ratDen_lcm :
    Matrix.CompensationIntegerDescentConjecture ↔
      ∀ Λ : Multiset ℚ,
        let p : ℕ := (Λ.map Rat.den).foldr Nat.lcm 1
        IsCS3Realizable Λ ↔ IsCZ3Realizable (Λ.map fun x : ℚ ↦ ((p : ℚ) * x).num) :=
  compensationIntegerDescentConjecture_iff_cz3_int_descent.trans
    cz3_int_descent_iff_ratDen_lcm_conjecture

/-- Conditional rational entry-denominator-LCM characterization of $C_{\mathbb{Q},3}$-realizability
under `Matrix.CompensationIntegerDescentConjecture`. -/
theorem isCS3Realizable_rat_iff_isCZ3Realizable_lcm_of_conjecture
    (hConj : Matrix.CompensationIntegerDescentConjecture)
    {n : ℕ} (lam α : Fin n → ℤ) (hα : ∀ i, α i ≠ 0) :
    let p : ℤ := posIntListLcm (List.ofFn α)
    IsCS3Realizable (List.ofFn (fun i ↦ (lam i : ℚ) / (α i : ℚ)) : Multiset ℚ) ↔
      IsCZ3Realizable (List.ofFn (fun i ↦ lam i * (p / α i)) : Multiset ℤ) :=
  compensationIntegerDescentConjecture_iff_rat_lcm.mp hConj n lam α hα

/-- Conditional reduced-denominator-LCM characterization of $C_{\mathbb{Q},3}$-realizability on
`Multiset ℚ` under `Matrix.CompensationIntegerDescentConjecture`. -/
theorem isCS3Realizable_rat_iff_isCZ3Realizable_ratDen_lcm_of_conjecture
    (hConj : Matrix.CompensationIntegerDescentConjecture) (Λ : Multiset ℚ) :
    let p : ℕ := (Λ.map Rat.den).foldr Nat.lcm 1
    IsCS3Realizable Λ ↔ IsCZ3Realizable (Λ.map fun x : ℚ ↦ ((p : ℚ) * x).num) :=
  compensationIntegerDescentConjecture_iff_ratDen_lcm.mp hConj Λ

end Papers.arxiv_2401_07857
