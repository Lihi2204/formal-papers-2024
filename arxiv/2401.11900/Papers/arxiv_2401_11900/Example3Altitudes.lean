module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zoltán Kovács, Tomás Recio, M. Pilar Vélez,
   "Showing Proofs, Assessing Difficulty with GeoGebra Discovery", arXiv:2401.11900,
   https://arxiv.org/abs/2401.11900, DOI: https://doi.org/10.4204/EPTCS.398.8. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_11900.Example1Midpoint
public import Papers.arxiv_2401_11900.Example2Medians

/-!
# Example 3: Concurrence of the Three Altitudes of a Triangle and Comparative Hierarchy

This module formalizes Section 3.3 (Example 3, `main.tex:233-303`) and the altitude theorem of
Figures 1–2 (`main.tex:114-131`) from Zoltán Kovács, Tomás Recio, and M. Pilar Vélez,
*Showing Proofs, Assessing Difficulty with GeoGebra Discovery* (`arXiv:2401.11900`):

* **Direct perpendicularity formulation** (`main.tex:237-261`, `284-300`): both generally and when
  specialized to `A = (0, 0), B = (0, 1)`, the thesis is literally `Height_B - Height_A`, giving
  exact direct complexity `0` and refutation complexity `1`.
* **Substitution identity** (`main.tex:263-272`): algebraic equivalence between the Figure 1
  translation-vector height equation and the direct dot-product equation.
* **Figure 1 8-generator formulation** (`main.tex:274-282, 302`): exact direct complexity `1`
  (rising by `1` relative to the direct formulation) and exact refutation complexity `2`.
* **Figure 2 specialized `A = (0, 0), B = (0, 1)` formulation** (`main.tex:122-130, 302`): direct
  ideal-membership complexity remains `1`, while the reductio-ad-absurdum (Rabinowitsch) refutation
  complexity shown in Figure 2 is exactly `2`.
* **Comparative Complexity Hierarchy**: strict ordering across Examples 1, 2, and 3
  (`⊥ < 0 < 1 < 2`).

## Main definitions

* `Papers.arxiv_2401_11900.example3DirectHyp`,
  `Papers.arxiv_2401_11900.example3DirectThesis`: direct 2-hypothesis altitude system.
* `Papers.arxiv_2401_11900.example3DirectSpecHyp`,
  `Papers.arxiv_2401_11900.example3DirectSpecThesis`: specialized `A = (0, 0), B = (0, 1)`
  direct system.
* `Papers.arxiv_2401_11900.example3Fig1Hyp`,
  `Papers.arxiv_2401_11900.example3Fig1Thesis`: Figure 1 8-generator translation-vector system.
* `Papers.arxiv_2401_11900.example3Fig1SpecHyp`,
  `Papers.arxiv_2401_11900.example3Fig1SpecThesis`: Figure 2 specialized 8-generator system.

## Main results

* `Papers.arxiv_2401_11900.example3Direct_directComplexity_eq_zero`,
  `Papers.arxiv_2401_11900.example3DirectSpec_directComplexity_eq_zero`: complexity `0` for
  direct altitude encodings (`main.tex:300`).
* `Papers.arxiv_2401_11900.example3Fig1_heightA_substitution_identity`: exact verification of
  `main.tex:268-271`.
* `Papers.arxiv_2401_11900.example3Fig1_directComplexity_eq_one`,
  `Papers.arxiv_2401_11900.example3Fig1_refutationComplexity_eq_two`: complexity rise to `1`
  (direct) and `2` (refutation) for Figure 1 (`main.tex:302`).
* `Papers.arxiv_2401_11900.example3Fig1Spec_directComplexity_eq_one`,
  `Papers.arxiv_2401_11900.example3Fig1Spec_refutationComplexity_eq_two`: exact direct (`1`) and
  Figure 2 refutation (`2`) complexities (`main.tex:123, 302`).
* `Papers.arxiv_2401_11900.examples_complexity_hierarchy`: strict hierarchy across Examples 1–3.
-/

public section

namespace Papers.arxiv_2401_11900

section DirectAltitudes

/-- Direct perpendicularity hypotheses for Example 3 (`main.tex:248-255`) in the 8 variables
`(v13, v14, v15, v16, v17, v18, v19, v20) = (X 0, …, X 7)` representing `A, B, C, P`:
`H₀` is the height from `A` perpendicular to `BC`, and `H₁` is the height from `B` perpendicular
to `AC`. -/
noncomputable def example3DirectHyp (k : Type*) [CommRing k] : Fin 2 → MvPolynomial (Fin 8) k :=
  ![(MvPolynomial.X 6 - MvPolynomial.X 0) * (MvPolynomial.X 4 - MvPolynomial.X 2) +
      (MvPolynomial.X 7 - MvPolynomial.X 1) * (MvPolynomial.X 5 - MvPolynomial.X 3),
    (MvPolynomial.X 6 - MvPolynomial.X 2) * (MvPolynomial.X 4 - MvPolynomial.X 0) +
      (MvPolynomial.X 7 - MvPolynomial.X 3) * (MvPolynomial.X 5 - MvPolynomial.X 1)]

/-- Direct altitude thesis (`main.tex:259`): `PC ⊥ AB`. -/
noncomputable def example3DirectThesis (k : Type*) [CommRing k] : MvPolynomial (Fin 8) k :=
  (MvPolynomial.X 6 - MvPolynomial.X 4) * (MvPolynomial.X 2 - MvPolynomial.X 0) +
    (MvPolynomial.X 7 - MvPolynomial.X 5) * (MvPolynomial.X 3 - MvPolynomial.X 1)

/-- In the direct formulation (`main.tex:284`), the thesis is literally the difference of the height
from `B` minus the height from `A`. -/
theorem example3Direct_thesis_eq_sub (k : Type*) [CommRing k] :
    example3DirectThesis k = example3DirectHyp k 1 - example3DirectHyp k 0 := by
  unfold example3DirectThesis example3DirectHyp
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- Geometric altitude concurrence: whenever `P` lies on the altitudes from `A` and `B`,
`PC ⊥ AB`. -/
theorem example3Direct_altitudes_concurrent (k : Type*) [CommRing k] :
    VanishesOnZeroLocus (example3DirectHyp k) (example3DirectThesis k) := by
  refine isFormallyTrue_imp_vanishesOnZeroLocus ?_
  rw [isFormallyTrue_iff_exists_syzygy]
  refine ⟨![-1, 1], (isSyzygy_cons_one_neg_iff _ _ _).mpr ?_⟩
  rw [Fin.sum_univ_two, example3Direct_thesis_eq_sub]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- Exact direct complexity of the direct altitude formulation (`main.tex:300`):
`directComplexity = 0` over any nontrivial commutative ring `k`. -/
theorem example3Direct_directComplexity_eq_zero (k : Type*) [CommRing k] [Nontrivial k] :
    directComplexity (example3DirectHyp k) (example3DirectThesis k) =
      (((0 : ℕ) : WithBot ℕ) : WithTop (WithBot ℕ)) := by
  have hTne : example3DirectThesis k ≠ 0 := by
    intro h0
    let x : Fin 8 → k := ![0, 0, 1, 0, 0, 0, 1, 0]
    have hev := congrArg (MvPolynomial.eval x) h0
    simp [example3DirectThesis, x] at hev
  rw [directComplexity_eq_coe_iff]
  refine ⟨hTne, ?_, fun d hd ↦ absurd hd (Nat.not_lt_zero d)⟩
  rw [hasDirectSyzygyOfDegree_iff]
  refine ⟨![-1, 1], ?_, ?_⟩
  · rw [Fin.sum_univ_two, example3Direct_thesis_eq_sub]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  · rw [syzygyDegree_le_coe_iff]
    intro i
    fin_cases i <;> simp

/-- Exact refutation complexity of the direct altitude formulation over any integral domain `k`:
`refutationComplexity = 1`. -/
theorem example3Direct_refutationComplexity_eq_one (k : Type*) [CommRing k] [IsDomain k] :
    refutationComplexity (example3DirectHyp k) (example3DirectThesis k) =
      (((1 : ℕ) : WithBot ℕ) : WithTop (WithBot ℕ)) := by
  have hdir := (directComplexity_eq_coe_iff _ _ 0).mp (example3Direct_directComplexity_eq_zero k)
  rcases hdir with ⟨hTne, h0, _⟩
  rw [refutationComplexity_eq_coe_iff]
  refine ⟨hasRefutationSyzygyOfDegree_add_one_of_direct h0, fun d hd ↦ ?_⟩
  have hd0 : d = 0 := Nat.lt_one_iff.mp hd
  subst hd0
  -- Non-degenerate witness: `A = (0, 0)`, `B = (0, 1)`, `C = (2, 2)`, orthocenter `P = (-1, 2)`.
  refine not_hasRefutationSyzygyOfDegree_zero hTne ⟨![0, 0, 0, 1, 2, 2, -1, 2], fun i ↦ ?_⟩
  fin_cases i <;> simp [example3DirectHyp] <;> ring

/-- Specialized `A = (0, 0), B = (0, 1)` direct altitude hypotheses (`main.tex:288, 292`) in the 4
variables `(v17, v18, v19, v20) = (X 0, X 1, X 2, X 3)`. -/
noncomputable def example3DirectSpecHyp (k : Type*) [CommRing k] :
    Fin 2 → MvPolynomial (Fin 4) k :=
  ![MvPolynomial.X 2 * MvPolynomial.X 0 + MvPolynomial.X 3 * (MvPolynomial.X 1 - 1),
    MvPolynomial.X 2 * MvPolynomial.X 0 + (MvPolynomial.X 3 - 1) * MvPolynomial.X 1]

/-- Specialized `A = (0, 0), B = (0, 1)` direct altitude thesis (`main.tex:296`): `v20 - v18`. -/
noncomputable def example3DirectSpecThesis (k : Type*) [CommRing k] : MvPolynomial (Fin 4) k :=
  MvPolynomial.X 3 - MvPolynomial.X 1

/-- In the specialized direct formulation (`main.tex:284-298`), `Thesis = Height_B - Height_A`. -/
theorem example3DirectSpec_thesis_eq_sub (k : Type*) [CommRing k] :
    example3DirectSpecThesis k = example3DirectSpecHyp k 1 - example3DirectSpecHyp k 0 := by
  unfold example3DirectSpecThesis example3DirectSpecHyp
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- Exact direct complexity of the specialized direct altitude system (`main.tex:300`):
`directComplexity = 0`. -/
theorem example3DirectSpec_directComplexity_eq_zero (k : Type*) [CommRing k] [Nontrivial k] :
    directComplexity (example3DirectSpecHyp k) (example3DirectSpecThesis k) =
      (((0 : ℕ) : WithBot ℕ) : WithTop (WithBot ℕ)) := by
  have hTne : example3DirectSpecThesis k ≠ 0 := by
    intro h0
    let x : Fin 4 → k := ![0, 0, 0, 1]
    have hev := congrArg (MvPolynomial.eval x) h0
    simp [example3DirectSpecThesis, x] at hev
  rw [directComplexity_eq_coe_iff]
  refine ⟨hTne, ?_, fun d hd ↦ absurd hd (Nat.not_lt_zero d)⟩
  rw [hasDirectSyzygyOfDegree_iff]
  refine ⟨![-1, 1], ?_, ?_⟩
  · rw [Fin.sum_univ_two, example3DirectSpec_thesis_eq_sub]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  · rw [syzygyDegree_le_coe_iff]
    intro i
    fin_cases i <;> simp

/-- Exact refutation complexity of the specialized direct altitude system over any domain `k`:
`refutationComplexity = 1`. -/
theorem example3DirectSpec_refutationComplexity_eq_one (k : Type*) [CommRing k] [IsDomain k] :
    refutationComplexity (example3DirectSpecHyp k) (example3DirectSpecThesis k) =
      (((1 : ℕ) : WithBot ℕ) : WithTop (WithBot ℕ)) := by
  have hdir :=
    (directComplexity_eq_coe_iff _ _ 0).mp (example3DirectSpec_directComplexity_eq_zero k)
  rcases hdir with ⟨hTne, h0, _⟩
  rw [refutationComplexity_eq_coe_iff]
  refine ⟨hasRefutationSyzygyOfDegree_add_one_of_direct h0, fun d hd ↦ ?_⟩
  have hd0 : d = 0 := Nat.lt_one_iff.mp hd
  subst hd0
  refine not_hasRefutationSyzygyOfDegree_zero hTne ⟨![2, 2, -1, 2], fun i ↦ ?_⟩
  fin_cases i <;> simp [example3DirectSpecHyp] <;> ring

end DirectAltitudes

section Figure1AndFigure2Altitudes

/-- The 8-generator Figure 1 altitude hypothesis ideal (`main.tex:278-282`) in the 14 variables
`(v13, …, v26) = (X 0, …, X 13)`:
`g₀..g₅` encode the translated perpendicular direction points for the three altitudes, and
`g₆, g₇` place the intersection point `(v25, v26)` on the altitudes from `A` and `B`. -/
noncomputable def example3Fig1Hyp (k : Type*) [CommRing k] : Fin 8 → MvPolynomial (Fin 14) k :=
  let v13 : MvPolynomial (Fin 14) k := MvPolynomial.X 0
  let v14 : MvPolynomial (Fin 14) k := MvPolynomial.X 1
  let v15 : MvPolynomial (Fin 14) k := MvPolynomial.X 2
  let v16 : MvPolynomial (Fin 14) k := MvPolynomial.X 3
  let v17 : MvPolynomial (Fin 14) k := MvPolynomial.X 4
  let v18 : MvPolynomial (Fin 14) k := MvPolynomial.X 5
  let v19 : MvPolynomial (Fin 14) k := MvPolynomial.X 6
  let v20 : MvPolynomial (Fin 14) k := MvPolynomial.X 7
  let v21 : MvPolynomial (Fin 14) k := MvPolynomial.X 8
  let v22 : MvPolynomial (Fin 14) k := MvPolynomial.X 9
  let v23 : MvPolynomial (Fin 14) k := MvPolynomial.X 10
  let v24 : MvPolynomial (Fin 14) k := MvPolynomial.X 11
  let v25 : MvPolynomial (Fin 14) k := MvPolynomial.X 12
  let v26 : MvPolynomial (Fin 14) k := MvPolynomial.X 13
  ![-v20 + v17 - v15 + v14,
    -v19 - v18 + v16 + v13,
    -v22 - v17 + v16 + v13,
    -v21 + v18 + v15 - v14,
    -v24 + v18 + v15 - v13,
    -v23 + v17 - v16 + v14,
    v25 * v20 - v26 * v19 - v25 * v14 + v19 * v14 + v26 * v13 - v20 * v13,
    v25 * v22 - v26 * v21 - v25 * v16 + v21 * v16 + v26 * v15 - v22 * v15]

/-- The Figure 1 altitude thesis (`main.tex:276`):
`v25·v24 - v26·v23 - v25·v18 + v23·v18 + v26·v17 - v24·v17`. -/
noncomputable def example3Fig1Thesis (k : Type*) [CommRing k] : MvPolynomial (Fin 14) k :=
  MvPolynomial.X 12 * MvPolynomial.X 11 - MvPolynomial.X 13 * MvPolynomial.X 10 -
    MvPolynomial.X 12 * MvPolynomial.X 5 + MvPolynomial.X 10 * MvPolynomial.X 5 +
    MvPolynomial.X 13 * MvPolynomial.X 4 - MvPolynomial.X 11 * MvPolynomial.X 4

/-- Exact verification of the height-from-`A` substitution identity (`main.tex:268-271`):
adding `(v25 - v13) g₀ - (v26 - v14) g₁` to Equation (17) `g₆` yields
`(v15 - v17)(v13 - v25) + (v16 - v18)(v14 - v26)`. -/
theorem example3Fig1_heightA_substitution_identity (k : Type*) [CommRing k] :
    example3Fig1Hyp k 6 + (MvPolynomial.X 12 - MvPolynomial.X 0) * example3Fig1Hyp k 0 -
      (MvPolynomial.X 13 - MvPolynomial.X 1) * example3Fig1Hyp k 1 =
      (MvPolynomial.X 2 - MvPolynomial.X 4) * (MvPolynomial.X 0 - MvPolynomial.X 12) +
        (MvPolynomial.X 3 - MvPolynomial.X 5) * (MvPolynomial.X 1 - MvPolynomial.X 13) := by
  unfold example3Fig1Hyp
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Explicit degree-`1` multiplier tuple for `example3Fig1Thesis k` in `example3Fig1Hyp k`. -/
noncomputable def example3Fig1DirectMultipliers (k : Type*) [CommRing k] :
    Fin 8 → MvPolynomial (Fin 14) k :=
  ![-(MvPolynomial.X 12 - MvPolynomial.X 0),
    MvPolynomial.X 13 - MvPolynomial.X 1,
    -(MvPolynomial.X 12 - MvPolynomial.X 2),
    MvPolynomial.X 13 - MvPolynomial.X 3,
    -(MvPolynomial.X 12 - MvPolynomial.X 4),
    MvPolynomial.X 13 - MvPolynomial.X 5,
    -1,
    -1]

/-- Exact degree-`1` syzygy proving `example3Fig1Thesis k ∈ ⟨example3Fig1Hyp k⟩`
(`main.tex:278-282, 302`). -/
theorem example3Fig1_direct_syzygy (k : Type*) [CommRing k] :
    example3Fig1Thesis k =
      ∑ i : Fin 8, example3Fig1DirectMultipliers k i * example3Fig1Hyp k i := by
  rw [Fin.sum_univ_eight]
  unfold example3Fig1Thesis example3Fig1DirectMultipliers example3Fig1Hyp
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma totalDegree_X_le_one {σ k : Type*} [CommRing k] (i : σ) :
    (MvPolynomial.X i : MvPolynomial σ k).totalDegree ≤ 1 :=
  polyDegree_le_coe_iff.mp (polyDegree_X_le i)

private lemma totalDegree_fig1_linear_le_one {σ k : Type*} [CommRing k] (a b c d : σ) :
    (-MvPolynomial.X a + MvPolynomial.X b - MvPolynomial.X c + MvPolynomial.X d :
      MvPolynomial σ k).totalDegree ≤ 1 := by
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (totalDegree_X_le_one d))
  refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ (totalDegree_X_le_one c))
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (totalDegree_X_le_one b))
  rw [MvPolynomial.totalDegree_neg]
  exact totalDegree_X_le_one a

private lemma totalDegree_fig1_linear_sub_add_add_le_one {σ k : Type*} [CommRing k]
    (a b c d : σ) :
    (-MvPolynomial.X a - MvPolynomial.X b + MvPolynomial.X c + MvPolynomial.X d :
      MvPolynomial σ k).totalDegree ≤ 1 := by
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (totalDegree_X_le_one d))
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (totalDegree_X_le_one c))
  refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ (totalDegree_X_le_one b))
  rw [MvPolynomial.totalDegree_neg]
  exact totalDegree_X_le_one a

private lemma totalDegree_fig1_linear_add_add_sub_le_one {σ k : Type*} [CommRing k]
    (a b c d : σ) :
    (-MvPolynomial.X a + MvPolynomial.X b + MvPolynomial.X c - MvPolynomial.X d :
      MvPolynomial σ k).totalDegree ≤ 1 := by
  refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ (totalDegree_X_le_one d))
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (totalDegree_X_le_one c))
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (totalDegree_X_le_one b))
  rw [MvPolynomial.totalDegree_neg]
  exact totalDegree_X_le_one a

private lemma totalDegree_fig1_quad_le_two {σ k : Type*} [CommRing k] (p q x y a b : σ) :
    (MvPolynomial.X p * MvPolynomial.X y - MvPolynomial.X q * MvPolynomial.X x -
      MvPolynomial.X p * MvPolynomial.X b + MvPolynomial.X x * MvPolynomial.X b +
      MvPolynomial.X q * MvPolynomial.X a - MvPolynomial.X y * MvPolynomial.X a :
      MvPolynomial σ k).totalDegree ≤ 2 := by
  have hmul : ∀ u v : σ, (MvPolynomial.X u * MvPolynomial.X v : MvPolynomial σ k).totalDegree ≤ 2 :=
    fun u v ↦ (MvPolynomial.totalDegree_mul _ _).trans
      (Nat.add_le_add (totalDegree_X_le_one u) (totalDegree_X_le_one v))
  refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ (hmul y a))
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (hmul q a))
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (hmul x b))
  refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ (hmul p b))
  exact (MvPolynomial.totalDegree_sub _ _).trans (max_le (hmul p y) (hmul q x))

private lemma example3Fig1_four_point_data (k : Type*) [CommRing k] [Nontrivial k] :
    let p00 : Fin 14 → k := fun _ ↦ 0
    let p10 : Fin 14 → k := fun j ↦ if j = 12 then 1 else 0
    let p01 : Fin 14 → k := fun j ↦ if j = 11 then 1 else 0
    let p11 : Fin 14 → k := fun j ↦ if j = 12 ∨ j = 11 then 1 else 0
    (∀ j, p11 j + p00 j = p10 j + p01 j) ∧
    (∀ i, MvPolynomial.eval p11 (example3Fig1Hyp k i) -
      MvPolynomial.eval p10 (example3Fig1Hyp k i) -
      MvPolynomial.eval p01 (example3Fig1Hyp k i) +
      MvPolynomial.eval p00 (example3Fig1Hyp k i) = 0) ∧
    MvPolynomial.eval p11 (example3Fig1Thesis k) - MvPolynomial.eval p10 (example3Fig1Thesis k) -
      MvPolynomial.eval p01 (example3Fig1Thesis k) +
      MvPolynomial.eval p00 (example3Fig1Thesis k) ≠ 0 := by
  refine ⟨fun j ↦ ?_, fun i ↦ ?_, ?_⟩
  · fin_cases j <;> simp
  · fin_cases i <;> simp [example3Fig1Hyp]
  · simp [example3Fig1Thesis]

/-- Exact direct complexity of the Figure 1 altitude system (`main.tex:302`):
`directComplexity = 1`, rising by `1` relative to the direct formulation (`0`). -/
theorem example3Fig1_directComplexity_eq_one (k : Type*) [CommRing k] [Nontrivial k] :
    directComplexity (example3Fig1Hyp k) (example3Fig1Thesis k) =
      (((1 : ℕ) : WithBot ℕ) : WithTop (WithBot ℕ)) := by
  rcases example3Fig1_four_point_data k with ⟨_, hH4, hT4⟩
  have hTne : example3Fig1Thesis k ≠ 0 := by
    intro h0; simp [h0] at hT4
  rw [directComplexity_eq_coe_iff]
  refine ⟨hTne, ?_, fun d hd ↦ ?_⟩
  · rw [hasDirectSyzygyOfDegree_iff]
    refine ⟨example3Fig1DirectMultipliers k, example3Fig1_direct_syzygy k, ?_⟩
    rw [syzygyDegree_le_coe_iff]
    intro i
    have hsub : ∀ u v : Fin 14,
        (MvPolynomial.X u - MvPolynomial.X v : MvPolynomial (Fin 14) k).totalDegree ≤ 1 :=
      fun u v ↦ (MvPolynomial.totalDegree_sub _ _).trans
        (max_le (totalDegree_X_le_one u) (totalDegree_X_le_one v))
    fin_cases i
    · simpa [example3Fig1DirectMultipliers] using hsub 0 12
    · exact hsub 13 1
    · simpa [example3Fig1DirectMultipliers] using hsub 2 12
    · exact hsub 13 3
    · simpa [example3Fig1DirectMultipliers] using hsub 4 12
    · exact hsub 13 5
    · simp [example3Fig1DirectMultipliers]
    · simp [example3Fig1DirectMultipliers]
  · have hd0 : d = 0 := Nat.lt_one_iff.mp hd
    subst hd0
    exact not_hasDirectSyzygyOfDegree_zero_of_four_points _ _ _ _ hH4 hT4

/-- Exact refutation complexity of the Figure 1 altitude system over any integral domain `k`:
`refutationComplexity = 2`. -/
theorem example3Fig1_refutationComplexity_eq_two (k : Type*) [CommRing k] [IsDomain k] :
    refutationComplexity (example3Fig1Hyp k) (example3Fig1Thesis k) =
      (((2 : ℕ) : WithBot ℕ) : WithTop (WithBot ℕ)) := by
  rcases example3Fig1_four_point_data k with ⟨hpar, _, hT4⟩
  have hTdeg : 2 ≤ (example3Fig1Thesis k).totalDegree :=
    two_le_totalDegree_of_parallelogram _ _ _ _ hpar hT4
  have hdegH : ∀ i, (example3Fig1Hyp k i).totalDegree ≤ (example3Fig1Thesis k).totalDegree := by
    intro i
    refine le_trans ?_ hTdeg
    fin_cases i
    · exact (totalDegree_fig1_linear_le_one 7 4 2 1).trans (by decide)
    · exact (totalDegree_fig1_linear_sub_add_add_le_one 6 5 3 0).trans (by decide)
    · exact (totalDegree_fig1_linear_sub_add_add_le_one 9 4 3 0).trans (by decide)
    · exact (totalDegree_fig1_linear_add_add_sub_le_one 8 5 2 1).trans (by decide)
    · exact (totalDegree_fig1_linear_add_add_sub_le_one 11 5 2 0).trans (by decide)
    · exact (totalDegree_fig1_linear_le_one 10 4 3 1).trans (by decide)
    · exact totalDegree_fig1_quad_le_two 12 13 6 7 0 1
    · exact totalDegree_fig1_quad_le_two 12 13 8 9 2 3
  -- Concrete non-degenerate integer triangle witness: `A=(0,0), B=(0,1), C=(2,2), P=(-1,2)`.
  refine refutationComplexity_eq_two_of_direct_one (example3Fig1_directComplexity_eq_one k) hdegH
    ⟨![0, 0, 0, 1, 2, 2, -1, 2, 2, -1, 1, 2, -1, 2], fun i ↦ ?_⟩
  fin_cases i <;> simp [example3Fig1Hyp] <;> ring

/-- The Figure 2 specialized `A = (0, 0), B = (0, 1)` 8-generator altitude system
(`main.tex:122-130, 302`) in the 10 remaining variables `(v17, …, v26) = (X 0, …, X 9)`. -/
noncomputable def example3Fig1SpecHyp (k : Type*) [CommRing k] : Fin 8 → MvPolynomial (Fin 10) k :=
  let v17 : MvPolynomial (Fin 10) k := MvPolynomial.X 0
  let v18 : MvPolynomial (Fin 10) k := MvPolynomial.X 1
  let v19 : MvPolynomial (Fin 10) k := MvPolynomial.X 2
  let v20 : MvPolynomial (Fin 10) k := MvPolynomial.X 3
  let v21 : MvPolynomial (Fin 10) k := MvPolynomial.X 4
  let v22 : MvPolynomial (Fin 10) k := MvPolynomial.X 5
  let v23 : MvPolynomial (Fin 10) k := MvPolynomial.X 6
  let v24 : MvPolynomial (Fin 10) k := MvPolynomial.X 7
  let v25 : MvPolynomial (Fin 10) k := MvPolynomial.X 8
  let v26 : MvPolynomial (Fin 10) k := MvPolynomial.X 9
  ![-v20 + v17,
    -v19 - v18 + 1,
    -v22 - v17 + 1,
    -v21 + v18,
    -v24 + v18,
    -v23 + v17 - 1,
    v25 * v20 - v26 * v19,
    v25 * v22 - v26 * v21 - v25 + v21]

/-- The Figure 2 specialized altitude thesis (`main.tex:276, 302`):
`v25·v24 - v26·v23 - v25·v18 + v23·v18 + v26·v17 - v24·v17`. -/
noncomputable def example3Fig1SpecThesis (k : Type*) [CommRing k] : MvPolynomial (Fin 10) k :=
  MvPolynomial.X 8 * MvPolynomial.X 7 - MvPolynomial.X 9 * MvPolynomial.X 6 -
    MvPolynomial.X 8 * MvPolynomial.X 1 + MvPolynomial.X 6 * MvPolynomial.X 1 +
    MvPolynomial.X 9 * MvPolynomial.X 0 - MvPolynomial.X 7 * MvPolynomial.X 0

/-- Concrete non-degenerate integer triangle witness for Figure 2 (`A = (0, 0)`, `B = (0, 1)`,
`C = (2, 2)`, orthocenter `P = (-1, 2)`): all 8 specialized hypotheses and the thesis vanish on a
non-collinear triangle. -/
theorem example3Fig1Spec_nondegenerate_witness (k : Type*) [CommRing k] :
    let x : Fin 10 → k := ![2, 2, -1, 2, 2, -1, 1, 2, -1, 2]
    ((0 - 0) * (x 1 - 0) - (1 - 0) * (x 0 - 0) = -2) ∧
    (∀ i, MvPolynomial.eval x (example3Fig1SpecHyp k i) = 0) ∧
    MvPolynomial.eval x (example3Fig1SpecThesis k) = 0 := by
  refine ⟨?_, fun i ↦ ?_, ?_⟩
  · simp
  · fin_cases i <;> simp [example3Fig1SpecHyp] <;> ring
  · simp [example3Fig1SpecThesis]

/-- Direct ideal-membership complexity of the specialized Figure 2 system remains `1`. -/
theorem example3Fig1Spec_directComplexity_eq_one (k : Type*) [CommRing k] [Nontrivial k] :
    directComplexity (example3Fig1SpecHyp k) (example3Fig1SpecThesis k) =
      (((1 : ℕ) : WithBot ℕ) : WithTop (WithBot ℕ)) := by
  let p00 : Fin 10 → k := fun _ ↦ 0
  let p10 : Fin 10 → k := fun j ↦ if j = 8 then 1 else 0
  let p01 : Fin 10 → k := fun j ↦ if j = 7 then 1 else 0
  let p11 : Fin 10 → k := fun j ↦ if j = 8 ∨ j = 7 then 1 else 0
  have hH4 : ∀ i, MvPolynomial.eval p11 (example3Fig1SpecHyp k i) -
      MvPolynomial.eval p10 (example3Fig1SpecHyp k i) -
      MvPolynomial.eval p01 (example3Fig1SpecHyp k i) +
      MvPolynomial.eval p00 (example3Fig1SpecHyp k i) = 0 := by
    intro i
    fin_cases i <;> simp [example3Fig1SpecHyp, p00, p10, p01, p11]
  have hT4 : MvPolynomial.eval p11 (example3Fig1SpecThesis k) -
      MvPolynomial.eval p10 (example3Fig1SpecThesis k) -
      MvPolynomial.eval p01 (example3Fig1SpecThesis k) +
      MvPolynomial.eval p00 (example3Fig1SpecThesis k) ≠ 0 := by
    simp [example3Fig1SpecThesis, p00, p10, p01, p11]
  have hTne : example3Fig1SpecThesis k ≠ 0 := by
    intro h0; simp [h0] at hT4
  let mult : Fin 8 → MvPolynomial (Fin 10) k :=
    ![-MvPolynomial.X 8,
      MvPolynomial.X 9,
      -MvPolynomial.X 8,
      MvPolynomial.X 9 - 1,
      -(MvPolynomial.X 8 - MvPolynomial.X 0),
      MvPolynomial.X 9 - MvPolynomial.X 1,
      -1,
      -1]
  have hcomb : example3Fig1SpecThesis k = ∑ i : Fin 8, mult i * example3Fig1SpecHyp k i := by
    rw [Fin.sum_univ_eight]
    unfold example3Fig1SpecThesis example3Fig1SpecHyp
    simp only [mult, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  rw [directComplexity_eq_coe_iff]
  refine ⟨hTne, ?_, fun d hd ↦ ?_⟩
  · rw [hasDirectSyzygyOfDegree_iff]
    refine ⟨mult, hcomb, ?_⟩
    rw [syzygyDegree_le_coe_iff]
    intro i
    have hsub : ∀ u v : Fin 10,
        (MvPolynomial.X u - MvPolynomial.X v : MvPolynomial (Fin 10) k).totalDegree ≤ 1 :=
      fun u v ↦ (MvPolynomial.totalDegree_sub _ _).trans
        (max_le (totalDegree_X_le_one u) (totalDegree_X_le_one v))
    fin_cases i
    · simp [mult, MvPolynomial.totalDegree_neg]
    · exact totalDegree_X_le_one (9 : Fin 10)
    · simp [mult, MvPolynomial.totalDegree_neg]
    · exact (MvPolynomial.totalDegree_sub _ _).trans (max_le (totalDegree_X_le_one 9) (by simp))
    · simpa [mult] using hsub 0 8
    · exact hsub 9 1
    · simp [mult]
    · simp [mult]
  · have hd0 : d = 0 := Nat.lt_one_iff.mp hd
    subst hd0
    exact not_hasDirectSyzygyOfDegree_zero_of_four_points p00 p10 p01 p11 hH4 hT4

/-- **Figure 2 Difficulty Theorem** (`main.tex:122-130, 302`): over any integral domain `k`, the
reductio-ad-absurdum (Rabinowitsch) refutation complexity of the specialized `A = (0, 0)`,
`B = (0, 1)` Figure 1 altitude system is **exactly `2`**. -/
theorem example3Fig1Spec_refutationComplexity_eq_two (k : Type*) [CommRing k] [IsDomain k] :
    refutationComplexity (example3Fig1SpecHyp k) (example3Fig1SpecThesis k) =
      (((2 : ℕ) : WithBot ℕ) : WithTop (WithBot ℕ)) := by
  let p00 : Fin 10 → k := fun _ ↦ 0
  let p10 : Fin 10 → k := fun j ↦ if j = 8 then 1 else 0
  let p01 : Fin 10 → k := fun j ↦ if j = 7 then 1 else 0
  let p11 : Fin 10 → k := fun j ↦ if j = 8 ∨ j = 7 then 1 else 0
  have hpar : ∀ j, p11 j + p00 j = p10 j + p01 j := fun j ↦ by
    fin_cases j <;> simp [p00, p10, p01, p11]
  have hT4 : MvPolynomial.eval p11 (example3Fig1SpecThesis k) -
      MvPolynomial.eval p10 (example3Fig1SpecThesis k) -
      MvPolynomial.eval p01 (example3Fig1SpecThesis k) +
      MvPolynomial.eval p00 (example3Fig1SpecThesis k) ≠ 0 := by
    simp [example3Fig1SpecThesis, p00, p10, p01, p11]
  have hTdeg : 2 ≤ (example3Fig1SpecThesis k).totalDegree :=
    two_le_totalDegree_of_parallelogram p00 p10 p01 p11 hpar hT4
  have hdegH :
      ∀ i, (example3Fig1SpecHyp k i).totalDegree ≤ (example3Fig1SpecThesis k).totalDegree := by
    intro i
    refine le_trans ?_ hTdeg
    have hmul : ∀ u v : Fin 10,
        (MvPolynomial.X u * MvPolynomial.X v : MvPolynomial (Fin 10) k).totalDegree ≤ 2 :=
      fun u v ↦ (MvPolynomial.totalDegree_mul _ _).trans
        (Nat.add_le_add (totalDegree_X_le_one u) (totalDegree_X_le_one v))
    fin_cases i
    · refine ((MvPolynomial.totalDegree_add _ _).trans
        (max_le ?_ (totalDegree_X_le_one 0))).trans (by decide)
      rw [MvPolynomial.totalDegree_neg]; exact totalDegree_X_le_one 3
    · refine le_trans ((MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (by simp)))
        (by decide : 1 ≤ 2)
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ (totalDegree_X_le_one 1))
      rw [MvPolynomial.totalDegree_neg]; exact totalDegree_X_le_one 2
    · refine le_trans ((MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (by simp)))
        (by decide : 1 ≤ 2)
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ (totalDegree_X_le_one 0))
      rw [MvPolynomial.totalDegree_neg]; exact totalDegree_X_le_one 5
    · refine ((MvPolynomial.totalDegree_add _ _).trans
        (max_le ?_ (totalDegree_X_le_one 1))).trans (by decide)
      rw [MvPolynomial.totalDegree_neg]; exact totalDegree_X_le_one 4
    · refine ((MvPolynomial.totalDegree_add _ _).trans
        (max_le ?_ (totalDegree_X_le_one 1))).trans (by decide)
      rw [MvPolynomial.totalDegree_neg]; exact totalDegree_X_le_one 7
    · refine le_trans ((MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ (by simp)))
        (by decide : 1 ≤ 2)
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (totalDegree_X_le_one 0))
      rw [MvPolynomial.totalDegree_neg]; exact totalDegree_X_le_one 6
    · exact (MvPolynomial.totalDegree_sub _ _).trans (max_le (hmul 8 3) (hmul 9 2))
    · refine (MvPolynomial.totalDegree_add _ _).trans
        (max_le ?_ ((totalDegree_X_le_one 4).trans (by decide)))
      refine (MvPolynomial.totalDegree_sub _ _).trans
        (max_le ?_ ((totalDegree_X_le_one 8).trans (by decide)))
      exact (MvPolynomial.totalDegree_sub _ _).trans (max_le (hmul 8 5) (hmul 9 4))
  rcases example3Fig1Spec_nondegenerate_witness k with ⟨_, hxH, _⟩
  exact refutationComplexity_eq_two_of_direct_one (example3Fig1Spec_directComplexity_eq_one k) hdegH
    ⟨_, hxH⟩

end Figure1AndFigure2Altitudes

section ComparativeHierarchy

/-- **Comparative Complexity Hierarchy across Examples 1, 2, and 3** (`main.tex:155-303`):
over any integral domain `k` with invertible `2` (such as `ℚ`, `ℝ`, or `ℂ`), the syzygy complexity
measure strictly separates:
1. Example 1 (midpoint equidistance, substituted): `⊥`,
2. Example 3 (altitudes, direct perpendicularity): `0`,
3. Example 2 (medians) and Example 3 (altitudes, Figure 1 translation encoding): `1`,
4. Figure 2 reductio-ad-absurdum proof of specialized Figure 1 altitudes: `2`. -/
theorem examples_complexity_hierarchy (k : Type*) [CommRing k] [IsDomain k] [Invertible (2 : k)]
    {m : ℕ} (H₁ : Fin m → MvPolynomial (Fin 4) k) :
    directComplexity H₁ (example1Thesis k) <
      directComplexity (example3DirectHyp k) (example3DirectThesis k) ∧
    directComplexity (example3DirectHyp k) (example3DirectThesis k) <
      directComplexity (example2Hyp k) (example2Thesis k) ∧
    directComplexity (example3DirectHyp k) (example3DirectThesis k) <
      directComplexity (example3Fig1Hyp k) (example3Fig1Thesis k) ∧
    directComplexity (example3Fig1SpecHyp k) (example3Fig1SpecThesis k) <
      refutationComplexity (example3Fig1SpecHyp k) (example3Fig1SpecThesis k) := by
  rw [example1_directComplexity_eq_bot k H₁,
    example3Direct_directComplexity_eq_zero k,
    example2_directComplexity_eq_one k,
    example3Fig1_directComplexity_eq_one k,
    example3Fig1Spec_directComplexity_eq_one k,
    example3Fig1Spec_refutationComplexity_eq_two k]
  refine ⟨WithTop.coe_lt_coe.mpr (WithBot.bot_lt_coe 0), ?_, ?_, ?_⟩
  · exact WithTop.coe_lt_coe.mpr (WithBot.coe_lt_coe.mpr (by decide))
  · exact WithTop.coe_lt_coe.mpr (WithBot.coe_lt_coe.mpr (by decide))
  · exact WithTop.coe_lt_coe.mpr (WithBot.coe_lt_coe.mpr (by decide))

end ComparativeHierarchy

end Papers.arxiv_2401_11900
