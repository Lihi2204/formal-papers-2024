module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroyuki Ochiai, "A D-module approach to
   invariant distributions with finitely many orbits", arXiv:2402.17340 (v1),
   https://arxiv.org/abs/2402.17340. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.RingTheory.WeylAlgebra.Presentation
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Lie.UniversalEnveloping
public import Papers.arxiv_2402_17340.DModuleN2
public import Papers.arxiv_2402_17340.LieAlgebra
import PaperLib.AlgebraicGeometry.DModules.BernsteinFiltration.Graded
import PaperLib.RingTheory.WeylAlgebra.Simplicity
import PaperLib.RingTheory.WeylAlgebra.UniversalPBW

/-!
# Lie Algebra Action, Characters, Inclusion Diagram, and Enveloping Algebra Map for $n = 2$

Formalization of the Lie-algebraic interpretation of the $\mathcal{D}$-module ideals in
Section 2.4 of Hiroyuki Ochiai, *A D-module approach to invariant distributions with finitely
many orbits* (`arXiv:2402.17340v1`), under standard Lean axioms:

- Membership of $z_4 \partial_1$, $z_2 \partial_3$, $z_1 \partial_1 + z_2 \partial_2 + 1$, and
  $z_3 \partial_3 + z_4 \partial_4 + 1$ in $\mathcal{I}_3$ (`operators_mem_idealI3N2`).
- The vector-field Lie algebra homomorphism
  $\rho : \mathfrak{gl}(m, \mathbb{C}) \to A_m(\mathbb{C})$ sending
  $E_{ij} \mapsto -z_j \partial_i$ (`vecFieldLieHom`).
- The Lie algebra characters $\chi_l : \mathfrak{h}_1 \to \mathbb{C}$ (`charChiLN2`) and
  $\chi : \mathfrak{h}_3 \to \mathbb{C}$ (`charChiN2`), their values on diagonal and nilpotent
  generators, $l$-independence of $\chi_l|_{\mathfrak{h}_3} = \chi$, and the four-set inclusion
  diagram relating $(\rho - \chi)(\mathfrak{h}_3)$, $(\rho - \chi_l)(\mathfrak{h}_1)$,
  $\mathcal{I}_3$, and $\mathcal{I}_{1l}$ (`diagram_inclusions_n2`).
- The universal enveloping algebra homomorphism
  $\tilde{\rho} : U(\mathfrak{gl}(4, \mathbb{C})) \to \mathcal{D}$ (`envelopingRho4`), exact
  equality of its image with the subalgebra of operators commuting with the Euler operator
  $\sum_{i=1}^4 z_i \partial_i$ (`range_envelopingRho4`), and non-injectivity witnessed by the
  nonzero element $E_{14} E_{32} - E_{12} E_{34} \in \ker \tilde{\rho}$
  (`kernelWitnessU4_ne_zero`, `envelopingRho4_kernelWitnessU4`, `not_injective_envelopingRho4`).

## Main declarations

- `Papers.arxiv_2402_17340.X_three_mul_D_zero_mem_idealI3N2`,
  `Papers.arxiv_2402_17340.X_one_mul_D_two_mem_idealI3N2`,
  `Papers.arxiv_2402_17340.euler01_mem_idealI3N2`,
  `Papers.arxiv_2402_17340.euler23_mem_idealI3N2`,
  `Papers.arxiv_2402_17340.operators_mem_idealI3N2`.
- `Papers.arxiv_2402_17340.vecFieldLieHom`, `Papers.arxiv_2402_17340.rhoSubChi`.
- `Papers.arxiv_2402_17340.h3_le_h1`, `Papers.arxiv_2402_17340.charChiLN2`,
  `Papers.arxiv_2402_17340.charChiN2`, `Papers.arxiv_2402_17340.charChiLN2_comp_inclusion`.
- `Papers.arxiv_2402_17340.range_rhoSubChi_charChiN2_subset_idealI3N2`,
  `Papers.arxiv_2402_17340.range_rhoSubChi_charChiLN2_subset_idealI1N2`,
  `Papers.arxiv_2402_17340.range_rhoSubChi_charChiN2_subset_range_charChiLN2`,
  `Papers.arxiv_2402_17340.coe_idealI3N2_subset_idealI1N2`,
  `Papers.arxiv_2402_17340.diagram_inclusions_n2`.
- `Papers.arxiv_2402_17340.envelopingRho4`, `Papers.arxiv_2402_17340.eulerOp4`,
  `Papers.arxiv_2402_17340.range_envelopingRho4`,
  `Papers.arxiv_2402_17340.kernelWitnessU4`,
  `Papers.arxiv_2402_17340.envelopingRho4_kernelWitnessU4`,
  `Papers.arxiv_2402_17340.kernelWitnessU4_ne_zero`,
  `Papers.arxiv_2402_17340.not_injective_envelopingRho4`.

## Source correspondence

- `main.tex` (§2.4, lines 517–571; `\label{I3}`, and the Remark on $\tilde{\rho}$).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_17340

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Differential operators belonging to $\mathcal{I}_3$ -/

/-- The operator $z_4 \partial_1$ (`X 3 * D 0`) belongs to `idealI3N2`. -/
theorem X_three_mul_D_zero_mem_idealI3N2 :
    WeylAlgebra.X ℂ 3 * WeylAlgebra.D ℂ 0 ∈ idealI3N2 := by
  rw [← WeylAlgebra.D_mul_X_of_ne (by decide : (0 : Fin 4) ≠ 3), idealI3N2_def]
  exact Submodule.smul_mem _ (WeylAlgebra.D ℂ 0) (Submodule.subset_span (by simp))

/-- The operator $z_2 \partial_3$ (`X 1 * D 2`) belongs to `idealI3N2`. -/
theorem X_one_mul_D_two_mem_idealI3N2 :
    WeylAlgebra.X ℂ 1 * WeylAlgebra.D ℂ 2 ∈ idealI3N2 := by
  rw [idealI3N2_def]
  exact Submodule.smul_mem _ (WeylAlgebra.X ℂ 1) (Submodule.subset_span (by simp))

/-- The operator $z_1 \partial_1 + z_2 \partial_2 + 1$ belongs to `idealI3N2`. -/
theorem euler01_mem_idealI3N2 :
    WeylAlgebra.X ℂ 0 * WeylAlgebra.D ℂ 0 + WeylAlgebra.X ℂ 1 * WeylAlgebra.D ℂ 1 + 1 ∈
      idealI3N2 := by
  rw [idealI3N2_def]
  exact Submodule.subset_span (by simp)

/-- The operator $z_3 \partial_3 + z_4 \partial_4 + 1$ belongs to `idealI3N2`. -/
theorem euler23_mem_idealI3N2 :
    WeylAlgebra.X ℂ 2 * WeylAlgebra.D ℂ 2 + WeylAlgebra.X ℂ 3 * WeylAlgebra.D ℂ 3 + 1 ∈
      idealI3N2 := by
  have h2 : WeylAlgebra.X ℂ 2 * WeylAlgebra.D ℂ 2 ∈ idealI3N2 := by
    rw [idealI3N2_def]
    exact Submodule.smul_mem _ (WeylAlgebra.X ℂ 2) (Submodule.subset_span (by simp))
  have h3 : WeylAlgebra.D ℂ 3 * WeylAlgebra.X ℂ 3 ∈ idealI3N2 := by
    rw [idealI3N2_def]
    exact Submodule.smul_mem _ (WeylAlgebra.D ℂ 3) (Submodule.subset_span (by simp))
  rw [add_assoc, ← WeylAlgebra.D_mul_X_self 3]
  exact add_mem h2 h3

/-- Combined membership of the four vector-field operators $z_4 \partial_1$, $z_2 \partial_3$,
$z_1 \partial_1 + z_2 \partial_2 + 1$, and $z_3 \partial_3 + z_4 \partial_4 + 1$ in
`idealI3N2`. -/
theorem operators_mem_idealI3N2 :
    WeylAlgebra.X ℂ 3 * WeylAlgebra.D ℂ 0 ∈ idealI3N2 ∧
      WeylAlgebra.X ℂ 1 * WeylAlgebra.D ℂ 2 ∈ idealI3N2 ∧
      WeylAlgebra.X ℂ 0 * WeylAlgebra.D ℂ 0 + WeylAlgebra.X ℂ 1 * WeylAlgebra.D ℂ 1 + 1 ∈
        idealI3N2 ∧
      WeylAlgebra.X ℂ 2 * WeylAlgebra.D ℂ 2 + WeylAlgebra.X ℂ 3 * WeylAlgebra.D ℂ 3 + 1 ∈
        idealI3N2 := by
  exact ⟨X_three_mul_D_zero_mem_idealI3N2, X_one_mul_D_two_mem_idealI3N2,
    euler01_mem_idealI3N2, euler23_mem_idealI3N2⟩

/-! ### Vector-field Lie homomorphism $\rho : \mathfrak{gl}(m, \mathbb{C}) \to A_m(\mathbb{C})$ -/

private noncomputable def vecFieldLinearMap (m : ℕ) :
    Matrix (Fin m) (Fin m) ℂ →ₗ[ℂ] WeylAlgebra ℂ (Fin m) where
  toFun A := -∑ i : Fin m, ∑ j : Fin m, A i j • (WeylAlgebra.X ℂ j * WeylAlgebra.D ℂ i)
  map_add' A B := by
    simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib, neg_add_rev]
    abel
  map_smul' r A := by
    simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, ← smul_smul, ← Finset.smul_sum,
      smul_neg]

private lemma vecFieldLinearMap_single (m : ℕ) (i j : Fin m) :
    vecFieldLinearMap m (Matrix.single i j 1) =
      -(WeylAlgebra.X ℂ j * WeylAlgebra.D ℂ i) := by
  simp only [vecFieldLinearMap, LinearMap.coe_mk, AddHom.coe_mk, neg_inj]
  rw [Finset.sum_eq_single i
    (fun a _ hai ↦ Finset.sum_eq_zero fun b _ ↦ by
      simp [Ne.symm hai])
    (fun hnot ↦ absurd (Finset.mem_univ i) hnot)]
  rw [Finset.sum_eq_single j
    (fun b _ hbj ↦ by simp [Ne.symm hbj])
    (fun hnot ↦ absurd (Finset.mem_univ j) hnot)]
  simp

private lemma X_mul_D_mul_X_mul_D (m : ℕ) (a b c d : Fin m) :
    WeylAlgebra.X ℂ b * WeylAlgebra.D ℂ a * (WeylAlgebra.X ℂ d * WeylAlgebra.D ℂ c) =
      (WeylAlgebra.X ℂ b * WeylAlgebra.X ℂ d) * (WeylAlgebra.D ℂ a * WeylAlgebra.D ℂ c) +
        if a = d then WeylAlgebra.X ℂ b * WeylAlgebra.D ℂ c else 0 := by
  have hassoc : WeylAlgebra.X ℂ b * WeylAlgebra.D ℂ a * (WeylAlgebra.X ℂ d * WeylAlgebra.D ℂ c) =
      WeylAlgebra.X ℂ b * (WeylAlgebra.D ℂ a * WeylAlgebra.X ℂ d) * WeylAlgebra.D ℂ c := by
    simp only [mul_assoc]
  rw [hassoc]
  split_ifs with had
  · subst had
    rw [WeylAlgebra.D_mul_X_self, mul_add, mul_one, add_mul]
    simp only [mul_assoc]
  · rw [WeylAlgebra.D_mul_X_of_ne had, add_zero]
    simp only [mul_assoc]

private lemma lie_neg_X_mul_D (m : ℕ) (i j k l : Fin m) :
    ⁅-(WeylAlgebra.X ℂ j * WeylAlgebra.D ℂ i), -(WeylAlgebra.X ℂ l * WeylAlgebra.D ℂ k)⁆ =
      (if j = k then -(WeylAlgebra.X ℂ l * WeylAlgebra.D ℂ i) else 0) -
        (if l = i then -(WeylAlgebra.X ℂ j * WeylAlgebra.D ℂ k) else 0) := by
  change (-(WeylAlgebra.X ℂ j * WeylAlgebra.D ℂ i)) *
      (-(WeylAlgebra.X ℂ l * WeylAlgebra.D ℂ k)) -
    (-(WeylAlgebra.X ℂ l * WeylAlgebra.D ℂ k)) *
      (-(WeylAlgebra.X ℂ j * WeylAlgebra.D ℂ i)) = _
  rw [neg_mul_neg, neg_mul_neg, X_mul_D_mul_X_mul_D, X_mul_D_mul_X_mul_D,
    WeylAlgebra.X_mul_X l j, WeylAlgebra.D_mul_D k i]
  by_cases hjk : j = k <;> by_cases hli : l = i
  · subst hjk; subst hli; simp; abel
  · subst hjk
    have hil : i ≠ l := Ne.symm hli
    simp [hil, hli]
  · subst hli
    have hkj : k ≠ j := Ne.symm hjk
    simp [hkj, hjk]
  · have hil : i ≠ l := Ne.symm hli
    have hkj : k ≠ j := Ne.symm hjk
    simp [hil, hli, hkj, hjk]

/-- The Lie algebra homomorphism $\rho : \mathfrak{gl}(m, \mathbb{C}) \to A_m(\mathbb{C})$ induced
by the standard linear action of $GL(m, \mathbb{C})$ on $\mathbb{C}^m$, sending
$E_{ij} \mapsto -z_j \partial_i$. -/
noncomputable def vecFieldLieHom (m : ℕ) :
    Matrix (Fin m) (Fin m) ℂ →ₗ⁅ℂ⁆ WeylAlgebra ℂ (Fin m) :=
  { vecFieldLinearMap m with
    map_lie' := fun {A B} ↦ by
      change vecFieldLinearMap m ⁅A, B⁆ = ⁅vecFieldLinearMap m A, vecFieldLinearMap m B⁆
      have hmat (M : Matrix (Fin m) (Fin m) ℂ) :
          M = ∑ i : Fin m, ∑ j : Fin m, M i j • Matrix.single i j (1 : ℂ) := by
        ext u v
        simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
        rw [Finset.sum_eq_single u
          (fun a _ hau ↦ Finset.sum_eq_zero fun b _ ↦ by simp [hau])
          (fun hnot ↦ absurd (Finset.mem_univ u) hnot)]
        rw [Finset.sum_eq_single v
          (fun b _ hbv ↦ by simp [hbv])
          (fun hnot ↦ absurd (Finset.mem_univ v) hnot)]
        simp
      have hsingle_lie (i j k l : Fin m) :
          vecFieldLinearMap m ⁅Matrix.single i j (1 : ℂ), Matrix.single k l (1 : ℂ)⁆ =
            ⁅vecFieldLinearMap m (Matrix.single i j 1),
              vecFieldLinearMap m (Matrix.single k l 1)⁆ := by
        have hmul_single (a b c d : Fin m) :
            Matrix.single a b (1 : ℂ) * Matrix.single c d (1 : ℂ) =
              if b = c then Matrix.single a d 1 else 0 := by
          ext u v
          by_cases hbc : b = c
          · subst hbc
            simp only [↓reduceIte, Matrix.mul_apply, Matrix.single_apply]
            rw [Finset.sum_eq_single b (fun w _ hbw ↦ by simp [Ne.symm hbw])
              (fun h ↦ absurd (Finset.mem_univ b) h)]
            by_cases hdv : d = v <;> by_cases hau : a = u <;> simp [hdv, hau]
          · simp only [hbc, ↓reduceIte, Matrix.mul_apply, Matrix.single_apply, Matrix.zero_apply]
            refine Finset.sum_eq_zero fun w _ ↦ ?_
            by_cases hbw : b = w
            · by_cases hcw : c = w
              · exact absurd (hbw.trans hcw.symm) hbc
              · simp [hcw]
            · simp [hbw]
        change vecFieldLinearMap m
          (Matrix.single i j 1 * Matrix.single k l 1 -
            Matrix.single k l 1 * Matrix.single i j 1) = _
        rw [hmul_single, hmul_single, map_sub, vecFieldLinearMap_single,
          vecFieldLinearMap_single, lie_neg_X_mul_D]
        congr 1 <;> split_ifs <;> simp [vecFieldLinearMap_single]
      conv_lhs => rw [hmat A, hmat B]
      conv_rhs => rw [hmat A, hmat B]
      simp only [lie_sum, sum_lie, lie_smul, smul_lie, map_sum, map_smul, hsingle_lie] }

/-- Explicit coordinate-sum formula for `vecFieldLieHom`. -/
theorem vecFieldLieHom_apply (m : ℕ) (A : Matrix (Fin m) (Fin m) ℂ) :
    vecFieldLieHom m A =
      -∑ i : Fin m, ∑ j : Fin m, A i j • (WeylAlgebra.X ℂ j * WeylAlgebra.D ℂ i) := by
  rfl

@[simp]
theorem vecFieldLieHom_single (m : ℕ) (i j : Fin m) :
    vecFieldLieHom m (Matrix.single i j 1) = -(WeylAlgebra.X ℂ j * WeylAlgebra.D ℂ i) := by
  exact vecFieldLinearMap_single m i j

@[simp]
theorem vecFieldLieHom_E4 (i j : Fin 4) :
    vecFieldLieHom 4 (E4 i j) = -(WeylAlgebra.X ℂ j * WeylAlgebra.D ℂ i) := by
  rw [E4_def, vecFieldLieHom_single]

/-! ### Characters $\chi_l, \chi$, shifted operators $\rho - \chi$, and the inclusion diagram -/

/-- Inclusion $\mathfrak{h}_3 \le \mathfrak{h}_1$ of complex Lie subalgebras in
$\mathfrak{gl}(4, \mathbb{C})$. -/
theorem h3_le_h1 : h3 ≤ h1 := by
  exact h3_le_h2.trans h2_le_h1

/-- Character $\chi_l : \mathfrak{h}_1 \to \mathbb{C}$ ($l \in \mathbb{N}$) sending
$E_{11} \mapsto -l$, $E_{22} \mapsto l + 1$, $E_{33} \mapsto 0$, $E_{44} \mapsto 1$, and vanishing
on $\mathfrak{n}$. -/
def charChiLN2 (l : ℕ) : h1 →ₗ⁅ℂ⁆ ℂ where
  toFun A := -(l : ℂ) * A.1 0 0 + ((l : ℂ) + 1) * A.1 1 1 + A.1 3 3
  map_add' A B := by simp; ring
  map_smul' r A := by simp; ring
  map_lie' {A B} := by
    have h0 : ⁅-(l : ℂ) * A.1 0 0 + ((l : ℂ) + 1) * A.1 1 1 + A.1 3 3,
        -(l : ℂ) * B.1 0 0 + ((l : ℂ) + 1) * B.1 1 1 + B.1 3 3⁆ = 0 := by
      change (_ : ℂ) * _ - _ * _ = 0; ring
    rw [h0]
    rcases (mem_h1_iff A.1).mp A.2 with ⟨h01, h02, h10, h12, h30, h31, h32⟩
    rcases (mem_h1_iff B.1).mp B.2 with ⟨g01, g02, g10, g12, g30, g31, g32⟩
    have hd0 : (A.1 * B.1 - B.1 * A.1) 0 0 = 0 := by
      simp [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_four,
        h01, h02, h10, h30, g01, g02, g10, g30]; ring
    have hd1 : (A.1 * B.1 - B.1 * A.1) 1 1 = 0 := by
      simp [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_four,
        h01, h10, h12, h31, g01, g10, g12, g31]; ring
    have hd3 : (A.1 * B.1 - B.1 * A.1) 3 3 = 0 := by
      simp [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_four,
        h30, h31, h32, g30, g31, g32]; ring
    change -(l : ℂ) * (A.1 * B.1 - B.1 * A.1) 0 0 +
      ((l : ℂ) + 1) * (A.1 * B.1 - B.1 * A.1) 1 1 +
      (A.1 * B.1 - B.1 * A.1) 3 3 = 0
    rw [hd0, hd1, hd3]; ring

@[simp]
theorem charChiLN2_apply (l : ℕ) (A : h1) :
    charChiLN2 l A = -(l : ℂ) * A.1 0 0 + ((l : ℂ) + 1) * A.1 1 1 + A.1 3 3 := by
  rfl

/-- Values of $\chi_l$ on the four diagonal generators $E_{11}, E_{22}, E_{33}, E_{44}$ of
$\mathfrak{a} \subset \mathfrak{h}_1$. -/
theorem charChiLN2_diag (l : ℕ) :
    charChiLN2 l ⟨E4 0 0, by simp⟩ = -(l : ℂ) ∧
      charChiLN2 l ⟨E4 1 1, by simp⟩ = (l : ℂ) + 1 ∧
      charChiLN2 l ⟨E4 2 2, by simp⟩ = 0 ∧
      charChiLN2 l ⟨E4 3 3, by simp⟩ = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp

/-- $\chi_l$ vanishes on the nilpotent radical $\mathfrak{n} \subset \mathfrak{h}_1$. -/
theorem charChiLN2_of_mem_nilpN (l : ℕ) {A : Matrix (Fin 4) (Fin 4) ℂ} (hA : A ∈ nilpN) :
    charChiLN2 l ⟨A, ((mem_nilpN_iff A).mp hA).1⟩ = 0 := by
  rcases (mem_nilpN_iff A).mp hA with ⟨_, h00, h11, _, h33⟩
  simp [h00, h11, h33]

/-- Character $\chi : \mathfrak{h}_3 \to \mathbb{C}$ given by $A \mapsto A_{11} + A_{44}$, equal
to the $l$-independent restriction of $\chi_l$ from $\mathfrak{h}_1$ to $\mathfrak{h}_3$. -/
def charChiN2 : h3 →ₗ⁅ℂ⁆ ℂ where
  toFun A := A.1 0 0 + A.1 3 3
  map_add' A B := by simp; ring
  map_smul' r A := by simp; ring
  map_lie' {A B} := by
    have h0 : ⁅A.1 0 0 + A.1 3 3, B.1 0 0 + B.1 3 3⁆ = 0 := by
      change (_ : ℂ) * _ - _ * _ = 0; ring
    rw [h0]
    rcases (mem_h1_iff A.1).mp (h3_le_h1 A.2) with ⟨h01, h02, h10, _, h30, h31, h32⟩
    rcases (mem_h1_iff B.1).mp (h3_le_h1 B.2) with ⟨g01, g02, g10, _, g30, g31, g32⟩
    have hd0 : (A.1 * B.1 - B.1 * A.1) 0 0 = 0 := by
      simp [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_four,
        h01, h02, h10, h30, g01, g02, g10, g30]; ring
    have hd3 : (A.1 * B.1 - B.1 * A.1) 3 3 = 0 := by
      simp [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_four,
        h30, h31, h32, g30, g31, g32]; ring
    change (A.1 * B.1 - B.1 * A.1) 0 0 + (A.1 * B.1 - B.1 * A.1) 3 3 = 0
    rw [hd0, hd3, add_zero]

@[simp]
theorem charChiN2_apply (A : h3) :
    charChiN2 A = A.1 0 0 + A.1 3 3 := by
  rfl

/-- Restricting $\chi_l : \mathfrak{h}_1 \to \mathbb{C}$ along $\mathfrak{h}_3 \le \mathfrak{h}_1$
yields $\chi$ independently of $l$. -/
@[simp]
theorem charChiLN2_comp_inclusion (l : ℕ) :
    (charChiLN2 l).comp (LieSubalgebra.inclusion h3_le_h1) = charChiN2 := by
  ext A
  have h00 : A.1 0 0 = A.1 1 1 := ((mem_h3_iff A.1).mp A.2).2.1
  simp only [LieHom.comp_apply, LieSubalgebra.coe_inclusion, charChiLN2_apply, charChiN2_apply,
    ← h00]
  ring

/-- Values of $\chi$ on the four basis generators $E_{11}+E_{22}$, $E_{33}+E_{44}$, $E_{14}$, and
$E_{32}$ of $\mathfrak{h}_3$. -/
theorem charChiN2_generators :
    charChiN2 ⟨E4 0 0 + E4 1 1, by simp⟩ = 1 ∧
      charChiN2 ⟨E4 2 2 + E4 3 3, by simp⟩ = 1 ∧
      charChiN2 ⟨E4 0 3, by simp⟩ = 0 ∧
      charChiN2 ⟨E4 2 1, by simp⟩ = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp

/-- Character-shifted differential operator $(\rho - \chi)(x) = \rho(x) - \chi(x)$ in
$A_m(\mathbb{C})$ for $L \le \mathfrak{gl}(m, \mathbb{C})$ and $\chi : L \to \mathbb{C}$. -/
noncomputable def rhoSubChi (m : ℕ) {L : LieSubalgebra ℂ (Matrix (Fin m) (Fin m) ℂ)}
    (χ : L →ₗ⁅ℂ⁆ ℂ) (x : L) : WeylAlgebra ℂ (Fin m) :=
  vecFieldLieHom m x.1 - algebraMap ℂ (WeylAlgebra ℂ (Fin m)) (χ x)

/-- Unfolding of `rhoSubChi`. -/
theorem rhoSubChi_def (m : ℕ) {L : LieSubalgebra ℂ (Matrix (Fin m) (Fin m) ℂ)}
    (χ : L →ₗ⁅ℂ⁆ ℂ) (x : L) :
    rhoSubChi m χ x = vecFieldLieHom m x.1 - algebraMap ℂ (WeylAlgebra ℂ (Fin m)) (χ x) := by
  rfl

/-- Additivity of `rhoSubChi m χ`. -/
theorem rhoSubChi_add (m : ℕ) {L : LieSubalgebra ℂ (Matrix (Fin m) (Fin m) ℂ)}
    (χ : L →ₗ⁅ℂ⁆ ℂ) (x y : L) :
    rhoSubChi m χ (x + y) = rhoSubChi m χ x + rhoSubChi m χ y := by
  simp only [rhoSubChi_def]
  rw [show (↑(x + y) : Matrix (Fin m) (Fin m) ℂ) = ↑x + ↑y from rfl,
    map_add, map_add, map_add, sub_add_sub_comm]

/-- Complex scalar linearity of `rhoSubChi m χ`. -/
theorem rhoSubChi_smul (m : ℕ) {L : LieSubalgebra ℂ (Matrix (Fin m) (Fin m) ℂ)}
    (χ : L →ₗ⁅ℂ⁆ ℂ) (r : ℂ) (x : L) :
    rhoSubChi m χ (r • x) = r • rhoSubChi m χ x := by
  simp only [rhoSubChi_def, SetLike.val_smul, map_smul, Algebra.algebraMap_eq_smul_one,
    smul_sub, smul_eq_mul, smul_smul]

/-- $(\rho - \chi)(\mathfrak{h}_3) \subseteq \mathcal{I}_3$. -/
theorem range_rhoSubChi_charChiN2_subset_idealI3N2 :
    Set.range (rhoSubChi 4 charChiN2) ⊆ (idealI3N2 : Set (WeylAlgebra ℂ (Fin 4))) := by
  rintro _ ⟨x, rfl⟩
  change rhoSubChi 4 charChiN2 x ∈ idealI3N2
  rcases (mem_h3_iff x.1).mp x.2 with ⟨hx2, h00, h22⟩
  rcases (mem_h2_iff x.1).mp hx2 with
    ⟨h01, h02, h10, h12, h13, h20, h23, h30, h31, h32⟩
  let g1 : h3 := ⟨E4 0 0 + E4 1 1, by simp⟩
  let g2 : h3 := ⟨E4 2 2 + E4 3 3, by simp⟩
  let g3 : h3 := ⟨E4 0 3, by simp⟩
  let g4 : h3 := ⟨E4 2 1, by simp⟩
  have hx : x = x.1 0 0 • g1 + x.1 3 3 • g2 + x.1 0 3 • g3 + x.1 2 1 • g4 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [g1, g2, g3, g4, E4_apply,
        h01, h02, h10, h12, h13, h20, h23, h30, h31, h32, h00, h22]
  rw [hx]
  simp only [rhoSubChi_add, rhoSubChi_smul]
  have csmul_mem {P : WeylAlgebra ℂ (Fin 4)} (c : ℂ) (hP : P ∈ idealI3N2) :
      c • P ∈ idealI3N2 := by
    rw [← algebraMap_smul (WeylAlgebra ℂ (Fin 4)) c P]
    exact idealI3N2.smul_mem _ hP
  refine add_mem (add_mem (add_mem (csmul_mem _ ?_) (csmul_mem _ ?_)) (csmul_mem _ ?_))
    (csmul_mem _ ?_)
  · have hg1 : rhoSubChi 4 charChiN2 g1 =
        -(WeylAlgebra.X ℂ 0 * WeylAlgebra.D ℂ 0 + WeylAlgebra.X ℂ 1 * WeylAlgebra.D ℂ 1 + 1) := by
      simp only [rhoSubChi_def, g1, map_add, vecFieldLieHom_E4, charChiN2_generators.1, map_one]
      abel
    rw [hg1, neg_mem_iff]; exact euler01_mem_idealI3N2
  · have hg2 : rhoSubChi 4 charChiN2 g2 =
        -(WeylAlgebra.X ℂ 2 * WeylAlgebra.D ℂ 2 + WeylAlgebra.X ℂ 3 * WeylAlgebra.D ℂ 3 + 1) := by
      simp only [rhoSubChi_def, g2, map_add, vecFieldLieHom_E4, charChiN2_generators.2.1, map_one]
      abel
    rw [hg2, neg_mem_iff]; exact euler23_mem_idealI3N2
  · have hg3 : rhoSubChi 4 charChiN2 g3 = -(WeylAlgebra.X ℂ 3 * WeylAlgebra.D ℂ 0) := by
      simp [rhoSubChi_def, g3]
    rw [hg3, neg_mem_iff]; exact X_three_mul_D_zero_mem_idealI3N2
  · have hg4 : rhoSubChi 4 charChiN2 g4 = -(WeylAlgebra.X ℂ 1 * WeylAlgebra.D ℂ 2) := by
      simp [rhoSubChi_def, g4]
    rw [hg4, neg_mem_iff]; exact X_one_mul_D_two_mem_idealI3N2

/-- $(\rho - \chi_l)(\mathfrak{h}_1) \subseteq \mathcal{I}_{1l}$ for every $l \in \mathbb{N}$. -/
theorem range_rhoSubChi_charChiLN2_subset_idealI1N2 (l : ℕ) :
    Set.range (rhoSubChi 4 (charChiLN2 l)) ⊆ (idealI1N2 l : Set (WeylAlgebra ℂ (Fin 4))) := by
  rintro _ ⟨x, rfl⟩
  change rhoSubChi 4 (charChiLN2 l) x ∈ idealI1N2 l
  rcases (mem_h1_iff x.1).mp x.2 with ⟨h01, h02, h10, h12, h30, h31, h32⟩
  let b00 : h1 := ⟨E4 0 0, by simp⟩
  let b11 : h1 := ⟨E4 1 1, by simp⟩
  let b22 : h1 := ⟨E4 2 2, by simp⟩
  let b33 : h1 := ⟨E4 3 3, by simp⟩
  let b03 : h1 := ⟨E4 0 3, by simp⟩
  let b13 : h1 := ⟨E4 1 3, by simp⟩
  let b20 : h1 := ⟨E4 2 0, by simp⟩
  let b21 : h1 := ⟨E4 2 1, by simp⟩
  let b23 : h1 := ⟨E4 2 3, by simp⟩
  have hx : x = x.1 0 0 • b00 + x.1 1 1 • b11 + x.1 2 2 • b22 + x.1 3 3 • b33 +
      x.1 0 3 • b03 + x.1 1 3 • b13 + x.1 2 0 • b20 + x.1 2 1 • b21 + x.1 2 3 • b23 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [b00, b11, b22, b33, b03, b13, b20, b21, b23, E4_apply,
        h01, h02, h10, h12, h30, h31, h32]
  rw [hx]
  simp only [rhoSubChi_add, rhoSubChi_smul]
  have csmul_mem {P : WeylAlgebra ℂ (Fin 4)} (c : ℂ) (hP : P ∈ idealI1N2 l) :
      c • P ∈ idealI1N2 l := by
    rw [← algebraMap_smul (WeylAlgebra ℂ (Fin 4)) c P]
    exact (idealI1N2 l).smul_mem _ hP
  have hD2 : WeylAlgebra.D ℂ 2 ∈ idealI1N2 l := by
    rw [idealI1N2_def]; exact Submodule.subset_span (by simp)
  have hX3 : WeylAlgebra.X ℂ 3 ∈ idealI1N2 l := by
    rw [idealI1N2_def]; exact Submodule.subset_span (by simp)
  repeat' apply add_mem
  · apply csmul_mem
    have hb : rhoSubChi 4 (charChiLN2 l) b00 =
        -(WeylAlgebra.X ℂ 0 * WeylAlgebra.D ℂ 0 - (l : ℂ) • 1) := by
      simp only [rhoSubChi_def, b00, vecFieldLieHom_E4, (charChiLN2_diag l).1, map_neg,
        Algebra.algebraMap_eq_smul_one]
      abel
    rw [hb, neg_mem_iff, idealI1N2_def]
    exact Submodule.subset_span (by simp)
  · apply csmul_mem
    have hb : rhoSubChi 4 (charChiLN2 l) b11 =
        -(WeylAlgebra.X ℂ 1 * WeylAlgebra.D ℂ 1 + ((l + 1 : ℕ) : ℂ) • 1) := by
      simp only [rhoSubChi_def, b11, vecFieldLieHom_E4, (charChiLN2_diag l).2.1,
        Algebra.algebraMap_eq_smul_one, Nat.cast_add, Nat.cast_one]
      abel
    rw [hb, neg_mem_iff, idealI1N2_def]
    exact Submodule.subset_span (by simp)
  · apply csmul_mem
    have hb : rhoSubChi 4 (charChiLN2 l) b22 = -(WeylAlgebra.X ℂ 2 * WeylAlgebra.D ℂ 2) := by
      simp [rhoSubChi_def, b22, (charChiLN2_diag l).2.2.1]
    rw [hb, neg_mem_iff]; exact (idealI1N2 l).smul_mem _ hD2
  · apply csmul_mem
    have hb : rhoSubChi 4 (charChiLN2 l) b33 = -(WeylAlgebra.D ℂ 3 * WeylAlgebra.X ℂ 3) := by
      simp only [rhoSubChi_def, b33, vecFieldLieHom_E4, (charChiLN2_diag l).2.2.2, map_one,
        WeylAlgebra.D_mul_X_self]
      abel
    rw [hb, neg_mem_iff]; exact (idealI1N2 l).smul_mem _ hX3
  · apply csmul_mem
    have hb : rhoSubChi 4 (charChiLN2 l) b03 = -(WeylAlgebra.D ℂ 0 * WeylAlgebra.X ℂ 3) := by
      simp [rhoSubChi_def, b03, WeylAlgebra.D_mul_X_of_ne (by decide : (0 : Fin 4) ≠ 3)]
    rw [hb, neg_mem_iff]; exact (idealI1N2 l).smul_mem _ hX3
  · apply csmul_mem
    have hb : rhoSubChi 4 (charChiLN2 l) b13 = -(WeylAlgebra.D ℂ 1 * WeylAlgebra.X ℂ 3) := by
      simp [rhoSubChi_def, b13, WeylAlgebra.D_mul_X_of_ne (by decide : (1 : Fin 4) ≠ 3)]
    rw [hb, neg_mem_iff]; exact (idealI1N2 l).smul_mem _ hX3
  · apply csmul_mem
    have hb : rhoSubChi 4 (charChiLN2 l) b20 = -(WeylAlgebra.X ℂ 0 * WeylAlgebra.D ℂ 2) := by
      simp [rhoSubChi_def, b20]
    rw [hb, neg_mem_iff]; exact (idealI1N2 l).smul_mem _ hD2
  · apply csmul_mem
    have hb : rhoSubChi 4 (charChiLN2 l) b21 = -(WeylAlgebra.X ℂ 1 * WeylAlgebra.D ℂ 2) := by
      simp [rhoSubChi_def, b21]
    rw [hb, neg_mem_iff]; exact (idealI1N2 l).smul_mem _ hD2
  · apply csmul_mem
    have hb : rhoSubChi 4 (charChiLN2 l) b23 = -(WeylAlgebra.X ℂ 3 * WeylAlgebra.D ℂ 2) := by
      simp [rhoSubChi_def, b23]
    rw [hb, neg_mem_iff]; exact (idealI1N2 l).smul_mem _ hD2

/-- $(\rho - \chi)(\mathfrak{h}_3) \subseteq (\rho - \chi_l)(\mathfrak{h}_1)$ for every
$l \in \mathbb{N}$. -/
theorem range_rhoSubChi_charChiN2_subset_range_charChiLN2 (l : ℕ) :
    Set.range (rhoSubChi 4 charChiN2) ⊆ Set.range (rhoSubChi 4 (charChiLN2 l)) := by
  rintro _ ⟨x, rfl⟩
  refine ⟨LieSubalgebra.inclusion h3_le_h1 x, ?_⟩
  have hχ : charChiLN2 l (LieSubalgebra.inclusion h3_le_h1 x) = charChiN2 x := by
    rw [← LieHom.comp_apply, charChiLN2_comp_inclusion]
  simp [rhoSubChi_def, hχ]

/-- Set-level inclusion $\mathcal{I}_3 \subseteq \mathcal{I}_{1l}$ ($l \in \mathbb{N}$). -/
theorem coe_idealI3N2_subset_idealI1N2 (l : ℕ) :
    (idealI3N2 : Set (WeylAlgebra ℂ (Fin 4))) ⊆ (idealI1N2 l : Set (WeylAlgebra ℂ (Fin 4))) := by
  exact idealI3N2_le_idealI1N2 l

/-- Full commutative square of subset inclusions relating $(\rho - \chi)(\mathfrak{h}_3)$,
$(\rho - \chi_l)(\mathfrak{h}_1)$, $\mathcal{I}_3$, and $\mathcal{I}_{1l}$. -/
theorem diagram_inclusions_n2 (l : ℕ) :
    Set.range (rhoSubChi 4 charChiN2) ⊆ (idealI3N2 : Set (WeylAlgebra ℂ (Fin 4))) ∧
      Set.range (rhoSubChi 4 (charChiLN2 l)) ⊆ (idealI1N2 l : Set (WeylAlgebra ℂ (Fin 4))) ∧
      Set.range (rhoSubChi 4 charChiN2) ⊆ Set.range (rhoSubChi 4 (charChiLN2 l)) ∧
      (idealI3N2 : Set (WeylAlgebra ℂ (Fin 4))) ⊆
        (idealI1N2 l : Set (WeylAlgebra ℂ (Fin 4))) := by
  exact ⟨range_rhoSubChi_charChiN2_subset_idealI3N2,
    range_rhoSubChi_charChiLN2_subset_idealI1N2 l,
    range_rhoSubChi_charChiN2_subset_range_charChiLN2 l,
    coe_idealI3N2_subset_idealI1N2 l⟩

/-! ### Enveloping algebra homomorphism $\tilde{\rho} : U(\mathfrak{gl}(4)) \to \mathcal{D}$ -/

/-- Associative $\mathbb{C}$-algebra homomorphism
$\tilde{\rho} : U(\mathfrak{gl}(4, \mathbb{C})) \to \mathcal{D}$ lifted from
`vecFieldLieHom 4`. -/
noncomputable def envelopingRho4 :
    UniversalEnvelopingAlgebra ℂ (Matrix (Fin 4) (Fin 4) ℂ) →ₐ[ℂ] WeylAlgebra ℂ (Fin 4) :=
  UniversalEnvelopingAlgebra.lift ℂ (vecFieldLieHom 4)

/-- Unfolding of `envelopingRho4`. -/
theorem envelopingRho4_def :
    envelopingRho4 = UniversalEnvelopingAlgebra.lift ℂ (vecFieldLieHom 4) := by
  rfl

/-- Evaluation of `envelopingRho4` on the canonical Lie algebra inclusion `ι ℂ A`. -/
theorem envelopingRho4_ι (A : Matrix (Fin 4) (Fin 4) ℂ) :
    envelopingRho4 (UniversalEnvelopingAlgebra.ι ℂ A) = vecFieldLieHom 4 A := by
  simp [envelopingRho4_def]

/-- The Euler differential operator $\sum_{i=1}^4 z_i \partial_i$ in `WeylAlgebra ℂ (Fin 4)`. -/
noncomputable def eulerOp4 : WeylAlgebra ℂ (Fin 4) :=
  ∑ i : Fin 4, WeylAlgebra.X ℂ i * WeylAlgebra.D ℂ i

/-- Unfolding of `eulerOp4`. -/
theorem eulerOp4_def :
    eulerOp4 = ∑ i : Fin 4, WeylAlgebra.X ℂ i * WeylAlgebra.D ℂ i := by
  rfl

private lemma assoc_lie_mul_left (a b c : WeylAlgebra ℂ (Fin 4)) :
    ⁅a * b, c⁆ = a * ⁅b, c⁆ + ⁅a, c⁆ * b := by
  change a * b * c - c * (a * b) = a * (b * c - c * b) + (a * c - c * a) * b
  simp only [mul_sub, sub_mul, mul_assoc]
  abel

private lemma lie_X_eulerOp4 (j : Fin 4) :
    ⁅WeylAlgebra.X ℂ j, eulerOp4⁆ = -WeylAlgebra.X ℂ j := by
  rw [eulerOp4_def, lie_sum]
  have hterm (k : Fin 4) :
      ⁅WeylAlgebra.X ℂ j, WeylAlgebra.X ℂ k * WeylAlgebra.D ℂ k⁆ =
        if j = k then -WeylAlgebra.X ℂ j else 0 := by
    change WeylAlgebra.X ℂ j * (WeylAlgebra.X ℂ k * WeylAlgebra.D ℂ k) -
      WeylAlgebra.X ℂ k * WeylAlgebra.D ℂ k * WeylAlgebra.X ℂ j = _
    by_cases hjk : j = k
    · subst hjk
      rw [mul_assoc, WeylAlgebra.D_mul_X_self, mul_add, mul_one, ← mul_assoc]
      simp only [↓reduceIte]; abel
    · rw [mul_assoc, WeylAlgebra.D_mul_X_of_ne (Ne.symm hjk), ← mul_assoc, ← mul_assoc,
        WeylAlgebra.X_mul_X j k, sub_self,
        ite_eq_right_iff.mpr fun h ↦ absurd h hjk]
  simp_rw [hterm]
  rw [Finset.sum_eq_single j
    (fun k _ hkj ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm hkj)
    (fun hnot ↦ absurd (Finset.mem_univ j) hnot)]
  simp

private lemma lie_D_eulerOp4 (i : Fin 4) :
    ⁅WeylAlgebra.D ℂ i, eulerOp4⁆ = WeylAlgebra.D ℂ i := by
  rw [eulerOp4_def, lie_sum]
  have hterm (k : Fin 4) :
      ⁅WeylAlgebra.D ℂ i, WeylAlgebra.X ℂ k * WeylAlgebra.D ℂ k⁆ =
        if i = k then WeylAlgebra.D ℂ i else 0 := by
    change WeylAlgebra.D ℂ i * (WeylAlgebra.X ℂ k * WeylAlgebra.D ℂ k) -
      WeylAlgebra.X ℂ k * WeylAlgebra.D ℂ k * WeylAlgebra.D ℂ i = _
    by_cases hik : i = k
    · subst hik
      rw [← mul_assoc, WeylAlgebra.D_mul_X_self, add_mul, one_mul]
      simp only [↓reduceIte]; abel
    · rw [← mul_assoc, WeylAlgebra.D_mul_X_of_ne hik, mul_assoc, WeylAlgebra.D_mul_D i k,
        ← mul_assoc, sub_self, ite_eq_right_iff.mpr fun h ↦ absurd h hik]
  simp_rw [hterm]
  rw [Finset.sum_eq_single i
    (fun k _ hki ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm hki)
    (fun hnot ↦ absurd (Finset.mem_univ i) hnot)]
  simp

private lemma lie_XMonomial_eulerOp4 (α : Fin 4 →₀ ℕ) :
    ⁅WeylAlgebra.XMonomial ℂ α, eulerOp4⁆ =
      -((α.sum fun _ d ↦ d : ℕ) : ℂ) • WeylAlgebra.XMonomial ℂ α := by
  induction α using Finsupp.induction with
  | zero =>
    rw [WeylAlgebra.XMonomial_zero, Finsupp.sum_zero_index, Nat.cast_zero, neg_zero, zero_smul]
    change (1 : WeylAlgebra ℂ (Fin 4)) * eulerOp4 - eulerOp4 * 1 = 0
    simp
  | single_add j d β hj hd ih =>
    have hpow : ∀ n : ℕ, ⁅WeylAlgebra.X ℂ j ^ n, eulerOp4⁆ =
        -(n : ℂ) • WeylAlgebra.X ℂ j ^ n := by
      intro n
      induction n with
      | zero =>
        rw [pow_zero, Nat.cast_zero, neg_zero, zero_smul]
        change (1 : WeylAlgebra ℂ (Fin 4)) * eulerOp4 - eulerOp4 * 1 = 0
        simp
      | succ n ihn =>
        rw [pow_succ, assoc_lie_mul_left, lie_X_eulerOp4, ihn, mul_neg, smul_mul_assoc,
          ← pow_succ, Nat.cast_add, Nat.cast_one]
        module
    have hsum : (Finsupp.single j d + β).sum (fun _ n ↦ n) = d + β.sum fun _ n ↦ n := by
      rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl]
    rw [hsum, WeylAlgebra.XMonomial_add, WeylAlgebra.XMonomial_single, assoc_lie_mul_left,
      ih, hpow d, mul_smul_comm, smul_mul_assoc, Nat.cast_add]
    module

private lemma lie_DMonomial_eulerOp4 (β : Fin 4 →₀ ℕ) :
    ⁅WeylAlgebra.DMonomial ℂ β, eulerOp4⁆ =
      ((β.sum fun _ d ↦ d : ℕ) : ℂ) • WeylAlgebra.DMonomial ℂ β := by
  induction β using Finsupp.induction with
  | zero =>
    rw [WeylAlgebra.DMonomial_zero, Finsupp.sum_zero_index, Nat.cast_zero, zero_smul]
    change (1 : WeylAlgebra ℂ (Fin 4)) * eulerOp4 - eulerOp4 * 1 = 0
    simp
  | single_add i d γ hi hd ih =>
    have hpow : ∀ n : ℕ, ⁅WeylAlgebra.D ℂ i ^ n, eulerOp4⁆ =
        (n : ℂ) • WeylAlgebra.D ℂ i ^ n := by
      intro n
      induction n with
      | zero =>
        rw [pow_zero, Nat.cast_zero, zero_smul]
        change (1 : WeylAlgebra ℂ (Fin 4)) * eulerOp4 - eulerOp4 * 1 = 0
        simp
      | succ n ihn =>
        rw [pow_succ, assoc_lie_mul_left, lie_D_eulerOp4, ihn, smul_mul_assoc, ← pow_succ,
          Nat.cast_add, Nat.cast_one]
        module
    have hsum : (Finsupp.single i d + γ).sum (fun _ n ↦ n) = d + γ.sum fun _ n ↦ n := by
      rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl]
    rw [hsum, WeylAlgebra.DMonomial_add, WeylAlgebra.DMonomial_single, assoc_lie_mul_left,
      ih, hpow d, mul_smul_comm, smul_mul_assoc, Nat.cast_add]
    module

private lemma lie_pbwBasis_eulerOp4 (p : (Fin 4 →₀ ℕ) × (Fin 4 →₀ ℕ)) :
    ⁅WeylAlgebra.pbwBasis ℂ (Fin 4) p, eulerOp4⁆ =
      (((p.2.sum fun _ d ↦ d : ℕ) : ℂ) - ((p.1.sum fun _ d ↦ d : ℕ) : ℂ)) •
        WeylAlgebra.pbwBasis ℂ (Fin 4) p := by
  rw [WeylAlgebra.pbwBasis_apply, assoc_lie_mul_left, lie_DMonomial_eulerOp4,
    lie_XMonomial_eulerOp4, mul_smul_comm, smul_mul_assoc]
  module

private lemma pbwBasis_mem_range_envelopingRho4_of_eq_sum :
    ∀ (k : ℕ) (α β : Fin 4 →₀ ℕ),
      (α.sum fun _ d ↦ d) = k → (β.sum fun _ d ↦ d) = k →
      WeylAlgebra.XMonomial ℂ α * WeylAlgebra.DMonomial ℂ β ∈ envelopingRho4.range
  | 0, α, β, hα, hβ => by
      have hα0 : α = 0 := by
        ext j
        simp only [Finsupp.coe_zero, Pi.zero_apply]
        by_contra hne
        have hmem : j ∈ α.support := Finsupp.mem_support_iff.mpr hne
        have hle : α j ≤ 0 :=
          hα ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem
        omega
      have hβ0 : β = 0 := by
        ext i
        simp only [Finsupp.coe_zero, Pi.zero_apply]
        by_contra hne
        have hmem : i ∈ β.support := Finsupp.mem_support_iff.mpr hne
        have hle : β i ≤ 0 :=
          hβ ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem
        omega
      rw [hα0, hβ0, WeylAlgebra.XMonomial_zero, WeylAlgebra.DMonomial_zero, mul_one]
      exact envelopingRho4.range.one_mem
  | k + 1, α, β, hα, hβ => by
      have hexα : ∃ j : Fin 4, α j ≠ 0 := by
        by_contra hall; push Not at hall
        have : α = 0 := Finsupp.ext hall
        subst this; simp at hα
      have hexβ : ∃ i : Fin 4, β i ≠ 0 := by
        by_contra hall; push Not at hall
        have : β = 0 := Finsupp.ext hall
        subst this; simp at hβ
      rcases hexα with ⟨j, hj⟩
      rcases hexβ with ⟨i₀, hi₀⟩
      have hle_j : Finsupp.single j 1 ≤ α := fun u ↦ by
        by_cases huj : u = j
        · subst huj; simp; omega
        · simp [Finsupp.single_eq_of_ne huj]
      have hle_i₀ : Finsupp.single i₀ 1 ≤ β := fun u ↦ by
        by_cases hui : u = i₀
        · subst hui; simp; omega
        · simp [Finsupp.single_eq_of_ne hui]
      set α₁ := α - Finsupp.single j 1
      set β₁ := β - Finsupp.single i₀ 1
      have hα_split : α = Finsupp.single j 1 + α₁ := by
        rw [add_comm]; exact (tsub_add_cancel_of_le hle_j).symm
      have hβ_split : β = Finsupp.single i₀ 1 + β₁ := by
        rw [add_comm]; exact (tsub_add_cancel_of_le hle_i₀).symm
      have hsum_α₁ : (α₁.sum fun _ d ↦ d) = k := by
        have h := hα
        rw [hα_split, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
          Finsupp.sum_single_index rfl] at h
        omega
      have hsum_β₁ : (β₁.sum fun _ d ↦ d) = k := by
        have h := hβ
        rw [hβ_split, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
          Finsupp.sum_single_index rfl] at h
        omega
      have hXD_mem : WeylAlgebra.X ℂ j * WeylAlgebra.D ℂ i₀ ∈ envelopingRho4.range :=
        ⟨-UniversalEnvelopingAlgebra.ι ℂ (E4 i₀ j), by
          change envelopingRho4 (-UniversalEnvelopingAlgebra.ι ℂ (E4 i₀ j)) = _
          rw [map_neg envelopingRho4, envelopingRho4_ι, vecFieldLieHom_E4, neg_neg]⟩
      have hih1 : WeylAlgebra.XMonomial ℂ α₁ * WeylAlgebra.DMonomial ℂ β₁ ∈
          envelopingRho4.range :=
        pbwBasis_mem_range_envelopingRho4_of_eq_sum k α₁ β₁ hsum_α₁ hsum_β₁
      have hprod_mem : (WeylAlgebra.X ℂ j * WeylAlgebra.D ℂ i₀) *
          (WeylAlgebra.XMonomial ℂ α₁ * WeylAlgebra.DMonomial ℂ β₁) ∈ envelopingRho4.range :=
        envelopingRho4.range.mul_mem hXD_mem hih1
      have hcomm_step : WeylAlgebra.D ℂ i₀ * WeylAlgebra.XMonomial ℂ α₁ =
          WeylAlgebra.XMonomial ℂ α₁ * WeylAlgebra.D ℂ i₀ +
            (α₁ i₀ : ℂ) • WeylAlgebra.XMonomial ℂ (α₁ - Finsupp.single i₀ 1) := by
        have hmon : WeylAlgebra.XMonomial ℂ α₁ =
            WeylAlgebra.ofMvPolynomialX ℂ (Fin 4) (MvPolynomial.monomial α₁ 1) := by
          simp [WeylAlgebra.ofMvPolynomialX_monomial]
        rw [hmon, WeylAlgebra.D_mul_ofMvPolynomialX, MvPolynomial.pderiv_monomial, one_mul,
          show (MvPolynomial.monomial (α₁ - Finsupp.single i₀ 1)) (α₁ i₀ : ℂ) =
              (α₁ i₀ : ℂ) • MvPolynomial.monomial (α₁ - Finsupp.single i₀ 1) 1 from by
            simp [MvPolynomial.smul_monomial],
          map_smul]
        simp only [WeylAlgebra.ofMvPolynomialX_monomial, one_smul]
      have hexpand : (WeylAlgebra.X ℂ j * WeylAlgebra.D ℂ i₀) *
          (WeylAlgebra.XMonomial ℂ α₁ * WeylAlgebra.DMonomial ℂ β₁) =
          WeylAlgebra.XMonomial ℂ α * WeylAlgebra.DMonomial ℂ β +
            (α₁ i₀ : ℂ) • (WeylAlgebra.XMonomial ℂ
              (Finsupp.single j 1 + (α₁ - Finsupp.single i₀ 1)) *
              WeylAlgebra.DMonomial ℂ β₁) := by
        calc
          (WeylAlgebra.X ℂ j * WeylAlgebra.D ℂ i₀) *
              (WeylAlgebra.XMonomial ℂ α₁ * WeylAlgebra.DMonomial ℂ β₁)
            = WeylAlgebra.X ℂ j * (WeylAlgebra.D ℂ i₀ * WeylAlgebra.XMonomial ℂ α₁) *
                WeylAlgebra.DMonomial ℂ β₁ := by simp only [mul_assoc]
          _ = (WeylAlgebra.X ℂ j * WeylAlgebra.XMonomial ℂ α₁) *
                (WeylAlgebra.D ℂ i₀ * WeylAlgebra.DMonomial ℂ β₁) +
                (α₁ i₀ : ℂ) • ((WeylAlgebra.X ℂ j *
                  WeylAlgebra.XMonomial ℂ (α₁ - Finsupp.single i₀ 1)) *
                  WeylAlgebra.DMonomial ℂ β₁) := by
                rw [hcomm_step, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
                simp only [mul_assoc]
          _ = WeylAlgebra.XMonomial ℂ α * WeylAlgebra.DMonomial ℂ β +
                (α₁ i₀ : ℂ) • (WeylAlgebra.XMonomial ℂ
                  (Finsupp.single j 1 + (α₁ - Finsupp.single i₀ 1)) *
                  WeylAlgebra.DMonomial ℂ β₁) := by
                rw [hα_split, hβ_split]
                simp only [WeylAlgebra.XMonomial_add, WeylAlgebra.XMonomial_single_one,
                  WeylAlgebra.DMonomial_add, WeylAlgebra.DMonomial_single_one]
      by_cases hα₁_zero : α₁ i₀ = 0
      · rw [hexpand, hα₁_zero, Nat.cast_zero, zero_smul, add_zero] at hprod_mem
        exact hprod_mem
      · have hle_α₁ : Finsupp.single i₀ 1 ≤ α₁ := fun u ↦ by
          by_cases hui : u = i₀
          · subst hui; simp; omega
          · simp [Finsupp.single_eq_of_ne hui]
        have hsum_α₂ :
            ((Finsupp.single j 1 + (α₁ - Finsupp.single i₀ 1)).sum fun _ d ↦ d) = k := by
          have hsub_eq : α₁ = Finsupp.single i₀ 1 + (α₁ - Finsupp.single i₀ 1) := by
            rw [add_comm]; exact (tsub_add_cancel_of_le hle_α₁).symm
          have h1 := hsum_α₁
          rw [hsub_eq, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
            Finsupp.sum_single_index rfl] at h1
          rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
            Finsupp.sum_single_index rfl]
          omega
        have hih2 : WeylAlgebra.XMonomial ℂ (Finsupp.single j 1 + (α₁ - Finsupp.single i₀ 1)) *
            WeylAlgebra.DMonomial ℂ β₁ ∈ envelopingRho4.range :=
          pbwBasis_mem_range_envelopingRho4_of_eq_sum k _ β₁ hsum_α₂ hsum_β₁
        have hsmul_mem : (α₁ i₀ : ℂ) •
            (WeylAlgebra.XMonomial ℂ (Finsupp.single j 1 + (α₁ - Finsupp.single i₀ 1)) *
              WeylAlgebra.DMonomial ℂ β₁) ∈ envelopingRho4.range :=
          envelopingRho4.range.toSubmodule.smul_mem _ hih2
        rw [hexpand] at hprod_mem
        simpa [add_sub_cancel_right] using
          envelopingRho4.range.toSubmodule.sub_mem hprod_mem hsmul_mem

/-- The associative algebra homomorphism $\tilde{\rho} : U(\mathfrak{gl}(4, \mathbb{C})) \to
\mathcal{D}$ maps surjectively onto the centralizer
$\{P \in \mathcal{D} \mid [P, \sum_{i=1}^4 z_i \partial_i] = 0\}$ of homogeneous degree-zero
differential operators. -/
theorem range_envelopingRho4 :
    Set.range envelopingRho4 = {P : WeylAlgebra ℂ (Fin 4) | ⁅P, eulerOp4⁆ = 0} := by
  ext P
  simp only [Set.mem_ofPred_eq]
  refine ⟨?_, fun hcomm ↦ ?_⟩
  · rintro ⟨u, rfl⟩
    let C : Subalgebra ℂ (WeylAlgebra ℂ (Fin 4)) :=
      { carrier := {Q : WeylAlgebra ℂ (Fin 4) | ⁅Q, eulerOp4⁆ = 0}
        mul_mem' := fun {a b} ha hb ↦ by
          change ⁅a * b, eulerOp4⁆ = 0
          rw [assoc_lie_mul_left, ha, hb, mul_zero, zero_mul, add_zero]
        one_mem' := by change 1 * eulerOp4 - eulerOp4 * 1 = 0; simp
        add_mem' := fun {a b} ha hb ↦ by
          change ⁅a + b, eulerOp4⁆ = 0
          rw [add_lie, ha, hb, add_zero]
        zero_mem' := by change ⁅(0 : WeylAlgebra ℂ (Fin 4)), eulerOp4⁆ = 0; simp
        algebraMap_mem' := fun r ↦ by
          change algebraMap ℂ _ r * eulerOp4 - eulerOp4 * algebraMap ℂ _ r = 0
          rw [Algebra.commutes, sub_self] }
    have hgen : ∀ A : Matrix (Fin 4) (Fin 4) ℂ, vecFieldLieHom 4 A ∈ C := by
      intro A
      change ⁅vecFieldLieHom 4 A, eulerOp4⁆ = 0
      rw [vecFieldLieHom_apply, neg_lie, sum_lie]
      simp only [sum_lie, smul_lie]
      have hij (i j : Fin 4) : ⁅WeylAlgebra.X ℂ j * WeylAlgebra.D ℂ i, eulerOp4⁆ = 0 := by
        rw [assoc_lie_mul_left, lie_D_eulerOp4, lie_X_eulerOp4, neg_mul, add_neg_cancel]
      simp [hij]
    let φC : Matrix (Fin 4) (Fin 4) ℂ →ₗ⁅ℂ⁆ C :=
      { toFun := fun A ↦ ⟨vecFieldLieHom 4 A, hgen A⟩
        map_add' := fun A B ↦ Subtype.ext (map_add _ A B)
        map_smul' := fun r A ↦ Subtype.ext (map_smul _ r A)
        map_lie' := fun {A B} ↦ Subtype.ext ((vecFieldLieHom 4).map_lie' (x := A) (y := B)) }
    have hcomp : C.val.comp (UniversalEnvelopingAlgebra.lift ℂ φC) = envelopingRho4 := by
      apply UniversalEnvelopingAlgebra.hom_ext
      refine LieHom.ext fun A ↦ ?_
      change C.val (UniversalEnvelopingAlgebra.lift ℂ φC (UniversalEnvelopingAlgebra.ι ℂ A)) =
        envelopingRho4 (UniversalEnvelopingAlgebra.ι ℂ A)
      rw [UniversalEnvelopingAlgebra.lift_ι_apply, envelopingRho4_ι]
      rfl
    rw [← hcomp, AlgHom.comp_apply]
    exact (UniversalEnvelopingAlgebra.lift ℂ φC u).2
  · change P ∈ (envelopingRho4.range : Set _)
    set b := WeylAlgebra.pbwBasis ℂ (Fin 4)
    have hrepr : P = ∑ p ∈ (b.repr P).support, (b.repr P p) • b p := by
      simpa [Finsupp.linearCombination_apply, Finsupp.sum] using (b.linearCombination_repr P).symm
    have hlie_sum : ⁅P, eulerOp4⁆ =
        ∑ p ∈ (b.repr P).support,
          ((b.repr P p) * (((p.2.sum fun _ d ↦ d : ℕ) : ℂ) -
            ((p.1.sum fun _ d ↦ d : ℕ) : ℂ))) • b p := by
      conv_lhs => rw [hrepr]
      rw [sum_lie]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [smul_lie, lie_pbwBasis_eulerOp4, smul_smul]
    rw [hrepr]
    refine envelopingRho4.range.toSubmodule.sum_mem fun p hp ↦ ?_
    have hcoeff0 : b.repr ⁅P, eulerOp4⁆ p = 0 := by rw [hcomm]; simp
    rw [hlie_sum, map_sum, Finset.sum_apply'] at hcoeff0
    simp only [map_smul, b.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one] at hcoeff0
    rw [Finset.sum_eq_single p
      (fun q _ hqp ↦ by simp [Finsupp.single_eq_of_ne (Ne.symm hqp)])
      (fun hnot ↦ absurd hp hnot), Finsupp.single_eq_same] at hcoeff0
    have hdegC : ((p.2.sum fun _ d ↦ d : ℕ) : ℂ) - ((p.1.sum fun _ d ↦ d : ℕ) : ℂ) = 0 :=
      (mul_eq_zero.mp hcoeff0).resolve_left (Finsupp.mem_support_iff.mp hp)
    have hdeg_eq : (p.1.sum fun _ d ↦ d) = (p.2.sum fun _ d ↦ d) :=
      Nat.cast_injective (sub_eq_zero.mp hdegC).symm
    rw [WeylAlgebra.pbwBasis_apply]
    exact envelopingRho4.range.toSubmodule.smul_mem _
      (pbwBasis_mem_range_envelopingRho4_of_eq_sum _ p.1 p.2 rfl hdeg_eq.symm)

/-- Degree-two element $E_{14} E_{32} - E_{12} E_{34} \in U(\mathfrak{gl}(4, \mathbb{C}))$
witnessing the non-injectivity of `envelopingRho4`. -/
noncomputable def kernelWitnessU4 :
    UniversalEnvelopingAlgebra ℂ (Matrix (Fin 4) (Fin 4) ℂ) :=
  UniversalEnvelopingAlgebra.ι ℂ (E4 0 3) * UniversalEnvelopingAlgebra.ι ℂ (E4 2 1) -
    UniversalEnvelopingAlgebra.ι ℂ (E4 0 1) * UniversalEnvelopingAlgebra.ι ℂ (E4 2 3)

/-- Unfolding of `kernelWitnessU4`. -/
theorem kernelWitnessU4_def :
    kernelWitnessU4 =
      UniversalEnvelopingAlgebra.ι ℂ (E4 0 3) * UniversalEnvelopingAlgebra.ι ℂ (E4 2 1) -
        UniversalEnvelopingAlgebra.ι ℂ (E4 0 1) * UniversalEnvelopingAlgebra.ι ℂ (E4 2 3) := by
  rfl

/-- `kernelWitnessU4` belongs to the kernel of `envelopingRho4`. -/
theorem envelopingRho4_kernelWitnessU4 : envelopingRho4 kernelWitnessU4 = 0 := by
  rw [kernelWitnessU4_def, map_sub, map_mul, map_mul]
  simp only [envelopingRho4_ι, vecFieldLieHom_E4, neg_mul_neg]
  have h1 : WeylAlgebra.X ℂ (3 : Fin 4) * WeylAlgebra.D ℂ 0 *
        (WeylAlgebra.X ℂ 1 * WeylAlgebra.D ℂ 2) =
      (WeylAlgebra.X ℂ 1 * WeylAlgebra.X ℂ 3) * (WeylAlgebra.D ℂ 0 * WeylAlgebra.D ℂ 2) := by
    have hd : WeylAlgebra.D ℂ (0 : Fin 4) * WeylAlgebra.X ℂ 1 =
        WeylAlgebra.X ℂ 1 * WeylAlgebra.D ℂ 0 := WeylAlgebra.D_mul_X_of_ne (by decide)
    rw [mul_assoc (WeylAlgebra.X ℂ 3), ← mul_assoc (WeylAlgebra.D ℂ 0), hd,
      ← mul_assoc (WeylAlgebra.X ℂ 3), ← mul_assoc (WeylAlgebra.X ℂ 3),
      WeylAlgebra.X_mul_X 3 1, mul_assoc]
  have h2 : WeylAlgebra.X ℂ (1 : Fin 4) * WeylAlgebra.D ℂ 0 *
        (WeylAlgebra.X ℂ 3 * WeylAlgebra.D ℂ 2) =
      (WeylAlgebra.X ℂ 1 * WeylAlgebra.X ℂ 3) * (WeylAlgebra.D ℂ 0 * WeylAlgebra.D ℂ 2) := by
    have hd : WeylAlgebra.D ℂ (0 : Fin 4) * WeylAlgebra.X ℂ 3 =
        WeylAlgebra.X ℂ 3 * WeylAlgebra.D ℂ 0 := WeylAlgebra.D_mul_X_of_ne (by decide)
    rw [mul_assoc (WeylAlgebra.X ℂ 1), ← mul_assoc (WeylAlgebra.D ℂ 0), hd,
      mul_assoc (WeylAlgebra.X ℂ 3), ← mul_assoc (WeylAlgebra.X ℂ 1)]
  rw [h1, h2, sub_self]

private def tensorSquareLieHom4 :
    Matrix (Fin 4) (Fin 4) ℂ →ₗ⁅ℂ⁆ Module.End ℂ (Matrix (Fin 4) (Fin 4) ℂ) where
  toFun A :=
    { toFun := fun X ↦ A * X + X * A.transpose
      map_add' := fun X Y ↦ by simp only [Matrix.mul_add, Matrix.add_mul]; abel
      map_smul' := fun r X ↦ by simp [smul_add] }
  map_add' A B := by
    ext X i j
    simp [Matrix.add_mul, Matrix.mul_add, Matrix.transpose_add]
    ring
  map_smul' r A := by
    ext X i j
    simp [Matrix.transpose_smul]
    ring
  map_lie' {A B} := by
    apply LinearMap.ext
    intro X
    change (A * B - B * A) * X + X * (A * B - B * A).transpose =
      (A * (B * X + X * B.transpose) + (B * X + X * B.transpose) * A.transpose) -
        (B * (A * X + X * A.transpose) + (A * X + X * A.transpose) * B.transpose)
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_add, Matrix.add_mul,
      Matrix.transpose_sub, Matrix.transpose_mul, Matrix.mul_assoc]
    abel

/-- The element $E_{14} E_{32} - E_{12} E_{34}$ (`kernelWitnessU4`) is nonzero in
$U(\mathfrak{gl}(4, \mathbb{C}))$. -/
theorem kernelWitnessU4_ne_zero : kernelWitnessU4 ≠ 0 := by
  intro h0
  let ρT := UniversalEnvelopingAlgebra.lift ℂ tensorSquareLieHom4
  have hact0 := congrArg (fun f : Module.End ℂ (Matrix (Fin 4) (Fin 4) ℂ) ↦
    (f (E4 3 1 - E4 1 3)) 0 2) (congrArg ρT h0)
  rw [map_zero, LinearMap.zero_apply, Matrix.zero_apply] at hact0
  have htranspose_E4 (i j : Fin 4) : (E4 i j).transpose = E4 j i := by
    ext a b
    simp [Matrix.transpose_apply, E4_apply, and_comm]
  have heval : (ρT kernelWitnessU4 (E4 3 1 - E4 1 3)) 0 2 = 2 := by
    rw [kernelWitnessU4_def, map_sub ρT, map_mul ρT, map_mul ρT]
    simp only [ρT]
    change ((UniversalEnvelopingAlgebra.lift ℂ tensorSquareLieHom4
        (UniversalEnvelopingAlgebra.ι ℂ (E4 0 3)) *
      UniversalEnvelopingAlgebra.lift ℂ tensorSquareLieHom4
        (UniversalEnvelopingAlgebra.ι ℂ (E4 2 1)) -
      UniversalEnvelopingAlgebra.lift ℂ tensorSquareLieHom4
        (UniversalEnvelopingAlgebra.ι ℂ (E4 0 1)) *
      UniversalEnvelopingAlgebra.lift ℂ tensorSquareLieHom4
        (UniversalEnvelopingAlgebra.ι ℂ (E4 2 3))) (E4 3 1 - E4 1 3)) 0 2 = 2
    rw [UniversalEnvelopingAlgebra.lift_ι_apply, UniversalEnvelopingAlgebra.lift_ι_apply,
      UniversalEnvelopingAlgebra.lift_ι_apply, UniversalEnvelopingAlgebra.lift_ι_apply]
    simp only [LinearMap.sub_apply, mul_apply_eq_comp,
      tensorSquareLieHom4, LieHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      htranspose_E4, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul]
    have h13 : (1 : Fin 4) ≠ 3 := by decide
    have h31 : (3 : Fin 4) ≠ 1 := by decide
    have h02 : (0 : Fin 4) ≠ 2 := by decide
    simp only [E4_mul_E4, h13, h31, ↓reduceIte, Matrix.mul_zero, Matrix.zero_mul,
      sub_zero, zero_sub, Matrix.sub_apply, Matrix.add_apply,
      Matrix.neg_apply, E4_apply, h02, and_self, and_false]
    norm_num
  rw [heval] at hact0
  exact two_ne_zero hact0

/-- The universal enveloping algebra homomorphism
$\tilde{\rho} : U(\mathfrak{gl}(4, \mathbb{C})) \to \mathcal{D}$ is not injective. -/
theorem not_injective_envelopingRho4 : ¬ Function.Injective envelopingRho4 := by
  intro hinj
  exact kernelWitnessU4_ne_zero
    (hinj (envelopingRho4_kernelWitnessU4.trans (map_zero envelopingRho4).symm))

end Papers.arxiv_2402_17340
