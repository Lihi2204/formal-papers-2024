module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhikhareva Ekaterina Sergeevna,
   "Three-dimensional Lie algebras admitting regular semisimple algebraic Nijenhuis operators",
   arXiv:2410.10536, https://arxiv.org/abs/2410.10536v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_10536.BianchiClassification
public import Papers.arxiv_2410_10536.QuadraticCriterion

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Classification of 3-Dimensional Real Lie Algebras Admitting Nijenhuis Eigenbases

Proves Theorem 2 and the geometric moduli space descriptions for 3-dimensional real Lie algebras
from Sections 2 and 4 of:

* Zhikhareva Ekaterina Sergeevna,
  *Three-dimensional Lie algebras admitting regular semisimple algebraic Nijenhuis operators*,
  `arXiv:2410.10536` (2024).

Specifically, under standard Lean axioms we prove:
1. None of the real Bianchi Lie algebras $\mathfrak{a}_{3,2}$ (Heisenberg),
   $\mathfrak{a}_{3,3} \simeq \mathfrak{so}(3, \mathbb{R})$, $\mathfrak{a}_{3,6}$, or
   $\mathfrak{a}_{3,7}(a)$ ($a \in \mathbb{R}$) admits a Nijenhuis eigenbasis (or a regular
   semisimple algebraic Nijenhuis operator).
2. Explicit Nijenhuis eigenbases and exact structure relations for
   $\mathfrak{a}_{3,4} \simeq \mathfrak{sl}(2, \mathbb{R})$ and $\mathfrak{a}_{3,8}(b)$, together
   with the proof that *every* basis of $\mathfrak{a}_{3,5}$ is a Nijenhuis eigenbasis.
3. **Theorem 2** for arbitrary non-abelian 3-dimensional real Lie algebras: a non-abelian
   3-dimensional real Lie algebra `L` admits a Nijenhuis eigenbasis (equivalently, a regular
   semisimple algebraic Nijenhuis operator) if and only if `L` is isomorphic to
   $\mathfrak{a}_{3,4}$, $\mathfrak{a}_{3,5}$, or $\mathfrak{a}_{3,8}(b)$ for some
   $b \in \mathbb{R}$.
4. Explicit parameter-sign counterexamples showing
   $\mathfrak{a}_{3,7}(1) \simeq \mathfrak{a}_{3,7}(-1)$ and
   $\mathfrak{a}_{3,8}(1) \simeq \mathfrak{a}_{3,8}(-1)$.
5. Purely geometric bijections describing the moduli space of Nijenhuis eigenbases up to vector
   rescaling as non-collinear triples in $\mathbb{R}P^2$: on the oval $M_1^2 + M_2^2 - M_3^2 = 0$
   for $\mathfrak{a}_{3,4}$, unrestricted in $\mathbb{R}P^2$ for $\mathfrak{a}_{3,5}$, and on the
   union of two projective lines intersecting uniquely at $[1 : 0 : 0]$ for $\mathfrak{a}_{3,8}(b)$.

## Main declarations

* `Papers.arxiv_2410_10536.not_admitsNijenhuisEigenbasis_a32`,
  `Papers.arxiv_2410_10536.not_admitsNijenhuisEigenbasis_a33`,
  `Papers.arxiv_2410_10536.not_admitsNijenhuisEigenbasis_so3_real`,
  `Papers.arxiv_2410_10536.not_admitsNijenhuisEigenbasis_a36`,
  `Papers.arxiv_2410_10536.not_admitsNijenhuisEigenbasis_a37`: negative real cases.
* `Papers.arxiv_2410_10536.a34ExampleBasis`,
  `Papers.arxiv_2410_10536.isNijenhuisEigenbasis_a35`,
  `Papers.arxiv_2410_10536.a38ExampleBasis`: explicit Nijenhuis eigenbases.
* `Papers.arxiv_2410_10536.real_nonabelian_threeDim_admitsNijenhuisEigenbasis_iff`,
  `Papers.arxiv_2410_10536.real_nonabelian_threeDim_admitsRegularSemisimpleNijenhuis_iff`:
  Theorem 2 for arbitrary 3-dimensional non-abelian real Lie algebras.
* `Papers.arxiv_2410_10536.a37_param_iso_counterexample`,
  `Papers.arxiv_2410_10536.a38_param_iso_counterexample`: parameter-sign counterexamples.
* `Papers.arxiv_2410_10536.a34Oval`, `Papers.arxiv_2410_10536.a34ModuliEquivOvalTriples`,
  `Papers.arxiv_2410_10536.a35ModuliEquivNonCollinearTriples`,
  `Papers.arxiv_2410_10536.a38LinePlus`, `Papers.arxiv_2410_10536.a38LineMinus`,
  `Papers.arxiv_2410_10536.a38LinePlus_inter_a38LineMinus`,
  `Papers.arxiv_2410_10536.a38ModuliEquivLinesTriples`: geometric moduli space bijections.
-/

public section

namespace Papers.arxiv_2410_10536

open Matrix
open scoped Matrix LinearAlgebra.Projectivization

/-! ### 1. Negative Admissibility Results Over `ℝ` -/

section RealNegative

/-- Three vectors in `Fin 3 → ℝ` sharing a vanishing coordinate cannot be linearly independent. -/
private theorem not_linearIndependent_of_coord_zero {M : Fin 3 → Fin 3 → ℝ}
    (j : Fin 3) (hj : ∀ k : Fin 3, M k j = 0) : ¬ LinearIndependent ℝ M := by
  rw [linearIndependent_fin3_iff_det_ne_zero, not_not, Matrix.det_fin_three]
  fin_cases j <;>
    (have h0 := hj 0; have h1 := hj 1; have h2 := hj 2;
     simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at h0 h1 h2;
     simp [h0, h1, h2])

/-- The real Heisenberg Lie algebra $\mathfrak{a}_{3,2}$ admits no Nijenhuis eigenbasis. -/
theorem not_admitsNijenhuisEigenbasis_a32 : ¬ AdmitsNijenhuisEigenbasis ℝ A32 := by
  rw [admitsNijenhuisEigenbasis_iff_exists_linearIndependent_subalgebraQuad]
  rintro ⟨M, hM, hq⟩
  refine not_linearIndependent_of_coord_zero 0 (fun k ↦ ?_) hM
  have hk := hq k
  rw [subalgebraQuad_matHeis] at hk
  exact sq_eq_zero_iff.mp hk

/-- The real Heisenberg Lie algebra $\mathfrak{a}_{3,2}$ admits no regular semisimple algebraic
Nijenhuis operator. -/
theorem not_admitsRegularSemisimpleNijenhuis_a32 :
    ¬ AdmitsRegularSemisimpleNijenhuis ℝ A32 := by
  rw [admitsRegularSemisimpleNijenhuis_iff_admitsNijenhuisEigenbasis_real]
  exact not_admitsNijenhuisEigenbasis_a32

/-- `TauCeti.heisenberg ℝ` admits no Nijenhuis eigenbasis. -/
theorem not_admitsNijenhuisEigenbasis_heisenberg_real :
    ¬ AdmitsNijenhuisEigenbasis ℝ (TauCeti.heisenberg ℝ) :=
  (admitsNijenhuisEigenbasis_congr a32EquivHeisenberg).not.mp not_admitsNijenhuisEigenbasis_a32

/-- The real orthogonal Lie algebra $\mathfrak{a}_{3,3} \simeq \mathfrak{so}(3, \mathbb{R})$
admits no Nijenhuis eigenbasis. -/
theorem not_admitsNijenhuisEigenbasis_a33 : ¬ AdmitsNijenhuisEigenbasis ℝ A33 := by
  rw [admitsNijenhuisEigenbasis_iff_exists_linearIndependent_subalgebraQuad]
  rintro ⟨M, hM, hq⟩
  refine not_linearIndependent_of_coord_zero 0 (fun k ↦ ?_) hM
  have hk := hq k
  rw [subalgebraQuad_matSO3] at hk
  nlinarith [sq_nonneg (M k 0), sq_nonneg (M k 1), sq_nonneg (M k 2)]

/-- The real orthogonal Lie algebra $\mathfrak{a}_{3,3}$ admits no regular semisimple algebraic
Nijenhuis operator. -/
theorem not_admitsRegularSemisimpleNijenhuis_a33 :
    ¬ AdmitsRegularSemisimpleNijenhuis ℝ A33 := by
  rw [admitsRegularSemisimpleNijenhuis_iff_admitsNijenhuisEigenbasis_real]
  exact not_admitsNijenhuisEigenbasis_a33

/-- `LieAlgebra.Orthogonal.so (Fin 3) ℝ` admits no Nijenhuis eigenbasis. -/
theorem not_admitsNijenhuisEigenbasis_so3_real :
    ¬ AdmitsNijenhuisEigenbasis ℝ (LieAlgebra.Orthogonal.so (Fin 3) ℝ) :=
  (admitsNijenhuisEigenbasis_congr a33EquivSo3).not.mp not_admitsNijenhuisEigenbasis_a33

/-- `LieAlgebra.Orthogonal.so (Fin 3) ℝ` admits no regular semisimple algebraic Nijenhuis
operator. -/
theorem not_admitsRegularSemisimpleNijenhuis_so3_real :
    ¬ AdmitsRegularSemisimpleNijenhuis ℝ (LieAlgebra.Orthogonal.so (Fin 3) ℝ) :=
  (admitsRegularSemisimpleNijenhuis_congr a33EquivSo3).not.mp
    not_admitsRegularSemisimpleNijenhuis_a33

/-- The real Bianchi IV Lie algebra $\mathfrak{a}_{3,6}$ admits no Nijenhuis eigenbasis. -/
theorem not_admitsNijenhuisEigenbasis_a36 : ¬ AdmitsNijenhuisEigenbasis ℝ A36 := by
  rw [admitsNijenhuisEigenbasis_iff_exists_linearIndependent_subalgebraQuad]
  rintro ⟨M, hM, hq⟩
  refine not_linearIndependent_of_coord_zero 2 (fun k ↦ ?_) hM
  have hk := hq k
  rw [subalgebraQuad_matTypeIV] at hk
  exact sq_eq_zero_iff.mp hk

/-- The real Bianchi IV Lie algebra $\mathfrak{a}_{3,6}$ admits no regular semisimple algebraic
Nijenhuis operator. -/
theorem not_admitsRegularSemisimpleNijenhuis_a36 :
    ¬ AdmitsRegularSemisimpleNijenhuis ℝ A36 := by
  rw [admitsRegularSemisimpleNijenhuis_iff_admitsNijenhuisEigenbasis_real]
  exact not_admitsNijenhuisEigenbasis_a36

/-- For every $a \in \mathbb{R}$, the real Bianchi VII Lie algebra $\mathfrak{a}_{3,7}(a)$ admits
no Nijenhuis eigenbasis. -/
theorem not_admitsNijenhuisEigenbasis_a37 (a : ℝ) : ¬ AdmitsNijenhuisEigenbasis ℝ (A37 a) := by
  rw [admitsNijenhuisEigenbasis_iff_exists_linearIndependent_subalgebraQuad]
  rintro ⟨M, hM, hq⟩
  refine not_linearIndependent_of_coord_zero 1 (fun k ↦ ?_) hM
  have hk := hq k
  rw [subalgebraQuad_matTypeVII] at hk
  nlinarith [sq_nonneg (M k 1), sq_nonneg (M k 2)]

/-- For every $a \in \mathbb{R}$, the real Bianchi VII Lie algebra $\mathfrak{a}_{3,7}(a)$ admits
no regular semisimple algebraic Nijenhuis operator. -/
theorem not_admitsRegularSemisimpleNijenhuis_a37 (a : ℝ) :
    ¬ AdmitsRegularSemisimpleNijenhuis ℝ (A37 a) := by
  rw [admitsRegularSemisimpleNijenhuis_iff_admitsNijenhuisEigenbasis_real]
  exact not_admitsNijenhuisEigenbasis_a37 a

end RealNegative

/-! ### 2. Explicit Nijenhuis Eigenbases and Positive Results Over `ℝ` -/

section RealPositive

/-- Construct a `Fin 3`-indexed basis of `Bianchi3 ℝ S hS` from three vectors in `Fin 3 → ℝ` with
nonzero determinant. -/
private noncomputable def bianchi3BasisOfVectors {S : Matrix (Fin 3) (Fin 3) ℝ}
    {hS : IsJacobiMatrix S} (v : Fin 3 → Fin 3 → ℝ)
    (hdet : Matrix.det (Matrix.of v) ≠ 0) : Module.Basis (Fin 3) ℝ (Bianchi3 ℝ S hS) :=
  (basisOfLinearIndependentOfCardEqFinrank
    ((linearIndependent_fin3_iff_det_ne_zero v).mpr hdet)
    (by rw [Fintype.card_fin, Module.finrank_fin_fun])).map Bianchi3.equivFun.symm

private theorem val_bianchi3BasisOfVectors {S : Matrix (Fin 3) (Fin 3) ℝ}
    {hS : IsJacobiMatrix S} (v : Fin 3 → Fin 3 → ℝ)
    (hdet : Matrix.det (Matrix.of v) ≠ 0) (i : Fin 3) :
    (bianchi3BasisOfVectors (hS := hS) v hdet i).val = v i := by
  simp [bianchi3BasisOfVectors]

/-- Any `Fin 3`-indexed Nijenhuis eigenbasis of `Bianchi3 ℝ S hS` yields
`AdmitsNijenhuisEigenbasis ℝ (Bianchi3 ℝ S hS)`. -/
private theorem admitsNijenhuisEigenbasis_of_fin3_basis {S : Matrix (Fin 3) (Fin 3) ℝ}
    {hS : IsJacobiMatrix S} (b : Module.Basis (Fin 3) ℝ (Bianchi3 ℝ S hS))
    (hb : IsNijenhuisEigenbasis b) :
    AdmitsNijenhuisEigenbasis ℝ (Bianchi3 ℝ S hS) := by
  have hdim : Module.finrank ℝ (Bianchi3 ℝ S hS) = 3 := Bianchi3.finrank_eq_three
  rw [admitsNijenhuisEigenbasis_def]
  refine ⟨b.reindex (finCongr hdim.symm), ?_⟩
  rw [isNijenhuisEigenbasis_def] at hb ⊢
  intro i j
  simpa [Module.Basis.reindex_apply] using
    hb ((finCongr hdim.symm).symm i) ((finCongr hdim.symm).symm j)

/-- The abelian real Lie algebra $\mathfrak{a}_{3,1}$ admits a Nijenhuis eigenbasis. -/
theorem admitsNijenhuisEigenbasis_a31 : AdmitsNijenhuisEigenbasis ℝ A31 :=
  admitsNijenhuisEigenbasis_of_fin3_basis
    (Bianchi3.stdBasis (S := matAbelian ℝ) (hS := isJacobiMatrix_matAbelian ℝ))
    (isNijenhuisEigenbasis_of_isLieAbelian
      (Bianchi3.stdBasis (S := matAbelian ℝ) (hS := isJacobiMatrix_matAbelian ℝ)))

/-- The abelian real Lie algebra $\mathfrak{a}_{3,1}$ admits a regular semisimple algebraic
Nijenhuis operator. -/
theorem admitsRegularSemisimpleNijenhuis_a31 : AdmitsRegularSemisimpleNijenhuis ℝ A31 :=
  admitsRegularSemisimpleNijenhuis_iff_admitsNijenhuisEigenbasis_real.mpr
    admitsNijenhuisEigenbasis_a31

/-! #### Explicit Nijenhuis eigenbasis of $\mathfrak{a}_{3,4}$ -/

/-- Explicit Nijenhuis eigenbasis of $\mathfrak{a}_{3,4}$:
$\zeta_1 = -\eta_1 + \eta_2 + \eta_3$, $\zeta_2 = \eta_1 + \eta_2 - \eta_3$,
$\zeta_3 = 2\eta_1$. -/
noncomputable def a34ExampleBasis : Module.Basis (Fin 3) ℝ A34 :=
  bianchi3BasisOfVectors ![![-1, 1, 1], ![1, 1, -1], ![2, 0, 0]] (by
    rw [Matrix.det_fin_three]
    norm_num)

/-- Coordinate vectors of `a34ExampleBasis`. -/
@[simp]
theorem val_a34ExampleBasis (i : Fin 3) :
    (a34ExampleBasis i).val = ![![-1, 1, 1], ![1, 1, -1], ![2, 0, 0]] i :=
  val_bianchi3BasisOfVectors _ _ i

/-- Expansion $\zeta_1 = -\eta_1 + \eta_2 + \eta_3$ in the standard basis of
$\mathfrak{a}_{3,4}$. -/
theorem a34ExampleBasis_zero :
    a34ExampleBasis 0 = -Bianchi3.stdBasis 0 + Bianchi3.stdBasis 1 + Bianchi3.stdBasis 2 := by
  ext i; fin_cases i <;> simp

/-- Expansion $\zeta_2 = \eta_1 + \eta_2 - \eta_3$ in the standard basis of
$\mathfrak{a}_{3,4}$. -/
theorem a34ExampleBasis_one :
    a34ExampleBasis 1 = Bianchi3.stdBasis 0 + Bianchi3.stdBasis 1 - Bianchi3.stdBasis 2 := by
  ext i; fin_cases i <;> simp

/-- Expansion $\zeta_3 = 2\eta_1$ in the standard basis of $\mathfrak{a}_{3,4}$. -/
theorem a34ExampleBasis_two :
    a34ExampleBasis 2 = (2 : ℝ) • Bianchi3.stdBasis 0 := by
  ext i; fin_cases i <;> simp

/-- Structure relation $[\zeta_1, \zeta_2] = \zeta_1 - \zeta_2$ in `a34ExampleBasis`. -/
theorem bracket_a34ExampleBasis_01 :
    ⁅a34ExampleBasis 0, a34ExampleBasis 1⁆ = a34ExampleBasis 0 - a34ExampleBasis 1 := by
  ext i; fin_cases i <;>
    simp [cross_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Structure relation $[\zeta_2, \zeta_3] = \zeta_3 - 2\zeta_2$ in `a34ExampleBasis`. -/
theorem bracket_a34ExampleBasis_12 :
    ⁅a34ExampleBasis 1, a34ExampleBasis 2⁆ =
      a34ExampleBasis 2 - (2 : ℝ) • a34ExampleBasis 1 := by
  ext i; fin_cases i <;>
    simp [cross_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Structure relation $[\zeta_3, \zeta_1] = -2\zeta_1 - \zeta_3$ in `a34ExampleBasis`. -/
theorem bracket_a34ExampleBasis_20 :
    ⁅a34ExampleBasis 2, a34ExampleBasis 0⁆ =
      (-2 : ℝ) • a34ExampleBasis 0 - a34ExampleBasis 2 := by
  ext i; fin_cases i <;>
    simp [cross_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- `a34ExampleBasis` is a Nijenhuis eigenbasis of $\mathfrak{a}_{3,4}$. -/
theorem isNijenhuisEigenbasis_a34ExampleBasis : IsNijenhuisEigenbasis a34ExampleBasis := by
  rw [isNijenhuisEigenbasis_iff_lt]
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij
  · refine ⟨1, -1, ?_⟩
    change ⁅a34ExampleBasis 0, a34ExampleBasis 1⁆ =
      (1 : ℝ) • a34ExampleBasis 0 + (-1 : ℝ) • a34ExampleBasis 1
    rw [bracket_a34ExampleBasis_01, one_smul, neg_one_smul, sub_eq_add_neg]
  · refine ⟨2, 1, ?_⟩
    change ⁅a34ExampleBasis 0, a34ExampleBasis 2⁆ =
      (2 : ℝ) • a34ExampleBasis 0 + (1 : ℝ) • a34ExampleBasis 2
    rw [← lie_skew, bracket_a34ExampleBasis_20]
    simp [sub_eq_add_neg, neg_smul, add_comm]
  · refine ⟨-2, 1, ?_⟩
    change ⁅a34ExampleBasis 1, a34ExampleBasis 2⁆ =
      (-2 : ℝ) • a34ExampleBasis 1 + (1 : ℝ) • a34ExampleBasis 2
    rw [bracket_a34ExampleBasis_12, one_smul, sub_eq_add_neg, add_comm, neg_smul]

/-- $\mathfrak{a}_{3,4}$ admits a Nijenhuis eigenbasis. -/
theorem admitsNijenhuisEigenbasis_a34 : AdmitsNijenhuisEigenbasis ℝ A34 :=
  admitsNijenhuisEigenbasis_of_fin3_basis a34ExampleBasis isNijenhuisEigenbasis_a34ExampleBasis

/-- $\mathfrak{a}_{3,4}$ admits a regular semisimple algebraic Nijenhuis operator. -/
theorem admitsRegularSemisimpleNijenhuis_a34 : AdmitsRegularSemisimpleNijenhuis ℝ A34 :=
  admitsRegularSemisimpleNijenhuis_iff_admitsNijenhuisEigenbasis_real.mpr
    admitsNijenhuisEigenbasis_a34

/-- `LieAlgebra.SpecialLinear.sl (Fin 2) ℝ` admits a Nijenhuis eigenbasis. -/
theorem admitsNijenhuisEigenbasis_sl2_real :
    AdmitsNijenhuisEigenbasis ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) :=
  (admitsNijenhuisEigenbasis_congr a34EquivSl2).mp admitsNijenhuisEigenbasis_a34

/-- `LieAlgebra.SpecialLinear.sl (Fin 2) ℝ` admits a regular semisimple algebraic Nijenhuis
operator. -/
theorem admitsRegularSemisimpleNijenhuis_sl2_real :
    AdmitsRegularSemisimpleNijenhuis ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) :=
  (admitsRegularSemisimpleNijenhuis_congr a34EquivSl2).mp admitsRegularSemisimpleNijenhuis_a34

/-! #### Every basis of $\mathfrak{a}_{3,5}$ is a Nijenhuis eigenbasis -/

/-- Exact bracket formula in $\mathfrak{a}_{3,5}$: $[u, v] = -v_1 u + u_1 v$. -/
theorem bracket_eq_a35 (u v : A35) :
    ⁅u, v⁆ = (-v.val 0) • u + (u.val 0) • v := by
  ext i
  fin_cases i <;> simp [cross_apply, Matrix.mulVec, dotProduct] <;> ring

/-- Every pair of vectors in $\mathfrak{a}_{3,5}$ has bracket inside their two-element span. -/
theorem bracket_mem_span_pair_a35 (u v : A35) :
    ⁅u, v⁆ ∈ Submodule.span ℝ ({u, v} : Set A35) := by
  rw [Submodule.mem_span_pair]
  exact ⟨-v.val 0, u.val 0, (bracket_eq_a35 u v).symm⟩

/-- Every finite basis of $\mathfrak{a}_{3,5}$ is a Nijenhuis eigenbasis. -/
theorem isNijenhuisEigenbasis_a35 {n : ℕ} (b : Module.Basis (Fin n) ℝ A35) :
    IsNijenhuisEigenbasis b := by
  rw [isNijenhuisEigenbasis_def]
  intro i j
  exact bracket_mem_span_pair_a35 (b i) (b j)

/-- $\mathfrak{a}_{3,5}$ admits a Nijenhuis eigenbasis. -/
theorem admitsNijenhuisEigenbasis_a35 : AdmitsNijenhuisEigenbasis ℝ A35 :=
  admitsNijenhuisEigenbasis_of_fin3_basis Bianchi3.stdBasis
    (isNijenhuisEigenbasis_a35 Bianchi3.stdBasis)

/-- $\mathfrak{a}_{3,5}$ admits a regular semisimple algebraic Nijenhuis operator. -/
theorem admitsRegularSemisimpleNijenhuis_a35 : AdmitsRegularSemisimpleNijenhuis ℝ A35 :=
  admitsRegularSemisimpleNijenhuis_iff_admitsNijenhuisEigenbasis_real.mpr
    admitsNijenhuisEigenbasis_a35

/-! #### Explicit Nijenhuis eigenbasis of $\mathfrak{a}_{3,8}(b)$ -/

/-- Explicit Nijenhuis eigenbasis of $\mathfrak{a}_{3,8}(b)$:
$\zeta_1 = \eta_1 + \eta_3$, $\zeta_2 = \eta_1 + \eta_2$, $\zeta_3 = \eta_2 + \eta_3$. -/
noncomputable def a38ExampleBasis (b : ℝ) : Module.Basis (Fin 3) ℝ (A38 b) :=
  bianchi3BasisOfVectors ![![1, 0, 1], ![1, 1, 0], ![0, 1, 1]] (by
    rw [Matrix.det_fin_three]
    norm_num)

/-- Coordinate vectors of `a38ExampleBasis b`. -/
@[simp]
theorem val_a38ExampleBasis (b : ℝ) (i : Fin 3) :
    (a38ExampleBasis b i).val = ![![1, 0, 1], ![1, 1, 0], ![0, 1, 1]] i :=
  val_bianchi3BasisOfVectors _ _ i

/-- Expansion $\zeta_1 = \eta_1 + \eta_3$ in the standard basis of $\mathfrak{a}_{3,8}(b)$. -/
theorem a38ExampleBasis_zero (b : ℝ) :
    a38ExampleBasis b 0 = Bianchi3.stdBasis 0 + Bianchi3.stdBasis 2 := by
  ext i; fin_cases i <;> simp

/-- Expansion $\zeta_2 = \eta_1 + \eta_2$ in the standard basis of $\mathfrak{a}_{3,8}(b)$. -/
theorem a38ExampleBasis_one (b : ℝ) :
    a38ExampleBasis b 1 = Bianchi3.stdBasis 0 + Bianchi3.stdBasis 1 := by
  ext i; fin_cases i <;> simp

/-- Expansion $\zeta_3 = \eta_2 + \eta_3$ in the standard basis of $\mathfrak{a}_{3,8}(b)$. -/
theorem a38ExampleBasis_two (b : ℝ) :
    a38ExampleBasis b 2 = Bianchi3.stdBasis 1 + Bianchi3.stdBasis 2 := by
  ext i; fin_cases i <;> simp

/-- Structure relation $[\zeta_1, \zeta_2] = (1 + b)(\zeta_2 - \zeta_1)$ in
`a38ExampleBasis b`. -/
theorem bracket_a38ExampleBasis_01 (b : ℝ) :
    ⁅a38ExampleBasis b 0, a38ExampleBasis b 1⁆ =
      (1 + b) • (a38ExampleBasis b 1 - a38ExampleBasis b 0) := by
  ext i; fin_cases i <;>
    simp [cross_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Structure relation $[\zeta_2, \zeta_3] = (b - 1)\zeta_3$ in `a38ExampleBasis b`. -/
theorem bracket_a38ExampleBasis_12 (b : ℝ) :
    ⁅a38ExampleBasis b 1, a38ExampleBasis b 2⁆ = (b - 1) • a38ExampleBasis b 2 := by
  ext i; fin_cases i <;>
    simp [cross_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

/-- Structure relation $[\zeta_3, \zeta_1] = (1 - b)\zeta_3$ in `a38ExampleBasis b`. -/
theorem bracket_a38ExampleBasis_20 (b : ℝ) :
    ⁅a38ExampleBasis b 2, a38ExampleBasis b 0⁆ = (1 - b) • a38ExampleBasis b 2 := by
  ext i; fin_cases i <;>
    simp [cross_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

/-- `a38ExampleBasis b` is a Nijenhuis eigenbasis of $\mathfrak{a}_{3,8}(b)$. -/
theorem isNijenhuisEigenbasis_a38ExampleBasis (b : ℝ) :
    IsNijenhuisEigenbasis (a38ExampleBasis b) := by
  rw [isNijenhuisEigenbasis_iff_lt]
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij
  · refine ⟨-(1 + b), 1 + b, ?_⟩
    change ⁅a38ExampleBasis b 0, a38ExampleBasis b 1⁆ =
      (-(1 + b)) • a38ExampleBasis b 0 + (1 + b) • a38ExampleBasis b 1
    rw [bracket_a38ExampleBasis_01, smul_sub, sub_eq_add_neg, add_comm, neg_smul]
  · refine ⟨0, -(1 - b), ?_⟩
    change ⁅a38ExampleBasis b 0, a38ExampleBasis b 2⁆ =
      (0 : ℝ) • a38ExampleBasis b 0 + (-(1 - b)) • a38ExampleBasis b 2
    rw [← lie_skew, bracket_a38ExampleBasis_20, zero_smul, zero_add, neg_smul]
  · refine ⟨0, b - 1, ?_⟩
    change ⁅a38ExampleBasis b 1, a38ExampleBasis b 2⁆ =
      (0 : ℝ) • a38ExampleBasis b 1 + (b - 1) • a38ExampleBasis b 2
    rw [bracket_a38ExampleBasis_12, zero_smul, zero_add]

/-- For every $b \in \mathbb{R}$, $\mathfrak{a}_{3,8}(b)$ admits a Nijenhuis eigenbasis. -/
theorem admitsNijenhuisEigenbasis_a38 (b : ℝ) : AdmitsNijenhuisEigenbasis ℝ (A38 b) :=
  admitsNijenhuisEigenbasis_of_fin3_basis (a38ExampleBasis b)
    (isNijenhuisEigenbasis_a38ExampleBasis b)

/-- For every $b \in \mathbb{R}$, $\mathfrak{a}_{3,8}(b)$ admits a regular semisimple algebraic
Nijenhuis operator. -/
theorem admitsRegularSemisimpleNijenhuis_a38 (b : ℝ) :
    AdmitsRegularSemisimpleNijenhuis ℝ (A38 b) :=
  admitsRegularSemisimpleNijenhuis_iff_admitsNijenhuisEigenbasis_real.mpr
    (admitsNijenhuisEigenbasis_a38 b)

end RealPositive

/-! ### 3. Theorem 2 and Parameter-Sign Counterexamples -/

section TheoremTwo

private theorem isLieAbelian_of_equiv {K L L' : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    [LieRing L'] [LieAlgebra K L'] (e : L ≃ₗ⁅K⁆ L') [IsLieAbelian L'] : IsLieAbelian L where
  trivial x y := e.injective (by simp [trivial_lie_zero])

/-- **Theorem 2** (real case): a non-abelian 3-dimensional real Lie algebra `L` admits a Nijenhuis
eigenbasis if and only if it is Lie-isomorphic to $\mathfrak{a}_{3,4}$, $\mathfrak{a}_{3,5}$, or
$\mathfrak{a}_{3,8}(b)$ for some $b \in \mathbb{R}$. -/
theorem real_nonabelian_threeDim_admitsNijenhuisEigenbasis_iff {L : Type*} [LieRing L]
    [LieAlgebra ℝ L] (hdim : Module.finrank ℝ L = 3) (hnab : ¬ IsLieAbelian L) :
    AdmitsNijenhuisEigenbasis ℝ L ↔
      Nonempty (L ≃ₗ⁅ℝ⁆ A34) ∨
      Nonempty (L ≃ₗ⁅ℝ⁆ A35) ∨
      ∃ b : ℝ, Nonempty (L ≃ₗ⁅ℝ⁆ A38 b) := by
  constructor
  · intro hadm
    have hcls := exists_lieEquiv_realBianchi L hdim
    rw [realBianchiClass_def] at hcls
    rcases hcls with h31 | h32 | h33 | h34 | h35 | h36 | ⟨a, h37⟩ | h38
    · obtain ⟨e⟩ := h31
      exact absurd (isLieAbelian_of_equiv e) hnab
    · obtain ⟨e⟩ := h32
      exact absurd ((admitsNijenhuisEigenbasis_congr e).mp hadm)
        not_admitsNijenhuisEigenbasis_a32
    · obtain ⟨e⟩ := h33
      exact absurd ((admitsNijenhuisEigenbasis_congr e).mp hadm)
        not_admitsNijenhuisEigenbasis_a33
    · exact Or.inl h34
    · exact Or.inr (Or.inl h35)
    · obtain ⟨e⟩ := h36
      exact absurd ((admitsNijenhuisEigenbasis_congr e).mp hadm)
        not_admitsNijenhuisEigenbasis_a36
    · obtain ⟨e⟩ := h37
      exact absurd ((admitsNijenhuisEigenbasis_congr e).mp hadm)
        (not_admitsNijenhuisEigenbasis_a37 a)
    · exact Or.inr (Or.inr h38)
  · rintro (h34 | h35 | ⟨b, h38⟩)
    · obtain ⟨e⟩ := h34
      exact (admitsNijenhuisEigenbasis_congr e).mpr admitsNijenhuisEigenbasis_a34
    · obtain ⟨e⟩ := h35
      exact (admitsNijenhuisEigenbasis_congr e).mpr admitsNijenhuisEigenbasis_a35
    · obtain ⟨e⟩ := h38
      exact (admitsNijenhuisEigenbasis_congr e).mpr (admitsNijenhuisEigenbasis_a38 b)

/-- **Theorem 2** (operator form): a non-abelian 3-dimensional real Lie algebra `L` admits a
regular semisimple algebraic Nijenhuis operator if and only if it is Lie-isomorphic to
$\mathfrak{a}_{3,4}$, $\mathfrak{a}_{3,5}$, or $\mathfrak{a}_{3,8}(b)$ for some
$b \in \mathbb{R}$. -/
theorem real_nonabelian_threeDim_admitsRegularSemisimpleNijenhuis_iff {L : Type*} [LieRing L]
    [LieAlgebra ℝ L] (hdim : Module.finrank ℝ L = 3) (hnab : ¬ IsLieAbelian L) :
    AdmitsRegularSemisimpleNijenhuis ℝ L ↔
      Nonempty (L ≃ₗ⁅ℝ⁆ A34) ∨
      Nonempty (L ≃ₗ⁅ℝ⁆ A35) ∨
      ∃ b : ℝ, Nonempty (L ≃ₗ⁅ℝ⁆ A38 b) := by
  rw [admitsRegularSemisimpleNijenhuis_iff_admitsNijenhuisEigenbasis_real]
  exact real_nonabelian_threeDim_admitsNijenhuisEigenbasis_iff hdim hnab

/-- Counterexample showing that distinct real parameters $a = 1 \neq -1$ yield Lie-isomorphic
algebras $\mathfrak{a}_{3,7}(1) \simeq \mathfrak{a}_{3,7}(-1)$. -/
theorem a37_param_iso_counterexample :
    (1 : ℝ) ≠ -1 ∧ Nonempty (A37 1 ≃ₗ⁅ℝ⁆ A37 (-1)) :=
  ⟨by norm_num, ⟨a37NegEquiv 1⟩⟩

/-- Counterexample showing that distinct real parameters $b = 1 \neq -1$ yield Lie-isomorphic
algebras $\mathfrak{a}_{3,8}(1) \simeq \mathfrak{a}_{3,8}(-1)$. -/
theorem a38_param_iso_counterexample :
    (1 : ℝ) ≠ -1 ∧ Nonempty (A38 1 ≃ₗ⁅ℝ⁆ A38 (-1)) :=
  ⟨by norm_num, ⟨a38NegEquiv 1⟩⟩

end TheoremTwo

/-! ### 4. Geometric Moduli Space Descriptions in $\mathbb{R}P^2$ -/

section GeometricModuli

/-- Rescaling-equivalence setoid on Nijenhuis eigenbases of `Bianchi3 ℝ S hS`. -/
def realNijenhuisRescaleSetoid {S : Matrix (Fin 3) (Fin 3) ℝ} (hS : IsJacobiMatrix S) :
    Setoid {b : Module.Basis (Fin 3) ℝ (Bianchi3 ℝ S hS) // IsNijenhuisEigenbasis b} where
  r b₁ b₂ := RescaleEquiv b₁.1 b₂.1
  iseqv :=
    ⟨fun b ↦ (equivalence_rescaleEquiv 3).refl b.1,
     fun h ↦ (equivalence_rescaleEquiv 3).symm h,
     fun h₁ h₂ ↦ (equivalence_rescaleEquiv 3).trans h₁ h₂⟩

/-- Characterization of the relation of `realNijenhuisRescaleSetoid`. -/
theorem realNijenhuisRescaleSetoid_iff {S : Matrix (Fin 3) (Fin 3) ℝ} (hS : IsJacobiMatrix S)
    (b₁ b₂ : {b : Module.Basis (Fin 3) ℝ (Bianchi3 ℝ S hS) // IsNijenhuisEigenbasis b}) :
    (realNijenhuisRescaleSetoid hS).r b₁ b₂ ↔ RescaleEquiv b₁.1 b₂.1 := by
  rfl

/-- Characterization of `projQuadVanishes S q` directly on `Projectivization.rep q`. -/
theorem projQuadVanishes_iff (S : Matrix (Fin 3) (Fin 3) ℝ) (q : ℙ ℝ (Fin 3 → ℝ)) :
    projQuadVanishes S q ↔ subalgebraQuad S (Projectivization.rep q) = 0 := by
  conv_lhs => rw [← Projectivization.mk_rep q]
  exact projQuadVanishes_mk S (Projectivization.rep_ne_zero q)

/-- `IsNonCollinearTriple p` is equivalent to linear independence of the projective
representatives `Projectivization.rep ∘ p`. -/
private theorem isNonCollinearTriple_iff_linearIndependent (p : Fin 3 → ℙ ℝ (Fin 3 → ℝ)) :
    IsNonCollinearTriple p ↔ LinearIndependent ℝ (Projectivization.rep ∘ p) := by
  rw [isNonCollinearTriple_iff_not_isCollinear, Projectivization.IsCollinear_iff]
  constructor
  · intro hnot
    by_contra hdep
    let W : Submodule ℝ (Fin 3 → ℝ) := Submodule.span ℝ (Set.range (Projectivization.rep ∘ p))
    have hfin_lt : Module.finrank ℝ W < 3 := by
      by_contra hge
      push Not at hge
      have hle : Module.finrank ℝ W ≤ 3 :=
        (Submodule.finrank_le (W : Submodule ℝ (Fin 3 → ℝ))).trans_eq
          (Module.finrank_fin_fun ℝ)
      have heq : Module.finrank ℝ W = 3 := le_antisymm hle hge
      have htop : W = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [heq, Module.finrank_fin_fun])
      have hli : LinearIndependent ℝ (Projectivization.rep ∘ p) :=
        linearIndependent_of_top_le_span_of_card_eq_finrank
          (by change ⊤ ≤ W; rw [htop]) (by rw [Fintype.card_fin, Module.finrank_fin_fun])
      exact hdep hli
    apply hnot
    refine ⟨W.projectivization, inferInstance, ?_, ?_⟩
    · rw [Projectivization.Subspace.submodule.apply_symm_apply]
      omega
    · rintro _ ⟨i, rfl⟩
      have hmem : Projectivization.rep (p i) ∈ W := Submodule.subset_span ⟨i, rfl⟩
      have hmk : Projectivization.mk ℝ (Projectivization.rep (p i))
          (Projectivization.rep_ne_zero (p i)) ∈ W.projectivization :=
        (Submodule.mk_mem_projectivization_iff W _).mpr hmem
      simpa [Projectivization.mk_rep] using hmk
  · intro hli ⟨M, _, hfin, hsub⟩
    have hmem : ∀ i : Fin 3, Projectivization.rep (p i) ∈ M.submodule := by
      intro i
      have hi : p i ∈ M := hsub ⟨i, rfl⟩
      have hmk : Projectivization.mk ℝ (Projectivization.rep (p i))
          (Projectivization.rep_ne_zero (p i)) ∈ M.submodule.projectivization := by
        simpa [Projectivization.mk_rep,
          Projectivization.Subspace.submodule.symm_apply_apply] using hi
      exact (Submodule.mk_mem_projectivization_iff M.submodule _).mp hmk
    have hle : Submodule.span ℝ (Set.range (Projectivization.rep ∘ p)) ≤ M.submodule :=
      Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hmem i)
    have h3 : Module.finrank ℝ (Submodule.span ℝ (Set.range (Projectivization.rep ∘ p))) = 3 := by
      rw [finrank_span_eq_card hli, Fintype.card_fin]
    have hle_fin := Submodule.finrank_mono hle
    omega

/-- Projective duality bijection for any real 3-dimensional Lie algebra `Bianchi3 ℝ S hS`:
rescaling-equivalence classes of Nijenhuis eigenbases correspond one-to-one with ordered triples
of non-collinear points in $\mathbb{R}P^2$ on `{q | projQuadVanishes S q}`. -/
noncomputable def realModuliEquivQuadTriples {S : Matrix (Fin 3) (Fin 3) ℝ}
    (hS : IsJacobiMatrix S) :
    Quotient (realNijenhuisRescaleSetoid hS) ≃
      {q : Fin 3 → ℙ ℝ (Fin 3 → ℝ) //
        IsNonCollinearTriple q ∧ ∀ k : Fin 3, projQuadVanishes S (q k)} := by
  have hli_basis : ∀ b : Module.Basis (Fin 3) ℝ (Bianchi3 ℝ S hS),
      LinearIndependent ℝ (fun i ↦ (b i).val) := by
    intro b
    have hcomp := b.linearIndependent.map'
      (Bianchi3.equivFun (S := S) (hS := hS)).toLinearMap
      (LinearEquiv.ker (Bianchi3.equivFun (S := S) (hS := hS)))
    have heq : (⇑(Bianchi3.equivFun (S := S) (hS := hS)).toLinearMap ∘ ⇑b) =
        fun i ↦ (b i).val :=
      funext fun i ↦ Bianchi3.equivFun_apply (b i)
    rwa [heq] at hcomp
  have hdual_ne : ∀ b : Module.Basis (Fin 3) ℝ (Bianchi3 ℝ S hS), ∀ k : Fin 3,
      dualTriple (fun i ↦ (b i).val) k ≠ 0 :=
    fun b k ↦ ((linearIndependent_dualTriple_iff _).mpr (hli_basis b)).ne_zero k
  let toFunAux : {b : Module.Basis (Fin 3) ℝ (Bianchi3 ℝ S hS) // IsNijenhuisEigenbasis b} →
      {q : Fin 3 → ℙ ℝ (Fin 3 → ℝ) //
        IsNonCollinearTriple q ∧ ∀ k : Fin 3, projQuadVanishes S (q k)} :=
    fun ⟨b, hb⟩ ↦
      ⟨fun k ↦ Projectivization.mk ℝ (dualTriple (fun i ↦ (b i).val) k) (hdual_ne b k),
        by
          rw [isNonCollinearTriple_iff_linearIndependent]
          have hli_d : LinearIndependent ℝ (dualTriple (fun i ↦ (b i).val)) :=
            (linearIndependent_dualTriple_iff _).mpr (hli_basis b)
          exact Projectivization.independent_iff.mp
            (Projectivization.Independent.mk _ (hdual_ne b) hli_d),
        fun k ↦ by
          rw [projQuadVanishes_mk]
          exact (isNijenhuisEigenbasis_iff_dualTriple_subalgebraQuad b).mp hb k⟩
  let invFunAux :
      {q : Fin 3 → ℙ ℝ (Fin 3 → ℝ) //
        IsNonCollinearTriple q ∧ ∀ k : Fin 3, projQuadVanishes S (q k)} →
      Quotient (realNijenhuisRescaleSetoid hS) :=
    fun ⟨q, hq_ind, hq_van⟩ ↦
      let hli_q : LinearIndependent ℝ (Projectivization.rep ∘ q) :=
        (isNonCollinearTriple_iff_linearIndependent q).mp hq_ind
      let hdet_d : Matrix.det (Matrix.of (dualTriple (Projectivization.rep ∘ q))) ≠ 0 :=
        (linearIndependent_fin3_iff_det_ne_zero _).mp
          ((linearIndependent_dualTriple_iff _).mpr hli_q)
      let b : Module.Basis (Fin 3) ℝ (Bianchi3 ℝ S hS) :=
        bianchi3BasisOfVectors (hS := hS) (dualTriple (Projectivization.rep ∘ q)) hdet_d
      have hb : IsNijenhuisEigenbasis b := by
        rw [isNijenhuisEigenbasis_iff_dualTriple_subalgebraQuad]
        intro k
        have hfun : (fun i ↦ (b i).val) = dualTriple (Projectivization.rep ∘ q) :=
          funext fun i ↦ val_bianchi3BasisOfVectors _ _ i
        rw [hfun, dualTriple_dualTriple, subalgebraQuad_smul]
        dsimp only [Function.comp_apply]
        rw [(projQuadVanishes_iff S (q k)).mp (hq_van k), mul_zero]
      Quotient.mk (realNijenhuisRescaleSetoid hS) ⟨b, hb⟩
  refine
    { toFun := Quotient.lift toFunAux ?_
      invFun := invFunAux
      left_inv := ?_
      right_inv := ?_ }
  · rintro ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩ hrel
    change RescaleEquiv b₁ b₂ at hrel
    rw [rescaleEquiv_def] at hrel
    obtain ⟨c, hc⟩ := hrel
    apply Subtype.ext
    funext k
    simp only [toFunAux]
    rw [Projectivization.mk_eq_mk_iff]
    have hval : ∀ i, (b₂ i).val = (c i : ℝ) • (b₁ i).val := fun i ↦
      (congrArg Bianchi3.val (hc i)).trans (Bianchi3.val_smul _ _)
    fin_cases k
    · refine ⟨(c 1 * c 2)⁻¹, ?_⟩
      simp only [Fin.zero_eta, dualTriple_zero, Units.smul_def]
      rw [hval 1, hval 2, LinearMap.map_smul₂, map_smul, smul_smul, smul_smul]
      have h1 : (((c 1 * c 2)⁻¹ : ℝˣ) : ℝ) * ((c 1 : ℝ) * (c 2 : ℝ)) = 1 := by
        rw [← Units.val_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one]
      rw [mul_assoc, h1, one_smul]
    · refine ⟨(c 2 * c 0)⁻¹, ?_⟩
      simp only [Fin.mk_one, dualTriple_one, Units.smul_def]
      rw [hval 2, hval 0, LinearMap.map_smul₂, map_smul, smul_smul, smul_smul]
      have h1 : (((c 2 * c 0)⁻¹ : ℝˣ) : ℝ) * ((c 2 : ℝ) * (c 0 : ℝ)) = 1 := by
        rw [← Units.val_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one]
      rw [mul_assoc, h1, one_smul]
    · refine ⟨(c 0 * c 1)⁻¹, ?_⟩
      simp only [Fin.reduceFinMk, dualTriple_two, Units.smul_def]
      rw [hval 0, hval 1, LinearMap.map_smul₂, map_smul, smul_smul, smul_smul]
      have h1 : (((c 0 * c 1)⁻¹ : ℝˣ) : ℝ) * ((c 0 : ℝ) * (c 1 : ℝ)) = 1 := by
        rw [← Units.val_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one]
      rw [mul_assoc, h1, one_smul]
  · intro x
    refine Quotient.inductionOn x fun ⟨b, hb⟩ ↦ ?_
    apply Quotient.sound
    change RescaleEquiv _ b
    rw [rescaleEquiv_def]
    let v : Fin 3 → Fin 3 → ℝ := fun i ↦ (b i).val
    have hdet_ne : Matrix.det (Matrix.of v) ≠ 0 :=
      (linearIndependent_fin3_iff_det_ne_zero v).mp (hli_basis b)
    let d0 : ℝˣ := Units.mk0 (Matrix.det (Matrix.of v)) hdet_ne
    have hd0 : (d0 : ℝ) = Matrix.det (Matrix.of v) := rfl
    choose u hu using fun k : Fin 3 ↦
      Projectivization.exists_smul_eq_mk_rep ℝ (dualTriple v k) (hdual_ne b k)
    have hrep_eq : ∀ k : Fin 3,
        Projectivization.rep (Projectivization.mk ℝ (dualTriple v k) (hdual_ne b k)) =
          (u k : ℝ) • dualTriple v k :=
      fun k ↦ (hu k).symm
    let c : Fin 3 → ℝˣ := fun k ↦ match k with
      | 0 => (u 1 * u 2 * d0)⁻¹
      | 1 => (u 2 * u 0 * d0)⁻¹
      | 2 => (u 0 * u 1 * d0)⁻¹
    refine ⟨c, fun k ↦ ?_⟩
    apply Bianchi3.ext
    rw [Bianchi3.val_smul]
    dsimp only [toFunAux, invFunAux]
    rw [val_bianchi3BasisOfVectors]
    fin_cases k
    · simp only [Fin.zero_eta, dualTriple_zero, c, Function.comp_apply]
      rw [hrep_eq 1, hrep_eq 2, LinearMap.map_smul₂, map_smul, smul_smul]
      have hdd := dualTriple_dualTriple v 0
      rw [dualTriple_zero] at hdd
      rw [hdd, smul_smul, smul_smul, ← hd0]
      have h1 : (((u 1 * u 2 * d0)⁻¹ : ℝˣ) : ℝ) * (u 1 : ℝ) * (u 2 : ℝ) * (d0 : ℝ) = 1 := by
        rw [mul_assoc (((u 1 * u 2 * d0)⁻¹ : ℝˣ) : ℝ), mul_assoc (((u 1 * u 2 * d0)⁻¹ : ℝˣ) : ℝ),
          ← Units.val_mul, ← Units.val_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one]
      rw [h1, one_smul]
    · simp only [Fin.mk_one, dualTriple_one, c, Function.comp_apply]
      rw [hrep_eq 2, hrep_eq 0, LinearMap.map_smul₂, map_smul, smul_smul]
      have hdd := dualTriple_dualTriple v 1
      rw [dualTriple_one] at hdd
      rw [hdd, smul_smul, smul_smul, ← hd0]
      have h1 : (((u 2 * u 0 * d0)⁻¹ : ℝˣ) : ℝ) * (u 2 : ℝ) * (u 0 : ℝ) * (d0 : ℝ) = 1 := by
        rw [mul_assoc (((u 2 * u 0 * d0)⁻¹ : ℝˣ) : ℝ), mul_assoc (((u 2 * u 0 * d0)⁻¹ : ℝˣ) : ℝ),
          ← Units.val_mul, ← Units.val_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one]
      rw [h1, one_smul]
    · simp only [Fin.reduceFinMk, dualTriple_two, c, Function.comp_apply]
      rw [hrep_eq 0, hrep_eq 1, LinearMap.map_smul₂, map_smul, smul_smul]
      have hdd := dualTriple_dualTriple v 2
      rw [dualTriple_two] at hdd
      rw [hdd, smul_smul, smul_smul, ← hd0]
      have h1 : (((u 0 * u 1 * d0)⁻¹ : ℝˣ) : ℝ) * (u 0 : ℝ) * (u 1 : ℝ) * (d0 : ℝ) = 1 := by
        rw [mul_assoc (((u 0 * u 1 * d0)⁻¹ : ℝˣ) : ℝ), mul_assoc (((u 0 * u 1 * d0)⁻¹ : ℝˣ) : ℝ),
          ← Units.val_mul, ← Units.val_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one]
      rw [h1, one_smul]
  · rintro ⟨q, hq_ind, hq_van⟩
    apply Subtype.ext
    funext k
    simp only [invFunAux, Quotient.lift_mk, toFunAux]
    have hli_q : LinearIndependent ℝ (Projectivization.rep ∘ q) :=
      (isNonCollinearTriple_iff_linearIndependent q).mp hq_ind
    have hdet_ne : Matrix.det (Matrix.of (Projectivization.rep ∘ q)) ≠ 0 :=
      (linearIndependent_fin3_iff_det_ne_zero _).mp hli_q
    let d0 : ℝˣ := Units.mk0 (Matrix.det (Matrix.of (Projectivization.rep ∘ q))) hdet_ne
    have hd0 : (d0 : ℝ) = Matrix.det (Matrix.of (Projectivization.rep ∘ q)) := rfl
    have hfun :
        (fun i ↦ (bianchi3BasisOfVectors (hS := hS) (dualTriple (Projectivization.rep ∘ q))
          ((linearIndependent_fin3_iff_det_ne_zero _).mp
            ((linearIndependent_dualTriple_iff _).mpr hli_q)) i).val) =
          dualTriple (Projectivization.rep ∘ q) :=
      funext fun i ↦ val_bianchi3BasisOfVectors _ _ i
    conv_rhs => rw [← Projectivization.mk_rep (q k)]
    rw [Projectivization.mk_eq_mk_iff]
    refine ⟨d0, ?_⟩
    rw [hfun, dualTriple_dualTriple, Units.smul_def, hd0]
    rfl

/-! #### Geometric moduli space for $\mathfrak{a}_{3,4}$: non-collinear triples on the oval -/

/-- The projective oval $\{[M_1 : M_2 : M_3] \in \mathbb{R}P^2 \mid M_1^2 + M_2^2 - M_3^2 = 0\}$
associated to $\mathfrak{a}_{3,4}$. -/
def a34Oval : Set (ℙ ℝ (Fin 3 → ℝ)) :=
  {q | projQuadVanishes (matSL2 ℝ) q}

/-- Definitional unfolding of `a34Oval`. -/
theorem a34Oval_def : a34Oval = {q | projQuadVanishes (matSL2 ℝ) q} := by
  rfl

/-- Membership characterization for `a34Oval`. -/
@[simp]
theorem mem_a34Oval_iff (q : ℙ ℝ (Fin 3 → ℝ)) :
    q ∈ a34Oval ↔
      (Projectivization.rep q 0) ^ 2 + (Projectivization.rep q 1) ^ 2 -
        (Projectivization.rep q 2) ^ 2 = 0 := by
  rw [a34Oval_def, Set.mem_ofPred_eq, projQuadVanishes_iff, subalgebraQuad_matSL2]

/-- Explicit equation for the projective oval `a34Oval`. -/
theorem a34Oval_eq :
    a34Oval =
      {q : ℙ ℝ (Fin 3 → ℝ) |
        (Projectivization.rep q 0) ^ 2 + (Projectivization.rep q 1) ^ 2 -
          (Projectivization.rep q 2) ^ 2 = 0} := by
  ext q
  exact mem_a34Oval_iff q

/-- For $\mathfrak{a}_{3,4}$, rescaling-equivalence classes of Nijenhuis eigenbases are in
one-to-one correspondence with ordered triples of non-collinear points of $\mathbb{R}P^2$ lying on
the oval `a34Oval`. -/
noncomputable def a34ModuliEquivOvalTriples :
    Quotient (realNijenhuisRescaleSetoid (isJacobiMatrix_matSL2 ℝ)) ≃
      {q : Fin 3 → ℙ ℝ (Fin 3 → ℝ) // IsNonCollinearTriple q ∧ ∀ k : Fin 3, q k ∈ a34Oval} :=
  (realModuliEquivQuadTriples (isJacobiMatrix_matSL2 ℝ)).trans
    (Equiv.subtypeEquivRight fun _ ↦ by
      simp only [a34Oval_def, Set.mem_ofPred_eq])

/-! #### Geometric moduli space for $\mathfrak{a}_{3,5}$: non-collinear triples -/

/-- For $\mathfrak{a}_{3,5}$, rescaling-equivalence classes of Nijenhuis eigenbases are in
one-to-one correspondence with all ordered triples of non-collinear points of $\mathbb{R}P^2$. -/
noncomputable def a35ModuliEquivNonCollinearTriples :
    Quotient (realNijenhuisRescaleSetoid (isJacobiMatrix_matTypeV ℝ)) ≃
      {q : Fin 3 → ℙ ℝ (Fin 3 → ℝ) // IsNonCollinearTriple q} :=
  (realModuliEquivQuadTriples (isJacobiMatrix_matTypeV ℝ)).trans
    (Equiv.subtypeEquivRight fun q ↦ by
      have hall : ∀ k : Fin 3, projQuadVanishes (matTypeV ℝ) (q k) := fun k ↦ by
        rw [projQuadVanishes_iff, subalgebraQuad_matTypeV]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hall⟩⟩)

/-! #### Geometric moduli space for $\mathfrak{a}_{3,8}(b)$: two intersecting projective lines -/

/-- The projective line $M_2 = M_3$ in $\mathbb{R}P^2$ appearing in the locus for
$\mathfrak{a}_{3,8}(b)$. -/
def a38LinePlus : Set (ℙ ℝ (Fin 3 → ℝ)) :=
  {q | Projectivization.rep q 1 = Projectivization.rep q 2}

/-- The projective line $M_2 = -M_3$ in $\mathbb{R}P^2$ appearing in the locus for
$\mathfrak{a}_{3,8}(b)$. -/
def a38LineMinus : Set (ℙ ℝ (Fin 3 → ℝ)) :=
  {q | Projectivization.rep q 1 = -Projectivization.rep q 2}

/-- Membership characterization for `a38LinePlus`. -/
@[simp]
theorem mem_a38LinePlus_iff (q : ℙ ℝ (Fin 3 → ℝ)) :
    q ∈ a38LinePlus ↔ Projectivization.rep q 1 = Projectivization.rep q 2 := by
  rfl

/-- Membership characterization for `a38LineMinus`. -/
@[simp]
theorem mem_a38LineMinus_iff (q : ℙ ℝ (Fin 3 → ℝ)) :
    q ∈ a38LineMinus ↔ Projectivization.rep q 1 = -Projectivization.rep q 2 := by
  rfl

/-- For every $b \in \mathbb{R}$, the projective locus of $\mathfrak{a}_{3,8}(b)$ is the union of
the two projective lines `a38LinePlus` and `a38LineMinus`. -/
theorem projQuadVanishes_matTypeVI_iff (b : ℝ) (q : ℙ ℝ (Fin 3 → ℝ)) :
    projQuadVanishes (matTypeVI b) q ↔ q ∈ a38LinePlus ∪ a38LineMinus := by
  rw [projQuadVanishes_iff, subalgebraQuad_matTypeVI, sub_eq_zero, sq_eq_sq_iff_eq_or_eq_neg]
  rfl

/-- The two projective lines `a38LinePlus` and `a38LineMinus` intersect in the unique projective
point $[1 : 0 : 0] \in \mathbb{R}P^2$. -/
theorem a38LinePlus_inter_a38LineMinus :
    a38LinePlus ∩ a38LineMinus =
      {Projectivization.mk ℝ ![(1 : ℝ), 0, 0] (fun h ↦ one_ne_zero (congrFun h 0))} := by
  ext q
  simp only [Set.mem_inter_iff, mem_a38LinePlus_iff, mem_a38LineMinus_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h1, h2⟩
    have hq1 : Projectivization.rep q 1 = 0 := by linarith
    have hq2 : Projectivization.rep q 2 = 0 := by linarith
    have hq0 : Projectivization.rep q 0 ≠ 0 := by
      intro h0
      apply Projectivization.rep_ne_zero q
      ext i; fin_cases i <;> assumption
    rw [← Projectivization.mk_rep q, Projectivization.mk_eq_mk_iff]
    refine ⟨Units.mk0 (Projectivization.rep q 0) hq0, ?_⟩
    ext i
    fin_cases i
    · simp
    · simp [hq1]
    · simp [hq2]
  · rintro rfl
    obtain ⟨u, hu⟩ := Projectivization.exists_smul_eq_mk_rep ℝ ![(1 : ℝ), 0, 0]
      (fun h ↦ one_ne_zero (congrFun h 0))
    have h1 : Projectivization.rep
        (Projectivization.mk ℝ ![(1 : ℝ), 0, 0] (fun h ↦ one_ne_zero (congrFun h 0))) 1 = 0 := by
      rw [← hu]; simp
    have h2 : Projectivization.rep
        (Projectivization.mk ℝ ![(1 : ℝ), 0, 0] (fun h ↦ one_ne_zero (congrFun h 0))) 2 = 0 := by
      rw [← hu]; simp
    simp [h1, h2]

/-- For every $b \in \mathbb{R}$ and $\mathfrak{a}_{3,8}(b)$, rescaling-equivalence classes of
Nijenhuis eigenbases are in one-to-one correspondence with ordered triples of non-collinear points
of $\mathbb{R}P^2$ lying on the union of the two intersecting lines
`a38LinePlus ∪ a38LineMinus`. -/
noncomputable def a38ModuliEquivLinesTriples (b : ℝ) :
    Quotient (realNijenhuisRescaleSetoid (isJacobiMatrix_matTypeVI b)) ≃
      {q : Fin 3 → ℙ ℝ (Fin 3 → ℝ) //
        IsNonCollinearTriple q ∧ ∀ k : Fin 3, q k ∈ a38LinePlus ∪ a38LineMinus} :=
  (realModuliEquivQuadTriples (isJacobiMatrix_matTypeVI b)).trans
    (Equiv.subtypeEquivRight fun _ ↦ by
      simp only [projQuadVanishes_matTypeVI_iff])

end GeometricModuli

end Papers.arxiv_2410_10536
