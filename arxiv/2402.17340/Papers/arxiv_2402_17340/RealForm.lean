module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroyuki Ochiai, "A D-module approach to
   invariant distributions with finitely many orbits", arXiv:2402.17340 (v2),
   https://arxiv.org/abs/2402.17340. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Algebra.Lie.RealForm
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2402_17340.LieAlgebra

/-!
# Real Forms $X_\mathbb{R}$, $\mathfrak{g}_\mathbb{R}$, and $\mathfrak{h}_{i\mathbb{R}}$ for $n = 2$

Formalization of Section 2.2 of Hiroyuki Ochiai, *A D-module approach to invariant distributions
with finitely many orbits* (`arXiv:2402.17340v2`), under standard Lean axioms:

- The conjugation involution $J$ on $X = \mathbb{C}^4$, its real form $X_\mathbb{R}$, and the real
  Lie algebra
  $\mathfrak{g}_\mathbb{R} = \{A \in \mathfrak{gl}(4, \mathbb{C}) \mid J \overline{A} J = A\}$.
- The real intersections $\mathfrak{h}_{i\mathbb{R}} = \mathfrak{h}_i \cap \mathfrak{g}_\mathbb{R}$
  ($i = 1, 2, 3$): explicit matrix characterizations, proofs that $\mathfrak{h}_{2\mathbb{R}}$ and
  $\mathfrak{h}_{3\mathbb{R}}$ are real forms of $\mathfrak{h}_2$ and $\mathfrak{h}_3$, and proof
  that $\mathfrak{h}_{1\mathbb{R}} = \mathfrak{h}_{2\mathbb{R}}$ is not a real form of
  $\mathfrak{h}_1$.
- Explicit matrix descriptions of $\iota(\mathfrak{g}_\mathbb{R})$,
  $\iota(\mathfrak{h}_{2\mathbb{R}})$, and $\iota(\mathfrak{h}_{3\mathbb{R}})$, together with real
  dimensions $\dim_\mathbb{R} \mathfrak{h}_{1\mathbb{R}} =
  \dim_\mathbb{R} \mathfrak{h}_{2\mathbb{R}} = 6$ and
  $\dim_\mathbb{R} \mathfrak{h}_{3\mathbb{R}} = 4$.

## Main declarations

- `Papers.arxiv_2402_17340.involutionJ`, `Papers.arxiv_2402_17340.XReal`,
  `Papers.arxiv_2402_17340.isRealForm_XReal`, `Papers.arxiv_2402_17340.finrank_XReal`:
  conjugation matrix $J$ and real form $X_\mathbb{R} \subset \mathbb{C}^4$.
- `Papers.arxiv_2402_17340.gReal`, `Papers.arxiv_2402_17340.h1Real`,
  `Papers.arxiv_2402_17340.h2Real`, `Papers.arxiv_2402_17340.h3Real`: real Lie subalgebras with
  `mem_gReal_iff`, `mem_h2Real_iff`, `mem_h2Real_alt_iff`, `isLieRealForm_h2Real`,
  `h1Real_eq_h2Real`, `not_isLieRealForm_h1Real`, `mem_h3Real_iff`, `isLieRealForm_h3Real`.
- `Papers.arxiv_2402_17340.iotaReal`, `Papers.arxiv_2402_17340.mem_map_iota_gReal_iff`,
  `Papers.arxiv_2402_17340.mem_map_iota_h2Real_iff`,
  `Papers.arxiv_2402_17340.mem_map_iota_h3Real_iff`,
  `Papers.arxiv_2402_17340.finrank_h1Real`, `Papers.arxiv_2402_17340.finrank_h2Real`,
  `Papers.arxiv_2402_17340.finrank_h3Real`: $\iota$-images and real dimensions.

## Source correspondence

- `main.tex` (§2.2, lines 222–319, including the Lemma on
  lines 247–286).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_17340

attribute [local instance 100] LieRing.ofAssociativeRing

/-- `iota` viewed as a real Lie algebra homomorphism on $\mathfrak{gl}(4, \mathbb{C})$. -/
noncomputable def iotaReal : Matrix (Fin 4) (Fin 4) ℂ →ₗ⁅ℝ⁆ Matrix (Fin 4) (Fin 4) ℂ where
  __ := iota.toLinearMap.restrictScalars ℝ
  map_lie' {x y} := iota.map_lie x y

@[simp, grind =]
theorem iotaReal_apply (A : Matrix (Fin 4) (Fin 4) ℂ) :
    iotaReal A = iota A := by
  rfl

/-- The involution matrix $J = \begin{pmatrix} 0 & I_2 \\ I_2 & 0 \end{pmatrix}$ defining the real
form $X_\mathbb{R}$ of $X = \mathbb{C}^4$. -/
def involutionJ : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j : Fin 4 ↦ if (i.val + 2) % 4 = j.val then (1 : ℂ) else 0

@[simp, grind =]
theorem involutionJ_apply (i j : Fin 4) :
    involutionJ i j = if (i.val + 2) % 4 = j.val then (1 : ℂ) else 0 := by
  rfl

/-- `involutionJ` is real and involutive: $J \overline{J} = I_4$. -/
theorem involutionJ_mul_map_star : involutionJ * involutionJ.map star = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]

/-- `involutionJ` satisfies $J^2 = I_4$. -/
@[simp]
theorem involutionJ_mul_involutionJ : involutionJ * involutionJ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]

/-- The real vector space $X_\mathbb{R} = \{z \in \mathbb{C}^4 \mid z = J \overline{z}\}$. -/
noncomputable def XReal : Submodule ℝ (Fin 4 → ℂ) :=
  Submodule.matrixVecRealForm involutionJ

/-- Definitional characterization of `XReal` via `Submodule.matrixVecRealForm`. -/
theorem XReal_def : XReal = Submodule.matrixVecRealForm involutionJ := by
  rfl

/-- Conjugation fixed-point characterization of membership in `XReal`. -/
theorem mem_XReal_iff_conjInvolution (z : Fin 4 → ℂ) :
    z ∈ XReal ↔ LinearMap.matrixVecConjInvolution involutionJ z = z := by
  exact Submodule.mem_matrixVecRealForm involutionJ z

/-- Explicit coordinate characterization of $X_\mathbb{R}$:
$z \in X_\mathbb{R} \iff z_3 = \overline{z_1} \land z_4 = \overline{z_2}$. -/
theorem mem_XReal_iff (z : Fin 4 → ℂ) :
    z ∈ XReal ↔ z 2 = star (z 0) ∧ z 3 = star (z 1) := by
  rw [XReal, Submodule.mem_matrixVecRealForm]
  constructor
  · intro hz
    have h2 := congrFun hz 2
    have h3 := congrFun hz 3
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, involutionJ_apply, Pi.star_apply]
      at h2 h3
    norm_num at h2 h3
    exact ⟨h2.symm, h3.symm⟩
  · rintro ⟨h2, h3⟩
    ext i
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, h2, h3]

/-- $X_\mathbb{R}$ is a real form of $X = \mathbb{C}^4$. -/
theorem isRealForm_XReal : XReal.IsRealForm := by
  exact Submodule.isRealForm_matrixVecRealForm involutionJ_mul_map_star

/-- $\dim_\mathbb{R} X_\mathbb{R} = 4$. -/
theorem finrank_XReal : Module.finrank ℝ XReal = 4 := by
  exact Submodule.finrank_matrixVecRealForm involutionJ_mul_map_star

/-- The real Lie algebra
$\mathfrak{g}_\mathbb{R} = \{A \in \mathfrak{gl}(4, \mathbb{C}) \mid J \overline{A} J = A\}$. -/
noncomputable def gReal : LieSubalgebra ℝ (Matrix (Fin 4) (Fin 4) ℂ) :=
  LieSubalgebra.matrixLieRealForm involutionJ involutionJ_mul_map_star

/-- Definitional characterization of `gReal` via `LieSubalgebra.matrixLieRealForm`. -/
theorem gReal_def :
    gReal = LieSubalgebra.matrixLieRealForm involutionJ involutionJ_mul_map_star := by
  rfl

/-- $\mathfrak{g}_\mathbb{R}$ is a Lie real form of $\mathfrak{gl}(4, \mathbb{C})$. -/
theorem isLieRealForm_gReal : gReal.IsLieRealForm := by
  exact LieSubalgebra.isLieRealForm_matrixLieRealForm involutionJ_mul_map_star

/-- Conjugation-involution characterization of `gReal`. -/
theorem mem_gReal_iff_conjInvolution (A : Matrix (Fin 4) (Fin 4) ℂ) :
    A ∈ gReal ↔ LinearMap.matrixLieConjInvolution involutionJ A = A := by
  rfl

/-- Explicit block-conjugate matrix characterization of $\mathfrak{g}_\mathbb{R}$. -/
theorem mem_gReal_iff (A : Matrix (Fin 4) (Fin 4) ℂ) :
    A ∈ gReal ↔
      A 2 0 = star (A 0 2) ∧ A 2 1 = star (A 0 3) ∧ A 2 2 = star (A 0 0) ∧
      A 2 3 = star (A 0 1) ∧ A 3 0 = star (A 1 2) ∧ A 3 1 = star (A 1 3) ∧
      A 3 2 = star (A 1 0) ∧ A 3 3 = star (A 1 1) := by
  rw [gReal, LieSubalgebra.mem_matrixLieRealForm]
  constructor
  · intro hA
    have entry (i j : Fin 4) : (involutionJ * A.map star * involutionJ.map star) i j = A i j :=
      congrFun (congrFun hA i) j
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [Matrix.mul_apply, Fin.sum_univ_four] using (entry 2 0).symm
    · simpa [Matrix.mul_apply, Fin.sum_univ_four] using (entry 2 1).symm
    · simpa [Matrix.mul_apply, Fin.sum_univ_four] using (entry 2 2).symm
    · simpa [Matrix.mul_apply, Fin.sum_univ_four] using (entry 2 3).symm
    · simpa [Matrix.mul_apply, Fin.sum_univ_four] using (entry 3 0).symm
    · simpa [Matrix.mul_apply, Fin.sum_univ_four] using (entry 3 1).symm
    · simpa [Matrix.mul_apply, Fin.sum_univ_four] using (entry 3 2).symm
    · simpa [Matrix.mul_apply, Fin.sum_univ_four] using (entry 3 3).symm
  · rintro ⟨h20, h21, h22, h23, h30, h31, h32, h33⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four,
        h20, h21, h22, h23, h30, h31, h32, h33]

/-- Real intersection $\mathfrak{h}_{1\mathbb{R}} = \mathfrak{h}_1 \cap \mathfrak{g}_\mathbb{R}$.
-/
noncomputable def h1Real : LieSubalgebra ℝ (Matrix (Fin 4) (Fin 4) ℂ) :=
  h1.restrictScalars ℝ ⊓ gReal

/-- Real intersection $\mathfrak{h}_{2\mathbb{R}} = \mathfrak{h}_2 \cap \mathfrak{g}_\mathbb{R}$.
-/
noncomputable def h2Real : LieSubalgebra ℝ (Matrix (Fin 4) (Fin 4) ℂ) :=
  h2.restrictScalars ℝ ⊓ gReal

/-- Real intersection $\mathfrak{h}_{3\mathbb{R}} = \mathfrak{h}_3 \cap \mathfrak{g}_\mathbb{R}$.
-/
noncomputable def h3Real : LieSubalgebra ℝ (Matrix (Fin 4) (Fin 4) ℂ) :=
  h3.restrictScalars ℝ ⊓ gReal

@[simp, grind =]
theorem mem_h1Real_iff_inf (A : Matrix (Fin 4) (Fin 4) ℂ) :
    A ∈ h1Real ↔ A ∈ h1 ∧ A ∈ gReal := by
  rfl

@[simp, grind =]
theorem mem_h2Real_iff_inf (A : Matrix (Fin 4) (Fin 4) ℂ) :
    A ∈ h2Real ↔ A ∈ h2 ∧ A ∈ gReal := by
  rfl

@[simp, grind =]
theorem mem_h3Real_iff_inf (A : Matrix (Fin 4) (Fin 4) ℂ) :
    A ∈ h3Real ↔ A ∈ h3 ∧ A ∈ gReal := by
  rfl

/-- Explicit matrix characterization of $\mathfrak{h}_{2\mathbb{R}}$ parameterized by
$(a_{11}, a_{22}, a_{14})$. -/
theorem mem_h2Real_iff (A : Matrix (Fin 4) (Fin 4) ℂ) :
    A ∈ h2Real ↔
      A 0 1 = 0 ∧ A 0 2 = 0 ∧ A 1 0 = 0 ∧ A 1 2 = 0 ∧ A 1 3 = 0 ∧
      A 2 0 = 0 ∧ A 2 3 = 0 ∧ A 3 0 = 0 ∧ A 3 1 = 0 ∧ A 3 2 = 0 ∧
      A 2 1 = star (A 0 3) ∧ A 2 2 = star (A 0 0) ∧ A 3 3 = star (A 1 1) := by
  rw [h2Real, LieSubalgebra.mem_inf, LieSubalgebra.mem_restrictScalars, mem_h2_iff, mem_gReal_iff]
  constructor
  · rintro ⟨⟨h01, h02, h10, h12, h13, h20, h23, h30, h31, h32⟩,
      ⟨_, g21, g22, _, _, _, _, g33⟩⟩
    exact ⟨h01, h02, h10, h12, h13, h20, h23, h30, h31, h32, g21, g22, g33⟩
  · rintro ⟨h01, h02, h10, h12, h13, h20, h23, h30, h31, h32, g21, g22, g33⟩
    refine ⟨⟨h01, h02, h10, h12, h13, h20, h23, h30, h31, h32⟩, ?_⟩
    simp [h20, g21, g22, h23, h01, h02, h30, h31, h32, h12, h13, h10, g33]

/-- Second explicit matrix characterization of $\mathfrak{h}_{2\mathbb{R}}$ parameterized by
$(a_{11}, a_{44}, a_{14})$ with $a_{22} = \overline{a_{44}}$. -/
theorem mem_h2Real_alt_iff (A : Matrix (Fin 4) (Fin 4) ℂ) :
    A ∈ h2Real ↔
      A 0 1 = 0 ∧ A 0 2 = 0 ∧ A 1 0 = 0 ∧ A 1 2 = 0 ∧ A 1 3 = 0 ∧
      A 2 0 = 0 ∧ A 2 3 = 0 ∧ A 3 0 = 0 ∧ A 3 1 = 0 ∧ A 3 2 = 0 ∧
      A 2 1 = star (A 0 3) ∧ A 2 2 = star (A 0 0) ∧ A 1 1 = star (A 3 3) := by
  rw [mem_h2Real_iff]
  have hstar : A 3 3 = star (A 1 1) ↔ A 1 1 = star (A 3 3) :=
    ⟨fun h ↦ by simpa using (congrArg star h).symm,
     fun h ↦ by simpa using (congrArg star h).symm⟩
  simp only [hstar]

/-- Equality $\mathfrak{h}_{1\mathbb{R}} = \mathfrak{h}_{2\mathbb{R}}$. -/
theorem h1Real_eq_h2Real : h1Real = h2Real := by
  ext A
  rw [h1Real, h2Real, LieSubalgebra.mem_inf, LieSubalgebra.mem_inf,
    LieSubalgebra.mem_restrictScalars, LieSubalgebra.mem_restrictScalars,
    mem_h1_iff, mem_h2_iff, mem_gReal_iff]
  constructor
  · rintro ⟨⟨h01, h02, h10, h12, h30, h31, h32⟩, ⟨g20, g21, g22, g23, g30, g31, g32, g33⟩⟩
    have h13 : A 1 3 = 0 := by simpa [h31] using (congrArg star g31).symm
    have h20 : A 2 0 = 0 := by simpa [h02] using g20
    have h23 : A 2 3 = 0 := by simpa [h01] using g23
    exact ⟨⟨h01, h02, h10, h12, h13, h20, h23, h30, h31, h32⟩,
      ⟨g20, g21, g22, g23, g30, g31, g32, g33⟩⟩
  · rintro ⟨⟨h01, h02, h10, h12, _, _, _, h30, h31, h32⟩, hg⟩
    exact ⟨⟨h01, h02, h10, h12, h30, h31, h32⟩, hg⟩

/-- $\mathfrak{h}_{2\mathbb{R}}$ is a Lie real form of $\mathfrak{h}_2$. -/
theorem isLieRealForm_h2Real : h2Real.IsLieRealFormOf h2 := by
  refine LieSubalgebra.isLieRealFormOf_inf_matrixLieRealForm involutionJ_mul_map_star
    fun A hA ↦ ?_
  rcases (mem_h2_iff A).mp hA with ⟨h01, h02, h10, h12, h13, h20, h23, h30, h31, h32⟩
  refine (mem_h2_iff _).mpr ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [LinearMap.matrixLieConjInvolution_apply, Matrix.mul_apply, Fin.sum_univ_four,
      h01, h02, h10, h12, h13, h20, h23, h30, h31, h32]

/-- $\mathfrak{h}_{1\mathbb{R}}$ is not a Lie real form of $\mathfrak{h}_1$. -/
theorem not_isLieRealForm_h1Real : ¬ h1Real.IsLieRealFormOf h1 := by
  change ¬ (h1.restrictScalars ℝ ⊓ gReal).IsLieRealFormOf h1
  rw [gReal, LieSubalgebra.isLieRealFormOf_inf_matrixLieRealForm_iff
    involutionJ_mul_map_star h1]
  push Not
  refine ⟨E4 1 3, (mem_h1_iff _).mpr (by simp), ?_⟩
  intro hmem
  have h31 := ((mem_h1_iff _).mp hmem).2.2.2.2.2.1
  simp [LinearMap.matrixLieConjInvolution_apply, Matrix.mul_apply, Fin.sum_univ_four] at h31

/-- Explicit matrix characterization of $\mathfrak{h}_{3\mathbb{R}}$. -/
theorem mem_h3Real_iff (A : Matrix (Fin 4) (Fin 4) ℂ) :
    A ∈ h3Real ↔
      A 0 1 = 0 ∧ A 0 2 = 0 ∧ A 1 0 = 0 ∧ A 1 2 = 0 ∧ A 1 3 = 0 ∧
      A 2 0 = 0 ∧ A 2 3 = 0 ∧ A 3 0 = 0 ∧ A 3 1 = 0 ∧ A 3 2 = 0 ∧
      A 1 1 = A 0 0 ∧ A 2 1 = star (A 0 3) ∧
      A 2 2 = star (A 0 0) ∧ A 3 3 = star (A 0 0) := by
  rw [h3Real, LieSubalgebra.mem_inf, LieSubalgebra.mem_restrictScalars, mem_h3_iff]
  constructor
  · rintro ⟨⟨h2A, h00, h22⟩, hg⟩
    have hm := (mem_h2Real_iff A).mp ⟨h2A, hg⟩
    rcases hm with ⟨h01, h02, h10, h12, h13, h20, h23, h30, h31, h32, g21, g22, _⟩
    exact ⟨h01, h02, h10, h12, h13, h20, h23, h30, h31, h32, h00.symm, g21, g22,
      h22.symm.trans g22⟩
  · rintro ⟨h01, h02, h10, h12, h13, h20, h23, h30, h31, h32, h11, g21, g22, g33⟩
    have hm := (mem_h2Real_iff A).mpr ⟨h01, h02, h10, h12, h13, h20, h23, h30, h31, h32,
      g21, g22, by simp [h11, g33]⟩
    exact ⟨⟨hm.1, h11.symm, g22.trans g33.symm⟩, hm.2⟩

/-- $\mathfrak{h}_{3\mathbb{R}}$ is a Lie real form of $\mathfrak{h}_3$. -/
theorem isLieRealForm_h3Real : h3Real.IsLieRealFormOf h3 := by
  refine LieSubalgebra.isLieRealFormOf_inf_matrixLieRealForm involutionJ_mul_map_star
    fun A hA ↦ ?_
  rcases (mem_h3_iff A).mp hA with ⟨hA2, h00, h22⟩
  rcases (mem_h2_iff A).mp hA2 with ⟨h01, h02, h10, h12, h13, h20, h23, h30, h31, h32⟩
  refine (mem_h3_iff _).mpr ⟨(mem_h2_iff _).mpr ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ?_, ?_⟩ <;>
    simp [LinearMap.matrixLieConjInvolution_apply, Matrix.mul_apply, Fin.sum_univ_four,
      h01, h02, h10, h12, h13, h20, h23, h30, h31, h32, h00, h22]

/-- Matrix characterization of $\iota(\mathfrak{g}_\mathbb{R})$. -/
theorem mem_map_iota_gReal_iff (A : Matrix (Fin 4) (Fin 4) ℂ) :
    A ∈ gReal.map iotaReal ↔
      A 0 0 = star (A 2 2) ∧ A 0 1 = star (A 2 3) ∧ A 0 2 = star (A 2 0) ∧
      A 0 3 = star (A 2 1) ∧ A 3 0 = star (A 1 2) ∧ A 3 1 = star (A 1 3) ∧
      A 3 2 = star (A 1 0) ∧ A 3 3 = star (A 1 1) := by
  constructor
  · rintro ⟨B, hB, rfl⟩
    obtain ⟨h20, h21, h22, h23, h30, h31, h32, h33⟩ := (mem_gReal_iff B).mp hB
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [Equiv.swap_apply_def, h20, h21, h22, h23, h30, h31, h32, h33]
  · rintro ⟨h00, h01, h02, h03, h30, h31, h32, h33⟩
    refine ⟨iota A, (mem_gReal_iff _).mpr ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · simpa [Equiv.swap_apply_def] using h02
    · simpa [Equiv.swap_apply_def] using h01
    · simpa [Equiv.swap_apply_def] using h00
    · simpa [Equiv.swap_apply_def] using h03
    · simpa [Equiv.swap_apply_def] using h32
    · simpa [Equiv.swap_apply_def] using h31
    · simpa [Equiv.swap_apply_def] using h30
    · simpa [Equiv.swap_apply_def] using h33
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Equiv.swap_apply_def]

/-- Matrix characterization of $\iota(\mathfrak{h}_{2\mathbb{R}})$. -/
theorem mem_map_iota_h2Real_iff (A : Matrix (Fin 4) (Fin 4) ℂ) :
    A ∈ h2Real.map iotaReal ↔
      A 0 2 = 0 ∧ A 0 3 = 0 ∧ A 1 0 = 0 ∧ A 1 2 = 0 ∧ A 1 3 = 0 ∧
      A 2 0 = 0 ∧ A 2 1 = 0 ∧ A 3 0 = 0 ∧ A 3 1 = 0 ∧ A 3 2 = 0 ∧
      A 0 0 = star (A 2 2) ∧ A 0 1 = star (A 2 3) ∧ A 1 1 = star (A 3 3) := by
  constructor
  · rintro ⟨B, hB, rfl⟩
    obtain ⟨h01, h02, h10, h12, h13, h20, h23, h30, h31, h32, g21, g22, g33⟩ :=
      (mem_h2Real_iff B).mp hB
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [Equiv.swap_apply_def,
        h01, h02, h10, h12, h13, h20, h23, h30, h31, h32, g21, g22, g33]
  · rintro ⟨h02, h03, h10, h12, h13, h20, h21, h30, h31, h32, g00, g01, g11⟩
    refine ⟨iota A, (mem_h2Real_iff _).mpr ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      ?_⟩
    · simp [Equiv.swap_apply_def, h21]
    · simp [h20]
    · simp [Equiv.swap_apply_def, h12]
    · simp [Equiv.swap_apply_def, h10]
    · simp [Equiv.swap_apply_def, h13]
    · simp [h02]
    · simp [Equiv.swap_apply_def, h03]
    · simp [Equiv.swap_apply_def, h32]
    · simp [Equiv.swap_apply_def, h31]
    · simp [Equiv.swap_apply_def, h30]
    · simpa [Equiv.swap_apply_def] using g01
    · simpa using g00
    · simpa [Equiv.swap_apply_def] using (congrArg star g11).symm
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Equiv.swap_apply_def]

/-- Matrix characterization of $\iota(\mathfrak{h}_{3\mathbb{R}})$. -/
theorem mem_map_iota_h3Real_iff (A : Matrix (Fin 4) (Fin 4) ℂ) :
    A ∈ h3Real.map iotaReal ↔
      A 0 2 = 0 ∧ A 0 3 = 0 ∧ A 1 0 = 0 ∧ A 1 2 = 0 ∧ A 1 3 = 0 ∧
      A 2 0 = 0 ∧ A 2 1 = 0 ∧ A 3 0 = 0 ∧ A 3 1 = 0 ∧ A 3 2 = 0 ∧
      A 1 1 = A 2 2 ∧ A 0 0 = star (A 2 2) ∧ A 0 1 = star (A 2 3) ∧ A 3 3 = star (A 2 2) := by
  constructor
  · rintro ⟨B, hB, rfl⟩
    obtain ⟨h01, h02, h10, h12, h13, h20, h23, h30, h31, h32, h11, g21, g22, g33⟩ :=
      (mem_h3Real_iff B).mp hB
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [Equiv.swap_apply_def,
        h01, h02, h10, h12, h13, h20, h23, h30, h31, h32, h11, g21, g22, g33]
  · rintro ⟨h02, h03, h10, h12, h13, h20, h21, h30, h31, h32, h11, g00, g01, g33⟩
    refine ⟨iota A, (mem_h3Real_iff _).mpr
      ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · simp [Equiv.swap_apply_def, h21]
    · simp [h20]
    · simp [Equiv.swap_apply_def, h12]
    · simp [Equiv.swap_apply_def, h10]
    · simp [Equiv.swap_apply_def, h13]
    · simp [h02]
    · simp [Equiv.swap_apply_def, h03]
    · simp [Equiv.swap_apply_def, h32]
    · simp [Equiv.swap_apply_def, h31]
    · simp [Equiv.swap_apply_def, h30]
    · simp [Equiv.swap_apply_def, h11]
    · simpa [Equiv.swap_apply_def] using g01
    · simpa using g00
    · simpa [Equiv.swap_apply_def] using g33
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Equiv.swap_apply_def]

/-- $\dim_\mathbb{R} \mathfrak{h}_{2\mathbb{R}} = 6$. -/
theorem finrank_h2Real : Module.finrank ℝ h2Real = 6 := by
  have h := LieSubalgebra.finrank_inf_matrixLieRealForm_eq involutionJ_mul_map_star (H := h2)
    fun A hA ↦ by
      rcases (mem_h2_iff A).mp hA with ⟨h01, h02, h10, h12, h13, h20, h23, h30, h31, h32⟩
      refine (mem_h2_iff _).mpr ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [LinearMap.matrixLieConjInvolution_apply, Matrix.mul_apply, Fin.sum_univ_four,
          h01, h02, h10, h12, h13, h20, h23, h30, h31, h32]
  change Module.finrank ℝ ↥(h2.restrictScalars ℝ ⊓ gReal) = 6
  rw [gReal, h, finrank_h2]

/-- $\dim_\mathbb{R} \mathfrak{h}_{1\mathbb{R}} = 6$. -/
theorem finrank_h1Real : Module.finrank ℝ h1Real = 6 := by
  rw [h1Real_eq_h2Real, finrank_h2Real]

/-- $\dim_\mathbb{R} \mathfrak{h}_{3\mathbb{R}} = 4$. -/
theorem finrank_h3Real : Module.finrank ℝ h3Real = 4 := by
  have h := LieSubalgebra.finrank_inf_matrixLieRealForm_eq involutionJ_mul_map_star (H := h3)
    fun A hA ↦ by
      rcases (mem_h3_iff A).mp hA with ⟨hA2, h00, h22⟩
      rcases (mem_h2_iff A).mp hA2 with ⟨h01, h02, h10, h12, h13, h20, h23, h30, h31, h32⟩
      refine (mem_h3_iff _).mpr ⟨(mem_h2_iff _).mpr ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
        ?_, ?_⟩ <;>
        simp [LinearMap.matrixLieConjInvolution_apply, Matrix.mul_apply, Fin.sum_univ_four,
          h01, h02, h10, h12, h13, h20, h23, h30, h31, h32, h00, h22]
  change Module.finrank ℝ ↥(h3.restrictScalars ℝ ⊓ gReal) = 4
  rw [gReal, h, finrank_h3]

end Papers.arxiv_2402_17340
