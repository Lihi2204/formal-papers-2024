module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroyuki Ochiai, "A D-module approach to
   invariant distributions with finitely many orbits", arXiv:2402.17340 (v1),
   https://arxiv.org/abs/2402.17340. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Algebra.Lie.Solvable
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Complex Lie Subalgebras and Upper-Triangular Conjugation for $n = 2$

Formalization of Section 2.1 (and complex dimensions from Section 2.2) of Hiroyuki Ochiai,
*A D-module approach to invariant distributions with finitely many orbits* (`arXiv:2402.17340v1`),
under standard Lean axioms:

- The solvable complex Lie subalgebras
  $\mathfrak{h}_3 \subset \mathfrak{h}_2 \subset \mathfrak{h}_1 \subset
  \mathfrak{gl}(4, \mathbb{C})$,
  the diagonal Cartan subalgebra $\mathfrak{a}$, and the nilpotent radical $\mathfrak{n}$ satisfying
  $\mathfrak{h}_1 = \mathfrak{a} \oplus \mathfrak{n}$.
- The coordinate-swapping involution matrix $c$ and the Lie algebra automorphism
  $\iota(A) = c A c^{-1}$ realizing $\iota(\mathfrak{h}_1)$, $\iota(\mathfrak{h}_2)$, and
  $\iota(\mathfrak{h}_3)$ in upper-triangular form.
- Solvability of $\mathfrak{h}_1, \mathfrak{h}_2, \mathfrak{h}_3$ and complex dimensions
  $\dim_\mathbb{C} \mathfrak{h}_1 = 9$, $\dim_\mathbb{C} \mathfrak{h}_2 = 6$, and
  $\dim_\mathbb{C} \mathfrak{h}_3 = 4$.

## Main declarations

- `Papers.arxiv_2402_17340.E4`: standard matrix unit $E_{ij} \in \mathfrak{gl}(4, \mathbb{C})$.
- `Papers.arxiv_2402_17340.cartanA`, `Papers.arxiv_2402_17340.nilpN`,
  `Papers.arxiv_2402_17340.h1`, `Papers.arxiv_2402_17340.h2`,
  `Papers.arxiv_2402_17340.h3`: complex Lie subalgebras in $\mathfrak{gl}(4, \mathbb{C})$ with
  `h1_toSubmodule_eq_sup_disjoint`, `h3_le_h2`, `h2_le_h1`, `instIsSolvableH1`.
- `Papers.arxiv_2402_17340.permC`, `Papers.arxiv_2402_17340.iota`:
  permutation matrix $c$ and Lie automorphism $\iota(A) = c A c^{-1}$ with upper-triangular
  characterizations `mem_map_iota_h1_iff`, `mem_map_iota_h2_iff`, `mem_map_iota_h3_iff`.
- `Papers.arxiv_2402_17340.finrank_h1`, `Papers.arxiv_2402_17340.finrank_h2`,
  `Papers.arxiv_2402_17340.finrank_h3`: complex dimensions $9, 6, 4$.

## Source correspondence

- `main.tex` (§2.1, lines 112–218; §2.2 complex dimensions,
  lines 313–316).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_17340

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Standard $(i, j)$ matrix unit $E_{ij}$ in $\mathfrak{gl}(4, \mathbb{C})$ (0-indexed). -/
def E4 (i j : Fin 4) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.single i j (1 : ℂ)

/-- Unfolding of `E4` as `Matrix.single`. -/
theorem E4_def (i j : Fin 4) : E4 i j = Matrix.single i j (1 : ℂ) := by
  rfl

@[simp, grind =]
theorem E4_apply (i j k l : Fin 4) :
    E4 i j k l = if i = k ∧ j = l then 1 else 0 := by
  simp [E4, Matrix.single_apply]

/-- Product of two matrix units in $\mathfrak{gl}(4, \mathbb{C})$. -/
theorem E4_mul_E4 (i j k l : Fin 4) :
    E4 i j * E4 k l = if j = k then E4 i l else 0 := by
  ext a b
  simp only [Matrix.mul_apply, E4_apply]
  split_ifs with h
  · subst h
    rw [Finset.sum_eq_single j]
    · by_cases hia : i = a <;> by_cases hlb : l = b <;> simp [hia, hlb]
    · intro x _ hx; simp [hx.symm]
    · intro hx; exact absurd (Finset.mem_univ j) hx
  · rw [Finset.sum_eq_zero]
    · simp
    · intro x _
      by_cases hj : j = x
      · subst hj; simp [Ne.symm h]
      · simp [hj]

/-- Lie bracket of two matrix units in $\mathfrak{gl}(4, \mathbb{C})$. -/
theorem lie_E4_E4 (i j k l : Fin 4) :
    ⁅E4 i j, E4 k l⁆ =
      (if j = k then E4 i l else 0) - (if l = i then E4 k j else 0) := by
  change E4 i j * E4 k l - E4 k l * E4 i j = _
  rw [E4_mul_E4, E4_mul_E4]

/-- The diagonal Cartan subalgebra
$\mathfrak{a} = \mathbb{C} E_{11} \oplus \mathbb{C} E_{22} \oplus \mathbb{C} E_{33} \oplus
\mathbb{C} E_{44}$ of $\mathfrak{gl}(4, \mathbb{C})$. -/
def cartanA : LieSubalgebra ℂ (Matrix (Fin 4) (Fin 4) ℂ) where
  carrier := {A | ∀ i j : Fin 4, i ≠ j → A i j = 0}
  zero_mem' := fun _ _ _ ↦ rfl
  add_mem' hA hB i j hij := by simp [hA i j hij, hB i j hij]
  smul_mem' c {A} hA i j hij := by simp [hA i j hij]
  lie_mem' {A B} hA hB i j hij := by
    change (A * B - B * A) i j = 0
    simp only [Matrix.sub_apply, Matrix.mul_apply]
    have hAB : ∑ k : Fin 4, A i k * B k j = 0 := Finset.sum_eq_zero fun k _ ↦ by
      by_cases hik : i = k
      · subst hik; simp [hB i j hij]
      · simp [hA i k hik]
    have hBA : ∑ k : Fin 4, B i k * A k j = 0 := Finset.sum_eq_zero fun k _ ↦ by
      by_cases hik : i = k
      · subst hik; simp [hA i j hij]
      · simp [hB i k hik]
    rw [hAB, hBA, sub_zero]

@[simp, grind =]
theorem mem_cartanA_iff (A : Matrix (Fin 4) (Fin 4) ℂ) :
    A ∈ cartanA ↔ ∀ i j : Fin 4, i ≠ j → A i j = 0 := by
  rfl

/-- The solvable Lie subalgebra $\mathfrak{h}_1 \subset \mathfrak{gl}(4, \mathbb{C})$ with
vanishing entries $(1,2), (1,3), (2,1), (2,3), (4,1), (4,2), (4,3)$ in 1-based indexing. -/
def h1 : LieSubalgebra ℂ (Matrix (Fin 4) (Fin 4) ℂ) where
  carrier := {A | A 0 1 = 0 ∧ A 0 2 = 0 ∧ A 1 0 = 0 ∧ A 1 2 = 0 ∧
    A 3 0 = 0 ∧ A 3 1 = 0 ∧ A 3 2 = 0}
  zero_mem' := by simp
  add_mem' {A B} hA hB := by
    rcases hA with ⟨h01, h02, h10, h12, h30, h31, h32⟩
    rcases hB with ⟨g01, g02, g10, g12, g30, g31, g32⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [*]
  smul_mem' c {A} hA := by
    rcases hA with ⟨h01, h02, h10, h12, h30, h31, h32⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [*]
  lie_mem' {A B} hA hB := by
    rcases hA with ⟨h01, h02, h10, h12, h30, h31, h32⟩
    rcases hB with ⟨g01, g02, g10, g12, g30, g31, g32⟩
    change (A * B - B * A) 0 1 = 0 ∧ (A * B - B * A) 0 2 = 0 ∧ (A * B - B * A) 1 0 = 0 ∧
      (A * B - B * A) 1 2 = 0 ∧ (A * B - B * A) 3 0 = 0 ∧ (A * B - B * A) 3 1 = 0 ∧
      (A * B - B * A) 3 2 = 0
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_four,
        h01, h02, h10, h12, h30, h31, h32, g01, g02, g10, g12, g30, g31, g32]

@[simp, grind =]
theorem mem_h1_iff (A : Matrix (Fin 4) (Fin 4) ℂ) :
    A ∈ h1 ↔ A 0 1 = 0 ∧ A 0 2 = 0 ∧ A 1 0 = 0 ∧ A 1 2 = 0 ∧
      A 3 0 = 0 ∧ A 3 1 = 0 ∧ A 3 2 = 0 := by
  rfl

/-- The nilpotent Lie subalgebra
$\mathfrak{n} = \mathbb{C} E_{14} \oplus \mathbb{C} E_{24} \oplus \mathbb{C} E_{31} \oplus
\mathbb{C} E_{32} \oplus \mathbb{C} E_{34} \subset \mathfrak{h}_1$. -/
def nilpN : LieSubalgebra ℂ (Matrix (Fin 4) (Fin 4) ℂ) where
  carrier := {A | A ∈ h1 ∧ A 0 0 = 0 ∧ A 1 1 = 0 ∧ A 2 2 = 0 ∧ A 3 3 = 0}
  zero_mem' := by simp
  add_mem' {A B} hA hB := by
    refine ⟨h1.add_mem hA.1 hB.1, ?_, ?_, ?_, ?_⟩ <;> simp [hA.2, hB.2]
  smul_mem' c {A} hA := by
    refine ⟨h1.smul_mem c hA.1, ?_, ?_, ?_, ?_⟩ <;> simp [hA.2]
  lie_mem' {A B} hA hB := by
    rcases hA with ⟨⟨h01, h02, h10, h12, h30, h31, h32⟩, h00, h11, h22, h33⟩
    rcases hB with ⟨⟨g01, g02, g10, g12, g30, g31, g32⟩, g00, g11, g22, g33⟩
    refine ⟨h1.lie_mem ⟨h01, h02, h10, h12, h30, h31, h32⟩
      ⟨g01, g02, g10, g12, g30, g31, g32⟩, ?_, ?_, ?_, ?_⟩ <;>
      change (A * B - B * A) _ _ = 0 <;>
      simp [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_four,
        h01, h02, h10, h12, h30, h31, h32, h00, h11, h22, h33,
        g01, g02, g10, g12, g30, g31, g32, g00, g11, g22, g33]

@[simp, grind =]
theorem mem_nilpN_iff (A : Matrix (Fin 4) (Fin 4) ℂ) :
    A ∈ nilpN ↔ A ∈ h1 ∧ A 0 0 = 0 ∧ A 1 1 = 0 ∧ A 2 2 = 0 ∧ A 3 3 = 0 := by
  rfl

/-- Direct-sum decomposition $\mathfrak{h}_1 = \mathfrak{a} \oplus \mathfrak{n}$ as complex
subspaces. -/
theorem h1_toSubmodule_eq_sup_disjoint :
    (h1 : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ)) =
      (cartanA : Submodule ℂ _) ⊔ (nilpN : Submodule ℂ _) ∧
      Disjoint (cartanA : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ)) (nilpN : Submodule ℂ _) := by
  refine ⟨le_antisymm ?_ (sup_le ?_ ?_), ?_⟩
  · intro A hA
    let d : Matrix (Fin 4) (Fin 4) ℂ := Matrix.diagonal fun i ↦ A i i
    have hd : d ∈ cartanA := fun i j hij ↦ by simp [d, hij]
    have hn : A - d ∈ nilpN := by
      rcases (mem_h1_iff A).mp hA with ⟨h01, h02, h10, h12, h30, h31, h32⟩
      refine ⟨(mem_h1_iff _).mpr ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;>
        simp [d, h01, h02, h10, h12, h30, h31, h32]
    have hsplit : A = d + (A - d) := (add_sub_cancel d A).symm
    rw [hsplit]
    exact Submodule.add_mem _ (Submodule.mem_sup_left hd) (Submodule.mem_sup_right hn)
  · intro A hA
    exact (mem_h1_iff A).mpr ⟨hA 0 1 (by decide), hA 0 2 (by decide), hA 1 0 (by decide),
      hA 1 2 (by decide), hA 3 0 (by decide), hA 3 1 (by decide), hA 3 2 (by decide)⟩
  · intro A hA
    exact hA.1
  · rw [Submodule.disjoint_def]
    intro A hA1 hA2
    ext i j
    by_cases hij : i = j
    · subst hij
      fin_cases i <;> simp [hA2.2.1, hA2.2.2.1, hA2.2.2.2.1, hA2.2.2.2.2]
    · exact hA1 i j hij

/-- The intermediate Lie subalgebra
$\mathfrak{h}_2 = \mathfrak{a} \oplus (\mathbb{C} E_{14} \oplus \mathbb{C} E_{32}) \subset
\mathfrak{h}_1$. -/
def h2 : LieSubalgebra ℂ (Matrix (Fin 4) (Fin 4) ℂ) where
  carrier := {A | A 0 1 = 0 ∧ A 0 2 = 0 ∧ A 1 0 = 0 ∧ A 1 2 = 0 ∧ A 1 3 = 0 ∧
    A 2 0 = 0 ∧ A 2 3 = 0 ∧ A 3 0 = 0 ∧ A 3 1 = 0 ∧ A 3 2 = 0}
  zero_mem' := by simp
  add_mem' {A B} hA hB := by
    rcases hA with ⟨h01, h02, h10, h12, h13, h20, h23, h30, h31, h32⟩
    rcases hB with ⟨g01, g02, g10, g12, g13, g20, g23, g30, g31, g32⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [*]
  smul_mem' c {A} hA := by
    rcases hA with ⟨h01, h02, h10, h12, h13, h20, h23, h30, h31, h32⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [*]
  lie_mem' {A B} hA hB := by
    rcases hA with ⟨h01, h02, h10, h12, h13, h20, h23, h30, h31, h32⟩
    rcases hB with ⟨g01, g02, g10, g12, g13, g20, g23, g30, g31, g32⟩
    change (A * B - B * A) 0 1 = 0 ∧ (A * B - B * A) 0 2 = 0 ∧ (A * B - B * A) 1 0 = 0 ∧
      (A * B - B * A) 1 2 = 0 ∧ (A * B - B * A) 1 3 = 0 ∧ (A * B - B * A) 2 0 = 0 ∧
      (A * B - B * A) 2 3 = 0 ∧ (A * B - B * A) 3 0 = 0 ∧ (A * B - B * A) 3 1 = 0 ∧
      (A * B - B * A) 3 2 = 0
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_four,
        h01, h02, h10, h12, h13, h20, h23, h30, h31, h32,
        g01, g02, g10, g12, g13, g20, g23, g30, g31, g32]

@[simp, grind =]
theorem mem_h2_iff (A : Matrix (Fin 4) (Fin 4) ℂ) :
    A ∈ h2 ↔ A 0 1 = 0 ∧ A 0 2 = 0 ∧ A 1 0 = 0 ∧ A 1 2 = 0 ∧ A 1 3 = 0 ∧
      A 2 0 = 0 ∧ A 2 3 = 0 ∧ A 3 0 = 0 ∧ A 3 1 = 0 ∧ A 3 2 = 0 := by
  rfl

/-- Inclusion $\mathfrak{h}_2 \le \mathfrak{h}_1$. -/
theorem h2_le_h1 : h2 ≤ h1 := by
  intro _ hA
  exact ⟨hA.1, hA.2.1, hA.2.2.1, hA.2.2.2.1, hA.2.2.2.2.2.2.2.1,
    hA.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2⟩

/-- The smaller Lie subalgebra
$\mathfrak{h}_3 = (\mathbb{C}(E_{11}+E_{22}) \oplus \mathbb{C}(E_{33}+E_{44})) \oplus
(\mathbb{C} E_{14} \oplus \mathbb{C} E_{32}) \subset \mathfrak{h}_2$. -/
def h3 : LieSubalgebra ℂ (Matrix (Fin 4) (Fin 4) ℂ) where
  carrier := {A | A ∈ h2 ∧ A 0 0 = A 1 1 ∧ A 2 2 = A 3 3}
  zero_mem' := ⟨h2.zero_mem, rfl, rfl⟩
  add_mem' {A B} hA hB := ⟨h2.add_mem hA.1 hB.1, by simp [hA.2.1, hB.2.1],
    by simp [hA.2.2, hB.2.2]⟩
  smul_mem' c {A} hA := ⟨h2.smul_mem c hA.1, by simp [hA.2.1], by simp [hA.2.2]⟩
  lie_mem' {A B} hA hB := by
    refine ⟨h2.lie_mem hA.1 hB.1, ?_, ?_⟩
    · rcases hA with ⟨⟨h01, h02, h10, h12, h13, h20, _, h30, h31, _⟩, h00, _⟩
      rcases hB with ⟨⟨g01, g02, g10, g12, g13, g20, _, g30, g31, _⟩, g00, _⟩
      change (A * B - B * A) 0 0 = (A * B - B * A) 1 1
      simp [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_four,
        h01, h02, h10, h12, h13, h20, h30, h31,
        g01, g02, g10, g12, g13, g20, g30, g31, h00, g00]
    · rcases hA with ⟨⟨_, h02, _, h12, _, h20, h23, h30, h31, h32⟩, _, h22⟩
      rcases hB with ⟨⟨_, g02, _, g12, _, g20, g23, g30, g31, g32⟩, _, g22⟩
      change (A * B - B * A) 2 2 = (A * B - B * A) 3 3
      simp [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_four,
        h02, h12, h20, h23, h30, h31, h32,
        g02, g12, g20, g23, g30, g31, g32, h22, g22]

@[simp, grind =]
theorem mem_h3_iff (A : Matrix (Fin 4) (Fin 4) ℂ) :
    A ∈ h3 ↔ A ∈ h2 ∧ A 0 0 = A 1 1 ∧ A 2 2 = A 3 3 := by
  rfl

/-- Inclusion $\mathfrak{h}_3 \le \mathfrak{h}_2$. -/
theorem h3_le_h2 : h3 ≤ h2 := by
  intro _ hA
  exact hA.1

/-- Explicit spanning characterization of `h1` as the complex linear span of its nine matrix-unit
generators. -/
theorem h1_toSubmodule_eq_span :
    (h1 : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ)) =
      Submodule.span ℂ {E4 0 0, E4 1 1, E4 2 2, E4 3 3,
        E4 0 3, E4 1 3, E4 2 0, E4 2 1, E4 2 3} := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · intro A hA
    rcases (mem_h1_iff A).mp hA with ⟨h01, h02, h10, h12, h30, h31, h32⟩
    have hdecomp : A = A 0 0 • E4 0 0 + A 1 1 • E4 1 1 + A 2 2 • E4 2 2 + A 3 3 • E4 3 3 +
        A 0 3 • E4 0 3 + A 1 3 • E4 1 3 + A 2 0 • E4 2 0 + A 2 1 • E4 2 1 +
        A 2 3 • E4 2 3 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [E4_apply, h01, h02, h10, h12, h30, h31, h32]
    rw [hdecomp]
    have mem (X : Matrix (Fin 4) (Fin 4) ℂ)
        (hX : X ∈ ({E4 0 0, E4 1 1, E4 2 2, E4 3 3,
          E4 0 3, E4 1 3, E4 2 0, E4 2 1, E4 2 3} : Set _)) (c : ℂ) :
        c • X ∈ Submodule.span ℂ {E4 0 0, E4 1 1, E4 2 2, E4 3 3,
          E4 0 3, E4 1 3, E4 2 0, E4 2 1, E4 2 3} :=
      Submodule.smul_mem _ c (Submodule.subset_span hX)
    repeat' apply Submodule.add_mem
    all_goals apply mem _ (by simp)
  · rintro A (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
      simp [mem_h1_iff, E4_apply]

/-- Explicit spanning characterization of `h2`. -/
theorem h2_toSubmodule_eq_span :
    (h2 : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ)) =
      Submodule.span ℂ {E4 0 0, E4 1 1, E4 2 2, E4 3 3, E4 0 3, E4 2 1} := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · intro A hA
    rcases (mem_h2_iff A).mp hA with ⟨h01, h02, h10, h12, h13, h20, h23, h30, h31, h32⟩
    have hdecomp : A = A 0 0 • E4 0 0 + A 1 1 • E4 1 1 + A 2 2 • E4 2 2 + A 3 3 • E4 3 3 +
        A 0 3 • E4 0 3 + A 2 1 • E4 2 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [E4_apply, h01, h02, h10, h12, h13, h20, h23, h30, h31, h32]
    rw [hdecomp]
    have mem (X : Matrix (Fin 4) (Fin 4) ℂ)
        (hX : X ∈ ({E4 0 0, E4 1 1, E4 2 2, E4 3 3, E4 0 3, E4 2 1} : Set _)) (c : ℂ) :
        c • X ∈ Submodule.span ℂ {E4 0 0, E4 1 1, E4 2 2, E4 3 3, E4 0 3, E4 2 1} :=
      Submodule.smul_mem _ c (Submodule.subset_span hX)
    repeat' apply Submodule.add_mem
    all_goals apply mem _ (by simp)
  · rintro A (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp [mem_h2_iff, E4_apply]

/-- Explicit spanning characterization of `h3`. -/
theorem h3_toSubmodule_eq_span :
    (h3 : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ)) =
      Submodule.span ℂ {E4 0 0 + E4 1 1, E4 2 2 + E4 3 3, E4 0 3, E4 2 1} := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · intro A hA
    rcases (mem_h3_iff A).mp hA with
      ⟨⟨h01, h02, h10, h12, h13, h20, h23, h30, h31, h32⟩, h00, h22⟩
    have hdecomp : A = A 0 0 • (E4 0 0 + E4 1 1) + A 3 3 • (E4 2 2 + E4 3 3) +
        A 0 3 • E4 0 3 + A 2 1 • E4 2 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [E4_apply, h01, h02, h10, h12, h13, h20, h23, h30, h31, h32, h00, h22]
    rw [hdecomp]
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  · rintro A (rfl | rfl | rfl | rfl) <;>
      simp [mem_h3_iff, mem_h2_iff, E4_apply]

/-- The permutation matrix $c$ swapping coordinates $z_1$ and $z_3$ (0-indexed `0` and `2`). -/
def permC : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j : Fin 4 ↦ if Equiv.swap (0 : Fin 4) 2 i = j then (1 : ℂ) else 0

@[simp, grind =]
theorem permC_apply (i j : Fin 4) :
    permC i j = if Equiv.swap (0 : Fin 4) 2 i = j then (1 : ℂ) else 0 := by
  rfl

/-- `permC` is an involution: $c^2 = I_4$. -/
@[simp]
theorem permC_mul_permC : permC * permC = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, Equiv.swap_apply_def]

/-- Conjugation by `permC` as a complex Lie algebra automorphism $\iota(A) = c A c^{-1}$ of
$\mathfrak{gl}(4, \mathbb{C})$. -/
def iota : Matrix (Fin 4) (Fin 4) ℂ ≃ₗ⁅ℂ⁆ Matrix (Fin 4) (Fin 4) ℂ where
  toFun A := permC * A * permC
  invFun A := permC * A * permC
  left_inv A := by
    calc
      permC * (permC * A * permC) * permC = (permC * permC) * A * (permC * permC) := by
        simp only [Matrix.mul_assoc]
      _ = A := by rw [permC_mul_permC, Matrix.one_mul, Matrix.mul_one]
  right_inv A := by
    calc
      permC * (permC * A * permC) * permC = (permC * permC) * A * (permC * permC) := by
        simp only [Matrix.mul_assoc]
      _ = A := by rw [permC_mul_permC, Matrix.one_mul, Matrix.mul_one]
  map_add' A B := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' r A := by simp
  map_lie' {A B} := by
    change permC * (A * B - B * A) * permC =
      (permC * A * permC) * (permC * B * permC) - (permC * B * permC) * (permC * A * permC)
    have hmul (X Y : Matrix (Fin 4) (Fin 4) ℂ) :
        (permC * X * permC) * (permC * Y * permC) = permC * (X * Y) * permC := by
      calc
        (permC * X * permC) * (permC * Y * permC)
          = permC * X * (permC * permC) * Y * permC := by simp only [Matrix.mul_assoc]
        _ = permC * (X * Y) * permC := by
            rw [permC_mul_permC, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [hmul A B, hmul B A, Matrix.mul_sub, Matrix.sub_mul]

/-- Matrix multiplication expansion of `iota A`. -/
theorem iota_eq_mul (A : Matrix (Fin 4) (Fin 4) ℂ) :
    iota A = permC * A * permC := by
  rfl

@[simp, grind =]
theorem iota_apply (A : Matrix (Fin 4) (Fin 4) ℂ) (i j : Fin 4) :
    iota A i j = A (Equiv.swap (0 : Fin 4) 2 i) (Equiv.swap (0 : Fin 4) 2 j) := by
  change (permC * A * permC) i j = _
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, Equiv.swap_apply_def]

/-- `iota` is involutive: $\iota^{-1} = \iota$. -/
@[simp]
theorem iota_symm : iota.symm = iota := by
  rfl

/-- Upper-triangular characterization of $\iota(\mathfrak{h}_1)$: vanishing entries below the
diagonal together with $(2,3)$. -/
theorem mem_map_iota_h1_iff (A : Matrix (Fin 4) (Fin 4) ℂ) :
    A ∈ h1.map (iota : Matrix (Fin 4) (Fin 4) ℂ →ₗ⁅ℂ⁆ _) ↔
      A 1 0 = 0 ∧ A 1 2 = 0 ∧ A 2 0 = 0 ∧ A 2 1 = 0 ∧ A 3 0 = 0 ∧ A 3 1 = 0 ∧ A 3 2 = 0 := by
  constructor
  · rintro ⟨B, hB, rfl⟩
    rcases (mem_h1_iff B).mp hB with ⟨h01, h02, h10, h12, h30, h31, h32⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [Equiv.swap_apply_def, h01, h02, h10, h12, h30, h31, h32]
  · rintro ⟨h10, h12, h20, h21, h30, h31, h32⟩
    refine ⟨iota A, (mem_h1_iff _).mpr ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · simp [Equiv.swap_apply_def, h21]
    · simp [h20]
    · simp [Equiv.swap_apply_def, h12]
    · simp [Equiv.swap_apply_def, h10]
    · simp [Equiv.swap_apply_def, h32]
    · simp [Equiv.swap_apply_def, h31]
    · simp [Equiv.swap_apply_def, h30]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Equiv.swap_apply_def]

/-- Block upper-triangular characterization of $\iota(\mathfrak{h}_2)$. -/
theorem mem_map_iota_h2_iff (A : Matrix (Fin 4) (Fin 4) ℂ) :
    A ∈ h2.map (iota : Matrix (Fin 4) (Fin 4) ℂ →ₗ⁅ℂ⁆ _) ↔
      A 0 2 = 0 ∧ A 0 3 = 0 ∧ A 1 0 = 0 ∧ A 1 2 = 0 ∧ A 1 3 = 0 ∧
        A 2 0 = 0 ∧ A 2 1 = 0 ∧ A 3 0 = 0 ∧ A 3 1 = 0 ∧ A 3 2 = 0 := by
  constructor
  · rintro ⟨B, hB, rfl⟩
    rcases (mem_h2_iff B).mp hB with ⟨h01, h02, h10, h12, h13, h20, h23, h30, h31, h32⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [Equiv.swap_apply_def, h01, h02, h10, h12, h13, h20, h23, h30, h31, h32]
  · rintro ⟨h02, h03, h10, h12, h13, h20, h21, h30, h31, h32⟩
    refine ⟨iota A, (mem_h2_iff _).mpr ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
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
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Equiv.swap_apply_def]

/-- Block upper-triangular characterization of $\iota(\mathfrak{h}_3)$. -/
theorem mem_map_iota_h3_iff (A : Matrix (Fin 4) (Fin 4) ℂ) :
    A ∈ h3.map (iota : Matrix (Fin 4) (Fin 4) ℂ →ₗ⁅ℂ⁆ _) ↔
      A ∈ h2.map (iota : Matrix (Fin 4) (Fin 4) ℂ →ₗ⁅ℂ⁆ _) ∧ A 1 1 = A 2 2 ∧ A 0 0 = A 3 3 := by
  constructor
  · rintro ⟨B, hB, rfl⟩
    refine ⟨⟨B, hB.1, rfl⟩, ?_, ?_⟩ <;> simp [Equiv.swap_apply_def, hB.2.1, hB.2.2]
  · rintro ⟨h2A, h12, h03⟩
    rcases (mem_map_iota_h2_iff A).mp h2A with
      ⟨h02, h03z, h10, h12z, h13, h20, h21, h30, h31, h32⟩
    refine ⟨iota A, ⟨(mem_h2_iff _).mpr ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩, ?_⟩
    · simp [Equiv.swap_apply_def, h21]
    · simp [h20]
    · simp [Equiv.swap_apply_def, h12z]
    · simp [Equiv.swap_apply_def, h10]
    · simp [Equiv.swap_apply_def, h13]
    · simp [h02]
    · simp [Equiv.swap_apply_def, h03z]
    · simp [Equiv.swap_apply_def, h32]
    · simp [Equiv.swap_apply_def, h31]
    · simp [Equiv.swap_apply_def, h30]
    · simpa [Equiv.swap_apply_def] using h12.symm
    · simpa [Equiv.swap_apply_def] using h03
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Equiv.swap_apply_def]

/-- $\mathfrak{h}_1$ is a solvable complex Lie algebra. -/
scoped instance instIsSolvableH1 : LieAlgebra.IsSolvable h1 := by
  have hds1 : ∀ x ∈ LieAlgebra.derivedSeries ℂ h1 1,
      (iota (x : Matrix (Fin 4) (Fin 4) ℂ)) 0 0 = 0 ∧
      (iota (x : Matrix (Fin 4) (Fin 4) ℂ)) 1 1 = 0 ∧
      (iota (x : Matrix (Fin 4) (Fin 4) ℂ)) 2 2 = 0 ∧
      (iota (x : Matrix (Fin 4) (Fin 4) ℂ)) 3 3 = 0 := by
    intro x hx
    let S1 : Submodule ℂ h1 :=
      { carrier := {y : h1 | (iota (y : Matrix (Fin 4) (Fin 4) ℂ)) 0 0 = 0 ∧
          (iota (y : Matrix (Fin 4) (Fin 4) ℂ)) 1 1 = 0 ∧
          (iota (y : Matrix (Fin 4) (Fin 4) ℂ)) 2 2 = 0 ∧
          (iota (y : Matrix (Fin 4) (Fin 4) ℂ)) 3 3 = 0}
        zero_mem' := by simp
        add_mem' := fun {a b} ha hb ↦ by
          refine ⟨?_, ?_, ?_, ?_⟩
          · change (iota (a.1 + b.1)) 0 0 = 0
            rw [map_add, Matrix.add_apply, ha.1, hb.1, add_zero]
          · change (iota (a.1 + b.1)) 1 1 = 0
            rw [map_add, Matrix.add_apply, ha.2.1, hb.2.1, add_zero]
          · change (iota (a.1 + b.1)) 2 2 = 0
            rw [map_add, Matrix.add_apply, ha.2.2.1, hb.2.2.1, add_zero]
          · change (iota (a.1 + b.1)) 3 3 = 0
            rw [map_add, Matrix.add_apply, ha.2.2.2, hb.2.2.2, add_zero]
        smul_mem' := fun c {a} ha ↦ by
          refine ⟨?_, ?_, ?_, ?_⟩
          · change (iota (c • a.1)) 0 0 = 0
            rw [map_smul, Matrix.smul_apply, ha.1, smul_zero]
          · change (iota (c • a.1)) 1 1 = 0
            rw [map_smul, Matrix.smul_apply, ha.2.1, smul_zero]
          · change (iota (c • a.1)) 2 2 = 0
            rw [map_smul, Matrix.smul_apply, ha.2.2.1, smul_zero]
          · change (iota (c • a.1)) 3 3 = 0
            rw [map_smul, Matrix.smul_apply, ha.2.2.2, smul_zero] }
    have hsub : (LieAlgebra.derivedSeries ℂ h1 1 : Submodule ℂ h1) ≤ S1 := by
      rw [LieAlgebra.coe_derivedSeries_one_eq, Submodule.span_le]
      rintro z ⟨a, b, rfl⟩
      have ha := (mem_map_iota_h1_iff (iota a.1)).mp ⟨a.1, a.2, rfl⟩
      have hb := (mem_map_iota_h1_iff (iota b.1)).mp ⟨b.1, b.2, rfl⟩
      change (iota (a.1 * b.1 - b.1 * a.1)) 0 0 = 0 ∧
        (iota (a.1 * b.1 - b.1 * a.1)) 1 1 = 0 ∧
        (iota (a.1 * b.1 - b.1 * a.1)) 2 2 = 0 ∧
        (iota (a.1 * b.1 - b.1 * a.1)) 3 3 = 0
      have hmul : ∀ i : Fin 4, (iota (a.1 * b.1 - b.1 * a.1)) i i =
          (iota a.1 * iota b.1 - iota b.1 * iota a.1) i i := fun i ↦ by
        have := iota.map_lie a.1 b.1
        exact congrFun (congrFun this i) i
      simp only [hmul, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_four]
      rcases ha with ⟨ha10, ha12, ha20, ha21, ha30, ha31, ha32⟩
      rcases hb with ⟨hb10, hb12, hb20, hb21, hb30, hb31, hb32⟩
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        simp [ha10, ha12, ha20, ha21, ha30, ha31, ha32,
          hb10, hb12, hb20, hb21, hb30, hb31, hb32] <;> ring
    exact hsub hx
  have hds2 : ∀ x ∈ LieAlgebra.derivedSeries ℂ h1 2,
      ∀ i j : Fin 4, (i ≠ 0 ∨ j ≠ 3) → (iota (x : Matrix (Fin 4) (Fin 4) ℂ)) i j = 0 := by
    intro x hx
    let S2 : Submodule ℂ h1 :=
      { carrier := {y : h1 | ∀ i j : Fin 4, (i ≠ 0 ∨ j ≠ 3) →
            (iota (y : Matrix (Fin 4) (Fin 4) ℂ)) i j = 0}
        zero_mem' := fun _ _ _ ↦ by simp
        add_mem' := fun {a b} ha hb i j hij ↦ by
          change (iota (a.1 + b.1)) i j = 0
          rw [map_add, Matrix.add_apply, ha i j hij, hb i j hij, add_zero]
        smul_mem' := fun c {a} ha i j hij ↦ by
          change (iota (c • a.1)) i j = 0
          rw [map_smul, Matrix.smul_apply, ha i j hij, smul_zero] }
    have hsub : (LieAlgebra.derivedSeries ℂ h1 2 : LieSubmodule ℂ h1 h1).toSubmodule ≤ S2 := by
      have hcomm : (LieAlgebra.derivedSeries ℂ h1 2 : LieSubmodule ℂ h1 h1).toSubmodule =
          (⁅LieAlgebra.derivedSeries ℂ h1 1, LieAlgebra.derivedSeries ℂ h1 1⁆ :
            LieSubmodule ℂ h1 h1).toSubmodule := rfl
      rw [hcomm, LieSubmodule.lieIdeal_oper_eq_linear_span', Submodule.span_le]
      rintro z ⟨a, ha, b, hb, rfl⟩
      have haU := (mem_map_iota_h1_iff (iota a.1)).mp ⟨a.1, a.2, rfl⟩
      have hbU := (mem_map_iota_h1_iff (iota b.1)).mp ⟨b.1, b.2, rfl⟩
      have haD := hds1 a ha
      have hbD := hds1 b hb
      intro i j hij
      have hmul : (iota (a.1 * b.1 - b.1 * a.1)) i j =
          (iota a.1 * iota b.1 - iota b.1 * iota a.1) i j := by
        have := iota.map_lie a.1 b.1
        exact congrFun (congrFun this i) j
      change (iota (a.1 * b.1 - b.1 * a.1)) i j = 0
      rw [hmul, Matrix.sub_apply]
      rcases haU with ⟨ha10, ha12, ha20, ha21, ha30, ha31, ha32⟩
      rcases hbU with ⟨hb10, hb12, hb20, hb21, hb30, hb31, hb32⟩
      rcases haD with ⟨ha00, ha11, ha22, ha33⟩
      rcases hbD with ⟨hb00, hb11, hb22, hb33⟩
      fin_cases i <;> fin_cases j <;> dsimp at hij ⊢ <;>
        simp [-iota_apply, Matrix.mul_apply, Fin.sum_univ_four,
          ha00, ha11, ha22, ha33, ha10, ha12, ha20, ha21, ha30, ha31, ha32,
          hb00, hb11, hb22, hb33, hb10, hb12, hb20, hb21, hb30, hb31, hb32] at hij ⊢
    exact hsub hx
  refine ⟨3, eq_bot_iff.mpr fun x hx ↦ ?_⟩
  have hsub : (LieAlgebra.derivedSeries ℂ h1 3 : LieSubmodule ℂ h1 h1).toSubmodule ≤
      (⊥ : Submodule ℂ h1) := by
    have hcomm : (LieAlgebra.derivedSeries ℂ h1 3 : LieSubmodule ℂ h1 h1).toSubmodule =
        (⁅LieAlgebra.derivedSeries ℂ h1 2, LieAlgebra.derivedSeries ℂ h1 2⁆ :
          LieSubmodule ℂ h1 h1).toSubmodule := rfl
    rw [hcomm, LieSubmodule.lieIdeal_oper_eq_linear_span', Submodule.span_le]
    rintro z ⟨a, ha, b, hb, rfl⟩
    have ha2 := hds2 a ha
    have hb2 := hds2 b hb
    rw [SetLike.mem_coe, Submodule.mem_bot]
    ext i j
    have hiota0 : iota (a.1 * b.1 - b.1 * a.1) = 0 := by
      ext u v
      rw [Matrix.zero_apply]
      have hu : (iota a.1 * iota b.1 - iota b.1 * iota a.1) u v = 0 := by
        simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_four]
        fin_cases u <;> fin_cases v <;>
          simp [ha2 0 0 (by decide), ha2 0 1 (by decide), ha2 0 2 (by decide),
            ha2 1 0 (by decide), ha2 1 1 (by decide), ha2 1 2 (by decide), ha2 1 3 (by decide),
            ha2 2 0 (by decide), ha2 2 1 (by decide), ha2 2 2 (by decide), ha2 2 3 (by decide),
            ha2 3 0 (by decide), ha2 3 1 (by decide), ha2 3 2 (by decide), ha2 3 3 (by decide),
            hb2 0 0 (by decide), hb2 0 1 (by decide), hb2 0 2 (by decide),
            hb2 1 0 (by decide), hb2 1 1 (by decide), hb2 1 2 (by decide), hb2 1 3 (by decide),
            hb2 2 0 (by decide), hb2 2 1 (by decide), hb2 2 2 (by decide), hb2 2 3 (by decide),
            hb2 3 0 (by decide), hb2 3 1 (by decide), hb2 3 2 (by decide), hb2 3 3 (by decide)]
      exact (congrFun (congrFun (iota.map_lie a.1 b.1) u) v).trans hu
    have h0 := congrArg iota.symm hiota0
    simp only [LieEquiv.symm_apply_apply, map_zero] at h0
    exact congrFun (congrFun h0 i) j
  have hxC : x ∈ LieAlgebra.derivedSeries ℂ h1 3 := by
    rw [← SetLike.mem_coe, LieIdeal.coe_derivedSeries_eq_int]
    exact hx
  exact hsub hxC

/-- Solvability of $\mathfrak{h}_2$ inherited from $\mathfrak{h}_2 \le \mathfrak{h}_1$. -/
scoped instance instIsSolvableH2 : LieAlgebra.IsSolvable h2 :=
  (LieSubalgebra.inclusion_injective h2_le_h1).lieAlgebra_isSolvable

/-- Solvability of $\mathfrak{h}_3$ inherited from $\mathfrak{h}_3 \le \mathfrak{h}_2$. -/
scoped instance instIsSolvableH3 : LieAlgebra.IsSolvable h3 :=
  (LieSubalgebra.inclusion_injective h3_le_h2).lieAlgebra_isSolvable

private noncomputable def h1ComplexEquiv : h1 ≃ₗ[ℂ] (Fin 9 → ℂ) where
  toFun A := ![A.1 0 0, A.1 1 1, A.1 2 2, A.1 3 3,
    A.1 0 3, A.1 1 3, A.1 2 0, A.1 2 1, A.1 2 3]
  invFun v := ⟨v 0 • E4 0 0 + v 1 • E4 1 1 + v 2 • E4 2 2 + v 3 • E4 3 3 +
    v 4 • E4 0 3 + v 5 • E4 1 3 + v 6 • E4 2 0 + v 7 • E4 2 1 + v 8 • E4 2 3, by
      change _ ∈ (h1 : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ))
      rw [h1_toSubmodule_eq_span]
      have mem (X : Matrix (Fin 4) (Fin 4) ℂ)
          (hX : X ∈ ({E4 0 0, E4 1 1, E4 2 2, E4 3 3,
            E4 0 3, E4 1 3, E4 2 0, E4 2 1, E4 2 3} : Set _)) (c : ℂ) :
          c • X ∈ Submodule.span ℂ {E4 0 0, E4 1 1, E4 2 2, E4 3 3,
            E4 0 3, E4 1 3, E4 2 0, E4 2 1, E4 2 3} :=
        Submodule.smul_mem _ c (Submodule.subset_span hX)
      repeat' apply Submodule.add_mem
      all_goals apply mem _ (by simp)⟩
  left_inv A := by
    ext i j
    rcases (mem_h1_iff A.1).mp A.2 with ⟨h01, h02, h10, h12, h30, h31, h32⟩
    fin_cases i <;> fin_cases j <;>
      simp [E4_apply, h01, h02, h10, h12, h30, h31, h32]
  right_inv v := by
    ext i
    fin_cases i <;> simp [E4_apply]
  map_add' A B := by ext i; fin_cases i <;> simp
  map_smul' c A := by ext i; fin_cases i <;> simp

private noncomputable def h2ComplexEquiv : h2 ≃ₗ[ℂ] (Fin 6 → ℂ) where
  toFun A := ![A.1 0 0, A.1 1 1, A.1 2 2, A.1 3 3, A.1 0 3, A.1 2 1]
  invFun v := ⟨v 0 • E4 0 0 + v 1 • E4 1 1 + v 2 • E4 2 2 + v 3 • E4 3 3 +
    v 4 • E4 0 3 + v 5 • E4 2 1, by
      change _ ∈ (h2 : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ))
      rw [h2_toSubmodule_eq_span]
      have mem (X : Matrix (Fin 4) (Fin 4) ℂ)
          (hX : X ∈ ({E4 0 0, E4 1 1, E4 2 2, E4 3 3, E4 0 3, E4 2 1} : Set _)) (c : ℂ) :
          c • X ∈ Submodule.span ℂ {E4 0 0, E4 1 1, E4 2 2, E4 3 3, E4 0 3, E4 2 1} :=
        Submodule.smul_mem _ c (Submodule.subset_span hX)
      repeat' apply Submodule.add_mem
      all_goals apply mem _ (by simp)⟩
  left_inv A := by
    ext i j
    rcases (mem_h2_iff A.1).mp A.2 with ⟨h01, h02, h10, h12, h13, h20, h23, h30, h31, h32⟩
    fin_cases i <;> fin_cases j <;>
      simp [E4_apply, h01, h02, h10, h12, h13, h20, h23, h30, h31, h32]
  right_inv v := by
    ext i
    fin_cases i <;> simp [E4_apply]
  map_add' A B := by ext i; fin_cases i <;> simp
  map_smul' c A := by ext i; fin_cases i <;> simp

private noncomputable def h3ComplexEquiv : h3 ≃ₗ[ℂ] (Fin 4 → ℂ) where
  toFun A := ![A.1 0 0, A.1 3 3, A.1 0 3, A.1 2 1]
  invFun v := ⟨v 0 • (E4 0 0 + E4 1 1) + v 1 • (E4 2 2 + E4 3 3) +
    v 2 • E4 0 3 + v 3 • E4 2 1, by
      change _ ∈ (h3 : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ))
      rw [h3_toSubmodule_eq_span]
      refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_
      · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
      · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
      · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
      · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))⟩
  left_inv A := by
    ext i j
    rcases (mem_h3_iff A.1).mp A.2 with
      ⟨⟨h01, h02, h10, h12, h13, h20, h23, h30, h31, h32⟩, h00, h22⟩
    fin_cases i <;> fin_cases j <;>
      simp [E4_apply, h01, h02, h10, h12, h13, h20, h23, h30, h31, h32, h00, h22]
  right_inv v := by
    ext i
    fin_cases i <;> simp [E4_apply]
  map_add' A B := by ext i; fin_cases i <;> simp
  map_smul' c A := by ext i; fin_cases i <;> simp

/-- $\dim_\mathbb{C} \mathfrak{h}_1 = 9$. -/
theorem finrank_h1 : Module.finrank ℂ h1 = 9 := by
  simpa [Module.finrank_fin_fun] using h1ComplexEquiv.finrank_eq

/-- $\dim_\mathbb{C} \mathfrak{h}_2 = 6$. -/
theorem finrank_h2 : Module.finrank ℂ h2 = 6 := by
  simpa [Module.finrank_fin_fun] using h2ComplexEquiv.finrank_eq

/-- $\dim_\mathbb{C} \mathfrak{h}_3 = 4$. -/
theorem finrank_h3 : Module.finrank ℂ h3 = 4 := by
  simpa [Module.finrank_fin_fun] using h3ComplexEquiv.finrank_eq

end Papers.arxiv_2402_17340
