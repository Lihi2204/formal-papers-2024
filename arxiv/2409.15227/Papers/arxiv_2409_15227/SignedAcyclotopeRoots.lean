module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eleon Bach, Matthias Beck, Sophie Rehberg,
   "Acyclotopes and Tocyclotopes", arXiv:2409.15227, https://arxiv.org/abs/2409.15227. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.LatticePolytope.ZonotopeEhrhart
public import PaperLib.Combinatorics.SignedGraph.PseudoForest
public import PaperLib.Geometry.Convex.Homothetic
public import Papers.arxiv_2409_15227.SteinitzDuality

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Classical Root Systems, Zaslavsky Homothety, and Planar Orientation Duality

Formalization of the classical root-system dictionary, Zaslavsky's centrally symmetric signed
acyclotope homothety, and Steinitz planar orientation duality from the Introduction (lines
340–405) and Section 3 (*Steinitz Graphs and Triple Duality*, lines 625–632) of Eleon Bach,
Matthias Beck, and Sophie Rehberg, *Acyclotopes and Tocyclotopes* (`arXiv:2409.15227v2`) under
standard Lean axioms:

1. **Classical root systems $A_{n-1}, B_n, C_n, D_n$ and Coxeter permutahedra**:
   `typeARoots`, `typeDRoots`, `typeBRoots`, `typeCRoots`, positive-root finsets `typeAPosRoots`,
   `typeDPosRoots`, `typeBPosRoots`, `typeCPosRoots`, the integral Coxeter permutahedron
   `coxeterPermutahedron`, the bidirectional signed-graph column dictionary (`rootSubsetGraph`,
   `subset_typeARoots_iff_exists_signedBidirectedGraph`,
   `subset_typeDRoots_iff_exists_signedBidirectedGraph`,
   `subset_typeBRoots_iff_exists_signedBidirectedGraph`,
   `subset_typeCRoots_iff_exists_signedBidirectedGraph`), and sub-zonotope / translated
   sub-zonotope realizations inside `coxeterPermutahedron`.
2. **Homothety with Zaslavsky's centrally symmetric acyclotope**:
   `symmetricSignedAcyclotope`, `symmetricSignedAcyclotope_eq_two_smul_sub`, and
   `isHomotheticSet_symmetricSignedAcyclotope`.
3. **Steinitz / planar orientation duality**:
   `polytopeSignedGraph`, `dualBiorientationEquiv`, `isTotallyCyclic_iff_polar_isAcyclic`,
   `totallyCyclicEquivPolarAcyclic`, `ncard_isTotallyCyclic_eq_ncard_polar_isAcyclic`, and
   `nonempty_totallyCyclic_regularTetrahedron`.

## Formalization Notes

None.
-/

@[expose] public section

open Matrix Set Function Finset
open scoped Graph Matrix Pointwise BigOperators

namespace Convex

/-- A set `T` is a translate of `S` if `T = v +ᵥ S` for some `v`. -/
def IsTranslateSet {E : Type*} [Add E] (S T : Set E) : Prop :=
  ∃ v : E, T = v +ᵥ S

/-- Characterization of `Convex.IsTranslateSet`. -/
theorem isTranslateSet_iff {E : Type*} [Add E] (S T : Set E) :
    IsTranslateSet S T ↔ ∃ v : E, T = v +ᵥ S := Iff.rfl

/-- A set `T` is homothetic to `S` if `T = v +ᵥ c • S` for some `v` and `0 < c`. -/
def IsHomotheticSet {E : Type*} [AddCommGroup E] [Module ℝ E] (S T : Set E) : Prop :=
  ∃ (v : E) (c : ℝ), 0 < c ∧ T = v +ᵥ c • S

/-- Characterization of `Convex.IsHomotheticSet`. -/
theorem isHomotheticSet_iff {E : Type*} [AddCommGroup E] [Module ℝ E] (S T : Set E) :
    IsHomotheticSet S T ↔ ∃ (v : E) (c : ℝ), 0 < c ∧ T = v +ᵥ c • S := Iff.rfl

end Convex

namespace Papers.arxiv_2409_15227

open SignedGraph

/-! ### 1. Classical root systems $A_{n-1}, B_n, C_n, D_n$ and Coxeter permutahedra -/

section ClassicalRoots

/-- Classical root set of type $A_{n-1}$ in $\mathbb{Z}^n$:
$\{\pm(e_i - e_j) : i \neq j\}$. -/
def typeARoots (n : ℕ) : Set (Fin n → ℤ) :=
  {α | ∃ i j : Fin n, i ≠ j ∧
    (α = Pi.single i 1 - Pi.single j 1 ∨ α = -(Pi.single i 1 - Pi.single j 1))}

/-- Definitional unfolding of `typeARoots`. -/
theorem typeARoots_def (n : ℕ) :
    typeARoots n = {α | ∃ i j : Fin n, i ≠ j ∧
      (α = Pi.single i 1 - Pi.single j 1 ∨ α = -(Pi.single i 1 - Pi.single j 1))} := rfl

@[simp]
theorem mem_typeARoots_iff {n : ℕ} {α : Fin n → ℤ} :
    α ∈ typeARoots n ↔ ∃ i j : Fin n, i ≠ j ∧
      (α = Pi.single i 1 - Pi.single j 1 ∨ α = -(Pi.single i 1 - Pi.single j 1)) := Iff.rfl

/-- Classical root set of type $D_n$ in $\mathbb{Z}^n$:
$A_{n-1} \cup \{\pm(e_i + e_j) : i \neq j\}$. -/
def typeDRoots (n : ℕ) : Set (Fin n → ℤ) :=
  typeARoots n ∪ {α | ∃ i j : Fin n, i ≠ j ∧
    (α = Pi.single i 1 + Pi.single j 1 ∨ α = -(Pi.single i 1 + Pi.single j 1))}

/-- Definitional unfolding of `typeDRoots`. -/
theorem typeDRoots_def (n : ℕ) :
    typeDRoots n = typeARoots n ∪ {α | ∃ i j : Fin n, i ≠ j ∧
      (α = Pi.single i 1 + Pi.single j 1 ∨ α = -(Pi.single i 1 + Pi.single j 1))} := rfl

@[simp]
theorem mem_typeDRoots_iff {n : ℕ} {α : Fin n → ℤ} :
    α ∈ typeDRoots n ↔ α ∈ typeARoots n ∨ ∃ i j : Fin n, i ≠ j ∧
      (α = Pi.single i 1 + Pi.single j 1 ∨ α = -(Pi.single i 1 + Pi.single j 1)) := Iff.rfl

/-- Classical root set of type $B_n$ in $\mathbb{Z}^n$:
$D_n \cup \{\pm e_i : i\}$. -/
def typeBRoots (n : ℕ) : Set (Fin n → ℤ) :=
  typeDRoots n ∪ {α | ∃ i : Fin n, α = Pi.single i 1 ∨ α = -Pi.single i 1}

/-- Definitional unfolding of `typeBRoots`. -/
theorem typeBRoots_def (n : ℕ) :
    typeBRoots n =
      typeDRoots n ∪ {α | ∃ i : Fin n, α = Pi.single i 1 ∨ α = -Pi.single i 1} := rfl

@[simp]
theorem mem_typeBRoots_iff {n : ℕ} {α : Fin n → ℤ} :
    α ∈ typeBRoots n ↔
      α ∈ typeDRoots n ∨ ∃ i : Fin n, α = Pi.single i 1 ∨ α = -Pi.single i 1 := Iff.rfl

/-- Classical root set of type $C_n$ in $\mathbb{Z}^n$:
$D_n \cup \{\pm 2 e_i : i\}$. -/
def typeCRoots (n : ℕ) : Set (Fin n → ℤ) :=
  typeDRoots n ∪ {α | ∃ i : Fin n,
    α = (2 : ℤ) • Pi.single i 1 ∨ α = -((2 : ℤ) • Pi.single i 1)}

/-- Definitional unfolding of `typeCRoots`. -/
theorem typeCRoots_def (n : ℕ) :
    typeCRoots n = typeDRoots n ∪ {α | ∃ i : Fin n,
      α = (2 : ℤ) • Pi.single i 1 ∨ α = -((2 : ℤ) • Pi.single i 1)} := rfl

@[simp]
theorem mem_typeCRoots_iff {n : ℕ} {α : Fin n → ℤ} :
    α ∈ typeCRoots n ↔ α ∈ typeDRoots n ∨ ∃ i : Fin n,
      α = (2 : ℤ) • Pi.single i 1 ∨ α = -((2 : ℤ) • Pi.single i 1) := Iff.rfl

/-- Standard positive roots of type $A_{n-1}$: $\{e_i - e_j : i < j\}$. -/
def typeAPosRoots (n : ℕ) : Finset (Fin n → ℤ) :=
  (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2).image
    fun p ↦ Pi.single p.1 1 - Pi.single p.2 1

/-- Definitional unfolding of `typeAPosRoots`. -/
theorem typeAPosRoots_def (n : ℕ) :
    typeAPosRoots n = (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2).image
      fun p ↦ Pi.single p.1 1 - Pi.single p.2 1 := rfl

@[simp]
theorem mem_typeAPosRoots_iff {n : ℕ} {α : Fin n → ℤ} :
    α ∈ typeAPosRoots n ↔ ∃ i j : Fin n, i < j ∧ α = Pi.single i 1 - Pi.single j 1 := by
  rw [typeAPosRoots_def, Finset.mem_image]
  constructor
  · rintro ⟨⟨i, j⟩, hp, rfl⟩
    exact ⟨i, j, (Finset.mem_filter.mp hp).2, rfl⟩
  · rintro ⟨i, j, hij, rfl⟩
    exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, rfl⟩

/-- Standard positive roots of type $D_n$:
$\{e_i - e_j : i < j\} \cup \{e_i + e_j : i < j\}$. -/
def typeDPosRoots (n : ℕ) : Finset (Fin n → ℤ) :=
  typeAPosRoots n ∪ (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2).image
    fun p ↦ Pi.single p.1 1 + Pi.single p.2 1

/-- Definitional unfolding of `typeDPosRoots`. -/
theorem typeDPosRoots_def (n : ℕ) :
    typeDPosRoots n = typeAPosRoots n ∪
      (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2).image
        fun p ↦ Pi.single p.1 1 + Pi.single p.2 1 := rfl

@[simp]
theorem mem_typeDPosRoots_iff {n : ℕ} {α : Fin n → ℤ} :
    α ∈ typeDPosRoots n ↔
      α ∈ typeAPosRoots n ∨ ∃ i j : Fin n, i < j ∧ α = Pi.single i 1 + Pi.single j 1 := by
  rw [typeDPosRoots_def, Finset.mem_union, Finset.mem_image]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨⟨i, j⟩, hp, rfl⟩
    exact ⟨i, j, (Finset.mem_filter.mp hp).2, rfl⟩
  · rintro ⟨i, j, hij, rfl⟩
    exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, rfl⟩

/-- Standard positive roots of type $B_n$: $D_n^+ \cup \{e_i : i\}$. -/
def typeBPosRoots (n : ℕ) : Finset (Fin n → ℤ) :=
  typeDPosRoots n ∪ Finset.univ.image fun i : Fin n ↦ Pi.single i (1 : ℤ)

/-- Definitional unfolding of `typeBPosRoots`. -/
theorem typeBPosRoots_def (n : ℕ) :
    typeBPosRoots n =
      typeDPosRoots n ∪ Finset.univ.image fun i : Fin n ↦ Pi.single i (1 : ℤ) := rfl

@[simp]
theorem mem_typeBPosRoots_iff {n : ℕ} {α : Fin n → ℤ} :
    α ∈ typeBPosRoots n ↔ α ∈ typeDPosRoots n ∨ ∃ i : Fin n, α = Pi.single i 1 := by
  rw [typeBPosRoots_def, Finset.mem_union, Finset.mem_image]
  exact or_congr_right ⟨fun ⟨i, _, h⟩ ↦ ⟨i, h.symm⟩, fun ⟨i, h⟩ ↦ ⟨i, Finset.mem_univ i, h.symm⟩⟩

/-- Standard positive roots of type $C_n$: $D_n^+ \cup \{2 e_i : i\}$. -/
def typeCPosRoots (n : ℕ) : Finset (Fin n → ℤ) :=
  typeDPosRoots n ∪ Finset.univ.image fun i : Fin n ↦ (2 : ℤ) • Pi.single i (1 : ℤ)

/-- Definitional unfolding of `typeCPosRoots`. -/
theorem typeCPosRoots_def (n : ℕ) :
    typeCPosRoots n =
      typeDPosRoots n ∪ Finset.univ.image fun i : Fin n ↦ (2 : ℤ) • Pi.single i (1 : ℤ) := rfl

@[simp]
theorem mem_typeCPosRoots_iff {n : ℕ} {α : Fin n → ℤ} :
    α ∈ typeCPosRoots n ↔
      α ∈ typeDPosRoots n ∨ ∃ i : Fin n, α = (2 : ℤ) • Pi.single i 1 := by
  rw [typeCPosRoots_def, Finset.mem_union, Finset.mem_image]
  exact or_congr_right ⟨fun ⟨i, _, h⟩ ↦ ⟨i, h.symm⟩, fun ⟨i, h⟩ ↦ ⟨i, Finset.mem_univ i, h.symm⟩⟩

/-- Integral Coxeter permutahedron $\Pi^{\mathbb{Z}}(\Phi) = \sum_{\alpha \in \Phi^+} [0, \alpha]$
generated in $\mathbb{R}^n$ by a finite set $\Phi^+$ of integral positive roots. -/
def coxeterPermutahedron {n : ℕ} (Φpos : Finset (Fin n → ℤ)) : Set (Fin n → ℝ) :=
  Convex.zonotope Φpos (fun α i ↦ (α i : ℝ))

/-- Definitional unfolding of `coxeterPermutahedron`. -/
theorem coxeterPermutahedron_def {n : ℕ} (Φpos : Finset (Fin n → ℤ)) :
    coxeterPermutahedron Φpos = Convex.zonotope Φpos (fun α i ↦ (α i : ℝ)) := rfl

@[simp]
theorem mem_coxeterPermutahedron_iff {n : ℕ} {Φpos : Finset (Fin n → ℤ)} {x : Fin n → ℝ} :
    x ∈ coxeterPermutahedron Φpos ↔
      ∃ c : (Fin n → ℤ) → ℝ, (∀ α ∈ Φpos, 0 ≤ c α ∧ c α ≤ 1) ∧
        ∑ α ∈ Φpos, c α • (fun i ↦ (α i : ℝ)) = x := by
  rw [coxeterPermutahedron_def, Convex.mem_zonotope_iff]

/-- Decomposition $A_{n-1} = A_{n-1}^+ \cup (-A_{n-1}^+)$. -/
theorem mem_typeARoots_iff_pos_or_neg {n : ℕ} {α : Fin n → ℤ} :
    α ∈ typeARoots n ↔ α ∈ typeAPosRoots n ∨ -α ∈ typeAPosRoots n := by
  simp only [mem_typeARoots_iff, mem_typeAPosRoots_iff]
  constructor
  · rintro ⟨i, j, hij, rfl | rfl⟩
    · rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact Or.inl ⟨i, j, hlt, rfl⟩
      · exact Or.inr ⟨j, i, hgt, by ext k; simp⟩
    · rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact Or.inr ⟨i, j, hlt, by ext k; simp⟩
      · exact Or.inl ⟨j, i, hgt, by ext k; simp⟩
  · rintro (⟨i, j, hlt, rfl⟩ | ⟨i, j, hlt, hneg⟩)
    · exact ⟨i, j, hlt.ne, Or.inl rfl⟩
    · refine ⟨i, j, hlt.ne, Or.inr ?_⟩
      ext k; have hk := congr_fun hneg k; simp at hk ⊢; omega

/-- Decomposition $D_n = D_n^+ \cup (-D_n^+)$. -/
theorem mem_typeDRoots_iff_pos_or_neg {n : ℕ} {α : Fin n → ℤ} :
    α ∈ typeDRoots n ↔ α ∈ typeDPosRoots n ∨ -α ∈ typeDPosRoots n := by
  rw [mem_typeDRoots_iff, mem_typeARoots_iff_pos_or_neg]
  simp only [mem_typeDPosRoots_iff]
  constructor
  · rintro ((ha | hna) | ⟨i, j, hij, rfl | rfl⟩)
    · exact Or.inl (Or.inl ha)
    · exact Or.inr (Or.inl hna)
    · rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact Or.inl (Or.inr ⟨i, j, hlt, rfl⟩)
      · exact Or.inl (Or.inr ⟨j, i, hgt, add_comm _ _⟩)
    · rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact Or.inr (Or.inr ⟨i, j, hlt, by ext k; simp⟩)
      · exact Or.inr (Or.inr ⟨j, i, hgt, by ext k; simp [add_comm]⟩)
  · rintro ((ha | ⟨i, j, hlt, rfl⟩) | (hna | ⟨i, j, hlt, hneg⟩))
    · exact Or.inl (Or.inl ha)
    · exact Or.inr ⟨i, j, hlt.ne, Or.inl rfl⟩
    · exact Or.inl (Or.inr hna)
    · refine Or.inr ⟨i, j, hlt.ne, Or.inr ?_⟩
      ext k; have hk := congr_fun hneg k; simp at hk ⊢; omega

/-- Decomposition $B_n = B_n^+ \cup (-B_n^+)$. -/
theorem mem_typeBRoots_iff_pos_or_neg {n : ℕ} {α : Fin n → ℤ} :
    α ∈ typeBRoots n ↔ α ∈ typeBPosRoots n ∨ -α ∈ typeBPosRoots n := by
  rw [mem_typeBRoots_iff, mem_typeDRoots_iff_pos_or_neg]
  simp only [mem_typeBPosRoots_iff]
  constructor
  · rintro ((hd | hnd) | ⟨i, rfl | rfl⟩)
    · exact Or.inl (Or.inl hd)
    · exact Or.inr (Or.inl hnd)
    · exact Or.inl (Or.inr ⟨i, rfl⟩)
    · exact Or.inr (Or.inr ⟨i, neg_neg _⟩)
  · rintro ((hd | ⟨i, rfl⟩) | (hnd | ⟨i, hneg⟩))
    · exact Or.inl (Or.inl hd)
    · exact Or.inr ⟨i, Or.inl rfl⟩
    · exact Or.inl (Or.inr hnd)
    · exact Or.inr ⟨i, Or.inr (neg_eq_iff_eq_neg.mp hneg)⟩

/-- Decomposition $C_n = C_n^+ \cup (-C_n^+)$. -/
theorem mem_typeCRoots_iff_pos_or_neg {n : ℕ} {α : Fin n → ℤ} :
    α ∈ typeCRoots n ↔ α ∈ typeCPosRoots n ∨ -α ∈ typeCPosRoots n := by
  rw [mem_typeCRoots_iff, mem_typeDRoots_iff_pos_or_neg]
  simp only [mem_typeCPosRoots_iff]
  constructor
  · rintro ((hd | hnd) | ⟨i, rfl | rfl⟩)
    · exact Or.inl (Or.inl hd)
    · exact Or.inr (Or.inl hnd)
    · exact Or.inl (Or.inr ⟨i, rfl⟩)
    · exact Or.inr (Or.inr ⟨i, neg_neg _⟩)
  · rintro ((hd | ⟨i, rfl⟩) | (hnd | ⟨i, hneg⟩))
    · exact Or.inl (Or.inl hd)
    · exact Or.inr ⟨i, Or.inl rfl⟩
    · exact Or.inl (Or.inr hnd)
    · exact Or.inr ⟨i, Or.inr (neg_eq_iff_eq_neg.mp hneg)⟩

private lemma col_posLink_mem_typeARoots {n : ℕ} {E : Type*}
    (Γ : SignedBidirectedGraph (Fin n) E) [IsLooplessLinks Γ] (τ : E → Bool)
    {e : E} {u v : Fin n} (he : Γ.edge e = .posLink u v) :
    (Γ.incidenceMatrix τ).col e ∈ typeARoots n := by
  refine ⟨u, v, Γ.ne_of_posLink he, ?_⟩
  cases hτ : τ e
  · right; ext x
    simp only [Matrix.col_apply, SignedBidirectedGraph.incidenceMatrix_apply,
      Γ.incidenceCol_posLink τ he, hτ, SignedBidirectedGraph.orientSign_false, Pi.neg_apply,
      Pi.sub_apply, Pi.single_apply]
    split_ifs <;> ring
  · left; ext x
    simp only [Matrix.col_apply, SignedBidirectedGraph.incidenceMatrix_apply,
      Γ.incidenceCol_posLink τ he, hτ, SignedBidirectedGraph.orientSign_true, Pi.sub_apply,
      Pi.single_apply]

private lemma col_negLink_mem_typeDRoots {n : ℕ} {E : Type*}
    (Γ : SignedBidirectedGraph (Fin n) E) [IsLooplessLinks Γ] (τ : E → Bool)
    {e : E} {u v : Fin n} (he : Γ.edge e = .negLink u v) :
    (Γ.incidenceMatrix τ).col e ∈ typeDRoots n := by
  refine Or.inr ⟨u, v, Γ.ne_of_negLink he, ?_⟩
  cases hτ : τ e
  · right; ext x
    simp only [Matrix.col_apply, SignedBidirectedGraph.incidenceMatrix_apply,
      Γ.incidenceCol_negLink τ he, hτ, SignedBidirectedGraph.orientSign_false, Pi.neg_apply,
      Pi.add_apply, Pi.single_apply]
    split_ifs <;> ring
  · left; ext x
    simp only [Matrix.col_apply, SignedBidirectedGraph.incidenceMatrix_apply,
      Γ.incidenceCol_negLink τ he, hτ, SignedBidirectedGraph.orientSign_true, Pi.add_apply,
      Pi.single_apply]

private lemma col_halfedge_mem_typeBRoots {n : ℕ} {E : Type*}
    (Γ : SignedBidirectedGraph (Fin n) E) (τ : E → Bool)
    {e : E} {v : Fin n} (he : Γ.edge e = .halfedge v) :
    (Γ.incidenceMatrix τ).col e ∈ typeBRoots n := by
  refine Or.inr ⟨v, ?_⟩
  cases hτ : τ e
  · right; ext x
    simp only [Matrix.col_apply, SignedBidirectedGraph.incidenceMatrix_apply,
      Γ.incidenceCol_halfedge τ he, hτ, SignedBidirectedGraph.orientSign_false, Pi.neg_apply,
      Pi.single_apply]
    split_ifs <;> rfl
  · left; ext x
    simp only [Matrix.col_apply, SignedBidirectedGraph.incidenceMatrix_apply,
      Γ.incidenceCol_halfedge τ he, hτ, SignedBidirectedGraph.orientSign_true, Pi.single_apply]

private lemma col_negLoop_mem_typeCRoots {n : ℕ} {E : Type*}
    (Γ : SignedBidirectedGraph (Fin n) E) (τ : E → Bool)
    {e : E} {v : Fin n} (he : Γ.edge e = .negLoop v) :
    (Γ.incidenceMatrix τ).col e ∈ typeCRoots n := by
  refine Or.inr ⟨v, ?_⟩
  cases hτ : τ e
  · right; ext x
    simp only [Matrix.col_apply, SignedBidirectedGraph.incidenceMatrix_apply,
      Γ.incidenceCol_negLoop τ he, hτ, SignedBidirectedGraph.orientSign_false, Pi.neg_apply,
      Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    split_ifs <;> rfl
  · left; ext x
    simp only [Matrix.col_apply, SignedBidirectedGraph.incidenceMatrix_apply,
      Γ.incidenceCol_negLoop τ he, hτ, SignedBidirectedGraph.orientSign_true, Pi.smul_apply,
      smul_eq_mul, Pi.single_apply]
    split_ifs <;> rfl

/-- Every incidence column of a loopless-links signed graph on `Fin n` with only positive links
belongs to $A_{n-1}$. -/
theorem incidenceMatrix_col_mem_typeARoots {n : ℕ} {E : Type*}
    (Γ : SignedBidirectedGraph (Fin n) E) [IsLooplessLinks Γ] (τ : E → Bool)
    (hpos : ∀ e : E, (Γ.edge e).isPosLink = true) (e : E) :
    (Γ.incidenceMatrix τ).col e ∈ typeARoots n := by
  have he := hpos e
  cases hge : Γ.edge e with
  | posLink u v => exact col_posLink_mem_typeARoots Γ τ hge
  | negLink _ _ => rw [hge] at he; cases he
  | negLoop _ => rw [hge] at he; cases he
  | halfedge _ => rw [hge] at he; cases he

/-- Every incidence column of a loopless-links signed graph on `Fin n` with only links belongs to
$D_n$. -/
theorem incidenceMatrix_col_mem_typeDRoots {n : ℕ} {E : Type*}
    (Γ : SignedBidirectedGraph (Fin n) E) [IsLooplessLinks Γ] (τ : E → Bool)
    (hlink : ∀ e : E, (Γ.edge e).isLink = true) (e : E) :
    (Γ.incidenceMatrix τ).col e ∈ typeDRoots n := by
  have he := hlink e
  cases hge : Γ.edge e with
  | posLink u v => exact Or.inl (col_posLink_mem_typeARoots Γ τ hge)
  | negLink u v => exact col_negLink_mem_typeDRoots Γ τ hge
  | negLoop _ => rw [hge] at he; cases he
  | halfedge _ => rw [hge] at he; cases he

/-- Every incidence column of a loopless-links signed graph on `Fin n` with no negative loops
belongs to $B_n$. -/
theorem incidenceMatrix_col_mem_typeBRoots {n : ℕ} {E : Type*}
    (Γ : SignedBidirectedGraph (Fin n) E) [IsLooplessLinks Γ] (τ : E → Bool)
    (hnoloop : ∀ e : E, (Γ.edge e).isNegLoop = false) (e : E) :
    (Γ.incidenceMatrix τ).col e ∈ typeBRoots n := by
  have he := hnoloop e
  cases hge : Γ.edge e with
  | posLink u v => exact Or.inl (Or.inl (col_posLink_mem_typeARoots Γ τ hge))
  | negLink u v => exact Or.inl (col_negLink_mem_typeDRoots Γ τ hge)
  | halfedge v => exact col_halfedge_mem_typeBRoots Γ τ hge
  | negLoop _ => rw [hge] at he; cases he

/-- Every incidence column of a loopless-links signed graph on `Fin n` with no halfedges belongs
to $C_n$. -/
theorem incidenceMatrix_col_mem_typeCRoots {n : ℕ} {E : Type*}
    (Γ : SignedBidirectedGraph (Fin n) E) [IsLooplessLinks Γ] (τ : E → Bool)
    (hnohalf : ∀ e : E, (Γ.edge e).isHalfedge = false) (e : E) :
    (Γ.incidenceMatrix τ).col e ∈ typeCRoots n := by
  have he := hnohalf e
  cases hge : Γ.edge e with
  | posLink u v => exact Or.inl (Or.inl (col_posLink_mem_typeARoots Γ τ hge))
  | negLink u v => exact Or.inl (col_negLink_mem_typeDRoots Γ τ hge)
  | negLoop v => exact col_negLoop_mem_typeCRoots Γ τ hge
  | halfedge _ => rw [hge] at he; cases he

private lemma not_isShortRootVec_of_isLongRootVec {n : ℕ} {α : Fin n → ℤ}
    (hlong : ∃ i : Fin n, α = (2 : ℤ) • Pi.single i 1 ∨ α = -((2 : ℤ) • Pi.single i 1)) :
    ¬ ∃ i : Fin n, α = Pi.single i 1 ∨ α = -Pi.single i 1 := by
  rintro ⟨i, hi⟩
  obtain ⟨k, hk⟩ := hlong
  have hk_val : α k = 2 ∨ α k = -2 := by
    rcases hk with rfl | rfl <;> simp
  have hi_val : α k = 1 ∨ α k = -1 ∨ α k = 0 := by
    rcases hi with rfl | rfl <;> by_cases hki : k = i <;> simp [hki]
  omega

private lemma mem_typeARoots_iff_ordered {n : ℕ} {α : Fin n → ℤ} :
    α ∈ typeARoots n ↔ ∃ i j : Fin n, i < j ∧
      (α = Pi.single i 1 - Pi.single j 1 ∨ α = -(Pi.single i 1 - Pi.single j 1)) := by
  rw [mem_typeARoots_iff_pos_or_neg]
  simp only [mem_typeAPosRoots_iff]
  constructor
  · rintro (⟨i, j, hlt, rfl⟩ | ⟨i, j, hlt, hneg⟩)
    · exact ⟨i, j, hlt, Or.inl rfl⟩
    · refine ⟨i, j, hlt, Or.inr ?_⟩
      ext k; have hk := congr_fun hneg k; simp at hk ⊢; omega
  · rintro ⟨i, j, hlt, rfl | rfl⟩
    · exact Or.inl ⟨i, j, hlt, rfl⟩
    · exact Or.inr ⟨i, j, hlt, neg_neg _⟩

private lemma mem_typeDRoots_iff_ordered {n : ℕ} {α : Fin n → ℤ} :
    α ∈ typeDRoots n ↔
      (∃ i j : Fin n, i < j ∧
        (α = Pi.single i 1 - Pi.single j 1 ∨ α = -(Pi.single i 1 - Pi.single j 1))) ∨
      (∃ i j : Fin n, i < j ∧
        (α = Pi.single i 1 + Pi.single j 1 ∨ α = -(Pi.single i 1 + Pi.single j 1))) := by
  rw [mem_typeDRoots_iff, mem_typeARoots_iff_ordered]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨i, j, hij, hEq⟩
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact ⟨i, j, hlt, hEq⟩
    · refine ⟨j, i, hgt, ?_⟩
      simpa [add_comm] using hEq
  · rintro ⟨i, j, hlt, hEq⟩
    exact ⟨i, j, hlt.ne, hEq⟩

/-- Predicate identifying an ordered positive-link root vector $\pm(e_i - e_j)$ ($i < j$). -/
def IsOrderedPosLinkVec {n : ℕ} (α : Fin n → ℤ) : Prop :=
  ∃ i j : Fin n, i < j ∧
    (α = Pi.single i 1 - Pi.single j 1 ∨ α = -(Pi.single i 1 - Pi.single j 1))

/-- Predicate identifying an ordered negative-link root vector $\pm(e_i + e_j)$ ($i < j$). -/
def IsOrderedNegLinkVec {n : ℕ} (α : Fin n → ℤ) : Prop :=
  ∃ i j : Fin n, i < j ∧
    (α = Pi.single i 1 + Pi.single j 1 ∨ α = -(Pi.single i 1 + Pi.single j 1))

/-- Predicate identifying a short type-$B_n$ root vector $\pm e_i$. -/
def IsShortRootVec {n : ℕ} (α : Fin n → ℤ) : Prop :=
  ∃ i : Fin n, α = Pi.single i 1 ∨ α = -Pi.single i 1

/-- Predicate identifying a long type-$C_n$ root vector $\pm 2 e_i$. -/
def IsLongRootVec {n : ℕ} (α : Fin n → ℤ) : Prop :=
  ∃ i : Fin n, α = (2 : ℤ) • Pi.single i 1 ∨ α = -((2 : ℤ) • Pi.single i 1)

theorem isLongRootVec_of_mem_union {n : ℕ} {α : Fin n → ℤ}
    (hα : α ∈ typeBRoots n ∪ typeCRoots n) (h1 : ¬ IsOrderedPosLinkVec α)
    (h2 : ¬ IsOrderedNegLinkVec α) (h3 : ¬ IsShortRootVec α) :
    IsLongRootVec α := by
  have hnotD : α ∉ typeDRoots n := by
    rw [mem_typeDRoots_iff_ordered]; exact fun h ↦ h.elim h1 h2
  rcases hα with hB | hC
  · rcases hB with hD | hS
    · exact absurd hD hnotD
    · exact absurd hS h3
  · rcases hC with hD | hL
    · exact absurd hD hnotD
    · exact hL

/-- Canonical root-vector decoder mapping $B_n \cup C_n$ into edge specifications and
orientations. -/
noncomputable def rootDecode {n : ℕ} {α : Fin n → ℤ}
    (hα : α ∈ typeBRoots n ∪ typeCRoots n) : SignedEdgeSpec (Fin n) × Bool :=
  @dite _ (IsOrderedPosLinkVec α) (Classical.propDecidable _)
    (fun h1 ↦
      let i := h1.choose
      let j := h1.choose_spec.choose
      (.posLink i j, decide (α = Pi.single i 1 - Pi.single j 1)))
    (fun h1 ↦
      @dite _ (IsOrderedNegLinkVec α) (Classical.propDecidable _)
        (fun h2 ↦
          let i := h2.choose
          let j := h2.choose_spec.choose
          (.negLink i j, decide (α = Pi.single i 1 + Pi.single j 1)))
        (fun h2 ↦
          @dite _ (IsShortRootVec α) (Classical.propDecidable _)
            (fun h3 ↦
              let i := h3.choose
              (.halfedge i, decide (α = Pi.single i 1)))
            (fun h3 ↦
              let h4 := isLongRootVec_of_mem_union hα h1 h2 h3
              let i := h4.choose
              (.negLoop i, decide (α = (2 : ℤ) • Pi.single i 1)))))

/-- Canonical loopless-links `SignedBidirectedGraph (Fin n) S` realizing any subset
$S \subseteq B_n \cup C_n$ of classical roots as its edge set. -/
noncomputable def rootSubsetGraph {n : ℕ} {S : Set (Fin n → ℤ)}
    (hS : S ⊆ typeBRoots n ∪ typeCRoots n) : SignedBidirectedGraph (Fin n) S where
  edge e := (rootDecode (hS e.2)).1

/-- Definitional unfolding of `rootSubsetGraph`. -/
theorem rootSubsetGraph_def {n : ℕ} {S : Set (Fin n → ℤ)}
    (hS : S ⊆ typeBRoots n ∪ typeCRoots n) :
    rootSubsetGraph hS = { edge := fun e ↦ (rootDecode (hS e.2)).1 } := rfl

/-- Canonical biorientation of `rootSubsetGraph hS` whose $e$-th incidence column equals $e.1$. -/
noncomputable def rootSubsetOrient {n : ℕ} {S : Set (Fin n → ℤ)}
    (hS : S ⊆ typeBRoots n ∪ typeCRoots n) : S → Bool :=
  fun e ↦ (rootDecode (hS e.2)).2

/-- Definitional unfolding of `rootSubsetOrient`. -/
theorem rootSubsetOrient_def {n : ℕ} {S : Set (Fin n → ℤ)}
    (hS : S ⊆ typeBRoots n ∪ typeCRoots n) :
    rootSubsetOrient hS = fun e ↦ (rootDecode (hS e.2)).2 := rfl

/-- Every `rootSubsetGraph hS` has loopless links (`i < j` for every link). -/
instance instIsLooplessLinksRootSubsetGraph {n : ℕ} {S : Set (Fin n → ℤ)}
    (hS : S ⊆ typeBRoots n ∪ typeCRoots n) : IsLooplessLinks (rootSubsetGraph hS) where
  ne_of_link e u v h := by
    dsimp only [rootSubsetGraph, rootDecode] at h
    split_ifs at h with h1 h2 h3
    · rcases h with hEq | hEq <;> cases hEq
      exact h1.choose_spec.choose_spec.1.ne
    · rcases h with hEq | hEq <;> cases hEq
      exact h2.choose_spec.choose_spec.1.ne
    · rcases h with hEq | hEq <;> cases hEq
    · rcases h with hEq | hEq <;> cases hEq

/-- Under `rootSubsetOrient hS`, the $e$-th column of the incidence matrix of `rootSubsetGraph hS`
equals the root vector $e.1$. -/
@[simp]
theorem incidenceMatrix_col_rootSubsetGraph {n : ℕ} {S : Set (Fin n → ℤ)}
    (hS : S ⊆ typeBRoots n ∪ typeCRoots n) (e : S) :
    ((rootSubsetGraph hS).incidenceMatrix (rootSubsetOrient hS)).col e = e.1 := by
  ext x
  let G := rootSubsetGraph hS
  change G.incidenceCol (rootSubsetOrient hS) e x = e.1 x
  by_cases h1 : IsOrderedPosLinkVec e.1
  · let i := h1.choose
    let j := h1.choose_spec.choose
    have hspec : i < j ∧
        (e.1 = Pi.single i 1 - Pi.single j 1 ∨ e.1 = -(Pi.single i 1 - Pi.single j 1)) :=
      h1.choose_spec.choose_spec
    have hij : i ≠ j := hspec.1.ne
    have hedge : G.edge e = .posLink i j := by
      dsimp only [G, rootSubsetGraph, rootDecode]
      split_ifs
      rfl
    have hτ : rootSubsetOrient hS e = decide (e.1 = Pi.single i 1 - Pi.single j 1) := by
      dsimp only [rootSubsetOrient, rootDecode]
      split_ifs
      rfl
    rw [G.incidenceCol_posLink _ hedge x, hτ]
    rcases hspec.2 with hEq | hEq
    · rw [decide_eq_true hEq, congrFun hEq x]
      simp only [SignedBidirectedGraph.orientSign_true, Pi.sub_apply, Pi.single_apply]
    · have hne : e.1 ≠ Pi.single i 1 - Pi.single j 1 := fun hc ↦ by
        have hi1 := congr_fun hEq i
        have hi2 := congr_fun hc i
        simp only [Pi.neg_apply, Pi.sub_apply, Pi.single_apply, ite_true, hij, ite_false,
          sub_zero] at hi1 hi2
        omega
      rw [decide_eq_false hne, congrFun hEq x]
      simp only [SignedBidirectedGraph.orientSign_false, Pi.neg_apply, Pi.sub_apply,
        Pi.single_apply]
      split_ifs <;> ring
  · by_cases h2 : IsOrderedNegLinkVec e.1
    · let i := h2.choose
      let j := h2.choose_spec.choose
      have hspec : i < j ∧
          (e.1 = Pi.single i 1 + Pi.single j 1 ∨ e.1 = -(Pi.single i 1 + Pi.single j 1)) :=
        h2.choose_spec.choose_spec
      have hij : i ≠ j := hspec.1.ne
      have hedge : G.edge e = .negLink i j := by
        dsimp only [G, rootSubsetGraph, rootDecode]
        split_ifs
        rfl
      have hτ : rootSubsetOrient hS e = decide (e.1 = Pi.single i 1 + Pi.single j 1) := by
        dsimp only [rootSubsetOrient, rootDecode]
        split_ifs
        rfl
      rw [G.incidenceCol_negLink _ hedge x, hτ]
      rcases hspec.2 with hEq | hEq
      · rw [decide_eq_true hEq, congrFun hEq x]
        simp only [SignedBidirectedGraph.orientSign_true, Pi.add_apply, Pi.single_apply]
      · have hne : e.1 ≠ Pi.single i 1 + Pi.single j 1 := fun hc ↦ by
          have hi1 := congr_fun hEq i
          have hi2 := congr_fun hc i
          simp only [Pi.neg_apply, Pi.add_apply, Pi.single_apply, ite_true, hij, ite_false,
            add_zero] at hi1 hi2
          omega
        rw [decide_eq_false hne, congrFun hEq x]
        simp only [SignedBidirectedGraph.orientSign_false, Pi.neg_apply, Pi.add_apply,
          Pi.single_apply]
        split_ifs <;> ring
    · by_cases h3 : IsShortRootVec e.1
      · let i := h3.choose
        have hspec : e.1 = Pi.single i 1 ∨ e.1 = -Pi.single i 1 := h3.choose_spec
        have hedge : G.edge e = .halfedge i := by
          dsimp only [G, rootSubsetGraph, rootDecode]
          split_ifs
          rfl
        have hτ : rootSubsetOrient hS e = decide (e.1 = Pi.single i 1) := by
          dsimp only [rootSubsetOrient, rootDecode]
          split_ifs
          rfl
        rw [G.incidenceCol_halfedge _ hedge x, hτ]
        rcases hspec with hEq | hEq
        · rw [decide_eq_true hEq, congrFun hEq x]
          simp only [SignedBidirectedGraph.orientSign_true, Pi.single_apply]
        · have hne : e.1 ≠ Pi.single i 1 := fun hc ↦ by
            have hi1 := congr_fun hEq i
            have hi2 := congr_fun hc i
            simp only [Pi.neg_apply, Pi.single_apply, ite_true] at hi1 hi2
            omega
          rw [decide_eq_false hne, congrFun hEq x]
          simp only [SignedBidirectedGraph.orientSign_false, Pi.neg_apply, Pi.single_apply]
          split_ifs <;> rfl
      · let h4 := isLongRootVec_of_mem_union (hS e.2) h1 h2 h3
        let i := h4.choose
        have hspec : e.1 = (2 : ℤ) • Pi.single i 1 ∨ e.1 = -((2 : ℤ) • Pi.single i 1) :=
          h4.choose_spec
        have hedge : G.edge e = .negLoop i := by
          dsimp only [G, rootSubsetGraph, rootDecode]
          split_ifs
          rfl
        have hτ : rootSubsetOrient hS e = decide (e.1 = (2 : ℤ) • Pi.single i 1) := by
          dsimp only [rootSubsetOrient, rootDecode]
          split_ifs
          rfl
        rw [G.incidenceCol_negLoop _ hedge x, hτ]
        rcases hspec with hEq | hEq
        · rw [decide_eq_true hEq, congrFun hEq x]
          simp only [SignedBidirectedGraph.orientSign_true, mul_one, Pi.smul_apply, smul_eq_mul,
            Pi.single_apply]
          split_ifs <;> rfl
        · have hne : e.1 ≠ (2 : ℤ) • Pi.single i 1 := fun hc ↦ by
            have hi1 := congr_fun hEq i
            have hi2 := congr_fun hc i
            simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, ite_true]
              at hi1 hi2
            omega
          rw [decide_eq_false hne, congrFun hEq x]
          simp only [SignedBidirectedGraph.orientSign_false, Pi.neg_apply, Pi.smul_apply,
            smul_eq_mul, Pi.single_apply]
          split_ifs <;> rfl

/-- The set of incidence columns of `rootSubsetGraph hS` equals $S$. -/
@[simp]
theorem range_col_rootSubsetGraph {n : ℕ} {S : Set (Fin n → ℤ)}
    (hS : S ⊆ typeBRoots n ∪ typeCRoots n) :
    Set.range ((rootSubsetGraph hS).incidenceMatrix (rootSubsetOrient hS)).col = S := by
  ext α
  simp only [Set.mem_range, incidenceMatrix_col_rootSubsetGraph]
  exact ⟨fun ⟨e, hEq⟩ ↦ hEq ▸ e.2, fun hα ↦ ⟨⟨α, hα⟩, rfl⟩⟩

/-- When $S \subseteq A_{n-1}$, every edge of `rootSubsetGraph` is a positive link. -/
theorem isPosLink_rootSubsetGraph_of_subset_typeARoots {n : ℕ} {S : Set (Fin n → ℤ)}
    (hSA : S ⊆ typeARoots n)
    (e : S) :
    ((rootSubsetGraph (fun _ hα ↦ Or.inl (Or.inl (Or.inl (hSA hα))))).edge e).isPosLink =
      true := by
  have h1 : IsOrderedPosLinkVec e.1 := mem_typeARoots_iff_ordered.mp (hSA e.2)
  dsimp only [rootSubsetGraph, rootDecode]
  split_ifs
  exact SignedEdgeSpec.isPosLink_posLink _ _

/-- When $S \subseteq D_n$, every edge of `rootSubsetGraph` is a link. -/
theorem isLink_rootSubsetGraph_of_subset_typeDRoots {n : ℕ} {S : Set (Fin n → ℤ)}
    (hSD : S ⊆ typeDRoots n) (e : S) :
    ((rootSubsetGraph (fun _ hα ↦ Or.inl (Or.inl (hSD hα)))).edge e).isLink = true := by
  have h12 : IsOrderedPosLinkVec e.1 ∨ IsOrderedNegLinkVec e.1 :=
    mem_typeDRoots_iff_ordered.mp (hSD e.2)
  dsimp only [rootSubsetGraph, rootDecode]
  split_ifs with h1 h2
  · rfl
  · rfl
  · exfalso; exact h12.elim h1 h2
  · exfalso; exact h12.elim h1 h2

/-- When $S \subseteq B_n$, `rootSubsetGraph` has no negative loops. -/
theorem isNegLoop_false_rootSubsetGraph_of_subset_typeBRoots {n : ℕ} {S : Set (Fin n → ℤ)}
    (hSB : S ⊆ typeBRoots n) (e : S) :
    ((rootSubsetGraph (fun _ hα ↦ Or.inl (hSB hα))).edge e).isNegLoop = false := by
  have hB : (IsOrderedPosLinkVec e.1 ∨ IsOrderedNegLinkVec e.1) ∨ IsShortRootVec e.1 := by
    rcases hSB e.2 with hD | hS
    · exact Or.inl (mem_typeDRoots_iff_ordered.mp hD)
    · exact Or.inr hS
  dsimp only [rootSubsetGraph, rootDecode]
  split_ifs with h1 h2 h3
  · rfl
  · rfl
  · rfl
  · exfalso; exact (hB.elim (fun h ↦ h.elim h1 h2) h3)

/-- When $S \subseteq C_n$, `rootSubsetGraph` has no halfedges. -/
theorem isHalfedge_false_rootSubsetGraph_of_subset_typeCRoots {n : ℕ} {S : Set (Fin n → ℤ)}
    (hSC : S ⊆ typeCRoots n) (e : S) :
    ((rootSubsetGraph (fun _ hα ↦ Or.inr (hSC hα))).edge e).isHalfedge = false := by
  dsimp only [rootSubsetGraph, rootDecode]
  split_ifs with h1 h2 h3
  · rfl
  · rfl
  · rcases hSC e.2 with hD | hL
    · exact absurd (mem_typeDRoots_iff_ordered.mp hD) (fun h ↦ h.elim h1 h2)
    · exact absurd h3 (not_isShortRootVec_of_isLongRootVec hL)
  · rfl

/-- **Type-$A_{n-1}$ signed-graph dictionary**: $S \subseteq A_{n-1}$ if and only if $S$ is the
set of incidence columns of a loopless-links `SignedBidirectedGraph (Fin n) S` consisting solely
of positive links. -/
theorem subset_typeARoots_iff_exists_signedBidirectedGraph {n : ℕ} (S : Set (Fin n → ℤ)) :
    S ⊆ typeARoots n ↔
      ∃ (Γ : SignedBidirectedGraph (Fin n) S) (_ : IsLooplessLinks Γ) (τ : S → Bool),
        (∀ e : S, (Γ.edge e).isPosLink = true) ∧ Set.range (Γ.incidenceMatrix τ).col = S := by
  constructor
  · intro hSA
    let hS : S ⊆ typeBRoots n ∪ typeCRoots n := fun α hα ↦ Or.inl (Or.inl (Or.inl (hSA hα)))
    exact ⟨rootSubsetGraph hS, inferInstance, rootSubsetOrient hS,
      isPosLink_rootSubsetGraph_of_subset_typeARoots hSA, range_col_rootSubsetGraph hS⟩
  · rintro ⟨Γ, hloop, τ, hpos, hrange⟩ α hα
    rw [← hrange] at hα
    obtain ⟨e, rfl⟩ := hα
    exact @incidenceMatrix_col_mem_typeARoots n S Γ hloop τ hpos e

/-- **Type-$D_n$ signed-graph dictionary**: $S \subseteq D_n$ if and only if $S$ is the set of
incidence columns of a loopless-links `SignedBidirectedGraph (Fin n) S` consisting solely of
links. -/
theorem subset_typeDRoots_iff_exists_signedBidirectedGraph {n : ℕ} (S : Set (Fin n → ℤ)) :
    S ⊆ typeDRoots n ↔
      ∃ (Γ : SignedBidirectedGraph (Fin n) S) (_ : IsLooplessLinks Γ) (τ : S → Bool),
        (∀ e : S, (Γ.edge e).isLink = true) ∧ Set.range (Γ.incidenceMatrix τ).col = S := by
  constructor
  · intro hSD
    let hS : S ⊆ typeBRoots n ∪ typeCRoots n := fun α hα ↦ Or.inl (Or.inl (hSD hα))
    exact ⟨rootSubsetGraph hS, inferInstance, rootSubsetOrient hS,
      isLink_rootSubsetGraph_of_subset_typeDRoots hSD, range_col_rootSubsetGraph hS⟩
  · rintro ⟨Γ, hloop, τ, hlink, hrange⟩ α hα
    rw [← hrange] at hα
    obtain ⟨e, rfl⟩ := hα
    exact @incidenceMatrix_col_mem_typeDRoots n S Γ hloop τ hlink e

/-- **Type-$B_n$ signed-graph dictionary**: $S \subseteq B_n$ if and only if $S$ is the set of
incidence columns of a loopless-links `SignedBidirectedGraph (Fin n) S` with no negative loops. -/
theorem subset_typeBRoots_iff_exists_signedBidirectedGraph {n : ℕ} (S : Set (Fin n → ℤ)) :
    S ⊆ typeBRoots n ↔
      ∃ (Γ : SignedBidirectedGraph (Fin n) S) (_ : IsLooplessLinks Γ) (τ : S → Bool),
        (∀ e : S, (Γ.edge e).isNegLoop = false) ∧ Set.range (Γ.incidenceMatrix τ).col = S := by
  constructor
  · intro hSB
    let hS : S ⊆ typeBRoots n ∪ typeCRoots n := fun α hα ↦ Or.inl (hSB hα)
    exact ⟨rootSubsetGraph hS, inferInstance, rootSubsetOrient hS,
      isNegLoop_false_rootSubsetGraph_of_subset_typeBRoots hSB, range_col_rootSubsetGraph hS⟩
  · rintro ⟨Γ, hloop, τ, hnoloop, hrange⟩ α hα
    rw [← hrange] at hα
    obtain ⟨e, rfl⟩ := hα
    exact @incidenceMatrix_col_mem_typeBRoots n S Γ hloop τ hnoloop e

/-- **Type-$C_n$ signed-graph dictionary**: $S \subseteq C_n$ if and only if $S$ is the set of
incidence columns of a loopless-links `SignedBidirectedGraph (Fin n) S` with no halfedges. -/
theorem subset_typeCRoots_iff_exists_signedBidirectedGraph {n : ℕ} (S : Set (Fin n → ℤ)) :
    S ⊆ typeCRoots n ↔
      ∃ (Γ : SignedBidirectedGraph (Fin n) S) (_ : IsLooplessLinks Γ) (τ : S → Bool),
        (∀ e : S, (Γ.edge e).isHalfedge = false) ∧ Set.range (Γ.incidenceMatrix τ).col = S := by
  constructor
  · intro hSC
    let hS : S ⊆ typeBRoots n ∪ typeCRoots n := fun α hα ↦ Or.inr (hSC hα)
    exact ⟨rootSubsetGraph hS, inferInstance, rootSubsetOrient hS,
      isHalfedge_false_rootSubsetGraph_of_subset_typeCRoots hSC, range_col_rootSubsetGraph hS⟩
  · rintro ⟨Γ, hloop, τ, hnohalf, hrange⟩ α hα
    rw [← hrange] at hα
    obtain ⟨e, rfl⟩ := hα
    exact @incidenceMatrix_col_mem_typeCRoots n S Γ hloop τ hnohalf e

private lemma incidenceCol_eq_or_neg {V E : Type*} [DecidableEq V]
    (Γ : SignedBidirectedGraph V E) (τ τ' : E → Bool) (e : E) (v : V) :
    Γ.incidenceCol τ' e v =
      (if τ' e = τ e then 1 else -1) * Γ.incidenceCol τ e v := by
  cases hge : Γ.edge e with
  | posLink a b =>
    rw [Γ.incidenceCol_posLink τ' hge v, Γ.incidenceCol_posLink τ hge v]
    cases h1 : τ e <;> cases h2 : τ' e <;>
      simp only [SignedBidirectedGraph.orientSign_true,
        SignedBidirectedGraph.orientSign_false, ite_true, ite_false, Bool.false_eq_true,
        Bool.true_eq_false] <;>
      split_ifs <;> ring
  | negLink a b =>
    rw [Γ.incidenceCol_negLink τ' hge v, Γ.incidenceCol_negLink τ hge v]
    cases h1 : τ e <;> cases h2 : τ' e <;>
      simp only [SignedBidirectedGraph.orientSign_true,
        SignedBidirectedGraph.orientSign_false, ite_true, ite_false, Bool.false_eq_true,
        Bool.true_eq_false] <;>
      split_ifs <;> ring
  | negLoop a =>
    rw [Γ.incidenceCol_negLoop τ' hge v, Γ.incidenceCol_negLoop τ hge v]
    cases h1 : τ e <;> cases h2 : τ' e <;>
      simp only [SignedBidirectedGraph.orientSign_true,
        SignedBidirectedGraph.orientSign_false, ite_true, ite_false, Bool.false_eq_true,
        Bool.true_eq_false] <;>
      split_ifs <;> ring
  | halfedge a =>
    rw [Γ.incidenceCol_halfedge τ' hge v, Γ.incidenceCol_halfedge τ hge v]
    cases h1 : τ e <;> cases h2 : τ' e <;>
      simp only [SignedBidirectedGraph.orientSign_true,
        SignedBidirectedGraph.orientSign_false, ite_true, ite_false, Bool.false_eq_true,
        Bool.true_eq_false] <;>
      split_ifs <;> ring

/-- Changing the biorientation of a finite signed bidirected graph from `τ` to `τ'` translates
its acyclotope `Matrix.zonotope ((Γ.incidenceMatrix τ).map Int.cast)`. -/
theorem isTranslateSet_zonotope_incidenceMatrix {V E : Type*} [Fintype E]
    [DecidableEq V] (Γ : SignedBidirectedGraph V E) (τ τ' : E → Bool) :
    Convex.IsTranslateSet
      (Matrix.zonotope ((Γ.incidenceMatrix τ).map Int.cast))
      (Matrix.zonotope ((Γ.incidenceMatrix τ').map Int.cast)) := by
  rw [Convex.isTranslateSet_iff]
  let A : Matrix V E ℝ := (Γ.incidenceMatrix τ).map Int.cast
  let A' : Matrix V E ℝ := (Γ.incidenceMatrix τ').map Int.cast
  let δ : E → ℝ := fun e ↦ if τ' e = τ e then 0 else -1
  have hcol : ∀ (e : E) (v : V), A' v e = (if τ' e = τ e then (1 : ℝ) else -1) * A v e := by
    intro e v
    have h := congrArg (Int.cast : ℤ → ℝ) (incidenceCol_eq_or_neg Γ τ τ' e v)
    simpa [A, A', Int.cast_mul] using h
  refine ⟨A *ᵥ δ, ?_⟩
  ext x
  simp only [Set.mem_vadd_set, Matrix.mem_zonotope_iff, vadd_eq_add]
  constructor
  · rintro ⟨c', hc', rfl⟩
    refine ⟨A *ᵥ fun e ↦ if τ' e = τ e then c' e else 1 - c' e,
      ⟨fun e ↦ if τ' e = τ e then c' e else 1 - c' e, fun e ↦ ?_, rfl⟩, ?_⟩
    · by_cases hτ : τ' e = τ e
      · simp [hτ, hc' e]
      · simp [hτ]; constructor <;> linarith [(hc' e).1, (hc' e).2]
    · ext v
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      change A v e * δ e + A v e * (if τ' e = τ e then c' e else 1 - c' e) = A' v e * c' e
      rw [hcol e v]
      dsimp only [δ]
      by_cases hτ : τ' e = τ e <;> simp [hτ]; ring
  · rintro ⟨_, ⟨c, hc, rfl⟩, rfl⟩
    refine ⟨fun e ↦ if τ' e = τ e then c e else 1 - c e, fun e ↦ ?_, ?_⟩
    · by_cases hτ : τ' e = τ e
      · simp [hτ, hc e]
      · simp [hτ]; constructor <;> linarith [(hc e).1, (hc e).2]
    · ext v
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      change A' v e * (if τ' e = τ e then c e else 1 - c e) = A v e * δ e + A v e * c e
      rw [hcol e v]
      dsimp only [δ]
      by_cases hτ : τ' e = τ e <;> simp [hτ]; ring

/-- When a signed bidirected graph `Γ` on `Fin n` has distinct incidence columns under `τ`, its
acyclotope equals the sub-zonotope of `coxeterPermutahedron` generated by the image finset of its
columns. -/
theorem zonotope_incidenceMatrix_eq_zonotope_image {n : ℕ} {E : Type*} [Fintype E]
    (Γ : SignedBidirectedGraph (Fin n) E) (τ : E → Bool)
    (hinj : Function.Injective (Γ.incidenceMatrix τ).col) :
    Matrix.zonotope ((Γ.incidenceMatrix τ).map Int.cast) =
      Convex.zonotope (Finset.univ.image (Γ.incidenceMatrix τ).col)
        (fun α i ↦ (α i : ℝ)) := by
  let emb : E ↪ (Fin n → ℤ) := ⟨(Γ.incidenceMatrix τ).col, hinj⟩
  have himg : Finset.univ.image (Γ.incidenceMatrix τ).col = Finset.univ.map emb :=
    (Finset.map_eq_image emb Finset.univ).symm
  rw [himg, Convex.zonotope_map, Matrix.zonotope_def]
  rfl

/-- Sub-zonotope inclusion into `coxeterPermutahedron Φpos` for any signed bidirected graph with
distinct positive-root columns in `Φpos`. -/
theorem zonotope_subset_coxeterPermutahedron_of_col_mem {n : ℕ} {E : Type*} [Fintype E]
    (Γ : SignedBidirectedGraph (Fin n) E) (τ : E → Bool) {Φpos : Finset (Fin n → ℤ)}
    (hpos : ∀ e : E, (Γ.incidenceMatrix τ).col e ∈ Φpos)
    (hinj : Function.Injective (Γ.incidenceMatrix τ).col) :
    (∃ Ψ : Finset (Fin n → ℤ), Ψ ⊆ Φpos ∧
      Matrix.zonotope ((Γ.incidenceMatrix τ).map Int.cast) =
        Convex.zonotope Ψ (fun α i ↦ (α i : ℝ))) ∧
    Matrix.zonotope ((Γ.incidenceMatrix τ).map Int.cast) ⊆ coxeterPermutahedron Φpos := by
  let Ψ : Finset (Fin n → ℤ) := Finset.univ.image (Γ.incidenceMatrix τ).col
  have hΨ : Ψ ⊆ Φpos := by
    intro α hα
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hα
    exact hpos e
  have hEq := zonotope_incidenceMatrix_eq_zonotope_image Γ τ hinj
  exact ⟨⟨Ψ, hΨ, hEq⟩, hEq ▸ Convex.zonotope_mono hΨ⟩

/-- Sub-zonotope inclusion into the type-$A_{n-1}$ Coxeter permutahedron for positive-root
biorientations with distinct columns. -/
theorem zonotope_subset_typeA_coxeterPermutahedron {n : ℕ} {E : Type*} [Fintype E]
    (Γ : SignedBidirectedGraph (Fin n) E) (τ : E → Bool)
    (hpos : ∀ e : E, (Γ.incidenceMatrix τ).col e ∈ typeAPosRoots n)
    (hinj : Function.Injective (Γ.incidenceMatrix τ).col) :
    Matrix.zonotope ((Γ.incidenceMatrix τ).map Int.cast) ⊆
      coxeterPermutahedron (typeAPosRoots n) :=
  (zonotope_subset_coxeterPermutahedron_of_col_mem Γ τ hpos hinj).2

/-- Sub-zonotope inclusion into the type-$D_n$ Coxeter permutahedron for positive-root
biorientations with distinct columns. -/
theorem zonotope_subset_typeD_coxeterPermutahedron {n : ℕ} {E : Type*} [Fintype E]
    (Γ : SignedBidirectedGraph (Fin n) E) (τ : E → Bool)
    (hpos : ∀ e : E, (Γ.incidenceMatrix τ).col e ∈ typeDPosRoots n)
    (hinj : Function.Injective (Γ.incidenceMatrix τ).col) :
    Matrix.zonotope ((Γ.incidenceMatrix τ).map Int.cast) ⊆
      coxeterPermutahedron (typeDPosRoots n) :=
  (zonotope_subset_coxeterPermutahedron_of_col_mem Γ τ hpos hinj).2

/-- Sub-zonotope inclusion into the type-$B_n$ Coxeter permutahedron for positive-root
biorientations with distinct columns. -/
theorem zonotope_subset_typeB_coxeterPermutahedron {n : ℕ} {E : Type*} [Fintype E]
    (Γ : SignedBidirectedGraph (Fin n) E) (τ : E → Bool)
    (hpos : ∀ e : E, (Γ.incidenceMatrix τ).col e ∈ typeBPosRoots n)
    (hinj : Function.Injective (Γ.incidenceMatrix τ).col) :
    Matrix.zonotope ((Γ.incidenceMatrix τ).map Int.cast) ⊆
      coxeterPermutahedron (typeBPosRoots n) :=
  (zonotope_subset_coxeterPermutahedron_of_col_mem Γ τ hpos hinj).2

/-- Sub-zonotope inclusion into the type-$C_n$ Coxeter permutahedron for positive-root
biorientations with distinct columns. -/
theorem zonotope_subset_typeC_coxeterPermutahedron {n : ℕ} {E : Type*} [Fintype E]
    (Γ : SignedBidirectedGraph (Fin n) E) (τ : E → Bool)
    (hpos : ∀ e : E, (Γ.incidenceMatrix τ).col e ∈ typeCPosRoots n)
    (hinj : Function.Injective (Γ.incidenceMatrix τ).col) :
    Matrix.zonotope ((Γ.incidenceMatrix τ).map Int.cast) ⊆
      coxeterPermutahedron (typeCPosRoots n) :=
  (zonotope_subset_coxeterPermutahedron_of_col_mem Γ τ hpos hinj).2

/-- Every signed bidirected graph whose columns under `τ` lie in $\Phi^+ \cup (-\Phi^+)$ admits a
positive-root biorientation `τpos`, and when its positive-root columns are distinct, the
acyclotope under `τ` is a translate of a sub-zonotope of `coxeterPermutahedron Φpos`. -/
theorem isTranslateSet_subzonotope_coxeterPermutahedron {n : ℕ} {E : Type*} [Fintype E]
    (Γ : SignedBidirectedGraph (Fin n) E) (τ : E → Bool) {Φpos : Finset (Fin n → ℤ)}
    (hroots : ∀ e : E, (Γ.incidenceMatrix τ).col e ∈ Φpos ∨
      -(Γ.incidenceMatrix τ).col e ∈ Φpos)
    (hno_par : ∀ e₁ e₂ : E,
      ((Γ.incidenceMatrix τ).col e₁ = (Γ.incidenceMatrix τ).col e₂ ∨
        (Γ.incidenceMatrix τ).col e₁ = -(Γ.incidenceMatrix τ).col e₂) → e₁ = e₂) :
    ∃ Ψ : Finset (Fin n → ℤ), Ψ ⊆ Φpos ∧
      Convex.IsTranslateSet
        (Convex.zonotope Ψ (fun α i ↦ (α i : ℝ)))
        (Matrix.zonotope ((Γ.incidenceMatrix τ).map Int.cast)) := by
  let τpos : E → Bool := fun e ↦ if (Γ.incidenceMatrix τ).col e ∈ Φpos then τ e else !(τ e)
  have hcol_pos_eq : ∀ e : E, (Γ.incidenceMatrix τpos).col e =
      if (Γ.incidenceMatrix τ).col e ∈ Φpos then (Γ.incidenceMatrix τ).col e
      else -(Γ.incidenceMatrix τ).col e := by
    intro e; ext x
    change Γ.incidenceCol τpos e x = _
    by_cases he : (Γ.incidenceMatrix τ).col e ∈ Φpos
    · have hτe : τpos e = τ e := ite_eq_left_iff.mpr (fun h ↦ False.elim (h he))
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h he)), Matrix.col_apply,
        SignedBidirectedGraph.incidenceMatrix_apply, incidenceCol_eq_or_neg Γ τ τpos e x, hτe]
      simp
    · have hτe : τpos e = !(τ e) := ite_eq_right_iff.mpr (fun h ↦ False.elim (he h))
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (he h)), Pi.neg_apply, Matrix.col_apply,
        SignedBidirectedGraph.incidenceMatrix_apply, incidenceCol_eq_or_neg Γ τ τpos e x, hτe]
      simp
  have hmem : ∀ e : E, (Γ.incidenceMatrix τpos).col e ∈ Φpos := fun e ↦ by
    rw [hcol_pos_eq e]
    split_ifs with he
    · exact he
    · exact (hroots e).resolve_left he
  have hinj : Function.Injective (Γ.incidenceMatrix τpos).col := fun e₁ e₂ hEq ↦ by
    rw [hcol_pos_eq e₁, hcol_pos_eq e₂] at hEq
    refine hno_par e₁ e₂ ?_
    split_ifs at hEq
    · exact Or.inl hEq
    · exact Or.inr hEq
    · exact Or.inr (neg_eq_iff_eq_neg.mp hEq)
    · exact Or.inl (neg_inj.mp hEq)
  obtain ⟨⟨Ψ, hΨ, hZ⟩, -⟩ := zonotope_subset_coxeterPermutahedron_of_col_mem Γ τpos hmem hinj
  refine ⟨Ψ, hΨ, ?_⟩
  rw [← hZ]
  exact isTranslateSet_zonotope_incidenceMatrix Γ τpos τ

end ClassicalRoots

/-! ### 2. Homothety with Zaslavsky's centrally symmetric acyclotope -/

section ZaslavskyHomothety

/-- Zaslavsky's centrally symmetric signed acyclotope
$\{A_\Gamma c : c \in [-1, 1]^E\} \subseteq \mathbb{R}^V$. -/
def symmetricSignedAcyclotope {V E : Type*} [Fintype E] [DecidableEq V]
    (Γ : SignedBidirectedGraph V E) (τ : E → Bool) : Set (V → ℝ) :=
  {x | ∃ c : E → ℝ, (∀ e, -1 ≤ c e ∧ c e ≤ 1) ∧
    ((Γ.incidenceMatrix τ).map Int.cast) *ᵥ c = x}

/-- Definitional unfolding of `symmetricSignedAcyclotope`. -/
theorem symmetricSignedAcyclotope_def {V E : Type*} [Fintype E] [DecidableEq V]
    (Γ : SignedBidirectedGraph V E) (τ : E → Bool) :
    symmetricSignedAcyclotope Γ τ =
      {x | ∃ c : E → ℝ, (∀ e, -1 ≤ c e ∧ c e ≤ 1) ∧
        ((Γ.incidenceMatrix τ).map Int.cast) *ᵥ c = x} := rfl

@[simp]
theorem mem_symmetricSignedAcyclotope_iff {V E : Type*} [Fintype E] [DecidableEq V]
    {Γ : SignedBidirectedGraph V E} {τ : E → Bool} {x : V → ℝ} :
    x ∈ symmetricSignedAcyclotope Γ τ ↔
      ∃ c : E → ℝ, (∀ e, -1 ≤ c e ∧ c e ≤ 1) ∧
        ((Γ.incidenceMatrix τ).map Int.cast) *ᵥ c = x := Iff.rfl

/-- Central symmetry of `symmetricSignedAcyclotope`. -/
theorem neg_symmetricSignedAcyclotope {V E : Type*} [Fintype E] [DecidableEq V]
    (Γ : SignedBidirectedGraph V E) (τ : E → Bool) :
    -symmetricSignedAcyclotope Γ τ = symmetricSignedAcyclotope Γ τ := by
  ext x
  simp only [Set.mem_neg, mem_symmetricSignedAcyclotope_iff]
  constructor <;> rintro ⟨c, hc, hx⟩
  · refine ⟨-c, fun e ↦ ⟨by linarith [Pi.neg_apply c e, (hc e).2],
        by linarith [Pi.neg_apply c e, (hc e).1]⟩, ?_⟩
    rw [Matrix.mulVec_neg, hx, neg_neg]
  · refine ⟨-c, fun e ↦ ⟨by linarith [Pi.neg_apply c e, (hc e).2],
        by linarith [Pi.neg_apply c e, (hc e).1]⟩, ?_⟩
    rw [Matrix.mulVec_neg, hx]

/-- Zaslavsky's centrally symmetric acyclotope is the translate by $-A_\Gamma \mathbf{1}$ of the
second dilate $2 \cdot \mathrm{Zono}(A_\Gamma)$ of the signed acyclotope. -/
theorem symmetricSignedAcyclotope_eq_two_smul_sub {V E : Type*} [Fintype E]
    [DecidableEq V] (Γ : SignedBidirectedGraph V E) (τ : E → Bool) :
    symmetricSignedAcyclotope Γ τ =
      (fun x ↦ (2 : ℝ) • x - ((Γ.incidenceMatrix τ).map Int.cast) *ᵥ (fun _ ↦ 1)) ''
        Matrix.zonotope ((Γ.incidenceMatrix τ).map Int.cast) := by
  let A : Matrix V E ℝ := (Γ.incidenceMatrix τ).map Int.cast
  ext x
  simp only [mem_symmetricSignedAcyclotope_iff, Set.mem_image, Matrix.mem_zonotope_iff]
  constructor
  · rintro ⟨c, hc, rfl⟩
    refine ⟨A *ᵥ fun e ↦ (c e + 1) / 2,
      ⟨fun e ↦ (c e + 1) / 2,
        fun e ↦ ⟨by linarith [(hc e).1], by linarith [(hc e).2]⟩, rfl⟩, ?_⟩
    change (2 : ℝ) • (A *ᵥ fun e ↦ (c e + 1) / 2) - A *ᵥ (fun _ ↦ 1) = A *ᵥ c
    rw [← Matrix.mulVec_smul, ← Matrix.mulVec_sub]
    congr 1; ext e; simp; ring
  · rintro ⟨_, ⟨d, hd, rfl⟩, rfl⟩
    refine ⟨fun e ↦ 2 * d e - 1,
      fun e ↦ ⟨by linarith [(hd e).1], by linarith [(hd e).2]⟩, ?_⟩
    change A *ᵥ (fun e ↦ 2 * d e - 1) = (2 : ℝ) • (A *ᵥ d) - A *ᵥ (fun _ ↦ 1)
    rw [← Matrix.mulVec_smul, ← Matrix.mulVec_sub]
    congr 1

/-- The signed acyclotope `Matrix.zonotope ((Γ.incidenceMatrix τ).map Int.cast)` is homothetic to
Zaslavsky's centrally symmetric acyclotope `symmetricSignedAcyclotope Γ τ`. -/
theorem isHomotheticSet_symmetricSignedAcyclotope {V E : Type*} [Fintype E]
    [DecidableEq V] (Γ : SignedBidirectedGraph V E) (τ : E → Bool) :
    Convex.IsHomotheticSet
      (Matrix.zonotope ((Γ.incidenceMatrix τ).map Int.cast))
      (symmetricSignedAcyclotope Γ τ) := by
  rw [Convex.isHomotheticSet_iff]
  let A : Matrix V E ℝ := (Γ.incidenceMatrix τ).map Int.cast
  refine ⟨-(A *ᵥ fun _ ↦ 1), 2, by norm_num, ?_⟩
  rw [symmetricSignedAcyclotope_eq_two_smul_sub]
  ext x
  simp only [Set.mem_image, Set.mem_vadd_set, Set.mem_smul_set, vadd_eq_add]
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨(2 : ℝ) • z, ⟨z, hz, rfl⟩, ?_⟩
    change -(A *ᵥ fun _ ↦ 1) + (2 : ℝ) • z = (2 : ℝ) • z - A *ᵥ fun _ ↦ 1
    abel
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    refine ⟨z, hz, ?_⟩
    change (2 : ℝ) • z - A *ᵥ (fun _ ↦ 1) = -(A *ᵥ fun _ ↦ 1) + (2 : ℝ) • z
    abel

end ZaslavskyHomothety

/-! ### 3. Steinitz / planar orientation duality -/

section PlanarOrientationDuality

/-- All-positive-link `SignedBidirectedGraph` associated with the $1$-skeleton `polytopeGraph hQ`
of a $3$-polytope $Q \subset \mathbb{R}^3$ and a reference orientation `oQ`. -/
def polytopeSignedGraph {Q : Set (EuclideanSpace ℝ (Fin 3))}
    (hQ : Convex.IsPolytope Q) (oQ : (polytopeGraph hQ).Orientation) :
    SignedBidirectedGraph (Face₀ Q) (Face₁ Q) where
  edge e := .posLink (oQ.tail ⟨e, trivial⟩).1 (oQ.head ⟨e, trivial⟩).1

/-- Definitional unfolding of `polytopeSignedGraph`. -/
theorem polytopeSignedGraph_def {Q : Set (EuclideanSpace ℝ (Fin 3))}
    (hQ : Convex.IsPolytope Q) (oQ : (polytopeGraph hQ).Orientation) :
    polytopeSignedGraph hQ oQ =
      { edge := fun e ↦ .posLink (oQ.tail ⟨e, trivial⟩).1 (oQ.head ⟨e, trivial⟩).1 } := rfl

@[simp]
theorem polytopeSignedGraph_edge {Q : Set (EuclideanSpace ℝ (Fin 3))}
    (hQ : Convex.IsPolytope Q) (oQ : (polytopeGraph hQ).Orientation) (e : Face₁ Q) :
    (polytopeSignedGraph hQ oQ).edge e =
      .posLink (oQ.tail ⟨e, trivial⟩).1 (oQ.head ⟨e, trivial⟩).1 := rfl

/-- Every edge of `polytopeSignedGraph hQ oQ` is a positive link. -/
@[simp]
theorem isPosLink_polytopeSignedGraph {Q : Set (EuclideanSpace ℝ (Fin 3))}
    (hQ : Convex.IsPolytope Q) (oQ : (polytopeGraph hQ).Orientation) (e : Face₁ Q) :
    ((polytopeSignedGraph hQ oQ).edge e).isPosLink = true := rfl

/-- Every `polytopeSignedGraph hQ oQ` has loopless links. -/
instance instIsLooplessLinksPolytopeSignedGraph {Q : Set (EuclideanSpace ℝ (Fin 3))}
    (hQ : Convex.IsPolytope Q) (oQ : (polytopeGraph hQ).Orientation) :
    IsLooplessLinks (polytopeSignedGraph hQ oQ) where
  ne_of_link e u v h := by
    rcases h with hEq | hEq <;> cases hEq
    exact (oQ.isLink ⟨e, trivial⟩).1

private lemma polytopeSignedGraph_incidenceCol_eq {Q : Set (EuclideanSpace ℝ (Fin 3))}
    (hQ : Convex.IsPolytope Q) (oQ : (polytopeGraph hQ).Orientation)
    [DecidableEq (Face₀ Q)] (τ : Face₁ Q → Bool) (e : Face₁ Q) (v : Face₀ Q) :
    (polytopeSignedGraph hQ oQ).incidenceCol τ e v =
      SignedBidirectedGraph.orientSign (τ e) *
        oQ.incidenceMatrix ℤ ⟨v, trivial⟩ ⟨e, trivial⟩ := by
  rw [(polytopeSignedGraph hQ oQ).incidenceCol_posLink τ rfl v, oQ.incidenceMatrix_apply]
  have h1 : (oQ.tail ⟨e, trivial⟩ = ⟨v, trivial⟩) ↔ v = (oQ.tail ⟨e, trivial⟩).1 :=
    ⟨fun h ↦ (congrArg Subtype.val h).symm, fun h ↦ Subtype.ext h.symm⟩
  have h2 : (oQ.head ⟨e, trivial⟩ = ⟨v, trivial⟩) ↔ v = (oQ.head ⟨e, trivial⟩).1 :=
    ⟨fun h ↦ (congrArg Subtype.val h).symm, fun h ↦ Subtype.ext h.symm⟩
  simp only [h1, h2]
  split_ifs <;> ring

/-- Explicit bijection between biorientations of the primal $1$-skeleton and biorientations of
the polar $1$-skeleton induced by `dualEdgeEquiv hP h0`. -/
noncomputable def dualBiorientationEquiv {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsPolytope P) (h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ interior P) :
    (Face₁ P → Bool) ≃ (Face₁ (InnerProductSpace.oneSidedPolar P) → Bool) :=
  Equiv.arrowCongr (dualEdgeEquiv hP h0) (Equiv.refl Bool)

/-- Definitional unfolding of `dualBiorientationEquiv`. -/
theorem dualBiorientationEquiv_def {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsPolytope P) (h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ interior P) :
    dualBiorientationEquiv hP h0 =
      Equiv.arrowCongr (dualEdgeEquiv hP h0) (Equiv.refl Bool) := rfl

@[simp]
theorem dualBiorientationEquiv_apply {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsPolytope P) (h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ interior P)
    (τ : Face₁ P → Bool) (e' : Face₁ (InnerProductSpace.oneSidedPolar P)) :
    dualBiorientationEquiv hP h0 τ e' = τ ((dualEdgeEquiv hP h0).symm e') := rfl

@[simp]
theorem dualBiorientationEquiv_symm_apply {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsPolytope P) (h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ interior P)
    (τ' : Face₁ (InnerProductSpace.oneSidedPolar P) → Bool) (e : Face₁ P) :
    (dualBiorientationEquiv hP h0).symm τ' e = τ' (dualEdgeEquiv hP h0 e) := rfl

/-- **Planar orientation duality (general polar orientation witness)**: for any polar orientation
`o_polar` witnessing `isOrientation_dualBoundary hP h0 o`, a biorientation `τ` of the primal
$1$-skeleton is totally cyclic if and only if `dualBiorientationEquiv hP h0 τ` is acyclic on the
polar $1$-skeleton. -/
theorem isTotallyCyclic_iff_polar_isAcyclic_of_incidence
    {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsPolytope P) (h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ interior P)
    (o : (polytopeGraph hP).Orientation)
    (o_polar : (polytopeGraph
      (Convex.isPolytope_oneSidedPolar_of_zero_mem_interior hP h0).1).Orientation)
    (hinc : ∀ (F : Face₂ P) (e : Face₁ P),
      (boundary₂ hP h0 o)ᵀ F e =
        o_polar.incidenceMatrix ℤ
          ⟨dualFacetVertexEquiv hP h0 F, trivial⟩ ⟨dualEdgeEquiv hP h0 e, trivial⟩)
    (τ : Face₁ P → Bool) :
    (polytopeSignedGraph hP o).IsTotallyCyclic τ ↔
      (polytopeSignedGraph
        (Convex.isPolytope_oneSidedPolar_of_zero_mem_interior hP h0).1 o_polar).IsAcyclic
        (dualBiorientationEquiv hP h0 τ) := by
  classical
  let hpol := (Convex.isPolytope_oneSidedPolar_of_zero_mem_interior hP h0).1
  let _ := fintypeFace₀ hP
  let _ := fintypeFace₁ hP
  let _ := fintypeFace₂ hP
  let _ := fintypeFace₀ hpol
  let _ := fintypeFace₁ hpol
  let Γ₁ := polytopeSignedGraph hP o
  let Γ₂ := polytopeSignedGraph hpol o_polar
  let τ' := dualBiorientationEquiv hP h0 τ
  let B₁ : Matrix (Face₀ P) (Face₁ P) ℝ := (boundary₁ hP o).map Int.cast
  let B₂ : Matrix (Face₁ P) (Face₂ P) ℝ := (boundary₂ hP h0 o).map Int.cast
  let s : Face₁ P → ℝ := fun e ↦ (SignedBidirectedGraph.orientSign (τ e) : ℝ)
  have hs_sq : ∀ e : Face₁ P, s e * s e = 1 := fun e ↦ by
    dsimp only [s]
    exact_mod_cast SignedBidirectedGraph.orientSign_mul_self (τ e)
  have hcol₁ : ∀ (e : Face₁ P) (v : Face₀ P),
      (Γ₁.incidenceCol τ e v : ℝ) = s e * B₁ v e := fun e v ↦ by
    have h := congrArg (Int.cast : ℤ → ℝ) (polytopeSignedGraph_incidenceCol_eq hP o τ e v)
    have hB : B₁ v e = (o.incidenceMatrix ℤ ⟨v, trivial⟩ ⟨e, trivial⟩ : ℝ) := by
      dsimp only [B₁]
      rw [Matrix.map_apply, boundary₁_apply, o.incidenceMatrix_apply]
      have ht : (o.tail ⟨e, trivial⟩ = ⟨v, trivial⟩) ↔ edgeTail o e = v :=
        ⟨fun h' ↦ congrArg Subtype.val h', fun h' ↦ Subtype.ext h'⟩
      have hh : (o.head ⟨e, trivial⟩ = ⟨v, trivial⟩) ↔ edgeHead o e = v :=
        ⟨fun h' ↦ congrArg Subtype.val h', fun h' ↦ Subtype.ext h'⟩
      simp only [ht, hh]
    rw [Int.cast_mul] at h
    exact h.trans (by rw [hB])
  have hcol₂ : ∀ (e : Face₁ P) (F : Face₂ P),
      (Γ₂.incidenceCol τ' (dualEdgeEquiv hP h0 e) (dualFacetVertexEquiv hP h0 F) : ℝ) =
        s e * B₂ e F := fun e F ↦ by
    have h1 := polytopeSignedGraph_incidenceCol_eq hpol o_polar τ'
      (dualEdgeEquiv hP h0 e) (dualFacetVertexEquiv hP h0 F)
    have hτ' : τ' (dualEdgeEquiv hP h0 e) = τ e := by
      simp only [τ', dualBiorientationEquiv_apply, Equiv.symm_apply_apply]
    rw [hτ', ← hinc F e, Matrix.transpose_apply] at h1
    have h2 := congrArg (Int.cast : ℤ → ℝ) h1
    simpa [Γ₂, s, B₂, Int.cast_mul] using h2
  have hker_eq : LinearMap.ker B₁.mulVecLin = LinearMap.range B₂.mulVecLin :=
    ker_boundary₁_eq_range_boundary₂ hP h0 o
  rw [Γ₁.isTotallyCyclic_iff_exists_pos_flow τ, Γ₂.isAcyclic_iff_exists_potential τ']
  constructor
  · rintro ⟨c, hc_pos, hflow⟩
    let x : Face₁ P → ℝ := fun e ↦ s e * c e
    have hx_ker : x ∈ LinearMap.ker B₁.mulVecLin := by
      rw [LinearMap.mem_ker]
      ext v
      rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply, ← hflow v]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [hcol₁ e v]; dsimp only [x]; ring
    rw [hker_eq] at hx_ker
    obtain ⟨ψ, hψ⟩ := hx_ker
    refine ⟨fun v' ↦ ψ ((dualFacetVertexEquiv hP h0).symm v'), fun e' ↦ ?_⟩
    let e : Face₁ P := (dualEdgeEquiv hP h0).symm e'
    have he' : e' = dualEdgeEquiv hP h0 e := ((dualEdgeEquiv hP h0).apply_symm_apply e').symm
    rw [he', ← Equiv.sum_comp (dualFacetVertexEquiv hP h0)]
    have hsum : (∑ F : Face₂ P,
        ψ ((dualFacetVertexEquiv hP h0).symm (dualFacetVertexEquiv hP h0 F)) *
          (Γ₂.incidenceCol τ' (dualEdgeEquiv hP h0 e) (dualFacetVertexEquiv hP h0 F) : ℝ)) =
        c e := by
      calc (∑ F : Face₂ P,
            ψ ((dualFacetVertexEquiv hP h0).symm (dualFacetVertexEquiv hP h0 F)) *
              (Γ₂.incidenceCol τ' (dualEdgeEquiv hP h0 e) (dualFacetVertexEquiv hP h0 F) : ℝ))
          = ∑ F : Face₂ P, s e * (B₂ e F * ψ F) := by
            refine Finset.sum_congr rfl fun F _ ↦ ?_
            rw [(dualFacetVertexEquiv hP h0).symm_apply_apply F, hcol₂ e F]; ring
        _ = s e * (B₂ *ᵥ ψ) e := by
            rw [← Finset.mul_sum]; rfl
        _ = s e * x e := by rw [← Matrix.mulVecLin_apply, hψ]
        _ = (s e * s e) * c e := by dsimp only [x]; ring
        _ = c e := by rw [hs_sq e, one_mul]
    rw [hsum]
    exact hc_pos e
  · rintro ⟨φ, hφ⟩
    let ψ : Face₂ P → ℝ := fun F ↦ φ (dualFacetVertexEquiv hP h0 F)
    let x : Face₁ P → ℝ := B₂ *ᵥ ψ
    have hx_ker : x ∈ LinearMap.ker B₁.mulVecLin := hker_eq ▸ ⟨ψ, rfl⟩
    let c : Face₁ P → ℝ := fun e ↦ s e * x e
    refine ⟨c, fun e ↦ ?_, fun v ↦ ?_⟩
    · have hsum : c e = ∑ v' : Face₀ (InnerProductSpace.oneSidedPolar P),
          φ v' * (Γ₂.incidenceCol τ' (dualEdgeEquiv hP h0 e) v' : ℝ) := by
        rw [← Equiv.sum_comp (dualFacetVertexEquiv hP h0)]
        calc c e
            = s e * ∑ F : Face₂ P, B₂ e F * ψ F := rfl
          _ = ∑ F : Face₂ P, ψ F * (s e * B₂ e F) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun F _ ↦ by ring
          _ = ∑ F : Face₂ P, φ (dualFacetVertexEquiv hP h0 F) *
              (Γ₂.incidenceCol τ' (dualEdgeEquiv hP h0 e) (dualFacetVertexEquiv hP h0 F) : ℝ) := by
              refine Finset.sum_congr rfl fun F _ ↦ ?_
              rw [hcol₂ e F]
      rw [hsum]
      exact hφ (dualEdgeEquiv hP h0 e)
    · have hv0 : (B₁ *ᵥ x) v = 0 := congr_fun (LinearMap.mem_ker.mp hx_ker) v
      rw [← hv0, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [hcol₁ e v]
      calc (s e * x e) * (s e * B₁ v e)
          = (s e * s e) * (B₁ v e * x e) := by ring
        _ = B₁ v e * x e := by rw [hs_sq e, one_mul]

/-- **Planar / Steinitz orientation duality**: a biorientation `τ` of the $1$-skeleton of an
origin-interior $3$-polytope $P \subset \mathbb{R}^3$ is totally cyclic if and only if the dual
biorientation `dualBiorientationEquiv hP h0 τ` on the polar $1$-skeleton is acyclic. -/
theorem isTotallyCyclic_iff_polar_isAcyclic {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsPolytope P) (h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ interior P)
    (o : (polytopeGraph hP).Orientation) (τ : Face₁ P → Bool) :
    (polytopeSignedGraph hP o).IsTotallyCyclic τ ↔
      (polytopeSignedGraph
        (Convex.isPolytope_oneSidedPolar_of_zero_mem_interior hP h0).1
        (dualOrientation hP h0 o)).IsAcyclic (dualBiorientationEquiv hP h0 τ) :=
  isTotallyCyclic_iff_polar_isAcyclic_of_incidence hP h0 o (dualOrientation hP h0 o)
    (dualBoundary_eq_incidenceMatrix hP h0 o) τ

/-- Explicit bijection between totally cyclic biorientations of the primal $1$-skeleton of $P$
and acyclic biorientations of the polar $1$-skeleton of $P^\circ$. -/
noncomputable def totallyCyclicEquivPolarAcyclic {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsPolytope P) (h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ interior P)
    (o : (polytopeGraph hP).Orientation) :
    {τ : Face₁ P → Bool // (polytopeSignedGraph hP o).IsTotallyCyclic τ} ≃
      {τ' : Face₁ (InnerProductSpace.oneSidedPolar P) → Bool //
        (polytopeSignedGraph
          (Convex.isPolytope_oneSidedPolar_of_zero_mem_interior hP h0).1
          (dualOrientation hP h0 o)).IsAcyclic τ'} where
  toFun τ := ⟨dualBiorientationEquiv hP h0 τ.1,
    (isTotallyCyclic_iff_polar_isAcyclic hP h0 o τ.1).mp τ.2⟩
  invFun τ' := ⟨(dualBiorientationEquiv hP h0).symm τ'.1, by
    rw [isTotallyCyclic_iff_polar_isAcyclic hP h0 o, Equiv.apply_symm_apply]
    exact τ'.2⟩
  left_inv τ := Subtype.ext ((dualBiorientationEquiv hP h0).symm_apply_apply τ.1)
  right_inv τ' := Subtype.ext ((dualBiorientationEquiv hP h0).apply_symm_apply τ'.1)

/-- Definitional unfolding of `totallyCyclicEquivPolarAcyclic`. -/
theorem totallyCyclicEquivPolarAcyclic_def {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsPolytope P) (h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ interior P)
    (o : (polytopeGraph hP).Orientation) :
    totallyCyclicEquivPolarAcyclic hP h0 o =
      { toFun := fun τ ↦ ⟨dualBiorientationEquiv hP h0 τ.1,
          (isTotallyCyclic_iff_polar_isAcyclic hP h0 o τ.1).mp τ.2⟩
        invFun := fun τ' ↦ ⟨(dualBiorientationEquiv hP h0).symm τ'.1, by
          rw [isTotallyCyclic_iff_polar_isAcyclic hP h0 o, Equiv.apply_symm_apply]
          exact τ'.2⟩
        left_inv := fun τ ↦ Subtype.ext ((dualBiorientationEquiv hP h0).symm_apply_apply τ.1)
        right_inv := fun τ' ↦ Subtype.ext ((dualBiorientationEquiv hP h0).apply_symm_apply τ'.1) }
    := rfl

@[simp]
theorem totallyCyclicEquivPolarAcyclic_apply_coe {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsPolytope P) (h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ interior P)
    (o : (polytopeGraph hP).Orientation)
    (τ : {τ : Face₁ P → Bool // (polytopeSignedGraph hP o).IsTotallyCyclic τ}) :
    ((totallyCyclicEquivPolarAcyclic hP h0 o τ :
      {τ' : Face₁ (InnerProductSpace.oneSidedPolar P) → Bool //
        (polytopeSignedGraph
          (Convex.isPolytope_oneSidedPolar_of_zero_mem_interior hP h0).1
          (dualOrientation hP h0 o)).IsAcyclic τ'}) :
      Face₁ (InnerProductSpace.oneSidedPolar P) → Bool) =
      dualBiorientationEquiv hP h0 τ.1 := rfl

@[simp]
theorem totallyCyclicEquivPolarAcyclic_symm_apply_coe {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsPolytope P) (h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ interior P)
    (o : (polytopeGraph hP).Orientation)
    (τ' : {τ' : Face₁ (InnerProductSpace.oneSidedPolar P) → Bool //
      (polytopeSignedGraph
        (Convex.isPolytope_oneSidedPolar_of_zero_mem_interior hP h0).1
        (dualOrientation hP h0 o)).IsAcyclic τ'}) :
    (((totallyCyclicEquivPolarAcyclic hP h0 o).symm τ' :
      {τ : Face₁ P → Bool // (polytopeSignedGraph hP o).IsTotallyCyclic τ}) : Face₁ P → Bool) =
      (dualBiorientationEquiv hP h0).symm τ'.1 := rfl

/-- Cardinality equality between totally cyclic primal orientations and acyclic polar
orientations of an origin-interior $3$-polytope. -/
theorem ncard_isTotallyCyclic_eq_ncard_polar_isAcyclic {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsPolytope P) (h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ interior P)
    (o : (polytopeGraph hP).Orientation) :
    {τ : Face₁ P → Bool | (polytopeSignedGraph hP o).IsTotallyCyclic τ}.ncard =
      {τ' : Face₁ (InnerProductSpace.oneSidedPolar P) → Bool |
        (polytopeSignedGraph
          (Convex.isPolytope_oneSidedPolar_of_zero_mem_interior hP h0).1
          (dualOrientation hP h0 o)).IsAcyclic τ'}.ncard := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr (totallyCyclicEquivPolarAcyclic hP h0 o)

/-- Intended-domain non-vacuity: the $1$-skeleton of `regularTetrahedron` admits at least one
totally cyclic biorientation (witnessed via an injective vertex potential on the polar
$1$-skeleton and `totallyCyclicEquivPolarAcyclic`). -/
theorem nonempty_totallyCyclic_regularTetrahedron
    (o : (polytopeGraph isPolytope_regularTetrahedron).Orientation) :
    Nonempty {τ : Face₁ regularTetrahedron → Bool //
      (polytopeSignedGraph isPolytope_regularTetrahedron o).IsTotallyCyclic τ} := by
  classical
  let hP := isPolytope_regularTetrahedron
  let h0 := zero_mem_interior_regularTetrahedron
  let hpol := (Convex.isPolytope_oneSidedPolar_of_zero_mem_interior hP h0).1
  let _ := fintypeFace₀ hpol
  let _ := fintypeFace₁ hpol
  let o_pol := dualOrientation hP h0 o
  let Γ_pol := polytopeSignedGraph hpol o_pol
  let eqV := Fintype.equivFin (Face₀ (InnerProductSpace.oneSidedPolar regularTetrahedron))
  let φ : Face₀ (InnerProductSpace.oneSidedPolar regularTetrahedron) → ℝ :=
    fun v ↦ ((eqV v : ℕ) : ℝ)
  let τ' : Face₁ (InnerProductSpace.oneSidedPolar regularTetrahedron) → Bool :=
    fun e' ↦ decide (φ (o_pol.head ⟨e', trivial⟩).1 < φ (o_pol.tail ⟨e', trivial⟩).1)
  have hacyc : Γ_pol.IsAcyclic τ' := by
    rw [Γ_pol.isAcyclic_iff_exists_potential τ']
    refine ⟨φ, fun e' ↦ ?_⟩
    let u := (o_pol.tail ⟨e', trivial⟩).1
    let w := (o_pol.head ⟨e', trivial⟩).1
    have huw : u ≠ w := (o_pol.isLink ⟨e', trivial⟩).1
    have hφ_ne : φ u ≠ φ w := fun h ↦ huw (eqV.injective (Fin.ext (Nat.cast_injective h)))
    have hsum : (∑ v : Face₀ (InnerProductSpace.oneSidedPolar regularTetrahedron),
        φ v * (Γ_pol.incidenceCol τ' e' v : ℝ)) =
        (SignedBidirectedGraph.orientSign (τ' e') : ℝ) * (φ u - φ w) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨huw.symm, Finset.mem_univ w⟩)]
      have hrest : ∑ v ∈ (Finset.univ.erase u).erase w,
          φ v * (Γ_pol.incidenceCol τ' e' v : ℝ) = 0 :=
        Finset.sum_eq_zero fun v hv ↦ by
          have hvw : v ≠ w := (Finset.mem_erase.mp hv).1
          have hvu : v ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
          rw [Γ_pol.incidenceCol_posLink τ' rfl v, ite_eq_right_iff.mpr fun h ↦ absurd h hvu,
            ite_eq_right_iff.mpr fun h ↦ absurd h hvw]
          simp
      rw [hrest, add_zero, Γ_pol.incidenceCol_posLink τ' rfl u,
        Γ_pol.incidenceCol_posLink τ' rfl w, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        ite_eq_right_iff.mpr fun h ↦ absurd h huw,
        ite_eq_right_iff.mpr fun h ↦ absurd h huw.symm,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      push_cast; ring
    rw [hsum]
    rcases lt_or_gt_of_ne hφ_ne with hlt | hgt
    · have hfalse : τ' e' = false := decide_eq_false (not_lt.mpr hlt.le)
      rw [hfalse, SignedBidirectedGraph.orientSign_false, Int.cast_neg, Int.cast_one]
      linarith
    · have htrue : τ' e' = true := decide_eq_true hgt
      rw [htrue, SignedBidirectedGraph.orientSign_true, Int.cast_one]
      linarith
  exact ⟨(totallyCyclicEquivPolarAcyclic hP h0 o).symm ⟨τ', hacyc⟩⟩

end PlanarOrientationDuality

end Papers.arxiv_2409_15227
