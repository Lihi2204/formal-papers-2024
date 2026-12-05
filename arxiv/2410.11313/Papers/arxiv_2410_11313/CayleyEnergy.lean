module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahdi Ebrahimi, "Non-vanishing elements and
   complex group algebras", arXiv:2410.11313 (v1), https://arxiv.org/abs/2410.11313. Original
   paper copyright (c) 2024 Mahdi Ebrahimi, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
   CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original author is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Energy
public import PaperLib.Combinatorics.SpectralGraph.CayleySpectrum
public import PaperLib.RepresentationTheory.CharacterTable.VanishingElement

import TauCeti.RepresentationTheory.LinearCharacter.Basic

/-!
# Spectra and Energy of Normal Cayley Graphs

Let $G$ be a finite group and $S \subseteq G$ an inverse-closed subset with $1 \notin S$. In the
right-multiplication convention (`SimpleGraph.rightCayley S`), two vertices $u, v \in G$ are
adjacent if and only if $v = a u$ for some $a \in S$. When $S$ is closed under conjugation in $G$,
the normal Cayley graph $\mathrm{Cay}(G, S)$ has eigenvalues expressed through the complex
irreducible characters $\chi \in \mathrm{Irr}(G)$ (`TauCeti.irreducibleCharacters ℂ G`) by
$$\eta_\chi = \frac{1}{\chi(1)} \sum_{a \in S} \chi(a).$$

This module formalizes Section 2 (`The energy of Cayley graphs`) and the adjacency matrix
non-singularity and McClelland energy bound ingredients of Section 3 of Mahdi Ebrahimi,
*Non-vanishing elements and complex group algebras* (`arXiv:2410.11313v1`), including the spectral
decomposition of normal Cayley graphs, Konstantinova--Lytkina eigenvalue integrality on rational
conjugacy classes (`CharacterTheory.IsRationalElement`), non-singularity of the adjacency matrix
for non-vanishing conjugacy classes (`CharacterTheory.IsNonVanishingElement`), and the lower bound
on $\mathcal{E}(\mathrm{Cay}(G, C))$ for rational non-vanishing elements.

## Main declarations

All declarations in this module live in `namespace Papers.arxiv_2410_11313`:

* `rightCayley_adj_iff_exists_mul_of_notMem_one`, `two_mul_card_edgeFinset_rightCayley`,
  `energy_rightCayley_le_card_mul_sqrt_card`: Cayley adjacency convention $v = a u$ ($a \in S$),
  edge count $2 |E(\mathrm{Cay}(G, S))| = |G| |S|$, and McClelland upper bound
  $\mathcal{E}(\mathrm{Cay}(G, S)) \le |G| \sqrt{|S|}$.
* `normalCayleyIrrEigenvalue`, `normalCayleyIrrEigenvalue_irreducibleCharacter`,
  `normalCayleyIrrEigenvalue_im_eq_zero`, `ofReal_re_normalCayleyIrrEigenvalue`,
  `normalCayleyIrrEigenvalue_conjClass`: normalized character sum
  $\eta_\chi = \chi(1)^{-1} \sum_{a \in S} \chi(a)$, reality for symmetric $S$, and specialization
  $\eta_\chi = |C| \chi(x) / \chi(1)$ to a single conjugacy class $C = \mathrm{cl}(x)$.
* `charpoly_adjMatrix_rightCayley_irreducible_complex`,
  `charpoly_adjMatrix_rightCayley_irreducible`, `spectrumMultiset_rightCayley_irreducible`,
  `mem_spectrumMultiset_rightCayley_iff_exists_irreducibleCharacters`,
  `eigenvalueMultiplicity_rightCayley_irreducible`,
  `eigenvalueMultiplicity_rightCayley_eq_characterDegree_sq_of_unique`: spectral decomposition of
  finite normal Cayley graphs over `TauCeti.irreducibleCharacter ℂ`.
* `exists_eigenvalueMultiplicity_rightCayley_ne_characterDegree_sq_perm_fin_four`: concrete
  witness on $G = \mathrm{Equiv.Perm}(\mathrm{Fin}\,4)$ and $S = \mathrm{cl}((0\,1)(2\,3))$ where
  distinct irreducible characters share the same eigenvalue $\eta_\chi$, so total eigenvalue
  multiplicity strictly exceeds $\chi(1)^2$.
* `energy_eq_sum_map_abs_spectrumMultiset`, `energy_rightCayley_eq_sum_irreducibleCharacter`,
  `energy_rightCayley_conjClass_eq`: graph energy as the multiset sum of $|\lambda|$, normal
  Cayley energy formula $\sum_i \chi_i(1)^2 |\eta_{\chi_i}|$, and single-class energy identity
  $|C| \sum_i \chi_i(1) |\chi_i(x)|$.
* `exists_int_normalCayleyIrrEigenvalue_conjClass_of_isRationalElement`,
  `exists_int_eq_of_mem_spectrumMultiset_rightCayley_conjClass`: Konstantinova--Lytkina
  integrality of eigenvalues of $\mathrm{Cay}(G, \mathrm{cl}(x))$ for rational $x \in G$.
* `det_adjMatrix_rightCayley_conjClass_ne_zero_of_isRealClass`,
  `det_adjMatrix_rightCayley_conjClass_ne_zero_of_isNonVanishingElement`,
  `isUnit_det_adjMatrix_rightCayley_conjClass_of_isNonVanishingElement`,
  `isUnit_adjMatrix_rightCayley_conjClass_of_isNonVanishingElement`: non-singularity of
  $A(\mathrm{Cay}(G, \mathrm{cl}(x)))$ when $x \ne 1$ is non-vanishing on a real or rational
  conjugacy class.
* `energy_rightCayley_conjClass_ge`, `energy_rightCayley_mk_ge`: lower bound
  $\mathcal{E}(\mathrm{Cay}(G, C)) \ge |C| \sum_{\chi \in \mathrm{Irr}(G)} \chi(1)$ for a
  conjugacy class $C$ containing a non-trivial rational non-vanishing element $x \in G$.

## Source correspondence

All declarations below are in `namespace Papers.arxiv_2410_11313`:

* `main.tex` (`arXiv:2410.11313v1`), Section 2 (lines 68--72) and
  Section 3 (lines 101--102, `\cite[Theorem 4.5]{Li}`):
  `rightCayley_adj_iff_exists_mul_of_notMem_one`, `two_mul_card_edgeFinset_rightCayley`,
  `energy_rightCayley_le_card_mul_sqrt_card`.
* `main.tex` (`arXiv:2410.11313v1`), Theorem 2.1 (`\label{eigen}`,
  lines 74--79): `normalCayleyIrrEigenvalue`,
  `charpoly_adjMatrix_rightCayley_irreducible_complex`,
  `charpoly_adjMatrix_rightCayley_irreducible`, `spectrumMultiset_rightCayley_irreducible`,
  `mem_spectrumMultiset_rightCayley_iff_exists_irreducibleCharacters`,
  `eigenvalueMultiplicity_rightCayley_irreducible`,
  `eigenvalueMultiplicity_rightCayley_eq_characterDegree_sq_of_unique`.
* `main.tex` (`arXiv:2410.11313v1`), Section 2 (lines 81--93,
  `\cite[Theorem 1]{ko}` and Theorem 2.2 `\label{energy}`):
  `energy_eq_sum_map_abs_spectrumMultiset`, `energy_rightCayley_eq_sum_irreducibleCharacter`,
  `energy_rightCayley_conjClass_eq`,
  `exists_int_normalCayleyIrrEigenvalue_conjClass_of_isRationalElement`,
  `exists_int_eq_of_mem_spectrumMultiset_rightCayley_conjClass`,
  `energy_rightCayley_conjClass_ge`, `energy_rightCayley_mk_ge`.
* `main.tex` (`arXiv:2410.11313v1`), Section 3 (line 101):
  `det_adjMatrix_rightCayley_conjClass_ne_zero_of_isRealClass`,
  `det_adjMatrix_rightCayley_conjClass_ne_zero_of_isNonVanishingElement`,
  `isUnit_det_adjMatrix_rightCayley_conjClass_of_isNonVanishingElement`,
  `isUnit_adjMatrix_rightCayley_conjClass_of_isNonVanishingElement`.
-/

public section

namespace Papers.arxiv_2410_11313

open SimpleGraph TauCeti CharacterTheory
open scoped Pointwise Polynomial

/-! ### 1. Cayley Graph Convention, Edge Count, and McClelland Energy Bound -/

section CayleyRegularityAndEdges

/-- When $1 \notin S$ and $S^{-1} = S$, two vertices $u, v \in G$ are adjacent in
`SimpleGraph.rightCayley S` if and only if $v = a u$ for some $a \in S$. -/
theorem rightCayley_adj_iff_exists_mul_of_notMem_one {G : Type*} [Group G] {S : Set G}
    (h1 : (1 : G) ∉ S) (hSymm : S⁻¹ = S) {u v : G} :
    (rightCayley S).Adj u v ↔ ∃ a ∈ S, v = a * u := by
  rw [rightCayley_adj_iff_mem_of_notMem_one h1 hSymm]
  refine ⟨fun h ↦ ⟨v * u⁻¹, h, (inv_mul_cancel_right v u).symm⟩, ?_⟩
  rintro ⟨a, ha, rfl⟩
  rwa [mul_inv_cancel_right]

/-- In any finite symmetric loopless Cayley graph `SimpleGraph.rightCayley S`, twice the number of
edges equals $|G| \cdot |S|$. -/
theorem two_mul_card_edgeFinset_rightCayley {G : Type*} [Group G] [Fintype G] {S : Set G}
    (h1 : (1 : G) ∉ S) (hSymm : S⁻¹ = S) [DecidableRel (rightCayley S).Adj] :
    2 * (rightCayley S).edgeFinset.card = Fintype.card G * Nat.card S := by
  classical
  have hreg := isRegularOfDegree_rightCayley S h1 hSymm
  rw [← (rightCayley S).sum_degrees_eq_twice_card_edges,
    Finset.sum_congr rfl fun v _ ↦ hreg v, Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- McClelland's upper bound specialized to a finite symmetric loopless Cayley graph:
$\mathcal{E}(\mathrm{Cay}(G, S)) \le |G| \sqrt{|S|}$. -/
theorem energy_rightCayley_le_card_mul_sqrt_card {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {S : Set G} (h1 : (1 : G) ∉ S) (hSymm : S⁻¹ = S) [DecidableRel (rightCayley S).Adj] :
    (rightCayley S).energy ≤ (Fintype.card G : ℝ) * Real.sqrt (Nat.card S : ℝ) := by
  have hedges : 2 * ((rightCayley S).edgeFinset.card : ℝ) =
      (Fintype.card G : ℝ) * (Nat.card S : ℝ) := by
    exact_mod_cast two_mul_card_edgeFinset_rightCayley h1 hSymm
  refine (rightCayley S).energy_le_sqrt_two_mul_card_edgeFinset_mul_card.trans ?_
  rw [hedges, show (Fintype.card G : ℝ) * (Nat.card S : ℝ) * (Fintype.card G : ℝ) =
      (Fintype.card G : ℝ) ^ 2 * (Nat.card S : ℝ) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]

end CayleyRegularityAndEdges

/-! ### 2. Normalized Character Sums and Spectral Decomposition of Normal Cayley Graphs -/

section NormalCayleyIrrEigenvalue

variable {G : Type*} [Group G] [Fintype G]

/-- The normalized character sum $\eta_\chi = \chi(1)^{-1} \sum_{a \in S} \chi(a) \in \mathbb{C}$
attached to a subset $S \subseteq G$ and a complex function $\chi : G \to \mathbb{C}$ on a finite
group $G$. -/
noncomputable def normalCayleyIrrEigenvalue (S : Set G) (χ : G → ℂ) : ℂ :=
  (let _ := Classical.propDecidable
   ∑ a ∈ Finset.univ.filter (· ∈ S), χ a) / χ 1

/-- Definitional formula for `Papers.arxiv_2410_11313.normalCayleyIrrEigenvalue`. -/
theorem normalCayleyIrrEigenvalue_def (S : Set G) (χ : G → ℂ) :
    normalCayleyIrrEigenvalue S χ =
      (let _ := Classical.propDecidable
       ∑ a ∈ Finset.univ.filter (· ∈ S), χ a) / χ 1 := by
  rw [normalCayleyIrrEigenvalue]

@[simp, grind =]
theorem normalCayleyIrrEigenvalue_empty (χ : G → ℂ) :
    normalCayleyIrrEigenvalue (∅ : Set G) χ = 0 := by
  simp [normalCayleyIrrEigenvalue_def]

@[simp, grind =]
theorem normalCayleyIrrEigenvalue_character {V : Type*} [AddCommGroup V] [Module ℂ V]
    (S : Set G) (ρ : _root_.Representation ℂ G V) :
    normalCayleyIrrEigenvalue S ρ.character = normalCayleyCharVal S ρ := by
  rw [normalCayleyIrrEigenvalue_def, normalCayleyCharVal_def]

/-- On an enumerated complex irreducible character `TauCeti.irreducibleCharacter ℂ i`,
`Papers.arxiv_2410_11313.normalCayleyIrrEigenvalue` agrees with
`SimpleGraph.normalCayleyCharVal` on its affording representation
`TauCeti.irreducibleRepresentation ℂ i`. -/
theorem normalCayleyIrrEigenvalue_irreducibleCharacter (S : Set G)
    (i : Fin (Nat.card (ConjClasses G))) :
    normalCayleyIrrEigenvalue S (irreducibleCharacter ℂ i) =
      normalCayleyCharVal S (irreducibleRepresentation ℂ (G := G) i) := by
  rw [← character_irreducibleRepresentation, normalCayleyIrrEigenvalue_character]

/-- When $S^{-1} = S$ and $\chi \in \mathrm{Irr}_{\mathbb{C}}(G)$, the normalized character sum
`normalCayleyIrrEigenvalue S χ` is real (its imaginary part vanishes). -/
theorem normalCayleyIrrEigenvalue_im_eq_zero {S : Set G} (hSymm : S⁻¹ = S) {χ : G → ℂ}
    (hχ : χ ∈ irreducibleCharacters ℂ G) :
    (normalCayleyIrrEigenvalue S χ).im = 0 := by
  obtain ⟨n, ρ, _, rfl⟩ := mem_irreducibleCharacters_iff.mp hχ
  rw [normalCayleyIrrEigenvalue_character]
  exact normalCayleyCharVal_im_eq_zero hSymm ρ

/-- When $S^{-1} = S$ and $\chi \in \mathrm{Irr}_{\mathbb{C}}(G)$, coercing the real part of
`normalCayleyIrrEigenvalue S χ` back to $\mathbb{C}$ recovers `normalCayleyIrrEigenvalue S χ`. -/
@[simp]
theorem ofReal_re_normalCayleyIrrEigenvalue {S : Set G} (hSymm : S⁻¹ = S) {χ : G → ℂ}
    (hχ : χ ∈ irreducibleCharacters ℂ G) :
    ((normalCayleyIrrEigenvalue S χ).re : ℂ) = normalCayleyIrrEigenvalue S χ :=
  Complex.conj_eq_iff_re.mp
    (Complex.conj_eq_iff_im.mpr (normalCayleyIrrEigenvalue_im_eq_zero hSymm hχ))

/-- On the conjugacy class $C = \mathrm{cl}(x)$ of $x \in G$, any class function
$\chi \in \mathrm{ClassFunction}\,\mathbb{C}\,G$ satisfies
$\eta_\chi = |C| \cdot \chi(x) / \chi(1)$. -/
theorem normalCayleyIrrEigenvalue_conjClass_of_mem_classFunction {χ : G → ℂ}
    (hχ : χ ∈ ClassFunction ℂ G) (x : G) :
    normalCayleyIrrEigenvalue (ConjClasses.mk x).carrier χ =
      (Nat.card (ConjClasses.mk x).carrier : ℂ) * χ x / χ 1 := by
  classical
  rw [normalCayleyIrrEigenvalue_def]
  have hconst : ∀ a ∈ Finset.univ.filter (· ∈ (ConjClasses.mk x).carrier), χ a = χ x := by
    intro a ha
    have hmk : ConjClasses.mk a = ConjClasses.mk x :=
      ConjClasses.mem_carrier_iff_mk_eq.mp (Finset.mem_filter.mp ha).2
    exact ClassFunction.eq_of_isConj ⟨χ, hχ⟩ (ConjClasses.mk_eq_mk_iff_isConj.mp hmk)
  have hcard : (Finset.univ.filter (· ∈ (ConjClasses.mk x).carrier)).card =
      Nat.card (ConjClasses.mk x).carrier := by
    rw [Nat.card_eq_fintype_card,
      Fintype.card_of_subtype (Finset.univ.filter (· ∈ (ConjClasses.mk x).carrier))
        fun _ ↦ by simp]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, hcard, nsmul_eq_mul]

/-- On the conjugacy class $C = \mathrm{cl}(x)$ of $x \in G$, the $i$-th complex irreducible
character satisfies $\eta_{\chi_i} = |C| \cdot \chi_i(x) / d_i$. -/
theorem normalCayleyIrrEigenvalue_conjClass (x : G) (i : Fin (Nat.card (ConjClasses G))) :
    normalCayleyIrrEigenvalue (ConjClasses.mk x).carrier (irreducibleCharacter ℂ i) =
      (Nat.card (ConjClasses.mk x).carrier : ℂ) * irreducibleCharacter ℂ i x /
        (characterDegree ℂ (G := G) i : ℂ) := by
  have hcf : irreducibleCharacter ℂ (G := G) i ∈ ClassFunction ℂ G := by
    have heq : irreducibleCharacter ℂ (G := G) i =
        (ClassFunction.ofCharacter (irreducibleRepresentation ℂ (G := G) i)).1 := by
      ext g
      simp
    rw [heq]
    exact (ClassFunction.ofCharacter (irreducibleRepresentation ℂ (G := G) i)).2
  rw [normalCayleyIrrEigenvalue_conjClass_of_mem_classFunction hcf x, irreducibleCharacter_one]

end NormalCayleyIrrEigenvalue

section NormalCayleySpectrum

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- Complex adjacency characteristic polynomial of a finite normal Cayley graph
`SimpleGraph.rightCayley S`, factored over the enumerated complex irreducible characters of $G$:
$$\chi_{A(\mathrm{Cay}(G, S))}(X) =
\prod_{i} \bigl(X - \eta_{\chi_i}\bigr)^{\chi_i(1)^2}.$$ -/
theorem charpoly_adjMatrix_rightCayley_irreducible_complex
    {S : Set G} (h1 : (1 : G) ∉ S) (hSymm : S⁻¹ = S)
    (hConj : ∀ s ∈ S, ∀ t : G, t * s * t⁻¹ ∈ S) [DecidableRel (rightCayley S).Adj] :
    ((rightCayley S).adjMatrix ℂ).charpoly =
      ∏ i : Fin (Nat.card (ConjClasses G)),
        (Polynomial.X - Polynomial.C (normalCayleyIrrEigenvalue S (irreducibleCharacter ℂ i))) ^
          (characterDegree ℂ (G := G) i ^ 2) := by
  rw [charpoly_adjMatrix_rightCayley_complex h1 hSymm hConj
    (irreducibleRepresentation ℂ (G := G)) (pairwise_isEmpty_equiv_irreducibleRepresentation ℂ)
    (Nat.card_fin _)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [normalCayleyIrrEigenvalue_irreducibleCharacter, Module.finrank_fin_fun]

/-- Real adjacency characteristic polynomial of a finite normal Cayley graph
`SimpleGraph.rightCayley S`, factored over the enumerated complex irreducible characters of $G$. -/
theorem charpoly_adjMatrix_rightCayley_irreducible
    {S : Set G} (h1 : (1 : G) ∉ S) (hSymm : S⁻¹ = S)
    (hConj : ∀ s ∈ S, ∀ t : G, t * s * t⁻¹ ∈ S) [DecidableRel (rightCayley S).Adj] :
    ((rightCayley S).adjMatrix ℝ).charpoly =
      ∏ i : Fin (Nat.card (ConjClasses G)),
        (Polynomial.X -
            Polynomial.C (normalCayleyIrrEigenvalue S (irreducibleCharacter ℂ i)).re) ^
          (characterDegree ℂ (G := G) i ^ 2) := by
  rw [charpoly_adjMatrix_rightCayley h1 hSymm hConj
    (irreducibleRepresentation ℂ (G := G)) (pairwise_isEmpty_equiv_irreducibleRepresentation ℂ)
    (Nat.card_fin _)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [normalCayleyIrrEigenvalue_irreducibleCharacter, Module.finrank_fin_fun]

/-- Real adjacency spectrum multiset of a finite normal Cayley graph `SimpleGraph.rightCayley S`
decomposed over the enumerated complex irreducible characters of $G$, with each character
$\chi_i$ contributing $\chi_i(1)^2$ copies of $\mathrm{Re}\,\eta_{\chi_i}$. -/
theorem spectrumMultiset_rightCayley_irreducible
    {S : Set G} (h1 : (1 : G) ∉ S) (hSymm : S⁻¹ = S)
    (hConj : ∀ s ∈ S, ∀ t : G, t * s * t⁻¹ ∈ S) [DecidableRel (rightCayley S).Adj] :
    (rightCayley S).spectrumMultiset =
      ∑ i : Fin (Nat.card (ConjClasses G)),
        (characterDegree ℂ (G := G) i ^ 2) •
          {(normalCayleyIrrEigenvalue S (irreducibleCharacter ℂ i)).re} := by
  rw [spectrumMultiset_rightCayley h1 hSymm hConj
    (irreducibleRepresentation ℂ (G := G)) (pairwise_isEmpty_equiv_irreducibleRepresentation ℂ)
    (Nat.card_fin _)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [normalCayleyIrrEigenvalue_irreducibleCharacter, Module.finrank_fin_fun]

/-- A real number $\theta$ is an adjacency eigenvalue of a finite normal Cayley graph
`SimpleGraph.rightCayley S` if and only if $\theta = \mathrm{Re}\,\eta_\chi$ for some complex
irreducible character $\chi \in \mathrm{Irr}_{\mathbb{C}}(G)$. -/
theorem mem_spectrumMultiset_rightCayley_iff_exists_irreducibleCharacters
    {S : Set G} (h1 : (1 : G) ∉ S) (hSymm : S⁻¹ = S)
    (hConj : ∀ s ∈ S, ∀ t : G, t * s * t⁻¹ ∈ S) [DecidableRel (rightCayley S).Adj] (θ : ℝ) :
    θ ∈ (rightCayley S).spectrumMultiset ↔
      ∃ χ ∈ irreducibleCharacters ℂ G, (normalCayleyIrrEigenvalue S χ).re = θ := by
  rw [mem_spectrumMultiset_rightCayley_iff h1 hSymm hConj
    (irreducibleRepresentation ℂ (G := G)) (pairwise_isEmpty_equiv_irreducibleRepresentation ℂ)
    (Nat.card_fin _) θ]
  refine ⟨fun ⟨i, hi⟩ ↦ ⟨irreducibleCharacter ℂ i, irreducibleCharacter_mem ℂ i, ?_⟩, ?_⟩
  · rwa [normalCayleyIrrEigenvalue_irreducibleCharacter]
  · rintro ⟨χ, hχ, hθ⟩
    obtain ⟨i, rfl⟩ := exists_irreducibleCharacter_eq ℂ hχ
    exact ⟨i, by rwa [← normalCayleyIrrEigenvalue_irreducibleCharacter]⟩

/-- Total algebraic multiplicity of $\theta \in \mathbb{R}$ as an adjacency eigenvalue of a finite
normal Cayley graph `SimpleGraph.rightCayley S`, given by summing $\chi_i(1)^2$ over all enumerated
irreducible characters $\chi_i$ with $\mathrm{Re}\,\eta_{\chi_i} = \theta$. -/
theorem eigenvalueMultiplicity_rightCayley_irreducible
    {S : Set G} (h1 : (1 : G) ∉ S) (hSymm : S⁻¹ = S)
    (hConj : ∀ s ∈ S, ∀ t : G, t * s * t⁻¹ ∈ S) [DecidableRel (rightCayley S).Adj] (θ : ℝ) :
    (rightCayley S).eigenvalueMultiplicity θ =
      (let _ := Classical.propDecidable
       ∑ i : Fin (Nat.card (ConjClasses G)),
         if (normalCayleyIrrEigenvalue S (irreducibleCharacter ℂ i)).re = θ then
           characterDegree ℂ (G := G) i ^ 2
         else 0) := by
  classical
  rw [eigenvalueMultiplicity_rightCayley h1 hSymm hConj
    (irreducibleRepresentation ℂ (G := G)) (pairwise_isEmpty_equiv_irreducibleRepresentation ℂ)
    (Nat.card_fin _) θ]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [normalCayleyIrrEigenvalue_irreducibleCharacter, Module.finrank_fin_fun]

/-- When no other enumerated irreducible character shares the eigenvalue
$\mathrm{Re}\,\eta_{\chi_i}$, the total multiplicity of $\mathrm{Re}\,\eta_{\chi_i}$ in
`SimpleGraph.rightCayley S` equals $\chi_i(1)^2$. -/
theorem eigenvalueMultiplicity_rightCayley_eq_characterDegree_sq_of_unique
    {S : Set G} (h1 : (1 : G) ∉ S) (hSymm : S⁻¹ = S)
    (hConj : ∀ s ∈ S, ∀ t : G, t * s * t⁻¹ ∈ S) [DecidableRel (rightCayley S).Adj]
    {i : Fin (Nat.card (ConjClasses G))}
    (huniq : ∀ j : Fin (Nat.card (ConjClasses G)),
      (normalCayleyIrrEigenvalue S (irreducibleCharacter ℂ j)).re =
        (normalCayleyIrrEigenvalue S (irreducibleCharacter ℂ i)).re → j = i) :
    (rightCayley S).eigenvalueMultiplicity
      (normalCayleyIrrEigenvalue S (irreducibleCharacter ℂ i)).re =
      characterDegree ℂ (G := G) i ^ 2 := by
  classical
  rw [eigenvalueMultiplicity_rightCayley_irreducible h1 hSymm hConj,
    Finset.sum_eq_single i
      (fun j _ hji ↦ ite_eq_right fun heq ↦ hji (huniq j heq))
      (fun hi ↦ absurd (Finset.mem_univ i) hi),
    ite_eq_left rfl]

end NormalCayleySpectrum

/-! ### 3. Conjugacy-Class Connection Sets and Multiplicity-Collision Counterexample on $S_4$ -/

section ConjClassHelpers

variable {G : Type*} [Group G]

private lemma one_notMem_carrier_of_ne_one {C : ConjClasses G} {x : G}
    (hxC : x ∈ C.carrier) (hx1 : x ≠ 1) : (1 : G) ∉ C.carrier := by
  intro h1
  have hmk : ConjClasses.mk (1 : G) = ConjClasses.mk x :=
    (ConjClasses.mem_carrier_iff_mk_eq.mp h1).trans
      (ConjClasses.mem_carrier_iff_mk_eq.mp hxC).symm
  have hc : IsConj x 1 := ConjClasses.mk_eq_mk_iff_isConj.mp hmk.symm
  exact hx1 (isConj_one_left.mp hc)

private lemma one_notMem_carrier_mk_of_ne_one {x : G} (hx1 : x ≠ 1) :
    (1 : G) ∉ (ConjClasses.mk x).carrier :=
  one_notMem_carrier_of_ne_one ConjClasses.mem_carrier_mk hx1

private lemma inv_carrier_eq_of_isRealClass {C : ConjClasses G} (hReal : IsRealClass C) :
    (C.carrier)⁻¹ = C.carrier := by
  have hinv : C⁻¹ = C := isRealClass_iff_inv_eq.mp hReal
  ext g
  rw [Set.mem_inv, ← ConjClasses.mem_carrier_inv_iff, hinv]

private lemma conj_mem_carrier (C : ConjClasses G) :
    ∀ s ∈ C.carrier, ∀ t : G, t * s * t⁻¹ ∈ C.carrier := by
  intro s hs t
  rw [ConjClasses.mem_carrier_iff_mk_eq] at hs ⊢
  exact (ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨t, rfl⟩).symm).trans hs

end ConjClassHelpers

section MultiplicityCollisionWitness

/-- On $G = \mathrm{Equiv.Perm}(\mathrm{Fin}\,4)$, the double transposition
$x = (0\,1)(2\,3)$ is a non-trivial rational non-vanishing element whose conjugacy class
$S = \mathrm{cl}(x)$ satisfies $1 \notin S$, $S^{-1} = S$, and conjugation invariance, yet some
irreducible character $\chi_i$ of $G$ has total eigenvalue multiplicity
$\mathrm{mult}(\mathrm{Re}\,\eta_{\chi_i}) \ne \chi_i(1)^2$ in $\mathrm{Cay}(G, S)$ because both
the trivial and sign characters evaluate to $1$ on the even permutation $x$. -/
theorem exists_eigenvalueMultiplicity_rightCayley_ne_characterDegree_sq_perm_fin_four :
    let x : Equiv.Perm (Fin 4) := c[0, 1] * c[2, 3]
    let S : Set (Equiv.Perm (Fin 4)) := (ConjClasses.mk x).carrier
    x ≠ 1 ∧
      IsRationalElement x ∧
      IsNonVanishingElement ℂ x ∧
      (1 : Equiv.Perm (Fin 4)) ∉ S ∧
      S⁻¹ = S ∧
      (∀ s ∈ S, ∀ t : Equiv.Perm (Fin 4), t * s * t⁻¹ ∈ S) ∧
      ∀ [DecidableRel (rightCayley S).Adj],
        ∃ i : Fin (Nat.card (ConjClasses (Equiv.Perm (Fin 4)))),
          (rightCayley S).eigenvalueMultiplicity
            (normalCayleyIrrEigenvalue S (irreducibleCharacter ℂ i)).re ≠
            characterDegree ℂ (G := Equiv.Perm (Fin 4)) i ^ 2 := by
  intro x S
  have hx1 : x ≠ 1 := by decide
  have hx_rat : IsRationalElement x := isRationalElement_doubleTransposition_perm_fin_four
  have hx_nv : IsNonVanishingElement ℂ x :=
    isNonVanishingElement_doubleTransposition_perm_fin_four
  have h1 : (1 : Equiv.Perm (Fin 4)) ∉ S := one_notMem_carrier_mk_of_ne_one hx1
  have hSymm : S⁻¹ = S := inv_carrier_eq_of_isRealClass hx_rat.isRealClass_mk
  have hConj : ∀ s ∈ S, ∀ t : Equiv.Perm (Fin 4), t * s * t⁻¹ ∈ S :=
    conj_mem_carrier (ConjClasses.mk x)
  obtain ⟨i₀, hi₀⟩ := exists_irreducibleCharacter_eq_one ℂ (Equiv.Perm (Fin 4))
  let ρ₁ := _root_.Representation.ofLinearCharacter (signLinearCharacter ℂ (Fin 4))
  obtain ⟨i₁, hi₁⟩ := exists_irreducibleCharacter_eq ℂ (character_mem_irreducibleCharacters ρ₁)
  have hi₀_deg : characterDegree ℂ (G := Equiv.Perm (Fin 4)) i₀ = 1 := by
    have h := congrFun hi₀ 1
    rw [irreducibleCharacter_one] at h
    exact_mod_cast h
  have hi₁_deg : characterDegree ℂ (G := Equiv.Perm (Fin 4)) i₁ = 1 := by
    have h := congrFun hi₁ 1
    rw [irreducibleCharacter_one, _root_.Representation.char_ofLinearCharacter, map_one,
      Units.val_one] at h
    exact_mod_cast h
  have hi₀₁_ne : i₀ ≠ i₁ := by
    intro heq
    have h0 := congrFun hi₀ (Equiv.swap (0 : Fin 4) 1)
    have h1' := congrFun hi₁ (Equiv.swap (0 : Fin 4) 1)
    rw [heq, h1', _root_.Representation.char_ofLinearCharacter,
      signLinearCharacter_swap (by decide), Units.val_neg, Units.val_one] at h0
    norm_num at h0
  have hx_sign : irreducibleCharacter ℂ i₁ x = 1 := by
    have h := congrFun hi₁ x
    have hsign : (Equiv.Perm.sign x : ℤ) = 1 := by decide
    rw [h, _root_.Representation.char_ofLinearCharacter, coe_signLinearCharacter_apply, hsign,
      Int.cast_one]
  have heig_eq :
      normalCayleyIrrEigenvalue S (irreducibleCharacter ℂ i₁) =
        normalCayleyIrrEigenvalue S (irreducibleCharacter ℂ i₀) := by
    rw [normalCayleyIrrEigenvalue_conjClass, normalCayleyIrrEigenvalue_conjClass, hi₀_deg, hi₁_deg,
      hx_sign, congrFun hi₀ x]
  refine ⟨hx1, hx_rat, hx_nv, h1, hSymm, hConj, ⟨i₀, ?_⟩⟩
  have hmult : 2 ≤ (rightCayley S).eigenvalueMultiplicity
      (normalCayleyIrrEigenvalue S (irreducibleCharacter ℂ i₀)).re := by
    rw [eigenvalueMultiplicity_rightCayley_irreducible h1 hSymm hConj]
    let _ := Classical.propDecidable
    have hsub : ({i₀, i₁} : Finset (Fin (Nat.card (ConjClasses (Equiv.Perm (Fin 4)))))) ⊆
        Finset.univ := Finset.subset_univ _
    refine le_trans ?_ (Finset.sum_le_sum_of_subset hsub)
    rw [Finset.sum_pair hi₀₁_ne, ite_eq_left rfl, ite_eq_left (congrArg Complex.re heig_eq),
      hi₀_deg, hi₁_deg]
    norm_num
  rw [hi₀_deg, one_pow]
  exact (Nat.lt_of_lt_of_le (by decide : 1 < 2) hmult).ne'

end MultiplicityCollisionWitness

/-! ### 4. Normal Cayley Energy, Konstantinova--Lytkina Integrality, Non-Singularity, and
  Lower Bound -/

section NormalCayleyEnergy

/-- The energy of any finite simple graph $\Gamma$ equals the sum of $|\lambda|$ over its real
adjacency spectrum multiset `Γ.spectrumMultiset`. -/
theorem energy_eq_sum_map_abs_spectrumMultiset {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SimpleGraph V) [DecidableRel Γ.Adj] :
    Γ.energy = (Γ.spectrumMultiset.map abs).sum := by
  rw [energy_def, spectrumMultiset_eq_map_adjEigenvalues, Multiset.map_map]
  rfl

section FixedGroup

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- The energy of a finite normal Cayley graph `SimpleGraph.rightCayley S` is given by
$$\mathcal{E}(\mathrm{Cay}(G, S)) =
\sum_{i} \chi_i(1)^2 \cdot \|\eta_{\chi_i}\|$$
summed over the enumerated complex irreducible characters of $G$. -/
theorem energy_rightCayley_eq_sum_irreducibleCharacter
    {S : Set G} (h1 : (1 : G) ∉ S) (hSymm : S⁻¹ = S)
    (hConj : ∀ s ∈ S, ∀ t : G, t * s * t⁻¹ ∈ S) [DecidableRel (rightCayley S).Adj] :
    (rightCayley S).energy =
      ∑ i : Fin (Nat.card (ConjClasses G)),
        (characterDegree ℂ (G := G) i ^ 2 : ℝ) *
          ‖normalCayleyIrrEigenvalue S (irreducibleCharacter ℂ i)‖ := by
  have hmap : ∀ (t : Finset (Fin (Nat.card (ConjClasses G))))
      (g : Fin (Nat.card (ConjClasses G)) → Multiset ℝ),
      (∑ i ∈ t, g i).map abs = ∑ i ∈ t, (g i).map abs := fun t g ↦ by
    induction t using Finset.cons_induction <;> simp [*]
  rw [energy_eq_sum_map_abs_spectrumMultiset,
    spectrumMultiset_rightCayley_irreducible h1 hSymm hConj, hmap, Multiset.sum_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Multiset.map_nsmul, Multiset.map_singleton, Multiset.sum_nsmul, Multiset.sum_singleton,
    nsmul_eq_mul, Nat.cast_pow]
  congr 1
  have hz := ofReal_re_normalCayleyIrrEigenvalue hSymm (irreducibleCharacter_mem ℂ i)
  conv_rhs => rw [← hz, Complex.norm_real, Real.norm_eq_abs]

/-- For a non-trivial element $x \in G$ whose conjugacy class $C = \mathrm{cl}(x)$ is inverse-closed
($C^{-1} = C$), the energy of $\mathrm{Cay}(G, C)$ equals
$$|C| \sum_{i} \chi_i(1) \cdot \|\chi_i(x)\|.$$ -/
theorem energy_rightCayley_conjClass_eq {x : G} (hx1 : x ≠ 1)
    (hSymm : (ConjClasses.mk x).carrier⁻¹ = (ConjClasses.mk x).carrier)
    [DecidableRel (rightCayley (ConjClasses.mk x).carrier).Adj] :
    (rightCayley (ConjClasses.mk x).carrier).energy =
      (Nat.card (ConjClasses.mk x).carrier : ℝ) *
        ∑ i : Fin (Nat.card (ConjClasses G)),
          (characterDegree ℂ (G := G) i : ℝ) * ‖irreducibleCharacter ℂ i x‖ := by
  rw [energy_rightCayley_eq_sum_irreducibleCharacter (one_notMem_carrier_mk_of_ne_one hx1) hSymm
    (conj_mem_carrier (ConjClasses.mk x)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hd_ne : (characterDegree ℂ (G := G) i : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (characterDegree_pos ℂ i).ne'
  rw [normalCayleyIrrEigenvalue_conjClass, norm_div, norm_mul, Complex.norm_natCast,
    Complex.norm_natCast]
  field_simp [hd_ne]

end FixedGroup

/-- **Konstantinova--Lytkina eigenvalue integrality on a rational conjugacy class**: if $x \in G$ is
a rational element of a finite group $G$, then for every enumerated complex irreducible character
$\chi_i$, the normalized class eigenvalue $\eta_{\chi_i}$ on $\mathrm{cl}(x)$ is a rational integer
in $\mathbb{Z} \subseteq \mathbb{C}$. -/
theorem exists_int_normalCayleyIrrEigenvalue_conjClass_of_isRationalElement
    {G : Type*} [Group G] [Fintype G] {x : G} (hx : IsRationalElement x)
    (i : Fin (Nat.card (ConjClasses G))) :
    ∃ m : ℤ,
      normalCayleyIrrEigenvalue (ConjClasses.mk x).carrier (irreducibleCharacter ℂ i) =
        (m : ℂ) := by
  classical
  set η : ℂ := normalCayleyIrrEigenvalue (ConjClasses.mk x).carrier (irreducibleCharacter ℂ i)
  have hdeg_ne : (irreducibleRepresentation ℂ (G := G) i).character 1 ≠ 0 := by
    rw [character_irreducibleRepresentation, irreducibleCharacter_one]
    exact Nat.cast_ne_zero.mpr (characterDegree_pos ℂ i).ne'
  have hη_central :
      η = TauCeti.Representation.centralCharacter (irreducibleRepresentation ℂ (G := G) i)
        (classSumCenter (ConjClasses.mk x)) := by
    rw [TauCeti.Representation.centralCharacter_classSumCenter
      (irreducibleRepresentation ℂ (G := G) i) rfl hdeg_ne,
      character_irreducibleRepresentation, irreducibleCharacter_one,
      ← normalCayleyIrrEigenvalue_conjClass]
  have hint : IsIntegral ℤ η := by
    rw [hη_central]
    exact TauCeti.Representation.isIntegral_centralCharacter_classSumCenter
      (irreducibleRepresentation ℂ (G := G) i) (ConjClasses.mk x)
  obtain ⟨z, hz⟩ := hx.exists_int_irreducibleCharacter_eq i
  let q : ℚ := (Nat.card (ConjClasses.mk x).carrier : ℚ) * (z : ℚ) /
    (characterDegree ℂ (G := G) i : ℚ)
  have hq_coe : algebraMap ℚ ℂ q = η := by
    change (q : ℂ) = η
    rw [show η = (Nat.card (ConjClasses.mk x).carrier : ℂ) * irreducibleCharacter ℂ i x /
        (characterDegree ℂ (G := G) i : ℂ) from normalCayleyIrrEigenvalue_conjClass x i, hz]
    push_cast [q]
    rfl
  rw [← hq_coe] at hint
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    (hint.tower_bot (algebraMap ℚ ℂ).injective)
  exact ⟨m, by rw [← hq_coe, ← hm]; simp⟩

section NonSingularityAndMainBound

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- Every adjacency eigenvalue in the real spectrum of $\mathrm{Cay}(G, \mathrm{cl}(x))$ for a
non-trivial rational element $x \in G$ is an integer. -/
theorem exists_int_eq_of_mem_spectrumMultiset_rightCayley_conjClass
    {x : G} (hx1 : x ≠ 1) (hx_rat : IsRationalElement x)
    [DecidableRel (rightCayley (ConjClasses.mk x).carrier).Adj] {θ : ℝ}
    (hθ : θ ∈ (rightCayley (ConjClasses.mk x).carrier).spectrumMultiset) :
    ∃ m : ℤ, θ = (m : ℝ) := by
  have hSymm := inv_carrier_eq_of_isRealClass hx_rat.isRealClass_mk
  rw [mem_spectrumMultiset_rightCayley_iff_exists_irreducibleCharacters
    (one_notMem_carrier_mk_of_ne_one hx1) hSymm (conj_mem_carrier (ConjClasses.mk x))] at hθ
  obtain ⟨χ, hχ, rfl⟩ := hθ
  obtain ⟨i, rfl⟩ := exists_irreducibleCharacter_eq ℂ hχ
  obtain ⟨m, hm⟩ := exists_int_normalCayleyIrrEigenvalue_conjClass_of_isRationalElement hx_rat i
  exact ⟨m, by rw [hm, Complex.intCast_re]⟩

/-- If $x \in G$ is a non-trivial non-vanishing element whose conjugacy class $\mathrm{cl}(x)$ is a
real class, then the real adjacency matrix of $\mathrm{Cay}(G, \mathrm{cl}(x))$ has nonzero
determinant. -/
theorem det_adjMatrix_rightCayley_conjClass_ne_zero_of_isRealClass
    {x : G} (hx1 : x ≠ 1) (hReal : IsRealClass (ConjClasses.mk x))
    (hx_nv : IsNonVanishingElement ℂ x)
    [DecidableRel (rightCayley (ConjClasses.mk x).carrier).Adj] :
    ((rightCayley (ConjClasses.mk x).carrier).adjMatrix ℝ).det ≠ 0 := by
  have hSymm := inv_carrier_eq_of_isRealClass hReal
  rw [det_adjMatrix_real_eq_prod_adjEigenvalues]
  refine Finset.prod_ne_zero_iff.mpr fun k _ hk0 ↦ ?_
  have hmem0 : (0 : ℝ) ∈ (rightCayley (ConjClasses.mk x).carrier).spectrumMultiset := by
    rw [spectrumMultiset_eq_map_adjEigenvalues]
    exact hk0 ▸ Multiset.mem_map_of_mem _ (Finset.mem_univ k)
  rw [mem_spectrumMultiset_rightCayley_iff_exists_irreducibleCharacters
    (one_notMem_carrier_mk_of_ne_one hx1) hSymm (conj_mem_carrier (ConjClasses.mk x))] at hmem0
  obtain ⟨χ, hχ, hre0⟩ := hmem0
  obtain ⟨i, rfl⟩ := exists_irreducibleCharacter_eq ℂ hχ
  have hη0 : normalCayleyIrrEigenvalue (ConjClasses.mk x).carrier (irreducibleCharacter ℂ i) =
      0 := by
    rw [← ofReal_re_normalCayleyIrrEigenvalue hSymm (irreducibleCharacter_mem ℂ i), hre0,
      Complex.ofReal_zero]
  rw [normalCayleyIrrEigenvalue_conjClass] at hη0
  have hC_ne : (Nat.card (ConjClasses.mk x).carrier : ℂ) ≠ 0 :=
    ConjClasses.card_carrier_cast_ne_zero _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hχ_ne : irreducibleCharacter ℂ i x ≠ 0 :=
    isNonVanishingElement_complex_iff_forall_irreducibleCharacter.mp hx_nv i
  have hd_ne : (characterDegree ℂ (G := G) i : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (characterDegree_pos ℂ i).ne'
  exact div_ne_zero (mul_ne_zero hC_ne hχ_ne) hd_ne hη0

/-- If $x \in G$ is a non-trivial rational non-vanishing element, then the real adjacency matrix of
$\mathrm{Cay}(G, \mathrm{cl}(x))$ has nonzero determinant. -/
theorem det_adjMatrix_rightCayley_conjClass_ne_zero_of_isNonVanishingElement
    {x : G} (hx1 : x ≠ 1) (hx_rat : IsRationalElement x) (hx_nv : IsNonVanishingElement ℂ x)
    [DecidableRel (rightCayley (ConjClasses.mk x).carrier).Adj] :
    ((rightCayley (ConjClasses.mk x).carrier).adjMatrix ℝ).det ≠ 0 :=
  det_adjMatrix_rightCayley_conjClass_ne_zero_of_isRealClass hx1 hx_rat.isRealClass_mk hx_nv

/-- If $x \in G$ is a non-trivial rational non-vanishing element, then the determinant of the real
adjacency matrix of $\mathrm{Cay}(G, \mathrm{cl}(x))$ is a unit in $\mathbb{R}$. -/
theorem isUnit_det_adjMatrix_rightCayley_conjClass_of_isNonVanishingElement
    {x : G} (hx1 : x ≠ 1) (hx_rat : IsRationalElement x) (hx_nv : IsNonVanishingElement ℂ x)
    [DecidableRel (rightCayley (ConjClasses.mk x).carrier).Adj] :
    IsUnit ((rightCayley (ConjClasses.mk x).carrier).adjMatrix ℝ).det :=
  (det_adjMatrix_rightCayley_conjClass_ne_zero_of_isNonVanishingElement hx1 hx_rat hx_nv).isUnit

/-- If $x \in G$ is a non-trivial rational non-vanishing element, then the real adjacency matrix of
$\mathrm{Cay}(G, \mathrm{cl}(x))$ is non-singular (invertible over $\mathbb{R}$). -/
theorem isUnit_adjMatrix_rightCayley_conjClass_of_isNonVanishingElement
    {x : G} (hx1 : x ≠ 1) (hx_rat : IsRationalElement x) (hx_nv : IsNonVanishingElement ℂ x)
    [DecidableRel (rightCayley (ConjClasses.mk x).carrier).Adj] :
    IsUnit ((rightCayley (ConjClasses.mk x).carrier).adjMatrix ℝ) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_det_adjMatrix_rightCayley_conjClass_of_isNonVanishingElement hx1 hx_rat hx_nv)

/-- For any non-trivial rational non-vanishing element $x$ of a finite group $G$, the energy of the
normal Cayley graph on its conjugacy class $\mathrm{cl}(x)$ satisfies
$$\mathcal{E}(\mathrm{Cay}(G, \mathrm{cl}(x))) \ge
|\mathrm{cl}(x)| \sum_{i} \chi_i(1).$$ -/
theorem energy_rightCayley_mk_ge {x : G} (hx1 : x ≠ 1) (hx_rat : IsRationalElement x)
    (hx_nv : IsNonVanishingElement ℂ x)
    [DecidableRel (rightCayley (ConjClasses.mk x).carrier).Adj] :
    (Nat.card (ConjClasses.mk x).carrier : ℝ) *
        ∑ i : Fin (Nat.card (ConjClasses G)), (characterDegree ℂ (G := G) i : ℝ) ≤
      (rightCayley (ConjClasses.mk x).carrier).energy := by
  rw [energy_rightCayley_conjClass_eq hx1 (inv_carrier_eq_of_isRealClass hx_rat.isRealClass_mk)]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (Nat.cast_nonneg _)
  simpa only [mul_one] using
    mul_le_mul_of_nonneg_left (hx_rat.one_le_norm_irreducibleCharacter hx_nv i) (Nat.cast_nonneg _)

/-- For any conjugacy class $C$ of a finite group $G$ containing a non-trivial rational
non-vanishing element $x \in G$, the energy of $\mathrm{Cay}(G, C)$ satisfies
$$\mathcal{E}(\mathrm{Cay}(G, C)) \ge |C| \sum_{i} \chi_i(1).$$ -/
theorem energy_rightCayley_conjClass_ge {C : ConjClasses G} {x : G} (hxC : x ∈ C.carrier)
    (hx1 : x ≠ 1) (hx_rat : IsRationalElement x) (hx_nv : IsNonVanishingElement ℂ x)
    [DecidableRel (rightCayley C.carrier).Adj] :
    (Nat.card C.carrier : ℝ) *
        ∑ i : Fin (Nat.card (ConjClasses G)), (characterDegree ℂ (G := G) i : ℝ) ≤
      (rightCayley C.carrier).energy := by
  have hmk : ConjClasses.mk x = C := ConjClasses.mem_carrier_iff_mk_eq.mp hxC
  subst hmk
  exact energy_rightCayley_mk_ge hx1 hx_rat hx_nv

end NonSingularityAndMainBound

end NormalCayleyEnergy

end Papers.arxiv_2410_11313
