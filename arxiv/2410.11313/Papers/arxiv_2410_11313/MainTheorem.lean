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

public import PaperLib.RepresentationTheory.CharacterTable.VanishingElement

import PaperLib.RepresentationTheory.CharacterTable.LinearDegree
import Papers.arxiv_2410_11313.CayleyEnergy
import TauCeti.RepresentationTheory.CharacterTable.IrreducibleClassification
import TauCeti.RepresentationTheory.Symmetric.Specht.MurnaghanNakayama
import TauCeti.RepresentationTheory.Symmetric.Specht.SignTranspose
import TauCeti.RepresentationTheory.Symmetric.Specht.SmallDegrees

/-!
# Group Weight, Group-Algebra Invariance, and Centralizer Bounds

For a finite group $G$ with complex irreducible characters $\mathrm{Irr}(G)$, the **weight** of $G$
(`Papers.arxiv_2410_11313.groupWeight`) is the rational invariant
$$\omega(G) := \frac{\bigl(\sum_{\chi \in \mathrm{Irr}(G)} \chi(1)\bigr)^2}{|G|}.$$
Because the Wedderburn decomposition $\mathbb{C}[G] \cong \bigoplus_{i=1}^k M_{n_i}(\mathbb{C})$
recovers the irreducible character degrees $n_i = \chi_i(1)$ with multiplicity, $\omega(G)$ depends
only on the $\mathbb{C}$-algebra isomorphism class of $\mathbb{C}[G]$.

This module formalizes Section 1 and Section 3 (including the main centralizer lower bound
$|C_G(x)| \ge \omega(G)$ for rational non-vanishing elements $x \in G$, using
`CharacterTheory.IsRationalElement` and `CharacterTheory.IsNonVanishingElement`, its contrapositive
vanishing criterion via `CharacterTheory.IsVanishingElement`, and concrete non-central rational
non-vanishing witnesses on $S_4$ and $\mathrm{Sym}(7)$) of Mahdi Ebrahimi,
*Non-vanishing elements and complex group algebras* (`arXiv:2410.11313v1`).

## Main declarations

All declarations in this module live in `namespace Papers.arxiv_2410_11313`:

* `groupWeight`, `groupWeight_def`, `groupWeight_eq_div`, `cast_groupWeight_real`,
  `groupWeight_pos`, `groupWeight_le_card`, `groupWeight_eq_card_iff_isMulCommutative`: definition
  of $\omega(G)$, positivity, sharp upper bound $\omega(G) \le |G|$, and equality characterization
  of abelian finite groups.
* `groupWeight_eq_of_algEquiv_pi_matrix`, `groupWeight_eq_of_algEquiv_pi_matrix_fintype`,
  `groupWeight_eq_div_sum_sq_of_algEquiv_pi_matrix`, `groupWeight_eq_of_monoidAlgebra_algEquiv`,
  `groupWeight_eq_of_mulEquiv`: evaluation of $\omega(G)$ from any Wedderburn matrix-product
  decomposition of $\mathbb{C}[G]$ and invariance under $\mathbb{C}$-algebra isomorphisms
  $\mathbb{C}[G] \simeq_{\mathbb{C}} \mathbb{C}[H]$ and group isomorphisms $G \simeq^* H$.
* `card_carrier_mul_sum_characterDegree_le_card_mul_sqrt`,
  `sq_sum_characterDegree_le_card_mul_card_centralizer`, `groupWeight_le_card_centralizer`,
  `groupWeight_le_card_centralizer_real`,
  `isVanishingElement_of_isRationalElement_of_card_centralizer_lt_groupWeight`: main centralizer
  lower bound $|C_G(x)| \ge \omega(G)$ for rational non-vanishing elements $x \in G$, its
  division-free natural-number and real formulations, and its contrapositive vanishing criterion.
* `sum_characterDegree_perm_fin_four`, `groupWeight_perm_fin_four`,
  `card_centralizer_doubleTransposition_perm_fin_four`,
  `doubleTransposition_perm_fin_four_centralizer_bound`,
  `card_centralizer_threeCycle_perm_fin_four`: exact evaluation $\omega(S_4) = 25/6$ and
  intended-domain witnesses on $S_4$ (`Equiv.Perm (Fin 4)`).
* `isRationalElement_perm_fin`, `notMem_center_of_isThreeCycle_perm_fin_seven`,
  `isRationalElement_of_isThreeCycle_perm_fin_seven`,
  `isNonVanishingElement_of_isThreeCycle_perm_fin_seven`,
  `card_centralizer_of_isThreeCycle_perm_fin_seven`,
  `isThreeCycle_formPerm_zero_one_two_perm_fin_seven`,
  `threeCycle_perm_fin_seven_centralizer_bound`: rationality of permutations in $S_n$ and proof
  that every $3$-cycle in $\mathrm{Sym}(7)$ (`Equiv.Perm (Fin 7)`) is a non-central rational
  non-vanishing element satisfying $\omega(\mathrm{Sym}(7)) \le |C_{\mathrm{Sym}(7)}(\sigma)| = 72$.

## Source correspondence

All declarations below are in `namespace Papers.arxiv_2410_11313`:

* `main.tex` (`arXiv:2410.11313v1`), Section 1 (line 48):
  `notMem_center_of_isThreeCycle_perm_fin_seven`,
  `isRationalElement_of_isThreeCycle_perm_fin_seven`,
  `isNonVanishingElement_of_isThreeCycle_perm_fin_seven`,
  `threeCycle_perm_fin_seven_centralizer_bound`.
* `main.tex` (`arXiv:2410.11313v1`), Section 1 (lines 52--55):
  `groupWeight`, `groupWeight_eq_of_algEquiv_pi_matrix`,
  `groupWeight_eq_div_sum_sq_of_algEquiv_pi_matrix`, `groupWeight_eq_of_monoidAlgebra_algEquiv`.
* `main.tex` (`arXiv:2410.11313v1`), Theorem 1.1 (`\label{main}`,
  lines 56--58) and Section 3 (lines 95--112):
  `card_carrier_mul_sum_characterDegree_le_card_mul_sqrt`,
  `sq_sum_characterDegree_le_card_mul_card_centralizer`, `groupWeight_le_card_centralizer`,
  `groupWeight_le_card_centralizer_real`,
  `isVanishingElement_of_isRationalElement_of_card_centralizer_lt_groupWeight`.
-/

public section

universe u v

namespace Papers.arxiv_2410_11313

open TauCeti CharacterTheory SimpleGraph
open scoped MonoidAlgebra Pointwise

/-! ### 1. Group Weight $\omega(G)$ and Complex Group-Algebra Invariance -/

section GroupWeight

/-- The **weight** $\omega(G) = \bigl(\sum_{\chi \in \mathrm{Irr}(G)} \chi(1)\bigr)^2 / |G| \in
\mathbb{Q}$ of a finite group $G$. -/
noncomputable def groupWeight (G : Type u) [Group G] [Finite G] : ℚ :=
  ((∑ i : Fin (Nat.card (ConjClasses G)), characterDegree ℂ (G := G) i : ℕ) ^ 2 : ℚ) /
    (Nat.card G : ℚ)

/-- Defining formula for `Papers.arxiv_2410_11313.groupWeight`. -/
theorem groupWeight_def (G : Type u) [Group G] [Finite G] :
    groupWeight G =
      ((∑ i : Fin (Nat.card (ConjClasses G)), characterDegree ℂ (G := G) i : ℕ) ^ 2 : ℚ) /
        (Nat.card G : ℚ) := by
  rw [groupWeight]

/-- Rational-sum expression for `Papers.arxiv_2410_11313.groupWeight`. -/
theorem groupWeight_eq_div (G : Type u) [Group G] [Finite G] :
    groupWeight G =
      (∑ i : Fin (Nat.card (ConjClasses G)), (characterDegree ℂ (G := G) i : ℚ)) ^ 2 /
        (Nat.card G : ℚ) := by
  rw [groupWeight_def]
  push_cast
  rfl

/-- Coercing `Papers.arxiv_2410_11313.groupWeight G` to $\mathbb{R}$ gives
$\bigl(\sum_i \chi_i(1)\bigr)^2 / |G|$ over $\mathbb{R}$. -/
@[simp, grind =]
theorem cast_groupWeight_real (G : Type u) [Group G] [Finite G] :
    (groupWeight G : ℝ) =
      (∑ i : Fin (Nat.card (ConjClasses G)), (characterDegree ℂ (G := G) i : ℝ)) ^ 2 /
        (Nat.card G : ℝ) := by
  rw [groupWeight_def]
  push_cast
  rfl

private lemma sum_characterDegree_pos (G : Type u) [Group G] [Finite G] :
    0 < ∑ i : Fin (Nat.card (ConjClasses G)), characterDegree ℂ (G := G) i := by
  obtain ⟨i₀, _⟩ := exists_irreducibleCharacter_eq_one ℂ G
  exact lt_of_lt_of_le (characterDegree_pos ℂ i₀)
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀))

private lemma sum_characterDegree_le_card (G : Type u) [Group G] [Finite G] :
    ∑ i : Fin (Nat.card (ConjClasses G)), characterDegree ℂ (G := G) i ≤ Nat.card G :=
  (Finset.sum_le_sum fun i _ ↦ Nat.le_self_pow two_ne_zero (characterDegree ℂ i)).trans_eq
    (sum_characterDegree_sq_eq_card (k := ℂ) (G := G))

/-- The weight $\omega(G)$ of any finite group $G$ is strictly positive. -/
theorem groupWeight_pos (G : Type u) [Group G] [Finite G] : 0 < groupWeight G := by
  rw [groupWeight_def]
  have hsum : 0 < ∑ i : Fin (Nat.card (ConjClasses G)), characterDegree ℂ (G := G) i :=
    sum_characterDegree_pos G
  have hcard : (0 : ℚ) < (Nat.card G : ℚ) := Nat.cast_pos.mpr Nat.card_pos
  exact div_pos (by positivity) hcard

/-- For every finite group $G$, the group weight satisfies $\omega(G) \le |G|$. -/
theorem groupWeight_le_card (G : Type u) [Group G] [Finite G] :
    groupWeight G ≤ (Nat.card G : ℚ) := by
  rw [groupWeight_def, div_le_iff₀ (Nat.cast_pos.mpr Nat.card_pos)]
  have hle : (∑ i : Fin (Nat.card (ConjClasses G)), characterDegree ℂ (G := G) i) ^ 2 ≤
      Nat.card G * Nat.card G := by
    rw [← sq]
    exact Nat.pow_le_pow_left (sum_characterDegree_le_card G) 2
  exact_mod_cast hle

/-- A finite group $G$ satisfies $\omega(G) = |G|$ if and only if $G$ is abelian
(`IsMulCommutative G`). -/
theorem groupWeight_eq_card_iff_isMulCommutative (G : Type u) [Group G] [Finite G] :
    groupWeight G = (Nat.card G : ℚ) ↔ IsMulCommutative G := by
  rw [groupWeight_def, div_eq_iff (Nat.cast_ne_zero.mpr Nat.card_pos.ne'), ← sq]
  norm_cast
  rw [sq_eq_sq₀ (Nat.zero_le _) (Nat.zero_le _),
    isMulCommutative_iff_forall_characterDegree_eq_one (k := ℂ)]
  refine ⟨fun hsum i ↦ ?_, fun hd1 ↦ ?_⟩
  · have hsq := sum_characterDegree_sq_eq_card (k := ℂ) (G := G)
    have hle : ∀ j : Fin (Nat.card (ConjClasses G)),
        characterDegree ℂ (G := G) j ≤ characterDegree ℂ (G := G) j ^ 2 :=
      fun j ↦ Nat.le_self_pow two_ne_zero _
    have heq := (Finset.sum_eq_sum_iff_of_le (fun j _ ↦ hle j)).mp (hsum.trans hsq.symm)
      i (Finset.mem_univ i)
    have hp := characterDegree_pos ℂ (G := G) i
    nlinarith
  · exact (Finset.sum_congr rfl fun i _ ↦ by rw [hd1 i, one_pow]).trans
      (sum_characterDegree_sq_eq_card (k := ℂ) (G := G))

/-- Given any Wedderburn presentation
$\mathbb{C}[G] \simeq_{\mathbb{C}} \prod_{a : \iota} M_{d(a)}(\mathbb{C})$ with positive block
sizes $d(a) > 0$ over a finite index type $\iota$, the weight of $G$ evaluates to
$\bigl(\sum_a d(a)\bigr)^2 / |G|$. -/
theorem groupWeight_eq_of_algEquiv_pi_matrix {G : Type u} [Group G] [Finite G]
    {ι : Type v} [Finite ι] {d : ι → ℕ} [∀ a, NeZero (d a)]
    (e : MonoidAlgebra ℂ G ≃ₐ[ℂ] Π a : ι, Matrix (Fin (d a)) (Fin (d a)) ℂ) :
    groupWeight G = (∑ᶠ a : ι, (d a : ℚ)) ^ 2 / (Nat.card G : ℚ) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have : ∀ a, (blockRepresentation e a).IsIrreducible :=
    fun a ↦ isIrreducible_blockRepresentation e a
  choose σ hσ using fun a : ι ↦
    ClassFunction.exists_nonempty_equiv (irreducibleRepresentation ℂ (G := G))
      (pairwise_isEmpty_equiv_irreducibleRepresentation ℂ) (by simp) (blockRepresentation e a)
  have hinj : Function.Injective σ := by
    intro a b hab
    by_contra hne
    obtain ⟨φ⟩ := hσ a
    obtain ⟨ψ⟩ := hσ b
    have hφ : (blockRepresentation e a).Equiv (irreducibleRepresentation ℂ (σ b)) := hab ▸ φ
    exact (isEmpty_equiv_blockRepresentation e hne).elim (hφ.trans ψ.symm)
  have hcard : Fintype.card ι = Fintype.card (Fin (Nat.card (ConjClasses G))) := by
    rw [← Nat.card_eq_fintype_card, Fintype.card_fin]
    exact e.card_eq_card_conjClasses_of_pi_matrix
  have hbij : Function.Bijective σ := (Fintype.bijective_iff_injective_and_card σ).2 ⟨hinj, hcard⟩
  have hdeg : ∀ a : ι, (d a : ℚ) = (characterDegree ℂ (G := G) (σ a) : ℚ) := fun a ↦ by
    obtain ⟨φ⟩ := hσ a
    have hrank := φ.toLinearEquiv.finrank_eq
    rw [Module.finrank_fin_fun, Module.finrank_fin_fun] at hrank
    exact_mod_cast hrank
  have hsum : ∑ᶠ a : ι, (d a : ℚ) =
      ∑ i : Fin (Nat.card (ConjClasses G)), (characterDegree ℂ (G := G) i : ℚ) := by
    rw [finsum_eq_sum_of_fintype]
    exact Fintype.sum_bijective σ hbij _ _ hdeg
  rw [groupWeight_eq_div, hsum]

/-- `Fintype`-indexed version of
`Papers.arxiv_2410_11313.groupWeight_eq_of_algEquiv_pi_matrix`. -/
theorem groupWeight_eq_of_algEquiv_pi_matrix_fintype {G : Type u} [Group G] [Finite G]
    {ι : Type v} [Fintype ι] {d : ι → ℕ} [∀ a, NeZero (d a)]
    (e : MonoidAlgebra ℂ G ≃ₐ[ℂ] Π a : ι, Matrix (Fin (d a)) (Fin (d a)) ℂ) :
    groupWeight G = (∑ a : ι, (d a : ℚ)) ^ 2 / (Nat.card G : ℚ) := by
  rw [groupWeight_eq_of_algEquiv_pi_matrix e, finsum_eq_sum_of_fintype]

/-- From a Wedderburn presentation
$\mathbb{C}[G] \simeq_{\mathbb{C}} \prod_{a : \iota} M_{d(a)}(\mathbb{C})$ with $d(a) > 0$, the
weight $\omega(G)$ is expressed purely in terms of the matrix sizes as
$\bigl(\sum_a d(a)\bigr)^2 / \bigl(\sum_a d(a)^2\bigr)$. -/
theorem groupWeight_eq_div_sum_sq_of_algEquiv_pi_matrix {G : Type u} [Group G] [Finite G]
    {ι : Type v} [Fintype ι] {d : ι → ℕ} [∀ a, NeZero (d a)]
    (e : MonoidAlgebra ℂ G ≃ₐ[ℂ] Π a : ι, Matrix (Fin (d a)) (Fin (d a)) ℂ) :
    groupWeight G = (∑ a : ι, (d a : ℚ)) ^ 2 / (∑ a : ι, (d a : ℚ) ^ 2) := by
  rw [groupWeight_eq_of_algEquiv_pi_matrix_fintype e, ← e.sum_sq_eq_card_of_pi_matrix]
  push_cast
  rfl

/-- **Complex group-algebra invariance of $\omega(G)$**: if two finite groups $G$ and $H$ have
isomorphic complex group algebras $\mathbb{C}[G] \simeq_{\mathbb{C}} \mathbb{C}[H]$, then
$\omega(G) = \omega(H)$. -/
theorem groupWeight_eq_of_monoidAlgebra_algEquiv {G : Type u} {H : Type v}
    [Group G] [Finite G] [Group H] [Finite H]
    (e : MonoidAlgebra ℂ G ≃ₐ[ℂ] MonoidAlgebra ℂ H) :
    groupWeight G = groupWeight H := by
  have : NeZero (Nat.card H : ℂ) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  obtain ⟨n, d, hd, ⟨eH⟩⟩ := exists_algEquiv_pi_matrix ℂ H
  have := hd
  rw [groupWeight_eq_div_sum_sq_of_algEquiv_pi_matrix (e.trans eH),
    groupWeight_eq_div_sum_sq_of_algEquiv_pi_matrix eH]

/-- Isomorphic finite groups have equal group weight. -/
theorem groupWeight_eq_of_mulEquiv {G : Type u} {H : Type v}
    [Group G] [Finite G] [Group H] [Finite H] (e : G ≃* H) :
    groupWeight G = groupWeight H :=
  groupWeight_eq_of_monoidAlgebra_algEquiv (MonoidAlgebra.domCongr ℂ ℂ e)

end GroupWeight

/-! ### 2. Main Centralizer Lower Bound for Rational Non-Vanishing Elements -/

section MainTheorem

/-- For any rational non-vanishing element $x$ of a finite group $G$ with conjugacy class
$C = \mathrm{cl}(x)$, $|C| \sum_{\chi \in \mathrm{Irr}(G)} \chi(1) \le |G| \sqrt{|C|}$. -/
theorem card_carrier_mul_sum_characterDegree_le_card_mul_sqrt {G : Type u} [Group G] [Finite G]
    {x : G} (hx_rat : IsRationalElement x) (hx_nv : IsNonVanishingElement ℂ x) :
    (Nat.card (ConjClasses.mk x).carrier : ℝ) *
        ∑ i : Fin (Nat.card (ConjClasses G)), (characterDegree ℂ (G := G) i : ℝ) ≤
      (Nat.card G : ℝ) * Real.sqrt (Nat.card (ConjClasses.mk x).carrier : ℝ) := by
  rcases eq_or_ne x 1 with rfl | hx1
  · have hcent : Subgroup.centralizer ({(1 : G)} : Set G) = ⊤ := by
      rw [Subgroup.eq_top_iff']
      intro g
      exact Subgroup.mem_centralizer_singleton_iff.mpr (by simp)
    have hcard1 : Nat.card (ConjClasses.mk (1 : G)).carrier = 1 := by
      rw [ConjClasses.card_carrier_mk, hcent, Subgroup.index_top]
    rw [hcard1, Nat.cast_one, Real.sqrt_one, one_mul, mul_one]
    exact_mod_cast sum_characterDegree_le_card G
  · classical
    let _ : Fintype G := Fintype.ofFinite G
    have h1 : (1 : G) ∉ (ConjClasses.mk x).carrier := fun hmem ↦ by
      have hmk : ConjClasses.mk (1 : G) = ConjClasses.mk x :=
        ConjClasses.mem_carrier_iff_mk_eq.mp hmem
      exact hx1 (isConj_one_left.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hmk.symm))
    have hSymm : (ConjClasses.mk x).carrier⁻¹ = (ConjClasses.mk x).carrier := by
      have hinv : (ConjClasses.mk x)⁻¹ = ConjClasses.mk x :=
        isRealClass_iff_inv_eq.mp hx_rat.isRealClass_mk
      ext g
      rw [Set.mem_inv, ← ConjClasses.mem_carrier_inv_iff, hinv]
    refine (energy_rightCayley_mk_ge hx1 hx_rat hx_nv).trans ?_
    simpa only [Nat.card_eq_fintype_card] using
      energy_rightCayley_le_card_mul_sqrt_card h1 hSymm

/-- Division-free natural-number form of the centralizer lower bound: for any rational
non-vanishing element $x$ of a finite group $G$,
$\bigl(\sum_{\chi \in \mathrm{Irr}(G)} \chi(1)\bigr)^2 \le |G| \cdot |C_G(x)|$. -/
theorem sq_sum_characterDegree_le_card_mul_card_centralizer {G : Type u} [Group G] [Finite G]
    {x : G} (hx_rat : IsRationalElement x) (hx_nv : IsNonVanishingElement ℂ x) :
    (∑ i : Fin (Nat.card (ConjClasses G)), characterDegree ℂ (G := G) i) ^ 2 ≤
      Nat.card G * Nat.card (Subgroup.centralizer {x}) := by
  set c : ℕ := Nat.card (ConjClasses.mk x).carrier
  set D : ℕ := ∑ i : Fin (Nat.card (ConjClasses G)), characterDegree ℂ (G := G) i
  set g : ℕ := Nat.card G
  set z : ℕ := Nat.card (Subgroup.centralizer ({x} : Set G))
  have hcz : c * z = g := by
    change Nat.card (ConjClasses.mk x).carrier *
      Nat.card (Subgroup.centralizer ({x} : Set G)) = Nat.card G
    rw [ConjClasses.card_carrier_mk]
    exact Subgroup.index_mul_card (Subgroup.centralizer ({x} : Set G))
  have hg_pos : 0 < g := Nat.card_pos
  have hc_pos : 0 < c := Nat.pos_of_ne_zero fun hc0 ↦ by
    rw [hc0, zero_mul] at hcz
    exact hg_pos.ne' hcz.symm
  have h_ineq : (c : ℝ) * (D : ℝ) ≤ (g : ℝ) * Real.sqrt (c : ℝ) := by
    simpa [c, D, g] using card_carrier_mul_sum_characterDegree_le_card_mul_sqrt hx_rat hx_nv
  have hsq : ((c : ℝ) * (D : ℝ)) ^ 2 ≤ ((g : ℝ) * Real.sqrt (c : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h_ineq 2
  have hrhs : ((g : ℝ) * Real.sqrt (c : ℝ)) ^ 2 = (c : ℝ) ^ 2 * ((g : ℝ) * (z : ℝ)) := by
    have hczR : (c : ℝ) * (z : ℝ) = (g : ℝ) := by exact_mod_cast hcz
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg c)]
    calc (g : ℝ) ^ 2 * (c : ℝ)
        = (g : ℝ) * (g : ℝ) * (c : ℝ) := by ring
      _ = (g : ℝ) * ((c : ℝ) * (z : ℝ)) * (c : ℝ) := by rw [← hczR]
      _ = (c : ℝ) ^ 2 * ((g : ℝ) * (z : ℝ)) := by ring
  rw [mul_pow, hrhs] at hsq
  have hc2_pos : (0 : ℝ) < (c : ℝ) ^ 2 := by
    have : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc_pos
    positivity
  have hDR : (D : ℝ) ^ 2 ≤ (g : ℝ) * (z : ℝ) := le_of_mul_le_mul_left hsq hc2_pos
  exact_mod_cast hDR

/-- **Centralizer lower bound for rational non-vanishing elements**: for every finite group $G$ and
every rational non-vanishing element $x \in G$, the order of the centralizer $C_G(x)$ satisfies
$\omega(G) \le |C_G(x)|$. -/
theorem groupWeight_le_card_centralizer {G : Type u} [Group G] [Finite G] {x : G}
    (hx_rat : IsRationalElement x) (hx_nv : IsNonVanishingElement ℂ x) :
    groupWeight G ≤ (Nat.card (Subgroup.centralizer {x}) : ℚ) := by
  rw [groupWeight_def, div_le_iff₀ (Nat.cast_pos.mpr Nat.card_pos), mul_comm]
  exact_mod_cast sq_sum_characterDegree_le_card_mul_card_centralizer hx_rat hx_nv

/-- Real-valued formulation of `Papers.arxiv_2410_11313.groupWeight_le_card_centralizer`: for
every rational non-vanishing element $x$ of a finite group $G$,
$(\omega(G) : \mathbb{R}) \le (|C_G(x)| : \mathbb{R})$. -/
theorem groupWeight_le_card_centralizer_real {G : Type u} [Group G] [Finite G] {x : G}
    (hx_rat : IsRationalElement x) (hx_nv : IsNonVanishingElement ℂ x) :
    (groupWeight G : ℝ) ≤ (Nat.card (Subgroup.centralizer {x}) : ℝ) := by
  exact_mod_cast groupWeight_le_card_centralizer hx_rat hx_nv

/-- **Contrapositive vanishing criterion**: if $x$ is a rational element of a finite group $G$
satisfying $|C_G(x)| < \omega(G)$, then $x$ is a vanishing element over $\mathbb{C}$. -/
theorem isVanishingElement_of_isRationalElement_of_card_centralizer_lt_groupWeight
    {G : Type u} [Group G] [Finite G] {x : G}
    (hx_rat : IsRationalElement x)
    (hlt : (Nat.card (Subgroup.centralizer {x}) : ℚ) < groupWeight G) :
    IsVanishingElement ℂ x := by
  rw [← not_isNonVanishingElement_iff_isVanishingElement]
  intro hx_nv
  exact hlt.not_ge (groupWeight_le_card_centralizer hx_rat hx_nv)

end MainTheorem

/-! ### 3. Concrete Non-Central Witnesses on $S_4$ and $\mathrm{Sym}(7)$ -/

section PartitionFourHelpers

private def listPartitionFour : Fin 5 → List ℕ :=
  ![[4], [3, 1], [2, 2], [2, 1, 1], [1, 1, 1, 1]]

private def mkPartitionFour (k : Fin 5) : Nat.Partition 4 where
  parts := listPartitionFour k
  parts_pos := by fin_cases k <;> simp [listPartitionFour]
  parts_sum := by fin_cases k <;> simp [listPartitionFour]

private lemma mkPartitionFour_injective : Function.Injective mkPartitionFour := by
  intro i j hij
  have hpair : ((mkPartitionFour i).parts.card, (mkPartitionFour i).parts.count 2) =
      ((mkPartitionFour j).parts.card, (mkPartitionFour j).parts.count 2) :=
    congrArg (fun p ↦ (p.parts.card, p.parts.count 2)) hij
  revert hpair
  fin_cases i <;> fin_cases j <;> decide

private lemma mkPartitionFour_surjective : Function.Surjective mkPartitionFour := by
  intro p
  have hcoe : (↑(p.parts.sort (· ≥ ·)) : Multiset ℕ) = p.parts := Multiset.sort_eq p.parts (· ≥ ·)
  rcases p.sort_parts_four with h | h | h | h | h
  · exact ⟨0, Nat.Partition.ext (by rw [← hcoe, h]; rfl)⟩
  · exact ⟨1, Nat.Partition.ext (by rw [← hcoe, h]; rfl)⟩
  · exact ⟨2, Nat.Partition.ext (by rw [← hcoe, h]; rfl)⟩
  · exact ⟨3, Nat.Partition.ext (by rw [← hcoe, h]; rfl)⟩
  · exact ⟨4, Nat.Partition.ext (by rw [← hcoe, h]; rfl)⟩

private noncomputable def finFiveEquivPartitionFour : Fin 5 ≃ Nat.Partition 4 :=
  Equiv.ofBijective mkPartitionFour ⟨mkPartitionFour_injective, mkPartitionFour_surjective⟩

private lemma sort_mkPartitionFour (k : Fin 5) :
    (mkPartitionFour k).parts.sort (· ≥ ·) = listPartitionFour k := by
  have hlen : ((mkPartitionFour k).parts.sort (· ≥ ·)).length = (mkPartitionFour k).parts.card :=
    Multiset.length_sort (· ≥ ·)
  have hcnt : ((mkPartitionFour k).parts.sort (· ≥ ·)).count 2 =
      (mkPartitionFour k).parts.count 2 := by
    rw [← Multiset.coe_count, Multiset.sort_eq]
  rcases (mkPartitionFour k).sort_parts_four with h | h | h | h | h <;>
    (rw [h] at hlen hcnt ⊢; fin_cases k <;> simp_all [mkPartitionFour, listPartitionFour])

private lemma finrank_spechtModule_mkPartitionFour (k : Fin 5) :
    Module.finrank ℚ (spechtModule (R := ℚ) (mkPartitionFour k)) = ![1, 3, 2, 3, 1] k := by
  rw [(mkPartitionFour k).finrank_spechtModule_four, sort_mkPartitionFour]
  fin_cases k <;> rfl

private lemma spechtChar_one_mkPartitionFour (k : Fin 5) :
    spechtChar (mkPartitionFour k) (1 : Equiv.Perm (Fin 4)) = (![1, 3, 2, 3, 1] k : ℤ) := by
  rw [spechtChar_one, finrank_spechtModule_mkPartitionFour]
  fin_cases k <;> rfl

end PartitionFourHelpers

section SymmetricFourWitnesses

/-- The sum of the complex irreducible character degrees of $S_4$ (`Equiv.Perm (Fin 4)`) equals
$1 + 3 + 2 + 3 + 1 = 10$. -/
theorem sum_characterDegree_perm_fin_four :
    ∑ i : Fin (Nat.card (ConjClasses (Equiv.Perm (Fin 4)))),
      characterDegree ℂ (G := Equiv.Perm (Fin 4)) i = 10 := by
  have hdeg : ∀ μ : Nat.Partition 4,
      characterDegree ℂ (G := Equiv.Perm (Fin 4)) (partitionEquivIrreducibleIndex 4 μ) =
        Module.finrank ℚ (spechtModule (R := ℚ) μ) := fun μ ↦ by
    have h1 := irreducibleCharacter_partitionEquivIrreducibleIndex μ (1 : Equiv.Perm (Fin 4))
    rw [irreducibleCharacter_one, spechtChar_one] at h1
    exact_mod_cast h1
  rw [← Equiv.sum_comp (partitionEquivIrreducibleIndex 4),
    Finset.sum_congr rfl fun μ _ ↦ hdeg μ, ← Equiv.sum_comp finFiveEquivPartitionFour]
  have hk : ∀ k : Fin 5,
      Module.finrank ℚ (spechtModule (R := ℚ) (finFiveEquivPartitionFour k)) =
        ![1, 3, 2, 3, 1] k := finrank_spechtModule_mkPartitionFour
  rw [Finset.sum_congr rfl fun k _ ↦ hk k]
  decide

/-- The group weight of $S_4$ (`Equiv.Perm (Fin 4)`) equals $10^2 / 24 = 25 / 6$. -/
theorem groupWeight_perm_fin_four :
    groupWeight (Equiv.Perm (Fin 4)) = 25 / 6 := by
  have hcard : Nat.card (Equiv.Perm (Fin 4)) = 24 := by
    rw [Nat.card_perm, Nat.card_fin]
    decide
  rw [groupWeight_def, sum_characterDegree_perm_fin_four, hcard]
  norm_num

/-- In $S_4$ (`Equiv.Perm (Fin 4)`), the centralizer of the double transposition
`c[0, 1] * c[2, 3]` has order $8$. -/
theorem card_centralizer_doubleTransposition_perm_fin_four :
    Nat.card (Subgroup.centralizer
      ({(c[0, 1] * c[2, 3] : Equiv.Perm (Fin 4))} : Set (Equiv.Perm (Fin 4)))) = 8 := by
  let x : Equiv.Perm (Fin 4) := c[0, 1] * c[2, 3]
  have hequiv : Subgroup.centralizer ({x} : Set (Equiv.Perm (Fin 4))) ≃
      {y : Equiv.Perm (Fin 4) // y * x = x * y} :=
    Equiv.subtypeEquivRight fun _ ↦ Subgroup.mem_centralizer_singleton_iff
  rw [Nat.card_congr hequiv, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

/-- Non-central intended-domain witness on $S_4$ (`Equiv.Perm (Fin 4)`): the double transposition
$x = (0\,1)(2\,3)$ is non-central, rational, and non-vanishing over $\mathbb{C}$, with
$|C_{S_4}(x)| = 8$ and $\omega(S_4) = 25 / 6 \le 8$. -/
theorem doubleTransposition_perm_fin_four_centralizer_bound :
    let x : Equiv.Perm (Fin 4) := c[0, 1] * c[2, 3]
    x ∉ Subgroup.center (Equiv.Perm (Fin 4)) ∧
      IsRationalElement x ∧
      IsNonVanishingElement ℂ x ∧
      Nat.card (Subgroup.centralizer ({x} : Set (Equiv.Perm (Fin 4)))) = 8 ∧
      groupWeight (Equiv.Perm (Fin 4)) = 25 / 6 ∧
      groupWeight (Equiv.Perm (Fin 4)) ≤
        (Nat.card (Subgroup.centralizer ({x} : Set (Equiv.Perm (Fin 4)))) : ℚ) := by
  refine ⟨notMem_center_doubleTransposition_perm_fin_four,
    isRationalElement_doubleTransposition_perm_fin_four,
    isNonVanishingElement_doubleTransposition_perm_fin_four,
    card_centralizer_doubleTransposition_perm_fin_four,
    groupWeight_perm_fin_four, ?_⟩
  exact groupWeight_le_card_centralizer isRationalElement_doubleTransposition_perm_fin_four
    isNonVanishingElement_doubleTransposition_perm_fin_four

/-- In $S_4$ (`Equiv.Perm (Fin 4)`), the centralizer of the $3$-cycle `c[0, 1, 2]` has order $3 <
25 / 6 = \omega(S_4)$, witnessing the contrapositive vanishing criterion
`isVanishingElement_of_isRationalElement_of_card_centralizer_lt_groupWeight`. -/
theorem card_centralizer_threeCycle_perm_fin_four :
    Nat.card (Subgroup.centralizer
      ({(c[0, 1, 2] : Equiv.Perm (Fin 4))} : Set (Equiv.Perm (Fin 4)))) = 3 ∧
      (Nat.card (Subgroup.centralizer
        ({(c[0, 1, 2] : Equiv.Perm (Fin 4))} : Set (Equiv.Perm (Fin 4)))) : ℚ) <
        groupWeight (Equiv.Perm (Fin 4)) ∧
      IsVanishingElement ℂ (c[0, 1, 2] : Equiv.Perm (Fin 4)) := by
  let x : Equiv.Perm (Fin 4) := c[0, 1, 2]
  have hequiv : Subgroup.centralizer ({x} : Set (Equiv.Perm (Fin 4))) ≃
      {y : Equiv.Perm (Fin 4) // y * x = x * y} :=
    Equiv.subtypeEquivRight fun _ ↦ Subgroup.mem_centralizer_singleton_iff
  have hc : Nat.card (Subgroup.centralizer ({x} : Set (Equiv.Perm (Fin 4)))) = 3 := by
    rw [Nat.card_congr hequiv, Nat.card_eq_fintype_card, Fintype.card_subtype]
    decide
  have hlt : (Nat.card (Subgroup.centralizer ({x} : Set (Equiv.Perm (Fin 4)))) : ℚ) <
      groupWeight (Equiv.Perm (Fin 4)) := by
    rw [hc, groupWeight_perm_fin_four]
    norm_num
  exact ⟨hc, hlt,
    isVanishingElement_of_isRationalElement_of_card_centralizer_lt_groupWeight
      isRationalElement_threeCycle_perm_fin_four hlt⟩

end SymmetricFourWitnesses

section SymmetricSevenThreeCycles

/-- Every permutation in `Equiv.Perm (Fin n)` is a rational element, since all complex Specht
characters of $S_n$ take integer values. -/
theorem isRationalElement_perm_fin {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    IsRationalElement σ := by
  rw [isRationalElement_iff_forall_irreducibleCharacter_mem_int]
  intro χ hχ
  obtain ⟨i, rfl⟩ := exists_irreducibleCharacter_eq ℂ hχ
  obtain ⟨μ, rfl⟩ := (partitionEquivIrreducibleIndex n).surjective i
  exact ⟨spechtChar μ σ, (irreducibleCharacter_partitionEquivIrreducibleIndex μ σ).symm⟩

/-- Every $3$-cycle $\sigma$ in $\mathrm{Sym}(7)$ (`Equiv.Perm (Fin 7)`) is non-central. -/
theorem notMem_center_of_isThreeCycle_perm_fin_seven {σ : Equiv.Perm (Fin 7)}
    (hσ : σ.IsThreeCycle) :
    σ ∉ Subgroup.center (Equiv.Perm (Fin 7)) := by
  intro hmem
  have hcard : σ.support.card = 3 := hσ.card_support
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < σ.support.card)
  obtain ⟨b, _, hb⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := σ.support)
    (t := Finset.univ) (by rw [hcard, Finset.card_univ, Fintype.card_fin]; omega)
  have hcomm := Subgroup.mem_center_iff.mp hmem (Equiv.swap a b)
  have hb_fix : σ b = b := Equiv.Perm.notMem_support.mp hb
  have eval_b := Equiv.Perm.ext_iff.mp hcomm b
  simp only [Equiv.Perm.mul_apply, hb_fix, Equiv.swap_apply_right] at eval_b
  exact (Equiv.Perm.mem_support.mp ha) eval_b.symm

/-- Every $3$-cycle $\sigma$ in $\mathrm{Sym}(7)$ (`Equiv.Perm (Fin 7)`) is a rational element. -/
theorem isRationalElement_of_isThreeCycle_perm_fin_seven {σ : Equiv.Perm (Fin 7)}
    (hσ : σ.IsThreeCycle) :
    IsRationalElement σ := by
  rw [isRationalElement_iff_nat_coprime, hσ.orderOf]
  intro j hj
  have hmod : σ ^ j = σ ^ (j % 3) := by rw [← hσ.orderOf, pow_mod_orderOf]
  rw [hmod]
  have hlt : j % 3 < 3 := Nat.mod_lt j (by decide)
  interval_cases hr : j % 3
  · exfalso
    have hdvd : 3 ∣ j := Nat.dvd_of_mod_eq_zero hr
    exact absurd (Nat.dvd_gcd hdvd dvd_rfl) (by rw [hj.gcd_eq_one]; decide)
  · rw [pow_one]
  · have hpow3 : σ ^ 3 = 1 := hσ.orderOf ▸ pow_orderOf_eq_one σ
    have hsq_inv : σ ^ 2 = σ⁻¹ := mul_eq_one_iff_eq_inv.mp (by rw [← pow_succ, hpow3])
    rw [hsq_inv]
    exact Equiv.Perm.isConj_iff_cycleType_eq.mpr (Equiv.Perm.cycleType_inv σ).symm

private lemma parts_partition_of_isThreeCycle_perm_fin_seven {σ : Equiv.Perm (Fin 7)}
    (hσ : σ.IsThreeCycle) :
    σ.partition.parts = 3 ::ₘ (1 : Equiv.Perm (Fin 4)).partition.parts := by
  rw [Equiv.Perm.parts_partition, Equiv.Perm.parts_partition, hσ.cycleType, hσ.card_support,
    Equiv.Perm.cycleType_one, Equiv.Perm.support_one, zero_add, Fintype.card_fin, Fintype.card_fin,
    Multiset.singleton_add]
  rfl

private def isRimHookList4 (l₁ l₂ : List ℕ) : Bool :=
  (List.range 4).all (fun i ↦ decide (l₂.getD i 0 ≤ l₁.getD i 0)) &&
  (List.range 4).all (fun i ↦ (List.range 4).all fun k ↦ (List.range 4).all fun j ↦
    decide (i ≤ j → j ≤ k → l₂.getD i 0 < l₁.getD i 0 → l₂.getD k 0 < l₁.getD k 0 →
      l₂.getD j 0 < l₁.getD j 0)) &&
  (List.range 3).all (fun i ↦
    decide (l₂.getD i 0 < l₁.getD i 0 → l₂.getD (i + 1) 0 < l₁.getD (i + 1) 0 →
      l₁.getD (i + 1) 0 = l₂.getD i 0 + 1))

private def rimHookHeightList4 (l₁ l₂ : List ℕ) : ℕ :=
  ((Finset.range 4).filter fun i ↦ l₂.getD i 0 < l₁.getD i 0).card - 1

private lemma isRimHook_ofPartition_iff_isRimHookList4 {μ : Nat.Partition 7}
    (hμ : μ.parts.card ≤ 4) (τ : Nat.Partition 4) :
    (YoungDiagram.ofPartition μ).IsRimHook (YoungDiagram.ofPartition τ) ↔
      isRimHookList4 (μ.parts.sort (· ≥ ·)) (τ.parts.sort (· ≥ ·)) = true := by
  set D := YoungDiagram.ofPartition μ
  set E := YoungDiagram.ofPartition τ
  set l₁ := μ.parts.sort (· ≥ ·)
  set l₂ := τ.parts.sort (· ≥ ·)
  have hl₁ : l₁.length ≤ 4 := (Multiset.length_sort (· ≥ ·)).trans_le hμ
  have hl₂ : l₂.length ≤ 4 := (Multiset.length_sort (· ≥ ·)).trans_le τ.card_parts_le
  have hrow₁ : ∀ i, D.rowLen i = l₁.getD i 0 := YoungDiagram.rowLen_ofPartition μ
  have hrow₂ : ∀ i, E.rowLen i = l₂.getD i 0 := YoungDiagram.rowLen_ofPartition τ
  have hzero₁ : ∀ {i}, 4 ≤ i → l₁.getD i 0 = 0 := fun hi ↦ List.getD_eq_default l₁ 0 (hl₁.trans hi)
  have hzero₂ : ∀ {i}, 4 ≤ i → l₂.getD i 0 = 0 := fun hi ↦ List.getD_eq_default l₂ 0 (hl₂.trans hi)
  have hlt_imp : ∀ {i}, l₂.getD i 0 < l₁.getD i 0 → i < 4 := by
    intro i hlt
    by_contra hge
    rw [hzero₁ (Nat.not_lt.mp hge)] at hlt
    omega
  simp only [isRimHookList4, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  refine ⟨fun h ↦ ⟨⟨fun i _ ↦ ?_, fun i _ k _ j _ hij hjk hi hk ↦ ?_⟩, fun i _ hi hi1 ↦ ?_⟩,
    fun ⟨⟨hle4, hord4⟩, hsucc3⟩ ↦ ?_⟩
  · rw [← hrow₂, ← hrow₁]
    exact YoungDiagram.rowLen_le_of_le h.le i
  · rw [← hrow₂, ← hrow₁] at hi hk ⊢
    exact h.ordConnected.out' hi hk ⟨hij, hjk⟩
  · rw [← hrow₂, ← hrow₁] at hi hi1 ⊢
    exact h.rowLen_succ i hi hi1
  · refine
      { le := YoungDiagram.le_of_forall_rowLen_le fun i ↦ by
          rw [hrow₂, hrow₁]
          by_cases hi : i < 4
          · exact hle4 i hi
          · rw [hzero₁ (Nat.not_lt.mp hi), hzero₂ (Nat.not_lt.mp hi)]
        ne := fun heq ↦ by
          have hc : E.card = D.card := congrArg YoungDiagram.card heq
          rw [YoungDiagram.card_ofPartition, YoungDiagram.card_ofPartition] at hc
          omega
        ordConnected := ⟨fun i hi k hk j ⟨hij, hjk⟩ ↦ by
          simp only [Set.mem_ofPred_eq, hrow₂, hrow₁] at hi hk ⊢
          have hi4 := hlt_imp hi
          have hk4 := hlt_imp hk
          exact hord4 i hi4 k hk4 j (lt_of_le_of_lt hjk hk4) hij hjk hi hk⟩
        rowLen_succ := fun i hi hi1 ↦ by
          rw [hrow₂, hrow₁] at hi hi1 ⊢
          have hi1_4 := hlt_imp hi1
          exact hsucc3 i (by omega) hi hi1 }

private lemma rimHookHeight_ofPartition_eq_rimHookHeightList4 {μ : Nat.Partition 7}
    (hμ : μ.parts.card ≤ 4) {τ : Nat.Partition 4}
    (h : (YoungDiagram.ofPartition μ).IsRimHook (YoungDiagram.ofPartition τ)) :
    (YoungDiagram.ofPartition μ).rimHookHeight (YoungDiagram.ofPartition τ) =
      rimHookHeightList4 (μ.parts.sort (· ≥ ·)) (τ.parts.sort (· ≥ ·)) := by
  set D := YoungDiagram.ofPartition μ
  set E := YoungDiagram.ofPartition τ
  set l₁ := μ.parts.sort (· ≥ ·)
  set l₂ := τ.parts.sort (· ≥ ·)
  have hl₁ : l₁.length ≤ 4 := (Multiset.length_sort (· ≥ ·)).trans_le hμ
  obtain ⟨a, b, hle, hab⟩ := h.exists_rimHookRows_eq_Icc
  have hrows : D.rimHookRows E = (Finset.range 4).filter (fun i ↦ l₂.getD i 0 < l₁.getD i 0) := by
    ext i
    rw [YoungDiagram.mem_rimHookRows, Finset.mem_filter, Finset.mem_range,
      YoungDiagram.rowLen_ofPartition, YoungDiagram.rowLen_ofPartition]
    refine ⟨fun hlt ↦ ⟨?_, hlt⟩, fun hmem ↦ hmem.2⟩
    by_contra hge
    rw [List.getD_eq_default l₁ 0 (hl₁.trans (Nat.not_lt.mp hge))] at hlt
    omega
  have hcard : (Finset.Icc a b).card - 1 = b - a := by
    rw [Nat.card_Icc]
    omega
  rw [YoungDiagram.rimHookHeight_eq_sub hab, ← hcard, ← hab, hrows]
  rfl

private def mnThreeCycleVal (l₁ : List ℕ) : ℤ :=
  ∑ k : Fin 5,
    if isRimHookList4 l₁ (listPartitionFour k) then
      (-1 : ℤ) ^ rimHookHeightList4 l₁ (listPartitionFour k) * (![1, 3, 2, 3, 1] k : ℤ)
    else 0

private lemma spechtChar_eq_mnThreeCycleVal {μ : Nat.Partition 7} (hμ : μ.parts.card ≤ 4)
    {σ : Equiv.Perm (Fin 7)} (hσ : σ.IsThreeCycle) :
    spechtChar μ σ = mnThreeCycleVal (μ.parts.sort (· ≥ ·)) := by
  classical
  rw [spechtChar_eq_sum_rimHook μ σ (1 : Equiv.Perm (Fin 4))
    (parts_partition_of_isThreeCycle_perm_fin_seven hσ), Finset.sum_filter,
    ← Equiv.sum_comp finFiveEquivPartitionFour]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hτ : finFiveEquivPartitionFour k = mkPartitionFour k := rfl
  rw [hτ, spechtChar_one_mkPartitionFour k]
  by_cases hrim : (YoungDiagram.ofPartition μ).IsRimHook
      (YoungDiagram.ofPartition (mkPartitionFour k))
  · have hb : isRimHookList4 (μ.parts.sort (· ≥ ·)) (listPartitionFour k) = true := by
      rw [← sort_mkPartitionFour k]
      exact (isRimHook_ofPartition_iff_isRimHookList4 hμ (mkPartitionFour k)).mp hrim
    rw [ite_eq_left hrim, rimHookHeight_ofPartition_eq_rimHookHeightList4 hμ hrim,
      sort_mkPartitionFour k]
    simp [hb]
  · have hb : isRimHookList4 (μ.parts.sort (· ≥ ·)) (listPartitionFour k) = false := by
      rw [Bool.eq_false_iff, ne_eq, ← sort_mkPartitionFour k,
        ← isRimHook_ofPartition_iff_isRimHookList4 hμ (mkPartitionFour k)]
      exact hrim
    rw [ite_eq_right hrim]
    simp [hb]

private lemma sort_parts_seven_of_card_le_four {μ : Nat.Partition 7} (hcard : μ.parts.card ≤ 4) :
    μ.parts.sort (· ≥ ·) ∈
      ([[7], [6, 1], [5, 2], [5, 1, 1], [4, 3], [4, 2, 1], [4, 1, 1, 1],
        [3, 3, 1], [3, 2, 2], [3, 2, 1, 1], [2, 2, 2, 1]] : List (List ℕ)) := by
  have hs := Multiset.pairwise_sort μ.parts (· ≥ ·)
  have hp : ∀ x ∈ μ.parts.sort (· ≥ ·), 0 < x := fun _ hx ↦ μ.parts_pos (by simpa using hx)
  have hsum : (μ.parts.sort (· ≥ ·)).sum = 7 := by
    rw [← Multiset.sum_coe, Multiset.sort_eq, μ.parts_sum]
  have hlen : (μ.parts.sort (· ≥ ·)).length ≤ 4 := by
    rwa [Multiset.length_sort]
  generalize μ.parts.sort (· ≥ ·) = w at hs hp hsum hlen ⊢
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, t⟩⟩⟩⟩⟩
  all_goals simp_all
  all_goals omega

private lemma spechtChar_ne_zero_of_card_le_four {μ : Nat.Partition 7} (hμ : μ.parts.card ≤ 4)
    {σ : Equiv.Perm (Fin 7)} (hσ : σ.IsThreeCycle) :
    spechtChar μ σ ≠ 0 := by
  rw [spechtChar_eq_mnThreeCycleVal hμ hσ]
  have hmem := sort_parts_seven_of_card_le_four hμ
  have hne : ∀ l ∈
      ([[7], [6, 1], [5, 2], [5, 1, 1], [4, 3], [4, 2, 1], [4, 1, 1, 1],
        [3, 3, 1], [3, 2, 2], [3, 2, 1, 1], [2, 2, 2, 1]] : List (List ℕ)),
      mnThreeCycleVal l ≠ 0 := by decide
  exact hne _ hmem

private lemma card_conjugate_parts_le_four_of_gt {μ : Nat.Partition 7}
    (hgt : 4 < μ.parts.card) :
    μ.conjugate.parts.card ≤ 4 := by
  have hrow0 : 5 ≤ (μ.conjugate.parts.sort (· ≥ ·)).getD 0 0 := by
    rw [← YoungDiagram.rowLen_ofPartition, YoungDiagram.ofPartition_conjugate,
      YoungDiagram.rowLen_transpose, YoungDiagram.colLen_zero_ofPartition]
    omega
  have hp : ∀ x ∈ μ.conjugate.parts.sort (· ≥ ·), 0 < x :=
    fun _ hx ↦ μ.conjugate.parts_pos (by simpa using hx)
  have hsum : (μ.conjugate.parts.sort (· ≥ ·)).sum = 7 := by
    rw [← Multiset.sum_coe, Multiset.sort_eq, μ.conjugate.parts_sum]
  rw [← Multiset.length_sort (r := (· ≥ ·))]
  generalize μ.conjugate.parts.sort (· ≥ ·) = w at hrow0 hp hsum ⊢
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, t⟩⟩⟩⟩⟩
  all_goals simp_all
  omega

/-- **Every $3$-cycle in $\mathrm{Sym}(7)$ is a non-vanishing element over $\mathbb{C}$.** -/
theorem isNonVanishingElement_of_isThreeCycle_perm_fin_seven {σ : Equiv.Perm (Fin 7)}
    (hσ : σ.IsThreeCycle) :
    IsNonVanishingElement ℂ σ := by
  rw [isNonVanishingElement_complex_iff_forall_irreducibleCharacter]
  intro i
  obtain ⟨μ, rfl⟩ := (partitionEquivIrreducibleIndex 7).surjective i
  rw [irreducibleCharacter_partitionEquivIrreducibleIndex]
  refine Int.cast_ne_zero.mpr ?_
  rcases le_or_gt μ.parts.card 4 with hle | hgt
  · exact spechtChar_ne_zero_of_card_le_four hle hσ
  · have hconj_ne := spechtChar_ne_zero_of_card_le_four (card_conjugate_parts_le_four_of_gt hgt) hσ
    have hkey := spechtChar_conjugate μ.conjugate σ
    rw [Nat.Partition.conjugate_conjugate] at hkey
    rw [hkey]
    exact mul_ne_zero (Units.ne_zero (Equiv.Perm.sign σ)) hconj_ne

/-- Every $3$-cycle $\sigma$ in $\mathrm{Sym}(7)$ (`Equiv.Perm (Fin 7)`) has centralizer order
$|C_{\mathrm{Sym}(7)}(\sigma)| = 3 \cdot 4! = 72$. -/
theorem card_centralizer_of_isThreeCycle_perm_fin_seven {σ : Equiv.Perm (Fin 7)}
    (hσ : σ.IsThreeCycle) :
    Nat.card (Subgroup.centralizer ({σ} : Set (Equiv.Perm (Fin 7)))) = 72 := by
  rw [Equiv.Perm.nat_card_centralizer, hσ.cycleType, Fintype.card_fin]
  simp [Nat.factorial]

/-- The concrete cycle `c[0, 1, 2]` in `Equiv.Perm (Fin 7)` is a $3$-cycle. -/
theorem isThreeCycle_formPerm_zero_one_two_perm_fin_seven :
    (c[0, 1, 2] : Equiv.Perm (Fin 7)).IsThreeCycle := by
  have heq : (c[0, 1, 2] : Equiv.Perm (Fin 7)) = Equiv.swap 1 0 * Equiv.swap 1 2 := by
    ext x
    fin_cases x <;> decide
  rw [heq]
  exact Equiv.Perm.isThreeCycle_swap_mul_swap_same
    (a := (1 : Fin 7)) (b := 0) (c := 2) (by decide) (by decide) (by decide)

/-- Non-central intended-domain witness on $\mathrm{Sym}(7)$ (`Equiv.Perm (Fin 7)`): the $3$-cycle
`c[0, 1, 2]` is non-central, rational, and non-vanishing over $\mathbb{C}$, with centralizer order
$72 \ge \omega(\mathrm{Sym}(7))$. -/
theorem threeCycle_perm_fin_seven_centralizer_bound :
    let σ : Equiv.Perm (Fin 7) := c[0, 1, 2]
    σ ∉ Subgroup.center (Equiv.Perm (Fin 7)) ∧
      IsRationalElement σ ∧
      IsNonVanishingElement ℂ σ ∧
      Nat.card (Subgroup.centralizer ({σ} : Set (Equiv.Perm (Fin 7)))) = 72 ∧
      groupWeight (Equiv.Perm (Fin 7)) ≤ 72 := by
  have h3 : (c[0, 1, 2] : Equiv.Perm (Fin 7)).IsThreeCycle :=
    isThreeCycle_formPerm_zero_one_two_perm_fin_seven
  have hrat := isRationalElement_of_isThreeCycle_perm_fin_seven h3
  have hnv := isNonVanishingElement_of_isThreeCycle_perm_fin_seven h3
  have hcent := card_centralizer_of_isThreeCycle_perm_fin_seven h3
  refine ⟨notMem_center_of_isThreeCycle_perm_fin_seven h3, hrat, hnv, hcent, ?_⟩
  have hle := groupWeight_le_card_centralizer hrat hnv
  rwa [hcent, Nat.cast_ofNat] at hle

end SymmetricSevenThreeCycles

end Papers.arxiv_2410_11313
