module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Priyanka Sharma, Ashutosh Singh, Om Prakash,
"DNA codes from (θ, d, γ)-constacyclic codes over Z_4 + ω Z_4", arXiv:2412.10212 (v1),
https://arxiv.org/abs/2412.10212. Original paper copyright (c) 2024 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2412_10212.ConstacyclicCodes
public import Papers.arxiv_2412_10212.DNAConstraints

/-!
# Reversible and DNA $(\text{\textbaro}, \mathfrak{d}, \gamma)$-CC Codes over $\mathfrak{R}$

This module formalizes the reversibility and DNA code theorems for principal
$(\text{\textbaro}, \mathfrak{d}, \gamma)$-constacyclic codes from Section 4 (Theorems 5, 6, 7,
and 8, lines 318–513) together with the worked examples from Section 5 (Examples 2, 3, and 4 and
Table 4 DNA codes, lines 591–809) of Priyanka Sharma, Ashutosh Singh, and Om Prakash,
*"DNA codes from $(\text{\textbaro}, \mathfrak{d}, \gamma)$-constacyclic codes over
$\mathbb{Z}_4 + \omega\mathbb{Z}_4$"* (`arXiv:2412.10212v1`):

1. **Gray image reversibility bridge and polynomial Gray-reverse connection** (Section 4,
   lines 315 & 449–513):
   * Equivalence between R-codes, RC-codes, and DNA codes over $\mathfrak{R}$ and their Gray images
     $\Phi(\mathfrak{C}) \subseteq \mathbb{Z}_4^{2n}$ (`isRCodeZ4_grayImageCode_iff`,
     `isRCCodeZ4_grayImageCode_iff`, `isDNACodeZ4_grayImageCode_iff`).
   * Connection between the codeword Gray-reverse `grayRevVecR` and the skew polynomial
     Gray-reverse `skewPolyGrayRev` (`vecToPoly_grayRevVecR`, `grayRevVecR_eq_polyToVec`).
   * Gray-image formulations of Lemma 5 (`\label{revsum}`, `isRCodeZ4_grayImageCode_sup`),
     Theorem 7 (`\label{DNA}`, `isRCCodeZ4_grayImageCode_iff_isRCodeR_and_allOnes_mem`), and
     Theorem 8 (`\label{DNA2}`, Construction 2, `allOnesCodeR_eq_principalSkewCode`,
     `isDNACodeZ4_grayImageCode_sup_allOnesCodeR`).
2. **Theorem 5 (`\label{CREven}`) and Theorem 6 (`\label{CROdd}`)** (Section 4, lines 318–438):
   * Sufficient conditions for an even-length (`isRCodeR_principalSkewCode_of_even`,
     `isRCodeZ4_grayImageCode_principalSkewCode_of_even`) or odd-length
     (`isRCodeR_principalSkewCode_of_odd`, `isRCodeZ4_grayImageCode_principalSkewCode_of_odd`)
     principal $(\text{\textbaro}, \mathfrak{d}, \gamma)$-constacyclic code
     $\mathfrak{C} = \langle g_1(x) + \omega g_2(x) \rangle$ to be an R-code.
3. **Section 5 worked examples (Examples 2, 3, 4 and Table 4 DNA code witnesses)**
   (Section 5, lines 591–809):
   * **Example 2** (lines 591–599): length $n = 14$, $\alpha = 2$, $\gamma = 3$, right divisor
     $\mathfrak{g}(x) = x^8 + (2\omega + 3)x^7 + 2x^5 + 2x^4 + 2x^3 + (2\omega + 3)x + 1$ of
     $x^{14} - 3$, satisfying Theorem 5 (`exampleTwo_rightDvd`, `isRCodeR_exampleTwoCode`,
     `isRCodeZ4_exampleTwoCode`, `natCard_exampleTwoCode`).
   * **Example 3 (`\label{DNA codes}`) and Table 4 (`\label{Tbl2}`)** (lines 675–714):
     right divisibility $\mathfrak{g}(x) \mid_r (x^{18} - 1)$ (`exampleThree_rightDvd`),
     non-self-reciprocity and non-membership of the all-ones codeword for the printed degree-$10$
     polynomial (`not_isSelfReciprocalZ4_exampleThreeG1`, `allOnesVecR_not_mem_exampleThreeCode`),
     and complete verification of Theorems 5 and 7 for the Table 4 DNA code generators at $n = 18$
     (line 707, `isDNACodeZ4_exampleThreeRepaired`) and $n = 20$ (line 712, with nonzero
     $\omega$-part $g_2 \neq 0$, `isDNACodeZ4_tableFourN20`).
   * **Example 4 (`\label{DNA construction}`)** (lines 805–809): length $n = 21$,
     $\alpha = 1 + 2\omega$, $\gamma = 3$, right divisor
     $\mathfrak{g}(x) = \sum_{i=0}^{20} (-1)^i x^i$
     of $x^{21} - 3$ (`exampleFour_rightDvd`, `not_exampleFour_rightDvd_sub_one`), satisfying
     Theorem 6 (`isRCodeZ4_exampleFour`) and yielding a length-$42$ DNA code over $\mathbb{Z}_4$ via
     Theorem 8 (`isDNACodeZ4_exampleFour`).

## Main declarations

* `Z4Omega.isRCodeZ4_grayImageCode_iff`, `Z4Omega.isRCCodeZ4_grayImageCode_iff`,
  `Z4Omega.isDNACodeZ4_grayImageCode_iff`
* `Z4Omega.vecToPoly_grayRevVecR`, `Z4Omega.grayRevVecR_eq_polyToVec`
* `Z4Omega.isRCodeR_principalSkewCode_of_even`,
  `Z4Omega.isRCodeZ4_grayImageCode_principalSkewCode_of_even`
* `Z4Omega.isRCodeR_principalSkewCode_of_odd`,
  `Z4Omega.isRCodeZ4_grayImageCode_principalSkewCode_of_odd`
* `Z4Omega.allOnesCodeR_eq_principalSkewCode`,
  `Z4Omega.isDNACodeZ4_grayImageCode_sup_allOnesCodeR`
* `Z4Omega.exampleTwo_rightDvd`, `Z4Omega.isRCodeZ4_exampleTwoCode`,
  `Z4Omega.exampleThree_rightDvd`, `Z4Omega.not_isSelfReciprocalZ4_exampleThreeG1`,
  `Z4Omega.allOnesVecR_not_mem_exampleThreeCode`, `Z4Omega.isDNACodeZ4_exampleThreeRepaired`,
  `Z4Omega.isDNACodeZ4_tableFourN20`, `Z4Omega.exampleFour_rightDvd`,
  `Z4Omega.not_exampleFour_rightDvd_sub_one`, `Z4Omega.isRCodeZ4_exampleFour`,
  `Z4Omega.isDNACodeZ4_exampleFour`
-/

@[expose] public section

open Polynomial TauCeti

namespace Papers.arxiv_2412_10212

namespace Z4Omega

/-! ### 1. Gray image reversibility bridge and polynomial Gray-reverse connection -/

/-- `grayRevVecR` is $\text{\textbaro}$-semilinear on $\mathfrak{R}^n$:
$(\mathfrak{r} \cdot \mathfrak{c})^R = \text{\textbaro}(\mathfrak{r}) \cdot \mathfrak{c}^R$. -/
@[simp, grind =]
theorem grayRevVecR_smul {n : ℕ} (r : Z4Omega) (c : Fin n → Z4Omega) :
    grayRevVecR (r • c) = thetaAlgHom r • grayRevVecR c := by
  funext i
  exact map_mul thetaAlgHom r (c ⟨n - 1 - i.1, by omega⟩)

/-- `grayRevVecR` maps the zero vector to the zero vector. -/
@[simp, grind =]
theorem grayRevVecR_zero (n : ℕ) :
    grayRevVecR (0 : Fin n → Z4Omega) = 0 := by
  funext i
  exact map_zero thetaAlgHom

/-- `grayRevVecR` distributes over finite sums of vectors in $\mathfrak{R}^n$. -/
theorem grayRevVecR_sum {ι : Type*} {n : ℕ} (s : Finset ι) (f : ι → Fin n → Z4Omega) :
    grayRevVecR (∑ i ∈ s, f i) = ∑ i ∈ s, grayRevVecR (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [Finset.sum_cons, grayRevVecR_add, ih, Finset.sum_cons]

/-- The Gray image $\Phi(\mathfrak{C}) \subseteq \mathbb{Z}_4^{2n}$ of a linear code
$\mathfrak{C} \subseteq \mathfrak{R}^n$ is an R-code over $\mathbb{Z}_4$ if and only if
$\mathfrak{C}$ is an R-code over $\mathfrak{R}$ (Section 4, line 315). -/
theorem isRCodeZ4_grayImageCode_iff {n : ℕ}
    (C : Submodule Z4Omega (Fin n → Z4Omega)) :
    IsRCodeZ4 (grayImageCode C) ↔ IsRCodeR C := by
  refine ⟨fun h c hc ↦ ?_, fun h v hv ↦ ?_⟩
  · have hmem : grayMapVec n c ∈ grayImageCode C :=
      (grayMapVec_mem_grayImageCode_iff C c).mpr hc
    have hrev := h (grayMapVec n c) hmem
    rw [← grayMapVec_grayRevVecR, grayMapVec_mem_grayImageCode_iff] at hrev
    exact hrev
  · rw [mem_grayImageCode_iff] at hv
    have hrev := h ((grayMapVec n).symm v) hv
    rw [← grayMapVec_mem_grayImageCode_iff C, grayMapVec_grayRevVecR,
      LinearEquiv.apply_symm_apply] at hrev
    exact hrev

/-- The Gray image $\Phi(\mathfrak{C}) \subseteq \mathbb{Z}_4^{2n}$ of a linear code
$\mathfrak{C} \subseteq \mathfrak{R}^n$ is an RC-code over $\mathbb{Z}_4$ if and only if
$\mathfrak{C}$ is an RC-code over $\mathfrak{R}$ (Section 4, line 315). -/
theorem isRCCodeZ4_grayImageCode_iff {n : ℕ}
    (C : Submodule Z4Omega (Fin n → Z4Omega)) :
    IsRCCodeZ4 (grayImageCode C) ↔ IsRCCodeR C := by
  refine ⟨fun h c hc ↦ ?_, fun h v hv ↦ ?_⟩
  · have hmem : grayMapVec n c ∈ grayImageCode C :=
      (grayMapVec_mem_grayImageCode_iff C c).mpr hc
    have hrev := h (grayMapVec n c) hmem
    rw [← grayMapVec_grayRevComplementVecR, grayMapVec_mem_grayImageCode_iff] at hrev
    exact hrev
  · rw [mem_grayImageCode_iff] at hv
    have hrev := h ((grayMapVec n).symm v) hv
    rw [← grayMapVec_mem_grayImageCode_iff C, grayMapVec_grayRevComplementVecR,
      LinearEquiv.apply_symm_apply] at hrev
    exact hrev

/-- The Gray image $\Phi(\mathfrak{C}) \subseteq \mathbb{Z}_4^{2n}$ of a linear code
$\mathfrak{C} \subseteq \mathfrak{R}^n$ is a DNA code over $\mathbb{Z}_4$ if and only if
$\mathfrak{C}$ is a DNA code over $\mathfrak{R}$ (Section 4, Definition 4 & line 315). -/
theorem isDNACodeZ4_grayImageCode_iff {n : ℕ}
    (C : Submodule Z4Omega (Fin n → Z4Omega)) :
    IsDNACodeZ4 (grayImageCode C) ↔ IsDNACodeR C := by
  rw [isDNACodeZ4_iff_isRCodeZ4_and_allOnes_mem, isDNACodeR_iff_isRCodeR_and_allOnes_mem,
    isRCodeZ4_grayImageCode_iff, ← grayMapVec_allOnesVecR, grayMapVec_mem_grayImageCode_iff]

/-- The skew polynomial representation of the Gray-reverse $\mathfrak{c}^R$ of a codeword
$\mathfrak{c} \in \mathfrak{R}^n$ is `skewPolyGrayRev n (vecToPoly c)`
(Section 4, lines 348 & 385). -/
theorem vecToPoly_grayRevVecR {α : Z4Omega} {hα : IsValidAlpha α} {n : ℕ}
    (c : Fin n → Z4Omega) :
    vecToPoly (α := α) (hα := hα) (grayRevVecR c) =
      skewPolyGrayRev n (vecToPoly (α := α) (hα := hα) c) := by
  apply OreExtension.ext
  intro k
  rw [coeff_vecToPoly, coeff_skewPolyGrayRev, coeff_vecToPoly]
  split_ifs with hk hsub
  · rfl
  · exfalso; omega
  · rfl

/-- The Gray-reverse $\mathfrak{c}^R$ of a codeword $\mathfrak{c} \in \mathfrak{R}^n$ is the
coefficient vector of `skewPolyGrayRev n (vecToPoly c)`. -/
theorem grayRevVecR_eq_polyToVec (α : Z4Omega) (hα : IsValidAlpha α) {n : ℕ}
    (c : Fin n → Z4Omega) :
    grayRevVecR c =
      polyToVec n (skewPolyGrayRev n (vecToPoly (α := α) (hα := hα) c)) := by
  rw [← vecToPoly_grayRevVecR (α := α) (hα := hα), polyToVec_vecToPoly]

/-- **Lemma 5 (Gray image form)** (`\label{revsum}`, lines 478–502): if $\Phi(\mathfrak{C}_1)$ and
$\Phi(\mathfrak{C}_2)$ are R-codes of length $2n$, then
$\Phi(\mathfrak{C}_1) + \Phi(\mathfrak{C}_2)$ is an R-code of length $2n$. -/
theorem isRCodeZ4_grayImageCode_sup {n : ℕ}
    {C₁ C₂ : Submodule Z4Omega (Fin n → Z4Omega)}
    (h₁ : IsRCodeZ4 (grayImageCode C₁)) (h₂ : IsRCodeZ4 (grayImageCode C₂)) :
    IsRCodeZ4 (grayImageCode C₁ ⊔ grayImageCode C₂) :=
  isRCodeZ4_sup h₁ h₂

/-- **Theorem 7 (Gray image form)** (`\label{DNA}`, lines 449–470): $\Phi(\mathfrak{C})$ is an
RC-code (and hence a DNA code) if and only if $\mathfrak{C}$ is an R-code and
$1 + x + \cdots + x^{n-1} \in \mathfrak{C}$. -/
theorem isRCCodeZ4_grayImageCode_iff_isRCodeR_and_allOnes_mem {n : ℕ}
    (C : Submodule Z4Omega (Fin n → Z4Omega)) :
    IsRCCodeZ4 (grayImageCode C) ↔ IsRCodeR C ∧ allOnesVecR n ∈ C := by
  rw [isRCCodeZ4_grayImageCode_iff, isRCCodeR_iff_isRCodeR_and_allOnes_mem]

/-- Consequence of **Theorem 7** (`\label{DNA}`): $\Phi(\mathfrak{C})$ is a DNA code over
$\mathbb{Z}_4$ if and only if $\mathfrak{C}$ is an R-code and
$1 + x + \cdots + x^{n-1} \in \mathfrak{C}$. -/
theorem isDNACodeZ4_grayImageCode_iff_isRCodeR_and_allOnes_mem {n : ℕ}
    (C : Submodule Z4Omega (Fin n → Z4Omega)) :
    IsDNACodeZ4 (grayImageCode C) ↔ IsRCodeR C ∧ allOnesVecR n ∈ C := by
  rw [isDNACodeZ4_grayImageCode_iff, isDNACodeR_iff_isRCodeR_and_allOnes_mem]

private theorem allOnesVecR_apply (n : ℕ) (i : Fin n) : allOnesVecR n i = 1 := rfl

private theorem allOnesCodeR_eq_span (n : ℕ) :
    allOnesCodeR n = Submodule.span Z4Omega {allOnesVecR n} := rfl

private theorem vecToPoly_eq_sum {α : Z4Omega} {hα : IsValidAlpha α} {n : ℕ}
    (r : Fin n → Z4Omega) :
    vecToPoly (α := α) (hα := hα) r =
      ∑ i : Fin n, OreExtension.monomial i.1 (r i) := rfl

/-- In $\mathfrak{R}[x; \text{\textbaro}, \mathfrak{d}]$,
$(x - 1)(1 + x + \cdots + x^{n-1}) = x^n - 1$ for every $n > 0$ (Theorem 8 proof, line 509). -/
theorem X_sub_one_mul_vecToPoly_allOnesVecR (α : Z4Omega) (hα : IsValidAlpha α)
    {n : ℕ} (hn : 0 < n) :
    ((OreExtension.X : SkewPoly α hα) - OreExtension.C 1) *
        vecToPoly (α := α) (hα := hα) (allOnesVecR n) =
      (OreExtension.X : SkewPoly α hα) ^ n - OreExtension.C 1 := by
  have hX := X_mul_vecToPoly (α := α) (hα := hα) hn 1 (allOnesVecR n)
  have hshift : constacyclicShift α hα 1 (allOnesVecR n) = allOnesVecR n := by
    funext ⟨i, hi⟩
    rw [constacyclicShift_def]
    simp only [allOnesVecR_apply]
    have hd1 : skewDeriv α hα 1 = 0 := by
      clear hn hX i hi; revert hα; revert α; decide
    have ht1 : thetaAlgHom 1 = 1 := map_one thetaAlgHom
    split_ifs <;> simp [hd1, ht1]
  have hc1 : ∀ p : SkewPoly α hα, OreExtension.C 1 * p = p := fun p ↦ by
    rw [← OreExtension.smul_eq_C_mul, one_smul]
  have hth1 : thetaAlgHom (allOnesVecR n ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) = 1 := rfl
  rw [hshift, hth1, hc1] at hX
  rw [sub_mul, hc1, hX, add_sub_cancel_right]

/-- For every $n > 0$, $1 + x + \cdots + x^{n-1}$ is a right divisor of $x^n - 1$ in
$\mathfrak{R}[x; \text{\textbaro}, \mathfrak{d}]$ (Theorem 8 proof, line 509). -/
theorem rightDvd_vecToPoly_allOnesVecR (α : Z4Omega) (hα : IsValidAlpha α)
    {n : ℕ} (hn : 0 < n) :
    RightDvd (vecToPoly (α := α) (hα := hα) (allOnesVecR n))
      ((OreExtension.X : SkewPoly α hα) ^ n - OreExtension.C 1) :=
  ⟨OreExtension.X - OreExtension.C 1, (X_sub_one_mul_vecToPoly_allOnesVecR α hα hn).symm⟩

/-- For every $n > 0$, the all-ones polynomial $1 + x + \cdots + x^{n-1}$ is monic of degree
$n - 1$. -/
theorem natDegree_vecToPoly_allOnesVecR (α : Z4Omega) (hα : IsValidAlpha α)
    {n : ℕ} (hn : 0 < n) :
    (vecToPoly (α := α) (hα := hα) (allOnesVecR n)).natDegree = n - 1 ∧
      (vecToPoly (α := α) (hα := hα) (allOnesVecR n)).Monic := by
  have hlt : n - 1 < n := Nat.sub_lt hn Nat.one_pos
  have hdeg : (vecToPoly (α := α) (hα := hα) (allOnesVecR n)).natDegree = n - 1 := by
    refine le_antisymm ?_ (OreExtension.le_natDegree_of_ne_zero ?_)
    · refine OreExtension.natDegree_le_iff.mpr fun j hj ↦ ?_
      rw [coeff_vecToPoly, dite_eq_right (by omega)]
    · rw [coeff_vecToPoly, dite_eq_left hlt]
      exact one_ne_zero
  refine ⟨hdeg, ?_⟩
  rw [OreExtension.monic_iff, OreExtension.leadingCoeff_def, hdeg, coeff_vecToPoly,
    dite_eq_left hlt]
  rfl

/-- For every $n > 0$, the code $\mathfrak{C}_2 = \text{allOnesCodeR } n$ generated by the all-$1$
vector coincides with the principal $(\text{\textbaro}, \mathfrak{d})$-cyclic code
$\langle 1 + x + \cdots + x^{n-1} \rangle$ (Theorem 8 proof, line 509). -/
theorem allOnesCodeR_eq_principalSkewCode (α : Z4Omega) (hα : IsValidAlpha α)
    {n : ℕ} (hn : 0 < n) :
    allOnesCodeR n =
      principalSkewCode α hα 1 n (vecToPoly (α := α) (hα := hα) (allOnesVecR n)) := by
  have hdeg := (natDegree_vecToPoly_allOnesVecR α hα hn).1
  have hmon := (natDegree_vecToPoly_allOnesVecR α hα hn).2
  ext c
  rw [allOnesCodeR_eq_span, Submodule.mem_span_singleton,
    mem_principalSkewCode_iff_exists_natDegree_lt α hα 1 hn
      (rightDvd_vecToPoly_allOnesVecR α hα hn) hmon.isUnit_leadingCoeff]
  refine ⟨?_, ?_⟩
  · rintro ⟨r, rfl⟩
    refine ⟨OreExtension.C r, ?_, by rw [vecToPoly_smul]⟩
    by_cases hr : r = 0
    · exact Or.inl (by simp [hr])
    · refine Or.inr ?_
      have hc : (OreExtension.C r : SkewPoly α hα).natDegree = 0 := by
        refine le_antisymm (OreExtension.natDegree_le_iff.mpr fun j hj ↦ ?_) (Nat.zero_le _)
        rw [OreExtension.coeff_C, ite_eq_right (by omega)]
      omega
  · rintro ⟨a, ha_deg, hac⟩
    have ha_eq : a = OreExtension.C (OreExtension.coeff a 0) := by
      apply OreExtension.ext
      intro j
      rw [OreExtension.coeff_C]
      split_ifs with hj
      · subst hj; rfl
      · rcases ha_deg with rfl | hlt
        · simp
        · exact OreExtension.coeff_eq_zero_of_natDegree_lt (by omega)
    refine ⟨OreExtension.coeff a 0, ?_⟩
    have hsmul := polyToVec_vecToPoly (α := α) (hα := hα) c
    rw [hac, ha_eq, ← vecToPoly_smul, polyToVec_vecToPoly] at hsmul
    exact hsmul

/-- **Theorem 8 (Construction 2, Gray image form)** (`\label{DNA2}`, lines 504–513): if
$\mathfrak{C}_1 \subseteq \mathfrak{R}^n$ is a linear code such that $\Phi(\mathfrak{C}_1)$ is an
R-code and $\mathfrak{C}_2 = \text{allOnesCodeR } n$ is the code generated by the all-$1$ vector of
length $n$, then $\mathfrak{D} = \Phi(\mathfrak{C}_1) + \Phi(\mathfrak{C}_2)$ is a DNA code of
length $2n$ over $\mathbb{Z}_4$. -/
theorem isDNACodeZ4_grayImageCode_sup_allOnesCodeR {n : ℕ}
    {C₁ : Submodule Z4Omega (Fin n → Z4Omega)}
    (h₁ : IsRCodeZ4 (grayImageCode C₁)) :
    IsDNACodeZ4 (grayImageCode C₁ ⊔ grayImageCode (allOnesCodeR n)) := by
  rw [← grayImageCode_sup, isDNACodeZ4_grayImageCode_iff]
  exact isDNACodeR_sup_allOnesCodeR ((isRCodeZ4_grayImageCode_iff C₁).mp h₁)

/-! ### 2. Theorem 5 (`\label{CREven}`) and Theorem 6 (`\label{CROdd}`) -/

private theorem polyToVec_sub {α : Z4Omega} {hα : IsValidAlpha α}
    (n : ℕ) (p q : SkewPoly α hα) :
    polyToVec n (p - q) = polyToVec n p - polyToVec n q := by
  funext i; simp

private theorem polyToVec_sum {α : Z4Omega} {hα : IsValidAlpha α} {ι : Type*}
    (n : ℕ) (s : Finset ι) (f : ι → SkewPoly α hα) :
    polyToVec n (∑ i ∈ s, f i) = ∑ i ∈ s, polyToVec n (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [Finset.sum_cons, polyToVec_add, ih, Finset.sum_cons]

private theorem ore_coeff_sum' {α : Z4Omega} {hα : IsValidAlpha α} {ι : Type*}
    (s : Finset ι) (f : ι → SkewPoly α hα) (j : ℕ) :
    OreExtension.coeff (∑ i ∈ s, f i) j = ∑ i ∈ s, OreExtension.coeff (f i) j := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [Finset.sum_cons, OreExtension.coeff_add, ih, Finset.sum_cons]

/-- Coefficient formula for $g_1(x) + \omega g_2(x) \in \mathfrak{R}[x; \text{\textbaro},
\mathfrak{d}]$ with $g_1, g_2 \in \mathbb{Z}_4[x]$. -/
theorem coeff_ofZ4SkewPoly_add_omega_mul {α : Z4Omega} {hα : IsValidAlpha α}
    (g₁ g₂ : Polynomial (ZMod 4)) (j : ℕ) :
    OreExtension.coeff
        (ofZ4SkewPoly (α := α) (hα := hα) g₁ + OreExtension.C ω * ofZ4SkewPoly g₂) j =
      ofZ4 (g₁.coeff j) + ω * ofZ4 (g₂.coeff j) := by
  rw [OreExtension.coeff_add, coeff_ofZ4SkewPoly, OreExtension.coeff_C_mul, coeff_ofZ4SkewPoly]

/-- When $\deg g_2 \le \deg g_1$, the skew polynomial $g(x) = g_1(x) + \omega g_2(x)$ has natural
degree $\deg g(x) = \deg g_1(x)$. -/
theorem natDegree_ofZ4SkewPoly_add_omega_mul_eq {α : Z4Omega} {hα : IsValidAlpha α}
    {g₁ g₂ : Polynomial (ZMod 4)} (hdeg : g₂.natDegree ≤ g₁.natDegree) :
    (ofZ4SkewPoly (α := α) (hα := hα) g₁ + OreExtension.C ω * ofZ4SkewPoly g₂).natDegree =
      g₁.natDegree := by
  refine le_antisymm ?_ ?_
  · refine OreExtension.natDegree_le_iff.mpr fun j hj ↦ ?_
    rw [coeff_ofZ4SkewPoly_add_omega_mul,
      Polynomial.coeff_eq_zero_of_natDegree_lt hj,
      Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt hj),
      map_zero, mul_zero, add_zero]
  · by_cases hg₁ : g₁ = 0
    · subst hg₁; exact Nat.zero_le _
    · refine OreExtension.le_natDegree_of_ne_zero ?_
      rw [coeff_ofZ4SkewPoly_add_omega_mul]
      intro h0
      have ha : g₁.coeff g₁.natDegree + 0 * g₂.coeff g₁.natDegree = 0 :=
        congrArg Z4Omega.a h0
      rw [zero_mul, add_zero] at ha
      exact Polynomial.leadingCoeff_ne_zero.mpr hg₁ ha

/-- Left multiplication of `ofZ4SkewPoly f` by a constant `C r` has degree at most `f.natDegree`. -/
theorem natDegree_C_mul_ofZ4SkewPoly_le {α : Z4Omega} {hα : IsValidAlpha α}
    (r : Z4Omega) (f : Polynomial (ZMod 4)) :
    (OreExtension.C r * ofZ4SkewPoly (α := α) (hα := hα) f).natDegree ≤ f.natDegree := by
  refine OreExtension.natDegree_le_iff.mpr fun j hj ↦ ?_
  rw [OreExtension.coeff_C_mul, coeff_ofZ4SkewPoly,
    Polynomial.coeff_eq_zero_of_natDegree_lt hj, map_zero, mul_zero]

private theorem natDegree_X_pow_mul_lt {α : Z4Omega} {hα : IsValidAlpha α}
    {h : SkewPoly α hα} {n m q : ℕ} (hh_deg : h.natDegree ≤ m) (hq : q < n - m) :
    ((OreExtension.X : SkewPoly α hα) ^ q * h).natDegree < n := by
  have hX : ((OreExtension.X : SkewPoly α hα) ^ q).natDegree ≤ q := by
    rw [OreExtension.X_pow_eq_monomial]
    exact OreExtension.natDegree_monomial_le q 1
  have hmul := OreExtension.natDegree_mul_le ((OreExtension.X : SkewPoly α hα) ^ q) h
  omega

private theorem polyToVec_X_pow_mul_mem_principalSkewCode
    (α : Z4Omega) (hα : IsValidAlpha α) (γ : Z4Omega) {n m : ℕ}
    {g h : SkewPoly α hα} (hh_deg : h.natDegree ≤ m)
    (hh_mem : polyToVec n h ∈ principalSkewCode α hα γ n g)
    {q : ℕ} (hq : q < n - m) :
    polyToVec n ((OreExtension.X : SkewPoly α hα) ^ q * h) ∈
      principalSkewCode α hα γ n g := by
  have hm_lt : m < n := by omega
  have hh_vec : vecToPoly (α := α) (hα := hα) (polyToVec n h) = h :=
    vecToPoly_polyToVec_of_natDegree_lt (Or.inr (hh_deg.trans_lt hm_lt))
  have hqh_lt : ((OreExtension.X : SkewPoly α hα) ^ q * h).natDegree < n :=
    natDegree_X_pow_mul_lt hh_deg hq
  have hmem := X_pow_mul_mem_principalSkewCode α hα γ hh_mem q (by rwa [hh_vec])
  rwa [hh_vec] at hmem

private theorem skewDeriv_omega_g2_mem_of_one_add_two_omega_g2_mem
    (α : Z4Omega) (hα : IsValidAlpha α) (γ : Z4Omega) (n : ℕ)
    (g : SkewPoly α hα) (g₂ : Polynomial (ZMod 4))
    (hmem : polyToVec n (OreExtension.C (1 + 2 * ω) * ofZ4SkewPoly (α := α) (hα := hα) g₂) ∈
      principalSkewCode α hα γ n g) :
    polyToVec n (OreExtension.C (skewDeriv α hα ω) * ofZ4SkewPoly (α := α) (hα := hα) g₂) ∈
      principalSkewCode α hα γ n g := by
  have hderiv : skewDeriv α hα ω = α * (1 + 2 * ω) := by
    clear hmem g; revert hα; revert α; decide
  have hsmul : polyToVec n
      (OreExtension.C (skewDeriv α hα ω) * ofZ4SkewPoly (α := α) (hα := hα) g₂) =
      α • polyToVec n (OreExtension.C (1 + 2 * ω) * ofZ4SkewPoly (α := α) (hα := hα) g₂) := by
    funext i
    simp [polyToVec_apply, OreExtension.coeff_C_mul, hderiv, mul_assoc]
  rw [hsmul]
  exact (principalSkewCode α hα γ n g).smul_mem α hmem

private theorem isRCodeR_principalSkewCode_of_forall_row
    (α : Z4Omega) (hα : IsValidAlpha α) (γ : Z4Omega) {n : ℕ} (hn : 0 < n)
    {g : SkewPoly α hα}
    (hdvd : RightDvd g ((OreExtension.X : SkewPoly α hα) ^ n - OreExtension.C γ))
    (hg_unit : IsUnit g.leadingCoeff)
    (hrow : ∀ i : Fin (n - g.natDegree),
      polyToVec n (skewPolyGrayRev n ((OreExtension.X : SkewPoly α hα) ^ i.1 * g)) ∈
        principalSkewCode α hα γ n g) :
    IsRCodeR (principalSkewCode α hα γ n g) := by
  intro c hc
  obtain ⟨u, hu⟩ := (principalSkewCodeLinearEquiv α hα γ hn hdvd hg_unit).surjective ⟨c, hc⟩
  have hval : polyToVec n (vecToPoly (α := α) (hα := hα) u * g) = c :=
    congrArg Subtype.val hu
  have hsum_mul : vecToPoly (α := α) (hα := hα) u * g =
      ∑ i : Fin (n - g.natDegree),
        OreExtension.C (u i) * ((OreExtension.X : SkewPoly α hα) ^ i.1 * g) := by
    rw [vecToPoly_eq_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← OreExtension.C_mul_X_pow_eq_monomial, mul_assoc]
  have hc_sum : c = ∑ i : Fin (n - g.natDegree),
      u i • polyToVec n ((OreExtension.X : SkewPoly α hα) ^ i.1 * g) := by
    rw [← hval, hsum_mul, polyToVec_sum]
    refine Finset.sum_congr rfl fun i _ ↦ polyToVec_smul n (u i) _
  rw [hc_sum, grayRevVecR_sum]
  refine (principalSkewCode α hα γ n g).sum_mem fun i _ ↦ ?_
  rw [grayRevVecR_smul]
  refine (principalSkewCode α hα γ n g).smul_mem (thetaAlgHom (u i)) ?_
  have hdeg_lt : ((OreExtension.X : SkewPoly α hα) ^ i.1 * g).natDegree < n :=
    natDegree_X_pow_mul_lt (le_refl g.natDegree) i.2
  rw [grayRevVecR_eq_polyToVec α hα, vecToPoly_polyToVec_of_natDegree_lt (Or.inr hdeg_lt)]
  exact hrow i

private theorem isRCodeR_principalSkewCode_of_even_sub
    (α : Z4Omega) (hα : IsValidAlpha α) (γ : Z4Omega) {n : ℕ} (hn : 0 < n)
    {g₁ g₂ : Polynomial (ZMod 4)} (hdeg : g₂.natDegree ≤ g₁.natDegree)
    (hdvd : RightDvd (ofZ4SkewPoly (α := α) (hα := hα) g₁ + OreExtension.C ω * ofZ4SkewPoly g₂)
      ((OreExtension.X : SkewPoly α hα) ^ n - OreExtension.C γ))
    (hg_unit : IsUnit
      (ofZ4SkewPoly (α := α) (hα := hα) g₁ + OreExtension.C ω * ofZ4SkewPoly g₂).leadingCoeff)
    (hrec₁ : IsSelfReciprocalZ4 g₁)
    (hrec₂ : reciprocalPolyZ4 g₂ * Polynomial.X ^ (g₁.natDegree - g₂.natDegree) = g₂)
    (hnm : Even (n - g₁.natDegree))
    (hmem : polyToVec n
      (OreExtension.C (skewDeriv α hα ω) * ofZ4SkewPoly (α := α) (hα := hα) g₂) ∈
        principalSkewCode α hα γ n
          (ofZ4SkewPoly (α := α) (hα := hα) g₁ + OreExtension.C ω * ofZ4SkewPoly g₂)) :
    IsRCodeR (principalSkewCode α hα γ n
      (ofZ4SkewPoly (α := α) (hα := hα) g₁ + OreExtension.C ω * ofZ4SkewPoly g₂)) := by
  let g : SkewPoly α hα := ofZ4SkewPoly g₁ + OreExtension.C ω * ofZ4SkewPoly g₂
  let C := principalSkewCode α hα γ n g
  have hg_deg : g.natDegree = g₁.natDegree := natDegree_ofZ4SkewPoly_add_omega_mul_eq hdeg
  have hdg₂_deg :
      (OreExtension.C (skewDeriv α hα ω) * ofZ4SkewPoly (α := α) (hα := hα) g₂).natDegree ≤
        g₁.natDegree :=
    (natDegree_C_mul_ofZ4SkewPoly_le _ g₂).trans hdeg
  refine isRCodeR_principalSkewCode_of_forall_row α hα γ hn hdvd hg_unit fun i ↦ ?_
  have hi_lt : i.1 < n - g₁.natDegree := hg_deg ▸ i.2
  have hg_mem : polyToVec n g ∈ C :=
    polyToVec_mem_principalSkewCode α hα γ (Or.inr (by omega))
  rcases Nat.even_or_odd i.1 with hi_even | hi_odd
  · rw [skewPolyGrayRev_term_of_even_sub_of_even rfl hdeg hrec₁ hrec₂ hi_lt hnm hi_even,
      polyToVec_sub]
    refine C.sub_mem ?_ ?_
    · exact polyToVec_X_pow_mul_mem_principalSkewCode α hα γ (le_of_eq hg_deg) hg_mem (by omega)
    · exact polyToVec_X_pow_mul_mem_principalSkewCode α hα γ hdg₂_deg hmem (by omega)
  · rw [skewPolyGrayRev_term_of_even_sub_of_odd rfl hdeg hrec₁ hrec₂ hi_lt hnm hi_odd,
      polyToVec_add]
    have hi_pos : 1 ≤ i.1 := by rcases hi_odd with ⟨k, hk⟩; omega
    refine C.add_mem ?_ ?_
    · exact polyToVec_X_pow_mul_mem_principalSkewCode α hα γ (le_of_eq hg_deg) hg_mem (by omega)
    · exact polyToVec_X_pow_mul_mem_principalSkewCode α hα γ hdg₂_deg hmem (by omega)

private theorem isRCodeR_principalSkewCode_of_odd_sub
    (α : Z4Omega) (hα : IsValidAlpha α) (γ : Z4Omega) {n : ℕ} (hn : 0 < n)
    {g₁ g₂ : Polynomial (ZMod 4)} (hdeg : g₂.natDegree ≤ g₁.natDegree)
    (hdvd : RightDvd (ofZ4SkewPoly (α := α) (hα := hα) g₁ + OreExtension.C ω * ofZ4SkewPoly g₂)
      ((OreExtension.X : SkewPoly α hα) ^ n - OreExtension.C γ))
    (hg_unit : IsUnit
      (ofZ4SkewPoly (α := α) (hα := hα) g₁ + OreExtension.C ω * ofZ4SkewPoly g₂).leadingCoeff)
    (hrec₁ : IsSelfReciprocalZ4 g₁)
    (hrec₂ : reciprocalPolyZ4 g₂ * Polynomial.X ^ (g₁.natDegree - g₂.natDegree) = g₂)
    (hnm : Odd (n - g₁.natDegree))
    (hmem : polyToVec n
      (OreExtension.C (1 + 2 * ω) * ofZ4SkewPoly (α := α) (hα := hα) g₂) ∈
        principalSkewCode α hα γ n
          (ofZ4SkewPoly (α := α) (hα := hα) g₁ + OreExtension.C ω * ofZ4SkewPoly g₂)) :
    IsRCodeR (principalSkewCode α hα γ n
      (ofZ4SkewPoly (α := α) (hα := hα) g₁ + OreExtension.C ω * ofZ4SkewPoly g₂)) := by
  let g : SkewPoly α hα := ofZ4SkewPoly g₁ + OreExtension.C ω * ofZ4SkewPoly g₂
  let C := principalSkewCode α hα γ n g
  have hg_deg : g.natDegree = g₁.natDegree := natDegree_ofZ4SkewPoly_add_omega_mul_eq hdeg
  have h12_deg :
      (OreExtension.C (1 + 2 * ω) * ofZ4SkewPoly (α := α) (hα := hα) g₂).natDegree ≤
        g₁.natDegree :=
    (natDegree_C_mul_ofZ4SkewPoly_le _ g₂).trans hdeg
  have hdg₂_deg :
      (OreExtension.C (skewDeriv α hα ω) * ofZ4SkewPoly (α := α) (hα := hα) g₂).natDegree ≤
        g₁.natDegree :=
    (natDegree_C_mul_ofZ4SkewPoly_le _ g₂).trans hdeg
  have hdg₂_mem : polyToVec n
      (OreExtension.C (skewDeriv α hα ω) * ofZ4SkewPoly (α := α) (hα := hα) g₂) ∈ C :=
    skewDeriv_omega_g2_mem_of_one_add_two_omega_g2_mem α hα γ n g g₂ hmem
  refine isRCodeR_principalSkewCode_of_forall_row α hα γ hn hdvd hg_unit fun i ↦ ?_
  have hi_lt : i.1 < n - g₁.natDegree := hg_deg ▸ i.2
  have hg_mem : polyToVec n g ∈ C :=
    polyToVec_mem_principalSkewCode α hα γ (Or.inr (by omega))
  rcases Nat.even_or_odd i.1 with hi_even | hi_odd
  · rw [skewPolyGrayRev_term_of_odd_sub_of_even rfl hdeg hrec₁ hrec₂ hi_lt hnm hi_even,
      polyToVec_add]
    refine C.add_mem ?_ ?_
    · exact polyToVec_X_pow_mul_mem_principalSkewCode α hα γ (le_of_eq hg_deg) hg_mem (by omega)
    · exact polyToVec_X_pow_mul_mem_principalSkewCode α hα γ h12_deg hmem (by omega)
  · rw [skewPolyGrayRev_term_of_odd_sub_of_odd rfl hdeg hrec₁ hrec₂ hi_lt hnm hi_odd,
      polyToVec_add, polyToVec_add, polyToVec_add]
    have hi_pos : 1 ≤ i.1 := by rcases hi_odd with ⟨k, hk⟩; omega
    refine C.add_mem (C.add_mem (C.add_mem ?_ ?_) ?_) ?_
    · exact polyToVec_X_pow_mul_mem_principalSkewCode α hα γ (le_of_eq hg_deg) hg_mem (by omega)
    · exact polyToVec_X_pow_mul_mem_principalSkewCode α hα γ h12_deg hmem (by omega)
    · exact polyToVec_X_pow_mul_mem_principalSkewCode α hα γ hdg₂_deg hdg₂_mem (by omega)
    · exact polyToVec_X_pow_mul_mem_principalSkewCode α hα γ hdg₂_deg hdg₂_mem (by omega)

/-- **Theorem 5** (`\label{CREven}`, Section 4, lines 318–330):
Let $\mathfrak{C} = \langle \mathfrak{g}(x) \rangle = \langle g_1(x) + \omega g_2(x) \rangle$ be a
$(\text{\textbaro}, \mathfrak{d}, \gamma)$-constacyclic code of positive even length $n$ over
$\mathfrak{R}$, where $\mathfrak{g}(x) \mid_r (x^n - \gamma)$ has unit leading coefficient and
$g_1(x), g_2(x) \in \mathbb{Z}_4[x]$ with $\deg g_2 \le \deg g_1$. If
1. $g_1(x) = g_1^*(x)$ (`IsSelfReciprocalZ4 g₁`),
2. $g_2^*(x) x^{\deg g_1 - \deg g_2} = g_2(x)$, and
3. $\mathfrak{d}(\omega) g_2(x) \in \mathfrak{C}$ when $\deg g_1$ is even, and
   $(1 + 2\omega) g_2(x) \in \mathfrak{C}$ when $\deg g_1$ is odd,
then $\mathfrak{C}$ is an R-code over $\mathfrak{R}$. -/
theorem isRCodeR_principalSkewCode_of_even
    (α : Z4Omega) (hα : IsValidAlpha α) (γ : Z4Omega) {n : ℕ} (hn : 0 < n) (heven : Even n)
    {g₁ g₂ : Polynomial (ZMod 4)} (hdeg : g₂.natDegree ≤ g₁.natDegree)
    (hdvd : RightDvd (ofZ4SkewPoly (α := α) (hα := hα) g₁ + OreExtension.C ω * ofZ4SkewPoly g₂)
      ((OreExtension.X : SkewPoly α hα) ^ n - OreExtension.C γ))
    (hg_unit : IsUnit
      (ofZ4SkewPoly (α := α) (hα := hα) g₁ + OreExtension.C ω * ofZ4SkewPoly g₂).leadingCoeff)
    (hrec₁ : IsSelfReciprocalZ4 g₁)
    (hrec₂ : reciprocalPolyZ4 g₂ * Polynomial.X ^ (g₁.natDegree - g₂.natDegree) = g₂)
    (hcond :
      (Even g₁.natDegree →
        polyToVec n (OreExtension.C (skewDeriv α hα ω) * ofZ4SkewPoly (α := α) (hα := hα) g₂) ∈
          principalSkewCode α hα γ n
            (ofZ4SkewPoly (α := α) (hα := hα) g₁ + OreExtension.C ω * ofZ4SkewPoly g₂)) ∧
      (Odd g₁.natDegree →
        polyToVec n (OreExtension.C (1 + 2 * ω) * ofZ4SkewPoly (α := α) (hα := hα) g₂) ∈
          principalSkewCode α hα γ n
            (ofZ4SkewPoly (α := α) (hα := hα) g₁ + OreExtension.C ω * ofZ4SkewPoly g₂))) :
    IsRCodeR (principalSkewCode α hα γ n
      (ofZ4SkewPoly (α := α) (hα := hα) g₁ + OreExtension.C ω * ofZ4SkewPoly g₂)) := by
  have hm_le : g₁.natDegree ≤ n := by
    rw [← natDegree_ofZ4SkewPoly_add_omega_mul_eq (α := α) (hα := hα) hdeg]
    exact natDegree_le_of_rightDvd_X_pow_sub_C hn hdvd hg_unit
  rcases Nat.even_or_odd g₁.natDegree with hm_even | hm_odd
  · have hnm : Even (n - g₁.natDegree) := by
      rcases heven with ⟨k₁, rfl⟩; rcases hm_even with ⟨k₂, hk₂⟩
      exact ⟨k₁ - k₂, by omega⟩
    exact isRCodeR_principalSkewCode_of_even_sub α hα γ hn hdeg hdvd hg_unit
      hrec₁ hrec₂ hnm (hcond.1 hm_even)
  · have hnm : Odd (n - g₁.natDegree) := by
      rcases heven with ⟨k₁, rfl⟩; rcases hm_odd with ⟨k₂, hk₂⟩
      exact ⟨k₁ - k₂ - 1, by omega⟩
    exact isRCodeR_principalSkewCode_of_odd_sub α hα γ hn hdeg hdvd hg_unit
      hrec₁ hrec₂ hnm (hcond.2 hm_odd)

/-- **Theorem 5 (Gray image form)** (`\label{CREven}`, Section 4, lines 318–330): under the
hypotheses of Theorem 5, the Gray image $\Phi(\mathfrak{C}) \subseteq \mathbb{Z}_4^{2n}$ is an
R-code over $\mathbb{Z}_4$. -/
theorem isRCodeZ4_grayImageCode_principalSkewCode_of_even
    (α : Z4Omega) (hα : IsValidAlpha α) (γ : Z4Omega) {n : ℕ} (hn : 0 < n) (heven : Even n)
    {g₁ g₂ : Polynomial (ZMod 4)} (hdeg : g₂.natDegree ≤ g₁.natDegree)
    (hdvd : RightDvd (ofZ4SkewPoly (α := α) (hα := hα) g₁ + OreExtension.C ω * ofZ4SkewPoly g₂)
      ((OreExtension.X : SkewPoly α hα) ^ n - OreExtension.C γ))
    (hg_unit : IsUnit
      (ofZ4SkewPoly (α := α) (hα := hα) g₁ + OreExtension.C ω * ofZ4SkewPoly g₂).leadingCoeff)
    (hrec₁ : IsSelfReciprocalZ4 g₁)
    (hrec₂ : reciprocalPolyZ4 g₂ * Polynomial.X ^ (g₁.natDegree - g₂.natDegree) = g₂)
    (hcond :
      (Even g₁.natDegree →
        polyToVec n (OreExtension.C (skewDeriv α hα ω) * ofZ4SkewPoly (α := α) (hα := hα) g₂) ∈
          principalSkewCode α hα γ n
            (ofZ4SkewPoly (α := α) (hα := hα) g₁ + OreExtension.C ω * ofZ4SkewPoly g₂)) ∧
      (Odd g₁.natDegree →
        polyToVec n (OreExtension.C (1 + 2 * ω) * ofZ4SkewPoly (α := α) (hα := hα) g₂) ∈
          principalSkewCode α hα γ n
            (ofZ4SkewPoly (α := α) (hα := hα) g₁ + OreExtension.C ω * ofZ4SkewPoly g₂))) :
    IsRCodeZ4 (grayImageCode (principalSkewCode α hα γ n
      (ofZ4SkewPoly (α := α) (hα := hα) g₁ + OreExtension.C ω * ofZ4SkewPoly g₂))) :=
  (isRCodeZ4_grayImageCode_iff _).mpr
    (isRCodeR_principalSkewCode_of_even α hα γ hn heven hdeg hdvd hg_unit hrec₁ hrec₂ hcond)

/-- **Theorem 6** (`\label{CROdd}`, Section 4, lines 424–435):
Let $\mathfrak{C} = \langle \mathfrak{g}(x) \rangle = \langle g_1(x) + \omega g_2(x) \rangle$ be a
$(\text{\textbaro}, \mathfrak{d}, \gamma)$-constacyclic code of odd length $n$ over $\mathfrak{R}$,
where $\mathfrak{g}(x) \mid_r (x^n - \gamma)$ has unit leading coefficient and
$g_1(x), g_2(x) \in \mathbb{Z}_4[x]$ with $\deg g_2 \le \deg g_1$. If
1. $g_1(x) = g_1^*(x)$ (`IsSelfReciprocalZ4 g₁`),
2. $g_2^*(x) x^{\deg g_1 - \deg g_2} = g_2(x)$, and
3. $(1 + 2\omega) g_2(x) \in \mathfrak{C}$ when $\deg g_1$ is even, and
   $\mathfrak{d}(\omega) g_2(x) \in \mathfrak{C}$ when $\deg g_1$ is odd,
then $\mathfrak{C}$ is an R-code over $\mathfrak{R}$. -/
theorem isRCodeR_principalSkewCode_of_odd
    (α : Z4Omega) (hα : IsValidAlpha α) (γ : Z4Omega) {n : ℕ} (hodd : Odd n)
    {g₁ g₂ : Polynomial (ZMod 4)} (hdeg : g₂.natDegree ≤ g₁.natDegree)
    (hdvd : RightDvd (ofZ4SkewPoly (α := α) (hα := hα) g₁ + OreExtension.C ω * ofZ4SkewPoly g₂)
      ((OreExtension.X : SkewPoly α hα) ^ n - OreExtension.C γ))
    (hg_unit : IsUnit
      (ofZ4SkewPoly (α := α) (hα := hα) g₁ + OreExtension.C ω * ofZ4SkewPoly g₂).leadingCoeff)
    (hrec₁ : IsSelfReciprocalZ4 g₁)
    (hrec₂ : reciprocalPolyZ4 g₂ * Polynomial.X ^ (g₁.natDegree - g₂.natDegree) = g₂)
    (hcond :
      (Even g₁.natDegree →
        polyToVec n (OreExtension.C (1 + 2 * ω) * ofZ4SkewPoly (α := α) (hα := hα) g₂) ∈
          principalSkewCode α hα γ n
            (ofZ4SkewPoly (α := α) (hα := hα) g₁ + OreExtension.C ω * ofZ4SkewPoly g₂)) ∧
      (Odd g₁.natDegree →
        polyToVec n (OreExtension.C (skewDeriv α hα ω) * ofZ4SkewPoly (α := α) (hα := hα) g₂) ∈
          principalSkewCode α hα γ n
            (ofZ4SkewPoly (α := α) (hα := hα) g₁ + OreExtension.C ω * ofZ4SkewPoly g₂))) :
    IsRCodeR (principalSkewCode α hα γ n
      (ofZ4SkewPoly (α := α) (hα := hα) g₁ + OreExtension.C ω * ofZ4SkewPoly g₂)) := by
  have hn : 0 < n := by rcases hodd with ⟨k, rfl⟩; omega
  have hm_le : g₁.natDegree ≤ n := by
    rw [← natDegree_ofZ4SkewPoly_add_omega_mul_eq (α := α) (hα := hα) hdeg]
    exact natDegree_le_of_rightDvd_X_pow_sub_C hn hdvd hg_unit
  rcases Nat.even_or_odd g₁.natDegree with hm_even | hm_odd
  · have hnm : Odd (n - g₁.natDegree) := by
      rcases hodd with ⟨k₁, rfl⟩; rcases hm_even with ⟨k₂, hk₂⟩
      exact ⟨k₁ - k₂, by omega⟩
    exact isRCodeR_principalSkewCode_of_odd_sub α hα γ hn hdeg hdvd hg_unit
      hrec₁ hrec₂ hnm (hcond.1 hm_even)
  · have hnm : Even (n - g₁.natDegree) := by
      rcases hodd with ⟨k₁, rfl⟩; rcases hm_odd with ⟨k₂, hk₂⟩
      exact ⟨k₁ - k₂, by omega⟩
    exact isRCodeR_principalSkewCode_of_even_sub α hα γ hn hdeg hdvd hg_unit
      hrec₁ hrec₂ hnm (hcond.2 hm_odd)

/-- **Theorem 6 (Gray image form)** (`\label{CROdd}`, Section 4, lines 424–435): under the
hypotheses of Theorem 6, the Gray image $\Phi(\mathfrak{C}) \subseteq \mathbb{Z}_4^{2n}$ is an
R-code over $\mathbb{Z}_4$. -/
theorem isRCodeZ4_grayImageCode_principalSkewCode_of_odd
    (α : Z4Omega) (hα : IsValidAlpha α) (γ : Z4Omega) {n : ℕ} (hodd : Odd n)
    {g₁ g₂ : Polynomial (ZMod 4)} (hdeg : g₂.natDegree ≤ g₁.natDegree)
    (hdvd : RightDvd (ofZ4SkewPoly (α := α) (hα := hα) g₁ + OreExtension.C ω * ofZ4SkewPoly g₂)
      ((OreExtension.X : SkewPoly α hα) ^ n - OreExtension.C γ))
    (hg_unit : IsUnit
      (ofZ4SkewPoly (α := α) (hα := hα) g₁ + OreExtension.C ω * ofZ4SkewPoly g₂).leadingCoeff)
    (hrec₁ : IsSelfReciprocalZ4 g₁)
    (hrec₂ : reciprocalPolyZ4 g₂ * Polynomial.X ^ (g₁.natDegree - g₂.natDegree) = g₂)
    (hcond :
      (Even g₁.natDegree →
        polyToVec n (OreExtension.C (1 + 2 * ω) * ofZ4SkewPoly (α := α) (hα := hα) g₂) ∈
          principalSkewCode α hα γ n
            (ofZ4SkewPoly (α := α) (hα := hα) g₁ + OreExtension.C ω * ofZ4SkewPoly g₂)) ∧
      (Odd g₁.natDegree →
        polyToVec n (OreExtension.C (skewDeriv α hα ω) * ofZ4SkewPoly (α := α) (hα := hα) g₂) ∈
          principalSkewCode α hα γ n
            (ofZ4SkewPoly (α := α) (hα := hα) g₁ + OreExtension.C ω * ofZ4SkewPoly g₂))) :
    IsRCodeZ4 (grayImageCode (principalSkewCode α hα γ n
      (ofZ4SkewPoly (α := α) (hα := hα) g₁ + OreExtension.C ω * ofZ4SkewPoly g₂))) :=
  (isRCodeZ4_grayImageCode_iff _).mpr
    (isRCodeR_principalSkewCode_of_odd α hα γ hodd hdeg hdvd hg_unit hrec₁ hrec₂ hcond)

/-! ### 3. Computable verification infrastructure for Section 5 examples -/

/-- The polynomial $\sum_{i=0}^{d-1} v_i x^i \in \mathbb{Z}_4[x]$ associated to a coefficient
vector $v : \text{Fin } d \to \mathbb{Z}_4$. -/
noncomputable def vecToPolyZ4 {d : ℕ} (v : Fin d → ZMod 4) : Polynomial (ZMod 4) :=
  ∑ i : Fin d, Polynomial.monomial i.1 (v i)

private theorem polyZ4_coeff_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial (ZMod 4))
    (j : ℕ) : (∑ x ∈ s, f x).coeff j = ∑ x ∈ s, (f x).coeff j := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha _ => simp

@[simp, grind =]
theorem coeff_vecToPolyZ4 {d : ℕ} (v : Fin d → ZMod 4) (j : ℕ) :
    (vecToPolyZ4 v).coeff j = if h : j < d then v ⟨j, h⟩ else 0 := by
  unfold vecToPolyZ4
  rw [polyZ4_coeff_sum]
  split_ifs with hj
  · rw [Finset.sum_eq_single ⟨j, hj⟩]
    · simp
    · intro k _ hne
      simp [Polynomial.coeff_monomial, show k.1 ≠ j from fun heq ↦ hne (Fin.ext heq)]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  · refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp [Polynomial.coeff_monomial, show k.1 ≠ j by omega]

theorem natDegree_vecToPolyZ4_eq {d : ℕ} (v : Fin d → ZMod 4) {m : ℕ} (hm : m < d)
    (hne : v ⟨m, hm⟩ ≠ 0) (htop : ∀ j : Fin d, m < j.1 → v j = 0) :
    (vecToPolyZ4 v).natDegree = m := by
  refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero ?_)
  · by_contra! hgt
    have hne0 : vecToPolyZ4 v ≠ 0 := by
      intro h0; rw [h0, Polynomial.natDegree_zero] at hgt; omega
    have hlead : (vecToPolyZ4 v).coeff (vecToPolyZ4 v).natDegree ≠ 0 :=
      Polynomial.leadingCoeff_ne_zero.mpr hne0
    rw [coeff_vecToPolyZ4] at hlead
    split_ifs at hlead with hlt
    · exact hlead (htop ⟨_, hlt⟩ hgt)
    · exact hlead rfl
  · rw [coeff_vecToPolyZ4, dite_eq_left hm]
    exact hne

theorem isSelfReciprocalZ4_of_coeff_symm {g₁ : Polynomial (ZMod 4)} {m : ℕ}
    (hm : g₁.natDegree = m)
    (hsym : ∀ j : Fin (m + 1), g₁.coeff (m - j.1) = g₁.coeff j.1) :
    IsSelfReciprocalZ4 g₁ := by
  rw [isSelfReciprocalZ4_iff_coeff, hm]
  intro j hj
  exact hsym ⟨j, Nat.lt_succ_of_le hj⟩

theorem reciprocalPolyZ4_mul_X_pow_eq_of_coeff_symm {g₂ : Polynomial (ZMod 4)} {m : ℕ}
    (hm : g₂.natDegree ≤ m)
    (hsym : ∀ j : Fin (m + 1), g₂.coeff (m - j.1) = g₂.coeff j.1) :
    reciprocalPolyZ4 g₂ * Polynomial.X ^ (m - g₂.natDegree) = g₂ := by
  rw [reciprocalPolyZ4_mul_X_pow_eq_iff g₂ hm]
  intro j hj
  exact hsym ⟨j, Nat.lt_succ_of_le hj⟩

theorem ofZ4SkewPoly_vecToPolyZ4_add_omega_mul {α : Z4Omega} {hα : IsValidAlpha α}
    {d : ℕ} (v₁ v₂ : Fin d → ZMod 4) :
    ofZ4SkewPoly (α := α) (hα := hα) (vecToPolyZ4 v₁) +
        OreExtension.C ω * ofZ4SkewPoly (vecToPolyZ4 v₂) =
      vecToPoly (fun i : Fin d ↦ (⟨v₁ i, v₂ i⟩ : Z4Omega)) := by
  apply OreExtension.ext
  intro j
  rw [coeff_ofZ4SkewPoly_add_omega_mul, coeff_vecToPolyZ4, coeff_vecToPolyZ4, coeff_vecToPoly]
  split_ifs with hj
  · exact eq_ofZ4_add_omega_mul_ofZ4 ⟨v₁ ⟨j, hj⟩, v₂ ⟨j, hj⟩⟩
  · rfl

/-- Explicit computable coefficient formula for `vecToPoly u * vecToPoly v` in
$\mathfrak{R}[x; \text{\textbaro}, \mathfrak{d}]$. -/
theorem coeff_vecToPoly_mul_vecToPoly {α : Z4Omega} {hα : IsValidAlpha α}
    {m d : ℕ} (u : Fin m → Z4Omega) (v : Fin d → Z4Omega) (j : ℕ) :
    OreExtension.coeff
        (vecToPoly (α := α) (hα := hα) u * vecToPoly (α := α) (hα := hα) v) j =
      ∑ i : Fin m, u i *
        (if i.1 % 2 = 0 then
          if i.1 ≤ j then (if h : j - i.1 < d then v ⟨j - i.1, h⟩ else 0) else 0
        else
          if j < i.1 - 1 then 0
          else if j = i.1 - 1 then
            skewDeriv α hα (if h : 0 < d then v ⟨0, h⟩ else 0)
          else
            thetaAlgHom (if h : j - i.1 < d then v ⟨j - i.1, h⟩ else 0) +
              skewDeriv α hα (if h : j + 1 - i.1 < d then v ⟨j + 1 - i.1, h⟩ else 0)) := by
  have hsum : vecToPoly (α := α) (hα := hα) u * vecToPoly v =
      ∑ i : Fin m, u i • ((OreExtension.X : SkewPoly α hα) ^ i.1 * vecToPoly v) := by
    rw [vecToPoly_eq_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← OreExtension.C_mul_X_pow_eq_monomial, mul_assoc, OreExtension.smul_eq_C_mul]
  rw [hsum, ore_coeff_sum']
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [OreExtension.coeff_smul, smul_eq_mul]
  congr 1
  by_cases hev : i.1 % 2 = 0
  · have hi_even : Even i.1 := Nat.even_iff.mpr hev
    have hrow := skewGenMatrix_even_row α hα
      (i.1 + j + (vecToPoly (α := α) (hα := hα) v).natDegree + 1) (vecToPoly v)
      ⟨i.1, by omega⟩ hi_even ⟨j, by omega⟩
    simp only [skewGenMatrix_apply, coeff_vecToPoly] at hrow
    rw [ite_eq_left hev, hrow]
  · have hi_odd : Odd i.1 := Nat.odd_iff.mpr (by omega)
    have hrow := skewGenMatrix_odd_row α hα
      (i.1 + j + (vecToPoly (α := α) (hα := hα) v).natDegree + 1) (vecToPoly v)
      ⟨i.1, by omega⟩ hi_odd ⟨j, by omega⟩
    simp only [skewGenMatrix_apply, coeff_vecToPoly] at hrow
    rw [ite_eq_right hev, hrow]

theorem coeff_vecToPoly_mul_vecToPoly_eq_zero_of_le {α : Z4Omega} {hα : IsValidAlpha α}
    {m d : ℕ} (u : Fin m → Z4Omega) (v : Fin d → Z4Omega) {j : ℕ} (hj : m + d ≤ j + 1) :
    OreExtension.coeff
        (vecToPoly (α := α) (hα := hα) u * vecToPoly (α := α) (hα := hα) v) j = 0 := by
  rw [coeff_vecToPoly_mul_vecToPoly]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hi := i.2
  split_ifs <;> first | omega | simp [map_zero]

theorem vecToPoly_mul_vecToPoly_eq_X_pow_sub_C_of_forall_fin
    {α : Z4Omega} {hα : IsValidAlpha α} {m d n : ℕ} (hmd : m + d ≤ n + 2)
    (u : Fin m → Z4Omega) (v : Fin d → Z4Omega) (γ : Z4Omega)
    (hfin : ∀ j : Fin (n + 1),
      OreExtension.coeff
        (vecToPoly (α := α) (hα := hα) u * vecToPoly (α := α) (hα := hα) v) j.1 =
        (if j.1 = n then 1 else 0) - (if j.1 = 0 then γ else 0)) :
    vecToPoly (α := α) (hα := hα) u * vecToPoly (α := α) (hα := hα) v =
      (OreExtension.X : SkewPoly α hα) ^ n - OreExtension.C γ := by
  apply OreExtension.ext
  intro j
  by_cases hj : j < n + 1
  · rw [hfin ⟨j, hj⟩, OreExtension.coeff_sub, OreExtension.X_pow_eq_monomial,
      OreExtension.coeff_monomial, OreExtension.coeff_C]
    have h1 : (n = j) ↔ (j = n) := eq_comm
    simp only [h1]
  · rw [coeff_vecToPoly_mul_vecToPoly_eq_zero_of_le u v (by omega), OreExtension.coeff_sub,
      OreExtension.X_pow_eq_monomial, OreExtension.coeff_monomial, OreExtension.coeff_C,
      ite_eq_right (by omega), ite_eq_right (by omega), sub_zero]

theorem vecToPoly_mul_vecToPoly_eq_vecToPoly_of_forall_fin
    {α : Z4Omega} {hα : IsValidAlpha α} {m d n : ℕ} (hmd : m + d ≤ n + 1)
    (u : Fin m → Z4Omega) (v : Fin d → Z4Omega) (w : Fin n → Z4Omega)
    (hfin : ∀ j : Fin n,
      OreExtension.coeff
        (vecToPoly (α := α) (hα := hα) u * vecToPoly (α := α) (hα := hα) v) j.1 = w j) :
    vecToPoly (α := α) (hα := hα) u * vecToPoly (α := α) (hα := hα) v =
      vecToPoly (α := α) (hα := hα) w := by
  apply OreExtension.ext
  intro j
  by_cases hj : j < n
  · rw [hfin ⟨j, hj⟩, coeff_vecToPoly, dite_eq_left hj]
  · rw [coeff_vecToPoly_mul_vecToPoly_eq_zero_of_le u v (by omega),
      coeff_vecToPoly, dite_eq_right hj]

/-! ### 4. Section 5, Example 2 (lines 591–599) -/

/-- Constant-part coefficient vector of $g_1(x) = x^8 + 3x^7 + 2x^5 + 2x^4 + 2x^3 + 3x + 1$
from Section 5, Example 2 (line 594). -/
def exampleTwoG1Vec : Fin 9 → ZMod 4
  | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 3 | ⟨2, _⟩ => 0 | ⟨3, _⟩ => 2 | ⟨4, _⟩ => 2
  | ⟨5, _⟩ => 2 | ⟨6, _⟩ => 0 | ⟨7, _⟩ => 3 | ⟨8, _⟩ => 1

/-- $\omega$-part coefficient vector of $g_2(x) = 2x^7 + 2x$ from Section 5, Example 2
(line 594). -/
def exampleTwoG2Vec : Fin 9 → ZMod 4
  | ⟨1, _⟩ => 2 | ⟨7, _⟩ => 2 | _ => 0

/-- Polynomial $g_1(x) \in \mathbb{Z}_4[x]$ of Section 5, Example 2 (line 594). -/
noncomputable def exampleTwoG1 : Polynomial (ZMod 4) := vecToPolyZ4 exampleTwoG1Vec

/-- Polynomial $g_2(x) \in \mathbb{Z}_4[x]$ of Section 5, Example 2 (line 594). -/
noncomputable def exampleTwoG2 : Polynomial (ZMod 4) := vecToPolyZ4 exampleTwoG2Vec

/-- Skew generator polynomial $\mathfrak{g}(x) = g_1(x) + \omega g_2(x) =
x^8 + (2\omega + 3)x^7 + 2x^5 + 2x^4 + 2x^3 + (2\omega + 3)x + 1$ in
$\mathfrak{R}[x; \text{\textbaro}, \mathfrak{d}]$ with $\alpha = 2$ from Section 5, Example 2
(lines 594–595). -/
noncomputable def exampleTwoG : SkewPoly 2 isValidAlpha_two :=
  ofZ4SkewPoly exampleTwoG1 + OreExtension.C ω * ofZ4SkewPoly exampleTwoG2

/-- Coefficient vector of the degree-$6$ quotient
$\mathfrak{q}(x) = x^6 + (2\omega + 1)x^5 + 3x^4 + (2\omega + 1)x^3 + 3x^2 + (2\omega + 1)x + 1$
for Section 5, Example 2 (line 597). -/
def exampleTwoQVec : Fin 7 → Z4Omega
  | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 1 + 2 * ω | ⟨2, _⟩ => 3 | ⟨3, _⟩ => 1 + 2 * ω
  | ⟨4, _⟩ => 3 | ⟨5, _⟩ => 1 + 2 * ω | ⟨6, _⟩ => 1

@[simp, grind =]
theorem natDegree_exampleTwoG1 : exampleTwoG1.natDegree = 8 :=
  natDegree_vecToPolyZ4_eq exampleTwoG1Vec (by decide) (by decide) (by decide)

@[simp, grind =]
theorem natDegree_exampleTwoG2 : exampleTwoG2.natDegree = 7 :=
  natDegree_vecToPolyZ4_eq exampleTwoG2Vec (by decide) (by decide) (by decide)

@[simp, grind =]
theorem natDegree_exampleTwoG : exampleTwoG.natDegree = 8 := by
  unfold exampleTwoG
  rw [natDegree_ofZ4SkewPoly_add_omega_mul_eq (by simp), natDegree_exampleTwoG1]

theorem isUnit_leadingCoeff_exampleTwoG : IsUnit exampleTwoG.leadingCoeff := by
  rw [OreExtension.leadingCoeff_def, natDegree_exampleTwoG]
  unfold exampleTwoG
  rw [coeff_ofZ4SkewPoly_add_omega_mul, exampleTwoG1, exampleTwoG2,
    coeff_vecToPolyZ4, coeff_vecToPolyZ4]
  exact isUnit_one

/-- **Section 5, Example 2 (Right divisibility)** (line 597):
$\mathfrak{g}(x) \mid_r (x^{14} - 3)$ in $\mathfrak{R}[x; \text{\textbaro}, \mathfrak{d}]$ with
$\alpha = 2$. -/
theorem exampleTwo_rightDvd :
    RightDvd exampleTwoG
      ((OreExtension.X : SkewPoly 2 isValidAlpha_two) ^ 14 - OreExtension.C 3) := by
  refine ⟨vecToPoly exampleTwoQVec, ?_⟩
  unfold exampleTwoG exampleTwoG1 exampleTwoG2
  rw [ofZ4SkewPoly_vecToPolyZ4_add_omega_mul]
  exact (vecToPoly_mul_vecToPoly_eq_X_pow_sub_C_of_forall_fin (by decide)
    exampleTwoQVec _ 3 (by simp only [coeff_vecToPoly_mul_vecToPoly]; decide)).symm

/-- The $(\text{\textbaro}, \mathfrak{d}, 3)$-constacyclic code
$\mathfrak{C} = \langle \mathfrak{g}(x) \rangle \subseteq \mathfrak{R}^{14}$ of Section 5,
Example 2 (lines 592–598). -/
noncomputable def exampleTwoCode : Submodule Z4Omega (Fin 14 → Z4Omega) :=
  principalSkewCode 2 isValidAlpha_two 3 14 exampleTwoG

/-- **Section 5, Example 2 (Reversibility over $\mathfrak{R}$)** (line 598): `exampleTwoCode`
satisfies all hypotheses of Theorem 5 (`\label{CREven}`) and is an R-code over $\mathfrak{R}$. -/
theorem isRCodeR_exampleTwoCode : IsRCodeR exampleTwoCode := by
  have hdeg : exampleTwoG2.natDegree ≤ exampleTwoG1.natDegree := by simp
  have hrec₁ : IsSelfReciprocalZ4 exampleTwoG1 :=
    isSelfReciprocalZ4_of_coeff_symm natDegree_exampleTwoG1
      (by simp only [exampleTwoG1, coeff_vecToPolyZ4]; decide)
  have hrec₂ :
      reciprocalPolyZ4 exampleTwoG2 *
        Polynomial.X ^ (exampleTwoG1.natDegree - exampleTwoG2.natDegree) = exampleTwoG2 := by
    rw [natDegree_exampleTwoG1]
    exact reciprocalPolyZ4_mul_X_pow_eq_of_coeff_symm (by simp)
      (by simp only [exampleTwoG2, coeff_vecToPolyZ4]; decide)
  have hdg₂ :
      polyToVec 14
        (OreExtension.C (skewDeriv 2 isValidAlpha_two ω) *
          ofZ4SkewPoly (α := 2) (hα := isValidAlpha_two) exampleTwoG2) = 0 := by
    funext i
    simp only [polyToVec_apply, OreExtension.coeff_C_mul, coeff_ofZ4SkewPoly,
      exampleTwoG2, coeff_vecToPolyZ4]
    revert i; decide
  refine isRCodeR_principalSkewCode_of_even 2 isValidAlpha_two 3 (by decide) (by decide)
    hdeg exampleTwo_rightDvd isUnit_leadingCoeff_exampleTwoG hrec₁ hrec₂ ⟨fun _ ↦ ?_, fun hodd ↦ ?_⟩
  · rw [hdg₂]; exact Submodule.zero_mem _
  · rw [natDegree_exampleTwoG1] at hodd
    exact False.elim ((Nat.not_odd_iff_even.mpr (by decide)) hodd)

/-- **Section 5, Example 2 (Gray image R-code over $\mathbb{Z}_4$)** (line 598): the Gray image
$\Phi(\mathfrak{C}) \subseteq \mathbb{Z}_4^{28}$ of `exampleTwoCode` is an R-code over
$\mathbb{Z}_4$. -/
theorem isRCodeZ4_exampleTwoCode : IsRCodeZ4 (grayImageCode exampleTwoCode) :=
  (isRCodeZ4_grayImageCode_iff exampleTwoCode).mpr isRCodeR_exampleTwoCode

/-- The Gray image $\Phi(\mathfrak{C})$ of `exampleTwoCode` has cardinality
$16^{14 - 8} = 16^6 = 4^{12}$ (Section 5, Example 2, line 598). -/
theorem natCard_exampleTwoCode :
    Nat.card (grayImageCode exampleTwoCode) = 4 ^ 12 := by
  rw [natCard_grayImageCode]
  unfold exampleTwoCode
  rw [natCard_principalSkewCode 2 isValidAlpha_two 3 (by decide)
    exampleTwo_rightDvd isUnit_leadingCoeff_exampleTwoG, natDegree_exampleTwoG]
  rfl

/-! ### 5. Section 5, Example 3 (`\label{DNA codes}`) and Table 4 (`\label{Tbl2}`, lines 675–714) -/

/-- Coefficient vector of the printed degree-$10$ polynomial
$g_1(x) = x^{10} + 3x^9 + 2x^7 + 2x^5 + 2x^4 + 2x^3 + 3x + 1 \in \mathbb{Z}_4[x]$ from Section 5,
Example 3 (line 676; Table 4, line 709). -/
def exampleThreeG1Vec : Fin 11 → ZMod 4
  | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 3 | ⟨2, _⟩ => 0 | ⟨3, _⟩ => 2 | ⟨4, _⟩ => 2
  | ⟨5, _⟩ => 2 | ⟨6, _⟩ => 0 | ⟨7, _⟩ => 2 | ⟨8, _⟩ => 0 | ⟨9, _⟩ => 3 | ⟨10, _⟩ => 1

/-- Polynomial $g_1(x) \in \mathbb{Z}_4[x]$ of Section 5, Example 3 (line 676). -/
noncomputable def exampleThreeG1 : Polynomial (ZMod 4) := vecToPolyZ4 exampleThreeG1Vec

/-- Skew polynomial $\mathfrak{g}(x) = g_1(x)$ in
$\mathfrak{R}[x; \text{\textbaro}, \mathfrak{d}]$ ($\alpha = 2$) from Section 5, Example 3
(line 676). -/
noncomputable def exampleThreeG : SkewPoly 2 isValidAlpha_two :=
  ofZ4SkewPoly exampleThreeG1 + OreExtension.C ω * ofZ4SkewPoly (vecToPolyZ4 (0 : Fin 11 → ZMod 4))

/-- Coefficient vector of the degree-$8$ quotient
$\mathfrak{q}(x) = x^8 + x^7 + x^6 + 3x^5 + x^4 + x^3 + 3x^2 + 3x + 3$ such that
$\mathfrak{q}(x)\mathfrak{g}(x) = x^{18} - 1$ in Section 5, Example 3 (line 676). -/
def exampleThreeQVec : Fin 9 → Z4Omega
  | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 3 | ⟨2, _⟩ => 3 | ⟨3, _⟩ => 1 | ⟨4, _⟩ => 1
  | ⟨5, _⟩ => 3 | ⟨6, _⟩ => 1 | ⟨7, _⟩ => 1 | ⟨8, _⟩ => 1

@[simp, grind =]
theorem natDegree_exampleThreeG1 : exampleThreeG1.natDegree = 10 :=
  natDegree_vecToPolyZ4_eq exampleThreeG1Vec (by decide) (by decide) (by decide)

@[simp, grind =]
theorem natDegree_exampleThreeG : exampleThreeG.natDegree = 10 := by
  unfold exampleThreeG
  rw [natDegree_ofZ4SkewPoly_add_omega_mul_eq (by simp [vecToPolyZ4]), natDegree_exampleThreeG1]

theorem isUnit_leadingCoeff_exampleThreeG : IsUnit exampleThreeG.leadingCoeff := by
  rw [OreExtension.leadingCoeff_def, natDegree_exampleThreeG]
  unfold exampleThreeG
  rw [coeff_ofZ4SkewPoly_add_omega_mul, exampleThreeG1, coeff_vecToPolyZ4, coeff_vecToPolyZ4]
  exact isUnit_one

/-- **Section 5, Example 3 (Right divisibility)** (line 676):
$\mathfrak{g}(x) \mid_r (x^{18} - 1)$ in $\mathfrak{R}[x; \text{\textbaro}, \mathfrak{d}]$ with
$\alpha = 2$. -/
theorem exampleThree_rightDvd :
    RightDvd exampleThreeG
      ((OreExtension.X : SkewPoly 2 isValidAlpha_two) ^ 18 - OreExtension.C 1) := by
  refine ⟨vecToPoly exampleThreeQVec, ?_⟩
  unfold exampleThreeG exampleThreeG1
  rw [ofZ4SkewPoly_vecToPolyZ4_add_omega_mul]
  exact (vecToPoly_mul_vecToPoly_eq_X_pow_sub_C_of_forall_fin (by decide)
    exampleThreeQVec _ 1 (by simp only [coeff_vecToPoly_mul_vecToPoly]; decide)).symm

/-- The $(\text{\textbaro}, \mathfrak{d})$-cyclic code
$\mathfrak{C} = \langle \mathfrak{g}(x) \rangle \subseteq \mathfrak{R}^{18}$ of Section 5,
Example 3 (line 676). -/
noncomputable def exampleThreeCode : Submodule Z4Omega (Fin 18 → Z4Omega) :=
  principalSkewCode 2 isValidAlpha_two 1 18 exampleThreeG

/-- **Section 5, Example 3 (Discrepancy 1: non-self-reciprocity)** (`README.md#formalization-notes`
Item 1):
the printed degree-$10$ polynomial
$g_1(x) = x^{10} + 3x^9 + 2x^7 + 2x^5 + 2x^4 + 2x^3 + 3x + 1$
has coefficient $2$ at $x^4$ and coefficient $0$ at $x^{10 - 4} = x^6$, so
$g_1^*(x) \neq g_1(x)$. -/
theorem not_isSelfReciprocalZ4_exampleThreeG1 :
    ¬ IsSelfReciprocalZ4 exampleThreeG1 := by
  rw [isSelfReciprocalZ4_iff_coeff, natDegree_exampleThreeG1]
  intro h
  have h4 := h 4 (by decide)
  revert h4
  simp only [exampleThreeG1, coeff_vecToPolyZ4]
  decide

/-- **Section 5, Example 3 (Discrepancy 2: all-ones vector not in code)**
(`README.md#formalization-notes` Item 1):
every multiple $\mathfrak{a}(x)\mathfrak{g}(x)$ of degree $< 18$ has coordinate sum $0$ in
$\mathfrak{R}$, whereas the all-ones vector of length $18$ has coordinate sum $18 = 2 \neq 0$, so
$1 + x + \cdots + x^{17} \notin \text{exampleThreeCode}$. -/
theorem allOnesVecR_not_mem_exampleThreeCode :
    allOnesVecR 18 ∉ exampleThreeCode := by
  intro hmem
  rw [exampleThreeCode, mem_principalSkewCode_iff_exists_natDegree_lt 2 isValidAlpha_two 1
    (by decide) exampleThree_rightDvd isUnit_leadingCoeff_exampleThreeG] at hmem
  rcases hmem with ⟨a, ha_deg, hac⟩
  rw [natDegree_exampleThreeG] at ha_deg
  have ha_vec : vecToPoly (polyToVec 8 a) = a :=
    vecToPoly_polyToVec_of_natDegree_lt ha_deg
  let u : Fin 8 → Z4Omega := polyToVec 8 a
  let v : Fin 11 → Z4Omega := fun i ↦ ⟨exampleThreeG1Vec i, 0⟩
  have hG_vec : exampleThreeG = vecToPoly (α := 2) (hα := isValidAlpha_two) v := by
    unfold exampleThreeG exampleThreeG1
    exact ofZ4SkewPoly_vecToPolyZ4_add_omega_mul exampleThreeG1Vec 0
  have hmul : vecToPoly (α := 2) (hα := isValidAlpha_two) (allOnesVecR 18) =
      vecToPoly u * vecToPoly v := by
    rw [hac, ← ha_vec, hG_vec]
  have hsum_lhs :
      ∑ j : Fin 18,
        OreExtension.coeff
          (vecToPoly (α := 2) (hα := isValidAlpha_two) (allOnesVecR 18)) j.1 = 2 := by
    simp only [coeff_vecToPoly, allOnesVecR_apply]
    decide
  have hsum_rhs :
      ∑ j : Fin 18,
        OreExtension.coeff
          (vecToPoly (α := 2) (hα := isValidAlpha_two) u * vecToPoly v) j.1 = 0 := by
    simp only [coeff_vecToPoly_mul_vecToPoly]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [← Finset.mul_sum]
    suffices h0 :
        (∑ x : Fin 18,
          if i.1 % 2 = 0 then
            if i.1 ≤ x.1 then if h : x.1 - i.1 < 11 then v ⟨x.1 - i.1, h⟩ else 0 else 0
          else
            if x.1 < i.1 - 1 then 0
            else if x.1 = i.1 - 1 then
              skewDeriv 2 isValidAlpha_two (if h : 0 < 11 then v ⟨0, h⟩ else 0)
            else
              thetaAlgHom (if h : x.1 - i.1 < 11 then v ⟨x.1 - i.1, h⟩ else 0) +
                skewDeriv 2 isValidAlpha_two
                  (if h : x.1 + 1 - i.1 < 11 then v ⟨x.1 + 1 - i.1, h⟩ else 0)) = 0 by
      rw [h0, mul_zero]
    revert i; decide
  rw [hmul, hsum_rhs] at hsum_lhs
  revert hsum_lhs; decide

/-- Coefficient vector of the companion $n = 18, \alpha = 2$ generator
$\mathfrak{g}_{\mathrm{Tbl4}}(x) = x^6 + 2x^5 + 2x^4 + 3x^3 + 2x^2 + 2x + 1$ from Table 4
(`\label{Tbl2}`, line 707). -/
def exampleThreeRepairedG1Vec : Fin 7 → ZMod 4
  | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 2 | ⟨3, _⟩ => 3
  | ⟨4, _⟩ => 2 | ⟨5, _⟩ => 2 | ⟨6, _⟩ => 1

/-- Polynomial $g_1(x) = x^6 + 2x^5 + 2x^4 + 3x^3 + 2x^2 + 2x + 1 \in \mathbb{Z}_4[x]$ from
Table 4 (line 707). -/
noncomputable def exampleThreeRepairedG1 : Polynomial (ZMod 4) :=
  vecToPolyZ4 exampleThreeRepairedG1Vec

/-- Skew generator polynomial $\mathfrak{g}_{\mathrm{Tbl4}}(x) \in
\mathfrak{R}[x; \text{\textbaro}, \mathfrak{d}]$ ($\alpha = 2$) from Table 4 (line 707). -/
noncomputable def exampleThreeRepairedG : SkewPoly 2 isValidAlpha_two :=
  ofZ4SkewPoly exampleThreeRepairedG1 +
    OreExtension.C ω * ofZ4SkewPoly (vecToPolyZ4 (0 : Fin 7 → ZMod 4))

/-- Quotient vector $\mathfrak{q}(x)$ of degree $12$ such that
$\mathfrak{q}(x)\mathfrak{g}_{\mathrm{Tbl4}}(x) = x^{18} - 1$ (Table 4, line 707). -/
def exampleThreeRepairedQVec : Fin 13 → Z4Omega
  | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 2 | ⟨3, _⟩ => 3 | ⟨4, _⟩ => 2
  | ⟨5, _⟩ => 2 | ⟨6, _⟩ => 0 | ⟨7, _⟩ => 2 | ⟨8, _⟩ => 2 | ⟨9, _⟩ => 1
  | ⟨10, _⟩ => 2 | ⟨11, _⟩ => 2 | ⟨12, _⟩ => 1

/-- Multiplier vector $\mathfrak{a}(x)$ of degree $11$ such that
$\mathfrak{a}(x)\mathfrak{g}_{\mathrm{Tbl4}}(x) = 1 + x + \cdots + x^{17}$ (Table 4, line 707). -/
def exampleThreeRepairedAVec : Fin 12 → Z4Omega
  | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 3 | ⟨2, _⟩ => 1 | ⟨3, _⟩ => 2 | ⟨4, _⟩ => 0 | ⟨5, _⟩ => 2
  | ⟨6, _⟩ => 2 | ⟨7, _⟩ => 0 | ⟨8, _⟩ => 2 | ⟨9, _⟩ => 1 | ⟨10, _⟩ => 3 | ⟨11, _⟩ => 1

@[simp, grind =]
theorem natDegree_exampleThreeRepairedG1 : exampleThreeRepairedG1.natDegree = 6 :=
  natDegree_vecToPolyZ4_eq exampleThreeRepairedG1Vec (by decide) (by decide) (by decide)

theorem isUnit_leadingCoeff_exampleThreeRepairedG :
    IsUnit exampleThreeRepairedG.leadingCoeff := by
  have hdeg : exampleThreeRepairedG.natDegree = 6 := by
    unfold exampleThreeRepairedG
    rw [natDegree_ofZ4SkewPoly_add_omega_mul_eq (by simp [vecToPolyZ4]),
      natDegree_exampleThreeRepairedG1]
  rw [OreExtension.leadingCoeff_def, hdeg]
  unfold exampleThreeRepairedG
  rw [coeff_ofZ4SkewPoly_add_omega_mul, exampleThreeRepairedG1,
    coeff_vecToPolyZ4, coeff_vecToPolyZ4]
  exact isUnit_one

theorem exampleThreeRepaired_rightDvd :
    RightDvd exampleThreeRepairedG
      ((OreExtension.X : SkewPoly 2 isValidAlpha_two) ^ 18 - OreExtension.C 1) := by
  refine ⟨vecToPoly exampleThreeRepairedQVec, ?_⟩
  unfold exampleThreeRepairedG exampleThreeRepairedG1
  rw [ofZ4SkewPoly_vecToPolyZ4_add_omega_mul]
  exact (vecToPoly_mul_vecToPoly_eq_X_pow_sub_C_of_forall_fin (by decide)
    exampleThreeRepairedQVec _ 1 (by simp only [coeff_vecToPoly_mul_vecToPoly]; decide)).symm

/-- The $(\text{\textbaro}, \mathfrak{d})$-cyclic code
$\mathfrak{C}_{\mathrm{Tbl4}, 18} = \langle x^6 + 2x^5 + 2x^4 + 3x^3 + 2x^2 + 2x + 1 \rangle
\subseteq \mathfrak{R}^{18}$ from Table 4 (`\label{Tbl2}`, line 707). -/
noncomputable def exampleThreeRepairedCode : Submodule Z4Omega (Fin 18 → Z4Omega) :=
  principalSkewCode 2 isValidAlpha_two 1 18 exampleThreeRepairedG

/-- **Section 5, Example 3 / Table 4 ($n = 18$, line 707)**: the Gray image
$\Phi(\mathfrak{C}_{\mathrm{Tbl4}, 18}) \subseteq \mathbb{Z}_4^{36}$ satisfies all conditions of
Theorems 5 (`\label{CREven}`) and 7 (`\label{DNA}`) and is a DNA code over $\mathbb{Z}_4$. -/
theorem isDNACodeZ4_exampleThreeRepaired :
    IsDNACodeZ4 (grayImageCode exampleThreeRepairedCode) := by
  rw [isDNACodeZ4_grayImageCode_iff_isRCodeR_and_allOnes_mem]
  have hdeg : (vecToPolyZ4 (0 : Fin 7 → ZMod 4)).natDegree ≤
      exampleThreeRepairedG1.natDegree := by simp [vecToPolyZ4]
  have hrec₁ : IsSelfReciprocalZ4 exampleThreeRepairedG1 :=
    isSelfReciprocalZ4_of_coeff_symm natDegree_exampleThreeRepairedG1
      (by simp only [exampleThreeRepairedG1, coeff_vecToPolyZ4]; decide)
  have hrec₂ :
      reciprocalPolyZ4 (vecToPolyZ4 (0 : Fin 7 → ZMod 4)) *
        Polynomial.X ^
          (exampleThreeRepairedG1.natDegree -
            (vecToPolyZ4 (0 : Fin 7 → ZMod 4)).natDegree) =
        vecToPolyZ4 (0 : Fin 7 → ZMod 4) := by
    rw [natDegree_exampleThreeRepairedG1]
    exact reciprocalPolyZ4_mul_X_pow_eq_of_coeff_symm (by simp [vecToPolyZ4])
      (by simp only [coeff_vecToPolyZ4]; decide)
  have hdg₂ :
      polyToVec 18
        (OreExtension.C (skewDeriv 2 isValidAlpha_two ω) *
          ofZ4SkewPoly (α := 2) (hα := isValidAlpha_two)
            (vecToPolyZ4 (0 : Fin 7 → ZMod 4))) = 0 := by
    funext i
    rw [polyToVec_apply, OreExtension.coeff_C_mul, coeff_ofZ4SkewPoly, coeff_vecToPolyZ4]
    split_ifs <;> rfl
  refine ⟨isRCodeR_principalSkewCode_of_even 2 isValidAlpha_two 1 (by decide) (by decide)
    hdeg exampleThreeRepaired_rightDvd isUnit_leadingCoeff_exampleThreeRepairedG
    hrec₁ hrec₂ ⟨fun _ ↦ ?_, fun hodd ↦ ?_⟩, ?_⟩
  · rw [hdg₂]; exact Submodule.zero_mem _
  · rw [natDegree_exampleThreeRepairedG1] at hodd
    exact False.elim ((Nat.not_odd_iff_even.mpr (by decide)) hodd)
  · refine ⟨vecToPoly exampleThreeRepairedAVec, 0, ?_⟩
    rw [zero_mul, add_zero]
    unfold exampleThreeRepairedG exampleThreeRepairedG1
    rw [ofZ4SkewPoly_vecToPolyZ4_add_omega_mul]
    exact (vecToPoly_mul_vecToPoly_eq_vecToPoly_of_forall_fin (by decide)
      exampleThreeRepairedAVec _ (allOnesVecR 18)
      (by simp only [coeff_vecToPoly_mul_vecToPoly, allOnesVecR_apply]; decide)).symm

/-- Constant-part coefficient vector of $g_1(x) = x^4 + x^3 + 3x^2 + x + 1 \in \mathbb{Z}_4[x]$
from Table 4 (`\label{Tbl2}`, line 712, $n = 20, \alpha = 2$). -/
def tableFourN20G1Vec : Fin 5 → ZMod 4
  | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 3 | ⟨3, _⟩ => 1 | ⟨4, _⟩ => 1

/-- Nonzero $\omega$-part coefficient vector of $g_2(x) = 2x^3 + 2x^2 + 2x \in \mathbb{Z}_4[x]$
from Table 4 (`\label{Tbl2}`, line 712, $n = 20, \alpha = 2$). -/
def tableFourN20G2Vec : Fin 5 → ZMod 4
  | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 2 | ⟨3, _⟩ => 2 | _ => 0

/-- Polynomial $g_1(x) = x^4 + x^3 + 3x^2 + x + 1 \in \mathbb{Z}_4[x]$ from Table 4 (line 712). -/
noncomputable def tableFourN20G1 : Polynomial (ZMod 4) := vecToPolyZ4 tableFourN20G1Vec

/-- Nonzero polynomial $g_2(x) = 2x^3 + 2x^2 + 2x \in \mathbb{Z}_4[x]$ from Table 4 (line 712). -/
noncomputable def tableFourN20G2 : Polynomial (ZMod 4) := vecToPolyZ4 tableFourN20G2Vec

/-- Skew generator polynomial
$\mathfrak{g}_{20}(x) = x^4 + (2\omega + 1)x^3 + (2\omega + 3)x^2 + (2\omega + 1)x + 1 \in
\mathfrak{R}[x; \text{\textbaro}, \mathfrak{d}]$ ($\alpha = 2$) from Table 4 (line 712). -/
noncomputable def tableFourN20G : SkewPoly 2 isValidAlpha_two :=
  ofZ4SkewPoly tableFourN20G1 + OreExtension.C ω * ofZ4SkewPoly tableFourN20G2

/-- Quotient vector $\mathfrak{q}_{20}(x)$ of degree $16$ such that
$\mathfrak{q}_{20}(x)\mathfrak{g}_{20}(x) = x^{20} - 1$ in
$\mathfrak{R}[x; \text{\textbaro}, \mathfrak{d}]$ ($\alpha = 2$) (Table 4, line 712). -/
def tableFourN20QVec : Fin 17 → Z4Omega
  | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 1 + 2 * ω | ⟨2, _⟩ => 2 * ω | ⟨3, _⟩ => 0
  | ⟨4, _⟩ => 2 + 2 * ω | ⟨5, _⟩ => 1 + 2 * ω | ⟨6, _⟩ => 3 | ⟨7, _⟩ => 2
  | ⟨8, _⟩ => 0 | ⟨9, _⟩ => 2 | ⟨10, _⟩ => 1 | ⟨11, _⟩ => 3 + 2 * ω
  | ⟨12, _⟩ => 2 + 2 * ω | ⟨13, _⟩ => 0 | ⟨14, _⟩ => 2 * ω | ⟨15, _⟩ => 3 + 2 * ω
  | ⟨16, _⟩ => 1 | _ => 0

/-- Multiplier vector $\mathfrak{a}_{20}(x)$ of degree $15$ such that
$\mathfrak{a}_{20}(x)\mathfrak{g}_{20}(x) = 1 + x + \cdots + x^{19}$ in
$\mathfrak{R}[x; \text{\textbaro}, \mathfrak{d}]$ ($\alpha = 2$) (Table 4, line 712). -/
def tableFourN20AVec : Fin 16 → Z4Omega
  | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2 * ω | ⟨2, _⟩ => 2 | ⟨3, _⟩ => 2 | ⟨4, _⟩ => 2 * ω
  | ⟨5, _⟩ => 1 | ⟨6, _⟩ => 2 | ⟨7, _⟩ => 0 | ⟨8, _⟩ => 0 | ⟨9, _⟩ => 2
  | ⟨10, _⟩ => 1 | ⟨11, _⟩ => 2 + 2 * ω | ⟨12, _⟩ => 2 | ⟨13, _⟩ => 2
  | ⟨14, _⟩ => 2 + 2 * ω | ⟨15, _⟩ => 1 | _ => 0

@[simp, grind =]
theorem natDegree_tableFourN20G1 : tableFourN20G1.natDegree = 4 :=
  natDegree_vecToPolyZ4_eq tableFourN20G1Vec (by decide) (by decide) (by decide)

@[simp, grind =]
theorem natDegree_tableFourN20G2 : tableFourN20G2.natDegree = 3 :=
  natDegree_vecToPolyZ4_eq tableFourN20G2Vec (by decide) (by decide) (by decide)

theorem tableFourN20G2_ne_zero : tableFourN20G2 ≠ 0 := by
  intro h0
  have h := congrArg (fun p : Polynomial (ZMod 4) ↦ p.coeff 1) h0
  revert h
  simp only [tableFourN20G2, coeff_vecToPolyZ4, Polynomial.coeff_zero]
  decide

theorem isUnit_leadingCoeff_tableFourN20G : IsUnit tableFourN20G.leadingCoeff := by
  have hdeg : tableFourN20G.natDegree = 4 := by
    unfold tableFourN20G
    rw [natDegree_ofZ4SkewPoly_add_omega_mul_eq (by simp), natDegree_tableFourN20G1]
  rw [OreExtension.leadingCoeff_def, hdeg]
  unfold tableFourN20G
  rw [coeff_ofZ4SkewPoly_add_omega_mul, tableFourN20G1, tableFourN20G2,
    coeff_vecToPolyZ4, coeff_vecToPolyZ4]
  exact isUnit_one

theorem tableFourN20_rightDvd :
    RightDvd tableFourN20G
      ((OreExtension.X : SkewPoly 2 isValidAlpha_two) ^ 20 - OreExtension.C 1) := by
  refine ⟨vecToPoly tableFourN20QVec, ?_⟩
  unfold tableFourN20G tableFourN20G1 tableFourN20G2
  rw [ofZ4SkewPoly_vecToPolyZ4_add_omega_mul]
  exact (vecToPoly_mul_vecToPoly_eq_X_pow_sub_C_of_forall_fin (by decide)
    tableFourN20QVec _ 1 (by simp only [coeff_vecToPoly_mul_vecToPoly]; decide)).symm

/-- The $(\text{\textbaro}, \mathfrak{d})$-cyclic code
$\mathfrak{C}_{\mathrm{Tbl4}, 20} = \langle x^4 + (2\omega + 1)x^3 + (2\omega + 3)x^2 +
(2\omega + 1)x + 1 \rangle \subseteq \mathfrak{R}^{20}$ with nonzero $\omega$-part $g_2 \neq 0$
from Table 4 (`\label{Tbl2}`, line 712). -/
noncomputable def tableFourN20Code : Submodule Z4Omega (Fin 20 → Z4Omega) :=
  principalSkewCode 2 isValidAlpha_two 1 20 tableFourN20G

/-- **Section 5, Table 4 ($n = 20, \alpha = 2$, line 712, joint non-vacuity of Theorems 5 & 7 with
$g_2 \neq 0$)**: the Gray image $\Phi(\mathfrak{C}_{\mathrm{Tbl4}, 20}) \subseteq \mathbb{Z}_4^{40}$
satisfies all conditions of Theorems 5 (`\label{CREven}`) and 7 (`\label{DNA}`) with
$g_2(x) = 2x^3 + 2x^2 + 2x \neq 0$ and is a DNA code over $\mathbb{Z}_4$. -/
theorem isDNACodeZ4_tableFourN20 :
    IsDNACodeZ4 (grayImageCode tableFourN20Code) := by
  rw [isDNACodeZ4_grayImageCode_iff_isRCodeR_and_allOnes_mem]
  have hdeg : tableFourN20G2.natDegree ≤ tableFourN20G1.natDegree := by simp
  have hrec₁ : IsSelfReciprocalZ4 tableFourN20G1 :=
    isSelfReciprocalZ4_of_coeff_symm natDegree_tableFourN20G1
      (by simp only [tableFourN20G1, coeff_vecToPolyZ4]; decide)
  have hrec₂ :
      reciprocalPolyZ4 tableFourN20G2 *
        Polynomial.X ^ (tableFourN20G1.natDegree - tableFourN20G2.natDegree) =
        tableFourN20G2 := by
    rw [natDegree_tableFourN20G1]
    exact reciprocalPolyZ4_mul_X_pow_eq_of_coeff_symm (by simp)
      (by simp only [tableFourN20G2, coeff_vecToPolyZ4]; decide)
  have hdg₂ :
      polyToVec 20
        (OreExtension.C (skewDeriv 2 isValidAlpha_two ω) *
          ofZ4SkewPoly (α := 2) (hα := isValidAlpha_two) tableFourN20G2) = 0 := by
    funext i
    simp only [polyToVec_apply, OreExtension.coeff_C_mul, coeff_ofZ4SkewPoly,
      tableFourN20G2, coeff_vecToPolyZ4]
    revert i; decide
  refine ⟨isRCodeR_principalSkewCode_of_even 2 isValidAlpha_two 1 (by decide) (by decide)
    hdeg tableFourN20_rightDvd isUnit_leadingCoeff_tableFourN20G
    hrec₁ hrec₂ ⟨fun _ ↦ ?_, fun hodd ↦ ?_⟩, ?_⟩
  · rw [hdg₂]; exact Submodule.zero_mem _
  · rw [natDegree_tableFourN20G1] at hodd
    exact False.elim ((Nat.not_odd_iff_even.mpr (by decide)) hodd)
  · refine ⟨vecToPoly tableFourN20AVec, 0, ?_⟩
    rw [zero_mul, add_zero]
    unfold tableFourN20G tableFourN20G1 tableFourN20G2
    rw [ofZ4SkewPoly_vecToPolyZ4_add_omega_mul]
    exact (vecToPoly_mul_vecToPoly_eq_vecToPoly_of_forall_fin (by decide)
      tableFourN20AVec _ (allOnesVecR 20)
      (by simp only [coeff_vecToPoly_mul_vecToPoly, allOnesVecR_apply]; decide)).symm

/-! ### 6. Section 5, Example 4 (`\label{DNA construction}`, lines 805–809) -/

/-- Coefficient vector of the degree-$20$ alternating generator polynomial
$\mathfrak{g}(x) = \sum_{i=0}^{20} (-1)^i x^i \in \mathbb{Z}_4[x]$ from Section 5, Example 4
(line 806). -/
def exampleFourG1Vec : Fin 21 → ZMod 4 :=
  fun i ↦ if i.1 % 2 = 0 then 1 else 3

/-- Polynomial $g_1(x) = \sum_{i=0}^{20} (-1)^i x^i \in \mathbb{Z}_4[x]$ of Section 5, Example 4
(line 806). -/
noncomputable def exampleFourG1 : Polynomial (ZMod 4) := vecToPolyZ4 exampleFourG1Vec

/-- Skew generator polynomial $\mathfrak{g}(x) = \sum_{i=0}^{20} (-1)^i x^i \in
\mathfrak{R}[x; \text{\textbaro}, \mathfrak{d}]$ with $\alpha = 1 + 2\omega$ from Section 5,
Example 4 (line 806). -/
noncomputable def exampleFourG : SkewPoly (1 + 2 * ω) isValidAlpha_one_add_two_omega :=
  ofZ4SkewPoly exampleFourG1 +
    OreExtension.C ω * ofZ4SkewPoly (vecToPolyZ4 (0 : Fin 21 → ZMod 4))

/-- Quotient vector $\mathfrak{q}(x) = x + 1$ such that
$(x + 1)\mathfrak{g}(x) = x^{21} + 1 = x^{21} - 3$ in Section 5, Example 4 (line 806). -/
def exampleFourQVec : Fin 2 → Z4Omega
  | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 1

@[simp, grind =]
theorem natDegree_exampleFourG1 : exampleFourG1.natDegree = 20 :=
  natDegree_vecToPolyZ4_eq exampleFourG1Vec (by decide) (by decide) (by decide)

@[simp, grind =]
theorem natDegree_exampleFourG : exampleFourG.natDegree = 20 := by
  unfold exampleFourG
  rw [natDegree_ofZ4SkewPoly_add_omega_mul_eq (by simp [vecToPolyZ4]), natDegree_exampleFourG1]

theorem isUnit_leadingCoeff_exampleFourG : IsUnit exampleFourG.leadingCoeff := by
  rw [OreExtension.leadingCoeff_def, natDegree_exampleFourG]
  unfold exampleFourG
  rw [coeff_ofZ4SkewPoly_add_omega_mul, exampleFourG1, coeff_vecToPolyZ4, coeff_vecToPolyZ4]
  exact isUnit_one

/-- Factorization $(x + 1)\mathfrak{g}(x) = x^{21} - 3$ in
$\mathfrak{R}[x; \text{\textbaro}, \mathfrak{d}]$ with $\alpha = 1 + 2\omega$
(Section 5, Example 4, line 806). -/
theorem exampleFourQ_mul_exampleFourG :
    vecToPoly (α := 1 + 2 * ω) (hα := isValidAlpha_one_add_two_omega) exampleFourQVec *
        exampleFourG =
      (OreExtension.X : SkewPoly (1 + 2 * ω) isValidAlpha_one_add_two_omega) ^ 21 -
        OreExtension.C 3 := by
  unfold exampleFourG exampleFourG1
  rw [ofZ4SkewPoly_vecToPolyZ4_add_omega_mul]
  exact vecToPoly_mul_vecToPoly_eq_X_pow_sub_C_of_forall_fin (by decide)
    exampleFourQVec _ 3 (by simp only [coeff_vecToPoly_mul_vecToPoly]; decide)

/-- **Section 5, Example 4 (Right divisibility for $\gamma = 3$)** (line 806):
$\mathfrak{g}(x) \mid_r (x^{21} - 3)$ in $\mathfrak{R}[x; \text{\textbaro}, \mathfrak{d}]$ with
$\alpha = 1 + 2\omega$. -/
theorem exampleFour_rightDvd :
    RightDvd exampleFourG
      ((OreExtension.X : SkewPoly (1 + 2 * ω) isValidAlpha_one_add_two_omega) ^ 21 -
        OreExtension.C 3) :=
  ⟨vecToPoly exampleFourQVec, exampleFourQ_mul_exampleFourG.symm⟩

/-- **Section 5, Example 4 (Non-divisibility into $x^{21} - 1$)** (`README.md#formalization-notes`
Item 2):
dividing $x^{21} - 1$ on the right by $\mathfrak{g}(x)$ leaves remainder $2 \neq 0$, so
$\mathfrak{g}(x) \nmid_r (x^{21} - 1)$. -/
theorem not_exampleFour_rightDvd_sub_one :
    ¬ RightDvd exampleFourG
      ((OreExtension.X : SkewPoly (1 + 2 * ω) isValidAlpha_one_add_two_omega) ^ 21 -
        OreExtension.C 1) := by
  rintro ⟨h, hh⟩
  have hdiv1 :
      ((OreExtension.X : SkewPoly (1 + 2 * ω) isValidAlpha_one_add_two_omega) ^ 21 -
        OreExtension.C 1) =
      vecToPoly exampleFourQVec * exampleFourG + OreExtension.C 2 := by
    rw [exampleFourQ_mul_exampleFourG]
    apply OreExtension.ext
    intro j
    simp only [OreExtension.coeff_add, OreExtension.coeff_sub, OreExtension.X_pow_eq_monomial,
      OreExtension.coeff_monomial, OreExtension.coeff_C]
    split_ifs <;> decide
  have hdiv2 :
      ((OreExtension.X : SkewPoly (1 + 2 * ω) isValidAlpha_one_add_two_omega) ^ 21 -
        OreExtension.C 1) =
      h * exampleFourG + 0 := by rw [hh, add_zero]
  have hdeg2 : (OreExtension.C 2 :
      SkewPoly (1 + 2 * ω) isValidAlpha_one_add_two_omega).natDegree <
      exampleFourG.natDegree := by
    rw [natDegree_exampleFourG]
    refine Nat.lt_of_le_of_lt (OreExtension.natDegree_le_iff.mpr fun j hj ↦ ?_) (by decide : 0 < 20)
    rw [OreExtension.coeff_C, ite_eq_right (by omega)]
  have hmod1 := (OreExtension.eq_divByUnit_and_modByUnit_of_eq
    isUnit_leadingCoeff_exampleFourG hdiv1 (Or.inr hdeg2)).2
  have hmod2 := (OreExtension.eq_divByUnit_and_modByUnit_of_eq
    isUnit_leadingCoeff_exampleFourG hdiv2 (Or.inl rfl)).2
  rw [← hmod2] at hmod1
  have h0 := congrArg (fun p ↦ OreExtension.coeff p 0) hmod1
  revert h0
  simp only [OreExtension.coeff_C, ite_true, OreExtension.coeff_zero]
  decide

/-- The $(\text{\textbaro}, \mathfrak{d}, 3)$-constacyclic code
$\mathfrak{C}_1 = \langle \mathfrak{g}(x) \rangle \subseteq \mathfrak{R}^{21}$ of Section 5,
Example 4 (line 806). -/
noncomputable def exampleFourCode : Submodule Z4Omega (Fin 21 → Z4Omega) :=
  principalSkewCode (1 + 2 * ω) isValidAlpha_one_add_two_omega 3 21 exampleFourG

/-- **Section 5, Example 4 (Reversibility via Theorem 6)** (line 807): `exampleFourCode` satisfies
all conditions of Theorem 6 (`\label{CROdd}`) and its Gray image
$\Phi(\mathfrak{C}_1) \subseteq \mathbb{Z}_4^{42}$ is an R-code over $\mathbb{Z}_4$. -/
theorem isRCodeZ4_exampleFour :
    IsRCodeZ4 (grayImageCode exampleFourCode) := by
  have hdeg : (vecToPolyZ4 (0 : Fin 21 → ZMod 4)).natDegree ≤
      exampleFourG1.natDegree := by simp [vecToPolyZ4]
  have hrec₁ : IsSelfReciprocalZ4 exampleFourG1 :=
    isSelfReciprocalZ4_of_coeff_symm natDegree_exampleFourG1
      (by simp only [exampleFourG1, coeff_vecToPolyZ4]; decide)
  have hrec₂ :
      reciprocalPolyZ4 (vecToPolyZ4 (0 : Fin 21 → ZMod 4)) *
        Polynomial.X ^
          (exampleFourG1.natDegree -
            (vecToPolyZ4 (0 : Fin 21 → ZMod 4)).natDegree) =
        vecToPolyZ4 (0 : Fin 21 → ZMod 4) := by
    rw [natDegree_exampleFourG1]
    exact reciprocalPolyZ4_mul_X_pow_eq_of_coeff_symm (by simp [vecToPolyZ4])
      (by simp only [coeff_vecToPolyZ4]; decide)
  have h12 :
      polyToVec 21
        (OreExtension.C (1 + 2 * ω) *
          ofZ4SkewPoly (α := 1 + 2 * ω) (hα := isValidAlpha_one_add_two_omega)
            (vecToPolyZ4 (0 : Fin 21 → ZMod 4))) = 0 := by
    funext i
    rw [polyToVec_apply, OreExtension.coeff_C_mul, coeff_ofZ4SkewPoly, coeff_vecToPolyZ4]
    split_ifs <;> rfl
  refine isRCodeZ4_grayImageCode_principalSkewCode_of_odd
    (1 + 2 * ω) isValidAlpha_one_add_two_omega 3 (by decide) hdeg
    exampleFour_rightDvd isUnit_leadingCoeff_exampleFourG hrec₁ hrec₂
    ⟨fun _ ↦ ?_, fun hodd ↦ ?_⟩
  · rw [h12]; exact Submodule.zero_mem _
  · rw [natDegree_exampleFourG1] at hodd
    exact False.elim ((Nat.not_odd_iff_even.mpr (by decide)) hodd)

/-- **Section 5, Example 4 (Construction 2 DNA code of length $42$)** (line 808):
by Theorem 8 (`\label{DNA2}`), $\Phi(\mathfrak{C}_1) + \Phi(\mathfrak{C}_2) \subseteq
\mathbb{Z}_4^{42}$ (where $\mathfrak{C}_2 = \text{allOnesCodeR } 21$) is a DNA code of length $42$
over $\mathbb{Z}_4$. -/
theorem isDNACodeZ4_exampleFour :
    IsDNACodeZ4 (grayImageCode exampleFourCode ⊔ grayImageCode (allOnesCodeR 21)) :=
  isDNACodeZ4_grayImageCode_sup_allOnesCodeR isRCodeZ4_exampleFour

end Z4Omega

end Papers.arxiv_2412_10212
