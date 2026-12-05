module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Joaquín Bernal, Diana H.
   Bueno-Carreño, Juan Jacobo Simón, "Constructions of Abelian Codes multiplying dimension of
   cyclic codes", arXiv:2402.04295 (v1), https://arxiv.org/abs/2402.04295. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_04295.HypermatrixDistance

/-!
# Section 3 (Part 2): Strong Apparent Distance of Codes, Theorem 3.4, and Proposition 3.6

This module formalizes Definition 3.3, Theorem 3.4, Definition 3.5, Equation (3.1), and
Proposition 3.6 from Section 3 (`\label{seccion distancia aparente}`,
lines 170–203) of José Joaquín Bernal, Diana H. Bueno-Carreño, and Juan Jacobo Simón,
*"Constructions of Abelian Codes multiplying dimension of cyclic codes"* (`arXiv:2402.04295v1`):

1. **Strong apparent distance of codes and optimized roots (Definition 3.3)**:
   `strongApparentDistCodeAt1D`, `strongApparentDistCode1D`, `optimizedRoots1D`,
   `strongApparentDistCodeAt2D`, `strongApparentDistCode2D`, and `optimizedRoots2D`.
2. **Codeword-infimum characterization and Theorem 3.4**:
   `strongApparentDistCodeAt1D_eq_sInf_codewords`, `strongApparentDistCodeAt2D_eq_sInf_codewords`,
   `strongApparentDistCode1D_le_minDist1D`, and `strongApparentDistCode2D_le_minDist2D`
   ($sd^*(C) \le d(C)$).
3. **Minimum strong apparent distance (Definition 3.5, Equation (3.1), and Proposition 3.6)**:
   `minStrongApparentDistVec1D`, `minStrongApparentDistMatrix2D`,
   `strongApparentDistCodeAt1D_eq_minStrongApparentDist`,
   `strongApparentDistCodeAt2D_eq_minStrongApparentDist`,
   `strongApparentDistCode2D_eq_sSup_minStrongApparentDist`,
   `minStrongApparentDistMatrix2D_eq_of_row_eq_one`, and
   `minStrongApparentDistMatrix2D_eq_of_col_eq_one`.

## Main declarations

* `Papers.arxiv_2402_04295.strongApparentDistCodeAt1D`,
  `Papers.arxiv_2402_04295.strongApparentDistCode1D`,
  `Papers.arxiv_2402_04295.optimizedRoots1D`,
  `Papers.arxiv_2402_04295.strongApparentDistCodeAt2D`,
  `Papers.arxiv_2402_04295.strongApparentDistCode2D`,
  `Papers.arxiv_2402_04295.optimizedRoots2D`.
* `Papers.arxiv_2402_04295.strongApparentDistCodeAt1D_eq_sInf_codewords`,
  `Papers.arxiv_2402_04295.strongApparentDistCodeAt2D_eq_sInf_codewords`,
  `Papers.arxiv_2402_04295.strongApparentDistCode1D_le_minDist1D`,
  `Papers.arxiv_2402_04295.strongApparentDistCode2D_le_minDist2D`.
* `Papers.arxiv_2402_04295.minStrongApparentDistVec1D`,
  `Papers.arxiv_2402_04295.minStrongApparentDistMatrix2D`,
  `Papers.arxiv_2402_04295.strongApparentDistCode2D_eq_sSup_minStrongApparentDist`,
  `Papers.arxiv_2402_04295.minStrongApparentDistMatrix2D_eq_of_row_eq_one`,
  `Papers.arxiv_2402_04295.minStrongApparentDistMatrix2D_eq_of_col_eq_one`.

## Source correspondence

* `main.tex` (`arXiv:2402.04295v1`):
  * Definition 3.3 (`\label{apparentdistance}`, lines 172–176).
  * Section 3 (line 178): codeword-infimum identity $sd_{\hat\alpha}^*(C) =
    \min\{sd^*(M(\varphi_{\hat\alpha, c})) \mid 0 \ne c \in C\}$.
  * Theorem 3.4 (`\cite[Theorem 16]{BBCS2}`, lines 180–182): $sd^*(C) \le d(C)$.
  * Definition 3.5 & Equation (3.1) (lines 187–195): $msd(M)$ and
    $sd^*(C) = \max\{msd(M(\varphi_{\hat\alpha, e})) : \hat\alpha \in U\}$.
  * Proposition 3.6 (`\label{matrizdamvarias}`, lines 200–202).

## Formalization Notes

None.
-/

public section

open Finset

namespace Papers.arxiv_2402_04295

/-! ### Strong apparent distance of codes, optimized roots, Theorem 3.4, and Proposition 3.6 -/

section CodeStrongApparentDistance

variable {F L : Type*} [Field F] [Field L] [Algebra F L] {r r₁ r₂ : ℕ}

/-- The strong apparent distance $sd_\alpha^*(C)$ of a cyclic code $C$ in $F(r)$ with respect to
$\alpha \in U_r$ (Definition 3.3, line 173). -/
noncomputable def strongApparentDistCodeAt1D [NeZero r] (α : L) (C : CyclicIdealCode F r) : ℕ :=
  sInf ((fun e : CyclicGroupAlg F r ↦ strongApparentDistVec (coeffVec1D (dft1D α e))) ''
    {e : CyclicGroupAlg F r | e ∈ C ∧ e ≠ 0 ∧ IsIdempotentElem e})

theorem strongApparentDistCodeAt1D_def [NeZero r] (α : L) (C : CyclicIdealCode F r) :
    strongApparentDistCodeAt1D α C =
      sInf ((fun e : CyclicGroupAlg F r ↦ strongApparentDistVec (coeffVec1D (dft1D α e))) ''
        {e : CyclicGroupAlg F r | e ∈ C ∧ e ≠ 0 ∧ IsIdempotentElem e}) := (rfl)

variable (L) in
/-- The strong apparent distance $sd^*(C) = \max \{sd_\beta^*(C) \mid \beta \in U_r\}$ of a cyclic
code $C$ in $F(r)$ (Definition 3.3, line 174). -/
noncomputable def strongApparentDistCode1D [NeZero r] (C : CyclicIdealCode F r) : ℕ :=
  sSup ((fun β : L ↦ strongApparentDistCodeAt1D β C) '' {β : L | IsPrimitiveRoot β r})

variable (L) in
theorem strongApparentDistCode1D_def [NeZero r] (C : CyclicIdealCode F r) :
    strongApparentDistCode1D L C =
      sSup ((fun β : L ↦ strongApparentDistCodeAt1D β C) '' {β : L | IsPrimitiveRoot β r}) := (rfl)

variable (L) in
/-- The set of optimized roots $\mathcal{R}(C) = \{\beta \in U_r \mid sd^*(C) = sd_\beta^*(C)\}$ of
a cyclic code $C$ in $F(r)$ (Definition 3.3, line 175, and Section 4, line 240). -/
def optimizedRoots1D [NeZero r] (C : CyclicIdealCode F r) : Set L :=
  {β : L | IsPrimitiveRoot β r ∧ strongApparentDistCode1D L C = strongApparentDistCodeAt1D β C}

variable (L) in
theorem optimizedRoots1D_def [NeZero r] (C : CyclicIdealCode F r) :
    optimizedRoots1D L C =
      {β : L | IsPrimitiveRoot β r ∧
        strongApparentDistCode1D L C = strongApparentDistCodeAt1D β C} := (rfl)

@[simp, grind =] theorem mem_optimizedRoots1D_iff [NeZero r] {C : CyclicIdealCode F r} {β : L} :
    β ∈ optimizedRoots1D L C ↔
      IsPrimitiveRoot β r ∧ strongApparentDistCode1D L C = strongApparentDistCodeAt1D β C := Iff.rfl

/-- The strong apparent distance $sd_{\hat\alpha}^*(C)$ of a bivariate abelian code $C$ in
$F(r_1, r_2)$ with respect to $\hat\alpha \in U$
(Definition 3.3, line 173). -/
noncomputable def strongApparentDistCodeAt2D [NeZero r₁] [NeZero r₂] (αp : L × L)
    (C : AbelianCode F r₁ r₂) : ℕ :=
  sInf ((fun e : AbelianGroupAlg F r₁ r₂ ↦
    strongApparentDistMatrix2D (coeffMatrix2D (dft2D αp e))) ''
    {e : AbelianGroupAlg F r₁ r₂ | e ∈ C ∧ e ≠ 0 ∧ IsIdempotentElem e})

theorem strongApparentDistCodeAt2D_def [NeZero r₁] [NeZero r₂] (αp : L × L)
    (C : AbelianCode F r₁ r₂) :
    strongApparentDistCodeAt2D αp C =
      sInf ((fun e : AbelianGroupAlg F r₁ r₂ ↦
        strongApparentDistMatrix2D (coeffMatrix2D (dft2D αp e))) ''
        {e : AbelianGroupAlg F r₁ r₂ | e ∈ C ∧ e ≠ 0 ∧ IsIdempotentElem e}) := (rfl)

variable (L) in
/-- The strong apparent distance $sd^*(C) = \max \{sd_{\hat\beta}^*(C) \mid \hat\beta \in U\}$ of a
bivariate abelian code $C$ in $F(r_1, r_2)$
(Definition 3.3, line 174). -/
noncomputable def strongApparentDistCode2D [NeZero r₁] [NeZero r₂] (C : AbelianCode F r₁ r₂) : ℕ :=
  sSup ((fun βp : L × L ↦ strongApparentDistCodeAt2D βp C) ''
    {βp : L × L | IsBivariatePrimitiveRoot r₁ r₂ βp})

variable (L) in
theorem strongApparentDistCode2D_def [NeZero r₁] [NeZero r₂] (C : AbelianCode F r₁ r₂) :
    strongApparentDistCode2D L C =
      sSup ((fun βp : L × L ↦ strongApparentDistCodeAt2D βp C) ''
        {βp : L × L | IsBivariatePrimitiveRoot r₁ r₂ βp}) := (rfl)

variable (L) in
/-- The set of optimized roots $\mathcal{R}(C) = \{\hat\beta \in U \mid sd^*(C) =
sd_{\hat\beta}^*(C)\}$ of a bivariate abelian code $C$ in $F(r_1, r_2)$ (Definition 3.3). -/
def optimizedRoots2D [NeZero r₁] [NeZero r₂] (C : AbelianCode F r₁ r₂) : Set (L × L) :=
  {βp : L × L | IsBivariatePrimitiveRoot r₁ r₂ βp ∧
    strongApparentDistCode2D L C = strongApparentDistCodeAt2D βp C}

variable (L) in
theorem optimizedRoots2D_def [NeZero r₁] [NeZero r₂] (C : AbelianCode F r₁ r₂) :
    optimizedRoots2D L C =
      {βp : L × L | IsBivariatePrimitiveRoot r₁ r₂ βp ∧
        strongApparentDistCode2D L C = strongApparentDistCodeAt2D βp C} := (rfl)

@[simp, grind =] theorem mem_optimizedRoots2D_iff [NeZero r₁] [NeZero r₂]
    {C : AbelianCode F r₁ r₂} {βp : L × L} :
    βp ∈ optimizedRoots2D L C ↔
      IsBivariatePrimitiveRoot r₁ r₂ βp ∧
        strongApparentDistCode2D L C = strongApparentDistCodeAt2D βp C := Iff.rfl

theorem strongApparentDistCodeAt1D_le [NeZero r] {C : CyclicIdealCode F r} (α : L) :
    strongApparentDistCodeAt1D α C ≤ r := by
  rw [strongApparentDistCodeAt1D_def]
  rcases Set.eq_empty_or_nonempty
    {e : CyclicGroupAlg F r | e ∈ C ∧ e ≠ 0 ∧ IsIdempotentElem e} with hemp | ⟨e, he⟩
  · rw [hemp, Set.image_empty, Nat.sInf_empty]; exact Nat.zero_le _
  · exact le_trans (Nat.sInf_le ⟨e, he, rfl⟩) (strongApparentDistVec_le _)

theorem strongApparentDistCodeAt2D_le [NeZero r₁] [NeZero r₂] {C : AbelianCode F r₁ r₂}
    (αp : L × L) : strongApparentDistCodeAt2D αp C ≤ r₁ * r₂ := by
  rw [strongApparentDistCodeAt2D_def]
  rcases Set.eq_empty_or_nonempty
    {e : AbelianGroupAlg F r₁ r₂ | e ∈ C ∧ e ≠ 0 ∧ IsIdempotentElem e} with hemp | ⟨e, he⟩
  · rw [hemp, Set.image_empty, Nat.sInf_empty]; exact Nat.zero_le _
  · exact le_trans (Nat.sInf_le ⟨e, he, rfl⟩) (strongApparentDistMatrix2D_le _)

theorem bddAbove_strongApparentDistCodeAt1D [NeZero r] (C : CyclicIdealCode F r) :
    BddAbove ((fun β : L ↦ strongApparentDistCodeAt1D β C) '' {β : L | IsPrimitiveRoot β r}) :=
  ⟨r, fun _ ⟨β, _, h⟩ ↦ h ▸ strongApparentDistCodeAt1D_le β⟩

theorem bddAbove_strongApparentDistCodeAt2D [NeZero r₁] [NeZero r₂] (C : AbelianCode F r₁ r₂) :
    BddAbove ((fun βp : L × L ↦ strongApparentDistCodeAt2D βp C) ''
      {βp : L × L | IsBivariatePrimitiveRoot r₁ r₂ βp}) :=
  ⟨r₁ * r₂, fun _ ⟨βp, _, h⟩ ↦ h ▸ strongApparentDistCodeAt2D_le βp⟩

theorem strongApparentDistCodeAt1D_le_strongApparentDistCode1D [NeZero r]
    {C : CyclicIdealCode F r} {β : L} (hβ : IsPrimitiveRoot β r) :
    strongApparentDistCodeAt1D β C ≤ strongApparentDistCode1D L C :=
  le_csSup (bddAbove_strongApparentDistCodeAt1D C) ⟨β, hβ, rfl⟩

theorem strongApparentDistCodeAt2D_le_strongApparentDistCode2D [NeZero r₁] [NeZero r₂]
    {C : AbelianCode F r₁ r₂} {βp : L × L} (hβ : IsBivariatePrimitiveRoot r₁ r₂ βp) :
    strongApparentDistCodeAt2D βp C ≤ strongApparentDistCode2D L C :=
  le_csSup (bddAbove_strongApparentDistCodeAt2D C) ⟨βp, hβ, rfl⟩

theorem optimizedRoots1D_nonempty [NeZero r] (C : CyclicIdealCode F r)
    (hU : ∃ α : L, IsPrimitiveRoot α r) : (optimizedRoots1D L C).Nonempty := by
  rcases hU with ⟨α, hα⟩; rcases Nat.sSup_mem (s := (fun β : L ↦ strongApparentDistCodeAt1D β C) ''
    {β : L | IsPrimitiveRoot β r}) ⟨_, ⟨α, hα, rfl⟩⟩ (bddAbove_strongApparentDistCodeAt1D C)
    with ⟨β, hβ, hEq⟩
  exact ⟨β, hβ, hEq.symm⟩

theorem optimizedRoots2D_nonempty [NeZero r₁] [NeZero r₂] (C : AbelianCode F r₁ r₂)
    (hU : ∃ αp : L × L, IsBivariatePrimitiveRoot r₁ r₂ αp) : (optimizedRoots2D L C).Nonempty := by
  rcases hU with ⟨αp, hα⟩; rcases Nat.sSup_mem (s := (fun βp : L × L ↦
    strongApparentDistCodeAt2D βp C) '' {βp : L × L | IsBivariatePrimitiveRoot r₁ r₂ βp})
    ⟨_, ⟨αp, hα, rfl⟩⟩ (bddAbove_strongApparentDistCodeAt2D C) with ⟨βp, hβ, hEq⟩
  exact ⟨βp, hβ, hEq.symm⟩

theorem exists_mem_ne_zero_hammingWeight1D_eq_minDist1D [NeZero r]
    {C : CyclicIdealCode F r} (hC : C ≠ ⊥) :
    ∃ c ∈ C, c ≠ 0 ∧ hammingWeight1D c = minDist1D C := by
  classical
  have hE : (toLinearCode1D C).toAddSubgroup ≠ ⊥ := by
    rcases Submodule.exists_mem_ne_zero_of_ne_bot hC with ⟨c, hcC, hc0⟩
    intro hbot; apply hc0
    have hmem : coeffVec1D c ∈ (toLinearCode1D C).toAddSubgroup :=
      (mem_toLinearCode1D_iff).mpr (by rw [ofCoeffVec1D_coeffVec1D]; exact hcC)
    rw [hbot, AddSubgroup.mem_bot] at hmem; ext i; simpa [coeffVec1D_apply] using congr_fun hmem i
  obtain ⟨v, hvC, hv0, hwt⟩ :=
    Set.exists_hammingNorm_eq_hammingMinDist (E := (toLinearCode1D C).toAddSubgroup) hE
  refine ⟨ofCoeffVec1D v, mem_toLinearCode1D_iff.mp hvC, fun h0 ↦ hv0 (_root_.funext fun i ↦ by
    simpa [coeff_ofCoeffVec1D] using congr_arg (fun f : CyclicGroupAlg F r ↦ f.coeff i) h0), ?_⟩
  rw [hammingWeight1D_def, coeffVec1D_ofCoeffVec1D, minDist1D_def]; exact hwt

theorem exists_mem_ne_zero_hammingWeight2D_eq_minDist2D [NeZero r₁] [NeZero r₂]
    {C : AbelianCode F r₁ r₂} (hC : C ≠ ⊥) :
    ∃ c ∈ C, c ≠ 0 ∧ hammingWeight2D c = minDist2D C := by
  classical
  have hE : (toLinearCode2D C).toAddSubgroup ≠ ⊥ := by
    rcases Submodule.exists_mem_ne_zero_of_ne_bot hC with ⟨c, hcC, hc0⟩
    intro hbot; apply hc0
    have hmem : coeffMatrix2D c ∈ (toLinearCode2D C).toAddSubgroup :=
      (mem_toLinearCode2D_iff).mpr (by rw [ofCoeffMatrix2D_coeffMatrix2D]; exact hcC)
    rw [hbot, AddSubgroup.mem_bot] at hmem; ext p
    simpa [coeffMatrix2D_apply] using congr_fun hmem p
  obtain ⟨M, hMC, hM0, hwt⟩ :=
    Set.exists_hammingNorm_eq_hammingMinDist (E := (toLinearCode2D C).toAddSubgroup) hE
  refine ⟨ofCoeffMatrix2D M, mem_toLinearCode2D_iff.mp hMC, fun h0 ↦ hM0 (_root_.funext fun p ↦ by
    simpa [coeff_ofCoeffMatrix2D] using
      congr_arg (fun f : AbelianGroupAlg F r₁ r₂ ↦ f.coeff p) h0), ?_⟩
  rw [hammingWeight2D_def, coeffMatrix2D_ofCoeffMatrix2D, minDist2D_def]; exact hwt

variable [Fintype F]

/-- For any nonzero $c \in C$, $sd_\alpha^*(C) \le sd^*(\varphi_{\alpha, c})$
(Section 3, line 178). -/
theorem strongApparentDistCodeAt1D_le_of_mem [NeZero r] {α : L}
    (hα : IsPrimitiveRoot α r) (hcop : Nat.Coprime r (Fintype.card F))
    {C : CyclicIdealCode F r} {c : CyclicGroupAlg F r} (hc : c ∈ C) (hc0 : c ≠ 0) :
    strongApparentDistCodeAt1D α C ≤ strongApparentDistVec (coeffVec1D (dft1D α c)) := by
  obtain ⟨e, heC, he_idem, he_eval⟩ := exists_idempotent_mem_cyclic_of_mem hα hcop hc
  have he0 : e ≠ 0 := by
    intro h0; apply hc0; apply evalAtRoot1D_injective (L := L) hα hcop; ext a
    dsimp only; rw [evalAtRoot1D_zero]
    have h1 := he_eval a; rw [h0, evalAtRoot1D_zero, affordedVector1D_apply] at h1
    by_contra hne
    have hnot : a ∉ polyDefiningSet1D α c := by rw [mem_polyDefiningSet1D_iff]; exact hne
    simp [hnot] at h1
  have hsd_eq : strongApparentDistVec (coeffVec1D (dft1D α e)) =
      strongApparentDistVec (coeffVec1D (dft1D α c)) :=
    strongApparentDistVec_congr fun a ↦ by
      rw [coeffVec1D_dft1D, coeffVec1D_dft1D, he_eval a, affordedVector1D_apply]
      by_cases h0 : evalAtRoot1D c α a = 0
      · have hmem : a ∈ polyDefiningSet1D α c := mem_polyDefiningSet1D_iff.mpr h0; simp [h0, hmem]
      · have hnot : a ∉ polyDefiningSet1D α c := by rw [mem_polyDefiningSet1D_iff]; exact h0
        simp [h0, hnot]
  rw [← hsd_eq, strongApparentDistCodeAt1D_def]; exact Nat.sInf_le ⟨e, ⟨heC, he0, he_idem⟩, rfl⟩

/-- For any nonzero $c \in C$, $sd_{\hat\alpha}^*(C) \le sd^*(M(\varphi_{\hat\alpha, c}))$
(Section 3, line 178). -/
theorem strongApparentDistCodeAt2D_le_of_mem [NeZero r₁] [NeZero r₂] {αp : L × L}
    (hα : IsBivariatePrimitiveRoot r₁ r₂ αp)
    (hcop₁ : Nat.Coprime r₁ (Fintype.card F)) (hcop₂ : Nat.Coprime r₂ (Fintype.card F))
    {C : AbelianCode F r₁ r₂} {c : AbelianGroupAlg F r₁ r₂} (hc : c ∈ C) (hc0 : c ≠ 0) :
    strongApparentDistCodeAt2D αp C ≤
      strongApparentDistMatrix2D (coeffMatrix2D (dft2D αp c)) := by
  obtain ⟨e, heC, he_idem, he_eval⟩ := exists_idempotent_mem_abelian_of_mem hα hcop₁ hcop₂ hc
  have he0 : e ≠ 0 := by
    intro h0; apply hc0; apply evalAtRoot2D_injective (L := L) hα hcop₁ hcop₂; ext p
    dsimp only; rw [evalAtRoot2D_zero]
    have h1 := he_eval p; rw [h0, evalAtRoot2D_zero, affordedMatrix2D_apply] at h1
    by_contra hne
    have hnot : p ∉ polyDefiningSet2D αp c := by rw [mem_polyDefiningSet2D_iff]; exact hne
    simp [hnot] at h1
  have hsd_eq : strongApparentDistMatrix2D (coeffMatrix2D (dft2D αp e)) =
      strongApparentDistMatrix2D (coeffMatrix2D (dft2D αp c)) :=
    strongApparentDistMatrix2D_congr fun p ↦ by
      rw [coeffMatrix2D_dft2D, coeffMatrix2D_dft2D, he_eval p, affordedMatrix2D_apply]
      by_cases h0 : evalAtRoot2D c αp p = 0
      · have hmem : p ∈ polyDefiningSet2D αp c := mem_polyDefiningSet2D_iff.mpr h0; simp [h0, hmem]
      · have hnot : p ∉ polyDefiningSet2D αp c := by rw [mem_polyDefiningSet2D_iff]; exact h0
        simp [h0, hnot]
  rw [← hsd_eq, strongApparentDistCodeAt2D_def]; exact Nat.sInf_le ⟨e, ⟨heC, he0, he_idem⟩, rfl⟩

/-- **1D codeword-infimum characterization (Section 3, line 178)**:
for any cyclic code $C$ in $\mathbb{F}_q(r)$ and $\alpha \in U_r$,
$sd_\alpha^*(C) = \min\{sd^*(\varphi_{\alpha, c}) \mid 0 \ne c \in C\}$. -/
theorem strongApparentDistCodeAt1D_eq_sInf_codewords [NeZero r] {α : L}
    (hα : IsPrimitiveRoot α r) (hcop : Nat.Coprime r (Fintype.card F))
    (C : CyclicIdealCode F r) :
    strongApparentDistCodeAt1D α C =
      sInf ((fun c : CyclicGroupAlg F r ↦ strongApparentDistVec (coeffVec1D (dft1D α c))) ''
        {c : CyclicGroupAlg F r | c ∈ C ∧ c ≠ 0}) := by
  by_cases hC : C = ⊥
  · subst hC
    have h1 : {e : CyclicGroupAlg F r | e ∈ (⊥ : CyclicIdealCode F r) ∧
        e ≠ 0 ∧ IsIdempotentElem e} = ∅ := by ext e; simp +contextual
    have h2 : {c : CyclicGroupAlg F r | c ∈ (⊥ : CyclicIdealCode F r) ∧ c ≠ 0} = ∅ := by
      ext c; simp +contextual
    rw [strongApparentDistCodeAt1D_def, h1, h2, Set.image_empty]
  · obtain ⟨c₀, hc₀C, hc₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC
    obtain ⟨e₀, he₀C, he₀_idem, he₀_eval⟩ := exists_idempotent_mem_cyclic_of_mem hα hcop hc₀C
    have he₀0 : e₀ ≠ 0 := by
      intro h0; apply hc₀0; apply evalAtRoot1D_injective (L := L) hα hcop; ext a
      dsimp only; rw [evalAtRoot1D_zero]
      have h1 := he₀_eval a; rw [h0, evalAtRoot1D_zero, affordedVector1D_apply] at h1
      by_contra hne
      have hnot : a ∉ polyDefiningSet1D α c₀ := by rw [mem_polyDefiningSet1D_iff]; exact hne
      simp [hnot] at h1
    apply le_antisymm
    · refine le_csInf ⟨_, ⟨c₀, ⟨hc₀C, hc₀0⟩, rfl⟩⟩ ?_
      rintro _ ⟨c, ⟨hcC, hc0⟩, rfl⟩
      exact strongApparentDistCodeAt1D_le_of_mem hα hcop hcC hc0
    · rw [strongApparentDistCodeAt1D_def]
      refine csInf_le_csInf ⟨0, fun _ _ ↦ Nat.zero_le _⟩ ⟨_, ⟨e₀, ⟨he₀C, he₀0, he₀_idem⟩, rfl⟩⟩ ?_
      rintro _ ⟨e, ⟨heC, he0, _⟩, rfl⟩
      exact ⟨e, ⟨heC, he0⟩, rfl⟩

/-- **2D codeword-infimum characterization (Section 3, line 178)**:
for any bivariate abelian code $C$ in $\mathbb{F}_q(r_1, r_2)$ and $\hat\alpha \in U$,
$sd_{\hat\alpha}^*(C) = \min\{sd^*(M(\varphi_{\hat\alpha, c})) \mid 0 \ne c \in C\}$. -/
theorem strongApparentDistCodeAt2D_eq_sInf_codewords [NeZero r₁] [NeZero r₂] {αp : L × L}
    (hα : IsBivariatePrimitiveRoot r₁ r₂ αp)
    (hcop₁ : Nat.Coprime r₁ (Fintype.card F)) (hcop₂ : Nat.Coprime r₂ (Fintype.card F))
    (C : AbelianCode F r₁ r₂) :
    strongApparentDistCodeAt2D αp C =
      sInf ((fun c : AbelianGroupAlg F r₁ r₂ ↦
        strongApparentDistMatrix2D (coeffMatrix2D (dft2D αp c))) ''
        {c : AbelianGroupAlg F r₁ r₂ | c ∈ C ∧ c ≠ 0}) := by
  by_cases hC : C = ⊥
  · subst hC
    have h1 : {e : AbelianGroupAlg F r₁ r₂ | e ∈ (⊥ : AbelianCode F r₁ r₂) ∧
        e ≠ 0 ∧ IsIdempotentElem e} = ∅ := by ext e; simp +contextual
    have h2 : {c : AbelianGroupAlg F r₁ r₂ | c ∈ (⊥ : AbelianCode F r₁ r₂) ∧ c ≠ 0} = ∅ := by
      ext c; simp +contextual
    rw [strongApparentDistCodeAt2D_def, h1, h2, Set.image_empty]
  · obtain ⟨c₀, hc₀C, hc₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC
    obtain ⟨e₀, he₀C, he₀_idem, he₀_eval⟩ :=
      exists_idempotent_mem_abelian_of_mem hα hcop₁ hcop₂ hc₀C
    have he₀0 : e₀ ≠ 0 := by
      intro h0; apply hc₀0; apply evalAtRoot2D_injective (L := L) hα hcop₁ hcop₂; ext p
      dsimp only; rw [evalAtRoot2D_zero]
      have h1 := he₀_eval p; rw [h0, evalAtRoot2D_zero, affordedMatrix2D_apply] at h1
      by_contra hne
      have hnot : p ∉ polyDefiningSet2D αp c₀ := by rw [mem_polyDefiningSet2D_iff]; exact hne
      simp [hnot] at h1
    apply le_antisymm
    · refine le_csInf ⟨_, ⟨c₀, ⟨hc₀C, hc₀0⟩, rfl⟩⟩ ?_
      rintro _ ⟨c, ⟨hcC, hc0⟩, rfl⟩
      exact strongApparentDistCodeAt2D_le_of_mem hα hcop₁ hcop₂ hcC hc0
    · rw [strongApparentDistCodeAt2D_def]
      refine csInf_le_csInf ⟨0, fun _ _ ↦ Nat.zero_le _⟩ ⟨_, ⟨e₀, ⟨he₀C, he₀0, he₀_idem⟩, rfl⟩⟩ ?_
      rintro _ ⟨e, ⟨heC, he0, _⟩, rfl⟩
      exact ⟨e, ⟨heC, he0⟩, rfl⟩

/-- **1D Theorem 3.4 (Section 3, line 181)**:
for any cyclic code $C$ in $\mathbb{F}_q(r)$, $sd^*(C) \le d(C)$. -/
theorem strongApparentDistCode1D_le_minDist1D [NeZero r]
    (hcop : Nat.Coprime r (Fintype.card F)) (C : CyclicIdealCode F r) :
    strongApparentDistCode1D L C ≤ minDist1D C := by
  rw [strongApparentDistCode1D_def]
  rcases Set.eq_empty_or_nonempty
    ((fun β : L ↦ strongApparentDistCodeAt1D β C) '' {β : L | IsPrimitiveRoot β r}) with hemp | hne
  · simp [hemp]
  · rw [csSup_le_iff (bddAbove_strongApparentDistCodeAt1D C) hne]; rintro _ ⟨α, hα, rfl⟩; dsimp only
    by_cases hC : C = ⊥
    · subst hC
      have hemp' : {e : CyclicGroupAlg F r | e ∈ (⊥ : CyclicIdealCode F r) ∧
          e ≠ 0 ∧ IsIdempotentElem e} = ∅ := by ext e; simp +contextual
      rw [strongApparentDistCodeAt1D_def, hemp', Set.image_empty, Nat.sInf_empty]; omega
    · obtain ⟨c, hcC, hc0, hwt⟩ := exists_mem_ne_zero_hammingWeight1D_eq_minDist1D hC
      rw [← hwt]; exact le_trans (strongApparentDistCodeAt1D_le_of_mem hα hcop hcC hc0)
        (strongApparentDistVec_dft1D_le_hammingWeight1D hα c)

/-- **Theorem 3.4 (`\cite[Theorem 16]{BBCS2}`, Section 3, lines 180–182)**:
for any bivariate abelian code $C$ in $\mathbb{F}_q(r_1, r_2)$, $sd^*(C) \le d(C)$. -/
theorem strongApparentDistCode2D_le_minDist2D [NeZero r₁] [NeZero r₂]
    (hcop₁ : Nat.Coprime r₁ (Fintype.card F)) (hcop₂ : Nat.Coprime r₂ (Fintype.card F))
    (C : AbelianCode F r₁ r₂) :
    strongApparentDistCode2D L C ≤ minDist2D C := by
  rw [strongApparentDistCode2D_def]
  rcases Set.eq_empty_or_nonempty
    ((fun βp : L × L ↦ strongApparentDistCodeAt2D βp C) ''
      {βp : L × L | IsBivariatePrimitiveRoot r₁ r₂ βp}) with hemp | hne
  · simp [hemp]
  · rw [csSup_le_iff (bddAbove_strongApparentDistCodeAt2D C) hne]
    rintro _ ⟨αp, hα, rfl⟩; dsimp only
    by_cases hC : C = ⊥
    · subst hC
      have hemp' : {e : AbelianGroupAlg F r₁ r₂ | e ∈ (⊥ : AbelianCode F r₁ r₂) ∧
          e ≠ 0 ∧ IsIdempotentElem e} = ∅ := by ext e; simp +contextual
      rw [strongApparentDistCodeAt2D_def, hemp', Set.image_empty, Nat.sInf_empty]; omega
    · obtain ⟨c, hcC, hc0, hwt⟩ := exists_mem_ne_zero_hammingWeight2D_eq_minDist2D hC
      rw [← hwt]; exact le_trans (strongApparentDistCodeAt2D_le_of_mem hα hcop₁ hcop₂ hcC hc0)
        (strongApparentDistMatrix2D_dft2D_le_hammingWeight2D hα c)

/-- Minimum strong apparent distance $msd(M(D))$ of a 1D $q$-orbit vector $M(D)$. -/
noncomputable def minStrongApparentDistVec1D [NeZero r] (q : ℕ) (D : Finset (ZMod r)) : ℕ :=
  sInf ((fun D' : Finset (ZMod r) ↦ strongApparentDistVec (affordedVector1D ℕ D')) ''
    {D' : Finset (ZMod r) | IsQOrbitClosed1D q D' ∧ D ⊆ D' ∧ D' ≠ Finset.univ})

theorem minStrongApparentDistVec1D_def [NeZero r] (q : ℕ) (D : Finset (ZMod r)) :
    minStrongApparentDistVec1D q D =
      sInf ((fun D' : Finset (ZMod r) ↦ strongApparentDistVec (affordedVector1D ℕ D')) ''
        {D' : Finset (ZMod r) | IsQOrbitClosed1D q D' ∧ D ⊆ D' ∧ D' ≠ Finset.univ}) := (rfl)

/-- Minimum strong apparent distance $msd(M(D))$ of a 2D $q$-orbit matrix $M(D)$
(Definition 3.5, lines 187–190). -/
noncomputable def minStrongApparentDistMatrix2D [NeZero r₁] [NeZero r₂] (q : ℕ)
    (D : Finset (ZMod r₁ × ZMod r₂)) : ℕ :=
  sInf ((fun D' : Finset (ZMod r₁ × ZMod r₂) ↦
    strongApparentDistMatrix2D (affordedMatrix2D ℕ D')) ''
    {D' : Finset (ZMod r₁ × ZMod r₂) | IsQOrbitClosed2D q D' ∧ D ⊆ D' ∧ D' ≠ Finset.univ})

theorem minStrongApparentDistMatrix2D_def [NeZero r₁] [NeZero r₂] (q : ℕ)
    (D : Finset (ZMod r₁ × ZMod r₂)) :
    minStrongApparentDistMatrix2D q D =
      sInf ((fun D' : Finset (ZMod r₁ × ZMod r₂) ↦
        strongApparentDistMatrix2D (affordedMatrix2D ℕ D')) ''
        {D' : Finset (ZMod r₁ × ZMod r₂) |
          IsQOrbitClosed2D q D' ∧ D ⊆ D' ∧ D' ≠ Finset.univ}) := (rfl)

theorem strongApparentDistVec_affordedVector1D_eq (R S : Type*) [Zero R] [One R] [NeZero (1 : R)]
    [Zero S] [One S] [NeZero (1 : S)] [NeZero r] (D : Finset (ZMod r)) :
    strongApparentDistVec (affordedVector1D R D) =
      strongApparentDistVec (affordedVector1D S D) :=
  strongApparentDistVec_congr fun i ↦ by
    simp only [affordedVector1D_apply]; split_ifs <;> simp [one_ne_zero]

theorem strongApparentDistMatrix2D_affordedMatrix2D_eq (R S : Type*)
    [Zero R] [One R] [NeZero (1 : R)] [Zero S] [One S] [NeZero (1 : S)]
    [NeZero r₁] [NeZero r₂] (D : Finset (ZMod r₁ × ZMod r₂)) :
    strongApparentDistMatrix2D (affordedMatrix2D R D) =
      strongApparentDistMatrix2D (affordedMatrix2D S D) :=
  strongApparentDistMatrix2D_congr fun p ↦ by
    simp only [affordedMatrix2D_apply]; split_ifs <;> simp [one_ne_zero]

/-- For any cyclic code $C$ in $\mathbb{F}_q(r)$ and $\alpha \in U_r$,
$sd_\alpha^*(C) = msd(M(\mathcal{D}_\alpha(C)))$. -/
theorem strongApparentDistCodeAt1D_eq_minStrongApparentDist [NeZero r] {α : L}
    (hα : IsPrimitiveRoot α r) (hcop : Nat.Coprime r (Fintype.card F))
    (C : CyclicIdealCode F r) :
    strongApparentDistCodeAt1D α C =
      minStrongApparentDistVec1D (Fintype.card F) (definingSet1D α C) := by
  rw [strongApparentDistCodeAt1D_def, minStrongApparentDistVec1D_def]
  congr 1; ext n; constructor
  · rintro ⟨e, ⟨heC, he0, _⟩, rfl⟩
    refine ⟨polyDefiningSet1D α e, ⟨isQOrbitClosed1D_polyDefiningSet1D hα.pow_eq_one e,
      fun a ha ↦ mem_polyDefiningSet1D_iff.mpr ((mem_definingSet1D_iff.mp ha) e heC), ?_⟩, ?_⟩
    · intro huniv; apply he0; apply evalAtRoot1D_injective (L := L) hα hcop
      ext a; dsimp only; rw [evalAtRoot1D_zero]
      exact mem_polyDefiningSet1D_iff.mp (huniv ▸ Finset.mem_univ a)
    · refine strongApparentDistVec_congr fun a ↦ ?_
      rw [coeffVec1D_dft1D, affordedVector1D_apply]
      by_cases h0 : evalAtRoot1D e α a = 0
      · have hmem : a ∈ polyDefiningSet1D α e := mem_polyDefiningSet1D_iff.mpr h0; simp [h0, hmem]
      · have hnot : a ∉ polyDefiningSet1D α e := by rw [mem_polyDefiningSet1D_iff]; exact h0
        simp [h0, hnot]
  · rintro ⟨D', ⟨hD', hsub, hne_univ⟩, rfl⟩
    have heC := idempotentOfOrbitSet1D_mem_of_subset hα hcop hD' hsub
    have he_idem := isIdempotentElem_idempotentOfOrbitSet1D (F := F) hα hcop hD'
    have he0 : idempotentOfOrbitSet1D F α D' ≠ 0 := by
      intro h0; apply hne_univ; ext a; simp only [Finset.mem_univ, iff_true]
      have h1 := evalAtRoot1D_idempotentOfOrbitSet1D hα hcop hD' a
      rw [h0, evalAtRoot1D_zero, affordedVector1D_apply] at h1; by_contra hnot; simp [hnot] at h1
    refine ⟨idempotentOfOrbitSet1D F α D', ⟨heC, he0, he_idem⟩, ?_⟩
    dsimp only; rw [dft1D_idempotentOfOrbitSet1D hα hcop hD']
    exact strongApparentDistVec_affordedVector1D_eq L ℕ D'

/-- For any bivariate abelian code $C$ in $\mathbb{F}_q(r_1, r_2)$ and $\hat\alpha \in U$,
$sd_{\hat\alpha}^*(C) = msd(M(\mathcal{D}_{\hat\alpha}(C)))$
(`\cite[Theorem 18]{BBCS2}`, Section 3, line 192). -/
theorem strongApparentDistCodeAt2D_eq_minStrongApparentDist [NeZero r₁] [NeZero r₂] {αp : L × L}
    (hα : IsBivariatePrimitiveRoot r₁ r₂ αp)
    (hcop₁ : Nat.Coprime r₁ (Fintype.card F)) (hcop₂ : Nat.Coprime r₂ (Fintype.card F))
    (C : AbelianCode F r₁ r₂) :
    strongApparentDistCodeAt2D αp C =
      minStrongApparentDistMatrix2D (Fintype.card F) (definingSet2D αp C) := by
  rw [strongApparentDistCodeAt2D_def, minStrongApparentDistMatrix2D_def]
  congr 1; ext n; constructor
  · rintro ⟨e, ⟨heC, he0, _⟩, rfl⟩
    refine ⟨polyDefiningSet2D αp e,
      ⟨isQOrbitClosed2D_polyDefiningSet2D hα.fst.pow_eq_one hα.snd.pow_eq_one e,
        fun p hp ↦ mem_polyDefiningSet2D_iff.mpr ((mem_definingSet2D_iff.mp hp) e heC), ?_⟩, ?_⟩
    · intro huniv; apply he0; apply evalAtRoot2D_injective (L := L) hα hcop₁ hcop₂
      ext p; dsimp only; rw [evalAtRoot2D_zero]
      exact mem_polyDefiningSet2D_iff.mp (huniv ▸ Finset.mem_univ p)
    · refine strongApparentDistMatrix2D_congr fun p ↦ ?_
      rw [coeffMatrix2D_dft2D, affordedMatrix2D_apply]
      by_cases h0 : evalAtRoot2D e αp p = 0
      · have hmem : p ∈ polyDefiningSet2D αp e := mem_polyDefiningSet2D_iff.mpr h0; simp [h0, hmem]
      · have hnot : p ∉ polyDefiningSet2D αp e := by rw [mem_polyDefiningSet2D_iff]; exact h0
        simp [h0, hnot]
  · rintro ⟨D', ⟨hD', hsub, hne_univ⟩, rfl⟩
    have heC := idempotentOfOrbitSet2D_mem_of_subset hα hcop₁ hcop₂ hD' hsub
    have he_idem := isIdempotentElem_idempotentOfOrbitSet2D (F := F) hα hcop₁ hcop₂ hD'
    have he0 : idempotentOfOrbitSet2D F αp D' ≠ 0 := by
      intro h0; apply hne_univ; ext p; simp only [Finset.mem_univ, iff_true]
      have h1 := evalAtRoot2D_idempotentOfOrbitSet2D hα hcop₁ hcop₂ hD' p
      rw [h0, evalAtRoot2D_zero, affordedMatrix2D_apply] at h1; by_contra hnot; simp [hnot] at h1
    refine ⟨idempotentOfOrbitSet2D F αp D', ⟨heC, he0, he_idem⟩, ?_⟩
    dsimp only; rw [dft2D_idempotentOfOrbitSet2D hα hcop₁ hcop₂ hD']
    exact strongApparentDistMatrix2D_affordedMatrix2D_eq L ℕ D'

/-- **Equation (3.1) (Section 3, line 194)**:
for any bivariate abelian code $C$ in $\mathbb{F}_q(r_1, r_2)$,
$sd^*(C) = \max \{msd(M(\mathcal{D}_{\hat\alpha}(C))) \mid \hat\alpha \in U\}$. -/
theorem strongApparentDistCode2D_eq_sSup_minStrongApparentDist [NeZero r₁] [NeZero r₂]
    (hcop₁ : Nat.Coprime r₁ (Fintype.card F)) (hcop₂ : Nat.Coprime r₂ (Fintype.card F))
    (C : AbelianCode F r₁ r₂) :
    strongApparentDistCode2D L C =
      sSup ((fun αp : L × L ↦
        minStrongApparentDistMatrix2D (Fintype.card F) (definingSet2D αp C)) ''
        {αp : L × L | IsBivariatePrimitiveRoot r₁ r₂ αp}) := by
  rw [strongApparentDistCode2D_def]; congr 1; ext n
  exact ⟨fun ⟨αp, hα, h⟩ ↦ ⟨αp, hα, (strongApparentDistCodeAt2D_eq_minStrongApparentDist
    hα hcop₁ hcop₂ C).symm.trans h⟩,
    fun ⟨αp, hα, h⟩ ↦ ⟨αp, hα, (strongApparentDistCodeAt2D_eq_minStrongApparentDist
      hα hcop₁ hcop₂ C).trans h⟩⟩

/-- **Proposition 3.6 (`\label{matrizdamvarias}`, row case $k = 1$, lines 200–202)**:
let $D$ be a union of $q$-orbits with $M = M(D) \ne 0$ (i.e. $D \ne I$). If there is a row
$H_M(1, b)$ such that $sd^*(M) = (\omega_M(1) + 1) \cdot sd^*(H_M(1, b))$ and
$sd^*(H_M(1, b)) = 1$, then $msd(M) = sd^*(M)$. -/
theorem minStrongApparentDistMatrix2D_eq_of_row_eq_one [NeZero r₁] [NeZero r₂]
    {q : ℕ} {D : Finset (ZMod r₁ × ZMod r₂)}
    (hD : IsQOrbitClosed2D q D) (hne : D ≠ Finset.univ) {b : ZMod r₁}
    (hinv : strongApparentDistMatrix2D (affordedMatrix2D ℕ D) =
      (maxConsecZeroRow2D (affordedMatrix2D ℕ D) + 1) *
        strongApparentDistVec (matrixRow (affordedMatrix2D ℕ D) b))
    (hrow1 : strongApparentDistVec (matrixRow (affordedMatrix2D ℕ D) b) = 1) :
    minStrongApparentDistMatrix2D q D = strongApparentDistMatrix2D (affordedMatrix2D ℕ D) := by
  rw [minStrongApparentDistMatrix2D_def]
  have hmem : strongApparentDistMatrix2D (affordedMatrix2D ℕ D) ∈
      (fun D' : Finset (ZMod r₁ × ZMod r₂) ↦
        strongApparentDistMatrix2D (affordedMatrix2D ℕ D')) ''
      {D' : Finset (ZMod r₁ × ZMod r₂) | IsQOrbitClosed2D q D' ∧ D ⊆ D' ∧ D' ≠ Finset.univ} :=
    ⟨D, ⟨hD, Finset.Subset.refl D, hne⟩, rfl⟩
  refine le_antisymm (Nat.sInf_le hmem) ?_; rw [le_csInf_iff' ⟨_, hmem⟩]
  rintro _ ⟨D', ⟨_, hsub, hne'⟩, rfl⟩; dsimp only; rw [hinv, hrow1, mul_one]
  have hM' : affordedMatrix2D ℕ D' ≠ 0 := fun h0 ↦ hne' <| Finset.ext fun p ↦ by
    simp only [Finset.mem_univ, iff_true]
    have hp := congr_fun h0 p; rw [affordedMatrix2D_apply, Pi.zero_apply] at hp
    by_contra hnot; simp [hnot] at hp
  have hrowM' : matrixRow (affordedMatrix2D ℕ D') ≠ 0 :=
    fun h0 ↦ hM' <| _root_.funext fun ⟨i, j⟩ ↦ by
      simpa [matrixRow_apply] using congr_fun (congr_fun h0 i) j
  have heps : 1 ≤ epsMatrixRow2D (affordedMatrix2D ℕ D') := one_le_epsMatrixRow2D_of_ne_zero hM'
  have hmax : maxConsecZeroRow2D (affordedMatrix2D ℕ D) ≤
      maxConsecZeroRow2D (affordedMatrix2D ℕ D') := by
    rw [maxConsecZeroRow2D_def, maxConsecZeroRow2D_def]
    refine Finset.sup_mono_fun fun i _ ↦ ?_
    rw [consecZeroRowLen2D_def, consecZeroRowLen2D_def]
    refine consecZeroLen1D_le_of_imp_eq_zero hrowM' (fun i' hi' ↦ _root_.funext fun j ↦ ?_) i
    have hj := congr_fun hi' j
    simp only [matrixRow_apply, affordedMatrix2D_apply, Pi.zero_apply] at hj ⊢
    by_cases hmemD : (i', j) ∈ D
    · simp [hsub hmemD]
    · simp [hmemD] at hj
  calc
    maxConsecZeroRow2D (affordedMatrix2D ℕ D) + 1
      ≤ 1 * (maxConsecZeroRow2D (affordedMatrix2D ℕ D') + 1) := by
        rw [one_mul]; exact Nat.add_le_add_right hmax 1
    _ ≤ strongApparentDistMatrixVar1 (affordedMatrix2D ℕ D') := by
        rw [strongApparentDistMatrixVar1_def]; exact Nat.mul_le_mul_right _ heps
    _ ≤ strongApparentDistMatrix2D (affordedMatrix2D ℕ D') := by
        rw [strongApparentDistMatrix2D_def]; exact le_max_left _ _

/-- **Proposition 3.6 (`\label{matrizdamvarias}`, column case $k = 2$, lines 200–202)**:
let $D$ be a union of $q$-orbits with $M = M(D) \ne 0$ (i.e. $D \ne I$). If there is a column
$H_M(2, b)$ such that $sd^*(M) = (\omega_M(2) + 1) \cdot sd^*(H_M(2, b))$ and
$sd^*(H_M(2, b)) = 1$, then $msd(M) = sd^*(M)$. -/
theorem minStrongApparentDistMatrix2D_eq_of_col_eq_one [NeZero r₁] [NeZero r₂]
    {q : ℕ} {D : Finset (ZMod r₁ × ZMod r₂)}
    (hD : IsQOrbitClosed2D q D) (hne : D ≠ Finset.univ) {b : ZMod r₂}
    (hinv : strongApparentDistMatrix2D (affordedMatrix2D ℕ D) =
      (maxConsecZeroCol2D (affordedMatrix2D ℕ D) + 1) *
        strongApparentDistVec (matrixCol (affordedMatrix2D ℕ D) b))
    (hcol1 : strongApparentDistVec (matrixCol (affordedMatrix2D ℕ D) b) = 1) :
    minStrongApparentDistMatrix2D q D = strongApparentDistMatrix2D (affordedMatrix2D ℕ D) := by
  rw [minStrongApparentDistMatrix2D_def]
  have hmem : strongApparentDistMatrix2D (affordedMatrix2D ℕ D) ∈
      (fun D' : Finset (ZMod r₁ × ZMod r₂) ↦
        strongApparentDistMatrix2D (affordedMatrix2D ℕ D')) ''
      {D' : Finset (ZMod r₁ × ZMod r₂) | IsQOrbitClosed2D q D' ∧ D ⊆ D' ∧ D' ≠ Finset.univ} :=
    ⟨D, ⟨hD, Finset.Subset.refl D, hne⟩, rfl⟩
  refine le_antisymm (Nat.sInf_le hmem) ?_; rw [le_csInf_iff' ⟨_, hmem⟩]
  rintro _ ⟨D', ⟨_, hsub, hne'⟩, rfl⟩; dsimp only; rw [hinv, hcol1, mul_one]
  have hM' : affordedMatrix2D ℕ D' ≠ 0 := fun h0 ↦ hne' <| Finset.ext fun p ↦ by
    simp only [Finset.mem_univ, iff_true]
    have hp := congr_fun h0 p; rw [affordedMatrix2D_apply, Pi.zero_apply] at hp
    by_contra hnot; simp [hnot] at hp
  have hcolM' : matrixCol (affordedMatrix2D ℕ D') ≠ 0 :=
    fun h0 ↦ hM' <| _root_.funext fun ⟨i, j⟩ ↦ by
      simpa [matrixCol_apply] using congr_fun (congr_fun h0 j) i
  have heps : 1 ≤ epsMatrixCol2D (affordedMatrix2D ℕ D') := one_le_epsMatrixCol2D_of_ne_zero hM'
  have hmax : maxConsecZeroCol2D (affordedMatrix2D ℕ D) ≤
      maxConsecZeroCol2D (affordedMatrix2D ℕ D') := by
    rw [maxConsecZeroCol2D_def, maxConsecZeroCol2D_def]
    refine Finset.sup_mono_fun fun j _ ↦ ?_
    rw [consecZeroColLen2D_def, consecZeroColLen2D_def]
    refine consecZeroLen1D_le_of_imp_eq_zero hcolM' (fun j' hj' ↦ _root_.funext fun i ↦ ?_) j
    have hi := congr_fun hj' i
    simp only [matrixCol_apply, affordedMatrix2D_apply, Pi.zero_apply] at hi ⊢
    by_cases hmemD : (i, j') ∈ D
    · simp [hsub hmemD]
    · simp [hmemD] at hi
  calc
    maxConsecZeroCol2D (affordedMatrix2D ℕ D) + 1
      ≤ 1 * (maxConsecZeroCol2D (affordedMatrix2D ℕ D') + 1) := by
        rw [one_mul]; exact Nat.add_le_add_right hmax 1
    _ ≤ strongApparentDistMatrixVar2 (affordedMatrix2D ℕ D') := by
        rw [strongApparentDistMatrixVar2_def]; exact Nat.mul_le_mul_right _ heps
    _ ≤ strongApparentDistMatrix2D (affordedMatrix2D ℕ D') := by
        rw [strongApparentDistMatrix2D_def]; exact le_max_right _ _

end CodeStrongApparentDistance

end Papers.arxiv_2402_04295
