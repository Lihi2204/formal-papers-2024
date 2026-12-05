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

public import Papers.arxiv_2402_04295.GaloisDescent
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.LinearIndependent.BaseChange

/-!
# Section 2 (Part 4b): Semisimple Code Correspondence, Idempotents, and Dimension

This module formalizes the semisimple correspondence between cyclic/bivariate abelian codes,
unions of $q$-orbits, and idempotents from Section 2 (`\label{preliminares}`, lines 110–133) and
Section 3 (`\label{seccion distancia aparente}`, lines 184–195) of José Joaquín Bernal, Diana H.
Bueno-Carreño, and Juan Jacobo Simón, *"Constructions of Abelian Codes multiplying dimension of
cyclic codes"* (`arXiv:2402.04295v1`):

1. **Idempotent–$q$-orbit correspondence**:
   generating idempotents `idempotentOfOrbitSet1D` and `idempotentOfOrbitSet2D` satisfying
   $M(\varphi_{\hat\alpha, e_D}) = M(D)$ and the bijection between semisimple codes and unions
   of $q$-orbits (`definingSet1D_codeOfDefiningSet1D`, `definingSet2D_codeOfDefiningSet2D`,
   `codeOfDefiningSet1D_definingSet1D`, `codeOfDefiningSet2D_definingSet2D`).
2. **Exact dimension formulas**:
   $\dim_{\mathbb{F}_q}(C) = |\mathrm{supp}(M(\mathcal{D}_{\hat\alpha}(C)))| =
   r_1 r_2 - |\mathcal{D}_{\hat\alpha}(C)|$ (`finrank_cyclicIdealCode`, `finrank_abelianCode`).

## Main declarations

* `Papers.arxiv_2402_04295.idempotentOfOrbitSet1D`,
  `Papers.arxiv_2402_04295.idempotentOfOrbitSet2D`,
  `Papers.arxiv_2402_04295.definingSet1D_codeOfDefiningSet1D`,
  `Papers.arxiv_2402_04295.definingSet2D_codeOfDefiningSet2D`,
  `Papers.arxiv_2402_04295.codeOfDefiningSet1D_definingSet1D`,
  `Papers.arxiv_2402_04295.codeOfDefiningSet2D_definingSet2D`,
  `Papers.arxiv_2402_04295.finrank_cyclicIdealCode`,
  `Papers.arxiv_2402_04295.finrank_abelianCode`.

## Source correspondence

* `main.tex` (`arXiv:2402.04295v1`):
  * Section 2 (`\label{preliminares}`, lines 110–133): bijection between unions of $q$-orbits
    and semisimple abelian codes.
  * Section 3 (`\label{seccion distancia aparente}`, lines 184–186, 194): generating idempotents
    and exact dimension formulas.

## Formalization Notes

None.
-/

public section

open Finset

namespace Papers.arxiv_2402_04295

section SemisimpleCodeCorrespondence

variable {F L : Type*} [Field F] [Fintype F] [Field L] [Algebra F L] {r r₁ r₂ : ℕ}

variable (F) in
/-- The generating idempotent $e_D \in \mathbb{F}_q(r)$ associated to a $q$-orbit closed set
$D \subseteq \mathbb{Z}_r$ with respect to $\alpha \in U_r$, satisfying
$\varphi_{\alpha, e_D} = M(D)$. -/
noncomputable def idempotentOfOrbitSet1D [NeZero r] (α : L)
    (D : Finset (ZMod r)) : CyclicGroupAlg F r := by
  classical
  exact if h : IsPrimitiveRoot α r ∧ Nat.Coprime r (Fintype.card F) ∧
      IsQOrbitClosed1D (Fintype.card F) D then
    (exists_evalAtRoot1D_eq_of_frobenius (F := F) h.1 h.2.1 (affordedVector1D L D) (fun a ↦ by
      simp only [affordedVector1D_apply, mul_card_mem_iff_of_isQOrbitClosed1D h.2.1 h.2.2]
      split_ifs <;> simp [zero_pow Fintype.card_pos.ne'])).choose
  else 0

variable (F) in
/-- Defining equation for `idempotentOfOrbitSet1D`. -/
theorem idempotentOfOrbitSet1D_def [NeZero r] (α : L) (D : Finset (ZMod r)) :
    idempotentOfOrbitSet1D F α D = by
      classical
      exact if h : IsPrimitiveRoot α r ∧ Nat.Coprime r (Fintype.card F) ∧
          IsQOrbitClosed1D (Fintype.card F) D then
        (exists_evalAtRoot1D_eq_of_frobenius (F := F) h.1 h.2.1 (affordedVector1D L D)
          (fun a ↦ by
            simp only [affordedVector1D_apply, mul_card_mem_iff_of_isQOrbitClosed1D h.2.1 h.2.2]
            split_ifs <;> simp [zero_pow Fintype.card_pos.ne'])).choose
      else 0 := (rfl)

theorem evalAtRoot1D_idempotentOfOrbitSet1D [NeZero r] {α : L}
    (hα : IsPrimitiveRoot α r) (hcop : Nat.Coprime r (Fintype.card F))
    {D : Finset (ZMod r)} (hD : IsQOrbitClosed1D (Fintype.card F) D) (a : ZMod r) :
    evalAtRoot1D (idempotentOfOrbitSet1D F α D) α a = affordedVector1D L D a := by
  classical
  have h : IsPrimitiveRoot α r ∧ Nat.Coprime r (Fintype.card F) ∧
      IsQOrbitClosed1D (Fintype.card F) D := ⟨hα, hcop, hD⟩
  have hspec := (exists_evalAtRoot1D_eq_of_frobenius (F := F) h.1 h.2.1
    (affordedVector1D L D) (fun a ↦ by
      simp only [affordedVector1D_apply, mul_card_mem_iff_of_isQOrbitClosed1D h.2.1 h.2.2]
      split_ifs <;> simp [zero_pow Fintype.card_pos.ne'])).choose_spec.2 a
  rw [idempotentOfOrbitSet1D_def, dite_eq_left_of_eq_true (eq_true h)]
  exact hspec

theorem dft1D_idempotentOfOrbitSet1D [NeZero r] {α : L}
    (hα : IsPrimitiveRoot α r) (hcop : Nat.Coprime r (Fintype.card F))
    {D : Finset (ZMod r)} (hD : IsQOrbitClosed1D (Fintype.card F) D) :
    coeffVec1D (dft1D α (idempotentOfOrbitSet1D F α D)) = affordedVector1D L D := by
  ext a
  rw [coeffVec1D_dft1D, evalAtRoot1D_idempotentOfOrbitSet1D hα hcop hD]

theorem isIdempotentElem_idempotentOfOrbitSet1D [NeZero r] {α : L}
    (hα : IsPrimitiveRoot α r) (hcop : Nat.Coprime r (Fintype.card F))
    {D : Finset (ZMod r)} (hD : IsQOrbitClosed1D (Fintype.card F) D) :
    IsIdempotentElem (idempotentOfOrbitSet1D F α D) := by
  apply evalAtRoot1D_injective (L := L) hα hcop
  ext a
  change evalAtRoot1D (idempotentOfOrbitSet1D F α D * idempotentOfOrbitSet1D F α D) α a =
    evalAtRoot1D (idempotentOfOrbitSet1D F α D) α a
  rw [evalAtRoot1D_mul hα.pow_eq_one, evalAtRoot1D_idempotentOfOrbitSet1D hα hcop hD]
  classical
  simp only [affordedVector1D_apply]
  split_ifs <;> simp

variable (F) in
/-- The generating idempotent $e_D \in \mathbb{F}_q(r_1, r_2)$ associated to a $q$-orbit closed set
$D \subseteq I$ with respect to $\hat\alpha \in U$, satisfying
$M(\varphi_{\hat\alpha, e_D}) = M(D)$ (Section 3, lines 184–185). -/
noncomputable def idempotentOfOrbitSet2D [NeZero r₁] [NeZero r₂]
    (αp : L × L) (D : Finset (ZMod r₁ × ZMod r₂)) : AbelianGroupAlg F r₁ r₂ := by
  classical
  exact if h : IsBivariatePrimitiveRoot r₁ r₂ αp ∧
      Nat.Coprime r₁ (Fintype.card F) ∧ Nat.Coprime r₂ (Fintype.card F) ∧
      IsQOrbitClosed2D (Fintype.card F) D then
    (exists_evalAtRoot2D_eq_of_frobenius (F := F) h.1 h.2.1 h.2.2.1
      (affordedMatrix2D L D) (fun p ↦ by
        simp only [affordedMatrix2D_apply,
          mul_card_mem_iff_of_isQOrbitClosed2D h.2.1 h.2.2.1 h.2.2.2]
        split_ifs <;> simp [zero_pow Fintype.card_pos.ne'])).choose
  else 0

variable (F) in
/-- Defining equation for `idempotentOfOrbitSet2D`. -/
theorem idempotentOfOrbitSet2D_def [NeZero r₁] [NeZero r₂]
    (αp : L × L) (D : Finset (ZMod r₁ × ZMod r₂)) :
    idempotentOfOrbitSet2D F αp D = by
      classical
      exact if h : IsBivariatePrimitiveRoot r₁ r₂ αp ∧
          Nat.Coprime r₁ (Fintype.card F) ∧ Nat.Coprime r₂ (Fintype.card F) ∧
          IsQOrbitClosed2D (Fintype.card F) D then
        (exists_evalAtRoot2D_eq_of_frobenius (F := F) h.1 h.2.1 h.2.2.1
          (affordedMatrix2D L D) (fun p ↦ by
            simp only [affordedMatrix2D_apply,
              mul_card_mem_iff_of_isQOrbitClosed2D h.2.1 h.2.2.1 h.2.2.2]
            split_ifs <;> simp [zero_pow Fintype.card_pos.ne'])).choose
      else 0 := (rfl)

theorem evalAtRoot2D_idempotentOfOrbitSet2D [NeZero r₁] [NeZero r₂] {αp : L × L}
    (hα : IsBivariatePrimitiveRoot r₁ r₂ αp)
    (hcop₁ : Nat.Coprime r₁ (Fintype.card F)) (hcop₂ : Nat.Coprime r₂ (Fintype.card F))
    {D : Finset (ZMod r₁ × ZMod r₂)} (hD : IsQOrbitClosed2D (Fintype.card F) D)
    (p : ZMod r₁ × ZMod r₂) :
    evalAtRoot2D (idempotentOfOrbitSet2D F αp D) αp p = affordedMatrix2D L D p := by
  classical
  have h : IsBivariatePrimitiveRoot r₁ r₂ αp ∧
      Nat.Coprime r₁ (Fintype.card F) ∧ Nat.Coprime r₂ (Fintype.card F) ∧
      IsQOrbitClosed2D (Fintype.card F) D := ⟨hα, hcop₁, hcop₂, hD⟩
  have hspec := (exists_evalAtRoot2D_eq_of_frobenius (F := F) h.1 h.2.1 h.2.2.1
    (affordedMatrix2D L D) (fun p ↦ by
      simp only [affordedMatrix2D_apply,
        mul_card_mem_iff_of_isQOrbitClosed2D h.2.1 h.2.2.1 h.2.2.2]
      split_ifs <;> simp [zero_pow Fintype.card_pos.ne'])).choose_spec.2 p
  rw [idempotentOfOrbitSet2D_def, dite_eq_left_of_eq_true (eq_true h)]
  exact hspec

theorem dft2D_idempotentOfOrbitSet2D [NeZero r₁] [NeZero r₂] {αp : L × L}
    (hα : IsBivariatePrimitiveRoot r₁ r₂ αp)
    (hcop₁ : Nat.Coprime r₁ (Fintype.card F)) (hcop₂ : Nat.Coprime r₂ (Fintype.card F))
    {D : Finset (ZMod r₁ × ZMod r₂)} (hD : IsQOrbitClosed2D (Fintype.card F) D) :
    coeffMatrix2D (dft2D αp (idempotentOfOrbitSet2D F αp D)) = affordedMatrix2D L D := by
  ext p
  rw [coeffMatrix2D_dft2D, evalAtRoot2D_idempotentOfOrbitSet2D hα hcop₁ hcop₂ hD]

theorem isIdempotentElem_idempotentOfOrbitSet2D [NeZero r₁] [NeZero r₂] {αp : L × L}
    (hα : IsBivariatePrimitiveRoot r₁ r₂ αp)
    (hcop₁ : Nat.Coprime r₁ (Fintype.card F)) (hcop₂ : Nat.Coprime r₂ (Fintype.card F))
    {D : Finset (ZMod r₁ × ZMod r₂)} (hD : IsQOrbitClosed2D (Fintype.card F) D) :
    IsIdempotentElem (idempotentOfOrbitSet2D F αp D) := by
  apply evalAtRoot2D_injective (L := L) hα hcop₁ hcop₂
  ext p
  change evalAtRoot2D (idempotentOfOrbitSet2D F αp D * idempotentOfOrbitSet2D F αp D) αp p =
    evalAtRoot2D (idempotentOfOrbitSet2D F αp D) αp p
  rw [evalAtRoot2D_mul hα.fst.pow_eq_one hα.snd.pow_eq_one,
    evalAtRoot2D_idempotentOfOrbitSet2D hα hcop₁ hcop₂ hD]
  classical
  simp only [affordedMatrix2D_apply]
  split_ifs <;> simp

theorem idempotentOfOrbitSet1D_mem_codeOfDefiningSet1D [NeZero r] {α : L}
    (hα : IsPrimitiveRoot α r) (hcop : Nat.Coprime r (Fintype.card F))
    {D : Finset (ZMod r)} (hD : IsQOrbitClosed1D (Fintype.card F) D) :
    idempotentOfOrbitSet1D F α D ∈ codeOfDefiningSet1D F α D := by
  rw [mem_codeOfDefiningSet1D_iff hα.pow_eq_one]
  intro a ha
  rw [evalAtRoot1D_idempotentOfOrbitSet1D hα hcop hD, affordedVector1D_apply]
  simp [ha]

theorem idempotentOfOrbitSet2D_mem_codeOfDefiningSet2D [NeZero r₁] [NeZero r₂] {αp : L × L}
    (hα : IsBivariatePrimitiveRoot r₁ r₂ αp)
    (hcop₁ : Nat.Coprime r₁ (Fintype.card F)) (hcop₂ : Nat.Coprime r₂ (Fintype.card F))
    {D : Finset (ZMod r₁ × ZMod r₂)} (hD : IsQOrbitClosed2D (Fintype.card F) D) :
    idempotentOfOrbitSet2D F αp D ∈ codeOfDefiningSet2D F αp D := by
  rw [mem_codeOfDefiningSet2D_iff hα.fst.pow_eq_one hα.snd.pow_eq_one]
  intro p hp
  rw [evalAtRoot2D_idempotentOfOrbitSet2D hα hcop₁ hcop₂ hD, affordedMatrix2D_apply]
  simp [hp]

/-- Every union of $q$-cyclotomic cosets $D \subseteq \mathbb{Z}_r$ is the defining set of the
cyclic code `codeOfDefiningSet1D F α D`. -/
theorem definingSet1D_codeOfDefiningSet1D [NeZero r] {α : L}
    (hα : IsPrimitiveRoot α r) (hcop : Nat.Coprime r (Fintype.card F))
    {D : Finset (ZMod r)} (hD : IsQOrbitClosed1D (Fintype.card F) D) :
    definingSet1D α (codeOfDefiningSet1D F α D) = D := by
  ext a
  rw [mem_definingSet1D_iff]
  constructor
  · intro ha
    have he := ha (idempotentOfOrbitSet1D F α D)
      (idempotentOfOrbitSet1D_mem_codeOfDefiningSet1D hα hcop hD)
    rw [evalAtRoot1D_idempotentOfOrbitSet1D hα hcop hD, affordedVector1D_apply] at he
    by_contra hnot
    simp [hnot] at he
  · intro ha c hc
    exact ((mem_codeOfDefiningSet1D_iff hα.pow_eq_one).mp hc) a ha

/-- Every union of $q$-orbits $D \subseteq \mathbb{Z}_{r_1} \times \mathbb{Z}_{r_2}$ is the defining
set of the bivariate abelian code `codeOfDefiningSet2D F αp D` (Section 2, line 117). -/
theorem definingSet2D_codeOfDefiningSet2D [NeZero r₁] [NeZero r₂] {αp : L × L}
    (hα : IsBivariatePrimitiveRoot r₁ r₂ αp)
    (hcop₁ : Nat.Coprime r₁ (Fintype.card F)) (hcop₂ : Nat.Coprime r₂ (Fintype.card F))
    {D : Finset (ZMod r₁ × ZMod r₂)} (hD : IsQOrbitClosed2D (Fintype.card F) D) :
    definingSet2D αp (codeOfDefiningSet2D F αp D) = D := by
  ext p
  rw [mem_definingSet2D_iff]
  constructor
  · intro hp
    have he := hp (idempotentOfOrbitSet2D F αp D)
      (idempotentOfOrbitSet2D_mem_codeOfDefiningSet2D hα hcop₁ hcop₂ hD)
    rw [evalAtRoot2D_idempotentOfOrbitSet2D hα hcop₁ hcop₂ hD, affordedMatrix2D_apply] at he
    by_contra hnot
    simp [hnot] at he
  · intro hp c hc
    exact ((mem_codeOfDefiningSet2D_iff hα.fst.pow_eq_one hα.snd.pow_eq_one).mp hc) p hp

/-- For any cyclic code $C$ in $\mathbb{F}_q(r)$ and $c \in C$, there exists an idempotent
$e_c \in C$ whose DFT at $\alpha$ is $M(\mathcal{D}_\alpha(c))$. -/
theorem exists_idempotent_mem_cyclic_of_mem [NeZero r] {α : L}
    (hα : IsPrimitiveRoot α r) (hcop : Nat.Coprime r (Fintype.card F))
    {C : CyclicIdealCode F r} {c : CyclicGroupAlg F r} (hc : c ∈ C) :
    ∃ e ∈ C, IsIdempotentElem e ∧
      ∀ a : ZMod r, evalAtRoot1D e α a = affordedVector1D L (polyDefiningSet1D α c) a := by
  obtain ⟨h, _, hh⟩ := exists_evalAtRoot1D_eq_of_frobenius (F := F) hα hcop
    (fun a ↦ (evalAtRoot1D c α a)⁻¹) (fun a ↦ by
      rw [evalAtRoot1D_mul_card hα.pow_eq_one, inv_pow])
  refine ⟨h * c, C.mul_mem_left h hc, ?_, ?_⟩
  · apply evalAtRoot1D_injective (L := L) hα hcop
    ext a
    change evalAtRoot1D (h * c * (h * c)) α a = evalAtRoot1D (h * c) α a
    rw [evalAtRoot1D_mul hα.pow_eq_one, evalAtRoot1D_mul hα.pow_eq_one, hh a]
    by_cases h0 : evalAtRoot1D c α a = 0
    · simp [h0]
    · rw [inv_mul_cancel₀ h0, one_mul]
  · intro a
    rw [evalAtRoot1D_mul hα.pow_eq_one, hh a, affordedVector1D_apply]
    by_cases h0 : evalAtRoot1D c α a = 0
    · have hmem : a ∈ polyDefiningSet1D α c := mem_polyDefiningSet1D_iff.mpr h0
      simp [h0, hmem]
    · have hnot : a ∉ polyDefiningSet1D α c := by rw [mem_polyDefiningSet1D_iff]; exact h0
      rw [inv_mul_cancel₀ h0]
      simp [hnot]

/-- For any bivariate abelian code $C$ in $\mathbb{F}_q(r_1, r_2)$ and $c \in C$, there exists an
idempotent $e_c \in C$ whose DFT at $\hat\alpha$ is $M(\mathcal{D}_{\hat\alpha}(c))$. -/
theorem exists_idempotent_mem_abelian_of_mem [NeZero r₁] [NeZero r₂] {αp : L × L}
    (hα : IsBivariatePrimitiveRoot r₁ r₂ αp)
    (hcop₁ : Nat.Coprime r₁ (Fintype.card F)) (hcop₂ : Nat.Coprime r₂ (Fintype.card F))
    {C : AbelianCode F r₁ r₂} {c : AbelianGroupAlg F r₁ r₂} (hc : c ∈ C) :
    ∃ e ∈ C, IsIdempotentElem e ∧
      ∀ p : ZMod r₁ × ZMod r₂,
        evalAtRoot2D e αp p = affordedMatrix2D L (polyDefiningSet2D αp c) p := by
  obtain ⟨h, _, hh⟩ := exists_evalAtRoot2D_eq_of_frobenius (F := F) hα hcop₁ hcop₂
    (fun p ↦ (evalAtRoot2D c αp p)⁻¹) (fun p ↦ by
      rw [evalAtRoot2D_mul_card hα.fst.pow_eq_one hα.snd.pow_eq_one, inv_pow])
  refine ⟨h * c, C.mul_mem_left h hc, ?_, ?_⟩
  · apply evalAtRoot2D_injective (L := L) hα hcop₁ hcop₂
    ext p
    change evalAtRoot2D (h * c * (h * c)) αp p = evalAtRoot2D (h * c) αp p
    rw [evalAtRoot2D_mul hα.fst.pow_eq_one hα.snd.pow_eq_one,
      evalAtRoot2D_mul hα.fst.pow_eq_one hα.snd.pow_eq_one, hh p]
    by_cases h0 : evalAtRoot2D c αp p = 0
    · simp [h0]
    · rw [inv_mul_cancel₀ h0, one_mul]
  · intro p
    rw [evalAtRoot2D_mul hα.fst.pow_eq_one hα.snd.pow_eq_one, hh p, affordedMatrix2D_apply]
    by_cases h0 : evalAtRoot2D c αp p = 0
    · have hmem : p ∈ polyDefiningSet2D αp c := mem_polyDefiningSet2D_iff.mpr h0
      simp [h0, hmem]
    · have hnot : p ∉ polyDefiningSet2D αp c := by rw [mem_polyDefiningSet2D_iff]; exact h0
      rw [inv_mul_cancel₀ h0]
      simp [hnot]

/-- In the semisimple case, every cyclic code $C$ in $\mathbb{F}_q(r)$ is uniquely determined by its
defining set $\mathcal{D}_\alpha(C)$. -/
theorem codeOfDefiningSet1D_definingSet1D [NeZero r] {α : L}
    (hα : IsPrimitiveRoot α r) (hcop : Nat.Coprime r (Fintype.card F))
    (C : CyclicIdealCode F r) :
    codeOfDefiningSet1D F α (definingSet1D α C) = C := by
  classical
  apply le_antisymm
  · intro f hf
    rw [mem_codeOfDefiningSet1D_iff hα.pow_eq_one] at hf
    have hex : ∀ S : Finset (ZMod r), S ⊆ Finset.univ \ definingSet1D α C →
        ∃ e ∈ C, ∀ a ∈ S, evalAtRoot1D e α a = 1 := by
      intro S
      induction S using Finset.induction_on with
      | empty => exact fun _ ↦ ⟨0, C.zero_mem, fun a ha ↦ absurd ha (Finset.notMem_empty a)⟩
      | @insert a S haS ih =>
        intro hSS
        obtain ⟨e₁, he₁C, he₁⟩ := ih (Finset.Subset.trans (Finset.subset_insert a S) hSS)
        have ha_not : a ∉ definingSet1D α C :=
          (Finset.mem_sdiff.mp (hSS (Finset.mem_insert_self a S))).2
        rw [mem_definingSet1D_iff] at ha_not
        push Not at ha_not
        rcases ha_not with ⟨c, hcC, hca⟩
        obtain ⟨e₂, he₂C, _, he₂⟩ := exists_idempotent_mem_cyclic_of_mem hα hcop hcC
        refine ⟨e₁ + e₂ - e₁ * e₂,
          C.sub_mem (C.add_mem he₁C he₂C) (C.mul_mem_left e₁ he₂C), ?_⟩
        intro b hb
        rw [sub_eq_add_neg, ← neg_one_smul F (e₁ * e₂), evalAtRoot1D_add, evalAtRoot1D_add,
          evalAtRoot1D_smul, evalAtRoot1D_mul hα.pow_eq_one, map_neg, map_one]
        rcases Finset.mem_insert.mp hb with rfl | hbS
        · have hnot : b ∉ polyDefiningSet1D α c := by
            rw [mem_polyDefiningSet1D_iff]; exact hca
          have h2 : evalAtRoot1D e₂ α b = 1 := by
            rw [he₂ b, affordedVector1D_apply]; simp [hnot]
          rw [h2]; ring
        · have h1 : evalAtRoot1D e₁ α b = 1 := he₁ b hbS
          rw [h1]; ring
    obtain ⟨e, heC, he1⟩ := hex (Finset.univ \ definingSet1D α C) (Finset.Subset.refl _)
    have hfe : f * e = f := by
      apply evalAtRoot1D_injective (L := L) hα hcop
      ext a
      change evalAtRoot1D (f * e) α a = evalAtRoot1D f α a
      rw [evalAtRoot1D_mul hα.pow_eq_one]
      by_cases ha : a ∈ definingSet1D α C
      · rw [hf a ha, zero_mul]
      · rw [he1 a (Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩), mul_one]
    rw [← hfe]
    exact C.mul_mem_left f heC
  · intro c hc
    rw [mem_codeOfDefiningSet1D_iff hα.pow_eq_one]
    intro a ha
    exact (mem_definingSet1D_iff.mp ha) c hc

/-- In the semisimple case, every bivariate abelian code $C$ in $\mathbb{F}_q(r_1, r_2)$ is uniquely
determined by its defining set $\mathcal{D}_{\hat\alpha}(C)$ (Section 2, lines 110–118). -/
theorem codeOfDefiningSet2D_definingSet2D [NeZero r₁] [NeZero r₂] {αp : L × L}
    (hα : IsBivariatePrimitiveRoot r₁ r₂ αp)
    (hcop₁ : Nat.Coprime r₁ (Fintype.card F)) (hcop₂ : Nat.Coprime r₂ (Fintype.card F))
    (C : AbelianCode F r₁ r₂) :
    codeOfDefiningSet2D F αp (definingSet2D αp C) = C := by
  classical
  apply le_antisymm
  · intro f hf
    rw [mem_codeOfDefiningSet2D_iff hα.fst.pow_eq_one hα.snd.pow_eq_one] at hf
    have hex : ∀ S : Finset (ZMod r₁ × ZMod r₂), S ⊆ Finset.univ \ definingSet2D αp C →
        ∃ e ∈ C, ∀ p ∈ S, evalAtRoot2D e αp p = 1 := by
      intro S
      induction S using Finset.induction_on with
      | empty => exact fun _ ↦ ⟨0, C.zero_mem, fun p hp ↦ absurd hp (Finset.notMem_empty p)⟩
      | @insert p S hpS ih =>
        intro hSS
        obtain ⟨e₁, he₁C, he₁⟩ := ih (Finset.Subset.trans (Finset.subset_insert p S) hSS)
        have hp_not : p ∉ definingSet2D αp C :=
          (Finset.mem_sdiff.mp (hSS (Finset.mem_insert_self p S))).2
        rw [mem_definingSet2D_iff] at hp_not
        push Not at hp_not
        rcases hp_not with ⟨c, hcC, hcp⟩
        obtain ⟨e₂, he₂C, _, he₂⟩ := exists_idempotent_mem_abelian_of_mem hα hcop₁ hcop₂ hcC
        refine ⟨e₁ + e₂ - e₁ * e₂,
          C.sub_mem (C.add_mem he₁C he₂C) (C.mul_mem_left e₁ he₂C), ?_⟩
        intro q hq
        rw [sub_eq_add_neg, ← neg_one_smul F (e₁ * e₂), evalAtRoot2D_add, evalAtRoot2D_add,
          evalAtRoot2D_smul, evalAtRoot2D_mul hα.fst.pow_eq_one hα.snd.pow_eq_one, map_neg, map_one]
        rcases Finset.mem_insert.mp hq with rfl | hqS
        · have hnot : q ∉ polyDefiningSet2D αp c := by
            rw [mem_polyDefiningSet2D_iff]; exact hcp
          have h2 : evalAtRoot2D e₂ αp q = 1 := by
            rw [he₂ q, affordedMatrix2D_apply]; simp [hnot]
          rw [h2]; ring
        · have h1 : evalAtRoot2D e₁ αp q = 1 := he₁ q hqS
          rw [h1]; ring
    obtain ⟨e, heC, he1⟩ := hex (Finset.univ \ definingSet2D αp C) (Finset.Subset.refl _)
    have hfe : f * e = f := by
      apply evalAtRoot2D_injective (L := L) hα hcop₁ hcop₂
      ext p
      change evalAtRoot2D (f * e) αp p = evalAtRoot2D f αp p
      rw [evalAtRoot2D_mul hα.fst.pow_eq_one hα.snd.pow_eq_one]
      by_cases hp : p ∈ definingSet2D αp C
      · rw [hf p hp, zero_mul]
      · rw [he1 p (Finset.mem_sdiff.mpr ⟨Finset.mem_univ p, hp⟩), mul_one]
    rw [← hfe]
    exact C.mul_mem_left f heC
  · intro c hc
    rw [mem_codeOfDefiningSet2D_iff hα.fst.pow_eq_one hα.snd.pow_eq_one]
    intro p hp
    exact (mem_definingSet2D_iff.mp hp) c hc

/-- Any $q$-orbit closed set $D \supseteq \mathcal{D}_\alpha(C)$ corresponds to an idempotent
$e = \text{idempotentOfOrbitSet1D } F\ \alpha\ D \in C$. -/
theorem idempotentOfOrbitSet1D_mem_of_subset [NeZero r] {α : L}
    (hα : IsPrimitiveRoot α r) (hcop : Nat.Coprime r (Fintype.card F))
    {C : CyclicIdealCode F r} {D : Finset (ZMod r)}
    (hD : IsQOrbitClosed1D (Fintype.card F) D) (hsub : definingSet1D α C ⊆ D) :
    idempotentOfOrbitSet1D F α D ∈ C := by
  rw [← codeOfDefiningSet1D_definingSet1D hα hcop C, mem_codeOfDefiningSet1D_iff hα.pow_eq_one]
  intro a ha
  rw [evalAtRoot1D_idempotentOfOrbitSet1D hα hcop hD, affordedVector1D_apply]
  have haD : a ∈ D := hsub ha
  simp [haD]

/-- Any $q$-orbit matrix $P = M(D) \le M(\mathcal{D}_{\hat\alpha}(C))$ (i.e.
$\mathcal{D}_{\hat\alpha}(C) \subseteq D$ with $D$ a union of $q$-orbits) corresponds to an
idempotent $e = \text{idempotentOfOrbitSet2D } F\ \hat\alpha\ D \in C$ with
$M(\varphi_{\hat\alpha, e}) = M(D)$ (Section 3, lines 184–186). -/
theorem idempotentOfOrbitSet2D_mem_of_subset [NeZero r₁] [NeZero r₂] {αp : L × L}
    (hα : IsBivariatePrimitiveRoot r₁ r₂ αp)
    (hcop₁ : Nat.Coprime r₁ (Fintype.card F)) (hcop₂ : Nat.Coprime r₂ (Fintype.card F))
    {C : AbelianCode F r₁ r₂} {D : Finset (ZMod r₁ × ZMod r₂)}
    (hD : IsQOrbitClosed2D (Fintype.card F) D) (hsub : definingSet2D αp C ⊆ D) :
    idempotentOfOrbitSet2D F αp D ∈ C := by
  rw [← codeOfDefiningSet2D_definingSet2D hα hcop₁ hcop₂ C,
    mem_codeOfDefiningSet2D_iff hα.fst.pow_eq_one hα.snd.pow_eq_one]
  intro p hp
  rw [evalAtRoot2D_idempotentOfOrbitSet2D hα hcop₁ hcop₂ hD, affordedMatrix2D_apply]
  have hpD : p ∈ D := hsub hp
  simp [hpD]

private lemma card_le_of_linearIndependent_support {I ι : Type*} [Fintype ι]
    {S : Finset I} {w : ι → I → L} (hw : LinearIndependent L w)
    (hsupp : ∀ j : ι, ∀ i : I, i ∉ S → w j i = 0) :
    Fintype.card ι ≤ S.card := by
  classical
  let extL : (↥S → L) →ₗ[L] (I → L) :=
    { toFun := fun f i ↦ if h : i ∈ S then f ⟨i, h⟩ else 0
      map_add' := fun f g ↦ by ext i; dsimp; split_ifs <;> simp
      map_smul' := fun c f ↦ by ext i; dsimp; split_ifs <;> simp }
  let w_res : ι → ↥S → L := fun j x ↦ w j x.1
  have hcomp : extL ∘ w_res = w := by
    ext j i
    change (if h : i ∈ S then w j i else 0) = w j i
    split_ifs with h
    · rfl
    · exact (hsupp j i h).symm
  have hw_res : LinearIndependent L w_res := (hcomp ▸ hw).of_comp extL
  simpa [Module.finrank_pi, Fintype.card_coe] using hw_res.fintype_card_le_finrank

theorem finrank_codeOfDefiningSet1D_le [NeZero r] {α : L}
    (hα : IsPrimitiveRoot α r) (hcop : Nat.Coprime r (Fintype.card F))
    (D : Finset (ZMod r)) :
    Module.finrank F (codeOfDefiningSet1D F α D) ≤ Dᶜ.card := by
  have hr : (r : L) ≠ 0 := natCast_ne_zero_of_coprime_card (F := F) hcop
  set C := codeOfDefiningSet1D F α D
  let b := Module.finBasis F C
  let T : C →ₗ[F] (ZMod r → F) :=
    (coeffVec1DLinearEquiv (R := F) (r := r)).toLinearMap.comp (C.restrictScalars F).subtype
  have hinj : Function.Injective T :=
    (coeffVec1DLinearEquiv (R := F) (r := r)).injective.comp Subtype.val_injective
  have hv : LinearIndependent F (T ∘ b) :=
    b.linearIndependent.map' T (LinearMap.ker_eq_bot.mpr hinj)
  have hvL : LinearIndependent L (fun j ↦ algebraMap F L ∘ (T ∘ b) j) :=
    (linearIndependent_algebraMap_comp_iff (R := F) (S := L)).mpr hv
  let E : (ZMod r → L) ≃ₗ[L] (ZMod r → L) :=
    (coeffVec1DLinearEquiv (R := L) (r := r)).symm.trans
      (dftAlgEquiv1D hα hr).toLinearEquiv
  let w : Fin (Module.finrank F C) → ZMod r → L := fun j a ↦ evalAtRoot1D (b j).1 α a
  have hw_eq : w = E ∘ (fun j ↦ algebraMap F L ∘ (T ∘ b) j) := by
    ext j a
    change evalAtRoot1D (b j).1 α a =
      dftAlgEquiv1D hα hr
        ((coeffVec1DLinearEquiv (R := L) (r := r)).symm
          (algebraMap F L ∘ coeffVec1DLinearEquiv (b j).1)) a
    rw [dftAlgEquiv1D_apply, coeffVec1DLinearEquiv_symm_apply, coeffVec1DLinearEquiv_apply,
      evalAtRoot1D_def, evalAtRoot1D_def]
    simp
  have hw : LinearIndependent L w := hw_eq ▸ hvL.map' E.toLinearMap E.ker
  simpa using card_le_of_linearIndependent_support (S := Dᶜ) hw (fun j a ha ↦ by
    rw [Finset.mem_compl, not_not] at ha
    exact ((mem_codeOfDefiningSet1D_iff hα.pow_eq_one).mp (b j).2) a ha)

theorem finrank_codeOfDefiningSet2D_le [NeZero r₁] [NeZero r₂] {αp : L × L}
    (hα : IsBivariatePrimitiveRoot r₁ r₂ αp)
    (hcop₁ : Nat.Coprime r₁ (Fintype.card F)) (hcop₂ : Nat.Coprime r₂ (Fintype.card F))
    (D : Finset (ZMod r₁ × ZMod r₂)) :
    Module.finrank F (codeOfDefiningSet2D F αp D) ≤ Dᶜ.card := by
  have hr₁ : (r₁ : L) ≠ 0 := natCast_ne_zero_of_coprime_card (F := F) hcop₁
  have hr₂ : (r₂ : L) ≠ 0 := natCast_ne_zero_of_coprime_card (F := F) hcop₂
  set C := codeOfDefiningSet2D F αp D
  let b := Module.finBasis F C
  let T : C →ₗ[F] (ZMod r₁ × ZMod r₂ → F) :=
    (coeffMatrix2DLinearEquiv (R := F) (r₁ := r₁) (r₂ := r₂)).toLinearMap.comp
      (C.restrictScalars F).subtype
  have hinj : Function.Injective T :=
    (coeffMatrix2DLinearEquiv (R := F) (r₁ := r₁) (r₂ := r₂)).injective.comp
      Subtype.val_injective
  have hv : LinearIndependent F (T ∘ b) :=
    b.linearIndependent.map' T (LinearMap.ker_eq_bot.mpr hinj)
  have hvL : LinearIndependent L (fun j ↦ algebraMap F L ∘ (T ∘ b) j) :=
    (linearIndependent_algebraMap_comp_iff (R := F) (S := L)).mpr hv
  let E : (ZMod r₁ × ZMod r₂ → L) ≃ₗ[L] (ZMod r₁ × ZMod r₂ → L) :=
    (coeffMatrix2DLinearEquiv (R := L) (r₁ := r₁) (r₂ := r₂)).symm.trans
      (dftAlgEquiv2D hα hr₁ hr₂).toLinearEquiv
  let w : Fin (Module.finrank F C) → ZMod r₁ × ZMod r₂ → L :=
    fun j p ↦ evalAtRoot2D (b j).1 αp p
  have hw_eq : w = E ∘ (fun j ↦ algebraMap F L ∘ (T ∘ b) j) := by
    ext j p
    change evalAtRoot2D (b j).1 αp p =
      dftAlgEquiv2D hα hr₁ hr₂
        ((coeffMatrix2DLinearEquiv (R := L) (r₁ := r₁) (r₂ := r₂)).symm
          (algebraMap F L ∘ coeffMatrix2DLinearEquiv (b j).1)) p
    rw [dftAlgEquiv2D_apply, coeffMatrix2DLinearEquiv_symm_apply, coeffMatrix2DLinearEquiv_apply,
      evalAtRoot2D_def, evalAtRoot2D_def]
    simp
  have hw : LinearIndependent L w := hw_eq ▸ hvL.map' E.toLinearMap E.ker
  simpa using card_le_of_linearIndependent_support (S := Dᶜ) hw (fun j p hp ↦ by
    rw [Finset.mem_compl, not_not] at hp
    exact ((mem_codeOfDefiningSet2D_iff hα.fst.pow_eq_one hα.snd.pow_eq_one).mp (b j).2) p hp)

/-- The dimension of a semisimple cyclic code $C$ in $\mathbb{F}_q(r)$ equals
$|\mathrm{supp}(M(\mathcal{D}_\alpha(C)))| = r - |\mathcal{D}_\alpha(C)|$. -/
theorem finrank_cyclicIdealCode [NeZero r] {α : L}
    (hα : IsPrimitiveRoot α r) (hcop : Nat.Coprime r (Fintype.card F))
    (C : CyclicIdealCode F r) :
    Module.finrank F C = (definingSet1D α C)ᶜ.card ∧
      Module.finrank F C = r - (definingSet1D α C).card ∧
      Module.finrank F C = (vecSupport1D (affordedVector1D L (definingSet1D α C))).card := by
  set D := definingSet1D α C
  have hD : IsQOrbitClosed1D (Fintype.card F) D := isQOrbitClosed1D_definingSet1D hα.pow_eq_one C
  have hDc : IsQOrbitClosed1D (Fintype.card F) Dᶜ := isQOrbitClosed1D_compl hcop hD
  set C₁ := codeOfDefiningSet1D F α D
  set C₂ := codeOfDefiningSet1D F α Dᶜ
  have hC₁_eq : C₁ = C := codeOfDefiningSet1D_definingSet1D hα hcop C
  have hle1 : Module.finrank F (C₁.restrictScalars F) ≤ Dᶜ.card :=
    finrank_codeOfDefiningSet1D_le hα hcop D
  have hle2 : Module.finrank F (C₂.restrictScalars F) ≤ D.card := by
    change Module.finrank F (codeOfDefiningSet1D F α Dᶜ) ≤ D.card
    simpa using finrank_codeOfDefiningSet1D_le hα hcop Dᶜ
  have hsup : C₁.restrictScalars F ⊔ C₂.restrictScalars F = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro x
    let e₁ := idempotentOfOrbitSet1D F α D
    let e₂ := idempotentOfOrbitSet1D F α Dᶜ
    have he₁ : x * e₁ ∈ C₁.restrictScalars F :=
      C₁.mul_mem_left x (idempotentOfOrbitSet1D_mem_codeOfDefiningSet1D hα hcop hD)
    have he₂ : x * e₂ ∈ C₂.restrictScalars F :=
      C₂.mul_mem_left x (idempotentOfOrbitSet1D_mem_codeOfDefiningSet1D hα hcop hDc)
    have he12 : e₁ + e₂ = 1 := by
      apply evalAtRoot1D_injective (L := L) hα hcop
      ext a
      change evalAtRoot1D (e₁ + e₂) α a = evalAtRoot1D (AddMonoidAlgebra.single 0 1) α a
      rw [evalAtRoot1D_add, evalAtRoot1D_idempotentOfOrbitSet1D hα hcop hD,
        evalAtRoot1D_idempotentOfOrbitSet1D hα hcop hDc]
      simp only [affordedVector1D_apply, Finset.mem_compl, evalAtRoot1D_single, map_one, zero_mul,
        zmodPow_zero, mul_one]
      by_cases ha : a ∈ D <;> simp [ha]
    have hx : x * e₁ + x * e₂ = x := by rw [← mul_add, he12, mul_one]
    exact hx ▸ Submodule.add_mem_sup he₁ he₂
  have hinf : C₁.restrictScalars F ⊓ C₂.restrictScalars F = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    rcases Submodule.mem_inf.mp hx with ⟨hx1, hx2⟩
    apply evalAtRoot1D_injective (L := L) hα hcop
    ext a
    change evalAtRoot1D x α a = evalAtRoot1D 0 α a
    rw [evalAtRoot1D_zero]
    by_cases ha : a ∈ D
    · exact ((mem_codeOfDefiningSet1D_iff hα.pow_eq_one).mp hx1) a ha
    · exact ((mem_codeOfDefiningSet1D_iff hα.pow_eq_one).mp hx2) a (Finset.mem_compl.mpr ha)
  have hsum :=
    Submodule.finrank_sup_add_finrank_inf_eq (C₁.restrictScalars F) (C₂.restrictScalars F)
  have htop : Module.finrank F (CyclicGroupAlg F r) = r := by
    rw [(coeffVec1DLinearEquiv (R := F) (r := r)).finrank_eq, Module.finrank_pi, ZMod.card]
  rw [hsup, hinf, finrank_top, finrank_bot, add_zero, htop] at hsum
  have hcard : Dᶜ.card + D.card = r := by
    simp [ZMod.card]
  have hfin1 : Module.finrank F C = Dᶜ.card := by
    rw [← hC₁_eq]
    change Module.finrank F (C₁.restrictScalars F) = Dᶜ.card
    omega
  refine ⟨hfin1, by rw [hfin1]; omega, by rw [hfin1, vecSupport1D_affordedVector1D]⟩

/-- The dimension of a semisimple bivariate abelian code $C$ in $\mathbb{F}_q(r_1, r_2)$ equals
$|\mathrm{supp}(M(\mathcal{D}_{\hat\alpha}(C)))| = r_1 r_2 - |\mathcal{D}_{\hat\alpha}(C)|$
(Section 3, line 194, and Section 4, proof of Theorem 4.2). -/
theorem finrank_abelianCode [NeZero r₁] [NeZero r₂] {αp : L × L}
    (hα : IsBivariatePrimitiveRoot r₁ r₂ αp)
    (hcop₁ : Nat.Coprime r₁ (Fintype.card F)) (hcop₂ : Nat.Coprime r₂ (Fintype.card F))
    (C : AbelianCode F r₁ r₂) :
    Module.finrank F C = (definingSet2D αp C)ᶜ.card ∧
      Module.finrank F C = r₁ * r₂ - (definingSet2D αp C).card ∧
      Module.finrank F C =
        (matrixSupport2D (affordedMatrix2D L (definingSet2D αp C))).card := by
  set D := definingSet2D αp C
  have hD : IsQOrbitClosed2D (Fintype.card F) D :=
    isQOrbitClosed2D_definingSet2D hα.fst.pow_eq_one hα.snd.pow_eq_one C
  have hDc : IsQOrbitClosed2D (Fintype.card F) Dᶜ := isQOrbitClosed2D_compl hcop₁ hcop₂ hD
  set C₁ := codeOfDefiningSet2D F αp D
  set C₂ := codeOfDefiningSet2D F αp Dᶜ
  have hC₁_eq : C₁ = C := codeOfDefiningSet2D_definingSet2D hα hcop₁ hcop₂ C
  have hle1 : Module.finrank F (C₁.restrictScalars F) ≤ Dᶜ.card :=
    finrank_codeOfDefiningSet2D_le hα hcop₁ hcop₂ D
  have hle2 : Module.finrank F (C₂.restrictScalars F) ≤ D.card := by
    change Module.finrank F (codeOfDefiningSet2D F αp Dᶜ) ≤ D.card
    simpa using finrank_codeOfDefiningSet2D_le hα hcop₁ hcop₂ Dᶜ
  have hsup : C₁.restrictScalars F ⊔ C₂.restrictScalars F = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro x
    let e₁ := idempotentOfOrbitSet2D F αp D
    let e₂ := idempotentOfOrbitSet2D F αp Dᶜ
    have he₁ : x * e₁ ∈ C₁.restrictScalars F :=
      C₁.mul_mem_left x (idempotentOfOrbitSet2D_mem_codeOfDefiningSet2D hα hcop₁ hcop₂ hD)
    have he₂ : x * e₂ ∈ C₂.restrictScalars F :=
      C₂.mul_mem_left x (idempotentOfOrbitSet2D_mem_codeOfDefiningSet2D hα hcop₁ hcop₂ hDc)
    have he12 : e₁ + e₂ = 1 := by
      apply evalAtRoot2D_injective (L := L) hα hcop₁ hcop₂
      ext p
      change evalAtRoot2D (e₁ + e₂) αp p = evalAtRoot2D (AddMonoidAlgebra.single (0, 0) 1) αp p
      rw [evalAtRoot2D_add, evalAtRoot2D_idempotentOfOrbitSet2D hα hcop₁ hcop₂ hD,
        evalAtRoot2D_idempotentOfOrbitSet2D hα hcop₁ hcop₂ hDc]
      simp only [affordedMatrix2D_apply, Finset.mem_compl, evalAtRoot2D_single, map_one, zero_mul,
        zmodPow_zero, mul_one]
      by_cases hp : p ∈ D <;> simp [hp]
    have hx : x * e₁ + x * e₂ = x := by rw [← mul_add, he12, mul_one]
    exact hx ▸ Submodule.add_mem_sup he₁ he₂
  have hinf : C₁.restrictScalars F ⊓ C₂.restrictScalars F = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    rcases Submodule.mem_inf.mp hx with ⟨hx1, hx2⟩
    apply evalAtRoot2D_injective (L := L) hα hcop₁ hcop₂
    ext p
    change evalAtRoot2D x αp p = evalAtRoot2D 0 αp p
    rw [evalAtRoot2D_zero]
    by_cases hp : p ∈ D
    · exact ((mem_codeOfDefiningSet2D_iff hα.fst.pow_eq_one hα.snd.pow_eq_one).mp hx1) p hp
    · exact ((mem_codeOfDefiningSet2D_iff hα.fst.pow_eq_one hα.snd.pow_eq_one).mp hx2) p
        (Finset.mem_compl.mpr hp)
  have hsum :=
    Submodule.finrank_sup_add_finrank_inf_eq (C₁.restrictScalars F) (C₂.restrictScalars F)
  have htop : Module.finrank F (AbelianGroupAlg F r₁ r₂) = r₁ * r₂ := by
    rw [(coeffMatrix2DLinearEquiv (R := F) (r₁ := r₁) (r₂ := r₂)).finrank_eq, Module.finrank_pi,
      Fintype.card_prod, ZMod.card, ZMod.card]
  rw [hsup, hinf, finrank_top, finrank_bot, add_zero, htop] at hsum
  have hcard : Dᶜ.card + D.card = r₁ * r₂ := by
    simp [Fintype.card_prod, ZMod.card]
  have hfin1 : Module.finrank F C = Dᶜ.card := by
    rw [← hC₁_eq]
    change Module.finrank F (C₁.restrictScalars F) = Dᶜ.card
    omega
  refine ⟨hfin1, by rw [hfin1]; omega, by rw [hfin1, matrixSupport2D_affordedMatrix2D]⟩

end SemisimpleCodeCorrespondence

end Papers.arxiv_2402_04295
