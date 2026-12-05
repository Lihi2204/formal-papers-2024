module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prairie Wentworth-Nice, "A duality for
   nonabelian group codes", arXiv:2402.17597, https://arxiv.org/abs/2402.17597. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Papers.arxiv_2402_17597.Basic
public import Papers.arxiv_2402_17597.DualCode

import TauCeti.GroupTheory.Perm.FinThree.Basic
import TauCeti.RepresentationTheory.LinearCharacter.Basic
import TauCeti.RepresentationTheory.Symmetric.SignCharacter
import TauCeti.RepresentationTheory.Symmetric.Standard


/-!
# Worked Nonabelian Examples over $S_3$ and Joint Non-Vacuity

Formalizes Example 2.3 and Example 4.5 of *A duality for nonabelian group codes*
(`arXiv:2402.17597v1`) over $\Gamma = S_3$, together with a joint non-vacuity witness:
1. Canonical enumerations `s3ConjClassEquiv` and `s3IrrepEquiv` of the 3 conjugacy classes and
   the 3 irreducible representations $\{1, s, t\}$ (degrees $1, 1, 2$) of $S_3$.
2. Example 2.3 (`example23Code`): the order-6 subgroup
   $\langle (12) \rangle \times A_3 \le S_3 \times S_3$, computing the permutation character of
   $\mathcal{R}_2(\mathcal{H})$ on every conjugacy class and decomposing
   $\mathcal{R}(\mathcal{H}) = \{1 \otimes 1, 1 \otimes s, t \otimes 1, t \otimes s\}$ of
   dimension sum $1 + 1 + 2 + 2 = 6$.
3. Example 4.5 (`diagS3Code`): the diagonal subgroup $\{(\sigma, \ldots, \sigma) : \sigma \in S_3\}$
   in $S_3^n$, computing $\mathrm{cwe}_{\mathcal{H}} = x_1^n + 3x_2^n + 2x_3^n$, the character
   table action $\overline{v} = [x_1 + x_2 + 2x_3, x_1 - x_2, x_1 + x_2 - x_3]$,
   $\mathrm{cwe}_{\mathcal{R}(\mathcal{H})}$, and the $n = 4$ expansion showing multiplicity $3$
   for $t \otimes t \otimes t \otimes t$.
4. Joint non-vacuity (`exists_nonabelian_groupCode_nonvacuous`) on $S_3$ and `example23Code`.

## Main declarations

* `Papers.arxiv_2402_17597.S3`, `Papers.arxiv_2402_17597.s3ConjClassEquiv`,
  `Papers.arxiv_2402_17597.s3IrrepEquiv`: canonical enumerations of conjugacy classes and
  irreducible representations of $S_3$.
* `Papers.arxiv_2402_17597.example23Code`,
  `Papers.arxiv_2402_17597.character_dualFDRep_example23Code_one`,
  `Papers.arxiv_2402_17597.character_dualFDRep_example23Code_swap_one`,
  `Papers.arxiv_2402_17597.character_dualFDRep_example23Code_one_rot`,
  `Papers.arxiv_2402_17597.character_dualFDRep_example23Code_swap_rot`,
  `Papers.arxiv_2402_17597.character_dualFDRep_example23Code_other`,
  `Papers.arxiv_2402_17597.dualMult_example23Code_eq`,
  `Papers.arxiv_2402_17597.card_dualCodeRepMultiset_example23Code`,
  `Papers.arxiv_2402_17597.sum_dim_dualCodeRepMultiset_example23Code`: Example 2.3.
* `Papers.arxiv_2402_17597.diagS3Code`, `Papers.arxiv_2402_17597.codeCWE_diagS3Code`,
  `Papers.arxiv_2402_17597.vecMul_charTableMatrix_S3`,
  `Papers.arxiv_2402_17597.dualCodeCWE_diagS3Code`,
  `Papers.arxiv_2402_17597.dualCodeCWE_diagS3Code_four`,
  `Papers.arxiv_2402_17597.dualMult_diagS3Code_four_t_pow_four`: Example 4.5.
* `Papers.arxiv_2402_17597.exists_nonabelian_groupCode_nonvacuous`: joint non-vacuity witness.

## Source correspondence

* `MacWilliamsPaper_V3.tex` (`arXiv:2402.17597v1`, Example 2.3 on
  lines 189–202 and Example 4.5 on lines 370–379).
-/

public section

namespace Papers.arxiv_2402_17597

open TauCeti

/-- Symmetric group $S_3$ realized as `Equiv.Perm (Fin 3)`. -/
abbrev S3 := Equiv.Perm (Fin 3)

/-! ### Conjugacy Classes and Irreducible Representations of $S_3$ -/

section S3RepresentationTheory

private def s3ConjClassIndex (σ : S3) : Fin 3 :=
  if σ = 1 then 0
  else if Equiv.Perm.sign σ = -1 then 1
  else 2

private lemma s3ConjClassIndex_conj (τ σ : S3) :
    s3ConjClassIndex (τ * σ * τ⁻¹) = s3ConjClassIndex σ := by
  simp only [s3ConjClassIndex, mul_assoc, map_mul, map_inv]
  by_cases h1 : σ = 1
  · subst h1
    simp
  · have h1' : τ * (σ * τ⁻¹) ≠ 1 := fun h ↦ h1 <| by
      have hc := congrArg (fun x ↦ τ⁻¹ * x * τ) h
      simpa [mul_assoc] using hc
    rw [ite_eq_right h1', ite_eq_right h1]
    have hsign :
        Equiv.Perm.sign τ * (Equiv.Perm.sign σ * (Equiv.Perm.sign τ)⁻¹) =
          Equiv.Perm.sign σ := by
      rw [mul_left_comm, mul_inv_cancel, mul_one]
    rw [hsign]

private def s3ConjClassRep : Fin 3 → S3 :=
  ![1, Equiv.swap 0 1, finRotate 3]

private lemma s3ConjClassIndex_rep (k : Fin 3) :
    s3ConjClassIndex (s3ConjClassRep k) = k := by
  fin_cases k <;> decide

private lemma isConj_s3ConjClassRep_index (σ : S3) :
    IsConj (s3ConjClassRep (s3ConjClassIndex σ)) σ := by
  rcases Equiv.Perm.fin_three_cases σ with rfl | rfl | rfl | rfl | rfl | rfl
  · exact IsConj.refl 1
  · exact IsConj.refl (Equiv.swap 0 1)
  · exact isConj_iff.mpr ⟨Equiv.swap (0 : Fin 3) 2, by decide⟩
  · exact isConj_iff.mpr ⟨Equiv.swap (1 : Fin 3) 2, by decide⟩
  · exact IsConj.refl (finRotate 3)
  · exact isConj_iff.mpr ⟨Equiv.swap (0 : Fin 3) 1, by decide⟩

private lemma s3ConjClassRep_injective :
    Function.Injective fun k : Fin 3 ↦ ConjClasses.mk (s3ConjClassRep k) := by
  intro a b hab
  have hidx := congrArg (Quotient.lift s3ConjClassIndex fun (x y : S3) (hxy : IsConj x y) ↦ by
    rcases hxy with ⟨τ, hτ⟩
    have heq : (τ : S3) * x * (τ : S3)⁻¹ = y := by
      rw [hτ.eq, mul_inv_cancel_right]
    rw [← heq, s3ConjClassIndex_conj]) hab
  change s3ConjClassIndex (s3ConjClassRep a) = s3ConjClassIndex (s3ConjClassRep b) at hidx
  rwa [s3ConjClassIndex_rep, s3ConjClassIndex_rep] at hidx

private lemma s3ConjClassRep_surjective :
    Function.Surjective fun k : Fin 3 ↦ ConjClasses.mk (s3ConjClassRep k) := by
  intro C
  induction C using Quot.ind with
  | _ σ =>
    exact ⟨s3ConjClassIndex σ,
      ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_s3ConjClassRep_index σ)⟩

/-- Canonical ordering of the 3 conjugacy classes of $S_3$:
`0 ↦ [1]`, `1 ↦ [(0 1)]`, `2 ↦ [(0 1 2)]`. -/
noncomputable def s3ConjClassEquiv : Fin 3 ≃ ConjClasses S3 :=
  Equiv.ofBijective (fun k : Fin 3 ↦ ConjClasses.mk (s3ConjClassRep k))
    ⟨s3ConjClassRep_injective, s3ConjClassRep_surjective⟩

@[simp]
theorem s3ConjClassEquiv_zero : s3ConjClassEquiv 0 = ConjClasses.mk (1 : S3) :=
  Equiv.ofBijective_apply _ _ 0

@[simp]
theorem s3ConjClassEquiv_one : s3ConjClassEquiv 1 = ConjClasses.mk (Equiv.swap (0 : Fin 3) 1) :=
  Equiv.ofBijective_apply _ _ 1

@[simp]
theorem s3ConjClassEquiv_two : s3ConjClassEquiv 2 = ConjClasses.mk (finRotate 3) :=
  Equiv.ofBijective_apply _ _ 2

/-- $S_3$ has exactly 3 conjugacy classes. -/
theorem natCard_conjClasses_S3 : Nat.card (ConjClasses S3) = 3 := by
  rw [← Nat.card_congr s3ConjClassEquiv, Nat.card_fin]

private lemma exists_s3_sign_irrep :
    ∃ i : Fin (Nat.card (ConjClasses S3)),
      ∀ σ : S3, TauCeti.irreducibleCharacter ℂ i σ = ((Equiv.Perm.sign σ : ℤ) : ℂ) := by
  let ρ := Representation.ofLinearCharacter (TauCeti.signLinearCharacter ℂ (Fin 3))
  obtain ⟨i, hi⟩ := TauCeti.exists_irreducibleCharacter_eq ℂ
    (TauCeti.character_mem_irreducibleCharacters ρ)
  refine ⟨i, fun σ ↦ ?_⟩
  rw [hi, Representation.char_ofLinearCharacter, TauCeti.coe_signLinearCharacter_apply]

private lemma exists_s3_std_irrep :
    ∃ i : Fin (Nat.card (ConjClasses S3)),
      ∀ σ : S3,
        TauCeti.irreducibleCharacter ℂ i σ = (Nat.card {x : Fin 3 // σ • x = x} : ℂ) - 1 := by
  have hirr : (TauCeti.standardRepresentation ℂ (Fin 3)).IsIrreducible :=
    TauCeti.isIrreducible_standardRepresentation_fin_three (by norm_num)
  obtain ⟨i, hi⟩ := TauCeti.exists_irreducibleCharacter_eq ℂ
    (TauCeti.character_mem_irreducibleCharacters (TauCeti.standardRepresentation ℂ (Fin 3)))
  refine ⟨i, fun σ ↦ ?_⟩
  rw [hi, TauCeti.char_standardRepresentation, TauCeti.char_ofMulAction]

/-- Index of the trivial representation `1` of $S_3$. -/
noncomputable def s3TrivIrrep : Fin (Nat.card (ConjClasses S3)) :=
  trivIndex S3

/-- Index of the 1-dimensional sign representation `s` of $S_3$. -/
noncomputable def s3SignIrrep : Fin (Nat.card (ConjClasses S3)) :=
  exists_s3_sign_irrep.choose

/-- Index of the 2-dimensional standard representation `t` of $S_3$. -/
noncomputable def s3StdIrrep : Fin (Nat.card (ConjClasses S3)) :=
  exists_s3_std_irrep.choose

@[simp]
theorem irreducibleCharacter_s3TrivIrrep (σ : S3) :
    TauCeti.irreducibleCharacter ℂ s3TrivIrrep σ = 1 :=
  irreducibleCharacter_trivIndex σ

@[simp]
theorem irreducibleCharacter_s3SignIrrep (σ : S3) :
    TauCeti.irreducibleCharacter ℂ s3SignIrrep σ = ((Equiv.Perm.sign σ : ℤ) : ℂ) :=
  exists_s3_sign_irrep.choose_spec σ

@[simp]
theorem irreducibleCharacter_s3StdIrrep (σ : S3) :
    TauCeti.irreducibleCharacter ℂ s3StdIrrep σ =
      (Nat.card {x : Fin 3 // σ • x = x} : ℂ) - 1 :=
  exists_s3_std_irrep.choose_spec σ

@[simp]
theorem characterDegree_s3TrivIrrep : TauCeti.characterDegree ℂ s3TrivIrrep = 1 :=
  characterDegree_trivIndex

@[simp]
theorem characterDegree_s3SignIrrep : TauCeti.characterDegree ℂ s3SignIrrep = 1 := by
  have h1 := TauCeti.irreducibleCharacter_one ℂ s3SignIrrep
  rw [irreducibleCharacter_s3SignIrrep] at h1
  norm_num at h1
  exact_mod_cast h1.symm

@[simp]
theorem characterDegree_s3StdIrrep : TauCeti.characterDegree ℂ s3StdIrrep = 2 := by
  have h1 := TauCeti.irreducibleCharacter_one ℂ s3StdIrrep
  rw [irreducibleCharacter_s3StdIrrep] at h1
  have hcard : Nat.card {x : Fin 3 // (1 : S3) • x = x} = 3 := by
    rw [Nat.card_eq_fintype_card]
    decide
  rw [hcard] at h1
  norm_num at h1
  exact_mod_cast h1.symm

/-- The sum of squared irreducible character degrees of $S_3$ is $1^2 + 1^2 + 2^2 = 6$. -/
theorem sum_characterDegree_sq_S3 :
    ∑ i : Fin (Nat.card (ConjClasses S3)), TauCeti.characterDegree ℂ i ^ 2 = 6 := by
  rw [TauCeti.sum_characterDegree_sq_eq_card, Nat.card_eq_fintype_card]
  decide

private noncomputable def s3IrrepToFun : Fin 3 → Fin (Nat.card (ConjClasses S3)) :=
  ![s3TrivIrrep, s3SignIrrep, s3StdIrrep]

private lemma s3IrrepToFun_injective : Function.Injective s3IrrepToFun := by
  have h01 : s3TrivIrrep ≠ s3SignIrrep := by
    intro h
    have hval := congrArg (fun i ↦ TauCeti.irreducibleCharacter ℂ i (Equiv.swap 0 1)) h
    simp only [irreducibleCharacter_s3TrivIrrep, irreducibleCharacter_s3SignIrrep,
      Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1)] at hval
    norm_num at hval
  have h02 : s3TrivIrrep ≠ s3StdIrrep := fun h ↦ by
    have hd := congrArg (TauCeti.characterDegree ℂ) h
    simp at hd
  have h12 : s3SignIrrep ≠ s3StdIrrep := fun h ↦ by
    have hd := congrArg (TauCeti.characterDegree ℂ) h
    simp at hd
  intro a b hab
  match a, b with
  | ⟨0, _⟩, ⟨0, _⟩ => rfl
  | ⟨0, _⟩, ⟨1, _⟩ => exact False.elim (h01 hab)
  | ⟨0, _⟩, ⟨2, _⟩ => exact False.elim (h02 hab)
  | ⟨1, _⟩, ⟨0, _⟩ => exact False.elim (h01 hab.symm)
  | ⟨1, _⟩, ⟨1, _⟩ => rfl
  | ⟨1, _⟩, ⟨2, _⟩ => exact False.elim (h12 hab)
  | ⟨2, _⟩, ⟨0, _⟩ => exact False.elim (h02 hab.symm)
  | ⟨2, _⟩, ⟨1, _⟩ => exact False.elim (h12 hab.symm)
  | ⟨2, _⟩, ⟨2, _⟩ => rfl

/-- Canonical ordering of the 3 irreducible representations of $S_3$:
`0 ↦ 1` (trivial), `1 ↦ s` (sign), `2 ↦ t` (2-dimensional). -/
noncomputable def s3IrrepEquiv : Fin 3 ≃ Fin (Nat.card (ConjClasses S3)) :=
  Equiv.ofBijective s3IrrepToFun
    ((Fintype.bijective_iff_injective_and_card s3IrrepToFun).mpr
      ⟨s3IrrepToFun_injective, by rw [Fintype.card_fin, Fintype.card_fin, natCard_conjClasses_S3]⟩)

@[simp]
theorem s3IrrepEquiv_zero : s3IrrepEquiv 0 = s3TrivIrrep :=
  Equiv.ofBijective_apply _ _ 0

@[simp]
theorem s3IrrepEquiv_one : s3IrrepEquiv 1 = s3SignIrrep :=
  Equiv.ofBijective_apply _ _ 1

@[simp]
theorem s3IrrepEquiv_two : s3IrrepEquiv 2 = s3StdIrrep :=
  Equiv.ofBijective_apply _ _ 2

end S3RepresentationTheory

/-! ### Example 2.3: $\langle (12) \rangle \times A_3 \le S_3 \times S_3$ -/

section Example23

/-- The order-6 subgroup $\mathcal{H} = \langle (12) \rangle \times A_3 \le S_3 \times S_3$ from
Example 2.3 (`\label{rHexample}`, lines 189–202). -/
def example23Code : Subgroup (Fin 2 → S3) where
  carrier := {g : Fin 2 → S3 |
    g 0 ∈ Subgroup.zpowers (Equiv.swap 0 1) ∧ g 1 ∈ alternatingGroup (Fin 3)}
  mul_mem' ha hb := ⟨Subgroup.mul_mem _ ha.1 hb.1, Subgroup.mul_mem _ ha.2 hb.2⟩
  one_mem' := ⟨Subgroup.one_mem _, Subgroup.one_mem _⟩
  inv_mem' ha := ⟨Subgroup.inv_mem _ ha.1, Subgroup.inv_mem _ ha.2⟩

/-- Membership characterization for `example23Code`. -/
@[simp]
theorem mem_example23Code_iff (g : Fin 2 → S3) :
    g ∈ example23Code ↔
      g 0 ∈ Subgroup.zpowers (Equiv.swap 0 1) ∧ g 1 ∈ alternatingGroup (Fin 3) :=
  Iff.rfl

private lemma stabilizer_two_eq_zpowers_swap_zero_one :
    MulAction.stabilizer S3 (2 : Fin 3) = Subgroup.zpowers (Equiv.swap 0 1) :=
  TauCeti.stabilizer_perm_fin_three_eq_zpowers 2

private def example23CodeEquiv :
    example23Code ≃ Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1) × alternatingGroup (Fin 3) where
  toFun g := (⟨g.1 0, g.2.1⟩, ⟨g.1 1, g.2.2⟩)
  invFun p := ⟨![p.1.1, p.2.1], p.1.2, p.2.2⟩
  left_inv g := Subtype.ext <| funext fun i ↦ by fin_cases i <;> rfl
  right_inv _ := rfl

/-- $|\mathcal{H}| = 6$ for Example 2.3. -/
theorem natCard_example23Code : Nat.card example23Code = 6 := by
  rw [Nat.card_congr example23CodeEquiv, Nat.card_prod,
    ← stabilizer_two_eq_zpowers_swap_zero_one,
    TauCeti.card_stabilizer_perm_fin_three 2, TauCeti.card_alternatingGroup_fin_three]

/-- The index $|(S_3 \times S_3) : \mathcal{H}|$ equals $6$. -/
theorem index_example23Code : example23Code.index = 6 := by
  have hmul := example23Code.index_mul_card
  rw [natCard_example23Code, Nat.card_fun, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card] at hmul
  have hS3 : Fintype.card S3 = 6 := by decide
  have h2 : Fintype.card (Fin 2) = 2 := Fintype.card_fin 2
  rw [hS3, h2] at hmul
  omega

/-- The quotient $(S_3 \times S_3) / \mathcal{H}$ has cardinality $6$. -/
theorem natCard_quotient_example23Code :
    Nat.card ((Fin 2 → S3) ⧸ example23Code) = 6 := by
  rw [← Subgroup.index_eq_card, index_example23Code]

/-- All six explicit codewords listed in Example 2.3 (line 192) lie in `example23Code`. -/
theorem mem_example23Code_explicit :
    (![1, 1] : Fin 2 → S3) ∈ example23Code ∧
    (![Equiv.swap 0 1, finRotate 3] : Fin 2 → S3) ∈ example23Code ∧
    (![1, (finRotate 3)⁻¹] : Fin 2 → S3) ∈ example23Code ∧
    (![Equiv.swap 0 1, 1] : Fin 2 → S3) ∈ example23Code ∧
    (![1, finRotate 3] : Fin 2 → S3) ∈ example23Code ∧
    (![Equiv.swap 0 1, (finRotate 3)⁻¹] : Fin 2 → S3) ∈ example23Code := by
  have hswap : Equiv.swap (0 : Fin 3) 1 ∈ Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1) :=
    Subgroup.mem_zpowers _
  have hrot : finRotate 3 ∈ alternatingGroup (Fin 3) := by
    rw [Equiv.Perm.mem_alternatingGroup]
    decide
  refine ⟨⟨Subgroup.one_mem _, Subgroup.one_mem _⟩, ⟨hswap, hrot⟩,
    ⟨Subgroup.one_mem _, Subgroup.inv_mem _ hrot⟩, ⟨hswap, Subgroup.one_mem _⟩,
    ⟨Subgroup.one_mem _, hrot⟩, ⟨hswap, Subgroup.inv_mem _ hrot⟩⟩

private def example23CosetToFun : ((Fin 2 → S3) ⧸ example23Code) → (Fin 3 × ℤˣ) :=
  Quotient.lift (fun g ↦ (g 0 2, Equiv.Perm.sign (g 1))) fun a b hab ↦ by
    change QuotientGroup.leftRel example23Code a b at hab
    rw [QuotientGroup.leftRel_apply] at hab
    obtain ⟨h0, h1⟩ := (mem_example23Code_iff (a⁻¹ * b)).mp hab
    rw [← stabilizer_two_eq_zpowers_swap_zero_one, MulAction.mem_stabilizer_iff] at h0
    rw [Equiv.Perm.mem_alternatingGroup] at h1
    change (a⁻¹ * b) 0 2 = 2 at h0
    have ha0 : a 0 ((a⁻¹ * b) 0 2) = b 0 2 := by
      simp [Equiv.Perm.mul_apply]
    rw [h0] at ha0
    have ha1 : Equiv.Perm.sign (a 1) = Equiv.Perm.sign (b 1) := by
      have hs : (Equiv.Perm.sign (a 1))⁻¹ * Equiv.Perm.sign (b 1) = 1 := by
        simpa [map_mul, map_inv] using h1
      exact inv_mul_eq_one.mp hs
    refine Prod.ext ?_ ?_
    · exact ha0
    · exact ha1

private def example23CosetEquiv :
    ((Fin 2 → S3) ⧸ example23Code) ≃ (Fin 3 × ℤˣ) where
  toFun := example23CosetToFun
  invFun p :=
    let σ₀ : S3 := if p.1 = 2 then 1 else if p.1 = 0 then Equiv.swap 0 2 else Equiv.swap 1 2
    let σ₁ : S3 := if p.2 = 1 then 1 else Equiv.swap 0 1
    QuotientGroup.mk ![σ₀, σ₁]
  left_inv q := by
    induction q using QuotientGroup.induction_on with
    | H g =>
      refine Quotient.sound' (QuotientGroup.leftRel_apply.mpr ?_)
      rw [mem_example23Code_iff, ← stabilizer_two_eq_zpowers_swap_zero_one,
        MulAction.mem_stabilizer_iff, Equiv.Perm.mem_alternatingGroup]
      have hg : g = ![g 0, g 1] := funext fun i ↦ by fin_cases i <;> rfl
      rw [hg]
      change ((_ : Fin 2 → S3)⁻¹ * ![g 0, g 1]) 0 2 = 2 ∧ _
      rcases Equiv.Perm.fin_three_cases (g 0) with h0 | h0 | h0 | h0 | h0 | h0 <;>
        rcases Equiv.Perm.fin_three_cases (g 1) with h1 | h1 | h1 | h1 | h1 | h1 <;>
        rw [h0, h1] <;> decide
  right_inv p := by
    rcases p with ⟨x, u⟩
    have hu : u = 1 ∨ u = -1 := Int.units_eq_one_or u
    change ((if x = 2 then (1 : S3) else if x = 0 then Equiv.swap 0 2 else Equiv.swap 1 2) 2,
      Equiv.Perm.sign (if u = 1 then (1 : S3) else Equiv.swap 0 1)) = (x, u)
    fin_cases x <;> rcases hu with rfl | rfl <;> decide

private lemma example23CosetEquiv_smul (g : Fin 2 → S3)
    (q : (Fin 2 → S3) ⧸ example23Code) :
    example23CosetEquiv (g • q) =
      (g 0 (example23CosetEquiv q).1, Equiv.Perm.sign (g 1) * (example23CosetEquiv q).2) := by
  induction q using QuotientGroup.induction_on with
  | H x =>
    simp [example23CosetEquiv, example23CosetToFun, map_mul]

/-- Character formula for $\mathcal{R}_2(\mathcal{H})$ in Example 2.3 on any
$g \in S_3 \times S_3$. -/
theorem character_dualFDRep_example23Code (g : Fin 2 → S3) :
    (dualFDRep example23Code).character g =
      (Nat.card {x : Fin 3 // g 0 x = x} : ℂ) *
        (by classical exact if g 1 ∈ alternatingGroup (Fin 3) then 2 else 0) := by
  classical
  rw [character_dualFDRep]
  let e : {q : (Fin 2 → S3) ⧸ example23Code // g • q = q} ≃
      {x : Fin 3 // g 0 x = x} × {u : ℤˣ // Equiv.Perm.sign (g 1) * u = u} :=
    { toFun := fun ⟨q, hq⟩ ↦
        have hq' := congrArg example23CosetEquiv hq
        by rw [example23CosetEquiv_smul] at hq'
           exact (⟨(example23CosetEquiv q).1, (Prod.mk.inj hq').1⟩,
             ⟨(example23CosetEquiv q).2, (Prod.mk.inj hq').2⟩)
      invFun := fun ⟨x, u⟩ ↦
        ⟨example23CosetEquiv.symm (x.1, u.1), by
          apply example23CosetEquiv.injective
          rw [example23CosetEquiv_smul, Equiv.apply_symm_apply]
          exact Prod.ext x.2 u.2⟩
      left_inv := fun ⟨q, _⟩ ↦ Subtype.ext (example23CosetEquiv.symm_apply_apply q)
      right_inv := fun ⟨⟨x, hx⟩, ⟨u, hu⟩⟩ ↦ by
        simp only [Equiv.apply_symm_apply] }
  rw [Nat.card_congr e, Nat.card_prod, Nat.cast_mul]
  congr 1
  rw [Equiv.Perm.mem_alternatingGroup]
  by_cases hs : Equiv.Perm.sign (g 1) = 1
  · rw [ite_eq_left hs]
    have hcard : Nat.card {u : ℤˣ // Equiv.Perm.sign (g 1) * u = u} = 2 := by
      rw [hs]
      simp only [one_mul, Nat.card_eq_fintype_card, Fintype.card_subtype_true]
      decide
    exact_mod_cast hcard
  · rw [ite_eq_right hs]
    have hemp : IsEmpty {u : ℤˣ // Equiv.Perm.sign (g 1) * u = u} :=
      ⟨fun ⟨u, hu⟩ ↦ hs <| by
        have hu1 := congrArg (· * u⁻¹) hu
        simp only [mul_assoc, mul_inv_cancel, mul_one] at hu1
        exact hu1⟩
    rw [Nat.card_of_isEmpty, Nat.cast_zero]

/-- $\chi((1), (1)) = 6$ in Example 2.3 (line 195). -/
theorem character_dualFDRep_example23Code_one :
    (dualFDRep example23Code).character 1 = 6 := by
  rw [character_dualFDRep_example23Code]
  simp only [Pi.one_apply]
  rw [ite_eq_left (Subgroup.one_mem _)]
  have hcard : Nat.card {x : Fin 3 // (1 : S3) x = x} = 3 := by
    rw [Nat.card_eq_fintype_card]
    decide
  rw [hcard]
  norm_num

/-- $\chi((12), (1)) = 2$ in Example 2.3 (line 195). -/
theorem character_dualFDRep_example23Code_swap_one :
    (dualFDRep example23Code).character (fun i ↦ if i = 0 then Equiv.swap 0 1 else 1) = 2 := by
  rw [character_dualFDRep_example23Code]
  rw [ite_eq_left rfl, ite_eq_right (by decide : (1 : Fin 2) ≠ 0), ite_eq_left (Subgroup.one_mem _)]
  have hcard : Nat.card {x : Fin 3 // Equiv.swap (0 : Fin 3) 1 x = x} = 1 := by
    rw [Nat.card_eq_fintype_card]
    decide
  rw [hcard]
  norm_num

/-- $\chi((1), (123)) = 6$ in Example 2.3 (line 195). -/
theorem character_dualFDRep_example23Code_one_rot :
    (dualFDRep example23Code).character (fun i ↦ if i = 0 then 1 else finRotate 3) = 6 := by
  have hrot : finRotate 3 ∈ alternatingGroup (Fin 3) := by
    rw [Equiv.Perm.mem_alternatingGroup]
    decide
  rw [character_dualFDRep_example23Code]
  rw [ite_eq_left rfl, ite_eq_right (by decide : (1 : Fin 2) ≠ 0), ite_eq_left hrot]
  have hcard : Nat.card {x : Fin 3 // (1 : S3) x = x} = 3 := by
    rw [Nat.card_eq_fintype_card]
    decide
  rw [hcard]
  norm_num

/-- $\chi((12), (123)) = 2$ in Example 2.3 (line 195). -/
theorem character_dualFDRep_example23Code_swap_rot :
    (dualFDRep example23Code).character
      (fun i ↦ if i = 0 then Equiv.swap 0 1 else finRotate 3) = 2 := by
  have hrot : finRotate 3 ∈ alternatingGroup (Fin 3) := by
    rw [Equiv.Perm.mem_alternatingGroup]
    decide
  rw [character_dualFDRep_example23Code]
  rw [ite_eq_left rfl, ite_eq_right (by decide : (1 : Fin 2) ≠ 0), ite_eq_left hrot]
  have hcard : Nat.card {x : Fin 3 // Equiv.swap (0 : Fin 3) 1 x = x} = 1 := by
    rw [Nat.card_eq_fintype_card]
    decide
  rw [hcard]
  norm_num

/-- $\chi(g) = 0$ on all remaining conjugacy classes in Example 2.3 (line 195). -/
theorem character_dualFDRep_example23Code_other (g : Fin 2 → S3)
    (hg : g 0 = finRotate 3 ∨ g 0 = (finRotate 3)⁻¹ ∨ g 1 ∉ alternatingGroup (Fin 3)) :
    (dualFDRep example23Code).character g = 0 := by
  rw [character_dualFDRep_example23Code]
  rcases hg with h0 | h0 | h1
  · have hcard : Nat.card {x : Fin 3 // g 0 x = x} = 0 := by
      rw [h0, Nat.card_eq_fintype_card]
      decide
    rw [hcard]
    simp
  · have hcard : Nat.card {x : Fin 3 // g 0 x = x} = 0 := by
      rw [h0, Nat.card_eq_fintype_card]
      decide
    rw [hcard]
    simp
  · rw [ite_eq_right h1]
    simp

private lemma sum_zpowers_swap_s3Irrep (a : Fin 3) :
    (∑ σ ∈ (Finset.univ : Finset S3).filter (· ∈ Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)),
      TauCeti.irreducibleCharacter ℂ (s3IrrepEquiv a) σ) =
      if a = 0 ∨ a = 2 then 2 else 0 := by
  have hfilt :
      (Finset.univ : Finset S3).filter (· ∈ Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)) =
        {1, Equiv.swap 0 1} := by
    ext σ
    rw [Finset.mem_filter, ← stabilizer_two_eq_zpowers_swap_zero_one,
      TauCeti.mem_stabilizer_perm_fin_three_iff 2]
    simp only [Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    rfl
  rw [hfilt, Finset.sum_pair (by decide : (1 : S3) ≠ Equiv.swap 0 1)]
  fin_cases a
  · simp only [Fin.zero_eta, s3IrrepEquiv_zero, irreducibleCharacter_s3TrivIrrep, ↓reduceIte,
      true_or]
    norm_num
  · simp only [Fin.mk_one, s3IrrepEquiv_one, irreducibleCharacter_s3SignIrrep,
      Equiv.Perm.sign_one, Units.val_one, Int.cast_one,
      Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1), Units.val_neg, Int.cast_neg,
      Fin.reduceEq, or_self, ↓reduceIte]
    norm_num
  · simp only [Fin.reduceFinMk, s3IrrepEquiv_two, irreducibleCharacter_s3StdIrrep, ↓reduceIte,
      or_true]
    have hc1 : Nat.card {x : Fin 3 // (1 : S3) • x = x} = 3 := by
      rw [Nat.card_eq_fintype_card]; decide
    have hc2 : Nat.card {x : Fin 3 // Equiv.swap (0 : Fin 3) 1 • x = x} = 1 := by
      rw [Nat.card_eq_fintype_card]; decide
    rw [hc1, hc2]
    norm_num

private lemma sum_alternatingGroup_s3Irrep (b : Fin 3) :
    (∑ σ ∈ by classical exact (Finset.univ : Finset S3).filter (· ∈ alternatingGroup (Fin 3)),
      TauCeti.irreducibleCharacter ℂ (s3IrrepEquiv b) σ) =
      if b = 0 ∨ b = 1 then 3 else 0 := by
  classical
  have hfilt :
      (Finset.univ : Finset S3).filter (· ∈ alternatingGroup (Fin 3)) =
        {1, finRotate 3, (finRotate 3)⁻¹} := by
    ext σ
    rw [Finset.mem_filter, Equiv.Perm.mem_alternatingGroup]
    rcases Equiv.Perm.fin_three_cases σ with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  rw [hfilt, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  fin_cases b
  · simp only [Fin.zero_eta, s3IrrepEquiv_zero, irreducibleCharacter_s3TrivIrrep, ↓reduceIte,
      true_or]
    norm_num
  · simp only [Fin.mk_one, s3IrrepEquiv_one, irreducibleCharacter_s3SignIrrep,
      Equiv.Perm.sign_one, Units.val_one, Int.cast_one, ↓reduceIte, or_true]
    have hs1 : Equiv.Perm.sign (finRotate 3) = 1 := by decide
    have hs2 : Equiv.Perm.sign (finRotate 3)⁻¹ = 1 := by decide
    rw [hs1, hs2]
    norm_num
  · simp only [Fin.reduceFinMk, s3IrrepEquiv_two, irreducibleCharacter_s3StdIrrep, Fin.reduceEq,
      or_self, ↓reduceIte]
    have hc1 : Nat.card {x : Fin 3 // (1 : S3) • x = x} = 3 := by
      rw [Nat.card_eq_fintype_card]; decide
    have hc2 : Nat.card {x : Fin 3 // finRotate 3 • x = x} = 0 := by
      rw [Nat.card_eq_fintype_card]; decide
    have hc3 : Nat.card {x : Fin 3 // (finRotate 3)⁻¹ • x = x} = 0 := by
      rw [Nat.card_eq_fintype_card]; decide
    rw [hc1, hc2, hc3]
    norm_num

/-- Irreducible multiplicities in $\mathcal{R}(\mathcal{H})$ for Example 2.3 (lines 197–199):
`1 ⊗ 1`, `1 ⊗ s`, `t ⊗ 1`, and `t ⊗ s` each have multiplicity $1$, and the remaining five
irreducibles of $S_3 \times S_3$ have multiplicity $0$. -/
theorem dualMult_example23Code_eq (a b : Fin 3) :
    dualMult example23Code (externalIrrepFDRep ![s3IrrepEquiv a, s3IrrepEquiv b]) =
      if (a = 0 ∨ a = 2) ∧ (b = 0 ∨ b = 1) then 1 else 0 := by
  classical
  have hmul := natCard_mul_dualMult example23Code
    (externalIrrepFDRep ![s3IrrepEquiv a, s3IrrepEquiv b])
  rw [natCard_example23Code, finsum_eq_sum_of_fintype] at hmul
  let F0 : Finset S3 :=
    (Finset.univ : Finset S3).filter (· ∈ Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1))
  let F1 : Finset S3 :=
    (Finset.univ : Finset S3).filter (· ∈ alternatingGroup (Fin 3))
  let e : example23Code ≃ F0 × F1 :=
    { toFun := fun g ↦
        (⟨g.1 0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, g.2.1⟩⟩,
         ⟨g.1 1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, g.2.2⟩⟩)
      invFun := fun p ↦
        ⟨![p.1.1, p.2.1], (Finset.mem_filter.mp p.1.2).2, (Finset.mem_filter.mp p.2.2).2⟩
      left_inv := fun g ↦ Subtype.ext <| funext fun i ↦ by fin_cases i <;> rfl
      right_inv := fun _ ↦ rfl }
  have hsum :
      (∑ g : example23Code,
        (externalIrrepFDRep ![s3IrrepEquiv a, s3IrrepEquiv b]).character g.1) =
        (∑ σ₀ ∈ F0, TauCeti.irreducibleCharacter ℂ (s3IrrepEquiv a) σ₀) *
          (∑ σ₁ ∈ F1, TauCeti.irreducibleCharacter ℂ (s3IrrepEquiv b) σ₁) := by
    rw [Fintype.sum_equiv e _ (fun p : F0 × F1 ↦
        TauCeti.irreducibleCharacter ℂ (s3IrrepEquiv a) p.1.1 *
          TauCeti.irreducibleCharacter ℂ (s3IrrepEquiv b) p.2.1)
        fun g ↦ by
          rw [character_externalIrrepFDRep, Fin.prod_univ_two]
          rfl]
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_coe_sort]
  rw [hsum, sum_zpowers_swap_s3Irrep a, sum_alternatingGroup_s3Irrep b] at hmul
  by_cases ha : a = 0 ∨ a = 2 <;> by_cases hb : b = 0 ∨ b = 1 <;>
    simp only [ha, hb, and_self, and_true, and_false, ↓reduceIte, mul_zero,
      zero_mul] at hmul ⊢
  · norm_num at hmul
    exact_mod_cast hmul
  · norm_num at hmul
    exact_mod_cast hmul
  · norm_num at hmul
    exact_mod_cast hmul
  · norm_num at hmul
    exact_mod_cast hmul

private lemma card_finset_sum_replicate {α : Type*}
    (s : Finset α) (m : α → ℕ) :
    (∑ j ∈ s, Multiset.replicate (m j) j).card = ∑ j ∈ s, m j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Multiset.card_add, Multiset.card_replicate, ih,
      Finset.sum_insert ha]

private lemma sum_map_finset_sum_replicate {α : Type*}
    (s : Finset α) (m : α → ℕ) (w : α → ℕ) :
    ((∑ j ∈ s, Multiset.replicate (m j) j).map w).sum = ∑ j ∈ s, m j * w j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Multiset.map_add, Multiset.sum_add, Multiset.map_replicate,
      Multiset.sum_replicate, smul_eq_mul, ih, Finset.sum_insert ha]

/-- $\mathcal{R}(\mathcal{H})$ in Example 2.3 has cardinality $4$ (four irreducible
constituents). -/
theorem card_dualCodeRepMultiset_example23Code :
    (dualCodeRepMultiset example23Code).card = 4 := by
  rw [dualCodeRepMultiset_def, card_finset_sum_replicate]
  have hcongr :
      (∑ j : Fin 2 → Fin (Nat.card (ConjClasses S3)),
        dualMult example23Code (externalIrrepFDRep j)) =
      ∑ j : Fin 2 → Fin (Nat.card (ConjClasses S3)),
        if (s3IrrepEquiv.symm (j 0) = 0 ∨ s3IrrepEquiv.symm (j 0) = 2) ∧
            (s3IrrepEquiv.symm (j 1) = 0 ∨ s3IrrepEquiv.symm (j 1) = 1) then 1 else 0 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : j = ![s3IrrepEquiv (s3IrrepEquiv.symm (j 0)),
        s3IrrepEquiv (s3IrrepEquiv.symm (j 1))] := by
      funext i
      fin_cases i <;> simp
    conv_lhs => rw [hj]
    rw [dualMult_example23Code_eq]
  rw [hcongr]
  let e : (Fin 2 → Fin (Nat.card (ConjClasses S3))) ≃ Fin 3 × Fin 3 :=
    { toFun := fun j ↦ (s3IrrepEquiv.symm (j 0), s3IrrepEquiv.symm (j 1))
      invFun := fun p ↦ ![s3IrrepEquiv p.1, s3IrrepEquiv p.2]
      left_inv := fun j ↦ funext fun i ↦ by fin_cases i <;> simp
      right_inv := fun p ↦ by simp }
  rw [Fintype.sum_equiv e
    (fun j ↦ if (s3IrrepEquiv.symm (j 0) = 0 ∨ s3IrrepEquiv.symm (j 0) = 2) ∧
        (s3IrrepEquiv.symm (j 1) = 0 ∨ s3IrrepEquiv.symm (j 1) = 1) then 1 else 0)
    (fun p : Fin 3 × Fin 3 ↦
      if (p.1 = 0 ∨ p.1 = 2) ∧ (p.2 = 0 ∨ p.2 = 1) then 1 else 0) fun _ ↦ rfl]
  decide

/-- The dimensions of the four constituents in $\mathcal{R}(\mathcal{H})$ sum to
$1 + 1 + 2 + 2 = 6 = |(S_3 \times S_3)/\mathcal{H}|$. -/
theorem sum_dim_dualCodeRepMultiset_example23Code :
    ((dualCodeRepMultiset example23Code).map fun j ↦
      ∏ m : Fin 2, TauCeti.characterDegree ℂ (j m)).sum = 6 := by
  rw [dualCodeRepMultiset_def, sum_map_finset_sum_replicate,
    sum_dualMult_mul_dim_eq_index, natCard_quotient_example23Code]

end Example23

/-! ### Example 4.5: Diagonal Subgroup of $S_3^n$ and $n = 4$ Expansion -/

section Example45

/-- The diagonal subgroup $\mathcal{H} = \{(\sigma, \ldots, \sigma) : \sigma \in S_3\} \le S_3^n$
from Example 4.5 (lines 370–379). -/
def diagS3Code (n : ℕ) : Subgroup (Fin n → S3) :=
  (MonoidHom.pi fun _ : Fin n ↦ MonoidHom.id S3).range

/-- Membership characterization for `diagS3Code n`. -/
@[simp]
theorem mem_diagS3Code_iff (n : ℕ) (g : Fin n → S3) :
    g ∈ diagS3Code n ↔ ∃ σ : S3, (fun _ : Fin n ↦ σ) = g :=
  Iff.rfl

private def diagS3Equiv {n : ℕ} (hn : 0 < n) : S3 ≃ diagS3Code n where
  toFun σ := ⟨fun _ ↦ σ, ⟨σ, rfl⟩⟩
  invFun h := h.1 ⟨0, hn⟩
  left_inv _ := rfl
  right_inv h := by
    obtain ⟨σ, hσ⟩ := (mem_diagS3Code_iff n h.1).mp h.2
    refine Subtype.ext (funext fun i ↦ ?_)
    exact (congrFun hσ ⟨0, hn⟩).symm.trans (congrFun hσ i)

/-- For $n \ge 1$, $|\mathrm{diag}(S_3)| = 6$. -/
theorem natCard_diagS3Code {n : ℕ} (hn : 0 < n) :
    Nat.card (diagS3Code n) = 6 := by
  rw [← Nat.card_congr (diagS3Equiv hn), Nat.card_eq_fintype_card]
  decide

private lemma s3_sum_by_conjClass {M : Type*} [AddCommMonoid M] (f : ConjClasses S3 → M) :
    ∑ σ : S3, f (ConjClasses.mk σ) =
      f (s3ConjClassEquiv 0) + 3 • f (s3ConjClassEquiv 1) + 2 • f (s3ConjClassEquiv 2) := by
  have h12 : ConjClasses.mk (Equiv.swap (1 : Fin 3) 2) = s3ConjClassEquiv 1 :=
    ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨Equiv.swap (0 : Fin 3) 2, by decide⟩)
  have h02 : ConjClasses.mk (Equiv.swap (0 : Fin 3) 2) = s3ConjClassEquiv 1 :=
    ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨Equiv.swap (1 : Fin 3) 2, by decide⟩)
  have hrotinv : ConjClasses.mk (finRotate 3)⁻¹ = s3ConjClassEquiv 2 :=
    ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨Equiv.swap (0 : Fin 3) 1, by decide⟩)
  have huniv : (Finset.univ : Finset S3) =
      {1, Equiv.swap 0 1, Equiv.swap 1 2, Equiv.swap 0 2, finRotate 3, (finRotate 3)⁻¹} := by
    ext σ
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact Equiv.Perm.fin_three_cases σ
  rw [huniv]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_pair (by decide)]
  rw [h12, h02, hrotinv]
  change f (s3ConjClassEquiv 0) + (f (s3ConjClassEquiv 1) + (f (s3ConjClassEquiv 1) +
    (f (s3ConjClassEquiv 1) + (f (s3ConjClassEquiv 2) + f (s3ConjClassEquiv 2))))) = _
  simp only [succ_nsmul, zero_nsmul, zero_add, add_assoc]

/-- Complete weight enumerator of the diagonal subgroup $\mathcal{H} \le S_3^n$ for $n \ge 1$
(line 371): $\mathrm{cwe}_{\mathcal{H}}(x_1, x_2, x_3) = x_1^n + 3x_2^n + 2x_3^n$. -/
theorem codeCWE_diagS3Code {n : ℕ} (hn : 0 < n) :
    codeCWE (diagS3Code n) s3ConjClassEquiv =
      MvPolynomial.X 0 ^ n + 3 * MvPolynomial.X 1 ^ n + 2 * MvPolynomial.X 2 ^ n := by
  classical
  rw [codeCWE_eq_sum, Fintype.sum_equiv (diagS3Equiv hn).symm _
    (fun σ : S3 ↦ MvPolynomial.X (s3ConjClassEquiv.symm (ConjClasses.mk σ)) ^ n)
    fun h ↦ by
      obtain ⟨σ, hσ⟩ := (mem_diagS3Code_iff n h.1).mp h.2
      have h0 : (diagS3Equiv hn).symm h = σ := (congrFun hσ ⟨0, hn⟩).symm
      rw [h0]
      have hprod : (∏ m : Fin n,
          (MvPolynomial.X (s3ConjClassEquiv.symm (ConjClasses.mk (h.1 m))) :
            MvPolynomial (Fin 3) ℤ)) =
          ∏ _m : Fin n, (MvPolynomial.X (s3ConjClassEquiv.symm (ConjClasses.mk σ)) :
            MvPolynomial (Fin 3) ℤ) :=
        Finset.prod_congr rfl fun m _ ↦ by rw [(congrFun hσ m).symm]
      rw [hprod, Finset.prod_const, Finset.card_univ, Fintype.card_fin]]
  rw [s3_sum_by_conjClass
    (fun C : ConjClasses S3 ↦ MvPolynomial.X (s3ConjClassEquiv.symm C) ^ n)]
  simp only [Equiv.symm_apply_apply, nsmul_eq_mul, Nat.cast_ofNat]

/-- Character table vector-matrix product for $S_3$ (line 371):
$[x_0, x_1, x_2] \cdot T = [x_0 + x_1 + 2x_2, x_0 - x_1, x_0 + x_1 - x_2]$. -/
theorem vecMul_charTableMatrix_S3 (x₀ x₁ x₂ : ℂ) :
    Matrix.vecMul ![x₀, x₁, x₂] (charTableMatrix s3ConjClassEquiv s3IrrepEquiv) =
      ![x₀ + x₁ + 2 * x₂, x₀ - x₁, x₀ + x₁ - x₂] := by
  have hc0 : Nat.card {x : Fin 3 // (1 : S3) • x = x} = 3 := by
    rw [Nat.card_eq_fintype_card]; decide
  have hc1 : Nat.card {x : Fin 3 // Equiv.swap (0 : Fin 3) 1 • x = x} = 1 := by
    rw [Nat.card_eq_fintype_card]; decide
  have hc2 : Nat.card {x : Fin 3 // finRotate 3 • x = x} = 0 := by
    rw [Nat.card_eq_fintype_card]; decide
  have hs1 : Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) = -1 := by decide
  have hs2 : Equiv.Perm.sign (finRotate 3) = 1 := by decide
  ext j
  fin_cases j
  · change dotProduct ![x₀, x₁, x₂]
        (fun i ↦ charTableMatrix s3ConjClassEquiv s3IrrepEquiv i 0) =
      x₀ + x₁ + 2 * x₂
    rw [dotProduct, Fin.sum_univ_three]
    simp only [charTableMatrix_def, TauCeti.characterTable_apply, s3ConjClassEquiv_zero,
      s3IrrepEquiv_zero, s3IrrepEquiv_one, s3IrrepEquiv_two, irreducibleCharacter_s3TrivIrrep,
      irreducibleCharacter_s3SignIrrep, irreducibleCharacter_s3StdIrrep, Equiv.Perm.sign_one,
      Units.val_one, Int.cast_one, hc0, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    norm_num
    ring
  · change dotProduct ![x₀, x₁, x₂]
        (fun i ↦ charTableMatrix s3ConjClassEquiv s3IrrepEquiv i 1) =
      x₀ - x₁
    rw [dotProduct, Fin.sum_univ_three]
    simp only [charTableMatrix_def, TauCeti.characterTable_apply, s3ConjClassEquiv_one,
      s3IrrepEquiv_zero, s3IrrepEquiv_one, s3IrrepEquiv_two, irreducibleCharacter_s3TrivIrrep,
      irreducibleCharacter_s3SignIrrep, irreducibleCharacter_s3StdIrrep, hs1, Units.val_neg,
      Units.val_one, Int.cast_neg, Int.cast_one, hc1, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    norm_num
    ring
  · change dotProduct ![x₀, x₁, x₂]
        (fun i ↦ charTableMatrix s3ConjClassEquiv s3IrrepEquiv i 2) =
      x₀ + x₁ - x₂
    rw [dotProduct, Fin.sum_univ_three]
    simp only [charTableMatrix_def, TauCeti.characterTable_apply, s3ConjClassEquiv_two,
      s3IrrepEquiv_zero, s3IrrepEquiv_one, s3IrrepEquiv_two, irreducibleCharacter_s3TrivIrrep,
      irreducibleCharacter_s3SignIrrep, irreducibleCharacter_s3StdIrrep, hs2, Units.val_one,
      Int.cast_one, hc2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
    ring

private lemma aeval_dualCodeCWE_diagS3Code_alg {R : Type*} [CommRing R] [Algebra ℂ R]
    {n : ℕ} (hn : 0 < n) (x₀ x₁ x₂ : R) :
    6 * MvPolynomial.aeval ![x₀, x₁, x₂] (dualCodeCWE (diagS3Code n) s3IrrepEquiv) =
      (x₀ + x₁ + 2 * x₂) ^ n + 3 * (x₀ - x₁) ^ n + 2 * (x₀ + x₁ - x₂) ^ n := by
  classical
  let v : Fin 3 → R := ![x₀, x₁, x₂]
  have hcard : (Nat.card (diagS3Code n) : ℂ) = 6 := by
    exact_mod_cast natCard_diagS3Code hn
  rw [dualCodeCWE_def, map_sum, Finset.mul_sum]
  have hterm : ∀ j : Fin n → Fin 3,
      6 * MvPolynomial.aeval v
          (MvPolynomial.C (dualMult (diagS3Code n)
            (externalIrrepFDRep (s3IrrepEquiv ∘ j)) : ℤ) *
            ∏ m : Fin n, MvPolynomial.X (j m)) =
        ∑ σ : S3, ∏ m : Fin n,
          algebraMap ℂ R (TauCeti.irreducibleCharacter ℂ (s3IrrepEquiv (j m)) σ) * v (j m) := by
    intro j
    rw [map_mul, MvPolynomial.aeval_C, map_prod]
    have hm :
        algebraMap ℤ R (dualMult (diagS3Code n) (externalIrrepFDRep (s3IrrepEquiv ∘ j)) : ℤ) =
          algebraMap ℂ R (dualMult (diagS3Code n) (externalIrrepFDRep (s3IrrepEquiv ∘ j)) : ℂ) := by
      simp
    have hcoeff :
        (6 : R) * algebraMap ℤ R
            (dualMult (diagS3Code n) (externalIrrepFDRep (s3IrrepEquiv ∘ j)) : ℤ) =
          algebraMap ℂ R
            ((Nat.card (diagS3Code n) : ℂ) *
              (dualMult (diagS3Code n) (externalIrrepFDRep (s3IrrepEquiv ∘ j)) : ℂ)) := by
      rw [hm, hcard, map_mul, map_ofNat]
    rw [← mul_assoc, hcoeff, natCard_mul_dualMult, finsum_eq_sum_of_fintype,
      Fintype.sum_equiv (diagS3Equiv hn).symm _
        (fun σ : S3 ↦ (externalIrrepFDRep (s3IrrepEquiv ∘ j)).character (fun _ ↦ σ))
        fun h ↦ by
          obtain ⟨σ, hσ⟩ := (mem_diagS3Code_iff n h.1).mp h.2
          have h0 : (diagS3Equiv hn).symm h = σ := (congrFun hσ ⟨0, hn⟩).symm
          rw [h0]
          congr 1
          exact funext fun m ↦ (congrFun hσ m).symm,
      map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [character_externalIrrepFDRep, map_prod]
    simp only [Function.comp_apply, MvPolynomial.aeval_X]
    rw [← Finset.prod_mul_distrib]
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j]
  rw [Finset.sum_comm]
  have hprod : ∀ σ : S3,
      (∑ j : Fin n → Fin 3, ∏ m : Fin n,
        algebraMap ℂ R (TauCeti.irreducibleCharacter ℂ (s3IrrepEquiv (j m)) σ) * v (j m)) =
        (algebraMap ℂ R
          (Matrix.vecMul ![1, 0, 0] (charTableMatrix s3ConjClassEquiv s3IrrepEquiv)
            (s3ConjClassEquiv.symm (ConjClasses.mk σ))) * x₀ +
         algebraMap ℂ R
          (Matrix.vecMul ![0, 1, 0] (charTableMatrix s3ConjClassEquiv s3IrrepEquiv)
            (s3ConjClassEquiv.symm (ConjClasses.mk σ))) * x₁ +
         algebraMap ℂ R
          (Matrix.vecMul ![0, 0, 1] (charTableMatrix s3ConjClassEquiv s3IrrepEquiv)
            (s3ConjClassEquiv.symm (ConjClasses.mk σ))) * x₂) ^ n := by
    intro σ
    rw [← Fintype.prod_sum (fun (_ : Fin n) (k : Fin 3) ↦
      algebraMap ℂ R (TauCeti.irreducibleCharacter ℂ (s3IrrepEquiv k) σ) * v k)]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    rw [Fin.sum_univ_three]
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_three, charTableMatrix_def,
      Equiv.apply_symm_apply, TauCeti.characterTable_apply, v, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    ring
  rw [Finset.sum_congr rfl fun σ _ ↦ hprod σ]
  rw [s3_sum_by_conjClass (fun C : ConjClasses S3 ↦
    (algebraMap ℂ R
      (Matrix.vecMul ![1, 0, 0] (charTableMatrix s3ConjClassEquiv s3IrrepEquiv)
        (s3ConjClassEquiv.symm C)) * x₀ +
     algebraMap ℂ R
      (Matrix.vecMul ![0, 1, 0] (charTableMatrix s3ConjClassEquiv s3IrrepEquiv)
        (s3ConjClassEquiv.symm C)) * x₁ +
     algebraMap ℂ R
      (Matrix.vecMul ![0, 0, 1] (charTableMatrix s3ConjClassEquiv s3IrrepEquiv)
        (s3ConjClassEquiv.symm C)) * x₂) ^ n)]
  simp only [Equiv.symm_apply_apply, vecMul_charTableMatrix_S3,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, nsmul_eq_mul, Nat.cast_ofNat]
  simp only [map_add, map_sub, map_mul, map_one, map_zero]
  have h2 : algebraMap ℂ R 2 = 2 := by
    rw [← one_add_one_eq_two, map_add, map_one, one_add_one_eq_two]
  rw [h2]
  ring

/-- Complete weight enumerator identity for $\mathcal{R}(\mathcal{H})$ in Example 4.5 (line 372):
$6\,\mathrm{cwe}_{\mathcal{R}(\mathcal{H})}(x_0, x_1, x_2) =
(x_0 + x_1 + 2x_2)^n + 3(x_0 - x_1)^n + 2(x_0 + x_1 - x_2)^n$. -/
theorem dualCodeCWE_diagS3Code (n : ℕ) (x₀ x₁ x₂ : ℂ) :
    6 * MvPolynomial.aeval ![x₀, x₁, x₂] (dualCodeCWE (diagS3Code n) s3IrrepEquiv) =
      (x₀ + x₁ + 2 * x₂) ^ n + 3 * (x₀ - x₁) ^ n + 2 * (x₀ + x₁ - x₂) ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hcard : Nat.card ((Fin 0 → S3) ⧸ diagS3Code 0) = 1 := by
      rw [Nat.card_eq_one_iff_exists]
      refine ⟨1, fun q ↦ ?_⟩
      induction q using QuotientGroup.induction_on with
      | H g =>
        have hg : g = 1 := funext fun i ↦ Fin.elim0 i
        subst hg
        rfl
    have hpoly : dualCodeCWE (diagS3Code 0) s3IrrepEquiv = 1 := by
      rw [dualCodeCWE_def, Fintype.sum_unique]
      simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
      have hsum := sum_dualMult_mul_dim_eq_index (diagS3Code 0)
      rw [hcard, Fintype.sum_unique] at hsum
      simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] at hsum
      have hfn :
          ∀ f : Fin 0 → Fin 3,
            dualMult (diagS3Code 0) (externalIrrepFDRep (s3IrrepEquiv ∘ f)) = 1 := by
        intro f
        rw [← hsum]
        exact congrArg (fun g ↦ dualMult (diagS3Code 0) (externalIrrepFDRep g))
          (funext fun i ↦ Fin.elim0 i)
      rw [hfn]
      simp
    rw [hpoly]
    norm_num
  · exact aeval_dualCodeCWE_diagS3Code_alg hn x₀ x₁ x₂

private lemma aeval_X_eq_map_intCast (p : MvPolynomial (Fin 3) ℤ) :
    MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2] p =
      MvPolynomial.map (Int.castRingHom ℂ) p := by
  induction p using MvPolynomial.induction_on' with
  | monomial d c =>
    simp [Finsupp.prod_pow, Fin.prod_univ_three, MvPolynomial.monomial_eq]
  | add p q ihp ihq =>
    simp [map_add, ihp, ihq]

/-- Polynomial expansion of $\mathrm{cwe}_{\mathcal{R}(\mathcal{H})}$ for $n = 4$ in Example 4.5
(line 375). -/
theorem dualCodeCWE_diagS3Code_four :
    dualCodeCWE (diagS3Code 4) s3IrrepEquiv =
      MvPolynomial.X 0 ^ 4 + 6 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 +
        6 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 2 ^ 2 +
        12 * MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 ^ 2 +
        4 * MvPolynomial.X 0 * MvPolynomial.X 2 ^ 3 + MvPolynomial.X 1 ^ 4 +
        6 * MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 ^ 2 +
        4 * MvPolynomial.X 1 * MvPolynomial.X 2 ^ 3 + 3 * MvPolynomial.X 2 ^ 4 := by
  let P : MvPolynomial (Fin 3) ℤ :=
    MvPolynomial.X 0 ^ 4 + 6 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 +
      6 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 2 ^ 2 +
      12 * MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 ^ 2 +
      4 * MvPolynomial.X 0 * MvPolynomial.X 2 ^ 3 + MvPolynomial.X 1 ^ 4 +
      6 * MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 ^ 2 +
      4 * MvPolynomial.X 1 * MvPolynomial.X 2 ^ 3 + 3 * MvPolynomial.X 2 ^ 4
  change dualCodeCWE (diagS3Code 4) s3IrrepEquiv = P
  have h4 := aeval_dualCodeCWE_diagS3Code_alg (R := MvPolynomial (Fin 3) ℂ) (by omega : 0 < 4)
    (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2)
  have h4' :
      (6 : MvPolynomial (Fin 3) ℂ) *
          MvPolynomial.map (Int.castRingHom ℂ) (dualCodeCWE (diagS3Code 4) s3IrrepEquiv) =
        (MvPolynomial.X 0 + MvPolynomial.X 1 + 2 * MvPolynomial.X 2) ^ 4 +
          3 * (MvPolynomial.X 0 - MvPolynomial.X 1) ^ 4 +
          2 * (MvPolynomial.X 0 + MvPolynomial.X 1 - MvPolynomial.X 2) ^ 4 := by
    convert h4 using 2
    exact (aeval_X_eq_map_intCast _).symm
  have hring :
      (MvPolynomial.X (0 : Fin 3) + MvPolynomial.X 1 + 2 * MvPolynomial.X 2 :
          MvPolynomial (Fin 3) ℂ) ^ 4 +
        3 * (MvPolynomial.X 0 - MvPolynomial.X 1) ^ 4 +
        2 * (MvPolynomial.X 0 + MvPolynomial.X 1 - MvPolynomial.X 2) ^ 4 =
      6 * MvPolynomial.map (Int.castRingHom ℂ) P := by
    simp only [P, map_add, map_mul, map_pow, map_ofNat, MvPolynomial.map_X]
    ring
  rw [hring] at h4'
  have hcancel :
      MvPolynomial.map (Int.castRingHom ℂ) (dualCodeCWE (diagS3Code 4) s3IrrepEquiv) =
        MvPolynomial.map (Int.castRingHom ℂ) P :=
    mul_left_cancel₀ (by norm_num : (6 : MvPolynomial (Fin 3) ℂ) ≠ 0) h4'
  exact MvPolynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective hcancel

/-- For $n = 4$, the irreducible representation $t \otimes t \otimes t \otimes t$ appears with
multiplicity $3$ in $\mathcal{R}(\mathcal{H})$ (line 377), showing $\mathcal{R}(\mathcal{H})$ is a
multiset rather than a set. -/
theorem dualMult_diagS3Code_four_t_pow_four :
    dualMult (diagS3Code 4) (externalIrrepFDRep (fun _ : Fin 4 ↦ s3IrrepEquiv 2)) = 3 := by
  have hcoeff := congrArg (fun p : MvPolynomial (Fin 3) ℤ ↦ p.coeff (Finsupp.single 2 4))
    dualCodeCWE_diagS3Code_four
  have hX : ∀ i : Fin 3,
      (MvPolynomial.X i : MvPolynomial (Fin 3) ℤ) = MvPolynomial.monomial (Finsupp.single i 1) 1 :=
    fun _ ↦ rfl
  have hmon : ∀ (i : Fin 3) (k : ℕ),
      (MvPolynomial.X i : MvPolynomial (Fin 3) ℤ) ^ k =
        MvPolynomial.monomial (Finsupp.single i k) 1 := by
    intro i k
    rw [hX, MvPolynomial.monomial_pow, one_pow, Finsupp.smul_single, smul_eq_mul, mul_one]
  have hlhs :
      (dualCodeCWE (diagS3Code 4) s3IrrepEquiv).coeff (Finsupp.single (2 : Fin 3) 4) =
        (dualMult (diagS3Code 4) (externalIrrepFDRep (fun _ : Fin 4 ↦ s3IrrepEquiv 2)) : ℤ) := by
    rw [dualCodeCWE_def, MvPolynomial.coeff_sum]
    have hprod_eq : ∀ j : Fin 4 → Fin 3,
        (∏ m : Fin 4, MvPolynomial.X (j m) : MvPolynomial (Fin 3) ℤ) =
          MvPolynomial.monomial
            (Finsupp.single (j 0) 1 + Finsupp.single (j 1) 1 +
              Finsupp.single (j 2) 1 + Finsupp.single (j 3) 1) 1 := by
      intro j
      rw [Fin.prod_univ_four]
      simp only [hX, MvPolynomial.monomial_mul_monomial, mul_one]
    simp_rw [hprod_eq, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single (fun _ : Fin 4 ↦ (2 : Fin 3))]
    · have hsum2 :
          Finsupp.single (2 : Fin 3) 1 + Finsupp.single 2 1 +
            Finsupp.single 2 1 + Finsupp.single 2 1 = Finsupp.single 2 4 := by
        ext p
        fin_cases p <;> simp
      rw [ite_eq_left hsum2]
      rfl
    · intro j _ hjne
      refine ite_eq_right fun hsum ↦ hjne (funext fun m ↦ ?_)
      have h0 := congrFun (congrArg DFunLike.coe hsum) (j m)
      simp only [Finsupp.coe_add, Pi.add_apply] at h0
      by_contra hne2
      have hr : Finsupp.single (2 : Fin 3) 4 (j m) = 0 :=
        Finsupp.single_eq_of_ne hne2
      rw [hr] at h0
      fin_cases m <;> simp at h0
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ _))
  have hrhs :
      (MvPolynomial.X (0 : Fin 3) ^ 4 + 6 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 +
        6 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 2 ^ 2 +
        12 * MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 ^ 2 +
        4 * MvPolynomial.X 0 * MvPolynomial.X 2 ^ 3 + MvPolynomial.X 1 ^ 4 +
        6 * MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 ^ 2 +
        4 * MvPolynomial.X 1 * MvPolynomial.X 2 ^ 3 +
        3 * MvPolynomial.X 2 ^ 4 : MvPolynomial (Fin 3) ℤ).coeff (Finsupp.single 2 4) = 3 := by
    have h6 : (6 : MvPolynomial (Fin 3) ℤ) = MvPolynomial.C 6 := rfl
    have h12 : (12 : MvPolynomial (Fin 3) ℤ) = MvPolynomial.C 12 := rfl
    have h4 : (4 : MvPolynomial (Fin 3) ℤ) = MvPolynomial.C 4 := rfl
    have h3 : (3 : MvPolynomial (Fin 3) ℤ) = MvPolynomial.C 3 := rfl
    simp only [hmon]
    simp only [hX, h6, h12, h4, h3, MvPolynomial.C_mul_monomial,
      MvPolynomial.monomial_mul_monomial, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      MvPolynomial.coeff_monomial, Finsupp.ext_iff, Fin.forall_fin_succ,
      IsEmpty.forall_iff, and_true, Finsupp.single_apply, Fin.isValue, Fin.reduceEq,
      ↓reduceIte]
    norm_num
  rw [hlhs, hrhs] at hcoeff
  exact_mod_cast hcoeff

end Example45

/-! ### Joint Non-Vacuity on a Genuine Nonabelian Group Code -/

section NonVacuity

/-- $S_3$ is nonabelian. -/
theorem not_isMulCommutative_S3 : ¬ IsMulCommutative S3 := by
  intro hcomm
  have h := hcomm.is_comm.comm (Equiv.swap (0 : Fin 3) 1) (Equiv.swap 1 2)
  revert h
  decide

/-- The rate of `example23Code` is $\log_6 6 = 1$. -/
theorem codeRate_example23Code : codeRate example23Code = 1 := by
  rw [codeRate_def, natCard_example23Code, Nat.card_eq_fintype_card]
  have hS3 : Fintype.card S3 = 6 := by decide
  rw [hS3]
  exact Real.logb_self_eq_one (by norm_num)

/-- Joint non-vacuity witness: there exists a genuine nonabelian finite group $\Gamma = S_3$,
index set $\iota = \mathrm{Fin}\,2$, and proper nontrivial group code $\mathcal{H} \le \Gamma^\iota$
with $1 < |\mathcal{H}|$, $\mathcal{H} < \top$, $0 < r'(\mathcal{H}) < |\iota|$, and
$|\mathcal{R}(\mathcal{H})| \ge 3$. -/
theorem exists_nonabelian_groupCode_nonvacuous :
    ∃ (Γ : Type) (_ : Group Γ) (_ : Fintype Γ) (_ : DecidableEq Γ)
      (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι)
      (H : Subgroup (ι → Γ)),
      ¬ IsMulCommutative Γ ∧
      1 < Nat.card H ∧
      H < ⊤ ∧
      0 < codeRate H ∧
      codeRate H < Fintype.card ι ∧
      3 ≤ (dualCodeRepMultiset H).card := by
  refine ⟨S3, inferInstance, inferInstance, inferInstance,
    Fin 2, inferInstance, inferInstance, example23Code,
    not_isMulCommutative_S3, ?_, ?_, ?_, ?_, ?_⟩
  · rw [natCard_example23Code]
    norm_num
  · refine lt_of_le_of_ne le_top fun htop ↦ ?_
    have hcard := congrArg (fun K : Subgroup (Fin 2 → S3) ↦ Nat.card K) htop
    rw [natCard_example23Code, Subgroup.card_top, Nat.card_fun, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card] at hcard
    have hS3 : Fintype.card S3 = 6 := by decide
    have h2 : Fintype.card (Fin 2) = 2 := Fintype.card_fin 2
    rw [hS3, h2] at hcard
    norm_num at hcard
  · rw [codeRate_example23Code]
    norm_num
  · rw [codeRate_example23Code, Fintype.card_fin]
    norm_num
  · rw [card_dualCodeRepMultiset_example23Code]
    norm_num

end NonVacuity

end Papers.arxiv_2402_17597
