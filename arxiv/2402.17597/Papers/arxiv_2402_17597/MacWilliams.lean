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

public import Mathlib.GroupTheory.FiniteAbelian.Duality
public import Papers.arxiv_2402_17597.Basic
public import Papers.arxiv_2402_17597.DualCode
public import TauCeti.InformationTheory.Coding.MacWilliams.Normalized

import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.GroupTheory.FiniteAbelian.CharacterOrthogonality


/-!
# MacWilliams Identities for Group Codes and Representation-Theoretic Duals

Formalizes Section 2.2's abelian character-duality correspondence and all four MacWilliams
identities of Section 4 of *A duality for nonabelian group codes* (`arXiv:2402.17597v1`):
1. Theorem 4.1 (`\label{MWLinear1}`): first MacWilliams identity for linear codes over
   $\mathbb{F}_q$.
2. Theorem 4.2: first MacWilliams identity relating the one-variable weight enumerator
   $W_{\mathcal{R}(\mathcal{H})}(z)$ of the representation-theoretic dual to $W_{\mathcal{H}}(z)$.
3. Section 2.2 & Theorem 4.3 (`\label{MWAbelian2}`): for a finite abelian group $\Gamma$ with
   character isomorphism $\phi : \widehat{\Gamma} \xrightarrow{\sim} \Gamma$, equivalence between
   $\mathcal{R}(\mathcal{H})$ and the classical dual subgroup $\mathcal{H}^\perp$, equality of
   their weight enumerators, and the second MacWilliams identity for abelian group codes.
4. Theorem 4.4 (`\label{NewMacWilliams}`): second MacWilliams identity relating the complete
   weight enumerator $\mathrm{cwe}_{\mathcal{R}(\mathcal{H})}(x_1, \ldots, x_k)$ to
   $\mathrm{cwe}_{\mathcal{H}}(\overline{v})$ via Frobenius reciprocity and the character table
   matrix $T$.

## Main declarations

* `Papers.arxiv_2402_17597.macwilliams_linear_first`: Theorem 4.1 (`\label{MWLinear1}`).
* `Papers.arxiv_2402_17597.natCard_mul_aeval_dualWeightPoly`,
  `Papers.arxiv_2402_17597.macwilliams_group_first`,
  `Papers.arxiv_2402_17597.macwilliams_group_first_of_mem_Ioo`: Theorem 4.2 (first MacWilliams
  identity for group codes).
* `Papers.arxiv_2402_17597.aeval_dualCodeCWE`,
  `Papers.arxiv_2402_17597.natCard_mul_aeval_dualCodeCWE`,
  `Papers.arxiv_2402_17597.macwilliams_group_cwe`: Theorem 4.4 (`\label{NewMacWilliams}`).
* `Papers.arxiv_2402_17597.conjClassesEquivSelf`,
  `Papers.arxiv_2402_17597.monoidHomEquivIrrepIndex`,
  `Papers.arxiv_2402_17597.abelianDualSubgroup`,
  `Papers.arxiv_2402_17597.dualMult_externalIrrepFDRep_abelian_of_mem`,
  `Papers.arxiv_2402_17597.dualMult_externalIrrepFDRep_abelian_of_notMem`,
  `Papers.arxiv_2402_17597.dualMult_externalIrrepFDRep_abelian_ne_zero_iff`,
  `Papers.arxiv_2402_17597.dualWeightPoly_eq_codeWeightPoly_abelianDualSubgroup`,
  `Papers.arxiv_2402_17597.dualCodeCWE_eq_codeCWE_abelianDualSubgroup`,
  `Papers.arxiv_2402_17597.macwilliams_abelian_first`,
  `Papers.arxiv_2402_17597.macwilliams_abelian_cwe`: Section 2.2 abelian duality and Theorem 4.3
  (`\label{MWAbelian2}`).

## Source correspondence

* `MacWilliamsPaper_V3.tex` (`arXiv:2402.17597v1`, Section 2.2
  lines 187–188 & 205, and Section 4 lines 293–365): Theorems 4.1, 4.2, 4.3, and 4.4.
-/

public section

namespace Papers.arxiv_2402_17597

open TauCeti

/-! ### Theorem 4.1: First MacWilliams Identity for Linear Codes -/

section LinearMacWilliams

private theorem aeval_one_pair_weightEnumerator {ι : Type*} {β : ι → Type*} [Fintype ι]
    [∀ i, Zero (β i)] [∀ i, DecidableEq (β i)] (C : Set (∀ i, β i))
    {A : Type*} [CommRing A] (t : A) :
    MvPolynomial.aeval ![1, t] C.weightEnumerator = Polynomial.aeval t C.weightPolynomial := by
  have h := congrArg (Polynomial.aeval t) (Set.aeval_weightEnumerator C)
  rw [← h, MvPolynomial.aeval_def, MvPolynomial.aeval_def, ← AlgHom.coe_toRingHom,
    MvPolynomial.hom_eval₂]
  congr 1
  · exact Subsingleton.elim _ _
  · ext i
    fin_cases i <;> simp

private lemma aeval_smul_of_isHomogeneous {σ R S : Type*} [CommSemiring R] [CommRing S]
    [Algebra R S] {φ : MvPolynomial σ R} {n : ℕ} (hφ : φ.IsHomogeneous n)
    (c : S) (f : σ → S) :
    MvPolynomial.aeval (c • f) φ = c ^ n * MvPolynomial.aeval f φ := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq,
    MvPolynomial.eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hdeg : ∑ i ∈ d.support, d i = n := by
    simpa [Finsupp.weight_apply, Finsupp.sum] using hφ (MvPolynomial.mem_support_iff.mp hd)
  have hprod : (∏ i ∈ d.support, (c • f) i ^ d i) = c ^ n * (∏ i ∈ d.support, f i ^ d i) := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, hdeg]
  rw [hprod]
  ring

/-- **Theorem 4.1 (MacWilliams #1)**: first MacWilliams identity for a linear code
`C : LinearCode F ι` over a finite field `F`, relating the weight polynomial of the Euclidean dual
`Submodule.euclideanDual C` to that of `C`. -/
theorem macwilliams_linear_first {F ι : Type*} [Field F] [Finite F] [DecidableEq F]
    [Fintype ι] (C : LinearCode F ι) {z : ℝ} (hz : 1 + ((Nat.card F : ℝ) - 1) * z ≠ 0) :
    Polynomial.aeval z (Submodule.euclideanDual C : Set (ι → F)).weightPolynomial =
      (Nat.card F : ℝ) ^ (-(Module.finrank F C : ℝ)) *
        (1 + ((Nat.card F : ℝ) - 1) * z) ^ Fintype.card ι *
        Polynomial.aeval ((1 - z) / (1 + ((Nat.card F : ℝ) - 1) * z))
          (C : Set (ι → F)).weightPolynomial := by
  let q : ℝ := Nat.card F
  let a : ℝ := 1 + (q - 1) * z
  have ha : a ≠ 0 := hz
  have hmw := Submodule.aeval_weightEnumerator_euclideanDual C (1 : ℝ) z
  rw [aeval_one_pair_weightEnumerator, Rat.smul_def, Rat.cast_inv, Rat.cast_natCast] at hmw
  have hvec : (![1 + (q - 1) * z, 1 - z] : Fin 2 → ℝ) =
      a • ![1, (1 - z) / a] := by
    ext i
    fin_cases i
    · simp [a]
    · simp [a, mul_div_cancel₀ _ ha]
  have hhom : MvPolynomial.aeval ![1 + (q - 1) * z, 1 - z]
      (C : Set (ι → F)).weightEnumerator =
      a ^ Fintype.card ι *
        Polynomial.aeval ((1 - z) / a) (C : Set (ι → F)).weightPolynomial := by
    rw [hvec, aeval_smul_of_isHomogeneous (Set.isHomogeneous_weightEnumerator (C : Set (ι → F))),
      aeval_one_pair_weightEnumerator]
  have hcard : (Nat.card C : ℝ)⁻¹ = q ^ (-(Module.finrank F C : ℝ)) := by
    have hqpos : (0 : ℝ) < q := by
      dsimp [q]
      exact_mod_cast Nat.card_pos (α := F)
    rw [Module.natCard_eq_pow_finrank (K := F) (V := C), Nat.cast_pow,
      Real.rpow_neg hqpos.le, Real.rpow_natCast]
  rw [hmw]
  dsimp only [q] at hhom hcard ⊢
  rw [hhom, hcard, mul_assoc]

end LinearMacWilliams

/-! ### Theorem 4.2: First MacWilliams Identity for Group Codes -/

section GroupMacWilliamsFirst

private theorem isConj_one_right_iff {Γ : Type*} [Group Γ] (g : Γ) :
    IsConj g 1 ↔ g = 1 :=
  ⟨fun ⟨c, hc⟩ ↦ mul_left_cancel (hc.trans (by simp)), fun h ↦ by subst h; exact IsConj.refl 1⟩

private theorem sum_characterDegree_mul_characterTable {Γ : Type*} [Group Γ] [Finite Γ]
    [DecidableEq Γ] (g : Γ) :
    ∑ i : Fin (Nat.card (ConjClasses Γ)),
        (TauCeti.characterDegree ℂ i : ℂ) *
          TauCeti.characterTable ℂ Γ i (ConjClasses.mk g) =
      if g = 1 then (Nat.card Γ : ℂ) else 0 := by
  have horth := TauCeti.sum_characterTable_mul_characterTable_inv (k := ℂ) g 1
  simp only [inv_one, TauCeti.characterTable_one, mul_comm, isConj_one_right_iff] at horth
  by_cases hg : g = 1
  · subst hg
    have hcard : Nat.card (ConjClasses.mk (1 : Γ)).carrier = 1 := by
      rw [Nat.card_eq_one_iff_exists]
      refine ⟨⟨1, ⟨1, by simp⟩⟩, fun x ↦ Subtype.ext ?_⟩
      obtain ⟨c, hc⟩ := x.2
      exact mul_left_cancel (by simpa using hc.symm : c * x.1 = c * 1)
    rw [ite_eq_left rfl] at horth ⊢
    rw [horth, hcard]
    simp
  · rw [ite_eq_right hg] at horth ⊢
    exact horth

private theorem sum_characterDegree_mul_characterTable_mul_ite {Γ : Type*} [Group Γ] [Finite Γ]
    [DecidableEq Γ] (g : Γ) (z : ℂ) :
    ∑ i : Fin (Nat.card (ConjClasses Γ)),
        (TauCeti.characterDegree ℂ i : ℂ) *
          TauCeti.characterTable ℂ Γ i (ConjClasses.mk g) *
          (if i = trivIndex Γ then (1 : ℂ) else z) =
      if g = 1 then 1 + ((Nat.card Γ : ℂ) - 1) * z else 1 - z := by
  have hterm : ∀ i : Fin (Nat.card (ConjClasses Γ)),
      (TauCeti.characterDegree ℂ i : ℂ) *
        TauCeti.characterTable ℂ Γ i (ConjClasses.mk g) *
        (if i = trivIndex Γ then (1 : ℂ) else z) =
      z * ((TauCeti.characterDegree ℂ i : ℂ) *
        TauCeti.characterTable ℂ Γ i (ConjClasses.mk g)) +
        (if i = trivIndex Γ then 1 - z else 0) := by
    intro i
    by_cases hi : i = trivIndex Γ
    · subst hi
      rw [ite_eq_left rfl, ite_eq_left rfl, characterDegree_trivIndex, TauCeti.characterTable_apply,
        irreducibleCharacter_trivIndex]
      ring
    · rw [ite_eq_right hi, ite_eq_right hi]
      ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_characterDegree_mul_characterTable, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  by_cases hg : g = 1
  · rw [ite_eq_left hg, ite_eq_left hg]
    ring
  · rw [ite_eq_right hg, ite_eq_right hg]
    ring

private theorem prod_singleCoord_eq_pow {ι Γ : Type*} [Fintype ι] [Group Γ] [Finite Γ]
    (h : ι → Γ) (z : ℂ) :
    (∏ m : ι,
      ∑ i : Fin (Nat.card (ConjClasses Γ)),
        (TauCeti.characterDegree ℂ i : ℂ) *
          TauCeti.characterTable ℂ Γ i (ConjClasses.mk (h m)) *
          (if i = trivIndex Γ then (1 : ℂ) else z)) =
      (1 + ((Nat.card Γ : ℂ) - 1) * z) ^ (Fintype.card ι - codeWeight h) *
        (1 - z) ^ codeWeight h := by
  classical
  simp_rw [sum_characterDegree_mul_characterTable_mul_ite]
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun m : ι ↦ h m = 1)]
  have h1 : (∏ m : {m : ι // h m = 1},
      if h m.1 = 1 then 1 + ((Nat.card Γ : ℂ) - 1) * z else 1 - z) =
      (1 + ((Nat.card Γ : ℂ) - 1) * z) ^ Fintype.card {m : ι // h m = 1} := by
    rw [Finset.prod_congr rfl fun m _ ↦ ite_eq_left m.2, Finset.prod_const, Finset.card_univ]
  have h2 : (∏ m : {m : ι // ¬ h m = 1},
      if h m.1 = 1 then 1 + ((Nat.card Γ : ℂ) - 1) * z else 1 - z) =
      (1 - z) ^ Fintype.card {m : ι // h m ≠ 1} := by
    rw [Finset.prod_congr rfl fun m _ ↦ ite_eq_right m.2, Finset.prod_const, Finset.card_univ]
  have hcompl : Fintype.card {m : ι // h m = 1} = Fintype.card {m : ι // ¬ h m ≠ 1} :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ not_not.symm)
  have hc1 : Fintype.card {m : ι // h m = 1} = Fintype.card ι - codeWeight h := by
    rw [hcompl, Fintype.card_subtype_compl, Fintype.card_subtype, codeWeight_eq_hammingDist,
      hammingDist]
    rfl
  have hc2 : Fintype.card {m : ι // h m ≠ 1} = codeWeight h := by
    rw [codeWeight_eq_hammingDist, hammingDist, Fintype.card_subtype]
    rfl
  rw [h1, h2, hc1, hc2]

private theorem prod_ite_trivIndex_eq_pow {ι Γ : Type*} [Fintype ι] [Group Γ] [Finite Γ]
    (j : ι → Fin (Nat.card (ConjClasses Γ))) (z : ℂ) :
    (∏ m : ι, (if j m = trivIndex Γ then (1 : ℂ) else z)) = z ^ dualWordWeight j := by
  classical
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun m : ι ↦ j m = trivIndex Γ)]
  have h1 : (∏ m : {m : ι // j m = trivIndex Γ},
      if j m.1 = trivIndex Γ then (1 : ℂ) else z) = 1 :=
    Finset.prod_eq_one fun m _ ↦ ite_eq_left m.2
  have h2 : (∏ m : {m : ι // ¬ j m = trivIndex Γ},
      if j m.1 = trivIndex Γ then (1 : ℂ) else z) = z ^ dualWordWeight j := by
    rw [Finset.prod_congr rfl fun m _ ↦ ite_eq_right m.2, Finset.prod_const, Finset.card_univ]
    rfl
  rw [h1, h2, one_mul]

/-- Cleared-denominator identity in `ℂ` for the one-variable dual weight enumerator of any finite
group code `H ≤ (ι → Γ)`, valid for every `z : ℂ`. -/
theorem natCard_mul_aeval_dualWeightPoly {ι Γ : Type*} [Fintype ι] [Group Γ] [Finite Γ]
    (H : Subgroup (ι → Γ)) (z : ℂ) :
    (Nat.card H : ℂ) * Polynomial.aeval z (dualWeightPoly H) =
      ∑ᶠ h : H, (1 + ((Nat.card Γ : ℂ) - 1) * z) ^ (Fintype.card ι - codeWeight h.1) *
        (1 - z) ^ codeWeight h.1 := by
  classical
  let _ : Fintype H := Fintype.ofFinite H
  rw [finsum_eq_sum_of_fintype]
  calc
    (Nat.card H : ℂ) * Polynomial.aeval z (dualWeightPoly H)
      = ∑ j : ι → Fin (Nat.card (ConjClasses Γ)),
          ((Nat.card H : ℂ) * (dualMult H (externalIrrepFDRep j) : ℂ)) *
            ((∏ m : ι, (TauCeti.characterDegree ℂ (j m) : ℂ)) * z ^ dualWordWeight j) := by
          rw [dualWeightPoly_aeval, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          push_cast
          ring
    _ = ∑ j : ι → Fin (Nat.card (ConjClasses Γ)),
          (∑ h : H, (externalIrrepFDRep j).character h.1) *
            ((∏ m : ι, (TauCeti.characterDegree ℂ (j m) : ℂ)) * z ^ dualWordWeight j) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [natCard_mul_dualMult, finsum_eq_sum_of_fintype]
    _ = ∑ j : ι → Fin (Nat.card (ConjClasses Γ)), ∑ h : H,
          ∏ m : ι, (TauCeti.characterDegree ℂ (j m) : ℂ) *
            TauCeti.characterTable ℂ Γ (j m) (ConjClasses.mk (h.1 m)) *
            (if j m = trivIndex Γ then (1 : ℂ) else z) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun h _ ↦ ?_
          rw [character_externalIrrepFDRep, ← prod_ite_trivIndex_eq_pow,
            ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun m _ ↦ ?_
          rw [TauCeti.characterTable_apply]
          ring
    _ = ∑ h : H, ∏ m : ι,
          ∑ i : Fin (Nat.card (ConjClasses Γ)),
            (TauCeti.characterDegree ℂ i : ℂ) *
              TauCeti.characterTable ℂ Γ i (ConjClasses.mk (h.1 m)) *
              (if i = trivIndex Γ then (1 : ℂ) else z) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun h _ ↦ ?_
          rw [Fintype.prod_sum]
    _ = ∑ h : H,
          (1 + ((Nat.card Γ : ℂ) - 1) * z) ^ (Fintype.card ι - codeWeight h.1) *
            (1 - z) ^ codeWeight h.1 := by
          convert Finset.sum_congr rfl fun (h : H) _ ↦ prod_singleCoord_eq_pow h.1 z

/-- **Theorem 4.2**: first MacWilliams identity relating the one-variable weight enumerator
`W_{R(H)}(z)` of the representation-theoretic dual to `W_H(z)`, for all `z : ℝ` with
`1 + (|Γ| - 1) * z ≠ 0`. -/
theorem macwilliams_group_first {ι Γ : Type*} [Fintype ι] [Group Γ] [Finite Γ]
    [Nontrivial Γ] (H : Subgroup (ι → Γ)) {z : ℝ}
    (hz : 1 + ((Nat.card Γ : ℝ) - 1) * z ≠ 0) :
    Polynomial.aeval z (dualWeightPoly H) =
      (Nat.card Γ : ℝ) ^ (-codePolymatroidRank H Finset.univ) *
        (1 + ((Nat.card Γ : ℝ) - 1) * z) ^ Fintype.card ι *
        Polynomial.aeval ((1 - z) / (1 + ((Nat.card Γ : ℝ) - 1) * z)) (codeWeightPoly H) := by
  classical
  let _ : Fintype H := Fintype.ofFinite H
  let q : ℝ := Nat.card Γ
  let a : ℝ := 1 + (q - 1) * z
  have ha : a ≠ 0 := hz
  have hC := natCard_mul_aeval_dualWeightPoly H (z : ℂ)
  rw [finsum_eq_sum_of_fintype] at hC
  have hR : (Nat.card H : ℝ) * Polynomial.aeval z (dualWeightPoly H) =
      ∑ h : H, a ^ (Fintype.card ι - codeWeight h.1) * (1 - z) ^ codeWeight h.1 := by
    apply Complex.ofReal_injective
    simpa [q, a, Polynomial.aeval_ofReal] using hC
  have hprod : ∑ h : H, a ^ (Fintype.card ι - codeWeight h.1) * (1 - z) ^ codeWeight h.1 =
      a ^ Fintype.card ι * Polynomial.aeval ((1 - z) / a) (codeWeightPoly H) := by
    rw [codeWeightPoly_aeval, Finset.mul_sum]
    convert Finset.sum_congr rfl fun h _ ↦ ?_
    have hw : codeWeight h.1 ≤ Fintype.card ι := codeWeight_le_card h.1
    have hsplit : (Fintype.card ι - codeWeight h.1) + codeWeight h.1 = Fintype.card ι := by
      omega
    calc
      a ^ (Fintype.card ι - codeWeight h.1) * (1 - z) ^ codeWeight h.1
        = a ^ (Fintype.card ι - codeWeight h.1) *
            (a ^ codeWeight h.1 * ((1 - z) / a) ^ codeWeight h.1) := by
            rw [← mul_pow, mul_div_cancel₀ _ ha]
      _ = (a ^ (Fintype.card ι - codeWeight h.1) * a ^ codeWeight h.1) *
            ((1 - z) / a) ^ codeWeight h.1 := by ring
      _ = a ^ Fintype.card ι * ((1 - z) / a) ^ codeWeight h.1 := by
            rw [← pow_add, hsplit]
  have hHpos : (Nat.card H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hqpos : (0 : ℝ) < q := by
    dsimp [q]
    exact_mod_cast Nat.card_pos (α := Γ)
  have hrate : (Nat.card H : ℝ)⁻¹ = q ^ (-codePolymatroidRank H Finset.univ) := by
    rw [Real.rpow_neg hqpos.le, codePolymatroidRank_univ, rpow_codeRate]
  rw [hprod] at hR
  calc
    Polynomial.aeval z (dualWeightPoly H)
      = (Nat.card H : ℝ)⁻¹ * ((Nat.card H : ℝ) * Polynomial.aeval z (dualWeightPoly H)) := by
          rw [← mul_assoc, inv_mul_cancel₀ hHpos, one_mul]
    _ = q ^ (-codePolymatroidRank H Finset.univ) *
          (a ^ Fintype.card ι * Polynomial.aeval ((1 - z) / a) (codeWeightPoly H)) := by
          rw [hR, hrate]
    _ = q ^ (-codePolymatroidRank H Finset.univ) * a ^ Fintype.card ι *
          Polynomial.aeval ((1 - z) / a) (codeWeightPoly H) := by
          ring

/-- Specialization of Theorem 4.2 (`macwilliams_group_first`) to `z ∈ (0, 1)`. -/
theorem macwilliams_group_first_of_mem_Ioo {ι Γ : Type*} [Fintype ι] [Group Γ] [Finite Γ]
    [Nontrivial Γ] (H : Subgroup (ι → Γ)) {z : ℝ} (hz : z ∈ Set.Ioo (0 : ℝ) 1) :
    Polynomial.aeval z (dualWeightPoly H) =
      (Nat.card Γ : ℝ) ^ (-codePolymatroidRank H Finset.univ) *
        (1 + ((Nat.card Γ : ℝ) - 1) * z) ^ Fintype.card ι *
        Polynomial.aeval ((1 - z) / (1 + ((Nat.card Γ : ℝ) - 1) * z)) (codeWeightPoly H) := by
  have hq : (1 : ℝ) < (Nat.card Γ : ℝ) := by
    exact_mod_cast Finite.one_lt_card_iff_nontrivial.mpr ‹_›
  have hpos : 0 < 1 + ((Nat.card Γ : ℝ) - 1) * z := by
    have : 0 < ((Nat.card Γ : ℝ) - 1) * z := mul_pos (sub_pos.mpr hq) hz.1
    linarith
  exact macwilliams_group_first H hpos.ne'

end GroupMacWilliamsFirst

/-! ### Theorem 4.4: Second MacWilliams Identity for Nonabelian Group Codes -/

section GroupMacWilliamsCWE

/-- Evaluating `dualCodeCWE H r` in any commutative ring `R`. -/
@[simp]
theorem aeval_dualCodeCWE {ι Γ : Type*} [Fintype ι] [DecidableEq ι] [Group Γ] [Finite Γ]
    {k : ℕ} (H : Subgroup (ι → Γ)) (r : Fin k ≃ Fin (Nat.card (ConjClasses Γ)))
    {R : Type*} [CommRing R] (x : Fin k → R) :
    MvPolynomial.aeval x (dualCodeCWE H r) =
      ∑ j : ι → Fin k,
        (dualMult H (externalIrrepFDRep (r ∘ j)) : R) * ∏ m : ι, x (j m) := by
  rw [dualCodeCWE_def, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp

/-- Cleared-denominator complete weight enumerator identity in `ℂ`:
`|H| * cwe_{R(H)}(x) = cwe_H(x · T)`. -/
theorem natCard_mul_aeval_dualCodeCWE {ι Γ : Type*} [Fintype ι] [Group Γ] [Finite Γ]
    {k : ℕ} (H : Subgroup (ι → Γ)) (c : Fin k ≃ ConjClasses Γ)
    (r : Fin k ≃ Fin (Nat.card (ConjClasses Γ))) (x : Fin k → ℂ) :
    (Nat.card H : ℂ) * MvPolynomial.aeval x (dualCodeCWE H r) =
      MvPolynomial.aeval (Matrix.vecMul x (charTableMatrix c r)) (codeCWE H c) := by
  classical
  let _ : Fintype H := Fintype.ofFinite H
  have hlhs : (Nat.card H : ℂ) * MvPolynomial.aeval x (dualCodeCWE H r) =
      ∑ h : H, ∑ j : ι → Fin k,
        ∏ m : ι, x (j m) * TauCeti.characterTable ℂ Γ (r (j m)) (ConjClasses.mk (h.1 m)) := by
    rw [aeval_dualCodeCWE, Finset.mul_sum]
    have hstep : ∀ j : ι → Fin k,
        (Nat.card H : ℂ) * ((dualMult H (externalIrrepFDRep (r ∘ j)) : ℂ) * ∏ m : ι, x (j m)) =
          ∑ h : H,
            ∏ m : ι, x (j m) * TauCeti.characterTable ℂ Γ (r (j m)) (ConjClasses.mk (h.1 m)) := by
      intro j
      rw [← mul_assoc, natCard_mul_dualMult, finsum_eq_sum_of_fintype, Finset.sum_mul]
      convert Finset.sum_congr rfl fun h _ ↦ ?_
      rw [character_externalIrrepFDRep, mul_comm, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun m _ ↦ ?_
      simp [TauCeti.characterTable_apply]
    simp_rw [hstep]
    exact Finset.sum_comm
  have hrhs : MvPolynomial.aeval (Matrix.vecMul x (charTableMatrix c r)) (codeCWE H c) =
      ∑ h : H, ∑ j : ι → Fin k,
        ∏ m : ι, x (j m) * TauCeti.characterTable ℂ Γ (r (j m)) (ConjClasses.mk (h.1 m)) := by
    rw [aeval_codeCWE]
    convert Finset.sum_congr rfl fun h _ ↦ ?_
    have hcoord : ∀ m : ι,
        Matrix.vecMul x (charTableMatrix c r) (c.symm (ConjClasses.mk (h.1 m))) =
          ∑ p : Fin k, x p * TauCeti.characterTable ℂ Γ (r p) (ConjClasses.mk (h.1 m)) := by
      intro m
      simp [Matrix.vecMul, dotProduct, charTableMatrix_def]
    simp_rw [hcoord]
    exact Fintype.prod_sum _
  rw [hlhs, hrhs]

/-- **Theorem 4.4**: second MacWilliams identity relating the complete weight enumerator
`cwe_{R(H)}(x_1, ..., x_k)` of the representation-theoretic dual to `cwe_H(x · T)`. -/
theorem macwilliams_group_cwe {ι Γ : Type*} [Fintype ι] [Group Γ] [Finite Γ]
    {k : ℕ} (H : Subgroup (ι → Γ)) (c : Fin k ≃ ConjClasses Γ)
    (r : Fin k ≃ Fin (Nat.card (ConjClasses Γ))) (x : Fin k → ℂ) :
    MvPolynomial.aeval x (dualCodeCWE H r) =
      (Nat.card H : ℂ)⁻¹ *
        MvPolynomial.aeval (Matrix.vecMul x (charTableMatrix c r)) (codeCWE H c) := by
  have hH : (Nat.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [← natCard_mul_aeval_dualCodeCWE H c r x, ← mul_assoc, inv_mul_cancel₀ hH, one_mul]

end GroupMacWilliamsCWE

/-! ### Section 2.2 & Theorem 4.3: Abelian Group Codes and Duality -/

section AbelianMacWilliams

/-- In an abelian group `Γ`, every element is its own conjugacy class (`Γ ≃ ConjClasses Γ`). -/
@[expose] noncomputable def conjClassesEquivSelf (Γ : Type*) [CommGroup Γ] :
    Γ ≃ ConjClasses Γ :=
  Equiv.ofBijective ConjClasses.mk
    ⟨fun _ _ h ↦ isConj_iff_eq.mp (ConjClasses.mk_eq_mk_iff_isConj.mp h),
     ConjClasses.mk_surjective⟩

@[simp]
theorem conjClassesEquivSelf_apply {Γ : Type*} [CommGroup Γ] (g : Γ) :
    conjClassesEquivSelf Γ g = ConjClasses.mk g :=
  rfl

private def mulCharRep {Γ : Type*} [Group Γ] (ψ : Γ →* ℂˣ) : Representation ℂ Γ ℂ where
  toFun g := LinearMap.mulLeft ℂ (ψ g : ℂ)
  map_one' := by ext; simp
  map_mul' g₁ g₂ := by ext; simp

private theorem mulCharRep_character {Γ : Type*} [Group Γ] (ψ : Γ →* ℂˣ) (g : Γ) :
    (mulCharRep ψ).character g = (ψ g : ℂ) := by
  let b := Module.Basis.singleton Unit ℂ
  rw [Representation.character, LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace,
    Fintype.sum_unique]
  simp [Matrix.diag, b, mulCharRep]

private instance instIsIrreducibleMulCharRep {Γ : Type*} [Group Γ] (ψ : Γ →* ℂˣ) :
    (mulCharRep ψ).IsIrreducible where
  eq_bot_or_eq_top W := by
    have hle : Module.finrank ℂ W.toSubmodule ≤ 1 := by
      simpa using Submodule.finrank_le W.toSubmodule
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
    · left
      exact Subrepresentation.toSubmodule_injective (Submodule.finrank_eq_zero.mp h0)
    · right
      refine Subrepresentation.toSubmodule_injective (Submodule.eq_top_of_finrank_eq ?_)
      simpa using h1

private theorem natCard_conjClasses_commGroup (Γ : Type*) [CommGroup Γ] :
    Nat.card (ConjClasses Γ) = Nat.card Γ :=
  (Nat.card_congr (conjClassesEquivSelf Γ)).symm

private instance instHasEnoughRootsOfUnityComplex (n : ℕ) [NeZero n] :
    HasEnoughRootsOfUnity ℂ n where
  prim := ⟨Complex.exp (2 * Real.pi * Complex.I / n),
    Complex.isPrimitiveRoot_exp n (NeZero.ne n)⟩
  cyc := rootsOfUnity.isCyclic ℂ n

/-- Canonical bijection between multiplicative characters `Γ →* ℂˣ` of a finite abelian group `Γ`
and irreducible character indices `Fin (Nat.card (ConjClasses Γ))`. -/
noncomputable def monoidHomEquivIrrepIndex {Γ : Type*} [CommGroup Γ] [Finite Γ] :
    (Γ →* ℂˣ) ≃ Fin (Nat.card (ConjClasses Γ)) := by
  classical
  have hex : ∀ ψ : Γ →* ℂˣ,
      ∃ i : Fin (Nat.card (ConjClasses Γ)),
        TauCeti.irreducibleCharacter ℂ i = fun g : Γ ↦ (ψ g : ℂ) := by
    intro ψ
    have hmem : (fun g : Γ ↦ (ψ g : ℂ)) ∈ TauCeti.irreducibleCharacters ℂ Γ := by
      rw [← funext (mulCharRep_character ψ)]
      exact TauCeti.character_mem_irreducibleCharacters (mulCharRep ψ)
    exact TauCeti.exists_irreducibleCharacter_eq ℂ hmem
  let f : (Γ →* ℂˣ) → Fin (Nat.card (ConjClasses Γ)) := fun ψ ↦ (hex ψ).choose
  have hf_spec : ∀ ψ : Γ →* ℂˣ,
      TauCeti.irreducibleCharacter ℂ (f ψ) = fun g : Γ ↦ (ψ g : ℂ) :=
    fun ψ ↦ (hex ψ).choose_spec
  have hinj : Function.Injective f := by
    intro ψ₁ ψ₂ h
    ext g
    exact congrFun ((hf_spec ψ₁).symm.trans ((congrArg (TauCeti.irreducibleCharacter ℂ) h).trans
      (hf_spec ψ₂))) g
  have : NeZero (Monoid.exponent Γ) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  have hcard : Nat.card (Γ →* ℂˣ) = Nat.card (Fin (Nat.card (ConjClasses Γ))) := by
    rw [CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity, natCard_conjClasses_commGroup,
      Nat.card_fin]
  exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hinj, by simpa only [Nat.card_eq_fintype_card] using hcard⟩)

@[simp]
theorem irreducibleCharacter_monoidHomEquivIrrepIndex {Γ : Type*} [CommGroup Γ] [Finite Γ]
    (ψ : Γ →* ℂˣ) (g : Γ) :
    TauCeti.irreducibleCharacter ℂ (monoidHomEquivIrrepIndex ψ) g = (ψ g : ℂ) := by
  classical
  exact congrFun (Exists.choose_spec
    (show ∃ i : Fin (Nat.card (ConjClasses Γ)),
        TauCeti.irreducibleCharacter ℂ i = fun g : Γ ↦ (ψ g : ℂ) from by
      have hmem : (fun g : Γ ↦ (ψ g : ℂ)) ∈ TauCeti.irreducibleCharacters ℂ Γ := by
        rw [← funext (mulCharRep_character ψ)]
        exact TauCeti.character_mem_irreducibleCharacters (mulCharRep ψ)
      exact TauCeti.exists_irreducibleCharacter_eq ℂ hmem)) g

@[simp]
theorem monoidHomEquivIrrepIndex_one {Γ : Type*} [CommGroup Γ] [Finite Γ] :
    monoidHomEquivIrrepIndex (1 : Γ →* ℂˣ) = trivIndex Γ := by
  apply TauCeti.irreducibleCharacter_injective ℂ
  ext g
  simp

@[simp]
theorem monoidHomEquivIrrepIndex_eq_trivIndex_iff {Γ : Type*} [CommGroup Γ] [Finite Γ]
    (ψ : Γ →* ℂˣ) :
    monoidHomEquivIrrepIndex ψ = trivIndex Γ ↔ ψ = 1 := by
  rw [← monoidHomEquivIrrepIndex_one]
  exact monoidHomEquivIrrepIndex.injective.eq_iff

theorem characterDegree_monoidHomEquivIrrepIndex {Γ : Type*} [CommGroup Γ] [Finite Γ]
    (ψ : Γ →* ℂˣ) :
    TauCeti.characterDegree ℂ (monoidHomEquivIrrepIndex ψ) = 1 := by
  have h := TauCeti.irreducibleCharacter_one ℂ (monoidHomEquivIrrepIndex ψ)
  rw [irreducibleCharacter_monoidHomEquivIrrepIndex, map_one, Units.val_one] at h
  exact_mod_cast h.symm

/-- For a finite abelian group `Γ`, every irreducible representation has degree `1`. -/
theorem characterDegree_commGroup_eq_one {Γ : Type*} [CommGroup Γ] [Finite Γ]
    (i : Fin (Nat.card (ConjClasses Γ))) :
    TauCeti.characterDegree ℂ i = 1 := by
  rw [← monoidHomEquivIrrepIndex.apply_symm_apply i]
  exact characterDegree_monoidHomEquivIrrepIndex _

/-- The abelian dual code `H⊥ ≤ (ι → Γ)` with respect to an isomorphism `φ : (Γ →* ℂˣ) ≃* Γ`,
corresponding to `{ρ ∈ \widehat{Γ^ι} : H ⊆ ker ρ}` under componentwise `φ` (Section 2.2). -/
def abelianDualSubgroup {ι Γ : Type*} [Fintype ι] [CommGroup Γ] (φ : (Γ →* ℂˣ) ≃* Γ)
    (H : Subgroup (ι → Γ)) : Subgroup (ι → Γ) where
  carrier := {g : ι → Γ | ∀ h ∈ H, (∏ m : ι, φ.symm (g m) (h m)) = (1 : ℂˣ)}
  one_mem' h _ := by simp
  mul_mem' ha hb h hh := by
    simp only [Pi.mul_apply, map_mul, MonoidHom.mul_apply, Finset.prod_mul_distrib,
      ha h hh, hb h hh, mul_one]
  inv_mem' ha h hh := by
    simp only [Pi.inv_apply, map_inv, MonoidHom.inv_apply, Finset.prod_inv_distrib,
      ha h hh, inv_one]

/-- Membership characterization for `abelianDualSubgroup φ H`. -/
@[simp]
theorem mem_abelianDualSubgroup_iff {ι Γ : Type*} [Fintype ι] [CommGroup Γ]
    (φ : (Γ →* ℂˣ) ≃* Γ) (H : Subgroup (ι → Γ)) (g : ι → Γ) :
    g ∈ abelianDualSubgroup φ H ↔ ∀ h ∈ H, (∏ m : ι, φ.symm (g m) (h m)) = (1 : ℂˣ) :=
  Iff.rfl

private theorem sum_monoidHom_subgroup_eq_ite {G : Type*} [Group G] [Finite G]
    [DecidableEq (G →* ℂˣ)] (Ψ : G →* ℂˣ) :
    (∑ᶠ g : G, (Ψ g : ℂ)) = if Ψ = 1 then (Nat.card G : ℂ) else 0 := by
  let _ : Fintype G := Fintype.ofFinite G
  rw [finsum_eq_sum_of_fintype]
  by_cases hΨ : Ψ = 1
  · subst hΨ
    rw [ite_eq_left rfl]
    simp [Nat.card_eq_fintype_card]
  · rw [ite_eq_right hΨ]
    have hex : ∃ g₀ : G, Ψ g₀ ≠ 1 := by
      by_contra hall
      push Not at hall
      exact hΨ (MonoidHom.ext hall)
    obtain ⟨g₀, hg₀⟩ := hex
    have hshift : (Ψ g₀ : ℂ) * ∑ g : G, (Ψ g : ℂ) = ∑ g : G, (Ψ g : ℂ) := by
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.mulLeft g₀) _ _ fun g ↦ ?_
      simp [map_mul]
    have hne : (Ψ g₀ : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (Units.val_injective.ne hg₀)
    have hmul : ((Ψ g₀ : ℂ) - 1) * ∑ g : G, (Ψ g : ℂ) = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.mp hmul).resolve_left hne

private noncomputable def abelianDualChar {ι Γ : Type*} [Fintype ι] [CommGroup Γ] [Finite Γ]
    (φ : (Γ →* ℂˣ) ≃* Γ) (H : Subgroup (ι → Γ))
    (j : ι → Fin (Nat.card (ConjClasses Γ))) : H →* ℂˣ where
  toFun h := ∏ m : ι, φ.symm (φ (monoidHomEquivIrrepIndex.symm (j m))) (h.1 m)
  map_one' := by simp
  map_mul' h₁ h₂ := by simp [Finset.prod_mul_distrib]

private theorem abelianDualChar_eq_one_iff {ι Γ : Type*} [Fintype ι] [CommGroup Γ] [Finite Γ]
    (φ : (Γ →* ℂˣ) ≃* Γ) (H : Subgroup (ι → Γ))
    (j : ι → Fin (Nat.card (ConjClasses Γ))) :
    abelianDualChar φ H j = 1 ↔
      (fun m : ι ↦ φ (monoidHomEquivIrrepIndex.symm (j m))) ∈ abelianDualSubgroup φ H := by
  simp [abelianDualChar, MonoidHom.ext_iff]

private theorem natCard_mul_dualMult_abelian_aux {ι Γ : Type*} [Fintype ι] [CommGroup Γ]
    [Finite Γ] (φ : (Γ →* ℂˣ) ≃* Γ) (H : Subgroup (ι → Γ))
    (j : ι → Fin (Nat.card (ConjClasses Γ))) :
    (Nat.card H : ℂ) * (dualMult H (externalIrrepFDRep j) : ℂ) =
      ∑ᶠ h : H, (abelianDualChar φ H j h : ℂ) := by
  rw [natCard_mul_dualMult]
  congr 1
  ext h
  rw [character_externalIrrepFDRep]
  simp only [abelianDualChar, MonoidHom.coe_mk, OneHom.coe_mk, Units.coe_prod]
  refine Finset.prod_congr rfl fun m _ ↦ ?_
  have hj : j m = monoidHomEquivIrrepIndex (φ.symm (φ (monoidHomEquivIrrepIndex.symm (j m)))) := by
    simp
  conv_lhs => rw [hj]
  rw [irreducibleCharacter_monoidHomEquivIrrepIndex]

/-- In the abelian case, `externalIrrepFDRep j` occurs with multiplicity `1` in `R(H)` when the
corresponding word lies in `abelianDualSubgroup φ H`. -/
theorem dualMult_externalIrrepFDRep_abelian_of_mem {ι Γ : Type*} [Fintype ι] [CommGroup Γ]
    [Finite Γ] (φ : (Γ →* ℂˣ) ≃* Γ) (H : Subgroup (ι → Γ))
    (j : ι → Fin (Nat.card (ConjClasses Γ)))
    (hj : (fun m : ι ↦ φ (monoidHomEquivIrrepIndex.symm (j m))) ∈ abelianDualSubgroup φ H) :
    dualMult H (externalIrrepFDRep j) = 1 := by
  classical
  have hmult := natCard_mul_dualMult_abelian_aux φ H j
  rw [sum_monoidHom_subgroup_eq_ite, ite_eq_left ((abelianDualChar_eq_one_iff φ H j).mpr hj)]
    at hmult
  have hH : (Nat.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hone : (dualMult H (externalIrrepFDRep j) : ℂ) = 1 :=
    mul_left_cancel₀ hH (hmult.trans (mul_one _).symm)
  exact_mod_cast hone

/-- In the abelian case, `externalIrrepFDRep j` occurs with multiplicity `0` in `R(H)` when the
corresponding word does not lie in `abelianDualSubgroup φ H`. -/
theorem dualMult_externalIrrepFDRep_abelian_of_notMem {ι Γ : Type*} [Fintype ι] [CommGroup Γ]
    [Finite Γ] (φ : (Γ →* ℂˣ) ≃* Γ) (H : Subgroup (ι → Γ))
    (j : ι → Fin (Nat.card (ConjClasses Γ)))
    (hj : (fun m : ι ↦ φ (monoidHomEquivIrrepIndex.symm (j m))) ∉ abelianDualSubgroup φ H) :
    dualMult H (externalIrrepFDRep j) = 0 := by
  classical
  have hmult := natCard_mul_dualMult_abelian_aux φ H j
  rw [sum_monoidHom_subgroup_eq_ite,
    ite_eq_right (mt (abelianDualChar_eq_one_iff φ H j).mp hj)] at hmult
  have hH : (Nat.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hzero : (dualMult H (externalIrrepFDRep j) : ℂ) = 0 :=
    mul_left_cancel₀ hH (hmult.trans (mul_zero _).symm)
  exact_mod_cast hzero

/-- **Section 2.2 constituent characterization**: for a finite abelian group `Γ`, an irreducible
tuple `j` appears in `R(H)` if and only if its image under `φ` belongs to
`abelianDualSubgroup φ H`. -/
theorem dualMult_externalIrrepFDRep_abelian_ne_zero_iff {ι Γ : Type*} [Fintype ι] [CommGroup Γ]
    [Finite Γ] (φ : (Γ →* ℂˣ) ≃* Γ) (H : Subgroup (ι → Γ))
    (j : ι → Fin (Nat.card (ConjClasses Γ))) :
    dualMult H (externalIrrepFDRep j) ≠ 0 ↔
      (fun m : ι ↦ φ (monoidHomEquivIrrepIndex.symm (j m))) ∈ abelianDualSubgroup φ H := by
  refine ⟨fun hne ↦ ?_, fun hmem ↦ by simp [dualMult_externalIrrepFDRep_abelian_of_mem φ H j hmem]⟩
  by_contra hnot
  exact hne (dualMult_externalIrrepFDRep_abelian_of_notMem φ H j hnot)

/-- **Section 2.2 weight enumerator equivalence**: for a finite abelian group `Γ` and isomorphism
`φ : (Γ →* ℂˣ) ≃* Γ`, the dual weight enumerator `W_{R(H)}(z)` equals the weight enumerator
`W_{H⊥}(z)` of `abelianDualSubgroup φ H`. -/
theorem dualWeightPoly_eq_codeWeightPoly_abelianDualSubgroup {ι Γ : Type*} [Fintype ι]
    [CommGroup Γ] [Finite Γ] (φ : (Γ →* ℂˣ) ≃* Γ) (H : Subgroup (ι → Γ)) :
    dualWeightPoly H = codeWeightPoly (abelianDualSubgroup φ H) := by
  classical
  let _ : Fintype (ι → Γ) := Fintype.ofFinite _
  let _ : Fintype (abelianDualSubgroup φ H) := Fintype.ofFinite _
  let e : (ι → Γ) ≃ (ι → Fin (Nat.card (ConjClasses Γ))) :=
    Equiv.piCongrRight fun _ ↦ φ.symm.toEquiv.trans monoidHomEquivIrrepIndex
  rw [dualWeightPoly_def, codeWeightPoly_def]
  rw [← Fintype.sum_equiv e (fun g : ι → Γ ↦
      ((dualMult H (externalIrrepFDRep (e g)) *
        ∏ m : ι, TauCeti.characterDegree ℂ (e g m) : ℕ) : ℤ) •
        Polynomial.X ^ dualWordWeight (e g))
    (fun j ↦ ((dualMult H (externalIrrepFDRep j) *
        ∏ m : ι, TauCeti.characterDegree ℂ (j m) : ℕ) : ℤ) •
        Polynomial.X ^ dualWordWeight j) fun _ ↦ rfl]
  have hterm : ∀ g : ι → Γ,
      ((dualMult H (externalIrrepFDRep (e g)) *
        ∏ m : ι, TauCeti.characterDegree ℂ (e g m) : ℕ) : ℤ) •
        (Polynomial.X : Polynomial ℤ) ^ dualWordWeight (e g) =
      if g ∈ abelianDualSubgroup φ H then (Polynomial.X : Polynomial ℤ) ^ codeWeight g else 0 := by
    intro g
    have hpre : (fun m : ι ↦ φ (monoidHomEquivIrrepIndex.symm (e g m))) = g := by
      ext m
      simp [e]
    have hwt : dualWordWeight (e g) = codeWeight g := by
      rw [dualWordWeight_eq_card_sub_triv, codeWeight_eq_card_sub_ncard_id,
        ← Set.ncard_coe_finset]
      congr 2
      ext m
      simp [e]
    simp only [characterDegree_commGroup_eq_one, Finset.prod_const_one, mul_one, hwt]
    by_cases hg : g ∈ abelianDualSubgroup φ H
    · have hm := dualMult_externalIrrepFDRep_abelian_of_mem φ H (e g) (hpre.symm ▸ hg)
      simp [hm, hg]
    · have hm := dualMult_externalIrrepFDRep_abelian_of_notMem φ H (e g) (hpre.symm ▸ hg)
      simp [hm, hg]
  simp_rw [hterm]
  rw [← Finset.sum_filter]
  convert Finset.sum_subtype (Finset.univ.filter fun g : ι → Γ ↦ g ∈ abelianDualSubgroup φ H)
    (fun g ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ g)))
    (fun g ↦ (Polynomial.X : Polynomial ℤ) ^ codeWeight g)

/-- **Section 2.2 complete weight enumerator equivalence**: when the irreducible ordering `r` and
conjugacy-class ordering `c` are compatible via `φ`, `cwe_{R(H)}` equals `cwe_{H⊥}`. -/
theorem dualCodeCWE_eq_codeCWE_abelianDualSubgroup {ι Γ : Type*} [Fintype ι]
    [CommGroup Γ] [Finite Γ] {k : ℕ} (φ : (Γ →* ℂˣ) ≃* Γ) (H : Subgroup (ι → Γ))
    (c : Fin k ≃ ConjClasses Γ) (r : Fin k ≃ Fin (Nat.card (ConjClasses Γ)))
    (hr : ∀ p : Fin k, r p =
      monoidHomEquivIrrepIndex (φ.symm ((conjClassesEquivSelf Γ).symm (c p)))) :
    dualCodeCWE H r = codeCWE (abelianDualSubgroup φ H) c := by
  classical
  let _ : Fintype (ι → Γ) := Fintype.ofFinite _
  let _ : Fintype (abelianDualSubgroup φ H) := Fintype.ofFinite _
  let α : Fin k ≃ Γ := c.trans (conjClassesEquivSelf Γ).symm
  have hrα : ∀ p : Fin k, r p = monoidHomEquivIrrepIndex (φ.symm (α p)) := hr
  let e : (ι → Γ) ≃ (ι → Fin k) := Equiv.piCongrRight fun _ ↦ α.symm
  rw [dualCodeCWE_def, codeCWE_eq_sum]
  rw [← Fintype.sum_equiv e (fun g : ι → Γ ↦
      MvPolynomial.C (dualMult H (externalIrrepFDRep (r ∘ e g)) : ℤ) *
        ∏ m : ι, MvPolynomial.X (e g m))
    (fun j ↦ MvPolynomial.C (dualMult H (externalIrrepFDRep (r ∘ j)) : ℤ) *
      ∏ m : ι, MvPolynomial.X (j m)) fun _ ↦ rfl]
  have hterm : ∀ g : ι → Γ,
      MvPolynomial.C (dualMult H (externalIrrepFDRep (r ∘ e g)) : ℤ) *
        ∏ m : ι, MvPolynomial.X (e g m) =
      if g ∈ abelianDualSubgroup φ H then
        ∏ m : ι, MvPolynomial.X (c.symm (ConjClasses.mk (g m)))
      else 0 := by
    intro g
    have hpre : (fun m : ι ↦ φ (monoidHomEquivIrrepIndex.symm ((r ∘ e g) m))) = g := by
      ext m
      simp [e, hrα]
    have hc : ∀ m : ι, e g m = c.symm (ConjClasses.mk (g m)) := by
      intro m
      simp [e, α, ← conjClassesEquivSelf_apply]
    simp_rw [hc]
    by_cases hg : g ∈ abelianDualSubgroup φ H
    · have hm := dualMult_externalIrrepFDRep_abelian_of_mem φ H (r ∘ e g) (hpre.symm ▸ hg)
      simp [hm, hg]
    · have hm := dualMult_externalIrrepFDRep_abelian_of_notMem φ H (r ∘ e g) (hpre.symm ▸ hg)
      simp [hm, hg]
  simp_rw [hterm]
  rw [← Finset.sum_filter]
  convert Finset.sum_subtype (Finset.univ.filter fun g : ι → Γ ↦ g ∈ abelianDualSubgroup φ H)
    (fun g ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ g)))
    (fun g ↦ ∏ m : ι, MvPolynomial.X (c.symm (ConjClasses.mk (g m))))

/-- First MacWilliams identity for an abelian group code `H` and its classical dual
`abelianDualSubgroup φ H`. -/
theorem macwilliams_abelian_first {ι Γ : Type*} [Fintype ι]
    [CommGroup Γ] [Finite Γ] [Nontrivial Γ] (φ : (Γ →* ℂˣ) ≃* Γ) (H : Subgroup (ι → Γ))
    {z : ℝ} (hz : 1 + ((Nat.card Γ : ℝ) - 1) * z ≠ 0) :
    Polynomial.aeval z (codeWeightPoly (abelianDualSubgroup φ H)) =
      (Nat.card Γ : ℝ) ^ (-codePolymatroidRank H Finset.univ) *
        (1 + ((Nat.card Γ : ℝ) - 1) * z) ^ Fintype.card ι *
        Polynomial.aeval ((1 - z) / (1 + ((Nat.card Γ : ℝ) - 1) * z)) (codeWeightPoly H) := by
  rw [← dualWeightPoly_eq_codeWeightPoly_abelianDualSubgroup φ H]
  exact macwilliams_group_first H hz

/-- **Theorem 4.3 (MacWilliams #2)**: second MacWilliams identity for a code `H` over a finite
abelian group `Γ`, relating the complete weight enumerator of the dual code
`abelianDualSubgroup φ H` to that of `H` via the character table matrix `T`. -/
theorem macwilliams_abelian_cwe {ι Γ : Type*} [Fintype ι]
    [CommGroup Γ] [Finite Γ] {k : ℕ} (φ : (Γ →* ℂˣ) ≃* Γ)
    (H : Subgroup (ι → Γ)) (c : Fin k ≃ ConjClasses Γ)
    (r : Fin k ≃ Fin (Nat.card (ConjClasses Γ)))
    (hr : ∀ p : Fin k, r p =
      monoidHomEquivIrrepIndex (φ.symm ((conjClassesEquivSelf Γ).symm (c p))))
    (x : Fin k → ℂ) :
    MvPolynomial.aeval x (codeCWE (abelianDualSubgroup φ H) c) =
      (Nat.card H : ℂ)⁻¹ *
        MvPolynomial.aeval (Matrix.vecMul x (charTableMatrix c r)) (codeCWE H c) := by
  rw [← dualCodeCWE_eq_codeCWE_abelianDualSubgroup φ H c r hr]
  exact macwilliams_group_cwe H c r x

end AbelianMacWilliams

end Papers.arxiv_2402_17597
