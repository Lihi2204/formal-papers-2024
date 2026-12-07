module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingjun Bao, Qing Xiang, Meng Zhao,
   "Partial Difference Sets with Denniston Parameters in Elementary Abelian $p$-Groups",
   arXiv:2407.15632, https://arxiv.org/abs/2407.15632. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_15632.CyclotomicQuadric
public import PaperLib.Combinatorics.DifferenceSet.Defs

import Papers.arxiv_2407_15632.GroupRingPDS
import TauCeti.GroupTheory.FiniteAbelian.CharacterOrthogonality

/-!
# Regular Partial Difference Sets from Nonsingular Finite-Field Quadrics

This module completes the regular-PDS conclusions of Lemma 2.4 (`main.tex` lines 206–220) and
Lemma 2.6 (`main.tex` lines 261–275) of Jingjun Bao, Qing Xiang, and Meng Zhao, *Partial Difference
Sets with Denniston Parameters in Elementary Abelian $p$-Groups* (`arXiv:2407.15632v1`), under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `isRegularPDS_zeros_of_isNonsingular`: Lemma 2.4, proving that for `1 ≤ m`
  (with `2 ≤ m` when `Q` is elliptic), the nonzero zero-locus `X = {x ∈ V | x ≠ 0 ∧ Q x = 0}` of a
  nonsingular quadratic form `Q` on a `2 * m`-dimensional finite-field vector space `V` is a regular
  PDS with parameters
  `(q^(2m), (q^m - ε)(q^(m-1) + ε), q^(2m-2) + ε q^(m-1)(q - 1) - 2, q^(2m-2) + ε q^(m-1))`.
* `isRegularPDS_ellipticCyclotomicUnion`: Lemma 2.6, proving that for
  `2 ≤ Module.finrank K F`, `ellipticCyclotomicUnion K F E α ω` is a regular
  `(q^(2m), (q^m + 1)(q^(m-1) - 1), q^(2m-2) - q^(m-1)(q - 1) - 2, q^(2m-2) - q^(m-1))`-PDS in
  `(E, +)`.

## Source correspondence

* `main.tex` lines 206–220 (Lemma 2.4):
  `isRegularPDS_zeros_of_isNonsingular`.
* `main.tex` lines 261–275 (Lemma 2.6):
  `isRegularPDS_ellipticCyclotomicUnion`.
-/

public section

namespace Papers.arxiv_2407_15632

private theorem canonicalAddChar_mul_inv {K : Type*} [Field K] [Finite K] (a : K) :
    canonicalAddChar K a * (canonicalAddChar K a)⁻¹ = 1 := by
  refine mul_inv_cancel₀ fun h0 ↦ ?_
  have h1 := congrArg (· * canonicalAddChar K (-a)) h0
  rw [zero_mul, ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one] at h1
  exact one_ne_zero h1

/-- Lemma 2.4 (regular PDS): for `1 ≤ m` (with `2 ≤ m` when `Q` is elliptic), the
nonzero zero-locus `X = {x ∈ V | x ≠ 0 ∧ Q x = 0}` of a nonsingular quadratic form `Q` on a
`2 * m`-dimensional finite-field vector space `V` is a regular PDS with parameters
`(q^(2m), (q^m - ε)(q^(m-1) + ε), q^(2m-2) + ε q^(m-1)(q - 1) - 2, q^(2m-2) + ε q^(m-1))`. -/
theorem isRegularPDS_zeros_of_isNonsingular {K V : Type*} [Field K] [Fintype K] [DecidableEq K]
    [AddCommGroup V] [Module K V] [Fintype V] [DecidableEq V]
    {m : ℕ} (hm : 1 ≤ m) (hdim : Module.finrank K V = 2 * m)
    {Q : QuadraticForm K V} [Decidable (IsHyperbolicQuadraticForm Q)]
    (hm_ell : ¬ IsHyperbolicQuadraticForm Q → 2 ≤ m)
    (hQ : IsNonsingularQuadraticForm Q) :
    let q := Fintype.card K; let ε : ℤ := if IsHyperbolicQuadraticForm Q then 1 else -1
    (Finset.univ.filter fun x : V ↦ x ≠ 0 ∧ Q x = 0).IsRegularPDS
      (q ^ (2 * m)) (((q : ℤ) ^ m - ε).toNat * ((q : ℤ) ^ (m - 1) + ε).toNat)
      ((q : ℤ) ^ (2 * m - 2) + ε * (q : ℤ) ^ (m - 1) * ((q : ℤ) - 1) - 2).toNat
      ((q : ℤ) ^ (2 * m - 2) + ε * (q : ℤ) ^ (m - 1)).toNat := by
  classical
  set q := Fintype.card K; set ε : ℤ := if IsHyperbolicQuadraticForm Q then 1 else -1
  let X := Finset.univ.filter fun x : V ↦ x ≠ 0 ∧ Q x = 0
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hqZ : (2 : ℤ) ≤ q := by exact_mod_cast hq
  have hε : ε = 1 ∨ ε = -1 := by dsimp [ε]; split_ifs <;> simp
  have hqm1_pos : 1 ≤ (q : ℤ) ^ (m - 1) := by exact_mod_cast Nat.one_le_pow (m - 1) q (by omega)
  have hqm_ge : 2 ≤ (q : ℤ) ^ m := by
    have hnat : 2 ≤ q ^ m := hq.trans (le_self_pow₀ (by omega) (by omega))
    exact_mod_cast hnat
  have hqm_eq : (q : ℤ) ^ (m - 1) * (q : ℤ) = (q : ℤ) ^ m := by
    rw [← pow_succ]; congr 1; omega
  have hq2m2_eq : (q : ℤ) ^ (2 * m - 2) = ((q : ℤ) ^ (m - 1)) ^ 2 := by
    rw [← pow_mul]; congr 1; omega
  have hk_cast : ((((q : ℤ) ^ m - ε).toNat * ((q : ℤ) ^ (m - 1) + ε).toNat : ℕ) : ℂ) =
      ((q : ℂ) ^ m - (ε : ℂ)) * ((q : ℂ) ^ (m - 1) + (ε : ℂ)) := by
    have h1 : 0 ≤ (q : ℤ) ^ m - ε := by rcases hε with h | h <;> rw [h] <;> omega
    have h2 : 0 ≤ (q : ℤ) ^ (m - 1) + ε := by rcases hε with h | h <;> rw [h] <;> omega
    rw [← Int.cast_natCast, Nat.cast_mul, Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h2]
    push_cast; rfl
  have hl_cast : (((q : ℤ) ^ (2 * m - 2) + ε * (q : ℤ) ^ (m - 1) * ((q : ℤ) - 1) - 2).toNat : ℂ) =
      (q : ℂ) ^ (2 * m - 2) + (ε : ℂ) * (q : ℂ) ^ (m - 1) * ((q : ℂ) - 1) - 2 := by
    have h1 : 0 ≤ (q : ℤ) ^ (2 * m - 2) + ε * (q : ℤ) ^ (m - 1) * ((q : ℤ) - 1) - 2 := by
      by_cases hhyp : IsHyperbolicQuadraticForm Q
      · have hε1 : ε = 1 := by simp [ε, hhyp]
        rw [hε1, hq2m2_eq]
        nlinarith
      · have hε1 : ε = -1 := by simp [ε, hhyp]
        have hm2 : 2 ≤ m := hm_ell hhyp
        have hqm1 : 2 ≤ (q : ℤ) ^ (m - 1) := by
          exact_mod_cast hq.trans (le_self_pow₀ (by omega) (by omega))
        have hq2m2_ge : (q : ℤ) ^ m ≤ (q : ℤ) ^ (2 * m - 2) := by
          exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ q) (by omega : m ≤ 2 * m - 2)
        rw [hε1]
        nlinarith
    rw [← Int.cast_natCast, Int.toNat_of_nonneg h1]; push_cast; rfl
  have hμ_cast : (((q : ℤ) ^ (2 * m - 2) + ε * (q : ℤ) ^ (m - 1)).toNat : ℂ) =
      (q : ℂ) ^ (2 * m - 2) + (ε : ℂ) * (q : ℂ) ^ (m - 1) := by
    have h1 : 0 ≤ (q : ℤ) ^ (2 * m - 2) + ε * (q : ℤ) ^ (m - 1) := by
      rw [hq2m2_eq]
      rcases hε with h | h <;> rw [h] <;> nlinarith
    rw [← Int.cast_natCast, Int.toNat_of_nonneg h1]; push_cast; rfl
  have hV : Fintype.card V = q ^ (2 * m) := by
    simp only [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := K) (V := V), hdim, q]
  have hk : X.card = ((q : ℤ) ^ m - ε).toNat * ((q : ℤ) ^ (m - 1) + ε).toNat := by
    apply Nat.cast_injective (R := ℂ); rw [hk_cast]
    have hc := congrArg (Int.cast : ℤ → ℂ)
      (card_zeros_of_isNonsingular hm hdim hQ)
    simpa [X, q, ε] using hc
  have h0 : (0 : V) ∉ X := by simp [X]
  have hneg : X.IsNegClosed := fun x hx ↦ by
    simp only [X, Finset.mem_filter, Finset.mem_univ, true_and, neg_ne_zero,
      QuadraticMap.map_neg] at hx ⊢; exact hx
  have hnd :=
    (isNonsingular_iff_polar_nondegenerate_of_even_finrank_of_finite Q ⟨m, by omega⟩).mp hQ
  let φ : V → AddChar V ℂ := fun b ↦
    { toFun := fun x ↦ canonicalAddChar K (QuadraticMap.polar Q b x)
      map_zero_eq_one' := by simp
      map_add_eq_mul' := fun x y ↦ by rw [QuadraticMap.polar_add_right, AddChar.map_add_eq_mul] }
  have hφ_inj : Function.Injective φ := fun b₁ b₂ heq ↦ by
    rw [← sub_eq_zero]; apply hnd.1; intro x
    by_contra hne
    have h1 : canonicalAddChar K (QuadraticMap.polar Q (b₁ - b₂) x) = 1 := by
      have hx : canonicalAddChar K (QuadraticMap.polar Q b₁ x) =
          canonicalAddChar K (QuadraticMap.polar Q b₂ x) := DFunLike.congr_fun heq x
      rw [QuadraticMap.polar_sub_left, sub_eq_add_neg, AddChar.map_add_eq_mul,
        AddChar.map_neg_eq_inv, hx]
      exact canonicalAddChar_mul_inv _
    have htriv : mulAddChar K (QuadraticMap.polar Q (b₁ - b₂) x) = 1 := by
      ext c
      have hc : QuadraticMap.polar Q (b₁ - b₂) x * c =
          QuadraticMap.polar Q (b₁ - b₂) (c • x) := by
        rw [QuadraticMap.polar_smul_right, smul_eq_mul, mul_comm]
      have hx' : canonicalAddChar K (QuadraticMap.polar Q b₁ (c • x)) =
          canonicalAddChar K (QuadraticMap.polar Q b₂ (c • x)) := DFunLike.congr_fun heq (c • x)
      rw [mulAddChar_apply, hc, QuadraticMap.polar_sub_left, sub_eq_add_neg,
        AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv, hx']
      exact canonicalAddChar_mul_inv _
    exact hne ((mulAddChar_eq_one_iff K _).mp htriv)
  let eqv : AddChar V ℂ ≃ (Multiplicative V →* ℂˣ) :=
    { toFun := fun ψ ↦
        { toFun := fun x ↦ Units.mk0 (ψ (Multiplicative.toAdd x)) (fun h0' ↦ by
            have h1 := congrArg (· * ψ (-Multiplicative.toAdd x)) h0'
            rw [zero_mul, ← ψ.map_add_eq_mul, add_neg_cancel, ψ.map_zero_eq_one] at h1
            exact one_ne_zero h1)
          map_one' := Units.ext (ψ.map_zero_eq_one)
          map_mul' := fun x y ↦ Units.ext (ψ.map_add_eq_mul _ _) }
      invFun := fun f ↦
        { toFun := fun x ↦ (f (Multiplicative.ofAdd x) : ℂ)
          map_zero_eq_one' := by simp
          map_add_eq_mul' := fun x y ↦ by simp [ofAdd_add] }
      left_inv := fun _ ↦ by ext; rfl
      right_inv := fun _ ↦ by ext; rfl }
  let _ : Finite (AddChar V ℂ) := Finite.of_equiv _ eqv.symm
  let _ : Fintype (AddChar V ℂ) := Fintype.ofFinite (AddChar V ℂ)
  have hcard_char : Fintype.card (AddChar V ℂ) = Fintype.card V := by
    have hc := CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity (Multiplicative V) ℂ
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_multiplicative] at hc
    exact (Fintype.card_congr eqv).trans hc
  have hφ_surj := ((Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, hcard_char.symm⟩).2
  refine ⟨isPartialDifferenceSet_of_nonprincipal_addChar_quad hV hk h0 hneg fun ψ hψ ↦ ?_, h0, hneg⟩
  obtain ⟨b, rfl⟩ := hφ_surj ψ
  have hb : b ≠ 0 := fun hb0 ↦ hψ (by subst hb0; ext x; simp [φ])
  have hsum := sum_polar_char_zeros_of_isNonsingular hdim hQ hb
  have hsum' : ∑ x with x ≠ 0 ∧ Q x = 0, canonicalAddChar K (QuadraticMap.polar Q b x) =
      if Q b = 0 then ((ε * (q : ℤ) ^ (m - 1) * ((q : ℤ) - 1) - 1 : ℤ) : ℂ)
      else ((-ε * (q : ℤ) ^ (m - 1) - 1 : ℤ) : ℂ) := hsum
  have heval : evalAddFinset (φ b) X =
      ∑ x with x ≠ 0 ∧ Q x = 0, canonicalAddChar K (QuadraticMap.polar Q b x) := by
    rw [evalAddFinset_def]; rfl
  have hB_eq : (q : ℂ) ^ (2 * m - 2) = ((q : ℂ) ^ (m - 1)) ^ 2 := by
    rw [← pow_mul]; congr 1; omega
  have hqm_eqC : (q : ℂ) ^ m = (q : ℂ) ^ (m - 1) * (q : ℂ) := by
    rw [← pow_succ]; congr 1; omega
  rw [heval, hsum', hk_cast, hl_cast, hμ_cast]; push_cast
  rcases hε with h | h <;> simp [h, hB_eq, hqm_eqC] <;> split_ifs <;> ring

/-- Lemma 2.6 (regular PDS): for `2 ≤ Module.finrank K F`,
`ellipticCyclotomicUnion K F E α ω` is a regular
`(q^(2m), (q^m + 1)(q^(m-1) - 1), q^(2m-2) - q^(m-1)(q - 1) - 2, q^(2m-2) - q^(m-1))`-PDS in
`(E, +)`. -/
theorem isRegularPDS_ellipticCyclotomicUnion (K F E : Type*) [Field K] [Fintype K] [DecidableEq K]
    [Field F] [Fintype F] [Field E] [Fintype E] [DecidableEq E]
    [Algebra K F] [Algebra F E] [Algebra K E] [IsScalarTower K F E]
    (hm : 2 ≤ Module.finrank K F) (hEF : Module.finrank F E = 2)
    {α : Eˣ} (hα : orderOf α = Fintype.card E - 1)
    {ω : Fˣ} (hω : algebraMap F E (ω : F) = (α : E) ^ (Fintype.card F + 1)) :
    let q := Fintype.card K; let m := Module.finrank K F
    (ellipticCyclotomicUnion K F E α ω).IsRegularPDS
      (q ^ (2 * m)) ((q ^ m + 1) * (q ^ (m - 1) - 1))
      (q ^ (2 * m - 2) - q ^ (m - 1) * (q - 1) - 2) (q ^ (2 * m - 2) - q ^ (m - 1)) := by
  classical
  set q := Fintype.card K; set m := Module.finrank K F
  have hdim : Module.finrank K E = 2 * m := by
    rw [← Module.finrank_mul_finrank K F E, hEF, mul_comm]
  have hns := isNonsingular_ellipticTraceNormForm K F E hEF
  have hell := isElliptic_ellipticTraceNormForm K F E hEF
  have hnot_hyp : ¬ IsHyperbolicQuadraticForm (ellipticTraceNormForm K F E hEF) := by
    rintro ⟨W, hW, _⟩; have := hell.1 W hW; omega
  have hgen := isRegularPDS_zeros_of_isNonsingular (by omega) hdim (fun _ ↦ hm) hns
  dsimp only at hgen
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot_hyp)] at hgen
  rw [← zeros_ellipticTraceNormForm_eq_ellipticCyclotomicUnion K F E hEF hα hω]
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hqZ : (2 : ℤ) ≤ q := by exact_mod_cast hq
  have hk1 : (((q : ℤ) ^ m - -1).toNat * ((q : ℤ) ^ (m - 1) + -1).toNat) =
      (q ^ m + 1) * (q ^ (m - 1) - 1) := by
    have h1 : 1 ≤ q ^ (m - 1) := Nat.one_le_pow _ _ (by omega)
    have h1Z : (1 : ℤ) ≤ (q : ℤ) ^ (m - 1) := by exact_mod_cast h1
    have h0Z : (0 : ℤ) ≤ (q : ℤ) ^ m := by positivity
    have ha : ((q : ℤ) ^ m - -1).toNat = q ^ m + 1 := by
      apply Nat.cast_injective (R := ℤ)
      rw [Int.toNat_of_nonneg (by omega)]; push_cast; ring
    have hb : ((q : ℤ) ^ (m - 1) + -1).toNat = q ^ (m - 1) - 1 := by
      apply Nat.cast_injective (R := ℤ)
      rw [Int.toNat_of_nonneg (by omega)]; zify [h1]; ring
    rw [ha, hb]
  have hl1 : ((q : ℤ) ^ (2 * m - 2) + -1 * (q : ℤ) ^ (m - 1) * ((q : ℤ) - 1) - 2).toNat =
      q ^ (2 * m - 2) - q ^ (m - 1) * (q - 1) - 2 := by
    have hqm1 : 2 ≤ (q : ℤ) ^ (m - 1) := by
      have hnat : 2 ≤ q ^ (m - 1) := hq.trans (le_self_pow₀ (by omega) (by omega))
      exact_mod_cast hnat
    have hqm_eq : (q : ℤ) ^ (m - 1) * (q : ℤ) = (q : ℤ) ^ m := by
      rw [← pow_succ]; congr 1; omega
    have hq2m2_ge : (q : ℤ) ^ m ≤ (q : ℤ) ^ (2 * m - 2) := by
      exact_mod_cast Nat.pow_le_pow_right (by omega) (by omega : m ≤ 2 * m - 2)
    have hsub : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := Nat.cast_sub (by omega)
    have hle : q ^ (m - 1) * (q - 1) + 2 ≤ q ^ (2 * m - 2) := by
      zify; rw [hsub]; nlinarith
    have hleZ : (q : ℤ) ^ (m - 1) * ((q : ℤ) - 1) + 2 ≤ (q : ℤ) ^ (2 * m - 2) := by
      have h1 : (((q ^ (m - 1) * (q - 1) + 2 : ℕ) : ℤ)) ≤ ((q ^ (2 * m - 2) : ℕ) : ℤ) :=
        Int.ofNat_le.mpr hle
      push_cast at h1; rw [hsub] at h1; exact h1
    have hle1 : q ^ (m - 1) * (q - 1) ≤ q ^ (2 * m - 2) := by omega
    apply Nat.cast_injective (R := ℤ)
    rw [Int.toNat_of_nonneg (by linarith), Nat.cast_sub (by omega), Nat.cast_sub hle1,
      Nat.cast_mul, hsub]
    push_cast; ring
  have hμ1 : ((q : ℤ) ^ (2 * m - 2) + -1 * (q : ℤ) ^ (m - 1)).toNat =
      q ^ (2 * m - 2) - q ^ (m - 1) := by
    have hle : q ^ (m - 1) ≤ q ^ (2 * m - 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have hleZ : (q : ℤ) ^ (m - 1) ≤ (q : ℤ) ^ (2 * m - 2) := by exact_mod_cast hle
    apply Nat.cast_injective (R := ℤ)
    rw [Int.toNat_of_nonneg (by omega)]; zify [hle]; ring
  rwa [hk1, hl1, hμ1] at hgen

end Papers.arxiv_2407_15632
