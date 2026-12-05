module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Nurdagül Anbar, Sadmir Kudin, Wilfried Meidl,
Enes Pasalic, and Alexandr Polujan, "Vectorial Negabent Concepts: Similarities, Differences, and
Generalizations", arXiv:2402.05677 (v1), https://arxiv.org/abs/2402.05677. Original paper copyright
(c) 2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2402_05677.VectorialBent4
public import Papers.arxiv_2402_05677.VectorialNegabent

import PaperLib.FieldTheory.Finite.SubfieldLattice
import Mathlib.Algebra.Module.ZMod
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Twisted-Group Structure, Modified Derivatives, Non-Vacuity, and Vectorial Comparison

This module completes Section 1 (lines 177–199) and Section 2 (lines 301–360) of Anbar, Kudin,
Meidl, Pasalic, and Polujan (`arXiv:2402.05677v1`), establishing:

1. **Twisted-graph group structure**: the additive group isomorphism
   `(E × K, ★) ≃+ ℤ₂^{n - k} × ℤ₄^k` (Proposition 2.2(iii)) and its
   specializations at `K = E` (`ℤ₄^n`, Remark 2.3) and `K = 𝔽₂` (`ℤ₂^{n - 1} × ℤ₄`, Section 1
   line 195).
2. **Modified-derivative characterizations & Erratum 1**: equivalence between `c`-bent₄ flatness
   and balancedness of `f(x) + f(x + a) + c · (a ⊙ x)` (multivariate) and
   `f(x) + f(x + a) + Tr^n_1(c^2 a x)` (univariate), together with a genuine-carrier counterexample
   on `GaloisField 2 4` showing that the unsquared `Tr^n_1(c a x)` printed on line 182 can be
   constant.
3. **Non-vacuity & modified-planar contrast**: modified planarity of `x ↦ x^2`, a concrete
   Maiorana–McFarland vectorial bent-bent₄ witness over `GaloisField 2 6 → GaloisField 2 3`, and
   a proof via Nyberg's bound that `x ↦ x^2` on `GaloisField 2 2` is not a shift of any univariate
   vectorial bent function (Remark 2.4).
4. **Comparison between vectorial negabent and vectorial bent₄ functions**:
   `IsUnivariateVectorialNegabent` and the relative difference set characterizations of both
   concepts in `TwistedGraphGroup E 𝔽₂` (Section 2, lines 340–360).

## Main declarations

* `twistedGraphGroupAddEquiv`, `twistedGraphGroupAddEquiv_self`,
  `twistedGraphGroupAddEquiv_zmod2`: additive group isomorphisms for `TwistedGraphGroup E K`.
* `isMultivariateBent4_iff_isBalanced_deriv`, `isUnivariateBent4_iff_isBalanced_deriv`,
  `isUnivariateBent4_one_iff_isBalanced_deriv`: modified-derivative characterizations of
  multivariate and univariate `c`-bent₄ functions.
* `exists_isUnivariateBent4_not_isBalanced_linear_c_deriv`: counterexample on `GaloisField 2 4`
  disproving the unsquared-`c` univariate modified derivative printed on line 182.
* `isModifiedPlanar_sq`, `isUnivariateVectorialBent4_sq`,
  `exists_isVectorialBentBent4_galoisField_six_three`,
  `not_isUnivariateVectorialBent_of_finrank_eq_two_mul`,
  `exists_isUnivariateVectorialBent4_not_vectorialBent_modifiedPlanar`: non-vacuity witnesses and
  modified-planar vs. vectorial-bent contrast.
* `IsUnivariateVectorialNegabent`, `isUnivariateVectorialNegabent_def`,
  `isUnivariateVectorialNegabent_iff`, `isUnivariateVectorialNegabent_iff_forall_twistedGraph_rds`,
  `isUnivariateBent4_iff_rescaled_twistedGraph_rds`,
  `isUnivariateVectorialBent4_iff_forall_rescaled_twistedGraph_rds`: Section 2 comparison
  theorems.

## Source correspondence

* Section 1 (lines 177–199): `isMultivariateBent4_iff_isBalanced_deriv`,
  `isUnivariateBent4_iff_isBalanced_deriv`, `isUnivariateBent4_one_iff_isBalanced_deriv`,
  `twistedGraphGroupAddEquiv_zmod2`.
* Section 2, Proposition 2.2(iii) (`\label{nuwires}`, lines 300–302): `twistedGraphGroupAddEquiv`.
* Section 2, Remarks 2.3 & 2.4 and Corollary 19 discussion (lines 266–268, 314–338):
  `twistedGraphGroupAddEquiv_self`, `isModifiedPlanar_sq`, `isUnivariateVectorialBent4_sq`,
  `exists_isVectorialBentBent4_galoisField_six_three`,
  `not_isUnivariateVectorialBent_of_finrank_eq_two_mul`,
  `exists_isUnivariateVectorialBent4_not_vectorialBent_modifiedPlanar`.
* Section 2 comparison bullets (lines 340–360): `IsUnivariateVectorialNegabent`,
  `isUnivariateVectorialNegabent_iff_forall_twistedGraph_rds`,
  `isUnivariateBent4_iff_rescaled_twistedGraph_rds`,
  `isUnivariateVectorialBent4_iff_forall_rescaled_twistedGraph_rds`.

## Formalization Notes

* Section 1, line 182 (and parenthetical twisted operation on line 193): the parenthetical
  univariate modified derivative is written `f(x) + f(x + a) + Tr^n_1(c a x)` with `c` unsquared,
  whereas under the univariate `c`-bent₄ transform `\label{VTF}` (line 167) and the polarization
  identity `\label{lem:sigma}` (line 596,
  `σ(c, x₁ + x₂) = σ(c, x₁) + σ(c, x₂) + Tr(c x₁) Tr(c x₂) + Tr(c^2 x₁ x₂)`), the exact modified
  derivative is `f(x) + f(x + a) + Tr^n_1(c^2 a x)` (consistent with `Tr^k_1(c^2 F(x))` in
  Proposition 2.2(iv), line 303). We prove `isUnivariateBent4_iff_isBalanced_deriv` with `c^2` and
  construct `exists_isUnivariateBent4_not_isBalanced_linear_c_deriv` on `GaloisField 2 4` for
  `c ∈ 𝔽₄ \ 𝔽₂` where `f(x) + f(x + 1) + Tr^4_1(c x) = σ(c, 1)` is constant and hence unbalanced.
-/

public section

namespace Papers.arxiv_2402_05677

open Finset Function

private lemma zmod2_eq_zero_or_one_cmp : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide

private lemma neg_one_pow_zmod2_add_cmp (a b : ZMod 2) :
    (-1 : ℂ) ^ (a + b).val = (-1 : ℂ) ^ a.val * (-1 : ℂ) ^ b.val := by
  rcases zmod2_eq_zero_or_one_cmp a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one_cmp b with rfl | rfl <;>
    simp [CharTwo.add_self_eq_zero, ZMod.val_zero, ZMod.val_one]

private lemma norm_eq_two_rpow_half_iff_sq_cmp (n : ℕ) (z : ℂ) :
    ‖z‖ = (2 : ℝ) ^ ((n : ℝ) / 2) ↔ ‖z‖ ^ 2 = (2 : ℝ) ^ n := by
  have hsq2 : ((2 : ℝ) ^ ((n : ℝ) / 2)) ^ 2 = (2 : ℝ) ^ n := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ ((n : ℝ) / 2)) 2, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast (2 : ℝ) n]
    congr 1; ring
  constructor
  · intro h; rw [h, hsq2]
  · intro h
    have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / 2) := Real.rpow_nonneg (by norm_num) _
    have hsq : ‖z‖ ^ 2 = ((2 : ℝ) ^ ((n : ℝ) / 2)) ^ 2 := by rw [h, hsq2]
    nlinarith [norm_nonneg z]


/-! ### 1. Twisted-Graph Group Isomorphisms -/


/-- **Proposition 2.2(iii) (`\label{nuwires}`, lines 301–302)**: for finite characteristic-`2`
fields `K ⊆ E` with `[E : 𝔽₂] = n` and `[K : 𝔽₂] = k`, the twisted group `(E × K, ★)` is
isomorphic as an additive group to `(Fin (n - k) → ZMod 2) × (Fin k → ZMod 4)`. -/
theorem twistedGraphGroupAddEquiv
    {K E : Type*} [Field K] [Field E] [Finite E] [Finite K]
    [Algebra (ZMod 2) K] [Algebra (ZMod 2) E] [Algebra K E] [IsScalarTower (ZMod 2) K E] :
    Nonempty
      (TwistedGraphGroup E K ≃+
        (Fin (Module.finrank (ZMod 2) E - Module.finrank (ZMod 2) K) → ZMod 2) ×
          (Fin (Module.finrank (ZMod 2) K) → ZMod 4)) := by
  classical
  let _ := Fintype.ofFinite E
  let _ := Fintype.ofFinite K
  have : CharP E 2 := charP_of_injective_algebraMap' (ZMod 2) 2
  have : CharP K 2 := charP_of_injective_algebraMap' (ZMod 2) 2
  set n : ℕ := Module.finrank (ZMod 2) E
  set k : ℕ := Module.finrank (ZMod 2) K
  have hkn : k ≤ n := by
    have hmul : k * Module.finrank K E = n := Module.finrank_mul_finrank (ZMod 2) K E
    calc k = k * 1 := (mul_one k).symm
      _ ≤ k * Module.finrank K E := Nat.mul_le_mul_left k Module.finrank_pos
      _ = n := hmul
  let φ : E →ₗ[ZMod 2] K :=
    { toFun := fun x ↦ Algebra.trace K E (x * x)
      map_add' := fun x y ↦ by
        have hsq : (x + y) * (x + y) = x * x + y * y := by
          have h2 : (2 : E) = 0 := CharP.cast_eq_zero E 2
          linear_combination x * y * h2
        rw [hsq, map_add]
      map_smul' := fun r x ↦ by
        rcases zmod2_eq_zero_or_one_cmp r with rfl | rfl <;> simp }
  have hφ_surj : Function.Surjective φ := by
    obtain ⟨e₁, he₁⟩ := FiniteField.trace_surjective (K := K) (L := E) 1
    obtain ⟨x₀, hx₀⟩ := (frobenius_inj E 2).bijective_of_finite.2 e₁
    have hx₀_sq : x₀ * x₀ = e₁ := by rw [frobenius_def, sq] at hx₀; exact hx₀
    intro y
    obtain ⟨b, hb⟩ := (frobenius_inj K 2).bijective_of_finite.2 y
    refine ⟨b • x₀, ?_⟩
    change Algebra.trace K E ((b • x₀) * (b • x₀)) = y
    have hmul : (b • x₀) * (b • x₀) = (b ^ 2) • (x₀ * x₀) := by
      simp only [Algebra.smul_def, map_pow]; ring
    rw [hmul, LinearMap.map_smul, hx₀_sq, he₁, smul_eq_mul, mul_one]
    exact hb
  let M : AddSubgroup (TwistedGraphGroup E K) :=
    { carrier := {p : TwistedGraphGroup E K | φ p.fst = 0}
      zero_mem' := by simp [map_zero]
      add_mem' := fun {p q} (hp : φ p.fst = 0) (hq : φ q.fst = 0) ↦ by
        change φ (p + q).fst = 0
        rw [TwistedGraphGroup.add_fst, map_add, hp, hq, add_zero]
      neg_mem' := fun {p} hp ↦ by
        change φ (-p).fst = 0
        rw [TwistedGraphGroup.neg_fst]; exact hp }
  have hM_two : ∀ p : M, 2 • p = 0 := by
    rintro ⟨p, hp⟩
    have htr : Algebra.trace K E (p.fst * p.fst) = 0 := hp
    apply Subtype.ext
    change 2 • p = 0
    rw [two_nsmul]
    ext
    · rw [TwistedGraphGroup.add_fst, TwistedGraphGroup.zero_fst]
      exact CharTwo.add_self_eq_zero p.fst
    · rw [TwistedGraphGroup.add_snd, TwistedGraphGroup.zero_snd, htr, add_zero]
      exact CharTwo.add_self_eq_zero p.snd
  let _ : Module (ZMod 2) M := AddCommGroup.zmodModule hM_two
  have hfinM : Module.finrank (ZMod 2) M = n := by
    let eM : M ≃ {x : E // φ x = 0} × K :=
      { toFun := fun p ↦ (⟨p.1.fst, p.2⟩, p.1.snd)
        invFun := fun q ↦ ⟨⟨q.1.1, q.2⟩, q.1.2⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
    have hker : Nat.card {x : E // φ x = 0} * Nat.card K = Nat.card E :=
      (isBalanced_of_surjective_addMonoidHom (φ := φ.toAddMonoidHom) hφ_surj).natCard_fiber_mul 0
    have hcardM : (Nat.card (ZMod 2)) ^ Module.finrank (ZMod 2) M = 2 ^ n := by
      rw [← Module.natCard_eq_pow_finrank (K := ZMod 2) (V := M),
        Nat.card_congr eM, Nat.card_prod, hker, Nat.card_eq_fintype_card,
        card_eq_two_pow_finrank]
    rw [Nat.card_zmod] at hcardM
    exact Nat.pow_right_injective (by norm_num : 1 < 2) hcardM
  let N' : Submodule (ZMod 2) M :=
    { carrier := {p : M | p.1.fst = 0}
      zero_mem' := TwistedGraphGroup.zero_fst
      add_mem' := fun {p q} (hp : p.1.fst = 0) (hq : q.1.fst = 0) ↦ by
        change (p.1 + q.1).fst = 0
        rw [TwistedGraphGroup.add_fst, hp, hq, add_zero]
      smul_mem' := fun r {p} hp ↦ by
        rcases zmod2_eq_zero_or_one_cmp r with rfl | rfl
        · rw [zero_smul]; exact TwistedGraphGroup.zero_fst
        · rw [one_smul]; exact hp }
  have hfinN : Module.finrank (ZMod 2) N' = k := by
    let eN : N' ≃ K :=
      { toFun := fun p ↦ p.1.1.snd
        invFun := fun y ↦ ⟨⟨⟨0, y⟩, by change φ 0 = 0; exact map_zero φ⟩, rfl⟩
        left_inv := fun p ↦ Subtype.ext (Subtype.ext (TwistedGraphGroup.ext p.2.symm rfl))
        right_inv := fun _ ↦ rfl }
    have hcardN : (Nat.card (ZMod 2)) ^ Module.finrank (ZMod 2) N' = 2 ^ k := by
      rw [← Module.natCard_eq_pow_finrank (K := ZMod 2) (V := N'),
        Nat.card_congr eN, Nat.card_eq_fintype_card, card_eq_two_pow_finrank]
    rw [Nat.card_zmod] at hcardN
    exact Nat.pow_right_injective (by norm_num : 1 < 2) hcardN
  obtain ⟨W, hNW⟩ := Submodule.exists_isCompl N'
  have hfinW : Module.finrank (ZMod 2) W = n - k := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq N' W
    rw [hNW.sup_eq_top, hNW.inf_eq_bot, finrank_top, finrank_bot, add_zero, hfinM, hfinN] at hsum
    omega
  obtain ⟨bW⟩ : Nonempty (Module.Basis (Fin (n - k)) (ZMod 2) W) :=
    ⟨Module.finBasisOfFinrankEq (ZMod 2) W hfinW⟩
  obtain ⟨bK⟩ : Nonempty (Module.Basis (Fin k) (ZMod 2) K) := ⟨Module.finBasis (ZMod 2) K⟩
  choose x hx using fun j : Fin k ↦ hφ_surj (bK j)
  let g : Fin k → TwistedGraphGroup E K := fun j ↦ ⟨x j, 0⟩
  have hg2 : ∀ j : Fin k, 2 • g j = ⟨0, bK j⟩ := fun j ↦ by
    rw [two_nsmul]
    ext
    · rw [TwistedGraphGroup.add_fst]; exact CharTwo.add_self_eq_zero (x j)
    · rw [TwistedGraphGroup.add_snd]
      change 0 + 0 + φ (x j) = bK j
      rw [zero_add, zero_add, hx j]
  have hg4 : ∀ j : Fin k, 4 • g j = 0 := fun j ↦ by
    rw [show 4 = 2 * 2 by rfl, mul_nsmul', hg2 j, two_nsmul]
    ext <;> simp [CharTwo.add_self_eq_zero]
  let cycHom : Fin k → (ZMod 4 →+ TwistedGraphGroup E K) := fun j ↦
    { toFun := fun t ↦ t.val • g j
      map_zero' := by simp
      map_add' := fun a b ↦ by
        rw [ZMod.val_add]
        calc
          ((a.val + b.val) % 4) • g j =
              ((a.val + b.val) % 4) • g j + ((a.val + b.val) / 4) • (4 • g j) := by
                rw [hg4 j, smul_zero, add_zero]
          _ = a.val • g j + b.val • g j := by
                rw [← mul_nsmul', mul_comm _ 4, add_comm, ← add_nsmul, Nat.div_add_mod,
                  add_nsmul] }
  let Φ : W × (Fin k → ZMod 4) →+ TwistedGraphGroup E K :=
    { toFun := fun q ↦ q.1.1.1 + ∑ j : Fin k, cycHom j (q.2 j)
      map_zero' := by simp
      map_add' := fun q₁ q₂ ↦ by
        change (q₁.1 + q₂.1).1.1 + ∑ j : Fin k, cycHom j (q₁.2 j + q₂.2 j) = _
        simp_rw [map_add, Finset.sum_add_distrib]
        change (q₁.1.1.1 + q₂.1.1.1) +
          ((∑ j : Fin k, cycHom j (q₁.2 j)) + (∑ j : Fin k, cycHom j (q₂.2 j))) = _
        abel }
  let fstHom : TwistedGraphGroup E K →+ E :=
    { toFun := TwistedGraphGroup.fst
      map_zero' := TwistedGraphGroup.zero_fst
      map_add' := TwistedGraphGroup.add_fst }
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨w, v⟩ hzero
    have hφ0 : φ (fstHom (Φ (w, v))) = 0 := by rw [hzero, map_zero, map_zero]
    have hφw : φ (fstHom w.1.1) = 0 := w.1.2
    have hφ_sum : φ (fstHom (∑ j : Fin k, cycHom j (v j))) =
        ∑ j : Fin k, ((v j).val : ZMod 2) • bK j := by
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change φ (fstHom ((v j).val • g j)) = _
      rw [map_nsmul, map_nsmul]
      change (v j).val • φ (x j) = _
      rw [hx j, ← Nat.cast_smul_eq_nsmul (ZMod 2)]
    have hlin0 : ∑ j : Fin k, ((v j).val : ZMod 2) • bK j = 0 := by
      have h1 : φ (fstHom w.1.1) + φ (fstHom (∑ j : Fin k, cycHom j (v j))) = 0 := by
        simpa [Φ, map_add] using hφ0
      rwa [hφw, zero_add, hφ_sum] at h1
    have hv_even : ∀ j : Fin k, v j = 0 ∨ v j = 2 := fun j ↦ by
      have hj := Fintype.linearIndependent_iff.mp bK.linearIndependent
        (fun i ↦ ((v i).val : ZMod 2)) hlin0 j
      generalize hv_eq : v j = tv
      rw [hv_eq] at hj
      fin_cases tv
      · left; rfl
      · exfalso; revert hj; decide
      · right; rfl
      · exfalso; revert hj; decide
    let c : Fin k → ZMod 2 := fun j ↦ if v j = 0 then 0 else 1
    have hsum_inr : ∀ s : Finset (Fin k),
        (∑ j ∈ s, cycHom j (v j)) = ⟨0, ∑ j ∈ s, c j • bK j⟩ := fun s ↦ by
      induction s using Finset.induction with
      | empty => ext <;> simp
      | @insert j s hj ih =>
        rw [Finset.sum_insert hj, Finset.sum_insert hj, ih]
        have hterm : cycHom j (v j) = ⟨0, c j • bK j⟩ := by
          rcases hv_even j with h0 | h2
          · ext <;> simp [cycHom, c, h0]
          · have h20 : (2 : ZMod 4) ≠ 0 := by decide
            simp only [cycHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, h2, c, h20, ↓reduceIte,
              one_smul]
            rw [show (2 : ZMod 4).val = 2 by decide, hg2 j]
        rw [hterm]
        ext <;> simp [add_comm]
    let y : K := ∑ j : Fin k, c j • bK j
    have hy_eq : (∑ j : Fin k, cycHom j (v j)) = ⟨0, y⟩ := hsum_inr Finset.univ
    let u : M := ⟨⟨0, y⟩, by change φ 0 = 0; exact map_zero φ⟩
    have hwu : w.1 + u = 0 := Subtype.ext (by simpa [Φ, hy_eq] using hzero)
    have hw_eq : w.1 = u := by
      have h2 : u + u = 0 := two_nsmul u ▸ hM_two u
      calc w.1 = (w.1 + u) + u := by rw [add_assoc, h2, add_zero]
        _ = u := by rw [hwu, zero_add]
    have hw0 : w.1 = 0 := (Submodule.mem_bot (R := ZMod 2)).mp
      (hNW.inf_eq_bot ▸ ⟨hw_eq ▸ (rfl : u ∈ N'), w.2⟩)
    have hy0 : y = 0 := congrArg (fun z : M ↦ z.1.snd) (hw_eq.symm.trans hw0)
    have hc0 : ∀ j : Fin k, c j = 0 :=
      Fintype.linearIndependent_iff.mp bK.linearIndependent c hy0
    have hv0 : v = 0 := funext fun j ↦ by
      rcases hv_even j with h0 | h2
      · exact h0
      · exfalso
        have hcj := hc0 j
        have h20 : (2 : ZMod 4) ≠ 0 := by decide
        simp [c, h2, h20] at hcj
    exact Prod.ext (Subtype.ext hw0) hv0
  have hΦ_card : Fintype.card (W × (Fin k → ZMod 4)) = Fintype.card (TwistedGraphGroup E K) := by
    have hcardW : Fintype.card W = 2 ^ (n - k) := by
      rw [← Nat.card_eq_fintype_card,
        Module.natCard_eq_pow_finrank (K := ZMod 2) (V := W), Nat.card_zmod, hfinW]
    have hcardG : Fintype.card (TwistedGraphGroup E K) = Fintype.card E * Fintype.card K := by
      simp_rw [← Nat.card_eq_fintype_card]
      rw [← Nat.card_prod]
      exact Nat.card_congr (α := TwistedGraphGroup E K) (β := E × K)
        { toFun := fun p ↦ (p.fst, p.snd)
          invFun := fun p ↦ ⟨p.1, p.2⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rw [Fintype.card_prod, hcardW, Fintype.card_fun, ZMod.card, Fintype.card_fin,
      hcardG, card_eq_two_pow_finrank, card_eq_two_pow_finrank, show 4 = 2 ^ 2 by rfl,
      ← pow_mul]
    change 2 ^ (n - k) * 2 ^ (2 * k) = 2 ^ n * 2 ^ k
    rw [← pow_add, ← pow_add]
    congr 1; omega
  let eΦ : W × (Fin k → ZMod 4) ≃+ TwistedGraphGroup E K :=
    AddEquiv.ofBijective Φ ((Fintype.bijective_iff_injective_and_card Φ).mpr ⟨hΦ_inj, hΦ_card⟩)
  exact ⟨eΦ.symm.trans (bW.equivFun.toAddEquiv.prodCongr (AddEquiv.refl (Fin k → ZMod 4)))⟩

/-- **Remark 2.3 (lines 266–268, 315–316)**: when `K = E`, the twisted group `(E × E, ★)` is
isomorphic as an additive group to `Fin (Module.finrank (ZMod 2) E) → ZMod 4`. -/
theorem twistedGraphGroupAddEquiv_self
    {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E] :
    Nonempty (TwistedGraphGroup E E ≃+ (Fin (Module.finrank (ZMod 2) E) → ZMod 4)) := by
  obtain ⟨e⟩ := twistedGraphGroupAddEquiv (K := E) (E := E)
  let e0 : (Fin (Module.finrank (ZMod 2) E - Module.finrank (ZMod 2) E) → ZMod 2) ×
      (Fin (Module.finrank (ZMod 2) E) → ZMod 4) ≃+
      (Fin (Module.finrank (ZMod 2) E) → ZMod 4) :=
    { toFun := Prod.snd
      invFun := fun v ↦ (0, v)
      left_inv := fun ⟨_, _⟩ ↦ Prod.ext (funext fun i ↦ False.elim (by have := i.isLt; omega)) rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  exact ⟨e.trans e0⟩

/-- **Section 1 (line 195)**: when `K = 𝔽₂`, the twisted group `(E × 𝔽₂, ★)` is isomorphic as an
additive group to `(Fin (Module.finrank (ZMod 2) E - 1) → ZMod 2) × ZMod 4`. -/
theorem twistedGraphGroupAddEquiv_zmod2
    {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E] :
    Nonempty
      (TwistedGraphGroup E (ZMod 2) ≃+
        (Fin (Module.finrank (ZMod 2) E - 1) → ZMod 2) × ZMod 4) := by
  obtain ⟨e⟩ := twistedGraphGroupAddEquiv (K := ZMod 2) (E := E)
  have h1 : Module.finrank (ZMod 2) (ZMod 2) = 1 := Module.finrank_self (ZMod 2)
  let e0 : (Fin (Module.finrank (ZMod 2) E - Module.finrank (ZMod 2) (ZMod 2)) → ZMod 2) ≃+
      (Fin (Module.finrank (ZMod 2) E - 1) → ZMod 2) :=
    { toFun := fun f i ↦ f (i.cast (by rw [h1]))
      invFun := fun g j ↦ g (j.cast (by rw [h1]))
      left_inv := fun _ ↦ funext fun _ ↦ rfl
      right_inv := fun _ ↦ funext fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  let e1 : (Fin (Module.finrank (ZMod 2) (ZMod 2)) → ZMod 4) ≃+ ZMod 4 :=
    { toFun := fun v ↦ v ⟨0, by omega⟩
      invFun := fun z _ ↦ z
      left_inv := fun _ ↦ funext fun i ↦ congrArg _ (Fin.ext (by have := i.isLt; omega))
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  exact ⟨e.trans (e0.prodCongr e1)⟩


/-! ### 2. Section 1 Modified Derivative Characterizations -/


private lemma isBalanced_zmod2_iff_sum_eq_zero {α : Type*} [Fintype α] (g : α → ZMod 2) :
    IsBalanced g ↔ ∑ x : α, (-1 : ℂ) ^ (g x).val = 0 := by
  rw [isBalanced_iff_sum_addChar_eq_zero]
  let φ₀ : AddChar (ZMod 2) ℂ :=
    { toFun := fun z ↦ (-1 : ℂ) ^ z.val
      map_zero_eq_one' := by simp
      map_add_eq_mul' := fun a b ↦ neg_one_pow_zmod2_add_cmp a b }
  have hφ₀_ne : φ₀ ≠ 1 := by
    intro h1
    have h := DFunLike.congr_fun h1 1
    simp [φ₀, ZMod.val_one] at h
    norm_num at h
  refine ⟨fun h ↦ h φ₀ hφ₀_ne, fun h0 φ hφ ↦ ?_⟩
  have hφ1_sq : φ 1 * φ 1 = 1 := by
    rw [← φ.map_add_eq_mul, show (1 : ZMod 2) + 1 = 0 by decide, φ.map_zero_eq_one]
  have hφ1 : φ 1 = -1 := by
    rcases mul_self_eq_one_iff.mp hφ1_sq with h1 | hm1
    · exfalso; apply hφ; ext z
      rcases zmod2_eq_zero_or_one_cmp z with rfl | rfl
      · exact φ.map_zero_eq_one
      · exact h1
    · exact hm1
  have hφ_eq : ∀ z : ZMod 2, φ z = (-1 : ℂ) ^ z.val := fun z ↦ by
    rcases zmod2_eq_zero_or_one_cmp z with rfl | rfl
    · simp [φ.map_zero_eq_one]
    · simp [hφ1, ZMod.val_one]
  simpa only [hφ_eq] using h0

private lemma I_pow_zmod2_mul_star (t₁ t₂ : ZMod 2) :
    Complex.I ^ t₁.val * star (Complex.I ^ t₂.val) =
      (-1 : ℂ) ^ ((t₁ + t₂) * t₂).val * Complex.I ^ (t₁ + t₂).val := by
  rcases zmod2_eq_zero_or_one_cmp t₁ with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one_cmp t₂ with rfl | rfl <;>
    simp [CharTwo.add_self_eq_zero, ZMod.val_zero, ZMod.val_one]

private lemma complex_neg_one_pow_mul_I_pow_conj (a b t₁ t₂ : ZMod 2) :
    ((-1 : ℂ) ^ a.val * Complex.I ^ t₁.val) *
      star ((-1 : ℂ) ^ b.val * Complex.I ^ t₂.val) =
    (-1 : ℂ) ^ (a + b + (t₁ + t₂) * t₂).val * Complex.I ^ (t₁ + t₂).val := by
  rw [star_mul', star_pow, star_neg, star_one, mul_mul_mul_comm,
    ← neg_one_pow_zmod2_add_cmp, I_pow_zmod2_mul_star,
    ← mul_assoc, ← neg_one_pow_zmod2_add_cmp]

private lemma norm_sq_multivariateNegaTransform {n : ℕ} (c : Fin n → ZMod 2)
    (f : (Fin n → ZMod 2) → ZMod 2) (b : Fin n → ZMod 2) :
    ((‖multivariateNegaTransform c f b‖ ^ 2 : ℝ) : ℂ) =
      ∑ a : Fin n → ZMod 2,
        ((-1 : ℂ) ^ (s2Form c a).val * Complex.I ^ (c ⬝ᵥ a).val *
          (∑ x : Fin n → ZMod 2,
            (-1 : ℂ) ^ (f x + f (x + a) + c ⬝ᵥ (fun i ↦ a i * x i)).val)) *
        (-1 : ℂ) ^ (b ⬝ᵥ a).val := by
  have hsq : ((‖multivariateNegaTransform c f b‖ ^ 2 : ℝ) : ℂ) =
      multivariateNegaTransform c f b * star (multivariateNegaTransform c f b) := by
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hsq, multivariateNegaTransform_def, star_sum, Finset.sum_mul_sum]
  have hinner : ∀ x : Fin n → ZMod 2,
      (∑ y : Fin n → ZMod 2,
        ((-1 : ℂ) ^ (f y + s2Form c y + b ⬝ᵥ y).val * Complex.I ^ (c ⬝ᵥ y).val) *
          star ((-1 : ℂ) ^ (f x + s2Form c x + b ⬝ᵥ x).val * Complex.I ^ (c ⬝ᵥ x).val)) =
      ∑ a : Fin n → ZMod 2,
        ((-1 : ℂ) ^ (s2Form c a).val * Complex.I ^ (c ⬝ᵥ a).val *
          (-1 : ℂ) ^ (f x + f (x + a) + c ⬝ᵥ (fun i ↦ a i * x i)).val) *
        (-1 : ℂ) ^ (b ⬝ᵥ a).val := fun x ↦ by
    rw [← Equiv.sum_comp (Equiv.addLeft x)]
    have haddLeft : ∀ a : Fin n → ZMod 2, (Equiv.addLeft x) a = x + a := fun _ ↦ rfl
    simp_rw [haddLeft]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [complex_neg_one_pow_mul_I_pow_conj]
    have hdot_ca : c ⬝ᵥ (x + a) + c ⬝ᵥ x = c ⬝ᵥ a := by
      rw [dotProduct_add]; linear_combination CharTwo.add_self_eq_zero (c ⬝ᵥ x)
    have hmul_comm : c ⬝ᵥ (x * a) = c ⬝ᵥ (fun i ↦ a i * x i) := by
      simp only [dotProduct, Pi.mul_apply]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hphase :
        (f (x + a) + s2Form c (x + a) + b ⬝ᵥ (x + a)) +
          (f x + s2Form c x + b ⬝ᵥ x) + (c ⬝ᵥ (x + a) + c ⬝ᵥ x) * (c ⬝ᵥ x) =
        s2Form c a + (f x + f (x + a) + c ⬝ᵥ (fun i ↦ a i * x i)) + b ⬝ᵥ a := by
      rw [hdot_ca, s2Form_add c x a, hmul_comm, dotProduct_add]
      linear_combination CharTwo.add_self_eq_zero (s2Form c x) +
        CharTwo.add_self_eq_zero (b ⬝ᵥ x) + CharTwo.add_self_eq_zero ((c ⬝ᵥ x) * (c ⬝ᵥ a))
    rw [hphase, hdot_ca, neg_one_pow_zmod2_add_cmp, neg_one_pow_zmod2_add_cmp]
    ring
  rw [Finset.sum_comm, Finset.sum_congr rfl (fun j _ ↦ hinner j), Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [← Finset.sum_mul, ← Finset.mul_sum]

private lemma sum_neg_one_pow_dotProduct_complex {n : ℕ} (v : Fin n → ZMod 2) :
    (∑ b : Fin n → ZMod 2, (-1 : ℂ) ^ (b ⬝ᵥ v).val) =
      if v = 0 then (2 : ℂ) ^ n else 0 := by
  split_ifs with hv
  · subst hv; simp [dotProduct, ZMod.card, Fintype.card_fin]
  · obtain ⟨i, hi⟩ : ∃ i : Fin n, v i ≠ 0 := by
      by_contra hall; push Not at hall; exact hv (funext hall)
    have hvi : v i = 1 :=
      (zmod2_eq_zero_or_one_cmp (v i)).resolve_left hi
    let e : Fin n → ZMod 2 := Pi.single i 1
    have hev : e ⬝ᵥ v = 1 := by simp [e, hvi]
    have hneg : (∑ b : Fin n → ZMod 2, (-1 : ℂ) ^ (b ⬝ᵥ v).val) =
        -(∑ b : Fin n → ZMod 2, (-1 : ℂ) ^ (b ⬝ᵥ v).val) := by
      calc (∑ b : Fin n → ZMod 2, (-1 : ℂ) ^ (b ⬝ᵥ v).val)
          = ∑ b : Fin n → ZMod 2, (-1 : ℂ) ^ ((b + e) ⬝ᵥ v).val :=
            (Equiv.sum_comp (Equiv.addRight e) _).symm
        _ = ∑ b : Fin n → ZMod 2, (-1 : ℂ) ^ (b ⬝ᵥ v).val * (-1 : ℂ) :=
            Finset.sum_congr rfl fun b _ ↦ by
              rw [add_dotProduct, hev, neg_one_pow_zmod2_add_cmp, ZMod.val_one, pow_one]
        _ = -(∑ b : Fin n → ZMod 2, (-1 : ℂ) ^ (b ⬝ᵥ v).val) := by
            rw [← Finset.sum_mul, mul_neg_one]
    exact (mul_eq_zero.mp (by linear_combination hneg :
      (2 : ℂ) * ∑ b : Fin n → ZMod 2, (-1 : ℂ) ^ (b ⬝ᵥ v).val = 0)).resolve_left two_ne_zero

/-- **Section 1 (lines 177–186)**: a multivariate Boolean function `f : (Fin n → ZMod 2) → ZMod 2`
is `c`-bent₄ if and only if for every nonzero `a : Fin n → ZMod 2`, the modified derivative
`x ↦ f(x) + f(x + a) + c · (a ⊙ x)` is balanced. -/
theorem isMultivariateBent4_iff_isBalanced_deriv {n : ℕ} (c : Fin n → ZMod 2)
    (f : (Fin n → ZMod 2) → ZMod 2) :
    IsMultivariateBent4 c f ↔
      ∀ a : Fin n → ZMod 2, a ≠ 0 →
        IsBalanced (fun x : Fin n → ZMod 2 ↦ f x + f (x + a) + c ⬝ᵥ (fun i ↦ a i * x i)) := by
  let h : (Fin n → ZMod 2) → ℂ := fun a ↦
    (-1 : ℂ) ^ (s2Form c a).val * Complex.I ^ (c ⬝ᵥ a).val *
      (∑ x : Fin n → ZMod 2,
        (-1 : ℂ) ^ (f x + f (x + a) + c ⬝ᵥ (fun i ↦ a i * x i)).val)
  have hh0 : h 0 = (2 : ℂ) ^ n := by
    have hsum0 : (∑ x : Fin n → ZMod 2,
        (-1 : ℂ) ^ (f x + f (x + 0) + c ⬝ᵥ (fun i ↦ (0 : Fin n → ZMod 2) i * x i)).val) =
        (2 : ℂ) ^ n := by
      simp_rw [fun x : Fin n → ZMod 2 ↦
        (by simp [CharTwo.add_self_eq_zero] :
          (-1 : ℂ) ^ (f x + f (x + 0) + c ⬝ᵥ (fun i ↦ (0 : Fin n → ZMod 2) i * x i)).val = 1)]
      simp [ZMod.card, Fintype.card_fin]
    dsimp only [h]; rw [hsum0]; simp
  have hbent_iff : IsMultivariateBent4 c f ↔
      ∀ b : Fin n → ZMod 2, ∑ a : Fin n → ZMod 2, h a * (-1 : ℂ) ^ (b ⬝ᵥ a).val = h 0 := by
    rw [isMultivariateBent4_iff]
    refine forall_congr' fun b ↦ ?_
    rw [norm_eq_two_rpow_half_iff_sq_cmp, ← Complex.ofReal_inj,
      norm_sq_multivariateNegaTransform c f b, hh0]
    push_cast; rfl
  have hfour_iff :
      (∀ b : Fin n → ZMod 2, ∑ a : Fin n → ZMod 2, h a * (-1 : ℂ) ^ (b ⬝ᵥ a).val = h 0) ↔
        ∀ a : Fin n → ZMod 2, a ≠ 0 → h a = 0 := by
    refine ⟨fun hall a₀ ha₀ ↦ ?_, fun ha b ↦ ?_⟩
    · have hrhs : (∑ b : Fin n → ZMod 2, h 0 * (-1 : ℂ) ^ (b ⬝ᵥ a₀).val) = 0 := by
        rw [← Finset.mul_sum, sum_neg_one_pow_dotProduct_complex,
          ite_eq_right_iff.mpr fun h0 ↦ (ha₀ h0).elim, mul_zero]
      have hlhs :
          (∑ b : Fin n → ZMod 2,
            (∑ a : Fin n → ZMod 2, h a * (-1 : ℂ) ^ (b ⬝ᵥ a).val) *
              (-1 : ℂ) ^ (b ⬝ᵥ a₀).val) = h a₀ * (2 : ℂ) ^ n := by
        simp_rw [Finset.sum_mul, mul_assoc]
        rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum, ← neg_one_pow_zmod2_add_cmp, ← dotProduct_add,
          sum_neg_one_pow_dotProduct_complex]
        rw [Finset.sum_eq_single a₀]
        · rw [show a₀ + a₀ = 0 from funext fun i ↦ CharTwo.add_self_eq_zero (a₀ i)]; simp
        · intro a _ haa₀
          have hne : a + a₀ ≠ 0 :=
            fun h0 ↦ haa₀ (funext fun i ↦ CharTwo.add_eq_zero.mp (congr_fun h0 i))
          simp [hne]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ a₀))
      have heq : h a₀ * (2 : ℂ) ^ n = 0 := by
        rw [← hlhs, ← hrhs]; exact Finset.sum_congr rfl fun b _ ↦ by rw [hall b]
      exact (mul_eq_zero.mp heq).resolve_right (pow_ne_zero n two_ne_zero)
    · rw [Finset.sum_eq_single 0]
      · simp
      · intro a _ ha0; rw [ha a ha0, zero_mul]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ 0))
  rw [hbent_iff, hfour_iff]
  refine forall_congr' fun a ↦ imp_congr_right fun _ ↦ ?_
  rw [isBalanced_zmod2_iff_sum_eq_zero]
  dsimp only [h]
  exact ⟨fun h0 ↦ (mul_eq_zero.mp h0).resolve_left
      (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ Complex.I_ne_zero)),
    fun h0 ↦ by rw [h0, mul_zero]⟩

private lemma norm_sq_univariateNegaTransform {E : Type*} [Field E] [Fintype E]
    [Algebra (ZMod 2) E] (c : E) (f : E → ZMod 2) (b : E) :
    ((‖univariateNegaTransform c f b‖ ^ 2 : ℝ) : ℂ) =
      ∑ a : E,
        ((-1 : ℂ) ^ (sigmaBool c a).val *
          Complex.I ^ (Algebra.trace (ZMod 2) E (c * a)).val *
          (∑ x : E,
            (-1 : ℂ) ^
              (f x + f (x + a) + Algebra.trace (ZMod 2) E (c ^ 2 * a * x)).val)) *
        (-1 : ℂ) ^ (Algebra.trace (ZMod 2) E (b * a)).val := by
  have : CharP E 2 := charP_of_injective_algebraMap' (ZMod 2) 2
  have hsq : ((‖univariateNegaTransform c f b‖ ^ 2 : ℝ) : ℂ) =
      univariateNegaTransform c f b * star (univariateNegaTransform c f b) := by
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hsq, univariateNegaTransform_eq_sum, star_sum, Finset.sum_mul_sum]
  have hinner : ∀ x : E,
      (∑ y : E,
        ((-1 : ℂ) ^ (f y + sigmaBool c y + Algebra.trace (ZMod 2) E (b * y)).val *
            Complex.I ^ (Algebra.trace (ZMod 2) E (c * y)).val) *
          star ((-1 : ℂ) ^ (f x + sigmaBool c x + Algebra.trace (ZMod 2) E (b * x)).val *
            Complex.I ^ (Algebra.trace (ZMod 2) E (c * x)).val)) =
      ∑ a : E,
        ((-1 : ℂ) ^ (sigmaBool c a).val *
          Complex.I ^ (Algebra.trace (ZMod 2) E (c * a)).val *
          (-1 : ℂ) ^
            (f x + f (x + a) + Algebra.trace (ZMod 2) E (c ^ 2 * a * x)).val) *
        (-1 : ℂ) ^ (Algebra.trace (ZMod 2) E (b * a)).val := fun x ↦ by
    rw [← Equiv.sum_comp (Equiv.addLeft x)]
    have haddLeft : ∀ a : E, (Equiv.addLeft x) a = x + a := fun _ ↦ rfl
    simp_rw [haddLeft]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [complex_neg_one_pow_mul_I_pow_conj]
    have htr_ca :
        Algebra.trace (ZMod 2) E (c * (x + a)) + Algebra.trace (ZMod 2) E (c * x) =
          Algebra.trace (ZMod 2) E (c * a) := by
      rw [mul_add, map_add]
      linear_combination CharTwo.add_self_eq_zero (Algebra.trace (ZMod 2) E (c * x))
    have hmul_comm :
        Algebra.trace (ZMod 2) E (c ^ 2 * x * a) = Algebra.trace (ZMod 2) E (c ^ 2 * a * x) := by
      congr 1; ring
    have hphase :
        (f (x + a) + sigmaBool c (x + a) + Algebra.trace (ZMod 2) E (b * (x + a))) +
          (f x + sigmaBool c x + Algebra.trace (ZMod 2) E (b * x)) +
          (Algebra.trace (ZMod 2) E (c * (x + a)) + Algebra.trace (ZMod 2) E (c * x)) *
            Algebra.trace (ZMod 2) E (c * x) =
        sigmaBool c a +
          (f x + f (x + a) + Algebra.trace (ZMod 2) E (c ^ 2 * a * x)) +
          Algebra.trace (ZMod 2) E (b * a) := by
      rw [htr_ca, sigmaBool_add c x a, hmul_comm, mul_add, map_add]
      linear_combination CharTwo.add_self_eq_zero (sigmaBool c x) +
        CharTwo.add_self_eq_zero (Algebra.trace (ZMod 2) E (b * x)) +
        CharTwo.add_self_eq_zero
          (Algebra.trace (ZMod 2) E (c * x) * Algebra.trace (ZMod 2) E (c * a))
    rw [hphase, htr_ca, neg_one_pow_zmod2_add_cmp, neg_one_pow_zmod2_add_cmp]
    ring
  rw [Finset.sum_comm, Finset.sum_congr rfl (fun j _ ↦ hinner j), Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [← Finset.sum_mul, ← Finset.mul_sum]

/-- **Section 1 (lines 177–186, corrected `c^2` derivative)**: a univariate Boolean function
`f : E → ZMod 2` on a finite characteristic-`2` field `E` is `c`-bent₄ if and only if for every
nonzero `a : E`, `x ↦ f(x) + f(x + a) + Tr(c^2 a x)` is balanced. -/
theorem isUnivariateBent4_iff_isBalanced_deriv {E : Type*} [Field E] [Finite E]
    [Algebra (ZMod 2) E] (c : E) (f : E → ZMod 2) :
    IsUnivariateBent4 c f ↔
      ∀ a : E, a ≠ 0 →
        IsBalanced (fun x : E ↦ f x + f (x + a) + Algebra.trace (ZMod 2) E (c ^ 2 * a * x)) := by
  let _ := Fintype.ofFinite E
  let h : E → ℂ := fun a ↦
    (-1 : ℂ) ^ (sigmaBool c a).val * Complex.I ^ (Algebra.trace (ZMod 2) E (c * a)).val *
      (∑ x : E,
        (-1 : ℂ) ^ (f x + f (x + a) + Algebra.trace (ZMod 2) E (c ^ 2 * a * x)).val)
  have hh0 : h 0 = (2 : ℂ) ^ Module.finrank (ZMod 2) E := by
    have hsum0 : (∑ x : E,
        (-1 : ℂ) ^ (f x + f (x + 0) + Algebra.trace (ZMod 2) E (c ^ 2 * 0 * x)).val) =
        (2 : ℂ) ^ Module.finrank (ZMod 2) E := by
      simp_rw [fun x : E ↦ (by simp [CharTwo.add_self_eq_zero] :
        (-1 : ℂ) ^ (f x + f (x + 0) + Algebra.trace (ZMod 2) E (c ^ 2 * 0 * x)).val = 1)]
      simp [card_eq_two_pow_finrank]
    dsimp only [h]; rw [hsum0]; simp
  have hbent_iff : IsUnivariateBent4 c f ↔
      ∀ b : E, ∑ a : E, h a * (-1 : ℂ) ^ (Algebra.trace (ZMod 2) E (b * a)).val = h 0 := by
    rw [isUnivariateBent4_iff]
    refine forall_congr' fun b ↦ ?_
    rw [norm_eq_two_rpow_half_iff_sq_cmp, ← Complex.ofReal_inj,
      norm_sq_univariateNegaTransform c f b, hh0]
    push_cast; rfl
  have hfour_iff :
      (∀ b : E, ∑ a : E, h a * (-1 : ℂ) ^ (Algebra.trace (ZMod 2) E (b * a)).val = h 0) ↔
        ∀ a : E, a ≠ 0 → h a = 0 := by
    have h0_equiv := forall_sum_sigmaBool_eq_apply_zero_iff h (0 : E)
    have hsimp : ∀ b : E,
        (∑ z : E, h z *
          (-1 : ℂ) ^ (Algebra.trace (ZMod 2) E (b * z) + sigmaBool (0 : E) z).val *
          Complex.I ^ (Algebra.trace (ZMod 2) E ((0 : E) * z)).val) =
        ∑ a : E, h a * (-1 : ℂ) ^ (Algebra.trace (ZMod 2) E (b * a)).val := fun b ↦
      Finset.sum_congr rfl fun a _ ↦ by simp [sigmaBool_zero_left]
    simp_rw [hsimp] at h0_equiv
    exact h0_equiv
  rw [hbent_iff, hfour_iff]
  refine forall_congr' fun a ↦ imp_congr_right fun _ ↦ ?_
  rw [isBalanced_zmod2_iff_sum_eq_zero]
  dsimp only [h]
  exact ⟨fun h0 ↦ (mul_eq_zero.mp h0).resolve_left
      (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ Complex.I_ne_zero)),
    fun h0 ↦ by rw [h0, mul_zero]⟩

/-- Specialization of `isUnivariateBent4_iff_isBalanced_deriv` at `c = 1`: `f : E → ZMod 2` is
univariate negabent (`1`-bent₄) if and only if `x ↦ f(x) + f(x + a) + Tr(a x)` is balanced for
every nonzero `a : E`. -/
theorem isUnivariateBent4_one_iff_isBalanced_deriv {E : Type*} [Field E] [Finite E]
    [Algebra (ZMod 2) E] (f : E → ZMod 2) :
    IsUnivariateBent4 (1 : E) f ↔
      ∀ a : E, a ≠ 0 →
        IsBalanced (fun x : E ↦ f x + f (x + a) + Algebra.trace (ZMod 2) E (a * x)) := by
  simpa using isUnivariateBent4_iff_isBalanced_deriv (1 : E) f


/-! ### 3. Erratum 1 Counterexample (Unsquared `c` in Univariate Modified Derivative) -/


/-- **Erratum 1 counterexample (Section 1, lines 182 & 193)**: over `GaloisField 2 4`, there exist
`c ≠ 0` (in `𝔽₄ \ 𝔽₂`) and a univariate `c`-bent₄ function `f : GaloisField 2 4 → ZMod 2` such
that the unsquared-`c` expression `x ↦ f(x) + f(x + 1) + Tr^4_1(c · 1 · x)` printed on line 182
is constant (equal to `σ(c, 1)`) and therefore not balanced. -/
theorem exists_isUnivariateBent4_not_isBalanced_linear_c_deriv :
    ∃ (c : GaloisField 2 4) (f : GaloisField 2 4 → ZMod 2),
      c ≠ 0 ∧ IsUnivariateBent4 c f ∧
        ¬ IsBalanced
          (fun x ↦ f x + f (x + 1) + Algebra.trace (ZMod 2) (GaloisField 2 4) (c * 1 * x)) := by
  classical
  let _ : Fintype (GaloisField 2 4) := Fintype.ofFinite _
  have : CharP (GaloisField 2 4) 2 := charP_of_injective_algebraMap' (ZMod 2) 2
  have hfin : Module.finrank (ZMod 2) (GaloisField 2 4) = 4 := GaloisField.finrank 2 (by norm_num)
  have hcard : Fintype.card (GaloisField 2 4) = 16 := by
    rw [card_eq_two_pow_finrank, hfin]; norm_num
  have hcard_units : Fintype.card (GaloisField 2 4)ˣ = 15 := by rw [Fintype.card_units, hcard]
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (GaloisField 2 4)ˣ)
  have hord : orderOf g = 15 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hcard_units]
  let u : (GaloisField 2 4)ˣ := g ^ 5
  let c : GaloisField 2 4 := (u : GaloisField 2 4)
  have hc0 : c ≠ 0 := u.ne_zero
  have hu3 : u ^ 3 = 1 := by
    rw [← pow_mul, show 5 * 3 = 15 by rfl, ← hord, pow_orderOf_eq_one]
  have hc3 : c ^ 3 = 1 := by simpa [c, u] using congrArg Units.val hu3
  have hc_ne1 : c ≠ 1 := fun h1 ↦ by
    have hdvd := orderOf_dvd_of_pow_eq_one (Units.ext h1 : g ^ 5 = 1)
    rw [hord] at hdvd; omega
  have hc_quad : c ^ 2 + c + 1 = 0 := by
    have h11 : (1 : GaloisField 2 4) + 1 = 0 := CharTwo.add_self_eq_zero 1
    have h2 : (2 : GaloisField 2 4) = 0 := CharP.cast_eq_zero (GaloisField 2 4) 2
    have hprod : (c + 1) * (c ^ 2 + c + 1) = 0 := by
      linear_combination hc3 + h11 + (c ^ 2 + c) * h2
    exact (mul_eq_zero.mp hprod).resolve_left (fun h0 ↦ hc_ne1 (CharTwo.add_eq_zero.mp h0))
  have hc8 : c ^ 8 = c ^ 2 := by
    calc c ^ 8 = (c ^ 3) ^ 2 * c ^ 2 := by ring
      _ = c ^ 2 := by rw [hc3]; ring
  have hc8_add_c : c ^ 8 + c = 1 := by
    have h11 : (1 : GaloisField 2 4) + 1 = 0 := CharTwo.add_self_eq_zero 1
    rw [hc8]; linear_combination hc_quad - h11
  have htr_c : Algebra.trace (ZMod 2) (GaloisField 2 4) c = 0 := by
    apply FaithfulSMul.algebraMap_injective (ZMod 2) (GaloisField 2 4)
    rw [map_zero, algebraMap_trace_eq_sum_pow_two, hfin,
      Fin.sum_univ_four (fun i : Fin 4 ↦ c ^ (2 ^ i.val))]
    norm_num
    have hc4 : c ^ 4 = c := by calc c ^ 4 = c * c ^ 3 := by ring
      _ = c := by rw [hc3, mul_one]
    rw [hc4, hc8]
    linear_combination CharTwo.add_self_eq_zero (c + c ^ 2)
  let h : GaloisField 2 4 → ZMod 2 :=
    fun x ↦ Algebra.trace (ZMod 2) (GaloisField 2 4) (c * x ^ 3)
  have hh_deriv : ∀ a x : GaloisField 2 4,
      h x + h (x + a) =
        Algebra.trace (ZMod 2) (GaloisField 2 4) ((c ^ 8 * a ^ 8 + c * a ^ 2) * x) +
          Algebra.trace (ZMod 2) (GaloisField 2 4) (c * a ^ 3) := fun a x ↦ by
    dsimp only [h]
    have hx16 : x ^ 16 = x := by simpa [hcard] using FiniteField.pow_card x
    have htr_sq :
        Algebra.trace (ZMod 2) (GaloisField 2 4) (c * a * x ^ 2) =
          Algebra.trace (ZMod 2) (GaloisField 2 4) (c ^ 8 * a ^ 8 * x) := by
      rw [← trace_pow_two (c * a * x ^ 2), ← trace_pow_two ((c * a * x ^ 2) ^ 2),
        ← trace_pow_two (((c * a * x ^ 2) ^ 2) ^ 2)]
      congr 1
      calc (((c * a * x ^ 2) ^ 2) ^ 2) ^ 2 = c ^ 8 * a ^ 8 * x ^ 16 := by ring
        _ = c ^ 8 * a ^ 8 * x := by rw [hx16]
    have hcube : (x + a) ^ 3 = x ^ 3 + x ^ 2 * a + x * a ^ 2 + a ^ 3 := by
      have h2 : (2 : GaloisField 2 4) = 0 := CharP.cast_eq_zero (GaloisField 2 4) 2
      linear_combination (x ^ 2 * a + x * a ^ 2) * h2
    have hexp :
        c * x ^ 3 + c * (x + a) ^ 3 =
          c * x ^ 3 + c * x ^ 3 + c * a * x ^ 2 + c * a ^ 2 * x + c * a ^ 3 := by
      rw [hcube]; ring
    rw [← map_add, hexp, map_add, map_add, map_add, map_add, htr_sq,
      CharTwo.add_self_eq_zero (Algebra.trace (ZMod 2) (GaloisField 2 4) (c * x ^ 3)),
      zero_add, ← map_add, ← add_mul]
  have hh_bent : IsUnivariateBent h := by
    have h0_bent : IsUnivariateBent4 (0 : GaloisField 2 4) h := by
      rw [isUnivariateBent4_iff_isBalanced_deriv]
      intro a ha
      have heq :
          (fun x : GaloisField 2 4 ↦
            h x + h (x + a) + Algebra.trace (ZMod 2) (GaloisField 2 4) (0 ^ 2 * a * x)) =
          fun x : GaloisField 2 4 ↦
            Algebra.trace (ZMod 2) (GaloisField 2 4) ((c ^ 8 * a ^ 8 + c * a ^ 2) * x) +
              Algebra.trace (ZMod 2) (GaloisField 2 4) (c * a ^ 3) := by
        ext x; rw [hh_deriv a x]; simp
      rw [heq]
      let w : GaloisField 2 4 := c ^ 8 * a ^ 8 + c * a ^ 2
      have hw : w ≠ 0 := by
        intro hw0
        have heq_w : c ^ 8 * a ^ 8 = c * a ^ 2 := CharTwo.add_eq_zero.mp hw0
        have ha15 : a ^ 15 = 1 := by
          simpa using congrArg Units.val (by rw [← hcard_units]; exact pow_card_eq_one :
            (Units.mk0 a ha) ^ 15 = 1)
        have hca9 : c = a ^ 9 := by
          calc c = (c * c ^ 3) * a ^ 15 := by rw [hc3, ha15, mul_one, mul_one]
            _ = (c ^ 8 * a ^ 8) * (c ^ 2 * a ^ 7) := by rw [hc8]; ring
            _ = (c * a ^ 2) * (c ^ 2 * a ^ 7) := by rw [heq_w]
            _ = c ^ 3 * a ^ 9 := by ring
            _ = a ^ 9 := by rw [hc3, one_mul]
        have hc5 : c ^ 5 = 1 := by
          calc c ^ 5 = (a ^ 9) ^ 5 := by rw [hca9]
            _ = (a ^ 15) ^ 3 := by ring
            _ = 1 := by rw [ha15, one_pow]
        exact hc_ne1 (by calc c = c * c ^ 5 := by rw [hc5, mul_one]
          _ = (c ^ 3) ^ 2 := by ring
          _ = 1 := by rw [hc3, one_pow])
      let trW : GaloisField 2 4 →+ ZMod 2 :=
        { toFun := fun x ↦ Algebra.trace (ZMod 2) (GaloisField 2 4) (w * x)
          map_zero' := by simp
          map_add' := fun x₁ x₂ ↦ by rw [mul_add, map_add] }
      have htrW_surj : Function.Surjective trW := by
        intro z
        rcases zmod2_eq_zero_or_one_cmp z with rfl | rfl
        · exact ⟨0, by simp [trW]⟩
        · obtain ⟨z₀, hz₀⟩ := FiniteField.trace_surjective (K := ZMod 2) (L := GaloisField 2 4) 1
          refine ⟨w⁻¹ * z₀, ?_⟩
          change Algebra.trace (ZMod 2) (GaloisField 2 4) (w * (w⁻¹ * z₀)) = 1
          rw [← mul_assoc, mul_inv_cancel₀ hw, one_mul, hz₀]
      exact (isBalanced_of_surjective_addMonoidHom htrW_surj).add_const _
    rw [isUnivariateBent_iff]
    intro b
    have hb := h0_bent b
    have heq : univariateNegaTransform (0 : GaloisField 2 4) h b = univariateWalsh h b := by
      rw [univariateNegaTransform_eq_sum, univariateWalsh_eq_sum]
      exact Finset.sum_congr rfl fun x _ ↦ by simp [sigmaBool_zero_left]
    rwa [heq] at hb
  let f : GaloisField 2 4 → ZMod 2 := fun x ↦ h x + sigmaBool c x
  refine ⟨c, f, hc0, ?_, ?_⟩
  · rw [isUnivariateBent4_iff_isUnivariateBent_add_sigmaBool (by rw [hfin]; decide)]
    have heq : (fun x : GaloisField 2 4 ↦ f x + sigmaBool c x) = h := by
      ext x; dsimp only [f]; rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
    rwa [heq]
  · have hconst :
        (fun x : GaloisField 2 4 ↦
          f x + f (x + 1) + Algebra.trace (ZMod 2) (GaloisField 2 4) (c * 1 * x)) =
        fun _ : GaloisField 2 4 ↦ sigmaBool c 1 := by
      ext x
      dsimp only [f]
      have hhx : h x + h (x + 1) = Algebra.trace (ZMod 2) (GaloisField 2 4) x := by
        rw [hh_deriv 1 x]; simp [hc8_add_c, htr_c]
      have hsig :
          sigmaBool c (x + 1) =
            sigmaBool c x + sigmaBool c 1 +
              Algebra.trace (ZMod 2) (GaloisField 2 4) (c ^ 2 * x) := by
        rw [sigmaBool_add c x 1]; simp [htr_c]
      have htr_sum :
          Algebra.trace (ZMod 2) (GaloisField 2 4) (c ^ 2 * x) +
            Algebra.trace (ZMod 2) (GaloisField 2 4) (c * 1 * x) +
            Algebra.trace (ZMod 2) (GaloisField 2 4) x = 0 := by
        rw [← map_add, ← map_add]
        have hpoly : c ^ 2 * x + c * 1 * x + x = (c ^ 2 + c + 1) * x := by ring
        rw [hpoly, hc_quad, zero_mul, map_zero]
      calc
        (h x + sigmaBool c x) + (h (x + 1) + sigmaBool c (x + 1)) +
            Algebra.trace (ZMod 2) (GaloisField 2 4) (c * 1 * x)
          = (h x + h (x + 1)) + (sigmaBool c x + sigmaBool c (x + 1)) +
              Algebra.trace (ZMod 2) (GaloisField 2 4) (c * 1 * x) := by ring
        _ = sigmaBool c 1 := by
            rw [hhx, hsig]
            have hsig2 : sigmaBool c x + sigmaBool c x = 0 := CharTwo.add_self_eq_zero _
            linear_combination hsig2 + htr_sum
    rw [hconst]
    intro hbal
    have hfib := hbal.natCard_fiber_mul (sigmaBool c 1 + 1)
    let _ : IsEmpty {x : GaloisField 2 4 // sigmaBool c 1 = sigmaBool c 1 + 1} :=
      ⟨fun ⟨_, hx⟩ ↦ (by decide : (1 : ZMod 2) ≠ 0) (by linear_combination -hx)⟩
    rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero, zero_mul,
      Nat.card_eq_fintype_card, hcard] at hfib
    omega


/-! ### 4. Non-Vacuity Witnesses and Modified Planar Contrast -/


/-- Over any finite characteristic-`2` field `E`, the squaring map `x ↦ x ^ 2` is modified
planar. -/
theorem isModifiedPlanar_sq {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E] :
    IsModifiedPlanar (fun x : E ↦ x ^ 2) := by
  have : CharP E 2 := charP_of_injective_algebraMap' (ZMod 2) 2
  rw [isModifiedPlanar_iff]
  intro a ha
  have hfun : (fun x : E ↦ (x + a) ^ 2 + x ^ 2 + a * x) = (fun x : E ↦ a * x + a ^ 2) := by
    ext x
    have h2 : (2 : E) = 0 := CharP.cast_eq_zero E 2
    linear_combination (x ^ 2 + x * a) * h2
  rw [hfun]
  exact (Equiv.addRight (a ^ 2)).bijective.comp ((mul_right_injective₀ ha).bijective_of_finite)

/-- Over any finite characteristic-`2` field `E`, `x ↦ x ^ 2` is univariate vectorial bent₄. -/
theorem isUnivariateVectorialBent4_sq {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E] :
    IsUnivariateVectorialBent4 (K := E) (E := E) (fun x : E ↦ x ^ 2) :=
  (isModifiedPlanar_iff_isUnivariateVectorialBent4 (fun x : E ↦ x ^ 2)).mp isModifiedPlanar_sq

/-- **Non-vacuity for `maioranaMcFarlandBentBent4_isBentBent4` (`\cite[Corollary 19]{nuwi}`, line
327)**: there exist a quadratic subfield `K ⊆ GaloisField 2 6` of `𝔽₂`-dimension `3` and a
Maiorana–McFarland vectorial bent-bent₄ function `F : GaloisField 2 6 → K`. -/
theorem exists_isVectorialBentBent4_galoisField_six_three :
    ∃ (K : IntermediateField (ZMod 2) (GaloisField 2 6)) (F : GaloisField 2 6 → K),
      Module.finrank (ZMod 2) K = 3 ∧ IsVectorialBentBent4 F := by
  classical
  let _ : Fintype (GaloisField 2 6) := Fintype.ofFinite _
  have : CharP (GaloisField 2 6) 2 := charP_of_injective_algebraMap' (ZMod 2) 2
  have hfinE : Module.finrank (ZMod 2) (GaloisField 2 6) = 6 := GaloisField.finrank 2 (by norm_num)
  have hcardE : Fintype.card (GaloisField 2 6) = 64 := by
    rw [card_eq_two_pow_finrank, hfinE]; norm_num
  have hcardE_units : Fintype.card (GaloisField 2 6)ˣ = 63 := by rw [Fintype.card_units, hcardE]
  let K : IntermediateField (ZMod 2) (GaloisField 2 6) :=
    IntermediateField.frobeniusPow (ZMod 2) (GaloisField 2 6) 3
  let _ : Fintype K := Fintype.ofFinite K
  have : CharP K 2 := charP_of_injective_algebraMap' (ZMod 2) 2
  have hfinK : Module.finrank (ZMod 2) K = 3 :=
    IntermediateField.finrank_frobeniusPow_of_dvd (K := ZMod 2) (L := GaloisField 2 6) (d := 3)
      (by rw [hfinE]; norm_num)
  have hcardK : Fintype.card K = 8 := by rw [card_eq_two_pow_finrank, hfinK]; norm_num
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := (GaloisField 2 6)ˣ)
  have hord : orderOf u = 63 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hu, Nat.card_eq_fintype_card, hcardE_units]
  let v : (GaloisField 2 6)ˣ := u ^ 21
  let γ : GaloisField 2 6 := (v : GaloisField 2 6)
  have hv3 : v ^ 3 = 1 := by
    rw [← pow_mul, show 21 * 3 = 63 by rfl, ← hord, pow_orderOf_eq_one]
  have hγ3 : γ ^ 3 = 1 := by simpa [γ, v] using congrArg Units.val hv3
  have hγ_ne1 : γ ≠ 1 := fun h1 ↦ by
    have hdvd := orderOf_dvd_of_pow_eq_one (Units.ext h1 : u ^ 21 = 1)
    rw [hord] at hdvd; omega
  have hγ : γ ^ 2 + γ + 1 = 0 := by
    have h11 : (1 : GaloisField 2 6) + 1 = 0 := CharTwo.add_self_eq_zero 1
    have h2 : (2 : GaloisField 2 6) = 0 := CharP.cast_eq_zero (GaloisField 2 6) 2
    have hprod : (γ + 1) * (γ ^ 2 + γ + 1) = 0 := by
      linear_combination hγ3 + h11 + (γ ^ 2 + γ) * h2
    exact (mul_eq_zero.mp hprod).resolve_left (fun h0 ↦ hγ_ne1 (CharTwo.add_eq_zero.mp h0))
  have hγ_notMem : γ ∉ K := by
    intro hmem
    have hfrob : γ ^ (Nat.card (ZMod 2) ^ 3) = γ := IntermediateField.mem_frobeniusPow.mp hmem
    rw [Nat.card_zmod] at hfrob
    have hγ8 : γ ^ 8 = γ ^ 2 := by
      calc γ ^ 8 = (γ ^ 3) ^ 2 * γ ^ 2 := by ring
        _ = γ ^ 2 := by rw [hγ3]; ring
    have hγ2 : γ ^ 2 = γ := by simpa [hγ8] using hfrob
    have h0 : γ ^ 2 + γ = 0 := by rw [hγ2]; exact CharTwo.add_self_eq_zero γ
    exact one_ne_zero (by linear_combination hγ - h0 : (1 : GaloisField 2 6) = 0)
  let ψ : K × K → GaloisField 2 6 := fun p ↦ algebraMap K (GaloisField 2 6) p.1 +
    algebraMap K (GaloisField 2 6) p.2 * γ
  have hψ_inj : Function.Injective ψ := by
    rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ heq
    have hsum0 :
        (algebraMap K (GaloisField 2 6) x₁ + algebraMap K (GaloisField 2 6) y₁ * γ) +
          (algebraMap K (GaloisField 2 6) x₂ + algebraMap K (GaloisField 2 6) y₂ * γ) = 0 := by
      dsimp only [ψ] at heq
      rw [heq, CharTwo.add_self_eq_zero]
    have hdiff :
        algebraMap K (GaloisField 2 6) (x₁ + x₂) +
          algebraMap K (GaloisField 2 6) (y₁ + y₂) * γ = 0 := by
      simp only [map_add, add_mul] at hsum0 ⊢
      linear_combination hsum0
    have hy0 : y₁ + y₂ = 0 := by
      by_contra hy_ne
      have hyE : algebraMap K (GaloisField 2 6) (y₁ + y₂) ≠ 0 :=
        fun h0 ↦ hy_ne ((map_eq_zero (algebraMap K (GaloisField 2 6))).mp h0)
      have hγ_eq : algebraMap K (GaloisField 2 6) ((x₁ + x₂) * (y₁ + y₂)⁻¹) = γ := by
        rw [map_mul, map_inv₀]
        have hmul : algebraMap K (GaloisField 2 6) (y₁ + y₂) * γ =
            algebraMap K (GaloisField 2 6) (x₁ + x₂) := (CharTwo.add_eq_zero.mp hdiff).symm
        rw [← hmul, mul_comm (algebraMap K (GaloisField 2 6) (y₁ + y₂)), mul_assoc,
          mul_inv_cancel₀ hyE, mul_one]
      exact hγ_notMem (hγ_eq ▸ SetLike.coe_mem ((x₁ + x₂) * (y₁ + y₂)⁻¹))
    have hx0 : x₁ + x₂ = 0 := by
      rw [hy0, map_zero, zero_mul, add_zero, map_eq_zero] at hdiff
      exact hdiff
    exact Prod.ext (CharTwo.add_eq_zero.mp hx0) (CharTwo.add_eq_zero.mp hy0)
  have hψ_bij : Function.Bijective ψ :=
    (Fintype.bijective_iff_injective_and_card ψ).mpr
      ⟨hψ_inj, by rw [Fintype.card_prod, hcardK, hcardE]⟩
  have hbasis : ∀ z : GaloisField 2 6, ∃! p : K × K,
      algebraMap K (GaloisField 2 6) p.1 + algebraMap K (GaloisField 2 6) p.2 * γ = z :=
    fun z ↦
      ⟨(Equiv.ofBijective ψ hψ_bij).symm z,
        (Equiv.ofBijective ψ hψ_bij).apply_symm_apply z,
        fun p hp ↦ (Equiv.ofBijective ψ hψ_bij).injective
          (hp.trans ((Equiv.ofBijective ψ hψ_bij).apply_symm_apply z).symm)⟩
  have hex_a : ∃ a : K, a ≠ 0 ∧ a ≠ 1 := by
    by_contra hall; push Not at hall
    have hle := Finset.card_le_card (fun x _ ↦ by
      by_cases hx0 : x = 0 <;> simp [hx0, hall] : (Finset.univ : Finset K) ⊆ {0, 1})
    have hcard2 : ({0, 1} : Finset K).card ≤ 2 :=
      (Finset.card_insert_le 0 {1}).trans (by simp)
    rw [Finset.card_univ, hcardK] at hle; omega
  obtain ⟨a, ha0, ha1⟩ := hex_a
  let π : K →ₗ[ZMod 2] K :=
    { toFun := fun y ↦ a * y
      map_add' := mul_add a
      map_smul' := fun r y ↦ by simp only [RingHom.id_apply, Algebra.smul_def]; ring }
  have hπ₁ : Function.Bijective π := (mul_right_injective₀ ha0).bijective_of_finite
  have hπ₂ : Function.Bijective (fun y : K ↦ π y + y) := by
    have ha1_add : a + 1 ≠ 0 := fun h0 ↦ ha1 (CharTwo.add_eq_zero.mp h0)
    have heq : (fun y : K ↦ π y + y) = (fun y : K ↦ (a + 1) * y) := by
      funext y; change a * y + y = (a + 1) * y; ring
    rw [heq]
    exact (mul_right_injective₀ ha1_add).bijective_of_finite
  exact ⟨K, _, hfinK, maioranaMcFarlandBentBent4_isBentBent4 γ hγ hbasis π hπ₁ hπ₂ 0⟩

private lemma isMultivariateBent_of_isUnivariateBent
    {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E]
    {n : ℕ} (hm : Module.finrank (ZMod 2) E = n)
    (b : Module.Basis (Fin n) (ZMod 2) E)
    {g : E → ZMod 2} (hg : IsUnivariateBent g) :
    IsMultivariateBent (fun x : Fin n → ZMod 2 ↦ g (b.equivFun.symm x)) := by
  let _ := Fintype.ofFinite E
  let b' := (Algebra.traceForm (ZMod 2) E).dualBasis
    (_root_.traceForm_nondegenerate (ZMod 2) E) b
  rw [isMultivariateBent_iff]
  intro w
  let u : E := ∑ i : Fin n, w i • b' i
  have hwalsh :
      multivariateWalsh (fun x : Fin n → ZMod 2 ↦ g (b.equivFun.symm x)) w =
        univariateWalsh g u := by
    rw [multivariateWalsh_def, univariateWalsh_eq_sum, ← b.equivFun.symm.toEquiv.sum_comp]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [LinearEquiv.coe_toEquiv]
    congr 2
    have htr : Algebra.trace (ZMod 2) E (u * b.equivFun.symm x) = w ⬝ᵥ x := by
      rw [Module.Basis.equivFun_symm_apply]
      dsimp only [u]
      rw [Finset.sum_mul_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_sum]
      have hpair (j : Fin n) :
          Algebra.trace (ZMod 2) E ((w i • b' i) * (x j • b j)) =
            if i = j then w i * x j else 0 := by
        rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, LinearMap.map_smul, LinearMap.map_smul,
          smul_eq_mul, smul_eq_mul, mul_comm (b' i) (b j),
          ← Algebra.traceForm_apply (ZMod 2),
          LinearMap.BilinForm.apply_dualBasis_right (_root_.traceForm_nondegenerate (ZMod 2) E)
            (Algebra.traceForm_isSymm (ZMod 2)) b j i]
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij, Ne.symm hij]
      simp_rw [hpair]; simp
    rw [htr]
  rw [hwalsh, hg u, hm]

/-- **Remark 2.4 (lines 322–325, Nyberg obstruction)**: for any `1 ≤ m` and any field `E` of
dimension `2 * m` over `𝔽₂`, no function `G : E → E` can be univariate vectorial bent. -/
theorem not_isUnivariateVectorialBent_of_finrank_eq_two_mul
    {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E]
    {m : ℕ} (hm : 1 ≤ m) (hfin : Module.finrank (ZMod 2) E = 2 * m)
    (G : E → E) :
    ¬ IsUnivariateVectorialBent G := by
  intro hG
  obtain ⟨b⟩ : Nonempty (Module.Basis (Fin (2 * m)) (ZMod 2) E) :=
    ⟨Module.finBasisOfFinrankEq (ZMod 2) E hfin⟩
  obtain ⟨b'⟩ : Nonempty (Module.Basis (Fin (2 * m)) (ZMod 2) E) :=
    ⟨(Algebra.traceForm (ZMod 2) E).dualBasis
      (_root_.traceForm_nondegenerate (ZMod 2) E) b⟩
  let G_vec : (Fin (2 * m) → ZMod 2) → (Fin (2 * m) → ZMod 2) :=
    fun x i ↦ Algebra.trace (ZMod 2) E (b' i * G (b.equivFun.symm x))
  have hG_vec : IsVectorialBent G_vec := by
    intro a ha
    generalize hc_def : (∑ i : Fin (2 * m), a i • b' i) = c
    have hc : c ≠ 0 := by
      intro hc0; apply ha; ext i
      exact Fintype.linearIndependent_iff.mp b'.linearIndependent a (hc_def.trans hc0) i
    have hcomp : (fun x : Fin (2 * m) → ZMod 2 ↦ a ⬝ᵥ G_vec x) =
        fun x : Fin (2 * m) → ZMod 2 ↦
          Algebra.trace (ZMod 2) E (c * G (b.equivFun.symm x)) := by
      ext x; rw [← hc_def]
      simp only [dotProduct, G_vec, Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Algebra.smul_mul_assoc, LinearMap.map_smul, smul_eq_mul]
    rw [hcomp]
    exact isMultivariateBent_of_isUnivariateBent hfin b
      (g := fun y ↦ Algebra.trace (ZMod 2) E (c * G y))
      (isUnivariateVectorialBent_iff.mp hG c hc)
  have hbound := nyberg_bound_of_isVectorialBent hm hG_vec
  omega

/-- **Remark 2.4 (lines 322–325)**: on `GaloisField 2 2`, `F(x) = x ^ 2` is modified planar and
univariate vectorial bent₄, yet is neither univariate vectorial bent nor a shift `G + S` of any
univariate vectorial bent function `G`. -/
theorem exists_isUnivariateVectorialBent4_not_vectorialBent_modifiedPlanar :
    ∃ F : GaloisField 2 2 → GaloisField 2 2,
      IsModifiedPlanar F ∧
        IsUnivariateVectorialBent4 (K := GaloisField 2 2) (E := GaloisField 2 2) F ∧
        ¬ IsUnivariateVectorialBent F ∧
        ¬ ∃ G S : GaloisField 2 2 → GaloisField 2 2,
          IsUnivariateVectorialBent G ∧ ∀ x, F x = G x + S x := by
  have hfin : Module.finrank (ZMod 2) (GaloisField 2 2) = 2 * 1 :=
    GaloisField.finrank 2 (by norm_num)
  refine ⟨fun x ↦ x ^ 2, isModifiedPlanar_sq, isUnivariateVectorialBent4_sq,
    not_isUnivariateVectorialBent_of_finrank_eq_two_mul le_rfl hfin _, ?_⟩
  rintro ⟨G, _, hG, _⟩
  exact not_isUnivariateVectorialBent_of_finrank_eq_two_mul le_rfl hfin G hG


/-! ### 5. Section 2 Comparison: Vectorial Negabent vs. Vectorial Bent₄ -/


/-- A function `F : E → K` is *univariate vectorial negabent* (Section 2, lines 333–334) if every
nonzero component `x ↦ Tr_{K/𝔽₂}(c * F(x))` is univariate `1`-bent₄ (negabent). -/
def IsUnivariateVectorialNegabent {K E : Type*} [Field K] [Field E] [Finite E]
    [Algebra (ZMod 2) K] [Algebra (ZMod 2) E] (F : E → K) : Prop :=
  ∀ c : K, c ≠ 0 → IsUnivariateBent4 (1 : E) (fun x ↦ Algebra.trace (ZMod 2) K (c * F x))

theorem isUnivariateVectorialNegabent_def {K E : Type*} [Field K] [Field E] [Finite E]
    [Algebra (ZMod 2) K] [Algebra (ZMod 2) E] (F : E → K) :
    IsUnivariateVectorialNegabent F =
      ∀ c : K, c ≠ 0 →
        IsUnivariateBent4 (1 : E) (fun x ↦ Algebra.trace (ZMod 2) K (c * F x)) := by
  rfl

@[simp, grind =]
theorem isUnivariateVectorialNegabent_iff {K E : Type*} [Field K] [Field E] [Finite E]
    [Algebra (ZMod 2) K] [Algebra (ZMod 2) E] {F : E → K} :
    IsUnivariateVectorialNegabent F ↔
      ∀ c : K, c ≠ 0 →
        IsUnivariateBent4 (1 : E) (fun x ↦ Algebra.trace (ZMod 2) K (c * F x)) :=
  Iff.rfl

/-- **Section 2 comparison (lines 347–349)**: `F : E → K` is univariate vectorial negabent if and
only if for every nonzero `c : K`, the graph of `x ↦ Tr_{K/𝔽₂}(c * F(x))` is a relative
difference set in `TwistedGraphGroup E (ZMod 2)` relative to `twistedGraphSubgroup E (ZMod 2)`. -/
theorem isUnivariateVectorialNegabent_iff_forall_twistedGraph_rds
    {K E : Type*} [Field K] [Field E] [Fintype E] [DecidableEq E]
    [Algebra (ZMod 2) K] [Algebra (ZMod 2) E] (F : E → K) :
    IsUnivariateVectorialNegabent F ↔
      ∀ c : K, c ≠ 0 →
        (twistedGraphFinset (fun x ↦ Algebra.trace (ZMod 2) K (c * F x))).IsRelativeDifferenceSet
          (Nat.card E) 2 (Nat.card E) (Nat.card E / 2)
          (twistedGraphSubgroup E (ZMod 2)) := by
  rw [isUnivariateVectorialNegabent_iff]
  refine forall_congr' fun c ↦ imp_congr_right fun _ ↦ ?_
  rw [← isUnivariateVectorialBent4_iff_isUnivariateBent4_one]
  have htfae := (isUnivariateVectorialBent4_tfae (K := ZMod 2) (E := E)
    (fun x ↦ Algebra.trace (ZMod 2) K (c * F x))).out 1 3
  simpa only [Nat.card_zmod] using htfae

/-- **Section 2 comparison (lines 357–360)**: for any nonzero `c : E`, a Boolean function
`f : E → ZMod 2` is univariate `c`-bent₄ if and only if the rescaled graph
`{(x, f(c⁻¹ x)) : x ∈ E}` is a relative difference set in `TwistedGraphGroup E (ZMod 2)` relative
to `twistedGraphSubgroup E (ZMod 2)`. -/
theorem isUnivariateBent4_iff_rescaled_twistedGraph_rds
    {E : Type*} [Field E] [Fintype E] [DecidableEq E] [Algebra (ZMod 2) E]
    {c : E} (hc : c ≠ 0) (f : E → ZMod 2) :
    IsUnivariateBent4 c f ↔
      (twistedGraphFinset (fun x ↦ f (c⁻¹ * x))).IsRelativeDifferenceSet
        (Nat.card E) 2 (Nat.card E) (Nat.card E / 2)
        (twistedGraphSubgroup E (ZMod 2)) := by
  have hscale : IsUnivariateBent4 c f ↔ IsUnivariateBent4 (1 : E) (fun x ↦ f (c⁻¹ * x)) := by
    rw [isUnivariateBent4_iff, isUnivariateBent4_iff]
    have htrans : ∀ b : E,
        univariateNegaTransform (1 : E) (fun x ↦ f (c⁻¹ * x)) b =
          univariateNegaTransform c f (b * c) := fun b ↦ by
      rw [univariateNegaTransform_eq_sum, univariateNegaTransform_eq_sum,
        ← Equiv.sum_comp (Equiv.mulLeft₀ c hc) _]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      simp only [Equiv.mulLeft₀_apply, inv_mul_cancel_left₀ hc, one_mul,
        ← sigmaBool_eq_one_mul c y, mul_assoc]
    refine ⟨fun h b ↦ ?_, fun h b ↦ ?_⟩
    · rw [htrans b]; exact h (b * c)
    · have hb : (b * c⁻¹) * c = b := inv_mul_cancel_right₀ hc b
      rw [← hb, ← htrans (b * c⁻¹)]; exact h (b * c⁻¹)
  rw [hscale, ← isUnivariateVectorialBent4_iff_isUnivariateBent4_one]
  have htfae := (isUnivariateVectorialBent4_tfae (K := ZMod 2) (E := E)
    (fun x ↦ f (c⁻¹ * x))).out 1 3
  simpa only [Nat.card_zmod] using htfae

/-- **Section 2 comparison (lines 357–360)**: `F : E → K` is univariate vectorial bent₄ if and
only if for every nonzero `c : K`, the rescaled component `x ↦ Tr_{K/𝔽₂}(c^2 F(c⁻¹ x))` has its
graph as a relative difference set in `TwistedGraphGroup E (ZMod 2)` relative to
`twistedGraphSubgroup E (ZMod 2)`. -/
theorem isUnivariateVectorialBent4_iff_forall_rescaled_twistedGraph_rds
    {K E : Type*} [Field K] [Field E] [Fintype E] [DecidableEq E]
    [Algebra (ZMod 2) K] [Algebra (ZMod 2) E] [Algebra K E] [IsScalarTower (ZMod 2) K E]
    (F : E → K) :
    IsUnivariateVectorialBent4 F ↔
      ∀ c : K, c ≠ 0 →
        (twistedGraphFinset fun x ↦ Algebra.trace (ZMod 2) K
          (c ^ 2 * F ((algebraMap K E c)⁻¹ * x))).IsRelativeDifferenceSet
          (Nat.card E) 2 (Nat.card E) (Nat.card E / 2)
          (twistedGraphSubgroup E (ZMod 2)) := by
  classical
  let _ : Finite K := Finite.of_injective (algebraMap K E) (algebraMap K E).injective
  let _ : Fintype K := Fintype.ofFinite K
  have h14 : IsUnivariateVectorialBent4 F ↔
      ∀ c : K, c ≠ 0 →
        IsUnivariateBent4 (algebraMap K E c)
          (fun x ↦ Algebra.trace (ZMod 2) K (c ^ 2 * F x)) :=
    (isUnivariateVectorialBent4_tfae F).out 1 4
  rw [h14]
  refine forall_congr' fun c ↦ imp_congr_right fun hc ↦ ?_
  exact isUnivariateBent4_iff_rescaled_twistedGraph_rds
    (fun h0 ↦ hc ((map_eq_zero (algebraMap K E)).mp h0)) _

end Papers.arxiv_2402_05677
