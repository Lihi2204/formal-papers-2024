module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Schenzel, "A note on Deligne's
   formula", arXiv:2406.18185, https://arxiv.org/abs/2406.18185, DOI:
   https://doi.org/10.1016/j.jpaa.2024.107754. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_18185.WeaklySecant

import PaperLib.RingTheory.KoszulComplex.SelfDuality
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.CategoryTheory.Abelian.Exact
import TauCeti.Algebra.Homology.HomologicalComplex.Basic
import TauCeti.RingTheory.KoszulComplex.Regular

/-!
# Counterexample: Weakly Secant Does Not Imply Weakly Pro-Regular

This module formalizes an explicit counterexample showing that weakly secant does not imply weakly
pro-regular ((B)) from Peter Schenzel, *A note on Deligne's formula*
(`arXiv:2406.18185`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2406_18185.exists_isWeaklySecant_not_isWeaklyProRegular`: explicit example
  (built via the trivial square-zero extension `ℚ[X₀, X₁] ⋉ ℚ[X₀⁻¹, X₁⁻¹]`) of a weakly secant
  sequence that is not weakly pro-regular.

## Source correspondence

In `arx-del.tex` (`arXiv:2406.18185`):

* Section 2 (B) (lines 309–312): `exists_isWeaklySecant_not_isWeaklyProRegular`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2406_18185

open CategoryTheory Opposite Limits TauCeti

/-! ### Counterexample: Weakly Secant Does Not Imply Weakly Pro-Regular ((B)) -/

section Counterexample

private abbrev Poly2 : Type := MvPolynomial (Fin 2) ℚ

private structure InvPoly2 : Type where
  val : (ℕ × ℕ) →₀ ℚ

private theorem InvPoly2.ext {u v : InvPoly2} (h : u.val = v.val) : u = v := by
  cases u; cases v; cases h; rfl

private instance instAddCommGroupInvPoly2 : AddCommGroup InvPoly2 where
  zero := ⟨0⟩
  add u v := ⟨u.val + v.val⟩
  neg u := ⟨-u.val⟩
  sub u v := ⟨u.val - v.val⟩
  nsmul n u := ⟨n • u.val⟩
  zsmul z u := ⟨z • u.val⟩
  add_assoc _ _ _ := InvPoly2.ext (add_assoc _ _ _)
  zero_add _ := InvPoly2.ext (zero_add _)
  add_zero _ := InvPoly2.ext (add_zero _)
  nsmul_zero _ := InvPoly2.ext (zero_smul _ _)
  nsmul_succ _ _ := InvPoly2.ext (succ_nsmul _ _)
  zsmul_zero' _ := InvPoly2.ext (zero_smul _ _)
  zsmul_succ' n u := InvPoly2.ext (SubNegMonoid.zsmul_succ' n u.val)
  zsmul_neg' n u := InvPoly2.ext (SubNegMonoid.zsmul_neg' n u.val)
  sub_eq_add_neg _ _ := InvPoly2.ext (sub_eq_add_neg _ _)
  neg_add_cancel _ := InvPoly2.ext (neg_add_cancel _)
  add_comm _ _ := InvPoly2.ext (add_comm _ _)

private instance instModuleRatInvPoly2 : Module ℚ InvPoly2 where
  smul q u := ⟨q • u.val⟩
  one_smul _ := InvPoly2.ext (one_smul _ _)
  mul_smul _ _ _ := InvPoly2.ext (mul_smul _ _ _)
  smul_zero _ := InvPoly2.ext (smul_zero _)
  smul_add _ _ _ := InvPoly2.ext (smul_add _ _ _)
  add_smul _ _ _ := InvPoly2.ext (add_smul _ _ _)
  zero_smul _ := InvPoly2.ext (zero_smul _ _)

private def invPoly2Shift (a b : ℕ) : Module.End ℚ InvPoly2 where
  toFun u :=
    ⟨u.val.sum fun p c ↦ if a ≤ p.1 ∧ b ≤ p.2 then Finsupp.single (p.1 - a, p.2 - b) c else 0⟩
  map_add' u v := InvPoly2.ext <| by
    change (u.val + v.val).sum
        (fun p c ↦ if a ≤ p.1 ∧ b ≤ p.2 then Finsupp.single (p.1 - a, p.2 - b) c else 0) =
      (u.val.sum fun p c ↦ if a ≤ p.1 ∧ b ≤ p.2 then Finsupp.single (p.1 - a, p.2 - b) c else 0) +
      (v.val.sum fun p c ↦ if a ≤ p.1 ∧ b ≤ p.2 then Finsupp.single (p.1 - a, p.2 - b) c else 0)
    exact Finsupp.sum_add_index' (fun _ ↦ by split_ifs <;> simp)
      (fun _ _ _ ↦ by split_ifs <;> simp [Finsupp.single_add])
  map_smul' q u := InvPoly2.ext <| by
    rw [RingHom.id_apply]
    dsimp only
    rw [show (q • u).val = q • u.val from rfl, Finsupp.sum_smul_index',
      show (q • (⟨_⟩ : InvPoly2)).val = q • _ from rfl, Finsupp.smul_sum]
    · refine Finsupp.sum_congr fun p _ ↦ ?_
      split_ifs <;> simp [Finsupp.smul_single]
    · intro p; split_ifs <;> simp

private theorem invPoly2Shift_apply (a b : ℕ) (u : InvPoly2) (i j : ℕ) :
    (invPoly2Shift a b u).val (i, j) = u.val (i + a, j + b) := by
  change (u.val.sum fun p c ↦
      if a ≤ p.1 ∧ b ≤ p.2 then Finsupp.single (p.1 - a, p.2 - b) c else 0) (i, j) = _
  rw [Finsupp.sum_apply, Finsupp.sum]
  by_cases hmem : (i + a, j + b) ∈ u.val.support
  · rw [Finset.sum_eq_single (i + a, j + b)]
    · simp
    · intro p _ hp
      split_ifs with hle
      · rw [Finsupp.single_apply, ite_eq_right_iff.mpr]
        intro heq; exfalso; apply hp
        have h1 : p.1 - a = i := congrArg Prod.fst heq
        have h2 : p.2 - b = j := congrArg Prod.snd heq
        ext <;> omega
      · rfl
    · intro hnot; exact (hnot hmem).elim
  · rw [Finsupp.notMem_support_iff.mp hmem]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    split_ifs with hle
    · rw [Finsupp.single_apply, ite_eq_right_iff.mpr]
      intro heq; exfalso; apply hmem
      have h1 : p.1 - a = i := congrArg Prod.fst heq
      have h2 : p.2 - b = j := congrArg Prod.snd heq
      exact (show p = (i + a, j + b) by ext <;> omega) ▸ hp
    · rfl

private def invPoly2MonoidHom : Multiplicative (Fin 2 →₀ ℕ) →* Module.End ℚ InvPoly2 where
  toFun d := invPoly2Shift (Multiplicative.toAdd d 0) (Multiplicative.toAdd d 1)
  map_one' := LinearMap.ext fun u ↦ InvPoly2.ext <| Finsupp.ext fun ⟨i, j⟩ ↦ by
    simp [invPoly2Shift_apply]
  map_mul' d₁ d₂ := LinearMap.ext fun u ↦ InvPoly2.ext <| Finsupp.ext fun ⟨i, j⟩ ↦ by
    simp [invPoly2Shift_apply, add_assoc]

private def invPoly2Action : Poly2 →ₐ[ℚ] Module.End ℚ InvPoly2 :=
  AddMonoidAlgebra.lift ℚ (Module.End ℚ InvPoly2) (Fin 2 →₀ ℕ) invPoly2MonoidHom

private def poly2UnopRingHom : Poly2ᵐᵒᵖ →+* Poly2 where
  toFun := MulOpposite.unop
  map_one' := rfl
  map_mul' _ _ := mul_comm _ _
  map_zero' := rfl
  map_add' _ _ := rfl

private instance instModulePoly2InvPoly2 : Module Poly2 InvPoly2 :=
  Module.compHom InvPoly2 invPoly2Action.toRingHom

private instance instModulePoly2OpInvPoly2 : Module Poly2ᵐᵒᵖ InvPoly2 :=
  Module.compHom InvPoly2 (invPoly2Action.toRingHom.comp poly2UnopRingHom)

private instance instIsCentralScalarPoly2InvPoly2 : IsCentralScalar Poly2 InvPoly2 where
  op_smul_eq_smul _ _ := rfl

private theorem invPoly2_X0_pow_smul (n : ℕ) (u : InvPoly2) (i j : ℕ) :
    (((MvPolynomial.X 0 : Poly2) ^ n) • u).val (i, j) = u.val (i + n, j) := by
  have hX : (MvPolynomial.X 0 : Poly2) ^ n =
      AddMonoidAlgebra.single (Finsupp.single (0 : Fin 2) n) (1 : ℚ) := by
    simp [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial]
  change (invPoly2Action ((MvPolynomial.X 0 : Poly2) ^ n) u).val (i, j) = _
  rw [hX, invPoly2Action, AddMonoidAlgebra.lift_single, one_smul]
  simpa [invPoly2MonoidHom] using invPoly2Shift_apply n 0 u i j

private theorem invPoly2_X1_pow_smul (n : ℕ) (u : InvPoly2) (i j : ℕ) :
    (((MvPolynomial.X 1 : Poly2) ^ n) • u).val (i, j) = u.val (i, j + n) := by
  have hX : (MvPolynomial.X 1 : Poly2) ^ n =
      AddMonoidAlgebra.single (Finsupp.single (1 : Fin 2) n) (1 : ℚ) := by
    simp [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial]
  change (invPoly2Action ((MvPolynomial.X 1 : Poly2) ^ n) u).val (i, j) = _
  rw [hX, invPoly2Action, AddMonoidAlgebra.lift_single, one_smul]
  simpa [invPoly2MonoidHom] using invPoly2Shift_apply 0 n u i j

private abbrev CounterRing : Type := TrivSqZeroExt Poly2 InvPoly2

private def counterSeq : Fin 2 → CounterRing :=
  ![TrivSqZeroExt.inl (MvPolynomial.X 0), TrivSqZeroExt.inl (MvPolynomial.X 1)]

private theorem poly2_syzygy (n : ℕ) (p₀ p₁ : Poly2)
    (h : p₀ * (MvPolynomial.X 0 : Poly2) ^ n + p₁ * (MvPolynomial.X 1 : Poly2) ^ n = 0) :
    ∃ q : Poly2, p₀ = q * (MvPolynomial.X 1 : Poly2) ^ n ∧
      p₁ = -q * (MvPolynomial.X 0 : Poly2) ^ n := by
  have hX0 (f : Poly2) (d : Fin 2 →₀ ℕ) :
      (f * (MvPolynomial.X 0 : Poly2) ^ n).coeff (d + Finsupp.single 0 n) = f.coeff d := by
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_mul_monomial, mul_one]
  have hX1 (f : Poly2) (d : Fin 2 →₀ ℕ) :
      (f * (MvPolynomial.X 1 : Poly2) ^ n).coeff (d + Finsupp.single 1 n) = f.coeff d := by
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_mul_monomial, mul_one]
  have hX1_lt (f : Poly2) (d : Fin 2 →₀ ℕ) (hd : d 1 < n) :
      (f * (MvPolynomial.X 1 : Poly2) ^ n).coeff d = 0 := by
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_mul]
    refine Finset.sum_eq_zero fun ab hab ↦ ?_
    rw [Finset.mem_antidiagonal] at hab
    rw [MvPolynomial.coeff_monomial]
    split_ifs with h1
    · exfalso
      have h1' : ab.2 1 = n := by rw [← h1]; simp
      have hsum : ab.1 1 + ab.2 1 = d 1 := by
        simpa using congrArg (fun g : Fin 2 →₀ ℕ ↦ g 1) hab
      omega
    · simp
  have hp0_zero : ∀ d : Fin 2 →₀ ℕ, d 1 < n → p₀.coeff d = 0 := fun d hd ↦ by
    have hc := congrArg (fun f : Poly2 ↦ f.coeff (d + Finsupp.single 0 n)) h
    rw [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_zero, Finsupp.add_apply,
      Finsupp.zero_apply, hX0, hX1_lt p₁ (d + Finsupp.single 0 n) (by simpa using hd),
      add_zero] at hc
    exact hc
  let q : Poly2 := ∑ d ∈ p₀.support,
    if n ≤ d 1 then MvPolynomial.monomial (d - Finsupp.single 1 n) (p₀.coeff d) else 0
  have hq_mul : q * (MvPolynomial.X 1 : Poly2) ^ n = p₀ := by
    ext d
    by_cases hd : n ≤ d 1
    · have hd_eq : (d - Finsupp.single 1 n) + Finsupp.single 1 n = d := by
        ext i; fin_cases i <;> simp [Nat.sub_add_cancel hd]
      conv_lhs => rw [← hd_eq, hX1]
      change (∑ e ∈ p₀.support,
        if n ≤ e 1 then MvPolynomial.monomial (e - Finsupp.single 1 n) (p₀.coeff e) else 0).coeff
          (d - Finsupp.single 1 n) = p₀.coeff d
      rw [MvPolynomial.coeff_sum]
      by_cases hmem : d ∈ p₀.support
      · rw [Finset.sum_eq_single d]
        · simp [hd]
        · intro e _ hed
          split_ifs with he
          · rw [MvPolynomial.coeff_monomial, ite_eq_right_iff.mpr]
            intro heq; exfalso; apply hed
            have h' := congrArg (· + Finsupp.single 1 n) heq
            have he_eq : (e - Finsupp.single 1 n) + Finsupp.single 1 n = e := by
              ext i; fin_cases i <;> simp [Nat.sub_add_cancel he]
            rwa [he_eq, hd_eq] at h'
          · simp
        · intro hnot; exact (hnot hmem).elim
      · rw [MvPolynomial.notMem_support_iff.mp hmem]
        refine Finset.sum_eq_zero fun e he ↦ ?_
        split_ifs with he1
        · rw [MvPolynomial.coeff_monomial, ite_eq_right_iff.mpr]
          intro heq; exfalso; apply hmem
          have h' := congrArg (· + Finsupp.single 1 n) heq
          have he_eq : (e - Finsupp.single 1 n) + Finsupp.single 1 n = e := by
            ext i; fin_cases i <;> simp [Nat.sub_add_cancel he1]
          rw [he_eq, hd_eq] at h'
          exact h' ▸ he
        · simp
    · rw [hX1_lt q d (Nat.lt_of_not_ge hd), hp0_zero d (Nat.lt_of_not_ge hd)]
  refine ⟨q, hq_mul.symm, ?_⟩
  have h1 : (p₁ + q * (MvPolynomial.X 0 : Poly2) ^ n) * (MvPolynomial.X 1 : Poly2) ^ n = 0 := by
    calc
      (p₁ + q * (MvPolynomial.X 0 : Poly2) ^ n) * (MvPolynomial.X 1 : Poly2) ^ n
          = (q * (MvPolynomial.X 1 : Poly2) ^ n) * (MvPolynomial.X 0 : Poly2) ^ n +
              p₁ * (MvPolynomial.X 1 : Poly2) ^ n := by ring
      _ = 0 := by rw [hq_mul, h]
  have h2 : p₁ + q * (MvPolynomial.X 0 : Poly2) ^ n = 0 :=
    (mul_eq_zero.mp h1).resolve_right (pow_ne_zero n (MvPolynomial.X_ne_zero 1))
  rw [neg_mul]
  exact eq_neg_of_add_eq_zero_left h2

private theorem invPoly2_syzygy (n : ℕ) (u₀ u₁ : InvPoly2)
    (h : ((MvPolynomial.X 0 : Poly2) ^ n) • u₀ + ((MvPolynomial.X 1 : Poly2) ^ n) • u₁ = 0) :
    ∃ w : InvPoly2, u₀ = ((MvPolynomial.X 1 : Poly2) ^ n) • w ∧
      u₁ = -(((MvPolynomial.X 0 : Poly2) ^ n) • w) := by
  have hpt : ∀ i j : ℕ, u₀.val (i + n, j) + u₁.val (i, j + n) = 0 := fun i j ↦ by
    have h0 := congrArg (fun v : InvPoly2 ↦ v.val (i, j)) h
    change (((MvPolynomial.X 0 : Poly2) ^ n) • u₀).val (i, j) +
      (((MvPolynomial.X 1 : Poly2) ^ n) • u₁).val (i, j) = 0 at h0
    rwa [invPoly2_X0_pow_smul, invPoly2_X1_pow_smul] at h0
  let f₁ : ℕ × ℕ → ℕ × ℕ := fun p ↦ (p.1, p.2 + n)
  let f₀ : ℕ × ℕ → ℕ × ℕ := fun p ↦ (p.1 + n, p.2)
  have hf₁ : Function.Injective f₁ := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ heq ↦ by
    have h1 : a₁ = a₂ := congrArg Prod.fst heq
    have h2 : b₁ + n = b₂ + n := congrArg Prod.snd heq
    ext <;> omega
  have hf₀ : Function.Injective f₀ := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ heq ↦ by
    have h1 : a₁ + n = a₂ + n := congrArg Prod.fst heq
    have h2 : b₁ = b₂ := congrArg Prod.snd heq
    ext <;> omega
  let w : InvPoly2 :=
    ⟨u₀.val.mapDomain f₁ - (u₁.val.filter fun p ↦ p.2 < n).mapDomain f₀⟩
  refine ⟨w, InvPoly2.ext <| Finsupp.ext fun ⟨i, j⟩ ↦ ?_,
    InvPoly2.ext <| Finsupp.ext fun ⟨i, j⟩ ↦ ?_⟩
  · rw [invPoly2_X1_pow_smul]
    change u₀.val (i, j) =
      (u₀.val.mapDomain f₁) (i, j + n) - ((u₁.val.filter fun p ↦ p.2 < n).mapDomain f₀) (i, j + n)
    have h1 : (u₀.val.mapDomain f₁) (i, j + n) = u₀.val (i, j) :=
      Finsupp.mapDomain_apply_of_injective hf₁ u₀.val (i, j)
    have h2 : ((u₁.val.filter fun p ↦ p.2 < n).mapDomain f₀) (i, j + n) = 0 := by
      by_cases hi : n ≤ i
      · have hpair : (i, j + n) = f₀ (i - n, j + n) := by ext <;> simp [f₀, Nat.sub_add_cancel hi]
        rw [hpair, Finsupp.mapDomain_apply_of_injective hf₀, Finsupp.filter_apply_neg]
        omega
      · refine Finsupp.mapDomain_of_notMem_range _ _ ?_
        rintro ⟨⟨a, b⟩, hab⟩
        have : a + n = i := congrArg Prod.fst hab
        omega
    rw [h1, h2, sub_zero]
  · change u₁.val (i, j) = -(((MvPolynomial.X 0 : Poly2) ^ n) • w).val (i, j)
    rw [invPoly2_X0_pow_smul]
    change u₁.val (i, j) =
      -((u₀.val.mapDomain f₁) (i + n, j) -
        ((u₁.val.filter fun p ↦ p.2 < n).mapDomain f₀) (i + n, j))
    by_cases hj : n ≤ j
    · have hpair : (i + n, j) = f₁ (i + n, j - n) := by ext <;> simp [f₁, Nat.sub_add_cancel hj]
      have h1 : (u₀.val.mapDomain f₁) (i + n, j) = u₀.val (i + n, j - n) := by
        rw [hpair, Finsupp.mapDomain_apply_of_injective hf₁]
      have h2 : ((u₁.val.filter fun p ↦ p.2 < n).mapDomain f₀) (i + n, j) = 0 := by
        rw [show (i + n, j) = f₀ (i, j) from rfl, Finsupp.mapDomain_apply_of_injective hf₀,
          Finsupp.filter_apply_neg]
        omega
      rw [h1, h2, sub_zero]
      have hsum := hpt i (j - n)
      rw [Nat.sub_add_cancel hj] at hsum
      exact eq_neg_of_add_eq_zero_right hsum
    · have h1 : (u₀.val.mapDomain f₁) (i + n, j) = 0 := by
        refine Finsupp.mapDomain_of_notMem_range _ _ ?_
        rintro ⟨⟨a, b⟩, hab⟩
        have : b + n = j := congrArg Prod.snd hab
        omega
      have h2 : ((u₁.val.filter fun p ↦ p.2 < n).mapDomain f₀) (i + n, j) = u₁.val (i, j) := by
        rw [show (i + n, j) = f₀ (i, j) from rfl, Finsupp.mapDomain_apply_of_injective hf₀,
          Finsupp.filter_apply_pos]
        exact Nat.lt_of_not_ge hj
      rw [h1, h2]
      ring

private theorem counterSeq_isWeaklySecant : IsWeaklySecant counterSeq := by
  rw [isWeaklySecant_iff, ModuleTower.isProZero_iff_exists_transitionOfLE_eq_zero]
  intro n
  refine ⟨n, le_rfl, ?_⟩
  have hex : (koszulComplex
      (Fintype.linearCombination CounterRing (powSeq counterSeq (n + 1)))).ExactAt 1 := by
    rw [koszulComplex.exactAt_succ_iff (k := 0)]
    refine LinearMap.exact_of_comp_of_mem_range (koszulDifferential_comp_koszulDifferential _ 0)
      fun z hz ↦ ?_
    let φ := Fintype.linearCombination CounterRing (powSeq counterSeq (n + 1))
    let v : Fin 2 → CounterRing := exteriorPower.oneEquiv CounterRing (Fin 2 → CounterRing) z
    have hφv : φ v = 0 := by
      have := zeroEquiv_koszulDifferential_zero φ z
      rw [hz, map_zero] at this
      exact this.symm
    have hrel : v 0 * TrivSqZeroExt.inl ((MvPolynomial.X 0 : Poly2) ^ (n + 1)) +
        v 1 * TrivSqZeroExt.inl ((MvPolynomial.X 1 : Poly2) ^ (n + 1)) = 0 := by
      simpa [φ, Fintype.linearCombination_apply, Fin.sum_univ_two, powSeq_apply, counterSeq,
        TrivSqZeroExt.inl_pow] using hφv
    have hfst : TrivSqZeroExt.fst (v 0) * (MvPolynomial.X 0 : Poly2) ^ (n + 1) +
        TrivSqZeroExt.fst (v 1) * (MvPolynomial.X 1 : Poly2) ^ (n + 1) = 0 := by
      simpa using congrArg TrivSqZeroExt.fst hrel
    have hsnd : ((MvPolynomial.X 0 : Poly2) ^ (n + 1)) • TrivSqZeroExt.snd (v 0) +
        ((MvPolynomial.X 1 : Poly2) ^ (n + 1)) • TrivSqZeroExt.snd (v 1) = 0 := by
      simpa [TrivSqZeroExt.snd_mul, ← MulOpposite.op_pow, op_smul_eq_smul] using
        congrArg TrivSqZeroExt.snd hrel
    obtain ⟨q, hq0, hq1⟩ := poly2_syzygy (n + 1) _ _ hfst
    obtain ⟨w, hw0, hw1⟩ := invPoly2_syzygy (n + 1) _ _ hsnd
    let c : CounterRing := TrivSqZeroExt.inl q + TrivSqZeroExt.inr w
    refine ⟨(-c) • exteriorPower.ιMulti CounterRing 2 (Pi.basisFun CounterRing (Fin 2)), ?_⟩
    apply (exteriorPower.oneEquiv CounterRing (Fin 2 → CounterRing)).injective
    rw [map_smul, map_smul]
    change (-c) • exteriorPower.oneEquiv CounterRing (Fin 2 → CounterRing)
      (koszulDifferential φ 1
        (exteriorPower.ιMulti CounterRing 2 (Pi.basisFun CounterRing (Fin 2)))) = v
    rw [oneEquiv_koszulDifferential_one]
    refine funext fun i ↦ ?_
    fin_cases i
    · apply TrivSqZeroExt.ext
      · simp [φ, c, hq0, powSeq_apply, counterSeq, TrivSqZeroExt.inl_pow]
      · simp [-MulOpposite.op_pow, φ, c, hw0, powSeq_apply, counterSeq, TrivSqZeroExt.inl_pow,
          op_smul_eq_smul]
    · apply TrivSqZeroExt.ext
      · simp [φ, c, hq1, powSeq_apply, counterSeq, TrivSqZeroExt.inl_pow]
      · simp [-MulOpposite.op_pow, φ, c, hw1, powSeq_apply, counterSeq, TrivSqZeroExt.inl_pow,
          op_smul_eq_smul]
  have hzero : IsZero
      ((koszulComplex (Fintype.linearCombination CounterRing (powSeq counterSeq (n + 1)))).homology
        1) :=
    (HomologicalComplex.exactAt_iff_isZero_homology _ 1).mp hex
  have : Subsingleton ((koszulRingHomologyTower counterSeq 1).obj (op n)) :=
    ModuleCat.isZero_iff_subsingleton.mp hzero
  exact Subsingleton.elim _ _

private theorem counterSeq_not_isWeaklyProRegular : ¬ IsWeaklyProRegular counterSeq := by
  intro hreg
  have h2 : (koszulRingHomologyTower counterSeq 2).IsProZero :=
    (isWeaklyProRegular_iff_ring counterSeq).mp hreg 2 (by decide)
  rw [ModuleTower.isProZero_iff_exists_transitionOfLE_eq_zero] at h2
  obtain ⟨m, _, hm⟩ := h2 0
  rw [koszulRingHomologyTower_transitionOfLE] at hm
  let Kₘ := koszulComplex (Fintype.linearCombination CounterRing (powSeq counterSeq (m + 1)))
  let K₁ := koszulComplex (Fintype.linearCombination CounterRing (powSeq counterSeq 1))
  let b := Pi.basisFun CounterRing (Fin 2)
  let ω : ⋀[CounterRing]^2 (Fin 2 → CounterRing) := exteriorPower.ιMulti CounterRing 2 b
  let eₘ : CounterRing := TrivSqZeroExt.inr ⟨Finsupp.single (m, m) (1 : ℚ)⟩
  have hcyc : koszulDifferential
      (Fintype.linearCombination CounterRing (powSeq counterSeq (m + 1))) 1 (eₘ • ω) = 0 := by
    apply (exteriorPower.oneEquiv CounterRing (Fin 2 → CounterRing)).injective
    rw [map_zero, map_smul, map_smul, oneEquiv_koszulDifferential_one]
    refine funext fun i ↦ ?_
    fin_cases i
    · apply TrivSqZeroExt.ext
      · simp [eₘ, b]
      · simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, b, Pi.basisFun_apply,
          Fintype.linearCombination_apply, Fin.sum_univ_two, powSeq_apply, counterSeq,
          Matrix.cons_val_zero, Matrix.cons_val_one, TrivSqZeroExt.inl_pow, Pi.single_apply,
          Fin.isValue, Fin.zero_eta, ↓reduceIte, one_ne_zero, zero_ne_one, mul_zero, mul_one,
          zero_mul, one_mul, zero_add, zero_sub, mul_neg, TrivSqZeroExt.snd_neg,
          TrivSqZeroExt.snd_mul, eₘ, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr,
          TrivSqZeroExt.fst_inl, zero_smul, Pi.zero_apply, TrivSqZeroExt.snd_zero,
          op_smul_eq_smul]
        apply InvPoly2.ext; ext ⟨p, q⟩
        change -(((MvPolynomial.X 1 : Poly2) ^ (m + 1)) •
          (⟨Finsupp.single (m, m) (1 : ℚ)⟩ : InvPoly2)).val (p, q) = 0
        rw [invPoly2_X1_pow_smul, Finsupp.single_apply, ite_eq_right_iff.mpr]
        · simp
        · intro heq; exfalso; have := congrArg Prod.snd heq; dsimp at this; omega
    · apply TrivSqZeroExt.ext
      · simp [eₘ, b]
      · simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, b, Pi.basisFun_apply,
          Fintype.linearCombination_apply, Fin.sum_univ_two, powSeq_apply, counterSeq,
          Matrix.cons_val_zero, Matrix.cons_val_one, TrivSqZeroExt.inl_pow, Pi.single_apply,
          Fin.isValue, Fin.mk_one, ↓reduceIte, one_ne_zero, zero_ne_one, mul_zero, mul_one,
          zero_mul, one_mul, add_zero, zero_add, sub_zero, TrivSqZeroExt.snd_mul, eₘ,
          TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr, TrivSqZeroExt.fst_inl, zero_smul,
          Pi.zero_apply, TrivSqZeroExt.snd_zero, op_smul_eq_smul]
        apply InvPoly2.ext; ext ⟨p, q⟩
        change (((MvPolynomial.X 0 : Poly2) ^ (m + 1)) •
          (⟨Finsupp.single (m, m) (1 : ℚ)⟩ : InvPoly2)).val (p, q) = 0
        rw [invPoly2_X0_pow_smul, Finsupp.single_apply, ite_eq_right_iff.mpr]
        intro heq; exfalso; have := congrArg Prod.fst heq; dsimp at this; omega
  have hex_m : (ShortComplex.mk (Kₘ.iCycles 2) (Kₘ.d 2 1)
      (HomologicalComplex.iCycles_d Kₘ 2 1)).Exact :=
    ShortComplex.exact_of_f_is_kernel _ (Kₘ.cyclesIsKernel 2 1 (by simp))
  obtain ⟨c, hc⟩ := (ShortComplex.moduleCat_exact_iff _).mp hex_m (eₘ • ω) hcyc
  let htrans := koszulRingTransition counterSeq (Nat.add_le_add_right (Nat.zero_le m) 1)
  have hmap0 : K₁.homologyπ 2 (HomologicalComplex.cyclesMap htrans 2 c) = 0 := by
    have hnat := congrArg (fun φ' : Kₘ.cycles 2 ⟶ K₁.homology 2 ↦ φ'.hom c)
      (HomologicalComplex.homologyπ_naturality htrans 2)
    have hz : (HomologicalComplex.homologyMap htrans 2).hom (Kₘ.homologyπ 2 c) = 0 := by
      change (HomologicalComplex.homologyMap
        (koszulRingTransition counterSeq (Nat.add_le_add_right (Nat.zero_le m) 1)) 2).hom
          (Kₘ.homologyπ 2 c) = 0
      rw [hm]; rfl
    exact hnat.symm.trans hz
  have : Subsingleton (K₁.X 3) := TauCeti.subsingleton_exteriorPower_of_lt b (by decide)
  have hd32 : K₁.d 3 2 = 0 := by
    apply ModuleCat.hom_ext; ext u; rw [Subsingleton.elim u 0, map_zero]; rfl
  let hiso := K₁.isoHomologyπ 3 2 (by simp) hd32
  have hcyc0 : HomologicalComplex.cyclesMap htrans 2 c = 0 := by
    have hinv := congrArg hiso.inv.hom hmap0
    have h1 : K₁.homologyπ 2 ≫ hiso.inv = 𝟙 (K₁.cycles 2) := hiso.hom_inv_id
    have hcomp : hiso.inv.hom (K₁.homologyπ 2 (HomologicalComplex.cyclesMap htrans 2 c)) =
        HomologicalComplex.cyclesMap htrans 2 c :=
      congrArg (fun φ' : K₁.cycles 2 ⟶ K₁.cycles 2 ↦ φ'.hom _) h1
    rw [map_zero] at hinv
    exact hcomp.symm.trans hinv
  have hX0 : (htrans.f 2).hom (eₘ • ω) = 0 := by
    have hi := congrArg (fun φ' : Kₘ.cycles 2 ⟶ K₁.X 2 ↦ φ'.hom c)
      (HomologicalComplex.cyclesMap_i htrans 2)
    change K₁.iCycles 2 (HomologicalComplex.cyclesMap htrans 2 c) =
      (htrans.f 2).hom (Kₘ.iCycles 2 c) at hi
    have hc' : Kₘ.iCycles 2 c = eₘ • ω := hc
    rw [hc'] at hi
    rw [← hi, hcyc0, map_zero]
  have htrans_val : (htrans.f 2).hom (eₘ • ω) =
      (TrivSqZeroExt.inr ⟨Finsupp.single (0, 0) (1 : ℚ)⟩ : CounterRing) • ω := by
    rw [show htrans = koszulRingTransition counterSeq (Nat.add_le_add_right (Nat.zero_le m) 1)
      from rfl, koszulRingTransition_def, koszulComplex.map_f]
    change exteriorPower.map 2
        (powTransitionLinearMap counterSeq (Nat.add_le_add_right (Nat.zero_le m) 1)) (eₘ • ω) = _
    rw [map_smul, exteriorPower.map_apply_ιMulti]
    have hcomp : powTransitionLinearMap counterSeq (Nat.add_le_add_right (Nat.zero_le m) 1) ∘ b =
        fun j : Fin 2 ↦ (counterSeq j ^ m) • b j := by
      funext j i
      simp only [Function.comp_apply, powTransitionLinearMap_apply, Pi.smul_apply, smul_eq_mul, b,
        Pi.basisFun_apply, Pi.single_apply, Nat.add_sub_add_right, Nat.sub_zero]
      split_ifs with hji
      · subst hji; ring
      · ring
    rw [hcomp, AlternatingMap.map_smul_univ, smul_smul]
    congr 1
    rw [Fin.prod_univ_two]
    apply TrivSqZeroExt.ext
    · simp [eₘ, counterSeq, TrivSqZeroExt.inl_pow]
    · simp only [counterSeq, Matrix.cons_val_zero, Matrix.cons_val_one, TrivSqZeroExt.inl_pow, eₘ,
        TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr,
        TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, zero_smul, zero_add, op_smul_eq_smul]
      apply InvPoly2.ext; ext ⟨p, q⟩
      rw [mul_smul, invPoly2_X0_pow_smul, invPoly2_X1_pow_smul, Finsupp.single_apply,
        Finsupp.single_apply]
      congr 1
      exact propext (by
        simp only [Prod.mk.injEq]
        constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> omega)
  rw [htrans_val] at hX0
  have hω : b.exteriorPowerTopEquiv ω = 1 := by
    rw [show ω = exteriorPower.ιMulti CounterRing 2 b from rfl,
      b.exteriorPowerTopEquiv_apply_ιMulti, b.det_self]
  have hX0' : (TrivSqZeroExt.inr ⟨Finsupp.single (0, 0) (1 : ℚ)⟩ : CounterRing) • ω = 0 := hX0
  have hdet := congrArg b.exteriorPowerTopEquiv hX0'
  rw [map_smul, smul_eq_mul, hω, mul_one, map_zero] at hdet
  have h10 := congrArg (fun r : CounterRing ↦ (TrivSqZeroExt.snd r).val (0, 0)) hdet
  change (Finsupp.single (0, 0) (1 : ℚ)) (0, 0) = (0 : (ℕ × ℕ) →₀ ℚ) (0, 0) at h10
  simp at h10

/-- **Converse failure ((B))**: there exists a commutative ring `R` and a finite
sequence `x : Fin k → R` that is weakly secant but not weakly pro-regular. -/
theorem exists_isWeaklySecant_not_isWeaklyProRegular :
    ∃ (R : Type) (_ : CommRing R) (k : ℕ) (x : Fin k → R),
      IsWeaklySecant x ∧ ¬ IsWeaklyProRegular x :=
  ⟨CounterRing, inferInstance, 2, counterSeq, counterSeq_isWeaklySecant,
    counterSeq_not_isWeaklyProRegular⟩

end Counterexample

end Papers.arxiv_2406_18185
