module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddhartha Jain, Jiawei Li, Robert Robere,
   Zhiyang Xun, "On Pigeonhole Principles and Ramsey in TFNP", arXiv:2401.12604,
   https://arxiv.org/abs/2401.12604. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import CslibFrontier.Foundations.LinearAlgebra.Matrix.Farkas
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
public import Papers.arxiv_2401_12604.SheraliAdamsEquiv
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sherali–Adams Convex Duality and Theorem `thm:HKT24`

This module formalizes Theorem `thm:HKT24` (`main.tex:1426`, Hubáček–Khaniki–Thapen 2024) via
algebraic Farkas' lemma (`CslibFrontier.Foundations.LinearAlgebra.Matrix.Farkas`) and elementary
multilinear integer rounding.

## Main results

* `exists_epsNonwitnessing_of_no_realSA`: exact real Sherali–Adams duality.
* `zSA_of_realSA`: elementary multilinear rounding from real SA proofs to `ℤ`-SA proofs.
* `exists_epsNonwitnessing_of_no_zSA`: **Theorem `thm:HKT24`** (`main.tex:1426`).
* `exists_epsNonwitnessing_of_not_mem_PPADSdt`: asymptotic corollary for `R ∉ PPADS^{dt}`.
-/

public section

namespace Papers.arxiv_2401_12604

open Cslib Cslib.BitString Matrix

/-! ### Theorem `thm:HKT24`: Algebraic Farkas Duality and `ℤ`-SA Rounding -/

/-- Exact real Sherali–Adams duality (via `CslibFrontier.Foundations.LinearAlgebra.Matrix.Farkas`):
for any `ε > 0`, if there is no degree-`d` real Sherali–Adams proof for `R` of `ℓ₁`-weight `< 1/ε`,
then there exists a degree-`d`, `ε`-nonwitnessing pseudoexpectation for `R`. -/
theorem exists_epsNonwitnessing_of_no_realSA {ι O : Type*} [Fintype ι] [DecidableEq ι]
    (R : QueryRel ι O) (d : ℕ) {ε : ℝ} (hε : 0 < ε)
    (hno : ∀ W < 1 / ε, IsEmpty (RealSAProof R d W)) :
    ∃ E : PseudoExpectation ι d, E.IsEpsNonwitnessing R ε := by
  classical
  let Mon := { S : Finset ι // S.card ≤ d }
  let Conj := { C : Conjunction ι // C.deg ≤ d }
  let Wit := { C : Conj // C.1.Witnesses R }
  let s0 : Mon := ⟨∅, Nat.zero_le d⟩
  -- Matrix `A : Matrix Mon (Conj ⊕ Wit) ℝ`:
  -- column `inl D` is `repr D.toPoly`, column `inr C` is `ε • e_∅ - repr C.toPoly`.
  let A : Matrix Mon (Conj ⊕ Wit) ℝ := fun S col =>
    match col with
    | .inl D => (monomialBasis d).repr ⟨D.1.toPoly, lowDegree_mono D.2 D.1.toPoly_mem_lowDegree⟩ S
    | .inr C => (if S = s0 then ε else 0) -
        (monomialBasis d).repr ⟨C.1.1.toPoly, lowDegree_mono C.1.2 C.1.1.toPoly_mem_lowDegree⟩ S
  let b : Mon → ℝ := fun S => if S = s0 then -1 else 0
  -- Claim: `¬ ∃ x ≥ 0, A *ᵥ x = b`!
  have hinfeas : ¬ ∃ x : Conj ⊕ Wit → ℝ, 0 ≤ x ∧ A *ᵥ x = b := by
    rintro ⟨x, hx, hAx⟩
    let μ : Conj → ℝ := fun D => x (.inl D)
    let lam : Wit → ℝ := fun C => x (.inr C)
    have hμ_nn : ∀ D, 0 ≤ μ D := fun D => hx (.inl D)
    have hlam_nn : ∀ C, 0 ≤ lam C := fun C => hx (.inr C)
    let S_lam : ℝ := ∑ C : Wit, lam C
    have hS_nn : 0 ≤ S_lam := Finset.sum_nonneg fun C _ => hlam_nn C
    let α : ℝ := 1 + ε * S_lam
    have hα_pos : 0 < α := by nlinarith
    -- Check the polynomial identity from `A *ᵥ x = b`!
    have hpoly : ∀ z : ι → Bool,
        α + ∑ D : Conj, μ D * D.1.toPoly z = ∑ C : Wit, lam C * C.1.1.toPoly z := by
      intro z
      have hlin : (⟨1, one_mem_lowDegree d⟩ : lowDegree ℝ ι d) +
          (ε * S_lam) • ⟨1, one_mem_lowDegree d⟩ +
          ∑ D : Conj, μ D • ⟨D.1.toPoly, lowDegree_mono D.2 D.1.toPoly_mem_lowDegree⟩ =
          ∑ C : Wit, lam C • ⟨C.1.1.toPoly, lowDegree_mono C.1.2 C.1.1.toPoly_mem_lowDegree⟩ := by
        apply (monomialBasis d).repr.injective
        ext S
        have hS := congrFun hAx S
        simp only [mulVec, dotProduct, Fintype.sum_sum_type, A, b] at hS
        have h1_repr : (monomialBasis d).repr ⟨1, one_mem_lowDegree d⟩ S =
            if S = s0 then (1 : ℝ) else 0 := by
          have h1 : (⟨1, one_mem_lowDegree d⟩ : lowDegree ℝ ι d) = monomialBasis d s0 := by
            ext w; simp [monomialBasis_apply, monomial_empty, s0]
          rw [h1, Module.Basis.repr_self, Finsupp.single_apply]
          by_cases h : S = s0 <;> simp [h, eq_comm]
        simp only [map_add, map_sum, map_smul, Finsupp.add_apply, finsupp_sum_apply,
          Finsupp.smul_apply, smul_eq_mul, h1_repr]
        let rC (C : Wit) : ℝ := (monomialBasis d).repr
          ⟨C.1.1.toPoly, lowDegree_mono C.1.2 C.1.1.toPoly_mem_lowDegree⟩ S
        let rD (D : Conj) : ℝ := (monomialBasis d).repr
          ⟨D.1.toPoly, lowDegree_mono D.2 D.1.toPoly_mem_lowDegree⟩ S
        have hS' : (∑ D : Conj, rD D * μ D) +
            (∑ C : Wit, ((if S = s0 then ε else 0) - rC C) * lam C) =
            if S = s0 then (-1 : ℝ) else 0 := hS
        have hsub : ∑ C : Wit, ((if S = s0 then ε else 0) - rC C) * lam C =
            (if S = s0 then ε * S_lam else 0) - ∑ C : Wit, lam C * rC C := by
          have hterm : ∀ C : Wit, ((if S = s0 then ε else 0) - rC C) * lam C =
              (if S = s0 then ε else 0) * lam C - lam C * rC C := fun C => by ring
          rw [Finset.sum_congr rfl fun C _ => hterm C, Finset.sum_sub_distrib]
          congr 1
          by_cases h : S = s0
          · simp [h, S_lam, Finset.mul_sum]
          · simp [h]
        have hμ_comm : ∑ D : Conj, rD D * μ D = ∑ D : Conj, μ D * rD D :=
          Finset.sum_congr rfl fun _ _ => mul_comm _ _
        rw [hμ_comm, hsub] at hS'
        change (if S = s0 then (1 : ℝ) else 0) + (ε * S_lam) * (if S = s0 then (1 : ℝ) else 0) +
            ∑ D : Conj, μ D * rD D = ∑ C : Wit, lam C * rC C
        by_cases h : S = s0 <;> simp only [h, ↓reduceIte] at hS' ⊢ <;> linarith
      have hz := congrFun (congrArg Subtype.val hlin) z
      simp only [Submodule.coe_add, Submodule.coe_sum, SetLike.val_smul, Pi.add_apply,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply] at hz
      linarith
    -- Normalize by `α = 1 + ε * S_lam > 0` to get `RealSAProof R d (S_lam / α)` with `S_lam / α < 1
    -- / ε`!
    have hW_lt : S_lam / α < 1 / ε := by
      rw [div_lt_div_iff₀ hα_pos hε]
      dsimp only [α]
      nlinarith
    let witExt : Conj → ℝ := fun C =>
      if h : C.1.Witnesses R then lam ⟨C, h⟩ / α else 0
    have hsum_witExt : ∑ C : Conj, witExt C = S_lam / α := by
      have h1 : ∑ C : Conj, witExt C = ∑ C : Wit, lam C / α := by
        let Swit : Finset Conj := Finset.univ.filter fun C => C.1.Witnesses R
        rw [← Finset.sum_subset (Finset.subset_univ Swit)]
        · refine Finset.sum_bij (fun C hC => ⟨C, (Finset.mem_filter.mp hC).2⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => congrArg Subtype.val h)
            (fun C _ => ⟨C.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, C.2⟩, Subtype.ext rfl⟩)
            (fun C hC => by simp [witExt, (Finset.mem_filter.mp hC).2])
        · intro C _ hnot
          have hnw : ¬ C.1.Witnesses R :=
            fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          simp [witExt, hnw]
      rw [h1, ← Finset.sum_div]
    have hP : RealSAProof R d (S_lam / α) :=
      { junta := fun D => μ D / α
        wit := witExt
        junta_nonneg := fun D => div_nonneg (hμ_nn D) hα_pos.le
        wit_nonneg := fun C => by
          dsimp only [witExt]; split_ifs
          · exact div_nonneg (hlam_nn _) hα_pos.le
          · exact le_rfl
        wit_support := fun C hne => by
          dsimp only [witExt] at hne; split_ifs at hne with hw
          · exact hw
          · exact False.elim (hne rfl)
        weight_le := hsum_witExt.le
        identity := fun z => by
          have hz := hpoly z
          have hsum_w : ∑ C : Conj, witExt C * C.1.toPoly z =
              (∑ C : Wit, lam C * C.1.1.toPoly z) / α := by
            let Swit : Finset Conj := Finset.univ.filter fun C => C.1.Witnesses R
            rw [← Finset.sum_subset (Finset.subset_univ Swit), Finset.sum_div]
            · refine Finset.sum_bij (fun C hC => ⟨C, (Finset.mem_filter.mp hC).2⟩)
                (fun _ _ => Finset.mem_univ _)
                (fun _ _ _ _ h => congrArg Subtype.val h)
                (fun C _ => ⟨C.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, C.2⟩, Subtype.ext rfl⟩)
                (fun C hC => by simp [witExt, (Finset.mem_filter.mp hC).2, div_mul_eq_mul_div])
            · intro C _ hnot
              have hnw : ¬ C.1.Witnesses R :=
                fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
              simp [witExt, hnw]
          have hsum_j : ∑ D : Conj, (μ D / α) * D.1.toPoly z =
              (∑ D : Conj, μ D * D.1.toPoly z) / α := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun D _ => div_mul_eq_mul_div _ _ _
          rw [hsum_w, hsum_j]
          have hdiv : (α + ∑ D : Conj, μ D * D.1.toPoly z) / α =
              1 + (∑ D : Conj, μ D * D.1.toPoly z) / α := by
            rw [add_div, div_self hα_pos.ne']
          rw [← hdiv, hz] }
    exact (hno (S_lam / α) hW_lt).elim hP
  -- Apply algebraic Farkas' lemma!
  obtain ⟨y, hyA, hyb⟩ := (Matrix.not_exists_nonneg_mulVec_eq_iff A b).mp hinfeas
  have hy0_pos : 0 < y s0 := by
    have hdot : y ⬝ᵥ b = - y s0 := by
      unfold dotProduct
      rw [Finset.sum_eq_single s0]
      · simp [b]
      · intro S _ hS; simp [b, hS]
      · intro h; exact False.elim (h (Finset.mem_univ s0))
    linarith
  -- Construct `E : PseudoExpectation ι d` by rescaling `y` by `1 / y s0`!
  let Lmap : lowDegree ℝ ι d →ₗ[ℝ] ℝ := (monomialBasis d).constr ℝ (fun S => y S / y s0)
  have hLmap_eval : ∀ (v : lowDegree ℝ ι d),
      Lmap v = (∑ S : Mon, y S * (monomialBasis d).repr v S) / y s0 := by
    intro v
    have hv := ((monomialBasis d).sum_repr v).symm
    conv_lhs => rw [hv]
    rw [map_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [map_smul, Module.Basis.constr_basis, smul_eq_mul]
    ring
  refine ⟨⟨Lmap, ?_, ?_⟩, ?_⟩
  · have h1 : (⟨1, one_mem_lowDegree d⟩ : lowDegree ℝ ι d) = monomialBasis d s0 := by
      ext w; simp [monomialBasis_apply, monomial_empty, s0]
    rw [h1, Module.Basis.constr_basis, div_self hy0_pos.ne']
  · intro C hC
    rw [hLmap_eval]
    apply div_nonneg _ hy0_pos.le
    have hcol := hyA (.inl ⟨C, hC⟩)
    simpa [vecMul, dotProduct, A] using hcol
  · intro C hC hWit
    rw [PseudoExpectation.evalConj_eq]
    rw [hLmap_eval]
    have hcol := hyA (.inr ⟨⟨C, hC⟩, hWit⟩)
    simp only [Pi.zero_apply, vecMul, dotProduct, A, mul_sub, Finset.sum_sub_distrib] at hcol
    have hfirst : ∑ S : Mon, y S * (if S = s0 then ε else 0) = y s0 * ε := by
      rw [Finset.sum_eq_single s0]
      · simp
      · intro S _ hS; simp [hS]
      · intro h; exact False.elim (h (Finset.mem_univ s0))
    rw [hfirst] at hcol
    rw [div_le_iff₀ hy0_pos]
    linarith

/-- Elementary multilinear rounding: any degree-`d` real Sherali–Adams proof of `ℓ₁`-weight `≤ W`
rounds to a degree-`d` `ℤ`-Sherali–Adams proof of max-coefficient
`≤ (2 * card_conj * 2 ^ d + 1) * (⌈W⌉₊ + 2)`. -/
theorem zSA_of_realSA {ι O : Type*} [Fintype ι] [DecidableEq ι]
    {R : QueryRel ι O} {d : ℕ} {W : ℝ} (P : RealSAProof R d W) :
    Nonempty (ZSheraliAdamsProof R d
      ((2 * Fintype.card { C : Conjunction ι // C.deg ≤ d } * 2 ^ d + 1) * (Nat.ceil W + 2))) := by
  classical
  let Conj := { C : Conjunction ι // C.deg ≤ d }
  let Mon := { S : Finset ι // S.card ≤ d }
  let M : ℕ := 2 * Fintype.card Conj * 2 ^ d + 1
  -- Bound every `P.junta D ≤ W` by evaluating `P.identity` at a satisfying assignment of `D`!
  have hjunta_le_W : ∀ D : Conj, P.junta D ≤ W := by
    intro D
    let xD : ι → Bool := fun i => decide (i ∈ D.1.pos)
    have hsatD : D.1.Satisfies xD := by
      refine ⟨fun i hi => by simp [xD, hi], fun j hj => ?_⟩
      have hnp : j ∉ D.1.pos := Finset.disjoint_right.mp D.1.disj hj
      simp [xD, hnp]
    have hD1 : D.1.toPoly xD = 1 := by rw [Conjunction.toPoly_eq_ite]; simp [hsatD]
    have hid := P.identity xD
    have hlhs : P.junta D ≤ ∑ D' : Conj, P.junta D' * D'.1.toPoly xD := by
      have hterm : P.junta D = P.junta D * D.1.toPoly xD := by rw [hD1, mul_one]
      rw [hterm]
      exact Finset.single_le_sum (f := fun D' : Conj => P.junta D' * D'.1.toPoly xD)
        (fun D' _ => mul_nonneg (P.junta_nonneg D') (by
          rw [Conjunction.toPoly_eq_ite]; split_ifs <;> norm_num)) (Finset.mem_univ D)
    have hrhs : ∑ C : Conj, P.wit C * C.1.toPoly xD ≤ ∑ C : Conj, P.wit C := by
      refine Finset.sum_le_sum fun C _ => ?_
      rw [Conjunction.toPoly_eq_ite]; split_ifs
      · linarith
      · have := P.wit_nonneg C; linarith
    linarith [P.weight_le]
  have hwit_le_W : ∀ C : Conj, P.wit C ≤ W := fun C =>
    (Finset.single_le_sum (fun C' _ => P.wit_nonneg C') (Finset.mem_univ C)).trans P.weight_le
  -- Round `M * wit` UP to `lamHat` and `M * junta` DOWN to `muHat`!
  let lamHat (C : Conj) : ℕ := Nat.ceil ((M : ℝ) * P.wit C)
  let muHat (D : Conj) : ℕ := Nat.floor ((M : ℝ) * P.junta D)
  have hlam_supp : ∀ C, lamHat C ≠ 0 → C.1.Witnesses R := by
    intro C hne
    apply P.wit_support C
    intro h0; apply hne; simp [lamHat, h0]
  have hlam_le : ∀ C, lamHat C ≤ M * (Nat.ceil W + 1) := by
    intro C
    have h1 : (M : ℝ) * P.wit C ≤ ((M * Nat.ceil W : ℕ) : ℝ) := by
      rw [Nat.cast_mul]
      exact mul_le_mul_of_nonneg_left ((hwit_le_W C).trans (Nat.le_ceil W)) (Nat.cast_nonneg M)
    have h2 : lamHat C ≤ M * Nat.ceil W := Nat.ceil_le.mpr h1
    have : M * Nat.ceil W ≤ M * (Nat.ceil W + 1) := Nat.mul_le_mul_left M (Nat.le_succ _)
    omega
  have hmu_le : ∀ D, muHat D ≤ M * Nat.ceil W := by
    intro D
    have h1 : (M : ℝ) * P.junta D ≤ ((M * Nat.ceil W : ℕ) : ℝ) := by
      rw [Nat.cast_mul]
      exact mul_le_mul_of_nonneg_left ((hjunta_le_W D).trans (Nat.le_ceil W)) (Nat.cast_nonneg M)
    exact Nat.floor_le_of_le h1
  -- Residual polynomial `Rvec ∈ lowDegree ℝ ι d`:
  -- `Rvec = ∑ C, (lamHat C - M * wit C) C + ∑ D, (M * junta D - muHat D) D`
  --       `= ∑ C, lamHat C * C - ∑ D, muHat D * D - M * 1`!
  let Rvec : lowDegree ℝ ι d :=
    (∑ C : Conj, (lamHat C : ℝ) • ⟨C.1.toPoly, lowDegree_mono C.2 C.1.toPoly_mem_lowDegree⟩) -
    (∑ D : Conj, (muHat D : ℝ) • ⟨D.1.toPoly, lowDegree_mono D.2 D.1.toPoly_mem_lowDegree⟩) -
    (M : ℝ) • ⟨1, one_mem_lowDegree d⟩
  -- Every monomial coefficient `c S = repr Rvec S` is an INTEGER!
  let cInt (S : Mon) : ℤ :=
    (∑ C : Conj, (lamHat C : ℤ) *
      (if C.1.pos ⊆ S.1 ∧ S.1 ⊆ C.1.vars then (-1 : ℤ) ^ (S.1 \ C.1.pos).card else 0)) -
    (∑ D : Conj, (muHat D : ℤ) *
      (if D.1.pos ⊆ S.1 ∧ S.1 ⊆ D.1.vars then (-1 : ℤ) ^ (S.1 \ D.1.pos).card else 0)) -
    (if S.1 = ∅ then (M : ℤ) else 0)
  have hcInt_eq : ∀ S : Mon, (monomialBasis d).repr Rvec S = (cInt S : ℝ) := by
    intro S
    have h1_repr : (monomialBasis d).repr ⟨1, one_mem_lowDegree d⟩ S =
        if S.1 = ∅ then (1 : ℝ) else 0 := by
      have h1 : (⟨1, one_mem_lowDegree d⟩ : lowDegree ℝ ι d) =
          monomialBasis d ⟨∅, Nat.zero_le d⟩ := by
        ext w; simp [monomialBasis_apply, monomial_empty]
      rw [h1, Module.Basis.repr_self, Finsupp.single_apply]
      by_cases h : S.1 = ∅
      · have : (⟨∅, Nat.zero_le d⟩ : Mon) = S := Subtype.ext h.symm
        simp [h, this]
      · have : (⟨∅, Nat.zero_le d⟩ : Mon) ≠ S := fun heq => h (congrArg Subtype.val heq).symm
        simp [h, this]
    simp only [Rvec, map_sub, map_sum, map_smul, Finsupp.sub_apply, finsupp_sum_apply,
      Finsupp.smul_apply, smul_eq_mul, h1_repr, cInt]
    push_cast
    congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun C _ => ?_
        rw [lowDegreeBasis_repr_conjunction C.1 C.2 S]
      · refine Finset.sum_congr rfl fun D _ => ?_
        rw [lowDegreeBasis_repr_conjunction D.1 D.2 S]
    · split_ifs <;> simp
  -- Bound `∑ S, |cInt S| ≤ 2 * |Conj| * 2 ^ d = M - 1`!
  have hRvec_alt : Rvec =
      (∑ C : Conj, ((lamHat C : ℝ) - (M : ℝ) * P.wit C) •
        ⟨C.1.toPoly, lowDegree_mono C.2 C.1.toPoly_mem_lowDegree⟩) +
      (∑ D : Conj, ((M : ℝ) * P.junta D - (muHat D : ℝ)) •
        ⟨D.1.toPoly, lowDegree_mono D.2 D.1.toPoly_mem_lowDegree⟩) := by
    ext x
    simp only [Rvec, Submodule.coe_sub, Submodule.coe_add, Submodule.coe_sum, SetLike.val_smul,
      Pi.sub_apply, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply]
    have hid := P.identity x
    have hmul : (M : ℝ) + ∑ D : Conj, ((M : ℝ) * P.junta D) * D.1.toPoly x =
        ∑ C : Conj, ((M : ℝ) * P.wit C) * C.1.toPoly x := by
      have h1 := congrArg ((M : ℝ) * ·) hid
      simp only [mul_add, Finset.mul_sum, ← mul_assoc] at h1
      linarith
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    linarith
  have hl1_conj : ∀ C : Conj,
      ∑ S : Mon, |(monomialBasis d).repr
        ⟨C.1.toPoly, lowDegree_mono C.2 C.1.toPoly_mem_lowDegree⟩ S| ≤ (2 ^ d : ℝ) := by
    intro C
    have hterm : ∀ S : Mon,
        |(monomialBasis d).repr
          ⟨C.1.toPoly, lowDegree_mono C.2 C.1.toPoly_mem_lowDegree⟩ S| =
        if C.1.pos ⊆ S.1 ∧ S.1 ⊆ C.1.vars then (1 : ℝ) else 0 := by
      intro S
      rw [lowDegreeBasis_repr_conjunction C.1 C.2 S]
      split_ifs
      · simp
      · simp
    simp_rw [hterm]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : (Finset.univ.filter fun S : Mon => C.1.pos ⊆ S.1 ∧ S.1 ⊆ C.1.vars).card ≤
        2 ^ d := by
      have hinj : Function.Injective (fun S : { S : Mon // C.1.pos ⊆ S.1 ∧ S.1 ⊆ C.1.vars } =>
          (⟨S.1.1 \ C.1.pos, by
            intro i hi
            obtain ⟨hiS, hip⟩ := Finset.mem_sdiff.mp hi
            rcases Finset.mem_union.mp (S.2.2 hiS) with h | h
            · exact False.elim (hip h)
            · exact h⟩ : { A : Finset ι // A ⊆ C.1.neg })) := by
        intro S₁ S₂ heq
        have hdiff : S₁.1.1 \ C.1.pos = S₂.1.1 \ C.1.pos := congrArg Subtype.val heq
        apply Subtype.ext; apply Subtype.ext
        rw [← Finset.union_sdiff_of_subset S₁.2.1, ← Finset.union_sdiff_of_subset S₂.2.1, hdiff]
      have h1 := Fintype.card_le_of_injective _ hinj
      rw [Fintype.card_subtype] at h1
      have h2 : Fintype.card { A : Finset ι // A ⊆ C.1.neg } = 2 ^ C.1.neg.card := by
        have heq : Fintype.card { A : Finset ι // A ⊆ C.1.neg } = C.1.neg.powerset.card := by
          rw [← Fintype.card_coe]
          exact Fintype.card_congr
            { toFun := fun ⟨A, hA⟩ => ⟨A, Finset.mem_powerset.mpr hA⟩
              invFun := fun ⟨A, hA⟩ => ⟨A, Finset.mem_powerset.mp hA⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
        rw [heq, Finset.card_powerset]
      have hdeg : C.1.neg.card ≤ d := by have := C.2; rw [Conjunction.deg_eq_add] at this; omega
      exact h1.trans (h2.le.trans (Nat.pow_le_pow_right (by omega) hdeg))
    exact_mod_cast hcard
  have hsum_abs_le : (∑ S : Mon, |(cInt S : ℝ)|) ≤ ((2 * Fintype.card Conj * 2 ^ d : ℕ) : ℝ) := by
    have hbound_S : ∀ S : Mon, |(cInt S : ℝ)| ≤
        (∑ C : Conj, |(monomialBasis d).repr
          ⟨C.1.toPoly, lowDegree_mono C.2 C.1.toPoly_mem_lowDegree⟩ S|) +
        (∑ D : Conj, |(monomialBasis d).repr
          ⟨D.1.toPoly, lowDegree_mono D.2 D.1.toPoly_mem_lowDegree⟩ S|) := by
      intro S
      rw [← hcInt_eq S, hRvec_alt]
      simp only [map_add, map_sum, map_smul, Finsupp.add_apply, finsupp_sum_apply,
        Finsupp.smul_apply, smul_eq_mul]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun C _ => ?_)
        rw [abs_mul]
        have hfrac0 : 0 ≤ (lamHat C : ℝ) - (M : ℝ) * P.wit C :=
          sub_nonneg.mpr (Nat.le_ceil _)
        have hfrac1 : (lamHat C : ℝ) - (M : ℝ) * P.wit C ≤ 1 := by
          have := Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg M) (P.wit_nonneg C))
          linarith
        rw [abs_of_nonneg hfrac0]
        exact mul_le_of_le_one_left (abs_nonneg _) hfrac1
      · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun D _ => ?_)
        rw [abs_mul]
        have hfrac0 : 0 ≤ (M : ℝ) * P.junta D - (muHat D : ℝ) :=
          sub_nonneg.mpr (Nat.floor_le (mul_nonneg (Nat.cast_nonneg M) (P.junta_nonneg D)))
        have hfrac1 : (M : ℝ) * P.junta D - (muHat D : ℝ) ≤ 1 := by
          have := Nat.lt_floor_add_one ((M : ℝ) * P.junta D)
          linarith
        rw [abs_of_nonneg hfrac0]
        exact mul_le_of_le_one_left (abs_nonneg _) hfrac1
    calc ∑ S : Mon, |(cInt S : ℝ)|
        ≤ ∑ S : Mon,
            ((∑ C : Conj, |(monomialBasis d).repr
              ⟨C.1.toPoly, lowDegree_mono C.2 C.1.toPoly_mem_lowDegree⟩ S|) +
            (∑ D : Conj, |(monomialBasis d).repr
              ⟨D.1.toPoly, lowDegree_mono D.2 D.1.toPoly_mem_lowDegree⟩ S|)) :=
          Finset.sum_le_sum fun S _ => hbound_S S
      _ = (∑ C : Conj, ∑ S : Mon, |(monomialBasis d).repr
            ⟨C.1.toPoly, lowDegree_mono C.2 C.1.toPoly_mem_lowDegree⟩ S|) +
          (∑ D : Conj, ∑ S : Mon, |(monomialBasis d).repr
            ⟨D.1.toPoly, lowDegree_mono D.2 D.1.toPoly_mem_lowDegree⟩ S|) := by
          rw [Finset.sum_add_distrib, Finset.sum_comm, Finset.sum_comm]
      _ ≤ (∑ _C : Conj, (2 ^ d : ℝ)) + (∑ _D : Conj, (2 ^ d : ℝ)) :=
          add_le_add (Finset.sum_le_sum fun C _ => hl1_conj C)
            (Finset.sum_le_sum fun D _ => hl1_conj D)
      _ = ((2 * Fintype.card Conj * 2 ^ d : ℕ) : ℝ) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_mul,
            Nat.cast_ofNat, Nat.cast_pow]; ring
  -- Define `B := ∑ S, (- cInt S).toNat` (sum of magnitudes of negative coefficients)!
  let negCoeff (S : Mon) : ℕ := (- cInt S).toNat
  let posCoeff (S : Mon) : ℕ := (cInt S).toNat
  have hsplit_c : ∀ S : Mon, (cInt S : ℝ) = (posCoeff S : ℝ) - (negCoeff S : ℝ) := by
    intro S
    dsimp only [posCoeff, negCoeff]
    rcases le_total 0 (cInt S) with h | h
    · have h1 : ((cInt S).toNat : ℤ) = cInt S := Int.toNat_of_nonneg h
      have h2 : (-cInt S).toNat = 0 := Int.toNat_eq_zero.mpr (by omega)
      rw [h2, Nat.cast_zero, sub_zero]
      exact_mod_cast h1.symm
    · have h1 : (cInt S).toNat = 0 := Int.toNat_eq_zero.mpr h
      have h2 : ((-cInt S).toNat : ℤ) = -cInt S := Int.toNat_of_nonneg (by omega)
      rw [h1, Nat.cast_zero, zero_sub]
      have h2r : ((-cInt S).toNat : ℝ) = -(cInt S : ℝ) := by exact_mod_cast h2
      linarith
  have hB_le : ∑ S : Mon, negCoeff S ≤ M - 1 := by
    have hle : (∑ S : Mon, (negCoeff S : ℝ)) ≤ ∑ S : Mon, |(cInt S : ℝ)| := by
      refine Finset.sum_le_sum fun S _ => ?_
      dsimp only [negCoeff]
      rcases le_total 0 (cInt S) with h | h
      · have h2 : (-cInt S).toNat = 0 := Int.toNat_eq_zero.mpr (by omega)
        rw [h2, Nat.cast_zero]; exact abs_nonneg _
      · have h2 : ((-cInt S).toNat : ℤ) = -cInt S := Int.toNat_of_nonneg (by omega)
        have h2r : ((-cInt S).toNat : ℝ) = -(cInt S : ℝ) := by exact_mod_cast h2
        rw [h2r, abs_of_nonpos (by exact_mod_cast h)]
    have hr : ((∑ S : Mon, negCoeff S : ℕ) : ℝ) ≤ ((2 * Fintype.card Conj * 2 ^ d : ℕ) : ℝ) := by
      rw [Nat.cast_sum]; exact hle.trans hsum_abs_le
    have hnat : ∑ S : Mon, negCoeff S ≤ 2 * Fintype.card Conj * 2 ^ d := by exact_mod_cast hr
    dsimp only [M]; omega
  -- Construct the final integer `juntaFin : Conj → ℕ`!
  -- Add:
  -- 1. `muHat D`
  -- 2. `(M - 1 - ∑ S, negCoeff S)` on `Conjunction.one`
  -- 3. `posCoeff ⟨D.pos, _⟩` when `D.neg = ∅` (representing `posCoeff S * monomial S`)
  -- 4. `negCoeff ⟨D.vars, _⟩` when `D.neg ≠ ∅` (since `D` appears in `1 - monomial D.vars` for `S =
  -- D.vars`!)
  let B : ℕ := ∑ S : Mon, negCoeff S
  let extra (D : Conj) : ℕ :=
    (if D.1 = Conjunction.one then M - 1 - B else 0) +
    (if D.1.neg = ∅ then posCoeff ⟨D.1.pos, by
      have := D.2; rw [Conjunction.deg_eq_add] at this; omega⟩ else 0) +
    (if D.1.neg ≠ ∅ then negCoeff ⟨D.1.vars, by rw [D.1.card_vars]; exact D.2⟩ else 0)
  let juntaFin (D : Conj) : ℕ := muHat D + extra D
  have hextra_le : ∀ D : Conj, extra D ≤ 2 * M := by
    intro D
    have hpos_le : ∀ S : Mon, posCoeff S ≤ M - 1 := by
      intro S
      have hle : (posCoeff S : ℝ) ≤ |(cInt S : ℝ)| := by
        dsimp only [posCoeff]
        rcases le_total 0 (cInt S) with h | h
        · have h1 : ((cInt S).toNat : ℤ) = cInt S := Int.toNat_of_nonneg h
          have h1r : ((cInt S).toNat : ℝ) = (cInt S : ℝ) := by exact_mod_cast h1
          rw [h1r, abs_of_nonneg (by exact_mod_cast h)]
        · have h1 : (cInt S).toNat = 0 := Int.toNat_eq_zero.mpr h
          rw [h1, Nat.cast_zero]; exact abs_nonneg _
      have h2 : |(cInt S : ℝ)| ≤ ∑ T : Mon, |(cInt T : ℝ)| :=
        Finset.single_le_sum (f := fun T : Mon => |(cInt T : ℝ)|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ S)
      have h3 : (posCoeff S : ℝ) ≤ ((2 * Fintype.card Conj * 2 ^ d : ℕ) : ℝ) :=
        hle.trans (h2.trans hsum_abs_le)
      have h4 : posCoeff S ≤ 2 * Fintype.card Conj * 2 ^ d := by exact_mod_cast h3
      dsimp only [M]; omega
    have hneg_le : ∀ S : Mon, negCoeff S ≤ B := fun S =>
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ S)
    dsimp only [extra]
    by_cases hneg : D.1.neg = ∅
    · by_cases hone : D.1 = Conjunction.one
      · simp only [hone, Conjunction.pos_one, Conjunction.neg_one, ↓reduceIte, ne_eq,
          not_true_eq_false, add_zero]
        have hp := hpos_le ⟨∅, Nat.zero_le d⟩
        omega
      · simp only [hone, hneg, ↓reduceIte, ne_eq, not_true_eq_false, zero_add, add_zero]
        have hp := hpos_le ⟨D.1.pos, by have := D.2; rw [Conjunction.deg_eq_add] at this; omega⟩
        omega
    · have hne1 : D.1 ≠ Conjunction.one := fun h => hneg (by rw [h, Conjunction.neg_one])
      simp only [hne1, hneg, ↓reduceIte, zero_add, ne_eq, not_false_eq_true]
      have hn := hneg_le ⟨D.1.vars, by rw [D.1.card_vars]; exact D.2⟩
      omega
  refine ⟨⟨juntaFin, lamHat, hlam_supp, ?_, ?_, ?_⟩⟩
  · intro D
    have h1 := hmu_le D
    have h2 := hextra_le D
    have h3 : M * Nat.ceil W + 2 * M = M * (Nat.ceil W + 2) := by ring
    dsimp only [juntaFin]; rw [← h3]; exact Nat.add_le_add h1 h2
  · intro C
    exact (hlam_le C).trans (Nat.mul_le_mul_left M (by omega))
  · -- Verify the polynomial identity `1 + ∑ D, juntaFin D * D(x) = ∑ C, lamHat C * C(x)`!
    intro x
    have hR_eval : Rvec.1 x = ∑ S : Mon, (cInt S : ℝ) * monomial ℝ S.1 x := by
      have hv := ((monomialBasis d).sum_repr Rvec).symm
      conv_lhs => rw [hv]
      simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, hcInt_eq, monomialBasis_apply]
      rfl
    have hR_def : Rvec.1 x =
        (∑ C : Conj, (lamHat C : ℝ) * C.1.toPoly x) -
        (∑ D : Conj, (muHat D : ℝ) * D.1.toPoly x) - (M : ℝ) := by
      simp [Rvec]
    -- Evaluate `∑ D, extra D * D.toPoly x`!
    have hextra_eval : ∑ D : Conj, (extra D : ℝ) * D.1.toPoly x =
        ((M - 1 - B : ℕ) : ℝ) +
        (∑ S : Mon, (posCoeff S : ℝ) * monomial ℝ S.1 x) +
        (∑ S : Mon, (negCoeff S : ℝ) * (1 - monomial ℝ S.1 x)) := by
      simp only [extra, Nat.cast_add, add_mul, Finset.sum_add_distrib]
      congr 1
      · congr 1
        · let D1 : Conj := ⟨Conjunction.one, by simp [Conjunction.deg_one]⟩
          rw [Finset.sum_eq_single D1]
          · simp [D1, Conjunction.toPoly_one]
          · intro D _ hD
            have : D.1 ≠ Conjunction.one := fun h => hD (Subtype.ext h)
            simp [this]
          · intro h; exact False.elim (h (Finset.mem_univ D1))
        · -- `∑_{D.neg = ∅} posCoeff ⟨D.pos, _⟩ * D.toPoly x = ∑ S, posCoeff S * monomial S x`
          let Spos : Finset Conj := Finset.univ.filter fun D => D.1.neg = ∅
          rw [← Finset.sum_subset (Finset.subset_univ Spos)]
          · refine Finset.sum_bij (fun D hD => ⟨D.1.pos, by
                have := D.2; rw [Conjunction.deg_eq_add] at this; omega⟩)
              (fun _ _ => Finset.mem_univ _)
              (fun D₁ h₁ D₂ h₂ heq => by
                have hp : D₁.1.pos = D₂.1.pos := congrArg Subtype.val heq
                have hn1 : D₁.1.neg = ∅ := (Finset.mem_filter.mp h₁).2
                have hn2 : D₂.1.neg = ∅ := (Finset.mem_filter.mp h₂).2
                exact Subtype.ext (Conjunction.ext hp (hn1.trans hn2.symm)))
              (fun S _ => ⟨⟨⟨S.1, ∅, Finset.disjoint_empty_right S.1⟩,
                by simpa [Conjunction.deg_eq_add] using S.2⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, Subtype.ext rfl⟩)
              (fun D hD => by
                have hn : D.1.neg = ∅ := (Finset.mem_filter.mp hD).2
                simp only [hn, ↓reduceIte, Conjunction.toPoly_apply, Finset.prod_empty, mul_one,
                  monomial])
          · intro D _ hnot
            have hne : D.1.neg ≠ ∅ := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            simp [hne]
      · -- `∑_{D.neg ≠ ∅} negCoeff ⟨D.vars, _⟩ * D.toPoly x = ∑ S, negCoeff S * (1 - monomial S x)`
        have hsub : ∀ S : Mon, (1 : ℝ) - monomial ℝ S.1 x =
            ∑ P ∈ S.1.powerset.erase S.1,
              (⟨P, S.1 \ P, Finset.disjoint_sdiff⟩ : Conjunction ι).toPoly x := by
          intro S
          have h1 := congrFun (one_eq_monomial_add_sum_conj S.1) x
          simp only [Pi.one_apply, Pi.add_apply, Finset.sum_apply] at h1
          linarith
        simp_rw [hsub, Finset.mul_sum]
        -- Group `D` with `D.neg ≠ ∅` by `S = D.vars`!
        let Sneg : Finset Conj := Finset.univ.filter fun D => D.1.neg ≠ ∅
        rw [← Finset.sum_subset (Finset.subset_univ Sneg)]
        · -- Bijection between `Sneg` and `Σ S : Mon, {P // P ∈ S.1.powerset.erase S.1}`!
          have hsig := Finset.sum_sigma' (Finset.univ : Finset Mon)
            (fun S => S.1.powerset.erase S.1)
            (fun S P => (negCoeff S : ℝ) *
              (⟨P, S.1 \ P, Finset.disjoint_sdiff⟩ : Conjunction ι).toPoly x)
          rw [hsig]
          refine Finset.sum_bij
            (fun D hD => ⟨⟨D.1.vars, by rw [D.1.card_vars]; exact D.2⟩, D.1.pos⟩)
            (fun D hD => by
              have hne : D.1.neg ≠ ∅ := (Finset.mem_filter.mp hD).2
              refine Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_erase.mpr ⟨?_, ?_⟩⟩
              · intro heq
                dsimp only at heq
                obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hne
                have hjv : j ∈ D.1.vars := Finset.mem_union_right _ hj
                rw [← heq] at hjv
                exact Finset.disjoint_left.mp D.1.disj hjv hj
              · exact Finset.mem_powerset.mpr Finset.subset_union_left)
            (fun D₁ h₁ D₂ h₂ heq => by
              have hvars : D₁.1.vars = D₂.1.vars := by
                have := congrArg Sigma.fst heq; exact congrArg Subtype.val this
              have hpos : D₁.1.pos = D₂.1.pos := congrArg Sigma.snd heq
              have hneg : D₁.1.neg = D₂.1.neg := by
                calc D₁.1.neg = D₁.1.vars \ D₁.1.pos :=
                      (Finset.union_sdiff_cancel_left D₁.1.disj).symm
                  _ = D₂.1.vars \ D₂.1.pos := by rw [hvars, hpos]
                  _ = D₂.1.neg := Finset.union_sdiff_cancel_left D₂.1.disj
              exact Subtype.ext (Conjunction.ext hpos hneg))
            (fun ⟨S, P⟩ hSP => by
              obtain ⟨_, hP⟩ := Finset.mem_sigma.mp hSP
              obtain ⟨hPne, hPpow⟩ := Finset.mem_erase.mp hP
              have hPS : P ⊆ S.1 := Finset.mem_powerset.mp hPpow
              let D0 : Conjunction ι := ⟨P, S.1 \ P, Finset.disjoint_sdiff⟩
              have hD0_vars : D0.vars = S.1 := Finset.union_sdiff_of_subset hPS
              have hD0_deg : D0.deg ≤ d := by rw [← D0.card_vars, hD0_vars]; exact S.2
              have hD0_neg : D0.neg ≠ ∅ := fun h => by
                apply hPne
                calc P = P ∪ (S.1 \ P) := by rw [show S.1 \ P = ∅ from h, Finset.union_empty]
                  _ = S.1 := Finset.union_sdiff_of_subset hPS
              refine ⟨⟨D0, hD0_deg⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hD0_neg⟩, ?_⟩
              exact Sigma.ext (Subtype.ext hD0_vars) (heq_of_eq rfl))
            (fun D hD => by
              have hne : D.1.neg ≠ ∅ := (Finset.mem_filter.mp hD).2
              have hconj : D.1 = ⟨D.1.pos, D.1.vars \ D.1.pos, Finset.disjoint_sdiff⟩ :=
                Conjunction.ext rfl (Finset.union_sdiff_cancel_left D.1.disj).symm
              simp only [ne_eq, hne, not_false_eq_true, ↓reduceIte]
              rw [← hconj])
        · intro D _ hnot
          have he : D.1.neg = ∅ := by
            by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
          simp [he]
    have hM_cast : ((M - 1 - B : ℕ) : ℝ) = (M : ℝ) - 1 - (B : ℝ) := by
      have h1 : B + 1 ≤ M := by dsimp only [M] at hB_le ⊢; omega
      have h2 : (M - 1 - B) + (B + 1) = M := by omega
      have h3 : ((M - 1 - B : ℕ) : ℝ) + (B : ℝ) + 1 = (M : ℝ) := by exact_mod_cast h2
      linarith
    have hsum_neg_split :
        ∑ S : Mon, (negCoeff S : ℝ) * (1 - monomial ℝ S.1 x) =
          (B : ℝ) - ∑ S : Mon, (negCoeff S : ℝ) * monomial ℝ S.1 x := by
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
      congr 1; dsimp only [B]; rw [Nat.cast_sum]
    have hsum_c : (∑ S : Mon, (posCoeff S : ℝ) * monomial ℝ S.1 x) -
        (∑ S : Mon, (negCoeff S : ℝ) * monomial ℝ S.1 x) = Rvec.1 x := by
      rw [hR_eval, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [hsplit_c S]; ring
    simp only [juntaFin, Nat.cast_add, add_mul, Finset.sum_add_distrib]
    rw [hextra_eval, hM_cast, hsum_neg_split]
    linarith

/-- **Theorem `thm:HKT24`** (`main.tex:1426`, Hubáček–Khaniki–Thapen 2024):
if `R` has no degree-`d` `ℤ`-Sherali–Adams proof of totality of magnitude
`≤ (2 * |C_d| * 2^d + 1) * (k + 2)`, then `R` admits a degree-`d`, `(1 / k)`-nonwitnessing
pseudoexpectation (`k ≥ 1`). -/
theorem exists_epsNonwitnessing_of_no_zSA {ι O : Type*} [Fintype ι] [DecidableEq ι]
    (R : QueryRel ι O) (d k : ℕ) (hk : 1 ≤ k)
    (hno : IsEmpty (ZSheraliAdamsProof R d
      ((2 * Fintype.card { C : Conjunction ι // C.deg ≤ d } * 2 ^ d + 1) * (k + 2)))) :
    ∃ E : PseudoExpectation ι d, E.IsEpsNonwitnessing R (1 / (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  refine exists_epsNonwitnessing_of_no_realSA R d (one_div_pos.mpr hk_pos) fun W hW => ⟨fun P => ?_⟩
  have hW_lt_k : W < (k : ℝ) := by simpa [one_div_one_div] using hW
  have hceil : Nat.ceil W ≤ k := Nat.ceil_le.mpr hW_lt_k.le
  obtain ⟨Z⟩ := zSA_of_realSA P
  have hWle : (2 * Fintype.card { C : Conjunction ι // C.deg ≤ d } * 2 ^ d + 1) *
      (Nat.ceil W + 2) ≤
      (2 * Fintype.card { C : Conjunction ι // C.deg ≤ d } * 2 ^ d + 1) * (k + 2) :=
    Nat.mul_le_mul_left _ (by omega)
  exact hno.elim ⟨Z.junta, Z.wit, Z.wit_support, fun D => (Z.junta_le D).trans hWle,
    fun C => (Z.wit_le C).trans hWle, Z.identity⟩

/-- Asymptotic corollary of `thm:sa-theorem` and `thm:HKT24`: if `R ∉ PPADS^{dt}`, then for
every polynomial degree `D(L) = A * L ^ a + A` and every polynomial exponent `E(L) = B * L ^ b + B`,
there exist arbitrarily large `n` (indeed infinitely many `n`, and in particular for every `n₀`
some `n ≥ n₀`) at which `R.rel n` admits a degree-`D(L)`, `(1 / 2 ^ E(L))`-nonwitnessing
pseudoexpectation! -/
theorem exists_epsNonwitnessing_of_not_mem_PPADSdt (R : SearchFamily) (hR : R ∉ PPADSdt)
    (A a B b n₀ : ℕ) :
    ∃ n ≥ n₀,
      let L := logSize (R.inputLen n)
      ∃ E : PseudoExpectation (Fin (R.inputLen n)) (A * L ^ a + A),
        E.IsEpsNonwitnessing (R.rel n) (1 / ((2 ^ (B * L ^ b + B) : ℕ) : ℝ)) := by
  by_contra hno
  push Not at hno
  apply hR
  rw [mem_PPADSdt_iff_hasPolyLogZSA]
  -- For `n ≥ n₀`, by contrapositive of `exists_epsNonwitnessing_of_no_zSA`, there exists a
  -- `ZSheraliAdamsProof` of degree `D(L)` and bounded magnitude; for `n < n₀`, use brute-force
  -- degree-`inputLen n`, magnitude-`1` proof!
  have hsmall : ∀ n, ∃ d W, Nonempty (ZSheraliAdamsProof (R.rel n) d W) := by
    intro n
    classical
    let k := R.inputLen n
    -- Complete assignments `x : Fin k → Bool` form a degree-`k`, weight-`1` partition of unity,
    -- and every complete assignment witnesses a solution by totality `R.total n`!
    let fullConj (x : Fin k → Bool) : { C : Conjunction (Fin k) // C.deg ≤ k } :=
      ⟨⟨Finset.univ.filter (fun i => x i = true), Finset.univ.filter (fun i => x i = false),
        Finset.disjoint_left.mpr fun i h1 h2 => by
          have e1 := (Finset.mem_filter.mp h1).2; have e2 := (Finset.mem_filter.mp h2).2
          rw [e1] at e2; cases e2⟩, by
        rw [Conjunction.deg_eq_add]
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun i h1 h2 => by
          have e1 := (Finset.mem_filter.mp h1).2; have e2 := (Finset.mem_filter.mp h2).2
          rw [e1] at e2; cases e2)]
        exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin k)⟩
    have hsat_full : ∀ x y : Fin k → Bool, (fullConj x).1.Satisfies y ↔ y = x := by
      intro x y
      rw [funext_iff]
      constructor
      · rintro ⟨hp, hn⟩ i
        cases hxi : x i
        · exact hn i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxi⟩)
        · exact hp i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxi⟩)
      · intro h
        refine ⟨fun i hi => by rw [h i]; exact (Finset.mem_filter.mp hi).2,
                fun j hj => by rw [h j]; exact (Finset.mem_filter.mp hj).2⟩
    refine ⟨k, 1, ⟨⟨fun _ => 0,
      fun C => if ∃ x : Fin k → Bool, fullConj x = C then 1 else 0, ?_, ?_, ?_, ?_⟩⟩⟩
    · intro C hne
      split_ifs at hne with hex
      · obtain ⟨x, rfl⟩ := hex
        obtain ⟨o, ho⟩ := R.total n x
        exact ⟨o, fun y hy => by rw [(hsat_full x y).mp hy]; exact ho⟩
      · exact False.elim (hne rfl)
    · intro _; exact Nat.zero_le 1
    · intro C; split_ifs <;> omega
    · intro y
      simp only [Nat.cast_zero, zero_mul, Finset.sum_const_zero, add_zero]
      rw [Finset.sum_eq_single (fullConj y)]
      · have h1 : (fullConj y).1.toPoly y = 1 := by
          rw [Conjunction.toPoly_eq_ite]; simp [hsat_full]
        simp [h1]
      · intro C _ hCne
        split_ifs with hex
        · obtain ⟨x, rfl⟩ := hex
          have hxy : y ≠ x := fun h => hCne (by rw [h])
          rw [Conjunction.toPoly_eq_ite]; simp [hsat_full, hxy]
        · simp
      · intro h; exact False.elim (h (Finset.mem_univ _))
  -- Collect a uniform polynomial bound covering all `n < n₀` and all `n ≥ n₀`!
  let maxSmall : ℕ :=
    ((Finset.range n₀).image fun n =>
      (hsmall n).choose + (hsmall n).choose_spec.choose).sup id + 2
  let degE := max a b + 2
  let K := maxSmall + 20 * (A + B + 2) + 20
  refine ⟨K, degE, fun n => ?_⟩
  set L := logSize (R.inputLen n)
  have hL1 : 1 ≤ L := one_le_logSize _
  have hlift : ∀ {d₁ d₂ W₁ W₂ : ℕ}, d₁ ≤ d₂ → W₁ ≤ W₂ →
      Nonempty (ZSheraliAdamsProof (R.rel n) d₁ W₁) →
      Nonempty (ZSheraliAdamsProof (R.rel n) d₂ W₂) := by
    intro d₁ d₂ W₁ W₂ hd hW ⟨P⟩
    classical
    let liftFn (f : { C : Conjunction (Fin (R.inputLen n)) // C.deg ≤ d₁ } → ℕ) :
        { C : Conjunction (Fin (R.inputLen n)) // C.deg ≤ d₂ } → ℕ :=
      fun C => if h : C.1.deg ≤ d₁ then f ⟨C.1, h⟩ else 0
    have hsum_lift : ∀ (f : { C : Conjunction (Fin (R.inputLen n)) // C.deg ≤ d₁ } → ℕ)
        (x : Fin (R.inputLen n) → Bool),
        ∑ C : { C : Conjunction (Fin (R.inputLen n)) // C.deg ≤ d₂ },
          (liftFn f C : ℝ) * C.1.toPoly x =
        ∑ C : { C : Conjunction (Fin (R.inputLen n)) // C.deg ≤ d₁ },
          (f C : ℝ) * C.1.toPoly x := by
      intro f x
      let Ssub : Finset { C : Conjunction (Fin (R.inputLen n)) // C.deg ≤ d₂ } :=
        Finset.univ.filter fun C => C.1.deg ≤ d₁
      rw [← Finset.sum_subset (Finset.subset_univ Ssub)]
      · refine Finset.sum_bij (fun C hC => ⟨C.1, (Finset.mem_filter.mp hC).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun C₁ _ C₂ _ h => by
            have hv : C₁.1 = C₂.1 :=
              congrArg (fun x : { C : Conjunction (Fin (R.inputLen n)) // C.deg ≤ d₁ } => x.1) h
            exact Subtype.ext hv)
          (fun C _ => ⟨⟨C.1, C.2.trans hd⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, C.2⟩, Subtype.ext rfl⟩)
          (fun C hC => by simp [liftFn, (Finset.mem_filter.mp hC).2])
      · intro C _ hnot
        have hnd : ¬ C.1.deg ≤ d₁ := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        simp [liftFn, hnd]
    refine ⟨⟨liftFn P.junta, liftFn P.wit, ?_, ?_, ?_, ?_⟩⟩
    · intro C hne; dsimp only [liftFn] at hne; split_ifs at hne with hle
      · exact P.wit_support ⟨C.1, hle⟩ hne
      · exact False.elim (hne rfl)
    · intro D; dsimp only [liftFn]; split_ifs with hle
      · exact (P.junta_le ⟨D.1, hle⟩).trans hW
      · exact Nat.zero_le _
    · intro C; dsimp only [liftFn]; split_ifs with hle
      · exact (P.wit_le ⟨C.1, hle⟩).trans hW
      · exact Nat.zero_le _
    · intro x; rw [hsum_lift, hsum_lift]; exact P.identity x
  by_cases hn : n₀ ≤ n
  · have hno_E := hno n hn
    have hne_Z : Nonempty (ZSheraliAdamsProof (R.rel n) (A * L ^ a + A)
        ((2 * Fintype.card { C : Conjunction (Fin (R.inputLen n)) // C.deg ≤ A * L ^ a + A } *
          2 ^ (A * L ^ a + A) + 1) * (2 ^ (B * L ^ b + B) + 2))) := by
      by_contra hempty
      rw [not_nonempty_iff] at hempty
      obtain ⟨E, hE⟩ := exists_epsNonwitnessing_of_no_zSA (R.rel n) (A * L ^ a + A)
        (2 ^ (B * L ^ b + B)) Nat.one_le_two_pow hempty
      exact hno_E ⟨E, hE⟩
    set d₁ := A * L ^ a + A
    set e₁ := B * L ^ b + B
    have h2n1 : 2 * R.inputLen n + 1 ≤ 2 ^ (L + 2) := by
      have h1 : R.inputLen n + 2 ≤ 2 ^ L := Nat.le_pow_clog (by omega) _
      have hpow : 2 ^ (L + 2) = 4 * 2 ^ L := by rw [pow_add]; ring
      omega
    have hcard_le : Fintype.card { C : Conjunction (Fin (R.inputLen n)) // C.deg ≤ d₁ } ≤
        2 ^ (d₁ * (L + 2)) := by
      calc Fintype.card { C : Conjunction (Fin (R.inputLen n)) // C.deg ≤ d₁ }
          ≤ (2 * R.inputLen n + 1) ^ d₁ := card_conjunction_deg_le _ _
        _ ≤ (2 ^ (L + 2)) ^ d₁ := Nat.pow_le_pow_left h2n1 d₁
        _ = 2 ^ ((L + 2) * d₁) := (pow_mul 2 _ _).symm
        _ = 2 ^ (d₁ * (L + 2)) := by rw [Nat.mul_comm]
    have hW_le : (2 * Fintype.card { C : Conjunction (Fin (R.inputLen n)) // C.deg ≤ d₁ } *
        2 ^ d₁ + 1) * (2 ^ e₁ + 2) ≤ 2 ^ (K * L ^ degE + K) := by
      have h1 : 2 * Fintype.card { C : Conjunction (Fin (R.inputLen n)) // C.deg ≤ d₁ } *
          2 ^ d₁ + 1 ≤ 2 ^ (d₁ * (L + 3) + 2) := by
        have hp : 2 * 2 ^ (d₁ * (L + 2)) * 2 ^ d₁ = 2 ^ (d₁ * (L + 3) + 1) := by
          calc 2 * 2 ^ (d₁ * (L + 2)) * 2 ^ d₁
              = 2 ^ 1 * 2 ^ (d₁ * (L + 2)) * 2 ^ d₁ := by simp
            _ = 2 ^ (1 + d₁ * (L + 2) + d₁) := by rw [← pow_add, ← pow_add]
            _ = 2 ^ (d₁ * (L + 3) + 1) := by congr 1; ring
        have hm : 2 * Fintype.card { C : Conjunction (Fin (R.inputLen n)) // C.deg ≤ d₁ } *
            2 ^ d₁ ≤ 2 ^ (d₁ * (L + 3) + 1) := by
          rw [← hp]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hcard_le)
        have hpos : 1 ≤ 2 ^ (d₁ * (L + 3) + 1) := Nat.one_le_two_pow
        have h2 : 2 ^ (d₁ * (L + 3) + 2) = 2 * 2 ^ (d₁ * (L + 3) + 1) := by
          rw [show d₁ * (L + 3) + 2 = (d₁ * (L + 3) + 1) + 1 by omega, pow_succ']
        omega
      have h2 : 2 ^ e₁ + 2 ≤ 2 ^ (e₁ + 2) := by
        have hpos : 1 ≤ 2 ^ e₁ := Nat.one_le_two_pow
        have h4 : 2 ^ (e₁ + 2) = 4 * 2 ^ e₁ := by rw [pow_add]; ring
        omega
      have hexp : d₁ * (L + 3) + 2 + (e₁ + 2) ≤ K * L ^ degE + K := by
        have hLa : L ^ a * L ≤ L ^ degE := by
          rw [← pow_succ]; exact Nat.pow_le_pow_right hL1 (by dsimp [degE]; omega)
        have hLa0 : L ^ a ≤ L ^ degE := Nat.pow_le_pow_right hL1 (by dsimp [degE]; omega)
        have hLb : L ^ b ≤ L ^ degE := Nat.pow_le_pow_right hL1 (by dsimp [degE]; omega)
        have hLlin : L ≤ L ^ degE := le_self_pow₀ hL1 (by dsimp [degE]; omega)
        have hL0 : 1 ≤ L ^ degE := one_le_pow₀ hL1
        have hdL : d₁ * L ≤ 2 * A * L ^ degE := by dsimp only [d₁]; nlinarith
        have hd0 : d₁ ≤ 2 * A * L ^ degE := by dsimp only [d₁]; nlinarith
        have he0 : e₁ ≤ 2 * B * L ^ degE := by dsimp only [e₁]; nlinarith
        dsimp only [K]; nlinarith
      calc (2 * Fintype.card { C : Conjunction (Fin (R.inputLen n)) // C.deg ≤ d₁ } *
              2 ^ d₁ + 1) * (2 ^ e₁ + 2)
          ≤ 2 ^ (d₁ * (L + 3) + 2) * 2 ^ (e₁ + 2) := Nat.mul_le_mul h1 h2
        _ = 2 ^ (d₁ * (L + 3) + 2 + (e₁ + 2)) := (pow_add 2 _ _).symm
        _ ≤ 2 ^ (K * L ^ degE + K) := Nat.pow_le_pow_right (by omega) hexp
    have hd_le : d₁ ≤ K * L ^ degE + K := by
      have hLa : L ^ a ≤ L ^ degE := Nat.pow_le_pow_right hL1 (by dsimp [degE]; omega)
      have hL0 : 1 ≤ L ^ degE := one_le_pow₀ hL1
      dsimp only [d₁, K]; nlinarith
    exact hlift hd_le hW_le hne_Z
  · have hlt : n < n₀ := by omega
    have hmem : (hsmall n).choose + (hsmall n).choose_spec.choose ∈
        (Finset.range n₀).image fun m =>
          (hsmall m).choose + (hsmall m).choose_spec.choose :=
      Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr hlt, rfl⟩
    have hsup : (hsmall n).choose + (hsmall n).choose_spec.choose ≤ maxSmall :=
      le_trans (Finset.le_sup (f := id) hmem) (Nat.le_add_right _ 2)
    have hd_le : (hsmall n).choose ≤ K * L ^ degE + K := by dsimp only [K]; omega
    have hW_le : (hsmall n).choose_spec.choose ≤ 2 ^ (K * L ^ degE + K) :=
      le_trans (by dsimp only [K]; omega) Nat.lt_two_pow_self.le
    exact hlift hd_le hW_le (hsmall n).choose_spec.choose_spec

end Papers.arxiv_2401_12604
