/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sara Perletti, Ian A. B. Strachan, "Regular
   F -manifolds with eventual identities", arXiv:2407.06368v1, https://arxiv.org/abs/2407.06368,
   DOI: https://doi.org/10.1088/1751-8121/ad8793. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Papers.arxiv_2407_06368.MultiBlockEventual
public import Papers.arxiv_2407_06368.SingleBlockPolynomial

import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Multi-Block Planar-Coefficient Polynomial Structure (Proposition 3.3 and Remark 3.4)

Blockwise planar-coefficient polynomial algebra for multiple Jordan blocks `k : Fin r → ℕ` on any
open `U ⊆ EuclideanSpace ℝ (Fin (∑ α, k α))`, injectivity of higher-coordinate evaluation via
block-slice reduction, forward unique polynomial decomposition for multi-block weak-eventual and
eventual identities (Proposition 3.3), and constructive converse from `r` one-variable seeds plus
`(∑ α, k α) - r` two-variable seeds (Remark 3.4) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2407_06368.IsBlockPlanarSmoothFun`,
  `Papers.arxiv_2407_06368.IsBlockOneVarSmoothFun`,
  `Papers.arxiv_2407_06368.blockPlanarSubalgebra`,
  `Papers.arxiv_2407_06368.evalBlockHigherPoly`,
  `Papers.arxiv_2407_06368.evalBlockHigherPoly_injective`,
  `Papers.arxiv_2407_06368.IsBlockHomogPlanarPoly`:
  smooth functions depending only on block-`α` planar coordinates `(u^{0(α)}, u^{1(α)})` and
  injective polynomial evaluation in higher intra-block coordinates `2 ≤ i.1`.
* `Papers.arxiv_2407_06368.multiBlockAtlas_partial_poly_decomp`,
  `Papers.arxiv_2407_06368.multiBlock_eventualIdentity_poly_decomp`:
  Proposition 3.3 forward polynomial structure for any multi-block weak-eventual identity.
* `Papers.arxiv_2407_06368.multiBlockFromPlanarSeeds`,
  `Papers.arxiv_2407_06368.multiBlockFromPlanarSeeds_isMultiBlockAtlas`,
  `Papers.arxiv_2407_06368.multiBlockFromPlanarSeeds_isPseudoeventualIdentity`,
  `Papers.arxiv_2407_06368.multiBlockFromPlanarSeeds_isEventualIdentity`,
  `Papers.arxiv_2407_06368.eq_multiBlockFromPlanarSeeds_of_atlas`,
  `Papers.arxiv_2407_06368.multiBlock_remark3_4_seed_count`:
  Remark 3.4 constructive inverse and exact parameter count (`r` one-variable functions plus
  `n - r` two-variable functions).

## Source correspondence

* `main.tex` (`arXiv:2407.06368v1`), Section 3.1 (lines 934–942):
  Proposition 3.3 and Remark 3.4.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2407_06368

open Bundle FiberBundle Manifold Set TauCeti TopologicalSpace
open PaperLib.Manifold PaperLib.Manifold.FManifold
open scoped ContDiff


/-! ### 1. Formal Multivariate Antiderivatives and Seed Recursion -/

section BlockPolyCalculus

open MvPolynomial
variable {σ R : Type*} [CommSemiring R]

private theorem mbVars_pderiv_subset (l : σ) (P : MvPolynomial σ R) : (pderiv l P).vars ⊆ P.vars :=
  fun k hk ↦ by
    classical
    obtain ⟨μ, hμ, hkμ⟩ := (mem_vars_iff_mem_support k).1 hk
    rw [mem_support_iff, coeff_pderiv] at hμ
    refine (mem_vars_iff_mem_support k).2 ⟨μ + Finsupp.single l 1, mem_support_iff.2 fun h0 ↦
      hμ (by rw [h0, zero_mul]), ?_⟩
    rw [Finsupp.mem_support_iff] at hkμ ⊢; rw [Finsupp.add_apply]; omega

variable [Algebra ℝ R]
private theorem mbMul_natSucc (k : ℕ) (a : R) : a * (↑k + 1 : R) = ((k : ℝ) + 1) • a := by
  rw [Algebra.smul_def, mul_comm, map_add, map_natCast, map_one]
private theorem mbVars_cd_sub (d : Derivation ℝ R R) (P : MvPolynomial σ R) :
    (coeffDerivation σ d P).vars ⊆ P.vars := fun k hk ↦
  let ⟨μ, hμ, hkμ⟩ := (mem_vars_iff_mem_support k).1 hk
  (mem_vars_iff_mem_support k).2 ⟨μ, mem_support_iff.2 fun h0 ↦
    mem_support_iff.1 hμ (by rw [coeff_coeffDerivation, h0, map_zero]), hkμ⟩
private theorem mbVars_smul_sub (c : ℝ) (P : MvPolynomial σ R) : (c • P).vars ⊆ P.vars :=
  fun k hk ↦ let ⟨μ, hμ, hkμ⟩ := (mem_vars_iff_mem_support k).1 hk
  (mem_vars_iff_mem_support k).2 ⟨μ, support_smul hμ, hkμ⟩
private theorem mbFinsupp_sub_add_single {μ : σ →₀ ℕ} {r : σ} (h : μ r ≠ 0) :
    μ - Finsupp.single r 1 + Finsupp.single r 1 = μ := by
  classical
  ext k; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
  split_ifs <;> subst_vars <;> omega
private def mbPolyAntideriv (r : σ) (q : MvPolynomial σ R) : MvPolynomial σ R :=
  ∑ μ ∈ q.support, monomial (μ + Finsupp.single r 1) (((μ r : ℝ) + 1)⁻¹ • q.coeff μ)
private theorem mbConstantCoeff_polyAntideriv (r : σ) (q : MvPolynomial σ R) :
    constantCoeff (mbPolyAntideriv r q) = 0 := by
  classical
  exact (map_sum _ _ _).trans <| Finset.sum_eq_zero fun μ _ ↦ by
    rw [constantCoeff_monomial, ite_eq_right]
    exact fun h ↦ by simpa using congrArg (fun ν : σ →₀ ℕ ↦ ν r) h
private theorem mbPderiv_polyAntideriv_self (r : σ) (q : MvPolynomial σ R) :
    pderiv r (mbPolyAntideriv r q) = q := by
  classical
  rw [mbPolyAntideriv, map_sum]; conv_rhs => rw [q.as_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_; rw [pderiv_monomial, add_tsub_cancel_right,
    Finsupp.add_apply, Finsupp.single_eq_same, Nat.cast_add, Nat.cast_one, mbMul_natSucc,
    smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
private theorem mbPderiv_polyAntideriv_eq_zero {l r : σ} (hlr : l ≠ r)
    {q : MvPolynomial σ R} (hq : pderiv l q = 0) : pderiv l (mbPolyAntideriv r q) = 0 := by
  classical
  rw [mbPolyAntideriv, map_sum]; refine Finset.sum_eq_zero fun μ hμ ↦ ?_
  have hμl : μ l = 0 := by_contra fun hne ↦ by
    have hc := congrArg (fun S : MvPolynomial σ R ↦ S.coeff (μ - Finsupp.single l 1)) hq
    rw [coeff_pderiv, mbFinsupp_sub_add_single hne, AddMonoidAlgebra.coeff_zero,
      Finsupp.zero_apply, mbMul_natSucc] at hc
    have h' := congrArg (fun a : R ↦ (((μ - Finsupp.single l 1 : σ →₀ ℕ) l : ℝ) + 1)⁻¹ • a) hc
    rw [smul_smul, inv_mul_cancel₀ (by positivity), one_smul, smul_zero] at h'
    exact mem_support_iff.1 hμ h'
  rw [pderiv_monomial, Finsupp.add_apply, hμl, Finsupp.single_eq_of_ne hlr, add_zero,
    Nat.cast_zero, mul_zero, monomial_zero]
private theorem mbVars_polyAntideriv_subset [DecidableEq σ] (r : σ) (q : MvPolynomial σ R) :
    (mbPolyAntideriv r q).vars ⊆ insert r q.vars := fun k hk ↦ by
  obtain ⟨μ, hμ, hk'⟩ := Finset.mem_biUnion.1 (vars_sum_subset _ _ hk)
  obtain ⟨ν, hν, hkν⟩ := (mem_vars_iff_mem_support k).1 hk'
  rw [Finset.mem_singleton.1 (support_monomial_subset hν)] at hkν; by_cases hkr : k = r
  · exact hkr ▸ Finset.mem_insert_self r q.vars
  · refine Finset.mem_insert_of_mem ((mem_vars_iff_mem_support k).2 ⟨μ, hμ, ?_⟩)
    rw [Finsupp.mem_support_iff] at hkν ⊢
    rwa [Finsupp.add_apply, Finsupp.single_apply, ite_eq_right (Ne.symm hkr), add_zero] at hkν
private def mbEulerInv [Fintype σ] (Q : MvPolynomial σ R) : MvPolynomial σ R :=
  ∑ ν ∈ Q.support, monomial ν (((∑ i : σ, ν i : ℕ) : ℝ)⁻¹ • Q.coeff ν)
private theorem mbCoeff_eulerInv [Fintype σ] (Q : MvPolynomial σ R) (μ : σ →₀ ℕ) :
    (mbEulerInv Q).coeff μ = ((∑ i : σ, μ i : ℕ) : ℝ)⁻¹ • Q.coeff μ := by
  classical
  rw [mbEulerInv, coeff_sum]; by_cases hmem : μ ∈ Q.support
  · rw [Finset.sum_eq_single μ (fun _ _ h ↦ by rw [coeff_monomial, ite_eq_right h])
      (fun h ↦ absurd hmem h), coeff_monomial, ite_eq_left rfl]
  · rw [notMem_support_iff.1 hmem, smul_zero]; exact Finset.sum_eq_zero fun _ hν ↦ by
      rw [coeff_monomial, ite_eq_right (ne_of_mem_of_not_mem hν hmem)]
private theorem mbPderiv_eulerInv_sum [Fintype σ] {G : σ → MvPolynomial σ R}
    (hcurl : ∀ i j : σ, pderiv i (G j) = pderiv j (G i)) (r : σ) :
    pderiv r (mbEulerInv (∑ i : σ, X i * G i)) = G r := by
  classical
  let E (P : MvPolynomial σ R) : MvPolynomial σ R := ∑ i : σ, X i * pderiv i P
  let deg (ν : σ →₀ ℕ) : ℝ := (∑ i : σ, ν i : ℕ)
  have coeff_E (P : MvPolynomial σ R) (μ : σ →₀ ℕ) : (E P).coeff μ = deg μ • P.coeff μ := by
    rw [coeff_sum, show deg μ = ∑ i : σ, (μ i : ℝ) from Nat.cast_sum _ _, Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [coeff_X_mul']; by_cases hi : i ∈ μ.support
    · have hne := Finsupp.mem_support_iff.1 hi
      have hs : ((μ - Finsupp.single i 1 : σ →₀ ℕ) i : ℝ) + 1 = (μ i : ℝ) := by
        simp [Nat.cast_sub (Nat.succ_le_of_lt (Nat.pos_of_ne_zero hne))]
      rw [ite_eq_left hi, coeff_pderiv, mbFinsupp_sub_add_single hne, mbMul_natSucc, hs]
    · rw [ite_eq_right hi, Finsupp.notMem_support_iff.1 hi, Nat.cast_zero, zero_smul]
  have hpS {H : σ → MvPolynomial σ R} (hH : ∀ i j, pderiv i (H j) = pderiv j (H i)) :
      pderiv r (∑ i, X i * H i) = H r + E (H r) := by
    simp only [E, map_sum, pderiv_mul, pderiv_X, Pi.single_apply, Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun i _ ↦ by rw [hH r i])
    rw [Finset.sum_eq_single r (fun _ _ h ↦ by simp [h]) (fun h ↦ absurd (Finset.mem_univ r) h)]
    simp
  let Q : MvPolynomial σ R := ∑ i : σ, X i * G i
  have heI : E (mbEulerInv Q) = Q := by
    ext μ; rw [coeff_E, mbCoeff_eulerInv]; by_cases hs : ∑ i : σ, μ i = 0
    · have hμ0 : μ = 0 := by ext i; exact Finset.sum_eq_zero_iff.1 hs i (Finset.mem_univ i)
      subst hμ0; simp [Q, ← constantCoeff_eq]
    · rw [smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hs), one_smul]
  have hpE := (congrArg (pderiv r) heI).symm.trans (hpS fun i j ↦ pderiv_comm i j (mbEulerInv Q))
  rw [hpS hcurl] at hpE; ext μ; have hc := congrArg (fun S : MvPolynomial σ R ↦ S.coeff μ) hpE
  have h1 (a : R) : a + deg μ • a = (1 + deg μ) • a := by rw [add_smul, one_smul]
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_E, AddMonoidAlgebra.coeff_add,
    Finsupp.add_apply, coeff_E, h1, h1] at hc
  have h' := congrArg (fun a : R ↦ (1 + deg μ)⁻¹ • a) hc.symm
  rwa [smul_smul, smul_smul, inv_mul_cancel₀ (by dsimp [deg]; positivity), one_smul, one_smul] at h'
private theorem mbEq_of_constantCoeff_and_pderiv_eq {P Q : MvPolynomial σ R}
    (h0 : constantCoeff P = constantCoeff Q) (hp : ∀ r : σ, pderiv r P = pderiv r Q) : P = Q := by
  classical
  ext μ; by_cases hμ0 : μ = 0
  · subst hμ0; rwa [← constantCoeff_eq, ← constantCoeff_eq]
  · obtain ⟨r, hr⟩ := Finsupp.support_nonempty_iff.2 hμ0
    have hc := congrArg (fun S : MvPolynomial σ R ↦ S.coeff (μ - Finsupp.single r 1)) (hp r)
    rw [coeff_pderiv, coeff_pderiv, mbFinsupp_sub_add_single (Finsupp.mem_support_iff.1 hr),
      mbMul_natSucc, mbMul_natSucc] at hc
    have h' := congrArg (fun a : R ↦ (((μ - Finsupp.single r 1 : σ →₀ ℕ) r : ℝ) + 1)⁻¹ • a) hc
    rwa [smul_smul, smul_smul, inv_mul_cancel₀ (by positivity), one_smul, one_smul] at h'
private def mbSeedPolyAux {n : ℕ} (d₀ d₁ : Derivation ℝ R R) (f : Fin n → R) (k : ℕ)
    (hk : k < n) : MvPolynomial ({i : Fin (n) // 2 ≤ i.1}) R :=
  if _hk2 : k < 2 then C (f ⟨k, hk⟩) else mbEulerInv (∑ l : ({i : Fin (n) // 2 ≤ i.1}), X l * if hl
      : l.1.1 ≤ k then
    (l.1.1 : ℝ) • coeffDerivation _ d₁ (mbSeedPolyAux d₀ d₁ f (k - l.1.1 + 1) (by omega)) +
    (1 - (l.1.1 : ℝ)) • coeffDerivation _ d₀ (mbSeedPolyAux d₀ d₁ f (k - l.1.1) (by omega))
    else 0) + C (f ⟨k, hk⟩)
termination_by k
decreasing_by all_goals (have := l.2; omega)
private theorem mbConstantCoeff_seedPolyAux {n : ℕ} (d₀ d₁ : Derivation ℝ R R) (f : Fin n → R)
    (k : ℕ) (hk : k < n) : constantCoeff (mbSeedPolyAux d₀ d₁ f k hk) = f ⟨k, hk⟩ := by
  rw [mbSeedPolyAux.eq_def]; split_ifs
  · exact constantCoeff_C (σ := ({i : Fin (n) // 2 ≤ i.1})) (f ⟨k, hk⟩)
  · rw [map_add, constantCoeff_eq, mbCoeff_eulerInv]; simp
private theorem mbVars_seedPolyAux_le {n : ℕ} (d₀ d₁ : Derivation ℝ R R) (f : Fin n → R) :
    ∀ (k : ℕ) (hk : k < n) (j : ({i : Fin (n) // 2 ≤ i.1})),
      j ∈ (mbSeedPolyAux d₀ d₁ f k hk).vars → j.1.1 ≤ k := by
  intro k; induction k using Nat.strongRecOn with | ind k ih => ?_
  intro hk j hj; rw [mbSeedPolyAux.eq_def] at hj; split_ifs at hj with hk2
  · rw [vars_C] at hj; exact absurd hj (Finset.notMem_empty j)
  · rcases Finset.mem_union.1 (vars_add_subset _ _ hj) with he | hC
    · obtain ⟨μ, hμ, hkμ⟩ := (mem_vars_iff_mem_support j).1 he
      rw [mem_support_iff, mbCoeff_eulerInv] at hμ
      obtain ⟨l, _, hl⟩ := Finset.mem_biUnion.1 <| vars_sum_subset _ _ <|
        (mem_vars_iff_mem_support j).2 ⟨μ, mem_support_iff.2 fun h0 ↦ hμ (by rw [h0, smul_zero]),
          hkμ⟩
      split_ifs at hl with hlk
      · have hl2 := l.2; rcases Finset.mem_union.1 (vars_mul _ _ hl) with hX | hG
        · obtain ⟨ν, hν, hjn⟩ := (mem_vars_iff_mem_support j).1 hX
          rw [Finset.mem_singleton.1 (support_monomial_subset hν)] at hjn
          exact Finset.mem_singleton.1 (Finsupp.support_single_subset hjn) ▸ hlk
        · rcases Finset.mem_union.1 (vars_add_subset _ _ hG) with hA | hB
          · exact (ih (k - l.1.1 + 1) (by omega) (by omega) j
              (mbVars_cd_sub _ _ (mbVars_smul_sub _ _ hA))).trans (by omega)
          · exact (ih (k - l.1.1) (by omega) (by omega) j
              (mbVars_cd_sub _ _ (mbVars_smul_sub _ _ hB))).trans (by omega)
      · rw [mul_zero, vars_0] at hl; exact absurd hl (Finset.notMem_empty j)
    · rw [vars_C] at hC; exact absurd hC (Finset.notMem_empty j)
private theorem mbSeedPolyAux_pderiv {n : ℕ} {d₀ d₁ : Derivation ℝ R R}
    (hcomm : ∀ c, d₀ (d₁ c) = d₁ (d₀ c)) (f : Fin n → R) (hf0 : ∀ h0 : 0 < n, d₁ (f ⟨0, h0⟩) = 0) :
    ∀ (k : ℕ) (hk : k < n) (r : ({i : Fin (n) // 2 ≤ i.1})), pderiv r (mbSeedPolyAux d₀ d₁ f k hk) =
      if hr : r.1.1 ≤ k then
        (r.1.1 : ℝ) • coeffDerivation _ d₁ (mbSeedPolyAux d₀ d₁ f (k - r.1.1 + 1) (by omega)) +
        (1 - (r.1.1 : ℝ)) • coeffDerivation _ d₀ (mbSeedPolyAux d₀ d₁ f (k - r.1.1) (by omega))
      else 0 := by
  let D₀ := coeffDerivation ({i : Fin (n) // 2 ≤ i.1}) d₀; let D₁ := coeffDerivation ({i : Fin (n)
      // 2 ≤ i.1}) d₁
  let S (m : ℕ) (hm : m < n) := mbSeedPolyAux d₀ d₁ f m hm
  have hp_smul (a : ({i : Fin (n) // 2 ≤ i.1})) (c : ℝ) (P : MvPolynomial ({i : Fin (n) // 2 ≤ i.1})
      R) :
      pderiv a (c • P) = c • pderiv a P := by
    rw [← IsScalarTower.algebraMap_smul R c P, (pderiv a).map_smul, IsScalarTower.algebraMap_smul]
  have hp_cd (l : ({i : Fin (n) // 2 ≤ i.1})) (d : Derivation ℝ R R) (P : MvPolynomial ({i : Fin (n)
      // 2 ≤ i.1}) R) :
      pderiv l (coeffDerivation ({i : Fin (n) // 2 ≤ i.1}) d P) = coeffDerivation ({i : Fin (n) // 2
          ≤ i.1}) d (pderiv l P) := by
    ext μ; simp only [coeff_pderiv, coeff_coeffDerivation, mbMul_natSucc, d.map_smul]
  intro k; induction k using Nat.strongRecOn with | ind k ih => ?_
  intro hk r; by_cases hk2 : k < 2
  · rw [mbSeedPolyAux.eq_def, dite_eq_left hk2, pderiv_C, dite_eq_right (by have := r.2; omega)]
  · let G (l : ({i : Fin (n) // 2 ≤ i.1})) : MvPolynomial ({i : Fin (n) // 2 ≤ i.1}) R := if hl :
      l.1.1 ≤ k then
      (l.1.1 : ℝ) • D₁ (S (k - l.1.1 + 1) (by omega)) +
        (1 - (l.1.1 : ℝ)) • D₀ (S (k - l.1.1) (by omega)) else 0
    have hpG (a b : ({i : Fin (n) // 2 ≤ i.1})) (hb : b.1.1 ≤ k) : pderiv a (G b) =
        (b.1.1 : ℝ) • D₁ (pderiv a (S (k - b.1.1 + 1) (by omega))) +
          (1 - (b.1.1 : ℝ)) • D₀ (pderiv a (S (k - b.1.1) (by omega))) := by
      dsimp only [G]; rw [dite_eq_left hb, map_add, hp_smul, hp_smul, hp_cd, hp_cd]
    have hcurl (i j : ({i : Fin (n) // 2 ≤ i.1})) : pderiv i (G j) = pderiv j (G i) := by
      by_cases h1 : k + 1 < i.1.1 + j.1.1
      · have hgt (a b : ({i : Fin (n) // 2 ≤ i.1})) (hab : k + 1 < a.1.1 + b.1.1) : pderiv a (G b) =
          0 := by
          by_cases hbk : b.1.1 ≤ k
          · have := b.2; rw [hpG a b hbk, ih (k - b.1.1 + 1) (by omega) (by omega) a,
              ih (k - b.1.1) (by omega) (by omega) a, dite_eq_right (by omega),
              dite_eq_right (by omega), map_zero, map_zero, smul_zero, smul_zero, add_zero]
          · dsimp only [G]; rw [dite_eq_right hbk, map_zero]
        rw [hgt i j h1, hgt j i (by omega)]
      · by_cases h2 : i.1.1 + j.1.1 = k + 1
        · have hdiag (a b : ({i : Fin (n) // 2 ≤ i.1})) (h : a.1.1 + b.1.1 = k + 1) :
              pderiv a (G b) = ((a.1.1 : ℝ) * (b.1.1 : ℝ)) • D₁ (D₁ (S 1 (by omega))) := by
            have := a.2; have := b.2; rw [hpG a b (by omega),
              ih (k - b.1.1) (by omega) (by omega) a, dite_eq_right (by omega), map_zero,
              smul_zero, add_zero, ih (k - b.1.1 + 1) (by omega) (by omega) a,
              dite_eq_left (by omega)]
            have he0 : k - b.1.1 + 1 - a.1.1 = 0 := by omega
            have hf0_van : D₁ (D₀ (S 0 (by omega))) = 0 := by
              rw [show S 0 (by omega) = C (f ⟨0, by omega⟩) from by
                  dsimp only [S]; rw [mbSeedPolyAux.eq_def, dite_eq_left (by omega)],
                coeffDerivation_C, coeffDerivation_C, ← hcomm, hf0 (by omega), map_zero, map_zero]
            simp only [he0]; rw [map_add, D₁.map_smul, D₁.map_smul]
            change (b.1.1 : ℝ) • ((a.1.1 : ℝ) • D₁ (D₁ _) + (1 - (a.1.1 : ℝ)) • D₁ (D₀ _)) = _
            rw [hf0_van, smul_zero, add_zero, smul_smul, mul_comm]
          rw [hdiag i j h2, hdiag j i (by omega), mul_comm]
        · have hp_term (a b : ({i : Fin (n) // 2 ≤ i.1})) (hab : a.1.1 + b.1.1 ≤ k) : pderiv a (G b)
            =
              ((a.1.1 : ℝ) * (b.1.1 : ℝ)) • D₁ (D₁ (S (k - a.1.1 - b.1.1 + 2) (by omega))) +
              ((1 - (a.1.1 : ℝ)) * (b.1.1 : ℝ) + (a.1.1 : ℝ) * (1 - (b.1.1 : ℝ))) •
                D₁ (D₀ (S (k - a.1.1 - b.1.1 + 1) (by omega))) +
              ((1 - (a.1.1 : ℝ)) * (1 - (b.1.1 : ℝ))) •
                D₀ (D₀ (S (k - a.1.1 - b.1.1) (by omega))) := by
            have := b.2; rw [hpG a b (by omega), ih (k - b.1.1 + 1) (by omega) (by omega) a,
              dite_eq_left (by omega), ih (k - b.1.1) (by omega) (by omega) a,
              dite_eq_left (by omega)]
            have he1 : k - b.1.1 + 1 - a.1.1 = k - a.1.1 - b.1.1 + 1 := by omega
            have he0 : k - b.1.1 - a.1.1 = k - a.1.1 - b.1.1 := by omega
            have hDc : D₀ (D₁ (S (k - a.1.1 - b.1.1 + 1) (by omega))) =
                D₁ (D₀ (S (k - a.1.1 - b.1.1 + 1) (by omega))) := by
              ext μ; simp only [D₀, D₁, coeff_coeffDerivation, hcomm]
            simp only [he1, he0, map_add, D₁.map_smul, D₀.map_smul]; rw [hDc]; module
          rw [hp_term i j (by omega), hp_term j i (by omega)]
          have hs0 : k - i.1.1 - j.1.1 = k - j.1.1 - i.1.1 := by omega
          have hc2 : (1 - (i.1.1 : ℝ)) * (j.1.1 : ℝ) + (i.1.1 : ℝ) * (1 - (j.1.1 : ℝ)) =
              (1 - (j.1.1 : ℝ)) * (i.1.1 : ℝ) + (j.1.1 : ℝ) * (1 - (i.1.1 : ℝ)) := by ring
          rw [hc2]; simp only [hs0, mul_comm (i.1.1 : ℝ), mul_comm (1 - (i.1.1 : ℝ))]
    conv_lhs => rw [mbSeedPolyAux.eq_def]
    rw [dite_eq_right hk2, map_add, pderiv_C, add_zero]; exact mbPderiv_eulerInv_sum hcurl r

end BlockPolyCalculus

/-! ### 2. Blockwise Planar-Coefficient Polynomial Algebra and Open-Set Injectivity -/

section BlockPlanarPolynomials

variable {r : ℕ} {k : Fin r → ℕ} {U : Opens ((EuclideanSpace ℝ (Fin (∑ α : Fin r, k α))))}

/-- Smooth functions on `U` locally depending only on the planar coordinates `(u^{0(α)}, u^{1(α)})`
of block `α`. -/
def IsBlockPlanarSmoothFun (α : Fin r) (f : (C^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α)))), (U);
    ℝ⟯)) : Prop :=
  (∀ β : Fin r, β ≠ α → ∀ l : Fin (k β), coordDeriv (multiBlockFlatIndex (k) ⟨(β), (l)⟩) f = 0) ∧
    ∀ l : Fin (k α), 2 ≤ l.1 → coordDeriv (multiBlockFlatIndex (k) ⟨(α), (l)⟩) f = 0

/-- Smooth functions on `U` locally depending only on the single coordinate `u^{0(α)}` of block
`α`. -/
def IsBlockOneVarSmoothFun (α : Fin r) (f : (C^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α)))), (U);
    ℝ⟯)) : Prop :=
  (∀ β : Fin r, β ≠ α → ∀ l : Fin (k β), coordDeriv (multiBlockFlatIndex (k) ⟨(β), (l)⟩) f = 0) ∧
    ∀ l : Fin (k α), 0 < l.1 → coordDeriv (multiBlockFlatIndex (k) ⟨(α), (l)⟩) f = 0

/-- Any `IsBlockOneVarSmoothFun α` function satisfies `IsBlockPlanarSmoothFun α`. -/
theorem IsBlockOneVarSmoothFun.isBlockPlanarSmoothFun {α : Fin r} {f : (C^∞⟮(𝓘(ℝ, EuclideanSpace ℝ
    (Fin (∑ α, (k) α)))), (U); ℝ⟯)}
    (hf : IsBlockOneVarSmoothFun α f) : IsBlockPlanarSmoothFun α f :=
  ⟨hf.1, fun l hl ↦ hf.2 l (lt_of_lt_of_le (by decide) hl)⟩

/-- `IsBlockPlanarSmoothFun α` is preserved by every coordinate derivative `∂_{β,l}`. -/
theorem IsBlockPlanarSmoothFun.coordDeriv {α : Fin r} {f : (C^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α,
    (k) α)))), (U); ℝ⟯)}
    (hf : IsBlockPlanarSmoothFun α f) (β : Fin r) (l : Fin (k β)) :
    IsBlockPlanarSmoothFun α (Papers.arxiv_2407_06368.coordDeriv (multiBlockFlatIndex (k) ⟨(β),
        (l)⟩) f) :=
  ⟨fun γ hγ m ↦ by rw [coordDeriv_comm, hf.1 γ hγ m, map_zero],
    fun m hm ↦ by rw [coordDeriv_comm, hf.2 m hm, map_zero]⟩

/-- Subalgebra of `C^∞(U, ℝ)` consisting of block-`α` planar functions
`IsBlockPlanarSmoothFun α`. -/
def blockPlanarSubalgebra (r : ℕ) (k : Fin r → ℕ)
    (U : Opens ((EuclideanSpace ℝ (Fin (∑ α : Fin r, k α))))) (α : Fin r) : Subalgebra ℝ (C^∞⟮(𝓘(ℝ,
        EuclideanSpace ℝ (Fin (∑ α, (k) α)))), (U); ℝ⟯) where
  carrier := {f | IsBlockPlanarSmoothFun α f}
  mul_mem' hf hg :=
    ⟨fun β hβ l ↦ by rw [(coordDeriv _).leibniz, hf.1 β hβ l, hg.1 β hβ l]; simp,
      fun l hl ↦ by rw [(coordDeriv _).leibniz, hf.2 l hl, hg.2 l hl]; simp⟩
  one_mem' := ⟨fun _ _ _ ↦ (coordDeriv _).map_one_eq_zero, fun _ _ ↦ (coordDeriv _).map_one_eq_zero⟩
  add_mem' hf hg := ⟨fun β hβ l ↦ by rw [map_add, hf.1 β hβ l, hg.1 β hβ l, add_zero],
    fun l hl ↦ by rw [map_add, hf.2 l hl, hg.2 l hl, add_zero]⟩
  zero_mem' := ⟨fun _ _ _ ↦ map_zero _, fun _ _ ↦ map_zero _⟩
  algebraMap_mem' r := ⟨fun _ _ _ ↦ by
      change coordDeriv _ (algebraMap ℝ (C^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α)))), (U); ℝ⟯)
          r) = 0
      rw [Algebra.algebraMap_eq_smul_one, (coordDeriv _).map_smul,
        (coordDeriv _).map_one_eq_zero, smul_zero],
    fun _ _ ↦ by
      change coordDeriv _ (algebraMap ℝ (C^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α)))), (U); ℝ⟯)
          r) = 0
      rw [Algebra.algebraMap_eq_smul_one, (coordDeriv _).map_smul,
        (coordDeriv _).map_one_eq_zero, smul_zero]⟩

/-- Membership in `blockPlanarSubalgebra r k U α` unfolds to `IsBlockPlanarSmoothFun α`. -/
@[simp] theorem mem_blockPlanarSubalgebra {α : Fin r} {f : (C^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α,
    (k) α)))), (U); ℝ⟯)} :
    f ∈ blockPlanarSubalgebra r k U α ↔ IsBlockPlanarSmoothFun α f := Iff.rfl

/-- Coordinate derivation `∂_{α,i}` restricted to `blockPlanarSubalgebra r k U α`. -/
def blockPlanarDeriv (α : Fin r) (i : Fin (k α)) :
    Derivation ℝ (blockPlanarSubalgebra r k U α) (blockPlanarSubalgebra r k U α) :=
  let _ : Module ℝ (blockPlanarSubalgebra r k U α) := Algebra.toModule
  { toFun := fun c ↦ ⟨coordDeriv (multiBlockFlatIndex (k) ⟨(α), (i)⟩) c.1, c.2.coordDeriv α i⟩
    map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
    map_one_eq_zero' := Subtype.ext (by simp)
    map_smul' := fun r c ↦ Subtype.ext ((coordDeriv _).map_smul r c.1)
    leibniz' := fun c₁ c₂ ↦ Subtype.ext ((coordDeriv _).leibniz c₁.1 c₂.1) }

@[simp] private theorem coe_blockPlanarDeriv_apply (α : Fin r) (i : Fin (k α))
    (c : blockPlanarSubalgebra r k U α) :
    (blockPlanarDeriv α i c : (C^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α)))), (U); ℝ⟯)) =
        coordDeriv (multiBlockFlatIndex (k) ⟨(α), (i)⟩) c.1 := (rfl)

private theorem blockPlanarDeriv_comm (α : Fin r) (i j : Fin (k α))
    (c : blockPlanarSubalgebra r k U α) :
    blockPlanarDeriv α i (blockPlanarDeriv α j c) =
      blockPlanarDeriv α j (blockPlanarDeriv α i c) :=
  Subtype.ext (by simp only [coe_blockPlanarDeriv_apply, coordDeriv_comm])

/-- Coefficient-wise derivation `∂_{α,i}` on block-`α` higher-coordinate polynomials. -/
def blockPlanarPolyDeriv (α : Fin r) (i : Fin (k α)) :
    Derivation ℝ (MvPolynomial ({i : Fin (k α) // 2 ≤ i.1}) (blockPlanarSubalgebra r k U α))
      (MvPolynomial ({i : Fin (k α) // 2 ≤ i.1}) (blockPlanarSubalgebra r k U α)) :=
  MvPolynomial.coeffDerivation ({i : Fin (k α) // 2 ≤ i.1}) (blockPlanarDeriv α i)

/-- Evaluation of a polynomial in higher block-`α` coordinates `{i : Fin (k α) // 2 ≤ i.1}` over
`blockPlanarSubalgebra r k U α`. -/
def evalBlockHigherPoly (α : Fin r)
    (P : MvPolynomial ({i : Fin (k α) // 2 ≤ i.1}) (blockPlanarSubalgebra r k U α)) : (C^∞⟮(𝓘(ℝ,
        EuclideanSpace ℝ (Fin (∑ α, (k) α)))), (U); ℝ⟯) :=
  MvPolynomial.aeval (fun i : ({i : Fin (k α) // 2 ≤ i.1}) ↦ coordFun U (multiBlockFlatIndex (k)
      ⟨(α), (i.1)⟩)) P

@[simp] private theorem evalBlockHigherPoly_C (α : Fin r) (c : blockPlanarSubalgebra r k U α) :
    evalBlockHigherPoly α (MvPolynomial.C c) = c.1 := MvPolynomial.aeval_C _ c
@[simp] private theorem evalBlockHigherPoly_X (α : Fin r) (i : ({i : Fin (k α) // 2 ≤ i.1})) :
    evalBlockHigherPoly α (MvPolynomial.X i :
      MvPolynomial ({i : Fin (k α) // 2 ≤ i.1}) (blockPlanarSubalgebra r k U α)) = coordFun U
          (multiBlockFlatIndex (k) ⟨(α), (i.1)⟩) :=
  MvPolynomial.aeval_X _ i
@[simp] private theorem evalBlockHigherPoly_zero (α : Fin r) :
    evalBlockHigherPoly α (0 : MvPolynomial ({i : Fin (k α) // 2 ≤ i.1}) (blockPlanarSubalgebra r k
        U α)) = 0 :=
  map_zero _
@[simp] private theorem evalBlockHigherPoly_add (α : Fin r)
    (P Q : MvPolynomial ({i : Fin (k α) // 2 ≤ i.1}) (blockPlanarSubalgebra r k U α)) :
    evalBlockHigherPoly α (P + Q) = evalBlockHigherPoly α P + evalBlockHigherPoly α Q :=
  map_add _ _ _
@[simp] private theorem evalBlockHigherPoly_sub (α : Fin r)
    (P Q : MvPolynomial ({i : Fin (k α) // 2 ≤ i.1}) (blockPlanarSubalgebra r k U α)) :
    evalBlockHigherPoly α (P - Q) = evalBlockHigherPoly α P - evalBlockHigherPoly α Q :=
  map_sub _ _ _
@[simp] private theorem evalBlockHigherPoly_mul (α : Fin r)
    (P Q : MvPolynomial ({i : Fin (k α) // 2 ≤ i.1}) (blockPlanarSubalgebra r k U α)) :
    evalBlockHigherPoly α (P * Q) = evalBlockHigherPoly α P * evalBlockHigherPoly α Q :=
  map_mul _ _ _
@[simp] private theorem evalBlockHigherPoly_smul (α : Fin r) (c : ℝ)
    (P : MvPolynomial ({i : Fin (k α) // 2 ≤ i.1}) (blockPlanarSubalgebra r k U α)) :
    evalBlockHigherPoly α (c • P) = c • evalBlockHigherPoly α P := by
  have h : c • P = MvPolynomial.C (c • (1 : blockPlanarSubalgebra r k U α)) * P := by
    rw [← Algebra.algebraMap_eq_smul_one, MvPolynomial.C_mul']
    exact (IsScalarTower.algebraMap_smul (blockPlanarSubalgebra r k U α) c P).symm
  rw [h, evalBlockHigherPoly_mul, evalBlockHigherPoly_C, Subalgebra.coe_smul, Subalgebra.coe_one,
    smul_mul_assoc, one_mul]

/-- Differentiating `evalBlockHigherPoly α P` along `l : {i : Fin (k α) // 2 ≤ i.1}` evaluates
`MvPolynomial.pderiv l P`. -/
theorem coordDeriv_evalBlockHigherPoly_ge_two (α : Fin r) (l : ({i : Fin (k α) // 2 ≤ i.1}))
    (P : MvPolynomial ({i : Fin (k α) // 2 ≤ i.1}) (blockPlanarSubalgebra r k U α)) :
    coordDeriv (multiBlockFlatIndex (k) ⟨(α), (l.1)⟩) (evalBlockHigherPoly α P) =
      evalBlockHigherPoly α (MvPolynomial.pderiv l P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [c.2.2 l.1 l.2]
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp =>
    rw [evalBlockHigherPoly_mul, evalBlockHigherPoly_X, (coordDeriv _).leibniz, hp,
      coordDeriv_coordFun, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, Pi.single_apply]
    by_cases hjl : j = l
    · subst hjl; simp [smul_eq_mul]; ring
    · have hne : (multiBlockFlatIndex (k) ⟨(α), (j.1)⟩) ≠ (multiBlockFlatIndex (k) ⟨(α), (l.1)⟩) :=
        fun h ↦
        hjl (Subtype.ext (eq_of_heq (Sigma.ext_iff.1 ((multiBlockFlatIndex k).injective h)).2))
      simp [hjl, hne, smul_eq_mul, mul_comm]

/-- Differentiating `evalBlockHigherPoly α P` along `i : Fin (k α)` with `i.1 < 2` evaluates
`blockPlanarPolyDeriv α i P`. -/
theorem coordDeriv_evalBlockHigherPoly_lt_two {α : Fin r} {i : Fin (k α)} (hi : i.1 < 2)
    (P : MvPolynomial ({i : Fin (k α) // 2 ≤ i.1}) (blockPlanarSubalgebra r k U α)) :
    coordDeriv (multiBlockFlatIndex (k) ⟨(α), (i)⟩) (evalBlockHigherPoly α P) =
      evalBlockHigherPoly α (blockPlanarPolyDeriv α i P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [blockPlanarPolyDeriv]
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp =>
    have hne : (multiBlockFlatIndex (k) ⟨(α), (j.1)⟩) ≠ (multiBlockFlatIndex (k) ⟨(α), (i)⟩) := fun
        h ↦ by
      have hji : j.1 = i := eq_of_heq (Sigma.ext_iff.1 ((multiBlockFlatIndex k).injective h)).2
      have hj2 := j.2; rw [hji] at hj2; omega
    simp [blockPlanarPolyDeriv, (coordDeriv _).leibniz, hp, coordDeriv_coordFun_of_ne U hne]

/-- Cross-block coordinate derivatives `∂_{β,l}` (`β ≠ α`) vanish identically on
`evalBlockHigherPoly α P`. -/
theorem coordDeriv_evalBlockHigherPoly_ne_block {α β : Fin r} (hβα : β ≠ α) (l : Fin (k β))
    (P : MvPolynomial ({i : Fin (k α) // 2 ≤ i.1}) (blockPlanarSubalgebra r k U α)) :
    coordDeriv (multiBlockFlatIndex (k) ⟨(β), (l)⟩) (evalBlockHigherPoly α P) = 0 := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [c.2.1 β hβα l]
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp =>
    have hne : (multiBlockFlatIndex (k) ⟨(α), (j.1)⟩) ≠ (multiBlockFlatIndex (k) ⟨(β), (l)⟩) := fun
        h ↦
      hβα (congrArg Sigma.fst ((multiBlockFlatIndex k).injective h)).symm
    simp [hp, (coordDeriv _).leibniz, coordDeriv_coordFun_of_ne U hne]

private def sliceBlockPlanarHom (x₀ : U) (α : Fin r) :
    blockPlanarSubalgebra r k U α →+* planarSubalgebra (k α) (multiBlockSliceOpen k U x₀ α) where
  toFun c := ⟨c.1.comp (multiBlockSliceMap k U x₀ α),
    mem_planarSubalgebra.2 ((isPlanarSmoothFun_iff _).2 fun l hl ↦ by
      ext y; rw [coordDeriv_comp_multiBlockSliceMap, c.2.2 l hl]; rfl)⟩
  map_one' := Subtype.ext (by ext y; rfl)
  map_mul' _ _ := Subtype.ext (by ext y; rfl)
  map_zero' := Subtype.ext (by ext y; rfl)
  map_add' _ _ := Subtype.ext (by ext y; rfl)

/-- Injectivity of `evalBlockHigherPoly α` on any open set `U`. -/
theorem evalBlockHigherPoly_injective (α : Fin r) :
    Function.Injective (evalBlockHigherPoly (r := r) (k := k) (U := U) α) := by
  suffices h0 : ∀ P, evalBlockHigherPoly α P = 0 → P = 0 from
    fun P Q hPQ ↦ sub_eq_zero.1 (h0 (P - Q) (by rw [evalBlockHigherPoly_sub, hPQ, sub_self]))
  intro P hP
  have hcomp (x₀ : U) (Q : MvPolynomial ({i : Fin (k α) // 2 ≤ i.1}) (blockPlanarSubalgebra r k U
      α)) :
      evalHigherPoly (MvPolynomial.map (sliceBlockPlanarHom x₀ α) Q) =
        (evalBlockHigherPoly α Q).comp (multiBlockSliceMap k U x₀ α) := by
    induction Q using MvPolynomial.induction_on with
    | C c => rw [MvPolynomial.map_C, evalHigherPoly_C, evalBlockHigherPoly_C]; rfl
    | add p q hp hq =>
      rw [RingHom.map_add, evalBlockHigherPoly_add, evalHigherPoly_def, map_add,
        ← evalHigherPoly_def, ← evalHigherPoly_def, hp, hq]
      rfl
    | mul_X p j hp =>
      rw [RingHom.map_mul, MvPolynomial.map_X, evalBlockHigherPoly_mul, evalBlockHigherPoly_X,
        evalHigherPoly_def, map_mul, ← evalHigherPoly_def, ← evalHigherPoly_def,
        evalHigherPoly_X, hp]
      ext y; simp [coordFun_apply, coe_multiBlockSliceMap_apply]
  ext μ : 1
  rw [show (0 : MvPolynomial ({i : Fin (k α) // 2 ≤ i.1}) (blockPlanarSubalgebra r k U α)).coeff μ =
      0 from by
    rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]]
  apply Subtype.ext; ext x₀
  have hzero : MvPolynomial.map (sliceBlockPlanarHom x₀ α) P = 0 :=
    evalHigherPoly_injective (by
      rw [hcomp x₀ P, hP, evalHigherPoly_def]
      change ContMDiffMap.comp 0 (multiBlockSliceMap k U x₀ α) =
        MvPolynomial.aeval (σ := ({i : Fin (k α) // 2 ≤ i.1}))
          (fun i : ({i : Fin (k α) // 2 ≤ i.1}) ↦ coordFun (multiBlockSliceOpen k U x₀ α) i.1) 0
      rw [map_zero]; ext y; rfl)
  have hcoeff := congrArg (fun Q ↦ (Q.coeff μ).1 (multiBlockSliceBasepoint k U x₀ α)) hzero
  rw [MvPolynomial.coeff_map, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hcoeff
  change (P.coeff μ).1 (multiBlockSliceMap k U x₀ α (multiBlockSliceBasepoint k U x₀ α)) = 0
    at hcoeff
  rw [multiBlockSliceMap_basepoint] at hcoeff
  rw [hcoeff, Subalgebra.coe_zero, ContMDiffMap.coe_zero, Pi.zero_apply]

/-- Smooth functions representable as polynomials in higher block-`α` coordinates `≤ m` over
`blockPlanarSubalgebra r k U α`. -/
def IsBlockPlanarCoeffPoly (α : Fin r) (m : ℕ) (F : (C^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k)
    α)))), (U); ℝ⟯)) : Prop :=
  ∃ P : MvPolynomial ({i : Fin (k α) // 2 ≤ i.1}) (blockPlanarSubalgebra r k U α),
    (∀ j ∈ P.vars, j.1.1 ≤ m) ∧ F = evalBlockHigherPoly α P

/-- Smooth functions representable as zero-constant-term polynomials in higher block-`α`
coordinates `≤ m` over `blockPlanarSubalgebra r k U α`. -/
def IsBlockHomogPlanarPoly (α : Fin r) (m : ℕ) (F : (C^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k)
    α)))), (U); ℝ⟯)) : Prop :=
  ∃ P : MvPolynomial ({i : Fin (k α) // 2 ≤ i.1}) (blockPlanarSubalgebra r k U α),
    (∀ j ∈ P.vars, j.1.1 ≤ m) ∧ MvPolynomial.constantCoeff P = 0 ∧
      F = evalBlockHigherPoly α P

/-- Monotonicity of `IsBlockPlanarCoeffPoly` in the variable bound `m`. -/
theorem IsBlockPlanarCoeffPoly.mono {α : Fin r} {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) {F : (C^∞⟮(𝓘(ℝ,
    EuclideanSpace ℝ (Fin (∑ α, (k) α)))), (U); ℝ⟯)}
    (h : IsBlockPlanarCoeffPoly α m₁ F) : IsBlockPlanarCoeffPoly α m₂ F :=
  let ⟨P, hvars, hF⟩ := h; ⟨P, fun j hj ↦ (hvars j hj).trans hm, hF⟩

/-- Adding a block-`α` planar function to `IsBlockHomogPlanarPoly α m` yields
`IsBlockPlanarCoeffPoly α m`. -/
theorem isBlockPlanarCoeffPoly_of_homog_add_planar {α : Fin r} {m : ℕ} {P C : (C^∞⟮(𝓘(ℝ,
    EuclideanSpace ℝ (Fin (∑ α, (k) α)))), (U); ℝ⟯)}
    (hP : IsBlockHomogPlanarPoly α m P) (hC : IsBlockPlanarSmoothFun α C) :
    IsBlockPlanarCoeffPoly α m (P + C) := by
  rcases hP with ⟨p, hvars, _, rfl⟩
  refine ⟨p + MvPolynomial.C ⟨C, hC⟩, fun j hj ↦ ?_, by simp⟩
  have hsub := MvPolynomial.vars_add_subset p (MvPolynomial.C ⟨C, hC⟩) hj
  rw [MvPolynomial.vars_C, Finset.union_empty] at hsub; exact hvars j hsub

/-- Uniqueness of `F = P + f` with `IsBlockHomogPlanarPoly α m P` and
`IsBlockPlanarSmoothFun α f`. -/
theorem eq_of_isBlockHomogPlanarPoly_add_isBlockPlanarSmoothFun {α : Fin r} {m : ℕ}
    {P₁ f₁ P₂ f₂ : (C^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α)))), (U); ℝ⟯)} (hP₁ :
        IsBlockHomogPlanarPoly α m P₁)
    (hf₁ : IsBlockPlanarSmoothFun α f₁) (hP₂ : IsBlockHomogPlanarPoly α m P₂)
    (hf₂ : IsBlockPlanarSmoothFun α f₂) (heq : P₁ + f₁ = P₂ + f₂) : P₁ = P₂ ∧ f₁ = f₂ := by
  rcases hP₁ with ⟨p₁, _, hc₁, rfl⟩; rcases hP₂ with ⟨p₂, _, hc₂, rfl⟩
  have hinj : p₁ + MvPolynomial.C ⟨f₁, hf₁⟩ = p₂ + MvPolynomial.C ⟨f₂, hf₂⟩ :=
    evalBlockHigherPoly_injective α (by simpa using heq)
  have hconst := congrArg MvPolynomial.constantCoeff hinj
  rw [RingHom.map_add, RingHom.map_add, hc₁, hc₂, MvPolynomial.constantCoeff_C,
    MvPolynomial.constantCoeff_C, zero_add, zero_add] at hconst
  have hf : f₁ = f₂ := congrArg Subtype.val hconst
  exact ⟨by subst hf; exact add_right_cancel heq, hf⟩

private theorem eq_of_isBlockHomogPlanarPoly_and_coordDeriv_eq {α : Fin r} {m : ℕ}
    {P₁ P₂ : (C^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α)))), (U); ℝ⟯)} (h₁ :
        IsBlockHomogPlanarPoly α m P₁) (h₂ : IsBlockHomogPlanarPoly α m P₂)
    (hd : ∀ r : ({i : Fin (k α) // 2 ≤ i.1}), coordDeriv (multiBlockFlatIndex (k) ⟨(α), (r.1)⟩) P₁ =
        coordDeriv (multiBlockFlatIndex (k) ⟨(α), (r.1)⟩) P₂) :
    P₁ = P₂ := by
  rcases h₁ with ⟨p₁, -, hc₁, rfl⟩; rcases h₂ with ⟨p₂, -, hc₂, rfl⟩
  refine congrArg (evalBlockHigherPoly α) (mbEq_of_constantCoeff_and_pderiv_eq (hc₁.trans hc₂.symm)
    fun r ↦ evalBlockHigherPoly_injective α ?_)
  rw [← coordDeriv_evalBlockHigherPoly_ge_two, ← coordDeriv_evalBlockHigherPoly_ge_two, hd r]

end BlockPlanarPolynomials

/-! ### 3. Proposition 3.3 Forward Polynomial Structure and Remark 3.4 Constructive Converse -/

section MultiBlockPolynomialTheorems

variable {r : ℕ} {k : Fin r → ℕ} {U : Opens ((EuclideanSpace ℝ (Fin (∑ α : Fin r, k α))))}

/-- Two-parameter partial-polynomial decomposition inside block `α` for any solution `X` of
`IsMultiBlockAtlas X`. -/
theorem multiBlockAtlas_partial_poly_decomp {X : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))));
    (EuclideanSpace ℝ (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k)
    α))))) : (U) → Type _)⟯)} (hX : IsMultiBlockAtlas X)
    (α : Fin r) (m : Fin (k α)) (hm : 2 ≤ m.1) {k_step : ℕ} (hk2 : 2 ≤ k_step)
    (hkm : k_step ≤ m.1) :
    ∃ P C : (C^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α)))), (U); ℝ⟯), IsBlockHomogPlanarPoly α m.1
        P ∧
      (∀ β : Fin r, β ≠ α → ∀ l : Fin (k β), coordDeriv (multiBlockFlatIndex (k) ⟨(β), (l)⟩) C = 0)
          ∧
      (∀ l : Fin (k α), m.1 + 1 - k_step < l.1 → coordDeriv (multiBlockFlatIndex (k) ⟨(α), (l)⟩) C =
          0) ∧
      compFun X (multiBlockFlatIndex (k) ⟨(α), (m)⟩) = P + C := by
  let MP := MvPolynomial ({i : Fin (k α) // 2 ≤ i.1}) (blockPlanarSubalgebra r k U α)
  have hmain : ∀ (M : ℕ) (hMn : M < k α), 2 ≤ M → ∀ k_s : ℕ, 1 ≤ k_s → k_s ≤ M →
      ∃ P C : (C^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α)))), (U); ℝ⟯), IsBlockHomogPlanarPoly α M
          P ∧
        (∀ β : Fin r, β ≠ α → ∀ l : Fin (k β), coordDeriv (multiBlockFlatIndex (k) ⟨(β), (l)⟩) C =
            0) ∧
        (∀ l : Fin (k α), M + 1 - k_s < l.1 → coordDeriv (multiBlockFlatIndex (k) ⟨(α), (l)⟩) C = 0)
            ∧
        compFun X (multiBlockFlatIndex (k) ⟨(α), (⟨M, hMn⟩)⟩) = P + C := by
    intro M; induction M using Nat.strongRecOn with | ind M ihM => ?_
    intro hMn hM2
    have hprev (s : ℕ) (hs : s < M) :
        IsBlockPlanarCoeffPoly α s (compFun X (multiBlockFlatIndex (k) ⟨(α), (⟨s, by omega⟩)⟩)) :=
            by
      by_cases hs2 : 2 ≤ s
      · obtain ⟨P, C, hP, hCne, hC, heq⟩ := ihM s hs (by omega) hs2 s (by omega) le_rfl
        exact heq ▸ isBlockPlanarCoeffPoly_of_homog_add_planar hP ⟨hCne, fun l hl ↦ hC l (by omega)⟩
      · let c : blockPlanarSubalgebra r k U α :=
          ⟨compFun X (multiBlockFlatIndex (k) ⟨(α), (⟨s, by omega⟩)⟩), fun β hβα l ↦
              hX.coordDeriv_eq_zero_of_ne _ l hβα,
            fun l hl ↦ hX.coordDeriv_eq_zero_of_lt α (by dsimp; omega)⟩
        exact ⟨MvPolynomial.C c, by simp, (evalBlockHigherPoly_C α c).symm⟩
    intro k_s hk1; induction k_s, hk1 using Nat.le_induction with
    | base =>
      exact fun _ ↦ ⟨0, compFun X (multiBlockFlatIndex (k) ⟨(α), (⟨M, hMn⟩)⟩),
        ⟨0, by simp, map_zero _, (evalBlockHigherPoly_zero α).symm⟩,
        fun β hβα l ↦ hX.coordDeriv_eq_zero_of_ne _ l hβα,
        fun l hl ↦ hX.coordDeriv_eq_zero_of_lt α (by dsimp; omega), (zero_add _).symm⟩
    | succ k_s hk1 ihk =>
      intro hk1M
      obtain ⟨_, C_prev, ⟨p_prev, hp_vars, hp_const, rfl⟩, hCne, hC_prev, hXC⟩ := ihk (by omega)
      let r_nat : ℕ := M + 1 - k_s
      let rVar : ({i : Fin (k α) // 2 ≤ i.1}) := ⟨⟨r_nat, by omega⟩, by dsimp [r_nat]; omega⟩
      obtain ⟨A₁, hA₁_vars, hA₁_eq⟩ := (hprev k_s (by omega)).mono (show k_s ≤ M by omega)
      obtain ⟨A₀, hA₀_vars, hA₀_eq⟩ := (hprev (k_s - 1) (by omega)).mono (show k_s - 1 ≤ M by omega)
      let q : MP := (r_nat : ℝ) • blockPlanarPolyDeriv α ⟨1, by omega⟩ A₁ +
        (1 - (r_nat : ℝ)) • blockPlanarPolyDeriv α ⟨0, by omega⟩ A₀ +
        (-1 : ℝ) • MvPolynomial.pderiv rVar p_prev
      have hq_vars : ∀ j ∈ q.vars, j.1.1 ≤ M := fun j hj ↦ by
        rcases Finset.mem_union.1 (MvPolynomial.vars_add_subset _ _ hj) with h₁ | h₂
        · rcases Finset.mem_union.1 (MvPolynomial.vars_add_subset _ _ h₁) with hA | hB
          · exact hA₁_vars j (mbVars_cd_sub _ _ (mbVars_smul_sub _ _ hA))
          · exact hA₀_vars j (mbVars_cd_sub _ _ (mbVars_smul_sub _ _ hB))
        · exact hp_vars j (mbVars_pderiv_subset rVar p_prev (mbVars_smul_sub _ _ h₂))
      have hCr_eq : coordDeriv (multiBlockFlatIndex (k) ⟨(α), (rVar.1)⟩) C_prev =
          evalBlockHigherPoly α q := by
        have hAt := ((isMultiBlockAtlas_iff X).1 hX α ⟨M, hMn⟩ α rVar.1).trans <|
          by rw [multiBlockAtlasRHS_same, ite_eq_left (by dsimp [rVar, r_nat]; omega),
               dite_eq_left ⟨by omega, by dsimp [rVar, r_nat]; omega⟩]
        rw [show C_prev = compFun X (multiBlockFlatIndex (k) ⟨(α), (⟨M, hMn⟩)⟩) -
            evalBlockHigherPoly α p_prev by
            rw [hXC, add_sub_cancel_left], map_sub, hAt, coordDeriv_evalBlockHigherPoly_ge_two,
          show (⟨M - rVar.1.1 + 1, by omega⟩ : Fin (k α)) = ⟨k_s, by omega⟩ from
            Fin.ext (by dsimp [rVar, r_nat]; omega),
          show (⟨M - rVar.1.1, by omega⟩ : Fin (k α)) = ⟨k_s - 1, by omega⟩ from
            Fin.ext (by dsimp [rVar, r_nat]; omega),
          hA₁_eq, hA₀_eq, coordDeriv_evalBlockHigherPoly_lt_two (by dsimp; omega),
          coordDeriv_evalBlockHigherPoly_lt_two (by dsimp; omega)]
        simp only [q, rVar, evalBlockHigherPoly_add, evalBlockHigherPoly_smul]
        rw [sub_eq_add_neg, sub_eq_add_neg, ← neg_smul, neg_sub, ← neg_one_smul ℝ]
      have hq_pd : ∀ l : ({i : Fin (k α) // 2 ≤ i.1}), r_nat < l.1.1 → MvPolynomial.pderiv l q = 0
          := fun l hlr ↦
        evalBlockHigherPoly_injective α <| by
          rw [evalBlockHigherPoly_zero, ← coordDeriv_evalBlockHigherPoly_ge_two, ← hCr_eq,
            coordDeriv_comm, hC_prev l.1 hlr, map_zero]
      let Q_poly := mbPolyAntideriv rVar q
      refine ⟨evalBlockHigherPoly α (p_prev + Q_poly), C_prev - evalBlockHigherPoly α Q_poly,
        ⟨p_prev + Q_poly, ?_, ?_, rfl⟩, ?_, ?_, ?_⟩
      · intro j hj; rcases Finset.mem_union.1 (MvPolynomial.vars_add_subset _ _ hj) with hp | hQ
        · exact hp_vars j hp
        · rcases Finset.mem_insert.1 (mbVars_polyAntideriv_subset rVar q hQ) with rfl | hqj
          · dsimp [rVar, r_nat]; omega
          · exact hq_vars j hqj
      · rw [RingHom.map_add, hp_const, mbConstantCoeff_polyAntideriv, add_zero]
      · intro β hβα l
        rw [map_sub, hCne β hβα l, coordDeriv_evalBlockHigherPoly_ne_block hβα l Q_poly, sub_zero]
      · intro l hl; rw [map_sub]; by_cases hlr : l.1 = r_nat
        · rw [show l = rVar.1 from Fin.ext hlr, hCr_eq, coordDeriv_evalBlockHigherPoly_ge_two,
            mbPderiv_polyAntideriv_self, sub_self]
        · have hgt : r_nat < l.1 := by dsimp [r_nat] at hlr ⊢; omega
          let lVar : ({i : Fin (k α) // 2 ≤ i.1}) := ⟨l, by omega⟩
          rw [hC_prev l hgt]; change 0 - coordDeriv (multiBlockFlatIndex (k) ⟨(α), (lVar.1)⟩) _ = 0
          rw [coordDeriv_evalBlockHigherPoly_ge_two, mbPderiv_polyAntideriv_eq_zero
            (fun h ↦ hlr (congrArg (fun v ↦ v.1.1) h)) (hq_pd lVar hgt),
            evalBlockHigherPoly_zero, sub_zero]
      · rw [evalBlockHigherPoly_add, add_assoc, add_sub_cancel, hXC]
  exact hmain m.1 m.2 hm k_step (by omega) hkm

/-- For every block `α : Fin r` of a multi-block weak-eventual identity `E`, `E^{0(α)}` depends
only on `u^{0(α)}`, `E^{1(α)}` depends only on `(u^{0(α)}, u^{1(α)})`, and for `2 ≤ m.1`, `E^{m(α)}`
decomposes uniquely as `P + f_m` where `P` is a zero-constant-term polynomial in
`{u^{i(α)}}_{2 ≤ i ≤ m}` with block-`α` planar coefficients and `f_m` depends only on
`(u^{0(α)}, u^{1(α)})`. -/
theorem multiBlock_eventualIdentity_poly_decomp {E : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k)
    α)))); (EuclideanSpace ℝ (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α,
    (k) α))))) : (U) → Type _)⟯)}
    (hE : (multiBlockFManifold k U).IsPseudoeventualIdentity (multiBlockUnit k U) E)
    (α : Fin r) :
    (∀ h0 : 0 < k α, IsBlockOneVarSmoothFun α (compFun E (multiBlockFlatIndex (k) ⟨(α), (⟨0,
        h0⟩)⟩))) ∧
      (∀ h2 : 1 < k α, IsBlockPlanarSmoothFun α (compFun E (multiBlockFlatIndex (k) ⟨(α), (⟨1,
          h2⟩)⟩))) ∧
      ∀ m : Fin (k α), 2 ≤ m.1 → ∃! q : (C^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α)))), (U); ℝ⟯) ×
          (C^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α)))), (U); ℝ⟯),
        IsBlockHomogPlanarPoly α m.1 q.1 ∧ IsBlockPlanarSmoothFun α q.2 ∧
          compFun E (multiBlockFlatIndex (k) ⟨(α), (m)⟩) = q.1 + q.2 := by
  have hAtlas : IsMultiBlockAtlas E := (multiBlock_isPseudoeventualIdentity_iff_atlas k U E).1 hE
  refine ⟨fun h0 ↦ ⟨fun β hβα l ↦ hAtlas.coordDeriv_eq_zero_of_ne _ l hβα,
      fun l hl ↦ hAtlas.coordDeriv_eq_zero_of_lt α (by dsimp; omega)⟩,
    fun h2 ↦ ⟨fun β hβα l ↦ hAtlas.coordDeriv_eq_zero_of_ne _ l hβα,
      fun l hl ↦ hAtlas.coordDeriv_eq_zero_of_lt α (by dsimp; omega)⟩, fun m hm ↦ ?_⟩
  obtain ⟨P, C, hP, hCne, hC, heq⟩ := multiBlockAtlas_partial_poly_decomp hAtlas α m hm hm le_rfl
  have hCp : IsBlockPlanarSmoothFun α C := ⟨hCne, fun l hl ↦ hC l (by omega)⟩
  refine ⟨(P, C), ⟨hP, hCp, heq⟩, fun ⟨P', C'⟩ ⟨hP', hC', heq'⟩ ↦ ?_⟩
  obtain ⟨rfl, rfl⟩ := eq_of_isBlockHomogPlanarPoly_add_isBlockPlanarSmoothFun hP' hC' hP hCp
    (heq'.symm.trans heq)
  rfl

private def blockPlanarDerivAt (α : Fin r) (idx : ℕ) :
    Derivation ℝ (blockPlanarSubalgebra r k U α) (blockPlanarSubalgebra r k U α) :=
  let _ : Module ℝ (blockPlanarSubalgebra r k U α) := Algebra.toModule
  if h : idx < k α then blockPlanarDeriv (U := U) α ⟨idx, h⟩ else 0

private theorem blockPlanarDerivAt_comm (α : Fin r) (a b : ℕ)
    (c : blockPlanarSubalgebra r k U α) :
    blockPlanarDerivAt (U := U) α a (blockPlanarDerivAt (U := U) α b c) =
      blockPlanarDerivAt (U := U) α b (blockPlanarDerivAt (U := U) α a c) := by
  dsimp only [blockPlanarDerivAt]; split_ifs with ha hb hb <;> first | simp |
    exact blockPlanarDeriv_comm α ⟨a, ha⟩ ⟨b, hb⟩ c

/-- Polynomial in higher block-`α` coordinates recursively generated from block-`α` planar
seeds `f α`. -/
def multiBlockSeedPoly (f : ∀ α : Fin r, Fin (k α) → blockPlanarSubalgebra r k U α)
    (α : Fin r) (m : Fin (k α)) : MvPolynomial ({i : Fin (k α) // 2 ≤ i.1}) (blockPlanarSubalgebra r
        k U α) :=
  mbSeedPolyAux (blockPlanarDerivAt α 0) (blockPlanarDerivAt α 1) (f α) m.1 m.2

/-- Constant term of `multiBlockSeedPoly f α m` equals `f α m`. -/
@[simp] theorem constantCoeff_multiBlockSeedPoly
    (f : ∀ α : Fin r, Fin (k α) → blockPlanarSubalgebra r k U α) (α : Fin r) (m : Fin (k α)) :
    MvPolynomial.constantCoeff (multiBlockSeedPoly f α m) = f α m :=
  mbConstantCoeff_seedPolyAux _ _ (f α) m.1 m.2

/-- Every variable appearing in `multiBlockSeedPoly f α m` has intra-block index `≤ m`. -/
theorem vars_multiBlockSeedPoly_le
    (f : ∀ α : Fin r, Fin (k α) → blockPlanarSubalgebra r k U α) (α : Fin r) (m : Fin (k α)) :
    ∀ j ∈ (multiBlockSeedPoly f α m).vars, j.1.1 ≤ m.1 :=
  mbVars_seedPolyAux_le _ _ (f α) m.1 m.2

/-- Smooth multi-block vector field constructed from `r` one-variable block seeds
`{f α ⟨0, _⟩}` and `n - r` two-variable block seeds `{f α m}_{1 ≤ m}`. -/
def multiBlockFromPlanarSeeds (f : ∀ α : Fin r, Fin (k α) → blockPlanarSubalgebra r k U α) :
    (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α)))); (EuclideanSpace ℝ (Fin (∑ α, (k) α))),
        (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))))) : (U) → Type _)⟯) :=
  ∑ α : Fin r, ∑ m : Fin (k α),
    evalBlockHigherPoly α (multiBlockSeedPoly f α m) • coordField U (multiBlockFlatIndex (k) ⟨(α),
        (m)⟩)

/-- Component formula for `multiBlockFromPlanarSeeds f`. -/
@[simp] theorem compFun_multiBlockFromPlanarSeeds
    (f : ∀ α : Fin r, Fin (k α) → blockPlanarSubalgebra r k U α) (α : Fin r) (m : Fin (k α)) :
    compFun (multiBlockFromPlanarSeeds f) (multiBlockFlatIndex (k) ⟨(α), (m)⟩) =
      evalBlockHigherPoly α (multiBlockSeedPoly f α m) := by
  dsimp only [multiBlockFromPlanarSeeds]; rw [compFun_sum]
  refine (Finset.sum_eq_single α (fun β _ hβα ↦ by
      rw [compFun_sum]; exact Finset.sum_eq_zero fun j _ ↦ by
        rw [compFun_smul, compFun_coordField_of_ne U
          (fun h ↦ hβα (congrArg Sigma.fst ((multiBlockFlatIndex k).injective h)).symm), mul_zero])
    (fun hα ↦ absurd (Finset.mem_univ α) hα)).trans ?_
  rw [compFun_sum]
  exact (Finset.sum_eq_single m
    (fun j _ hjm ↦ by
      have hne : (multiBlockFlatIndex (k) ⟨(α), (j)⟩) ≠ (multiBlockFlatIndex (k) ⟨(α), (m)⟩) := fun
          h ↦
        hjm (eq_of_heq (Sigma.ext_iff.1 ((multiBlockFlatIndex k).injective h)).2)
      rw [compFun_smul, compFun_coordField_of_ne U hne.symm, mul_zero])
    (fun hm ↦ absurd (Finset.mem_univ m) hm)).trans (by simp)

/-- First two components (`m < 2`) of block `α` in `multiBlockFromPlanarSeeds f` equal
`(f α m).1`. -/
theorem compFun_multiBlockFromPlanarSeeds_lt_two
    (f : ∀ α : Fin r, Fin (k α) → blockPlanarSubalgebra r k U α) (α : Fin r) {m : Fin (k α)}
    (hm : m.1 < 2) : compFun (multiBlockFromPlanarSeeds f) (multiBlockFlatIndex (k) ⟨(α), (m)⟩) = (f
        α m).1 := by
  rw [compFun_multiBlockFromPlanarSeeds, multiBlockSeedPoly, mbSeedPolyAux.eq_def, dite_eq_left hm,
    evalBlockHigherPoly_C]

/-- Subtracting `(f α m).1` from `compFun (multiBlockFromPlanarSeeds f) (mbF k α m)` yields an
`IsBlockHomogPlanarPoly α m.1` function. -/
theorem compFun_multiBlockFromPlanarSeeds_decomp
    (f : ∀ α : Fin r, Fin (k α) → blockPlanarSubalgebra r k U α) (α : Fin r) (m : Fin (k α)) :
    IsBlockHomogPlanarPoly α m.1
      (compFun (multiBlockFromPlanarSeeds f) (multiBlockFlatIndex (k) ⟨(α), (m)⟩) - (f α m).1) := by
  refine ⟨multiBlockSeedPoly f α m + MvPolynomial.C (-f α m), fun j hj ↦ ?_, ?_, ?_⟩
  · rcases Finset.mem_union.1 (MvPolynomial.vars_add_subset _ _ hj) with hP | hC
    · exact vars_multiBlockSeedPoly_le f α m j hP
    · rw [MvPolynomial.vars_C] at hC; exact absurd hC (Finset.notMem_empty j)
  · rw [RingHom.map_add, constantCoeff_multiBlockSeedPoly, MvPolynomial.constantCoeff_C,
      add_neg_cancel]
  · rw [compFun_multiBlockFromPlanarSeeds, evalBlockHigherPoly_add, evalBlockHigherPoly_C,
      Subalgebra.coe_neg, sub_eq_add_neg]

/-- Whenever each `f α ⟨0, _⟩` is independent of `u^{1(α)}`, `multiBlockFromPlanarSeeds f` satisfies
`IsMultiBlockAtlas`. -/
theorem multiBlockFromPlanarSeeds_isMultiBlockAtlas
    (f : ∀ α : Fin r, Fin (k α) → blockPlanarSubalgebra r k U α)
    (hf0 : ∀ (α : Fin r) (h0 : 0 < k α) (h1 : 1 < k α),
      coordDeriv (multiBlockFlatIndex (k) ⟨(α), (⟨1, h1⟩)⟩) (f α ⟨0, h0⟩).1 = 0) :
    IsMultiBlockAtlas (multiBlockFromPlanarSeeds f) := by
  rw [isMultiBlockAtlas_iff]; intro α m β l; by_cases hβα : β = α
  · subst hβα; rw [multiBlockAtlasRHS_same, compFun_multiBlockFromPlanarSeeds]
    have hm_lt := m.2; have hl_lt := l.2
    have hk0 : 0 < k β := lt_of_le_of_lt (Nat.zero_le _) hl_lt
    have hf0' : ∀ h0 : 0 < k β, blockPlanarDerivAt (U := U) β 1 (f β ⟨0, h0⟩) = 0 := fun h0 ↦ by
      dsimp only [blockPlanarDerivAt]; split_ifs with h1
      · exact Subtype.ext (by rw [coe_blockPlanarDeriv_apply]; exact hf0 β h0 h1)
      · rfl
    by_cases hl0 : l.1 = 0
    · rw [ite_eq_left (by omega)]
      have hl' : l = ⟨0, hk0⟩ := Fin.ext hl0
      have hm' : (⟨m.1 - l.1, by omega⟩ : Fin (k β)) = m := Fin.ext (by simp [hl0])
      have hsub : ((l.1 : ℝ) - 1) = -1 := by rw [hl0]; norm_num
      have hl_cast : (l.1 : ℝ) = 0 := by rw [hl0]; simp
      rw [hsub, neg_one_smul, sub_neg_eq_add, hl_cast]
      split_ifs
      · rw [zero_smul, zero_add, hm', compFun_multiBlockFromPlanarSeeds, hl']
      · rw [zero_add, hm', compFun_multiBlockFromPlanarSeeds, hl']
    · by_cases hl1 : l.1 = 1
      · have hk1 : 1 < k β := by omega
        by_cases hm0 : m.1 = 0
        · rw [ite_eq_right (by omega)]
          have eq1 : m = ⟨0, hk0⟩ := Fin.ext hm0
          have eq2 : l = ⟨1, hk1⟩ := Fin.ext hl1
          rw [eq1, eq2, ← compFun_multiBlockFromPlanarSeeds,
            compFun_multiBlockFromPlanarSeeds_lt_two f β (by dsimp; omega)]
          exact hf0 β _ _
        · have hlt' : m.1 - l.1 + 1 < k β := by have := hm_lt; omega
          rw [ite_eq_left (by omega), dite_eq_left ⟨hk1, hlt'⟩]
          have hsub : ((l.1 : ℝ) - 1) = 0 := by rw [hl1]; norm_num
          have hl_cast : (l.1 : ℝ) = 1 := by rw [hl1]; simp
          have eq2 : (⟨m.1 - l.1 + 1, hlt'⟩ : Fin (k β)) = m := Fin.ext (by dsimp; omega)
          rw [hsub, zero_smul, sub_zero, hl_cast, one_smul, eq2,
            compFun_multiBlockFromPlanarSeeds]
          exact congrArg (fun j ↦ coordDeriv (multiBlockFlatIndex (k) ⟨(β), (j)⟩) _) (Fin.ext hl1)
      · have hl2 : 2 ≤ l.1 := by omega
        let rVar : ({i : Fin (k β) // 2 ≤ i.1}) := ⟨l, hl2⟩
        have hpd := congrArg (evalBlockHigherPoly (U := U) β)
          (mbSeedPolyAux_pderiv (blockPlanarDerivAt_comm β 0 1) (f β) hf0' m.1 m.2 rVar)
        rw [← coordDeriv_evalBlockHigherPoly_ge_two β rVar] at hpd
        dsimp only [rVar] at hpd; dsimp only [multiBlockSeedPoly]; rw [hpd]
        by_cases hlm : l.1 ≤ m.1
        · have hd1 : blockPlanarDerivAt (U := U) β 1 = blockPlanarDeriv β ⟨1, by omega⟩ :=
            dite_eq_left (by omega)
          have hd0 : blockPlanarDerivAt (U := U) β 0 = blockPlanarDeriv β ⟨0, by omega⟩ :=
            dite_eq_left (by omega)
          rw [dite_eq_left hlm, ite_eq_left hlm, dite_eq_left ⟨by omega, by omega⟩]
          simp only [compFun_multiBlockFromPlanarSeeds, multiBlockSeedPoly]
          rw [hd1, hd0, evalBlockHigherPoly_add, evalBlockHigherPoly_smul,
            evalBlockHigherPoly_smul, ← blockPlanarPolyDeriv, ← blockPlanarPolyDeriv,
            ← coordDeriv_evalBlockHigherPoly_lt_two (by simp),
            ← coordDeriv_evalBlockHigherPoly_lt_two (by simp)]
          conv_rhs => rw [sub_eq_add_neg, ← neg_smul, neg_sub]
        · rw [dite_eq_right hlm, ite_eq_right hlm, evalBlockHigherPoly_zero]
  · rw [multiBlockAtlasRHS_of_ne _ _ _ hβα, compFun_multiBlockFromPlanarSeeds]
    exact coordDeriv_evalBlockHigherPoly_ne_block hβα l _

/-- `multiBlockFromPlanarSeeds f` is a multi-block pseudoeventual identity whenever each
`∂_{α,1} (f α 0) = 0`. -/
theorem multiBlockFromPlanarSeeds_isPseudoeventualIdentity
    (f : ∀ α : Fin r, Fin (k α) → blockPlanarSubalgebra r k U α)
    (hf0 : ∀ (α : Fin r) (h0 : 0 < k α) (h1 : 1 < k α),
      coordDeriv (multiBlockFlatIndex (k) ⟨(α), (⟨1, h1⟩)⟩) (f α ⟨0, h0⟩).1 = 0) :
    (multiBlockFManifold k U).IsPseudoeventualIdentity (multiBlockUnit k U)
      (multiBlockFromPlanarSeeds f) :=
  (multiBlock_isPseudoeventualIdentity_iff_atlas k U _).2
    (multiBlockFromPlanarSeeds_isMultiBlockAtlas f hf0)

/-- `multiBlockFromPlanarSeeds f` is a multi-block eventual identity whenever each
`∂_{α,1} (f α 0) = 0` and each lead seed `f α ⟨0, _⟩` is nowhere vanishing. -/
theorem multiBlockFromPlanarSeeds_isEventualIdentity
    (f : ∀ α : Fin r, Fin (k α) → blockPlanarSubalgebra r k U α)
    (hf0 : ∀ (α : Fin r) (h0 : 0 < k α) (h1 : 1 < k α),
      coordDeriv (multiBlockFlatIndex (k) ⟨(α), (⟨1, h1⟩)⟩) (f α ⟨0, h0⟩).1 = 0)
    (hinv : ∀ (α : Fin r) (h0 : 0 < k α) (x : U), (f α ⟨0, h0⟩).1 x ≠ 0) :
    (multiBlockFManifold k U).IsEventualIdentity (multiBlockUnit k U)
      (multiBlockFromPlanarSeeds f) :=
  (multiBlock_isEventualIdentity_iff_atlas k U _).2
    ⟨multiBlockFromPlanarSeeds_isMultiBlockAtlas f hf0, fun α h0 x ↦ by
      rw [compFun_multiBlockFromPlanarSeeds_lt_two f α (by dsimp; omega)]; exact hinv α h0 x⟩

/-- Uniqueness of `multiBlockFromPlanarSeeds f` among all `IsMultiBlockAtlas` fields with planar
seeds `f`. -/
theorem eq_multiBlockFromPlanarSeeds_of_atlas {E : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k)
    α)))); (EuclideanSpace ℝ (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α,
    (k) α))))) : (U) → Type _)⟯)} (hE : IsMultiBlockAtlas E)
    (f : ∀ α : Fin r, Fin (k α) → blockPlanarSubalgebra r k U α)
    (hf_lt : ∀ (α : Fin r) (m : Fin (k α)), m.1 < 2 → compFun E (multiBlockFlatIndex (k) ⟨(α), (m)⟩)
        = (f α m).1)
    (hf_ge : ∀ (α : Fin r) (m : Fin (k α)), 2 ≤ m.1 →
      IsBlockHomogPlanarPoly α m.1 (compFun E (multiBlockFlatIndex (k) ⟨(α), (m)⟩) - (f α m).1)) :
    E = multiBlockFromPlanarSeeds f := by
  have hf0 : ∀ (α : Fin r) (h0 : 0 < k α) (h1 : 1 < k α),
      coordDeriv (multiBlockFlatIndex (k) ⟨(α), (⟨1, h1⟩)⟩) (f α ⟨0, h0⟩).1 = 0 := fun α h0 h1 ↦ by
    rw [← hf_lt α ⟨0, h0⟩ (by dsimp; omega)]; exact hE.coordDeriv_eq_zero_of_lt α (by dsimp; omega)
  have hS := multiBlockFromPlanarSeeds_isMultiBlockAtlas f hf0; rw [coordSection_ext_iff]
  intro p; obtain ⟨⟨α, m⟩, rfl⟩ := (multiBlockFlatIndex k).surjective p
  suffices hind : ∀ (s : ℕ) (hs : s < k α),
      compFun E (multiBlockFlatIndex (k) ⟨(α), (⟨s, hs⟩)⟩) =
        compFun (multiBlockFromPlanarSeeds f) (multiBlockFlatIndex (k) ⟨(α), (⟨s, hs⟩)⟩) from hind
            m.1 m.2
  intro s; induction s using Nat.strongRecOn with | ind s ih => ?_
  intro hs; by_cases hs2 : s < 2
  · rw [hf_lt α ⟨s, hs⟩ hs2, compFun_multiBlockFromPlanarSeeds_lt_two f α hs2]
  · refine sub_left_inj.1 (eq_of_isBlockHomogPlanarPoly_and_coordDeriv_eq
      (hf_ge α ⟨s, hs⟩ (Nat.le_of_not_lt hs2))
      (compFun_multiBlockFromPlanarSeeds_decomp f α ⟨s, hs⟩) fun q ↦ ?_)
    rw [map_sub, map_sub, (f α ⟨s, hs⟩).2.2 q.1 q.2, sub_zero, sub_zero]
    have hq2 := q.2; have hq_lt := q.1.2
    by_cases hqs : q.1.1 ≤ s
    · have hE_eq := ((isMultiBlockAtlas_iff E).1 hE α ⟨s, hs⟩ α q.1).trans <| by
        rw [multiBlockAtlasRHS_same, ite_eq_left hqs, dite_eq_left ⟨by omega, by omega⟩]
      have hS_eq := ((isMultiBlockAtlas_iff _).1 hS α ⟨s, hs⟩ α q.1).trans <| by
        rw [multiBlockAtlasRHS_same, ite_eq_left hqs, dite_eq_left ⟨by omega, by omega⟩]
      rw [hE_eq, hS_eq, ih (s - q.1.1 + 1) (by omega) (by omega),
        ih (s - q.1.1) (by omega) (by omega)]
    · rw [hE.coordDeriv_eq_zero_of_lt α (Nat.lt_of_not_le hqs),
        hS.coordDeriv_eq_zero_of_lt α (Nat.lt_of_not_le hqs)]

/-- When every Jordan block is positive (`∀ α, 0 < k α`), an eventual identity on `n = ∑ α, k α`
coordinates is determined by `r` one-variable functions and `n - r` two-variable functions. -/
theorem multiBlock_remark3_4_seed_count {r : ℕ} (k : Fin r → ℕ) (hk : ∀ α : Fin r, 0 < k α) :
    Fintype.card ((α : Fin r) × {i : Fin (k α) // i.1 = 0}) = r ∧
      Fintype.card ((α : Fin r) × {i : Fin (k α) // 1 ≤ i.1}) + r = ∑ α : Fin r, k α := by
  have h1 : ∀ α : Fin r, Fintype.card {i : Fin (k α) // i.1 = 0} = 1 := fun α ↦ by
    rw [Fintype.card_eq_one_iff]
    exact ⟨⟨⟨0, hk α⟩, rfl⟩, fun ⟨i, hi⟩ ↦ Subtype.ext (Fin.ext hi)⟩
  have h2 : ∀ α : Fin r, Fintype.card {i : Fin (k α) // 1 ≤ i.1} + 1 = k α := fun α ↦ by
    have hsplit : Fintype.card {i : Fin (k α) // i.1 = 0} +
        Fintype.card {i : Fin (k α) // 1 ≤ i.1} = Fintype.card (Fin (k α)) := by
      have heq : Fintype.card {i : Fin (k α) // i.1 = 0} =
          Fintype.card {i : Fin (k α) // ¬ (1 ≤ i.1)} :=
        Fintype.card_congr (Equiv.subtypeEquivRight fun i ↦ by omega)
      rw [heq, Fintype.card_subtype_compl, add_comm]
      exact Nat.add_sub_of_le (Fintype.card_subtype_le _)
    rw [h1 α, Fintype.card_fin, add_comm] at hsplit; exact hsplit
  refine ⟨by simp [Fintype.card_sigma, h1], ?_⟩
  simp only [Fintype.card_sigma]
  rw [show (∑ α : Fin r, Fintype.card {i : Fin (k α) // 1 ≤ i.1}) + r =
      ∑ α : Fin r, (Fintype.card {i : Fin (k α) // 1 ≤ i.1} + 1) by
    simp [Finset.sum_add_distrib]]
  exact Finset.sum_congr rfl fun α _ ↦ h2 α

end MultiBlockPolynomialTheorems

end Papers.arxiv_2407_06368
