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

public import PaperLib.RingTheory.Derivation.Polynomial
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.MvPolynomial.Variables
public import Papers.arxiv_2407_06368.SingleBlockAtlas
public import Papers.arxiv_2407_06368.SingleBlockDualAlgebra

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Module

/-!
# Polynomial Structure of Single-Block Eventual and Weak-Eventual Identities

Planar-coefficient polynomial algebra on `singleBlockFManifold n U`, open-set injectivity of
`evalHigherPoly`, the repaired `(m, k)` partial-polynomial decomposition, forward/converse
parametrization by planar seeds (`n = 5` closed forms), and a `4`D regular counterexample to
restricting `\hat{\mathcal{P}}_m` to `a_2`-jets under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2407_06368.IsPlanarSmoothFun`,
  `Papers.arxiv_2407_06368.planarSubalgebra`,
  `Papers.arxiv_2407_06368.evalHigherPoly`,
  `Papers.arxiv_2407_06368.evalHigherPoly_injective`: planar smooth subalgebra, higher-coordinate
  polynomial evaluation, and open-set injectivity.
* `Papers.arxiv_2407_06368.singleBlockAtlas_partial_poly_decomp`,
  `Papers.arxiv_2407_06368.singleBlock_eventualIdentity_poly_decomp`: repaired two-parameter
  partial-polynomial decomposition and unique forward polynomial decomposition.
* `Papers.arxiv_2407_06368.singleBlockFromPlanarSeeds`,
  `Papers.arxiv_2407_06368.singleBlockFromPlanarSeeds_isEventualIdentity`,
  `Papers.arxiv_2407_06368.eq_singleBlockFromPlanarSeeds_of_atlas`,
  `Papers.arxiv_2407_06368.compFun_singleBlockFromPlanarSeeds_dim5`: constructive planar-seed
  converse, atlas uniqueness, and explicit `n = 5` component formulas.
* `Papers.arxiv_2407_06368.planarJetSubalgebra`,
  `Papers.arxiv_2407_06368.IsA2DerivHigherPoly`,
  `Papers.arxiv_2407_06368.lemma2_11_a2_deriv_poly_counterexample`: `4`D regular
  counterexample to restricting `\hat{\mathcal{P}}_m` coefficients to `(u^1, u^2)`-jets of `a_2`.

## Source correspondence

* `main.tex` (`arXiv:2407.06368v1`):
  * Section 2.1 (lines 363–412): explicit `n ≤ 5` formulas and Proposition 2.4.
  * Section 2.3 (lines 780–861): Lemma 2.11.

## Formalization Notes

* Lemma 2.11 (`\label{ampolyder_claim}`, `main.tex:780–788, 853–857`):
  `lemma2_11_a2_deriv_poly_counterexample` disproves restricting `\hat{\mathcal{P}}_m` coefficients
  to `(u^1, u^2)`-jets of `a_2` in dimension `4`; `singleBlockAtlas_partial_poly_decomp` proves the
  sharp decomposition over the full planar subalgebra `planarSubalgebra n U`. See
  `README.md#formalization-notes`.
-/

public section
noncomputable section

namespace Papers.arxiv_2407_06368

open Bundle FiberBundle Manifold TauCeti TopologicalSpace
open PaperLib.Manifold PaperLib.Manifold.FManifold
open scoped ContDiff Topology

local notation "EuclFin" n:max => EuclideanSpace ℝ (Fin n)
local notation "IEuclFin" n:max => 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
local notation "VF(" n ", " U ")" =>
  Cₛ^∞⟮IEuclFin n; EuclFin n, (TangentSpace (IEuclFin n) : U → Type _)⟯
local notation "CF(" n ", " U ")" => C^∞⟮IEuclFin n, U; ℝ⟯

/-! ### 1. Formal Multivariate Polynomial Calculus over Commutative `ℝ`-Algebras -/
section AbstractPolyCalculus
open MvPolynomial
variable {σ R : Type*} [CommSemiring R]

private theorem vars_pderiv_subset (l : σ) (P : MvPolynomial σ R) : (pderiv l P).vars ⊆ P.vars :=
  fun k hk ↦ by
    classical
    obtain ⟨μ, hμ, hkμ⟩ := (mem_vars_iff_mem_support k).1 hk
    rw [mem_support_iff, coeff_pderiv] at hμ
    refine (mem_vars_iff_mem_support k).2 ⟨μ + Finsupp.single l 1, mem_support_iff.2 fun h0 ↦
      hμ (by rw [h0, zero_mul]), ?_⟩
    rw [Finsupp.mem_support_iff] at hkμ ⊢; rw [Finsupp.add_apply]; omega

variable [Algebra ℝ R]
private theorem mul_natSucc (k : ℕ) (a : R) : a * (↑k + 1 : R) = ((k : ℝ) + 1) • a := by
  rw [Algebra.smul_def, mul_comm, map_add, map_natCast, map_one]
private theorem vars_cd_sub (d : Derivation ℝ R R) (P : MvPolynomial σ R) :
    (coeffDerivation σ d P).vars ⊆ P.vars := fun k hk ↦
  let ⟨μ, hμ, hkμ⟩ := (mem_vars_iff_mem_support k).1 hk
  (mem_vars_iff_mem_support k).2 ⟨μ, mem_support_iff.2 fun h0 ↦
    mem_support_iff.1 hμ (by rw [coeff_coeffDerivation, h0, map_zero]), hkμ⟩
private theorem vars_smul_sub (c : ℝ) (P : MvPolynomial σ R) : (c • P).vars ⊆ P.vars :=
  fun k hk ↦ let ⟨μ, hμ, hkμ⟩ := (mem_vars_iff_mem_support k).1 hk
  (mem_vars_iff_mem_support k).2 ⟨μ, support_smul hμ, hkμ⟩
private theorem finsupp_sub_add_single {μ : σ →₀ ℕ} {r : σ} (h : μ r ≠ 0) :
    μ - Finsupp.single r 1 + Finsupp.single r 1 = μ := by
  classical
  ext k; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
  split_ifs <;> subst_vars <;> omega
private def polyAntideriv (r : σ) (q : MvPolynomial σ R) : MvPolynomial σ R :=
  ∑ μ ∈ q.support, monomial (μ + Finsupp.single r 1) (((μ r : ℝ) + 1)⁻¹ • q.coeff μ)
private theorem constantCoeff_polyAntideriv (r : σ) (q : MvPolynomial σ R) :
    constantCoeff (polyAntideriv r q) = 0 := by
  classical
  exact (map_sum _ _ _).trans <| Finset.sum_eq_zero fun μ _ ↦ by
    rw [constantCoeff_monomial, ite_eq_right]
    exact fun h ↦ by simpa using congrArg (fun ν : σ →₀ ℕ ↦ ν r) h
private theorem pderiv_polyAntideriv_self (r : σ) (q : MvPolynomial σ R) :
    pderiv r (polyAntideriv r q) = q := by
  classical
  rw [polyAntideriv, map_sum]; conv_rhs => rw [q.as_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_; rw [pderiv_monomial, add_tsub_cancel_right,
    Finsupp.add_apply, Finsupp.single_eq_same, Nat.cast_add, Nat.cast_one, mul_natSucc, smul_smul,
    mul_inv_cancel₀ (by positivity), one_smul]
private theorem pderiv_polyAntideriv_eq_zero {l r : σ} (hlr : l ≠ r)
    {q : MvPolynomial σ R} (hq : pderiv l q = 0) : pderiv l (polyAntideriv r q) = 0 := by
  classical
  rw [polyAntideriv, map_sum]; refine Finset.sum_eq_zero fun μ hμ ↦ ?_
  have hμl : μ l = 0 := by_contra fun hne ↦ by
    have hc := congrArg (fun S : MvPolynomial σ R ↦ S.coeff (μ - Finsupp.single l 1)) hq
    rw [coeff_pderiv, finsupp_sub_add_single hne, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply,
      mul_natSucc] at hc
    have h' := congrArg (fun a : R ↦ (((μ - Finsupp.single l 1 : σ →₀ ℕ) l : ℝ) + 1)⁻¹ • a) hc
    rw [smul_smul, inv_mul_cancel₀ (by positivity), one_smul, smul_zero] at h'
    exact mem_support_iff.1 hμ h'
  rw [pderiv_monomial, Finsupp.add_apply, hμl, Finsupp.single_eq_of_ne hlr, add_zero,
    Nat.cast_zero, mul_zero, monomial_zero]
private theorem vars_polyAntideriv_subset [DecidableEq σ] (r : σ) (q : MvPolynomial σ R) :
    (polyAntideriv r q).vars ⊆ insert r q.vars := fun k hk ↦ by
  obtain ⟨μ, hμ, hk'⟩ := Finset.mem_biUnion.1 (vars_sum_subset _ _ hk)
  obtain ⟨ν, hν, hkν⟩ := (mem_vars_iff_mem_support k).1 hk'
  rw [Finset.mem_singleton.1 (support_monomial_subset hν)] at hkν; by_cases hkr : k = r
  · exact hkr ▸ Finset.mem_insert_self r q.vars
  · refine Finset.mem_insert_of_mem ((mem_vars_iff_mem_support k).2 ⟨μ, hμ, ?_⟩)
    rw [Finsupp.mem_support_iff] at hkν ⊢
    rwa [Finsupp.add_apply, Finsupp.single_apply, ite_eq_right (Ne.symm hkr), add_zero] at hkν
private def eulerInv [Fintype σ] (Q : MvPolynomial σ R) : MvPolynomial σ R :=
  ∑ ν ∈ Q.support, monomial ν (((∑ i : σ, ν i : ℕ) : ℝ)⁻¹ • Q.coeff ν)
private theorem coeff_eulerInv [Fintype σ] (Q : MvPolynomial σ R) (μ : σ →₀ ℕ) :
    (eulerInv Q).coeff μ = ((∑ i : σ, μ i : ℕ) : ℝ)⁻¹ • Q.coeff μ := by
  classical
  rw [eulerInv, coeff_sum]; by_cases hmem : μ ∈ Q.support
  · rw [Finset.sum_eq_single μ (fun _ _ h ↦ by rw [coeff_monomial, ite_eq_right h])
      (fun h ↦ absurd hmem h), coeff_monomial, ite_eq_left rfl]
  · rw [notMem_support_iff.1 hmem, smul_zero]; exact Finset.sum_eq_zero fun _ hν ↦ by
      rw [coeff_monomial, ite_eq_right (ne_of_mem_of_not_mem hν hmem)]
private theorem pderiv_eulerInv_sum [Fintype σ] {G : σ → MvPolynomial σ R}
    (hcurl : ∀ i j : σ, pderiv i (G j) = pderiv j (G i)) (r : σ) :
    pderiv r (eulerInv (∑ i : σ, X i * G i)) = G r := by
  classical
  let E (P : MvPolynomial σ R) : MvPolynomial σ R := ∑ i : σ, X i * pderiv i P
  let deg (ν : σ →₀ ℕ) : ℝ := (∑ i : σ, ν i : ℕ)
  have coeff_E (P : MvPolynomial σ R) (μ : σ →₀ ℕ) : (E P).coeff μ = deg μ • P.coeff μ := by
    rw [coeff_sum, show deg μ = ∑ i : σ, (μ i : ℝ) from Nat.cast_sum _ _, Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [coeff_X_mul']; by_cases hi : i ∈ μ.support
    · have hne := Finsupp.mem_support_iff.1 hi
      have hs : ((μ - Finsupp.single i 1 : σ →₀ ℕ) i : ℝ) + 1 = (μ i : ℝ) := by
        simp [Nat.cast_sub (Nat.succ_le_of_lt (Nat.pos_of_ne_zero hne))]
      rw [ite_eq_left hi, coeff_pderiv, finsupp_sub_add_single hne, mul_natSucc, hs]
    · rw [ite_eq_right hi, Finsupp.notMem_support_iff.1 hi, Nat.cast_zero, zero_smul]
  have hpS {H : σ → MvPolynomial σ R} (hH : ∀ i j, pderiv i (H j) = pderiv j (H i)) :
      pderiv r (∑ i, X i * H i) = H r + E (H r) := by
    simp only [E, map_sum, pderiv_mul, pderiv_X, Pi.single_apply, Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun i _ ↦ by rw [hH r i])
    rw [Finset.sum_eq_single r (fun _ _ h ↦ by simp [h]) (fun h ↦ absurd (Finset.mem_univ r) h)]
    simp
  let Q : MvPolynomial σ R := ∑ i : σ, X i * G i
  have heI : E (eulerInv Q) = Q := by
    ext μ; rw [coeff_E, coeff_eulerInv]; by_cases hs : ∑ i : σ, μ i = 0
    · have hμ0 : μ = 0 := by ext i; exact Finset.sum_eq_zero_iff.1 hs i (Finset.mem_univ i)
      subst hμ0; simp [Q, ← constantCoeff_eq]
    · rw [smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hs), one_smul]
  have hpE := (congrArg (pderiv r) heI).symm.trans (hpS fun i j ↦ pderiv_comm i j (eulerInv Q))
  rw [hpS hcurl] at hpE; ext μ; have hc := congrArg (fun S : MvPolynomial σ R ↦ S.coeff μ) hpE
  have h1 (a : R) : a + deg μ • a = (1 + deg μ) • a := by rw [add_smul, one_smul]
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_E, AddMonoidAlgebra.coeff_add,
    Finsupp.add_apply, coeff_E, h1, h1] at hc
  have h' := congrArg (fun a : R ↦ (1 + deg μ)⁻¹ • a) hc.symm
  rwa [smul_smul, smul_smul, inv_mul_cancel₀ (by dsimp [deg]; positivity), one_smul, one_smul] at h'
private theorem eq_of_constantCoeff_and_pderiv_eq {P Q : MvPolynomial σ R}
    (h0 : constantCoeff P = constantCoeff Q) (hp : ∀ r : σ, pderiv r P = pderiv r Q) : P = Q := by
  classical
  ext μ; by_cases hμ0 : μ = 0
  · subst hμ0; rwa [← constantCoeff_eq, ← constantCoeff_eq]
  · obtain ⟨r, hr⟩ := Finsupp.support_nonempty_iff.2 hμ0
    have hc := congrArg (fun S : MvPolynomial σ R ↦ S.coeff (μ - Finsupp.single r 1)) (hp r)
    rw [coeff_pderiv, coeff_pderiv, finsupp_sub_add_single (Finsupp.mem_support_iff.1 hr),
      mul_natSucc, mul_natSucc] at hc
    have h' := congrArg (fun a : R ↦ (((μ - Finsupp.single r 1 : σ →₀ ℕ) r : ℝ) + 1)⁻¹ • a) hc
    rwa [smul_smul, smul_smul, inv_mul_cancel₀ (by positivity), one_smul, one_smul] at h'
private def seedPolyAux {n : ℕ} (d₀ d₁ : Derivation ℝ R R) (f : Fin n → R) (k : ℕ) (hk : k < n) :
    MvPolynomial {i : Fin n // 2 ≤ i.1} R :=
  if _hk2 : k < 2 then C (f ⟨k, hk⟩) else
    eulerInv (∑ l : {i : Fin n // 2 ≤ i.1}, X l * if hl : l.1.1 ≤ k then
      (l.1.1 : ℝ) • coeffDerivation _ d₁ (seedPolyAux d₀ d₁ f (k - l.1.1 + 1) (by omega)) +
      (1 - (l.1.1 : ℝ)) • coeffDerivation _ d₀ (seedPolyAux d₀ d₁ f (k - l.1.1) (by omega))
      else 0) + C (f ⟨k, hk⟩)
termination_by k
decreasing_by all_goals (have := l.2; omega)
private theorem constantCoeff_seedPolyAux {n : ℕ} (d₀ d₁ : Derivation ℝ R R) (f : Fin n → R)
    (k : ℕ) (hk : k < n) : constantCoeff (seedPolyAux d₀ d₁ f k hk) = f ⟨k, hk⟩ := by
  rw [seedPolyAux.eq_def]; split_ifs
  · exact constantCoeff_C (σ := {i : Fin n // 2 ≤ i.1}) (f ⟨k, hk⟩)
  · rw [map_add, constantCoeff_eq, coeff_eulerInv]; simp
private theorem vars_seedPolyAux_le {n : ℕ} (d₀ d₁ : Derivation ℝ R R) (f : Fin n → R) :
    ∀ (k : ℕ) (hk : k < n) (j : {i : Fin n // 2 ≤ i.1}),
      j ∈ (seedPolyAux d₀ d₁ f k hk).vars → j.1.1 ≤ k := by
  intro k; induction k using Nat.strongRecOn with | ind k ih => ?_
  intro hk j hj; rw [seedPolyAux.eq_def] at hj; split_ifs at hj with hk2
  · rw [vars_C] at hj; exact absurd hj (Finset.notMem_empty j)
  · rcases Finset.mem_union.1 (vars_add_subset _ _ hj) with he | hC
    · obtain ⟨μ, hμ, hkμ⟩ := (mem_vars_iff_mem_support j).1 he; rw [mem_support_iff, coeff_eulerInv]
        at hμ; obtain ⟨l, _, hl⟩ := Finset.mem_biUnion.1 <| vars_sum_subset _ _ <|
        (mem_vars_iff_mem_support j).2 ⟨μ, mem_support_iff.2 fun h0 ↦ hμ (by rw [h0, smul_zero]),
          hkμ⟩
      split_ifs at hl with hlk
      · have hl2 := l.2; rcases Finset.mem_union.1 (vars_mul _ _ hl) with hX | hG
        · obtain ⟨ν, hν, hjn⟩ := (mem_vars_iff_mem_support j).1 hX
          rw [Finset.mem_singleton.1 (support_monomial_subset hν)] at hjn
          exact Finset.mem_singleton.1 (Finsupp.support_single_subset hjn) ▸ hlk
        · rcases Finset.mem_union.1 (vars_add_subset _ _ hG) with hA | hB
          · exact (ih (k - l.1.1 + 1) (by omega) (by omega) j
              (vars_cd_sub _ _ (vars_smul_sub _ _ hA))).trans (by omega)
          · exact (ih (k - l.1.1) (by omega) (by omega) j
              (vars_cd_sub _ _ (vars_smul_sub _ _ hB))).trans (by omega)
      · rw [mul_zero, vars_0] at hl; exact absurd hl (Finset.notMem_empty j)
    · rw [vars_C] at hC; exact absurd hC (Finset.notMem_empty j)
private theorem seedPolyAux_pderiv {n : ℕ} {d₀ d₁ : Derivation ℝ R R}
    (hcomm : ∀ c, d₀ (d₁ c) = d₁ (d₀ c)) (f : Fin n → R) (hf0 : ∀ h0 : 0 < n, d₁ (f ⟨0, h0⟩) = 0) :
    ∀ (k : ℕ) (hk : k < n) (r : {i : Fin n // 2 ≤ i.1}), pderiv r (seedPolyAux d₀ d₁ f k hk) =
      if hr : r.1.1 ≤ k then
        (r.1.1 : ℝ) • coeffDerivation _ d₁ (seedPolyAux d₀ d₁ f (k - r.1.1 + 1) (by omega)) +
        (1 - (r.1.1 : ℝ)) • coeffDerivation _ d₀ (seedPolyAux d₀ d₁ f (k - r.1.1) (by omega))
      else 0 := by
  let D₀ := coeffDerivation {i : Fin n // 2 ≤ i.1} d₀
  let D₁ := coeffDerivation {i : Fin n // 2 ≤ i.1} d₁
  let S (m : ℕ) (hm : m < n) := seedPolyAux d₀ d₁ f m hm
  have hp_smul (a : {i : Fin n // 2 ≤ i.1}) (c : ℝ) (P : MvPolynomial {i : Fin n // 2 ≤ i.1} R) :
      pderiv a (c • P) = c • pderiv a P := by
    rw [← IsScalarTower.algebraMap_smul R c P, (pderiv a).map_smul, IsScalarTower.algebraMap_smul]
  have hp_cd (l : {i : Fin n // 2 ≤ i.1}) (d : Derivation ℝ R R)
      (P : MvPolynomial {i : Fin n // 2 ≤ i.1} R) :
      pderiv l (coeffDerivation {i : Fin n // 2 ≤ i.1} d P) =
        coeffDerivation {i : Fin n // 2 ≤ i.1} d (pderiv l P) := by
    ext μ; simp only [coeff_pderiv, coeff_coeffDerivation, mul_natSucc, d.map_smul]
  intro k; induction k using Nat.strongRecOn with | ind k ih => ?_
  intro hk r; by_cases hk2 : k < 2
  · rw [seedPolyAux.eq_def, dite_eq_left hk2, pderiv_C, dite_eq_right (by have := r.2; omega)]
  · let G (l : {i : Fin n // 2 ≤ i.1}) : MvPolynomial {i : Fin n // 2 ≤ i.1} R :=
      if hl : l.1.1 ≤ k then
      (l.1.1 : ℝ) • D₁ (S (k - l.1.1 + 1) (by omega)) +
        (1 - (l.1.1 : ℝ)) • D₀ (S (k - l.1.1) (by omega)) else 0
    have hpG (a b : {i : Fin n // 2 ≤ i.1}) (hb : b.1.1 ≤ k) : pderiv a (G b) =
        (b.1.1 : ℝ) • D₁ (pderiv a (S (k - b.1.1 + 1) (by omega))) +
          (1 - (b.1.1 : ℝ)) • D₀ (pderiv a (S (k - b.1.1) (by omega))) := by
      dsimp only [G]; rw [dite_eq_left hb, map_add, hp_smul, hp_smul, hp_cd, hp_cd]
    have hcurl (i j : {i : Fin n // 2 ≤ i.1}) : pderiv i (G j) = pderiv j (G i) := by
      by_cases h1 : k + 1 < i.1.1 + j.1.1
      · have hgt (a b : {i : Fin n // 2 ≤ i.1}) (hab : k + 1 < a.1.1 + b.1.1) :
            pderiv a (G b) = 0 := by
          by_cases hbk : b.1.1 ≤ k
          · have := b.2; rw [hpG a b hbk, ih (k - b.1.1 + 1) (by omega) (by omega) a,
              ih (k - b.1.1) (by omega) (by omega) a, dite_eq_right (by omega),
              dite_eq_right (by omega), map_zero, map_zero, smul_zero, smul_zero, add_zero]
          · dsimp only [G]; rw [dite_eq_right hbk, map_zero]
        rw [hgt i j h1, hgt j i (by omega)]
      · by_cases h2 : i.1.1 + j.1.1 = k + 1
        · have hdiag (a b : {i : Fin n // 2 ≤ i.1}) (h : a.1.1 + b.1.1 = k + 1) :
              pderiv a (G b) = ((a.1.1 : ℝ) * (b.1.1 : ℝ)) • D₁ (D₁ (S 1 (by omega))) := by
            have := a.2; have := b.2; rw [hpG a b (by omega),
              ih (k - b.1.1) (by omega) (by omega) a, dite_eq_right (by omega), map_zero,
              smul_zero, add_zero, ih (k - b.1.1 + 1) (by omega) (by omega) a,
              dite_eq_left (by omega)]
            have he0 : k - b.1.1 + 1 - a.1.1 = 0 := by omega
            have hf0_van : D₁ (D₀ (S 0 (by omega))) = 0 := by
              rw [show S 0 (by omega) = C (f ⟨0, by omega⟩) from by
                  dsimp only [S]; rw [seedPolyAux.eq_def, dite_eq_left (by omega)],
                coeffDerivation_C, coeffDerivation_C, ← hcomm, hf0 (by omega), map_zero, map_zero]
            simp only [he0]; rw [map_add, D₁.map_smul, D₁.map_smul]
            change (b.1.1 : ℝ) • ((a.1.1 : ℝ) • D₁ (D₁ _) + (1 - (a.1.1 : ℝ)) • D₁ (D₀ _)) = _
            rw [hf0_van, smul_zero, add_zero, smul_smul, mul_comm]
          rw [hdiag i j h2, hdiag j i (by omega), mul_comm]
        · have hp_term (a b : {i : Fin n // 2 ≤ i.1}) (hab : a.1.1 + b.1.1 ≤ k) : pderiv a (G b) =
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
    conv_lhs => rw [seedPolyAux.eq_def]
    rw [dite_eq_right hk2, map_add, pderiv_C, add_zero]; exact pderiv_eulerInv_sum hcurl r
end AbstractPolyCalculus

/-! ### 2. Planar-Coefficient Polynomial Algebra and Open-Set Injectivity -/

/-- Smooth functions on `U` with vanishing partial derivatives along all `l` with `2 ≤ l.1`. -/
def IsPlanarSmoothFun {n : ℕ} {U : Opens (EuclFin n)} (f : CF(n, U)) : Prop :=
  ∀ l : Fin n, 2 ≤ l.1 → coordDeriv l f = 0
/-- Definitional unfolding of `IsPlanarSmoothFun`. -/
theorem isPlanarSmoothFun_def {n : ℕ} {U : Opens (EuclFin n)} (f : CF(n, U)) :
    IsPlanarSmoothFun f = ∀ l : Fin n, 2 ≤ l.1 → coordDeriv l f = 0 := (rfl)
/-- Equivalence unfolding `IsPlanarSmoothFun`. -/
@[simp] theorem isPlanarSmoothFun_iff {n : ℕ} {U : Opens (EuclFin n)} (f : CF(n, U)) :
    IsPlanarSmoothFun f ↔ ∀ l : Fin n, 2 ≤ l.1 → coordDeriv l f = 0 := Iff.rfl
/-- `IsPlanarSmoothFun` is closed under `coordDeriv i` for every `i : Fin n`. -/
theorem IsPlanarSmoothFun.coordDeriv {n : ℕ} {U : Opens (EuclFin n)} {f : CF(n, U)}
    (hf : IsPlanarSmoothFun f) (i : Fin n) :
    IsPlanarSmoothFun (Papers.arxiv_2407_06368.coordDeriv i f) :=
  fun l hl ↦ by rw [coordDeriv_comm, hf l hl, map_zero]
/-- Subalgebra of `C^∞(U, ℝ)` consisting of functions satisfying `IsPlanarSmoothFun`. -/
def planarSubalgebra (n : ℕ) (U : Opens (EuclFin n)) : Subalgebra ℝ CF(n, U) where
  carrier := {f | IsPlanarSmoothFun f}
  mul_mem' hf hg l hl := by rw [(coordDeriv l).leibniz, hf l hl, hg l hl]; simp
  one_mem' l _ := (coordDeriv l).map_one_eq_zero
  add_mem' hf hg l hl := by rw [map_add, hf l hl, hg l hl, add_zero]
  zero_mem' l _ := map_zero _
  algebraMap_mem' r l _ := by
    change coordDeriv l (algebraMap ℝ CF(n, U) r) = 0
    rw [Algebra.algebraMap_eq_smul_one, (coordDeriv l).map_smul, (coordDeriv l).map_one_eq_zero,
      smul_zero]

private abbrev MP (n : ℕ) (U : Opens (EuclFin n)) :=
  MvPolynomial {i : Fin n // 2 ≤ i.1} (planarSubalgebra n U)

section PlanarPolynomials
variable {n : ℕ} {U : Opens (EuclFin n)}

/-- Membership in `planarSubalgebra n U` unfolds to `IsPlanarSmoothFun`. -/
@[simp] theorem mem_planarSubalgebra {f : CF(n, U)} :
    f ∈ planarSubalgebra n U ↔ IsPlanarSmoothFun f := Iff.rfl
/-- Coordinate derivation `∂_i` restricted to `planarSubalgebra n U`. -/
def planarDeriv (i : Fin n) : Derivation ℝ (planarSubalgebra n U) (planarSubalgebra n U) :=
  let _ : Module ℝ (planarSubalgebra n U) := Algebra.toModule
  { toFun := fun c ↦ ⟨coordDeriv i c.1, c.2.coordDeriv i⟩
    map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _), map_one_eq_zero' := Subtype.ext (by simp)
    map_smul' := fun r c ↦ Subtype.ext ((coordDeriv i).map_smul r c.1)
    leibniz' := fun c₁ c₂ ↦ Subtype.ext ((coordDeriv i).leibniz c₁.1 c₂.1) }
/-- Coercion of `planarDeriv i c` to `C^∞(U, ℝ)` is `coordDeriv i c.1`. -/
@[simp] theorem coe_planarDeriv_apply (i : Fin n) (c : planarSubalgebra n U) :
    (planarDeriv i c : CF(n, U)) = coordDeriv i c.1 := (rfl)
/-- Commutativity of `planarDeriv` along any two indices `i, j : Fin n`. -/
theorem planarDeriv_comm (i j : Fin n) (c : planarSubalgebra n U) :
    planarDeriv i (planarDeriv j c) = planarDeriv j (planarDeriv i c) :=
  Subtype.ext (by simp only [coe_planarDeriv_apply, coordDeriv_comm])
/-- Coefficient-wise coordinate derivation `∂_i` on polynomials over `planarSubalgebra n U`. -/
def planarPolyDeriv (i : Fin n) :
    Derivation ℝ (MvPolynomial {i : Fin n // 2 ≤ i.1} (planarSubalgebra n U))
      (MvPolynomial {i : Fin n // 2 ≤ i.1} (planarSubalgebra n U)) :=
  MvPolynomial.coeffDerivation {i : Fin n // 2 ≤ i.1} (planarDeriv i)
/-- Evaluation of a polynomial in `{i : Fin n // 2 ≤ i.1}` over `planarSubalgebra n U`. -/
def evalHigherPoly (P : MvPolynomial {i : Fin n // 2 ≤ i.1} (planarSubalgebra n U)) : CF(n, U) :=
  MvPolynomial.aeval (fun i : {i : Fin n // 2 ≤ i.1} ↦ coordFun U i.1) P
/-- Definitional unfolding of `evalHigherPoly`. -/
theorem evalHigherPoly_def (P : MvPolynomial {i : Fin n // 2 ≤ i.1} (planarSubalgebra n U)) :
    evalHigherPoly P =
      MvPolynomial.aeval (fun i : {i : Fin n // 2 ≤ i.1} ↦ coordFun U i.1) P := (rfl)
/-- `evalHigherPoly` evaluates planar constants `MvPolynomial.C c` to `c.1`. -/
@[simp] theorem evalHigherPoly_C (c : planarSubalgebra n U) :
    evalHigherPoly (MvPolynomial.C c : MvPolynomial {i : Fin n // 2 ≤ i.1} (planarSubalgebra n U)) =
      c.1 :=
  MvPolynomial.aeval_C _ c
/-- `evalHigherPoly` evaluates variables `MvPolynomial.X i` to `coordFun U i.1`. -/
@[simp] theorem evalHigherPoly_X (i : {i : Fin n // 2 ≤ i.1}) :
    evalHigherPoly (MvPolynomial.X i : MvPolynomial {i : Fin n // 2 ≤ i.1} (planarSubalgebra n U)) =
      coordFun U i.1 := MvPolynomial.aeval_X _ i
@[simp] private theorem evalHigherPoly_zero : evalHigherPoly (0 : (MP n U)) = 0 := map_zero _
@[simp] private theorem evalHigherPoly_add (P Q : (MP n U)) :
    evalHigherPoly (P + Q) = evalHigherPoly P + evalHigherPoly Q := map_add _ _ _
@[simp] private theorem evalHigherPoly_sub (P Q : (MP n U)) :
    evalHigherPoly (P - Q) = evalHigherPoly P - evalHigherPoly Q := map_sub _ _ _
@[simp] private theorem evalHigherPoly_mul (P Q : (MP n U)) :
    evalHigherPoly (P * Q) = evalHigherPoly P * evalHigherPoly Q := map_mul _ _ _
@[simp] private theorem evalHigherPoly_pow (P : (MP n U)) (k : ℕ) :
    evalHigherPoly (P ^ k) = evalHigherPoly P ^ k := map_pow _ _ _
@[simp] private theorem evalHigherPoly_smul (r : ℝ) (P : (MP n U)) :
    evalHigherPoly (r • P) = r • evalHigherPoly P := by
  have h : r • P = MvPolynomial.C (r • (1 : planarSubalgebra n U)) * P := by
    rw [← Algebra.algebraMap_eq_smul_one, MvPolynomial.C_mul']
    exact (IsScalarTower.algebraMap_smul (planarSubalgebra n U) r P).symm
  rw [h, evalHigherPoly_mul, evalHigherPoly_C, Subalgebra.coe_smul, Subalgebra.coe_one,
    smul_mul_assoc, one_mul]

/-- Differentiating `evalHigherPoly P` along `l : {i : Fin n // 2 ≤ i.1}` evaluates `pderiv l P`. -/
theorem coordDeriv_evalHigherPoly_ge_two (l : {i : Fin n // 2 ≤ i.1})
    (P : MvPolynomial {i : Fin n // 2 ≤ i.1} (planarSubalgebra n U)) :
    coordDeriv l.1 (evalHigherPoly P) = evalHigherPoly (MvPolynomial.pderiv l P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [c.2 l.1 l.2]
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp =>
    rw [evalHigherPoly_mul, evalHigherPoly_X, (coordDeriv l.1).leibniz, hp, coordDeriv_coordFun,
      MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, Pi.single_apply]
    by_cases hjl : j = l
    · subst hjl; simp [smul_eq_mul]; ring
    · have hne : j.1 ≠ l.1 := fun h ↦ hjl (Subtype.ext h); simp [hjl, hne, smul_eq_mul, mul_comm]
/-- Differentiating `evalHigherPoly P` along `i` (`i.1 < 2`) evaluates `planarPolyDeriv i P`. -/
theorem coordDeriv_evalHigherPoly_lt_two {i : Fin n} (hi : i.1 < 2)
    (P : MvPolynomial {i : Fin n // 2 ≤ i.1} (planarSubalgebra n U)) :
    coordDeriv i (evalHigherPoly P) = evalHigherPoly (planarPolyDeriv i P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [planarPolyDeriv]
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp =>
    have hne : j.1 ≠ i := fun h ↦ by have := j.2; rw [h] at this; omega
    simp [planarPolyDeriv, (coordDeriv i).leibniz, hp, coordDeriv_coordFun_of_ne U hne, mul_comm]

private def higherSliceOffset (w : {i : Fin n // 2 ≤ i.1} → ℝ) : EuclFin n :=
  ∑ j : {i : Fin n // 2 ≤ i.1}, w j • EuclideanSpace.single j.1 (1 : ℝ)
private def evalAtPtRingHom (y : U) : planarSubalgebra n U →+* ℝ :=
  { toFun := fun c ↦ c.1 y, map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
    map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
private theorem planarSubalgebra_apply_slice_eq (c : planarSubalgebra n U) (x : U)
    (w : {i : Fin n // 2 ≤ i.1} → ℝ)
    (hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, (x : EuclFin n) + t • higherSliceOffset w ∈ U) :
    c.1 ⟨(x : EuclFin n) + higherSliceOffset w, by simpa using hseg 1 ⟨zero_le_one, le_rfl⟩⟩ =
      c.1 x := by
  classical
  let extZ : EuclFin n → ℝ := fun z ↦ if hz : z ∈ U then c.1 ⟨z, hz⟩ else 0
  have hcv : extZ ∘ (Subtype.val : U → EuclFin n) = c.1 := funext fun y ↦ dite_eq_left y.2
  let γ : ℝ → EuclFin n := fun t ↦ (x : EuclFin n) + t • higherSliceOffset w
  let φ : ℝ → ℝ := fun t ↦ extZ (γ t)
  have hderiv (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : HasDerivAt φ 0 t := by
    let yt : U := ⟨γ t, hseg t ht⟩
    have hg_cd : ContDiffAt ℝ ∞ extZ (yt : EuclFin n) := contMDiffAt_iff_contDiffAt.1 <|
      contMDiffAt_subtype_iff.1 <| by
        change ContMDiffAt (IEuclFin n) 𝓘(ℝ) ∞ (extZ ∘ Subtype.val) yt
        rw [hcv]; exact c.1.contMDiff.contMDiffAt
    have hγ : HasDerivAt γ (higherSliceOffset w) t := by
      have h0 := (hasDerivAt_const t (x : EuclFin n)).add
        ((hasDerivAt_id t).smul_const (higherSliceOffset w))
      rwa [zero_add, one_smul] at h0
    have hcomp := (hg_cd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hγ
    suffices h0 : (fderiv ℝ extZ (yt : EuclFin n)) (higherSliceOffset w) = 0 by rwa [h0] at hcomp
    simp only [higherSliceOffset, map_sum, map_smul, smul_eq_mul]; refine Finset.sum_eq_zero
      fun j _ ↦ by rw [← coordDeriv_apply_single_of_eventuallyEq j.1 c.1
        (Filter.EventuallyEq.of_eq hcv), c.2 j.1 j.2]; simp
  have hnorm := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := 1) (C := 0)
    (fun t ht ↦ (hderiv t ht).hasDerivWithinAt) (fun _ _ ↦ by simp) 1 ⟨zero_le_one, le_rfl⟩
  have heq : φ 1 = φ 0 := sub_eq_zero.1 (norm_le_zero_iff.1 (by linarith [norm_nonneg (φ 1 - φ 0)]))
  have h1 : φ 1 = c.1 ⟨(x : EuclFin n) + higherSliceOffset w,
      by simpa using hseg 1 ⟨zero_le_one, le_rfl⟩⟩ := by
    change extZ (γ 1) = _; dsimp [extZ]
    rw [dite_eq_left (by simpa [γ] using hseg 1 ⟨zero_le_one, le_rfl⟩)]; congr 1; ext; simp [γ]
  have h0 : φ 0 = c.1 x := by
    change extZ (γ 0) = _; dsimp [extZ]; rw [dite_eq_left (by simp [γ])]; congr 1; ext; simp [γ]
  exact h1.symm.trans (heq.trans h0)

/-- Injectivity of `evalHigherPoly` on any open set `U ⊆ EuclideanSpace ℝ (Fin n)`. -/
theorem evalHigherPoly_injective : Function.Injective (evalHigherPoly (n := n) (U := U)) := by
  suffices hzero : ∀ P : (MP n U), evalHigherPoly P = 0 → P = 0 from
    fun P Q hPQ ↦ sub_eq_zero.1 (hzero (P - Q) (by rw [evalHigherPoly_sub, hPQ, sub_self]))
  intro P hP
  have hev (Q : (MP n U)) (y : U) : evalHigherPoly Q y = MvPolynomial.eval
      (fun j : {i : Fin n // 2 ≤ i.1} ↦ (y : EuclFin n) j.1)
      (MvPolynomial.map (evalAtPtRingHom y) Q) := by
    induction Q using MvPolynomial.induction_on with
    | C c => rw [evalHigherPoly_C, MvPolynomial.map_C, MvPolynomial.eval_C]; rfl
    | add p q hp hq => simp only [evalHigherPoly_add, RingHom.map_add, ContMDiffMap.coe_add,
        Pi.add_apply, hp, hq]
    | mul_X p j hp => simp only [evalHigherPoly_mul, evalHigherPoly_X, RingHom.map_mul,
        MvPolynomial.map_X, MvPolynomial.eval_X, ContMDiffMap.coe_mul, Pi.mul_apply, hp,
        coordFun_apply]
  ext μ : 1; apply Subtype.ext; ext x
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 U.2 (x : EuclFin n) x.2
  have hpos : (0 : ℝ) < n + 1 := by positivity
  let ε : ℝ := δ / (n + 1 : ℝ); have hε : 0 < ε := div_pos hδ hpos
  suffices hPx : MvPolynomial.map (evalAtPtRingHom x) P = 0 by
    have hc := congrArg (fun Q : MvPolynomial _ ℝ ↦ Q.coeff μ) hPx
    rwa [MvPolynomial.coeff_map, AddMonoidAlgebra.coeff_zero] at hc
  refine MvPolynomial.funext_set
    (fun j : {i : Fin n // 2 ≤ i.1} ↦ Set.Ioo ((x : EuclFin n) j.1 - ε) ((x : EuclFin n) j.1 + ε))
    (fun _ ↦ Set.Ioo_infinite (by linarith)) fun z hz ↦ ?_
  rw [map_zero]; let w : {i : Fin n // 2 ≤ i.1} → ℝ := fun j ↦ z j - (x : EuclFin n) j.1
  have hnorm_w : ‖higherSliceOffset w‖ < δ := by
    have hle : ‖higherSliceOffset w‖ ≤ (Fintype.card {i : Fin n // 2 ≤ i.1} : ℝ) * ε := by
      refine (norm_sum_le Finset.univ _).trans ((Finset.sum_le_sum fun j _ ↦ ?_).trans
        (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]))
      rw [norm_smul, Real.norm_eq_abs, EuclideanSpace.orthonormal_single.1 j.1, mul_one]
      exact (abs_sub_lt_iff.2 ⟨by linarith [(hz j trivial).2], by linarith [(hz j trivial).1]⟩).le
    have hcard : (Fintype.card {i : Fin n // 2 ≤ i.1} : ℝ) < n + 1 :=
      mod_cast Nat.lt_succ_of_le ((Fintype.card_subtype_le _).trans_eq (Fintype.card_fin n))
    exact hle.trans_lt ((mul_lt_mul_of_pos_right hcard hε).trans_eq (mul_div_cancel₀ δ hpos.ne'))
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, (x : EuclFin n) + t • higherSliceOffset w ∈ U :=
    fun t ht ↦ hball <| by rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg ht.1]; nlinarith [ht.2, norm_nonneg (higherSliceOffset w)]
  let y : U := ⟨(x : EuclFin n) + higherSliceOffset w, by simpa using hseg 1 ⟨zero_le_one, le_rfl⟩⟩
  have hy_val : evalHigherPoly P y = 0 := by rw [hP]; rfl
  have hhom : evalAtPtRingHom y = evalAtPtRingHom x :=
    RingHom.ext fun c ↦ planarSubalgebra_apply_slice_eq c x w hseg
  have hcoord : (fun j : {i : Fin n // 2 ≤ i.1} ↦ (y : EuclFin n) j.1) = z := funext fun j ↦ by
    have hs : (higherSliceOffset w) j.1 =
        ∑ k : {i : Fin n // 2 ≤ i.1},
          (w k • EuclideanSpace.single k.1 (1 : ℝ) : EuclFin n) j.1 := by
      change EuclideanSpace.proj (𝕜 := ℝ) j.1 _ = _; rw [higherSliceOffset, map_sum]; rfl
    have hsum : (higherSliceOffset w) j.1 = w j := by
      rw [hs, Finset.sum_eq_single j]
      · change w j * (Pi.single j.1 (1 : ℝ) : Fin n → ℝ) j.1 = w j; simp
      · intro k _ hkj; change w k * (Pi.single k.1 (1 : ℝ) : Fin n → ℝ) j.1 = 0
        rw [Pi.single_eq_of_ne (fun h ↦ hkj (Subtype.ext h.symm)), mul_zero]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    change (x : EuclFin n) j.1 + higherSliceOffset w j.1 = z j; rw [hsum]; dsimp [w]; ring
  rwa [hev P y, hhom, hcoord] at hy_val

/-- Smooth functions representable as polynomials in higher coordinates `≤ m` over
`planarSubalgebra n U`. -/
def IsPlanarCoeffPoly (m : ℕ) (F : CF(n, U)) : Prop :=
  ∃ P : MvPolynomial {i : Fin n // 2 ≤ i.1} (planarSubalgebra n U),
    (∀ j ∈ P.vars, j.1.1 ≤ m) ∧ F = evalHigherPoly P
/-- Smooth functions representable as zero-constant-term polynomials in higher coordinates `≤ m`
over `planarSubalgebra n U`. -/
def IsHomogPlanarPoly (m : ℕ) (F : CF(n, U)) : Prop :=
  ∃ P : MvPolynomial {i : Fin n // 2 ≤ i.1} (planarSubalgebra n U),
    (∀ j ∈ P.vars, j.1.1 ≤ m) ∧ MvPolynomial.constantCoeff P = 0 ∧ F = evalHigherPoly P
/-- Monotonicity of `IsPlanarCoeffPoly` in the variable bound `m`. -/
theorem IsPlanarCoeffPoly.mono {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) {F : CF(n, U)}
    (h : IsPlanarCoeffPoly m₁ F) : IsPlanarCoeffPoly m₂ F :=
  let ⟨P, hvars, hF⟩ := h; ⟨P, fun j hj ↦ (hvars j hj).trans hm, hF⟩
/-- Adding a planar smooth function to `IsHomogPlanarPoly m` yields `IsPlanarCoeffPoly m`. -/
theorem isPlanarCoeffPoly_of_homog_add_planar {m : ℕ} {P C : CF(n, U)}
    (hP : IsHomogPlanarPoly m P) (hC : IsPlanarSmoothFun C) : IsPlanarCoeffPoly m (P + C) := by
  rcases hP with ⟨p, hvars, _, rfl⟩; refine ⟨p + MvPolynomial.C ⟨C, hC⟩, fun j hj ↦ ?_, by simp⟩
  have hsub := MvPolynomial.vars_add_subset p (MvPolynomial.C ⟨C, hC⟩) hj
  rw [MvPolynomial.vars_C, Finset.union_empty] at hsub; exact hvars j hsub
/-- Uniqueness of `F = P + f` with `IsHomogPlanarPoly m P` and `IsPlanarSmoothFun f`. -/
theorem eq_of_isHomogPlanarPoly_add_isPlanarSmoothFun {m : ℕ} {P₁ f₁ P₂ f₂ : CF(n, U)}
    (hP₁ : IsHomogPlanarPoly m P₁) (hf₁ : IsPlanarSmoothFun f₁) (hP₂ : IsHomogPlanarPoly m P₂)
    (hf₂ : IsPlanarSmoothFun f₂) (heq : P₁ + f₁ = P₂ + f₂) : P₁ = P₂ ∧ f₁ = f₂ := by
  rcases hP₁ with ⟨p₁, _, hc₁, rfl⟩; rcases hP₂ with ⟨p₂, _, hc₂, rfl⟩
  have hinj : p₁ + MvPolynomial.C ⟨f₁, hf₁⟩ = p₂ + MvPolynomial.C ⟨f₂, hf₂⟩ :=
    evalHigherPoly_injective (by simpa using heq)
  have hconst := congrArg MvPolynomial.constantCoeff hinj
  rw [RingHom.map_add, RingHom.map_add, hc₁, hc₂, MvPolynomial.constantCoeff_C,
    MvPolynomial.constantCoeff_C, zero_add, zero_add] at hconst
  have hf : f₁ = f₂ := congrArg Subtype.val hconst
  exact ⟨by subst hf; exact add_right_cancel heq, hf⟩
private theorem eq_of_isHomogPlanarPoly_and_coordDeriv_eq {m : ℕ} {P₁ P₂ : CF(n, U)}
    (h₁ : IsHomogPlanarPoly m P₁) (h₂ : IsHomogPlanarPoly m P₂)
    (hd : ∀ r : {i : Fin n // 2 ≤ i.1}, coordDeriv r.1 P₁ = coordDeriv r.1 P₂) : P₁ = P₂ := by
  rcases h₁ with ⟨p₁, -, hc₁, rfl⟩; rcases h₂ with ⟨p₂, -, hc₂, rfl⟩
  refine congrArg evalHigherPoly (eq_of_constantCoeff_and_pderiv_eq (hc₁.trans hc₂.symm) fun r ↦
    evalHigherPoly_injective ?_)
  rw [← coordDeriv_evalHigherPoly_ge_two, ← coordDeriv_evalHigherPoly_ge_two, hd r]

/-! ### 3. Repaired Lemma 2.11, Proposition 2.4 Forward/Converse & Explicit `n = 5` Formulas -/

/-- Repaired two-parameter partial-polynomial decomposition for any `IsSingleBlockAtlas` field. -/
theorem singleBlockAtlas_partial_poly_decomp {X : VF(n, U)} (hX : IsSingleBlockAtlas X)
    (m : Fin n) (hm : 2 ≤ m.1) {k : ℕ} (hk2 : 2 ≤ k) (hkm : k ≤ m.1) :
    ∃ P C : CF(n, U), IsHomogPlanarPoly m.1 P ∧
      (∀ l : Fin n, m.1 + 1 - k < l.1 → coordDeriv l C = 0) ∧ compFun X m = P + C := by
  have hmain : ∀ (M : ℕ) (hMn : M < n), 2 ≤ M → ∀ k : ℕ, 1 ≤ k → k ≤ M →
      ∃ P C : CF(n, U), IsHomogPlanarPoly M P ∧
        (∀ l : Fin n, M + 1 - k < l.1 → coordDeriv l C = 0) ∧ compFun X ⟨M, hMn⟩ = P + C := by
    intro M; induction M using Nat.strongRecOn with | ind M ihM => ?_
    intro hMn hM2
    have hprev (r : ℕ) (hr : r < M) : IsPlanarCoeffPoly r (compFun X ⟨r, by omega⟩) := by
      by_cases hr2 : 2 ≤ r
      · obtain ⟨P, C, hP, hC, heq⟩ := ihM r hr (by omega) hr2 r (by omega) le_rfl
        exact heq ▸ isPlanarCoeffPoly_of_homog_add_planar hP fun l hl ↦ hC l (by omega)
      · let c : planarSubalgebra n U := ⟨compFun X ⟨r, by omega⟩, fun l hl ↦
          hX.coordDeriv_eq_zero_of_lt (by dsimp; omega)⟩
        exact ⟨MvPolynomial.C c, by simp, (evalHigherPoly_C c).symm⟩
    intro k hk1; induction k, hk1 using Nat.le_induction with
    | base =>
      exact fun _ ↦ ⟨0, compFun X ⟨M, hMn⟩, ⟨0, by simp, map_zero _, evalHigherPoly_zero.symm⟩,
        fun l hl ↦ hX.coordDeriv_eq_zero_of_lt (by dsimp; omega), (zero_add _).symm⟩
    | succ k hk1 ihk =>
      intro hk1M
      obtain ⟨_, C_prev, ⟨p_prev, hp_vars, hp_const, rfl⟩, hC_prev, hXC⟩ := ihk (by omega)
      let r_nat : ℕ := M + 1 - k
      let rVar : {i : Fin n // 2 ≤ i.1} := ⟨⟨r_nat, by omega⟩, by dsimp [r_nat]; omega⟩
      obtain ⟨A₁, hA₁_vars, hA₁_eq⟩ := (hprev k (by omega)).mono (show k ≤ M by omega)
      obtain ⟨A₀, hA₀_vars, hA₀_eq⟩ := (hprev (k - 1) (by omega)).mono (show k - 1 ≤ M by omega)
      let q : (MP n U) := (r_nat : ℝ) • planarPolyDeriv ⟨1, by omega⟩ A₁ +
        (1 - (r_nat : ℝ)) • planarPolyDeriv ⟨0, by omega⟩ A₀ + (-1 : ℝ) • MvPolynomial.pderiv rVar
        p_prev
      have hq_vars : ∀ j ∈ q.vars, j.1.1 ≤ M := fun j hj ↦ by
        rcases Finset.mem_union.1 (MvPolynomial.vars_add_subset _ _ hj) with h₁ | h₂
        · rcases Finset.mem_union.1 (MvPolynomial.vars_add_subset _ _ h₁) with hA | hB
          · exact hA₁_vars j (vars_cd_sub _ _ (vars_smul_sub _ _ hA))
          · exact hA₀_vars j (vars_cd_sub _ _ (vars_smul_sub _ _ hB))
        · exact hp_vars j (vars_pderiv_subset rVar p_prev (vars_smul_sub _ _ h₂))
      have hCr_eq : coordDeriv rVar.1 C_prev = evalHigherPoly q := by
        rw [show C_prev = compFun X ⟨M, hMn⟩ - evalHigherPoly p_prev by
            rw [hXC, add_sub_cancel_left], map_sub,
          hX.coordDeriv_eq_of_le (by dsimp [rVar, r_nat]; omega) (by dsimp [rVar, r_nat]; omega),
          coordDeriv_evalHigherPoly_ge_two, show (⟨M - r_nat + 1, by omega⟩ : Fin n) =
            ⟨k, by omega⟩ from Fin.ext (by dsimp [rVar, r_nat]; omega),
          show (⟨M - r_nat, by omega⟩ : Fin n) = ⟨k - 1, by omega⟩ from
            Fin.ext (by dsimp [rVar, r_nat]; omega),
          hA₁_eq, hA₀_eq, coordDeriv_evalHigherPoly_lt_two (by dsimp; omega),
          coordDeriv_evalHigherPoly_lt_two (by dsimp; omega)]
        simp only [q, rVar, evalHigherPoly_add, evalHigherPoly_smul]
        rw [sub_eq_add_neg, sub_eq_add_neg, ← neg_smul, neg_sub, ← neg_one_smul ℝ]
      have hq_pd : ∀ l : {i : Fin n // 2 ≤ i.1},
          r_nat < l.1.1 → MvPolynomial.pderiv l q = 0 := fun l hlr ↦
        evalHigherPoly_injective <| by rw [evalHigherPoly_zero, ← coordDeriv_evalHigherPoly_ge_two,
          ← hCr_eq, coordDeriv_comm, hC_prev l.1 hlr, map_zero]
      let Q_poly := polyAntideriv rVar q
      refine ⟨evalHigherPoly (p_prev + Q_poly), C_prev - evalHigherPoly Q_poly,
        ⟨p_prev + Q_poly, ?_, ?_, rfl⟩, ?_, ?_⟩
      · intro j hj; rcases Finset.mem_union.1 (MvPolynomial.vars_add_subset _ _ hj) with hp | hQ
        · exact hp_vars j hp
        · rcases Finset.mem_insert.1 (vars_polyAntideriv_subset rVar q hQ) with rfl | hqj
          · dsimp [rVar, r_nat]; omega
          · exact hq_vars j hqj
      · rw [RingHom.map_add, hp_const, constantCoeff_polyAntideriv, add_zero]
      · intro l hl; rw [map_sub]; by_cases hlr : l.1 = r_nat
        · rw [show l = rVar.1 from Fin.ext hlr, hCr_eq, coordDeriv_evalHigherPoly_ge_two,
            pderiv_polyAntideriv_self, sub_self]
        · have hgt : r_nat < l.1 := by dsimp [r_nat] at hlr ⊢; omega
          let lVar : {i : Fin n // 2 ≤ i.1} := ⟨l, by omega⟩
          rw [hC_prev l hgt]; change 0 - coordDeriv lVar.1 (evalHigherPoly Q_poly) = 0
          rw [coordDeriv_evalHigherPoly_ge_two, pderiv_polyAntideriv_eq_zero
            (fun h ↦ hlr (congrArg (fun v ↦ v.1.1) h)) (hq_pd lVar hgt), evalHigherPoly_zero,
            sub_zero]
      · rw [evalHigherPoly_add, add_assoc, add_sub_cancel, hXC]
  exact hmain m.1 m.2 hm k (by omega) hkm

/-- Unique forward polynomial decomposition of any weak-eventual identity `E_sec`. -/
theorem singleBlock_eventualIdentity_poly_decomp {E_sec : VF(n, U)}
    (hE : IsSingleBlockWeakEventualIdentity E_sec) :
    (∀ (hn : 0 < n) (l : Fin n), 0 < l.1 → coordDeriv l (compFun E_sec ⟨0, hn⟩) = 0) ∧
      (∀ h2 : 1 < n, IsPlanarSmoothFun (compFun E_sec ⟨1, h2⟩)) ∧
      ∀ (m : Fin n), 2 ≤ m.1 → ∃! q : CF(n, U) × CF(n, U),
        IsHomogPlanarPoly m.1 q.1 ∧ IsPlanarSmoothFun q.2 ∧ compFun E_sec m = q.1 + q.2 := by
  have hAtlas : IsSingleBlockAtlas E_sec :=
    (singleBlock_isPseudoeventualIdentity_iff_atlas U E_sec).1
      ((isSingleBlockWeakEventualIdentity_iff E_sec).1 hE)
  refine ⟨fun hn l hl ↦ hAtlas.coordDeriv_eq_zero_of_lt (by dsimp; omega),
    fun h2 l hl ↦ hAtlas.coordDeriv_eq_zero_of_lt (by dsimp; omega), fun m hm ↦ ?_⟩
  obtain ⟨P, C, hP, hC, heq⟩ := singleBlockAtlas_partial_poly_decomp hAtlas m hm hm le_rfl
  have hCp : IsPlanarSmoothFun C := fun l hl ↦ hC l (by omega)
  refine ⟨(P, C), ⟨hP, hCp, heq⟩, fun ⟨P', C'⟩ ⟨hP', hC', heq'⟩ ↦ ?_⟩
  obtain ⟨rfl, rfl⟩ := eq_of_isHomogPlanarPoly_add_isPlanarSmoothFun hP' hC' hP hCp
    (heq'.symm.trans heq); rfl

private def planarDerivAt (idx : ℕ) : Derivation ℝ (planarSubalgebra n U) (planarSubalgebra n U) :=
  let _ : Module ℝ (planarSubalgebra n U) := Algebra.toModule
  if h : idx < n then planarDeriv ⟨idx, h⟩ else 0
private theorem planarDerivAt_comm (a b : ℕ) (c : planarSubalgebra n U) :
    planarDerivAt a (planarDerivAt b c) = planarDerivAt b (planarDerivAt a c) := by
  dsimp only [planarDerivAt]; split_ifs with ha hb hb
  · exact planarDeriv_comm ⟨a, ha⟩ ⟨b, hb⟩ c
  · simp
  · simp
  · rfl

/-- Polynomial in `{i : Fin n // 2 ≤ i.1}` recursively generated by planar seeds `f`. -/
def singleBlockSeedPoly (f : Fin n → planarSubalgebra n U) (m : Fin n) :
    MvPolynomial {i : Fin n // 2 ≤ i.1} (planarSubalgebra n U) :=
  seedPolyAux (planarDerivAt 0) (planarDerivAt 1) f m.1 m.2
/-- Constant term of `singleBlockSeedPoly f m` equals `f m`. -/
@[simp] theorem constantCoeff_singleBlockSeedPoly (f : Fin n → planarSubalgebra n U) (m : Fin n) :
    MvPolynomial.constantCoeff (singleBlockSeedPoly f m) = f m :=
  constantCoeff_seedPolyAux _ _ f m.1 m.2
/-- Every variable in `singleBlockSeedPoly f m` has index `≤ m`. -/
theorem vars_singleBlockSeedPoly_le (f : Fin n → planarSubalgebra n U) (m : Fin n) :
    ∀ j ∈ (singleBlockSeedPoly f m).vars, j.1.1 ≤ m.1 := vars_seedPolyAux_le _ _ f m.1 m.2
/-- Smooth vector field on `U` constructed from planar seed functions `f`. -/
def singleBlockFromPlanarSeeds (f : Fin n → planarSubalgebra n U) : VF(n, U) :=
  ∑ m : Fin n, evalHigherPoly (singleBlockSeedPoly f m) • coordField U m
/-- Definitional unfolding of `singleBlockFromPlanarSeeds`. -/
theorem singleBlockFromPlanarSeeds_def (f : Fin n → planarSubalgebra n U) :
    singleBlockFromPlanarSeeds f =
      ∑ m : Fin n, evalHigherPoly (singleBlockSeedPoly f m) • coordField U m := (rfl)
/-- `m`-th coordinate component of `singleBlockFromPlanarSeeds f`. -/
@[simp] theorem compFun_singleBlockFromPlanarSeeds (f : Fin n → planarSubalgebra n U) (m : Fin n) :
    compFun (singleBlockFromPlanarSeeds f) m = evalHigherPoly (singleBlockSeedPoly f m) := by
  rw [singleBlockFromPlanarSeeds_def, compFun_sum, Finset.sum_eq_single m]
  · rw [compFun_smul, compFun_coordField_self, mul_one]
  · intro j _ hjm; rw [compFun_smul, compFun_coordField_of_ne U hjm.symm, mul_zero]
  · intro hm; exact absurd (Finset.mem_univ m) hm
/-- The first two components (`m < 2`) of `singleBlockFromPlanarSeeds f` equal the planar seeds. -/
theorem compFun_singleBlockFromPlanarSeeds_lt_two (f : Fin n → planarSubalgebra n U) {m : Fin n}
    (hm : m.1 < 2) : compFun (singleBlockFromPlanarSeeds f) m = (f m).1 := by
  rw [compFun_singleBlockFromPlanarSeeds, singleBlockSeedPoly, seedPolyAux.eq_def, dite_eq_left hm,
    evalHigherPoly_C]
/-- Subtracting `(f m).1` from `compFun (singleBlockFromPlanarSeeds f) m` yields an
`IsHomogPlanarPoly m.1` function. -/
theorem compFun_singleBlockFromPlanarSeeds_decomp (f : Fin n → planarSubalgebra n U) (m : Fin n) :
    IsHomogPlanarPoly m.1 (compFun (singleBlockFromPlanarSeeds f) m - (f m).1) := by
  refine ⟨singleBlockSeedPoly f m + MvPolynomial.C (-f m), fun j hj ↦ ?_, ?_, ?_⟩
  · rcases Finset.mem_union.1 (MvPolynomial.vars_add_subset _ _ hj) with hP | hC
    · exact vars_singleBlockSeedPoly_le f m j hP
    · rw [MvPolynomial.vars_C] at hC; exact absurd hC (Finset.notMem_empty j)
  · rw [RingHom.map_add, constantCoeff_singleBlockSeedPoly, MvPolynomial.constantCoeff_C,
      add_neg_cancel]
  · rw [compFun_singleBlockFromPlanarSeeds, evalHigherPoly_add, evalHigherPoly_C,
      Subalgebra.coe_neg, sub_eq_add_neg]

/-- Whenever `∂_1 f_0 = 0`, `singleBlockFromPlanarSeeds f` satisfies `IsSingleBlockAtlas`. -/
theorem singleBlockFromPlanarSeeds_isSingleBlockAtlas (f : Fin n → planarSubalgebra n U)
    (hf0 : ∀ (h0 : 0 < n) (h1 : 1 < n), coordDeriv ⟨1, h1⟩ (f ⟨0, h0⟩).1 = 0) :
    IsSingleBlockAtlas (singleBlockFromPlanarSeeds f) := by
  have hf0' : ∀ h0 : 0 < n, planarDerivAt 1 (f ⟨0, h0⟩) = 0 := fun h0 ↦ by
    dsimp only [planarDerivAt]; split_ifs with h1
    · exact Subtype.ext (by rw [coe_planarDeriv_apply]; exact hf0 h0 h1)
    · rfl
  rw [isSingleBlockAtlas_iff]; intro m l; by_cases hl0 : l.1 = 0
  · exact (singleBlockAtlasRHS_of_eq_zero _ hl0).symm
  · by_cases hl1 : l.1 = 1
    · by_cases hm0 : m.1 = 0
      · have eq1 : (f m).1 = (f ⟨0, by omega⟩).1 := congrArg (fun i ↦ (f i).1) (Fin.ext hm0)
        have eq2 : coordDeriv (U := U) l = coordDeriv ⟨1, by omega⟩ :=
          congrArg coordDeriv (Fin.ext hl1)
        rw [singleBlockAtlasRHS_of_gt _ (by omega),
          compFun_singleBlockFromPlanarSeeds_lt_two f (by omega), eq1, eq2]; exact hf0 _ _
      · exact (singleBlockAtlasRHS_of_eq_one _ hl1 (by omega)).symm
    · have hl2 : 2 ≤ l.1 := by omega
      let r : {i : Fin n // 2 ≤ i.1} := ⟨l, hl2⟩
      have hpd := congrArg (evalHigherPoly (n := n) (U := U))
        (seedPolyAux_pderiv (planarDerivAt_comm 0 1) f hf0' m.1 m.2 r)
      rw [← coordDeriv_evalHigherPoly_ge_two r, ← singleBlockSeedPoly,
        ← compFun_singleBlockFromPlanarSeeds] at hpd
      by_cases hlm : l.1 ≤ m.1
      · have hd1 : planarDerivAt (n := n) (U := U) 1 = planarDeriv ⟨1, by omega⟩ :=
          dite_eq_left (by omega)
        have hd0 : planarDerivAt (n := n) (U := U) 0 = planarDeriv ⟨0, by omega⟩ :=
          dite_eq_left (by omega)
        rw [hpd, dite_eq_left hlm, singleBlockAtlasRHS_of_le_of_pos _ (by omega) hlm]
        dsimp only [r]; simp only [compFun_singleBlockFromPlanarSeeds, singleBlockSeedPoly]
        rw [hd1, hd0, evalHigherPoly_add, evalHigherPoly_smul, evalHigherPoly_smul,
          ← planarPolyDeriv, ← planarPolyDeriv,
          ← coordDeriv_evalHigherPoly_lt_two (by dsimp; omega),
          ← coordDeriv_evalHigherPoly_lt_two (by dsimp; omega)]
        conv_rhs => rw [sub_eq_add_neg, ← neg_smul, neg_sub]
      · rw [hpd, dite_eq_right hlm, evalHigherPoly_zero,
          singleBlockAtlasRHS_of_gt _ (Nat.lt_of_not_le hlm)]

/-- `singleBlockFromPlanarSeeds f` is a pseudoeventual identity whenever `∂_1 f_0 = 0`. -/
theorem singleBlockFromPlanarSeeds_isPseudoeventualIdentity (f : Fin n → planarSubalgebra n U)
    (hf0 : ∀ (h0 : 0 < n) (h1 : 1 < n), coordDeriv ⟨1, h1⟩ (f ⟨0, h0⟩).1 = 0) :
    (singleBlockFManifold n U).IsPseudoeventualIdentity (singleBlockUnit n U)
      (singleBlockFromPlanarSeeds f) :=
  (singleBlock_isPseudoeventualIdentity_iff_atlas U _).2
    (singleBlockFromPlanarSeeds_isSingleBlockAtlas f hf0)

/-- Any `IsSingleBlockAtlas` solution with seeds `f` equals `singleBlockFromPlanarSeeds f`. -/
theorem eq_singleBlockFromPlanarSeeds_of_atlas {E_sec : VF(n, U)} (hE : IsSingleBlockAtlas E_sec)
    (f : Fin n → planarSubalgebra n U) (hf_lt : ∀ m : Fin n, m.1 < 2 → compFun E_sec m = (f m).1)
    (hf_ge : ∀ m : Fin n, 2 ≤ m.1 → IsHomogPlanarPoly m.1 (compFun E_sec m - (f m).1)) :
    E_sec = singleBlockFromPlanarSeeds f := by
  have hf0 : ∀ (h0 : 0 < n) (h1 : 1 < n), coordDeriv ⟨1, h1⟩ (f ⟨0, h0⟩).1 = 0 := fun h0 h1 ↦ by
    rw [← hf_lt ⟨0, h0⟩ (by dsimp; omega)]; exact hE.coordDeriv_eq_zero_of_lt (by dsimp; omega)
  have hS := singleBlockFromPlanarSeeds_isSingleBlockAtlas f hf0; rw [coordSection_ext_iff]
  suffices hind : ∀ (k : ℕ) (hk : k < n),
      compFun E_sec ⟨k, hk⟩ = compFun (singleBlockFromPlanarSeeds f) ⟨k, hk⟩ from
    fun m ↦ hind m.1 m.2
  intro k; induction k using Nat.strongRecOn with | ind k ih => ?_
  intro hk; by_cases hk2 : k < 2
  · rw [hf_lt ⟨k, hk⟩ hk2, compFun_singleBlockFromPlanarSeeds_lt_two f hk2]
  · refine sub_left_inj.1 (eq_of_isHomogPlanarPoly_and_coordDeriv_eq
      (hf_ge ⟨k, hk⟩ (Nat.le_of_not_lt hk2)) (compFun_singleBlockFromPlanarSeeds_decomp f ⟨k, hk⟩)
      fun r ↦ ?_)
    rw [map_sub, map_sub, (f ⟨k, hk⟩).2 r.1 r.2, sub_zero, sub_zero]
    by_cases hrk : r.1.1 ≤ k
    · have := r.2; rw [hE.coordDeriv_eq_of_le (by omega) hrk,
        hS.coordDeriv_eq_of_le (by omega) hrk, ih (k - r.1.1 + 1) (by omega) (by omega),
        ih (k - r.1.1) (by omega) (by omega)]
    · rw [hE.coordDeriv_eq_zero_of_lt (Nat.lt_of_not_le hrk),
        hS.coordDeriv_eq_zero_of_lt (Nat.lt_of_not_le hrk)]

private theorem cd_planar_mul {l : Fin n} (hl : 2 ≤ l.1) {c P : CF(n, U)}
    (hc : c ∈ planarSubalgebra n U) : coordDeriv l (c * P) = c * coordDeriv l P := by
  rw [(coordDeriv l).leibniz, hc l hl, smul_zero, add_zero, smul_eq_mul]

end PlanarPolynomials

/-- `singleBlockFromPlanarSeeds f` is an eventual identity whenever `∂_1 f_0 = 0` and `f_0 ≠ 0`. -/
theorem singleBlockFromPlanarSeeds_isEventualIdentity {n : ℕ} (hn : 0 < n) {U : Opens (EuclFin n)}
    (f : Fin n → planarSubalgebra n U)
    (hf0 : ∀ (h0 : 0 < n) (h1 : 1 < n), coordDeriv ⟨1, h1⟩ (f ⟨0, h0⟩).1 = 0)
    (hinv : ∀ x : U, (f ⟨0, hn⟩).1 x ≠ 0) :
    (singleBlockFManifold n U).IsEventualIdentity (singleBlockUnit n U)
      (singleBlockFromPlanarSeeds f) :=
  (singleBlock_isEventualIdentity_iff_atlas hn U _).2
    ⟨singleBlockFromPlanarSeeds_isSingleBlockAtlas f hf0,
      fun x ↦ by rw [compFun_singleBlockFromPlanarSeeds_lt_two f (by dsimp; omega)]; exact hinv x⟩

private lemma dim5_hmul {U : Opens (EuclFin 5)} (i : Fin 5) (a b : CF(5, U)) :
    coordDeriv i (a * b) = coordDeriv i a * b + a * coordDeriv i b := by
  rw [(coordDeriv i).leibniz, smul_eq_mul, smul_eq_mul, add_comm, mul_comm b]
private lemma dim5_cd_u {U : Opens (EuclFin 5)} {l : Fin 5} (hl : 2 ≤ l.1)
    (c : planarSubalgebra 5 U) (j : Fin 5) :
    coordDeriv l (c.1 * coordFun U j) = if l = j then c.1 else 0 := by
  rw [cd_planar_mul hl c.2]; split_ifs with h
  · rw [h, coordDeriv_coordFun_self, mul_one]
  · rw [coordDeriv_coordFun_of_ne U (Ne.symm h), mul_zero]
private lemma dim5_cd_u2sq {U : Opens (EuclFin 5)} {l : Fin 5} (hl : 2 ≤ l.1)
    (c : planarSubalgebra 5 U) :
    coordDeriv l (c.1 * coordFun U 2 ^ 2) = if l = 2 then (2 : ℝ) • c.1 * coordFun U 2 else 0 := by
  rw [cd_planar_mul hl c.2, sq, dim5_hmul]; split_ifs with h
  · rw [h, coordDeriv_coordFun_self, mul_one, one_mul]; ext x; simp only [ContMDiffMap.coe_add,
      ContMDiffMap.coe_mul, ContMDiffMap.coe_smul, Pi.add_apply, Pi.mul_apply, Pi.smul_apply,
      smul_eq_mul]; ring
  · rw [coordDeriv_coordFun_of_ne U (Ne.symm h), mul_zero, zero_mul, add_zero, mul_zero]
private lemma dim5_cd_u2cb {U : Opens (EuclFin 5)} {l : Fin 5} (hl : 2 ≤ l.1)
    (c : planarSubalgebra 5 U) :
    coordDeriv l (c.1 * coordFun U 2 ^ 3) =
      if l = 2 then (3 : ℝ) • c.1 * coordFun U 2 ^ 2 else 0 := by
  have h1 : coordFun U 2 ^ 2 = (1 : planarSubalgebra 5 U).1 * coordFun U 2 ^ 2 := (one_mul _).symm
  rw [cd_planar_mul hl c.2, pow_succ, dim5_hmul, h1, dim5_cd_u2sq hl (1 : planarSubalgebra 5 U)]
  split_ifs with h
  · rw [h, coordDeriv_coordFun_self, mul_one]; ext x; simp only [ContMDiffMap.coe_add,
      ContMDiffMap.coe_mul, ContMDiffMap.coe_pow, ContMDiffMap.coe_smul, Pi.add_apply,
      Pi.mul_apply, Pi.pow_apply, Pi.smul_apply, smul_eq_mul]; ring
  · rw [coordDeriv_coordFun_of_ne U (Ne.symm h), mul_zero, zero_mul, add_zero, mul_zero]
private lemma dim5_cd_u23 {U : Opens (EuclFin 5)} {l : Fin 5} (hl : 2 ≤ l.1)
    (c : planarSubalgebra 5 U) : coordDeriv l (c.1 * coordFun U 2 * coordFun U 3) =
      (if l = 2 then c.1 * coordFun U 3 else 0) + (if l = 3 then c.1 * coordFun U 2 else 0) := by
  rw [mul_assoc, cd_planar_mul hl c.2, dim5_hmul]; fin_cases l <;> simp
private lemma dim5_cd_lt_poly2 {U : Opens (EuclFin 5)} {i : Fin 5} (hi : i.1 < 2) (a b : CF(5, U)) :
    coordDeriv i (a * coordFun U 2 + b) = coordDeriv i a * coordFun U 2 + coordDeriv i b := by
  have h2 : (2 : Fin 5) ≠ i := fun h ↦ by subst h; omega
  rw [map_add, dim5_hmul, coordDeriv_coordFun_of_ne U h2, mul_zero, add_zero]
private lemma dim5_cd1_poly3 {U : Opens (EuclFin 5)} (a b c d : CF(5, U)) :
    coordDeriv 1 (a * coordFun U 3 + b * coordFun U 2 ^ 2 + c * coordFun U 2 + d) =
      coordDeriv 1 a * coordFun U 3 + coordDeriv 1 b * coordFun U 2 ^ 2 +
        coordDeriv 1 c * coordFun U 2 + coordDeriv 1 d := by
  have h12 : (2 : Fin 5) ≠ 1 := by decide
  rw [map_add, map_add, map_add, dim5_hmul, coordDeriv_coordFun_of_ne U (by decide), mul_zero,
    add_zero, dim5_hmul, sq, dim5_hmul, coordDeriv_coordFun_of_ne U h12, mul_zero, zero_mul,
    add_zero, mul_zero, add_zero, dim5_hmul, coordDeriv_coordFun_of_ne U h12, mul_zero, add_zero]
private lemma dim5_chk {U : Opens (EuclFin 5)} (f : Fin 5 → planarSubalgebra 5 U) (m : Fin 5)
    (P : (MP 5 U)) (hc : MvPolynomial.constantCoeff P = 0)
    (h2 : coordDeriv 2 (compFun (singleBlockFromPlanarSeeds f) m) = coordDeriv 2 (evalHigherPoly P))
    (h3 : coordDeriv 3 (compFun (singleBlockFromPlanarSeeds f) m) = coordDeriv 3 (evalHigherPoly P))
    (h4 : coordDeriv 4 (compFun (singleBlockFromPlanarSeeds f) m) =
      coordDeriv 4 (evalHigherPoly P)) :
    compFun (singleBlockFromPlanarSeeds f) m = evalHigherPoly P + (f m).1 :=
  eq_add_of_sub_eq <| eq_of_isHomogPlanarPoly_and_coordDeriv_eq
    (let ⟨p, _, hc', hp⟩ := compFun_singleBlockFromPlanarSeeds_decomp f m
     ⟨p, fun _ _ ↦ by omega, hc', hp⟩)
    ⟨P, fun j _ ↦ j.1.isLt.le, hc, rfl⟩ fun ⟨⟨rv, hrv⟩, _⟩ ↦ by
      rw [map_sub, (f m).2 ⟨rv, hrv⟩ ‹_›, sub_zero]; interval_cases rv <;> assumption

private lemma dim5_comp2 {U : Opens (EuclFin 5)} (f : Fin 5 → planarSubalgebra 5 U)
    (hf0 : coordDeriv 1 (f 0).1 = 0) : compFun (singleBlockFromPlanarSeeds f) 2 =
      ((2 : ℝ) • coordDeriv 1 (f 1).1 - coordDeriv 0 (f 0).1) * coordFun U 2 + (f 2).1 := by
  let E := singleBlockFromPlanarSeeds f
  have hE := singleBlockFromPlanarSeeds_isSingleBlockAtlas f fun _ _ ↦ hf0
  let c : planarSubalgebra 5 U := (2 : ℝ) • planarDeriv 1 (f 1) - planarDeriv 0 (f 0)
  have hc : c.1 = (2 : ℝ) • coordDeriv 1 (f 1).1 - coordDeriv 0 (f 0).1 := rfl
  have hQ : evalHigherPoly (MvPolynomial.C c * MvPolynomial.X ⟨2, by decide⟩) = c.1 * coordFun U 2
    := by simp only [evalHigherPoly_mul, evalHigherPoly_C, evalHigherPoly_X]
  have h := dim5_chk f 2 (MvPolynomial.C c * MvPolynomial.X ⟨2, by decide⟩)
    (by simp only [map_mul, MvPolynomial.constantCoeff_C, MvPolynomial.constantCoeff_X, mul_zero])
    ?_ ?_ ?_
  · rwa [hQ, hc] at h
  · have hr := hE.coordDeriv_eq_of_le (m := 2) (l := 2) (by decide) le_rfl
    change coordDeriv 2 (compFun E 2) = (2 : ℝ) • coordDeriv 1 (compFun E 1) -
      ((2 : ℝ) - 1) • coordDeriv 0 (compFun E 0) at hr
    rw [hr, compFun_singleBlockFromPlanarSeeds_lt_two f (by decide),
      compFun_singleBlockFromPlanarSeeds_lt_two f (by decide), hQ, dim5_cd_u (by decide) c]
    change _ = c.1; rw [hc]; ext x
    simp only [ContMDiffMap.coe_sub, ContMDiffMap.coe_smul, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul]; ring
  · rw [hE.coordDeriv_eq_zero_of_lt (m := 2) (l := 3) (by decide), hQ, dim5_cd_u (by decide)]; rfl
  · rw [hE.coordDeriv_eq_zero_of_lt (m := 2) (l := 4) (by decide), hQ, dim5_cd_u (by decide)]; rfl

private lemma dim5_comp3 {U : Opens (EuclFin 5)} (f : Fin 5 → planarSubalgebra 5 U)
    (hf0 : coordDeriv 1 (f 0).1 = 0) : compFun (singleBlockFromPlanarSeeds f) 3 =
      ((3 : ℝ) • coordDeriv 1 (f 1).1 - (2 : ℝ) • coordDeriv 0 (f 0).1) * coordFun U 3 +
        ((2 : ℝ) • coordDeriv 1 (coordDeriv 1 (f 1).1)) * coordFun U 2 ^ 2 +
        ((2 : ℝ) • coordDeriv 1 (f 2).1 - coordDeriv 0 (f 1).1) * coordFun U 2 + (f 3).1 := by
  let E := singleBlockFromPlanarSeeds f
  have hE := singleBlockFromPlanarSeeds_isSingleBlockAtlas f fun _ _ ↦ hf0
  have hd10 : coordDeriv (U := U) 1 (coordDeriv 0 (f 0).1) = 0 := by
    rw [coordDeriv_comm (U := U) 1 0, hf0, map_zero]
  let c₁ : planarSubalgebra 5 U := (3 : ℝ) • planarDeriv 1 (f 1) - (2 : ℝ) • planarDeriv 0 (f 0)
  let c₂ : planarSubalgebra 5 U := (2 : ℝ) • planarDeriv 1 (planarDeriv 1 (f 1))
  let c₃ : planarSubalgebra 5 U := (2 : ℝ) • planarDeriv 1 (f 2) - planarDeriv 0 (f 1)
  let Q : (MP 5 U) := MvPolynomial.C c₁ * MvPolynomial.X ⟨3, by decide⟩ +
    MvPolynomial.C c₂ * MvPolynomial.X ⟨2, by decide⟩ ^ 2 +
    MvPolynomial.C c₃ * MvPolynomial.X ⟨2, by decide⟩
  have hQ : evalHigherPoly Q = c₁.1 * coordFun U 3 + c₂.1 * coordFun U 2 ^ 2 +
      c₃.1 * coordFun U 2 := by
    simp only [Q, evalHigherPoly_add, evalHigherPoly_mul, evalHigherPoly_pow, evalHigherPoly_C,
      evalHigherPoly_X]
  have hc : MvPolynomial.constantCoeff Q = 0 := by
    simp only [Q, RingHom.map_add, RingHom.map_mul, map_pow, MvPolynomial.constantCoeff_C,
      MvPolynomial.constantCoeff_X, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero]
  have h := dim5_chk f 3 Q hc ?_ ?_ ?_
  · rwa [hQ] at h
  · have hr := hE.coordDeriv_eq_of_le (m := 3) (l := 2) (by decide) (by decide)
    change coordDeriv 2 (compFun E 3) = (2 : ℝ) • coordDeriv 1 (compFun E 2) -
      ((2 : ℝ) - 1) • coordDeriv 0 (compFun E 1) at hr
    rw [hr, dim5_comp2 f hf0, dim5_cd_lt_poly2 (by decide),
      compFun_singleBlockFromPlanarSeeds_lt_two f (by decide), hQ, map_add, map_add,
      dim5_cd_u (by decide), dim5_cd_u2sq (by decide), dim5_cd_u (by decide), map_sub,
      (coordDeriv (U := U) 1).map_smul, hd10, sub_zero]
    have hc₂ : c₂.1 = (2 : ℝ) • coordDeriv 1 (coordDeriv 1 (f 1).1) := rfl
    have hc₃ : c₃.1 = (2 : ℝ) • coordDeriv 1 (f 2).1 - coordDeriv 0 (f 1).1 := rfl
    change _ = 0 + (2 : ℝ) • c₂.1 * coordFun U 2 + c₃.1; rw [hc₂, hc₃]; ext x
    simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_sub, ContMDiffMap.coe_mul,
      ContMDiffMap.coe_smul, ContMDiffMap.coe_zero, Pi.add_apply, Pi.sub_apply, Pi.mul_apply,
      Pi.smul_apply, Pi.zero_apply, smul_eq_mul]; ring
  · have hr := hE.coordDeriv_eq_of_le (m := 3) (l := 3) (by decide) le_rfl
    change coordDeriv 3 (compFun E 3) = (3 : ℝ) • coordDeriv 1 (compFun E 1) -
      ((3 : ℝ) - 1) • coordDeriv 0 (compFun E 0) at hr
    rw [hr, compFun_singleBlockFromPlanarSeeds_lt_two f (by decide),
      compFun_singleBlockFromPlanarSeeds_lt_two f (by decide), hQ, map_add, map_add,
      dim5_cd_u (by decide), dim5_cd_u2sq (by decide), dim5_cd_u (by decide)]
    have hc₁ : c₁.1 = (3 : ℝ) • coordDeriv 1 (f 1).1 - (2 : ℝ) • coordDeriv 0 (f 0).1 := rfl
    change _ = c₁.1 + 0 + 0; rw [hc₁]; ext x
    simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_sub, ContMDiffMap.coe_smul,
      ContMDiffMap.coe_zero, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply,
      smul_eq_mul]; ring
  · rw [hE.coordDeriv_eq_zero_of_lt (m := 3) (l := 4) (by decide), hQ, map_add, map_add,
      dim5_cd_u (by decide), dim5_cd_u2sq (by decide), dim5_cd_u (by decide)]; simp

private lemma dim5_cd_poly4 {U : Opens (EuclFin 5)} {l : Fin 5} (hl : 2 ≤ l.1)
    (c₁ c₂ c₃ c₄ c₅ c₆ : planarSubalgebra 5 U) :
    coordDeriv l (c₁.1 * coordFun U 4 + c₂.1 * coordFun U 3 +
        c₃.1 * coordFun U 2 * coordFun U 3 + c₄.1 * coordFun U 2 ^ 3 +
        c₅.1 * coordFun U 2 ^ 2 + c₆.1 * coordFun U 2) =
      (if l = 4 then c₁.1 else 0) + (if l = 3 then c₂.1 else 0) +
        ((if l = 2 then c₃.1 * coordFun U 3 else 0) + (if l = 3 then c₃.1 * coordFun U 2 else 0)) +
        (if l = 2 then (3 : ℝ) • c₄.1 * coordFun U 2 ^ 2 else 0) +
        (if l = 2 then (2 : ℝ) • c₅.1 * coordFun U 2 else 0) + (if l = 2 then c₆.1 else 0) := by
  rw [map_add, map_add, map_add, map_add, map_add, dim5_cd_u hl c₁ 4, dim5_cd_u hl c₂ 3,
    dim5_cd_u23 hl c₃, dim5_cd_u2cb hl c₄, dim5_cd_u2sq hl c₅, dim5_cd_u hl c₆ 2]

private lemma dim5_comp4 {U : Opens (EuclFin 5)} (f : Fin 5 → planarSubalgebra 5 U)
    (hf0 : coordDeriv 1 (f 0).1 = 0) :
    compFun (singleBlockFromPlanarSeeds f) 4 =
      ((4 : ℝ) • coordDeriv 1 (f 1).1 - (3 : ℝ) • coordDeriv 0 (f 0).1) * coordFun U 4 +
      ((3 : ℝ) • coordDeriv 1 (f 2).1 - (2 : ℝ) • coordDeriv 0 (f 1).1) * coordFun U 3 +
      ((6 : ℝ) • coordDeriv 1 (coordDeriv 1 (f 1).1)) * coordFun U 2 * coordFun U 3 +
      (((4 : ℝ) / 3) • coordDeriv 1 (coordDeriv 1 (coordDeriv 1 (f 1).1))) * coordFun U 2 ^ 3 +
      (((1 : ℝ) / 2) • ((4 : ℝ) • coordDeriv 1 (coordDeriv 1 (f 2).1) -
        (4 : ℝ) • coordDeriv 0 (coordDeriv 1 (f 1).1) +
        coordDeriv 0 (coordDeriv 0 (f 0).1))) * coordFun U 2 ^ 2 +
      ((2 : ℝ) • coordDeriv 1 (f 3).1 - coordDeriv 0 (f 2).1) * coordFun U 2 + (f 4).1 := by
  let E := singleBlockFromPlanarSeeds f
  have hE := singleBlockFromPlanarSeeds_isSingleBlockAtlas f fun _ _ ↦ hf0
  have hd10 : coordDeriv (U := U) 1 (coordDeriv 0 (f 0).1) = 0 := by
    rw [coordDeriv_comm (U := U) 1 0, hf0, map_zero]
  let c₁ : planarSubalgebra 5 U := (4 : ℝ) • planarDeriv 1 (f 1) - (3 : ℝ) • planarDeriv 0 (f 0)
  let c₂ : planarSubalgebra 5 U := (3 : ℝ) • planarDeriv 1 (f 2) - (2 : ℝ) • planarDeriv 0 (f 1)
  let c₃ : planarSubalgebra 5 U := (6 : ℝ) • planarDeriv 1 (planarDeriv 1 (f 1))
  let c₄ : planarSubalgebra 5 U :=
    ((4 : ℝ) / 3) • planarDeriv 1 (planarDeriv 1 (planarDeriv 1 (f 1)))
  let c₅ : planarSubalgebra 5 U := ((1 : ℝ) / 2) • ((4 : ℝ) • planarDeriv 1 (planarDeriv 1 (f 2)) -
    (4 : ℝ) • planarDeriv 0 (planarDeriv 1 (f 1)) + planarDeriv 0 (planarDeriv 0 (f 0)))
  let c₆ : planarSubalgebra 5 U := (2 : ℝ) • planarDeriv 1 (f 3) - planarDeriv 0 (f 2)
  let Q : (MP 5 U) := MvPolynomial.C c₁ * MvPolynomial.X ⟨4, by decide⟩ +
    MvPolynomial.C c₂ * MvPolynomial.X ⟨3, by decide⟩ +
    MvPolynomial.C c₃ * MvPolynomial.X ⟨2, by decide⟩ * MvPolynomial.X ⟨3, by decide⟩ +
    MvPolynomial.C c₄ * MvPolynomial.X ⟨2, by decide⟩ ^ 3 +
    MvPolynomial.C c₅ * MvPolynomial.X ⟨2, by decide⟩ ^ 2 +
    MvPolynomial.C c₆ * MvPolynomial.X ⟨2, by decide⟩
  have hQ : evalHigherPoly Q = c₁.1 * coordFun U 4 + c₂.1 * coordFun U 3 +
      c₃.1 * coordFun U 2 * coordFun U 3 + c₄.1 * coordFun U 2 ^ 3 +
      c₅.1 * coordFun U 2 ^ 2 + c₆.1 * coordFun U 2 := by
    simp only [Q, evalHigherPoly_add, evalHigherPoly_mul, evalHigherPoly_pow, evalHigherPoly_C,
      evalHigherPoly_X]
  have hc : MvPolynomial.constantCoeff Q = 0 := by
    simp only [Q, RingHom.map_add, RingHom.map_mul, map_pow, MvPolynomial.constantCoeff_C,
      MvPolynomial.constantCoeff_X, zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 3 ≠ 0),
      mul_zero, add_zero]
  have hd2 : coordDeriv 2 (compFun E 4) = coordDeriv 2 (evalHigherPoly Q) := by
    have hr := hE.coordDeriv_eq_of_le (m := 4) (l := 2) (by decide) (by decide)
    change coordDeriv 2 (compFun E 4) = (2 : ℝ) • coordDeriv 1 (compFun E 3) -
      ((2 : ℝ) - 1) • coordDeriv 0 (compFun E 2) at hr
    rw [hr, dim5_comp3 f hf0, dim5_comp2 f hf0, dim5_cd1_poly3, dim5_cd_lt_poly2 (by decide),
      map_sub, (coordDeriv (U := U) 1).map_smul, (coordDeriv (U := U) 1).map_smul, hd10,
      smul_zero, sub_zero, (coordDeriv (U := U) 1).map_smul, map_sub,
      (coordDeriv (U := U) 1).map_smul, coordDeriv_comm (U := U) 1 0, map_sub,
      (coordDeriv (U := U) 0).map_smul, hQ, dim5_cd_poly4 (by decide) c₁ c₂ c₃ c₄ c₅ c₆]
    have hc₃ : c₃.1 = (6 : ℝ) • coordDeriv 1 (coordDeriv 1 (f 1).1) := rfl
    have hc₄ : c₄.1 = ((4 : ℝ) / 3) • coordDeriv 1 (coordDeriv 1 (coordDeriv 1 (f 1).1)) := rfl
    have hc₅ : c₅.1 = ((1 : ℝ) / 2) • ((4 : ℝ) • coordDeriv 1 (coordDeriv 1 (f 2).1) -
      (4 : ℝ) • coordDeriv 0 (coordDeriv 1 (f 1).1) + coordDeriv 0 (coordDeriv 0 (f 0).1)) := rfl
    have hc₆ : c₆.1 = (2 : ℝ) • coordDeriv 1 (f 3).1 - coordDeriv 0 (f 2).1 := rfl
    change _ = 0 + 0 + (c₃.1 * coordFun U 3 + 0) + (3 : ℝ) • c₄.1 * coordFun U 2 ^ 2 +
      (2 : ℝ) • c₅.1 * coordFun U 2 + c₆.1
    rw [hc₃, hc₄, hc₅, hc₆]; ext x; simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_sub,
      ContMDiffMap.coe_mul, ContMDiffMap.coe_pow, ContMDiffMap.coe_smul, ContMDiffMap.coe_zero,
      Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, Pi.smul_apply, Pi.zero_apply,
      smul_eq_mul]; ring
  have hd3 : coordDeriv 3 (compFun E 4) = coordDeriv 3 (evalHigherPoly Q) := by
    have hr := hE.coordDeriv_eq_of_le (m := 4) (l := 3) (by decide) (by decide)
    change coordDeriv 3 (compFun E 4) = (3 : ℝ) • coordDeriv 1 (compFun E 2) -
      ((3 : ℝ) - 1) • coordDeriv 0 (compFun E 1) at hr
    rw [hr, dim5_comp2 f hf0, compFun_singleBlockFromPlanarSeeds_lt_two f (by decide),
      dim5_cd_lt_poly2 (by decide), map_sub, (coordDeriv (U := U) 1).map_smul, hd10, sub_zero, hQ,
      dim5_cd_poly4 (by decide) c₁ c₂ c₃ c₄ c₅ c₆]
    have hc₂ : c₂.1 = (3 : ℝ) • coordDeriv 1 (f 2).1 - (2 : ℝ) • coordDeriv 0 (f 1).1 := rfl
    have hc₃ : c₃.1 = (6 : ℝ) • coordDeriv 1 (coordDeriv 1 (f 1).1) := rfl
    change _ = 0 + c₂.1 + (0 + c₃.1 * coordFun U 2) + 0 + 0 + 0
    rw [hc₂, hc₃]; ext x; simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_sub,
      ContMDiffMap.coe_mul, ContMDiffMap.coe_smul, ContMDiffMap.coe_zero, Pi.add_apply,
      Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]; ring
  have hd4 : coordDeriv 4 (compFun E 4) = coordDeriv 4 (evalHigherPoly Q) := by
    have hr := hE.coordDeriv_eq_of_le (m := 4) (l := 4) (by decide) le_rfl
    change coordDeriv 4 (compFun E 4) = (4 : ℝ) • coordDeriv 1 (compFun E 1) -
      ((4 : ℝ) - 1) • coordDeriv 0 (compFun E 0) at hr
    rw [hr, compFun_singleBlockFromPlanarSeeds_lt_two f (by decide),
      compFun_singleBlockFromPlanarSeeds_lt_two f (by decide), hQ,
      dim5_cd_poly4 (by decide) c₁ c₂ c₃ c₄ c₅ c₆]
    have hc₁ : c₁.1 = (4 : ℝ) • coordDeriv 1 (f 1).1 - (3 : ℝ) • coordDeriv 0 (f 0).1 := rfl
    change _ = c₁.1 + 0 + (0 + 0) + 0 + 0 + 0
    rw [hc₁]; ext x; simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_sub, ContMDiffMap.coe_smul,
      ContMDiffMap.coe_zero, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply,
      smul_eq_mul]; ring
  have h := dim5_chk f 4 Q hc hd2 hd3 hd4
  rwa [hQ] at h

/-- Explicit `5`D closed-form polynomial expressions for `singleBlockFromPlanarSeeds f`. -/
theorem compFun_singleBlockFromPlanarSeeds_dim5 {U : Opens (EuclFin 5)}
    (f : Fin 5 → planarSubalgebra 5 U) (hf0 : coordDeriv 1 (f 0).1 = 0) :
    let u₂ := coordFun U 2; let u₃ := coordFun U 3; let u₄ := coordFun U 4
    let d₀ := coordDeriv (U := U) 0; let d₁ := coordDeriv (U := U) 1
    compFun (singleBlockFromPlanarSeeds f) 0 = (f 0).1 ∧
      compFun (singleBlockFromPlanarSeeds f) 1 = (f 1).1 ∧
      compFun (singleBlockFromPlanarSeeds f) 2 = ((2 : ℝ) • d₁ (f 1).1 - d₀ (f 0).1) * u₂ +
        (f 2).1 ∧
      compFun (singleBlockFromPlanarSeeds f) 3 = ((3 : ℝ) • d₁ (f 1).1 - (2 : ℝ) • d₀ (f 0).1) *
        u₃ + ((2 : ℝ) • d₁ (d₁ (f 1).1)) * u₂ ^ 2 + ((2 : ℝ) • d₁ (f 2).1 - d₀ (f 1).1) * u₂ +
        (f 3).1 ∧
      compFun (singleBlockFromPlanarSeeds f) 4 = ((4 : ℝ) • d₁ (f 1).1 - (3 : ℝ) • d₀ (f 0).1) *
        u₄ + ((3 : ℝ) • d₁ (f 2).1 - (2 : ℝ) • d₀ (f 1).1) * u₃ +
        ((6 : ℝ) • d₁ (d₁ (f 1).1)) * u₂ * u₃ + (((4 : ℝ) / 3) • d₁ (d₁ (d₁ (f 1).1))) * u₂ ^ 3 +
        (((1 : ℝ) / 2) • ((4 : ℝ) • d₁ (d₁ (f 2).1) - (4 : ℝ) • d₀ (d₁ (f 1).1) +
          d₀ (d₀ (f 0).1))) * u₂ ^ 2 + ((2 : ℝ) • d₁ (f 3).1 - d₀ (f 2).1) * u₂ + (f 4).1 :=
  ⟨compFun_singleBlockFromPlanarSeeds_lt_two f (by decide),
    compFun_singleBlockFromPlanarSeeds_lt_two f (by decide),
    dim5_comp2 f hf0, dim5_comp3 f hf0, dim5_comp4 f hf0⟩

/-! ### 4. Regular `4`D Counterexample to Restricting `\hat{\mathcal{P}}_m` to `a_2`-Jets -/
section Erratum2Counterexample

/-- Subalgebra of `C^∞(U, ℝ)` generated by `a₂` and its iterated `(u^0, u^1)`-derivatives. -/
def planarJetSubalgebra {n : ℕ} {U : Opens (EuclFin n)} (h2 : 1 < n) (a₂ : CF(n, U)) :
    Subalgebra ℝ CF(n, U) :=
  Algebra.adjoin ℝ {g : CF(n, U) | ∃ ops : List Bool,
    g = ops.foldr (fun b h ↦ coordDeriv (if b then ⟨1, h2⟩ else ⟨0, by omega⟩) h) a₂}

/-- Smooth functions in `\hat{\mathcal{P}}_m`: polynomials in `u^j` (`2 ≤ j ≤ m`) over
`planarJetSubalgebra h2 a₂`. -/
def IsA2DerivHigherPoly {n : ℕ} {U : Opens (EuclFin n)} (h2 : 1 < n) (a₂ : CF(n, U)) (m : ℕ)
    (P : CF(n, U)) : Prop :=
  ∃ Q : MvPolynomial {i : Fin n // 2 ≤ i.1} (planarJetSubalgebra h2 a₂),
    (∀ j ∈ Q.vars, j.1.1 ≤ m) ∧
      P = MvPolynomial.aeval (fun j : {i : Fin n // 2 ≤ i.1} ↦ coordFun U j.1) Q

/-- When `a₂ = 1`, every `P` in `IsA2DerivHigherPoly h2 1 m` has `coordDeriv i P = 0` (`i < 2`). -/
theorem coordDeriv_eq_zero_of_isA2DerivHigherPoly_one {n : ℕ} {U : Opens (EuclFin n)} (h2 : 1 < n)
    {m : ℕ} {P : CF(n, U)} (hP : IsA2DerivHigherPoly h2 1 m P) {i : Fin n} (hi : i.1 < 2) :
    coordDeriv i P = 0 := by
  have hmem {g : CF(n, U)} (hg : g ∈ planarJetSubalgebra h2 (1 : CF(n, U))) :
      coordDeriv i g = 0 := by
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hg
    · rintro g ⟨ops, rfl⟩; induction ops with
      | nil => exact (coordDeriv i).map_one_eq_zero
      | cons b rest ih => dsimp only [List.foldr]; rw [coordDeriv_comm, ih, map_zero]
    · intro r; rw [Algebra.algebraMap_eq_smul_one, (coordDeriv i).map_smul,
        (coordDeriv i).map_one_eq_zero, smul_zero]
    · intro _ _ _ _ h₁ h₂; rw [map_add, h₁, h₂, add_zero]
    · intro _ _ _ _ h₁ h₂; rw [(coordDeriv i).leibniz, h₁, h₂, smul_zero, smul_zero, add_zero]
  rcases hP with ⟨Q, -, rfl⟩; induction Q using MvPolynomial.induction_on with
  | C c => rw [MvPolynomial.aeval_C]; exact hmem c.2
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
  | mul_X p j hp =>
    have hne : j.1 ≠ i := fun h ↦ by have := j.2; rw [h] at this; omega
    rw [map_mul, MvPolynomial.aeval_X, (coordDeriv i).leibniz, hp, coordDeriv_coordFun_of_ne U hne,
      smul_zero, smul_zero, add_zero]

/-- Open `4`D domain `{u ∈ ℝ⁴ | 0 < u_1}` on which `singleBlockFManifold 4` is regular. -/
def singleBlockSubdiagPosDomain4 : Opens (EuclFin 4) where
  carrier := {u : EuclFin 4 | 0 < u 1}
  is_open' := isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous

local notation "U₄" => singleBlockSubdiagPosDomain4

private def expCoord1Dim4 : CF(4, U₄) :=
  ⟨fun x ↦ Real.exp ((x : EuclFin 4) 1), (Real.contDiff_exp (n := ∞)).contMDiff.comp
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contMDiff.comp contMDiff_subtype_val)⟩

private theorem coordDeriv_expCoord1Dim4 (i : Fin 4) :
    coordDeriv i expCoord1Dim4 = if i = 1 then expCoord1Dim4 else 0 := by
  ext x; let g : EuclFin 4 → ℝ := Real.exp ∘ (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4))
  have hfg : (g ∘ (Subtype.val : U₄ → EuclFin 4)) = expCoord1Dim4 := rfl
  rw [coordDeriv_apply_single_of_eventuallyEq i expCoord1Dim4 (Filter.EventuallyEq.of_eq hfg)]
  have hgd : HasFDerivAt g
      (Real.exp ((x : EuclFin 4) 1) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4))) (x : EuclFin 4) :=
    (Real.hasDerivAt_exp ((x : EuclFin 4) 1)).comp_hasFDerivAt (x : EuclFin 4)
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).hasFDerivAt
  rw [hgd.fderiv, FunLike.coe_smul, Pi.smul_apply, EuclideanSpace.coe_proj, smul_eq_mul]
  change Real.exp ((x : EuclFin 4) 1) * (Pi.single i (1 : ℝ) : Fin 4 → ℝ) 1 = _
  by_cases hi : i = 1
  · subst hi; simp [expCoord1Dim4]
  · rw [ite_eq_right hi, Pi.single_eq_of_ne (Ne.symm hi), mul_zero]; rfl

/-- Explicit `4`D Manin eventual identity `∂_0 + e^{u_1} ∂_2 + 2 e^{u_1} u_2 ∂_3`. -/
def erratum2EventualIdentity4 : VF(4, singleBlockSubdiagPosDomain4) :=
  coordField U₄ 0 + expCoord1Dim4 • coordField U₄ 2 +
    ((2 : ℝ) • (expCoord1Dim4 * coordFun U₄ 2)) • coordField U₄ 3

/-- Explicit `4`D weak-eventual identity `∂_1 + u_0 e^{u_1} ∂_2 + 2 u_0 e^{u_1} u_2 ∂_3`. -/
def erratum2CommutingWeak4 : VF(4, singleBlockSubdiagPosDomain4) :=
  coordField U₄ 1 + (coordFun U₄ 0 * expCoord1Dim4) • coordField U₄ 2 +
    ((2 : ℝ) • (coordFun U₄ 0 * expCoord1Dim4 * coordFun U₄ 2)) • coordField U₄ 3

private theorem erratum2_comps :
    (compFun erratum2EventualIdentity4 0 = 1 ∧ compFun erratum2EventualIdentity4 1 = 0 ∧
      compFun erratum2EventualIdentity4 2 = expCoord1Dim4 ∧
      compFun erratum2EventualIdentity4 3 = (2 : ℝ) • (expCoord1Dim4 * coordFun U₄ 2)) ∧
    (compFun erratum2CommutingWeak4 0 = 0 ∧ compFun erratum2CommutingWeak4 1 = 1 ∧
      compFun erratum2CommutingWeak4 2 = coordFun U₄ 0 * expCoord1Dim4 ∧
      compFun erratum2CommutingWeak4 3 =
        (2 : ℝ) • (coordFun U₄ 0 * expCoord1Dim4 * coordFun U₄ 2)) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;>
    simp [erratum2EventualIdentity4, erratum2CommutingWeak4]

private theorem bracket_erratum2_eq_zero :
    (LieAlgebroid.tangent (IEuclFin 4) U₄).bracket
      erratum2EventualIdentity4 erratum2CommutingWeak4 = 0 := by
  obtain ⟨⟨he0, he1, he2, he3⟩, ⟨hv0, hv1, hv2, hv3⟩⟩ := erratum2_comps
  rw [coordSection_ext_iff]; intro k; rw [compFun_bracket, compFun_zero, Fin.sum_univ_four]
  fin_cases k <;> simp [he0, he1, he2, he3, hv0, hv1, hv2, hv3, (coordDeriv _).map_one_eq_zero,
    (coordDeriv _).leibniz, coordDeriv_expCoord1Dim4, Algebra.smul_def]
  ring

/-- No weak-eventual identity `w` on `singleBlockSubdiagPosDomain4` commuting with
`erratum2EventualIdentity4` with `w^0 = 0, w^1 = 1` decomposes `w^3 = P + C` with
`∂_0 P = 0` and `∂_2 C = 0`. -/
theorem not_decomp_of_commuting_weak_dim4 (w : VF(4, singleBlockSubdiagPosDomain4))
    (hw : IsSingleBlockWeakEventualIdentity w) (hw0 : compFun w 0 = 0) (hw1 : compFun w 1 = 1)
    (hcomm : (LieAlgebroid.tangent (IEuclFin 4) singleBlockSubdiagPosDomain4).bracket
      erratum2EventualIdentity4 w = 0) :
    ¬ ∃ P C : CF(4, singleBlockSubdiagPosDomain4),
      coordDeriv 0 P = 0 ∧ coordDeriv 2 C = 0 ∧ compFun w 3 = P + C := by
  have hwA : IsSingleBlockAtlas w :=
    (singleBlock_isPseudoeventualIdentity_iff_atlas _ w).1
      ((isSingleBlockWeakEventualIdentity_iff w).1 hw)
  obtain ⟨⟨he0, he1, he2, _⟩, _⟩ := erratum2_comps
  have hw2_d2 : coordDeriv 2 (compFun w 2) = 0 := by
    have h := hwA.coordDeriv_eq_of_le (m := 2) (l := 2) (by decide) le_rfl
    change coordDeriv 2 (compFun w 2) =
      (2 : ℝ) • coordDeriv 1 (compFun w 1) - ((2 : ℝ) - 1) • coordDeriv 0 (compFun w 0) at h
    rwa [hw1, hw0, (coordDeriv 1).map_one_eq_zero, map_zero, smul_zero, smul_zero, sub_zero] at h
  have hw2_d0 : coordDeriv 0 (compFun w 2) = expCoord1Dim4 := by
    have hbr := congrArg (fun Z ↦ compFun Z 2) hcomm
    rw [compFun_bracket, compFun_zero, Fin.sum_univ_four] at hbr
    simp only [he0, he1, he2, hw0, hw1, hw2_d2, hwA.coordDeriv_eq_zero_of_lt (by decide :
      (2 : Fin 4).1 < (3 : Fin 4).1), coordDeriv_expCoord1Dim4, ↓reduceIte,
      (by decide : (0 : Fin 4) ≠ 1), (by decide : (2 : Fin 4) ≠ 1), (by decide : (3 : Fin 4) ≠ 1),
      one_mul, zero_mul, mul_zero, sub_zero, zero_sub, add_zero] at hbr
    exact sub_eq_zero.1 (by simpa [sub_eq_add_neg] using hbr)
  have hw3_d2 : coordDeriv 2 (compFun w 3) = (2 : ℝ) • coordDeriv 1 (compFun w 2) := by
    have h := hwA.coordDeriv_eq_of_le (m := 3) (l := 2) (by decide) (by decide)
    change coordDeriv 2 (compFun w 3) =
      (2 : ℝ) • coordDeriv 1 (compFun w 2) - ((2 : ℝ) - 1) • coordDeriv 0 (compFun w 1) at h
    rwa [hw1, (coordDeriv 0).map_one_eq_zero, smul_zero, sub_zero] at h
  have hmixed : coordDeriv 0 (coordDeriv 2 (compFun w 3)) = (2 : ℝ) • expCoord1Dim4 := by
    rw [hw3_d2, (coordDeriv 0).map_smul, coordDeriv_comm 0 1, hw2_d0, coordDeriv_expCoord1Dim4]
    simp
  rintro ⟨P, C, hP0, hC2, hsum⟩
  have hzero : coordDeriv 0 (coordDeriv 2 (compFun w 3)) = 0 := by
    rw [hsum, map_add, map_add, coordDeriv_comm 0 2 P, hP0, hC2, map_zero, map_zero, add_zero]
  let p₀ : U₄ := ⟨EuclideanSpace.single (1 : Fin 4) (1 : ℝ), by
    change 0 < (Pi.single (1 : Fin 4) (1 : ℝ) : Fin 4 → ℝ) 1; simp⟩
  have hval : (2 : ℝ) * Real.exp ((p₀ : EuclFin 4) 1) = 0 :=
    congrArg (fun g : CF(4, U₄) ↦ g p₀) (hmixed.symm.trans hzero)
  linarith [Real.exp_pos ((p₀ : EuclFin 4) 1)]

/-- Complete `4`D regular counterexample to restricting `\hat{\mathcal{P}}_m` to `a_2`-jets. -/
theorem lemma2_11_a2_deriv_poly_counterexample :
    let U₄ := singleBlockSubdiagPosDomain4
    let E₄ := erratum2EventualIdentity4
    let v₂ := erratum2CommutingWeak4
    Nonempty U₄ ∧ (singleBlockFManifold 4 U₄).IsRegular (singleBlockEuler 4 U₄) ∧
      (singleBlockFManifold 4 U₄).IsManinEventualIdentity (singleBlockUnit 4 U₄) E₄ ∧
      IsSingleBlockWeakEventualIdentity v₂ ∧
      compFun v₂ 0 = 0 ∧ compFun v₂ 1 = 1 ∧ (∀ x : U₄, compFun v₂ 1 x ≠ 0) ∧
      (LieAlgebroid.tangent (IEuclFin 4) U₄).bracket E₄ v₂ = 0 ∧
      (¬ ∃ P C : CF(4, U₄), IsA2DerivHigherPoly (by decide : 1 < 4) (compFun v₂ 1) 3 P ∧
        (∀ l : Fin 4, 1 < l.1 → coordDeriv l C = 0) ∧ compFun v₂ 3 = P + C) ∧
      (¬ ∃ P C : CF(4, U₄), coordDeriv 0 P = 0 ∧ coordDeriv 2 C = 0 ∧ compFun v₂ 3 = P + C) := by
  let p₀ : U₄ := ⟨EuclideanSpace.single (1 : Fin 4) (1 : ℝ), by
    change 0 < (Pi.single (1 : Fin 4) (1 : ℝ) : Fin 4 → ℝ) 1; simp⟩
  obtain ⟨⟨he0, he1, he2, he3⟩, ⟨hv0, hv1, hv2, hv3⟩⟩ := erratum2_comps
  have hE_at : IsSingleBlockAtlas erratum2EventualIdentity4 := by
    rw [isSingleBlockAtlas_iff]; intro m l; fin_cases m <;> fin_cases l <;>
      simp [singleBlockAtlasRHS_def, he0, he1, he2, he3, (coordDeriv _).map_one_eq_zero,
        (coordDeriv _).map_smul, (coordDeriv _).leibniz, coordDeriv_expCoord1Dim4]
  have hv_at : IsSingleBlockAtlas erratum2CommutingWeak4 := by
    rw [isSingleBlockAtlas_iff]; intro m l; fin_cases m <;> fin_cases l <;>
      simp [singleBlockAtlasRHS_def, hv0, hv1, hv2, hv3, (coordDeriv _).map_one_eq_zero,
        (coordDeriv _).map_smul, (coordDeriv _).leibniz, coordDeriv_expCoord1Dim4]
  have hE_manin : (singleBlockFManifold 4 U₄).IsManinEventualIdentity (singleBlockUnit 4 U₄)
      erratum2EventualIdentity4 :=
    (singleBlock_isManinEventualIdentity_iff_atlas (by decide : 0 < 4) U₄ _).2
      ⟨hE_at, fun _ ↦ by
        change compFun erratum2EventualIdentity4 0 _ ≠ 0; rw [he0]; exact one_ne_zero⟩
  have hv₂_weak : IsSingleBlockWeakEventualIdentity erratum2CommutingWeak4 :=
    (isSingleBlockWeakEventualIdentity_iff _).2
      ((singleBlock_isPseudoeventualIdentity_iff_atlas U₄ _).2 hv_at)
  have hno_weak := not_decomp_of_commuting_weak_dim4 erratum2CommutingWeak4 hv₂_weak hv0 hv1
    bracket_erratum2_eq_zero
  refine ⟨⟨p₀⟩, singleBlock_isRegular_of_ne_zero U₄ fun x _ ↦ x.2.ne', hE_manin, hv₂_weak, hv0,
    hv1, fun _ ↦ by rw [hv1]; exact one_ne_zero, bracket_erratum2_eq_zero, ?_, hno_weak⟩
  rintro ⟨P, C, hP, hC, hsum⟩; rw [hv1] at hP
  exact hno_weak ⟨P, C, coordDeriv_eq_zero_of_isA2DerivHigherPoly_one (by decide : 1 < 4) hP
    (by decide : (0 : Fin 4).1 < 2), hC 2 (by decide), hsum⟩

end Erratum2Counterexample

end Papers.arxiv_2407_06368
