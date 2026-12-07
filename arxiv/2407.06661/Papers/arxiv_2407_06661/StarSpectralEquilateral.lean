module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaïs Ammari, Eric Bonnetier, Alessandro
   Duca, "Networks of sign-changing metamaterials: existence and spectral properties",
   arXiv:2407.06661, https://arxiv.org/abs/2407.06661. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2407_06661.StarSpectralStd
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Complexification

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Basic.Denumerable
import Mathlib.Data.PNat.Equiv
import TauCeti.Topology.Algebra.Module.LinearPMap.GraphCore

/-!
# Standard Spectral Representation for Equilateral Star Networks

This module formalizes Section 5.1 of Ammari--Bonnetier--Duca
(`arXiv:2407.06661v2`) for equilateral star networks (`L j = 1`, `1 ≤ D < N`, `kMinus < 0`)
under standard Lean axioms: off-axis root exclusion, normalized modes
`φ^{r, n}`, `ρ^{r, n}`, `φ^{2n}`, `φ^{2n+1}`, and fundamental mode `ψ_fund`, and the complete
eigenbasis (`starEquilateralHilbertBasis`, Proposition `\label{base}` + counterexamples).
Remarks `\label{evolsyst1}` and `\label{evolsyst1_bis}` are formalized in the companion module
`Papers.arxiv_2407_06661.StarSpectralEquilateralEvolution`.

## Main declarations

* `Papers.arxiv_2407_06661.equilateralDispersion_re_or_im`
* `Papers.arxiv_2407_06661.posZeroSumSubspace` and
  `Papers.arxiv_2407_06661.negZeroSumSubspace`
* `Papers.arxiv_2407_06661.starEquilateralModeFamily` and
  `Papers.arxiv_2407_06661.mem_span_starEquilateralModeFamily_of_eigenvector`
* `Papers.arxiv_2407_06661.starEquilateralHilbertBasis` and
  `Papers.arxiv_2407_06661.exists_ne_zero_ortho_paperEquilateralSubmodes`

## Source correspondence

* Section 5.1 (`\label{spec_diff}`, `\eqref{condis}`, `\eqref{disp_rel}`, Proposition
  `\label{base}`).

## Formalization Notes

* Proposition `\label{base}` omits the fundamental `n = 0` mode (`a_0 ∈ (0, π)` for
  `|kMinus| > D / (N - D)`, `b_0 ∈ (0, π)` for `|kMinus| < D / (N - D)`, and the `λ = 0`
  harmonic mode for `|kMinus| = D / (N - D)`).
* Equation `\phi^{2n+1}_j` (L1040) writes `\sinh((b_n/s) x)` instead of `\sinh(b_n/s)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2407_06661

open MeasureTheory Set Filter TopologicalSpace intervalIntegral
open scoped ComplexConjugate InnerProductSpace RealInnerProductSpace Topology

/-! ### 1. Dispersion relation and complex root exclusion (L954--1000) -/

/-- Algebraic equivalence between the determinant condition (L955) and `\eqref{disp_rel}`
(L963) for `ξ = i s μ` (`s = √|kMinus|`, `kMinus < 0`, `1 ≤ D < N`, `μ ≠ 0`). -/
theorem equilateralDeterminant_eq_zero_iff {N D : ℕ} (_hD : 1 ≤ D) (hDN : D < N)
    {kMinus : ℝ} (hkM : kMinus < 0) {μ : ℂ} (hμ : μ ≠ 0) :
    (D : ℂ) * (Complex.I * (Real.sqrt |kMinus| : ℂ) * μ) *
        Complex.cos (Complex.I * (Real.sqrt |kMinus| : ℂ) * μ) * Complex.sin μ +
      ((N - D : ℕ) : ℂ) * (kMinus : ℂ) * μ *
        Complex.sin (Complex.I * (Real.sqrt |kMinus| : ℂ) * μ) * Complex.cos μ = 0 ↔
      Complex.cos μ * Complex.sinh ((Real.sqrt |kMinus| : ℂ) * μ) -
        (((D : ℝ) / (Real.sqrt |kMinus| * ((N : ℝ) - (D : ℝ))) : ℝ) : ℂ) *
          Complex.sin μ * Complex.cosh ((Real.sqrt |kMinus| : ℂ) * μ) = 0 := by
  set s : ℝ := Real.sqrt |kMinus|
  have hs : 0 < s := Real.sqrt_pos.2 (abs_pos.2 hkM.ne)
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
  have hs2 : (s : ℂ) ^ 2 = -(kMinus : ℂ) := by
    exact_mod_cast (by simpa [s, abs_of_neg hkM] using Real.sq_sqrt (abs_nonneg kMinus) :
      s ^ 2 = -kMinus)
  have hNDC : ((N : ℂ) - (D : ℂ)) ≠ 0 := by
    simpa only [← Complex.ofReal_natCast, ← Complex.ofReal_sub] using
      Complex.ofReal_ne_zero.2 (sub_ne_zero.2 (Nat.cast_lt.2 hDN).ne')
  have hcos : Complex.cos (Complex.I * (s : ℂ) * μ) = Complex.cosh ((s : ℂ) * μ) := by
    rw [mul_assoc, mul_comm Complex.I, Complex.cos_mul_I]
  have hsin : Complex.sin (Complex.I * (s : ℂ) * μ) = Complex.I * Complex.sinh ((s : ℂ) * μ) := by
    rw [mul_assoc, mul_comm Complex.I, Complex.sin_mul_I, mul_comm]
  have hfac : (D : ℂ) * (Complex.I * (s : ℂ) * μ) *
        Complex.cos (Complex.I * (s : ℂ) * μ) * Complex.sin μ +
      ((N - D : ℕ) : ℂ) * (kMinus : ℂ) * μ *
        Complex.sin (Complex.I * (s : ℂ) * μ) * Complex.cos μ =
      -(Complex.I * (s : ℂ) ^ 2 * ((N : ℂ) - (D : ℂ)) * μ) *
        (Complex.cos μ * Complex.sinh ((s : ℂ) * μ) -
          (((D : ℝ) / (s * ((N : ℝ) - (D : ℝ))) : ℝ) : ℂ) *
            Complex.sin μ * Complex.cosh ((s : ℂ) * μ)) := by
    rw [hcos, hsin, Nat.cast_sub hDN.le, show (kMinus : ℂ) = -(s : ℂ) ^ 2 by rw [hs2, neg_neg]]
    push_cast; field_simp [mul_ne_zero hsC hNDC]; ring
  rw [hfac, mul_eq_zero]; simp [Complex.I_ne_zero, hsC, hNDC, hμ]

/-- Specialization of `eq_zero_or_eq_zero_of_cos_mul_sinh_sub_sin_mul_cosh_eq_zero` to
`\eqref{disp_rel}` (L962--1000): every root `μ = a + i b` satisfies `a = 0 ∨ b = 0`. -/
theorem equilateralDispersion_re_or_im {N D : ℕ} (_hD : 1 ≤ D) (_hDN : D < N)
    {kMinus : ℝ} (hkM : kMinus < 0) {a b : ℝ}
    (h : Complex.cos ((a : ℂ) + (b : ℂ) * Complex.I) *
        Complex.sinh ((Real.sqrt |kMinus| : ℂ) * ((a : ℂ) + (b : ℂ) * Complex.I)) -
      (((D : ℝ) / (Real.sqrt |kMinus| * ((N : ℝ) - (D : ℝ))) : ℝ) : ℂ) *
        Complex.sin ((a : ℂ) + (b : ℂ) * Complex.I) *
        Complex.cosh ((Real.sqrt |kMinus| : ℂ) * ((a : ℂ) + (b : ℂ) * Complex.I)) = 0) :
    a = 0 ∨ b = 0 :=
  eq_zero_or_eq_zero_of_cos_mul_sinh_sub_sin_mul_cosh_eq_zero
    (Real.sqrt_pos.2 (abs_pos.2 hkM.ne)) h

/-! ### 2. Zero-sum subspaces and multiplicity families `φ^{r, n}`, `ρ^{r, n}` (L929--940) -/

private def zeroSumSubspace {N : ℕ} (p : Fin N → Prop) :
    Submodule ℝ (EuclideanSpace ℝ (Fin N)) where
  carrier := {v | (∀ j : Fin N, ¬ p j → v j = 0) ∧ ∑ j : Fin N, v j = 0}
  zero_mem' := ⟨fun _ _ ↦ rfl, by simp⟩
  add_mem' := fun {u v} hu hv ↦ ⟨fun j hj ↦ by simp [hu.1 j hj, hv.1 j hj],
    by simp [PiLp.add_apply, Finset.sum_add_distrib, hu.2, hv.2]⟩
  smul_mem' := fun c {u} hu ↦ ⟨fun j hj ↦ by simp [hu.1 j hj],
    by simp [PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum, hu.2]⟩

/-- Subspace of vectors `v ∈ ℝ^N` supported on `j < D` with `∑ j, v j = 0` (L930--934). -/
def posZeroSumSubspace (N D : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin N)) :=
  zeroSumSubspace (fun j : Fin N ↦ j.val < D)

/-- Subspace of vectors `v ∈ ℝ^N` supported on `D ≤ j` with `∑ j, v j = 0` (L937--940). -/
def negZeroSumSubspace (N D : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin N)) :=
  zeroSumSubspace (fun j : Fin N ↦ ¬ j.val < D)

private lemma card_filter_lt {N D : ℕ} (hDN : D ≤ N) :
    (Finset.univ.filter (fun j : Fin N ↦ j.val < D)).card = D :=
  (Finset.card_bij' (fun j hj ↦ (⟨j.val, (Finset.mem_filter.1 hj).2⟩ : Fin D))
    (fun i _ ↦ (⟨i.val, lt_of_lt_of_le i.isLt hDN⟩ : Fin N)) (fun _ _ ↦ Finset.mem_univ _)
    (fun i _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, i.isLt⟩)
    (fun _ _ ↦ Fin.ext rfl) (fun _ _ ↦ Fin.ext rfl)).trans (by simp)

private lemma card_filter_not_lt {N D : ℕ} (hDN : D ≤ N) :
    (Finset.univ.filter (fun j : Fin N ↦ ¬ j.val < D)).card = N - D :=
  (Finset.card_bij'
    (fun j hj ↦ (⟨j.val - D, by have := not_lt.1 (Finset.mem_filter.1 hj).2; omega⟩ :
      Fin (N - D)))
    (fun i _ ↦ (⟨D + i.val, by omega⟩ : Fin N)) (fun _ _ ↦ Finset.mem_univ _)
    (fun i _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp⟩)
    (fun j hj ↦ Fin.ext <| by have := not_lt.1 (Finset.mem_filter.1 hj).2; dsimp; omega)
    (fun i _ ↦ Fin.ext <| by dsimp; omega)).trans (by simp)

private lemma finrank_zeroSum_subspace {N : ℕ} (p : Fin N → Prop) [DecidablePred p]
    (hp : 1 ≤ (Finset.univ.filter p).card) :
    Module.finrank ℝ (zeroSumSubspace p) = (Finset.univ.filter p).card - 1 := by
  let s := Finset.univ.filter p
  let sumMap : (s → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun w ↦ ∑ i : s, w i, map_add' := fun _ _ ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [Finset.mul_sum] }
  have hrange : LinearMap.range sumMap = ⊤ := eq_top_iff.2 fun r _ ↦ by
    obtain ⟨i₀, hi₀⟩ := Finset.card_pos.1 hp; exact ⟨Pi.single ⟨i₀, hi₀⟩ r, by simp [sumMap]⟩
  have hrk := LinearMap.finrank_range_add_finrank_ker sumMap
  rw [hrange, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_coe,
    Module.finrank_self] at hrk
  let e : zeroSumSubspace p ≃ₗ[ℝ] LinearMap.ker sumMap :=
    { toFun := fun v ↦ ⟨fun i : s ↦ v.1 i.1, by
        change ∑ i : s, v.1 i.1 = 0
        rw [Finset.sum_coe_sort s (fun j ↦ v.1 j), Finset.sum_subset
          (Finset.filter_subset p Finset.univ) fun j _ hj ↦ v.2.1 j (by simpa [s] using hj)]
        exact v.2.2⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      invFun := fun w ↦ ⟨WithLp.toLp 2 (fun j : Fin N ↦ if h : j ∈ s then w.1 ⟨j, h⟩ else 0),
        ⟨fun j hj ↦ by simp [s, hj], by
          have hsub : (∑ j : Fin N, if h : j ∈ s then w.1 ⟨j, h⟩ else 0) = ∑ i : s, w.1 i := by
            let g : Fin N → ℝ := fun j ↦ if h : j ∈ s then w.1 ⟨j, h⟩ else 0
            have hg : ∑ j : Fin N, g j = ∑ j ∈ s, g j :=
              (Finset.sum_subset (Finset.filter_subset p Finset.univ) fun j _ hj ↦ by
                simp only [g, s, hj, ↓reduceDIte]).symm
            calc ∑ j : Fin N, g j = ∑ j ∈ s, g j := hg
              _ = ∑ i : s, g i.1 := (Finset.sum_coe_sort s g).symm
              _ = ∑ i : s, w.1 i := Finset.sum_congr rfl fun i _ ↦ by
                simp only [g, i.2, ↓reduceDIte]
          exact hsub.trans w.2⟩⟩
      left_inv := fun v ↦ Subtype.ext <| PiLp.ext fun j ↦ by
        by_cases hj : j ∈ s
        · simp only [hj, ↓reduceDIte]
        · simp only [hj, ↓reduceDIte]; exact (v.2.1 j (by simpa [s] using hj)).symm
      right_inv := fun w ↦ Subtype.ext <| funext fun i ↦ by simp only [i.2, ↓reduceDIte] }
  rw [LinearEquiv.finrank_eq e]
  change Module.finrank ℝ (LinearMap.ker sumMap) = s.card - 1; omega

/-- Dimension formula `finrank ℝ (posZeroSumSubspace N D) = D - 1` when `1 ≤ D ≤ N`. -/
theorem finrank_posZeroSumSubspace {N D : ℕ} (hD : 1 ≤ D) (hDN : D ≤ N) :
    Module.finrank ℝ (posZeroSumSubspace N D) = D - 1 := by
  have h1 := card_filter_lt hDN
  exact (finrank_zeroSum_subspace _ (by rw [h1]; exact hD)).trans (by rw [h1])

/-- Dimension formula `finrank ℝ (negZeroSumSubspace N D) = N - D - 1` when `D < N`. -/
theorem finrank_negZeroSumSubspace {N D : ℕ} (hDN : D < N) :
    Module.finrank ℝ (negZeroSumSubspace N D) = N - D - 1 := by
  have h1 := card_filter_not_lt hDN.le
  exact (finrank_zeroSum_subspace _ (by rw [h1]; exact Nat.sub_pos_of_lt hDN)).trans (by rw [h1])

private lemma starH2HatToL2_zero {N : ℕ} (L : Fin N → ℝ) : starH2HatToL2 L 0 = 0 :=
  PiLp.ext fun j ↦ by rw [starH2HatToL2_apply, Pi.zero_apply, map_zero, map_zero]; rfl

private lemma sqrt_two_smul_edgeValueL2_w1pSin (n : ℕ) :
    Real.sqrt 2 • edgeValueL2 1 (w1pSin zero_lt_one (((n + 1 : ℕ) : ℝ) * Real.pi)) =
      intervalSineHilbertBasis zero_lt_one n := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_smul (Real.sqrt 2)
      (edgeValueL2 1 (w1pSin zero_lt_one (((n + 1 : ℕ) : ℝ) * Real.pi))),
    edgeValueL2_ae_eq_edgeRepC0 zero_lt_one (w1pSin zero_lt_one (((n + 1 : ℕ) : ℝ) * Real.pi)),
    coeFn_intervalSineHilbertBasis zero_lt_one n, ae_restrict_mem measurableSet_Ioo]
    with x hx1 hx2 hx3 hxIoo
  rw [hx1, Pi.smul_apply, smul_eq_mul, hx2,
    projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hxIoo), edgeRepC0_w1pSin, hx3]; norm_num

/-- `H²` lift of the Dirichlet-decoupled positive-edge mode `φ^{r, n}` (`L = 1`, `j < D`). -/
def starEqPhiHat (N D : ℕ) (r : Fin (Module.finrank ℝ (posZeroSumSubspace N D))) (n : ℕ) :
    StarH2Hat (fun _ : Fin N ↦ (1 : ℝ)) := fun j ↦
  (Real.sqrt 2 * (stdOrthonormalBasis ℝ (posZeroSumSubspace N D) r :
      EuclideanSpace ℝ (Fin N)) j) • w22Sin zero_lt_one (((n + 1 : ℕ) : ℝ) * Real.pi)

/-- Normalized positive-edge mode `φ^{r, n} ∈ StarL2 (fun _ ↦ 1)`, eigenvalue `((n+1)π)^2`. -/
def starEqPhiMode (N D : ℕ) (r : Fin (Module.finrank ℝ (posZeroSumSubspace N D))) (n : ℕ) :
    StarL2 (fun _ : Fin N ↦ (1 : ℝ)) :=
  starH2HatToL2 (fun _ : Fin N ↦ (1 : ℝ)) (starEqPhiHat N D r n)

lemma starEqPhiMode_apply (N D : ℕ) (r : Fin (Module.finrank ℝ (posZeroSumSubspace N D)))
    (n : ℕ) (j : Fin N) :
    starEqPhiMode N D r n j =
      ((stdOrthonormalBasis ℝ (posZeroSumSubspace N D) r : EuclideanSpace ℝ (Fin N)) j) •
        intervalSineHilbertBasis zero_lt_one n := by
  rw [starEqPhiMode, starH2HatToL2_apply]; dsimp only [starEqPhiHat]
  rw [map_smul, map_smul, edgeH2ToH1_w22Sin, ← sqrt_two_smul_edgeValueL2_w1pSin n, smul_smul,
    mul_comm (Real.sqrt 2)]

/-- `H²` lift of the Dirichlet-decoupled negative-edge mode `ρ^{r, n}` (`L = 1`, `D ≤ j`). -/
def starEqRhoHat (N D : ℕ) (r : Fin (Module.finrank ℝ (negZeroSumSubspace N D))) (n : ℕ) :
    StarH2Hat (fun _ : Fin N ↦ (1 : ℝ)) := fun j ↦
  (Real.sqrt 2 * (stdOrthonormalBasis ℝ (negZeroSumSubspace N D) r :
      EuclideanSpace ℝ (Fin N)) j) • w22Sin zero_lt_one (((n + 1 : ℕ) : ℝ) * Real.pi)

/-- Normalized negative-edge mode `ρ^{r, n} ∈ StarL2 (fun _ ↦ 1)`, eigenvalue `k⁻((n+1)π)^2`. -/
def starEqRhoMode (N D : ℕ) (r : Fin (Module.finrank ℝ (negZeroSumSubspace N D))) (n : ℕ) :
    StarL2 (fun _ : Fin N ↦ (1 : ℝ)) :=
  starH2HatToL2 (fun _ : Fin N ↦ (1 : ℝ)) (starEqRhoHat N D r n)

lemma starEqRhoMode_apply (N D : ℕ) (r : Fin (Module.finrank ℝ (negZeroSumSubspace N D)))
    (n : ℕ) (j : Fin N) :
    starEqRhoMode N D r n j =
      ((stdOrthonormalBasis ℝ (negZeroSumSubspace N D) r : EuclideanSpace ℝ (Fin N)) j) •
        intervalSineHilbertBasis zero_lt_one n := by
  rw [starEqRhoMode, starH2HatToL2_apply]; dsimp only [starEqRhoHat]
  rw [map_smul, map_smul, edgeH2ToH1_w22Sin, ← sqrt_two_smul_edgeValueL2_w1pSin n, smul_smul,
    mul_comm (Real.sqrt 2)]

private lemma inner_zeroSumMode_ite {N : ℕ} (S : Submodule ℝ (EuclideanSpace ℝ (Fin N)))
    (f : Fin (Module.finrank ℝ S) → ℕ → StarL2 (fun _ : Fin N ↦ (1 : ℝ)))
    (hf : ∀ r n j, f r n j =
      ((stdOrthonormalBasis ℝ S r : EuclideanSpace ℝ (Fin N)) j) •
        intervalSineHilbertBasis zero_lt_one n)
    (r₁ : Fin (Module.finrank ℝ S)) (n₁ : ℕ) (r₂ : Fin (Module.finrank ℝ S)) (n₂ : ℕ) :
    ⟪f r₁ n₁, f r₂ n₂⟫_ℝ = if (r₁, n₁) = (r₂, n₂) then 1 else 0 := by
  rw [inner_starL2_eq_sum]; simp_rw [hf, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
    orthonormal_iff_ite.mp (intervalSineHilbertBasis zero_lt_one).orthonormal n₁ n₂]
  have hin : (∑ j : Fin N,
      (stdOrthonormalBasis ℝ S r₁ : EuclideanSpace ℝ (Fin N)) j *
        (stdOrthonormalBasis ℝ S r₂ : EuclideanSpace ℝ (Fin N)) j) =
      if r₁ = r₂ then 1 else 0 := by
    rw [← orthonormal_iff_ite.mp (stdOrthonormalBasis ℝ S).orthonormal r₁ r₂]
    change _ = ⟪(stdOrthonormalBasis ℝ S r₁ : EuclideanSpace ℝ (Fin N)),
      (stdOrthonormalBasis ℝ S r₂ : EuclideanSpace ℝ (Fin N))⟫_ℝ
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [RCLike.inner_apply, mul_comm]
  by_cases hn : n₁ = n₂ <;> simp [hn, hin]

lemma orthonormal_starEqPhiMode (N D : ℕ) :
    Orthonormal ℝ (fun p : Fin (Module.finrank ℝ (posZeroSumSubspace N D)) × ℕ ↦
      starEqPhiMode N D p.1 p.2) :=
  orthonormal_iff_ite.mpr fun p q ↦ inner_zeroSumMode_ite (posZeroSumSubspace N D)
    (starEqPhiMode N D) (starEqPhiMode_apply N D) p.1 p.2 q.1 q.2

lemma orthonormal_starEqRhoMode (N D : ℕ) :
    Orthonormal ℝ (fun p : Fin (Module.finrank ℝ (negZeroSumSubspace N D)) × ℕ ↦
      starEqRhoMode N D p.1 p.2) :=
  orthonormal_iff_ite.mpr fun p q ↦ inner_zeroSumMode_ite (negZeroSumSubspace N D)
    (starEqRhoMode N D) (starEqRhoMode_apply N D) p.1 p.2 q.1 q.2

private lemma zeroSumMode_mem_domain_and_eig {N : ℕ} (D : ℕ) (kMinus : ℝ)
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin N))) (c : ℝ) (hsum : ∀ v ∈ S, ∑ j : Fin N, v j = 0)
    (hc : ∀ v ∈ S, ∀ j : Fin N, twoPhaseConductivity D kMinus j * v j = c * v j)
    (r : Fin (Module.finrank ℝ S)) (n : ℕ) :
    let U : StarH2Hat (fun _ : Fin N ↦ (1 : ℝ)) := fun j ↦
      (Real.sqrt 2 * (stdOrthonormalBasis ℝ S r : EuclideanSpace ℝ (Fin N)) j) •
        w22Sin zero_lt_one (((n + 1 : ℕ) : ℝ) * Real.pi)
    let ψ := starH2HatToL2 (fun _ : Fin N ↦ (1 : ℝ)) U
    ∃ hm : ψ ∈ (starStdOperator (fun _ : Fin N ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) D kMinus).domain,
      starStdOperator (fun _ : Fin N ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) D kMinus ⟨ψ, hm⟩ =
        (c * (((n + 1 : ℕ) : ℝ) * Real.pi) ^ 2) • ψ := by
  let v := stdOrthonormalBasis ℝ S r; let ω : ℝ := ((n + 1 : ℕ) : ℝ) * Real.pi
  let U : StarH2Hat (fun _ : Fin N ↦ (1 : ℝ)) := fun j ↦
    (Real.sqrt 2 * (v : EuclideanSpace ℝ (Fin N)) j) • w22Sin zero_lt_one ω
  have hsin : Real.sin ω = 0 := by simpa [ω] using Real.sin_nat_mul_pi (n + 1)
  have hH10 : starH2HatToH1Hat (fun _ : Fin N ↦ (1 : ℝ)) U ∈
      starH10Submodule (fun _ : Fin N ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) :=
    mem_starH10Submodule_iff.mpr ⟨fun i j ↦ by
      have htr (l : Fin N) : edgeTraceL zero_lt_one
          (starH2HatToH1Hat (fun _ : Fin N ↦ (1 : ℝ)) U l) = 0 := by
        rw [starH2HatToH1Hat_apply]; dsimp only [U]
        rw [map_smul, map_smul, edgeH2ToH1_w22Sin, edgeTraceL_w1pSin, mul_one, hsin, smul_zero]
      exact (htr i).trans (htr j).symm, fun j ↦ by
      rw [starH2HatToH1Hat_apply]; dsimp only [U]
      rw [map_smul, map_smul, edgeH2ToH1_w22Sin, edgeTrace0_w1pSin, smul_zero]⟩
  have hK : ∑ j : Fin N, twoPhaseConductivity D kMinus j *
      edgeH2DerivTraceL zero_lt_one (U j) = 0 := by
    have ht (j : Fin N) : twoPhaseConductivity D kMinus j * edgeH2DerivTraceL zero_lt_one (U j) =
        (c * Real.sqrt 2 * (ω * Real.cos ω)) * (v : EuclideanSpace ℝ (Fin N)) j := by
      dsimp only [U]; rw [map_smul, edgeH2DerivTraceL_w22Sin, mul_one, smul_eq_mul]
      linear_combination (Real.sqrt 2 * (ω * Real.cos ω)) * hc v.1 v.2 j
    simp_rw [ht, ← Finset.mul_sum, hsum v.1 v.2, mul_zero]
  have hm : starH2HatToL2 (fun _ : Fin N ↦ (1 : ℝ)) U ∈
      (starStdOperator (fun _ : Fin N ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) D kMinus).domain :=
    (starStdOperator_domain _ _ _ _).symm ▸ starH2HatToL2_mem_starOperatorDomainSubmodule hH10 hK
  refine ⟨hm, PiLp.ext fun j ↦ ?_⟩
  rw [starStdOperator_apply_of_lift hm j, PiLp.smul_apply, starH2HatToL2_apply]; dsimp only [U]
  rw [map_smul, edgeSecondDerivL2_w22Sin, map_smul, map_smul, edgeH2ToH1_w22Sin,
    smul_smul, smul_smul, ← neg_smul, smul_smul]
  congr 1; linear_combination (Real.sqrt 2 * ω ^ 2) * hc v.1 v.2 j

lemma starEqPhiMode_mem_domain_and_eig {N : ℕ} (D : ℕ) (kMinus : ℝ)
    (r : Fin (Module.finrank ℝ (posZeroSumSubspace N D))) (n : ℕ) :
    ∃ hm : starEqPhiMode N D r n ∈
        (starStdOperator (fun _ : Fin N ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) D kMinus).domain,
      starStdOperator (fun _ : Fin N ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) D kMinus
          ⟨starEqPhiMode N D r n, hm⟩ =
        ((((n + 1 : ℕ) : ℝ) * Real.pi) ^ 2) • starEqPhiMode N D r n := by
  have h := zeroSumMode_mem_domain_and_eig D kMinus (posZeroSumSubspace N D) 1
    (fun _ hv ↦ hv.2) (fun v hv j ↦ by
      by_cases hj : j.val < D
      · simp only [twoPhaseConductivity_apply, hj, ↓reduceIte, one_mul]
      · simp only [hv.1 j hj, mul_zero]) r n
  rwa [one_mul] at h

lemma starEqRhoMode_mem_domain_and_eig {N : ℕ} (D : ℕ) (kMinus : ℝ)
    (r : Fin (Module.finrank ℝ (negZeroSumSubspace N D))) (n : ℕ) :
    ∃ hm : starEqRhoMode N D r n ∈
        (starStdOperator (fun _ : Fin N ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) D kMinus).domain,
      starStdOperator (fun _ : Fin N ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) D kMinus
          ⟨starEqRhoMode N D r n, hm⟩ =
        (kMinus * (((n + 1 : ℕ) : ℝ) * Real.pi) ^ 2) • starEqRhoMode N D r n :=
  zeroSumMode_mem_domain_and_eig D kMinus (negZeroSumSubspace N D) kMinus
    (fun _ hv ↦ hv.2) (fun v hv j ↦ by
      by_cases hj : j.val < D
      · simp only [hv.1 j (not_not.2 hj), mul_zero]
      · simp only [twoPhaseConductivity_apply, hj, ↓reduceIte])
    r n

/-! ### 3. Coupled eigenmodes `φ^{2n}`, `φ^{2n+1}`, and fundamental mode `ψ_fund` -/

private def coupledHat {N : ℕ} (p : Fin N → Prop) [DecidablePred p] (ω κ : ℝ) :
    StarH2Hat (fun _ : Fin N ↦ (1 : ℝ)) := fun j ↦
  if p j then w22Sin zero_lt_one ω else (Real.sin ω / Real.sinh κ) • w22Sinh zero_lt_one κ

private def starEqHarmonicUnnormHat (N : ℕ) : StarH2Hat (fun _ : Fin N ↦ (1 : ℝ)) := fun _ ↦
  w22Affine zero_lt_one 1 0

private lemma sinh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.sinh x := by
  rw [Real.sinh_eq]; exact div_pos (sub_pos.2 (Real.exp_lt_exp.2 (by linarith))) zero_lt_two

private lemma sum_twoPhaseConductivity_split {N D : ℕ} (hDN : D ≤ N) (kMinus c : ℝ) :
    (∑ j : Fin N with j.val < D, twoPhaseConductivity D kMinus j * c) = (D : ℝ) * c ∧
      (∑ j : Fin N with ¬ j.val < D, twoPhaseConductivity D kMinus j * c) =
        ((N : ℝ) - (D : ℝ)) * kMinus * c := by
  refine ⟨?_, ?_⟩
  · calc (∑ j : Fin N with j.val < D, twoPhaseConductivity D kMinus j * c)
        = ∑ _j : Fin N with _j.val < D, c := Finset.sum_congr rfl fun j hj ↦ by
          have hlt : j.val < D := (Finset.mem_filter.1 hj).2
          simp only [twoPhaseConductivity_apply, hlt, ↓reduceIte, one_mul]
      _ = (D : ℝ) * c := by rw [Finset.sum_const, nsmul_eq_mul, card_filter_lt hDN]
  · calc (∑ j : Fin N with ¬ j.val < D, twoPhaseConductivity D kMinus j * c)
        = ∑ _j : Fin N with ¬ _j.val < D, kMinus * c := Finset.sum_congr rfl fun j hj ↦ by
          have hge : ¬ j.val < D := (Finset.mem_filter.1 hj).2
          simp only [twoPhaseConductivity_apply, hge, ↓reduceIte]
      _ = ((N : ℝ) - (D : ℝ)) * kMinus * c := by
          rw [Finset.sum_const, nsmul_eq_mul, card_filter_not_lt hDN, Nat.cast_sub hDN, mul_assoc]

private lemma sum_filter_const_mul {N D : ℕ} {kMinus : ℝ} (p : Fin N → Prop)
    [DecidablePred p] (c val : ℝ) (U : StarH2Hat (fun _ : Fin N ↦ (1 : ℝ)))
    (hc : ∀ j, p j → twoPhaseConductivity D kMinus j = c)
    (hd : ∀ j, p j → edgeH2DerivTraceL zero_lt_one (U j) = val) :
    (∑ j : Fin N with p j, twoPhaseConductivity D kMinus j *
      edgeH2DerivTraceL zero_lt_one (U j)) = ((Finset.univ.filter p).card : ℝ) * (c * val) := by
  rw [Finset.sum_congr rfl fun j hj ↦ by
    have hp := (Finset.mem_filter.1 hj).2; rw [hc j hp, hd j hp], Finset.sum_const, nsmul_eq_mul]

private lemma coupledMode_mem_domain_and_eig {N D : ℕ} {kMinus : ℝ}
    (p : Fin N → Prop) [DecidablePred p] (hp_ne : ∃ j : Fin N, p j)
    (cSin cSinh ω κ γ lam : ℝ) (hω : 0 < ω) (hκ : 0 < κ) (hγ : 0 < γ)
    (hcSin : ∀ j, p j → twoPhaseConductivity D kMinus j = cSin)
    (hcSinh : ∀ j, ¬ p j → twoPhaseConductivity D kMinus j = cSinh)
    (hlam1 : lam = cSin * ω ^ 2) (hlam2 : lam = -(cSinh * κ ^ 2))
    (htan : Real.tan ω = γ * Real.tanh κ)
    (hrel : ((Finset.univ.filter p).card : ℝ) * (cSin * ω) +
      ((Finset.univ.filter (fun j ↦ ¬ p j)).card : ℝ) * (cSinh * (γ * κ)) = 0) :
    let ψ := starH2HatToL2 (fun _ : Fin N ↦ (1 : ℝ)) (coupledHat p ω κ)
    ψ ≠ 0 ∧ ∃ hm : ψ ∈
        (starStdOperator (fun _ : Fin N ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) D kMinus).domain,
      starStdOperator (fun _ : Fin N ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) D kMinus ⟨ψ, hm⟩ =
        lam • ψ := by
  have hsinh : Real.sinh κ ≠ 0 := (sinh_pos_of_pos hκ).ne'
  have hcosh : Real.cosh κ ≠ 0 := (Real.cosh_pos _).ne'
  have hsin_eq : Real.sin ω = Real.cos ω * γ * (Real.sinh κ / Real.cosh κ) := by
    rw [← Real.tanh_eq_sinh_div_cosh, mul_assoc, ← htan, Real.tan_eq_sin_div_cos]
    by_cases hcos : Real.cos ω = 0
    · exfalso; rw [Real.tan_eq_sin_div_cos, hcos, div_zero, Real.tanh_eq_sinh_div_cosh] at htan
      linarith [mul_pos hγ (div_pos (sinh_pos_of_pos hκ) (Real.cosh_pos κ))]
    · field_simp [hcos]
  let U := coupledHat p ω κ; let ψ := starH2HatToL2 (fun _ : Fin N ↦ (1 : ℝ)) U
  have hH10 : starH2HatToH1Hat (fun _ : Fin N ↦ (1 : ℝ)) U ∈
      starH10Submodule (fun _ : Fin N ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) :=
    mem_starH10Submodule_iff.mpr ⟨fun i j ↦ by
      have htr (l : Fin N) : edgeTraceL zero_lt_one
          (starH2HatToH1Hat (fun _ : Fin N ↦ (1 : ℝ)) U l) = Real.sin ω := by
        rw [starH2HatToH1Hat_apply]; dsimp [U, coupledHat]; split_ifs
        · rw [edgeH2ToH1_w22Sin, edgeTraceL_w1pSin, mul_one]
        · rw [map_smul, map_smul, edgeH2ToH1_w22Sinh, edgeTraceL_w1pSinh, smul_eq_mul, mul_one,
            div_mul_cancel₀ _ hsinh]
      exact (htr i).trans (htr j).symm, fun j ↦ by
      rw [starH2HatToH1Hat_apply]; dsimp [U, coupledHat]; split_ifs
      · rw [edgeH2ToH1_w22Sin, edgeTrace0_w1pSin]
      · rw [map_smul, map_smul, edgeH2ToH1_w22Sinh, edgeTrace0_w1pSinh, smul_zero]⟩
  have hK : ∑ j : Fin N, twoPhaseConductivity D kMinus j *
      edgeH2DerivTraceL zero_lt_one (U j) = 0 := by
    have h1 := sum_filter_const_mul p cSin (ω * Real.cos ω) U hcSin fun j hj ↦ by
      dsimp [U, coupledHat]; simp only [hj, ↓reduceIte]; rw [edgeH2DerivTraceL_w22Sin, mul_one]
    have h2 := sum_filter_const_mul (fun j ↦ ¬ p j) cSinh
        ((Real.sin ω / Real.sinh κ) * (κ * Real.cosh κ)) U hcSinh fun j hj ↦ by
      dsimp [U, coupledHat]; simp only [hj, ↓reduceIte]
      rw [map_smul, edgeH2DerivTraceL_w22Sinh, smul_eq_mul, mul_one]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ p, h1, h2, hsin_eq,
      show (Real.cos ω * γ * (Real.sinh κ / Real.cosh κ) / Real.sinh κ) * (κ * Real.cosh κ) =
        Real.cos ω * (γ * κ) by field_simp [hsinh, hcosh]]
    linear_combination Real.cos ω * hrel
  have hψ_ne : ψ ≠ 0 := fun h0 ↦ by
    obtain ⟨j₀, hj₀⟩ := hp_ne
    have hU0 := starH2HatToL2_injective _ (h0.trans (starH2HatToL2_zero _).symm)
    have hd : edgeH2DerivTrace0 zero_lt_one (U j₀) = 0 := by
      rw [congrFun hU0 j₀, Pi.zero_apply, map_zero]
    dsimp [U, coupledHat] at hd; simp only [hj₀, ↓reduceIte] at hd
    rw [edgeH2DerivTrace0_w22Sin] at hd; exact hω.ne' hd
  have hm : ψ ∈
      (starStdOperator (fun _ : Fin N ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) D kMinus).domain :=
    (starStdOperator_domain _ _ _ _).symm ▸ starH2HatToL2_mem_starOperatorDomainSubmodule hH10 hK
  refine ⟨hψ_ne, hm, PiLp.ext fun j ↦ ?_⟩
  rw [starStdOperator_apply_of_lift hm j, PiLp.smul_apply, starH2HatToL2_apply]
  dsimp [ψ, U, coupledHat]; split_ifs with hj
  · rw [hcSin j hj, edgeSecondDerivL2_w22Sin, edgeH2ToH1_w22Sin, neg_smul, smul_neg, neg_neg,
      smul_smul, hlam1]
  · rw [hcSinh j hj, map_smul, edgeSecondDerivL2_w22Sinh, map_smul, map_smul,
      edgeH2ToH1_w22Sinh, smul_smul, smul_smul, ← neg_smul, smul_smul]
    congr 1; rw [hlam2]; ring

private lemma starEqNegCoupledUnnorm_mem_domain_and_eig {N D : ℕ} (_hD : 1 ≤ D) (hDN : D < N)
    {kMinus : ℝ} (hkM : kMinus < 0) {a : ℝ} (ha : 0 < a)
    (htan : Real.tan a = (Real.sqrt |kMinus| * ((N : ℝ) - (D : ℝ)) / (D : ℝ)) *
      Real.tanh (Real.sqrt |kMinus| * a)) :
    let ψ := starH2HatToL2 (fun _ : Fin N ↦ (1 : ℝ))
      (coupledHat (fun j : Fin N ↦ ¬ j.val < D) a (Real.sqrt |kMinus| * a))
    ψ ≠ 0 ∧ ∃ hm : ψ ∈
        (starStdOperator (fun _ : Fin N ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) D kMinus).domain,
      starStdOperator (fun _ : Fin N ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) D kMinus ⟨ψ, hm⟩ =
        (kMinus * a ^ 2) • ψ := by
  set s := Real.sqrt |kMinus|
  have hs : 0 < s := Real.sqrt_pos.2 (abs_pos.2 hkM.ne)
  have hs2 : s ^ 2 = -kMinus := by
    simpa [s, abs_of_neg hkM] using Real.sq_sqrt (abs_nonneg kMinus)
  have hD_pos : (0 : ℝ) < (D : ℝ) := by positivity
  have hflt : (Finset.univ.filter (fun j : Fin N ↦ ¬ ¬ j.val < D)).card = D := by
    simpa only [not_not] using card_filter_lt hDN.le
  exact coupledMode_mem_domain_and_eig (fun j : Fin N ↦ ¬ j.val < D) ⟨⟨D, hDN⟩, by simp⟩
    kMinus 1 a (s * a) (s * ((N : ℝ) - (D : ℝ)) / (D : ℝ)) (kMinus * a ^ 2) ha (mul_pos hs ha)
    (div_pos (mul_pos hs (sub_pos.2 (Nat.cast_lt.2 hDN))) hD_pos)
    (fun j hj ↦ by simp [hj]) (fun j hj ↦ by simp [not_not.1 hj]) rfl (by rw [mul_pow, hs2]; ring)
    htan (by
      rw [card_filter_not_lt hDN.le, hflt, Nat.cast_sub hDN.le, show kMinus = -s ^ 2 by linarith]
      field_simp [hD_pos.ne']; ring)

private lemma starEqPosCoupledUnnorm_mem_domain_and_eig {N D : ℕ} (hD : 1 ≤ D) (hDN : D < N)
    {kMinus : ℝ} (hkM : kMinus < 0) {b : ℝ} (hb : 0 < b)
    (htan : Real.tan b = ((D : ℝ) / (Real.sqrt |kMinus| * ((N : ℝ) - (D : ℝ)))) *
      Real.tanh (b / Real.sqrt |kMinus|)) :
    let ψ := starH2HatToL2 (fun _ : Fin N ↦ (1 : ℝ))
      (coupledHat (fun j : Fin N ↦ j.val < D) b (b / Real.sqrt |kMinus|))
    ψ ≠ 0 ∧ ∃ hm : ψ ∈
        (starStdOperator (fun _ : Fin N ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) D kMinus).domain,
      starStdOperator (fun _ : Fin N ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) D kMinus ⟨ψ, hm⟩ =
        (b ^ 2) • ψ := by
  set s := Real.sqrt |kMinus|
  have hs : 0 < s := Real.sqrt_pos.2 (abs_pos.2 hkM.ne)
  have hs2 : s ^ 2 = -kMinus := by
    simpa [s, abs_of_neg hkM] using Real.sq_sqrt (abs_nonneg kMinus)
  have hND : (0 : ℝ) < (N : ℝ) - (D : ℝ) := sub_pos.2 (Nat.cast_lt.2 hDN)
  exact coupledMode_mem_domain_and_eig (fun j : Fin N ↦ j.val < D)
    ⟨⟨0, lt_of_lt_of_le hD hDN.le⟩, hD⟩ 1 kMinus b (b / s)
    ((D : ℝ) / (s * ((N : ℝ) - (D : ℝ)))) (b ^ 2) hb (div_pos hb hs)
    (by positivity) (fun j hj ↦ by simp [hj]) (fun j hj ↦ by simp [hj]) (by ring)
    (by rw [div_pow, show kMinus = -s ^ 2 by linarith]; field_simp [hs.ne']) htan (by
      rw [card_filter_lt hDN.le, card_filter_not_lt hDN.le, Nat.cast_sub hDN.le,
        show kMinus = -s ^ 2 by linarith]; field_simp [hs.ne', hND.ne']; ring)

private lemma starEqHarmonicUnnorm_mem_domain_and_eig {N D : ℕ} (hD : 1 ≤ D) (hDN : D < N)
    {kMinus : ℝ} (hkM : kMinus < 0) (heq : |kMinus| = (D : ℝ) / ((N : ℝ) - (D : ℝ))) :
    let ψ := starH2HatToL2 (fun _ : Fin N ↦ (1 : ℝ)) (starEqHarmonicUnnormHat N)
    ψ ≠ 0 ∧ ∃ hm : ψ ∈
        (starStdOperator (fun _ : Fin N ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) D kMinus).domain,
      starStdOperator (fun _ : Fin N ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) D kMinus ⟨ψ, hm⟩ =
        (0 : ℝ) • ψ := by
  let U := starEqHarmonicUnnormHat N; let ψ := starH2HatToL2 (fun _ : Fin N ↦ (1 : ℝ)) U
  have hH10 : starH2HatToH1Hat (fun _ : Fin N ↦ (1 : ℝ)) U ∈
      starH10Submodule (fun _ : Fin N ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) :=
    mem_starH10Submodule_iff.mpr ⟨fun _ _ ↦ by
      rw [starH2HatToH1Hat_apply, starH2HatToH1Hat_apply]; rfl, fun j ↦ by
      rw [starH2HatToH1Hat_apply]; dsimp [U, starEqHarmonicUnnormHat]
      rw [edgeH2ToH1_w22Affine, edgeTrace0_w1pAffine]⟩
  have hK : ∑ j : Fin N, twoPhaseConductivity D kMinus j *
      edgeH2DerivTraceL zero_lt_one (U j) = 0 := by
    have ht : (∑ j : Fin N, twoPhaseConductivity D kMinus j *
        edgeH2DerivTraceL zero_lt_one (U j)) = ∑ j : Fin N, twoPhaseConductivity D kMinus j * 1 :=
      Finset.sum_congr rfl fun j _ ↦ by
        dsimp [U, starEqHarmonicUnnormHat]; rw [edgeH2DerivTraceL_w22Affine]
    have hsp := sum_twoPhaseConductivity_split hDN.le kMinus 1
    rw [ht, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin N ↦ j.val < D),
      hsp.1, hsp.2, show kMinus = -((D : ℝ) / ((N : ℝ) - (D : ℝ))) by
        rw [abs_of_neg hkM] at heq; linarith]
    have hND : ((N : ℝ) - (D : ℝ)) ≠ 0 := sub_ne_zero.2 (Nat.cast_lt.2 hDN).ne'
    rw [mul_one, mul_one, mul_neg, mul_div_cancel₀ _ hND, add_neg_cancel]
  have hψ_ne : ψ ≠ 0 := fun h0 ↦ one_ne_zero <| by
    have hU0 := starH2HatToL2_injective _ (h0.trans (starH2HatToL2_zero _).symm)
    have hd : edgeH2DerivTrace0 zero_lt_one (U ⟨0, lt_trans hD hDN⟩) = 0 := by
      rw [congrFun hU0 _, Pi.zero_apply, map_zero]
    dsimp [U, starEqHarmonicUnnormHat] at hd; rwa [edgeH2DerivTrace0_w22Affine] at hd
  have hm : ψ ∈
      (starStdOperator (fun _ : Fin N ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) D kMinus).domain :=
    (starStdOperator_domain _ _ _ _).symm ▸ starH2HatToL2_mem_starOperatorDomainSubmodule hH10 hK
  refine ⟨hψ_ne, hm, PiLp.ext fun j ↦ ?_⟩
  rw [starStdOperator_apply_of_lift hm j, zero_smul, PiLp.zero_apply]
  dsimp [U, starEqHarmonicUnnormHat]; rw [edgeSecondDerivL2_w22Affine, smul_zero, neg_zero]

private lemma gamma_neg_pos {N D : ℕ} (hD : 1 ≤ D) (hDN : D < N) {kMinus : ℝ} (hkM : kMinus < 0) :
    0 < Real.sqrt |kMinus| * ((N : ℝ) - (D : ℝ)) / (D : ℝ) := by
  have hND : (0 : ℝ) < (N : ℝ) - (D : ℝ) := sub_pos.2 (Nat.cast_lt.2 hDN)
  have hs := Real.sqrt_pos.2 (abs_pos.2 hkM.ne); positivity

private lemma gamma_pos_pos {N D : ℕ} (hD : 1 ≤ D) (hDN : D < N) {kMinus : ℝ} (hkM : kMinus < 0) :
    0 < (D : ℝ) / (Real.sqrt |kMinus| * ((N : ℝ) - (D : ℝ))) := by
  have hND : (0 : ℝ) < (N : ℝ) - (D : ℝ) := sub_pos.2 (Nat.cast_lt.2 hDN)
  have hs := Real.sqrt_pos.2 (abs_pos.2 hkM.ne); positivity

/-- Dispersion root `a_n ∈ (n π, (n + 1) π)` for `n ≥ 1` (`tan a = (s(N-D)/D) tanh(s a)`). -/
def starEqNegRoot {N D : ℕ} (hD : 1 ≤ D) (hDN : D < N) {kMinus : ℝ} (hkM : kMinus < 0)
    (n : ℕ+) : ℝ :=
  tanTanhRoot (gamma_neg_pos hD hDN hkM) (Real.sqrt_pos.2 (abs_pos.2 hkM.ne)) n.2

/-- Dispersion root `b_n ∈ (n π, (n + 1) π)` for `n ≥ 1` (`tan b = (D/(s(N-D))) tanh(b/s)`). -/
def starEqPosRoot {N D : ℕ} (hD : 1 ≤ D) (hDN : D < N) {kMinus : ℝ} (hkM : kMinus < 0)
    (n : ℕ+) : ℝ :=
  tanTanhRoot (gamma_pos_pos hD hDN hkM) (one_div_pos.2 (Real.sqrt_pos.2 (abs_pos.2 hkM.ne))) n.2

/-- Normalized coupled negative mode `φ^{2n}` (`n : ℕ+`, eigenvalue `kMinus * a_n^2`). -/
def starEqPhiEvenMode {N D : ℕ} (hD : 1 ≤ D) (hDN : D < N) {kMinus : ℝ} (hkM : kMinus < 0)
    (n : ℕ+) : StarL2 (fun _ : Fin N ↦ (1 : ℝ)) :=
  let a := starEqNegRoot hD hDN hkM n
  let v := starH2HatToL2 (fun _ : Fin N ↦ (1 : ℝ))
    (coupledHat (fun j : Fin N ↦ ¬ j.val < D) a (Real.sqrt |kMinus| * a))
  ‖v‖⁻¹ • v

/-- Normalized coupled positive mode `φ^{2n+1}` (`n : ℕ+`, eigenvalue `b_n^2`). -/
def starEqPhiOddMode {N D : ℕ} (hD : 1 ≤ D) (hDN : D < N) {kMinus : ℝ} (hkM : kMinus < 0)
    (n : ℕ+) : StarL2 (fun _ : Fin N ↦ (1 : ℝ)) :=
  let b := starEqPosRoot hD hDN hkM n
  let v := starH2HatToL2 (fun _ : Fin N ↦ (1 : ℝ))
    (coupledHat (fun j : Fin N ↦ j.val < D) b (b / Real.sqrt |kMinus|))
  ‖v‖⁻¹ • v

private lemma supercrit_iff {N D : ℕ} (hD : 1 ≤ D) (hDN : D < N) {kMinus : ℝ} :
    1 < (Real.sqrt |kMinus| * ((N : ℝ) - (D : ℝ)) / (D : ℝ)) * Real.sqrt |kMinus| ↔
      (D : ℝ) / ((N : ℝ) - (D : ℝ)) < |kMinus| := by
  have hND : (0 : ℝ) < (N : ℝ) - (D : ℝ) := sub_pos.2 (Nat.cast_lt.2 hDN)
  have hD' : (0 : ℝ) < (D : ℝ) := by positivity
  rw [show (Real.sqrt |kMinus| * ((N : ℝ) - (D : ℝ)) / (D : ℝ)) * Real.sqrt |kMinus| =
      Real.sqrt |kMinus| ^ 2 * ((N : ℝ) - (D : ℝ)) / (D : ℝ) by ring,
    Real.sq_sqrt (abs_nonneg kMinus), one_lt_div hD', div_lt_iff₀ hND]

private lemma subcrit_iff {N D : ℕ} (_hD : 1 ≤ D) (hDN : D < N) {kMinus : ℝ} (hkM : kMinus < 0) :
    1 < ((D : ℝ) / (Real.sqrt |kMinus| * ((N : ℝ) - (D : ℝ)))) * (1 / Real.sqrt |kMinus|) ↔
      |kMinus| < (D : ℝ) / ((N : ℝ) - (D : ℝ)) := by
  have hs : 0 < Real.sqrt |kMinus| := Real.sqrt_pos.2 (abs_pos.2 hkM.ne)
  have hND : (0 : ℝ) < (N : ℝ) - (D : ℝ) := sub_pos.2 (Nat.cast_lt.2 hDN)
  rw [show ((D : ℝ) / (Real.sqrt |kMinus| * ((N : ℝ) - (D : ℝ)))) * (1 / Real.sqrt |kMinus|) =
      (D : ℝ) / (Real.sqrt |kMinus| ^ 2 * ((N : ℝ) - (D : ℝ))) by field_simp [hs.ne', hND.ne'],
    Real.sq_sqrt (abs_nonneg kMinus), one_lt_div (mul_pos (abs_pos.2 hkM.ne) hND),
    lt_div_iff₀ hND]

/-- Missing fundamental mode `ψ_fund ∈ StarL2 (fun _ ↦ 1)`: `a_0 ∈ (0, π)`, `b_0 ∈ (0, π)`,
or `λ = 0` harmonic mode according to the sign of `|kMinus| - D / (N - D)`. -/
def starEqFundMode {N D : ℕ} (hD : 1 ≤ D) (hDN : D < N) {kMinus : ℝ} (hkM : kMinus < 0) :
    StarL2 (fun _ : Fin N ↦ (1 : ℝ)) :=
  if hgt : (D : ℝ) / ((N : ℝ) - (D : ℝ)) < |kMinus| then
    let a₀ := tanTanhZeroRoot (gamma_neg_pos hD hDN hkM) (Real.sqrt_pos.2 (abs_pos.2 hkM.ne))
      ((supercrit_iff hD hDN).2 hgt)
    let v := starH2HatToL2 (fun _ : Fin N ↦ (1 : ℝ))
      (coupledHat (fun j : Fin N ↦ ¬ j.val < D) a₀ (Real.sqrt |kMinus| * a₀))
    ‖v‖⁻¹ • v
  else if hlt : |kMinus| < (D : ℝ) / ((N : ℝ) - (D : ℝ)) then
    let b₀ := tanTanhZeroRoot (gamma_pos_pos hD hDN hkM)
      (one_div_pos.2 (Real.sqrt_pos.2 (abs_pos.2 hkM.ne))) ((subcrit_iff hD hDN hkM).2 hlt)
    let v := starH2HatToL2 (fun _ : Fin N ↦ (1 : ℝ))
      (coupledHat (fun j : Fin N ↦ j.val < D) b₀ (b₀ / Real.sqrt |kMinus|))
    ‖v‖⁻¹ • v
  else
    let v := starH2HatToL2 (fun _ : Fin N ↦ (1 : ℝ)) (starEqHarmonicUnnormHat N)
    ‖v‖⁻¹ • v

/-- Eigenvalue associated with the fundamental mode `starEqFundMode`. -/
def starEqFundEig {N D : ℕ} (hD : 1 ≤ D) (hDN : D < N) {kMinus : ℝ} (hkM : kMinus < 0) : ℝ :=
  if hgt : (D : ℝ) / ((N : ℝ) - (D : ℝ)) < |kMinus| then
    kMinus * (tanTanhZeroRoot (gamma_neg_pos hD hDN hkM) (Real.sqrt_pos.2 (abs_pos.2 hkM.ne))
      ((supercrit_iff hD hDN).2 hgt)) ^ 2
  else if hlt : |kMinus| < (D : ℝ) / ((N : ℝ) - (D : ℝ)) then
    (tanTanhZeroRoot (gamma_pos_pos hD hDN hkM)
      (one_div_pos.2 (Real.sqrt_pos.2 (abs_pos.2 hkM.ne))) ((subcrit_iff hD hDN hkM).2 hlt)) ^ 2
  else 0

private lemma normalized_eigenvector {N D : ℕ} {kMinus lam : ℝ}
    {v : StarL2 (fun _ : Fin N ↦ (1 : ℝ))}
    (hv : v ≠ 0 ∧ ∃ hm : v ∈
        (starStdOperator (fun _ : Fin N ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) D kMinus).domain,
      starStdOperator (fun _ : Fin N ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) D kMinus ⟨v, hm⟩ =
        lam • v) :
    ‖‖v‖⁻¹ • v‖ = 1 ∧ ∃ hm : ‖v‖⁻¹ • v ∈
        (starStdOperator (fun _ : Fin N ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) D kMinus).domain,
      starStdOperator (fun _ : Fin N ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) D kMinus
          ⟨‖v‖⁻¹ • v, hm⟩ = lam • (‖v‖⁻¹ • v) := by
  obtain ⟨hv_ne, hm, hAv⟩ := hv
  let dom := (starStdOperator (fun _ : Fin N ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) D kMinus).domain
  refine ⟨norm_smul_inv_norm hv_ne, dom.smul_mem ‖v‖⁻¹ hm, ?_⟩
  change starStdOperator (fun _ : Fin N ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) D kMinus
    (‖v‖⁻¹ • (⟨v, hm⟩ : dom)) = lam • (‖v‖⁻¹ • v)
  rw [LinearPMap.map_smul, hAv, smul_comm]

lemma starEqPhiEvenMode_mem_domain_and_eig {N D : ℕ} (hD : 1 ≤ D) (hDN : D < N)
    {kMinus : ℝ} (hkM : kMinus < 0) (n : ℕ+) :
    ‖starEqPhiEvenMode hD hDN hkM n‖ = 1 ∧
      ∃ hm : starEqPhiEvenMode hD hDN hkM n ∈
          (starStdOperator (fun _ : Fin N ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) D kMinus).domain,
        starStdOperator (fun _ : Fin N ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) D kMinus
            ⟨starEqPhiEvenMode hD hDN hkM n, hm⟩ =
          (kMinus * (starEqNegRoot hD hDN hkM n) ^ 2) • starEqPhiEvenMode hD hDN hkM n :=
  normalized_eigenvector <| starEqNegCoupledUnnorm_mem_domain_and_eig hD hDN hkM
    (lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg n) Real.pi_pos.le)
      (tanTanhRoot_mem_Ioo (gamma_neg_pos hD hDN hkM) (Real.sqrt_pos.2 (abs_pos.2 hkM.ne)) n.2).1)
    (tan_tanTanhRoot (gamma_neg_pos hD hDN hkM) (Real.sqrt_pos.2 (abs_pos.2 hkM.ne)) n.2)

lemma starEqPhiOddMode_mem_domain_and_eig {N D : ℕ} (hD : 1 ≤ D) (hDN : D < N)
    {kMinus : ℝ} (hkM : kMinus < 0) (n : ℕ+) :
    ‖starEqPhiOddMode hD hDN hkM n‖ = 1 ∧
      ∃ hm : starEqPhiOddMode hD hDN hkM n ∈
          (starStdOperator (fun _ : Fin N ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) D kMinus).domain,
        starStdOperator (fun _ : Fin N ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) D kMinus
            ⟨starEqPhiOddMode hD hDN hkM n, hm⟩ =
          ((starEqPosRoot hD hDN hkM n) ^ 2) • starEqPhiOddMode hD hDN hkM n := by
  have hb_tan := tan_tanTanhRoot (gamma_pos_pos hD hDN hkM)
    (one_div_pos.2 (Real.sqrt_pos.2 (abs_pos.2 hkM.ne))) n.2
  rw [one_div_mul_eq_div] at hb_tan
  exact normalized_eigenvector <| starEqPosCoupledUnnorm_mem_domain_and_eig hD hDN hkM
    (lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg n) Real.pi_pos.le)
      (tanTanhRoot_mem_Ioo (gamma_pos_pos hD hDN hkM)
        (one_div_pos.2 (Real.sqrt_pos.2 (abs_pos.2 hkM.ne))) n.2).1) hb_tan

lemma starEqFundMode_mem_domain_and_eig {N D : ℕ} (hD : 1 ≤ D) (hDN : D < N)
    {kMinus : ℝ} (hkM : kMinus < 0) :
    ‖starEqFundMode hD hDN hkM‖ = 1 ∧
      ∃ hm : starEqFundMode hD hDN hkM ∈
          (starStdOperator (fun _ : Fin N ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) D kMinus).domain,
        starStdOperator (fun _ : Fin N ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) D kMinus
            ⟨starEqFundMode hD hDN hkM, hm⟩ =
          (starEqFundEig hD hDN hkM) • starEqFundMode hD hDN hkM := by
  by_cases hgt : (D : ℝ) / ((N : ℝ) - (D : ℝ)) < |kMinus|
  · simp only [starEqFundMode, starEqFundEig, hgt, ↓reduceDIte]
    exact normalized_eigenvector <| starEqNegCoupledUnnorm_mem_domain_and_eig hD hDN hkM
      (tanTanhZeroRoot_mem_Ioo _ _ _).1 (tan_tanTanhZeroRoot _ _ _)
  · by_cases hlt : |kMinus| < (D : ℝ) / ((N : ℝ) - (D : ℝ))
    · simp only [starEqFundMode, starEqFundEig, hgt, hlt, ↓reduceDIte]
      have hb_tan := tan_tanTanhZeroRoot (gamma_pos_pos hD hDN hkM)
        (one_div_pos.2 (Real.sqrt_pos.2 (abs_pos.2 hkM.ne))) ((subcrit_iff hD hDN hkM).2 hlt)
      rw [one_div_mul_eq_div] at hb_tan
      exact normalized_eigenvector <| starEqPosCoupledUnnorm_mem_domain_and_eig hD hDN hkM
        (tanTanhZeroRoot_mem_Ioo _ _ _).1 hb_tan
    · simp only [starEqFundMode, starEqFundEig, hgt, hlt, ↓reduceDIte]
      exact normalized_eigenvector <| starEqHarmonicUnnorm_mem_domain_and_eig hD hDN hkM
        (le_antisymm (not_lt.1 hgt) (not_lt.1 hlt))

/-! ### 4. Complete orthonormal eigenbasis (Proposition 5.3) & counterexample -/

/-- Index type for the complete equilateral eigenbasis: `φ^{r, n}`, `ρ^{r, n}`, `φ^{2n}`,
`φ^{2n+1}`, and the fundamental `n = 0` mode `ψ_fund`. -/
abbrev StarEquilateralIdx (N D : ℕ) : Type :=
  (Fin (Module.finrank ℝ (posZeroSumSubspace N D)) × ℕ) ⊕
    (Fin (Module.finrank ℝ (negZeroSumSubspace N D)) × ℕ) ⊕ ℕ+ ⊕ ℕ+ ⊕ Unit

/-- Repaired complete orthonormal family of eigenfunctions of `starStdOperator` (`L = 1`). -/
def starEquilateralModeFamily {N D : ℕ} (hD : 1 ≤ D) (hDN : D < N) {kMinus : ℝ}
    (hkM : kMinus < 0) :
    StarEquilateralIdx N D → StarL2 (fun _ : Fin N ↦ (1 : ℝ))
  | Sum.inl (r, n) => starEqPhiMode N D r n
  | Sum.inr (Sum.inl (r, n)) => starEqRhoMode N D r n
  | Sum.inr (Sum.inr (Sum.inl n)) => starEqPhiEvenMode hD hDN hkM n
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl n))) => starEqPhiOddMode hD hDN hkM n
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))) => starEqFundMode hD hDN hkM

/-- Eigenvalue sequence corresponding to `starEquilateralModeFamily`. -/
def starEquilateralModeEig {N D : ℕ} (hD : 1 ≤ D) (hDN : D < N) {kMinus : ℝ}
    (hkM : kMinus < 0) :
    StarEquilateralIdx N D → ℝ
  | Sum.inl (_, n) => (((n + 1 : ℕ) : ℝ) * Real.pi) ^ 2
  | Sum.inr (Sum.inl (_, n)) => kMinus * (((n + 1 : ℕ) : ℝ) * Real.pi) ^ 2
  | Sum.inr (Sum.inr (Sum.inl n)) => kMinus * (starEqNegRoot hD hDN hkM n) ^ 2
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl n))) => (starEqPosRoot hD hDN hkM n) ^ 2
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))) => starEqFundEig hD hDN hkM

theorem starEquilateralModeFamily_mem_domain_and_eig {N D : ℕ} (hD : 1 ≤ D) (hDN : D < N)
    {kMinus : ℝ} (hkM : kMinus < 0) (i : StarEquilateralIdx N D) :
    ‖starEquilateralModeFamily hD hDN hkM i‖ = 1 ∧
      ∃ hm : starEquilateralModeFamily hD hDN hkM i ∈
          (starStdOperator (fun _ : Fin N ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) D kMinus).domain,
        starStdOperator (fun _ : Fin N ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) D kMinus
            ⟨starEquilateralModeFamily hD hDN hkM i, hm⟩ =
          starEquilateralModeEig hD hDN hkM i • starEquilateralModeFamily hD hDN hkM i := by
  rcases i with ⟨r, n⟩ | ⟨r, n⟩ | n | n | ⟨⟩
  · exact ⟨(orthonormal_starEqPhiMode N D).1 (r, n),
      starEqPhiMode_mem_domain_and_eig D kMinus r n⟩
  · exact ⟨(orthonormal_starEqRhoMode N D).1 (r, n),
      starEqRhoMode_mem_domain_and_eig D kMinus r n⟩
  · exact starEqPhiEvenMode_mem_domain_and_eig hD hDN hkM n
  · exact starEqPhiOddMode_mem_domain_and_eig hD hDN hkM n
  · exact starEqFundMode_mem_domain_and_eig hD hDN hkM

private lemma inner_eq_zero_of_eig_ne {N D : ℕ} {kMinus : ℝ}
    {ψ φ : StarL2 (fun _ : Fin N ↦ (1 : ℝ))} {lam₁ lam₂ : ℝ} (hlam : lam₁ ≠ lam₂)
    (h1 : ∃ hm : ψ ∈
        (starStdOperator (fun _ : Fin N ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) D kMinus).domain,
      starStdOperator (fun _ : Fin N ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) D kMinus ⟨ψ, hm⟩ =
        lam₁ • ψ)
    (h2 : ∃ hm : φ ∈
        (starStdOperator (fun _ : Fin N ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) D kMinus).domain,
      starStdOperator (fun _ : Fin N ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) D kMinus ⟨φ, hm⟩ =
        lam₂ • φ) :
    ⟪ψ, φ⟫_ℝ = 0 := by
  obtain ⟨hm1, hA1⟩ := h1; obtain ⟨hm2, hA2⟩ := h2
  have hsym := isFormalAdjoint_starStdOperator (fun _ : Fin N ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one)
    D kMinus ⟨ψ, hm1⟩ ⟨φ, hm2⟩
  rw [hA1, hA2, inner_smul_left, inner_smul_right, RCLike.conj_to_real] at hsym
  exact by_contra fun hne ↦ hlam (mul_right_cancel₀ hne hsym)

private def modeSignedFreq {N D : ℕ} (hD : 1 ≤ D) (hDN : D < N) {kMinus : ℝ} (hkM : kMinus < 0) :
    StarEquilateralIdx N D → ℝ
  | Sum.inl (_, n) => ((n + 1 : ℕ) : ℝ) * Real.pi
  | Sum.inr (Sum.inl (_, n)) => -(((n + 1 : ℕ) : ℝ) * Real.pi)
  | Sum.inr (Sum.inr (Sum.inl n)) => -(starEqNegRoot hD hDN hkM n)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl n))) => starEqPosRoot hD hDN hkM n
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))) =>
      if hgt : (D : ℝ) / ((N : ℝ) - (D : ℝ)) < |kMinus| then
        -(tanTanhZeroRoot (gamma_neg_pos hD hDN hkM) (Real.sqrt_pos.2 (abs_pos.2 hkM.ne))
          ((supercrit_iff hD hDN).2 hgt))
      else if hlt : |kMinus| < (D : ℝ) / ((N : ℝ) - (D : ℝ)) then
        tanTanhZeroRoot (gamma_pos_pos hD hDN hkM)
          (one_div_pos.2 (Real.sqrt_pos.2 (abs_pos.2 hkM.ne))) ((subcrit_iff hD hDN hkM).2 hlt)
      else 0

private lemma eig_eq_of_modeSignedFreq {N D : ℕ} (hD : 1 ≤ D) (hDN : D < N) {kMinus : ℝ}
    (hkM : kMinus < 0) (i : StarEquilateralIdx N D) :
    (0 ≤ modeSignedFreq hD hDN hkM i →
      starEquilateralModeEig hD hDN hkM i = (modeSignedFreq hD hDN hkM i) ^ 2) ∧
    (modeSignedFreq hD hDN hkM i < 0 →
      starEquilateralModeEig hD hDN hkM i = kMinus * (modeSignedFreq hD hDN hkM i) ^ 2) := by
  have hs := Real.sqrt_pos.2 (abs_pos.2 hkM.ne)
  rcases i with ⟨_, n⟩ | ⟨_, n⟩ | n | n | ⟨⟩ <;>
    dsimp only [modeSignedFreq, starEquilateralModeEig, starEqFundEig]
  · exact ⟨fun _ ↦ rfl, fun h ↦ absurd h (not_lt_of_ge (by positivity))⟩
  · exact ⟨fun h ↦ absurd h (not_le_of_gt (by
      linarith [show (0 : ℝ) < ((n + 1 : ℕ) : ℝ) * Real.pi by positivity])), fun _ ↦ by ring⟩
  · have ha := lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg n.1) Real.pi_pos.le)
      (tanTanhRoot_mem_Ioo (gamma_neg_pos hD hDN hkM) hs n.2).1
    exact ⟨fun h ↦ absurd h (not_le_of_gt (neg_lt_zero.2 ha)), fun _ ↦ by ring⟩
  · have hb := lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg n.1) Real.pi_pos.le)
      (tanTanhRoot_mem_Ioo (gamma_pos_pos hD hDN hkM) (one_div_pos.2 hs) n.2).1
    exact ⟨fun _ ↦ rfl, fun h ↦ absurd h (not_lt_of_ge hb.le)⟩
  · by_cases hgt : (D : ℝ) / ((N : ℝ) - (D : ℝ)) < |kMinus|
    · simp only [hgt, ↓reduceDIte]
      have ha := (tanTanhZeroRoot_mem_Ioo (gamma_neg_pos hD hDN hkM) hs
        ((supercrit_iff hD hDN).2 hgt)).1
      exact ⟨fun h ↦ absurd h (not_le_of_gt (neg_lt_zero.2 ha)), fun _ ↦ by ring⟩
    · by_cases hlt : |kMinus| < (D : ℝ) / ((N : ℝ) - (D : ℝ))
      · simp only [hgt, hlt, ↓reduceDIte]
        have hb := (tanTanhZeroRoot_mem_Ioo (gamma_pos_pos hD hDN hkM) (one_div_pos.2 hs)
          ((subcrit_iff hD hDN hkM).2 hlt)).1
        exact ⟨fun _ ↦ by simp, fun h ↦ absurd h (not_lt_of_ge hb.le)⟩
      · simp only [hgt, hlt, ↓reduceDIte]
        exact ⟨fun _ ↦ by norm_num, fun h ↦ False.elim (lt_irrefl (0 : ℝ) h)⟩

private lemma modeSignedFreq_eq_of_eig_eq {N D : ℕ} (hD : 1 ≤ D) (hDN : D < N) {kMinus : ℝ}
    (hkM : kMinus < 0) {i j : StarEquilateralIdx N D}
    (heq : starEquilateralModeEig hD hDN hkM i = starEquilateralModeEig hD hDN hkM j) :
    modeSignedFreq hD hDN hkM i = modeSignedFreq hD hDN hkM j := by
  have ei := eig_eq_of_modeSignedFreq hD hDN hkM i
  have ej := eig_eq_of_modeSignedFreq hD hDN hkM j
  rcases le_or_gt 0 (modeSignedFreq hD hDN hkM i) with hi | hi <;>
    rcases le_or_gt 0 (modeSignedFreq hD hDN hkM j) with hj | hj
  · rw [ei.1 hi, ej.1 hj] at heq; nlinarith
  · rw [ei.1 hi, ej.2 hj] at heq; exfalso
    nlinarith [sq_pos_of_neg hj, sq_nonneg (modeSignedFreq hD hDN hkM i)]
  · rw [ei.2 hi, ej.1 hj] at heq; exfalso
    nlinarith [sq_pos_of_neg hi, sq_nonneg (modeSignedFreq hD hDN hkM j)]
  · rw [ei.2 hi, ej.2 hj] at heq; have hsq := mul_left_cancel₀ hkM.ne heq; nlinarith

private def modeBand {N D : ℕ} (_hD : 1 ≤ D) (_hDN : D < N) {kMinus : ℝ} (_hkM : kMinus < 0) :
    StarEquilateralIdx N D → ℤ
  | Sum.inl (_, n) => 2 * (n + 1 : ℤ)
  | Sum.inr (Sum.inl (_, n)) => -(2 * (n + 1 : ℤ))
  | Sum.inr (Sum.inr (Sum.inl n)) => -(2 * (n.1 : ℤ) + 1)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl n))) => 2 * (n.1 : ℤ) + 1
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))) =>
      if _hgt : (D : ℝ) / ((N : ℝ) - (D : ℝ)) < |kMinus| then -1
      else if _hlt : |kMinus| < (D : ℝ) / ((N : ℝ) - (D : ℝ)) then 1 else 0

private lemma floor_add_ceil_int_mul_pi (q : ℤ) :
    ⌊((q : ℝ) * Real.pi) / Real.pi⌋ + ⌈((q : ℝ) * Real.pi) / Real.pi⌉ = 2 * q := by
  rw [mul_div_cancel_right₀ _ Real.pi_ne_zero, Int.floor_intCast, Int.ceil_intCast]; ring

private lemma floor_add_ceil_Ioo_pi {q : ℤ} {x : ℝ}
    (hx : x ∈ Ioo ((q : ℝ) * Real.pi) (((q + 1 : ℤ) : ℝ) * Real.pi)) :
    ⌊x / Real.pi⌋ + ⌈x / Real.pi⌉ = 2 * q + 1 := by
  have h1 : (q : ℝ) < x / Real.pi := (lt_div_iff₀ Real.pi_pos).2 hx.1
  have h2 : x / Real.pi < ((q + 1 : ℤ) : ℝ) := (div_lt_iff₀ Real.pi_pos).2 hx.2
  have h2' : x / Real.pi < (q : ℝ) + 1 := by simpa using h2
  have hfl : ⌊x / Real.pi⌋ = q := Int.floor_eq_iff.2 ⟨h1.le, h2'⟩
  have hcl : ⌈x / Real.pi⌉ = q + 1 :=
    Int.ceil_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
  rw [hfl, hcl]; ring

private lemma floor_add_ceil_modeSignedFreq {N D : ℕ} (hD : 1 ≤ D) (hDN : D < N) {kMinus : ℝ}
    (hkM : kMinus < 0) (i : StarEquilateralIdx N D) :
    ⌊modeSignedFreq hD hDN hkM i / Real.pi⌋ + ⌈modeSignedFreq hD hDN hkM i / Real.pi⌉ =
      modeBand hD hDN hkM i := by
  have hs := Real.sqrt_pos.2 (abs_pos.2 hkM.ne)
  rcases i with ⟨_, n⟩ | ⟨_, n⟩ | n | n | ⟨⟩ <;> dsimp only [modeSignedFreq, modeBand]
  · exact_mod_cast floor_add_ceil_int_mul_pi (n + 1 : ℤ)
  · have hq : -(((n + 1 : ℕ) : ℝ) * Real.pi) = (((-(n + 1 : ℤ) : ℤ) : ℝ) * Real.pi) := by
      push_cast; ring
    rw [hq, floor_add_ceil_int_mul_pi]; ring
  · have ha : starEqNegRoot hD hDN hkM n ∈
        Ioo ((n.1 : ℝ) * Real.pi) (((n.1 + 1 : ℕ) : ℝ) * Real.pi) :=
      tanTanhRoot_mem_Ioo (gamma_neg_pos hD hDN hkM) hs n.2
    have hmem : -starEqNegRoot hD hDN hkM n ∈
        Ioo (((-(n.1 : ℤ) - 1 : ℤ) : ℝ) * Real.pi)
          ((((-(n.1 : ℤ) - 1 : ℤ) + 1 : ℤ) : ℝ) * Real.pi) :=
      ⟨by push_cast at ha ⊢; linarith [ha.2], by push_cast at ha ⊢; linarith [ha.1]⟩
    exact (floor_add_ceil_Ioo_pi hmem).trans (by ring)
  · have hb_mem : starEqPosRoot hD hDN hkM n ∈
        Ioo ((n.1 : ℝ) * Real.pi) (((n.1 + 1 : ℕ) : ℝ) * Real.pi) :=
      tanTanhRoot_mem_Ioo (gamma_pos_pos hD hDN hkM) (one_div_pos.2 hs) n.2
    have hb : starEqPosRoot hD hDN hkM n ∈
        Ioo (((n.1 : ℤ) : ℝ) * Real.pi) ((((n.1 : ℤ) + 1 : ℤ) : ℝ) * Real.pi) :=
      ⟨by exact_mod_cast hb_mem.1, by exact_mod_cast hb_mem.2⟩
    exact floor_add_ceil_Ioo_pi hb
  · by_cases hgt : (D : ℝ) / ((N : ℝ) - (D : ℝ)) < |kMinus|
    · simp only [hgt, ↓reduceDIte]
      have ha := tanTanhZeroRoot_mem_Ioo (gamma_neg_pos hD hDN hkM) hs
        ((supercrit_iff hD hDN).2 hgt)
      have hmem : -tanTanhZeroRoot (gamma_neg_pos hD hDN hkM) hs ((supercrit_iff hD hDN).2 hgt) ∈
          Ioo (((-1 : ℤ) : ℝ) * Real.pi) (((-1 + 1 : ℤ) : ℝ) * Real.pi) :=
        ⟨by push_cast; linarith [ha.2], by push_cast; linarith [ha.1]⟩
      exact (floor_add_ceil_Ioo_pi hmem).trans (by ring)
    · by_cases hlt : |kMinus| < (D : ℝ) / ((N : ℝ) - (D : ℝ))
      · simp only [hgt, hlt, ↓reduceDIte]
        have hb : tanTanhZeroRoot (gamma_pos_pos hD hDN hkM) (one_div_pos.2 hs)
              ((subcrit_iff hD hDN hkM).2 hlt) ∈
            Ioo (((0 : ℤ) : ℝ) * Real.pi) ((((0 : ℤ) + 1 : ℤ) : ℝ) * Real.pi) := by
          simpa using tanTanhZeroRoot_mem_Ioo (gamma_pos_pos hD hDN hkM) (one_div_pos.2 hs)
            ((subcrit_iff hD hDN hkM).2 hlt)
        exact (floor_add_ceil_Ioo_pi hb).trans (by ring)
      · simp only [hgt, hlt, ↓reduceDIte]; simp

private lemma starEquilateralModeEig_ne_of_cross {N D : ℕ} (hD : 1 ≤ D) (hDN : D < N)
    {kMinus : ℝ} (hkM : kMinus < 0) (i j : StarEquilateralIdx N D)
    (hnot_same_phi : ¬ (∃ p₁ p₂, i = Sum.inl p₁ ∧ j = Sum.inl p₂))
    (hnot_same_rho : ¬ (∃ p₁ p₂, i = Sum.inr (Sum.inl p₁) ∧ j = Sum.inr (Sum.inl p₂)))
    (hij : i ≠ j) :
    starEquilateralModeEig hD hDN hkM i ≠ starEquilateralModeEig hD hDN hkM j := by
  intro heq
  have hbeq : modeBand hD hDN hkM i = modeBand hD hDN hkM j := by
    rw [← floor_add_ceil_modeSignedFreq hD hDN hkM i,
      ← floor_add_ceil_modeSignedFreq hD hDN hkM j, modeSignedFreq_eq_of_eig_eq hD hDN hkM heq]
  rcases i with ⟨_, n₁⟩ | ⟨_, n₁⟩ | n₁ | n₁ | ⟨⟩ <;>
    rcases j with ⟨_, n₂⟩ | ⟨_, n₂⟩ | n₂ | n₂ | ⟨⟩ <;>
    dsimp only [modeBand] at hbeq
  · exact hnot_same_phi ⟨_, _, rfl, rfl⟩
  · omega
  · have := n₂.2; omega
  · have := n₂.2; omega
  · split_ifs at hbeq <;> omega
  · omega
  · exact hnot_same_rho ⟨_, _, rfl, rfl⟩
  · have := n₂.2; omega
  · have := n₂.2; omega
  · split_ifs at hbeq <;> omega
  · have := n₁.2; omega
  · have := n₁.2; omega
  · exact hij (congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inl) (Subtype.ext (by omega)))
  · have := n₁.2; have := n₂.2; omega
  · split_ifs at hbeq <;> have := n₁.2 <;> omega
  · have := n₁.2; omega
  · have := n₁.2; omega
  · have := n₁.2; have := n₂.2; omega
  · exact hij (congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl) (Subtype.ext (by omega)))
  · split_ifs at hbeq <;> have := n₁.2 <;> omega
  · split_ifs at hbeq <;> omega
  · split_ifs at hbeq <;> omega
  · split_ifs at hbeq <;> have := n₂.2 <;> omega
  · split_ifs at hbeq <;> have := n₂.2 <;> omega
  · exact hij rfl

theorem orthonormal_starEquilateralModeFamily {N D : ℕ} (hD : 1 ≤ D) (hDN : D < N)
    {kMinus : ℝ} (hkM : kMinus < 0) :
    Orthonormal ℝ (starEquilateralModeFamily hD hDN hkM) := by
  refine ⟨fun i ↦ (starEquilateralModeFamily_mem_domain_and_eig hD hDN hkM i).1,
    fun {i j} hij ↦ ?_⟩
  by_cases hphi : ∃ p₁ p₂, i = Sum.inl p₁ ∧ j = Sum.inl p₂
  · rcases hphi with ⟨⟨r₁, n₁⟩, ⟨r₂, n₂⟩, rfl, rfl⟩
    have hp : (r₁, n₁) ≠ (r₂, n₂) := fun h ↦ hij (congrArg Sum.inl h)
    change ⟪starEqPhiMode N D r₁ n₁, starEqPhiMode N D r₂ n₂⟫_ℝ = 0
    rw [inner_zeroSumMode_ite (posZeroSumSubspace N D) (starEqPhiMode N D)
      (starEqPhiMode_apply N D)]; simp only [hp, ↓reduceIte]
  · by_cases hrho : ∃ p₁ p₂, i = Sum.inr (Sum.inl p₁) ∧ j = Sum.inr (Sum.inl p₂)
    · rcases hrho with ⟨⟨r₁, n₁⟩, ⟨r₂, n₂⟩, rfl, rfl⟩
      have hp : (r₁, n₁) ≠ (r₂, n₂) := fun h ↦ hij (congrArg (Sum.inr ∘ Sum.inl) h)
      change ⟪starEqRhoMode N D r₁ n₁, starEqRhoMode N D r₂ n₂⟫_ℝ = 0
      rw [inner_zeroSumMode_ite (negZeroSumSubspace N D) (starEqRhoMode N D)
        (starEqRhoMode_apply N D)]; simp only [hp, ↓reduceIte]
    · exact inner_eq_zero_of_eig_ne
        (starEquilateralModeEig_ne_of_cross hD hDN hkM i j hphi hrho hij)
        (starEquilateralModeFamily_mem_domain_and_eig hD hDN hkM i).2
        (starEquilateralModeFamily_mem_domain_and_eig hD hDN hkM j).2

private lemma piLp_sum_apply {ι κ : Type*} {E : κ → Type*} [∀ k, SeminormedAddCommGroup (E k)]
    (s : Finset ι) (g : ι → PiLp 2 E) (j : κ) : (∑ r ∈ s, g r) j = ∑ r ∈ s, g r j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma starH2HatToL2_smul {N : ℕ} (L : Fin N → ℝ) (c : ℝ) (U : StarH2Hat L) :
    starH2HatToL2 L (c • U) = c • starH2HatToL2 L U :=
  PiLp.ext fun j ↦ by simp [starH2HatToL2_apply]

private lemma zeroSum_sin_eq_zero_mem_span {N : ℕ}
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin N))) (p : Fin N → Prop)
    (hS : ∀ v : EuclideanSpace ℝ (Fin N),
      v ∈ S ↔ (∀ j : Fin N, ¬ p j → v j = 0) ∧ ∑ j : Fin N, v j = 0)
    (f : Fin (Module.finrank ℝ S) → ℕ → StarL2 (fun _ : Fin N ↦ (1 : ℝ)))
    (hf : ∀ r n j, f r n j =
      ((stdOrthonormalBasis ℝ S r : EuclideanSpace ℝ (Fin N)) j) •
        intervalSineHilbertBasis zero_lt_one n)
    {D : ℕ} {kMinus cSin ω : ℝ} (U : StarH2Hat (fun _ : Fin N ↦ (1 : ℝ)))
    (ψ : StarL2 (fun _ : Fin N ↦ (1 : ℝ)))
    (hU_L2 : starH2HatToL2 (fun _ : Fin N ↦ (1 : ℝ)) U = ψ)
    (hK : ∑ j : Fin N, twoPhaseConductivity D kMinus j * edgeH2DerivTraceL zero_lt_one (U j) = 0)
    (hcSin : ∀ j, p j → twoPhaseConductivity D kMinus j = cSin) (hcSin_ne : cSin ≠ 0)
    (hω : 0 < ω) (hsin : Real.sin ω = 0) (coeff : Fin N → ℝ)
    (hU_sin : ∀ j, p j → U j = coeff j • w22Sin zero_lt_one ω)
    (hU_zero : ∀ j, ¬ p j → U j = 0) :
    ψ ∈ Submodule.span ℝ
      (Set.range (fun q : Fin (Module.finrank ℝ S) × ℕ ↦ f q.1 q.2)) := by
  classical
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.1 hsin
  have hk_pos : 0 < k := by
    by_contra hle; push Not at hle
    linarith [mul_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.2 hle) Real.pi_pos.le]
  let n : ℕ := (k - 1).toNat
  have hω_eq : ω = ((n + 1 : ℕ) : ℝ) * Real.pi := by
    rw [← hk]; congr 1; exact_mod_cast (by omega : k = (n + 1 : ℤ))
  have hcos_ne : Real.cos ω ≠ 0 := fun hcos ↦ by
    have := Real.sin_sq_add_cos_sq ω; rw [hsin, hcos] at this; norm_num at this
  have hsum_coeff : ∑ j : Fin N with p j, coeff j = 0 := by
    have h1 : (∑ j : Fin N with p j,
        twoPhaseConductivity D kMinus j * edgeH2DerivTraceL zero_lt_one (U j)) =
        (cSin * (ω * Real.cos ω)) * ∑ j : Fin N with p j, coeff j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hp := (Finset.mem_filter.1 hj).2
      rw [hcSin j hp, hU_sin j hp, map_smul, edgeH2DerivTraceL_w22Sin, smul_eq_mul, mul_one]; ring
    have h2 : (∑ j : Fin N with ¬ p j,
        twoPhaseConductivity D kMinus j * edgeH2DerivTraceL zero_lt_one (U j)) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [hU_zero j (Finset.mem_filter.1 hj).2, map_zero, mul_zero]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ p, h1, h2, add_zero, mul_eq_zero] at hK
    exact hK.resolve_left (mul_ne_zero hcSin_ne (mul_ne_zero hω.ne' hcos_ne))
  let v : EuclideanSpace ℝ (Fin N) :=
    WithLp.toLp 2 (fun j : Fin N ↦ if p j then coeff j / Real.sqrt 2 else 0)
  have hv_mem : v ∈ S := (hS v).2 ⟨fun j hj ↦ by simp [v, hj], by
    have h1 : (∑ j : Fin N with p j, v j) = (∑ j : Fin N with p j, coeff j) / Real.sqrt 2 := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j hj ↦ by
        change (if p j then coeff j / Real.sqrt 2 else 0) = _
        simp only [(Finset.mem_filter.1 hj).2, ↓reduceIte]
    have h2 : (∑ j : Fin N with ¬ p j, v j) = 0 := Finset.sum_eq_zero fun j hj ↦ by
      change (if p j then coeff j / Real.sqrt 2 else 0) = 0
      simp only [(Finset.mem_filter.1 hj).2, ↓reduceIte]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ p, h1, h2, add_zero, hsum_coeff,
      zero_div]⟩
  let b := stdOrthonormalBasis ℝ S
  have hcomb : ψ = ∑ r : Fin (Module.finrank ℝ S), ⟪b r, (⟨v, hv_mem⟩ : S)⟫_ℝ • f r n := by
    refine PiLp.ext fun j ↦ ?_
    have hcoe :=
      congrArg (fun x : S ↦ (x : EuclideanSpace ℝ (Fin N)) j) (b.sum_repr' ⟨v, hv_mem⟩)
    rw [Submodule.coe_sum, piLp_sum_apply] at hcoe
    simp only [Submodule.coe_smul_of_tower, PiLp.smul_apply, smul_eq_mul] at hcoe
    have hψj : ψ j = v j • intervalSineHilbertBasis zero_lt_one n := by
      rw [← hU_L2, starH2HatToL2_apply]; by_cases hj : p j
      · rw [hU_sin j hj, map_smul, map_smul, edgeH2ToH1_w22Sin, hω_eq,
          ← sqrt_two_smul_edgeValueL2_w1pSin n, smul_smul]
        simp [v, hj, div_mul_cancel₀ _ (Real.sqrt_ne_zero'.2 zero_lt_two)]
      · rw [hU_zero j hj, map_zero, map_zero]; simp [v, hj]
    rw [hψj, ← hcoe, Finset.sum_smul, piLp_sum_apply]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [PiLp.smul_apply, hf, smul_smul]
  rw [hcomb]
  exact Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨(r, n), rfl⟩)

private lemma coupled_root_of_tan_eq {ω γ σ : ℝ} (hω : 0 < ω) (hsin : Real.sin ω ≠ 0)
    (hγ : 0 < γ) (hσ : 0 < σ) (htan : Real.tan ω = γ * Real.tanh (σ * ω)) :
    (∃ hγσ : 1 < γ * σ, ω = tanTanhZeroRoot hγ hσ hγσ) ∨
      (∃ m' : ℕ+, ω = tanTanhRoot hγ hσ m'.2) := by
  have h1 : (⌊ω / Real.pi⌋₊ : ℝ) * Real.pi ≤ ω :=
    (le_div_iff₀ Real.pi_pos).1 (Nat.floor_le (div_nonneg hω.le Real.pi_pos.le))
  have h2 : ω < ((⌊ω / Real.pi⌋₊ + 1 : ℕ) : ℝ) * Real.pi := by
    have ht := (div_lt_iff₀ Real.pi_pos).1 (Nat.lt_floor_add_one (ω / Real.pi)); push_cast; exact ht
  have hω_mem : ω ∈ Ioo ((⌊ω / Real.pi⌋₊ : ℝ) * Real.pi)
      (((⌊ω / Real.pi⌋₊ + 1 : ℕ) : ℝ) * Real.pi) :=
    ⟨lt_of_le_of_ne h1 (Ne.symm fun h ↦ hsin (by rw [h, Real.sin_nat_mul_pi])), h2⟩
  rcases Nat.eq_zero_or_pos ⌊ω / Real.pi⌋₊ with hm0 | hm_pos
  · have hIoo : ω ∈ Ioo 0 Real.pi := by simpa [hm0] using hω_mem
    have hgt : 1 < γ * σ := by
      by_contra hle; push Not at hle
      exact tan_ne_mul_tanh_of_mem_Ioo_zero_pi hγ hσ hle hIoo htan
    exact Or.inl ⟨hgt, tanTanhZeroRoot_unique hγ hσ hgt hIoo htan⟩
  · exact Or.inr ⟨⟨⌊ω / Real.pi⌋₊, hm_pos⟩, tanTanhRoot_unique hγ hσ hm_pos hω_mem htan⟩

private lemma edge_w22Sinh_eq_of_trace0_eq_zero {κ c : ℝ} (hκ : 0 < κ) {U : EdgeH2 1}
    (hode : edgeSecondDerivL2 1 U = (κ ^ 2) • edgeValueL2 1 (edgeH2ToH1 1 U))
    (h0 : edgeTrace0 zero_lt_one (edgeH2ToH1 1 U) = 0)
    (hL : edgeTraceL zero_lt_one (edgeH2ToH1 1 U) = c) :
    U = (c / Real.sinh κ) • w22Sinh zero_lt_one κ := by
  have h := eq_smul_w22Sinh_add_smul_w22CoshSub zero_lt_one hκ.ne' hode
  rw [h0, zero_smul, add_zero] at h
  have htr := congrArg (fun u ↦ edgeTraceL zero_lt_one (edgeH2ToH1 1 u)) h
  rw [hL, map_smul, map_smul, edgeH2ToH1_w22Sinh, edgeTraceL_w1pSinh, smul_eq_mul, mul_one] at htr
  rwa [show edgeH2DerivTrace0 zero_lt_one U / κ = c / Real.sinh κ by
    rw [htr, mul_div_cancel_right₀ _ (sinh_pos_of_pos hκ).ne']] at h

private lemma edge_w22Affine_eq_of_trace0_eq_zero {c : ℝ} {U : EdgeH2 1}
    (hode : edgeSecondDerivL2 1 U = 0) (h0 : edgeTrace0 zero_lt_one (edgeH2ToH1 1 U) = 0)
    (hL : edgeTraceL zero_lt_one (edgeH2ToH1 1 U) = c) :
    U = c • w22Affine zero_lt_one 1 0 ∧ edgeH2DerivTraceL zero_lt_one U = c := by
  have h := eq_w22Affine zero_lt_one hode; rw [h0] at h
  have htr := congrArg (fun u ↦ edgeTraceL zero_lt_one (edgeH2ToH1 1 u)) h
  rw [hL, edgeH2ToH1_w22Affine, edgeTraceL_w1pAffine, mul_one, add_zero] at htr
  have hU : U = c • w22Affine zero_lt_one 1 0 := sub_eq_zero.1 <|
    eq_zero_of_edgeSecondDerivL2_eq_smul_of_traces_eq_zero (c₀ := 0) zero_lt_one
      (by
        rw [map_sub, map_smul, hode, edgeSecondDerivL2_w22Affine, smul_zero, sub_self, zero_smul])
      (by
        rw [map_sub, map_smul, map_sub, map_smul, edgeH2ToH1_w22Affine, edgeTrace0_w1pAffine, h0,
          smul_zero, sub_self])
      (by
        rw [map_sub, map_smul, edgeH2DerivTrace0_w22Affine, htr, smul_eq_mul, mul_one, sub_self])
  exact ⟨hU, by rw [hU, map_smul, edgeH2DerivTraceL_w22Affine, smul_eq_mul, mul_one]⟩

private lemma mem_span_of_hat_eq_smul {N D : ℕ} (hD : 1 ≤ D) (hDN : D < N) {kMinus : ℝ}
    (hkM : kMinus < 0) (U U₀ : StarH2Hat (fun _ : Fin N ↦ (1 : ℝ))) (c : ℝ)
    {ψ : StarL2 (fun _ : Fin N ↦ (1 : ℝ))} (hψ_ne : ψ ≠ 0)
    (hU_L2 : starH2HatToL2 (fun _ : Fin N ↦ (1 : ℝ)) U = ψ) (hU : U = c • U₀)
    (idx : StarEquilateralIdx N D)
    (hmode : ‖starH2HatToL2 (fun _ : Fin N ↦ (1 : ℝ)) U₀‖⁻¹ •
        starH2HatToL2 (fun _ : Fin N ↦ (1 : ℝ)) U₀ =
      starEquilateralModeFamily hD hDN hkM idx) :
    ψ ∈ Submodule.span ℝ (Set.range (starEquilateralModeFamily hD hDN hkM)) := by
  let v := starH2HatToL2 (fun _ : Fin N ↦ (1 : ℝ)) U₀
  have hψ_eq : ψ = c • v := by rw [← hU_L2, hU, starH2HatToL2_smul]
  have hv_ne : v ≠ 0 := fun hv0 ↦ hψ_ne (by rw [hψ_eq, hv0, smul_zero])
  have hψm : ψ = (c * ‖v‖) • starEquilateralModeFamily hD hDN hkM idx := by
    rw [hψ_eq, ← hmode, smul_smul, mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.2 hv_ne), mul_one]
  rw [hψm]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨idx, rfl⟩)

private lemma coupled_eigenvector_dichotomy {N D : ℕ} {kMinus : ℝ}
    (p : Fin N → Prop) [DecidablePred p] (j₀ : Fin N) (hj₀ : p j₀)
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin N)))
    (hS : ∀ v : EuclideanSpace ℝ (Fin N),
      v ∈ S ↔ (∀ j : Fin N, ¬ p j → v j = 0) ∧ ∑ j : Fin N, v j = 0)
    (f : Fin (Module.finrank ℝ S) → ℕ → StarL2 (fun _ : Fin N ↦ (1 : ℝ)))
    (hf : ∀ r n j, f r n j =
      ((stdOrthonormalBasis ℝ S r : EuclideanSpace ℝ (Fin N)) j) •
        intervalSineHilbertBasis zero_lt_one n)
    (U : StarH2Hat (fun _ : Fin N ↦ (1 : ℝ))) {ψ : StarL2 (fun _ : Fin N ↦ (1 : ℝ))}
    (hψ : ψ ≠ 0) (hU_L2 : starH2HatToL2 (fun _ : Fin N ↦ (1 : ℝ)) U = ψ)
    (h0' : ∀ j, edgeTrace0 zero_lt_one (edgeH2ToH1 1 (U j)) = 0)
    {c : ℝ} (hLc : ∀ j, edgeTraceL zero_lt_one (edgeH2ToH1 1 (U j)) = c)
    (hK : ∑ j : Fin N, twoPhaseConductivity D kMinus j * edgeH2DerivTraceL zero_lt_one (U j) = 0)
    (cSin cSinh ω κ γ σ : ℝ) (hω : 0 < ω) (hκ : 0 < κ) (hγ : 0 < γ) (hσ : 0 < σ)
    (hκ_eq : κ = σ * ω)
    (hcSin : ∀ j, p j → twoPhaseConductivity D kMinus j = cSin) (hcSin_ne : cSin ≠ 0)
    (hcSinh : ∀ j, ¬ p j → twoPhaseConductivity D kMinus j = cSinh) (hcSinh_ne : cSinh ≠ 0)
    (hnQ : ((Finset.univ.filter (fun j ↦ ¬ p j)).card : ℝ) ≠ 0)
    (hrel : ((Finset.univ.filter p).card : ℝ) * cSin * ω =
      -γ * (((Finset.univ.filter (fun j ↦ ¬ p j)).card : ℝ) * cSinh * κ))
    (hsin_ode : ∀ j, p j →
      edgeSecondDerivL2 1 (U j) = (-(ω ^ 2)) • edgeValueL2 1 (edgeH2ToH1 1 (U j)))
    (hsinh_ode : ∀ j, ¬ p j →
      edgeSecondDerivL2 1 (U j) = (κ ^ 2) • edgeValueL2 1 (edgeH2ToH1 1 (U j))) :
    ψ ∈ Submodule.span ℝ (Set.range (fun q : Fin (Module.finrank ℝ S) × ℕ ↦ f q.1 q.2)) ∨
      (((∃ hγσ : 1 < γ * σ, ω = tanTanhZeroRoot hγ hσ hγσ) ∨
          (∃ m' : ℕ+, ω = tanTanhRoot hγ hσ m'.2)) ∧
        U = (c / Real.sin ω) • coupledHat p ω κ) := by
  let β : Fin N → ℝ := fun j ↦ edgeH2DerivTrace0 zero_lt_one (U j) / ω
  have hU_sin : ∀ j, p j → U j = β j • w22Sin zero_lt_one ω := fun j hj ↦
    eq_smul_w22Sin_of_edgeTrace0_eq_zero zero_lt_one hω.ne' (hsin_ode j hj) (h0' j)
  have hU_sinh : ∀ j, ¬ p j → U j = (c / Real.sinh κ) • w22Sinh zero_lt_one κ := fun j hj ↦
    edge_w22Sinh_eq_of_trace0_eq_zero hκ (hsinh_ode j hj) (h0' j) (hLc j)
  have hc_sin (j : Fin N) (hj : p j) : c = β j * Real.sin ω := by
    have htr := congrArg (fun u ↦ edgeTraceL zero_lt_one (edgeH2ToH1 1 u)) (hU_sin j hj)
    rwa [hLc j, map_smul, map_smul, edgeH2ToH1_w22Sin, edgeTraceL_w1pSin, smul_eq_mul,
      mul_one] at htr
  by_cases hsin0 : Real.sin ω = 0
  · have hc0 : c = 0 := by simpa [hsin0] using hc_sin j₀ hj₀
    exact Or.inl (zeroSum_sin_eq_zero_mem_span S p hS f hf U ψ hU_L2 hK hcSin hcSin_ne hω hsin0
      β hU_sin fun j hj ↦ by rw [hU_sinh j hj, hc0, zero_div, zero_smul])
  · refine Or.inr ?_
    have hc_ne : c ≠ 0 := fun hc0 ↦ hψ <| by
      have hU0 : U = 0 := funext fun j ↦ by
        by_cases hj : p j
        · rw [hU_sin j hj, (mul_eq_zero.1 ((hc_sin j hj).symm.trans hc0)).resolve_right hsin0,
            zero_smul]; rfl
        · rw [hU_sinh j hj, hc0, zero_div, zero_smul]; rfl
      rw [← hU_L2, hU0, starH2HatToL2_zero]
    have hU_sin' (j : Fin N) (hj : p j) : U j = (c / Real.sin ω) • w22Sin zero_lt_one ω := by
      rw [hU_sin j hj, (eq_div_iff hsin0).2 (hc_sin j hj).symm]
    have hsinh_ne : Real.sinh κ ≠ 0 := (sinh_pos_of_pos hκ).ne'
    have hcosh_ne : Real.cosh κ ≠ 0 := (Real.cosh_pos _).ne'
    have hU_eq : U = (c / Real.sin ω) • coupledHat p ω κ := funext fun j ↦ by
      by_cases hj : p j <;> simp only [coupledHat, hj, ↓reduceIte, Pi.smul_apply]
      · exact hU_sin' j hj
      · rw [hU_sinh j hj, smul_smul]; congr 1; field_simp [hsin0, hsinh_ne]
    have h1 := sum_filter_const_mul p cSin (c / Real.sin ω * (ω * Real.cos ω)) U hcSin
      fun j hp ↦ by rw [hU_sin' j hp, map_smul, edgeH2DerivTraceL_w22Sin, smul_eq_mul, mul_one]
    have h2 := sum_filter_const_mul (fun j ↦ ¬ p j) cSinh
      (c / Real.sinh κ * (κ * Real.cosh κ)) U hcSinh fun j hp ↦ by
        rw [hU_sinh j hp, map_smul, edgeH2DerivTraceL_w22Sinh, smul_eq_mul, mul_one]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ p, h1, h2] at hK
    have hK' : (((Finset.univ.filter p).card : ℝ) * cSin * ω) * Real.cos ω * Real.sinh κ +
        (((Finset.univ.filter (fun j ↦ ¬ p j)).card : ℝ) * cSinh * κ) *
          Real.sin ω * Real.cosh κ = 0 := by
      have hdiv := congrArg (· * (Real.sin ω * Real.sinh κ / c)) hK
      rw [zero_mul] at hdiv; field_simp [hsin0, hsinh_ne, hc_ne] at hdiv; linarith
    rw [hrel] at hK'
    have htrig : Real.sin ω * Real.cosh κ = γ * Real.cos ω * Real.sinh κ :=
      sub_eq_zero.1 ((mul_eq_zero.1 (by linarith : (((Finset.univ.filter
        (fun j ↦ ¬ p j)).card : ℝ) * cSinh * κ) *
        (Real.sin ω * Real.cosh κ - γ * Real.cos ω * Real.sinh κ) = 0)).resolve_left
        (mul_ne_zero (mul_ne_zero hnQ hcSinh_ne) hκ.ne'))
    have hcos_ne : Real.cos ω ≠ 0 := fun hcos ↦ by
      rw [hcos, mul_zero, zero_mul, mul_eq_zero] at htrig; exact htrig.elim hsin0 hcosh_ne
    have htan : Real.tan ω = γ * Real.tanh (σ * ω) := by
      rw [← hκ_eq, Real.tan_eq_sin_div_cos, Real.tanh_eq_sinh_div_cosh]
      field_simp [hcos_ne, hcosh_ne]; linarith
    exact ⟨coupled_root_of_tan_eq hω hsin0 hγ hσ htan, hU_eq⟩

private lemma edge_ode_div {N D : ℕ} {kMinus lam : ℝ}
    {U : StarH2Hat (fun _ : Fin N ↦ (1 : ℝ))} {j : Fin N}
    (hode : -(twoPhaseConductivity D kMinus j • edgeSecondDerivL2 1 (U j)) =
      lam • edgeValueL2 1 (edgeH2ToH1 1 (U j)))
    {c c0 : ℝ} (hc : twoPhaseConductivity D kMinus j = c) (hc_ne : c ≠ 0)
    (hc0 : -(c⁻¹ * lam) = c0) :
    edgeSecondDerivL2 1 (U j) = c0 • edgeValueL2 1 (edgeH2ToH1 1 (U j)) := by
  rw [hc] at hode
  have h' := congrArg (fun x : EdgeL2 1 ↦ (-c⁻¹) • x) hode
  simp only [smul_neg, smul_smul, neg_mul, inv_mul_cancel₀ hc_ne, neg_one_smul, neg_neg] at h'
  rwa [hc0] at h'

/-- Every nonzero eigenvector of `starStdOperator` (`L = 1`, `1 ≤ D < N`, `kMinus < 0`) belongs
to the linear span of `starEquilateralModeFamily` (including the `n = 0` fundamental mode). -/
theorem mem_span_starEquilateralModeFamily_of_eigenvector {N D : ℕ} (hD : 1 ≤ D) (hDN : D < N)
    {kMinus : ℝ} (hkM : kMinus < 0)
    (ψ : (starStdOperator (fun _ : Fin N ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) D kMinus).domain)
    (hψ : (ψ : StarL2 (fun _ : Fin N ↦ (1 : ℝ))) ≠ 0) {lam : ℝ}
    (hA : starStdOperator (fun _ : Fin N ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) D kMinus ψ =
      lam • (ψ : StarL2 (fun _ : Fin N ↦ (1 : ℝ)))) :
    (ψ : StarL2 (fun _ : Fin N ↦ (1 : ℝ))) ∈
      Submodule.span ℝ (Set.range (starEquilateralModeFamily hD hDN hkM)) := by
  let ψ' : starOperatorDomainSubmodule (fun _ : Fin N ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) D kMinus :=
    ⟨ψ.1, le_of_eq (starStdOperator_domain _ _ _ _) ψ.2⟩
  let U := starOperatorLift ψ'
  have hU_L2 : starH2HatToL2 (fun _ : Fin N ↦ (1 : ℝ)) U = ψ.1 :=
    starH2HatToL2_starOperatorLift ψ'
  obtain ⟨hL_eq, h0⟩ := mem_starH10Submodule_iff.mp (starOperatorLift_mem_starH10 ψ')
  have hU_kirch := starOperatorLift_kirchhoff ψ'
  let jPos : Fin N := ⟨0, lt_trans hD hDN⟩; let jNeg : Fin N := ⟨D, hDN⟩
  let c : ℝ := edgeTraceL zero_lt_one (edgeH2ToH1 1 (U jPos))
  have hLc (j : Fin N) : edgeTraceL zero_lt_one (edgeH2ToH1 1 (U j)) = c := by
    simpa [c, starH2HatToH1Hat_apply] using hL_eq j jPos
  have h0' (j : Fin N) : edgeTrace0 zero_lt_one (edgeH2ToH1 1 (U j)) = 0 := by
    simpa [starH2HatToH1Hat_apply] using h0 j
  have hode_edge (j : Fin N) : -(twoPhaseConductivity D kMinus j • edgeSecondDerivL2 1 (U j)) =
      lam • edgeValueL2 1 (edgeH2ToH1 1 (U j)) := by
    have hj := congrArg (fun x : StarL2 (fun _ : Fin N ↦ (1 : ℝ)) ↦ x j) hA
    have hj_l2 := congrArg (fun x : StarL2 (fun _ : Fin N ↦ (1 : ℝ)) ↦ x j) hU_L2
    rwa [starStdOperator_apply_coe_eq, PiLp.smul_apply, ← hj_l2, starH2HatToL2_apply] at hj
  set s := Real.sqrt |kMinus|; have hs : 0 < s := Real.sqrt_pos.2 (abs_pos.2 hkM.ne)
  have hs2 : s ^ 2 = -kMinus := by simpa [s, abs_of_neg hkM] using Real.sq_sqrt (abs_nonneg kMinus)
  have hND : (0 : ℝ) < (N : ℝ) - (D : ℝ) := sub_pos.2 (Nat.cast_lt.2 hDN)
  have hD_pos : (0 : ℝ) < (D : ℝ) := by positivity
  have hflt_not : (Finset.univ.filter (fun j : Fin N ↦ ¬ ¬ j.val < D)).card = D := by
    simpa only [not_not] using card_filter_lt hDN.le
  rcases lt_trichotomy lam 0 with hlam | rfl | hlam
  · set a : ℝ := Real.sqrt (lam / kMinus)
    have ha2 : a ^ 2 = lam / kMinus := Real.sq_sqrt (div_nonneg_of_nonpos hlam.le hkM.le)
    have hdic := coupled_eigenvector_dichotomy (fun j : Fin N ↦ ¬ j.val < D) jNeg (by simp [jNeg])
      (negZeroSumSubspace N D) (fun v ↦ by simp [negZeroSumSubspace, zeroSumSubspace])
      (starEqRhoMode N D) (starEqRhoMode_apply N D) U hψ hU_L2 h0' hLc hU_kirch
      kMinus 1 a (s * a) (s * ((N : ℝ) - (D : ℝ)) / (D : ℝ)) s
      (Real.sqrt_pos.2 (div_pos_of_neg_of_neg hlam hkM))
      (mul_pos hs (Real.sqrt_pos.2 (div_pos_of_neg_of_neg hlam hkM)))
      (gamma_neg_pos hD hDN hkM) hs rfl (fun j hj ↦ by simp [hj]) hkM.ne
      (fun j hj ↦ by simp [not_not.1 hj]) one_ne_zero (by rw [hflt_not]; exact hD_pos.ne')
      (by
        rw [card_filter_not_lt hDN.le, hflt_not, Nat.cast_sub hDN.le,
          show kMinus = -s ^ 2 by linarith]; field_simp [hD_pos.ne'])
      (fun j hj ↦ edge_ode_div (hode_edge j) (by simp [hj]) hkM.ne (by rw [ha2]; ring))
      (fun j hj ↦ edge_ode_div (hode_edge j) (by simp [not_not.1 hj]) one_ne_zero
        (by rw [mul_pow, hs2, ha2]; field_simp [hkM.ne]))
    rcases hdic with hspan | ⟨⟨hγσ, ha_eq⟩ | ⟨m', ha_eq⟩, hU_eq⟩
    · exact Submodule.span_mono (by rintro _ ⟨⟨r, m⟩, rfl⟩; exact ⟨Sum.inr (Sum.inl (r, m)), rfl⟩)
        hspan
    · have hgt := (supercrit_iff hD hDN).1 hγσ
      refine mem_span_of_hat_eq_smul hD hDN hkM U _ (c / Real.sin a) hψ hU_L2
        (by rw [hU_eq, ha_eq]) (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))) ?_
      simp only [starEquilateralModeFamily, starEqFundMode, hgt, ↓reduceDIte]; rfl
    · exact mem_span_of_hat_eq_smul hD hDN hkM U _ (c / Real.sin a) hψ hU_L2
        (by rw [hU_eq, ha_eq]; rfl) (Sum.inr (Sum.inr (Sum.inl m'))) rfl
  · have hU_aff (j : Fin N) :
        U j = c • w22Affine zero_lt_one 1 0 ∧ edgeH2DerivTraceL zero_lt_one (U j) = c :=
      edge_w22Affine_eq_of_trace0_eq_zero (by
        have h := hode_edge j; rw [zero_smul] at h
        by_cases hj : j.val < D
        · simp only [twoPhaseConductivity_apply, hj, ↓reduceIte, one_smul] at h
          exact neg_eq_zero.1 h
        · simp only [twoPhaseConductivity_apply, hj, ↓reduceIte] at h
          exact (smul_eq_zero.1 (neg_eq_zero.1 h)).resolve_left hkM.ne) (h0' j) (hLc j)
    have hc_ne : c ≠ 0 := fun hc0 ↦ hψ <| by
      have hU0 : U = 0 := funext fun j ↦ by rw [(hU_aff j).1, hc0, zero_smul]; rfl
      rw [← hU_L2, hU0, starH2HatToL2_zero]
    have hkirch' : ((D : ℝ) + ((N : ℝ) - (D : ℝ)) * kMinus) * c = 0 := by
      have hsp := sum_twoPhaseConductivity_split hDN.le kMinus c
      rw [Finset.sum_congr rfl fun j _ ↦ by rw [(hU_aff j).2],
        ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin N ↦ j.val < D),
        hsp.1, hsp.2] at hU_kirch
      linear_combination hU_kirch
    have heq_crit : |kMinus| = (D : ℝ) / ((N : ℝ) - (D : ℝ)) := by
      have h1 := (mul_eq_zero.1 hkirch').resolve_right hc_ne
      rw [abs_of_neg hkM]; field_simp [hND.ne']; linarith
    have hgt : ¬ (D : ℝ) / ((N : ℝ) - (D : ℝ)) < |kMinus| := by linarith
    have hlt : ¬ |kMinus| < (D : ℝ) / ((N : ℝ) - (D : ℝ)) := by linarith
    refine mem_span_of_hat_eq_smul hD hDN hkM U (starEqHarmonicUnnormHat N) c hψ hU_L2
      (funext fun j ↦ (hU_aff j).1) (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))) ?_
    simp only [starEquilateralModeFamily, starEqFundMode, hgt, hlt, ↓reduceDIte]
  · set b : ℝ := Real.sqrt lam
    have hb2 : b ^ 2 = lam := Real.sq_sqrt hlam.le
    have hdic := coupled_eigenvector_dichotomy (fun j : Fin N ↦ j.val < D) jPos hD
      (posZeroSumSubspace N D) (fun v ↦ by simp [posZeroSumSubspace, zeroSumSubspace])
      (starEqPhiMode N D) (starEqPhiMode_apply N D) U hψ hU_L2 h0' hLc hU_kirch
      1 kMinus b (b / s) ((D : ℝ) / (s * ((N : ℝ) - (D : ℝ)))) (1 / s)
      (Real.sqrt_pos.2 hlam) (div_pos (Real.sqrt_pos.2 hlam) hs)
      (gamma_pos_pos hD hDN hkM) (one_div_pos.2 hs) (by ring)
      (fun j hj ↦ by simp [hj]) one_ne_zero (fun j hj ↦ by simp [hj]) hkM.ne
      (by rw [card_filter_not_lt hDN.le, Nat.cast_sub hDN.le]; exact hND.ne')
      (by
        rw [card_filter_lt hDN.le, card_filter_not_lt hDN.le, Nat.cast_sub hDN.le,
          show kMinus = -s ^ 2 by linarith]; field_simp [hs.ne', hND.ne'])
      (fun j hj ↦ edge_ode_div (hode_edge j) (by simp [hj]) one_ne_zero (by rw [hb2]; ring))
      (fun j hj ↦ edge_ode_div (hode_edge j) (by simp [hj]) hkM.ne
        (by rw [div_pow, hs2, hb2]; ring))
    rcases hdic with hspan | ⟨⟨hγσ, hb_eq⟩ | ⟨m', hb_eq⟩, hU_eq⟩
    · exact Submodule.span_mono (by rintro _ ⟨⟨r, m⟩, rfl⟩; exact ⟨Sum.inl (r, m), rfl⟩) hspan
    · have hlt := (subcrit_iff hD hDN hkM).1 hγσ
      have hgt : ¬ (D : ℝ) / ((N : ℝ) - (D : ℝ)) < |kMinus| := not_lt.2 hlt.le
      refine mem_span_of_hat_eq_smul hD hDN hkM U _ (c / Real.sin b) hψ hU_L2
        (by rw [hU_eq, hb_eq]) (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))) ?_
      simp only [starEquilateralModeFamily, starEqFundMode, hgt, hlt, ↓reduceDIte]; rfl
    · exact mem_span_of_hat_eq_smul hD hDN hkM U _ (c / Real.sin b) hψ hU_L2
        (by rw [hU_eq, hb_eq]; rfl) (Sum.inr (Sum.inr (Sum.inr (Sum.inl m')))) rfl

/-- Completeness of `starEquilateralModeFamily`: its orthogonal complement in `StarL2` is `⊥`. -/
theorem orthogonal_span_starEquilateralModeFamily_eq_bot {N D : ℕ} (hD : 1 ≤ D) (hDN : D < N)
    {kMinus : ℝ} (hkM : kMinus < 0) :
    (Submodule.span ℝ (Set.range (starEquilateralModeFamily hD hDN hkM)))ᗮ = ⊥ := by
  obtain ⟨μ, R, hR, hcomp⟩ := exists_isResolventAt_isCompactOperator_starStdOperator
    (Nat.le_trans hD hDN.le) (fun _ : Fin N ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) D hkM
  refine orthogonal_span_eigenvectors_eq_bot
    (isFormalAdjoint_starStdOperator _ (fun _ ↦ zero_lt_one) D kMinus) hR hcomp _ ?_
  rintro x hx ⟨lam, hAx⟩
  exact mem_span_starEquilateralModeFamily_of_eigenvector hD hDN hkM x hx hAx

/-- Enumeration equivalence `StarEquilateralIdx N D ≃ ℕ`. -/
def starEquilateralIdxEquiv (N D : ℕ) : StarEquilateralIdx N D ≃ ℕ := by
  have _ : Countable (StarEquilateralIdx N D) := inferInstance
  have _ : Infinite (StarEquilateralIdx N D) := Infinite.of_injective
    (fun n : ℕ+ ↦ (Sum.inr (Sum.inr (Sum.inl n)) : StarEquilateralIdx N D))
    fun _ _ h ↦ Sum.inl.inj (Sum.inr.inj (Sum.inr.inj h))
  let _ : Encodable (StarEquilateralIdx N D) := Encodable.ofCountable _
  let _ : Denumerable (StarEquilateralIdx N D) := Denumerable.ofEncodableOfInfinite _
  exact Denumerable.eqv (StarEquilateralIdx N D)

/-- **Repaired Proposition 5.3**: complete orthonormal eigenbasis of
`StarL2 (fun _ : Fin N ↦ 1)` for `starStdOperator` (including the `n = 0` fundamental mode). -/
def starEquilateralHilbertBasis {N D : ℕ} (hD : 1 ≤ D) (hDN : D < N) {kMinus : ℝ}
    (hkM : kMinus < 0) : HilbertBasis ℕ ℝ (StarL2 (fun _ : Fin N ↦ (1 : ℝ))) :=
  HilbertBasis.mkOfOrthogonalEqBot
    ((orthonormal_starEquilateralModeFamily hD hDN hkM).comp _
      (starEquilateralIdxEquiv N D).symm.injective)
    (by
      rw [Set.range_comp, (starEquilateralIdxEquiv N D).symm.surjective.range_eq, Set.image_univ]
      exact orthogonal_span_starEquilateralModeFamily_eq_bot hD hDN hkM)

/-- Eigenvalue sequence corresponding to `starEquilateralHilbertBasis`. -/
def starEquilateralEig {N D : ℕ} (hD : 1 ≤ D) (hDN : D < N) {kMinus : ℝ} (hkM : kMinus < 0) :
    ℕ → ℝ := fun j ↦ starEquilateralModeEig hD hDN hkM ((starEquilateralIdxEquiv N D).symm j)

theorem starEquilateralHilbertBasis_apply {N D : ℕ} (hD : 1 ≤ D) (hDN : D < N) {kMinus : ℝ}
    (hkM : kMinus < 0) (j : ℕ) :
    starEquilateralHilbertBasis hD hDN hkM j =
      starEquilateralModeFamily hD hDN hkM ((starEquilateralIdxEquiv N D).symm j) := by
  rw [starEquilateralHilbertBasis, HilbertBasis.coe_mkOfOrthogonalEqBot]; rfl

theorem starEquilateralHilbertBasis_mem_domain_and_eig {N D : ℕ} (hD : 1 ≤ D) (hDN : D < N)
    {kMinus : ℝ} (hkM : kMinus < 0) (j : ℕ) :
    ∃ hm : starEquilateralHilbertBasis hD hDN hkM j ∈
        (starStdOperator (fun _ : Fin N ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) D kMinus).domain,
      starStdOperator (fun _ : Fin N ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) D kMinus
          ⟨starEquilateralHilbertBasis hD hDN hkM j, hm⟩ =
        starEquilateralEig hD hDN hkM j • starEquilateralHilbertBasis hD hDN hkM j := by
  rw [starEquilateralHilbertBasis_apply]
  exact (starEquilateralModeFamily_mem_domain_and_eig hD hDN hkM _).2

/-- Index type for the paper's `n ≥ 1` equilateral subfamilies, omitting `ψ_fund`. -/
abbrev PaperEquilateralIdx (N D : ℕ) : Type :=
  (Fin (Module.finrank ℝ (posZeroSumSubspace N D)) × ℕ) ⊕
    (Fin (Module.finrank ℝ (negZeroSumSubspace N D)) × ℕ) ⊕ ℕ+ ⊕ ℕ+

private def paperToFullIdx (N D : ℕ) : PaperEquilateralIdx N D → StarEquilateralIdx N D
  | Sum.inl p => Sum.inl p
  | Sum.inr (Sum.inl p) => Sum.inr (Sum.inl p)
  | Sum.inr (Sum.inr (Sum.inl n)) => Sum.inr (Sum.inr (Sum.inl n))
  | Sum.inr (Sum.inr (Sum.inr n)) => Sum.inr (Sum.inr (Sum.inr (Sum.inl n)))

private lemma paperToFullIdx_ne_fund (N D : ℕ) (i : PaperEquilateralIdx N D) :
    paperToFullIdx N D i ≠ Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))) := by
  rcases i with _ | _ | _ | _ <;> simp [paperToFullIdx]

/-- The `n ≥ 1` eigenmode family listed in Section 5.1 before Proposition `\label{base}`. -/
def paperEquilateralSubmode {N D : ℕ} (hD : 1 ≤ D) (hDN : D < N) {kMinus : ℝ} (hkM : kMinus < 0) :
    PaperEquilateralIdx N D → StarL2 (fun _ : Fin N ↦ (1 : ℝ)) :=
  fun i ↦ starEquilateralModeFamily hD hDN hkM (paperToFullIdx N D i)

private lemma starEqFundMode_ortho_paperEquilateralSubmodes {N D : ℕ} (hD : 1 ≤ D) (hDN : D < N)
    {kMinus : ℝ} (hkM : kMinus < 0) :
    starEqFundMode hD hDN hkM ∈
      (Submodule.span ℝ (Set.range (paperEquilateralSubmode hD hDN hkM)))ᗮ := by
  rw [Submodule.mem_orthogonal]
  have hle : Submodule.span ℝ (Set.range (paperEquilateralSubmode hD hDN hkM)) ≤
      LinearMap.ker (innerSL ℝ (starEqFundMode hD hDN hkM)).toLinearMap := by
    rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
    change ⟪starEquilateralModeFamily hD hDN hkM (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))),
      starEquilateralModeFamily hD hDN hkM (paperToFullIdx N D i)⟫_ℝ = 0
    exact (orthonormal_starEquilateralModeFamily hD hDN hkM).2 (paperToFullIdx_ne_fund N D i).symm
  exact fun u hu ↦ by rw [real_inner_comm]; exact hle hu

/-- **Counterexample to Proposition `\label{base}` as stated**: for every `1 ≤ D < N` and
`kMinus < 0`, the fundamental mode `starEqFundMode` is nonzero and orthogonal to the span of all
`n ≥ 1` modes `paperEquilateralSubmode` listed in Section 5.1. -/
theorem exists_ne_zero_ortho_paperEquilateralSubmodes {N D : ℕ} (hD : 1 ≤ D) (hDN : D < N)
    {kMinus : ℝ} (hkM : kMinus < 0) :
    ∃ ψ : StarL2 (fun _ : Fin N ↦ (1 : ℝ)), ψ ≠ 0 ∧
      ψ ∈ (Submodule.span ℝ (Set.range (paperEquilateralSubmode hD hDN hkM)))ᗮ :=
  ⟨starEqFundMode hD hDN hkM, norm_ne_zero_iff.1 (by
      rw [(starEqFundMode_mem_domain_and_eig hD hDN hkM).1]; exact one_ne_zero),
    starEqFundMode_ortho_paperEquilateralSubmodes hD hDN hkM⟩

/-- Concrete counterexample witness at `N = 2`, `D = 1`, `kMinus = -1` (critical resonance): the
missing `λ = 0` harmonic mode is nonzero and orthogonal to all `n ≥ 1` modes. -/
theorem exists_ne_zero_ortho_paperEquilateralSubmodes_critical_two :
    ∃ ψ : StarL2 (fun _ : Fin 2 ↦ (1 : ℝ)), ψ ≠ 0 ∧
      ψ ∈ (Submodule.span ℝ (Set.range (paperEquilateralSubmode (N := 2) (D := 1)
        le_rfl (by omega) (kMinus := (-1 : ℝ)) (by norm_num))))ᗮ ∧
      ∃ hm : ψ ∈ (starStdOperator (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) 1
          (-1 : ℝ)).domain,
        starStdOperator (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) 1 (-1 : ℝ)
          ⟨ψ, hm⟩ = 0 := by
  have hspec := starEqFundMode_mem_domain_and_eig (N := 2) (D := 1) le_rfl (by omega)
    (kMinus := (-1 : ℝ)) (by norm_num)
  have heig : starEqFundEig (N := 2) (D := 1) le_rfl (by omega)
      (kMinus := (-1 : ℝ)) (by norm_num) = 0 := by
    simp only [starEqFundEig, show ¬ ((1 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) < |(-1 : ℝ)|
      by norm_num, show ¬ |(-1 : ℝ)| < ((1 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) - ((1 : ℕ) : ℝ))
      by norm_num, ↓reduceDIte]
  obtain ⟨hm, hAx⟩ := hspec.2; rw [heig, zero_smul] at hAx
  exact ⟨starEqFundMode le_rfl (by omega) (by norm_num),
    norm_ne_zero_iff.1 (by rw [hspec.1]; exact one_ne_zero),
    starEqFundMode_ortho_paperEquilateralSubmodes le_rfl (by omega) (by norm_num), hm, hAx⟩

/-- Concrete counterexample witness at `N = 2`, `D = 1`, `kMinus = -2` (supercritical regime):
the missing `n = 0` negative-eigenvalue mode (`a₀ ∈ (0, π)`) is nonzero and orthogonal to all
`n ≥ 1` modes. -/
theorem exists_ne_zero_ortho_paperEquilateralSubmodes_supercritical_two :
    ∃ ψ : StarL2 (fun _ : Fin 2 ↦ (1 : ℝ)), ψ ≠ 0 ∧
      ψ ∈ (Submodule.span ℝ (Set.range (paperEquilateralSubmode (N := 2) (D := 1)
        le_rfl (by omega) (kMinus := (-2 : ℝ)) (by norm_num))))ᗮ ∧
      ∃ lam < (0 : ℝ), ∃ hm : ψ ∈ (starStdOperator (fun _ : Fin 2 ↦ (1 : ℝ))
          (fun _ ↦ zero_lt_one) 1 (-2 : ℝ)).domain,
        starStdOperator (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) 1 (-2 : ℝ)
          ⟨ψ, hm⟩ = lam • ψ := by
  have hspec := starEqFundMode_mem_domain_and_eig (N := 2) (D := 1) le_rfl (by omega)
    (kMinus := (-2 : ℝ)) (by norm_num)
  have hgt : ((1 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) < |(-2 : ℝ)| := by norm_num
  refine ⟨starEqFundMode le_rfl (by omega) (by norm_num),
    norm_ne_zero_iff.1 (by rw [hspec.1]; exact one_ne_zero),
    starEqFundMode_ortho_paperEquilateralSubmodes le_rfl (by omega) (by norm_num),
    starEqFundEig le_rfl (by omega) (by norm_num), ?_, hspec.2⟩
  simp only [starEqFundEig, hgt, ↓reduceDIte]
  have ha0 := (tanTanhZeroRoot_mem_Ioo (gamma_neg_pos (N := 2) (D := 1) le_rfl (by omega)
    (kMinus := (-2 : ℝ)) (by norm_num)) (Real.sqrt_pos.2 (abs_pos.2 (by norm_num)))
    ((supercrit_iff (N := 2) (D := 1) le_rfl (by omega)).2 hgt)).1
  nlinarith [sq_pos_of_pos ha0]

end Papers.arxiv_2407_06661
