module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Lazag, "The 2D Toda lattice
   hierarchy for multiplicative statistics of Schur measures", arXiv:2403.18141 (v3),
   https://arxiv.org/abs/2403.18141. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Analysis.Complex.Laurent.Basic
public import Papers.arxiv_2403_18141.CasimirHirota
public import Papers.arxiv_2403_18141.ErrataWitnesses
public import Papers.arxiv_2403_18141.MultiplicativeFock

import TauCeti.Analysis.Complex.Laurent.Expansion

/-!
# Concrete Counterexamples for Source Erratum E8 (Toda Bilinear & Lemma 5.2 Discrepancies)

This module formalizes explicit counterexamples on genuine analytic parameter sequences, weights,
Fock vectors, and Fredholm $\tau$-functions under standard Lean axioms for the remaining sign and
index discrepancies in group E8 (`2D_Toda_mult._schur._main_1_.tex` lines `170--171`, `539`,
`581`, `632`, `638`) of Pierre Lazag's *The 2D Toda lattice hierarchy for multiplicative statistics
of Schur measures* (`arXiv:2403.18141v3`). Note that in `v3`, the author already fixed the
definition $A_\sigma := \prod_{k \in \mathbb{Z}'} (I - \sigma(k)\psi_k\psi_k^*)$ at line `592`
and the parameter signs `(t, t')` in Lemma 5.2 (`lem:expansion`, line `632`).

## Main declarations

* `Papers.«arxiv-2403.18141».erratum_A_sigma_product_vanishes`: refutes only the residual
  proof-line parenthesization `(1 - \sigma(k-n)) \psi_{k-n}\psi_{k-n}^*` in `eq:fredholmsigma`
  (`2D_Toda_mult._schur._main_1_.tex:638`, shown at `n = 0`; the definition
  $A_\sigma := \prod_{k \in \mathbb{Z}'} (I - \sigma(k)\psi_k\psi_k^*)$ at line `592` was already
  fixed in `v3`).
* `Papers.«arxiv-2403.18141».erratum_lem2_charge_sign`: Lemma 5.2 (`lem:expansion`,
  `2D_Toda_mult._schur._main_1_.tex:632`; charge sign `n` vs `-n`; the `v1` parameter negation
  `(-t, -t')` was already fixed to `(t, t')` in `v3`).
* `Papers.«arxiv-2403.18141».erratum_hirotagene_rhs_params_typo`: Proposition 4.2 (`prop:schurtau`,
  `eq:hirotagene`, `2D_Toda_mult._schur._main_1_.tex:539, 581`; right-hand arguments `t ± s'`
  instead of `t' ± s'`).
* `Papers.«arxiv-2403.18141».erratum_hirota_unshifted_indices`: Theorem 1.3 (`thm:thm1`,
  `eq:hirota`, `2D_Toda_mult._schur._main_1_.tex:170--171`; unshifted indices `τ_{m+1}, τ_l` on
  LHS and `τ_m, τ_{l+1}` on RHS).

## Source correspondence

* Theorem 1.3 (`thm:thm1`, `eq:hirota`, `2D_Toda_mult._schur._main_1_.tex:170--171`),
  Proposition 4.2 (`prop:schurtau`, `eq:hirotagene`, `2D_Toda_mult._schur._main_1_.tex:539, 581`),
  and Lemma 5.2 (`lem:expansion`, `eq:fredholmsigma`,
  `2D_Toda_mult._schur._main_1_.tex:632, 638`; `A_\sigma` definition fixed at line `592`).
-/

public section

namespace Papers.arxiv_2403_18141

open Complex Filter Finset Topology
open scoped ENNReal NNReal Matrix

private lemma halfInt_addToInt_apply (x y : HalfInt) : x.addToInt y = x.toInt + y.toInt + 1 := by
  have h := HalfInt.addToInt_neg_left (-x) y
  rw [HalfInt.neg_neg, HalfInt.neg_toInt] at h
  linarith

private lemma hasSum_exp_of_smul (w : ℂ) :
    HasSum (fun n : ℕ ↦ w ^ n / (Nat.factorial n : ℂ)) (Complex.exp w) := by
  have hg : gammaFn 1 (w • e1Seq) = Complex.exp w := by
    rw [gammaFn_def, tsum_eq_single (1 : ℕ+)]
    · simp [e1Seq_apply]
    · intro n hn; simp [e1Seq_apply, hn]
  have hs := hasSum_gammaCoeff (hasAnalyticRadius_smul (hasAnalyticRadius_e1Seq one_lt_two) w)
    (z := (1 : ℂ)) (by norm_num)
  rw [hg] at hs
  exact hs.congr_fun fun n ↦ by rw [gammaCoeff_smul_e1Seq, one_pow, mul_one]

/-! ### 1. Residual product `(1 - σ(k-n)) ψ_{k-n} ψ_{k-n}^*` (`eq:fredholmsigma`) -/

/-- Counterexample for the residual proof-line parenthesization
`(1 - \sigma(k-n)) \psi_{k-n}\psi_{k-n}^*` in `eq:fredholmsigma`
(`2D_Toda_mult._schur._main_1_.tex:638`, shown at `n = 0`): for `σ = 0` and any finite window `W`
with `⟨0⟩ ∈ W`, the literal finite product `∏_{k ∈ W} (1 - σ(k)) ψ_k ψ_k^*` annihilates `v_0`,
whereas `diagMultCLM 0 v_0 = v_0 ≠ 0`. Note that the definition
$A_\sigma := \prod_{k \in \mathbb{Z}'} (I - \sigma(k)\psi_k\psi_k^*)$ at
`2D_Toda_mult._schur._main_1_.tex:592` was already fixed by the author in `arXiv:2403.18141v3`. -/
theorem erratum_A_sigma_product_vanishes :
    ∀ W : Finset HalfInt, ⟨0⟩ ∈ W →
      (((W.sort (· ≤ ·)).map fun k ↦
        (1 - ((0 : HalfInt → ℝ) k : ℂ)) • (psiCLM k * psiStarCLM k)).prod)
          (vacuumVec 0) = 0 ∧
      diagMultCLM 0 (vacuumVec 0) = vacuumVec 0 ∧
      vacuumVec 0 ≠ 0 := by
  intro W hW
  have hprod : ∀ L : List HalfInt,
      ((L.map fun k ↦ (1 - ((0 : HalfInt → ℝ) k : ℂ)) • (psiCLM k * psiStarCLM k)).prod)
        (vacuumVec 0) = if ∀ k ∈ L, k.toInt < 0 then vacuumVec 0 else 0 := by
    intro L
    induction L with
    | nil => simp
    | cons a tl ih =>
      rw [List.map_cons, List.prod_cons, mul_apply_eq_comp, ih]
      simp only [Pi.zero_apply, Complex.ofReal_zero, sub_zero, one_smul, List.mem_cons,
        forall_eq_or_imp]
      by_cases htl : ∀ k ∈ tl, k.toInt < 0
      · rw [ite_eq_left htl, vacuumVec_def, ContinuousLinearMap.mul_def,
          psiCLM_comp_psiStarCLM_wedgeBasis, mayaMem_chargeVacuum]
        by_cases ha : a.toInt < 0
        · rw [ite_eq_left (by simp [ha]), ite_eq_left ⟨ha, htl⟩]
        · rw [ite_eq_right (by simp [ha]), ite_eq_right fun h ↦ ha h.1]
      · rw [ite_eq_right htl, map_zero, ite_eq_right fun h ↦ htl h.2]
  have h0 : ¬ ∀ k ∈ W.sort (· ≤ ·), k.toInt < 0 := fun h ↦ by
    have := h ⟨0⟩ ((W.mem_sort (· ≤ ·)).mpr hW)
    simp at this
  have hne : vacuumVec 0 ≠ 0 := fun h ↦ by
    have h1 := congrArg (fun u : WedgeHilbert ↦ u (chargeVacuum 0)) h
    rw [vacuumVec_def, wedgeBasis_apply, ite_eq_left rfl, lp.coeFn_zero, Pi.zero_apply] at h1
    exact one_ne_zero h1
  refine ⟨(hprod _).trans (ite_eq_right h0), ?_, hne⟩
  rw [diagMultCLM_zero, ContinuousLinearMap.id_apply]

/-! ### 2. `tauFn` and `diagMultCLM` at `singlePos0`, and Lemma 5.2 counterexample -/

private lemma tauFn_singlePos0 {t t' : ParamSeq} {R₁ R₂ : ℝ}
    (ht : HasAnalyticRadius t R₁) (ht' : HasAnalyticRadius t' R₂) (n : ℤ) :
    tauFn n t t' singlePos0 =
      zPartFn t t' *
        (1 - kernelCoeff t t' (fun w ↦ (HalfInt.posIndicator w : ℂ)) ⟨n⟩ ⟨n⟩) := by
  have htend := tendsto_minor_sum_tauFn ht ht' isSummableNegWeight_singlePos0 n
  have hconst : Tendsto (fun _ : Finset HalfInt ↦ zPartFn t t' *
      (1 - kernelCoeff t t' (fun w ↦ (HalfInt.posIndicator w : ℂ)) ⟨n⟩ ⟨n⟩))
      atTop (𝓝 _) := tendsto_const_nhds
  refine tendsto_nhds_unique htend (hconst.congr' ?_)
  refine Filter.eventually_atTop.mpr ⟨{⟨n⟩}, fun S hS ↦ congrArg (zPartFn t t' * ·) ?_⟩
  have hnS : ⟨n⟩ ∈ S := hS (Finset.mem_singleton_self _)
  have hpow : ({∅, {⟨n⟩}} : Finset (Finset HalfInt)) ⊆ S.powerset := fun X hX ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_powerset] at hX ⊢
    rcases hX with rfl | rfl <;> simp [hnS]
  rw [← Finset.sum_subset hpow]
  · have hne : (∅ : Finset HalfInt) ≠ {⟨n⟩} := Finset.empty_ne_singleton _
    have hadd : (⟨n⟩ : HalfInt).addInt (-n) = ⟨0⟩ :=
      HalfInt.ext (by rw [HalfInt.addInt_toInt]; dsimp; ring)
    rw [Finset.sum_pair hne, Finset.card_empty, pow_zero, Finset.prod_empty,
      Matrix.det_isEmpty, Finset.card_singleton, pow_one, Finset.prod_singleton,
      hadd, singlePos0_apply, ite_eq_left rfl, Matrix.det_unique]
    simp; ring
  · intro X _ hX
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hX
    obtain ⟨x, hxX, hxn⟩ : ∃ x ∈ X, x ≠ ⟨n⟩ := by
      by_contra h; push Not at h
      rcases Finset.eq_empty_or_nonempty X with rfl | ⟨y, hy⟩
      · exact hX.1 rfl
      · exact hX.2 (Finset.eq_singleton_iff_unique_mem.mpr ⟨(h y hy) ▸ hy, h⟩)
    have h0 : ∏ y ∈ X, (singlePos0 (y.addInt (-n)) : ℂ) = 0 :=
      Finset.prod_eq_zero hxX (by
        rw [singlePos0_apply, ite_eq_right fun h0 ↦ hxn (HalfInt.ext (by
          have := congrArg HalfInt.toInt h0
          rw [HalfInt.addInt_toInt] at this
          change x.toInt + -n = (0 : ℤ) at this
          dsimp; omega)), Complex.ofReal_zero])
    rw [h0, mul_zero, zero_mul]

private lemma diagMultCLM_singlePos0_eq :
    diagMultCLM singlePos0 = 1 - occProjFin 1 (fun _ ↦ ⟨0⟩) := by
  refine ContinuousLinearMap.ext fun u ↦ ((wedgeHilbertBasis.hasSum_repr u).mapL _).unique
    (((wedgeHilbertBasis.hasSum_repr u).mapL _).congr_fun fun S ↦ ?_)
  simp only [wedgeHilbertBasis_apply, map_smul]; congr 1
  rw [diagMultCLM_wedgeBasis isSummableNegWeight_singlePos0, sub_apply,
    one_apply_eq_self, occProjFin_wedgeBasis]
  by_cases h0 : mayaMem S ⟨0⟩ = true
  · have hm : mayaMultWeight singlePos0 S = 0 := by
      rw [mayaMultWeight_eraseSite isSummableNegWeight_singlePos0 h0, singlePos0_apply,
        ite_eq_left rfl, sub_self, zero_mul]
    rw [hm, Complex.ofReal_zero, zero_smul, ite_eq_left (fun _ ↦ h0), sub_self]
  · have hm : mayaMultWeight singlePos0 S = 1 := by
      rw [mayaMultWeight_def]
      exact (tprod_congr fun x : {k : HalfInt // mayaMem S k = true} ↦ by
        have hx : x.1 ≠ ⟨0⟩ := fun h ↦ h0 (h ▸ x.2)
        rw [singlePos0_apply, ite_eq_right hx, sub_zero]).trans tprod_one
    rw [hm, Complex.ofReal_one, one_smul, ite_eq_right (fun h ↦ h0 (h 0)), sub_zero]

/-- Counterexample for Lemma 5.2 (`lem:expansion`, `2D_Toda_mult._schur._main_1_.tex:632`):
the identity prints `⟨Γ_+(t) A_σ Γ_-(t') v_n, v_n⟩ = τ_n(t, t'; σ)` with the wrong charge sign
(`n` instead of `-n`), refuted at `n = 1, t = 0, t' = 0` where `τ_1(0, 0; singlePos0) = 1`
whereas `⟨A_{singlePos0} v_1, v_1⟩ = 0`. (The parameter negation `(-t, -t')` from `v1` was
already fixed to `(t, t')` by the author in `arXiv:2403.18141v3`.) -/
theorem erratum_lem2_charge_sign :
    tauFn 1 0 0 singlePos0 = 1 ∧ tildeTauFn 1 0 0 (diagMultCLM singlePos0) = 0 ∧ (1 : ℂ) ≠ 0 := by
  have h1_tau : tauFn 1 0 0 singlePos0 = 1 := by
    rw [tauFn_singlePos0 (hasAnalyticRadius_zero one_lt_two) (hasAnalyticRadius_zero one_lt_two) 1,
      zPartFn_zero_left, one_mul]
    have hK0 : kernelCoeff 0 0 (fun w ↦ (HalfInt.posIndicator w : ℂ)) ⟨1⟩ ⟨1⟩ = 0 := by
      rw [kernelCoeff_def]
      refine (tsum_congr fun k ↦ ?_).trans tsum_zero
      rw [HalfInt.posIndicator_apply, halfInt_addToInt_apply]
      by_cases hk : 0 ≤ k.toInt
      · have hne : (⟨1⟩ : HalfInt).toInt + k.toInt + 1 ≠ 0 := by dsimp; omega
        rw [jCoeff_zero_zero, ite_eq_right hne, mul_zero, zero_mul]
      · rw [ite_eq_right hk, Complex.ofReal_zero, zero_mul, zero_mul]
    rw [hK0, sub_zero]
  have h1_tilde : tildeTauFn 1 0 0 (diagMultCLM singlePos0) = 0 := by
    rw [tildeTauFn_def, gammaMinusVac_zero, diagMultCLM_singlePos0_eq, sub_apply, one_apply_eq_self,
      vacuumVec_def, occProjFin_wedgeBasis, ite_eq_left (fun _ ↦ by simp [mayaMem_chargeVacuum]),
      sub_self, fockPairing_def]; simp
  exact ⟨h1_tau, h1_tilde, one_ne_zero⟩

/-! ### 3. Circle Laurent helpers and Proposition 4.2 / Theorem 1.3 counterexamples -/

private lemma circleLaurentCoeff_exp_neg_two_inv {r : ℝ} (hr : 0 < r) :
    TauCeti.circleLaurentCoeff (fun z : ℂ ↦ Complex.exp (-2 * z⁻¹)) 0 r 0 = 1 := by
  let a : ℤ → ℂ := fun k ↦ if k ≤ 0 then (-2 : ℂ) ^ (-k).toNat / (Nat.factorial (-k).toNat : ℂ)
    else 0
  have hnorm : Summable (fun k : ℤ ↦ ‖a k‖ * r ^ k) := by
    refine summable_int_iff_summable_nat_and_neg.mpr ⟨?_, ?_⟩
    · refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
      rw [Finset.mem_singleton] at hn
      dsimp [a]; rw [ite_eq_right (by omega : ¬ (n : ℤ) ≤ 0), norm_zero, zero_mul]
    · have hexp : Summable (fun n : ℕ ↦ (2 / r) ^ n / (Nat.factorial n : ℝ)) :=
        Real.summable_pow_div_factorial (2 / r)
      exact hexp.congr fun n ↦ by
        dsimp [a]
        rw [ite_eq_left (by omega : -(n : ℤ) ≤ 0), show (-(-(n : ℤ))).toNat = n by omega,
          norm_div, norm_pow, norm_neg, show ‖(2 : ℂ)‖ = 2 by norm_num,
          Complex.norm_natCast, zpow_neg, zpow_natCast, div_pow]
        field_simp [pow_ne_zero n hr.ne']
  have hs : ∀ z ∈ Metric.sphere (0 : ℂ) r,
      HasSum (fun k : ℤ ↦ (z - 0) ^ k • a k) (Complex.exp (-2 * z⁻¹)) := by
    intro z hz
    rw [Metric.mem_sphere, dist_zero_right] at hz
    let g : ℤ → ℂ := fun k ↦ (z - 0) ^ k • a k
    have hexp := hasSum_exp_of_smul (-2 * z⁻¹)
    have hsub : HasSum (fun n : ℕ ↦ g (-(n : ℤ))) (Complex.exp (-2 * z⁻¹)) := by
      refine hexp.congr_fun fun n ↦ ?_
      dsimp only [g, a]
      rw [ite_eq_left (by omega : -(n : ℤ) ≤ 0), show (-(-(n : ℤ))).toNat = n by omega,
        sub_zero, smul_eq_mul, zpow_neg, zpow_natCast, ← inv_pow, mul_pow]
      ring
    have h0 : ∀ k ∉ Set.range (fun n : ℕ ↦ -(n : ℤ)), g k = 0 := fun k hk ↦ by
      have hk_pos : 0 < k := by
        by_contra hle
        have hnk : 0 ≤ -k := by omega
        exact hk ⟨(-k).toNat, by dsimp only; rw [Int.toNat_of_nonneg hnk]; omega⟩
      dsimp only [g, a]; rw [ite_eq_right (by omega), smul_zero]
    exact (Function.Injective.hasSum_iff (fun _ _ h ↦ by omega) h0).mp hsub
  have ha0 : a 0 = 1 := by simp [a]
  exact (TauCeti.circleLaurentCoeff_eq_of_hasSum_sphere hr hs hnorm 0).trans ha0

private lemma circleLaurentCoeff_exp_two_sub_two_id {r : ℝ} (hr : 0 < r) :
    TauCeti.circleLaurentCoeff (fun z : ℂ ↦ Complex.exp (2 - 2 * z)) 0 r 0 = Complex.exp 2 := by
  let a : ℤ → ℂ := fun k ↦ if 0 ≤ k then Complex.exp 2 *
    ((-2 : ℂ) ^ k.toNat / (Nat.factorial k.toNat : ℂ)) else 0
  have hnorm : Summable (fun k : ℤ ↦ ‖a k‖ * r ^ k) := by
    refine summable_int_iff_summable_nat_and_neg.mpr ⟨?_, ?_⟩
    · have hexp : Summable (fun n : ℕ ↦ (2 * r) ^ n / (Nat.factorial n : ℝ)) :=
        Real.summable_pow_div_factorial (2 * r)
      exact (hexp.mul_left ‖Complex.exp 2‖).congr fun n ↦ by
        dsimp [a]
        rw [norm_mul, norm_div, norm_pow, norm_neg, show ‖(2 : ℂ)‖ = 2 by norm_num,
          Complex.norm_natCast, zpow_natCast, mul_pow]
        ring
    · refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
      rw [Finset.mem_singleton] at hn
      dsimp [a]; rw [ite_eq_right (by omega : ¬ (0 : ℤ) ≤ -(n : ℤ)), norm_zero, zero_mul]
  have hs : ∀ z ∈ Metric.sphere (0 : ℂ) r,
      HasSum (fun k : ℤ ↦ (z - 0) ^ k • a k) (Complex.exp (2 - 2 * z)) := by
    intro z _
    let g : ℤ → ℂ := fun k ↦ (z - 0) ^ k • a k
    have hexp : HasSum (fun n : ℕ ↦ Complex.exp 2 * ((-2 * z) ^ n / (Nat.factorial n : ℂ)))
        (Complex.exp 2 * Complex.exp (-2 * z)) := (hasSum_exp_of_smul (-2 * z)).mul_left _
    have hexp_eq : Complex.exp 2 * Complex.exp (-2 * z) = Complex.exp (2 - 2 * z) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [hexp_eq] at hexp
    have hsub : HasSum (fun n : ℕ ↦ g (n : ℤ)) (Complex.exp (2 - 2 * z)) := by
      refine hexp.congr_fun fun n ↦ ?_
      dsimp only [g, a]
      rw [ite_eq_left (Int.natCast_nonneg n), Int.toNat_natCast, sub_zero, smul_eq_mul,
        zpow_natCast, mul_pow, mul_comm ((-2 : ℂ) ^ n) (z ^ n)]
      ring
    have h0 : ∀ k ∉ Set.range (Nat.cast : ℕ → ℤ), g k = 0 := fun k hk ↦ by
      have hk_neg : k < 0 := by
        by_contra hge
        exact hk ⟨k.toNat, by omega⟩
      dsimp only [g, a]; rw [ite_eq_right (by omega), smul_zero]
    exact (Nat.cast_injective.hasSum_iff h0).mp hsub
  have ha0 : a 0 = Complex.exp 2 := by simp [a]
  exact (TauCeti.circleLaurentCoeff_eq_of_hasSum_sphere hr hs hnorm 0).trans ha0

/-- Counterexample for Proposition 4.2 (`prop:schurtau`, `eq:hirotagene`,
`2D_Toda_mult._schur._main_1_.tex:539, 581`): the literal right-hand side prints `t ± s'` instead
of `t' ± s'`, which fails already at `A = 1`, `t = e1Seq`, `t' = 0`, `s = 0`, `s' = e1Seq`,
`m = 0`, `l = 0`, `r = 3 / 4`, giving `exp 2` instead of `1`. -/
theorem erratum_hirotagene_rhs_params_typo :
    let t : ParamSeq := e1Seq
    let t' : ParamSeq := 0
    let s : ParamSeq := 0
    let s' : ParamSeq := e1Seq
    let badRHS : ℂ → ℂ := fun z ↦
      gammaFn z⁻¹ ((2 : ℂ) • s) *
        tildeTauFn 0 (t + s - shiftUnit z) (t + s') 1 *
        tildeTauFn 1 (t - s + shiftUnit z) (t - s') 1
    HasAnalyticRadius t 2 ∧ HasAnalyticRadius t' 2 ∧
      HasAnalyticRadius s 2 ∧ HasAnalyticRadius s' 2 ∧
      TauCeti.circleLaurentCoeff (hirotaGenLHS t t' s s' 0 0 1) 0 (3 / 4) 0 = 1 ∧
      TauCeti.circleLaurentCoeff badRHS 0 (3 / 4) 0 = Complex.exp 2 ∧
      Complex.exp 2 ≠ (1 : ℂ) := by
  dsimp only
  let t : ParamSeq := e1Seq
  let t' : ParamSeq := 0
  let s : ParamSeq := 0
  let s' : ParamSeq := e1Seq
  let badRHS : ℂ → ℂ := fun z ↦
    gammaFn z⁻¹ ((2 : ℂ) • s) *
      tildeTauFn 0 (t + s - shiftUnit z) (t + s') 1 *
      tildeTauFn 1 (t - s + shiftUnit z) (t - s') 1
  have ht : HasAnalyticRadius t 2 := hasAnalyticRadius_e1Seq one_lt_two
  have ht' : HasAnalyticRadius t' 2 := hasAnalyticRadius_zero one_lt_two
  have hs : HasAnalyticRadius s 2 := hasAnalyticRadius_zero one_lt_two
  have hs' : HasAnalyticRadius s' 2 := hasAnalyticRadius_e1Seq one_lt_two
  have hR11 : (1 : ℝ) < 11 / 10 := by norm_num
  have ht_11 : HasAnalyticRadius t (11 / 10) := hasAnalyticRadius_mono ht hR11 (by norm_num)
  have hs'_11 : HasAnalyticRadius s' (11 / 10) := hasAnalyticRadius_mono hs' hR11 (by norm_num)
  have hLHS_on : Set.EqOn (hirotaGenLHS t t' s s' 0 0 1)
      (fun z ↦ Complex.exp (-2 * z⁻¹)) (Metric.sphere (0 : ℂ) (3 / 4)) := by
    intro z hz
    rw [Metric.mem_sphere, dist_zero_right] at hz
    have hsu : HasAnalyticRadius (shiftUnit z) (11 / 10) :=
      hasAnalyticRadius_shiftUnit hR11 (by rw [hz]; norm_num)
    rw [hirotaGenLHS_def, zero_add, show t + s = t from add_zero t,
      show t - s = t from sub_zero t, show t' + s' = s' from zero_add s',
      show t' - s' = -s' from zero_sub s',
      tildeTauFn_one ht_11 (hasAnalyticRadius_add hs'_11 hsu) 1,
      tildeTauFn_one ht_11 (hasAnalyticRadius_sub (hasAnalyticRadius_neg hs'_11) hsu) 0]
    have hZ1 : zPartFn t (s' + shiftUnit z) = Complex.exp (1 + z) := by
      rw [zPartFn_def, tsum_eq_single (1 : ℕ+)]
      · dsimp [t, s']; simp [e1Seq_apply, shiftUnit_apply]
      · intro n hn; dsimp [t]; rw [e1Seq_apply, ite_eq_right hn, mul_zero, zero_mul]
    have hZ2 : zPartFn t (-s' - shiftUnit z) = Complex.exp (-(1 + z)) := by
      rw [zPartFn_def, tsum_eq_single (1 : ℕ+)]
      · dsimp [t, s']; simp [e1Seq_apply, shiftUnit_apply]; ring_nf
      · intro n hn; dsimp [t]; rw [e1Seq_apply, ite_eq_right hn, mul_zero, zero_mul]
    have hgam : gammaFn z⁻¹ (-((2 : ℂ) • s')) = Complex.exp (-2 * z⁻¹) := by
      rw [gammaFn_def, tsum_eq_single (1 : ℕ+)]
      · dsimp [s']; simp [e1Seq_apply]
      · intro n hn; dsimp [s']; simp [e1Seq_apply, hn]
    rw [hZ1, hZ2, hgam, mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
  have hRHS_on : Set.EqOn badRHS
      (fun z ↦ Complex.exp (2 - 2 * z)) (Metric.sphere (0 : ℂ) (3 / 4)) := by
    intro z hz
    rw [Metric.mem_sphere, dist_zero_right] at hz
    have hsu : HasAnalyticRadius (shiftUnit z) (11 / 10) :=
      hasAnalyticRadius_shiftUnit hR11 (by rw [hz]; norm_num)
    dsimp only [badRHS]
    rw [show t + s = t from add_zero t, show t - s = t from sub_zero t,
      show s = 0 from rfl, smul_zero, gammaFn_zero, one_mul,
      show t - s' = 0 from sub_self _,
      tildeTauFn_one (hasAnalyticRadius_sub ht_11 hsu) (hasAnalyticRadius_add ht_11 hs'_11) 0,
      tildeTauFn_one (hasAnalyticRadius_add ht_11 hsu) (hasAnalyticRadius_zero one_lt_two) 1,
      zPartFn_zero_right, mul_one, zPartFn_def, tsum_eq_single (1 : ℕ+)]
    · dsimp [t, s']
      simp only [e1Seq_apply, shiftUnit_apply]
      norm_num; congr 1; ring
    · intro n hn; dsimp [t, s']; simp [e1Seq_apply, hn]
  have hne : Complex.exp 2 ≠ (1 : ℂ) := fun h ↦ by
    have hr : Complex.exp ((2 : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by simpa using h
    rw [← Complex.ofReal_exp] at hr
    linarith [Complex.ofReal_injective hr, Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 2)]
  refine ⟨ht, ht', hs, hs', ?_, ?_, hne⟩
  · exact (TauCeti.circleLaurentCoeff_congr (by norm_num) hLHS_on 0).trans
      (circleLaurentCoeff_exp_neg_two_inv (by norm_num))
  · exact (TauCeti.circleLaurentCoeff_congr (by norm_num) hRHS_on 0).trans
      (circleLaurentCoeff_exp_two_sub_two_id (by norm_num))

private lemma gammaCoeff_shiftUnit (z : ℂ) (m : ℕ) :
    gammaCoeff m (shiftUnit z) = z ^ m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    cases m with
    | zero => simp
    | succ m =>
      rw [gammaCoeff_succ]
      have hsu (k : ℕ) (hk : 0 < k) : shiftUnit z ⟨k, hk⟩ = z ^ k / (k : ℂ) := rfl
      have hsum : (∑ j ∈ Finset.range (m + 1),
          ((j + 1 : ℂ)) * shiftUnit z ⟨j + 1, Nat.succ_pos j⟩ *
          gammaCoeff (m - j) (shiftUnit z)) = (m + 1 : ℂ) * z ^ (m + 1) := by
        have hterm (j : ℕ) (hj : j ∈ Finset.range (m + 1)) :
            ((j + 1 : ℂ)) * shiftUnit z ⟨j + 1, Nat.succ_pos j⟩ *
              gammaCoeff (m - j) (shiftUnit z) = z ^ (m + 1) := by
          have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rw [hsu (j + 1) (Nat.succ_pos j), ih (m - j) (by omega)]
          have hj1 : (j : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
          push_cast
          rw [mul_div_cancel₀ _ hj1, ← pow_add, show j + 1 + (m - j) = m + 1 by omega]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast; ring
      rw [hsum, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_add_one_ne_zero m), one_mul]

private lemma gammaCoeff_neg_shiftUnit (z : ℂ) (m : ℕ) :
    gammaCoeff m (-shiftUnit z) = if m = 0 then 1 else if m = 1 then -z else 0 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases m with _ | _ | m
    · simp
    · rw [gammaCoeff_succ, Finset.sum_range_one]
      simp [shiftUnit_apply]
    · rw [gammaCoeff_succ, ite_eq_right (Nat.succ_ne_zero _),
        ite_eq_right (by omega : m + 2 ≠ 1)]
      have hhd : ∀ j ∈ Finset.range m,
          ((j + 1 : ℂ)) * (-shiftUnit z) ⟨j + 1, Nat.succ_pos j⟩ *
            gammaCoeff (m + 1 - j) (-shiftUnit z) = 0 := fun j hj ↦ by
        have hjm : j < m := Finset.mem_range.mp hj
        rw [ih (m + 1 - j) (by omega), ite_eq_right (by omega), ite_eq_right (by omega), mul_zero]
      have hneg (k : ℕ) (hk : 0 < k) : (-shiftUnit z) ⟨k, hk⟩ = -(z ^ k / (k : ℂ)) := rfl
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_eq_zero hhd, zero_add,
        Nat.sub_self, show m + 1 - m = 1 by omega, gammaCoeff_zero, ih 1 (by omega),
        hneg (m + 1) (Nat.succ_pos m), hneg (m + 1 + 1) (Nat.succ_pos (m + 1))]
      simp only [one_ne_zero, ↓reduceIte, mul_one]
      have hm1 : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
      have hm2 : (m : ℂ) + 1 + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (m + 1)
      push_cast
      field_simp [hm1, hm2]
      ring

private lemma tauFn_zero_two_e1_shiftUnit {z : ℂ} (hz : ‖z‖ = 3 / 4) :
    tauFn 0 ((2 : ℂ) • e1Seq) (shiftUnit z) singlePos0 = Complex.exp (2 * z) - 2 * z := by
  have ht2 : HasAnalyticRadius ((2 : ℂ) • e1Seq) 2 :=
    hasAnalyticRadius_smul (hasAnalyticRadius_e1Seq one_lt_two) 2
  have hsu : HasAnalyticRadius (shiftUnit z) (11 / 10) :=
    hasAnalyticRadius_shiftUnit (by norm_num : (1 : ℝ) < 11 / 10) (by rw [hz]; norm_num)
  rw [tauFn_singlePos0 ht2 hsu 0]
  have hZ : zPartFn ((2 : ℂ) • e1Seq) (shiftUnit z) = Complex.exp (2 * z) := by
    rw [zPartFn_def, tsum_eq_single (1 : ℕ+)]
    · simp [e1Seq_apply, shiftUnit_apply]
    · intro n hn; simp [e1Seq_apply, hn]
  have hj_right (r : ℕ) :
      jCoeff (-((r + 1 : ℕ) : ℤ)) (-((2 : ℂ) • e1Seq)) (-shiftUnit z) =
        z ^ (r + 1) * Complex.exp (-2 * z) := by
    rw [jCoeff_neg_neg_neg, jCoeff_def, ← ((hasSum_exp_of_smul (-2 * z)).mul_left
      (z ^ (r + 1))).tsum_eq]
    refine tsum_congr fun s ↦ ?_
    rw [ite_eq_left (by omega : 0 ≤ ((r + 1 : ℕ) : ℤ) + (s : ℤ)),
      show (((r + 1 : ℕ) : ℤ) + (s : ℤ)).toNat = r + 1 + s by omega, gammaCoeff_shiftUnit,
      ← neg_smul, gammaCoeff_smul_e1Seq, pow_add, mul_pow]
    ring
  have hj_left (r : ℕ) :
      jCoeff ((r + 1 : ℕ) : ℤ) ((2 : ℂ) • e1Seq) (shiftUnit z) =
        (2 : ℂ) ^ (r + 1) / (Nat.factorial (r + 1) : ℂ) -
          z * ((2 : ℂ) ^ (r + 2) / (Nat.factorial (r + 2) : ℂ)) := by
    rw [jCoeff_def, tsum_eq_sum (s := Finset.range 2) fun s hs ↦ by
      rw [Finset.mem_range, not_lt] at hs
      rw [ite_eq_left (by omega : 0 ≤ ((r + 1 : ℕ) : ℤ) + (s : ℤ)), gammaCoeff_neg_shiftUnit,
        ite_eq_right (by omega), ite_eq_right (by omega), mul_zero]]
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    rw [ite_eq_left (by omega : 0 ≤ ((r + 1 : ℕ) : ℤ) + ((0 : ℕ) : ℤ)),
      ite_eq_left (by omega : 0 ≤ ((r + 1 : ℕ) : ℤ) + ((1 : ℕ) : ℤ)),
      show (((r + 1 : ℕ) : ℤ) + ((0 : ℕ) : ℤ)).toNat = r + 1 by omega,
      show (((r + 1 : ℕ) : ℤ) + ((1 : ℕ) : ℤ)).toNat = r + 2 by omega,
      gammaCoeff_neg_shiftUnit, gammaCoeff_neg_shiftUnit, gammaCoeff_smul_e1Seq,
      gammaCoeff_smul_e1Seq]
    simp only [↓reduceIte, one_ne_zero]
    ring
  let F : ℕ → ℂ := fun r ↦
    jCoeff ((r + 1 : ℕ) : ℤ) ((2 : ℂ) • e1Seq) (shiftUnit z) *
      jCoeff (-((r + 1 : ℕ) : ℤ)) (-((2 : ℂ) • e1Seq)) (-shiftUnit z)
  have hK_sum : Summable F := by
    have hsm : Summable fun r : ℕ ↦ ‖Complex.exp (-2 * z)‖ *
        ((2 : ℝ) ^ (r + 1) / (Nat.factorial (r + 1) : ℝ) +
          (2 : ℝ) ^ (r + 2) / (Nat.factorial (r + 2) : ℝ)) := by
      have hs1 : Summable (fun r : ℕ ↦ (2 : ℝ) ^ (r + 1) / (Nat.factorial (r + 1) : ℝ)) :=
        (summable_nat_add_iff 1).mpr (Real.summable_pow_div_factorial 2)
      have hs2 : Summable (fun r : ℕ ↦ (2 : ℝ) ^ (r + 2) / (Nat.factorial (r + 2) : ℝ)) :=
        (summable_nat_add_iff 2).mpr (Real.summable_pow_div_factorial 2)
      exact (hs1.add hs2).mul_left _
    refine .of_norm_bounded hsm fun r ↦ ?_
    dsimp only [F]
    rw [norm_mul, hj_left r, hj_right r, norm_mul, norm_pow, hz]
    have h1 : ‖(2 : ℂ) ^ (r + 1) / (Nat.factorial (r + 1) : ℂ) -
        z * ((2 : ℂ) ^ (r + 2) / (Nat.factorial (r + 2) : ℂ))‖ ≤
        (2 : ℝ) ^ (r + 1) / (Nat.factorial (r + 1) : ℝ) +
          (2 : ℝ) ^ (r + 2) / (Nat.factorial (r + 2) : ℝ) := by
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_div, norm_pow, show ‖(2 : ℂ)‖ = 2 by norm_num, Complex.norm_natCast]
      · rw [norm_mul, norm_div, norm_pow, show ‖(2 : ℂ)‖ = 2 by norm_num,
          Complex.norm_natCast, hz]
        exact mul_le_of_le_one_left (by positivity) (by norm_num)
    have h2 : (3 / 4 : ℝ) ^ (r + 1) * ‖Complex.exp (-2 * z)‖ ≤ ‖Complex.exp (-2 * z)‖ :=
      mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (by norm_num) (by norm_num))
    calc _ ≤ ((2 : ℝ) ^ (r + 1) / (Nat.factorial (r + 1) : ℝ) +
            (2 : ℝ) ^ (r + 2) / (Nat.factorial (r + 2) : ℝ)) * ‖Complex.exp (-2 * z)‖ :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = _ := mul_comm _ _
  have hK : kernelCoeff ((2 : ℂ) • e1Seq) (shiftUnit z)
      (fun w ↦ (HalfInt.posIndicator w : ℂ)) ⟨0⟩ ⟨0⟩ = 2 * z * Complex.exp (-2 * z) := by
    let G : HalfInt → ℂ := fun w ↦ (HalfInt.posIndicator w : ℂ) *
      jCoeff ((⟨0⟩ : HalfInt).addToInt w) ((2 : ℂ) • e1Seq) (shiftUnit z) *
      jCoeff (-((⟨0⟩ : HalfInt).addToInt w)) (-((2 : ℂ) • e1Seq)) (-shiftUnit z)
    have hG_nat (r : ℕ) : G ⟨(r : ℤ)⟩ = F r := by
      dsimp only [G, F]
      rw [halfInt_addToInt_apply, HalfInt.posIndicator_apply,
        ite_eq_left (Int.natCast_nonneg r), Complex.ofReal_one, one_mul]
      have hrr : (⟨0⟩ : HalfInt).toInt + (⟨(r : ℤ)⟩ : HalfInt).toInt + 1 = ((r + 1 : ℕ) : ℤ) := by
        dsimp; ring
      rw [hrr]
    have hG_neg (r : ℕ) : G ⟨-(r : ℤ) - 1⟩ = 0 := by
      dsimp only [G]
      rw [HalfInt.posIndicator_apply, ite_eq_right (by change ¬ (0 : ℤ) ≤ -(r : ℤ) - 1; omega),
        Complex.ofReal_zero, zero_mul, zero_mul]
    have hk_all : Summable G :=
      (HalfInt.summable_iff_nat G).mpr ⟨hK_sum.congr fun r ↦ (hG_nat r).symm,
        summable_zero.congr fun r ↦ (hG_neg r).symm⟩
    have htel : ∑' r : ℕ, F r = 2 * z * Complex.exp (-2 * z) := by
      let u : ℕ → ℂ := fun r ↦ ((2 * z) ^ (r + 1) / (Nat.factorial (r + 1) : ℂ)) *
        Complex.exp (-2 * z)
      have hu_lim : Tendsto u atTop (𝓝 0) := by
        have h1 : Summable (fun r : ℕ ↦ (2 * z) ^ r / (Nat.factorial r : ℂ)) :=
          (hasSum_exp_of_smul (2 * z)).summable
        have h2 : Tendsto (fun r : ℕ ↦ (2 * z) ^ (r + 1) / (Nat.factorial (r + 1) : ℂ))
            atTop (𝓝 0) :=
          ((summable_nat_add_iff 1).mpr h1).tendsto_atTop_zero
        simpa [u] using h2.mul_const (Complex.exp (-2 * z))
      have hpart (N : ℕ) : (∑ r ∈ Finset.range N, F r) = u 0 - u N := by
        have hdiff (r : ℕ) : F r = u r - u (r + 1) := by
          dsimp only [F]; rw [hj_left r, hj_right r]; dsimp only [u]
          rw [mul_pow, mul_pow]; ring
        rw [Finset.sum_congr rfl fun r _ ↦ hdiff r, Finset.sum_range_sub' u N]
      have hhas := hasSum_iff_tendsto_nat_of_summable_norm hK_sum.norm |>.mpr
        (by simpa only [sub_zero] using
          (tendsto_const_nhds.sub hu_lim).congr fun N ↦ (hpart N).symm)
      rw [hhas.tsum_eq]; simp [u]
    rw [kernelCoeff_def]; change ∑' w : HalfInt, G w = _
    have hk_sum_eq : Summable (fun c : ℕ ⊕ ℕ ↦ G (HalfInt.equivNatSumNat.symm c)) :=
      HalfInt.equivNatSumNat.symm.summable_iff.mpr hk_all
    have hs1 : (∑' r : ℕ, G (HalfInt.equivNatSumNat.symm (Sum.inl r))) = ∑' r : ℕ, F r :=
      tsum_congr fun r ↦ hG_nat r
    have hs2 : (∑' r : ℕ, G (HalfInt.equivNatSumNat.symm (Sum.inr r))) = 0 :=
      (tsum_congr fun r ↦ by
        rw [show HalfInt.equivNatSumNat.symm (Sum.inr r) = ⟨-(r : ℤ) - 1⟩ from
          HalfInt.ext (by change -((r : ℤ) + 1) = -(r : ℤ) - 1; omega)]
        exact hG_neg r).trans tsum_zero
    rw [← HalfInt.equivNatSumNat.symm.tsum_eq G,
      (hk_sum_eq.comp_injective Sum.inl_injective).tsum_sum
        (hk_sum_eq.comp_injective Sum.inr_injective),
      hs1, hs2, add_zero, htel]
  rw [hZ, hK, mul_sub, mul_one, mul_left_comm (Complex.exp (2 * z)), ← Complex.exp_add,
    show (2 * z + -2 * z : ℂ) = 0 by ring, Complex.exp_zero, mul_one]

/-- Counterexample for Theorem 1.3 (`thm:thm1`, `eq:hirota`,
`2D_Toda_mult._schur._main_1_.tex:170--171`): literal `eq:hirota` prints unshifted `τ` indices
(`τ_{m+1}, τ_l` on LHS and `τ_m, τ_{l+1}` on RHS). At `m = -1, l = 1, t = e1Seq, s = e1Seq,
t' = 0, s' = 0, σ = singlePos0, r = 3 / 4`, the literal RHS coefficient `[z^{-2}]` vanishes whereas
the literal LHS coefficient `[z^2]` equals `2 ≠ 0`. -/
theorem erratum_hirota_unshifted_indices :
    let t : ParamSeq := e1Seq
    let s : ParamSeq := e1Seq
    let t' : ParamSeq := 0
    let s' : ParamSeq := 0
    let σ : HalfInt → ℝ := singlePos0
    let badTauLHS : ℂ → ℂ := fun z ↦
      gammaFn z⁻¹ (-((2 : ℂ) • s')) *
        tauFn 0 (t + s) (t' + s' + shiftUnit z) σ *
        tauFn 1 (t - s) (t' - s' - shiftUnit z) σ
    let badTauRHS : ℂ → ℂ := fun z ↦
      gammaFn z⁻¹ ((2 : ℂ) • s) *
        tauFn (-1) (t + s - shiftUnit z) (t' + s') σ *
        tauFn 2 (t - s + shiftUnit z) (t' - s') σ
    HasAnalyticRadius t 2 ∧ HasAnalyticRadius s 2 ∧ IsSummableNegWeight σ ∧
      TauCeti.circleLaurentCoeff badTauLHS 0 (3 / 4) (1 - (-1)) = 2 ∧
      TauCeti.circleLaurentCoeff badTauRHS 0 (3 / 4) ((-1) - 1) = 0 ∧
      (2 : ℂ) ≠ 0 := by
  dsimp only
  let t : ParamSeq := e1Seq
  let s : ParamSeq := e1Seq
  let t' : ParamSeq := 0
  let s' : ParamSeq := 0
  let σ : HalfInt → ℝ := singlePos0
  let badTauLHS : ℂ → ℂ := fun z ↦
    gammaFn z⁻¹ (-((2 : ℂ) • s')) *
      tauFn 0 (t + s) (t' + s' + shiftUnit z) σ *
      tauFn 1 (t - s) (t' - s' - shiftUnit z) σ
  let badTauRHS : ℂ → ℂ := fun z ↦
    gammaFn z⁻¹ ((2 : ℂ) • s) *
      tauFn (-1) (t + s - shiftUnit z) (t' + s') σ *
      tauFn 2 (t - s + shiftUnit z) (t' - s') σ
  have ht : HasAnalyticRadius t 2 := hasAnalyticRadius_e1Seq one_lt_two
  have hs : HasAnalyticRadius s 2 := hasAnalyticRadius_e1Seq one_lt_two
  have h2e1 : HasAnalyticRadius (t + s) 2 := hasAnalyticRadius_add ht hs
  have hts_eq : t + s = (2 : ℂ) • e1Seq := by
    ext k; change t k + s k = 2 * e1Seq k; dsimp [t, s]; ring
  have hR11 : (1 : ℝ) < 11 / 10 := by norm_num
  have hLHS_on : Set.EqOn badTauLHS (fun z ↦ Complex.exp (2 * z) - 2 * z)
      (Metric.sphere (0 : ℂ) (3 / 4)) := by
    intro z hz
    rw [Metric.mem_sphere, dist_zero_right] at hz
    have hsu : HasAnalyticRadius (shiftUnit z) (11 / 10) :=
      hasAnalyticRadius_shiftUnit hR11 (by rw [hz]; norm_num)
    have hnsu : HasAnalyticRadius (-shiftUnit z) (11 / 10) := hasAnalyticRadius_neg hsu
    have htau1 : tauFn 1 0 (-shiftUnit z) singlePos0 = 1 := by
      rw [tauFn_singlePos0 (hasAnalyticRadius_zero one_lt_two) hnsu 1, zPartFn_zero_left, one_mul]
      have hK0 : kernelCoeff 0 (-shiftUnit z) (fun w ↦ (HalfInt.posIndicator w : ℂ))
          ⟨1⟩ ⟨1⟩ = 0 := by
        rw [kernelCoeff_def]
        refine (tsum_congr fun k ↦ ?_).trans tsum_zero
        rw [HalfInt.posIndicator_apply, halfInt_addToInt_apply]
        by_cases hk : 0 ≤ k.toInt
        · have hne : ¬ (⟨1⟩ : HalfInt).toInt + k.toInt + 1 ≤ 0 := by dsimp; omega
          rw [jCoeff_zero_left, ite_eq_right hne, mul_zero, zero_mul]
        · rw [ite_eq_right hk, Complex.ofReal_zero, zero_mul, zero_mul]
      rw [hK0, sub_zero]
    dsimp only [badTauLHS, σ, t', s']
    rw [smul_zero, neg_zero, gammaFn_zero, one_mul,
      show (0 : ParamSeq) + 0 + shiftUnit z = shiftUnit z by ext; simp,
      show (0 : ParamSeq) - 0 - shiftUnit z = -shiftUnit z by ext; simp,
      sub_self, hts_eq, htau1, mul_one]
    exact tauFn_zero_two_e1_shiftUnit hz
  have hRHS_on : Set.EqOn badTauRHS (fun _ ↦ 0) (Metric.sphere (0 : ℂ) (3 / 4)) := by
    intro z hz
    rw [Metric.mem_sphere, dist_zero_right] at hz
    have hsu : HasAnalyticRadius (shiftUnit z) (11 / 10) :=
      hasAnalyticRadius_shiftUnit hR11 (by rw [hz]; norm_num)
    have hu : HasAnalyticRadius (t + s - shiftUnit z) (11 / 10) :=
      hasAnalyticRadius_sub (hasAnalyticRadius_mono h2e1 hR11 (by norm_num)) hsu
    have htau_m1 : tauFn (-1) (t + s - shiftUnit z) 0 singlePos0 = 0 := by
      rw [tauFn_singlePos0 hu (hasAnalyticRadius_zero one_lt_two) (-1), zPartFn_zero_right, one_mul]
      have hK1 : kernelCoeff (t + s - shiftUnit z) 0 (fun w ↦ (HalfInt.posIndicator w : ℂ))
          ⟨-1⟩ ⟨-1⟩ = 1 := by
        rw [kernelCoeff_def, tsum_eq_single (⟨0⟩ : HalfInt)]
        · rw [HalfInt.posIndicator_apply, ite_eq_left (le_refl (0 : ℤ)), Complex.ofReal_one,
            one_mul, halfInt_addToInt_apply]
          have h0 : (⟨-1⟩ : HalfInt).toInt + (⟨0⟩ : HalfInt).toInt + 1 = 0 := by rfl
          rw [h0, neg_zero, jCoeff_zero_right, neg_zero, jCoeff_zero_right]
          simp
        · intro k hk
          have hk0 : k.toInt ≠ 0 := fun h ↦ hk (HalfInt.ext h)
          rw [HalfInt.posIndicator_apply, halfInt_addToInt_apply]
          by_cases hk_pos : 0 ≤ k.toInt
          · have hlt : ¬ (0 : ℤ) ≤ -((⟨-1⟩ : HalfInt).toInt + k.toInt + 1) := by dsimp; omega
            rw [neg_zero, jCoeff_zero_right, jCoeff_zero_right, ite_eq_right hlt, mul_zero]
          · rw [ite_eq_right hk_pos, Complex.ofReal_zero, zero_mul, zero_mul]
      rw [hK1, sub_self]
    dsimp only [badTauRHS, σ]
    rw [show t' = 0 from rfl, show s' = 0 from rfl, add_zero, htau_m1, mul_zero, zero_mul]
  have hcoeffL : TauCeti.circleLaurentCoeff (fun z : ℂ ↦ Complex.exp (2 * z) - 2 * z)
      0 (3 / 4) 2 = 2 := by
    let a : ℤ → ℂ := fun k ↦ if 0 ≤ k then (2 : ℂ) ^ k.toNat / (Nat.factorial k.toNat : ℂ) -
      (if k = 1 then 2 else 0) else 0
    have hnorm : Summable (fun k : ℤ ↦ ‖a k‖ * (3 / 4 : ℝ) ^ k) := by
      refine summable_int_iff_summable_nat_and_neg.mpr ⟨?_, ?_⟩
      · have hexp : Summable (fun n : ℕ ↦ (2 * (3 / 4 : ℝ)) ^ n / (Nat.factorial n : ℝ)) :=
          Real.summable_pow_div_factorial (2 * (3 / 4))
        have hfin : Summable (fun n : ℕ ↦ (if (n : ℤ) = 1 then (2 : ℝ) else 0) * (3 / 4 : ℝ) ^ n) :=
          summable_of_ne_finset_zero (s := {1}) fun n hn ↦ by
            rw [Finset.mem_singleton] at hn
            rw [ite_eq_right (by omega), zero_mul]
        refine (hexp.add hfin).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
        dsimp only [a]
        rw [ite_eq_left (Int.natCast_nonneg n), Int.toNat_natCast, zpow_natCast]
        have h1 : ‖(2 : ℂ) ^ n / (Nat.factorial n : ℂ) -
            (if (n : ℤ) = 1 then (2 : ℂ) else 0)‖ ≤
            (2 : ℝ) ^ n / (Nat.factorial n : ℝ) + if (n : ℤ) = 1 then 2 else 0 := by
          refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_div, norm_pow, show ‖(2 : ℂ)‖ = 2 by norm_num, Complex.norm_natCast]
          · split_ifs <;> norm_num
        refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq ?_
        rw [add_mul, mul_pow, div_mul_eq_mul_div, mul_comm (2 ^ n) ((3 / 4 : ℝ) ^ n)]
      · refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
        rw [Finset.mem_singleton] at hn
        dsimp [a]; rw [ite_eq_right (by omega : ¬ (0 : ℤ) ≤ -(n : ℤ)), norm_zero, zero_mul]
    have hs_sphere : ∀ z ∈ Metric.sphere (0 : ℂ) (3 / 4),
        HasSum (fun k : ℤ ↦ (z - 0) ^ k • a k) (Complex.exp (2 * z) - 2 * z) := by
      intro z _
      let g : ℤ → ℂ := fun k ↦ (z - 0) ^ k • a k
      have hexp : HasSum (fun n : ℕ ↦ (2 * z) ^ n / (Nat.factorial n : ℂ)) (Complex.exp (2 * z)) :=
        hasSum_exp_of_smul (2 * z)
      have hlin : HasSum (fun n : ℕ ↦ if n = 1 then (2 * z : ℂ) else 0) (2 * z) := by
        simpa using hasSum_ite_eq (1 : ℕ) (2 * z : ℂ)
      have hcomb := hexp.sub hlin
      have hsub : HasSum (fun n : ℕ ↦ g (n : ℤ)) (Complex.exp (2 * z) - 2 * z) := by
        refine hcomb.congr_fun fun n ↦ ?_
        dsimp only [g, a]
        rw [ite_eq_left (Int.natCast_nonneg n), Int.toNat_natCast, sub_zero, smul_eq_mul,
          zpow_natCast, mul_pow]
        by_cases hn : n = 1
        · subst hn; simp
        · rw [ite_eq_right (by exact_mod_cast hn), ite_eq_right hn]; ring
      have h0 : ∀ k ∉ Set.range (Nat.cast : ℕ → ℤ), g k = 0 := fun k hk ↦ by
        have hk_neg : k < 0 := by
          by_contra hge
          exact hk ⟨k.toNat, by omega⟩
        dsimp only [g, a]; rw [ite_eq_right (by omega), smul_zero]
      exact (Nat.cast_injective.hasSum_iff h0).mp hsub
    have ha2 : a 2 = 2 := by
      dsimp only [a]; rw [ite_eq_left (by omega), ite_eq_right (by omega)]; norm_num [Nat.factorial]
    exact (TauCeti.circleLaurentCoeff_eq_of_hasSum_sphere (by norm_num) hs_sphere hnorm 2).trans ha2
  refine ⟨ht, hs, isSummableNegWeight_singlePos0, ?_, ?_, by norm_num⟩
  · exact (TauCeti.circleLaurentCoeff_congr (by norm_num) hLHS_on (1 - (-1))).trans
      (by simpa using hcoeffL)
  · exact (TauCeti.circleLaurentCoeff_congr (by norm_num) hRHS_on ((-1) - 1)).trans
      (TauCeti.circleLaurentCoeff_zero 0 (3 / 4) _)

end Papers.arxiv_2403_18141
