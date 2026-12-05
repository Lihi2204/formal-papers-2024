module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Joux, Karol Węgrzycki, "Improving
   Lagarias-Odlyzko Algorithm For Average-Case Subset Sum: Modular Arithmetic Approach",
   arXiv:2408.16108, https://arxiv.org/abs/2408.16108. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2408_16108/README.md.
-/

public import CslibFrontier.Algorithms.LatticeReduction.LLL
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Papers.arxiv_2408_16108.CenteredMod
public import Papers.arxiv_2408_16108.GeneratingFamily
public import Papers.arxiv_2408_16108.HermiteBlock
public import Papers.arxiv_2408_16108.LatticeDuality
public import Papers.arxiv_2408_16108.ModularAnalysis
public import Papers.arxiv_2408_16108.SlideReduction
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Block Lattice Reduction: Claim 5.3, Lemma 5.1, Theorem 1.3, and Non-Vacuity Witnesses

This module completes Section 5 (`sec:block`) and Theorem 1.3 (`thm:block`) of Joux and Węgrzycki
(`arXiv:2408.16108`), together with concrete non-degenerate intended-domain witnesses verifying
joint non-vacuity of the main definitions and hypotheses.

## Main definitions

* `Papers.arxiv_2408_16108.extractMultipliersBlock`: deterministic multiplier extraction via
  a single call to `blockReduceBasis`.
* `Papers.arxiv_2408_16108.createBlockModularTester`: deterministic tester creation method
  for Theorem 1.3 (`thm:block`).

## Main results

* `Papers.arxiv_2408_16108.claim_block_gso_ratio_mul` and
  `Papers.arxiv_2408_16108.claim_block_gso_ratio`: Claim 5.3 (`ineq:inside2`,
  `main.tex:1261-1267`).
* `Papers.arxiv_2408_16108.lem_main_bound_BKZ_det` and
  `Papers.arxiv_2408_16108.lem_main_bound_BKZ`: Lemma 5.1 (`lem:main-bound-BKZ`,
  `main.tex:1219-1230`).
* `Papers.arxiv_2408_16108.thm_block`: Theorem 1.3 (`thm:block`, `main.tex:415-431`).
* `Papers.arxiv_2408_16108.witness_isGoodMultipliers_n2` and
  `Papers.arxiv_2408_16108.witness_isGoodModLattice_n2`: concrete non-degenerate witnesses.
-/

public section

namespace Papers.arxiv_2408_16108

open Cslib.Algorithms.LatticeReduction InnerProductSpace Matrix

/-! ### Claim 5.3 (`ineq:inside2`, `main.tex:1261-1267`) -/

private theorem block_step_chain {n w : ℕ} (hw : 2 ≤ w)
    {b : Fin n → EuclideanSpace ℝ (Fin n)} (hb : LinearIndependent ℝ b)
    (hbm : IsBlockMordellReduced w b) {Υ : ℝ}
    (hΥ_ge : hermiteConst w ^ ((1 : ℝ) / ((w : ℝ) - 1)) ≤ Υ) :
    ∀ (m q : ℕ) (hqm : (q + m) * w < n),
      ‖gramSchmidt ℝ b ⟨q * w, by
        have : q * w ≤ (q + m) * w := Nat.mul_le_mul_right w (Nat.le_add_right q m)
        omega⟩‖ ≤
        Υ ^ (m * w) * ‖gramSchmidt ℝ b ⟨(q + m) * w, hqm⟩‖ := by
  have hw_pos : 0 < w := by omega
  have hw1_pos : (0 : ℝ) < (w : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
    linarith
  have hγ_ge1 : 1 ≤ hermiteConst w := one_le_hermiteConst hw_pos
  have hΥ_ge1 : 1 ≤ Υ := (Real.one_le_rpow hγ_ge1 (by positivity)).trans hΥ_ge
  have hstep1 : ∀ (q : ℕ) (hq : (q + 1) * w < n),
      ‖gramSchmidt ℝ b ⟨q * w, by
        have : q * w ≤ (q + 1) * w := Nat.mul_le_mul_right w (Nat.le_succ q)
        omega⟩‖ ≤
        Υ ^ w * ‖gramSchmidt ℝ b ⟨(q + 1) * w, hq⟩‖ := by
    intro q hq
    have hjw : q * w + w < n := by
      have : (q + 1) * w = q * w + w := by ring
      omega
    have hpd := claim_primal_dual_ineq hw hb hbm ⟨q, mul_comm q w⟩ hjw
    have hpow : hermiteConst w ^ ((w : ℝ) / ((w : ℝ) - 1)) ≤ Υ ^ w := by
      have h1 := pow_le_pow_left₀ (by positivity) hΥ_ge w
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith : (0 : ℝ) ≤ hermiteConst w),
        one_div_mul_eq_div] at h1
      exact h1
    have hpos := norm_pos_iff.mpr (gramSchmidt_ne_zero (⟨q * w + w, hjw⟩ : Fin n) hb)
    have hle := (div_le_iff₀ hpos).mp (hpd.trans hpow)
    have heq : (⟨q * w + w, hjw⟩ : Fin n) = ⟨(q + 1) * w, hq⟩ := by
      ext; dsimp; ring
    rwa [heq] at hle
  intro m
  induction m with
  | zero =>
    intro q hqm
    simp
  | succ m ih =>
    intro q hqm
    have hq_next : (q + m) * w < n := by
      have : (q + m) * w ≤ (q + (m + 1)) * w := Nat.mul_le_mul_right w (by omega)
      omega
    have h1 := ih q hq_next
    have h2 := hstep1 (q + m) (by
      have : (q + m + 1) * w = (q + (m + 1)) * w := by ring
      omega)
    have heq1 : (⟨(q + m + 1) * w, by
        have : (q + m + 1) * w = (q + (m + 1)) * w := by ring
        omega⟩ : Fin n) = ⟨(q + (m + 1)) * w, hqm⟩ := by
      ext; dsimp; ring
    rw [heq1] at h2
    calc
      ‖gramSchmidt ℝ b ⟨q * w, _⟩‖ ≤ Υ ^ (m * w) * ‖gramSchmidt ℝ b ⟨(q + m) * w, hq_next⟩‖ := h1
      _ ≤ Υ ^ (m * w) * (Υ ^ w * ‖gramSchmidt ℝ b ⟨(q + (m + 1)) * w, hqm⟩‖) := by gcongr
      _ = Υ ^ ((m + 1) * w) * ‖gramSchmidt ℝ b ⟨(q + (m + 1)) * w, hqm⟩‖ := by
          rw [← mul_assoc, ← pow_add, show m * w + w = (m + 1) * w by ring]

/-- Claim 5.3 (multiplicative form, `ineq:inside2`, `main.tex:1261-1267`): in a linearly
independent basis `b` that is both block-Mordell-reduced (`w ≥ 2`) and `(δ, μ)`-LLL reduced
(`μ² < δ ≤ 1`, `γ_LLL = impliedGamma δ μ`), for any `Υ ≥ γ_w^{1/(w-1)}` and all `j ≤ i`,
`‖b*ⱼ‖ ≤ γ_LLL^{2w} · Υ^{i - j} · ‖b*ᵢ‖`. -/
theorem claim_block_gso_ratio_mul {n w : ℕ} (hw : 2 ≤ w)
    {b : Fin n → EuclideanSpace ℝ (Fin n)} (hb : LinearIndependent ℝ b)
    (hbm : IsBlockMordellReduced w b) {δ μ : ℝ} (hred : IsLLLReduced δ μ b)
    (hδμ : μ ^ 2 < δ) (hδ : δ ≤ 1) {Υ : ℝ}
    (hΥ_ge : hermiteConst w ^ ((1 : ℝ) / ((w : ℝ) - 1)) ≤ Υ)
    {j i : Fin n} (hji : j ≤ i) :
    ‖gramSchmidt ℝ b j‖ ≤
      impliedGamma δ μ ^ (2 * w) * Υ ^ ((i : ℕ) - (j : ℕ)) * ‖gramSchmidt ℝ b i‖ := by
  have hw_pos : 0 < w := by omega
  have hγ_ge1 : 1 ≤ impliedGamma δ μ := one_le_impliedGamma hδμ hδ
  have hΥ_ge1 : 1 ≤ Υ := (Real.one_le_rpow (one_le_hermiteConst hw_pos) (by
    have : (2 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
    have : (0 : ℝ) < (w : ℝ) - 1 := by linarith
    positivity)).trans hΥ_ge
  have hlll : ∀ {a c : Fin n}, a ≤ c →
      ‖gramSchmidt ℝ b a‖ ≤ impliedGamma δ μ ^ ((c : ℕ) - (a : ℕ)) * ‖gramSchmidt ℝ b c‖ :=
    fun hac ↦ gso_chain_of_step (by linarith) (fun _ _ hij ↦ hred.gso_step hδμ hij) hac
  let qj : ℕ := (j : ℕ) / w
  let qi : ℕ := (i : ℕ) / w
  have hq_le : qj ≤ qi := Nat.div_le_div_right hji
  by_cases hsame : qj = qi
  · -- Same block: `i - j < w ≤ 2 * w`.
    have hdiff_lt : (i : ℕ) - (j : ℕ) ≤ 2 * w := by
      have h1 : w * qj + (j : ℕ) % w = (j : ℕ) := Nat.div_add_mod (j : ℕ) w
      have h2 : w * qi + (i : ℕ) % w = (i : ℕ) := Nat.div_add_mod (i : ℕ) w
      have h3 := Nat.mod_lt (i : ℕ) hw_pos
      have h4 : w * qj = w * qi := by rw [hsame]
      omega
    have h1 := hlll hji
    have hpow1 : impliedGamma δ μ ^ ((i : ℕ) - (j : ℕ)) ≤ impliedGamma δ μ ^ (2 * w) :=
      pow_le_pow_right₀ hγ_ge1 hdiff_lt
    have hpow2 : (1 : ℝ) ≤ Υ ^ ((i : ℕ) - (j : ℕ)) := one_le_pow₀ hΥ_ge1
    calc
      ‖gramSchmidt ℝ b j‖ ≤ impliedGamma δ μ ^ ((i : ℕ) - (j : ℕ)) * ‖gramSchmidt ℝ b i‖ := h1
      _ ≤ impliedGamma δ μ ^ (2 * w) * ‖gramSchmidt ℝ b i‖ := by gcongr
      _ = impliedGamma δ μ ^ (2 * w) * 1 * ‖gramSchmidt ℝ b i‖ := by ring
      _ ≤ impliedGamma δ μ ^ (2 * w) * Υ ^ ((i : ℕ) - (j : ℕ)) * ‖gramSchmidt ℝ b i‖ := by gcongr
  · -- Different blocks (`qj + 1 ≤ qi`): split at `t₁ = (qj + 1) * w` and `t₂ = qi * w`.
    have hq_lt : qj + 1 ≤ qi := by omega
    have ht2_le : qi * w ≤ (i : ℕ) := Nat.div_mul_le_self (i : ℕ) w
    have ht1_le : (qj + 1) * w ≤ qi * w := Nat.mul_le_mul_right w hq_lt
    let t₁ : Fin n := ⟨(qj + 1) * w, by omega⟩
    let t₂ : Fin n := ⟨qi * w, by omega⟩
    have hjt1 : j ≤ t₁ := by
      refine Fin.mk_le_mk.mpr ?_
      have hdm : w * qj + (j : ℕ) % w = (j : ℕ) := Nat.div_add_mod (j : ℕ) w
      have hmod := Nat.mod_lt (j : ℕ) hw_pos
      have : (qj + 1) * w = w * qj + w := by ring
      omega
    have ht2i : t₂ ≤ i := Fin.mk_le_mk.mpr ht2_le
    have hstep_left : ‖gramSchmidt ℝ b j‖ ≤ impliedGamma δ μ ^ w * ‖gramSchmidt ℝ b t₁‖ := by
      have h1 := hlll hjt1
      have hdiff : (t₁ : ℕ) - (j : ℕ) ≤ w := by
        have hdm : w * qj + (j : ℕ) % w = (j : ℕ) := Nat.div_add_mod (j : ℕ) w
        have ht1_val : (t₁ : ℕ) = (qj + 1) * w := rfl
        have : (qj + 1) * w = w * qj + w := by ring
        omega
      calc
        ‖gramSchmidt ℝ b j‖ ≤ impliedGamma δ μ ^ ((t₁ : ℕ) - (j : ℕ)) * ‖gramSchmidt ℝ b t₁‖ := h1
        _ ≤ impliedGamma δ μ ^ w * ‖gramSchmidt ℝ b t₁‖ := by gcongr
    have hstep_mid : ‖gramSchmidt ℝ b t₁‖ ≤ Υ ^ ((t₂ : ℕ) - (t₁ : ℕ)) * ‖gramSchmidt ℝ b t₂‖ := by
      let m : ℕ := qi - (qj + 1)
      have hqm : (qj + 1 + m) * w < n := by
        have : qj + 1 + m = qi := by omega
        rw [this]; omega
      have hchain := block_step_chain hw hb hbm hΥ_ge m (qj + 1) hqm
      have hm_eq : m * w = (t₂ : ℕ) - (t₁ : ℕ) := by
        dsimp [t₁, t₂, m]
        rw [Nat.sub_mul]
      have ht2_eq : (⟨(qj + 1 + m) * w, hqm⟩ : Fin n) = t₂ := by
        ext; dsimp [t₂, m]; rw [Nat.add_sub_of_le hq_lt]
      rw [hm_eq, ht2_eq] at hchain
      exact hchain
    have hstep_right : ‖gramSchmidt ℝ b t₂‖ ≤ impliedGamma δ μ ^ w * ‖gramSchmidt ℝ b i‖ := by
      have h1 := hlll ht2i
      have hdiff : (i : ℕ) - (t₂ : ℕ) ≤ w := by
        have hdm : w * qi + (i : ℕ) % w = (i : ℕ) := Nat.div_add_mod (i : ℕ) w
        have hmod := Nat.mod_lt (i : ℕ) hw_pos
        have ht2_val : (t₂ : ℕ) = qi * w := rfl
        have : qi * w = w * qi := mul_comm _ _
        omega
      calc
        ‖gramSchmidt ℝ b t₂‖ ≤ impliedGamma δ μ ^ ((i : ℕ) - (t₂ : ℕ)) * ‖gramSchmidt ℝ b i‖ := h1
        _ ≤ impliedGamma δ μ ^ w * ‖gramSchmidt ℝ b i‖ := by gcongr
    have hmid_le : (t₂ : ℕ) - (t₁ : ℕ) ≤ (i : ℕ) - (j : ℕ) := by
      have : (j : ℕ) ≤ (t₁ : ℕ) := hjt1
      have : (t₂ : ℕ) ≤ (i : ℕ) := ht2i
      omega
    calc
      ‖gramSchmidt ℝ b j‖ ≤ impliedGamma δ μ ^ w * ‖gramSchmidt ℝ b t₁‖ := hstep_left
      _ ≤ impliedGamma δ μ ^ w * (Υ ^ ((t₂ : ℕ) - (t₁ : ℕ)) * ‖gramSchmidt ℝ b t₂‖) := by gcongr
      _ ≤ impliedGamma δ μ ^ w * (Υ ^ ((t₂ : ℕ) - (t₁ : ℕ)) *
            (impliedGamma δ μ ^ w * ‖gramSchmidt ℝ b i‖)) := by gcongr
      _ = (impliedGamma δ μ ^ w * impliedGamma δ μ ^ w) *
            Υ ^ ((t₂ : ℕ) - (t₁ : ℕ)) * ‖gramSchmidt ℝ b i‖ := by ring
      _ = impliedGamma δ μ ^ (2 * w) * Υ ^ ((t₂ : ℕ) - (t₁ : ℕ)) * ‖gramSchmidt ℝ b i‖ := by
          rw [← pow_add, show w + w = 2 * w by ring]
      _ ≤ impliedGamma δ μ ^ (2 * w) * Υ ^ ((i : ℕ) - (j : ℕ)) * ‖gramSchmidt ℝ b i‖ := by
          gcongr

/-- Claim 5.3 (exact paper form, `ineq:inside2`, `main.tex:1261-1267`): for all `j < i`,
`‖b*ᵢ‖ ≥ γ_LLL^{-2w} · Υ^{j - i} · ‖b*ⱼ‖`. -/
theorem claim_block_gso_ratio {n w : ℕ} (hw : 2 ≤ w)
    {b : Fin n → EuclideanSpace ℝ (Fin n)} (hb : LinearIndependent ℝ b)
    (hbm : IsBlockMordellReduced w b) {δ μ : ℝ} (hred : IsLLLReduced δ μ b)
    (hδμ : μ ^ 2 < δ) (hδ : δ ≤ 1) {Υ : ℝ}
    (hΥ_ge : hermiteConst w ^ ((1 : ℝ) / ((w : ℝ) - 1)) ≤ Υ)
    {j i : Fin n} (hji : j < i) :
    impliedGamma δ μ ^ (-(2 * (w : ℝ))) * Υ ^ (((j : ℕ) : ℝ) - ((i : ℕ) : ℝ)) *
        ‖gramSchmidt ℝ b j‖ ≤ ‖gramSchmidt ℝ b i‖ := by
  have hw_pos : 0 < w := by omega
  have hγ_pos : 0 < impliedGamma δ μ := lt_of_lt_of_le zero_lt_one (one_le_impliedGamma hδμ hδ)
  have hΥ_pos : 0 < Υ :=
    lt_of_lt_of_le zero_lt_one ((Real.one_le_rpow (one_le_hermiteConst hw_pos) (by
    have : (2 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
    have : (0 : ℝ) < (w : ℝ) - 1 := by linarith
    positivity)).trans hΥ_ge)
  have hmul := claim_block_gso_ratio_mul hw hb hbm hred hδμ hδ hΥ_ge hji.le
  have hsub : ((j : ℕ) : ℝ) - ((i : ℕ) : ℝ) = -(((i : ℕ) - (j : ℕ) : ℕ) : ℝ) := by
    rw [Nat.cast_sub hji.le]; ring
  rw [hsub, Real.rpow_neg hγ_pos.le, Real.rpow_neg hΥ_pos.le, Real.rpow_natCast,
    show (2 * (w : ℝ)) = ((2 * w : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  have hpos_prod : 0 < impliedGamma δ μ ^ (2 * w) * Υ ^ ((i : ℕ) - (j : ℕ)) := by positivity
  calc
    (impliedGamma δ μ ^ (2 * w))⁻¹ * (Υ ^ ((i : ℕ) - (j : ℕ)))⁻¹ * ‖gramSchmidt ℝ b j‖
      = (impliedGamma δ μ ^ (2 * w) * Υ ^ ((i : ℕ) - (j : ℕ)))⁻¹ * ‖gramSchmidt ℝ b j‖ := by
          rw [mul_inv]
    _ ≤ ‖gramSchmidt ℝ b i‖ := (inv_mul_le_iff₀ hpos_prod).mpr hmul

/-! ### Lemma 5.1 (`lem:main-bound-BKZ`, `main.tex:1219-1230`) -/

/-- Deterministic core of Lemma 5.1 (`lem:main-bound-BKZ`, `main.tex:1324-1377`): if `b` satisfies
the block-Mordell GSO ratio `‖b*ⱼ‖ ≤ C₀ · Υ^{i - j} · ‖b*ᵢ‖` (`1 ≤ C₀`, `1 ≤ Υ`) and Claim 4.4's
endpoint event `‖b*_{n-1}‖ ≤ Vol(b)^{1/n} ≤ ‖b*₀‖`, then every GSO vector satisfies
`‖b*ₖ‖ ≤ C₀² · Υ^{(n-1)/2} · Vol(b)^{1/n}` (with `C₀² = γ_LLL^{4w} = C_Υ`). -/
theorem lem_main_bound_BKZ_det {n : ℕ} (hn : 0 < n) {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {C₀ Υ : ℝ} (hC₀ : 1 ≤ C₀) (hΥ : 1 ≤ Υ) {b : Fin n → E}
    (hpos : ∀ i : Fin n, 0 < ‖gramSchmidt ℝ b i‖)
    (hchain : ∀ {j i : Fin n}, j ≤ i →
      ‖gramSchmidt ℝ b j‖ ≤ C₀ * Υ ^ ((i : ℕ) - (j : ℕ)) * ‖gramSchmidt ℝ b i‖)
    (hlow : basisVol b ^ ((1 : ℝ) / n) ≤ ‖gramSchmidt ℝ b ⟨0, hn⟩‖)
    (hhigh : ‖gramSchmidt ℝ b ⟨n - 1, Nat.sub_lt hn one_pos⟩‖ ≤ basisVol b ^ ((1 : ℝ) / n))
    (k : Fin n) :
    ‖gramSchmidt ℝ b k‖ ≤ C₀ ^ 2 * Υ ^ (((n : ℝ) - 1) / 2) * basisVol b ^ ((1 : ℝ) / n) := by
  have hC₀_pos : 0 < C₀ := by linarith
  have hΥ_pos : 0 < Υ := by linarith
  have hV_pos : 0 < basisVol b := basisVol_pos_of_pos hpos
  by_cases hhalf : n - 1 ≤ 2 * (k : ℕ)
  · -- Case 1: `k ≥ (n - 1) / 2`.
    have hkle : k ≤ ⟨n - 1, Nat.sub_lt hn one_pos⟩ := Fin.mk_le_mk.mpr (by omega)
    have h1 := hchain hkle
    have hexp : ((n - 1 - (k : ℕ) : ℕ) : ℝ) ≤ ((n : ℝ) - 1) / 2 := by
      have hk1 : (k : ℕ) ≤ n - 1 := by omega
      have hcast : ((n - 1 - (k : ℕ) : ℕ) : ℝ) = (n : ℝ) - 1 - (k : ℝ) := by
        rw [Nat.cast_sub hk1, Nat.cast_sub hn]; simp
      have hhalf' : (n : ℝ) - 1 ≤ 2 * (k : ℝ) := by
        rw [← Nat.cast_one, ← Nat.cast_sub hn]; exact_mod_cast hhalf
      linarith
    have hC_le : C₀ ≤ C₀ ^ 2 := by nlinarith
    calc
      ‖gramSchmidt ℝ b k‖
        ≤ C₀ * Υ ^ (n - 1 - (k : ℕ)) * ‖gramSchmidt ℝ b ⟨n - 1, Nat.sub_lt hn one_pos⟩‖ := h1
      _ ≤ C₀ ^ 2 * Υ ^ (n - 1 - (k : ℕ)) * basisVol b ^ ((1 : ℝ) / n) := by gcongr
      _ = C₀ ^ 2 * Υ ^ ((n - 1 - (k : ℕ) : ℕ) : ℝ) * basisVol b ^ ((1 : ℝ) / n) := by
          rw [Real.rpow_natCast]
      _ ≤ C₀ ^ 2 * Υ ^ (((n : ℝ) - 1) / 2) * basisVol b ^ ((1 : ℝ) / n) := by gcongr
  · -- Case 2: `2 * k < n - 1`, `m = n - k`.
    push Not at hhalf
    let m : ℕ := n - (k : ℕ)
    have hm_pos : 0 < m := by omega
    have hprod1 :
        C₀ ^ (-((k : ℕ) : ℝ)) * Υ ^ (-(((k : ℕ) * ((k : ℕ) - 1) : ℕ) : ℝ) / 2) *
            (basisVol b ^ ((1 : ℝ) / n)) ^ (k : ℕ) ≤
          ∏ i ∈ Finset.Iio k, ‖gramSchmidt ℝ b i‖ := by
      have hterm : ∀ i ∈ Finset.Iio k,
          C₀⁻¹ * Υ ^ (-((i : ℕ) : ℝ)) * basisVol b ^ ((1 : ℝ) / n) ≤ ‖gramSchmidt ℝ b i‖ := by
        intro i _
        have h0i : (⟨0, hn⟩ : Fin n) ≤ i := Fin.mk_le_mk.mpr (Nat.zero_le _)
        have hci := hchain h0i
        simp only [Nat.sub_zero] at hci
        rw [Real.rpow_neg hΥ_pos.le, Real.rpow_natCast, ← mul_inv,
          inv_mul_le_iff₀ (mul_pos hC₀_pos (pow_pos hΥ_pos _))]
        exact hlow.trans hci
      have hsum_idx : ∑ i ∈ Finset.Iio k, (i : ℕ) = (k : ℕ) * ((k : ℕ) - 1) / 2 := by
        have hbij : ∑ i ∈ Finset.Iio k, (i : ℕ) = ∑ j ∈ Finset.range (k : ℕ), j := by
          refine Finset.sum_bij (fun i _ ↦ (i : ℕ)) ?_ ?_ ?_ ?_
          · intro i hi; exact Finset.mem_range.mpr (Fin.lt_def.mp (Finset.mem_Iio.mp hi))
          · intro a _ b _ hab; exact Fin.ext hab
          · intro j hj
            exact ⟨⟨j, (Finset.mem_range.mp hj).trans k.isLt⟩,
              Finset.mem_Iio.mpr (Finset.mem_range.mp hj), rfl⟩
          · intro _ _; rfl
        rw [hbij, Finset.sum_range_id]
      have hprod_le :
          ∏ i ∈ Finset.Iio k, (C₀⁻¹ * Υ ^ (-((i : ℕ) : ℝ)) * basisVol b ^ ((1 : ℝ) / n)) ≤
            ∏ i ∈ Finset.Iio k, ‖gramSchmidt ℝ b i‖ := by
        gcongr with i hi
        exact hterm i hi
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
        Fin.card_Iio, ← Real.rpow_sum_of_pos hΥ_pos] at hprod_le
      have hexp_eq :
          (∑ i ∈ Finset.Iio k, -((i : ℕ) : ℝ)) = -(((k : ℕ) * ((k : ℕ) - 1) : ℕ) : ℝ) / 2 := by
        rw [Finset.sum_neg_distrib, ← Nat.cast_sum, hsum_idx]
        obtain ⟨q, hq⟩ := (Nat.even_mul_pred_self (k : ℕ)).two_dvd
        rw [hq, Nat.mul_div_cancel_left q two_pos]
        push_cast; ring
      have hC_pow : (C₀⁻¹) ^ (k : ℕ) = C₀ ^ (-((k : ℕ) : ℝ)) := by
        rw [Real.rpow_neg hC₀_pos.le, Real.rpow_natCast, inv_pow]
      rwa [hexp_eq, hC_pow] at hprod_le
    have hprod2 :
        C₀ ^ (-((m : ℝ))) * Υ ^ (-(((m - 1) * m : ℕ) : ℝ) / 2) * ‖gramSchmidt ℝ b k‖ ^ m ≤
          ∏ i ∈ Finset.Ici k, ‖gramSchmidt ℝ b i‖ := by
      have hterm : ∀ i ∈ Finset.Ici k,
          C₀⁻¹ * Υ ^ (-(((i : ℕ) - (k : ℕ) : ℕ) : ℝ)) * ‖gramSchmidt ℝ b k‖ ≤
            ‖gramSchmidt ℝ b i‖ := by
        intro i hi
        have hki : k ≤ i := Finset.mem_Ici.mp hi
        have hci := hchain hki
        rw [Real.rpow_neg hΥ_pos.le, Real.rpow_natCast, ← mul_inv,
          inv_mul_le_iff₀ (mul_pos hC₀_pos (pow_pos hΥ_pos _))]
        exact hci
      have hcard_ici : (Finset.Ici k).card = m := by rw [Fin.card_Ici]
      have hsum_idx : ∑ i ∈ Finset.Ici k, ((i : ℕ) - (k : ℕ)) = m * (m - 1) / 2 := by
        have hbij : ∑ i ∈ Finset.Ici k, ((i : ℕ) - (k : ℕ)) = ∑ j ∈ Finset.range m, j := by
          refine Finset.sum_bij (fun i _ ↦ (i : ℕ) - (k : ℕ)) ?_ ?_ ?_ ?_
          · intro i hi; have := Finset.mem_Ici.mp hi; rw [Finset.mem_range]; omega
          · intro a ha b hb hab
            have := Finset.mem_Ici.mp ha; have := Finset.mem_Ici.mp hb; exact Fin.ext (by omega)
          · intro j hj
            rw [Finset.mem_range] at hj
            exact ⟨⟨(k : ℕ) + j, by omega⟩, Finset.mem_Ici.mpr (Fin.mk_le_mk.mpr (by omega)),
              by dsimp only; omega⟩
          · intro _ _; rfl
        rw [hbij, Finset.sum_range_id]
      have hprod_le :
          ∏ i ∈ Finset.Ici k,
              (C₀⁻¹ * Υ ^ (-(((i : ℕ) - (k : ℕ) : ℕ) : ℝ)) * ‖gramSchmidt ℝ b k‖) ≤
            ∏ i ∈ Finset.Ici k, ‖gramSchmidt ℝ b i‖ := by
        gcongr with i hi
        exact hterm i hi
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
        hcard_ici, ← Real.rpow_sum_of_pos hΥ_pos] at hprod_le
      have hexp_eq :
          (∑ i ∈ Finset.Ici k, -(((i : ℕ) - (k : ℕ) : ℕ) : ℝ)) =
            -(((m - 1) * m : ℕ) : ℝ) / 2 := by
        rw [Finset.sum_neg_distrib, ← Nat.cast_sum, hsum_idx, mul_comm (m - 1) m]
        obtain ⟨q, hq⟩ := (Nat.even_mul_pred_self m).two_dvd
        rw [hq, Nat.mul_div_cancel_left q two_pos]
        push_cast; ring
      have hC_pow : (C₀⁻¹) ^ m = C₀ ^ (-((m : ℝ))) := by
        rw [Real.rpow_neg hC₀_pos.le, Real.rpow_natCast, inv_pow]
      rwa [hexp_eq, hC_pow] at hprod_le
    have hsplit : basisVol b =
        (∏ i ∈ Finset.Iio k, ‖gramSchmidt ℝ b i‖) * (∏ i ∈ Finset.Ici k, ‖gramSchmidt ℝ b i‖) :=
      basisVol_eq_prod_Iio_mul_Ici b k
    -- Combine both halves and bound exponents: `n ≤ 2 * m` and `k(k-1) + (m-1)m ≤ (n-1)m`.
    have hquad :
        (((k : ℕ) * ((k : ℕ) - 1) : ℕ) : ℝ) + (((m - 1) * m : ℕ) : ℝ) ≤
          ((n : ℝ) - 1) * (m : ℝ) := by
      have hnat : (k : ℕ) * ((k : ℕ) - 1) + (m - 1) * m ≤ (n - 1) * m := by
        have hk_le : (k : ℕ) ≤ n - 1 := by omega
        have hm_add : m + (k : ℕ) = n := by omega
        rcases Nat.eq_zero_or_pos (k : ℕ) with hk0 | hkpos
        · have : m = n := by omega
          simp [hk0, this]
        · have hk1 : 1 ≤ (k : ℕ) := hkpos
          zify [hn, hm_pos, hk_le, hk1] at hhalf hm_add ⊢
          nlinarith
      have hcast : (((k : ℕ) * ((k : ℕ) - 1) + (m - 1) * m : ℕ) : ℝ) ≤ (((n - 1) * m : ℕ) : ℝ) := by
        exact_mod_cast hnat
      have hrhs : (((n - 1) * m : ℕ) : ℝ) = ((n : ℝ) - 1) * (m : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_sub hn, Nat.cast_one]
      rw [Nat.cast_add, hrhs] at hcast
      exact hcast
    have hn_le_2m : (n : ℝ) ≤ 2 * (m : ℝ) := by
      have : n ≤ 2 * m := by omega
      exact_mod_cast this
    have hC_comb : C₀ ^ (-((2 * (m : ℝ)))) ≤ C₀ ^ (-((k : ℕ) : ℝ)) * C₀ ^ (-((m : ℝ))) := by
      rw [← Real.rpow_add hC₀_pos]
      apply Real.rpow_le_rpow_of_exponent_le hC₀
      have hkm : ((k : ℕ) : ℝ) + (m : ℝ) = (n : ℝ) := by
        have : (k : ℕ) + m = n := by omega
        exact_mod_cast this
      linarith
    have hΥ_comb : Υ ^ (-(((n : ℝ) - 1) * (m : ℝ)) / 2) ≤
        Υ ^ (-(((k : ℕ) * ((k : ℕ) - 1) : ℕ) : ℝ) / 2) *
          Υ ^ (-(((m - 1) * m : ℕ) : ℝ) / 2) := by
      rw [← Real.rpow_add hΥ_pos]
      apply Real.rpow_le_rpow_of_exponent_le hΥ
      linarith
    have hpow_le :
        (C₀ ^ (-(2 * (m : ℝ))) * Υ ^ (-(((n : ℝ) - 1) * (m : ℝ)) / 2)) *
          ((basisVol b ^ ((1 : ℝ) / n)) ^ (k : ℕ) * ‖gramSchmidt ℝ b k‖ ^ m) ≤ basisVol b := by
      have h1 := mul_le_mul hprod1 hprod2 (by positivity)
        (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
      calc
        (C₀ ^ (-(2 * (m : ℝ))) * Υ ^ (-(((n : ℝ) - 1) * (m : ℝ)) / 2)) *
            ((basisVol b ^ ((1 : ℝ) / n)) ^ (k : ℕ) * ‖gramSchmidt ℝ b k‖ ^ m)
          ≤ ((C₀ ^ (-((k : ℕ) : ℝ)) * C₀ ^ (-((m : ℝ)))) *
              (Υ ^ (-(((k : ℕ) * ((k : ℕ) - 1) : ℕ) : ℝ) / 2) *
                Υ ^ (-(((m - 1) * m : ℕ) : ℝ) / 2))) *
              ((basisVol b ^ ((1 : ℝ) / n)) ^ (k : ℕ) * ‖gramSchmidt ℝ b k‖ ^ m) := by
            gcongr
        _ = (C₀ ^ (-((k : ℕ) : ℝ)) * Υ ^ (-(((k : ℕ) * ((k : ℕ) - 1) : ℕ) : ℝ) / 2) *
              (basisVol b ^ ((1 : ℝ) / n)) ^ (k : ℕ)) *
            (C₀ ^ (-((m : ℝ))) * Υ ^ (-(((m - 1) * m : ℕ) : ℝ) / 2) *
              ‖gramSchmidt ℝ b k‖ ^ m) := by ring
        _ ≤ (∏ i ∈ Finset.Iio k, ‖gramSchmidt ℝ b i‖) *
              (∏ i ∈ Finset.Ici k, ‖gramSchmidt ℝ b i‖) := h1
        _ = basisVol b := hsplit.symm
    have hVsplit :
        basisVol b = (basisVol b ^ ((1 : ℝ) / n)) ^ (k : ℕ) * (basisVol b ^ ((1 : ℝ) / n)) ^ m := by
      rw [← pow_add, show (k : ℕ) + m = n by omega, ← Real.rpow_natCast,
        ← Real.rpow_mul hV_pos.le, one_div_mul_cancel (Nat.cast_ne_zero.mpr hn.ne'), Real.rpow_one]
    have hpos_k : 0 < (basisVol b ^ ((1 : ℝ) / n)) ^ (k : ℕ) := by positivity
    have h1 : (C₀ ^ (-(2 * (m : ℝ))) * Υ ^ (-(((n : ℝ) - 1) * (m : ℝ)) / 2)) *
        ‖gramSchmidt ℝ b k‖ ^ m ≤ (basisVol b ^ ((1 : ℝ) / n)) ^ m := by
      conv_rhs at hpow_le => rw [hVsplit]
      have : (basisVol b ^ ((1 : ℝ) / n)) ^ (k : ℕ) *
          ((C₀ ^ (-(2 * (m : ℝ))) * Υ ^ (-(((n : ℝ) - 1) * (m : ℝ)) / 2)) *
            ‖gramSchmidt ℝ b k‖ ^ m) ≤
          (basisVol b ^ ((1 : ℝ) / n)) ^ (k : ℕ) * (basisVol b ^ ((1 : ℝ) / n)) ^ m := by linarith
      exact le_of_mul_le_mul_left this hpos_k
    have hmul_inv :
        ((C₀ ^ 2) ^ m * Υ ^ (((n : ℝ) - 1) / 2 * (m : ℝ))) *
          (C₀ ^ (-(2 * (m : ℝ))) * Υ ^ (-(((n : ℝ) - 1) * (m : ℝ)) / 2)) = 1 := by
      have hC_inv : (C₀ ^ 2) ^ m * C₀ ^ (-(2 * (m : ℝ))) = 1 := by
        rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_add hC₀_pos]
        have : ((2 * m : ℕ) : ℝ) + -(2 * (m : ℝ)) = 0 := by push_cast; ring
        rw [this, Real.rpow_zero]
      have hΥ_inv : Υ ^ (((n : ℝ) - 1) / 2 * (m : ℝ)) *
          Υ ^ (-(((n : ℝ) - 1) * (m : ℝ)) / 2) = 1 := by
        rw [← Real.rpow_add hΥ_pos]
        have : ((n : ℝ) - 1) / 2 * (m : ℝ) + -(((n : ℝ) - 1) * (m : ℝ)) / 2 = 0 := by ring
        rw [this, Real.rpow_zero]
      calc
        ((C₀ ^ 2) ^ m * Υ ^ (((n : ℝ) - 1) / 2 * (m : ℝ))) *
            (C₀ ^ (-(2 * (m : ℝ))) * Υ ^ (-(((n : ℝ) - 1) * (m : ℝ)) / 2))
          = ((C₀ ^ 2) ^ m * C₀ ^ (-(2 * (m : ℝ)))) *
              (Υ ^ (((n : ℝ) - 1) / 2 * (m : ℝ)) * Υ ^ (-(((n : ℝ) - 1) * (m : ℝ)) / 2)) := by
            ring
        _ = 1 * 1 := by rw [hC_inv, hΥ_inv]
        _ = 1 := one_mul 1
    have hstep_m : ‖gramSchmidt ℝ b k‖ ^ m ≤
        (C₀ ^ 2 * Υ ^ (((n : ℝ) - 1) / 2) * basisVol b ^ ((1 : ℝ) / n)) ^ m := by
      rw [mul_pow, mul_pow, ← Real.rpow_natCast (Υ ^ _), ← Real.rpow_mul hΥ_pos.le]
      calc
        ‖gramSchmidt ℝ b k‖ ^ m
          = (((C₀ ^ 2) ^ m * Υ ^ (((n : ℝ) - 1) / 2 * (m : ℝ))) *
              (C₀ ^ (-(2 * (m : ℝ))) * Υ ^ (-(((n : ℝ) - 1) * (m : ℝ)) / 2))) *
              ‖gramSchmidt ℝ b k‖ ^ m := by rw [hmul_inv, one_mul]
        _ = ((C₀ ^ 2) ^ m * Υ ^ (((n : ℝ) - 1) / 2 * (m : ℝ))) *
              ((C₀ ^ (-(2 * (m : ℝ))) * Υ ^ (-(((n : ℝ) - 1) * (m : ℝ)) / 2)) *
                ‖gramSchmidt ℝ b k‖ ^ m) := by ring
        _ ≤ ((C₀ ^ 2) ^ m * Υ ^ (((n : ℝ) - 1) / 2 * (m : ℝ))) *
              (basisVol b ^ ((1 : ℝ) / n)) ^ m := by gcongr
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) hm_pos.ne').mp hstep_m

/-- Lemma 5.1 (`lem:main-bound-BKZ`, `main.tex:1219-1230`): for any parameter `Υ > 1`, with
`w = blockSizeFor Υ` and `C_Υ = γ_LLL^{4w}` (independent of `n`), with probability at least
`1 - 2^{-(n log₂ n / 20)}` over `a ∈ {1, …, R}ⁿ`, EVERY linearly independent basis `b` of
`modLatticeReal a p` that is block-Mordell-reduced with block size `w` and `(δ, μ)`-LLL reduced
satisfies `‖b*ₖ‖ ≤ C_Υ · Υ^{(n-1)/2} · Vol(L)^{1/n}` for all `k : Fin n`. -/
theorem lem_main_bound_BKZ {n R p : ℕ} (hn : 100001 ≤ n) (hR : 0 < R) (hp : Nat.Prime p)
    (hp_ge : (2 * n) ^ n ≤ p)
    (hR_ge : (n : ℝ) * (p : ℝ) * (2 : ℝ) ^ ((n : ℝ) * Real.logb 2 (n : ℝ) / 12) ≤ (R : ℝ))
    {δ μ : ℝ} (hδμ : μ ^ 2 < δ) (hδ : δ ≤ 1) {Υ : ℝ} (hΥ : 1 < Υ) :
    let w := blockSizeFor Υ
    let C_Υ := impliedGamma δ μ ^ (4 * w)
    1 - (2 : ℝ) ^ (-((n : ℝ) * Real.logb 2 (n : ℝ) / 20)) ≤
      unifProb n R (fun a ↦ ∀ b : Fin n → EuclideanSpace ℝ (Fin n),
        LinearIndependent ℝ b → Submodule.span ℤ (Set.range b) = modLatticeReal a p →
          IsBlockMordellReduced w b → IsLLLReduced δ μ b →
            ∀ k : Fin n,
              ‖gramSchmidt ℝ b k‖ ≤
                C_Υ * Υ ^ (((n : ℝ) - 1) / 2) * basisVol b ^ ((1 : ℝ) / (n : ℝ))) := by
  intro w C_Υ
  have hn0 : 0 < n := by omega
  obtain ⟨hw2, hγw_lt⟩ := blockSizeFor_spec hΥ
  have hγ_ge1 : 1 ≤ impliedGamma δ μ := one_le_impliedGamma hδμ hδ
  have hC₀_ge1 : 1 ≤ impliedGamma δ μ ^ (2 * w) := one_le_pow₀ hγ_ge1
  refine (unifProb_isGoodModLattice_ge hn hR hp hp_ge hR_ge).trans (unifProb_mono ?_)
  intro a hgood b hb hspan hbm hred k
  have hev := claim_event1_of_isGoodModLattice hn0 hp hgood hb hspan
  have hdet := lem_main_bound_BKZ_det hn0 hC₀_ge1 hΥ.le
    (fun i ↦ norm_pos_iff.mpr (gramSchmidt_ne_zero i hb))
    (fun hji ↦ claim_block_gso_ratio_mul hw2 hb hbm hred hδμ hδ hγw_lt.le hji)
    hev.2 hev.1 k
  have hsq_eq : (impliedGamma δ μ ^ (2 * w)) ^ 2 = C_Υ := by
    dsimp [C_Υ]; rw [← pow_mul, show 2 * w * 2 = 4 * w by ring]
  rwa [hsq_eq] at hdet

/-! ### Theorem 1.3 (`thm:block`, `main.tex:415-431`) -/

/-- Deterministic multiplier extraction via block-Mordell (slide) reduction with block size `w`. -/
noncomputable def extractMultipliersBlock {n : ℕ} (hn : 0 < n) (w : ℕ) (p : ℕ)
    (a : Fin n → ℤ) : Fin n → ℤ :=
  let invA0 := modInv (a ⟨0, hn⟩) p
  let B := blockReduceBasis w (basisB0Vec a p invA0)
  fun i ↦ centeredMod (rows B i ⟨0, hn⟩ * invA0) p

/-- Deterministic tester creation method for Theorem 1.3 (`thm:block`, `main.tex:415-431`). -/
noncomputable def createBlockModularTester {n : ℕ} (hn : 0 < n) (w : ℕ) (p : ℕ)
    (a : Fin n → ℤ) : ModularTesterData :=
  ModularTesterData.ofFin a (extractMultipliersBlock hn w p a) p

private theorem exists_const_mul_lt_rpow_half {C r : ℝ} (hC : 0 < C) (hr : 1 < r) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → C * (n : ℝ) < r ^ ((n : ℝ) / 2) := by
  have hε : 0 < r - 1 := sub_pos.mpr hr
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / (r - 1))
  have hk_pos : 1 ≤ k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    subst hk0
    have : (0 : ℝ) < 1 / (r - 1) := by positivity
    linarith
  have hrk : (2 : ℝ) ≤ r ^ k := by
    have hbern := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ r - 1) k
    have h1 : (1 : ℝ) < (k : ℝ) * (r - 1) := (div_lt_iff₀ hε).mp hk
    have h2 : 1 + (r - 1) = r := by ring
    rw [h2] at hbern
    linarith
  obtain ⟨K, hK⟩ := exists_nat_gt C
  have hK1 : 1 ≤ K := by
    by_contra h0
    have : K = 0 := by omega
    subst this; simp at hK; linarith
  refine ⟨8 * K * k ^ 2 + 16 * K * k + 1, fun n hn ↦ ?_⟩
  let m : ℕ := n / (2 * k)
  have hm_def : m = n / (2 * k) := rfl
  have hm_ge : 4 * K * k + 8 * K ≤ m := by
    have hle : (4 * K * k + 8 * K) * (2 * k) ≤ n := by nlinarith
    exact (Nat.le_div_iff_mul_le (by omega : 0 < 2 * k)).mpr hle
  have hKn_lt_m2 : K * n < m ^ 2 := by
    have hn_lt : n < (m + 1) * (2 * k) := by
      have hdm := Nat.div_add_mod n (2 * k)
      have hmod := Nat.mod_lt n (by omega : 0 < 2 * k)
      nlinarith [hm_def]
    nlinarith
  have hm_ge4 : 4 ≤ m := by nlinarith
  have hm2_le : (m : ℝ) ^ 2 ≤ (2 : ℝ) ^ m := by
    have hpow : ∀ t : ℕ, 4 ≤ t → t ^ 2 ≤ 2 ^ t := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base => norm_num
      | succ s hs ih =>
        have h2s : 2 * s + 1 ≤ s ^ 2 := by nlinarith
        calc
          (s + 1) ^ 2 = s ^ 2 + (2 * s + 1) := by ring
          _ ≤ s ^ 2 + s ^ 2 := Nat.add_le_add_left h2s _
          _ = 2 * s ^ 2 := by ring
          _ ≤ 2 * 2 ^ s := Nat.mul_le_mul_left 2 ih
          _ = 2 ^ (s + 1) := by rw [pow_succ']
    exact_mod_cast hpow m hm_ge4
  have h2m_le : (2 : ℝ) ^ m ≤ r ^ ((n : ℝ) / 2) := by
    have hkm_le : (k * m : ℝ) ≤ (n : ℝ) / 2 := by
      have h1 : 2 * (k * m) ≤ n := by
        have hdm := Nat.div_mul_le_self n (2 * k)
        nlinarith [hm_def]
      have h1' : (2 * (k * m) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1
      linarith
    calc
      (2 : ℝ) ^ m ≤ (r ^ k) ^ m := pow_le_pow_left₀ zero_le_two hrk m
      _ = r ^ (k * m) := (pow_mul r k m).symm
      _ = r ^ ((k * m : ℕ) : ℝ) := (Real.rpow_natCast r (k * m)).symm
      _ ≤ r ^ ((n : ℝ) / 2) := by
          apply Real.rpow_le_rpow_of_exponent_le hr.le
          simpa [Nat.cast_mul] using hkm_le
  have hCn_lt : C * (n : ℝ) < (m : ℝ) ^ 2 := by
    have h1 : (K : ℝ) * (n : ℝ) < (m : ℝ) ^ 2 := by exact_mod_cast hKn_lt_m2
    have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  linarith

private theorem unifProb_mono_on_nonneg_br {n Γ : ℕ} {P Q : (Fin n → ℤ) → Prop}
    (h : ∀ a, (∀ i, 0 ≤ a i) → P a → Q a) :
    unifProb n Γ P ≤ unifProb n Γ Q := by
  classical
  rw [unifProb_eq_card_div, unifProb_eq_card_div]
  gcongr with x
  exact h (sampleToVec x) (fun i ↦ by simp only [sampleToVec_apply]; positivity)

/-- Theorem 1.3 (`thm:block`, `main.tex:415-431`): for any block-reduction parameter `Υ > 1`, the
deterministic tester `modularTesterQuery` is computable in polynomial time on multi-tape Turing
machines, and with block size `w = blockSizeFor Υ` there exists a threshold `N₀ > 0` such that for
every `n ≥ N₀` there is an odd prime `p ∈ [Υ^{n²/2}, 2 · Υ^{n²/2}]` for which, whenever
`R ≥ ⌈√(Υ^{n²} · 2^{4 n log₂ n})⌉`, with probability at least `1 - 2^{-(n log₂ n / 20)}` over
uniform `a ∈ {1, …, R}ⁿ`, the deterministic tester `createBlockModularTester hn0 w p a` decides
Subset Sum (`HasSubsetSum a T` for every `T : ℤ`, and equivalently
`⟨List.ofFn (fun i ↦ (a i).toNat), T⟩ ∈ Cslib.Complexity.SubsetSum` for every `T : ℕ`). -/
theorem thm_block {Υ : ℝ} (hΥ : 1 < Υ) :
    Turing.MultiTapeTM.ComputableInPolyTime
        (fun p : ModularTesterData × ℤ ↦ modularTesterQuery p.1 p.2)
        (Turing.MultiTapeTM.encPair ModularTesterData.enc Turing.MultiTapeTM.encIntBin)
        Turing.MultiTapeTM.encBool ∧
      let w := blockSizeFor Υ
      ∃ (N₀ : ℕ) (_ : 0 < N₀), ∀ (n : ℕ) (hn : N₀ ≤ n),
        let hn0 : 0 < n := by omega
        ∃ p : ℕ, Nat.Prime p ∧ Odd p ∧
          Υ ^ (((n : ℝ) ^ 2) / 2) ≤ (p : ℝ) ∧
          (p : ℝ) ≤ 2 * Υ ^ (((n : ℝ) ^ 2) / 2) ∧
          ∀ R : ℕ,
            ⌈Real.sqrt (Υ ^ (n ^ 2) * (2 : ℝ) ^ (4 * (n : ℝ) * Real.logb 2 (n : ℝ)))⌉₊ ≤ R →
            1 - (2 : ℝ) ^ (-((n : ℝ) * Real.logb 2 (n : ℝ) / 20)) ≤
              unifProb n R (fun a ↦
                (∀ T : ℤ,
                  modularTesterQuery (createBlockModularTester hn0 w p a) T = true ↔
                    HasSubsetSum a T) ∧
                (∀ T : ℕ,
                  modularTesterQuery (createBlockModularTester hn0 w p a) (T : ℤ) = true ↔
                    (⟨List.ofFn (fun i ↦ (a i).toNat), T⟩ :
                      Cslib.Complexity.SubsetSumInstance) ∈
                      Cslib.Complexity.SubsetSum)) := by
  refine ⟨modularTesterQuery_computableInPolyTime, ?_⟩
  intro w
  obtain ⟨hw2, hΥ'_lt⟩ := blockSizeFor_spec hΥ
  let Υ' : ℝ := hermiteConst w ^ ((1 : ℝ) / ((w : ℝ) - 1))
  have hw_pos : 0 < w := by omega
  have hΥ'_ge1 : 1 ≤ Υ' := Real.one_le_rpow (one_le_hermiteConst hw_pos) (by
    have : (2 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw2
    have : (0 : ℝ) < (w : ℝ) - 1 := by linarith
    positivity)
  have hΥ'_pos : 0 < Υ' := by linarith
  have hΥ_pos : 0 < Υ := by linarith
  have hratio : 1 < Υ / Υ' := (one_lt_div hΥ'_pos).mpr hΥ'_lt
  let γ₁ : ℝ := impliedGamma 1 (1 / 2)
  have hδμ : (1 / 2 : ℝ) ^ 2 < (1 : ℝ) := by norm_num
  have hγ₁_ge1 : 1 ≤ γ₁ := one_le_impliedGamma hδμ le_rfl
  let C_Υ : ℝ := γ₁ ^ (4 * w)
  have hC_ge1 : 1 ≤ C_Υ := one_le_pow₀ hγ₁_ge1
  obtain ⟨N₁, hN₁⟩ := exists_const_mul_lt_rpow_half (C := 2 * C_Υ) (by positivity) hratio
  refine ⟨max 100001 N₁, by omega, fun n hn ↦ ?_⟩
  dsimp only
  have hn_big : 100001 ≤ n := le_trans (le_max_left _ _) hn
  have hn_N1 : N₁ ≤ n := le_trans (le_max_right _ _) hn
  have hn0 : 0 < n := by omega
  have hnR_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0.ne'
  let X : ℝ := Υ ^ (((n : ℝ) ^ 2) / 2)
  have hX_ge2 : (2 : ℝ) ≤ X := by
    have hratio_le : Υ / Υ' ≤ Υ := div_le_self hΥ_pos.le hΥ'_ge1
    have h2Cn := hN₁ n hn_N1
    have h1 : (2 : ℝ) ≤ 2 * C_Υ * (n : ℝ) := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn0
      nlinarith
    have h2 : (Υ / Υ') ^ ((n : ℝ) / 2) ≤ X := by
      calc
        (Υ / Υ') ^ ((n : ℝ) / 2) ≤ Υ ^ ((n : ℝ) / 2) :=
          Real.rpow_le_rpow (by positivity) hratio_le (by positivity)
        _ ≤ X := by
          apply Real.rpow_le_rpow_of_exponent_le hΥ.le
          have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn0
          nlinarith
    linarith
  let m : ℕ := ⌊X⌋₊
  have hm_ge2 : 2 ≤ m := Nat.le_floor hX_ge2
  obtain ⟨p, hp, hm_lt_p, hp_le_2m⟩ := Nat.exists_prime_lt_and_le_two_mul m (by omega)
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hp_lo : X ≤ (p : ℝ) := by
    have h1 : X < (m : ℝ) + 1 := Nat.lt_floor_add_one X
    have h2 : (m : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hm_lt_p
    linarith
  have hp_hi : (p : ℝ) ≤ 2 * X := by
    have h1 : (p : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hp_le_2m
    have h2 : (m : ℝ) ≤ X := Nat.floor_le (by positivity)
    linarith
  have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp_size : 2 * C_Υ * (n : ℝ) * Υ' ^ (((n : ℝ) - 1) / 2) < (p : ℝ) ^ ((1 : ℝ) / (n : ℝ)) := by
    have hpow_le : Υ ^ ((n : ℝ) / 2) ≤ (p : ℝ) ^ ((1 : ℝ) / (n : ℝ)) := by
      have hX_rpow : X ^ ((1 : ℝ) / (n : ℝ)) = Υ ^ ((n : ℝ) / 2) := by
        dsimp only [X]
        rw [← Real.rpow_mul hΥ_pos.le]
        congr 1; field_simp [hnR_ne]
      rw [← hX_rpow]
      exact Real.rpow_le_rpow (by positivity) hp_lo (by positivity)
    have hΥ'_pow : Υ' ^ (((n : ℝ) - 1) / 2) ≤ Υ' ^ ((n : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le hΥ'_ge1 (by linarith)
    have hlt := hN₁ n hn_N1
    rw [Real.div_rpow hΥ_pos.le hΥ'_pos.le, lt_div_iff₀ (Real.rpow_pos_of_pos hΥ'_pos _)] at hlt
    have hmul : 2 * C_Υ * (n : ℝ) * Υ' ^ (((n : ℝ) - 1) / 2) ≤
        2 * C_Υ * (n : ℝ) * Υ' ^ ((n : ℝ) / 2) := by gcongr
    linarith
  have hp_ge : (2 * n) ^ n ≤ p := by
    have hpow_ge1 : (1 : ℝ) ≤ Υ' ^ (((n : ℝ) - 1) / 2) :=
      Real.one_le_rpow hΥ'_ge1 (by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
        linarith)
    have h2n_le : 2 * (n : ℝ) ≤ 2 * C_Υ * (n : ℝ) * Υ' ^ (((n : ℝ) - 1) / 2) := by
      have h1 : 2 * (n : ℝ) ≤ 2 * C_Υ * (n : ℝ) := by nlinarith
      nlinarith
    have h2n_lt : (2 * (n : ℝ)) < (p : ℝ) ^ ((1 : ℝ) / (n : ℝ)) := lt_of_le_of_lt h2n_le hp_size
    have hpow_lt : (2 * (n : ℝ)) ^ n < (p : ℝ) := by
      have h1 := pow_lt_pow_left₀ h2n_lt (by positivity) hn0.ne'
      have h2 : ((p : ℝ) ^ ((1 : ℝ) / (n : ℝ))) ^ n = (p : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hpR.le,
          one_div_mul_cancel hnR_ne, Real.rpow_one]
      rwa [h2] at h1
    have hcast : (((2 * n) ^ n : ℕ) : ℝ) < (p : ℝ) := by
      simpa [Nat.cast_pow, Nat.cast_mul] using hpow_lt
    exact (Nat.cast_lt (α := ℝ).mp hcast).le
  refine ⟨p, hp, hp_odd, hp_lo, hp_hi, fun R hR_ge ↦ ?_⟩
  have hsqrt_eq :
      Real.sqrt (Υ ^ (n ^ 2) * (2 : ℝ) ^ (4 * (n : ℝ) * Real.logb 2 (n : ℝ))) =
        X * (2 : ℝ) ^ (2 * (n : ℝ) * Real.logb 2 (n : ℝ)) := by
    rw [Real.sqrt_mul (by positivity)]
    have h1 : Real.sqrt (Υ ^ (n ^ 2)) = X := by
      dsimp only [X]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hΥ_pos.le, Nat.cast_pow]
      congr 1; ring
    have h2 : Real.sqrt ((2 : ℝ) ^ (4 * (n : ℝ) * Real.logb 2 (n : ℝ))) =
        (2 : ℝ) ^ (2 * (n : ℝ) * Real.logb 2 (n : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num)]
      congr 1; ring
    rw [h1, h2]
  have hR_ge_real :
      (n : ℝ) * (p : ℝ) * (2 : ℝ) ^ ((n : ℝ) * Real.logb 2 (n : ℝ) / 12) ≤ (R : ℝ) := by
    have hR_sqrt : X * (2 : ℝ) ^ (2 * (n : ℝ) * Real.logb 2 (n : ℝ)) ≤ (R : ℝ) := by
      rw [← hsqrt_eq]
      exact (Nat.le_ceil _).trans (by exact_mod_cast hR_ge)
    have h2n_pow : 2 * (n : ℝ) = (2 : ℝ) ^ (1 + Real.logb 2 (n : ℝ)) := by
      rw [Real.rpow_add (by norm_num), Real.rpow_one,
        Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
    have hlog_ge : (16 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
      have hpow : (2 : ℝ) ^ (16 : ℝ) ≤ (n : ℝ) := by
        have : (65536 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 65536 ≤ n)
        norm_num; linarith
      calc
        (16 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (16 : ℝ)) := by
          rw [Real.logb_rpow (by norm_num) (by norm_num)]
        _ ≤ Real.logb 2 (n : ℝ) := Real.logb_le_logb_of_le (by norm_num) (by positivity) hpow
    have hn_ge : (100001 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_big
    have hfac : 2 * (n : ℝ) * (2 : ℝ) ^ ((n : ℝ) * Real.logb 2 (n : ℝ) / 12) ≤
        (2 : ℝ) ^ (2 * (n : ℝ) * Real.logb 2 (n : ℝ)) := by
      rw [h2n_pow, ← Real.rpow_add (by norm_num)]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      nlinarith
    calc
      (n : ℝ) * (p : ℝ) * (2 : ℝ) ^ ((n : ℝ) * Real.logb 2 (n : ℝ) / 12)
        ≤ (n : ℝ) * (2 * X) * (2 : ℝ) ^ ((n : ℝ) * Real.logb 2 (n : ℝ) / 12) := by gcongr
      _ = X * (2 * (n : ℝ) * (2 : ℝ) ^ ((n : ℝ) * Real.logb 2 (n : ℝ) / 12)) := by ring
      _ ≤ X * (2 : ℝ) ^ (2 * (n : ℝ) * Real.logb 2 (n : ℝ)) := by gcongr
      _ ≤ (R : ℝ) := hR_sqrt
  have hR_pos : 0 < R := by
    have hnR_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn0
    exact Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hR_ge_real)
  refine (unifProb_isGoodModLattice_ge hn_big hR_pos hp hp_ge hR_ge_real).trans
    (unifProb_mono_on_nonneg_br ?_)
  intro a ha_nn hgood
  -- Deduce `IsGoodMultipliers` from `blockReduceBasis_spec`.
  have hgood_mult : IsGoodMultipliers a (extractMultipliersBlock hn0 w p a) p := by
    let invA0 := modInv (a ⟨0, hn0⟩) p
    let B0 := basisB0Vec a p invA0
    let B := blockReduceBasis w B0
    let b := realRows B
    have hli0 : LinearIndependent ℝ (realRows B0) := linearIndependent_basisB0Vec hn0 a hp.pos invA0
    obtain ⟨hli, hspan_B, hbm, hred⟩ := blockReduceBasis_spec hw2 hli0
    have hspan0 : Submodule.span ℤ (Set.range (realRows B0)) = modLatticeReal a p := by
      have hrange : Set.range (realRows B0) = intToEuclidean '' Set.range (rows B0) := by
        ext x; simp [realRows_eq_intToEuclidean]
      rw [hrange, ← Submodule.map_span,
        span_basisB0Vec_eq_modLattice hn0 (mul_modInv_modEq_one hp hgood.not_dvd)]
      ext x
      rw [mem_modLatticeReal_iff, Submodule.mem_map]
    have hspan : Submodule.span ℤ (Set.range b) = modLatticeReal a p := hspan_B.trans hspan0
    have hev := claim_event1_of_isGoodModLattice hn0 hp hgood hli hspan
    have hvol : basisVol b = (p : ℝ) ^ (n - 1) :=
      basisVol_of_span_modLatticeReal hn0 hp hgood.not_dvd hli hspan
    have hvol_rpow : basisVol b ^ ((1 : ℝ) / (n : ℝ)) = (p : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ)) := by
      rw [hvol, ← Real.rpow_natCast, ← Real.rpow_mul hpR.le, Nat.cast_sub hn0, Nat.cast_one]
      congr 1; ring
    have hgs_bound : ∀ k : Fin n,
        ‖gramSchmidt ℝ b k‖ ≤
          C_Υ * Υ' ^ (((n : ℝ) - 1) / 2) * (p : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ)) := by
      intro k
      have hk := lem_main_bound_BKZ_det hn0 (one_le_pow₀ hγ₁_ge1) hΥ'_ge1
        (fun i ↦ norm_pos_iff.mpr (gramSchmidt_ne_zero i hli))
        (fun hji ↦ claim_block_gso_ratio_mul hw2 hli hbm hred hδμ le_rfl le_rfl hji)
        hev.2 hev.1 k
      have hsq : (γ₁ ^ (2 * w)) ^ 2 = C_Υ := by
        dsimp [C_Υ]; rw [← pow_mul, show 2 * w * 2 = 4 * w by ring]
      rwa [hsq, hvol_rpow] at hk
    have hl1_lt : ∀ i : Fin n, (rowL1Norm (rows B i) : ℝ) < (p : ℝ) / 2 := by
      intro i
      have hM_nn : 0 ≤ C_Υ * Υ' ^ (((n : ℝ) - 1) / 2) * (p : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ)) :=
        mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hΥ'_pos.le _)) (by positivity)
      have hnorm_b : ‖b i‖ ≤ Real.sqrt (n : ℝ) *
          (C_Υ * Υ' ^ (((n : ℝ) - 1) / 2) * (p : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ))) :=
        norm_le_sqrt_mul_of_sizeReduced (by norm_num) hM_nn hred.sizeReduced hgs_bound i
      have hl1 := rowL1Norm_le_sqrt_mul_norm (rows B i)
      rw [← realRows_eq_intToEuclidean B i] at hl1
      have hprod_p :
          (p : ℝ) ^ ((1 : ℝ) / (n : ℝ)) * (p : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ)) = (p : ℝ) := by
        rw [← Real.rpow_add hpR]
        have : (1 : ℝ) / (n : ℝ) + ((n : ℝ) - 1) / (n : ℝ) = 1 := by field_simp [hnR_ne]; ring
        rw [this, Real.rpow_one]
      have hsq_n : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
        Real.mul_self_sqrt (Nat.cast_nonneg n)
      have h1 : (rowL1Norm (rows B i) : ℝ) ≤
          C_Υ * (n : ℝ) * Υ' ^ (((n : ℝ) - 1) / 2) * (p : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ)) := by
        calc
          (rowL1Norm (rows B i) : ℝ) ≤ Real.sqrt (n : ℝ) * ‖b i‖ := hl1
          _ ≤ Real.sqrt (n : ℝ) * (Real.sqrt (n : ℝ) *
                (C_Υ * Υ' ^ (((n : ℝ) - 1) / 2) * (p : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ)))) := by gcongr
          _ = (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) *
                (C_Υ * Υ' ^ (((n : ℝ) - 1) / 2) * (p : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ))) := by ring
          _ = C_Υ * (n : ℝ) * Υ' ^ (((n : ℝ) - 1) / 2) * (p : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ)) := by
              rw [hsq_n]; ring
      have hstrict :
          2 * (C_Υ * (n : ℝ) * Υ' ^ (((n : ℝ) - 1) / 2) * (p : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ))) <
            (p : ℝ) := by
        have hpos := Real.rpow_pos_of_pos hpR (((n : ℝ) - 1) / (n : ℝ))
        calc
          2 * (C_Υ * (n : ℝ) * Υ' ^ (((n : ℝ) - 1) / 2) * (p : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ)))
            = (2 * C_Υ * (n : ℝ) * Υ' ^ (((n : ℝ) - 1) / 2)) *
                (p : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ)) := by ring
          _ < (p : ℝ) ^ ((1 : ℝ) / (n : ℝ)) * (p : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ)) :=
              mul_lt_mul_of_pos_right hp_size hpos
          _ = (p : ℝ) := hprod_p
      linarith
    have hmat_eq :
        multiplierMatrix a (extractMultipliersBlock hn0 w p a) p = Matrix.of (rows B) := by
      ext i j
      have hrow_mem : rows B i ∈ modLattice a p := by
        have hb_mem : b i ∈ modLatticeReal a p := by
          rw [← hspan]; exact Submodule.subset_span ⟨i, rfl⟩
        rw [mem_modLatticeReal_iff] at hb_mem
        rcases hb_mem with ⟨v, hv, hveq⟩
        have hv_eq : v = rows B i :=
          intToEuclidean_injective (hveq.trans (realRows_eq_intToEuclidean B i))
        rwa [← hv_eq]
      have hcoord_le : ∀ col : Fin n, |rows B i col| ≤ ((p / 2 : ℕ) : ℤ) := by
        intro col
        have hl1_int : 2 * rowL1Norm (rows B i) < (p : ℤ) := by
          have h1 := hl1_lt i
          have h2 : ((2 * rowL1Norm (rows B i) : ℤ) : ℝ) < ((p : ℤ) : ℝ) := by push_cast; linarith
          exact_mod_cast h2
        have hsingle : |rows B i col| ≤ rowL1Norm (rows B i) := abs_le_rowL1Norm (rows B i) col
        omega
      have hobs := obs_mu_formula hn0 hp hp_odd hgood.not_dvd hrow_mem hcoord_le j
      have hmod_mu : extractMultipliersBlock hn0 w p a i ≡
          rows B i ⟨0, hn0⟩ * invA0 [ZMOD (p : ℤ)] :=
        centeredMod_modEq hp.pos _
      have hcm_eq : centeredMod (extractMultipliersBlock hn0 w p a i * a j) p =
          centeredMod ((rows B i ⟨0, hn0⟩ * invA0) * a j) p :=
        centeredMod_congr (hmod_mu.mul_right (a j))
      simpa [hcm_eq] using hobs.symm
    refine ⟨?_, ?_⟩
    · rw [hmat_eq]
      intro hdet0
      have hdetR : (basisMatrix b).det = 0 := by
        have hcast_mat : basisMatrix b =
            ((Matrix.of (rows B)).map (Int.castRingHom ℚ)).map (Rat.castHom ℝ) := by
          ext i j
          simp [basisMatrix_apply, b, realRows_eq_intToEuclidean, intToEuclidean_eq_ratToEuclidean]
        rw [hcast_mat, ← RingHom.mapMatrix_apply, ← RingHom.map_det, hdet0, map_zero]
      exact (linearIndependent_iff_det_basisMatrix_ne_zero b).mp hli hdetR
    · intro i
      rw [hmat_eq]
      have h1 := hl1_lt i
      have h2 : ((2 * rowL1Norm (rows B i) : ℤ) : ℝ) < ((p : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast h2
  refine ⟨fun T ↦ modularTesterQuery_iff_hasSubsetSum hp_odd hgood_mult T, fun T ↦ ?_⟩
  have hiff := modularTesterQuery_iff_hasSubsetSum hp_odd hgood_mult (T : ℤ)
  have hcs := hasSubsetSum_iff_cslib_mem_SubsetSum (fun i ↦ (a i).toNat) T
  have ha_eq : (fun i ↦ ((a i).toNat : ℤ)) = a := funext fun i ↦ Int.toNat_of_nonneg (ha_nn i)
  rw [ha_eq] at hcs
  exact hiff.trans hcs

/-! ### Concrete non-degenerate intended-domain non-vacuity witnesses -/

/-- Non-degenerate intended-domain witness for `IsGoodMultipliers` and `modularTesterQuery`:
for `n = 2`, odd prime `p = 101`, weights `a = ![17, 29]`, and multipliers `μ = ![6, 7]`, the
multiplier matrix `M₁₀₁ = [[1, -28], [18, 1]]` has determinant `505 ≠ 0` and row `ℓ₁`-norms
`29, 19 < 50.5`, and `modularTesterQuery` accepts `T = 46 = 17 + 29` and rejects `T = 20`. -/
theorem witness_isGoodMultipliers_n2 :
    Nat.Prime 101 ∧ Odd 101 ∧
      IsGoodMultipliers (![17, 29] : Fin 2 → ℤ) (![6, 7] : Fin 2 → ℤ) 101 ∧
      modularTesterQuery (ModularTesterData.ofFin (![17, 29] : Fin 2 → ℤ)
        (![6, 7] : Fin 2 → ℤ) 101) 46 = true ∧
      modularTesterQuery (ModularTesterData.ofFin (![17, 29] : Fin 2 → ℤ)
        (![6, 7] : Fin 2 → ℤ) 101) 20 = false := by
  have hp : Nat.Prime 101 := by decide
  have hodd : Odd 101 := ⟨50, by norm_num⟩
  have h00 : centeredMod (6 * 17) 101 = 1 :=
    (centeredMod_unique (p := 101) (by norm_num) (by norm_num) (by norm_num)
      (by decide : (1 : ℤ) ≡ 6 * 17 [ZMOD 101])).symm
  have h01 : centeredMod (6 * 29) 101 = -28 :=
    (centeredMod_unique (p := 101) (by norm_num) (by norm_num) (by norm_num)
      (by decide : (-28 : ℤ) ≡ 6 * 29 [ZMOD 101])).symm
  have h10 : centeredMod (7 * 17) 101 = 18 :=
    (centeredMod_unique (p := 101) (by norm_num) (by norm_num) (by norm_num)
      (by decide : (18 : ℤ) ≡ 7 * 17 [ZMOD 101])).symm
  have h11 : centeredMod (7 * 29) 101 = 1 :=
    (centeredMod_unique (p := 101) (by norm_num) (by norm_num) (by norm_num)
      (by decide : (1 : ℤ) ≡ 7 * 29 [ZMOD 101])).symm
  have hgood : IsGoodMultipliers (![17, 29] : Fin 2 → ℤ) (![6, 7] : Fin 2 → ℤ) 101 := by
    refine ⟨?_, ?_⟩
    · rw [Matrix.det_fin_two]
      simp only [Matrix.map_apply, multiplierMatrix_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, h00, h01, h10, h11]
      norm_num
    · intro i
      fin_cases i
      · rw [rowL1Norm_eq, Fin.sum_univ_two]
        simp only [multiplierMatrix_apply]
        change 2 * (|centeredMod (6 * 17) 101| + |centeredMod (6 * 29) 101|) < 101
        rw [h00, h01]
        norm_num
      · rw [rowL1Norm_eq, Fin.sum_univ_two]
        simp only [multiplierMatrix_apply]
        change 2 * (|centeredMod (7 * 17) 101| + |centeredMod (7 * 29) 101|) < 101
        rw [h10, h11]
        norm_num
  have ha : (fun i : Fin 2 ↦ ((![17, 29] : Fin 2 → ℕ) i : ℤ)) = ![17, 29] := by
    ext i; fin_cases i <;> rfl
  have h46 : modularTesterQuery (ModularTesterData.ofFin (![17, 29] : Fin 2 → ℤ)
      (![6, 7] : Fin 2 → ℤ) 101) 46 = true := by
    rw [modularTesterQuery_iff_hasSubsetSum hodd hgood 46]
    have hcs := hasSubsetSum_iff_cslib_mem_SubsetSum (![17, 29] : Fin 2 → ℕ) 46
    rw [ha] at hcs
    refine hcs.mpr ⟨↑[17, 29], ?_, by norm_num⟩
    simp [List.ofFn_succ]
  have h20 : modularTesterQuery (ModularTesterData.ofFin (![17, 29] : Fin 2 → ℤ)
      (![6, 7] : Fin 2 → ℤ) 101) 20 = false := by
    rw [Bool.eq_false_iff]
    intro htrue
    have hss := (modularTesterQuery_iff_hasSubsetSum hodd hgood 20).mp htrue
    have hcs := hasSubsetSum_iff_cslib_mem_SubsetSum (![17, 29] : Fin 2 → ℕ) 20
    rw [ha] at hcs
    obtain ⟨sub, hsub, hsum⟩ := hcs.mp hss
    have hlist : List.ofFn (![17, 29] : Fin 2 → ℕ) = [17, 29] := by
      simp [List.ofFn_succ]
    rw [hlist] at hsub
    change sub ≤ (↑[17, 29] : Multiset ℕ) at hsub
    have h17 : sub.count 17 ≤ 1 := by
      have := Multiset.count_le_of_le 17 hsub; simpa using this
    have h29 : sub.count 29 ≤ 1 := by
      have := Multiset.count_le_of_le 29 hsub; simpa using this
    have hsub_eq : sub = Multiset.replicate (sub.count 17) 17 +
        Multiset.replicate (sub.count 29) 29 := by
      ext x
      rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]
      by_cases hx17 : x = 17
      · subst hx17; simp
      · by_cases hx29 : x = 29
        · subst hx29; simp
        · have hx0 : sub.count x = 0 := by
            have hle := Multiset.count_le_of_le x hsub
            have hzero : Multiset.count x (↑[17, 29] : Multiset ℕ) = 0 := by
              simp [hx17, hx29]
            omega
          simp [hx0, Ne.symm hx17, Ne.symm hx29]
    have hsum_eq : sub.sum = sub.count 17 * 17 + sub.count 29 * 29 := by
      conv_lhs => rw [hsub_eq]
      rw [Multiset.sum_add, Multiset.sum_replicate, Multiset.sum_replicate,
        smul_eq_mul, smul_eq_mul]
    have h20_eq : sub.sum = 20 := hsum
    omega
  exact ⟨hp, hodd, hgood, h46, h20⟩

/-- Non-degenerate intended-domain witness for `IsGoodModLattice`: for `n = 2`, prime `p = 101`,
and weights `a = ![1, 10]`, `101 ∤ 1`, every nonzero vector of `modLattice ![1, 10] 101` has
norm `≥ √101 = 101^{1/2}`, and every nonzero vector of `modLatticeDual ![1, 10] 101` has norm
`≥ 1 / √101 = 101^{-1/2}`. -/
theorem witness_isGoodModLattice_n2 :
    IsGoodModLattice (by omega : 0 < 2) 101 (![1, 10] : Fin 2 → ℤ) := by
  have hsq_ge : ∀ x y : ℤ, (x ≠ 0 ∨ y ≠ 0) → (101 : ℤ) ∣ (y - 10 * x) → 101 ≤ x * x + y * y := by
    intro x y hne hdvd
    by_contra hlt
    push Not at hlt
    have hx_bd : -10 ≤ x ∧ x ≤ 10 := by
      constructor <;> (by_contra h; push Not at h; nlinarith [mul_self_nonneg y])
    have hy_bd : -10 ≤ y ∧ y ≤ 10 := by
      constructor <;> (by_contra h; push Not at h; nlinarith [mul_self_nonneg x])
    rcases hdvd with ⟨k, hk⟩
    have hk_cases : k = -1 ∨ k = 0 ∨ k = 1 := by omega
    rcases hk_cases with rfl | rfl | rfl
    · have : x = 10 ∧ y = -1 := by omega
      rcases this with ⟨rfl, rfl⟩; omega
    · have hy : y = 10 * x := by omega
      subst hy
      have hx0 : x = 0 := by
        by_contra hx
        rcases lt_or_gt_of_ne hx with h | h <;> nlinarith
      subst hx0; simp at hne
    · have : x = -10 ∧ y = 1 := by omega
      rcases this with ⟨rfl, rfl⟩; omega
  have hpow_pos : (101 : ℝ) ^ (((2 : ℝ) - 1) / (2 : ℝ)) = Real.sqrt 101 := by
    rw [Real.sqrt_eq_rpow]; congr 1; ring
  have hpow_neg : (101 : ℝ) ^ (-(((2 : ℝ) - 1) / (2 : ℝ))) = (Real.sqrt 101)⁻¹ := by
    rw [Real.rpow_neg (by norm_num), hpow_pos]
  refine ⟨by decide, ?_, ?_⟩
  · intro v hv hv0
    simp only [Nat.cast_ofNat]
    rw [hpow_pos]
    rw [mem_modLattice_iff] at hv
    rcases hv with ⟨μ, hμ⟩
    have h0 : v 0 ≡ μ [ZMOD 101] := by simpa using hμ 0
    have h1 : v 1 ≡ 10 * μ [ZMOD 101] := by simpa [mul_comm] using hμ 1
    have hmod : v 1 ≡ 10 * v 0 [ZMOD 101] := h1.trans (h0.symm.mul_left 10)
    have hdvd : (101 : ℤ) ∣ (v 1 - 10 * v 0) := Int.modEq_iff_dvd.mp hmod.symm
    have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra h
      push Not at h
      apply hv0
      ext i; fin_cases i <;> [exact h.1; exact h.2]
    have hgeZ := hsq_ge (v 0) (v 1) hne hdvd
    have hgeR : (101 : ℝ) ≤ ‖intToEuclidean v‖ ^ 2 := by
      rw [norm_sq_intToEuclidean, dotProduct, Fin.sum_univ_two]
      exact_mod_cast hgeZ
    exact Real.sqrt_le_iff.mpr ⟨norm_nonneg _, hgeR⟩
  · intro y hy hy0
    simp only [Nat.cast_ofNat]
    rw [hpow_neg]
    obtain ⟨x, rfl, hdvd⟩ := (mem_modLatticeDual_iff (by omega : 0 < 101)).mp hy
    rw [Fin.sum_univ_two] at hdvd
    have hdvd' : (101 : ℤ) ∣ (x 0 - 10 * (-x 1)) := by
      have h1 : x 0 - 10 * (-x 1) = x 0 * ![1, 10] 0 + x 1 * ![1, 10] 1 := by simp; ring
      rw [h1]
      exact_mod_cast hdvd
    have hne : (-x 1) ≠ 0 ∨ x 0 ≠ 0 := by
      by_contra h
      push Not at h
      apply hy0
      have hx0 : x = 0 := by
        ext i
        fin_cases i
        · exact h.2
        · change x 1 = 0; omega
      rw [hx0, map_zero, smul_zero]
    have hgeZ := hsq_ge (-x 1) (x 0) hne hdvd'
    have hgeR : (101 : ℝ) ≤ ‖intToEuclidean x‖ ^ 2 := by
      rw [norm_sq_intToEuclidean, dotProduct, Fin.sum_univ_two]
      have : x 0 * x 0 + x 1 * x 1 = (-x 1) * (-x 1) + x 0 * x 0 := by ring
      rw [this]
      exact_mod_cast hgeZ
    have hnorm_x : Real.sqrt 101 ≤ ‖intToEuclidean x‖ :=
      Real.sqrt_le_iff.mpr ⟨norm_nonneg _, hgeR⟩
    simp only [Nat.cast_ofNat]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / (101 : ℝ)),
      one_div_mul_eq_div]
    rw [inv_eq_one_div, div_le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)]
    have hsq101 : Real.sqrt 101 * Real.sqrt 101 = 101 := Real.mul_self_sqrt (by norm_num)
    nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 101)]

end Papers.arxiv_2408_16108
