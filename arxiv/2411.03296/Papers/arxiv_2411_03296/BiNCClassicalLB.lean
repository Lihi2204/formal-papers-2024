module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mika Göös, Tom Gur, Siddhartha Jain, Jiawei
   Li, "Quantum Communication Advantage in TFNP", arXiv:2411.03296,
   https://arxiv.org/abs/2411.03296. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_03296.DualCodeDecoding
public import Papers.arxiv_2411_03296.ProtocolPreprocessing

import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Classical Communication Lower Bound for Bipartite NullCodeword (`BiNC`)

This module proves Section 5.4 (`p`-monotonicity and arbitrary `p ∈ (0, 1)`) and the full
distributional classical communication lower bound Theorem `thm:binc lb` (`main.tex:653-656`) of
*Quantum Communication Advantage in TFNP* (`arXiv:2411.03296`), together with its concrete
instantiation on `CodeParams` from `lem:code`.

## Main definitions

* `Papers.arxiv_2411_03296.orMask`: pointwise Boolean disjunction of two bipartite oracle halves.

## Main results

* `Papers.arxiv_2411_03296.maxSuccessProb_binc_antitone_p`: monotonicity of
  `maxSuccessProb (BiNC C) μ_p C_bits` in the bias `p ∈ [0, 1]` (`main.tex:881`).
* `Papers.arxiv_2411_03296.thm_binc_lb_explicit`: explicit quantitative `thm:binc lb` bound for
  any `(ζ, ℓ, L)` list-recoverable code and any `p ∈ (0, 1)`.
* `Papers.arxiv_2411_03296.thm_binc_lb`: Theorem `thm:binc lb` (`main.tex:653-656`) in full
  asymptotic form for arbitrary `p ∈ (0, 1)` and `L = 2^{o(n)}`.
* `Papers.arxiv_2411_03296.thm_binc_lb_codeParams`: concrete `2^{n^{0.8}}` classical lower bound
  for `BiNC` on `P.code` (`CodeParams`, `p = 2^{-6}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2411_03296

open Finset
open Cslib.Communication Cslib.Probability
open scoped BigOperators ENNReal

/-! ### 1. Monotonicity in bias `p` (Section 5.4, `main.tex:881`) -/

section BiasMonotonicity

/-- Pointwise Boolean disjunction `orMask H F i a = H i a || F i a` used to couple `μ_{p₂}` with
`μ_{p₁}` when `p₁ ≤ p₂`. -/
def orMask {m : ℕ} {Alpha : Type*} (H F : Fin m → Alpha → Bool) : Fin m → Alpha → Bool :=
  fun i a => H i a || F i a

private theorem pBiasedBit_or_bind {p₁ p₂ : ℝ} (hp₁0 : 0 ≤ p₁) (hp₁lt : p₁ < 1)
    (hp₁₂ : p₁ ≤ p₂) (hp₂1 : p₂ ≤ 1) :
    let q : ℝ := (p₂ - p₁) / (1 - p₁)
    have hq1 : q ≤ 1 := by
      dsimp only [q]
      rw [div_le_one (by linarith)]
      linarith
    (pBiasedBit p₁ hp₁lt.le).bind (fun a => (pBiasedBit q hq1).map fun b => a || b) =
      pBiasedBit p₂ hp₂1 := by
  intro q hq1
  have hq0 : 0 ≤ q := div_nonneg (by linarith) (by linarith)
  ext x
  simp only [PMF.bind_apply, PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  cases x with
  | true =>
    simp only [Bool.true_or, Bool.false_or, ↓reduceIte, Bool.true_eq_false, add_zero]
    have hsum1 : pBiasedBit q hq1 true + pBiasedBit q hq1 false = 1 := by
      simpa [Fintype.sum_bool] using (pBiasedBit q hq1).tsum_coe
    rw [hsum1, mul_one]
    have hlhs : (pBiasedBit p₁ hp₁lt.le true +
        pBiasedBit p₁ hp₁lt.le false * pBiasedBit q hq1 true).toReal =
        (pBiasedBit p₂ hp₂1 true).toReal := by
      rw [ENNReal.toReal_add (PMF.apply_ne_top _ _)
        (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)),
        ENNReal.toReal_mul, pBiasedBit_true hp₁0 hp₁lt.le, pBiasedBit_false hp₁0 hp₁lt.le,
        pBiasedBit_true hq0 hq1, pBiasedBit_true (hp₁0.trans hp₁₂) hp₂1]
      dsimp only [q]
      have h1ne : (1 - p₁ : ℝ) ≠ 0 := by linarith
      field_simp
      ring
    exact (ENNReal.toReal_eq_toReal_iff'
      (ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _,
        ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)⟩)
      (PMF.apply_ne_top _ _)).mp hlhs
  | false =>
    simp only [Bool.true_or, Bool.false_or, Bool.false_eq_true, ↓reduceIte, add_zero, zero_add,
      mul_zero]
    have hlhs : (pBiasedBit p₁ hp₁lt.le false * pBiasedBit q hq1 false).toReal =
        (pBiasedBit p₂ hp₂1 false).toReal := by
      rw [ENNReal.toReal_mul, pBiasedBit_false hp₁0 hp₁lt.le,
        pBiasedBit_false hq0 hq1, pBiasedBit_false (hp₁0.trans hp₁₂) hp₂1]
      dsimp only [q]
      have h1ne : (1 - p₁ : ℝ) ≠ 0 := by linarith
      field_simp
      ring
    exact (ENNReal.toReal_eq_toReal_iff'
      (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))
      (PMF.apply_ne_top _ _)).mp hlhs

private theorem pmf_pi_or_bind {ι : Type*} [Fintype ι]
    (μ ν : ι → PMF Bool) :
    (Cslib.Probability.PMF.pi μ).bind (fun h =>
      (Cslib.Probability.PMF.pi ν).map fun f i => h i || f i) =
    Cslib.Probability.PMF.pi fun i => (μ i).bind fun a => (ν i).map fun b => a || b := by
  classical
  ext g
  simp only [PMF.bind_apply, PMF.map_apply, Cslib.Probability.PMF.pi_apply, tsum_fintype]
  trans ∑ p : (ι → Bool) × (ι → Bool),
      if ∀ i : ι, g i = (p.1 i || p.2 i) then
        ∏ i : ι, μ i (p.1 i) * ν i (p.2 i)
      else 0
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    by_cases hc : ∀ i : ι, g i = (h i || f i)
    · have hEq : (g = fun i => h i || f i) := funext hc
      simp only [hEq, implies_true, ↓reduceIte, Finset.prod_mul_distrib]
    · have hNe : ¬(g = fun i => h i || f i) := fun he => hc (congrFun he)
      simp only [hNe, hc, ↓reduceIte, mul_zero]
  · symm
    trans ∏ i : ι, ∑ ab : Bool × Bool,
        if g i = (ab.1 || ab.2) then μ i ab.1 * ν i ab.2 else 0
    · refine Finset.prod_congr rfl fun i _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by split_ifs <;> simp
    · rw [Fintype.prod_sum]
      let e : ((ι → Bool) × (ι → Bool)) ≃ (ι → Bool × Bool) :=
        { toFun := fun hf i => (hf.1 i, hf.2 i)
          invFun := fun p => (fun i => (p i).1, fun i => (p i).2)
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun _ => rfl }
      refine (Fintype.sum_equiv e _ _ fun ⟨h, f⟩ => ?_).symm
      by_cases hc : ∀ i : ι, g i = (h i || f i)
      · simp only [hc, implies_true, ↓reduceIte]
        exact (Finset.prod_congr rfl fun i _ => by
          simp only [e, Equiv.coe_fn_mk, ↓reduceIte]).symm
      · simp only [hc, ↓reduceIte]
        push Not at hc
        obtain ⟨i₀, hi₀⟩ := hc
        exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [e, hi₀])).symm

private theorem pBiasedOracle_orMask_bind (m : ℕ) (Alpha : Type*) [Fintype Alpha]
    {p₁ p₂ : ℝ} (hp₁0 : 0 ≤ p₁) (hp₁lt : p₁ < 1)
    (hp₁₂ : p₁ ≤ p₂) (hp₂1 : p₂ ≤ 1) :
    let q : ℝ := (p₂ - p₁) / (1 - p₁)
    have hq1 : q ≤ 1 := by
      dsimp only [q]; rw [div_le_one (by linarith)]; linarith
    (pBiasedOracle m Alpha p₁ hp₁lt.le).bind (fun H =>
      (pBiasedOracle m Alpha q hq1).map fun F => orMask H F) =
    pBiasedOracle m Alpha p₂ hp₂1 := by
  classical
  intro q hq1
  let e : (Fin m → Alpha → Bool) ≃ (Fin m × Alpha → Bool) := (Equiv.curry (Fin m) Alpha Bool).symm
  have hpi : ∀ (p : ℝ) (hp : p ≤ 1),
      pBiasedOracle m Alpha p hp =
        (Cslib.Probability.PMF.pi fun _ : Fin m × Alpha => pBiasedBit p hp).map e.symm := by
    intro p hp
    ext H
    rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single (e H)]
    · simp only [Equiv.symm_apply_apply, ↓reduceIte, pBiasedOracle_apply,
        pBiasedSingleOracle_apply, PMF.pi_apply, Fintype.prod_prod_type]
      rfl
    · intro x _ hx
      have hne : H ≠ e.symm x := fun h => hx (by rw [h, Equiv.apply_symm_apply])
      simp only [hne, ↓reduceIte]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hpi p₁ hp₁lt.le, hpi q hq1, hpi p₂ hp₂1, PMF.bind_map]
  have hcomm :
      (Cslib.Probability.PMF.pi fun _ : Fin m × Alpha => pBiasedBit p₁ hp₁lt.le).bind
        (fun H => ((Cslib.Probability.PMF.pi fun _ : Fin m × Alpha => pBiasedBit q hq1).map
          e.symm).map (fun F => orMask (e.symm H) F)) =
      ((Cslib.Probability.PMF.pi fun _ : Fin m × Alpha => pBiasedBit p₁ hp₁lt.le).bind
        (fun H => (Cslib.Probability.PMF.pi fun _ : Fin m × Alpha => pBiasedBit q hq1).map
          fun F p => H p || F p)).map e.symm := by
    rw [PMF.map_bind]
    congr 1
    funext H
    rw [PMF.map_comp, PMF.map_comp]
    rfl
  dsimp only [Function.comp_def]
  rw [hcomm, pmf_pi_or_bind]
  congr 2
  funext _
  exact pBiasedBit_or_bind hp₁0 hp₁lt hp₁₂ hp₂1

/-- **Bias monotonicity for `BiNC`** (Section 5.4, `main.tex:881`): for `0 ≤ p₁ ≤ p₂ ≤ 1`,
solving `BiNC^C_n` on the `p₂`-biased distribution is no easier than on the `p₁`-biased
distribution. -/
theorem maxSuccessProb_binc_antitone_p {n : ℕ} {Alpha : Type*} [Fintype Alpha]
    [Nonempty Alpha] (C : Set (Fin n → Alpha)) {p₁ p₂ : ℝ} (hp₁0 : 0 ≤ p₁) (hp₁₂ : p₁ ≤ p₂)
    (hp₂1 : p₂ ≤ 1) (C_bits : ℕ) :
    maxSuccessProb (BipartiteNullCodewordRel C)
        (pBiasedBipartiteOracle (n / 2) (n - n / 2) Alpha p₂ hp₂1) C_bits ≤
      maxSuccessProb (BipartiteNullCodewordRel C)
        (pBiasedBipartiteOracle (n / 2) (n - n / 2) Alpha p₁ (hp₁₂.trans hp₂1)) C_bits := by
  classical
  by_cases h1 : p₁ = 1
  · have h2 : p₂ = 1 := le_antisymm hp₂1 (h1 ▸ hp₁₂)
    subst h1; subst h2; exact le_rfl
  · have hp₁lt : p₁ < 1 := lt_of_le_of_ne (hp₁₂.trans hp₂1) h1
    let q : ℝ := (p₂ - p₁) / (1 - p₁)
    have hq1 : q ≤ 1 := by dsimp only [q]; rw [div_le_one (by linarith)]; linarith
    -- Express `μ_{p₂}` as `μ_q`-mixture of `orMask`-shifted `μ_{p₁}`.
    set μ₁ := pBiasedBipartiteOracle (n / 2) (n - n / 2) Alpha p₁ hp₁lt.le
    set μ₂ := pBiasedBipartiteOracle (n / 2) (n - n / 2) Alpha p₂ hp₂1
    set μq := pBiasedBipartiteOracle (n / 2) (n - n / 2) Alpha q hq1
    have hμ₂_eq :
        μ₂ = μq.bind fun F => μ₁.map fun H => (orMask H.1 F.1, orMask H.2 F.2) := by
      simp only [μ₁, μ₂, μq, pBiasedBipartiteOracle_eq_bind]
      rw [← pBiasedOracle_orMask_bind (n / 2) Alpha hp₁0 hp₁lt hp₁₂ hp₂1,
        ← pBiasedOracle_orMask_bind (n - n / 2) Alpha hp₁0 hp₁lt hp₁₂ hp₂1]
      ext ⟨gA, gB⟩
      simp only [PMF.bind_apply, PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
      trans ∑ hA, ∑ fA, ∑ hB, ∑ fB,
          pBiasedOracle (n / 2) Alpha p₁ hp₁lt.le hA *
            ((if gA = orMask hA fA then pBiasedOracle (n / 2) Alpha q hq1 fA else 0) *
            (pBiasedOracle (n - n / 2) Alpha p₁ hp₁lt.le hB *
              if gB = orMask hB fB then pBiasedOracle (n - n / 2) Alpha q hq1 fB else 0))
      · rw [Finset.sum_eq_single gA]
        · rw [Finset.sum_eq_single gB]
          · simp only [↓reduceIte]
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun hA _ => ?_
            rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun fA _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun hB _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun fB _ => ?_
            dsimp only [q]
            by_cases hA : gA = orMask hA fA <;> by_cases hB : gB = orMask hB fB <;>
              simp only [hA, hB, ↓reduceIte]
          · intro b _ hb
            have : (gA, gB) ≠ (gA, b) := fun h => hb (congrArg Prod.snd h).symm
            simp [this]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro a _ ha
          have h0 : ∀ b, (gA, gB) ≠ (a, b) := fun b h => ha (congrArg Prod.fst h).symm
          simp [h0]
        · intro h; exact absurd (Finset.mem_univ _) h
      · trans ∑ fA, ∑ fB, ∑ hA, ∑ hB,
            pBiasedOracle (n / 2) Alpha q hq1 fA *
              (pBiasedOracle (n - n / 2) Alpha q hq1 fB *
              (pBiasedOracle (n / 2) Alpha p₁ hp₁lt.le hA *
                (pBiasedOracle (n - n / 2) Alpha p₁ hp₁lt.le hB *
                  if (gA, gB) = (orMask hA fA, orMask hB fB) then 1 else 0)))
        · trans ∑ fA, ∑ hA, ∑ fB, ∑ hB,
              pBiasedOracle (n / 2) Alpha q hq1 fA *
                (pBiasedOracle (n - n / 2) Alpha q hq1 fB *
                (pBiasedOracle (n / 2) Alpha p₁ hp₁lt.le hA *
                  (pBiasedOracle (n - n / 2) Alpha p₁ hp₁lt.le hB *
                    if (gA, gB) = (orMask hA fA, orMask hB fB) then 1 else 0)))
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun fA _ => Finset.sum_congr rfl fun hA _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun fB _ => Finset.sum_congr rfl fun hB _ => ?_
            by_cases h1 : gA = orMask hA fA <;> by_cases h2 : gB = orMask hB fB <;>
              simp [h1, h2, Prod.mk.injEq]
            ring
          · refine Finset.sum_congr rfl fun fA _ => ?_
            rw [Finset.sum_comm]
        · symm
          refine Finset.sum_congr rfl fun fA _ => Finset.sum_congr rfl fun fB _ => ?_
          refine Eq.trans
            (congrArg (· * _)
              (a₂ := pBiasedOracle (n / 2) Alpha q hq1 fA *
                pBiasedOracle (n - n / 2) Alpha q hq1 fB) ?_) ?_
          · rw [Finset.sum_eq_single fA]
            · rw [Finset.sum_eq_single fB]
              · simp
              · intro b _ hb
                have : (fA, fB) ≠ (fA, b) := fun h => hb (congrArg Prod.snd h).symm
                simp [this]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro a _ ha
              have h0 : ∀ b, (fA, fB) ≠ (a, b) := fun b h => ha (congrArg Prod.fst h).symm
              simp [h0]
            · intro h; exact absurd (Finset.mem_univ _) h
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun hA _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun hB _ => ?_
            by_cases hEq : (gA, gB) = (orMask hA fA, orMask hB fB)
            · simp only [hEq, ↓reduceIte]
              refine Eq.trans
                (congrArg ((pBiasedOracle (n / 2) Alpha q hq1 fA *
                  pBiasedOracle (n - n / 2) Alpha q hq1 fB) * ·)
                  (a₂ := pBiasedOracle (n / 2) Alpha p₁ hp₁lt.le hA *
                    pBiasedOracle (n - n / 2) Alpha p₁ hp₁lt.le hB) ?_) (by ring)
              rw [Finset.sum_eq_single hA]
              · rw [Finset.sum_eq_single hB]
                · simp
                · intro b _ hb
                  have : (hA, hB) ≠ (hA, b) := fun h => hb (congrArg Prod.snd h).symm
                  simp [this]
                · intro h; exact absurd (Finset.mem_univ _) h
              · intro a _ ha
                have h0 : ∀ b, (hA, hB) ≠ (a, b) := fun b h => ha (congrArg Prod.fst h).symm
                simp [h0]
              · intro h; exact absurd (Finset.mem_univ _) h
            · simp only [hEq, ↓reduceIte, mul_zero]
    -- Apply `maxSuccessProb_le_iff` and average over `F ~ μq`.
    rw [maxSuccessProb_le_iff]
    intro proto hdepth
    set M := maxSuccessProb (BipartiteNullCodewordRel C) μ₁ C_bits
    have hdet_le : ∀ F : (Fin (n / 2) → Alpha → Bool) × (Fin (n - n / 2) → Alpha → Bool),
        detDistributionalSuccess
          (proto.comap (fun HA => orMask HA F.1) (fun HB => orMask HB F.2)) μ₁
          (BipartiteNullCodewordRel C) ≤ M := fun F =>
      (maxSuccessProb_le_iff.mp le_rfl) _ (by simpa [Protocol.depth_comap] using hdepth)
    have hmono_rel :
        ∀ (F H : (Fin (n / 2) → Alpha → Bool) × (Fin (n - n / 2) → Alpha → Bool))
          (c : Fin n → Alpha),
          BipartiteNullCodewordRel C (orMask H.1 F.1) (orMask H.2 F.2) c →
            BipartiteNullCodewordRel C H.1 H.2 c := by
      intro F H c hrel
      rw [bipartiteNullCodewordRel_iff] at hrel ⊢
      refine ⟨hrel.1, fun i => ?_, fun j => ?_⟩
      · have h := hrel.2.1 i
        simp only [orMask, Bool.or_eq_false_iff] at h
        exact h.1
      · have h := hrel.2.2 j
        simp only [orMask, Bool.or_eq_false_iff] at h
        exact h.1
    rw [detDistributionalSuccess_eq, hμ₂_eq, PMF.toOuterMeasure_bind_apply, tsum_fintype,
      ENNReal.toReal_sum (fun F _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
        (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _))]
    calc ∑ F, (μq F * (μ₁.map fun H => (orMask H.1 F.1, orMask H.2 F.2)).toOuterMeasure
            {xy | BipartiteNullCodewordRel C xy.1 xy.2 (proto.run xy.1 xy.2)}).toReal
        ≤ ∑ F, (μq F).toReal * M := by
          refine Finset.sum_le_sum fun F _ => ?_
          rw [ENNReal.toReal_mul, PMF.toOuterMeasure_map_apply]
          refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          refine (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
            (MeasureTheory.measure_mono fun H hH => ?_)).trans (hdet_le F)
          simpa [Protocol.run_comap] using hmono_rel F H _ hH
      _ = (∑ F, (μq F).toReal) * M := (Finset.sum_mul _ _ _).symm
      _ = M := by rw [Cslib.Probability.PMF.sum_toReal, one_mul]

end BiasMonotonicity

/-! ### 2. Full classical lower bound for `BiNC` (`thm:binc lb`, `main.tex:653-656`) -/

section BiNCLowerBound

/-- **Explicit quantitative `thm:binc lb`** (`main.tex:653-656`): for any `(ζ, ℓ, L)`
list-recoverable code `C ⊆ Alpha^n` with `n ≥ 20`, `0 < ζ ≤ 0.4`, any bias `p ∈ (0, 1]`, any error
tolerance `ε > 0`, and any communication budget `C_bits` such that setting
`k := max 1 ⌈-log₂ p⌉₊` and `B := ⌈((3 + 2 / ln 2) / (1 - γ_k)) * C_bits / ε⌉₊` satisfies
`⌈(B + 1 / ln 2) / ε⌉₊ ≤ ℓ`, every public-coin two-way protocol of depth at most `C_bits` solves
`BiNC^C_n` on the `p`-biased distribution with probability at most
`2 * ε + (L + 1) * 2^{-(2^{-k} / 2) * ⌊n / 20⌋}`. -/
theorem thm_binc_lb_explicit {n ℓ L : ℕ} {Alpha : Type*} [Fintype Alpha] [DecidableEq Alpha]
    [Nonempty Alpha] {C : Finset (Fin n → Alpha)} {ζ p ε : ℝ}
    (hn : 20 ≤ n) (hζ0 : 0 < ζ) (hζ : ζ ≤ 0.4) (hp0 : 0 < p) (hp1 : p ≤ 1) (hε : 0 < ε)
    (hLR : IsListRecoverableCode (C : Set (Fin n → Alpha)) ζ ℓ L)
    {C_bits : ℕ}
    (hcost :
      let k : ℕ := max 1 ⌈-Real.logb 2 p⌉₊
      let B : ℕ := ⌈(((3 + 2 / Real.log 2) / (1 - gammaK k)) * (C_bits : ℝ)) / ε⌉₊
      ⌈((B : ℝ) + 1 / Real.log 2) / ε⌉₊ ≤ ℓ) :
    let k : ℕ := max 1 ⌈-Real.logb 2 p⌉₊
    maxSuccessProb (BipartiteNullCodewordRel (C : Set (Fin n → Alpha)))
        (pBiasedBipartiteOracle (n / 2) (n - n / 2) Alpha p hp1) C_bits ≤
      2 * ε + ((L + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-((2 : ℝ) ^ (-(k : ℝ)) / 2) * ((n / 20 : ℕ) : ℝ)) := by
  classical
  intro k
  have hk : 1 ≤ k := le_max_left _ _
  have h2k_pos : (0 : ℝ) < ((2 : ℝ) ^ k)⁻¹ := by positivity
  have h2k_le_p : ((2 : ℝ) ^ k)⁻¹ ≤ p := by
    have hceil : -Real.logb 2 p ≤ (k : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 ⌈-Real.logb 2 p⌉₊)
    have hpow : (2 : ℝ) ^ (-(k : ℝ)) ≤ p := by
      calc (2 : ℝ) ^ (-(k : ℝ))
          ≤ (2 : ℝ) ^ (Real.logb 2 p) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = p := Real.rpow_logb (by norm_num) (by norm_num) hp0
    rwa [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast] at hpow
  have hmono := maxSuccessProb_binc_antitone_p (C : Set (Fin n → Alpha))
    h2k_pos.le h2k_le_p hp1 C_bits
  refine hmono.trans ?_
  rw [maxSuccessProb_le_iff]
  intro proto hdepth
  set ιA := Fin (n / 2) × Alpha × Fin k
  set ιB := Fin (n - n / 2) × Alpha × Fin k
  let proto' : Protocol (ιA → Bool) (ιB → Bool) (Fin n → Alpha) :=
    proto.comap andKOracle andKOracle
  have hdepth' : proto'.depth ≤ C_bits := by simpa [proto', Protocol.depth_comap] using hdepth
  set N := Fintype.card ιA + Fintype.card ιB
  have h2N : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  have hdet_eq :
      detDistributionalSuccess proto
          (pBiasedBipartiteOracle (n / 2) (n - n / 2) Alpha ((2 : ℝ) ^ k)⁻¹ (h2k_le_p.trans hp1))
          (BipartiteNullCodewordRel (C : Set (Fin n → Alpha))) =
        ((Finset.univ.filter fun xy : (ιA → Bool) × (ιB → Bool) =>
            BipartiteNullCodewordRel (C : Set (Fin n → Alpha))
              (andKOracle xy.1) (andKOracle xy.2) (proto'.run xy.1 xy.2)).card : ℝ) /
          (2 : ℝ) ^ N := by
    have hmap := map_andKOracle_bipartite_uniform (n / 2) (n - n / 2) k Alpha
    simp only [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast] at hmap
    rw [detDistributionalSuccess_eq, ← hmap, PMF.toOuterMeasure_map_apply]
    set S : Finset ((ιA → Bool) × (ιB → Bool)) :=
      Finset.univ.filter fun xy =>
        BipartiteNullCodewordRel (C : Set (Fin n → Alpha))
          (andKOracle xy.1) (andKOracle xy.2) (proto'.run xy.1 xy.2)
    have hpre :
        (fun xy : (ιA → Bool) × (ιB → Bool) => (andKOracle xy.1, andKOracle xy.2)) ⁻¹'
          {h | BipartiteNullCodewordRel (C : Set (Fin n → Alpha)) h.1 h.2 (proto.run h.1 h.2)} =
        (S : Set ((ιA → Bool) × (ιB → Bool))) := by
      ext xy
      simp [S, proto', Protocol.run_comap]
    rw [hpre, PMF.toOuterMeasure_apply_finset]
    simp only [PMF.uniformOfFintype_apply, Finset.sum_const, nsmul_eq_mul,
      ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv]
    have hcard : (Fintype.card ((ιA → Bool) × (ιB → Bool)) : ℝ) = (2 : ℝ) ^ N := by
      simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, N, pow_add]
      push_cast; ring
    rw [hcard, div_eq_mul_inv]
  rw [hdet_eq]
  -- Apply `protocol_preprocessing` with `γ = gammaK k` and `ε`.
  obtain ⟨T', hK', hmax', herr'⟩ :=
    protocol_preprocessing proto' (gammaK_nonneg hk) (gammaK_lt_one hk) hε
  set B_proto' : ℕ :=
    ⌈(((3 + 2 / Real.log 2) / (1 - gammaK k)) * (proto'.depth : ℝ)) / ε⌉₊
  set B_C : ℕ :=
    ⌈(((3 + 2 / Real.log 2) / (1 - gammaK k)) * (C_bits : ℝ)) / ε⌉₊
  have hB_le : B_proto' ≤ B_C := by
    refine Nat.ceil_mono ?_
    have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have h1γ : 0 < 1 - gammaK k := by linarith [gammaK_lt_one hk]
    have hdepR : (proto'.depth : ℝ) ≤ (C_bits : ℝ) := Nat.cast_le.mpr hdepth'
    gcongr
  have hcost_T' : ⌈((T'.toVarProtocol.maxCost : ℝ) + 1 / Real.log 2) / ε⌉₊ ≤ ℓ := by
    refine (Nat.ceil_mono ?_).trans hcost
    have hleR : (T'.toVarProtocol.maxCost : ℝ) ≤ (B_C : ℝ) :=
      Nat.cast_le.mpr (hmax'.trans hB_le)
    gcongr
  have hsub := subcubeLike_andK_binc_success_le hk hn hζ0 hζ hLR T' hK' hε hcost_T'
  -- Union bound: `proto'` succeeds → either `T' ≠ proto'` (prob ≤ ε) or `T'` succeeds.
  have hcard_split :
      ((Finset.univ.filter fun xy : (ιA → Bool) × (ιB → Bool) =>
          BipartiteNullCodewordRel (C : Set (Fin n → Alpha))
            (andKOracle xy.1) (andKOracle xy.2) (proto'.run xy.1 xy.2)).card : ℝ) ≤
        ((Finset.univ.filter fun xy : (ιA → Bool) × (ιB → Bool) =>
            T'.run xy.1 xy.2 ≠ some (proto'.run xy.1 xy.2)).card : ℝ) +
        ((Finset.univ.filter fun xy : (ιA → Bool) × (ιB → Bool) =>
            ∃ c, T'.run xy.1 xy.2 = some c ∧
              BipartiteNullCodewordRel (C : Set (Fin n → Alpha))
                (andKOracle xy.1) (andKOracle xy.2) c).card : ℝ) := by
    have hsub_fin :
        (Finset.univ.filter fun xy : (ιA → Bool) × (ιB → Bool) =>
            BipartiteNullCodewordRel (C : Set (Fin n → Alpha))
              (andKOracle xy.1) (andKOracle xy.2) (proto'.run xy.1 xy.2)) ⊆
          (Finset.univ.filter fun xy : (ιA → Bool) × (ιB → Bool) =>
              T'.run xy.1 xy.2 ≠ some (proto'.run xy.1 xy.2)) ∪
          (Finset.univ.filter fun xy : (ιA → Bool) × (ιB → Bool) =>
              ∃ c, T'.run xy.1 xy.2 = some c ∧
                BipartiteNullCodewordRel (C : Set (Fin n → Alpha))
                  (andKOracle xy.1) (andKOracle xy.2) c) := by
      intro xy hxy
      have hrel := (Finset.mem_filter.mp hxy).2
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      by_cases heq : T'.run xy.1 xy.2 = some (proto'.run xy.1 xy.2)
      · right; exact ⟨Finset.mem_univ _, proto'.run xy.1 xy.2, heq, hrel⟩
      · left; exact ⟨Finset.mem_univ _, heq⟩
    exact_mod_cast (Finset.card_le_card hsub_fin).trans (Finset.card_union_le _ _)
  have hdiv := div_le_div_of_nonneg_right hcard_split h2N.le
  rw [add_div] at hdiv
  have hsub' :
      ((Finset.univ.filter fun xy : (ιA → Bool) × (ιB → Bool) =>
        ∃ c, T'.run xy.1 xy.2 = some c ∧
          BipartiteNullCodewordRel (C : Set (Fin n → Alpha))
            (andKOracle xy.1) (andKOracle xy.2) c).card : ℝ) / (2 : ℝ) ^ N ≤
        ε + ((L + 1 : ℕ) : ℝ) *
          (2 : ℝ) ^ (-((2 : ℝ) ^ (-(k : ℝ)) / 2) * ((n / 20 : ℕ) : ℝ)) := by
    refine le_trans (le_of_eq ?_) hsub
    exact congrArg (fun s : Finset ((ιA → Bool) × (ιB → Bool)) => (s.card : ℝ) / (2 : ℝ) ^ N)
      (by ext xy; simp)
  linarith

/-- **Theorem `thm:binc lb`** (`main.tex:653-656`): for any constant `p ∈ (0, 1)` and any target
success threshold `ε ∈ (0, 1)`, there exists an explicit positive constant `c(p, ε) > 0` such that
for every `(ζ, ℓ, L)` list-recoverable code `C ⊆ Alpha^n` with `n ≥ 20`, `0 < ζ ≤ 0.4`, and
`L` sufficiently small relative to `2^{(2^{-k}/2) ⌊n/20⌋}`, every public-coin two-way protocol of
cost `C_bits ≤ c(p, ε) * ℓ - 1` solves `BiNC^C_n` on the `p`-biased distribution with probability
at most `ε`. -/
theorem thm_binc_lb {p ε : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hε : 0 < ε) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ {n ℓ L : ℕ} {Alpha : Type*} [Fintype Alpha] [DecidableEq Alpha] [Nonempty Alpha]
        (C : Finset (Fin n → Alpha)) {ζ : ℝ},
        20 ≤ n → 0 < ζ → ζ ≤ 0.4 →
        IsListRecoverableCode (C : Set (Fin n → Alpha)) ζ ℓ L →
        ∀ C_bits : ℕ,
          (C_bits : ℝ) + 1 ≤ c₁ * (ℓ : ℝ) →
          ((L + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(c₂ * ((n / 20 : ℕ) : ℝ))) ≤ ε / 3 →
          maxSuccessProb (BipartiteNullCodewordRel (C : Set (Fin n → Alpha)))
              (pBiasedBipartiteOracle (n / 2) (n - n / 2) Alpha p hp1) C_bits ≤ ε := by
  set k : ℕ := max 1 ⌈-Real.logb 2 p⌉₊
  have hk : 1 ≤ k := le_max_left _ _
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1γ : 0 < 1 - gammaK k := by linarith [gammaK_lt_one hk]
  set δ : ℝ := ε / 3
  have hδ : 0 < δ := by positivity
  set K₀ : ℝ := (3 + 2 / Real.log 2) / (1 - gammaK k)
  have hK₀ : 0 < K₀ := by positivity
  set A : ℝ := (K₀ / δ + 1 / Real.log 2 + 1) / δ + 1
  have hA : 0 < A := by positivity
  refine ⟨1 / A, (2 : ℝ) ^ (-(k : ℝ)) / 2, by positivity, by positivity,
    fun {n ℓ L Alpha} _ _ _ C {ζ} hn hζ0 hζ hLR C_bits hC hL => ?_⟩
  have hcost :
      let B : ℕ := ⌈(K₀ * (C_bits : ℝ)) / δ⌉₊
      ⌈((B : ℝ) + 1 / Real.log 2) / δ⌉₊ ≤ ℓ := by
    intro B
    refine Nat.ceil_le.mpr ?_
    have hB_le : (B : ℝ) ≤ (K₀ * (C_bits : ℝ)) / δ + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hA_mul : A * ((C_bits : ℝ) + 1) ≤ (ℓ : ℝ) := by
      have := mul_le_mul_of_nonneg_left hC hA.le
      have hcancel : A * (1 / A * (ℓ : ℝ)) = (ℓ : ℝ) := by field_simp
      linarith
    have h1 : ((B : ℝ) + 1 / Real.log 2) / δ ≤
        ((K₀ / δ) * (C_bits : ℝ) + 1 + 1 / Real.log 2) / δ := by
      refine div_le_div_of_nonneg_right ?_ hδ.le
      have : (K₀ * (C_bits : ℝ)) / δ = (K₀ / δ) * (C_bits : ℝ) := by ring
      linarith
    have h2 : ((K₀ / δ) * (C_bits : ℝ) + 1 + 1 / Real.log 2) / δ ≤
        ((K₀ / δ + 1 / Real.log 2 + 1) / δ) * ((C_bits : ℝ) + 1) := by
      have hC0 : (0 : ℝ) ≤ (C_bits : ℝ) := Nat.cast_nonneg _
      have hnum : (K₀ / δ) * (C_bits : ℝ) + 1 + 1 / Real.log 2 ≤
          (K₀ / δ + 1 / Real.log 2 + 1) * ((C_bits : ℝ) + 1) := by
        nlinarith [div_nonneg hK₀.le hδ.le, div_nonneg zero_le_one hlog2.le]
      calc ((K₀ / δ) * (C_bits : ℝ) + 1 + 1 / Real.log 2) / δ
          ≤ ((K₀ / δ + 1 / Real.log 2 + 1) * ((C_bits : ℝ) + 1)) / δ :=
            div_le_div_of_nonneg_right hnum hδ.le
        _ = ((K₀ / δ + 1 / Real.log 2 + 1) / δ) * ((C_bits : ℝ) + 1) := by ring
    have h3 : ((K₀ / δ + 1 / Real.log 2 + 1) / δ) * ((C_bits : ℝ) + 1) ≤
        A * ((C_bits : ℝ) + 1) := by
      have hC1 : (0 : ℝ) ≤ (C_bits : ℝ) + 1 := by positivity
      exact mul_le_mul_of_nonneg_right (by dsimp only [A]; linarith) hC1
    linarith
  have hmain := thm_binc_lb_explicit hn hζ0 hζ hp0 hp1 hδ hLR hcost
  dsimp only at hmain
  have h2δ : 2 * δ + ε / 3 = ε := by dsimp only [δ]; ring
  have hneg : -((2 : ℝ) ^ (-(k : ℝ)) / 2) * ((n / 20 : ℕ) : ℝ) =
      -(((2 : ℝ) ^ (-(k : ℝ)) / 2) * ((n / 20 : ℕ) : ℝ)) := by ring
  rw [hneg] at hmain
  linarith

/-- **Concrete instantiation of `thm:binc lb` on `CodeParams` (`p = 2^{-6}`)** (used in Section 6
for `T-BiNC`, `main.tex:1038`): for all `P : CodeParams` with `P.t ≥ 2000` and every communication
budget `C_bits` with `(C_bits : ℝ) ≤ (2 : ℝ) ^ ((P.n : ℝ) ^ (0.8 : ℝ)) / 10 ^ 7`,
`maxSuccessProb (BiNC P.code) μ_{2^{-6}} C_bits ≤ 2 / 3`. -/
theorem thm_binc_lb_codeParams (P : CodeParams) (ht : 2000 ≤ P.t) {C_bits : ℕ}
    (hC : (C_bits : ℝ) ≤ (2 : ℝ) ^ ((P.n : ℝ) ^ (0.8 : ℝ)) / (10 : ℝ) ^ 7) :
    maxSuccessProb (BipartiteNullCodewordRel (P.code : Set (Fin P.n → P.Alphabet)))
        (pBiasedBipartiteOracle (P.n / 2) (P.n - P.n / 2) P.Alphabet ((2 : ℝ) ^ (6 : ℕ))⁻¹
          (by norm_num)) C_bits ≤ 2 / 3 := by
  classical
  set nR : ℝ := (P.n : ℝ)
  have ht200 : 200 ≤ P.t := by omega
  have h2t_ge : (2 : ℝ) ^ (200 : ℕ) ≤ (2 : ℝ) ^ P.t :=
    pow_le_pow_right₀ (by norm_num) ht200
  have hn_large : (10 : ℝ) ^ 50 ≤ nR := by
    have h2 : (10 : ℝ) ^ 50 + 1 ≤ (2 : ℝ) ^ (200 : ℕ) := by norm_num
    have h1 : (2 : ℝ) ^ P.t - 1 = nR := by
      dsimp only [nR]
      rw [CodeParams.n_eq]
      rw [Nat.cast_sub (Nat.one_le_pow _ _ (by norm_num))]
      simp
    linarith
  have hn20 : 20 ≤ P.n := by
    have : (20 : ℝ) ≤ (P.n : ℝ) := by linarith
    exact_mod_cast this
  let Cfin : Finset (Fin P.n → P.Alphabet) := Finset.univ.filter fun c => c ∈ P.code
  have hCcoe : (Cfin : Set (Fin P.n → P.Alphabet)) = (P.code : Set (Fin P.n → P.Alphabet)) := by
    ext c; simp [Cfin]
  have hLR : IsListRecoverableCode (Cfin : Set (Fin P.n → P.Alphabet))
      (0.4 : ℝ) ⌊(2 : ℝ) ^ (nR ^ (0.8 : ℝ))⌋₊ ⌊(2 : ℝ) ^ (nR ^ (0.9 : ℝ))⌋₊ := by
    rw [hCcoe]; exact code_list_recoverable P ht
  -- Note `max 1 ⌈-log₂(2^{-6})⌉₊ = 6`.
  have hk_eq : max 1 ⌈-Real.logb 2 (((2 : ℝ) ^ (6 : ℕ))⁻¹)⌉₊ = 6 := by
    have hlog : -Real.logb 2 (((2 : ℝ) ^ (6 : ℕ))⁻¹) = 6 := by
      rw [Real.logb_inv, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
      norm_num
    rw [hlog]
    norm_num
  have hlog2_gt : (0.69 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlog2_pos : (0 : ℝ) < Real.log 2 := by linarith
  have h1γ6 : 1 - gammaK 6 = 1 / 768 := by rw [gammaK_eq]; norm_num
  have hcost :
      let k : ℕ := max 1 ⌈-Real.logb 2 (((2 : ℝ) ^ (6 : ℕ))⁻¹)⌉₊
      let B : ℕ := ⌈(((3 + 2 / Real.log 2) / (1 - gammaK k)) * (C_bits : ℝ)) / (1 / 6)⌉₊
      ⌈((B : ℝ) + 1 / Real.log 2) / (1 / 6)⌉₊ ≤ ⌊(2 : ℝ) ^ (nR ^ (0.8 : ℝ))⌋₊ := by
    intro k B
    have hk6 : k = 6 := hk_eq
    refine Nat.ceil_le.mpr ?_
    have hB_le : (B : ℝ) ≤
      (((3 + 2 / Real.log 2) / (1 - gammaK 6)) * (C_bits : ℝ)) / (1 / 6) + 1 := by
      rw [← hk6]
      have h1γ : 0 < 1 - gammaK k := by rw [hk6, h1γ6]; norm_num
      exact (Nat.ceil_lt_add_one (by positivity)).le
    have h3log : 3 + 2 / Real.log 2 ≤ 6 := by
      have : 2 / Real.log 2 ≤ 3 := by rw [div_le_iff₀ hlog2_pos]; linarith
      linarith
    have hinvlog : 1 / Real.log 2 ≤ 2 := by rw [div_le_iff₀ hlog2_pos]; linarith
    have hC_bound : ((B : ℝ) + 1 / Real.log 2) / (1 / 6) ≤ 166000 * (C_bits : ℝ) + 18 := by
      rw [h1γ6] at hB_le
      have hC0 : (0 : ℝ) ≤ (C_bits : ℝ) := Nat.cast_nonneg _
      nlinarith
    have h2pow_big : (10 : ℝ) ^ 10 ≤ (2 : ℝ) ^ (nR ^ (0.8 : ℝ)) := by
      have h08 : (10 : ℝ) ^ 40 ≤ nR ^ (0.8 : ℝ) := by
        calc (10 : ℝ) ^ 40 = ((10 : ℝ) ^ 50) ^ (0.8 : ℝ) := by
              rw [← Real.rpow_natCast (10 : ℝ) 50, ← Real.rpow_mul (by norm_num)]
              norm_num
          _ ≤ nR ^ (0.8 : ℝ) := Real.rpow_le_rpow (by positivity) hn_large (by norm_num)
      calc (10 : ℝ) ^ 10 ≤ (2 : ℝ) ^ (40 : ℝ) := by norm_num
        _ ≤ (2 : ℝ) ^ (nR ^ (0.8 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hfl_ge : (2 : ℝ) ^ (nR ^ (0.8 : ℝ)) - 1 ≤ (⌊(2 : ℝ) ^ (nR ^ (0.8 : ℝ))⌋₊ : ℝ) := by
      linarith [Nat.lt_floor_add_one ((2 : ℝ) ^ (nR ^ (0.8 : ℝ)))]
    linarith
  have hmain := thm_binc_lb_explicit hn20 (by norm_num) le_rfl (by norm_num) (by norm_num)
    (show (0 : ℝ) < 1 / 6 by norm_num) hLR hcost
  rw [hCcoe, hk_eq] at hmain
  -- Show `(⌊2^{n^{0.9}}⌋₊ + 1) * 2^{-(2^{-6}/2) * ⌊n/20⌋} ≤ 1 / 3`.
  have htail :
      ((⌊(2 : ℝ) ^ (nR ^ (0.9 : ℝ))⌋₊ + 1 : ℕ) : ℝ) *
        (2 : ℝ) ^ (-((2 : ℝ) ^ (-(6 : ℝ)) / 2) * ((P.n / 20 : ℕ) : ℝ)) ≤ 1 / 3 := by
    have hL_le : ((⌊(2 : ℝ) ^ (nR ^ (0.9 : ℝ))⌋₊ + 1 : ℕ) : ℝ) ≤
        2 * (2 : ℝ) ^ (nR ^ (0.9 : ℝ)) := by
      have h1 : (⌊(2 : ℝ) ^ (nR ^ (0.9 : ℝ))⌋₊ : ℝ) ≤ (2 : ℝ) ^ (nR ^ (0.9 : ℝ)) :=
        Nat.floor_le (by positivity)
      have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (nR ^ (0.9 : ℝ)) :=
        Real.one_le_rpow (by norm_num) (by positivity)
      push_cast; linarith
    have hdiv20 : nR / 20 - 1 ≤ ((P.n / 20 : ℕ) : ℝ) := by
      have h1 : P.n < 20 * (P.n / 20 + 1) := by omega
      have h2 : (P.n : ℝ) < 20 * (((P.n / 20 : ℕ) : ℝ) + 1) := by exact_mod_cast h1
      linarith
    have hn09_le : nR ^ (0.9 : ℝ) ≤ nR / 10000 := by
      have h01 : (10000 : ℝ) ≤ nR ^ (0.1 : ℝ) := by
        calc (10000 : ℝ) = (10 : ℝ) ^ (4 : ℝ) := by norm_num
          _ ≤ ((10 : ℝ) ^ 50) ^ (0.1 : ℝ) := by
              rw [← Real.rpow_natCast (10 : ℝ) 50, ← Real.rpow_mul (by norm_num)]
              exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ ≤ nR ^ (0.1 : ℝ) := Real.rpow_le_rpow (by positivity) hn_large (by norm_num)
      have hmul : nR ^ (0.9 : ℝ) * 10000 ≤ nR := by
        calc nR ^ (0.9 : ℝ) * 10000 ≤ nR ^ (0.9 : ℝ) * nR ^ (0.1 : ℝ) :=
              mul_le_mul_of_nonneg_left h01 (by positivity)
          _ = nR ^ ((0.9 : ℝ) + 0.1) := (Real.rpow_add (by linarith) _ _).symm
          _ = nR := by norm_num
      linarith
    have hexp_le :
        1 + nR ^ (0.9 : ℝ) + -((2 : ℝ) ^ (-(6 : ℝ)) / 2) * ((P.n / 20 : ℕ) : ℝ) ≤ -2 := by
      have h26 : (2 : ℝ) ^ (-(6 : ℝ)) / 2 = 1 / 128 := by norm_num
      rw [h26]
      linarith
    calc ((⌊(2 : ℝ) ^ (nR ^ (0.9 : ℝ))⌋₊ + 1 : ℕ) : ℝ) *
          (2 : ℝ) ^ (-((2 : ℝ) ^ (-(6 : ℝ)) / 2) * ((P.n / 20 : ℕ) : ℝ))
        ≤ (2 * (2 : ℝ) ^ (nR ^ (0.9 : ℝ))) *
          (2 : ℝ) ^ (-((2 : ℝ) ^ (-(6 : ℝ)) / 2) * ((P.n / 20 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right hL_le (by positivity)
      _ = (2 : ℝ) ^ (1 + nR ^ (0.9 : ℝ) +
            -((2 : ℝ) ^ (-(6 : ℝ)) / 2) * ((P.n / 20 : ℕ) : ℝ)) := by
          rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2),
            Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
      _ ≤ (2 : ℝ) ^ (-(2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
      _ ≤ 1 / 3 := by norm_num
  linarith

end BiNCLowerBound

end Papers.arxiv_2411_03296
