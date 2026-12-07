module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco N. F. Q. Simoes, Mehdi Dastani,
   Thijs van Ommen, "Fundamental Properties of Causal Entropy and Information Gain",
   arXiv:2402.01341 (v2), https://arxiv.org/abs/2402.01341. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_01341.BitEntropy
public import Papers.arxiv_2402_01341.DiscreteSCM

/-!
# Causal Entropy, Conditional Causal Entropy, and Chain Rules

Formalization of `lemma:atomic-vs-stochastic`, causal entropy (`H_c`), conditional causal entropy,
single-expectation and covariate-specific entropy characterizations, upper and lower bounds, the
independence bound (with the sharp conditional-independence equality characterization), and binary
and $n$-variable chain rules (Sections 2.2, 3, and Appendices B--C of `arXiv:2402.01341v2`).

## Main declarations
- `Papers.arxiv_2402_01341.DiscreteSCM.atomicIntervene_eq_fiberCond_stochasticIntervene`
- `Papers.arxiv_2402_01341.causalEntropy`
- `Papers.arxiv_2402_01341.atomicCondCausalEntropy`
- `Papers.arxiv_2402_01341.condCausalEntropy`
- `Papers.arxiv_2402_01341.causalEntropy_eq_single_expectation`
- `Papers.arxiv_2402_01341.causalEntropy_eq_bitCondEntropy`
- `Papers.arxiv_2402_01341.causalEntropy_nonneg`
- `Papers.arxiv_2402_01341.causalEntropy_le_stochasticIntervene`
- `Papers.arxiv_2402_01341.causalEntropy_pi_le_sum`
- `Papers.arxiv_2402_01341.causalEntropy_pi_eq_sum_iff`
- `Papers.arxiv_2402_01341.condCausalEntropy_eq_bitCondEntropy`
- `Papers.arxiv_2402_01341.condCausalEntropy_le_causalEntropy`
- `Papers.arxiv_2402_01341.causalEntropy_prod_eq`
- `Papers.arxiv_2402_01341.causalEntropy_pi_fin_eq`

## Source correspondence
`clear24_article.tex` (`arXiv:2402.01341v2`):
- `lemma:atomic-vs-stochastic` (L883):
  `DiscreteSCM.atomicIntervene_eq_fiberCond_stochasticIntervene`.
- Definition of Causal Entropy (L249): `causalEntropy`.
- `prop:cH-single-E` (L368, L996): `causalEntropy_eq_single_expectation`.
- `prop:Hc-as-E-cov-eff` (L385, L1012): `causalEntropy_eq_bitCondEntropy`.
- `prop:hc-nonnegative` (L416, L1026): `causalEntropy_nonneg`.
- `cor:Hc-lessthan-stochH` (L435, L1085): `causalEntropy_le_stochasticIntervene`.
- `prop:ind-bound` (L446, L1091): `causalEntropy_pi_le_sum` and sharp characterization
  `causalEntropy_pi_eq_sum_iff`.
- `def:cond-hc` (L466): `atomicCondCausalEntropy`, `condCausalEntropy`.
- `prop:cond-hc-as-cond-entr` (L493, L1104): `condCausalEntropy_eq_bitCondEntropy`.
- `prop:cond-reduces-hc` (L502, L1119): `condCausalEntropy_le_causalEntropy`.
- `prop:hc-2-var-chain-rule` (L511, L1133): `causalEntropy_prod_eq`.
- `prop:chain-rule-hc` (L521, L1146): `causalEntropy_pi_fin_eq`.

## Formalization Notes
- `prop:ind-bound` (L453): Equality holds if and only if the components `Y i` are mutually
  independent under `do(X = x)` for every `x` in the support of `q` (equivalently conditionally
  independent given `X` under `do(X = X')`), rather than unconditionally independent; see
  `README.md#formalization-notes` and `causalEntropy_pi_eq_sum_iff`.
-/

namespace Papers.arxiv_2402_01341

open Function MeasureTheory ProbabilityTheory InformationTheory
open scoped BigOperators ENNReal NNReal

section CausalEntropy

universe u v

variable {V : Type u} [Fintype V] {α : V → Type v} [∀ v, Fintype (α v)]
  {β : V → Type v} [∀ v, Fintype (β v)]

@[expose] public section

/-- `lemma:atomic-vs-stochastic`: For any observable `g : (∀ v, α v) → γ` and any `x` in the
support of the intervention protocol `q : PMF (α X)`, the post-atomic-intervention distribution of
`g` under `do(X = x)` equals the conditional distribution of `g` given `X = x` under the
stochastic intervention `do(X = X')` (`X' ~ q`). -/
theorem DiscreteSCM.atomicIntervene_eq_fiberCond_stochasticIntervene
    (scm : DiscreteSCM V α β) (X : V) (q : PMF (α X)) {γ : Type*} (g : (∀ v, α v) → γ)
    (x : α X) (hx : q x ≠ 0) :
    (scm.atomicIntervene X x).entailedMapPMF g =
      ((scm.stochasticIntervene X q).entailedJointPMF.fiberCond (fun ω ↦ ω X) x
        (by
          change ((scm.stochasticIntervene X q).entailedVarPMF X) x ≠ 0
          rwa [scm.stochasticIntervene_var_self])).map g := by
  classical
  ext y
  rw [PMF.map_apply, tsum_fintype]
  have hfiber : ∀ ω : ∀ v, α v,
      ((scm.stochasticIntervene X q).entailedJointPMF.fiberCond (fun ω ↦ ω X) x
        (by
          change ((scm.stochasticIntervene X q).entailedVarPMF X) x ≠ 0
          rwa [scm.stochasticIntervene_var_self])) ω =
      (if ω X = x then
        (scm.stochasticIntervene X q).entailedJointPMF ω * (q x)⁻¹
      else 0) := fun ω ↦ by
    rw [PMF.fiberCond_apply]
    have hmap : ((scm.stochasticIntervene X q).entailedJointPMF.map fun ω ↦ ω X) x = q x := by
      change (scm.stochasticIntervene X q).entailedVarPMF X x = q x
      rw [scm.stochasticIntervene_var_self]
    rw [hmap]
    by_cases hω : ω X = x
    · simp [Set.indicator_of_mem, hω]
    · simp [Set.indicator_of_notMem, hω]
  simp_rw [hfiber]
  have hsum : (∑ ω : ∀ v, α v, if y = g ω then
      (if ω X = x then (scm.stochasticIntervene X q).entailedJointPMF ω * (q x)⁻¹ else 0)
      else 0) =
      ((scm.stochasticIntervene X q).entailedMapPMF (fun ω ↦ (ω X, g ω))) (x, y) * (q x)⁻¹ := by
    rw [DiscreteSCM.entailedMapPMF_def, PMF.map_apply, tsum_fintype, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    by_cases hy : y = g ω <;> by_cases hxω : ω X = x
    · simp [hy, hxω]
    · simp [hy, hxω, Ne.symm hxω, Prod.ext_iff]
    · simp [hy, hxω, Prod.ext_iff]
    · simp [hy, Prod.ext_iff]
  rw [hsum, scm.stochasticIntervene_joint_decomp, mul_comm (q x), mul_assoc,
    ENNReal.mul_inv_cancel hx (q.apply_ne_top x), mul_one]

/-- Causal entropy `H_c(Y | do(X ~ X')) = E_{x ~ q}[H(Y | do(X = x))]` (Definition of `H_c`,
Section 2.2) in bits, for any endogenous observable `Y : (∀ v, α v) → γ` with finite range. -/
noncomputable def causalEntropy (scm : DiscreteSCM V α β) (X : V) (q : PMF (α X))
    {γ : Type*} [Fintype γ] (Y : (∀ v, α v) → γ) : ℝ :=
  ∑ x : α X, (q x).toReal * bitPMFEntropy ((scm.atomicIntervene X x).entailedMapPMF Y)

lemma causalEntropy_def (scm : DiscreteSCM V α β) (X : V) (q : PMF (α X))
    {γ : Type*} [Fintype γ] (Y : (∀ v, α v) → γ) :
    causalEntropy scm X q Y =
      ∑ x : α X, (q x).toReal * bitPMFEntropy ((scm.atomicIntervene X x).entailedMapPMF Y) :=
  rfl

/-- Atomic conditional causal entropy `H_c(Y | Z, do(X = x))` (Definition `def:cond-hc`):
the conditional Shannon entropy `H(Y | Z)` with respect to the post-atomic-intervention
distribution `p^{do(X = x)}`. -/
noncomputable def atomicCondCausalEntropy (scm : DiscreteSCM V α β) (X : V) (x : α X)
    {γ δ : Type*} [Fintype γ] [Fintype δ]
    (Y : (∀ v, α v) → γ) (Z : (∀ v, α v) → δ) : ℝ :=
  bitCondEntropy (scm.atomicIntervene X x).entailedJointPMF Y Z

lemma atomicCondCausalEntropy_def (scm : DiscreteSCM V α β) (X : V) (x : α X)
    {γ δ : Type*} [Fintype γ] [Fintype δ]
    (Y : (∀ v, α v) → γ) (Z : (∀ v, α v) → δ) :
    atomicCondCausalEntropy scm X x Y Z =
      bitCondEntropy (scm.atomicIntervene X x).entailedJointPMF Y Z :=
  rfl

/-- Conditional causal entropy `H_c(Y | Z, do(X ~ X')) = E_{x ~ q}[H_c(Y | Z, do(X = x))]`
(Definition `def:cond-hc`) in bits. -/
noncomputable def condCausalEntropy (scm : DiscreteSCM V α β) (X : V) (q : PMF (α X))
    {γ δ : Type*} [Fintype γ] [Fintype δ]
    (Y : (∀ v, α v) → γ) (Z : (∀ v, α v) → δ) : ℝ :=
  ∑ x : α X, (q x).toReal * atomicCondCausalEntropy scm X x Y Z

lemma condCausalEntropy_def (scm : DiscreteSCM V α β) (X : V) (q : PMF (α X))
    {γ δ : Type*} [Fintype γ] [Fintype δ]
    (Y : (∀ v, α v) → γ) (Z : (∀ v, α v) → δ) :
    condCausalEntropy scm X q Y Z =
      ∑ x : α X, (q x).toReal * atomicCondCausalEntropy scm X x Y Z :=
  rfl

/-- `prop:Hc-as-E-cov-eff`: Causal entropy equals the conditional Shannon entropy `H(Y | X)` under
the stochastic intervention distribution `p^{do(X = X')}`
(`H_c(Y | do(X ~ X')) = H(Y | X, do(X = X'))`). -/
theorem causalEntropy_eq_bitCondEntropy (scm : DiscreteSCM V α β) (X : V) (q : PMF (α X))
    {γ : Type*} [Fintype γ] (Y : (∀ v, α v) → γ) :
    causalEntropy scm X q Y =
      bitCondEntropy (scm.stochasticIntervene X q).entailedJointPMF Y (fun ω ↦ ω X) := by
  classical
  rw [causalEntropy_def, bitCondEntropy_eq_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hmarg : (scm.stochasticIntervene X q).entailedJointPMF.map (fun ω ↦ ω X) = q :=
    scm.stochasticIntervene_var_self X q
  by_cases hx : q x = 0
  · have hx' : ¬ ((scm.stochasticIntervene X q).entailedJointPMF.map (fun ω ↦ ω X)) x ≠ 0 := by
      rwa [hmarg, not_not]
    rw [dite_eq_right hx', hx, ENNReal.toReal_zero, zero_mul]
  · have hx' : ((scm.stochasticIntervene X q).entailedJointPMF.map (fun ω ↦ ω X)) x ≠ 0 := by
      rwa [hmarg]
    rw [dite_eq_left hx']
    have hpmf : (scm.atomicIntervene X x).entailedMapPMF Y =
        pmfCond (scm.stochasticIntervene X q).entailedJointPMF Y (fun ω ↦ ω X) x hx' := by
      rw [pmfCond_def]
      exact scm.atomicIntervene_eq_fiberCond_stochasticIntervene X q Y x hx
    rw [← hpmf]
    congr 2
    exact congrArg (fun p : PMF (α X) ↦ p x) hmarg.symm

/-- `prop:cH-single-E`: Causal entropy expressed as a single expectation over the post-stochastic
intervention joint distribution `p^{do(X = X')}_{X, Y}`:
`H_c(Y | do(X ~ X')) = - ∑ x y, p^{do(X = X')}(X = x, Y = y) log_2 p(Y = y | do(X = x))`. -/
theorem causalEntropy_eq_single_expectation (scm : DiscreteSCM V α β) (X : V) (q : PMF (α X))
    {γ : Type*} [Fintype γ] (Y : (∀ v, α v) → γ) :
    causalEntropy scm X q Y =
      - (∑ x : α X, ∑ y : γ,
          (((scm.stochasticIntervene X q).entailedMapPMF (fun ω ↦ (ω X, Y ω))) (x, y)).toReal *
            Real.log (((scm.atomicIntervene X x).entailedMapPMF Y y).toReal)) / Real.log 2 := by
  rw [causalEntropy_def]
  have hpull : (∑ x : α X, (q x).toReal *
        bitPMFEntropy ((scm.atomicIntervene X x).entailedMapPMF Y)) =
      (∑ x : α X, (q x).toReal *
        ∑ y : γ, Real.negMulLog (((scm.atomicIntervene X x).entailedMapPMF Y y).toReal)) /
        Real.log 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [bitPMFEntropy_eq_sum, mul_div_assoc']
  rw [hpull]
  congr 1
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [scm.stochasticIntervene_joint_decomp X q Y x y, ENNReal.toReal_mul, Real.negMulLog]
  ring

/-- `prop:hc-nonnegative`: Causal entropy is nonnegative. -/
theorem causalEntropy_nonneg (scm : DiscreteSCM V α β) (X : V) (q : PMF (α X))
    {γ : Type*} [Fintype γ] (Y : (∀ v, α v) → γ) :
    0 ≤ causalEntropy scm X q Y := by
  rw [causalEntropy_def]
  exact Finset.sum_nonneg fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg (bitPMFEntropy_nonneg _)

/-- `cor:Hc-lessthan-stochH`: Causal entropy cannot exceed the post-stochastic intervention entropy:
`H_c(Y | do(X ~ X')) ≤ H(Y | do(X = X'))`. -/
theorem causalEntropy_le_stochasticIntervene (scm : DiscreteSCM V α β) (X : V) (q : PMF (α X))
    {γ : Type*} [Fintype γ] (Y : (∀ v, α v) → γ) :
    causalEntropy scm X q Y ≤ bitPMFEntropy ((scm.stochasticIntervene X q).entailedMapPMF Y) := by
  rw [causalEntropy_eq_bitCondEntropy, DiscreteSCM.entailedMapPMF_def,
    ← bitRVEntropy_eq_bitPMFEntropy]
  exact bitCondEntropy_le_bitRVEntropy _ Y (fun ω ↦ ω X)

/-- `prop:cond-hc-as-cond-entr`: Conditional causal entropy equals the conditional Shannon entropy
`H(Y | Z, X)` under the stochastic intervention distribution `p^{do(X = X')}`:
`H_c(Y | Z, do(X ~ X')) = H(Y | Z, X, do(X = X'))`. -/
theorem condCausalEntropy_eq_bitCondEntropy (scm : DiscreteSCM V α β) (X : V) (q : PMF (α X))
    {γ δ : Type*} [Fintype γ] [Fintype δ]
    (Y : (∀ v, α v) → γ) (Z : (∀ v, α v) → δ) :
    condCausalEntropy scm X q Y Z =
      bitCondEntropy (scm.stochasticIntervene X q).entailedJointPMF
        Y (fun ω ↦ (Z ω, ω X)) := by
  classical
  rw [condCausalEntropy_def, bitCondEntropy_eq_sum]
  let P_s := (scm.stochasticIntervene X q).entailedJointPMF
  change (∑ x : α X, (q x).toReal * atomicCondCausalEntropy scm X x Y Z) =
    ∑ zx : δ × α X, if hzx : P_s.map (fun ω ↦ (Z ω, ω X)) zx ≠ 0 then
      (P_s.map (fun ω ↦ (Z ω, ω X)) zx).toReal *
        bitPMFEntropy (pmfCond P_s Y (fun ω ↦ (Z ω, ω X)) zx hzx)
    else 0
  rw [Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [atomicCondCausalEntropy_def, bitCondEntropy_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  let P_a := (scm.atomicIntervene X x).entailedJointPMF
  have hZX_prob : P_s.map (fun ω ↦ (Z ω, ω X)) (z, x) = q x * P_a.map Z z := by
    have hswap : (P_s.map fun ω ↦ (Z ω, ω X)) (z, x) =
        (P_s.map fun ω ↦ (ω X, Z ω)) (x, z) := by
      rw [PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      by_cases h1 : z = Z ω <;> by_cases h2 : x = ω X
      · simp [h1, h2]
      · simp [h1, h2, Prod.ext_iff]
      · simp [h1, h2, Prod.ext_iff]
      · simp [h1, h2, Prod.ext_iff]
    rw [hswap]
    exact scm.stochasticIntervene_joint_decomp X q Z x z
  by_cases hzx : P_s.map (fun ω ↦ (Z ω, ω X)) (z, x) = 0
  · rw [dite_eq_right (not_not.2 hzx)]
    rw [hZX_prob, mul_eq_zero] at hzx
    rcases hzx with hqx | hPz
    · simp [hqx]
    · have hPz' : ¬ P_a.map Z z ≠ 0 := not_not.2 hPz
      rw [dite_eq_right hPz', mul_zero]
  · have hzx' : P_s.map (fun ω ↦ (Z ω, ω X)) (z, x) ≠ 0 := hzx
    rw [dite_eq_left hzx']
    have hqx : q x ≠ 0 := fun h0 ↦ hzx' (by simp [hZX_prob, h0])
    have hPz : P_a.map Z z ≠ 0 := fun h0 ↦ hzx' (by simp [hZX_prob, h0])
    rw [dite_eq_left hPz, hZX_prob, ENNReal.toReal_mul, mul_assoc]
    have hpmf_eq : pmfCond P_a Y Z z hPz =
        pmfCond P_s Y (fun ω ↦ (Z ω, ω X)) (z, x) hzx' := by
      ext y
      rw [pmfCond_apply, pmfCond_apply]
      have hnum_s : P_s.map (fun ω ↦ (Y ω, (Z ω, ω X))) (y, (z, x)) =
          (P_s.map (fun ω ↦ (ω X, (Y ω, Z ω)))) (x, (y, z)) := by
        rw [PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype]
        refine Finset.sum_congr rfl fun ω _ ↦ ?_
        by_cases hy : y = Y ω <;> by_cases hz : z = Z ω <;> by_cases hx' : x = ω X
        · simp [hy, hz, hx']
        · simp [hy, hz, hx', Prod.ext_iff]
        · simp [hy, hz, hx', Prod.ext_iff]
        · simp [hy, hz, hx', Prod.ext_iff]
        · simp [hy, hz, hx', Prod.ext_iff]
        · simp [hy, hz, hx', Prod.ext_iff]
        · simp [hy, hz, hx', Prod.ext_iff]
        · simp [hy, hz, hx', Prod.ext_iff]
      rw [hnum_s, show P_s.map (fun ω ↦ (ω X, (Y ω, Z ω))) (x, (y, z)) =
          q x * P_a.map (fun ω ↦ (Y ω, Z ω)) (y, z) from
        scm.stochasticIntervene_joint_decomp X q (fun ω ↦ (Y ω, Z ω)) x (y, z),
        hZX_prob, ENNReal.mul_inv (Or.inl hqx) (Or.inl (q.apply_ne_top x)),
        mul_assoc, mul_left_comm (P_a.map (fun ω ↦ (Y ω, Z ω)) (y, z)),
        ← mul_assoc (q x) (q x)⁻¹, ENNReal.mul_inv_cancel hqx (q.apply_ne_top x), one_mul]
    rw [hpmf_eq]

/-- `prop:cond-reduces-hc`: Conditioning reduces causal entropy:
`H_c(Y | Z, do(X ~ X')) ≤ H_c(Y | do(X ~ X'))`. -/
theorem condCausalEntropy_le_causalEntropy (scm : DiscreteSCM V α β) (X : V) (q : PMF (α X))
    {γ δ : Type*} [Fintype γ] [Fintype δ]
    (Y : (∀ v, α v) → γ) (Z : (∀ v, α v) → δ) :
    condCausalEntropy scm X q Y Z ≤ causalEntropy scm X q Y := by
  rw [condCausalEntropy_eq_bitCondEntropy, causalEntropy_eq_bitCondEntropy]
  exact bitCondEntropy_prod_right_le _ Y Z (fun ω ↦ ω X)

/-- `prop:hc-2-var-chain-rule`: Two-variable chain rule for causal entropy:
`H_c(Y, Z | do(X ~ X')) = H_c(Y | do(X ~ X')) + H_c(Z | Y, do(X ~ X'))`. -/
theorem causalEntropy_prod_eq (scm : DiscreteSCM V α β) (X : V) (q : PMF (α X))
    {γ δ : Type*} [Fintype γ] [Fintype δ]
    (Y : (∀ v, α v) → γ) (Z : (∀ v, α v) → δ) :
    causalEntropy scm X q (fun ω ↦ (Y ω, Z ω)) =
      causalEntropy scm X q Y + condCausalEntropy scm X q Z Y := by
  rw [causalEntropy_eq_bitCondEntropy, causalEntropy_eq_bitCondEntropy,
    condCausalEntropy_eq_bitCondEntropy]
  have hswap : bitCondEntropy (scm.stochasticIntervene X q).entailedJointPMF
      (fun ω ↦ (Y ω, Z ω)) (fun ω ↦ ω X) =
      bitCondEntropy (scm.stochasticIntervene X q).entailedJointPMF
        (fun ω ↦ (Z ω, Y ω)) (fun ω ↦ ω X) :=
    (bitCondEntropy_comp_equiv_left _ (Equiv.prodComm γ δ)
      (fun ω ↦ (Y ω, Z ω)) (fun ω ↦ ω X)).symm
  rw [hswap, bitCondEntropy_prod_left]

/-- `prop:chain-rule-hc`: General `$n$-variable` chain rule for causal entropy:
`H_c(Y_0, ..., Y_{n-1} | do(X ~ X')) = ∑ i, H_c(Y_i | Y_0, ..., Y_{i-1}, do(X ~ X'))`. -/
theorem causalEntropy_pi_fin_eq (scm : DiscreteSCM V α β) (X : V) (q : PMF (α X))
    {n : ℕ} {γ : Fin n → Type*} [∀ k, Fintype (γ k)]
    (Y : ∀ k : Fin n, (∀ v, α v) → γ k) :
    causalEntropy scm X q (fun ω (k : Fin n) ↦ Y k ω) =
      ∑ k : Fin n, condCausalEntropy scm X q (Y k)
        (fun ω (j : Fin k.val) ↦ Y ⟨j.val, j.isLt.trans k.isLt⟩ ω) := by
  rw [causalEntropy_def]
  have hsplit : ∀ x : α X,
      bitPMFEntropy ((scm.atomicIntervene X x).entailedMapPMF (fun ω (k : Fin n) ↦ Y k ω)) =
        ∑ k : Fin n, atomicCondCausalEntropy scm X x (Y k)
          (fun ω (j : Fin k.val) ↦ Y ⟨j.val, j.isLt.trans k.isLt⟩ ω) := fun x ↦ by
    rw [DiscreteSCM.entailedMapPMF_def, ← bitRVEntropy_eq_bitPMFEntropy]
    exact bitRVEntropy_pi_fin _ Y
  simp_rw [hsplit, Finset.mul_sum]
  rw [Finset.sum_comm]
  rfl

private lemma map_snoc_tail_eq_sum {Ω : Type*} {m : ℕ} {γ : Fin (m + 1) → Type*}
    [∀ k, Finite (γ k)] (p : PMF Ω) (Y : ∀ k : Fin (m + 1), Ω → γ k)
    (hfact : ∀ y : ∀ k : Fin (m + 1), γ k,
      p.map (fun ω k ↦ Y k ω) y = ∏ k : Fin (m + 1), p.map (Y k) (y k))
    (w : ∀ j : Fin m, γ (Fin.castSucc j)) :
    p.map (fun ω (j : Fin m) ↦ Y (Fin.castSucc j) ω) w =
      ∏ j : Fin m, p.map (Y (Fin.castSucc j)) (w j) := by
  classical
  let _ : Fintype (γ (Fin.last m)) := Fintype.ofFinite _
  let e : (∀ k : Fin (m + 1), γ k) ≃ γ (Fin.last m) × (∀ j : Fin m, γ j.castSucc) :=
    (Fin.snocEquiv γ).symm
  let U : Ω → γ (Fin.last m) := Y (Fin.last m)
  let W : Ω → ∀ j : Fin m, γ j.castSucc := fun ω j ↦ Y j.castSucc ω
  have heval : e ∘ (fun ω (k : Fin (m + 1)) ↦ Y k ω) = fun ω ↦ (U ω, W ω) := by
    funext ω; ext1 <;> [rfl; (funext j; rfl)]
  have hW_sum : (∑ x' : γ (Fin.last m), p.map (fun ω k ↦ Y k ω) (e.symm (x', w))) =
      p.map W w := by
    simp_rw [PMF.map_apply]
    rw [← Summable.tsum_finsetSum fun x' _ ↦ CompleteLattice.summable]
    refine tsum_congr fun ω ↦ ?_
    by_cases hw : w = W ω
    · rw [ite_eq_left hw, Finset.sum_eq_single (U ω)]
      · have heq : e.symm (U ω, w) = fun k ↦ Y k ω :=
          e.symm_apply_eq.mpr (hw.symm ▸ congrFun heval ω)
        rw [ite_eq_left heq]
      · intro x' _ hx'
        rw [ite_eq_right]
        intro h
        exact absurd (congrArg Prod.fst (e.eq_symm_apply.mp h.symm)) hx'.symm
      · simp
    · rw [ite_eq_right hw]
      refine Finset.sum_eq_zero fun x' _ ↦ ?_
      rw [ite_eq_right]
      intro h
      have h2 := congrArg Prod.snd (e.eq_symm_apply.mp h.symm)
      exact hw (h2.trans (by funext j; rfl)).symm
  change p.map W w = _
  rw [← hW_sum]
  have hfact_sum : (∑ x' : γ (Fin.last m), p.map (fun ω k ↦ Y k ω) (e.symm (x', w))) =
      (∑ x' : γ (Fin.last m), p.map U x') * ∏ j : Fin m, p.map (Y j.castSucc) (w j) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x' _ ↦ ?_
    rw [hfact (e.symm (x', w)), Fin.prod_univ_castSucc, mul_comm (∏ j : Fin m, _)]
    have hx'_eq : (e.symm (x', w)) (Fin.last m) = x' := by
      change (e (e.symm (x', w))).1 = x'; rw [e.apply_symm_apply]
    have hw_eq : ∀ j : Fin m, (e.symm (x', w)) j.castSucc = w j := fun j ↦ by
      change (e (e.symm (x', w))).2 j = w j; rw [e.apply_symm_apply]
    simp_rw [hx'_eq, hw_eq]
    rfl
  have hsum_U : (∑ x' : γ (Fin.last m), p.map U x') = 1 := by
    simpa [tsum_fintype] using (p.map U).tsum_coe
  rw [hfact_sum, hsum_U, one_mul]

private lemma bitRVEntropy_pi_fin_le_sum {Ω : Type*} {n : ℕ} {γ : Fin n → Type*}
    [∀ k, Fintype (γ k)] (p : PMF Ω) (Y : ∀ k : Fin n, Ω → γ k) :
    bitRVEntropy p (fun ω (k : Fin n) ↦ Y k ω) ≤ ∑ k : Fin n, bitRVEntropy p (Y k) := by
  rw [bitRVEntropy_pi_fin]
  exact Finset.sum_le_sum fun k _ ↦ bitCondEntropy_le_bitRVEntropy _ _ _

private lemma bitRVEntropy_pi_fin_eq_sum_iff {Ω : Type*} {n : ℕ} {γ : Fin n → Type*}
    [∀ k, Fintype (γ k)] (p : PMF Ω) (Y : ∀ k : Fin n, Ω → γ k) :
    bitRVEntropy p (fun ω (k : Fin n) ↦ Y k ω) = ∑ k : Fin n, bitRVEntropy p (Y k) ↔
      ∀ y : ∀ k : Fin n, γ k, p.map (fun ω k ↦ Y k ω) y = ∏ k : Fin n, p.map (Y k) (y k) := by
  classical
  induction n with
  | zero =>
    rw [Finset.univ_eq_empty, Finset.sum_empty]
    have huniq : Unique (∀ k : Fin 0, γ k) := inferInstance
    have h0 : bitRVEntropy p (fun ω (k : Fin 0) ↦ Y k ω) = 0 := by
      have hconst : (fun ω (k : Fin 0) ↦ Y k ω) = fun _ ↦ (default : ∀ k : Fin 0, γ k) := by
        ext ω k; exact absurd k.isLt (Nat.not_lt_zero _)
      rw [hconst, bitRVEntropy_eq_bitPMFEntropy,
        show PMF.map (fun _ : Ω ↦ (default : ∀ k : Fin 0, γ k)) p = PMF.pure default from
          PMF.map_const p default,
        bitPMFEntropy_pure]
    simp only [h0, true_iff]
    intro y
    rw [Finset.prod_empty, Subsingleton.elim y default]
    refine (PMF.map (fun ω (k : Fin 0) ↦ Y k ω) p).apply_eq_one_iff default |>.mpr
      (Set.ext fun x ↦ ?_)
    simp only [Set.mem_singleton_iff, Subsingleton.elim x default, iff_true,
      PMF.mem_support_iff, PMF.map_apply]
    intro hzero
    have hzero' : (∑' ω : Ω, p ω) = 0 := by
      refine hzero.symm.trans (tsum_congr fun ω ↦ ?_) |>.symm
      exact ite_eq_left (Subsingleton.elim default (fun k : Fin 0 ↦ Y k ω))
    exact one_ne_zero (p.tsum_coe.symm.trans hzero')
  | succ m ih =>
    let e : (∀ k : Fin (m + 1), γ k) ≃ γ (Fin.last m) × (∀ j : Fin m, γ j.castSucc) :=
      (Fin.snocEquiv γ).symm
    let U : Ω → γ (Fin.last m) := Y (Fin.last m)
    let W : Ω → ∀ j : Fin m, γ j.castSucc := fun ω j ↦ Y j.castSucc ω
    have heval : e ∘ (fun ω (k : Fin (m + 1)) ↦ Y k ω) = fun ω ↦ (U ω, W ω) := by
      funext ω; ext1 <;> [rfl; (funext j; rfl)]
    have hpair_ent : bitRVEntropy p (fun ω (k : Fin (m + 1)) ↦ Y k ω) =
        bitRVEntropy p U + bitRVEntropy p W - bitMutualInfo p U W := by
      have hleft : bitRVEntropy p (fun ω (k : Fin (m + 1)) ↦ Y k ω) =
          bitRVEntropy p (fun ω ↦ (U ω, W ω)) := by
        rw [bitRVEntropy_eq_bitPMFEntropy, bitRVEntropy_eq_bitPMFEntropy, ← heval,
          ← PMF.map_comp]
        exact (bitPMFEntropy_map_equiv _ e).symm
      rw [hleft, bitRVEntropy_prod_eq_right, bitMutualInfo_def]
      ring
    have hW_le : bitRVEntropy p W ≤ ∑ j : Fin m, bitRVEntropy p (Y j.castSucc) :=
      bitRVEntropy_pi_fin_le_sum p (fun j ↦ Y j.castSucc)
    have hmi_nn : 0 ≤ bitMutualInfo p U W := bitMutualInfo_nonneg p U W
    rw [Fin.sum_univ_castSucc, hpair_ent]
    constructor
    · intro heq
      have hmi0 : bitMutualInfo p U W = 0 := by linarith
      have hW_eq : bitRVEntropy p W = ∑ j : Fin m, bitRVEntropy p (Y j.castSucc) := by linarith
      have hind_pair := (bitMutualInfo_eq_zero_iff p U W).mp hmi0
      have hind_W := (ih (fun j ↦ Y j.castSucc)).mp hW_eq
      intro y
      have hmap_e : p.map (fun ω k ↦ Y k ω) y = p.map (fun ω ↦ (U ω, W ω)) (e y) := by
        rw [← heval, PMF.map_apply, PMF.map_apply]
        refine tsum_congr fun ω ↦ ?_
        by_cases hω : y = fun k ↦ Y k ω
        · have h1 : e y = (e ∘ fun ω k ↦ Y k ω) ω := by simp [hω]
          rw [ite_eq_left hω, ite_eq_left h1]
        · have h1 : e y ≠ (e ∘ fun ω k ↦ Y k ω) ω := fun h ↦ hω (e.injective h)
          rw [ite_eq_right hω, ite_eq_right h1]
      have he_fst : (e y).1 = y (Fin.last m) := rfl
      have he_snd : (e y).2 = fun j : Fin m ↦ y j.castSucc := by ext j; rfl
      rw [hmap_e, hind_pair (e y).1 (e y).2, hind_W (e y).2, Fin.prod_univ_castSucc,
        he_fst, mul_comm]
      exact congrArg (· * p.map (Y (Fin.last m)) (y (Fin.last m)))
        (Finset.prod_congr rfl fun j _ ↦ congrArg (p.map (Y j.castSucc)) (congrFun he_snd j))
    · intro hfact
      have hind_W : ∀ w : ∀ j : Fin m, γ j.castSucc,
          p.map W w = ∏ j : Fin m, p.map (Y j.castSucc) (w j) :=
        map_snoc_tail_eq_sum p Y hfact
      have hind_pair : ∀ x w, p.map (fun ω ↦ (U ω, W ω)) (x, w) = p.map U x * p.map W w := by
        intro x w
        let y : ∀ k : Fin (m + 1), γ k := e.symm (x, w)
        have hy_e : e y = (x, w) := e.apply_symm_apply (x, w)
        have hUW_y : p.map (fun ω ↦ (U ω, W ω)) (x, w) = p.map (fun ω k ↦ Y k ω) y := by
          rw [← hy_e, ← heval, PMF.map_apply, PMF.map_apply]
          refine tsum_congr fun ω ↦ ?_
          by_cases hω : y = fun k ↦ Y k ω
          · have h1 : e y = (e ∘ fun ω k ↦ Y k ω) ω := by simp [hω]
            rw [ite_eq_left hω, ite_eq_left h1]
          · have h1 : e y ≠ (e ∘ fun ω k ↦ Y k ω) ω := fun h ↦ hω (e.injective h)
            rw [ite_eq_right hω, ite_eq_right h1]
        have hy_last : y (Fin.last m) = x := by change (e y).1 = x; rw [hy_e]
        have hy_cast : (fun j : Fin m ↦ y j.castSucc) = w := by change (e y).2 = w; rw [hy_e]
        rw [hUW_y, hfact y, Fin.prod_univ_castSucc, mul_comm, hy_last, hind_W w]
        exact congrArg (p.map (Y (Fin.last m)) x * ·)
          (Finset.prod_congr rfl fun j _ ↦ congrArg (p.map (Y j.castSucc)) (congrFun hy_cast j))
      have hmi0 : bitMutualInfo p U W = 0 := (bitMutualInfo_eq_zero_iff p U W).mpr hind_pair
      have hW_ent := (ih (fun j ↦ Y j.castSucc)).mpr hind_W
      linarith

/-- `prop:ind-bound` (inequality): Independence bound on causal entropy:
`H_c(Y_0, ..., Y_{n-1} | do(X ~ X')) ≤ ∑ i, H_c(Y_i | do(X ~ X'))`. -/
theorem causalEntropy_pi_le_sum (scm : DiscreteSCM V α β) (X : V) (q : PMF (α X))
    {n : ℕ} {γ : Fin n → Type*} [∀ k, Fintype (γ k)]
    (Y : ∀ k : Fin n, (∀ v, α v) → γ k) :
    causalEntropy scm X q (fun ω (k : Fin n) ↦ Y k ω) ≤
      ∑ k : Fin n, causalEntropy scm X q (Y k) := by
  rw [causalEntropy_def]
  have hle : ∀ x : α X,
      bitPMFEntropy ((scm.atomicIntervene X x).entailedMapPMF (fun ω (k : Fin n) ↦ Y k ω)) ≤
        ∑ k : Fin n, bitPMFEntropy ((scm.atomicIntervene X x).entailedMapPMF (Y k)) := fun x ↦ by
    rw [DiscreteSCM.entailedMapPMF_def, ← bitRVEntropy_eq_bitPMFEntropy]
    simp_rw [DiscreteSCM.entailedMapPMF_def, ← bitRVEntropy_eq_bitPMFEntropy]
    exact bitRVEntropy_pi_fin_le_sum _ Y
  calc
    ∑ x : α X, (q x).toReal *
        bitPMFEntropy ((scm.atomicIntervene X x).entailedMapPMF (fun ω k ↦ Y k ω))
      ≤ ∑ x : α X, (q x).toReal *
          ∑ k : Fin n, bitPMFEntropy ((scm.atomicIntervene X x).entailedMapPMF (Y k)) := by
        refine Finset.sum_le_sum fun x _ ↦ ?_
        exact mul_le_mul_of_nonneg_left (hle x) ENNReal.toReal_nonneg
    _ = ∑ k : Fin n, causalEntropy scm X q (Y k) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        rfl

/-- `prop:ind-bound` (sharp equality condition — see `README.md#formalization-notes`): Equality
`H_c(Y_0, ..., Y_{n-1} | do(X ~ X')) = ∑ i, H_c(Y_i | do(X ~ X'))` holds if and only if for every
`x` in the support of `q`, the variables `Y_0, ..., Y_{n-1}` are mutually independent under the
post-atomic-intervention distribution `p^{do(X = x)}` (equivalently conditionally independent given
`X` under `do(X = X')`).

Note: Unconditional independence of `Y_i` is neither sufficient nor necessary; see
`README.md#formalization-notes`. -/
theorem causalEntropy_pi_eq_sum_iff (scm : DiscreteSCM V α β) (X : V) (q : PMF (α X))
    {n : ℕ} {γ : Fin n → Type*} [∀ k, Fintype (γ k)]
    (Y : ∀ k : Fin n, (∀ v, α v) → γ k) :
    causalEntropy scm X q (fun ω (k : Fin n) ↦ Y k ω) =
        ∑ k : Fin n, causalEntropy scm X q (Y k) ↔
      ∀ x : α X, q x ≠ 0 → ∀ y : ∀ k : Fin n, γ k,
        (scm.atomicIntervene X x).entailedMapPMF (fun ω k ↦ Y k ω) y =
          ∏ k : Fin n, (scm.atomicIntervene X x).entailedMapPMF (Y k) (y k) := by
  have hRHS : (∑ k : Fin n, causalEntropy scm X q (Y k)) =
      ∑ x : α X, (q x).toReal *
        ∑ k : Fin n, bitPMFEntropy ((scm.atomicIntervene X x).entailedMapPMF (Y k)) := by
    simp_rw [causalEntropy_def, Finset.mul_sum]
    exact Finset.sum_comm
  let defect : α X → ℝ := fun x ↦
    (q x).toReal * (∑ k : Fin n, bitPMFEntropy ((scm.atomicIntervene X x).entailedMapPMF (Y k))) -
      (q x).toReal * bitPMFEntropy ((scm.atomicIntervene X x).entailedMapPMF (fun ω k ↦ Y k ω))
  have hdefect_nn : ∀ x : α X, 0 ≤ defect x := fun x ↦ by
    dsimp [defect]
    rw [← mul_sub]
    refine mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr ?_)
    rw [DiscreteSCM.entailedMapPMF_def, ← bitRVEntropy_eq_bitPMFEntropy]
    simp_rw [DiscreteSCM.entailedMapPMF_def, ← bitRVEntropy_eq_bitPMFEntropy]
    exact bitRVEntropy_pi_fin_le_sum _ Y
  have hsum_eq : (∑ k : Fin n, causalEntropy scm X q (Y k)) -
      causalEntropy scm X q (fun ω (k : Fin n) ↦ Y k ω) = ∑ x : α X, defect x := by
    rw [hRHS, causalEntropy_def, ← Finset.sum_sub_distrib]
  rw [eq_comm, ← sub_eq_zero, hsum_eq,
    Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ hdefect_nn x]
  refine ⟨fun h x hx ↦ ?_, fun h x _ ↦ ?_⟩
  · have hqx_pos : (q x).toReal ≠ 0 :=
      (ENNReal.toReal_pos hx (q.apply_ne_top x)).ne'
    have hx0 : defect x = 0 := h x (Finset.mem_univ x)
    dsimp [defect] at hx0
    rw [← mul_sub, mul_eq_zero, or_iff_right hqx_pos, sub_eq_zero, eq_comm] at hx0
    rw [DiscreteSCM.entailedMapPMF_def, ← bitRVEntropy_eq_bitPMFEntropy] at hx0
    simp_rw [DiscreteSCM.entailedMapPMF_def, ← bitRVEntropy_eq_bitPMFEntropy] at hx0
    exact (bitRVEntropy_pi_fin_eq_sum_iff _ Y).mp hx0
  · by_cases hx : q x = 0
    · dsimp [defect]; simp [hx]
    · dsimp [defect]
      rw [← mul_sub, mul_eq_zero]
      right
      rw [sub_eq_zero, eq_comm, DiscreteSCM.entailedMapPMF_def, ← bitRVEntropy_eq_bitPMFEntropy]
      simp_rw [DiscreteSCM.entailedMapPMF_def, ← bitRVEntropy_eq_bitPMFEntropy]
      exact (bitRVEntropy_pi_fin_eq_sum_iff _ Y).mpr (h x hx)

end

end CausalEntropy

end Papers.arxiv_2402_01341
