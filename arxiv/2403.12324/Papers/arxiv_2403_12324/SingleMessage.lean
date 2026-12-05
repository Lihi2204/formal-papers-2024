module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Edward D. Weinberger,
"Towards a Theory of Pragmatic Information", arXiv:2403.12324 (v8),
https://arxiv.org/abs/2403.12324. Original paper copyright (c) 2026 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2403_12324/README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.Entropy.SourceCoding
public import PaperLib.InformationTheory.RateDistortion.InformationBottleneck.SideInformation
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.InformationTheory.KullbackLeibler.Basic

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Pragmatic Information of a Single Message

Formalization of Section 2.2, Section 2.3 (Theorems 2.3.2–2.3.4 and the pragmatically definitive
maximum corollary), and the Section 3 base definition of ensemble pragmatic information in
Edward D. Weinberger, *Towards a Theory of Pragmatic Information* (`arXiv:2403.12324v8`):

1. **Single-message pragmatic information** (`pragmaticInfo`, `pmfPragmaticInfo`): base-2
   Kullback–Leibler divergence $D_\Delta(\mathbf{p}_m \Vert \mathbf{q}) =
   \sum_i p_{i|m} \log_2(p_{i|m} / q_i)$ with $0 \log_2(0 / q_i) = 0$, bridged directly to
   `InformationTheory.pmfKLDivBase2`, `InformationTheory.discreteKLDiv`, and Mathlib's
   `InformationTheory.klDiv`.
2. **Qualitative properties and shopkeeper example (Section 2.2)**: zero update, posterior
   invariance regardless of message length or content, strict novelty monotonicity along mixtures
   $(1 - t)\mathbf{q} + t\mathbf{p}$, and the Gernert cash-register shopkeeper contrast.
3. **Chain rule and additivity (Theorem 2.3.2 & Corollary)**: chain rule for joint and
   conditional pragmatic information, two-decision independent additivity, and $n$-fold i.i.d.
   product additivity (`pmfPragmaticInfo_pi_const`).
4. **Non-negativity and joint convexity (Theorems 2.3.3 & 2.3.4)**: Gibbs non-negativity and
   equality characterization, joint convexity in $(\mathbf{p}, \mathbf{q})$, and finite convex
   combination Jensen bound (`pragmaticInfo_convex_finset`).
5. **Pragmatically definitive messages and maximum bound (Section 2.3 Corollary)**: point-mass
   posteriors `unitDist`, `IsPragmaticallyDefinitive`, evaluation $-\log_2 q_k$, Jensen derivation
   $D_\Delta(\mathbf{p}_m \Vert \mathbf{q}) \le \sum_i p_{i|m} D_\Delta(\mathbf{u}_i \Vert
   \mathbf{q}) \le \max_i (-\log_2 q_i)$, and attainment.
6. **Ensemble pragmatic information** (`ensemblePragmaticInfo`): base definition for Section 3.

## Main declarations

- `Papers.arxiv_2403_12324.pragmaticInfo`,
  `Papers.arxiv_2403_12324.pmfPragmaticInfo`,
  `Papers.arxiv_2403_12324.pmfPragmaticInfo_eq_pmfKLDivBase2`,
  `Papers.arxiv_2403_12324.pmfPragmaticInfo_eq_toReal_klDiv_div`.
- `Papers.arxiv_2403_12324.pragmaticInfo_congr_msg`,
  `Papers.arxiv_2403_12324.exists_list_bool_ne_length_pragmaticInfo_eq`,
  `Papers.arxiv_2403_12324.pragmaticInfo_mix_prior_strictMonoOn`,
  `Papers.arxiv_2403_12324.pragmaticInfo_shopkeeper_pos_and_zero_ignore`.
- `Papers.arxiv_2403_12324.condPragmaticInfo`,
  `Papers.arxiv_2403_12324.pragmaticInfo_chain_rule`,
  `Papers.arxiv_2403_12324.pragmaticInfo_add_of_indep`,
  `Papers.arxiv_2403_12324.pmfPragmaticInfo_pi_const`.
- `Papers.arxiv_2403_12324.pragmaticInfo_nonneg`,
  `Papers.arxiv_2403_12324.pragmaticInfo_eq_zero_iff`,
  `Papers.arxiv_2403_12324.pragmaticInfo_convex`,
  `Papers.arxiv_2403_12324.pragmaticInfo_convex_finset`.
- `Papers.arxiv_2403_12324.unitDist`,
  `Papers.arxiv_2403_12324.IsPragmaticallyDefinitive`,
  `Papers.arxiv_2403_12324.pragmaticInfo_unitDist`,
  `Papers.arxiv_2403_12324.pragmaticInfo_le_sum_mul_pragmaticInfo_unitDist`,
  `Papers.arxiv_2403_12324.pragmaticInfo_le_sup'_neg_logb`,
  `Papers.arxiv_2403_12324.exists_isPragmaticallyDefinitive_pragmaticInfo_eq_sup'`.
- `Papers.arxiv_2403_12324.ensemblePragmaticInfo`.

## Source correspondence

In `082526_first_prag_info_paper.tex`:
- Section 2.2 (`\label{eq: BasicDef}`, lines 92–140): `pragmaticInfo`, `pmfPragmaticInfo`,
  `pragmaticInfo_self`, `pragmaticInfo_congr_left`, `pragmaticInfo_congr_msg`,
  `exists_list_bool_ne_length_pragmaticInfo_eq`, `pragmaticInfo_mix_prior_strictMonoOn`,
  `pragmaticInfo_shopkeeper_pos_and_zero_ignore`,
  `exists_bool_shopkeeper_positive_vs_buggy_zero`.
- Section 2.3, Theorem 2.3.2 (`\label{DivergenceChainRule}`, lines 167–181) and Corollary
  (`\label{KLAdditivity}`, lines 183–189): `condPragmaticInfo`, `pragmaticInfo_chain_rule`,
  `pragmaticInfo_add_of_indep`, `pmfPragmaticInfo_pi_const`.
- Section 2.3, Theorem 2.3.3 (`\label{NonNegativity}`, lines 197–202) and Theorem 2.3.4
  (`\label{DivergenceConvexity}`, lines 205–220): `pragmaticInfo_nonneg`,
  `pragmaticInfo_eq_zero_iff`, `pragmaticInfo_pos_iff_ne`, `pragmaticInfo_convex`,
  `pragmaticInfo_convex_finset`.
- Section 2.3, Definition and Corollary (lines 229–248): `unitDist`,
  `IsPragmaticallyDefinitive`, `pragmaticInfo_unitDist`,
  `pragmaticInfo_le_sum_mul_pragmaticInfo_unitDist`, `pragmaticInfo_le_sum_mul_neg_logb`,
  `pragmaticInfo_le_sup'_neg_logb`, `exists_isPragmaticallyDefinitive_pragmaticInfo_eq_sup'`.
- Section 3, Definition (lines 266–274): `ensemblePragmaticInfo`,
  `ensemblePragmaticInfo_eq_double_sum`. (Theorem 2.3.1 Wrong Code Theorem is formalized in
  `Papers.arxiv_2403_12324.WrongCode`.)

## Formalization notes

None in the results formalized in this file.
-/

public section

noncomputable section

open scoped BigOperators ENNReal
open InformationTheory PaperLib.InformationTheory

namespace Papers.arxiv_2403_12324

/-! ### Single-message pragmatic information and bridges -/

section BasicDef

variable {Ω : Type*} [Fintype Ω]

/-- Single-message pragmatic information
$D_\Delta(\mathbf{p} \Vert \mathbf{q}) = \sum_{i \in \Omega} p_i \log_2(p_i / q_i)$ on a finite
sample space $\Omega$. By Mathlib's `0 * _ = 0` convention, zero-probability states $p_i = 0$
contribute $0$. -/
def pragmaticInfo (p q : Ω → ℝ) : ℝ :=
  ∑ i : Ω, p i * Real.logb 2 (p i / q i)

/-- Definitional unfolding of `pragmaticInfo`. -/
lemma pragmaticInfo_def (p q : Ω → ℝ) :
    pragmaticInfo p q = ∑ i : Ω, p i * Real.logb 2 (p i / q i) := by rfl

/-- Explicit `0 \log_2(0 / q_i) = 0` guarded-sum representation of `pragmaticInfo`. -/
lemma pragmaticInfo_eq_sum_ite (p q : Ω → ℝ) :
    pragmaticInfo p q =
      ∑ i : Ω, if p i = 0 then 0 else p i * Real.logb 2 (p i / q i) := by
  rw [pragmaticInfo_def]
  exact Finset.sum_congr rfl fun i _ ↦ by split_ifs with h <;> simp [h]

/-- `pragmaticInfo p q` equals the natural-logarithm discrete Kullback–Leibler divergence
`discreteKLDiv p q` divided by `Real.log 2`. -/
lemma pragmaticInfo_eq_discreteKLDiv_div_log_two (p q : Ω → ℝ) :
    pragmaticInfo p q = discreteKLDiv p q / Real.log 2 := by
  rw [pragmaticInfo_def, discreteKLDiv_eq_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.logb, mul_div_assoc]

/-- Pragmatic information vanishes when the posterior equals the prior:
$D_\Delta(\mathbf{q} \Vert \mathbf{q}) = 0$. -/
@[simp, grind =] lemma pragmaticInfo_self (q : Ω → ℝ) : pragmaticInfo q q = 0 := by
  rw [pragmaticInfo_eq_discreteKLDiv_div_log_two, discreteKLDiv_self, zero_div]

/-- Two messages inducing the same posterior distribution carry identical pragmatic information. -/
lemma pragmaticInfo_congr_left {p₁ p₂ : Ω → ℝ} (q : Ω → ℝ) (h : p₁ = p₂) :
    pragmaticInfo p₁ q = pragmaticInfo p₂ q := by
  subst h; rfl

/-- Pragmatic information depends only on the induced posterior distribution on $\Omega$, not on
message lengths or syntactic content. -/
lemma pragmaticInfo_congr_msg {M : Type*} (p : M → Ω → ℝ) (q : Ω → ℝ)
    {m₁ m₂ : M} (h : p m₁ = p m₂) :
    pragmaticInfo (p m₁) q = pragmaticInfo (p m₂) q :=
  pragmaticInfo_congr_left q h

/-- Concrete witness of length-independent pragmatic information on binary string messages
`List Bool`: two messages of different lengths inducing the same posterior on `Bool` carry
equal, strictly positive pragmatic information. -/
theorem exists_list_bool_ne_length_pragmaticInfo_eq :
    ∃ (m₁ m₂ : List Bool) (p : List Bool → Bool → ℝ) (q : Bool → ℝ),
      m₁.length ≠ m₂.length ∧
      (∀ m i, 0 ≤ p m i) ∧ (∀ m, ∑ i, p m i = 1) ∧
      (∀ i, 0 < q i) ∧ ∑ i, q i = 1 ∧
      p m₁ = p m₂ ∧ 0 < pragmaticInfo (p m₁) q ∧
      pragmaticInfo (p m₁) q = pragmaticInfo (p m₂) q := by
  let p : List Bool → Bool → ℝ :=
    fun m i ↦ if m.length ≤ 1 then (if i then 1 else 0) else 1 / 2
  let q : Bool → ℝ := fun _ ↦ 1 / 2
  have hp_nonneg : ∀ m i, 0 ≤ p m i := fun m i ↦ by dsimp [p]; split_ifs <;> norm_num
  have hp_sum : ∀ m, ∑ i, p m i = 1 := fun m ↦ by
    rw [Fintype.sum_bool]; dsimp [p]; split_ifs <;> norm_num
  have hq_pos : ∀ i, 0 < q i := fun _ ↦ by norm_num
  have hq_sum : ∑ i, q i = 1 := by rw [Fintype.sum_bool]; dsimp [q]; norm_num
  have hp_eq : p [] = p [true] := by ext i; simp [p]
  have hpos : 0 < pragmaticInfo (p []) q := by
    rw [pragmaticInfo_def, Fintype.sum_bool]
    have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
    have hval :
        p [] true * Real.logb 2 (p [] true / q true) +
          p [] false * Real.logb 2 (p [] false / q false) = 1 := by
      simp [p, q, Real.logb, div_self hlog2.ne']
    linarith
  exact ⟨[], [true], p, q, by simp, hp_nonneg, hp_sum, hq_pos, hq_sum, hp_eq, hpos,
    pragmaticInfo_congr_msg p q hp_eq⟩

/-- Single-message pragmatic information between two probability mass functions `p, q : PMF Ω`
on a finite sample space `Ω`. -/
def pmfPragmaticInfo (p q : PMF Ω) : ℝ :=
  pragmaticInfo (fun i ↦ (p i).toReal) (fun i ↦ (q i).toReal)

/-- Definitional unfolding of `pmfPragmaticInfo`. -/
lemma pmfPragmaticInfo_def (p q : PMF Ω) :
    pmfPragmaticInfo p q = pragmaticInfo (fun i ↦ (p i).toReal) (fun i ↦ (q i).toReal) := by rfl

/-- Exact definitional bridge to `InformationTheory.pmfKLDivBase2`. -/
lemma pmfPragmaticInfo_eq_pmfKLDivBase2 (p q : PMF Ω) :
    pmfPragmaticInfo p q = pmfKLDivBase2 p q := by rfl

/-- Measure-theoretic bridge to Mathlib's `InformationTheory.klDiv` when `p.support ⊆ q.support`. -/
theorem pmfPragmaticInfo_eq_toReal_klDiv_div [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {p q : PMF Ω} (hsub : p.support ⊆ q.support) :
    pmfPragmaticInfo p q = (klDiv p.toMeasure q.toMeasure).toReal / Real.log 2 := by
  rw [pmfPragmaticInfo_eq_pmfKLDivBase2, pmfKLDivBase2_eq_toReal_klDiv_div hsub]

/-- `pmfPragmaticInfo q q = 0`. -/
@[simp, grind =] lemma pmfPragmaticInfo_self (q : PMF Ω) : pmfPragmaticInfo q q = 0 := by
  rw [pmfPragmaticInfo_def, pragmaticInfo_self]

omit [Fintype Ω] in
/-- Support inclusion from pointwise positivity of `(q ·).toReal`. -/
lemma support_subset_of_toReal_pos {p q : PMF Ω} (hq : ∀ i, 0 < (q i).toReal) :
    p.support ⊆ q.support := fun i _ ↦ by
  rw [PMF.mem_support_iff]
  intro hqi
  have h0 := hq i
  simp [hqi] at h0

omit [Fintype Ω] in
/-- Support inclusion from pointwise nonvanishing `q i ≠ 0`. -/
lemma support_subset_of_ne_zero {p q : PMF Ω} (hq : ∀ i, q i ≠ 0) :
    p.support ⊆ q.support := fun i _ ↦ (q.mem_support_iff i).mpr (hq i)

/-- **Non-negativity of `pmfPragmaticInfo`** when `p.support ⊆ q.support`. -/
theorem pmfPragmaticInfo_nonneg {p q : PMF Ω} (hsub : p.support ⊆ q.support) :
    0 ≤ pmfPragmaticInfo p q := by
  rw [pmfPragmaticInfo_eq_pmfKLDivBase2]
  exact pmfKLDivBase2_nonneg hsub

/-- **Gibbs equality characterization for `pmfPragmaticInfo`** when `p.support ⊆ q.support`. -/
theorem pmfPragmaticInfo_eq_zero_iff {p q : PMF Ω} (hsub : p.support ⊆ q.support) :
    pmfPragmaticInfo p q = 0 ↔ p = q := by
  rw [pmfPragmaticInfo_eq_pmfKLDivBase2]
  exact pmfKLDivBase2_eq_zero_iff hsub

/-- **Strict positivity characterization for `pmfPragmaticInfo`** when `p.support ⊆ q.support`. -/
theorem pmfPragmaticInfo_pos_iff_ne {p q : PMF Ω} (hsub : p.support ⊆ q.support) :
    0 < pmfPragmaticInfo p q ↔ p ≠ q := by
  rw [lt_iff_le_and_ne, and_iff_right (pmfPragmaticInfo_nonneg hsub), ne_comm, ne_eq,
    pmfPragmaticInfo_eq_zero_iff hsub]

end BasicDef

/-! ### Chain rule and additivity for independent decisions -/

section ChainRuleAndAdditivity

variable {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω']

/-- Conditional pragmatic information
$D(\{p'_{i'|i}\} \Vert \{q'_{i'|i}\}) =
\sum_{i \in \Omega} \sum_{i' \in \Omega'} p_i p'_{i'|i} \log_2(p'_{i'|i} / q'_{i'|i})$
of a second decision maker conditioned on the first decision maker's outcome $i \in \Omega$. -/
def condPragmaticInfo (p : Ω → ℝ) (pCond qCond : Ω → Ω' → ℝ) : ℝ :=
  ∑ i : Ω, ∑ i' : Ω', p i * pCond i i' * Real.logb 2 (pCond i i' / qCond i i')

/-- Definitional unfolding of `condPragmaticInfo`. -/
lemma condPragmaticInfo_def (p : Ω → ℝ) (pCond qCond : Ω → Ω' → ℝ) :
    condPragmaticInfo p pCond qCond =
      ∑ i : Ω, ∑ i' : Ω', p i * pCond i i' * Real.logb 2 (pCond i i' / qCond i i') := by rfl

/-- **Chain rule for pragmatic information**: for joint distributions
$p_{i,i'} = p_i p'_{i'|i}$ and $q_{i,i'} = q_i q'_{i'|i}$ with normalized conditional posteriors
$\sum_{i'} p'_{i'|i} = 1$,
$D(\{p_{i,i'}\} \Vert \{q_{i,i'}\}) = D(\mathbf{p} \Vert \mathbf{q}) +
D(\{p'_{i'|i}\} \Vert \{q'_{i'|i}\})$. -/
theorem pragmaticInfo_chain_rule {p q : Ω → ℝ} {pCond qCond : Ω → Ω' → ℝ}
    {pJoint qJoint : Ω × Ω' → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 < q i)
    (hpCond : ∀ i i', 0 ≤ pCond i i') (hqCond : ∀ i i', 0 < qCond i i')
    (hpCondSum : ∀ i, ∑ i' : Ω', pCond i i' = 1)
    (hpJoint : ∀ i i', pJoint (i, i') = p i * pCond i i')
    (hqJoint : ∀ i i', qJoint (i, i') = q i * qCond i i') :
    pragmaticInfo pJoint qJoint = pragmaticInfo p q + condPragmaticInfo p pCond qCond := by
  rw [pragmaticInfo_def, Fintype.sum_prod_type, pragmaticInfo_def, condPragmaticInfo_def,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hterm : ∀ i' : Ω',
      pJoint (i, i') * Real.logb 2 (pJoint (i, i') / qJoint (i, i')) =
        p i * Real.logb 2 (p i / q i) * pCond i i' +
          p i * pCond i i' * Real.logb 2 (pCond i i' / qCond i i') := fun i' ↦ by
    rw [hpJoint i i', hqJoint i i']
    rcases (hp i).eq_or_lt with hpi0 | hpi_pos
    · simp [← hpi0]
    · rcases (hpCond i i').eq_or_lt with hpc0 | hpc_pos
      · simp [← hpc0]
      · have h1 : 0 < p i / q i := div_pos hpi_pos (hq i)
        have h2 : 0 < pCond i i' / qCond i i' := div_pos hpc_pos (hqCond i i')
        rw [mul_div_mul_comm, Real.logb, Real.logb, Real.logb, Real.log_mul h1.ne' h2.ne']
        ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hpCondSum i, mul_one]

/-- **Additivity for independent decisions**: when
$p_{i,i'} = p_i p'_{i'}$ and $q_{i,i'} = q_i q'_{i'}$ factor as products of normalized probability
distributions, $D(\{p_{i,i'}\} \Vert \{q_{i,i'}\}) = D(\mathbf{p} \Vert \mathbf{q}) +
D(\mathbf{p}' \Vert \mathbf{q}')$. -/
theorem pragmaticInfo_add_of_indep {p q : Ω → ℝ} {p' q' : Ω' → ℝ}
    {pJoint qJoint : Ω × Ω' → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 < q i)
    (hp' : ∀ i', 0 ≤ p' i') (hq' : ∀ i', 0 < q' i')
    (hpSum : ∑ i : Ω, p i = 1) (hp'Sum : ∑ i' : Ω', p' i' = 1)
    (hpJoint : ∀ i i', pJoint (i, i') = p i * p' i')
    (hqJoint : ∀ i i', qJoint (i, i') = q i * q' i') :
    pragmaticInfo pJoint qJoint = pragmaticInfo p q + pragmaticInfo p' q' := by
  rw [pragmaticInfo_chain_rule hp hq (fun _ i' ↦ hp' i') (fun _ i' ↦ hq' i') (fun _ ↦ hp'Sum)
    hpJoint hqJoint]
  congr 1
  rw [condPragmaticInfo_def, pragmaticInfo_def]
  have hrow : ∀ i : Ω,
      (∑ i' : Ω', p i * p' i' * Real.logb 2 (p' i' / q' i')) =
        p i * ∑ i' : Ω', p' i' * Real.logb 2 (p' i' / q' i') := fun i ↦ by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i' _ ↦ by ring
  simp_rw [hrow, ← Finset.sum_mul, hpSum, one_mul]

/-- **Kullback $n$-fold i.i.d. additivity**: $n$ independent copies
of the same decision with posterior `p` and strictly positive prior `q` yield $n$ times the
single-decision pragmatic information. -/
theorem pmfPragmaticInfo_pi_const (n : ℕ) (p : PMF Ω) {q : PMF Ω} (hq : ∀ i, q i ≠ 0) :
    pmfPragmaticInfo (PMF.pi fun _ : Fin n ↦ p) (PMF.pi fun _ : Fin n ↦ q) =
      (n : ℝ) * pmfPragmaticInfo p q := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, zero_mul, pmfPragmaticInfo_def, pragmaticInfo_def]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    have hpx : ((PMF.pi fun _ : Fin 0 ↦ p) x).toReal = 1 := by simp [PMF.pi_apply]
    have hqx : ((PMF.pi fun _ : Fin 0 ↦ q) x).toReal = 1 := by simp [PMF.pi_apply]
    rw [hpx, hqx, div_one, Real.logb_one, mul_zero]
  | succ n ih =>
    let e : (Ω × (Fin n → Ω)) ≃ (Fin (n + 1) → Ω) := Fin.consEquiv (fun _ ↦ Ω)
    have hsum_eq : ∀ f g : PMF (Fin (n + 1) → Ω),
        pmfPragmaticInfo f g =
          pragmaticInfo (fun x : Ω × (Fin n → Ω) ↦ (f (e x)).toReal)
            (fun x : Ω × (Fin n → Ω) ↦ (g (e x)).toReal) := fun f g ↦ by
      rw [pmfPragmaticInfo_def, pragmaticInfo_def, pragmaticInfo_def]
      exact (e.sum_comp fun y ↦ (f y).toReal * Real.logb 2 ((f y).toReal / (g y).toReal)).symm
    rw [hsum_eq]
    have hpfact : ∀ i (g : Fin n → Ω),
        ((PMF.pi fun _ : Fin (n + 1) ↦ p) (e (i, g))).toReal =
          (p i).toReal * ((PMF.pi fun _ : Fin n ↦ p) g).toReal := fun i g ↦ by
      simp [e, PMF.pi_apply, Fin.prod_univ_succ, ENNReal.toReal_mul]
    have hqfact : ∀ i (g : Fin n → Ω),
        ((PMF.pi fun _ : Fin (n + 1) ↦ q) (e (i, g))).toReal =
          (q i).toReal * ((PMF.pi fun _ : Fin n ↦ q) g).toReal := fun i g ↦ by
      simp [e, PMF.pi_apply, Fin.prod_univ_succ, ENNReal.toReal_mul]
    have hqpos : ∀ i : Ω, 0 < (q i).toReal := fun i ↦ ENNReal.toReal_pos (hq i) (q.apply_ne_top i)
    have hqnpos : ∀ g : Fin n → Ω, 0 < ((PMF.pi fun _ : Fin n ↦ q) g).toReal := fun g ↦ by
      have hne : (PMF.pi fun _ : Fin n ↦ q) g ≠ 0 :=
        PMF.pi_apply_ne_zero (fun _ i ↦ hq i) g
      exact ENNReal.toReal_pos hne ((PMF.pi fun _ : Fin n ↦ q).apply_ne_top g)
    have hadd := pragmaticInfo_add_of_indep
      (p := fun i ↦ (p i).toReal) (q := fun i ↦ (q i).toReal)
      (p' := fun g : Fin n → Ω ↦ ((PMF.pi fun _ : Fin n ↦ p) g).toReal)
      (q' := fun g : Fin n → Ω ↦ ((PMF.pi fun _ : Fin n ↦ q) g).toReal)
      (pJoint := fun x : Ω × (Fin n → Ω) ↦ ((PMF.pi fun _ : Fin (n + 1) ↦ p) (e x)).toReal)
      (qJoint := fun x : Ω × (Fin n → Ω) ↦ ((PMF.pi fun _ : Fin (n + 1) ↦ q) (e x)).toReal)
      (fun _ ↦ ENNReal.toReal_nonneg) hqpos
      (fun _ ↦ ENNReal.toReal_nonneg) hqnpos
      p.sum_toReal_eq_one (PMF.pi fun _ : Fin n ↦ p).sum_toReal_eq_one hpfact hqfact
    rw [hadd, ← pmfPragmaticInfo_def, ← pmfPragmaticInfo_def, ih, Nat.cast_succ]
    ring

end ChainRuleAndAdditivity

/-! ### Non-negativity, convexity, novelty monotonicity, and shopkeeper example -/

section NonNegativityAndConvexity

variable {Ω : Type*} [Fintype Ω]

/-- **Non-negativity of pragmatic information (Gibbs' inequality)**: for probability
distributions $\mathbf{p}, \mathbf{q}$ on a finite sample space $\Omega$ with $q_i > 0$,
$D_\Delta(\mathbf{p} \Vert \mathbf{q}) \ge 0$. -/
theorem pragmaticInfo_nonneg {p q : Ω → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 < q i) (hpSum : ∑ i, p i = 1) (hqSum : ∑ i, q i = 1) :
    0 ≤ pragmaticInfo p q := by
  rw [pragmaticInfo_eq_discreteKLDiv_div_log_two]
  exact div_nonneg
    (discreteKLDiv_nonneg hp (fun i ↦ (hq i).le) hpSum hqSum fun i hqi ↦ absurd hqi (hq i).ne')
    (Real.log_pos one_lt_two).le

/-- **Gibbs equality characterization**: for probability distributions
$\mathbf{p}, \mathbf{q}$ on $\Omega$ with $q_i > 0$,
$D_\Delta(\mathbf{p} \Vert \mathbf{q}) = 0$ if and only if $\mathbf{p} = \mathbf{q}$. -/
theorem pragmaticInfo_eq_zero_iff {p q : Ω → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 < q i) (hpSum : ∑ i, p i = 1) (hqSum : ∑ i, q i = 1) :
    pragmaticInfo p q = 0 ↔ p = q := by
  have hs : (Finset.univ : Finset Ω).Nonempty :=
    Finset.nonempty_of_ne_empty fun hemp ↦ by simp [hemp] at hpSum
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  rw [pragmaticInfo_eq_discreteKLDiv_div_log_two, div_eq_zero_iff, or_iff_left hlog2.ne',
    discreteKLDiv_eq_sum]
  have hlogsum :=
    sum_mul_log_div_eq_iff hs (a := p) (b := q) (fun i _ ↦ hp i) (fun i _ ↦ hq i)
  rw [hpSum, hqSum, div_one, Real.log_one, mul_zero, eq_comm] at hlogsum
  rw [hlogsum]
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h i _ ↦ by rw [h]⟩
  simpa using h i (Finset.mem_univ i)

/-- Pragmatic information is strictly positive if and only if the posterior differs from the
prior: $0 < D_\Delta(\mathbf{p} \Vert \mathbf{q}) \leftrightarrow \mathbf{p} \ne \mathbf{q}$. -/
theorem pragmaticInfo_pos_iff_ne {p q : Ω → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 < q i) (hpSum : ∑ i, p i = 1) (hqSum : ∑ i, q i = 1) :
    0 < pragmaticInfo p q ↔ p ≠ q := by
  rw [lt_iff_le_and_ne, and_iff_right (pragmaticInfo_nonneg hp hq hpSum hqSum), ne_comm,
    ne_eq, pragmaticInfo_eq_zero_iff hp hq hpSum hqSum]

/-- **Joint convexity of pragmatic information**: for nonnegative
$\mathbf{p}, \mathbf{p}'$, strictly positive $\mathbf{q}, \mathbf{q}'$, and $t \in [0, 1]$,
$D_\Delta(t \mathbf{p} + (1 - t) \mathbf{p}' \Vert t \mathbf{q} + (1 - t) \mathbf{q}') \le
t D_\Delta(\mathbf{p} \Vert \mathbf{q}) + (1 - t) D_\Delta(\mathbf{p}' \Vert \mathbf{q}')$. -/
theorem pragmaticInfo_convex {p p' q q' : Ω → ℝ} {t : ℝ}
    (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, 0 ≤ p' i) (hq : ∀ i, 0 < q i) (hq' : ∀ i, 0 < q' i)
    (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    pragmaticInfo (fun i ↦ t * p i + (1 - t) * p' i) (fun i ↦ t * q i + (1 - t) * q' i) ≤
      t * pragmaticInfo p q + (1 - t) * pragmaticInfo p' q' := by
  rcases ht₀.eq_or_lt with rfl | ht₀_pos
  · simp [pragmaticInfo_def]
  rcases (sub_nonneg.mpr ht₁).eq_or_lt with ht₁_eq | ht₁_pos
  · have ht1 : t = 1 := by linarith
    subst ht1
    simp [pragmaticInfo_def]
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  simp only [pragmaticInfo_def, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  let a : Bool → ℝ := fun b ↦ if b then t * p i else (1 - t) * p' i
  let b : Bool → ℝ := fun b ↦ if b then t * q i else (1 - t) * q' i
  have ha : ∀ x ∈ (Finset.univ : Finset Bool), 0 ≤ a x := fun x _ ↦ by
    cases x <;> [exact mul_nonneg ht₁_pos.le (hp' i); exact mul_nonneg ht₀_pos.le (hp i)]
  have hb : ∀ x ∈ (Finset.univ : Finset Bool), 0 < b x := fun x _ ↦ by
    cases x <;> [exact mul_pos ht₁_pos (hq' i); exact mul_pos ht₀_pos (hq i)]
  have hls := sum_mul_log_div_le Finset.univ_nonempty ha hb
  simp only [Fintype.sum_bool, a, b, ↓reduceIte, Bool.false_eq_true,
    mul_div_mul_left (p i) (q i) ht₀_pos.ne',
    mul_div_mul_left (p' i) (q' i) ht₁_pos.ne'] at hls
  have hdiv := div_le_div_of_nonneg_right hls hlog2.le
  simpa only [Real.logb, add_div, mul_div_assoc, mul_assoc] using hdiv

/-- **Finite convex combination Jensen inequality for pragmatic information**: for any finite index
set `s` with nonnegative weights `w` summing to `1`, nonnegative distributions `p k`, and strictly
positive distributions `q k`,
$D_\Delta(\sum_k w_k \mathbf{p}_k \Vert \sum_k w_k \mathbf{q}_k) \le
\sum_k w_k D_\Delta(\mathbf{p}_k \Vert \mathbf{q}_k)$. -/
theorem pragmaticInfo_convex_finset {ι : Type*} (s : Finset ι)
    {w : ι → ℝ} {p q : ι → Ω → ℝ}
    (hw : ∀ k ∈ s, 0 ≤ w k) (hwSum : ∑ k ∈ s, w k = 1)
    (hp : ∀ k ∈ s, ∀ i, 0 ≤ p k i) (hq : ∀ k ∈ s, ∀ i, 0 < q k i) :
    pragmaticInfo (fun i ↦ ∑ k ∈ s, w k * p k i) (fun i ↦ ∑ k ∈ s, w k * q k i) ≤
      ∑ k ∈ s, w k * pragmaticInfo (p k) (q k) := by
  classical
  induction s using Finset.induction_on generalizing w with
  | empty => simp at hwSum
  | @insert a s ha ih =>
    have hwa_nonneg : 0 ≤ w a := hw a (Finset.mem_insert_self a s)
    have hws_nonneg : ∀ k ∈ s, 0 ≤ w k := fun k hk ↦ hw k (Finset.mem_insert_of_mem hk)
    have hW_sum : w a + ∑ k ∈ s, w k = 1 := by simpa [Finset.sum_insert ha] using hwSum
    set W : ℝ := ∑ k ∈ s, w k
    have hW_nonneg : 0 ≤ W := Finset.sum_nonneg hws_nonneg
    rcases hW_nonneg.eq_or_lt with hW0 | hW_pos
    · have hwk0 : ∀ k ∈ s, w k = 0 := fun k hk ↦
        le_antisymm ((Finset.single_le_sum hws_nonneg hk).trans hW0.symm.le) (hws_nonneg k hk)
      have hwa1 : w a = 1 := by linarith
      have hp_eq : (fun i ↦ ∑ k ∈ insert a s, w k * p k i) = p a := by
        ext i; rw [Finset.sum_insert ha, hwa1, one_mul, Finset.sum_eq_zero fun k hk ↦ by
          rw [hwk0 k hk, zero_mul], add_zero]
      have hq_eq : (fun i ↦ ∑ k ∈ insert a s, w k * q k i) = q a := by
        ext i; rw [Finset.sum_insert ha, hwa1, one_mul, Finset.sum_eq_zero fun k hk ↦ by
          rw [hwk0 k hk, zero_mul], add_zero]
      rw [hp_eq, hq_eq, Finset.sum_insert ha, hwa1, one_mul,
        Finset.sum_eq_zero fun k hk ↦ by rw [hwk0 k hk, zero_mul], add_zero]
    · have hwa_le : w a ≤ 1 := by linarith
      let w' : ι → ℝ := fun k ↦ w k / W
      have hw' : ∀ k ∈ s, 0 ≤ w' k := fun k hk ↦ div_nonneg (hws_nonneg k hk) hW_pos.le
      have hw'Sum : ∑ k ∈ s, w' k = 1 := by
        simp only [w']; rw [← Finset.sum_div]; exact div_self hW_pos.ne'
      have hps : ∀ i, 0 ≤ ∑ k ∈ s, w' k * p k i := fun i ↦
        Finset.sum_nonneg fun k hk ↦
          mul_nonneg (hw' k hk) (hp k (Finset.mem_insert_of_mem hk) i)
      have hqs : ∀ i, 0 < ∑ k ∈ s, w' k * q k i := fun i ↦ by
        have hex : ∃ k₁ ∈ s, 0 < w' k₁ := by
          by_contra! hle
          have hsum_le : ∑ k ∈ s, w' k ≤ 0 := Finset.sum_nonpos fun k hk ↦ hle k hk
          linarith
        obtain ⟨k₁, hk₁, hk₁_pos⟩ := hex
        refine lt_of_lt_of_le (mul_pos hk₁_pos (hq k₁ (Finset.mem_insert_of_mem hk₁) i)) ?_
        exact Finset.single_le_sum (fun k hk ↦
          mul_nonneg (hw' k hk) (hq k (Finset.mem_insert_of_mem hk) i).le) hk₁
      have hih := ih hw' hw'Sum (fun k hk ↦ hp k (Finset.mem_insert_of_mem hk))
        (fun k hk ↦ hq k (Finset.mem_insert_of_mem hk))
      have hconv := pragmaticInfo_convex
        (hp a (Finset.mem_insert_self a s)) hps
        (hq a (Finset.mem_insert_self a s)) hqs hwa_nonneg hwa_le
      have h1sub : 1 - w a = W := by linarith
      have hp_eq : (fun i ↦ ∑ k ∈ insert a s, w k * p k i) =
          fun i ↦ w a * p a i + (1 - w a) * ∑ k ∈ s, w' k * p k i := by
        ext i
        rw [Finset.sum_insert ha, h1sub, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [w']; field_simp [hW_pos.ne']
      have hq_eq : (fun i ↦ ∑ k ∈ insert a s, w k * q k i) =
          fun i ↦ w a * q a i + (1 - w a) * ∑ k ∈ s, w' k * q k i := by
        ext i
        rw [Finset.sum_insert ha, h1sub, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [w']; field_simp [hW_pos.ne']
      have hrhs_eq : w a * pragmaticInfo (p a) (q a) +
            (1 - w a) * ∑ k ∈ s, w' k * pragmaticInfo (p k) (q k) =
          ∑ k ∈ insert a s, w k * pragmaticInfo (p k) (q k) := by
        rw [Finset.sum_insert ha, h1sub, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [w']; field_simp [hW_pos.ne']
      rw [hp_eq, hq_eq]
      calc pragmaticInfo (fun i ↦ w a * p a i + (1 - w a) * ∑ k ∈ s, w' k * p k i)
              (fun i ↦ w a * q a i + (1 - w a) * ∑ k ∈ s, w' k * q k i)
          ≤ w a * pragmaticInfo (p a) (q a) +
              (1 - w a) * pragmaticInfo (fun i ↦ ∑ k ∈ s, w' k * p k i)
                (fun i ↦ ∑ k ∈ s, w' k * q k i) := hconv
        _ ≤ w a * pragmaticInfo (p a) (q a) +
              (1 - w a) * ∑ k ∈ s, w' k * pragmaticInfo (p k) (q k) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left hih (sub_nonneg.mpr hwa_le))
        _ = ∑ k ∈ insert a s, w k * pragmaticInfo (p k) (q k) := hrhs_eq

/-- Convexity bound for novelty mixtures along the segment from prior `q` to posterior `p`:
$D_\Delta((1 - t)\mathbf{q} + t\mathbf{p} \Vert \mathbf{q}) \le
t D_\Delta(\mathbf{p} \Vert \mathbf{q})$. -/
theorem pragmaticInfo_mix_prior_le {p q : Ω → ℝ} {t : ℝ}
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 < q i) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    pragmaticInfo (fun i ↦ (1 - t) * q i + t * p i) q ≤ t * pragmaticInfo p q := by
  have hconv := pragmaticInfo_convex hp (fun i ↦ (hq i).le) hq hq ht₀ ht₁
  have hp_eq : (fun i ↦ t * p i + (1 - t) * q i) = fun i ↦ (1 - t) * q i + t * p i := by
    ext i; ring
  have hq_eq : (fun i ↦ t * q i + (1 - t) * q i) = q := by ext i; ring
  rw [hp_eq, hq_eq, pragmaticInfo_self, mul_zero, add_zero] at hconv
  exact hconv

/-- **Novelty monotonicity**: moving linearly from prior `q`
toward a distinct posterior `p` monotonically increases pragmatic information on $[0, 1]$. -/
theorem pragmaticInfo_mix_prior_monotoneOn {p q : Ω → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 < q i) (hpSum : ∑ i, p i = 1) (hqSum : ∑ i, q i = 1) :
    MonotoneOn (fun t : ℝ ↦ pragmaticInfo (fun i ↦ (1 - t) * q i + t * p i) q)
      (Set.Icc 0 1) := by
  intro t₁ ht₁ t₂ ht₂ hle
  rcases hle.eq_or_lt with rfl | hlt
  · exact le_rfl
  have ht₂_pos : 0 < t₂ := lt_of_le_of_lt ht₁.1 hlt
  let r : Ω → ℝ := fun i ↦ (1 - t₂) * q i + t₂ * p i
  have hr : ∀ i, 0 ≤ r i := fun i ↦
    add_nonneg (mul_nonneg (sub_nonneg.mpr ht₂.2) (hq i).le) (mul_nonneg ht₂_pos.le (hp i))
  have hrSum : ∑ i, r i = 1 := by
    simp_rw [r, Finset.sum_add_distrib, ← Finset.mul_sum, hqSum, hpSum]; ring
  let lam : ℝ := t₁ / t₂
  have hlam₀ : 0 ≤ lam := div_nonneg ht₁.1 ht₂_pos.le
  have hlam₁ : lam ≤ 1 := (div_le_one ht₂_pos).mpr hlt.le
  have hmix : (fun i ↦ (1 - t₁) * q i + t₁ * p i) = fun i ↦ (1 - lam) * q i + lam * r i := by
    ext i; simp only [lam, r]; field_simp [ht₂_pos.ne']; ring
  dsimp only
  rw [hmix]
  calc pragmaticInfo (fun i ↦ (1 - lam) * q i + lam * r i) q
      ≤ lam * pragmaticInfo r q := pragmaticInfo_mix_prior_le hr hq hlam₀ hlam₁
    _ ≤ 1 * pragmaticInfo r q :=
        mul_le_mul_of_nonneg_right hlam₁ (pragmaticInfo_nonneg hr hq hrSum hqSum)
    _ = pragmaticInfo r q := one_mul _

/-- **Strict novelty monotonicity**: when `p ≠ q`, moving
linearly from `q` toward `p` strictly increases pragmatic information on $[0, 1]$. -/
theorem pragmaticInfo_mix_prior_strictMonoOn {p q : Ω → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 < q i) (hpSum : ∑ i, p i = 1) (hqSum : ∑ i, q i = 1)
    (hpq : p ≠ q) :
    StrictMonoOn (fun t : ℝ ↦ pragmaticInfo (fun i ↦ (1 - t) * q i + t * p i) q)
      (Set.Icc 0 1) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  have ht₂_pos : 0 < t₂ := lt_of_le_of_lt ht₁.1 hlt
  let r : Ω → ℝ := fun i ↦ (1 - t₂) * q i + t₂ * p i
  have hr : ∀ i, 0 ≤ r i := fun i ↦
    add_nonneg (mul_nonneg (sub_nonneg.mpr ht₂.2) (hq i).le) (mul_nonneg ht₂_pos.le (hp i))
  have hrSum : ∑ i, r i = 1 := by
    simp_rw [r, Finset.sum_add_distrib, ← Finset.mul_sum, hqSum, hpSum]; ring
  have hr_ne : r ≠ q := by
    intro heq
    apply hpq
    ext i
    have hi := congrFun heq i
    dsimp only [r] at hi
    have hmul : t₂ * p i = t₂ * q i := by linarith
    exact mul_left_cancel₀ ht₂_pos.ne' hmul
  have hr_pos : 0 < pragmaticInfo r q :=
    (pragmaticInfo_pos_iff_ne hr hq hrSum hqSum).mpr hr_ne
  let lam : ℝ := t₁ / t₂
  have hlam₀ : 0 ≤ lam := div_nonneg ht₁.1 ht₂_pos.le
  have hlam_lt : lam < 1 := (div_lt_one ht₂_pos).mpr hlt
  have hmix : (fun i ↦ (1 - t₁) * q i + t₁ * p i) = fun i ↦ (1 - lam) * q i + lam * r i := by
    ext i; simp only [lam, r]; field_simp [ht₂_pos.ne']; ring
  dsimp only
  rw [hmix]
  calc pragmaticInfo (fun i ↦ (1 - lam) * q i + lam * r i) q
      ≤ lam * pragmaticInfo r q := pragmaticInfo_mix_prior_le hr hq hlam₀ hlam_lt.le
    _ < 1 * pragmaticInfo r q := mul_lt_mul_of_pos_right hlam_lt hr_pos
    _ = pragmaticInfo r q := one_mul _

/-- **Gernert cash-register shopkeeper contrast**: if reading total
sales $S_T$ genuinely updates $\Delta$'s beliefs ($\mathbf{p}_T \ne \mathbf{q}$), then
$D_\Delta(\mathbf{p}_T \Vert \mathbf{q}) > 0$; if $\Delta$ ignores $S_T$ due to distrusting
buggy software ($\mathbf{p}_{\mathrm{ignore}} = \mathbf{q}$), then
$D_\Delta(\mathbf{p}_{\mathrm{ignore}} \Vert \mathbf{q}) = 0$. -/
theorem pragmaticInfo_shopkeeper_pos_and_zero_ignore {p_T q : Ω → ℝ}
    (hp : ∀ i, 0 ≤ p_T i) (hq : ∀ i, 0 < q i) (hpSum : ∑ i, p_T i = 1)
    (hqSum : ∑ i, q i = 1) (hne : p_T ≠ q) :
    0 < pragmaticInfo p_T q ∧ pragmaticInfo q q = 0 :=
  ⟨(pragmaticInfo_pos_iff_ne hp hq hpSum hqSum).mpr hne, pragmaticInfo_self q⟩

/-- Concrete two-state witness of the Gernert shopkeeper contrast on `Bool`: a more peaked
posterior $(3/4, 1/4)$ relative to uniform prior $(1/2, 1/2)$ carries positive pragmatic
information, whereas ignoring the message yields $0$. -/
theorem exists_bool_shopkeeper_positive_vs_buggy_zero :
    ∃ q p_T p_ignore : Bool → ℝ,
      (∀ i, 0 < q i) ∧ ∑ i, q i = 1 ∧
      (∀ i, 0 ≤ p_T i) ∧ ∑ i, p_T i = 1 ∧
      p_ignore = q ∧ 0 < pragmaticInfo p_T q ∧ pragmaticInfo p_ignore q = 0 := by
  let q : Bool → ℝ := fun _ ↦ 1 / 2
  let p_T : Bool → ℝ := fun i ↦ if i then 3 / 4 else 1 / 4
  have hp_sum : ∑ i, p_T i = 1 := by rw [Fintype.sum_bool]; dsimp [p_T]; norm_num
  have hq_sum : ∑ i, q i = 1 := by rw [Fintype.sum_bool]; norm_num
  have hne : p_T ≠ q := fun h ↦ by
    have ht : p_T true = q true := congrFun h true
    dsimp [p_T, q] at ht
    norm_num at ht
  refine ⟨q, p_T, q, fun _ ↦ by norm_num, hq_sum,
    fun i ↦ by cases i <;> (dsimp [p_T]; norm_num),
    hp_sum, rfl, ?_, pragmaticInfo_self q⟩
  exact (pragmaticInfo_pos_iff_ne
    (fun i ↦ by cases i <;> (dsimp [p_T]; norm_num))
    (fun _ ↦ by norm_num) hp_sum hq_sum).mpr hne

end NonNegativityAndConvexity

/-! ### Pragmatically definitive messages and maximum pragmatic information -/

section PragmaticallyDefinitive

variable {Ω : Type*}

/-- Unit point-mass probability distribution $\mathbf{u}_k$ concentrated on outcome $k \in \Omega$,
defined by $u_{k,i} = 1$ if $i = k$ and $0$ otherwise. -/
def unitDist [DecidableEq Ω] (k : Ω) (i : Ω) : ℝ :=
  if i = k then 1 else 0

/-- Definitional unfolding of `unitDist`. -/
lemma unitDist_def [DecidableEq Ω] (k : Ω) :
    unitDist k = fun i ↦ if i = k then 1 else 0 := by rfl

/-- Pointwise evaluation of `unitDist`. -/
@[simp, grind =] lemma unitDist_apply [DecidableEq Ω] (k i : Ω) :
    unitDist k i = if i = k then 1 else 0 := by rfl

/-- `unitDist k k = 1`. -/
lemma unitDist_self [DecidableEq Ω] (k : Ω) : unitDist k k = 1 := by
  simp

/-- `unitDist k i = 0` for `i ≠ k`. -/
lemma unitDist_of_ne [DecidableEq Ω] {k i : Ω} (h : i ≠ k) : unitDist k i = 0 := by
  simp [h]

/-- `unitDist k` is pointwise nonnegative. -/
lemma unitDist_nonneg [DecidableEq Ω] (k i : Ω) : 0 ≤ unitDist k i := by
  rw [unitDist_apply]
  split_ifs <;> norm_num

/-- The total mass of `unitDist k` over a finite sample space `Ω` equals `1`. -/
lemma sum_unitDist [Fintype Ω] [DecidableEq Ω] (k : Ω) :
    ∑ i : Ω, unitDist k i = 1 := by
  simp

/-- A posterior distribution $\mathbf{p}$ on $\Omega$ is **pragmatically definitive** if it is
concentrated on a single outcome $k \in \Omega$ ($\mathbf{p} = \mathbf{u}_k$). -/
def IsPragmaticallyDefinitive (p : Ω → ℝ) : Prop :=
  ∃ k : Ω, p k = 1 ∧ ∀ i : Ω, i ≠ k → p i = 0

/-- Definitional unfolding of `IsPragmaticallyDefinitive`. -/
lemma isPragmaticallyDefinitive_def (p : Ω → ℝ) :
    IsPragmaticallyDefinitive p = (∃ k : Ω, p k = 1 ∧ ∀ i : Ω, i ≠ k → p i = 0) := by rfl

/-- Equivalence characterization of `IsPragmaticallyDefinitive`. -/
@[simp, grind =] lemma isPragmaticallyDefinitive_iff (p : Ω → ℝ) :
    IsPragmaticallyDefinitive p ↔ ∃ k : Ω, p k = 1 ∧ ∀ i : Ω, i ≠ k → p i = 0 := by rfl

/-- `ite` equivalence characterization of `IsPragmaticallyDefinitive` when `[DecidableEq Ω]`. -/
lemma isPragmaticallyDefinitive_iff_ite [DecidableEq Ω] (p : Ω → ℝ) :
    IsPragmaticallyDefinitive p ↔ ∃ k : Ω, ∀ i : Ω, p i = if i = k then 1 else 0 := by
  constructor
  · rintro ⟨k, hk, hne⟩
    refine ⟨k, fun i ↦ ?_⟩
    split_ifs with h
    · exact h ▸ hk
    · exact hne i h
  · rintro ⟨k, hk⟩
    exact ⟨k, by simp [hk], fun i hi ↦ by simp [hk, hi]⟩

/-- Equivalence characterization of `IsPragmaticallyDefinitive` via `unitDist`. -/
lemma isPragmaticallyDefinitive_iff_eq_unitDist [DecidableEq Ω] (p : Ω → ℝ) :
    IsPragmaticallyDefinitive p ↔ ∃ k : Ω, p = unitDist k := by
  rw [isPragmaticallyDefinitive_iff_ite]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, funext hk⟩, fun ⟨k, hk⟩ ↦ ⟨k, fun i ↦ by rw [hk, unitDist_apply]⟩⟩

/-- Every unit point-mass distribution `unitDist k` is pragmatically definitive. -/
lemma isPragmaticallyDefinitive_unitDist [DecidableEq Ω] (k : Ω) :
    IsPragmaticallyDefinitive (unitDist k) :=
  (isPragmaticallyDefinitive_iff_eq_unitDist (unitDist k)).mpr ⟨k, rfl⟩

/-- The pragmatic information of the pragmatically definitive distribution $\mathbf{u}_k$ relative
to a prior $\mathbf{q}$ with $q_k > 0$ is $-\log_2 q_k$. -/
@[simp, grind =] theorem pragmaticInfo_unitDist [Fintype Ω] [DecidableEq Ω] (k : Ω) {q : Ω → ℝ}
    (hq : 0 < q k) : pragmaticInfo (unitDist k) q = -Real.logb 2 (q k) := by
  rw [pragmaticInfo_def, Finset.sum_eq_single k]
  · rw [unitDist_self, one_mul, Real.logb, Real.log_div one_ne_zero hq.ne', Real.log_one,
      zero_sub, neg_div, Real.logb]
  · intro i _ hik
    rw [unitDist_of_ne hik, zero_mul]
  · intro hk
    exact False.elim (hk (Finset.mem_univ k))

/-- Convex decomposition $\mathbf{p} = \sum_{k \in \Omega} p_k \mathbf{u}_k$. -/
lemma eq_sum_smul_unitDist [Fintype Ω] [DecidableEq Ω] (p : Ω → ℝ) (i : Ω) :
    p i = ∑ k : Ω, p k * unitDist k i := by
  rw [Finset.sum_eq_single i]
  · rw [unitDist_self, mul_one]
  · intro k _ hki
    rw [unitDist_of_ne hki.symm, mul_zero]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

/-- **Jensen upper bound via unit point-mass posteriors**:
$D_\Delta(\mathbf{p}_m \Vert \mathbf{q}) =
D_\Delta\big(\sum_i p_{i|m} \mathbf{u}_i \Vert \mathbf{q}\big) \le
\sum_i p_{i|m} D_\Delta(\mathbf{u}_i \Vert \mathbf{q})$. -/
theorem pragmaticInfo_le_sum_mul_pragmaticInfo_unitDist [Fintype Ω] [DecidableEq Ω]
    {p q : Ω → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 < q i) (hpSum : ∑ i, p i = 1) :
    pragmaticInfo p q ≤ ∑ k : Ω, p k * pragmaticInfo (unitDist k) q := by
  have hp_eq : p = fun i ↦ ∑ k : Ω, p k * unitDist k i := funext (eq_sum_smul_unitDist p)
  have hq_eq : q = fun i ↦ ∑ k : Ω, p k * q i := by
    ext i; rw [← Finset.sum_mul, hpSum, one_mul]
  calc pragmaticInfo p q
      = pragmaticInfo (fun i ↦ ∑ k : Ω, p k * unitDist k i)
          (fun i ↦ ∑ k : Ω, p k * q i) := by
          conv_lhs => rw [hp_eq, hq_eq]
    _ ≤ ∑ k : Ω, p k * pragmaticInfo (unitDist k) q :=
        pragmaticInfo_convex_finset Finset.univ
          (fun k _ ↦ hp k) hpSum (fun k _ i ↦ unitDist_nonneg k i) (fun _ _ i ↦ hq i)

/-- **Upper bound on pragmatic information by cross-entropy**: for any probability distribution
$\mathbf{p}$ ($\mathbf{p} \ge 0$, $\sum_i p_i = 1$) and prior $\mathbf{q} > 0$,
$D_\Delta(\mathbf{p} \Vert \mathbf{q}) \le \sum_{i \in \Omega} p_i (-\log_2 q_i)$. -/
theorem pragmaticInfo_le_sum_mul_neg_logb [Fintype Ω] {p q : Ω → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 < q i) (hpSum : ∑ i, p i = 1) :
    pragmaticInfo p q ≤ ∑ i : Ω, p i * (-Real.logb 2 (q i)) := by
  classical
  have h1 := pragmaticInfo_le_sum_mul_pragmaticInfo_unitDist hp hq hpSum
  refine h1.trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [pragmaticInfo_unitDist i (hq i)]

/-- **Maximum pragmatic information bound**: for any probability
distribution $\mathbf{p}$ on a finite nonempty sample space $\Omega$ and strictly positive prior
$\mathbf{q} > 0$,
$D_\Delta(\mathbf{p} \Vert \mathbf{q}) \le \max_{i \in \Omega} (-\log_2 q_i)$. -/
theorem pragmaticInfo_le_sup'_neg_logb [Fintype Ω] [Nonempty Ω] {p q : Ω → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 < q i) (hpSum : ∑ i, p i = 1) :
    pragmaticInfo p q ≤ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ -Real.logb 2 (q i)) := by
  calc pragmaticInfo p q
      ≤ ∑ i : Ω, p i * (-Real.logb 2 (q i)) :=
        pragmaticInfo_le_sum_mul_neg_logb hp hq hpSum
    _ ≤ ∑ i : Ω, p i * Finset.univ.sup' Finset.univ_nonempty (fun j ↦ -Real.logb 2 (q j)) :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
          (Finset.le_sup' (fun j ↦ -Real.logb 2 (q j)) (Finset.mem_univ i)) (hp i)
    _ = Finset.univ.sup' Finset.univ_nonempty (fun j ↦ -Real.logb 2 (q j)) := by
        rw [← Finset.sum_mul, hpSum, one_mul]

/-- **Attainment of maximum pragmatic information by a pragmatically definitive message**: for any
strictly positive prior $\mathbf{q} > 0$ on a finite nonempty sample space $\Omega$, there exists
a pragmatically definitive probability distribution $\mathbf{p}$ attaining
$D_\Delta(\mathbf{p} \Vert \mathbf{q}) = \max_{i \in \Omega} (-\log_2 q_i)$. -/
theorem exists_isPragmaticallyDefinitive_pragmaticInfo_eq_sup' [Fintype Ω] [Nonempty Ω]
    {q : Ω → ℝ} (hq : ∀ i, 0 < q i) :
    ∃ p : Ω → ℝ, IsPragmaticallyDefinitive p ∧ (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧
      pragmaticInfo p q = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ -Real.logb 2 (q i)) := by
  classical
  obtain ⟨k, _, hk⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ -Real.logb 2 (q i))
  refine ⟨unitDist k, isPragmaticallyDefinitive_unitDist k, unitDist_nonneg k, sum_unitDist k, ?_⟩
  rw [pragmaticInfo_unitDist k (hq k), hk]

end PragmaticallyDefinitive

/-! ### Ensemble pragmatic information base definition -/

section EnsemblePragmaticInfo

variable {M Ω : Type*} [Fintype M] [Fintype Ω]

/-- **Ensemble pragmatic information**
$\Phi_\Delta(\mathcal{M}; \Omega) = \sum_{m \in \mathcal{M}} \varphi_m D_\Delta(\mathbf{p}_m \Vert
\mathbf{q})$ of a finite message ensemble $\mathcal{M}$ with message weights $\varphi : M \to
\mathbb{R}$, conditional posteriors $p : M \to \Omega \to \mathbb{R}$, and prior
$q : \Omega \to \mathbb{R}$. -/
def ensemblePragmaticInfo (φ : M → ℝ) (p : M → Ω → ℝ) (q : Ω → ℝ) : ℝ :=
  ∑ m : M, φ m * pragmaticInfo (p m) q

/-- Definitional unfolding of `ensemblePragmaticInfo`. -/
lemma ensemblePragmaticInfo_def (φ : M → ℝ) (p : M → Ω → ℝ) (q : Ω → ℝ) :
    ensemblePragmaticInfo φ p q = ∑ m : M, φ m * pragmaticInfo (p m) q := by rfl

/-- Double-sum expansion
$\Phi_\Delta(\mathcal{M}; \Omega) =
\sum_{i \in \Omega} \sum_{m \in \mathcal{M}} \varphi_m p_{i|m} \log_2(p_{i|m} / q_i)$. -/
lemma ensemblePragmaticInfo_eq_double_sum (φ : M → ℝ) (p : M → Ω → ℝ) (q : Ω → ℝ) :
    ensemblePragmaticInfo φ p q =
      ∑ i : Ω, ∑ m : M, φ m * p m i * Real.logb 2 (p m i / q i) := by
  rw [ensemblePragmaticInfo_def]
  simp_rw [pragmaticInfo_def, Finset.mul_sum, ← mul_assoc]
  exact Finset.sum_comm

end EnsemblePragmaticInfo

end Papers.arxiv_2403_12324

end
