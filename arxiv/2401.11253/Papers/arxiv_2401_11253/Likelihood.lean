module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mirko Navara, Jan Ševic,
   "Maximum Likelihood Estimators of Quantum Probabilities", arXiv:2401.11253 (v1),
   https://arxiv.org/abs/2401.11253. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Sec. 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2401_11253.Greechie
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Topology.Algebra.Polynomial

/-!
# Likelihood, Log-Likelihood, Existence/Uniqueness of MLE, Lemma 1, and Classical Models

This module formalizes the general likelihood theory from Section 4 and Section 10 of
Mirko Navara and Jan Ševic, *"Maximum Likelihood Estimators of Quantum Probabilities"*
(`arXiv:2401.11253v1`):

1. **Likelihood and log-likelihood**: `likelihood` ($L(p) = \prod_{x \in A} p(x)^{n(x)}$),
   `logLikelihood` ($\ell(p) = \sum_{x \in A^+} n(x) \ln p(x)$), `IsMLE`, and `ProbState.IsMLE`.
2. **Existence, positivity, and uniqueness of MLE**: compactness existence criterion
   `exists_isMLE_iff_exists_isProb`, strict positivity on observed outcomes and equivalence with
   log-likelihood maximization `isMLE_iff_isMaxOn_logLikelihood`, and strict-concavity uniqueness
   `eqOn_of_isMLE` / `existsUnique_probState_isMLE_of_forall_pos`.
3. **Lemma 1 and empirical optimality**: weighted log-sum inequality `sum_mul_log_le_empirical`,
   uniqueness `sum_mul_log_eq_empirical_iff`, constant-ratio equivalences
   `forall_eq_div_sum_iff_forall_div_eq` and `forall_eq_div_sum_iff_exists_forall_div_eq`, and
   multiplicative power-product bounds `prod_pow_le_empirical` and `prod_pow_eq_empirical_iff`.
4. **Classical single-operation systems**: closed-form unique empirical MLE
   `isMLE_classical_iff` and `existsUnique_probState_isMLE_classical`.

## Main declarations

- `likelihood`, `logLikelihood`, `IsMLE`, `ProbState.IsMLE`: likelihood, log-likelihood, and
  maximum likelihood estimation on hypergraphs.
- `exists_isMLE_iff_exists_isProb`, `isMLE_iff_isMaxOn_logLikelihood`,
  `eqOn_of_isMLE`, `existsUnique_probState_isMLE_of_forall_pos`: general existence, positivity,
  and strict-concavity uniqueness of MLEs.
- `sum_mul_log_le_empirical`, `sum_mul_log_eq_empirical_iff`,
  `forall_eq_div_sum_iff_forall_div_eq`, `forall_eq_div_sum_iff_exists_forall_div_eq`,
  `prod_pow_le_empirical`, `prod_pow_eq_empirical_iff`: Lemma 1 and its power-product form.
- `isMLE_classical_iff`, `existsUnique_probState_isMLE_classical`: closed-form empirical MLE on
  classical systems `classicalHypergraph A`.

## Source correspondence

- Section 4 (`\label{eq.likelihood}`, lines 326–336): `likelihood`, `logLikelihood`, `IsMLE`,
  `ProbState.IsMLE`, `isMLE_iff_isMaxOn_logLikelihood`.
- Section 4 (`(A, {A})`, lines 346–352): `isProb_classical_empirical`, `isMLE_classical_iff`,
  `existsUnique_probState_isMLE_classical`.
- Section 4, Lemma 1 (`\label{lemma}`, lines 356–372): `sum_mul_log_le_empirical`,
  `sum_mul_log_eq_empirical_iff`, `forall_eq_div_sum_iff_forall_div_eq`,
  `forall_eq_div_sum_iff_exists_forall_div_eq`, `prod_pow_le_empirical`,
  `prod_pow_eq_empirical_iff`.
- Section 10 (line 985, general existence and concavity uniqueness of MLE):
  `exists_isMLE_iff_exists_isProb`, `eqOn_of_isMLE`,
  `existsUnique_probState_isMLE_of_forall_pos`.

## Formalization Notes

- Section 4 (lines 330–335) and Section 10 (line 985) treat MLEs on finite Greechie diagrams as
  always existing with strictly positive maximum likelihood. Existence requires a non-empty
  probability state space (`exists_isMLE_iff_exists_isProb`), and positivity requires a state
  strictly positive on observed outcomes (`IsMLE.likelihood_pos_of_exists_pos`); see
  `Papers/arxiv_2401_11253/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2401_11253

open scoped Finset Hypergraph

section LikelihoodAndMLE

variable {α : Type*}

/-- The *likelihood* of a probability assignment `p : α → ℝ` on an outcome hypergraph `H` given
absolute outcome frequencies `n : α → ℕ` (Section 4, equation `(6)` / `\label{eq.likelihood}`,
line 328): $L(p) = \prod_{x \in A} p(x)^{n(x)}$. -/
noncomputable def likelihood (H : Hypergraph α) (n : α → ℕ) (p : α → ℝ) : ℝ :=
  ∏ᶠ x ∈ V(H), p x ^ n x

/-- Definitional unfolding of `likelihood`. -/
lemma likelihood_def (H : Hypergraph α) (n : α → ℕ) (p : α → ℝ) :
    likelihood H n p = ∏ᶠ x ∈ V(H), p x ^ n x := by rfl

/-- Finset-product representation of `likelihood` when `V(H)` is finite. -/
theorem likelihood_eq_prod_toFinset {H : Hypergraph α} (hV : V(H).Finite) (n : α → ℕ)
    (p : α → ℝ) :
    likelihood H n p = ∏ x ∈ hV.toFinset, p x ^ n x := by
  rw [likelihood_def, finprod_mem_eq_finite_toFinset_prod _ hV]

/-- `likelihood H n p` depends only on the values of `p` on `V(H)`. -/
theorem likelihood_congr {H : Hypergraph α} {n : α → ℕ} {p q : α → ℝ} (hpq : Set.EqOn p q V(H)) :
    likelihood H n p = likelihood H n q := by
  rw [likelihood_def, likelihood_def]
  exact finprod_mem_congr rfl fun x hx ↦ by rw [hpq hx]

/-- On a finite outcome hypergraph, the likelihood of any probability assignment `p` is
non-negative (`0 ≤ likelihood H n p`). -/
theorem likelihood_nonneg_of_isProb {H : Hypergraph α} (hV : V(H).Finite) (n : α → ℕ)
    {p : α → ℝ} (hp : IsProb H p) : 0 ≤ likelihood H n p := by
  rw [likelihood_eq_prod_toFinset hV]
  exact Finset.prod_nonneg fun x hx ↦ pow_nonneg (hp.nonneg (hV.mem_toFinset.mp hx)) (n x)

/-- On a finite outcome hypergraph, a probability assignment `p` has strictly positive likelihood
if and only if `0 < p x` for every outcome `x ∈ V(H)` with positive frequency `0 < n x`. -/
theorem likelihood_pos_iff_of_isProb {H : Hypergraph α} (hV : V(H).Finite) {n : α → ℕ}
    {p : α → ℝ} (hp : IsProb H p) :
    0 < likelihood H n p ↔ ∀ x ∈ V(H), 0 < n x → 0 < p x := by
  rw [likelihood_eq_prod_toFinset hV]
  constructor
  · intro hpos x hx hnx
    have hx' : x ∈ hV.toFinset := hV.mem_toFinset.mpr hx
    by_contra hnot
    have hpx0 : p x = 0 := le_antisymm (not_lt.mp hnot) (hp.nonneg hx)
    have hprod0 : ∏ y ∈ hV.toFinset, p y ^ n y = 0 :=
      Finset.prod_eq_zero hx' (by rw [hpx0, zero_pow (Nat.ne_of_gt hnx)])
    linarith
  · intro hall
    refine Finset.prod_pos fun x hx ↦ ?_
    rcases Nat.eq_zero_or_pos (n x) with hnx0 | hnx
    · rw [hnx0, pow_zero]; exact zero_lt_one
    · exact pow_pos (hall x (hV.mem_toFinset.mp hx) hnx) (n x)

/-- The *log-likelihood* of a probability assignment `p : α → ℝ` on an outcome hypergraph `H` given
absolute outcome frequencies `n : α → ℕ` (Section 4, lines 333–335):
$\ell(p) = \sum_{x \in A^+} n(x) \ln p(x)$, where $A^+ = \{x \in A \mid p(x) \ne 0\}$. -/
noncomputable def logLikelihood (H : Hypergraph α) (n : α → ℕ) (p : α → ℝ) : ℝ :=
  ∑ᶠ x ∈ {x ∈ V(H) | p x ≠ 0}, (n x : ℝ) * Real.log (p x)

/-- Definitional unfolding of `logLikelihood`. -/
lemma logLikelihood_def (H : Hypergraph α) (n : α → ℕ) (p : α → ℝ) :
    logLikelihood H n p = ∑ᶠ x ∈ {x ∈ V(H) | p x ≠ 0}, (n x : ℝ) * Real.log (p x) := by rfl

/-- Filtered Finset-sum representation of `logLikelihood` over
$A^+ = \{x \in V(H) \mid p(x) \ne 0\}$ when `V(H)` is finite. -/
theorem logLikelihood_eq_sum_filter {H : Hypergraph α} (hV : V(H).Finite) (n : α → ℕ)
    (p : α → ℝ) :
    logLikelihood H n p = ∑ x ∈ hV.toFinset with p x ≠ 0, (n x : ℝ) * Real.log (p x) := by
  classical
  have hVp : {x ∈ V(H) | p x ≠ 0}.Finite := hV.subset fun _ h ↦ h.1
  rw [logLikelihood_def, finsum_mem_eq_finite_toFinset_sum _ hVp]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext x; simp

/-- Unfiltered Finset-sum representation of `logLikelihood` over `hV.toFinset`. -/
theorem logLikelihood_eq_sum_toFinset {H : Hypergraph α} (hV : V(H).Finite) (n : α → ℕ)
    (p : α → ℝ) :
    logLikelihood H n p = ∑ x ∈ hV.toFinset, (n x : ℝ) * Real.log (p x) := by
  classical
  rw [logLikelihood_eq_sum_filter hV, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hpx : p x = 0 <;> simp [hpx]

/-- `logLikelihood H n p` depends only on the values of `p` on `V(H)`. -/
theorem logLikelihood_congr {H : Hypergraph α} {n : α → ℕ} {p q : α → ℝ}
    (hpq : Set.EqOn p q V(H)) :
    logLikelihood H n p = logLikelihood H n q := by
  rw [logLikelihood_def, logLikelihood_def]
  have hset : {x ∈ V(H) | p x ≠ 0} = {x ∈ V(H) | q x ≠ 0} := by
    ext x; exact and_congr_right fun hx ↦ by rw [hpq hx]
  exact finsum_mem_congr hset fun x hx ↦ by rw [hpq hx.1]

/-- When `V(H)` is finite and `0 < p x` for all `x ∈ V(H)` with `0 < n x`, the log-likelihood
equals the natural logarithm of the likelihood: $\ell(p) = \ln L(p)$ (Section 4, line 333). -/
theorem logLikelihood_eq_log_likelihood {H : Hypergraph α} (hV : V(H).Finite) {n : α → ℕ}
    {p : α → ℝ} (hpos : ∀ x ∈ V(H), 0 < n x → 0 < p x) :
    logLikelihood H n p = Real.log (likelihood H n p) := by
  rw [logLikelihood_eq_sum_toFinset hV, likelihood_eq_prod_toFinset hV, Real.log_prod]
  · refine Finset.sum_congr rfl fun x _ ↦ by rw [Real.log_pow]
  · intro x hx
    rcases Nat.eq_zero_or_pos (n x) with hnx0 | hnx
    · rw [hnx0, pow_zero]; exact one_ne_zero
    · exact pow_ne_zero (n x) (hpos x (hV.mem_toFinset.mp hx) hnx).ne'

/-- Exponential of the log-likelihood recovers the likelihood when `0 < p x` for all `x ∈ V(H)`
with `0 < n x`. -/
theorem exp_logLikelihood_eq_likelihood {H : Hypergraph α} (hV : V(H).Finite) {n : α → ℕ}
    {p : α → ℝ} (hp : IsProb H p) (hpos : ∀ x ∈ V(H), 0 < n x → 0 < p x) :
    Real.exp (logLikelihood H n p) = likelihood H n p := by
  rw [logLikelihood_eq_log_likelihood hV hpos,
    Real.exp_log ((likelihood_pos_iff_of_isProb hV hp).mpr hpos)]

/-- A probability assignment `p : α → ℝ` is a *maximum likelihood estimator* (MLE) on `H` for
frequencies `n : α → ℕ` (Section 4, lines 326–329) if `IsProb H p` and
`likelihood H n q ≤ likelihood H n p` for every `q` satisfying `IsProb H q`. -/
def IsMLE (H : Hypergraph α) (n : α → ℕ) (p : α → ℝ) : Prop :=
  IsProb H p ∧ ∀ q : α → ℝ, IsProb H q → likelihood H n q ≤ likelihood H n p

/-- Definitional unfolding of `IsMLE`. -/
lemma isMLE_def (H : Hypergraph α) (n : α → ℕ) (p : α → ℝ) :
    IsMLE H n p ↔ IsProb H p ∧ ∀ q : α → ℝ, IsProb H q → likelihood H n q ≤ likelihood H n p := by
  rfl

@[simp, grind =]
theorem isMLE_iff {H : Hypergraph α} {n : α → ℕ} {p : α → ℝ} :
    IsMLE H n p ↔ IsProb H p ∧ ∀ q : α → ℝ, IsProb H q → likelihood H n q ≤ likelihood H n p := by
  rfl

/-- Every maximum likelihood estimator `p` is a valid probability assignment (`IsProb H p`). -/
theorem IsMLE.isProb {H : Hypergraph α} {n : α → ℕ} {p : α → ℝ} (h : IsMLE H n p) :
    IsProb H p := h.1

/-- An MLE maximizes `likelihood H n` among all valid probability assignments on `H`. -/
theorem IsMLE.le {H : Hypergraph α} {n : α → ℕ} {p q : α → ℝ} (h : IsMLE H n p)
    (hq : IsProb H q) : likelihood H n q ≤ likelihood H n p := h.2 q hq

/-- `IsMLE H n p` depends only on the values of `p` on `V(H)`. -/
theorem IsMLE.congr {H : Hypergraph α} {n : α → ℕ} {p₁ p₂ : α → ℝ}
    (hp : Set.EqOn p₁ p₂ V(H)) : IsMLE H n p₁ ↔ IsMLE H n p₂ := by
  rw [isMLE_iff, isMLE_iff, IsProb.congr hp, likelihood_congr hp]

/-- Bundled state predicate: `s : ProbState H` is a maximum likelihood estimator for `n` if its
zero-extension `s.extend` satisfies `IsMLE H n s.extend`. -/
def ProbState.IsMLE {H : Hypergraph α} (n : α → ℕ) (s : ProbState H) : Prop :=
  Papers.arxiv_2401_11253.IsMLE H n s.extend

/-- Definitional unfolding of `ProbState.IsMLE`. -/
lemma ProbState.isMLE_def {H : Hypergraph α} (n : α → ℕ) (s : ProbState H) :
    s.IsMLE n ↔ Papers.arxiv_2401_11253.IsMLE H n s.extend := by rfl

@[simp, grind =]
theorem ProbState.isMLE_iff {H : Hypergraph α} {n : α → ℕ} {s : ProbState H} :
    s.IsMLE n ↔ ∀ q : α → ℝ, IsProb H q → likelihood H n q ≤ likelihood H n s.extend := by
  rw [ProbState.isMLE_def, Papers.arxiv_2401_11253.isMLE_iff, and_iff_right s.isProb_extend]

/-- **General existence of Maximum Likelihood Estimators** (Section 10, line 985):
on any hypergraph `H` with finite vertex set `V(H)`, a maximum likelihood estimator for arbitrary
sample frequencies `n : α → ℕ` exists if and only if `H` admits at least one probability
assignment. -/
theorem exists_isMLE_iff_exists_isProb {H : Hypergraph α} (hV : V(H).Finite) (n : α → ℕ) :
    (∃ p : α → ℝ, IsMLE H n p) ↔ ∃ p : α → ℝ, IsProb H p := by
  classical
  refine ⟨fun ⟨p, hp⟩ ↦ ⟨p, hp.1⟩, fun ⟨p₀, hp₀⟩ ↦ ?_⟩
  set V₀ := hV.toFinset
  set hEf := H.finite_edgeSet_of_finite_vertexSet hV
  set E₀ := hEf.toFinset
  let Bf : Set α → Finset V₀ := fun B ↦ Finset.univ.filter (fun v : V₀ ↦ (v : α) ∈ B)
  let box : Set (V₀ → ℝ) := Set.pi Set.univ fun _ : V₀ ↦ Set.Icc (0 : ℝ) 1
  let aff : Set (V₀ → ℝ) := ⋂ B ∈ E₀, {f : V₀ → ℝ | ∑ v ∈ Bf B, f v = 1}
  let S : Set (V₀ → ℝ) := box ∩ aff
  have hS_compact : IsCompact S :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).inter_right
      (isClosed_biInter fun B _ ↦ isClosed_eq (by fun_prop) continuous_const)
  have hsum_restrict : ∀ (q : α → ℝ) {B : Set α} (hB : B ∈ E(H)),
      ∑ v ∈ Bf B, q (v : α) = ∑ y ∈ (H.finite_of_mem_edgeSet hV hB).toFinset, q y := by
    intro q B hB
    refine Finset.sum_bij (fun (v : V₀) _ ↦ (v : α))
      (fun v hv ↦ (H.finite_of_mem_edgeSet hV hB).mem_toFinset.mpr (Finset.mem_filter.mp hv).2)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun y hy ↦ ?_) (fun _ _ ↦ rfl)
    have hyB : y ∈ B := (H.finite_of_mem_edgeSet hV hB).mem_toFinset.mp hy
    have hyV : y ∈ V₀ := hV.mem_toFinset.mpr (H.mem_vertexSet_of_mem_edgeSet hB hyB)
    exact ⟨⟨y, hyV⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyB⟩, rfl⟩
  have hmem_S_of_isProb : ∀ {q : α → ℝ}, IsProb H q → (fun v : V₀ ↦ q (v : α)) ∈ S := by
    intro q hq
    refine ⟨fun v _ ↦ hq.mem_Icc (hV.mem_toFinset.mp v.2), Set.mem_iInter₂.mpr fun B hBE₀ ↦ ?_⟩
    have hB : B ∈ E(H) := hEf.mem_toFinset.mp hBE₀
    change ∑ v ∈ Bf B, q (v : α) = 1
    rw [hsum_restrict q hB, ((isProb_iff_sum_toFinset hV).mp hq).2 B hB]
  let L : (V₀ → ℝ) → ℝ := fun f ↦ ∏ v : V₀, f v ^ n (v : α)
  have hL_cont : Continuous L := by fun_prop
  obtain ⟨f, hfS, hfmax⟩ := hS_compact.exists_isMaxOn
    ⟨fun v : V₀ ↦ p₀ (v : α), hmem_S_of_isProb hp₀⟩ hL_cont.continuousOn
  let p : α → ℝ := fun x ↦ if hx : x ∈ V₀ then f ⟨x, hx⟩ else 0
  have hp_eq : ∀ v : V₀, p (v : α) = f v := fun v ↦ by simp [p, v.2]
  have hL_eq : ∀ (q : α → ℝ), likelihood H n q = L (fun v : V₀ ↦ q (v : α)) := fun q ↦ by
    rw [likelihood_eq_prod_toFinset hV]
    exact (Finset.prod_coe_sort V₀ (fun x ↦ q x ^ n x)).symm
  have hp_prob : IsProb H p := by
    rw [isProb_iff_sum_toFinset hV]
    refine ⟨fun x hx ↦ ?_, fun B hB ↦ ?_⟩
    · have hxV₀ : x ∈ V₀ := hV.mem_toFinset.mpr hx
      simpa only [p, hxV₀, ↓reduceDIte] using hfS.1 ⟨x, hxV₀⟩ (Set.mem_univ _)
    · rw [← hsum_restrict p hB, Finset.sum_congr rfl fun v _ ↦ hp_eq v]
      exact Set.mem_iInter₂.mp hfS.2 B (hEf.mem_toFinset.mpr hB)
  refine ⟨p, hp_prob, fun q hq ↦ ?_⟩
  rw [hL_eq q, hL_eq p, show (fun v : V₀ ↦ p (v : α)) = f from funext hp_eq]
  exact hfmax (hmem_S_of_isProb hq)

/-- If `H` has a finite vertex set and admits at least one probability assignment `p₀` that is
strictly positive on all outcomes with positive frequency, then every MLE `p` has strictly
positive likelihood (`0 < likelihood H n p`, Section 4, line 330). -/
theorem IsMLE.likelihood_pos_of_exists_pos {H : Hypergraph α} (hV : V(H).Finite) {n : α → ℕ}
    {p : α → ℝ} (hmle : IsMLE H n p)
    (hex : ∃ p₀ : α → ℝ, IsProb H p₀ ∧ ∀ x ∈ V(H), 0 < n x → 0 < p₀ x) :
    0 < likelihood H n p := by
  obtain ⟨p₀, hp₀, hpos₀⟩ := hex
  exact lt_of_lt_of_le ((likelihood_pos_iff_of_isProb hV hp₀).mpr hpos₀) (hmle.le hp₀)

/-- If `H` has a finite vertex set and admits at least one probability assignment `p₀` that is
strictly positive on all outcomes with positive frequency, then every MLE `p` assigns strictly
positive probability `0 < p x` to every outcome `x ∈ V(H)` with `0 < n x`. -/
theorem IsMLE.pos_of_exists_pos {H : Hypergraph α} (hV : V(H).Finite) {n : α → ℕ}
    {p : α → ℝ} (hmle : IsMLE H n p)
    (hex : ∃ p₀ : α → ℝ, IsProb H p₀ ∧ ∀ x ∈ V(H), 0 < n x → 0 < p₀ x) :
    ∀ x ∈ V(H), 0 < n x → 0 < p x :=
  (likelihood_pos_iff_of_isProb hV hmle.isProb).mp (hmle.likelihood_pos_of_exists_pos hV hex)

/-- **Equivalence between likelihood and log-likelihood maximization** (Section 4, lines 330–335):
when `V(H)` is finite and there exists a probability assignment strictly positive on the observed
outcomes, a probability assignment `p` (`IsProb H p`) is an MLE if and only if it is strictly
positive on the observed outcomes and maximizes `logLikelihood H n` among all such probability
assignments. -/
theorem isMLE_iff_isMaxOn_logLikelihood {H : Hypergraph α} (hV : V(H).Finite) {n : α → ℕ}
    (hex : ∃ p₀ : α → ℝ, IsProb H p₀ ∧ ∀ x ∈ V(H), 0 < n x → 0 < p₀ x)
    {p : α → ℝ} (hp : IsProb H p) :
    IsMLE H n p ↔
      (∀ x ∈ V(H), 0 < n x → 0 < p x) ∧
        ∀ q : α → ℝ, IsProb H q → (∀ x ∈ V(H), 0 < n x → 0 < q x) →
          logLikelihood H n q ≤ logLikelihood H n p := by
  constructor
  · intro hmle
    have hpos_p : ∀ x ∈ V(H), 0 < n x → 0 < p x := hmle.pos_of_exists_pos hV hex
    refine ⟨hpos_p, fun q hq hpos_q ↦ ?_⟩
    rw [logLikelihood_eq_log_likelihood hV hpos_q, logLikelihood_eq_log_likelihood hV hpos_p]
    exact Real.log_le_log ((likelihood_pos_iff_of_isProb hV hq).mpr hpos_q) (hmle.le hq)
  · rintro ⟨hpos_p, hlog⟩
    refine ⟨hp, fun q hq ↦ ?_⟩
    by_cases hpos_q : ∀ x ∈ V(H), 0 < n x → 0 < q x
    · rw [← exp_logLikelihood_eq_likelihood hV hq hpos_q,
        ← exp_logLikelihood_eq_likelihood hV hp hpos_p]
      exact Real.exp_le_exp.mpr (hlog q hq hpos_q)
    · have hnot : ¬ 0 < likelihood H n q :=
        fun hpos ↦ hpos_q ((likelihood_pos_iff_of_isProb hV hq).mp hpos)
      exact (not_lt.mp hnot).trans (likelihood_nonneg_of_isProb hV n hp)

private lemma isProb_midpoint {H : Hypergraph α} (hV : V(H).Finite) {p₁ p₂ : α → ℝ}
    (hp₁ : IsProb H p₁) (hp₂ : IsProb H p₂) :
    IsProb H (fun x ↦ (p₁ x + p₂ x) / 2) := by
  rw [isProb_iff_sum_toFinset hV]
  refine ⟨fun x hx ↦ ⟨by linarith [hp₁.nonneg hx, hp₂.nonneg hx],
      by linarith [hp₁.le_one hx, hp₂.le_one hx]⟩, fun B hB ↦ ?_⟩
  have h1 := ((isProb_iff_sum_toFinset hV).mp hp₁).2 B hB
  have h2 := ((isProb_iff_sum_toFinset hV).mp hp₂).2 B hB
  rw [← Finset.sum_div, Finset.sum_add_distrib, h1, h2]
  norm_num

/-- **Strict-concavity uniqueness on observed outcomes** (Section 10, line 834 & line 985):
if `V(H)` is finite and `H` admits a probability assignment strictly positive on all outcomes with
`0 < n x`, then any two MLEs `p₁, p₂` for `n` agree on `{x ∈ V(H) | 0 < n x}`. -/
theorem eqOn_of_isMLE {H : Hypergraph α} (hV : V(H).Finite) {n : α → ℕ}
    (hex : ∃ p₀ : α → ℝ, IsProb H p₀ ∧ ∀ x ∈ V(H), 0 < n x → 0 < p₀ x)
    {p₁ p₂ : α → ℝ} (hm₁ : IsMLE H n p₁) (hm₂ : IsMLE H n p₂) :
    Set.EqOn p₁ p₂ {x ∈ V(H) | 0 < n x} := by
  intro x₀ hx₀
  by_contra hne
  have hp₁_pos : ∀ x ∈ V(H), 0 < n x → 0 < p₁ x := hm₁.pos_of_exists_pos hV hex
  have hp₂_pos : ∀ x ∈ V(H), 0 < n x → 0 < p₂ x := hm₂.pos_of_exists_pos hV hex
  let q : α → ℝ := fun x ↦ (p₁ x + p₂ x) / 2
  have hq_prob : IsProb H q := isProb_midpoint hV hm₁.isProb hm₂.isProb
  have hq_pos : ∀ x ∈ V(H), 0 < n x → 0 < q x := fun x hx hnx ↦
    half_pos (add_pos (hp₁_pos x hx hnx) (hp₂_pos x hx hnx))
  have hle_pt : ∀ x ∈ hV.toFinset,
      (n x : ℝ) * ((Real.log (p₁ x) + Real.log (p₂ x)) / 2) ≤
        (n x : ℝ) * Real.log (q x) := by
    intro x hx
    rcases Nat.eq_zero_or_pos (n x) with hnx0 | hnx
    · simp [hnx0]
    · refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have h1 := hp₁_pos x (hV.mem_toFinset.mp hx) hnx
      have h2 := hp₂_pos x (hV.mem_toFinset.mp hx) hnx
      by_cases heq : p₁ x = p₂ x
      · simp [q, heq]
      · have hstrict := strictConcaveOn_log_Ioi.2 h1 h2 heq
          (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
        have hqeq : q x = (1 / 2 : ℝ) * p₁ x + (1 / 2 : ℝ) * p₂ x := by dsimp [q]; ring
        have havg : (Real.log (p₁ x) + Real.log (p₂ x)) / 2 =
            (1 / 2 : ℝ) • Real.log (p₁ x) + (1 / 2 : ℝ) • Real.log (p₂ x) := by
          simp [smul_eq_mul]; ring
        rw [hqeq, havg]
        exact hstrict.le
  have hlt_x0 :
      (n x₀ : ℝ) * ((Real.log (p₁ x₀) + Real.log (p₂ x₀)) / 2) <
        (n x₀ : ℝ) * Real.log (q x₀) := by
    have h1 := hp₁_pos x₀ hx₀.1 hx₀.2
    have h2 := hp₂_pos x₀ hx₀.1 hx₀.2
    have hstrict := strictConcaveOn_log_Ioi.2 h1 h2 hne
      (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
    have hqeq : q x₀ = (1 / 2 : ℝ) * p₁ x₀ + (1 / 2 : ℝ) * p₂ x₀ := by dsimp [q]; ring
    have havg : (Real.log (p₁ x₀) + Real.log (p₂ x₀)) / 2 =
        (1 / 2 : ℝ) • Real.log (p₁ x₀) + (1 / 2 : ℝ) • Real.log (p₂ x₀) := by
      simp [smul_eq_mul]; ring
    rw [hqeq, havg]
    exact mul_lt_mul_of_pos_left hstrict (by exact_mod_cast hx₀.2)
  have hsum_lt :
      (logLikelihood H n p₁ + logLikelihood H n p₂) / 2 < logLikelihood H n q := by
    rw [logLikelihood_eq_sum_toFinset hV, logLikelihood_eq_sum_toFinset hV,
      logLikelihood_eq_sum_toFinset hV]
    have hlhs :
        (∑ x ∈ hV.toFinset, (n x : ℝ) * Real.log (p₁ x) +
          ∑ x ∈ hV.toFinset, (n x : ℝ) * Real.log (p₂ x)) / 2 =
          ∑ x ∈ hV.toFinset, (n x : ℝ) * ((Real.log (p₁ x) + Real.log (p₂ x)) / 2) := by
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hlhs]
    exact Finset.sum_lt_sum hle_pt ⟨x₀, hV.mem_toFinset.mpr hx₀.1, hlt_x0⟩
  have hm₁_log := ((isMLE_iff_isMaxOn_logLikelihood hV hex hm₁.isProb).mp hm₁).2 q hq_prob hq_pos
  have hm₂_log := ((isMLE_iff_isMaxOn_logLikelihood hV hex hm₂.isProb).mp hm₂).2 q hq_prob hq_pos
  linarith

/-- **Existence and uniqueness of MLE under positive frequencies and a positive state**
(Section 4, line 340 & Section 10, line 985): if `V(H)` is finite, all outcomes in `V(H)` have
positive frequency `0 < n x`, and `H` admits at least one strictly positive probability assignment,
then there exists a unique bundled probability state `s : ProbState H` that is an MLE for `n`. -/
theorem existsUnique_probState_isMLE_of_forall_pos {H : Hypergraph α} (hV : V(H).Finite)
    {n : α → ℕ} (hn : ∀ x ∈ V(H), 0 < n x)
    (hex : ∃ p₀ : α → ℝ, IsProb H p₀ ∧ ∀ x ∈ V(H), 0 < p₀ x) :
    ∃! s : ProbState H, s.IsMLE n := by
  obtain ⟨p₀, hp₀, hpos₀⟩ := hex
  have hex' : ∃ q₀ : α → ℝ, IsProb H q₀ ∧ ∀ x ∈ V(H), 0 < n x → 0 < q₀ x :=
    ⟨p₀, hp₀, fun x hx _ ↦ hpos₀ x hx⟩
  obtain ⟨p, hm⟩ := (exists_isMLE_iff_exists_isProb hV n).mpr ⟨p₀, hp₀⟩
  let s : ProbState H := ProbState.ofIsProb hm.isProb
  refine ⟨s, ?_, fun t ht ↦ ?_⟩
  · dsimp only
    rw [ProbState.isMLE_def, IsMLE.congr (ProbState.eqOn_extend_ofIsProb hm.isProb)]
    exact hm
  · have heq := eqOn_of_isMLE hV hex' ht (by
      rw [← ProbState.isMLE_def]
      rwa [ProbState.isMLE_def, IsMLE.congr (ProbState.eqOn_extend_ofIsProb hm.isProb)])
    ext ⟨x, hx⟩
    have hxt := heq ⟨hx, hn x hx⟩
    rw [t.extend_of_mem hx, s.extend_of_mem hx] at hxt
    exact hxt

end LikelihoodAndMLE

section LemmaOneAndClassicalModel

variable {ι α : Type*}

private lemma sum_mul_log_sub_empirical_eq {s : Finset ι} (hs : s.Nonempty) {w p : ι → ℝ}
    (hw : ∀ i ∈ s, 0 < w i) (hp_pos : ∀ i ∈ s, 0 < p i) (hp_sum : ∑ i ∈ s, p i = 1) :
    (∑ i ∈ s, w i * Real.log (w i / ∑ j ∈ s, w j)) - (∑ i ∈ s, w i * Real.log (p i)) =
      (∑ i ∈ s, w i * Real.log (w i / p i)) -
        (∑ i ∈ s, w i) * Real.log ((∑ i ∈ s, w i) / ∑ i ∈ s, p i) := by
  have hW : 0 < ∑ j ∈ s, w j := Finset.sum_pos hw hs
  rw [hp_sum, div_one, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Real.log_div (hw i hi).ne' hW.ne', Real.log_div (hw i hi).ne' (hp_pos i hi).ne']
  ring

/-- **Lemma 1, inequality** (Section 4, lines 356–366):
for a non-empty finite index set `s`, positive weights `w i > 0`, and positive probabilities
`p i > 0` with `∑ i ∈ s, p i = 1`, the weighted log-sum $\sum_{i \in s} w_i \ln p_i$ is bounded
above by its value at the empirical distribution $p_i = w_i / \sum_{j \in s} w_j$. -/
theorem sum_mul_log_le_empirical {s : Finset ι} (hs : s.Nonempty) {w p : ι → ℝ}
    (hw : ∀ i ∈ s, 0 < w i) (hp_pos : ∀ i ∈ s, 0 < p i) (hp_sum : ∑ i ∈ s, p i = 1) :
    ∑ i ∈ s, w i * Real.log (p i) ≤ ∑ i ∈ s, w i * Real.log (w i / ∑ j ∈ s, w j) := by
  linarith [InformationTheory.sum_mul_log_div_le hs (fun i hi ↦ (hw i hi).le) hp_pos,
    sum_mul_log_sub_empirical_eq hs hw hp_pos hp_sum]

/-- **Lemma 1, uniqueness of maximizer** (Section 4, lines 356–366):
for a non-empty finite index set `s`, positive weights `w i > 0`, and positive probabilities
`p i > 0` with `∑ i ∈ s, p i = 1`, equality
$\sum_{i \in s} w_i \ln p_i = \sum_{i \in s} w_i \ln(w_i / \sum_{j \in s} w_j)$ holds if and only
if $p_i = w_i / \sum_{j \in s} w_j$ for all $i \in s$. -/
theorem sum_mul_log_eq_empirical_iff {s : Finset ι} (hs : s.Nonempty) {w p : ι → ℝ}
    (hw : ∀ i ∈ s, 0 < w i) (hp_pos : ∀ i ∈ s, 0 < p i) (hp_sum : ∑ i ∈ s, p i = 1) :
    (∑ i ∈ s, w i * Real.log (p i) = ∑ i ∈ s, w i * Real.log (w i / ∑ j ∈ s, w j)) ↔
      ∀ i ∈ s, p i = w i / ∑ j ∈ s, w j := by
  have hW : 0 < ∑ j ∈ s, w j := Finset.sum_pos hw hs
  have hdiff := sum_mul_log_sub_empirical_eq hs hw hp_pos hp_sum
  have heq :
      (∑ i ∈ s, w i * Real.log (p i) = ∑ i ∈ s, w i * Real.log (w i / ∑ j ∈ s, w j)) ↔
        (∑ i ∈ s, w i) * Real.log ((∑ i ∈ s, w i) / ∑ i ∈ s, p i) =
          ∑ i ∈ s, w i * Real.log (w i / p i) :=
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [heq, InformationTheory.sum_mul_log_div_eq_iff hs (fun i hi ↦ (hw i hi).le) hp_pos]
  refine forall₂_congr fun i _ ↦ ?_
  rw [hp_sum, mul_one, eq_div_iff hW.ne', eq_comm]

/-- **Lemma 1, constant-ratio equivalence** (Section 4, lines 363–371):
for positive weights `w i > 0` and positive probabilities `p i > 0` on a non-empty finite set `s`,
$p_i = w_i / \sum_{j \in s} w_j$ for all $i \in s$ if and only if $w_i / p_i = \sum_{j \in s} w_j$
for all $i \in s$. -/
theorem forall_eq_div_sum_iff_forall_div_eq {s : Finset ι} (hs : s.Nonempty) {w p : ι → ℝ}
    (hw : ∀ i ∈ s, 0 < w i) (hp_pos : ∀ i ∈ s, 0 < p i) :
    (∀ i ∈ s, p i = w i / ∑ j ∈ s, w j) ↔ ∀ i ∈ s, w i / p i = ∑ j ∈ s, w j := by
  have hW : (∑ j ∈ s, w j) ≠ 0 := (Finset.sum_pos hw hs).ne'
  refine forall₂_congr fun i hi ↦ ?_
  rw [eq_div_iff hW, div_eq_iff (hp_pos i hi).ne', mul_comm (p i), eq_comm]

/-- **Lemma 1, existence of common ratio** (Section 4, lines 367–371):
under `∑ i ∈ s, p i = 1`, $p_i = w_i / \sum_{j \in s} w_j$ for all $i \in s$ if and only if the
ratio $w_i / p_i$ is equal to a common constant $c$ for all $i \in s$. -/
theorem forall_eq_div_sum_iff_exists_forall_div_eq {s : Finset ι} (hs : s.Nonempty) {w p : ι → ℝ}
    (hw : ∀ i ∈ s, 0 < w i) (hp_pos : ∀ i ∈ s, 0 < p i) (hp_sum : ∑ i ∈ s, p i = 1) :
    (∀ i ∈ s, p i = w i / ∑ j ∈ s, w j) ↔ ∃ c : ℝ, ∀ i ∈ s, w i / p i = c := by
  rw [forall_eq_div_sum_iff_forall_div_eq hs hw hp_pos]
  refine ⟨fun h ↦ ⟨∑ j ∈ s, w j, h⟩, fun ⟨c, hc⟩ i hi ↦ ?_⟩
  have hmul : ∀ j ∈ s, w j = c * p j := fun j hj ↦
    (div_eq_iff (hp_pos j hj).ne').mp (hc j hj)
  have hsum : ∑ j ∈ s, w j = c := by
    rw [Finset.sum_congr rfl hmul, ← Finset.mul_sum, hp_sum, mul_one]
  rw [hsum, hc i hi]

private lemma prod_pow_filter_pos_eq (s : Finset ι) (n : ι → ℕ) (f : ι → ℝ) :
    ∏ i ∈ s, f i ^ n i = ∏ i ∈ s.filter (fun i ↦ 0 < n i), f i ^ n i := by
  rw [← Finset.prod_filter_mul_prod_filter_not s (fun i ↦ 0 < n i)]
  have h1 : ∏ i ∈ s with ¬ 0 < n i, f i ^ n i = 1 :=
    Finset.prod_eq_one fun i hi ↦ by
      rw [Finset.mem_filter, not_lt, Nat.le_zero] at hi
      rw [hi.2, pow_zero]
  rw [h1, mul_one]

private lemma sum_cast_filter_pos_eq (s : Finset ι) (n : ι → ℕ) :
    ∑ j ∈ s.filter (fun j ↦ 0 < n j), (n j : ℝ) = ∑ j ∈ s, (n j : ℝ) := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases Nat.eq_zero_or_pos (n j) with h0 | hpos
  · simp [h0]
  · simp [hpos]

private lemma exp_sum_mul_log_eq_prod_pow {s : Finset ι} (n : ι → ℕ) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 < f i) :
    Real.exp (∑ i ∈ s, (n i : ℝ) * Real.log (f i)) = ∏ i ∈ s, f i ^ n i := by
  rw [Real.exp_sum]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [← Real.log_pow, Real.exp_log (pow_pos (hf i hi) (n i))]

/-- **Power-product empirical likelihood bound** (multiplicative form of Lemma 1 for natural-number
frequencies `n : ι → ℕ` with `0 < ∑ j ∈ s, n j` and non-negative probabilities `0 ≤ p i` summing
to `1`): $\prod_{i \in s} p_i^{n_i} \le \prod_{i \in s} (n_i / \sum_{j \in s} n_j)^{n_i}$. -/
theorem prod_pow_le_empirical {s : Finset ι} {n : ι → ℕ} (hn : 0 < ∑ j ∈ s, n j)
    {p : ι → ℝ} (hp_nonneg : ∀ i ∈ s, 0 ≤ p i) (hp_sum : ∑ i ∈ s, p i = 1) :
    ∏ i ∈ s, p i ^ n i ≤ ∏ i ∈ s, ((n i : ℝ) / ∑ j ∈ s, (n j : ℝ)) ^ n i := by
  set sPos := s.filter (fun i ↦ 0 < n i)
  set W : ℝ := ∑ j ∈ s, (n j : ℝ)
  have hW_pos : 0 < W := by dsimp [W]; exact_mod_cast hn
  have hsPos_ne : sPos.Nonempty := by
    obtain ⟨j, hj, hnj⟩ := Finset.sum_pos_iff.mp hn
    exact ⟨j, Finset.mem_filter.mpr ⟨hj, hnj⟩⟩
  have hW_eq : ∑ j ∈ sPos, (n j : ℝ) = W := sum_cast_filter_pos_eq s n
  rw [prod_pow_filter_pos_eq s n p, prod_pow_filter_pos_eq s n (fun i ↦ (n i : ℝ) / W)]
  by_cases hpos : ∀ i ∈ sPos, 0 < p i
  · set P : ℝ := ∑ i ∈ sPos, p i
    have hP_pos : 0 < P := Finset.sum_pos hpos hsPos_ne
    have hP_le : P ≤ 1 := by
      rw [← hp_sum]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ s)
        fun i hi _ ↦ hp_nonneg i hi
    let q : ι → ℝ := fun i ↦ p i / P
    have hq_pos : ∀ i ∈ sPos, 0 < q i := fun i hi ↦ div_pos (hpos i hi) hP_pos
    have hq_sum : ∑ i ∈ sPos, q i = 1 := by dsimp [q]; rw [← Finset.sum_div, div_self hP_pos.ne']
    have hw_pos : ∀ i ∈ sPos, 0 < (n i : ℝ) := fun i hi ↦ by
      exact_mod_cast (Finset.mem_filter.mp hi).2
    have hlog₁ : ∑ i ∈ sPos, (n i : ℝ) * Real.log (p i) ≤
        ∑ i ∈ sPos, (n i : ℝ) * Real.log (q i) := by
      refine Finset.sum_le_sum fun i hi ↦
        mul_le_mul_of_nonneg_left (Real.log_le_log (hpos i hi) ?_) (hw_pos i hi).le
      have hmul : P * q i = p i := mul_div_cancel₀ (p i) hP_pos.ne'
      nlinarith [hq_pos i hi, hP_le]
    have hlog₂ := sum_mul_log_le_empirical hsPos_ne hw_pos hq_pos hq_sum
    rw [hW_eq] at hlog₂
    rw [← exp_sum_mul_log_eq_prod_pow n hpos,
      ← exp_sum_mul_log_eq_prod_pow n (fun i hi ↦ div_pos (hw_pos i hi) hW_pos)]
    exact Real.exp_le_exp.mpr (hlog₁.trans hlog₂)
  · push Not at hpos
    obtain ⟨i₀, hi₀, hpi₀⟩ := hpos
    have hi₀_s : i₀ ∈ s := (Finset.mem_filter.mp hi₀).1
    have hni₀ : 0 < n i₀ := (Finset.mem_filter.mp hi₀).2
    have hpi₀_eq : p i₀ = 0 := le_antisymm hpi₀ (hp_nonneg i₀ hi₀_s)
    have hlhs0 : ∏ i ∈ sPos, p i ^ n i = 0 :=
      Finset.prod_eq_zero hi₀ (by rw [hpi₀_eq, zero_pow (Nat.ne_of_gt hni₀)])
    rw [hlhs0]
    exact Finset.prod_nonneg fun i _ ↦
      pow_nonneg (div_nonneg (Nat.cast_nonneg _) hW_pos.le) (n i)

/-- **Uniqueness of the empirical power-product maximizer**:
for natural-number frequencies `n : ι → ℕ` with `0 < ∑ j ∈ s, n j` and non-negative probabilities
`0 ≤ p i` with `∑ i ∈ s, p i = 1`, equality
$\prod_{i \in s} p_i^{n_i} = \prod_{i \in s} (n_i / \sum_{j \in s} n_j)^{n_i}$ holds if and only
if $p_i = n_i / \sum_{j \in s} n_j$ for all $i \in s$. -/
theorem prod_pow_eq_empirical_iff {s : Finset ι} {n : ι → ℕ} (hn : 0 < ∑ j ∈ s, n j)
    {p : ι → ℝ} (hp_nonneg : ∀ i ∈ s, 0 ≤ p i) (hp_sum : ∑ i ∈ s, p i = 1) :
    (∏ i ∈ s, p i ^ n i = ∏ i ∈ s, ((n i : ℝ) / ∑ j ∈ s, (n j : ℝ)) ^ n i) ↔
      ∀ i ∈ s, p i = (n i : ℝ) / ∑ j ∈ s, (n j : ℝ) := by
  set sPos := s.filter (fun i ↦ 0 < n i)
  set W : ℝ := ∑ j ∈ s, (n j : ℝ)
  have hW_pos : 0 < W := by dsimp [W]; exact_mod_cast hn
  have hsPos_ne : sPos.Nonempty := by
    obtain ⟨j, hj, hnj⟩ := Finset.sum_pos_iff.mp hn
    exact ⟨j, Finset.mem_filter.mpr ⟨hj, hnj⟩⟩
  have hW_eq : ∑ j ∈ sPos, (n j : ℝ) = W := sum_cast_filter_pos_eq s n
  refine ⟨fun heq ↦ ?_, fun hall ↦ Finset.prod_congr rfl fun i hi ↦ by rw [hall i hi]⟩
  rw [prod_pow_filter_pos_eq s n p, prod_pow_filter_pos_eq s n (fun i ↦ (n i : ℝ) / W)] at heq
  have hw_pos : ∀ i ∈ sPos, 0 < (n i : ℝ) := fun i hi ↦ by
    exact_mod_cast (Finset.mem_filter.mp hi).2
  have hrhs_pos : 0 < ∏ i ∈ sPos, ((n i : ℝ) / W) ^ n i :=
    Finset.prod_pos fun i hi ↦ pow_pos (div_pos (hw_pos i hi) hW_pos) (n i)
  have hpos : ∀ i ∈ sPos, 0 < p i := by
    intro i hi
    by_contra hnot
    have hi_s : i ∈ s := (Finset.mem_filter.mp hi).1
    have hni : 0 < n i := (Finset.mem_filter.mp hi).2
    have hpi0 : p i = 0 := le_antisymm (not_lt.mp hnot) (hp_nonneg i hi_s)
    have hlhs0 : ∏ j ∈ sPos, p j ^ n j = 0 :=
      Finset.prod_eq_zero hi (by rw [hpi0, zero_pow (Nat.ne_of_gt hni)])
    linarith
  set P : ℝ := ∑ i ∈ sPos, p i
  have hP_pos : 0 < P := Finset.sum_pos hpos hsPos_ne
  have hP_le : P ≤ 1 := by
    rw [← hp_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ s)
      fun i hi _ ↦ hp_nonneg i hi
  let q : ι → ℝ := fun i ↦ p i / P
  have hq_pos : ∀ i ∈ sPos, 0 < q i := fun i hi ↦ div_pos (hpos i hi) hP_pos
  have hq_sum : ∑ i ∈ sPos, q i = 1 := by dsimp [q]; rw [← Finset.sum_div, div_self hP_pos.ne']
  have hlog₁ : ∑ i ∈ sPos, (n i : ℝ) * Real.log (p i) ≤
      ∑ i ∈ sPos, (n i : ℝ) * Real.log (q i) := by
    refine Finset.sum_le_sum fun i hi ↦
      mul_le_mul_of_nonneg_left (Real.log_le_log (hpos i hi) ?_) (hw_pos i hi).le
    have hmul : P * q i = p i := mul_div_cancel₀ (p i) hP_pos.ne'
    nlinarith [hq_pos i hi, hP_le]
  have hlog₂ := sum_mul_log_le_empirical hsPos_ne hw_pos hq_pos hq_sum
  rw [hW_eq] at hlog₂
  have hlog_eq_all : ∑ i ∈ sPos, (n i : ℝ) * Real.log (p i) =
      ∑ i ∈ sPos, (n i : ℝ) * Real.log ((n i : ℝ) / W) := by
    apply Real.exp_injective
    rwa [exp_sum_mul_log_eq_prod_pow n hpos,
      exp_sum_mul_log_eq_prod_pow n (fun i hi ↦ div_pos (hw_pos i hi) hW_pos)]
  have hP_eq_one : P = 1 := by
    by_contra hP_ne
    have hP_lt : P < 1 := lt_of_le_of_ne hP_le hP_ne
    have hstrict : ∑ i ∈ sPos, (n i : ℝ) * Real.log (p i) <
        ∑ i ∈ sPos, (n i : ℝ) * Real.log (q i) := by
      refine Finset.sum_lt_sum_of_nonempty hsPos_ne fun i hi ↦
        mul_lt_mul_of_pos_left (Real.log_lt_log (hpos i hi) ?_) (hw_pos i hi)
      have hmul : P * q i = p i := mul_div_cancel₀ (p i) hP_pos.ne'
      nlinarith [hq_pos i hi, hP_lt]
    linarith
  have hq_eq_p : ∀ i, q i = p i := fun i ↦ by dsimp [q]; rw [hP_eq_one, div_one]
  have hlog_q_eq : ∑ i ∈ sPos, (n i : ℝ) * Real.log (q i) =
      ∑ i ∈ sPos, (n i : ℝ) * Real.log ((n i : ℝ) / ∑ j ∈ sPos, (n j : ℝ)) := by
    rw [hW_eq]; linarith
  have hq_emp := (sum_mul_log_eq_empirical_iff hsPos_ne hw_pos hq_pos hq_sum).mp hlog_q_eq
  rw [hW_eq] at hq_emp
  have hzero_outside : ∀ i ∈ s, i ∉ sPos → p i = 0 := by
    intro i hi hisPos
    have hsplit := Finset.sum_filter_add_sum_filter_not s (fun j ↦ 0 < n j) p
    change P + ∑ j ∈ s with ¬ 0 < n j, p j = ∑ j ∈ s, p j at hsplit
    rw [hP_eq_one, hp_sum] at hsplit
    have hsum0 : ∑ j ∈ s with ¬ 0 < n j, p j = 0 := by linarith
    have hi_not : i ∈ s.filter (fun j ↦ ¬ 0 < n j) :=
      Finset.mem_filter.mpr ⟨hi, fun h ↦ hisPos (Finset.mem_filter.mpr ⟨hi, h⟩)⟩
    exact (Finset.sum_eq_zero_iff_of_nonneg
      (fun j hj ↦ hp_nonneg j (Finset.mem_filter.mp hj).1)).mp hsum0 i hi_not
  intro i hi
  by_cases hisPos : i ∈ sPos
  · rw [← hq_eq_p i]; exact hq_emp i hisPos
  · have hni0 : n i = 0 := Nat.eq_zero_of_not_pos fun h ↦ hisPos (Finset.mem_filter.mpr ⟨hi, h⟩)
    rw [hzero_outside i hi hisPos, hni0, Nat.cast_zero, zero_div]

/-- The empirical probability assignment $p(x) = n(x) / \sum_{y \in A} n(y)$ on a finite outcome
set `A` with at least one observed outcome satisfies `IsProb (classicalHypergraph A)`. -/
theorem isProb_classical_empirical {A : Set α} (hA : A.Finite) {n : α → ℕ}
    (hn : ∃ y ∈ A, 0 < n y) :
    IsProb (classicalHypergraph A) (fun x ↦ (n x : ℝ) / ∑ y ∈ hA.toFinset, (n y : ℝ)) := by
  rw [isProb_classical_iff hA]
  obtain ⟨y₀, hy₀A, hny₀⟩ := hn
  have hsum_pos : 0 < ∑ y ∈ hA.toFinset, (n y : ℝ) := by
    have hy₀ : y₀ ∈ hA.toFinset := hA.mem_toFinset.mpr hy₀A
    have hny₀' : (0 : ℝ) < (n y₀ : ℝ) := by exact_mod_cast hny₀
    exact Finset.sum_pos' (fun y _ ↦ Nat.cast_nonneg (n y)) ⟨y₀, hy₀, hny₀'⟩
  refine ⟨fun x hx ↦ ⟨div_nonneg (Nat.cast_nonneg _) hsum_pos.le,
    div_le_one_of_le₀ ?_ hsum_pos.le⟩, ?_⟩
  · exact Finset.single_le_sum (fun y _ ↦ Nat.cast_nonneg (n y)) (hA.mem_toFinset.mpr hx)
  · rw [← Finset.sum_div, div_self hsum_pos.ne']

/-- **Closed-form Maximum Likelihood Estimator for a classical system** (Section 4, lines 346–352):
for a finite outcome set `A` and sample frequencies `n : α → ℕ` with at least one positive count
in `A`, a function `p : α → ℝ` is an MLE on `classicalHypergraph A` if and only if
$p(x) = n(x) / \sum_{y \in A} n(y)$ for all $x \in A$. -/
theorem isMLE_classical_iff {A : Set α} (hA : A.Finite) {n : α → ℕ}
    (hn : ∃ y ∈ A, 0 < n y) {p : α → ℝ} :
    IsMLE (classicalHypergraph A) n p ↔
      ∀ x ∈ A, p x = (n x : ℝ) / ∑ y ∈ hA.toFinset, (n y : ℝ) := by
  let pEmp : α → ℝ := fun x ↦ (n x : ℝ) / ∑ y ∈ hA.toFinset, (n y : ℝ)
  have hpEmp_prob : IsProb (classicalHypergraph A) pEmp := isProb_classical_empirical hA hn
  obtain ⟨y₀, hy₀A, hny₀⟩ := hn
  have hn_sum : 0 < ∑ y ∈ hA.toFinset, n y :=
    Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨y₀, hA.mem_toFinset.mpr hy₀A, hny₀⟩
  have hVA : V(classicalHypergraph A).Finite := by
    rw [classicalHypergraph_vertexSet]; exact hA
  have htoFin : hVA.toFinset = hA.toFinset := by
    ext x; simp [classicalHypergraph_vertexSet]
  constructor
  · intro hmle
    have hp := (isProb_classical_iff hA).mp hmle.isProb
    have hle₁ : likelihood (classicalHypergraph A) n pEmp ≤
        likelihood (classicalHypergraph A) n p := hmle.le hpEmp_prob
    rw [likelihood_eq_prod_toFinset hVA, likelihood_eq_prod_toFinset hVA, htoFin] at hle₁
    have hle₂ : ∏ x ∈ hA.toFinset, p x ^ n x ≤ ∏ x ∈ hA.toFinset, pEmp x ^ n x :=
      prod_pow_le_empirical hn_sum (fun x hx ↦ (hp.1 x (hA.mem_toFinset.mp hx)).1) hp.2
    have hall := (prod_pow_eq_empirical_iff hn_sum
      (fun x hx ↦ (hp.1 x (hA.mem_toFinset.mp hx)).1) hp.2).mp (le_antisymm hle₂ hle₁)
    exact fun x hx ↦ hall x (hA.mem_toFinset.mpr hx)
  · intro hall
    have hp_eqOn : Set.EqOn p pEmp V(classicalHypergraph A) := fun x hx ↦ by
      rw [classicalHypergraph_vertexSet] at hx; exact hall x hx
    rw [IsMLE.congr hp_eqOn]
    refine ⟨hpEmp_prob, fun q hq ↦ ?_⟩
    have hq' := (isProb_classical_iff hA).mp hq
    rw [likelihood_eq_prod_toFinset hVA, likelihood_eq_prod_toFinset hVA, htoFin]
    exact prod_pow_le_empirical hn_sum (fun x hx ↦ (hq'.1 x (hA.mem_toFinset.mp hx)).1) hq'.2

/-- On a classical system `classicalHypergraph A` with finite `A` and at least one observed
outcome in `A`, there exists a unique bundled probability state
`s : ProbState (classicalHypergraph A)` that is a maximum likelihood estimator for `n`. -/
theorem existsUnique_probState_isMLE_classical {A : Set α} (hA : A.Finite) {n : α → ℕ}
    (hn : ∃ y ∈ A, 0 < n y) :
    ∃! s : ProbState (classicalHypergraph A), s.IsMLE n := by
  let pEmp : α → ℝ := fun x ↦ (n x : ℝ) / ∑ y ∈ hA.toFinset, (n y : ℝ)
  have hpEmp : IsProb (classicalHypergraph A) pEmp := isProb_classical_empirical hA hn
  let s₀ : ProbState (classicalHypergraph A) := ProbState.ofIsProb hpEmp
  refine ⟨s₀, ?_, fun s hs ↦ ?_⟩
  · dsimp only
    rw [ProbState.isMLE_def, isMLE_classical_iff hA hn]
    intro x hx
    rw [← classicalHypergraph_vertexSet A] at hx
    exact ProbState.eqOn_extend_ofIsProb hpEmp hx
  · dsimp only at hs
    rw [ProbState.isMLE_def, isMLE_classical_iff hA hn] at hs
    ext ⟨x, hx⟩
    have hxA : x ∈ A := by rwa [← classicalHypergraph_vertexSet A]
    have hsx := hs x hxA
    rw [s.extend_of_mem hx] at hsx
    simpa [s₀, ProbState.ofIsProb_apply] using hsx

end LemmaOneAndClassicalModel

end Papers.arxiv_2401_11253
