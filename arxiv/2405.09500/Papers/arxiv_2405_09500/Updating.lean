module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Larry G. Epstein and Kaushil Patel,
   "Identifying Heterogeneous Decision Rules From Choices When Menus Are Unobserved",
   arXiv:2405.09500 (v1), https://arxiv.org/abs/2405.09500. Original paper copyright (c) 2024
   the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_09500.MainTheorem

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Identifying Heterogeneous Updating Rules from Posterior Beliefs

This module formalizes Section 3 (`\ref{section-updating}`) of Larry G. Epstein and Kaushil Patel,
*"Identifying Heterogeneous Decision Rules From Choices When Menus Are Unobserved"*
(`arXiv:2405.09500v1`):

1. **Log-likelihood ratio space and shifted events**:
   - `llrSet`: the set $X - \{x^0\} = \{x - x^0 : x \in X\}$ of log-likelihood
     ratios relative to the common prior log-odds $x^0 \in X$.
   - `llrEquiv` and `shiftFinset`: the canonical bijection
     $X \simeq X - \{x^0\}$ and event shift $K \mapsto K - \{x^0\}$.
2. **Bayesian and $\kappa$-updating rules**:
   - `bayesianUpdate`: the Bayesian updating rule
     $(\psi^{BR}(E))(x) = E(x - x^0)$ (`\eqref{BR}`).
   - `kappaUpdate`: non-Bayesian updating rules
     $\psi^\kappa(E) = (1 - \kappa)\psi^{BR}(E) + \kappa \delta_{x^0}$ (`\eqref{psi-k}`),
     together with `isProbDist_kappaUpdate` under the lower bound
     $\kappa \ge -E(0)/(1 - E(0))$ and $\kappa \le 1$.
3. **Posterior credal sets, updating capacities, and core identification**:
   - `updatingCredalSet` ($\mathcal{P}_{\psi^\kappa}$) and
     `UpdatingRationalizes` (`\eqref{Rat-update}`).
   - `updatingCapacity` and `updatingCapacityOfDiv`: the updating
     capacity $\nu^\kappa$ (`\eqref{vi}`), its convexity
     (`isConvexCapacity_updatingCapacity`), and its core identification
     $\mathcal{P}_{\psi^\kappa} = \mathrm{core}(\nu^\kappa)$ (`\eqref{core-P}`,
     `updatingCredalSet_eq_capacityCore`).
4. **Average updating bias, forced under/overreaction, and impossibility**:
   - `avgUpdatingBias` ($\kappa_Q = \sum_{\psi^\kappa} Q(\psi^\kappa)\kappa$) and
     the sharp characterization `updatingRationalizes_iff` (`\eqref{lamda-K}`)
     derived from Theorem `\ref{thm-main}`, plus representative-agent equivalence
     (`updatingRationalizes_iff_mem_updatingCredalSet`) and Bayesian-average
     characterization (`exists_updatingRationalizes_avg_zero_iff`).
   - `pos_avgUpdatingBias_of_lt` and `neg_avgUpdatingBias_of_lt`:
     forced underreaction ($\kappa_{av} > 0$ when $x^0 \notin K^*$) and forced overreaction
     ($\kappa_{av} < 0$ when $x^0 \in K^*$) under `\eqref{K*}`.
   - `not_updatingRationalizes_of_lt_notMem_and_lt_mem`: impossibility of
     rationalization when `\eqref{K*}` holds simultaneously on an event excluding $x^0$ and an
     event containing $x^0$.
   - `updating_nonvacuous_witness`: concrete non-vacuous witness on
     $X = \{-1, 0, 1\}$.

## Main declarations

- `llrSet`, `llrEquiv`, `shiftFinset`
- `bayesianUpdate`, `isProbDist_bayesianUpdate`
- `kappaUpdate`, `isProbDist_kappaUpdate`,
  `isProbDist_kappaUpdate_of_div`
- `updatingCredalSet`, `UpdatingRationalizes`
- `updatingCapacity`, `updatingCapacityOfDiv`,
  `isConvexCapacity_updatingCapacity`,
  `updatingCredalSet_eq_capacityCore`
- `avgUpdatingBias`, `updatingRationalizes_iff`,
  `updatingRationalizes_iff_mem_updatingCredalSet`,
  `exists_updatingRationalizes_avg_zero_iff`
- `pos_avgUpdatingBias_of_lt`, `neg_avgUpdatingBias_of_lt`,
  `not_updatingRationalizes_of_lt_notMem_and_lt_mem`
- `updating_nonvacuous_witness`

## Source correspondence

- Section 3 (`\ref{section-updating}`, Footnote 13, `\eqref{xLLR}`, `\eqref{BR}`, `\eqref{psi-k}`):
  `llrSet`, `llrEquiv`, `shiftFinset`,
  `bayesianUpdate`, `kappaUpdate`,
  `isProbDist_kappaUpdate`, `isProbDist_kappaUpdate_of_div`.
- Section 3 (`\eqref{Rat-update}`, `\eqref{core-E}`, `\eqref{core-P}`, `\eqref{vi}`, Footnote 16):
  `updatingCredalSet`, `UpdatingRationalizes`,
  `updatingCapacity`, `updatingCapacityOfDiv`,
  `isConvexCapacity_updatingCapacity`,
  `updatingCredalSet_eq_capacityCore`.
- Section 3 (`\eqref{lamda-K}`, Bayesian average characterization, `\eqref{K*}`, and
  impossibility): `avgUpdatingBias`, `updatingRationalizes_iff`,
  `updatingRationalizes_iff_mem_updatingCredalSet`,
  `exists_updatingRationalizes_avg_zero_iff`,
  `pos_avgUpdatingBias_of_lt`, `neg_avgUpdatingBias_of_lt`,
  `not_updatingRationalizes_of_lt_notMem_and_lt_mem`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators
open ProbabilityTheory
open PaperLib.ProbabilityTheory

namespace Papers.arxiv_2405_09500

/-! ### 1. Log-likelihood ratio space and shifted events -/

section LLRSet

/-- The finite set of log-likelihood ratios $X - \{x^0\} = \{x - x^0 : x \in X\}$ (Footnote 13). -/
noncomputable def llrSet (X : Finset ℝ) (x₀ : ℝ) : Finset ℝ :=
  X.image (fun x ↦ x - x₀)

/-- Definitional formula for `llrSet`. -/
theorem llrSet_def (X : Finset ℝ) (x₀ : ℝ) :
    llrSet X x₀ = X.image (fun x ↦ x - x₀) :=
  rfl

/-- Membership characterization for `llrSet`. -/
@[simp, grind =]
theorem mem_llrSet_iff (X : Finset ℝ) (x₀ ℓ : ℝ) :
    ℓ ∈ llrSet X x₀ ↔ ℓ + x₀ ∈ X := by
  rw [llrSet_def, Finset.mem_image]
  refine ⟨?_, fun h ↦ ⟨ℓ + x₀, h, add_sub_cancel_right ℓ x₀⟩⟩
  rintro ⟨x, hx, rfl⟩
  simpa [sub_add_cancel] using hx

/-- When `x₀ ∈ X`, the uninformative log-likelihood ratio `0` belongs to `llrSet X x₀`. -/
theorem zeroMem_llrSet {X : Finset ℝ} {x₀ : ℝ} (hx₀ : x₀ ∈ X) :
    (0 : ℝ) ∈ llrSet X x₀ := by
  rw [mem_llrSet_iff, zero_add]
  exact hx₀

/-- Canonical bijection `↥X ≃ ↥(llrSet X x₀)` sending `x` to `x - x₀` and `ℓ` to `ℓ + x₀`. -/
def llrEquiv (X : Finset ℝ) (x₀ : ℝ) : ↥X ≃ ↥(llrSet X x₀) where
  toFun x := ⟨x.1 - x₀, Finset.mem_image_of_mem _ x.2⟩
  invFun ℓ := ⟨ℓ.1 + x₀, (mem_llrSet_iff X x₀ ℓ.1).mp ℓ.2⟩
  left_inv x := Subtype.ext (sub_add_cancel x.1 x₀)
  right_inv ℓ := Subtype.ext (add_sub_cancel_right ℓ.1 x₀)

/-- Forward evaluation of `llrEquiv`. -/
@[simp, grind =]
theorem llrEquiv_apply (X : Finset ℝ) (x₀ : ℝ) (x : ↥X) :
    (llrEquiv X x₀ x).1 = x.1 - x₀ :=
  rfl

/-- Inverse evaluation of `llrEquiv`. -/
@[simp, grind =]
theorem llrEquiv_symm_apply (X : Finset ℝ) (x₀ : ℝ) (ℓ : ↥(llrSet X x₀)) :
    ((llrEquiv X x₀).symm ℓ).1 = ℓ.1 + x₀ :=
  rfl

/-- Event shift $K \mapsto K - \{x^0\} = \{x - x^0 : x \in K\}$ mapping subsets of `↥X` to
subsets of `↥(llrSet X x₀)`. -/
noncomputable def shiftFinset {X : Finset ℝ} (K : Finset ↥X) (x₀ : ℝ) :
    Finset ↥(llrSet X x₀) :=
  K.map (llrEquiv X x₀).toEmbedding

/-- Definitional formula for `shiftFinset`. -/
theorem shiftFinset_def {X : Finset ℝ} (K : Finset ↥X) (x₀ : ℝ) :
    shiftFinset K x₀ = K.map (llrEquiv X x₀).toEmbedding :=
  rfl

/-- Membership characterization for `shiftFinset`. -/
@[simp, grind =]
theorem mem_shiftFinset_iff {X : Finset ℝ} (K : Finset ↥X) (x₀ : ℝ) (ℓ : ↥(llrSet X x₀)) :
    ℓ ∈ shiftFinset K x₀ ↔ (llrEquiv X x₀).symm ℓ ∈ K := by
  rw [shiftFinset_def, Finset.mem_map_equiv]

/-- Shifting the empty subset yields the empty subset (`∅ - {x^0} = ∅`, Footnote 16). -/
@[simp]
theorem shiftFinset_empty (X : Finset ℝ) (x₀ : ℝ) :
    shiftFinset (∅ : Finset ↥X) x₀ = ∅ :=
  Finset.map_empty _

/-- Shifting the full set `Finset.univ : Finset ↥X` yields `Finset.univ : Finset ↥(llrSet X x₀)`. -/
theorem shiftFinset_univ (X : Finset ℝ) (x₀ : ℝ) :
    shiftFinset (Finset.univ : Finset ↥X) x₀ = Finset.univ := by
  ext ℓ
  simp

/-- Shifting subsets is monotone with respect to inclusion. -/
theorem shiftFinset_mono {X : Finset ℝ} {K₁ K₂ : Finset ↥X} (h : K₁ ⊆ K₂) (x₀ : ℝ) :
    shiftFinset K₁ x₀ ⊆ shiftFinset K₂ x₀ :=
  Finset.map_subset_map.mpr h

/-- Shifting preserves finite unions. -/
@[simp]
theorem shiftFinset_union {X : Finset ℝ} (K₁ K₂ : Finset ↥X) (x₀ : ℝ) :
    shiftFinset (K₁ ∪ K₂) x₀ = shiftFinset K₁ x₀ ∪ shiftFinset K₂ x₀ := by
  ext ℓ
  simp

/-- Shifting preserves finite intersections. -/
@[simp]
theorem shiftFinset_inter {X : Finset ℝ} (K₁ K₂ : Finset ↥X) (x₀ : ℝ) :
    shiftFinset (K₁ ∩ K₂) x₀ = shiftFinset K₁ x₀ ∩ shiftFinset K₂ x₀ := by
  ext ℓ
  simp

/-- The uninformative LLR `0` belongs to `shiftFinset K x₀` if and only if `x₀ ∈ K`. -/
theorem zeroMem_shiftFinset_iff {X : Finset ℝ} {x₀ : ℝ} (hx₀ : x₀ ∈ X) (K : Finset ↥X) :
    (⟨0, zeroMem_llrSet hx₀⟩ : ↥(llrSet X x₀)) ∈ shiftFinset K x₀ ↔
      (⟨x₀, hx₀⟩ : ↥X) ∈ K := by
  rw [mem_shiftFinset_iff]
  have hsymm : (llrEquiv X x₀).symm ⟨0, zeroMem_llrSet hx₀⟩ = ⟨x₀, hx₀⟩ :=
    Subtype.ext (zero_add x₀)
  rw [hsymm]

/-- Summing a function over `shiftFinset K x₀` equals summing its pullback along `llrEquiv X x₀`
over `K`. -/
theorem sum_shiftFinset {X : Finset ℝ} (x₀ : ℝ) (E : ↥(llrSet X x₀) → ℝ) (K : Finset ↥X) :
    ∑ ℓ ∈ shiftFinset K x₀, E ℓ = ∑ x ∈ K, E (llrEquiv X x₀ x) :=
  Finset.sum_map K (llrEquiv X x₀).toEmbedding E

/-- Inverse event shift mapping subsets of `↥(llrSet X x₀)` back to subsets of `↥X`. -/
noncomputable def unshiftFinset {X : Finset ℝ} {x₀ : ℝ} (S : Finset ↥(llrSet X x₀)) : Finset ↥X :=
  S.map (llrEquiv X x₀).symm.toEmbedding

/-- Shifting after unshifting recovers the original LLR subset. -/
@[simp]
theorem shiftFinset_unshiftFinset {X : Finset ℝ} {x₀ : ℝ} (S : Finset ↥(llrSet X x₀)) :
    shiftFinset (unshiftFinset S) x₀ = S := by
  ext ℓ
  simp [unshiftFinset]

/-- `x₀` belongs to `unshiftFinset S` if and only if `0` belongs to `S`. -/
theorem zeroMem_unshiftFinset_iff {X : Finset ℝ} {x₀ : ℝ} (hx₀ : x₀ ∈ X)
    (S : Finset ↥(llrSet X x₀)) :
    (⟨x₀, hx₀⟩ : ↥X) ∈ unshiftFinset S ↔
      (⟨0, zeroMem_llrSet hx₀⟩ : ↥(llrSet X x₀)) ∈ S := by
  rw [← zeroMem_shiftFinset_iff hx₀ (unshiftFinset S), shiftFinset_unshiftFinset]

end LLRSet

/-! ### 2. Bayesian and non-Bayesian updating rules -/

section UpdatingRules

/-- The Bayesian updating rule `\eqref{BR}`: given an experiment `E` on `llrSet X x₀`,
`bayesianUpdate X x₀ E x = E (x - x₀)`. -/
def bayesianUpdate (X : Finset ℝ) (x₀ : ℝ) (E : ↥(llrSet X x₀) → ℝ) (x : ↥X) : ℝ :=
  E (llrEquiv X x₀ x)

/-- Definitional formula for `bayesianUpdate`. -/
theorem bayesianUpdate_def (X : Finset ℝ) (x₀ : ℝ) (E : ↥(llrSet X x₀) → ℝ) :
    bayesianUpdate X x₀ E = fun x ↦ E (llrEquiv X x₀ x) :=
  rfl

/-- Pointwise evaluation of `bayesianUpdate`. -/
@[simp, grind =]
theorem bayesianUpdate_apply (X : Finset ℝ) (x₀ : ℝ) (E : ↥(llrSet X x₀) → ℝ) (x : ↥X) :
    bayesianUpdate X x₀ E x = E (llrEquiv X x₀ x) :=
  rfl

/-- Bayesian updating maps probability distributions on `llrSet X x₀` to probability distributions
on `↥X`. -/
theorem isProbDist_bayesianUpdate (X : Finset ℝ) (x₀ : ℝ) {E : ↥(llrSet X x₀) → ℝ}
    (hE : IsProbDist E) :
    IsProbDist (bayesianUpdate X x₀ E) :=
  hE.comp_equiv (llrEquiv X x₀)

/-- Event probability under `bayesianUpdate X x₀ E` equals the experiment probability of the shifted
event `shiftFinset K x₀`. -/
theorem sum_bayesianUpdate (X : Finset ℝ) (x₀ : ℝ) (E : ↥(llrSet X x₀) → ℝ) (K : Finset ↥X) :
    ∑ x ∈ K, bayesianUpdate X x₀ E x = ∑ ℓ ∈ shiftFinset K x₀, E ℓ :=
  (sum_shiftFinset x₀ E K).symm

/-- Non-Bayesian updating rule `\eqref{psi-k}` with parameter `κ`:
`kappaUpdate X x₀ κ E x = (1 - κ) * bayesianUpdate X x₀ E x + κ * δ_{x₀}(x)`. -/
noncomputable def kappaUpdate (X : Finset ℝ) (x₀ : ℝ) (κ : ℝ) (E : ↥(llrSet X x₀) → ℝ)
    (x : ↥X) : ℝ :=
  (1 - κ) * bayesianUpdate X x₀ E x + κ * (if x.1 = x₀ then 1 else 0)

/-- Definitional formula for `kappaUpdate`. -/
theorem kappaUpdate_def (X : Finset ℝ) (x₀ : ℝ) (κ : ℝ) (E : ↥(llrSet X x₀) → ℝ) :
    kappaUpdate X x₀ κ E =
      fun x ↦ (1 - κ) * bayesianUpdate X x₀ E x + κ * (if x.1 = x₀ then 1 else 0) :=
  rfl

/-- Pointwise evaluation of `kappaUpdate`. -/
@[simp, grind =]
theorem kappaUpdate_apply (X : Finset ℝ) (x₀ : ℝ) (κ : ℝ) (E : ↥(llrSet X x₀) → ℝ) (x : ↥X) :
    kappaUpdate X x₀ κ E x =
      (1 - κ) * bayesianUpdate X x₀ E x + κ * (if x.1 = x₀ then 1 else 0) :=
  rfl

/-- Setting `κ = 0` recovers the Bayesian updating rule (`ψ^0 = ψ^{BR}`). -/
@[simp]
theorem kappaUpdate_zero (X : Finset ℝ) (x₀ : ℝ) (E : ↥(llrSet X x₀) → ℝ) :
    kappaUpdate X x₀ 0 E = bayesianUpdate X x₀ E := by
  ext x
  simp

/-- Setting `κ = 1` concentrates all posterior mass on the prior log-odds `x₀` (`ψ^1 = δ_{x₀}`). -/
@[simp]
theorem kappaUpdate_one (X : Finset ℝ) (x₀ : ℝ) (E : ↥(llrSet X x₀) → ℝ) :
    kappaUpdate X x₀ 1 E = fun x : ↥X ↦ if x.1 = x₀ then 1 else 0 := by
  ext x
  simp

private lemma sum_ite_val_eq {X : Finset ℝ} {x₀ : ℝ} (hx₀ : x₀ ∈ X) (K : Finset ↥X) :
    (∑ x ∈ K, if x.1 = x₀ then (1 : ℝ) else 0) = if (⟨x₀, hx₀⟩ : ↥X) ∈ K then 1 else 0 := by
  classical
  have hcongr :
      (∑ x ∈ K, if x.1 = x₀ then (1 : ℝ) else 0) =
        ∑ x ∈ K, if x = (⟨x₀, hx₀⟩ : ↥X) then (1 : ℝ) else 0 :=
    Finset.sum_congr rfl fun x _ ↦ by simp [Subtype.ext_iff]
  rw [hcongr, Finset.sum_ite_eq']

/-- Event probability under `kappaUpdate X x₀ κ E` on `K : Finset ↥X`. -/
theorem sum_kappaUpdate {X : Finset ℝ} {x₀ : ℝ} (hx₀ : x₀ ∈ X) (κ : ℝ)
    (E : ↥(llrSet X x₀) → ℝ) (K : Finset ↥X) :
    ∑ x ∈ K, kappaUpdate X x₀ κ E x =
      (1 - κ) * (∑ ℓ ∈ shiftFinset K x₀, E ℓ) + κ * (if (⟨x₀, hx₀⟩ : ↥X) ∈ K then 1 else 0) := by
  simp only [kappaUpdate_apply, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_bayesianUpdate, sum_ite_val_eq hx₀ K]

/-- Pointwise nonnegativity of `kappaUpdate X x₀ κ E` under `(1 - κ) * E 0 + κ ≥ 0` and `κ ≤ 1`. -/
theorem kappaUpdate_nonneg {X : Finset ℝ} {x₀ : ℝ} (hx₀ : x₀ ∈ X) {κ : ℝ}
    {E : ↥(llrSet X x₀) → ℝ} (hE : IsProbDist E)
    (hκ0 : 0 ≤ (1 - κ) * E ⟨0, zeroMem_llrSet hx₀⟩ + κ) (hκ1 : κ ≤ 1) (x : ↥X) :
    0 ≤ kappaUpdate X x₀ κ E x := by
  rw [kappaUpdate_apply, bayesianUpdate_apply]
  have h1κ : 0 ≤ 1 - κ := sub_nonneg.mpr hκ1
  by_cases hx : x.1 = x₀
  · rw [ite_eq_left hx, mul_one]
    have heq : llrEquiv X x₀ x = ⟨0, zeroMem_llrSet hx₀⟩ := Subtype.ext (sub_eq_zero.mpr hx)
    rwa [heq]
  · rw [ite_eq_right hx, mul_zero, add_zero]
    exact mul_nonneg h1κ (hE.nonneg _)

/-- Pointwise nonnegativity of `kappaUpdate X x₀ κ E` under the division lower bound
`-E 0 / (1 - E 0) ≤ κ` (with `E 0 < 1`) and `κ ≤ 1`. -/
theorem kappaUpdate_nonneg_of_div {X : Finset ℝ} {x₀ : ℝ} (hx₀ : x₀ ∈ X) {κ : ℝ}
    {E : ↥(llrSet X x₀) → ℝ} (hE : IsProbDist E)
    (hElt : E ⟨0, zeroMem_llrSet hx₀⟩ < 1)
    (hκ0 : -E ⟨0, zeroMem_llrSet hx₀⟩ / (1 - E ⟨0, zeroMem_llrSet hx₀⟩) ≤ κ)
    (hκ1 : κ ≤ 1) (x : ↥X) :
    0 ≤ kappaUpdate X x₀ κ E x := by
  have hpos : 0 < 1 - E ⟨0, zeroMem_llrSet hx₀⟩ := sub_pos.mpr hElt
  have hmul : -E ⟨0, zeroMem_llrSet hx₀⟩ ≤ κ * (1 - E ⟨0, zeroMem_llrSet hx₀⟩) :=
    (div_le_iff₀ hpos).mp hκ0
  have halg : 0 ≤ (1 - κ) * E ⟨0, zeroMem_llrSet hx₀⟩ + κ := by linarith
  exact kappaUpdate_nonneg hx₀ hE halg hκ1 x

/-- `kappaUpdate X x₀ κ E` is a probability distribution on `↥X` whenever `E` is a probability
distribution, `κ ≤ 1`, and `0 ≤ (1 - κ) * E 0 + κ`. -/
theorem isProbDist_kappaUpdate {X : Finset ℝ} {x₀ : ℝ} (hx₀ : x₀ ∈ X) {κ : ℝ}
    {E : ↥(llrSet X x₀) → ℝ} (hE : IsProbDist E)
    (hκ0 : 0 ≤ (1 - κ) * E ⟨0, zeroMem_llrSet hx₀⟩ + κ) (hκ1 : κ ≤ 1) :
    IsProbDist (kappaUpdate X x₀ κ E) := by
  refine isProbDist_iff.mpr ⟨kappaUpdate_nonneg hx₀ hE hκ0 hκ1, ?_⟩
  rw [sum_kappaUpdate hx₀ κ E Finset.univ, shiftFinset_univ, hE.sum_eq_one,
    ite_eq_left (Finset.mem_univ _)]
  ring

/-- `kappaUpdate X x₀ κ E` is a probability distribution on `↥X` under the literal lower bound
`-E 0 / (1 - E 0) ≤ κ` (with `E 0 < 1`) and `κ ≤ 1`. -/
theorem isProbDist_kappaUpdate_of_div {X : Finset ℝ} {x₀ : ℝ} (hx₀ : x₀ ∈ X) {κ : ℝ}
    {E : ↥(llrSet X x₀) → ℝ} (hE : IsProbDist E)
    (hElt : E ⟨0, zeroMem_llrSet hx₀⟩ < 1)
    (hκ0 : -E ⟨0, zeroMem_llrSet hx₀⟩ / (1 - E ⟨0, zeroMem_llrSet hx₀⟩) ≤ κ)
    (hκ1 : κ ≤ 1) :
    IsProbDist (kappaUpdate X x₀ κ E) := by
  have hpos : 0 < 1 - E ⟨0, zeroMem_llrSet hx₀⟩ := sub_pos.mpr hElt
  have hmul : -E ⟨0, zeroMem_llrSet hx₀⟩ ≤ κ * (1 - E ⟨0, zeroMem_llrSet hx₀⟩) :=
    (div_le_iff₀ hpos).mp hκ0
  exact isProbDist_kappaUpdate hx₀ hE (by linarith) hκ1

end UpdatingRules

/-! ### 3. Posterior credal sets, updating capacities, and core identification -/

section UpdatingCapacityAndCore

/-- The credal set $\mathcal{P}_{\psi^\kappa} = \{\psi^\kappa(E) : E \in \mathcal{E}\}$ of
posterior log-odds distributions induced by experiment set `ℰ` and parameter `κ`. -/
def updatingCredalSet (X : Finset ℝ) (x₀ : ℝ) (ℰ : Set (↥(llrSet X x₀) → ℝ)) (κ : ℝ) :
    Set (↥X → ℝ) :=
  {p | ∃ E ∈ ℰ, p = kappaUpdate X x₀ κ E}

/-- Definitional formula for `updatingCredalSet`. -/
theorem updatingCredalSet_def (X : Finset ℝ) (x₀ : ℝ) (ℰ : Set (↥(llrSet X x₀) → ℝ)) (κ : ℝ) :
    updatingCredalSet X x₀ ℰ κ = {p | ∃ E ∈ ℰ, p = kappaUpdate X x₀ κ E} :=
  rfl

/-- Membership characterization for `updatingCredalSet`. -/
@[simp, grind =]
theorem mem_updatingCredalSet_iff (X : Finset ℝ) (x₀ : ℝ) (ℰ : Set (↥(llrSet X x₀) → ℝ))
    (κ : ℝ) (p : ↥X → ℝ) :
    p ∈ updatingCredalSet X x₀ ℰ κ ↔ ∃ E ∈ ℰ, p = kappaUpdate X x₀ κ E :=
  Iff.rfl

/-- Rationalization of an empirical posterior log-odds distribution `emp` by a distribution `Q`
over updating rules indexed by `I` with parameters `κ : I → ℝ` (`\eqref{Rat-update}`). -/
def UpdatingRationalizes {I : Type*} [Fintype I] (X : Finset ℝ) (x₀ : ℝ)
    (ℰ : Set (↥(llrSet X x₀) → ℝ)) (κ : I → ℝ) (emp : ↥X → ℝ) (Q : I → ℝ) : Prop :=
  IsProbDist Q ∧
    ∃ ρ : I → ↥X → ℝ,
      (∀ i, ρ i ∈ updatingCredalSet X x₀ ℰ (κ i)) ∧
      ∀ x : ↥X, emp x = ∑ i : I, Q i * ρ i x

/-- Definitional formula for `UpdatingRationalizes`. -/
theorem UpdatingRationalizes_def {I : Type*} [Fintype I] (X : Finset ℝ) (x₀ : ℝ)
    (ℰ : Set (↥(llrSet X x₀) → ℝ)) (κ : I → ℝ) (emp : ↥X → ℝ) (Q : I → ℝ) :
    UpdatingRationalizes X x₀ ℰ κ emp Q =
      (IsProbDist Q ∧
        ∃ ρ : I → ↥X → ℝ,
          (∀ i, ρ i ∈ updatingCredalSet X x₀ ℰ (κ i)) ∧
          ∀ x : ↥X, emp x = ∑ i : I, Q i * ρ i x) :=
  rfl

/-- Characterization of `UpdatingRationalizes`. -/
@[simp, grind =]
theorem updatingRationalizes_iff_exists {I : Type*} [Fintype I] (X : Finset ℝ) (x₀ : ℝ)
    (ℰ : Set (↥(llrSet X x₀) → ℝ)) (κ : I → ℝ) (emp : ↥X → ℝ) (Q : I → ℝ) :
    UpdatingRationalizes X x₀ ℰ κ emp Q ↔
      IsProbDist Q ∧
        ∃ ρ : I → ↥X → ℝ,
          (∀ i, ρ i ∈ updatingCredalSet X x₀ ℰ (κ i)) ∧
          ∀ x : ↥X, emp x = ∑ i : I, Q i * ρ i x :=
  Iff.rfl

/-- Characterization of the lower bound `∀ E ∈ capacityCore ν, -E 0 / (1 - E 0) ≤ κ` (when
`E 0 < 1` on `capacityCore ν` and `κ ≤ 1`) as `0 ≤ (1 - κ) * ν {0} + κ`. -/
theorem forall_div_le_kappa_iff {X : Finset ℝ} {x₀ : ℝ} (hx₀ : x₀ ∈ X)
    {ν : FiniteCapacity ↥(llrSet X x₀)} (hν : IsConvexCapacity ν)
    (hElt : ∀ E ∈ capacityCore ν, E ⟨0, zeroMem_llrSet hx₀⟩ < 1)
    {κ : ℝ} (hκ1 : κ ≤ 1) :
    (∀ E ∈ capacityCore ν, -E ⟨0, zeroMem_llrSet hx₀⟩ / (1 - E ⟨0, zeroMem_llrSet hx₀⟩) ≤ κ) ↔
      0 ≤ (1 - κ) * ν {⟨0, zeroMem_llrSet hx₀⟩} + κ := by
  classical
  refine ⟨fun hdiv ↦ ?_, fun halg E hE ↦ ?_⟩
  · obtain ⟨E₀, hE₀, hsum⟩ :=
      hν.exists_mem_capacityCore_sum_eq ({⟨0, zeroMem_llrSet hx₀⟩} : Finset ↥(llrSet X x₀))
    rw [Finset.sum_singleton] at hsum
    have hpos : 0 < 1 - E₀ ⟨0, zeroMem_llrSet hx₀⟩ := sub_pos.mpr (hElt E₀ hE₀)
    have hmul : -E₀ ⟨0, zeroMem_llrSet hx₀⟩ ≤ κ * (1 - E₀ ⟨0, zeroMem_llrSet hx₀⟩) :=
      (div_le_iff₀ hpos).mp (hdiv E₀ hE₀)
    rw [← hsum]
    linarith
  · have hdom : ν {⟨0, zeroMem_llrSet hx₀⟩} ≤ E ⟨0, zeroMem_llrSet hx₀⟩ := by
      have h := (mem_capacityCore_iff.mp hE).2 {⟨0, zeroMem_llrSet hx₀⟩}
      rwa [Finset.sum_singleton] at h
    have h1κ : 0 ≤ 1 - κ := sub_nonneg.mpr hκ1
    have hstep : (1 - κ) * ν {⟨0, zeroMem_llrSet hx₀⟩} + κ ≤
        (1 - κ) * E ⟨0, zeroMem_llrSet hx₀⟩ + κ := by nlinarith
    have hpos : 0 < 1 - E ⟨0, zeroMem_llrSet hx₀⟩ := sub_pos.mpr (hElt E hE)
    rw [div_le_iff₀ hpos]
    linarith

/-- The updating capacity `\eqref{vi}` on `↥X` associated with experiment capacity `ν` and
bias parameter `κ`: `ν^κ(K) = (1 - κ) * ν(K - {x₀}) + κ * δ_{x₀}(K)`. -/
noncomputable def updatingCapacity (X : Finset ℝ) (x₀ : ℝ) (hx₀ : x₀ ∈ X)
    (ν : FiniteCapacity ↥(llrSet X x₀)) (hν : IsConvexCapacity ν)
    (κ : ℝ) (hκ0 : 0 ≤ (1 - κ) * ν {⟨0, zeroMem_llrSet hx₀⟩} + κ) (hκ1 : κ ≤ 1) :
    FiniteCapacity ↥X where
  toFun K := (1 - κ) * ν (shiftFinset K x₀) + κ * (if (⟨x₀, hx₀⟩ : ↥X) ∈ K then 1 else 0)
  map_empty' := by
    rw [shiftFinset_empty, ν.map_empty, ite_eq_right (Finset.notMem_empty _)]
    ring
  map_univ' := by
    rw [shiftFinset_univ, ν.map_univ, ite_eq_left (Finset.mem_univ _)]
    ring
  mono' K₁ K₂ hK := by
    classical
    dsimp only
    have h1κ : 0 ≤ 1 - κ := sub_nonneg.mpr hκ1
    have hν_mono : (1 - κ) * ν (shiftFinset K₁ x₀) ≤ (1 - κ) * ν (shiftFinset K₂ x₀) :=
      mul_le_mul_of_nonneg_left (ν.mono (shiftFinset_mono hK x₀)) h1κ
    by_cases hx₁ : (⟨x₀, hx₀⟩ : ↥X) ∈ K₁
    · have hx₂ : (⟨x₀, hx₀⟩ : ↥X) ∈ K₂ := hK hx₁
      rw [ite_eq_left hx₁, ite_eq_left hx₂]
      linarith
    · by_cases hx₂ : (⟨x₀, hx₀⟩ : ↥X) ∈ K₂
      · rw [ite_eq_right hx₁, ite_eq_left hx₂, mul_zero, add_zero, mul_one]
        let z : ↥(llrSet X x₀) := ⟨0, zeroMem_llrSet hx₀⟩
        have hz₁ : z ∉ shiftFinset K₁ x₀ := by
          rwa [zeroMem_shiftFinset_iff hx₀ K₁]
        have hz₂ : z ∈ shiftFinset K₂ x₀ := by
          rwa [zeroMem_shiftFinset_iff hx₀ K₂]
        have hinter : shiftFinset K₁ x₀ ∩ ({z} : Finset ↥(llrSet X x₀)) = ∅ := by
          ext w
          simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false,
            not_and]
          rintro hw rfl
          exact hz₁ hw
        have hunion :
            shiftFinset K₁ x₀ ∪ ({z} : Finset ↥(llrSet X x₀)) ⊆ shiftFinset K₂ x₀ := by
          rw [Finset.union_subset_iff, Finset.singleton_subset_iff]
          exact ⟨shiftFinset_mono hK x₀, hz₂⟩
        have hsup := hν.supermodular (shiftFinset K₁ x₀) {z}
        rw [hinter, ν.map_empty, add_zero] at hsup
        have hle : ν (shiftFinset K₁ x₀) + ν {z} ≤ ν (shiftFinset K₂ x₀) :=
          hsup.trans (ν.mono hunion)
        have hmul :
            (1 - κ) * (ν (shiftFinset K₁ x₀) + ν {z}) ≤ (1 - κ) * ν (shiftFinset K₂ x₀) :=
          mul_le_mul_of_nonneg_left hle h1κ
        linarith
      · rw [ite_eq_right hx₁, ite_eq_right hx₂, mul_zero, add_zero, add_zero]
        exact hν_mono

/-- Definitional formula for `updatingCapacity`. -/
theorem updatingCapacity_def (X : Finset ℝ) (x₀ : ℝ) (hx₀ : x₀ ∈ X)
    (ν : FiniteCapacity ↥(llrSet X x₀)) (hν : IsConvexCapacity ν)
    (κ : ℝ) (hκ0 : 0 ≤ (1 - κ) * ν {⟨0, zeroMem_llrSet hx₀⟩} + κ) (hκ1 : κ ≤ 1) :
    ⇑(updatingCapacity X x₀ hx₀ ν hν κ hκ0 hκ1) =
      fun K ↦ (1 - κ) * ν (shiftFinset K x₀) + κ * (if (⟨x₀, hx₀⟩ : ↥X) ∈ K then 1 else 0) :=
  rfl

/-- Pointwise evaluation of `updatingCapacity`. -/
@[simp, grind =]
theorem updatingCapacity_apply (X : Finset ℝ) (x₀ : ℝ) (hx₀ : x₀ ∈ X)
    (ν : FiniteCapacity ↥(llrSet X x₀)) (hν : IsConvexCapacity ν)
    (κ : ℝ) (hκ0 : 0 ≤ (1 - κ) * ν {⟨0, zeroMem_llrSet hx₀⟩} + κ) (hκ1 : κ ≤ 1)
    (K : Finset ↥X) :
    updatingCapacity X x₀ hx₀ ν hν κ hκ0 hκ1 K =
      (1 - κ) * ν (shiftFinset K x₀) + κ * (if (⟨x₀, hx₀⟩ : ↥X) ∈ K then 1 else 0) :=
  rfl

/-- Constructor for `updatingCapacity` from the literal lower bound
`∀ E ∈ capacityCore ν, -E 0 / (1 - E 0) ≤ κ` (with `E 0 < 1`) and `κ ≤ 1`. -/
noncomputable def updatingCapacityOfDiv (X : Finset ℝ) (x₀ : ℝ) (hx₀ : x₀ ∈ X)
    (ν : FiniteCapacity ↥(llrSet X x₀)) (hν : IsConvexCapacity ν)
    (hElt : ∀ E ∈ capacityCore ν, E ⟨0, zeroMem_llrSet hx₀⟩ < 1)
    (κ : ℝ)
    (hκ0 : ∀ E ∈ capacityCore ν, -E ⟨0, zeroMem_llrSet hx₀⟩ / (1 - E ⟨0, zeroMem_llrSet hx₀⟩) ≤ κ)
    (hκ1 : κ ≤ 1) :
    FiniteCapacity ↥X :=
  updatingCapacity X x₀ hx₀ ν hν κ ((forall_div_le_kappa_iff hx₀ hν hElt hκ1).mp hκ0) hκ1

/-- Pointwise evaluation of `updatingCapacityOfDiv`. -/
@[simp, grind =]
theorem updatingCapacityOfDiv_apply (X : Finset ℝ) (x₀ : ℝ) (hx₀ : x₀ ∈ X)
    (ν : FiniteCapacity ↥(llrSet X x₀)) (hν : IsConvexCapacity ν)
    (hElt : ∀ E ∈ capacityCore ν, E ⟨0, zeroMem_llrSet hx₀⟩ < 1)
    (κ : ℝ)
    (hκ0 : ∀ E ∈ capacityCore ν, -E ⟨0, zeroMem_llrSet hx₀⟩ / (1 - E ⟨0, zeroMem_llrSet hx₀⟩) ≤ κ)
    (hκ1 : κ ≤ 1) (K : Finset ↥X) :
    updatingCapacityOfDiv X x₀ hx₀ ν hν hElt κ hκ0 hκ1 K =
      (1 - κ) * ν (shiftFinset K x₀) + κ * (if (⟨x₀, hx₀⟩ : ↥X) ∈ K then 1 else 0) :=
  rfl

/-- For every convex experiment capacity `ν` and parameter `κ` with `κ ≤ 1` and
`0 ≤ (1 - κ) * ν {0} + κ`, the updating capacity `updatingCapacity X x₀ hx₀ ν hν κ hκ0 hκ1` is a
convex capacity on `↥X`. -/
theorem isConvexCapacity_updatingCapacity (X : Finset ℝ) (x₀ : ℝ) (hx₀ : x₀ ∈ X)
    (ν : FiniteCapacity ↥(llrSet X x₀)) (hν : IsConvexCapacity ν)
    (κ : ℝ) (hκ0 : 0 ≤ (1 - κ) * ν {⟨0, zeroMem_llrSet hx₀⟩} + κ) (hκ1 : κ ≤ 1) :
    IsConvexCapacity (updatingCapacity X x₀ hx₀ ν hν κ hκ0 hκ1) := by
  classical
  rw [isConvexCapacity_iff]
  intro K₁ K₂
  simp only [updatingCapacity_apply, shiftFinset_union, shiftFinset_inter]
  have hsup :
      (1 - κ) * ν (shiftFinset K₁ x₀) + (1 - κ) * ν (shiftFinset K₂ x₀) ≤
        (1 - κ) * ν (shiftFinset K₁ x₀ ∪ shiftFinset K₂ x₀) +
          (1 - κ) * ν (shiftFinset K₁ x₀ ∩ shiftFinset K₂ x₀) := by
    have hmul := mul_le_mul_of_nonneg_left
      (hν.supermodular (shiftFinset K₁ x₀) (shiftFinset K₂ x₀)) (sub_nonneg.mpr hκ1)
    linarith
  have hdirac :
      κ * (if (⟨x₀, hx₀⟩ : ↥X) ∈ K₁ then (1 : ℝ) else 0) +
          κ * (if (⟨x₀, hx₀⟩ : ↥X) ∈ K₂ then (1 : ℝ) else 0) =
        κ * (if (⟨x₀, hx₀⟩ : ↥X) ∈ K₁ ∪ K₂ then (1 : ℝ) else 0) +
          κ * (if (⟨x₀, hx₀⟩ : ↥X) ∈ K₁ ∩ K₂ then (1 : ℝ) else 0) := by
    by_cases h1 : (⟨x₀, hx₀⟩ : ↥X) ∈ K₁ <;> by_cases h2 : (⟨x₀, hx₀⟩ : ↥X) ∈ K₂
    · have hu : (⟨x₀, hx₀⟩ : ↥X) ∈ K₁ ∪ K₂ := Finset.mem_union_left K₂ h1
      have hi : (⟨x₀, hx₀⟩ : ↥X) ∈ K₁ ∩ K₂ := Finset.mem_inter.mpr ⟨h1, h2⟩
      rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left hu, ite_eq_left hi]
    · have hu : (⟨x₀, hx₀⟩ : ↥X) ∈ K₁ ∪ K₂ := Finset.mem_union_left K₂ h1
      have hi : (⟨x₀, hx₀⟩ : ↥X) ∉ K₁ ∩ K₂ := fun h ↦ h2 (Finset.mem_inter.mp h).2
      rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left hu, ite_eq_right hi]
    · have hu : (⟨x₀, hx₀⟩ : ↥X) ∈ K₁ ∪ K₂ := Finset.mem_union_right K₁ h2
      have hi : (⟨x₀, hx₀⟩ : ↥X) ∉ K₁ ∩ K₂ := fun h ↦ h1 (Finset.mem_inter.mp h).1
      rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left hu, ite_eq_right hi]
      ring
    · have hu : (⟨x₀, hx₀⟩ : ↥X) ∉ K₁ ∪ K₂ := by
        rw [Finset.mem_union]
        tauto
      have hi : (⟨x₀, hx₀⟩ : ↥X) ∉ K₁ ∩ K₂ := fun h ↦ h1 (Finset.mem_inter.mp h).1
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right hu, ite_eq_right hi]
  linarith

/-- Core identification `\eqref{core-P}`: when `ℰ = capacityCore ν` for a convex capacity `ν` on
`llrSet X x₀`, the posterior belief set `updatingCredalSet X x₀ (capacityCore ν) κ` equals the core
of `updatingCapacity X x₀ hx₀ ν hν κ hκ0 hκ1`. -/
theorem updatingCredalSet_eq_capacityCore (X : Finset ℝ) (x₀ : ℝ) (hx₀ : x₀ ∈ X)
    (ν : FiniteCapacity ↥(llrSet X x₀)) (hν : IsConvexCapacity ν)
    (κ : ℝ) (hκ0 : 0 ≤ (1 - κ) * ν {⟨0, zeroMem_llrSet hx₀⟩} + κ) (hκ1 : κ ≤ 1) :
    updatingCredalSet X x₀ (capacityCore ν) κ =
      capacityCore (updatingCapacity X x₀ hx₀ ν hν κ hκ0 hκ1) := by
  classical
  ext p
  rw [mem_updatingCredalSet_iff, mem_capacityCore_iff]
  refine ⟨?_, fun ⟨hp, hdom⟩ ↦ ?_⟩
  · rintro ⟨E, hE, rfl⟩
    have hE_prob := (mem_capacityCore_iff.mp hE).1
    have hE0 : ν {⟨0, zeroMem_llrSet hx₀⟩} ≤ E ⟨0, zeroMem_llrSet hx₀⟩ := by
      have h := (mem_capacityCore_iff.mp hE).2 {⟨0, zeroMem_llrSet hx₀⟩}
      rwa [Finset.sum_singleton] at h
    have h1κ : 0 ≤ 1 - κ := sub_nonneg.mpr hκ1
    have hpos0 : 0 ≤ (1 - κ) * E ⟨0, zeroMem_llrSet hx₀⟩ + κ := by nlinarith
    refine ⟨isProbDist_kappaUpdate hx₀ hE_prob hpos0 hκ1, fun K ↦ ?_⟩
    rw [updatingCapacity_apply, sum_kappaUpdate hx₀ κ E K]
    have hdomE := (mem_capacityCore_iff.mp hE).2 (shiftFinset K x₀)
    have hmul : (1 - κ) * ν (shiftFinset K x₀) ≤ (1 - κ) * ∑ ℓ ∈ shiftFinset K x₀, E ℓ :=
      mul_le_mul_of_nonneg_left hdomE h1κ
    linarith
  · rcases eq_or_lt_of_le hκ1 with rfl | hκlt
    · obtain ⟨E₀, hE₀⟩ := hν.capacityCore_nonempty
      refine ⟨E₀, hE₀, ?_⟩
      ext x
      rw [kappaUpdate_one]
      dsimp only
      have hx₀_mem : (⟨x₀, hx₀⟩ : ↥X) ∈ ({⟨x₀, hx₀⟩} : Finset ↥X) := Finset.mem_singleton_self _
      have hp_x₀ : p ⟨x₀, hx₀⟩ = 1 := by
        have h1 : (1 : ℝ) ≤ p ⟨x₀, hx₀⟩ := by
          have h := hdom {⟨x₀, hx₀⟩}
          rw [updatingCapacity_apply, ite_eq_left hx₀_mem, Finset.sum_singleton] at h
          linarith
        exact le_antisymm (hp.le_one ⟨x₀, hx₀⟩) h1
      by_cases hx : x.1 = x₀
      · have hxeq : x = ⟨x₀, hx₀⟩ := Subtype.ext hx
        rw [ite_eq_left hx, hxeq, hp_x₀]
      · rw [ite_eq_right hx]
        have hne : x ≠ ⟨x₀, hx₀⟩ := fun h ↦ hx (congrArg Subtype.val h)
        have hsum := Finset.add_sum_erase Finset.univ p (Finset.mem_univ (⟨x₀, hx₀⟩ : ↥X))
        rw [hp.sum_eq_one, hp_x₀] at hsum
        have herase : ∑ y ∈ (Finset.univ : Finset ↥X).erase ⟨x₀, hx₀⟩, p y = 0 := by linarith
        exact (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ hp.nonneg y).mp herase x
          (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ x⟩)
    · have hden : 0 < 1 - κ := sub_pos.mpr hκlt
      let E : ↥(llrSet X x₀) → ℝ := fun ℓ ↦
        (p ((llrEquiv X x₀).symm ℓ) - κ * (if ℓ.1 = 0 then 1 else 0)) / (1 - κ)
      have hp_eq : p = kappaUpdate X x₀ κ E := by
        ext x
        rw [kappaUpdate_apply, bayesianUpdate_apply]
        dsimp only [E]
        rw [(llrEquiv X x₀).symm_apply_apply x, llrEquiv_apply]
        have hiff : x.1 - x₀ = 0 ↔ x.1 = x₀ := sub_eq_zero
        by_cases hx : x.1 = x₀
        · have hx' : x.1 - x₀ = 0 := hiff.mpr hx
          rw [ite_eq_left hx', ite_eq_left hx]
          have hne : 1 - κ ≠ 0 := hden.ne'
          field_simp [hne]
          ring
        · have hx' : x.1 - x₀ ≠ 0 := mt hiff.mp hx
          rw [ite_eq_right hx', ite_eq_right hx]
          have hne : 1 - κ ≠ 0 := hden.ne'
          field_simp [hne]
          ring
      have hdomE : ∀ S : Finset ↥(llrSet X x₀), ν S ≤ ∑ ℓ ∈ S, E ℓ := by
        intro S
        let K : Finset ↥X := unshiftFinset S
        have hK_dom := hdom K
        simp only [K, updatingCapacity_apply, shiftFinset_unshiftFinset,
          zeroMem_unshiftFinset_iff hx₀ S] at hK_dom
        have hsumE :
            ∑ ℓ ∈ S, E ℓ =
              ((∑ x ∈ K, p x) -
                κ * (if (⟨0, zeroMem_llrSet hx₀⟩ : ↥(llrSet X x₀)) ∈ S then 1 else 0)) /
                (1 - κ) := by
          have hcongr :
              ∑ ℓ ∈ S, (p ((llrEquiv X x₀).symm ℓ) - κ * (if ℓ.1 = 0 then (1 : ℝ) else 0)) =
                (∑ ℓ ∈ S, p ((llrEquiv X x₀).symm ℓ)) -
                  κ * ∑ ℓ ∈ S, (if ℓ.1 = 0 then (1 : ℝ) else 0) := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
          have hsum_p : (∑ ℓ ∈ S, p ((llrEquiv X x₀).symm ℓ)) = ∑ x ∈ K, p x :=
            (Finset.sum_map S (llrEquiv X x₀).symm.toEmbedding p).symm
          have hsum_d :
              (∑ ℓ ∈ S, if ℓ.1 = 0 then (1 : ℝ) else 0) =
                if (⟨0, zeroMem_llrSet hx₀⟩ : ↥(llrSet X x₀)) ∈ S then 1 else 0 := by
            have hcongr2 :
                (∑ ℓ ∈ S, if ℓ.1 = 0 then (1 : ℝ) else 0) =
                  ∑ ℓ ∈ S, if ℓ = (⟨0, zeroMem_llrSet hx₀⟩ : ↥(llrSet X x₀)) then 1 else 0 :=
              Finset.sum_congr rfl fun ℓ _ ↦ by simp [Subtype.ext_iff]
            rw [hcongr2, Finset.sum_ite_eq']
          simp only [E, ← Finset.sum_div, hcongr, hsum_p, hsum_d]
        rw [hsumE, le_div_iff₀ hden]
        linarith
      have hE_prob : IsProbDist E := by
        refine isProbDist_iff.mpr ⟨fun ℓ ↦ ?_, ?_⟩
        · have h1 := hdomE {ℓ}
          rw [Finset.sum_singleton] at h1
          exact (ν.nonneg {ℓ}).trans h1
        · have hcongr :
              ∑ ℓ : ↥(llrSet X x₀),
                  (p ((llrEquiv X x₀).symm ℓ) - κ * (if ℓ.1 = 0 then (1 : ℝ) else 0)) =
                (∑ x : ↥X, p x) -
                  κ * ∑ ℓ : ↥(llrSet X x₀), (if ℓ.1 = 0 then (1 : ℝ) else 0) := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
            congr 1
            exact Fintype.sum_equiv (llrEquiv X x₀).symm _ p fun _ ↦ rfl
          have hsum_d :
              (∑ ℓ : ↥(llrSet X x₀), if ℓ.1 = 0 then (1 : ℝ) else 0) = 1 := by
            have hcongr2 :
                (∑ ℓ : ↥(llrSet X x₀), if ℓ.1 = 0 then (1 : ℝ) else 0) =
                  ∑ ℓ : ↥(llrSet X x₀),
                    if ℓ = (⟨0, zeroMem_llrSet hx₀⟩ : ↥(llrSet X x₀)) then 1 else 0 :=
              Finset.sum_congr rfl fun ℓ _ ↦ by simp [Subtype.ext_iff]
            rw [hcongr2, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
          simp only [E, ← Finset.sum_div, hcongr, hp.sum_eq_one, hsum_d, mul_one]
          exact div_self hden.ne'
      exact ⟨E, mem_capacityCore_iff.mpr ⟨hE_prob, hdomE⟩, hp_eq⟩

/-- Core identification `\eqref{core-P}` expressed via `updatingCapacityOfDiv`. -/
theorem updatingCredalSet_eq_capacityCore_of_div (X : Finset ℝ) (x₀ : ℝ) (hx₀ : x₀ ∈ X)
    (ν : FiniteCapacity ↥(llrSet X x₀)) (hν : IsConvexCapacity ν)
    (hElt : ∀ E ∈ capacityCore ν, E ⟨0, zeroMem_llrSet hx₀⟩ < 1)
    (κ : ℝ)
    (hκ0 : ∀ E ∈ capacityCore ν, -E ⟨0, zeroMem_llrSet hx₀⟩ / (1 - E ⟨0, zeroMem_llrSet hx₀⟩) ≤ κ)
    (hκ1 : κ ≤ 1) :
    updatingCredalSet X x₀ (capacityCore ν) κ =
      capacityCore (updatingCapacityOfDiv X x₀ hx₀ ν hν hElt κ hκ0 hκ1) :=
  updatingCredalSet_eq_capacityCore X x₀ hx₀ ν hν κ
    ((forall_div_le_kappa_iff hx₀ hν hElt hκ1).mp hκ0) hκ1

end UpdatingCapacityAndCore

/-! ### 4. Average updating bias, main characterization, and impossibility -/

section AverageBiasAndCharacterization

/-- The average updating bias $\kappa_Q = \sum_{i \in I} Q(i)\kappa(i)$ implied by a distribution
`Q` over updating rules. -/
def avgUpdatingBias {I : Type*} [Fintype I] (Q : I → ℝ) (κ : I → ℝ) : ℝ :=
  ∑ i : I, Q i * κ i

/-- Definitional formula for `avgUpdatingBias`. -/
theorem avgUpdatingBias_def {I : Type*} [Fintype I] (Q : I → ℝ) (κ : I → ℝ) :
    avgUpdatingBias Q κ = ∑ i : I, Q i * κ i :=
  rfl

/-- If `Q` is a probability distribution and `κ i ≤ 1` for all `i`, then
`avgUpdatingBias Q κ ≤ 1`. -/
theorem avgUpdatingBias_le_one {I : Type*} [Fintype I] {Q κ : I → ℝ}
    (hQ : IsProbDist Q) (hκ1 : ∀ i, κ i ≤ 1) :
    avgUpdatingBias Q κ ≤ 1 := by
  rw [avgUpdatingBias_def, ← hQ.sum_eq_one]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_of_le_one_right (hQ.nonneg i) (hκ1 i)

private lemma avgUpdatingBias_lower_bound {I : Type*} [Fintype I] {Q κ : I → ℝ}
    (hQ : IsProbDist Q) (a : ℝ) (hκ0 : ∀ i, 0 ≤ (1 - κ i) * a + κ i) :
    0 ≤ (1 - avgUpdatingBias Q κ) * a + avgUpdatingBias Q κ := by
  have hcongr :
      (1 - avgUpdatingBias Q κ) * a + avgUpdatingBias Q κ =
        ∑ i : I, Q i * ((1 - κ i) * a + κ i) := by
    have hcongr' :
        (∑ i : I, Q i * ((1 - κ i) * a + κ i)) =
          ∑ i : I, ((Q i - Q i * κ i) * a + Q i * κ i) :=
      Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hcongr', Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib,
      hQ.sum_eq_one]
    rfl
  rw [hcongr]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hQ.nonneg i) (hκ0 i)

/-- Mixing the updating capacities `updatingCapacity ... (κ i)` with weights `Q` equals
`updatingCapacity ... (avgUpdatingBias Q κ)`. -/
theorem sum_mul_updatingCapacity_eq {I : Type*} [Fintype I] (X : Finset ℝ) (x₀ : ℝ)
    (hx₀ : x₀ ∈ X) (ν : FiniteCapacity ↥(llrSet X x₀)) (hν : IsConvexCapacity ν)
    {Q κ : I → ℝ} (hQ : IsProbDist Q)
    (hκ0 : ∀ i, 0 ≤ (1 - κ i) * ν {⟨0, zeroMem_llrSet hx₀⟩} + κ i)
    (hκ1 : ∀ i, κ i ≤ 1)
    (havg0 : 0 ≤ (1 - avgUpdatingBias Q κ) * ν {⟨0, zeroMem_llrSet hx₀⟩} + avgUpdatingBias Q κ)
    (havg1 : avgUpdatingBias Q κ ≤ 1) (K : Finset ↥X) :
    (∑ i : I, Q i * updatingCapacity X x₀ hx₀ ν hν (κ i) (hκ0 i) (hκ1 i) K) =
      updatingCapacity X x₀ hx₀ ν hν (avgUpdatingBias Q κ) havg0 havg1 K := by
  classical
  simp only [updatingCapacity_apply, mul_add]
  rw [Finset.sum_add_distrib]
  have h1 :
      (∑ i : I, Q i * ((1 - κ i) * ν (shiftFinset K x₀))) =
        (1 - avgUpdatingBias Q κ) * ν (shiftFinset K x₀) := by
    have hcongr :
        (∑ i : I, Q i * ((1 - κ i) * ν (shiftFinset K x₀))) =
          ∑ i : I, (Q i - Q i * κ i) * ν (shiftFinset K x₀) :=
      Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hcongr, ← Finset.sum_mul, Finset.sum_sub_distrib, hQ.sum_eq_one]
    rfl
  have h2 :
      (∑ i : I, Q i * (κ i * (if (⟨x₀, hx₀⟩ : ↥X) ∈ K then (1 : ℝ) else 0))) =
        avgUpdatingBias Q κ * (if (⟨x₀, hx₀⟩ : ↥X) ∈ K then 1 else 0) := by
    have hcongr :
        (∑ i : I, Q i * (κ i * (if (⟨x₀, hx₀⟩ : ↥X) ∈ K then (1 : ℝ) else 0))) =
          ∑ i : I, (Q i * κ i) * (if (⟨x₀, hx₀⟩ : ↥X) ∈ K then (1 : ℝ) else 0) :=
      Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hcongr, ← Finset.sum_mul]
    rfl
  rw [h1, h2]

private noncomputable def singletonMenus (X : Finset ℝ) : Finset (Finset ↥X) :=
  Finset.univ.image (fun x : ↥X ↦ ({x} : Finset ↥X))

private lemma singletonMenus_nonempty {X : Finset ℝ} {x₀ : ℝ} (hx₀ : x₀ ∈ X) :
    (singletonMenus X).Nonempty := by
  classical
  exact ⟨{⟨x₀, hx₀⟩}, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩

private noncomputable def singletonChoice (X : Finset ℝ) (A : ↥(singletonMenus X)) : ↥X :=
  (Finset.mem_image.mp A.2).choose

private lemma singleton_singletonChoice_eq (X : Finset ℝ) (A : ↥(singletonMenus X)) :
    ({singletonChoice X A} : Finset ↥X) = A.1 :=
  (Finset.mem_image.mp A.2).choose_spec.2

private lemma choiceSet_singletonChoice_eq (X : Finset ℝ) :
    choiceSet (singletonMenus X) (singletonChoice X) = Finset.univ := by
  classical
  refine Finset.eq_univ_iff_forall.mpr fun x ↦ ?_
  rw [mem_choiceSet_iff]
  have hmem : ({x} : Finset ↥X) ∈ singletonMenus X :=
    Finset.mem_image_of_mem _ (Finset.mem_univ x)
  refine ⟨⟨{x}, hmem⟩, ?_⟩
  exact Finset.singleton_injective (singleton_singletonChoice_eq X ⟨{x}, hmem⟩)

private noncomputable def choiceUnivEquiv (X : Finset ℝ) :
    ↥X ≃ ↥(choiceSet (singletonMenus X) (singletonChoice X)) where
  toFun x := ⟨x, (choiceSet_singletonChoice_eq X).symm ▸ Finset.mem_univ x⟩
  invFun c := c.1
  left_inv _ := rfl
  right_inv _ := Subtype.ext rfl

private lemma updatingRationalizes_iff_rationalizes {I : Type*} [Fintype I] (X : Finset ℝ) (x₀ : ℝ)
    (ℰ : Set (↥(llrSet X x₀) → ℝ)) (κ : I → ℝ) (emp : ↥X → ℝ) (Q : I → ℝ) :
    UpdatingRationalizes X x₀ ℰ κ emp Q ↔
      Rationalizes (singletonMenus X) (fun _ : I ↦ singletonChoice X)
        (fun i ↦ {q | (q ∘ choiceUnivEquiv X) ∈ updatingCredalSet X x₀ ℰ (κ i)}) emp Q := by
  rw [updatingRationalizes_iff_exists, rationalizes_iff]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨ρ, hρ, hemp⟩
    refine ⟨fun i c ↦ ρ i ((choiceUnivEquiv X).symm c), fun i ↦ ?_, fun x ↦ ?_⟩
    · rw [Set.mem_ofPred_eq]
      have hcomp :
          ((fun c ↦ ρ i ((choiceUnivEquiv X).symm c)) ∘ choiceUnivEquiv X) = ρ i := by
        ext y
        simp
      rw [hcomp]
      exact hρ i
    · rw [hemp x]
      refine Finset.sum_congr rfl fun i _ ↦ congrArg (Q i * ·) ?_
      have hx : x ∈ choiceSet (singletonMenus X) (singletonChoice X) :=
        (choiceSet_singletonChoice_eq X).symm ▸ Finset.mem_univ x
      rw [extendProbDist_of_mem _ hx]
      rfl
  · rintro ⟨q, hq, hemp⟩
    refine ⟨fun i ↦ q i ∘ choiceUnivEquiv X, fun i ↦ ?_, fun x ↦ ?_⟩
    · have hi := hq i
      rwa [Set.mem_ofPred_eq] at hi
    · rw [hemp x]
      refine Finset.sum_congr rfl fun i _ ↦ congrArg (Q i * ·) ?_
      have hx : x ∈ choiceSet (singletonMenus X) (singletonChoice X) :=
        (choiceSet_singletonChoice_eq X).symm ▸ Finset.mem_univ x
      rw [extendProbDist_of_mem _ hx]
      rfl

private lemma extend_comap_choiceUnivEquiv (X : Finset ℝ) {x₀ : ℝ} (hx₀ : x₀ ∈ X)
    (μ : FiniteCapacity ↥X) (K : Finset ↥X) :
    (μ.comap (choiceUnivEquiv X).symm).extend
        (choiceSet_nonempty (singletonMenus_nonempty hx₀) (singletonChoice X)) K =
      μ K := by
  classical
  rw [FiniteCapacity.extend_apply, FiniteCapacity.comap_apply]
  refine congrArg μ ?_
  ext x
  simp only [Finset.mem_map, Finset.mem_subtype, Finset.mem_inter]
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨c, ⟨hcK, _⟩, rfl⟩
    exact hcK
  · exact ⟨choiceUnivEquiv X x, ⟨hx, (choiceUnivEquiv X x).2⟩, rfl⟩

/-- Main characterization `\eqref{lamda-K}` of rationalizability for updating rules (Section 3),
derived from Theorem `\ref{thm-main}` (`rationalizes_iff_forall_sum_mul_le`): when
`ℰ = capacityCore ν` for a convex capacity `ν` on `llrSet X x₀`, `Q` rationalizes `emp` if and only
if `Q` is a probability distribution and for every `K : Finset ↥X`,
- `(1 - κ_Q) * ν (K - {x₀}) ≤ ∑ x ∈ K, emp x` when `x₀ ∉ K`, and
- `(1 - κ_Q) * ν (K - {x₀}) + κ_Q ≤ ∑ x ∈ K, emp x` when `x₀ ∈ K`,
where `κ_Q = avgUpdatingBias Q κ`. -/
theorem updatingRationalizes_iff {I : Type*} [Fintype I] (X : Finset ℝ) (x₀ : ℝ)
    (hx₀ : x₀ ∈ X) (ν : FiniteCapacity ↥(llrSet X x₀)) (hν : IsConvexCapacity ν)
    (κ : I → ℝ) (hκ0 : ∀ i, 0 ≤ (1 - κ i) * ν {⟨0, zeroMem_llrSet hx₀⟩} + κ i)
    (hκ1 : ∀ i, κ i ≤ 1) {emp : ↥X → ℝ} (hemp : IsProbDist emp) (Q : I → ℝ) :
    UpdatingRationalizes X x₀ (capacityCore ν) κ emp Q ↔
      IsProbDist Q ∧
        (∀ K : Finset ↥X, (⟨x₀, hx₀⟩ : ↥X) ∉ K →
          (1 - avgUpdatingBias Q κ) * ν (shiftFinset K x₀) ≤ ∑ x ∈ K, emp x) ∧
        (∀ K : Finset ↥X, (⟨x₀, hx₀⟩ : ↥X) ∈ K →
          (1 - avgUpdatingBias Q κ) * ν (shiftFinset K x₀) + avgUpdatingBias Q κ ≤
            ∑ x ∈ K, emp x) := by
  classical
  let d : I → ↥(singletonMenus X) → ↥X := fun _ ↦ singletonChoice X
  let νCap : I → FiniteCapacity ↥(choiceSet (singletonMenus X) (singletonChoice X)) :=
    fun i ↦ (updatingCapacity X x₀ hx₀ ν hν (κ i) (hκ0 i) (hκ1 i)).comap
      (choiceUnivEquiv X).symm
  have hνCap : ∀ i, IsConvexCapacity (νCap i) := fun i ↦
    isConvexCapacity_comap (choiceUnivEquiv X).symm
      (isConvexCapacity_updatingCapacity X x₀ hx₀ ν hν (κ i) (hκ0 i) (hκ1 i))
  let R : I → Set (↥(choiceSet (singletonMenus X) (singletonChoice X)) → ℝ) :=
    fun i ↦ {q | (q ∘ choiceUnivEquiv X) ∈ updatingCredalSet X x₀ (capacityCore ν) (κ i)}
  have hcore : ∀ i, R i = capacityCore (νCap i) := by
    intro i
    dsimp only [R, νCap]
    rw [updatingCredalSet_eq_capacityCore X x₀ hx₀ ν hν (κ i) (hκ0 i) (hκ1 i),
      capacityCore_comap (choiceUnivEquiv X).symm
        (updatingCapacity X x₀ hx₀ ν hν (κ i) (hκ0 i) (hκ1 i))]
    ext q
    simp only [Set.mem_ofPred_eq]
    refine ⟨fun hq ↦ ⟨q ∘ choiceUnivEquiv X, hq, ?_⟩, ?_⟩
    · ext c
      rfl
    · rintro ⟨p, hp, rfl⟩
      have hcomp : (p ∘ (choiceUnivEquiv X).symm) ∘ choiceUnivEquiv X = p := by
        ext x
        simp
      rwa [hcomp]
  rw [updatingRationalizes_iff_rationalizes X x₀ (capacityCore ν) κ emp Q,
    rationalizes_iff_forall_sum_mul_le (singletonMenus_nonempty hx₀) d νCap hνCap R hcore hemp Q]
  refine and_congr_right fun hQ ↦ ?_
  have havg0 :
      0 ≤ (1 - avgUpdatingBias Q κ) * ν {⟨0, zeroMem_llrSet hx₀⟩} + avgUpdatingBias Q κ :=
    avgUpdatingBias_lower_bound hQ (ν {⟨0, zeroMem_llrSet hx₀⟩}) hκ0
  have havg1 : avgUpdatingBias Q κ ≤ 1 := avgUpdatingBias_le_one hQ hκ1
  have hmix : ∀ K : Finset ↥X,
      (∑ i : I, Q i * (νCap i).extend
          (choiceSet_nonempty (singletonMenus_nonempty hx₀) (singletonChoice X)) K) =
        updatingCapacity X x₀ hx₀ ν hν (avgUpdatingBias Q κ) havg0 havg1 K := by
    intro K
    have hcongr :
        (∑ i : I, Q i * (νCap i).extend
            (choiceSet_nonempty (singletonMenus_nonempty hx₀) (singletonChoice X)) K) =
          ∑ i : I, Q i * updatingCapacity X x₀ hx₀ ν hν (κ i) (hκ0 i) (hκ1 i) K :=
      Finset.sum_congr rfl fun i _ ↦
        congrArg (Q i * ·) (extend_comap_choiceUnivEquiv X hx₀ _ K)
    rw [hcongr]
    exact sum_mul_updatingCapacity_eq X x₀ hx₀ ν hν hQ hκ0 hκ1 havg0 havg1 K
  simp_rw [hmix, updatingCapacity_apply]
  refine ⟨fun hK ↦ ⟨fun K hxK ↦ ?_, fun K hxK ↦ ?_⟩, fun ⟨hnot, hmem⟩ K ↦ ?_⟩
  · have hspec := hK K
    rwa [ite_eq_right hxK, mul_zero, add_zero] at hspec
  · have hspec := hK K
    rwa [ite_eq_left hxK, mul_one] at hspec
  · by_cases hxK : (⟨x₀, hx₀⟩ : ↥X) ∈ K
    · rw [ite_eq_left hxK, mul_one]
      exact hmem K hxK
    · rw [ite_eq_right hxK, mul_zero, add_zero]
      exact hnot K hxK

/-- Main characterization `\eqref{lamda-K}` under the literal division lower bound
`∀ i, ∀ E ∈ capacityCore ν, -E 0 / (1 - E 0) ≤ κ i` (with `E 0 < 1`). -/
theorem updatingRationalizes_iff_of_div {I : Type*} [Fintype I] (X : Finset ℝ) (x₀ : ℝ)
    (hx₀ : x₀ ∈ X) (ν : FiniteCapacity ↥(llrSet X x₀)) (hν : IsConvexCapacity ν)
    (hElt : ∀ E ∈ capacityCore ν, E ⟨0, zeroMem_llrSet hx₀⟩ < 1)
    (κ : I → ℝ)
    (hκ0 : ∀ i, ∀ E ∈ capacityCore ν,
      -E ⟨0, zeroMem_llrSet hx₀⟩ / (1 - E ⟨0, zeroMem_llrSet hx₀⟩) ≤ κ i)
    (hκ1 : ∀ i, κ i ≤ 1) {emp : ↥X → ℝ} (hemp : IsProbDist emp) (Q : I → ℝ) :
    UpdatingRationalizes X x₀ (capacityCore ν) κ emp Q ↔
      IsProbDist Q ∧
        (∀ K : Finset ↥X, (⟨x₀, hx₀⟩ : ↥X) ∉ K →
          (1 - avgUpdatingBias Q κ) * ν (shiftFinset K x₀) ≤ ∑ x ∈ K, emp x) ∧
        (∀ K : Finset ↥X, (⟨x₀, hx₀⟩ : ↥X) ∈ K →
          (1 - avgUpdatingBias Q κ) * ν (shiftFinset K x₀) + avgUpdatingBias Q κ ≤
            ∑ x ∈ K, emp x) :=
  updatingRationalizes_iff X x₀ hx₀ ν hν κ
    (fun i ↦ (forall_div_le_kappa_iff hx₀ hν hElt (hκ1 i)).mp (hκ0 i)) hκ1 hemp Q

/-- Representative-agent equivalence (Section 3, lines 1108–1113): `Q` rationalizes `emp` given
`capacityCore ν` if and only if `Q` is a probability distribution and `emp` belongs to the
representative-agent credal set `updatingCredalSet X x₀ (capacityCore ν) (avgUpdatingBias Q κ)`. -/
theorem updatingRationalizes_iff_mem_updatingCredalSet {I : Type*} [Fintype I] (X : Finset ℝ)
    (x₀ : ℝ) (hx₀ : x₀ ∈ X) (ν : FiniteCapacity ↥(llrSet X x₀)) (hν : IsConvexCapacity ν)
    (κ : I → ℝ) (hκ0 : ∀ i, 0 ≤ (1 - κ i) * ν {⟨0, zeroMem_llrSet hx₀⟩} + κ i)
    (hκ1 : ∀ i, κ i ≤ 1) {emp : ↥X → ℝ} (hemp : IsProbDist emp) (Q : I → ℝ) :
    UpdatingRationalizes X x₀ (capacityCore ν) κ emp Q ↔
      IsProbDist Q ∧ emp ∈ updatingCredalSet X x₀ (capacityCore ν) (avgUpdatingBias Q κ) := by
  classical
  rw [updatingRationalizes_iff X x₀ hx₀ ν hν κ hκ0 hκ1 hemp Q]
  refine and_congr_right fun hQ ↦ ?_
  have havg0 :
      0 ≤ (1 - avgUpdatingBias Q κ) * ν {⟨0, zeroMem_llrSet hx₀⟩} + avgUpdatingBias Q κ :=
    avgUpdatingBias_lower_bound hQ (ν {⟨0, zeroMem_llrSet hx₀⟩}) hκ0
  have havg1 : avgUpdatingBias Q κ ≤ 1 := avgUpdatingBias_le_one hQ hκ1
  rw [updatingCredalSet_eq_capacityCore X x₀ hx₀ ν hν (avgUpdatingBias Q κ) havg0 havg1,
    mem_capacityCore_iff, and_iff_right hemp]
  simp only [updatingCapacity_apply]
  refine ⟨fun ⟨hnot, hmem⟩ K ↦ ?_, fun hK ↦ ⟨fun K hxK ↦ ?_, fun K hxK ↦ ?_⟩⟩
  · by_cases hxK : (⟨x₀, hx₀⟩ : ↥X) ∈ K
    · rw [ite_eq_left hxK, mul_one]
      exact hmem K hxK
    · rw [ite_eq_right hxK, mul_zero, add_zero]
      exact hnot K hxK
  · have hspec := hK K
    rwa [ite_eq_right hxK, mul_zero, add_zero] at hspec
  · have hspec := hK K
    rwa [ite_eq_left hxK, mul_one] at hspec

/-- Lower-envelope identities for the shifted capacity `\eqref{K*}`:
`ν (shiftFinset K x₀) = sInf {E(K - {x₀}) : E ∈ core(ν)} = sInf {ψ^{BR}(E)(K) : E ∈ core(ν)}`. -/
theorem shiftFinset_capacity_eq_sInf (X : Finset ℝ) (x₀ : ℝ)
    (ν : FiniteCapacity ↥(llrSet X x₀)) (hν : IsConvexCapacity ν) (K : Finset ↥X) :
    ν (shiftFinset K x₀) =
        sInf {r : ℝ | ∃ E ∈ capacityCore ν, r = ∑ ℓ ∈ shiftFinset K x₀, E ℓ} ∧
      ν (shiftFinset K x₀) =
        sInf {r : ℝ | ∃ E ∈ capacityCore ν, r = ∑ x ∈ K, bayesianUpdate X x₀ E x} := by
  have h1 := (hν.sInf_capacityCore_sum_eq (shiftFinset K x₀)).symm
  refine ⟨h1, ?_⟩
  rw [h1]
  refine congrArg sInf ?_
  ext r
  simp only [Set.mem_ofPred_eq, sum_bayesianUpdate]

/-- Bayesian-average rationalization characterization (Section 3, lines 1116–1123): when `0`
belongs to the range of `κ` (i.e., `ψ^{BR} ∈ Ψ`), there exists a rationalizing distribution `Q`
with average bias `avgUpdatingBias Q κ = 0` if and only if `emp` is a probability distribution and
`ν (shiftFinset K x₀) ≤ ∑ x ∈ K, emp x` for every `K : Finset ↥X`. -/
theorem exists_updatingRationalizes_avg_zero_iff {I : Type*} [Fintype I] (X : Finset ℝ) (x₀ : ℝ)
    (hx₀ : x₀ ∈ X) (ν : FiniteCapacity ↥(llrSet X x₀)) (hν : IsConvexCapacity ν)
    (κ : I → ℝ) (hBR : ∃ i₀ : I, κ i₀ = 0)
    (hκ0 : ∀ i, 0 ≤ (1 - κ i) * ν {⟨0, zeroMem_llrSet hx₀⟩} + κ i)
    (hκ1 : ∀ i, κ i ≤ 1) (emp : ↥X → ℝ) :
    (∃ Q : I → ℝ, UpdatingRationalizes X x₀ (capacityCore ν) κ emp Q ∧ avgUpdatingBias Q κ = 0) ↔
      IsProbDist emp ∧ ∀ K : Finset ↥X, ν (shiftFinset K x₀) ≤ ∑ x ∈ K, emp x := by
  classical
  refine ⟨?_, fun ⟨hemp, hdom⟩ ↦ ?_⟩
  · rintro ⟨Q, ⟨hQ, ρ, hρ, hemp_eq⟩, havg⟩
    have hemp : IsProbDist emp := by
      refine isProbDist_iff.mpr ⟨fun x ↦ ?_, ?_⟩
      · rw [hemp_eq x]
        refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (hQ.nonneg i) ?_
        have hρ_prob :=
          (mem_capacityCore_iff.mp
            ((updatingCredalSet_eq_capacityCore X x₀ hx₀ ν hν (κ i) (hκ0 i) (hκ1 i)).subset
              (hρ i))).1
        exact hρ_prob.nonneg x
      · simp_rw [hemp_eq]
        rw [Finset.sum_comm]
        have hsum1 : ∀ i : I, ∑ x : ↥X, ρ i x = 1 := fun i ↦
          (mem_capacityCore_iff.mp
            ((updatingCredalSet_eq_capacityCore X x₀ hx₀ ν hν (κ i) (hκ0 i) (hκ1 i)).subset
              (hρ i))).1.sum_eq_one
        simp only [← Finset.mul_sum, hsum1, mul_one, hQ.sum_eq_one]
    have hchar := (updatingRationalizes_iff X x₀ hx₀ ν hν κ hκ0 hκ1 hemp Q).mp ⟨hQ, ρ, hρ, hemp_eq⟩
    simp only [havg, sub_zero, one_mul, add_zero] at hchar
    refine ⟨hemp, fun K ↦ ?_⟩
    by_cases hxK : (⟨x₀, hx₀⟩ : ↥X) ∈ K
    · exact hchar.2.2 K hxK
    · exact hchar.2.1 K hxK
  · obtain ⟨i₀, hi₀⟩ := hBR
    let Q : I → ℝ := fun i ↦ if i = i₀ then 1 else 0
    have hQ : IsProbDist Q := isProbDist_ite_eq i₀
    have havg : avgUpdatingBias Q κ = 0 := by
      rw [avgUpdatingBias_def]
      have hcongr : (∑ i : I, Q i * κ i) = ∑ i : I, if i = i₀ then κ i else 0 :=
        Finset.sum_congr rfl fun i _ ↦ by
          dsimp only [Q]
          split_ifs <;> simp
      rw [hcongr, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ i₀), hi₀]
    refine ⟨Q, ?_, havg⟩
    rw [updatingRationalizes_iff X x₀ hx₀ ν hν κ hκ0 hκ1 hemp Q]
    simp only [havg, sub_zero, one_mul, add_zero]
    exact ⟨hQ, fun K _ ↦ hdom K, fun K _ ↦ hdom K⟩

/-- Forced underreaction on average (`\eqref{K*}`, `x₀ ∉ K*`): if `Q` rationalizes `emp` and
`∑ x ∈ K*, emp x < ν (shiftFinset K* x₀)` for some `K*` with `x₀ ∉ K*`, then
`0 < avgUpdatingBias Q κ`. -/
theorem pos_avgUpdatingBias_of_lt {I : Type*} [Fintype I] (X : Finset ℝ) (x₀ : ℝ)
    (hx₀ : x₀ ∈ X) (ν : FiniteCapacity ↥(llrSet X x₀)) (hν : IsConvexCapacity ν)
    (κ : I → ℝ) (hκ0 : ∀ i, 0 ≤ (1 - κ i) * ν {⟨0, zeroMem_llrSet hx₀⟩} + κ i)
    (hκ1 : ∀ i, κ i ≤ 1) {emp : ↥X → ℝ} (hemp : IsProbDist emp) {Q : I → ℝ}
    (hRat : UpdatingRationalizes X x₀ (capacityCore ν) κ emp Q)
    (K : Finset ↥X) (hxK : (⟨x₀, hx₀⟩ : ↥X) ∉ K)
    (hlt : ∑ x ∈ K, emp x < ν (shiftFinset K x₀)) :
    0 < avgUpdatingBias Q κ := by
  have hchar := (updatingRationalizes_iff X x₀ hx₀ ν hν κ hκ0 hκ1 hemp Q).mp hRat
  have hineq := hchar.2.1 K hxK
  have hemp_nonneg : 0 ≤ ∑ x ∈ K, emp x := Finset.sum_nonneg fun x _ ↦ hemp.nonneg x
  have hν_pos : 0 < ν (shiftFinset K x₀) := hemp_nonneg.trans_lt hlt
  have hprod : (1 - avgUpdatingBias Q κ) * ν (shiftFinset K x₀) < 1 * ν (shiftFinset K x₀) := by
    linarith
  have hlt1 : 1 - avgUpdatingBias Q κ < 1 := lt_of_mul_lt_mul_right hprod hν_pos.le
  linarith

/-- Forced overreaction on average (`\eqref{K*}`, `x₀ ∈ K*`): if `Q` rationalizes `emp` and
`∑ x ∈ K*, emp x < ν (shiftFinset K* x₀)` for some `K*` with `x₀ ∈ K*`, then
`avgUpdatingBias Q κ < 0`. -/
theorem neg_avgUpdatingBias_of_lt {I : Type*} [Fintype I] (X : Finset ℝ) (x₀ : ℝ)
    (hx₀ : x₀ ∈ X) (ν : FiniteCapacity ↥(llrSet X x₀)) (hν : IsConvexCapacity ν)
    (κ : I → ℝ) (hκ0 : ∀ i, 0 ≤ (1 - κ i) * ν {⟨0, zeroMem_llrSet hx₀⟩} + κ i)
    (hκ1 : ∀ i, κ i ≤ 1) {emp : ↥X → ℝ} (hemp : IsProbDist emp) {Q : I → ℝ}
    (hRat : UpdatingRationalizes X x₀ (capacityCore ν) κ emp Q)
    (K : Finset ↥X) (hxK : (⟨x₀, hx₀⟩ : ↥X) ∈ K)
    (hlt : ∑ x ∈ K, emp x < ν (shiftFinset K x₀)) :
    avgUpdatingBias Q κ < 0 := by
  have hchar := (updatingRationalizes_iff X x₀ hx₀ ν hν κ hκ0 hκ1 hemp Q).mp hRat
  have hineq := hchar.2.2 K hxK
  have hdiff : avgUpdatingBias Q κ * (1 - ν (shiftFinset K x₀)) < 0 := by linarith
  have h1ν : 0 ≤ 1 - ν (shiftFinset K x₀) := sub_nonneg.mpr (ν.le_one (shiftFinset K x₀))
  by_contra! hnonneg
  have hge : 0 ≤ avgUpdatingBias Q κ * (1 - ν (shiftFinset K x₀)) := mul_nonneg hnonneg h1ν
  linarith

/-- Impossibility theorem (Section 3, lines 1145–1149): if there exist `K₁, K₂ : Finset ↥X` with
`x₀ ∉ K₁`, `x₀ ∈ K₂`, `∑ x ∈ K₁, emp x < ν (shiftFinset K₁ x₀)`, and
`∑ x ∈ K₂, emp x < ν (shiftFinset K₂ x₀)`, then no distribution `Q` over updating rules can
rationalize `emp`. -/
theorem not_updatingRationalizes_of_lt_notMem_and_lt_mem {I : Type*} [Fintype I] (X : Finset ℝ)
    (x₀ : ℝ) (hx₀ : x₀ ∈ X) (ν : FiniteCapacity ↥(llrSet X x₀)) (hν : IsConvexCapacity ν)
    (κ : I → ℝ) (hκ0 : ∀ i, 0 ≤ (1 - κ i) * ν {⟨0, zeroMem_llrSet hx₀⟩} + κ i)
    (hκ1 : ∀ i, κ i ≤ 1) {emp : ↥X → ℝ} (hemp : IsProbDist emp)
    {K₁ K₂ : Finset ↥X} (hx₁ : (⟨x₀, hx₀⟩ : ↥X) ∉ K₁) (hx₂ : (⟨x₀, hx₀⟩ : ↥X) ∈ K₂)
    (hlt₁ : ∑ x ∈ K₁, emp x < ν (shiftFinset K₁ x₀))
    (hlt₂ : ∑ x ∈ K₂, emp x < ν (shiftFinset K₂ x₀)) :
    ¬ ∃ Q : I → ℝ, UpdatingRationalizes X x₀ (capacityCore ν) κ emp Q := by
  rintro ⟨Q, hRat⟩
  have hpos := pos_avgUpdatingBias_of_lt X x₀ hx₀ ν hν κ hκ0 hκ1 hemp hRat K₁ hx₁ hlt₁
  have hneg := neg_avgUpdatingBias_of_lt X x₀ hx₀ ν hν κ hκ0 hκ1 hemp hRat K₂ hx₂ hlt₂
  linarith

end AverageBiasAndCharacterization

/-! ### 5. Non-vacuous witness on `{-1, 0, 1}` -/

section Witness

/-- Concrete non-vacuous witness for Section 3 on `X = {-1, 0, 1}` with prior log-odds `x₀ = 0`,
`ε`-contamination experiment capacity `ν` (`ε = 1/4` around uniform `1/3`), heterogeneous updating
biases `κ = ![1/3, -1/6]` (mixing underreaction and overreaction with positive average bias `1/6`),
and a non-rationalizable empirical distribution witnessing the impossibility theorem. -/
theorem updating_nonvacuous_witness :
    let X : Finset ℝ := {-1, 0, 1}
    let hx₀ : (0 : ℝ) ∈ X := by simp [X]
    let E₀ : ↥(llrSet X 0) → ℝ := fun _ ↦ 1 / 3
    ∃ (hE₀ : IsProbDist E₀)
      (ν : FiniteCapacity ↥(llrSet X 0)) (_ : IsConvexCapacity ν),
      ν = contaminationCapacity hE₀ (by norm_num : (0 : ℝ) ≤ 1 / 4)
          (by norm_num : (1 / 4 : ℝ) ≤ 1) ∧
      (∀ E ∈ capacityCore ν, E ⟨0, zeroMem_llrSet hx₀⟩ < 1) ∧
      (∃ (κ Q : Fin 2 → ℝ) (emp : ↥X → ℝ),
        κ = ![1 / 3, -1 / 6] ∧
        (∀ i, ∀ E ∈ capacityCore ν,
          -E ⟨0, zeroMem_llrSet hx₀⟩ / (1 - E ⟨0, zeroMem_llrSet hx₀⟩) ≤ κ i) ∧
        (∀ i, κ i ≤ 1) ∧
        IsProbDist emp ∧
        UpdatingRationalizes X 0 (capacityCore ν) κ emp Q ∧
        avgUpdatingBias Q κ = 1 / 6) ∧
      (∃ (κ : Fin 2 → ℝ) (empBad : ↥X → ℝ),
        κ = ![1 / 3, -1 / 6] ∧
        IsProbDist empBad ∧
        ¬ ∃ Q : Fin 2 → ℝ, UpdatingRationalizes X 0 (capacityCore ν) κ empBad Q) := by
  classical
  intro X hx₀ E₀
  have hX_eq : llrSet X 0 = {-1, 0, 1} := by
    ext ℓ
    rw [mem_llrSet_iff, add_zero]
  have hE₀ : IsProbDist E₀ := by
    refine isProbDist_iff.mpr ⟨fun _ ↦ by norm_num [E₀], ?_⟩
    have hsum : (∑ ℓ : ↥(llrSet X 0), E₀ ℓ) = ∑ _ℓ ∈ llrSet X 0, (1 / 3 : ℝ) :=
      Finset.sum_coe_sort (llrSet X 0) (fun _ ↦ (1 / 3 : ℝ))
    rw [hsum, hX_eq, Finset.sum_insert (by norm_num), Finset.sum_insert (by norm_num),
      Finset.sum_singleton]
    norm_num
  let ν : FiniteCapacity ↥(llrSet X 0) :=
    contaminationCapacity hE₀ (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1)
  have hν : IsConvexCapacity ν :=
    isConvexCapacity_contaminationCapacity hE₀ (by norm_num) (by norm_num)
  have hcore_eq : capacityCore ν = contaminationSet E₀ (1 / 4) :=
    capacityCore_contaminationCapacity hE₀ (by norm_num) (by norm_num)
  have hElt : ∀ E ∈ capacityCore ν, E ⟨0, zeroMem_llrSet hx₀⟩ < 1 := by
    intro E hE
    rw [hcore_eq, mem_contaminationSet_iff] at hE
    obtain ⟨q, hq, rfl⟩ := hE
    have hq_le : q ⟨0, zeroMem_llrSet hx₀⟩ ≤ 1 := hq.le_one ⟨0, zeroMem_llrSet hx₀⟩
    dsimp only [E₀]
    linarith
  have hEge : ∀ E ∈ capacityCore ν, (1 / 4 : ℝ) ≤ E ⟨0, zeroMem_llrSet hx₀⟩ := by
    intro E hE
    rw [hcore_eq, mem_contaminationSet_iff] at hE
    obtain ⟨q, hq, rfl⟩ := hE
    have hq_nonneg : 0 ≤ q ⟨0, zeroMem_llrSet hx₀⟩ := hq.nonneg ⟨0, zeroMem_llrSet hx₀⟩
    dsimp only [E₀]
    linarith
  let κ : Fin 2 → ℝ := ![1 / 3, -1 / 6]
  have hκ_div : ∀ i, ∀ E ∈ capacityCore ν,
      -E ⟨0, zeroMem_llrSet hx₀⟩ / (1 - E ⟨0, zeroMem_llrSet hx₀⟩) ≤ κ i := by
    intro i E hE
    have hpos : 0 < 1 - E ⟨0, zeroMem_llrSet hx₀⟩ := sub_pos.mpr (hElt E hE)
    have hge := hEge E hE
    rw [div_le_iff₀ hpos]
    fin_cases i
    · simp only [κ, Fin.reduceFinMk, Matrix.cons_val_zero]
      linarith
    · simp only [κ, Fin.isValue, Fin.reduceFinMk, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linarith
  have hκ_le : ∀ i, κ i ≤ 1 := fun i ↦ by fin_cases i <;> norm_num [κ]
  have hκ0 : ∀ i, 0 ≤ (1 - κ i) * ν {⟨0, zeroMem_llrSet hx₀⟩} + κ i :=
    fun i ↦ (forall_div_le_kappa_iff hx₀ hν hElt (hκ_le i)).mp (hκ_div i)
  let Q : Fin 2 → ℝ := ![2 / 3, 1 / 3]
  have hQ : IsProbDist Q := isProbDist_iff.mpr ⟨fun i ↦ by fin_cases i <;> norm_num [Q], by
    rw [Fin.sum_univ_two]
    norm_num [Q]⟩
  have havg : avgUpdatingBias Q κ = 1 / 6 := by
    rw [avgUpdatingBias_def, Fin.sum_univ_two]
    norm_num [Q, κ]
  let emp : ↥X → ℝ := kappaUpdate X 0 (avgUpdatingBias Q κ) E₀
  have hE₀_core : E₀ ∈ capacityCore ν := by
    rw [hcore_eq, mem_contaminationSet_iff]
    exact ⟨E₀, hE₀, funext fun _ ↦ by ring⟩
  have havg_le : avgUpdatingBias Q κ ≤ 1 := avgUpdatingBias_le_one hQ hκ_le
  have havg0 : 0 ≤ (1 - avgUpdatingBias Q κ) * E₀ ⟨0, zeroMem_llrSet hx₀⟩ + avgUpdatingBias Q κ :=
    by rw [havg]; norm_num [E₀]
  have hemp : IsProbDist emp := isProbDist_kappaUpdate hx₀ hE₀ havg0 havg_le
  have hRat : UpdatingRationalizes X 0 (capacityCore ν) κ emp Q := by
    rw [updatingRationalizes_iff_mem_updatingCredalSet X 0 hx₀ ν hν κ hκ0 hκ_le hemp Q]
    exact ⟨hQ, E₀, hE₀_core, rfl⟩
  let empBad : ↥X → ℝ := fun x ↦ if x.1 = -1 then 1 / 8 else if x.1 = 0 then 1 / 8 else 3 / 4
  have hempBad : IsProbDist empBad := by
    refine isProbDist_iff.mpr ⟨fun x ↦ by dsimp only [empBad]; split_ifs <;> norm_num, ?_⟩
    have hsum :
        (∑ x : ↥X, empBad x) =
          ∑ x ∈ X, (if x = -1 then (1 / 8 : ℝ) else if x = 0 then 1 / 8 else 3 / 4) :=
      Finset.sum_coe_sort X
        (fun x : ℝ ↦ if x = -1 then (1 / 8 : ℝ) else if x = 0 then 1 / 8 else 3 / 4)
    rw [hsum]
    dsimp only [X]
    rw [Finset.sum_insert (by norm_num), Finset.sum_insert (by norm_num), Finset.sum_singleton,
      ite_eq_left rfl, ite_eq_right (by norm_num : (0 : ℝ) ≠ -1), ite_eq_left rfl,
      ite_eq_right (by norm_num : (1 : ℝ) ≠ -1), ite_eq_right (by norm_num : (1 : ℝ) ≠ 0)]
    norm_num
  have hnotRat : ¬ ∃ Q' : Fin 2 → ℝ, UpdatingRationalizes X 0 (capacityCore ν) κ empBad Q' := by
    have hm1 : (-1 : ℝ) ∈ X := by simp [X]
    let K₁ : Finset ↥X := {⟨-1, hm1⟩}
    let K₂ : Finset ↥X := {⟨0, hx₀⟩}
    have hx₁ : (⟨0, hx₀⟩ : ↥X) ∉ K₁ := by
      rw [Finset.mem_singleton, Subtype.ext_iff]
      norm_num
    have hx₂ : (⟨0, hx₀⟩ : ↥X) ∈ K₂ := Finset.mem_singleton_self _
    have hlt₁ : ∑ x ∈ K₁, empBad x < ν (shiftFinset K₁ 0) := by
      have hsum_emp : ∑ x ∈ K₁, empBad x = 1 / 8 := by
        dsimp only [K₁, empBad]
        rw [Finset.sum_singleton, ite_eq_left rfl]
      have hsub : shiftFinset K₁ 0 = {llrEquiv X 0 ⟨-1, hm1⟩} := by
        simp [K₁, shiftFinset]
      have hne_univ : ({llrEquiv X 0 ⟨-1, hm1⟩} : Finset ↥(llrSet X 0)) ≠ Finset.univ := by
        intro heq
        have hmem0 : (⟨0, zeroMem_llrSet hx₀⟩ : ↥(llrSet X 0)) ∈
            ({llrEquiv X 0 ⟨-1, hm1⟩} : Finset ↥(llrSet X 0)) :=
          heq ▸ Finset.mem_univ _
        rw [Finset.mem_singleton, Subtype.ext_iff, llrEquiv_apply] at hmem0
        norm_num at hmem0
      have hν_val : ν (shiftFinset K₁ 0) = 1 / 4 := by
        dsimp only [ν]
        rw [contaminationCapacity_apply, hsub, ite_eq_right hne_univ, Finset.sum_singleton]
        norm_num [E₀]
      rw [hsum_emp, hν_val]
      norm_num
    have hlt₂ : ∑ x ∈ K₂, empBad x < ν (shiftFinset K₂ 0) := by
      have hsum_emp : ∑ x ∈ K₂, empBad x = 1 / 8 := by
        dsimp only [K₂, empBad]
        rw [Finset.sum_singleton, ite_eq_right (by norm_num : (0 : ℝ) ≠ -1), ite_eq_left rfl]
      have hsub : shiftFinset K₂ 0 = {llrEquiv X 0 ⟨0, hx₀⟩} := by
        simp [K₂, shiftFinset]
      have hne_univ : ({llrEquiv X 0 ⟨0, hx₀⟩} : Finset ↥(llrSet X 0)) ≠ Finset.univ := by
        intro heq
        have hm1_llr : (-1 : ℝ) ∈ llrSet X 0 := by
          rw [mem_llrSet_iff, add_zero]
          exact hm1
        have hmem1 : (⟨-1, hm1_llr⟩ : ↥(llrSet X 0)) ∈
            ({llrEquiv X 0 ⟨0, hx₀⟩} : Finset ↥(llrSet X 0)) :=
          heq ▸ Finset.mem_univ _
        rw [Finset.mem_singleton, Subtype.ext_iff, llrEquiv_apply] at hmem1
        norm_num at hmem1
      have hν_val : ν (shiftFinset K₂ 0) = 1 / 4 := by
        dsimp only [ν]
        rw [contaminationCapacity_apply, hsub, ite_eq_right hne_univ, Finset.sum_singleton]
        norm_num [E₀]
      rw [hsum_emp, hν_val]
      norm_num
    exact not_updatingRationalizes_of_lt_notMem_and_lt_mem
      X 0 hx₀ ν hν κ hκ0 hκ_le hempBad hx₁ hx₂ hlt₁ hlt₂
  exact ⟨hE₀, ν, hν, rfl, hElt, ⟨κ, Q, emp, rfl, hκ_div, hκ_le, hemp, hRat, havg⟩,
    ⟨κ, empBad, rfl, hempBad, hnotRat⟩⟩

end Witness

end Papers.arxiv_2405_09500
