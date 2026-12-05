module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Frieden, Florian Schreier-Aigner,
   "$qt$RSK${}^*$: A probabilistic dual RSK correspondence for Macdonald polynomials",
   arXiv:2403.16243, https://arxiv.org/abs/2403.16243. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Order.Basic
public import Papers.arxiv_2403_16243.ProbDefs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Jack Limit, Non-Generic Cancellation (Remark A.2), and Lemma A.1

This module formalizes the Jack limit (`q = t^α`, `t → 1`, `α > 0`) of the forward local
transition probabilities `fwdProb`, the point-set cancellation principle handling non-generic
corner configurations (Remark A.2), the two-column partial growth diagram probabilities `qtCaseI`
/ `qtCaseII` and `jackCaseI` / `jackCaseII`, and Lemma A.1 (`lem:Jack Case 1`) of Frieden and
Schreier-Aigner (`arXiv:2403.16243`).

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2403_16243

open scoped BigOperators Topology
open YoungDiagram

/-- Local decidable equality on `YoungDiagram` for `JackCases`. -/
local instance instDecidableEqYDJack : DecidableEq YoungDiagram := decidableEqYD

private theorem ptLt_mk {p q : ℤ × ℤ} (h1 : p.1 ≤ q.1) (h2 : p.2 ≤ q.2)
    (h3 : p.1 < q.1 ∨ p.2 < q.2) : ptLt p q :=
  (ptLt_def p q).mpr ⟨h1, h2, fun heq => by subst heq; omega⟩

private theorem tendsto_finset_prod_real {ι β : Type*} {l : Filter β} (s : Finset ι)
    {f : ι → β → ℝ} {c : ι → ℝ} (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (𝓝 (c i))) :
    Filter.Tendsto (fun x => ∏ i ∈ s, f i x) l (𝓝 (∏ i ∈ s, c i)) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.prod_empty]; exact tendsto_const_nhds
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem tendsto_finset_sum_real {ι β : Type*} {l : Filter β} (s : Finset ι)
    {f : ι → β → ℝ} {c : ι → ℝ} (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (𝓝 (c i))) :
    Filter.Tendsto (fun x => ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, c i)) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-! ### 1. Jack Coordinates, Analytic Limit (`q = t^α`, `t → 1`), and `jackFwdProb` -/

/-- Jack coordinate `α * p.1 + p.2` corresponding to the exponent of `t` in `(t^α)^{p.1} t^{p.2}`.
-/
def jackCoord (α : ℝ) (p : ℤ × ℤ) : ℝ :=
  α * (p.1 : ℝ) + (p.2 : ℝ)

theorem jackCoord_def (α : ℝ) (p : ℤ × ℤ) :
    jackCoord α p = α * (p.1 : ℝ) + (p.2 : ℝ) := by rfl

@[simp]
theorem jackCoord_ptLR (α : ℝ) (c : ℕ × ℕ) :
    jackCoord α (ptLR c) = -(α * (c.2 : ℝ)) + (c.1 : ℝ) := by
  simp [jackCoord_def, ptLR_def]

@[simp]
theorem jackCoord_ptUL (α : ℝ) (c : ℕ × ℕ) :
    jackCoord α (ptUL c) = -(α * ((c.2 : ℝ) + 1)) + ((c.1 : ℝ) + 1) := by
  simp only [jackCoord_def, ptUL_def, Int.cast_sub, Int.cast_neg, Int.cast_natCast, Int.cast_one,
    Int.cast_add]
  ring

theorem jackCoord_lt_of_ptLt {α : ℝ} (hα : 0 < α) {p₁ p₂ : ℤ × ℤ} (h : ptLt p₁ p₂) :
    jackCoord α p₁ < jackCoord α p₂ := by
  rw [ptLt_def] at h
  have h1 : (p₁.1 : ℝ) ≤ (p₂.1 : ℝ) := Int.cast_le.mpr h.1
  have h2 : (p₁.2 : ℝ) ≤ (p₂.2 : ℝ) := Int.cast_le.mpr h.2.1
  rw [jackCoord_def, jackCoord_def]
  rcases lt_or_eq_of_le h.1 with hlt1 | heq1
  · have : (p₁.1 : ℝ) < (p₂.1 : ℝ) := Int.cast_lt.mpr hlt1; nlinarith
  · rcases lt_or_eq_of_le h.2.1 with hlt2 | heq2
    · have : (p₁.2 : ℝ) < (p₂.2 : ℝ) := Int.cast_lt.mpr hlt2; nlinarith
    · exact absurd (Prod.ext heq1 heq2) h.2.2

theorem jackCoord_sub_ne_zero_of_ptLt {α : ℝ} (hα : 0 < α) {p₁ p₂ : ℤ × ℤ} (h : ptLt p₁ p₂) :
    jackCoord α p₁ - jackCoord α p₂ ≠ 0 :=
  sub_ne_zero.mpr (ne_of_lt (jackCoord_lt_of_ptLt hα h))

theorem jackCoord_sub_ne_zero_of_ptLt_symm {α : ℝ} (hα : 0 < α) {p₁ p₂ : ℤ × ℤ}
    (h : ptLt p₁ p₂) : jackCoord α p₂ - jackCoord α p₁ ≠ 0 :=
  sub_ne_zero.mpr (ne_of_gt (jackCoord_lt_of_ptLt hα h))

theorem ptVal_rpow_eq_rpow_jackCoord (α : ℝ) {t : ℝ} (ht : 0 < t) (p : ℤ × ℤ) :
    ptVal (t ^ α) t p = t ^ jackCoord α p := by
  rw [ptVal_def, jackCoord_def, Real.rpow_add ht, Real.rpow_mul_intCast ht.le, Real.rpow_intCast]

private theorem tendsto_rpow_sub_one_div (r : ℝ) :
    Filter.Tendsto (fun t : ℝ => (t ^ r - 1) / (t - 1)) (𝓝[≠] (1 : ℝ)) (𝓝 r) := by
  have hd : HasDerivAt (fun t : ℝ => t ^ r) r (1 : ℝ) := by
    simpa [Real.one_rpow] using Real.hasDerivAt_rpow_const (x := (1 : ℝ)) (p := r)
      (Or.inl one_ne_zero)
  refine (hasDerivAt_iff_tendsto_slope.mp hd).congr fun t => ?_
  simp [slope_def_field, Real.one_rpow]

/-- Key analytic limit for the Jack specialization `q = t^α`, `t → 1`:
`((t^α)^{p₁.1} t^{p₁.2} - (t^α)^{p₂.1} t^{p₂.2}) / (t - 1) → jackCoord α p₁ - jackCoord α p₂`. -/
theorem tendsto_ptVal_sub_div_jack (α : ℝ) (p₁ p₂ : ℤ × ℤ) :
    Filter.Tendsto (fun t : ℝ => (ptVal (t ^ α) t p₁ - ptVal (t ^ α) t p₂) / (t - 1))
      (𝓝[Set.Ioi (0 : ℝ) \ {1}] (1 : ℝ)) (𝓝 (jackCoord α p₁ - jackCoord α p₂)) := by
  have hsub := (tendsto_rpow_sub_one_div (jackCoord α p₁)).sub
    (tendsto_rpow_sub_one_div (jackCoord α p₂))
  refine (hsub.mono_left (nhdsWithin_mono (1 : ℝ) (s := Set.Ioi (0 : ℝ) \ {1})
    (fun _ hx => hx.2))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [ptVal_rpow_eq_rpow_jackCoord α ht.1 p₁, ptVal_rpow_eq_rpow_jackCoord α ht.1 p₂]; ring

/-- Index-level Jack limit of the forward local transition probability `fwdProbIdx`. -/
noncomputable def jackFwdProbIdx (α : ℝ) (lam rho : YoungDiagram)
    (hcompat : IsCompatiblePair lam rho)
    (R : Finset (Fin (remCount lam rho))) (S : Finset (Fin (remCount lam rho + 1))) : ℝ :=
  (∏ s ∈ S,
      (∏ i ∈ Rᶜ, (jackCoord α (ptO lam rho hcompat s) - jackCoord α (ptI lam rho i))) /
      (∏ j ∈ Sᶜ, (jackCoord α (ptO lam rho hcompat s) - jackCoord α (ptO lam rho hcompat j)))) *
  (∏ r ∈ R,
      (∏ j ∈ Sᶜ, (jackCoord α (ptR lam rho r) - jackCoord α (ptO lam rho hcompat j))) /
      (∏ i ∈ Rᶜ, (jackCoord α (ptR lam rho r) - jackCoord α (ptI lam rho i))))

theorem jackFwdProbIdx_def (α : ℝ) (lam rho : YoungDiagram) (hcompat : IsCompatiblePair lam rho)
    (R : Finset (Fin (remCount lam rho))) (S : Finset (Fin (remCount lam rho + 1))) :
    jackFwdProbIdx α lam rho hcompat R S =
      (∏ s ∈ S,
          (∏ i ∈ Rᶜ, (jackCoord α (ptO lam rho hcompat s) - jackCoord α (ptI lam rho i))) /
          (∏ j ∈ Sᶜ,
            (jackCoord α (ptO lam rho hcompat s) - jackCoord α (ptO lam rho hcompat j)))) *
      (∏ r ∈ R,
          (∏ j ∈ Sᶜ, (jackCoord α (ptR lam rho r) - jackCoord α (ptO lam rho hcompat j))) /
          (∏ i ∈ Rᶜ, (jackCoord α (ptR lam rho r) - jackCoord α (ptI lam rho i)))) := by
  rfl

@[simp]
theorem jackFwdProbIdx_empty_empty (α : ℝ) (lam rho : YoungDiagram)
    (hcompat : IsCompatiblePair lam rho) :
    jackFwdProbIdx α lam rho hcompat ∅ ∅ = 1 := by
  simp [jackFwdProbIdx_def]

/-- For `α > 0`, every factor in `jackFwdProbIdx` is nonzero, hence `jackFwdProbIdx ≠ 0`. -/
theorem jackFwdProbIdx_ne_zero {α : ℝ} (hα : 0 < α) (lam rho : YoungDiagram)
    (hcompat : IsCompatiblePair lam rho)
    (R : Finset (Fin (remCount lam rho))) (S : Finset (Fin (remCount lam rho + 1))) :
    jackFwdProbIdx α lam rho hcompat R S ≠ 0 := by
  rw [jackFwdProbIdx_def]
  refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun s hs => ?_)
    (Finset.prod_ne_zero_iff.mpr fun r hr => ?_)
  · refine div_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => ?_)
      (Finset.prod_ne_zero_iff.mpr fun j hj => ?_)
    · rw [ptO_def, ptI_def]
      by_cases hsi : s.1 ≤ i.1
      · exact jackCoord_sub_ne_zero_of_ptLt hα (ptLt_O_I hcompat hsi)
      · exact jackCoord_sub_ne_zero_of_ptLt_symm hα (ptLt_I_O hcompat (by omega))
    · rw [ptO_def, ptO_def]
      have hne : s ≠ j := fun h => (Finset.mem_compl.mp hj) (h ▸ hs)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact jackCoord_sub_ne_zero_of_ptLt hα (ptLt_O_O hcompat hlt)
      · exact jackCoord_sub_ne_zero_of_ptLt_symm hα (ptLt_O_O hcompat hgt)
  · refine div_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ => ?_)
      (Finset.prod_ne_zero_iff.mpr fun i hi => ?_)
    · rw [ptR_def, ptO_def]
      by_cases hrj : r.1 < j.1
      · exact jackCoord_sub_ne_zero_of_ptLt hα (ptLt_R_O hcompat hrj)
      · exact jackCoord_sub_ne_zero_of_ptLt_symm hα (ptLt_O_R hcompat (by omega))
    · rw [ptR_def, ptI_def]
      have hne : r ≠ i := fun h => (Finset.mem_compl.mp hi) (h ▸ hr)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact jackCoord_sub_ne_zero_of_ptLt hα (ptLt_R_I hlt)
      · exact jackCoord_sub_ne_zero_of_ptLt_symm hα (ptLt_I_R hgt)

/-- Partition-level Jack limit of the forward transition probability, equal to `0` outside the
valid strip domain `IsValidLocalQuad`. -/
noncomputable def jackFwdProb (α : ℝ) (lam rho mu nu : YoungDiagram) : ℝ :=
  if h : IsValidLocalQuad lam rho mu nu then
    jackFwdProbIdx α lam rho h.isCompatiblePair (remIdxOf lam rho mu)
      (addIdxOf lam rho nu h.isCompatiblePair)
  else 0

theorem jackFwdProb_def (α : ℝ) (lam rho mu nu : YoungDiagram) :
    jackFwdProb α lam rho mu nu =
      if h : IsValidLocalQuad lam rho mu nu then
        jackFwdProbIdx α lam rho h.isCompatiblePair (remIdxOf lam rho mu)
          (addIdxOf lam rho nu h.isCompatiblePair)
      else 0 := by rfl

@[simp]
theorem jackFwdProb_muOfIdx_nuOfIdx (α : ℝ) {lam rho : YoungDiagram}
    (hcompat : IsCompatiblePair lam rho)
    (R : Finset (Fin (remCount lam rho))) (S : Finset (Fin (remCount lam rho + 1))) :
    jackFwdProb α lam rho (muOfIdx lam rho R) (nuOfIdx lam rho hcompat S) =
      jackFwdProbIdx α lam rho hcompat R S := by
  have hm := mem_DSet.mp (muOfIdx_mem_DSet hcompat R)
  have hn := mem_USet.mp (nuOfIdx_mem_USet hcompat S)
  rw [jackFwdProb_def]
  split_ifs with h
  · rw [remIdxOf_muOfIdx, addIdxOf_nuOfIdx]
  · exact absurd (isValidLocalQuad_iff _ _ _ _ |>.mpr ⟨hm.1, hm.2.1, hn.1, hn.2.1⟩) h

theorem jackFwdProb_eq_zero_of_not_valid (α : ℝ) {lam rho mu nu : YoungDiagram}
    (h : ¬ IsValidLocalQuad lam rho mu nu) : jackFwdProb α lam rho mu nu = 0 := by
  simp [jackFwdProb_def, h]

theorem jackFwdProb_eq_one_of_empty (α : ℝ) {lam rho : YoungDiagram}
    (hcompat : IsCompatiblePair lam rho) :
    jackFwdProb α lam rho (lam ⊓ rho) (lam ⊔ rho) = 1 := by
  have h1 : lam ⊓ rho = muOfIdx lam rho ∅ := by simp [muOfIdx_def, muOfCorners_empty]
  have h2 : lam ⊔ rho = nuOfIdx lam rho hcompat ∅ := by simp [nuOfIdx_def, nuOfCorners_empty]
  have h := jackFwdProb_muOfIdx_nuOfIdx α hcompat ∅ ∅
  rw [← h1, ← h2, jackFwdProbIdx_empty_empty] at h
  exact h

private theorem fwdProbIdx_eq_scaled {α : ℝ} (lam rho : YoungDiagram)
    (hcompat : IsCompatiblePair lam rho)
    (R : Finset (Fin (remCount lam rho))) (S : Finset (Fin (remCount lam rho + 1)))
    (hcard : S.card = R.card ∨ S.card = R.card + 1) {t : ℝ} (ht : t ≠ 1) :
    fwdProbIdx (t ^ α) t lam rho hcompat R S =
      (∏ s ∈ S,
          (∏ i ∈ Rᶜ, ((ptVal (t ^ α) t (ptO lam rho hcompat s) -
            ptVal (t ^ α) t (ptI lam rho i)) / (t - 1))) /
          (∏ j ∈ Sᶜ, ((ptVal (t ^ α) t (ptO lam rho hcompat s) -
            ptVal (t ^ α) t (ptO lam rho hcompat j)) / (t - 1)))) *
      (∏ r ∈ R,
          (∏ j ∈ Sᶜ, ((ptVal (t ^ α) t (ptR lam rho r) -
            ptVal (t ^ α) t (ptO lam rho hcompat j)) / (t - 1))) /
          (∏ i ∈ Rᶜ, ((ptVal (t ^ α) t (ptR lam rho r) -
            ptVal (t ^ α) t (ptI lam rho i)) / (t - 1)))) := by
  have hne : t - 1 ≠ 0 := sub_ne_zero.mpr ht
  have hRc : R.card + Rᶜ.card = remCount lam rho := by
    rw [Finset.card_add_card_compl, Fintype.card_fin]
  have hSc : S.card + Sᶜ.card = remCount lam rho + 1 := by
    rw [Finset.card_add_card_compl, Fintype.card_fin]
  have hexp : Sᶜ.card * S.card + Rᶜ.card * R.card = Rᶜ.card * S.card + Sᶜ.card * R.card := by
    rcases hcard with h | h
    · rw [h]; ring
    · have : Sᶜ.card = Rᶜ.card := by omega
      rw [this]
  have hp : ∀ n : ℕ, (t - 1) ^ n ≠ 0 := fun n => pow_ne_zero n hne
  have hdiv : ∀ a b c d : ℝ, c ≠ 0 → d ≠ 0 → (a / c) / (b / d) = (a / b) * (d / c) := by
    intro a b c d hc hd; field_simp
  rw [fwdProbIdx_def]
  simp only [Finset.prod_div_distrib, Finset.prod_const, hdiv _ _ _ _ (hp _) (hp _),
    Finset.prod_mul_distrib, ← pow_mul]
  have hcancel : ((t - 1) ^ (Sᶜ.card * S.card) / (t - 1) ^ (Rᶜ.card * S.card)) *
      ((t - 1) ^ (Rᶜ.card * R.card) / (t - 1) ^ (Sᶜ.card * R.card)) = 1 := by
    rw [div_mul_div_comm, ← pow_add, ← pow_add, hexp, div_self (hp _)]
  calc _ = _ * 1 := (mul_one _).symm
    _ = _ * (((t - 1) ^ (Sᶜ.card * S.card) / (t - 1) ^ (Rᶜ.card * S.card)) *
          ((t - 1) ^ (Rᶜ.card * R.card) / (t - 1) ^ (Sᶜ.card * R.card))) := by rw [hcancel]
    _ = _ := by ring

/-- Index-level Jack limit theorem: for `α > 0` and `|S| = |R|` or `|S| = |R| + 1`,
`fwdProbIdx (t^α) t` converges to `jackFwdProbIdx α` as `t → 1` within `(0, ∞) \ {1}`. -/
theorem tendsto_fwdProbIdx_jack {α : ℝ} (hα : 0 < α) (lam rho : YoungDiagram)
    (hcompat : IsCompatiblePair lam rho)
    (R : Finset (Fin (remCount lam rho))) (S : Finset (Fin (remCount lam rho + 1)))
    (hcard : S.card = R.card ∨ S.card = R.card + 1) :
    Filter.Tendsto (fun t : ℝ => fwdProbIdx (t ^ α) t lam rho hcompat R S)
      (𝓝[Set.Ioi (0 : ℝ) \ {1}] (1 : ℝ)) (𝓝 (jackFwdProbIdx α lam rho hcompat R S)) := by
  have hlim : Filter.Tendsto (fun t : ℝ =>
      (∏ s ∈ S,
          (∏ i ∈ Rᶜ, ((ptVal (t ^ α) t (ptO lam rho hcompat s) -
            ptVal (t ^ α) t (ptI lam rho i)) / (t - 1))) /
          (∏ j ∈ Sᶜ, ((ptVal (t ^ α) t (ptO lam rho hcompat s) -
            ptVal (t ^ α) t (ptO lam rho hcompat j)) / (t - 1)))) *
      (∏ r ∈ R,
          (∏ j ∈ Sᶜ, ((ptVal (t ^ α) t (ptR lam rho r) -
            ptVal (t ^ α) t (ptO lam rho hcompat j)) / (t - 1))) /
          (∏ i ∈ Rᶜ, ((ptVal (t ^ α) t (ptR lam rho r) -
            ptVal (t ^ α) t (ptI lam rho i)) / (t - 1)))))
      (𝓝[Set.Ioi (0 : ℝ) \ {1}] (1 : ℝ)) (𝓝 (jackFwdProbIdx α lam rho hcompat R S)) := by
    rw [jackFwdProbIdx_def]
    refine Filter.Tendsto.mul (tendsto_finset_prod_real S fun s hs => ?_)
      (tendsto_finset_prod_real R fun r hr => ?_)
    · refine Filter.Tendsto.div
        (tendsto_finset_prod_real Rᶜ fun i _ => tendsto_ptVal_sub_div_jack α _ _)
        (tendsto_finset_prod_real Sᶜ fun j _ => tendsto_ptVal_sub_div_jack α _ _) ?_
      refine Finset.prod_ne_zero_iff.mpr fun j hj => ?_
      rw [ptO_def, ptO_def]
      have hne : s ≠ j := fun h => (Finset.mem_compl.mp hj) (h ▸ hs)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact jackCoord_sub_ne_zero_of_ptLt hα (ptLt_O_O hcompat hlt)
      · exact jackCoord_sub_ne_zero_of_ptLt_symm hα (ptLt_O_O hcompat hgt)
    · refine Filter.Tendsto.div
        (tendsto_finset_prod_real Sᶜ fun j _ => tendsto_ptVal_sub_div_jack α _ _)
        (tendsto_finset_prod_real Rᶜ fun i _ => tendsto_ptVal_sub_div_jack α _ _) ?_
      refine Finset.prod_ne_zero_iff.mpr fun i hi => ?_
      rw [ptR_def, ptI_def]
      have hne : r ≠ i := fun h => (Finset.mem_compl.mp hi) (h ▸ hr)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact jackCoord_sub_ne_zero_of_ptLt hα (ptLt_R_I hlt)
      · exact jackCoord_sub_ne_zero_of_ptLt_symm hα (ptLt_I_R hgt)
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (fwdProbIdx_eq_scaled lam rho hcompat R S hcard ht.2).symm

theorem tendsto_fwdProbIdx_jack_Ioo {α : ℝ} (hα : 0 < α) (lam rho : YoungDiagram)
    (hcompat : IsCompatiblePair lam rho)
    (R : Finset (Fin (remCount lam rho))) (S : Finset (Fin (remCount lam rho + 1)))
    (hcard : S.card = R.card ∨ S.card = R.card + 1) :
    Filter.Tendsto (fun t : ℝ => fwdProbIdx (t ^ α) t lam rho hcompat R S)
      (𝓝[Set.Ioo (0 : ℝ) 1] (1 : ℝ)) (𝓝 (jackFwdProbIdx α lam rho hcompat R S)) :=
  (tendsto_fwdProbIdx_jack hα lam rho hcompat R S hcard).mono_left
    (nhdsWithin_mono (1 : ℝ) fun _ hx => ⟨hx.1, ne_of_lt hx.2⟩)

theorem tendsto_fwdProbIdx_jack_Ioi {α : ℝ} (hα : 0 < α) (lam rho : YoungDiagram)
    (hcompat : IsCompatiblePair lam rho)
    (R : Finset (Fin (remCount lam rho))) (S : Finset (Fin (remCount lam rho + 1)))
    (hcard : S.card = R.card ∨ S.card = R.card + 1) :
    Filter.Tendsto (fun t : ℝ => fwdProbIdx (t ^ α) t lam rho hcompat R S)
      (𝓝[Set.Ioi (1 : ℝ)] (1 : ℝ)) (𝓝 (jackFwdProbIdx α lam rho hcompat R S)) :=
  (tendsto_fwdProbIdx_jack hα lam rho hcompat R S hcard).mono_left
    (nhdsWithin_mono (1 : ℝ) fun _ hx => ⟨lt_trans zero_lt_one hx, ne_of_gt hx⟩)

/-- Partition-level Jack limit theorem whenever validity implies `|S| = |R|` or `|S| = |R| + 1`. -/
theorem tendsto_fwdProb_jack_of_card {α : ℝ} (hα : 0 < α) {lam rho mu nu : YoungDiagram}
    (hcard : IsValidLocalQuad lam rho mu nu →
      (nu.cells \ (lam ⊔ rho).cells).card = ((lam ⊓ rho).cells \ mu.cells).card ∨
      (nu.cells \ (lam ⊔ rho).cells).card = ((lam ⊓ rho).cells \ mu.cells).card + 1) :
    Filter.Tendsto (fun t : ℝ => fwdProb (t ^ α) t lam rho mu nu)
      (𝓝[Set.Ioi (0 : ℝ) \ {1}] (1 : ℝ)) (𝓝 (jackFwdProb α lam rho mu nu)) := by
  by_cases hv : IsValidLocalQuad lam rho mu nu
  · simp only [fwdProb_def, jackFwdProb_def, hv, ↓reduceDIte]
    have hv' := (isValidLocalQuad_iff lam rho mu nu).mp hv
    have hR := card_remIdxOf hv'.1 hv'.2.1
    have hS := card_addIdxOf hv'.2.2.1 hv'.2.2.2
    refine tendsto_fwdProbIdx_jack hα lam rho hv.isCompatiblePair _ _ ?_
    rw [hR, hS]; exact hcard hv
  · simp only [fwdProb_def, jackFwdProb_def, hv, ↓reduceDIte]
    exact tendsto_const_nhds

/-- Partition-level Jack limit theorem for `μ ∈ 𝒟^k(λ, ρ) ∪ 𝒟^{k-1}(λ, ρ)` and `ν ∈ 𝒰^k(λ, ρ)`. -/
theorem tendsto_fwdProb_jack {α : ℝ} (hα : 0 < α) {lam rho mu nu : YoungDiagram} {k : ℕ}
    (hmu : mu ∈ DSetUnion lam rho k) (hnu : nu ∈ USet lam rho k) :
    Filter.Tendsto (fun t : ℝ => fwdProb (t ^ α) t lam rho mu nu)
      (𝓝[Set.Ioi (0 : ℝ) \ {1}] (1 : ℝ)) (𝓝 (jackFwdProb α lam rho mu nu)) := by
  refine tendsto_fwdProb_jack_of_card hα fun _ => ?_
  have hnu' := (mem_USet.mp hnu).2.2
  rcases mem_DSetUnion.mp hmu with hm1 | ⟨hk0, hm2⟩
  · left; rw [hnu', (mem_DSet.mp hm1).2.2]
  · right; rw [hnu', (mem_DSet.mp hm2).2.2]; omega

theorem tendsto_fwdProb_jack_Ioo {α : ℝ} (hα : 0 < α) {lam rho mu nu : YoungDiagram} {k : ℕ}
    (hmu : mu ∈ DSetUnion lam rho k) (hnu : nu ∈ USet lam rho k) :
    Filter.Tendsto (fun t : ℝ => fwdProb (t ^ α) t lam rho mu nu)
      (𝓝[Set.Ioo (0 : ℝ) 1] (1 : ℝ)) (𝓝 (jackFwdProb α lam rho mu nu)) :=
  (tendsto_fwdProb_jack hα hmu hnu).mono_left
    (nhdsWithin_mono (1 : ℝ) fun _ hx => ⟨hx.1, ne_of_lt hx.2⟩)

theorem tendsto_fwdProb_jack_Ioi {α : ℝ} (hα : 0 < α) {lam rho mu nu : YoungDiagram} {k : ℕ}
    (hmu : mu ∈ DSetUnion lam rho k) (hnu : nu ∈ USet lam rho k) :
    Filter.Tendsto (fun t : ℝ => fwdProb (t ^ α) t lam rho mu nu)
      (𝓝[Set.Ioi (1 : ℝ)] (1 : ℝ)) (𝓝 (jackFwdProb α lam rho mu nu)) :=
  (tendsto_fwdProb_jack hα hmu hnu).mono_left
    (nhdsWithin_mono (1 : ℝ) fun _ hx => ⟨lt_trans zero_lt_one hx, ne_of_gt hx⟩)

/-! ### 2. Remark A.2 (`rem:nongeneric case`): Point-Set Formula and Row-Set Normalization -/

/-- Generalized point-set probability `p(R, I, S, O)` evaluated with respect to an arbitrary
coordinate map `v : ℤ × ℤ → K` (Appendix A, Remark A.2). -/
def genProb {K : Type*} [Field K] (v : ℤ × ℤ → K)
    (R_pts I_pts S_pts O_pts : Finset (ℤ × ℤ)) : K :=
  (∏ s ∈ S_pts, (∏ i ∈ I_pts, (v s - v i)) / (∏ j ∈ O_pts, (v s - v j))) *
  (∏ r ∈ R_pts, (∏ j ∈ O_pts, (v r - v j)) / (∏ i ∈ I_pts, (v r - v i)))

theorem genProb_def {K : Type*} [Field K] (v : ℤ × ℤ → K)
    (R_pts I_pts S_pts O_pts : Finset (ℤ × ℤ)) :
    genProb v R_pts I_pts S_pts O_pts =
      (∏ s ∈ S_pts, (∏ i ∈ I_pts, (v s - v i)) / (∏ j ∈ O_pts, (v s - v j))) *
      (∏ r ∈ R_pts, (∏ j ∈ O_pts, (v r - v j)) / (∏ i ∈ I_pts, (v r - v i))) := by
  rfl

/-- Remark A.2 cancellation: adjoining the same point set `C` to both `I_pts` and `O_pts` leaves
`genProb` invariant whenever every difference with `S_pts` and `R_pts` is nonzero. -/
theorem genProb_union_common {K : Type*} [Field K] (v : ℤ × ℤ → K)
    {R_pts I_pts S_pts O_pts C : Finset (ℤ × ℤ)}
    (hIC : Disjoint I_pts C) (hOC : Disjoint O_pts C)
    (hSC : ∀ s ∈ S_pts, ∀ p ∈ C, v s - v p ≠ 0)
    (hRC : ∀ r ∈ R_pts, ∀ p ∈ C, v r - v p ≠ 0) :
    genProb v R_pts (I_pts ∪ C) S_pts (O_pts ∪ C) = genProb v R_pts I_pts S_pts O_pts := by
  rw [genProb_def, genProb_def]
  congr 1
  · refine Finset.prod_congr rfl fun s hs => ?_
    rw [Finset.prod_union hIC, Finset.prod_union hOC,
      mul_div_mul_right _ _ (Finset.prod_ne_zero_iff.mpr fun p hp => hSC s hs p hp)]
  · refine Finset.prod_congr rfl fun r hr => ?_
    rw [Finset.prod_union hOC, Finset.prod_union hIC,
      mul_div_mul_right _ _ (Finset.prod_ne_zero_iff.mpr fun p hp => hRC r hr p hp)]

private theorem prod_sdiff_div_ratio {K : Type*} [Field K] {α : Type*} [DecidableEq α]
    {I O A B : Finset α} (hA : A ⊆ I) (hB : B ⊆ O) {f : α → K}
    (hfI : ∀ i ∈ I, f i ≠ 0) (hfO : ∀ j ∈ O, f j ≠ 0) :
    ((∏ i ∈ I \ A, f i) / (∏ j ∈ O \ B, f j)) / ((∏ i ∈ I, f i) / (∏ j ∈ O, f j)) =
      (∏ b ∈ B, f b) / (∏ a ∈ A, f a) := by
  have h1 := (Finset.prod_sdiff hA (f := f)).symm
  have h2 := (Finset.prod_sdiff hB (f := f)).symm
  have hpA : ∏ a ∈ A, f a ≠ 0 := Finset.prod_ne_zero_iff.mpr fun a ha => hfI a (hA ha)
  have hpB : ∏ b ∈ B, f b ≠ 0 := Finset.prod_ne_zero_iff.mpr fun b hb => hfO b (hB hb)
  have hpIA : ∏ i ∈ I \ A, f i ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i hi => hfI i (Finset.sdiff_subset hi)
  have hpOB : ∏ j ∈ O \ B, f j ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j hj => hfO j (Finset.sdiff_subset hj)
  rw [h1, h2]; field_simp

/-- Remark A.2, eq. (`eq:comparing to generic case`): ratio of `genProb` after removing subsets
`A ⊆ I_pts` and `B ⊆ O_pts`. -/
theorem genProb_sdiff_div {K : Type*} [Field K] (v : ℤ × ℤ → K)
    {R_pts I_pts S_pts O_pts A B : Finset (ℤ × ℤ)}
    (hA : A ⊆ I_pts) (hB : B ⊆ O_pts)
    (hSI : ∀ s ∈ S_pts, ∀ i ∈ I_pts, v s - v i ≠ 0)
    (hSO : ∀ s ∈ S_pts, ∀ j ∈ O_pts, v s - v j ≠ 0)
    (hRO : ∀ r ∈ R_pts, ∀ j ∈ O_pts, v r - v j ≠ 0)
    (hRI : ∀ r ∈ R_pts, ∀ i ∈ I_pts, v r - v i ≠ 0) :
    genProb v R_pts (I_pts \ A) S_pts (O_pts \ B) / genProb v R_pts I_pts S_pts O_pts =
      (∏ s ∈ S_pts, (∏ b ∈ B, (v s - v b)) / (∏ a ∈ A, (v s - v a))) *
      (∏ r ∈ R_pts, (∏ a ∈ A, (v r - v a)) / (∏ b ∈ B, (v r - v b))) := by
  rw [genProb_def, genProb_def, mul_div_mul_comm, ← Finset.prod_div_distrib,
    ← Finset.prod_div_distrib]
  congr 1
  · exact Finset.prod_congr rfl fun s hs => prod_sdiff_div_ratio hA hB (hSI s hs) (hSO s hs)
  · exact Finset.prod_congr rfl fun r hr => prod_sdiff_div_ratio hB hA (hRO r hr) (hRI r hr)

theorem ptLR_injective : Function.Injective ptLR := fun _ _ h => by
  simp only [ptLR_def, Prod.mk.injEq, neg_inj, Nat.cast_inj] at h; exact Prod.ext h.2 h.1

private theorem ptUL_injective : Function.Injective ptUL := fun _ _ h => by
  simp only [ptUL_def, Prod.mk.injEq] at h; exact Prod.ext (by omega) (by omega)

private theorem idxProb_eq_genProb {K : Type*} [Field K] (v : ℤ × ℤ → K)
    (lam rho : YoungDiagram) (hcompat : IsCompatiblePair lam rho)
    (R : Finset (Fin (remCount lam rho))) (S : Finset (Fin (remCount lam rho + 1))) :
    (∏ s ∈ S,
        (∏ i ∈ Rᶜ, (v (ptO lam rho hcompat s) - v (ptI lam rho i))) /
        (∏ j ∈ Sᶜ, (v (ptO lam rho hcompat s) - v (ptO lam rho hcompat j)))) *
    (∏ r ∈ R,
        (∏ j ∈ Sᶜ, (v (ptR lam rho r) - v (ptO lam rho hcompat j))) /
        (∏ i ∈ Rᶜ, (v (ptR lam rho r) - v (ptI lam rho i)))) =
      genProb v ((R.image (remCorner lam rho)).image ptLR)
        (((removableCorners lam rho) \ R.image (remCorner lam rho)).image ptUL)
        ((S.image (addCorner lam rho hcompat)).image ptLR)
        (((addableCorners lam rho) \ S.image (addCorner lam rho hcompat)).image ptLR) := by
  have hRc : Rᶜ.image (remCorner lam rho) =
      removableCorners lam rho \ R.image (remCorner lam rho) := by
    ext c; simp only [Finset.mem_image, Finset.mem_compl, Finset.mem_sdiff,
      ← image_remCorner lam rho, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, hi, h⟩ => ⟨⟨i, h⟩, fun ⟨k, hk, heq⟩ =>
        hi (remCorner_injective lam rho (heq.trans h.symm) ▸ hk)⟩,
      fun ⟨⟨i, h⟩, hn⟩ => ⟨i, fun hi => hn ⟨i, hi, h⟩, h⟩⟩
  have hSc : Sᶜ.image (addCorner lam rho hcompat) =
      addableCorners lam rho \ S.image (addCorner lam rho hcompat) := by
    ext c; simp only [Finset.mem_image, Finset.mem_compl, Finset.mem_sdiff,
      ← image_addCorner lam rho hcompat, Finset.mem_univ, true_and]
    exact ⟨fun ⟨j, hj, h⟩ => ⟨⟨j, h⟩, fun ⟨k, hk, heq⟩ =>
        hj (addCorner_injective lam rho hcompat (heq.trans h.symm) ▸ hk)⟩,
      fun ⟨⟨j, h⟩, hn⟩ => ⟨j, fun hj => hn ⟨j, hj, h⟩, h⟩⟩
  rw [← hRc, ← hSc, genProb_def]
  have hinjR := ptLR_injective.comp (remCorner_injective lam rho)
  have hinjI := ptUL_injective.comp (remCorner_injective lam rho)
  have hinjO := ptLR_injective.comp (addCorner_injective lam rho hcompat)
  simp only [Finset.image_image]
  rw [Finset.prod_image (fun _ _ _ _ h => hinjO h), Finset.prod_image (fun _ _ _ _ h => hinjR h)]
  congr 1
  · refine Finset.prod_congr rfl fun s _ => ?_
    rw [Finset.prod_image (fun _ _ _ _ h => hinjI h), Finset.prod_image (fun _ _ _ _ h => hinjO h)]
    simp only [Function.comp_apply, ptO_def, ptI_def]
  · refine Finset.prod_congr rfl fun r _ => ?_
    rw [Finset.prod_image (fun _ _ _ _ h => hinjO h), Finset.prod_image (fun _ _ _ _ h => hinjI h)]
    simp only [Function.comp_apply, ptR_def, ptO_def, ptI_def]

theorem fwdProbIdx_eq_genProb {K : Type*} [Field K] (q t : K)
    (lam rho : YoungDiagram) (hcompat : IsCompatiblePair lam rho)
    (R : Finset (Fin (remCount lam rho))) (S : Finset (Fin (remCount lam rho + 1))) :
    fwdProbIdx q t lam rho hcompat R S =
      genProb (ptVal q t) ((R.image (remCorner lam rho)).image ptLR)
        (((removableCorners lam rho) \ R.image (remCorner lam rho)).image ptUL)
        ((S.image (addCorner lam rho hcompat)).image ptLR)
        (((addableCorners lam rho) \ S.image (addCorner lam rho hcompat)).image ptLR) := by
  rw [fwdProbIdx_def]; exact idxProb_eq_genProb (ptVal q t) lam rho hcompat R S

theorem jackFwdProbIdx_eq_genProb (α : ℝ)
    (lam rho : YoungDiagram) (hcompat : IsCompatiblePair lam rho)
    (R : Finset (Fin (remCount lam rho))) (S : Finset (Fin (remCount lam rho + 1))) :
    jackFwdProbIdx α lam rho hcompat R S =
      genProb (jackCoord α) ((R.image (remCorner lam rho)).image ptLR)
        (((removableCorners lam rho) \ R.image (remCorner lam rho)).image ptUL)
        ((S.image (addCorner lam rho hcompat)).image ptLR)
        (((addableCorners lam rho) \ S.image (addCorner lam rho hcompat)).image ptLR) := by
  rw [jackFwdProbIdx_def]; exact idxProb_eq_genProb (jackCoord α) lam rho hcompat R S

/-- Full row-indexed inner-corner point set for a compatible pair `(lam, rho)` up to row `M - 1`,
including degenerate pairs where `rho.rowLen k = lam.rowLen (k + 1)`. -/
def fullI (lam rho : YoungDiagram) (M : ℕ) : Finset (ℤ × ℤ) :=
  ((Finset.range M).filter fun k => rho.rowLen k ≤ lam.rowLen k).image fun k =>
    (-(rho.rowLen k : ℤ), (k : ℤ) + 1)

/-- Full row-indexed outer-corner point set for a compatible pair `(lam, rho)` up to row `M`,
including degenerate pairs where `rho.rowLen (r - 1) = lam.rowLen r`. -/
def fullO (lam rho : YoungDiagram) (M : ℕ) : Finset (ℤ × ℤ) :=
  ((Finset.range (M + 1)).filter fun r => rho.rowLen r ≤ lam.rowLen r).image fun r =>
    (-(lam.rowLen r : ℤ), (r : ℤ))

/-- Degenerate boundary points `(-lam.rowLen (k + 1), k + 1)` with `rho.rowLen k = lam.rowLen (k+1)`
that cancel between `fullI` and `fullO` (Remark A.2). -/
def commonDegPts (lam rho : YoungDiagram) (M : ℕ) : Finset (ℤ × ℤ) :=
  ((Finset.range M).filter fun k => rho.rowLen k = lam.rowLen (k + 1)).image fun k =>
    (-(lam.rowLen (k + 1) : ℤ), (k : ℤ) + 1)

private theorem fullI_eq_rem_union_common {lam rho : YoungDiagram}
    (hcompat : IsCompatiblePair lam rho) {M : ℕ} (hM : rho.colLen 0 ≤ M) :
    fullI lam rho M = (removableCorners lam rho).image ptUL ∪ commonDegPts lam rho M ∧
      Disjoint ((removableCorners lam rho).image ptUL) (commonDegPts lam rho M) := by
  have hcomp := isCompatiblePair_iff_rowLen.mp hcompat
  refine ⟨?_, ?_⟩
  · ext p
    simp only [fullI, commonDegPts, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_range, mem_removableCorners, isRemovableCorner_iff_rowLen]
    constructor
    · rintro ⟨k, ⟨hkM, hle⟩, rfl⟩
      rcases lt_or_eq_of_le (hcomp k).1 with hlt | heq
      · exact Or.inl ⟨(k, rho.rowLen k - 1),
          ⟨hcompat, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩,
          Prod.ext (by simp [ptUL_def]; omega) (by simp [ptUL_def])⟩
      · exact Or.inr ⟨k, ⟨hkM, heq.symm⟩, by ext <;> simp [heq]⟩
    · rintro (⟨⟨r, c⟩, ⟨_, hrho, hlam, hnext⟩, rfl⟩ | ⟨k, ⟨hkM, heq⟩, rfl⟩)
      · dsimp only at hrho hlam hnext
        have hrM : r < M := lt_of_lt_of_le
          (mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr (by omega))) hM
        exact ⟨r, ⟨hrM, by omega⟩, Prod.ext (by simp [ptUL_def, hrho]; omega) (by simp [ptUL_def])⟩
      · have := lam.rowLen_anti k (k + 1) (Nat.le_succ k)
        exact ⟨k, ⟨hkM, by omega⟩, by ext <;> simp [heq]⟩
  · rw [Finset.disjoint_left]; intro p h1 h2
    simp only [Finset.mem_image, mem_removableCorners, isRemovableCorner_iff_rowLen] at h1
    simp only [commonDegPts, Finset.mem_image, Finset.mem_filter, Finset.mem_range] at h2
    rcases h1 with ⟨⟨r, c⟩, ⟨_, hrho, _, hnext⟩, rfl⟩; rcases h2 with ⟨k, ⟨_, heq⟩, hpeq⟩
    dsimp only at hrho hnext; simp only [ptUL_def, Prod.mk.injEq] at hpeq
    have : r = k := by omega
    subst this; omega

private theorem fullO_eq_add_union_common {lam rho : YoungDiagram}
    (hcompat : IsCompatiblePair lam rho) {M : ℕ} (hM : rho.colLen 0 ≤ M) :
    fullO lam rho M = (addableCorners lam rho).image ptLR ∪ commonDegPts lam rho M ∧
      Disjoint ((addableCorners lam rho).image ptLR) (commonDegPts lam rho M) := by
  have hcomp := isCompatiblePair_iff_rowLen.mp hcompat
  refine ⟨?_, ?_⟩
  · ext p
    simp only [fullO, commonDegPts, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_range, mem_addableCorners, isAddableCorner_iff_rowLen]
    constructor
    · rintro ⟨r, ⟨hrM, hle⟩, rfl⟩
      cases r with
      | zero =>
        exact Or.inl ⟨(0, lam.rowLen 0), ⟨hcompat, rfl, hle, fun _ h => by omega⟩,
          by simp [ptLR_def]⟩
      | succ k =>
        rcases lt_or_eq_of_le (hcomp k).1 with hlt | heq
        · refine Or.inl ⟨(k + 1, lam.rowLen (k + 1)), ⟨hcompat, rfl, hle, fun r' hr' => ?_⟩,
            by simp [ptLR_def]⟩
          have : r' = k := by omega
          subst this; exact hlt
        · exact Or.inr ⟨k, ⟨by omega, heq.symm⟩, by simp⟩
    · rintro (⟨⟨r, c⟩, ⟨_, hc, hle, hprev⟩, rfl⟩ | ⟨k, ⟨hkM, heq⟩, rfl⟩)
      · dsimp only at hc hle hprev
        have hrM : r < M + 1 := by
          cases r with
          | zero => omega
          | succ k =>
            have hlt := hprev k rfl
            have hk : k < rho.colLen 0 :=
              mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr (by omega))
            omega
        exact ⟨r, ⟨hrM, hle⟩, by simp [ptLR_def, hc]⟩
      · have := rho.rowLen_anti k (k + 1) (Nat.le_succ k)
        exact ⟨k + 1, ⟨by omega, by omega⟩, by simp⟩
  · rw [Finset.disjoint_left]; intro p h1 h2
    simp only [Finset.mem_image, mem_addableCorners, isAddableCorner_iff_rowLen] at h1
    simp only [commonDegPts, Finset.mem_image, Finset.mem_filter, Finset.mem_range] at h2
    rcases h1 with ⟨⟨r, c⟩, ⟨_, hc, _, hprev⟩, rfl⟩; rcases h2 with ⟨k, ⟨_, heq⟩, hpeq⟩
    dsimp only at hc hprev; simp only [ptLR_def, Prod.mk.injEq] at hpeq
    have : r = k + 1 := by omega
    subst this; have := hprev k rfl; omega

private theorem ptLt_or_gt_commonDegPts_add {lam rho : YoungDiagram} {M : ℕ}
    {s : ℕ × ℕ} (hs : s ∈ addableCorners lam rho) {p : ℤ × ℤ} (hp : p ∈ commonDegPts lam rho M) :
    ptLt (ptLR s) p ∨ ptLt p (ptLR s) := by
  have hs' := isAddableCorner_iff_rowLen.mp (mem_addableCorners.mp hs)
  simp only [commonDegPts, Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hp
  rcases hp with ⟨k, ⟨_, heq⟩, rfl⟩
  by_cases hsk : s.1 ≤ k
  · have := lam.rowLen_anti s.1 (k + 1) (by omega)
    exact Or.inl (ptLt_mk (by simp [ptLR_def]; omega) (by simp [ptLR_def]; omega)
      (Or.inr (by simp [ptLR_def]; omega)))
  · have hne : s.1 ≠ k + 1 := fun h => by
      have h1 := hs'.2.2.2 k h; have h2 := hs'.2.1; rw [h] at h2; omega
    have := lam.rowLen_anti (k + 1) s.1 (by omega)
    exact Or.inr (ptLt_mk (by simp [ptLR_def]; omega) (by simp [ptLR_def]; omega)
      (Or.inr (by simp [ptLR_def]; omega)))

private theorem ptLt_or_gt_commonDegPts_rem {lam rho : YoungDiagram} {M : ℕ}
    {r : ℕ × ℕ} (hr : r ∈ removableCorners lam rho) {p : ℤ × ℤ}
    (hp : p ∈ commonDegPts lam rho M) :
    ptLt (ptLR r) p ∨ ptLt p (ptLR r) := by
  have hr' := isRemovableCorner_iff_rowLen.mp (mem_removableCorners.mp hr)
  simp only [commonDegPts, Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hp
  rcases hp with ⟨k, ⟨_, heq⟩, rfl⟩
  by_cases hrk : r.1 ≤ k
  · have := lam.rowLen_anti (r.1 + 1) (k + 1) (by omega)
    exact Or.inl (ptLt_mk (by simp [ptLR_def]; omega) (by simp [ptLR_def]; omega)
      (Or.inr (by simp [ptLR_def]; omega)))
  · have := lam.rowLen_anti (k + 1) r.1 (by omega)
    exact Or.inr (ptLt_mk (by simp [ptLR_def]; omega) (by simp [ptLR_def]; omega)
      (Or.inl (by simp [ptLR_def]; omega)))

private theorem image_sdiff_of_inj {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (s t : Finset α) :
    (s \ t).image f = s.image f \ t.image f := by
  ext y; simp only [Finset.mem_image, Finset.mem_sdiff]
  exact ⟨fun ⟨a, ⟨ha, hna⟩, h⟩ =>
      ⟨⟨a, ha, h⟩, fun ⟨b, hb, hb'⟩ => hna (hf (hb'.trans h.symm) ▸ hb)⟩,
    fun ⟨⟨a, ha, h⟩, hn⟩ => ⟨a, ⟨ha, fun ht => hn ⟨a, ht, h⟩⟩, h⟩⟩

/-- General Remark A.2 normalization: for any compatible `(lam, rho)` and any `v` separating
`ptLt`-comparable points, `genProb` over true corners equals `genProb` over the full row-indexed
sets `fullI` and `fullO`. -/
theorem genProb_eq_full {K : Type*} [Field K] {v : ℤ × ℤ → K}
    (hv : ∀ p₁ p₂, ptLt p₁ p₂ → v p₁ - v p₂ ≠ 0)
    {lam rho : YoungDiagram} (hcompat : IsCompatiblePair lam rho)
    {R_cells S_cells : Finset (ℕ × ℕ)}
    (hR : R_cells ⊆ removableCorners lam rho) (hS : S_cells ⊆ addableCorners lam rho)
    {M : ℕ} (hM : rho.colLen 0 ≤ M) :
    genProb v
        (R_cells.image ptLR)
        (((removableCorners lam rho) \ R_cells).image ptUL)
        (S_cells.image ptLR)
        (((addableCorners lam rho) \ S_cells).image ptLR) =
      genProb v
        (R_cells.image ptLR)
        (fullI lam rho M \ R_cells.image ptUL)
        (S_cells.image ptLR)
        (fullO lam rho M \ S_cells.image ptLR) := by
  obtain ⟨hIeq, hIdisj⟩ := fullI_eq_rem_union_common hcompat hM
  obtain ⟨hOeq, hOdisj⟩ := fullO_eq_add_union_common hcompat hM
  have hIsdiff := image_sdiff_of_inj ptUL_injective (removableCorners lam rho) R_cells
  have hOsdiff := image_sdiff_of_inj ptLR_injective (addableCorners lam rho) S_cells
  have hIrew : fullI lam rho M \ R_cells.image ptUL =
      ((removableCorners lam rho).image ptUL \ R_cells.image ptUL) ∪ commonDegPts lam rho M := by
    rw [hIeq, Finset.union_sdiff_distrib,
      Finset.sdiff_eq_self_of_disjoint (hIdisj.symm.mono_right (Finset.image_subset_image hR))]
  have hOrew : fullO lam rho M \ S_cells.image ptLR =
      ((addableCorners lam rho).image ptLR \ S_cells.image ptLR) ∪ commonDegPts lam rho M := by
    rw [hOeq, Finset.union_sdiff_distrib,
      Finset.sdiff_eq_self_of_disjoint (hOdisj.symm.mono_right (Finset.image_subset_image hS))]
  rw [hIsdiff, hOsdiff, hIrew, hOrew]
  refine (genProb_union_common v (hIdisj.mono_left Finset.sdiff_subset)
    (hOdisj.mono_left Finset.sdiff_subset) ?_ ?_).symm
  · intro s hs p hp
    rcases Finset.mem_image.mp hs with ⟨c, hc, rfl⟩
    rcases ptLt_or_gt_commonDegPts_add (hS hc) hp with hlt | hgt
    · exact hv _ _ hlt
    · rw [← neg_sub]; exact neg_ne_zero.mpr (hv _ _ hgt)
  · intro r hr p hp
    rcases Finset.mem_image.mp hr with ⟨c, hc, rfl⟩
    rcases ptLt_or_gt_commonDegPts_rem (hR hc) hp with hlt | hgt
    · exact hv _ _ hlt
    · rw [← neg_sub]; exact neg_ne_zero.mpr (hv _ _ hgt)

/-- Simplified inner-point set `rowI rho M = { (-rho.rowLen k, k + 1) | k < M }`, equal to
`fullI lam rho M` whenever `rho ≤ lam`. -/
def rowI (rho : YoungDiagram) (M : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.range M).image fun k => (-(rho.rowLen k : ℤ), (k : ℤ) + 1)

/-- Simplified outer-point set `rowO lam M = { (-lam.rowLen r, r) | r ≤ M }`, equal to
`fullO lam rho M` whenever `rho ≤ lam`. -/
def rowO (lam : YoungDiagram) (M : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.range (M + 1)).image fun r => (-(lam.rowLen r : ℤ), (r : ℤ))

theorem mem_rowI_iff {rho : YoungDiagram} {M : ℕ} {p : ℤ × ℤ} :
    p ∈ rowI rho M ↔ ∃ k < M, (-(rho.rowLen k : ℤ), (k : ℤ) + 1) = p := by
  simp [rowI]

theorem mem_rowO_iff {lam : YoungDiagram} {M : ℕ} {p : ℤ × ℤ} :
    p ∈ rowO lam M ↔ ∃ r < M + 1, (-(lam.rowLen r : ℤ), (r : ℤ)) = p := by
  simp [rowO]

theorem fullI_eq_rowI_of_le {lam rho : YoungDiagram} (hle : rho ≤ lam) (M : ℕ) :
    fullI lam rho M = rowI rho M := by
  simp only [fullI, rowI,
    Finset.filter_true_of_mem fun k _ => rowLen_le_of_le hle k]

theorem fullO_eq_rowO_of_le {lam rho : YoungDiagram} (hle : rho ≤ lam) (M : ℕ) :
    fullO lam rho M = rowO lam M := by
  simp only [fullO, rowO,
    Finset.filter_true_of_mem fun r _ => rowLen_le_of_le hle r]

/-- Adding an addable cell `x` to `mu` replaces `ptLR (x.1 + 1, x.2)` by `ptUL x` in `rowI`. -/
theorem rowI_addCell {mu : YoungDiagram} {x : ℕ × ℕ} (hx : mu.IsAddable x) {M : ℕ}
    (hxM : x.1 < M) :
    rowI (mu.addCell x) M = insert (ptUL x) ((rowI mu M).erase (ptLR (x.1 + 1, x.2))) ∧
      ptUL x ∉ (rowI mu M).erase (ptLR (x.1 + 1, x.2)) ∧
      ptLR (x.1 + 1, x.2) ∈ rowI mu M := by
  have hxc : x.2 = mu.rowLen x.1 := hx.snd_eq_rowLen
  have hmem : ptLR (x.1 + 1, x.2) ∈ rowI mu M :=
    mem_rowI_iff.mpr ⟨x.1, hxM, by ext <;> simp [ptLR_def, hxc]⟩
  have hnot : ptUL x ∉ (rowI mu M).erase (ptLR (x.1 + 1, x.2)) := fun h => by
    rcases mem_rowI_iff.mp (Finset.mem_of_mem_erase h) with ⟨k, _, heq⟩
    simp only [ptUL_def, Prod.mk.injEq] at heq; have : k = x.1 := by omega
    subst this; omega
  refine ⟨?_, hnot, hmem⟩
  ext p; simp only [Finset.mem_insert, Finset.mem_erase, mem_rowI_iff]
  constructor
  · rintro ⟨k, hkM, rfl⟩
    rw [hx.rowLen_addCell]
    split_ifs with hkx
    · left; subst hkx
      exact Prod.ext (by simp [ptUL_def, hxc]; omega) (by simp [ptUL_def])
    · right; exact ⟨fun heq => by simp [ptLR_def] at heq; omega, k, hkM, rfl⟩
  · rintro (rfl | ⟨hne, k, hkM, rfl⟩)
    · refine ⟨x.1, hxM, ?_⟩
      rw [hx.rowLen_addCell, ite_eq_left_iff.mpr fun h => absurd rfl h]
      exact Prod.ext (by simp [ptUL_def, hxc]; omega) (by simp [ptUL_def])
    · have hkx : x.1 ≠ k := fun h => hne (by subst h; ext <;> simp [ptLR_def, hxc])
      exact ⟨k, hkM, by rw [hx.rowLen_addCell, ite_eq_right_iff.mpr fun h => absurd h hkx]⟩

/-- Adding an addable cell `c` to `lam` replaces `ptLR c` by `ptLR (c.1, c.2 + 1)` in `rowO`. -/
theorem rowO_addCell {lam : YoungDiagram} {c : ℕ × ℕ} (hc : lam.IsAddable c) {M : ℕ}
    (hcM : c.1 < M + 1) :
    rowO (lam.addCell c) M = insert (ptLR (c.1, c.2 + 1)) ((rowO lam M).erase (ptLR c)) ∧
      ptLR (c.1, c.2 + 1) ∉ (rowO lam M).erase (ptLR c) ∧
      ptLR c ∈ rowO lam M := by
  have hcc : c.2 = lam.rowLen c.1 := hc.snd_eq_rowLen
  have hmem : ptLR c ∈ rowO lam M :=
    mem_rowO_iff.mpr ⟨c.1, hcM, by ext <;> simp [ptLR_def, hcc]⟩
  have hnot : ptLR (c.1, c.2 + 1) ∉ (rowO lam M).erase (ptLR c) := fun h => by
    rcases mem_rowO_iff.mp (Finset.mem_of_mem_erase h) with ⟨r, _, heq⟩
    simp only [ptLR_def, Prod.mk.injEq] at heq; have : r = c.1 := by omega
    subst this; omega
  refine ⟨?_, hnot, hmem⟩
  ext p; simp only [Finset.mem_insert, Finset.mem_erase, mem_rowO_iff]
  constructor
  · rintro ⟨r, hrM, rfl⟩
    rw [hc.rowLen_addCell]
    split_ifs with hrc
    · left; subst hrc; ext <;> simp [ptLR_def, hcc]
    · right; exact ⟨fun heq => by simp [ptLR_def] at heq; omega, r, hrM, rfl⟩
  · rintro (rfl | ⟨hne, r, hrM, rfl⟩)
    · refine ⟨c.1, hcM, ?_⟩
      rw [hc.rowLen_addCell, ite_eq_left_iff.mpr fun h => absurd rfl h]
      ext <;> simp [ptLR_def, hcc]
    · have hrc : c.1 ≠ r := fun h => hne (by subst h; ext <;> simp [ptLR_def, hcc])
      exact ⟨r, hrM, by rw [hc.rowLen_addCell, ite_eq_right_iff.mpr fun h => absurd h hrc]⟩

theorem jackCoord_ptUL_eq_ptLR (α : ℝ) (c : ℕ × ℕ) :
    jackCoord α (ptUL c) = jackCoord α (ptLR c) - α + 1 := by
  simp only [jackCoord_ptLR, jackCoord_ptUL]; ring

theorem jackCoord_ptLR_N (α : ℝ) (c : ℕ × ℕ) :
    jackCoord α (ptLR (c.1 + 1, c.2)) = jackCoord α (ptLR c) + 1 := by
  simp only [jackCoord_ptLR, Nat.cast_add, Nat.cast_one]; ring

theorem jackCoord_ptLR_W (α : ℝ) (c : ℕ × ℕ) :
    jackCoord α (ptLR (c.1, c.2 + 1)) = jackCoord α (ptLR c) - α := by
  simp only [jackCoord_ptLR, Nat.cast_add, Nat.cast_one]; ring

theorem jackCoord_sub_ne_zero_of_mem_rowI_add {α : ℝ} (hα : 0 < α)
    {lam rho : YoungDiagram} {s : ℕ × ℕ} (hs : s ∈ addableCorners lam rho)
    {M : ℕ} {p : ℤ × ℤ} (hp : p ∈ rowI rho M) :
    jackCoord α (ptLR s) - jackCoord α p ≠ 0 := by
  have hs' := isAddableCorner_iff_rowLen.mp (mem_addableCorners.mp hs)
  rcases mem_rowI_iff.mp hp with ⟨k, _, rfl⟩
  by_cases hks : k + 1 ≤ s.1
  · have := hs'.2.2.2 (s.1 - 1) (by omega); have := rho.rowLen_anti k (s.1 - 1) (by omega)
    exact jackCoord_sub_ne_zero_of_ptLt_symm hα
      (ptLt_mk (by simp; omega) (by simp; omega) (Or.inl (by simp; omega)))
  · have := rho.rowLen_anti s.1 k (by omega)
    exact jackCoord_sub_ne_zero_of_ptLt hα
      (ptLt_mk (by simp; omega) (by simp; omega) (Or.inr (by simp; omega)))

theorem jackCoord_sub_ne_zero_of_mem_rowO_add {α : ℝ} (hα : 0 < α)
    {lam rho : YoungDiagram} {s : ℕ × ℕ} (hs : s ∈ addableCorners lam rho)
    {M : ℕ} {p : ℤ × ℤ} (hp : p ∈ rowO lam M) (hne : p ≠ ptLR s) :
    jackCoord α (ptLR s) - jackCoord α p ≠ 0 := by
  have hs' := isAddableCorner_iff_rowLen.mp (mem_addableCorners.mp hs)
  rcases mem_rowO_iff.mp hp with ⟨r, _, rfl⟩
  rcases lt_or_gt_of_ne (fun h : r = s.1 => hne (by subst h; ext <;> simp [ptLR_def, hs'.2.1]))
    with hlt | hgt
  · have := lam.rowLen_anti r s.1 (le_of_lt hlt)
    exact jackCoord_sub_ne_zero_of_ptLt_symm hα
      (ptLt_mk (by simp; omega) (by simp; omega) (Or.inr (by simp; omega)))
  · have := lam.rowLen_anti s.1 r (le_of_lt hgt)
    exact jackCoord_sub_ne_zero_of_ptLt hα
      (ptLt_mk (by simp; omega) (by simp; omega) (Or.inr (by simp; omega)))

theorem jackCoord_sub_ne_zero_of_mem_rowI_rem {α : ℝ} (hα : 0 < α)
    {lam rho : YoungDiagram} (hle : rho ≤ lam) {x : ℕ × ℕ} (hx : x ∈ removableCorners lam rho)
    {M : ℕ} {p : ℤ × ℤ} (hp : p ∈ rowI rho M) (hne : p ≠ ptUL x) :
    jackCoord α (ptLR x) - jackCoord α p ≠ 0 := by
  have hx' := isRemovableCorner_iff_rowLen.mp (mem_removableCorners.mp hx)
  rcases mem_rowI_iff.mp hp with ⟨k, _, rfl⟩
  have hkne : k ≠ x.1 := fun h => hne (by
    subst h; exact Prod.ext (by simp [ptUL_def, hx'.2.1]; omega) (by simp [ptUL_def]))
  rcases lt_or_gt_of_ne hkne with hlt | hgt
  · have := rho.rowLen_anti k x.1 (le_of_lt hlt)
    exact jackCoord_sub_ne_zero_of_ptLt_symm hα
      (ptLt_mk (by simp; omega) (by simp; omega) (Or.inl (by simp; omega)))
  · have := rowLen_le_of_le hle k; have := lam.rowLen_anti (x.1 + 1) k (by omega)
    exact jackCoord_sub_ne_zero_of_ptLt hα
      (ptLt_mk (by simp; omega) (by simp; omega) (Or.inr (by simp; omega)))

theorem jackCoord_sub_ne_zero_of_mem_rowO_rem {α : ℝ} (hα : 0 < α)
    {lam rho : YoungDiagram} {x : ℕ × ℕ} (hx : x ∈ removableCorners lam rho)
    {M : ℕ} {p : ℤ × ℤ} (hp : p ∈ rowO lam M) :
    jackCoord α (ptLR x) - jackCoord α p ≠ 0 := by
  have hx' := isRemovableCorner_iff_rowLen.mp (mem_removableCorners.mp hx)
  rcases mem_rowO_iff.mp hp with ⟨r, _, rfl⟩
  by_cases hrx : r ≤ x.1
  · have := lam.rowLen_anti r x.1 hrx
    exact jackCoord_sub_ne_zero_of_ptLt_symm hα
      (ptLt_mk (by simp; omega) (by simp; omega) (Or.inl (by simp; omega)))
  · have := lam.rowLen_anti (x.1 + 1) r (by omega)
    exact jackCoord_sub_ne_zero_of_ptLt hα
      (ptLt_mk (by simp; omega) (by simp; omega) (Or.inr (by simp; omega)))

theorem isCompatiblePair_of_interlacedBy {lam rho : YoungDiagram}
    (h : lam.InterlacedBy rho) : IsCompatiblePair lam rho := by
  rw [isCompatiblePair_def, inf_eq_right.mpr h.le]
  exact ⟨h, isVerticalStrip_iff.mpr fun _ => ⟨le_rfl, Nat.le_succ _⟩⟩

/-- Normalized Jack probability for `R = ∅`, `S = {s}` when `rho ≺ lam`. -/
theorem jackFwdProb_empty_singleton_rowSet {α : ℝ} (hα : 0 < α)
    {lam rho : YoungDiagram} (hint : lam.InterlacedBy rho)
    {s : ℕ × ℕ} (hs : s ∈ addableCorners lam rho) {M : ℕ} (hM : rho.colLen 0 ≤ M) :
    jackFwdProb α lam rho rho (lam.addCell s) =
      (∏ p ∈ rowI rho M, (jackCoord α (ptLR s) - jackCoord α p)) /
      (∏ p ∈ (rowO lam M).erase (ptLR s), (jackCoord α (ptLR s) - jackCoord α p)) := by
  have hcompat := isCompatiblePair_of_interlacedBy hint
  have hinf : lam ⊓ rho = rho := inf_eq_right.mpr hint.le
  have hsup : lam ⊔ rho = lam := sup_eq_left.mpr hint.le
  obtain ⟨j, -, hj⟩ := Finset.mem_image.mp (image_addCorner lam rho hcompat ▸ hs)
  have hmu : rho = muOfIdx lam rho ∅ := by simp [muOfIdx_def, muOfCorners_empty, hinf]
  have hnu : lam.addCell s = nuOfIdx lam rho hcompat {j} := by
    rw [nuOfIdx_def, Finset.image_singleton, hj, nuOfCorners_singleton hs, hsup]
  have hprob := jackFwdProb_muOfIdx_nuOfIdx α hcompat ∅ {j}
  rw [← hmu, ← hnu] at hprob
  rw [hprob, jackFwdProbIdx_eq_genProb]
  have hSsub : ({j} : Finset _).image (addCorner lam rho hcompat) ⊆ addableCorners lam rho := by
    rw [Finset.image_singleton, hj]; exact Finset.singleton_subset_iff.mpr hs
  rw [Finset.image_empty, genProb_eq_full (fun _ _ h => jackCoord_sub_ne_zero_of_ptLt hα h) hcompat
    (Finset.empty_subset _) hSsub hM, fullI_eq_rowI_of_le hint.le, fullO_eq_rowO_of_le hint.le]
  simp only [Finset.image_empty, Finset.image_singleton, hj, Finset.sdiff_empty,
    Finset.sdiff_singleton_eq_erase, genProb_def, Finset.prod_singleton, Finset.prod_empty, mul_one]

/-- Normalized Jack probability for `R = {x}`, `S = {s}` when `rho ≺ lam`. -/
theorem jackFwdProb_singleton_singleton_rowSet {α : ℝ} (hα : 0 < α)
    {lam rho : YoungDiagram} (hint : lam.InterlacedBy rho)
    {x s : ℕ × ℕ} (hx : x ∈ removableCorners lam rho) (hs : s ∈ addableCorners lam rho)
    {M : ℕ} (hM : rho.colLen 0 ≤ M) :
    jackFwdProb α lam rho (rho.erase x) (lam.addCell s) =
      ((∏ p ∈ (rowI rho M).erase (ptUL x), (jackCoord α (ptLR s) - jackCoord α p)) /
       (∏ p ∈ (rowO lam M).erase (ptLR s), (jackCoord α (ptLR s) - jackCoord α p))) *
      ((∏ p ∈ (rowO lam M).erase (ptLR s), (jackCoord α (ptLR x) - jackCoord α p)) /
       (∏ p ∈ (rowI rho M).erase (ptUL x), (jackCoord α (ptLR x) - jackCoord α p))) := by
  have hcompat := isCompatiblePair_of_interlacedBy hint
  have hinf : lam ⊓ rho = rho := inf_eq_right.mpr hint.le
  have hsup : lam ⊔ rho = lam := sup_eq_left.mpr hint.le
  obtain ⟨i, -, hi⟩ := Finset.mem_image.mp (image_remCorner lam rho ▸ hx)
  obtain ⟨j, -, hj⟩ := Finset.mem_image.mp (image_addCorner lam rho hcompat ▸ hs)
  have hmu : rho.erase x = muOfIdx lam rho {i} := by
    rw [muOfIdx_def, Finset.image_singleton, hi, muOfCorners_singleton hx, hinf]
  have hnu : lam.addCell s = nuOfIdx lam rho hcompat {j} := by
    rw [nuOfIdx_def, Finset.image_singleton, hj, nuOfCorners_singleton hs, hsup]
  have hprob := jackFwdProb_muOfIdx_nuOfIdx α hcompat {i} {j}
  rw [← hmu, ← hnu] at hprob
  rw [hprob, jackFwdProbIdx_eq_genProb]
  have hRsub : ({i} : Finset _).image (remCorner lam rho) ⊆ removableCorners lam rho := by
    rw [Finset.image_singleton, hi]; exact Finset.singleton_subset_iff.mpr hx
  have hSsub : ({j} : Finset _).image (addCorner lam rho hcompat) ⊆ addableCorners lam rho := by
    rw [Finset.image_singleton, hj]; exact Finset.singleton_subset_iff.mpr hs
  rw [genProb_eq_full (fun _ _ h => jackCoord_sub_ne_zero_of_ptLt hα h) hcompat hRsub hSsub hM,
    fullI_eq_rowI_of_le hint.le, fullO_eq_rowO_of_le hint.le]
  simp only [Finset.image_singleton, hi, hj, Finset.sdiff_singleton_eq_erase, genProb_def,
    Finset.prod_singleton]

/-! ### 3. Two-Column Partial Growth Sums and Their Jack Limit -/

/-- Valid intermediate partitions `π` for partial growth diagram I (entries `(0, 1)`, top row
`μ - ρ - ρ`, bottom row `λ - π - ν`). -/
def caseISet (mu lam rho nu : YoungDiagram) : Finset YoungDiagram :=
  (USet lam rho ((lam ⊓ rho).cells \ mu.cells).card).filter fun pi =>
    nu ∈ USet pi rho (((pi ⊓ rho).cells \ rho.cells).card + 1)

/-- Valid intermediate partitions `π` for partial growth diagram II (entries `(1, 0)`, top row
`μ - μ - ρ`, bottom row `λ - π - ν`). -/
def caseIISet (mu lam rho nu : YoungDiagram) : Finset YoungDiagram :=
  (USet lam mu (((lam ⊓ mu).cells \ mu.cells).card + 1)).filter fun pi =>
    nu ∈ USet pi rho ((pi ⊓ rho).cells \ mu.cells).card

theorem mem_caseISet {mu lam rho nu pi : YoungDiagram} :
    pi ∈ caseISet mu lam rho nu ↔
      pi ∈ USet lam rho ((lam ⊓ rho).cells \ mu.cells).card ∧
      nu ∈ USet pi rho (((pi ⊓ rho).cells \ rho.cells).card + 1) := by
  simp [caseISet]

theorem mem_caseIISet {mu lam rho nu pi : YoungDiagram} :
    pi ∈ caseIISet mu lam rho nu ↔
      pi ∈ USet lam mu (((lam ⊓ mu).cells \ mu.cells).card + 1) ∧
      nu ∈ USet pi rho ((pi ⊓ rho).cells \ mu.cells).card := by
  simp [caseIISet]

/-- Probability of obtaining `ν` in partial growth diagram I for general `(q, t)`. -/
def qtCaseI {K : Type*} [Field K] (q t : K) (mu lam rho nu : YoungDiagram) : K :=
  ∑ pi ∈ caseISet mu lam rho nu, fwdProb q t lam rho mu pi * fwdProb q t pi rho rho nu

/-- Probability of obtaining `ν` in partial growth diagram II for general `(q, t)`. -/
def qtCaseII {K : Type*} [Field K] (q t : K) (mu lam rho nu : YoungDiagram) : K :=
  ∑ pi ∈ caseIISet mu lam rho nu, fwdProb q t lam mu mu pi * fwdProb q t pi rho mu nu

/-- Probability of obtaining `ν` in partial growth diagram I in the Jack limit `α`. -/
noncomputable def jackCaseI (α : ℝ) (mu lam rho nu : YoungDiagram) : ℝ :=
  ∑ pi ∈ caseISet mu lam rho nu, jackFwdProb α lam rho mu pi * jackFwdProb α pi rho rho nu

/-- Probability of obtaining `ν` in partial growth diagram II in the Jack limit `α`. -/
noncomputable def jackCaseII (α : ℝ) (mu lam rho nu : YoungDiagram) : ℝ :=
  ∑ pi ∈ caseIISet mu lam rho nu, jackFwdProb α lam mu mu pi * jackFwdProb α pi rho mu nu

theorem qtCaseI_def {K : Type*} [Field K] (q t : K) (mu lam rho nu : YoungDiagram) :
    qtCaseI q t mu lam rho nu =
      ∑ pi ∈ caseISet mu lam rho nu, fwdProb q t lam rho mu pi * fwdProb q t pi rho rho nu := by
  rfl

theorem qtCaseII_def {K : Type*} [Field K] (q t : K) (mu lam rho nu : YoungDiagram) :
    qtCaseII q t mu lam rho nu =
      ∑ pi ∈ caseIISet mu lam rho nu, fwdProb q t lam mu mu pi * fwdProb q t pi rho mu nu := by
  rfl

theorem jackCaseI_def (α : ℝ) (mu lam rho nu : YoungDiagram) :
    jackCaseI α mu lam rho nu =
      ∑ pi ∈ caseISet mu lam rho nu,
        jackFwdProb α lam rho mu pi * jackFwdProb α pi rho rho nu := by
  rfl

theorem jackCaseII_def (α : ℝ) (mu lam rho nu : YoungDiagram) :
    jackCaseII α mu lam rho nu =
      ∑ pi ∈ caseIISet mu lam rho nu,
        jackFwdProb α lam mu mu pi * jackFwdProb α pi rho mu nu := by
  rfl

/-- Partial growth diagram I converges to `jackCaseI` in the Jack limit `q = t^α, t → 1`. -/
theorem tendsto_qtCaseI_jack {α : ℝ} (hα : 0 < α) (mu lam rho nu : YoungDiagram) :
    Filter.Tendsto (fun t : ℝ => qtCaseI (t ^ α) t mu lam rho nu)
      (𝓝[Set.Ioi (0 : ℝ) \ {1}] (1 : ℝ)) (𝓝 (jackCaseI α mu lam rho nu)) := by
  rw [jackCaseI_def]
  refine tendsto_finset_sum_real _ fun pi hpi => ?_
  obtain ⟨h1, h2⟩ := mem_caseISet.mp hpi
  exact Filter.Tendsto.mul
    (tendsto_fwdProb_jack_of_card hα fun _ => Or.inl (mem_USet.mp h1).2.2)
    (tendsto_fwdProb_jack_of_card hα fun _ => Or.inr (mem_USet.mp h2).2.2)

/-- Partial growth diagram II converges to `jackCaseII` in the Jack limit `q = t^α, t → 1`. -/
theorem tendsto_qtCaseII_jack {α : ℝ} (hα : 0 < α) (mu lam rho nu : YoungDiagram) :
    Filter.Tendsto (fun t : ℝ => qtCaseII (t ^ α) t mu lam rho nu)
      (𝓝[Set.Ioi (0 : ℝ) \ {1}] (1 : ℝ)) (𝓝 (jackCaseII α mu lam rho nu)) := by
  rw [jackCaseII_def]
  refine tendsto_finset_sum_real _ fun pi hpi => ?_
  obtain ⟨h1, h2⟩ := mem_caseIISet.mp hpi
  exact Filter.Tendsto.mul
    (tendsto_fwdProb_jack_of_card hα fun _ => Or.inr (mem_USet.mp h1).2.2)
    (tendsto_fwdProb_jack_of_card hα fun _ => Or.inl (mem_USet.mp h2).2.2)

theorem tendsto_qtCaseI_jack_Ioo {α : ℝ} (hα : 0 < α) (mu lam rho nu : YoungDiagram) :
    Filter.Tendsto (fun t : ℝ => qtCaseI (t ^ α) t mu lam rho nu)
      (𝓝[Set.Ioo (0 : ℝ) 1] (1 : ℝ)) (𝓝 (jackCaseI α mu lam rho nu)) :=
  (tendsto_qtCaseI_jack hα mu lam rho nu).mono_left
    (nhdsWithin_mono (1 : ℝ) fun _ hx => ⟨hx.1, ne_of_lt hx.2⟩)

theorem tendsto_qtCaseII_jack_Ioo {α : ℝ} (hα : 0 < α) (mu lam rho nu : YoungDiagram) :
    Filter.Tendsto (fun t : ℝ => qtCaseII (t ^ α) t mu lam rho nu)
      (𝓝[Set.Ioo (0 : ℝ) 1] (1 : ℝ)) (𝓝 (jackCaseII α mu lam rho nu)) :=
  (tendsto_qtCaseII_jack hα mu lam rho nu).mono_left
    (nhdsWithin_mono (1 : ℝ) fun _ hx => ⟨hx.1, ne_of_lt hx.2⟩)

theorem jackCaseI_eq_zero_of_not_interlacedBy_left (α : ℝ) {mu lam rho nu : YoungDiagram}
    (h : ¬ lam.InterlacedBy mu) : jackCaseI α mu lam rho nu = 0 := by
  rw [jackCaseI_def]
  refine Finset.sum_eq_zero fun pi _ => ?_
  rw [jackFwdProb_eq_zero_of_not_valid α (fun hv => h ((isValidLocalQuad_iff _ _ _ _).mp hv).1),
    zero_mul]

theorem jackCaseII_eq_zero_of_not_interlacedBy_left (α : ℝ) {mu lam rho nu : YoungDiagram}
    (h : ¬ lam.InterlacedBy mu) : jackCaseII α mu lam rho nu = 0 := by
  rw [jackCaseII_def]
  refine Finset.sum_eq_zero fun pi _ => ?_
  rw [jackFwdProb_eq_zero_of_not_valid α (fun hv => h ((isValidLocalQuad_iff _ _ _ _).mp hv).1),
    zero_mul]

theorem jackCaseI_eq_zero_of_not_interlacedBy_right (α : ℝ) {mu lam rho nu : YoungDiagram}
    (h : ¬ nu.InterlacedBy rho) : jackCaseI α mu lam rho nu = 0 := by
  rw [jackCaseI_def]
  refine Finset.sum_eq_zero fun pi _ => ?_
  rw [jackFwdProb_eq_zero_of_not_valid α (fun hv => h ((isValidLocalQuad_iff _ _ _ _).mp hv).2.2.2),
    mul_zero]

theorem jackCaseII_eq_zero_of_not_interlacedBy_right (α : ℝ) {mu lam rho nu : YoungDiagram}
    (h : ¬ nu.InterlacedBy rho) : jackCaseII α mu lam rho nu = 0 := by
  rw [jackCaseII_def]
  refine Finset.sum_eq_zero fun pi _ => ?_
  rw [jackFwdProb_eq_zero_of_not_valid α (fun hv => h ((isValidLocalQuad_iff _ _ _ _).mp hv).2.2.2),
    mul_zero]

/-! ### 4. Combinatorial Helpers and Lemma A.1 (`lem:Jack Case 1`) -/

/-- A covering relation `mu ⋖ rho` (`mu ≤ rho` with `rho.card = mu.card + 1`) is given by adding a
unique addable cell `x`. -/
theorem exists_addCell_of_le_card_add_one {mu rho : YoungDiagram}
    (hle : mu ≤ rho) (hcard : rho.card = mu.card + 1) :
    ∃ x : ℕ × ℕ, mu.IsAddable x ∧ rho = mu.addCell x ∧ rho.cells \ mu.cells = {x} := by
  have hsdiff_card : (rho.cells \ mu.cells).card = 1 := by
    have h := Finset.card_sdiff_add_card_eq_card (cells_subset_iff.mpr hle)
    change (rho.cells \ mu.cells).card + mu.card = rho.card at h; omega
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hsdiff_card
  have hx_mem : x ∈ rho.cells \ mu.cells := hx ▸ Finset.mem_singleton_self x
  rw [Finset.mem_sdiff, mem_cells, mem_cells] at hx_mem
  have hadd : mu.IsAddable x := (isAddable_def mu x).mpr ⟨hx_mem.2, fun d hd => by
    by_contra hdn
    have hdmem : d ∈ rho.cells \ mu.cells := Finset.mem_sdiff.mpr
      ⟨(mem_cells _).mpr (rho.isLowerSet (le_of_lt hd) hx_mem.1),
       fun hm => hdn ((mem_cells _).mp hm)⟩
    rw [hx, Finset.mem_singleton] at hdmem; exact (ne_of_lt hd) hdmem⟩
  refine ⟨x, hadd, YoungDiagram.ext ?_, hx⟩
  rw [hadd.cells_addCell_eq_insert]
  ext d; simp only [Finset.mem_insert]
  exact ⟨fun hd => if hdm : d ∈ mu.cells then Or.inr hdm
      else Or.inl (Finset.mem_singleton.mp (hx ▸ Finset.mem_sdiff.mpr ⟨hd, hdm⟩)),
    fun h => h.elim (fun hdx => hdx ▸ (mem_cells _).mpr hx_mem.1) (cells_subset_iff.mpr hle ·)⟩

theorem card_sdiff_addCell_self {mu : YoungDiagram} {x : ℕ × ℕ} (hx : mu.IsAddable x) :
    ((mu.addCell x).cells \ mu.cells).card = 1 := by
  rw [hx.cells_addCell_eq_insert,
    Finset.insert_sdiff_cancel (fun h => hx.notMem ((mem_cells _).mp h)), Finset.card_singleton]

/-- Adding a single addable cell yields a vertical strip. -/
theorem isVerticalStrip_addCell_self {mu : YoungDiagram} {x : ℕ × ℕ} (hx : mu.IsAddable x) :
    (mu.addCell x).IsVerticalStrip mu := by
  rw [isVerticalStrip_iff]; intro i; rw [hx.rowLen_addCell]; split_ifs <;> omega

theorem colLen_zero_le_of_le {mu nu : YoungDiagram} (h : mu ≤ nu) :
    mu.colLen 0 ≤ nu.colLen 0 := by
  by_contra hlt; push Not at hlt
  have := mem_iff_lt_colLen.mp (h (mem_iff_lt_colLen.mpr hlt)); omega

private theorem case1_setup_corners {mu lam rho nu : YoungDiagram}
    (hmu_le : mu ≤ rho) (hmu_card : rho.card = mu.card + 1)
    (hnu_rho : nu.InterlacedBy rho) (hlam_mu : lam.InterlacedBy mu)
    (hlam_nu : lam ≤ nu) (hinf : lam ⊓ rho = mu) (hnu_card : nu.card = lam.card + 2) :
    ∃ x y : ℕ × ℕ,
      mu.IsAddable x ∧ rho = mu.addCell x ∧ x ∈ addableCorners lam mu ∧
      lam ⊔ rho = lam.addCell x ∧
      (lam ⊔ rho).IsAddable y ∧ nu = (lam ⊔ rho).addCell y ∧
      y ∈ addableCorners (lam ⊔ rho) rho ∧
      x ∈ removableCorners (lam ⊔ rho) rho ∧
      x ≠ y ∧ nu.cells \ lam.cells = {x, y} := by
  obtain ⟨x, hx_add, rfl, _⟩ := exists_addCell_of_le_card_add_one hmu_le hmu_card
  have hx_not_lam : x ∉ lam := fun hxl =>
    hx_add.notMem (hinf ▸ mem_inf.mpr ⟨hxl, mem_addCell_self mu x⟩)
  have hx_row_lam : lam.rowLen x.1 = x.2 := by
    have h1 := rowLen_le_of_le hlam_mu.le x.1
    have h2 : ¬ x.2 < lam.rowLen x.1 := fun h => hx_not_lam (mem_iff_lt_rowLen.mpr h)
    have h3 := hx_add.snd_eq_rowLen; omega
  have hx_add_lam_mu : x ∈ addableCorners lam mu := by
    rw [mem_addableCorners, isAddableCorner_iff_rowLen]
    have h3 := hx_add.snd_eq_rowLen
    exact ⟨isCompatiblePair_of_interlacedBy hlam_mu, hx_row_lam.symm, by omega,
      fun r' hr' => (isAddable_iff_rowLen.mp hx_add).2 r' hr'⟩
  have hsup_add_lam : lam.IsAddable x := by
    simpa [sup_eq_left.mpr hlam_mu.le] using (mem_addableCorners.mp hx_add_lam_mu).isAddable
  have hsup_eq : lam ⊔ mu.addCell x = lam.addCell x := by
    ext d
    simp only [mem_cells, YoungDiagram.mem_sup, hx_add.mem_addCell_iff,
      hsup_add_lam.mem_addCell_iff]
    exact ⟨fun h => h.elim Or.inl fun h2 => h2.elim (fun hm => Or.inl (hlam_mu.le hm)) Or.inr,
      fun h => h.elim Or.inl fun h2 => Or.inr (Or.inr h2)⟩
  have hsup_card : (lam ⊔ mu.addCell x).card = lam.card + 1 := by
    rw [hsup_eq, hsup_add_lam.card_addCell]
  obtain ⟨y, hy_add, hnu_eq, _⟩ :=
    exists_addCell_of_le_card_add_one (sup_le hlam_nu hnu_rho.le) (by omega)
  have hxy : x ≠ y := fun h =>
    hy_add.notMem (YoungDiagram.mem_sup.mpr (Or.inr (h ▸ mem_addCell_self mu x)))
  have hy_add_sr : y ∈ addableCorners (lam ⊔ mu.addCell x) (mu.addCell x) := by
    rw [mem_addableCorners, isAddableCorner_iff, sup_eq_left.mpr le_sup_right]
    exact ⟨hy_add, isVerticalStrip_addCell_self hy_add, hnu_eq ▸ hnu_rho⟩
  have hx_rem_sr : x ∈ removableCorners (lam ⊔ mu.addCell x) (mu.addCell x) := by
    rw [mem_removableCorners, isRemovableCorner_iff, inf_eq_right.mpr le_sup_right,
      hx_add.erase_addCell]
    refine ⟨hx_add.isCorner_addCell, ?_, isVerticalStrip_addCell_self hx_add⟩
    rw [hsup_eq]
    have hst := (nuOfCorners_strips (isCompatiblePair_of_interlacedBy hlam_mu)
      (Finset.singleton_subset_iff.mpr hx_add_lam_mu)).2
    simpa [nuOfCorners_singleton hx_add_lam_mu, sup_eq_left.mpr hlam_mu.le] using hst
  have hdiff2 : nu.cells \ lam.cells = {x, y} := by
    ext d
    rw [Finset.mem_sdiff, mem_cells, mem_cells, hnu_eq, hy_add.mem_addCell_iff, hsup_eq,
      hsup_add_lam.mem_addCell_iff, Finset.mem_insert, Finset.mem_singleton]
    have hy_not_lam : y ∉ lam := fun h => hy_add.notMem (YoungDiagram.mem_sup.mpr (Or.inl h))
    exact ⟨fun ⟨h1, hnl⟩ => h1.elim (fun h2 => h2.elim (fun hm => absurd hm hnl) Or.inl) Or.inr,
      fun h => h.elim (fun hdx => ⟨Or.inl (Or.inr hdx), hdx ▸ hx_not_lam⟩)
        (fun hdy => ⟨Or.inr hdy, hdy ▸ hy_not_lam⟩)⟩
  exact ⟨x, y, hx_add, rfl, hx_add_lam_mu, hsup_eq, hy_add, hnu_eq, hy_add_sr, hx_rem_sr,
    hxy, hdiff2⟩

private theorem case1_y_dichotomy {mu lam : YoungDiagram} {x y : ℕ × ℕ}
    (hx : x ∈ addableCorners lam mu) (hlam_mu : lam.InterlacedBy mu)
    (hy : y ∈ addableCorners (lam.addCell x) (mu.addCell x)) (hmu_add : mu.IsAddable x) :
    y = (x.1 + 1, x.2) ∨ y = (x.1, x.2 + 1) ∨ y ∈ addableCorners lam mu := by
  have hx_lam : lam.IsAddable x := by
    simpa [sup_eq_left.mpr hlam_mu.le] using (mem_addableCorners.mp hx).isAddable
  have hy_row := isAddableCorner_iff_rowLen.mp (mem_addableCorners.mp hy)
  by_cases h1 : y = (x.1 + 1, x.2); · exact Or.inl h1
  by_cases h2 : y = (x.1, x.2 + 1); · exact Or.inr (Or.inl h2)
  right; right; rw [mem_addableCorners, isAddableCorner_iff_rowLen]
  have hne_row : x.1 ≠ y.1 := fun hr => by
    have hyl := hy_row.2.1
    rw [hx_lam.rowLen_addCell, ite_eq_left_iff.mpr fun h => absurd hr h] at hyl
    exact h2 (Prod.ext hr.symm (by rw [hyl, ← hr, ← hx_lam.snd_eq_rowLen]))
  have hy2 : y.2 = lam.rowLen y.1 := by
    have hyl := hy_row.2.1
    rwa [hx_lam.rowLen_addCell, ite_eq_right_iff.mpr fun h => absurd h hne_row] at hyl
  refine ⟨isCompatiblePair_of_interlacedBy hlam_mu, hy2, rowLen_le_of_le hlam_mu.le y.1,
    fun r' hr' => ?_⟩
  have hprev := hy_row.2.2.2 r' hr'; rw [hmu_add.rowLen_addCell] at hprev
  split_ifs at hprev with hxr
  · subst hxr
    have hne2 : y.2 ≠ mu.rowLen x.1 := fun heq =>
      h1 (Prod.ext hr' (heq.trans hmu_add.snd_eq_rowLen.symm))
    omega
  · exact hprev

/-- Two distinct addable corners `x ≠ y` satisfy `ptLt` comparisons between `ptLR y` and all four
neighboring points `ptLR x`, `ptLR x^N`, `ptLR x^W`, and `ptUL x`. -/
theorem ptLt_addableCorners_four {x y : ℕ × ℕ} {lam mu : YoungDiagram}
    (hx : x ∈ addableCorners lam mu) (hy : y ∈ addableCorners lam mu) (hxy : x ≠ y) :
    (ptLt (ptLR x) (ptLR y) ∧ ptLt (ptLR (x.1 + 1, x.2)) (ptLR y) ∧
      ptLt (ptLR (x.1, x.2 + 1)) (ptLR y) ∧ ptLt (ptUL x) (ptLR y)) ∨
    (ptLt (ptLR y) (ptLR x) ∧ ptLt (ptLR y) (ptLR (x.1 + 1, x.2)) ∧
      ptLt (ptLR y) (ptLR (x.1, x.2 + 1)) ∧ ptLt (ptLR y) (ptUL x)) := by
  have hcompat := (mem_addableCorners.mp hx).isCompatiblePair
  obtain ⟨ix, -, hix⟩ := Finset.mem_image.mp (image_addCorner lam mu hcompat ▸ hx)
  obtain ⟨iy, -, hiy⟩ := Finset.mem_image.mp (image_addCorner lam mu hcompat ▸ hy)
  have hne : ix ≠ iy := fun h => hxy (hix.symm.trans (h ▸ hiy))
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · left
    have h1 : x.1 < y.1 := hix ▸ hiy ▸ addCorner_fst_strictMono lam mu hcompat hlt
    have h2 : y.2 < x.2 := hix ▸ hiy ▸ addCorner_snd_strictAnti lam mu hcompat hlt
    exact ⟨ptLt_mk (by simp; omega) (by simp; omega) (Or.inl (by simp; omega)),
      ptLt_mk (by simp; omega) (by simp; omega) (Or.inl (by simp; omega)),
      ptLt_mk (by simp; omega) (by simp; omega) (Or.inl (by simp; omega)),
      ptLt_mk (by simp; omega) (by simp; omega) (Or.inl (by simp; omega))⟩
  · right
    have h1 : y.1 < x.1 := hix ▸ hiy ▸ addCorner_fst_strictMono lam mu hcompat hgt
    have h2 : x.2 < y.2 := hix ▸ hiy ▸ addCorner_snd_strictAnti lam mu hcompat hgt
    exact ⟨ptLt_mk (by simp; omega) (by simp; omega) (Or.inr (by simp; omega)),
      ptLt_mk (by simp; omega) (by simp; omega) (Or.inr (by simp; omega)),
      ptLt_mk (by simp; omega) (by simp; omega) (Or.inr (by simp; omega)),
      ptLt_mk (by simp; omega) (by simp; omega) (Or.inr (by simp; omega))⟩

/-- Lemma A.1 (`lem:Jack Case 1`): for partitions `μ ⋖ ρ ≺ ν` and `μ ≺ λ ⊆ ν` with `λ ⊓ ρ = μ`
and `|ν / λ| = 2`, the Jack-limit probabilities of obtaining `ν` in partial growth diagrams I and
II are equal. -/
theorem jack_case1 {α : ℝ} (hα : 0 < α) {mu lam rho nu : YoungDiagram}
    (hmu_le : mu ≤ rho) (hmu_card : rho.card = mu.card + 1)
    (hnu_rho : nu.InterlacedBy rho) (hlam_mu : lam.InterlacedBy mu)
    (hlam_nu : lam ≤ nu) (hinf : lam ⊓ rho = mu) (hnu_card : nu.card = lam.card + 2) :
    jackCaseI α mu lam rho nu = jackCaseII α mu lam rho nu := by
  obtain ⟨x, y, hx_add, rfl, hx_add_lm, hsup_eq, hy_add, hnu_eq, hy_add_sr, hx_rem_sr,
    hxy, hdiff2⟩ :=
    case1_setup_corners hmu_le hmu_card hnu_rho hlam_mu hlam_nu hinf hnu_card
  set rho := mu.addCell x with hrho_def
  have hcompat_lr := isCompatiblePair_of_down hlam_mu (isVerticalStrip_addCell_self hx_add)
  have hsr_int : (lam ⊔ rho).InterlacedBy rho := (isCompatiblePair_iff_sup.mp hcompat_lr).2
  have hlam_add_x : lam.IsAddable x := by
    simpa [sup_eq_left.mpr hlam_mu.le] using (mem_addableCorners.mp hx_add_lm).isAddable
  have hIset : caseISet mu lam rho nu = {lam ⊔ rho} := by
    ext pi; rw [mem_caseISet, Finset.mem_singleton]
    refine ⟨fun ⟨h1, _⟩ => ?_, fun h => h ▸ ⟨?_, ?_⟩⟩
    · rw [hinf, Finset.sdiff_self, Finset.card_empty, mem_USet] at h1
      exact le_antisymm (cells_subset_iff.mp (Finset.sdiff_eq_empty_iff_subset.mp
        (Finset.card_eq_zero.mp h1.2.2))) (sup_le h1.1.le h1.2.1.le)
    · rw [hinf, Finset.sdiff_self, Finset.card_empty, mem_USet]
      exact ⟨(isCompatiblePair_iff_sup.mp hcompat_lr).1, hsr_int, by simp⟩
    · rw [inf_eq_right.mpr le_sup_right, Finset.sdiff_self, Finset.card_empty, zero_add,
        mem_USet, sup_eq_left.mpr le_sup_right]
      exact ⟨hnu_eq ▸ isVerticalStrip_addCell_self hy_add, hnu_rho,
        hnu_eq ▸ card_sdiff_addCell_self hy_add⟩
  have hI_val : jackCaseI α mu lam rho nu = jackFwdProb α (lam ⊔ rho) rho rho nu := by
    rw [jackCaseI_def, hIset, Finset.sum_singleton,
      show jackFwdProb α lam rho mu (lam ⊔ rho) = 1 from
        hinf ▸ jackFwdProb_eq_one_of_empty α hcompat_lr, one_mul]
  have hx_mem_II : lam ⊔ rho ∈ caseIISet mu lam rho nu := by
    rw [mem_caseIISet, inf_eq_right.mpr hlam_mu.le, Finset.sdiff_self, Finset.card_empty,
      zero_add, inf_eq_right.mpr le_sup_right, hrho_def, card_sdiff_addCell_self hx_add,
      mem_USet, sup_eq_left.mpr hlam_mu.le, mem_USet, sup_eq_left.mpr le_sup_right, hsup_eq]
    have hstrip := nuOfCorners_strips (isCompatiblePair_of_interlacedBy hlam_mu)
      (Finset.singleton_subset_iff.mpr hx_add_lm)
    rw [nuOfCorners_singleton hx_add_lm, sup_eq_left.mpr hlam_mu.le] at hstrip
    exact ⟨⟨hstrip.1, hstrip.2, card_sdiff_addCell_self hlam_add_x⟩,
      hsup_eq ▸ hnu_eq ▸ isVerticalStrip_addCell_self hy_add, hnu_rho,
      hsup_eq ▸ hnu_eq ▸ card_sdiff_addCell_self hy_add⟩
  have hII_sub : ∀ pi ∈ caseIISet mu lam rho nu,
      pi = lam ⊔ rho ∨ (y ∈ addableCorners lam mu ∧ pi = lam.addCell y) := by
    intro pi hpi; obtain ⟨h1, h2⟩ := mem_caseIISet.mp hpi
    rw [inf_eq_right.mpr hlam_mu.le, Finset.sdiff_self, Finset.card_empty, zero_add,
      mem_USet, sup_eq_left.mpr hlam_mu.le] at h1
    rw [mem_USet] at h2
    have hpi_card : pi.card = lam.card + 1 := by
      have h := Finset.card_sdiff_add_card_eq_card (cells_subset_iff.mpr h1.1.le)
      change (pi.cells \ lam.cells).card + lam.card = pi.card at h; omega
    obtain ⟨z, hz_add, rfl, _⟩ := exists_addCell_of_le_card_add_one h1.1.le hpi_card
    have hz_in : z ∈ nu.cells \ lam.cells :=
      Finset.mem_sdiff.mpr ⟨(mem_cells _).mpr (h2.1.le (mem_addCell_self lam z)),
        fun h => hz_add.notMem ((mem_cells _).mp h)⟩
    rw [hdiff2, Finset.mem_insert, Finset.mem_singleton] at hz_in
    rcases hz_in with rfl | rfl
    · exact Or.inl hsup_eq.symm
    · right; rw [mem_addableCorners, isAddableCorner_iff, sup_eq_left.mpr hlam_mu.le]
      exact ⟨⟨hz_add, h1.1, h1.2.1⟩, rfl⟩
  set M := nu.colLen 0 + 1
  have hM_rho : rho.colLen 0 ≤ M := le_trans (colLen_zero_le_of_le hnu_rho.le) (Nat.le_succ _)
  have hM_mu : mu.colLen 0 ≤ M := le_trans (colLen_zero_le_of_le hmu_le) hM_rho
  have hxM : x.1 < M := by
    have : x.1 < rho.colLen 0 := mem_iff_lt_colLen.mp
      (rho.up_left_mem le_rfl (Nat.zero_le x.2) (mem_addCell_self mu x))
    omega
  have hM_rowI := rowI_addCell (M := M) hx_add hxM
  have hM_rowO := rowO_addCell (M := M) hlam_add_x (by omega)
  have hI_form : jackFwdProb α (lam ⊔ rho) rho rho nu =
      (∏ p ∈ rowI rho M, (jackCoord α (ptLR y) - jackCoord α p)) /
      (∏ p ∈ (rowO (lam ⊔ rho) M).erase (ptLR y), (jackCoord α (ptLR y) - jackCoord α p)) := by
    rw [hnu_eq]; exact jackFwdProb_empty_singleton_rowSet hα hsr_int hy_add_sr hM_rho
  have hIIa_left : jackFwdProb α lam mu mu (lam ⊔ rho) =
      (∏ p ∈ rowI mu M, (jackCoord α (ptLR x) - jackCoord α p)) /
      (∏ p ∈ (rowO lam M).erase (ptLR x), (jackCoord α (ptLR x) - jackCoord α p)) := by
    rw [hsup_eq]; exact jackFwdProb_empty_singleton_rowSet hα hlam_mu hx_add_lm hM_mu
  have hIIa_right : jackFwdProb α (lam ⊔ rho) rho mu nu =
      ((∏ p ∈ (rowI rho M).erase (ptUL x), (jackCoord α (ptLR y) - jackCoord α p)) /
       (∏ p ∈ (rowO (lam ⊔ rho) M).erase (ptLR y), (jackCoord α (ptLR y) - jackCoord α p))) *
      ((∏ p ∈ (rowO (lam ⊔ rho) M).erase (ptLR y), (jackCoord α (ptLR x) - jackCoord α p)) /
       (∏ p ∈ (rowI rho M).erase (ptUL x), (jackCoord α (ptLR x) - jackCoord α p))) := by
    have h := jackFwdProb_singleton_singleton_rowSet hα hsr_int hx_rem_sr hy_add_sr hM_rho
    rwa [← hx_add.erase_addCell.symm, ← hnu_eq] at h
  have hIrho_er : (rowI rho M).erase (ptUL x) = (rowI mu M).erase (ptLR (x.1 + 1, x.2)) := by
    rw [hrho_def, hM_rowI.1, Finset.erase_insert hM_rowI.2.1]
  have hOsr_eq : rowO (lam ⊔ rho) M =
      insert (ptLR (x.1, x.2 + 1)) ((rowO lam M).erase (ptLR x)) := by
    rw [hsup_eq]; exact hM_rowO.1
  have hne_I0x : ∏ p ∈ (rowI mu M).erase (ptLR (x.1 + 1, x.2)),
      (jackCoord α (ptLR x) - jackCoord α p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp =>
      jackCoord_sub_ne_zero_of_mem_rowI_add hα hx_add_lm (Finset.mem_of_mem_erase hp)
  have hI_mu_x := (Finset.mul_prod_erase (rowI mu M)
    (fun p => jackCoord α (ptLR x) - jackCoord α p) hM_rowI.2.2).symm
  have hI_rho_y : ∏ p ∈ rowI rho M, (jackCoord α (ptLR y) - jackCoord α p) =
      (jackCoord α (ptLR y) - jackCoord α (ptUL x)) *
      ∏ p ∈ (rowI mu M).erase (ptLR (x.1 + 1, x.2)), (jackCoord α (ptLR y) - jackCoord α p) := by
    rw [hrho_def, hM_rowI.1, Finset.prod_insert hM_rowI.2.1]
  rcases case1_y_dichotomy hx_add_lm hlam_mu (hsup_eq ▸ hy_add_sr) hx_add with
    rfl | rfl | hy_add_lm
  · -- Case 2a: `y = x^N = (x.1 + 1, x.2)`
    have hynot : (x.1 + 1, x.2) ∉ addableCorners lam mu := fun h => by
      have hprev := (isAddableCorner_iff_rowLen.mp (mem_addableCorners.mp h)).2.2.2 x.1 rfl
      have := hx_add.snd_eq_rowLen; dsimp only at hprev; omega
    have hIIset : caseIISet mu lam rho nu = {lam ⊔ rho} := by
      ext pi; rw [Finset.mem_singleton]
      exact ⟨fun h => (hII_sub pi h).elim id fun ⟨hy', _⟩ => absurd hy' hynot, (· ▸ hx_mem_II)⟩
    rw [hI_val, jackCaseII_def, hIIset, Finset.sum_singleton, hI_form, hIIa_left, hIIa_right,
      hIrho_er]
    have hmem_y_O : ptLR (x.1 + 1, x.2) ∈ (rowO lam M).erase (ptLR x) := by
      have hylam : lam.rowLen (x.1 + 1) = x.2 := by
        have h := (isAddableCorner_iff_rowLen.mp (mem_addableCorners.mp hy_add_sr)).2.1
        rw [hsup_eq, hlam_add_x.rowLen_addCell, ite_eq_right_iff.mpr (fun _ => by omega)] at h
        exact h.symm
      exact Finset.mem_erase.mpr ⟨fun heq => by simp [ptLR_def] at heq,
        mem_rowO_iff.mpr ⟨x.1 + 1, by omega, by ext <;> simp [ptLR_def, hylam]⟩⟩
    have hO0_prod := (Finset.mul_prod_erase ((rowO lam M).erase (ptLR x))
      (fun p => jackCoord α (ptLR x) - jackCoord α p) hmem_y_O).symm
    have hOsr_er : (rowO (lam ⊔ rho) M).erase (ptLR (x.1 + 1, x.2)) =
        insert (ptLR (x.1, x.2 + 1))
          (((rowO lam M).erase (ptLR x)).erase (ptLR (x.1 + 1, x.2))) := by
      rw [hOsr_eq, Finset.erase_insert_of_ne (fun heq => by simp [ptLR_def] at heq)]
    have hOsr_prod_x : ∏ p ∈ (rowO (lam ⊔ rho) M).erase (ptLR (x.1 + 1, x.2)),
          (jackCoord α (ptLR x) - jackCoord α p) =
        (jackCoord α (ptLR x) - jackCoord α (ptLR (x.1, x.2 + 1))) *
        ∏ p ∈ ((rowO lam M).erase (ptLR x)).erase (ptLR (x.1 + 1, x.2)),
          (jackCoord α (ptLR x) - jackCoord α p) := by
      rw [hOsr_er, Finset.prod_insert (fun h => hM_rowO.2.1 (Finset.mem_of_mem_erase h))]
    have hne_O : ∏ p ∈ ((rowO lam M).erase (ptLR x)).erase (ptLR (x.1 + 1, x.2)),
        (jackCoord α (ptLR x) - jackCoord α p) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun p hp => jackCoord_sub_ne_zero_of_mem_rowO_add hα hx_add_lm
        (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp))
        (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hp))
    have hne_xN := jackCoord_sub_ne_zero_of_mem_rowI_add hα hx_add_lm hM_rowI.2.2
    have hne_den : ∏ p ∈ (rowO (lam ⊔ rho) M).erase (ptLR (x.1 + 1, x.2)),
        (jackCoord α (ptLR (x.1 + 1, x.2)) - jackCoord α p) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun p hp => jackCoord_sub_ne_zero_of_mem_rowO_add hα hy_add_sr
        (Finset.mem_of_mem_erase hp) (Finset.ne_of_mem_erase hp)
    rw [hI_rho_y, hI_mu_x, hO0_prod, hOsr_prod_x,
      show jackCoord α (ptLR (x.1 + 1, x.2)) - jackCoord α (ptUL x) =
        jackCoord α (ptLR x) - jackCoord α (ptLR (x.1, x.2 + 1)) by
        rw [jackCoord_ptLR_N, jackCoord_ptUL_eq_ptLR, jackCoord_ptLR_W]; ring]
    field_simp
  · -- Case 2b: `y = x^W = (x.1, x.2 + 1)`
    have hynot : (x.1, x.2 + 1) ∉ addableCorners lam mu := fun h => by
      have h2 := (isAddableCorner_iff_rowLen.mp (mem_addableCorners.mp h)).2.1
      have h1 := hlam_add_x.snd_eq_rowLen; dsimp only at h2; omega
    have hIIset : caseIISet mu lam rho nu = {lam ⊔ rho} := by
      ext pi; rw [Finset.mem_singleton]
      exact ⟨fun h => (hII_sub pi h).elim id fun ⟨hy', _⟩ => absurd hy' hynot, (· ▸ hx_mem_II)⟩
    rw [hI_val, jackCaseII_def, hIIset, Finset.sum_singleton, hI_form, hIIa_left, hIIa_right,
      hIrho_er]
    have hOsr_er : (rowO (lam ⊔ rho) M).erase (ptLR (x.1, x.2 + 1)) =
        (rowO lam M).erase (ptLR x) := by
      rw [hOsr_eq, Finset.erase_insert hM_rowO.2.1]
    have hne_O : ∏ p ∈ (rowO lam M).erase (ptLR x), (jackCoord α (ptLR x) - jackCoord α p) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun p hp => jackCoord_sub_ne_zero_of_mem_rowO_add hα hx_add_lm
        (Finset.mem_of_mem_erase hp) (Finset.ne_of_mem_erase hp)
    have hne_den : ∏ p ∈ (rowO lam M).erase (ptLR x),
        (jackCoord α (ptLR (x.1, x.2 + 1)) - jackCoord α p) ≠ 0 := by
      rw [← hOsr_er]
      exact Finset.prod_ne_zero_iff.mpr fun p hp =>
        jackCoord_sub_ne_zero_of_mem_rowO_add hα hy_add_sr
          (Finset.mem_of_mem_erase hp) (Finset.ne_of_mem_erase hp)
    rw [hOsr_er, hI_rho_y, hI_mu_x,
      show jackCoord α (ptLR (x.1, x.2 + 1)) - jackCoord α (ptUL x) =
        jackCoord α (ptLR x) - jackCoord α (ptLR (x.1 + 1, x.2)) by
        rw [jackCoord_ptLR_W, jackCoord_ptUL_eq_ptLR, jackCoord_ptLR_N]; ring]
    field_simp
  · -- Case 1: `y ∈ addableCorners lam mu` (`|{π : λ ⋖ π ⋖ ν}| = 2`)
    have hlam_add_y : lam.IsAddable y := by
      simpa [sup_eq_left.mpr hlam_mu.le] using (mem_addableCorners.mp hy_add_lm).isAddable
    set la2 := lam.addCell y with hla2_def
    have hla2_ne : la2 ≠ lam ⊔ rho := fun heq => hy_add.notMem (heq ▸ mem_addCell_self lam y)
    have hla2_inf : la2 ⊓ rho = mu := by
      ext d
      rw [mem_cells, mem_cells, mem_inf, hla2_def, hlam_add_y.mem_addCell_iff, hrho_def,
        hx_add.mem_addCell_iff]
      refine ⟨fun ⟨h1, h2⟩ => ?_, fun hd => ⟨Or.inl (hlam_mu.le hd), Or.inl hd⟩⟩
      rcases h1 with hd1 | rfl
      · exact h2.elim id fun hdx =>
          absurd (hinf ▸ mem_inf.mpr ⟨hdx ▸ hd1, mem_addCell_self mu x⟩) hx_add.notMem
      · exact h2.elim id (fun heq => absurd heq.symm hxy)
    have hla2_sup : la2 ⊔ rho = nu := by
      ext d
      rw [mem_cells, mem_cells, YoungDiagram.mem_sup, hla2_def, hlam_add_y.mem_addCell_iff,
        hrho_def, hx_add.mem_addCell_iff, hnu_eq, hy_add.mem_addCell_iff, hsup_eq,
        hlam_add_x.mem_addCell_iff]
      exact ⟨fun h => h.elim (fun h1 => h1.elim (fun hd => Or.inl (Or.inl hd)) Or.inr)
          (fun h2 => h2.elim (fun hd => Or.inl (Or.inl (hlam_mu.le hd)))
            (fun he => Or.inl (Or.inr he))),
        fun h => h.elim (fun h1 => h1.elim (fun hd => Or.inl (Or.inl hd))
            (fun he => Or.inr (Or.inr he))) (fun he => Or.inl (Or.inr he))⟩
    have hstrip_y := nuOfCorners_strips (isCompatiblePair_of_interlacedBy hlam_mu)
      (Finset.singleton_subset_iff.mpr hy_add_lm)
    rw [nuOfCorners_singleton hy_add_lm, sup_eq_left.mpr hlam_mu.le] at hstrip_y
    have hcompat2 := isCompatiblePair_of_down hstrip_y.2 (isVerticalStrip_addCell_self hx_add)
    have hla2_mem_II : la2 ∈ caseIISet mu lam rho nu := by
      rw [mem_caseIISet, inf_eq_right.mpr hlam_mu.le, Finset.sdiff_self, Finset.card_empty,
        zero_add, hla2_inf, Finset.sdiff_self, Finset.card_empty, mem_USet,
        sup_eq_left.mpr hlam_mu.le, hla2_def, mem_USet, ← hla2_sup, Finset.sdiff_self,
        Finset.card_empty]
      exact ⟨⟨hstrip_y.1, hstrip_y.2, card_sdiff_addCell_self hlam_add_y⟩,
        (isCompatiblePair_iff_sup.mp hcompat2).1, (isCompatiblePair_iff_sup.mp hcompat2).2, rfl⟩
    have hIIset : caseIISet mu lam rho nu = {lam ⊔ rho, la2} := by
      ext pi; simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h => (hII_sub pi h).elim Or.inl fun ⟨_, heq⟩ => Or.inr heq,
        fun h => h.elim (· ▸ hx_mem_II) (· ▸ hla2_mem_II)⟩
    have hIIb_right : jackFwdProb α la2 rho mu nu = 1 := by
      rw [← hla2_inf, ← hla2_sup]; exact jackFwdProb_eq_one_of_empty α hcompat2
    rw [hI_val, jackCaseII_def, hIIset, Finset.sum_pair hla2_ne.symm, hIIb_right, mul_one,
      hI_form, hIIa_left, hIIa_right, hla2_def,
      jackFwdProb_empty_singleton_rowSet hα hlam_mu hy_add_lm hM_mu, hIrho_er]
    have h4 := ptLt_addableCorners_four hx_add_lm hy_add_lm hxy
    have hpt_ne : ptLR y ≠ ptLR x := fun h => hxy (ptLR_injective h).symm
    have hpt_y_ne_xW : ptLR y ≠ ptLR (x.1, x.2 + 1) := fun h =>
      h4.elim (fun hl => ((ptLt_def _ _).mp hl.2.2.1).2.2 h.symm)
        (fun hr => ((ptLt_def _ _).mp hr.2.2.1).2.2 h)
    have hmem_y_O : ptLR y ∈ rowO lam M := by
      have hyM : y.1 < M + 1 := by
        have : y.1 < nu.colLen 0 := mem_iff_lt_colLen.mp
          (nu.up_left_mem le_rfl (Nat.zero_le y.2) (hnu_eq ▸ mem_addCell_self _ y))
        omega
      exact mem_rowO_iff.mpr ⟨y.1, hyM, by ext <;> simp [ptLR_def, hlam_add_y.snd_eq_rowLen]⟩
    set O0'' := ((rowO lam M).erase (ptLR x)).erase (ptLR y)
    have hO0_x : (rowO lam M).erase (ptLR x) = insert (ptLR y) O0'' :=
      (Finset.insert_erase (Finset.mem_erase.mpr ⟨hpt_ne, hmem_y_O⟩)).symm
    have hO0_y : (rowO lam M).erase (ptLR y) = insert (ptLR x) O0'' := by
      have hcomm : ((rowO lam M).erase (ptLR y)).erase (ptLR x) = O0'' := Finset.erase_right_comm
      rw [← hcomm, Finset.insert_erase (Finset.mem_erase.mpr ⟨hpt_ne.symm, hM_rowO.2.2⟩)]
    have hOsr_er : (rowO (lam ⊔ rho) M).erase (ptLR y) = insert (ptLR (x.1, x.2 + 1)) O0'' := by
      rw [hOsr_eq, Finset.erase_insert_of_ne hpt_y_ne_xW.symm]
    have hxW_not : ptLR (x.1, x.2 + 1) ∉ O0'' := fun h => hM_rowO.2.1 (Finset.mem_of_mem_erase h)
    have hy_not : ptLR y ∉ O0'' := Finset.notMem_erase _ _
    have hx_not : ptLR x ∉ O0'' := fun h => (Finset.notMem_erase _ _) (Finset.mem_of_mem_erase h)
    have hI_mu_y := (Finset.mul_prod_erase (rowI mu M)
      (fun p => jackCoord α (ptLR y) - jackCoord α p) hM_rowI.2.2).symm
    have hne_O0x : ∏ p ∈ O0'', (jackCoord α (ptLR x) - jackCoord α p) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun p hp => jackCoord_sub_ne_zero_of_mem_rowO_add hα hx_add_lm
        (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp))
        (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hp))
    have hne_O0y : ∏ p ∈ O0'', (jackCoord α (ptLR y) - jackCoord α p) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun p hp => jackCoord_sub_ne_zero_of_mem_rowO_add hα hy_add_lm
        (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp)) (Finset.ne_of_mem_erase hp)
    have hne_yx : jackCoord α (ptLR y) - jackCoord α (ptLR x) ≠ 0 :=
      h4.elim (fun h => jackCoord_sub_ne_zero_of_ptLt_symm hα h.1)
        (fun h => jackCoord_sub_ne_zero_of_ptLt hα h.1)
    have hne_xy : jackCoord α (ptLR x) - jackCoord α (ptLR y) ≠ 0 := by
      rw [← neg_sub]; exact neg_ne_zero.mpr hne_yx
    have hne_yxW : jackCoord α (ptLR y) - jackCoord α (ptLR (x.1, x.2 + 1)) ≠ 0 :=
      h4.elim (fun h => jackCoord_sub_ne_zero_of_ptLt_symm hα h.2.2.1)
        (fun h => jackCoord_sub_ne_zero_of_ptLt hα h.2.2.1)
    rw [hI_rho_y, hI_mu_x, hI_mu_y, hOsr_er, Finset.prod_insert hxW_not, Finset.prod_insert hxW_not,
      hO0_x, Finset.prod_insert hy_not, hO0_y, Finset.prod_insert hx_not]
    rw [jackCoord_ptLR_W] at hne_yxW
    rw [jackCoord_ptUL_eq_ptLR, jackCoord_ptLR_N, jackCoord_ptLR_W]
    field_simp; ring

end Papers.arxiv_2403_16243
