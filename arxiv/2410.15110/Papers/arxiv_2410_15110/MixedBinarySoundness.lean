module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gioni Mexi, Felipe Serrano, Timo Berthold,
   Ambros Gleixner, Jakob Nordström, "Cut-based Conflict Analysis in Mixed Integer
   Programming", arXiv:2410.15110 (v2), https://arxiv.org/abs/2410.15110. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_15110.MixedBinaryAlgorithm
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# End-to-End Soundness of Mixed-Binary Reduction (Algorithm 3)

This module proves end-to-end soundness of Algorithm 3 (`\label{algo:ReduceMixed}`) from Section 6
(`chapters/mixedbinary.tex`) of `arXiv:2410.15110v2`:

- Hybrid-state propagation invariants across `reduceMixedContSteps`
  (`weakenCont_preserves_propagates`, `contReasonPreds_nonempty_of_nonRelaxable`,
  `reduceMixedContSteps_propagates`).
- End-to-end mixed-binary reduction (`reduceMixedBinary`, `reduceMixedBinary_def`,
  `reduceMixedBinary_sound`), proving without finite-continuous-bound or one-sided-tightening
  assumptions that eliminating non-relaxable continuous variables, weakening residual continuous
  variables, and applying binary reduction on non-tight steps returns either an early conflict
  infeasible in `ρHatPre` or a valid pure-binary constraint resolving any conflict into an
  inequality infeasible in `ρHatPre`.

See `MixedBinaryWitnesses.lean` and `Errata.lean` for concrete instantiations of
`reduceMixedBinary_sound` on Example 2/3, half-infinite continuous bounds, and Erratum 3.

## Main declarations

- `Papers.«arxiv-2410.15110».reduceMixedBinary`,
  `Papers.«arxiv-2410.15110».reduceMixedBinary_def`,
  `Papers.«arxiv-2410.15110».reduceMixedBinary_sound`.

## Source correspondence

Compiled source in `chapters/mixedbinary.tex`
(`arXiv:2410.15110v2`):

- `\label{algo:ReduceMixed}` (lines 131–173): `reduceMixedBinary`, `reduceMixedBinary_sound`.

## Formalization notes

See `MixedBinaryAlgorithm.lean`, `Errata.lean`, and `README.md#formalization-notes` for the
loop-exit guard discrepancy
(`weakenCont` repair) and the two-sided continuous bound-tightening selection discrepancy
(`contReasonPreds` opposite-sign filter) in Algorithm 3.
-/

public section

namespace Papers.arxiv_2410_15110

open scoped Matrix
open BoxProjection Optimization

private lemma ereal_coe_finset_sum {α : Type*} (s : Finset α) (f : α → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, ((f i : ℝ) : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih => rw [Finset.sum_insert ha, EReal.coe_add, ih, Finset.sum_insert ha]

private lemma sum_ereal_ne_bot {α : Type*} (s : Finset α) {f : α → EReal}
    (hf : ∀ i ∈ s, f i ≠ ⊥) : ∑ i ∈ s, f i ≠ ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha]
    have hfa := hf a (Finset.mem_insert_self a t)
    have hft := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    generalize f a = x at hfa ⊢; generalize (∑ i ∈ t, f i) = y at hft ⊢
    induction x using EReal.rec with
    | bot => exact False.elim (hfa rfl)
    | coe _ =>
      induction y using EReal.rec with
      | bot => exact False.elim (hft rfl)
      | coe _ => rw [← EReal.coe_add]; exact EReal.coe_ne_bot _
      | top => rw [EReal.coe_add_top]; exact top_ne_bot
    | top => rw [EReal.top_add_of_ne_bot hft]; exact top_ne_bot

private lemma term_ne_top_of_sum_ne_top {α : Type*} {s : Finset α} {f : α → EReal}
    (hnb : ∀ i ∈ s, f i ≠ ⊥) (hsum : ∑ i ∈ s, f i ≠ ⊤) {j : α} (hj : j ∈ s) : f j ≠ ⊤ := by
  classical
  intro htop; refine hsum ?_; rw [← Finset.add_sum_erase s f hj, htop]
  exact EReal.top_add_of_ne_bot (sum_ereal_ne_bot _ fun k hk ↦ hnb k (Finset.mem_of_mem_erase hk))

private lemma sum_ereal_toReal_eq {α : Type*} {s : Finset α} {f : α → EReal}
    (hnb : ∀ i ∈ s, f i ≠ ⊥) (hnt : ∑ i ∈ s, f i ≠ ⊤) :
    (∑ i ∈ s, f i).toReal = ∑ i ∈ s, (f i).toReal := by
  have hE : ∑ i ∈ s, f i = ((∑ i ∈ s, (f i).toReal : ℝ) : EReal) := by
    rw [ereal_coe_finset_sum]
    exact Finset.sum_congr rfl fun j hj ↦
      (EReal.coe_toReal (term_ne_top_of_sum_ne_top hnb hnt hj) (hnb j hj)).symm
  rw [hE, EReal.toReal_coe]

private lemma resMaxAct_ne_bot {n : Type*} [Fintype n] (C : LinearConstraint n)
    {ρ : NodeState n} (hbox : IsExtendedBox ρ.ℓ ρ.u) (r : n) :
    resMaxAct C ρ r ≠ ⊥ := by
  classical
  rw [resMaxAct_eq_sum_erase]
  exact sum_ereal_ne_bot _ fun j _ ↦
    let ⟨hlu, hl, hu⟩ := isExtendedBox_iff.mp hbox j; termMaxAct_ne_bot _ hlu hl hu

private noncomputable def hybridState {n : Type*} (I : Set n) (ρBin ρCont : NodeState n) :
    NodeState n where
  ℓ := by classical exact fun j ↦ if j ∈ I then ρBin.ℓ j else ρCont.ℓ j
  u := by classical exact fun j ↦ if j ∈ I then ρBin.u j else ρCont.u j

private lemma hybridState_ℓ_of_mem {n : Type*} {I : Set n} (ρBin ρCont : NodeState n) {j : n}
    (hj : j ∈ I) : (hybridState I ρBin ρCont).ℓ j = ρBin.ℓ j := by
  classical simp [hybridState, hj]

private lemma hybridState_ℓ_of_notMem {n : Type*} {I : Set n} (ρBin ρCont : NodeState n) {j : n}
    (hj : j ∉ I) : (hybridState I ρBin ρCont).ℓ j = ρCont.ℓ j := by
  classical simp [hybridState, hj]

private lemma hybridState_u_of_mem {n : Type*} {I : Set n} (ρBin ρCont : NodeState n) {j : n}
    (hj : j ∈ I) : (hybridState I ρBin ρCont).u j = ρBin.u j := by
  classical simp [hybridState, hj]

private lemma hybridState_u_of_notMem {n : Type*} {I : Set n} (ρBin ρCont : NodeState n) {j : n}
    (hj : j ∉ I) : (hybridState I ρBin ρCont).u j = ρCont.u j := by
  classical simp [hybridState, hj]

private lemma hybridState_eq_of_cont_eq {n : Type*} {I : Set n} {ρ₁ ρ₂ : NodeState n}
    (hcont : ∀ j ∉ I, ρ₂.ℓ j = ρ₁.ℓ j ∧ ρ₂.u j = ρ₁.u j) :
    (hybridState I ρ₁ ρ₂).ℓ = ρ₁.ℓ ∧ (hybridState I ρ₁ ρ₂).u = ρ₁.u := by
  classical
  constructor <;> funext j <;> by_cases hj : j ∈ I
  · simp [hybridState, hj]
  · simp [hybridState, hj, (hcont j hj).1]
  · simp [hybridState, hj]
  · simp [hybridState, hj, (hcont j hj).2]

private lemma hybridState_isExtendedBox {n : Type*} {I : Set n} {ρBin ρCont : NodeState n}
    (h1 : IsExtendedBox ρBin.ℓ ρBin.u) (h2 : IsExtendedBox ρCont.ℓ ρCont.u) :
    IsExtendedBox (hybridState I ρBin ρCont).ℓ (hybridState I ρBin ρCont).u := by
  classical
  rw [isExtendedBox_iff]; intro j
  by_cases hj : j ∈ I
  · simpa [hybridState, hj] using isExtendedBox_iff.mp h1 j
  · simpa [hybridState, hj] using isExtendedBox_iff.mp h2 j

private lemma hybridState_tightens_bin {n : Type*} {I : Set n} {ρBin ρCont : NodeState n}
    (h : ρCont.Tightens ρBin) : (hybridState I ρBin ρCont).Tightens ρBin := by
  classical
  rw [NodeState.tightens_iff]; constructor <;> intro j
  · by_cases hj : j ∈ I <;> simp [hybridState, hj, (NodeState.tightens_iff.mp h).1 j]
  · by_cases hj : j ∈ I <;> simp [hybridState, hj, (NodeState.tightens_iff.mp h).2 j]

private lemma cont_tightens_hybridState {n : Type*} {I : Set n} {ρBin ρCont : NodeState n}
    (h : ρCont.Tightens ρBin) : ρCont.Tightens (hybridState I ρBin ρCont) := by
  classical
  rw [NodeState.tightens_iff]; constructor <;> intro j
  · by_cases hj : j ∈ I <;> simp [hybridState, hj, (NodeState.tightens_iff.mp h).1 j]
  · by_cases hj : j ∈ I <;> simp [hybridState, hj, (NodeState.tightens_iff.mp h).2 j]

private lemma isInfeasible_of_tightens {n : Type*} [Fintype n] {C : LinearConstraint n}
    {ρ₁ ρ₂ : NodeState n} (h : ρ₁.Tightens ρ₂) (hbox₂ : IsExtendedBox ρ₂.ℓ ρ₂.u)
    (hinf : IsInfeasible C ρ₁) : IsInfeasible C ρ₂ := by
  rw [isInfeasible_iff] at hinf ⊢
  exact lt_of_le_of_lt (maxAct_anti C h hbox₂) hinf

private lemma propagatesStep_congr_bounds {n : Type*} [Fintype n] {I : Set n}
    {C : LinearConstraint n} {ρ₁ ρ₁' ρ₂ ρ₂' : NodeState n} {r : n}
    (h1ℓ : ρ₁'.ℓ = ρ₁.ℓ) (h1u : ρ₁'.u = ρ₁.u) (h2ℓ : ρ₂'.ℓ = ρ₂.ℓ) (h2u : ρ₂'.u = ρ₂.u)
    (hprop : PropagatesStep I C ρ₁ ρ₂ r) : PropagatesStep I C ρ₁' ρ₂' r := by
  rcases propagatesStep_iff.mp hprop with ⟨hbox1, hbox2, hfeas, hres, hother, hdir⟩
  have hrm : resMaxAct C ρ₁' r = resMaxAct C ρ₁ r := by simp [resMaxAct_def, h1ℓ, h1u]
  have hm : maxAct C ρ₁' = maxAct C ρ₁ := by simp [maxAct_def, h1ℓ, h1u]
  have hpb : propBound C ρ₁' r = propBound C ρ₁ r := by simp [propBound_def, hrm]
  have hdl : deducedLower I C ρ₁' r = deducedLower I C ρ₁ r := by
    by_cases hr : r ∈ I <;> simp [hr, deducedLower_of_mem, deducedLower_of_notMem, hpb]
  have hdu : deducedUpper I C ρ₁' r = deducedUpper I C ρ₁ r := by
    by_cases hr : r ∈ I <;> simp [hr, deducedUpper_of_mem, deducedUpper_of_notMem, hpb]
  refine propagatesStep_iff.mpr ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [h1ℓ, h1u] using hbox1
  · simpa [h2ℓ, h2u] using hbox2
  · rw [isFeasible_iff, hm]; exact isFeasible_iff.mp hfeas
  · rw [hrm]; exact hres
  · intro j hj; simpa [h1ℓ, h1u, h2ℓ, h2u] using hother j hj
  · rcases hdir with ⟨ha, hlt, hℓ, hu⟩ | ⟨ha, hlt, hu, hℓ⟩
    · refine Or.inl ⟨ha, ?_, ?_, ?_⟩
      · rw [hdl]; simpa [h1ℓ] using hlt
      · rw [hdl]; simpa [h2ℓ] using hℓ
      · simpa [h1u, h2u] using hu
    · refine Or.inr ⟨ha, ?_, ?_, ?_⟩
      · rw [hdu]; simpa [h1u] using hlt
      · rw [hdu]; simpa [h2u] using hu
      · simpa [h1ℓ, h2ℓ] using hℓ

private lemma rem_infeasible_of_sign_change_pos {n : Type*} [Fintype n] {I : Set n}
    {C_reason C_cont : LinearConstraint n} {ℓG uG : n → EReal}
    {ρ₁Pre ρ₁Post ρ₂Pre : NodeState n} {c r : n} (hcI : c ∉ I) (hcr : c ≠ r)
    (hpropCont : PropagatesStep I C_cont ρ₁Pre ρ₁Post c) (htight : ρ₁Post.Tightens ρ₂Pre)
    (hbox₂ : IsExtendedBox ρ₂Pre.ℓ ρ₂Pre.u) (hnr : IsNonRelaxable C_reason ℓG uG ρ₂Pre c)
    (hactive : (C_reason.a c < 0 → ρ₂Pre.ℓ c = ρ₁Post.ℓ c ∧ 0 < C_cont.a c) ∧
      (0 < C_reason.a c → ρ₂Pre.u c = ρ₁Post.u c ∧ C_cont.a c < 0))
    (hres₂ : resMaxAct C_reason ρ₂Pre r < ⊤)
    (ha_pos : 0 < C_reason.a r) (hℓ₂ : ρ₂Pre.ℓ r = 0) (hu₂ : 0 ≤ ρ₂Pre.u r)
    (hpb_pos : 0 < propBound C_reason ρ₂Pre r) (hagg_np : (resolve C_reason C_cont c).a r ≤ 0) :
    IsInfeasible (resolve C_reason C_cont c) ρ₂Pre := by
  classical
  have hrem := remove_continuous_var_from_reason hcI hcr hpropCont htight hbox₂ hnr hactive hres₂
  rw [isInfeasible_iff_forall_not_satisfies hbox₂]
  intro x hx hsat
  let C_agg := resolve C_reason C_cont c
  let x₀ : n → ℝ := Function.update x r 0
  have hx₀ : x₀ ∈ ρ₂Pre.localBox := by
    rw [NodeState.mem_localBox_iff]; intro j
    by_cases hj : j = r
    · subst hj; simp only [x₀, Function.update_self, EReal.coe_zero, hℓ₂, le_rfl, hu₂, and_self]
    · simp only [x₀, Function.update_of_ne hj]; exact (NodeState.mem_localBox_iff.mp hx) j
  have hsum_eq : ∑ j ∈ Finset.univ.erase r, C_agg.a j * x j ≤
      (resMaxAct C_agg ρ₂Pre r).toReal := by
    have hcoe := (EReal.coe_toReal (ne_of_lt hrem.1)
      (resMaxAct_ne_bot C_agg hbox₂ r)).symm
    have hle : ((∑ j ∈ Finset.univ.erase r, C_agg.a j * x j : ℝ) : EReal) ≤
        resMaxAct C_agg ρ₂Pre r := by
      rw [ereal_coe_finset_sum, resMaxAct_eq_sum_erase]
      exact Finset.sum_le_sum fun j _ ↦ coe_mul_le_termMaxAct (C_agg.a j)
        (mem_extendedScalarInterval_iff.mpr ((NodeState.mem_localBox_iff.mp hx) j))
    exact EReal.coe_le_coe_iff.mp (hcoe ▸ hle)
  have hdot : C_agg.a ⬝ᵥ x =
      C_agg.a r * x r + ∑ j ∈ Finset.univ.erase r, C_agg.a j * x j := by
    rw [dotProduct, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)]
  have hxr_nn : 0 ≤ x r := EReal.coe_le_coe_iff.mp
    (by rw [EReal.coe_zero, ← hℓ₂]; exact ((NodeState.mem_localBox_iff.mp hx) r).1)
  have hx₀_ineq : C_agg.rhs - (resMaxAct C_agg ρ₂Pre r).toReal ≤ C_agg.a r * x₀ r := by
    simp only [x₀, Function.update_self, mul_zero]
    have h1 := LinearConstraint.satisfies_iff.mp hsat
    have h2 : C_agg.a r * x r ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hagg_np hxr_nn
    linarith
  have hcontra := hrem.2 x₀ hx₀ hx₀_ineq
  simp only [x₀, Function.update_self, mul_zero] at hcontra
  have hpos_num := (div_pos_iff_of_pos_right ha_pos).mp (propBound_def C_reason ρ₂Pre r ▸ hpb_pos)
  linarith

private lemma rem_infeasible_of_sign_change_neg {n : Type*} [Fintype n] {I : Set n}
    {C_reason C_cont : LinearConstraint n} {ℓG uG : n → EReal}
    {ρ₁Pre ρ₁Post ρ₂Pre : NodeState n} {c r : n} (hcI : c ∉ I) (hcr : c ≠ r)
    (hpropCont : PropagatesStep I C_cont ρ₁Pre ρ₁Post c) (htight : ρ₁Post.Tightens ρ₂Pre)
    (hbox₂ : IsExtendedBox ρ₂Pre.ℓ ρ₂Pre.u) (hnr : IsNonRelaxable C_reason ℓG uG ρ₂Pre c)
    (hactive : (C_reason.a c < 0 → ρ₂Pre.ℓ c = ρ₁Post.ℓ c ∧ 0 < C_cont.a c) ∧
      (0 < C_reason.a c → ρ₂Pre.u c = ρ₁Post.u c ∧ C_cont.a c < 0))
    (hres₂ : resMaxAct C_reason ρ₂Pre r < ⊤)
    (ha_neg : C_reason.a r < 0) (hℓ₂ : ρ₂Pre.ℓ r ≤ 1) (hu₂ : ρ₂Pre.u r = 1)
    (hpb_lt : propBound C_reason ρ₂Pre r < 1) (hagg_nn : 0 ≤ (resolve C_reason C_cont c).a r) :
    IsInfeasible (resolve C_reason C_cont c) ρ₂Pre := by
  classical
  have hrem := remove_continuous_var_from_reason hcI hcr hpropCont htight hbox₂ hnr hactive hres₂
  rw [isInfeasible_iff_forall_not_satisfies hbox₂]
  intro x hx hsat
  let C_agg := resolve C_reason C_cont c
  let x₁ : n → ℝ := Function.update x r 1
  have hx₁ : x₁ ∈ ρ₂Pre.localBox := by
    rw [NodeState.mem_localBox_iff]; intro j
    by_cases hj : j = r
    · subst hj; simp only [x₁, Function.update_self, EReal.coe_one, hℓ₂, hu₂, le_rfl, and_self]
    · simp only [x₁, Function.update_of_ne hj]; exact (NodeState.mem_localBox_iff.mp hx) j
  have hsum_eq : ∑ j ∈ Finset.univ.erase r, C_agg.a j * x j ≤
      (resMaxAct C_agg ρ₂Pre r).toReal := by
    have hcoe := (EReal.coe_toReal (ne_of_lt hrem.1)
      (resMaxAct_ne_bot C_agg hbox₂ r)).symm
    have hle : ((∑ j ∈ Finset.univ.erase r, C_agg.a j * x j : ℝ) : EReal) ≤
        resMaxAct C_agg ρ₂Pre r := by
      rw [ereal_coe_finset_sum, resMaxAct_eq_sum_erase]
      exact Finset.sum_le_sum fun j _ ↦ coe_mul_le_termMaxAct (C_agg.a j)
        (mem_extendedScalarInterval_iff.mpr ((NodeState.mem_localBox_iff.mp hx) j))
    exact EReal.coe_le_coe_iff.mp (hcoe ▸ hle)
  have hdot : C_agg.a ⬝ᵥ x =
      C_agg.a r * x r + ∑ j ∈ Finset.univ.erase r, C_agg.a j * x j := by
    rw [dotProduct, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)]
  have hxr_le : x r ≤ 1 := EReal.coe_le_coe_iff.mp
    (by rw [EReal.coe_one, ← hu₂]; exact ((NodeState.mem_localBox_iff.mp hx) r).2)
  have hx₁_ineq : C_agg.rhs - (resMaxAct C_agg ρ₂Pre r).toReal ≤ C_agg.a r * x₁ r := by
    simp only [x₁, Function.update_self, mul_one]
    have h1 := LinearConstraint.satisfies_iff.mp hsat
    have h2 : C_agg.a r * x r ≤ C_agg.a r := by nlinarith
    linarith
  have hcontra := hrem.2 x₁ hx₁ hx₁_ineq
  simp only [x₁, Function.update_self, mul_one] at hcontra
  have hlt_num : C_reason.a r < C_reason.rhs - (resMaxAct C_reason ρ₂Pre r).toReal := by
    have hpb' := (div_lt_iff_of_neg ha_neg).mp (propBound_def C_reason ρ₂Pre r ▸ hpb_lt)
    simpa only [one_mul] using hpb'
  linarith

private lemma binary_prop_endpoints {n : Type*} [Fintype n] {I : Set n}
    {C : LinearConstraint n} {ρHatPre ρHatPost : NodeState n} {r : n}
    (hr : r ∈ I)
    (hbdsI : ∀ j ∈ I, (ρHatPre.ℓ j = 0 ∨ ρHatPre.ℓ j = 1) ∧ (ρHatPre.u j = 0 ∨ ρHatPre.u j = 1))
    (hProp0 : PropagatesStep I C ρHatPre ρHatPost r) :
    (ρHatPre.ℓ r = 0 ∧ ρHatPre.u r = 1) ∧
    ((0 < C.a r ∧ ρHatPost.ℓ r = 1 ∧ ρHatPost.u r = 1 ∧ 0 < propBound C ρHatPre r) ∨
     (C.a r < 0 ∧ ρHatPost.ℓ r = 0 ∧ ρHatPost.u r = 0 ∧ propBound C ρHatPre r < 1)) := by
  rcases propagatesStep_iff.mp hProp0 with ⟨hboxPre, hboxPost, _, _, _, hdir⟩
  have hlu_pre := (isExtendedBox_iff.mp hboxPre r).1
  have hlu_post := (isExtendedBox_iff.mp hboxPost r).1
  rcases hbdsI r hr with ⟨hℓ0 | hℓ1, hu0 | hu1⟩
  · rcases hdir with ⟨ha, hlt, hℓp, hup⟩ | ⟨ha, hlt, hup, hℓp⟩
    · exfalso
      have hpb_gt : 0 < propBound C ρHatPre r := by
        rw [deducedLower_of_mem _ _ hr, hℓ0] at hlt
        have h0z : (0 : ℤ) < ⌈propBound C ρHatPre r⌉ := by
          exact_mod_cast EReal.coe_lt_coe_iff.mp hlt
        simpa using Int.lt_ceil.mp h0z
      rw [hℓp, hup, hu0, deducedLower_of_mem _ _ hr] at hlu_post
      have hz : ⌈propBound C ρHatPre r⌉ ≤ 0 := by exact_mod_cast EReal.coe_le_coe_iff.mp hlu_post
      exact not_lt_of_ge (by exact_mod_cast Int.ceil_le.mp hz) hpb_gt
    · exfalso
      rw [deducedUpper_of_mem _ _ hr, hu0] at hlt
      rw [hℓp, hℓ0, hup, deducedUpper_of_mem _ _ hr] at hlu_post
      exact absurd (lt_of_le_of_lt hlu_post hlt) (lt_irrefl _)
  · rcases hdir with ⟨ha, hlt, hℓp, hup⟩ | ⟨ha, hlt, hup, hℓp⟩
    · have hpb_gt : 0 < propBound C ρHatPre r := by
        rw [deducedLower_of_mem _ _ hr, hℓ0] at hlt
        have h0z : (0 : ℤ) < ⌈propBound C ρHatPre r⌉ := by
          exact_mod_cast EReal.coe_lt_coe_iff.mp hlt
        simpa using Int.lt_ceil.mp h0z
      rw [hup, hu1] at hlu_post
      have hceil_le : ⌈propBound C ρHatPre r⌉ ≤ 1 := by
        rw [hℓp, deducedLower_of_mem _ _ hr, ← EReal.coe_one, EReal.coe_le_coe_iff] at hlu_post
        exact_mod_cast hlu_post
      have hceil_lt : 0 < ⌈propBound C ρHatPre r⌉ := Int.lt_ceil.mpr (by exact_mod_cast hpb_gt)
      have hceil_eq : ⌈propBound C ρHatPre r⌉ = 1 := by omega
      rw [deducedLower_of_mem _ _ hr, hceil_eq, Int.cast_one, EReal.coe_one] at hℓp
      exact ⟨⟨hℓ0, hu1⟩, Or.inl ⟨ha, hℓp, hup.trans hu1, hpb_gt⟩⟩
    · have hpb_lt : propBound C ρHatPre r < 1 := by
        rw [deducedUpper_of_mem _ _ hr, hu1] at hlt
        have hz1 : ⌊propBound C ρHatPre r⌋ < 1 := by exact_mod_cast EReal.coe_lt_coe_iff.mp hlt
        simpa using Int.floor_lt.mp hz1
      rw [hℓp, hℓ0, hup, deducedUpper_of_mem _ _ hr] at hlu_post
      have hfl_ge : 0 ≤ ⌊propBound C ρHatPre r⌋ := by
        exact_mod_cast EReal.coe_le_coe_iff.mp hlu_post
      have hfl_le : ⌊propBound C ρHatPre r⌋ ≤ 0 := Int.floor_le_iff.mpr (by norm_num; exact hpb_lt)
      have hfl_eq : ⌊propBound C ρHatPre r⌋ = 0 := le_antisymm hfl_le hfl_ge
      rw [deducedUpper_of_mem _ _ hr, hfl_eq, Int.cast_zero, EReal.coe_zero] at hup
      exact ⟨⟨hℓ0, hu1⟩, Or.inr ⟨ha, hℓp.trans hℓ0, hup, hpb_lt⟩⟩
  · exfalso; rw [hℓ1, hu0] at hlu_pre
    exact absurd hlu_pre (not_le_of_gt (by norm_num : (0 : EReal) < 1))
  · rcases hdir with ⟨ha, hlt, hℓp, hup⟩ | ⟨ha, hlt, hup, hℓp⟩
    · exfalso; rw [hℓp, hup, hu1, deducedLower_of_mem _ _ hr] at hlu_post
      rw [deducedLower_of_mem _ _ hr, hℓ1] at hlt
      exact absurd (lt_of_lt_of_le hlt hlu_post) (lt_irrefl _)
    · exfalso; rw [hℓp, hℓ1, hup, deducedUpper_of_mem _ _ hr] at hlu_post
      rw [deducedUpper_of_mem _ _ hr, hu1] at hlt
      exact absurd (lt_of_le_of_lt hlu_post hlt) (lt_irrefl _)

private lemma binary_prop_of_pb_pos {n : Type*} [Fintype n] {I : Set n}
    {C : LinearConstraint n} {ρPre ρPost : NodeState n} {r : n}
    (hr : r ∈ I) (hboxPre : IsExtendedBox ρPre.ℓ ρPre.u) (hboxPost : IsExtendedBox ρPost.ℓ ρPost.u)
    (hfeas : IsFeasible C ρPre) (hres : resMaxAct C ρPre r < ⊤)
    (hother : ∀ j ≠ r, ρPost.ℓ j = ρPre.ℓ j ∧ ρPost.u j = ρPre.u j)
    (hℓPre : ρPre.ℓ r = 0) (huPre : ρPre.u r = 1)
    (hℓPost : ρPost.ℓ r = 1) (huPost : ρPost.u r = 1)
    (ha_pos : 0 < C.a r) (hpb_gt : 0 < propBound C ρPre r) :
    PropagatesStep I C ρPre ρPost r := by
  have hpb_le_one : propBound C ρPre r ≤ 1 := by
    have hmax : maxAct C ρPre = ((C.a r + (resMaxAct C ρPre r).toReal : ℝ) : EReal) := by
      rw [maxAct_eq_term_add_resMaxAct C ρPre r,
        termMaxAct_of_pos ha_pos (isExtendedBox_iff.mp hboxPre r).1, huPre, mul_one,
        EReal.coe_add, EReal.coe_toReal (ne_of_lt hres) (resMaxAct_ne_bot C hboxPre r)]
    have hle := EReal.coe_le_coe_iff.mp (hmax ▸ isFeasible_iff.mp hfeas)
    rw [propBound_def, div_le_one ha_pos]; linarith
  have hceil_eq : ⌈propBound C ρPre r⌉ = 1 := by
    have hle : ⌈propBound C ρPre r⌉ ≤ 1 := Int.ceil_le.mpr (by norm_num; exact hpb_le_one)
    have hgt : 0 < ⌈propBound C ρPre r⌉ := Int.lt_ceil.mpr (by exact_mod_cast hpb_gt)
    omega
  refine propagatesStep_iff.mpr ⟨hboxPre, hboxPost, hfeas, hres, hother, Or.inl ?_⟩
  rw [deducedLower_of_mem _ _ hr, hceil_eq, Int.cast_one, EReal.coe_one, hℓPre, hℓPost, huPre,
    huPost]
  exact ⟨ha_pos, by norm_num, rfl, rfl⟩

private lemma binary_prop_of_pb_neg {n : Type*} [Fintype n] {I : Set n}
    {C : LinearConstraint n} {ρPre ρPost : NodeState n} {r : n}
    (hr : r ∈ I) (hboxPre : IsExtendedBox ρPre.ℓ ρPre.u) (hboxPost : IsExtendedBox ρPost.ℓ ρPost.u)
    (hfeas : IsFeasible C ρPre) (hres : resMaxAct C ρPre r < ⊤)
    (hother : ∀ j ≠ r, ρPost.ℓ j = ρPre.ℓ j ∧ ρPost.u j = ρPre.u j)
    (hℓPre : ρPre.ℓ r = 0) (huPre : ρPre.u r = 1)
    (hℓPost : ρPost.ℓ r = 0) (huPost : ρPost.u r = 0)
    (ha_neg : C.a r < 0) (hpb_lt : propBound C ρPre r < 1) :
    PropagatesStep I C ρPre ρPost r := by
  have hpb_ge_zero : 0 ≤ propBound C ρPre r := by
    have hmax : maxAct C ρPre = ((resMaxAct C ρPre r).toReal : EReal) := by
      rw [maxAct_eq_term_add_resMaxAct C ρPre r,
        termMaxAct_of_neg ha_neg (isExtendedBox_iff.mp hboxPre r).1, hℓPre, mul_zero,
        zero_add, EReal.coe_toReal (ne_of_lt hres) (resMaxAct_ne_bot C hboxPre r)]
    have hle := EReal.coe_le_coe_iff.mp (hmax ▸ isFeasible_iff.mp hfeas)
    rw [propBound_def]
    exact div_nonneg_of_nonpos (by linarith) (le_of_lt ha_neg)
  have hfl_eq : ⌊propBound C ρPre r⌋ = 0 := by
    have hle : ⌊propBound C ρPre r⌋ ≤ 0 := Int.floor_le_iff.mpr (by norm_num; exact hpb_lt)
    have hge : 0 ≤ ⌊propBound C ρPre r⌋ := Int.le_floor.mpr (by norm_num; exact hpb_ge_zero)
    omega
  refine propagatesStep_iff.mpr ⟨hboxPre, hboxPost, hfeas, hres, hother, Or.inr ?_⟩
  rw [deducedUpper_of_mem _ _ hr, hfl_eq, Int.cast_zero, EReal.coe_zero, huPre, huPost, hℓPre,
    hℓPost]
  exact ⟨ha_neg, by norm_num, rfl, rfl⟩

private lemma weakenCont_preserves_propagates {n : Type*} [Fintype n] {I : Set n}
    {ℓG uG : n → EReal} (hboxG : IsExtendedBox ℓG uG) {ρHatPre ρHatPost ρCont : NodeState n}
    (hboxPre : IsExtendedBox ρHatPre.ℓ ρHatPre.u)
    (hboxPost : IsExtendedBox ρHatPost.ℓ ρHatPost.u)
    {C : LinearConstraint n} {r : n} (hr : r ∈ I)
    (hotherHat : ∀ j ≠ r, ρHatPost.ℓ j = ρHatPre.ℓ j ∧ ρHatPost.u j = ρHatPre.u j)
    (hnr : nonRelaxableContVars I C ℓG uG ρCont = ∅)
    (hprop : PropagatesStep I C (hybridState I ρHatPre ρCont) (hybridState I ρHatPost ρCont) r) :
    PropagatesStep I (weakenCont I ℓG uG C) ρHatPre ρHatPost r ∧
      ∀ s ∉ I, termMaxAct (C.a s) (ℓG s) (uG s) < ⊤ := by
  classical
  let : DecidablePred (· ∈ I) := Classical.decPred _
  let C_bin := weakenCont I ℓG uG C
  let ρ₂ := hybridState I ρHatPre ρCont
  rcases propagatesStep_iff.mp hprop with ⟨hbox₂, _, hfeas₂, hres₂, _, hdir⟩
  have hrel : ∀ s ∉ I, IsRelaxable C ℓG uG ρCont s := fun s hs ↦ by
    by_contra hnr_s
    have hmem : s ∈ nonRelaxableContVars I C ℓG uG ρCont :=
      mem_nonRelaxableContVars_iff.mpr ⟨hs, isNonRelaxable_iff.mpr hnr_s⟩
    rw [hnr] at hmem; exact Finset.notMem_empty s hmem
  have hterm_eq : ∀ s ∉ I,
      termMaxAct (C.a s) (ℓG s) (uG s) = termMaxAct (C.a s) (ρ₂.ℓ s) (ρ₂.u s) := by
    intro s hs
    have hlu := (isExtendedBox_iff.mp hbox₂ s).1
    rcases isRelaxable_iff.mp (hrel s hs) with h0 | ⟨hpos, hu⟩ | ⟨hneg, hℓ⟩
    · simp [h0]
    · rw [termMaxAct_of_pos hpos (isExtendedBox_iff.mp hboxG s).1,
        termMaxAct_of_pos hpos hlu, hybridState_u_of_notMem _ _ hs, hu]
    · rw [termMaxAct_of_neg hneg (isExtendedBox_iff.mp hboxG s).1,
        termMaxAct_of_neg hneg hlu, hybridState_ℓ_of_notMem _ _ hs, hℓ]
  let S_E : EReal := ∑ j ∈ Finset.univ.filter (· ∉ I), termMaxAct (C.a j) (ℓG j) (uG j)
  have hS_nb : S_E ≠ ⊥ := sum_ereal_ne_bot _ fun j _ ↦ by
    rcases isExtendedBox_iff.mp hboxG j with ⟨hlu, hl, hu⟩; exact termMaxAct_ne_bot _ hlu hl hu
  have hres_split : resMaxAct C ρ₂ r = resMaxAct C_bin ρHatPre r + S_E := by
    rw [resMaxAct_eq_sum_erase,
      ← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase r) (· ∈ I)]
    have hI : ∑ j ∈ (Finset.univ.erase r).filter (· ∈ I), termMaxAct (C.a j) (ρ₂.ℓ j) (ρ₂.u j) =
        resMaxAct C_bin ρHatPre r := by
      rw [resMaxAct_eq_sum_erase,
        ← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase r) (· ∈ I)]
      have h0 : ∑ j ∈ (Finset.univ.erase r).filter (· ∉ I),
          termMaxAct (C_bin.a j) (ρHatPre.ℓ j) (ρHatPre.u j) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          rw [weakenCont_a_of_notMem ℓG uG C (Finset.mem_filter.mp hj).2, termMaxAct_zero]
      rw [h0, add_zero]
      exact Finset.sum_congr rfl fun j hj ↦ by
        have hjI := (Finset.mem_filter.mp hj).2
        rw [weakenCont_a_of_mem ℓG uG C hjI, hybridState_ℓ_of_mem _ _ hjI,
          hybridState_u_of_mem _ _ hjI]
    have hnotI : ∑ j ∈ (Finset.univ.erase r).filter (· ∉ I),
        termMaxAct (C.a j) (ρ₂.ℓ j) (ρ₂.u j) = S_E :=
      Finset.sum_congr
        (by ext j; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
              true_and]
            exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun heq ↦ h (heq ▸ hr), h⟩⟩)
        fun j hj ↦ (hterm_eq j (Finset.mem_filter.mp hj).2).symm
    rw [hI, hnotI]
  have hbin_nb : resMaxAct C_bin ρHatPre r ≠ ⊥ := resMaxAct_ne_bot C_bin hboxPre r
  have hS_nt : S_E ≠ ⊤ := fun htop ↦ by
    rw [htop, EReal.add_top_of_ne_bot hbin_nb] at hres_split
    exact not_top_lt (hres_split ▸ hres₂)
  have hterm_lt : ∀ s ∉ I, termMaxAct (C.a s) (ℓG s) (uG s) < ⊤ := fun s hs ↦
    lt_top_iff_ne_top.mpr (term_ne_top_of_sum_ne_top
      (fun j _ ↦ let ⟨hlu, hl, hu⟩ := isExtendedBox_iff.mp hboxG j; termMaxAct_ne_bot _ hlu hl hu)
      hS_nt (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩))
  have hS_toReal : S_E.toReal =
      ∑ j ∈ Finset.univ.filter (· ∉ I), (termMaxAct (C.a j) (ℓG j) (uG j)).toReal :=
    sum_ereal_toReal_eq
      (fun j _ ↦ let ⟨hlu, hl, hu⟩ := isExtendedBox_iff.mp hboxG j; termMaxAct_ne_bot _ hlu hl hu)
      hS_nt
  have hS_coe : (S_E.toReal : EReal) = S_E := EReal.coe_toReal hS_nt hS_nb
  have hres_bin_lt : resMaxAct C_bin ρHatPre r < ⊤ := by
    by_contra hge
    have htop : resMaxAct C ρ₂ r = ⊤ := by
      rw [hres_split, top_le_iff.mp (not_lt.mp hge), ← hS_coe,
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
    exact not_top_lt (htop ▸ hres₂)
  have hres_bin_coe : ((resMaxAct C_bin ρHatPre r).toReal : EReal) = resMaxAct C_bin ρHatPre r :=
    EReal.coe_toReal (ne_of_lt hres_bin_lt) hbin_nb
  have hres₂_toReal : (resMaxAct C ρ₂ r).toReal =
      (resMaxAct C_bin ρHatPre r).toReal + S_E.toReal := by
    have heq : resMaxAct C ρ₂ r =
        (((resMaxAct C_bin ρHatPre r).toReal + S_E.toReal : ℝ) : EReal) := by
      rw [hres_split, EReal.coe_add, hres_bin_coe, hS_coe]
    rw [heq, EReal.toReal_coe]
  have hrhs_bin : C_bin.rhs = C.rhs - S_E.toReal := by
    rw [hS_toReal]; exact weakenCont_rhs I ℓG uG C
  have hpb_eq : propBound C_bin ρHatPre r = propBound C ρ₂ r := by
    rw [propBound_def, propBound_def, weakenCont_a_of_mem ℓG uG C hr, hrhs_bin, hres₂_toReal]
    ring_nf
  have hfeas_bin : IsFeasible C_bin ρHatPre := by
    rw [isFeasible_iff]
    have hfeas₂' := isFeasible_iff.mp hfeas₂
    have ha_eq : C.a r = C_bin.a r := (weakenCont_a_of_mem ℓG uG C hr).symm
    have hℓ_eq : ρ₂.ℓ r = ρHatPre.ℓ r := hybridState_ℓ_of_mem _ _ hr
    have hu_eq : ρ₂.u r = ρHatPre.u r := hybridState_u_of_mem _ _ hr
    rw [maxAct_eq_term_add_resMaxAct C ρ₂ r, hres_split, ha_eq, hℓ_eq, hu_eq] at hfeas₂'
    have ht_nb : termMaxAct (C_bin.a r) (ρHatPre.ℓ r) (ρHatPre.u r) ≠ ⊥ :=
      let ⟨hlu, hl, hu⟩ := isExtendedBox_iff.mp hboxPre r; termMaxAct_ne_bot _ hlu hl hu
    cases ht : termMaxAct (C_bin.a r) (ρHatPre.ℓ r) (ρHatPre.u r) using EReal.rec with
    | bot => exact False.elim (ht_nb ht)
    | top =>
      rw [maxAct_eq_term_add_resMaxAct C_bin ρHatPre r, ht, EReal.top_add_of_ne_bot hbin_nb]
      exact le_top
    | coe tr =>
      rw [ht, ← hres_bin_coe, ← hS_coe, ← EReal.coe_add, ← EReal.coe_add,
        EReal.coe_le_coe_iff] at hfeas₂'
      rw [maxAct_eq_term_add_resMaxAct C_bin ρHatPre r, ht, ← hres_bin_coe, ← EReal.coe_add,
        EReal.coe_le_coe_iff, hrhs_bin]
      linarith
  refine ⟨propagatesStep_iff.mpr ⟨hboxPre, hboxPost, hfeas_bin, hres_bin_lt, hotherHat, ?_⟩,
    hterm_lt⟩
  have hdl_eq : deducedLower I C_bin ρHatPre r = deducedLower I C ρ₂ r := by
    simp only [deducedLower_of_mem _ _ hr, hpb_eq]
  have hdu_eq : deducedUpper I C_bin ρHatPre r = deducedUpper I C ρ₂ r := by
    simp only [deducedUpper_of_mem _ _ hr, hpb_eq]
  rcases hdir with ⟨ha, hlt, hℓ, hu⟩ | ⟨ha, hlt, hu, hℓ⟩
  · refine Or.inl ⟨by simpa [C_bin, weakenCont_a_of_mem ℓG uG C hr] using ha, ?_, ?_, ?_⟩
    · rw [hdl_eq]; simpa [ρ₂, hybridState_ℓ_of_mem ρHatPre ρCont hr] using hlt
    · rw [hdl_eq]; simpa [hybridState_ℓ_of_mem ρHatPost ρCont hr] using hℓ
    · simpa [ρ₂, hybridState_u_of_mem _ _ hr] using hu
  · refine Or.inr ⟨by simpa [C_bin, weakenCont_a_of_mem ℓG uG C hr] using ha, ?_, ?_, ?_⟩
    · rw [hdu_eq]; simpa [ρ₂, hybridState_u_of_mem ρHatPre ρCont hr] using hlt
    · rw [hdu_eq]; simpa [hybridState_u_of_mem ρHatPost ρCont hr] using hu
    · simpa [ρ₂, hybridState_ℓ_of_mem _ _ hr] using hℓ

private lemma cont_origin_ℓ_of_diff {n : Type*} {I : Set n} {ℓG : n → EReal}
    {states : Finset StateIndex} {stateOf : StateIndex → NodeState n}
    {ρHatPre : NodeState n} {idxHat idx : StateIndex} {C C_reason : LinearConstraint n} {r : n}
    (hr : r ∈ I)
    (hotherHat : ∀ j ≠ r, (stateOf idxHat).ℓ j = ρHatPre.ℓ j ∧ (stateOf idxHat).u j = ρHatPre.u j)
    (hidx_mem : idx = idxHat ∨ idx ∈ states) (hidx_le : idx ≤ idxHat)
    (hInv : (idx = idxHat ∧ C = C_reason) ∨
      (∃ c_prev ∉ I, (stateOf idx).varidx = some c_prev ∧ C.a c_prev = 0))
    (hContOriginℓ : ∀ i ∈ states, i < idxHat → ∀ c ∉ I, (stateOf i).ℓ c ≠ ℓG c →
      ∃ k ∈ states, k ≤ i ∧ (stateOf k).varidx = some c ∧
        (∃ C_c, (stateOf k).reason = some C_c ∧ 0 < C_c.a c) ∧
        (stateOf k).ℓ c = (stateOf i).ℓ c)
    (hPreOriginℓ : ∀ c ∉ I, ρHatPre.ℓ c ≠ ℓG c →
      ∃ k ∈ states, k < idxHat ∧ (stateOf k).varidx = some c ∧
        (∃ C_c, (stateOf k).reason = some C_c ∧ 0 < C_c.a c) ∧
        (stateOf k).ℓ c = ρHatPre.ℓ c)
    {d : n} (hdI : d ∉ I) (had : C.a d ≠ 0) (hdiff : (stateOf idx).ℓ d ≠ ℓG d) :
    ∃ k ∈ states, k < idx ∧ (stateOf k).varidx = some d ∧
      (∃ C_d, (stateOf k).reason = some C_d ∧ 0 < C_d.a d) ∧
      (stateOf k).ℓ d = (stateOf idx).ℓ d := by
  have hdr : d ≠ r := fun h ↦ hdI (h ▸ hr)
  rcases hotherHat d hdr with ⟨hℓ_hat, _⟩
  rcases lt_or_eq_of_le hidx_le with hidx_lt | rfl
  · have hidx_st : idx ∈ states := hidx_mem.resolve_left (ne_of_lt hidx_lt)
    rcases hContOriginℓ idx hidx_st hidx_lt d hdI hdiff with
      ⟨k, hk_st, hk_le, hk_var, ⟨C_d, hk_reas, hCd_pos⟩, hk_ℓ⟩
    have hk_ne : k ≠ idx := fun heq ↦ by
      subst heq
      rcases hInv with ⟨hhat, _⟩ | ⟨c_prev, _, hvar_p, ha_p⟩
      · exact absurd hhat (ne_of_lt hidx_lt)
      · rw [hvar_p] at hk_var; cases hk_var; exact had ha_p
    exact ⟨k, hk_st, lt_of_le_of_ne hk_le hk_ne, hk_var, ⟨C_d, hk_reas, hCd_pos⟩, hk_ℓ⟩
  · have hdiff_pre : ρHatPre.ℓ d ≠ ℓG d := by simpa [hℓ_hat] using hdiff
    rcases hPreOriginℓ d hdI hdiff_pre with
      ⟨k, hk_st, hk_lt, hk_var, ⟨C_d, hk_reas, hCd_pos⟩, hk_ℓ⟩
    exact ⟨k, hk_st, hk_lt, hk_var, ⟨C_d, hk_reas, hCd_pos⟩, hk_ℓ.trans hℓ_hat.symm⟩

private lemma cont_origin_u_of_diff {n : Type*} {I : Set n} {uG : n → EReal}
    {states : Finset StateIndex} {stateOf : StateIndex → NodeState n}
    {ρHatPre : NodeState n} {idxHat idx : StateIndex} {C C_reason : LinearConstraint n} {r : n}
    (hr : r ∈ I)
    (hotherHat : ∀ j ≠ r, (stateOf idxHat).ℓ j = ρHatPre.ℓ j ∧ (stateOf idxHat).u j = ρHatPre.u j)
    (hidx_mem : idx = idxHat ∨ idx ∈ states) (hidx_le : idx ≤ idxHat)
    (hInv : (idx = idxHat ∧ C = C_reason) ∨
      (∃ c_prev ∉ I, (stateOf idx).varidx = some c_prev ∧ C.a c_prev = 0))
    (hContOriginU : ∀ i ∈ states, i < idxHat → ∀ c ∉ I, (stateOf i).u c ≠ uG c →
      ∃ k ∈ states, k ≤ i ∧ (stateOf k).varidx = some c ∧
        (∃ C_c, (stateOf k).reason = some C_c ∧ C_c.a c < 0) ∧
        (stateOf k).u c = (stateOf i).u c)
    (hPreOriginU : ∀ c ∉ I, ρHatPre.u c ≠ uG c →
      ∃ k ∈ states, k < idxHat ∧ (stateOf k).varidx = some c ∧
        (∃ C_c, (stateOf k).reason = some C_c ∧ C_c.a c < 0) ∧
        (stateOf k).u c = ρHatPre.u c)
    {d : n} (hdI : d ∉ I) (had : C.a d ≠ 0) (hdiff : (stateOf idx).u d ≠ uG d) :
    ∃ k ∈ states, k < idx ∧ (stateOf k).varidx = some d ∧
      (∃ C_d, (stateOf k).reason = some C_d ∧ C_d.a d < 0) ∧
      (stateOf k).u d = (stateOf idx).u d := by
  have hdr : d ≠ r := fun h ↦ hdI (h ▸ hr)
  rcases hotherHat d hdr with ⟨_, hu_hat⟩
  rcases lt_or_eq_of_le hidx_le with hidx_lt | rfl
  · have hidx_st : idx ∈ states := hidx_mem.resolve_left (ne_of_lt hidx_lt)
    rcases hContOriginU idx hidx_st hidx_lt d hdI hdiff with
      ⟨k, hk_st, hk_le, hk_var, ⟨C_d, hk_reas, hCd_neg⟩, hk_u⟩
    have hk_ne : k ≠ idx := fun heq ↦ by
      subst heq
      rcases hInv with ⟨hhat, _⟩ | ⟨c_prev, _, hvar_p, ha_p⟩
      · exact absurd hhat (ne_of_lt hidx_lt)
      · rw [hvar_p] at hk_var; cases hk_var; exact had ha_p
    exact ⟨k, hk_st, lt_of_le_of_ne hk_le hk_ne, hk_var, ⟨C_d, hk_reas, hCd_neg⟩, hk_u⟩
  · have hdiff_pre : ρHatPre.u d ≠ uG d := by simpa [hu_hat] using hdiff
    rcases hPreOriginU d hdI hdiff_pre with
      ⟨k, hk_st, hk_lt, hk_var, ⟨C_d, hk_reas, hCd_neg⟩, hk_u⟩
    exact ⟨k, hk_st, hk_lt, hk_var, ⟨C_d, hk_reas, hCd_neg⟩, hk_u.trans hu_hat.symm⟩

private lemma contReasonPreds_nonempty_of_nonRelaxable {n : Type*} [Fintype n] {I : Set n}
    {ℓG uG : n → EReal} {states : Finset StateIndex} {stateOf : StateIndex → NodeState n}
    {ρHatPre : NodeState n} {idxHat idx : StateIndex} {C C_reason : LinearConstraint n} {r : n}
    (hr : r ∈ I)
    (hotherHat : ∀ j ≠ r, (stateOf idxHat).ℓ j = ρHatPre.ℓ j ∧ (stateOf idxHat).u j = ρHatPre.u j)
    (hidx_mem : idx = idxHat ∨ idx ∈ states) (hidx_le : idx ≤ idxHat)
    (hInv : (idx = idxHat ∧ C = C_reason) ∨
      (∃ c_prev ∉ I, (stateOf idx).varidx = some c_prev ∧ C.a c_prev = 0))
    (hContOriginℓ : ∀ i ∈ states, i < idxHat → ∀ c ∉ I, (stateOf i).ℓ c ≠ ℓG c →
      ∃ k ∈ states, k ≤ i ∧ (stateOf k).varidx = some c ∧
        (∃ C_c, (stateOf k).reason = some C_c ∧ 0 < C_c.a c) ∧
        (stateOf k).ℓ c = (stateOf i).ℓ c)
    (hContOriginU : ∀ i ∈ states, i < idxHat → ∀ c ∉ I, (stateOf i).u c ≠ uG c →
      ∃ k ∈ states, k ≤ i ∧ (stateOf k).varidx = some c ∧
        (∃ C_c, (stateOf k).reason = some C_c ∧ C_c.a c < 0) ∧
        (stateOf k).u c = (stateOf i).u c)
    (hPreOriginℓ : ∀ c ∉ I, ρHatPre.ℓ c ≠ ℓG c →
      ∃ k ∈ states, k < idxHat ∧ (stateOf k).varidx = some c ∧
        (∃ C_c, (stateOf k).reason = some C_c ∧ 0 < C_c.a c) ∧
        (stateOf k).ℓ c = ρHatPre.ℓ c)
    (hPreOriginU : ∀ c ∉ I, ρHatPre.u c ≠ uG c →
      ∃ k ∈ states, k < idxHat ∧ (stateOf k).varidx = some c ∧
        (∃ C_c, (stateOf k).reason = some C_c ∧ C_c.a c < 0) ∧
        (stateOf k).u c = ρHatPre.u c)
    (hnr : (nonRelaxableContVars I C ℓG uG (stateOf idx)).Nonempty) :
    (contReasonPreds I ℓG uG states stateOf idx C).Nonempty := by
  rcases hnr with ⟨c, hc⟩
  rcases mem_nonRelaxableContVars_iff.mp hc with ⟨hcI, hnr_c⟩
  have hac : C.a c ≠ 0 := fun h0 ↦
    (isNonRelaxable_iff.mp hnr_c) (isRelaxable_iff.mpr (Or.inl h0))
  rcases lt_or_gt_of_ne hac with hneg | hpos
  · have hdiff : (stateOf idx).ℓ c ≠ ℓG c := fun heq ↦
      (isNonRelaxable_iff.mp hnr_c) (isRelaxable_iff.mpr (Or.inr (Or.inr ⟨hneg, heq⟩)))
    rcases cont_origin_ℓ_of_diff hr hotherHat hidx_mem hidx_le hInv hContOriginℓ hPreOriginℓ
        hcI hac hdiff with
      ⟨k, hk_st, hk_lt, hk_var, ⟨C_c, hk_reas, hCc_pos⟩, hk_ℓ⟩
    have hnr_k : c ∈ nonRelaxableContVars I C ℓG uG (stateOf k) := by
      refine mem_nonRelaxableContVars_iff.mpr ⟨hcI, isNonRelaxable_iff.mpr fun hrel ↦ ?_⟩
      rcases isRelaxable_iff.mp hrel with h0 | ⟨hpos', _⟩ | ⟨_, hℓ⟩
      · exact hac h0
      · exact lt_asymm hneg hpos'
      · exact hdiff (hk_ℓ ▸ hℓ)
    exact ⟨k, mem_contReasonPreds_iff.mpr
      ⟨hk_st, hk_lt, c, hnr_k, hk_var, C_c, hk_reas, mul_neg_of_neg_of_pos hneg hCc_pos⟩⟩
  · have hdiff : (stateOf idx).u c ≠ uG c := fun heq ↦
      (isNonRelaxable_iff.mp hnr_c) (isRelaxable_iff.mpr (Or.inr (Or.inl ⟨hpos, heq⟩)))
    rcases cont_origin_u_of_diff hr hotherHat hidx_mem hidx_le hInv hContOriginU hPreOriginU
        hcI hac hdiff with
      ⟨k, hk_st, hk_lt, hk_var, ⟨C_c, hk_reas, hCc_neg⟩, hk_u⟩
    have hnr_k : c ∈ nonRelaxableContVars I C ℓG uG (stateOf k) := by
      refine mem_nonRelaxableContVars_iff.mpr ⟨hcI, isNonRelaxable_iff.mpr fun hrel ↦ ?_⟩
      rcases isRelaxable_iff.mp hrel with h0 | ⟨_, hu⟩ | ⟨hneg', _⟩
      · exact hac h0
      · exact hdiff (hk_u ▸ hu)
      · exact lt_asymm hneg' hpos
    exact ⟨k, mem_contReasonPreds_iff.mpr
      ⟨hk_st, hk_lt, c, hnr_k, hk_var, C_c, hk_reas, mul_neg_of_pos_of_neg hpos hCc_neg⟩⟩

private lemma termMaxAct_eq_of_cont_max {n : Type*} [Fintype n] {I : Set n} {ℓG uG : n → EReal}
    {states : Finset StateIndex} {stateOf : StateIndex → NodeState n}
    {ρHatPre : NodeState n} {idxHat idx : StateIndex} {C C_reason : LinearConstraint n} {r : n}
    (hr : r ∈ I)
    (hboxHatPre : IsExtendedBox ρHatPre.ℓ ρHatPre.u)
    (hotherHat : ∀ j ≠ r, (stateOf idxHat).ℓ j = ρHatPre.ℓ j ∧ (stateOf idxHat).u j = ρHatPre.u j)
    (hidx_mem : idx = idxHat ∨ idx ∈ states) (hidx_le : idx ≤ idxHat)
    (hInv : (idx = idxHat ∧ C = C_reason) ∨
      (∃ c_prev ∉ I, (stateOf idx).varidx = some c_prev ∧ C.a c_prev = 0))
    (hState_box : ∀ i ∈ states, i < idxHat →
      (NodeState.ofBounds ℓG uG).Tightens (stateOf i) ∧ IsExtendedBox (stateOf i).ℓ (stateOf i).u)
    (hTrace_tight : ∀ i ∈ states, ∀ j ∈ states, i ≤ j → j < idxHat →
      (stateOf i).Tightens (stateOf j))
    (hTrace_pre : ∀ i ∈ states, i < idxHat → (stateOf i).Tightens ρHatPre)
    (hContOriginℓ : ∀ i ∈ states, i < idxHat → ∀ c ∉ I, (stateOf i).ℓ c ≠ ℓG c →
      ∃ k ∈ states, k ≤ i ∧ (stateOf k).varidx = some c ∧
        (∃ C_c, (stateOf k).reason = some C_c ∧ 0 < C_c.a c) ∧
        (stateOf k).ℓ c = (stateOf i).ℓ c)
    (hContOriginU : ∀ i ∈ states, i < idxHat → ∀ c ∉ I, (stateOf i).u c ≠ uG c →
      ∃ k ∈ states, k ≤ i ∧ (stateOf k).varidx = some c ∧
        (∃ C_c, (stateOf k).reason = some C_c ∧ C_c.a c < 0) ∧
        (stateOf k).u c = (stateOf i).u c)
    (hPreOriginℓ : ∀ c ∉ I, ρHatPre.ℓ c ≠ ℓG c →
      ∃ k ∈ states, k < idxHat ∧ (stateOf k).varidx = some c ∧
        (∃ C_c, (stateOf k).reason = some C_c ∧ 0 < C_c.a c) ∧
        (stateOf k).ℓ c = ρHatPre.ℓ c)
    (hPreOriginU : ∀ c ∉ I, ρHatPre.u c ≠ uG c →
      ∃ k ∈ states, k < idxHat ∧ (stateOf k).varidx = some c ∧
        (∃ C_c, (stateOf k).reason = some C_c ∧ C_c.a c < 0) ∧
        (stateOf k).u c = ρHatPre.u c)
    (hS : (contReasonPreds I ℓG uG states stateOf idx C).Nonempty)
    {d : n} (hdI : d ∉ I) :
    let idx' := (contReasonPreds I ℓG uG states stateOf idx C).max' hS
    termMaxAct (C.a d) ((stateOf idx').ℓ d) ((stateOf idx').u d) =
      termMaxAct (C.a d) ((stateOf idx).ℓ d) ((stateOf idx).u d) := by
  intro idx'
  rcases mem_contReasonPreds_iff.mp (Finset.max'_mem _ hS) with ⟨hidx'_st, hidx'_lt, _⟩
  have hidx'_lt_hat : idx' < idxHat := lt_of_lt_of_le hidx'_lt hidx_le
  have hbox_idx' := hState_box idx' hidx'_st hidx'_lt_hat
  have hlu_idx' := (isExtendedBox_iff.mp hbox_idx'.2 d).1
  have hℓG_d : ℓG d ≤ (stateOf idx').ℓ d := by
    simpa using (NodeState.tightens_iff.mp hbox_idx'.1).1 d
  have huG_d : (stateOf idx').u d ≤ uG d := by
    simpa using (NodeState.tightens_iff.mp hbox_idx'.1).2 d
  have hdr : d ≠ r := fun h ↦ hdI (h ▸ hr)
  have hℓ_le : (stateOf idx').ℓ d ≤ (stateOf idx).ℓ d := by
    rcases lt_or_eq_of_le hidx_le with hidx_lt | rfl
    · exact (NodeState.tightens_iff.mp (hTrace_tight idx' hidx'_st idx
        (hidx_mem.resolve_left (ne_of_lt hidx_lt)) (le_of_lt hidx'_lt) hidx_lt)).1 d
    · exact (hotherHat d hdr).1 ▸ (NodeState.tightens_iff.mp
        (hTrace_pre idx' hidx'_st hidx'_lt_hat)).1 d
  have hu_le : (stateOf idx).u d ≤ (stateOf idx').u d := by
    rcases lt_or_eq_of_le hidx_le with hidx_lt | rfl
    · exact (NodeState.tightens_iff.mp (hTrace_tight idx' hidx'_st idx
        (hidx_mem.resolve_left (ne_of_lt hidx_lt)) (le_of_lt hidx'_lt) hidx_lt)).2 d
    · exact (hotherHat d hdr).2 ▸ (NodeState.tightens_iff.mp
        (hTrace_pre idx' hidx'_st hidx'_lt_hat)).2 d
  have hlu_idx : (stateOf idx).ℓ d ≤ (stateOf idx).u d := by
    rcases lt_or_eq_of_le hidx_le with hidx_lt | rfl
    · exact (isExtendedBox_iff.mp
        (hState_box idx (hidx_mem.resolve_left (ne_of_lt hidx_lt)) hidx_lt).2 d).1
    · rw [(hotherHat d hdr).1, (hotherHat d hdr).2]; exact (isExtendedBox_iff.mp hboxHatPre d).1
  rcases lt_trichotomy (C.a d) 0 with had_neg | had_zero | had_pos
  · rw [termMaxAct_of_neg had_neg hlu_idx', termMaxAct_of_neg had_neg hlu_idx]
    congr 1; by_contra hne
    have hltG : ℓG d < (stateOf idx).ℓ d := lt_of_le_of_lt hℓG_d (lt_of_le_of_ne hℓ_le hne)
    rcases cont_origin_ℓ_of_diff hr hotherHat hidx_mem hidx_le hInv hContOriginℓ hPreOriginℓ hdI
        (ne_of_lt had_neg) (ne_of_gt hltG) with
      ⟨k, hk_st, hk_lt, hk_var, ⟨C_d, hk_reas, hCd_pos⟩, hk_ℓ⟩
    have hnr_k : d ∈ nonRelaxableContVars I C ℓG uG (stateOf k) := by
      refine mem_nonRelaxableContVars_iff.mpr ⟨hdI, isNonRelaxable_iff.mpr fun hrel ↦ ?_⟩
      rcases isRelaxable_iff.mp hrel with h0 | ⟨hpos, _⟩ | ⟨_, hℓ⟩
      · exact (ne_of_lt had_neg) h0
      · exact lt_asymm had_neg hpos
      · exact (ne_of_gt hltG) (hk_ℓ ▸ hℓ)
    have hk_le_idx' : k ≤ idx' := Finset.le_max' _ k
      (mem_contReasonPreds_iff.mpr
        ⟨hk_st, hk_lt, d, hnr_k, hk_var, C_d, hk_reas, mul_neg_of_neg_of_pos had_neg hCd_pos⟩)
    have hk_tight := (NodeState.tightens_iff.mp
      (hTrace_tight k hk_st idx' hidx'_st hk_le_idx' hidx'_lt_hat)).1 d
    exact hne (le_antisymm hℓ_le (hk_ℓ ▸ hk_tight))
  · simp [had_zero]
  · rw [termMaxAct_of_pos had_pos hlu_idx', termMaxAct_of_pos had_pos hlu_idx]
    congr 1; by_contra hne
    have hltG : (stateOf idx).u d < uG d :=
      lt_of_lt_of_le (lt_of_le_of_ne hu_le (Ne.symm hne)) huG_d
    rcases cont_origin_u_of_diff hr hotherHat hidx_mem hidx_le hInv hContOriginU hPreOriginU hdI
        (ne_of_gt had_pos) (ne_of_lt hltG) with
      ⟨k, hk_st, hk_lt, hk_var, ⟨C_d, hk_reas, hCd_neg⟩, hk_u⟩
    have hnr_k : d ∈ nonRelaxableContVars I C ℓG uG (stateOf k) := by
      refine mem_nonRelaxableContVars_iff.mpr ⟨hdI, isNonRelaxable_iff.mpr fun hrel ↦ ?_⟩
      rcases isRelaxable_iff.mp hrel with h0 | ⟨_, hu⟩ | ⟨hneg, _⟩
      · exact (ne_of_gt had_pos) h0
      · exact (ne_of_lt hltG) (hk_u ▸ hu)
      · exact lt_asymm hneg had_pos
    have hk_le_idx' : k ≤ idx' := Finset.le_max' _ k
      (mem_contReasonPreds_iff.mpr
        ⟨hk_st, hk_lt, d, hnr_k, hk_var, C_d, hk_reas, mul_neg_of_pos_of_neg had_pos hCd_neg⟩)
    have hk_tight := (NodeState.tightens_iff.mp
      (hTrace_tight k hk_st idx' hidx'_st hk_le_idx' hidx'_lt_hat)).2 d
    exact hne (le_antisymm (hk_u ▸ hk_tight) hu_le)

private lemma propagatesStep_hybrid_transfer {n : Type*} [Fintype n] {I : Set n}
    {C : LinearConstraint n} {ρBinPre ρBinPost ρCont₁ ρCont₂ : NodeState n} {r : n}
    (hr : r ∈ I)
    (hbox₂Pre : IsExtendedBox ρCont₂.ℓ ρCont₂.u)
    (hotherBin : ∀ j ≠ r, ρBinPost.ℓ j = ρBinPre.ℓ j ∧ ρBinPost.u j = ρBinPre.u j)
    (hterm : ∀ d ∉ I,
      termMaxAct (C.a d) (ρCont₂.ℓ d) (ρCont₂.u d) = termMaxAct (C.a d) (ρCont₁.ℓ d) (ρCont₁.u d))
    (hprop : PropagatesStep I C (hybridState I ρBinPre ρCont₁) (hybridState I ρBinPost ρCont₁) r) :
    PropagatesStep I C (hybridState I ρBinPre ρCont₂) (hybridState I ρBinPost ρCont₂) r := by
  classical
  let ρ₁Pre := hybridState I ρBinPre ρCont₁
  let ρ₂Pre := hybridState I ρBinPre ρCont₂
  let ρ₂Post := hybridState I ρBinPost ρCont₂
  rcases propagatesStep_iff.mp hprop with ⟨hbox1Pre, hbox1Post, hfeas1, hres1, _, hdir⟩
  have hbox₂Pre' : IsExtendedBox ρ₂Pre.ℓ ρ₂Pre.u := isExtendedBox_iff.mpr fun j ↦ by
    by_cases hj : j ∈ I
    · simpa [ρ₂Pre, hybridState, hj] using isExtendedBox_iff.mp hbox1Pre j
    · simpa [ρ₂Pre, hybridState, hj] using isExtendedBox_iff.mp hbox₂Pre j
  have hbox₂Post' : IsExtendedBox ρ₂Post.ℓ ρ₂Post.u := isExtendedBox_iff.mpr fun j ↦ by
    by_cases hj : j ∈ I
    · simpa [ρ₂Post, hybridState, hj] using isExtendedBox_iff.mp hbox1Post j
    · simpa [ρ₂Post, hybridState, hj] using isExtendedBox_iff.mp hbox₂Pre j
  have hres_eq : resMaxAct C ρ₂Pre r = resMaxAct C ρ₁Pre r := by
    rw [resMaxAct_eq_sum_erase, resMaxAct_eq_sum_erase]
    exact Finset.sum_congr rfl fun j _ ↦ by
      by_cases hjI : j ∈ I
      · simp [ρ₂Pre, ρ₁Pre, hybridState, hjI]
      · simp only [ρ₂Pre, ρ₁Pre, hybridState_ℓ_of_notMem _ _ hjI,
          hybridState_u_of_notMem _ _ hjI]; exact hterm j hjI
  have hmax_eq : maxAct C ρ₂Pre = maxAct C ρ₁Pre := by
    rw [maxAct_eq_term_add_resMaxAct C ρ₂Pre r, maxAct_eq_term_add_resMaxAct C ρ₁Pre r, hres_eq,
      hybridState_ℓ_of_mem _ _ hr, hybridState_u_of_mem _ _ hr,
      hybridState_ℓ_of_mem _ _ hr, hybridState_u_of_mem _ _ hr]
  have hpb_eq : propBound C ρ₂Pre r = propBound C ρ₁Pre r := by simp [propBound_def, hres_eq]
  have hdl_eq : deducedLower I C ρ₂Pre r = deducedLower I C ρ₁Pre r := by
    simp only [deducedLower_of_mem _ _ hr, hpb_eq]
  have hdu_eq : deducedUpper I C ρ₂Pre r = deducedUpper I C ρ₁Pre r := by
    simp only [deducedUpper_of_mem _ _ hr, hpb_eq]
  refine propagatesStep_iff.mpr ⟨hbox₂Pre', hbox₂Post', ?_, ?_, ?_, ?_⟩
  · rw [isFeasible_iff, hmax_eq]; exact isFeasible_iff.mp hfeas1
  · rw [hres_eq]; exact hres1
  · intro j hj; by_cases hjI : j ∈ I
    · simp [hybridState, hjI, hotherBin j hj]
    · simp [hybridState, hjI]
  · rcases hdir with ⟨ha, hlt, hℓ, hu⟩ | ⟨ha, hlt, hu, hℓ⟩
    · refine Or.inl ⟨ha, ?_, ?_, ?_⟩
      · rw [hdl_eq]; simpa [ρ₂Pre, ρ₁Pre, hybridState_ℓ_of_mem _ _ hr] using hlt
      · rw [hdl_eq]; simpa [ρ₂Post, hybridState_ℓ_of_mem _ _ hr] using hℓ
      · simpa [ρ₂Pre, ρ₂Post, ρ₁Pre, hybridState_u_of_mem _ _ hr] using hu
    · refine Or.inr ⟨ha, ?_, ?_, ?_⟩
      · rw [hdu_eq]; simpa [ρ₂Pre, ρ₁Pre, hybridState_u_of_mem _ _ hr] using hlt
      · rw [hdu_eq]; simpa [ρ₂Post, hybridState_u_of_mem _ _ hr] using hu
      · simpa [ρ₂Pre, ρ₂Post, ρ₁Pre, hybridState_ℓ_of_mem _ _ hr] using hℓ

private lemma reduceMixedContSteps_propagates {n : Type*} [Fintype n] {I : Set n}
    {ℓG uG : n → EReal} (hboxG : IsExtendedBox ℓG uG)
    {states : Finset StateIndex} {stateOf : StateIndex → NodeState n}
    {predIdx : StateIndex → StateIndex} {ρHatPre : NodeState n} {idxHat : StateIndex}
    {C_reason : LinearConstraint n} {r : n} (hr : r ∈ I)
    (hbdsI : ∀ j ∈ I, (ρHatPre.ℓ j = 0 ∨ ρHatPre.ℓ j = 1) ∧ (ρHatPre.u j = 0 ∨ ρHatPre.u j = 1))
    (hProp0 : PropagatesStep I C_reason ρHatPre (stateOf idxHat) r)
    {X : Set (n → ℝ)} (hReasons : ∀ i ∈ states, ∀ C_cont, (stateOf i).reason = some C_cont →
      ∀ x ∈ X, C_cont.Satisfies x)
    (hState_box : ∀ i ∈ states, i < idxHat →
      (NodeState.ofBounds ℓG uG).Tightens (stateOf i) ∧ IsExtendedBox (stateOf i).ℓ (stateOf i).u)
    (hTrace_tight : ∀ i ∈ states, ∀ j ∈ states, i ≤ j → j < idxHat →
      (stateOf i).Tightens (stateOf j))
    (hTrace_pre : ∀ i ∈ states, i < idxHat → (stateOf i).Tightens ρHatPre)
    (hTrace_prop : ∀ i ∈ states, i < idxHat → ∀ c C_cont, c ∉ I →
      (stateOf i).varidx = some c → (stateOf i).reason = some C_cont →
      predIdx i ∈ states ∧ predIdx i < i ∧
        PropagatesStep I C_cont (stateOf (predIdx i)) (stateOf i) c)
    (hContOriginℓ : ∀ i ∈ states, i < idxHat → ∀ c ∉ I, (stateOf i).ℓ c ≠ ℓG c →
      ∃ k ∈ states, k ≤ i ∧ (stateOf k).varidx = some c ∧
        (∃ C_c, (stateOf k).reason = some C_c ∧ 0 < C_c.a c) ∧
        (stateOf k).ℓ c = (stateOf i).ℓ c)
    (hContOriginU : ∀ i ∈ states, i < idxHat → ∀ c ∉ I, (stateOf i).u c ≠ uG c →
      ∃ k ∈ states, k ≤ i ∧ (stateOf k).varidx = some c ∧
        (∃ C_c, (stateOf k).reason = some C_c ∧ C_c.a c < 0) ∧
        (stateOf k).u c = (stateOf i).u c)
    (hPreOriginℓ : ∀ c ∉ I, ρHatPre.ℓ c ≠ ℓG c →
      ∃ k ∈ states, k < idxHat ∧ (stateOf k).varidx = some c ∧
        (∃ C_c, (stateOf k).reason = some C_c ∧ 0 < C_c.a c) ∧
        (stateOf k).ℓ c = ρHatPre.ℓ c)
    (hPreOriginU : ∀ c ∉ I, ρHatPre.u c ≠ uG c →
      ∃ k ∈ states, k < idxHat ∧ (stateOf k).varidx = some c ∧
        (∃ C_c, (stateOf k).reason = some C_c ∧ C_c.a c < 0) ∧
        (stateOf k).u c = ρHatPre.u c) :
    ∀ (fuel : ℕ) (idx : StateIndex) (C : LinearConstraint n),
      (states.filter (· < idx)).card ≤ fuel →
      (idx = idxHat ∨ idx ∈ states) → idx ≤ idxHat →
      ((idx = idxHat ∧ C = C_reason) ∨
        (∃ c_prev ∉ I, (stateOf idx).varidx = some c_prev ∧ C.a c_prev = 0)) →
      (∀ x ∈ X, C.Satisfies x) →
      PropagatesStep I C (hybridState I ρHatPre (stateOf idx))
        (hybridState I (stateOf idxHat) (stateOf idx)) r →
      ∀ C', reduceMixedContSteps fuel I ℓG uG states stateOf ρHatPre idx C = .reducedReason C' →
        PropagatesStep I (weakenCont I ℓG uG C') ρHatPre (stateOf idxHat) r ∧
          ∀ s ∉ I, termMaxAct (C'.a s) (ℓG s) (uG s) < ⊤ := by
  have hboxHatPre := (propagatesStep_iff.mp hProp0).1
  have hboxHatPost := (propagatesStep_iff.mp hProp0).2.1
  have hotherHat := (propagatesStep_iff.mp hProp0).2.2.2.2.1
  intro fuel; induction fuel with
  | zero =>
    intro idx C hcard hidx_mem hidx_le hInv _ hProp_idx C' heq
    rw [reduceMixedContSteps_zero] at heq; cases heq
    have hnr_empty : nonRelaxableContVars I C ℓG uG (stateOf idx) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro c hc
      rcases contReasonPreds_nonempty_of_nonRelaxable hr hotherHat hidx_mem hidx_le hInv
          hContOriginℓ hContOriginU hPreOriginℓ hPreOriginU ⟨c, hc⟩ with ⟨k, hk⟩
      rcases mem_contReasonPreds_iff.mp hk with ⟨hk_st, hk_lt, _⟩
      have hpos : 0 < (states.filter (· < idx)).card :=
        Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨hk_st, hk_lt⟩⟩
      omega
    exact weakenCont_preserves_propagates hboxG hboxHatPre hboxHatPost hr hotherHat
      hnr_empty hProp_idx
  | succ k ih =>
    intro idx C hcard hidx_mem hidx_le hInv hC hProp_idx C'' heq
    rw [reduceMixedContSteps_succ] at heq
    by_cases hnr : (nonRelaxableContVars I C ℓG uG (stateOf idx)).Nonempty
    · rw [dite_eq_left_of_eq_true (eq_true hnr)] at heq
      let S := contReasonPreds I ℓG uG states stateOf idx C
      have hS : S.Nonempty := contReasonPreds_nonempty_of_nonRelaxable hr hotherHat hidx_mem hidx_le
        hInv hContOriginℓ hContOriginU hPreOriginℓ hPreOriginU hnr
      rw [dite_eq_left_of_eq_true (eq_true hS)] at heq
      let idx' := S.max' hS
      let c := ((stateOf idx').varidx).getD hnr.choose
      let C_cont := ((stateOf idx').reason).getD C
      let C' := resolve C C_cont c
      rcases mem_contReasonPreds_iff.mp (Finset.max'_mem S hS) with
        ⟨hidx'_st, hidx'_lt, c₀, hc₀_nr, hvar₀, C_r, hC_r, hmul₀⟩
      have hc_eq : c = c₀ := by dsimp [c]; rw [hvar₀, Option.getD_some]
      have hC_cont_eq : C_cont = C_r := by dsimp [C_cont]; rw [hC_r, Option.getD_some]
      have hvar_idx' : (stateOf idx').varidx = some c := hc_eq ▸ hvar₀
      have hreas_idx' : (stateOf idx').reason = some C_cont := hC_cont_eq ▸ hC_r
      have hcnr_idx' : c ∈ nonRelaxableContVars I C ℓG uG (stateOf idx') := hc_eq ▸ hc₀_nr
      have hmul_neg : C.a c * C_cont.a c < 0 := hc_eq ▸ hC_cont_eq ▸ hmul₀
      rcases mem_nonRelaxableContVars_iff.mp hcnr_idx' with ⟨hcI, hnr_c_idx'⟩
      have hcr : c ≠ r := fun h ↦ hcI (h ▸ hr)
      have hidx'_lt_hat : idx' < idxHat := lt_of_lt_of_le hidx'_lt hidx_le
      have hbox_idx' := (hState_box idx' hidx'_st hidx'_lt_hat).2
      have hsub : states.filter (· < idx') ⊆ states.filter (· < idx) := fun j hj ↦
        Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp hj).1, lt_trans (Finset.mem_filter.mp hj).2 hidx'_lt⟩
      have hne : states.filter (· < idx') ≠ states.filter (· < idx) := fun heqf ↦ by
        have hmem : idx' ∈ states.filter (· < idx') :=
          heqf ▸ Finset.mem_filter.mpr ⟨hidx'_st, hidx'_lt⟩
        exact lt_irrefl idx' (Finset.mem_filter.mp hmem).2
      have hcard' : (states.filter (· < idx')).card ≤ k := by
        have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
        omega
      by_cases hinf : IsInfeasible C' ρHatPre
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hinf)] at heq; cases heq
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hinf)] at heq
        rcases hTrace_prop idx' hidx'_st hidx'_lt_hat c C_cont hcI hvar_idx' hreas_idx' with
          ⟨hpred_st, hpred_lt, hpropCont⟩
        let ρ₂Pre := hybridState I ρHatPre (stateOf idx')
        let ρ₂Post := hybridState I (stateOf idxHat) (stateOf idx')
        have hProp_idx' : PropagatesStep I C ρ₂Pre ρ₂Post r :=
          propagatesStep_hybrid_transfer hr hbox_idx' hotherHat
            (fun d hdI ↦ termMaxAct_eq_of_cont_max hr hboxHatPre hotherHat hidx_mem hidx_le hInv
              hState_box hTrace_tight hTrace_pre hContOriginℓ hContOriginU hPreOriginℓ hPreOriginU
              hS hdI)
            hProp_idx
        have hbox₂Pre := (propagatesStep_iff.mp hProp_idx').1
        have hbox₂Post := (propagatesStep_iff.mp hProp_idx').2.1
        have hres₂ := (propagatesStep_iff.mp hProp_idx').2.2.2.1
        have hother₂ := (propagatesStep_iff.mp hProp_idx').2.2.2.2.1
        have htight_pre := hTrace_pre idx' hidx'_st hidx'_lt_hat
        have htight₂ : (stateOf idx').Tightens ρ₂Pre := cont_tightens_hybridState htight_pre
        have hbin₂ : ρ₂Pre.Tightens ρHatPre := hybridState_tightens_bin htight_pre
        have hnr_ρ₂ : IsNonRelaxable C ℓG uG ρ₂Pre c := by
          rw [isNonRelaxable_iff] at hnr_c_idx' ⊢; intro hrel
          apply hnr_c_idx'
          rw [isRelaxable_iff] at hrel ⊢
          rcases hrel with h0 | ⟨hpos, hu⟩ | ⟨hneg, hℓ⟩
          · exact Or.inl h0
          · exact Or.inr (Or.inl ⟨hpos, by rwa [hybridState_u_of_notMem _ _ hcI] at hu⟩)
          · exact Or.inr (Or.inr ⟨hneg, by rwa [hybridState_ℓ_of_notMem _ _ hcI] at hℓ⟩)
        have hactive : (C.a c < 0 → ρ₂Pre.ℓ c = (stateOf idx').ℓ c ∧ 0 < C_cont.a c) ∧
            (0 < C.a c → ρ₂Pre.u c = (stateOf idx').u c ∧ C_cont.a c < 0) :=
          ⟨fun hc_neg ↦
              ⟨hybridState_ℓ_of_notMem _ _ hcI, pos_of_mul_neg_right hmul_neg (le_of_lt hc_neg)⟩,
           fun hc_pos ↦
              ⟨hybridState_u_of_notMem _ _ hcI, neg_of_mul_neg_right hmul_neg (le_of_lt hc_pos)⟩⟩
        have hC'_c : C'.a c = 0 := resolve_a_self_of_mul_nonpos (le_of_lt hmul_neg)
        have hC'_valid : ∀ x ∈ X, C'.Satisfies x := fun x hx ↦
          resolve_satisfies c (hC x hx) (hReasons idx' hidx'_st C_cont hreas_idx' x hx)
        have hfeas_C' : IsFeasible C' ρ₂Pre := by
          by_contra hnot
          exact hinf (isInfeasible_of_tightens hbin₂ hboxHatPre (not_isFeasible_iff.mp hnot))
        have hres_C' : resMaxAct C' ρ₂Pre r < ⊤ :=
          (remove_continuous_var_from_reason hcI hcr hpropCont htight₂ hbox₂Pre hnr_ρ₂ hactive
            hres₂).1
        have hbdsI_ρ₂ : ∀ j ∈ I,
            (ρ₂Pre.ℓ j = 0 ∨ ρ₂Pre.ℓ j = 1) ∧ (ρ₂Pre.u j = 0 ∨ ρ₂Pre.u j = 1) := fun j hj ↦ by
          simpa [ρ₂Pre, hybridState, hj] using hbdsI j hj
        rcases binary_prop_endpoints hr hbdsI_ρ₂ hProp_idx' with ⟨⟨hℓr, hur⟩, hpb_dir⟩
        have hProp_C' : PropagatesStep I C' ρ₂Pre ρ₂Post r := by
          rcases hpb_dir with ⟨ha_pos, hℓp, hup, hpb_gt⟩ | ⟨ha_neg, hℓp, hup, hpb_lt⟩
          · by_cases hagg_pos : 0 < C'.a r
            · have hpb_le := (propBound_le_resolve_of_propagatesStep_pos hcI hcr hpropCont htight₂
                hProp_idx' hnr_ρ₂ hactive ha_pos (fun _ ↦ Or.inr ⟨0, by simpa using hℓr⟩)
                hagg_pos).1
              exact binary_prop_of_pb_pos hr hbox₂Pre hbox₂Post hfeas_C' hres_C' hother₂
                hℓr hur hℓp hup hagg_pos (lt_of_lt_of_le hpb_gt hpb_le)
            · exfalso
              have hinf₂ := rem_infeasible_of_sign_change_pos hcI hcr hpropCont htight₂ hbox₂Pre
                hnr_ρ₂ hactive hres₂ ha_pos hℓr (hur ▸ by norm_num : (0 : EReal) ≤ ρ₂Pre.u r)
                hpb_gt (not_lt.mp hagg_pos)
              exact hinf (isInfeasible_of_tightens hbin₂ hboxHatPre hinf₂)
          · by_cases hagg_neg : C'.a r < 0
            · have hpb_le := (resolve_le_propBound_of_propagatesStep_neg hcI hcr hpropCont htight₂
                hProp_idx' hnr_ρ₂ hactive ha_neg (fun _ ↦ Or.inr ⟨1, by simpa using hur⟩)
                hagg_neg).1
              exact binary_prop_of_pb_neg hr hbox₂Pre hbox₂Post hfeas_C' hres_C' hother₂
                hℓr hur hℓp hup hagg_neg (lt_of_le_of_lt hpb_le hpb_lt)
            · exfalso
              have hinf₂ := rem_infeasible_of_sign_change_neg hcI hcr hpropCont htight₂ hbox₂Pre
                hnr_ρ₂ hactive hres₂ ha_neg (hℓr ▸ by norm_num : ρ₂Pre.ℓ r ≤ (1 : EReal)) hur
                hpb_lt (not_lt.mp hagg_neg)
              exact hinf (isInfeasible_of_tightens hbin₂ hboxHatPre hinf₂)
        exact ih idx' C' hcard' (Or.inr hidx'_st) (le_of_lt hidx'_lt_hat)
          (Or.inr ⟨c, hcI, hvar_idx', hC'_c⟩) hC'_valid hProp_C' C'' heq
    · rw [dite_eq_right_of_eq_false (eq_false hnr)] at heq; cases heq
      exact weakenCont_preserves_propagates hboxG hboxHatPre hboxHatPost hr hotherHat
        (Finset.not_nonempty_iff_eq_empty.mp hnr) hProp_idx

/-- Full Algorithm 3 reduction (`\label{algo:ReduceMixed}`, `mixedbinary.tex:147-173`): eliminates
non-relaxable continuous variables via `reduceMixedCont` (returning any early conflict infeasible in
`ρHatPre`), weakens residual continuous variables, leaves tight binary propagations unchanged, and
otherwise reduces non-tight binary propagations via `cMIRReduceMixed`. -/
noncomputable def reduceMixedBinary {n : Type*} [Fintype n] (I : Set n)
    (ℓG uG : n → EReal) (states : Finset StateIndex) (stateOf : StateIndex → NodeState n)
    (ρHatPre : NodeState n) (idxHat : StateIndex) (C_reason : LinearConstraint n) (r : n) :
    ReduceMixedResult n :=
  match reduceMixedCont I ℓG uG states stateOf ρHatPre idxHat C_reason with
  | .earlyConflict C' => .earlyConflict C'
  | .reducedReason C_bin =>
    @ite _ (IsTightProp I C_bin ρHatPre r) (Classical.propDecidable _)
      (.reducedReason C_bin) (.reducedReason (cMIRReduceMixed I C_bin ρHatPre r))

lemma reduceMixedBinary_def {n : Type*} [Fintype n] (I : Set n)
    (ℓG uG : n → EReal) (states : Finset StateIndex) (stateOf : StateIndex → NodeState n)
    (ρHatPre : NodeState n) (idxHat : StateIndex) (C_reason : LinearConstraint n) (r : n) :
    reduceMixedBinary I ℓG uG states stateOf ρHatPre idxHat C_reason r =
      match reduceMixedCont I ℓG uG states stateOf ρHatPre idxHat C_reason with
      | .earlyConflict C' => .earlyConflict C'
      | .reducedReason C_bin =>
        @ite _ (IsTightProp I C_bin ρHatPre r) (Classical.propDecidable _)
          (.reducedReason C_bin) (.reducedReason (cMIRReduceMixed I C_bin ρHatPre r)) := by rfl

private lemma resolve_comm_mixed {n : Type*} (A B : LinearConstraint n) (r : n) :
    resolve A B r = resolve B A r := by
  ext <;> simp [add_comm]

/-- End-to-end soundness of Algorithm 3 (`\label{algo:ReduceMixed}`, `mixedbinary.tex:147-173`):
for any valid mixed-binary propagation trace up to `idxHat` where `C_reason` propagates binary
variable `r ∈ I` from `ρHatPre` to `stateOf idxHat`, `reduceMixedBinary` returns either an early
conflict infeasible in `ρHatPre` or a constraint valid on `X` supported purely on `I` whose
resolution with any conflict constraint feasible in `ρHatPre` and infeasible in `stateOf idxHat` is
infeasible in `ρHatPre`. Holds for arbitrary extended continuous global bounds `(ℓG, uG)` (including
`±∞`) and two-sided continuous tightenings. -/
theorem reduceMixedBinary_sound {n : Type*} [Fintype n] {I : Set n} {ℓG uG : n → EReal}
    (hboxG : IsExtendedBox ℓG uG) {states : Finset StateIndex}
    {stateOf : StateIndex → NodeState n} {predIdx : StateIndex → StateIndex}
    {ρHatPre : NodeState n} {idxHat : StateIndex} {C_reason : LinearConstraint n} {r : n}
    (hr : r ∈ I)
    (hbdsI : ∀ j ∈ I, (ρHatPre.ℓ j = 0 ∨ ρHatPre.ℓ j = 1) ∧ (ρHatPre.u j = 0 ∨ ρHatPre.u j = 1))
    (hProp0 : PropagatesStep I C_reason ρHatPre (stateOf idxHat) r)
    {X : Set (n → ℝ)} (hX_box : X ⊆ boundBox ℓG uG)
    (hX_bin : ∀ x ∈ X, ∀ j ∈ I, IsBinary (x j))
    (hReason0 : ∀ x ∈ X, C_reason.Satisfies x)
    (hReasons : ∀ i ∈ states, ∀ C_cont, (stateOf i).reason = some C_cont →
      ∀ x ∈ X, C_cont.Satisfies x)
    (hState_box : ∀ i ∈ states, i < idxHat →
      (NodeState.ofBounds ℓG uG).Tightens (stateOf i) ∧ IsExtendedBox (stateOf i).ℓ (stateOf i).u)
    (hTrace_tight : ∀ i ∈ states, ∀ j ∈ states, i ≤ j → j < idxHat →
      (stateOf i).Tightens (stateOf j))
    (hTrace_pre : ∀ i ∈ states, i < idxHat → (stateOf i).Tightens ρHatPre)
    (hTrace_prop : ∀ i ∈ states, i < idxHat → ∀ c C_cont, c ∉ I →
      (stateOf i).varidx = some c → (stateOf i).reason = some C_cont →
      predIdx i ∈ states ∧ predIdx i < i ∧
        PropagatesStep I C_cont (stateOf (predIdx i)) (stateOf i) c)
    (hContOriginℓ : ∀ i ∈ states, i < idxHat → ∀ c ∉ I, (stateOf i).ℓ c ≠ ℓG c →
      ∃ k ∈ states, k ≤ i ∧ (stateOf k).varidx = some c ∧
        (∃ C_c, (stateOf k).reason = some C_c ∧ 0 < C_c.a c) ∧
        (stateOf k).ℓ c = (stateOf i).ℓ c)
    (hContOriginU : ∀ i ∈ states, i < idxHat → ∀ c ∉ I, (stateOf i).u c ≠ uG c →
      ∃ k ∈ states, k ≤ i ∧ (stateOf k).varidx = some c ∧
        (∃ C_c, (stateOf k).reason = some C_c ∧ C_c.a c < 0) ∧
        (stateOf k).u c = (stateOf i).u c)
    (hPreOriginℓ : ∀ c ∉ I, ρHatPre.ℓ c ≠ ℓG c →
      ∃ k ∈ states, k < idxHat ∧ (stateOf k).varidx = some c ∧
        (∃ C_c, (stateOf k).reason = some C_c ∧ 0 < C_c.a c) ∧
        (stateOf k).ℓ c = ρHatPre.ℓ c)
    (hPreOriginU : ∀ c ∉ I, ρHatPre.u c ≠ uG c →
      ∃ k ∈ states, k < idxHat ∧ (stateOf k).varidx = some c ∧
        (∃ C_c, (stateOf k).reason = some C_c ∧ C_c.a c < 0) ∧
        (stateOf k).u c = ρHatPre.u c) :
    (∀ x ∈ X,
      (reduceMixedBinary I ℓG uG states stateOf ρHatPre idxHat C_reason r).constraint.Satisfies
        x) ∧
    (∀ C_confl',
      reduceMixedBinary I ℓG uG states stateOf ρHatPre idxHat C_reason r =
          .earlyConflict C_confl' →
        IsInfeasible C_confl' ρHatPre) ∧
    (∀ C_red,
      reduceMixedBinary I ℓG uG states stateOf ρHatPre idxHat C_reason r =
          .reducedReason C_red →
        (∀ j ∉ I, C_red.a j = 0) ∧
        ∀ {Cconfl : LinearConstraint n}, IsFeasible Cconfl ρHatPre →
          IsInfeasible Cconfl (stateOf idxHat) →
          IsInfeasible (resolve Cconfl C_red r) ρHatPre) := by
  have hProp_start : PropagatesStep I C_reason (hybridState I ρHatPre (stateOf idxHat))
      (hybridState I (stateOf idxHat) (stateOf idxHat)) r := by
    have h1 := hybridState_eq_of_cont_eq (ρ₁ := ρHatPre) (ρ₂ := stateOf idxHat) fun j hj ↦
      (propagatesStep_iff.mp hProp0).2.2.2.2.1 j fun h ↦ hj (h ▸ hr)
    have h2 : (hybridState I (stateOf idxHat) (stateOf idxHat)).ℓ = (stateOf idxHat).ℓ ∧
        (hybridState I (stateOf idxHat) (stateOf idxHat)).u = (stateOf idxHat).u := by
      constructor <;> funext j <;> by_cases hj : j ∈ I <;> simp [hybridState]
    exact propagatesStep_congr_bounds h1.1 h1.2 h2.1 h2.2 hProp0
  have hLoop : ∀ C_mid,
      reduceMixedContLoop I ℓG uG states stateOf ρHatPre idxHat C_reason =
          .reducedReason C_mid →
        PropagatesStep I (weakenCont I ℓG uG C_mid) ρHatPre (stateOf idxHat) r ∧
          ∀ s ∉ I, termMaxAct (C_mid.a s) (ℓG s) (uG s) < ⊤ := fun C_mid hL ↦
    reduceMixedContSteps_propagates hboxG hr hbdsI hProp0 hReasons hState_box
      hTrace_tight hTrace_pre hTrace_prop hContOriginℓ hContOriginU hPreOriginℓ hPreOriginU
      states.card idxHat C_reason (Finset.card_filter_le _ _) (Or.inl rfl) le_rfl
      (Or.inl ⟨rfl, rfl⟩) hReason0 hProp_start C_mid
        (reduceMixedContLoop_def I ℓG uG states stateOf ρHatPre idxHat C_reason ▸ hL)
  have hcont := reduceMixedCont_sound hboxG (ρHatPre := ρHatPre) (idxHat := idxHat)
    hX_box hReason0 hReasons fun C' hL ↦ (hLoop C' hL).2
  cases hC : reduceMixedCont I ℓG uG states stateOf ρHatPre idxHat C_reason with
  | earlyConflict C' =>
    have h1 := hcont.1; rw [hC] at h1
    have h2 := hcont.2.1 C' hC
    simp only [reduceMixedBinary_def, hC]
    exact ⟨h1, (fun _ h ↦ by cases h; exact h2), (fun _ h ↦ by cases h)⟩
  | reducedReason C_bin =>
    have hvalid_bin : ∀ x ∈ X, C_bin.Satisfies x := by
      have h1 := hcont.1
      rw [hC, ReduceMixedResult.constraint_reducedReason] at h1
      exact h1
    have hsupp_bin : ∀ j ∉ I, C_bin.a j = 0 := hcont.2.2 C_bin hC
    have hprop_bin : PropagatesStep I C_bin ρHatPre (stateOf idxHat) r := by
      rw [reduceMixedCont_def] at hC
      cases hL : reduceMixedContLoop I ℓG uG states stateOf ρHatPre idxHat C_reason with
      | earlyConflict C' => rw [hL] at hC; cases hC
      | reducedReason C_mid => rw [hL] at hC; cases hC; exact (hLoop C_mid hL).1
    simp only [reduceMixedBinary_def, hC]
    by_cases htight : IsTightProp I C_bin ρHatPre r
    · rw [ite_eq_left_of_eq_true _ _ (eq_true htight)]
      simp only [ReduceMixedResult.constraint_reducedReason]
      refine ⟨hvalid_bin, (fun _ h ↦ by cases h), fun C_red h ↦ ?_⟩
      cases h
      refine ⟨hsupp_bin, fun {Cconfl} hfeas hinf ↦ ?_⟩
      rw [resolve_comm_mixed]
      exact (tight_prop_resolution (propagatesTightlyStep_iff.mpr ⟨hprop_bin, htight⟩)
        hfeas hinf).2.1
    · rw [ite_eq_right_of_eq_false _ _ (eq_false htight)]
      simp only [ReduceMixedResult.constraint_reducedReason]
      have hmir := cMIRReduceMixed_valid_and_infeasible hr hsupp_bin hbdsI hprop_bin htight
      refine ⟨fun x hx ↦ hmir.2.1 x (hX_bin x hx) (hvalid_bin x hx),
        (fun _ h ↦ by cases h), fun C_red h ↦ ?_⟩
      cases h
      exact ⟨hmir.1, fun {Cconfl} hfeas hinf ↦ hmir.2.2 hfeas hinf⟩

end Papers.arxiv_2410_15110
