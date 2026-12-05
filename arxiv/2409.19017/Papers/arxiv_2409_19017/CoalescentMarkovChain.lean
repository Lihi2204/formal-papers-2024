module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarah Cannon, Daryl DeFord, Moon Duchin,
   "Repetition effects in a Sequential Monte Carlo sampler", arXiv:2409.19017,
   https://arxiv.org/abs/2409.19017v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_2409_19017.DescendancyDiagrams
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Wright–Fisher Lineage Coalescence, One-Step Probabilities, and the Active-Node Markov Chain

This module formalizes the Wright–Fisher lineage distinctness probabilities, the scaled coalescence
exponential limit, the exact one-step active-node conditional expectation and inclusion-exclusion
transition probabilities (Lemma 2.1), and the absorbing Markov chain formulation for $A(S, k)$ on
uniform descendancy diagrams under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2409_19017.ancestorAt_ne_iff_forall_le`,
  `Papers.arxiv_2409_19017.uniformDiagramProb_injective_ancestorAt`,
  `Papers.arxiv_2409_19017.uniformDiagramProb_ancestorAt_ne`,
  `Papers.arxiv_2409_19017.tendsto_lineage_coalescence_exp`,
  `Papers.arxiv_2409_19017.tsum_collision_time_two_eq`: Wright–Fisher pairwise and $\ell$-lineage
  non-coalescence probabilities, scaled exponential limit with rate $\ell(\ell - 1)/2$, and
  expected pairwise collision time $S$.
- `Papers.arxiv_2409_19017.oneStepProb`,
  `Papers.arxiv_2409_19017.sum_card_image_div_card_eq`,
  `Papers.arxiv_2409_19017.card_filter_card_image_eq_div_card`,
  `Papers.arxiv_2409_19017.uniformCondProb`,
  `Papers.arxiv_2409_19017.uniformCondExpActiveCount`,
  `Papers.arxiv_2409_19017.activeCount_prob_pos`,
  `Papers.arxiv_2409_19017.uniformCondExpActiveCount_succ`,
  `Papers.arxiv_2409_19017.uniformCondProb_activeCount_succ`,
  `Papers.arxiv_2409_19017.expectedActiveCount_succ_eq`: exact one-step conditional expectation
  $S - S(1 - 1/S)^t$, inclusion-exclusion transition probability $P(v, t, S)$, positivity of
  conditioning events, and unconditional tower identity.
- `Papers.arxiv_2409_19017.transitionMatrix`,
  `Papers.arxiv_2409_19017.uniformDiagramProb_activeCount_eq_transitionMatrix_pow`,
  `Papers.arxiv_2409_19017.expectedSurvivingAncestors_eq_vecMul_dotProduct`,
  `Papers.arxiv_2409_19017.transitionMatrix_three_eq`,
  `Papers.arxiv_2409_19017.expectedSurvivingAncestors_three_three`,
  `Papers.arxiv_2409_19017.literalTransitionMatrix`,
  `Papers.arxiv_2409_19017.literalTransitionMatrix_three_vecMul_dotProduct_ne`: row-stochastic
  lower-triangular Markov transition matrix $M$, exact matrix power law for $A(S, k)$, explicit
  $S = 3, k = 3$ evaluation $A(3, 3) = 19/9$, and swapped-index discrepancy witness.

## Source correspondence

- `aoas-template.tex` (`arXiv:2409.19017v1`):
  - Section 2.1 setup and Section 2.2 remark (lines 294–296, 520–525):
    `ancestorAt_ne_iff_forall_le`, `uniformDiagramProb_injective_ancestorAt`,
    `uniformDiagramProb_ancestorAt_ne`, `tendsto_lineage_coalescence_exp`,
    `tsum_collision_time_two_eq`.
  - Section 2.1, Lemma 2.1 (`\label{lem:onestep}`, lines 299–310): `oneStepProb`,
    `sum_card_image_div_card_eq`, `card_filter_card_image_eq_div_card`,
    `uniformCondExpActiveCount_succ`, `uniformCondProb_activeCount_succ`,
    `expectedActiveCount_succ_eq`.
  - Section 2.1, Markov chain formulation and $S = 3, k = 3$ example (lines 314–321):
    `transitionMatrix`, `uniformDiagramProb_activeCount_eq_transitionMatrix_pow`,
    `expectedSurvivingAncestors_eq_vecMul_dotProduct`, `transitionMatrix_three_eq`,
    `expectedSurvivingAncestors_three_three`.

## Formalization Notes

- In `arXiv:2409.19017v1`, Section 2.1 (line 314), the Markov transition matrix is written as
  $M_{i,j} = P(i, j, s)$ for $i \ge j$ and $0$ for $i < j$, where Lemma 2.1 (`\label{lem:onestep}`,
  line 302) defines $P(v, t, S)$ as the probability of transitioning from $t$ active nodes at
  level $i$ to $v$ active nodes at level $i + 1$. Because $M$ acts on row distributions from the
  right in $A(S, k) = [0, \dots, 0, 1]\, M^{k - 2}\, [1, 2, \dots, S]^T$ and the displayed $S = 3$
  matrix on lines 316–320 is lower-triangular and row-stochastic with third row
  $[1/9, 6/9, 2/9] = [P(1, 3, 3), P(2, 3, 3), P(3, 3, 3)]$, the intended $(i, j)$ entry for
  $i \ge j$ is $P(j, i, S)$ (`transitionMatrix`). Evaluating the literal unswapped formula
  `literalTransitionMatrix` gives $P(v, t, S) = 0$ whenever $1 \le t < v$
  (`oneStepProb_eq_zero_of_lt`), yielding `literalTransitionMatrix 3 2 0 = 0 ≠ 1 / 9` and matrix
  product $2/3 \ne 19/9 = A(3, 3)$ (`literalTransitionMatrix_three_vecMul_dotProduct_ne`).
-/

@[expose] public section

open Filter MeasureTheory Topology
open scoped ENNReal NNReal Matrix

namespace Papers.arxiv_2409_19017

/-! ### 1. Restriction Equivalences, Wright–Fisher Distinctness & Coalescence Limit -/

/-- Splits maps `Fin S → Fin S` into restrictions to `U` and to `{x : Fin S // x ∉ U}`. -/
private def restrictFinsetEquiv {S : ℕ} (U : Finset (Fin S)) :
    (Fin S → Fin S) ≃ (U → Fin S) × ({x : Fin S // x ∉ U} → Fin S) where
  toFun f := (fun x ↦ f x.1, fun x ↦ f x.1)
  invFun p x := if hx : x ∈ U then p.1 ⟨x, hx⟩ else p.2 ⟨x, hx⟩
  left_inv f := by funext x; dsimp; split_ifs <;> rfl
  right_inv p := by
    rcases p with ⟨f₁, f₂⟩
    refine Prod.ext (funext fun x ↦ ?_) (funext fun x ↦ ?_)
    · dsimp
      split_ifs with h
      · rfl
      · exact (h x.2).elim
    · dsimp
      split_ifs with h
      · exact (x.2 h).elim
      · rfl

private lemma card_filter_restrict_finset {S : ℕ} (U : Finset (Fin S)) (R : (U → Fin S) → Prop)
    [DecidablePred R] :
    (Finset.univ.filter (fun f : Fin S → Fin S ↦ R (fun x : U ↦ f x.1))).card =
      (Finset.univ.filter R).card * S ^ (S - U.card) := by
  simp only [Finset.card_filter]
  have heq : (∑ f : Fin S → Fin S, if R (fun x : U ↦ f x.1) then 1 else 0) =
      ∑ p : (U → Fin S) × ({x : Fin S // x ∉ U} → Fin S), if R p.1 then 1 else 0 :=
    Equiv.sum_comp (restrictFinsetEquiv U) (fun p ↦ if R p.1 then 1 else 0)
  rw [heq, Fintype.sum_prod_type]
  have hinner : ∀ x : U → Fin S,
      (∑ _ : {x : Fin S // x ∉ U} → Fin S, if R x then 1 else 0) =
        (if R x then 1 else 0) * S ^ (S - U.card) := by
    intro x
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_fun,
      Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, mul_comm]
  simp_rw [hinner, ← Finset.sum_mul]

private lemma image_eq_univ_image_restrict {S : ℕ} (U : Finset (Fin S)) (f : Fin S → Fin S) :
    U.image f = Finset.univ.image (fun x : U ↦ f x.1) := by
  ext w; simp only [Finset.mem_image, Finset.mem_univ, true_and, Subtype.exists, exists_prop]

private lemma card_filter_injective_comp_eq (S ℓ : ℕ) (g : Fin ℓ ↪ Fin S) :
    (Finset.univ.filter (fun f : Fin S → Fin S ↦ Function.Injective (f ∘ g))).card =
      S.descFactorial ℓ * S ^ (S - ℓ) := by
  let U : Finset (Fin S) := Finset.univ.map g
  have hU_card : U.card = ℓ := by simp [U]
  let gEquiv : Fin ℓ ≃ U :=
    { toFun := fun r ↦ ⟨g r, Finset.mem_map.mpr ⟨r, Finset.mem_univ r, rfl⟩⟩
      invFun := fun x ↦ (Finset.mem_map.mp x.2).choose
      left_inv := fun r ↦
        g.injective
          (Finset.mem_map.mp (Finset.mem_map.mpr ⟨r, Finset.mem_univ r, rfl⟩)).choose_spec.2
      right_inv := fun x ↦ Subtype.ext (Finset.mem_map.mp x.2).choose_spec.2 }
  have hinj_iff : ∀ f : Fin S → Fin S,
      Function.Injective (f ∘ g) ↔ Function.Injective (fun x : U ↦ f x.1) :=
    fun f ↦ gEquiv.injective_comp (f := fun x : U ↦ f x.1)
  simp_rw [hinj_iff]
  rw [card_filter_restrict_finset U Function.Injective, hU_card]
  have hcard_emb : (Finset.univ.filter (fun h : U → Fin S ↦ Function.Injective h)).card =
      S.descFactorial ℓ := by
    rw [← Fintype.card_subtype]
    have e : {h : U → Fin S // Function.Injective h} ≃ (U ↪ Fin S) :=
      ⟨fun h ↦ ⟨h.1, h.2⟩, fun emp ↦ ⟨emp, emp.injective⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [Fintype.card_congr e, Fintype.card_embedding_eq, Fintype.card_coe, hU_card,
      Fintype.card_fin]
  rw [hcard_emb]

private lemma descFactorial_div_pow_eq_prod_Ico {S ℓ : ℕ} (hS : 1 ≤ S) :
    (S.descFactorial ℓ : ℝ) / (S : ℝ) ^ ℓ = ∏ r ∈ Finset.Ico 1 ℓ, (1 - (r : ℝ) / (S : ℝ)) := by
  have hS0 : (S : ℝ) ≠ 0 := by positivity
  induction ℓ with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simp [hS0]
    | succ n =>
      by_cases hle : n + 1 ≤ S
      · rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub hle, pow_succ]
        have hsplit : ((S : ℝ) - ((n + 1 : ℕ) : ℝ)) * (S.descFactorial (n + 1) : ℝ) /
              ((S : ℝ) ^ (n + 1) * (S : ℝ)) =
            ((S.descFactorial (n + 1) : ℝ) / (S : ℝ) ^ (n + 1)) *
              (1 - ((n + 1 : ℕ) : ℝ) / (S : ℝ)) := by field_simp [hS0]
        rw [hsplit, ih, Finset.prod_Ico_succ_top (by omega : 1 ≤ n + 1)]
      · have hlt : S < n + 1 + 1 := by omega
        rw [Nat.descFactorial_of_lt hlt, Nat.cast_zero, zero_div]
        symm
        exact Finset.prod_eq_zero (Finset.mem_Ico.mpr ⟨hS, hlt⟩) (by rw [div_self hS0, sub_self])

/-- Two bottom-level nodes `u` and `v` have distinct ancestors at level `1 + m` if and only if
their ancestors remain distinct at every intermediate level `1 + r` for `r ≤ m`. -/
theorem ancestorAt_ne_iff_forall_le {S k : ℕ} (D : DescendancyDiagram S k) (u v : Fin S)
    (m : ℕ) :
    ancestorAt D (1 + m) u ≠ ancestorAt D (1 + m) v ↔
      ∀ r ≤ m, ancestorAt D (1 + r) u ≠ ancestorAt D (1 + r) v := by
  refine ⟨fun hne r hr heq ↦ ?_, fun h ↦ h m le_rfl⟩
  obtain ⟨g, hg⟩ := exists_map_ancestorAt_eq D (by omega : 1 ≤ 1 + r) (by omega : 1 + r ≤ 1 + m)
  exact hne (by rw [hg u, hg v, heq])

/-- Probability that $\ell$ distinct bottom-level lineages `u : Fin ℓ ↪ Fin S` remain pairwise
distinct up to level `1 + m` (`1 + m ≤ k - 1`) in a uniform descendancy diagram. -/
theorem uniformDiagramProb_injective_ancestorAt {S k ℓ : ℕ} (u : Fin ℓ ↪ Fin S) {m : ℕ}
    (hm : 1 + m ≤ k - 1) :
    uniformDiagramProb S k (fun D ↦ Function.Injective (fun r : Fin ℓ ↦ ancestorAt D (1 + m) (u r)))
      = ∏ r ∈ Finset.Ico 1 ℓ, (1 - (r : ℝ) / (S : ℝ)) ^ m := by
  have hm' : m ≤ k - 2 := by omega
  have hcongr0 := uniformDiagramProb_congr (S := S) (k := k)
    (P := fun D ↦ Function.Injective (fun r : Fin ℓ ↦ ancestorAt D (1 + m) (u r)))
    (Q := fun D ↦
      Function.Injective (fun r : Fin ℓ ↦ ancestorAt (truncateDiagram hm' D) (1 + m) (u r)))
    (fun D ↦ by simp [ancestorAt_truncateDiagram hm' D (by omega : 1 + m ≤ m + 1)])
  rw [hcongr0, uniformDiagramProb_truncate hm'
    (fun D₀ ↦ Function.Injective (fun r : Fin ℓ ↦ ancestorAt D₀ (1 + m) (u r)))]
  clear hm hm' k hcongr0
  induction m with
  | zero =>
    have hinj : ∀ D : DescendancyDiagram S 2,
        Function.Injective (fun r : Fin ℓ ↦ ancestorAt D 1 (u r)) := fun _ ↦ u.injective
    have hpos : (0 : ℝ) < (Fintype.card (DescendancyDiagram S 2) : ℝ) := by
      exact_mod_cast card_descendancyDiagram_pos S 2
    rw [uniformDiagramProb_def]
    simp only [Nat.add_zero, hinj, Finset.filter_true, Finset.card_univ, div_self hpos.ne',
      pow_zero, Finset.prod_const_one]
  | succ m ih =>
    cases ℓ with
    | zero =>
      have hinj : ∀ D : DescendancyDiagram S (m + 3),
          Function.Injective (fun r : Fin 0 ↦ ancestorAt D (1 + (m + 1)) (u r)) :=
        fun _ r ↦ Fin.elim0 r
      have hpos : (0 : ℝ) < (Fintype.card (DescendancyDiagram S (m + 3)) : ℝ) := by
        exact_mod_cast card_descendancyDiagram_pos S (m + 3)
      rw [uniformDiagramProb_def]
      simp only [hinj, Finset.filter_true, Finset.card_univ, div_self hpos.ne',
        Finset.Ico_eq_empty_of_le (Nat.zero_le 1), Finset.prod_empty]
    | succ ℓ' =>
      have hS : 1 ≤ S := by have := (u ⟨0, Nat.succ_pos ℓ'⟩).isLt; omega
      have hle_S : ℓ' + 1 ≤ S := by simpa using Fintype.card_le_of_injective u u.injective
      let P₀ : DescendancyDiagram S (m + 2) → Prop :=
        fun D₀ ↦ Function.Injective (fun r : Fin (ℓ' + 1) ↦ ancestorAt D₀ (1 + m) (u r))
      let Q : DescendancyDiagram S (m + 2) → (Fin S → Fin S) → Prop :=
        fun D₀ f ↦ Function.Injective (f ∘ fun r : Fin (ℓ' + 1) ↦ ancestorAt D₀ (1 + m) (u r))
      have hcongr := uniformDiagramProb_congr (S := S) (k := m + 3)
        (P := fun D ↦
          Function.Injective (fun r : Fin (ℓ' + 1) ↦ ancestorAt D (1 + (m + 1)) (u r)))
        (Q := fun D ↦ Q (truncateDiagram (by omega : m ≤ (m + 3) - 2) D) (D.parent ⟨m, by omega⟩))
        (fun D ↦ by
          have heq : (fun r : Fin (ℓ' + 1) ↦ ancestorAt D (1 + (m + 1)) (u r)) =
              (D.parent ⟨m, by omega⟩) ∘ (fun r : Fin (ℓ' + 1) ↦
                ancestorAt (truncateDiagram (by omega : m ≤ (m + 3) - 2) D) (1 + m) (u r)) := by
            funext r
            simpa [show 1 + (m + 1) = m + 2 by omega, show 1 + m = m + 1 by omega] using
              ancestorAt_step_top D (u r)
          rw [heq])
      rw [hcongr, uniformDiagramProb_def, card_filter_stepDiagram S m Q]
      have hfiber : ∀ D₀ : DescendancyDiagram S (m + 2),
          (Finset.univ.filter (fun f : Fin S → Fin S ↦ Q D₀ f)).card =
            if P₀ D₀ then S.descFactorial (ℓ' + 1) * S ^ (S - (ℓ' + 1)) else 0 := by
        intro D₀; split_ifs with hD₀
        · exact card_filter_injective_comp_eq S (ℓ' + 1) ⟨_, hD₀⟩
        · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          exact fun _ _ hf ↦ hD₀ (Function.Injective.of_comp hf)
      simp_rw [hfiber]
      have hsum_flt : (∑ D₀ : DescendancyDiagram S (m + 2),
            if P₀ D₀ then S.descFactorial (ℓ' + 1) * S ^ (S - (ℓ' + 1)) else 0) =
          (Finset.univ.filter P₀).card * (S.descFactorial (ℓ' + 1) * S ^ (S - (ℓ' + 1))) := by
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      have hcard_step : Fintype.card (DescendancyDiagram S (m + 3)) =
          Fintype.card (DescendancyDiagram S (m + 2)) * S ^ S := by
        rw [Fintype.card_congr (stepDiagramEquiv S m), Fintype.card_prod, Fintype.card_fun,
          Fintype.card_fin]
      have hS0 : (S : ℝ) ≠ 0 := by positivity
      have hpow_split : (S : ℝ) ^ S = (S : ℝ) ^ (ℓ' + 1) * (S : ℝ) ^ (S - (ℓ' + 1)) := by
        rw [← pow_add, Nat.add_sub_of_le hle_S]
      rw [hsum_flt, hcard_step, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow,
        Nat.cast_pow, mul_div_mul_comm, ← uniformDiagramProb_def S (m + 2) P₀, ih, hpow_split,
        mul_div_mul_right _ _ (pow_ne_zero _ hS0), descFactorial_div_pow_eq_prod_Ico hS,
        ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun _ _ ↦ (pow_succ _ _).symm

/-- Pairwise lineage non-coalescence probability: two distinct bottom-level nodes `u ≠ v` in
`Fin S` remain in distinct lineages up to level `1 + m` (`1 + m ≤ k - 1`) with probability
`(1 - 1 / S) ^ m`. -/
theorem uniformDiagramProb_ancestorAt_ne {S k : ℕ} {u v : Fin S} (huv : u ≠ v) {m : ℕ}
    (hm : 1 + m ≤ k - 1) :
    uniformDiagramProb S k (fun D ↦ ancestorAt D (1 + m) u ≠ ancestorAt D (1 + m) v) =
      (1 - 1 / (S : ℝ)) ^ m := by
  let emb : Fin 2 ↪ Fin S := ⟨![u, v], fun a b hab ↦ by
    fin_cases a <;> fin_cases b
    · rfl
    · exact (huv hab).elim
    · exact (huv hab.symm).elim
    · rfl⟩
  have hiff : ∀ D : DescendancyDiagram S k,
      (ancestorAt D (1 + m) u ≠ ancestorAt D (1 + m) v) ↔
        Function.Injective (fun r : Fin 2 ↦ ancestorAt D (1 + m) (emb r)) := fun D ↦
    ⟨fun hne a b hab ↦ by
        fin_cases a <;> fin_cases b
        · rfl
        · exact (hne hab).elim
        · exact (hne hab.symm).elim
        · rfl,
      fun hinj heq ↦ Fin.zero_ne_one (hinj heq)⟩
  rw [uniformDiagramProb_congr hiff, uniformDiagramProb_injective_ancestorAt emb hm,
    show Finset.Ico 1 2 = ({1} : Finset ℕ) by decide, Finset.prod_singleton, Nat.cast_one]

private lemma tendsto_one_sub_div_pow_floor (r : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun S : ℕ ↦ (1 - (r : ℝ) / (S : ℝ)) ^ ⌊t * (S : ℝ)⌋₊)
      atTop (𝓝 (Real.exp (-(r : ℝ) * t))) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  · have hfloor_ratio : Tendsto (fun S : ℕ ↦ (⌊t * (S : ℝ)⌋₊ : ℝ) / (S : ℝ)) atTop (𝓝 t) := by
      have hlow : Tendsto (fun S : ℕ ↦ t - 1 / (S : ℝ)) atTop (𝓝 (t - 0)) :=
        tendsto_const_nhds.sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
      rw [sub_zero] at hlow
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
      · filter_upwards [Filter.eventually_ge_atTop 1] with S hS
        have hSpos : (0 : ℝ) < (S : ℝ) := by positivity
        rw [le_div_iff₀ hSpos, sub_mul, div_mul_cancel₀ 1 hSpos.ne']
        exact (Nat.sub_one_lt_floor (t * (S : ℝ))).le
      · filter_upwards [Filter.eventually_ge_atTop 1] with S hS
        have hSpos : (0 : ℝ) < (S : ℝ) := by positivity
        rw [div_le_iff₀ hSpos]; exact Nat.floor_le (mul_nonneg ht hSpos.le)
    have hlog_lim : Tendsto (fun S : ℕ ↦ (S : ℝ) * Real.log (1 - (r : ℝ) / (S : ℝ)))
        atTop (𝓝 (-(r : ℝ))) := by
      have hderiv : HasDerivAt (fun x : ℝ ↦ Real.log (1 - (r : ℝ) * x)) (-(r : ℝ)) 0 := by
        have hlin : HasDerivAt (fun x : ℝ ↦ 1 - (r : ℝ) * x) (-(r : ℝ)) 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_mul (r : ℝ) |>.const_sub 1
        simpa using hlin.log (by norm_num)
      have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hderiv
      simp only [zero_add, mul_zero, sub_zero, Real.log_one, smul_eq_mul] at hslope
      have hinv : Tendsto (fun S : ℕ ↦ (S : ℝ)⁻¹) atTop (𝓝[≠] (0 : ℝ)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop, ?_⟩
        filter_upwards [Filter.eventually_ge_atTop 1] with S hS
        have hSpos : (0 : ℝ) < (S : ℝ) := by positivity
        exact Set.mem_compl_singleton_iff.mpr (inv_ne_zero hSpos.ne')
      refine (hslope.comp hinv).congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with S _
      simp [div_eq_mul_inv]
    have hexp : Tendsto (fun S : ℕ ↦ Real.exp (((⌊t * (S : ℝ)⌋₊ : ℝ) / (S : ℝ)) *
        ((S : ℝ) * Real.log (1 - (r : ℝ) / (S : ℝ))))) atTop (𝓝 (Real.exp (-(r : ℝ) * t))) := by
      rw [show -(r : ℝ) * t = t * -(r : ℝ) by ring]
      exact Real.continuous_exp.continuousAt.tendsto.comp (hfloor_ratio.mul hlog_lim)
    refine hexp.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop r] with S hSr
    have hS_nat : 0 < S := lt_trans hr hSr
    have hSpos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS_nat
    have hbase_pos : 0 < 1 - (r : ℝ) / (S : ℝ) := by
      rw [sub_pos, div_lt_one hSpos]; exact_mod_cast hSr
    have hmul_cancel :
        ((⌊t * (S : ℝ)⌋₊ : ℝ) / (S : ℝ)) * ((S : ℝ) * Real.log (1 - (r : ℝ) / (S : ℝ))) =
          Real.log (1 - (r : ℝ) / (S : ℝ)) * (⌊t * (S : ℝ)⌋₊ : ℝ) := by field_simp [hSpos.ne']
    rw [hmul_cancel, ← Real.rpow_def_of_pos hbase_pos, Real.rpow_natCast]

private lemma sum_Ico_one_cast_real {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ∑ r ∈ Finset.Ico 1 ℓ, (r : ℝ) = ((ℓ * (ℓ - 1) : ℕ) : ℝ) / 2 := by
  induction ℓ with
  | zero => omega
  | succ n ih =>
    rcases eq_or_lt_of_le hℓ with h0 | hlt
    · obtain rfl : n = 0 := by omega
      simp
    · have hn1 : 1 ≤ n := by omega
      rw [Finset.sum_Ico_succ_top hn1, ih hn1]
      push_cast [Nat.cast_sub hn1]; ring

/-- Scaled Wright–Fisher coalescence limit: for $\ell \ge 2$ distinct lineages and $t \ge 0$, the
probability of zero collisions across $\lfloor t S \rfloor$ generations converges as $S \to \infty$
to $\exp(-\ell(\ell - 1)t / 2)$. -/
theorem tendsto_lineage_coalescence_exp {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun S : ℕ ↦ (∏ r ∈ Finset.Ico 1 ℓ, (1 - (r : ℝ) / (S : ℝ))) ^ ⌊t * (S : ℝ)⌋₊)
      atTop (𝓝 (Real.exp (-((ℓ * (ℓ - 1) : ℕ) : ℝ) / 2 * t))) := by
  have hprod :
      Tendsto (fun S : ℕ ↦ ∏ r ∈ Finset.Ico 1 ℓ, (1 - (r : ℝ) / (S : ℝ)) ^ ⌊t * (S : ℝ)⌋₊)
        atTop (𝓝 (∏ r ∈ Finset.Ico 1 ℓ, Real.exp (-(r : ℝ) * t))) :=
    tendsto_finsetProd (Finset.Ico 1 ℓ) fun r _ ↦ tendsto_one_sub_div_pow_floor r ht
  have htarget : ∏ r ∈ Finset.Ico 1 ℓ, Real.exp (-(r : ℝ) * t) =
      Real.exp (-((ℓ * (ℓ - 1) : ℕ) : ℝ) / 2 * t) := by
    rw [← Real.exp_sum]; congr 1
    have hsum : ∑ r ∈ Finset.Ico 1 ℓ, -(r : ℝ) * t = -(∑ r ∈ Finset.Ico 1 ℓ, (r : ℝ)) * t := by
      simp_rw [neg_mul, Finset.sum_neg_distrib, ← Finset.sum_mul]
    rw [hsum, sum_Ico_one_cast_real (by omega : 1 ≤ ℓ)]; ring
  rw [htarget] at hprod
  exact hprod.congr fun S ↦ Finset.prod_pow (Finset.Ico 1 ℓ)
    ⌊t * (S : ℝ)⌋₊ (fun r ↦ 1 - (r : ℝ) / (S : ℝ))

/-- Expected number of steps until two active lineages collide in a population of width $S \ge 2$
equals $S$. -/
theorem tsum_collision_time_two_eq {S : ℕ} (hS : 2 ≤ S) :
    ∑' n : ℕ, (((n : ℝ) + 1) * (1 - 1 / (S : ℝ)) ^ n * (1 / (S : ℝ))) = (S : ℝ) := by
  have hSpos : (0 : ℝ) < (S : ℝ) := by positivity
  have h1ltS : (1 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  let r : ℝ := 1 - 1 / (S : ℝ)
  have hr_nonneg : 0 ≤ r := by dsimp [r]; rw [sub_nonneg, div_le_one hSpos]; exact h1ltS.le
  have hr_norm : ‖r‖ < 1 := by
    rw [Real.norm_of_nonneg hr_nonneg]; dsimp [r]; linarith [div_pos zero_lt_one hSpos]
  have hgeom := (hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) 1 hr_norm).mul_right
    (1 / (S : ℝ))
  have hterm : (fun n : ℕ ↦ ((Nat.choose (n + 1) 1 : ℝ) * r ^ n) * (1 / (S : ℝ))) =
      fun n : ℕ ↦ ((n : ℝ) + 1) * (1 - 1 / (S : ℝ)) ^ n * (1 / (S : ℝ)) := by
    funext n; simp [r, Nat.choose_one_right]
  rw [hterm] at hgeom
  rw [hgeom.tsum_eq, show 1 - r = 1 / (S : ℝ) by ring, one_div, one_div, inv_pow, inv_inv]
  field_simp [hSpos.ne']

/-! ### 2. One-Step Coalescence Probabilities & Conditional Expectations -/

/-- The one-step transition probability $P(v, t, S)$ of activating exactly `v` parent nodes at the
next level when `t` nodes are active in a population of width `S`:
$$P(v, t, S) = \binom{S}{v} \sum_{m = 0}^{v} (-1)^{v - m} \binom{v}{m} \left(\frac{m}{S}\right)^t.$$
-/
noncomputable def oneStepProb (v t S : ℕ) : ℝ :=
  (Nat.choose S v : ℝ) *
    ∑ m ∈ Finset.range (v + 1), (-1 : ℝ) ^ (v - m) * (Nat.choose v m : ℝ) * ((m : ℝ) / (S : ℝ)) ^ t

theorem oneStepProb_def (v t S : ℕ) :
    oneStepProb v t S = (Nat.choose S v : ℝ) *
      ∑ m ∈ Finset.range (v + 1),
        (-1 : ℝ) ^ (v - m) * (Nat.choose v m : ℝ) * ((m : ℝ) / (S : ℝ)) ^ t := rfl

/-- Inclusion-exclusion count of surjective maps `Fin t → Fin v` as an alternating binomial sum. -/
private lemma card_surjective_fin_eq_sum (t v : ℕ) :
    ((Finset.univ.filter (fun h : Fin t → Fin v ↦ Function.Surjective h)).card : ℝ) =
      ∑ m ∈ Finset.range (v + 1), (-1 : ℝ) ^ (v - m) * (Nat.choose v m : ℝ) * (m : ℝ) ^ t := by
  have hind : ∀ h : Fin t → Fin v,
      (if Function.Surjective h then (1 : ℝ) else 0) =
        ∏ y : Fin v, ((1 : ℝ) - if ∃ x : Fin t, h x = y then 0 else 1) := by
    intro h
    by_cases hsurj : Function.Surjective h
    · rw [ite_eq_left hsurj, Finset.prod_eq_one]
      intro y _; rw [ite_eq_left (hsurj y), sub_zero]
    · rw [ite_eq_right hsurj]
      have hnot : ∃ y : Fin v, ¬ ∃ x : Fin t, h x = y := by
        simpa [Function.Surjective] using hsurj
      obtain ⟨y₀, hy₀⟩ := hnot
      symm; exact Finset.prod_eq_zero (Finset.mem_univ y₀) (by rw [ite_eq_right hy₀, sub_self])
  have hlhs : ((Finset.univ.filter (fun h : Fin t → Fin v ↦ Function.Surjective h)).card : ℝ) =
      ∑ h : Fin t → Fin v, ∏ y : Fin v,
        ((1 : ℝ) + -(if ∃ x : Fin t, h x = y then (0 : ℝ) else 1)) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    have hi := hind h
    split_ifs at hi ⊢ <;> simpa [sub_eq_add_neg] using hi
  rw [hlhs]
  simp_rw [Finset.prod_add, Finset.prod_const_one, one_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ W : Finset (Fin v),
      (∑ h : Fin t → Fin v, ∏ y ∈ W, -(if ∃ x : Fin t, h x = y then (0 : ℝ) else 1)) =
        (-1 : ℝ) ^ W.card * ((v - W.card : ℕ) : ℝ) ^ t := by
    intro W
    have hprod_term : ∀ h : Fin t → Fin v,
        (∏ y ∈ W, -(if ∃ x : Fin t, h x = y then (0 : ℝ) else 1)) =
          if ∀ x : Fin t, h x ∉ W then (-1 : ℝ) ^ W.card else 0 := by
      intro h
      by_cases hall : ∀ x : Fin t, h x ∉ W
      · rw [ite_eq_left hall, ← Finset.prod_const]
        refine Finset.prod_congr rfl fun y hyW ↦ ?_
        have hno : ¬ ∃ x : Fin t, h x = y := by rintro ⟨x, rfl⟩; exact hall x hyW
        simp [hno]
      · rw [ite_eq_right hall]
        push Not at hall
        obtain ⟨x₀, hx₀⟩ := hall
        exact Finset.prod_eq_zero hx₀ (by rw [ite_eq_left ⟨x₀, rfl⟩, neg_zero])
    simp_rw [hprod_term]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 1; norm_cast; rw [← Fintype.card_subtype]
    have e : {h : Fin t → Fin v // ∀ x : Fin t, h x ∉ W} ≃ (Fin t → {y : Fin v // y ∉ W}) :=
      ⟨fun h x ↦ ⟨h.1 x, h.2 x⟩, fun g ↦ ⟨fun x ↦ (g x).1, fun x ↦ (g x).2⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_subtype_compl, Fintype.card_fin,
      Fintype.card_fin, Fintype.card_coe]
  simp_rw [hinner]
  have hpart := Finset.sum_fiberwise_of_maps_to
    (g := fun W : Finset (Fin v) ↦ W.card)
    (f := fun W : Finset (Fin v) ↦ (-1 : ℝ) ^ W.card * ((v - W.card : ℕ) : ℝ) ^ t)
    (s := (Finset.univ : Finset (Fin v)).powerset) (t := Finset.range (v + 1))
    (fun W _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using W.card_le_univ)))
  have hpow_compl :
      (∑ W ∈ (Finset.univ : Finset (Fin v)).powerset,
          (-1 : ℝ) ^ (Finset.univ \ W).card * ((v - (Finset.univ \ W).card : ℕ) : ℝ) ^ t) =
        ∑ W ∈ (Finset.univ : Finset (Fin v)).powerset,
          (-1 : ℝ) ^ W.card * ((v - W.card : ℕ) : ℝ) ^ t := by
    let complEquiv : Finset (Fin v) ≃ Finset (Fin v) :=
      { toFun := fun W ↦ Finset.univ \ W
        invFun := fun W ↦ Finset.univ \ W
        left_inv := fun W ↦ by ext x; simp
        right_inv := fun W ↦ by ext x; simp }
    refine Finset.sum_bij (fun W _ ↦ complEquiv W) (fun _ _ ↦ Finset.mem_powerset.mpr
      (Finset.subset_univ _)) (fun _ _ _ _ h ↦ complEquiv.injective h) (fun W _ ↦
      ⟨complEquiv W, Finset.mem_powerset.mpr (Finset.subset_univ _), complEquiv.right_inv W⟩)
      fun _ _ ↦ rfl
  rw [hpow_compl, ← hpart]
  have hgroup : (∑ k ∈ Finset.range (v + 1),
        ∑ W ∈ (Finset.univ : Finset (Fin v)).powerset.filter (fun W ↦ W.card = k),
          (-1 : ℝ) ^ W.card * ((v - W.card : ℕ) : ℝ) ^ t) =
      ∑ k ∈ Finset.range (v + 1), (-1 : ℝ) ^ k * (Nat.choose v k : ℝ) * ((v - k : ℕ) : ℝ) ^ t := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.powersetCard_eq_filter]
    have hconst : ∀ W ∈ Finset.powersetCard k (Finset.univ : Finset (Fin v)),
        (-1 : ℝ) ^ W.card * ((v - W.card : ℕ) : ℝ) ^ t =
          (-1 : ℝ) ^ k * ((v - k : ℕ) : ℝ) ^ t :=
      fun W hW ↦ by rw [(Finset.mem_powersetCard.mp hW).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hgroup, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hle : m ≤ v := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  rw [show v + 1 - 1 - m = v - m by omega, Nat.sub_sub_self hle, Nat.choose_symm hle]

private lemma oneStepProb_eq_surjective_card {v t S : ℕ} :
    oneStepProb v t S = (Nat.choose S v : ℝ) * (((S : ℝ) ^ t)⁻¹ *
      ((Finset.univ.filter (fun h : Fin t → Fin v ↦ Function.Surjective h)).card : ℝ)) := by
  rw [oneStepProb_def, card_surjective_fin_eq_sum]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [div_pow, div_eq_mul_inv, mul_comm ((m : ℝ) ^ t) (((S : ℝ) ^ t)⁻¹)]
  ring

/-- `oneStepProb v t S` is always nonnegative. -/
theorem oneStepProb_nonneg (v t S : ℕ) : 0 ≤ oneStepProb v t S := by
  rcases Nat.eq_zero_or_pos S with rfl | _
  · rcases Nat.eq_zero_or_pos v with rfl | hv
    · rcases Nat.eq_zero_or_pos t with rfl | ht
      · simp [oneStepProb_def]
      · simp [oneStepProb_def, zero_pow ht.ne']
    · rw [oneStepProb_def, Nat.choose_eq_zero_of_lt hv, Nat.cast_zero, zero_mul]
  · rw [oneStepProb_eq_surjective_card]; positivity

/-- Whenever `1 ≤ t < v`, `oneStepProb v t S = 0` because `t` elements cannot surject onto `v`
elements. -/
theorem oneStepProb_eq_zero_of_lt {v t : ℕ} (ht : 1 ≤ t) (hlt : t < v) (S : ℕ) :
    oneStepProb v t S = 0 := by
  rcases Nat.eq_zero_or_pos S with rfl | _
  · have hv0 : 0 < v := by omega
    rw [oneStepProb_def, Nat.choose_eq_zero_of_lt hv0, Nat.cast_zero, zero_mul]
  · have hempty :
        (Finset.univ.filter (fun h : Fin t → Fin v ↦ Function.Surjective h)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro h _ hsurj
      have hcard := Fintype.card_le_of_surjective h hsurj
      simp only [Fintype.card_fin] at hcard; omega
    rw [oneStepProb_eq_surjective_card, hempty, Nat.cast_zero, mul_zero, mul_zero]

/-- One-step expected image size: for any fixed `t`-element subset `U : Finset (Fin S)` with
`1 ≤ t`, the expected cardinality of `U.image f` under a uniform random map `f : Fin S → Fin S` is
$S - S(1 - 1/S)^t$. -/
theorem sum_card_image_div_card_eq {S t : ℕ} {U : Finset (Fin S)} (hU : U.card = t) (ht : 1 ≤ t) :
    (∑ f : Fin S → Fin S, ((U.image f).card : ℝ)) / (Fintype.card (Fin S → Fin S) : ℝ) =
      (S : ℝ) - (S : ℝ) * (1 - 1 / (S : ℝ)) ^ t := by
  have htS : t ≤ S := by have h := U.card_le_univ; rwa [hU, Fintype.card_fin] at h
  have hS : 1 ≤ S := le_trans ht htS
  have hS0 : (S : ℝ) ≠ 0 := by positivity
  have hind : ∀ f : Fin S → Fin S,
      ((U.image f).card : ℝ) = ∑ w : Fin S, if w ∈ U.image f then (1 : ℝ) else 0 := by
    intro f
    have hflt : Finset.univ.filter (fun w : Fin S ↦ w ∈ U.image f) = U.image f := by ext w; simp
    rw [Finset.sum_boole, hflt]
  simp_rw [hind]
  rw [Finset.sum_comm]
  have hmiss : ∀ w : Fin S,
      (Finset.univ.filter (fun f : Fin S → Fin S ↦ w ∉ U.image f)).card =
        (S - 1) ^ t * S ^ (S - t) := by
    intro w
    have hiff : ∀ f : Fin S → Fin S, w ∉ U.image f ↔ ∀ x : U, f x.1 ≠ w := by
      intro f; simp [Finset.mem_image, Subtype.forall]
    simp_rw [hiff]
    rw [card_filter_restrict_finset U (fun g : U → Fin S ↦ ∀ x : U, g x ≠ w), hU]
    have hcard_avoid :
        (Finset.univ.filter (fun g : U → Fin S ↦ ∀ x : U, g x ≠ w)).card = (S - 1) ^ t := by
      rw [← Fintype.card_subtype]
      have e : {g : U → Fin S // ∀ x : U, g x ≠ w} ≃ (U → {y : Fin S // y ≠ w}) :=
        ⟨fun g x ↦ ⟨g.1 x, g.2 x⟩, fun h ↦ ⟨fun x ↦ (h x).1, fun x ↦ (h x).2⟩,
          fun _ ↦ rfl, fun _ ↦ rfl⟩
      have hne_card : Fintype.card {y : Fin S // y ≠ w} = S - 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin]
        simp [Fintype.card_unique]
      rw [Fintype.card_congr e, Fintype.card_fun, hne_card, Fintype.card_coe, hU]
    rw [hcard_avoid]
  have hhit : ∀ w : Fin S,
      (∑ f : Fin S → Fin S, if w ∈ U.image f then (1 : ℝ) else 0) =
        ((S ^ S : ℕ) : ℝ) - (((S - 1) ^ t * S ^ (S - t) : ℕ) : ℝ) := by
    intro w
    rw [Finset.sum_boole]
    have hcompl := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin S → Fin S))) (p := fun f ↦ w ∈ U.image f)
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, hmiss w] at hcompl
    have hle : (S - 1) ^ t * S ^ (S - t) ≤ S ^ S := by omega
    rw [show (Finset.univ.filter (fun f : Fin S → Fin S ↦ w ∈ U.image f)).card =
        S ^ S - (S - 1) ^ t * S ^ (S - t) by omega, Nat.cast_sub hle]
  simp_rw [hhit]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Fintype.card_fun,
    Fintype.card_fin]
  have hpow_split : (S : ℝ) ^ S = (S : ℝ) ^ t * (S : ℝ) ^ (S - t) := by
    rw [← pow_add, Nat.add_sub_of_le htS]
  have h1sub : ((S - 1 : ℕ) : ℝ) / (S : ℝ) = 1 - 1 / (S : ℝ) := by
    rw [Nat.cast_sub hS, Nat.cast_one, sub_div, div_self hS0]
  push_cast; rw [hpow_split, ← h1sub, div_pow]; field_simp [hS0]

/-- One-step exact image-size distribution: for any fixed `t`-element subset `U : Finset (Fin S)`
with `1 ≤ t`, the probability under a uniform random map `f : Fin S → Fin S` that
`(U.image f).card = v` equals `oneStepProb v t S`. -/
theorem card_filter_card_image_eq_div_card {S t : ℕ} {U : Finset (Fin S)} (hU : U.card = t)
    (ht : 1 ≤ t) (v : ℕ) :
    ((Finset.univ.filter (fun f : Fin S → Fin S ↦ (U.image f).card = v)).card : ℝ) /
        (Fintype.card (Fin S → Fin S) : ℝ) = oneStepProb v t S := by
  have htS : t ≤ S := by have h := U.card_le_univ; rwa [hU, Fintype.card_fin] at h
  have hS : 1 ≤ S := le_trans ht htS
  have hS0 : (S : ℝ) ≠ 0 := by positivity
  by_cases hvS : v ≤ S
  · have hmaps : ∀ f ∈ Finset.univ.filter (fun f : Fin S → Fin S ↦ (U.image f).card = v),
        U.image f ∈ Finset.powersetCard v (Finset.univ : Finset (Fin S)) := by
      intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard] at hf ⊢
      exact ⟨Finset.subset_univ _, hf⟩
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    have hfiber : ∀ V ∈ Finset.powersetCard v (Finset.univ : Finset (Fin S)),
        ((Finset.univ.filter (fun f : Fin S → Fin S ↦ (U.image f).card = v)).filter
          (fun f ↦ U.image f = V)).card =
          (Finset.univ.filter (fun h : Fin t → Fin v ↦ Function.Surjective h)).card *
            S ^ (S - t) := by
      intro V hV
      have hV_card : V.card = v := (Finset.mem_powersetCard.mp hV).2
      have hfilt_eq :
          (Finset.univ.filter (fun f : Fin S → Fin S ↦ (U.image f).card = v)).filter
              (fun f ↦ U.image f = V) =
            Finset.univ.filter (fun f : Fin S → Fin S ↦ Finset.univ.image (fun x : U ↦ f x.1) = V)
          := by
        ext f
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          ← image_eq_univ_image_restrict U f]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨by rw [h, hV_card], h⟩⟩
      rw [hfilt_eq, card_filter_restrict_finset U (fun g : U → Fin S ↦ Finset.univ.image g = V),
        hU]
      have eU : Fin t ≃ U :=
        (finCongr (by rw [Fintype.card_coe, hU])).trans (Fintype.equivFin U).symm
      have eV : V ≃ Fin v :=
        (Fintype.equivFin V).trans (finCongr (by rw [Fintype.card_coe, hV_card]))
      have hsurj_card :
          (Finset.univ.filter (fun g : U → Fin S ↦ Finset.univ.image g = V)).card =
            (Finset.univ.filter (fun h : Fin t → Fin v ↦ Function.Surjective h)).card := by
        rw [← Fintype.card_subtype, ← Fintype.card_subtype]
        refine Fintype.card_congr
          { toFun := fun g ↦ ⟨fun r ↦ eV ⟨g.1 (eU r), by
                have hmem : g.1 (eU r) ∈ Finset.univ.image g.1 :=
                  Finset.mem_image_of_mem _ (Finset.mem_univ _)
                have hg := g.2
                rwa [hg] at hmem⟩,
              fun y ↦ by
                have hyV : (eV.symm y).1 ∈ Finset.univ.image g.1 := by
                  rw [g.2]; exact (eV.symm y).2
                obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hyV
                exact ⟨eU.symm x, by simp [hx]⟩⟩
            invFun := fun h ↦ ⟨fun x ↦ (eV.symm (h.1 (eU.symm x))).1, by
              ext w; simp only [Finset.mem_image, Finset.mem_univ, true_and]
              refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun hw ↦ ?_⟩
              · rw [← hx]; exact (eV.symm _).2
              · obtain ⟨r, hr⟩ := h.2 (eV ⟨w, hw⟩)
                exact ⟨eU r, by simp [hr]⟩⟩
            left_inv := fun g ↦ by ext x; simp
            right_inv := fun h ↦ by ext r; simp }
      rw [hsurj_card]
    rw [Finset.sum_congr rfl hfiber, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, Fintype.card_fun, Fintype.card_fin, Nat.cast_mul,
      Nat.cast_mul, card_surjective_fin_eq_sum, Nat.cast_pow, Nat.cast_pow,
      show (S : ℝ) ^ S = (S : ℝ) ^ t * (S : ℝ) ^ (S - t) by
        rw [← pow_add, Nat.add_sub_of_le htS],
      ← mul_assoc, mul_div_mul_right _ _ (pow_ne_zero _ hS0), oneStepProb_def, mul_div_assoc,
      Finset.sum_div]
    congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [div_pow, mul_div_assoc]
  · have hlt : S < v := Nat.lt_of_not_ge hvS
    have hempty :
        (Finset.univ.filter (fun f : Fin S → Fin S ↦ (U.image f).card = v)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro f _ hf
      have hle : (U.image f).card ≤ S := by simpa using (U.image f).card_le_univ
      omega
    rw [hempty, Nat.cast_zero, zero_div, oneStepProb_def, Nat.choose_eq_zero_of_lt hlt,
      Nat.cast_zero, zero_mul]

/-- Elementary conditional probability under the uniform distribution on diagrams. -/
noncomputable def uniformCondProb (S k : ℕ) (P Q : DescendancyDiagram S k → Prop)
    [DecidablePred P] [DecidablePred Q] : ℝ :=
  uniformDiagramProb S k (fun D ↦ P D ∧ Q D) / uniformDiagramProb S k Q

theorem uniformCondProb_def (S k : ℕ) (P Q : DescendancyDiagram S k → Prop)
    [DecidablePred P] [DecidablePred Q] :
    uniformCondProb S k P Q =
      uniformDiagramProb S k (fun D ↦ P D ∧ Q D) / uniformDiagramProb S k Q := rfl

/-- Elementary conditional expectation $\mathbb{E}[X_j \mid X_i = t]$ of the active count at level
`j` given `t` active nodes at level `i` under the uniform distribution on $\mathcal{D}(S, k)$. -/
noncomputable def uniformCondExpActiveCount (S k j i t : ℕ) : ℝ :=
  (∑ D ∈ Finset.univ.filter (fun D : DescendancyDiagram S k ↦ activeCount D i = t),
      (activeCount D j : ℝ)) /
    ((Finset.univ.filter (fun D : DescendancyDiagram S k ↦ activeCount D i = t)).card : ℝ)

theorem uniformCondExpActiveCount_def (S k j i t : ℕ) :
    uniformCondExpActiveCount S k j i t =
      (∑ D ∈ Finset.univ.filter (fun D : DescendancyDiagram S k ↦ activeCount D i = t),
          (activeCount D j : ℝ)) /
        ((Finset.univ.filter (fun D : DescendancyDiagram S k ↦ activeCount D i = t)).card : ℝ) :=
  rfl

/-- Positivity of the conditioning event `{D | activeCount D i = t}`: for `1 ≤ S`, valid level
`1 ≤ i ≤ k - 1`, and `1 ≤ t ≤ S` (with `t = S` when `i = 1`), the event `activeCount D i = t` has
strictly positive uniform probability. -/
theorem activeCount_prob_pos {S k i t : ℕ} (hS : 1 ≤ S) (hi : 1 ≤ i) (hk : i ≤ k - 1)
    (ht₁ : 1 ≤ t) (ht₂ : t ≤ S) (hi1 : i = 1 → t = S) :
    0 < uniformDiagramProb S k (fun D ↦ activeCount D i = t) := by
  have hden : (0 : ℝ) < (Fintype.card (DescendancyDiagram S k) : ℝ) := by
    exact_mod_cast card_descendancyDiagram_pos S k
  rw [uniformDiagramProb_def, div_pos_iff_of_pos_right hden, Nat.cast_pos, Finset.card_pos,
    Finset.filter_nonempty_iff]
  rcases eq_or_lt_of_le hi with rfl | hi2
  · exact ⟨default, Finset.mem_univ _, by rw [activeCount_one, hi1 rfl]⟩
  · let f_t : Fin S → Fin S := fun u ↦ if u.1 < t then u else ⟨0, hS⟩
    let D : DescendancyDiagram S k := ⟨fun s ↦ if s.1 = 0 then f_t else id⟩
    refine ⟨D, Finset.mem_univ D, ?_⟩
    let T_set : Finset (Fin S) := Finset.univ.filter (fun w : Fin S ↦ w.1 < t)
    have hT_card : T_set.card = t := by
      have heq : T_set = Finset.univ.map ⟨fun r : Fin t ↦ ⟨r.1, lt_of_lt_of_le r.isLt ht₂⟩,
          fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩ := by
        ext w
        simp only [T_set, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
        exact ⟨fun hw ↦ ⟨⟨w.1, hw⟩, rfl⟩, fun ⟨r, hr⟩ ↦ hr ▸ r.isLt⟩
      rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    have hactive : ∀ r : ℕ, 2 ≤ r → r ≤ k - 1 → activeNodes D r = T_set := by
      intro r hr2 hrk
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr2
      induction m with
      | zero =>
        rw [activeNodes_succ D le_rfl hrk, activeNodes_one]
        have hp0 : D.parent ⟨0, by omega⟩ = f_t := rfl
        rw [hp0]; ext w
        simp only [T_set, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, f_t]
        constructor
        · rintro ⟨u, rfl⟩
          split_ifs with hu
          · exact hu
          · exact ht₁
        · intro hw
          exact ⟨w, ite_eq_left hw⟩
      | succ m ih =>
        rw [show m + 1 + 2 = (m + 2) + 1 by omega,
          activeNodes_succ D (by omega : 1 ≤ m + 2) hrk, ih (by omega) (by omega)]
        have hpm : D.parent ⟨m + 2 - 1, by omega⟩ = id := by simp [D]
        rw [hpm, Finset.image_id]
    rw [activeCount_def, hactive i (by omega) hk, hT_card]

/-- Conditional expectation of the next-level active count: whenever `1 ≤ i`, `i + 1 ≤ k - 1`, and
`0 < uniformDiagramProb S k (fun D ↦ activeCount D i = t)`, the conditional expectation of
`activeCount D (i + 1)` given `activeCount D i = t` equals $S - S(1 - 1/S)^t$. -/
theorem uniformCondExpActiveCount_succ {S k i t : ℕ} (hi : 1 ≤ i) (hk : i + 1 ≤ k - 1)
    (hprob : 0 < uniformDiagramProb S k (fun D ↦ activeCount D i = t)) :
    uniformCondExpActiveCount S k (i + 1) i t =
      (S : ℝ) - (S : ℝ) * (1 - 1 / (S : ℝ)) ^ t := by
  rcases Nat.eq_zero_or_pos S with rfl | hS
  · have hzero : ∀ D : DescendancyDiagram 0 k, ∀ r, activeCount D r = 0 := by
      intro D r; simp [activeCount_def, activeNodes_def]
    simp [uniformCondExpActiveCount_def, hzero]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hi
    have hm_split : m + 1 ≤ k - 2 := by omega
    let Rest := Fin (k - 2 - (m + 1)) → Fin S → Fin S
    have hRest_inh : Inhabited Rest := ⟨fun _ ↦ id⟩
    have hRest_pos : (0 : ℝ) < (Fintype.card Rest : ℝ) := by exact_mod_cast Fintype.card_pos
    have hflt_ne :
        (Finset.univ.filter (fun D : DescendancyDiagram S k ↦ activeCount D (m + 1) = t)).Nonempty
        := by
      rw [← Finset.card_pos]
      by_contra h0
      rw [uniformDiagramProb_def, show (Finset.univ.filter
        (fun D : DescendancyDiagram S k ↦ activeCount D (m + 1) = t)).card = 0 by omega,
        Nat.cast_zero, zero_div] at hprob
      exact lt_irrefl 0 hprob
    obtain ⟨Dw, hDw_mem⟩ := hflt_ne
    have ht₁ : 1 ≤ t := (Finset.mem_filter.mp hDw_mem).2 ▸ one_le_activeCount Dw hS (m + 1)
    have hden_split :
        (Finset.univ.filter
            (fun D : DescendancyDiagram S k ↦ activeCount D (m + 1) = t)).card =
          (Finset.univ.filter
            (fun D₁ : DescendancyDiagram S (m + 3) ↦ activeCount D₁ (m + 1) = t)).card *
            Fintype.card Rest := by
      rw [show Finset.univ.filter (fun D : DescendancyDiagram S k ↦ activeCount D (m + 1) = t) =
          Finset.univ.filter (fun D : DescendancyDiagram S k ↦
            activeCount (truncateDiagram hm_split D) (m + 1) = t) by
        ext D; simp [activeCount_truncateDiagram hm_split D (by omega : m + 1 ≤ m + 1 + 1)]]
      exact card_filter_splitDiagram S hm_split (fun D₁ ↦ activeCount D₁ (m + 1) = t)
    have hnum_split :
        (∑ D ∈ Finset.univ.filter
            (fun D : DescendancyDiagram S k ↦ activeCount D (m + 1) = t),
            (activeCount D (m + 1 + 1) : ℝ)) =
          (∑ D₁ ∈ Finset.univ.filter
              (fun D₁ : DescendancyDiagram S (m + 3) ↦ activeCount D₁ (m + 1) = t),
              (activeCount D₁ (m + 2) : ℝ)) * (Fintype.card Rest : ℝ) := by
      rw [Finset.sum_filter, Finset.sum_filter]
      simp_rw [show ∀ D : DescendancyDiagram S k,
          (if activeCount D (m + 1) = t then (activeCount D (m + 1 + 1) : ℝ) else 0) =
            if activeCount (truncateDiagram hm_split D) (m + 1) = t then
              (activeCount (truncateDiagram hm_split D) (m + 2) : ℝ) else 0 from fun D ↦ by
        rw [activeCount_truncateDiagram hm_split D (by omega : m + 1 ≤ m + 1 + 1),
          activeCount_truncateDiagram hm_split D (by omega : m + 2 ≤ m + 1 + 1)]]
      exact sum_splitDiagram_real S hm_split
        (fun D₁ ↦ if activeCount D₁ (m + 1) = t then (activeCount D₁ (m + 2) : ℝ) else 0)
    have hstep_den :
        (Finset.univ.filter
            (fun D₁ : DescendancyDiagram S (m + 3) ↦ activeCount D₁ (m + 1) = t)).card =
          (Finset.univ.filter
            (fun D₀ : DescendancyDiagram S (m + 2) ↦ activeCount D₀ (m + 1) = t)).card *
            Fintype.card (Fin S → Fin S) := by
      rw [show Finset.univ.filter
            (fun D₁ : DescendancyDiagram S (m + 3) ↦ activeCount D₁ (m + 1) = t) =
          Finset.univ.filter (fun D₁ : DescendancyDiagram S (m + 3) ↦
            activeCount (truncateDiagram (by omega : m ≤ (m + 3) - 2) D₁) (m + 1) = t) by
        ext D₁; simp [activeCount_truncateDiagram (by omega : m ≤ (m + 3) - 2) D₁ le_rfl],
        card_filter_stepDiagram S m (fun D₀ _ ↦ activeCount D₀ (m + 1) = t)]
      have hterm : ∀ D₀ : DescendancyDiagram S (m + 2),
          (Finset.univ.filter (fun _ : Fin S → Fin S ↦ activeCount D₀ (m + 1) = t)).card =
            if activeCount D₀ (m + 1) = t then Fintype.card (Fin S → Fin S) else 0 := by
        intro D₀; split_ifs with hD₀
        · simp [hD₀]
        · simp [hD₀]
      simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    have hstep_num :
        (∑ D₁ ∈ Finset.univ.filter
            (fun D₁ : DescendancyDiagram S (m + 3) ↦ activeCount D₁ (m + 1) = t),
            (activeCount D₁ (m + 2) : ℝ)) =
          ((Finset.univ.filter
            (fun D₀ : DescendancyDiagram S (m + 2) ↦ activeCount D₀ (m + 1) = t)).card : ℝ) *
            (Fintype.card (Fin S → Fin S) : ℝ) *
            ((S : ℝ) - (S : ℝ) * (1 - 1 / (S : ℝ)) ^ t) := by
      rw [Finset.sum_filter]
      simp_rw [show ∀ D₁ : DescendancyDiagram S (m + 3),
          (if activeCount D₁ (m + 1) = t then (activeCount D₁ (m + 2) : ℝ) else 0) =
            if activeCount (truncateDiagram (by omega : m ≤ (m + 3) - 2) D₁) (m + 1) = t then
              (((activeNodes (truncateDiagram (by omega : m ≤ (m + 3) - 2) D₁) (m + 1)).image
                (D₁.parent ⟨m, by omega⟩)).card : ℝ) else 0 from fun D₁ ↦ by
        rw [activeCount_truncateDiagram (by omega : m ≤ (m + 3) - 2) D₁ le_rfl,
          activeCount_def D₁ (m + 2), activeNodes_step_top D₁]]
      rw [sum_stepDiagram_real S m (fun D₀ f ↦
        if activeCount D₀ (m + 1) = t then (((activeNodes D₀ (m + 1)).image f).card : ℝ) else 0)]
      have hinner : ∀ D₀ : DescendancyDiagram S (m + 2),
          (∑ f : Fin S → Fin S, if activeCount D₀ (m + 1) = t then
              (((activeNodes D₀ (m + 1)).image f).card : ℝ) else 0) =
            if activeCount D₀ (m + 1) = t then
              (Fintype.card (Fin S → Fin S) : ℝ) * ((S : ℝ) - (S : ℝ) * (1 - 1 / (S : ℝ)) ^ t)
            else 0 := by
        intro D₀; split_ifs with hD₀
        · have hfpos : (0 : ℝ) < (Fintype.card (Fin S → Fin S) : ℝ) := by
            rw [Fintype.card_fun, Fintype.card_fin]; positivity
          have h1 := sum_card_image_div_card_eq (U := activeNodes D₀ (m + 1)) hD₀ ht₁
          rw [div_eq_iff hfpos.ne'] at h1; linarith
        · simp
      simp_rw [hinner]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_assoc]
    have hflt_card_pos : 0 < (Finset.univ.filter
        (fun D₀ : DescendancyDiagram S (m + 2) ↦ activeCount D₀ (m + 1) = t)).card := by
      have hcpos : 0 < (Finset.univ.filter
          (fun D : DescendancyDiagram S k ↦ activeCount D (m + 1) = t)).card := by
        rw [Finset.card_pos]
        exact ⟨Dw, hDw_mem⟩
      rw [hden_split, hstep_den] at hcpos
      exact Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right hcpos)
    have hf_card_pos : (0 : ℝ) < (Fintype.card (Fin S → Fin S) : ℝ) := by
      rw [Fintype.card_fun, Fintype.card_fin]; positivity
    have hc_pos_real : (0 : ℝ) < ((Finset.univ.filter
        (fun D₀ : DescendancyDiagram S (m + 2) ↦ activeCount D₀ (m + 1) = t)).card : ℝ) := by
      exact_mod_cast hflt_card_pos
    rw [uniformCondExpActiveCount_def, hnum_split, hden_split, Nat.cast_mul,
      mul_div_mul_right _ _ hRest_pos.ne', hstep_num, hstep_den, Nat.cast_mul]
    field_simp [hc_pos_real.ne', hf_card_pos.ne']

/-- Conditional transition probability of the next-level active count: whenever `1 ≤ i`,
`i + 1 ≤ k - 1`, and `0 < uniformDiagramProb S k (fun D ↦ activeCount D i = t)`, the conditional
probability of `activeCount D (i + 1) = v` given `activeCount D i = t` equals
`oneStepProb v t S`. -/
theorem uniformCondProb_activeCount_succ {S k i t : ℕ} (hi : 1 ≤ i) (hk : i + 1 ≤ k - 1)
    (v : ℕ) (hprob : 0 < uniformDiagramProb S k (fun D ↦ activeCount D i = t)) :
    uniformCondProb S k (fun D ↦ activeCount D (i + 1) = v)
        (fun D ↦ activeCount D i = t) = oneStepProb v t S := by
  rcases Nat.eq_zero_or_pos S with rfl | hS
  · have hzero : ∀ D : DescendancyDiagram 0 k, ∀ r, activeCount D r = 0 := by
      intro D r; simp [activeCount_def, activeNodes_def]
    have ht0 : t = 0 := by
      by_contra hne
      have hempty :
          (Finset.univ.filter (fun D : DescendancyDiagram 0 k ↦ activeCount D i = t)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro D _ hD; rw [hzero] at hD; exact hne hD.symm
      rw [uniformDiagramProb_def, hempty, Nat.cast_zero, zero_div] at hprob
      exact lt_irrefl 0 hprob
    subst ht0
    have hpos_card : (0 : ℝ) < (Fintype.card (DescendancyDiagram 0 k) : ℝ) := by
      exact_mod_cast card_descendancyDiagram_pos 0 k
    rcases Nat.eq_zero_or_pos v with rfl | hv
    · simp only [uniformCondProb_def, uniformDiagramProb_def, hzero, and_self, Finset.filter_true,
        Finset.card_univ, div_self hpos_card.ne', oneStepProb_def, Nat.choose_zero_right,
        Nat.cast_one, pow_zero, mul_one]
      norm_num
    · have hv_ne : ¬ ((0 : ℕ) = v) := by omega
      simp only [uniformCondProb_def, uniformDiagramProb_def, hzero, hv_ne, false_and,
        Finset.filter_false, Finset.card_empty, Nat.cast_zero, zero_div]
      rw [oneStepProb_def, Nat.choose_eq_zero_of_lt hv, Nat.cast_zero, zero_mul]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hi
    have hm_split : m + 1 ≤ k - 2 := by omega
    have hflt_ne :
        (Finset.univ.filter (fun D : DescendancyDiagram S k ↦ activeCount D (m + 1) = t)).Nonempty
        := by
      rw [← Finset.card_pos]
      by_contra h0
      rw [uniformDiagramProb_def, show (Finset.univ.filter
        (fun D : DescendancyDiagram S k ↦ activeCount D (m + 1) = t)).card = 0 by omega,
        Nat.cast_zero, zero_div] at hprob
      exact lt_irrefl 0 hprob
    obtain ⟨Dw, hDw_mem⟩ := hflt_ne
    have ht₁ : 1 ≤ t := (Finset.mem_filter.mp hDw_mem).2 ▸ one_le_activeCount Dw hS (m + 1)
    have hQ : uniformDiagramProb S k (fun D ↦ activeCount D (m + 1) = t) =
        uniformDiagramProb S (m + 3) (fun D₁ ↦ activeCount D₁ (m + 1) = t) := by
      rw [uniformDiagramProb_congr (Q := fun D ↦
        activeCount (truncateDiagram hm_split D) (m + 1) = t)
        (fun D ↦ by rw [activeCount_truncateDiagram hm_split D (by omega : m + 1 ≤ m + 1 + 1)])]
      exact uniformDiagramProb_truncate hm_split (fun D₁ ↦ activeCount D₁ (m + 1) = t)
    have hPQ : uniformDiagramProb S k
          (fun D ↦ activeCount D (m + 1 + 1) = v ∧ activeCount D (m + 1) = t) =
        uniformDiagramProb S (m + 3)
          (fun D₁ ↦ activeCount D₁ (m + 2) = v ∧ activeCount D₁ (m + 1) = t) := by
      rw [uniformDiagramProb_congr (Q := fun D ↦
        activeCount (truncateDiagram hm_split D) (m + 2) = v ∧
          activeCount (truncateDiagram hm_split D) (m + 1) = t)
        (fun D ↦ by
          rw [activeCount_truncateDiagram hm_split D (by omega : m + 1 ≤ m + 1 + 1),
            activeCount_truncateDiagram hm_split D (by omega : m + 2 ≤ m + 1 + 1)])]
      exact uniformDiagramProb_truncate hm_split
        (fun D₁ ↦ activeCount D₁ (m + 2) = v ∧ activeCount D₁ (m + 1) = t)
    rw [uniformCondProb_def, hPQ, hQ]
    have hQ_pos : 0 < uniformDiagramProb S (m + 3) (fun D₁ ↦ activeCount D₁ (m + 1) = t) := by
      rwa [← hQ]
    have hden_card :
        (Finset.univ.filter
            (fun D₁ : DescendancyDiagram S (m + 3) ↦ activeCount D₁ (m + 1) = t)).card =
          (Finset.univ.filter
            (fun D₀ : DescendancyDiagram S (m + 2) ↦ activeCount D₀ (m + 1) = t)).card *
            Fintype.card (Fin S → Fin S) := by
      rw [show Finset.univ.filter
            (fun D₁ : DescendancyDiagram S (m + 3) ↦ activeCount D₁ (m + 1) = t) =
          Finset.univ.filter (fun D₁ : DescendancyDiagram S (m + 3) ↦
            activeCount (truncateDiagram (by omega : m ≤ (m + 3) - 2) D₁) (m + 1) = t) by
        ext D₁; simp [activeCount_truncateDiagram (by omega : m ≤ (m + 3) - 2) D₁ le_rfl],
        card_filter_stepDiagram S m (fun D₀ _ ↦ activeCount D₀ (m + 1) = t)]
      have hterm : ∀ D₀ : DescendancyDiagram S (m + 2),
          (Finset.univ.filter (fun _ : Fin S → Fin S ↦ activeCount D₀ (m + 1) = t)).card =
            if activeCount D₀ (m + 1) = t then Fintype.card (Fin S → Fin S) else 0 := by
        intro D₀; split_ifs with hD₀ <;> simp [hD₀]
      simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    have hnum_card :
        ((Finset.univ.filter (fun D₁ : DescendancyDiagram S (m + 3) ↦
            activeCount D₁ (m + 2) = v ∧ activeCount D₁ (m + 1) = t)).card : ℝ) =
          ((Finset.univ.filter
            (fun D₀ : DescendancyDiagram S (m + 2) ↦ activeCount D₀ (m + 1) = t)).card : ℝ) *
            (Fintype.card (Fin S → Fin S) : ℝ) * oneStepProb v t S := by
      rw [show Finset.univ.filter (fun D₁ : DescendancyDiagram S (m + 3) ↦
            activeCount D₁ (m + 2) = v ∧ activeCount D₁ (m + 1) = t) =
          Finset.univ.filter (fun D₁ : DescendancyDiagram S (m + 3) ↦
            ((activeNodes (truncateDiagram (by omega : m ≤ (m + 3) - 2) D₁) (m + 1)).image
                (D₁.parent ⟨m, by omega⟩)).card = v ∧
              activeCount (truncateDiagram (by omega : m ≤ (m + 3) - 2) D₁) (m + 1) = t) by
        ext D₁; simp [activeCount_truncateDiagram (by omega : m ≤ (m + 3) - 2) D₁ le_rfl,
          activeCount_def D₁ (m + 2), activeNodes_step_top D₁],
        card_filter_stepDiagram S m
          (fun D₀ f ↦ ((activeNodes D₀ (m + 1)).image f).card = v ∧ activeCount D₀ (m + 1) = t),
        Nat.cast_sum]
      have hfpos : (0 : ℝ) < (Fintype.card (Fin S → Fin S) : ℝ) := by
        rw [Fintype.card_fun, Fintype.card_fin]; positivity
      have hinner : ∀ D₀ : DescendancyDiagram S (m + 2),
          ((Finset.univ.filter (fun f : Fin S → Fin S ↦
              ((activeNodes D₀ (m + 1)).image f).card = v ∧
                activeCount D₀ (m + 1) = t)).card : ℝ) =
            if activeCount D₀ (m + 1) = t then
              (Fintype.card (Fin S → Fin S) : ℝ) * oneStepProb v t S else 0 := by
        intro D₀; split_ifs with hD₀
        · simp only [hD₀, and_true]
          have h2 := card_filter_card_image_eq_div_card (U := activeNodes D₀ (m + 1)) hD₀ ht₁ v
          rw [div_eq_iff hfpos.ne'] at h2; linarith
        · simp [hD₀]
      simp_rw [hinner]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_assoc]
    have hcard_pos : (0 : ℝ) < (Fintype.card (DescendancyDiagram S (m + 3)) : ℝ) := by
      exact_mod_cast card_descendancyDiagram_pos S (m + 3)
    have hden_pos : (0 : ℝ) < ((Finset.univ.filter
        (fun D₁ : DescendancyDiagram S (m + 3) ↦ activeCount D₁ (m + 1) = t)).card : ℝ) := by
      rwa [uniformDiagramProb_def, div_pos_iff_of_pos_right hcard_pos] at hQ_pos
    rw [uniformDiagramProb_def, uniformDiagramProb_def,
      div_div_div_cancel_right₀ hcard_pos.ne', hnum_card]
    have hden_cast : ((Finset.univ.filter
          (fun D₁ : DescendancyDiagram S (m + 3) ↦ activeCount D₁ (m + 1) = t)).card : ℝ) =
        ((Finset.univ.filter
          (fun D₀ : DescendancyDiagram S (m + 2) ↦ activeCount D₀ (m + 1) = t)).card : ℝ) *
          (Fintype.card (Fin S → Fin S) : ℝ) := by exact_mod_cast hden_card
    rw [hden_cast] at hden_pos ⊢
    exact mul_div_cancel_left₀ _ hden_pos.ne'

/-- Unconditional tower law for expected active node counts: for `1 ≤ i` and `i + 1 ≤ k - 1`,
$$\mathbb{E}[X_{i + 1}] = \frac{1}{|\mathcal{D}(S, k)|} \sum_{D \in \mathcal{D}(S, k)}
\left(S - S\left(1 - \frac{1}{S}\right)^{X_i(D)}\right).$$ -/
theorem expectedActiveCount_succ_eq {S k i : ℕ} (hi : 1 ≤ i) (hk : i + 1 ≤ k - 1) :
    expectedActiveCount S k (i + 1) =
      ∑ D : DescendancyDiagram S k,
        ((S : ℝ) - (S : ℝ) * (1 - 1 / (S : ℝ)) ^ activeCount D i) /
          (Fintype.card (DescendancyDiagram S k) : ℝ) := by
  rw [← Finset.sum_div]
  rcases Nat.eq_zero_or_pos S with rfl | hS
  · have hzero : ∀ D : DescendancyDiagram 0 k, ∀ r, activeCount D r = 0 := by
      intro D r; simp [activeCount_def, activeNodes_def]
    simp [expectedActiveCount_def, hzero]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hi
    have hm_split : m + 1 ≤ k - 2 := by omega
    let Rest := Fin (k - 2 - (m + 1)) → Fin S → Fin S
    have hlhs_split : ∑ D : DescendancyDiagram S k, (activeCount D (m + 1 + 1) : ℝ) =
        (∑ D₁ : DescendancyDiagram S (m + 3), (activeCount D₁ (m + 2) : ℝ)) *
          (Fintype.card Rest : ℝ) := by
      simp_rw [show ∀ D : DescendancyDiagram S k, (activeCount D (m + 1 + 1) : ℝ) =
          (activeCount (truncateDiagram hm_split D) (m + 2) : ℝ) from fun D ↦ by
        rw [activeCount_truncateDiagram hm_split D (by omega : m + 2 ≤ m + 1 + 1)]]
      exact sum_splitDiagram_real S hm_split (fun D₁ ↦ (activeCount D₁ (m + 2) : ℝ))
    have hrhs_split :
        (∑ D : DescendancyDiagram S k,
            ((S : ℝ) - (S : ℝ) * (1 - 1 / (S : ℝ)) ^ activeCount D (m + 1))) =
          (∑ D₁ : DescendancyDiagram S (m + 3),
              ((S : ℝ) - (S : ℝ) * (1 - 1 / (S : ℝ)) ^ activeCount D₁ (m + 1))) *
            (Fintype.card Rest : ℝ) := by
      simp_rw [show ∀ D : DescendancyDiagram S k,
          ((S : ℝ) - (S : ℝ) * (1 - 1 / (S : ℝ)) ^ activeCount D (m + 1)) =
            ((S : ℝ) - (S : ℝ) *
              (1 - 1 / (S : ℝ)) ^ activeCount (truncateDiagram hm_split D) (m + 1)) from
        fun D ↦ by rw [activeCount_truncateDiagram hm_split D (by omega : m + 1 ≤ m + 1 + 1)]]
      exact sum_splitDiagram_real S hm_split
        (fun D₁ ↦ (S : ℝ) - (S : ℝ) * (1 - 1 / (S : ℝ)) ^ activeCount D₁ (m + 1))
    have hstep : (∑ D₁ : DescendancyDiagram S (m + 3), (activeCount D₁ (m + 2) : ℝ)) =
        ∑ D₁ : DescendancyDiagram S (m + 3),
          ((S : ℝ) - (S : ℝ) * (1 - 1 / (S : ℝ)) ^ activeCount D₁ (m + 1)) := by
      simp_rw [show ∀ D₁ : DescendancyDiagram S (m + 3), (activeCount D₁ (m + 2) : ℝ) =
          (((activeNodes (truncateDiagram (by omega : m ≤ (m + 3) - 2) D₁) (m + 1)).image
            (D₁.parent ⟨m, by omega⟩)).card : ℝ) from fun D₁ ↦ by
        rw [activeCount_def, activeNodes_step_top D₁],
        show ∀ D₁ : DescendancyDiagram S (m + 3),
          ((S : ℝ) - (S : ℝ) * (1 - 1 / (S : ℝ)) ^ activeCount D₁ (m + 1)) =
            ((S : ℝ) - (S : ℝ) * (1 - 1 / (S : ℝ)) ^
              activeCount (truncateDiagram (by omega : m ≤ (m + 3) - 2) D₁) (m + 1)) from
        fun D₁ ↦ by rw [activeCount_truncateDiagram (by omega : m ≤ (m + 3) - 2) D₁ le_rfl]]
      rw [sum_stepDiagram_real S m (fun D₀ f ↦ (((activeNodes D₀ (m + 1)).image f).card : ℝ)),
        sum_stepDiagram_real S m
          (fun D₀ _ ↦ (S : ℝ) - (S : ℝ) * (1 - 1 / (S : ℝ)) ^ activeCount D₀ (m + 1))]
      refine Finset.sum_congr rfl fun D₀ _ ↦ ?_
      have ht₁ : 1 ≤ activeCount D₀ (m + 1) := one_le_activeCount D₀ hS (m + 1)
      have hfpos : (0 : ℝ) < (Fintype.card (Fin S → Fin S) : ℝ) := by
        rw [Fintype.card_fun, Fintype.card_fin]; positivity
      have h1 := sum_card_image_div_card_eq (U := activeNodes D₀ (m + 1))
        (activeCount_def D₀ (m + 1)).symm ht₁
      rw [div_eq_iff hfpos.ne'] at h1
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; linarith
    rw [expectedActiveCount_def, hlhs_split, hrhs_split, hstep]

/-! ### 3. Markov Chain Transition Matrix, $S = 3, k = 3$ Example & Swapped-Index Counterexample -/

/-- The $S \times S$ lower-triangular Markov transition matrix $M$ on states $\{1, \dots, S\}$
(indexed $0$-based by `Fin S`, so index `r` represents `r.1 + 1` active nodes), whose $(r, c)$ entry
is the probability `oneStepProb (c.1 + 1) (r.1 + 1) S` of transitioning from `r.1 + 1` active nodes
to `c.1 + 1` active nodes. -/
noncomputable def transitionMatrix (S : ℕ) : Matrix (Fin S) (Fin S) ℝ :=
  Matrix.of fun r c ↦ if c ≤ r then oneStepProb (c.1 + 1) (r.1 + 1) S else 0

theorem transitionMatrix_def (S : ℕ) :
    transitionMatrix S =
      Matrix.of fun r c ↦ if c ≤ r then oneStepProb (c.1 + 1) (r.1 + 1) S else 0 := rfl

@[simp, grind =]
theorem transitionMatrix_apply {S : ℕ} (r c : Fin S) :
    transitionMatrix S r c = if c ≤ r then oneStepProb (c.1 + 1) (r.1 + 1) S else 0 := rfl

/-- Every entry of `transitionMatrix S` equals `oneStepProb (c.1 + 1) (r.1 + 1) S`, since
`oneStepProb` already vanishes above the diagonal (`r < c`). -/
theorem transitionMatrix_eq_oneStepProb {S : ℕ} (r c : Fin S) :
    transitionMatrix S r c = oneStepProb (c.1 + 1) (r.1 + 1) S := by
  rw [transitionMatrix_apply]; split_ifs with hle
  · rfl
  · exact (oneStepProb_eq_zero_of_lt (Nat.succ_pos r.1) (by omega) S).symm

/-- `transitionMatrix S` is lower-triangular: `transitionMatrix S r c = 0` whenever `r < c`. -/
theorem transitionMatrix_apply_of_lt {S : ℕ} {r c : Fin S} (hrc : r < c) :
    transitionMatrix S r c = 0 := by
  rw [transitionMatrix_apply, ite_eq_right (not_le.mpr hrc)]

/-- Every entry of `transitionMatrix S` is nonnegative. -/
theorem transitionMatrix_nonneg {S : ℕ} (r c : Fin S) : 0 ≤ transitionMatrix S r c := by
  rw [transitionMatrix_eq_oneStepProb]; exact oneStepProb_nonneg _ _ _

/-- `transitionMatrix S` is row-stochastic: every row sums to `1`. -/
theorem sum_transitionMatrix_row {S : ℕ} (r : Fin S) :
    ∑ c : Fin S, transitionMatrix S r c = 1 := by
  have hS : 1 ≤ S := by have := r.isLt; omega
  let U : Finset (Fin S) := Finset.univ.filter (fun w : Fin S ↦ w.1 < r.1 + 1)
  have hU_card : U.card = r.1 + 1 := by
    have heq : U = Finset.univ.map ⟨fun x : Fin (r.1 + 1) ↦ ⟨x.1, by omega⟩,
        fun a b h ↦ Fin.ext (Fin.mk.inj h)⟩ := by
      ext w
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      exact ⟨fun hw ↦ ⟨⟨w.1, hw⟩, rfl⟩, fun ⟨x, hx⟩ ↦ hx ▸ x.isLt⟩
    rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  simp_rw [transitionMatrix_eq_oneStepProb,
    ← card_filter_card_image_eq_div_card hU_card (Nat.succ_pos r.1)]
  rw [← Finset.sum_div, ← Nat.cast_sum]
  have hpart : (∑ c : Fin S,
        (Finset.univ.filter (fun f : Fin S → Fin S ↦ (U.image f).card = c.1 + 1)).card) =
      Fintype.card (Fin S → Fin S) := by
    have h0_mem : (⟨0, hS⟩ : Fin S) ∈ U := by
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]; exact Nat.succ_pos r.1
    let idxOf : (Fin S → Fin S) → Fin S := fun f ↦
      ⟨(U.image f).card - 1, by
        have hpos : 1 ≤ (U.image f).card :=
          Finset.one_le_card.mpr ⟨f ⟨0, hS⟩, Finset.mem_image_of_mem f h0_mem⟩
        have hle : (U.image f).card ≤ S := by simpa using (U.image f).card_le_univ
        omega⟩
    have hfib := Finset.card_eq_sum_card_fiberwise
      (f := idxOf) (s := (Finset.univ : Finset (Fin S → Fin S)))
      (t := (Finset.univ : Finset (Fin S))) (fun _ _ ↦ Finset.mem_univ _)
    rw [← Finset.card_univ, hfib]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    congr 1; ext f
    have hpos : 1 ≤ (U.image f).card :=
      Finset.one_le_card.mpr ⟨f ⟨0, hS⟩, Finset.mem_image_of_mem f h0_mem⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, idxOf, Fin.ext_iff]; omega
  have hfpos : (0 : ℝ) < (Fintype.card (Fin S → Fin S) : ℝ) := by
    rw [Fintype.card_fun, Fintype.card_fin]; positivity
  rw [hpart, div_self hfpos.ne']

/-- State `1` (index `⟨0, hS⟩`) is an absorbing state of `transitionMatrix S`. -/
theorem transitionMatrix_zero_row {S : ℕ} (hS : 1 ≤ S) (c : Fin S) :
    transitionMatrix S ⟨0, hS⟩ c = if c.1 = 0 then 1 else 0 := by
  split_ifs with hc0
  · have hc_eq : c = ⟨0, hS⟩ := Fin.ext hc0
    subst hc_eq
    have hsum := sum_transitionMatrix_row (⟨0, hS⟩ : Fin S)
    rw [Finset.sum_eq_single ⟨0, hS⟩] at hsum
    · exact hsum
    · intro b _ hb
      exact transitionMatrix_apply_of_lt
        (Fin.lt_def.mpr (Nat.pos_of_ne_zero fun h ↦ hb (Fin.ext h)))
    · intro h; exact (h (Finset.mem_univ _)).elim
  · exact transitionMatrix_apply_of_lt (Fin.lt_def.mpr (Nat.pos_of_ne_zero hc0))

/-- Exact distribution propagation along the active-node Markov chain: for `1 ≤ S`,
`m + 1 ≤ k - 1`, and `c : Fin S`, the probability that level `m + 1` has `c.1 + 1` active nodes
equals the `(S - 1, c)` entry of `(transitionMatrix S) ^ m`. -/
theorem uniformDiagramProb_activeCount_eq_transitionMatrix_pow {S k m : ℕ} (hS : 1 ≤ S)
    (hm : m + 1 ≤ k - 1) (c : Fin S) :
    uniformDiagramProb S k (fun D ↦ activeCount D (m + 1) = c.1 + 1) =
      (transitionMatrix S ^ m) ⟨S - 1, by omega⟩ c := by
  have hm_split : m ≤ k - 2 := by omega
  have hcongr0 : uniformDiagramProb S k (fun D ↦ activeCount D (m + 1) = c.1 + 1) =
      uniformDiagramProb S k (fun D ↦ activeCount (truncateDiagram hm_split D) (m + 1) = c.1 + 1)
      := uniformDiagramProb_congr fun D ↦ by rw [activeCount_truncateDiagram hm_split D le_rfl]
  rw [hcongr0, uniformDiagramProb_truncate hm_split (fun D₀ ↦ activeCount D₀ (m + 1) = c.1 + 1)]
  clear hm hm_split hcongr0
  induction m generalizing c with
  | zero =>
    have hpos : (0 : ℝ) < (Fintype.card (DescendancyDiagram S 2) : ℝ) := by
      exact_mod_cast card_descendancyDiagram_pos S 2
    rw [pow_zero, Matrix.one_apply, uniformDiagramProb_def]
    by_cases hc : (⟨S - 1, by omega⟩ : Fin S) = c
    · have hc_val : S = c.1 + 1 := by
        have hval := congrArg Fin.val hc; dsimp at hval; omega
      simp [hc_val]
    · have hc_val : S ≠ c.1 + 1 := fun hval ↦ hc (Fin.ext (by dsimp; omega))
      simp [hc, hc_val]
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply]
    have hcongr : Finset.univ.filter
          (fun D₁ : DescendancyDiagram S (m + 3) ↦ activeCount D₁ (m + 2) = c.1 + 1) =
        Finset.univ.filter (fun D₁ : DescendancyDiagram S (m + 3) ↦
          ((activeNodes (truncateDiagram (by omega : m ≤ (m + 3) - 2) D₁) (m + 1)).image
            (D₁.parent ⟨m, by omega⟩)).card = c.1 + 1) := by
      ext D₁; simp [activeCount_def D₁ (m + 2), activeNodes_step_top D₁]
    rw [uniformDiagramProb_def, hcongr,
      card_filter_stepDiagram S m
        (fun D₀ f ↦ ((activeNodes D₀ (m + 1)).image f).card = c.1 + 1), Nat.cast_sum]
    have hfpos : (0 : ℝ) < (Fintype.card (Fin S → Fin S) : ℝ) := by
      rw [Fintype.card_fun, Fintype.card_fin]; positivity
    have hinner : ∀ D₀ : DescendancyDiagram S (m + 2),
        ((Finset.univ.filter (fun f : Fin S → Fin S ↦
            ((activeNodes D₀ (m + 1)).image f).card = c.1 + 1)).card : ℝ) =
          (Fintype.card (Fin S → Fin S) : ℝ) *
            oneStepProb (c.1 + 1) (activeCount D₀ (m + 1)) S := by
      intro D₀
      have h2 := card_filter_card_image_eq_div_card (U := activeNodes D₀ (m + 1))
        (activeCount_def D₀ (m + 1)).symm (one_le_activeCount D₀ hS (m + 1)) (c.1 + 1)
      rw [div_eq_iff hfpos.ne'] at h2; linarith
    simp_rw [hinner]
    let stateOf : DescendancyDiagram S (m + 2) → Fin S := fun D₀ ↦
      ⟨activeCount D₀ (m + 1) - 1, by
        have h1 := one_le_activeCount D₀ hS (m + 1)
        have h2 := activeCount_le D₀ (m + 1)
        omega⟩
    have hpart := Finset.sum_fiberwise_of_maps_to (g := stateOf)
      (f := fun D₀ : DescendancyDiagram S (m + 2) ↦
        (Fintype.card (Fin S → Fin S) : ℝ) * oneStepProb (c.1 + 1) (activeCount D₀ (m + 1)) S)
      (s := Finset.univ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
    rw [← hpart]
    have hcard_step : (Fintype.card (DescendancyDiagram S (m + 3)) : ℝ) =
        (Fintype.card (DescendancyDiagram S (m + 2)) : ℝ) *
          (Fintype.card (Fin S → Fin S) : ℝ) := by
      rw [Fintype.card_congr (stepDiagramEquiv S m), Fintype.card_prod, Nat.cast_mul]
    rw [hcard_step, Finset.sum_div]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hflt : Finset.univ.filter (fun D₀ : DescendancyDiagram S (m + 2) ↦ stateOf D₀ = b) =
        Finset.univ.filter
          (fun D₀ : DescendancyDiagram S (m + 2) ↦ activeCount D₀ (m + 1) = b.1 + 1) := by
      ext D₀; have h1 := one_le_activeCount D₀ hS (m + 1)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, stateOf, Fin.ext_iff]; omega
    have hconst : ∀ D₀ ∈ Finset.univ.filter
          (fun D₀ : DescendancyDiagram S (m + 2) ↦ activeCount D₀ (m + 1) = b.1 + 1),
        (Fintype.card (Fin S → Fin S) : ℝ) * oneStepProb (c.1 + 1) (activeCount D₀ (m + 1)) S =
          (Fintype.card (Fin S → Fin S) : ℝ) * transitionMatrix S b c := by
      intro D₀ hD₀; rw [(Finset.mem_filter.mp hD₀).2, transitionMatrix_eq_oneStepProb]
    rw [hflt, Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
      ← ih b, uniformDiagramProb_def, transitionMatrix_eq_oneStepProb]
    have hcard0_pos : (0 : ℝ) < (Fintype.card (DescendancyDiagram S (m + 2)) : ℝ) := by
      exact_mod_cast card_descendancyDiagram_pos S (m + 2)
    field_simp [hcard0_pos.ne', hfpos.ne']

/-- Exact matrix formula for $A(S, k)$: for `1 ≤ S` and `2 ≤ k`,
$$A(S, k) = \begin{bmatrix} 0 & \cdots & 0 & 1 \end{bmatrix} M^{k - 2}
\begin{bmatrix} 1 \\ 2 \\ \vdots \\ S \end{bmatrix}.$$ -/
theorem expectedSurvivingAncestors_eq_vecMul_dotProduct {S k : ℕ} (hS : 1 ≤ S) (hk : 2 ≤ k) :
    expectedSurvivingAncestors S k =
      (Matrix.vecMul (fun i : Fin S ↦ if i.1 + 1 = S then (1 : ℝ) else 0)
        (transitionMatrix S ^ (k - 2))) ⬝ᵥ (fun j : Fin S ↦ (j.1 + 1 : ℝ)) := by
  have hvec : ∀ j : Fin S, Matrix.vecMul (fun i : Fin S ↦ if i.1 + 1 = S then (1 : ℝ) else 0)
        (transitionMatrix S ^ (k - 2)) j =
      uniformDiagramProb S k (fun D ↦ activeCount D (k - 1) = j.1 + 1) := by
    intro j
    rw [Matrix.vecMul, dotProduct, Finset.sum_eq_single ⟨S - 1, by omega⟩]
    · have htop : (⟨S - 1, by omega⟩ : Fin S).1 + 1 = S := by dsimp; omega
      rw [ite_eq_left htop, one_mul,
        ← uniformDiagramProb_activeCount_eq_transitionMatrix_pow hS
          (by omega : (k - 2) + 1 ≤ k - 1) j, show (k - 2) + 1 = k - 1 by omega]
    · intro i _ hi
      have hne : i.1 + 1 ≠ S := fun heq ↦ hi (Fin.ext (by dsimp; omega))
      rw [ite_eq_right hne, zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [dotProduct]
  simp_rw [hvec, uniformDiagramProb_def, div_mul_eq_mul_div, ← Finset.sum_div]
  rw [expectedSurvivingAncestors_def, expectedActiveCount_def]
  congr 1
  let stateOf : DescendancyDiagram S k → Fin S := fun D ↦
    ⟨activeCount D (k - 1) - 1, by
      have h1 := one_le_activeCount D hS (k - 1)
      have h2 := activeCount_le D (k - 1)
      omega⟩
  rw [← Finset.sum_fiberwise_of_maps_to (g := stateOf)
    (f := fun D : DescendancyDiagram S k ↦ (activeCount D (k - 1) : ℝ))
    (s := Finset.univ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hflt : Finset.univ.filter (fun D : DescendancyDiagram S k ↦ stateOf D = j) =
      Finset.univ.filter (fun D : DescendancyDiagram S k ↦ activeCount D (k - 1) = j.1 + 1) := by
    ext D; have h1 := one_le_activeCount D hS (k - 1)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, stateOf, Fin.ext_iff]; omega
  have hconst : ∀ D ∈ Finset.univ.filter
        (fun D : DescendancyDiagram S k ↦ activeCount D (k - 1) = j.1 + 1),
      (activeCount D (k - 1) : ℝ) = (j.1 + 1 : ℝ) :=
    fun D hD ↦ by exact_mod_cast (Finset.mem_filter.mp hD).2
  rw [hflt, Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]

/-- Explicit $3 \times 3$ evaluation of `transitionMatrix 3`, matching
$$\begin{bmatrix} 1 & 0 & 0 \\ 1/3 & 2/3 & 0 \\ 1/9 & 6/9 & 2/9 \end{bmatrix}.$$ -/
theorem transitionMatrix_three_eq :
    transitionMatrix 3 = Matrix.of fun r c : Fin 3 ↦
      match r.1, c.1 with
      | 0, 0 => 1
      | 1, 0 => 1 / 3
      | 1, 1 => 2 / 3
      | 2, 0 => 1 / 9
      | 2, 1 => 6 / 9
      | 2, 2 => 2 / 9
      | _, _ => 0 := by
  ext r c
  fin_cases r <;> fin_cases c <;>
    norm_num [transitionMatrix_apply, oneStepProb_def, Finset.sum_range_succ, Nat.choose]

/-- For $S = 3$ samples and $k = 3$ districts (two diagram levels), the expected number of
surviving ancestors is $19/9$. -/
theorem expectedSurvivingAncestors_three_three : expectedSurvivingAncestors 3 3 = 19 / 9 := by
  rw [expectedSurvivingAncestors_eq_vecMul_dotProduct (by omega) (by omega),
    show 3 - 2 = 1 by rfl, pow_one, transitionMatrix_three_eq]
  simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three]
  norm_num

/-- The literal unswapped matrix formula `if c ≤ r then oneStepProb (r.1 + 1) (c.1 + 1) S else 0`,
recording the order of arguments `(i, j, S)` prior to swapping row and column state indices. -/
noncomputable def literalTransitionMatrix (S : ℕ) : Matrix (Fin S) (Fin S) ℝ :=
  Matrix.of fun r c ↦ if c ≤ r then oneStepProb (r.1 + 1) (c.1 + 1) S else 0

@[simp, grind =]
theorem literalTransitionMatrix_apply {S : ℕ} (r c : Fin S) :
    literalTransitionMatrix S r c =
      if c ≤ r then oneStepProb (r.1 + 1) (c.1 + 1) S else 0 := rfl

/-- Strict off-diagonal entries of `literalTransitionMatrix S` vanish identically because
`oneStepProb (r.1 + 1) (c.1 + 1) S = 0` for `c < r`; in particular, the `(2, 0)` entry at `S = 3`
is `0` rather than `1 / 9`. -/
theorem literalTransitionMatrix_three_two_zero :
    literalTransitionMatrix 3 ⟨2, by omega⟩ ⟨0, by omega⟩ = 0 := by
  have hle : (⟨0, by omega⟩ : Fin 3) ≤ ⟨2, by omega⟩ := by decide
  rw [literalTransitionMatrix_apply, ite_eq_left hle]
  exact oneStepProb_eq_zero_of_lt (by norm_num) (by norm_num) 3

/-- The `(2, 0)` entry of `literalTransitionMatrix 3` disagrees with `1 / 9`. -/
theorem literalTransitionMatrix_three_two_zero_ne :
    literalTransitionMatrix 3 ⟨2, by omega⟩ ⟨0, by omega⟩ ≠ 1 / 9 := by
  rw [literalTransitionMatrix_three_two_zero]; norm_num

/-- Evaluating `[0, 0, 1] * (literalTransitionMatrix 3)^(3 - 2) * [1, 2, 3]^T` yields `2 / 3`. -/
theorem literalTransitionMatrix_three_vecMul_dotProduct :
    (Matrix.vecMul (fun i : Fin 3 ↦ if i.1 + 1 = 3 then (1 : ℝ) else 0)
      (literalTransitionMatrix 3 ^ (3 - 2))) ⬝ᵥ (fun j : Fin 3 ↦ (j.1 + 1 : ℝ)) = 2 / 3 := by
  have h20 : oneStepProb 3 1 3 = 0 := oneStepProb_eq_zero_of_lt (by norm_num) (by norm_num) 3
  have h21 : oneStepProb 3 2 3 = 0 := oneStepProb_eq_zero_of_lt (by norm_num) (by norm_num) 3
  have h22 : oneStepProb 3 3 3 = 2 / 9 := by
    norm_num [oneStepProb_def, Finset.sum_range_succ, Nat.choose]
  rw [show 3 - 2 = 1 by rfl, pow_one]
  simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three, literalTransitionMatrix_apply, h20, h21, h22]
  norm_num

/-- Replacing `transitionMatrix 3` by `literalTransitionMatrix 3` in the matrix formula for
$A(3, 3)$ yields `2 / 3 ≠ 19 / 9 = expectedSurvivingAncestors 3 3`. -/
theorem literalTransitionMatrix_three_vecMul_dotProduct_ne :
    (Matrix.vecMul (fun i : Fin 3 ↦ if i.1 + 1 = 3 then (1 : ℝ) else 0)
      (literalTransitionMatrix 3 ^ (3 - 2))) ⬝ᵥ (fun j : Fin 3 ↦ (j.1 + 1 : ℝ)) ≠
      expectedSurvivingAncestors 3 3 := by
  rw [literalTransitionMatrix_three_vecMul_dotProduct, expectedSurvivingAncestors_three_three]
  norm_num

end Papers.arxiv_2409_19017
