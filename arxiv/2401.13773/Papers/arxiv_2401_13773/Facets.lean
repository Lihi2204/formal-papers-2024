module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Prasad, Ellen Vitercik,
   Maria-Florina Balcan, Tuomas Sandholm, "New Sequence-Independent Lifting Techniques for
   Cutting Planes and When They Induce Facets", arXiv:2401.13773,
   https://arxiv.org/abs/2401.13773. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_13773.Defs

/-!
# Facet-Defining Lifted Cover Cuts for PC and GNS Lifting

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the
facet-characterization results in Section 2.2 and Appendix D of Prasad, Vitercik, Balcan, and
Sandholm (`arXiv:2401.13773`):

- **Balas--Zemel facet characterization** (`balas_zemel_facet_theorem`): polyhedral extreme-point
  criterion characterizing facet-defining lifted minimal cover cuts.
- **Appendix D inequality** (`facet_claim_prefixSum_gt`): lower bound on sums of weights in
  sloped intervals via the step-sequence decomposition `(stepU, stepV, stepPrefixSum)`.
- **PC lifting facet theorem** (`pcLiftingFn_isFacet`): sufficient conditions under which
  piecewise-constant (PC) lifting yields a facet of `knapsackPolytope a b`.
- **Running 8-item facet example** (`example_facet_fin_eight`): concrete verification of all
  hypotheses of `pcLiftingFn_isFacet` on `Fin 8` together with strict domination over GNS lifting.
- **Half-integral facet remark** (`remark_half_integral_facet_without_pc`): explicit `Fin 6`
  instance illustrating that a half-integral cut can define a facet even when `μ₁ - λ < ρ₁` and
  `pcLiftingFn` fails superadditivity.
- **GNS facet characterization and PC comparison** (`gns_facet_empty_sloped_counterexample`,
  `gns_isFacet_and_dominates_pc`, `gns_strictlyDominates_pc_and_isFacet`): right-endpoint
  facet condition for GNS lifting, weak domination over PC lifting, strict domination when at
  least one non-cover weight lies in a sloped interval, and a `Fin 5` boundary witness when no
  non-cover weight lies in any sloped interval.

## Source correspondence

- `arxiv.tex:130-133`: `balas_zemel_facet_theorem`.
- `appendix.tex:91-128`: `facet_claim_prefixSum_gt`.
- `arxiv.tex:144-146`: `pcLiftingFn_isFacet`.
- `arxiv.tex:182-184`: `example_facet_fin_eight`.
- `arxiv.tex:186-188`: `remark_half_integral_facet_without_pc`.
- `arxiv.tex:191-193`: `gns_facet_empty_sloped_counterexample`,
  `gns_isFacet_and_dominates_pc`, `gns_strictlyDominates_pc_and_isFacet`.

## Formalization Notes

See `README.md#formalization-notes`: Proposition 2.10 yields a facet and weak domination
unconditionally, while strict domination over PC lifting requires at least one non-cover weight
in a sloped interval (demonstrated on `Fin 5` by `gns_facet_empty_sloped_counterexample`).
-/

public section

namespace Papers.arxiv_2401_13773

open PaperLib Optimization.KnapsackCover

section BalasZemelFacet

/-- **Balas--Zemel (1978) Facet Characterization**: for `a j ≤ b` everywhere and a minimal cover
`C`, the lifted cut `∑ j ∈ C, x j + ∑ j ∉ C, α j * x j ≤ |C| - 1` defines a facet of
`knapsackPolytope a b` iff `(α j)_{j ∉ C}` arises via `balasZemelOuterCoeffs` from an extreme
point `δ ∈ [0, 1]^J` of `balasZemelPolyhedron a b C`. -/
theorem balas_zemel_facet_theorem {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a : ι → ℕ} {b : ℕ} {C : Finset ι} (ha : ∀ j, a j ≤ b) (hC : IsMinimalCover a b C)
    {α : ι → ℝ} :
    Convex.IsFacet (knapsackPolytope a b)
        (cutHyperplaneFace a b (liftedCutCoeffs C α) ((C.card : ℝ) - 1)) ↔
      ∃ δ : balasZemelJ a b C → ℝ, (∀ j, δ j ∈ Set.Icc (0 : ℝ) 1) ∧
        δ ∈ Set.extremePoints ℝ (balasZemelPolyhedron a b C) ∧
        ∀ j ∉ C, α j = balasZemelOuterCoeffs a b C δ j :=
  balas_zemel_isFacet_iff ha hC

end BalasZemelFacet

section AppendixDFacetClaim

private lemma guRho_eq_of_pos {ι : Type*} {a : ι → ℕ} {b : ℕ} {C : Finset ι} {h : ℕ}
    (hr : 0 < guRho a b C h) :
    guRho a b C h =
      (sortedWeights a C h : ℝ) - ((sortedWeights a C 0 : ℝ) - coverExcess a b C) := by
  rw [guRho_def] at hr ⊢
  exact max_eq_right (not_lt.mp fun hlt ↦ by simp [hlt.le] at hr)

private noncomputable def stepU {ι : Type*} (a : ι → ℕ) (b : ℕ) (C : Finset ι) (k : ℕ) : ℝ :=
  (sortedWeights a C k : ℝ) - guRho a b C k

private lemma stepU_def {ι : Type*} (a : ι → ℕ) (b : ℕ) (C : Finset ι) (k : ℕ) :
    stepU a b C k = (sortedWeights a C k : ℝ) - guRho a b C k := by rfl

private noncomputable def stepV {ι : Type*} (a : ι → ℕ) (b : ℕ) (C : Finset ι) (k : ℕ) : ℝ :=
  guRho a b C (k + 1)

private lemma stepV_def {ι : Type*} (a : ι → ℕ) (b : ℕ) (C : Finset ι) (k : ℕ) :
    stepV a b C k = guRho a b C (k + 1) := by rfl

private lemma stepU_eq_min {ι : Type*} (a : ι → ℕ) (b : ℕ) (C : Finset ι) (k : ℕ) :
    stepU a b C k =
      min (sortedWeights a C k : ℝ) ((sortedWeights a C 0 : ℝ) - coverExcess a b C) := by
  rw [stepU_def, guRho_def, max_def, min_def]
  split_ifs <;> linarith

private lemma stepU_antitone {ι : Type*} (a : ι → ℕ) (b : ℕ) (C : Finset ι) :
    Antitone (stepU a b C) := fun _ _ hk ↦ by
  rw [stepU_eq_min, stepU_eq_min]
  exact min_le_min (Nat.cast_le.mpr (sortedWeights_antitone a C hk)) le_rfl

private lemma stepV_antitone {ι : Type*} (a : ι → ℕ) (b : ℕ) (C : Finset ι) :
    Antitone (stepV a b C) := fun _ _ hk ↦ by
  rw [stepV_def, stepV_def]
  exact guRho_antitone a b C (Nat.add_le_add_right hk 1)

private lemma stepU_zero {ι : Type*} {a : ι → ℕ} {b : ℕ} {C : Finset ι}
    (hC : IsCover a b C) :
    stepU a b C 0 = (prefixSum a C 1 : ℝ) - coverExcess a b C := by
  rw [stepU_def, guRho_zero hC, prefixSum_succ, prefixSum_zero, zero_add]

private lemma stepU_pred_eq_stepU_zero {ι : Type*} {a : ι → ℕ} {b : ℕ} {C : Finset ι}
    (hC : IsCover a b C) {r : ℕ} (hrpos : 0 < guRho a b C r) :
    stepU a b C (r - 1) = stepU a b C 0 := by
  have hpos' : 0 < guRho a b C (r - 1) :=
    lt_of_lt_of_le hrpos (guRho_antitone a b C (Nat.sub_le r 1))
  rw [stepU_def, guRho_eq_of_pos hpos', stepU_zero hC, prefixSum_succ, prefixSum_zero, zero_add]
  ring

private lemma stepV_le_stepU_zero {ι : Type*} {a : ι → ℕ} {b : ℕ} {C : Finset ι}
    (hC : IsCover a b C)
    (hμρ : guRho a b C 1 ≤ (prefixSum a C 1 : ℝ) - coverExcess a b C) (i : ℕ) :
    stepV a b C i ≤ stepU a b C 0 := by
  rw [stepV_def, stepU_zero hC]
  exact (guRho_antitone a b C (Nat.le_add_left 1 i)).trans hμρ

private lemma stepM_eq {ι : Type*} {a : ι → ℕ} {b : ℕ} {C : Finset ι}
    (hC : IsCover a b C) (k : ℕ) :
    stepPrefixSum (stepU a b C) (stepV a b C) k =
      (prefixSum a C k : ℝ) - coverExcess a b C + guRho a b C k := by
  induction k with
  | zero => simp [prefixSum_zero, guRho_zero hC]
  | succ k ih =>
    rw [stepPrefixSum_succ, ih, prefixSum_succ, Nat.cast_add, stepU_def, stepV_def]
    ring

private lemma stepM_add_stepU {ι : Type*} {a : ι → ℕ} {b : ℕ} {C : Finset ι}
    (hC : IsCover a b C) (k : ℕ) :
    stepPrefixSum (stepU a b C) (stepV a b C) k + stepU a b C k =
      (prefixSum a C (k + 1) : ℝ) - coverExcess a b C := by
  rw [stepM_eq hC k, stepU_def, prefixSum_succ, Nat.cast_add]
  ring

private lemma stepM_add_le {ι : Type*} {a : ι → ℕ} {b : ℕ} {C : Finset ι} (k₁ k₂ : ℕ) :
    stepPrefixSum (stepU a b C) (stepV a b C) (k₁ + k₂) ≤
      stepPrefixSum (stepU a b C) (stepV a b C) k₁ +
        stepPrefixSum (stepU a b C) (stepV a b C) k₂ := by
  rw [stepPrefixSum_def, Finset.sum_range_add, stepPrefixSum_def, stepPrefixSum_def]
  exact add_le_add_right (Finset.sum_le_sum fun i _ ↦
    add_le_add (stepU_antitone a b C (Nat.le_add_left i k₁))
      (stepV_antitone a b C (Nat.le_add_left i k₁))) _

private lemma stepM_sum_le {ι : Type*} {a : ι → ℕ} {b : ℕ} {C : Finset ι}
    (Q : Finset ι) (f : ι → ℕ) :
    stepPrefixSum (stepU a b C) (stepV a b C) (∑ j ∈ Q, f j) ≤
      ∑ j ∈ Q, stepPrefixSum (stepU a b C) (stepV a b C) (f j) := by
  classical
  induction Q using Finset.induction_on with
  | empty => simp
  | @insert j Q hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    linarith [stepM_add_le (a := a) (b := b) (C := C) (f j) (∑ x ∈ Q, f x)]

private lemma stepM_add_le_mul {ι : Type*} {a : ι → ℕ} {b : ℕ} {C : Finset ι}
    (hC : IsCover a b C) (hμρ : guRho a b C 1 ≤ (prefixSum a C 1 : ℝ) - coverExcess a b C)
    (n l : ℕ) :
    stepPrefixSum (stepU a b C) (stepV a b C) (n + l) ≤
      stepPrefixSum (stepU a b C) (stepV a b C) n + ((2 * l : ℕ) : ℝ) * stepU a b C 0 := by
  rw [stepPrefixSum_def, Finset.sum_range_add, ← stepPrefixSum_def]
  have hsum : ∑ i ∈ Finset.range l, (stepU a b C (n + i) + stepV a b C (n + i)) ≤
      ((2 * l : ℕ) : ℝ) * stepU a b C 0 := by
    calc
      ∑ i ∈ Finset.range l, (stepU a b C (n + i) + stepV a b C (n + i))
          ≤ ∑ _ ∈ Finset.range l, (stepU a b C 0 + stepU a b C 0) :=
        Finset.sum_le_sum fun i _ ↦ add_le_add
          (stepU_antitone a b C (Nat.zero_le _)) (stepV_le_stepU_zero hC hμρ _)
      _ = ((2 * l : ℕ) : ℝ) * stepU a b C 0 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  linarith

private lemma facet_claim_prefixSum_gt_of_nonempty {ι : Type*} [DecidableEq ι]
    {a : ι → ℕ} {b : ℕ} {C : Finset ι} (hC : IsMinimalCover a b C)
    (hμρ : guRho a b C 1 ≤ (prefixSum a C 1 : ℝ) - coverExcess a b C)
    {Q : Finset ι} (hQ : Q.Nonempty) {h : ι → ℕ}
    (hh : ∀ j ∈ Q, 1 ≤ h j ∧ h j < C.card ∧ (a j : ℝ) ∈ slopedInterval a b C (h j)) :
    (prefixSum a C (∑ j ∈ Q, h j - Q.card / 2) : ℝ) - coverExcess a b C <
      ∑ j ∈ Q, (a j : ℝ) := by
  let u := stepU a b C
  let v := stepV a b C
  let M := stepPrefixSum u v
  let H := ∑ j ∈ Q, h j
  let m := Q.card
  let n := H - m
  have hH_split : H = ∑ j ∈ Q, (h j - 1) + m := by
    dsimp only [H, m]
    rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j hj ↦ (Nat.sub_add_cancel (hh j hj).1).symm
  have hmH : m ≤ H := by omega
  have hn_sum : n = ∑ j ∈ Q, (h j - 1) := by omega
  have hu_eq : ∀ j ∈ Q, u (h j - 1) = u 0 := fun j hj ↦
    stepU_pred_eq_stepU_zero hC.isCover
      (slopedInterval_nonempty_iff.mp ⟨(a j : ℝ), (hh j hj).2.2⟩)
  have hsum_u : ∑ j ∈ Q, u (h j - 1) = (m : ℝ) * u 0 := by
    rw [Finset.sum_congr rfl hu_eq, Finset.sum_const, nsmul_eq_mul]
  have hsum_lt : ∑ j ∈ Q, (M (h j - 1) + u (h j - 1)) < ∑ j ∈ Q, (a j : ℝ) := by
    refine Finset.sum_lt_sum_of_nonempty hQ fun j hj ↦ ?_
    rw [stepM_add_stepU hC.isCover, Nat.sub_add_cancel (hh j hj).1]
    exact (mem_slopedInterval_iff.mp (hh j hj).2.2).1
  have hM_bound : M n + (m : ℝ) * u 0 ≤ ∑ j ∈ Q, (M (h j - 1) + u (h j - 1)) := by
    rw [hn_sum, ← hsum_u, Finset.sum_add_distrib]
    have hms : M (∑ j ∈ Q, (h j - 1)) ≤ ∑ j ∈ Q, M (h j - 1) := stepM_sum_le Q fun j ↦ h j - 1
    linarith
  have hmain : (prefixSum a C (H - m / 2) : ℝ) - coverExcess a b C ≤ M n + (m : ℝ) * u 0 := by
    rcases Nat.even_or_odd' m with ⟨l, hm | hm⟩
    · have hdiv : m / 2 = l := by omega
      have hidx : H - m / 2 = n + l := by omega
      rw [hidx]
      have hMeq : M (n + l) =
          (prefixSum a C (n + l) : ℝ) - coverExcess a b C + guRho a b C (n + l) :=
        stepM_eq hC.isCover (n + l)
      have hMle : M (n + l) ≤ M n + ((2 * l : ℕ) : ℝ) * u 0 :=
        stepM_add_le_mul hC.isCover hμρ n l
      have hrnn := guRho_nonneg a b C (n + l)
      have hm_cast : (m : ℝ) * u 0 = ((2 * l : ℕ) : ℝ) * u 0 := by
        rw [show (m : ℝ) = ((2 * l : ℕ) : ℝ) by exact_mod_cast hm]
      linarith
    · have hdiv : m / 2 = l := by omega
      have hidx : H - m / 2 = (n + l) + 1 := by omega
      rw [hidx]
      have hMu : M (n + l) + u (n + l) = (prefixSum a C ((n + l) + 1) : ℝ) - coverExcess a b C :=
        stepM_add_stepU hC.isCover (n + l)
      have hMle : M (n + l) ≤ M n + ((2 * l : ℕ) : ℝ) * u 0 :=
        stepM_add_le_mul hC.isCover hμρ n l
      have hule : u (n + l) ≤ u 0 := stepU_antitone a b C (Nat.zero_le (n + l))
      have hm_cast : (m : ℝ) * u 0 = ((2 * l : ℕ) : ℝ) * u 0 + u 0 := by
        rw [show (m : ℝ) = ((2 * l : ℕ) : ℝ) + 1 by rw [hm, Nat.cast_add, Nat.cast_one]]; ring
      linarith
  exact hmain.trans_lt (hM_bound.trans_lt hsum_lt)

/-- Lower bound on sloped weight sums: if `μ₁ - λ ≥ ρ₁` and `Q` is a set of at least `3` items
whose weights lie in sloped intervals `S_{h_j}` (`1 ≤ h_j < |C|`), then
`μ_{∑_{j ∈ Q} h_j - ⌊|Q|/2⌋} - λ < ∑_{j ∈ Q} a_j`. -/
theorem facet_claim_prefixSum_gt {ι : Type*} [DecidableEq ι]
    {a : ι → ℕ} {b : ℕ} {C : Finset ι} (hC : IsMinimalCover a b C)
    (hμρ : guRho a b C 1 ≤ (prefixSum a C 1 : ℝ) - coverExcess a b C)
    {Q : Finset ι} (hQ3 : 3 ≤ Q.card) {h : ι → ℕ}
    (hh : ∀ j ∈ Q, 1 ≤ h j ∧ h j < C.card ∧ (a j : ℝ) ∈ slopedInterval a b C (h j)) :
    (prefixSum a C (∑ j ∈ Q, h j - Q.card / 2) : ℝ) - coverExcess a b C <
      ∑ j ∈ Q, (a j : ℝ) :=
  facet_claim_prefixSum_gt_of_nonempty hC hμρ (Finset.card_pos.mp (by omega)) hh

end AppendixDFacetClaim

section PCLiftingFacet

private lemma zero_mem_balasZemelI {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a : ι → ℕ} {b : ℕ} {C : Finset ι} (hC : IsMinimalCover a b C)
    {j : ι} (hjC : j ∉ C) (haj0 : a j = 0) :
    j ∈ balasZemelI a b C ∧ tierIndex a C (a j) = 0 := by
  have hti : tierIndex a C (a j) = 0 := (tierIndex_eq_iff hC.isCover (by omega)
    hC.nonempty.card_pos).mpr ⟨by simp [haj0], by
      simpa [haj0, prefixSum_succ, prefixSum_zero] using
        sortedWeights_pos_of_mem hC hC.nonempty.card_pos⟩
  have h0 : (0 : ℝ) ≤ (prefixSum a C 1 : ℝ) - coverExcess a b C := by
    rw [prefixSum_succ, prefixSum_zero, zero_add]
    exact sub_nonneg.mpr (coverExcess_le_sortedWeights hC hC.nonempty.card_pos)
  refine ⟨mem_balasZemelI_iff.mpr ⟨hjC, ?_⟩, hti⟩
  rw [hti, Nat.zero_add, haj0, Nat.cast_zero]
  exact h0

private lemma mem_balasZemelI_of_mem_flatInterval {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a : ι → ℕ} {b : ℕ} {C : Finset ι} (hC : IsCover a b C)
    {j : ι} (hjC : j ∉ C) (haj : a j ≤ b) {h : ℕ} (hh : h < C.card)
    (hzf : (a j : ℝ) ∈ flatInterval a b C h) (hflat : prefixSum a C h ≤ a j) :
    j ∈ balasZemelI a b C ∧ tierIndex a C (a j) = h := by
  have hzm := mem_flatInterval_iff.mp hzf
  have hlt : a j < prefixSum a C (h + 1) := by
    have hpos : 0 < coverExcess a b C := coverExcess_pos hC
    exact Nat.cast_lt (α := ℝ).mp (by linarith [hzm.2])
  have hti : tierIndex a C (a j) = h :=
    (tierIndex_eq_iff hC haj hh).mpr ⟨hflat, hlt⟩
  exact ⟨mem_balasZemelI_iff.mpr ⟨hjC, hti ▸ hzm.2⟩, hti⟩

private lemma mem_balasZemelJ_of_mem_slopedInterval {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a : ι → ℕ} {b : ℕ} {C : Finset ι} (hC : IsMinimalCover a b C)
    (hρpos : 0 < guRho a b C 1)
    {j : ι} (hjC : j ∉ C) (haj : a j ≤ b) {h : ℕ} (h1 : 1 ≤ h) (hh : h < C.card)
    (hzs : (a j : ℝ) ∈ slopedInterval a b C h)
    (hS_j : guRho a b C 1 / 2 < guRho a b C h ∧
      (a j : ℝ) ≤ (prefixSum a C h : ℝ) - coverExcess a b C + guRho a b C h -
        guRho a b C 1 / 2) :
    j ∈ balasZemelJ a b C ∧ tierIndex a C (a j) = h - 1 := by
  have hzm := mem_slopedInterval_iff.mp hzs
  have hrpos : 0 < guRho a b C h := lt_trans (half_pos hρpos) hS_j.1
  have hρ_le_cov : guRho a b C h ≤ coverExcess a b C := by
    rw [guRho_eq_of_pos hrpos]
    have hsw : (sortedWeights a C h : ℝ) ≤ sortedWeights a C 0 :=
      Nat.cast_le.mpr (sortedWeights_antitone a C (Nat.zero_le h))
    linarith
  have hlt_mu : (a j : ℝ) < (prefixSum a C h : ℝ) := by
    linarith [half_pos hρpos, hS_j.2, hρ_le_cov]
  have hlo_mu : (prefixSum a C (h - 1) : ℝ) < (a j : ℝ) := by
    have hps : prefixSum a C h = prefixSum a C (h - 1) + sortedWeights a C (h - 1) := by
      have hsucc := prefixSum_succ a C (h - 1)
      rwa [Nat.sub_add_cancel h1] at hsucc
    have hce := coverExcess_le_sortedWeights hC (by omega : h - 1 < C.card)
    rw [hps, Nat.cast_add] at hzm
    linarith [hzm.1]
  have hti : tierIndex a C (a j) = h - 1 := (tierIndex_eq_iff hC.isCover haj
    (by omega : h - 1 < C.card)).mpr ⟨Nat.le_of_lt (Nat.cast_lt (α := ℝ).mp hlo_mu), by
      rw [Nat.sub_add_cancel h1]; exact Nat.cast_lt (α := ℝ).mp hlt_mu⟩
  exact ⟨mem_balasZemelJ_iff.mpr ⟨hjC, by
    rw [hti, Nat.sub_add_cancel h1]; exact hzm.1⟩, hti⟩

private lemma pair_mem_subsets_and_rhs_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a : ι → ℕ} {b : ℕ} {C : Finset ι} (ha : ∀ j, a j ≤ b) (hC : IsMinimalCover a b C)
    (hS : ∀ j ∉ C, ∀ h, 1 ≤ h → h < C.card → (a j : ℝ) ∈ slopedInterval a b C h →
      guRho a b C 1 / 2 < guRho a b C h ∧
      (a j : ℝ) ≤ (prefixSum a C h : ℝ) - coverExcess a b C + guRho a b C h -
        guRho a b C 1 / 2)
    {i j : ι} (hiJ : i ∈ balasZemelJ a b C) (hjJ : j ∈ balasZemelJ a b C) (hij : i ≠ j)
    (hi1 : (a i : ℝ) ∈ slopedInterval a b C 1)
    {h : ℕ} (h1 : 1 ≤ h) (hh : h < C.card) (hjS : (a j : ℝ) ∈ slopedInterval a b C h)
    (hti_i : tierIndex a C (a i) = 0) (hti_j : tierIndex a C (a j) = h - 1) :
    ∃ hmem : ({i, j} : Finset ι) ∈ balasZemelSubsets a b C,
      balasZemelRhs a b C ⟨{i, j}, hmem⟩ = 1 := by
  have hiC := (mem_balasZemelJ_iff.mp hiJ).1
  have hjC := (mem_balasZemelJ_iff.mp hjJ).1
  have hC2 : 1 < C.card := hC.two_le_card fun _ _ ↦ ha _
  have hSi := hS i hiC 1 le_rfl hC2 hi1
  have hSj := hS j hjC h h1 hh hjS
  have hrpos : 0 < guRho a b C h := slopedInterval_nonempty_iff.mp ⟨_, hjS⟩
  have hsum_le : (a i : ℝ) + (a j : ℝ) ≤
      (prefixSum a C (h + 1) : ℝ) - coverExcess a b C := by
    have h1' : (prefixSum a C 1 : ℝ) = sortedWeights a C 0 := by
      simp [prefixSum_succ, prefixSum_zero]
    have h2' : (prefixSum a C (h + 1) : ℝ) =
        (prefixSum a C h : ℝ) + (sortedWeights a C h : ℝ) := by
      rw [prefixSum_succ, Nat.cast_add]
    have hrh := guRho_eq_of_pos hrpos
    linarith [hSi.2, hSj.2]
  have hle_b : a i + a j ≤ b := by
    have hmono : (prefixSum a C (h + 1) : ℝ) ≤ prefixSum a C C.card :=
      Nat.cast_le.mpr (prefixSum_mono a C hh)
    have hb : (a i : ℝ) + (a j : ℝ) ≤ (b : ℝ) := by rw [coverExcess_def] at hsum_le; linarith
    exact Nat.cast_le (α := ℝ).mp (by push_cast; exact hb)
  have hsub : ({i, j} : Finset ι) ∈ balasZemelSubsets a b C := by
    refine mem_balasZemelSubsets_iff.mpr ⟨fun k hk ↦ ?_, Finset.insert_nonempty i {j}, ?_⟩
    · rcases Finset.mem_insert.mp hk with rfl | hk'
      exacts [hiJ, (Finset.mem_singleton.mp hk') ▸ hjJ]
    · rw [Finset.sum_pair hij]; exact hle_b
  have hai_pos : 0 < (a i : ℝ) := by
    have h0 := coverExcess_le_sortedWeights hC hC.nonempty.card_pos
    have h1' : (prefixSum a C 1 : ℝ) = sortedWeights a C 0 := by
      simp [prefixSum_succ, prefixSum_zero]
    linarith [(mem_slopedInterval_iff.mp hi1).1]
  have hlo : (prefixSum a C h : ℝ) - coverExcess a b C < (a i : ℝ) + (a j : ℝ) := by
    linarith [(mem_slopedInterval_iff.mp hjS).1, hai_pos]
  have hlift : liftingFn a b C ((a i : ℝ) + (a j : ℝ)) = (h : ℝ) :=
    balas_liftingFn_eq_of_mem_Ioc hh hlo hsum_le
  refine ⟨hsub, ?_⟩
  rw [balasZemelRhs_apply, Finset.sum_pair hij, Finset.sum_pair hij, hlift, hti_i, hti_j,
    Nat.cast_zero, zero_add, Nat.cast_sub h1, Nat.cast_one]
  ring

private lemma le_liftingFn_of_lt_prefixSum_sub {ι : Type*} [DecidableEq ι]
    {a : ι → ℕ} {b : ℕ} {C : Finset ι} (hC : IsMinimalCover a b C)
    {k : ℕ} {z : ℝ} (hzb : z ≤ (b : ℝ))
    (hlt : (prefixSum a C k : ℝ) - coverExcess a b C < z) :
    (k : ℝ) ≤ liftingFn a b C z := by
  have hk_lt : k < C.card := by
    by_contra hge
    have hle : (prefixSum a C C.card : ℝ) ≤ prefixSum a C k :=
      Nat.cast_le.mpr (prefixSum_mono a C (not_lt.mp hge))
    rw [coverExcess_def] at hlt; linarith
  have h_succ : (prefixSum a C k : ℝ) - coverExcess a b C <
      (prefixSum a C (k + 1) : ℝ) - coverExcess a b C := by
    rw [prefixSum_succ, Nat.cast_add]
    linarith [Nat.cast_pos (α := ℝ).mpr (sortedWeights_pos_of_mem hC hk_lt)]
  by_cases hz_le : z ≤ (prefixSum a C (k + 1) : ℝ) - coverExcess a b C
  · exact (balas_liftingFn_eq_of_mem_Ioc hk_lt hlt hz_le).ge
  · have h_eq := balas_liftingFn_eq_of_mem_Ioc hk_lt h_succ le_rfl
    exact h_eq ▸ monotone_liftingFn a b C (not_le.mp hz_le).le

/-- **PC lifting facet theorem**: under `μ₁ - λ ≥ ρ₁ > 0`, at least three non-cover weights in
`S₁`, and the sloped/flat interval placement hypotheses, the PC-lifted cover cut
`∑ j ∈ C, x j + ∑ j ∉ C, pcLiftingFn a b C (a j) * x j ≤ |C| - 1` defines a facet of
`knapsackPolytope a b`. -/
theorem pcLiftingFn_isFacet {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a : ι → ℕ} {b : ℕ} {C : Finset ι}
    (ha : ∀ j, a j ≤ b)
    (hC : IsMinimalCover a b C)
    (hμρ : guRho a b C 1 ≤ (prefixSum a C 1 : ℝ) - coverExcess a b C)
    (hρpos : 0 < guRho a b C 1)
    (hJ1 : 3 ≤ ({j : ι | j ∉ C ∧ (a j : ℝ) ∈ slopedInterval a b C 1} : Set ι).ncard)
    (hS : ∀ j ∉ C, ∀ h, 1 ≤ h → h < C.card → (a j : ℝ) ∈ slopedInterval a b C h →
      guRho a b C 1 / 2 < guRho a b C h ∧
      (a j : ℝ) ≤ (prefixSum a C h : ℝ) - coverExcess a b C + guRho a b C h -
        guRho a b C 1 / 2)
    (hF : ∀ j ∉ C, ∀ h, h < C.card → (a j : ℝ) ∈ flatInterval a b C h →
      prefixSum a C h ≤ a j) :
    Convex.IsFacet (knapsackPolytope a b)
      (cutHyperplaneFace a b
        (liftedCutCoeffs C fun j ↦ pcLiftingFn a b C (a j : ℝ))
        ((C.card : ℝ) - 1)) := by
  let δ : balasZemelJ a b C → ℝ := fun _ ↦ 1 / 2
  have hmemJ_exists : ∀ j ∈ balasZemelJ a b C,
      ∃ h, 1 ≤ h ∧ h < C.card ∧ (a j : ℝ) ∈ slopedInterval a b C h := by
    intro j hjJ
    have hjC := (mem_balasZemelJ_iff.mp hjJ).1
    have hjI : j ∉ balasZemelI a b C :=
      Finset.disjoint_right.mp (balasZemelI_disjoint_balasZemelJ a b C) hjJ
    rcases Nat.eq_zero_or_pos (a j) with haj0 | haj_pos
    · exact absurd (zero_mem_balasZemelI hC hjC haj0).1 hjI
    · have haIoc : (a j : ℝ) ∈ Set.Ioc 0 (b : ℝ) :=
        ⟨Nat.cast_pos.mpr haj_pos, Nat.cast_le.mpr (ha j)⟩
      rcases exists_mem_flatInterval_or_slopedInterval_of_mem_Ioc hC haIoc with
        ⟨h, hh, hzf⟩ | ⟨h, h1, hh, hzs⟩
      · exact absurd (mem_balasZemelI_of_mem_flatInterval hC.isCover hjC (ha j) hh hzf
          (hF j hjC h hh hzf)).1 hjI
      · exact ⟨h, h1, hh, hzs⟩
  let hOf : ι → ℕ := fun j ↦
    if hj : j ∈ balasZemelJ a b C then (hmemJ_exists j hj).choose else 0
  have hhOf : ∀ j ∈ balasZemelJ a b C,
      1 ≤ hOf j ∧ hOf j < C.card ∧ (a j : ℝ) ∈ slopedInterval a b C (hOf j) := by
    intro j hj
    dsimp only [hOf]
    rw [dite_eq_left hj]
    exact (hmemJ_exists j hj).choose_spec
  have htiJ : ∀ j ∈ balasZemelJ a b C, tierIndex a C (a j) = hOf j - 1 := by
    intro j hj
    have hspec := hhOf j hj
    exact (mem_balasZemelJ_of_mem_slopedInterval hC hρpos (mem_balasZemelJ_iff.mp hj).1 (ha j)
      hspec.1 hspec.2.1 hspec.2.2 (hS j (mem_balasZemelJ_iff.mp hj).1 (hOf j) hspec.1 hspec.2.1
        hspec.2.2)).2
  have hα_eq : ∀ j ∉ C, pcLiftingFn a b C (a j : ℝ) = balasZemelOuterCoeffs a b C δ j := by
    intro j hjC
    by_cases hjJ : j ∈ balasZemelJ a b C
    · have hspec := hhOf j hjJ
      rw [pcLiftingFn_eq_of_mem_slopedInterval hC hspec.1 hspec.2.1 hspec.2.2,
        balasZemelOuterCoeffs_of_mem hjJ, htiJ j hjJ, Nat.cast_sub hspec.1, Nat.cast_one]
      dsimp [δ]; ring
    · have hjI : j ∈ balasZemelI a b C :=
        (Finset.mem_union.mp (balasZemelI_union_balasZemelJ a b C ▸
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hjC⟩)).resolve_right hjJ
      rw [balasZemelOuterCoeffs_of_notMem hjJ]
      rcases Nat.eq_zero_or_pos (a j) with haj0 | haj_pos
      · have hti0 := (zero_mem_balasZemelI hC hjC haj0).2
        rw [hti0, haj0]
        simp
      · have haIoc : (a j : ℝ) ∈ Set.Ioc 0 (b : ℝ) :=
          ⟨Nat.cast_pos.mpr haj_pos, Nat.cast_le.mpr (ha j)⟩
        rcases exists_mem_flatInterval_or_slopedInterval_of_mem_Ioc hC haIoc with
          ⟨h, hh, hzf⟩ | ⟨h, h1, hh, hzs⟩
        · rw [pcLiftingFn_eq_of_mem_flatInterval hC hh hzf,
            (mem_balasZemelI_of_mem_flatInterval hC.isCover hjC (ha j) hh hzf
              (hF j hjC h hh hzf)).2]
        · exact absurd (mem_balasZemelJ_of_mem_slopedInterval hC hρpos hjC (ha j) h1 hh hzs
            (hS j hjC h h1 hh hzs)).1 hjJ
  have hsum_delta (Q : balasZemelSubsets a b C) :
      (∑ j : balasZemelJ a b C, if (j : ι) ∈ (Q : Finset ι) then δ j else 0) =
        ((Q : Finset ι).card : ℝ) / 2 := by
    have hQsub : (Q : Finset ι) ⊆ balasZemelJ a b C := (mem_balasZemelSubsets_iff.mp Q.2).1
    have h1 : (∑ j : balasZemelJ a b C, if (j : ι) ∈ (Q : Finset ι) then δ j else 0) =
        ∑ j ∈ balasZemelJ a b C, if j ∈ (Q : Finset ι) then (1 / 2 : ℝ) else 0 := by
      rw [← Finset.sum_coe_sort (balasZemelJ a b C)]
    rw [h1, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr hQsub, Finset.sum_const, nsmul_eq_mul]
    ring
  have hδ_poly : δ ∈ balasZemelPolyhedron a b C := by
    rw [mem_balasZemelPolyhedron_iff]
    intro Q
    rw [hsum_delta Q, balasZemelRhs_apply]
    have hQsub := (mem_balasZemelSubsets_iff.mp Q.2).1
    have hQne := (mem_balasZemelSubsets_iff.mp Q.2).2.1
    have hQb : (∑ j ∈ (Q : Finset ι), (a j : ℝ)) ≤ (b : ℝ) := by
      simpa [Nat.cast_sum] using Nat.cast_le (α := ℝ).mpr (mem_balasZemelSubsets_iff.mp Q.2).2.2
    have hti_sum : ∑ j ∈ (Q : Finset ι), (tierIndex a C (a j) : ℝ) =
        ∑ j ∈ (Q : Finset ι), (hOf j : ℝ) - ((Q : Finset ι).card : ℝ) := by
      rw [Finset.sum_congr rfl fun j hj ↦ by
        rw [htiJ j (hQsub hj), Nat.cast_sub (hhOf j (hQsub hj)).1, Nat.cast_one],
        Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard_half : ((Q : Finset ι).card : ℝ) / 2 ≤
        ((Q : Finset ι).card : ℝ) - (((Q : Finset ι).card / 2 : ℕ) : ℝ) := by
      have hnat : ((2 * ((Q : Finset ι).card / 2) : ℕ) : ℝ) ≤ ((Q : Finset ι).card : ℝ) :=
        Nat.cast_le.mpr (by omega)
      push_cast at hnat
      linarith
    have hcard_le_H : (Q : Finset ι).card / 2 ≤ ∑ j ∈ (Q : Finset ι), hOf j := by
      have h1 : (Q : Finset ι).card ≤ ∑ j ∈ (Q : Finset ι), hOf j := by
        rw [Finset.card_eq_sum_ones]
        exact Finset.sum_le_sum fun j hj ↦ (hhOf j (hQsub hj)).1
      omega
    have hlift_ge : (((∑ j ∈ (Q : Finset ι), hOf j - (Q : Finset ι).card / 2 : ℕ) : ℝ)) ≤
        liftingFn a b C (∑ j ∈ (Q : Finset ι), (a j : ℝ)) := by
      refine le_liftingFn_of_lt_prefixSum_sub hC hQb ?_
      rcases lt_trichotomy (Q : Finset ι).card 2 with hlt2 | hcard2 | hgt2
      · have hcard1 : (Q : Finset ι).card = 1 := by
          have := hQne.card_pos; omega
        obtain ⟨j, hjeq⟩ := Finset.card_eq_one.mp hcard1
        have hjJ : j ∈ balasZemelJ a b C := hQsub (hjeq ▸ Finset.mem_singleton_self j)
        simp only [hjeq, Finset.sum_singleton, Finset.card_singleton, Nat.reduceDiv, Nat.sub_zero]
        exact (mem_slopedInterval_iff.mp (hhOf j hjJ).2.2).1
      · obtain ⟨j₁, j₂, hjne, hjeq⟩ := Finset.card_eq_two.mp hcard2
        have hj₁ : j₁ ∈ balasZemelJ a b C :=
          hQsub (hjeq ▸ Finset.mem_insert_self j₁ {j₂})
        have hj₂ : j₂ ∈ balasZemelJ a b C :=
          hQsub (hjeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j₂))
        have h1₁ := (hhOf j₁ hj₁).1
        have hlt₁ := (hhOf j₁ hj₁).2.1
        have hps_le : (prefixSum a C (hOf j₁ + hOf j₂ - 1) : ℝ) ≤
            (prefixSum a C (hOf j₁ - 1) : ℝ) + (prefixSum a C (hOf j₂) : ℝ) := by
          have hnat : prefixSum a C ((hOf j₁ - 1) + hOf j₂) ≤
              prefixSum a C (hOf j₁ - 1) + prefixSum a C (hOf j₂) := by
            simp only [prefixSum_def, Finset.sum_range_add]
            exact Nat.add_le_add_left (Finset.sum_le_sum fun k _ ↦
              sortedWeights_antitone a C (Nat.le_add_left k (hOf j₁ - 1))) _
          rw [show (hOf j₁ - 1) + hOf j₂ = hOf j₁ + hOf j₂ - 1 by omega] at hnat
          exact_mod_cast hnat
        have hps_split : (prefixSum a C (hOf j₁ - 1) : ℝ) ≤
            (prefixSum a C (hOf j₁) : ℝ) - coverExcess a b C := by
          have hsucc := prefixSum_succ a C (hOf j₁ - 1)
          rw [Nat.sub_add_cancel h1₁] at hsucc
          have hce := coverExcess_le_sortedWeights hC (by omega : hOf j₁ - 1 < C.card)
          have hreal : (prefixSum a C (hOf j₁) : ℝ) =
              (prefixSum a C (hOf j₁ - 1) : ℝ) + (sortedWeights a C (hOf j₁ - 1) : ℝ) := by
            exact_mod_cast hsucc
          linarith
        rw [hjeq, Finset.sum_pair hjne, Finset.sum_pair hjne, Finset.card_pair hjne,
          show (2 : ℕ) / 2 = 1 from rfl]
        linarith [(mem_slopedInterval_iff.mp (hhOf j₁ hj₁).2.2).1,
          (mem_slopedInterval_iff.mp (hhOf j₂ hj₂).2.2).1]
      · exact facet_claim_prefixSum_gt hC hμρ (by omega) fun j hj ↦ hhOf j (hQsub hj)
    have hcast_lhs : ((∑ j ∈ (Q : Finset ι), hOf j - (Q : Finset ι).card / 2 : ℕ) : ℝ) =
        ∑ j ∈ (Q : Finset ι), (hOf j : ℝ) - ((Q : Finset ι).card / 2 : ℕ) := by
      rw [Nat.cast_sub hcard_le_H, Nat.cast_sum]
    linarith
  have hδ_ext : δ ∈ Set.extremePoints ℝ (balasZemelPolyhedron a b C) := by
    classical
    refine mem_extremePoints_balasZemelPolyhedron_iff.mpr ⟨hδ_poly, fun w hw ↦ ?_⟩
    have hC2 : 1 < C.card := hC.two_le_card fun _ _ ↦ ha _
    let J1 := Finset.univ.filter fun j ↦ j ∉ C ∧ (a j : ℝ) ∈ slopedInterval a b C 1
    have hJ1_coe : (J1 : Set ι) = {j : ι | j ∉ C ∧ (a j : ℝ) ∈ slopedInterval a b C 1} := by
      ext j; simp [J1]
    have hJ1_card : 3 ≤ J1.card := by rwa [← Set.ncard_coe_finset J1, hJ1_coe]
    have hJ1_sub : ∀ j ∈ J1, j ∈ balasZemelJ a b C ∧ (a j : ℝ) ∈ slopedInterval a b C 1 ∧
        tierIndex a C (a j) = 0 := fun j hj ↦ by
      have hj' : j ∈ Finset.univ.filter fun j ↦ j ∉ C ∧ (a j : ℝ) ∈ slopedInterval a b C 1 := hj
      have hj'' := Finset.mem_filter.mp hj'
      have hm := mem_balasZemelJ_of_mem_slopedInterval hC hρpos hj''.2.1 (ha j) le_rfl
        hC2 hj''.2.2 (hS j hj''.2.1 1 le_rfl hC2 hj''.2.2)
      exact ⟨hm.1, hj''.2.2, hm.2⟩
    obtain ⟨j₁, hj₁⟩ := Finset.card_pos.mp (by omega : 0 < J1.card)
    have hcard_e1 : 0 < (J1.erase j₁).card := by
      rw [Finset.card_erase_of_mem hj₁]; omega
    obtain ⟨j₂, hj₂e⟩ := Finset.card_pos.mp hcard_e1
    have hj₂ := Finset.erase_subset j₁ J1 hj₂e
    have h12 : j₁ ≠ j₂ := (Finset.mem_erase.mp hj₂e).1.symm
    have hcard_e2 : 0 < ((J1.erase j₁).erase j₂).card := by
      rw [Finset.card_erase_of_mem hj₂e, Finset.card_erase_of_mem hj₁]; omega
    obtain ⟨j₃, hj₃e⟩ := Finset.card_pos.mp hcard_e2
    have hj₃ := Finset.erase_subset j₁ J1 (Finset.erase_subset j₂ (J1.erase j₁) hj₃e)
    have h23 : j₂ ≠ j₃ := (Finset.mem_erase.mp hj₃e).1.symm
    have h13 : j₁ ≠ j₃ := (Finset.mem_erase.mp (Finset.erase_subset j₂ (J1.erase j₁) hj₃e)).1.symm
    have hw_pair {i k : ι} (hik : i ≠ k) (hi1 : i ∈ J1) (hkJ : k ∈ balasZemelJ a b C) :
        w ⟨i, (hJ1_sub i hi1).1⟩ + w ⟨k, hkJ⟩ = 0 := by
      have hiJ := (hJ1_sub i hi1).1
      obtain ⟨hsub, hrhs⟩ := pair_mem_subsets_and_rhs_eq_one ha hC hS hiJ hkJ hik
        (hJ1_sub i hi1).2.1 (hhOf k hkJ).1 (hhOf k hkJ).2.1 (hhOf k hkJ).2.2
        (hJ1_sub i hi1).2.2 (htiJ k hkJ)
      have hact := hw ⟨{i, k}, hsub⟩ (by rw [hsum_delta, Finset.card_pair hik, hrhs]; norm_num)
      have hsub' : ({i, k} : Finset ι) ⊆ balasZemelJ a b C :=
        (mem_balasZemelSubsets_iff.mp hsub).1
      have hcoe : (∑ m : balasZemelJ a b C, if (m : ι) ∈ ({i, k} : Finset ι) then w m else 0) =
          ∑ m ∈ balasZemelJ a b C, if m ∈ ({i, k} : Finset ι) then
            (if hm : m ∈ balasZemelJ a b C then w ⟨m, hm⟩ else 0) else 0 := by
        rw [← Finset.sum_coe_sort (balasZemelJ a b C)]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        split_ifs with _ hm <;> first | rfl | exact absurd m.2 hm
      have hsplit : (∑ m : balasZemelJ a b C,
          if (m : ι) ∈ ({i, k} : Finset ι) then w m else 0) =
          w ⟨i, hiJ⟩ + w ⟨k, hkJ⟩ := by
        rw [hcoe, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
          Finset.inter_eq_right.mpr hsub', Finset.sum_pair hik,
          dite_eq_left hiJ, dite_eq_left hkJ]
      rwa [hsplit] at hact
    have hw12 := hw_pair h12 hj₁ (hJ1_sub j₂ hj₂).1
    have hw13 := hw_pair h13 hj₁ (hJ1_sub j₃ hj₃).1
    have hw23 := hw_pair h23 hj₂ (hJ1_sub j₃ hj₃).1
    have hw1 : w ⟨j₁, (hJ1_sub j₁ hj₁).1⟩ = 0 := by linarith
    ext ⟨j, hj⟩
    simp only [Pi.zero_apply]
    by_cases hjj₁ : j = j₁
    · subst hjj₁; exact hw1
    · have hpair := hw_pair (Ne.symm hjj₁) hj₁ hj
      linarith
  exact (balas_zemel_isFacet_iff ha hC).mpr ⟨δ, fun _ ↦ ⟨by norm_num, by norm_num⟩, hδ_ext, hα_eq⟩

end PCLiftingFacet

section FacetExampleFinEight

private lemma minimalCover_fin8 :
    let a : Fin 8 → ℕ := ![16, 14, 13, 9, 9, 10, 11, 23]
    let C : Finset (Fin 8) := {0, 1, 2, 3}
    IsMinimalCover a 44 C ∧ sortedWeights a C 0 = 16 ∧ sortedWeights a C 1 = 14 ∧
      sortedWeights a C 2 = 13 ∧ sortedWeights a C 3 = 9 ∧
      prefixSum a C 1 = 16 ∧ prefixSum a C 2 = 30 ∧ prefixSum a C 3 = 43 ∧
      prefixSum a C 4 = 52 ∧ coverExcess a 44 C = 8 ∧
      guRho a 44 C 1 = 6 ∧ guRho a 44 C 2 = 5 ∧ guRho a 44 C 3 = 1 := by
  intro a C
  have hC : IsMinimalCover a 44 C := isMinimalCover_iff.mpr
    ⟨isCover_iff.mpr (by decide), fun i hi ↦ by fin_cases i <;> revert hi <;> decide⟩
  have hcard : C.card = 4 := by decide
  let c : Fin 4 ≃ C :=
    ⟨fun k ↦ ⟨⟨k.1, by omega⟩, by fin_cases k <;> decide⟩,
     fun i ↦ if i.1.1 = 0 then 0 else if i.1.1 = 1 then 1 else if i.1.1 = 2 then 2 else 3,
     fun k ↦ by fin_cases k <;> rfl,
     fun x ↦ by rcases x with ⟨i, hi⟩; fin_cases i <;> first | rfl | exact absurd hi (by decide)⟩
  have hc_anti : Antitone (fun k ↦ a (c k)) := fun k₁ k₂ hk ↦ by
    fin_cases k₁ <;> fin_cases k₂ <;> revert hk <;> decide
  have hsw (k : Fin 4) : sortedWeights a C k.1 = a (c k) :=
    sortedWeights_eq_of_bij a C ((finCongr hcard).trans c)
      (fun _ _ hm ↦ hc_anti (Fin.mk_le_mk.mpr (Fin.mk_le_mk.mp hm))) ⟨k.1, by omega⟩
  have hsw0 : sortedWeights a C 0 = 16 := hsw 0
  have hsw1 : sortedWeights a C 1 = 14 := hsw 1
  have hsw2 : sortedWeights a C 2 = 13 := hsw 2
  have hsw3 : sortedWeights a C 3 = 9 := hsw 3
  have hps0 := prefixSum_zero a C
  have hps1 : prefixSum a C 1 = 16 := by rw [prefixSum_succ, hps0, zero_add, hsw0]
  have hps2 : prefixSum a C 2 = 30 := by rw [prefixSum_succ, hps1, hsw1]
  have hps3 : prefixSum a C 3 = 43 := by rw [prefixSum_succ, hps2, hsw2]
  have hps4 : prefixSum a C 4 = 52 := by rw [prefixSum_succ, hps3, hsw3]
  have hex : coverExcess a 44 C = 8 := by
    rw [coverExcess_def, hcard, hps4]; norm_num
  have hr1 : guRho a 44 C 1 = 6 := by rw [guRho_def, hsw0, hsw1, hex]; norm_num
  have hr2 : guRho a 44 C 2 = 5 := by rw [guRho_def, hsw0, hsw2, hex]; norm_num
  have hr3 : guRho a 44 C 3 = 1 := by rw [guRho_def, hsw0, hsw3, hex]; norm_num
  exact ⟨hC, hsw0, hsw1, hsw2, hsw3, hps1, hps2, hps3, hps4, hex, hr1, hr2, hr3⟩

/-- **Eight-variable PC facet example**: for `16x₁ + 14x₂ + 13x₃ + 9x₄ + 9x₅ + 10x₆ + 11x₇ +
23x₈ ≤ 44` with minimal cover `C = {0, 1, 2, 3}`, all hypotheses of `pcLiftingFn_isFacet` jointly
hold, the PC cut `x₁ + x₂ + x₃ + x₄ + (1/2)(x₅ + x₆ + x₇) + (3/2)x₈ ≤ 3` is a facet of
`knapsackPolytope a 44`, and it strictly dominates the GNS cut with coefficients
`(1/6, 1/3, 1/2, 4/3)`. -/
theorem example_facet_fin_eight :
    let a : Fin 8 → ℕ := ![16, 14, 13, 9, 9, 10, 11, 23]
    let C : Finset (Fin 8) := {0, 1, 2, 3}
    IsMinimalCover a 44 C ∧ (∀ j, 0 < a j ∧ a j ≤ 44) ∧
      guRho a 44 C 1 ≤ (prefixSum a C 1 : ℝ) - coverExcess a 44 C ∧
      0 < guRho a 44 C 1 ∧
      3 ≤ ({j : Fin 8 | j ∉ C ∧ (a j : ℝ) ∈ slopedInterval a 44 C 1} : Set (Fin 8)).ncard ∧
      (∀ j ∉ C, ∀ h, 1 ≤ h → h < C.card → (a j : ℝ) ∈ slopedInterval a 44 C h →
        guRho a 44 C 1 / 2 < guRho a 44 C h ∧
        (a j : ℝ) ≤ (prefixSum a C h : ℝ) - coverExcess a 44 C + guRho a 44 C h -
          guRho a 44 C 1 / 2) ∧
      (∀ j ∉ C, ∀ h, h < C.card → (a j : ℝ) ∈ flatInterval a 44 C h →
        prefixSum a C h ≤ a j) ∧
      pcLiftingFn a 44 C (a 4 : ℝ) = 1 / 2 ∧
      pcLiftingFn a 44 C (a 5 : ℝ) = 1 / 2 ∧
      pcLiftingFn a 44 C (a 6 : ℝ) = 1 / 2 ∧
      pcLiftingFn a 44 C (a 7 : ℝ) = 3 / 2 ∧
      gnsPaperLiftingFn a 44 C (a 4 : ℝ) = 1 / 6 ∧
      gnsPaperLiftingFn a 44 C (a 5 : ℝ) = 1 / 3 ∧
      gnsPaperLiftingFn a 44 C (a 6 : ℝ) = 1 / 2 ∧
      gnsPaperLiftingFn a 44 C (a 7 : ℝ) = 4 / 3 ∧
      Convex.IsFacet (knapsackPolytope a 44)
        (cutHyperplaneFace a 44
          (liftedCutCoeffs C fun j ↦ pcLiftingFn a 44 C (a j : ℝ))
          ((C.card : ℝ) - 1)) ∧
      CutStrictlyDominates
        (liftedCutCoeffs C fun j ↦ pcLiftingFn a 44 C (a j : ℝ))
        (liftedCutCoeffs C fun j ↦ gnsPaperLiftingFn a 44 C (a j : ℝ))
        ((C.card : ℝ) - 1) ((C.card : ℝ) - 1) := by
  intro a C
  obtain ⟨hC, _, _, _, _, hps1, hps2, hps3, _, hex, hr1, hr2, hr3⟩ := minimalCover_fin8
  have hcard : C.card = 4 := by decide
  have ha : ∀ j, a j ≤ 44 := fun j ↦ by fin_cases j <;> decide
  have ha_pos : ∀ j, 0 < a j ∧ a j ≤ 44 := fun j ↦ by fin_cases j <;> decide
  have hμρ : guRho a 44 C 1 ≤ (prefixSum a C 1 : ℝ) - coverExcess a 44 C := by
    rw [hr1, hps1, hex]; norm_num
  have hρpos : 0 < guRho a 44 C 1 := by rw [hr1]; norm_num
  have hs4 : (a 4 : ℝ) ∈ slopedInterval a 44 C 1 := by
    rw [mem_slopedInterval_iff, hps1, hex, hr1]; norm_num [a]
  have hs5 : (a 5 : ℝ) ∈ slopedInterval a 44 C 1 := by
    rw [mem_slopedInterval_iff, hps1, hex, hr1]; norm_num [a]
  have hs6 : (a 6 : ℝ) ∈ slopedInterval a 44 C 1 := by
    rw [mem_slopedInterval_iff, hps1, hex, hr1]; norm_num [a]
  have hs7 : (a 7 : ℝ) ∈ slopedInterval a 44 C 2 := by
    rw [mem_slopedInterval_iff, hps2, hex, hr2]; norm_num [a]
  have hJ1 : 3 ≤ ({j : Fin 8 | j ∉ C ∧ (a j : ℝ) ∈ slopedInterval a 44 C 1} :
      Set (Fin 8)).ncard := by
    have hsub : (({4, 5, 6} : Finset (Fin 8)) : Set (Fin 8)) ⊆
        {j : Fin 8 | j ∉ C ∧ (a j : ℝ) ∈ slopedInterval a 44 C 1} := by
      intro j hj
      rw [Finset.mem_coe] at hj
      refine ⟨by fin_cases j <;> revert hj <;> decide, ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hj'
      · exact hs4
      · rcases Finset.mem_insert.mp hj' with rfl | hj''
        · exact hs5
        · rw [Finset.mem_singleton.mp hj'']; exact hs6
    calc
      3 = ({4, 5, 6} : Finset (Fin 8)).card := by decide
      _ = (({4, 5, 6} : Finset (Fin 8)) : Set (Fin 8)).ncard := (Set.ncard_coe_finset _).symm
      _ ≤ ({j : Fin 8 | j ∉ C ∧ (a j : ℝ) ∈ slopedInterval a 44 C 1} :
            Set (Fin 8)).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
  have hS : ∀ j ∉ C, ∀ h, 1 ≤ h → h < C.card → (a j : ℝ) ∈ slopedInterval a 44 C h →
      guRho a 44 C 1 / 2 < guRho a 44 C h ∧
      (a j : ℝ) ≤ (prefixSum a C h : ℝ) - coverExcess a 44 C + guRho a 44 C h -
        guRho a 44 C 1 / 2 := by
    intro j hjC h h1 hh hzs
    rw [hcard] at hh
    have hh_cases : h = 1 ∨ h = 2 ∨ h = 3 := by omega
    fin_cases j
    · exact absurd (by decide : (0 : Fin 8) ∈ C) hjC
    · exact absurd (by decide : (1 : Fin 8) ∈ C) hjC
    · exact absurd (by decide : (2 : Fin 8) ∈ C) hjC
    · exact absurd (by decide : (3 : Fin 8) ∈ C) hjC
    · rcases hh_cases with rfl | rfl | rfl
      · rw [hr1, hps1, hex]; norm_num [a]
      · rw [mem_slopedInterval_iff, hps2, hex, hr2] at hzs; norm_num [a] at hzs
      · rw [mem_slopedInterval_iff, hps3, hex, hr3] at hzs; norm_num [a] at hzs
    · rcases hh_cases with rfl | rfl | rfl
      · rw [hr1, hps1, hex]; norm_num [a]
      · rw [mem_slopedInterval_iff, hps2, hex, hr2] at hzs; norm_num [a] at hzs
      · rw [mem_slopedInterval_iff, hps3, hex, hr3] at hzs; norm_num [a] at hzs
    · rcases hh_cases with rfl | rfl | rfl
      · rw [hr1, hps1, hex]; norm_num [a]
      · rw [mem_slopedInterval_iff, hps2, hex, hr2] at hzs; norm_num [a] at hzs
      · rw [mem_slopedInterval_iff, hps3, hex, hr3] at hzs; norm_num [a] at hzs
    · rcases hh_cases with rfl | rfl | rfl
      · rw [mem_slopedInterval_iff, hps1, hex, hr1] at hzs; norm_num [a] at hzs
      · rw [hr1, hr2, hps2, hex]; norm_num [a]
      · rw [mem_slopedInterval_iff, hps3, hex, hr3] at hzs; norm_num [a] at hzs
  have hF : ∀ j ∉ C, ∀ h, h < C.card → (a j : ℝ) ∈ flatInterval a 44 C h →
      prefixSum a C h ≤ a j := by
    intro j hjC h hh hzf
    exfalso
    fin_cases j
    · exact hjC (by decide)
    · exact hjC (by decide)
    · exact hjC (by decide)
    · exact hjC (by decide)
    · exact Set.disjoint_left.mp (flatInterval_disjoint_slopedInterval hC h 1) hzf hs4
    · exact Set.disjoint_left.mp (flatInterval_disjoint_slopedInterval hC h 1) hzf hs5
    · exact Set.disjoint_left.mp (flatInterval_disjoint_slopedInterval hC h 1) hzf hs6
    · exact Set.disjoint_left.mp (flatInterval_disjoint_slopedInterval hC h 2) hzf hs7
  have hpc4 : pcLiftingFn a 44 C (a 4 : ℝ) = 1 / 2 := by
    rw [pcLiftingFn_eq_of_mem_slopedInterval hC le_rfl (by rw [hcard]; omega) hs4]; norm_num
  have hpc5 : pcLiftingFn a 44 C (a 5 : ℝ) = 1 / 2 := by
    rw [pcLiftingFn_eq_of_mem_slopedInterval hC le_rfl (by rw [hcard]; omega) hs5]; norm_num
  have hpc6 : pcLiftingFn a 44 C (a 6 : ℝ) = 1 / 2 := by
    rw [pcLiftingFn_eq_of_mem_slopedInterval hC le_rfl (by rw [hcard]; omega) hs6]; norm_num
  have hpc7 : pcLiftingFn a 44 C (a 7 : ℝ) = 3 / 2 := by
    rw [pcLiftingFn_eq_of_mem_slopedInterval hC (by omega) (by rw [hcard]; omega) hs7]; norm_num
  have hgns4 : gnsPaperLiftingFn a 44 C (a 4 : ℝ) = 1 / 6 := by
    rw [gnsPaperLiftingFn_eq_of_mem_slopedInterval hC le_rfl (by rw [hcard]; omega) hs4,
      hps1, hex, hr1]
    norm_num [a]
  have hgns5 : gnsPaperLiftingFn a 44 C (a 5 : ℝ) = 1 / 3 := by
    rw [gnsPaperLiftingFn_eq_of_mem_slopedInterval hC le_rfl (by rw [hcard]; omega) hs5,
      hps1, hex, hr1]
    norm_num [a]
  have hgns6 : gnsPaperLiftingFn a 44 C (a 6 : ℝ) = 1 / 2 := by
    rw [gnsPaperLiftingFn_eq_of_mem_slopedInterval hC le_rfl (by rw [hcard]; omega) hs6,
      hps1, hex, hr1]
    norm_num [a]
  have hgns7 : gnsPaperLiftingFn a 44 C (a 7 : ℝ) = 4 / 3 := by
    rw [gnsPaperLiftingFn_eq_of_mem_slopedInterval hC (by omega) (by rw [hcard]; omega) hs7,
      hps2, hex, hr1, hr2]
    norm_num [a]
  have hfacet := pcLiftingFn_isFacet ha hC hμρ hρpos hJ1 hS hF
  have hdom : CutStrictlyDominates
      (liftedCutCoeffs C fun j ↦ pcLiftingFn a 44 C (a j : ℝ))
      (liftedCutCoeffs C fun j ↦ gnsPaperLiftingFn a 44 C (a j : ℝ))
      ((C.card : ℝ) - 1) ((C.card : ℝ) - 1) := by
    rw [cutStrictlyDominates_liftedCut_iff hC.nonempty
      (fun _ _ ↦ pcLiftingFn_mem_Icc hC (Nat.cast_nonneg _))
      (fun _ _ ↦ gnsPaperLiftingFn_mem_Icc hC (Nat.cast_nonneg _))]
    refine ⟨fun j hjC ↦ ?_, 4, by decide, by rw [hpc4, hgns4]; norm_num⟩
    fin_cases j
    · exact absurd (by decide : (0 : Fin 8) ∈ C) hjC
    · exact absurd (by decide : (1 : Fin 8) ∈ C) hjC
    · exact absurd (by decide : (2 : Fin 8) ∈ C) hjC
    · exact absurd (by decide : (3 : Fin 8) ∈ C) hjC
    · dsimp; rw [hpc4, hgns4]; norm_num
    · dsimp; rw [hpc5, hgns5]; norm_num
    · dsimp; rw [hpc6, hgns6]
    · dsimp; rw [hpc7, hgns7]; norm_num
  exact ⟨hC, ha_pos, hμρ, hρpos, hJ1, hS, hF, hpc4, hpc5, hpc6, hpc7, hgns4, hgns5, hgns6, hgns7,
    hfacet, hdom⟩

end FacetExampleFinEight

section RemarkHalfIntegralFacet

/-- **Balas--Zemel half-integral facet without PC superadditivity**:
on `Fin 6` with `a = ![6, 6, 4, 4, 4, 4]`, `b = 8`, and minimal cover `C = {0, 1}`, we have
`μ₁ - λ = 2 < 4 = ρ₁`, so `pcLiftingFn` fails superadditivity on `[0, 8]` (at `5 / 2 + 5 / 2 = 5`),
yet `(1 / 2, 1 / 2, 1 / 2, 1 / 2)` is an extreme point of `balasZemelPolyhedron a 8 C` and the
half-integral cut `x₀ + x₁ + (1 / 2)(x₂ + x₃ + x₄ + x₅) ≤ 1` defines a facet of
`knapsackPolytope a 8`. -/
theorem remark_half_integral_facet_without_pc :
    let a : Fin 6 → ℕ := ![6, 6, 4, 4, 4, 4]
    let C : Finset (Fin 6) := {0, 1}
    let δ : balasZemelJ a 8 C → ℝ := fun _ ↦ 1 / 2
    (∀ j, 0 < a j ∧ a j ≤ 8) ∧ IsMinimalCover a 8 C ∧
      (prefixSum a C 1 : ℝ) - coverExcess a 8 C < guRho a 8 C 1 ∧
      ¬ Function.IsSuperadditiveOn (pcLiftingFn a 8 C) (Set.Icc 0 8) ∧
      (∀ j, δ j ∈ Set.Icc (0 : ℝ) 1) ∧
      δ ∈ Set.extremePoints ℝ (balasZemelPolyhedron a 8 C) ∧
      (∀ j ∉ C, pcLiftingFn a 8 C (a j : ℝ) = 1 / 2) ∧
      Convex.IsFacet (knapsackPolytope a 8)
        (cutHyperplaneFace a 8
          (liftedCutCoeffs C fun j ↦ pcLiftingFn a 8 C (a j : ℝ))
          ((C.card : ℝ) - 1)) := by
  intro a C δ
  have ha : ∀ j, a j ≤ 8 := fun j ↦ by fin_cases j <;> decide
  have ha_pos : ∀ j, 0 < a j ∧ a j ≤ 8 := fun j ↦ by fin_cases j <;> decide
  have hC : IsMinimalCover a 8 C := isMinimalCover_iff.mpr
    ⟨isCover_iff.mpr (by decide), fun i hi ↦ by fin_cases i <;> revert hi <;> decide⟩
  have hcard : C.card = 2 := by decide
  let c : Fin 2 ≃ C :=
    ⟨fun k ↦ ⟨⟨k.1, by omega⟩, by fin_cases k <;> decide⟩,
     fun i ↦ if i.1.1 = 0 then 0 else 1,
     fun k ↦ by fin_cases k <;> rfl,
     fun ⟨i, hi⟩ ↦ by fin_cases i <;> revert hi <;> decide⟩
  have hc_anti : Antitone (fun k ↦ a (c k)) := fun k₁ k₂ hk ↦ by
    fin_cases k₁ <;> fin_cases k₂ <;> revert hk <;> decide
  have hsw (k : Fin 2) : sortedWeights a C k.1 = 6 := by
    rw [sortedWeights_eq_of_bij a C ((finCongr hcard).trans c)
      (fun _ _ hm ↦ hc_anti (Fin.mk_le_mk.mpr (Fin.mk_le_mk.mp hm))) ⟨k.1, by omega⟩]
    fin_cases k <;> rfl
  have hsw0 : sortedWeights a C 0 = 6 := hsw 0
  have hsw1 : sortedWeights a C 1 = 6 := hsw 1
  have hps0 := prefixSum_zero a C
  have hps1 : prefixSum a C 1 = 6 := by rw [prefixSum_succ, hps0, zero_add, hsw0]
  have hps2 : prefixSum a C 2 = 12 := by rw [prefixSum_succ, hps1, hsw1]
  have hex : coverExcess a 8 C = 4 := by rw [coverExcess_def, hcard, hps2]; norm_num
  have hr1 : guRho a 8 C 1 = 4 := by rw [guRho_def, hsw0, hsw1, hex]; norm_num
  have hμlt : (prefixSum a C 1 : ℝ) - coverExcess a 8 C < guRho a 8 C 1 := by
    rw [hps1, hex, hr1]; norm_num
  have hs_mid : (5 / 2 : ℝ) ∈ slopedInterval a 8 C 1 := by
    rw [mem_slopedInterval_iff, hps1, hex, hr1]; norm_num
  have hs_5 : (5 : ℝ) ∈ slopedInterval a 8 C 1 := by
    rw [mem_slopedInterval_iff, hps1, hex, hr1]; norm_num
  have hpc_mid : pcLiftingFn a 8 C (5 / 2) = 1 / 2 := by
    rw [pcLiftingFn_eq_of_mem_slopedInterval hC le_rfl (by omega) hs_mid]; norm_num
  have hpc_5 : pcLiftingFn a 8 C 5 = 1 / 2 := by
    rw [pcLiftingFn_eq_of_mem_slopedInterval hC le_rfl (by omega) hs_5]; norm_num
  have hnsup : ¬ Function.IsSuperadditiveOn (pcLiftingFn a 8 C) (Set.Icc 0 8) := by
    intro hsup
    have h := (Function.isSuperadditiveOn_iff (pcLiftingFn a 8 C) (Set.Icc 0 8)).mp hsup
      (by constructor <;> norm_num : (5 / 2 : ℝ) ∈ Set.Icc 0 8)
      (by constructor <;> norm_num : (5 / 2 : ℝ) ∈ Set.Icc 0 8)
      (by constructor <;> norm_num : (5 / 2 : ℝ) + 5 / 2 ∈ Set.Icc 0 8)
    rw [show (5 / 2 : ℝ) + 5 / 2 = 5 by norm_num, hpc_mid, hpc_5] at h
    norm_num at h
  have hs4 : (4 : ℝ) ∈ slopedInterval a 8 C 1 := by
    rw [mem_slopedInterval_iff, hps1, hex, hr1]; norm_num
  have hpc4 : pcLiftingFn a 8 C 4 = 1 / 2 := by
    rw [pcLiftingFn_eq_of_mem_slopedInterval hC le_rfl (by omega) hs4]; norm_num
  have hpc_out : ∀ j ∉ C, pcLiftingFn a 8 C (a j : ℝ) = 1 / 2 := fun j hjC ↦ by
    fin_cases j
    · exact absurd (by decide : (0 : Fin 6) ∈ C) hjC
    · exact absurd (by decide : (1 : Fin 6) ∈ C) hjC
    all_goals exact hpc4
  have hti4 : tierIndex a C 4 = 0 :=
    (tierIndex_eq_iff hC.isCover (by decide) (by rw [hcard]; omega)).mpr (by rw [hps0, hps1]; omega)
  have hj_mem : ∀ j : Fin 6, j ∈ balasZemelJ a 8 C ↔ j ∉ C := fun j ↦ by
    rw [mem_balasZemelJ_iff]
    refine ⟨And.left, fun hjC ↦ ⟨hjC, ?_⟩⟩
    have haj : a j = 4 := by
      fin_cases j <;> first | exact absurd (by decide : _ ∈ C) hjC | rfl
    rw [haj, hti4, Nat.zero_add, hps1, hex]; norm_num
  have hQ_props : ∀ Q : balasZemelSubsets a 8 C,
      ((Q : Finset (Fin 6)).card = 1 ∨ (Q : Finset (Fin 6)).card = 2) ∧
      balasZemelRhs a 8 C Q = 1 := by
    intro Q
    have hQsub := (mem_balasZemelSubsets_iff.mp Q.2).1
    have hQne := (mem_balasZemelSubsets_iff.mp Q.2).2.1
    have hQle := (mem_balasZemelSubsets_iff.mp Q.2).2.2
    have hQa : ∀ k ∈ (Q : Finset (Fin 6)), a k = 4 := fun k hk ↦ by
      have hkC := (hj_mem k).mp (hQsub hk)
      fin_cases k <;> first | exact absurd (by decide : _ ∈ C) hkC | rfl
    have hsum_nat : ∑ k ∈ (Q : Finset (Fin 6)), a k = 4 * (Q : Finset (Fin 6)).card := by
      rw [Finset.sum_congr rfl hQa, Finset.sum_const, smul_eq_mul, mul_comm]
    have hcard_cases : (Q : Finset (Fin 6)).card = 1 ∨ (Q : Finset (Fin 6)).card = 2 := by
      have hpos := hQne.card_pos; omega
    have hsum_real : ∑ k ∈ (Q : Finset (Fin 6)), (a k : ℝ) =
        4 * ((Q : Finset (Fin 6)).card : ℝ) := by
      have h := congrArg (Nat.cast (R := ℝ)) hsum_nat
      simpa [Nat.cast_sum, Nat.cast_mul] using h
    have hlift : liftingFn a 8 C (∑ k ∈ (Q : Finset (Fin 6)), (a k : ℝ)) = 1 := by
      have h1 := balas_liftingFn_eq_of_mem_Ioc (a := a) (b := 8) (C := C) (h := 1)
        (z := ∑ k ∈ (Q : Finset (Fin 6)), (a k : ℝ))
        (by rw [hcard]; omega)
        (by
          rw [hps1, hex, hsum_real]
          rcases hcard_cases with hc | hc <;> rw [hc] <;> norm_num)
        (by
          rw [hps2, hex, hsum_real]
          rcases hcard_cases with hc | hc <;> rw [hc] <;> norm_num)
      simpa using h1
    have hti_sum : ∑ k ∈ (Q : Finset (Fin 6)), (tierIndex a C (a k) : ℝ) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by rw [hQa k hk, hti4, Nat.cast_zero]
    rw [balasZemelRhs_apply, hlift, hti_sum, sub_zero]
    exact ⟨hcard_cases, rfl⟩
  have hsum_delta (Q : balasZemelSubsets a 8 C) :
      (∑ j : balasZemelJ a 8 C, if (j : Fin 6) ∈ (Q : Finset (Fin 6)) then δ j else 0) =
        ((Q : Finset (Fin 6)).card : ℝ) / 2 := by
    have hQsub := (mem_balasZemelSubsets_iff.mp Q.2).1
    have h1 : (∑ j : balasZemelJ a 8 C, if (j : Fin 6) ∈ (Q : Finset (Fin 6)) then δ j else 0) =
        ∑ j ∈ balasZemelJ a 8 C, if j ∈ (Q : Finset (Fin 6)) then (1 / 2 : ℝ) else 0 := by
      rw [← Finset.sum_coe_sort (balasZemelJ a 8 C)]
    rw [h1, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr hQsub, Finset.sum_const, nsmul_eq_mul]
    ring
  have hδ_poly : δ ∈ balasZemelPolyhedron a 8 C := by
    rw [mem_balasZemelPolyhedron_iff]
    intro Q
    rw [hsum_delta Q, (hQ_props Q).2]
    rcases (hQ_props Q).1 with hc | hc <;> rw [hc] <;> norm_num
  have hδ_ext : δ ∈ Set.extremePoints ℝ (balasZemelPolyhedron a 8 C) := by
    refine mem_extremePoints_balasZemelPolyhedron_iff.mpr ⟨hδ_poly, fun w hw ↦ ?_⟩
    have hj2 : (2 : Fin 6) ∈ balasZemelJ a 8 C := (hj_mem 2).mpr (by decide)
    have hj3 : (3 : Fin 6) ∈ balasZemelJ a 8 C := (hj_mem 3).mpr (by decide)
    have hj4 : (4 : Fin 6) ∈ balasZemelJ a 8 C := (hj_mem 4).mpr (by decide)
    have hpair {i k : Fin 6} (hik : i ≠ k) (hiJ : i ∈ balasZemelJ a 8 C)
        (hkJ : k ∈ balasZemelJ a 8 C) : w ⟨i, hiJ⟩ + w ⟨k, hkJ⟩ = 0 := by
      have hiC := (hj_mem i).mp hiJ
      have hkC := (hj_mem k).mp hkJ
      have hai : a i = 4 := by fin_cases i <;> first | exact absurd (by decide : _ ∈ C) hiC | rfl
      have hak : a k = 4 := by fin_cases k <;> first | exact absurd (by decide : _ ∈ C) hkC | rfl
      have hsub : ({i, k} : Finset (Fin 6)) ∈ balasZemelSubsets a 8 C := by
        refine mem_balasZemelSubsets_iff.mpr ⟨fun m hm ↦ ?_, Finset.insert_nonempty i {k}, ?_⟩
        · rcases Finset.mem_insert.mp hm with rfl | hm'
          exacts [hiJ, (Finset.mem_singleton.mp hm') ▸ hkJ]
        · rw [Finset.sum_pair hik, hai, hak]
      have hact := hw ⟨{i, k}, hsub⟩ (by
        rw [hsum_delta, (hQ_props ⟨{i, k}, hsub⟩).2, Finset.card_pair hik]; norm_num)
      have hsub' : ({i, k} : Finset (Fin 6)) ⊆ balasZemelJ a 8 C :=
        (mem_balasZemelSubsets_iff.mp hsub).1
      have hcoe : (∑ m : balasZemelJ a 8 C,
          if (m : Fin 6) ∈ ({i, k} : Finset (Fin 6)) then w m else 0) =
          ∑ m ∈ balasZemelJ a 8 C, if m ∈ ({i, k} : Finset (Fin 6)) then
            (if hm : m ∈ balasZemelJ a 8 C then w ⟨m, hm⟩ else 0) else 0 := by
        rw [← Finset.sum_coe_sort (balasZemelJ a 8 C)]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        split_ifs with _ hm <;> first | rfl | exact absurd m.2 hm
      have hsplit : (∑ m : balasZemelJ a 8 C,
          if (m : Fin 6) ∈ ({i, k} : Finset (Fin 6)) then w m else 0) =
          w ⟨i, hiJ⟩ + w ⟨k, hkJ⟩ := by
        rw [hcoe, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
          Finset.inter_eq_right.mpr hsub', Finset.sum_pair hik,
          dite_eq_left hiJ, dite_eq_left hkJ]
      rwa [hsplit] at hact
    have hw23 := hpair (by decide) hj2 hj3
    have hw24 := hpair (by decide) hj2 hj4
    have hw34 := hpair (by decide) hj3 hj4
    have hw2 : w ⟨2, hj2⟩ = 0 := by linarith
    ext ⟨j, hj⟩
    simp only [Pi.zero_apply]
    by_cases hj_eq : j = 2
    · subst hj_eq; exact hw2
    · have hp := hpair (Ne.symm hj_eq) hj2 hj
      linarith
  have hα_eq : ∀ j ∉ C, pcLiftingFn a 8 C (a j : ℝ) = balasZemelOuterCoeffs a 8 C δ j := by
    intro j hjC
    have hjJ := (hj_mem j).mpr hjC
    have haj : a j = 4 := by
      fin_cases j <;> first | exact absurd (by decide : _ ∈ C) hjC | rfl
    rw [hpc_out j hjC, balasZemelOuterCoeffs_of_mem hjJ, haj, hti4, Nat.cast_zero, zero_add]
  exact ⟨ha_pos, hC, hμlt, hnsup, fun _ ↦ ⟨by norm_num, by norm_num⟩, hδ_ext, hpc_out,
    (balas_zemel_isFacet_iff ha hC).mpr ⟨δ, fun _ ↦ ⟨by norm_num, by norm_num⟩, hδ_ext, hα_eq⟩⟩

end RemarkHalfIntegralFacet

section GNSFacetAndDomination

/-- **General GNS facet and weak domination**: if every non-cover weight lying in a sloped
interval `S_h` (`1 ≤ h < |C|`) equals its right endpoint `μ_h - λ + ρ_h`, then GNS lifting agrees
with the exact lifting function `liftingFn` on all `j ∉ C`, induces a facet of
`knapsackPolytope a b`, and dominates PC lifting on `[0, 1]^ι`. -/
theorem gns_isFacet_and_dominates_pc {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a : ι → ℕ} {b : ℕ} {C : Finset ι}
    (ha : ∀ j, a j ≤ b) (hC : IsMinimalCover a b C)
    (hright : ∀ j ∉ C, ∀ h ∈ Finset.Ico 1 C.card,
      (a j : ℝ) ∈ slopedInterval a b C h →
        (a j : ℝ) = (prefixSum a C h : ℝ) - coverExcess a b C + guRho a b C h) :
    (∀ j ∉ C, gnsPaperLiftingFn a b C (a j : ℝ) = liftingFn a b C (a j : ℝ)) ∧
      Convex.IsFacet (knapsackPolytope a b)
        (cutHyperplaneFace a b
          (liftedCutCoeffs C fun j ↦ gnsPaperLiftingFn a b C (a j : ℝ))
          ((C.card : ℝ) - 1)) ∧
      CutDominates
        (liftedCutCoeffs C fun j ↦ gnsPaperLiftingFn a b C (a j : ℝ))
        (liftedCutCoeffs C fun j ↦ pcLiftingFn a b C (a j : ℝ))
        ((C.card : ℝ) - 1) ((C.card : ℝ) - 1) := by
  have heq : ∀ j ∉ C, gnsPaperLiftingFn a b C (a j : ℝ) = liftingFn a b C (a j : ℝ) := by
    intro j hjC
    rcases Nat.eq_zero_or_pos (a j) with haj0 | haj_pos
    · rw [haj0, Nat.cast_zero, gnsPaperLiftingFn_zero]
      have h1 : (0 : ℝ) ≤ (prefixSum a C 1 : ℝ) - coverExcess a b C := by
        rw [prefixSum_succ, prefixSum_zero, zero_add]
        exact sub_nonneg.mpr (coverExcess_le_sortedWeights hC hC.nonempty.card_pos)
      exact (balas_liftingFn_eq_zero hC.isCover le_rfl h1).symm
    · have haIoc : (a j : ℝ) ∈ Set.Ioc 0 (b : ℝ) :=
        ⟨Nat.cast_pos.mpr haj_pos, Nat.cast_le.mpr (ha j)⟩
      rcases exists_mem_flatInterval_or_slopedInterval_of_mem_Ioc hC haIoc with
        ⟨h, hh, hzf⟩ | ⟨h, h1, hh, hzs⟩
      · have hb := flatInterval_subset_Ioc_balas a b C h hzf
        rw [gnsPaperLiftingFn_eq_of_mem_flatInterval hC hh hzf,
          balas_liftingFn_eq_of_mem_Ioc hh hb.1 hb.2]
      · have hb := slopedInterval_subset_Ioc_balas hC h hzs
        have hr := hright j hjC h (Finset.mem_Ico.mpr ⟨h1, hh⟩) hzs
        rw [balas_liftingFn_eq_of_mem_Ioc hh hb.1 hb.2,
          gnsPaperLiftingFn_eq_of_mem_slopedInterval hC h1 hh hzs, hr, sub_self, zero_div,
          sub_zero]
  have hvalid : ∀ x ∈ knapsackPoints a b,
      ∑ j ∈ C, x j +
        ∑ j ∈ Finset.univ \ C, gnsPaperLiftingFn a b C (a j : ℝ) * x j ≤
        (C.card : ℝ) - 1 := by
    intro x hx
    simp only [gnsPaperLiftingFn_def]
    exact gns_lifting_valid hC (knapsackPoints_subset_knapsackPolytope a b hx)
  have hfacet := isFacet_cutHyperplaneFace_of_eq_liftingFn ha hC heq hvalid
  have hdom : CutDominates
      (liftedCutCoeffs C fun j ↦ gnsPaperLiftingFn a b C (a j : ℝ))
      (liftedCutCoeffs C fun j ↦ pcLiftingFn a b C (a j : ℝ))
      ((C.card : ℝ) - 1) ((C.card : ℝ) - 1) := by
    rw [cutDominates_liftedCut_iff hC.nonempty
      (fun _ _ ↦ gnsPaperLiftingFn_mem_Icc hC (Nat.cast_nonneg _))]
    intro j hjC
    rw [heq j hjC]
    exact pcLiftingFn_le_liftingFn hC (Nat.cast_nonneg _)
  exact ⟨heq, hfacet, hdom⟩

/-- **Strict GNS domination when a sloped interval is occupied**: adding the existence of at least
one `j ∉ C` whose weight `a j` lies in some `S_h` (`1 ≤ h < |C|`) upgrades weak domination in
`gns_isFacet_and_dominates_pc` to strict domination over PC lifting. -/
theorem gns_strictlyDominates_pc_and_isFacet {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a : ι → ℕ} {b : ℕ} {C : Finset ι}
    (ha : ∀ j, a j ≤ b) (hC : IsMinimalCover a b C)
    (hright : ∀ j ∉ C, ∀ h ∈ Finset.Ico 1 C.card,
      (a j : ℝ) ∈ slopedInterval a b C h →
        (a j : ℝ) = (prefixSum a C h : ℝ) - coverExcess a b C + guRho a b C h)
    (hne : ({j : ι |
      j ∉ C ∧ ∃ h ∈ Finset.Ico 1 C.card,
        (a j : ℝ) ∈ slopedInterval a b C h} : Set ι).Nonempty) :
    Convex.IsFacet (knapsackPolytope a b)
      (cutHyperplaneFace a b
        (liftedCutCoeffs C fun j ↦ gnsPaperLiftingFn a b C (a j : ℝ))
        ((C.card : ℝ) - 1)) ∧
    CutStrictlyDominates
      (liftedCutCoeffs C fun j ↦ gnsPaperLiftingFn a b C (a j : ℝ))
      (liftedCutCoeffs C fun j ↦ pcLiftingFn a b C (a j : ℝ))
      ((C.card : ℝ) - 1) ((C.card : ℝ) - 1) := by
  obtain ⟨heq, hfacet, _⟩ := gns_isFacet_and_dominates_pc ha hC hright
  have hle : ∀ j ∉ C, pcLiftingFn a b C (a j : ℝ) ≤ gnsPaperLiftingFn a b C (a j : ℝ) := by
    intro j hjC
    rw [heq j hjC]
    exact pcLiftingFn_le_liftingFn hC (Nat.cast_nonneg _)
  obtain ⟨j₀, hj₀C, h, hh, hzs⟩ := hne
  have h1 := (Finset.mem_Ico.mp hh).1
  have hltC := (Finset.mem_Ico.mp hh).2
  have hpc : pcLiftingFn a b C (a j₀ : ℝ) = (h : ℝ) - 1 / 2 :=
    pcLiftingFn_eq_of_mem_slopedInterval hC h1 hltC hzs
  have hgns : gnsPaperLiftingFn a b C (a j₀ : ℝ) = (h : ℝ) := by
    rw [gnsPaperLiftingFn_eq_of_mem_slopedInterval hC h1 hltC hzs, hright j₀ hj₀C h hh hzs,
      sub_self, zero_div, sub_zero]
  have hsdom : CutStrictlyDominates
      (liftedCutCoeffs C fun j ↦ gnsPaperLiftingFn a b C (a j : ℝ))
      (liftedCutCoeffs C fun j ↦ pcLiftingFn a b C (a j : ℝ))
      ((C.card : ℝ) - 1) ((C.card : ℝ) - 1) := by
    rw [cutStrictlyDominates_liftedCut_iff hC.nonempty
      (fun _ _ ↦ gnsPaperLiftingFn_mem_Icc hC (Nat.cast_nonneg _))
      (fun _ _ ↦ pcLiftingFn_mem_Icc hC (Nat.cast_nonneg _))]
    exact ⟨hle, j₀, hj₀C, by rw [hpc, hgns]; linarith⟩
  exact ⟨hfacet, hsdom⟩

/-- **GNS facet counterexample without nonempty sloped locus**: on `Fin 5` with
`a = ![16, 14, 13, 9, 17]`, `b = 44`, and minimal cover `C = {0, 1, 2, 3}`, we have `a 4 = 17`
in the flat interval `F₁ = (14, 22]`, so the sloped-interval premise holds vacuously and the GNS
cut defines a facet, yet GNS and PC produce identical cuts (`¬ CutStrictlyDominates`). -/
theorem gns_facet_empty_sloped_counterexample :
    let a : Fin 5 → ℕ := ![16, 14, 13, 9, 17]
    let C : Finset (Fin 5) := {0, 1, 2, 3}
    (∀ j, 0 < a j ∧ a j ≤ 44) ∧ IsMinimalCover a 44 C ∧
      guRho a 44 C 1 ≤ (prefixSum a C 1 : ℝ) - coverExcess a 44 C ∧
      (∀ j ∉ C, ∀ h ∈ Finset.Ico 1 C.card, (a j : ℝ) ∈ slopedInterval a 44 C h →
        (a j : ℝ) = (prefixSum a C h : ℝ) - coverExcess a 44 C + guRho a 44 C h) ∧
      (∀ j ∉ C, gnsPaperLiftingFn a 44 C (a j : ℝ) = pcLiftingFn a 44 C (a j : ℝ)) ∧
      Convex.IsFacet (knapsackPolytope a 44)
        (cutHyperplaneFace a 44
          (liftedCutCoeffs C fun j ↦ gnsPaperLiftingFn a 44 C (a j : ℝ))
          ((C.card : ℝ) - 1)) ∧
      ¬ CutStrictlyDominates
        (liftedCutCoeffs C fun j ↦ gnsPaperLiftingFn a 44 C (a j : ℝ))
        (liftedCutCoeffs C fun j ↦ pcLiftingFn a 44 C (a j : ℝ))
        ((C.card : ℝ) - 1) ((C.card : ℝ) - 1) := by
  intro a C
  have hC : IsMinimalCover a 44 C := isMinimalCover_iff.mpr
    ⟨isCover_iff.mpr (by decide), fun i hi ↦ by fin_cases i <;> revert hi <;> decide⟩
  have ha : ∀ j, a j ≤ 44 := fun j ↦ by fin_cases j <;> decide
  have ha_pos : ∀ j, 0 < a j ∧ a j ≤ 44 := fun j ↦ by fin_cases j <;> decide
  have hcard : C.card = 4 := by decide
  let c : Fin 4 ≃ C :=
    ⟨fun k ↦ ⟨⟨k.1, by omega⟩, by fin_cases k <;> decide⟩,
     fun i ↦ if i.1.1 = 0 then 0 else if i.1.1 = 1 then 1 else if i.1.1 = 2 then 2 else 3,
     fun k ↦ by fin_cases k <;> rfl,
     fun x ↦ by rcases x with ⟨i, hi⟩; fin_cases i <;> first | rfl | exact absurd hi (by decide)⟩
  have hc_anti : Antitone (fun k ↦ a (c k)) := fun k₁ k₂ hk ↦ by
    fin_cases k₁ <;> fin_cases k₂ <;> revert hk <;> decide
  have hsw (k : Fin 4) : sortedWeights a C k.1 = a (c k) :=
    sortedWeights_eq_of_bij a C ((finCongr hcard).trans c)
      (fun _ _ hm ↦ hc_anti (Fin.mk_le_mk.mpr (Fin.mk_le_mk.mp hm))) ⟨k.1, by omega⟩
  have hsw0 : sortedWeights a C 0 = 16 := hsw 0
  have hsw1 : sortedWeights a C 1 = 14 := hsw 1
  have hsw2 : sortedWeights a C 2 = 13 := hsw 2
  have hsw3 : sortedWeights a C 3 = 9 := hsw 3
  have hps0 := prefixSum_zero a C
  have hps1 : prefixSum a C 1 = 16 := by rw [prefixSum_succ, hps0, zero_add, hsw0]
  have hps2 : prefixSum a C 2 = 30 := by rw [prefixSum_succ, hps1, hsw1]
  have hps3 : prefixSum a C 3 = 43 := by rw [prefixSum_succ, hps2, hsw2]
  have hps4 : prefixSum a C 4 = 52 := by rw [prefixSum_succ, hps3, hsw3]
  have hex : coverExcess a 44 C = 8 := by
    rw [coverExcess_def, hcard, hps4]; norm_num
  have hr1 : guRho a 44 C 1 = 6 := by rw [guRho_def, hsw0, hsw1, hex]; norm_num
  have hμρ : guRho a 44 C 1 ≤ (prefixSum a C 1 : ℝ) - coverExcess a 44 C := by
    rw [hr1, hps1, hex]; norm_num
  have hf4 : (a 4 : ℝ) ∈ flatInterval a 44 C 1 := by
    rw [mem_flatInterval_iff, hps1, hps2, hex, hr1]; norm_num [a]
  have hright : ∀ j ∉ C, ∀ h ∈ Finset.Ico 1 C.card, (a j : ℝ) ∈ slopedInterval a 44 C h →
      (a j : ℝ) = (prefixSum a C h : ℝ) - coverExcess a 44 C + guRho a 44 C h := by
    intro j hjC h _ hzs
    exfalso
    fin_cases j
    · exact hjC (by decide)
    · exact hjC (by decide)
    · exact hjC (by decide)
    · exact hjC (by decide)
    · exact Set.disjoint_left.mp (flatInterval_disjoint_slopedInterval hC 1 h) hf4 hzs
  have hsame : ∀ j ∉ C, gnsPaperLiftingFn a 44 C (a j : ℝ) = pcLiftingFn a 44 C (a j : ℝ) := by
    intro j hjC
    fin_cases j
    · exact absurd (by decide : (0 : Fin 5) ∈ C) hjC
    · exact absurd (by decide : (1 : Fin 5) ∈ C) hjC
    · exact absurd (by decide : (2 : Fin 5) ∈ C) hjC
    · exact absurd (by decide : (3 : Fin 5) ∈ C) hjC
    · dsimp
      rw [gnsPaperLiftingFn_eq_of_mem_flatInterval hC (by rw [hcard]; omega) hf4,
        pcLiftingFn_eq_of_mem_flatInterval hC (by rw [hcard]; omega) hf4]
  have hfacet := (gns_isFacet_and_dominates_pc ha hC hright).2.1
  have hnot_sdom : ¬ CutStrictlyDominates
      (liftedCutCoeffs C fun j ↦ gnsPaperLiftingFn a 44 C (a j : ℝ))
      (liftedCutCoeffs C fun j ↦ pcLiftingFn a 44 C (a j : ℝ))
      ((C.card : ℝ) - 1) ((C.card : ℝ) - 1) := by
    have hcoeff : (liftedCutCoeffs C fun j ↦ gnsPaperLiftingFn a 44 C (a j : ℝ)) =
        liftedCutCoeffs C fun j ↦ pcLiftingFn a 44 C (a j : ℝ) := by
      ext j
      by_cases hj : j ∈ C
      · simp [hj]
      · simp [hj, hsame j hj]
    rw [cutStrictlyDominates_iff, hcoeff]
    exact ssubset_irrefl _
  exact ⟨ha_pos, hC, hμρ, hright, hsame, hfacet, hnot_sdom⟩

end GNSFacetAndDomination

end Papers.arxiv_2401_13773
