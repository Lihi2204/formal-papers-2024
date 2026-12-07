module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Fanchen Bu, Hyeonsoo Jo, Soo Yong Lee, Sungsoo Ahn, and Kijung Shin, "Tackling Prevalent
Conditions in Unsupervised Combinatorial Optimization: Cardinality, Minimum, Covering, and More",
arXiv:2405.08424 (v2), https://arxiv.org/abs/2405.08424. Original paper copyright (c) 2024 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2405_08424.Conditions
public import Papers.arxiv_2405_08424.Pipeline
import Mathlib.Analysis.Calculus.FDeriv.Pi

/-!
# Applications to Facility Location and Maximum Coverage (Sections 5.1–5.2)

Formalization of Sections 5.1 and 5.2 of
`arXiv:2405.08424v2`, instantiating the UL4CO objective-construction and incremental greedy
derandomization framework on two classical binary combinatorial optimization problems:

1. **Facility location**: `facilityLocationObj`,
   `facilityLocationFeasible`, `facilityLocationProbObj`, ordering existence
   `exists_monotone_ordering`, expectation identity `facilityLocationProbObj_eq_penalizedProbObj`,
   differentiability `differentiable_facilityLocationProbObj`, entry-wise concavity
   `isEntrywiseConcave_facilityLocationProbObj`, minimizer preservation
   `facilityLocationProbObj_min_eq_feasible_min`, greedy derandomization reachability
   `exists_greedyDer_facilityLocation`, incremental differences `facilityLocationIncreZero_eq`
   (and `facilityLocationIncreZero_eq_noDiv`) and `facilityLocationIncreOne_eq`, and a
   non-degenerate 3-node witness `facilityLocation_nondegenerate_witness`.
2. **Maximum coverage**: bipartite incidence graph
   `maxCoverGraph`, `coveredItems`, `maxCoverUncoveredObj`, equivalence between maximizing covered
   weight and minimizing uncovered weight `maxCover_argmax_iff_uncovered_argmin`,
   `maxCoverProbObj`, expectation identity `maxCoverProbObj_eq_penalizedProbObj`, differentiability
   `differentiable_maxCoverProbObj`, entry-wise concavity `isEntrywiseConcave_maxCoverProbObj`,
   minimizer preservation `maxCoverProbObj_min_eq_feasible_min`, greedy derandomization
   `exists_greedyDer_maxCover`, incremental differences `maxCoverIncreZero_eq` and
   `maxCoverIncreOne_eq`, and a non-degenerate 3-set witness `maxCover_nondegenerate_witness`.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2405_08424`:

- `facilityLocationObj`, `facilityLocationFeasible`,
  `facilityLocationProbObj`,
  `facilityLocationProbObj_eq_penalizedProbObj`,
  `differentiable_facilityLocationProbObj`,
  `isEntrywiseConcave_facilityLocationProbObj`,
  `facilityLocationProbObj_min_eq_feasible_min`,
  `exists_greedyDer_facilityLocation`,
  `facilityLocationIncreZero_eq`,
  `facilityLocationIncreOne_eq`.
- `maxCoverGraph`, `coveredItems`,
  `maxCoverUncoveredObj`, `maxCoverProbObj`,
  `maxCoverProbObj_eq_penalizedProbObj`,
  `differentiable_maxCoverProbObj`,
  `isEntrywiseConcave_maxCoverProbObj`,
  `maxCoverProbObj_min_eq_feasible_min`,
  `exists_greedyDer_maxCover`, `maxCoverIncreZero_eq`,
  `maxCoverIncreOne_eq`.

## Source correspondence

Compiled LaTeX source `arXiv:2405.08424v2`:

- `050probl.tex`: facility location objective,
  probabilistic objective, and incremental differences.
- `050probl.tex`: maximum coverage bipartite graph,
  probabilistic objective, and incremental differences.

## Formalization Notes

None in `050probl.tex` §§5.1–5.2 (the incremental difference formulas inherit the repaired rules
for minimum with respect to a subset and neighborhood covering established in `Conditions.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2405_08424

private lemma differentiable_finset_sum_prob {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (s : Finset ι) (f : ι → E → ℝ) (hf : ∀ i ∈ s, Differentiable ℝ (f i)) :
    Differentiable ℝ (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simp [differentiable_const]
  | insert a s ha ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma differentiable_finset_prod_prob {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (s : Finset ι) (f : ι → E → ℝ) (hf : ∀ i ∈ s, Differentiable ℝ (f i)) :
    Differentiable ℝ (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simp [differentiable_const]
  | insert a s ha ih =>
    have hprod : (fun x ↦ ∏ i ∈ insert a s, f i x) = fun x ↦ f a x * ∏ i ∈ s, f i x := by
      ext x; exact Finset.prod_insert ha
    rw [hprod]
    exact (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma bernoulliExp_finset_sum {V ι : Type*} [Fintype V] [DecidableEq V]
    (s : Finset ι) (g : ι → (V → Bool) → ℝ) (p : V → ℝ) :
    bernoulliExp (fun X ↦ ∑ i ∈ s, g i X) p = ∑ i ∈ s, bernoulliExp (g i) p := by
  classical
  induction s using Finset.induction with
  | empty => simp [bernoulliExp_def]
  | insert a s ha ih =>
    have hfn : (fun X ↦ ∑ i ∈ insert a s, g i X) = g a + fun X ↦ ∑ i ∈ s, g i X := by
      ext X; simp [Finset.sum_insert ha]
    rw [hfn, bernoulliExp_add, ih, Finset.sum_insert ha]

/-! ### Section 5.1: Facility Location -/

section FacilityLocation

/-- Discrete facility location objective $\sum_{v \in V} \min_{v_X \in V_X} W(v, v_X)$
measuring the total distance from all nodes to the chosen facility subset `chosenSet X`. -/
noncomputable def facilityLocationObj {V : Type*} [Fintype V]
    (W : V → V → ℝ) (X : V → Bool) : ℝ :=
  ∑ v : V, minWrtSubsetObj W v X

/-- Definitional unfolding of `Papers.arxiv_2405_08424.facilityLocationObj`. -/
lemma facilityLocationObj_def {V : Type*} [Fintype V]
    (W : V → V → ℝ) (X : V → Bool) :
    facilityLocationObj W X = ∑ v : V, minWrtSubsetObj W v X := rfl

/-- Nonnegativity of `facilityLocationObj W X` when `W v v = 0` and `0 < W u v` for `u ≠ v`. -/
lemma facilityLocationObj_nonneg {V : Type*} [Fintype V] {W : V → V → ℝ}
    (hW_diag : ∀ v, W v v = 0) (hW_off : ∀ u v, u ≠ v → 0 < W u v) (X : V → Bool) :
    0 ≤ facilityLocationObj W X := by
  classical
  rw [facilityLocationObj_def]
  refine Finset.sum_nonneg fun v _ ↦ ?_
  rw [minWrtSubsetObj_def]
  split_ifs with hne
  · obtain ⟨u, _, hu⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hne.image (W v)))
    rw [← hu]
    rcases eq_or_ne v u with rfl | hvu
    · exact le_of_eq (hW_diag v).symm
    · exact le_of_lt (hW_off v u hvu)
  · exact le_rfl

/-- Feasible set $\mathcal{C}_{\mathrm{FL}} = \{X : V \to \mathrm{Bool} \mid |V_X| = k\}$
of cardinality-`k` facility subsets. -/
def facilityLocationFeasible (V : Type*) [Fintype V] (k : ℕ) : Set (V → Bool) :=
  {X | (chosenSet X).card = k}

/-- Definitional unfolding of `Papers.arxiv_2405_08424.facilityLocationFeasible`. -/
lemma facilityLocationFeasible_def (V : Type*) [Fintype V] (k : ℕ) :
    facilityLocationFeasible V k = {X | (chosenSet X).card = k} := rfl

/-- Membership in `facilityLocationFeasible V k` holds iff `(chosenSet X).card = k`. -/
@[simp, grind =]
lemma mem_facilityLocationFeasible_iff {V : Type*} [Fintype V] {k : ℕ} {X : V → Bool} :
    X ∈ facilityLocationFeasible V k ↔ (chosenSet X).card = k :=
  Iff.rfl

/-- Decidable membership instance for `Papers.arxiv_2405_08424.facilityLocationFeasible`. -/
instance instDecidablePredMemFacilityLocationFeasible (V : Type*) [Fintype V] (k : ℕ) :
    DecidablePred (· ∈ facilityLocationFeasible V k) :=
  fun X ↦ inferInstanceAs (Decidable ((chosenSet X).card = k))

/-- Whenever `k ≤ Fintype.card V`, there exists a feasible facility configuration of size `k`. -/
lemma facilityLocationFeasible_nonempty {V : Type*} [Fintype V] {k : ℕ}
    (hk : k ≤ Fintype.card V) :
    (facilityLocationFeasible V k).Nonempty := by
  classical
  obtain ⟨S, -, hScard⟩ :=
    Finset.exists_subset_card_eq (by simpa using hk : k ≤ (Finset.univ : Finset V).card)
  let X : V → Bool := fun v ↦ decide (v ∈ S)
  have hchosen : chosenSet X = S := by ext v; simp [X]
  exact ⟨X, by simp [hchosen, hScard]⟩

/-- Every feasible configuration for `1 ≤ k` selects a nonempty facility set. -/
lemma chosenSet_nonempty_of_mem_facilityLocationFeasible {V : Type*} [Fintype V]
    {k : ℕ} (hk : 1 ≤ k) {X : V → Bool} (hX : X ∈ facilityLocationFeasible V k) :
    (chosenSet X).Nonempty :=
  Finset.card_pos.mp (by rw [mem_facilityLocationFeasible_iff.mp hX]; omega)

/-- Every real-valued function on a finite type `V` admits an enumeration sorting its values
in non-decreasing order. -/
lemma exists_monotone_ordering {V : Type*} [Fintype V] (f : V → ℝ) :
    ∃ ord : Fin (Fintype.card V) ≃ V, Monotone (fun j ↦ f (ord j)) := by
  classical
  obtain ⟨e⟩ := Fintype.truncEquivFin V
  let r : V → V → Prop := fun u w ↦ f u < f w ∨ (f u = f w ∧ e u ≤ e w)
  have hr_trans : IsTrans V r := ⟨fun a b c hab hbc ↦ by
    rcases hab with hab | ⟨hab1, hab2⟩ <;> rcases hbc with hbc | ⟨hbc1, hbc2⟩
    · exact Or.inl (lt_trans hab hbc)
    · exact Or.inl (hbc1 ▸ hab)
    · exact Or.inl (hab1 ▸ hbc)
    · exact Or.inr ⟨hab1.trans hbc1, le_trans hab2 hbc2⟩⟩
  have hr_anti : Std.Antisymm r := ⟨fun a b hab hba ↦ by
    rcases hab with hab | ⟨hab1, hab2⟩ <;> rcases hba with hba | ⟨hba1, hba2⟩
    · exact False.elim (lt_asymm hab hba)
    · exact False.elim (ne_of_lt hab hba1.symm)
    · exact False.elim (ne_of_lt hba hab1.symm)
    · exact e.injective (le_antisymm hab2 hba2)⟩
  have hr_tot : Std.Total r := ⟨fun a b ↦ by
    rcases lt_trichotomy (f a) (f b) with hab | hab | hba
    · exact Or.inl (Or.inl hab)
    · rcases le_total (e a) (e b) with hea | heb
      · exact Or.inl (Or.inr ⟨hab, hea⟩)
      · exact Or.inr (Or.inr ⟨hab.symm, heb⟩)
    · exact Or.inr (Or.inl hba)⟩
  let l : List V := (Finset.univ : Finset V).sort r
  have hl_len : l.length = Fintype.card V := by
    rw [Finset.length_sort, Finset.card_univ]
  let toV : Fin (Fintype.card V) → V := fun j ↦ l[j.1]'(Nat.lt_of_lt_of_eq j.isLt hl_len.symm)
  have hbij : Function.Bijective toV := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun j₁ j₂ hj ↦ ?_, by simp⟩
    have hinj := List.nodup_iff_injective_getElem.mp ((Finset.univ : Finset V).sort_nodup r)
    have hveq : (⟨j₁.1, Nat.lt_of_lt_of_eq j₁.isLt hl_len.symm⟩ : Fin l.length) =
        ⟨j₂.1, Nat.lt_of_lt_of_eq j₂.isLt hl_len.symm⟩ := hinj hj
    exact Fin.ext (Fin.mk.inj hveq)
  let ord : Fin (Fintype.card V) ≃ V := Equiv.ofBijective toV hbij
  refine ⟨ord, fun j₁ j₂ hj ↦ ?_⟩
  rcases eq_or_lt_of_le hj with rfl | hlt
  · exact le_rfl
  · have hpair := (List.pairwise_iff_getElem.mp ((Finset.univ : Finset V).pairwise_sort r))
      j₁.1 j₂.1 (Nat.lt_of_lt_of_eq j₁.isLt hl_len.symm)
      (Nat.lt_of_lt_of_eq j₂.isLt hl_len.symm) hlt
    rcases hpair with hlt_f | ⟨heq_f, _⟩
    · exact le_of_lt hlt_f
    · exact le_of_eq heq_f

/-- Probabilistic facility location objective
$\tilde{f}_{\mathrm{FL}}(p; G, k) = \sum_{v \in V} \tilde{f}_{\mathrm{ms}}(p; v, W) +
\beta \tilde{f}_{\mathrm{card}}(p; \{k\})$. -/
noncomputable def facilityLocationProbObj {V : Type*} [Fintype V] [DecidableEq V]
    (ord : V → Fin (Fintype.card V) ≃ V) (W : V → V → ℝ) (k : ℕ) (β : ℝ) (p : V → ℝ) : ℝ :=
  (∑ v : V, minWrtSubsetProbObj (ord v) W v p) +
    β * cardProbObj {k} (Finset.singleton_nonempty k) p

/-- Definitional unfolding of `Papers.arxiv_2405_08424.facilityLocationProbObj`. -/
lemma facilityLocationProbObj_def {V : Type*} [Fintype V] [DecidableEq V]
    (ord : V → Fin (Fintype.card V) ≃ V) (W : V → V → ℝ) (k : ℕ) (β : ℝ) (p : V → ℝ) :
    facilityLocationProbObj ord W k β p =
      (∑ v : V, minWrtSubsetProbObj (ord v) W v p) +
        β * cardProbObj {k} (Finset.singleton_nonempty k) p := rfl

/-- When each ordering `ord v` sorts `u ↦ W v u` monotonically, `facilityLocationProbObj`
equals `penalizedProbObj` applied to `facilityLocationObj W` and `cardViolationDist {k}`. -/
theorem facilityLocationProbObj_eq_penalizedProbObj {V : Type*} [Fintype V] [DecidableEq V]
    (ord : V → Fin (Fintype.card V) ≃ V) (W : V → V → ℝ)
    (hord : ∀ v, Monotone (fun j ↦ W v (ord v j))) (k : ℕ) (β : ℝ) (p : V → ℝ) :
    facilityLocationProbObj ord W k β p =
      penalizedProbObj (facilityLocationObj W)
        (fun X ↦ (cardViolationDist {k} (Finset.singleton_nonempty k) X : ℝ)) β p := by
  rw [facilityLocationProbObj_def, penalizedProbObj_def, cardProbObj_eq_bernoulliExp]
  congr 1
  have hsum : (∑ v : V, minWrtSubsetProbObj (ord v) W v p) =
      ∑ v : V, bernoulliExp (minWrtSubsetObj W v) p :=
    Finset.sum_congr rfl fun v _ ↦ (minWrtSubsetProbObj_eq_bernoulliExp (ord v) W v (hord v) p).symm
  rw [hsum, ← bernoulliExp_finset_sum Finset.univ (fun v ↦ minWrtSubsetObj W v) p]
  rfl

/-- Global differentiability of `facilityLocationProbObj ord W k β` on $V \to \mathbb{R}$. -/
theorem differentiable_facilityLocationProbObj {V : Type*} [Fintype V] [DecidableEq V]
    (ord : V → Fin (Fintype.card V) ≃ V) (W : V → V → ℝ) (k : ℕ) (β : ℝ) :
    Differentiable ℝ (facilityLocationProbObj ord W k β) := by
  have hfun : facilityLocationProbObj ord W k β =
      fun p : V → ℝ ↦
        (∑ v : V, minWrtSubsetProbObj (ord v) W v p) +
          β * cardProbObj {k} (Finset.singleton_nonempty k) p :=
    funext fun p ↦ facilityLocationProbObj_def ord W k β p
  rw [hfun]
  have hms : ∀ v : V, Differentiable ℝ (minWrtSubsetProbObj (ord v) W v) := fun v ↦ by
    have hv : minWrtSubsetProbObj (ord v) W v =
        fun p : V → ℝ ↦
          ∑ j : Fin (Fintype.card V),
            (∏ m ∈ Finset.univ.filter (· < j), (1 - p (ord v m))) *
              p (ord v j) * W v (ord v j) :=
      funext fun p ↦ minWrtSubsetProbObj_def (ord v) W v p
    rw [hv]
    refine differentiable_finset_sum_prob Finset.univ _ fun j _ ↦ ?_
    have hcoord : ∀ u : V, Differentiable ℝ (fun p : V → ℝ ↦ p u) :=
      fun u ↦ differentiable_pi.mp differentiable_id u
    exact ((differentiable_finset_prod_prob
      (Finset.univ.filter (fun m : Fin (Fintype.card V) ↦ m < j)) _ fun m _ ↦
      (differentiable_const (1 : ℝ)).sub (hcoord (ord v m))).mul (hcoord (ord v j))).mul_const _
  have hcard : Differentiable ℝ (cardProbObj {k} (Finset.singleton_nonempty k) : (V → ℝ) → ℝ) := by
    have hc : (cardProbObj {k} (Finset.singleton_nonempty k) : (V → ℝ) → ℝ) =
        bernoulliExp (fun X : V → Bool ↦
          (cardViolationDist {k} (Finset.singleton_nonempty k) X : ℝ)) :=
      funext fun p ↦ (cardProbObj_eq_bernoulliExp {k} (Finset.singleton_nonempty k) p).symm
    rw [hc]
    exact differentiable_bernoulliExp
      (fun X : V → Bool ↦ (cardViolationDist {k} (Finset.singleton_nonempty k) X : ℝ))
  exact (differentiable_finset_sum_prob Finset.univ _ fun v _ ↦ hms v).add
    (hcard.const_mul β)

/-- Entry-wise concavity of `facilityLocationProbObj ord W k β` for `0 ≤ β`. -/
theorem isEntrywiseConcave_facilityLocationProbObj {V : Type*} [Fintype V] [DecidableEq V]
    (ord : V → Fin (Fintype.card V) ≃ V) (W : V → V → ℝ)
    (hord : ∀ v, Monotone (fun j ↦ W v (ord v j))) (k : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    IsEntrywiseConcave (facilityLocationProbObj ord W k β) := by
  have hfun : facilityLocationProbObj ord W k β =
      penalizedProbObj (facilityLocationObj W)
        (fun X ↦ (cardViolationDist {k} (Finset.singleton_nonempty k) X : ℝ)) β :=
    funext fun p ↦ facilityLocationProbObj_eq_penalizedProbObj ord W hord k β p
  rw [hfun]
  exact isEntrywiseConcave_penalizedProbObj _ _ hβ

/-- Penalized expectation upper bound for `facilityLocationProbObj` on $[0, 1]^V$. -/
theorem facilityLocationProbObj_ge_expected_penalized {V : Type*} [Fintype V] [DecidableEq V]
    (ord : V → Fin (Fintype.card V) ≃ V) (W : V → V → ℝ)
    (hord : ∀ v, Monotone (fun j ↦ W v (ord v j))) (k : ℕ) {β : ℝ} (hβ : 0 ≤ β)
    {p : V → ℝ} (hp : ∀ v, p v ∈ Set.Icc 0 1) :
    bernoulliExp (facilityLocationObj W) p +
        β * bernoulliEventProb (fun X ↦ X ∉ facilityLocationFeasible V k) p ≤
      facilityLocationProbObj ord W k β p := by
  rw [facilityLocationProbObj_eq_penalizedProbObj ord W hord k β p]
  refine penalizedProbObj_ge_expected_penalized hβ (fun _ ↦ le_rfl) (fun X ↦ ?_) hp
  by_cases hX : X ∈ facilityLocationFeasible V k
  · simp [hX]
  · rw [ite_eq_left hX]
    exact_mod_cast one_le_cardViolationDist_of_notMem (Finset.singleton_nonempty k)
      (by simpa [mem_facilityLocationFeasible_iff] using hX)

/-- Minimizer preservation for `facilityLocationProbObj` over $[0, 1]^V$ when `1 ≤ k ≤ |V|`
and $\beta > \max_{X \in \mathcal{C}_{\mathrm{FL}}} f_{\mathrm{FL}}(X)$. -/
theorem facilityLocationProbObj_min_eq_feasible_min {V : Type*} [Fintype V] [DecidableEq V]
    (ord : V → Fin (Fintype.card V) ≃ V) {W : V → V → ℝ}
    (hW_diag : ∀ v, W v v = 0) (hW_off : ∀ u v, u ≠ v → 0 < W u v)
    (hord : ∀ v, Monotone (fun j ↦ W v (ord v j)))
    {k : ℕ} (hk_pos : 1 ≤ k) (hk_le : k ≤ Fintype.card V)
    {β : ℝ} (hβ : ∀ X ∈ facilityLocationFeasible V k, facilityLocationObj W X < β) :
    IsLeast
        (facilityLocationProbObj ord W k β '' {p | ∀ v, p v ∈ Set.Icc 0 1})
        (sInf (facilityLocationObj W '' facilityLocationFeasible V k)) ∧
      ∀ p : V → ℝ,
        (IsDiscreteProb p ∧
          facilityLocationProbObj ord W k β p =
            sInf (facilityLocationObj W '' facilityLocationFeasible V k)) ↔
          ∃ X ∈ facilityLocationFeasible V k,
            facilityLocationObj W X =
              sInf (facilityLocationObj W '' facilityLocationFeasible V k) ∧
            p = fun v ↦ if X v then 1 else 0 := by
  have hfun : facilityLocationProbObj ord W k β =
      penalizedProbObj (facilityLocationObj W)
        (fun X ↦ (cardViolationDist {k} (Finset.singleton_nonempty k) X : ℝ)) β :=
    funext fun p ↦ facilityLocationProbObj_eq_penalizedProbObj ord W hord k β p
  rw [hfun]
  have hcard_tub :
      IsTightUB (fun X : V → Bool ↦ if X ∉ facilityLocationFeasible V k then (1 : ℝ) else 0)
        (fun X : V → Bool ↦ (cardViolationDist {k} (Finset.singleton_nonempty k) X : ℝ)) := by
    have hind :
        (fun X : V → Bool ↦ if X ∉ facilityLocationFeasible V k then (1 : ℝ) else 0) =
          fun X : V → Bool ↦ if (chosenSet X).card ∉ ({k} : Finset ℕ) then (1 : ℝ) else 0 := by
      ext X; simp [mem_facilityLocationFeasible_iff]
    rw [hind]
    exact cardTightUB {k} (Finset.singleton_nonempty k) ⟨k, Finset.mem_singleton_self k, hk_le⟩
  have hne_chosen : ∀ X ∈ facilityLocationFeasible V k, (chosenSet X).Nonempty :=
    fun X hX ↦ chosenSet_nonempty_of_mem_facilityLocationFeasible hk_pos hX
  exact penalizedProbObj_min_eq_feasible_min_of_eqOn
    (facilityLocationObj_nonneg hW_diag hW_off)
    (facilityLocationFeasible_nonempty hk_le)
    (fun _ ↦ le_rfl) (fun _ _ ↦ rfl) hcard_tub hβ

/-- Finite termination of greedy derandomization for `facilityLocationProbObj`. -/
theorem exists_greedyDer_facilityLocation {V : Type*} [Fintype V] [DecidableEq V]
    (ord : V → Fin (Fintype.card V) ≃ V) (W : V → V → ℝ)
    (hord : ∀ v, Monotone (fun j ↦ W v (ord v j))) (k : ℕ) {β : ℝ} (hβ : 0 ≤ β)
    (p₀ : V → ℝ) (hp₀ : ∀ v, p₀ v ∈ Set.Icc 0 1) :
    ∃ p_final : V → ℝ,
      Relation.ReflTransGen (GreedyDerStep (facilityLocationProbObj ord W k β)) p₀ p_final ∧
        IsDiscreteProb p_final ∧
        facilityLocationProbObj ord W k β p_final ≤ facilityLocationProbObj ord W k β p₀ ∧
        IsGreedyLocalMin (facilityLocationProbObj ord W k β) p_final :=
  exists_greedyDer_reach_discrete_localMin (facilityLocationProbObj ord W k β)
    (isEntrywiseConcave_facilityLocationProbObj ord W hord k hβ) p₀ hp₀

/-- Denominator-free incremental difference for setting `p i` to `0` (`false`) in
`facilityLocationProbObj`. -/
theorem facilityLocationIncreZero_eq_noDiv {V : Type*} [Fintype V] [DecidableEq V]
    (ord : V → Fin (Fintype.card V) ≃ V) (W : V → V → ℝ) (k : ℕ) (β : ℝ)
    (i : V) (p : V → ℝ) :
    facilityLocationProbObj ord W k β (localDer i false p) -
        facilityLocationProbObj ord W k β p =
      (∑ v : V,
        (- ((∏ m ∈ Finset.univ.filter (· < (ord v).symm i), (1 - p (ord v m))) *
              p i * W v i) +
          p i * ∑ j' ∈ Finset.univ.filter ((ord v).symm i < ·),
            (∏ m ∈ (Finset.univ.filter (· < j')).erase ((ord v).symm i), (1 - p (ord v m))) *
              p (ord v j') * W v (ord v j'))) +
      β * ∑ t ∈ (Finset.range (Fintype.card V + 1)).filter (· ∉ ({k} : Finset ℕ)),
        (ProbabilityTheory.poissonBinomialElemPoly t (fun u : {u : V // u ≠ i} ↦ p u) -
          ProbabilityTheory.poissonBinomialElemPoly t p) *
          ((({k} : Finset ℕ).image (fun m ↦ Nat.dist t m)).min'
            ((Finset.singleton_nonempty k).image _) : ℝ) := by
  rw [facilityLocationProbObj_def, facilityLocationProbObj_def]
  have hsplit : ∀ a b c d : ℝ, (a + β * b) - (c + β * d) = (a - c) + β * (b - d) :=
    fun a b c d ↦ by ring
  rw [hsplit, ← Finset.sum_sub_distrib, cardIncreZero_eq]
  congr 1
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hinc := minWrtSubsetIncreZero_eq_noDiv (ord v) W v ((ord v).symm i) p
  rwa [(ord v).apply_symm_apply i] at hinc

/-- Incremental difference for setting `p i` to `0` (`false`) in `facilityLocationProbObj` when
`p i ≠ 1`. -/
theorem facilityLocationIncreZero_eq {V : Type*} [Fintype V] [DecidableEq V]
    (ord : V → Fin (Fintype.card V) ≃ V) (W : V → V → ℝ) (k : ℕ) (β : ℝ)
    (i : V) {p : V → ℝ} (hpi : p i ≠ 1) :
    facilityLocationProbObj ord W k β (localDer i false p) -
        facilityLocationProbObj ord W k β p =
      (∑ v : V,
        (- ((∏ m ∈ Finset.univ.filter (· < (ord v).symm i), (1 - p (ord v m))) *
              p i * W v i) +
          (p i / (1 - p i)) * ∑ j' ∈ Finset.univ.filter ((ord v).symm i < ·),
            (∏ m ∈ Finset.univ.filter (· < j'), (1 - p (ord v m))) *
              p (ord v j') * W v (ord v j'))) +
      β * ∑ t ∈ (Finset.range (Fintype.card V + 1)).filter (· ∉ ({k} : Finset ℕ)),
        (ProbabilityTheory.poissonBinomialElemPoly t (fun u : {u : V // u ≠ i} ↦ p u) -
          ProbabilityTheory.poissonBinomialElemPoly t p) *
          ((({k} : Finset ℕ).image (fun m ↦ Nat.dist t m)).min'
            ((Finset.singleton_nonempty k).image _) : ℝ) := by
  rw [facilityLocationProbObj_def, facilityLocationProbObj_def]
  have hsplit : ∀ a b c d : ℝ, (a + β * b) - (c + β * d) = (a - c) + β * (b - d) :=
    fun a b c d ↦ by ring
  rw [hsplit, ← Finset.sum_sub_distrib, cardIncreZero_eq]
  congr 1
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hpi' : p (ord v ((ord v).symm i)) ≠ 1 := by rwa [(ord v).apply_symm_apply i]
  have hinc := minWrtSubsetIncreZero_eq (ord v) W v ((ord v).symm i) hpi'
  rwa [(ord v).apply_symm_apply i] at hinc

/-- Incremental difference for setting `p i` to `1` (`true`) in `facilityLocationProbObj`,
inheriting the all-unselected boundary term from `minWrtSubsetIncreOne_eq`. -/
theorem facilityLocationIncreOne_eq {V : Type*} [Fintype V] [DecidableEq V]
    (ord : V → Fin (Fintype.card V) ≃ V) (W : V → V → ℝ) (k : ℕ) (β : ℝ)
    (i : V) (p : V → ℝ) :
    facilityLocationProbObj ord W k β (localDer i true p) -
        facilityLocationProbObj ord W k β p =
      (∑ v : V,
        ((∑ j' ∈ Finset.univ.filter ((ord v).symm i < ·),
            ((∏ m ∈ Finset.univ.filter (· < j'), (1 - p (ord v m))) * p (ord v j')) *
              (W v i - W v (ord v j'))) +
          (∏ m : Fin (Fintype.card V), (1 - p (ord v m))) * W v i)) +
      β * ∑ t ∈ (Finset.range (Fintype.card V + 1)).filter (· ∉ ({k} : Finset ℕ)),
        ((if 1 ≤ t then
            ProbabilityTheory.poissonBinomialElemPoly (t - 1) (fun u : {u : V // u ≠ i} ↦ p u)
          else 0) -
          ProbabilityTheory.poissonBinomialElemPoly t p) *
          ((({k} : Finset ℕ).image (fun m ↦ Nat.dist t m)).min'
            ((Finset.singleton_nonempty k).image _) : ℝ) := by
  rw [facilityLocationProbObj_def, facilityLocationProbObj_def]
  have hsplit : ∀ a b c d : ℝ, (a + β * b) - (c + β * d) = (a - c) + β * (b - d) :=
    fun a b c d ↦ by ring
  rw [hsplit, ← Finset.sum_sub_distrib, cardIncreOne_eq]
  congr 1
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hinc := minWrtSubsetIncreOne_eq (ord v) W v ((ord v).symm i) p
  rwa [(ord v).apply_symm_apply i] at hinc

/-- Non-degenerate 3-node intended-domain witness for facility location (`k = 2`), verifying joint
satisfiability of all hypotheses in `facilityLocationProbObj_min_eq_feasible_min`. -/
theorem facilityLocation_nondegenerate_witness :
    ∃ (W : Fin 3 → Fin 3 → ℝ) (ord : Fin 3 → Fin (Fintype.card (Fin 3)) ≃ Fin 3) (β : ℝ),
      (∀ v, W v v = 0) ∧
      (∀ u v : Fin 3, u ≠ v → 0 < W u v) ∧
      (∀ v, Monotone (fun j ↦ W v (ord v j))) ∧
      (∀ X ∈ facilityLocationFeasible (Fin 3) 2, facilityLocationObj W X < β) ∧
      IsLeast
        (facilityLocationProbObj ord W 2 β '' {p | ∀ v, p v ∈ Set.Icc 0 1})
        (sInf (facilityLocationObj W '' facilityLocationFeasible (Fin 3) 2)) := by
  let W : Fin 3 → Fin 3 → ℝ := fun u v ↦
    if u = v then 0 else if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) then 1
    else if (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) then 2 else 3
  have hdiag : ∀ v, W v v = 0 := fun v ↦ by simp [W]
  have hoff : ∀ u v : Fin 3, u ≠ v → 0 < W u v := by
    intro u v huv
    fin_cases u <;> fin_cases v <;> simp_all [W]
  choose ord hord using fun v : Fin 3 ↦ exists_monotone_ordering (W v)
  have hbound : ∀ X ∈ facilityLocationFeasible (Fin 3) 2, facilityLocationObj W X < 10 := by
    intro X _
    rw [facilityLocationObj_def]
    have hle : ∀ v : Fin 3, minWrtSubsetObj W v X ≤ 3 := fun v ↦ by
      rw [minWrtSubsetObj_def]
      split_ifs with hne
      · obtain ⟨u, _, hu⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hne.image (W v)))
        rw [← hu]
        fin_cases v <;> fin_cases u <;> simp [W] <;> norm_num
      · norm_num
    calc
      ∑ v : Fin 3, minWrtSubsetObj W v X ≤ ∑ _v : Fin 3, (3 : ℝ) :=
        Finset.sum_le_sum fun v _ ↦ hle v
      _ < 10 := by norm_num
  exact ⟨W, ord, 10, hdiag, hoff, hord, hbound,
    (facilityLocationProbObj_min_eq_feasible_min ord hdiag hoff hord
      (by omega) (by decide) hbound).1⟩

end FacilityLocation

/-! ### Section 5.2: Maximum Coverage -/

section MaxCoverage

/-- Bipartite incidence graph $G_{\mathcal{S}} = (\iota \oplus \alpha, E)$ for a family of subsets
`S : ι → Finset α`, with `(Sum.inl i, Sum.inr j) ∈ E` iff `j ∈ S i`. -/
def maxCoverGraph {ι α : Type*} (S : ι → Finset α) : SimpleGraph (ι ⊕ α) where
  Adj u v := match u, v with
    | Sum.inl i, Sum.inr j => j ∈ S i
    | Sum.inr j, Sum.inl i => j ∈ S i
    | _, _ => False
  symm := ⟨fun u v h ↦ by rcases u with i | j <;> rcases v with i' | j' <;> exact h⟩
  loopless := ⟨fun u h ↦ by rcases u with i | j <;> exact h⟩

/-- Definitional unfolding of adjacency in `Papers.arxiv_2405_08424.maxCoverGraph`. -/
lemma maxCoverGraph_adj {ι α : Type*} (S : ι → Finset α) (u v : ι ⊕ α) :
    (maxCoverGraph S).Adj u v ↔ match u, v with
      | Sum.inl i, Sum.inr j => j ∈ S i
      | Sum.inr j, Sum.inl i => j ∈ S i
      | _, _ => False := Iff.rfl

/-- Decidable adjacency instance for `Papers.arxiv_2405_08424.maxCoverGraph`. -/
instance instDecidableRelMaxCoverGraphAdj {ι α : Type*} [DecidableEq α] (S : ι → Finset α) :
    DecidableRel (maxCoverGraph S).Adj := fun u v ↦
  match u, v with
  | Sum.inl i, Sum.inr j =>
    decidable_of_iff (j ∈ S i) (maxCoverGraph_adj S (Sum.inl i) (Sum.inr j)).symm
  | Sum.inr j, Sum.inl i =>
    decidable_of_iff (j ∈ S i) (maxCoverGraph_adj S (Sum.inr j) (Sum.inl i)).symm
  | Sum.inl i, Sum.inl i' => isFalse (by rw [maxCoverGraph_adj]; exact False.elim)
  | Sum.inr j, Sum.inr j' => isFalse (by rw [maxCoverGraph_adj]; exact False.elim)

/-- Covered item set $T_X := \bigcup_{i \in V_X} S_i$ for a chosen subset of indices `X : ι → Bool`.
-/
def coveredItems {ι α : Type*} [Fintype ι] [DecidableEq α]
    (S : ι → Finset α) (X : ι → Bool) : Finset α :=
  (chosenSet X).biUnion S

/-- Definitional unfolding of `Papers.arxiv_2405_08424.coveredItems`. -/
lemma coveredItems_def {ι α : Type*} [Fintype ι] [DecidableEq α]
    (S : ι → Finset α) (X : ι → Bool) :
    coveredItems S X = (chosenSet X).biUnion S := rfl

/-- An item `j` belongs to `coveredItems S X` iff some chosen set `i ∈ chosenSet X` contains `j`.
-/
@[simp, grind =]
lemma mem_coveredItems_iff {ι α : Type*} [Fintype ι] [DecidableEq α]
    {S : ι → Finset α} {X : ι → Bool} {j : α} :
    j ∈ coveredItems S X ↔ ∃ i ∈ chosenSet X, j ∈ S i := by
  simp [coveredItems_def]

/-- Evaluating `coverViolation (maxCoverGraph S)` at item vertex `Sum.inr j` on the lifted
configuration `Sum.elim X (fun _ ↦ false)` gives `if j ∈ coveredItems S X then 0 else 1`. -/
lemma coverViolation_maxCoverGraph_eq {ι α : Type*} [Fintype ι] [Fintype α]
    [DecidableEq ι] [DecidableEq α] (S : ι → Finset α) (j : α) (X : ι → Bool) :
    coverViolation (maxCoverGraph S) (Sum.inr j) (Sum.elim X (fun _ ↦ false)) =
      if j ∈ coveredItems S X then 0 else 1 := by
  rw [coverViolation_def]
  have hiff :
      (chosenSet (Sum.elim X (fun _ ↦ false)) ∩
        (maxCoverGraph S).neighborFinset (Sum.inr j)).Nonempty ↔
        j ∈ coveredItems S X := by
    rw [Finset.Nonempty, mem_coveredItems_iff]
    constructor
    · rintro ⟨u, hu⟩
      rw [Finset.mem_inter, mem_chosenSet_iff, SimpleGraph.mem_neighborFinset,
        maxCoverGraph_adj] at hu
      rcases u with i | j'
      · exact ⟨i, mem_chosenSet_iff.mpr (by simpa using hu.1), hu.2⟩
      · exact False.elim hu.2
    · rintro ⟨i, hi, hij⟩
      exact ⟨Sum.inl i, Finset.mem_inter.mpr ⟨mem_chosenSet_iff.mpr (by simpa using hi),
        (SimpleGraph.mem_neighborFinset _ _ _).mpr ((maxCoverGraph_adj S _ _).mpr hij)⟩⟩
  by_cases h : j ∈ coveredItems S X
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
  · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]

/-- Uncovered-weight discrete objective
$f_{\mathrm{MC}}(X; \mathcal{S}) :=
\sum_{j \in \alpha} W_j \hat{f}_{\mathrm{cv}}(X; j, G_{\mathcal{S}})$
measuring the total weight of items not covered by `chosenSet X`. -/
noncomputable def maxCoverUncoveredObj {ι α : Type*} [Fintype ι] [Fintype α]
    [DecidableEq ι] [DecidableEq α]
    (S : ι → Finset α) (W : α → ℝ) (X : ι → Bool) : ℝ :=
  ∑ j : α, W j * coverViolation (maxCoverGraph S) (Sum.inr j) (Sum.elim X (fun _ ↦ false))

/-- Definitional unfolding of `Papers.arxiv_2405_08424.maxCoverUncoveredObj`. -/
lemma maxCoverUncoveredObj_def {ι α : Type*} [Fintype ι] [Fintype α]
    [DecidableEq ι] [DecidableEq α]
    (S : ι → Finset α) (W : α → ℝ) (X : ι → Bool) :
    maxCoverUncoveredObj S W X =
      ∑ j : α, W j *
        coverViolation (maxCoverGraph S) (Sum.inr j) (Sum.elim X (fun _ ↦ false)) := rfl

/-- Nonnegativity of `maxCoverUncoveredObj S W X` when item weights `W` are nonnegative. -/
lemma maxCoverUncoveredObj_nonneg {ι α : Type*} [Fintype ι] [Fintype α]
    [DecidableEq ι] [DecidableEq α]
    (S : ι → Finset α) {W : α → ℝ} (hW : ∀ j, 0 ≤ W j) (X : ι → Bool) :
    0 ≤ maxCoverUncoveredObj S W X := by
  rw [maxCoverUncoveredObj_def]
  refine Finset.sum_nonneg fun j _ ↦ mul_nonneg (hW j) ?_
  rw [coverViolation_maxCoverGraph_eq]
  split_ifs <;> norm_num

/-- Identity `maxCoverUncoveredObj S W X = (∑ j, W j) - ∑ j ∈ coveredItems S X, W j`, showing
minimizing uncovered weight is equivalent to maximizing covered item weight. -/
theorem maxCoverUncoveredObj_eq_total_sub_covered {ι α : Type*} [Fintype ι] [Fintype α]
    [DecidableEq ι] [DecidableEq α]
    (S : ι → Finset α) (W : α → ℝ) (X : ι → Bool) :
    maxCoverUncoveredObj S W X = (∑ j : α, W j) - ∑ j ∈ coveredItems S X, W j := by
  rw [maxCoverUncoveredObj_def,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ coveredItems S X)]
  have hcov : (∑ j ∈ Finset.univ.filter (· ∈ coveredItems S X),
      W j * coverViolation (maxCoverGraph S) (Sum.inr j) (Sum.elim X (fun _ ↦ false))) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      rw [coverViolation_maxCoverGraph_eq, ite_eq_left (Finset.mem_filter.mp hj).2, mul_zero]
  have huncov : (∑ j ∈ Finset.univ.filter (· ∉ coveredItems S X),
      W j * coverViolation (maxCoverGraph S) (Sum.inr j) (Sum.elim X (fun _ ↦ false))) =
      (∑ j : α, W j) - ∑ j ∈ coveredItems S X, W j := by
    have hsub : (∑ j ∈ Finset.univ.filter (· ∉ coveredItems S X),
        W j * coverViolation (maxCoverGraph S) (Sum.inr j) (Sum.elim X (fun _ ↦ false))) =
        ∑ j ∈ Finset.univ.filter (· ∉ coveredItems S X), W j :=
      Finset.sum_congr rfl fun j hj ↦ by
        rw [coverViolation_maxCoverGraph_eq, ite_eq_right (Finset.mem_filter.mp hj).2, mul_one]
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset α)
      (· ∈ coveredItems S X) W
    have hfilter : Finset.univ.filter (· ∈ coveredItems S X) = coveredItems S X := by
      ext j; simp
    rw [hfilter] at hsplit
    linarith
  rw [hcov, huncov, zero_add]

/-- Maximizing covered weight `∑ j ∈ coveredItems S X, W j` over a feasible set `C` is
equivalent to minimizing `maxCoverUncoveredObj S W X` over `C`. -/
theorem maxCover_argmax_iff_uncovered_argmin {ι α : Type*} [Fintype ι] [Fintype α]
    [DecidableEq ι] [DecidableEq α]
    (S : ι → Finset α) (W : α → ℝ) (C : Set (ι → Bool)) (X : ι → Bool) :
    (∀ Y ∈ C, (∑ j ∈ coveredItems S Y, W j) ≤ ∑ j ∈ coveredItems S X, W j) ↔
      (∀ Y ∈ C, maxCoverUncoveredObj S W X ≤ maxCoverUncoveredObj S W Y) := by
  refine ⟨fun h Y hY ↦ ?_, fun h Y hY ↦ ?_⟩
  · have hXY := h Y hY
    rw [maxCoverUncoveredObj_eq_total_sub_covered, maxCoverUncoveredObj_eq_total_sub_covered]
    linarith
  · have hXY := h Y hY
    rw [maxCoverUncoveredObj_eq_total_sub_covered, maxCoverUncoveredObj_eq_total_sub_covered] at hXY
    linarith

/-- Probabilistic maximum coverage objective
$\tilde{f}_{\mathrm{MC}}(p; \mathcal{S}, k) =
\sum_{j \in \alpha} W_j \tilde{f}_{\mathrm{cv}}(p; j, G_{\mathcal{S}}) +
\beta \tilde{f}_{\mathrm{card}}(p; \{k\})$. -/
noncomputable def maxCoverProbObj {ι α : Type*} [Fintype ι] [Fintype α]
    [DecidableEq ι] [DecidableEq α]
    (S : ι → Finset α) (W : α → ℝ) (k : ℕ) (β : ℝ) (p : ι → ℝ) : ℝ :=
  (∑ j : α, W j * coverProbObj (maxCoverGraph S) (Sum.inr j) (Sum.elim p (fun _ ↦ 0))) +
    β * cardProbObj {k} (Finset.singleton_nonempty k) p

/-- Definitional unfolding of `Papers.arxiv_2405_08424.maxCoverProbObj`. -/
lemma maxCoverProbObj_def {ι α : Type*} [Fintype ι] [Fintype α]
    [DecidableEq ι] [DecidableEq α]
    (S : ι → Finset α) (W : α → ℝ) (k : ℕ) (β : ℝ) (p : ι → ℝ) :
    maxCoverProbObj S W k β p =
      (∑ j : α, W j * coverProbObj (maxCoverGraph S) (Sum.inr j) (Sum.elim p (fun _ ↦ 0))) +
        β * cardProbObj {k} (Finset.singleton_nonempty k) p := rfl

private lemma bernoulliExp_elim_false {ι α : Type*} [Fintype ι] [Fintype α]
    [DecidableEq ι] [DecidableEq α] (g : (ι ⊕ α → Bool) → ℝ) (p : ι → ℝ) :
    bernoulliExp (fun X : ι → Bool ↦ g (Sum.elim X (fun _ ↦ false))) p =
      bernoulliExp g (Sum.elim p (fun _ ↦ 0)) := by
  rw [bernoulliExp_def, bernoulliExp_def]
  let lift : (ι → Bool) → (ι ⊕ α → Bool) := fun X ↦ Sum.elim X (fun _ ↦ false)
  have hlift_inj : Function.Injective lift := fun X Y h ↦ funext fun i ↦ congr_fun h (Sum.inl i)
  have hprob_eq : ∀ X : ι → Bool, bernoulliProb (Sum.elim p (fun _ ↦ 0)) (lift X) =
      bernoulliProb p X := fun X ↦ by
    rw [bernoulliProb_eq_prod, bernoulliProb_eq_prod, Fintype.prod_sum_type]
    have hα : (∏ j : α, if lift X (Sum.inr j) then (Sum.elim p (fun _ ↦ 0)) (Sum.inr j)
        else 1 - (Sum.elim p (fun _ ↦ 0)) (Sum.inr j)) = 1 :=
      Finset.prod_eq_one fun j _ ↦ by simp [lift]
    rw [hα, mul_one]
    exact Finset.prod_congr rfl fun i _ ↦ rfl
  have hzero : ∀ Y : ι ⊕ α → Bool,
      Y ∉ (Finset.univ : Finset (ι → Bool)).image lift →
        bernoulliProb (Sum.elim p (fun _ ↦ 0)) Y * g Y = 0 := by
    intro Y hY
    rw [Finset.mem_image] at hY
    push Not at hY
    have hex : ∃ j : α, Y (Sum.inr j) = true := by
      by_contra! hfalse
      have hlift_eq : lift (fun i ↦ Y (Sum.inl i)) = Y := by
        ext u
        rcases u with i | j
        · rfl
        · exact (Bool.eq_false_of_not_eq_true (hfalse j)).symm
      exact hY (fun i ↦ Y (Sum.inl i)) (Finset.mem_univ _) hlift_eq
    obtain ⟨j, hj⟩ := hex
    have hprob0 : bernoulliProb (Sum.elim p (fun _ ↦ 0)) Y = 0 := by
      rw [bernoulliProb_eq_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ (Sum.inr j)) (by simp [hj])
    rw [hprob0, zero_mul]
  rw [← Finset.sum_subset (Finset.subset_univ ((Finset.univ : Finset (ι → Bool)).image lift))
    (fun Y _ hY ↦ hzero Y hY), Finset.sum_image (fun X _ Y _ h ↦ hlift_inj h)]
  exact Finset.sum_congr rfl fun X _ ↦ by rw [hprob_eq X]

/-- Product formula for `coverProbObj (maxCoverGraph S) (Sum.inr j) (Sum.elim p (fun _ ↦ 0))`
over set indices `i : ι` with `j ∈ S i`. -/
lemma coverProbObj_maxCoverGraph_eq {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
    (S : ι → Finset α) (j : α) (p : ι → ℝ) :
    coverProbObj (maxCoverGraph S) (Sum.inr j) (Sum.elim p (fun _ ↦ 0)) =
      ∏ i ∈ Finset.univ.filter (fun i : ι ↦ j ∈ S i), (1 - p i) := by
  rw [coverProbObj_def]
  have hneigh : (maxCoverGraph S).neighborFinset (Sum.inr j) =
      (Finset.univ.filter (fun i : ι ↦ j ∈ S i)).map ⟨Sum.inl, Sum.inl_injective⟩ := by
    ext u
    rw [SimpleGraph.mem_neighborFinset, maxCoverGraph_adj, Finset.mem_map]
    rcases u with i | j' <;> simp
  rw [hneigh, Finset.prod_map]
  rfl

/-- `maxCoverProbObj S W k β p` equals `penalizedProbObj` applied to `maxCoverUncoveredObj S W`
and `cardViolationDist {k}`. -/
theorem maxCoverProbObj_eq_penalizedProbObj {ι α : Type*} [Fintype ι] [Fintype α]
    [DecidableEq ι] [DecidableEq α]
    (S : ι → Finset α) (W : α → ℝ) (k : ℕ) (β : ℝ) (p : ι → ℝ) :
    maxCoverProbObj S W k β p =
      penalizedProbObj (maxCoverUncoveredObj S W)
        (fun X ↦ (cardViolationDist {k} (Finset.singleton_nonempty k) X : ℝ)) β p := by
  rw [maxCoverProbObj_def, penalizedProbObj_def, cardProbObj_eq_bernoulliExp]
  congr 1
  have hterm : ∀ j : α,
      W j * coverProbObj (maxCoverGraph S) (Sum.inr j) (Sum.elim p (fun _ ↦ 0)) =
        bernoulliExp (fun X : ι → Bool ↦
          W j * coverViolation (maxCoverGraph S) (Sum.inr j) (Sum.elim X (fun _ ↦ false))) p := by
    intro j
    rw [← coverProbObj_eq_bernoulliExp, ← bernoulliExp_elim_false,
      ← bernoulliExp_smul (W j) _ p]
    rfl
  simp_rw [hterm]
  rw [← bernoulliExp_finset_sum Finset.univ _ p]
  rfl

/-- Global differentiability of `maxCoverProbObj S W k β` on $\iota \to \mathbb{R}$. -/
theorem differentiable_maxCoverProbObj {ι α : Type*} [Fintype ι] [Fintype α]
    [DecidableEq ι] [DecidableEq α]
    (S : ι → Finset α) (W : α → ℝ) (k : ℕ) (β : ℝ) :
    Differentiable ℝ (maxCoverProbObj S W k β) := by
  have hfun : maxCoverProbObj S W k β =
      penalizedProbObj (maxCoverUncoveredObj S W)
        (fun X ↦ (cardViolationDist {k} (Finset.singleton_nonempty k) X : ℝ)) β :=
    funext fun p ↦ maxCoverProbObj_eq_penalizedProbObj S W k β p
  rw [hfun]
  exact differentiable_penalizedProbObj _ _ β

/-- Entry-wise concavity of `maxCoverProbObj S W k β` for any `0 ≤ β`. -/
theorem isEntrywiseConcave_maxCoverProbObj {ι α : Type*} [Fintype ι] [Fintype α]
    [DecidableEq ι] [DecidableEq α]
    (S : ι → Finset α) (W : α → ℝ) (k : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    IsEntrywiseConcave (maxCoverProbObj S W k β) := by
  have hfun : maxCoverProbObj S W k β =
      penalizedProbObj (maxCoverUncoveredObj S W)
        (fun X ↦ (cardViolationDist {k} (Finset.singleton_nonempty k) X : ℝ)) β :=
    funext fun p ↦ maxCoverProbObj_eq_penalizedProbObj S W k β p
  rw [hfun]
  exact isEntrywiseConcave_penalizedProbObj _ _ hβ

/-- Penalized expectation upper bound for `maxCoverProbObj` on $[0, 1]^\iota$. -/
theorem maxCoverProbObj_ge_expected_penalized {ι α : Type*} [Fintype ι] [Fintype α]
    [DecidableEq ι] [DecidableEq α]
    (S : ι → Finset α) (W : α → ℝ) (k : ℕ) {β : ℝ} (hβ : 0 ≤ β)
    {p : ι → ℝ} (hp : ∀ i, p i ∈ Set.Icc 0 1) :
    bernoulliExp (maxCoverUncoveredObj S W) p +
        β * bernoulliEventProb (fun X ↦ (chosenSet X).card ≠ k) p ≤
      maxCoverProbObj S W k β p := by
  rw [maxCoverProbObj_eq_penalizedProbObj S W k β p]
  refine penalizedProbObj_ge_expected_penalized
    (C := {X : ι → Bool | (chosenSet X).card = k}) hβ (fun _ ↦ le_rfl) (fun X ↦ ?_) hp
  by_cases hX : (chosenSet X).card = k
  · simp [hX]
  · simp only [Set.mem_ofPred_eq]
    rw [ite_eq_left hX]
    exact_mod_cast one_le_cardViolationDist_of_notMem (Finset.singleton_nonempty k)
      (by simpa using hX)

/-- Minimizer preservation for `maxCoverProbObj` over $[0, 1]^\iota$ when `W ≥ 0`,
`k ≤ Fintype.card ι`, and $\beta > \max_{X \in \mathcal{C}_{\mathrm{MC}}} f_{\mathrm{MC}}(X)$. -/
theorem maxCoverProbObj_min_eq_feasible_min {ι α : Type*} [Fintype ι] [Fintype α]
    [DecidableEq ι] [DecidableEq α]
    (S : ι → Finset α) {W : α → ℝ} (hW : ∀ j, 0 ≤ W j)
    {k : ℕ} (hk : k ≤ Fintype.card ι)
    {β : ℝ} (hβ : ∀ X ∈ facilityLocationFeasible ι k, maxCoverUncoveredObj S W X < β) :
    IsLeast
        (maxCoverProbObj S W k β '' {p | ∀ i, p i ∈ Set.Icc 0 1})
        (sInf (maxCoverUncoveredObj S W '' facilityLocationFeasible ι k)) ∧
      ∀ p : ι → ℝ,
        (IsDiscreteProb p ∧
          maxCoverProbObj S W k β p =
            sInf (maxCoverUncoveredObj S W '' facilityLocationFeasible ι k)) ↔
          ∃ X ∈ facilityLocationFeasible ι k,
            maxCoverUncoveredObj S W X =
              sInf (maxCoverUncoveredObj S W '' facilityLocationFeasible ι k) ∧
            p = fun i ↦ if X i then 1 else 0 := by
  have hfun : maxCoverProbObj S W k β =
      penalizedProbObj (maxCoverUncoveredObj S W)
        (fun X ↦ (cardViolationDist {k} (Finset.singleton_nonempty k) X : ℝ)) β :=
    funext fun p ↦ maxCoverProbObj_eq_penalizedProbObj S W k β p
  rw [hfun]
  have hcard_tub :
      IsTightUB (fun X : ι → Bool ↦ if X ∉ facilityLocationFeasible ι k then (1 : ℝ) else 0)
        (fun X : ι → Bool ↦ (cardViolationDist {k} (Finset.singleton_nonempty k) X : ℝ)) := by
    have hind :
        (fun X : ι → Bool ↦ if X ∉ facilityLocationFeasible ι k then (1 : ℝ) else 0) =
          fun X : ι → Bool ↦ if (chosenSet X).card ∉ ({k} : Finset ℕ) then (1 : ℝ) else 0 := by
      ext X; simp
    rw [hind]
    exact cardTightUB {k} (Finset.singleton_nonempty k) ⟨k, Finset.mem_singleton_self k, hk⟩
  exact @penalizedProbObj_min_eq_feasible_min_of_eqOn ι _ _
    (maxCoverUncoveredObj S W) (maxCoverUncoveredObj S W)
    (fun X ↦ (cardViolationDist {k} (Finset.singleton_nonempty k) X : ℝ))
    (facilityLocationFeasible ι k) (instDecidablePredMemFacilityLocationFeasible ι k) β
    (maxCoverUncoveredObj_nonneg S hW)
    (facilityLocationFeasible_nonempty hk)
    (fun _ ↦ le_rfl) (fun _ _ ↦ rfl) hcard_tub hβ

/-- Finite termination of greedy derandomization for `maxCoverProbObj`. -/
theorem exists_greedyDer_maxCover {ι α : Type*} [Fintype ι] [Fintype α]
    [DecidableEq ι] [DecidableEq α]
    (S : ι → Finset α) (W : α → ℝ) (k : ℕ) {β : ℝ} (hβ : 0 ≤ β)
    (p₀ : ι → ℝ) (hp₀ : ∀ i, p₀ i ∈ Set.Icc 0 1) :
    ∃ p_final : ι → ℝ,
      Relation.ReflTransGen (GreedyDerStep (maxCoverProbObj S W k β)) p₀ p_final ∧
        IsDiscreteProb p_final ∧
        maxCoverProbObj S W k β p_final ≤ maxCoverProbObj S W k β p₀ ∧
        IsGreedyLocalMin (maxCoverProbObj S W k β) p_final :=
  exists_greedyDer_reach_discrete_localMin (maxCoverProbObj S W k β)
    (isEntrywiseConcave_maxCoverProbObj S W k hβ) p₀ hp₀

private lemma sum_elim_localDer {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (i : ι) (b : Bool) (p : ι → ℝ) :
    Sum.elim (localDer i b p) (fun _ : α ↦ (0 : ℝ)) =
      localDer (Sum.inl i) b (Sum.elim p (fun _ : α ↦ (0 : ℝ))) := by
  ext u
  rcases u with i' | j
  · by_cases hi : i' = i <;> simp [localDer, hi]
  · simp [localDer]

/-- Incremental difference for setting `p i` to `0` (`false`) in `maxCoverProbObj`, decomposed into
covering and cardinality increments. -/
theorem maxCoverIncreZero_eq {ι α : Type*} [Fintype ι] [Fintype α]
    [DecidableEq ι] [DecidableEq α]
    (S : ι → Finset α) (W : α → ℝ) (k : ℕ) (β : ℝ) (i : ι) (p : ι → ℝ) :
    maxCoverProbObj S W k β (localDer i false p) - maxCoverProbObj S W k β p =
      (∑ j : α, W j *
        (coverProbObj (maxCoverGraph S) (Sum.inr j)
            (localDer (Sum.inl i) false (Sum.elim p (fun _ ↦ 0))) -
          coverProbObj (maxCoverGraph S) (Sum.inr j) (Sum.elim p (fun _ ↦ 0)))) +
      β * ∑ t ∈ (Finset.range (Fintype.card ι + 1)).filter (· ∉ ({k} : Finset ℕ)),
        (ProbabilityTheory.poissonBinomialElemPoly t (fun u : {u : ι // u ≠ i} ↦ p u) -
          ProbabilityTheory.poissonBinomialElemPoly t p) *
          ((({k} : Finset ℕ).image (fun m ↦ Nat.dist t m)).min'
            ((Finset.singleton_nonempty k).image _) : ℝ) := by
  rw [maxCoverProbObj_def, maxCoverProbObj_def]
  have hsplit : ∀ a b c d : ℝ, (a + β * b) - (c + β * d) = (a - c) + β * (b - d) :=
    fun a b c d ↦ by ring
  rw [hsplit, ← Finset.sum_sub_distrib, cardIncreZero_eq]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [sum_elim_localDer]; ring

/-- Incremental difference for setting `p i` to `1` (`true`) in `maxCoverProbObj`, decomposed into
covering and cardinality increments. -/
theorem maxCoverIncreOne_eq {ι α : Type*} [Fintype ι] [Fintype α]
    [DecidableEq ι] [DecidableEq α]
    (S : ι → Finset α) (W : α → ℝ) (k : ℕ) (β : ℝ) (i : ι) (p : ι → ℝ) :
    maxCoverProbObj S W k β (localDer i true p) - maxCoverProbObj S W k β p =
      (∑ j : α, W j *
        (coverProbObj (maxCoverGraph S) (Sum.inr j)
            (localDer (Sum.inl i) true (Sum.elim p (fun _ ↦ 0))) -
          coverProbObj (maxCoverGraph S) (Sum.inr j) (Sum.elim p (fun _ ↦ 0)))) +
      β * ∑ t ∈ (Finset.range (Fintype.card ι + 1)).filter (· ∉ ({k} : Finset ℕ)),
        ((if 1 ≤ t then
            ProbabilityTheory.poissonBinomialElemPoly (t - 1) (fun u : {u : ι // u ≠ i} ↦ p u)
          else 0) -
          ProbabilityTheory.poissonBinomialElemPoly t p) *
          ((({k} : Finset ℕ).image (fun m ↦ Nat.dist t m)).min'
            ((Finset.singleton_nonempty k).image _) : ℝ) := by
  rw [maxCoverProbObj_def, maxCoverProbObj_def]
  have hsplit : ∀ a b c d : ℝ, (a + β * b) - (c + β * d) = (a - c) + β * (b - d) :=
    fun a b c d ↦ by ring
  rw [hsplit, ← Finset.sum_sub_distrib, cardIncreOne_eq]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [sum_elim_localDer]; ring

/-- Non-degenerate intended-domain witness for maximum coverage (`3` sets over `4` weighted items,
`k = 2`), verifying joint satisfiability of `maxCoverProbObj_min_eq_feasible_min`. -/
theorem maxCover_nondegenerate_witness :
    ∃ (S : Fin 3 → Finset (Fin 4)) (W : Fin 4 → ℝ) (β : ℝ),
      (∀ j, 0 ≤ W j) ∧
      (∀ X ∈ facilityLocationFeasible (Fin 3) 2, maxCoverUncoveredObj S W X < β) ∧
      IsLeast
        (maxCoverProbObj S W 2 β '' {p | ∀ i, p i ∈ Set.Icc 0 1})
        (sInf (maxCoverUncoveredObj S W '' facilityLocationFeasible (Fin 3) 2)) := by
  let S : Fin 3 → Finset (Fin 4) := fun i ↦ match i with
    | 0 => {0, 1}
    | 1 => {1, 2}
    | 2 => {2, 3}
  let W : Fin 4 → ℝ := fun j ↦ match j with
    | 0 => 3
    | 1 => 1
    | 2 => 4
    | 3 => 2
  have hW : ∀ j, 0 ≤ W j := fun j ↦ by fin_cases j <;> simp [W]
  have hbound : ∀ X ∈ facilityLocationFeasible (Fin 3) 2, maxCoverUncoveredObj S W X < 20 := by
    intro X _
    rw [maxCoverUncoveredObj_eq_total_sub_covered]
    have hcov_nonneg : 0 ≤ ∑ j ∈ coveredItems S X, W j :=
      Finset.sum_nonneg fun j _ ↦ hW j
    have htot : (∑ j : Fin 4, W j) = 10 := by
      simp [Fin.sum_univ_four, W]; norm_num
    linarith
  exact ⟨S, W, 20, hW, hbound,
    (maxCoverProbObj_min_eq_feasible_min S hW (by decide) hbound).1⟩

end MaxCoverage

end Papers.arxiv_2405_08424
