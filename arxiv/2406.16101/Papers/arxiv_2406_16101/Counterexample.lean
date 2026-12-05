module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zejun Huang and Zhenhua Lyu, "Extremal
   digraphs containing at most $t$ paths of length 2 with the same endpoints", arXiv:2406.16101
   (v1), https://arxiv.org/abs/2406.16101v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv-2406.16101/README.md.
-/

public import Papers.arxiv_2406_16101.Defs

/-!
# Upper Bound at Order $t + 6$ and Counterexamples to the Small-Order Lower Bound

This module establishes a sharp missing-arc lower bound for loopless $P_{t+1, 2}$-free digraphs of
order $n = t + 6$ and uses it to refute the literal parameter range $n \ge t + 6$ stated in Lemma 3
(`\label{lemma03}`) of Zejun Huang and Zhenhua Lyu, *Extremal digraphs containing at most $t$ paths
of length 2 with the same endpoints* (`arXiv:2406.16101v1`), for every integer $t \ge 7$ (with
smallest witness $t = 7, n = 13$):

1. **Boundary evaluations at $n = t + 6$**:
   `turanBoundG_add_six` and `phiBound_add_six` evaluate $g(t + 6, t) = \phi(t + 6, t) =
   t^2 + 9t + 10$, so any loopless order-$(t + 6)$ digraph with $\ge \phi(t + 6, t)$ arcs omits at
   most $2t + 20$ arcs (`mul_pred_sub_phiBound_add_six`).
2. **Vertex non-degrees and pairwise missing-arc bounds**:
   `outNonDegree`, `inNonDegree`, and `missingArcCount` measure missing outgoing/incoming arcs per
   vertex and globally. In any loopless $P_{t+1, 2}$-free digraph $D$ of order $t + 6$, distinct
   $u \ne v$ satisfy $o(u) + i(v) \ge 4$ when $(u, v) \in A(D)$
   (`four_le_outNonDegree_add_inNonDegree_of_adj`) and $o(u) + i(v) \ge 6$ when $(u, v) \notin A(D)$
   (`six_le_outNonDegree_add_inNonDegree_of_not_adj`).
3. **General $n = t + 6$ upper bound and refutation for all $t \ge 7$**:
   Double-counting missing arcs across vertices of non-degree $0$, $1$, $2$, $3$, and $\ge 4$ shows
   $3 \, m(D) \ge 8(t + 6)$ (`eight_mul_le_three_mul_missingArcCount_of_card_eq_add_six`), whence
   $3 \, |A(D)| \le (t + 6)(3t + 7)$ (`three_mul_arcCount_le_of_card_eq_add_six`).
   For $t \ge 7$, $(t + 6)(3t + 7) < 3 \, \phi(t + 6, t)$, yielding
   $\mathrm{ex}_{\to}(t + 6, P_{t+1, 2}) < \phi(t + 6, t)$ (`extremalNumber_add_six_lt_phiBound`).
   At $(t, n) = (7, 13)$, $42 \le \mathrm{ex}_{\to}(13, P_{8, 2}) \le 121 < 122 = \phi(13, 7)$
   (`extremalNumber_thirteen_multiTwoPath_eight_le`, `phiBound_thirteen_seven`,
   `not_phiBound_thirteen_seven_le_extremalNumber`).

## Main declarations

- `Papers.arxiv_2406_16101.turanBoundG_add_six`, `Papers.arxiv_2406_16101.phiBound_add_six`,
  `Papers.arxiv_2406_16101.mul_pred_sub_phiBound_add_six`,
  `Papers.arxiv_2406_16101.phiBound_thirteen_seven`
- `Papers.arxiv_2406_16101.outNonDegree`, `Papers.arxiv_2406_16101.inNonDegree`,
  `Papers.arxiv_2406_16101.missingArcCount`,
  `Papers.arxiv_2406_16101.sum_outNonDegree_eq_missingArcCount`,
  `Papers.arxiv_2406_16101.sum_inNonDegree_eq_missingArcCount`
- `Papers.arxiv_2406_16101.four_le_outNonDegree_add_inNonDegree_of_adj`,
  `Papers.arxiv_2406_16101.six_le_outNonDegree_add_inNonDegree_of_not_adj`,
  `Papers.arxiv_2406_16101.four_le_outNonDegree_add_inNonDegree_of_ne`
- `Papers.arxiv_2406_16101.eight_mul_le_three_mul_missingArcCount_of_card_eq_add_six`,
  `Papers.arxiv_2406_16101.two_mul_add_twenty_lt_missingArcCount_of_card_eq_add_six`,
  `Papers.arxiv_2406_16101.three_mul_arcCount_le_of_card_eq_add_six`,
  `Papers.arxiv_2406_16101.arcCount_lt_phiBound_of_card_eq_add_six`,
  `Papers.arxiv_2406_16101.extremalNumber_add_six_le`
- `Papers.arxiv_2406_16101.extremalNumber_add_six_lt_phiBound`,
  `Papers.arxiv_2406_16101.not_phiBound_le_extremalNumber_add_six`,
  `Papers.arxiv_2406_16101.extremalNumber_thirteen_multiTwoPath_eight_le`,
  `Papers.arxiv_2406_16101.forty_two_le_extremalNumber_thirteen_multiTwoPath_eight`,
  `Papers.arxiv_2406_16101.extremalNumber_thirteen_multiTwoPath_eight_lt_phiBound`,
  `Papers.arxiv_2406_16101.not_phiBound_thirteen_seven_le_extremalNumber`,
  `Papers.arxiv_2406_16101.not_forall_phiBound_le_extremalNumber_of_add_six_le`

## Source correspondence

- `pk20240623.tex` (`arXiv:2406.16101v1`):
  - Section 2, Lemma 3 (`\label{lemma03}`, Eq. (2.2) `\label{equ666}`, lines 186–225):
    counterexample analysis for the boundary order $n = t + 6$ ($t \ge 7$) and concrete witness
    $(t, n) = (7, 13)$ (see `Papers/arxiv_2406_16101/README.md` for details).
-/

@[expose] public section

open Digraph Finset

namespace Papers.arxiv_2406_16101

/-! ### Section 1: Evaluations of `turanBoundG` and `phiBound` at Order `t + 6` -/

section BoundaryArithmetic

/-- At order `n = t + 6`, `turanBoundG (t + 6) t` evaluates to `t ^ 2 + 9 * t + 10`. -/
theorem turanBoundG_add_six (t : ℕ) : turanBoundG (t + 6) t = t ^ 2 + 9 * t + 10 := by
  rw [turanBoundG_def]
  have h1 : (t + 6 + t + 1) / 2 = t + 3 := by omega
  have h2 : (t + 6 - t) / 2 = 3 := by omega
  rw [h1, h2]; ring

/-- At order `n = t + 6`, `(n - t) / 2 = 3` is odd, so `phiBound (t + 6) t = t ^ 2 + 9 * t + 10`. -/
theorem phiBound_add_six (t : ℕ) : phiBound (t + 6) t = t ^ 2 + 9 * t + 10 := by
  have hmod : ((t + 6 - t) / 2) % 2 = 1 := by omega
  rw [phiBound_of_mod_eq_one hmod, turanBoundG_add_six]

/-- Additive decomposition `(t + 6) * (t + 5) = phiBound (t + 6) t + (2 * t + 20)`. -/
theorem phiBound_add_six_add_two_mul_add_twenty (t : ℕ) :
    phiBound (t + 6) t + (2 * t + 20) = (t + 6) * (t + 5) := by
  rw [phiBound_add_six]; ring

/-- At order `n = t + 6`, `(t + 6) * (t + 5) - phiBound (t + 6) t = 2 * t + 20`. -/
theorem mul_pred_sub_phiBound_add_six (t : ℕ) :
    (t + 6) * (t + 5) - phiBound (t + 6) t = 2 * t + 20 := by
  have h := phiBound_add_six_add_two_mul_add_twenty t; omega

/-- Concrete evaluation `phiBound 13 7 = 122` at `(t, n) = (7, 13)`. -/
theorem phiBound_thirteen_seven : phiBound 13 7 = 122 := by
  have h := phiBound_add_six 7; norm_num at h; exact h

end BoundaryArithmetic

/-! ### Section 2: Vertex Non-Degrees and Missing-Arc Count -/

section NonDegreeInvariants

variable {V : Type*} [Fintype V]

/-- The out-non-degree `(|V| - 1) - d^+(u)` of a vertex `u` in a finite digraph `D`, counting
vertices `w ≠ u` with `¬ D.Adj u w` when `D` is loopless. -/
noncomputable def outNonDegree (D : Digraph V) (u : V) : ℕ :=
  (Fintype.card V - 1) - D.outDegree u

/-- Definitional unfolding of `Digraph.TwoPathTuran.outNonDegree`. -/
lemma outNonDegree_def (D : Digraph V) (u : V) :
    outNonDegree D u = (Fintype.card V - 1) - D.outDegree u := rfl

/-- The in-non-degree `(|V| - 1) - d^-(u)` of a vertex `u` in a finite digraph `D`, counting
vertices `w ≠ u` with `¬ D.Adj w u` when `D` is loopless. -/
noncomputable def inNonDegree (D : Digraph V) (u : V) : ℕ :=
  (Fintype.card V - 1) - D.inDegree u

/-- Definitional unfolding of `Digraph.TwoPathTuran.inNonDegree`. -/
lemma inNonDegree_def (D : Digraph V) (u : V) :
    inNonDegree D u = (Fintype.card V - 1) - D.inDegree u := rfl

/-- The missing arc count `|V| * (|V| - 1) - |A(D)|` of a finite digraph `D` relative to the
complete loopless digraph on `V`. -/
noncomputable def missingArcCount (D : Digraph V) : ℕ :=
  Fintype.card V * (Fintype.card V - 1) - D.arcCount

/-- Definitional unfolding of `Digraph.TwoPathTuran.missingArcCount`. -/
lemma missingArcCount_def (D : Digraph V) :
    missingArcCount D = Fintype.card V * (Fintype.card V - 1) - D.arcCount := rfl

@[simp, grind =] theorem outNonDegree_reverse (D : Digraph V) (u : V) :
    outNonDegree D.reverse u = inNonDegree D u := by
  rw [outNonDegree_def, inNonDegree_def, outDegree_reverse]

@[simp, grind =] theorem inNonDegree_reverse (D : Digraph V) (u : V) :
    inNonDegree D.reverse u = outNonDegree D u := by
  rw [inNonDegree_def, outNonDegree_def, inDegree_reverse]

@[simp, grind =] theorem missingArcCount_reverse (D : Digraph V) :
    missingArcCount D.reverse = missingArcCount D := by
  rw [missingArcCount_def, missingArcCount_def, arcCount_reverse]

/-- In a finite loopless digraph `D`, `D.outDegree u + outNonDegree D u = Fintype.card V - 1`. -/
theorem outDegree_add_outNonDegree_of_isLoopless {D : Digraph V} (hD : D.IsLoopless) (u : V) :
    D.outDegree u + outNonDegree D u = Fintype.card V - 1 := by
  have h := outDegree_le_card_sub_one_of_isLoopless hD u
  rw [outNonDegree_def]; omega

/-- In a finite loopless digraph `D`, `D.inDegree u + inNonDegree D u = Fintype.card V - 1`. -/
theorem inDegree_add_inNonDegree_of_isLoopless {D : Digraph V} (hD : D.IsLoopless) (u : V) :
    D.inDegree u + inNonDegree D u = Fintype.card V - 1 := by
  simpa only [outDegree_reverse, outNonDegree_reverse] using
    outDegree_add_outNonDegree_of_isLoopless (isLoopless_reverse_iff.mpr hD) u

/-- In a finite loopless digraph `D`,
`D.arcCount + missingArcCount D = Fintype.card V * (Fintype.card V - 1)`. -/
theorem arcCount_add_missingArcCount_of_isLoopless {D : Digraph V} (hD : D.IsLoopless) :
    D.arcCount + missingArcCount D = Fintype.card V * (Fintype.card V - 1) := by
  have h := hD.arcCount_le_mul_pred
  rw [missingArcCount_def]; omega

/-- In a finite loopless digraph `D`, `∑ u : V, outNonDegree D u = missingArcCount D`. -/
theorem sum_outNonDegree_eq_missingArcCount {D : Digraph V} (hD : D.IsLoopless) :
    ∑ u : V, outNonDegree D u = missingArcCount D := by
  have hsum : ∑ u : V, (D.outDegree u + outNonDegree D u) =
      Fintype.card V * (Fintype.card V - 1) := by
    simp_rw [outDegree_add_outNonDegree_of_isLoopless hD]; simp
  rw [Finset.sum_add_distrib, D.sum_outDegree_eq_arcCount] at hsum
  have harc := arcCount_add_missingArcCount_of_isLoopless hD; omega

/-- In a finite loopless digraph `D`, `∑ u : V, inNonDegree D u = missingArcCount D`. -/
theorem sum_inNonDegree_eq_missingArcCount {D : Digraph V} (hD : D.IsLoopless) :
    ∑ u : V, inNonDegree D u = missingArcCount D := by
  simpa only [outNonDegree_reverse, missingArcCount_reverse] using
    sum_outNonDegree_eq_missingArcCount (isLoopless_reverse_iff.mpr hD)

/-- In a finite loopless digraph `D`, `outNonDegree D u` equals the cardinality of
`(Finset.univ \ outNeighborFinset D u) \ {u}`. -/
theorem card_sdiff_outNeighborFinset_sdiff_singleton [DecidableEq V] {D : Digraph V}
    (hD : D.IsLoopless) (u : V) :
    #((Finset.univ \ outNeighborFinset D u) \ {u}) = outNonDegree D u := by
  rw [Finset.sdiff_singleton_eq_erase,
    Finset.card_erase_of_mem (mem_compl_outNeighborFinset_of_isLoopless hD u),
    card_outNeighborFinset_compl, outNonDegree_def]
  omega

/-- In a finite loopless digraph `D`, `inNonDegree D v` equals the cardinality of
`(Finset.univ \ inNeighborFinset D v) \ {v}`. -/
theorem card_sdiff_inNeighborFinset_sdiff_singleton [DecidableEq V] {D : Digraph V}
    (hD : D.IsLoopless) (v : V) :
    #((Finset.univ \ inNeighborFinset D v) \ {v}) = inNonDegree D v := by
  simpa only [outNeighborFinset_reverse, outNonDegree_reverse] using
    card_sdiff_outNeighborFinset_sdiff_singleton (isLoopless_reverse_iff.mpr hD) v

end NonDegreeInvariants

/-! ### Section 3: Pairwise Non-Degree Sum Lower Bounds in $P_{t+1, 2}$-Free Digraphs -/

section PairwiseNonDegreeBounds

variable {V : Type*} [Fintype V]

private lemma card_le_add_nonNeighbor_sdiff [DecidableEq V] {D : Digraph V} (hD : D.IsLoopless)
    {t : ℕ} (hfree : (multiTwoPath (t + 1)).IsFree D) {u v : V} (hne : u ≠ v) :
    Fintype.card V ≤ t + 2 +
      #(((Finset.univ \ outNeighborFinset D u) \ {u}) \ {v}) +
      #(((Finset.univ \ inNeighborFinset D v) \ {v}) \ {u}) := by
  let R : Finset V := Finset.univ \ {u, v}
  let O' : Finset V := ((Finset.univ \ outNeighborFinset D u) \ {u}) \ {v}
  let I' : Finset V := ((Finset.univ \ inNeighborFinset D v) \ {v}) \ {u}
  let M : Finset V := R ∩ (outNeighborFinset D u ∩ inNeighborFinset D v)
  have hcover : R ⊆ M ∪ (O' ∪ I') := fun w hw ↦ by
    have hw_ne : w ≠ u ∧ w ≠ v := by simpa [R] using hw
    by_cases huw : w ∈ outNeighborFinset D u
    · by_cases hwv : w ∈ inNeighborFinset D v
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hw, Finset.mem_inter.mpr ⟨huw, hwv⟩⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_union_right _ (by simp [I', hwv, hw_ne.1, hw_ne.2]))
    · exact Finset.mem_union_right _
        (Finset.mem_union_left _ (by simp [O', huw, hw_ne.1, hw_ne.2]))
  have hM_le : #M ≤ t := by
    have hsub : (M : Set V) ⊆ D.commonTwoStepSet u v := fun w hw ↦ by
      have hw' := Finset.mem_inter.mp (Finset.mem_inter.mp hw).2
      exact mem_commonTwoStepSet_iff.mpr
        ⟨mem_outNeighborFinset_iff.mp hw'.1, mem_inNeighborFinset_iff.mp hw'.2⟩
    have hlt := (isFree_multiTwoPath_iff hD).mp hfree u v hne
    have hnc : #M ≤ (D.commonTwoStepSet u v).ncard := by
      rw [← Set.ncard_coe_finset]; exact Set.ncard_le_ncard hsub (Set.toFinite _)
    omega
  have hR_card : #R + 2 = Fintype.card V := by
    have hadd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ ({u, v} : Finset V))
    rwa [Finset.card_pair hne, Finset.card_univ] at hadd
  have hR_le : #R ≤ #M + (#O' + #I') :=
    (Finset.card_le_card hcover).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _))
  change Fintype.card V ≤ t + 2 + #O' + #I'; omega

/-- In a finite loopless `multiTwoPath (t + 1)`-free digraph `D` of order `t + 6`, every directed
arc `D.Adj u v` satisfies `4 ≤ outNonDegree D u + inNonDegree D v`. -/
theorem four_le_outNonDegree_add_inNonDegree_of_adj {D : Digraph V} (hD : D.IsLoopless) {t : ℕ}
    (hfree : (multiTwoPath (t + 1)).IsFree D) (hc : Fintype.card V = t + 6) {u v : V}
    (huv : D.Adj u v) :
    4 ≤ outNonDegree D u + inNonDegree D v := by
  classical
  have hbase := card_le_add_nonNeighbor_sdiff hD hfree (hD.ne_of_adj huv)
  have hO : #(((Finset.univ \ outNeighborFinset D u) \ {u}) \ {v}) ≤ outNonDegree D u :=
    (Finset.card_le_card sdiff_subset).trans_eq (card_sdiff_outNeighborFinset_sdiff_singleton hD u)
  have hI : #(((Finset.univ \ inNeighborFinset D v) \ {v}) \ {u}) ≤ inNonDegree D v :=
    (Finset.card_le_card sdiff_subset).trans_eq (card_sdiff_inNeighborFinset_sdiff_singleton hD v)
  omega

/-- In a finite loopless `multiTwoPath (t + 1)`-free digraph `D` of order `t + 6`, every missing
ordered pair `u ≠ v` with `¬ D.Adj u v` satisfies `6 ≤ outNonDegree D u + inNonDegree D v`. -/
theorem six_le_outNonDegree_add_inNonDegree_of_not_adj {D : Digraph V} (hD : D.IsLoopless) {t : ℕ}
    (hfree : (multiTwoPath (t + 1)).IsFree D) (hc : Fintype.card V = t + 6) {u v : V}
    (hne : u ≠ v) (huv : ¬ D.Adj u v) :
    6 ≤ outNonDegree D u + inNonDegree D v := by
  classical
  have hbase := card_le_add_nonNeighbor_sdiff hD hfree hne
  have hv_mem : v ∈ (Finset.univ \ outNeighborFinset D u) \ {u} := by simp [huv, hne.symm]
  have hu_mem : u ∈ (Finset.univ \ inNeighborFinset D v) \ {v} := by simp [huv, hne]
  have hO : #(((Finset.univ \ outNeighborFinset D u) \ {u}) \ {v}) + 1 = outNonDegree D u := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr hv_mem)
    rwa [Finset.card_singleton, card_sdiff_outNeighborFinset_sdiff_singleton hD u] at h
  have hI : #(((Finset.univ \ inNeighborFinset D v) \ {v}) \ {u}) + 1 = inNonDegree D v := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr hu_mem)
    rwa [Finset.card_singleton, card_sdiff_inNeighborFinset_sdiff_singleton hD v] at h
  omega

/-- In a finite loopless `multiTwoPath (t + 1)`-free digraph `D` of order `t + 6`, any distinct
vertices `u ≠ v` satisfy `4 ≤ outNonDegree D u + inNonDegree D v`. -/
theorem four_le_outNonDegree_add_inNonDegree_of_ne {D : Digraph V} (hD : D.IsLoopless) {t : ℕ}
    (hfree : (multiTwoPath (t + 1)).IsFree D) (hc : Fintype.card V = t + 6) {u v : V}
    (hne : u ≠ v) :
    4 ≤ outNonDegree D u + inNonDegree D v := by
  by_cases huv : D.Adj u v
  · exact four_le_outNonDegree_add_inNonDegree_of_adj hD hfree hc huv
  · have h6 := six_le_outNonDegree_add_inNonDegree_of_not_adj hD hfree hc hne huv; omega

end PairwiseNonDegreeBounds

/-! ### Section 4: Missing-Arc Double Counting at Order `t + 6` and Counterexample Theorems -/

section CounterexampleProof

variable {V : Type*} [Fintype V]

private lemma missingArcCount_ge_of_outNonDegree_eq_zero {D : Digraph V} (hD : D.IsLoopless)
    {t : ℕ} (hfree : (multiTwoPath (t + 1)).IsFree D) (hc : Fintype.card V = t + 6) {u₀ : V}
    (hu₀ : outNonDegree D u₀ = 0) :
    4 * t + 20 ≤ missingArcCount D := by
  classical
  have hcard : #(Finset.univ \ ({u₀} : Finset V)) = t + 5 := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ ({u₀} : Finset V))
    rw [Finset.card_singleton, Finset.card_univ, hc] at h; omega
  have hterm : ∀ v ∈ Finset.univ \ ({u₀} : Finset V), 4 ≤ inNonDegree D v := fun v hv ↦ by
    have hne : u₀ ≠ v := fun heq ↦ by subst heq; simp at hv
    have h4 := four_le_outNonDegree_add_inNonDegree_of_ne hD hfree hc hne; omega
  have hsub : ∑ v ∈ Finset.univ \ ({u₀} : Finset V), inNonDegree D v ≤
      ∑ v : V, inNonDegree D v := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
  have hlo : (t + 5) * 4 ≤ ∑ v ∈ Finset.univ \ ({u₀} : Finset V), inNonDegree D v :=
    (by simp [hcard] : (t + 5) * 4 = ∑ _v ∈ Finset.univ \ ({u₀} : Finset V), 4).trans_le
      (Finset.sum_le_sum hterm)
  rw [sum_inNonDegree_eq_missingArcCount hD] at hsub; omega

private lemma missingArcCount_ge_of_outNonDegree_eq_one {D : Digraph V} (hD : D.IsLoopless)
    {t : ℕ} (hfree : (multiTwoPath (t + 1)).IsFree D) (hc : Fintype.card V = t + 6) {u₀ : V}
    (hu₀ : outNonDegree D u₀ = 1) :
    3 * t + 17 ≤ missingArcCount D := by
  classical
  let O : Finset V := (Finset.univ \ outNeighborFinset D u₀) \ {u₀}
  have hO_card : #O = 1 := by rw [card_sdiff_outNeighborFinset_sdiff_singleton hD u₀, hu₀]
  obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (by omega : 0 < #O)
  have hv₀' : ¬ D.Adj u₀ v₀ ∧ u₀ ≠ v₀ := by
    have hm : ¬ D.Adj u₀ v₀ ∧ v₀ ≠ u₀ := by simpa [O] using hv₀
    exact ⟨hm.1, hm.2.symm⟩
  have hiv₀ : 5 ≤ inNonDegree D v₀ := by
    have h6 := six_le_outNonDegree_add_inNonDegree_of_not_adj hD hfree hc hv₀'.2 hv₀'.1; omega
  let R : Finset V := Finset.univ \ {u₀, v₀}
  have hR_card : #R = t + 4 := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ ({u₀, v₀} : Finset V))
    rw [Finset.card_pair hv₀'.2, Finset.card_univ, hc] at h
    change #R + 2 = t + 6 at h; omega
  have hterm : ∀ v ∈ R, 3 ≤ inNonDegree D v := fun v hv ↦ by
    have hne : u₀ ≠ v := fun heq ↦ by subst heq; simp [R] at hv
    have h4 := four_le_outNonDegree_add_inNonDegree_of_ne hD hfree hc hne; omega
  have hsum_ins : inNonDegree D v₀ + ∑ v ∈ R, inNonDegree D v ≤ missingArcCount D := by
    rw [← Finset.sum_insert (by simp [R] : v₀ ∉ R), ← sum_inNonDegree_eq_missingArcCount hD]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
  have hR_sum : (t + 4) * 3 ≤ ∑ v ∈ R, inNonDegree D v :=
    (by simp [hR_card] : (t + 4) * 3 = ∑ _v ∈ R, 3).trans_le (Finset.sum_le_sum hterm)
  omega

private def degEqFinset (f : V → ℕ) (k : ℕ) : Finset V := Finset.univ.filter fun u ↦ f u = k
private def degGeFourFinset (f : V → ℕ) : Finset V := Finset.univ.filter fun u ↦ 4 ≤ f u

private lemma partition_of_two_le {f : V → ℕ} (hf : ∀ u : V, 2 ≤ f u) :
    #(degEqFinset f 2) + #(degEqFinset f 3) + #(degGeFourFinset f) = Fintype.card V ∧
      2 * #(degEqFinset f 2) + 3 * #(degEqFinset f 3) + ∑ u ∈ degGeFourFinset f, f u =
        ∑ u : V, f u := by
  classical
  let S₂ := degEqFinset f 2; let S₃ := degEqFinset f 3; let S₄ := degGeFourFinset f
  have hd23 : Disjoint S₂ S₃ := Finset.disjoint_filter.mpr fun _ _ h2 h3 ↦ by
    change f _ = 2 at h2; change f _ = 3 at h3; omega
  have hd234 : Disjoint (S₂ ∪ S₃) S₄ := Finset.disjoint_union_left.mpr
    ⟨Finset.disjoint_filter.mpr fun _ _ h2 h4 ↦ by
        change f _ = 2 at h2; change 4 ≤ f _ at h4; omega,
      Finset.disjoint_filter.mpr fun _ _ h3 h4 ↦ by
        change f _ = 3 at h3; change 4 ≤ f _ at h4; omega⟩
  have huniv : (S₂ ∪ S₃) ∪ S₄ = Finset.univ := by
    ext u; simp [S₂, S₃, S₄, degEqFinset, degGeFourFinset]; have h2 := hf u; omega
  have hcard : #S₂ + #S₃ + #S₄ = Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hd23, ← Finset.card_union_of_disjoint hd234, huniv,
      Finset.card_univ]
  have hsum2 : ∑ u ∈ S₂, f u = 2 * #S₂ :=
    (Finset.sum_congr rfl fun u hu ↦ by simpa [S₂, degEqFinset] using hu).trans
      (by rw [Finset.sum_const, smul_eq_mul, mul_comm])
  have hsum3 : ∑ u ∈ S₃, f u = 3 * #S₃ :=
    (Finset.sum_congr rfl fun u hu ↦ by simpa [S₃, degEqFinset] using hu).trans
      (by rw [Finset.sum_const, smul_eq_mul, mul_comm])
  exact ⟨hcard, by rw [← hsum2, ← hsum3, ← Finset.sum_union hd23, ← Finset.sum_union hd234,
    huniv]⟩

private lemma four_mul_card_le_missingArcCount_add {D : Digraph V} (hD : D.IsLoopless)
    (ho2 : ∀ u : V, 2 ≤ outNonDegree D u) :
    4 * Fintype.card V ≤
      missingArcCount D + 2 * #(degEqFinset (outNonDegree D) 2) +
        #(degEqFinset (outNonDegree D) 3) := by
  classical
  obtain ⟨hcard, hsum⟩ := partition_of_two_le ho2
  rw [sum_outNonDegree_eq_missingArcCount hD] at hsum
  have hge4 : 4 * #(degGeFourFinset (outNonDegree D)) ≤
      ∑ u ∈ degGeFourFinset (outNonDegree D), outNonDegree D u := by
    have h4 : 4 * #(degGeFourFinset (outNonDegree D)) =
        ∑ _u ∈ degGeFourFinset (outNonDegree D), 4 := by
      rw [Finset.sum_const, smul_eq_mul, mul_comm]
    exact h4.trans_le (Finset.sum_le_sum fun u hu ↦ (Finset.mem_filter.mp hu).2)
  change #(degEqFinset (outNonDegree D) 2) + #(degEqFinset (outNonDegree D) 3) +
    #(degGeFourFinset (outNonDegree D)) = Fintype.card V at hcard; omega

private lemma two_mul_degEq_add_le_missingArcCount {D : Digraph V} (hD : D.IsLoopless) {t : ℕ}
    (hfree : (multiTwoPath (t + 1)).IsFree D) (hc : Fintype.card V = t + 6)
    (hi2 : ∀ v : V, 2 ≤ inNonDegree D v) :
    2 * #(degEqFinset (outNonDegree D) 2) + 2 * #(degEqFinset (inNonDegree D) 2) +
        3 * #(degEqFinset (inNonDegree D) 3) ≤ missingArcCount D := by
  classical
  let A₂ := degEqFinset (outNonDegree D) 2
  let B₄ := degGeFourFinset (inNonDegree D)
  let ind : V → V → ℕ := fun u v ↦ if u ≠ v ∧ ¬ D.Adj u v then 1 else 0
  have hrow : ∀ u ∈ A₂, ∑ v ∈ B₄, ind u v = 2 := by
    intro u hu
    have hu_deg : outNonDegree D u = 2 := (Finset.mem_filter.mp hu).2
    have hfilt : B₄.filter (fun v ↦ u ≠ v ∧ ¬ D.Adj u v) =
        (Finset.univ \ outNeighborFinset D u) \ {u} := by
      ext v
      simp only [B₄, degGeFourFinset, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_sdiff, mem_outNeighborFinset_iff, Finset.mem_singleton]
      refine ⟨fun ⟨_, hne, huv⟩ ↦ ⟨huv, hne.symm⟩, fun ⟨huv, hvne⟩ ↦ ?_⟩
      have hne' : u ≠ v := fun h ↦ hvne h.symm
      have h6 := six_le_outNonDegree_add_inNonDegree_of_not_adj hD hfree hc hne' huv
      exact ⟨by omega, hne', huv⟩
    calc
      ∑ v ∈ B₄, ind u v = #(B₄.filter fun v ↦ u ≠ v ∧ ¬ D.Adj u v) := by
        rw [Finset.card_filter]
      _ = #((Finset.univ \ outNeighborFinset D u) \ {u}) := by rw [hfilt]
      _ = 2 := by rw [card_sdiff_outNeighborFinset_sdiff_singleton hD u, hu_deg]
  have hcol : ∀ v ∈ B₄, ∑ u ∈ A₂, ind u v ≤ inNonDegree D v := by
    intro v _
    have hsub : A₂.filter (fun u ↦ u ≠ v ∧ ¬ D.Adj u v) ⊆
        (Finset.univ \ inNeighborFinset D v) \ {v} := fun u hu ↦ by
      obtain ⟨_, hne, huv⟩ := Finset.mem_filter.mp hu; simp [huv, hne]
    calc
      ∑ u ∈ A₂, ind u v = #(A₂.filter fun u ↦ u ≠ v ∧ ¬ D.Adj u v) := by
        rw [Finset.card_filter]
      _ ≤ #((Finset.univ \ inNeighborFinset D v) \ {v}) := Finset.card_le_card hsub
      _ = inNonDegree D v := card_sdiff_inNeighborFinset_sdiff_singleton hD v
  have hdouble : 2 * #A₂ ≤ ∑ v ∈ B₄, inNonDegree D v := by
    calc
      2 * #A₂ = ∑ _u ∈ A₂, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ = ∑ u ∈ A₂, ∑ v ∈ B₄, ind u v := (Finset.sum_congr rfl hrow).symm
      _ = ∑ v ∈ B₄, ∑ u ∈ A₂, ind u v := Finset.sum_comm
      _ ≤ ∑ v ∈ B₄, inNonDegree D v := Finset.sum_le_sum hcol
  obtain ⟨-, hsum_in⟩ := partition_of_two_le hi2
  rw [sum_inNonDegree_eq_missingArcCount hD] at hsum_in
  change 2 * #(degEqFinset (outNonDegree D) 2) ≤ ∑ v ∈ B₄, inNonDegree D v at hdouble
  change 2 * #(degEqFinset (inNonDegree D) 2) + 3 * #(degEqFinset (inNonDegree D) 3) +
    ∑ u ∈ B₄, inNonDegree D u = missingArcCount D at hsum_in
  omega

/-- **Missing-arc lower bound at order `t + 6`**: in any finite loopless
`multiTwoPath (t + 1)`-free digraph `D` with `Fintype.card V = t + 6`,
`8 * (t + 6) ≤ 3 * missingArcCount D`. -/
theorem eight_mul_le_three_mul_missingArcCount_of_card_eq_add_six {D : Digraph V}
    (hD : D.IsLoopless) {t : ℕ} (hfree : (multiTwoPath (t + 1)).IsFree D)
    (hc : Fintype.card V = t + 6) :
    8 * (t + 6) ≤ 3 * missingArcCount D := by
  by_cases ho0 : ∃ u₀ : V, outNonDegree D u₀ = 0
  · obtain ⟨u₀, hu₀⟩ := ho0
    have h := missingArcCount_ge_of_outNonDegree_eq_zero hD hfree hc hu₀; omega
  · by_cases ho1 : ∃ u₀ : V, outNonDegree D u₀ = 1
    · obtain ⟨u₀, hu₀⟩ := ho1
      have h := missingArcCount_ge_of_outNonDegree_eq_one hD hfree hc hu₀; omega
    · by_cases hi0 : ∃ v₀ : V, inNonDegree D v₀ = 0
      · obtain ⟨v₀, hv₀⟩ := hi0
        have h := missingArcCount_ge_of_outNonDegree_eq_zero (isLoopless_reverse_iff.mpr hD)
          (isFree_multiTwoPath_reverse_iff.mpr hfree) hc (by rwa [outNonDegree_reverse])
        rw [missingArcCount_reverse] at h; omega
      · by_cases hi1 : ∃ v₀ : V, inNonDegree D v₀ = 1
        · obtain ⟨v₀, hv₀⟩ := hi1
          have h := missingArcCount_ge_of_outNonDegree_eq_one (isLoopless_reverse_iff.mpr hD)
            (isFree_multiTwoPath_reverse_iff.mpr hfree) hc (by rwa [outNonDegree_reverse])
          rw [missingArcCount_reverse] at h; omega
        · push Not at ho0 ho1 hi0 hi1
          have ho2 : ∀ u : V, 2 ≤ outNonDegree D u := fun u ↦ by
            have := ho0 u; have := ho1 u; omega
          have hi2 : ∀ v : V, 2 ≤ inNonDegree D v := fun v ↦ by
            have := hi0 v; have := hi1 v; omega
          have hrev_out : outNonDegree D.reverse = inNonDegree D := funext (outNonDegree_reverse D)
          have hrev_in : inNonDegree D.reverse = outNonDegree D := funext (inNonDegree_reverse D)
          have hC := four_mul_card_le_missingArcCount_add hD ho2
          have hD' := four_mul_card_le_missingArcCount_add (isLoopless_reverse_iff.mpr hD)
            (fun u ↦ by rw [outNonDegree_reverse]; exact hi2 u)
          rw [missingArcCount_reverse, hrev_out] at hD'
          have hA := two_mul_degEq_add_le_missingArcCount hD hfree hc hi2
          have hB := two_mul_degEq_add_le_missingArcCount (isLoopless_reverse_iff.mpr hD)
            (isFree_multiTwoPath_reverse_iff.mpr hfree) hc
            (fun v ↦ by rw [inNonDegree_reverse]; exact ho2 v)
          rw [missingArcCount_reverse, hrev_out, hrev_in] at hB
          rw [hc] at hC hD'; omega

/-- For `t ≥ 7`, every finite loopless `multiTwoPath (t + 1)`-free digraph `D` of order `t + 6`
has strictly more than `2 * t + 20` missing arcs (`2 * t + 20 < missingArcCount D`). -/
theorem two_mul_add_twenty_lt_missingArcCount_of_card_eq_add_six {D : Digraph V}
    (hD : D.IsLoopless) {t : ℕ} (ht : 7 ≤ t) (hfree : (multiTwoPath (t + 1)).IsFree D)
    (hc : Fintype.card V = t + 6) :
    2 * t + 20 < missingArcCount D := by
  have h := eight_mul_le_three_mul_missingArcCount_of_card_eq_add_six hD hfree hc; omega

/-- **Arc-count upper bound at order `t + 6`**: in any finite loopless `multiTwoPath (t + 1)`-free
digraph `D` with `Fintype.card V = t + 6`, `3 * D.arcCount ≤ (t + 6) * (3 * t + 7)`. -/
theorem three_mul_arcCount_le_of_card_eq_add_six {D : Digraph V} (hD : D.IsLoopless) {t : ℕ}
    (hfree : (multiTwoPath (t + 1)).IsFree D) (hc : Fintype.card V = t + 6) :
    3 * D.arcCount ≤ (t + 6) * (3 * t + 7) := by
  have hm := eight_mul_le_three_mul_missingArcCount_of_card_eq_add_six hD hfree hc
  have hadd := arcCount_add_missingArcCount_of_isLoopless hD
  rw [hc] at hadd
  have hsub : t + 6 - 1 = t + 5 := by omega
  rw [hsub] at hadd; nlinarith

/-- For `t ≥ 7`, every finite loopless `multiTwoPath (t + 1)`-free digraph `D` of order `t + 6`
satisfies `D.arcCount < phiBound (t + 6) t`. -/
theorem arcCount_lt_phiBound_of_card_eq_add_six {D : Digraph V} (hD : D.IsLoopless) {t : ℕ}
    (ht : 7 ≤ t) (hfree : (multiTwoPath (t + 1)).IsFree D) (hc : Fintype.card V = t + 6) :
    D.arcCount < phiBound (t + 6) t := by
  have hm := two_mul_add_twenty_lt_missingArcCount_of_card_eq_add_six hD ht hfree hc
  have hadd := arcCount_add_missingArcCount_of_isLoopless hD
  rw [hc] at hadd
  have hsub : t + 6 - 1 = t + 5 := by omega
  rw [hsub, ← phiBound_add_six_add_two_mul_add_twenty t] at hadd; omega

end CounterexampleProof

section ExtremalRefutation

/-- General upper bound
`extremalNumber (t + 6) (multiTwoPath (t + 1)) ≤ ((t + 6) * (3 * t + 7)) / 3`
(integer division) for every `t : ℕ`. -/
theorem extremalNumber_add_six_le (t : ℕ) :
    extremalNumber (t + 6) (multiTwoPath (t + 1)) ≤ ((t + 6) * (3 * t + 7)) / 3 := by
  rw [← Fintype.card_fin (t + 6), extremalNumber_le_iff]
  intro D hD hfree
  have h3 := three_mul_arcCount_le_of_card_eq_add_six hD hfree (Fintype.card_fin (t + 6))
  rw [Fintype.card_fin]
  exact Nat.le_div_iff_mul_le (by omega) |>.mpr (by linarith)

/-- **Infinite counterexample family at `n = t + 6`**: for every `t ≥ 7`,
`extremalNumber (t + 6) (multiTwoPath (t + 1)) < phiBound (t + 6) t`. -/
theorem extremalNumber_add_six_lt_phiBound {t : ℕ} (ht : 7 ≤ t) :
    extremalNumber (t + 6) (multiTwoPath (t + 1)) < phiBound (t + 6) t := by
  have hle := extremalNumber_add_six_le t
  rw [phiBound_add_six]
  have hgap : (t + 6) * (3 * t + 7) + 2 ≤ 3 * (t ^ 2 + 9 * t + 10) := by nlinarith
  omega

/-- Negated inequality form of the `n = t + 6` counterexample family: for every `t ≥ 7`,
`¬ (phiBound (t + 6) t ≤ extremalNumber (t + 6) (multiTwoPath (t + 1)))`. -/
theorem not_phiBound_le_extremalNumber_add_six {t : ℕ} (ht : 7 ≤ t) :
    ¬ phiBound (t + 6) t ≤ extremalNumber (t + 6) (multiTwoPath (t + 1)) :=
  (extremalNumber_add_six_lt_phiBound ht).not_ge

/-- Concrete upper bound `extremalNumber 13 (multiTwoPath 8) ≤ 121` at `(t, n) = (7, 13)`. -/
theorem extremalNumber_thirteen_multiTwoPath_eight_le :
    extremalNumber 13 (multiTwoPath 8) ≤ 121 := by
  have h := extremalNumber_add_six_le 7; norm_num at h; exact h

/-- Non-vacuity lower bound `42 ≤ extremalNumber 13 (multiTwoPath 8)` witnessed by the balanced
bipartite digraph `bipartiteHalfDigraph 13`. -/
theorem forty_two_le_extremalNumber_thirteen_multiTwoPath_eight :
    42 ≤ extremalNumber 13 (multiTwoPath 8) := by
  have hfree1 := isFree_multiTwoPath_one_bipartiteHalfDigraph 13
  have hcopy := containsCopy_multiTwoPath_multiTwoPath_iff.mpr (by omega : 1 ≤ 8)
  have hfree8 := isFree_iff.mpr fun hc ↦ isFree_iff.mp hfree1 (hcopy.trans hc)
  have hle := arcCount_le_extremalNumber (isOriented_bipartiteHalfDigraph 13).isLoopless hfree8
  rw [arcCount_bipartiteHalfDigraph, Fintype.card_fin] at hle
  norm_num at hle; exact hle

/-- Strict inequality `extremalNumber 13 (multiTwoPath 8) < phiBound 13 7` at `(t, n) = (7, 13)`. -/
theorem extremalNumber_thirteen_multiTwoPath_eight_lt_phiBound :
    extremalNumber 13 (multiTwoPath 8) < phiBound 13 7 :=
  extremalNumber_add_six_lt_phiBound (by omega : 7 ≤ 7)

/-- Concrete refutation `¬ (phiBound 13 7 ≤ extremalNumber 13 (multiTwoPath 8))` at
`(t, n) = (7, 13)`. -/
theorem not_phiBound_thirteen_seven_le_extremalNumber :
    ¬ phiBound 13 7 ≤ extremalNumber 13 (multiTwoPath 8) :=
  extremalNumber_thirteen_multiTwoPath_eight_lt_phiBound.not_ge

/-- Direct refutation of the literal universally quantified lower bound over `t ≥ 2` and
`n ≥ t + 6`: it is false that `phiBound n t ≤ extremalNumber n (multiTwoPath (t + 1))` holds for all
`t ≥ 2` and `n ≥ t + 6`. -/
theorem not_forall_phiBound_le_extremalNumber_of_add_six_le :
    ¬ ∀ t n : ℕ, 2 ≤ t → t + 6 ≤ n → phiBound n t ≤ extremalNumber n (multiTwoPath (t + 1)) :=
  fun hall ↦ not_phiBound_thirteen_seven_le_extremalNumber (hall 7 13 (by omega) (by omega))

end ExtremalRefutation

end Papers.arxiv_2406_16101
