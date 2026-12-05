module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Sokota, Dylan Sam, Christian
   Schroeder de Witt, Spencer Compton, Jakob Foerster, J. Zico Kolter, "Computing Low-Entropy
   Couplings for Large-Support Distributions", arXiv:2405.19540 (v1),
   https://arxiv.org/abs/2405.19540v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_19540.AutoregressiveSearch
public import Papers.arxiv_2405_19540.UnifiedIMEC

/-!
# Global-Prior Proposition 4.2, Algorithm 4 Erratum, and Repaired Maximum-Entropy Search

Formalization of Section 4.2 (Proposition 4.2, and Algorithm 4) of Sokota, Sam, Schroeder de
Witt, Compton, Foerster, and Kolter,
*Computing Low-Entropy Couplings for Large-Support Distributions* (`arXiv:2405.19540v1`) under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Global-Prior Maximum-Entropy Pruning (Proposition 4.2)**:
   `prop_maxent_of_prior_bound` transfers a prior positive-block bound `κ` along
   `γ.support ⊆ μ.support` to bound every subtree/complement partition entropy
   `H(γ(B_{P_{u'}})) ≤ U(κ, γ(B_{u → v}))` whenever `γ(B_{v → u}) < 1 - 1 / κ`.
2. **Algorithm 4 Erratum Counterexample and Repaired Retention Check**:
   `alg4CounterexampleXset` and `alg4CounterexamplePMF` instantiate a 6-sequence prefix tree with
   `κ = 4` where Algorithm 4's literal pruning check `q > 1 - 1 / κ ∨ U(κ, q) > H_best` falsely
   prunes child `[0]` (`alg4_literal_prune_unsound`), whereas the repaired check using
   `U(κ, 1 - q)` retains `[0]` (`alg4_repaired_keeps_child`).
3. **Repaired Search Optimality and Constructive Queue Search**:
   `maxEntPartition_search_optimal` establishes global optimality from any nonempty explored subset
   whose boundary edges satisfy the repaired pruning condition, `repairedMaxEntSearchLoop` /
   `repairedMaxEntSearch` implement the explicit fuel-bounded queue-based BFS search,
   `repairedMaxEntSearch_mem` and `repairedMaxEntSearch_spec` prove membership and
   `IsMaxEntropyPartitionIn` optimality, and `alg4_repairedMaxEntSearch_witness` verifies the
   search on the counterexample distribution.

## Main declarations

- `prop_maxent_of_prior_bound`.
- `alg4CounterexampleXset`, `alg4CounterexamplePMF`, `alg4_literal_prune_unsound`,
  `alg4_repaired_keeps_child`.
- `maxEntPartition_search_optimal`, `repairedMaxEntSearchStep`, `repairedMaxEntSearchLoop`,
  `repairedMaxEntSearch`, `repairedMaxEntSearch_mem`,
  `prefixTreePartition_repairedMaxEntSearch_mem`, `repairedMaxEntSearch_spec`,
  `alg4_repairedMaxEntSearch_witness`.

## Source correspondence (`uai2024-template.tex`)

- Section 4.2 & Appendix B.6 (Proposition 4.2, lines 492–500, 921–935):
  `prop_maxent_of_prior_bound`.
- Section 4.2 (Algorithm 4, lines 502–524):
  `alg4CounterexampleXset`, `alg4CounterexamplePMF`, `alg4_literal_prune_unsound`,
  `alg4_repaired_keeps_child`, `maxEntPartition_search_optimal`, `repairedMaxEntSearchStep`,
  `repairedMaxEntSearchLoop`, `repairedMaxEntSearch`, `repairedMaxEntSearch_mem`,
  `prefixTreePartition_repairedMaxEntSearch_mem`, `repairedMaxEntSearch_spec`,
  `alg4_repairedMaxEntSearch_witness`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set InformationTheory

namespace Papers.arxiv_2405_19540

/-! ## Section 4.2 & Appendix B.6: Global-Prior Proposition 4.2 -/

section GlobalPriorMaxEnt

variable {A : Type*} [DecidableEq A]

/-- **Proposition 4.2**: let $\kappa$ upper bound the number of
positive-probability blocks of every partition $\mathcal{P} \in \mathfrak{P}$ under a prior $\mu$,
and let $\gamma$ be any posterior with $\gamma.\mathrm{support} \subseteq \mu.\mathrm{support}$.
For any neighbor $u$ of $v$, if $\gamma(\mathbb{B}_{v \to u}) < 1 - 1/\kappa$, then for every
$u' \in \mathbb{V}_{v \to u}$,
$\mathcal{H}(\gamma(B_{\mathcal{P}_{u'}})) \le \mathcal{U}(\kappa,
  \gamma(\mathbb{B}_{u \to v}))$. -/
theorem prop_maxent_of_prior_bound {Xset : Finset (List A)} {v u : List A}
    (h : ArePrefixTreeNeighbors Xset v u) {μ γ : PMF Xset}
    (hsupp : γ.support ⊆ μ.support) {κ : ℕ}
    (hκ : ∀ P ∈ prefixTreePartitionSet Xset,
      (Finset.univ.filter fun B : P.blocks ↦ P.blockPMF μ B ≠ 0).card ≤ κ)
    (hlt : (prefixTreePartition Xset v).blockMassReal γ (directionalBlock Xset v u) <
      1 - 1 / (κ : ℝ)) :
    ∀ u' ∈ prefixTreeReachable Xset v u,
      (prefixTreePartition Xset u').partitionEntropy γ ≤
        entropyUpperBound κ
          ((prefixTreePartition Xset u).blockMassReal γ (directionalBlock Xset u v)) := by
  intro u' hu'
  have hu'_vert : u' ∈ prefixTreeVertices Xset :=
    mem_prefixTreeVertices_of_mem_prefixTreeReachable hu'
  have hP_mem : prefixTreePartition Xset u' ∈ prefixTreePartitionSet Xset :=
    (mem_prefixTreePartitionSet_iff Xset _).2 ⟨u', hu'_vert, rfl⟩
  have hκ_γ : (Finset.univ.filter
      fun B : (prefixTreePartition Xset u').blocks ↦
        (prefixTreePartition Xset u').blockPMF γ B ≠ 0).card ≤ κ :=
    (card_pos_blocks_le_of_support_subset (prefixTreePartition Xset u') hsupp).trans (hκ _ hP_mem)
  exact partitionEntropy_le_entropyUpperBound_of_mem_prefixTreeReachable h hu' γ hκ_γ hlt

end GlobalPriorMaxEnt

/-! ## Section 4.2: Algorithm 4 Erratum & Repaired Search -/

section Algorithm4Search

private lemma isWalk_right_of_isWalk_append {A : Type*} [DecidableEq A]
    {Xset : Finset (List A)} {s t : List (List A)}
    (hst : IsPrefixTreeWalk Xset (s ++ t)) (ht : t ≠ []) : IsPrefixTreeWalk Xset t := by
  rcases hst with ⟨_, hverts, hchain⟩
  refine ⟨ht, fun z hz ↦ hverts z (List.mem_append_right s hz), ?_⟩
  rw [List.isChain_iff_getElem] at hchain ⊢; intro i hi
  have hstep := hchain (s.length + i) (by rw [List.length_append]; omega)
  have h1 : (s ++ t)[s.length + i]'(by rw [List.length_append]; omega) = t[i]'(by omega) := by
    simp [List.getElem_append_right]
  have h2 : (s ++ t)[s.length + i + 1]'(by rw [List.length_append]; omega) = t[i + 1]'hi := by
    have heq : s.length + i + 1 = s.length + (i + 1) := by omega
    simp only [heq, List.getElem_append_right (Nat.le_add_right s.length (i + 1)),
      Nat.add_sub_cancel_left]
  rwa [h1, h2] at hstep

private lemma exists_boundary_step_of_isChain {α : Type*} {R : α → α → Prop} {P : α → Prop}
    {p : List α} {v z : α} (hchain : List.IsChain R p) (hhead : p.head? = some v)
    (hlast : p.getLast? = some z) (hPv : P v) (hPz : ¬ P z) :
    ∃ w u s t, p = s ++ w :: u :: t ∧ R w u ∧ P w ∧ ¬ P u := by
  induction p generalizing v with
  | nil => simp at hhead
  | cons a rest ih =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast
      exact (hPz hPv).elim
    | cons b tail =>
      obtain ⟨hab, hchain'⟩ := List.isChain_cons_cons.1 hchain
      by_cases hPb : P b
      · obtain ⟨w, u, s', t', hst', hwu, hPw, hPu⟩ :=
          ih hchain' rfl (by simpa using hlast) hPb
        exact ⟨w, u, a :: s', t', by simp [hst'], hwu, hPw, hPu⟩
      · exact ⟨a, b, [], tail, rfl, hab, hPv, hPb⟩

/-- Concrete finite sequence set over `Fin 4` witnessing that Algorithm 4's literal pruning
check `q > 1 - 1 / κ ∨ U(q) > max_ent_so_far` (with `q = γ(B_{u → u'})`) is unsound. -/
@[expose] def alg4CounterexampleXset : Finset (List (Fin 4)) :=
  { [0, 0], [0, 1], [0, 2], [1, 0], [2, 0], [3, 0] }

/-- Definitional unfolding of `alg4CounterexampleXset`. -/
lemma alg4CounterexampleXset_def :
    alg4CounterexampleXset = { [0, 0], [0, 1], [0, 2], [1, 0], [2, 0], [3, 0] } := rfl

private def alg4Elem00 : alg4CounterexampleXset := ⟨[0, 0], by decide⟩
private def alg4Elem01 : alg4CounterexampleXset := ⟨[0, 1], by decide⟩
private def alg4Elem02 : alg4CounterexampleXset := ⟨[0, 2], by decide⟩
private def alg4Elem10 : alg4CounterexampleXset := ⟨[1, 0], by decide⟩
private def alg4Elem20 : alg4CounterexampleXset := ⟨[2, 0], by decide⟩
private def alg4Elem30 : alg4CounterexampleXset := ⟨[3, 0], by decide⟩

private lemma alg4_univ_eq :
    (Finset.univ : Finset alg4CounterexampleXset) =
      { alg4Elem00, alg4Elem01, alg4Elem02, alg4Elem10, alg4Elem20, alg4Elem30 } := by
  decide

private lemma alg4_sum_univ {M : Type*} [AddCommMonoid M] (f : alg4CounterexampleXset → M) :
    ∑ x : alg4CounterexampleXset, f x =
      f alg4Elem00 + (f alg4Elem01 + (f alg4Elem02 +
        (f alg4Elem10 + (f alg4Elem20 + f alg4Elem30)))) := by
  rw [alg4_univ_eq]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]

/-- Explicit PMF on `alg4CounterexampleXset` assigning mass `7/30` to each of `[0, 0], [0, 1],
`[0, 2]` and `3/30` to each of `[1, 0], [2, 0], [3, 0]`. -/
@[expose] def alg4CounterexamplePMF : PMF alg4CounterexampleXset :=
  PMF.ofFintype (fun x : alg4CounterexampleXset ↦
      if ([0] : List (Fin 4)) <+: x.1 then (7 : ℝ≥0∞) / 30 else 3 / 30) (by
    rw [alg4_sum_univ]
    simp only [alg4Elem00, alg4Elem01, alg4Elem02, alg4Elem10, alg4Elem20, alg4Elem30,
      show ([0] : List (Fin 4)) <+: [0, 0] from by decide,
      show ([0] : List (Fin 4)) <+: [0, 1] from by decide,
      show ([0] : List (Fin 4)) <+: [0, 2] from by decide,
      show ¬ ([0] : List (Fin 4)) <+: [1, 0] from by decide,
      show ¬ ([0] : List (Fin 4)) <+: [2, 0] from by decide,
      show ¬ ([0] : List (Fin 4)) <+: [3, 0] from by decide, ↓reduceIte]
    simp only [div_eq_mul_inv]
    have hring : (7 : ℝ≥0∞) * 30⁻¹ + (7 * 30⁻¹ + (7 * 30⁻¹ +
        (3 * 30⁻¹ + (3 * 30⁻¹ + 3 * 30⁻¹)))) = 30 * 30⁻¹ := by ring
    rw [hring]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num))

/-- Pointwise evaluation of `alg4CounterexamplePMF`. -/
@[simp]
lemma alg4CounterexamplePMF_apply (x : alg4CounterexampleXset) :
    alg4CounterexamplePMF x = if ([0] : List (Fin 4)) <+: x.1 then 7 / 30 else 3 / 30 := rfl

private lemma alg4CounterexamplePMF_ne_zero (x : alg4CounterexampleXset) :
    alg4CounterexamplePMF x ≠ 0 := by
  rw [alg4CounterexamplePMF_apply]
  split_ifs <;> norm_num

private lemma alg4_blockMassReal_eq_sum_six (v : List (Fin 4))
    (B : Finset alg4CounterexampleXset) :
    (prefixTreePartition alg4CounterexampleXset v).blockMassReal alg4CounterexamplePMF B =
      (if alg4Elem00 ∈ B then (7 : ℝ) / 30 else 0) +
        ((if alg4Elem01 ∈ B then 7 / 30 else 0) +
          ((if alg4Elem02 ∈ B then 7 / 30 else 0) +
            ((if alg4Elem10 ∈ B then 3 / 30 else 0) +
              ((if alg4Elem20 ∈ B then 3 / 30 else 0) +
                (if alg4Elem30 ∈ B then 3 / 30 else 0))))) := by
  rw [SetPartition.blockMassReal_def]
  have hfilt : ∑ x ∈ B, (alg4CounterexamplePMF x).toReal =
      ∑ x : alg4CounterexampleXset, if x ∈ B then (alg4CounterexamplePMF x).toReal else 0 := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [hfilt, alg4_sum_univ]
  have h7 : ((7 : ℝ≥0∞) / 30).toReal = 7 / 30 := by rw [ENNReal.toReal_div]; norm_num
  have h3 : ((3 : ℝ≥0∞) / 30).toReal = 3 / 30 := by rw [ENNReal.toReal_div]; norm_num
  simp only [alg4CounterexamplePMF_apply, alg4Elem00, alg4Elem01, alg4Elem02, alg4Elem10,
    alg4Elem20, alg4Elem30,
    show ([0] : List (Fin 4)) <+: [0, 0] from by decide,
    show ([0] : List (Fin 4)) <+: [0, 1] from by decide,
    show ([0] : List (Fin 4)) <+: [0, 2] from by decide,
    show ¬ ([0] : List (Fin 4)) <+: [1, 0] from by decide,
    show ¬ ([0] : List (Fin 4)) <+: [2, 0] from by decide,
    show ¬ ([0] : List (Fin 4)) <+: [3, 0] from by decide, ↓reduceIte, h7, h3]
  rfl

private lemma alg4_card_nonempty_blocks_le_four :
    ∀ v ∈ prefixTreeVertices alg4CounterexampleXset,
      ((prefixTreePartition alg4CounterexampleXset v).blocks.filter Finset.Nonempty).card ≤ 4 := by
  decide

private lemma alg4_card_pos_blocks_le_four :
    ∀ P ∈ prefixTreePartitionSet alg4CounterexampleXset,
      (Finset.univ.filter fun B : P.blocks ↦ P.blockPMF alg4CounterexamplePMF B ≠ 0).card ≤ 4 := by
  intro P hP
  obtain ⟨v, hv, rfl⟩ := (mem_prefixTreePartitionSet_iff alg4CounterexampleXset P).1 hP
  have hcard_eq :
      (Finset.univ.filter
        fun B : (prefixTreePartition alg4CounterexampleXset v).blocks ↦
          (prefixTreePartition alg4CounterexampleXset v).blockPMF alg4CounterexamplePMF B ≠
            0).card =
      ((prefixTreePartition alg4CounterexampleXset v).blocks.filter Finset.Nonempty).card := by
    refine Finset.card_bij (fun B _ ↦ B.1)
      (fun B hB ↦ ?_) (fun B₁ _ B₂ _ h ↦ Subtype.ext h) (fun B hB ↦ ?_)
    · rw [Finset.mem_filter, and_iff_right (Finset.mem_univ B),
        SetPartition.blockPMF_apply, ne_eq, Finset.sum_eq_zero_iff] at hB
      push Not at hB
      rcases hB with ⟨x, hxB, _⟩
      exact Finset.mem_filter.2 ⟨B.2, ⟨x, hxB⟩⟩
    · obtain ⟨hB_mem, x, hxB⟩ := Finset.mem_filter.1 hB
      refine ⟨⟨B, hB_mem⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      rw [SetPartition.blockPMF_apply, ne_eq, Finset.sum_eq_zero_iff]
      push Not
      exact ⟨x, hxB, alg4CounterexamplePMF_ne_zero x⟩
  rw [hcard_eq]
  exact alg4_card_nonempty_blocks_le_four v hv

private lemma alg4_blocks_nil :
    (prefixTreePartition alg4CounterexampleXset []).blocks =
      { extBlock alg4CounterexampleXset [0], extBlock alg4CounterexampleXset [1],
        extBlock alg4CounterexampleXset [2], extBlock alg4CounterexampleXset [3], ∅ } := by
  decide

private lemma alg4_blocks_zero :
    (prefixTreePartition alg4CounterexampleXset [0]).blocks =
      { extBlock alg4CounterexampleXset [0, 0], extBlock alg4CounterexampleXset [0, 1],
        extBlock alg4CounterexampleXset [0, 2], nonExtBlock alg4CounterexampleXset [0], ∅ } := by
  decide

private lemma alg4_entropy_nil :
    (prefixTreePartition alg4CounterexampleXset []).partitionEntropy alg4CounterexamplePMF =
      Real.negMulLog (7 / 10) + 3 * Real.negMulLog (1 / 10) := by
  rw [SetPartition.partitionEntropy_eq_sum_blocks, alg4_blocks_nil]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  have hm0 : (prefixTreePartition alg4CounterexampleXset []).blockMassReal alg4CounterexamplePMF
      (extBlock alg4CounterexampleXset [0]) = 7 / 10 := by
    rw [alg4_blockMassReal_eq_sum_six]
    simp only [show alg4Elem00 ∈ extBlock alg4CounterexampleXset [0] from by decide,
      show alg4Elem01 ∈ extBlock alg4CounterexampleXset [0] from by decide,
      show alg4Elem02 ∈ extBlock alg4CounterexampleXset [0] from by decide,
      show alg4Elem10 ∉ extBlock alg4CounterexampleXset [0] from by decide,
      show alg4Elem20 ∉ extBlock alg4CounterexampleXset [0] from by decide,
      show alg4Elem30 ∉ extBlock alg4CounterexampleXset [0] from by decide, ↓reduceIte]
    norm_num
  have hm1 : (prefixTreePartition alg4CounterexampleXset []).blockMassReal alg4CounterexamplePMF
      (extBlock alg4CounterexampleXset [1]) = 1 / 10 := by
    rw [alg4_blockMassReal_eq_sum_six]
    simp only [show alg4Elem00 ∉ extBlock alg4CounterexampleXset [1] from by decide,
      show alg4Elem01 ∉ extBlock alg4CounterexampleXset [1] from by decide,
      show alg4Elem02 ∉ extBlock alg4CounterexampleXset [1] from by decide,
      show alg4Elem10 ∈ extBlock alg4CounterexampleXset [1] from by decide,
      show alg4Elem20 ∉ extBlock alg4CounterexampleXset [1] from by decide,
      show alg4Elem30 ∉ extBlock alg4CounterexampleXset [1] from by decide, ↓reduceIte]
    norm_num
  have hm2 : (prefixTreePartition alg4CounterexampleXset []).blockMassReal alg4CounterexamplePMF
      (extBlock alg4CounterexampleXset [2]) = 1 / 10 := by
    rw [alg4_blockMassReal_eq_sum_six]
    simp only [show alg4Elem00 ∉ extBlock alg4CounterexampleXset [2] from by decide,
      show alg4Elem01 ∉ extBlock alg4CounterexampleXset [2] from by decide,
      show alg4Elem02 ∉ extBlock alg4CounterexampleXset [2] from by decide,
      show alg4Elem10 ∉ extBlock alg4CounterexampleXset [2] from by decide,
      show alg4Elem20 ∈ extBlock alg4CounterexampleXset [2] from by decide,
      show alg4Elem30 ∉ extBlock alg4CounterexampleXset [2] from by decide, ↓reduceIte]
    norm_num
  have hm3 : (prefixTreePartition alg4CounterexampleXset []).blockMassReal alg4CounterexamplePMF
      (extBlock alg4CounterexampleXset [3]) = 1 / 10 := by
    rw [alg4_blockMassReal_eq_sum_six]
    simp only [show alg4Elem00 ∉ extBlock alg4CounterexampleXset [3] from by decide,
      show alg4Elem01 ∉ extBlock alg4CounterexampleXset [3] from by decide,
      show alg4Elem02 ∉ extBlock alg4CounterexampleXset [3] from by decide,
      show alg4Elem10 ∉ extBlock alg4CounterexampleXset [3] from by decide,
      show alg4Elem20 ∉ extBlock alg4CounterexampleXset [3] from by decide,
      show alg4Elem30 ∈ extBlock alg4CounterexampleXset [3] from by decide, ↓reduceIte]
    norm_num
  have hm_empty : (prefixTreePartition alg4CounterexampleXset []).blockMassReal
      alg4CounterexamplePMF ∅ = 0 := by
    simp [SetPartition.blockMassReal_def]
  rw [hm0, hm1, hm2, hm3, hm_empty, Real.negMulLog_zero]
  ring

private lemma alg4_entropy_zero :
    (prefixTreePartition alg4CounterexampleXset [0]).partitionEntropy alg4CounterexamplePMF =
      3 * Real.negMulLog (7 / 30) + Real.negMulLog (3 / 10) := by
  rw [SetPartition.partitionEntropy_eq_sum_blocks, alg4_blocks_zero]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  have hm00 : (prefixTreePartition alg4CounterexampleXset [0]).blockMassReal alg4CounterexamplePMF
      (extBlock alg4CounterexampleXset [0, 0]) = 7 / 30 := by
    rw [alg4_blockMassReal_eq_sum_six]
    simp only [show alg4Elem00 ∈ extBlock alg4CounterexampleXset [0, 0] from by decide,
      show alg4Elem01 ∉ extBlock alg4CounterexampleXset [0, 0] from by decide,
      show alg4Elem02 ∉ extBlock alg4CounterexampleXset [0, 0] from by decide,
      show alg4Elem10 ∉ extBlock alg4CounterexampleXset [0, 0] from by decide,
      show alg4Elem20 ∉ extBlock alg4CounterexampleXset [0, 0] from by decide,
      show alg4Elem30 ∉ extBlock alg4CounterexampleXset [0, 0] from by decide, ↓reduceIte]
    norm_num
  have hm01 : (prefixTreePartition alg4CounterexampleXset [0]).blockMassReal alg4CounterexamplePMF
      (extBlock alg4CounterexampleXset [0, 1]) = 7 / 30 := by
    rw [alg4_blockMassReal_eq_sum_six]
    simp only [show alg4Elem00 ∉ extBlock alg4CounterexampleXset [0, 1] from by decide,
      show alg4Elem01 ∈ extBlock alg4CounterexampleXset [0, 1] from by decide,
      show alg4Elem02 ∉ extBlock alg4CounterexampleXset [0, 1] from by decide,
      show alg4Elem10 ∉ extBlock alg4CounterexampleXset [0, 1] from by decide,
      show alg4Elem20 ∉ extBlock alg4CounterexampleXset [0, 1] from by decide,
      show alg4Elem30 ∉ extBlock alg4CounterexampleXset [0, 1] from by decide, ↓reduceIte]
    norm_num
  have hm02 : (prefixTreePartition alg4CounterexampleXset [0]).blockMassReal alg4CounterexamplePMF
      (extBlock alg4CounterexampleXset [0, 2]) = 7 / 30 := by
    rw [alg4_blockMassReal_eq_sum_six]
    simp only [show alg4Elem00 ∉ extBlock alg4CounterexampleXset [0, 2] from by decide,
      show alg4Elem01 ∉ extBlock alg4CounterexampleXset [0, 2] from by decide,
      show alg4Elem02 ∈ extBlock alg4CounterexampleXset [0, 2] from by decide,
      show alg4Elem10 ∉ extBlock alg4CounterexampleXset [0, 2] from by decide,
      show alg4Elem20 ∉ extBlock alg4CounterexampleXset [0, 2] from by decide,
      show alg4Elem30 ∉ extBlock alg4CounterexampleXset [0, 2] from by decide, ↓reduceIte]
    norm_num
  have hm_non : (prefixTreePartition alg4CounterexampleXset [0]).blockMassReal alg4CounterexamplePMF
      (nonExtBlock alg4CounterexampleXset [0]) = 3 / 10 := by
    rw [alg4_blockMassReal_eq_sum_six]
    simp only [show alg4Elem00 ∉ nonExtBlock alg4CounterexampleXset [0] from by decide,
      show alg4Elem01 ∉ nonExtBlock alg4CounterexampleXset [0] from by decide,
      show alg4Elem02 ∉ nonExtBlock alg4CounterexampleXset [0] from by decide,
      show alg4Elem10 ∈ nonExtBlock alg4CounterexampleXset [0] from by decide,
      show alg4Elem20 ∈ nonExtBlock alg4CounterexampleXset [0] from by decide,
      show alg4Elem30 ∈ nonExtBlock alg4CounterexampleXset [0] from by decide, ↓reduceIte]
    norm_num
  have hm_empty : (prefixTreePartition alg4CounterexampleXset [0]).blockMassReal
      alg4CounterexamplePMF ∅ = 0 := by
    simp [SetPartition.blockMassReal_def]
  rw [hm00, hm01, hm02, hm_non, hm_empty, Real.negMulLog_zero]
  ring

private lemma alg4_directionalMass_nil_zero :
    (prefixTreePartition alg4CounterexampleXset []).blockMassReal alg4CounterexamplePMF
      (directionalBlock alg4CounterexampleXset [] [0]) = 7 / 10 := by
  rw [directionalBlock_of_isImmediateExtension_right ⟨List.nil_prefix, rfl⟩,
    alg4_blockMassReal_eq_sum_six]
  simp only [show alg4Elem00 ∈ extBlock alg4CounterexampleXset [0] from by decide,
    show alg4Elem01 ∈ extBlock alg4CounterexampleXset [0] from by decide,
    show alg4Elem02 ∈ extBlock alg4CounterexampleXset [0] from by decide,
    show alg4Elem10 ∉ extBlock alg4CounterexampleXset [0] from by decide,
    show alg4Elem20 ∉ extBlock alg4CounterexampleXset [0] from by decide,
    show alg4Elem30 ∉ extBlock alg4CounterexampleXset [0] from by decide, ↓reduceIte]
  norm_num

private lemma alg4_entropy_gap :
    (prefixTreePartition alg4CounterexampleXset [0]).partitionEntropy alg4CounterexamplePMF -
      (prefixTreePartition alg4CounterexampleXset []).partitionEntropy alg4CounterexamplePMF =
      (2 / 5) * Real.log 3 := by
  rw [alg4_entropy_zero, alg4_entropy_nil]
  simp only [Real.negMulLog]
  have hlog1 : Real.log (7 / 30) = Real.log (7 / 10) - Real.log 3 := by
    have heq : (7 : ℝ) / 30 = (7 / 10) / 3 := by norm_num
    rw [heq, Real.log_div (by norm_num) (by norm_num)]
  have hlog2 : Real.log (3 / 10) = Real.log (1 / 10) + Real.log 3 := by
    have heq : (3 : ℝ) / 10 = (1 / 10) * 3 := by norm_num
    rw [heq, Real.log_mul (by norm_num) (by norm_num)]
  rw [hlog1, hlog2]
  ring

/-- **Case-1 Source Erratum Counterexample for Algorithm 4**:
under all standing hypotheses of Proposition 4.2 (with $\kappa = 4$), starting at the root `[]`
and considering its neighbor `[0]`, the directional mass
$q = \gamma(\mathbb{B}_{[] \to [0]}) = 7/10$ satisfies $q \le 1 - 1/4$ and
$\mathcal{U}(4, q) = H_0 \le H_0$, so Algorithm 4's literal condition
$q > 1 - 1/\kappa \lor \mathcal{U}(\kappa, q) > H_{\mathrm{best}}$ prunes `[0]`, even though
$\mathcal{H}(\gamma(B_{\mathcal{P}_{[0]}})) = H_0 + \frac{2}{5}\log 3 > H_0$. -/
theorem alg4_literal_prune_unsound :
    (∀ P ∈ prefixTreePartitionSet alg4CounterexampleXset,
      (Finset.univ.filter fun B : P.blocks ↦ P.blockPMF alg4CounterexamplePMF B ≠ 0).card ≤ 4) ∧
    ArePrefixTreeNeighbors alg4CounterexampleXset [] [0] ∧
    let q := (prefixTreePartition alg4CounterexampleXset []).blockMassReal alg4CounterexamplePMF
      (directionalBlock alg4CounterexampleXset [] [0])
    let H₀ := (prefixTreePartition alg4CounterexampleXset []).partitionEntropy alg4CounterexamplePMF
    q = 7 / 10 ∧
    ¬ (q > 1 - 1 / (4 : ℝ)) ∧
    ¬ (entropyUpperBound 4 q > H₀) ∧
    H₀ < (prefixTreePartition alg4CounterexampleXset [0]).partitionEntropy
      alg4CounterexamplePMF := by
  have hadj : ArePrefixTreeNeighbors alg4CounterexampleXset [] [0] := by
    refine ⟨?_, ?_, Or.inl ⟨List.nil_prefix, rfl⟩⟩ <;> decide
  have hq := alg4_directionalMass_nil_zero
  have hU : entropyUpperBound 4 (7 / 10) =
      (prefixTreePartition alg4CounterexampleXset []).partitionEntropy alg4CounterexamplePMF := by
    rw [alg4_entropy_nil, entropyUpperBound_def]
    simp only [Real.negMulLog, Nat.cast_ofNat]
    have hdiv : (1 - (7 : ℝ) / 10) / ((4 : ℝ) - 1) = 1 / 10 := by norm_num
    rw [hdiv]
    ring
  refine ⟨alg4_card_pos_blocks_le_four, hadj, ?_⟩
  dsimp only
  refine ⟨hq, ?_, ?_, ?_⟩
  · rw [hq]; norm_num
  · rw [hq, hU]; exact lt_irrefl _
  · have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    linarith [alg4_entropy_gap]

/-- **Repaired Algorithm 4 Retains Child `[0]`**: on `alg4CounterexampleXset` and
`alg4CounterexamplePMF` with $\kappa = 4$, `v = []`, `u' = [0]`, and $H_0 = H(\mathcal{P}_{[]})$,
the directional mass $q = \gamma(\mathbb{B}_{[] \to [0]}) = 7/10$ satisfies $q < 1 - 1/4$ and
$H_0 < \mathcal{U}(4, 1 - q) = H(\mathcal{P}_{[0]})$, so the repaired pruning condition
$q \ge 1 - 1/\kappa \lor \mathcal{U}(\kappa, 1 - q) > H_{\mathrm{best}}$ retains `[0]`. -/
theorem alg4_repaired_keeps_child :
    let q := (prefixTreePartition alg4CounterexampleXset []).blockMassReal alg4CounterexamplePMF
      (directionalBlock alg4CounterexampleXset [] [0])
    let H₀ := (prefixTreePartition alg4CounterexampleXset []).partitionEntropy
      alg4CounterexamplePMF
    q < 1 - 1 / (4 : ℝ) ∧ H₀ < entropyUpperBound 4 (1 - q) := by
  dsimp only
  rw [alg4_directionalMass_nil_zero]
  have hU : entropyUpperBound 4 (1 - (7 : ℝ) / 10) =
      (prefixTreePartition alg4CounterexampleXset [0]).partitionEntropy alg4CounterexamplePMF := by
    rw [alg4_entropy_zero, entropyUpperBound_def]
    simp only [Real.negMulLog, Nat.cast_ofNat]
    have h1 : 1 - (7 : ℝ) / 10 = 3 / 10 := by norm_num
    have h2 : (1 - (3 : ℝ) / 10) / ((4 : ℝ) - 1) = 7 / 30 := by norm_num
    rw [h1, h2]
    ring
  refine ⟨by norm_num, ?_⟩
  rw [hU]
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  linarith [alg4_entropy_gap]

/-- **Repaired Algorithm 4 Search Optimality**: let `explored ⊆ prefixTreeVertices Xset` be
nonempty with every explored partition having entropy at most `H_best`, and let `κ` upper bound
positive-probability blocks across `prefixTreePartitionSet Xset` under `γ`. If every boundary edge
`(w, u)` leaving `explored` (`w ∈ explored`, `u ∉ explored`, `ArePrefixTreeNeighbors Xset w u`)
satisfies the repaired pruning condition
`γ(B_{w → u}) < 1 - 1 / κ` and `U(κ, 1 - γ(B_{w → u})) ≤ H_best`, then every vertex
`z ∈ prefixTreeVertices Xset` satisfies `(prefixTreePartition Xset z).partitionEntropy γ ≤
  H_best`. -/
theorem maxEntPartition_search_optimal {A : Type*} {Xset : Finset (List A)} [DecidableEq A]
    {explored : Finset (List A)} (hexplored_ne : explored.Nonempty)
    (hexplored_sub : explored ⊆ prefixTreeVertices Xset)
    (γ : PMF Xset) {κ : ℕ}
    (hκ : ∀ P ∈ prefixTreePartitionSet Xset,
      (Finset.univ.filter fun B : P.blocks ↦ P.blockPMF γ B ≠ 0).card ≤ κ)
    {H_best : ℝ}
    (hexplored_le : ∀ w ∈ explored, (prefixTreePartition Xset w).partitionEntropy γ ≤ H_best)
    (hboundary : ∀ w ∈ explored, ∀ u ∉ explored, ArePrefixTreeNeighbors Xset w u →
      (prefixTreePartition Xset w).blockMassReal γ (directionalBlock Xset w u) <
        1 - 1 / (κ : ℝ) ∧
      entropyUpperBound κ
        (1 - (prefixTreePartition Xset w).blockMassReal γ (directionalBlock Xset w u)) ≤ H_best) :
    ∀ z ∈ prefixTreeVertices Xset,
      (prefixTreePartition Xset z).partitionEntropy γ ≤ H_best := by
  intro z hz
  by_cases hz_exp : z ∈ explored
  · exact hexplored_le z hz_exp
  · obtain ⟨v₀, hv₀_exp⟩ := hexplored_ne
    have hv₀ : v₀ ∈ prefixTreeVertices Xset := hexplored_sub hv₀_exp
    obtain ⟨hpath, hhead, hlast⟩ := isPrefixTreePath_prefixTreePath hv₀ hz
    obtain ⟨w, u, s, t, hp_eq, hwu, hw_exp, hu_not_exp⟩ :=
      exists_boundary_step_of_isChain hpath.1.2.2 hhead hlast hv₀_exp hz_exp
    have hz_reach : z ∈ prefixTreeReachable Xset w u := by
      have hwalk' : IsPrefixTreeWalk Xset (s ++ w :: u :: t) := hp_eq ▸ hpath.1
      have hnodup' : (s ++ w :: u :: t).Nodup := hp_eq ▸ hpath.2
      have hut_walk : IsPrefixTreeWalk Xset (u :: t) := by
        have h1 := isWalk_right_of_isWalk_append hwalk' (List.cons_ne_nil w (u :: t))
        exact isWalk_right_of_isWalk_append (s := [w]) h1 (List.cons_ne_nil u t)
      have hw_not_ut : w ∉ u :: t := by
        rw [List.nodup_append] at hnodup'
        exact (List.nodup_cons.1 hnodup'.2.1).1
      have hz_mem_ut : z ∈ u :: t := by
        rw [hp_eq, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil w (u :: t)),
          List.getLast?_cons_cons] at hlast
        exact List.mem_of_getLast? hlast
      have hz_not_uw : z ∉ prefixTreeReachable Xset u w :=
        not_mem_prefixTreeReachable_of_walk_avoiding hwu.symm hut_walk.reverse
          (by simp) (fun hmem ↦ hw_not_ut (List.mem_reverse.1 hmem))
          z (List.mem_reverse.2 hz_mem_ut)
      rw [prefixTreeReachable_symm_eq_sdiff hwu, Finset.mem_sdiff] at hz_not_uw
      push Not at hz_not_uw
      exact hz_not_uw hz
    obtain ⟨hq, hU⟩ := hboundary w hw_exp u hu_not_exp hwu
    have hP_mem : prefixTreePartition Xset z ∈ prefixTreePartitionSet Xset :=
      (mem_prefixTreePartitionSet_iff Xset _).2 ⟨z, hz, rfl⟩
    exact maxEntPartition_prune_sound hwu hz_reach γ (hκ _ hP_mem) hq hU

section QueueSearch

/-- Single queue-expansion step for `repairedMaxEntSearchLoop`: inserts `u` into `visited`,
updates `(bestV, bestH)` if `(prefixTreePartition Xset u).partitionEntropy γ > bestH`, and appends
all unvisited and unqueued neighbors `u'` satisfying the repaired retention condition
`q ≥ 1 - 1 / κ ∨ U(κ, 1 - q) > newBestH` to `rest`. -/
@[expose] def repairedMaxEntSearchStep {A : Type*} [DecidableEq A]
    (Xset : Finset (List A)) (γ : PMF Xset) (κ : ℕ)
    (visited : Finset (List A)) (u : List A) (rest : List (List A))
    (bestV : List A) (bestH : ℝ) :
    Finset (List A) × List (List A) × List A × ℝ := by
  classical
  exact
    let visited' := insert u visited
    let hu := (prefixTreePartition Xset u).partitionEntropy γ
    let bestV' := if bestH < hu then u else bestV
    let bestH' := if bestH < hu then hu else bestH
    let added := ((prefixTreeVertices Xset).filter fun u' ↦
      ArePrefixTreeNeighbors Xset u u' ∧ u' ∉ visited' ∧ u' ∉ rest ∧
        let q := (prefixTreePartition Xset u).blockMassReal γ (directionalBlock Xset u u')
        (1 - 1 / (κ : ℝ) ≤ q ∨ bestH' < entropyUpperBound κ (1 - q))).toList
    (visited', rest ++ added, bestV', bestH')

/-- Fuel-bounded BFS queue loop for the repaired Algorithm 4 search over `prefixTreeVertices Xset`,
returning `(visited, queue, bestV, bestH)`. At each unvisited prefix-tree vertex `u`, it updates
`(bestV, bestH)` and enqueues all unvisited and unqueued neighbors `u'` satisfying the repaired
retention condition `q ≥ 1 - 1 / κ ∨ U(κ, 1 - q) > newBestH`. -/
@[expose] def repairedMaxEntSearchLoop {A : Type*} [DecidableEq A]
    (Xset : Finset (List A)) (γ : PMF Xset) (κ : ℕ) :
    ℕ → Finset (List A) → List (List A) → List A → ℝ →
      Finset (List A) × List (List A) × List A × ℝ
  | 0, visited, queue, bestV, bestH => (visited, queue, bestV, bestH)
  | _ + 1, visited, [], bestV, bestH => (visited, [], bestV, bestH)
  | fuel + 1, visited, u :: rest, bestV, bestH =>
    if u ∉ visited ∧ u ∈ prefixTreeVertices Xset then
      let st := repairedMaxEntSearchStep Xset γ κ visited u rest bestV bestH
      repairedMaxEntSearchLoop Xset γ κ fuel st.1 st.2.1 st.2.2.1 st.2.2.2
    else
      repairedMaxEntSearchLoop Xset γ κ fuel visited rest bestV bestH

/-- Explicit constructive queue-based Algorithm 4 search returning a prefix-tree vertex achieving
the maximum partition entropy under `γ` when `v₀ ∈ prefixTreeVertices Xset` and `κ` upper bounds
positive-probability blocks across `prefixTreePartitionSet Xset`. -/
@[expose] def repairedMaxEntSearch {A : Type*} [DecidableEq A]
    (Xset : Finset (List A)) (γ : PMF Xset) (κ : ℕ) (v₀ : List A) : List A :=
  (repairedMaxEntSearchLoop Xset γ κ (prefixTreeVertices Xset).card ∅ [v₀] v₀
    ((prefixTreePartition Xset v₀).partitionEntropy γ)).2.2.1

/-- Definitional unfolding of `repairedMaxEntSearch`. -/
lemma repairedMaxEntSearch_def {A : Type*} [DecidableEq A]
    (Xset : Finset (List A)) (γ : PMF Xset) (κ : ℕ) (v₀ : List A) :
    repairedMaxEntSearch Xset γ κ v₀ =
      (repairedMaxEntSearchLoop Xset γ κ (prefixTreeVertices Xset).card ∅ [v₀] v₀
        ((prefixTreePartition Xset v₀).partitionEntropy γ)).2.2.1 := rfl

private structure SearchInv {A : Type*} [DecidableEq A]
    (Xset : Finset (List A)) (γ : PMF Xset) (κ : ℕ) (v₀ : List A)
    (visited : Finset (List A)) (queue : List (List A))
    (bestV : List A) (bestH : ℝ) : Prop where
  visited_sub : visited ⊆ prefixTreeVertices Xset
  queue_sub : ∀ x ∈ queue, x ∈ prefixTreeVertices Xset
  queue_disjoint : ∀ x ∈ queue, x ∉ visited
  queue_nodup : queue.Nodup
  bestV_mem : bestV ∈ insert v₀ visited
  bestH_eq : bestH = (prefixTreePartition Xset bestV).partitionEntropy γ
  visited_le : ∀ w ∈ visited, (prefixTreePartition Xset w).partitionEntropy γ ≤ bestH
  boundary : ∀ w ∈ visited, ∀ u' ∈ prefixTreeVertices Xset,
    ArePrefixTreeNeighbors Xset w u' → u' ∉ visited → u' ∉ queue →
    (prefixTreePartition Xset w).blockMassReal γ (directionalBlock Xset w u') <
      1 - 1 / (κ : ℝ) ∧
    entropyUpperBound κ
      (1 - (prefixTreePartition Xset w).blockMassReal γ (directionalBlock Xset w u')) ≤ bestH

private lemma searchInv_step {A : Type*} [DecidableEq A]
    {Xset : Finset (List A)} {γ : PMF Xset} {κ : ℕ} {v₀ u : List A}
    {visited : Finset (List A)} {rest : List (List A)} {bestV : List A} {bestH : ℝ}
    (hinv : SearchInv Xset γ κ v₀ visited (u :: rest) bestV bestH) :
    let st := repairedMaxEntSearchStep Xset γ κ visited u rest bestV bestH
    SearchInv Xset γ κ v₀ st.1 st.2.1 st.2.2.1 st.2.2.2 := by
  classical
  dsimp only [repairedMaxEntSearchStep]
  have hu_not_vis : u ∉ visited := hinv.queue_disjoint u (List.mem_cons_self ..)
  have hu_vert : u ∈ prefixTreeVertices Xset := hinv.queue_sub u (List.mem_cons_self ..)
  obtain ⟨hu_not_rest, hrest_nodup⟩ := List.nodup_cons.1 hinv.queue_nodup
  set visited' := insert u visited
  set hu := (prefixTreePartition Xset u).partitionEntropy γ
  set bestV' := if bestH < hu then u else bestV
  set bestH' := if bestH < hu then hu else bestH
  set addedFin := (prefixTreeVertices Xset).filter fun u' ↦
    ArePrefixTreeNeighbors Xset u u' ∧ u' ∉ visited' ∧ u' ∉ rest ∧
      let q := (prefixTreePartition Xset u).blockMassReal γ (directionalBlock Xset u u')
      (1 - 1 / (κ : ℝ) ≤ q ∨ bestH' < entropyUpperBound κ (1 - q))
  set added := addedFin.toList
  have hbestH_le : bestH ≤ bestH' := by
    dsimp [bestH']; split_ifs with hlt <;> [exact hlt.le; exact le_rfl]
  have hhu_le : hu ≤ bestH' := by
    dsimp [bestH']; split_ifs with hlt <;> [exact le_rfl; exact not_lt.1 hlt]
  refine ⟨Finset.insert_subset_iff.2 ⟨hu_vert, hinv.visited_sub⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases List.mem_append.1 hx with hxr | hxa
    · exact hinv.queue_sub x (List.mem_cons_of_mem u hxr)
    · exact (Finset.mem_filter.1 (Finset.mem_toList.1 hxa)).1
  · intro x hx
    rcases List.mem_append.1 hx with hxr | hxa
    · intro hmem
      rcases Finset.mem_insert.1 hmem with rfl | hxv
      · exact hu_not_rest hxr
      · exact hinv.queue_disjoint x (List.mem_cons_of_mem u hxr) hxv
    · exact (Finset.mem_filter.1 (Finset.mem_toList.1 hxa)).2.2.1
  · rw [List.nodup_append]
    refine ⟨hrest_nodup, Finset.nodup_toList _, fun x hxr y hya heq ↦ ?_⟩
    subst heq
    exact (Finset.mem_filter.1 (Finset.mem_toList.1 hya)).2.2.2.1 hxr
  · dsimp [bestV']; split_ifs
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_self u visited)
    · rcases Finset.mem_insert.1 hinv.bestV_mem with rfl | hbv
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hbv)
  · dsimp [bestV', bestH']; split_ifs
    · rfl
    · exact hinv.bestH_eq
  · intro w hw
    rcases Finset.mem_insert.1 hw with rfl | hwv
    · exact hhu_le
    · exact (hinv.visited_le w hwv).trans hbestH_le
  · intro w hw u' hu'_vert hwu' hu'_not_vis hu'_not_q
    have hu'_ne_u : u' ≠ u := fun heq ↦ hu'_not_vis (heq ▸ Finset.mem_insert_self u visited)
    have hu'_not_vis_old : u' ∉ visited := fun hmem ↦
      hu'_not_vis (Finset.mem_insert_of_mem hmem)
    have hu'_not_rest : u' ∉ rest := fun hmem ↦ hu'_not_q (List.mem_append_left added hmem)
    have hu'_not_added : u' ∉ added := fun hmem ↦ hu'_not_q (List.mem_append_right rest hmem)
    rcases Finset.mem_insert.1 hw with rfl | hwv
    · have hnot_filt : u' ∉ addedFin := fun hmem ↦ hu'_not_added (Finset.mem_toList.2 hmem)
      rw [Finset.mem_filter] at hnot_filt
      push Not at hnot_filt
      have hprune := hnot_filt hu'_vert hwu' hu'_not_vis hu'_not_rest
      dsimp only at hprune
      push Not at hprune
      exact hprune
    · have hu'_not_q_old : u' ∉ u :: rest := by
        simp only [List.mem_cons, not_or]
        exact ⟨hu'_ne_u, hu'_not_rest⟩
      obtain ⟨hq, hU⟩ :=
        hinv.boundary w hwv u' hu'_vert hwu' hu'_not_vis_old hu'_not_q_old
      exact ⟨hq, hU.trans hbestH_le⟩

private lemma repairedMaxEntSearchLoop_spec {A : Type*} [DecidableEq A]
    {Xset : Finset (List A)} {γ : PMF Xset} {κ : ℕ} {v₀ : List A}
    (fuel : ℕ) {visited : Finset (List A)} {queue : List (List A)}
    {bestV : List A} {bestH : ℝ}
    (hinv : SearchInv Xset γ κ v₀ visited queue bestV bestH)
    (hfuel : (prefixTreeVertices Xset).card ≤ visited.card + fuel) :
    let res := repairedMaxEntSearchLoop Xset γ κ fuel visited queue bestV bestH
    SearchInv Xset γ κ v₀ res.1 res.2.1 res.2.2.1 res.2.2.2 ∧
      visited ⊆ res.1 ∧ res.2.1 = [] := by
  induction fuel generalizing visited queue bestV bestH with
  | zero =>
    rw [repairedMaxEntSearchLoop]
    have hvis_eq : visited = prefixTreeVertices Xset :=
      Finset.eq_of_subset_of_card_le hinv.visited_sub (by omega)
    have hq_nil : queue = [] := by
      rw [List.eq_nil_iff_forall_not_mem]
      intro x hx
      exact hinv.queue_disjoint x hx (hvis_eq ▸ hinv.queue_sub x hx)
    exact ⟨hinv, Subset.rfl, hq_nil⟩
  | succ k ih =>
    cases queue with
    | nil =>
      rw [repairedMaxEntSearchLoop]
      exact ⟨hinv, Subset.rfl, rfl⟩
    | cons u rest =>
      have hu_not_vis : u ∉ visited := hinv.queue_disjoint u (List.mem_cons_self ..)
      have hu_vert : u ∈ prefixTreeVertices Xset := hinv.queue_sub u (List.mem_cons_self ..)
      rw [repairedMaxEntSearchLoop, ite_eq_left ⟨hu_not_vis, hu_vert⟩]
      have hinv' := searchInv_step hinv
      have hcard' : (insert u visited).card = visited.card + 1 :=
        Finset.card_insert_of_notMem hu_not_vis
      have hfuel' : (prefixTreeVertices Xset).card ≤ (insert u visited).card + k := by
        change (prefixTreeVertices Xset).card ≤
          (repairedMaxEntSearchStep Xset γ κ visited u rest bestV bestH).1.card + k
        dsimp only [repairedMaxEntSearchStep]
        omega
      obtain ⟨hres_inv, hsub, hq_nil⟩ := ih hinv' hfuel'
      exact ⟨hres_inv, (Finset.subset_insert u visited).trans hsub, hq_nil⟩

private lemma head_mem_visited_repairedMaxEntSearchLoop {A : Type*} [DecidableEq A]
    {Xset : Finset (List A)} {γ : PMF Xset} {κ : ℕ} {v₀ u : List A}
    {fuel : ℕ} {visited : Finset (List A)} {rest : List (List A)}
    {bestV : List A} {bestH : ℝ}
    (hinv : SearchInv Xset γ κ v₀ visited (u :: rest) bestV bestH)
    (hfuel : (prefixTreeVertices Xset).card ≤ visited.card + fuel) :
    u ∈ (repairedMaxEntSearchLoop Xset γ κ fuel visited (u :: rest) bestV bestH).1 := by
  have hu_not_vis : u ∉ visited := hinv.queue_disjoint u (List.mem_cons_self ..)
  have hu_vert : u ∈ prefixTreeVertices Xset := hinv.queue_sub u (List.mem_cons_self ..)
  have hcard_lt : visited.card < (prefixTreeVertices Xset).card :=
    Finset.card_lt_card
      ((Finset.ssubset_iff_of_subset hinv.visited_sub).2 ⟨u, hu_vert, hu_not_vis⟩)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : fuel ≠ 0)
  rw [repairedMaxEntSearchLoop, ite_eq_left ⟨hu_not_vis, hu_vert⟩]
  have hinv' := searchInv_step hinv
  have hcard' : (insert u visited).card = visited.card + 1 :=
    Finset.card_insert_of_notMem hu_not_vis
  have hfuel' : (prefixTreeVertices Xset).card ≤
      (repairedMaxEntSearchStep Xset γ κ visited u rest bestV bestH).1.card + k := by
    dsimp only [repairedMaxEntSearchStep]
    omega
  obtain ⟨-, hsub, -⟩ := repairedMaxEntSearchLoop_spec k hinv' hfuel'
  exact hsub (Finset.mem_insert_self u visited)

private lemma searchInv_init {A : Type*} [DecidableEq A]
    {Xset : Finset (List A)} (γ : PMF Xset) (κ : ℕ) {v₀ : List A}
    (hv₀ : v₀ ∈ prefixTreeVertices Xset) :
    SearchInv Xset γ κ v₀ ∅ [v₀] v₀ ((prefixTreePartition Xset v₀).partitionEntropy γ) where
  visited_sub := Finset.empty_subset _
  queue_sub := fun x hx ↦ by
    rw [List.mem_singleton.1 hx]
    exact hv₀
  queue_disjoint := fun _ _ ↦ Finset.notMem_empty _
  queue_nodup := List.nodup_singleton v₀
  bestV_mem := Finset.mem_insert_self v₀ ∅
  bestH_eq := rfl
  visited_le := fun _ hw ↦ (Finset.notMem_empty _ hw).elim
  boundary := fun _ hw ↦ (Finset.notMem_empty _ hw).elim

/-- The vertex returned by `repairedMaxEntSearch` always lies in `prefixTreeVertices Xset`. -/
theorem repairedMaxEntSearch_mem {A : Type*} [DecidableEq A]
    {Xset : Finset (List A)} (γ : PMF Xset) (κ : ℕ) {v₀ : List A}
    (hv₀ : v₀ ∈ prefixTreeVertices Xset) :
    repairedMaxEntSearch Xset γ κ v₀ ∈ prefixTreeVertices Xset := by
  rw [repairedMaxEntSearch_def]
  obtain ⟨hinv, -, -⟩ := repairedMaxEntSearchLoop_spec (prefixTreeVertices Xset).card
    (searchInv_init γ κ hv₀) (by simp)
  rcases Finset.mem_insert.1 hinv.bestV_mem with heq | hmem
  · rw [heq]; exact hv₀
  · exact hinv.visited_sub hmem

/-- The partition indexed by `repairedMaxEntSearch` belongs to `prefixTreePartitionSet Xset`. -/
theorem prefixTreePartition_repairedMaxEntSearch_mem {A : Type*} [DecidableEq A]
    {Xset : Finset (List A)} (γ : PMF Xset) (κ : ℕ) {v₀ : List A}
    (hv₀ : v₀ ∈ prefixTreeVertices Xset) :
    prefixTreePartition Xset (repairedMaxEntSearch Xset γ κ v₀) ∈
      prefixTreePartitionSet Xset :=
  (mem_prefixTreePartitionSet_iff Xset _).2 ⟨_, repairedMaxEntSearch_mem γ κ hv₀, rfl⟩

/-- **Constructive Repaired Algorithm 4 Optimality**: starting from any
`v₀ ∈ prefixTreeVertices Xset` with positive-block upper bound `κ` across
`prefixTreePartitionSet Xset`, `repairedMaxEntSearch Xset γ κ v₀` returns a vertex whose partition
achieves global maximum entropy in `prefixTreePartitionSet Xset` under `γ`. -/
theorem repairedMaxEntSearch_spec {A : Type*} [DecidableEq A]
    {Xset : Finset (List A)} {γ : PMF Xset} {κ : ℕ} {v₀ : List A}
    (hv₀ : v₀ ∈ prefixTreeVertices Xset)
    (hκ : ∀ P ∈ prefixTreePartitionSet Xset,
      (Finset.univ.filter fun B : P.blocks ↦ P.blockPMF γ B ≠ 0).card ≤ κ) :
    IsMaxEntropyPartitionIn (prefixTreePartitionSet Xset) γ
      (prefixTreePartition Xset (repairedMaxEntSearch Xset γ κ v₀)) := by
  have hinit := searchInv_init γ κ hv₀
  obtain ⟨hinv_f, -, hq_nil⟩ :=
    repairedMaxEntSearchLoop_spec (prefixTreeVertices Xset).card hinit (by simp)
  have hv₀_vis : v₀ ∈ (repairedMaxEntSearchLoop Xset γ κ (prefixTreeVertices Xset).card ∅
      [v₀] v₀ ((prefixTreePartition Xset v₀).partitionEntropy γ)).1 :=
    head_mem_visited_repairedMaxEntSearchLoop hinit (by simp)
  have hopt_all := maxEntPartition_search_optimal ⟨v₀, hv₀_vis⟩ hinv_f.visited_sub γ hκ
    hinv_f.visited_le (fun w hw u hu_not hwu ↦ by
      have hu_q : u ∉ (repairedMaxEntSearchLoop Xset γ κ (prefixTreeVertices Xset).card ∅
          [v₀] v₀ ((prefixTreePartition Xset v₀).partitionEntropy γ)).2.1 := by
        rw [hq_nil]; simp
      exact hinv_f.boundary w hw u hwu.2.1 hwu hu_not hu_q)
  refine ⟨prefixTreePartition_repairedMaxEntSearch_mem γ κ hv₀, fun Q hQ ↦ ?_⟩
  obtain ⟨z, hz, rfl⟩ := (mem_prefixTreePartitionSet_iff Xset Q).1 hQ
  have hz_le := hopt_all z hz
  rwa [hinv_f.bestH_eq, ← repairedMaxEntSearch_def] at hz_le

/-- Non-vacuity witness for `repairedMaxEntSearch` on the Algorithm 4 counterexample:
starting from `[]` with `κ = 4`, `repairedMaxEntSearch` returns a valid prefix-tree vertex whose
partition is a global maximum-entropy partition in `prefixTreePartitionSet alg4CounterexampleXset`
under `alg4CounterexamplePMF`, achieving entropy at least that of `[0]` (and strictly exceeding that
of `[]`). -/
theorem alg4_repairedMaxEntSearch_witness :
    let v_opt := repairedMaxEntSearch alg4CounterexampleXset alg4CounterexamplePMF 4 []
    v_opt ∈ prefixTreeVertices alg4CounterexampleXset ∧
      IsMaxEntropyPartitionIn (prefixTreePartitionSet alg4CounterexampleXset)
        alg4CounterexamplePMF (prefixTreePartition alg4CounterexampleXset v_opt) ∧
      (prefixTreePartition alg4CounterexampleXset [0]).partitionEntropy alg4CounterexamplePMF ≤
        (prefixTreePartition alg4CounterexampleXset v_opt).partitionEntropy
          alg4CounterexamplePMF ∧
      (prefixTreePartition alg4CounterexampleXset []).partitionEntropy alg4CounterexamplePMF <
        (prefixTreePartition alg4CounterexampleXset v_opt).partitionEntropy
          alg4CounterexamplePMF := by
  have hv_nil : ([] : List (Fin 4)) ∈ prefixTreeVertices alg4CounterexampleXset := by decide
  have hv_zero : ([0] : List (Fin 4)) ∈ prefixTreeVertices alg4CounterexampleXset := by decide
  have hv_opt := repairedMaxEntSearch_mem alg4CounterexamplePMF 4 hv_nil
  have hspec := repairedMaxEntSearch_spec hv_nil alg4_card_pos_blocks_le_four
  have hP_zero : prefixTreePartition alg4CounterexampleXset [0] ∈
      prefixTreePartitionSet alg4CounterexampleXset :=
    (mem_prefixTreePartitionSet_iff alg4CounterexampleXset _).2 ⟨[0], hv_zero, rfl⟩
  have hle : (prefixTreePartition alg4CounterexampleXset [0]).partitionEntropy
        alg4CounterexamplePMF ≤
      (prefixTreePartition alg4CounterexampleXset
        (repairedMaxEntSearch alg4CounterexampleXset alg4CounterexamplePMF 4 [])).partitionEntropy
        alg4CounterexamplePMF :=
    hspec.partitionEntropy_le hP_zero
  have hlt : (prefixTreePartition alg4CounterexampleXset []).partitionEntropy
        alg4CounterexamplePMF <
      (prefixTreePartition alg4CounterexampleXset
        (repairedMaxEntSearch alg4CounterexampleXset alg4CounterexamplePMF 4 [])).partitionEntropy
        alg4CounterexamplePMF :=
    lt_of_lt_of_le alg4_literal_prune_unsound.2.2.2.2.2 hle
  exact ⟨hv_opt, hspec, hle, hlt⟩

end QueueSearch

end Algorithm4Search

section ARIMECPosteriorWalkNonVacuity

private lemma boost_row_sum {α : Type*} [DecidableEq α] (B₀ B : α) (p : ℝ≥0∞) :
    ∑ y : Fin 2, p * (if B = B₀ then (if y = 0 then (2 : ℝ≥0∞) / 3 else 1 / 3)
      else (if y = 0 then (1 : ℝ≥0∞) / 3 else 2 / 3)) = p := by
  have h3 : (2 : ℝ≥0∞) / 3 + 1 / 3 = 1 := by
    rw [← ENNReal.add_div, show (2 : ℝ≥0∞) + 1 = 3 from by norm_num,
      ENNReal.div_self (by norm_num) (by norm_num)]
  rw [Fin.sum_univ_two]
  simp only [Fin.isValue, ↓reduceIte, show ((1 : Fin 2) = 0) = False by decide]
  by_cases h : B = B₀
  · simp only [h, ↓reduceIte, ← mul_add, h3, mul_one]
  · simp only [h, ↓reduceIte, ← mul_add]; rw [add_comm ((1 : ℝ≥0∞) / 3), h3, mul_one]

private def boostBlockCoupling {A : Type*} [DecidableEq A]
    (Xset : Finset (List A)) (z : List A) (γ_prev : PMF Xset)
    (B₀ : Finset Xset) (hB₀ : B₀ ∈ (prefixTreePartition Xset z).blocks) :
    PMF ((prefixTreePartition Xset z).blocks × Fin 2) :=
  PMF.ofFintype (fun p ↦ (prefixTreePartition Xset z).blockPMF γ_prev p.1 *
    (if p.1 = ⟨B₀, hB₀⟩ then (if p.2 = 0 then (2 : ℝ≥0∞) / 3 else 1 / 3)
     else (if p.2 = 0 then (1 : ℝ≥0∞) / 3 else 2 / 3))) (by
    rw [Fintype.sum_prod_type]
    simp_rw [boost_row_sum (⟨B₀, hB₀⟩ : (prefixTreePartition Xset z).blocks)]
    exact (tsum_fintype _).symm.trans ((prefixTreePartition Xset z).blockPMF γ_prev).tsum_coe)

private lemma isPMFCoupling_boostBlockCoupling {A : Type*} [DecidableEq A]
    (Xset : Finset (List A)) (z : List A) (γ_prev : PMF Xset)
    (B₀ : Finset Xset) (hB₀ : B₀ ∈ (prefixTreePartition Xset z).blocks) :
    IsPMFCoupling (boostBlockCoupling Xset z γ_prev B₀ hB₀)
      ((prefixTreePartition Xset z).blockPMF γ_prev)
      ((boostBlockCoupling Xset z γ_prev B₀ hB₀).map Prod.snd) :=
  ⟨(PMF.map_fst_eq_iff_fintype _ _).2 fun B ↦ boost_row_sum ⟨B₀, hB₀⟩ B _, rfl⟩

private def boostStep {A : Type*} [DecidableEq A]
    (Xset : Finset (List A)) (z : List A) (γ_prev : PMF Xset)
    (B₀ : Finset Xset) (hB₀ : B₀ ∈ (prefixTreePartition Xset z).blocks) : PMF Xset :=
  posteriorPMF (arimecStepCoupling Xset z γ_prev (boostBlockCoupling Xset z γ_prev B₀ hB₀)
    (isPMFCoupling_boostBlockCoupling Xset z γ_prev B₀ hB₀)) 0

private lemma boostStep_apply {A : Type*} [DecidableEq A]
    (Xset : Finset (List A)) (z : List A) (γ_prev : PMF Xset)
    (B₀ : Finset Xset) (hB₀ : B₀ ∈ (prefixTreePartition Xset z).blocks) (x : Xset) :
    boostStep Xset z γ_prev B₀ hB₀ x =
      γ_prev x * (if x ∈ B₀ then (2 : ℝ≥0∞) / 3 else 1 / 3) *
        (((boostBlockCoupling Xset z γ_prev B₀ hB₀).map Prod.snd) 0)⁻¹ := by
  let P := prefixTreePartition Xset z; let γB := boostBlockCoupling Xset z γ_prev B₀ hB₀
  have hq0 : γB.map Prod.snd 0 ≠ 0 := by
    obtain ⟨B₁, hB₁⟩ := (P.blockPMF γ_prev).support_nonempty
    have hB₁_ne := ((P.blockPMF γ_prev).mem_support_iff B₁).1 hB₁
    have hle : γB (B₁, 0) ≤ γB.map Prod.snd 0 := by
      rw [PMF.map_snd_apply_fintype _ 0]
      exact Finset.single_le_sum (f := fun b ↦ γB (b, 0))
        (fun _ _ ↦ bot_le) (Finset.mem_univ B₁)
    have hne : γB (B₁, 0) ≠ 0 := by
      simp only [γB, boostBlockCoupling, PMF.ofFintype_apply]
      split_ifs <;> exact mul_ne_zero hB₁_ne (by norm_num)
    exact fun h0 ↦ hne (le_antisymm (hle.trans_eq h0) zero_le)
  rw [boostStep, arimecStepCoupling_def, posteriorPMF_apply_of_isPMFCoupling
    (isPMFCoupling_liftBlockCoupling P γ_prev _ (isPMFCoupling_boostBlockCoupling ..)) hq0 x,
    liftBlockCoupling_apply]
  have hγB : γB (P.blockFun x, 0) = P.blockPMF γ_prev (P.blockFun x) *
      (if x ∈ B₀ then (2 : ℝ≥0∞) / 3 else 1 / 3) := by
    simp only [γB, boostBlockCoupling, PMF.ofFintype_apply, Fin.isValue, ↓reduceIte,
      P.blockFun_eq_iff ⟨B₀, hB₀⟩]; rfl
  rw [hγB]; by_cases hγ0 : γ_prev x = 0
  · simp [hγ0]
  · have hle : γ_prev x ≤ P.blockPMF γ_prev (P.blockFun x) := by
      rw [SetPartition.blockPMF_apply, SetPartition.coe_blockFun]
      exact Finset.single_le_sum (fun _ _ ↦ bot_le) (P.mem_blockOf_self x)
    have hB_ne : P.blockPMF γ_prev (P.blockFun x) ≠ 0 :=
      fun h0 ↦ hγ0 (le_antisymm (hle.trans_eq h0) zero_le)
    rw [mul_assoc (γ_prev x), ← mul_assoc (P.blockPMF γ_prev (P.blockFun x))⁻¹,
      ENNReal.inv_mul_cancel hB_ne ((P.blockPMF γ_prev).apply_ne_top _), one_mul]

private lemma boostStep_ne_zero {A : Type*} [DecidableEq A]
    {Xset : Finset (List A)} {z : List A} {γ_prev : PMF Xset}
    (hγ : ∀ x : Xset, γ_prev x ≠ 0) (B₀ : Finset Xset)
    (hB₀ : B₀ ∈ (prefixTreePartition Xset z).blocks) (x : Xset) :
    boostStep Xset z γ_prev B₀ hB₀ x ≠ 0 := by
  rw [boostStep_apply]; exact mul_ne_zero (mul_ne_zero (hγ x) (by split_ifs <;> norm_num))
    (ENNReal.inv_ne_zero.2 (PMF.apply_ne_top _ 0))

private lemma boostStep_ratio {A : Type*} [DecidableEq A]
    (Xset : Finset (List A)) (z : List A) (γ_prev : PMF Xset)
    (B₀ : Finset Xset) (hB₀ : B₀ ∈ (prefixTreePartition Xset z).blocks) (x x' : Xset) :
    (boostStep Xset z γ_prev B₀ hB₀ x).toReal * (γ_prev x').toReal *
        (if x' ∈ B₀ then (2 : ℝ) else 1) =
      (boostStep Xset z γ_prev B₀ hB₀ x').toReal * (γ_prev x).toReal *
        (if x ∈ B₀ then (2 : ℝ) else 1) := by
  have h1 := congrArg ENNReal.toReal (boostStep_apply Xset z γ_prev B₀ hB₀ x)
  have h2 := congrArg ENNReal.toReal (boostStep_apply Xset z γ_prev B₀ hB₀ x')
  simp only [ENNReal.toReal_mul] at h1 h2; rw [h1, h2]
  by_cases hx : x ∈ B₀ <;> by_cases hx' : x' ∈ B₀ <;>
    simp only [hx, hx', ↓reduceIte, ENNReal.toReal_div, ENNReal.toReal_ofNat,
      ENNReal.toReal_one] <;> ring

private lemma boostStep_ne_self {A : Type*} [DecidableEq A]
    {Xset : Finset (List A)} {z : List A} {γ_prev : PMF Xset}
    (hγ : ∀ x : Xset, γ_prev x ≠ 0) {B₀ : Finset Xset}
    (hB₀ : B₀ ∈ (prefixTreePartition Xset z).blocks) {x₀ x₁ : Xset}
    (hx₀ : x₀ ∈ B₀) (hx₁ : x₁ ∉ B₀) : boostStep Xset z γ_prev B₀ hB₀ ≠ γ_prev := fun heq ↦ by
  have hr := boostStep_ratio Xset z γ_prev B₀ hB₀ x₀ x₁
  simp only [heq, hx₀, hx₁, ↓reduceIte, mul_one] at hr
  have hpos := mul_pos (ENNReal.toReal_pos (hγ x₀) (γ_prev.apply_ne_top x₀))
    (ENNReal.toReal_pos (hγ x₁) (γ_prev.apply_ne_top x₁))
  linarith

private lemma blockMassReal_ne_zero_of_full_support {A : Type*} [DecidableEq A]
    {Xset : Finset (List A)} (z : List A) {γ : PMF Xset}
    (hγ : ∀ x : Xset, γ x ≠ 0) {B : Finset Xset} (hB : B.Nonempty) :
    (prefixTreePartition Xset z).blockMassReal γ B ≠ 0 := by
  obtain ⟨x, hx⟩ := hB; have hpos := ENNReal.toReal_pos (hγ x) (γ.apply_ne_top x)
  have hle : (γ x).toReal ≤ (prefixTreePartition Xset z).blockMassReal γ B :=
    Finset.single_le_sum (fun _ _ ↦ ENNReal.toReal_nonneg) hx
  linarith

/-- Unconditional non-vacuity witness for `arimec_walk_posterior_rules`,
`pathPosteriorUpdate_eq_blockMassReal_of_lastVisitSuffix`, and `pathPosteriorUpdate_ops_le` on a
4-sequence multi-branch prefix tree over `Fin 2`. -/
theorem arimec_posterior_walk_nonvacuity_witness :
    let Xset : Finset (List (Fin 2)) := { [0, 0], [0, 1], [1, 0], [1, 1] }
    let globalWalk : List (List (Fin 2)) := [[1], [], [0]]
    let v : List (Fin 2) := [0]; let u : List (Fin 2) := [1]; let uAdj : List (Fin 2) := [0, 0]
    let γ₀ : PMF Xset := @PMF.uniformFintype Xset _ ⟨⟨[0, 0], by decide⟩⟩
    ∃ (γ₁ γ₂ γ₃ : PMF Xset),
      let γGlobal := [γ₀, γ₁, γ₂, γ₃]
      let curr_v := fun B ↦ (prefixTreePartition Xset v).blockMassReal γ₃ B
      let prevTable := fun x B ↦ (prefixTreePartition Xset x).blockMassReal
        (lastVisitPosterior globalWalk γGlobal γ₀ x) B
      IsPrefixTreeWalk Xset globalWalk ∧ globalWalk.Nodup ∧ 2 ≤ globalWalk.length ∧
      v ∈ prefixTreeVertices Xset ∧ u ∈ prefixTreeVertices Xset ∧ v ≠ u ∧
      ArePrefixTreeNeighbors Xset v uAdj ∧ uAdj ∉ globalWalk ∧
      List.Forall₂ (fun z p ↦ IsARIMECPosteriorStep.{0, 0} Xset z p.1 p.2)
        globalWalk (γGlobal.zip γGlobal.tail) ∧
      γ₁ ≠ γ₀ ∧ γ₂ ≠ γ₁ ∧ γ₃ ≠ γ₂ ∧ γ₃ ≠ γ₀ ∧
      (prefixTreePartition Xset v).blockMassReal γ₀ (directionalBlock Xset v uAdj) ≠ 0 ∧
      List.IsChain (fun w₁ w₂ ↦ (prefixTreePartition Xset w₁).blockMassReal
        (lastVisitPosterior globalWalk γGlobal γ₀ w₂) (directionalBlock Xset w₁ w₂) ≠ 0)
        (prefixTreePath v u) ∧
      (prefixTreePartition Xset uAdj).blockMassReal γ₃ (directionalBlock Xset uAdj v) =
        1 - (prefixTreePartition Xset v).blockMassReal γ₃ (directionalBlock Xset v uAdj) ∧
      (∀ B' ∈ (prefixTreePartition Xset uAdj).blocks, B' ≠ directionalBlock Xset uAdj v →
        (prefixTreePartition Xset uAdj).blockMassReal γ₃ B' =
          (prefixTreePartition Xset uAdj).blockMassReal γ₀ B' *
            ((1 - (prefixTreePartition Xset uAdj).blockMassReal γ₃ (directionalBlock Xset uAdj v)) /
              (prefixTreePartition Xset v).blockMassReal γ₀ (directionalBlock Xset v uAdj))) ∧
      (∀ B ∈ (prefixTreePartition Xset u).blocks,
        pathPosteriorUpdate Xset v u curr_v prevTable B =
          (prefixTreePartition Xset u).blockMassReal γ₃ B) ∧
      pathPosteriorOps Xset v u ≤ 4 * (2 * 2 + 1) * (Fintype.card (Fin 2) + 2) := by
  intro Xset globalWalk v u uAdj γ₀
  let x00 : Xset := ⟨[0, 0], by decide⟩; let x10 : Xset := ⟨[1, 0], by decide⟩
  let x11 : Xset := ⟨[1, 1], by decide⟩
  let B₁ := extBlock Xset [1, 0]
  have hB₁ : B₁ ∈ (prefixTreePartition Xset [1]).blocks := by decide
  let B₂ := extBlock Xset [0]
  have hB₂ : B₂ ∈ (prefixTreePartition Xset []).blocks := by decide
  let B₃ := extBlock Xset [0, 0]
  have hB₃ : B₃ ∈ (prefixTreePartition Xset [0]).blocks := by decide
  let γ₁ := boostStep Xset [1] γ₀ B₁ hB₁; let γ₂ := boostStep Xset [] γ₁ B₂ hB₂
  let γ₃ := boostStep Xset [0] γ₂ B₃ hB₃
  have hγ₀_nz : ∀ x : Xset, γ₀ x ≠ 0 := fun x ↦ by
    dsimp [γ₀]; exact ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)
  have hγ₁_nz := boostStep_ne_zero hγ₀_nz B₁ hB₁; have hγ₂_nz := boostStep_ne_zero hγ₁_nz B₂ hB₂
  have hγ₃_nz := boostStep_ne_zero hγ₂_nz B₃ hB₃
  have hwalk : IsPrefixTreeWalk Xset globalWalk := ⟨by decide, by decide,
    List.isChain_cons_cons.2 ⟨⟨by decide, by decide, Or.inr ⟨by decide, by decide⟩⟩,
      List.isChain_cons_cons.2 ⟨⟨by decide, by decide, Or.inl ⟨by decide, by decide⟩⟩,
        List.isChain_singleton _⟩⟩⟩
  have hadj : ArePrefixTreeNeighbors Xset v uAdj :=
    ⟨by decide, by decide, Or.inl ⟨by decide, by decide⟩⟩
  have hsteps : List.Forall₂ (fun z p ↦ IsARIMECPosteriorStep.{0, 0} Xset z p.1 p.2)
      globalWalk ([γ₀, γ₁, γ₂, γ₃].zip [γ₀, γ₁, γ₂, γ₃].tail) :=
    .cons (isARIMECPosteriorStep_posteriorPMF_arimecStepCoupling Xset [1] γ₀ _ _ 0)
      (.cons (isARIMECPosteriorStep_posteriorPMF_arimecStepCoupling Xset [] γ₁ _ _ 0)
        (.cons (isARIMECPosteriorStep_posteriorPMF_arimecStepCoupling Xset [0] γ₂ _ _ 0) .nil))
  have hne30 : γ₃ ≠ γ₀ := fun heq ↦ by
    have hr1 := boostStep_ratio Xset [1] γ₀ B₁ hB₁ x00 x11
    have hr2 := boostStep_ratio Xset [] γ₁ B₂ hB₂ x00 x11
    have hr3 := boostStep_ratio Xset [0] γ₂ B₃ hB₃ x00 x11
    simp only [show x00 ∉ B₁ from by decide, show x11 ∉ B₁ from by decide,
      show x00 ∈ B₂ from by decide, show x11 ∉ B₂ from by decide, show x00 ∈ B₃ from by decide,
      show x11 ∉ B₃ from by decide, ↓reduceIte, mul_one] at hr1 hr2 hr3
    have h0eq : (γ₀ x00).toReal = (γ₀ x11).toReal := rfl
    have h1eq : (γ₁ x00).toReal = (γ₁ x11).toReal := mul_right_cancel₀
      (ENNReal.toReal_pos (hγ₀_nz x00) (γ₀.apply_ne_top x00)).ne'
      (by dsimp [γ₁]; rw [h0eq] at hr1; exact hr1)
    have h2eq : (γ₂ x00).toReal = 2 * (γ₂ x11).toReal := mul_right_cancel₀
      (ENNReal.toReal_pos (hγ₁_nz x11) (γ₁.apply_ne_top x11)).ne'
      (by dsimp [γ₂]; rw [h1eq] at hr2; linarith)
    have h3eq : (γ₃ x00).toReal = 4 * (γ₃ x11).toReal := mul_right_cancel₀
      (ENNReal.toReal_pos (hγ₂_nz x11) (γ₂.apply_ne_top x11)).ne'
      (by dsimp [γ₃]; rw [h2eq] at hr3; linarith)
    rw [heq, h0eq] at h3eq
    linarith [ENNReal.toReal_pos (hγ₀_nz x00) (γ₀.apply_ne_top x00)]
  have hadj_nz := blockMassReal_ne_zero_of_full_support v hγ₀_nz
    (B := directionalBlock Xset v uAdj) ⟨x00, by decide⟩
  have hrules := arimec_walk_posterior_rules hadj hwalk (by decide) (by decide) rfl rfl hsteps
  have hprev_nz : List.IsChain (fun w₁ w₂ ↦ (prefixTreePartition Xset w₁).blockMassReal
      (lastVisitPosterior globalWalk [γ₀, γ₁, γ₂, γ₃] γ₀ w₂) (directionalBlock Xset w₁ w₂) ≠ 0)
      (prefixTreePath v u) := by
    rw [show prefixTreePath v u = [[0], [], [1]] from by decide, List.isChain_cons_cons]
    refine ⟨blockMassReal_ne_zero_of_full_support [0] (fun x ↦ ?_)
        (B := directionalBlock Xset [0] []) ⟨x11, by decide⟩,
      List.isChain_cons_cons.2 ⟨blockMassReal_ne_zero_of_full_support [] (fun x ↦ ?_)
        (B := directionalBlock Xset [] [1]) ⟨x11, by decide⟩, List.isChain_singleton _⟩⟩
    · obtain ⟨k, hk, _, hget, _, hpost⟩ :=
        lastVisitPosterior_of_mem γ₀ (globalWalk := globalWalk)
          (γGlobal := [γ₀, γ₁, γ₂, γ₃]) rfl (x := []) (by decide)
      have hk3 : k < 3 := hk
      have hk1 : k = 1 := by
        rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
        · cases hget
        · rfl
        · cases hget
      subst hk1; rw [hpost]; exact hγ₂_nz x
    · obtain ⟨k, hk, _, hget, _, hpost⟩ :=
        lastVisitPosterior_of_mem γ₀ (globalWalk := globalWalk)
          (γGlobal := [γ₀, γ₁, γ₂, γ₃]) rfl (x := [1]) (by decide)
      have hk3 : k < 3 := hk
      have hk0 : k = 0 := by
        rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
        · rfl
        · cases hget
        · cases hget
      subst hk0; rw [hpost]; exact hγ₁_nz x
  exact ⟨γ₁, γ₂, γ₃, hwalk, by decide, by decide, by decide, by decide, by decide, hadj,
    by decide, hsteps,
    boostStep_ne_self hγ₀_nz hB₁ (x₀ := x10) (x₁ := x00) (by decide) (by decide),
    boostStep_ne_self hγ₁_nz hB₂ (x₀ := x00) (x₁ := x11) (by decide) (by decide),
    boostStep_ne_self hγ₂_nz hB₃ (x₀ := x00) (x₁ := x11) (by decide) (by decide),
    hne30, hadj_nz, hprev_nz, hrules.1, hrules.2 hadj_nz,
    pathPosteriorUpdate_eq_blockMassReal_of_lastVisitSuffix (by decide) (by decide) hwalk
      (by decide) rfl hsteps (fun _ _ ↦ rfl) (fun _ _ _ _ _ ↦ rfl) hprev_nz,
    pathPosteriorUpdate_ops_le (Xset := Xset) (n := 2) (by decide) (by decide) (by decide)⟩

end ARIMECPosteriorWalkNonVacuity

end Papers.arxiv_2405_19540

end
