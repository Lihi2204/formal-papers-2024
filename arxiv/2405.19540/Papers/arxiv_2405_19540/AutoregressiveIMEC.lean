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

public import Papers.arxiv_2405_19540.CouplingAndPartitions

/-!
# Autoregressive Iterative Minimum-Entropy Coupling, Prefix Tree Partitions, and Pruning Bounds

Formalization of the autoregressive iterative minimum-entropy coupling framework (ARIMEC), prefix
tree partitions, lazy Bayes posterior update rules, and maximum-entropy partition search pruning
bounds of Sokota, Sam, Schroeder de Witt, Compton, Foerster, and Kolter, *Computing Low-Entropy
Couplings for Large-Support Distributions* (`arXiv:2405.19540v1`):

1. **Prefixes, Immediate Extensions, and Prefix Trees**:
   sequence prefix relation $v \sqsubset v'$, immediate extension relation ($v \sqsubset c$ with
   $|c| = |v| + 1$), prefix tree vertex set $\mathbb{V}$ and directed edge set $\mathbb{E}$ for a
   finite set of sequences $\mathbb{X}$, undirected tree adjacency, and directional reachable vertex
   subsets $\mathbb{V}_{v \to u}$.
2. **Prefix Tree Partition Set and ARIMEC**:
   child extension blocks $\mathbb{B}_{c \sqsubset}$, non-extension blocks
   $\mathbb{B}_{v \not\sqsubset}$, exact-match blocks $\mathbb{B}_{v =}$, vertex-induced partitions
   $\mathcal{P}_v$, the prefix tree partition set $\mathfrak{P} = \{\mathcal{P}_v \mid v \in
   \mathbb{V}\}$, directional blocks $\mathbb{B}_{v \to u}$, and one-step ARIMEC couplings.
3. **Posterior Updates Along Prefix Tree Edges**:
   complementarity of $\mathbb{B}_{u \to v}$ and $\mathbb{B}_{v \to u}$ for adjacent vertices
   $v, u$, the complement rule $\gamma(\mathbb{B}_{u \to v}) = 1 - \gamma(\mathbb{B}_{v \to u})$,
   decomposition of $\mathbb{B}_{v \to u}$ into $\mathcal{P}_u \setminus \{\mathbb{B}_{u \to v}\}$,
   constancy of likelihood ratios on $\mathbb{B}_{v \to u}$ under partition-lifted posterior updates
   at vertices $w \notin \mathbb{V}_{v \to u}$, the proportionality update rule for
   $\mathbb{B}' \in \mathcal{P}_u \setminus \{\mathbb{B}_{u \to v}\}$, and block update complexity
   bounds along tree paths.
4. **Entropy Upper Bound and Maximum-Entropy Partition Pruning**:
   the upper-bound function
   $\mathcal{U}(\kappa, q) = -q \log q - (1 - q) \log \frac{1 - q}{\kappa - 1}$, its antitonicity on
   $[1/\kappa, 1]$, the Shannon entropy upper bound $\mathcal{H}(\mu) \le \mathcal{U}(\kappa, q)$
   for distributions with support size at most $\kappa$ and $1/\kappa \le q \le \mu(x^\ast)$,
   monotonicity of directional blocks $\mathbb{B}_{u \to v} \subseteq \mathbb{B}_{u' \to v}$ for
   $u' \in \mathbb{V}_{v \to u}$, the subtree partition-entropy pruning bound, and soundness of the
   maximum-entropy partition search pruning condition.

## Main declarations

- `Papers.arxiv_2405_19540.IsSeqPrefix`, `Papers.arxiv_2405_19540.IsImmediateExtension`,
  `Papers.arxiv_2405_19540.prefixTreeVertices`, `Papers.arxiv_2405_19540.prefixTreeEdges`,
  `Papers.arxiv_2405_19540.ArePrefixTreeNeighbors`,
  `Papers.arxiv_2405_19540.prefixTreeReachable`.
- `Papers.arxiv_2405_19540.extBlock`, `Papers.arxiv_2405_19540.nonExtBlock`,
  `Papers.arxiv_2405_19540.eqBlock`, `Papers.arxiv_2405_19540.prefixTreeRawBlocks`,
  `Papers.arxiv_2405_19540.prefixTreePartition`,
  `Papers.arxiv_2405_19540.prefixTreePartitionSet`,
  `Papers.arxiv_2405_19540.directionalBlock`,
  `Papers.arxiv_2405_19540.arimecStepCoupling`,
  `Papers.arxiv_2405_19540.isPMFCoupling_arimecStepCoupling`.
- `Papers.arxiv_2405_19540.directionalBlock_symm_eq_sdiff`,
  `Papers.arxiv_2405_19540.blockMassReal_directionalBlock_symm`,
  `Papers.arxiv_2405_19540.biUnion_erase_directionalBlock_eq`,
  `Papers.arxiv_2405_19540.directionalBlock_subset_of_mem_prefixTreeReachable`,
  `Papers.arxiv_2405_19540.IsProportionalOnBlock`,
  `Papers.arxiv_2405_19540.isProportionalOnBlock_posteriorPMF_liftBlockCoupling`,
  `Papers.arxiv_2405_19540.blockMassReal_eq_of_isProportionalOnBlock`,
  `Papers.arxiv_2405_19540.card_prefixTreePartition_blocks_le`,
  `Papers.arxiv_2405_19540.path_prefixTreePartition_block_updates_le`.
- `Papers.arxiv_2405_19540.entropyUpperBound`,
  `Papers.arxiv_2405_19540.entropyUpperBound_antitoneOn`,
  `Papers.arxiv_2405_19540.pmfShannonEntropyReal_le_entropyUpperBound`,
  `Papers.arxiv_2405_19540.pmfShannonEntropyReal_le_entropyUpperBound_of_card_le`,
  `Papers.arxiv_2405_19540.partitionEntropy_le_entropyUpperBound_of_mem_prefixTreeReachable`,
  `Papers.arxiv_2405_19540.maxEntPartition_prune_sound`.

## Source correspondence

In `uai2024-template.tex`:
- Section 4.1 (Definitions 4.1–4.3, lines 391–408): `IsSeqPrefix`, `IsImmediateExtension`,
  `isImmediateExtension_iff_exists_snoc`, `existsUnique_isImmediateExtension_prefix`,
  `prefixTreeVertices`, `prefixTreeEdges`, `ArePrefixTreeNeighbors`, `prefixTreeReachable`,
  `mem_prefixTreeReachable_of_child`, `mem_prefixTreeReachable_of_parent`.
- Section 4.1 (Definitions 4.4–4.5, lines 412–431): `extBlock`,
  `nonExtBlock`, `eqBlock`, `prefixTreeRawBlocks`, `prefixTreePartition`,
  `prefixTreePartitionSet`, `directionalBlock`, `arimecStepCoupling`,
  `isPMFCoupling_arimecStepCoupling`.
- Section 4.2 and Appendix B.5 (Proposition 4.1, and Lemma B.2, lines 466–479, 832–861):
  `directionalBlock_symm_eq_sdiff`,
  `blockMass_directionalBlock_add_symm`, `blockMassReal_directionalBlock_symm`,
  `subset_directionalBlock_of_mem_blocks_ne`, `biUnion_erase_directionalBlock_eq`,
  `IsProportionalOnBlock`, `isProportionalOnBlock_posteriorPMF_liftBlockCoupling`,
  `blockMassReal_mul_eq_of_isProportionalOnBlock`, `blockMassReal_eq_of_isProportionalOnBlock`,
  `card_prefixTreePartition_blocks_le`, `path_prefixTreePartition_block_updates_le`.
- Section 4.2 and Appendix B.6 (Proposition 4.2, Algorithm 4, and Lemma B.3, lines 481–525,
  863–936):
  `entropyUpperBound`, `entropyUpperBound_piecewise`, `entropyUpperBound_antitoneOn`,
  `pmfShannonEntropyReal_le_entropyUpperBound`,
  `pmfShannonEntropyReal_le_entropyUpperBound_of_card_le`,
  `directionalBlock_subset_of_mem_prefixTreeReachable`,
  `blockMassReal_directionalBlock_le_of_mem_prefixTreeReachable`,
  `partitionEntropy_le_entropyUpperBound_of_mem_prefixTreeReachable`,
  `maxEntPartition_prune_sound`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set InformationTheory

namespace Papers.arxiv_2405_19540

/-! ## Section 4.1: Prefixes, Immediate Extensions, and Prefix Trees -/

section PrefixTree

variable {A : Type*}

/-- Sequence prefix relation $v \sqsubset v'$: list $v$ is a prefix of list $v'$, equivalently $v'$
is an extension of $v$. -/
def IsSeqPrefix (v v' : List A) : Prop :=
  v <+: v'

/-- Definitional unfolding of `IsSeqPrefix`. -/
lemma isSeqPrefix_def (v v' : List A) :
    IsSeqPrefix v v' = (v <+: v') := rfl

/-- Characterization of `IsSeqPrefix` as `List.IsPrefix`. -/
@[simp, grind =]
lemma isSeqPrefix_iff (v v' : List A) :
    IsSeqPrefix v v' ↔ v <+: v' := Iff.rfl

/-- Every sequence is a prefix of itself. -/
theorem isSeqPrefix_refl (v : List A) : IsSeqPrefix v v :=
  List.prefix_refl v

/-- The empty sequence is a prefix of every sequence. -/
theorem nil_isSeqPrefix (v : List A) : IsSeqPrefix [] v :=
  List.nil_prefix

/-- Transitivity of the sequence prefix relation. -/
theorem IsSeqPrefix.trans {u v w : List A} (huv : IsSeqPrefix u v) (hvw : IsSeqPrefix v w) :
    IsSeqPrefix u w :=
  List.IsPrefix.trans huv hvw

/-- Antisymmetry of the sequence prefix relation. -/
theorem IsSeqPrefix.antisymm {u v : List A} (huv : IsSeqPrefix u v) (hvu : IsSeqPrefix v u) :
    u = v :=
  huv.eq_of_length (le_antisymm huv.length_le hvu.length_le)

/-- Two prefixes of a common sequence $w$ are comparable under `<+:`. -/
theorem isSeqPrefix_or_isSeqPrefix_of_isSeqPrefix {u v w : List A}
    (huw : u <+: w) (hvw : v <+: w) : u <+: v ∨ v <+: u := by
  induction u generalizing v w with
  | nil => exact Or.inl List.nil_prefix
  | cons a u' ih =>
    cases v with
    | nil => exact Or.inr List.nil_prefix
    | cons b v' =>
      cases w with
      | nil => cases List.prefix_nil.1 huw
      | cons c w' =>
        obtain ⟨rfl, huw'⟩ := List.cons_prefix_cons.1 huw
        obtain ⟨hbc, hvw'⟩ := List.cons_prefix_cons.1 hvw
        subst hbc
        rcases ih huw' hvw' with h | h
        · exact Or.inl (List.cons_prefix_cons.2 ⟨rfl, h⟩)
        · exact Or.inr (List.cons_prefix_cons.2 ⟨rfl, h⟩)

/-- If $v \sqsubset w$, taking the first $|v|$ characters of $w$ recovers $v$. -/
theorem IsSeqPrefix.take_length_eq {v w : List A} (h : v <+: w) :
    w.take v.length = v := by
  rcases h with ⟨t, rfl⟩
  exact List.take_left

/-- A sequence $c$ is an immediate extension of $v$ (and $v$ is the immediate prefix of $c$) if
$v \sqsubset c$ and $c$ is one character longer than $v$. -/
def IsImmediateExtension (v c : List A) : Prop :=
  v <+: c ∧ c.length = v.length + 1

/-- Definitional unfolding of `IsImmediateExtension`. -/
lemma isImmediateExtension_def (v c : List A) :
    IsImmediateExtension v c = (v <+: c ∧ c.length = v.length + 1) := rfl

/-- Characterization of `IsImmediateExtension`. -/
@[simp, grind =]
lemma isImmediateExtension_iff (v c : List A) :
    IsImmediateExtension v c ↔ v <+: c ∧ c.length = v.length + 1 := Iff.rfl

/-- An immediate extension of $v$ has $v$ as a prefix. -/
lemma IsImmediateExtension.isPrefix {v c : List A} (h : IsImmediateExtension v c) :
    v <+: c := h.1

/-- An immediate extension of $v$ has length $|v| + 1$. -/
lemma IsImmediateExtension.length_eq {v c : List A} (h : IsImmediateExtension v c) :
    c.length = v.length + 1 := h.2

/-- A sequence is distinct from any of its immediate extensions. -/
lemma IsImmediateExtension.ne {v c : List A} (h : IsImmediateExtension v c) :
    v ≠ c := fun heq ↦ by
  have hlen := h.2
  rw [heq] at hlen
  omega

/-- An immediate extension $c$ of $v$ is never a prefix of $v$. -/
theorem not_isSeqPrefix_of_isImmediateExtension {v c : List A}
    (h : IsImmediateExtension v c) : ¬ c <+: v := fun hcv ↦ by
  have hle := hcv.length_le
  have hlen := h.2
  omega

/-- Appending a single character $a$ to $v$ yields an immediate extension of $v$. -/
theorem isImmediateExtension_snoc (v : List A) (a : A) :
    IsImmediateExtension v (v ++ [a]) :=
  ⟨⟨[a], rfl⟩, by simp⟩

/-- A sequence $c$ is an immediate extension of $v$ if and only if $c = v \mathbin{+\!\!+} [a]$ for
some character $a \in \Sigma_0$. -/
theorem isImmediateExtension_iff_exists_snoc (v c : List A) :
    IsImmediateExtension v c ↔ ∃ a : A, c = v ++ [a] := by
  refine ⟨fun ⟨⟨t, hvt⟩, hlen⟩ ↦ ?_, fun ⟨a, ha⟩ ↦ ha ▸ isImmediateExtension_snoc v a⟩
  subst hvt
  rw [List.length_append] at hlen
  have ht : t.length = 1 := by omega
  rcases List.length_eq_one_iff.1 ht with ⟨a, rfl⟩
  exact ⟨a, rfl⟩

/-- When $v \sqsubset w$ and $v \ne w$, `w.take (v.length + 1)` is an immediate extension of $v$
that is a prefix of $w$. -/
theorem isImmediateExtension_take_of_prefix_ne {v w : List A}
    (hvw : v <+: w) (hne : v ≠ w) :
    IsImmediateExtension v (w.take (v.length + 1)) ∧ w.take (v.length + 1) <+: w := by
  rcases hvw with ⟨t, rfl⟩
  cases t with
  | nil => exact (hne (List.append_nil v).symm).elim
  | cons a t' =>
    have htake : (v ++ a :: t').take (v.length + 1) = v ++ [a] := by
      have hassoc : v ++ a :: t' = (v ++ [a]) ++ t' := by simp
      have hlen : (v ++ [a]).length = v.length + 1 := by simp
      rw [hassoc, ← hlen, List.take_left]
    rw [htake]
    exact ⟨isImmediateExtension_snoc v a, ⟨t', by simp⟩⟩

/-- If $v \sqsubset w$ and $v \ne w$, there is a unique immediate extension $c$ of $v$ such that
$c \sqsubset w$, namely `w.take (v.length + 1)`. -/
theorem existsUnique_isImmediateExtension_prefix {v w : List A}
    (hvw : v <+: w) (hne : v ≠ w) :
    ∃! c : List A, IsImmediateExtension v c ∧ c <+: w := by
  refine ⟨w.take (v.length + 1), isImmediateExtension_take_of_prefix_ne hvw hne,
    fun c ⟨hc, hcw⟩ ↦ ?_⟩
  rw [← hc.2, IsSeqPrefix.take_length_eq hcw]

/-- If $c$ is an immediate extension of $v$ and $c \sqsubset w$, then
`w.take (v.length + 1) = c`. -/
theorem take_length_add_one_eq_of_isImmediateExtension {v c w : List A}
    (hvc : IsImmediateExtension v c) (hcw : c <+: w) :
    w.take (v.length + 1) = c := by
  rw [← hvc.2, IsSeqPrefix.take_length_eq hcw]

variable [DecidableEq A]

/-- The vertex set $\mathbb{V} = \{v \sqsubset x \mid x \in \mathbb{X}\}$ of the prefix tree of a
finite set of sequences $\mathbb{X}$. -/
def prefixTreeVertices (Xset : Finset (List A)) : Finset (List A) :=
  Xset.biUnion fun x ↦ x.inits.toFinset

/-- Definitional unfolding of `prefixTreeVertices`. -/
lemma prefixTreeVertices_def (Xset : Finset (List A)) :
    prefixTreeVertices Xset = Xset.biUnion fun x ↦ x.inits.toFinset := rfl

/-- A sequence $v$ belongs to `prefixTreeVertices Xset` if and only if $v$ is a prefix of some
$x \in \mathbb{X}$. -/
@[simp, grind =]
theorem mem_prefixTreeVertices_iff (Xset : Finset (List A)) (v : List A) :
    v ∈ prefixTreeVertices Xset ↔ ∃ x ∈ Xset, v <+: x := by
  simp [prefixTreeVertices_def, List.mem_inits]

/-- Every element $x \in \mathbb{X}$ is a vertex of `prefixTreeVertices Xset`. -/
theorem mem_prefixTreeVertices_of_mem {Xset : Finset (List A)} {x : List A} (hx : x ∈ Xset) :
    x ∈ prefixTreeVertices Xset :=
  (mem_prefixTreeVertices_iff Xset x).2 ⟨x, hx, List.prefix_refl x⟩

/-- The prefix tree vertex set is downward closed under taking prefixes. -/
theorem mem_prefixTreeVertices_of_prefix {Xset : Finset (List A)} {v u : List A}
    (hvu : v <+: u) (hu : u ∈ prefixTreeVertices Xset) :
    v ∈ prefixTreeVertices Xset := by
  rcases (mem_prefixTreeVertices_iff Xset u).1 hu with ⟨x, hx, hux⟩
  exact (mem_prefixTreeVertices_iff Xset v).2 ⟨x, hx, hvu.trans hux⟩

/-- Decidability of `IsImmediateExtension`. -/
instance instDecidableRelIsImmediateExtension : DecidableRel (@IsImmediateExtension A) :=
  fun _ _ ↦ instDecidableAnd

/-- The directed edge set
$\mathbb{E} = \{(v, c) \in \mathbb{V} \times \mathbb{V} \mid \mathrm{IsImmediateExtension}(v, c)\}$
of the prefix tree of $\mathbb{X}$. -/
def prefixTreeEdges (Xset : Finset (List A)) : Finset (List A × List A) :=
  (prefixTreeVertices Xset ×ˢ prefixTreeVertices Xset).filter
    fun e ↦ IsImmediateExtension e.1 e.2

/-- Definitional unfolding of `prefixTreeEdges`. -/
lemma prefixTreeEdges_def (Xset : Finset (List A)) :
    prefixTreeEdges Xset =
      (prefixTreeVertices Xset ×ˢ prefixTreeVertices Xset).filter
        fun e ↦ IsImmediateExtension e.1 e.2 := rfl

/-- Membership characterization for `prefixTreeEdges Xset`. -/
@[simp, grind =]
theorem mem_prefixTreeEdges_iff (Xset : Finset (List A)) (v c : List A) :
    (v, c) ∈ prefixTreeEdges Xset ↔
      v ∈ prefixTreeVertices Xset ∧ c ∈ prefixTreeVertices Xset ∧ IsImmediateExtension v c := by
  rw [prefixTreeEdges_def, Finset.mem_filter, Finset.mem_product, and_assoc]

/-- Two vertices $v, u \in \mathbb{V}$ are neighbors in the prefix tree of $\mathbb{X}$ if either
$(v, u) \in \mathbb{E}$ or $(u, v) \in \mathbb{E}$. -/
def ArePrefixTreeNeighbors (Xset : Finset (List A)) (v u : List A) : Prop :=
  v ∈ prefixTreeVertices Xset ∧ u ∈ prefixTreeVertices Xset ∧
    (IsImmediateExtension v u ∨ IsImmediateExtension u v)

/-- Definitional unfolding of `ArePrefixTreeNeighbors`. -/
lemma arePrefixTreeNeighbors_def (Xset : Finset (List A)) (v u : List A) :
    ArePrefixTreeNeighbors Xset v u =
      (v ∈ prefixTreeVertices Xset ∧ u ∈ prefixTreeVertices Xset ∧
        (IsImmediateExtension v u ∨ IsImmediateExtension u v)) := rfl

/-- Characterization of `ArePrefixTreeNeighbors`. -/
@[simp, grind =]
lemma arePrefixTreeNeighbors_iff (Xset : Finset (List A)) (v u : List A) :
    ArePrefixTreeNeighbors Xset v u ↔
      v ∈ prefixTreeVertices Xset ∧ u ∈ prefixTreeVertices Xset ∧
        (IsImmediateExtension v u ∨ IsImmediateExtension u v) := Iff.rfl

/-- Symmetry of the prefix tree neighbor relation. -/
theorem ArePrefixTreeNeighbors.symm {Xset : Finset (List A)} {v u : List A}
    (h : ArePrefixTreeNeighbors Xset v u) : ArePrefixTreeNeighbors Xset u v :=
  ⟨h.2.1, h.1, h.2.2.symm⟩

/-- Adjacent vertices in the prefix tree are distinct. -/
theorem ArePrefixTreeNeighbors.ne {Xset : Finset (List A)} {v u : List A}
    (h : ArePrefixTreeNeighbors Xset v u) : v ≠ u := by
  rcases h.2.2 with hvu | huv
  · exact hvu.ne
  · exact huv.ne.symm

/-- Directional reachable vertex subset $\mathbb{V}_{v \to u} \subseteq \mathbb{V} \setminus \{v\}$
consisting of vertices reachable from $v$ via tree paths passing through $u$. -/
def prefixTreeReachable (Xset : Finset (List A)) (v u : List A) : Finset (List A) :=
  if u <+: v then
    (prefixTreeVertices Xset).filter fun u' ↦ ¬ v.take (u.length + 1) <+: u'
  else
    (prefixTreeVertices Xset).filter fun u' ↦ u <+: u'

/-- Definitional unfolding of `prefixTreeReachable`. -/
lemma prefixTreeReachable_def (Xset : Finset (List A)) (v u : List A) :
    prefixTreeReachable Xset v u =
      if u <+: v then
        (prefixTreeVertices Xset).filter fun u' ↦ ¬ v.take (u.length + 1) <+: u'
      else
        (prefixTreeVertices Xset).filter fun u' ↦ u <+: u' := rfl

/-- Every vertex in `prefixTreeReachable Xset v u` belongs to `prefixTreeVertices Xset`. -/
theorem mem_prefixTreeVertices_of_mem_prefixTreeReachable {Xset : Finset (List A)}
    {v u u' : List A} (hu' : u' ∈ prefixTreeReachable Xset v u) :
    u' ∈ prefixTreeVertices Xset := by
  rw [prefixTreeReachable_def] at hu'
  split_ifs at hu' with huv <;> exact (Finset.mem_filter.1 hu').1

/-- The base vertex $v$ never belongs to $\mathbb{V}_{v \to u}$. -/
@[simp]
theorem not_mem_prefixTreeReachable_self (Xset : Finset (List A)) (v u : List A) :
    v ∉ prefixTreeReachable Xset v u := by
  rw [prefixTreeReachable_def]
  split_ifs with huv
  · simp [List.take_prefix]
  · simp [huv]

/-- Every vertex $u' \in \mathbb{V}_{v \to u}$ is distinct from $v$. -/
theorem ne_of_mem_prefixTreeReachable {Xset : Finset (List A)} {v u u' : List A}
    (hu' : u' ∈ prefixTreeReachable Xset v u) : u' ≠ v := by
  rintro rfl
  exact not_mem_prefixTreeReachable_self Xset u' u hu'

/-- When $u$ is an immediate extension (child) of $v$, $\mathbb{V}_{v \to u}$ is the subtree
$\{u' \in \mathbb{V} \mid u \sqsubset u'\}$ rooted at $u$. -/
theorem mem_prefixTreeReachable_of_child {Xset : Finset (List A)} {v u u' : List A}
    (h : IsImmediateExtension v u) :
    u' ∈ prefixTreeReachable Xset v u ↔ u' ∈ prefixTreeVertices Xset ∧ u <+: u' := by
  rw [prefixTreeReachable_def, ite_eq_right (not_isSeqPrefix_of_isImmediateExtension h),
    Finset.mem_filter]

/-- When $u$ is the immediate prefix (parent) of $v$, $\mathbb{V}_{v \to u}$ is the complement
$\{u' \in \mathbb{V} \mid v \not\sqsubset u'\}$ of the subtree rooted at $v$. -/
theorem mem_prefixTreeReachable_of_parent {Xset : Finset (List A)} {v u u' : List A}
    (h : IsImmediateExtension u v) :
    u' ∈ prefixTreeReachable Xset v u ↔ u' ∈ prefixTreeVertices Xset ∧ ¬ v <+: u' := by
  rw [prefixTreeReachable_def, ite_eq_left h.1, ← h.2, List.take_length, Finset.mem_filter]

/-- When $u$ is not a prefix of $v$, $\mathbb{V}_{v \to u}$ is the subtree
$\{u' \in \mathbb{V} \mid u \sqsubset u'\}$ rooted at $u$. -/
theorem mem_prefixTreeReachable_of_not_prefix {Xset : Finset (List A)} {v u u' : List A}
    (h : ¬ u <+: v) :
    u' ∈ prefixTreeReachable Xset v u ↔ u' ∈ prefixTreeVertices Xset ∧ u <+: u' := by
  rw [prefixTreeReachable_def, ite_eq_right h, Finset.mem_filter]

/-- When $u$ is a prefix of $v$, $\mathbb{V}_{v \to u}$ is the complement
$\{u' \in \mathbb{V} \mid v|_{|u|+1} \not\sqsubset u'\}$ of the child subtree of $u$ toward $v$. -/
theorem mem_prefixTreeReachable_of_prefix {Xset : Finset (List A)} {v u u' : List A}
    (h : u <+: v) :
    u' ∈ prefixTreeReachable Xset v u ↔
      u' ∈ prefixTreeVertices Xset ∧ ¬ v.take (u.length + 1) <+: u' := by
  rw [prefixTreeReachable_def, ite_eq_left h, Finset.mem_filter]

/-- For adjacent vertices $v, u$, $\mathbb{V}_{u \to v}$ is the complement of
$\mathbb{V}_{v \to u}$ in $\mathbb{V}$. -/
theorem prefixTreeReachable_symm_eq_sdiff {Xset : Finset (List A)} {v u : List A}
    (h : ArePrefixTreeNeighbors Xset v u) :
    prefixTreeReachable Xset u v = prefixTreeVertices Xset \ prefixTreeReachable Xset v u := by
  ext u'
  rcases h.2.2 with hvu | huv
  · rw [Finset.mem_sdiff, mem_prefixTreeReachable_of_parent hvu,
      mem_prefixTreeReachable_of_child hvu]
    tauto
  · rw [Finset.mem_sdiff, mem_prefixTreeReachable_of_child huv,
      mem_prefixTreeReachable_of_parent huv]
    tauto

end PrefixTree

/-! ## Section 4.1: Prefix Tree Partition Set and ARIMEC -/

section PrefixTreePartitions

variable {A : Type*} [DecidableEq A]

/-- Child extension block $\mathbb{B}_{c \sqsubset} = \{x \in \mathbb{X} \mid c \sqsubset x\}$. -/
def extBlock (Xset : Finset (List A)) (c : List A) : Finset Xset :=
  Finset.univ.filter fun x : Xset ↦ c <+: x.1

/-- Definitional unfolding of `extBlock`. -/
lemma extBlock_def (Xset : Finset (List A)) (c : List A) :
    extBlock Xset c = Finset.univ.filter fun x : Xset ↦ c <+: x.1 := rfl

/-- Membership characterization for `extBlock Xset c`. -/
@[simp, grind =]
lemma mem_extBlock_iff (Xset : Finset (List A)) (c : List A) (x : Xset) :
    x ∈ extBlock Xset c ↔ c <+: x.1 := by
  simp [extBlock_def]

/-- Non-extension block $\mathbb{B}_{v \not\sqsubset} =
\{x \in \mathbb{X} \mid v \not\sqsubset x\}$. -/
def nonExtBlock (Xset : Finset (List A)) (v : List A) : Finset Xset :=
  Finset.univ.filter fun x : Xset ↦ ¬ v <+: x.1

/-- Definitional unfolding of `nonExtBlock`. -/
lemma nonExtBlock_def (Xset : Finset (List A)) (v : List A) :
    nonExtBlock Xset v = Finset.univ.filter fun x : Xset ↦ ¬ v <+: x.1 := rfl

/-- Membership characterization for `nonExtBlock Xset v`. -/
@[simp, grind =]
lemma mem_nonExtBlock_iff (Xset : Finset (List A)) (v : List A) (x : Xset) :
    x ∈ nonExtBlock Xset v ↔ ¬ v <+: x.1 := by
  simp [nonExtBlock_def]

/-- Exact-match block $\mathbb{B}_{v =} = \{x \in \mathbb{X} \mid v = x\}$. -/
def eqBlock (Xset : Finset (List A)) (v : List A) : Finset Xset :=
  Finset.univ.filter fun x : Xset ↦ v = x.1

/-- Definitional unfolding of `eqBlock`. -/
lemma eqBlock_def (Xset : Finset (List A)) (v : List A) :
    eqBlock Xset v = Finset.univ.filter fun x : Xset ↦ v = x.1 := rfl

/-- Membership characterization for `eqBlock Xset v`. -/
@[simp, grind =]
lemma mem_eqBlock_iff (Xset : Finset (List A)) (v : List A) (x : Xset) :
    x ∈ eqBlock Xset v ↔ v = x.1 := by
  simp [eqBlock_def]

/-- The block collection
$\mathcal{P}_v = \{\mathbb{B}_{c \sqsubset} \mid (v, c) \in \mathbb{E}\} \cup
\{\mathbb{B}_{v \not\sqsubset}\} \cup \{\mathbb{B}_{v =}\}$ induced by a prefix $v$. -/
def prefixTreeRawBlocks (Xset : Finset (List A)) (v : List A) : Finset (Finset Xset) :=
  ((prefixTreeVertices Xset).filter (IsImmediateExtension v)).image (extBlock Xset) ∪
    {nonExtBlock Xset v, eqBlock Xset v}

/-- Definitional unfolding of `prefixTreeRawBlocks`. -/
lemma prefixTreeRawBlocks_def (Xset : Finset (List A)) (v : List A) :
    prefixTreeRawBlocks Xset v =
      ((prefixTreeVertices Xset).filter (IsImmediateExtension v)).image (extBlock Xset) ∪
        {nonExtBlock Xset v, eqBlock Xset v} := rfl

/-- Characterization of blocks belonging to `prefixTreeRawBlocks Xset v`. -/
@[simp, grind =]
lemma mem_prefixTreeRawBlocks_iff (Xset : Finset (List A)) (v : List A) (B : Finset Xset) :
    B ∈ prefixTreeRawBlocks Xset v ↔
      (∃ c ∈ prefixTreeVertices Xset, IsImmediateExtension v c ∧ extBlock Xset c = B) ∨
        B = nonExtBlock Xset v ∨ B = eqBlock Xset v := by
  simp only [prefixTreeRawBlocks_def, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_insert, Finset.mem_singleton, and_assoc]

/-- If $x \in B_1$ and $x \in B_2$ for $B_1, B_2 \in \mathrm{prefixTreeRawBlocks}(X_{\mathrm{set}},
v)$, then $B_1 = B_2$. -/
private lemma eq_of_mem_prefixTreeRawBlocks {Xset : Finset (List A)} {v : List A}
    {B₁ B₂ : Finset Xset} (hB₁ : B₁ ∈ prefixTreeRawBlocks Xset v)
    (hB₂ : B₂ ∈ prefixTreeRawBlocks Xset v) {x : Xset} (hx₁ : x ∈ B₁) (hx₂ : x ∈ B₂) :
    B₁ = B₂ := by
  rcases (mem_prefixTreeRawBlocks_iff Xset v B₁).1 hB₁ with
    ⟨c₁, -, hc₁, rfl⟩ | rfl | rfl <;>
  rcases (mem_prefixTreeRawBlocks_iff Xset v B₂).1 hB₂ with
    ⟨c₂, -, hc₂, rfl⟩ | rfl | rfl
  · rw [mem_extBlock_iff] at hx₁ hx₂
    have h1 := take_length_add_one_eq_of_isImmediateExtension hc₁ hx₁
    have h2 := take_length_add_one_eq_of_isImmediateExtension hc₂ hx₂
    rw [← h1, h2]
  · rw [mem_extBlock_iff] at hx₁
    rw [mem_nonExtBlock_iff] at hx₂
    exact (hx₂ (hc₁.1.trans hx₁)).elim
  · rw [mem_extBlock_iff] at hx₁
    rw [mem_eqBlock_iff] at hx₂
    have hle := hx₁.length_le
    have hlen := hc₁.2
    rw [← hx₂] at hle
    omega
  · rw [mem_nonExtBlock_iff] at hx₁
    rw [mem_extBlock_iff] at hx₂
    exact (hx₁ (hc₂.1.trans hx₂)).elim
  · rfl
  · rw [mem_nonExtBlock_iff] at hx₁
    rw [mem_eqBlock_iff] at hx₂
    exact (hx₁ (hx₂ ▸ List.prefix_refl v)).elim
  · rw [mem_eqBlock_iff] at hx₁
    rw [mem_extBlock_iff] at hx₂
    have hle := hx₂.length_le
    have hlen := hc₂.2
    rw [← hx₁] at hle
    omega
  · rw [mem_eqBlock_iff] at hx₁
    rw [mem_nonExtBlock_iff] at hx₂
    exact (hx₂ (hx₁ ▸ List.prefix_refl v)).elim
  · rfl

/-- Distinct blocks in `prefixTreeRawBlocks Xset v` are pairwise disjoint. -/
theorem pairwiseDisjoint_prefixTreeRawBlocks (Xset : Finset (List A)) (v : List A) :
    (prefixTreeRawBlocks Xset v : Set (Finset Xset)).PairwiseDisjoint id :=
  fun _ hB₁ _ hB₂ hne ↦ Finset.disjoint_left.2 fun _ hx₁ hx₂ ↦
    hne (eq_of_mem_prefixTreeRawBlocks hB₁ hB₂ hx₁ hx₂)

/-- Every element $x \in \mathbb{X}$ belongs to some block in `prefixTreeRawBlocks Xset v`. -/
theorem cover_prefixTreeRawBlocks (Xset : Finset (List A)) (v : List A) (x : Xset) :
    ∃ B ∈ prefixTreeRawBlocks Xset v, x ∈ B := by
  by_cases hvx : v <+: x.1
  · by_cases heq : v = x.1
    · refine ⟨eqBlock Xset v, ?_, (mem_eqBlock_iff Xset v x).2 heq⟩
      exact (mem_prefixTreeRawBlocks_iff Xset v _).2 (Or.inr (Or.inr rfl))
    · obtain ⟨hc_imm, hcx⟩ := isImmediateExtension_take_of_prefix_ne hvx heq
      have hc_vert : x.1.take (v.length + 1) ∈ prefixTreeVertices Xset :=
        (mem_prefixTreeVertices_iff Xset _).2 ⟨x.1, x.2, hcx⟩
      refine ⟨extBlock Xset (x.1.take (v.length + 1)), ?_, (mem_extBlock_iff Xset _ x).2 hcx⟩
      exact (mem_prefixTreeRawBlocks_iff Xset v _).2
        (Or.inl ⟨x.1.take (v.length + 1), hc_vert, hc_imm, rfl⟩)
  · refine ⟨nonExtBlock Xset v, ?_, (mem_nonExtBlock_iff Xset v x).2 hvx⟩
    exact (mem_prefixTreeRawBlocks_iff Xset v _).2 (Or.inr (Or.inl rfl))

/-- The partition $\mathcal{P}_v$ of $\mathbb{X}$ induced by a prefix $v$. -/
def prefixTreePartition (Xset : Finset (List A)) (v : List A) : SetPartition Xset where
  blocks := prefixTreeRawBlocks Xset v
  pairwiseDisjoint := pairwiseDisjoint_prefixTreeRawBlocks Xset v
  cover := cover_prefixTreeRawBlocks Xset v

/-- The blocks of `prefixTreePartition Xset v` are `prefixTreeRawBlocks Xset v`. -/
@[simp, grind =]
lemma prefixTreePartition_blocks (Xset : Finset (List A)) (v : List A) :
    (prefixTreePartition Xset v).blocks = prefixTreeRawBlocks Xset v := rfl

/-- Decidable equality on `SetPartition X` inherited from its finite block collection. -/
instance instDecidableEqSetPartition {X : Type*} [Fintype X] [DecidableEq X] :
    DecidableEq (SetPartition X) :=
  fun P Q ↦ decidable_of_iff (P.blocks = Q.blocks) SetPartition.ext_iff.symm

/-- The prefix tree partition set $\mathfrak{P} = \{\mathcal{P}_v \mid v \in \mathbb{V}\}$ of a
finite sequence set $\mathbb{X}$. -/
def prefixTreePartitionSet (Xset : Finset (List A)) : Finset (SetPartition Xset) :=
  (prefixTreeVertices Xset).image (prefixTreePartition Xset)

/-- Definitional unfolding of `prefixTreePartitionSet`. -/
lemma prefixTreePartitionSet_def (Xset : Finset (List A)) :
    prefixTreePartitionSet Xset =
      (prefixTreeVertices Xset).image (prefixTreePartition Xset) := rfl

/-- Membership characterization for `prefixTreePartitionSet Xset`. -/
@[simp, grind =]
lemma mem_prefixTreePartitionSet_iff (Xset : Finset (List A)) (P : SetPartition Xset) :
    P ∈ prefixTreePartitionSet Xset ↔
      ∃ v ∈ prefixTreeVertices Xset, prefixTreePartition Xset v = P := by
  simp only [prefixTreePartitionSet_def, Finset.mem_image]

/-- Directional block $\mathbb{B}_{v \to u} \in \mathcal{P}_v \setminus \{\mathbb{B}_{v =}\}$ for
distinct vertices $v, u$: if $v \sqsubset u$, it is the extension block $\mathbb{B}_{c \sqsubset}$
of the unique immediate extension $c = u_{1:|v|+1}$ of $v$ along $u$; if $v \not\sqsubset u$, it is
the non-extension block $\mathbb{B}_{v \not\sqsubset}$. -/
def directionalBlock (Xset : Finset (List A)) (v u : List A) : Finset Xset :=
  if v <+: u then
    extBlock Xset (u.take (v.length + 1))
  else
    nonExtBlock Xset v

/-- Definitional unfolding of `directionalBlock`. -/
lemma directionalBlock_def (Xset : Finset (List A)) (v u : List A) :
    directionalBlock Xset v u =
      if v <+: u then
        extBlock Xset (u.take (v.length + 1))
      else
        nonExtBlock Xset v := rfl

/-- When $v \sqsubset u$, `directionalBlock Xset v u = extBlock Xset (u.take (v.length + 1))`. -/
lemma directionalBlock_of_isSeqPrefix {Xset : Finset (List A)} {v u : List A} (h : v <+: u) :
    directionalBlock Xset v u = extBlock Xset (u.take (v.length + 1)) := by
  rw [directionalBlock_def, ite_eq_left h]

/-- When $v \not\sqsubset u$, `directionalBlock Xset v u = nonExtBlock Xset v`. -/
@[simp]
lemma directionalBlock_of_not_isSeqPrefix {Xset : Finset (List A)} {v u : List A}
    (h : ¬ v <+: u) :
    directionalBlock Xset v u = nonExtBlock Xset v := by
  rw [directionalBlock_def, ite_eq_right h]

/-- When $u$ is an immediate extension (child) of $v$,
`directionalBlock Xset v u = extBlock Xset u`. -/
theorem directionalBlock_of_isImmediateExtension_right {Xset : Finset (List A)} {v u : List A}
    (h : IsImmediateExtension v u) :
    directionalBlock Xset v u = extBlock Xset u := by
  rw [directionalBlock_of_isSeqPrefix h.1, ← h.2, List.take_length]

/-- When $u$ is the immediate prefix (parent) of $v$,
`directionalBlock Xset v u = nonExtBlock Xset v`. -/
theorem directionalBlock_of_isImmediateExtension_left {Xset : Finset (List A)} {v u : List A}
    (h : IsImmediateExtension u v) :
    directionalBlock Xset v u = nonExtBlock Xset v :=
  directionalBlock_of_not_isSeqPrefix (not_isSeqPrefix_of_isImmediateExtension h)

/-- For any vertex $u \in \mathbb{V}$ distinct from $v$, the directional block
$\mathbb{B}_{v \to u}$ belongs to $\mathcal{P}_v$. -/
theorem directionalBlock_mem_blocks {Xset : Finset (List A)} {v u : List A}
    (hu : u ∈ prefixTreeVertices Xset) (hne : v ≠ u) :
    directionalBlock Xset v u ∈ (prefixTreePartition Xset v).blocks := by
  rw [prefixTreePartition_blocks, mem_prefixTreeRawBlocks_iff]
  by_cases hvu : v <+: u
  · rw [directionalBlock_of_isSeqPrefix hvu]
    obtain ⟨hc_imm, hcu⟩ := isImmediateExtension_take_of_prefix_ne hvu hne
    exact Or.inl ⟨u.take (v.length + 1), mem_prefixTreeVertices_of_prefix hcu hu, hc_imm, rfl⟩
  · rw [directionalBlock_of_not_isSeqPrefix hvu]
    exact Or.inr (Or.inl rfl)

/-- For distinct $v \ne u$, $\mathbb{B}_{v \to u}$ is disjoint from the exact-match block
$\mathbb{B}_{v =}$. -/
theorem disjoint_directionalBlock_eqBlock (Xset : Finset (List A)) {v u : List A}
    (hne : v ≠ u) :
    Disjoint (directionalBlock Xset v u) (eqBlock Xset v) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  rw [mem_eqBlock_iff] at hx₂
  by_cases hvu : v <+: u
  · rw [directionalBlock_of_isSeqPrefix hvu, mem_extBlock_iff] at hx₁
    obtain ⟨hc_imm, _⟩ := isImmediateExtension_take_of_prefix_ne hvu hne
    have hle := hx₁.length_le
    rw [hc_imm.2, ← hx₂] at hle
    omega
  · rw [directionalBlock_of_not_isSeqPrefix hvu, mem_nonExtBlock_iff] at hx₁
    exact hx₁ (hx₂ ▸ List.prefix_refl v)

/-- When $v \in \mathbb{X}$ and $v \ne u$, $\mathbb{B}_{v \to u} \ne \mathbb{B}_{v =}$. -/
theorem directionalBlock_ne_eqBlock_of_mem {Xset : Finset (List A)} {v u : List A}
    (hv : v ∈ Xset) (hne : v ≠ u) :
    directionalBlock Xset v u ≠ eqBlock Xset v := fun heq ↦ by
  have hx : (⟨v, hv⟩ : Xset) ∈ eqBlock Xset v := (mem_eqBlock_iff Xset v ⟨v, hv⟩).2 rfl
  exact Finset.disjoint_left.1 (disjoint_directionalBlock_eqBlock Xset hne) (heq ▸ hx) hx

/-- One-step ARIMEC coupling at a working prefix $v \in \mathbb{V}$: lifts a block coupling
$\gamma_{\mathcal{P}_v} \in \Gamma(p(B_{\mathcal{P}_v}), q)$ to a coupling in $\Gamma(p, q)$. -/
def arimecStepCoupling {Y : Type*} [Fintype Y]
    (Xset : Finset (List A)) (v : List A) (p : PMF Xset) {q : PMF Y}
    (γB : PMF ((prefixTreePartition Xset v).blocks × Y))
    (hγB : IsPMFCoupling γB ((prefixTreePartition Xset v).blockPMF p) q) :
    PMF (Xset × Y) :=
  liftBlockCoupling (prefixTreePartition Xset v) p γB hγB

/-- Definitional unfolding of `arimecStepCoupling`. -/
lemma arimecStepCoupling_def {Y : Type*} [Fintype Y]
    (Xset : Finset (List A)) (v : List A) (p : PMF Xset) {q : PMF Y}
    (γB : PMF ((prefixTreePartition Xset v).blocks × Y))
    (hγB : IsPMFCoupling γB ((prefixTreePartition Xset v).blockPMF p) q) :
    arimecStepCoupling Xset v p γB hγB =
      liftBlockCoupling (prefixTreePartition Xset v) p γB hγB := rfl

/-- Every one-step ARIMEC coupling is a valid coupling of $p$ and $q$. -/
theorem isPMFCoupling_arimecStepCoupling {Y : Type*} [Fintype Y]
    (Xset : Finset (List A)) (v : List A) (p : PMF Xset) {q : PMF Y}
    (γB : PMF ((prefixTreePartition Xset v).blocks × Y))
    (hγB : IsPMFCoupling γB ((prefixTreePartition Xset v).blockPMF p) q) :
    IsPMFCoupling (arimecStepCoupling Xset v p γB hγB) p q :=
  isPMFCoupling_liftBlockCoupling (prefixTreePartition Xset v) p γB hγB

end PrefixTreePartitions

/-! ## Section 4.2 & Appendix B.5: Posterior Updates Along Prefix Tree Edges -/

section PosteriorUpdates

variable {A : Type*} [DecidableEq A]

/-- For adjacent vertices $v, u$ in the prefix tree, $\mathbb{B}_{u \to v}$ is the complement of
$\mathbb{B}_{v \to u}$ in $\mathbb{X}$. -/
theorem directionalBlock_symm_eq_sdiff {Xset : Finset (List A)} {v u : List A}
    (h : ArePrefixTreeNeighbors Xset v u) :
    directionalBlock Xset u v = Finset.univ \ directionalBlock Xset v u := by
  ext x
  rcases h.2.2 with hvu | huv
  · rw [directionalBlock_of_isImmediateExtension_right hvu,
      directionalBlock_of_isImmediateExtension_left hvu,
      Finset.mem_sdiff, mem_nonExtBlock_iff, mem_extBlock_iff,
      and_iff_right (Finset.mem_univ x)]
  · rw [directionalBlock_of_isImmediateExtension_left huv,
      directionalBlock_of_isImmediateExtension_right huv,
      Finset.mem_sdiff, mem_extBlock_iff, mem_nonExtBlock_iff, not_not,
      and_iff_right (Finset.mem_univ x)]

/-- For adjacent vertices $v, u$ in the prefix tree, $\mathbb{B}_{u \to v}$ and
$\mathbb{B}_{v \to u}$ are disjoint. -/
theorem disjoint_directionalBlock_symm {Xset : Finset (List A)} {v u : List A}
    (h : ArePrefixTreeNeighbors Xset v u) :
    Disjoint (directionalBlock Xset u v) (directionalBlock Xset v u) := by
  rw [directionalBlock_symm_eq_sdiff h]
  exact Finset.sdiff_disjoint

/-- For adjacent vertices $v, u$ in the prefix tree,
$\mathbb{B}_{u \to v} \cup \mathbb{B}_{v \to u} = \mathbb{X}$. -/
theorem directionalBlock_union_symm {Xset : Finset (List A)} {v u : List A}
    (h : ArePrefixTreeNeighbors Xset v u) :
    directionalBlock Xset u v ∪ directionalBlock Xset v u = Finset.univ := by
  rw [directionalBlock_symm_eq_sdiff h,
    Finset.sdiff_union_of_subset (Finset.subset_univ _)]

/-- **Complement Rule in $\mathbb{R}_{\ge 0}^\infty$**: for adjacent vertices $v, u$ and any
distribution $\gamma : \mathrm{PMF}(\mathbb{X})$,
$\gamma(\mathbb{B}_{u \to v}) + \gamma(\mathbb{B}_{v \to u}) = 1$. -/
theorem blockMass_directionalBlock_add_symm {Xset : Finset (List A)} {v u : List A}
    (h : ArePrefixTreeNeighbors Xset v u) (γ : PMF Xset) :
    (prefixTreePartition Xset u).blockMass γ (directionalBlock Xset u v) +
      (prefixTreePartition Xset v).blockMass γ (directionalBlock Xset v u) = 1 := by
  rw [SetPartition.blockMass_def, SetPartition.blockMass_def,
    ← Finset.sum_union (disjoint_directionalBlock_symm h),
    directionalBlock_union_symm h]
  exact (tsum_fintype fun x ↦ γ x).symm.trans γ.tsum_coe

/-- **Complement Rule in $\mathbb{R}$**: for adjacent vertices $v, u$ and any distribution
$\gamma : \mathrm{PMF}(\mathbb{X})$,
$\gamma(\mathbb{B}_{u \to v}) + \gamma(\mathbb{B}_{v \to u}) = 1$. -/
theorem blockMassReal_directionalBlock_add_symm {Xset : Finset (List A)} {v u : List A}
    (h : ArePrefixTreeNeighbors Xset v u) (γ : PMF Xset) :
    (prefixTreePartition Xset u).blockMassReal γ (directionalBlock Xset u v) +
      (prefixTreePartition Xset v).blockMassReal γ (directionalBlock Xset v u) = 1 := by
  rw [SetPartition.blockMassReal_def, SetPartition.blockMassReal_def,
    ← Finset.sum_union (disjoint_directionalBlock_symm h),
    directionalBlock_union_symm h, γ.sum_toReal_eq_one]

/-- **Complement Rule**: for adjacent vertices $v, u$ and any distribution
$\gamma : \mathrm{PMF}(\mathbb{X})$,
$\gamma(\mathbb{B}_{u \to v}) = 1 - \gamma(\mathbb{B}_{v \to u})$. -/
theorem blockMassReal_directionalBlock_symm {Xset : Finset (List A)} {v u : List A}
    (h : ArePrefixTreeNeighbors Xset v u) (γ : PMF Xset) :
    (prefixTreePartition Xset u).blockMassReal γ (directionalBlock Xset u v) =
      1 - (prefixTreePartition Xset v).blockMassReal γ (directionalBlock Xset v u) := by
  linarith [blockMassReal_directionalBlock_add_symm h γ]

/-- For adjacent vertices $v, u$, every block $B' \in \mathcal{P}_u$ with
$B' \ne \mathbb{B}_{u \to v}$ is contained in $\mathbb{B}_{v \to u}$. -/
theorem subset_directionalBlock_of_mem_blocks_ne {Xset : Finset (List A)} {v u : List A}
    (h : ArePrefixTreeNeighbors Xset v u) {B' : Finset Xset}
    (hB' : B' ∈ (prefixTreePartition Xset u).blocks)
    (hne : B' ≠ directionalBlock Xset u v) :
    B' ⊆ directionalBlock Xset v u := by
  intro x hxB'
  have hBuv : directionalBlock Xset u v ∈ (prefixTreePartition Xset u).blocks :=
    directionalBlock_mem_blocks h.1 h.ne.symm
  have hdisj := (prefixTreePartition Xset u).pairwiseDisjoint hB' hBuv hne
  have hx_not : x ∉ directionalBlock Xset u v := Finset.disjoint_left.1 hdisj hxB'
  rw [directionalBlock_symm_eq_sdiff h, Finset.mem_sdiff,
    and_iff_right (Finset.mem_univ x), not_not] at hx_not
  exact hx_not

/-- For adjacent vertices $v, u$, the union of all blocks
$B' \in \mathcal{P}_u \setminus \{\mathbb{B}_{u \to v}\}$ equals $\mathbb{B}_{v \to u}$. -/
theorem biUnion_erase_directionalBlock_eq {Xset : Finset (List A)} {v u : List A}
    (h : ArePrefixTreeNeighbors Xset v u) :
    ((prefixTreePartition Xset u).blocks.erase (directionalBlock Xset u v)).biUnion id =
      directionalBlock Xset v u := by
  ext x
  rw [Finset.mem_biUnion]
  refine ⟨fun ⟨B', hB', hxB'⟩ ↦ ?_, fun hx ↦ ?_⟩
  · obtain ⟨hne, hB'_mem⟩ := Finset.mem_erase.1 hB'
    exact subset_directionalBlock_of_mem_blocks_ne h hB'_mem hne hxB'
  · let P := prefixTreePartition Xset u
    refine ⟨P.blockOf x, Finset.mem_erase.2 ⟨?_, P.blockOf_mem_blocks x⟩, P.mem_blockOf_self x⟩
    intro heq
    have hx_uv : x ∈ directionalBlock Xset u v := heq ▸ P.mem_blockOf_self x
    exact Finset.disjoint_left.1 (disjoint_directionalBlock_symm h) hx_uv hx

/-- **Directional block inclusion along $\mathbb{V}_{v \to u}$**: if $v, u$ are adjacent in
the prefix tree and $u' \in \mathbb{V}_{v \to u}$, then
$\mathbb{B}_{u \to v} \subseteq \mathbb{B}_{u' \to v}$. -/
theorem directionalBlock_subset_of_mem_prefixTreeReachable {Xset : Finset (List A)}
    {v u u' : List A} (h : ArePrefixTreeNeighbors Xset v u)
    (hu' : u' ∈ prefixTreeReachable Xset v u) :
    directionalBlock Xset u v ⊆ directionalBlock Xset u' v := by
  intro x hx
  rcases h.2.2 with hvu | huv
  · obtain ⟨_, huu'⟩ := (mem_prefixTreeReachable_of_child hvu).1 hu'
    have hnot_u'v : ¬ u' <+: v := fun hu'v ↦
      not_isSeqPrefix_of_isImmediateExtension hvu (huu'.trans hu'v)
    rw [directionalBlock_of_isImmediateExtension_left hvu, mem_nonExtBlock_iff] at hx
    rw [directionalBlock_of_not_isSeqPrefix hnot_u'v, mem_nonExtBlock_iff]
    exact fun hu'x ↦ hx (huu'.trans hu'x)
  · obtain ⟨_, hnot_vu'⟩ := (mem_prefixTreeReachable_of_parent huv).1 hu'
    rw [directionalBlock_of_isImmediateExtension_right huv, mem_extBlock_iff] at hx
    by_cases hu'v : u' <+: v
    · rw [directionalBlock_of_isSeqPrefix hu'v, mem_extBlock_iff]
      have hne : u' ≠ v := fun heq ↦ hnot_vu' (heq ▸ List.prefix_refl v)
      obtain ⟨_, hcv⟩ := isImmediateExtension_take_of_prefix_ne hu'v hne
      exact hcv.trans hx
    · rw [directionalBlock_of_not_isSeqPrefix hu'v, mem_nonExtBlock_iff]
      intro hu'x
      rcases isSeqPrefix_or_isSeqPrefix_of_isSeqPrefix hx hu'x with h1 | h2
      · exact hnot_vu' h1
      · exact hu'v h2

/-- If $v, u$ are adjacent in the prefix tree and $w \in \mathbb{V} \setminus \mathbb{V}_{v \to u}$,
then $\mathbb{B}_{v \to u} \subseteq \mathbb{B}_{w \to u}$, so $\mathbb{B}_{v \to u}$ is contained
in a single block of $\mathcal{P}_w$. -/
theorem directionalBlock_subset_of_not_mem_prefixTreeReachable {Xset : Finset (List A)}
    {v u w : List A} (h : ArePrefixTreeNeighbors Xset v u)
    (hw : w ∈ prefixTreeVertices Xset) (hnot : w ∉ prefixTreeReachable Xset v u) :
    directionalBlock Xset v u ⊆ directionalBlock Xset w u := by
  have hw_uv : w ∈ prefixTreeReachable Xset u v := by
    rw [prefixTreeReachable_symm_eq_sdiff h, Finset.mem_sdiff]
    exact ⟨hw, hnot⟩
  exact directionalBlock_subset_of_mem_prefixTreeReachable h.symm hw_uv

/-- A distribution $\gamma_{\mathrm{curr}} : \mathrm{PMF}(\mathbb{X})$ is proportional to
$\gamma_{\mathrm{prev}} : \mathrm{PMF}(\mathbb{X})$ on a subset $B \subseteq \mathbb{X}$ if there is
a constant factor $c \in \mathbb{R}_{\ge 0}^\infty$ such that
$\gamma_{\mathrm{curr}}(x) = \gamma_{\mathrm{prev}}(x) \cdot c$ for all $x \in B$. -/
def IsProportionalOnBlock {X : Type*} (γ_curr γ_prev : PMF X) (B : Finset X) : Prop :=
  ∃ c : ℝ≥0∞, c ≠ ∞ ∧ ∀ x ∈ B, γ_curr x = γ_prev x * c

/-- Definitional unfolding of `IsProportionalOnBlock`. -/
lemma isProportionalOnBlock_def {X : Type*} (γ_curr γ_prev : PMF X) (B : Finset X) :
    IsProportionalOnBlock γ_curr γ_prev B =
      (∃ c : ℝ≥0∞, c ≠ ∞ ∧ ∀ x ∈ B, γ_curr x = γ_prev x * c) := rfl

/-- Reflexivity of `IsProportionalOnBlock`. -/
@[simp]
theorem isProportionalOnBlock_refl {X : Type*} (γ : PMF X) (B : Finset X) :
    IsProportionalOnBlock γ γ B :=
  ⟨1, ENNReal.one_ne_top, fun _ _ ↦ (mul_one _).symm⟩

/-- Transitivity of `IsProportionalOnBlock` across sequential posterior updates. -/
theorem IsProportionalOnBlock.trans {X : Type*} {γ₁ γ₂ γ₃ : PMF X} {B : Finset X}
    (h₁₂ : IsProportionalOnBlock γ₂ γ₁ B) (h₂₃ : IsProportionalOnBlock γ₃ γ₂ B) :
    IsProportionalOnBlock γ₃ γ₁ B := by
  rcases h₁₂ with ⟨c₁, hc₁, h₁⟩
  rcases h₂₃ with ⟨c₂, hc₂, h₂⟩
  refine ⟨c₁ * c₂, ENNReal.mul_ne_top hc₁ hc₂, fun x hx ↦ ?_⟩
  rw [h₂ x hx, h₁ x hx, mul_assoc]

/-- Monotonicity of `IsProportionalOnBlock` with respect to subset inclusion $B' \subseteq B$. -/
theorem IsProportionalOnBlock.mono {X : Type*} {γ_curr γ_prev : PMF X} {B B' : Finset X}
    (h : IsProportionalOnBlock γ_curr γ_prev B) (hsub : B' ⊆ B) :
    IsProportionalOnBlock γ_curr γ_prev B' := by
  rcases h with ⟨c, hc, hB⟩
  exact ⟨c, hc, fun x hx ↦ hB x (hsub hx)⟩

/-- Any partition-lifted posterior update at a partition $P$ scales elements within any single block
$B_0 \in P.\mathrm{blocks}$ by a common factor, hence satisfies `IsProportionalOnBlock` on every
subset $B \subseteq B_0$. -/
theorem isProportionalOnBlock_posteriorPMF_of_subset_block
    {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y]
    (P : SetPartition X) (p : PMF X) {q : PMF Y}
    (γB : PMF (P.blocks × Y)) (hγB : IsPMFCoupling γB (P.blockPMF p) q) (y : Y)
    {B B₀ : Finset X} (hB₀ : B₀ ∈ P.blocks) (hsub : B ⊆ B₀) :
    IsProportionalOnBlock (posteriorPMF (liftBlockCoupling P p γB hγB) y) p B := by
  let Bsub : P.blocks := ⟨B₀, hB₀⟩
  by_cases hy : (liftBlockCoupling P p γB hγB).map Prod.snd y ≠ 0
  · by_cases hmass : P.blockPMF p Bsub = 0
    · refine ⟨0, ENNReal.zero_ne_top, fun x hx ↦ ?_⟩
      have hx₀ : x ∈ B₀ := hsub hx
      have hpx0 : p x = 0 := by
        have hle : p x ≤ P.blockPMF p Bsub := by
          rw [SetPartition.blockPMF_apply]
          exact Finset.single_le_sum (fun _ _ ↦ zero_le) hx₀
        exact le_antisymm (hle.trans_eq hmass) zero_le
      simp [posteriorPMF_apply_of_ne_zero hy, liftBlockCoupling_apply, hpx0]
    · let c : ℝ≥0∞ := (P.blockPMF p Bsub)⁻¹ * γB (Bsub, y) *
        ((liftBlockCoupling P p γB hγB).map Prod.snd y)⁻¹
      have hc : c ≠ ∞ :=
        ENNReal.mul_ne_top
          (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hmass) (γB.apply_ne_top _))
          (ENNReal.inv_ne_top.2 hy)
      refine ⟨c, hc, fun x hx ↦ ?_⟩
      have hfun : P.blockFun x = Bsub := (P.blockFun_eq_iff Bsub).2 (hsub hx)
      rw [posteriorPMF_apply_of_ne_zero hy, liftBlockCoupling_apply, hfun]
      dsimp [c]
      ac_rfl
  · rw [posteriorPMF_def, dite_eq_right hy,
      (isPMFCoupling_liftBlockCoupling P p γB hγB).map_fst]
    exact isProportionalOnBlock_refl p B

/-- A partition-lifted posterior update at any vertex $w \in \mathbb{V} \setminus
\mathbb{V}_{v \to u}$ preserves proportionality on $\mathbb{B}_{v \to u}$. -/
theorem isProportionalOnBlock_posteriorPMF_liftBlockCoupling
    {Y : Type*} [Fintype Y] {Xset : Finset (List A)} {v u w : List A}
    (h : ArePrefixTreeNeighbors Xset v u)
    (hw : w ∈ prefixTreeVertices Xset) (hnot : w ∉ prefixTreeReachable Xset v u)
    (p : PMF Xset) {q : PMF Y}
    (γB : PMF ((prefixTreePartition Xset w).blocks × Y))
    (hγB : IsPMFCoupling γB ((prefixTreePartition Xset w).blockPMF p) q) (y : Y) :
    IsProportionalOnBlock
      (posteriorPMF (liftBlockCoupling (prefixTreePartition Xset w) p γB hγB) y)
      p (directionalBlock Xset v u) := by
  have hwu : w ≠ u := by
    rintro rfl
    rcases h.2.2 with hvu | huv
    · exact hnot ((mem_prefixTreeReachable_of_child hvu).2 ⟨h.2.1, List.prefix_refl w⟩)
    · exact hnot ((mem_prefixTreeReachable_of_parent huv).2
        ⟨h.2.1, not_isSeqPrefix_of_isImmediateExtension huv⟩)
  exact isProportionalOnBlock_posteriorPMF_of_subset_block
    (prefixTreePartition Xset w) p γB hγB y
    (directionalBlock_mem_blocks h.2.1 hwu)
    (directionalBlock_subset_of_not_mem_prefixTreeReachable h hw hnot)

/-- **Proportionality Rule (Cross-Product Form)**: when $\gamma_{\mathrm{curr}}$ is proportional to
$\gamma_{\mathrm{prev}}$ on $\mathbb{B}_{v \to u}$ (as holds after updates at vertices outside
$\mathbb{V}_{v \to u}$), every block $B' \in \mathcal{P}_u$ with $B' \ne \mathbb{B}_{u \to v}$
satisfies
$\gamma_{\mathrm{curr}}(B') \cdot \gamma_{\mathrm{prev}}(\mathbb{B}_{v \to u}) =
\gamma_{\mathrm{prev}}(B') \cdot \gamma_{\mathrm{curr}}(\mathbb{B}_{v \to u})$. -/
theorem blockMassReal_mul_eq_of_isProportionalOnBlock {Xset : Finset (List A)} {v u : List A}
    (h : ArePrefixTreeNeighbors Xset v u) {γ_curr γ_prev : PMF Xset}
    (hprop : IsProportionalOnBlock γ_curr γ_prev (directionalBlock Xset v u))
    {B' : Finset Xset} (hB' : B' ∈ (prefixTreePartition Xset u).blocks)
    (hne : B' ≠ directionalBlock Xset u v) :
    (prefixTreePartition Xset u).blockMassReal γ_curr B' *
        (prefixTreePartition Xset v).blockMassReal γ_prev (directionalBlock Xset v u) =
      (prefixTreePartition Xset u).blockMassReal γ_prev B' *
        (prefixTreePartition Xset v).blockMassReal γ_curr (directionalBlock Xset v u) := by
  rcases hprop with ⟨c, hc, hEq⟩
  have hsub := subset_directionalBlock_of_mem_blocks_ne h hB' hne
  have hsum_B' : (prefixTreePartition Xset u).blockMassReal γ_curr B' =
      (prefixTreePartition Xset u).blockMassReal γ_prev B' * c.toReal := by
    rw [SetPartition.blockMassReal_def, SetPartition.blockMassReal_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [hEq x (hsub hx), ENNReal.toReal_mul]
  have hsum_dir : (prefixTreePartition Xset v).blockMassReal γ_curr (directionalBlock Xset v u) =
      (prefixTreePartition Xset v).blockMassReal γ_prev (directionalBlock Xset v u) * c.toReal := by
    rw [SetPartition.blockMassReal_def, SetPartition.blockMassReal_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [hEq x hx, ENNReal.toReal_mul]
  rw [hsum_B', hsum_dir]
  ring

/-- **Proportionality Rule (Normalized Ratio Form)**: when $\gamma_{\mathrm{curr}}$ is proportional
to $\gamma_{\mathrm{prev}}$ on $\mathbb{B}_{v \to u}$ and
$\gamma_{\mathrm{prev}}(\mathbb{B}_{v \to u}) \ne 0$, every block
$B' \in \mathcal{P}_u \setminus \{\mathbb{B}_{u \to v}\}$ satisfies
$\gamma_{\mathrm{curr}}(B') = \gamma_{\mathrm{prev}}(B') \cdot
\frac{1 - \gamma_{\mathrm{curr}}(\mathbb{B}_{u \to v})}
{\gamma_{\mathrm{prev}}(\mathbb{B}_{v \to u})}$. -/
theorem blockMassReal_eq_of_isProportionalOnBlock {Xset : Finset (List A)} {v u : List A}
    (h : ArePrefixTreeNeighbors Xset v u) {γ_curr γ_prev : PMF Xset}
    (hprop : IsProportionalOnBlock γ_curr γ_prev (directionalBlock Xset v u))
    (hprev : (prefixTreePartition Xset v).blockMassReal γ_prev (directionalBlock Xset v u) ≠ 0)
    {B' : Finset Xset} (hB' : B' ∈ (prefixTreePartition Xset u).blocks)
    (hne : B' ≠ directionalBlock Xset u v) :
    (prefixTreePartition Xset u).blockMassReal γ_curr B' =
      (prefixTreePartition Xset u).blockMassReal γ_prev B' *
        ((1 - (prefixTreePartition Xset u).blockMassReal γ_curr (directionalBlock Xset u v)) /
          (prefixTreePartition Xset v).blockMassReal γ_prev (directionalBlock Xset v u)) := by
  have hcomp := blockMassReal_directionalBlock_symm h γ_curr
  have h1 : 1 - (prefixTreePartition Xset u).blockMassReal γ_curr (directionalBlock Xset u v) =
      (prefixTreePartition Xset v).blockMassReal γ_curr (directionalBlock Xset v u) := by
    linarith
  rw [h1, ← mul_div_assoc, eq_div_iff hprev]
  exact blockMassReal_mul_eq_of_isProportionalOnBlock h hprop hB' hne

/-- Over a finite alphabet $\Sigma_0$, every prefix $v$ has at most $|\Sigma_0|$ immediate
extensions in $\mathbb{V}$. -/
theorem card_filter_isImmediateExtension_le [Fintype A]
    (Xset : Finset (List A)) (v : List A) :
    ((prefixTreeVertices Xset).filter (IsImmediateExtension v)).card ≤ Fintype.card A := by
  have hsub : (prefixTreeVertices Xset).filter (IsImmediateExtension v) ⊆
      Finset.univ.image (fun a : A ↦ v ++ [a]) := by
    intro c hc
    obtain ⟨_, hc_imm⟩ := Finset.mem_filter.1 hc
    rcases (isImmediateExtension_iff_exists_snoc v c).1 hc_imm with ⟨a, rfl⟩
    exact Finset.mem_image.2 ⟨a, Finset.mem_univ a, rfl⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))

/-- Every prefix tree partition $\mathcal{P}_u$ over a finite alphabet $\Sigma_0$ has at most
$|\Sigma_0| + 2$ blocks. -/
theorem card_prefixTreePartition_blocks_le [Fintype A]
    (Xset : Finset (List A)) (u : List A) :
    (prefixTreePartition Xset u).blocks.card ≤ Fintype.card A + 2 := by
  rw [prefixTreePartition_blocks, prefixTreeRawBlocks_def]
  calc (((prefixTreeVertices Xset).filter (IsImmediateExtension u)).image (extBlock Xset) ∪
          {nonExtBlock Xset u, eqBlock Xset u}).card
      ≤ (((prefixTreeVertices Xset).filter (IsImmediateExtension u)).image (extBlock Xset)).card +
          ({nonExtBlock Xset u, eqBlock Xset u} : Finset (Finset Xset)).card :=
        Finset.card_union_le _ _
    _ ≤ ((prefixTreeVertices Xset).filter (IsImmediateExtension u)).card + 2 :=
        add_le_add Finset.card_image_le (Finset.card_le_two)
    _ ≤ Fintype.card A + 2 :=
        Nat.add_le_add_right (card_filter_isImmediateExtension_le Xset u) 2

/-- Iteratively updating the block posterior along a prefix-tree path $u_1, \dots, u_d$ of length
$d \le 2 n$ requires computing at most $d (|\Sigma_0| + 2) \le 2 n (|\Sigma_0| + 2)$ block
probabilities. -/
theorem path_prefixTreePartition_block_updates_le [Fintype A]
    (Xset : Finset (List A)) (path : List (List A)) {n : ℕ}
    (hlen : path.length ≤ 2 * n) :
    (path.map fun u ↦ (prefixTreePartition Xset u).blocks.card).sum ≤
      2 * n * (Fintype.card A + 2) := by
  have hsum : ∀ l : List (List A),
      (l.map fun u ↦ (prefixTreePartition Xset u).blocks.card).sum ≤
        l.length * (Fintype.card A + 2) := fun l ↦ by
    induction l with
    | nil => simp
    | cons u rest ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_one_mul]
      rw [add_comm (rest.length * (Fintype.card A + 2))]
      exact add_le_add (card_prefixTreePartition_blocks_le Xset u) ih
  exact (hsum path).trans (Nat.mul_le_mul_right (Fintype.card A + 2) hlen)

end PosteriorUpdates

/-! ## Section 4.2 & Appendix B.6: Entropy Upper Bound and Maximum-Entropy Partition Pruning -/

section EntropyUpperBoundAndPruning

/-- Upper-bound function
$\mathcal{U}(\kappa, q) = -q \log q - (1 - q) \log \frac{1 - q}{\kappa - 1}$ on the Shannon entropy
of a distribution over at most $\kappa$ support elements having an element of probability at least
$q$. -/
def entropyUpperBound (κ : ℕ) (q : ℝ) : ℝ :=
  Real.negMulLog q - (1 - q) * Real.log ((1 - q) / ((κ : ℝ) - 1))

/-- Definitional unfolding of `entropyUpperBound`. -/
lemma entropyUpperBound_def (κ : ℕ) (q : ℝ) :
    entropyUpperBound κ q =
      Real.negMulLog q - (1 - q) * Real.log ((1 - q) / ((κ : ℝ) - 1)) := rfl

/-- Explicit formula
$\mathcal{U}(\kappa, q) = -q \log q - (1 - q) \log \frac{1 - q}{\kappa - 1}$. -/
theorem entropyUpperBound_eq_neg_mul_log (κ : ℕ) (q : ℝ) :
    entropyUpperBound κ q =
      -q * Real.log q - (1 - q) * Real.log ((1 - q) / ((κ : ℝ) - 1)) := by
  rw [entropyUpperBound_def, Real.negMulLog]

/-- At $q = 1$, $\mathcal{U}(\kappa, 1) = 0$. -/
@[simp, grind =]
theorem entropyUpperBound_one (κ : ℕ) :
    entropyUpperBound κ 1 = 0 := by
  simp [entropyUpperBound_def]

/-- Piecewise expression for `entropyUpperBound κ q` matching the $q = 1$ boundary case. -/
theorem entropyUpperBound_piecewise (κ : ℕ) (q : ℝ) :
    entropyUpperBound κ q =
      if q = 1 then 0 else -q * Real.log q - (1 - q) * Real.log ((1 - q) / ((κ : ℝ) - 1)) := by
  split_ifs with hq
  · rw [hq, entropyUpperBound_one]
  · exact entropyUpperBound_eq_neg_mul_log κ q

/-- At $q = 1 / \kappa$ for $\kappa \ge 2$, $\mathcal{U}(\kappa, 1/\kappa) = \log \kappa$. -/
theorem entropyUpperBound_one_div {κ : ℕ} (hκ : 2 ≤ κ) :
    entropyUpperBound κ (1 / (κ : ℝ)) = Real.log (κ : ℝ) := by
  have hκ_pos : (0 : ℝ) < κ := by positivity
  have hκ1_pos : (0 : ℝ) < (κ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ κ := by exact_mod_cast hκ
    linarith
  have hdiv : (1 - 1 / (κ : ℝ)) / ((κ : ℝ) - 1) = 1 / (κ : ℝ) := by
    have h1 : 1 - 1 / (κ : ℝ) = ((κ : ℝ) - 1) / (κ : ℝ) := by
      rw [sub_div, div_self hκ_pos.ne']
    rw [h1, div_right_comm, div_self hκ1_pos.ne']
  rw [entropyUpperBound_eq_neg_mul_log, hdiv, one_div, Real.log_inv]
  ring

/-- For $\kappa \ge 2$, $\mathcal{U}(\kappa, q)$ is antitone (decreasing) on
$[1 / \kappa, 1]$. -/
theorem entropyUpperBound_antitoneOn {κ : ℕ} (hκ : 2 ≤ κ) :
    AntitoneOn (entropyUpperBound κ) (Set.Icc (1 / (κ : ℝ)) 1) := by
  rintro q₁ ⟨hq₁_lo, hq₁_hi⟩ q₂ ⟨hq₂_lo, hq₂_hi⟩ hq₁₂
  rcases eq_or_lt_of_le hq₁_hi with rfl | hq₁_lt
  · have hq₂_eq : q₂ = 1 := le_antisymm hq₂_hi hq₁₂
    rw [hq₂_eq]
  have hκ_real : (2 : ℝ) ≤ κ := by exact_mod_cast hκ
  have hκ_pos : (0 : ℝ) < κ := by linarith
  have hκ1_pos : (0 : ℝ) < (κ : ℝ) - 1 := by linarith
  have hq₁_pos : 0 < q₁ := lt_of_lt_of_le (div_pos one_pos hκ_pos) hq₁_lo
  have hq₂_pos : 0 < q₂ := lt_of_lt_of_le hq₁_pos hq₁₂
  set L₁ : ℝ := Real.log q₁
  set M₁ : ℝ := Real.log ((1 - q₁) / ((κ : ℝ) - 1))
  set L₂ : ℝ := Real.log q₂
  set M₂ : ℝ := Real.log ((1 - q₂) / ((κ : ℝ) - 1))
  have hid : entropyUpperBound κ q₁ - entropyUpperBound κ q₂ =
      (q₂ - q₁) * (L₁ - M₁) + q₂ * (L₂ - L₁) + (1 - q₂) * (M₂ - M₁) := by
    rw [entropyUpperBound_eq_neg_mul_log, entropyUpperBound_eq_neg_mul_log]
    dsimp [L₁, M₁, L₂, M₂]
    ring
  have hLM₁ : 0 ≤ L₁ - M₁ := by
    have hdiv_le : (1 - q₁) / ((κ : ℝ) - 1) ≤ q₁ := by
      rw [div_le_iff₀ hκ1_pos]
      have hmul : 1 ≤ q₁ * (κ : ℝ) := (div_le_iff₀ hκ_pos).1 hq₁_lo
      linarith
    have hdiv_pos : 0 < (1 - q₁) / ((κ : ℝ) - 1) := div_pos (by linarith) hκ1_pos
    exact sub_nonneg.2 (Real.log_le_log hdiv_pos hdiv_le)
  have hterm₁ : 0 ≤ (q₂ - q₁) * (L₁ - M₁) := mul_nonneg (by linarith) hLM₁
  have hterm₂ : q₂ - q₁ ≤ q₂ * (L₂ - L₁) := by
    have hlog := Real.log_le_sub_one_of_pos (div_pos hq₁_pos hq₂_pos)
    rw [Real.log_div hq₁_pos.ne' hq₂_pos.ne'] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hq₂_pos.le
    have hsimp : q₂ * (q₁ / q₂ - 1) = q₁ - q₂ := by field_simp [hq₂_pos.ne']
    linarith
  have hterm₃ : q₁ - q₂ ≤ (1 - q₂) * (M₂ - M₁) := by
    rcases eq_or_lt_of_le hq₂_hi with rfl | hq₂_lt
    · simp; linarith
    · have hu₁ : 0 < (1 - q₁) / ((κ : ℝ) - 1) := div_pos (by linarith) hκ1_pos
      have hu₂ : 0 < (1 - q₂) / ((κ : ℝ) - 1) := div_pos (by linarith) hκ1_pos
      have hlog := Real.log_le_sub_one_of_pos (div_pos hu₁ hu₂)
      rw [Real.log_div hu₁.ne' hu₂.ne'] at hlog
      have hratio : ((1 - q₁) / ((κ : ℝ) - 1)) / ((1 - q₂) / ((κ : ℝ) - 1)) =
          (1 - q₁) / (1 - q₂) := div_div_div_cancel_right₀ hκ1_pos.ne' (1 - q₁) (1 - q₂)
      rw [hratio] at hlog
      have h1q₂ : 0 < 1 - q₂ := by linarith
      have hmul := mul_le_mul_of_nonneg_left hlog h1q₂.le
      have hsimp : (1 - q₂) * ((1 - q₁) / (1 - q₂) - 1) = q₂ - q₁ := by
        field_simp [h1q₂.ne']
        ring
      dsimp [M₁, M₂]
      linarith
  linarith

/-- **Shannon Entropy Upper Bound**: for any distribution $\mu : \mathrm{PMF}(\alpha)$ on a finite
type $\alpha$ with at most $\kappa$ positive-probability elements, any element $x^\ast \in \alpha$,
and any $q \in \mathbb{R}$ satisfying $1/\kappa \le q \le \mu(x^\ast)$,
$\mathcal{H}(\mu) \le \mathcal{U}(\kappa, q)$. -/
theorem pmfShannonEntropyReal_le_entropyUpperBound {α : Type*} [Fintype α]
    (μ : PMF α) {κ : ℕ} (hκ : (Finset.univ.filter fun x : α ↦ μ x ≠ 0).card ≤ κ)
    (x_star : α) {q : ℝ} (hq_lo : (1 : ℝ) / κ ≤ q) (hq_hi : q ≤ (μ x_star).toReal) :
    pmfShannonEntropyReal μ ≤ entropyUpperBound κ q := by
  classical
  set q₀ : ℝ := (μ x_star).toReal
  have hq₀_le_one : q₀ ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top (μ.coe_le_one x_star)
  let S : Finset α := Finset.univ.filter fun x : α ↦ μ x ≠ 0 ∧ x ≠ x_star
  have hsum_S : ∑ x ∈ S, (μ x).toReal = 1 - q₀ := by
    have htot := μ.sum_toReal_eq_one
    rw [← Finset.add_sum_erase Finset.univ (fun x ↦ (μ x).toReal) (Finset.mem_univ x_star)] at htot
    have hrest : ∑ x ∈ Finset.univ.erase x_star, (μ x).toReal = ∑ x ∈ S, (μ x).toReal := by
      refine (Finset.sum_subset (fun x hx ↦ ?_) (fun x hx hnot ↦ ?_)).symm
      · obtain ⟨_, ⟨_, hne⟩⟩ := Finset.mem_filter.1 hx
        exact Finset.mem_erase.2 ⟨hne, Finset.mem_univ x⟩
      · obtain ⟨hne, _⟩ := Finset.mem_erase.1 hx
        have hμ0 : μ x = 0 := by
          by_contra hne0
          exact hnot (Finset.mem_filter.2 ⟨Finset.mem_univ x, hne0, hne⟩)
        simp [hμ0]
    linarith
  have hent_S : pmfShannonEntropyReal μ =
      Real.negMulLog q₀ + ∑ x ∈ S, Real.negMulLog (μ x).toReal := by
    rw [pmfShannonEntropyReal_def,
      ← Finset.add_sum_erase Finset.univ (fun x ↦ Real.negMulLog (μ x).toReal)
        (Finset.mem_univ x_star)]
    congr 1
    refine (Finset.sum_subset (fun x hx ↦ ?_) (fun x hx hnot ↦ ?_)).symm
    · obtain ⟨_, ⟨_, hne⟩⟩ := Finset.mem_filter.1 hx
      exact Finset.mem_erase.2 ⟨hne, Finset.mem_univ x⟩
    · obtain ⟨hne, _⟩ := Finset.mem_erase.1 hx
      have hμ0 : μ x = 0 := by
        by_contra hne0
        exact hnot (Finset.mem_filter.2 ⟨Finset.mem_univ x, hne0, hne⟩)
      simp [hμ0]
  have hκ_pos_nat : 1 ≤ κ := by
    obtain ⟨x₀, hx₀⟩ := μ.support_nonempty
    have hmem : x₀ ∈ Finset.univ.filter (fun x : α ↦ μ x ≠ 0) :=
      Finset.mem_filter.2 ⟨Finset.mem_univ x₀, (μ.mem_support_iff x₀).1 hx₀⟩
    exact (Finset.card_pos.2 ⟨x₀, hmem⟩).trans_le hκ
  have hq_pos : 0 < q := lt_of_lt_of_le (by positivity) hq_lo
  have hq₀_pos : 0 < q₀ := lt_of_lt_of_le hq_pos hq_hi
  have hx_star_ne : μ x_star ≠ 0 := fun h0 ↦ by simp [q₀, h0] at hq₀_pos
  rcases eq_or_lt_of_le hq₀_le_one with hq₀_eq1 | hq₀_lt1
  · have hS0 : ∀ x ∈ S, (μ x).toReal = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ ENNReal.toReal_nonneg).1
        (by linarith [hsum_S, hq₀_eq1])
    have hent0 : pmfShannonEntropyReal μ = 0 := by
      rw [hent_S, hq₀_eq1, Real.negMulLog_one, zero_add]
      exact Finset.sum_eq_zero fun x hx ↦ by rw [hS0 x hx, Real.negMulLog_zero]
    rw [hent0, ← entropyUpperBound_one κ]
    rcases eq_or_lt_of_le (hq_hi.trans_eq hq₀_eq1) with rfl | hq_lt1
    · exact le_rfl
    · have hκ2 : 2 ≤ κ := by
        by_contra hlt
        have hκ1 : κ = 1 := by omega
        subst hκ1
        norm_num at hq_lo
        linarith
      exact entropyUpperBound_antitoneOn hκ2 ⟨hq_lo, hq_lt1.le⟩
        ⟨by rw [div_le_iff₀ (by positivity)]; norm_cast; omega, le_rfl⟩ hq_lt1.le
  · have hS_pos : 0 < S.card := by
      by_contra h0
      have hS_empty : S = ∅ := Finset.card_eq_zero.1 (by omega)
      rw [hS_empty, Finset.sum_empty] at hsum_S
      linarith
    have hS_le : S.card + 1 ≤ κ := by
      have hins : insert x_star S ⊆ Finset.univ.filter (fun x : α ↦ μ x ≠ 0) := by
        intro x hx
        rcases Finset.mem_insert.1 hx with hxx | hxS
        · exact Finset.mem_filter.2 ⟨Finset.mem_univ x, hxx ▸ hx_star_ne⟩
        · exact Finset.mem_filter.2 ⟨Finset.mem_univ x, (Finset.mem_filter.1 hxS).2.1⟩
      have hnot_mem : x_star ∉ S := fun hx ↦ (Finset.mem_filter.1 hx).2.2 rfl
      rw [← Finset.card_insert_of_notMem hnot_mem]
      exact (Finset.card_le_card hins).trans hκ
    have hκ2 : 2 ≤ κ := by omega
    have hκ1_pos : (0 : ℝ) < (κ : ℝ) - 1 := by
      have : (2 : ℝ) ≤ κ := by exact_mod_cast hκ2
      linarith
    set u : ℝ := (1 - q₀) / ((κ : ℝ) - 1)
    have hu_pos : 0 < u := div_pos (by linarith) hκ1_pos
    have hterm_le : ∀ x ∈ S,
        Real.negMulLog (μ x).toReal ≤ -(μ x).toReal * Real.log u + u - (μ x).toReal :=
      fun x hx ↦ by
        have hμx_ne : μ x ≠ 0 := (Finset.mem_filter.1 hx).2.1
        have hpx_pos : 0 < (μ x).toReal := ENNReal.toReal_pos hμx_ne (μ.apply_ne_top x)
        have hlog := Real.log_le_sub_one_of_pos (div_pos hu_pos hpx_pos)
        rw [Real.log_div hu_pos.ne' hpx_pos.ne'] at hlog
        have hmul := mul_le_mul_of_nonneg_left hlog hpx_pos.le
        have hsimp : (μ x).toReal * (u / (μ x).toReal - 1) = u - (μ x).toReal := by
          field_simp [hpx_pos.ne']
        rw [Real.negMulLog]
        linarith
    have hsum_le : ∑ x ∈ S, Real.negMulLog (μ x).toReal ≤ -(1 - q₀) * Real.log u := by
      calc ∑ x ∈ S, Real.negMulLog (μ x).toReal
          ≤ ∑ x ∈ S, (-(μ x).toReal * Real.log u + u - (μ x).toReal) :=
            Finset.sum_le_sum hterm_le
        _ = -(∑ x ∈ S, (μ x).toReal) * Real.log u + (S.card : ℝ) * u -
              ∑ x ∈ S, (μ x).toReal := by
            simp_rw [neg_mul]
            rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib,
              ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
        _ = -(1 - q₀) * Real.log u + (S.card : ℝ) * u - (1 - q₀) := by rw [hsum_S]
        _ ≤ -(1 - q₀) * Real.log u := by
            have hScard : (S.card : ℝ) ≤ (κ : ℝ) - 1 := by
              have : (S.card : ℝ) + 1 ≤ κ := by exact_mod_cast hS_le
              linarith
            have hSu : (S.card : ℝ) * u ≤ 1 - q₀ := by
              dsimp [u]
              rw [← mul_div_assoc, div_le_iff₀ hκ1_pos, mul_comm]
              exact mul_le_mul_of_nonneg_left hScard (by linarith)
            linarith
    have hq₀_bound : pmfShannonEntropyReal μ ≤ entropyUpperBound κ q₀ := by
      rw [hent_S, entropyUpperBound_def]
      linarith
    refine hq₀_bound.trans ?_
    exact entropyUpperBound_antitoneOn hκ2 ⟨hq_lo, hq_hi.trans hq₀_le_one⟩
      ⟨hq_lo.trans hq_hi, hq₀_le_one⟩ hq_hi

/-- Corollary of `pmfShannonEntropyReal_le_entropyUpperBound` when the total cardinality of $\alpha$
is at most $\kappa$. -/
theorem pmfShannonEntropyReal_le_entropyUpperBound_of_card_le {α : Type*} [Fintype α]
    (μ : PMF α) {κ : ℕ} (hκ : Fintype.card α ≤ κ)
    (x_star : α) {q : ℝ} (hq_lo : (1 : ℝ) / κ ≤ q) (hq_hi : q ≤ (μ x_star).toReal) :
    pmfShannonEntropyReal μ ≤ entropyUpperBound κ q :=
  pmfShannonEntropyReal_le_entropyUpperBound μ
    ((Finset.card_le_univ _).trans hκ) x_star hq_lo hq_hi

variable {A : Type*} [DecidableEq A]

/-- Monotonicity of directional block mass along $\mathbb{V}_{v \to u}$: for adjacent vertices
$v, u$ and any $u' \in \mathbb{V}_{v \to u}$,
$\gamma(\mathbb{B}_{u \to v}) \le \gamma(\mathbb{B}_{u' \to v})$. -/
theorem blockMassReal_directionalBlock_le_of_mem_prefixTreeReachable
    {Xset : Finset (List A)} {v u u' : List A}
    (h : ArePrefixTreeNeighbors Xset v u)
    (hu' : u' ∈ prefixTreeReachable Xset v u) (γ : PMF Xset) :
    (prefixTreePartition Xset u).blockMassReal γ (directionalBlock Xset u v) ≤
      (prefixTreePartition Xset u').blockMassReal γ (directionalBlock Xset u' v) := by
  rw [SetPartition.blockMassReal_def, SetPartition.blockMassReal_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (directionalBlock_subset_of_mem_prefixTreeReachable h hu')
    (fun _ _ _ ↦ ENNReal.toReal_nonneg)

/-- If $\gamma(\mathbb{B}_{v \to u}) < 1 - 1/\kappa$ for adjacent vertices $v, u$, then
$\gamma(\mathbb{B}_{u \to v}) > 1/\kappa$. -/
theorem one_div_lt_blockMassReal_symm_of_lt {Xset : Finset (List A)} {v u : List A}
    (h : ArePrefixTreeNeighbors Xset v u) (γ : PMF Xset) {κ : ℕ}
    (hlt : (prefixTreePartition Xset v).blockMassReal γ (directionalBlock Xset v u) <
      1 - 1 / (κ : ℝ)) :
    (1 : ℝ) / κ < (prefixTreePartition Xset u).blockMassReal γ (directionalBlock Xset u v) := by
  rw [blockMassReal_directionalBlock_symm h γ]
  linarith

/-- **Subtree Partition-Entropy Pruning Bound**: let $\kappa$ upper bound the number of
positive-probability blocks of $\mathcal{P}_{u'}$ under $\gamma$. For adjacent vertices $v, u$, if
$\gamma(\mathbb{B}_{v \to u}) < 1 - 1/\kappa$, then for every $u' \in \mathbb{V}_{v \to u}$,
$\mathcal{H}(\gamma(B_{\mathcal{P}_{u'}})) \le \mathcal{U}(\kappa,
\gamma(\mathbb{B}_{u \to v}))$. -/
theorem partitionEntropy_le_entropyUpperBound_of_mem_prefixTreeReachable
    {Xset : Finset (List A)} {v u u' : List A}
    (h : ArePrefixTreeNeighbors Xset v u)
    (hu' : u' ∈ prefixTreeReachable Xset v u) (γ : PMF Xset) {κ : ℕ}
    (hκ : (Finset.univ.filter
      fun B : (prefixTreePartition Xset u').blocks ↦
        (prefixTreePartition Xset u').blockPMF γ B ≠ 0).card ≤ κ)
    (hlt : (prefixTreePartition Xset v).blockMassReal γ (directionalBlock Xset v u) <
      1 - 1 / (κ : ℝ)) :
    (prefixTreePartition Xset u').partitionEntropy γ ≤
      entropyUpperBound κ
        ((prefixTreePartition Xset u).blockMassReal γ (directionalBlock Xset u v)) := by
  have hu'v_ne : u' ≠ v := ne_of_mem_prefixTreeReachable hu'
  have hB_mem : directionalBlock Xset u' v ∈ (prefixTreePartition Xset u').blocks :=
    directionalBlock_mem_blocks h.1 hu'v_ne
  let B_star : (prefixTreePartition Xset u').blocks := ⟨directionalBlock Xset u' v, hB_mem⟩
  have hq_lo : (1 : ℝ) / κ ≤
      (prefixTreePartition Xset u).blockMassReal γ (directionalBlock Xset u v) :=
    (one_div_lt_blockMassReal_symm_of_lt h γ hlt).le
  have hq_hi : (prefixTreePartition Xset u).blockMassReal γ (directionalBlock Xset u v) ≤
      ((prefixTreePartition Xset u').blockPMF γ B_star).toReal := by
    rw [SetPartition.toReal_blockPMF_apply]
    exact blockMassReal_directionalBlock_le_of_mem_prefixTreeReachable h hu' γ
  exact pmfShannonEntropyReal_le_entropyUpperBound
    ((prefixTreePartition Xset u').blockPMF γ) hκ B_star hq_lo hq_hi

/-- Under any posterior $\gamma$ whose support is contained in $\mu.\mathrm{support}$ (as guaranteed
by `posteriorPMF_support_subset`), a prior positive-block bound $\kappa$ on $\mu$ automatically
bounds the number of positive-probability blocks under $\gamma$. -/
theorem card_pos_blocks_le_of_support_subset {X : Type*} [Fintype X] [DecidableEq X]
    (P : SetPartition X) {γ μ : PMF X} (hsupp : γ.support ⊆ μ.support) :
    (Finset.univ.filter fun B : P.blocks ↦ P.blockPMF γ B ≠ 0).card ≤
      (Finset.univ.filter fun B : P.blocks ↦ P.blockPMF μ B ≠ 0).card := by
  refine Finset.card_le_card fun B hB ↦ ?_
  rw [Finset.mem_filter, and_iff_right (Finset.mem_univ B)] at hB ⊢
  rw [SetPartition.blockPMF_apply, ne_eq, Finset.sum_eq_zero_iff] at hB ⊢
  push Not at hB ⊢
  rcases hB with ⟨x, hxB, hγx⟩
  exact ⟨x, hxB, (μ.mem_support_iff x).1 (hsupp ((γ.mem_support_iff x).2 hγx))⟩

/-- **Maximum-Entropy Partition Search Pruning Soundness**: if a neighbor $u$ of $v$ satisfies the
pruning conditions $\gamma(\mathbb{B}_{v \to u}) < 1 - 1/\kappa$ and
$\mathcal{U}(\kappa, 1 - \gamma(\mathbb{B}_{v \to u})) \le H_{\mathrm{best}}$, then every vertex
$u' \in \mathbb{V}_{v \to u}$ in the pruned branch has partition entropy at most
$H_{\mathrm{best}}$. -/
theorem maxEntPartition_prune_sound {Xset : Finset (List A)} {v u u' : List A}
    (h : ArePrefixTreeNeighbors Xset v u)
    (hu' : u' ∈ prefixTreeReachable Xset v u) (γ : PMF Xset) {κ : ℕ}
    (hκ : (Finset.univ.filter
      fun B : (prefixTreePartition Xset u').blocks ↦
        (prefixTreePartition Xset u').blockPMF γ B ≠ 0).card ≤ κ)
    {H_best : ℝ}
    (hq : (prefixTreePartition Xset v).blockMassReal γ (directionalBlock Xset v u) <
      1 - 1 / (κ : ℝ))
    (hU : entropyUpperBound κ
      (1 - (prefixTreePartition Xset v).blockMassReal γ (directionalBlock Xset v u)) ≤ H_best) :
    (prefixTreePartition Xset u').partitionEntropy γ ≤ H_best := by
  refine (partitionEntropy_le_entropyUpperBound_of_mem_prefixTreeReachable h hu' γ hκ hq).trans ?_
  rwa [blockMassReal_directionalBlock_symm h γ]

end EntropyUpperBoundAndPruning

end Papers.arxiv_2405_19540

end
