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

public import Papers.arxiv_2405_19540.AutoregressiveIMEC
public import Papers.arxiv_2405_19540.RuntimeComplexity

/-!
# Prefix Tree Paths, Multi-Step Bayes Posterior Updates, and Exact Pathwise Computation

Formalization of Section 4.1–4.2 (Proposition 4.1) and Appendix B.5
(Lemma B.2) of Sokota, Sam, Schroeder de Witt, Compton, Foerster, and
Kolter, *Computing Low-Entropy Couplings for Large-Support Distributions* (`arXiv:2405.19540v1`):

1. **Prefix-Tree Walks, Simple Paths, and Definition 4.3**: walks (`IsPrefixTreeWalk`) and
   simple paths (`IsPrefixTreePath`), longest common prefix `lcp`, explicit simple path
   `prefixTreePath v u`, length bound `≤ v.length + u.length + 1`, and the graph-theoretic
   equivalence for $\mathbb{V}_{v \to u}$ (`mem_prefixTreeReachable_iff_exists_isPrefixTreePath`).
2. **Multi-Step Tree-Traversal Lemma B.2**: tree cut-edge invariance
   (`not_mem_prefixTreeReachable_of_walk_avoiding`) and multi-step likelihood-ratio proportionality
   on $\mathbb{B}_{v \to u}$ across ARIMEC posterior updates along avoiding walks and suffixes,
   with producers from `liftBlockCoupling`, `arimecStepCoupling`, and `arimecChainCoupling`.
3. **Exact Pathwise Computation & Complexity (Proposition 4.1)**:
   `edgePosteriorUpdate` and `pathPosteriorUpdate`, exactness from edgewise proportionality
   (`pathPosteriorUpdate_eq_blockMassReal`) and global prefix-tree walks
   (`pathPosteriorUpdate_eq_blockMassReal_of_globalWalk`,
   `pathPosteriorUpdate_eq_blockMassReal_of_lastVisitSuffix`), `(2n + 1)(|\Sigma_0| + 2)` block
   updates, and `4 * (2 * n + 1) * (Fintype.card A + 2)` ops (see `AutoregressiveMaxEntSearch`
   for the non-vacuity witness `arimec_posterior_walk_nonvacuity_witness`).

## Main declarations

- `IsPrefixTreeWalk`, `IsPrefixTreePath`, `lcp`, `prefixTreePath`,
  `isPrefixTreePath_prefixTreePath`, `length_prefixTreePath_le`,
  `length_prefixTreePath_le_two_mul_add_one`, `mem_prefixTreeReachable_iff_exists_isPrefixTreePath`.
- `not_mem_prefixTreeReachable_of_neighbor_ne`, `not_mem_prefixTreeReachable_of_walk_avoiding`,
  `IsARIMECPosteriorStep`, `isARIMECPosteriorStep_posteriorPMF_liftBlockCoupling`,
  `isARIMECPosteriorStep_posteriorPMF_arimecStepCoupling`,
  `isARIMECPosteriorStep_posteriorPMF_arimecChainCoupling`,
  `isProportionalOnBlock_of_isARIMECPosteriorStep`, `isProportionalOnBlock_arimec_walk`,
  `arimec_walk_posterior_rules`, `isProportionalOnBlock_arimec_suffix_of_edge`.
- `edgePosteriorUpdate`, `edgePosteriorUpdate_eq_blockMassReal`, `walkPosteriorUpdate`,
  `pathPosteriorUpdate`, `pathPosteriorUpdate_eq_blockMassReal`,
  `pathPosteriorUpdate_block_updates_le`, `edgePosteriorBlockOps`, `edgePosteriorOps`,
  `edgePosteriorOps_le`, `walkPosteriorOps`, `pathPosteriorOps`, `pathPosteriorUpdate_ops_le`,
  `lastVisitSplitIdx`, `lastVisitSuffix`, `lastVisitPosterior`,
  `pathPosteriorUpdate_eq_blockMassReal_of_globalWalk`,
  `pathPosteriorUpdate_eq_blockMassReal_of_lastVisitSuffix`.

## Source correspondence (`uai2024-template.tex`)

- Section 4.1 (Def. 4.3, lines 404–408): `IsPrefixTreeWalk`, `IsPrefixTreePath`, `lcp`,
  `prefixTreePath`, `isPrefixTreePath_prefixTreePath`,
  `mem_prefixTreeReachable_iff_exists_isPrefixTreePath`.
- Appendix B.5 (Lemma B.2, lines 834–852):
  `not_mem_prefixTreeReachable_of_neighbor_ne`, `not_mem_prefixTreeReachable_of_walk_avoiding`,
  `IsARIMECPosteriorStep`, `isARIMECPosteriorStep_posteriorPMF_liftBlockCoupling`,
  `isARIMECPosteriorStep_posteriorPMF_arimecStepCoupling`,
  `isARIMECPosteriorStep_posteriorPMF_arimecChainCoupling`, `isProportionalOnBlock_arimec_walk`,
  `arimec_walk_posterior_rules`, `isProportionalOnBlock_arimec_suffix_of_edge`.
- Section 4.2 & Appendix B.5 (Prop. 4.1, lines 468–479, 854–861):
  `edgePosteriorUpdate`, `edgePosteriorUpdate_eq_blockMassReal`, `walkPosteriorUpdate`,
  `pathPosteriorUpdate`, `pathPosteriorUpdate_eq_blockMassReal`,
  `pathPosteriorUpdate_block_updates_le`, `edgePosteriorBlockOps`, `edgePosteriorOps`,
  `edgePosteriorOps_le`, `walkPosteriorOps`, `pathPosteriorOps`, `pathPosteriorUpdate_ops_le`,
  `lastVisitSplitIdx`, `lastVisitSuffix`, `lastVisitPosterior`,
  `pathPosteriorUpdate_eq_blockMassReal_of_globalWalk`,
  `pathPosteriorUpdate_eq_blockMassReal_of_lastVisitSuffix`.
-/

public section
noncomputable section
open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set InformationTheory

namespace Papers.arxiv_2405_19540

/-! ## Section 4.1: Prefix-Tree Walks, Simple Paths, and Definition 4.3 Equivalence -/

section PrefixTreePaths

variable {A : Type*} [DecidableEq A]

/-- Longest common prefix `lcp v u` of two sequences `v, u : List A`. -/
@[expose] def lcp : List A → List A → List A
  | [], _ => []
  | _, [] => []
  | a :: v', b :: u' => if a = b then a :: lcp v' u' else []

/-- `lcp v u` is a prefix of `v`. -/
theorem lcp_prefix_left (v u : List A) : lcp v u <+: v := by
  induction v generalizing u with
  | nil => simp [lcp]
  | cons a v' ih =>
    cases u with
    | nil => simp [lcp]
    | cons b u' =>
      simp only [lcp]; split_ifs with hab
      · subst hab; exact List.cons_prefix_cons.2 ⟨rfl, ih u'⟩
      · exact List.nil_prefix

/-- `lcp v u` is a prefix of `u`. -/
theorem lcp_prefix_right (v u : List A) : lcp v u <+: u := by
  induction v generalizing u with
  | nil => simp [lcp]
  | cons a v' ih =>
    cases u with
    | nil => simp [lcp]
    | cons b u' =>
      simp only [lcp]; split_ifs with hab
      · subst hab; exact List.cons_prefix_cons.2 ⟨rfl, ih u'⟩
      · exact List.nil_prefix

/-- Any common prefix `p` of `v` and `u` is a prefix of `lcp v u`. -/
theorem prefix_lcp_of_prefix {p v u : List A} (hpv : p <+: v) (hpu : p <+: u) :
    p <+: lcp v u := by
  induction p generalizing v u with
  | nil => exact List.nil_prefix
  | cons c p' ih =>
    cases v with
    | nil => cases List.prefix_nil.1 hpv
    | cons a v' =>
      cases u with
      | nil => cases List.prefix_nil.1 hpu
      | cons b u' =>
        obtain ⟨rfl, hpv'⟩ := List.cons_prefix_cons.1 hpv
        obtain ⟨rfl, hpu'⟩ := List.cons_prefix_cons.1 hpu
        simp only [lcp, ↓reduceIte]; exact List.cons_prefix_cons.2 ⟨rfl, ih hpv' hpu'⟩

@[simp] theorem lcp_self (v : List A) : lcp v v = v :=
  IsSeqPrefix.antisymm (lcp_prefix_left v v)
    (prefix_lcp_of_prefix (List.prefix_refl v) (List.prefix_refl v))

theorem lcp_comm (v u : List A) : lcp v u = lcp u v :=
  IsSeqPrefix.antisymm (prefix_lcp_of_prefix (lcp_prefix_right v u) (lcp_prefix_left v u))
    (prefix_lcp_of_prefix (lcp_prefix_right u v) (lcp_prefix_left u v))

theorem length_lcp_le_left (v u : List A) : (lcp v u).length ≤ v.length :=
  (lcp_prefix_left v u).length_le

theorem length_lcp_le_right (v u : List A) : (lcp v u).length ≤ u.length :=
  (lcp_prefix_right v u).length_le

/-- Explicit simple path in the prefix tree ascending from `v` to `lcp v u` and descending to
`u`. -/
@[expose] def prefixTreePath (v u : List A) : List (List A) :=
  let p := lcp v u
  (List.range (v.length - p.length)).map (fun i ↦ v.take (v.length - i)) ++
    (List.range (u.length + 1 - p.length)).map (fun i ↦ u.take (p.length + i))

theorem length_prefixTreePath (v u : List A) :
    (prefixTreePath v u).length =
      (v.length - (lcp v u).length) + (u.length + 1 - (lcp v u).length) := by
  simp [prefixTreePath]

theorem length_prefixTreePath_le (v u : List A) :
    (prefixTreePath v u).length ≤ v.length + u.length + 1 := by
  rw [length_prefixTreePath]; omega

private lemma prefixTreePath_ne_nil (v u : List A) : prefixTreePath v u ≠ [] := fun hnil ↦ by
  have hlen := congrArg List.length hnil; rw [length_prefixTreePath, List.length_nil] at hlen
  have := length_lcp_le_right v u; omega

private lemma getElem_prefixTreePath_lt {v u : List A} {i : ℕ}
    (hi : i < v.length - (lcp v u).length)
    (hi' : i < (prefixTreePath v u).length := by rw [length_prefixTreePath]; omega) :
    (prefixTreePath v u)[i]'hi' = v.take (v.length - i) := by
  have hi_up : i < ((List.range (v.length - (lcp v u).length)).map
      fun j ↦ v.take (v.length - j)).length := by simpa using hi
  simp only [prefixTreePath, List.getElem_append_left hi_up, List.getElem_map, List.getElem_range]

private lemma getElem_prefixTreePath_ge {v u : List A} {i : ℕ}
    (hlo : v.length - (lcp v u).length ≤ i) (hi : i < (prefixTreePath v u).length) :
    (prefixTreePath v u)[i]'hi =
      u.take ((lcp v u).length + (i - (v.length - (lcp v u).length))) := by
  have hnot : ¬ i < ((List.range (v.length - (lcp v u).length)).map
      fun j ↦ v.take (v.length - j)).length := by simpa using hlo
  simp only [prefixTreePath, List.getElem_append_right (Nat.not_lt.1 hnot),
    List.length_map, List.length_range, List.getElem_map, List.getElem_range]

omit [DecidableEq A] in
private lemma isImmediateExtension_take_of_lt {w : List A} {m : ℕ} (hm : m < w.length) :
    IsImmediateExtension (w.take m) (w.take (m + 1)) :=
  ⟨List.take_prefix_take_left (Nat.le_succ m),
    by simp [Nat.min_eq_left (Nat.succ_le_of_lt hm), Nat.min_eq_left hm.le]⟩

@[simp]
theorem head?_prefixTreePath (v u : List A) : (prefixTreePath v u).head? = some v := by
  have hne : 0 < (prefixTreePath v u).length := List.length_pos_iff.2 (prefixTreePath_ne_nil v u)
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hne]; congr 1
  by_cases hk : 0 < v.length - (lcp v u).length
  · rw [getElem_prefixTreePath_lt hk, Nat.sub_zero, List.take_length]
  · have hge : v.length - (lcp v u).length ≤ 0 := Nat.not_lt.1 hk
    rw [getElem_prefixTreePath_ge hge hne, Nat.zero_sub, Nat.add_zero,
      IsSeqPrefix.take_length_eq (lcp_prefix_right v u)]
    exact (lcp_prefix_left v u).eq_of_length (le_antisymm (length_lcp_le_left v u) (by omega))

@[simp]
theorem getLast?_prefixTreePath (v u : List A) : (prefixTreePath v u).getLast? = some u := by
  have hne : prefixTreePath v u ≠ [] := prefixTreePath_ne_nil v u
  rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem]; congr 1
  have := length_prefixTreePath v u; have := length_lcp_le_right v u
  rw [getElem_prefixTreePath_ge (by omega)]
  have hidx : (lcp v u).length + ((prefixTreePath v u).length - 1 -
      (v.length - (lcp v u).length)) = u.length := by omega
  rw [hidx, List.take_length]

theorem prefix_left_or_right_of_mem_prefixTreePath {v u z : List A}
    (hz : z ∈ prefixTreePath v u) : z <+: v ∨ z <+: u := by
  rcases List.mem_iff_getElem.1 hz with ⟨i, hi, rfl⟩
  by_cases hik : i < v.length - (lcp v u).length
  · rw [getElem_prefixTreePath_lt hik]; exact Or.inl (List.take_prefix _ v)
  · rw [getElem_prefixTreePath_ge (Nat.not_lt.1 hik) hi]; exact Or.inr (List.take_prefix _ u)

/-- Any prefix `z` of `v` of length at least `(lcp v u).length` lies on `prefixTreePath v u`. -/
theorem mem_prefixTreePath_of_prefix_left {v u z : List A}
    (hzv : z <+: v) (hlen : (lcp v u).length ≤ z.length) : z ∈ prefixTreePath v u := by
  by_cases heq : z.length = (lcp v u).length
  · have hzp : z = lcp v u := by
      rw [← IsSeqPrefix.take_length_eq hzv, ← IsSeqPrefix.take_length_eq (lcp_prefix_left v u), heq]
    rw [hzp]; refine List.mem_iff_getElem.2 ⟨v.length - (lcp v u).length, ?_, ?_⟩
    · rw [length_prefixTreePath]; have := length_lcp_le_right v u; omega
    · rw [getElem_prefixTreePath_ge le_rfl, Nat.sub_self, Nat.add_zero,
        IsSeqPrefix.take_length_eq (lcp_prefix_right v u)]
  · have := hzv.length_le; refine List.mem_iff_getElem.2 ⟨v.length - z.length, ?_, ?_⟩
    · rw [length_prefixTreePath]; omega
    · rw [getElem_prefixTreePath_lt (by omega)]
      have hsub : v.length - (v.length - z.length) = z.length := by omega
      rw [hsub, IsSeqPrefix.take_length_eq hzv]

/-- Any prefix `z` of `u` of length at least `(lcp v u).length` lies on `prefixTreePath v u`. -/
theorem mem_prefixTreePath_of_prefix_right {v u z : List A}
    (hzu : z <+: u) (hlen : (lcp v u).length ≤ z.length) : z ∈ prefixTreePath v u := by
  have := hzu.length_le
  refine List.mem_iff_getElem.2
    ⟨(v.length - (lcp v u).length) + (z.length - (lcp v u).length), ?_, ?_⟩
  · rw [length_prefixTreePath]; omega
  · rw [getElem_prefixTreePath_ge (by omega)]
    have hidx : (lcp v u).length + ((v.length - (lcp v u).length) +
        (z.length - (lcp v u).length) - (v.length - (lcp v u).length)) = z.length := by omega
    rw [hidx, IsSeqPrefix.take_length_eq hzu]

/-- `prefixTreePath v u` has no duplicate vertices. -/
theorem nodup_prefixTreePath (v u : List A) : (prefixTreePath v u).Nodup := by
  rw [List.nodup_iff_injective_get]; intro ⟨i, hi⟩ ⟨j, hj⟩ heq; dsimp at heq ⊢; ext; dsimp
  have hlen := length_prefixTreePath v u
  have hlv := length_lcp_le_left v u; have hlu := length_lcp_le_right v u
  by_cases hik : i < v.length - (lcp v u).length <;>
    by_cases hjk : j < v.length - (lcp v u).length
  · rw [getElem_prefixTreePath_lt hik, getElem_prefixTreePath_lt hjk] at heq
    have hl := congrArg List.length heq
    simp only [List.length_take, Nat.min_eq_left (by omega : v.length - i ≤ v.length),
      Nat.min_eq_left (by omega : v.length - j ≤ v.length)] at hl; omega
  · rw [getElem_prefixTreePath_lt hik, getElem_prefixTreePath_ge (Nat.not_lt.1 hjk) hj] at heq
    have hl := (prefix_lcp_of_prefix (List.take_prefix _ v) (heq ▸ List.take_prefix _ u)).length_le
    simp only [List.length_take, Nat.min_eq_left (by omega : v.length - i ≤ v.length)] at hl; omega
  · rw [getElem_prefixTreePath_ge (Nat.not_lt.1 hik) hi, getElem_prefixTreePath_lt hjk] at heq
    have hl :=
      (prefix_lcp_of_prefix (List.take_prefix _ v) (heq.symm ▸ List.take_prefix _ u)).length_le
    simp only [List.length_take, Nat.min_eq_left (by omega : v.length - j ≤ v.length)] at hl; omega
  · rw [getElem_prefixTreePath_ge (Nat.not_lt.1 hik) hi,
      getElem_prefixTreePath_ge (Nat.not_lt.1 hjk) hj] at heq
    have hl := congrArg List.length heq
    simp only [List.length_take,
      Nat.min_eq_left (by omega : (lcp v u).length + (i - (v.length - (lcp v u).length)) ≤
        u.length),
      Nat.min_eq_left (by omega : (lcp v u).length + (j - (v.length - (lcp v u).length)) ≤
        u.length)] at hl; omega

/-- A walk in the prefix tree of `Xset` is a nonempty list of vertices in `prefixTreeVertices Xset`
whose consecutive pairs are prefix-tree neighbors. -/
@[expose] def IsPrefixTreeWalk (Xset : Finset (List A)) (w : List (List A)) : Prop :=
  w ≠ [] ∧ (∀ z ∈ w, z ∈ prefixTreeVertices Xset) ∧
    List.IsChain (ArePrefixTreeNeighbors Xset) w

/-- Definitional characterization of `IsPrefixTreeWalk`. -/
@[simp]
theorem isPrefixTreeWalk_iff (Xset : Finset (List A)) (w : List (List A)) :
    IsPrefixTreeWalk Xset w ↔ w ≠ [] ∧ (∀ z ∈ w, z ∈ prefixTreeVertices Xset) ∧
      List.IsChain (ArePrefixTreeNeighbors Xset) w := Iff.rfl

/-- A simple path in the prefix tree of `Xset` is a duplicate-free prefix-tree walk. -/
@[expose] def IsPrefixTreePath (Xset : Finset (List A)) (w : List (List A)) : Prop :=
  IsPrefixTreeWalk Xset w ∧ w.Nodup

/-- Definitional characterization of `IsPrefixTreePath`. -/
@[simp]
theorem isPrefixTreePath_iff (Xset : Finset (List A)) (w : List (List A)) :
    IsPrefixTreePath Xset w ↔ IsPrefixTreeWalk Xset w ∧ w.Nodup := Iff.rfl

/-- Reversing a prefix-tree walk yields a prefix-tree walk. -/
theorem IsPrefixTreeWalk.reverse {Xset : Finset (List A)} {w : List (List A)}
    (hw : IsPrefixTreeWalk Xset w) : IsPrefixTreeWalk Xset w.reverse := by
  rcases hw with ⟨hne, hverts, hchain⟩
  refine ⟨List.reverse_ne_nil_iff.2 hne, fun z hz ↦ hverts z (List.mem_reverse.1 hz), ?_⟩
  rw [List.isChain_iff_getElem] at hchain ⊢; intro i hi; rw [List.length_reverse] at hi
  simp only [List.getElem_reverse]
  have hidx : w.length - 1 - (i + 1) + 1 = w.length - 1 - i := by omega
  have hstep := hchain (w.length - 1 - (i +
    1)) (by omega); simp only [hidx] at hstep; exact hstep.symm

/-- For any `v, u ∈ prefixTreeVertices Xset`, `prefixTreePath v u` is a simple prefix-tree path
starting at `v` and ending at `u`. -/
theorem isPrefixTreePath_prefixTreePath {Xset : Finset (List A)} {v u : List A}
    (hv : v ∈ prefixTreeVertices Xset) (hu : u ∈ prefixTreeVertices Xset) :
    IsPrefixTreePath Xset (prefixTreePath v u) ∧
      (prefixTreePath v u).head? = some v ∧ (prefixTreePath v u).getLast? = some u := by
  have hverts : ∀ z ∈ prefixTreePath v u, z ∈ prefixTreeVertices Xset := fun z hz ↦ by
    rcases prefix_left_or_right_of_mem_prefixTreePath hz with hzv | hzu
    · exact mem_prefixTreeVertices_of_prefix hzv hv
    · exact mem_prefixTreeVertices_of_prefix hzu hu
  have hchain : List.IsChain (ArePrefixTreeNeighbors Xset) (prefixTreePath v u) := by
    rw [List.isChain_iff_getElem]; intro i hi
    refine ⟨hverts _ (List.getElem_mem _), hverts _ (List.getElem_mem _), ?_⟩
    have hlen := length_prefixTreePath v u
    have hlv := length_lcp_le_left v u; have hlu := length_lcp_le_right v u
    by_cases hi1 : i + 1 < v.length - (lcp v u).length
    · rw [getElem_prefixTreePath_lt (by omega), getElem_prefixTreePath_lt hi1]
      have hsub : v.length - (i + 1) + 1 = v.length - i := by omega
      refine Or.inr ?_; rw [← hsub]; exact isImmediateExtension_take_of_lt (by omega)
    · by_cases hik : i < v.length - (lcp v u).length
      · rw [getElem_prefixTreePath_lt hik, getElem_prefixTreePath_ge (Nat.not_lt.1 hi1) hi]
        have hi_eq : v.length - i = (lcp v u).length + 1 := by omega
        have hi1_eq : (lcp v u).length + (i + 1 - (v.length - (lcp v u).length)) =
            (lcp v u).length := by omega
        rw [hi_eq, hi1_eq, IsSeqPrefix.take_length_eq (lcp_prefix_right v u)]; refine Or.inr ?_
        have htake_lcp : v.take (lcp v u).length = lcp v u :=
          IsSeqPrefix.take_length_eq (lcp_prefix_left v u)
        conv_lhs => rw [← htake_lcp]
        exact isImmediateExtension_take_of_lt (by omega)
      · rw [getElem_prefixTreePath_ge (Nat.not_lt.1 hik) (by omega),
          getElem_prefixTreePath_ge (by omega) hi]
        have hstep : (lcp v u).length + (i + 1 - (v.length - (lcp v u).length)) =
            (lcp v u).length + (i - (v.length - (lcp v u).length)) + 1 := by omega
        rw [hstep]; exact Or.inl (isImmediateExtension_take_of_lt (by omega))
  exact ⟨⟨⟨prefixTreePath_ne_nil v u, hverts, hchain⟩, nodup_prefixTreePath v u⟩,
    head?_prefixTreePath v u, getLast?_prefixTreePath v u⟩

/-- If every sequence in `Xset` has length at most `n` and `v, u ∈ prefixTreeVertices Xset`, then
`(prefixTreePath v u).length ≤ 2 * n + 1`. -/
theorem length_prefixTreePath_le_two_mul_add_one {Xset : Finset (List A)} {n : ℕ}
    (hlen : ∀ x ∈ Xset, x.length ≤ n) {v u : List A}
    (hv : v ∈ prefixTreeVertices Xset) (hu : u ∈ prefixTreeVertices Xset) :
    (prefixTreePath v u).length ≤ 2 * n + 1 := by
  obtain ⟨xv, hxv, hvxv⟩ := (mem_prefixTreeVertices_iff Xset v).1 hv
  obtain ⟨xu, hxu, huxu⟩ := (mem_prefixTreeVertices_iff Xset u).1 hu
  have hv_le : v.length ≤ n := hvxv.length_le.trans (hlen xv hxv)
  have hu_le : u.length ≤ n := huxu.length_le.trans (hlen xu hxu)
  have hpath := length_prefixTreePath_le v u; omega

end PrefixTreePaths

/-! ## Section 4.2 & Appendix B.5: Multi-Step Tree-Traversal Lemma B.2 -/

section TreeCutAndLemmaB2

variable {A : Type*} [DecidableEq A]

/-- **Single-Step Cut-Edge Lemma**: across a prefix-tree edge `(v, u)`, no neighbor `x ≠ u` of
`y ∉ prefixTreeReachable Xset v u` can enter `prefixTreeReachable Xset v u`. -/
theorem not_mem_prefixTreeReachable_of_neighbor_ne {Xset : Finset (List A)} {v u x y : List A}
    (h : ArePrefixTreeNeighbors Xset v u) (hxy : ArePrefixTreeNeighbors Xset x y)
    (hy : y ∉ prefixTreeReachable Xset v u) (hxu : x ≠ u) :
    x ∉ prefixTreeReachable Xset v u := by
  intro hx
  have hy_uv : y ∈ prefixTreeReachable Xset u v := by
    rw [prefixTreeReachable_symm_eq_sdiff h, Finset.mem_sdiff]; exact ⟨hxy.2.1, hy⟩
  rcases h.2.2 with hvu | huv
  · obtain ⟨_, hux⟩ := (mem_prefixTreeReachable_of_child hvu).1 hx
    obtain ⟨_, hnot_uy⟩ := (mem_prefixTreeReachable_of_parent hvu).1 hy_uv
    rcases hxy.2.2 with hxy_imm | hyx_imm
    · exact hnot_uy (hux.trans hxy_imm.1)
    · rcases isSeqPrefix_or_isSeqPrefix_of_isSeqPrefix hyx_imm.1 hux with hyu | huy
      · by_cases hlen_eq : u.length = x.length
        · exact hxu (hux.eq_of_length hlen_eq).symm
        · have hyu_eq : y = u := hyu.eq_of_length (by
            have := hyx_imm.2; have := hux.length_le; have := hyu.length_le; omega)
          exact hnot_uy (hyu_eq ▸ List.prefix_refl u)
      · exact hnot_uy huy
  · obtain ⟨_, hnot_vx⟩ := (mem_prefixTreeReachable_of_parent huv).1 hx
    obtain ⟨_, hvy⟩ := (mem_prefixTreeReachable_of_child huv).1 hy_uv
    rcases hxy.2.2 with hxy_imm | hyx_imm
    · rcases isSeqPrefix_or_isSeqPrefix_of_isSeqPrefix hxy_imm.1 hvy with hxv | hvx
      · by_cases hlen_eq : x.length = v.length
        · exact ne_of_mem_prefixTreeReachable hx (hxv.eq_of_length hlen_eq)
        · have hxv_len : x.length = u.length := by
            have := hxy_imm.2; have := hxv.length_le; have := huv.2; have := hvy.length_le; omega
          exact hxu (by
            rw [← IsSeqPrefix.take_length_eq hxv, ← IsSeqPrefix.take_length_eq huv.1, hxv_len])
      · exact hnot_vx hvx
    · exact hnot_vx (hvy.trans hyx_imm.1)

/-- **Tree Cut-Edge Lemma**: if `v, u` are prefix-tree neighbors and `w` is any prefix-tree walk
ending at `v` (`w.getLast? = some v`) that avoids `u` (`u ∉ w`), then every vertex `z ∈ w` lies
outside `prefixTreeReachable Xset v u`. -/
theorem not_mem_prefixTreeReachable_of_walk_avoiding {Xset : Finset (List A)} {v u : List A}
    (h : ArePrefixTreeNeighbors Xset v u) {w : List (List A)}
    (hw : IsPrefixTreeWalk Xset w) (hlast : w.getLast? = some v) (hu_not : u ∉ w) :
    ∀ z ∈ w, z ∉ prefixTreeReachable Xset v u := by
  induction w with
  | nil => exact (hw.1 rfl).elim
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast; subst hlast
      intro z hz; rw [List.mem_singleton.1 hz]; exact not_mem_prefixTreeReachable_self Xset a u
    | cons b tail =>
      obtain ⟨hab, hchain'⟩ := List.isChain_cons_cons.1 hw.2.2
      have hwalk' : IsPrefixTreeWalk Xset (b :: tail) :=
        ⟨List.cons_ne_nil b tail, fun z hz ↦ hw.2.1 z (List.mem_cons_of_mem a hz), hchain'⟩
      have hlast' : (b :: tail).getLast? = some v := by simpa using hlast
      have hu_not' : u ∉ b :: tail := fun hmem ↦ hu_not (List.mem_cons_of_mem a hmem)
      have hb_not := ih hwalk' hlast' hu_not' b (List.mem_cons_self ..)
      have ha_not := not_mem_prefixTreeReachable_of_neighbor_ne h hab hb_not
        fun heq ↦ hu_not (heq ▸ List.mem_cons_self ..)
      intro z hz; rcases List.mem_cons.1 hz with rfl | hz'
      · exact ha_not
      · exact ih hwalk' hlast' hu_not' z hz'

private lemma mem_prefixTreeReachable_of_neighbor_cut {Xset : Finset (List A)}
    {w u v u' : List A} (hwu : ArePrefixTreeNeighbors Xset w u)
    (hv : v ∈ prefixTreeReachable Xset u w) (hu' : u' ∈ prefixTreeReachable Xset w u) :
    u' ∈ prefixTreeReachable Xset v u := by
  rcases hwu.2.2 with hwu_imm | huw_imm
  · obtain ⟨_, hnot_uv⟩ := (mem_prefixTreeReachable_of_parent hwu_imm).1 hv
    obtain ⟨hu'_vert, huu'⟩ := (mem_prefixTreeReachable_of_child hwu_imm).1 hu'
    exact (mem_prefixTreeReachable_of_not_prefix hnot_uv).2 ⟨hu'_vert, huu'⟩
  · obtain ⟨_, hwv⟩ := (mem_prefixTreeReachable_of_child huw_imm).1 hv
    obtain ⟨hu'_vert, _⟩ := (mem_prefixTreeReachable_of_parent huw_imm).1 hu'
    have htake : v.take (u.length + 1) = w :=
      take_length_add_one_eq_of_isImmediateExtension huw_imm hwv
    refine (mem_prefixTreeReachable_of_prefix (huw_imm.1.trans hwv)).2 ⟨hu'_vert, ?_⟩
    rwa [htake]

private lemma isWalk_of_isWalk_append {Xset : Finset (List A)} {s t : List (List A)}
    (hst : IsPrefixTreeWalk Xset (s ++ t)) (hs : s ≠ []) : IsPrefixTreeWalk Xset s := by
  rcases hst with ⟨_, hverts, hchain⟩
  refine ⟨hs, fun z hz ↦ hverts z (List.mem_append_left t hz), ?_⟩
  rw [List.isChain_iff_getElem] at hchain ⊢; intro i hi
  have hstep := hchain i (by rw [List.length_append]; omega)
  simpa only [List.getElem_append_left (by omega : i < s.length),
    List.getElem_append_left hi] using hstep

private lemma isWalk_right_of_isWalk_append {Xset : Finset (List A)} {s t : List (List A)}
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

/-- **Definition 4.3 Graph-Theoretic Equivalence**: for distinct vertices
$v, u \in \mathbb{V}$ and any $u' \in \mathbb{V}$, $u' \in \mathbb{V}_{v \to u}$ if and only if
there exists a simple path $p$ in the prefix tree starting at $v$, ending at $u'$, and passing
through $u$ (with $u' \ne v$). -/
theorem mem_prefixTreeReachable_iff_exists_isPrefixTreePath {Xset : Finset (List A)}
    {v u u' : List A} (hv : v ∈ prefixTreeVertices Xset) (hu : u ∈ prefixTreeVertices Xset)
    (hvu_ne : v ≠ u) (hu' : u' ∈ prefixTreeVertices Xset) :
    u' ∈ prefixTreeReachable Xset v u ↔
      ∃ p : List (List A), IsPrefixTreePath Xset p ∧
        p.head? = some v ∧ p.getLast? = some u' ∧ u ∈ p ∧ u' ≠ v := by
  refine ⟨fun hreach ↦ ?_, fun ⟨p, hp, hhead, hlast, hu_mem, _⟩ ↦ ?_⟩
  · obtain ⟨hpath, hp_head, hp_last⟩ := isPrefixTreePath_prefixTreePath hv hu'
    refine ⟨prefixTreePath v u', hpath, hp_head, hp_last, ?_, ne_of_mem_prefixTreeReachable hreach⟩
    by_cases huv : u <+: v
    · obtain ⟨_, hnot_take⟩ := (mem_prefixTreeReachable_of_prefix huv).1 hreach
      refine mem_prefixTreePath_of_prefix_left huv ?_
      by_contra hlt; push Not at hlt
      have hlen_lt : u.length < v.length := by
        by_contra hle; exact hvu_ne (huv.eq_of_length (le_antisymm huv.length_le (by omega))).symm
      have htake_lcp : v.take (u.length + 1) <+: lcp v u' := by
        rcases isSeqPrefix_or_isSeqPrefix_of_isSeqPrefix (List.take_prefix (u.length + 1) v)
          (lcp_prefix_left v u') with h1 | h2
        · exact h1
        · have hl := h2.length_le
          simp only [List.length_take, Nat.min_eq_left (Nat.succ_le_of_lt hlen_lt)] at hl
          have hlen_eq : (lcp v u').length = (v.take (u.length + 1)).length := by
            simp only [List.length_take, Nat.min_eq_left (Nat.succ_le_of_lt hlen_lt)]; omega
          exact (h2.eq_of_length hlen_eq) ▸ List.prefix_refl _
      exact hnot_take (htake_lcp.trans (lcp_prefix_right v u'))
    · obtain ⟨_, huu'⟩ := (mem_prefixTreeReachable_of_not_prefix huv).1 hreach
      refine mem_prefixTreePath_of_prefix_right huu' ?_
      by_contra hlt; push Not at hlt
      rcases isSeqPrefix_or_isSeqPrefix_of_isSeqPrefix huu' (lcp_prefix_right v u') with h1 | h2
      · exact huv (h1.trans (lcp_prefix_left v u'))
      · have hl := h2.length_le; omega
  · obtain ⟨s, t, rfl⟩ := List.append_of_mem hu_mem; rcases hp with ⟨hwalk, hnodup⟩
    have hs_ne : s ≠ [] := by rintro rfl; simp at hhead; exact hvu_ne hhead.symm
    have hu_not_s : u ∉ s := by
      rw [List.nodup_append] at hnodup
      exact fun hus ↦ hnodup.2.2 u hus u (List.mem_cons_self ..) rfl
    have hsu_walk : IsPrefixTreeWalk Xset (s ++ [u]) :=
      isWalk_of_isWalk_append (by simpa [List.append_assoc] using hwalk)
        (List.append_ne_nil_of_right_ne_nil s (List.cons_ne_nil u []))
    let w := s.getLast hs_ne
    have hw_last : s.getLast? = some w := List.getLast?_eq_some_getLast hs_ne
    have hwu_edge : ArePrefixTreeNeighbors Xset w u := by
      have hchain_su := hsu_walk.2.2; rw [List.isChain_iff_getElem] at hchain_su
      have hs_pos : 0 < s.length := List.length_pos_iff.2 hs_ne
      have hi1 : s.length - 1 < (s ++ [u]).length := by simp
      have hi2 : s.length - 1 + 1 < (s ++ [u]).length := by simp; omega
      have hstep := hchain_su (s.length - 1) hi2
      have hw_eq : s[s.length - 1]'(by omega) = w := (List.getLast_eq_getElem hs_ne).symm
      have h1 : (s ++ [u])[s.length - 1]'hi1 = w := by
        simp [List.getElem_append_left (by omega : s.length - 1 < s.length), hw_eq]
      have h2 : (s ++ [u])[s.length - 1 + 1]'hi2 = u := by
        have hidx : s.length - 1 + 1 = s.length := by omega
        simp [hidx]
      rw [h1, h2] at hstep; exact ⟨hstep.1, hu, hstep.2.2⟩
    have hv_mem_s : v ∈ s := by
      rw [List.head?_append_of_ne_nil _ hs_ne] at hhead; exact List.mem_of_head? hhead
    have hv_uv : v ∈ prefixTreeReachable Xset u w := by
      rw [prefixTreeReachable_symm_eq_sdiff hwu_edge, Finset.mem_sdiff]
      exact ⟨hv, not_mem_prefixTreeReachable_of_walk_avoiding hwu_edge
        (isWalk_of_isWalk_append hwalk hs_ne) hw_last hu_not_s v hv_mem_s⟩
    have hut_walk : IsPrefixTreeWalk Xset (u :: t) :=
      isWalk_right_of_isWalk_append hwalk (List.cons_ne_nil u t)
    have hw_not_ut : w ∉ u :: t := by
      rw [List.nodup_append] at hnodup
      exact fun hwu_mem ↦ hnodup.2.2 w (List.mem_of_getLast? hw_last) w hwu_mem rfl
    have hu'_mem_ut : u' ∈ u :: t := by
      rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil u t)] at hlast
      exact List.mem_of_getLast? hlast
    have hu'_wu : u' ∈ prefixTreeReachable Xset w u := by
      rw [prefixTreeReachable_symm_eq_sdiff hwu_edge.symm, Finset.mem_sdiff]
      exact ⟨hu', not_mem_prefixTreeReachable_of_walk_avoiding hwu_edge.symm hut_walk.reverse
        (by simp) (fun hmem ↦ hw_not_ut (List.mem_reverse.1 hmem))
        u' (List.mem_reverse.2 hu'_mem_ut)⟩
    exact mem_prefixTreeReachable_of_neighbor_cut hwu_edge hv_uv hu'_wu

end TreeCutAndLemmaB2

section ARIMECPosteriorWalk

/-- A single ARIMEC partition-lifted posterior update at vertex `z` transitioning from `γ_prev`
to `γ_curr`. -/
@[expose] def IsARIMECPosteriorStep.{uA, uY} {A : Type uA} [DecidableEq A]
    (Xset : Finset (List A)) (z : List A) (γ_prev γ_curr : PMF Xset) : Prop :=
  ∃ (Y : Type uY) (_ : Fintype Y) (q : PMF Y)
    (γB : PMF ((prefixTreePartition Xset z).blocks × Y))
    (hγB : IsPMFCoupling γB ((prefixTreePartition Xset z).blockPMF γ_prev) q) (y : Y),
    γ_curr = posteriorPMF (liftBlockCoupling (prefixTreePartition Xset z) γ_prev γB hγB) y

/-- Definitional characterization of `IsARIMECPosteriorStep`. -/
@[simp]
theorem isARIMECPosteriorStep_iff.{uA, uY} {A : Type uA} [DecidableEq A]
    (Xset : Finset (List A)) (z : List A) (γ_prev γ_curr : PMF Xset) :
    IsARIMECPosteriorStep.{uA, uY} Xset z γ_prev γ_curr ↔
      ∃ (Y : Type uY) (_ : Fintype Y) (q : PMF Y)
        (γB : PMF ((prefixTreePartition Xset z).blocks × Y))
        (hγB : IsPMFCoupling γB ((prefixTreePartition Xset z).blockPMF γ_prev) q) (y : Y),
        γ_curr = posteriorPMF (liftBlockCoupling (prefixTreePartition Xset z) γ_prev γB hγB) y :=
  Iff.rfl

/-- Every partition-lifted posterior update at vertex `z` satisfies `IsARIMECPosteriorStep`. -/
theorem isARIMECPosteriorStep_posteriorPMF_liftBlockCoupling.{uA, uY}
    {A : Type uA} [DecidableEq A] {Y : Type uY} [Fintype Y]
    (Xset : Finset (List A)) (z : List A) (γ_prev : PMF Xset) {q : PMF Y}
    (γB : PMF ((prefixTreePartition Xset z).blocks × Y))
    (hγB : IsPMFCoupling γB ((prefixTreePartition Xset z).blockPMF γ_prev) q) (y : Y) :
    IsARIMECPosteriorStep.{uA, uY} Xset z γ_prev
      (posteriorPMF (liftBlockCoupling (prefixTreePartition Xset z) γ_prev γB hγB) y) :=
  ⟨Y, inferInstance, q, γB, hγB, y, rfl⟩

/-- Every one-step `arimecStepCoupling` posterior update at vertex `z` satisfies
`IsARIMECPosteriorStep`. -/
theorem isARIMECPosteriorStep_posteriorPMF_arimecStepCoupling.{uA, uY}
    {A : Type uA} [DecidableEq A] {Y : Type uY} [Fintype Y]
    (Xset : Finset (List A)) (z : List A) (γ_prev : PMF Xset) {q : PMF Y}
    (γB : PMF ((prefixTreePartition Xset z).blocks × Y))
    (hγB : IsPMFCoupling γB ((prefixTreePartition Xset z).blockPMF γ_prev) q) (y : Y) :
    IsARIMECPosteriorStep.{uA, uY} Xset z γ_prev
      (posteriorPMF (arimecStepCoupling Xset z γ_prev γB hγB) y) :=
  ⟨Y, inferInstance, q, γB, hγB, y, rfl⟩

/-- Every positive-probability step of `arimecChainCoupling` satisfies `IsARIMECPosteriorStep`
at the selected prefix-tree vertex `v m h`. -/
theorem isARIMECPosteriorStep_posteriorPMF_arimecChainCoupling.{uA, uY}
    {A : Type uA} [DecidableEq A] (Xset : Finset (List A))
    {Y : ℕ → Type uY} [∀ j, Fintype (Y j)]
    (μ : PMF Xset) (νCond : ∀ m : ℕ, PrefixSpace Y m → PMF (Y m))
    (v : ∀ m : ℕ, PrefixSpace Y m → List A)
    (mec : ∀ (m : ℕ) (h : PrefixSpace Y m) (p : PMF Xset),
      {γB : PMF ((prefixTreePartition Xset (v m h)).blocks × Y m) //
        IsPMFCoupling γB ((prefixTreePartition Xset (v m h)).blockPMF p) (νCond m h)})
    (m : ℕ) {h : PrefixSpace Y m} {y : Y m}
    (hh : autoregressiveMarginal νCond m h ≠ 0) (hy : νCond m h y ≠ 0) :
    IsARIMECPosteriorStep.{uA, uY} Xset (v m h)
      (posteriorPMF (arimecChainCoupling Xset μ νCond v mec m) h)
      (posteriorPMF (arimecChainCoupling Xset μ νCond v mec (m + 1)) (h, y)) :=
  let γm := arimecChainCoupling Xset μ νCond v mec m
  ⟨Y m, inferInstance, νCond m h, (mec m h (posteriorPMF γm h)).1,
    (mec m h (posteriorPMF γm h)).2, y,
    posteriorPMF_imecStepCoupling_eq (isPMFCoupling_arimecChainCoupling Xset μ νCond v mec m)
      (fun h' ↦ prefixTreePartition Xset (v m h')) _ _ hh hy⟩

variable {A : Type*} [DecidableEq A]

/-- Every single ARIMEC partition-lifted posterior update at `z ∉ prefixTreeReachable Xset v u`
preserves proportionality on `directionalBlock Xset v u`. -/
theorem isProportionalOnBlock_of_isARIMECPosteriorStep {Xset : Finset (List A)}
    {v u z : List A} (h : ArePrefixTreeNeighbors Xset v u)
    (hz : z ∈ prefixTreeVertices Xset) (hnot : z ∉ prefixTreeReachable Xset v u)
    {γ_prev γ_curr : PMF Xset} (hstep : IsARIMECPosteriorStep Xset z γ_prev γ_curr) :
    IsProportionalOnBlock γ_curr γ_prev (directionalBlock Xset v u) := by
  rcases hstep with ⟨Y, instF, q, γB, hγB, y, rfl⟩
  exact isProportionalOnBlock_posteriorPMF_liftBlockCoupling h hz hnot γ_prev γB hγB y

private theorem isProportionalOnBlock_arimec_of_forall_not_mem {Xset : Finset (List A)}
    {v u : List A} (h : ArePrefixTreeNeighbors Xset v u) {w : List (List A)}
    (hw_ne : w ≠ []) (hw_verts : ∀ z ∈ w, z ∈ prefixTreeVertices Xset)
    (havoid : ∀ z ∈ w, z ∉ prefixTreeReachable Xset v u)
    {γs : List (PMF Xset)} {γ_init γ_final : PMF Xset}
    (hγ_head : γs.head? = some γ_init) (hγ_last : γs.getLast? = some γ_final)
    (hsteps : List.Forall₂ (fun z p ↦ IsARIMECPosteriorStep Xset z p.1 p.2)
      w (γs.zip γs.tail)) :
    IsProportionalOnBlock γ_final γ_init (directionalBlock Xset v u) := by
  induction w generalizing γs γ_init with
  | nil => exact (hw_ne rfl).elim
  | cons z rest ih =>
    cases γs with
    | nil => simp at hγ_head
    | cons γ₀ γrest =>
      simp only [List.head?_cons, Option.some.injEq] at hγ_head; subst hγ_head
      cases γrest with
      | nil => simp at hsteps
      | cons γ₁ γtail =>
        simp only [List.tail_cons, List.zip_cons_cons, List.forall₂_cons] at hsteps
        obtain ⟨hstep₀, hsteps'⟩ := hsteps
        have hprop₀ := isProportionalOnBlock_of_isARIMECPosteriorStep h
          (hw_verts z (List.mem_cons_self ..)) (havoid z (List.mem_cons_self ..)) hstep₀
        cases rest with
        | nil =>
          cases γtail with
          | nil =>
            simp only [List.getLast?_cons_cons, List.getLast?_singleton,
              Option.some.injEq] at hγ_last
            subst hγ_last; exact hprop₀
          | cons _ _ => simp at hsteps'
        | cons z' rest' =>
          exact hprop₀.trans (ih (List.cons_ne_nil z' rest')
            (fun z₁ hz₁ ↦ hw_verts z₁ (List.mem_cons_of_mem z hz₁))
            (fun z₁ hz₁ ↦ havoid z₁ (List.mem_cons_of_mem z hz₁))
            rfl (by simpa using hγ_last) hsteps')

/-- **Multi-Step Tree-Traversal Lemma B.2**: along any prefix-tree walk `w`
ending at `v` and avoiding `u`, ARIMEC posterior updates preserve proportionality on
`directionalBlock Xset v u`. -/
theorem isProportionalOnBlock_arimec_walk {Xset : Finset (List A)} {v u : List A}
    (h : ArePrefixTreeNeighbors Xset v u) {w : List (List A)}
    (hw : IsPrefixTreeWalk Xset w) (hlast : w.getLast? = some v) (hu_not : u ∉ w)
    {γs : List (PMF Xset)} {γ_init γ_final : PMF Xset}
    (hγ_head : γs.head? = some γ_init) (hγ_last : γs.getLast? = some γ_final)
    (hsteps : List.Forall₂ (fun z p ↦ IsARIMECPosteriorStep Xset z p.1 p.2)
      w (γs.zip γs.tail)) :
    IsProportionalOnBlock γ_final γ_init (directionalBlock Xset v u) :=
  isProportionalOnBlock_arimec_of_forall_not_mem h hw.1 hw.2.1
    (not_mem_prefixTreeReachable_of_walk_avoiding h hw hlast hu_not)
    hγ_head hγ_last hsteps

/-- **Lemma B.2 Combined Posterior Update Formulas**: complement and
normalized proportionality update rules between `γ_init` and `γ_final` along an avoiding walk. -/
theorem arimec_walk_posterior_rules {Xset : Finset (List A)} {v u : List A}
    (h : ArePrefixTreeNeighbors Xset v u) {w : List (List A)}
    (hw : IsPrefixTreeWalk Xset w) (hlast : w.getLast? = some v) (hu_not : u ∉ w)
    {γs : List (PMF Xset)} {γ_init γ_final : PMF Xset}
    (hγ_head : γs.head? = some γ_init) (hγ_last : γs.getLast? = some γ_final)
    (hsteps : List.Forall₂ (fun z p ↦ IsARIMECPosteriorStep Xset z p.1 p.2)
      w (γs.zip γs.tail)) :
    (prefixTreePartition Xset u).blockMassReal γ_final (directionalBlock Xset u v) =
        1 - (prefixTreePartition Xset v).blockMassReal γ_final (directionalBlock Xset v u) ∧
      ((prefixTreePartition Xset v).blockMassReal γ_init (directionalBlock Xset v u) ≠ 0 →
        ∀ B' ∈ (prefixTreePartition Xset u).blocks, B' ≠ directionalBlock Xset u v →
          (prefixTreePartition Xset u).blockMassReal γ_final B' =
            (prefixTreePartition Xset u).blockMassReal γ_init B' *
              ((1 - (prefixTreePartition Xset u).blockMassReal γ_final
                (directionalBlock Xset u v)) /
                (prefixTreePartition Xset v).blockMassReal γ_init
                  (directionalBlock Xset v u))) := by
  have hprop := isProportionalOnBlock_arimec_walk h hw hlast hu_not hγ_head hγ_last hsteps
  exact ⟨blockMassReal_directionalBlock_symm h γ_final,
    fun hinit B' hB' hne ↦ blockMassReal_eq_of_isProportionalOnBlock h hprop hinit hB' hne⟩

/-- **Edge-Suffix Proportionality along a Simple Path**: if `path` is a simple prefix-tree path
starting at `v` containing `(w₁, w₂)` as a directed edge, and `suff` is a prefix-tree walk
ending at `v` that avoids `w₂` (`w₂ ∉ suff`) with matching ARIMEC posterior updates `γSuff` from
`γ_init` to `γ_curr`, then `γ_curr` is proportional to `γ_init` on
`directionalBlock Xset w₁ w₂`. -/
theorem isProportionalOnBlock_arimec_suffix_of_edge {Xset : Finset (List A)}
    {path : List (List A)} {v w₁ w₂ : List A}
    (hpath : IsPrefixTreePath Xset path) (hhead : path.head? = some v)
    (hedge_mem : ∃ pPrefix pSuffix, path = pPrefix ++ w₁ :: w₂ :: pSuffix)
    {suff : List (List A)} (hsuff : IsPrefixTreeWalk Xset suff)
    (hsuff_last : suff.getLast? = some v) (hw₂_not : w₂ ∉ suff)
    {γSuff : List (PMF Xset)} {γ_init γ_curr : PMF Xset}
    (hγ_head : γSuff.head? = some γ_init) (hγ_last : γSuff.getLast? = some γ_curr)
    (hsteps : List.Forall₂ (fun z p ↦ IsARIMECPosteriorStep Xset z p.1 p.2)
      suff (γSuff.zip γSuff.tail)) :
    IsProportionalOnBlock γ_curr γ_init (directionalBlock Xset w₁ w₂) := by
  obtain ⟨pPrefix, pSuffix, rfl⟩ := hedge_mem
  have hedge : ArePrefixTreeNeighbors Xset w₁ w₂ := (List.isChain_cons_cons.1
    (isWalk_right_of_isWalk_append hpath.1 (List.cons_ne_nil w₁ (w₂ :: pSuffix))).2.2).1
  let q : List (List A) := pPrefix ++ [w₁]
  have hp_assoc : pPrefix ++ w₁ :: w₂ :: pSuffix = q ++ w₂ :: pSuffix := by simp [q]
  have hq_ne : q ≠ [] := List.append_ne_nil_of_right_ne_nil pPrefix (List.cons_ne_nil w₁ [])
  have hq_walk : IsPrefixTreeWalk Xset q := isWalk_of_isWalk_append (hp_assoc ▸ hpath.1) hq_ne
  have hq_head : q.head? = some v := by rwa [hp_assoc, List.head?_append_of_ne_nil _ hq_ne] at hhead
  have hq_last : q.getLast? = some w₁ := by simp [q]
  have hw₂_not_q : w₂ ∉ q := by
    have hnodup := hpath.2; rw [hp_assoc, List.nodup_append] at hnodup
    exact fun hw₂q ↦ hnodup.2.2 w₂ hw₂q w₂ (List.mem_cons_self ..) rfl
  cases hq_eq : q with
  | nil => exact (hq_ne hq_eq).elim
  | cons q₀ qTail =>
    rw [hq_eq, List.head?_cons, Option.some.injEq] at hq_head; subst hq_head
    have hcomb_verts : ∀ z ∈ suff ++ qTail, z ∈ prefixTreeVertices Xset := fun z hz ↦ by
      rcases List.mem_append.1 hz with hzs | hzq
      · exact hsuff.2.1 z hzs
      · exact hq_walk.2.1 z (hq_eq ▸ List.mem_cons_of_mem q₀ hzq)
    have hcomb_chain : List.IsChain (ArePrefixTreeNeighbors Xset) (suff ++ qTail) := by
      rw [List.isChain_append]; refine ⟨hsuff.2.2, ?_, fun a ha b hb ↦ ?_⟩
      · have hqc := hq_walk.2.2; rw [hq_eq, List.isChain_cons] at hqc; exact hqc.2
      · rw [hsuff_last, Option.mem_some_iff] at ha; subst ha
        cases qTail with
        | nil => simp at hb
        | cons y qTail' =>
          simp only [List.head?_cons, Option.mem_some_iff] at hb; subst hb
          have hqc := hq_walk.2.2; rw [hq_eq, List.isChain_cons_cons] at hqc; exact hqc.1
    have hcomb_last : (suff ++ qTail).getLast? = some w₁ := by
      cases qTail with
      | nil => rw [hq_eq, List.getLast?_singleton, Option.some.injEq] at hq_last
               simpa [hq_last] using hsuff_last
      | cons y qTail' => rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil y qTail')]
                         simpa [hq_eq] using hq_last
    have hw₂_not_comb : w₂ ∉ suff ++ qTail := fun hw₂c ↦ by
      rcases List.mem_append.1 hw₂c with hzs | hzq
      · exact hw₂_not hzs
      · exact hw₂_not_q (hq_eq ▸ List.mem_cons_of_mem q₀ hzq)
    have hcomb_avoid := not_mem_prefixTreeReachable_of_walk_avoiding hedge
      ⟨List.append_ne_nil_of_left_ne_nil hsuff.1 qTail, hcomb_verts, hcomb_chain⟩
      hcomb_last hw₂_not_comb
    exact isProportionalOnBlock_arimec_of_forall_not_mem hedge hsuff.1 hsuff.2.1
      (fun z hz ↦ hcomb_avoid z (List.mem_append_left qTail hz)) hγ_head hγ_last hsteps

end ARIMECPosteriorWalk

/-! ## Section 4.2 & Appendix B.5: Proposition 4.1 -/

section PathPosteriorComputation

variable {A : Type*} [DecidableEq A]

/-- Single-edge posterior table update along `(v, u)` from `curr_v` and `prev_u`. -/
@[expose] def edgePosteriorUpdate (Xset : Finset (List A)) (v u : List A)
    (curr_v prev_u : Finset Xset → ℝ) (B : Finset Xset) : ℝ :=
  if B = directionalBlock Xset u v then 1 - curr_v (directionalBlock Xset v u)
  else prev_u B * (curr_v (directionalBlock Xset v u) / (1 - prev_u (directionalBlock Xset u v)))

/-- Single-edge correctness of `edgePosteriorUpdate` along adjacent vertices `(v, u)`. -/
theorem edgePosteriorUpdate_eq_blockMassReal {Xset : Finset (List A)} {v u : List A}
    (h : ArePrefixTreeNeighbors Xset v u) {γ_curr γ_prev : PMF Xset}
    {curr_v prev_u : Finset Xset → ℝ}
    (hcurr : ∀ B ∈ (prefixTreePartition Xset v).blocks,
      curr_v B = (prefixTreePartition Xset v).blockMassReal γ_curr B)
    (hprev_tab : ∀ B ∈ (prefixTreePartition Xset u).blocks,
      prev_u B = (prefixTreePartition Xset u).blockMassReal γ_prev B)
    (hprop : IsProportionalOnBlock γ_curr γ_prev (directionalBlock Xset v u))
    (hprev_nz : (prefixTreePartition Xset v).blockMassReal γ_prev (directionalBlock Xset v u) ≠ 0)
    {B : Finset Xset} (hB : B ∈ (prefixTreePartition Xset u).blocks) :
    edgePosteriorUpdate Xset v u curr_v prev_u B =
      (prefixTreePartition Xset u).blockMassReal γ_curr B := by
  have hBvu_mem := directionalBlock_mem_blocks h.2.1 h.ne
  have hBuv_mem := directionalBlock_mem_blocks h.1 h.ne.symm
  dsimp only [edgePosteriorUpdate]; split_ifs with hBeq
  · subst hBeq; rw [hcurr _ hBvu_mem, blockMassReal_directionalBlock_symm h γ_curr]
  · rw [hprev_tab _ hB, hcurr _ hBvu_mem, hprev_tab _ hBuv_mem]
    have hsub : 1 - (prefixTreePartition Xset u).blockMassReal γ_prev
        (directionalBlock Xset u v) =
        (prefixTreePartition Xset v).blockMassReal γ_prev (directionalBlock Xset v u) := by
      linarith [blockMassReal_directionalBlock_add_symm h γ_prev]
    rw [hsub, ← mul_div_assoc, div_eq_iff hprev_nz]
    exact (blockMassReal_mul_eq_of_isProportionalOnBlock h hprop hB hBeq).symm

/-- Iterated edgewise posterior table update along an arbitrary vertex list `w`. -/
@[expose] def walkPosteriorUpdate (Xset : Finset (List A))
    (prevTable : List A → Finset Xset → ℝ) :
    List (List A) → (Finset Xset → ℝ) → (Finset Xset → ℝ)
  | [], curr => curr
  | [_], curr => curr
  | w₁ :: w₂ :: rest, curr =>
    walkPosteriorUpdate Xset prevTable (w₂ :: rest)
      (edgePosteriorUpdate Xset w₁ w₂ curr (prevTable w₂))

/-- Pathwise posterior table update from `v` to `u` along `prefixTreePath v u`. -/
@[expose] def pathPosteriorUpdate (Xset : Finset (List A)) (v u : List A)
    (curr_v : Finset Xset → ℝ) (prevTable : List A → Finset Xset → ℝ) : Finset Xset → ℝ :=
  walkPosteriorUpdate Xset prevTable (prefixTreePath v u) curr_v

private theorem walkPosteriorUpdate_eq_blockMassReal {Xset : Finset (List A)}
    {γ_curr : PMF Xset} {γPrev : List A → PMF Xset}
    {prevTable : List A → Finset Xset → ℝ} {w : List (List A)} {z : List A}
    (hlast : w.getLast? = some z)
    (hchain : List.IsChain (ArePrefixTreeNeighbors Xset) w)
    (hprev_tab : ∀ x ∈ w, ∀ B ∈ (prefixTreePartition Xset x).blocks,
      prevTable x B = (prefixTreePartition Xset x).blockMassReal (γPrev x) B)
    (hprop_chain : List.IsChain (fun w₁ w₂ ↦
      IsProportionalOnBlock γ_curr (γPrev w₂) (directionalBlock Xset w₁ w₂) ∧
        (prefixTreePartition Xset w₁).blockMassReal (γPrev w₂)
          (directionalBlock Xset w₁ w₂) ≠ 0) w)
    {curr : Finset Xset → ℝ}
    (hcurr : ∀ w₀, w.head? = some w₀ → ∀ B ∈ (prefixTreePartition Xset w₀).blocks,
      curr B = (prefixTreePartition Xset w₀).blockMassReal γ_curr B) :
    ∀ B ∈ (prefixTreePartition Xset z).blocks,
      walkPosteriorUpdate Xset prevTable w curr B =
        (prefixTreePartition Xset z).blockMassReal γ_curr B := by
  induction w generalizing curr with
  | nil => simp at hlast
  | cons w₁ rest ih =>
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast; exact hcurr w₁ rfl
    | cons w₂ tail =>
      obtain ⟨hedge, hchain'⟩ := List.isChain_cons_cons.1 hchain
      obtain ⟨⟨hprop, hnz⟩, hprop_chain'⟩ := List.isChain_cons_cons.1 hprop_chain
      have hcurr₂ : ∀ B ∈ (prefixTreePartition Xset w₂).blocks,
          edgePosteriorUpdate Xset w₁ w₂ curr (prevTable w₂) B =
            (prefixTreePartition Xset w₂).blockMassReal γ_curr B :=
        fun B hB ↦ edgePosteriorUpdate_eq_blockMassReal hedge (hcurr w₁ rfl)
          (hprev_tab w₂ (List.mem_cons_of_mem w₁ (List.mem_cons_self ..))) hprop hnz hB
      exact ih (by simpa using hlast) hchain'
        (fun x hx ↦ hprev_tab x (List.mem_cons_of_mem w₁ hx)) hprop_chain'
        (fun w₀ hw₀ ↦ by
          simp only [List.head?_cons, Option.some.injEq] at hw₀
          subst hw₀; exact hcurr₂)

/-- **Proposition 4.1, Exactness**: `pathPosteriorUpdate` recovers
the exact block masses of `γ_curr` at `u` from `curr_v` and cached `prevTable` values along
`prefixTreePath v u`. -/
theorem pathPosteriorUpdate_eq_blockMassReal {Xset : Finset (List A)} {v u : List A}
    (hv : v ∈ prefixTreeVertices Xset) (hu : u ∈ prefixTreeVertices Xset)
    {γ_curr : PMF Xset} {γPrev : List A → PMF Xset}
    {curr_v : Finset Xset → ℝ} {prevTable : List A → Finset Xset → ℝ}
    (hcurr : ∀ B ∈ (prefixTreePartition Xset v).blocks,
      curr_v B = (prefixTreePartition Xset v).blockMassReal γ_curr B)
    (hprev_tab : ∀ x ∈ prefixTreePath v u, ∀ B ∈ (prefixTreePartition Xset x).blocks,
      prevTable x B = (prefixTreePartition Xset x).blockMassReal (γPrev x) B)
    (hprop_chain : List.IsChain (fun w₁ w₂ ↦
      IsProportionalOnBlock γ_curr (γPrev w₂) (directionalBlock Xset w₁ w₂) ∧
        (prefixTreePartition Xset w₁).blockMassReal (γPrev w₂)
          (directionalBlock Xset w₁ w₂) ≠ 0) (prefixTreePath v u)) :
    ∀ B ∈ (prefixTreePartition Xset u).blocks,
      pathPosteriorUpdate Xset v u curr_v prevTable B =
        (prefixTreePartition Xset u).blockMassReal γ_curr B := by
  obtain ⟨hpath, hhead, hlast⟩ := isPrefixTreePath_prefixTreePath hv hu
  exact walkPosteriorUpdate_eq_blockMassReal hlast hpath.1.2.2 hprev_tab hprop_chain
    (fun w₀ hw₀ ↦ by rw [hhead, Option.some.injEq] at hw₀; subst hw₀; exact hcurr)

/-- **Proposition 4.1, Block-Update Complexity Bound**: updating block
posteriors along `prefixTreePath v u` updates at most `(2 * n + 1) * (Fintype.card A + 2)`
block probabilities. -/
theorem pathPosteriorUpdate_block_updates_le [Fintype A] {Xset : Finset (List A)} {n : ℕ}
    (hlen : ∀ x ∈ Xset, x.length ≤ n) {v u : List A}
    (hv : v ∈ prefixTreeVertices Xset) (hu : u ∈ prefixTreeVertices Xset) :
    ((prefixTreePath v u).map fun w ↦ (prefixTreePartition Xset w).blocks.card).sum ≤
      (2 * n + 1) * (Fintype.card A + 2) := by
  have hsum : ∀ l : List (List A),
      (l.map fun w ↦ (prefixTreePartition Xset w).blocks.card).sum ≤
        l.length * (Fintype.card A + 2) := fun l ↦ by
    induction l with
    | nil => simp
    | cons w rest ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_one_mul]
      rw [add_comm (rest.length * (Fintype.card A + 2))]
      exact add_le_add (card_prefixTreePartition_blocks_le Xset w) ih
  exact (hsum (prefixTreePath v u)).trans
    (Nat.mul_le_mul_right _ (length_prefixTreePath_le_two_mul_add_one hlen hv hu))

/-- Number of scalar arithmetic operations per target partition block in `edgePosteriorUpdate`. -/
@[expose] def edgePosteriorBlockOps : ℕ := 4

/-- Number of scalar arithmetic operations performed by `edgePosteriorUpdate` at target `u`. -/
@[expose] def edgePosteriorOps (Xset : Finset (List A)) (u : List A) : ℕ :=
  edgePosteriorBlockOps * (prefixTreePartition Xset u).blocks.card

@[simp]
theorem edgePosteriorOps_eq (Xset : Finset (List A)) (u : List A) :
    edgePosteriorOps Xset u = 4 * (prefixTreePartition Xset u).blocks.card := rfl

/-- Single-edge posterior update requires at most `4 * (Fintype.card A + 2)` scalar ops. -/
theorem edgePosteriorOps_le [Fintype A] (Xset : Finset (List A)) (u : List A) :
    edgePosteriorOps Xset u ≤ 4 * (Fintype.card A + 2) :=
  Nat.mul_le_mul_left 4 (card_prefixTreePartition_blocks_le Xset u)

/-- Total scalar arithmetic operations performed by `walkPosteriorUpdate` along a vertex list. -/
@[expose] def walkPosteriorOps (Xset : Finset (List A)) : List (List A) → ℕ
  | [] => 0
  | [_] => 0
  | _ :: w₂ :: rest => edgePosteriorOps Xset w₂ + walkPosteriorOps Xset (w₂ :: rest)

@[simp] theorem walkPosteriorOps_nil (Xset : Finset (List A)) : walkPosteriorOps Xset [] = 0 := rfl
@[simp] theorem walkPosteriorOps_singleton (Xset : Finset (List A)) (v : List A) :
    walkPosteriorOps Xset [v] = 0 := rfl
@[simp] theorem walkPosteriorOps_cons_cons (Xset : Finset (List A))
    (w₁ w₂ : List A) (rest : List (List A)) :
    walkPosteriorOps Xset (w₁ :: w₂ :: rest) =
      edgePosteriorOps Xset w₂ + walkPosteriorOps Xset (w₂ :: rest) := rfl

/-- Total scalar arithmetic operations performed by `pathPosteriorUpdate Xset v u`. -/
@[expose] def pathPosteriorOps (Xset : Finset (List A)) (v u : List A) : ℕ :=
  walkPosteriorOps Xset (prefixTreePath v u)

theorem pathPosteriorOps_def (Xset : Finset (List A)) (v u : List A) :
    pathPosteriorOps Xset v u = walkPosteriorOps Xset (prefixTreePath v u) := rfl

/-- Exact arithmetic operation count along `w` equals `4` times block counts along `w.tail`. -/
theorem walkPosteriorOps_eq_four_mul_tail_sum (Xset : Finset (List A)) (w : List (List A)) :
    walkPosteriorOps Xset w =
      4 * (w.tail.map fun u ↦ (prefixTreePartition Xset u).blocks.card).sum := by
  induction w with
  | nil => simp
  | cons w₁ rest ih =>
    cases rest with
    | nil => simp
    | cons w₂ tail =>
      simp only [walkPosteriorOps_cons_cons, edgePosteriorOps_eq, List.tail_cons,
        List.map_cons, List.sum_cons, mul_add] at ih ⊢; omega

/-- Operation count along `w` is bounded by `4` times the sum of block counts along `w`. -/
theorem walkPosteriorOps_le_four_mul_sum (Xset : Finset (List A)) (w : List (List A)) :
    walkPosteriorOps Xset w ≤
      4 * (w.map fun u ↦ (prefixTreePartition Xset u).blocks.card).sum := by
  rw [walkPosteriorOps_eq_four_mul_tail_sum]
  cases w with
  | nil => simp
  | cons w₁ rest => simp only [List.tail_cons, List.map_cons, List.sum_cons]; omega

/-- **Proposition 4.1, Arithmetic Operation Complexity Bound**: updating
block posteriors along `prefixTreePath v u` requires at most
`4 * (2 * n + 1) * (Fintype.card A + 2)` scalar arithmetic operations. -/
theorem pathPosteriorUpdate_ops_le [Fintype A] {Xset : Finset (List A)} {n : ℕ}
    (hlen : ∀ x ∈ Xset, x.length ≤ n) {v u : List A}
    (hv : v ∈ prefixTreeVertices Xset) (hu : u ∈ prefixTreeVertices Xset) :
    pathPosteriorOps Xset v u ≤ 4 * (2 * n + 1) * (Fintype.card A + 2) := by
  calc pathPosteriorOps Xset v u
      = walkPosteriorOps Xset (prefixTreePath v u) := rfl
    _ ≤ 4 * ((prefixTreePath v u).map fun w ↦ (prefixTreePartition Xset w).blocks.card).sum :=
        walkPosteriorOps_le_four_mul_sum Xset (prefixTreePath v u)
    _ ≤ 4 * ((2 * n + 1) * (Fintype.card A + 2)) :=
        Nat.mul_le_mul_left 4 (pathPosteriorUpdate_block_updates_le hlen hv hu)
    _ = 4 * (2 * n + 1) * (Fintype.card A + 2) := by ring

/-- Every nonempty suffix `w.drop k` (`k < w.length`) of a prefix-tree walk is a prefix-tree
walk. -/
theorem isPrefixTreeWalk_drop {Xset : Finset (List A)} {w : List (List A)}
    (hw : IsPrefixTreeWalk Xset w) {k : ℕ} (hk : k < w.length) :
    IsPrefixTreeWalk Xset (w.drop k) := by
  have hne : w.drop k ≠ [] := fun hnil ↦ by
    have := congrArg List.length hnil; rw [List.length_drop, List.length_nil] at this; omega
  exact isWalk_right_of_isWalk_append ((List.take_append_drop k w).symm ▸ hw) hne

private lemma getLast?_drop_of_lt {α : Type*} {w : List α} {k : ℕ} (hk : k < w.length) :
    (w.drop k).getLast? = w.getLast? := by
  have hne : w.drop k ≠ [] := fun hnil ↦ by
    have := congrArg List.length hnil; rw [List.length_drop, List.length_nil] at this; omega
  conv_rhs => rw [← List.take_append_drop k w]
  rw [List.getLast?_append_of_ne_nil _ hne]

private lemma forall₂_zip_tail_drop {α β : Type*} {R : α → β × β → Prop}
    {w : List α} {γs : List β} (hsteps : List.Forall₂ R w (γs.zip γs.tail)) (k : ℕ) :
    List.Forall₂ R (w.drop k) ((γs.drop k).zip (γs.drop k).tail) := by
  induction k generalizing w γs with
  | zero => simpa using hsteps
  | succ k ih =>
    cases w with
    | nil => cases γs with | nil => simp | cons _ t => cases t <;> simp_all
    | cons _ _ =>
      cases γs with
      | nil => simp at hsteps
      | cons _ γrest =>
        cases γrest with
        | nil => simp at hsteps
        | cons _ _ =>
          simp only [List.tail_cons, List.zip_cons_cons, List.forall₂_cons] at hsteps
          simpa using ih hsteps.2

private lemma length_eq_succ_of_forall₂_zip_tail {α β : Type*} {R : α → β × β → Prop}
    {w : List α} {γs : List β} (hw : w ≠ []) (hsteps : List.Forall₂ R w (γs.zip γs.tail)) :
    γs.length = w.length + 1 := by
  have hlen := hsteps.length_eq; rw [List.length_zip, List.length_tail] at hlen
  have := List.length_pos_iff.2 hw; omega

private lemma walkPosteriorUpdate_congr {Xset : Finset (List A)}
    {pt₁ pt₂ : List A → Finset Xset → ℝ} {w : List (List A)} (curr : Finset Xset → ℝ)
    (h : ∀ x ∈ w.tail, pt₁ x = pt₂ x) :
    walkPosteriorUpdate Xset pt₁ w curr = walkPosteriorUpdate Xset pt₂ w curr := by
  induction w generalizing curr with
  | nil => rfl
  | cons w₁ rest ih =>
    cases rest with
    | nil => rfl
    | cons w₂ tail =>
      simp only [walkPosteriorUpdate]; rw [h w₂ (List.mem_cons_self ..)]
      exact ih _ fun x hx ↦ h x (List.mem_cons_of_mem w₂ hx)

private lemma isChain_of_forall_append {α : Type*} {R : α → α → Prop} {p : List α}
    (h : ∀ w₁ w₂, (∃ s t, p = s ++ w₁ :: w₂ :: t) → R w₁ w₂) : List.IsChain R p := by
  induction p with
  | nil => simp
  | cons a rest ih =>
    cases rest with
    | nil => simp
    | cons b tail =>
      rw [List.isChain_cons_cons]
      exact ⟨h a b ⟨[], tail, rfl⟩, ih fun w₁ w₂ ⟨s, t, hst⟩ ↦ h w₁ w₂ ⟨a :: s, t, by simp [hst]⟩⟩

private lemma ne_head_of_mem_append_cons_cons {α : Type*} {p s t : List α} {v w₁ w₂ : α}
    (hp : p = s ++ w₁ :: w₂ :: t) (hhead : p.head? = some v) (hnodup : p.Nodup) : w₂ ≠ v := by
  subst hp; cases s with
  | nil =>
    simp only [List.nil_append, List.head?_cons, Option.some.injEq] at hhead hnodup ⊢
    subst hhead; rw [List.nodup_cons] at hnodup
    exact fun heq ↦ hnodup.1 (heq ▸ List.mem_cons_self ..)
  | cons a s' =>
    simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hhead
    subst hhead; rw [List.nodup_append] at hnodup
    exact fun heq ↦ hnodup.2.2 a (List.mem_cons_self ..) w₂
      (List.mem_cons_of_mem w₁ (List.mem_cons_self ..)) heq.symm

/-- **Proposition 4.1, End-to-End Global-Walk Exactness**: given
a prefix-tree walk `globalWalk` ending at `v` with ARIMEC posterior trajectory `γGlobal` ending
at `γ_curr` and avoiding-suffix split indices `splitIdx`, `pathPosteriorUpdate` recovers the exact
block masses of `γ_curr` at `u`. -/
theorem pathPosteriorUpdate_eq_blockMassReal_of_globalWalk
    {Xset : Finset (List A)} {v u : List A}
    (hv : v ∈ prefixTreeVertices Xset) (hu : u ∈ prefixTreeVertices Xset)
    {globalWalk : List (List A)} (hglobal : IsPrefixTreeWalk Xset globalWalk)
    (hglobal_last : globalWalk.getLast? = some v)
    {γGlobal : List (PMF Xset)} {γ_curr : PMF Xset}
    (hγ_last : γGlobal.getLast? = some γ_curr)
    (hsteps : List.Forall₂ (fun z p ↦ IsARIMECPosteriorStep Xset z p.1 p.2)
      globalWalk (γGlobal.zip γGlobal.tail))
    (splitIdx : List A → ℕ)
    (hsplit_lt : ∀ x ∈ prefixTreePath v u, x ≠ v → splitIdx x < globalWalk.length)
    (hsplit_avoid : ∀ x ∈ prefixTreePath v u, x ≠ v → x ∉ globalWalk.drop (splitIdx x))
    {γPrev : List A → PMF Xset}
    (hγ_prev : ∀ x ∈ prefixTreePath v u, x ≠ v →
      (γGlobal.drop (splitIdx x)).head? = some (γPrev x))
    {curr_v : Finset Xset → ℝ} {prevTable : List A → Finset Xset → ℝ}
    (hcurr : ∀ B ∈ (prefixTreePartition Xset v).blocks,
      curr_v B = (prefixTreePartition Xset v).blockMassReal γ_curr B)
    (hprev_tab : ∀ x ∈ prefixTreePath v u, x ≠ v →
      ∀ B ∈ (prefixTreePartition Xset x).blocks,
        prevTable x B = (prefixTreePartition Xset x).blockMassReal (γPrev x) B)
    (hprev_nz : List.IsChain (fun w₁ w₂ ↦
      (prefixTreePartition Xset w₁).blockMassReal (γPrev w₂)
        (directionalBlock Xset w₁ w₂) ≠ 0) (prefixTreePath v u)) :
    ∀ B ∈ (prefixTreePartition Xset u).blocks,
      pathPosteriorUpdate Xset v u curr_v prevTable B =
        (prefixTreePartition Xset u).blockMassReal γ_curr B := by
  obtain ⟨hpath, hhead, _⟩ := isPrefixTreePath_prefixTreePath hv hu
  have hγ_len := length_eq_succ_of_forall₂_zip_tail hglobal.1 hsteps
  let γPrev' : List A → PMF Xset := fun x ↦ if x = v then γ_curr else γPrev x
  let prevTable' : List A → Finset Xset → ℝ := fun x ↦ if x = v then curr_v else prevTable x
  have hprev_tab' : ∀ x ∈ prefixTreePath v u, ∀ B ∈ (prefixTreePartition Xset x).blocks,
      prevTable' x B = (prefixTreePartition Xset x).blockMassReal (γPrev' x) B := by
    intro x hx B hB; dsimp only [prevTable', γPrev']
    split_ifs with hxv
    · subst hxv; exact hcurr B hB
    · exact hprev_tab x hx hxv B hB
  have hprop_chain : List.IsChain (fun w₁ w₂ ↦
      IsProportionalOnBlock γ_curr (γPrev' w₂) (directionalBlock Xset w₁ w₂) ∧
        (prefixTreePartition Xset w₁).blockMassReal (γPrev' w₂)
          (directionalBlock Xset w₁ w₂) ≠ 0) (prefixTreePath v u) := by
    refine isChain_of_forall_append fun w₁ w₂ ⟨s, t, hp_eq⟩ ↦ ?_
    have hw₂_mem : w₂ ∈ prefixTreePath v u := by rw [hp_eq]; simp
    have hw₂_ne : w₂ ≠ v := ne_head_of_mem_append_cons_cons hp_eq hhead hpath.2
    have hk_lt : splitIdx w₂ < globalWalk.length := hsplit_lt w₂ hw₂_mem hw₂_ne
    have hk_γ_lt : splitIdx w₂ < γGlobal.length := by omega
    have hprop := isProportionalOnBlock_arimec_suffix_of_edge hpath hhead ⟨s, t, hp_eq⟩
      (isPrefixTreeWalk_drop hglobal hk_lt) ((getLast?_drop_of_lt hk_lt).trans hglobal_last)
      (hsplit_avoid w₂ hw₂_mem hw₂_ne) (hγ_prev w₂ hw₂_mem hw₂_ne)
      ((getLast?_drop_of_lt hk_γ_lt).trans hγ_last) (forall₂_zip_tail_drop hsteps (splitIdx w₂))
    have hnz : (prefixTreePartition Xset w₁).blockMassReal (γPrev w₂)
        (directionalBlock Xset w₁ w₂) ≠ 0 := by
      have hchain : List.IsChain (fun a b ↦ (prefixTreePartition Xset a).blockMassReal
          (γPrev b) (directionalBlock Xset a b) ≠ 0) (s ++ w₁ :: w₂ :: t) := hp_eq ▸ hprev_nz
      exact (List.isChain_cons_cons.1 (List.isChain_append.1 hchain).2.1).1
    simpa [γPrev', hw₂_ne] using ⟨hprop, hnz⟩
  have hcongr : pathPosteriorUpdate Xset v u curr_v prevTable =
      pathPosteriorUpdate Xset v u curr_v prevTable' := by
    refine walkPosteriorUpdate_congr curr_v fun x hx ↦ ?_
    have hv_not_tail : v ∉ (prefixTreePath v u).tail := by
      cases hp : prefixTreePath v u with
      | nil => simp
      | cons _ _ =>
        have hnodup := hpath.2; rw [hp, List.head?_cons, Option.some.injEq] at hhead; subst hhead
        rw [hp, List.nodup_cons] at hnodup; exact hnodup.1
    simp [prevTable', show x ≠ v from fun heq ↦ hv_not_tail (heq ▸ hx)]
  rw [hcongr]; exact pathPosteriorUpdate_eq_blockMassReal hv hu hcurr hprev_tab' hprop_chain

/-- Split index in `globalWalk` immediately after the last occurrence of `x` (or `0`). -/
@[expose] def lastVisitSplitIdx {α : Type*} [DecidableEq α] : List α → α → ℕ
  | [], _ => 0
  | z :: rest, x =>
    if x ∈ rest then lastVisitSplitIdx rest x + 1 else if z = x then 1 else 0

/-- Suffix of `globalWalk` strictly following the last visit to `x`. -/
@[expose] def lastVisitSuffix {α : Type*} [DecidableEq α] (globalWalk : List α) (x : α) :
    List α :=
  globalWalk.drop (lastVisitSplitIdx globalWalk x)

/-- Posterior distribution immediately following the last visit to `x` in `globalWalk`. -/
@[expose] def lastVisitPosterior {V X : Type*} [DecidableEq V]
    (globalWalk : List V) (γGlobal : List (PMF X)) (γ₀ : PMF X) (x : V) : PMF X :=
  (γGlobal.drop (lastVisitSplitIdx globalWalk x)).head?.getD γ₀

/-- `lastVisitSplitIdx globalWalk x ≤ globalWalk.length`. -/
theorem lastVisitSplitIdx_le_length {α : Type*} [DecidableEq α]
    (globalWalk : List α) (x : α) : lastVisitSplitIdx globalWalk x ≤ globalWalk.length := by
  induction globalWalk with
  | nil => simp [lastVisitSplitIdx]
  | cons z rest ih => simp only [lastVisitSplitIdx, List.length_cons]; split_ifs <;> omega

/-- `x` does not belong to `lastVisitSuffix globalWalk x`. -/
theorem not_mem_lastVisitSuffix {α : Type*} [DecidableEq α]
    (globalWalk : List α) (x : α) : x ∉ lastVisitSuffix globalWalk x := by
  induction globalWalk with
  | nil => simp [lastVisitSuffix, lastVisitSplitIdx]
  | cons z rest ih =>
    simp only [lastVisitSuffix, lastVisitSplitIdx]; split_ifs with hmem hzx
    · exact ih
    · simpa using hmem
    · intro hm; rcases List.mem_cons.1 hm with rfl | hm'
      · exact hzx rfl
      · exact hmem hm'

/-- Characterization of `lastVisitSplitIdx` for unvisited and visited vertices. -/
theorem lastVisitSplitIdx_spec {α : Type*} [DecidableEq α]
    (globalWalk : List α) (x : α) :
    (x ∉ globalWalk ∧ lastVisitSplitIdx globalWalk x = 0) ∨
      (0 < lastVisitSplitIdx globalWalk x ∧
        ∃ hlt : lastVisitSplitIdx globalWalk x - 1 < globalWalk.length,
          globalWalk[lastVisitSplitIdx globalWalk x - 1]'hlt = x ∧
          ∀ j : ℕ, lastVisitSplitIdx globalWalk x - 1 < j →
            ∀ hj : j < globalWalk.length, globalWalk[j]'hj ≠ x) := by
  induction globalWalk with
  | nil => exact Or.inl ⟨by simp, rfl⟩
  | cons z rest ih =>
    by_cases hmem : x ∈ rest
    · rcases ih with ⟨hnot, _⟩ | ⟨_, hlt, hget, hmax⟩
      · exact (hnot hmem).elim
      · have hidx : lastVisitSplitIdx (z :: rest) x = lastVisitSplitIdx rest x + 1 :=
          ite_eq_left hmem
        refine Or.inr ⟨by rw [hidx]; omega, by rw [hidx, List.length_cons]; omega, ?_,
          fun j hj_gt hj_lt ↦ ?_⟩
        · have heq : lastVisitSplitIdx (z :: rest) x - 1 = (lastVisitSplitIdx rest x - 1) + 1 := by
            rw [hidx]; omega
          simpa [heq] using hget
        · cases j with
          | zero => rw [hidx] at hj_gt; omega
          | succ j' => rw [hidx] at hj_gt; exact hmax j' (by omega) (Nat.succ_lt_succ_iff.1 hj_lt)
    · by_cases hzx : z = x
      · subst hzx; have hidx : lastVisitSplitIdx (z :: rest) z = 1 := by
          simp [lastVisitSplitIdx, hmem]
        refine Or.inr ⟨by rw [hidx]; omega, by rw [hidx, List.length_cons]; omega,
          by simp [hidx], fun j hj_gt hj_lt ↦ ?_⟩
        rw [hidx] at hj_gt
        cases j with | zero => omega | succ j' => exact fun heq ↦ hmem (heq ▸ List.getElem_mem _)
      · refine Or.inl ⟨fun hm ↦ ?_, by simp [lastVisitSplitIdx, hmem, hzx]⟩
        rcases List.mem_cons.1 hm with rfl | hm'
        · exact hzx rfl
        · exact hmem hm'

/-- When `globalWalk` ends at `v` and `x ≠ v`,
`lastVisitSplitIdx globalWalk x < globalWalk.length`. -/
theorem lastVisitSplitIdx_lt_length_of_ne {α : Type*} [DecidableEq α]
    {globalWalk : List α} {v x : α} (hlast : globalWalk.getLast? = some v) (hxv : x ≠ v) :
    lastVisitSplitIdx globalWalk x < globalWalk.length := by
  by_contra hge
  have heq : lastVisitSplitIdx globalWalk x = globalWalk.length :=
    le_antisymm (lastVisitSplitIdx_le_length globalWalk x) (Nat.not_lt.1 hge)
  rcases lastVisitSplitIdx_spec globalWalk x with ⟨_, h0⟩ | ⟨hpos, hlt, hget, _⟩
  · have hnil : globalWalk = [] := List.length_eq_zero_iff.1 (heq ▸ h0); simp [hnil] at hlast
  · have hne : globalWalk ≠ [] := List.length_pos_iff.1 (by omega)
    rw [List.getLast?_eq_some_getLast hne, Option.some.injEq] at hlast
    have hlast_eq : globalWalk.getLast hne = x := by
      rw [List.getLast_eq_getElem]; convert hget using 2; omega
    exact hxv (hlast_eq.symm.trans hlast)

/-- When `globalWalk` is a prefix-tree walk ending at `v` and `x ≠ v`,
`lastVisitSuffix globalWalk x` is a prefix-tree walk ending at `v`. -/
theorem isPrefixTreeWalk_lastVisitSuffix {Xset : Finset (List A)}
    {globalWalk : List (List A)} {v x : List A}
    (hglobal : IsPrefixTreeWalk Xset globalWalk) (hlast : globalWalk.getLast? = some v)
    (hxv : x ≠ v) :
    IsPrefixTreeWalk Xset (lastVisitSuffix globalWalk x) ∧
      (lastVisitSuffix globalWalk x).getLast? = some v :=
  have hlt := lastVisitSplitIdx_lt_length_of_ne hlast hxv
  ⟨isPrefixTreeWalk_drop hglobal hlt, (getLast?_drop_of_lt hlt).trans hlast⟩

/-- `(γGlobal.drop (lastVisitSplitIdx globalWalk x)).head?` equals
`some (lastVisitPosterior globalWalk γGlobal γ₀ x)` when `γGlobal.length =
  globalWalk.length + 1`. -/
theorem head?_drop_eq_some_lastVisitPosterior {V X : Type*} [DecidableEq V]
    {globalWalk : List V} {γGlobal : List (PMF X)} {γ₀ : PMF X}
    (hlen : γGlobal.length = globalWalk.length + 1) (x : V) :
    (γGlobal.drop (lastVisitSplitIdx globalWalk x)).head? =
      some (lastVisitPosterior globalWalk γGlobal γ₀ x) := by
  have hk : lastVisitSplitIdx globalWalk x < γGlobal.length := by
    have := lastVisitSplitIdx_le_length globalWalk x; omega
  have hhead : (γGlobal.drop (lastVisitSplitIdx globalWalk x)).head? =
      some (γGlobal[lastVisitSplitIdx globalWalk x]'hk) := by
    rw [List.head?_eq_getElem?, List.getElem?_drop, add_zero, List.getElem?_eq_getElem hk]
  rw [lastVisitPosterior, hhead]; rfl

/-- When `x ∉ globalWalk` and `γGlobal.head? = some γ₀`,
`lastVisitPosterior globalWalk γGlobal γ₀ x = γ₀`. -/
theorem lastVisitPosterior_of_not_mem {V X : Type*} [DecidableEq V]
    {globalWalk : List V} {γGlobal : List (PMF X)} {γ₀ : PMF X}
    (hγ_head : γGlobal.head? = some γ₀) {x : V} (hx : x ∉ globalWalk) :
    lastVisitPosterior globalWalk γGlobal γ₀ x = γ₀ := by
  rcases lastVisitSplitIdx_spec globalWalk x with ⟨_, h0⟩ | ⟨_, hlt, hget, _⟩
  · simp [lastVisitPosterior, h0, hγ_head]
  · exact (hx (hget ▸ List.getElem_mem hlt)).elim

/-- When `x ∈ globalWalk` and `γGlobal.length = globalWalk.length + 1`,
`lastVisitPosterior globalWalk γGlobal γ₀ x` equals `γGlobal[k + 1]` at the last visit `k`. -/
theorem lastVisitPosterior_of_mem {V X : Type*} [DecidableEq V]
    {globalWalk : List V} {γGlobal : List (PMF X)} (γ₀ : PMF X)
    (hlen : γGlobal.length = globalWalk.length + 1) {x : V} (hx : x ∈ globalWalk) :
    ∃ (k : ℕ) (hk : k < globalWalk.length) (hkγ : k + 1 < γGlobal.length),
      globalWalk[k]'hk = x ∧
      (∀ j : ℕ, k < j → ∀ hj : j < globalWalk.length, globalWalk[j]'hj ≠ x) ∧
      lastVisitPosterior globalWalk γGlobal γ₀ x = γGlobal[k + 1]'hkγ := by
  rcases lastVisitSplitIdx_spec globalWalk x with ⟨hnot, _⟩ | ⟨_, hlt, hget, hmax⟩
  · exact (hnot hx).elim
  · refine ⟨lastVisitSplitIdx globalWalk x - 1, hlt, by omega, hget, hmax, ?_⟩
    have hkγ : lastVisitSplitIdx globalWalk x < γGlobal.length := by omega
    have heq : (lastVisitSplitIdx globalWalk x - 1) + 1 = lastVisitSplitIdx globalWalk x := by omega
    simp only [lastVisitPosterior, List.head?_eq_getElem?, List.getElem?_drop, add_zero,
      List.getElem?_eq_getElem hkγ, Option.getD_some]
    congr 1; exact heq.symm

/-- **Proposition 4.1, Last-Visit Global-Walk Corollary**: when
`prevTable x` caches `lastVisitPosterior globalWalk γGlobal γ₀ x` for each `x ≠ v` along
`prefixTreePath v u`, `pathPosteriorUpdate` recovers the exact block masses of `γ_curr` at `u`. -/
theorem pathPosteriorUpdate_eq_blockMassReal_of_lastVisitSuffix
    {Xset : Finset (List A)} {v u : List A}
    (hv : v ∈ prefixTreeVertices Xset) (hu : u ∈ prefixTreeVertices Xset)
    {globalWalk : List (List A)} (hglobal : IsPrefixTreeWalk Xset globalWalk)
    (hglobal_last : globalWalk.getLast? = some v)
    {γGlobal : List (PMF Xset)} {γ₀ γ_curr : PMF Xset}
    (hγ_last : γGlobal.getLast? = some γ_curr)
    (hsteps : List.Forall₂ (fun z p ↦ IsARIMECPosteriorStep Xset z p.1 p.2)
      globalWalk (γGlobal.zip γGlobal.tail))
    {curr_v : Finset Xset → ℝ} {prevTable : List A → Finset Xset → ℝ}
    (hcurr : ∀ B ∈ (prefixTreePartition Xset v).blocks,
      curr_v B = (prefixTreePartition Xset v).blockMassReal γ_curr B)
    (hprev_tab : ∀ x ∈ prefixTreePath v u, x ≠ v →
      ∀ B ∈ (prefixTreePartition Xset x).blocks,
        prevTable x B = (prefixTreePartition Xset x).blockMassReal
          (lastVisitPosterior globalWalk γGlobal γ₀ x) B)
    (hprev_nz : List.IsChain (fun w₁ w₂ ↦
      (prefixTreePartition Xset w₁).blockMassReal
        (lastVisitPosterior globalWalk γGlobal γ₀ w₂)
        (directionalBlock Xset w₁ w₂) ≠ 0) (prefixTreePath v u)) :
    ∀ B ∈ (prefixTreePartition Xset u).blocks,
      pathPosteriorUpdate Xset v u curr_v prevTable B =
        (prefixTreePartition Xset u).blockMassReal γ_curr B :=
  have hγ_len := length_eq_succ_of_forall₂_zip_tail hglobal.1 hsteps
  pathPosteriorUpdate_eq_blockMassReal_of_globalWalk hv hu hglobal hglobal_last hγ_last
    hsteps (lastVisitSplitIdx globalWalk)
    (fun _ _ hx_ne ↦ lastVisitSplitIdx_lt_length_of_ne hglobal_last hx_ne)
    (fun x _ _ ↦ not_mem_lastVisitSuffix globalWalk x)
    (fun x _ _ ↦ head?_drop_eq_some_lastVisitPosterior hγ_len x)
    hcurr hprev_tab hprev_nz

end PathPosteriorComputation

end Papers.arxiv_2405_19540

end
