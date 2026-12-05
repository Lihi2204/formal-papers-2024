module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Hamid Beigy, Mohammad Mahini, Salman Qadami, and
Morteza Saghafian, "Approximating Simplet Frequency Distribution for Simplicial Complexes",
arXiv:2402.16777 (v1), https://arxiv.org/abs/2402.16777v1. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Probability.MarkovChain.BottleneckRatio
public import Papers.arxiv_2402_16777.Simplet
public import Papers.arxiv_2402_16777.SamplingMarkovChain

/-!
# Refutation of the Logarithmic-Cubic Mixing-Time Bound for Simplet Sampling

This module constructs an explicit counterexample family refuting Lemma 3.5 of Beigy, Mahini,
Qadami, and Saghafian, *Approximating Simplet Frequency Distribution for Simplicial Complexes*
(arXiv:2402.16777v1), under all standing hypotheses of Section 3.2 (connected simplicial complex
$\mathcal{K}$ on $n \ge 3$ vertices, simplet size bound $m \ge 3$), using only standard Lean
axioms.

## Counterexample construction

For each height $h \ge 1$, the double complete binary tree $\mathcal{K}_h$ consists of two disjoint
complete binary trees of height $h$ (each with $N_h = 2^{h+1} - 1$ vertices, so $n_h = 2 N_h =
2^{h+2} - 2 \ge 6$ vertices in total) joined by a single bridge edge between their roots. Its
$1$-skeleton `doubleBinaryTreeGraph h` is connected, has maximum degree at most $3$, and has
diameter at most $2h + 1$, so $\ln(n_h)\,\Delta(\mathcal{K}_h)\,\mathrm{diam}(\mathcal{K}_h)^2 =
O(h^3)$.

On the other hand, the left-side cut $A_L \subseteq \mathcal{S}_{\mathcal{K}_h}^m$ of simplets
contained in the left tree satisfies:
- $\pi(A_L) \le 1/2$ by the left-right reflection involution;
- $|A_L| \ge 2^{h+1} - 2$ from the left tree edges;
- every transition leaving $A_L$ starts from a simplet containing the left root, and any connected
  $m$-bounded subset containing the left root lies within distance $m - 1$ of the root, hence
  within the top $2^m$ heap indices, giving at most $2^{2^m}$ boundary states (independent of $h$).

By the bottleneck-ratio lower bound
(`Matrix.sub_le_mixingTime_mul_bottleneckRatioOf_of_isPrimitive`), the mixing time satisfies
$$t_{\mathrm{mix}}(\varepsilon) \ge
  \frac{(1/2 - \varepsilon)\,(2^{h+1} - 2)}{2^{2^m}},$$
which grows exponentially in $h$ and therefore exceeds $C \ln(n_h)\,\Delta(\mathcal{K}_h)\,
\mathrm{diam}(\mathcal{K}_h)^2$ (and likewise $C \ln(|\mathcal{S}_{\mathcal{K}_h}^m|)\,
\Delta(\mathcal{P}_{\mathcal{K}_h}^m)\,\mathrm{diam}(\mathcal{P}_{\mathcal{K}_h}^m)^2$) for every
constant $C \in \mathbb{R}$ and sufficiently large $h$.

## Main declarations

- `Papers.arxiv_2402_16777.doubleBinaryTreeGraph`, `doubleBinaryTreeComplex`,
  `oneSkeleton_doubleBinaryTreeComplex`: the double complete binary tree counterexample family.
- `connected_doubleBinaryTreeGraph`, `maxDegree_doubleBinaryTreeGraph_le`,
  `diam_doubleBinaryTreeGraph_le`: standing connectivity, degree, and diameter bounds.
- `mixingTime_doubleBinaryTreeComplex_ge`: exponential lower bound on the mixing time.
- `exists_standing_hypotheses_witness`: non-vacuity witness for the standing hypotheses.
- `refute_lemma_mixingtime`, `refute_lemma_mixingtime_quarter`,
  `not_exists_mixingTime_le_const_mul_log_maxDegree_diam_sq`,
  `refute_lemma_mixingtime_state_graph`: refutations of the claimed mixing-time upper bounds.
-/

public section

namespace Papers.arxiv_2402_16777

open scoped BigOperators
open AbstractSimplicialComplex ProbabilityTheory

/-! ### 1. Double Complete Binary Tree Construction -/

section DoubleBinaryTree

private lemma two_le_pow_succ (h : ℕ) : 2 ≤ 2 ^ (h + 1) := by
  have h1 : 1 ≤ h + 1 := Nat.succ_le_succ (Nat.zero_le h)
  calc (2 : ℕ) = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ (h + 1) := Nat.pow_le_pow_right (by norm_num) h1

private lemma treeSize_pos (h : ℕ) : 0 < 2 ^ (h + 1) - 1 := by
  have := two_le_pow_succ h
  omega

private lemma three_le_treeSize {h : ℕ} (hh : 1 ≤ h) : 3 ≤ 2 ^ (h + 1) - 1 := by
  have h4 : 4 ≤ 2 ^ (h + 1) := by
    calc (4 : ℕ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (h + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

private lemma six_le_two_mul_treeSize {h : ℕ} (hh : 1 ≤ h) : 6 ≤ 2 * (2 ^ (h + 1) - 1) := by
  have := three_le_treeSize hh
  omega

private lemma nonempty_doubleBinaryTreeVertex (h : ℕ) :
    Nonempty (Fin (2 * (2 ^ (h + 1) - 1))) :=
  ⟨⟨0, by have := treeSize_pos h; omega⟩⟩

private def isLeft (h : ℕ) (v : Fin (2 * (2 ^ (h + 1) - 1))) : Bool :=
  decide (v.1 < 2 ^ (h + 1) - 1)

private def heapIdx (h : ℕ) (v : Fin (2 * (2 ^ (h + 1) - 1))) : ℕ :=
  if v.1 < 2 ^ (h + 1) - 1 then v.1 + 1 else v.1 - (2 ^ (h + 1) - 1) + 1

private lemma one_le_heapIdx (h : ℕ) (v : Fin (2 * (2 ^ (h + 1) - 1))) : 1 ≤ heapIdx h v := by
  unfold heapIdx
  split_ifs <;> omega

private lemma heapIdx_le_treeSize (h : ℕ) (v : Fin (2 * (2 ^ (h + 1) - 1))) :
    heapIdx h v ≤ 2 ^ (h + 1) - 1 := by
  unfold heapIdx
  split_ifs <;> omega

private lemma heapIdx_lt_pow (h : ℕ) (v : Fin (2 * (2 ^ (h + 1) - 1))) :
    heapIdx h v < 2 ^ (h + 1) := by
  have h1 := heapIdx_le_treeSize h v
  have h2 := two_le_pow_succ h
  omega

private lemma isLeft_eq_true_iff (h : ℕ) (v : Fin (2 * (2 ^ (h + 1) - 1))) :
    isLeft h v = true ↔ v.1 < 2 ^ (h + 1) - 1 := by
  simp [isLeft]

private lemma isLeft_eq_false_iff (h : ℕ) (v : Fin (2 * (2 ^ (h + 1) - 1))) :
    isLeft h v = false ↔ 2 ^ (h + 1) - 1 ≤ v.1 := by
  simp [isLeft]

private lemma heapIdx_of_isLeft_true {h : ℕ} {v : Fin (2 * (2 ^ (h + 1) - 1))}
    (hv : isLeft h v = true) : heapIdx h v = v.1 + 1 := by
  have hlt : v.1 < 2 ^ (h + 1) - 1 := (isLeft_eq_true_iff h v).mp hv
  simp [heapIdx, hlt]

private lemma heapIdx_of_isLeft_false {h : ℕ} {v : Fin (2 * (2 ^ (h + 1) - 1))}
    (hv : isLeft h v = false) : heapIdx h v = v.1 - (2 ^ (h + 1) - 1) + 1 := by
  have hge : 2 ^ (h + 1) - 1 ≤ v.1 := (isLeft_eq_false_iff h v).mp hv
  have hnot : ¬ v.1 < 2 ^ (h + 1) - 1 := by omega
  simp [heapIdx, hnot]

private lemma ext_of_isLeft_heapIdx {h : ℕ} {u v : Fin (2 * (2 ^ (h + 1) - 1))}
    (hside : isLeft h u = isLeft h v) (hidx : heapIdx h u = heapIdx h v) : u = v := by
  apply Fin.ext
  cases hu : isLeft h u with
  | true =>
    have hv : isLeft h v = true := hside.symm.trans hu
    have h1 := heapIdx_of_isLeft_true hu
    have h2 := heapIdx_of_isLeft_true hv
    omega
  | false =>
    have hv : isLeft h v = false := hside.symm.trans hu
    have h1 := heapIdx_of_isLeft_false hu
    have h2 := heapIdx_of_isLeft_false hv
    have hu' : 2 ^ (h + 1) - 1 ≤ u.1 := (isLeft_eq_false_iff h u).mp hu
    have hv' : 2 ^ (h + 1) - 1 ≤ v.1 := (isLeft_eq_false_iff h v).mp hv
    omega

private def mkVertex (h : ℕ) (left : Bool) (k : ℕ) (hk1 : 1 ≤ k)
    (hk2 : k ≤ 2 ^ (h + 1) - 1) : Fin (2 * (2 ^ (h + 1) - 1)) :=
  ⟨if left then k - 1 else (2 ^ (h + 1) - 1) + (k - 1), by cases left <;> simp <;> omega⟩

private lemma isLeft_mkVertex (h : ℕ) (left : Bool) (k : ℕ) (hk1 : 1 ≤ k)
    (hk2 : k ≤ 2 ^ (h + 1) - 1) : isLeft h (mkVertex h left k hk1 hk2) = left := by
  cases left
  · rw [isLeft_eq_false_iff]; simp [mkVertex]
  · rw [isLeft_eq_true_iff]; simp [mkVertex]; omega

private lemma heapIdx_mkVertex (h : ℕ) (left : Bool) (k : ℕ) (hk1 : 1 ≤ k)
    (hk2 : k ≤ 2 ^ (h + 1) - 1) : heapIdx h (mkVertex h left k hk1 hk2) = k := by
  cases left
  · have h1 := heapIdx_of_isLeft_false (isLeft_mkVertex h false k hk1 hk2)
    have hval : (mkVertex h false k hk1 hk2).1 = (2 ^ (h + 1) - 1) + (k - 1) := rfl
    rw [h1, hval]
    omega
  · have h1 := heapIdx_of_isLeft_true (isLeft_mkVertex h true k hk1 hk2)
    have hval : (mkVertex h true k hk1 hk2).1 = k - 1 := rfl
    rw [h1, hval]
    omega

private def leftRoot (h : ℕ) : Fin (2 * (2 ^ (h + 1) - 1)) :=
  mkVertex h true 1 le_rfl (treeSize_pos h)

private def sideRoot (h : ℕ) (left : Bool) : Fin (2 * (2 ^ (h + 1) - 1)) :=
  mkVertex h left 1 le_rfl (treeSize_pos h)

private lemma heapIdx_leftRoot (h : ℕ) : heapIdx h (leftRoot h) = 1 :=
  heapIdx_mkVertex h true 1 le_rfl (treeSize_pos h)

private lemma eq_sideRoot_of_heapIdx_eq_one {h : ℕ} {v : Fin (2 * (2 ^ (h + 1) - 1))}
    (hv : heapIdx h v = 1) : v = sideRoot h (isLeft h v) :=
  ext_of_isLeft_heapIdx (by rw [sideRoot, isLeft_mkVertex])
    (by rw [sideRoot, heapIdx_mkVertex, hv])

private lemma eq_leftRoot_of_isLeft_true_heapIdx_one {h : ℕ} {v : Fin (2 * (2 ^ (h + 1) - 1))}
    (hl : isLeft h v = true) (hv : heapIdx h v = 1) : v = leftRoot h :=
  ext_of_isLeft_heapIdx (by rw [hl, leftRoot, isLeft_mkVertex]) (by rw [hv, heapIdx_leftRoot])

private def swapSide (h : ℕ) :
    Fin (2 * (2 ^ (h + 1) - 1)) ≃ Fin (2 * (2 ^ (h + 1) - 1)) where
  toFun v := ⟨if v.1 < 2 ^ (h + 1) - 1 then v.1 + (2 ^ (h + 1) - 1)
    else v.1 - (2 ^ (h + 1) - 1), by split_ifs <;> omega⟩
  invFun v := ⟨if v.1 < 2 ^ (h + 1) - 1 then v.1 + (2 ^ (h + 1) - 1)
    else v.1 - (2 ^ (h + 1) - 1), by split_ifs <;> omega⟩
  left_inv v := by
    apply Fin.ext
    dsimp only
    split_ifs <;> omega
  right_inv v := by
    apply Fin.ext
    dsimp only
    split_ifs <;> omega

private lemma isLeft_swapSide (h : ℕ) (v : Fin (2 * (2 ^ (h + 1) - 1))) :
    isLeft h (swapSide h v) = !(isLeft h v) := by
  cases hv : isLeft h v with
  | true =>
    have hlt : v.1 < 2 ^ (h + 1) - 1 := (isLeft_eq_true_iff h v).mp hv
    rw [Bool.not_true, isLeft_eq_false_iff]
    simp [swapSide, hlt]
  | false =>
    have hge : 2 ^ (h + 1) - 1 ≤ v.1 := (isLeft_eq_false_iff h v).mp hv
    have hnot : ¬ v.1 < 2 ^ (h + 1) - 1 := by omega
    rw [Bool.not_false, isLeft_eq_true_iff]
    simp [swapSide, hnot]
    omega

private lemma heapIdx_swapSide (h : ℕ) (v : Fin (2 * (2 ^ (h + 1) - 1))) :
    heapIdx h (swapSide h v) = heapIdx h v := by
  cases hv : isLeft h v with
  | true =>
    have hlt : v.1 < 2 ^ (h + 1) - 1 := (isLeft_eq_true_iff h v).mp hv
    have hsw : isLeft h (swapSide h v) = false := by rw [isLeft_swapSide, hv]; rfl
    rw [heapIdx_of_isLeft_false hsw, heapIdx_of_isLeft_true hv]
    simp [swapSide, hlt]
  | false =>
    have hge : 2 ^ (h + 1) - 1 ≤ v.1 := (isLeft_eq_false_iff h v).mp hv
    have hnot : ¬ v.1 < 2 ^ (h + 1) - 1 := by omega
    have hsw : isLeft h (swapSide h v) = true := by rw [isLeft_swapSide, hv]; rfl
    rw [heapIdx_of_isLeft_true hsw, heapIdx_of_isLeft_false hv]
    simp [swapSide, hnot]

/-- The double complete binary tree graph of height `h` on `2 * (2 ^ (h + 1) - 1)` vertices:
two complete binary trees of height `h` joined by a single bridge edge between their roots. -/
def doubleBinaryTreeGraph (h : ℕ) : SimpleGraph (Fin (2 * (2 ^ (h + 1) - 1))) where
  Adj u v :=
    (isLeft h u ≠ isLeft h v ∧ heapIdx h u = 1 ∧ heapIdx h v = 1) ∨
    (isLeft h u = isLeft h v ∧
      (heapIdx h u / 2 = heapIdx h v ∨ heapIdx h v / 2 = heapIdx h u))
  symm := ⟨fun {u v} huv ↦ by
    rcases huv with ⟨hside, hu, hv⟩ | ⟨hside, htree⟩
    · exact Or.inl ⟨hside.symm, hv, hu⟩
    · exact Or.inr ⟨hside.symm, htree.symm⟩⟩
  loopless := ⟨fun v hv ↦ by
    rcases hv with ⟨hside, _, _⟩ | ⟨_, htree⟩
    · exact hside rfl
    · have h1 := one_le_heapIdx h v
      rcases htree with hEq | hEq <;> omega⟩

/-- The double complete binary tree simplicial complex of height `h` on `2 * (2 ^ (h + 1) - 1)`
vertices, defined as the clique complex of `doubleBinaryTreeGraph h`. -/
def doubleBinaryTreeComplex (h : ℕ) :
    AbstractSimplicialComplex (Fin (2 * (2 ^ (h + 1) - 1))) :=
  (doubleBinaryTreeGraph h).cliqueComplex

/-- The 1-skeleton of `doubleBinaryTreeComplex h` is `doubleBinaryTreeGraph h`. -/
@[simp] theorem oneSkeleton_doubleBinaryTreeComplex (h : ℕ) :
    (doubleBinaryTreeComplex h).oneSkeleton = doubleBinaryTreeGraph h :=
  SimpleGraph.oneSkeleton_cliqueComplex (doubleBinaryTreeGraph h)

private lemma exists_walk_to_sideRoot (h : ℕ) :
    ∀ (d : ℕ) (v : Fin (2 * (2 ^ (h + 1) - 1))), heapIdx h v < 2 ^ (d + 1) →
      ∃ w : (doubleBinaryTreeGraph h).Walk v (sideRoot h (isLeft h v)), w.length ≤ d := by
  intro d
  induction d with
  | zero =>
    intro v hv
    have h1 := one_le_heapIdx h v
    have heq : heapIdx h v = 1 := by omega
    have hvroot : v = sideRoot h (isLeft h v) := eq_sideRoot_of_heapIdx_eq_one heq
    exact ⟨SimpleGraph.Walk.nil.copy rfl hvroot, by simp⟩
  | succ d ih =>
    intro v hv
    by_cases h1 : heapIdx h v = 1
    · have hvroot : v = sideRoot h (isLeft h v) := eq_sideRoot_of_heapIdx_eq_one h1
      exact ⟨SimpleGraph.Walk.nil.copy rfl hvroot, by simp⟩
    · have hge : 2 ≤ heapIdx h v := by
        have := one_le_heapIdx h v
        omega
      have hp1 : 1 ≤ heapIdx h v / 2 := by omega
      have hp2 : heapIdx h v / 2 ≤ 2 ^ (h + 1) - 1 := by
        have := heapIdx_le_treeSize h v
        omega
      let p := mkVertex h (isLeft h v) (heapIdx h v / 2) hp1 hp2
      have hpside : isLeft h p = isLeft h v := isLeft_mkVertex h _ _ hp1 hp2
      have hpidx : heapIdx h p = heapIdx h v / 2 := heapIdx_mkVertex h _ _ hp1 hp2
      have hplt : heapIdx h p < 2 ^ (d + 1) := by
        rw [hpidx]
        have hpow : 2 ^ (d + 2) = 2 * 2 ^ (d + 1) := by ring
        omega
      have hadj : (doubleBinaryTreeGraph h).Adj v p :=
        Or.inr ⟨hpside.symm, Or.inl hpidx.symm⟩
      obtain ⟨w, hw⟩ := ih p hplt
      refine ⟨(SimpleGraph.Walk.cons hadj w).copy rfl (congrArg (sideRoot h) hpside), ?_⟩
      simp only [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_cons]
      omega

private lemma exists_walk_doubleBinaryTreeGraph (h : ℕ)
    (u v : Fin (2 * (2 ^ (h + 1) - 1))) :
    ∃ w : (doubleBinaryTreeGraph h).Walk u v, w.length ≤ 2 * h + 1 := by
  obtain ⟨wu, hwu⟩ := exists_walk_to_sideRoot h h u (heapIdx_lt_pow h u)
  obtain ⟨wv, hwv⟩ := exists_walk_to_sideRoot h h v (heapIdx_lt_pow h v)
  by_cases hside : isLeft h u = isLeft h v
  · refine ⟨wu.append (wv.reverse.copy (congrArg (sideRoot h) hside.symm) rfl), ?_⟩
    simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_copy,
      SimpleGraph.Walk.length_reverse]
    omega
  · have hbridge :
        (doubleBinaryTreeGraph h).Adj (sideRoot h (isLeft h u)) (sideRoot h (isLeft h v)) := by
      refine Or.inl ⟨?_, ?_, ?_⟩
      · simpa [sideRoot, isLeft_mkVertex] using hside
      · exact heapIdx_mkVertex h _ 1 le_rfl (treeSize_pos h)
      · exact heapIdx_mkVertex h _ 1 le_rfl (treeSize_pos h)
    refine ⟨wu.append (SimpleGraph.Walk.cons hbridge wv.reverse), ?_⟩
    simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
      SimpleGraph.Walk.length_reverse]
    omega

/-- The double complete binary tree graph `doubleBinaryTreeGraph h` is connected for all `h`. -/
theorem connected_doubleBinaryTreeGraph (h : ℕ) : (doubleBinaryTreeGraph h).Connected := by
  have : Nonempty (Fin (2 * (2 ^ (h + 1) - 1))) := nonempty_doubleBinaryTreeVertex h
  refine ⟨fun u v ↦ ?_⟩
  obtain ⟨w, _⟩ := exists_walk_doubleBinaryTreeGraph h u v
  exact ⟨w⟩

/-- The diameter of `doubleBinaryTreeGraph h` is at most `2 * h + 1`. -/
theorem diam_doubleBinaryTreeGraph_le (h : ℕ) : (doubleBinaryTreeGraph h).diam ≤ 2 * h + 1 := by
  have : Nonempty (Fin (2 * (2 ^ (h + 1) - 1))) := nonempty_doubleBinaryTreeVertex h
  obtain ⟨u, v, huv⟩ := (doubleBinaryTreeGraph h).exists_dist_eq_diam
  obtain ⟨w, hw⟩ := exists_walk_doubleBinaryTreeGraph h u v
  rw [← huv]
  exact (SimpleGraph.dist_le w).trans hw

private def parentOrBridge (h : ℕ) (u : Fin (2 * (2 ^ (h + 1) - 1))) :
    Fin (2 * (2 ^ (h + 1) - 1)) :=
  if hk : heapIdx h u = 1 then swapSide h u
  else mkVertex h (isLeft h u) (heapIdx h u / 2)
    (by have := one_le_heapIdx h u; omega)
    (by have := heapIdx_le_treeSize h u; omega)

private def leftChildOrSelf (h : ℕ) (u : Fin (2 * (2 ^ (h + 1) - 1))) :
    Fin (2 * (2 ^ (h + 1) - 1)) :=
  if hk : 2 * heapIdx h u ≤ 2 ^ (h + 1) - 1 then
    mkVertex h (isLeft h u) (2 * heapIdx h u) (by have := one_le_heapIdx h u; omega) hk
  else u

private def rightChildOrSelf (h : ℕ) (u : Fin (2 * (2 ^ (h + 1) - 1))) :
    Fin (2 * (2 ^ (h + 1) - 1)) :=
  if hk : 2 * heapIdx h u + 1 ≤ 2 ^ (h + 1) - 1 then
    mkVertex h (isLeft h u) (2 * heapIdx h u + 1) (by omega) hk
  else u

private lemma mem_three_neighbors_of_adj {h : ℕ} {u v : Fin (2 * (2 ^ (h + 1) - 1))}
    (hadj : (doubleBinaryTreeGraph h).Adj u v) :
    v ∈ ({parentOrBridge h u, leftChildOrSelf h u, rightChildOrSelf h u} :
      Finset (Fin (2 * (2 ^ (h + 1) - 1)))) := by
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rcases hadj with ⟨hside, hu, hv⟩ | ⟨hside, hdiv | hdiv⟩
  · left
    have hpb : parentOrBridge h u = swapSide h u := by simp [parentOrBridge, hu]
    rw [hpb]
    refine ext_of_isLeft_heapIdx ?_ ?_
    · rw [isLeft_swapSide]
      cases hu' : isLeft h u <;> cases hv' : isLeft h v <;> simp_all
    · rw [heapIdx_swapSide, hu, hv]
  · left
    have hu1 : heapIdx h u ≠ 1 := by
      have := one_le_heapIdx h v
      omega
    have hpb : parentOrBridge h u = mkVertex h (isLeft h u) (heapIdx h u / 2)
        (by have := one_le_heapIdx h u; omega)
        (by have := heapIdx_le_treeSize h u; omega) := by
      simp [parentOrBridge, hu1]
    rw [hpb]
    refine ext_of_isLeft_heapIdx ?_ ?_
    · rw [isLeft_mkVertex, hside]
    · rw [heapIdx_mkVertex, hdiv]
  · have hcases : heapIdx h v = 2 * heapIdx h u ∨ heapIdx h v = 2 * heapIdx h u + 1 := by omega
    rcases hcases with hv0 | hv1
    · right; left
      have hle : 2 * heapIdx h u ≤ 2 ^ (h + 1) - 1 := by
        have := heapIdx_le_treeSize h v; omega
      have hlc : leftChildOrSelf h u = mkVertex h (isLeft h u) (2 * heapIdx h u)
          (by have := one_le_heapIdx h u; omega) hle := by
        simp [leftChildOrSelf, hle]
      rw [hlc]
      exact ext_of_isLeft_heapIdx (by rw [isLeft_mkVertex, hside])
        (by rw [heapIdx_mkVertex, hv0])
    · right; right
      have hle : 2 * heapIdx h u + 1 ≤ 2 ^ (h + 1) - 1 := by
        have := heapIdx_le_treeSize h v; omega
      have hrc : rightChildOrSelf h u = mkVertex h (isLeft h u) (2 * heapIdx h u + 1)
          (by omega) hle := by
        simp [rightChildOrSelf, hle]
      rw [hrc]
      exact ext_of_isLeft_heapIdx (by rw [isLeft_mkVertex, hside])
        (by rw [heapIdx_mkVertex, hv1])

/-- Every vertex of `doubleBinaryTreeGraph h` has degree at most `3`, so its maximum degree is at
most `3`. -/
theorem maxDegree_doubleBinaryTreeGraph_le (h : ℕ) [DecidableRel (doubleBinaryTreeGraph h).Adj] :
    (doubleBinaryTreeGraph h).maxDegree ≤ 3 := by
  refine (doubleBinaryTreeGraph h).maxDegree_le_of_forall_degree_le 3 fun u ↦ ?_
  have hsub : (doubleBinaryTreeGraph h).neighborFinset u ⊆
      {parentOrBridge h u, leftChildOrSelf h u, rightChildOrSelf h u} := by
    intro v hv
    exact mem_three_neighbors_of_adj (((doubleBinaryTreeGraph h).mem_neighborFinset u v).mp hv)
  calc (doubleBinaryTreeGraph h).degree u
      = ((doubleBinaryTreeGraph h).neighborFinset u).card := rfl
    _ ≤ ({parentOrBridge h u, leftChildOrSelf h u, rightChildOrSelf h u} : Finset _).card :=
      Finset.card_le_card hsub
    _ ≤ 3 := by
      calc ({parentOrBridge h u, leftChildOrSelf h u, rightChildOrSelf h u} : Finset _).card
          ≤ ({leftChildOrSelf h u, rightChildOrSelf h u} : Finset _).card + 1 :=
            Finset.card_insert_le _ _
        _ ≤ ({rightChildOrSelf h u} : Finset _).card + 1 + 1 :=
            Nat.add_le_add_right (Finset.card_insert_le _ _) 1
        _ = 3 := by simp

end DoubleBinaryTree

/-! ### 2. Left-Side Cut, Symmetry, and Boundary Bounds -/

section BottleneckBound

private def swapIso (h : ℕ) : doubleBinaryTreeGraph h ≃g doubleBinaryTreeGraph h where
  toEquiv := swapSide h
  map_rel_iff' := by
    intro u v
    change ((isLeft h (swapSide h u) ≠ isLeft h (swapSide h v) ∧
        heapIdx h (swapSide h u) = 1 ∧ heapIdx h (swapSide h v) = 1) ∨
        (isLeft h (swapSide h u) = isLeft h (swapSide h v) ∧
        (heapIdx h (swapSide h u) / 2 = heapIdx h (swapSide h v) ∨
          heapIdx h (swapSide h v) / 2 = heapIdx h (swapSide h u)))) ↔
      ((isLeft h u ≠ isLeft h v ∧ heapIdx h u = 1 ∧ heapIdx h v = 1) ∨
        (isLeft h u = isLeft h v ∧
        (heapIdx h u / 2 = heapIdx h v ∨ heapIdx h v / 2 = heapIdx h u)))
    simp only [isLeft_swapSide, heapIdx_swapSide]
    cases isLeft h u <;> cases isLeft h v <;> simp

private noncomputable def swapSimplet (h m : ℕ) (s : Simplet (doubleBinaryTreeComplex h) m) :
    Simplet (doubleBinaryTreeComplex h) m :=
  ⟨s.val.map (swapSide h).toEmbedding, by
    rw [mem_simplets_iff_mem_connectedSets, oneSkeleton_doubleBinaryTreeComplex]
    have hs := (mem_simplets_iff_mem_connectedSets.mp s.property)
    rw [oneSkeleton_doubleBinaryTreeComplex] at hs
    refine ⟨?_, by simpa using hs.2.1, by simpa using hs.2.2⟩
    have hmem : ((swapIso h).connectedSetsEquiv ⟨s.val, hs.1⟩).1 ∈
        (doubleBinaryTreeGraph h).connectedSets :=
      ((swapIso h).connectedSetsEquiv ⟨s.val, hs.1⟩).2
    simpa [SimpleGraph.Iso.connectedSetsEquiv_apply, swapIso] using hmem⟩

private lemma swapSimplet_injective (h m : ℕ) : Function.Injective (swapSimplet h m) := by
  intro s₁ s₂ heq
  apply Simplet.val_injective
  have hval : s₁.val.map (swapSide h).toEmbedding = s₂.val.map (swapSide h).toEmbedding :=
    congrArg Simplet.val heq
  exact Finset.map_injective (swapSide h).toEmbedding hval

private noncomputable def leftSimplets (h m : ℕ) :
    Finset (Simplet (doubleBinaryTreeComplex h) m) :=
  Finset.univ.filter fun s ↦ ∀ v ∈ s.val, isLeft h v = true

private lemma mem_leftSimplets_iff {h m : ℕ} {s : Simplet (doubleBinaryTreeComplex h) m} :
    s ∈ leftSimplets h m ↔ ∀ v ∈ s.val, isLeft h v = true := by
  simp [leftSimplets]

private lemma two_mul_card_leftSimplets_le (h m : ℕ) :
    2 * (leftSimplets h m).card ≤ Fintype.card (Simplet (doubleBinaryTreeComplex h) m) := by
  let A := leftSimplets h m
  let B := A.image (swapSimplet h m)
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro s hsA hsB
    rw [Finset.mem_image] at hsB
    obtain ⟨t, htA, rfl⟩ := hsB
    obtain ⟨v, hv⟩ := t.isBoundedSimplet.nonempty
    have htv : isLeft h v = true := mem_leftSimplets_iff.mp htA v hv
    have hmem : swapSide h v ∈ (swapSimplet h m t).val :=
      Finset.mem_map.mpr ⟨v, hv, rfl⟩
    have hsw : isLeft h (swapSide h v) = true := mem_leftSimplets_iff.mp hsA _ hmem
    rw [isLeft_swapSide, htv] at hsw
    exact Bool.false_ne_true hsw
  have hcardB : B.card = A.card := Finset.card_image_of_injective A (swapSimplet_injective h m)
  have hunion : (A ∪ B).card ≤
      (Finset.univ : Finset (Simplet (doubleBinaryTreeComplex h) m)).card :=
    Finset.card_le_card (Finset.subset_univ _)
  rw [Finset.card_union_of_disjoint hdisj, hcardB, Finset.card_univ] at hunion
  change 2 * A.card ≤ Fintype.card (Simplet (doubleBinaryTreeComplex h) m)
  omega

private lemma sum_uniform_leftSimplets_le_half (h m : ℕ) :
    ∑ s ∈ leftSimplets h m, simpletUniformDist (doubleBinaryTreeComplex h) m s ≤ 1 / 2 := by
  simp only [simpletUniformDist_apply, Finset.sum_const, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos (simplets (doubleBinaryTreeComplex h) m).card with hzero | hpos
  · simp [hzero]
  · have hposR : (0 : ℝ) < ((simplets (doubleBinaryTreeComplex h) m).card : ℝ) :=
      Nat.cast_pos.mpr hpos
    have hle : (2 : ℝ) * ((leftSimplets h m).card : ℝ) ≤
        ((simplets (doubleBinaryTreeComplex h) m).card : ℝ) := by
      have h2 := two_mul_card_leftSimplets_le h m
      rw [card_simplet] at h2
      exact_mod_cast h2
    rw [mul_one_div, div_le_div_iff₀ hposR (by norm_num : (0 : ℝ) < 2)]
    linarith

private lemma sub_two_le_card_leftSimplets (h : ℕ) {m : ℕ} (hm : 2 ≤ m) :
    2 ^ (h + 1) - 2 ≤ (leftSimplets h m).card := by
  let f : Fin (2 ^ (h + 1) - 2) → Simplet (doubleBinaryTreeComplex h) m := fun i ↦
    let u := mkVertex h true (i.1 + 2) (by omega) (by omega)
    let p := mkVertex h true ((i.1 + 2) / 2) (by omega) (by omega)
    have hadj : (doubleBinaryTreeComplex h).oneSkeleton.Adj u p := by
      rw [oneSkeleton_doubleBinaryTreeComplex]
      refine Or.inr ⟨?_, Or.inl ?_⟩
      · simp [u, p, isLeft_mkVertex]
      · simp [u, p, heapIdx_mkVertex]
    ⟨{u, p}, pair_mem_simplets_of_adj hadj hm⟩
  have hmem : ∀ i : Fin (2 ^ (h + 1) - 2), f i ∈ leftSimplets h m := by
    intro i
    rw [mem_leftSimplets_iff]
    intro v hv
    simp only [f, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> exact isLeft_mkVertex h true _ _ _
  have hinj : Function.Injective f := by
    intro i j hij
    have hset : ({mkVertex h true (i.1 + 2) (by omega) (by omega),
        mkVertex h true ((i.1 + 2) / 2) (by omega) (by omega)} :
        Finset (Fin (2 * (2 ^ (h + 1) - 1)))) =
        {mkVertex h true (j.1 + 2) (by omega) (by omega),
        mkVertex h true ((j.1 + 2) / 2) (by omega) (by omega)} :=
      congrArg Simplet.val hij
    have hi_mem : mkVertex h true (i.1 + 2) (by omega) (by omega) ∈
        ({mkVertex h true (j.1 + 2) (by omega) (by omega),
          mkVertex h true ((j.1 + 2) / 2) (by omega) (by omega)} :
          Finset (Fin (2 * (2 ^ (h + 1) - 1)))) := by
      rw [← hset]; simp
    have hj_mem : mkVertex h true (j.1 + 2) (by omega) (by omega) ∈
        ({mkVertex h true (i.1 + 2) (by omega) (by omega),
          mkVertex h true ((i.1 + 2) / 2) (by omega) (by omega)} :
          Finset (Fin (2 * (2 ^ (h + 1) - 1)))) := by
      rw [hset]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi_mem hj_mem
    have hidx_i : i.1 + 2 = j.1 + 2 ∨ i.1 + 2 = (j.1 + 2) / 2 := by
      rcases hi_mem with h1 | h1
      · left
        have := congrArg (heapIdx h) h1
        simpa [heapIdx_mkVertex] using this
      · right
        have := congrArg (heapIdx h) h1
        simpa [heapIdx_mkVertex] using this
    have hidx_j : j.1 + 2 = i.1 + 2 ∨ j.1 + 2 = (i.1 + 2) / 2 := by
      rcases hj_mem with h1 | h1
      · left
        have := congrArg (heapIdx h) h1
        simpa [heapIdx_mkVertex] using this
      · right
        have := congrArg (heapIdx h) h1
        simpa [heapIdx_mkVertex] using this
    apply Fin.ext
    omega
  have hsub : Finset.univ.image f ⊆ leftSimplets h m := by
    intro s hs
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs
    exact hmem i
  calc 2 ^ (h + 1) - 2
      = Fintype.card (Fin (2 ^ (h + 1) - 2)) := by simp
    _ = (Finset.univ.image f).card := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
    _ ≤ (leftSimplets h m).card := Finset.card_le_card hsub

private lemma walk_exists_crossing_edge {V : Type*} {G : SimpleGraph V} {P : V → Bool}
    {a b : V} (p : G.Walk a b) (ha : P a = true) (hb : P b = false) :
    ∃ x y : V, G.Adj x y ∧ P x = true ∧ P y = false := by
  induction p with
  | nil =>
    rw [ha] at hb
    exact absurd hb (by decide)
  | @cons u v w hadj rest ih =>
    cases hv : P v with
    | false => exact ⟨u, v, hadj, ha, hv⟩
    | true => exact ih hv hb

private lemma leftRoot_mem_of_adj_leftSimplets_compl {h m : ℕ}
    {s s' : Simplet (doubleBinaryTreeComplex h) m}
    (hs : s ∈ leftSimplets h m) (hs' : s' ∉ leftSimplets h m)
    (hadj : (simpletGraph (doubleBinaryTreeComplex h) m).Adj s s') :
    leftRoot h ∈ s.val := by
  have hdiff_card : (s'.val \ s.val).card ≤ 1 := (simpletGraph_adj_iff.mp hadj).2.2
  rw [mem_leftSimplets_iff] at hs hs'
  push Not at hs'
  obtain ⟨w, hw_mem, hw_ne⟩ := hs'
  have hw_false : isLeft h w = false := by cases h1 : isLeft h w <;> simp_all
  have hw_not_s : w ∉ s.val := fun hws ↦ by
    have := hs w hws
    rw [hw_false] at this
    exact Bool.false_ne_true this
  have hw_diff : w ∈ s'.val \ s.val := Finset.mem_sdiff.mpr ⟨hw_mem, hw_not_s⟩
  have huniq : ∀ x ∈ s'.val, x ≠ w → x ∈ s.val := by
    intro x hx hxw
    by_contra hxns
    have hx_diff : x ∈ s'.val \ s.val := Finset.mem_sdiff.mpr ⟨hx, hxns⟩
    exact hxw (Finset.card_le_one.mp hdiff_card x hx_diff w hw_diff)
  have hcard2 : 2 ≤ s'.val.card := s'.isBoundedSimplet.two_le_card
  have hex_u : ∃ u ∈ s'.val, u ≠ w := by
    by_contra hall
    push Not at hall
    have hsub : s'.val ⊆ {w} := fun x hx ↦ Finset.mem_singleton.mpr (hall x hx)
    have hle1 : s'.val.card ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
    omega
  obtain ⟨u, hu_mem, huw⟩ := hex_u
  have hu_true : isLeft h u = true := hs u (huniq u hu_mem huw)
  have hconn : ((doubleBinaryTreeGraph h).induce (s'.val : Set _)).Connected := by
    have hcs := s'.isBoundedSimplet.isConnectedSet
    rw [oneSkeleton_doubleBinaryTreeComplex, SimpleGraph.isConnectedSet_iff] at hcs
    exact hcs
  obtain ⟨p⟩ := hconn ⟨u, hu_mem⟩ ⟨w, hw_mem⟩
  obtain ⟨x, y, hxy, hx_true, hy_false⟩ :=
    walk_exists_crossing_edge (P := fun z : (s'.val : Set _) ↦ isLeft h z.1)
      p hu_true hw_false
  have hxy' : (doubleBinaryTreeGraph h).Adj x.1 y.1 := hxy
  rcases hxy' with ⟨_, hx1, _⟩ | ⟨hside, _⟩
  · have hx_root : x.1 = leftRoot h := eq_leftRoot_of_isLeft_true_heapIdx_one hx_true hx1
    have hx_ne_w : x.1 ≠ w := fun heq ↦ by
      have h1 : isLeft h x.1 = true := hx_true
      rw [heq, hw_false] at h1
      exact Bool.false_ne_true h1
    rw [← hx_root]
    exact huniq x.1 x.2 hx_ne_w
  · have h1 : isLeft h x.1 = true := hx_true
    have h2 : isLeft h y.1 = false := hy_false
    rw [h1, h2] at hside
    exact absurd hside (by decide)

private lemma heapIdx_lt_pow_of_walk {h : ℕ} {a b : Fin (2 * (2 ^ (h + 1) - 1))}
    (p : (doubleBinaryTreeGraph h).Walk a b) :
    ∀ k : ℕ, heapIdx h a < 2 ^ k → heapIdx h b < 2 ^ (k + p.length) := by
  induction p with
  | nil =>
    intro k hk
    simpa using hk
  | @cons u v w hadj rest ih =>
    intro k hk
    have hv_lt : heapIdx h v < 2 ^ (k + 1) := by
      have hstep : heapIdx h v ≤ 2 * heapIdx h u + 1 := by
        rcases hadj with ⟨_, _, hv1⟩ | ⟨_, hdiv | hdiv⟩
        · have := one_le_heapIdx h u; omega
        · omega
        · omega
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      omega
    have hrest := ih (k + 1) hv_lt
    have hlen : (SimpleGraph.Walk.cons hadj rest).length = rest.length + 1 := rfl
    rw [hlen, show k + (rest.length + 1) = k + 1 + rest.length by ring]
    exact hrest

private noncomputable def rootLeftSimplets (h m : ℕ) :
    Finset (Simplet (doubleBinaryTreeComplex h) m) :=
  (leftSimplets h m).filter fun s ↦ leftRoot h ∈ s.val

private lemma card_rootLeftSimplets_le (h m : ℕ) :
    (rootLeftSimplets h m).card ≤ 2 ^ (2 ^ m) := by
  let B : Finset (Fin (2 * (2 ^ (h + 1) - 1))) := Finset.univ.filter fun v ↦ v.1 < 2 ^ m
  have hB_card : B.card ≤ 2 ^ m := by
    have hsub : B.image Fin.val ⊆ Finset.range (2 ^ m) := by
      intro x hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hv).2
    calc B.card
        = (B.image Fin.val).card := (Finset.card_image_of_injective B Fin.val_injective).symm
      _ ≤ (Finset.range (2 ^ m)).card := Finset.card_le_card hsub
      _ = 2 ^ m := Finset.card_range _
  have hsub_pow : (rootLeftSimplets h m).image Simplet.val ⊆ B.powerset := by
    intro t ht
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht
    rw [Finset.mem_powerset]
    intro v hv
    rw [rootLeftSimplets, Finset.mem_filter] at hs
    obtain ⟨hsL, hroot⟩ := hs
    have hcs := s.isBoundedSimplet.isConnectedSet
    rw [oneSkeleton_doubleBinaryTreeComplex, SimpleGraph.isConnectedSet_iff] at hcs
    obtain ⟨p⟩ := hcs ⟨leftRoot h, hroot⟩ ⟨v, hv⟩
    let q := p.toPath
    have hq_len : q.1.length + 1 ≤ m := by
      have hnodup : q.1.support.Nodup := q.2.support_nodup
      have hle_card : q.1.support.length ≤ Fintype.card s.val :=
        hnodup.length_le_card
      have hsup : q.1.support.length = q.1.length + 1 := SimpleGraph.Walk.length_support q.1
      have hcard_coe : Fintype.card s.val = s.val.card := Fintype.card_coe s.val
      have hm_le : s.val.card ≤ m := s.isBoundedSimplet.card_le
      omega
    let f : ((doubleBinaryTreeGraph h).induce (s.val : Set _)) →g doubleBinaryTreeGraph h :=
      { toFun := Subtype.val
        map_rel' := fun hadj ↦ hadj }
    let r : (doubleBinaryTreeGraph h).Walk (leftRoot h) v := q.1.map f
    have hr_len : r.length = q.1.length := SimpleGraph.Walk.length_map f q.1
    have hroot_lt : heapIdx h (leftRoot h) < 2 ^ 1 := by
      rw [heapIdx_leftRoot]; norm_num
    have hv_idx : heapIdx h v < 2 ^ m := by
      have h1 := heapIdx_lt_pow_of_walk r 1 hroot_lt
      rw [hr_len] at h1
      have h2 : 2 ^ (1 + q.1.length) ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact lt_of_lt_of_le h1 h2
    have hv_left : isLeft h v = true := mem_leftSimplets_iff.mp hsL v hv
    have hv_val : v.1 + 1 = heapIdx h v := (heapIdx_of_isLeft_true hv_left).symm
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
  calc (rootLeftSimplets h m).card
      = ((rootLeftSimplets h m).image Simplet.val).card :=
        (Finset.card_image_of_injective _ Simplet.val_injective).symm
    _ ≤ B.powerset.card := Finset.card_le_card hsub_pow
    _ = 2 ^ B.card := Finset.card_powerset B
    _ ≤ 2 ^ (2 ^ m) := Nat.pow_le_pow_right (by norm_num) hB_card

private lemma edgeFlow_leftSimplets_le (h m : ℕ) :
    (simpletTransitionMatrix (doubleBinaryTreeComplex h) m).edgeFlow
      (simpletUniformDist (doubleBinaryTreeComplex h) m)
      (leftSimplets h m) (leftSimplets h m)ᶜ ≤
      (2 ^ (2 ^ m) : ℝ) / ((simplets (doubleBinaryTreeComplex h) m).card : ℝ) := by
  let K := doubleBinaryTreeComplex h
  let π := simpletUniformDist K m
  let A := leftSimplets h m
  let R := rootLeftSimplets h m
  rw [Matrix.edgeFlow_def]
  have hsum_eq :
      ∑ s ∈ A, ∑ s' ∈ Aᶜ, π s * simpletTransitionMatrix K m s s' =
        ∑ s ∈ R, ∑ s' ∈ Aᶜ, π s * simpletTransitionMatrix K m s s' := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ A) fun s hsA hsR ↦ ?_
    refine Finset.sum_eq_zero fun s' hs' ↦ ?_
    have hnotA : s' ∉ A := Finset.mem_compl.mp hs'
    have hne : s ≠ s' := fun heq ↦ hnotA (heq ▸ hsA)
    have hnadj : ¬ (simpletGraph K m).Adj s s' := fun hadj ↦
      hsR (Finset.mem_filter.mpr ⟨hsA, leftRoot_mem_of_adj_leftSimplets_compl hsA hnotA hadj⟩)
    rw [simpletTransitionMatrix_apply_eq_zero_of_not_adj_of_ne K m hne hnadj, mul_zero]
  rw [hsum_eq]
  have hterm : ∀ s ∈ R,
      ∑ s' ∈ Aᶜ, π s * simpletTransitionMatrix K m s s' ≤
        1 / ((simplets K m).card : ℝ) := by
    intro s _
    rw [← Finset.mul_sum]
    have hrow : ∑ s' ∈ Aᶜ, simpletTransitionMatrix K m s s' ≤ 1 := by
      calc ∑ s' ∈ Aᶜ, simpletTransitionMatrix K m s s'
          ≤ ∑ s' : Simplet K m, simpletTransitionMatrix K m s s' :=
            Finset.sum_le_univ_sum_of_nonneg fun s' ↦ simpletTransitionMatrix_nonneg K m s s'
        _ = 1 := (isStochasticMatrix_simpletTransitionMatrix K m).2 s
    have hπ_nn : 0 ≤ π s := by
      simp only [π, simpletUniformDist_apply]
      positivity
    calc π s * ∑ s' ∈ Aᶜ, simpletTransitionMatrix K m s s'
        ≤ π s * 1 := mul_le_mul_of_nonneg_left hrow hπ_nn
      _ = 1 / ((simplets K m).card : ℝ) := by simp [π, simpletUniformDist_apply]
  calc ∑ s ∈ R, ∑ s' ∈ Aᶜ, π s * simpletTransitionMatrix K m s s'
      ≤ ∑ _s ∈ R, (1 / ((simplets K m).card : ℝ)) := Finset.sum_le_sum hterm
    _ = (R.card : ℝ) / ((simplets K m).card : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
    _ ≤ (2 ^ (2 ^ m) : ℝ) / ((simplets K m).card : ℝ) := by
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      exact_mod_cast card_rootLeftSimplets_le h m

private lemma bottleneckRatio_leftSimplets_le {h : ℕ} (hh : 1 ≤ h) {m : ℕ} (hm : 2 ≤ m) :
    (simpletTransitionMatrix (doubleBinaryTreeComplex h) m).bottleneckRatioOf
      (simpletUniformDist (doubleBinaryTreeComplex h) m) (leftSimplets h m) ≤
      (2 ^ (2 ^ m) : ℝ) / ((2 ^ (h + 1) - 2 : ℕ) : ℝ) := by
  let K := doubleBinaryTreeComplex h
  let P := simpletTransitionMatrix K m
  let π := simpletUniformDist K m
  let A := leftSimplets h m
  rw [Matrix.bottleneckRatioOf_def]
  have h2le : 2 ≤ 2 ^ (h + 1) - 2 := by
    have h4 : 4 ≤ 2 ^ (h + 1) := by
      calc (4 : ℕ) = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (h + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hA_card : 2 ^ (h + 1) - 2 ≤ A.card := sub_two_le_card_leftSimplets h hm
  have hA_pos : 0 < A.card := lt_of_lt_of_le (by omega) hA_card
  have hS_pos : 0 < (simplets K m).card := by
    have h1 := two_mul_card_leftSimplets_le h m
    rw [card_simplet] at h1
    change 2 * A.card ≤ (simplets K m).card at h1
    omega
  have hS_posR : (0 : ℝ) < ((simplets K m).card : ℝ) := Nat.cast_pos.mpr hS_pos
  have hA_posR : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA_pos
  have hden_posR : (0 : ℝ) < ((2 ^ (h + 1) - 2 : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (by omega)
  have hsumA : ∑ s ∈ A, π s = (A.card : ℝ) / ((simplets K m).card : ℝ) := by
    simp only [π, simpletUniformDist_apply, Finset.sum_const, nsmul_eq_mul, mul_one_div]
  rw [hsumA]
  have hflow := edgeFlow_leftSimplets_le h m
  calc P.edgeFlow π A Aᶜ / ((A.card : ℝ) / ((simplets K m).card : ℝ))
      ≤ ((2 ^ (2 ^ m) : ℝ) / ((simplets K m).card : ℝ)) /
          ((A.card : ℝ) / ((simplets K m).card : ℝ)) :=
        div_le_div_of_nonneg_right hflow (by positivity)
    _ = (2 ^ (2 ^ m) : ℝ) / (A.card : ℝ) := div_div_div_cancel_right₀ hS_posR.ne' _ _
    _ ≤ (2 ^ (2 ^ m) : ℝ) / ((2 ^ (h + 1) - 2 : ℕ) : ℝ) := by
      refine div_le_div_of_nonneg_left (by positivity) hden_posR ?_
      exact_mod_cast hA_card

/-- Quantitative exponential mixing-time lower bound on `doubleBinaryTreeComplex h`:
for `h ≥ 1`, `m ≥ 3`, and `0 < ε`,
`(1 / 2 - ε) * (2 ^ (h + 1) - 2) / 2 ^ (2 ^ m) ≤ mixingTime`. -/
theorem mixingTime_doubleBinaryTreeComplex_ge {h : ℕ} (hh : 1 ≤ h) {m : ℕ} (hm : 3 ≤ m)
    {ε : ℝ} (hε0 : 0 < ε) :
    (1 / 2 - ε) * ((2 ^ (h + 1) - 2 : ℕ) : ℝ) / (2 ^ (2 ^ m) : ℝ) ≤
      (((simpletTransitionMatrix (doubleBinaryTreeComplex h) m).mixingTime
        (simpletUniformDist (doubleBinaryTreeComplex h) m) ε : ℕ) : ℝ) := by
  let K := doubleBinaryTreeComplex h
  let P := simpletTransitionMatrix K m
  let π := simpletUniformDist K m
  let A := leftSimplets h m
  have hconn : K.oneSkeleton.Connected := by
    rw [oneSkeleton_doubleBinaryTreeComplex]
    exact connected_doubleBinaryTreeGraph h
  have hcard3 : 3 ≤ Fintype.card (Fin (2 * (2 ^ (h + 1) - 1))) := by
    rw [Fintype.card_fin]
    have := six_le_two_mul_treeSize hh
    omega
  have hneS : (simplets K m).Nonempty :=
    simplets_nonempty_of_connected hconn (by omega) (by omega)
  have hA_card : 2 ^ (h + 1) - 2 ≤ A.card := sub_two_le_card_leftSimplets h (by omega)
  have h2le : 2 ≤ 2 ^ (h + 1) - 2 := by
    have h4 : 4 ≤ 2 ^ (h + 1) := by
      calc (4 : ℕ) = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (h + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hA_pos : 0 < ∑ s ∈ A, π s := by
    simp only [π, simpletUniformDist_apply, Finset.sum_const, nsmul_eq_mul, mul_one_div]
    have h1 : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr (by omega)
    have h2 : (0 : ℝ) < ((simplets K m).card : ℝ) := Nat.cast_pos.mpr hneS.card_pos
    exact div_pos h1 h2
  have hmix := Matrix.sub_le_mixingTime_mul_bottleneckRatioOf_of_isPrimitive
    (isStochasticMatrix_simpletTransitionMatrix K m)
    (isPrimitive_simpletTransitionMatrix hconn hcard3 hm)
    (isStationaryMeasure_simpletTransitionMatrix_uniform K m)
    (isProbDist_simpletUniformDist hneS)
    hA_pos hε0
  have hΦ := bottleneckRatio_leftSimplets_le hh (m := m) (by omega)
  have hhalf : ∑ s ∈ A, π s ≤ 1 / 2 := sum_uniform_leftSimplets_le_half h m
  have hstep : 1 / 2 - ε ≤
      (P.mixingTime π ε : ℝ) * ((2 ^ (2 ^ m) : ℝ) / ((2 ^ (h + 1) - 2 : ℕ) : ℝ)) := by
    calc 1 / 2 - ε
        ≤ 1 - (∑ s ∈ A, π s) - ε := by linarith
      _ ≤ (P.mixingTime π ε : ℝ) * P.bottleneckRatioOf π A := hmix
      _ ≤ (P.mixingTime π ε : ℝ) * ((2 ^ (2 ^ m) : ℝ) / ((2 ^ (h + 1) - 2 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hΦ (Nat.cast_nonneg _)
  have hden_pos : (0 : ℝ) < ((2 ^ (h + 1) - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnum_pos : (0 : ℝ) < (2 ^ (2 ^ m) : ℝ) := by positivity
  rw [div_le_iff₀ hnum_pos]
  have hmul := mul_le_mul_of_nonneg_right hstep hden_pos.le
  rw [mul_assoc, div_mul_cancel₀ _ hden_pos.ne'] at hmul
  exact hmul

end BottleneckBound

/-! ### 3. Standing-Hypothesis Witness and Refutation Theorems -/

section Refutations

private lemma succ_pow_four_le_two_pow_add (h : ℕ) : (h + 1) ^ 4 ≤ 2 ^ (h + 10) := by
  induction h with
  | zero => norm_num
  | succ k ih =>
    by_cases hk : k < 5
    · interval_cases k <;> norm_num
    · have hk5 : 5 ≤ k := by omega
      have hstep : (k + 2) ^ 4 ≤ 2 * (k + 1) ^ 4 := by
        have h1 : 5 ≤ k := hk5
        have h2 : 25 ≤ k * k := by nlinarith
        nlinarith
      calc (k + 1 + 1) ^ 4
          = (k + 2) ^ 4 := rfl
        _ ≤ 2 * (k + 1) ^ 4 := hstep
        _ ≤ 2 * 2 ^ (k + 10) := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (k + 1 + 10) := by ring

private lemma two_pow_le_two_pow_succ_sub_two {h : ℕ} (hh : 1 ≤ h) :
    2 ^ h ≤ 2 ^ (h + 1) - 2 := by
  have h2 : 2 ≤ 2 ^ h := by
    calc (2 : ℕ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ h := Nat.pow_le_pow_right (by norm_num) hh
  have hpow : 2 ^ (h + 1) = 2 ^ h + 2 ^ h := by ring
  omega

private lemma log_two_mul_treeSize_le (h : ℕ) :
    Real.log ((2 * (2 ^ (h + 1) - 1) : ℕ) : ℝ) ≤ (h + 2 : ℝ) := by
  have hpos : (0 : ℝ) < ((2 * (2 ^ (h + 1) - 1) : ℕ) : ℝ) := by
    have := treeSize_pos h
    exact Nat.cast_pos.mpr (by omega)
  have hle_pow : ((2 * (2 ^ (h + 1) - 1) : ℕ) : ℝ) ≤ (2 : ℝ) ^ (h + 2) := by
    have hnat : 2 * (2 ^ (h + 1) - 1) ≤ 2 ^ (h + 2) := by
      have h1 := two_le_pow_succ h
      have h2 : 2 ^ (h + 2) = 2 * 2 ^ (h + 1) := by ring
      omega
    exact_mod_cast hnat
  have htwo_exp : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  have hle_exp : ((2 * (2 ^ (h + 1) - 1) : ℕ) : ℝ) ≤ Real.exp (h + 2 : ℝ) := by
    calc ((2 * (2 ^ (h + 1) - 1) : ℕ) : ℝ)
        ≤ (2 : ℝ) ^ (h + 2) := hle_pow
      _ ≤ (Real.exp 1) ^ (h + 2) := pow_le_pow_left₀ (by norm_num) htwo_exp _
      _ = Real.exp (((h + 2 : ℕ) : ℝ) * 1) := (Real.exp_nat_mul 1 (h + 2)).symm
      _ = Real.exp (h + 2 : ℝ) := by push_cast; ring_nf
  calc Real.log ((2 * (2 ^ (h + 1) - 1) : ℕ) : ℝ)
      ≤ Real.log (Real.exp (h + 2 : ℝ)) := Real.log_le_log hpos hle_exp
    _ = (h + 2 : ℝ) := Real.log_exp _

/-- Non-vacuity witness for the standing hypotheses: for every `m ≥ 3`, the height-1 double
complete binary tree complex on `6` vertices has `3 ≤ 6`, connected 1-skeleton, and nonempty
`m`-bounded simplet space. -/
theorem exists_standing_hypotheses_witness {m : ℕ} (hm : 3 ≤ m) :
    ∃ (n : ℕ) (K : AbstractSimplicialComplex (Fin n)),
      3 ≤ n ∧ K.oneSkeleton.Connected ∧ Nonempty (Simplet K m) := by
  refine ⟨2 * (2 ^ (1 + 1) - 1), doubleBinaryTreeComplex 1, ?_, ?_, ?_⟩
  · have := six_le_two_mul_treeSize le_rfl; omega
  · rw [oneSkeleton_doubleBinaryTreeComplex]
    exact connected_doubleBinaryTreeGraph 1
  · refine nonempty_simplet_of_connected ?_ ?_ (by omega)
    · rw [oneSkeleton_doubleBinaryTreeComplex]
      exact connected_doubleBinaryTreeGraph 1
    · rw [Fintype.card_fin]
      have := six_le_two_mul_treeSize le_rfl; omega

/-- Refutation of the claimed `O(log n * Δ * diam^2)` mixing-time upper bound: for every simplet
size bound `m ≥ 3`, threshold `0 < ε < 1 / 2`, and constant `C : ℝ`, there exists a connected
simplicial complex `K` on `n ≥ 3` vertices whose simplet sampling chain has mixing time strictly
exceeding `C * log(n) * maxDegree(K) * diam(K)^2`. -/
theorem refute_lemma_mixingtime {m : ℕ} (hm : 3 ≤ m) {ε : ℝ} (hε0 : 0 < ε) (hε : ε < 1 / 2)
    (C : ℝ) :
    ∃ (n : ℕ) (K : AbstractSimplicialComplex (Fin n)),
      3 ≤ n ∧ K.oneSkeleton.Connected ∧
        ∀ [DecidableRel K.oneSkeleton.Adj],
          C * Real.log (n : ℝ) * (K.oneSkeleton.maxDegree : ℝ) * (K.oneSkeleton.diam : ℝ) ^ 2 <
            (((simpletTransitionMatrix K m).mixingTime (simpletUniformDist K m) ε : ℕ) : ℝ) := by
  let C₀ : ℝ := max C 0
  have hC₀_nn : 0 ≤ C₀ := le_max_right C 0
  have hhalf_pos : 0 < 1 / 2 - ε := by linarith
  let M : ℝ := 27 * C₀ * (2 ^ (2 ^ m) : ℝ) / (1 / 2 - ε)
  obtain ⟨h₀, hh₀⟩ := exists_nat_gt (1024 * M)
  let h : ℕ := max h₀ 1
  have hh1 : 1 ≤ h := le_max_right h₀ 1
  have hh_gt : 1024 * M < (h + 1 : ℝ) := by
    have hle : (h₀ : ℝ) ≤ (h : ℝ) := Nat.cast_le.mpr (le_max_left h₀ 1)
    linarith
  refine ⟨2 * (2 ^ (h + 1) - 1), doubleBinaryTreeComplex h, ?_, ?_, ?_⟩
  · have := six_le_two_mul_treeSize hh1; omega
  · rw [oneSkeleton_doubleBinaryTreeComplex]
    exact connected_doubleBinaryTreeGraph h
  · intro hdec
    have hlog_nn : 0 ≤ Real.log ((2 * (2 ^ (h + 1) - 1) : ℕ) : ℝ) := by
      apply Real.log_nonneg
      have := six_le_two_mul_treeSize hh1
      exact_mod_cast (by omega : 1 ≤ 2 * (2 ^ (h + 1) - 1))
    have hlog_le : Real.log ((2 * (2 ^ (h + 1) - 1) : ℕ) : ℝ) ≤ (h + 2 : ℝ) :=
      log_two_mul_treeSize_le h
    have hdeg_le : ((doubleBinaryTreeComplex h).oneSkeleton.maxDegree : ℝ) ≤ 3 := by
      have hmax_nat : (doubleBinaryTreeComplex h).oneSkeleton.maxDegree ≤ 3 := by
        refine (doubleBinaryTreeComplex h).oneSkeleton.maxDegree_le_of_forall_degree_le 3 fun u ↦ ?_
        have hsub : (doubleBinaryTreeComplex h).oneSkeleton.neighborFinset u ⊆
            {parentOrBridge h u, leftChildOrSelf h u, rightChildOrSelf h u} := by
          intro v hv
          have hadj : (doubleBinaryTreeGraph h).Adj u v := by
            rw [← oneSkeleton_doubleBinaryTreeComplex]
            exact ((doubleBinaryTreeComplex h).oneSkeleton.mem_neighborFinset u v).mp hv
          exact mem_three_neighbors_of_adj hadj
        calc (doubleBinaryTreeComplex h).oneSkeleton.degree u
            = ((doubleBinaryTreeComplex h).oneSkeleton.neighborFinset u).card := rfl
          _ ≤ ({parentOrBridge h u, leftChildOrSelf h u, rightChildOrSelf h u} :
              Finset _).card := Finset.card_le_card hsub
          _ ≤ 3 := by
            calc ({parentOrBridge h u, leftChildOrSelf h u, rightChildOrSelf h u} :
                Finset _).card
                ≤ ({leftChildOrSelf h u, rightChildOrSelf h u} : Finset _).card + 1 :=
                  Finset.card_insert_le _ _
              _ ≤ ({rightChildOrSelf h u} : Finset _).card + 1 + 1 :=
                  Nat.add_le_add_right (Finset.card_insert_le _ _) 1
              _ = 3 := by simp
      exact_mod_cast hmax_nat
    have hdiam_le : ((doubleBinaryTreeComplex h).oneSkeleton.diam : ℝ) ≤ 2 * (h : ℝ) + 1 := by
      rw [oneSkeleton_doubleBinaryTreeComplex]
      exact_mod_cast diam_doubleBinaryTreeGraph_le h
    have hprod_nn :
        0 ≤ Real.log ((2 * (2 ^ (h + 1) - 1) : ℕ) : ℝ) *
          ((doubleBinaryTreeComplex h).oneSkeleton.maxDegree : ℝ) *
          ((doubleBinaryTreeComplex h).oneSkeleton.diam : ℝ) ^ 2 :=
      mul_nonneg (mul_nonneg hlog_nn (Nat.cast_nonneg _)) (sq_nonneg _)
    have hpoly_le :
        Real.log ((2 * (2 ^ (h + 1) - 1) : ℕ) : ℝ) *
          ((doubleBinaryTreeComplex h).oneSkeleton.maxDegree : ℝ) *
          ((doubleBinaryTreeComplex h).oneSkeleton.diam : ℝ) ^ 2 ≤
          27 * ((h : ℝ) + 1) ^ 3 := by
      have h1 :
          Real.log ((2 * (2 ^ (h + 1) - 1) : ℕ) : ℝ) *
            ((doubleBinaryTreeComplex h).oneSkeleton.maxDegree : ℝ) ≤
            (h + 2 : ℝ) * 3 :=
        mul_le_mul hlog_le hdeg_le (Nat.cast_nonneg _) (by positivity)
      have h2 :
          ((doubleBinaryTreeComplex h).oneSkeleton.diam : ℝ) ^ 2 ≤
            (2 * (h : ℝ) + 1) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hdiam_le 2
      have h3 :
          Real.log ((2 * (2 ^ (h + 1) - 1) : ℕ) : ℝ) *
            ((doubleBinaryTreeComplex h).oneSkeleton.maxDegree : ℝ) *
            ((doubleBinaryTreeComplex h).oneSkeleton.diam : ℝ) ^ 2 ≤
            ((h + 2 : ℝ) * 3) * (2 * (h : ℝ) + 1) ^ 2 :=
        mul_le_mul h1 h2 (sq_nonneg _) (by positivity)
      have h4 : ((h + 2 : ℝ) * 3) * (2 * (h : ℝ) + 1) ^ 2 ≤ 27 * ((h : ℝ) + 1) ^ 3 := by
        have hhR : (1 : ℝ) ≤ (h : ℝ) := Nat.one_le_cast.mpr hh1
        nlinarith [sq_nonneg ((h : ℝ) - 1)]
      exact h3.trans h4
    have hLHS_le :
        C * Real.log ((2 * (2 ^ (h + 1) - 1) : ℕ) : ℝ) *
          ((doubleBinaryTreeComplex h).oneSkeleton.maxDegree : ℝ) *
          ((doubleBinaryTreeComplex h).oneSkeleton.diam : ℝ) ^ 2 ≤
          27 * C₀ * ((h : ℝ) + 1) ^ 3 := by
      calc C * Real.log ((2 * (2 ^ (h + 1) - 1) : ℕ) : ℝ) *
            ((doubleBinaryTreeComplex h).oneSkeleton.maxDegree : ℝ) *
            ((doubleBinaryTreeComplex h).oneSkeleton.diam : ℝ) ^ 2
          = C * (Real.log ((2 * (2 ^ (h + 1) - 1) : ℕ) : ℝ) *
              ((doubleBinaryTreeComplex h).oneSkeleton.maxDegree : ℝ) *
              ((doubleBinaryTreeComplex h).oneSkeleton.diam : ℝ) ^ 2) := by ring
        _ ≤ C₀ * (Real.log ((2 * (2 ^ (h + 1) - 1) : ℕ) : ℝ) *
              ((doubleBinaryTreeComplex h).oneSkeleton.maxDegree : ℝ) *
              ((doubleBinaryTreeComplex h).oneSkeleton.diam : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right (le_max_left C 0) hprod_nn
        _ ≤ C₀ * (27 * ((h : ℝ) + 1) ^ 3) := mul_le_mul_of_nonneg_left hpoly_le hC₀_nn
        _ = 27 * C₀ * ((h : ℝ) + 1) ^ 3 := by ring
    have hexp_dom : M * ((h : ℝ) + 1) ^ 3 < (2 : ℝ) ^ h := by
      have hpow4 : ((h : ℝ) + 1) ^ 4 ≤ 1024 * (2 : ℝ) ^ h := by
        have hnat := succ_pow_four_le_two_pow_add h
        have hcast : (((h + 1 : ℕ) : ℝ) ^ 4) ≤ ((2 ^ (h + 10) : ℕ) : ℝ) := by
          exact_mod_cast hnat
        have hpow_eq : ((2 ^ (h + 10) : ℕ) : ℝ) = 1024 * (2 : ℝ) ^ h := by
          rw [pow_add]
          push_cast
          ring
        rw [hpow_eq] at hcast
        simpa using hcast
      have hcub_pos : (0 : ℝ) < ((h : ℝ) + 1) ^ 3 := by positivity
      have hlt_mul : (1024 * M) * ((h : ℝ) + 1) ^ 3 < ((h : ℝ) + 1) * ((h : ℝ) + 1) ^ 3 :=
        mul_lt_mul_of_pos_right hh_gt hcub_pos
      have hpow_split : ((h : ℝ) + 1) * ((h : ℝ) + 1) ^ 3 = ((h : ℝ) + 1) ^ 4 := by ring
      linarith
    have hmid_lt :
        27 * C₀ * ((h : ℝ) + 1) ^ 3 <
          (1 / 2 - ε) * ((2 ^ (h + 1) - 2 : ℕ) : ℝ) / (2 ^ (2 ^ m) : ℝ) := by
      have h2m_pos : (0 : ℝ) < (2 ^ (2 ^ m) : ℝ) := by positivity
      have h1 : 27 * C₀ * ((h : ℝ) + 1) ^ 3 < (1 / 2 - ε) * (2 : ℝ) ^ h / (2 ^ (2 ^ m) : ℝ) := by
        rw [lt_div_iff₀ h2m_pos]
        have hmul := mul_lt_mul_of_pos_left hexp_dom hhalf_pos
        have heq : (1 / 2 - ε) * (M * ((h : ℝ) + 1) ^ 3) =
            27 * C₀ * ((h : ℝ) + 1) ^ 3 * (2 ^ (2 ^ m) : ℝ) := by
          have hden_ne : (1 / 2 - ε) ≠ 0 := hhalf_pos.ne'
          calc (1 / 2 - ε) * ((27 * C₀ * (2 ^ (2 ^ m) : ℝ) / (1 / 2 - ε)) * ((h : ℝ) + 1) ^ 3)
              = ((1 / 2 - ε) * (27 * C₀ * (2 ^ (2 ^ m) : ℝ) / (1 / 2 - ε))) *
                  ((h : ℝ) + 1) ^ 3 := by ring
            _ = (27 * C₀ * (2 ^ (2 ^ m) : ℝ)) * ((h : ℝ) + 1) ^ 3 := by
                rw [mul_div_cancel₀ _ hden_ne]
            _ = 27 * C₀ * ((h : ℝ) + 1) ^ 3 * (2 ^ (2 ^ m) : ℝ) := by ring
        linarith
      have h2 : (2 : ℝ) ^ h ≤ ((2 ^ (h + 1) - 2 : ℕ) : ℝ) := by
        exact_mod_cast two_pow_le_two_pow_succ_sub_two hh1
      have h3 :
          (1 / 2 - ε) * (2 : ℝ) ^ h / (2 ^ (2 ^ m) : ℝ) ≤
            (1 / 2 - ε) * ((2 ^ (h + 1) - 2 : ℕ) : ℝ) / (2 ^ (2 ^ m) : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hhalf_pos.le) h2m_pos.le
      exact lt_of_lt_of_le h1 h3
    exact lt_of_le_of_lt hLHS_le
      (lt_of_lt_of_le hmid_lt (mixingTime_doubleBinaryTreeComplex_ge hh1 hm hε0))

/-- Refutation of the claimed `O(log n * Δ * diam^2)` mixing-time bound at the standard
total-variation threshold `ε = 1 / 4`. -/
theorem refute_lemma_mixingtime_quarter {m : ℕ} (hm : 3 ≤ m) (C : ℝ) :
    ∃ (n : ℕ) (K : AbstractSimplicialComplex (Fin n)),
      3 ≤ n ∧ K.oneSkeleton.Connected ∧
        ∀ [DecidableRel K.oneSkeleton.Adj],
          C * Real.log (n : ℝ) * (K.oneSkeleton.maxDegree : ℝ) * (K.oneSkeleton.diam : ℝ) ^ 2 <
            (((simpletTransitionMatrix K m).mixingTime
              (simpletUniformDist K m) (1 / 4) : ℕ) : ℝ) :=
  refute_lemma_mixingtime hm (by norm_num) (by norm_num) C

/-- Direct negation of any uniform upper bound
`mixingTime ≤ C * log(n) * maxDegree(K) * diam(K)^2` over connected simplicial complexes on
`n ≥ 3` vertices. -/
theorem not_exists_mixingTime_le_const_mul_log_maxDegree_diam_sq {m : ℕ} (hm : 3 ≤ m)
    {ε : ℝ} (hε0 : 0 < ε) (hε : ε < 1 / 2) :
    ¬ ∃ C : ℝ, ∀ (n : ℕ) (K : AbstractSimplicialComplex (Fin n)) [DecidableRel K.oneSkeleton.Adj],
      3 ≤ n → K.oneSkeleton.Connected →
      (((simpletTransitionMatrix K m).mixingTime (simpletUniformDist K m) ε : ℕ) : ℝ) ≤
        C * Real.log (n : ℝ) * (K.oneSkeleton.maxDegree : ℝ) * (K.oneSkeleton.diam : ℝ) ^ 2 := by
  rintro ⟨C, hC⟩
  obtain ⟨n, K, hn, hconn, hlt⟩ := refute_lemma_mixingtime hm hε0 hε C
  classical
  exact not_lt_of_ge (hC n K hn hconn) hlt

/-- Refutation of the intermediate state-graph bound
`O(log(|S|) * maxDegree(P_K^m) * diam(P_K^m)^2)` for the simplet sampling Markov chain. -/
theorem refute_lemma_mixingtime_state_graph {m : ℕ} (hm : 3 ≤ m) {ε : ℝ} (hε0 : 0 < ε)
    (hε : ε < 1 / 2) (C : ℝ) :
    ∃ (n : ℕ) (K : AbstractSimplicialComplex (Fin n)),
      3 ≤ n ∧ K.oneSkeleton.Connected ∧
        C * Real.log (Fintype.card (Simplet K m) : ℝ) *
          ((simpletGraph K m).maxDegree : ℝ) * ((simpletGraph K m).diam : ℝ) ^ 2 <
          (((simpletTransitionMatrix K m).mixingTime (simpletUniformDist K m) ε : ℕ) : ℝ) := by
  let C₀ : ℝ := max C 0
  obtain ⟨n, K, hn, hconn, hlt⟩ := refute_lemma_mixingtime hm hε0 hε (C₀ * (2 * (m : ℝ) ^ 5))
  refine ⟨n, K, hn, hconn, ?_⟩
  classical
  have hcard2 : 2 ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
  have : Nonempty (Simplet K m) := nonempty_simplet_of_connected hconn hcard2 (by omega)
  have hlog_nn : 0 ≤ Real.log (Fintype.card (Simplet K m) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
  have hprod_nn :
      0 ≤ Real.log (Fintype.card (Simplet K m) : ℝ) *
        ((simpletGraph K m).maxDegree : ℝ) * ((simpletGraph K m).diam : ℝ) ^ 2 := by positivity
  have hred := log_card_mul_maxDegree_mul_diam_sq_simpletGraph_le hconn hcard2 (by omega : 2 ≤ m)
  rw [Fintype.card_fin] at hred
  have hle :
      C * Real.log (Fintype.card (Simplet K m) : ℝ) *
        ((simpletGraph K m).maxDegree : ℝ) * ((simpletGraph K m).diam : ℝ) ^ 2 ≤
        (C₀ * (2 * (m : ℝ) ^ 5)) * Real.log (n : ℝ) *
          (K.oneSkeleton.maxDegree : ℝ) * (K.oneSkeleton.diam : ℝ) ^ 2 := by
    calc C * Real.log (Fintype.card (Simplet K m) : ℝ) *
          ((simpletGraph K m).maxDegree : ℝ) * ((simpletGraph K m).diam : ℝ) ^ 2
        = C * (Real.log (Fintype.card (Simplet K m) : ℝ) *
            ((simpletGraph K m).maxDegree : ℝ) * ((simpletGraph K m).diam : ℝ) ^ 2) := by ring
      _ ≤ C₀ * (Real.log (Fintype.card (Simplet K m) : ℝ) *
            ((simpletGraph K m).maxDegree : ℝ) * ((simpletGraph K m).diam : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right (le_max_left C 0) hprod_nn
      _ ≤ C₀ * (2 * (m : ℝ) ^ 5 * Real.log (n : ℝ) *
            (K.oneSkeleton.maxDegree : ℝ) * (K.oneSkeleton.diam : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hred (le_max_right C 0)
      _ = (C₀ * (2 * (m : ℝ) ^ 5)) * Real.log (n : ℝ) *
            (K.oneSkeleton.maxDegree : ℝ) * (K.oneSkeleton.diam : ℝ) ^ 2 := by ring
  exact lt_of_le_of_lt hle hlt

end Refutations

end Papers.arxiv_2402_16777
