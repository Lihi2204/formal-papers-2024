module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Nebojša Elez and Ognjen Papaz,
"On a generalization of compact and connected spaces", arXiv:2404.04203 (v1),
https://arxiv.org/abs/2404.04203v1. Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Topology.Bornology.Real
public import Mathlib.Topology.Connected.LocallyConnected
public import Papers.arxiv_2404_04203.GCC

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.Int

/-!
# GCC Subspaces of the Real Line and Real-Valued Continuous Images

This module formalizes the sequential and topological structure of generalized compact and
connected (GCC) subspaces of `ℝ` and of continuous real-valued images of arbitrary GCC spaces from
Nebojša Elez and Ognjen Papaz, *On a generalization of compact and connected spaces*
(`arXiv:2404.04203v1`, `main.tex`, lines 342--381), under
standard Lean axioms.

## Main declarations

- **Alternating monotone sequence characterization of GCC subspaces of `ℝ`**:
  - `Papers.arxiv_2404_04203.isGCCSpace_iff_alternating_monotone_tendsto`: a subspace `X ⊆ ℝ` is
    a GCC space if and only if every monotone or antitone sequence `x : ℕ → ℝ` with
    `x (2 * n + 1) ∈ X` and `x (2 * n) ∈ Xᶜ` converges to a limit in `X`.
  - `Papers.arxiv_2404_04203.isGCCSpace_iff_alternating_monotone_tendsto_one_indexed`: the
    equivalent 1-indexed formulation matching the indexing convention `ℕ = {1, 2, 3, ...}` of the
    source text.
- **Closure of GCC subspaces via connected components**:
  - `Papers.arxiv_2404_04203.closure_eq_biUnion_closure_connectedComponentIn`: for any GCC
    subspace `X ⊆ ℝ`, `closure X = ⋃ x ∈ X, closure (connectedComponentIn X x)`.
  - `Papers.arxiv_2404_04203.closure_eq_iUnion_closure_connectedComponents`: quotient-indexed form
    over `ConnectedComponents ↥X`.
- **Local connectedness of complements and boundedness sharpness**:
  - `Papers.arxiv_2404_04203.locallyConnectedSpace_compl_of_isGCCSpace`: if `X ⊆ ℝ` is a GCC
    space, then `Xᶜ` is locally connected.
  - `Papers.arxiv_2404_04203.isGCCSpace_of_isBounded_locallyConnectedSpace_compl`: if `X ⊆ ℝ` is
    bounded and `Xᶜ` is locally connected, then `X` is a GCC space.
  - `Papers.arxiv_2404_04203.openHarmonicUnion`,
    `Papers.arxiv_2404_04203.openHarmonicUnion_def`,
    `Papers.arxiv_2404_04203.mem_openHarmonicUnion`,
    `Papers.arxiv_2404_04203.isBounded_openHarmonicUnion`,
    `Papers.arxiv_2404_04203.locallyConnectedSpace_openHarmonicUnion_sdiff_univ`,
    `Papers.arxiv_2404_04203.not_isGCCSpace_openHarmonicUnion`,
    `Papers.arxiv_2404_04203.not_locallyConnectedSpace_compl_openHarmonicUnion`,
    `Papers.arxiv_2404_04203.exists_bounded_locallyConnected_sdiff_univ_not_isGCCSpace`: bounded
    non-GCC counterexample refuting the literal set-difference order `X \ ℝ` in the source text.
  - `Papers.arxiv_2404_04203.locallyConnectedSpace_compl_range_int`,
    `Papers.arxiv_2404_04203.not_isGCCSpace_range_int`: unbounded counterexample (`ℤ ⊆ ℝ`)
    demonstrating that boundedness cannot be omitted when `Xᶜ` is locally connected.
- **Extrema and unbounded rays in continuous real-valued images of GCC spaces**:
  - `Papers.arxiv_2404_04203.IsGCCSpace.isLUB_mem_range_or_exists_Ioo_subset`,
    `Papers.arxiv_2404_04203.IsGCCSpace.sSup_mem_range_or_exists_Ioo_subset`: a finite supremum
    `a`
    of the range of a continuous map `f : X → ℝ` on a nonempty GCC space either belongs to
    `Set.range f` or admits `(a - ε, a) ⊆ Set.range f` for some `ε > 0`.
  - `Papers.arxiv_2404_04203.IsGCCSpace.isGLB_mem_range_or_exists_Ioo_subset`,
    `Papers.arxiv_2404_04203.IsGCCSpace.sInf_mem_range_or_exists_Ioo_subset`: dual infimum
    statements.
  - `Papers.arxiv_2404_04203.IsGCCSpace.exists_Ici_or_Iic_subset_range`,
    `Papers.arxiv_2404_04203.IsGCCSpace.exists_unbounded_interval_subset_range`: an unbounded
    continuous map `f : X → ℝ` on a GCC space contains an unbounded ray in its range.

## Source correspondence

- Theorem 3 (`main.tex` lines 344--361):
  `Papers.arxiv_2404_04203.isGCCSpace_iff_alternating_monotone_tendsto`,
  `Papers.arxiv_2404_04203.isGCCSpace_iff_alternating_monotone_tendsto_one_indexed`.
- Corollary 1 (`main.tex` lines 363--372):
  `Papers.arxiv_2404_04203.closure_eq_biUnion_closure_connectedComponentIn`,
  `Papers.arxiv_2404_04203.closure_eq_iUnion_closure_connectedComponents`.
- Corollary 2 (`main.tex` lines 376--377):
  `Papers.arxiv_2404_04203.locallyConnectedSpace_compl_of_isGCCSpace`,
  `Papers.arxiv_2404_04203.isGCCSpace_of_isBounded_locallyConnectedSpace_compl`,
  `Papers.arxiv_2404_04203.exists_bounded_locallyConnected_sdiff_univ_not_isGCCSpace`,
  `Papers.arxiv_2404_04203.locallyConnectedSpace_compl_range_int`,
  `Papers.arxiv_2404_04203.not_isGCCSpace_range_int`.
- Corollary 3 (`main.tex` lines 379--380):
  `Papers.arxiv_2404_04203.IsGCCSpace.isLUB_mem_range_or_exists_Ioo_subset`,
  `Papers.arxiv_2404_04203.IsGCCSpace.sSup_mem_range_or_exists_Ioo_subset`,
  `Papers.arxiv_2404_04203.IsGCCSpace.isGLB_mem_range_or_exists_Ioo_subset`,
  `Papers.arxiv_2404_04203.IsGCCSpace.sInf_mem_range_or_exists_Ioo_subset`,
  `Papers.arxiv_2404_04203.IsGCCSpace.exists_Ici_or_Iic_subset_range`,
  `Papers.arxiv_2404_04203.IsGCCSpace.exists_unbounded_interval_subset_range`.

## Formalization Notes

In the second sentence of Corollary 2 (`arXiv:2404.04203v1`, `main.tex` line 376), the compiled
text writes "$X \setminus \mathbb{R}$ is locally connected" rather than "$\mathbb{R} \setminus X$ is
locally connected". Because $X \setminus \mathbb{R} = \emptyset$ is vacuously locally connected for
every subspace $X \subseteq \mathbb{R}$, the literal wording fails for bounded non-GCC subspaces
such as $\bigcup_{n=1}^{+\infty} (\frac{1}{n+1}, \frac{1}{n})$
(`Papers.arxiv_2404_04203.exists_bounded_locallyConnected_sdiff_univ_not_isGCCSpace`). Replacing
$X \setminus \mathbb{R}$ by the complement $\mathbb{R} \setminus X$ yields a true converse for
bounded subspaces (`Papers.arxiv_2404_04203.isGCCSpace_of_isBounded_locallyConnectedSpace_compl`),
while `ℤ ⊆ ℝ` shows that the boundedness assumption in that converse is essential
(`Papers.arxiv_2404_04203.locallyConnectedSpace_compl_range_int`,
`Papers.arxiv_2404_04203.not_isGCCSpace_range_int`).
-/

public section

namespace Papers.arxiv_2404_04203

open Filter Function Set TopologicalSpace Topology

/-! ### Private sequential and order-topological helpers -/

section PrivateHelpers

private def interleaveSeq {α : Type*} (c d : ℕ → α) (k : ℕ) : α :=
  if k % 2 = 0 then c (k / 2) else d (k / 2)

private lemma interleaveSeq_two_mul {α : Type*} (c d : ℕ → α) (n : ℕ) :
    interleaveSeq c d (2 * n) = c n := by
  have hdiv : (2 * n) / 2 = n := by omega
  simp [interleaveSeq, hdiv]

private lemma interleaveSeq_two_mul_add_one {α : Type*} (c d : ℕ → α) (n : ℕ) :
    interleaveSeq c d (2 * n + 1) = d n := by
  have hdiv : (2 * n + 1) / 2 = n := by omega
  simp [interleaveSeq, hdiv]

private def recAltSeq {α : Type*} (x₀ : α) (fEven fOdd : ℕ → α → α) : ℕ → α
  | 0 => x₀
  | k + 1 =>
    let prev := recAltSeq x₀ fEven fOdd k
    if (k + 1) % 2 = 0 then fEven k prev else fOdd k prev

private lemma recAltSeq_succ {α : Type*} (x₀ : α) (fEven fOdd : ℕ → α → α) (k : ℕ) :
    recAltSeq x₀ fEven fOdd (k + 1) =
      if (k + 1) % 2 = 0 then fEven k (recAltSeq x₀ fEven fOdd k)
      else fOdd k (recAltSeq x₀ fEven fOdd k) :=
  rfl

private lemma recAltSeq_two_mul_add_one {α : Type*} (x₀ : α) (fEven fOdd : ℕ → α → α) (n : ℕ) :
    recAltSeq x₀ fEven fOdd (2 * n + 1) =
      fOdd (2 * n) (recAltSeq x₀ fEven fOdd (2 * n)) := by
  simp [recAltSeq]

private lemma recAltSeq_two_mul_succ {α : Type*} (x₀ : α) (fEven fOdd : ℕ → α → α) (n : ℕ) :
    recAltSeq x₀ fEven fOdd (2 * (n + 1)) =
      fEven (2 * n + 1) (recAltSeq x₀ fEven fOdd (2 * n + 1)) := by
  have hsucc : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
  have hmod : ((2 * n + 1) + 1) % 2 = 0 := by omega
  rw [hsucc]
  simp [recAltSeq, hmod]

private lemma strictMono_interleaveSeq {α : Type*} [Preorder α] {c d : ℕ → α}
    (hcd : ∀ n, c n < d n) (hdc : ∀ n, d n < c (n + 1)) :
    StrictMono (interleaveSeq c d) := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  rcases Nat.even_or_odd' k with ⟨n, rfl | rfl⟩
  · rw [interleaveSeq_two_mul, interleaveSeq_two_mul_add_one]
    exact hcd n
  · have hsucc : 2 * n + 1 + 1 = 2 * (n + 1) := by omega
    rw [interleaveSeq_two_mul_add_one, hsucc, interleaveSeq_two_mul]
    exact hdc n

private lemma strictAnti_interleaveSeq {α : Type*} [Preorder α] {c d : ℕ → α}
    (hcd : ∀ n, d n < c n) (hdc : ∀ n, c (n + 1) < d n) :
    StrictAnti (interleaveSeq c d) := by
  refine strictAnti_nat_of_succ_lt fun k ↦ ?_
  rcases Nat.even_or_odd' k with ⟨n, rfl | rfl⟩
  · rw [interleaveSeq_two_mul, interleaveSeq_two_mul_add_one]
    exact hcd n
  · have hsucc : 2 * n + 1 + 1 = 2 * (n + 1) := by omega
    rw [interleaveSeq_two_mul_add_one, hsucc, interleaveSeq_two_mul]
    exact hdc n

private lemma exists_strictMono_or_strictAnti_subseq {α : Type*} [LinearOrder α] {a : ℕ → α}
    (hinj : Injective a) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ (StrictMono (a ∘ φ) ∨ StrictAnti (a ∘ φ)) := by
  classical
  let Peak : ℕ → Prop := fun m ↦ ∀ n > m, a n < a m
  by_cases hinf : ∀ k, ∃ m > k, Peak m
  · obtain ⟨m₀, -, hm₀⟩ := hinf 0
    choose g hg_gt hg_peak using fun m ↦ hinf m
    let φ : ℕ → ℕ := fun k ↦ g^[k] m₀
    have hφ_peak : ∀ k, Peak (φ k) := by
      intro k
      induction k with
      | zero => exact hm₀
      | succ k _ =>
        dsimp only [φ]
        rw [Function.iterate_succ_apply']
        exact hg_peak _
    have hφ_lt : ∀ k, φ k < φ (k + 1) := fun k ↦ by
      dsimp only [φ]
      rw [Function.iterate_succ_apply']
      exact hg_gt _
    refine ⟨φ, strictMono_nat_of_lt_succ hφ_lt, Or.inr (strictAnti_nat_of_succ_lt fun k ↦ ?_)⟩
    exact hφ_peak k (φ (k + 1)) (hφ_lt k)
  · push Not at hinf
    obtain ⟨N, hN⟩ := hinf
    have hstep : ∀ m ≥ N + 1, ∃ n > m, a m < a n := by
      intro m hm
      have hnot : ¬ Peak m := hN m (by omega)
      dsimp only [Peak] at hnot
      push Not at hnot
      obtain ⟨n, hnm, hle⟩ := hnot
      exact ⟨n, hnm, lt_of_le_of_ne hle fun heq ↦ hnm.ne (hinj heq)⟩
    choose g hg_gt hg_lt using fun m : {m : ℕ // N + 1 ≤ m} ↦ hstep m.1 m.2
    let step : {m : ℕ // N + 1 ≤ m} → {m : ℕ // N + 1 ≤ m} :=
      fun m ↦ ⟨g m, le_trans m.2 (hg_gt m).le⟩
    let ψ : ℕ → {m : ℕ // N + 1 ≤ m} := fun k ↦ step^[k] ⟨N + 1, le_rfl⟩
    refine ⟨fun k ↦ (ψ k).1, strictMono_nat_of_lt_succ fun k ↦ ?_,
      Or.inl (strictMono_nat_of_lt_succ fun k ↦ ?_)⟩
    · dsimp only [ψ]
      rw [Function.iterate_succ_apply']
      exact hg_gt (ψ k)
    · dsimp only [ψ, Function.comp_apply]
      rw [Function.iterate_succ_apply']
      exact hg_lt (ψ k)

private lemma isGCCSpace_preimage_neg {X : Set ℝ} [IsGCCSpace ↥X] :
    IsGCCSpace ↥(Neg.neg ⁻¹' X) := by
  let f : ↥X → ↥(Neg.neg ⁻¹' X) := fun z ↦ ⟨-z.1, by simp⟩
  have hf : Continuous f := continuous_subtype_val.neg.subtype_mk _
  have hsurj : Surjective f := fun ⟨y, hy⟩ ↦ ⟨⟨-y, hy⟩, Subtype.ext (neg_neg y)⟩
  exact IsGCCSpace.of_continuous_surjective hf hsurj

private lemma false_of_isGCCSpace_disjoint_open_cover_succ {Y : Type*} [TopologicalSpace Y]
    [IsGCCSpace Y] {U : ℕ → Set Y} (hopen : ∀ k, IsOpen (U k))
    (hdisj : Pairwise (Disjoint on U)) (hcov : ⋃ k, U k = Set.univ)
    (hne : ∀ n, (U (n + 1)).Nonempty) : False := by
  obtain ⟨t, ht⟩ := IsGCCSpace.exists_finset_of_disjoint_open_cover hopen hdisj hcov
  let N : ℕ := t.sup id + 1
  obtain ⟨p, hp⟩ := hne N
  obtain ⟨k, hkt, hpk⟩ := mem_iUnion₂.mp (ht ▸ mem_univ p)
  have hk_le : k ≤ t.sup id := Finset.le_sup (f := id) hkt
  have hne_k : N + 1 ≠ k := by omega
  exact disjoint_left.mp (hdisj hne_k) hp hpk

private lemma strictMono_of_alternating_monotone {X : Set ℝ} {x : ℕ → ℝ} (hmono : Monotone x)
    (hodd : ∀ n, x (2 * n + 1) ∈ X) (heven : ∀ n, x (2 * n) ∈ Xᶜ) :
    StrictMono x := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  rcases Nat.even_or_odd' k with ⟨n, rfl | rfl⟩
  · refine lt_of_le_of_ne (hmono (Nat.le_succ _)) fun heq ↦ ?_
    exact heven n (heq.symm ▸ hodd n)
  · have hsucc : 2 * n + 1 + 1 = 2 * (n + 1) := by omega
    rw [hsucc]
    refine lt_of_le_of_ne (hmono (by omega)) fun heq ↦ ?_
    exact heven (n + 1) (heq ▸ hodd n)

private lemma exists_mem_Ioo_even_of_lt {X : Set ℝ} {x : ℕ → ℝ} (heven : ∀ n, x (2 * n) ∈ Xᶜ)
    {y : ℝ} (hyX : y ∈ X) (hy0 : x 0 ≤ y) (hex : ∃ n, y < x (2 * n)) :
    ∃ m, y ∈ Set.Ioo (x (2 * m)) (x (2 * (m + 1))) := by
  classical
  have hn₀ : y < x (2 * Nat.find hex) := Nat.find_spec hex
  rcases heq : Nat.find hex with _ | m
  · rw [heq, Nat.mul_zero] at hn₀
    exact absurd hn₀ (not_lt.mpr hy0)
  · rw [heq] at hn₀
    have hlt_find : m < Nat.find hex := by omega
    have hle : x (2 * m) ≤ y := not_lt.mp (Nat.find_min hex hlt_find)
    have hne : x (2 * m) ≠ y := fun h ↦ heven m (h ▸ hyX)
    exact ⟨m, lt_of_le_of_ne hle hne, hn₀⟩

private lemma tendsto_of_isGCCSpace_monotone {X : Set ℝ} [IsGCCSpace ↥X] {x : ℕ → ℝ}
    (hmono : Monotone x) (hodd : ∀ n, x (2 * n + 1) ∈ X) (heven : ∀ n, x (2 * n) ∈ Xᶜ) :
    ∃ l ∈ X, Tendsto x atTop (𝓝 l) := by
  have hstrict : StrictMono x := strictMono_of_alternating_monotone hmono hodd heven
  have hrefute : ∀ (S₀ : Set ℝ), IsOpen S₀ →
      (∀ n, Disjoint S₀ (Set.Ioo (x (2 * n)) (x (2 * (n + 1))))) →
      (∀ y ∈ X, y ∉ S₀ → x 0 ≤ y ∧ ∃ n, y < x (2 * n)) → False := by
    intro S₀ hS₀ hdisj₀ hcov₀
    let U : ℕ → Set ↥X
      | 0 => Subtype.val ⁻¹' S₀
      | n + 1 => Subtype.val ⁻¹' Set.Ioo (x (2 * n)) (x (2 * (n + 1)))
    have hopen : ∀ k, IsOpen (U k)
      | 0 => hS₀.preimage continuous_subtype_val
      | _ + 1 => isOpen_Ioo.preimage continuous_subtype_val
    have hdisj : Pairwise (Disjoint on U) := by
      intro i j hij
      cases i with
      | zero =>
        cases j with
        | zero => exact absurd rfl hij
        | succ n => exact (hdisj₀ n).preimage Subtype.val
      | succ m =>
        cases j with
        | zero => exact (hdisj₀ m).symm.preimage Subtype.val
        | succ n =>
          rcases lt_or_gt_of_ne (Nat.succ_ne_succ_iff.mp hij) with hlt | hgt
          · exact disjoint_left.mpr fun z hzm hzn ↦
              lt_irrefl z.1 ((hzm.2.trans_le (hmono (by omega))).trans hzn.1)
          · exact disjoint_left.mpr fun z hzm hzn ↦
              lt_irrefl z.1 ((hzn.2.trans_le (hmono (by omega))).trans hzm.1)
    have hcov : ⋃ k, U k = Set.univ := by
      refine eq_univ_iff_forall.mpr fun z ↦ ?_
      by_cases hzS : z.1 ∈ S₀
      · exact mem_iUnion.mpr ⟨0, hzS⟩
      · obtain ⟨hge0, hex⟩ := hcov₀ z.1 z.2 hzS
        obtain ⟨m, hm⟩ := exists_mem_Ioo_even_of_lt heven z.2 hge0 hex
        exact mem_iUnion.mpr ⟨m + 1, hm⟩
    exact false_of_isGCCSpace_disjoint_open_cover_succ hopen hdisj hcov
      fun n ↦ ⟨⟨x (2 * n + 1), hodd n⟩, hstrict (by omega), hstrict (by omega)⟩
  rcases tendsto_atTop_of_monotone hmono with hunb | ⟨l, hl⟩
  · exfalso
    refine hrefute (Set.Iio (x 0)) isOpen_Iio
      (fun n ↦ disjoint_left.mpr fun y hy0 hyn ↦
        lt_irrefl y ((hy0.trans_le (hmono (Nat.zero_le _))).trans hyn.1))
      fun y _ hy0 ↦ ⟨not_lt.mp hy0, ?_⟩
    have heven_unb : Tendsto (fun n ↦ x (2 * n)) atTop atTop :=
      hunb.comp (strictMono_nat_of_lt_succ fun n ↦ by omega).tendsto_atTop
    obtain ⟨n, hn⟩ := (tendsto_atTop.mp heven_unb (y + 1)).exists
    exact ⟨n, by linarith⟩
  · refine ⟨l, ?_, hl⟩
    by_contra hlX
    have hlt_l : ∀ k, x k < l := fun k ↦
      (hstrict (Nat.lt_succ_self k)).trans_le
        (ge_of_tendsto hl (eventually_atTop.mpr ⟨k + 1, fun m hm ↦ hmono hm⟩))
    refine hrefute (Set.Iio (x 0) ∪ Set.Ioi l) (isOpen_Iio.union isOpen_Ioi)
      (fun n ↦ disjoint_left.mpr fun y hy0 hyn ↦
        hy0.elim (fun h0 ↦ lt_irrefl y ((h0.trans_le (hmono (Nat.zero_le _))).trans hyn.1))
          (fun hgl ↦ lt_irrefl y ((hyn.2.trans (hlt_l _)).trans hgl)))
      fun y hyX hy0 ↦ ?_
    have hge0 : x 0 ≤ y := not_lt.mp fun h0 ↦ hy0 (Or.inl h0)
    have hle_l : y ≤ l := not_lt.mp fun hgl ↦ hy0 (Or.inr hgl)
    have hlt : y < l := lt_of_le_of_ne hle_l fun heq ↦ hlX (heq ▸ hyX)
    have heven_lim : Tendsto (fun n ↦ x (2 * n)) atTop (𝓝 l) :=
      hl.comp (strictMono_nat_of_lt_succ fun n ↦ by omega).tendsto_atTop
    exact ⟨hge0, (heven_lim.eventually (Ioi_mem_nhds hlt)).exists⟩

private lemma nonempty_Ioo_diff_of_disjoint_clopen {X : Set ℝ} {V : Set ↥X} (hV : IsClopen V)
    {p q : ↥X} (hp : p ∈ V) (hq : q ∉ V) (hpq : p.1 < q.1) :
    (Set.Ioo p.1 q.1 \ X).Nonempty := by
  by_contra hne
  rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hne
  have hIcc : Set.Icc p.1 q.1 ⊆ X := by
    intro y hy
    rcases eq_or_lt_of_le hy.1 with rfl | hpy
    · exact p.2
    · rcases eq_or_lt_of_le hy.2 with rfl | hyq
      · exact q.2
      · exact hne ⟨hpy, hyq⟩
  let g : ↥(Set.Icc p.1 q.1) → ↥X := fun y ↦ ⟨y.1, hIcc y.2⟩
  have hg : Continuous g := continuous_subtype_val.subtype_mk _
  have : PreconnectedSpace ↥(Set.Icc p.1 q.1) := Subtype.preconnectedSpace isPreconnected_Icc
  have hclopen : IsClopen (g ⁻¹' V) := hV.preimage hg
  have hp0 : (⟨p.1, left_mem_Icc.mpr hpq.le⟩ : ↥(Set.Icc p.1 q.1)) ∈ g ⁻¹' V := hp
  have huniv : g ⁻¹' V = Set.univ :=
    (isClopen_iff.mp hclopen).resolve_left (Set.nonempty_iff_ne_empty.mp ⟨_, hp0⟩)
  have hq0 : (⟨q.1, right_mem_Icc.mpr hpq.le⟩ : ↥(Set.Icc p.1 q.1)) ∈ g ⁻¹' V :=
    huniv ▸ mem_univ _
  exact hq hq0

private lemma exists_Ioo_left_subset_or_subset_compl {X : Set ℝ} {a : ℝ}
    (halt : ∀ x : ℕ → ℝ, (Monotone x ∨ Antitone x) → (∀ n, x (2 * n + 1) ∈ X) →
      (∀ n, x (2 * n) ∈ Xᶜ) → ∃ l ∈ X, Tendsto x atTop (𝓝 l))
    (ha : a ∈ Xᶜ) :
    ∃ δ > 0, Set.Ioo (a - δ) a ⊆ X ∨ Set.Ioo (a - δ) a ⊆ Xᶜ := by
  by_contra hno
  push Not at hno
  have hboth : ∀ b < a, (∃ x ∈ Set.Ioo b a, x ∈ X) ∧ (∃ y ∈ Set.Ioo b a, y ∈ Xᶜ) := by
    intro b hb
    obtain ⟨h1, h2⟩ := hno (a - b) (sub_pos.mpr hb)
    rw [sub_sub_cancel] at h1 h2
    obtain ⟨y, hyI, hyX⟩ := not_subset.mp h1
    obtain ⟨x, hxI, hxXc⟩ := not_subset.mp h2
    exact ⟨⟨x, hxI, not_not.mp hxXc⟩, ⟨y, hyI, hyX⟩⟩
  classical
  choose fX hfX_Ioo hfX_mem using fun b : {b : ℝ // b < a} ↦ (hboth b.1 b.2).1
  choose fXc hfXc_Ioo hfXc_mem using fun b : {b : ℝ // b < a} ↦ (hboth b.1 b.2).2
  let bound (k : ℕ) (v : {b : ℝ // b < a}) : {b : ℝ // b < a} :=
    ⟨max v.1 (a - 1 / ((k : ℝ) + 2)),
      max_lt v.2 (sub_lt_self a (one_div_pos.mpr (by positivity)))⟩
  let step := recAltSeq (⟨fXc ⟨a - 1, by linarith⟩, (hfXc_Ioo _).2⟩ : {b : ℝ // b < a})
    (fun k prev ↦ ⟨fXc (bound k prev), (hfXc_Ioo _).2⟩)
    (fun k prev ↦ ⟨fX (bound k prev), (hfX_Ioo _).2⟩)
  let z : ℕ → ℝ := fun k ↦ (step k).1
  have hz_strict : StrictMono z := strictMono_nat_of_lt_succ fun k ↦ by
    dsimp only [z, step]
    rw [recAltSeq_succ]
    split_ifs
    · exact (le_max_left _ _).trans_lt (hfXc_Ioo (bound k (step k))).1
    · exact (le_max_left _ _).trans_lt (hfX_Ioo (bound k (step k))).1
  have hz_odd : ∀ n, z (2 * n + 1) ∈ X := fun n ↦ by
    dsimp only [z, step]; rw [recAltSeq_two_mul_add_one]; exact hfX_mem _
  have hz_even : ∀ n, z (2 * n) ∈ Xᶜ := by
    rintro (_ | n)
    · exact hfXc_mem _
    · dsimp only [z, step]; rw [recAltSeq_two_mul_succ]; exact hfXc_mem _
  have hz_lim : Tendsto z atTop (𝓝 a) := by
    have h0 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun k : ℕ ↦ a - 1 / ((k : ℝ) + 1)) (h := fun _ ↦ a)
      (by simpa using Filter.Tendsto.sub (tendsto_const_nhds (x := a)) h0)
      tendsto_const_nhds (fun k ↦ ?_) (fun k ↦ (step k).2.le)
    cases k with
    | zero =>
      have h1 : (a - 1 : ℝ) < z 0 := (hfXc_Ioo ⟨a - 1, by linarith⟩).1
      norm_num; linarith
    | succ k =>
      dsimp only [z, step]
      have hcast : ((↑(k + 1) : ℝ) + 1) = (k : ℝ) + 2 := by push_cast; ring
      rw [hcast, recAltSeq_succ]
      split_ifs
      · exact (le_max_right _ _).trans (hfXc_Ioo (bound k (step k))).1.le
      · exact (le_max_right _ _).trans (hfX_Ioo (bound k (step k))).1.le
  obtain ⟨l, hlX, hl⟩ := halt z (Or.inl hz_strict.monotone) hz_odd hz_even
  exact ha (tendsto_nhds_unique hl hz_lim ▸ hlX)

end PrivateHelpers

/-! ### Alternating monotone sequence characterization of GCC subspaces of `ℝ` -/

/-- A subspace `X` of `ℝ` is a GCC space if and only if every monotone or antitone sequence
`x : ℕ → ℝ` with `x (2 * n + 1) ∈ X` and `x (2 * n) ∈ Xᶜ` for all `n : ℕ` converges to a limit
belonging to `X`. -/
theorem isGCCSpace_iff_alternating_monotone_tendsto (X : Set ℝ) :
    IsGCCSpace ↥X ↔
      ∀ x : ℕ → ℝ, (Monotone x ∨ Antitone x) →
        (∀ n : ℕ, x (2 * n + 1) ∈ X) → (∀ n : ℕ, x (2 * n) ∈ Xᶜ) →
          ∃ l ∈ X, Filter.Tendsto x Filter.atTop (nhds l) := by
  constructor
  · intro _ x hmono hodd heven
    rcases hmono with hm | ha
    · exact tendsto_of_isGCCSpace_monotone hm hodd heven
    · have : IsGCCSpace ↥(Neg.neg ⁻¹' X) := isGCCSpace_preimage_neg
      obtain ⟨l, hl, hlim⟩ := tendsto_of_isGCCSpace_monotone (X := Neg.neg ⁻¹' X) ha.neg
        (fun n ↦ by simpa using hodd n) (fun n ↦ by simpa using heven n)
      refine ⟨-l, hl, ?_⟩
      simpa using Filter.Tendsto.neg hlim
  · intro halt
    rw [isGCCSpace_iff_not_exists_nat_disjoint_open_cover]
    rintro ⟨U, hU, hdisj, hcov⟩
    have hclopen : ∀ m, IsClopen (U m) := by
      intro m
      refine ⟨?_, (hU m).1⟩
      rw [← isOpen_compl_iff]
      have hcompl : (U m)ᶜ = ⋃ k ∈ {k : ℕ | k ≠ m}, U k := by
        ext z
        simp only [mem_compl_iff, mem_iUnion, mem_ofPred_eq, exists_prop]
        constructor
        · intro hzm
          obtain ⟨k, hzk⟩ := mem_iUnion.mp (hcov ▸ mem_univ z)
          exact ⟨k, fun hkm ↦ hzm (hkm ▸ hzk), hzk⟩
        · rintro ⟨k, hkm, hzk⟩ hzm
          exact disjoint_left.mp (hdisj hkm) hzk hzm
      rw [hcompl]
      exact isOpen_biUnion fun k _ ↦ (hU k).1
    choose p hp using fun n ↦ (hU n).2
    have hp_inj : Injective (fun n ↦ (p n).1) := by
      intro m n hmn
      by_contra hne
      have hp_eq : p m = p n := Subtype.ext hmn
      exact disjoint_left.mp (hdisj hne) (hp m) (hp_eq ▸ hp n)
    obtain ⟨φ, hφ, hsub⟩ := exists_strictMono_or_strictAnti_subseq hp_inj
    have hnot_mem : ∀ k, p (φ (k + 1)) ∉ U (φ k) := by
      intro k hmem
      have hne : φ (k + 1) ≠ φ k := (hφ (Nat.lt_succ_self k)).ne'
      exact disjoint_left.mp (hdisj hne) (hp (φ (k + 1))) hmem
    have hcontra_subseq : ∀ {z : ℕ → ℝ},
        (∀ n, z (2 * n + 1) = (p (φ (n + 1))).1) →
        (∃ l ∈ X, Tendsto z atTop (𝓝 l)) → False := by
      intro z hz_odd ⟨l, hlX, hz_lim⟩
      have hodd_lim : Tendsto (fun n ↦ (p (φ (n + 1))).1) atTop (𝓝 l) := by
        have hcomp := hz_lim.comp (strictMono_nat_of_lt_succ fun n : ℕ ↦
          show 2 * n + 1 < 2 * (n + 1) + 1 by omega).tendsto_atTop
        simpa [Function.comp_def, hz_odd] using hcomp
      have hp_lim : Tendsto (fun n ↦ p (φ (n + 1))) atTop (𝓝 ⟨l, hlX⟩) :=
        tendsto_subtype_rng.mpr hodd_lim
      obtain ⟨M, hM⟩ := mem_iUnion.mp (hcov ▸ mem_univ (⟨l, hlX⟩ : ↥X))
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hp_lim.eventually ((hU M).1.mem_nhds hM))
      have h1 : φ (N + 1) = M := by
        by_contra hne
        exact disjoint_left.mp (hdisj hne) (hp (φ (N + 1))) (hN N le_rfl)
      have h2 : φ (N + 2) = M := by
        by_contra hne
        exact disjoint_left.mp (hdisj hne) (hp (φ (N + 2))) (hN (N + 1) (Nat.le_succ N))
      exact (hφ (Nat.lt_succ_self (N + 1))).ne (h1.trans h2.symm)
    rcases hsub with hinc | hdec
    · have hgap : ∀ n, (Set.Ioo (p (φ n)).1 (p (φ (n + 1))).1 \ X).Nonempty := fun n ↦
        nonempty_Ioo_diff_of_disjoint_clopen (hclopen (φ n)) (hp (φ n)) (hnot_mem n)
          (hinc (Nat.lt_succ_self n))
      choose c hc using hgap
      let z := interleaveSeq c (fun n ↦ (p (φ (n + 1))).1)
      have hz_mono : StrictMono z := strictMono_interleaveSeq
        (fun n ↦ (hc n).1.2) (fun n ↦ (hc (n + 1)).1.1)
      exact hcontra_subseq (interleaveSeq_two_mul_add_one c _)
        (halt z (Or.inl hz_mono.monotone)
          (fun n ↦ by dsimp only [z]; rw [interleaveSeq_two_mul_add_one]; exact (p _).2)
          (fun n ↦ by dsimp only [z]; rw [interleaveSeq_two_mul]; exact (hc n).2))
    · have hgap : ∀ n, (Set.Ioo (p (φ (n + 1))).1 (p (φ n)).1 \ X).Nonempty := by
        intro n
        have hnot' : p (φ n) ∉ U (φ (n + 1)) := fun hmem ↦
          disjoint_left.mp (hdisj (hφ (Nat.lt_succ_self n)).ne) (hp (φ n)) hmem
        exact nonempty_Ioo_diff_of_disjoint_clopen (hclopen (φ (n + 1))) (hp (φ (n + 1))) hnot'
          (hdec (Nat.lt_succ_self n))
      choose c hc using hgap
      let z := interleaveSeq c (fun n ↦ (p (φ (n + 1))).1)
      have hz_anti : StrictAnti z := strictAnti_interleaveSeq
        (fun n ↦ (hc n).1.1) (fun n ↦ (hc (n + 1)).1.2)
      exact hcontra_subseq (interleaveSeq_two_mul_add_one c _)
        (halt z (Or.inr hz_anti.antitone)
          (fun n ↦ by dsimp only [z]; rw [interleaveSeq_two_mul_add_one]; exact (p _).2)
          (fun n ↦ by dsimp only [z]; rw [interleaveSeq_two_mul]; exact (hc n).2))

/-- One-indexed alternating monotone sequence characterization of GCC subspaces of `ℝ`: `X ⊆ ℝ` is
a GCC space if and only if every sequence `x : ℕ → ℝ` that is monotone or antitone on `{n | n ≥ 1}`
with `x (2 * n) ∈ X` and `x (2 * n - 1) ∈ Set.univ \ X` for all `n ≥ 1` converges to a limit in
`X`. -/
theorem isGCCSpace_iff_alternating_monotone_tendsto_one_indexed (X : Set ℝ) :
    IsGCCSpace ↥X ↔
      ∀ x : ℕ → ℝ, (MonotoneOn x (Set.Ici 1) ∨ AntitoneOn x (Set.Ici 1)) →
        (∀ n ≥ 1, x (2 * n) ∈ X) → (∀ n ≥ 1, x (2 * n - 1) ∈ Set.univ \ X) →
          ∃ l ∈ X, Filter.Tendsto x Filter.atTop (nhds l) := by
  rw [isGCCSpace_iff_alternating_monotone_tendsto]
  constructor
  · intro h0 x hmono heven hodd
    let y : ℕ → ℝ := fun k ↦ x (k + 1)
    have hy_mono : Monotone y ∨ Antitone y :=
      hmono.imp (fun hm a b hab ↦ hm (by simp) (by simp) (Nat.add_le_add_right hab 1))
        (fun ha a b hab ↦ ha (by simp) (by simp) (Nat.add_le_add_right hab 1))
    have hy_odd : ∀ n : ℕ, y (2 * n + 1) ∈ X := fun n ↦ by
      dsimp only [y]; rw [show 2 * n + 1 + 1 = 2 * (n + 1) by omega]; exact heven (n + 1) (by omega)
    have hy_even : ∀ n : ℕ, y (2 * n) ∈ Xᶜ := fun n ↦ by
      dsimp only [y]; rw [show 2 * n + 1 = 2 * (n + 1) - 1 by omega]
      exact (hodd (n + 1) (by omega)).2
    obtain ⟨l, hlX, hyl⟩ := h0 y hy_mono hy_odd hy_even
    exact ⟨l, hlX, (tendsto_add_atTop_iff_nat 1).mp hyl⟩
  · intro h1 y hy_mono hy_odd hy_even
    let x : ℕ → ℝ := fun n ↦ y (n - 1)
    have hx_mono : MonotoneOn x (Set.Ici 1) ∨ AntitoneOn x (Set.Ici 1) :=
      hy_mono.imp (fun hm a _ b _ hab ↦ hm (Nat.sub_le_sub_right hab 1))
        (fun ha a _ b _ hab ↦ ha (Nat.sub_le_sub_right hab 1))
    have hx_even : ∀ n ≥ 1, x (2 * n) ∈ X := fun n hn ↦ by
      dsimp only [x]; rw [show 2 * n - 1 = 2 * (n - 1) + 1 by omega]; exact hy_odd (n - 1)
    have hx_odd : ∀ n ≥ 1, x (2 * n - 1) ∈ Set.univ \ X := fun n hn ↦ by
      dsimp only [x]; rw [show 2 * n - 1 - 1 = 2 * (n - 1) by omega]
      exact ⟨trivial, hy_even (n - 1)⟩
    obtain ⟨l, hlX, hxl⟩ := h1 x hx_mono hx_even hx_odd
    exact ⟨l, hlX, (tendsto_add_atTop_iff_nat 1).mpr hxl⟩

/-! ### Closure of GCC subspaces via connected components -/

private lemma mem_biUnion_closure_connectedComponentIn_of_mem_closure_Iio {X : Set ℝ}
    [IsGCCSpace ↥X] {a : ℝ} (haX : a ∉ X) (ha : a ∈ closure (X ∩ Set.Iio a)) :
    a ∈ ⋃ x ∈ X, closure (connectedComponentIn X x) := by
  have hne : (X ∩ Set.Iio a).Nonempty := closure_nonempty_iff.mp ⟨a, ha⟩
  have hlub : IsLUB (X ∩ Set.Iio a) a := by
    refine ⟨fun y hy ↦ hy.2.le, fun b hb ↦ ?_⟩
    by_contra hlt
    push Not at hlt
    obtain ⟨y, hyIoi, hyX⟩ := mem_closure_iff.mp ha (Set.Ioi b) isOpen_Ioi hlt
    exact lt_irrefl b (hyIoi.trans_le (hb hyX))
  have hnotMem : a ∉ X ∩ Set.Iio a := fun h ↦ lt_irrefl a h.2
  obtain ⟨u, hu_mono, -, hu_lim, hu_mem⟩ :=
    hlub.exists_seq_strictMono_tendsto_of_notMem hnotMem hne
  by_cases hgap_all : ∀ m, ∃ n > m, (Set.Ioo (u m) (u n) \ X).Nonempty
  · exfalso
    classical
    choose g hg_gt hg_nonempty using hgap_all
    let φ : ℕ → ℕ := fun k ↦ g^[k] 0
    have hφ : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦ by
      dsimp only [φ]
      rw [Function.iterate_succ_apply']
      exact hg_gt _
    have hgap : ∀ k, (Set.Ioo (u (φ k)) (u (φ (k + 1))) \ X).Nonempty := by
      intro k
      dsimp only [φ]
      rw [Function.iterate_succ_apply']
      exact hg_nonempty (φ k)
    choose y hy using hgap
    let z := interleaveSeq y (fun k ↦ u (φ (k + 1)))
    have hz_mono : StrictMono z := strictMono_interleaveSeq
      (fun k ↦ (hy k).1.2) (fun k ↦ (hy (k + 1)).1.1)
    have halt := (isGCCSpace_iff_alternating_monotone_tendsto X).mp ‹IsGCCSpace ↥X›
    obtain ⟨l, hlX, hz_lim⟩ := halt z (Or.inl hz_mono.monotone)
      (fun k ↦ by dsimp only [z]; rw [interleaveSeq_two_mul_add_one]; exact (hu_mem _).1)
      (fun k ↦ by dsimp only [z]; rw [interleaveSeq_two_mul]; exact (hy k).2)
    have hodd_l : Tendsto (fun k ↦ u (φ (k + 1))) atTop (𝓝 l) := by
      have hcomp := hz_lim.comp (strictMono_nat_of_lt_succ fun k : ℕ ↦
        show 2 * k + 1 < 2 * (k + 1) + 1 by omega).tendsto_atTop
      simpa [Function.comp_def, z, interleaveSeq_two_mul_add_one] using hcomp
    have hodd_a : Tendsto (fun k ↦ u (φ (k + 1))) atTop (𝓝 a) :=
      hu_lim.comp (strictMono_nat_of_lt_succ fun k ↦ hφ (Nat.lt_succ_self (k + 1))).tendsto_atTop
    exact haX (tendsto_nhds_unique hodd_l hodd_a ▸ hlX)
  · push Not at hgap_all
    obtain ⟨M, hM⟩ := hgap_all
    have hconn : ∀ n > M, u n ∈ connectedComponentIn X (u M) := by
      intro n hn
      have hsub : Set.Ioo (u M) (u n) ⊆ X := sdiff_eq_empty.mp (hM n hn)
      have hIcc : Set.Icc (u M) (u n) ⊆ X := by
        intro w hw
        rcases eq_or_lt_of_le hw.1 with rfl | hMw
        · exact (hu_mem M).1
        · rcases eq_or_lt_of_le hw.2 with rfl | hwn
          · exact (hu_mem n).1
          · exact hsub ⟨hMw, hwn⟩
      have hcomp_sub : Set.Icc (u M) (u n) ⊆ connectedComponentIn X (u M) :=
        isPreconnected_Icc.subset_connectedComponentIn
          (left_mem_Icc.mpr (hu_mono hn).le) hIcc
      exact hcomp_sub (right_mem_Icc.mpr (hu_mono hn).le)
    have ha_cl : a ∈ closure (connectedComponentIn X (u M)) :=
      mem_closure_of_tendsto hu_lim (eventually_atTop.mpr ⟨M + 1, fun n hn ↦ hconn n (by omega)⟩)
    exact mem_biUnion (hu_mem M).1 ha_cl

/-- For every GCC subspace `X` of `ℝ`, the closure of `X` equals the union of the closures of its
connected components `connectedComponentIn X x` (`x ∈ X`). -/
theorem closure_eq_biUnion_closure_connectedComponentIn {X : Set ℝ} [IsGCCSpace ↥X] :
    closure X = ⋃ x ∈ X, closure (connectedComponentIn X x) := by
  refine Subset.antisymm ?_
    (iUnion₂_subset fun x _ ↦ closure_mono (connectedComponentIn_subset X x))
  intro a ha
  by_cases haX : a ∈ X
  · exact mem_biUnion haX (subset_closure (mem_connectedComponentIn haX))
  · have hsplit : X = (X ∩ Set.Iio a) ∪ (X ∩ Set.Ioi a) := by
      ext y
      simp only [mem_union, mem_inter_iff, mem_Iio, mem_Ioi]
      refine ⟨fun hy ↦ ?_, fun h ↦ h.elim And.left And.left⟩
      rcases lt_trichotomy y a with hlt | rfl | hgt
      · exact Or.inl ⟨hy, hlt⟩
      · exact absurd hy haX
      · exact Or.inr ⟨hy, hgt⟩
    have ha_union : a ∈ closure (X ∩ Set.Iio a) ∪ closure (X ∩ Set.Ioi a) := by
      rwa [← closure_union, ← hsplit]
    rcases ha_union with ha_left | ha_right
    · exact mem_biUnion_closure_connectedComponentIn_of_mem_closure_Iio haX ha_left
    · have : IsGCCSpace ↥(Neg.neg ⁻¹' X) := isGCCSpace_preimage_neg
      have hna_cl : -a ∈ closure ((Neg.neg ⁻¹' X) ∩ Set.Iio (-a)) := by
        have himg : Neg.neg '' (X ∩ Set.Ioi a) = (Neg.neg ⁻¹' X) ∩ Set.Iio (-a) := by
          ext y
          simp only [mem_image, mem_inter_iff, mem_Ioi, mem_preimage, mem_Iio]
          constructor
          · rintro ⟨z, ⟨hzX, haz⟩, rfl⟩
            exact ⟨by simpa using hzX, neg_lt_neg haz⟩
          · rintro ⟨hyX, hy⟩
            exact ⟨-y, ⟨hyX, lt_neg.mp hy⟩, neg_neg y⟩
        rw [← himg]
        exact image_closure_subset_closure_image continuous_neg ⟨a, ha_right, rfl⟩
      have hmem := mem_biUnion_closure_connectedComponentIn_of_mem_closure_Iio
        (X := Neg.neg ⁻¹' X) (by simpa using haX) hna_cl
      obtain ⟨y, hyX, hay⟩ := mem_iUnion₂.mp hmem
      have hconn_sub : Neg.neg '' connectedComponentIn (Neg.neg ⁻¹' X) y ⊆
          connectedComponentIn X (-y) := by
        refine (isPreconnected_connectedComponentIn.image _
          continuous_neg.continuousOn).subset_connectedComponentIn
          ⟨y, mem_connectedComponentIn hyX, rfl⟩ ?_
        rintro _ ⟨z, hz, rfl⟩
        exact connectedComponentIn_subset (Neg.neg ⁻¹' X) y hz
      have ha_img : a ∈ closure (Neg.neg '' connectedComponentIn (Neg.neg ⁻¹' X) y) :=
        image_closure_subset_closure_image continuous_neg ⟨-a, hay, neg_neg a⟩
      exact mem_biUnion hyX (closure_mono hconn_sub ha_img)

/-- For every GCC subspace `X` of `ℝ`, the closure of `X` equals the union over all connected
components `C : ConnectedComponents ↥X` of the closures of the corresponding subsets of `ℝ`. -/
theorem closure_eq_iUnion_closure_connectedComponents {X : Set ℝ} [IsGCCSpace ↥X] :
    closure X =
      ⋃ C : ConnectedComponents ↥X, closure (Subtype.val '' (ConnectedComponents.mk ⁻¹' {C})) := by
  rw [closure_eq_biUnion_closure_connectedComponentIn,
    ← ConnectedComponents.surjective_coe.iUnion_comp]
  ext a
  simp only [mem_iUnion, Subtype.exists]
  refine exists_congr fun x ↦ exists_congr fun hx ↦ ?_
  have heq : Subtype.val '' (ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk ⟨x, hx⟩}) =
      connectedComponentIn X x := by
    rw [show ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk (⟨x, hx⟩ : ↥X)} =
      connectedComponent ⟨x, hx⟩ from connectedComponents_preimage_singleton]
    exact (connectedComponentIn_eq_image hx).symm
  rw [heq]

/-! ### Local connectedness of complements and boundedness sharpness -/

private lemma exists_Ioo_right_subset_or_subset_compl {X : Set ℝ} [IsGCCSpace ↥X] {a : ℝ}
    (ha : a ∈ Xᶜ) :
    ∃ δ > 0, Set.Ioo a (a + δ) ⊆ X ∨ Set.Ioo a (a + δ) ⊆ Xᶜ := by
  have : IsGCCSpace ↥(Neg.neg ⁻¹' X) := isGCCSpace_preimage_neg
  have halt := (isGCCSpace_iff_alternating_monotone_tendsto (Neg.neg ⁻¹' X)).mp inferInstance
  obtain ⟨δ, hδ, hsub⟩ := exists_Ioo_left_subset_or_subset_compl halt (a := -a) (by simpa using ha)
  refine ⟨δ, hδ, ?_⟩
  rcases hsub with hX | hXc
  · refine Or.inl fun y hy ↦ ?_
    have hny : -y ∈ Set.Ioo (-a - δ) (-a) := ⟨by linarith [hy.2], by linarith [hy.1]⟩
    simpa using hX hny
  · refine Or.inr fun y hy ↦ ?_
    have hny : -y ∈ Set.Ioo (-a - δ) (-a) := ⟨by linarith [hy.2], by linarith [hy.1]⟩
    simpa using hXc hny

/-- If `X` is a GCC subspace of `ℝ`, then its complement `Xᶜ` (`ℝ \ X`) is locally connected. -/
theorem locallyConnectedSpace_compl_of_isGCCSpace {X : Set ℝ} [IsGCCSpace ↥X] :
    LocallyConnectedSpace ↥(Xᶜ) := by
  rw [locallyConnectedSpace_iff_connected_subsets]
  intro p U hU
  obtain ⟨ε, hε, hεU⟩ : ∃ ε > 0, Subtype.val ⁻¹' Set.Ioo (p.1 - ε) (p.1 + ε) ⊆ U := by
    rw [nhds_induced, Filter.mem_comap] at hU
    obtain ⟨t, ht, htU⟩ := hU
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp ht
    refine ⟨ε, hε, Subset.trans ?_ htU⟩
    rw [← Real.ball_eq_Ioo]
    exact preimage_mono hball
  have halt := (isGCCSpace_iff_alternating_monotone_tendsto X).mp ‹IsGCCSpace ↥X›
  obtain ⟨δ₁, hδ₁, hleft⟩ := exists_Ioo_left_subset_or_subset_compl halt p.2
  obtain ⟨δ₂, hδ₂, hright⟩ := exists_Ioo_right_subset_or_subset_compl p.2
  let δ : ℝ := min (ε / 2) (min δ₁ δ₂)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (lt_min hδ₁ hδ₂)
  have hδ_le_ε : δ ≤ ε := (min_le_left _ _).trans (half_le_self hε.le)
  have hδ_le₁ : δ ≤ δ₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_le₂ : δ ≤ δ₂ := (min_le_right _ _).trans (min_le_right _ _)
  let S : Set ℝ := Set.Ioo (p.1 - δ) (p.1 + δ) ∩ Xᶜ
  have hS_ord : S.OrdConnected := by
    refine ordConnected_iff.mpr fun u hu v hv huv w hw ↦ ⟨⟨?_, ?_⟩, ?_⟩
    · exact hu.1.1.trans_le hw.1
    · exact hw.2.trans_lt hv.1.2
    · rcases lt_trichotomy w p.1 with hlt | rfl | hgt
      · have hu_left : u ∈ Set.Ioo (p.1 - δ₁) p.1 :=
          ⟨by linarith [hu.1.1], hw.1.trans_lt hlt⟩
        have hw_left : w ∈ Set.Ioo (p.1 - δ₁) p.1 :=
          ⟨by linarith [hu.1.1, hw.1], hlt⟩
        rcases hleft with hX | hXc
        · exact absurd (hX hu_left) hu.2
        · exact hXc hw_left
      · exact p.2
      · have hv_right : v ∈ Set.Ioo p.1 (p.1 + δ₂) :=
          ⟨hgt.trans_le hw.2, by linarith [hv.1.2]⟩
        have hw_right : w ∈ Set.Ioo p.1 (p.1 + δ₂) :=
          ⟨hgt, by linarith [hv.1.2, hw.2]⟩
        rcases hright with hX | hXc
        · exact absurd (hX hv_right) hv.2
        · exact hXc hw_right
  let V : Set ↥(Xᶜ) := Subtype.val ⁻¹' Set.Ioo (p.1 - δ) (p.1 + δ)
  have hV_nhds : V ∈ 𝓝 p :=
    (isOpen_Ioo.preimage continuous_subtype_val).mem_nhds ⟨by linarith, by linarith⟩
  have hV_sub : V ⊆ U := by
    refine Subset.trans (preimage_mono ?_) hεU
    exact fun y hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hV_pre : IsPreconnected V := by
    have : PreconnectedSpace ↥S :=
      Subtype.preconnectedSpace (isPreconnected_iff_ordConnected.mpr hS_ord)
    let inc : ↥S → ↥(Xᶜ) := fun y ↦ ⟨y.1, y.2.2⟩
    have hinc : Continuous inc := continuous_subtype_val.subtype_mk _
    have himg : inc '' Set.univ = V := by
      ext z
      simp only [mem_image, mem_univ, true_and, Subtype.exists, V, S, mem_preimage, mem_inter_iff]
      exact ⟨fun ⟨y, hy, heq⟩ ↦ heq ▸ hy.1, fun hz ↦ ⟨z.1, ⟨hz, z.2⟩, Subtype.ext rfl⟩⟩
    rw [← himg]
    exact isPreconnected_univ.image inc hinc.continuousOn
  exact ⟨V, hV_nhds, hV_pre, hV_sub⟩

/-- If `X` is a bounded subspace of `ℝ` whose complement `Xᶜ` (`ℝ \ X`) is locally connected, then
`X` is a GCC space. -/
theorem isGCCSpace_of_isBounded_locallyConnectedSpace_compl {X : Set ℝ}
    (hbdd : Bornology.IsBounded X) [LocallyConnectedSpace ↥(Xᶜ)] :
    IsGCCSpace ↥X := by
  rw [isGCCSpace_iff_alternating_monotone_tendsto]
  intro x hmono hodd heven
  obtain ⟨B_low, hB_low⟩ := hbdd.bddBelow
  obtain ⟨B_up, hB_up⟩ := hbdd.bddAbove
  have hmem_of_tendsto : ∀ {l : ℝ}, Tendsto x atTop (𝓝 l) →
      (∀ n, x (2 * n + 1) ∈ Set.Icc (min (x (2 * n)) l) (max (x (2 * n)) l)) → l ∈ X := by
    intro l hl hbetw
    by_contra hlX
    let p : ↥(Xᶜ) := ⟨l, hlX⟩
    have hopen_comp : IsOpen (connectedComponent p) := isOpen_connectedComponent
    have hq_lim : Tendsto (fun n ↦ (⟨x (2 * n), heven n⟩ : ↥(Xᶜ))) atTop (𝓝 p) :=
      tendsto_subtype_rng.mpr
        (hl.comp (strictMono_nat_of_lt_succ fun n : ℕ ↦ by omega).tendsto_atTop)
    obtain ⟨N, hN⟩ := (hq_lim.eventually (hopen_comp.mem_nhds mem_connectedComponent)).exists
    have hord : (Subtype.val '' connectedComponent p).OrdConnected :=
      isPreconnected_iff_ordConnected.mp
        (isPreconnected_connectedComponent.image _ continuous_subtype_val.continuousOn)
    have hx2N : x (2 * N) ∈ Subtype.val '' connectedComponent p := ⟨⟨x (2 * N), heven N⟩, hN, rfl⟩
    have hxl : l ∈ Subtype.val '' connectedComponent p := ⟨p, mem_connectedComponent, rfl⟩
    have hxodd_mem : x (2 * N + 1) ∈ Subtype.val '' connectedComponent p :=
      hord.uIcc_subset hx2N hxl (hbetw N)
    obtain ⟨z, -, hz_eq⟩ := hxodd_mem
    exact z.2 (hz_eq ▸ hodd N)
  rcases hmono with hm | ha
  · have hbdd_range : BddAbove (Set.range x) := by
      refine ⟨B_up, ?_⟩
      rintro _ ⟨k, rfl⟩
      exact (hm (show k ≤ 2 * k + 1 by omega)).trans (hB_up (hodd k))
    have hl : Tendsto x atTop (𝓝 (⨆ k, x k)) := tendsto_atTop_ciSup hm hbdd_range
    refine ⟨⨆ k, x k, hmem_of_tendsto hl fun n ↦ ?_, hl⟩
    have hle1 : x (2 * n) ≤ x (2 * n + 1) := hm (Nat.le_succ _)
    have hle2 : x (2 * n + 1) ≤ ⨆ k, x k := le_ciSup hbdd_range (2 * n + 1)
    rw [min_eq_left (hle1.trans hle2), max_eq_right (hle1.trans hle2)]
    exact ⟨hle1, hle2⟩
  · have hbdd_range : BddBelow (Set.range x) := by
      refine ⟨B_low, ?_⟩
      rintro _ ⟨k, rfl⟩
      exact (hB_low (hodd k)).trans (ha (show k ≤ 2 * k + 1 by omega))
    have hl : Tendsto x atTop (𝓝 (⨅ k, x k)) := tendsto_atTop_ciInf ha hbdd_range
    refine ⟨⨅ k, x k, hmem_of_tendsto hl fun n ↦ ?_, hl⟩
    have hge1 : x (2 * n + 1) ≤ x (2 * n) := ha (Nat.le_succ _)
    have hge2 : (⨅ k, x k) ≤ x (2 * n + 1) := ciInf_le hbdd_range (2 * n + 1)
    rw [min_eq_right (hge2.trans hge1), max_eq_left (hge2.trans hge1)]
    exact ⟨hge2, hge1⟩

/-- The union `⋃ n : ℕ, (1 / (n + 2), 1 / (n + 1))` of open harmonic intervals in `(0, 1)`
(omitting the limit point `0`). -/
noncomputable def openHarmonicUnion : Set ℝ :=
  ⋃ n : ℕ, Set.Ioo (1 / ((n : ℝ) + 2)) (1 / ((n : ℝ) + 1))

/-- Definitional unfolding of `Papers.arxiv_2404_04203.openHarmonicUnion`. -/
theorem openHarmonicUnion_def :
    openHarmonicUnion = ⋃ n : ℕ, Set.Ioo (1 / ((n : ℝ) + 2)) (1 / ((n : ℝ) + 1)) := by
  rfl

/-- Membership characterization for `Papers.arxiv_2404_04203.openHarmonicUnion`. -/
@[simp, grind =]
theorem mem_openHarmonicUnion {x : ℝ} :
    x ∈ openHarmonicUnion ↔ ∃ n : ℕ, 1 / ((n : ℝ) + 2) < x ∧ x < 1 / ((n : ℝ) + 1) := by
  simp [openHarmonicUnion_def]

/-- The open harmonic union `Papers.arxiv_2404_04203.openHarmonicUnion` is a bounded subset of
`ℝ`. -/
theorem isBounded_openHarmonicUnion : Bornology.IsBounded openHarmonicUnion := by
  refine (Metric.isBounded_Icc (0 : ℝ) 1).subset fun x hx ↦ ?_
  obtain ⟨n, h1, h2⟩ := mem_openHarmonicUnion.mp hx
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
  have hle1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  exact ⟨(hpos.trans h1).le, (h2.trans_le hle1).le⟩

/-- The set difference `openHarmonicUnion \ Set.univ` (`X \ ℝ`) is empty and hence locally
connected. -/
theorem locallyConnectedSpace_openHarmonicUnion_sdiff_univ :
    LocallyConnectedSpace ↥(openHarmonicUnion \ Set.univ) :=
  locallyConnectedSpace_iff_subsets_isOpen_isConnected.mpr fun ⟨_, hx⟩ ↦
    False.elim (hx.2 (mem_univ _))

/-- The open harmonic union `Papers.arxiv_2404_04203.openHarmonicUnion` is not a GCC space, since
its constituent open
intervals form an infinite pairwise disjoint nonempty open cover. -/
theorem not_isGCCSpace_openHarmonicUnion : ¬ IsGCCSpace ↥openHarmonicUnion := by
  rw [isGCCSpace_iff_not_exists_nat_disjoint_open_cover]
  push Not
  let U : ℕ → Set ↥openHarmonicUnion :=
    fun n ↦ Subtype.val ⁻¹' Set.Ioo (1 / ((n : ℝ) + 2)) (1 / ((n : ℝ) + 1))
  refine ⟨U, fun n ↦ ⟨isOpen_Ioo.preimage continuous_subtype_val, ?_⟩, ?_, ?_⟩
  · have hlt : 1 / ((n : ℝ) + 2) < 1 / ((n : ℝ) + 1) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    let mid : ℝ := (1 / ((n : ℝ) + 2) + 1 / ((n : ℝ) + 1)) / 2
    have hmid : mid ∈ Set.Ioo (1 / ((n : ℝ) + 2)) (1 / ((n : ℝ) + 1)) :=
      ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
    exact ⟨⟨mid, mem_openHarmonicUnion.mpr ⟨n, hmid⟩⟩, hmid⟩
  · intro m n hmn
    rcases lt_or_gt_of_ne hmn with hlt | hgt
    · refine disjoint_left.mpr fun z hzm hzn ↦ ?_
      have hmn_nat : m + 2 ≤ n + 1 := by omega
      have hmn_le : (m : ℝ) + 2 ≤ (n : ℝ) + 1 := by exact_mod_cast hmn_nat
      have hdiv_le : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 2) :=
        one_div_le_one_div_of_le (by positivity) hmn_le
      exact lt_irrefl z.1 ((hzn.2.trans_le hdiv_le).trans hzm.1)
    · refine disjoint_left.mpr fun z hzm hzn ↦ ?_
      have hnm_nat : n + 2 ≤ m + 1 := by omega
      have hnm_le : (n : ℝ) + 2 ≤ (m : ℝ) + 1 := by exact_mod_cast hnm_nat
      have hdiv_le : 1 / ((m : ℝ) + 1) ≤ 1 / ((n : ℝ) + 2) :=
        one_div_le_one_div_of_le (by positivity) hnm_le
      exact lt_irrefl z.1 ((hzm.2.trans_le hdiv_le).trans hzn.1)
  · refine eq_univ_iff_forall.mpr fun z ↦ ?_
    obtain ⟨n, hn⟩ := mem_openHarmonicUnion.mp z.2
    exact mem_iUnion.mpr ⟨n, hn⟩

/-- The complement `openHarmonicUnionᶜ` (`ℝ \ openHarmonicUnion`) is not locally connected. -/
theorem not_locallyConnectedSpace_compl_openHarmonicUnion :
    ¬ LocallyConnectedSpace ↥(openHarmonicUnionᶜ) :=
  fun _ ↦ not_isGCCSpace_openHarmonicUnion
    (isGCCSpace_of_isBounded_locallyConnectedSpace_compl isBounded_openHarmonicUnion)

/-- There exists a bounded subspace `X` of `ℝ` such that `X \ Set.univ` (`X \ ℝ`) is locally
connected while `X` is not a GCC space. -/
theorem exists_bounded_locallyConnected_sdiff_univ_not_isGCCSpace :
    ∃ X : Set ℝ,
      Bornology.IsBounded X ∧ LocallyConnectedSpace ↥(X \ Set.univ) ∧ ¬ IsGCCSpace ↥X :=
  ⟨openHarmonicUnion, isBounded_openHarmonicUnion,
    locallyConnectedSpace_openHarmonicUnion_sdiff_univ, not_isGCCSpace_openHarmonicUnion⟩

/-- The complement `(Set.range ((↑) : ℤ → ℝ))ᶜ` (`ℝ \ ℤ`) is locally connected. -/
theorem locallyConnectedSpace_compl_range_int :
    LocallyConnectedSpace ↥((Set.range ((↑) : ℤ → ℝ))ᶜ) := by
  have : LocallyConnectedSpace ℝ :=
    locallyConnectedSpace_of_connected_bases
      (fun x ε ↦ Set.Ioo (x - ε) (x + ε)) (fun _ ε ↦ 0 < ε)
      nhds_basis_Ioo_pos fun _ _ _ ↦ isPreconnected_Ioo
  exact Int.isClosedEmbedding_coe_real.isClosed_range.isOpen_compl.locallyConnectedSpace

/-- The integer subspace `Set.range ((↑) : ℤ → ℝ)` of `ℝ` is not a GCC space, showing that
boundedness cannot be dropped from
`Papers.arxiv_2404_04203.isGCCSpace_of_isBounded_locallyConnectedSpace_compl`. -/
theorem not_isGCCSpace_range_int : ¬ IsGCCSpace ↥(Set.range ((↑) : ℤ → ℝ)) := by
  rw [isGCCSpace_iff_alternating_monotone_tendsto]
  push Not
  let x : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1) / 2
  refine ⟨x, Or.inl fun a b hab ↦ ?_, fun n ↦ ?_, fun n ↦ ?_, fun l _ hlim ↦ ?_⟩
  · have hab' : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab
    dsimp only [x]
    linarith
  · refine ⟨(n : ℤ) + 1, ?_⟩
    dsimp only [x]
    push_cast
    ring
  · rintro ⟨z, hz⟩
    dsimp only [x] at hz
    push_cast at hz
    have h2 : (2 * z : ℝ) = (2 * (n : ℤ) + 1 : ℝ) := by
      push_cast
      linarith
    have h2z : 2 * z = 2 * (n : ℤ) + 1 := by exact_mod_cast h2
    omega
  · have hunb : Tendsto x atTop atTop := by
      refine tendsto_atTop.mpr fun B ↦ eventually_atTop.mpr ?_
      obtain ⟨N, hN⟩ := exists_nat_gt (2 * B)
      refine ⟨N, fun k hk ↦ ?_⟩
      have hkN : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
      dsimp only [x]
      linarith
    exact not_tendsto_nhds_of_tendsto_atTop hunb l hlim

/-! ### Continuous real-valued images of arbitrary GCC spaces -/

/-- If `f : X → ℝ` is continuous on a GCC space `X` and `a : ℝ` is a least upper bound of
`Set.range f`, then either `a ∈ Set.range f` or `(a - ε, a) ⊆ Set.range f` for some `ε > 0`. -/
theorem IsGCCSpace.isLUB_mem_range_or_exists_Ioo_subset {X : Type*} [TopologicalSpace X]
    [IsGCCSpace X] {f : X → ℝ} (hf : Continuous f) {a : ℝ} (ha : IsLUB (Set.range f) a) :
    a ∈ Set.range f ∨ ∃ ε > 0, Set.Ioo (a - ε) a ⊆ Set.range f := by
  by_cases hmem : a ∈ Set.range f
  · exact Or.inl hmem
  · have : IsGCCSpace ↥(Set.range f) := IsGCCSpace.range hf
    have halt := (isGCCSpace_iff_alternating_monotone_tendsto (Set.range f)).mp inferInstance
    obtain ⟨ε, hε, hsub⟩ := exists_Ioo_left_subset_or_subset_compl halt hmem
    rcases hsub with hrange | hcompl
    · exact Or.inr ⟨ε, hε, hrange⟩
    · exfalso
      have hub : a - ε ∈ upperBounds (Set.range f) := by
        intro y hy
        have hya : y < a := lt_of_le_of_ne (ha.1 hy) fun heq ↦ hmem (heq ▸ hy)
        by_contra hgt
        push Not at hgt
        exact hcompl ⟨hgt, hya⟩ hy
      linarith [ha.2 hub]

/-- If `f : X → ℝ` is continuous on a nonempty GCC space `X` and `Set.range f` is bounded above,
then `sSup (Set.range f)` either belongs to `Set.range f` or admits `(sSup (Set.range f) - ε,
sSup (Set.range f)) ⊆ Set.range f` for some `ε > 0`. -/
theorem IsGCCSpace.sSup_mem_range_or_exists_Ioo_subset {X : Type*} [TopologicalSpace X]
    [Nonempty X] [IsGCCSpace X] {f : X → ℝ} (hf : Continuous f) (hbdd : BddAbove (Set.range f)) :
    sSup (Set.range f) ∈ Set.range f ∨
      ∃ ε > 0, Set.Ioo (sSup (Set.range f) - ε) (sSup (Set.range f)) ⊆ Set.range f :=
  IsGCCSpace.isLUB_mem_range_or_exists_Ioo_subset hf (isLUB_csSup (Set.range_nonempty f) hbdd)

/-- If `f : X → ℝ` is continuous on a GCC space `X` and `a : ℝ` is a greatest lower bound of
`Set.range f`, then either `a ∈ Set.range f` or `(a, a + ε) ⊆ Set.range f` for some `ε > 0`. -/
theorem IsGCCSpace.isGLB_mem_range_or_exists_Ioo_subset {X : Type*} [TopologicalSpace X]
    [IsGCCSpace X] {f : X → ℝ} (hf : Continuous f) {a : ℝ} (ha : IsGLB (Set.range f) a) :
    a ∈ Set.range f ∨ ∃ ε > 0, Set.Ioo a (a + ε) ⊆ Set.range f := by
  have hneg_lub : IsLUB (Set.range (fun x ↦ -f x)) (-a) := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨x, rfl⟩
      linarith [ha.1 (mem_range_self x)]
    · intro b hb
      have hlb : -b ∈ lowerBounds (Set.range f) := by
        rintro _ ⟨x, rfl⟩
        have hbx : -f x ≤ b := hb (mem_range_self x)
        linarith
      linarith [ha.2 hlb]
  rcases IsGCCSpace.isLUB_mem_range_or_exists_Ioo_subset hf.neg hneg_lub with ⟨x, hx⟩ | ⟨ε, hε, h⟩
  · exact Or.inl ⟨x, neg_inj.mp hx⟩
  · refine Or.inr ⟨ε, hε, fun y hy ↦ ?_⟩
    have hny : -y ∈ Set.Ioo (-a - ε) (-a) := ⟨by linarith [hy.2], by linarith [hy.1]⟩
    obtain ⟨x, hx⟩ := h hny
    exact ⟨x, neg_inj.mp hx⟩

/-- If `f : X → ℝ` is continuous on a nonempty GCC space `X` and `Set.range f` is bounded below,
then `sInf (Set.range f)` either belongs to `Set.range f` or admits `(sInf (Set.range f),
sInf (Set.range f) + ε) ⊆ Set.range f` for some `ε > 0`. -/
theorem IsGCCSpace.sInf_mem_range_or_exists_Ioo_subset {X : Type*} [TopologicalSpace X]
    [Nonempty X] [IsGCCSpace X] {f : X → ℝ} (hf : Continuous f) (hbdd : BddBelow (Set.range f)) :
    sInf (Set.range f) ∈ Set.range f ∨
      ∃ ε > 0, Set.Ioo (sInf (Set.range f)) (sInf (Set.range f) + ε) ⊆ Set.range f :=
  IsGCCSpace.isGLB_mem_range_or_exists_Ioo_subset hf (isGLB_csInf (Set.range_nonempty f) hbdd)

private lemma exists_Ici_subset_range_of_not_bddAbove {X : Type*} [TopologicalSpace X]
    [IsGCCSpace X] {f : X → ℝ} (hf : Continuous f) (hunb : ¬ BddAbove (Set.range f)) :
    ∃ a : ℝ, Set.Ici a ⊆ Set.range f := by
  by_contra hno
  push Not at hno
  have hcompl : ∀ b : ℝ, ∃ y > b, y ∈ (Set.range f)ᶜ := by
    intro b
    obtain ⟨y, hy_ge, hy_not⟩ := not_subset.mp (hno (b + 1))
    exact ⟨y, by linarith [mem_Ici.mp hy_ge], hy_not⟩
  have hrange : ∀ b : ℝ, ∃ x > b, x ∈ Set.range f := by
    intro b
    rw [BddAbove, Set.Nonempty] at hunb
    push Not at hunb
    have hnot_ub := hunb b
    rw [mem_upperBounds] at hnot_ub
    push Not at hnot_ub
    obtain ⟨x, hx, hbx⟩ := hnot_ub
    exact ⟨x, hbx, hx⟩
  classical
  choose fR hfR_gt hfR_mem using hrange
  choose fRc hfRc_gt hfRc_mem using hcompl
  let step := recAltSeq (fRc 0)
    (fun k prev ↦ fRc (max prev (k : ℝ))) (fun k prev ↦ fR (max prev (k : ℝ)))
  have hstrict : StrictMono step := strictMono_nat_of_lt_succ fun k ↦ by
    dsimp only [step, recAltSeq]
    split_ifs <;> [exact (le_max_left _ _).trans_lt (hfRc_gt _);
      exact (le_max_left _ _).trans_lt (hfR_gt _)]
  have hodd : ∀ n, step (2 * n + 1) ∈ Set.range f := fun n ↦ by
    dsimp only [step]; rw [recAltSeq_two_mul_add_one]; exact hfR_mem _
  have heven : ∀ n, step (2 * n) ∈ (Set.range f)ᶜ := by
    rintro (_ | n)
    · exact hfRc_mem 0
    · dsimp only [step]; rw [recAltSeq_two_mul_succ]; exact hfRc_mem _
  have : IsGCCSpace ↥(Set.range f) := IsGCCSpace.range hf
  obtain ⟨l, -, hlim⟩ :=
    (isGCCSpace_iff_alternating_monotone_tendsto (Set.range f)).mp inferInstance
      step (Or.inl hstrict.monotone) hodd heven
  have htop : Tendsto step atTop atTop := by
    refine tendsto_atTop.mpr fun B ↦ eventually_atTop.mpr ?_
    obtain ⟨N, hN⟩ := exists_nat_gt B
    refine ⟨N + 1, fun k hk ↦ ?_⟩
    cases k with
    | zero => omega
    | succ m =>
      have hm : (N : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (by omega)
      have hgt : (m : ℝ) < step (m + 1) := by
        dsimp only [step]
        rw [recAltSeq_succ]
        split_ifs
        · exact (le_max_right _ _).trans_lt (hfRc_gt _)
        · exact (le_max_right _ _).trans_lt (hfR_gt _)
      linarith
  exact not_tendsto_nhds_of_tendsto_atTop htop l hlim

/-- If `f : X → ℝ` is continuous on a GCC space `X` and `Set.range f` is unbounded, then
`Set.range f` contains a closed ray `[a, +∞)` or `(-∞, a]`. -/
theorem IsGCCSpace.exists_Ici_or_Iic_subset_range {X : Type*} [TopologicalSpace X]
    [IsGCCSpace X] {f : X → ℝ} (hf : Continuous f) (hunb : ¬ Bornology.IsBounded (Set.range f)) :
    (∃ a : ℝ, Set.Ici a ⊆ Set.range f) ∨ (∃ a : ℝ, Set.Iic a ⊆ Set.range f) := by
  rw [isBounded_iff_bddBelow_bddAbove, not_and_or] at hunb
  rcases hunb with hnb_low | hnb_up
  · refine Or.inr ?_
    have hnb_neg : ¬ BddAbove (Set.range (fun x ↦ -f x)) := by
      intro ⟨B, hB⟩
      refine hnb_low ⟨-B, ?_⟩
      rintro _ ⟨x, rfl⟩
      have hBx : -f x ≤ B := hB (mem_range_self x)
      linarith
    obtain ⟨a, ha⟩ := exists_Ici_subset_range_of_not_bddAbove hf.neg hnb_neg
    refine ⟨-a, fun y hy ↦ ?_⟩
    obtain ⟨x, hx⟩ := ha (show a ≤ -y by linarith [mem_Iic.mp hy])
    exact ⟨x, neg_inj.mp hx⟩
  · exact Or.inl (exists_Ici_subset_range_of_not_bddAbove hf hnb_up)

/-- If `f : X → ℝ` is continuous on a GCC space `X` and `Set.range f` is unbounded, then
`Set.range f` contains an open unbounded interval `(a, +∞)` or `(-∞, a)`. -/
theorem IsGCCSpace.exists_unbounded_interval_subset_range {X : Type*} [TopologicalSpace X]
    [IsGCCSpace X] {f : X → ℝ} (hf : Continuous f) (hunb : ¬ Bornology.IsBounded (Set.range f)) :
    (∃ a : ℝ, Set.Ioi a ⊆ Set.range f) ∨ (∃ a : ℝ, Set.Iio a ⊆ Set.range f) := by
  rcases IsGCCSpace.exists_Ici_or_Iic_subset_range hf hunb with ⟨a, ha⟩ | ⟨a, ha⟩
  · exact Or.inl ⟨a, Ioi_subset_Ici_self.trans ha⟩
  · exact Or.inr ⟨a, Iio_subset_Iic_self.trans ha⟩

end Papers.arxiv_2404_04203
