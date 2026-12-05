module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Allen Alexander, Bryan Dawson,
   "Hyperreal differentiation with an idempotent ultrafilter", arXiv:2411.14689,
   https://arxiv.org/abs/2411.14689v1, DOI: https://doi.org/10.4115/jla.2024.16.6. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_14689.IteratedFiniteDeriv

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Set.Finite.Basic

/-!
# Subsection 4.1: An Alternate Proof and Strengthening of Hindman's Theorem

Formalization of Subsection 4.1 (*An alternate proof and strengthening of Hindman's theorem*,
lines 915–1021) of Samuel Allen Alexander and Bryan Dawson, *"Hyperreal differentiation with an
idempotent ultrafilter"* (`arXiv:2411.14689`), in Lean with standard Lean axioms.

This module formalizes the finite-calculus proof of Hindman's theorem via well-definedness of the
hyperreal finite derivative `hyperFiniteDeriv` over an idempotent ultrafilter `q` on `ℕ+`, together
with the strengthening exhibiting `Ω = [n ↦ n]` as a universal Hindman number:

1. **Finite-family shift lemma**: if finitely many sequences
   `F i : ℕ+ → ℝ` satisfy `[F i]_q = c`, then for every bound `N : ℕ+` there exists `n > N` such
   that `[m ↦ F i (n + m)]_q = c` and `F i n = c` for all `i`.
2. **Hindman's theorem**: every finite-range function `f : ℕ+ → ℝ` is
   constant on all nonempty finite sums of some infinite subset `S ⊆ ℕ+`.
3. **`Ω` as universal Hindman number**: extending `f : ℕ+ → ℝ` to `PNatHyperreal q` (both via
   canonical zero-padding `pnatSeqExt q f` and via any extension `F : ℝ → ℝ` agreeing with `f` on
   `ℕ+`), every finite-range `f` admits `c : ℝ` and an infinite `S ⊆ ℕ+` such that `*f(∑ X) = c`
   for every nonempty finite `X ⊆ S ∪ {Ω}`.

## Main declarations

- `Papers.arxiv_2411_14689.pnatSum`, `Papers.arxiv_2411_14689.pnatSum_def`,
  `Papers.arxiv_2411_14689.coe_pnatSum`, `Papers.arxiv_2411_14689.natCast_pnatSum`,
  `Papers.arxiv_2411_14689.pnatSum_singleton`, `Papers.arxiv_2411_14689.pnatSum_insert`:
  positive-integer sum of a nonempty finite subset of `ℕ+`.
- `Papers.arxiv_2411_14689.exists_gt_forall_shift_eq`,
  `Papers.arxiv_2411_14689.exists_gt_forall_fin_shift_eq`: arbitrarily large monochromatic
  shifts for finite families of sequences with equal hyperreal germ.
- `Papers.arxiv_2411_14689.hindman_finite_range`,
  `Papers.arxiv_2411_14689.hindman_finite_range_fs`: Hindman's theorem for finite-range
  functions on `ℕ+`.
- `Papers.arxiv_2411_14689.extendPNatToReal`, `Papers.arxiv_2411_14689.extendPNatToReal_def`,
  `Papers.arxiv_2411_14689.extendPNatToReal_pnatCast`,
  `Papers.arxiv_2411_14689.extendPNatToReal_of_not_exists`,
  `Papers.arxiv_2411_14689.pnatSeqExt`, `Papers.arxiv_2411_14689.pnatSeqExt_def`,
  `Papers.arxiv_2411_14689.pnatSeqExt_natCast`,
  `Papers.arxiv_2411_14689.pnatSeqExt_add_omegaPNat`,
  `Papers.arxiv_2411_14689.isQAeOmegaPeriodic_iff_pnatSeqExt`,
  `Papers.arxiv_2411_14689.pnatSeqExt_omegaPNat`: nonstandard extension of sequences `ℕ+ → ℝ`,
  bridge with `IsQAeOmegaPeriodic`, and agreement with arbitrary real extensions on `ℕ+`,
  `ℕ+ + Ω`, and `Ω`.
- `Papers.arxiv_2411_14689.universal_hindman_omega`,
  `Papers.arxiv_2411_14689.exists_gt_forall_shift_pnatSeqExt_eq`: `Ω` as a universal Hindman
  number.

## Source correspondence

- `main.tex` (`\subsection{An alternate proof and strengthening of
  Hindman's theorem}`, lines 915–1021):
  - `\label{hindmanlemma}`: `exists_gt_forall_shift_eq`, `exists_gt_forall_fin_shift_eq`,
    `exists_gt_forall_shift_pnatSeqExt_eq`.
  - `\label{hindmanthm}`: `pnatSum`, `hindman_finite_range`, `hindman_finite_range_fs`.
  - Theorem (`\Omega` as universal Hindman number, lines 991–1010): `extendPNatToReal`,
    `pnatSeqExt`, `isQAeOmegaPeriodic_iff_pnatSeqExt`, `universal_hindman_omega`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2411_14689

/-! ### Finite Sums of Positive Integers -/

/-- The sum of a nonempty finite set of positive integers as a positive integer. -/
@[expose]
def pnatSum (X : Finset ℕ+) (hX : X.Nonempty) : ℕ+ :=
  ⟨∑ n ∈ X, (n : ℕ), Finset.sum_pos (fun n _ ↦ n.pos) hX⟩

/-- Definitional unfolding of `pnatSum`. -/
theorem pnatSum_def (X : Finset ℕ+) (hX : X.Nonempty) :
    pnatSum X hX = ⟨∑ n ∈ X, (n : ℕ), Finset.sum_pos (fun n _ ↦ n.pos) hX⟩ :=
  rfl

/-- Coercion of `pnatSum X hX` to `ℕ` equals the natural-number sum over `X`. -/
@[simp, grind =]
theorem coe_pnatSum (X : Finset ℕ+) (hX : X.Nonempty) :
    (pnatSum X hX : ℕ) = ∑ n ∈ X, (n : ℕ) :=
  rfl

/-- Cast of `pnatSum X hX` to `ℝ` equals the real sum over `X`. -/
@[grind =]
theorem natCast_pnatSum (X : Finset ℕ+) (hX : X.Nonempty) :
    ((pnatSum X hX : ℕ+) : ℝ) = ∑ n ∈ X, (n : ℝ) := by
  rw [coe_pnatSum, Nat.cast_sum]

/-- The positive-integer sum of a singleton `{a}` is `a`. -/
@[simp]
theorem pnatSum_singleton (a : ℕ+) :
    pnatSum {a} (Finset.singleton_nonempty a) = a := by
  apply PNat.eq
  simp

/-- Insertion law for `pnatSum` when `a ∉ X` and `X` is nonempty. -/
theorem pnatSum_insert {a : ℕ+} {X : Finset ℕ+} (ha : a ∉ X) (hX : X.Nonempty) :
    pnatSum (insert a X) (Finset.insert_nonempty a X) = a + pnatSum X hX := by
  apply PNat.eq
  simp [Finset.sum_insert ha]

private def pnatFinsetSum {ι : Type*} (I : Finset ι) (g : ι → ℕ+) (hI : I.Nonempty) : ℕ+ :=
  ⟨∑ i ∈ I, (g i : ℕ), Finset.sum_pos (fun i _ ↦ (g i).pos) hI⟩

private lemma pnatFinsetSum_image {ι κ : Type*} [DecidableEq κ]
    {I : Finset ι} {φ : ι → κ} (hφ : Set.InjOn φ I) (g : κ → ℕ+) (hI : I.Nonempty) :
    pnatFinsetSum (I.image φ) g (hI.image φ) = pnatFinsetSum I (g ∘ φ) hI := by
  apply PNat.eq
  exact Finset.sum_image hφ

private def addShift (s : Option ℕ+) (m : ℕ+) : ℕ+ :=
  match s with
  | none => m
  | some a => a + m

private lemma addShift_add (s : Option ℕ+) (a m : ℕ+) :
    addShift s a + m = addShift s (a + m) := by
  cases s with
  | none => rfl
  | some b => exact add_assoc b a m

private def optSum {ι : Type*} (I : Finset ι) (g : ι → ℕ+) : Option ℕ+ :=
  by
    classical
    exact if hI : I.Nonempty then some (pnatFinsetSum I g hI) else none

private lemma optSum_empty {ι : Type*} (g : ι → ℕ+) :
    optSum (∅ : Finset ι) g = none := by
  classical
  simp [optSum]

private lemma optSum_of_nonempty {ι : Type*} {I : Finset ι} (hI : I.Nonempty) (g : ι → ℕ+) :
    optSum I g = some (pnatFinsetSum I g hI) := by
  classical
  simp [optSum, hI]

private lemma optSum_congr {ι : Type*} {I : Finset ι} {g₁ g₂ : ι → ℕ+}
    (h : ∀ i ∈ I, g₁ i = g₂ i) : optSum I g₁ = optSum I g₂ := by
  classical
  by_cases hI : I.Nonempty
  · rw [optSum_of_nonempty hI, optSum_of_nonempty hI]
    congr 1
    apply PNat.eq
    exact Finset.sum_congr rfl fun i hi ↦ congrArg (fun n : ℕ+ ↦ (n : ℕ)) (h i hi)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hI, optSum_empty, optSum_empty]

private lemma pnatFinsetSum_insert_eq_addShift {ι : Type*} [DecidableEq ι]
    {I : Finset ι} {k : ι} (hk : k ∉ I) (g : ι → ℕ+) :
    pnatFinsetSum (insert k I) g (Finset.insert_nonempty k I) =
      addShift (optSum I g) (g k) := by
  by_cases hI : I.Nonempty
  · rw [optSum_of_nonempty hI, addShift]
    apply PNat.eq
    change ∑ i ∈ insert k I, (g i : ℕ) = (∑ i ∈ I, (g i : ℕ)) + (g k : ℕ)
    rw [Finset.sum_insert hk, add_comm]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hI, optSum_empty, addShift]
    apply PNat.eq
    simp [pnatFinsetSum]

private lemma addShift_optSum_insert {ι : Type*} [DecidableEq ι]
    {I : Finset ι} {k : ι} (hk : k ∉ I) (g : ι → ℕ+) (m : ℕ+) :
    addShift (optSum (insert k I) g) m = addShift (optSum I g) (g k + m) := by
  rw [optSum_of_nonempty (Finset.insert_nonempty k I), addShift,
    pnatFinsetSum_insert_eq_addShift hk, addShift_add]

private lemma optSum_image {ι κ : Type*} [DecidableEq κ]
    {I : Finset ι} {φ : ι → κ} (hφ : Set.InjOn φ I) (g : κ → ℕ+) :
    optSum (I.image φ) g = optSum I (g ∘ φ) := by
  by_cases hI : I.Nonempty
  · rw [optSum_of_nonempty (hI.image φ), optSum_of_nonempty hI, pnatFinsetSum_image hφ g hI]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hI, Finset.image_empty, optSum_empty, optSum_empty]

/-! ### Finite-Family Shift Lemma and Hindman's Theorem -/

private lemma Ioi_mem_of_isFree {q : Ultrafilter ℕ+} (hq : Ultrafilter.IsFree q) (N : ℕ+) :
    Set.Ioi N ∈ q := by
  have hfin : ((Set.Ioi N)ᶜ : Set ℕ+).Finite := by
    refine ((Finset.Iic (N : ℕ)).finite_toSet.preimage Subtype.val_injective.injOn).subset ?_
    intro n hn
    have hle : (n : ℕ) ≤ (N : ℕ) := not_lt.mp hn
    exact Finset.mem_coe.mpr (Finset.mem_Iic.mpr hle)
  have hmem : Set.Ioi N ∈ Filter.cofinite := by
    simpa using hfin.compl_mem_cofinite
  exact (Ultrafilter.isFree_iff q).mp hq hmem

/-- For an idempotent ultrafilter `q` on `ℕ+`, if finitely many sequences `F i : ℕ+ → ℝ` satisfy
`[F i]_q = c`, then there exist arbitrarily large `n : ℕ+` such that `[m ↦ F i (n + m)]_q = c`
and `F i n = c` for every `i`. -/
theorem exists_gt_forall_shift_eq {q : Ultrafilter ℕ+} (hq : IsIdempotentPNat q)
    {c : ℝ} {ι : Type*} [Finite ι] (F : ι → ℕ+ → ℝ)
    (hF : ∀ i : ι, ofPNatFun q (F i) = Filter.Germ.ofReal q c) (N : ℕ+) :
    ∃ n : ℕ+, N < n ∧
      ∀ i : ι, ofPNatFun q (fun m : ℕ+ ↦ F i (n + m)) = Filter.Germ.ofReal q c ∧ F i n = c := by
  have hU :
      (⋂ i : ι,
        {n : ℕ+ | ofPNatFun q (fun m : ℕ+ ↦ F i (n + m)) = Filter.Germ.ofReal q c ∧
          F i n = c}) ∈ q := by
    rw [← Ultrafilter.mem_coe, Filter.iInter_mem]
    intro i
    rw [Ultrafilter.mem_coe]
    have hTi : {n : ℕ+ | F i n = c} ∈ q := by
      have hconst : ofPNatFun q (F i) = ofPNatFun q (fun _ ↦ c) := by
        rw [hF i, ofPNatFun_const]
      exact (ofPNatFun_eq_iff q (F i) (fun _ ↦ c)).mp hconst
    have hderiv : hyperFiniteDeriv hq (ofPNatFun q (F i)) = 0 :=
      hyperFiniteDeriv_eq_zero_of_isQAeConst hq ⟨c, hTi⟩
    have hper :
        {n : ℕ+ | ofPNatFun q (fun m : ℕ+ ↦ F i (n + m)) = Filter.Germ.ofReal q (F i n)} ∈ q :=
      (isQAeOmegaPeriodic_def q (F i)).mp ((hyperFiniteDeriv_eq_zero_iff hq (F i)).mp hderiv)
    filter_upwards [hper, hTi] with n hn_per hn_eq
    refine ⟨?_, hn_eq⟩
    rw [hn_per, hn_eq]
  have hIoi : Set.Ioi N ∈ q := Ioi_mem_of_isFree (isFree_of_idempotent_pnat hq) N
  obtain ⟨n, hn_gt, hn_all⟩ := q.nonempty_of_mem (Filter.inter_mem hIoi hU)
  exact ⟨n, hn_gt, Set.mem_iInter.mp hn_all⟩

/-- Specialization of `exists_gt_forall_shift_eq` to `Fin k`-indexed families of sequences. -/
theorem exists_gt_forall_fin_shift_eq {q : Ultrafilter ℕ+} (hq : IsIdempotentPNat q)
    {c : ℝ} {k : ℕ} (F : Fin k → ℕ+ → ℝ)
    (hF : ∀ i : Fin k, ofPNatFun q (F i) = Filter.Germ.ofReal q c) (N : ℕ+) :
    ∃ n : ℕ+, N < n ∧
      ∀ i : Fin k, ofPNatFun q (fun m : ℕ+ ↦ F i (n + m)) = Filter.Germ.ofReal q c ∧ F i n = c :=
  exists_gt_forall_shift_eq hq F hF N

private lemma exists_ofPNatFun_eq_ofReal_of_finite_range (q : Ultrafilter ℕ+)
    {f : ℕ+ → ℝ} (hf : (Set.range f).Finite) :
    ∃ c : ℝ, ofPNatFun q f = Filter.Germ.ofReal q c := by
  let S : Set (Set ℕ+) := (fun r : ℝ ↦ {n : ℕ+ | f n = r}) '' Set.range f
  have hS_fin : S.Finite := hf.image _
  have huniv : ⋃₀ S = Set.univ := by
    ext n
    refine ⟨fun _ ↦ Set.mem_univ n, fun _ ↦ ?_⟩
    exact Set.mem_sUnion.mpr ⟨{m : ℕ+ | f m = f n}, ⟨f n, ⟨n, rfl⟩, rfl⟩, rfl⟩
  have hsUnion : ⋃₀ S ∈ q := by
    rw [huniv]
    exact Filter.univ_mem
  obtain ⟨A, ⟨c, _, rfl⟩, hAq⟩ := (Ultrafilter.finite_sUnion_mem_iff hS_fin).mp hsUnion
  refine ⟨c, ?_⟩
  rw [← ofPNatFun_const, ofPNatFun_eq_iff]
  exact hAq

private structure HindmanPrefix (q : Ultrafilter ℕ+) (f : ℕ+ → ℝ) (c : ℝ) (k : ℕ) where
  seq : ℕ → ℕ+
  mono_lt : ∀ i j : ℕ, i < j → j < k → seq i < seq j
  sum_eq : ∀ (I : Finset ℕ) (hI : I.Nonempty), I ⊆ Finset.range k →
    f (pnatFinsetSum I seq hI) = c
  shift_eq : ∀ I : Finset ℕ, I ⊆ Finset.range k →
    ofPNatFun q (fun m : ℕ+ ↦ f (addShift (optSum I seq) m)) = Filter.Germ.ofReal q c

private def hindmanPrefixBase {q : Ultrafilter ℕ+} {f : ℕ+ → ℝ} {c : ℝ}
    (hc : ofPNatFun q f = Filter.Germ.ofReal q c) : HindmanPrefix q f c 0 where
  seq := fun _ ↦ 1
  mono_lt := fun _ _ _ hj ↦ absurd hj (Nat.not_lt_zero _)
  sum_eq := fun I hIne hI ↦ by
    rw [Finset.range_zero, Finset.subset_empty] at hI
    subst hI
    exact absurd hIne Finset.not_nonempty_empty
  shift_eq := fun I hI ↦ by
    rw [Finset.range_zero, Finset.subset_empty] at hI
    subst hI
    simpa [optSum_empty, addShift] using hc

private lemma erase_subset_range_of_subset_range_succ {I : Finset ℕ} {k : ℕ}
    (hI : I ⊆ Finset.range (k + 1)) : I.erase k ⊆ Finset.range k := by
  intro i hi
  obtain ⟨hne, hiI⟩ := Finset.mem_erase.mp hi
  exact Finset.mem_range.mpr
    (lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp (hI hiI))) hne)

private lemma subset_range_of_subset_range_succ_of_notMem {I : Finset ℕ} {k : ℕ}
    (hI : I ⊆ Finset.range (k + 1)) (hkI : k ∉ I) : I ⊆ Finset.range k := by
  intro i hi
  have hne : i ≠ k := fun heq ↦ hkI (heq ▸ hi)
  exact Finset.mem_range.mpr
    (lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp (hI hi))) hne)

private noncomputable def hindmanPrefixStep {q : Ultrafilter ℕ+} (hq : IsIdempotentPNat q)
    {f : ℕ+ → ℝ} {c : ℝ} {k : ℕ} (st : HindmanPrefix q f c k) :
    HindmanPrefix q f c (k + 1) := by
  classical
  let F : (Finset.range k).powerset → ℕ+ → ℝ :=
    fun I m ↦ f (addShift (optSum I.1 st.seq) m)
  have hF : ∀ I : (Finset.range k).powerset, ofPNatFun q (F I) = Filter.Germ.ofReal q c :=
    fun I ↦ st.shift_eq I.1 (Finset.mem_powerset.mp I.2)
  let N : ℕ+ := if hk : 0 < k then st.seq (k - 1) else 1
  have hle_N : ∀ i : ℕ, i < k → st.seq i ≤ N := by
    intro i hik
    have hk : 0 < k := lt_of_le_of_lt (Nat.zero_le i) hik
    simp only [N, hk, ↓reduceDIte]
    rcases eq_or_lt_of_le (Nat.le_pred_of_lt hik) with rfl | hilt
    · exact le_rfl
    · exact (st.mono_lt i (k - 1) hilt (Nat.pred_lt hk.ne')).le
  let hEx := exists_gt_forall_shift_eq hq F hF N
  let n : ℕ+ := hEx.choose
  have hn_gt : N < n := hEx.choose_spec.1
  have hn_prop :
      ∀ I : (Finset.range k).powerset,
        ofPNatFun q (fun m : ℕ+ ↦ F I (n + m)) = Filter.Germ.ofReal q c ∧ F I n = c :=
    hEx.choose_spec.2
  let seq' : ℕ → ℕ+ := fun j ↦ if j = k then n else st.seq j
  have hsum_eq_old : ∀ I : Finset ℕ, I ⊆ Finset.range k → (hI : I.Nonempty) →
      pnatFinsetSum I seq' hI = pnatFinsetSum I st.seq hI := by
    intro I hI _
    apply PNat.eq
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hik : i ≠ k := (Finset.mem_range.mp (hI hi)).ne
    simp [seq', hik]
  have hopt_eq_old : ∀ I : Finset ℕ, I ⊆ Finset.range k → optSum I seq' = optSum I st.seq := by
    intro I hI
    refine optSum_congr fun i hi ↦ ?_
    have hik : i ≠ k := (Finset.mem_range.mp (hI hi)).ne
    simp [seq', hik]
  refine ⟨seq', ?_, ?_, ?_⟩
  · intro i j hij hjk
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hjk) with rfl | hjlt
    · have hij' : i ≠ j := hij.ne
      simp only [seq', hij', ↓reduceIte]
      exact (hle_N i hij).trans_lt hn_gt
    · have hik : i ≠ k := (hij.trans hjlt).ne
      have hjk' : j ≠ k := hjlt.ne
      simp only [seq', hik, ↓reduceIte, hjk']
      exact st.mono_lt i j hij hjlt
  · intro I hIne hI
    by_cases hkI : k ∈ I
    · have hI₀ : I.erase k ⊆ Finset.range k := erase_subset_range_of_subset_range_succ hI
      have hk_not : k ∉ I.erase k := Finset.notMem_erase k I
      have hI_eq : insert k (I.erase k) = I := Finset.insert_erase hkI
      have hsum_eq :
          pnatFinsetSum I seq' hIne =
            addShift (optSum (I.erase k) st.seq) n := by
        have h1 :
            pnatFinsetSum (insert k (I.erase k)) seq' (Finset.insert_nonempty k (I.erase k)) =
              pnatFinsetSum I seq' hIne := by
          congr 1
        rw [← h1, pnatFinsetSum_insert_eq_addShift hk_not seq', hopt_eq_old (I.erase k) hI₀]
        simp [seq']
      rw [hsum_eq]
      exact (hn_prop ⟨I.erase k, Finset.mem_powerset.mpr hI₀⟩).2
    · have hI_sub : I ⊆ Finset.range k :=
        subset_range_of_subset_range_succ_of_notMem hI hkI
      rw [hsum_eq_old I hI_sub hIne]
      exact st.sum_eq I hIne hI_sub
  · intro I hI
    by_cases hkI : k ∈ I
    · have hI₀ : I.erase k ⊆ Finset.range k := erase_subset_range_of_subset_range_succ hI
      have hk_not : k ∉ I.erase k := Finset.notMem_erase k I
      have hI_eq : insert k (I.erase k) = I := Finset.insert_erase hkI
      have hfun_eq :
          (fun m : ℕ+ ↦ f (addShift (optSum I seq') m)) =
            (fun m : ℕ+ ↦ F ⟨I.erase k, Finset.mem_powerset.mpr hI₀⟩ (n + m)) := by
        ext m
        have h1 : optSum (insert k (I.erase k)) seq' = optSum I seq' := by rw [hI_eq]
        rw [← h1, addShift_optSum_insert hk_not seq' m, hopt_eq_old (I.erase k) hI₀]
        simp [seq', F]
      rw [hfun_eq]
      exact (hn_prop ⟨I.erase k, Finset.mem_powerset.mpr hI₀⟩).1
    · have hI_sub : I ⊆ Finset.range k :=
        subset_range_of_subset_range_succ_of_notMem hI hkI
      have hfun_eq :
          (fun m : ℕ+ ↦ f (addShift (optSum I seq') m)) =
            (fun m : ℕ+ ↦ f (addShift (optSum I st.seq) m)) := by
        ext m
        rw [hopt_eq_old I hI_sub]
      rw [hfun_eq]
      exact st.shift_eq I hI_sub

private lemma hindmanPrefixStep_seq_of_lt {q : Ultrafilter ℕ+} (hq : IsIdempotentPNat q)
    {f : ℕ+ → ℝ} {c : ℝ} {k : ℕ} (st : HindmanPrefix q f c k) {j : ℕ} (hjk : j < k) :
    (hindmanPrefixStep hq st).seq j = st.seq j := by
  classical
  change (if j = k then _ else st.seq j) = st.seq j
  rw [ite_eq_right hjk.ne]

private lemma exists_pnatSum_eq_of_fs_aux {a : Stream' ℕ+} (ha : StrictMono a.get)
    {S : Set ℕ+} (hS : ∀ n : ℕ, a.get n ∈ S) {m : ℕ+} (hm : Hindman.FS a m) :
    ∃ (X : Finset ℕ+) (hX : X.Nonempty),
      (↑X : Set ℕ+) ⊆ S ∧ pnatSum X hX = m ∧ ∀ x ∈ X, a.head ≤ x := by
  induction hm with
  | head b =>
    refine ⟨{b.head}, Finset.singleton_nonempty b.head, ?_, pnatSum_singleton b.head, ?_⟩
    · intro x hx
      rw [Finset.mem_coe, Finset.mem_singleton] at hx
      subst hx
      exact hS 0
    · intro x hx
      rw [Finset.mem_singleton] at hx
      subst hx
      exact le_rfl
  | of_tail b m _ ih =>
    have htail_mono : StrictMono b.tail.get := fun i j hij ↦ ha (Nat.succ_lt_succ hij)
    have htail_S : ∀ n : ℕ, b.tail.get n ∈ S := fun n ↦ hS (n + 1)
    obtain ⟨X, hX, hXS, hsum, hle⟩ := ih htail_mono htail_S
    refine ⟨X, hX, hXS, hsum, fun x hx ↦ ?_⟩
    exact (ha (Nat.zero_lt_succ 0)).le.trans (hle x hx)
  | cons b m _ ih =>
    have htail_mono : StrictMono b.tail.get := fun i j hij ↦ ha (Nat.succ_lt_succ hij)
    have htail_S : ∀ n : ℕ, b.tail.get n ∈ S := fun n ↦ hS (n + 1)
    obtain ⟨X, hX, hXS, hsum, hle⟩ := ih htail_mono htail_S
    have hhead_lt : ∀ x ∈ X, b.head < x := fun x hx ↦
      lt_of_lt_of_le (ha (Nat.zero_lt_succ 0)) (hle x hx)
    have hnot : b.head ∉ X := fun hmem ↦ (hhead_lt b.head hmem).false
    refine ⟨insert b.head X, Finset.insert_nonempty b.head X, ?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hxX
      · exact hS 0
      · exact hXS hxX
    · rw [pnatSum_insert hnot hX, hsum]
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxX
      · exact le_rfl
      · exact (hhead_lt x hxX).le

private lemma preimage_range_eq {seq : ℕ → ℕ+} (hseq : Function.Injective seq)
    {X : Finset ℕ+} (hXS : (↑X : Set ℕ+) ⊆ Set.range seq) :
    (X.preimage seq hseq.injOn).image seq = X := by
  ext x
  simp only [Finset.mem_image, Finset.mem_preimage]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact hi
  · intro hx
    obtain ⟨i, rfl⟩ := hXS hx
    exact ⟨i, hx, rfl⟩

private lemma pnatSum_eq_pnatFinsetSum_preimage {seq : ℕ → ℕ+} (hseq : Function.Injective seq)
    {X : Finset ℕ+} (hX : X.Nonempty) (hXS : (↑X : Set ℕ+) ⊆ Set.range seq) :
    ∃ hI : (X.preimage seq hseq.injOn).Nonempty,
      pnatFinsetSum (X.preimage seq hseq.injOn) seq hI = pnatSum X hX := by
  have hI : (X.preimage seq hseq.injOn).Nonempty := by
    obtain ⟨x, hx⟩ := hX
    obtain ⟨i, rfl⟩ := hXS hx
    exact ⟨i, Finset.mem_preimage.mpr hx⟩
  refine ⟨hI, ?_⟩
  apply PNat.eq
  have hX_eq : (X.preimage seq hseq.injOn).image seq = X := preimage_range_eq hseq hXS
  have hsum :
      ∑ x ∈ (X.preimage seq hseq.injOn).image seq, (x : ℕ) =
        ∑ i ∈ X.preimage seq hseq.injOn, (seq i : ℕ) :=
    Finset.sum_image hseq.injOn
  rw [hX_eq] at hsum
  exact hsum.symm

private theorem hindman_seq_of_idempotent {q : Ultrafilter ℕ+} (hq : IsIdempotentPNat q)
    {f : ℕ+ → ℝ} (hf : (Set.range f).Finite) :
    ∃ c : ℝ, ∃ seq : ℕ → ℕ+, StrictMono seq ∧
      (∀ (I : Finset ℕ) (hI : I.Nonempty), f (pnatFinsetSum I seq hI) = c) ∧
      (∀ I : Finset ℕ,
        ofPNatFun q (fun m : ℕ+ ↦ f (addShift (optSum I seq) m)) = Filter.Germ.ofReal q c) := by
  classical
  obtain ⟨c, hc⟩ := exists_ofPNatFun_eq_ofReal_of_finite_range q hf
  let P : (k : ℕ) → HindmanPrefix q f c k :=
    Nat.rec (hindmanPrefixBase hc) (fun _ st ↦ hindmanPrefixStep hq st)
  have hP_add : ∀ k d j : ℕ, j < k → (P (k + d)).seq j = (P k).seq j := by
    intro k d
    induction d with
    | zero => intro j _; rfl
    | succ d ih =>
      intro j hjk
      rw [Nat.add_succ]
      have hlt : j < k + d := lt_of_lt_of_le hjk (Nat.le_add_right k d)
      exact (hindmanPrefixStep_seq_of_lt hq (P (k + d)) hlt).trans (ih j hjk)
  let seq : ℕ → ℕ+ := fun k ↦ (P (k + 1)).seq k
  have hseq_agree : ∀ k j : ℕ, j < k → seq j = (P k).seq j := by
    intro k j hjk
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hjk)
    have hkd : k = (j + 1) + d := by omega
    rw [hkd]
    exact (hP_add (j + 1) d j (Nat.lt_succ_self j)).symm
  have hseq_mono : StrictMono seq := by
    intro i j hij
    rw [hseq_agree (j + 1) i (hij.trans (Nat.lt_succ_self j)),
      hseq_agree (j + 1) j (Nat.lt_succ_self j)]
    exact (P (j + 1)).mono_lt i j hij (Nat.lt_succ_self j)
  refine ⟨c, seq, hseq_mono, ?_, ?_⟩
  · intro I hI
    obtain ⟨k, hk⟩ := Finset.exists_nat_subset_range I
    have hsum_eq : pnatFinsetSum I seq hI = pnatFinsetSum I (P k).seq hI := by
      apply PNat.eq
      exact Finset.sum_congr rfl fun i hi ↦
        congrArg (fun n : ℕ+ ↦ (n : ℕ)) (hseq_agree k i (Finset.mem_range.mp (hk hi)))
    rw [hsum_eq]
    exact (P k).sum_eq I hI hk
  · intro I
    obtain ⟨k, hk⟩ := Finset.exists_nat_subset_range I
    have hopt_eq : optSum I seq = optSum I (P k).seq :=
      optSum_congr fun i hi ↦ hseq_agree k i (Finset.mem_range.mp (hk hi))
    have hfun_eq :
        (fun m : ℕ+ ↦ f (addShift (optSum I seq) m)) =
          (fun m : ℕ+ ↦ f (addShift (optSum I (P k).seq) m)) := by
      ext m
      rw [hopt_eq]
    rw [hfun_eq]
    exact (P k).shift_eq I hk

private theorem hindman_of_idempotent {q : Ultrafilter ℕ+} (hq : IsIdempotentPNat q)
    {f : ℕ+ → ℝ} (hf : (Set.range f).Finite) :
    ∃ c : ℝ, ∃ S : Set ℕ+, S.Infinite ∧
      (∀ (X : Finset ℕ+) (hX : X.Nonempty), (↑X : Set ℕ+) ⊆ S → f (pnatSum X hX) = c) ∧
      (∀ X : Finset ℕ+, (↑X : Set ℕ+) ⊆ S →
        ofPNatFun q (fun m : ℕ+ ↦ f (addShift (optSum X id) m)) = Filter.Germ.ofReal q c) := by
  classical
  obtain ⟨c, seq, hseq_mono, hI_sum, hI_shift⟩ := hindman_seq_of_idempotent hq hf
  let S : Set ℕ+ := Set.range seq
  have hS_inf : S.Infinite := Set.infinite_range_of_injective hseq_mono.injective
  refine ⟨c, S, hS_inf, ?_, ?_⟩
  · intro X hX hXS
    obtain ⟨hI_ne, hsum_eq⟩ := pnatSum_eq_pnatFinsetSum_preimage hseq_mono.injective hX hXS
    rw [← hsum_eq]
    exact hI_sum (X.preimage seq hseq_mono.injective.injOn) hI_ne
  · intro X hXS
    let I : Finset ℕ := X.preimage seq hseq_mono.injective.injOn
    have hX_eq : I.image seq = X := preimage_range_eq hseq_mono.injective hXS
    have hopt_eq : optSum X id = optSum I seq := by
      rw [← hX_eq, optSum_image hseq_mono.injective.injOn id]
      rfl
    have hfun_eq :
        (fun m : ℕ+ ↦ f (addShift (optSum X id) m)) =
          (fun m : ℕ+ ↦ f (addShift (optSum I seq) m)) := by
      ext m
      rw [hopt_eq]
    rw [hfun_eq]
    exact hI_shift I

/-- **Hindman's Theorem**: if `f : ℕ+ → ℝ` has finite range, then there exist `c : ℝ` and an
infinite set `S : Set ℕ+` such that `f (pnatSum X hX) = c` for every nonempty finite subset
`X ⊆ S`. -/
theorem hindman_finite_range {f : ℕ+ → ℝ} (hf : (Set.range f).Finite) :
    ∃ c : ℝ, ∃ S : Set ℕ+, S.Infinite ∧
      ∀ (X : Finset ℕ+) (hX : X.Nonempty), (↑X : Set ℕ+) ⊆ S → f (pnatSum X hX) = c := by
  obtain ⟨q, hq⟩ := exists_idempotent_pnat
  obtain ⟨c, S, hS_inf, hS_sum, _⟩ := hindman_of_idempotent hq hf
  exact ⟨c, S, hS_inf, hS_sum⟩

/-- Stream `Hindman.FS` form of Hindman's theorem for finite-range functions on `ℕ+`. -/
theorem hindman_finite_range_fs {f : ℕ+ → ℝ} (hf : (Set.range f).Finite) :
    ∃ c : ℝ, ∃ a : Stream' ℕ+, StrictMono a.get ∧ ∀ m : ℕ+, Hindman.FS a m → f m = c := by
  obtain ⟨q, hq⟩ := exists_idempotent_pnat
  obtain ⟨c, seq, hseq_mono, hI_sum, _⟩ := hindman_seq_of_idempotent hq hf
  let a : Stream' ℕ+ := seq
  refine ⟨c, a, hseq_mono, fun m hm ↦ ?_⟩
  obtain ⟨X, hX, hXS, hsum, _⟩ :=
    exists_pnatSum_eq_of_fs_aux hseq_mono (fun n ↦ Set.mem_range_self n) hm
  classical
  obtain ⟨hI_ne, hsum_eq⟩ := pnatSum_eq_pnatFinsetSum_preimage hseq_mono.injective hX hXS
  rw [← hsum, ← hsum_eq]
  exact hI_sum (X.preimage seq hseq_mono.injective.injOn) hI_ne

/-! ### `Ω` as Universal Hindman Number -/

/-- Extends a sequence `f : ℕ+ → ℝ` to `ℝ → ℝ` by `0` outside the positive integers. -/
noncomputable def extendPNatToReal (f : ℕ+ → ℝ) (x : ℝ) : ℝ :=
  by
    classical
    exact if h : ∃ n : ℕ+, (n : ℝ) = x then f h.choose else 0

/-- Definitional unfolding of `extendPNatToReal`. -/
theorem extendPNatToReal_def (f : ℕ+ → ℝ) (x : ℝ) :
    extendPNatToReal f x =
      by
        classical
        exact if h : ∃ n : ℕ+, (n : ℝ) = x then f h.choose else 0 := by
  rfl

/-- Evaluation of `extendPNatToReal f` at a positive integer cast to `ℝ`. -/
@[simp, grind =]
theorem extendPNatToReal_pnatCast (f : ℕ+ → ℝ) (n : ℕ+) :
    extendPNatToReal f (n : ℝ) = f n := by
  classical
  have hex : ∃ m : ℕ+, (m : ℝ) = (n : ℝ) := ⟨n, rfl⟩
  rw [extendPNatToReal_def, dite_eq_left hex]
  have hspec : (hex.choose : ℝ) = (n : ℝ) := Exists.choose_spec hex
  have hchoose : hex.choose = n := PNat.coe_injective (Nat.cast_injective hspec)
  rw [hchoose]

/-- Evaluation of `extendPNatToReal f` outside the image of `ℕ+` in `ℝ`. -/
theorem extendPNatToReal_of_not_exists (f : ℕ+ → ℝ) {x : ℝ}
    (hx : ¬ ∃ n : ℕ+, (n : ℝ) = x) :
    extendPNatToReal f x = 0 := by
  classical
  rw [extendPNatToReal_def, dite_eq_right hx]

/-- The canonical nonstandard extension `*f : PNatHyperreal q → PNatHyperreal q` of a sequence
`f : ℕ+ → ℝ`, defined via `extendPNatToReal f`. -/
noncomputable def pnatSeqExt (q : Ultrafilter ℕ+) (f : ℕ+ → ℝ) :
    PNatHyperreal q → PNatHyperreal q :=
  pnatNonstandardExt q (extendPNatToReal f)

/-- Definitional unfolding of `pnatSeqExt`. -/
theorem pnatSeqExt_def (q : Ultrafilter ℕ+) (f : ℕ+ → ℝ) :
    pnatSeqExt q f = pnatNonstandardExt q (extendPNatToReal f) := by
  rfl

/-- Any real extension `F : ℝ → ℝ` agreeing with `f` on `ℕ+` evaluates `pnatNonstandardExt q F`
at `(n : ℝ)` to `Filter.Germ.ofReal q (f n)`. -/
theorem pnatNonstandardExt_ofReal_pnatCast (q : Ultrafilter ℕ+) {f : ℕ+ → ℝ} {F : ℝ → ℝ}
    (hF : ∀ n : ℕ+, F n = f n) (n : ℕ+) :
    pnatNonstandardExt q F (Filter.Germ.ofReal q (n : ℝ)) = Filter.Germ.ofReal q (f n) := by
  rw [pnatNonstandardExt_ofReal, hF n]

/-- Any real extension `F : ℝ → ℝ` agreeing with `f` on `ℕ+` evaluates `pnatNonstandardExt q F`
at `(n : ℝ) + omegaPNat q` to `[m ↦ f (n + m)]_q`. -/
theorem pnatNonstandardExt_ofReal_pnatCast_add_omegaPNat (q : Ultrafilter ℕ+) {f : ℕ+ → ℝ}
    {F : ℝ → ℝ} (hF : ∀ n : ℕ+, F n = f n) (n : ℕ+) :
    pnatNonstandardExt q F (Filter.Germ.ofReal q (n : ℝ) + omegaPNat q) =
      ofPNatFun q (fun m : ℕ+ ↦ f (n + m)) := by
  rw [omegaPNat_def, ← ofPNatFun_const q (n : ℝ), ← ofPNatFun_add,
    pnatNonstandardExt_ofPNatFun]
  congr 1
  ext m
  simp only [Function.comp_apply, Pi.add_apply]
  have hadd : (n : ℝ) + (m : ℝ) = ((n + m : ℕ+) : ℝ) := by
    push_cast
    rfl
  rw [hadd, hF (n + m)]

/-- Any real extension `F : ℝ → ℝ` agreeing with `f` on `ℕ+` evaluates `pnatNonstandardExt q F`
at `omegaPNat q` to `[f]_q`. -/
theorem pnatNonstandardExt_omegaPNat (q : Ultrafilter ℕ+) {f : ℕ+ → ℝ} {F : ℝ → ℝ}
    (hF : ∀ n : ℕ+, F n = f n) :
    pnatNonstandardExt q F (omegaPNat q) = ofPNatFun q f := by
  rw [omegaPNat_def, pnatNonstandardExt_ofPNatFun]
  congr 1
  ext m
  exact hF m

/-- Evaluation of `pnatSeqExt q f` at an embedded positive integer. -/
@[simp, grind =]
theorem pnatSeqExt_natCast (q : Ultrafilter ℕ+) (f : ℕ+ → ℝ) (n : ℕ+) :
    pnatSeqExt q f (Filter.Germ.ofReal q (n : ℝ)) = Filter.Germ.ofReal q (f n) :=
  pnatNonstandardExt_ofReal_pnatCast q (extendPNatToReal_pnatCast f) n

/-- Evaluation of `pnatSeqExt q f` at `(n : ℝ) + omegaPNat q`. -/
@[simp, grind =]
theorem pnatSeqExt_add_omegaPNat (q : Ultrafilter ℕ+) (f : ℕ+ → ℝ) (n : ℕ+) :
    pnatSeqExt q f (Filter.Germ.ofReal q (n : ℝ) + omegaPNat q) =
      ofPNatFun q (fun m : ℕ+ ↦ f (n + m)) :=
  pnatNonstandardExt_ofReal_pnatCast_add_omegaPNat q (extendPNatToReal_pnatCast f) n

/-- Characterization of `IsQAeOmegaPeriodic q f` in terms of `pnatSeqExt q f`: `f` is
`q`-a.e. `Ω`-periodic iff `{n : ℕ+ | *f(n + Ω) = f(n)} ∈ q`. -/
theorem isQAeOmegaPeriodic_iff_pnatSeqExt (q : Ultrafilter ℕ+) (f : ℕ+ → ℝ) :
    IsQAeOmegaPeriodic q f ↔
      {n : ℕ+ | pnatSeqExt q f (Filter.Germ.ofReal q (n : ℝ) + omegaPNat q) =
        Filter.Germ.ofReal q (f n)} ∈ q := by
  simp only [isQAeOmegaPeriodic_def, pnatSeqExt_add_omegaPNat]

/-- Evaluation of `pnatSeqExt q f` at `omegaPNat q`. -/
@[simp, grind =]
theorem pnatSeqExt_omegaPNat (q : Ultrafilter ℕ+) (f : ℕ+ → ℝ) :
    pnatSeqExt q f (omegaPNat q) = ofPNatFun q f :=
  pnatNonstandardExt_omegaPNat q (extendPNatToReal_pnatCast f)

/-- Any extension `F : ℝ → ℝ` of `f` agrees with `pnatSeqExt q f` on embedded positive
integers. -/
theorem pnatNonstandardExt_eq_pnatSeqExt_ofReal (q : Ultrafilter ℕ+) {f : ℕ+ → ℝ} {F : ℝ → ℝ}
    (hF : ∀ n : ℕ+, F n = f n) (n : ℕ+) :
    pnatNonstandardExt q F (Filter.Germ.ofReal q (n : ℝ)) =
      pnatSeqExt q f (Filter.Germ.ofReal q (n : ℝ)) := by
  rw [pnatNonstandardExt_ofReal_pnatCast q hF n, pnatSeqExt_natCast]

/-- Any extension `F : ℝ → ℝ` of `f` agrees with `pnatSeqExt q f` on elements `n + Ω`. -/
theorem pnatNonstandardExt_eq_pnatSeqExt_add_omegaPNat (q : Ultrafilter ℕ+) {f : ℕ+ → ℝ}
    {F : ℝ → ℝ} (hF : ∀ n : ℕ+, F n = f n) (n : ℕ+) :
    pnatNonstandardExt q F (Filter.Germ.ofReal q (n : ℝ) + omegaPNat q) =
      pnatSeqExt q f (Filter.Germ.ofReal q (n : ℝ) + omegaPNat q) := by
  rw [pnatNonstandardExt_ofReal_pnatCast_add_omegaPNat q hF n, pnatSeqExt_add_omegaPNat]

/-- Any extension `F : ℝ → ℝ` of `f` agrees with `pnatSeqExt q f` at `Ω`. -/
theorem pnatNonstandardExt_eq_pnatSeqExt_omegaPNat (q : Ultrafilter ℕ+) {f : ℕ+ → ℝ}
    {F : ℝ → ℝ} (hF : ∀ n : ℕ+, F n = f n) :
    pnatNonstandardExt q F (omegaPNat q) = pnatSeqExt q f (omegaPNat q) := by
  rw [pnatNonstandardExt_omegaPNat q hF, pnatSeqExt_omegaPNat]

/-- Reformulation of the finite-family shift lemma in terms of `pnatSeqExt`. -/
theorem exists_gt_forall_shift_pnatSeqExt_eq {q : Ultrafilter ℕ+} (hq : IsIdempotentPNat q)
    {c : ℝ} {ι : Type*} [Finite ι] (F : ι → ℕ+ → ℝ)
    (hF : ∀ i : ι, pnatSeqExt q (F i) (omegaPNat q) = Filter.Germ.ofReal q c) (N : ℕ+) :
    ∃ n : ℕ+, N < n ∧
      ∀ i : ι,
        pnatSeqExt q (F i) (Filter.Germ.ofReal q (n : ℝ) + omegaPNat q) = Filter.Germ.ofReal q c ∧
          F i n = c := by
  have hF' : ∀ i : ι, ofPNatFun q (F i) = Filter.Germ.ofReal q c := by
    intro i
    simpa [pnatSeqExt_omegaPNat] using hF i
  obtain ⟨n, hn, hall⟩ := exists_gt_forall_shift_eq hq F hF' N
  refine ⟨n, hn, fun i ↦ ?_⟩
  rw [pnatSeqExt_add_omegaPNat]
  exact hall i

/-- **`Ω` as universal Hindman number**: for an idempotent ultrafilter `q` on `ℕ+` and a
finite-range function `f : ℕ+ → ℝ`, there exist `c : ℝ` and an infinite set `S : Set ℕ+` such
that `*f(∑ X) = c` for every nonempty finite subset `X ⊆ S ∪ {Ω}`, both for `pnatSeqExt q f` and
for `pnatNonstandardExt q F` of any extension `F : ℝ → ℝ` agreeing with `f` on `ℕ+`. -/
theorem universal_hindman_omega {q : Ultrafilter ℕ+} (hq : IsIdempotentPNat q)
    {f : ℕ+ → ℝ} (hf : (Set.range f).Finite) :
    ∃ c : ℝ, ∃ S : Set ℕ+, S.Infinite ∧
      ∀ X : Finset (PNatHyperreal q), X.Nonempty →
        (↑X : Set (PNatHyperreal q)) ⊆
          ((fun n : ℕ+ ↦ Filter.Germ.ofReal q (n : ℝ)) '' S) ∪ {omegaPNat q} →
        pnatSeqExt q f (X.sum id) = Filter.Germ.ofReal q c ∧
          ∀ F : ℝ → ℝ, (∀ n : ℕ+, F n = f n) →
            pnatNonstandardExt q F (X.sum id) = Filter.Germ.ofReal q c := by
  classical
  obtain ⟨c, S, hS_inf, hS_sum, hS_shift⟩ := hindman_of_idempotent hq hf
  let emb : ℕ+ → PNatHyperreal q := fun n ↦ Filter.Germ.ofReal q (n : ℝ)
  have hemb_inj : Function.Injective emb := by
    intro n₁ n₂ heq
    rw [Filter.Germ.ofReal_inj] at heq
    exact PNat.coe_injective (Nat.cast_injective heq)
  have homega_ne : ∀ n : ℕ+, omegaPNat q ≠ emb n := by
    intro n heq
    have hinf := omegaPNat_isInfinitePos (isFree_of_idempotent_pnat hq) (n : ℝ)
    exact hinf.ne' heq
  have hmain :
      ∀ X : Finset (PNatHyperreal q), X.Nonempty →
        (↑X : Set (PNatHyperreal q)) ⊆ (emb '' S) ∪ {omegaPNat q} →
        ∀ F : ℝ → ℝ, (∀ n : ℕ+, F n = f n) →
          pnatNonstandardExt q F (X.sum id) = Filter.Germ.ofReal q c := by
    intro X hX_ne hX_sub F hF
    let Y : Finset ℕ+ := X.preimage emb (fun a _ b _ h ↦ hemb_inj h)
    have hY_sub : (↑Y : Set ℕ+) ⊆ S := by
      intro n hn
      have hnX : emb n ∈ X := Finset.mem_preimage.mp (Finset.mem_coe.mp hn)
      rcases hX_sub hnX with ⟨m, hmS, hmn⟩ | hω
      · exact (hemb_inj hmn) ▸ hmS
      · exact False.elim ((homega_ne n).symm hω)
    have hY_img : Y.image emb = X.erase (omegaPNat q) := by
      ext x
      rw [Finset.mem_image, Finset.mem_erase]
      constructor
      · rintro ⟨n, hnY, rfl⟩
        exact ⟨(homega_ne n).symm, Finset.mem_preimage.mp hnY⟩
      · rintro ⟨hxω, hxX⟩
        rcases hX_sub hxX with ⟨n, _, rfl⟩ | hx_eq
        · exact ⟨n, Finset.mem_preimage.mpr hxX, rfl⟩
        · exact False.elim (hxω hx_eq)
    have hY_img_sum :
        ∀ hY_ne : Y.Nonempty,
          (Y.image emb).sum id = Filter.Germ.ofReal q ((pnatSum Y hY_ne : ℕ+) : ℝ) := by
      intro hY_ne
      rw [Finset.sum_image (fun a _ b _ h ↦ hemb_inj h), natCast_pnatSum]
      simp only [id_eq]
      exact (map_sum (Filter.Germ.coeOrderRingHom q) (fun n : ℕ+ ↦ (n : ℝ)) Y).symm
    by_cases hωX : omegaPNat q ∈ X
    · have hX_sum : X.sum id = (Y.image emb).sum id + omegaPNat q := by
        rw [← Finset.add_sum_erase X id hωX, hY_img, add_comm]
        rfl
      rw [hX_sum]
      rcases Y.eq_empty_or_nonempty with hY_empty | hY_ne
      · have himg_empty : (Y.image emb).sum id = 0 := by
          rw [hY_empty, Finset.image_empty, Finset.sum_empty]
        rw [himg_empty, zero_add, pnatNonstandardExt_omegaPNat q hF]
        have hEmpty : (↑(∅ : Finset ℕ+) : Set ℕ+) ⊆ S := by simp
        simpa [optSum_empty, addShift] using hS_shift ∅ hEmpty
      · rw [hY_img_sum hY_ne,
          pnatNonstandardExt_ofReal_pnatCast_add_omegaPNat q hF (pnatSum Y hY_ne)]
        have hshift := hS_shift Y hY_sub
        simpa [optSum_of_nonempty hY_ne, pnatFinsetSum, pnatSum, addShift] using hshift
    · have hX_eq : X = Y.image emb := by
        rw [hY_img, Finset.erase_eq_of_notMem hωX]
      have hY_ne : Y.Nonempty := by
        obtain ⟨x, hx⟩ := hX_ne
        rw [hX_eq] at hx
        obtain ⟨n, hn, _⟩ := Finset.mem_image.mp hx
        exact ⟨n, hn⟩
      rw [hX_eq, hY_img_sum hY_ne, pnatNonstandardExt_ofReal_pnatCast q hF (pnatSum Y hY_ne),
        hS_sum Y hY_ne hY_sub]
  refine ⟨c, S, hS_inf, fun X hX_ne hX_sub ↦ ?_⟩
  exact ⟨hmain X hX_ne hX_sub (extendPNatToReal f) (extendPNatToReal_pnatCast f),
    hmain X hX_ne hX_sub⟩

end Papers.arxiv_2411_14689

end
