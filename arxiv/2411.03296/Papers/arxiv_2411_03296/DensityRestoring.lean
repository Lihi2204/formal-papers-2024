module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mika Göös, Tom Gur, Siddhartha Jain, Jiawei
   Li, "Quantum Communication Advantage in TFNP", arXiv:2411.03296,
   https://arxiv.org/abs/2411.03296. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Huffman.TwoQueue
public import Papers.arxiv_2411_03296.SubcubeLowerBound

import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring


/-!
# Huffman Coding Bound and Greedy Density-Restoring Partition

This module formalizes Fact `lem:huffman` ([Huffman 1952], `main.tex:809-812`) and Lemma
`lem:density-restoring-partition` ([GPW20, CFKMP21], `main.tex:816-829`) of *Quantum Communication
Advantage in TFNP* (`arXiv:2411.03296`), together with the compiling Formalization Note witness for
the omitted `1 / (1 - γ)` factor at `main.tex:827`.

## Main definitions

* `Papers.arxiv_2411_03296.shannonEntropy`: Shannon entropy `H(w) = ∑ w_i log₂(1 / w_i)`.

## Main results

* `Papers.arxiv_2411_03296.huffman_expected_length_le`: Fact `lem:huffman` proved directly from
  `Cslib.Algorithms.Lean.Huffman.huffman_spec`.
* `Papers.arxiv_2411_03296.exists_density_restoring_partition`: exact entropy–codimension
  trade-off for the greedy density-restoring partition.
* `Papers.arxiv_2411_03296.density_restoring_partition_expected_codim`: sharp expected codimension
  bound `(N - H_∞(X) + 1 / ln 2) / (1 - γ)`.
* `Papers.arxiv_2411_03296.density_restoring_codim_requires_inv_one_sub_gamma`: witness showing
  the `1 / (1 - γ)` factor is necessary.
-/

public section

noncomputable section

namespace Papers.arxiv_2411_03296

open Finset
open Cslib.Communication Cslib.Probability Cslib.Algorithms.Lean.Huffman
open scoped BigOperators ENNReal


section HuffmanBound

/-- Base-2 Shannon entropy `H(w) = ∑_{a : w a > 0} w a * log₂(1 / w a)` of a weight function. -/
@[expose] def shannonEntropy {α : Type*} [Fintype α] (w : α → ℝ) : ℝ :=
  ∑ a : α, if 0 < w a then w a * (-Real.logb 2 (w a)) else 0

theorem shannonEntropy_eq {α : Type*} [Fintype α] (w : α → ℝ) :
    shannonEntropy w = ∑ a : α, if 0 < w a then w a * (-Real.logb 2 (w a)) else 0 := rfl

/-- Every full binary `CodeTree α` satisfies the exact binary Kraft identity
`∑_{(a, d) ∈ T.leafDepths} 2^{-d} = 1`. -/
theorem codeTree_leafDepths_kraft_eq_one {α : Type*} (T : CodeTree α) :
    (T.leafDepths.map fun p => (2 : ℝ) ^ (-(p.2 : ℝ))).sum = 1 := by
  induction T with
  | leaf a => simp [CodeTree.leafDepths]
  | branch l r ihl ihr =>
    simp only [CodeTree.leafDepths, List.map_append, List.sum_append, List.map_map]
    have hshift : ∀ (L : List (α × ℕ)),
        (L.map fun p => (2 : ℝ) ^ (-((p.2 + 1 : ℕ) : ℝ))).sum =
          (1 / 2 : ℝ) * (L.map fun p => (2 : ℝ) ^ (-(p.2 : ℝ))).sum := by
      intro L
      induction L with
      | nil => simp
      | cons p ps ih =>
        simp only [List.map_cons, List.sum_cons, ih, mul_add]
        congr 1
        rw [Nat.cast_add, Nat.cast_one, neg_add, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        have h2 : (2 : ℝ) ^ (-(1 : ℝ)) = 1 / 2 := by
          rw [Real.rpow_neg_one]; norm_num
        rw [h2, mul_comm]
    have h1 : (l.leafDepths.map ((fun p : α × ℕ => (2 : ℝ) ^ (-(p.2 : ℝ))) ∘
        fun p => (p.1, p.2 + 1))).sum =
        (1 / 2 : ℝ) * (l.leafDepths.map fun p => (2 : ℝ) ^ (-(p.2 : ℝ))).sum := hshift l.leafDepths
    have h2 : (r.leafDepths.map ((fun p : α × ℕ => (2 : ℝ) ^ (-(p.2 : ℝ))) ∘
        fun p => (p.1, p.2 + 1))).sum =
        (1 / 2 : ℝ) * (r.leafDepths.map fun p => (2 : ℝ) ^ (-(p.2 : ℝ))).sum := hshift r.leafDepths
    rw [h1, h2, ihl, ihr]
    ring

/-- **Huffman coding entropy bound (`lem:huffman`, [Huffman 1952], `main.tex:809-812`)**:
for any nonempty finite symbol type `α` and positive probability weights `w : α → ℝ` summing to `1`,
the Huffman tree `T` produced by `Cslib.Algorithms.Lean.Huffman.huffman` yields codeword lengths
`len : α → ℕ` satisfying Kraft's inequality `∑ a, 2^{-len a} = 1` and
`∑ a, w a * len a ≤ shannonEntropy w + 1`. -/
theorem huffman_expected_length_le {α : Type} [Fintype α] [Nonempty α]
    (w : α → ℝ) (hw : ∀ a, 0 < w a) (hsum : ∑ a : α, w a = 1) :
    ∃ (T : CodeTree α) (len : α → ℕ),
      huffman w (Finset.univ : Finset α).toList = some T ∧
      (∑ a : α, (2 : ℝ) ^ (-(Nat.cast (len a) : ℝ))) = 1 ∧
      (∑ a : α, w a * (len a : ℝ)) = T.weightedPathLength w ∧
      (∑ a : α, w a * (len a : ℝ)) ≤ shannonEntropy w + 1 := by
  classical
  set syms : List α := (Finset.univ : Finset α).toList
  have hne : syms ≠ [] := by
    intro h0
    obtain ⟨a⟩ := ‹Nonempty α›
    have ha : a ∈ syms := Finset.mem_toList.mpr (Finset.mem_univ a)
    rw [h0] at ha
    exact List.not_mem_nil ha
  have hnodup : syms.Nodup := Finset.nodup_toList _
  obtain ⟨T, hT, hbuild, hperm⟩ := huffman_spec hne (fun a _ => (hw a).le)
  -- Define `len a` from the unique `(a, d)` entry in `T.leafDepths`.
  have hnodup_T : T.leaves.Nodup := hperm.nodup_iff.mpr hnodup
  let len : α → ℕ := fun a =>
    match T.leafDepths.find? (fun p => p.1 == a) with
    | some p => p.2
    | none => 0
  have hmem_depths : ∀ a : α, (a, len a) ∈ T.leafDepths := by
    intro a
    have haL : a ∈ T.leaves := hperm.symm.subset (Finset.mem_toList.mpr (Finset.mem_univ a))
    have hex : ∃ d, (a, d) ∈ T.leafDepths := by
      rw [← CodeTree.map_fst_leafDepths] at haL
      obtain ⟨⟨a', d⟩, hmem, ha'⟩ := List.mem_map.mp haL
      dsimp at ha'
      exact ⟨d, ha' ▸ hmem⟩
    cases hfind : T.leafDepths.find? (fun p => p.1 == a) with
    | none =>
      obtain ⟨d, hd⟩ := hex
      exact absurd (List.find?_eq_none.mp hfind (a, d) hd) (by simp)
    | some p =>
      obtain ⟨p1, p2⟩ := p
      have hp1 : p1 = a := by simpa using List.find?_some hfind
      subst hp1
      simpa [len, hfind] using List.mem_of_find?_eq_some hfind
  have hdepths_perm : T.leafDepths.Perm (syms.map fun a => (a, len a)) := by
    have hnd1 : (T.leafDepths.map Prod.fst).Nodup := by
      rw [CodeTree.map_fst_leafDepths]; exact hnodup_T
    have hnd2 : ((syms.map fun a => (a, len a)).map Prod.fst).Nodup := by
      rw [List.map_map]; simpa [Function.comp_def] using hnodup
    have hnd_L1 : T.leafDepths.Nodup := hnd1.of_map Prod.fst
    have hnd_L2 : (syms.map fun a => (a, len a)).Nodup := hnd2.of_map Prod.fst
    rw [List.perm_ext_iff_of_nodup hnd_L1 hnd_L2]
    intro ⟨a, d⟩
    constructor
    · intro hmem
      have hsame : d = len a := by
        have hmem2 := hmem_depths a
        -- Both `(a, d)` and `(a, len a)` are in `T.leafDepths`, whose `fst` map is `Nodup`.
        have hinj : ∀ L : List (α × ℕ), (L.map Prod.fst).Nodup →
            ∀ p ∈ L, ∀ q ∈ L, p.1 = q.1 → p = q := by
          intro L
          induction L with
          | nil => intro _ p hp; exact absurd hp List.not_mem_nil
          | cons x xs ih =>
            intro hnd
            simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
            intro p hp q hq hpq
            rcases List.mem_cons.mp hp with rfl | hp' <;>
            rcases List.mem_cons.mp hq with rfl | hq'
            · rfl
            · exact absurd ⟨q, hq', hpq.symm⟩ hnd.1
            · exact absurd ⟨p, hp', hpq⟩ hnd.1
            · exact ih hnd.2 p hp' q hq' hpq
        exact congrArg Prod.snd (hinj T.leafDepths hnd1 (a, d) hmem (a, len a) hmem2 rfl)
      subst hsame
      exact List.mem_map.mpr ⟨a, Finset.mem_toList.mpr (Finset.mem_univ a), rfl⟩
    · intro hmem
      obtain ⟨a', -, heq⟩ := List.mem_map.mp hmem
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact hmem_depths a'
  have hkraft : (∑ a : α, (2 : ℝ) ^ (-(Nat.cast (len a) : ℝ))) = 1 := by
    have hsum_list : (syms.map fun a => (2 : ℝ) ^ (-(Nat.cast (len a) : ℝ))).sum =
        ∑ a : α, (2 : ℝ) ^ (-(Nat.cast (len a) : ℝ)) := by
      simp [syms]
    rw [← hsum_list]
    have hmap := (hdepths_perm.map fun p => (2 : ℝ) ^ (-(Nat.cast p.2 : ℝ))).sum_eq
    rw [List.map_map] at hmap
    exact hmap.symm.trans (codeTree_leafDepths_kraft_eq_one T)
  have hwpl_eq : (∑ a : α, w a * (Nat.cast (len a) : ℝ)) = T.weightedPathLength w := by
    rw [CodeTree.weightedPathLength_eq_sum_leafDepths]
    have hmap := (hdepths_perm.map fun p : α × ℕ => p.2 • w p.1).sum_eq
    rw [hmap, List.map_map]
    have hsum_list : (syms.map fun a => w a * (Nat.cast (len a) : ℝ)).sum =
        ∑ a : α, w a * (Nat.cast (len a) : ℝ) := by
      simp [syms]
    rw [← hsum_list]
    congr 1
    refine List.map_congr_left fun a _ => ?_
    simp [nsmul_eq_mul, mul_comm]
  -- Compare against Shannon–Fano lengths `ℓ a := ⌈-log₂(w a)⌉₊` via Binary Kraft Theorem.
  let ℓ : α → ℕ := fun a => ⌈-Real.logb 2 (w a)⌉₊
  have hkraft_SF : (∑ a ∈ (Finset.univ : Finset α), (1 / 2 : ℝ) ^ ℓ a) ≤ 1 := by
    calc (∑ a ∈ (Finset.univ : Finset α), (1 / 2 : ℝ) ^ ℓ a)
        ≤ ∑ a ∈ (Finset.univ : Finset α), w a := by
          refine Finset.sum_le_sum fun a _ => ?_
          have hceil : -Real.logb 2 (w a) ≤ (ℓ a : ℝ) := Nat.le_ceil _
          have h2 : (1 / 2 : ℝ) ^ ℓ a = (2 : ℝ) ^ (-(ℓ a : ℝ)) := by
            rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, one_div, inv_pow]
          rw [h2]
          calc (2 : ℝ) ^ (-(ℓ a : ℝ))
              ≤ (2 : ℝ) ^ (Real.logb 2 (w a)) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
            _ = w a := Real.rpow_logb (by norm_num) (by norm_num) (hw a)
      _ = 1 := hsum
  obtain ⟨code, hinj, hpf, hlen⟩ :=
    (exists_isPrefixFree_iff_kraft_le_one (Finset.univ : Finset α) ℓ).mpr hkraft_SF
  have hopt := hbuild.weightedPathLength_le_of_isPrefixFree hne hnodup (fun a _ => (hw a).le)
    (by simpa [syms] using hinj) (by simpa [syms] using hpf)
  have hSF_le : (syms.map fun a => (code a).length • w a).sum ≤ shannonEntropy w + 1 := by
    have hsum_list : (syms.map fun a => (code a).length • w a).sum =
        ∑ a : α, w a * ((ℓ a : ℝ)) := by
      have h1 : (syms.map fun a => (code a).length • w a) =
          syms.map fun a => w a * (ℓ a : ℝ) := by
        refine List.map_congr_left fun a _ => ?_
        rw [hlen a (Finset.mem_univ a), nsmul_eq_mul, mul_comm]
      rw [h1]
      simp [syms]
    rw [hsum_list, shannonEntropy, ← hsum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    simp only [hw a, ↓reduceIte]
    have hwa_le : w a ≤ 1 := by
      calc w a ≤ ∑ b : α, w b := Finset.single_le_sum (fun b _ => (hw b).le) (Finset.mem_univ a)
        _ = 1 := hsum
    have hlog_nonneg : 0 ≤ -Real.logb 2 (w a) := by
      have hle : Real.logb 2 (w a) ≤ Real.logb 2 1 :=
        Real.logb_le_logb_of_le (by norm_num) (hw a) hwa_le
      simp only [Real.logb_one] at hle
      linarith
    have hceil_lt : (ℓ a : ℝ) ≤ -Real.logb 2 (w a) + 1 :=
      (Nat.ceil_lt_add_one hlog_nonneg).le
    nlinarith [hw a]
  exact ⟨T, len, hT, hkraft, hwpl_eq, hwpl_eq.le.trans (hopt.trans hSF_le)⟩

end HuffmanBound

/-! ### 2. Greedy density-restoring partition (`lem:density-restoring-partition`) -/

section DensityRestoringPartition

/-- Telescoping bound `∑_{t} (q_t - q_{t+1}) * ln(1 / q_t) ≤ q_0 - q_0 * ln q_0` for a sequence
of positive weights stepping down from `q_0` to `0`. -/
private theorem step_log_bound {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hba : b ≤ a) :
    (a - b) * (-Real.log a) ≤ (a - a * Real.log a) - (b - if b = 0 then 0 else b * Real.log b) := by
  by_cases hb0 : b = 0
  · subst hb0
    simp only [sub_zero, ↓reduceIte]
    linarith
  · simp only [hb0, ↓reduceIte]
    have hbpos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
    have hlog : Real.log (a / b) ≤ a / b - 1 := Real.log_le_sub_one_of_pos (div_pos ha hbpos)
    rw [Real.log_div ha.ne' hbpos.ne'] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hbpos.le
    have hcancel : b * (a / b - 1) = a - b := by field_simp
    rw [hcancel] at hmul
    linarith

/-- One greedy extraction step: given nonempty `R ⊆ {0, 1}^ι` fixed on `I₀`, either `R` is already
`γ`-dense on `I₀ᶜ`, or there exists a nonempty `J ⊆ I₀ᶜ` and `a : ι → Bool` such that the slice
`S = R.filter (∀ i ∈ J, x i = a i)` satisfies `|S| > |R| * 2^{-γ |J|}`, `IsFixedOn S (I₀ ∪ J)`,
and `IsGammaDense γ S (I₀ ∪ J)ᶜ`. -/
private theorem exists_greedy_dense_slice {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : Finset (ι → Bool)} (hR : R.Nonempty) {I₀ : Finset ι} (hfix : IsFixedOn R I₀)
    {γ : ℝ} :
    IsGammaDense γ R I₀ᶜ ∨
      ∃ (J : Finset ι) (a : ι → Bool),
        J ⊆ I₀ᶜ ∧ J.Nonempty ∧
        let S := R.filter fun x => ∀ i ∈ J, x i = a i
        S.Nonempty ∧
        (R.card : ℝ) * (2 : ℝ) ^ (-(γ * (J.card : ℝ))) < (S.card : ℝ) ∧
        IsFixedOn S (I₀ ∪ J) ∧
        IsGammaDense γ S (I₀ ∪ J)ᶜ := by
  classical
  by_cases hd : IsGammaDense γ R I₀ᶜ
  · exact Or.inl hd
  · right
    -- Collect all violating subsets `J ⊆ I₀ᶜ`.
    let bad : Finset (Finset ι) :=
      (I₀ᶜ.powerset).filter fun J =>
        ∃ a : ι → Bool,
          (R.card : ℝ) * (2 : ℝ) ^ (-(γ * (J.card : ℝ))) <
            ((R.filter fun x => ∀ i ∈ J, x i = a i).card : ℝ)
    have hbad_ne : bad.Nonempty := by
      rw [isGammaDense_iff] at hd
      push Not at hd
      obtain ⟨J, hJsub, a, ha⟩ := hd hR
      exact ⟨J, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hJsub, a, ha⟩⟩
    obtain ⟨J, hJmem, hJmax⟩ := Finset.exists_max_image bad Finset.card hbad_ne
    obtain ⟨hJpow, a, ha⟩ := Finset.mem_filter.mp hJmem
    have hJsub : J ⊆ I₀ᶜ := Finset.mem_powerset.mp hJpow
    have hJne : J.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      subst hempty
      simp only [Finset.notMem_empty, false_implies, implies_true, Finset.filter_true,
        Finset.card_empty, Nat.cast_zero, mul_zero, neg_zero, Real.rpow_zero, mul_one,
        lt_self_iff_false] at ha
    set S : Finset (ι → Bool) := R.filter fun x => ∀ i ∈ J, x i = a i
    have hRpos : (0 : ℝ) < (R.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hR)
    have hSne : S.Nonempty := by
      have hpos : (0 : ℝ) < (S.card : ℝ) := lt_trans (by positivity) ha
      exact Finset.card_pos.mp (Nat.cast_pos.mp hpos)
    have hSfix : IsFixedOn S (I₀ ∪ J) := by
      obtain ⟨a₀, ha₀⟩ := hfix
      refine ⟨fun i => if i ∈ I₀ then a₀ i else a i, fun x hx i hi => ?_⟩
      obtain ⟨hxR, hxJ⟩ := Finset.mem_filter.mp hx
      rcases Finset.mem_union.mp hi with hi₀ | hiJ
      · simp [hi₀, ha₀ x hxR i hi₀]
      · have hi₀ : i ∉ I₀ := Finset.mem_compl.mp (hJsub hiJ)
        simp [hi₀, hxJ i hiJ]
    have hSdense : IsGammaDense γ S (I₀ ∪ J)ᶜ := by
      refine ⟨hSne, fun K hK b => ?_⟩
      by_cases hKe : K = ∅
      · subst hKe
        simp only [Finset.notMem_empty, false_implies, implies_true, Finset.filter_true,
          Finset.card_empty, Nat.cast_zero, mul_zero, neg_zero, Real.rpow_zero, mul_one, le_refl]
      · have hKne : K.Nonempty := Finset.nonempty_iff_ne_empty.mpr hKe
        have hdisj : Disjoint J K := Finset.disjoint_left.mpr fun i hiJ hiK =>
          (Finset.mem_compl.mp (hK hiK)) (Finset.mem_union_right I₀ hiJ)
        have hJKsub : J ∪ K ⊆ I₀ᶜ := by
          intro i hi
          rcases Finset.mem_union.mp hi with hiJ | hiK
          · exact hJsub hiJ
          · exact Finset.mem_compl.mpr fun hi₀ =>
              (Finset.mem_compl.mp (hK hiK)) (Finset.mem_union_left J hi₀)
        have hJK_not_bad : J ∪ K ∉ bad := by
          intro hmem
          have hle := hJmax (J ∪ K) hmem
          rw [Finset.card_union_of_disjoint hdisj] at hle
          have hKpos : 0 < K.card := Finset.card_pos.mpr hKne
          omega
        let c : ι → Bool := fun i => if i ∈ J then a i else b i
        have hfilt_eq : S.filter (fun x => ∀ i ∈ K, x i = b i) =
            R.filter fun x => ∀ i ∈ J ∪ K, x i = c i := by
          ext x
          simp only [S, Finset.mem_filter, Finset.mem_union]
          constructor
          · rintro ⟨⟨hxR, hxJ⟩, hxK⟩
            refine ⟨hxR, fun i hi => ?_⟩
            rcases hi with hiJ | hiK
            · simp [c, hiJ, hxJ i hiJ]
            · have hiJ : i ∉ J := fun h => Finset.disjoint_left.mp hdisj h hiK
              simp [c, hiJ, hxK i hiK]
          · rintro ⟨hxR, hxJK⟩
            refine ⟨⟨hxR, fun i hiJ => by simpa [c, hiJ] using hxJK i (Or.inl hiJ)⟩,
              fun i hiK => ?_⟩
            have hiJ : i ∉ J := fun h => Finset.disjoint_left.mp hdisj h hiK
            simpa [c, hiJ] using hxJK i (Or.inr hiK)
        have hle_R : ((R.filter fun x => ∀ i ∈ J ∪ K, x i = c i).card : ℝ) ≤
            (R.card : ℝ) * (2 : ℝ) ^ (-(γ * ((J ∪ K).card : ℝ))) := by
          by_contra hgt
          push Not at hgt
          exact hJK_not_bad (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hJKsub, c, hgt⟩)
        rw [hfilt_eq]
        calc ((R.filter fun x => ∀ i ∈ J ∪ K, x i = c i).card : ℝ)
            ≤ (R.card : ℝ) * (2 : ℝ) ^ (-(γ * ((J ∪ K).card : ℝ))) := hle_R
          _ = ((R.card : ℝ) * (2 : ℝ) ^ (-(γ * (J.card : ℝ)))) *
                (2 : ℝ) ^ (-(γ * (K.card : ℝ))) := by
              rw [Finset.card_union_of_disjoint hdisj, Nat.cast_add, mul_add, neg_add,
                Real.rpow_add (by norm_num : (0 : ℝ) < 2), mul_assoc]
          _ ≤ (S.card : ℝ) * (2 : ℝ) ^ (-(γ * (K.card : ℝ))) :=
              mul_le_mul_of_nonneg_right ha.le (by positivity)
    exact ⟨J, a, hJsub, hJne, hSne, ha, hSfix, hSdense⟩

/-- **Greedy Density-Restoring Partition with exact entropy–codimension trade-off**
(`lem:density-restoring-partition`, [GPW20, CFKMP21], `main.tex:816-829`):
given any nonempty `X ⊆ {0, 1}^ι` fixed on `I₀` and any `γ : ℝ`, there exists a partition of `X`
into `k ≥ 1` nonempty pieces `X_m = X.filter (msg · = m)` with fixed sets `I m ⊇ I₀` such that:
1. Every piece `X_m` is fixed on `I m` and `γ`-dense on `(I m)ᶜ`;
2. **Key entropy inequality (★)**:
   `∑ m, (|X_m| / |X|) * log₂(|X| / |X_m|) ≤ γ * ∑ m, (|X_m| / |X|) * (|I m| - |I₀|) + 1 / ln 2`. -/
theorem exists_density_restoring_partition {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Finset (ι → Bool)} (hX : X.Nonempty) {I₀ : Finset ι} (hfix : IsFixedOn X I₀)
    (γ : ℝ) :
    ∃ (k : ℕ) (msg : (ι → Bool) → Fin k) (I : Fin k → Finset ι),
      0 < k ∧
      (∀ m : Fin k, I₀ ⊆ I m) ∧
      (∀ m : Fin k,
        let Xm := X.filter fun x => msg x = m
        Xm.Nonempty ∧ IsFixedOn Xm (I m) ∧ IsGammaDense γ Xm (I m)ᶜ) ∧
      (∑ m : Fin k, ((X.filter fun x => msg x = m).card : ℝ) *
          Real.logb 2 ((X.card : ℝ) / ((X.filter fun x => msg x = m).card : ℝ))) ≤
        γ * (∑ m : Fin k, ((X.filter fun x => msg x = m).card : ℝ) *
            (((I m).card - I₀.card : ℕ) : ℝ)) +
        (X.card : ℝ) / Real.log 2 := by
  classical
  -- Induct on `n = R.card` proving the exact potential form with `Φ_log(R) = |R| - |R| ln |R|`!
  suffices hgen : ∀ n : ℕ, ∀ R : Finset (ι → Bool), R.card = n → R.Nonempty → IsFixedOn R I₀ →
      ∃ (k : ℕ) (msg : (ι → Bool) → Fin k) (I : Fin k → Finset ι),
        0 < k ∧
        (∀ m : Fin k, I₀ ⊆ I m) ∧
        (∀ m : Fin k,
          let Rm := R.filter fun x => msg x = m
          Rm.Nonempty ∧ IsFixedOn Rm (I m) ∧ IsGammaDense γ Rm (I m)ᶜ) ∧
        (∑ m : Fin k, ((R.filter fun x => msg x = m).card : ℝ) *
            (-Real.log ((R.filter fun x => msg x = m).card : ℝ))) ≤
          γ * Real.log 2 * (∑ m : Fin k, ((R.filter fun x => msg x = m).card : ℝ) *
              (((I m).card - I₀.card : ℕ) : ℝ)) +
          ((R.card : ℝ) - (R.card : ℝ) * Real.log (R.card : ℝ)) by
    obtain ⟨k, msg, I, hk, hsub, hpieces, hlog⟩ := hgen X.card X rfl hX hfix
    refine ⟨k, msg, I, hk, hsub, hpieces, ?_⟩
    have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have hXpos : (0 : ℝ) < (X.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hX)
    have hsum_card : ∑ m : Fin k, ((X.filter fun x => msg x = m).card : ℝ) = (X.card : ℝ) := by
      exact_mod_cast (Finset.sum_card_fiberwise_eq_card_filter X Finset.univ msg).trans (by simp)
    have hLHS :
        (∑ m : Fin k, ((X.filter fun x => msg x = m).card : ℝ) *
            Real.logb 2 ((X.card : ℝ) / ((X.filter fun x => msg x = m).card : ℝ))) * Real.log 2 =
          (∑ m : Fin k, ((X.filter fun x => msg x = m).card : ℝ) *
              (-Real.log ((X.filter fun x => msg x = m).card : ℝ))) +
            (X.card : ℝ) * Real.log (X.card : ℝ) := by
      rw [Finset.sum_mul]
      have hterm : ∀ m : Fin k,
          ((X.filter fun x => msg x = m).card : ℝ) *
              Real.logb 2 ((X.card : ℝ) / ((X.filter fun x => msg x = m).card : ℝ)) * Real.log 2 =
            ((X.filter fun x => msg x = m).card : ℝ) *
              (-Real.log ((X.filter fun x => msg x = m).card : ℝ)) +
            ((X.filter fun x => msg x = m).card : ℝ) * Real.log (X.card : ℝ) := by
        intro m
        have hmpos : (0 : ℝ) < ((X.filter fun x => msg x = m).card : ℝ) :=
          Nat.cast_pos.mpr (Finset.card_pos.mpr (hpieces m).1)
        rw [Real.logb, mul_assoc, div_mul_cancel₀ _ hlog2.ne', Real.log_div hXpos.ne' hmpos.ne']
        ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, hsum_card]
    rw [← mul_le_mul_iff_left₀ hlog2, hLHS]
    have hRHS :
        (γ * (∑ m : Fin k, ((X.filter fun x => msg x = m).card : ℝ) *
              (((I m).card - I₀.card : ℕ) : ℝ)) +
            (X.card : ℝ) / Real.log 2) * Real.log 2 =
          γ * Real.log 2 * (∑ m : Fin k, ((X.filter fun x => msg x = m).card : ℝ) *
              (((I m).card - I₀.card : ℕ) : ℝ)) + (X.card : ℝ) := by
      field_simp
    rw [hRHS]
    linarith
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro R hRcard hRne hRfix
    rcases exists_greedy_dense_slice hRne hRfix (γ :=
      γ) with hd | ⟨J, a, hJsub, hJne, hSne, hSlt, hSfix, hSdense⟩
    · -- Already `γ`-dense: single piece `(R, I₀)`.
      refine ⟨1, fun _ => 0, fun _ => I₀, Nat.one_pos, fun _ => Finset.Subset.refl _, fun m => ?_,
        ?_⟩
      · fin_cases m
        simpa using ⟨hRne, hRfix, hd⟩
      · simp only [Fin.sum_univ_one, Fin.isValue, Finset.filter_true, Nat.sub_self, Nat.cast_zero,
          mul_zero]
        have hRnonneg : (0 : ℝ) ≤ (R.card : ℝ) := Nat.cast_nonneg _
        linarith
    · set S : Finset (ι → Bool) := R.filter fun x => ∀ i ∈ J, x i = a i
      have hSsub : S ⊆ R := Finset.filter_subset _ R
      have hSpos : 0 < S.card := Finset.card_pos.mpr hSne
      have hdisj_I₀J : Disjoint I₀ J := Finset.disjoint_left.mpr fun i hi₀ hiJ =>
        (Finset.mem_compl.mp (hJsub hiJ)) hi₀
      have hJcard_eq : (I₀ ∪ J).card - I₀.card = J.card := by
        rw [Finset.card_union_of_disjoint hdisj_I₀J]; omega
      -- Log inequality for the extracted slice `S`:
      -- `|S| * (-ln |S|) ≤ γ * ln 2 * |S| * |J| + |S| * (-ln |R|)`.
      have hS_log :
          (S.card : ℝ) * (-Real.log (S.card : ℝ)) ≤
            γ * Real.log 2 * ((S.card : ℝ) * (J.card : ℝ)) +
              (S.card : ℝ) * (-Real.log (R.card : ℝ)) := by
        have hRpos : (0 : ℝ) < (R.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hRne)
        have hSposR : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hSpos
        have hlog_lt := Real.log_lt_log (by positivity) hSlt
        rw [Real.log_mul hRpos.ne' (by positivity),
          Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hlog_lt
        have h1 : -Real.log (S.card : ℝ) ≤
          γ * Real.log 2 * (J.card : ℝ) + (-Real.log (R.card : ℝ)) := by
          linarith
        nlinarith
      by_cases hRem : (R \ S).Nonempty
      · set R' := R \ S
        have hR'card_lt : R'.card < n := by
          have hadd := Finset.card_sdiff_add_card_eq_card hSsub
          dsimp only [R']
          omega
        have hR'fix : IsFixedOn R' I₀ := by
          obtain ⟨a₀, ha₀⟩ := hRfix
          exact ⟨a₀, fun x hx => ha₀ x (Finset.mem_sdiff.mp hx).1⟩
        obtain ⟨k', msg', I', hk', hsub', hpieces', hlog'⟩ :=
          ih R'.card hR'card_lt R' rfl hRem hR'fix
        -- Combine piece `0 := S` with pieces `1..k'` from `R'`.
        let msg : (ι → Bool) → Fin (k' + 1) := fun x =>
          if x ∈ S then 0 else (msg' x).succ
        let I : Fin (k' + 1) → Finset ι := Fin.cases (I₀ ∪ J) I'
        have hfilt0 : R.filter (fun x => msg x = 0) = S := by
          ext x
          simp only [msg, Finset.mem_filter]
          constructor
          · rintro ⟨_, h⟩
            by_contra hxS
            simp only [hxS, ↓reduceIte] at h
            exact Fin.succ_ne_zero _ h
          · intro hxS
            exact ⟨hSsub hxS, by simp [hxS]⟩
        have hfiltS : ∀ m : Fin k', R.filter (fun x => msg x = m.succ) =
            R'.filter (fun x => msg' x = m) := by
          intro m
          ext x
          simp only [msg, R', Finset.mem_filter, Finset.mem_sdiff]
          constructor
          · rintro ⟨hxR, h⟩
            by_cases hxS : x ∈ S
            · simp only [hxS, ↓reduceIte] at h; exact absurd h.symm (Fin.succ_ne_zero _)
            · simp only [hxS, ↓reduceIte] at h
              exact ⟨⟨hxR, hxS⟩, Fin.succ_injective _ h⟩
          · rintro ⟨⟨hxR, hxS⟩, hm⟩
            exact ⟨hxR, by simp [hxS, hm]⟩
        refine ⟨k' + 1, msg, I, Nat.succ_pos _, fun m => Fin.cases Finset.subset_union_left hsub' m,
          fun m => ?_, ?_⟩
        · refine Fin.cases ?_ (fun m' => ?_) m
          · simp only [I, Fin.cases_zero, hfilt0]
            exact ⟨hSne, hSfix, hSdense⟩
          · simp only [I, Fin.cases_succ, hfiltS m']
            exact hpieces' m'
        · rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
          simp only [I, Fin.cases_zero, Fin.cases_succ, hfilt0, hfiltS, hJcard_eq, mul_add]
          have hcard_eq : (S.card : ℝ) = (R.card : ℝ) - (R'.card : ℝ) := by
            have hadd : R'.card + S.card = R.card := Finset.card_sdiff_add_card_eq_card hSsub
            have : (R'.card : ℝ) + (S.card : ℝ) = (R.card : ℝ) := by exact_mod_cast hadd
            linarith
          have hstep := step_log_bound (a := (R.card : ℝ)) (b := (R'.card : ℝ))
            (Nat.cast_pos.mpr (Finset.card_pos.mpr hRne)) (Nat.cast_nonneg _)
            (Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset))
          have hR'ne0 : (R'.card : ℝ) ≠ 0 :=
            (Nat.cast_pos.mpr (Finset.card_pos.mpr hRem)).ne'
          simp only [hR'ne0, ↓reduceIte] at hstep
          rw [← hcard_eq] at hstep
          linarith
      · -- `R \ S = ∅`, so `S = R` is the sole piece!
        have hSR : S = R := Finset.Subset.antisymm hSsub (fun x hx => by
          by_contra hxS
          exact hRem ⟨x, Finset.mem_sdiff.mpr ⟨hx, hxS⟩⟩)
        refine ⟨1, fun _ => 0, fun _ => I₀ ∪ J, Nat.one_pos, fun _ => Finset.subset_union_left,
          fun m => ?_, ?_⟩
        · fin_cases m
          have hfilt : (R.filter fun _ => (0 : Fin 1) = ⟨0, Nat.one_pos⟩) = R :=
            Finset.filter_true_of_mem fun _ _ => rfl
          rw [hfilt, ← hSR]
          exact ⟨hSne, hSfix, hSdense⟩
        · simp only [Fin.sum_univ_one, Fin.isValue, Finset.filter_true, hJcard_eq]
          rw [hSR] at hS_log
          have hRnonneg : (0 : ℝ) ≤ (R.card : ℝ) := Nat.cast_nonneg _
          linarith

/-- **Sharp `lem:density-restoring-partition` (`main.tex:816-829`)**: for `0 ≤ γ < 1`, the expected
codimension of the greedy density-restoring partition of `X ⊆ {0, 1}^ι` is at most
`(|ι| - H_∞(X) + 1 / ln 2) / (1 - γ)`, where `H_∞(X) = log₂ |X|`. -/
theorem density_restoring_partition_expected_codim {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Finset (ι → Bool)} (hX : X.Nonempty) {γ : ℝ} (hγ : γ < 1) :
    ∃ (k : ℕ) (msg : (ι → Bool) → Fin k) (I : Fin k → Finset ι),
      0 < k ∧
      (∀ m : Fin k,
        let Xm := X.filter fun x => msg x = m
        Xm.Nonempty ∧ IsFixedOn Xm (I m) ∧ IsGammaDense γ Xm (I m)ᶜ) ∧
      (∑ m : Fin k, (((X.filter fun x => msg x = m).card : ℝ) / (X.card : ℝ)) * ((I m).card : ℝ)) ≤
        ((Fintype.card ι : ℝ) - Real.logb 2 (X.card : ℝ) + 1 / Real.log 2) / (1 - γ) := by
  have hfix0 : IsFixedOn X ∅ := ⟨fun _ => false, fun _ _ _ hi => absurd hi (Finset.notMem_empty _)⟩
  obtain ⟨k, msg, I, hk, -, hpieces, hent⟩ := exists_density_restoring_partition hX hfix0 γ
  refine ⟨k, msg, I, hk, hpieces, ?_⟩
  have hXpos : (0 : ℝ) < (X.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hX)
  have h1γ : 0 < 1 - γ := by linarith
  -- Lower bound each `log₂(|X| / |X_m|)` via `|X_m| ≤ 2^{|ι| - |I m|}`.
  have hlow :
      ∑ m : Fin k, ((X.filter fun x => msg x = m).card : ℝ) *
          (((I m).card : ℝ) - ((Fintype.card ι : ℝ) - Real.logb 2 (X.card : ℝ))) ≤
        ∑ m : Fin k, ((X.filter fun x => msg x = m).card : ℝ) *
          Real.logb 2 ((X.card : ℝ) / ((X.filter fun x => msg x = m).card : ℝ)) := by
    refine Finset.sum_le_sum fun m _ => ?_
    have hmpos : (0 : ℝ) < ((X.filter fun x => msg x = m).card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr (hpieces m).1)
    have hcard_le : ((X.filter fun x => msg x = m).card : ℝ) ≤
        (2 : ℝ) ^ (Fintype.card ι - (I m).card) := by
      exact_mod_cast card_le_of_isFixedOn (hpieces m).2.1
    have hlog_le : Real.logb 2 ((X.filter fun x => msg x = m).card : ℝ) ≤
        (Fintype.card ι : ℝ) - ((I m).card : ℝ) := by
      have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hmpos hcard_le
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one,
        Nat.cast_sub (Finset.card_le_univ (I m))] at h1
      exact h1
    rw [Real.logb_div hXpos.ne' hmpos.ne']
    nlinarith
  have hsum_card : ∑ m : Fin k, ((X.filter fun x => msg x = m).card : ℝ) = (X.card : ℝ) := by
    exact_mod_cast (Finset.sum_card_fiberwise_eq_card_filter X Finset.univ msg).trans (by simp)
  have hEcod :
      (1 - γ) * ∑ m : Fin k, ((X.filter fun x => msg x = m).card : ℝ) * ((I m).card : ℝ) ≤
        (X.card : ℝ) * ((Fintype.card ι : ℝ) - Real.logb 2 (X.card : ℝ) + 1 / Real.log 2) := by
    simp only [Finset.card_empty, Nat.sub_zero] at hent
    have hexpand :
        ∑ m : Fin k, ((X.filter fun x => msg x = m).card : ℝ) *
            (((I m).card : ℝ) - ((Fintype.card ι : ℝ) - Real.logb 2 (X.card : ℝ))) =
          (∑ m : Fin k, ((X.filter fun x => msg x = m).card : ℝ) * ((I m).card : ℝ)) -
            (X.card : ℝ) * ((Fintype.card ι : ℝ) - Real.logb 2 (X.card : ℝ)) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_card]
    rw [hexpand] at hlow
    have hcomb : (1 - γ) *
        ∑ m : Fin k, ((X.filter fun x => msg x = m).card : ℝ) * ((I m).card : ℝ) ≤
        (X.card : ℝ) * ((Fintype.card ι : ℝ) - Real.logb 2 (X.card : ℝ)) +
          (X.card : ℝ) / Real.log 2 := by
      linarith
    have hrhs : (X.card : ℝ) * ((Fintype.card ι : ℝ) - Real.logb 2 (X.card : ℝ)) +
          (X.card : ℝ) / Real.log 2 =
        (X.card : ℝ) * ((Fintype.card ι : ℝ) - Real.logb 2 (X.card : ℝ) + 1 / Real.log 2) := by
      ring
    linarith
  rw [le_div_iff₀ h1γ]
  have hdiv :
      (∑ m : Fin k, (((X.filter fun x => msg x = m).card : ℝ) / (X.card : ℝ)) * ((I m).card : ℝ)) *
          (1 - γ) =
        ((1 - γ) * ∑ m : Fin k, ((X.filter fun x => msg x = m).card : ℝ) * ((I m).card : ℝ)) /
          (X.card : ℝ) := by
    rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun m _ => by ring
  rw [hdiv, div_le_iff₀ hXpos, mul_comm _ (X.card : ℝ)]
  exact hEcod

/-- **Formalization Note witness (`main.tex:827`)**: the `1 / (1 - γ)` factor in
`lem:density-restoring-partition` is necessary! On the `m`-fold parity subspace
`X = {x ∈ ({0, 1}²)^m | ∀ i, x (i, 0) = x (i, 1)}` (`N = 2m`, `|X| = 2^m`, so
`N - H_∞(X) = m`), every nonempty subset `S ⊆ X` that is fixed on `I` and `0.6`-dense on `Iᶜ`
must have `I = univ` and hence codimension `2m = 2 * (N - H_∞(X))`, ruling out an upper bound
`N - H_∞(X) + O(1)` independent of `γ`. -/
theorem density_restoring_codim_requires_inv_one_sub_gamma (m : ℕ) :
    let X : Finset (Fin m × Fin 2 → Bool) :=
      Finset.univ.filter fun x => ∀ i : Fin m, x (i, 0) = x (i, 1)
    X.card = 2 ^ m ∧
    ∀ {S : Finset (Fin m × Fin 2 → Bool)} {I : Finset (Fin m × Fin 2)},
      S ⊆ X → IsFixedOn S I → IsGammaDense (0.6 : ℝ) S Iᶜ → I.card = 2 * m := by
  intro X
  have hXcard : X.card = 2 ^ m := by
    let e : {x : Fin m × Fin 2 → Bool // ∀ i : Fin m, x (i, 0) = x (i, 1)} ≃ (Fin m → Bool) :=
      { toFun := fun x i => x.1 (i, 0)
        invFun := fun f => ⟨fun p => f p.1, fun _ => rfl⟩
        left_inv := fun ⟨x, hx⟩ => by
          ext ⟨i, j⟩
          fin_cases j
          · rfl
          · exact hx i
        right_inv := fun _ => rfl }
    have h1 : X.card =
        Fintype.card {x : Fin m × Fin 2 → Bool // ∀ i : Fin m, x (i, 0) = x (i, 1)} := by
      rw [← Fintype.card_subtype]
    rw [h1, Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  refine ⟨hXcard, fun {S I} hSX hfix hdense => ?_⟩
  have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hdense.1)
  have hIuniv : I = Finset.univ := by
    ext ⟨i, j⟩
    simp only [Finset.mem_univ, iff_true]
    by_contra hnot
    -- Let `j'` be the other bit in `Fin 2`.
    let j' : Fin 2 := 1 - j
    have hpair : ∀ x ∈ S, x (i, j) = x (i, j') := by
      intro x hx
      have hxeq := (Finset.mem_filter.mp (hSX hx)).2 i
      fin_cases j
      · simpa [j'] using hxeq
      · simpa [j'] using hxeq.symm
    by_cases hother : (i, j') ∈ I
    · -- Since `S` is fixed on `I` and `(i, j') ∈ I`, `x (i, j) = x (i, j')` is constant on `S`,
      -- contradicting `0.6`-density on `{(i, j)} ⊆ Iᶜ` (`1 > 2^{-0.6}`).
      obtain ⟨a, ha⟩ := hfix
      have hJsub : ({(i, j)} : Finset (Fin m × Fin 2)) ⊆ Iᶜ := by
        intro p hp
        rw [Finset.mem_singleton.mp hp]
        exact Finset.mem_compl.mpr hnot
      have hbound := hdense.2 {(i, j)} hJsub (fun _ => a (i, j'))
      have hfilt : (S.filter fun x => ∀ p ∈ ({(i, j)} : Finset (Fin m × Fin 2)),
          x p = a (i, j')) = S := by
        refine Finset.filter_true_of_mem fun x hx p hp => ?_
        rw [Finset.mem_singleton.mp hp, hpair x hx, ha x hx (i, j') hother]
      rw [hfilt, Finset.card_singleton, Nat.cast_one, mul_one] at hbound
      have hlt : (2 : ℝ) ^ (-(0.6 : ℝ)) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
      nlinarith
    · -- Neither `(i, j)` nor `(i, j')` lies in `I`. On `J = {(i, j), (i, j')} ⊆ Iᶜ`,
      -- every `x ∈ S` has `x (i, j) = x (i, j')`, so the two constant assignments cover `S`,
      -- forcing one to have count `≥ |S|/2 > |S| * 2^{-1.2}`, contradicting `0.6`-density.
      have hne_pair : (i, j) ≠ (i, j') := by
        intro h
        have hj : j = j' := congrArg Prod.snd h
        fin_cases j <;> simp [j'] at hj
      let J : Finset (Fin m × Fin 2) := {(i, j), (i, j')}
      have hJcard : J.card = 2 := Finset.card_pair hne_pair
      have hJsub : J ⊆ Iᶜ := by
        intro p hp
        rcases Finset.mem_insert.mp hp with rfl | hp'
        · exact Finset.mem_compl.mpr hnot
        · rw [Finset.mem_singleton.mp hp']
          exact Finset.mem_compl.mpr hother
      have h0 := hdense.2 J hJsub (fun _ => false)
      have h1 := hdense.2 J hJsub (fun _ => true)
      have hcover : S.card ≤
          (S.filter fun x => ∀ p ∈ J, x p = false).card +
          (S.filter fun x => ∀ p ∈ J, x p = true).card := by
        have hsub : S ⊆ (S.filter fun x => ∀ p ∈ J, x p = false) ∪
            (S.filter fun x => ∀ p ∈ J, x p = true) := by
          intro x hx
          rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
          cases hval : x (i, j) with
          | false =>
            left
            refine ⟨hx, fun p hp => ?_⟩
            rcases Finset.mem_insert.mp hp with rfl | hp'
            · exact hval
            · rw [Finset.mem_singleton.mp hp', ← hpair x hx, hval]
          | true =>
            right
            refine ⟨hx, fun p hp => ?_⟩
            rcases Finset.mem_insert.mp hp with rfl | hp'
            · exact hval
            · rw [Finset.mem_singleton.mp hp', ← hpair x hx, hval]
        exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hcast : (S.card : ℝ) ≤
          ((S.filter fun x => ∀ p ∈ J, x p = false).card : ℝ) +
          ((S.filter fun x => ∀ p ∈ J, x p = true).card : ℝ) := by
        exact_mod_cast hcover
      rw [hJcard] at h0 h1
      have hsum : (S.card : ℝ) ≤ (S.card : ℝ) * (2 * (2 : ℝ) ^ (-((0.6 : ℝ) * (2 : ℝ)))) := by
        linarith
      have hlt : 2 * (2 : ℝ) ^ (-((0.6 : ℝ) * (2 : ℝ))) < 1 := by
        have heq : 2 * (2 : ℝ) ^ (-((0.6 : ℝ) * (2 : ℝ))) = (2 : ℝ) ^ (-(0.2 : ℝ)) := by
          have h1 : (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-((0.6 : ℝ) * (2 : ℝ))) =
              (2 : ℝ) ^ (-(0.2 : ℝ)) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            congr 1; norm_num
          simpa using h1
        rw [heq]
        exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
      nlinarith
  rw [hIuniv, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  ring

end DensityRestoringPartition

end Papers.arxiv_2411_03296
