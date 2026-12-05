module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fengxing Zhu, "Bootstrap percolation on a
   generalized Hamming cube", arXiv:2412.20982v4, https://arxiv.org/abs/2412.20982v4. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_20982.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

import PaperLib.InformationTheory.Coding.SpherePacking
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Generalized Hamming Cube Bootstrap Percolation: Minimum Percolating Sets (Lower Bounds)

This module proves the general lower bound on the minimum $r$-neighbor percolating set size
$m(Q_{n,k}, r)$ (`SimpleGraph.neighborPercolationNum (qnkGraph n k) r`), the repaired asymptotic
bounds `(8')–(11')`, and explicit counterexamples to Theorem `\label{thm: min-set}`
(Equations `(8)–(11)`, originally Corollary `(25)–(28)` in `v1`) in `arXiv:2412.20982v4`.

## Main declarations

* `Papers.arxiv_2412_20982.theorem_lower_bound_of_le` and
  `Papers.arxiv_2412_20982.lemma_lower_bound`:
  lower bound $m(Q_{n,k}, r) \ge \delta 2^{n'}$ (Lemma `\label{lemma: lower bound}`).
* `Papers.arxiv_2412_20982.sum_choose_le_of_le`,
  `Papers.arxiv_2412_20982.sum_choose_vandermonde_bound`, and
  `Papers.arxiv_2412_20982.sum_choose_vandermonde_near_full`:
  binomial tail and Vandermonde-type estimates.
* `Papers.arxiv_2412_20982.repaired_corollary_part25`,
  `Papers.arxiv_2412_20982.repaired_corollary_part26`,
  `Papers.arxiv_2412_20982.repaired_corollary_part27`, and
  `Papers.arxiv_2412_20982.repaired_corollary_part28`:
  repaired statements of Theorem `\label{thm: min-set}` Equations `(8)–(11)`.
* `Papers.arxiv_2412_20982.counterexample_cor26`,
  `Papers.arxiv_2412_20982.counterexample_cor27`, and
  `Papers.arxiv_2412_20982.counterexample_cor28`:
  explicit counterexamples to Theorem `\label{thm: min-set}` Equations `(9)–(11)`.

## Source correspondence

Corresponds to Theorem `\label{thm: min-set}` (`main.tex` L254–264, L1322–1334; Eq. `(8)–(11)`)
and Lemma `\label{lemma: lower bound}` (`main.tex` L1296–1320) of `arXiv:2412.20982v4`.

## Formalization notes

See `Papers/arxiv_2412_20982/README.md` (`## Formalization Notes` and `## Refuted Key Results`)
for counterexamples to Theorem `\label{thm: min-set}` (Equations `(8)–(11)`) and their repaired
formulations `(8')–(11')`.
-/

public section

namespace Papers.arxiv_2412_20982

open Finset SimpleGraph

/-! ### Prefix/suffix bitstring splitting and Hamming distance additivity -/

private def prefixBits {n' n : ℕ} (hn'n : n' ≤ n) (v : Fin n → Bool) : Fin n' → Bool :=
  fun i ↦ v ⟨i.1, i.2.trans_le hn'n⟩

private def suffixBits {n' n : ℕ} (hn'n : n' ≤ n) (v : Fin n → Bool) :
    Fin (n - n') → Bool :=
  fun i ↦ v ⟨n' + i.1, by omega⟩

private def joinBits {n' n : ℕ} (hn'n : n' ≤ n) (x : Fin n' → Bool)
    (a : Fin (n - n') → Bool) : Fin n → Bool :=
  fun i ↦ if h : i.1 < n' then x ⟨i.1, h⟩ else a ⟨i.1 - n', by omega⟩

private lemma prefixBits_joinBits {n' n : ℕ} (hn'n : n' ≤ n) (x : Fin n' → Bool)
    (a : Fin (n - n') → Bool) :
    prefixBits hn'n (joinBits hn'n x a) = x := by
  ext ⟨i, hi⟩
  simp [prefixBits, joinBits, hi]

private lemma suffixBits_joinBits {n' n : ℕ} (hn'n : n' ≤ n) (x : Fin n' → Bool)
    (a : Fin (n - n') → Bool) :
    suffixBits hn'n (joinBits hn'n x a) = a := by
  ext ⟨i, hi⟩
  have hnot : ¬ (n' + i < n') := by omega
  simp [suffixBits, joinBits, hnot]

private lemma joinBits_prefix_suffix {n' n : ℕ} (hn'n : n' ≤ n) (v : Fin n → Bool) :
    joinBits hn'n (prefixBits hn'n v) (suffixBits hn'n v) = v := by
  ext ⟨i, hi⟩
  by_cases h : i < n'
  · simp [prefixBits, joinBits, h]
  · simp only [suffixBits, joinBits, h, dite_false]
    exact congrArg v (Fin.ext (by dsimp; omega))

private lemma hammingDist_joinBits {n' n : ℕ} (hn'n : n' ≤ n) (x₁ x₂ : Fin n' → Bool)
    (a₁ a₂ : Fin (n - n') → Bool) :
    hammingDist (joinBits hn'n x₁ a₁) (joinBits hn'n x₂ a₂) =
      hammingDist x₁ x₂ + hammingDist a₁ a₂ := by
  classical
  let S : Finset (Fin n) :=
    Finset.univ.filter fun i ↦ joinBits hn'n x₁ a₁ i ≠ joinBits hn'n x₂ a₂ i
  let S₁ : Finset (Fin n) := S.filter fun i ↦ i.1 < n'
  let S₂ : Finset (Fin n) := S.filter fun i ↦ ¬ i.1 < n'
  have hdisj : Disjoint S₁ S₂ :=
    Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ h₂ h₁
  have hunion : S = S₁ ∪ S₂ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, S₁, S₂]
    by_cases h : i.1 < n' <;> simp [h]
  have hcardS : hammingDist (joinBits hn'n x₁ a₁) (joinBits hn'n x₂ a₂) = S₁.card + S₂.card := by
    change S.card = S₁.card + S₂.card
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  have hcard1 : S₁.card = hammingDist x₁ x₂ := by
    refine Finset.card_bij (fun i hi ↦ ⟨i.1, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_
    · intro i hi
      obtain ⟨hiS, hilt⟩ := Finset.mem_filter.mp hi
      have hne := (Finset.mem_filter.mp hiS).2
      simpa [joinBits, hilt] using hne
    · intro i₁ _ i₂ _ h
      exact Fin.ext (Fin.mk.inj h)
    · intro j hj
      have hne := (Finset.mem_filter.mp hj).2
      refine ⟨⟨j.1, j.2.trans_le hn'n⟩, ?_, Fin.ext rfl⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [joinBits, j.2] using hne⟩, j.2⟩
  have hcard2 : S₂.card = hammingDist a₁ a₂ := by
    refine Finset.card_bij (fun i hi ↦ ⟨i.1 - n', by
      have := (Finset.mem_filter.mp hi).2
      omega⟩) ?_ ?_ ?_
    · intro i hi
      obtain ⟨hiS, hge⟩ := Finset.mem_filter.mp hi
      have hne := (Finset.mem_filter.mp hiS).2
      simpa [joinBits, hge] using hne
    · intro i₁ hi₁ i₂ hi₂ h
      have h1 : n' ≤ i₁.1 := not_lt.mp (Finset.mem_filter.mp hi₁).2
      have h2 : n' ≤ i₂.1 := not_lt.mp (Finset.mem_filter.mp hi₂).2
      have hv : i₁.1 - n' = i₂.1 - n' := Fin.mk.inj h
      exact Fin.ext (by omega)
    · intro j hj
      have hne := (Finset.mem_filter.mp hj).2
      have hnot : ¬ (n' + j.1 < n') := by omega
      refine ⟨⟨n' + j.1, by omega⟩, ?_, Fin.ext (by simp)⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [joinBits, hnot] using hne⟩, hnot⟩
  rw [hcardS, hcard1, hcard2]

private lemma hammingDist_eq_prefix_add_suffix {n' n : ℕ} (hn'n : n' ≤ n)
    (u v : Fin n → Bool) :
    hammingDist u v =
      hammingDist (prefixBits hn'n u) (prefixBits hn'n v) +
        hammingDist (suffixBits hn'n u) (suffixBits hn'n v) := by
  conv_lhs =>
    rw [← joinBits_prefix_suffix hn'n u, ← joinBits_prefix_suffix hn'n v]
  exact hammingDist_joinBits hn'n _ _ _ _

/-! ### General lower bound -/

private lemma min_le_neighborPercolationNum_qnk (n k r : ℕ) :
    min r (2 ^ n) ≤ (qnkGraph n k).neighborPercolationNum r := by
  classical
  obtain ⟨S, hcard, hperc⟩ := SimpleGraph.exists_eq_neighborPercolationNum (G := qnkGraph n k) r
  by_cases hr : r ≤ 2 ^ n
  · exact (min_le_left r (2 ^ n)).trans (by simpa using le_neighborPercolationNum_qnk hr)
  · have hr2 : 2 ^ n < r := lt_of_not_ge hr
    have hge : 2 ^ n ≤ S.card := by
      by_contra hlt
      push Not at hlt
      have hlt_univ : S.card < Fintype.card (Fin n → Bool) := by
        simpa [Fintype.card_pi] using hlt
      have hne : S ≠ Finset.univ := fun h ↦ by subst h; simp at hlt_univ
      exact not_isNeighborPercolating_of_card_lt (hlt.trans hr2) hne hperc
    exact (min_le_right r (2 ^ n)).trans (hge.trans_eq hcard)

/-- Explicit threshold lower bound on $m(Q_{n,k}, r)$ when $\delta/(1-\delta) \le n'$. -/
theorem theorem_lower_bound_of_le {n n' k r : ℕ} {c l δ : ℝ}
    (hk : 2 ≤ k) (hn'n : n' ≤ n) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hδn' : δ / (1 - δ) ≤ (n' : ℝ))
    (h_inner : (∑ i ∈ Finset.Icc 1 k, (Nat.choose n' i : ℝ)) ≤ c * (r : ℝ) ^ l)
    (h_outer : (∑ i ∈ Finset.Icc 1 (k - 1), ∑ j ∈ Finset.Icc 1 (k - i),
      (Nat.choose n' j : ℝ) * (Nat.choose (n - n') i : ℝ)) ≤ (r : ℝ) - c * (r : ℝ) ^ l) :
    δ * (2 : ℝ) ^ n' ≤ ((qnkGraph n k).neighborPercolationNum r : ℝ) := by
  classical
  by_contra hlt
  push Not at hlt
  obtain ⟨A₀, hA₀_card, hA₀_perc⟩ :=
    SimpleGraph.exists_eq_neighborPercolationNum (G := qnkGraph n k) r
  have hA₀_lt : (A₀.card : ℝ) < δ * (2 : ℝ) ^ n' := by simpa [hA₀_card] using hlt
  let B₀ : Finset (Fin n' → Bool) :=
    Finset.univ.filter fun x ↦ ∀ a : Fin (n - n') → Bool, joinBits hn'n x a ∉ A₀
  have hcompl_sub : Finset.univ \ B₀ ⊆ A₀.image (prefixBits hn'n) := by
    intro x hx
    have hnot : x ∉ B₀ := (Finset.mem_sdiff.mp hx).2
    simp only [B₀, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_not] at hnot
    obtain ⟨a, ha⟩ := hnot
    exact Finset.mem_image.mpr ⟨joinBits hn'n x a, ha, prefixBits_joinBits hn'n x a⟩
  have hcompl_le : (Finset.univ \ B₀).card ≤ A₀.card :=
    (Finset.card_le_card hcompl_sub).trans Finset.card_image_le
  have hcard_univ : (Finset.univ : Finset (Fin n' → Bool)).card = 2 ^ n' := by
    simp [Fintype.card_pi]
  have hB₀_add : (Finset.univ : Finset (Fin n' → Bool)).card ≤ B₀.card + A₀.card := by
    rw [← Finset.card_sdiff_add_card_eq_card (Finset.subset_univ B₀)]
    omega
  have hB₀_gt : (1 - δ) * (2 : ℝ) ^ n' < (B₀.card : ℝ) := by
    have h1 : (2 : ℝ) ^ n' ≤ (B₀.card : ℝ) + (A₀.card : ℝ) := by
      exact_mod_cast hcard_univ ▸ hB₀_add
    linarith
  let U₀ : Finset (Fin n' → Bool) :=
    B₀.filter fun x ↦ ∃ x' ∈ B₀, x' ≠ x ∧ hammingDist x x' ≤ k
  let I₀ : Finset (Fin n' → Bool) := B₀ \ U₀
  have hpack : I₀.card * (1 + n') ≤ 2 ^ n' := by
    have hcond : (I₀ : Set (Fin n' → Bool)).Subsingleton ∨
        2 * 1 + 1 ≤ (I₀ : Set (Fin n' → Bool)).hammingMinDist := by
      by_cases hsub : (I₀ : Set (Fin n' → Bool)).Subsingleton
      · exact Or.inl hsub
      · right
        have hnt : (I₀ : Set (Fin n' → Bool)).Nontrivial := Set.not_subsingleton_iff.mp hsub
        obtain ⟨y₁, hy₁, y₂, hy₂, hne, hmin⟩ := Set.exists_hammingDist_eq_hammingMinDist hnt
        have hy₁B : y₁ ∈ B₀ := (Finset.mem_sdiff.mp hy₁).1
        have hy₁U : y₁ ∉ U₀ := (Finset.mem_sdiff.mp hy₁).2
        have hy₂B : y₂ ∈ B₀ := (Finset.mem_sdiff.mp hy₂).1
        have hgt : k < hammingDist y₁ y₂ := by
          by_contra hle
          push Not at hle
          exact hy₁U (Finset.mem_filter.mpr ⟨hy₁B, y₂, hy₂B, hne.symm, hle⟩)
        rw [← hmin]
        omega
    have hsp := TauCeti.sphere_packing_bound (C := (I₀ : Set (Fin n' → Bool))) (t := 1) hcond
    have hcard_I₀ : Nat.card (I₀ : Set (Fin n' → Bool)) = I₀.card := by
      rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]
    have hvol : TauCeti.hammingBallVolume (Fintype.card Bool) (Fintype.card (Fin n')) 1 =
        1 + n' := by
      rw [TauCeti.hammingBallVolume_succ, TauCeti.hammingBallVolume_zero_right,
        TauCeti.hammingSphereVolume_def]
      simp
    rw [hcard_I₀, hvol, Fintype.card_bool, Fintype.card_fin] at hsp
    exact hsp
  have hI₀_le : (I₀.card : ℝ) ≤ (1 - δ) * (2 : ℝ) ^ n' := by
    have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
    have hmult : 1 ≤ (1 - δ) * ((n' : ℝ) + 1) := by
      have hdiv : 1 / (1 - δ) ≤ (n' : ℝ) + 1 := by
        have hsum : 1 + δ / (1 - δ) = 1 / (1 - δ) := by field_simp; ring
        linarith
      calc
        1 = (1 - δ) * (1 / (1 - δ)) := by field_simp
        _ ≤ (1 - δ) * ((n' : ℝ) + 1) := mul_le_mul_of_nonneg_left hdiv h1δ.le
    have hpackR : (I₀.card : ℝ) * ((n' : ℝ) + 1) ≤ (2 : ℝ) ^ n' := by
      have : (I₀.card : ℝ) * (1 + (n' : ℝ)) ≤ (2 : ℝ) ^ n' := by exact_mod_cast hpack
      linarith
    have hn'pos : (0 : ℝ) < (n' : ℝ) + 1 := by positivity
    have hle : (I₀.card : ℝ) * ((n' : ℝ) + 1) ≤
        ((1 - δ) * (2 : ℝ) ^ n') * ((n' : ℝ) + 1) := by
      calc
        (I₀.card : ℝ) * ((n' : ℝ) + 1) ≤ 1 * (2 : ℝ) ^ n' := by simpa using hpackR
        _ ≤ ((1 - δ) * ((n' : ℝ) + 1)) * (2 : ℝ) ^ n' :=
          mul_le_mul_of_nonneg_right hmult (by positivity)
        _ = ((1 - δ) * (2 : ℝ) ^ n') * ((n' : ℝ) + 1) := by ring
    exact le_of_mul_le_mul_right hle hn'pos
  have hU₀_ne : U₀.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hUempty
    have hIeq : I₀ = B₀ := by simp [I₀, hUempty]
    rw [hIeq] at hI₀_le
    linarith
  let B : Finset (Fin n → Bool) := Finset.univ.filter fun v ↦ prefixBits hn'n v ∈ U₀
  have hB_ne : B.Nonempty := by
    obtain ⟨x, hxU⟩ := hU₀_ne
    refine ⟨joinBits hn'n x (fun _ ↦ false), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    simpa [prefixBits_joinBits] using hxU
  have hdisj : Disjoint A₀ B := by
    refine Finset.disjoint_left.mpr fun v hvA hvB ↦ ?_
    have hvU : prefixBits hn'n v ∈ U₀ := (Finset.mem_filter.mp hvB).2
    have hvB₀ : prefixBits hn'n v ∈ B₀ := (Finset.mem_filter.mp hvU).1
    have hnot : ∀ a : Fin (n - n') → Bool, joinBits hn'n (prefixBits hn'n v) a ∉ A₀ :=
      (Finset.mem_filter.mp hvB₀).2
    exact hnot (suffixBits hn'n v) (by simpa [joinBits_prefix_suffix] using hvA)
  refine not_isNeighborPercolating_qnk_of_closed_compl hB_ne hdisj (fun v hvB ↦ ?_) hA₀_perc
  have hxU : prefixBits hn'n v ∈ U₀ := (Finset.mem_filter.mp hvB).2
  obtain ⟨hxB₀, x', hx'B₀, hx'ne, hx'dist⟩ := Finset.mem_filter.mp hxU
  have hx'U : x' ∈ U₀ :=
    Finset.mem_filter.mpr ⟨hx'B₀, prefixBits hn'n v, hxB₀, hx'ne.symm,
      (hammingDist_comm x' _).trans_le hx'dist⟩
  let a := suffixBits hn'n v
  let x := prefixBits hn'n v
  let v' := joinBits hn'n x' a
  have hv'B : v' ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    simpa [v', prefixBits_joinBits] using hx'U⟩
  let Nout : Finset (Fin n → Bool) :=
    (Finset.univ \ B).filter fun w ↦ w ≠ v ∧ hammingDist w v ≤ k
  let Ssame : Finset (Fin n → Bool) := Nout.filter fun w ↦ suffixBits hn'n w = a
  let Sdiff : Finset (Fin n → Bool) := Nout.filter fun w ↦ suffixBits hn'n w ≠ a
  have hNout_split : Nout.card = Ssame.card + Sdiff.card := by
    have hdisjS : Disjoint Ssame Sdiff :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
    have hunionS : Nout = Ssame ∪ Sdiff := by
      ext w
      simp only [Finset.mem_union, Finset.mem_filter, Ssame, Sdiff]
      by_cases h : suffixBits hn'n w = a <;> simp [h]
    rw [hunionS, Finset.card_union_of_disjoint hdisjS]
  have hSsame_le : Ssame.card + 1 ≤ ∑ i ∈ Finset.Icc 1 k, Nat.choose n' i := by
    let Tsame : Finset (Fin n' → Bool) :=
      (Finset.Icc 1 k).biUnion fun i ↦ TauCeti.hammingSphere x i
    have hv'not : v' ∉ Ssame := fun h ↦ by
      have hmem := (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1
      exact (Finset.mem_sdiff.mp hmem).2 hv'B
    have hsub : insert v' Ssame ⊆ Tsame.image (fun y ↦ joinBits hn'n y a) := by
      intro w hw
      rw [Finset.mem_image]
      rcases Finset.mem_insert.mp hw with rfl | hwS
      · refine ⟨x', Finset.mem_biUnion.mpr ⟨hammingDist x x', ?_, ?_⟩, rfl⟩
        · exact Finset.mem_Icc.mpr
            ⟨Nat.pos_of_ne_zero (hammingDist_ne_zero.mpr hx'ne.symm), hx'dist⟩
        · exact TauCeti.mem_hammingSphere.mpr rfl
      · have hwN := (Finset.mem_filter.mp hwS).1
        have hwsuf : suffixBits hn'n w = a := (Finset.mem_filter.mp hwS).2
        have hwne : w ≠ v := (Finset.mem_filter.mp hwN).2.1
        have hwdist : hammingDist w v ≤ k := (Finset.mem_filter.mp hwN).2.2
        have hxp_ne : prefixBits hn'n w ≠ x := fun heq ↦ hwne (by
          rw [← joinBits_prefix_suffix hn'n w, ← joinBits_prefix_suffix hn'n v]
          simp [heq, hwsuf, x, a])
        have hdist_eq : hammingDist x (prefixBits hn'n w) = hammingDist w v := by
          have := hammingDist_eq_prefix_add_suffix hn'n w v
          rw [hwsuf, hammingDist_self, add_zero] at this
          rw [hammingDist_comm, this]
        refine ⟨prefixBits hn'n w, Finset.mem_biUnion.mpr
          ⟨hammingDist x (prefixBits hn'n w), ?_, TauCeti.mem_hammingSphere.mpr rfl⟩, ?_⟩
        · exact Finset.mem_Icc.mpr
            ⟨Nat.pos_of_ne_zero (hammingDist_ne_zero.mpr hxp_ne.symm), hdist_eq.trans_le hwdist⟩
        · rw [← hwsuf, joinBits_prefix_suffix]
    have hcard_T : Tsame.card = ∑ i ∈ Finset.Icc 1 k, Nat.choose n' i := by
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [TauCeti.card_hammingSphere, TauCeti.hammingSphereVolume_def]
      · exact (TauCeti.pairwiseDisjoint_hammingSphere x _).subset (Set.subset_univ _)
    calc
      Ssame.card + 1 = (insert v' Ssame).card := (Finset.card_insert_of_notMem hv'not).symm
      _ ≤ (Tsame.image (fun y ↦ joinBits hn'n y a)).card := Finset.card_le_card hsub
      _ ≤ Tsame.card := Finset.card_image_le
      _ = ∑ i ∈ Finset.Icc 1 k, Nat.choose n' i := hcard_T
  have hSdiff_le : Sdiff.card ≤
      ∑ i ∈ Finset.Icc 1 (k - 1), ∑ j ∈ Finset.Icc 1 (k - i),
        Nat.choose n' j * Nat.choose (n - n') i := by
    let P : Finset ((i : ℕ) × ℕ) :=
      (Finset.Icc 1 (k - 1)).sigma fun i ↦ Finset.Icc 1 (k - i)
    let Tdiff : Finset (Fin n → Bool) :=
      P.biUnion fun p ↦
        (TauCeti.hammingSphere x p.2 ×ˢ TauCeti.hammingSphere a p.1).image
          fun q ↦ joinBits hn'n q.1 q.2
    have hsub : Sdiff ⊆ Tdiff := by
      intro w hwS
      have hwN := (Finset.mem_filter.mp hwS).1
      have hw_notB : w ∉ B := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hwN).1).2
      have hwsuf_ne : suffixBits hn'n w ≠ a := (Finset.mem_filter.mp hwS).2
      have hwdist : hammingDist w v ≤ k := (Finset.mem_filter.mp hwN).2.2
      have hwpre_ne : prefixBits hn'n w ≠ x := fun heq ↦ hw_notB (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by simpa [heq] using hxU⟩)
      set i := hammingDist a (suffixBits hn'n w)
      set j := hammingDist x (prefixBits hn'n w)
      have hi1 : 1 ≤ i := Nat.pos_of_ne_zero (hammingDist_ne_zero.mpr hwsuf_ne.symm)
      have hj1 : 1 ≤ j := Nat.pos_of_ne_zero (hammingDist_ne_zero.mpr hwpre_ne.symm)
      have hji : j + i ≤ k := by
        have hsum := hammingDist_eq_prefix_add_suffix hn'n w v
        rw [hammingDist_comm (prefixBits hn'n w) x, hammingDist_comm (suffixBits hn'n w) a] at hsum
        omega
      have hi_le : i ≤ k - 1 := by omega
      have hj_le : j ≤ k - i := by omega
      refine Finset.mem_biUnion.mpr ⟨⟨i, j⟩, Finset.mem_sigma.mpr
        ⟨Finset.mem_Icc.mpr ⟨hi1, hi_le⟩, Finset.mem_Icc.mpr ⟨hj1, hj_le⟩⟩, ?_⟩
      refine Finset.mem_image.mpr ⟨⟨prefixBits hn'n w, suffixBits hn'n w⟩,
        Finset.mem_product.mpr ⟨TauCeti.mem_hammingSphere.mpr rfl,
          TauCeti.mem_hammingSphere.mpr rfl⟩,
        joinBits_prefix_suffix hn'n w⟩
    have hcard_T : Tdiff.card ≤
        ∑ p ∈ P, (TauCeti.hammingSphere x p.2).card * (TauCeti.hammingSphere a p.1).card := by
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun p _ ↦ ?_)
      exact Finset.card_image_le.trans (Finset.card_product _ _).le
    have hsum_eq :
        (∑ p ∈ P, (TauCeti.hammingSphere x p.2).card * (TauCeti.hammingSphere a p.1).card) =
          ∑ i ∈ Finset.Icc 1 (k - 1), ∑ j ∈ Finset.Icc 1 (k - i),
            Nat.choose n' j * Nat.choose (n - n') i := by
      simp only [TauCeti.card_hammingSphere, TauCeti.hammingSphereVolume_def,
        Fintype.card_bool, Fintype.card_fin]
      norm_num
      exact (Finset.sum_sigma' (s := Finset.Icc 1 (k - 1))
        (t := fun i ↦ Finset.Icc 1 (k - i))
        (f := fun i j ↦ Nat.choose n' j * Nat.choose (n - n') i)).symm
    exact (Finset.card_le_card hsub).trans (hcard_T.trans_eq hsum_eq)
  have hltR : (Nout.card : ℝ) < (r : ℝ) := by
    have h1 : (Ssame.card : ℝ) + 1 ≤ c * (r : ℝ) ^ l :=
      le_trans (by exact_mod_cast hSsame_le) h_inner
    have h2 : (Sdiff.card : ℝ) ≤ (r : ℝ) - c * (r : ℝ) ^ l :=
      le_trans (by exact_mod_cast hSdiff_le) h_outer
    have hN : (Nout.card : ℝ) = (Ssame.card : ℝ) + (Sdiff.card : ℝ) := by
      exact_mod_cast hNout_split
    linarith
  have hltNat : Nout.card < r := by exact_mod_cast hltR
  exact hltNat

/-- General lower bound $m(Q_{n,k}, r) \ge \delta 2^{n'}$ for $k \ge 2$ and sufficiently large
$n$. -/
theorem lemma_lower_bound {k : ℕ} (hk : 2 ≤ k) {c l δ : ℝ}
    (hc0 : 0 < c) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ N : ℕ, ∀ {n n' r : ℕ}, N ≤ n → n' ≤ n → 1 ≤ r →
      (∑ i ∈ Finset.Icc 1 k, (Nat.choose n' i : ℝ)) ≤ c * (r : ℝ) ^ l →
      (∑ i ∈ Finset.Icc 1 (k - 1), ∑ j ∈ Finset.Icc 1 (k - i),
        (Nat.choose n' j : ℝ) * (Nat.choose (n - n') i : ℝ)) ≤ (r : ℝ) - c * (r : ℝ) ^ l →
      δ * (2 : ℝ) ^ n' ≤ ((qnkGraph n k).neighborPercolationNum r : ℝ) := by
  let M : ℕ := Nat.floor (δ / (1 - δ))
  refine ⟨M + 2 ^ M, fun {n n' r} hn hn'n hr h_inner h_outer ↦ ?_⟩
  by_cases hδn' : δ / (1 - δ) ≤ (n' : ℝ)
  · exact theorem_lower_bound_of_le hk hn'n hδ0 hδ1 hδn' h_inner h_outer
  · push Not at hδn'
    have hmin : (min r (2 ^ n) : ℝ) ≤ ((qnkGraph n k).neighborPercolationNum r : ℝ) := by
      exact_mod_cast min_le_neighborPercolationNum_qnk n k r
    by_cases hn'0 : n' = 0
    · subst hn'0
      have h1 : (1 : ℝ) ≤ (min r (2 ^ n) : ℝ) := by
        have h2pow : 1 ≤ 2 ^ n := Nat.one_le_two_pow
        exact_mod_cast le_min hr h2pow
      have hδle : δ * (2 : ℝ) ^ 0 ≤ 1 := by simpa using hδ1.le
      exact hδle.trans (h1.trans hmin)
    · have hn'1 : 1 ≤ n' := Nat.pos_of_ne_zero hn'0
      have hn'M : n' ≤ M := by
        have hlt : (n' : ℝ) < (M : ℝ) + 1 :=
          hδn'.trans (Nat.lt_floor_add_one (δ / (1 - δ)))
        exact Nat.lt_succ_iff.mp (by exact_mod_cast hlt)
      have h11_le : (n' : ℝ) * ((n - n' : ℕ) : ℝ) ≤ (r : ℝ) := by
        have hterm : (Nat.choose n' 1 : ℝ) * (Nat.choose (n - n') 1 : ℝ) ≤
            ∑ j ∈ Finset.Icc 1 (k - 1), (Nat.choose n' j : ℝ) * (Nat.choose (n - n') 1 : ℝ) :=
          Finset.single_le_sum
            (f := fun j ↦ (Nat.choose n' j : ℝ) * (Nat.choose (n - n') 1 : ℝ))
            (fun j _ ↦ by positivity) (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
        have houter1 :
            ∑ j ∈ Finset.Icc 1 (k - 1), (Nat.choose n' j : ℝ) * (Nat.choose (n - n') 1 : ℝ) ≤
              ∑ i ∈ Finset.Icc 1 (k - 1), ∑ j ∈ Finset.Icc 1 (k - i),
                (Nat.choose n' j : ℝ) * (Nat.choose (n - n') i : ℝ) :=
          Finset.single_le_sum
            (f := fun i ↦ ∑ j ∈ Finset.Icc 1 (k - i),
              (Nat.choose n' j : ℝ) * (Nat.choose (n - n') i : ℝ))
            (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by positivity)
            (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
        have hc_nonneg : 0 ≤ c * (r : ℝ) ^ l :=
          mul_nonneg hc0.le (Real.rpow_nonneg (Nat.cast_nonneg r) l)
        have hle : (Nat.choose n' 1 : ℝ) * (Nat.choose (n - n') 1 : ℝ) ≤ (r : ℝ) :=
          (hterm.trans houter1).trans (h_outer.trans (by linarith))
        simpa [Nat.choose_one_right] using hle
      have h2M_r : 2 ^ M ≤ r := by
        have h1 : 2 ^ M ≤ n - M := Nat.le_sub_of_add_le' hn
        have h1' : 2 ^ M ≤ n - n' := h1.trans (Nat.sub_le_sub_left hn'M n)
        have h2 : (n - n' : ℕ) ≤ n' * (n - n') := Nat.le_mul_of_pos_left _ hn'1
        have h3 : n' * (n - n') ≤ r := by exact_mod_cast h11_le
        exact h1'.trans (h2.trans h3)
      have hM_n : M ≤ n := (Nat.le_add_right M (2 ^ M)).trans hn
      have h2M_2n : 2 ^ M ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hM_n
      have h2M_min : (2 ^ M : ℝ) ≤ (min r (2 ^ n) : ℝ) := by
        exact_mod_cast le_min h2M_r h2M_2n
      have hδ_le : δ * (2 : ℝ) ^ n' ≤ (2 ^ M : ℝ) := by
        have hpow : (2 : ℝ) ^ n' ≤ (2 : ℝ) ^ M := by
          exact_mod_cast Nat.pow_le_pow_right (by norm_num) hn'M
        calc
          δ * (2 : ℝ) ^ n' ≤ 1 * (2 : ℝ) ^ M :=
            mul_le_mul hδ1.le hpow (by positivity) zero_le_one
          _ = (2 ^ M : ℝ) := by simp
      exact hδ_le.trans (h2M_min.trans hmin)

/-! ### Binomial tail and Vandermonde-type estimates -/

/-- For $1 \le k \le m$, $\sum_{i=1}^k \binom{m}{i} \le (e m / k)^k$. -/
theorem sum_choose_le_of_le {k m : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) :
    (∑ i ∈ Finset.Icc 1 k, (Nat.choose m i : ℝ)) ≤ (Real.exp 1 * (m : ℝ) / k) ^ k := by
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hmk : (1 : ℝ) ≤ (m : ℝ) / k := (one_le_div hkpos).mpr (by exact_mod_cast hkm)
  have hterm : ∀ i ∈ Finset.Icc 1 k,
      (Nat.choose m i : ℝ) ≤ ((m : ℝ) / k) ^ k * ((k : ℝ) ^ i / (i.factorial : ℝ)) := by
    intro i hi
    have hik : i ≤ k := (Finset.mem_Icc.mp hi).2
    have hchoose : (Nat.choose m i : ℝ) ≤ (m : ℝ) ^ i / (i.factorial : ℝ) := by
      have hdiv : (Nat.choose m i : ℝ) = (m.descFactorial i : ℝ) / (i.factorial : ℝ) := by
        rw [Nat.choose_eq_descFactorial_div_factorial, Nat.cast_div]
        · exact Nat.factorial_dvd_descFactorial m i
        · exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
      rw [hdiv]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      exact_mod_cast Nat.descFactorial_le_pow m i
    have hpow : ((m : ℝ) / k) ^ i ≤ ((m : ℝ) / k) ^ k := pow_right_mono₀ hmk hik
    calc
      (Nat.choose m i : ℝ) ≤ (m : ℝ) ^ i / (i.factorial : ℝ) := hchoose
      _ = ((m : ℝ) / k) ^ i * ((k : ℝ) ^ i / (i.factorial : ℝ)) := by
        rw [div_pow]; field_simp
      _ ≤ ((m : ℝ) / k) ^ k * ((k : ℝ) ^ i / (i.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_right hpow (by positivity)
  have hsum_le : (∑ i ∈ Finset.Icc 1 k, (Nat.choose m i : ℝ)) ≤
      ((m : ℝ) / k) ^ k * ∑ i ∈ Finset.Icc 1 k, (k : ℝ) ^ i / (i.factorial : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hterm
  have hsub : Finset.Icc 1 k ⊆ Finset.range (k + 1) := fun i hi ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hi).2)
  have hexp_sum : (∑ i ∈ Finset.Icc 1 k, (k : ℝ) ^ i / (i.factorial : ℝ)) ≤ Real.exp (k : ℝ) :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans
      (Real.sum_le_exp_of_nonneg (Nat.cast_nonneg k) (k + 1))
  have hexp_eq : Real.exp (k : ℝ) = (Real.exp 1) ^ k := by
    rw [← Real.exp_nat_mul, mul_one]
  calc
    (∑ i ∈ Finset.Icc 1 k, (Nat.choose m i : ℝ))
        ≤ ((m : ℝ) / k) ^ k * ∑ i ∈ Finset.Icc 1 k, (k : ℝ) ^ i / (i.factorial : ℝ) := hsum_le
    _ ≤ ((m : ℝ) / k) ^ k * (Real.exp 1) ^ k :=
      mul_le_mul_of_nonneg_left (hexp_sum.trans_eq hexp_eq) (by positivity)
    _ = (Real.exp 1 * (m : ℝ) / k) ^ k := by
      rw [← mul_pow]
      congr 1
      ring

private lemma two_pow_pred_le_factorial : ∀ {d : ℕ}, 1 ≤ d → 2 ^ (d - 1) ≤ d.factorial
  | 0, hd => absurd hd (by decide)
  | 1, _ => by decide
  | d + 2, _ => by
    have ih := two_pow_pred_le_factorial (d := d + 1) (by omega)
    calc
      2 ^ (d + 1) = 2 * 2 ^ d := by ring
      _ ≤ (d + 2) * (d + 1).factorial := Nat.mul_le_mul (by omega) ih
      _ = (d + 2).factorial := (Nat.factorial_succ (d + 1)).symm

private lemma sum_half_pow_range (m : ℕ) :
    ∑ t ∈ Finset.range m, (1 / 2 : ℝ) ^ t = 2 - 2 * (1 / 2 : ℝ) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

private lemma sum_inv_factorial_le_two (m : ℕ) :
    ∑ d ∈ Finset.Icc 1 m, (1 : ℝ) / (d.factorial : ℝ) ≤ 2 := by
  have h1 : ∑ d ∈ Finset.Icc 1 m, (1 : ℝ) / (d.factorial : ℝ) ≤
      ∑ d ∈ Finset.Icc 1 m, (1 / 2 : ℝ) ^ (d - 1) := by
    refine Finset.sum_le_sum fun d hd ↦ ?_
    rw [one_div, one_div, inv_pow]
    exact inv_anti₀ (by positivity)
      (by exact_mod_cast two_pow_pred_le_factorial (Finset.mem_Icc.mp hd).1)
  have h2 : ∑ d ∈ Finset.Icc 1 m, (1 / 2 : ℝ) ^ (d - 1) = ∑ t ∈ Finset.range m, (1 / 2 : ℝ) ^ t :=
    Finset.sum_bij (fun d _ ↦ d - 1)
      (fun d hd ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hd; omega))
      (fun d₁ hd₁ d₂ hd₂ h ↦ by
        have h1' := (Finset.mem_Icc.mp hd₁).1; have h2' := (Finset.mem_Icc.mp hd₂).1; omega)
      (fun t ht ↦ ⟨t + 1, Finset.mem_Icc.mpr ⟨by omega, Finset.mem_range.mp ht⟩, by simp⟩)
      (fun _ _ ↦ rfl)
  rw [h2, sum_half_pow_range] at h1
  exact h1.trans (by linarith [show 0 ≤ 2 * (1 / 2 : ℝ) ^ m by positivity])

private lemma choose_le_mul_pow_pred {a b i : ℕ} (hab : a ≤ b) (hi : 1 ≤ i) :
    (Nat.choose a i : ℝ) ≤ (a : ℝ) * (b : ℝ) ^ (i - 1) / (i.factorial : ℝ) := by
  have hdiv : (Nat.choose a i : ℝ) = (a.descFactorial i : ℝ) / (i.factorial : ℝ) := by
    rw [Nat.choose_eq_descFactorial_div_factorial, Nat.cast_div]
    · exact Nat.factorial_dvd_descFactorial a i
    · exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  rw [hdiv]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hdesc : a.descFactorial i ≤ a * b ^ (i - 1) := by
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi
      simp
    · obtain ⟨a', ha'⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi
      subst ha'
      rw [Nat.succ_descFactorial_succ]
      refine Nat.mul_le_mul_left (a' + 1) ?_
      exact (Nat.descFactorial_le_pow a' j).trans (Nat.pow_le_pow_left (by omega) _)
  exact_mod_cast hdesc

private lemma sum_choose_vandermonde_symm {a b n k : ℕ} (ha : a ≤ n) (hb : b ≤ n)
    (hn : 1 ≤ n) (hk : 2 ≤ k) :
    (∑ i ∈ Finset.Icc 1 (k - 1), ∑ j ∈ Finset.Icc 1 (k - i),
      (Nat.choose a j : ℝ) * (Nat.choose b i : ℝ)) ≤ 4 * (a : ℝ) * (n : ℝ) ^ (k - 1) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hterm : ∀ i ∈ Finset.Icc 1 (k - 1), ∀ j ∈ Finset.Icc 1 (k - i),
      (Nat.choose a j : ℝ) * (Nat.choose b i : ℝ) ≤
        ((a : ℝ) * (n : ℝ) ^ (k - 1)) * ((1 / (i.factorial : ℝ)) * (1 / (j.factorial : ℝ))) := by
    intro i hi j hj
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hji : j ≤ k - i := (Finset.mem_Icc.mp hj).2
    have hik : i ≤ k - 1 := (Finset.mem_Icc.mp hi).2
    have ha_le : (Nat.choose a j : ℝ) ≤ (a : ℝ) * (n : ℝ) ^ (j - 1) / (j.factorial : ℝ) :=
      choose_le_mul_pow_pred ha hj1
    have hb_le : (Nat.choose b i : ℝ) ≤ (n : ℝ) ^ i / (i.factorial : ℝ) := by
      have h1 : (Nat.choose b i : ℝ) ≤ (b : ℝ) * (n : ℝ) ^ (i - 1) / (i.factorial : ℝ) :=
        choose_le_mul_pow_pred hb hi1
      have h2 : (b : ℝ) * (n : ℝ) ^ (i - 1) ≤ (n : ℝ) ^ i := by
        have hbn : (b : ℝ) ≤ (n : ℝ) := by exact_mod_cast hb
        calc
          (b : ℝ) * (n : ℝ) ^ (i - 1) ≤ (n : ℝ) * (n : ℝ) ^ (i - 1) :=
            mul_le_mul_of_nonneg_right hbn (by positivity)
          _ = (n : ℝ) ^ (i - 1 + 1) := by rw [pow_succ']
          _ = (n : ℝ) ^ i := by congr 1; omega
      exact h1.trans (div_le_div_of_nonneg_right h2 (by positivity))
    have hpow_le : (n : ℝ) ^ (j - 1 + i) ≤ (n : ℝ) ^ (k - 1) :=
      pow_right_mono₀ hn1 (by omega)
    calc
      (Nat.choose a j : ℝ) * (Nat.choose b i : ℝ)
          ≤ ((a : ℝ) * (n : ℝ) ^ (j - 1) / (j.factorial : ℝ)) *
              ((n : ℝ) ^ i / (i.factorial : ℝ)) :=
            mul_le_mul ha_le hb_le (by positivity) (by positivity)
      _ = ((a : ℝ) * (n : ℝ) ^ (j - 1 + i)) *
            ((1 / (i.factorial : ℝ)) * (1 / (j.factorial : ℝ))) := by
        rw [pow_add]; ring
      _ ≤ ((a : ℝ) * (n : ℝ) ^ (k - 1)) *
            ((1 / (i.factorial : ℝ)) * (1 / (j.factorial : ℝ))) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le (by positivity)) ?_
        positivity
  calc
    (∑ i ∈ Finset.Icc 1 (k - 1), ∑ j ∈ Finset.Icc 1 (k - i),
        (Nat.choose a j : ℝ) * (Nat.choose b i : ℝ))
        ≤ ∑ i ∈ Finset.Icc 1 (k - 1), ∑ j ∈ Finset.Icc 1 (k - i),
            ((a : ℝ) * (n : ℝ) ^ (k - 1)) *
              ((1 / (i.factorial : ℝ)) * (1 / (j.factorial : ℝ))) :=
          Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦ hterm i hi j hj
    _ = ((a : ℝ) * (n : ℝ) ^ (k - 1)) *
          ∑ i ∈ Finset.Icc 1 (k - 1),
            (1 / (i.factorial : ℝ)) * ∑ j ∈ Finset.Icc 1 (k - i), (1 / (j.factorial : ℝ)) := by
      simp_rw [← Finset.mul_sum]
    _ ≤ ((a : ℝ) * (n : ℝ) ^ (k - 1)) *
          ∑ i ∈ Finset.Icc 1 (k - 1), (1 / (i.factorial : ℝ)) * 2 := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
      exact mul_le_mul_of_nonneg_left (sum_inv_factorial_le_two (k - i)) (by positivity)
    _ ≤ ((a : ℝ) * (n : ℝ) ^ (k - 1)) * (2 * 2) := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (sum_inv_factorial_le_two (k - 1)) zero_le_two) (by positivity)
    _ = 4 * (a : ℝ) * (n : ℝ) ^ (k - 1) := by ring

/-- For $1 \le n' \le n$ and $2 \le k$,
$\sum_{i=1}^{k-1}\sum_{j=1}^{k-i}\binom{n'}{j}\binom{n-n'}{i} \le 4 n' n^{k-1}$. -/
theorem sum_choose_vandermonde_bound {n n' k : ℕ} (hn'1 : 1 ≤ n') (hn'n : n' ≤ n)
    (hk : 2 ≤ k) :
    (∑ i ∈ Finset.Icc 1 (k - 1), ∑ j ∈ Finset.Icc 1 (k - i),
      (Nat.choose n' j : ℝ) * (Nat.choose (n - n') i : ℝ)) ≤ 4 * (n' : ℝ) * (n : ℝ) ^ (k - 1) :=
  sum_choose_vandermonde_symm hn'n (Nat.sub_le n n') (hn'1.trans hn'n) hk

/-- For $n' \le n$ and $2 \le k$,
$\sum_{i=1}^{k-1}\sum_{j=1}^{k-i}\binom{n'}{j}\binom{n-n'}{i} \le 4 (n - n') n^{k-1}$. -/
theorem sum_choose_vandermonde_near_full {n n' k : ℕ} (hn'n : n' ≤ n) (hk : 2 ≤ k) :
    (∑ i ∈ Finset.Icc 1 (k - 1), ∑ j ∈ Finset.Icc 1 (k - i),
      (Nat.choose n' j : ℝ) * (Nat.choose (n - n') i : ℝ)) ≤
        4 * ((n : ℝ) - (n' : ℝ)) * (n : ℝ) ^ (k - 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hn'0 : n' = 0 := by omega
    subst hn'0
    have hzero :
        (∑ i ∈ Finset.Icc 1 (k - 1), ∑ j ∈ Finset.Icc 1 (k - i),
          (Nat.choose 0 j : ℝ) * (Nat.choose 0 i : ℝ)) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j hj ↦ ?_
      have hi0 : 0 < i := (Finset.mem_Icc.mp hi).1
      have hj0 : 0 < j := (Finset.mem_Icc.mp hj).1
      simp [Nat.choose_eq_zero_of_lt hi0, Nat.choose_eq_zero_of_lt hj0]
    simp [hzero]
  · have hswap :
        (∑ i ∈ Finset.Icc 1 (k - 1), ∑ j ∈ Finset.Icc 1 (k - i),
          (Nat.choose n' j : ℝ) * (Nat.choose (n - n') i : ℝ)) =
        ∑ j ∈ Finset.Icc 1 (k - 1), ∑ i ∈ Finset.Icc 1 (k - j),
          (Nat.choose (n - n') i : ℝ) * (Nat.choose n' j : ℝ) := by
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_ (fun p _ ↦ mul_comm _ _)
      · intro p hp
        rcases Finset.mem_sigma.mp hp with ⟨h1, h2⟩
        have hp1 := Finset.mem_Icc.mp h1
        have hp2 := Finset.mem_Icc.mp h2
        have h1' : p.2 ≤ k - 1 := by omega
        have h2' : p.1 ≤ k - p.2 := by omega
        exact Finset.mem_sigma.mpr
          ⟨Finset.mem_Icc.mpr ⟨hp2.1, h1'⟩, Finset.mem_Icc.mpr ⟨hp1.1, h2'⟩⟩
      · intro p₁ _ p₂ _ h
        cases p₁; cases p₂
        simp_all
      · intro q hq
        rcases Finset.mem_sigma.mp hq with ⟨h1, h2⟩
        have hq1 := Finset.mem_Icc.mp h1
        have hq2 := Finset.mem_Icc.mp h2
        have h1' : q.2 ≤ k - 1 := by omega
        have h2' : q.1 ≤ k - q.2 := by omega
        refine ⟨⟨q.2, q.1⟩, Finset.mem_sigma.mpr
          ⟨Finset.mem_Icc.mpr ⟨hq2.1, h1'⟩, Finset.mem_Icc.mpr ⟨hq1.1, h2'⟩⟩, rfl⟩
    rw [hswap]
    have hbound := sum_choose_vandermonde_symm (Nat.sub_le n n') hn'n hn hk
    rwa [Nat.cast_sub hn'n] at hbound

/-! ### Repaired Theorem `\label{thm: min-set}` Equations `(8')–(11')` -/

private lemma choose_one_add_choose_two (m : ℕ) :
    (Nat.choose m 1 : ℝ) + (Nat.choose m 2 : ℝ) = (m : ℝ) * ((m : ℝ) + 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.choose_succ_succ m 1, Nat.cast_add, ih, Nat.choose_one_right]
    push_cast
    ring

private lemma sum_choose_one_two (m : ℕ) :
    (∑ i ∈ Finset.Icc 1 2, (Nat.choose m i : ℝ)) = (m : ℝ) * ((m : ℝ) + 1) / 2 := by
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  rw [hIcc, Finset.sum_pair (by decide)]
  exact choose_one_add_choose_two m

private lemma sum_outer_two (n n' : ℕ) :
    (∑ i ∈ Finset.Icc 1 (2 - 1), ∑ j ∈ Finset.Icc 1 (2 - i),
      (Nat.choose n' j : ℝ) * (Nat.choose (n - n') i : ℝ)) =
        (n' : ℝ) * ((n - n' : ℕ) : ℝ) := by
  have hIcc : Finset.Icc 1 1 = {1} := by decide
  rw [show 2 - 1 = 1 from rfl, hIcc]
  simp [Nat.choose_one_right]

private lemma sqrt_shift_nonneg (R : ℝ) (hR : 0 ≤ R) :
    0 ≤ Real.sqrt (2 * R + 1 / 4) - 1 / 2 :=
  sub_nonneg.mpr (Real.le_sqrt_of_sq_le (by linarith))

private lemma sqrt_shift_le_sqrt (y : ℝ) (hy : 0 ≤ y) :
    Real.sqrt (y + 1 / 4) - 1 / 2 ≤ Real.sqrt y := by
  suffices h : Real.sqrt (y + 1 / 4) ≤ Real.sqrt y + 1 / 2 by linarith
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [add_sq, Real.sq_sqrt hy]
  nlinarith [Real.sqrt_nonneg y]

private lemma two_inner_le_of_floor {R : ℝ} (hR : 0 ≤ R) :
    (∑ i ∈ Finset.Icc 1 2,
      (Nat.choose (Nat.floor (Real.sqrt (2 * R + 1 / 4) - 1 / 2)) i : ℝ)) ≤ R := by
  rw [sum_choose_one_two]
  have h1 : (Nat.floor (Real.sqrt (2 * R + 1 / 4) - 1 / 2) : ℝ) + 1 / 2 ≤
      Real.sqrt (2 * R + 1 / 4) := by linarith [Nat.floor_le (sqrt_shift_nonneg R hR)]
  have h2 : ((Nat.floor (Real.sqrt (2 * R + 1 / 4) - 1 / 2) : ℝ) + 1 / 2) ^ 2 ≤
      2 * R + 1 / 4 :=
    (pow_le_pow_left₀ (by positivity) h1 2).trans_eq (Real.sq_sqrt (by positivity))
  linarith

private lemma floor_sqrt_le_of_sq {R : ℝ} {n : ℕ} (h2R : 2 * R ≤ (n : ℝ) ^ 2) :
    Nat.floor (Real.sqrt (2 * R + 1 / 4) - 1 / 2) ≤ n := by
  refine Nat.floor_le_of_le ?_
  suffices h : Real.sqrt (2 * R + 1 / 4) ≤ (n : ℝ) + 1 / 2 by linarith
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

private lemma k_inner_le_of_floor {k : ℕ} {R : ℝ} (hk : 1 ≤ k) (hR : 0 ≤ R)
    (hkfloor : k ≤ Nat.floor ((k : ℝ) / Real.exp 1 * R ^ ((k : ℝ)⁻¹))) :
    (∑ i ∈ Finset.Icc 1 k,
      (Nat.choose (Nat.floor ((k : ℝ) / Real.exp 1 * R ^ ((k : ℝ)⁻¹))) i : ℝ)) ≤ R := by
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hn' : (Nat.floor ((k : ℝ) / Real.exp 1 * R ^ ((k : ℝ)⁻¹)) : ℝ) ≤
      (k : ℝ) / Real.exp 1 * R ^ ((k : ℝ)⁻¹) :=
    Nat.floor_le (by positivity)
  have hbase : Real.exp 1 * (Nat.floor ((k : ℝ) / Real.exp 1 * R ^ ((k : ℝ)⁻¹)) : ℝ) / k ≤
      R ^ ((k : ℝ)⁻¹) := by
    calc
      Real.exp 1 * (Nat.floor ((k : ℝ) / Real.exp 1 * R ^ ((k : ℝ)⁻¹)) : ℝ) / k
          ≤ Real.exp 1 * ((k : ℝ) / Real.exp 1 * R ^ ((k : ℝ)⁻¹)) / k :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hn' hexp_pos.le) hkpos.le
      _ = R ^ ((k : ℝ)⁻¹) := by field_simp
  refine (sum_choose_le_of_le hk hkfloor).trans ?_
  calc
    (Real.exp 1 * (Nat.floor ((k : ℝ) / Real.exp 1 * R ^ ((k : ℝ)⁻¹)) : ℝ) / k) ^ k
        ≤ (R ^ ((k : ℝ)⁻¹)) ^ k := pow_le_pow_left₀ (by positivity) hbase k
    _ = R := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hR, inv_mul_cancel₀ hkpos.ne', Real.rpow_one]

private lemma k_floor_le_of_le {k n : ℕ} {R : ℝ} (hk : 1 ≤ k) (hR : 0 ≤ R)
    (hR_hi : R ≤ (Real.exp 1 * (n : ℝ) / k) ^ k) :
    Nat.floor ((k : ℝ) / Real.exp 1 * R ^ ((k : ℝ)⁻¹)) ≤ n := by
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hRk : R ^ ((k : ℝ)⁻¹) ≤ Real.exp 1 * (n : ℝ) / k := by
    have hpow := Real.rpow_le_rpow hR hR_hi (inv_nonneg.mpr hkpos.le)
    rwa [← Real.rpow_natCast (Real.exp 1 * (n : ℝ) / k) k, ← Real.rpow_mul (by positivity),
      mul_inv_cancel₀ hkpos.ne', Real.rpow_one] at hpow
  refine Nat.floor_le_of_le ?_
  calc
    (k : ℝ) / Real.exp 1 * R ^ ((k : ℝ)⁻¹)
        ≤ (k : ℝ) / Real.exp 1 * (Real.exp 1 * (n : ℝ) / k) :=
      mul_le_mul_of_nonneg_left hRk (by positivity)
    _ = (n : ℝ) := by field_simp

private lemma one_sub_mul_le_pow {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∀ m : ℕ, 1 - (m : ℝ) * t ≤ (1 - t) ^ m
  | 0 => by norm_num
  | m + 1 => by
    have ih := one_sub_mul_le_pow ht0 ht1 m
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    calc
      1 - ((m + 1 : ℕ) : ℝ) * t ≤ (1 - (m : ℝ) * t) * (1 - t) := by
        push_cast
        nlinarith [sq_nonneg t]
      _ ≤ (1 - t) ^ m * (1 - t) := mul_le_mul_of_nonneg_right ih h1t
      _ = (1 - t) ^ (m + 1) := (pow_succ (1 - t) m).symm

/-- Repaired asymptotic lower bound for $k = 2$ and $0 < \ell < 1$ on the regime
$(\sqrt{2c}/(1-c) \cdot n)^{2/(2-\ell)} \le r \le (n^2/(2c))^{1/\ell}$. -/
theorem repaired_corollary_part25 {c l δ : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1) (hl0 : 0 < l) (hl1 : l < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ N : ℕ, ∀ {n r : ℕ}, N ≤ n →
      ((Real.sqrt (2 * c) / (1 - c)) * (n : ℝ)) ^ ((2 : ℝ) / (2 - l)) ≤ (r : ℝ) →
      (r : ℝ) ≤ ((n : ℝ) ^ 2 / (2 * c)) ^ (1 / l) →
      δ * (2 : ℝ) ^ (Nat.floor (Real.sqrt (2 * c * (r : ℝ) ^ l + 1 / 4) - 1 / 2)) ≤
        ((qnkGraph n 2).neighborPercolationNum r : ℝ) := by
  obtain ⟨N₀, hN₀⟩ := lemma_lower_bound (k := 2) le_rfl hc0 hδ0 hδ1
  refine ⟨max N₀ 1, fun {n r} hn hr_lo hr_hi ↦ ?_⟩
  have hn0 : N₀ ≤ n := (le_max_left _ _).trans hn
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  have h1c : 0 < 1 - c := sub_pos.mpr hc1
  have hr_pos : (0 : ℝ) < (r : ℝ) := by
    have hbase : 0 < (Real.sqrt (2 * c) / (1 - c)) * (n : ℝ) := by positivity
    exact lt_of_lt_of_le (Real.rpow_pos_of_pos hbase _) hr_lo
  have hr1 : 1 ≤ r := Nat.succ_le_of_lt (by exact_mod_cast hr_pos)
  let R : ℝ := c * (r : ℝ) ^ l
  let n' : ℕ := Nat.floor (Real.sqrt (2 * R + 1 / 4) - 1 / 2)
  have hR_nn : 0 ≤ R := by dsimp [R]; positivity
  have h2R_le : 2 * R ≤ (n : ℝ) ^ 2 := by
    have hr_l : (r : ℝ) ^ l ≤ (n : ℝ) ^ 2 / (2 * c) := by
      have hpow := Real.rpow_le_rpow (Nat.cast_nonneg r) hr_hi hl0.le
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hl0.ne', Real.rpow_one] at hpow
    calc
      2 * R = (2 * c) * (r : ℝ) ^ l := by dsimp [R]; ring
      _ ≤ (2 * c) * ((n : ℝ) ^ 2 / (2 * c)) := mul_le_mul_of_nonneg_left hr_l (by positivity)
      _ = (n : ℝ) ^ 2 := by field_simp
  have hn'n : n' ≤ n := floor_sqrt_le_of_sq h2R_le
  have h_inner : (∑ i ∈ Finset.Icc 1 2, (Nat.choose n' i : ℝ)) ≤ c * (r : ℝ) ^ l :=
    two_inner_le_of_floor hR_nn
  have h_outer :
      (∑ i ∈ Finset.Icc 1 (2 - 1), ∑ j ∈ Finset.Icc 1 (2 - i),
        (Nat.choose n' j : ℝ) * (Nat.choose (n - n') i : ℝ)) ≤ (r : ℝ) - c * (r : ℝ) ^ l := by
    rw [sum_outer_two, Nat.cast_sub hn'n]
    have hn'_le_sqrt : (n' : ℝ) ≤ Real.sqrt (2 * R) :=
      (Nat.floor_le (sqrt_shift_nonneg R hR_nn)).trans (sqrt_shift_le_sqrt (2 * R) (by positivity))
    have hsqrt_eq : Real.sqrt (2 * R) = Real.sqrt (2 * c) * (r : ℝ) ^ (l / 2) := by
      rw [show 2 * R = (2 * c) * (r : ℝ) ^ l by dsimp [R]; ring, Real.sqrt_mul (by positivity),
        Real.sqrt_eq_rpow ((r : ℝ) ^ l), ← Real.rpow_mul (Nat.cast_nonneg r), mul_one_div]
    have hn_le_rpow : (n : ℝ) ≤ ((1 - c) / Real.sqrt (2 * c)) * (r : ℝ) ^ (1 - l / 2) := by
      have hexp : 0 < (2 - l) / 2 := by linarith
      have hpow := Real.rpow_le_rpow (by positivity) hr_lo hexp.le
      have h2l : 2 - l ≠ 0 := by linarith
      rw [← Real.rpow_mul (by positivity),
        show (2 : ℝ) / (2 - l) * ((2 - l) / 2) = 1 by field_simp, Real.rpow_one] at hpow
      have hsqrt_pos : 0 < Real.sqrt (2 * c) := Real.sqrt_pos.mpr (by positivity)
      have hmul :=
        mul_le_mul_of_nonneg_left hpow (show 0 ≤ (1 - c) / Real.sqrt (2 * c) by positivity)
      have hlhs : ((1 - c) / Real.sqrt (2 * c)) * ((Real.sqrt (2 * c) / (1 - c)) * (n : ℝ)) =
          (n : ℝ) := by field_simp
      rw [hlhs] at hmul
      refine hmul.trans_eq ?_
      congr 2; ring
    have hrl_le : (r : ℝ) ^ l ≤ (r : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hr1) hl1.le).trans_eq (Real.rpow_one _)
    have hrpow_sum : (r : ℝ) ^ (l / 2) * (r : ℝ) ^ (1 - l / 2) = (r : ℝ) := by
      rw [← Real.rpow_add hr_pos, show l / 2 + (1 - l / 2) = 1 by ring, Real.rpow_one]
    calc
      (n' : ℝ) * ((n : ℝ) - (n' : ℝ)) ≤ (n' : ℝ) * (n : ℝ) :=
        mul_le_mul_of_nonneg_left (by linarith [Nat.cast_nonneg (α := ℝ) n']) (Nat.cast_nonneg _)
      _ ≤ (Real.sqrt (2 * c) * (r : ℝ) ^ (l / 2)) *
            (((1 - c) / Real.sqrt (2 * c)) * (r : ℝ) ^ (1 - l / 2)) :=
        mul_le_mul (hn'_le_sqrt.trans_eq hsqrt_eq) hn_le_rpow (Nat.cast_nonneg n) (by positivity)
      _ = (1 - c) * ((r : ℝ) ^ (l / 2) * (r : ℝ) ^ (1 - l / 2)) := by
        have hsqrt_ne : Real.sqrt (2 * c) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        field_simp
      _ = (1 - c) * (r : ℝ) := by rw [hrpow_sum]
      _ ≤ (r : ℝ) - c * (r : ℝ) ^ l := by nlinarith
  simpa only [n', R, mul_assoc] using hN₀ hn0 hn'n hr1 h_inner h_outer

/-- Repaired asymptotic lower bound for $k = 2$ and $\ell = 1$ on the regime
$(n+2)^2 / (\sqrt{2c} + (1-c)/\sqrt{2c})^2 \le r \le n^2/(2c)$. -/
theorem repaired_corollary_part26 {c δ : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ N : ℕ, ∀ {n r : ℕ}, N ≤ n →
      ((n : ℝ) + 2) ^ 2 / (Real.sqrt (2 * c) + (1 - c) / Real.sqrt (2 * c)) ^ 2 ≤ (r : ℝ) →
      (r : ℝ) ≤ (n : ℝ) ^ 2 / (2 * c) →
      δ * (2 : ℝ) ^ (Nat.floor (Real.sqrt (2 * c * (r : ℝ) + 1 / 4) - 1 / 2)) ≤
        ((qnkGraph n 2).neighborPercolationNum r : ℝ) := by
  obtain ⟨N₀, hN₀⟩ := lemma_lower_bound (k := 2) le_rfl hc0 hδ0 hδ1
  refine ⟨max N₀ 1, fun {n r} hn hr_lo hr_hi ↦ ?_⟩
  have hn0 : N₀ ≤ n := (le_max_left _ _).trans hn
  have h1c : 0 < 1 - c := sub_pos.mpr hc1
  have hsqrt2c_pos : 0 < Real.sqrt (2 * c) := Real.sqrt_pos.mpr (by positivity)
  have hden_pos : 0 < Real.sqrt (2 * c) + (1 - c) / Real.sqrt (2 * c) := by positivity
  have hr_pos : (0 : ℝ) < (r : ℝ) :=
    lt_of_lt_of_le (div_pos (by positivity) (sq_pos_of_pos hden_pos)) hr_lo
  have hr1 : 1 ≤ r := Nat.succ_le_of_lt (by exact_mod_cast hr_pos)
  let R : ℝ := c * (r : ℝ)
  let s : ℝ := Real.sqrt (2 * R)
  let x : ℝ := Real.sqrt (2 * R + 1 / 4) - 1 / 2
  let n' : ℕ := Nat.floor x
  have hR_nn : 0 ≤ R := by dsimp [R]; positivity
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by dsimp [R]; positivity)
  have h2R_le : 2 * R ≤ (n : ℝ) ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hr_hi (show 0 ≤ 2 * c by positivity)
    have hlhs : 2 * c * ((n : ℝ) ^ 2 / (2 * c)) = (n : ℝ) ^ 2 := by field_simp
    dsimp [R]; linarith
  have hn'n : n' ≤ n := floor_sqrt_le_of_sq h2R_le
  have h_inner : (∑ i ∈ Finset.Icc 1 2, (Nat.choose n' i : ℝ)) ≤ c * (r : ℝ) ^ (1 : ℝ) := by
    rw [Real.rpow_one]
    exact two_inner_le_of_floor hR_nn
  have h_outer :
      (∑ i ∈ Finset.Icc 1 (2 - 1), ∑ j ∈ Finset.Icc 1 (2 - i),
        (Nat.choose n' j : ℝ) * (Nat.choose (n - n') i : ℝ)) ≤
          (r : ℝ) - c * (r : ℝ) ^ (1 : ℝ) := by
    rw [sum_outer_two, Nat.cast_sub hn'n, Real.rpow_one]
    have hn'_le_s : (n' : ℝ) ≤ s :=
      (Nat.floor_le (sqrt_shift_nonneg R hR_nn)).trans (sqrt_shift_le_sqrt (2 * R) (by positivity))
    have hdiff_le : (n : ℝ) - (n' : ℝ) ≤ (n : ℝ) - s + 2 := by
      have hsq : s ≤ Real.sqrt (2 * R + 1 / 4) := Real.sqrt_le_sqrt (by linarith)
      have hx_lt : x < (n' : ℝ) + 1 := Nat.lt_floor_add_one x
      dsimp [x, n'] at hx_lt ⊢
      linarith
    have hsqrt_lo :
        ((n : ℝ) + 2) / (Real.sqrt (2 * c) + (1 - c) / Real.sqrt (2 * c)) ≤ Real.sqrt (r : ℝ) := by
      refine Real.le_sqrt_of_sq_le ?_
      rwa [div_pow]
    have hmul := mul_le_mul_of_nonneg_left hsqrt_lo hden_pos.le
    have hlhs : (Real.sqrt (2 * c) + (1 - c) / Real.sqrt (2 * c)) *
        (((n : ℝ) + 2) / (Real.sqrt (2 * c) + (1 - c) / Real.sqrt (2 * c))) = (n : ℝ) + 2 := by
      field_simp
    have hrhs : (Real.sqrt (2 * c) + (1 - c) / Real.sqrt (2 * c)) * Real.sqrt (r : ℝ) =
        s + (1 - c) * (r : ℝ) / s := by
      have hs_eq : s = Real.sqrt (2 * c) * Real.sqrt (r : ℝ) := by
        dsimp [s, R]
        rw [show 2 * (c * (r : ℝ)) = (2 * c) * (r : ℝ) by ring, Real.sqrt_mul (by positivity)]
      rw [hs_eq]
      field_simp
      rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      ring
    have hn_le_s : (n : ℝ) - s + 2 ≤ (1 - c) * (r : ℝ) / s := by linarith
    have hnn_diff : 0 ≤ (n : ℝ) - (n' : ℝ) := sub_nonneg.mpr (by exact_mod_cast hn'n)
    calc
      (n' : ℝ) * ((n : ℝ) - (n' : ℝ)) ≤ s * ((1 - c) * (r : ℝ) / s) :=
        mul_le_mul hn'_le_s (hdiff_le.trans hn_le_s) hnn_diff hs_pos.le
      _ = (r : ℝ) - c * (r : ℝ) := by field_simp
  simpa only [n', x, R, mul_assoc] using hN₀ hn0 hn'n hr1 h_inner h_outer

/-- Repaired asymptotic lower bound for $k \ge 3$ and $0 < \ell < 1$ on the regime
$(4 k c^{1/k} n^{k-1} / (e (1 - c)))^{k/(k-\ell)} \le r \le ((e n / k)^k / c)^{1/\ell}$. -/
theorem repaired_corollary_part27 {k : ℕ} (hk : 3 ≤ k) {c l δ : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1) (hl0 : 0 < l) (hl1 : l < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ N : ℕ, ∀ {n r : ℕ}, N ≤ n →
      ((4 * (k : ℝ) * c ^ ((k : ℝ)⁻¹) / (Real.exp 1 * (1 - c))) * (n : ℝ) ^ (k - 1)) ^
          ((k : ℝ) / ((k : ℝ) - l)) ≤ (r : ℝ) →
      (r : ℝ) ≤ ((Real.exp 1 * (n : ℝ) / k) ^ k / c) ^ (1 / l) →
      δ * (2 : ℝ) ^ (Nat.floor ((k : ℝ) / Real.exp 1 * (c * (r : ℝ) ^ l) ^ ((k : ℝ)⁻¹))) ≤
        ((qnkGraph n k).neighborPercolationNum r : ℝ) := by
  obtain ⟨N₀, hN₀⟩ := lemma_lower_bound (k := k) (by omega) hc0 hδ0 hδ1
  let A : ℝ := 4 * (k : ℝ) * c ^ ((k : ℝ)⁻¹) / (Real.exp 1 * (1 - c))
  have h1c : 0 < 1 - c := sub_pos.mpr hc1
  have hkpos : (0 : ℝ) < k := by positivity
  have hexp_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hA_pos : 0 < A := by positivity
  let T : ℝ := max 1 (((Real.exp 1) ^ k / c) ^ (1 / l))
  let N₁ : ℕ := Nat.ceil (T ^ (((k : ℝ) - l) / k) / A) + 1
  refine ⟨max N₀ (max 1 N₁), fun {n r} hn hr_lo hr_hi ↦ ?_⟩
  have hn0 : N₀ ≤ n := (le_max_left _ _).trans hn
  have hn1 : 1 ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hnN₁ : N₁ ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have hkl_pos : (0 : ℝ) < (k : ℝ) - l := by
    linarith [show (3 : ℝ) ≤ k by exact_mod_cast hk]
  have hk_div_pos : 0 < (k : ℝ) / ((k : ℝ) - l) := div_pos hkpos hkl_pos
  have hT_le_r : T ≤ (r : ℝ) := by
    have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hN₁_ge : T ^ (((k : ℝ) - l) / k) / A ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_succ _).trans hnN₁)
    have hAn : T ^ (((k : ℝ) - l) / k) ≤ A * (n : ℝ) := by
      have := mul_le_mul_of_nonneg_left hN₁_ge hA_pos.le
      rwa [mul_div_cancel₀ _ hA_pos.ne'] at this
    have hn_le_pow : (n : ℝ) ≤ (n : ℝ) ^ (k - 1) := by
      simpa using pow_right_mono₀ (show (1 : ℝ) ≤ n by exact_mod_cast hn1) (show 1 ≤ k - 1 by omega)
    have hAn_pow : T ^ (((k : ℝ) - l) / k) ≤ A * (n : ℝ) ^ (k - 1) :=
      hAn.trans (mul_le_mul_of_nonneg_left hn_le_pow hA_pos.le)
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hT_pos.le _) hAn_pow hk_div_pos.le
    rw [← Real.rpow_mul hT_pos.le, show ((k : ℝ) - l) / k * (k / ((k : ℝ) - l)) = 1 by
      field_simp [hkl_pos.ne', hkpos.ne'], Real.rpow_one] at hpow
    exact hpow.trans hr_lo
  have hr1 : 1 ≤ r := Nat.succ_le_of_lt
    (by exact_mod_cast lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hT_le_r))
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
  let R : ℝ := c * (r : ℝ) ^ l
  let x : ℝ := (k : ℝ) / Real.exp 1 * R ^ ((k : ℝ)⁻¹)
  let n' : ℕ := Nat.floor x
  have hR_nn : 0 ≤ R := by dsimp [R]; positivity
  have hkn' : k ≤ n' := by
    refine Nat.le_floor ?_
    have hr_tail : ((Real.exp 1) ^ k / c) ^ (1 / l) ≤ (r : ℝ) := (le_max_right _ _).trans hT_le_r
    have hr_l : (Real.exp 1) ^ k / c ≤ (r : ℝ) ^ l := by
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hr_tail hl0.le
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hl0.ne', Real.rpow_one] at hpow
    have hc_r : (Real.exp 1) ^ k ≤ R := by
      have := mul_le_mul_of_nonneg_left hr_l hc0.le
      rwa [mul_div_cancel₀ _ hc0.ne'] at this
    have hexp_le : Real.exp 1 ≤ R ^ ((k : ℝ)⁻¹) := by
      have hpow := Real.rpow_le_rpow (by positivity) hc_r (inv_nonneg.mpr hkpos.le)
      rwa [← Real.rpow_natCast (Real.exp 1) k, ← Real.rpow_mul hexp_pos.le,
        mul_inv_cancel₀ hkpos.ne', Real.rpow_one] at hpow
    calc
      (k : ℝ) = (k : ℝ) / Real.exp 1 * Real.exp 1 := by field_simp
      _ ≤ x := mul_le_mul_of_nonneg_left hexp_le (by positivity)
  have hR_hi : R ≤ (Real.exp 1 * (n : ℝ) / k) ^ k := by
    have hrl : (r : ℝ) ^ l ≤ (Real.exp 1 * (n : ℝ) / k) ^ k / c := by
      have hpow := Real.rpow_le_rpow (Nat.cast_nonneg r) hr_hi hl0.le
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hl0.ne', Real.rpow_one] at hpow
    have := mul_le_mul_of_nonneg_left hrl hc0.le
    rwa [mul_div_cancel₀ _ hc0.ne'] at this
  have hn'n : n' ≤ n := k_floor_le_of_le (by omega) hR_nn hR_hi
  have h_inner : (∑ i ∈ Finset.Icc 1 k, (Nat.choose n' i : ℝ)) ≤ c * (r : ℝ) ^ l :=
    k_inner_le_of_floor (by omega) hR_nn hkn'
  have h_outer :
      (∑ i ∈ Finset.Icc 1 (k - 1), ∑ j ∈ Finset.Icc 1 (k - i),
        (Nat.choose n' j : ℝ) * (Nat.choose (n - n') i : ℝ)) ≤ (r : ℝ) - c * (r : ℝ) ^ l := by
    have hn'1 : 1 ≤ n' := le_trans (by omega) hkn'
    refine (sum_choose_vandermonde_bound hn'1 hn'n (by omega)).trans ?_
    have hn'_le_x : (n' : ℝ) ≤ x := Nat.floor_le (by dsimp [x]; positivity)
    have hnr : A * (n : ℝ) ^ (k - 1) ≤ (r : ℝ) ^ (((k : ℝ) - l) / k) := by
      have hpow := Real.rpow_le_rpow (by positivity) hr_lo (div_nonneg hkl_pos.le hkpos.le)
      rwa [← Real.rpow_mul (by positivity), show (k : ℝ) / ((k : ℝ) - l) * (((k : ℝ) - l) / k) = 1
        by field_simp [hkl_pos.ne', hkpos.ne'], Real.rpow_one] at hpow
    have hR_split : R ^ ((k : ℝ)⁻¹) = c ^ ((k : ℝ)⁻¹) * (r : ℝ) ^ (l / k) := by
      dsimp [R]
      rw [Real.mul_rpow hc0.le (Real.rpow_nonneg (Nat.cast_nonneg r) l),
        ← Real.rpow_mul (Nat.cast_nonneg r), div_eq_mul_inv]
    have hrpow_sum : (r : ℝ) ^ (((k : ℝ) - l) / k) * (r : ℝ) ^ (l / k) = (r : ℝ) := by
      rw [← Real.rpow_add hr_pos, show ((k : ℝ) - l) / k + l / k = 1 by field_simp; ring,
        Real.rpow_one]
    have hrl_le : (r : ℝ) ^ l ≤ (r : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hr1) hl1.le).trans_eq (Real.rpow_one _)
    calc
      4 * (n' : ℝ) * (n : ℝ) ^ (k - 1)
          ≤ 4 * x * (n : ℝ) ^ (k - 1) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hn'_le_x (by positivity)) (by positivity)
      _ = (1 - c) * (A * (n : ℝ) ^ (k - 1)) * (r : ℝ) ^ (l / k) := by
        dsimp [x, A]
        rw [hR_split]
        field_simp [h1c.ne', hexp_pos.ne', hkpos.ne']
      _ ≤ (1 - c) * (r : ℝ) ^ (((k : ℝ) - l) / k) * (r : ℝ) ^ (l / k) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnr h1c.le) (by positivity)
      _ = (1 - c) * (r : ℝ) := by rw [mul_assoc, hrpow_sum]
      _ ≤ (r : ℝ) - c * (r : ℝ) ^ l := by nlinarith
  exact hN₀ hn0 hn'n hr1 h_inner h_outer

/-- Repaired asymptotic lower bound for $k \ge 3$ and $\ell = 1$ on the upper regime
$((1 - \eta) e n / k)^k / c \le r \le (e n / k)^k / c$. -/
theorem repaired_corollary_part28 {k : ℕ} (hk : 3 ≤ k) {c δ : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let η : ℝ := min ((2 * (k : ℝ))⁻¹) ((1 - c) / (16 * c) * (Real.exp 1 / k) ^ k)
    ∃ N : ℕ, ∀ {n r : ℕ}, N ≤ n →
      ((1 - η) * Real.exp 1 * (n : ℝ) / k) ^ k / c ≤ (r : ℝ) →
      (r : ℝ) ≤ (Real.exp 1 * (n : ℝ) / k) ^ k / c →
      δ * (2 : ℝ) ^ (Nat.floor ((k : ℝ) / Real.exp 1 * (c * (r : ℝ)) ^ ((k : ℝ)⁻¹))) ≤
        ((qnkGraph n k).neighborPercolationNum r : ℝ) := by
  intro η
  obtain ⟨N₀, hN₀⟩ := lemma_lower_bound (k := k) (by omega) hc0 hδ0 hδ1
  have h1c : 0 < 1 - c := sub_pos.mpr hc1
  have hkpos : (0 : ℝ) < k := by positivity
  have hexp_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hη_pos : 0 < η :=
    lt_min (by positivity)
      (mul_pos (div_pos h1c (by positivity)) (pow_pos (div_pos hexp_pos hkpos) k))
  have hη_le_inv : η ≤ (2 * (k : ℝ))⁻¹ := min_le_left _ _
  have hη_le_main : η ≤ (1 - c) / (16 * c) * (Real.exp 1 / k) ^ k := min_le_right _ _
  have hη_le_sixth : η ≤ 1 / 6 := by
    refine hη_le_inv.trans ?_
    have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have h1η_pos : 0 < 1 - η := by linarith
  refine ⟨max N₀ (max (2 * k) (Nat.ceil η⁻¹ + 1)), fun {n r} hn hr_lo hr_hi ↦ ?_⟩
  have hn0 : N₀ ≤ n := (le_max_left _ _).trans hn
  have hn2k : 2 * k ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hnη : Nat.ceil η⁻¹ + 1 ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by
    have h1 : 1 ≤ n := by omega
    have hpos : 0 < ((1 - η) * Real.exp 1 * (n : ℝ) / k) ^ k / c := by positivity
    exact lt_of_lt_of_le hpos hr_lo
  have hr1 : 1 ≤ r := Nat.succ_le_of_lt (by exact_mod_cast hr_pos)
  let R : ℝ := c * (r : ℝ)
  let x : ℝ := (k : ℝ) / Real.exp 1 * R ^ ((k : ℝ)⁻¹)
  let n' : ℕ := Nat.floor x
  have hR_nn : 0 ≤ R := by dsimp [R]; positivity
  have hx_lo : (1 - η) * (n : ℝ) ≤ x := by
    have hc_r_lo : ((1 - η) * Real.exp 1 * (n : ℝ) / k) ^ k ≤ R := by
      have := mul_le_mul_of_nonneg_left hr_lo hc0.le
      rwa [mul_div_cancel₀ _ hc0.ne'] at this
    have hpow := Real.rpow_le_rpow (by positivity) hc_r_lo (inv_nonneg.mpr hkpos.le)
    rw [← Real.rpow_natCast ((1 - η) * Real.exp 1 * (n : ℝ) / k) k,
      ← Real.rpow_mul (by positivity), mul_inv_cancel₀ hkpos.ne', Real.rpow_one] at hpow
    calc
      (1 - η) * (n : ℝ) = (k : ℝ) / Real.exp 1 * ((1 - η) * Real.exp 1 * (n : ℝ) / k) := by
        field_simp
      _ ≤ x := mul_le_mul_of_nonneg_left hpow (by positivity)
  have hkn' : k ≤ n' := by
    refine Nat.le_floor ?_
    have hk_le : (k : ℝ) ≤ (1 - η) * (n : ℝ) := by
      have hn_ge : 2 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2k
      nlinarith
    exact hk_le.trans hx_lo
  have hR_hi : R ≤ (Real.exp 1 * (n : ℝ) / k) ^ k := by
    have := mul_le_mul_of_nonneg_left hr_hi hc0.le
    rwa [mul_div_cancel₀ _ hc0.ne'] at this
  have hn'n : n' ≤ n := k_floor_le_of_le (by omega) hR_nn hR_hi
  have h_inner : (∑ i ∈ Finset.Icc 1 k, (Nat.choose n' i : ℝ)) ≤ c * (r : ℝ) ^ (1 : ℝ) := by
    rw [Real.rpow_one]
    exact k_inner_le_of_floor (by omega) hR_nn hkn'
  have h_outer :
      (∑ i ∈ Finset.Icc 1 (k - 1), ∑ j ∈ Finset.Icc 1 (k - i),
        (Nat.choose n' j : ℝ) * (Nat.choose (n - n') i : ℝ)) ≤
          (r : ℝ) - c * (r : ℝ) ^ (1 : ℝ) := by
    rw [Real.rpow_one]
    refine (sum_choose_vandermonde_near_full hn'n (by omega)).trans ?_
    have h1_le_ηn : 1 ≤ η * (n : ℝ) := by
      have hceil : η⁻¹ ≤ (n : ℝ) :=
        (Nat.le_ceil η⁻¹).trans (by exact_mod_cast le_trans (Nat.le_succ _) hnη)
      have hmul := mul_le_mul_of_nonneg_left hceil hη_pos.le
      rwa [mul_inv_cancel₀ hη_pos.ne'] at hmul
    have hx_lt : x < (n' : ℝ) + 1 := Nat.lt_floor_add_one x
    have hdiff_le : (n : ℝ) - (n' : ℝ) ≤ 2 * η * (n : ℝ) := by linarith
    have hbern : (1 / 2 : ℝ) ≤ (1 - η) ^ k := by
      have h1 := one_sub_mul_le_pow hη_pos.le (by linarith : η ≤ 1) k
      have hkη : (k : ℝ) * η ≤ 1 / 2 := by
        have hmul := mul_le_mul_of_nonneg_left hη_le_inv hkpos.le
        have hEq : (k : ℝ) * (2 * (k : ℝ))⁻¹ = 1 / 2 := by field_simp
        linarith
      linarith
    have hr_ge : (1 / 2 : ℝ) * (Real.exp 1 * (n : ℝ) / k) ^ k / c ≤ (r : ℝ) := by
      have hpow_split :
          ((1 - η) * Real.exp 1 * (n : ℝ) / k) ^ k / c =
            (1 - η) ^ k * (Real.exp 1 * (n : ℝ) / k) ^ k / c := by
        rw [show (1 - η) * Real.exp 1 * (n : ℝ) / k = (1 - η) * (Real.exp 1 * (n : ℝ) / k) by ring,
          mul_pow]
      calc
        (1 / 2 : ℝ) * (Real.exp 1 * (n : ℝ) / k) ^ k / c
            ≤ (1 - η) ^ k * (Real.exp 1 * (n : ℝ) / k) ^ k / c :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hbern (by positivity)) hc0.le
        _ = ((1 - η) * Real.exp 1 * (n : ℝ) / k) ^ k / c := hpow_split.symm
        _ ≤ (r : ℝ) := hr_lo
    calc
      4 * ((n : ℝ) - (n' : ℝ)) * (n : ℝ) ^ (k - 1)
          ≤ 4 * (2 * η * (n : ℝ)) * (n : ℝ) ^ (k - 1) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hdiff_le zero_le_four) (by positivity)
      _ = 8 * η * (n : ℝ) ^ k := by
        have : (n : ℝ) * (n : ℝ) ^ (k - 1) = (n : ℝ) ^ k := by
          rw [← pow_succ']; congr 1; omega
        nlinarith
      _ ≤ 8 * ((1 - c) / (16 * c) * (Real.exp 1 / k) ^ k) * (n : ℝ) ^ k :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hη_le_main (by norm_num))
          (by positivity)
      _ = (1 - c) * ((1 / 2 : ℝ) * (Real.exp 1 * (n : ℝ) / k) ^ k / c) := by
        rw [show Real.exp 1 * (n : ℝ) / k = (Real.exp 1 / k) * (n : ℝ) by ring, mul_pow]
        ring
      _ ≤ (1 - c) * (r : ℝ) := mul_le_mul_of_nonneg_left hr_ge h1c.le
      _ = (r : ℝ) - c * (r : ℝ) := by ring
  exact hN₀ hn0 hn'n hr1 h_inner h_outer

/-! ### Counterexamples to published Theorem `\label{thm: min-set}` Equations `(9)–(11)` -/

private lemma twelve_mul_cube_lt_two_pow : ∀ n : ℕ, 20 ≤ n → 12 * n ^ 3 < 2 ^ n
  | 0, h => absurd h (by decide)
  | n + 1, h => by
    rcases Nat.eq_or_lt_of_le h with h20 | hgt
    · have : n = 19 := by omega
      subst this; decide
    · have ih := twelve_mul_cube_lt_two_pow n (by omega)
      have h4n2 : 4 * n ^ 2 ≤ n ^ 3 := by
        calc
          4 * n ^ 2 ≤ n * n ^ 2 := Nat.mul_le_mul_right (n ^ 2) (by omega)
          _ = n ^ 3 := (pow_succ' n 2).symm
      have h3n : 3 * n + 1 ≤ n ^ 2 := by nlinarith
      have hcube : (n + 1) ^ 3 ≤ 2 * n ^ 3 := by
        calc
          (n + 1) ^ 3 = n ^ 3 + 3 * n ^ 2 + (3 * n + 1) := by ring
          _ ≤ 2 * n ^ 3 := by linarith
      calc
        12 * (n + 1) ^ 3 ≤ 2 * (12 * n ^ 3) := by linarith
        _ < 2 * 2 ^ n := Nat.mul_lt_mul_of_pos_left ih (by decide)
        _ = 2 ^ (n + 1) := (pow_succ' 2 n).symm

private lemma two_mul_four_pow_lt_five_pow : ∀ n : ℕ, 4 ≤ n → 2 * 4 ^ n < 5 ^ n
  | 0, h => absurd h (by decide)
  | n + 1, h => by
    rcases Nat.eq_or_lt_of_le h with h4 | hgt
    · have : n = 3 := by omega
      subst this; decide
    · have ih := two_mul_four_pow_lt_five_pow n (by omega)
      calc
        2 * 4 ^ (n + 1) = 4 * (2 * 4 ^ n) := by ring
        _ < 4 * 5 ^ n := Nat.mul_lt_mul_of_pos_left ih (by decide)
        _ ≤ 5 * 5 ^ n := Nat.mul_le_mul_right _ (by omega)
        _ = 5 ^ (n + 1) := (pow_succ' 5 n).symm

private lemma pow_four_lt_two_pow : ∀ n : ℕ, 17 ≤ n → n ^ 4 < 2 ^ n
  | 0, h => absurd h (by decide)
  | n + 1, h => by
    rcases Nat.eq_or_lt_of_le h with h17 | hgt
    · have : n = 16 := by omega
      subst this; decide
    · have ih := pow_four_lt_two_pow n (by omega)
      have h2n : 4 * n + 1 ≤ n ^ 2 := by nlinarith
      have h3n : 7 * n ^ 2 ≤ n ^ 3 :=
        (Nat.mul_le_mul_right (n ^ 2) (show 7 ≤ n by omega)).trans_eq (pow_succ' n 2).symm
      have h4n : 5 * n ^ 3 ≤ n ^ 4 :=
        (Nat.mul_le_mul_right (n ^ 3) (show 5 ≤ n by omega)).trans_eq (pow_succ' n 3).symm
      have hpow4 : (n + 1) ^ 4 ≤ 2 * n ^ 4 := by
        linarith [show (n + 1) ^ 4 = n ^ 4 + 4 * n ^ 3 + 6 * n ^ 2 + (4 * n + 1) by ring]
      calc
        (n + 1) ^ 4 ≤ 2 * n ^ 4 := hpow4
        _ < 2 * 2 ^ n := Nat.mul_lt_mul_of_pos_left ih (by decide)
        _ = 2 ^ (n + 1) := (pow_succ' 2 n).symm

private lemma cor25_26_not_le {n : ℕ} (hn2 : 2 ≤ n) :
    ¬ ((1 / 2 : ℝ) * (2 : ℝ) ^ (Real.sqrt (2 * (1 / 2 : ℝ) * ((n ^ 4 : ℕ) : ℝ))) ≤
      ((qnkGraph n 2).neighborPercolationNum (n ^ 4) : ℝ)) := by
  have hsqrt : Real.sqrt (2 * (1 / 2 : ℝ) * ((n ^ 4 : ℕ) : ℝ)) = ((n ^ 2 : ℕ) : ℝ) := by
    have heq : 2 * (1 / 2 : ℝ) * ((n ^ 4 : ℕ) : ℝ) = ((n ^ 2 : ℕ) : ℝ) * ((n ^ 2 : ℕ) : ℝ) := by
      push_cast; ring
    rw [heq, Real.sqrt_mul_self (Nat.cast_nonneg _)]
  rw [hsqrt, Real.rpow_natCast]
  have hnum_le : ((qnkGraph n 2).neighborPercolationNum (n ^ 4) : ℝ) ≤ (2 : ℝ) ^ n := by
    exact_mod_cast neighborPercolationNum_qnk_le_two_pow n 2 (n ^ 4)
  have hpow_lt : 2 * 2 ^ n < 2 ^ (n ^ 2) := by
    rw [← pow_succ']
    exact Nat.pow_lt_pow_right (by norm_num) (by nlinarith)
  have hpow_ltR : (2 : ℝ) ^ n < (1 / 2 : ℝ) * (2 : ℝ) ^ (n ^ 2) := by
    have : 2 * (2 : ℝ) ^ n < (2 : ℝ) ^ (n ^ 2) := by exact_mod_cast hpow_lt
    linarith
  linarith

/-- Unbounded counterexample family (`k = 2`, `ℓ = 1`) refuting the unguarded asymptotic lower
bound $m(Q_{n,2}, r) \ge \delta 2^{\sqrt{2cr}}$ for $r < 2^n$ without an upper cutoff on $r$. -/
theorem counterexample_cor26 :
    ∀ N : ℕ, ∃ n ≥ N, ∃ r : ℕ,
      2 ≤ r ∧
      r < 2 ^ n ∧
      (n : ℝ) ^ 2 /
        (Real.sqrt (2 * (1 / 2 : ℝ)) + (1 - (1 / 2 : ℝ)) / Real.sqrt (2 * (1 / 2 : ℝ))) ^ 2 ≤
          (r : ℝ) ∧
      ¬ ((1 / 2 : ℝ) * (2 : ℝ) ^ (Real.sqrt (2 * (1 / 2 : ℝ) * (r : ℝ))) ≤
        ((qnkGraph n 2).neighborPercolationNum r : ℝ)) := by
  intro N
  let n := max N 17
  have hr2 : 2 ≤ n ^ 4 :=
    le_trans (by decide : 2 ≤ 17 ^ 4) (Nat.pow_le_pow_left (le_max_right N 17) 4)
  refine ⟨n, le_max_left _ _, n ^ 4, hr2, pow_four_lt_two_pow n (le_max_right N 17), ?_,
    cor25_26_not_le (le_trans (by decide) (le_max_right N 17))⟩
  have hn17 : 17 ≤ n := le_max_right N 17
  have hden : (Real.sqrt (2 * (1 / 2 : ℝ)) +
      (1 - (1 / 2 : ℝ)) / Real.sqrt (2 * (1 / 2 : ℝ))) ^ 2 = 9 / 4 := by norm_num
  rw [hden]
  have h1 : (n : ℝ) ^ 2 / (9 / 4 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have h2 : (n : ℝ) ^ 2 ≤ ((n ^ 4 : ℕ) : ℝ) := by
    exact_mod_cast Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 4)
  exact h1.trans h2

/-- Unbounded counterexample family (`k = 3`, `ℓ = 1/2`) refuting the unguarded $\exp$-based
asymptotic lower bound with $r < 2^n$. -/
theorem counterexample_cor27 :
    ∀ N : ℕ, ∃ n ≥ N, ∃ r : ℕ,
      2 ≤ r ∧
      r < 2 ^ n ∧
      (n : ℝ) ^ (((3 : ℝ) * ((3 : ℝ) - 1)) / ((3 : ℝ) - (1 / 2 : ℝ))) *
        (Real.exp 1 / ((3 : ℝ) - 1)) ^
          ((((3 : ℝ) - 1) * (3 : ℝ)) / ((3 : ℝ) - (1 / 2 : ℝ))) *
        ((1 / 2 : ℝ) / 2) ^
          (((3 : ℝ) / ((3 : ℝ) * ((3 : ℝ) - (1 / 2 : ℝ)))) * (1 / (1 - (1 / 2 : ℝ)))) ≤
            (r : ℝ) ∧
      ¬ ((1 / 2 : ℝ) * Real.exp ((r : ℝ) ^ ((1 / 2 : ℝ) / (3 : ℝ)) *
          ((3 : ℝ) / Real.exp 1) * (((1 / 2 : ℝ) / (3 : ℝ)) ^ ((3 : ℝ)⁻¹))) ≤
        ((qnkGraph n 3).neighborPercolationNum r : ℝ)) := by
  intro N
  let m := N + 22
  let n := 6 * m + 1
  have hm22 : 22 ≤ m := by dsimp [m]; omega
  have hnN : N ≤ n := by dsimp [n, m]; omega
  have hn20 : 20 ≤ n := by dsimp [n, m]; omega
  have hr2 : 2 ≤ 2 ^ (6 * m) :=
    le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by dsimp [m]; omega))
  have hexp_lt3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  refine ⟨n, hnN, 2 ^ (6 * m), hr2,
    Nat.pow_lt_pow_right (by decide : 1 < 2) (by dsimp [n]; omega), ?_, ?_⟩
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hp1 : (n : ℝ) ^ (((3 : ℝ) * ((3 : ℝ) - 1)) / ((3 : ℝ) - (1 / 2 : ℝ))) ≤ (n : ℝ) ^ 3 := by
      simpa using Real.rpow_le_rpow_of_exponent_le hn1
        (show ((3 : ℝ) * ((3 : ℝ) - 1)) / ((3 : ℝ) - (1 / 2 : ℝ)) ≤ 3 by norm_num)
    have hp2 : (Real.exp 1 / ((3 : ℝ) - 1)) ^
        ((((3 : ℝ) - 1) * (3 : ℝ)) / ((3 : ℝ) - (1 / 2 : ℝ))) ≤ 4 := by
      have he1 : 1 ≤ Real.exp 1 / ((3 : ℝ) - 1) := by have := Real.exp_one_gt_d9; linarith
      have hpow1 : (Real.exp 1 / ((3 : ℝ) - 1)) ^
          ((((3 : ℝ) - 1) * (3 : ℝ)) / ((3 : ℝ) - (1 / 2 : ℝ))) ≤
            (Real.exp 1 / ((3 : ℝ) - 1)) ^ (3 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le he1 (by norm_num)
      have hpow2 : (Real.exp 1 / ((3 : ℝ) - 1)) ^ (3 : ℝ) ≤ (3 / 2 : ℝ) ^ (3 : ℝ) :=
        Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
      exact hpow1.trans (hpow2.trans (by norm_num))
    have hp3 : ((1 / 2 : ℝ) / 2) ^
        (((3 : ℝ) / ((3 : ℝ) * ((3 : ℝ) - (1 / 2 : ℝ)))) * (1 / (1 - (1 / 2 : ℝ)))) ≤ 1 :=
      Real.rpow_le_one (by norm_num) (by norm_num) (by norm_num)
    have h4n : 4 * (n : ℝ) ^ 3 ≤ ((2 ^ (6 * m) : ℕ) : ℝ) := by
      have hlt := twelve_mul_cube_lt_two_pow n hn20
      have h2n : 2 ^ n = 2 * 2 ^ (6 * m) := pow_succ' 2 (6 * m)
      exact_mod_cast (by omega : 4 * n ^ 3 ≤ 2 ^ (6 * m))
    calc
      (n : ℝ) ^ (((3 : ℝ) * ((3 : ℝ) - 1)) / ((3 : ℝ) - (1 / 2 : ℝ))) *
          (Real.exp 1 / ((3 : ℝ) - 1)) ^
            ((((3 : ℝ) - 1) * (3 : ℝ)) / ((3 : ℝ) - (1 / 2 : ℝ))) *
          ((1 / 2 : ℝ) / 2) ^
            (((3 : ℝ) / ((3 : ℝ) * ((3 : ℝ) - (1 / 2 : ℝ)))) * (1 / (1 - (1 / 2 : ℝ))))
          ≤ ((n : ℝ) ^ 3 * 4) * 1 :=
        mul_le_mul (mul_le_mul hp1 hp2 (by positivity) (by positivity)) hp3 (by positivity)
          (by positivity)
      _ ≤ ((2 ^ (6 * m) : ℕ) : ℝ) := by linarith
  · have hnum_le : ((qnkGraph n 3).neighborPercolationNum (2 ^ (6 * m)) : ℝ) ≤ (2 : ℝ) ^ n := by
      exact_mod_cast neighborPercolationNum_qnk_le_two_pow n 3 (2 ^ (6 * m))
    have hr_rpow : ((2 ^ (6 * m) : ℕ) : ℝ) ^ ((1 / 2 : ℝ) / (3 : ℝ)) = (2 ^ m : ℝ) := by
      have heq : ((2 ^ (6 * m) : ℕ) : ℝ) = ((2 ^ m : ℝ)) ^ (6 : ℝ) := by
        rw [show 6 * m = m * 6 by ring, pow_mul]
        push_cast
        rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [heq, ← Real.rpow_mul (by positivity)]
      norm_num
    have hcoeff1 : 1 ≤ (3 : ℝ) / Real.exp 1 := (one_le_div hexp_pos).mpr hexp_lt3.le
    have hcoeff2 : (1 / 2 : ℝ) ≤ ((1 / 2 : ℝ) / (3 : ℝ)) ^ ((3 : ℝ)⁻¹) := by
      have hpow := Real.rpow_le_rpow (by norm_num)
        (show ((1 / 2 : ℝ)) ^ (3 : ℝ) ≤ (1 / 2 : ℝ) / 3 by norm_num)
        (show (0 : ℝ) ≤ (3 : ℝ)⁻¹ by norm_num)
      rwa [← Real.rpow_mul (by norm_num), show (3 : ℝ) * (3 : ℝ)⁻¹ = 1 by norm_num,
        Real.rpow_one] at hpow
    have hexp_ge : (2 ^ (m - 1) : ℝ) ≤
        ((2 ^ (6 * m) : ℕ) : ℝ) ^ ((1 / 2 : ℝ) / (3 : ℝ)) * ((3 : ℝ) / Real.exp 1) *
          (((1 / 2 : ℝ) / (3 : ℝ)) ^ ((3 : ℝ)⁻¹)) := by
      rw [hr_rpow]
      have h2m : (2 ^ (m - 1) : ℝ) = (2 ^ m : ℝ) * (1 / 2 : ℝ) := by
        have hnat : (2 ^ m : ℝ) = (2 ^ (m - 1) : ℝ) * 2 := by
          exact_mod_cast
            (by rw [← pow_succ, Nat.sub_add_cancel (by omega)] : 2 ^ m = 2 ^ (m - 1) * 2)
        linarith
      calc
        (2 ^ (m - 1) : ℝ) = (2 ^ m : ℝ) * 1 * (1 / 2 : ℝ) := by linarith
        _ ≤ (2 ^ m : ℝ) * ((3 : ℝ) / Real.exp 1) * (((1 / 2 : ℝ) / (3 : ℝ)) ^ ((3 : ℝ)⁻¹)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hcoeff1 (by positivity)) hcoeff2
            (by positivity) (by positivity)
    have hterm_le_exp :
        ((2 ^ (m - 1) : ℝ) ^ 7) / (Nat.factorial 7 : ℝ) ≤ Real.exp (2 ^ (m - 1) : ℝ) := by
      have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ (2 ^ (m - 1) : ℝ) by positivity) 8
      have hsingle := Finset.single_le_sum
        (f := fun k ↦ (2 ^ (m - 1) : ℝ) ^ k / (k.factorial : ℝ))
        (fun k _ ↦ by positivity) (Finset.mem_range.mpr (by decide : 7 < 8))
      exact hsingle.trans hsum
    have hpow_nat : 2 * 5040 * 2 ^ n < (2 ^ (m - 1)) ^ 7 := by
      have hpow15 : 4 * 5040 < 2 ^ (m - 7) :=
        (by decide : 4 * 5040 < 2 ^ 15).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      have hmul := Nat.mul_lt_mul_of_pos_right hpow15 (pow_pos (by decide : 0 < 2) (6 * m))
      have hlhs_eq : 4 * 5040 * 2 ^ (6 * m) = 2 * 5040 * 2 ^ n := by
        have h2n : 2 ^ n = 2 * 2 ^ (6 * m) := pow_succ' 2 (6 * m)
        linarith
      have hrhs_eq : 2 ^ (m - 7) * 2 ^ (6 * m) = (2 ^ (m - 1)) ^ 7 := by
        rw [← pow_add, ← pow_mul]
        exact congrArg (2 ^ ·) (by omega)
      exact hlhs_eq ▸ hmul.trans_eq hrhs_eq
    have hpow_R :
        (2 : ℝ) ^ n < (1 / 2 : ℝ) * (((2 ^ (m - 1) : ℝ) ^ 7) / (Nat.factorial 7 : ℝ)) := by
      have hfact : (Nat.factorial 7 : ℝ) = 5040 := by norm_num
      have hnat : 2 * 5040 * (2 : ℝ) ^ n < (2 ^ (m - 1) : ℝ) ^ 7 := by exact_mod_cast hpow_nat
      rw [hfact]
      linarith
    have hexp_mono := Real.exp_le_exp.mpr hexp_ge
    linarith

/-- Unbounded counterexample family (`k = 3`, `ℓ = 1`) refuting the unguarded $\exp$-based
asymptotic lower bound for $r = 12 n^3 < 2^n$. -/
theorem counterexample_cor28 :
    ∀ N : ℕ, ∃ n ≥ N, ∃ r : ℕ,
      2 ≤ r ∧
      r < 2 ^ n ∧
      (n : ℝ) ^ 3 *
        ((2 / (1 - (1 / 2 : ℝ))) * (Real.exp 1 / ((3 : ℝ) - 1)) ^ (3 - 1) *
          ((1 / 2 : ℝ) / 2) ^ ((3 : ℝ)⁻¹) * ((3 : ℝ) / Real.exp 1)) ^
            ((3 : ℝ) / ((3 : ℝ) - 1)) ≤ (r : ℝ) ∧
      ¬ ((1 / 2 : ℝ) * Real.exp ((r : ℝ) ^ ((3 : ℝ)⁻¹) *
          ((3 : ℝ) / Real.exp 1) * (((1 / 2 : ℝ) / 2) ^ ((3 : ℝ)⁻¹))) ≤
        ((qnkGraph n 3).neighborPercolationNum r : ℝ)) := by
  intro N
  let n := max N 20
  have hn20 : 20 ≤ n := le_max_right N 20
  have hr2 : 2 ≤ 12 * n ^ 3 := by
    have : 1 ≤ n ^ 3 := one_le_pow₀ (by omega)
    omega
  have hexp_lt : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hexp_gt : (5 / 2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  refine ⟨n, le_max_left N 20, 12 * n ^ 3, hr2, twelve_mul_cube_lt_two_pow n hn20, ?_, ?_⟩
  · have hbase_eq :
        (2 / (1 - (1 / 2 : ℝ))) * (Real.exp 1 / ((3 : ℝ) - 1)) ^ (3 - 1) *
          ((1 / 2 : ℝ) / 2) ^ ((3 : ℝ)⁻¹) * ((3 : ℝ) / Real.exp 1) =
            (3 * Real.exp 1) * (1 / 4 : ℝ) ^ ((3 : ℝ)⁻¹) := by
      have hexp_ne : Real.exp 1 ≠ 0 := hexp_pos.ne'
      field_simp
      ring
    rw [hbase_eq, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (show (0 : ℝ) ≤ 1 / 4 by norm_num)]
    have hquart : (1 / 4 : ℝ) ^ ((3 : ℝ)⁻¹ * ((3 : ℝ) / ((3 : ℝ) - 1))) = 1 / 2 := by
      rw [show (3 : ℝ)⁻¹ * ((3 : ℝ) / ((3 : ℝ) - 1)) = 1 / 2 by norm_num,
        show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℝ) by norm_num,
        ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [hquart]
    have hcube : (3 * Real.exp 1) ^ (3 : ℝ) ≤ (24 : ℝ) ^ (2 : ℝ) := by
      have h1 : (3 * Real.exp 1) ^ (3 : ℝ) ≤ (3 * 2.72 : ℝ) ^ (3 : ℝ) :=
        Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
      exact h1.trans (by norm_num)
    have hpow12 : (3 * Real.exp 1) ^ ((3 : ℝ) / ((3 : ℝ) - 1)) ≤ 24 := by
      have h := Real.rpow_le_rpow (by positivity) hcube (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      rw [← Real.rpow_mul (by positivity), ← Real.rpow_mul (by norm_num)] at h
      norm_num at h ⊢
      exact h
    have hle12 : (3 * Real.exp 1) ^ ((3 : ℝ) / ((3 : ℝ) - 1)) * (1 / 2 : ℝ) ≤ 12 := by linarith
    have hmul := mul_le_mul_of_nonneg_left hle12 (show 0 ≤ (n : ℝ) ^ 3 by positivity)
    calc
      (n : ℝ) ^ 3 * ((3 * Real.exp 1) ^ ((3 : ℝ) / ((3 : ℝ) - 1)) * (1 / 2 : ℝ))
          ≤ (n : ℝ) ^ 3 * 12 := hmul
      _ = ((12 * n ^ 3 : ℕ) : ℝ) := by push_cast; ring
  · have hnum_le : ((qnkGraph n 3).neighborPercolationNum (12 * n ^ 3) : ℝ) ≤ (2 : ℝ) ^ n := by
      exact_mod_cast neighborPercolationNum_qnk_le_two_pow n 3 (12 * n ^ 3)
    have hr_cast : ((12 * n ^ 3 : ℕ) : ℝ) = 12 * (n : ℝ) ^ 3 := by push_cast; ring
    have hexp_arg :
        ((12 * n ^ 3 : ℕ) : ℝ) ^ ((3 : ℝ)⁻¹) * ((3 : ℝ) / Real.exp 1) *
          (((1 / 2 : ℝ) / 2) ^ ((3 : ℝ)⁻¹)) =
            (3 : ℝ) ^ ((3 : ℝ)⁻¹) * (3 / Real.exp 1) * (n : ℝ) := by
      rw [hr_cast, Real.mul_rpow (by norm_num) (by positivity),
        ← Real.rpow_natCast (n : ℝ) 3, ← Real.rpow_mul (Nat.cast_nonneg n)]
      norm_num
      calc
        (12 : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) * (3 / Real.exp 1) * (1 / 4 : ℝ) ^ (1 / 3 : ℝ)
            = ((12 : ℝ) ^ (1 / 3 : ℝ) * (1 / 4 : ℝ) ^ (1 / 3 : ℝ)) *
                (3 / Real.exp 1) * (n : ℝ) := by ring
        _ = (12 * (1 / 4 : ℝ)) ^ (1 / 3 : ℝ) * (3 / Real.exp 1) * (n : ℝ) := by
          rw [← Real.mul_rpow (by norm_num) (by norm_num)]
        _ = (3 : ℝ) ^ (1 / 3 : ℝ) * (3 / Real.exp 1) * (n : ℝ) := by norm_num
    have hcoeff_ge : 1 ≤ (3 : ℝ) ^ ((3 : ℝ)⁻¹) * (3 / Real.exp 1) := by
      have h31 : (1 : ℝ) ≤ (3 : ℝ) ^ ((3 : ℝ)⁻¹) := Real.one_le_rpow (by norm_num) (by norm_num)
      have h3e : 1 ≤ 3 / Real.exp 1 := (one_le_div hexp_pos).mpr (by linarith)
      exact one_le_mul_of_one_le_of_one_le h31 h3e
    have hn_le_arg : (n : ℝ) ≤
        ((12 * n ^ 3 : ℕ) : ℝ) ^ ((3 : ℝ)⁻¹) * ((3 : ℝ) / Real.exp 1) *
          (((1 / 2 : ℝ) / 2) ^ ((3 : ℝ)⁻¹)) := by
      rw [hexp_arg]
      exact le_mul_of_one_le_left (Nat.cast_nonneg n) hcoeff_ge
    have hexp_n_le : (Real.exp 1) ^ n ≤ Real.exp (n : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
    have hpow_R : 2 * (2 : ℝ) ^ n < (5 / 2 : ℝ) ^ n := by
      have hdiv : 2 * (4 : ℝ) ^ n / (2 : ℝ) ^ n < (5 : ℝ) ^ n / (2 : ℝ) ^ n :=
        div_lt_div_of_pos_right (by exact_mod_cast two_mul_four_pow_lt_five_pow n (by omega))
          (by positivity)
      rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow, ← mul_assoc,
        mul_div_cancel_right₀ _ (by positivity), ← div_pow] at hdiv
      exact hdiv
    have hexp_gt_pow : (5 / 2 : ℝ) ^ n ≤ (Real.exp 1) ^ n :=
      pow_le_pow_left₀ (by norm_num) hexp_gt.le n
    have hexp_mono := Real.exp_le_exp.mpr hn_le_arg
    linarith

end Papers.arxiv_2412_20982
