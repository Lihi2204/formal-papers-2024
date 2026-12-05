module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Conlon, Bjarne Schülke, "Hypergraphs
   Accumulate", arXiv:2405.08239, https://arxiv.org/abs/2405.08239, DOI:
   https://doi.org/10.1093/imrn/rnae289. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_08239.PartTwo

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Upper Bound $\alpha^{(k)} \le \frac{k - 2}{k - 1}$ and Exact Value $\alpha^{(3)} =
  \frac{1}{2}$ (Part III)

Formalization of Section 3.3 (Part III) of David Conlon and Bjarne Schülke, *Hypergraphs Accumulate*
(`arXiv:2405.08239`):

1. **General upper bound $\pi(L^{(k)}_\ell) \le \frac{k - 2}{k - 1}$ and $\alpha^{(k)} \le
  \frac{k - 2}{k - 1}$
   (`singleTuranDensity_ladder_le_div`, `alpha_le_div`)**: via the minimum-degree Turán density
   reduction (`singleTuranDensity_le_of_eventually_minDegree_embeds`), if an $n$-vertex
     $k$-graph $H$
   satisfies $\delta(H) \ge (\frac{k - 2}{k - 1} + \varepsilon)\binom{n}{k - 1}$, then the common
   link intersection of any $k - 1$ vertices has size at least $(k - 1)\varepsilon\binom{n}{k - 1}
   \ge \varepsilon\binom{n}{k - 1}$, strictly exceeding the at most $|B|\binom{n}{k - 2}$
   $(k - 1)$-subsets meeting a bounded forbidden vertex set $B$ for $n$ large. Starting from any
   edge $v_{\ell, 1}\cdots v_{\ell, k - 1} t$ and greedily selecting disjoint rungs backwards from
   $\ell$ down to $1$ embeds $L^{(k)}_\ell$ into $H$.
2. **DeBiasio–Jiang $3$-graph and $\alpha^{(3)} = 1/2$ (`debiasioJiang`,
   `le_singleTuranDensity_zycle_three`, `alpha_three_eq_half`)**: on $A \sqcup B$ with
   $|A| = \lfloor n / 2 \rfloor$ and $|B| = \lceil n / 2 \rceil$, taking all triples $a_i b_j a_k$
   and $a_i b_j b_k$ with $i, j < k$ yields a $3$-graph with at least
   $2 \sum_{r = 0}^{\lfloor n / 2 \rfloor - 1} r^2 \sim \frac{1}{2}\binom{n}{3}$ edges that is
   $Z^{(3)}_\ell$-free for every $\ell \ge 2$ (pure rungs force strictly decreasing maximum indices
   around the zycle, while mixed rungs force strictly increasing maximum indices). Consequently
   $\pi(Z^{(3)}_\ell) \ge 1/2$ for all $\ell \ge 2$, combining with Part II and
   $\alpha^{(3)} \le \frac{3 - 2}{3 - 1} = 1/2$ to give $\alpha^{(3)} = 1/2$.

## Main declarations

- `Papers.arxiv_2405_08239.singleTuranDensity_ladder_le_div`
- `Papers.arxiv_2405_08239.alpha_le_div`
- `Papers.arxiv_2405_08239.DJVertex`, `djIndex`, `debiasioJiang`
- `Papers.arxiv_2405_08239.le_singleTuranDensity_zycle_three`
- `Papers.arxiv_2405_08239.alpha_three_eq_half`

## Source correspondence

- `main.tex` (Section 3.3, lines 655–671): DeBiasio–Jiang
  construction for $\pi(Z^{(3)}_\ell) \ge 1/2$, link-intersection ladder embedding under
  $\delta(H) \ge (\frac{k - 2}{k - 1} + \varepsilon)\binom{n}{k - 1}$, and $\alpha^{(3)} = 1/2$.

## Formalization Notes

None.
-/

public section

open Finset Filter TauCeti TauCeti.UniformHypergraph

namespace Papers.arxiv_2405_08239

/-! ### 1. Link-intersection ladder embedding and $\alpha^{(k)} \le \frac{k - 2}{k - 1}$ -/

section UpperBound

/-- In a $k$-graph $H$ (`3 ≤ k`) on a finite type `V` (`n = Fintype.card V`) with minimum degree
`δ(H) ≥ ((k - 2) / (k - 1) + ε) * n.choose (k - 1)`, given any `(k - 1)`-subset `R ⊆ V` and any
forbidden vertex set `B ⊆ V` of size `#B ≤ C`, if `n` is large enough that
`C * n.choose (k - 2) < ε * n.choose (k - 1)`, there exists a `(k - 1)`-subset `S ⊆ V` disjoint
from `B` such that `insert w S ∈ H.edges` for every `w ∈ R`. -/
private lemma exists_common_link_disjoint {k C : ℕ} (hk : 3 ≤ k) {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] (H : UniformHypergraph k V) {ε : ℝ} (hε : 0 < ε)
    (hmin : (((k : ℝ) - 2) / ((k : ℝ) - 1) + ε) * ((Fintype.card V).choose (k - 1) : ℝ) ≤
      (H.minDegree : ℝ))
    {R : Finset V} (hR : #R = k - 1) {B : Finset V} (hB : #B ≤ C)
    (hsmall : (C : ℝ) * ((Fintype.card V).choose (k - 2) : ℝ) <
      ε * ((Fintype.card V).choose (k - 1) : ℝ)) :
    ∃ S : Finset V, #S = k - 1 ∧ Disjoint S B ∧ ∀ w ∈ R, insert w S ∈ H.edges := by
  classical
  set n : ℕ := Fintype.card V
  change (((k : ℝ) - 2) / ((k : ℝ) - 1) + ε) * (n.choose (k - 1) : ℝ) ≤ (H.minDegree : ℝ) at hmin
  let U_sub : Finset (Finset V) := (univ : Finset V).powersetCard (k - 1)
  have hU_card : #U_sub = n.choose (k - 1) := by
    dsimp only [U_sub]
    rw [card_powersetCard, card_univ]
  -- For each `w ∈ V`, the link neighborhood `linkSet w` has cardinality `H.degree w`.
  let linkSet (w : V) : Finset (Finset V) :=
    U_sub.filter fun S ↦ w ∉ S ∧ insert w S ∈ H.edges
  have hlink_card : ∀ w : V, #(linkSet w) = H.degree w := by
    intro w
    rw [degree_def]
    refine card_bij (fun S _ ↦ insert w S) (fun S hS ↦ ?_) (fun S₁ hS₁ S₂ hS₂ hEq ↦ ?_)
      (fun e he ↦ ?_)
    · rcases mem_filter.mp hS with ⟨_, _, he⟩
      exact mem_incEdges_iff.mpr ⟨he, mem_insert_self w S⟩
    · have hw₁ : w ∉ S₁ := (mem_filter.mp hS₁).2.1
      have hw₂ : w ∉ S₂ := (mem_filter.mp hS₂).2.1
      calc S₁ = (insert w S₁).erase w := (erase_insert hw₁).symm
        _ = (insert w S₂).erase w := by rw [hEq]
        _ = S₂ := erase_insert hw₂
    · rcases mem_incEdges_iff.mp he with ⟨heH, hwe⟩
      refine ⟨e.erase w, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩,
        notMem_erase w e, ?_⟩, insert_erase hwe⟩
      · rw [card_erase_of_mem hwe, H.edge_card e heH]
      · rwa [insert_erase hwe]
  -- Complement `complLink w = U_sub \ linkSet w` has size at most `(1 / (k - 1) - ε) *
  -- n.choose (k - 1)`.
  let complLink (w : V) : Finset (Finset V) := U_sub \ linkSet w
  have hcompl_card : ∀ w : V,
      (#(complLink w) : ℝ) ≤ (1 / ((k : ℝ) - 1) - ε) * (n.choose (k - 1) : ℝ) := by
    intro w
    have hsub : linkSet w ⊆ U_sub := filter_subset _ _
    dsimp only [complLink]
    rw [card_sdiff_of_subset hsub, Nat.cast_sub (card_le_card hsub), hU_card,
      hlink_card w]
    have hdeg_ge : (H.minDegree : ℝ) ≤ (H.degree w : ℝ) :=
      Nat.cast_le.mpr (minDegree_le_degree H w)
    have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
      have : (3 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
      linarith
    have hid : (n.choose (k - 1) : ℝ) - (((k : ℝ) - 2) / ((k : ℝ) - 1) + ε) * (n.choose (k - 1)
      : ℝ) =
        (1 / ((k : ℝ) - 1) - ε) * (n.choose (k - 1) : ℝ) := by
      field_simp [hk1_pos.ne']; ring
    linarith
  -- Common link intersection `I_link = U_sub \ R.biUnion complLink` has size `≥ ε * n.choose
  -- (k - 1)`.
  let badLink : Finset (Finset V) := R.biUnion complLink
  have hbadLink_card : (#badLink : ℝ) ≤ (1 - ε) * (n.choose (k - 1) : ℝ) := by
    have h1 : (#badLink : ℝ) ≤ ∑ w ∈ R, (#(complLink w) : ℝ) := by
      exact_mod_cast card_biUnion_le
    have h2 : ∑ w ∈ R, (#(complLink w) : ℝ) ≤
        (#R : ℝ) * ((1 / ((k : ℝ) - 1) - ε) * (n.choose (k - 1) : ℝ)) := by
      calc ∑ w ∈ R, (#(complLink w) : ℝ)
          ≤ ∑ _w ∈ R, ((1 / ((k : ℝ) - 1) - ε) * (n.choose (k - 1) : ℝ)) :=
            sum_le_sum fun w _ ↦ hcompl_card w
        _ = (#R : ℝ) * ((1 / ((k : ℝ) - 1) - ε) * (n.choose (k - 1) : ℝ)) := by
            rw [sum_const, nsmul_eq_mul]
    have hR_real : (#R : ℝ) = (k : ℝ) - 1 := by
      rw [hR, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
      have : (3 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
      linarith
    have hid : ((k : ℝ) - 1) * ((1 / ((k : ℝ) - 1) - ε) * (n.choose (k - 1) : ℝ)) =
        (1 - ((k : ℝ) - 1) * ε) * (n.choose (k - 1) : ℝ) := by
      field_simp [hk1_pos.ne']
    have hk1_ge : (1 : ℝ) ≤ (k : ℝ) - 1 := by
      have : (3 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
      linarith
    have hchoose_nonneg : 0 ≤ (n.choose (k - 1) : ℝ) := Nat.cast_nonneg _
    have hε_le : ε ≤ ((k : ℝ) - 1) * ε := by nlinarith
    rw [hR_real, hid] at h2
    nlinarith
  let I_link : Finset (Finset V) := U_sub \ badLink
  have hI_card : ε * (n.choose (k - 1) : ℝ) ≤ (#I_link : ℝ) := by
    have hsub : badLink ⊆ U_sub := biUnion_subset.mpr fun _ _ ↦ sdiff_subset
    dsimp only [I_link]
    rw [card_sdiff_of_subset hsub, Nat.cast_sub (card_le_card hsub), hU_card]
    linarith
  -- At most `#B * n.choose (k - 2)` sets in `U_sub` intersect `B`.
  let hitB : Finset (Finset V) := U_sub.filter fun S ↦ ¬ Disjoint S B
  have hhitB_sub : hitB ⊆ B.biUnion fun b ↦
      ((univ : Finset V).powersetCard (k - 2)).image (insert b) := by
    intro S hS
    rcases mem_filter.mp hS with ⟨hSU, hnotDisj⟩
    rw [not_disjoint_iff] at hnotDisj
    rcases hnotDisj with ⟨b, hbS, hbB⟩
    refine mem_biUnion.mpr ⟨b, hbB, mem_image.mpr ⟨S.erase b, mem_powersetCard.mpr ⟨subset_univ
      _, ?_⟩,
      insert_erase hbS⟩⟩
    rw [card_erase_of_mem hbS, (mem_powersetCard.mp hSU).2]
    omega
  have hhitB_card : (#hitB : ℝ) ≤ (C : ℝ) * (n.choose (k - 2) : ℝ) := by
    have h1 : #hitB ≤ ∑ b ∈ B, #(((univ : Finset V).powersetCard (k - 2)).image (insert b)) :=
      (card_le_card hhitB_sub).trans card_biUnion_le
    have h2 : ∑ b ∈ B, #(((univ : Finset V).powersetCard (k - 2)).image (insert b)) ≤
        #B * n.choose (k - 2) := by
      calc ∑ b ∈ B, #(((univ : Finset V).powersetCard (k - 2)).image (insert b))
          ≤ ∑ _b ∈ B, n.choose (k - 2) :=
            sum_le_sum fun b _ ↦ card_image_le.trans (by rw [card_powersetCard, card_univ])
        _ = #B * n.choose (k - 2) := by rw [sum_const, smul_eq_mul]
    have h3 : (#hitB : ℝ) ≤ (#B : ℝ) * (n.choose (k - 2) : ℝ) := by
      exact_mod_cast h1.trans h2
    exact h3.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hB) (Nat.cast_nonneg _))
  -- Since `#hitB < #I_link`, there exists `S ∈ I_link \ hitB`.
  have hdiff_ne : (I_link \ hitB).Nonempty := by
    rw [← card_pos]
    by_contra h0; push Not at h0
    have hsub : I_link ⊆ hitB :=
      sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h0))
    have hle : (#I_link : ℝ) ≤ (#hitB : ℝ) := Nat.cast_le.mpr (card_le_card hsub)
    linarith
  rcases hdiff_ne with ⟨S, hS⟩
  rcases mem_sdiff.mp hS with ⟨hSI, hSnotB⟩
  rcases mem_sdiff.mp hSI with ⟨hSU, hSnotBad⟩
  refine ⟨S, (mem_powersetCard.mp hSU).2, ?_, fun w hwR ↦ ?_⟩
  · by_contra hnotDisj
    exact hSnotB (mem_filter.mpr ⟨hSU, hnotDisj⟩)
  · have hnotCompl : S ∉ complLink w := fun hc ↦
      hSnotBad (mem_biUnion.mpr ⟨w, hwR, hc⟩)
    have hmemLink : S ∈ linkSet w := by
      by_contra hnotLink
      exact hnotCompl (mem_sdiff.mpr ⟨hSU, hnotLink⟩)
    exact (mem_filter.mp hmemLink).2.2

/-- **Part III (ladder Turán density upper bound)**: for every $k \ge 3$ and every $\ell \in
  \mathbb{N}$,
$\pi(L^{(k)}_\ell) \le \frac{k - 2}{k - 1}$. -/
theorem singleTuranDensity_ladder_le_div {k : ℕ} (hk : 3 ≤ k) (ℓ : ℕ) :
    singleTuranDensity (ladder (by omega : 1 ≤ k) ℓ) ≤ ((k : ℝ) - 2) / ((k : ℝ) - 1) := by
  have hk1 : 1 ≤ k := by omega
  have hd_nonneg : 0 ≤ ((k : ℝ) - 2) / ((k : ℝ) - 1) := by
    have : (3 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
    exact div_nonneg (by linarith) (by linarith)
  refine singleTuranDensity_le_of_eventually_minDegree_embeds hk1 (ladder hk1 ℓ) hd_nonneg ?_
  intro ε hε
  let C : ℕ := ℓ * (k - 1) + 1
  let n₀ : ℕ := k + Nat.ceil (((k : ℝ) - 1) * (C : ℝ) / ε) + 1
  refine ⟨n₀, fun {V} _ _ _ H hn hmin ↦ ?_⟩
  classical
  set n : ℕ := Fintype.card V
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
    linarith
  have hchoose_pos : (0 : ℝ) < (n.choose (k - 1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by dsimp [n, n₀] at hn ⊢; omega))
  -- Compare `C * n.choose (k - 2) < ε * n.choose (k - 1)` via `(n - (k - 2)) * n.choose (k -
  -- 2) = (k - 1) * n.choose (k - 1)`.
  have hsmall : (C : ℝ) * (n.choose (k - 2) : ℝ) < ε * (n.choose (k - 1) : ℝ) := by
    have hnat_id : (n - (k - 2)) * n.choose (k - 2) = (k - 1) * n.choose (k - 1) := by
      have hsucc : (k - 2) + 1 = k - 1 := by omega
      have h1 := Nat.choose_succ_right_eq n (k - 2)
      rw [hsucc] at h1
      linarith
    have hreal_id : ((n : ℝ) - ((k : ℝ) - 2)) * (n.choose (k - 2) : ℝ) =
        ((k : ℝ) - 1) * (n.choose (k - 1) : ℝ) := by
      have hcast : (((n - (k - 2)) * n.choose (k - 2) : ℕ) : ℝ) =
          (((k - 1) * n.choose (k - 1) : ℕ) : ℝ) := congrArg Nat.cast hnat_id
      push_cast [Nat.cast_sub (by dsimp [n, n₀] at hn ⊢; omega : k - 2 ≤ n),
        Nat.cast_sub (by omega : 2 ≤ k), Nat.cast_sub (by omega : 1 ≤ k)] at hcast
      exact hcast
    have hsub_gt : ((k : ℝ) - 1) * (C : ℝ) / ε < (n : ℝ) - ((k : ℝ) - 2) := by
      have hceil : ((k : ℝ) - 1) * (C : ℝ) / ε ≤ (Nat.ceil (((k : ℝ) - 1) * (C : ℝ) / ε) : ℝ) :=
        Nat.le_ceil _
      have hn_cast : (n₀ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      dsimp [n₀] at hn_cast
      push_cast at hn_cast
      linarith
    have hchoose2_nonneg : 0 ≤ (n.choose (k - 2) : ℝ) := Nat.cast_nonneg _
    have hsub_pos : 0 < (n : ℝ) - ((k : ℝ) - 2) := by
      have : (0 : ℝ) ≤ ((k : ℝ) - 1) * (C : ℝ) / ε := by positivity
      linarith
    rcases eq_or_lt_of_le hchoose2_nonneg with h0 | hpos2
    · rw [← h0, mul_zero]; exact mul_pos hε hchoose_pos
    · have hmul1 : (((k : ℝ) - 1) * (C : ℝ) / ε) * (n.choose (k - 2) : ℝ) <
          ((n : ℝ) - ((k : ℝ) - 2)) * (n.choose (k - 2) : ℝ) :=
        mul_lt_mul_of_pos_right hsub_gt hpos2
      rw [hreal_id] at hmul1
      have hmul2 : ((k : ℝ) - 1) * ((C : ℝ) * (n.choose (k - 2) : ℝ)) <
          ((k : ℝ) - 1) * (ε * (n.choose (k - 1) : ℝ)) := by
        have hstep : ((k : ℝ) - 1) * ((C : ℝ) * (n.choose (k - 2) : ℝ)) =
            ε * ((((k : ℝ) - 1) * (C : ℝ) / ε) * (n.choose (k - 2) : ℝ)) := by
          field_simp [hε.ne']
        rw [hstep]
        nlinarith
      exact lt_of_mul_lt_mul_left hmul2 hk1_pos.le
  rcases eq_or_ne ℓ 0 with rfl | hℓ_ne
  · -- When `ℓ = 0`, `ladder hk1 0` has a single vertex `Sum.inr ()` and no edges.
    rcases ‹Nonempty V› with ⟨v₀⟩
    refine embeds_iff.mpr ⟨fun _ ↦ v₀, isEmbed_iff.mpr ⟨?_, isHom_iff.mpr fun e he ↦ ?_⟩⟩
    · rintro (⟨i, _⟩ | ⟨⟩) (⟨i', _⟩ | ⟨⟩) _
      · exact Fin.elim0 i
      · exact Fin.elim0 i
      · exact Fin.elim0 i'
      · rfl
    · rcases (mem_edges_ladder_iff hk1).mp he with ⟨i, _, _, _⟩ | ⟨h0, _⟩
      · exact Fin.elim0 i
      · omega
  · -- When `1 ≤ ℓ`, extract an initial edge `e₀ ∈ H.edges`, pick `v_any ∈ e₀` and top rung
    -- `R_{ℓ-1}`, and iteratively choose disjoint lower rungs `R_{ℓ-2}, ..., R_0`.
    have hℓ_pos : 1 ≤ ℓ := Nat.one_le_iff_ne_zero.mpr hℓ_ne
    have hmin_pos : 0 < H.minDegree := by
      have : (0 : ℝ) < (H.minDegree : ℝ) := by
        have : 0 < (((k : ℝ) - 2) / ((k : ℝ) - 1) + ε) * (n.choose (k - 1) : ℝ) := by positivity
        linarith
      exact Nat.cast_pos.mp this
    rcases ‹Nonempty V› with ⟨v_any⟩
    have hdeg_pos : 0 < H.degree v_any := lt_of_lt_of_le hmin_pos (minDegree_le_degree H v_any)
    rw [degree_def, card_pos] at hdeg_pos
    rcases hdeg_pos with ⟨e₀, he₀_inc⟩
    rcases mem_incEdges_iff.mp he₀_inc with ⟨he₀_H, hv_e₀⟩
    -- Build reverse rungs `S_r` (`0 ≤ r < ℓ`, where `S_r` represents rung `ℓ - 1 - r`) by
    -- induction.
    have h_build : ∀ s : ℕ, s < ℓ →
        ∃ (f : Fin (s + 1) → Finset V),
          (∀ a, #(f a) = k - 1) ∧
          (∀ a, Disjoint (f a) {v_any}) ∧
          (∀ a b, a ≠ b → Disjoint (f a) (f b)) ∧
          insert v_any (f ⟨0, Nat.zero_lt_succ s⟩) ∈ H.edges ∧
          ∀ (a : Fin (s + 1)) (ha : a.1 + 1 < s + 1),
            ∀ w ∈ f a, insert w (f ⟨a.1 + 1, ha⟩) ∈ H.edges := by
      intro s
      induction s with
      | zero =>
          intro _
          refine ⟨fun _ ↦ e₀.erase v_any, fun _ ↦ ?_, fun _ ↦ ?_, fun a b hab ↦ ?_, ?_,
            fun a ha ↦ ?_⟩
          · rw [card_erase_of_mem hv_e₀, H.edge_card e₀ he₀_H]
          · simp
          · exact absurd (Fin.ext (by omega)) hab
          · rwa [insert_erase hv_e₀]
          · omega
      | succ s ih =>
          intro hs
          rcases ih (by omega) with ⟨f_prev, hf_card, hf_t, hf_disj, hf_top, hf_adj⟩
          let B : Finset V := insert v_any ((univ : Finset (Fin (s + 1))).biUnion f_prev)
          have hB_card : #B ≤ C := by
            have h1 : #B ≤ 1 + ∑ a : Fin (s + 1), #(f_prev a) := by
              calc #B ≤ #((univ : Finset (Fin (s + 1))).biUnion f_prev) + 1 := card_insert_le _ _
                _ = 1 + #((univ : Finset (Fin (s + 1))).biUnion f_prev) := Nat.add_comm _ 1
                _ ≤ 1 + ∑ a : Fin (s + 1), #(f_prev a) :=
                    Nat.add_le_add_left card_biUnion_le 1
            have h2 : ∑ a : Fin (s + 1), #(f_prev a) = (s + 1) * (k - 1) := by
              simp [hf_card]
            have h3 : (s + 1) * (k - 1) ≤ ℓ * (k - 1) :=
              Nat.mul_le_mul_right (k - 1) (by omega)
            dsimp [C]; omega
          rcases exists_common_link_disjoint hk H hε hmin
            (hf_card ⟨s, Nat.lt_succ_self s⟩) hB_card hsmall with ⟨S_new, hS_card, hS_disjB,
              hS_link⟩
          have hS_not_t : Disjoint S_new {v_any} :=
            disjoint_of_subset_right (singleton_subset_iff.mpr (mem_insert_self v_any _)) hS_disjB
          have hS_disj_prev : ∀ a : Fin (s + 1), Disjoint S_new (f_prev a) := fun a ↦
            disjoint_of_subset_right
              ((subset_biUnion_of_mem f_prev (mem_univ a)).trans (subset_insert v_any _)) hS_disjB
          let f_next : Fin (s + 2) → Finset V := fun a ↦
            if h : a.1 < s + 1 then f_prev ⟨a.1, h⟩ else S_new
          refine ⟨f_next, fun a ↦ ?_, fun a ↦ ?_, fun a b hab ↦ ?_, ?_, fun a ha w hw ↦ ?_⟩
          · dsimp [f_next]; split_ifs with h
            · exact hf_card _
            · exact hS_card
          · dsimp [f_next]; split_ifs with h
            · exact hf_t _
            · exact hS_not_t
          · dsimp [f_next]; split_ifs with ha hb
            · exact hf_disj _ _ (fun hEq ↦ hab (Fin.ext (Fin.mk.inj hEq)))
            · exact (hS_disj_prev _).symm
            · exact hS_disj_prev _
            · exact absurd (Fin.ext (by omega)) hab
          · dsimp [f_next]; exact hf_top
          · by_cases ha_prev : a.1 + 1 < s + 1
            · have h1 : f_next a = f_prev ⟨a.1, by omega⟩ := by
                simp only [f_next, dite_eq_left (by omega : a.1 < s + 1)]
              have h2 : f_next ⟨a.1 + 1, ha⟩ = f_prev ⟨a.1 + 1, ha_prev⟩ := by
                simp only [f_next, dite_eq_left ha_prev]
              rw [h1] at hw; rw [h2]
              exact hf_adj ⟨a.1, by omega⟩ ha_prev w hw
            · have ha_eq : a.1 = s := by omega
              have h1 : f_next a = f_prev ⟨s, Nat.lt_succ_self s⟩ := by
                simp only [f_next, dite_eq_left (by omega : a.1 < s + 1)]
                exact congrArg f_prev (Fin.ext ha_eq)
              have h2 : f_next ⟨a.1 + 1, ha⟩ = S_new := by
                simp only [f_next, dite_eq_right (by omega : ¬ a.1 + 1 < s + 1)]
              rw [h1] at hw; rw [h2]
              exact hS_link w hw
    rcases h_build (ℓ - 1) (Nat.sub_lt hℓ_pos Nat.zero_lt_one) with
      ⟨f_rev, hf_card, hf_t, hf_disj, hf_top, hf_adj⟩
    -- Re-index rungs forward: `rungSet i = f_rev (ℓ - 1 - i)`.
    have hidx_lt : ∀ i : Fin ℓ, ℓ - 1 - i.1 < (ℓ - 1) + 1 := fun i ↦ by omega
    let rungSet (i : Fin ℓ) : Finset V := f_rev ⟨ℓ - 1 - i.1, hidx_lt i⟩
    let enumRung (i : Fin ℓ) : Fin (k - 1) ≃ rungSet i :=
      (Finset.equivFinOfCardEq (hf_card ⟨ℓ - 1 - i.1, hidx_lt i⟩)).symm
    let φ : LadderVertex k ℓ → V :=
      Sum.elim (fun p ↦ (enumRung p.1 p.2).1) (fun _ ↦ v_any)
    have hφ_inj : Function.Injective φ := by
      rintro (⟨i₁, j₁⟩ | ⟨⟩) (⟨i₂, j₂⟩ | ⟨⟩) hEq
      · by_cases hi : i₁ = i₂
        · subst hi
          exact congrArg Sum.inl (Prod.ext rfl ((enumRung i₁).injective (Subtype.ext hEq)))
        · exfalso
          have hrev_ne : (⟨ℓ - 1 - i₁.1, hidx_lt i₁⟩ : Fin ((ℓ - 1) + 1)) ≠
              ⟨ℓ - 1 - i₂.1, hidx_lt i₂⟩ := fun h ↦
            hi (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
          have hm₁ : φ (Sum.inl (i₁, j₁)) ∈ f_rev ⟨ℓ - 1 - i₁.1, hidx_lt i₁⟩ :=
            (enumRung i₁ j₁).2
          have hm₂ : φ (Sum.inl (i₂, j₂)) ∈ f_rev ⟨ℓ - 1 - i₂.1, hidx_lt i₂⟩ :=
            (enumRung i₂ j₂).2
          rw [← hEq] at hm₂
          exact disjoint_left.mp (hf_disj _ _ hrev_ne) hm₁ hm₂
      · have hm₁ : (enumRung i₁ j₁).1 ∈ f_rev ⟨ℓ - 1 - i₁.1, hidx_lt i₁⟩ := (enumRung i₁ j₁).2
        exact False.elim
          ((disjoint_left.mp (hf_t ⟨ℓ - 1 - i₁.1, hidx_lt i₁⟩) hm₁) (mem_singleton.mpr hEq))
      · have hm₂ : (enumRung i₂ j₂).1 ∈ f_rev ⟨ℓ - 1 - i₂.1, hidx_lt i₂⟩ := (enumRung i₂ j₂).2
        exact False.elim
          ((disjoint_left.mp (hf_t ⟨ℓ - 1 - i₂.1, hidx_lt i₂⟩) hm₂) (mem_singleton.mpr hEq.symm))
      · rfl
    have hrung_img : ∀ i : Fin ℓ, (ladderRung k ℓ i).image φ = rungSet i := by
      intro i
      refine eq_of_subset_of_card_le (image_subset_iff.mpr fun u hu ↦ ?_) ?_
      · rcases mem_ladderRung_iff.mp hu with ⟨j, rfl⟩
        exact (enumRung i j).2
      · rw [card_image_of_injective _ hφ_inj, card_ladderRung,
          hf_card ⟨ℓ - 1 - i.1, hidx_lt i⟩]
    refine embeds_iff.mpr ⟨φ, isEmbed_iff.mpr ⟨hφ_inj, isHom_iff.mpr fun e he ↦ ?_⟩⟩
    rcases (mem_edges_ladder_iff hk1).mp he with ⟨i, hlt, j, rfl⟩ | ⟨_, rfl⟩
    · rw [image_insert, hrung_img i]
      have hrev_lt : (ℓ - 1 - (i.1 + 1)) + 1 < (ℓ - 1) + 1 := by omega
      have hfin_eq : (⟨(ℓ - 1 - (i.1 + 1)) + 1, hrev_lt⟩ : Fin ((ℓ - 1) + 1)) =
          ⟨ℓ - 1 - i.1, hidx_lt i⟩ := Fin.ext (by dsimp; omega)
      have hw_mem : φ (Sum.inl (⟨i.1 + 1, hlt⟩, j)) ∈
          f_rev ⟨ℓ - 1 - (i.1 + 1), by omega⟩ := (enumRung ⟨i.1 + 1, hlt⟩ j).2
      have hstep := hf_adj ⟨ℓ - 1 - (i.1 + 1), by omega⟩ hrev_lt _ hw_mem
      rwa [hfin_eq] at hstep
    · rw [image_insert, hrung_img]
      have hfin_zero : (⟨ℓ - 1 - (ℓ - 1), hidx_lt ⟨ℓ - 1, Nat.sub_lt hℓ_pos Nat.zero_lt_one⟩⟩ :
          Fin ((ℓ - 1) + 1)) = ⟨0, Nat.zero_lt_succ (ℓ - 1)⟩ := Fin.ext (by dsimp; omega)
      change insert v_any (f_rev _) ∈ H.edges
      rw [hfin_zero]
      exact hf_top

/-- **Part III ($\alpha^{(k)} \le \frac{k - 2}{k - 1}$)**: for every integer $k \ge 3$,
$\alpha^{(k)} \le \frac{k - 2}{k - 1}$. -/
theorem alpha_le_div {k : ℕ} (hk : 3 ≤ k) :
    alpha (by omega : 1 ≤ k) ≤ ((k : ℝ) - 2) / ((k : ℝ) - 1) := by
  rw [alpha_def]
  exact ciSup_le fun n ↦ singleTuranDensity_ladder_le_div hk (n + 1)

end UpperBound

/-! ### 2. DeBiasio–Jiang $3$-graph and $\alpha^{(3)} = 1/2$ -/

section DeBiasioJiang

/-- Vertex type `Fin (n / 2) ⊕ Fin ((n + 1) / 2)` of cardinality `n` for the DeBiasio–Jiang
$3$-uniform hypergraph construction ($A = \{a_0, \dots, a_{\lfloor n/2 \rfloor - 1}\}$,
$B = \{b_0, \dots, b_{\lceil n/2 \rceil - 1}\}$). -/
abbrev DJVertex (n : ℕ) : Type := Fin (n / 2) ⊕ Fin ((n + 1) / 2)

/-- Coordinate index `i` of `a_i = Sum.inl i` or `b_i = Sum.inr i` in `DJVertex n`. -/
def djIndex {n : ℕ} : DJVertex n → ℕ :=
  Sum.elim (fun i ↦ i.1) (fun j ↦ j.1)

/-- The **DeBiasio–Jiang $3$-uniform hypergraph** on `Fin (n / 2) ⊕ Fin ((n + 1) / 2)`, whose
edges are all triples $\{a_i, b_j, a_k\}$ with $i, j < k$ and all triples $\{a_i, b_j, b_k\}$
with $i, j < k$. -/
def debiasioJiang (n : ℕ) : UniformHypergraph 3 (DJVertex n) where
  edges :=
    ((univ : Finset (DJVertex n)).powersetCard 3).filter fun e ↦
      (∃ (i k : Fin (n / 2)) (j : Fin ((n + 1) / 2)),
        i.1 < k.1 ∧ j.1 < k.1 ∧ e = {Sum.inl i, Sum.inl k, Sum.inr j}) ∨
      (∃ (i : Fin (n / 2)) (j k : Fin ((n + 1) / 2)),
        i.1 < k.1 ∧ j.1 < k.1 ∧ e = {Sum.inl i, Sum.inr j, Sum.inr k})
  edge_card _ he := (mem_powersetCard.mp (mem_filter.mp he).1).2

private lemma mem_edges_debiasioJiang_iff {n : ℕ} {e : Finset (DJVertex n)} :
    e ∈ (debiasioJiang n).edges ↔
      (∃ (i k : Fin (n / 2)) (j : Fin ((n + 1) / 2)),
        i.1 < k.1 ∧ j.1 < k.1 ∧ e = {Sum.inl i, Sum.inl k, Sum.inr j}) ∨
      (∃ (i : Fin (n / 2)) (j k : Fin ((n + 1) / 2)),
        i.1 < k.1 ∧ j.1 < k.1 ∧ e = {Sum.inl i, Sum.inr j, Sum.inr k}) := by
  rw [debiasioJiang, mem_filter, and_iff_right_iff_imp]
  rintro (⟨i, k, j, hik, _, rfl⟩ | ⟨i, j, k, _, hjk, rfl⟩)
  · refine mem_powersetCard.mpr ⟨subset_univ _, ?_⟩
    have h1 : (Sum.inl i : DJVertex n) ≠ Sum.inl k := fun h ↦ by
      have := congrArg Fin.val (Sum.inl.inj h); omega
    have h2 : (Sum.inl i : DJVertex n) ≠ Sum.inr j := Sum.inl_ne_inr
    have h3 : (Sum.inl k : DJVertex n) ≠ Sum.inr j := Sum.inl_ne_inr
    rw [card_insert_of_notMem (by simp [h1, h2]), card_insert_of_notMem (by simp [h3]),
      card_singleton]
  · refine mem_powersetCard.mpr ⟨subset_univ _, ?_⟩
    have h1 : (Sum.inl i : DJVertex n) ≠ Sum.inr j := Sum.inl_ne_inr
    have h2 : (Sum.inl i : DJVertex n) ≠ Sum.inr k := Sum.inl_ne_inr
    have h3 : (Sum.inr j : DJVertex n) ≠ Sum.inr k := fun h ↦ by
      have := congrArg Fin.val (Sum.inr.inj h); omega
    rw [card_insert_of_notMem (by simp [h1, h2]), card_insert_of_notMem (by simp [h3]),
      card_singleton]

/-- Every edge of `debiasioJiang n` has a unique element maximizing `djIndex`, and this maximum
lies on the majority side ($A$ when two vertices lie in $A$, $B$ when two vertices lie in $B$). -/
private lemma debiasioJiang_edge_unique_max {n : ℕ} {e : Finset (DJVertex n)}
    (he : e ∈ (debiasioJiang n).edges) :
    (∃ z ∈ e, z.isLeft ∧ (∀ w ∈ e, w ≠ z → djIndex w < djIndex z) ∧
      ∃ x ∈ e, ∃ y ∈ e, x ≠ z ∧ y ≠ z ∧ x ≠ y ∧ x.isLeft ∧ y.isRight) ∨
    (∃ z ∈ e, z.isRight ∧ (∀ w ∈ e, w ≠ z → djIndex w < djIndex z) ∧
      ∃ x ∈ e, ∃ y ∈ e, x ≠ z ∧ y ≠ z ∧ x ≠ y ∧ x.isLeft ∧ y.isRight) := by
  rcases mem_edges_debiasioJiang_iff.mp he with
    ⟨i, k, j, hik, hjk, rfl⟩ | ⟨i, j, k, hik, hjk, rfl⟩
  · refine Or.inl ⟨Sum.inl k, by simp, rfl, fun w hw hne ↦ ?_,
      Sum.inl i, by simp, Sum.inr j, by simp, ?_, Sum.inr_ne_inl, Sum.inl_ne_inr, rfl, rfl⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · exact hik
      · exact absurd rfl hne
      · exact hjk
    · intro h; have := congrArg Fin.val (Sum.inl.inj h); omega
  · refine Or.inr ⟨Sum.inr k, by simp, rfl, fun w hw hne ↦ ?_,
      Sum.inl i, by simp, Sum.inr j, by simp, Sum.inl_ne_inr, ?_, Sum.inl_ne_inr, rfl, rfl⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · exact hik
      · exact hjk
      · exact absurd rfl hne
    · intro h; have := congrArg Fin.val (Sum.inr.inj h); omega

/-- **DeBiasio–Jiang zycle-freeness**: for every $\ell \ge 2$ and every $n \in \mathbb{N}$,
`debiasioJiang n` contains no embedded copy of $Z^{(3)}_\ell$. -/
theorem not_embeds_zycle_debiasioJiang {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (n : ℕ) :
    ¬ (zycle (by omega : 1 ≤ 3) hℓ).Embeds (debiasioJiang n) := by
  intro hemb
  rcases embeds_iff.mp hemb with ⟨φ, hφ⟩
  have hφ_inj : Function.Injective φ := (isEmbed_iff.mp hφ).1
  have hφ_hom : (zycle (by omega : 1 ≤ 3) hℓ).IsHom (debiasioJiang n) φ := (isEmbed_iff.mp hφ).2
  let j₀ : Fin 2 := ⟨0, by omega⟩
  let j₁ : Fin 2 := ⟨1, by omega⟩
  let x (r : Fin ℓ) : DJVertex n := φ (r, j₀)
  let y (r : Fin ℓ) : DJVertex n := φ (r, j₁)
  have hxy_ne : ∀ r : Fin ℓ, x r ≠ y r := fun r h ↦ by
    have := congrArg Fin.val (Prod.mk.inj (hφ_inj h)).2; dsimp [j₀, j₁] at this; omega
  have hedge : ∀ (r : Fin ℓ) (j : Fin 2),
      ({φ (zycleNext hℓ r, j), x r, y r} : Finset (DJVertex n)) ∈ (debiasioJiang n).edges := by
    intro r j
    have hsrc : insert (zycleNext hℓ r, j) (zycleRung 3 ℓ r) ∈
        (zycle (by omega : 1 ≤ 3) hℓ).edges :=
      (mem_edges_zycle_iff (by omega : 1 ≤ 3) hℓ).mpr ⟨r, j, rfl⟩
    have himg := isHom_iff.mp hφ_hom _ hsrc
    have hset : (insert (zycleNext hℓ r, j) (zycleRung 3 ℓ r)).image φ =
        {φ (zycleNext hℓ r, j), x r, y r} := by
      ext v
      simp only [mem_image, Finset.mem_insert, Finset.mem_singleton, mem_zycleRung_iff, x, y]
      constructor
      · rintro ⟨u, rfl | ⟨j', rfl⟩, rfl⟩
        · exact Or.inl rfl
        · fin_cases j' <;> simp [j₀, j₁]
      · rintro (rfl | rfl | rfl)
        · exact ⟨(zycleNext hℓ r, j), Or.inl rfl, rfl⟩
        · exact ⟨(r, j₀), Or.inr ⟨j₀, rfl⟩, rfl⟩
        · exact ⟨(r, j₁), Or.inr ⟨j₁, rfl⟩, rfl⟩
    rwa [hset] at himg
  let m (r : Fin ℓ) : ℕ := max (djIndex (x r)) (djIndex (y r))
  have not_LR : ∀ v : DJVertex n, ¬ (v.isLeft = true ∧ v.isRight = true) := by
    rintro (i | j) ⟨h1, h2⟩ <;> simp at h1 h2
  -- Case split on whether ANY rung `r₀` is pure (`x r₀` and `y r₀` on the same side).
  by_cases hex_pure : ∃ r₀ : Fin ℓ, (x r₀).isLeft = (y r₀).isLeft
  · rcases hex_pure with ⟨r₀, hpure₀⟩
    -- Pure regime: starting from `r₀`, every subsequent rung is pure and `m` strictly decreases.
    have hstep_pure : ∀ r : Fin ℓ, (x r).isLeft = (y r).isLeft →
        (x (zycleNext hℓ r)).isLeft = (y (zycleNext hℓ r)).isLeft ∧
        m (zycleNext hℓ r) < m r := by
      intro r hpure
      have h_one : ∀ j : Fin 2,
          (φ (zycleNext hℓ r, j)).isLeft ≠ (x r).isLeft ∧
          djIndex (φ (zycleNext hℓ r, j)) < m r := by
        intro j
        rcases debiasioJiang_edge_unique_max (hedge r j) with
          ⟨z, hz, hzL, hmax, a, ha, b, hb, _, _, _, haL, hbR⟩ |
          ⟨z, hz, hzR, hmax, a, ha, b, hb, _, _, _, haL, hbR⟩
        · have hnotR : ¬ (x r).isRight := by
            intro hxR
            have hyR : (y r).isRight := by
              cases h1 : x r <;> cases h2 : y r <;> simp_all
            have ha_eq : a = φ (zycleNext hℓ r, j) := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at ha
              rcases ha with rfl | rfl | rfl
              · rfl
              · exact absurd ⟨haL, hxR⟩ (not_LR _)
              · exact absurd ⟨haL, hyR⟩ (not_LR _)
            have hz_eq : z = φ (zycleNext hℓ r, j) := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl | rfl
              · rfl
              · exact absurd ⟨hzL, hxR⟩ (not_LR _)
              · exact absurd ⟨hzL, hyR⟩ (not_LR _)
            exact ‹a ≠ z› (ha_eq.trans hz_eq.symm)
          have hxL : (x r).isLeft = true := by cases h1 : x r <;> simp_all
          have hyL : (y r).isLeft = true := by rw [← hpure, hxL]
          have hwR : (φ (zycleNext hℓ r, j)).isRight = true := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hb
            rcases hb with rfl | rfl | rfl
            · exact hbR
            · exact absurd ⟨hxL, hbR⟩ (not_LR _)
            · exact absurd ⟨hyL, hbR⟩ (not_LR _)
          have hw_notL : (φ (zycleNext hℓ r, j)).isLeft = false := by
            cases h1 : φ (zycleNext hℓ r, j) <;> simp_all
          have hz_in_xy : z = x r ∨ z = y r := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl
            · simp [hw_notL] at hzL
            · exact Or.inl rfl
            · exact Or.inr rfl
          refine ⟨by rw [hw_notL, hxL]; decide, ?_⟩
          rcases hz_in_xy with rfl | rfl
          · exact lt_of_lt_of_le (hmax _ (by simp) (by
              intro hEq; rw [hEq, hxL] at hw_notL; contradiction)) (le_max_left _ _)
          · exact lt_of_lt_of_le (hmax _ (by simp) (by
              intro hEq; rw [hEq, hyL] at hw_notL; contradiction)) (le_max_right _ _)
        · have hnotL : ¬ (x r).isLeft := by
            intro hxL
            have hyL : (y r).isLeft = true := by rw [← hpure, hxL]
            have hb_eq : b = φ (zycleNext hℓ r, j) := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hb
              rcases hb with rfl | rfl | rfl
              · rfl
              · exact absurd ⟨hxL, hbR⟩ (not_LR _)
              · exact absurd ⟨hyL, hbR⟩ (not_LR _)
            have hz_eq : z = φ (zycleNext hℓ r, j) := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl | rfl
              · rfl
              · exact absurd ⟨hxL, hzR⟩ (not_LR _)
              · exact absurd ⟨hyL, hzR⟩ (not_LR _)
            exact ‹b ≠ z› (hb_eq.trans hz_eq.symm)
          have hxR : (x r).isRight = true := by cases h1 : x r <;> simp_all
          have hyR : (y r).isRight = true := by
            cases h1 : x r <;> cases h2 : y r <;> simp_all
          have hwL : (φ (zycleNext hℓ r, j)).isLeft = true := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha
            rcases ha with rfl | rfl | rfl
            · exact haL
            · exact absurd ⟨haL, hxR⟩ (not_LR _)
            · exact absurd ⟨haL, hyR⟩ (not_LR _)
          have hz_in_xy : z = x r ∨ z = y r := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl
            · cases h1 : φ (zycleNext hℓ r, j) <;> simp_all
            · exact Or.inl rfl
            · exact Or.inr rfl
          refine ⟨by rw [hwL]; cases h1 : x r <;> simp_all, ?_⟩
          rcases hz_in_xy with rfl | rfl
          · exact lt_of_lt_of_le (hmax _ (by simp) (by
              intro hEq; rw [hEq] at hwL; exact hnotL hwL)) (le_max_left _ _)
          · exact lt_of_lt_of_le (hmax _ (by simp) (by
              intro hEq; rw [hEq, ← hpure] at hwL; exact hnotL hwL)) (le_max_right _ _)
      have h0 := h_one j₀
      have h1 := h_one j₁
      refine ⟨?_, max_lt h0.2 h1.2⟩
      cases hL0 : (φ (zycleNext hℓ r, j₀)).isLeft <;>
        cases hL1 : (φ (zycleNext hℓ r, j₁)).isLeft <;>
        cases hLx : (x r).isLeft <;> simp_all [x, y]
    have hind : ∀ s : ℕ,
        (x ⟨(r₀.1 + s) % ℓ, Nat.mod_lt _ (by omega)⟩).isLeft =
          (y ⟨(r₀.1 + s) % ℓ, Nat.mod_lt _ (by omega)⟩).isLeft ∧
        m ⟨(r₀.1 + s) % ℓ, Nat.mod_lt _ (by omega)⟩ + s ≤ m r₀ := by
      intro s
      induction s with
      | zero =>
          have hfin0 : (⟨(r₀.1 + 0) % ℓ, Nat.mod_lt _ (by omega)⟩ : Fin ℓ) = r₀ :=
            Fin.ext (by simp [Nat.mod_eq_of_lt r₀.2])
          rw [hfin0, add_zero]
          exact ⟨hpure₀, le_refl _⟩
      | succ s ih =>
          let r_cur : Fin ℓ := ⟨(r₀.1 + s) % ℓ, Nat.mod_lt _ (by omega)⟩
          have hnext_eq : zycleNext hℓ r_cur =
              ⟨(r₀.1 + (s + 1)) % ℓ, Nat.mod_lt _ (by omega)⟩ := by
            apply Fin.ext
            rw [val_zycleNext]
            dsimp only [r_cur]
            rw [Nat.mod_add_mod, ← Nat.add_assoc]
          rcases hstep_pure r_cur ih.1 with ⟨hpure_next, hm_lt⟩
          rw [hnext_eq] at hpure_next hm_lt
          dsimp only [r_cur] at hm_lt
          exact ⟨hpure_next, by omega⟩
    have hcycle := (hind ℓ).2
    have hfinℓ : (⟨(r₀.1 + ℓ) % ℓ, Nat.mod_lt _ (by omega)⟩ : Fin ℓ) = r₀ := by
      apply Fin.ext
      change (r₀.1 + ℓ) % ℓ = r₀.1
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt r₀.2]
    rw [hfinℓ] at hcycle
    omega
  · -- Mixed regime: every rung `r` is mixed (`(x r).isLeft ≠ (y r).isLeft`), and `m` strictly
    -- increases.
    push Not at hex_pure
    have hstep_mixed : ∀ r : Fin ℓ, m r < m (zycleNext hℓ r) := by
      intro r
      have hmix := hex_pure r
      have hnext_mix := hex_pure (zycleNext hℓ r)
      obtain ⟨uL, uR, huL_mem, huR_mem, huL, huR, hm_eq⟩ :
          ∃ uL uR : DJVertex n, uL ∈ ({x r, y r} : Finset (DJVertex n)) ∧
            uR ∈ ({x r, y r} : Finset (DJVertex n)) ∧
            uL.isLeft = true ∧ uR.isRight = true ∧
            m r = max (djIndex uL) (djIndex uR) := by
        cases hxL : (x r).isLeft <;> cases hyL : (y r).isLeft
        · simp [hxL, hyL] at hmix
        · refine ⟨y r, x r, by simp, by simp, hyL, ?_, max_comm _ _⟩
          cases h1 : x r <;> simp_all
        · refine ⟨x r, y r, by simp, by simp, hxL, ?_, rfl⟩
          cases h1 : y r <;> simp_all
        · simp [hxL, hyL] at hmix
      have hedge_set : ∀ j : Fin 2,
          ({φ (zycleNext hℓ r, j), x r, y r} : Finset (DJVertex n)) =
            {φ (zycleNext hℓ r, j), uL, uR} := by
        intro j
        simp only [Finset.mem_insert, Finset.mem_singleton] at huL_mem huR_mem
        rcases huL_mem with rfl | rfl <;> rcases huR_mem with rfl | rfl
        · exact absurd ⟨huL, huR⟩ (not_LR _)
        · rfl
        · ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
        · exact absurd ⟨huL, huR⟩ (not_LR _)
      have h_side_bound : ∀ j : Fin 2,
          ((φ (zycleNext hℓ r, j)).isLeft = true →
            djIndex uR < max (djIndex uL) (djIndex (φ (zycleNext hℓ r, j)))) ∧
          ((φ (zycleNext hℓ r, j)).isRight = true →
            djIndex uL < max (djIndex uR) (djIndex (φ (zycleNext hℓ r, j)))) := by
        intro j
        have he := hedge r j
        rw [hedge_set j] at he
        rcases debiasioJiang_edge_unique_max he with
          ⟨z, hz, hzL, hmax, a, ha, _, _, _, _, _, haL, _⟩ |
          ⟨z, hz, hzR, hmax, _, _, b, hb, _, _, _, _, hbR⟩
        · have hwL : (φ (zycleNext hℓ r, j)).isLeft = true := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with hz_eq | hz_eq | hz_eq
            · rw [← hz_eq]; exact hzL
            · simp only [Finset.mem_insert, Finset.mem_singleton] at ha
              rcases ha with ha_eq | ha_eq | ha_eq
              · rw [← ha_eq]; exact haL
              · exact absurd (ha_eq.trans hz_eq.symm) ‹a ≠ z›
              · rw [ha_eq] at haL; exact absurd ⟨haL, huR⟩ (not_LR _)
            · rw [hz_eq] at hzL; exact absurd ⟨hzL, huR⟩ (not_LR _)
          have hw_notR : ¬ (φ (zycleNext hℓ r, j)).isRight = true := by
            cases h1 : φ (zycleNext hℓ r, j) <;> simp_all
          refine ⟨fun _ ↦ ?_, fun hR ↦ absurd hR hw_notR⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with hz_eq | hz_eq | hz_eq
          · rw [← hz_eq]
            exact lt_of_lt_of_le
              (hmax uR (by simp) (fun hEq ↦ by
                rw [← hz_eq, ← hEq] at hwL; exact absurd ⟨hwL, huR⟩ (not_LR _)))
                (le_max_right _ _)
          · rw [← hz_eq]
            exact lt_of_lt_of_le
              (hmax uR (by simp) (fun hEq ↦ by
                rw [← hz_eq, ← hEq] at huL; exact absurd ⟨huL, huR⟩ (not_LR _)))
                (le_max_left _ _)
          · rw [hz_eq] at hzL; exact absurd ⟨hzL, huR⟩ (not_LR _)
        · have hwR : (φ (zycleNext hℓ r, j)).isRight = true := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with hz_eq | hz_eq | hz_eq
            · rw [← hz_eq]; exact hzR
            · rw [hz_eq] at hzR; exact absurd ⟨huL, hzR⟩ (not_LR _)
            · simp only [Finset.mem_insert, Finset.mem_singleton] at hb
              rcases hb with hb_eq | hb_eq | hb_eq
              · rw [← hb_eq]; exact hbR
              · rw [hb_eq] at hbR; exact absurd ⟨huL, hbR⟩ (not_LR _)
              · exact absurd (hb_eq.trans hz_eq.symm) ‹b ≠ z›
          have hw_notL : ¬ (φ (zycleNext hℓ r, j)).isLeft = true := by
            cases h1 : φ (zycleNext hℓ r, j) <;> simp_all
          refine ⟨fun hL ↦ absurd hL hw_notL, fun _ ↦ ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with hz_eq | hz_eq | hz_eq
          · rw [← hz_eq]
            exact lt_of_lt_of_le
              (hmax uL (by simp) (fun hEq ↦ by
                rw [← hz_eq, ← hEq] at hwR; exact absurd ⟨huL, hwR⟩ (not_LR _)))
                (le_max_right _ _)
          · rw [hz_eq] at hzR; exact absurd ⟨huL, hzR⟩ (not_LR _)
          · rw [← hz_eq]
            exact lt_of_lt_of_le
              (hmax uL (by simp) (fun hEq ↦ by
                rw [← hz_eq, ← hEq] at huR; exact absurd ⟨huL, huR⟩ (not_LR _)))
                (le_max_left _ _)
      have h0 := h_side_bound j₀
      have h1 := h_side_bound j₁
      rw [hm_eq]
      cases hx1 : (x (zycleNext hℓ r)).isLeft <;> cases hy1 : (y (zycleNext hℓ r)).isLeft
      · simp [hx1, hy1] at hnext_mix
      · have hx1R : (x (zycleNext hℓ r)).isRight = true := by
          cases h_v : x (zycleNext hℓ r) <;> simp_all
        have hb_R := h0.2 hx1R
        have hb_L := h1.1 hy1
        dsimp [m, x, y]; omega
      · have hy1R : (y (zycleNext hℓ r)).isRight = true := by
          cases h_v : y (zycleNext hℓ r) <;> simp_all
        have hb_L := h0.1 hx1
        have hb_R := h1.2 hy1R
        dsimp [m, x, y]; omega
      · simp [hx1, hy1] at hnext_mix
    have hind : ∀ s : ℕ,
        m ⟨0, by omega⟩ + s ≤ m ⟨s % ℓ, Nat.mod_lt s (by omega)⟩ := by
      intro s
      induction s with
      | zero => simp
      | succ s ih =>
          let r_cur : Fin ℓ := ⟨s % ℓ, Nat.mod_lt s (by omega)⟩
          have hnext_eq : zycleNext hℓ r_cur = ⟨(s + 1) % ℓ, Nat.mod_lt (s + 1) (by omega)⟩ := by
            apply Fin.ext
            rw [val_zycleNext]
            dsimp only [r_cur]
            exact Nat.mod_add_mod s ℓ 1
          have hlt := hstep_mixed r_cur
          rw [hnext_eq] at hlt
          dsimp only [r_cur] at hlt
          omega
    have hcycle := hind ℓ
    have hfin0 : (⟨ℓ % ℓ, Nat.mod_lt ℓ (by omega)⟩ : Fin ℓ) = ⟨0, by omega⟩ :=
      Fin.ext (Nat.mod_self ℓ)
    rw [hfin0] at hcycle
    omega

/-- Edge-count lower bound for the DeBiasio–Jiang $3$-graph:
`2 * ∑ r ∈ range (n / 2), r ^ 2 ≤ #(debiasioJiang n).edges`. -/
private lemma card_edges_debiasioJiang_ge (n : ℕ) :
    2 * ∑ r ∈ range (n / 2), r ^ 2 ≤ #(debiasioJiang n).edges := by
  classical
  let idxA : Type := Σ r : Fin (n / 2), Fin r.1 × Fin r.1
  let mapA : idxA → Finset (DJVertex n) := fun ⟨r, i, j⟩ ↦
    {Sum.inl ⟨i.1, lt_trans i.2 r.2⟩, Sum.inl r, Sum.inr ⟨j.1, by have := r.2; omega⟩}
  let mapB : idxA → Finset (DJVertex n) := fun ⟨r, i, j⟩ ↦
    {Sum.inl ⟨i.1, lt_trans i.2 r.2⟩, Sum.inr ⟨j.1, by have := r.2; omega⟩,
     Sum.inr ⟨r.1, by have := r.2; omega⟩}
  have hmapA_mem : ∀ x : idxA, mapA x ∈ (debiasioJiang n).edges := fun ⟨r, i, j⟩ ↦
    mem_edges_debiasioJiang_iff.mpr (Or.inl ⟨⟨i.1, lt_trans i.2 r.2⟩, r,
      ⟨j.1, by have := r.2; omega⟩, i.2, j.2, rfl⟩)
  have hmapB_mem : ∀ x : idxA, mapB x ∈ (debiasioJiang n).edges := fun ⟨r, i, j⟩ ↦
    mem_edges_debiasioJiang_iff.mpr (Or.inr ⟨⟨i.1, lt_trans i.2 r.2⟩,
      ⟨j.1, by have := r.2; omega⟩, ⟨r.1, by have := r.2; omega⟩, i.2, j.2, rfl⟩)
  have hmapA_inj : Function.Injective mapA := by
    rintro ⟨r₁, i₁, j₁⟩ ⟨r₂, i₂, j₂⟩ hEq
    have hr₁_mem : (Sum.inl r₁ : DJVertex n) ∈ mapA ⟨r₂, i₂, j₂⟩ := hEq ▸ by simp [mapA]
    have hr₂_mem : (Sum.inl r₂ : DJVertex n) ∈ mapA ⟨r₁, i₁, j₁⟩ := hEq.symm ▸ by simp [mapA]
    simp only [mapA, Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq,
      reduceCtorEq, or_false] at hr₁_mem hr₂_mem
    have hr : r₁ = r₂ := by
      rcases hr₁_mem with h1 | rfl
      · rcases hr₂_mem with h2 | rfl
        · have := congrArg Fin.val h1; have := congrArg Fin.val h2; dsimp at *; omega
        · rfl
      · rfl
    subst hr
    have hi_mem : (Sum.inl ⟨i₁.1, lt_trans i₁.2 r₁.2⟩ : DJVertex n) ∈ mapA ⟨r₁, i₂, j₂⟩ :=
      hEq ▸ by simp [mapA]
    simp only [mapA, Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq,
      reduceCtorEq, or_false] at hi_mem
    have hi : i₁ = i₂ := by
      rcases hi_mem with h1 | h2
      · exact Fin.ext (Fin.mk.inj h1)
      · have := congrArg Fin.val h2; dsimp at this; omega
    have hj_mem : (Sum.inr ⟨j₁.1, by have := r₁.2; omega⟩ : DJVertex n) ∈ mapA ⟨r₁, i₂, j₂⟩ :=
      hEq ▸ by simp [mapA]
    simp only [mapA, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq,
      Sum.inr.injEq, false_or] at hj_mem
    have hj : j₁ = j₂ := Fin.ext (Fin.mk.inj hj_mem)
    subst hi; subst hj; rfl
  have hmapB_inj : Function.Injective mapB := by
    rintro ⟨r₁, i₁, j₁⟩ ⟨r₂, i₂, j₂⟩ hEq
    have hr₁_mem : (Sum.inr ⟨r₁.1, by have := r₁.2; omega⟩ : DJVertex n) ∈ mapB ⟨r₂, i₂, j₂⟩ :=
      hEq ▸ by simp [mapB]
    have hr₂_mem : (Sum.inr ⟨r₂.1, by have := r₂.2; omega⟩ : DJVertex n) ∈ mapB ⟨r₁, i₁, j₁⟩ :=
      hEq.symm ▸ by simp [mapB]
    simp only [mapB, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq,
      Sum.inr.injEq, false_or] at hr₁_mem hr₂_mem
    have hr : r₁ = r₂ := by
      rcases hr₁_mem with h1 | h2
      · rcases hr₂_mem with h3 | h4
        · have := congrArg Fin.val h1; have := congrArg Fin.val h3; dsimp at *; omega
        · exact Fin.ext (Fin.mk.inj h4).symm
      · exact Fin.ext (Fin.mk.inj h2)
    subst hr
    have hi_mem : (Sum.inl ⟨i₁.1, lt_trans i₁.2 r₁.2⟩ : DJVertex n) ∈ mapB ⟨r₁, i₂, j₂⟩ :=
      hEq ▸ by simp [mapB]
    simp only [mapB, Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq,
      reduceCtorEq, or_false] at hi_mem
    have hi : i₁ = i₂ := Fin.ext (Fin.mk.inj hi_mem)
    have hj_mem : (Sum.inr ⟨j₁.1, by have := r₁.2; omega⟩ : DJVertex n) ∈ mapB ⟨r₁, i₂, j₂⟩ :=
      hEq ▸ by simp [mapB]
    simp only [mapB, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq,
      Sum.inr.injEq, false_or] at hj_mem
    have hj : j₁ = j₂ := by
      rcases hj_mem with h1 | h2
      · exact Fin.ext (Fin.mk.inj h1)
      · have := congrArg Fin.val h2; dsimp at this; omega
    subst hi; subst hj; rfl
  let FA : Finset (Finset (DJVertex n)) := (univ : Finset idxA).image mapA
  let FB : Finset (Finset (DJVertex n)) := (univ : Finset idxA).image mapB
  have hdisj : Disjoint FA FB := by
    refine disjoint_left.mpr fun e heA heB ↦ ?_
    rcases mem_image.mp heA with ⟨⟨r₁, i₁, j₁⟩, -, rfl⟩
    rcases mem_image.mp heB with ⟨⟨r₂, i₂, j₂⟩, -, hEq⟩
    have hmem : (Sum.inl r₁ : DJVertex n) ∈ mapB ⟨r₂, i₂, j₂⟩ := hEq ▸ by simp [mapA]
    simp only [mapB, Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq,
      reduceCtorEq, or_false] at hmem
    have hmem2 : (Sum.inl ⟨i₁.1, lt_trans i₁.2 r₁.2⟩ : DJVertex n) ∈ mapB ⟨r₂, i₂, j₂⟩ :=
      hEq ▸ by simp [mapA]
    simp only [mapB, Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq,
      reduceCtorEq, or_false] at hmem2
    have := congrArg Fin.val hmem; have := congrArg Fin.val hmem2; dsimp at *; omega
  have hsub : FA ∪ FB ⊆ (debiasioJiang n).edges :=
    union_subset (image_subset_iff.mpr fun x _ ↦ hmapA_mem x)
      (image_subset_iff.mpr fun x _ ↦ hmapB_mem x)
  have hcard_idxA : Fintype.card idxA = ∑ r ∈ range (n / 2), r ^ 2 := by
    rw [Fintype.card_sigma, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Fintype.card_prod, Fintype.card_fin, sq]
  calc 2 * ∑ r ∈ range (n / 2), r ^ 2
      = #FA + #FB := by
        rw [card_image_of_injective _ hmapA_inj, card_image_of_injective _ hmapB_inj,
          card_univ, hcard_idxA]
        omega
    _ = #(FA ∪ FB) := (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ #(debiasioJiang n).edges := card_le_card hsub

/-- **Part III (DeBiasio–Jiang lower bound for $3$-uniform zycles)**: for every $\ell \ge 2$,
$\frac{1}{2} \le \pi(Z^{(3)}_\ell)$. -/
theorem le_singleTuranDensity_zycle_three {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    (1 : ℝ) / 2 ≤ singleTuranDensity (zycle (by omega : 1 ≤ 3) hℓ) := by
  let Z := zycle (by omega : 1 ≤ 3) hℓ
  have hbound_m : ∀ m : ℕ, 2 ≤ m →
      (((m - 1) * m * (2 * m - 1) : ℕ) : ℝ) / (3 : ℝ) ≤
        (singleTuranNumber Z (2 * m) : ℝ) := by
    intro m hm
    have hcard_V : Fintype.card (DJVertex (2 * m)) = 2 * m := by
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega
    have hfree : (debiasioJiang (2 * m)).IsFree (singletonFamily Z) :=
      isFree_singletonFamily_iff.mpr (not_embeds_zycle_debiasioJiang hℓ (2 * m))
    have hle_num : #(debiasioJiang (2 * m)).edges ≤ singleTuranNumber Z (2 * m) := by
      rw [singleTuranNumber_def]
      calc #(debiasioJiang (2 * m)).edges
          ≤ turanNumber 3 (singletonFamily Z) (Fintype.card (DJVertex (2 * m))) :=
            card_edges_le_turanNumber_of_fintype hfree
        _ = turanNumber 3 (singletonFamily Z) (2 * m) := by rw [hcard_V]
    have hsum_id : 6 * ∑ r ∈ range m, r ^ 2 = (m - 1) * m * (2 * m - 1) := by
      clear hm hcard_V hfree hle_num
      induction m with
      | zero => simp
      | succ k ih =>
          rw [sum_range_succ]
          rcases eq_or_ne k 0 with rfl | hk0
          · simp
          · have h1 : k + 1 - 1 = k := Nat.add_sub_cancel k 1
            have h2 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
            rw [h1, h2]
            zify [show 1 ≤ k by omega, show 1 ≤ 2 * k by omega] at ih ⊢
            linarith
    have hdiv_half : (2 * m) / 2 = m := Nat.mul_div_right m (by omega)
    have hge_nat : (m - 1) * m * (2 * m - 1) ≤ 3 * #(debiasioJiang (2 * m)).edges := by
      have h1 := card_edges_debiasioJiang_ge (2 * m)
      rw [hdiv_half] at h1
      omega
    have hge_real : (((m - 1) * m * (2 * m - 1) : ℕ) : ℝ) / 3 ≤
        (#(debiasioJiang (2 * m)).edges : ℝ) := by
      calc (((m - 1) * m * (2 * m - 1) : ℕ) : ℝ) / 3
          ≤ ((3 * #(debiasioJiang (2 * m)).edges : ℕ) : ℝ) / 3 := by gcongr
        _ = (#(debiasioJiang (2 * m)).edges : ℝ) := by push_cast; ring
    exact hge_real.trans (Nat.cast_le.mpr hle_num)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rcases Metric.tendsto_atTop.mp (tendsto_singleTuranNumber_div_choose Z) ε hε with ⟨N_lim, hN_lim⟩
  let m : ℕ := max N_lim 2
  have hm2 : 2 ≤ m := le_max_right _ _
  have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm2
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have h3_le : 3 ≤ 2 * m := by omega
  have hchoose_eq : ((2 * m).choose 3 : ℝ) =
      (2 * (m : ℝ)) * (2 * (m : ℝ) - 1) * (2 * (m : ℝ) - 2) / 6 := by
    have hnat : (2 * m).choose 3 * 6 = (2 * m) * (2 * m - 1) * (2 * m - 2) := by
      have hdesc : (2 * m).descFactorial 3 = (2 * m - 2) * ((2 * m - 1) * (2 * m)) := by
        simp [Nat.descFactorial_succ]
      rw [Nat.descFactorial_eq_factorial_mul_choose] at hdesc
      have hfac3 : Nat.factorial 3 = 6 := by decide
      rw [hfac3] at hdesc
      calc (2 * m).choose 3 * 6
          = 6 * (2 * m).choose 3 := Nat.mul_comm _ _
        _ = (2 * m - 2) * ((2 * m - 1) * (2 * m)) := hdesc
        _ = (2 * m) * (2 * m - 1) * (2 * m - 2) := by ring
    have hcast : (((2 * m).choose 3 * 6 : ℕ) : ℝ) =
        (((2 * m) * (2 * m - 1) * (2 * m - 2) : ℕ) : ℝ) := congrArg Nat.cast hnat
    push_cast [Nat.cast_sub (show 1 ≤ 2 * m by omega), Nat.cast_sub (show 2 ≤ 2 * m by omega)]
      at hcast
    linarith
  have hchoose_pos : (0 : ℝ) < ((2 * m).choose 3 : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos h3_le)
  have hratio_eq :
      (((m - 1) * m * (2 * m - 1) : ℕ) : ℝ) / 3 / ((2 * m).choose 3 : ℝ) = (1 : ℝ) / 2 := by
    rw [hchoose_eq]
    have hnum_cast : (((m - 1) * m * (2 * m - 1) : ℕ) : ℝ) =
        ((m : ℝ) - 1) * (m : ℝ) * (2 * (m : ℝ) - 1) := by
      push_cast [Nat.cast_sub (show 1 ≤ m by omega), Nat.cast_sub (show 1 ≤ 2 * m by omega)]
      ring
    rw [hnum_cast]
    have h2m1_pos : (0 : ℝ) < 2 * (m : ℝ) - 1 := by linarith
    have h2m2_pos : (0 : ℝ) < 2 * (m : ℝ) - 2 := by linarith
    rw [div_div, div_eq_iff (by positivity)]
    ring
  have hdist := hN_lim (2 * m) (by have := le_max_left N_lim 2; omega)
  rw [Real.dist_eq, abs_sub_lt_iff] at hdist
  calc (1 : ℝ) / 2
      = (((m - 1) * m * (2 * m - 1) : ℕ) : ℝ) / 3 / ((2 * m).choose 3 : ℝ) := hratio_eq.symm
    _ ≤ (singleTuranNumber Z (2 * m) : ℝ) / ((2 * m).choose 3 : ℝ) := by
        gcongr
        exact hbound_m m hm2
    _ ≤ singleTuranDensity Z + ε := by linarith [hdist.1]

/-- **Part III (exact value $\alpha^{(3)} = 1/2$)**: $\alpha^{(3)} = 1/2$. -/
theorem alpha_three_eq_half : alpha (by omega : 1 ≤ 3) = 1 / 2 := by
  refine le_antisymm ?_ ?_
  · have h := alpha_le_div (by omega : 3 ≤ 3)
    norm_num at h
    exact h
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rcases singleTuranDensity_zycle_le_alpha_add (by omega : 3 ≤ 3) hε with ⟨M, hM, hM_le⟩
    have hhalf : (1 : ℝ) / 2 ≤ singleTuranDensity (zycle (by omega : 1 ≤ 3) hM) :=
      le_singleTuranDensity_zycle_three hM
    linarith

end DeBiasioJiang

end Papers.arxiv_2405_08239
