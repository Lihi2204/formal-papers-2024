module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Curticapean, Daniel Neuen, "Counting
   Small Induced Subgraphs: Hardness via Fourier Analysis", arXiv:2407.07051,
   https://arxiv.org/abs/2407.07051. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_07051.FineGrainedHardness
public import Papers.arxiv_2407_07051.InducedFree
public import Papers.arxiv_2407_07051.TreewidthDPAlg
public import Papers.arxiv_2407_07051.WeisfeilerLeman
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.Combinatorics.SimpleGraph.Chordal.Elimination

/-!
# Main Hardness Theorems & Corollaries: Sparse, Monotone & Symmetric (Introduction, Sections
4.1–4.3)

This module combines the alternating-enumerator degree lower bounds (Sections 4–5) with the
parameterized `#W[1]` / `Mod_p W[1]` hardness reductions (`ParamHardness`), the fine-grained `ETH`
/ `rETH` lower bounds (`FineGrainedHardness`), the unconditional sublinear lower bounds
(`SublinearIndSub`), and the treewidth edge bound `|E(H)| ≤ tw(H) · |V(H)|` to prove every
main hardness theorem and corollary of Curticapean and Neuen (`arXiv:2407.07051`):

* `card_edgeFinset_le_treewidth_mul`: folklore bound `|E(H)| ≤ tw(H) · k` via chordal completion.
* `cor_hardness_small`, `cor_hardness_small_mod`, `thm_intro_hardness_small`,
  `thm_intro_hardness_hereditary`: Corollaries 4.2–4.3 and Theorem 1.1
  (`thm:intro-hardness-small`, including non-meager hereditary graph properties).
* `cor_hardness_monotone`, `cor_hardness_monotone_mod`, `thm_intro_hardness_monotone`:
  Corollaries 4.5–4.6 and Theorem 1.2 (`thm:intro-hardness-monotone`).
* `cor_hardness_symmetric`, `thm_intro_hardness_symmetric`: Corollary 4.9 and Theorem 1.3
  (`thm:intro-hardness-symmetric`).
* `IsOmegaInf`, `cor_hardness_hw`, `counterexample_intro_hardness_hw_zero`,
  `thm_intro_hardness_hw`: Corollary 4.12 and Theorem 1.4 (`thm:intro-hardness-hw`), including the
  zero-invariant counterexample when `β_Φ = 0` and the sharp repair under `0 < β_Φ`.
* `IsInfOftenMonotoneSublinearImage`, `cor_hardness_monotone_small_image`: Corollary 4.15
  (`cor:hardness-monotone-small-image`).
* `cor_hardness_alleven`, `thm_intro_hardness_alleven`, `cor_hardness_alleven_small`:
  Corollary 5.2, Theorem 1.5 (`thm:intro-hardness-alleven-small`), and Corollary 5.6
  (`cor:hardness-alleven-small`).
* Unconditional non-degenerate joint-hypothesis non-vacuity witnesses (`nonvacuity_*`).
-/

public section

namespace Papers.arxiv_2407_07051

open Cslib.Complexity Turing.MultiTapeTM SimpleGraph Finset Cslib.BitString
open scoped BigOperators

/-! ### Section 1: Structural Treewidth, Density, and Non-Triviality Helpers -/

section Helpers

/-- **Folklore edge-density / treewidth bound (Introduction, Section 1)**: every `k`-vertex simple
graph `H` satisfies `|E(H)| ≤ tw(H) · k`. Proved directly from a chordal supergraph `G' ≥ H` of
clique number `≤ tw(H) + 1` and its perfect elimination ordering `σ`. -/
theorem card_edgeFinset_le_treewidth_mul {k : ℕ} (H : SimpleGraph (Fin k)) [DecidableRel H.Adj] :
    #H.edgeFinset ≤ H.treewidth * k := by
  classical
  obtain ⟨G', hle, hchord, hcliq⟩ :=
    SimpleGraph.treewidth_le_iff_exists_isChordal_supergraph.mp (le_refl H.treewidth)
  have htwG' : G'.HasTreewidthLe H.treewidth :=
    SimpleGraph.hasTreewidthLe_iff_exists_isChordal_supergraph.mpr ⟨G', le_rfl, hchord, hcliq⟩
  obtain ⟨σ, hpeo⟩ := SimpleGraph.isChordal_iff_exists_isPerfectElimination.mp hchord
  let n : ℕ := Fintype.card (Fin k)
  let S : Fin n → Finset (Fin n) := fun i =>
    Finset.univ.filter fun j => i < j ∧ G'.Adj (σ i) (σ j)
  have hScard (i : Fin n) : (S i).card ≤ H.treewidth := by
    let K : Finset (Fin k) := insert (σ i) ((S i).image σ)
    have hnotmem : σ i ∉ (S i).image σ := by
      rw [Finset.mem_image]
      rintro ⟨j, hj, hEq⟩
      have hji : j = i := σ.injective hEq
      have hlt : i < j := (Finset.mem_filter.mp hj).2.1
      rw [hji] at hlt
      exact lt_irrefl i hlt
    have hKcard : K.card = (S i).card + 1 := by
      rw [Finset.card_insert_of_notMem hnotmem, Finset.card_image_of_injective _ σ.injective]
    have hKcliq : G'.IsClique (K : Set (Fin k)) := by
      intro u hu v hv huv
      simp only [K, Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff,
        Set.mem_image, Finset.mem_coe] at hu hv
      rcases hu with rfl | ⟨j₁, hj₁, rfl⟩
      · rcases hv with rfl | ⟨j₂, hj₂, rfl⟩
        · exact (huv rfl).elim
        · exact (Finset.mem_filter.mp hj₂).2.2
      · rcases hv with rfl | ⟨j₂, hj₂, rfl⟩
        · exact ((Finset.mem_filter.mp hj₁).2.2).symm
        · have hj₁' := (Finset.mem_filter.mp hj₁).2
          have hj₂' := (Finset.mem_filter.mp hj₂).2
          have hne : j₁ ≠ j₂ := fun h => huv (congrArg σ h)
          exact (SimpleGraph.isPerfectElimination_iff.mp hpeo) hj₁'.1 hj₂'.1 hne hj₁'.2 hj₂'.2
    have hle1 : K.card ≤ H.treewidth + 1 := htwG'.card_le_of_isClique hKcliq
    omega
  let emb : Sym2 (Fin k) → Σ _ : Fin n, Fin n :=
    Sym2.lift ⟨fun u v => ⟨min (σ.symm u) (σ.symm v), max (σ.symm u) (σ.symm v)⟩,
      fun u v => by simp only [min_comm, max_comm]⟩
  have hedge_le : #H.edgeFinset ≤ (Finset.univ.sigma S).card := by
    refine Finset.card_le_card_of_injOn emb ?_ ?_
    · intro e he
      induction e using Sym2.ind with
      | _ u v =>
        have huv : G'.Adj u v := hle (SimpleGraph.mem_edgeFinset.mp he)
        have hne : σ.symm u ≠ σ.symm v := fun h => huv.ne (σ.symm.injective h)
        simp only [emb, Sym2.lift_mk, Finset.mem_coe, Finset.mem_sigma, Finset.mem_univ, true_and,
          S, Finset.mem_filter]
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · rw [min_eq_left hlt.le, max_eq_right hlt.le, σ.apply_symm_apply, σ.apply_symm_apply]
          exact ⟨hlt, huv⟩
        · rw [min_eq_right hgt.le, max_eq_left hgt.le, σ.apply_symm_apply, σ.apply_symm_apply]
          exact ⟨hgt, huv.symm⟩
    · intro e₁ _ e₂ _ hEq
      induction e₁ using Sym2.ind with
      | _ u₁ v₁ =>
        induction e₂ using Sym2.ind with
        | _ u₂ v₂ =>
          simp only [emb, Sym2.lift_mk, Sigma.mk.inj_iff, heq_eq_eq] at hEq
          rcases hEq with ⟨hmin, hmax⟩
          rcases le_total (σ.symm u₁) (σ.symm v₁) with h1 | h1 <;>
            rcases le_total (σ.symm u₂) (σ.symm v₂) with h2 | h2
          · rw [min_eq_left h1, min_eq_left h2] at hmin
            rw [max_eq_right h1, max_eq_right h2] at hmax
            rw [σ.symm.injective hmin, σ.symm.injective hmax]
          · rw [min_eq_left h1, min_eq_right h2] at hmin
            rw [max_eq_right h1, max_eq_left h2] at hmax
            rw [σ.symm.injective hmin, σ.symm.injective hmax, Sym2.eq_swap]
          · rw [min_eq_right h1, min_eq_left h2] at hmin
            rw [max_eq_left h1, max_eq_right h2] at hmax
            rw [σ.symm.injective hmin, σ.symm.injective hmax, Sym2.eq_swap]
          · rw [min_eq_right h1, min_eq_right h2] at hmin
            rw [max_eq_left h1, max_eq_left h2] at hmax
            rw [σ.symm.injective hmin, σ.symm.injective hmax]
  calc #H.edgeFinset ≤ (Finset.univ.sigma S).card := hedge_le
    _ = ∑ i : Fin n, (S i).card := Finset.card_sigma _ _
    _ ≤ ∑ _i : Fin n, H.treewidth := Finset.sum_le_sum fun i _ => hScard i
    _ = n * H.treewidth := by simp
    _ = H.treewidth * k := by simp [n, mul_comm]

/-- `f ∈ ω_inf(g)` (Section 4.4): there exists an unbounded sequence `n : ℕ → ℕ` such that
`f (n i) ∈ ω(g (n i))`, i.e., for every `C : ℚ`, eventually `C * |g (n i)| ≤ |f (n i)|`. -/
def IsOmegaInf (f g : ℕ → ℚ) : Prop :=
  ∃ n : ℕ → ℕ, (∀ B : ℕ, ∃ i₀ : ℕ, ∀ i ≥ i₀, B ≤ n i) ∧
    ∀ C : ℚ, ∃ i₀ : ℕ, ∀ i ≥ i₀, C * |g (n i)| ≤ |f (n i)|

theorem isOmegaInf_iff {f g : ℕ → ℚ} :
    IsOmegaInf f g ↔ ∃ n : ℕ → ℕ, (∀ B : ℕ, ∃ i₀ : ℕ, ∀ i ≥ i₀, B ≤ n i) ∧
      ∀ C : ℚ, ∃ i₀ : ℕ, ∀ i ≥ i₀, C * |g (n i)| ≤ |f (n i)| := by
  rfl

/-- A graph invariant `Φ : GraphInvariant ℚ` is *infinitely often monotone with sublinear image*
(Section 4.5) if for every `ε > 0`, there is some `k ≥ 1` such that `Φ^{(k)}` is monotone, not
`k`-trivial, and `ι_Φ(k) ≤ ε · k`. -/
def IsInfOftenMonotoneSublinearImage (Φ : GraphInvariant ℚ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ k : ℕ, 1 ≤ k ∧ Φ.IsMonotoneInvOn k ∧ ¬Φ.IsKTrivial k ∧
      (Φ.imageSizeSubOne k : ℝ) ≤ ε * (k : ℝ)

theorem isInfOftenMonotoneSublinearImage_iff {Φ : GraphInvariant ℚ} :
    IsInfOftenMonotoneSublinearImage Φ ↔
      ∀ ε : ℝ, 0 < ε →
        ∃ k : ℕ, 1 ≤ k ∧ Φ.IsMonotoneInvOn k ∧ ¬Φ.IsKTrivial k ∧
          (Φ.imageSizeSubOne k : ℝ) ≤ ε * (k : ℝ) := by
  rfl

/-- Every graph invariant is `k`-trivial for `k ≤ 1`. -/
private theorem isKTrivial_of_le_one {R : Type*} (Φ : GraphInvariant R) {k : ℕ} (hk : k ≤ 1) :
    Φ.IsKTrivial k := by
  rw [GraphInvariant.isKTrivial_iff]
  refine ⟨Φ.toFun k ⊥, fun G => ?_⟩
  have hG : G = ⊥ := by
    ext u v
    have huv : u = v := Fin.ext (by omega)
    subst huv
    simp
  rw [hG]

/-- Every non-`k`-trivial graph invariant satisfies `k ≥ 2` and admits a `k`-vertex graph `H` with
at least `1` edge and `Φ↓(H) ≠ 0`. -/
theorem exists_edge_pos_altEnum_of_not_isKTrivial {R : Type*} [CommRing R] {k : ℕ}
    {Φ : GraphInvariant R} (hnt : ¬Φ.IsKTrivial k) :
    2 ≤ k ∧ ∃ H : SimpleGraph (Fin k),
      1 ≤ (by classical exact #H.edgeFinset) ∧ Φ.altEnum H ≠ 0 := by
  classical
  have hk2 : 2 ≤ k := by
    by_contra hlt
    exact hnt (isKTrivial_of_le_one Φ (by omega))
  have hne : ∃ G : SimpleGraph (Fin k), Φ.toFun k G ≠ 0 := by
    by_contra! hall
    exact hnt (GraphInvariant.isKTrivial_iff.mpr ⟨0, hall⟩)
  have hdeg1 : 1 ≤ totalDegree (graphBoolFun Φ k) := by
    by_contra h0
    have hdeg0 : totalDegree (graphBoolFun Φ k) = 0 := by omega
    apply hnt
    rw [GraphInvariant.isKTrivial_iff]
    refine ⟨mobiusCoeff (graphBoolFun Φ k) ∅, fun G => ?_⟩
    let T : Finset (EdgeIdx k) := Finset.univ.filter fun e => bitsOfGraph G e = true
    have hT : boolIndicator T = bitsOfGraph G := by
      funext e
      rw [boolIndicator_apply]
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
      cases bitsOfGraph G e <;> rfl
    have hev : Φ.toFun k G = ∑ S ∈ T.powerset, mobiusCoeff (graphBoolFun Φ k) S := by
      rw [sum_powerset_mobiusCoeff, hT, graphBoolFun_apply, graphOfBits_bitsOfGraph]
    rw [hev, Finset.sum_eq_single ∅]
    · intro S _ hSne
      have hScard : 1 ≤ S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hSne)
      by_contra hmob
      have hle := card_le_totalDegree_of_mobiusCoeff_ne_zero hmob
      omega
    · intro h; exact (h (Finset.empty_mem_powerset T)).elim
  exact ⟨hk2, (totalDegree_graphBoolFun_ge_iff_of_ne_zero Φ hne).mp hdeg1⟩

/-- If `0 < Φ.avoidedHW k`, then `Φ` is not `k`-trivial. -/
theorem not_isKTrivial_of_avoidedHW_pos {R : Type*} [Zero R] {k : ℕ} {Φ : GraphInvariant R}
    (hpos : 0 < Φ.avoidedHW k) : ¬Φ.IsKTrivial k := by
  classical
  intro htriv
  obtain ⟨c, hc⟩ := GraphInvariant.isKTrivial_iff.mp htriv
  by_cases hc0 : c = 0
  · have hemp : Φ.hwSet k = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro w hw
      rcases GraphInvariant.mem_hwSet_iff.mp hw with ⟨G, hGne, _⟩
      exact hGne ((hc G).trans hc0)
    rw [GraphInvariant.avoidedHW_eq, hemp, Finset.card_empty, ite_eq_left rfl] at hpos
    exact Nat.lt_irrefl 0 hpos
  · have hsub : Finset.range (k.choose 2 + 1) ⊆ Φ.hwSet k := by
      intro w hw
      have hw_le : w ≤ k.choose 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hw)
      obtain ⟨S, _, hScard⟩ := Finset.exists_subset_card_eq
        (s := (Finset.univ : Finset (EdgeIdx k))) (n := w)
        (by rw [Finset.card_univ, card_edgeIdx]; exact hw_le)
      refine GraphInvariant.mem_hwSet_iff.mpr ⟨graphOfEdgeSet S, by rw [hc]; exact hc0, ?_⟩
      convert (card_edgeFinset_graphOfEdgeSet S).trans hScard
    have hcard_ge : k.choose 2 + 1 ≤ (Φ.hwSet k).card := by
      have := Finset.card_le_card hsub
      rwa [Finset.card_range] at this
    rw [GraphInvariant.avoidedHW_eq] at hpos
    split_ifs at hpos with h0
    · exact Nat.lt_irrefl 0 hpos
    · omega

/-- Monotonicity of `ComputableInTimeO` when `e₁ ≤ e₂` on `(n + 1)^e`. -/
theorem not_computableInTimeO_rpow_of_le {β : Type*} {f : Cslib.Complexity.Graph → β}
    {encOut : β ↪ List Bool} {e₁ e₂ : ℝ} (he : e₁ ≤ e₂)
    (hnot : ¬ ComputableInTimeO f encGraph encOut
      (fun G => (G.distinctVertices.length + 1 : ℝ) ^ e₂)) :
    ¬ ComputableInTimeO f encGraph encOut
      (fun G => (G.distinctVertices.length + 1 : ℝ) ^ e₁) := by
  intro hComp
  apply hnot
  refine hComp.mono 1 (fun G => ?_) (fun _ => by positivity)
  have h1 : (1 : ℝ) ≤ (G.distinctVertices.length : ℝ) + 1 := by
    exact_mod_cast Nat.succ_pos G.distinctVertices.length
  have hpow : ((G.distinctVertices.length : ℝ) + 1) ^ e₁ ≤
      ((G.distinctVertices.length : ℝ) + 1) ^ e₂ :=
    Real.rpow_le_rpow_of_exponent_le h1 he
  push_cast
  linarith

/-- Logarithmic conversion: for `0 < ε < 1`, setting `c = log(2 / (2 - ε)) / log 2 ∈ (0, 1)`, any
`m, d : ℕ` with `d ≤ c * m` satisfies `d ≤ m` and `(2 - ε)^m ≤ 2^(m - d)`. -/
private theorem two_sub_eps_pow_le_two_pow_sub {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧
      ∀ {m d : ℕ}, (d : ℝ) ≤ c * (m : ℝ) →
        d ≤ m ∧ (2 - ε) ^ m ≤ ((2 ^ (m - d) : ℕ) : ℝ) := by
  have h2e_pos : (0 : ℝ) < 2 - ε := by linarith
  have hratio_gt1 : (1 : ℝ) < 2 / (2 - ε) := by rw [one_lt_div h2e_pos]; linarith
  have hratio_lt2 : 2 / (2 - ε) < 2 := by rw [div_lt_iff₀ h2e_pos]; linarith
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlogr_pos : (0 : ℝ) < Real.log (2 / (2 - ε)) := Real.log_pos hratio_gt1
  have hlogr_lt : Real.log (2 / (2 - ε)) < Real.log 2 :=
    Real.log_lt_log (by positivity) hratio_lt2
  set c : ℝ := Real.log (2 / (2 - ε)) / Real.log 2
  have hc0 : 0 < c := div_pos hlogr_pos hlog2_pos
  have hc1 : c < 1 := (div_lt_one hlog2_pos).mpr hlogr_lt
  refine ⟨c, hc0, hc1, fun {m d} hdm => ?_⟩
  have hd_le_m : d ≤ m := by
    have : (d : ℝ) ≤ (m : ℝ) := hdm.trans (mul_le_of_le_one_left (Nat.cast_nonneg m) hc1.le)
    exact_mod_cast this
  refine ⟨hd_le_m, ?_⟩
  have hbase : 2 - ε = (2 : ℝ) ^ (1 - c) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hexp : Real.log 2 * (1 - c) = Real.log (2 - ε) := by
      dsimp only [c]
      have hne : Real.log 2 ≠ 0 := hlog2_pos.ne'
      rw [Real.log_div (by norm_num) h2e_pos.ne']
      field_simp [hne]
      ring
    rw [hexp, Real.exp_log h2e_pos]
  rw [hbase, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, Nat.cast_sub hd_le_m]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  linarith

/-- For `k ≥ 2`, `k^2 / 4 ≤ k.choose 2`. -/
theorem sq_div_four_le_choose_two {k : ℕ} (hk : 2 ≤ k) :
    (k : ℝ) ^ 2 / 4 ≤ (k.choose 2 : ℝ) := by
  have h2 : 2 * k.choose 2 = k * (k - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd
  have hnat : k * k ≤ 4 * k.choose 2 := by
    have : k ≤ 2 * (k - 1) := by omega
    calc k * k ≤ k * (2 * (k - 1)) := Nat.mul_le_mul_left k this
      _ = 2 * (k * (k - 1)) := by ring
      _ = 4 * k.choose 2 := by omega
  have hR : ((k * k : ℕ) : ℝ) ≤ ((4 * k.choose 2 : ℕ) : ℝ) := by exact_mod_cast hnat
  push_cast at hR
  linarith [show (k : ℝ) ^ 2 = (k : ℝ) * (k : ℝ) by ring]

/-- Unconditional `k = 1` non-vanishing helper when `1 ≤ (Φ.supp 1).card`. -/
private theorem toFun_bot_ne_zero_of_supp_pos_one {R : Type*} [Zero R] {Φ : GraphInvariant R}
    (hpos : 1 ≤ (Φ.supp 1).card) : Φ.toFun 1 ⊥ ≠ 0 := by
  classical
  obtain ⟨G, hG⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hpos)
  have hGbot : G = ⊥ := by
    ext u v
    have huv : u = v := Subsingleton.elim u v
    subst huv
    simp
  rw [← hGbot]
  exact GraphInvariant.mem_supp_iff.mp hG

/-- Non-`k`-triviality from strict support bounds `1 ≤ |supp_k(Φ)| < 2^(k.choose 2)`. -/
private theorem not_isKTrivial_of_supp_bounds {R : Type*} [Zero R] {k : ℕ} {Φ : GraphInvariant R}
    (hpos : 1 ≤ (Φ.supp k).card) (hlt : (Φ.supp k).card < 2 ^ (k.choose 2)) :
    ¬Φ.IsKTrivial k := by
  classical
  obtain ⟨G₁, hG₁⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hpos)
  have hG₁_ne : Φ.toFun k G₁ ≠ 0 := GraphInvariant.mem_supp_iff.mp hG₁
  have hcard_univ : (Finset.univ : Finset (SimpleGraph (Fin k))).card = 2 ^ (k.choose 2) := by
    rw [Finset.card_univ]
    have heq : Fintype.card (SimpleGraph (Fin k)) = Fintype.card (EdgeIdx k → Bool) :=
      Fintype.card_congr
        { toFun := fun G => bitsOfGraph G
          invFun := graphOfBits
          left_inv := fun G => graphOfBits_bitsOfGraph G
          right_inv := fun a => by convert bitsOfGraph_graphOfBits a }
    rw [heq, Fintype.card_fun, Fintype.card_bool, card_edgeIdx]
  have hne_univ : Φ.supp k ≠ Finset.univ := fun heq => by
    rw [heq, hcard_univ] at hlt
    exact lt_irrefl _ hlt
  have hssub : Φ.supp k ⊂ Finset.univ :=
    Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, hne_univ⟩
  obtain ⟨G₂, _, hG₂_not⟩ := Finset.exists_of_ssubset hssub
  have hG₂_zero : Φ.toFun k G₂ = 0 := by
    by_contra hne
    exact hG₂_not (GraphInvariant.mem_supp_iff.mpr hne)
  rw [GraphInvariant.not_isKTrivial_iff]
  exact ⟨G₁, G₂, by rw [hG₂_zero]; exact hG₁_ne⟩

/-- Balanced complete bipartite graph `K_{⌊k/2⌋, ⌈k/2⌉}` on `Fin k`: bipartite, has
`⌊k/2⌋ · ⌈k/2⌉` edges, and has treewidth at least `⌊k/2⌋`. -/
theorem exists_balanced_bipartite (k : ℕ) :
    ∃ B : SimpleGraph (Fin k),
      B.IsBipartite ∧
      (k / 2) * (k - k / 2) ≤ (by classical exact #B.edgeFinset) ∧
      k / 2 ≤ B.treewidth := by
  classical
  let a : ℕ := k / 2
  let b : ℕ := k - a
  have hab : a ≤ b := by dsimp [a, b]; omega
  have hsum : a + b = k := by dsimp [a, b]; omega
  let eVert : Fin a ⊕ Fin b ≃ Fin k := (finSumFinEquiv).trans (finCongr hsum)
  let B : SimpleGraph (Fin k) := (completeBipartiteGraph a b).map eVert.toEmbedding
  have hBiso : completeBipartiteGraph a b ≃g B := SimpleGraph.Iso.map eVert _
  have hB_bip : B.IsBipartite := by
    refine SimpleGraph.isBipartite_iff_exists_isBipartiteWith.mpr
      ⟨eVert '' Set.range Sum.inl, eVert '' Set.range Sum.inr, ?_, ?_⟩
    · rw [Set.disjoint_left]
      rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩ ⟨_, ⟨y, rfl⟩, hEq⟩
      exact Sum.inl_ne_inr (eVert.injective hEq).symm
    · rintro u v ⟨_, x, y, hxy, rfl, rfl⟩
      rcases x with x | x <;> rcases y with y | y <;> simp at hxy
      · exact Or.inl ⟨⟨Sum.inl x, ⟨x, rfl⟩, rfl⟩, ⟨Sum.inr y, ⟨y, rfl⟩, rfl⟩⟩
      · exact Or.inr ⟨⟨Sum.inr x, ⟨x, rfl⟩, rfl⟩, ⟨Sum.inl y, ⟨y, rfl⟩, rfl⟩⟩
  have hB_edges : a * b ≤ #B.edgeFinset := by
    have hsub : HasSubgraphCopy (completeBipartiteGraph a b) B :=
      hasSubgraphCopy_iff_exists_emb.mpr
        ⟨hBiso.toEquiv.toEmbedding, fun _ _ huv => hBiso.map_rel_iff.mpr huv⟩
    have := hsub.card_edgeFinset_le
    rwa [completeBipartiteGraph_card_edgeFinset] at this
  have hB_tw : a ≤ B.treewidth := by
    rw [← hBiso.treewidth_eq]
    exact treewidth_completeBipartiteGraph_ge hab
  exact ⟨B, hB_bip, by convert hB_edges, hB_tw⟩

/-- Small-`k` exponent bound: for `k < N₀` with `1 ≤ N₀`, `min δ₀ (1 / (2 * N₀)) * k ≤ 1 / 2`. -/
private theorem min_inv_two_mul_le_half {N₀ k : ℕ} (δ₀ : ℝ) (hN₀ : 1 ≤ N₀) (hkN : ¬N₀ ≤ k) :
    min δ₀ (1 / (2 * (N₀ : ℝ))) * (k : ℝ) ≤ 1 / 2 := by
  have hkR : (k : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast (show k ≤ N₀ by omega)
  have h1 : min δ₀ (1 / (2 * (N₀ : ℝ))) * (k : ℝ) ≤ (1 / (2 * (N₀ : ℝ))) * (N₀ : ℝ) :=
    mul_le_mul (min_le_right _ _) hkR (Nat.cast_nonneg k) (by positivity)
  have hNne : (N₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2 : (1 / (2 * (N₀ : ℝ))) * (N₀ : ℝ) = 1 / 2 := by field_simp [hNne]
  linarith

end Helpers

/-! ### Section 2: Moderately Sparse & Hereditary Invariants (Corollaries 4.2–4.3, Theorem 1.1) -/

section SparseAndHereditary

/-- **Corollary 4.2 (`cor:hardness-small`)**: For every `0 < ε < 1`:
1. Assuming `ETH`, there exist `N₀ ≥ 1` and `δ > 0` such that for all `k ≥ N₀` and every `k`-vertex
   graph invariant `Φ : GraphInvariant ℚ` with `1 ≤ |supp_k(Φ)| ≤ (2 - ε)^(k.choose 2)`, no
   deterministic multi-tape Turing machine computes `#IndSub(Φ → G)` in time `O((n + 1)^(δ · k))`.
2. For every computable `Φ : GraphInvariant ℚ` such that `1 ≤ |supp_k(Φ)| ≤ (2 - ε)^(k.choose 2)`
   holds for infinitely many `k`, `#ParIndSub(Φ)` is `#W[1]`-hard. -/
theorem cor_hardness_small {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (ETH → ∃ (N₀ : ℕ) (δ : ℝ), 1 ≤ N₀ ∧ 0 < δ ∧
      ∀ {k : ℕ}, N₀ ≤ k → ∀ (Φ : GraphInvariant ℚ), Φ.IsKVertex k →
        1 ≤ (Φ.supp k).card → ((Φ.supp k).card : ℝ) ≤ (2 - ε) ^ (k.choose 2) →
        ¬ ComputableInTimeO (fun G : Cslib.Complexity.Graph => Φ.indSubCount G.induced)
            encGraph encRat (fun G => (G.distinctVertices.length + 1 : ℝ) ^ (δ * k))) ∧
    (∀ (Φ : GraphInvariant ℚ), ComputableGraphInvariantRat Φ →
      (∀ K : ℕ, ∃ k ≥ K, 1 ≤ (Φ.supp k).card ∧ ((Φ.supp k).card : ℝ) ≤ (2 - ε) ^ (k.choose 2)) →
      SharpW1Hard (parIndSub Φ) (encPair encNat encGraph) encRat Prod.fst) := by
  obtain ⟨c, hc0, _, hpow_le⟩ := two_sub_eps_pow_le_two_pow_sub hε0 hε1
  constructor
  · intro hETH
    obtain ⟨α_ind, hα_pos, N_eth, _, hETH_hard⟩ := hardness_eth_rat hETH
    set N₀ : ℕ := max (max 2 N_eth) (⌈8 / c⌉₊ + 1)
    set δ : ℝ := α_ind * (c / 8)
    refine ⟨N₀, δ, le_trans (by omega) (le_trans (le_max_left 2 N_eth) (le_max_left _ _)),
      by positivity, fun {k} hk Φ hΦ hpos hle => ?_⟩
    have hk2 : 2 ≤ k := le_trans (le_max_left 2 N_eth) (le_trans (le_max_left _ _) hk)
    have hk_c : (8 : ℝ) / c ≤ (k : ℝ) := by
      have h1 : ⌈8 / c⌉₊ ≤ k := le_trans (by omega) (le_trans (le_max_right _ _) hk)
      exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
    have hck4 : (2 : ℝ) ≤ (c / 4) * (k : ℝ) := by
      have : (8 : ℝ) ≤ c * (k : ℝ) := by rwa [div_le_iff₀ hc0, mul_comm] at hk_c
      linarith
    set ℓ : ℕ := ⌊(c / 4) * (k : ℝ)⌋₊
    have hℓ_ge1 : 1 ≤ ℓ := by
      have : 2 ≤ ℓ := Nat.le_floor hck4
      omega
    have hℓ_ge_ck8 : (c / 8) * (k : ℝ) ≤ (ℓ : ℝ) := by
      have hfl := Nat.lt_floor_add_one ((c / 4) * (k : ℝ))
      linarith
    have hkl_le_cm : ((k * ℓ : ℕ) : ℝ) ≤ c * (k.choose 2 : ℝ) := by
      have hfl : (ℓ : ℝ) ≤ (c / 4) * (k : ℝ) := Nat.floor_le (by positivity)
      have hch := sq_div_four_le_choose_two hk2
      have hmul : (k : ℝ) * (ℓ : ℝ) ≤ c * ((k : ℝ) ^ 2 / 4) := by
        have := mul_le_mul_of_nonneg_left hfl (Nat.cast_nonneg k)
        linarith [show (k : ℝ) * ((c / 4) * (k : ℝ)) = c * ((k : ℝ) ^ 2 / 4) by ring]
      push_cast
      exact hmul.trans (mul_le_mul_of_nonneg_left hch hc0.le)
    obtain ⟨hkl_le, h2le⟩ := hpow_le hkl_le_cm
    have hsupp_nat : (Φ.supp k).card ≤ 2 ^ (k.choose 2 - k * ℓ) := by
      exact_mod_cast hle.trans h2le
    obtain ⟨H, hHcard, hHne⟩ := alternating_enumerator_small hkl_le Φ hpos hsupp_nat
    have hN_le : N_eth ≤ k * ℓ :=
      le_trans (le_trans (le_max_right 2 N_eth) (le_trans (le_max_left _ _) hk))
        (Nat.le_mul_of_pos_right k hℓ_ge1)
    have hnot := hETH_hard (by omega : 1 ≤ k) hℓ_ge1 hN_le Φ hΦ ⟨H, hHcard, hHne⟩
    refine not_computableInTimeO_rpow_of_le ?_ hnot
    have := mul_le_mul_of_nonneg_left hℓ_ge_ck8 hα_pos.le
    dsimp only [δ]
    linarith
  · intro Φ hΦ hinf
    have hex_tw (w : ℕ) : ∃ (k : ℕ) (H : SimpleGraph (Fin k)),
        w ≤ H.treewidth ∧ Φ.altEnum H ≠ 0 := by
      set K : ℕ := max 2 (⌈4 * ((w + 1 : ℕ) : ℝ) / c⌉₊ + 1)
      obtain ⟨k, hk, hpos, hle⟩ := hinf K
      have hk2 : 2 ≤ k := le_trans (le_max_left _ _) hk
      have hk_w : 4 * ((w + 1 : ℕ) : ℝ) / c ≤ (k : ℝ) := by
        have h1 : ⌈4 * ((w + 1 : ℕ) : ℝ) / c⌉₊ ≤ k :=
          le_trans (by omega) (le_trans (le_max_right _ _) hk)
        exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
      have hkw_le_cm : ((k * (w + 1) : ℕ) : ℝ) ≤ c * (k.choose 2 : ℝ) := by
        have h1 : 4 * ((w + 1 : ℕ) : ℝ) ≤ c * (k : ℝ) := by
          rw [div_le_iff₀ hc0] at hk_w
          linarith
        have hch := sq_div_four_le_choose_two hk2
        have hmul : (k : ℝ) * ((w + 1 : ℕ) : ℝ) ≤ c * ((k : ℝ) ^ 2 / 4) := by
          have := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg k)
          linarith
        push_cast at hmul ⊢
        exact hmul.trans (mul_le_mul_of_nonneg_left hch hc0.le)
      obtain ⟨hkw_le, h2le⟩ := hpow_le hkw_le_cm
      have hsupp_nat : (Φ.supp k).card ≤ 2 ^ (k.choose 2 - k * (w + 1)) := by
        exact_mod_cast hle.trans h2le
      obtain ⟨H, hHcard, hHne⟩ := alternating_enumerator_small hkw_le Φ hpos hsupp_nat
      classical
      have hedge_tw : #H.edgeFinset ≤ H.treewidth * k := card_edgeFinset_le_treewidth_mul H
      have htw : w ≤ H.treewidth := by nlinarith
      exact ⟨k, H, htw, hHne⟩
    let kSeq : ℕ → ℕ := fun t => (hex_tw t).choose
    let HSeq : ∀ t, SimpleGraph (Fin (kSeq t)) := fun t => (hex_tw t).choose_spec.choose
    exact hardness_w_rat hΦ HSeq
      (fun w => ⟨w, (hex_tw w).choose_spec.choose_spec.1⟩)
      (fun t => (hex_tw t).choose_spec.choose_spec.2)

/-- **Corollary 4.3 (`cor:hardness-small-mod`)**: Modular counting analogue of Corollary 4.2 over
`ZMod p` for every prime `p`, replacing `ETH` by `rETH` and `#W[1]` by `Mod_p W[1]`. -/
theorem cor_hardness_small_mod {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (rETH → ∃ (N₀ : ℕ) (δ : ℝ), 1 ≤ N₀ ∧ 0 < δ ∧
      ∀ {p : ℕ} [Fact p.Prime] {k : ℕ}, N₀ ≤ k → ∀ (Φ : GraphInvariant (ZMod p)), Φ.IsKVertex k →
        1 ≤ (Φ.supp k).card → ((Φ.supp k).card : ℝ) ≤ (2 - ε) ^ (k.choose 2) →
        ¬ ComputableInTimeO (fun G : Cslib.Complexity.Graph => Φ.indSubCount G.induced)
            encGraph (encZMod p) (fun G => (G.distinctVertices.length + 1 : ℝ) ^ (δ * k))) ∧
    (∀ {p : ℕ} [Fact p.Prime] (Φ : GraphInvariant (ZMod p)), ComputableGraphInvariantZMod p Φ →
      (∀ K : ℕ, ∃ k ≥ K, 1 ≤ (Φ.supp k).card ∧ ((Φ.supp k).card : ℝ) ≤ (2 - ε) ^ (k.choose 2)) →
      ModW1Hard p (parModIndSub p Φ) (encPair encNat encGraph) (encZMod p) Prod.fst) := by
  obtain ⟨c, hc0, _, hpow_le⟩ := two_sub_eps_pow_le_two_pow_sub hε0 hε1
  constructor
  · intro hRETH
    obtain ⟨α_ind, hα_pos, N_eth, _, hRETH_hard⟩ := hardness_eth_mod hRETH
    set N₀ : ℕ := max (max 2 N_eth) (⌈8 / c⌉₊ + 1)
    set δ : ℝ := α_ind * (c / 8)
    refine ⟨N₀, δ, le_trans (by omega) (le_trans (le_max_left 2 N_eth) (le_max_left _ _)),
      by positivity, fun {p} _ {k} hk Φ hΦ hpos hle => ?_⟩
    have hk2 : 2 ≤ k := le_trans (le_max_left 2 N_eth) (le_trans (le_max_left _ _) hk)
    have hk_c : (8 : ℝ) / c ≤ (k : ℝ) := by
      have h1 : ⌈8 / c⌉₊ ≤ k := le_trans (by omega) (le_trans (le_max_right _ _) hk)
      exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
    have hck4 : (2 : ℝ) ≤ (c / 4) * (k : ℝ) := by
      have : (8 : ℝ) ≤ c * (k : ℝ) := by rwa [div_le_iff₀ hc0, mul_comm] at hk_c
      linarith
    set ℓ : ℕ := ⌊(c / 4) * (k : ℝ)⌋₊
    have hℓ_ge1 : 1 ≤ ℓ := by
      have : 2 ≤ ℓ := Nat.le_floor hck4
      omega
    have hℓ_ge_ck8 : (c / 8) * (k : ℝ) ≤ (ℓ : ℝ) := by
      have hfl := Nat.lt_floor_add_one ((c / 4) * (k : ℝ))
      linarith
    have hkl_le_cm : ((k * ℓ : ℕ) : ℝ) ≤ c * (k.choose 2 : ℝ) := by
      have hfl : (ℓ : ℝ) ≤ (c / 4) * (k : ℝ) := Nat.floor_le (by positivity)
      have hch := sq_div_four_le_choose_two hk2
      have hmul : (k : ℝ) * (ℓ : ℝ) ≤ c * ((k : ℝ) ^ 2 / 4) := by
        have := mul_le_mul_of_nonneg_left hfl (Nat.cast_nonneg k)
        linarith [show (k : ℝ) * ((c / 4) * (k : ℝ)) = c * ((k : ℝ) ^ 2 / 4) by ring]
      push_cast
      exact hmul.trans (mul_le_mul_of_nonneg_left hch hc0.le)
    obtain ⟨hkl_le, h2le⟩ := hpow_le hkl_le_cm
    have hsupp_nat : (Φ.supp k).card ≤ 2 ^ (k.choose 2 - k * ℓ) := by
      exact_mod_cast hle.trans h2le
    obtain ⟨H, hHcard, hHne⟩ := alternating_enumerator_small hkl_le Φ hpos hsupp_nat
    have hN_le : N_eth ≤ k * ℓ :=
      le_trans (le_trans (le_max_right 2 N_eth) (le_trans (le_max_left _ _) hk))
        (Nat.le_mul_of_pos_right k hℓ_ge1)
    have hnot := hRETH_hard (by omega : 1 ≤ k) hℓ_ge1 hN_le Φ hΦ ⟨H, hHcard, hHne⟩
    refine not_computableInTimeO_rpow_of_le ?_ hnot
    have := mul_le_mul_of_nonneg_left hℓ_ge_ck8 hα_pos.le
    dsimp only [δ]
    linarith
  · intro p _ Φ hΦ hinf
    have hex_tw (w : ℕ) : ∃ (k : ℕ) (H : SimpleGraph (Fin k)),
        w ≤ H.treewidth ∧ Φ.altEnum H ≠ 0 := by
      set K : ℕ := max 2 (⌈4 * ((w + 1 : ℕ) : ℝ) / c⌉₊ + 1)
      obtain ⟨k, hk, hpos, hle⟩ := hinf K
      have hk2 : 2 ≤ k := le_trans (le_max_left _ _) hk
      have hk_w : 4 * ((w + 1 : ℕ) : ℝ) / c ≤ (k : ℝ) := by
        have h1 : ⌈4 * ((w + 1 : ℕ) : ℝ) / c⌉₊ ≤ k :=
          le_trans (by omega) (le_trans (le_max_right _ _) hk)
        exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
      have hkw_le_cm : ((k * (w + 1) : ℕ) : ℝ) ≤ c * (k.choose 2 : ℝ) := by
        have h1 : 4 * ((w + 1 : ℕ) : ℝ) ≤ c * (k : ℝ) := by
          rw [div_le_iff₀ hc0] at hk_w
          linarith
        have hch := sq_div_four_le_choose_two hk2
        have hmul : (k : ℝ) * ((w + 1 : ℕ) : ℝ) ≤ c * ((k : ℝ) ^ 2 / 4) := by
          have := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg k)
          linarith
        push_cast at hmul ⊢
        exact hmul.trans (mul_le_mul_of_nonneg_left hch hc0.le)
      obtain ⟨hkw_le, h2le⟩ := hpow_le hkw_le_cm
      have hsupp_nat : (Φ.supp k).card ≤ 2 ^ (k.choose 2 - k * (w + 1)) := by
        exact_mod_cast hle.trans h2le
      obtain ⟨H, hHcard, hHne⟩ := alternating_enumerator_small hkw_le Φ hpos hsupp_nat
      classical
      have hedge_tw : #H.edgeFinset ≤ H.treewidth * k := card_edgeFinset_le_treewidth_mul H
      have htw : w ≤ H.treewidth := by nlinarith
      exact ⟨k, H, htw, hHne⟩
    let kSeq : ℕ → ℕ := fun t => (hex_tw t).choose
    let HSeq : ∀ t, SimpleGraph (Fin (kSeq t)) := fun t => (hex_tw t).choose_spec.choose
    exact hardness_w_mod p hΦ HSeq
      (fun w => ⟨w, (hex_tw w).choose_spec.choose_spec.1⟩)
      (fun t => (hex_tw t).choose_spec.choose_spec.2)

/-- **Theorem 1.1 (`thm:intro-hardness-small`, sparse invariants over `ℚ` and `ZMod p`)**:
For every `0 < ε < 1`, both the `ETH`/`#W[1]` bounds over `ℚ` and the `rETH`/`Mod_p W[1]` bounds
over `ZMod p` hold for **every** `k ≥ 1`. -/
theorem thm_intro_hardness_small {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (ETH → ∃ δ : ℝ, 0 < δ ∧
      ∀ {k : ℕ}, 1 ≤ k → ∀ (Φ : GraphInvariant ℚ), Φ.IsKVertex k →
        1 ≤ (Φ.supp k).card → ((Φ.supp k).card : ℝ) ≤ (2 - ε) ^ (k.choose 2) →
        ¬ ComputableInTimeO (fun G : Cslib.Complexity.Graph => Φ.indSubCount G.induced)
            encGraph encRat (fun G => (G.distinctVertices.length + 1 : ℝ) ^ (δ * k))) ∧
    (∀ (Φ : GraphInvariant ℚ), ComputableGraphInvariantRat Φ →
      (∀ K : ℕ, ∃ k ≥ K, 1 ≤ (Φ.supp k).card ∧ ((Φ.supp k).card : ℝ) ≤ (2 - ε) ^ (k.choose 2)) →
      SharpW1Hard (parIndSub Φ) (encPair encNat encGraph) encRat Prod.fst) ∧
    (rETH → ∃ δ : ℝ, 0 < δ ∧
      ∀ {p : ℕ} [Fact p.Prime] {k : ℕ}, 1 ≤ k → ∀ (Φ : GraphInvariant (ZMod p)), Φ.IsKVertex k →
        1 ≤ (Φ.supp k).card → ((Φ.supp k).card : ℝ) ≤ (2 - ε) ^ (k.choose 2) →
        ¬ ComputableInTimeO (fun G : Cslib.Complexity.Graph => Φ.indSubCount G.induced)
            encGraph (encZMod p) (fun G => (G.distinctVertices.length + 1 : ℝ) ^ (δ * k))) ∧
    (∀ {p : ℕ} [Fact p.Prime] (Φ : GraphInvariant (ZMod p)), ComputableGraphInvariantZMod p Φ →
      (∀ K : ℕ, ∃ k ≥ K, 1 ≤ (Φ.supp k).card ∧ ((Φ.supp k).card : ℝ) ≤ (2 - ε) ^ (k.choose 2)) →
      ModW1Hard p (parModIndSub p Φ) (encPair encNat encGraph) (encZMod p) Prod.fst) := by
  obtain ⟨hQ_eth, hQ_w⟩ := cor_hardness_small hε0 hε1
  obtain ⟨hZ_reth, hZ_w⟩ := cor_hardness_small_mod hε0 hε1
  refine ⟨fun hETH => ?_, hQ_w, fun hRETH => ?_, hZ_w⟩
  · obtain ⟨N₀, δ₀, hN₀, hδ₀, hhard⟩ := hQ_eth hETH
    set δ : ℝ := min δ₀ (1 / (2 * (N₀ : ℝ)))
    have hδ_pos : 0 < δ := lt_min hδ₀ (by positivity)
    refine ⟨δ, hδ_pos, fun {k} hk Φ hΦ hpos hle => ?_⟩
    by_cases hkN : N₀ ≤ k
    · exact not_computableInTimeO_rpow_of_le
        (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg k))
        (hhard hkN Φ hΦ hpos hle)
    · have hδk_le : δ * (k : ℝ) ≤ 1 / 2 := min_inv_two_mul_le_half δ₀ hN₀ hkN
      by_cases hk1 : k = 1
      · subst hk1
        exact indSub_not_sublinear_k1_rat hΦ (toFun_bot_ne_zero_of_supp_pos_one hpos) hδk_le
      · have hch_pos : 1 ≤ k.choose 2 := by
          have : (2 : ℕ).choose 2 ≤ k.choose 2 := Nat.choose_le_choose 2 (by omega)
          exact le_trans (by decide : 1 ≤ (2 : ℕ).choose 2) this
        have hltR : ((Φ.supp k).card : ℝ) < ((2 ^ (k.choose 2) : ℕ) : ℝ) := by
          refine lt_of_le_of_lt hle ?_
          rw [Nat.cast_pow, Nat.cast_ofNat]
          exact pow_lt_pow_left₀ (by linarith) (by linarith) (by omega)
        have hlt : (Φ.supp k).card < 2 ^ (k.choose 2) := by exact_mod_cast hltR
        obtain ⟨_, hex⟩ := exists_edge_pos_altEnum_of_not_isKTrivial
          (not_isKTrivial_of_supp_bounds hpos hlt)
        exact indSub_not_sublinear_rat hΦ hex hδk_le
  · obtain ⟨N₀, δ₀, hN₀, hδ₀, hhard⟩ := hZ_reth hRETH
    set δ : ℝ := min δ₀ (1 / (2 * (N₀ : ℝ)))
    have hδ_pos : 0 < δ := lt_min hδ₀ (by positivity)
    refine ⟨δ, hδ_pos, fun {p} _ {k} hk Φ hΦ hpos hle => ?_⟩
    by_cases hkN : N₀ ≤ k
    · exact not_computableInTimeO_rpow_of_le
        (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg k))
        (hhard hkN Φ hΦ hpos hle)
    · have hδk_le : δ * (k : ℝ) ≤ 1 / 2 := min_inv_two_mul_le_half δ₀ hN₀ hkN
      by_cases hk1 : k = 1
      · subst hk1
        exact modIndSub_not_sublinear_k1 hΦ (toFun_bot_ne_zero_of_supp_pos_one hpos) hδk_le
      · have hch_pos : 1 ≤ k.choose 2 := by
          have : (2 : ℕ).choose 2 ≤ k.choose 2 := Nat.choose_le_choose 2 (by omega)
          exact le_trans (by decide : 1 ≤ (2 : ℕ).choose 2) this
        have hltR : ((Φ.supp k).card : ℝ) < ((2 ^ (k.choose 2) : ℕ) : ℝ) := by
          refine lt_of_le_of_lt hle ?_
          rw [Nat.cast_pow, Nat.cast_ofNat]
          exact pow_lt_pow_left₀ (by linarith) (by linarith) (by omega)
        have hlt : (Φ.supp k).card < 2 ^ (k.choose 2) := by exact_mod_cast hltR
        obtain ⟨_, hex⟩ := exists_edge_pos_altEnum_of_not_isKTrivial
          (not_isKTrivial_of_supp_bounds hpos hlt)
        exact modIndSub_not_sublinear hΦ hex hδk_le

/-- **Theorem 1.1 (`thm:intro-hardness-small`, hereditary graph properties)**:
For every computable hereditary graph property `Φ` that is not meager:
1. `#ParIndSub(Φ)` is `#W[1]`-hard (over `ℚ`); and
2. For every prime `p`, `#_p ParIndSub(Φ)` is `Mod_p W[1]`-hard (over `ZMod p`). -/
theorem thm_intro_hardness_hereditary :
    (∀ (Φ : GraphInvariant ℚ), Φ.IsHereditary → ¬Φ.IsMeager →
      ComputableGraphInvariantRat Φ →
      SharpW1Hard (parIndSub Φ) (encPair encNat encGraph) encRat Prod.fst) ∧
    (∀ {p : ℕ} [Fact p.Prime] (Φ : GraphInvariant (ZMod p)), Φ.IsHereditary → ¬Φ.IsMeager →
      ComputableGraphInvariantZMod p Φ →
      ModW1Hard p (parModIndSub p Φ) (encPair encNat encGraph) (encZMod p) Prod.fst) := by
  have hex_zero {R : Type} [Zero R] [One R] [NeZero (1 : R)] {Φ : GraphInvariant R}
      (hher : Φ.IsHereditary) (hnm : ¬Φ.IsMeager) :
      ∃ (b : ℕ) (F : SimpleGraph (Fin b)), Φ.toFun b F = 0 := by
    rw [GraphInvariant.isMeager_iff] at hnm
    push Not at hnm
    obtain ⟨b, _, hnt⟩ := hnm 0
    obtain ⟨G₁, G₂, hne⟩ := GraphInvariant.not_isKTrivial_iff.mp hnt
    have hprop := (GraphInvariant.isHereditary_iff.mp hher).1
    rcases (GraphInvariant.isGraphProperty_iff.mp hprop) b G₁ with h1 | h1
    · exact ⟨b, G₁, h1⟩
    · rcases (GraphInvariant.isGraphProperty_iff.mp hprop) b G₂ with h2 | h2
      · exact ⟨b, G₂, h2⟩
      · exact (hne (h1.trans h2.symm)).elim
  constructor
  · intro Φ hher hnm hcomp
    obtain ⟨b, F, hF0⟩ := hex_zero hher hnm
    obtain ⟨ε, k₀, hε0, hε1, _, hbound⟩ := hereditary_supp_le_pow hher hF0
    refine (cor_hardness_small hε0 hε1).2 Φ hcomp fun K => ?_
    rw [GraphInvariant.isMeager_iff] at hnm
    push Not at hnm
    obtain ⟨k, hk, hnt⟩ := hnm (max K k₀)
    have hpos : 1 ≤ (Φ.supp k).card := by
      classical
      obtain ⟨G₁, G₂, hne⟩ := GraphInvariant.not_isKTrivial_iff.mp hnt
      by_cases h1 : Φ.toFun k G₁ = 0
      · have h2 : Φ.toFun k G₂ ≠ 0 := fun h => hne (h1.trans h.symm)
        exact Finset.card_pos.mpr ⟨G₂, GraphInvariant.mem_supp_iff.mpr h2⟩
      · exact Finset.card_pos.mpr ⟨G₁, GraphInvariant.mem_supp_iff.mpr h1⟩
    exact ⟨k, le_trans (le_max_left _ _) hk, hpos, hbound k (le_trans (le_max_right _ _) hk)⟩
  · intro p _ Φ hher hnm hcomp
    obtain ⟨b, F, hF0⟩ := hex_zero hher hnm
    obtain ⟨ε, k₀, hε0, hε1, _, hbound⟩ := hereditary_supp_le_pow hher hF0
    refine (cor_hardness_small_mod hε0 hε1).2 Φ hcomp fun K => ?_
    rw [GraphInvariant.isMeager_iff] at hnm
    push Not at hnm
    obtain ⟨k, hk, hnt⟩ := hnm (max K k₀)
    have hpos : 1 ≤ (Φ.supp k).card := by
      classical
      obtain ⟨G₁, G₂, hne⟩ := GraphInvariant.not_isKTrivial_iff.mp hnt
      by_cases h1 : Φ.toFun k G₁ = 0
      · have h2 : Φ.toFun k G₂ ≠ 0 := fun h => hne (h1.trans h.symm)
        exact Finset.card_pos.mpr ⟨G₂, GraphInvariant.mem_supp_iff.mpr h2⟩
      · exact Finset.card_pos.mpr ⟨G₁, GraphInvariant.mem_supp_iff.mpr h1⟩
    exact ⟨k, le_trans (le_max_left _ _) hk, hpos, hbound k (le_trans (le_max_right _ _) hk)⟩

end SparseAndHereditary

/-! ### Section 3: Edge-Monotone Properties (Corollaries 4.5–4.6, Theorem 1.2) -/

section MonotoneHardness

/-- **Corollary 4.5 (`cor:hardness-monotone`)**:
1. Assuming `ETH`, there exist `N₀ ≥ 1` and `δ > 0` such that for every `k ≥ N₀` and every
   `k`-vertex graph property `Φ : GraphInvariant ℚ` that is monotone and not `k`-trivial, no
   deterministic TM computes `#IndSub(Φ → G)` in time `O((n + 1)^(δ · k))`.
2. For every computable graph property `Φ : GraphInvariant ℚ` that is monotone on `k`-vertex graphs
   and not `k`-trivial for infinitely many `k`, `#ParIndSub(Φ)` is `#W[1]`-hard. -/
theorem cor_hardness_monotone :
    (ETH → ∃ (N₀ : ℕ) (δ : ℝ), 1 ≤ N₀ ∧ 0 < δ ∧
      ∀ {k : ℕ}, N₀ ≤ k → ∀ (Φ : GraphInvariant ℚ), Φ.IsKVertex k → Φ.IsGraphProperty →
        Φ.IsMonotonePropOn k → ¬Φ.IsKTrivial k →
        ¬ ComputableInTimeO (fun G : Cslib.Complexity.Graph => Φ.indSubCount G.induced)
            encGraph encRat (fun G => (G.distinctVertices.length + 1 : ℝ) ^ (δ * k))) ∧
    (∀ (Φ : GraphInvariant ℚ), Φ.IsGraphProperty → ComputableGraphInvariantRat Φ →
      (∀ K : ℕ, ∃ k ≥ K, Φ.IsMonotonePropOn k ∧ ¬Φ.IsKTrivial k) →
      SharpW1Hard (parIndSub Φ) (encPair encNat encGraph) encRat Prod.fst) := by
  constructor
  · intro hETH
    obtain ⟨α_ind, hα_pos, N_eth, _, hETH_hard⟩ := hardness_eth_rat hETH
    set N₀ : ℕ := max 32 N_eth
    set δ : ℝ := α_ind / 64
    refine ⟨N₀, δ, le_trans (by decide : 1 ≤ 32) (le_max_left _ _), by positivity,
      fun {k} hk Φ hΦ hprop hmono hnt => ?_⟩
    have hk32 : 32 ≤ k := le_trans (le_max_left _ _) hk
    obtain ⟨H, m, hm_gt, hHne, hHsub⟩ :=
      alternating_enumerator_monotone_charZero (by omega : 1 ≤ k) Φ hprop hmono hnt
    classical
    have hHedges : m * m ≤ #H.edgeFinset := by
      have := hHsub.card_edgeFinset_le
      rwa [completeBipartiteGraph_card_edgeFinset] at this
    set ℓ : ℕ := k / 32
    have hℓ_ge1 : 1 ≤ ℓ := by dsimp only [ℓ]; omega
    have hkl_le_mm : k * ℓ ≤ m * m := by
      have h4m : k < 4 * m := by
        have h1 : (k : ℝ) < 4 * (m : ℝ) := by linarith
        exact_mod_cast h1
      have h16 : k * k ≤ 16 * (m * m) := by nlinarith
      have h32 : 32 * ℓ ≤ k := by dsimp only [ℓ]; omega
      nlinarith
    have hN_le : N_eth ≤ k * ℓ :=
      le_trans (le_trans (le_max_right 32 N_eth) hk) (Nat.le_mul_of_pos_right k hℓ_ge1)
    have hnot := hETH_hard (by omega : 1 ≤ k) hℓ_ge1 hN_le Φ hΦ ⟨H, hkl_le_mm.trans hHedges, hHne⟩
    refine not_computableInTimeO_rpow_of_le ?_ hnot
    have hk64 : (k : ℝ) ≤ 64 * (ℓ : ℝ) := by
      have : k ≤ 64 * ℓ := by dsimp only [ℓ]; omega
      exact_mod_cast this
    dsimp only [δ]
    nlinarith
  · intro Φ hprop hcomp hinf
    have hex_tw (w : ℕ) : ∃ (k : ℕ) (H : SimpleGraph (Fin k)),
        w ≤ H.treewidth ∧ Φ.altEnum H ≠ 0 := by
      obtain ⟨k, hk, hmono, hnt⟩ := hinf (4 * w + 1)
      obtain ⟨H, ℓ, hℓ_gt, hHne, hHsub⟩ :=
        alternating_enumerator_monotone_charZero (by omega : 1 ≤ k) Φ hprop hmono hnt
      obtain ⟨f, hf⟩ := hasSubgraphCopy_iff_exists_emb.mp hHsub
      have hminor : IsMinor (completeBipartiteGraph ℓ ℓ) H :=
        IsMinor.of_injective_of_adj f.injective fun u v huv => hf u v huv
      have htw_le : ℓ ≤ H.treewidth :=
        (treewidth_completeBipartiteGraph_ge le_rfl).trans hminor.treewidth_le
      have hw_le_ℓ : w ≤ ℓ := by
        have h1 : (w : ℝ) < (ℓ : ℝ) := by
          have hkR : ((4 * w + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          push_cast at hkR; linarith
        exact_mod_cast h1.le
      exact ⟨k, H, hw_le_ℓ.trans htw_le, hHne⟩
    let kSeq : ℕ → ℕ := fun t => (hex_tw t).choose
    let HSeq : ∀ t, SimpleGraph (Fin (kSeq t)) := fun t => (hex_tw t).choose_spec.choose
    exact hardness_w_rat hcomp HSeq
      (fun w => ⟨w, (hex_tw w).choose_spec.choose_spec.1⟩)
      (fun t => (hex_tw t).choose_spec.choose_spec.2)

/-- **Corollary 4.6 (`cor:hardness-monotone-mod`)**: For every fixed prime `p`:
1. Assuming `rETH`, there exist `N₀ ≥ 1` and `δ > 0` such that for every `k ≥ N₀` and every
   `k`-vertex graph property `Φ : GraphInvariant (ZMod p)` that is monotone and not `k`-trivial, no
   deterministic TM computes `#_p IndSub(Φ → G)` in time `O((n + 1)^(δ · k))`.
2. For every computable graph property `Φ : GraphInvariant (ZMod p)` that is monotone on `k`-vertex
   graphs and not `k`-trivial for infinitely many `k`, `#_p ParIndSub(Φ)` is `Mod_p W[1]`-hard. -/
theorem cor_hardness_monotone_mod (p : ℕ) [Fact p.Prime] :
    (rETH → ∃ (N₀ : ℕ) (δ : ℝ), 1 ≤ N₀ ∧ 0 < δ ∧
      ∀ {k : ℕ}, N₀ ≤ k → ∀ (Φ : GraphInvariant (ZMod p)), Φ.IsKVertex k → Φ.IsGraphProperty →
        Φ.IsMonotonePropOn k → ¬Φ.IsKTrivial k →
        ¬ ComputableInTimeO (fun G : Cslib.Complexity.Graph => Φ.indSubCount G.induced)
            encGraph (encZMod p) (fun G => (G.distinctVertices.length + 1 : ℝ) ^ (δ * k))) ∧
    (∀ (Φ : GraphInvariant (ZMod p)), Φ.IsGraphProperty → ComputableGraphInvariantZMod p Φ →
      (∀ K : ℕ, ∃ k ≥ K, Φ.IsMonotonePropOn k ∧ ¬Φ.IsKTrivial k) →
      ModW1Hard p (parModIndSub p Φ) (encPair encNat encGraph) (encZMod p) Prod.fst) := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hp4_pos : 1 ≤ p ^ 4 := Nat.one_le_pow _ _ hp_pos
  constructor
  · intro hRETH
    obtain ⟨α_ind, hα_pos, N_eth, _, hRETH_hard⟩ := hardness_eth_mod hRETH
    set N₀ : ℕ := max (2 * p ^ 4) N_eth
    set δ : ℝ := α_ind / (4 * ((p ^ 4 : ℕ) : ℝ))
    have hp4R : (0 : ℝ) < ((p ^ 4 : ℕ) : ℝ) := Nat.cast_pos.mpr hp4_pos
    refine ⟨N₀, δ, le_trans (by omega) (le_max_left _ _), by positivity,
      fun {k} hk Φ hΦ hprop hmono hnt => ?_⟩
    have hkp4 : 2 * p ^ 4 ≤ k := le_trans (le_max_left _ _) hk
    obtain ⟨H, m, hm_gt, hHne, hHsub⟩ :=
      alternating_enumerator_monotone (p := p) (by omega : 1 ≤ k) Φ hprop hmono hnt
    classical
    have hHedges : m * m ≤ #H.edgeFinset := by
      have := hHsub.card_edgeFinset_le
      rwa [completeBipartiteGraph_card_edgeFinset] at this
    set ℓ : ℕ := k / (2 * p ^ 4)
    have hℓ_ge1 : 1 ≤ ℓ := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have hkl_le_mm : k * ℓ ≤ m * m := by
      have hpm : k < p ^ 2 * m := by
        have h1 : (k : ℝ) < (p : ℝ) ^ 2 * (m : ℝ) := by
          have hp2 : (0 : ℝ) < (p : ℝ) ^ 2 := by positivity
          have := (div_lt_iff₀ hp2).mp hm_gt
          linarith
        exact_mod_cast h1
      have hk2_le : k * k ≤ p ^ 4 * (m * m) := by
        have h1 : k * k ≤ (p ^ 2 * m) * (p ^ 2 * m) := Nat.mul_le_mul hpm.le hpm.le
        have h2 : (p ^ 2 * m) * (p ^ 2 * m) = p ^ 4 * (m * m) := by ring
        omega
      have h2p4ℓ : 2 * p ^ 4 * ℓ ≤ k :=
        calc 2 * p ^ 4 * ℓ = ℓ * (2 * p ^ 4) := Nat.mul_comm _ _
          _ ≤ k := Nat.div_mul_le_self k (2 * p ^ 4)
      have hmul : p ^ 4 * (k * ℓ) ≤ p ^ 4 * (m * m) := by nlinarith
      exact Nat.le_of_mul_le_mul_left hmul hp4_pos
    have hN_le : N_eth ≤ k * ℓ :=
      le_trans (le_trans (le_max_right _ _) hk) (Nat.le_mul_of_pos_right k hℓ_ge1)
    have hnot := hRETH_hard (by omega : 1 ≤ k) hℓ_ge1 hN_le Φ hΦ ⟨H, hkl_le_mm.trans hHedges, hHne⟩
    refine not_computableInTimeO_rpow_of_le ?_ hnot
    have hk4 : (k : ℝ) ≤ 4 * ((p ^ 4 : ℕ) : ℝ) * (ℓ : ℝ) := by
      have hdiv : k < (ℓ + 1) * (2 * p ^ 4) :=
        (Nat.div_lt_iff_lt_mul (by omega)).mp (Nat.lt_succ_self ℓ)
      have hnat : k ≤ 4 * p ^ 4 * ℓ := by nlinarith
      exact_mod_cast hnat
    have hmul := mul_le_mul_of_nonneg_left hk4 (by positivity : 0 ≤ α_ind / (4 * ((p ^ 4 : ℕ) : ℝ)))
    have hsimp : α_ind / (4 * ((p ^ 4 : ℕ) : ℝ)) * (4 * ((p ^ 4 : ℕ) : ℝ) * (ℓ : ℝ)) =
        α_ind * (ℓ : ℝ) := by field_simp [hp4R.ne']
    dsimp only [δ]
    linarith
  · intro Φ hprop hcomp hinf
    have hex_tw (w : ℕ) : ∃ (k : ℕ) (H : SimpleGraph (Fin k)),
        w ≤ H.treewidth ∧ Φ.altEnum H ≠ 0 := by
      obtain ⟨k, hk, hmono, hnt⟩ := hinf (p ^ 2 * w + 1)
      obtain ⟨H, ℓ, hℓ_gt, hHne, hHsub⟩ :=
        alternating_enumerator_monotone (p := p) (by omega : 1 ≤ k) Φ hprop hmono hnt
      obtain ⟨f, hf⟩ := hasSubgraphCopy_iff_exists_emb.mp hHsub
      have hminor : IsMinor (completeBipartiteGraph ℓ ℓ) H :=
        IsMinor.of_injective_of_adj f.injective fun u v huv => hf u v huv
      have htw_le : ℓ ≤ H.treewidth :=
        (treewidth_completeBipartiteGraph_ge le_rfl).trans hminor.treewidth_le
      have hw_le_ℓ : w ≤ ℓ := by
        have hp2 : (0 : ℝ) < (p : ℝ) ^ 2 := by positivity
        have h1 : (k : ℝ) < (p : ℝ) ^ 2 * (ℓ : ℝ) := by
          have := (div_lt_iff₀ hp2).mp hℓ_gt; linarith
        have hnat : k < p ^ 2 * ℓ := by exact_mod_cast h1
        have hp2_pos : 0 < p ^ 2 := by positivity
        nlinarith
      exact ⟨k, H, hw_le_ℓ.trans htw_le, hHne⟩
    let kSeq : ℕ → ℕ := fun t => (hex_tw t).choose
    let HSeq : ∀ t, SimpleGraph (Fin (kSeq t)) := fun t => (hex_tw t).choose_spec.choose
    exact hardness_w_mod p hcomp HSeq
      (fun w => ⟨w, (hex_tw w).choose_spec.choose_spec.1⟩)
      (fun t => (hex_tw t).choose_spec.choose_spec.2)

/-- **Theorem 1.2 (`thm:intro-hardness-monotone`)**: All-`k` (`k ≥ 1`) fine-grained and
parameterized hardness for edge-monotone graph properties over `ℚ` (`ETH` / `#W[1]`) and over
`ZMod p` for every fixed prime `p` (`rETH` / `Mod_p W[1]`). -/
theorem thm_intro_hardness_monotone :
    (ETH → ∃ δ : ℝ, 0 < δ ∧
      ∀ {k : ℕ}, 1 ≤ k → ∀ (Φ : GraphInvariant ℚ), Φ.IsKVertex k → Φ.IsGraphProperty →
        Φ.IsMonotonePropOn k → ¬Φ.IsKTrivial k →
        ¬ ComputableInTimeO (fun G : Cslib.Complexity.Graph => Φ.indSubCount G.induced)
            encGraph encRat (fun G => (G.distinctVertices.length + 1 : ℝ) ^ (δ * k))) ∧
    (∀ (Φ : GraphInvariant ℚ), Φ.IsGraphProperty → ComputableGraphInvariantRat Φ →
      (∀ K : ℕ, ∃ k ≥ K, Φ.IsMonotonePropOn k ∧ ¬Φ.IsKTrivial k) →
      SharpW1Hard (parIndSub Φ) (encPair encNat encGraph) encRat Prod.fst) ∧
    (∀ (p : ℕ) [Fact p.Prime],
      (rETH → ∃ δ : ℝ, 0 < δ ∧
        ∀ {k : ℕ}, 1 ≤ k → ∀ (Φ : GraphInvariant (ZMod p)), Φ.IsKVertex k → Φ.IsGraphProperty →
          Φ.IsMonotonePropOn k → ¬Φ.IsKTrivial k →
          ¬ ComputableInTimeO (fun G : Cslib.Complexity.Graph => Φ.indSubCount G.induced)
              encGraph (encZMod p) (fun G => (G.distinctVertices.length + 1 : ℝ) ^ (δ * k))) ∧
      (∀ (Φ : GraphInvariant (ZMod p)), Φ.IsGraphProperty → ComputableGraphInvariantZMod p Φ →
        (∀ K : ℕ, ∃ k ≥ K, Φ.IsMonotonePropOn k ∧ ¬Φ.IsKTrivial k) →
        ModW1Hard p (parModIndSub p Φ) (encPair encNat encGraph) (encZMod p) Prod.fst)) := by
  obtain ⟨hQ_eth, hQ_w⟩ := cor_hardness_monotone
  refine ⟨fun hETH => ?_, hQ_w, fun p _ => ?_⟩
  · obtain ⟨N₀, δ₀, hN₀, hδ₀, hhard⟩ := hQ_eth hETH
    set δ : ℝ := min δ₀ (1 / (2 * (N₀ : ℝ)))
    refine ⟨δ, lt_min hδ₀ (by positivity), fun {k} _ Φ hΦ hprop hmono hnt => ?_⟩
    by_cases hkN : N₀ ≤ k
    · exact not_computableInTimeO_rpow_of_le
        (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg k))
        (hhard hkN Φ hΦ hprop hmono hnt)
    · have hδk_le : δ * (k : ℝ) ≤ 1 / 2 := min_inv_two_mul_le_half δ₀ hN₀ hkN
      exact indSub_not_sublinear_rat hΦ (exists_edge_pos_altEnum_of_not_isKTrivial hnt).2 hδk_le
  · obtain ⟨hZ_reth, hZ_w⟩ := cor_hardness_monotone_mod p
    refine ⟨fun hRETH => ?_, hZ_w⟩
    obtain ⟨N₀, δ₀, hN₀, hδ₀, hhard⟩ := hZ_reth hRETH
    set δ : ℝ := min δ₀ (1 / (2 * (N₀ : ℝ)))
    refine ⟨δ, lt_min hδ₀ (by positivity), fun {k} _ Φ hΦ hprop hmono hnt => ?_⟩
    by_cases hkN : N₀ ≤ k
    · exact not_computableInTimeO_rpow_of_le
        (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg k))
        (hhard hkN Φ hΦ hprop hmono hnt)
    · have hδk_le : δ * (k : ℝ) ≤ 1 / 2 := min_inv_two_mul_le_half δ₀ hN₀ hkN
      exact modIndSub_not_sublinear hΦ (exists_edge_pos_altEnum_of_not_isKTrivial hnt).2 hδk_le

end MonotoneHardness

/-! ### Section 4: Fully Symmetric Properties (Corollary 4.9, Theorem 1.3) -/

section SymmetricHardness

/-- **Corollary 4.9 (`cor:hardness-symmetric`)**:
1. Assuming `ETH`, there exist `N₀ ≥ 1` and `δ > 0` such that for every `k ≥ N₀` and every
   `k`-vertex graph property `Φ : GraphInvariant ℚ` that is fully symmetric and not `k`-trivial, no
   deterministic TM computes `#IndSub(Φ → G)` in time `O((n + 1)^(δ · k))`.
2. For every computable graph property `Φ : GraphInvariant ℚ` that is fully symmetric on `k`-vertex
   graphs and not `k`-trivial for infinitely many `k`, `#ParIndSub(Φ)` is `#W[1]`-hard. -/
theorem cor_hardness_symmetric :
    (ETH → ∃ (N₀ : ℕ) (δ : ℝ), 1 ≤ N₀ ∧ 0 < δ ∧
      ∀ {k : ℕ}, N₀ ≤ k → ∀ (Φ : GraphInvariant ℚ), Φ.IsKVertex k → Φ.IsGraphProperty →
        Φ.IsFullySymmetricOn k → ¬Φ.IsKTrivial k →
        ¬ ComputableInTimeO (fun G : Cslib.Complexity.Graph => Φ.indSubCount G.induced)
            encGraph encRat (fun G => (G.distinctVertices.length + 1 : ℝ) ^ (δ * k))) ∧
    (∀ (Φ : GraphInvariant ℚ), Φ.IsGraphProperty → ComputableGraphInvariantRat Φ →
      (∀ K : ℕ, ∃ k ≥ K, Φ.IsFullySymmetricOn k ∧ ¬Φ.IsKTrivial k) →
      SharpW1Hard (parIndSub Φ) (encPair encNat encGraph) encRat Prod.fst) := by
  constructor
  · intro hETH
    obtain ⟨α_ind, hα_pos, N_eth, _, hETH_hard⟩ := hardness_eth_rat hETH
    set N₀ : ℕ := max 16 N_eth
    set δ : ℝ := α_ind / 32
    refine ⟨N₀, δ, le_trans (by decide : 1 ≤ 16) (le_max_left _ _), by positivity,
      fun {k} hk Φ hΦ hprop hsym hnt => ?_⟩
    have hk16 : 16 ≤ k := le_trans (le_max_left _ _) hk
    obtain ⟨H, m, hm_ge, hHne, hHsub⟩ :=
      alternating_enumerator_symmetric_bertrand (by omega : 2 ≤ k) Φ hprop hsym hnt
    classical
    have hHedges : m.choose 2 ≤ #H.edgeFinset := by
      have := hHsub.card_edgeFinset_le
      simpa [Fintype.card_fin] using
        (SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := Fin m)).symm.trans_le this
    set ℓ : ℕ := k / 16
    have hℓ_ge1 : 1 ≤ ℓ := by dsimp only [ℓ]; omega
    have hkl_le_ch : k * ℓ ≤ m.choose 2 := by
      have h2m : k ≤ 2 * m := by
        have h1 : (k : ℝ) ≤ 2 * (m : ℝ) := by linarith
        exact_mod_cast h1
      have hm2 : 2 ≤ m := by omega
      have h2ch : 2 * m.choose 2 = m * (m - 1) := by
        rw [Nat.choose_two_right]
        exact Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd
      have hm_sub : m ≤ 2 * (m - 1) := by omega
      have h4ch : m * m ≤ 4 * m.choose 2 := by nlinarith
      have h16ch : k * k ≤ 16 * m.choose 2 := by nlinarith
      have h16ℓ : 16 * ℓ ≤ k := by dsimp only [ℓ]; omega
      nlinarith
    have hN_le : N_eth ≤ k * ℓ :=
      le_trans (le_trans (le_max_right 16 N_eth) hk) (Nat.le_mul_of_pos_right k hℓ_ge1)
    have hnot := hETH_hard (by omega : 1 ≤ k) hℓ_ge1 hN_le Φ hΦ ⟨H, hkl_le_ch.trans hHedges, hHne⟩
    refine not_computableInTimeO_rpow_of_le ?_ hnot
    have hk32 : (k : ℝ) ≤ 32 * (ℓ : ℝ) := by
      have : k ≤ 32 * ℓ := by dsimp only [ℓ]; omega
      exact_mod_cast this
    dsimp only [δ]
    nlinarith
  · intro Φ hprop hcomp hinf
    have hex_tw (w : ℕ) : ∃ (k : ℕ) (H : SimpleGraph (Fin k)),
        w ≤ H.treewidth ∧ Φ.altEnum H ≠ 0 := by
      obtain ⟨k, hk, hsym, hnt⟩ := hinf (2 * (w + 1))
      obtain ⟨H, m, hm_ge, hHne, hHsub⟩ :=
        alternating_enumerator_symmetric_bertrand (by omega : 2 ≤ k) Φ hprop hsym hnt
      obtain ⟨f, hf⟩ := hasSubgraphCopy_iff_exists_emb.mp hHsub
      have hminor : IsMinor (completeGraph (Fin m)) H :=
        IsMinor.of_injective_of_adj f.injective fun u v huv => hf u v huv
      have htw_le : m - 1 ≤ H.treewidth := by
        have := hminor.treewidth_le
        rwa [SimpleGraph.treewidth_completeGraph_fin] at this
      have hm_ge_w1 : w + 1 ≤ m := by
        have h1 : ((w + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by
          have hkR : ((2 * (w + 1) : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          push_cast at hkR ⊢; linarith
        exact_mod_cast h1
      exact ⟨k, H, (by omega : w ≤ m - 1).trans htw_le, hHne⟩
    let kSeq : ℕ → ℕ := fun t => (hex_tw t).choose
    let HSeq : ∀ t, SimpleGraph (Fin (kSeq t)) := fun t => (hex_tw t).choose_spec.choose
    exact hardness_w_rat hcomp HSeq
      (fun w => ⟨w, (hex_tw w).choose_spec.choose_spec.1⟩)
      (fun t => (hex_tw t).choose_spec.choose_spec.2)

/-- **Theorem 1.3 (`thm:intro-hardness-symmetric`)**: All-`k` (`k ≥ 1`) fine-grained (`ETH`) and
parameterized (`#W[1]`) hardness for fully symmetric graph properties. -/
theorem thm_intro_hardness_symmetric :
    (ETH → ∃ δ : ℝ, 0 < δ ∧
      ∀ {k : ℕ}, 1 ≤ k → ∀ (Φ : GraphInvariant ℚ), Φ.IsKVertex k → Φ.IsGraphProperty →
        Φ.IsFullySymmetricOn k → ¬Φ.IsKTrivial k →
        ¬ ComputableInTimeO (fun G : Cslib.Complexity.Graph => Φ.indSubCount G.induced)
            encGraph encRat (fun G => (G.distinctVertices.length + 1 : ℝ) ^ (δ * k))) ∧
    (∀ (Φ : GraphInvariant ℚ), Φ.IsGraphProperty → ComputableGraphInvariantRat Φ →
      (∀ K : ℕ, ∃ k ≥ K, Φ.IsFullySymmetricOn k ∧ ¬Φ.IsKTrivial k) →
      SharpW1Hard (parIndSub Φ) (encPair encNat encGraph) encRat Prod.fst) := by
  obtain ⟨hQ_eth, hQ_w⟩ := cor_hardness_symmetric
  refine ⟨fun hETH => ?_, hQ_w⟩
  obtain ⟨N₀, δ₀, hN₀, hδ₀, hhard⟩ := hQ_eth hETH
  set δ : ℝ := min δ₀ (1 / (2 * (N₀ : ℝ)))
  refine ⟨δ, lt_min hδ₀ (by positivity), fun {k} _ Φ hΦ hprop hsym hnt => ?_⟩
  by_cases hkN : N₀ ≤ k
  · exact not_computableInTimeO_rpow_of_le
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg k))
      (hhard hkN Φ hΦ hprop hsym hnt)
  · have hδk_le : δ * (k : ℝ) ≤ 1 / 2 := min_inv_two_mul_le_half δ₀ hN₀ hkN
    exact indSub_not_sublinear_rat hΦ (exists_edge_pos_altEnum_of_not_isKTrivial hnt).2 hδk_le

end SymmetricHardness


end Papers.arxiv_2407_07051
