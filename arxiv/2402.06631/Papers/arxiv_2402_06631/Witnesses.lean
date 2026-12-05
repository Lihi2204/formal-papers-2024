module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akshay S. Rane, Mandar Thatte, "Zabreiko's
   Lemma with Bicomplex and hyperbolic scalars and its applications", arXiv:2402.06631,
   https://arxiv.org/abs/2402.06631v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Normed.Bicomplex.Module
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Papers.arxiv_2402_06631.Applications

import Papers.arxiv_2402_06631.Zabreiko

/-!
# Infinite-Dimensional Intended-Domain and Completeness-Sharpness Witnesses

This module constructs concrete infinite-dimensional witnesses verifying:

1. **Completeness sharpness (`exists_incomplete_discontinuous_countably_subadditive`)**: the
   finitely supported $\mathbb{BC}$-submodule inside
   $\ell^1(\mathbb{N}, \mathbb{C}) \oplus_{e_+, e_-} \ell^2(\mathbb{N}, \mathbb{C})$ is an
   incomplete hyperbolic normed $\mathbb{BC}$-module carrying a countably subadditive hyperbolic
   seminorm that is discontinuous, showing that completeness is essential in Zabreiko's lemma.
2. **Joint intended-domain witness (`TwistedLp1Lp2`, `joint_witness_twistedLp1Lp2`)**: the complete
   infinite-dimensional hyperbolic normed $\mathbb{BC}$-module
   `TwistedLp1Lp2 = TwistedDirectSum (lp (fun _ : ℕ ↦ ℂ) 1) (lp (fun _ : ℕ ↦ ℂ) 2)` jointly
   satisfies the hypotheses and conclusions of the Closed Graph Theorem, both Uniform Boundedness
   Principles, and the Open Mapping Theorem via the unilateral left shift `twistedLeftShift` and
   the infinite coordinate-evaluation family `twistedCoordMap` / `twistedCoordSeminorms`.

## Main declarations

* `Papers.arxiv_2402_06631.exists_incomplete_discontinuous_countably_subadditive`
* `Papers.arxiv_2402_06631.TwistedLp1Lp2`,
  `Papers.arxiv_2402_06631.nontrivial_twistedLp1Lp2`,
  `Papers.arxiv_2402_06631.infiniteDimensional_twistedLp1Lp2`
* `Papers.arxiv_2402_06631.twistedLeftShift`,
  `Papers.arxiv_2402_06631.twistedLeftShift_ne_zero`,
  `Papers.arxiv_2402_06631.not_injective_twistedLeftShift`,
  `Papers.arxiv_2402_06631.surjective_twistedLeftShift`,
  `Papers.arxiv_2402_06631.isClosedBicomplexLinearMap_twistedLeftShift`
* `Papers.arxiv_2402_06631.twistedCoordMap`,
  `Papers.arxiv_2402_06631.injective_twistedCoordMap`,
  `Papers.arxiv_2402_06631.continuous_twistedCoordMap`,
  `Papers.arxiv_2402_06631.twistedCoordSeminorms`,
  `Papers.arxiv_2402_06631.infinite_twistedCoordSeminorms`,
  `Papers.arxiv_2402_06631.joint_witness_twistedLp1Lp2`

## Source correspondence

* Completeness sharpness for Section 3 (`zabreiko_lemma`) and joint non-vacuity for Section 4
  (`closed_graph_theorem`, `uniform_boundedness_seminorms`, `uniform_boundedness_operators`,
  `open_mapping_theorem`) in `main.tex` (`arXiv:2402.06631v1`).

## Formalization Notes

* None.
-/

public section

noncomputable section

namespace Papers.arxiv_2402_06631

open PaperLib
open Filter Topology HyperbolicNormedModule
open scoped SplitComplexOrder ENNReal

/-! ### 1. Twisted sequence module `TwistedLp1Lp2` and completeness sharpness -/

/-- The infinite-dimensional complete hyperbolic normed $\mathbb{BC}$-module
$\ell^1(\mathbb{N}, \mathbb{C}) \oplus_{e_+, e_-} \ell^2(\mathbb{N}, \mathbb{C})$, whose two
idempotent factors carry non-isomorphic Banach spaces. -/
abbrev TwistedLp1Lp2 : Type :=
  TwistedDirectSum (lp (fun _ : ℕ ↦ ℂ) 1) (lp (fun _ : ℕ ↦ ℂ) 2)

private def finitelySupportedSeqSubmodule : Submodule (Bicomplex ℝ) TwistedLp1Lp2 where
  carrier := {x : TwistedLp1Lp2 | ∃ N : ℕ, ∀ n ≥ N, x.fst n = 0 ∧ x.snd n = 0}
  zero_mem' := ⟨0, fun _ _ ↦ ⟨rfl, rfl⟩⟩
  add_mem' := by
    rintro x y ⟨N₁, h₁⟩ ⟨N₂, h₂⟩
    refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    obtain ⟨hx₁, hx₂⟩ := h₁ n ((le_max_left _ _).trans hn)
    obtain ⟨hy₁, hy₂⟩ := h₂ n ((le_max_right _ _).trans hn)
    exact ⟨by simp [hx₁, hy₁], by simp [hx₂, hy₂]⟩
  smul_mem' := by
    rintro μ x ⟨N, hN⟩
    refine ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨hx₁, hx₂⟩ := hN n hn
    exact ⟨by simp [hx₁], by simp [hx₂]⟩

private def weightedSeqSum (f : ℕ → ℂ) : ℝ :=
  ∑' n : ℕ, ((n : ℝ) + 1) * ‖f n‖

private lemma weightedSeqSum_eq_sum {f : ℕ → ℂ} {N : ℕ} (hf : ∀ n ≥ N, f n = 0) :
    weightedSeqSum f = ∑ n ∈ Finset.range N, ((n : ℝ) + 1) * ‖f n‖ := by
  change (∑' n : ℕ, ((n : ℝ) + 1) * ‖f n‖) = _
  refine tsum_eq_sum fun n hn ↦ ?_
  rw [Finset.mem_range, not_lt] at hn
  simp [hf n hn]

private lemma weightedSeqSum_smul (c : ℂ) {f : ℕ → ℂ} {N : ℕ} (hf : ∀ n ≥ N, f n = 0) :
    weightedSeqSum (fun n ↦ c * f n) = ‖c‖ * weightedSeqSum f := by
  have hcf : ∀ n ≥ N, c * f n = 0 := fun n hn ↦ by simp [hf n hn]
  rw [weightedSeqSum_eq_sum hcf, weightedSeqSum_eq_sum hf, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [norm_mul]
  ring

private lemma weightedSeqSum_add_le {f g : ℕ → ℂ} {N : ℕ}
    (hf : ∀ n ≥ N, f n = 0) (hg : ∀ n ≥ N, g n = 0) :
    weightedSeqSum (fun n ↦ f n + g n) ≤ weightedSeqSum f + weightedSeqSum g := by
  have hfg : ∀ n ≥ N, f n + g n = 0 := fun n hn ↦ by simp [hf n hn, hg n hn]
  rw [weightedSeqSum_eq_sum hfg, weightedSeqSum_eq_sum hf, weightedSeqSum_eq_sum hg,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  have htri : ((n : ℝ) + 1) * ‖f n + g n‖ ≤ ((n : ℝ) + 1) * (‖f n‖ + ‖g n‖) :=
    mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
  linarith

private lemma single_range_sum_le_weightedSeqSum (f : ℕ → ℂ) {M : ℕ}
    (hf : ∀ n ≥ M, f n = 0) (N : ℕ) :
    ∑ n ∈ Finset.range N, ((n : ℝ) + 1) * ‖f n‖ ≤ weightedSeqSum f := by
  have hf_max : ∀ n ≥ max N M, f n = 0 := fun n hn ↦ hf n ((le_max_right _ _).trans hn)
  rw [weightedSeqSum_eq_sum hf_max]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_max_left N M))
    fun n _ _ ↦ by positivity

private def weightedSeqSeminorm : HyperbolicSeminorm finitelySupportedSeqSubmodule :=
  HyperbolicSeminorm.of
    (fun x ↦ weightedSeqSum (fun n ↦ x.1.fst n) • SplitComplex.ePlus +
      weightedSeqSum (fun n ↦ x.1.snd n) • SplitComplex.eMinus)
    (fun μ x ↦ by
      obtain ⟨N, hN⟩ := x.2
      have h1 := weightedSeqSum_smul μ.peircePlus (fun n hn ↦ (hN n hn).1)
      have h2 := weightedSeqSum_smul μ.peirceMinus (fun n hn ↦ (hN n hn).2)
      refine SplitComplex.ext_idempotent ?_ ?_
      · simpa using h1
      · simpa using h2)
    (fun x y ↦ by
      obtain ⟨N₁, h₁⟩ := x.2
      obtain ⟨N₂, h₂⟩ := y.2
      let N := max N₁ N₂
      have hx₁ : ∀ n ≥ N, x.1.fst n = 0 := fun n hn ↦ (h₁ n ((le_max_left _ _).trans hn)).1
      have hy₁ : ∀ n ≥ N, y.1.fst n = 0 := fun n hn ↦ (h₂ n ((le_max_right _ _).trans hn)).1
      have hx₂ : ∀ n ≥ N, x.1.snd n = 0 := fun n hn ↦ (h₁ n ((le_max_left _ _).trans hn)).2
      have hy₂ : ∀ n ≥ N, y.1.snd n = 0 := fun n hn ↦ (h₂ n ((le_max_right _ _).trans hn)).2
      rw [SplitComplex.le_def]
      exact ⟨by simpa using weightedSeqSum_add_le hx₁ hy₁,
        by simpa using weightedSeqSum_add_le hx₂ hy₂⟩)

private lemma continuous_eval_fst (n : ℕ) :
    Continuous (fun x : TwistedLp1Lp2 ↦ x.fst n) := by
  refine LipschitzWith.continuous (K := (⟨√2, by positivity⟩ : NNReal))
    (LipschitzWith.of_dist_le_mul fun x y ↦ ?_)
  change dist (x.fst n) (y.fst n) ≤ √2 * dist x y
  rw [dist_eq_norm, dist_eq_norm]
  have h1 : ‖x.fst n - y.fst n‖ ≤ ‖(x - y).fst‖ := by
    simpa [TwistedDirectSum.fst_sub] using lp.norm_apply_le_norm one_ne_zero (x.fst - y.fst) n
  exact h1.trans ((le_max_left _ _).trans (TwistedDirectSum.max_le_sqrt_two_mul_norm (x - y)))

private lemma continuous_eval_snd (n : ℕ) :
    Continuous (fun x : TwistedLp1Lp2 ↦ x.snd n) := by
  refine LipschitzWith.continuous (K := (⟨√2, by positivity⟩ : NNReal))
    (LipschitzWith.of_dist_le_mul fun x y ↦ ?_)
  change dist (x.snd n) (y.snd n) ≤ √2 * dist x y
  rw [dist_eq_norm, dist_eq_norm]
  have h2 : ‖x.snd n - y.snd n‖ ≤ ‖(x - y).snd‖ := by
    simpa [TwistedDirectSum.snd_sub] using lp.norm_apply_le_norm two_ne_zero (x.snd - y.snd) n
  exact h2.trans ((le_max_right _ _).trans (TwistedDirectSum.max_le_sqrt_two_mul_norm (x - y)))

private lemma not_completeSpace_finitelySupportedSeqSubmodule :
    ¬ CompleteSpace finitelySupportedSeqSubmodule := by
  intro hcomp
  have hiso : IsComplete (finitelySupportedSeqSubmodule : Set TwistedLp1Lp2) :=
    completeSpace_coe_iff_isComplete.mp hcomp
  have hclosed : IsClosed (finitelySupportedSeqSubmodule : Set TwistedLp1Lp2) := hiso.isClosed
  let e : ℕ → TwistedLp1Lp2 := fun k ↦
    ⟨lp.single 1 k (((2 : ℝ)⁻¹ ^ (k + 1) : ℝ) : ℂ), 0⟩
  have he_mem : ∀ k : ℕ, e k ∈ finitelySupportedSeqSubmodule := by
    intro k
    refine ⟨k + 1, fun n hn ↦ ⟨?_, rfl⟩⟩
    exact lp.single_apply_ne 1 k _ (by omega)
  have he_norm_sum : Summable (fun k : ℕ ↦ ‖e k‖) := by
    have hgeom : Summable (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ (k + 1)) :=
      (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (by norm_num) (by norm_num))
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hgeom
    refine (TwistedDirectSum.norm_le_max (e k)).trans_eq ?_
    dsimp only [e]
    rw [lp.norm_single zero_lt_one, norm_zero, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), max_eq_left (by positivity)]
  have he_sum : Summable e := he_norm_sum.of_norm
  let w : TwistedLp1Lp2 := ∑' k, e k
  have hw_mem : w ∈ finitelySupportedSeqSubmodule := by
    refine hclosed.mem_of_tendsto he_sum.hasSum.tendsto_sum_nat
      (Eventually.of_forall fun N ↦ ?_)
    exact Submodule.sum_mem finitelySupportedSeqSubmodule fun k _ ↦ he_mem k
  obtain ⟨N, hN⟩ := hw_mem
  have hw_eval : Tendsto (fun M : ℕ ↦ (∑ k ∈ Finset.range M, e k).fst N) atTop (𝓝 (w.fst N)) :=
    (continuous_eval_fst N).continuousAt.tendsto.comp he_sum.hasSum.tendsto_sum_nat
  have hsum_fst : ∀ K : ℕ, (∑ k ∈ Finset.range K, e k).fst = ∑ k ∈ Finset.range K, (e k).fst := by
    intro K
    induction K with
    | zero => rfl
    | succ m ihm =>
      rw [Finset.sum_range_succ, TwistedDirectSum.fst_add, ihm, Finset.sum_range_succ]
  have hconst : ∀ᶠ M : ℕ in atTop,
      (∑ k ∈ Finset.range M, e k).fst N = (((2 : ℝ)⁻¹ ^ (N + 1) : ℝ) : ℂ) := by
    refine eventually_atTop.mpr ⟨N + 1, fun M hM ↦ ?_⟩
    rw [hsum_fst M, lp.coeFn_sum, Finset.sum_apply, Finset.sum_eq_single N]
    · simp [e]
    · intro k _ hkN
      exact lp.single_apply_ne 1 k _ hkN.symm
    · intro hnot
      exact absurd (Finset.mem_range.mpr hM) hnot
  have hwN_eq : w.fst N = (((2 : ℝ)⁻¹ ^ (N + 1) : ℝ) : ℂ) :=
    tendsto_nhds_unique hw_eval (tendsto_const_nhds.congr' (hconst.mono fun _ h ↦ h.symm))
  have hwN_zero : w.fst N = 0 := (hN N le_rfl).1
  rw [hwN_zero] at hwN_eq
  have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (N + 1) := by positivity
  exact hpos.ne' (Complex.ofReal_eq_zero.mp hwN_eq.symm)

private lemma weightedSeqSum_countable_subadditive
    {v : ℕ → ℕ → ℂ} {g : ℕ → ℂ} {N : ℕ} (hg : ∀ n ≥ N, g n = 0)
    (h_hasSum_coord : ∀ n : ℕ, HasSum (fun k ↦ v k n) (g n))
    (h_fin_v : ∀ k : ℕ, ∃ M : ℕ, ∀ n ≥ M, v k n = 0)
    (h_sum_w : Summable (fun k ↦ weightedSeqSum (v k))) :
    weightedSeqSum g ≤ ∑' k, weightedSeqSum (v k) := by
  rw [weightedSeqSum_eq_sum hg]
  have hterm_summable : ∀ n : ℕ, Summable (fun k ↦ ((n : ℝ) + 1) * ‖v k n‖) := by
    intro n
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) h_sum_w
    obtain ⟨M, hM⟩ := h_fin_v k
    have h1 := single_range_sum_le_weightedSeqSum (v k) hM (n + 1)
    have hmem : n ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_self n)
    exact (Finset.single_le_sum (fun m _ ↦ by positivity) hmem).trans h1
  have hcoord_le : ∀ n : ℕ, ((n : ℝ) + 1) * ‖g n‖ ≤ ∑' k, ((n : ℝ) + 1) * ‖v k n‖ := by
    intro n
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hnorm_sum : Summable (fun k ↦ ‖v k n‖) := by
      simpa [inv_mul_cancel_left₀ hn_pos.ne'] using (hterm_summable n).mul_left ((n : ℝ) + 1)⁻¹
    have hgn : ‖g n‖ ≤ ∑' k, ‖v k n‖ := by
      rw [← (h_hasSum_coord n).tsum_eq]
      exact norm_tsum_le_tsum_norm hnorm_sum
    calc
      ((n : ℝ) + 1) * ‖g n‖ ≤ ((n : ℝ) + 1) * ∑' k, ‖v k n‖ :=
        mul_le_mul_of_nonneg_left hgn hn_pos.le
      _ = ∑' k, ((n : ℝ) + 1) * ‖v k n‖ := (tsum_mul_left).symm
  calc
    ∑ n ∈ Finset.range N, ((n : ℝ) + 1) * ‖g n‖
        ≤ ∑ n ∈ Finset.range N, ∑' k, ((n : ℝ) + 1) * ‖v k n‖ :=
      Finset.sum_le_sum fun n _ ↦ hcoord_le n
    _ = ∑' k, ∑ n ∈ Finset.range N, ((n : ℝ) + 1) * ‖v k n‖ :=
      (Summable.tsum_finsetSum fun n _ ↦ hterm_summable n).symm
    _ ≤ ∑' k, weightedSeqSum (v k) := by
      have hdom : ∀ k : ℕ, ∑ n ∈ Finset.range N, ((n : ℝ) + 1) * ‖v k n‖ ≤ weightedSeqSum (v k) :=
        fun k ↦
          let ⟨M, hM⟩ := h_fin_v k
          single_range_sum_le_weightedSeqSum (v k) hM N
      exact Summable.tsum_le_tsum hdom
        (Summable.of_nonneg_of_le (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) hdom h_sum_w)
        h_sum_w

private lemma weightedSeqSeminorm_countable_subadditive
    (u : ℕ → finitelySupportedSeqSubmodule) (s : finitelySupportedSeqSubmodule)
    (hs : HasSum u s) (hsum : Summable (fun k ↦ weightedSeqSeminorm (u k))) :
    weightedSeqSeminorm s ≤ ∑' k, weightedSeqSeminorm (u k) := by
  obtain ⟨N, hN⟩ := s.2
  have hs_amb : HasSum (fun k ↦ (u k : TwistedLp1Lp2)) (s : TwistedLp1Lp2) :=
    hs.map finitelySupportedSeqSubmodule.subtype continuous_subtype_val
  have hfst_coord : ∀ n : ℕ, HasSum (fun k ↦ (u k).1.fst n) (s.1.fst n) := by
    intro n
    let ev₁ : TwistedLp1Lp2 →+ ℂ :=
      { toFun x := x.fst n
        map_zero' := rfl
        map_add' _ _ := rfl }
    exact hs_amb.map ev₁ (continuous_eval_fst n)
  have hsnd_coord : ∀ n : ℕ, HasSum (fun k ↦ (u k).1.snd n) (s.1.snd n) := by
    intro n
    let ev₂ : TwistedLp1Lp2 →+ ℂ :=
      { toFun x := x.snd n
        map_zero' := rfl
        map_add' _ _ := rfl }
    exact hs_amb.map ev₂ (continuous_eval_snd n)
  obtain ⟨hsum₁, hsum₂⟩ := SplitComplex.summable_iff_idemp.mp hsum
  have hw₁ : Summable (fun k ↦ weightedSeqSum (fun n ↦ (u k).1.fst n)) := by
    simpa [weightedSeqSeminorm] using hsum₁
  have hw₂ : Summable (fun k ↦ weightedSeqSum (fun n ↦ (u k).1.snd n)) := by
    simpa [weightedSeqSeminorm] using hsum₂
  rw [SplitComplex.le_def, SplitComplex.idempPlus_tsum hsum, SplitComplex.idempMinus_tsum hsum]
  refine ⟨?_, ?_⟩
  · have hle₁ := weightedSeqSum_countable_subadditive (fun n hn ↦ (hN n hn).1) hfst_coord
      (fun k ↦ let ⟨M, hM⟩ := (u k).2; ⟨M, fun n hn ↦ (hM n hn).1⟩) hw₁
    simpa [weightedSeqSeminorm] using hle₁
  · have hle₂ := weightedSeqSum_countable_subadditive (fun n hn ↦ (hN n hn).2) hsnd_coord
      (fun k ↦ let ⟨M, hM⟩ := (u k).2; ⟨M, fun n hn ↦ (hM n hn).2⟩) hw₂
    simpa [weightedSeqSeminorm] using hle₂

private lemma not_continuous_weightedSeqSeminorm : ¬ Continuous weightedSeqSeminorm := by
  intro hcont
  obtain ⟨α, _, hbound⟩ :=
    (hyperbolicSeminorm_continuous_iff_exists_bound weightedSeqSeminorm).mp hcont
  obtain ⟨k, hk⟩ := exists_nat_gt α.idempPlus
  let δk : finitelySupportedSeqSubmodule :=
    ⟨⟨lp.single 1 k 1, 0⟩, ⟨k + 1, fun n hn ↦ ⟨lp.single_apply_ne 1 k 1 (by omega), rfl⟩⟩⟩
  have hle := (SplitComplex.le_def.mp (hbound δk)).1
  have hpk : (weightedSeqSeminorm δk).idempPlus = (k : ℝ) + 1 := by
    have hfin : ∀ n ≥ k + 1, (δk.1.fst : ℕ → ℂ) n = 0 :=
      fun n hn ↦ lp.single_apply_ne 1 k 1 (by omega)
    have hval : weightedSeqSum (fun n ↦ δk.1.fst n) = (k : ℝ) + 1 := by
      rw [weightedSeqSum_eq_sum hfin, Finset.sum_eq_single k]
      · simp [δk]
      · intro n _ hnk
        simp only [δk, lp.single_apply, Pi.single_eq_of_ne hnk, norm_zero, mul_zero]
      · intro hnot
        exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) hnot
    simpa [weightedSeqSeminorm] using hval
  have hnorm_δk : (hnorm δk).idempPlus = 1 := by
    change (hnorm (δk : TwistedLp1Lp2)).idempPlus = 1
    rw [TwistedDirectSum.hnorm_def]
    simp [δk, lp.norm_single zero_lt_one]
  rw [hpk, SplitComplex.idempPlus_mul, hnorm_δk, mul_one] at hle
  linarith

/-- Completeness is essential in Zabreiko's lemma: the finitely supported $\mathbb{BC}$-submodule
inside $\ell^1(\mathbb{N}, \mathbb{C}) \oplus_{e_+, e_-} \ell^2(\mathbb{N}, \mathbb{C})$ is an
incomplete hyperbolic normed $\mathbb{BC}$-module carrying a countably subadditive hyperbolic
seminorm that is not continuous. -/
theorem exists_incomplete_discontinuous_countably_subadditive :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : Module (Bicomplex ℝ) X)
      (_ : HyperbolicNormedModule X),
      ¬ CompleteSpace X ∧
        (∃ x : X, hnorm₁ x ≠ 0 ∧ hnorm₂ x ≠ 0) ∧
        ∃ p : HyperbolicSeminorm X,
          (∀ (u : ℕ → X) (s : X), HasSum u s → Summable (fun n ↦ p (u n)) →
            p s ≤ ∑' n, p (u n)) ∧
          ¬ Continuous p := by
  refine ⟨finitelySupportedSeqSubmodule, inferInstance, inferInstance, inferInstance,
    not_completeSpace_finitelySupportedSeqSubmodule, ?_, weightedSeqSeminorm,
    weightedSeqSeminorm_countable_subadditive, not_continuous_weightedSeqSeminorm⟩
  let u₀ : finitelySupportedSeqSubmodule :=
    ⟨⟨lp.single 1 0 1, lp.single 2 0 1⟩,
      ⟨1, fun n hn ↦ ⟨lp.single_apply_ne 1 0 1 (by omega), lp.single_apply_ne 2 0 1 (by omega)⟩⟩⟩
  refine ⟨u₀, ?_, ?_⟩
  · rw [hnorm₁_def]
    change (hnorm (u₀ : TwistedLp1Lp2)).idempPlus ≠ 0
    rw [TwistedDirectSum.hnorm_def]
    simp [u₀, lp.norm_single zero_lt_one]
  · rw [hnorm₂_def]
    change (hnorm (u₀ : TwistedLp1Lp2)).idempMinus ≠ 0
    rw [TwistedDirectSum.hnorm_def]
    simp [u₀, lp.norm_single zero_lt_two]

/-! ### 2. Joint infinite-dimensional intended-domain witness (`TwistedLp1Lp2`) -/

/-- `TwistedLp1Lp2` is a nontrivial $\mathbb{BC}$-module. -/
theorem nontrivial_twistedLp1Lp2 : Nontrivial TwistedLp1Lp2 :=
  ⟨⟨0, ⟨lp.single 1 0 (1 : ℂ), 0⟩, fun h ↦ by
    have h0 : (0 : TwistedLp1Lp2).fst 0 =
        (lp.single 1 0 (1 : ℂ) : lp (fun _ : ℕ ↦ ℂ) 1) 0 :=
      congrArg (fun z : TwistedLp1Lp2 ↦ z.fst 0) h
    simp at h0⟩⟩

/-- `TwistedLp1Lp2` is infinite-dimensional over $\mathbb{C}$. -/
theorem infiniteDimensional_twistedLp1Lp2 : ¬ Module.Finite ℂ TwistedLp1Lp2 := by
  intro hfin
  let e : ℕ → TwistedLp1Lp2 := fun n ↦ ⟨lp.single 1 n (1 : ℂ), 0⟩
  have hli : LinearIndependent ℂ e := by
    rw [linearIndependent_iff']
    intro s g hsum i hi
    have hcoord : (∑ j ∈ s, g j • e j).fst i = (0 : TwistedLp1Lp2).fst i :=
      congrArg (fun z : TwistedLp1Lp2 ↦ z.fst i) hsum
    have hfst : ∀ t : Finset ℕ, (∑ j ∈ t, g j • e j).fst = ∑ j ∈ t, g j • (e j).fst := by
      intro t
      induction t using Finset.induction_on with
      | empty => rfl
      | insert a t ha ih => simp [Finset.sum_insert ha, ih]
    rw [hfst] at hcoord
    simp only [e, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, lp.single_apply,
      smul_eq_mul, TwistedDirectSum.fst_zero, lp.coeFn_zero, Pi.zero_apply] at hcoord
    rw [Finset.sum_eq_single i] at hcoord
    · simpa [Pi.single_eq_same] using hcoord
    · intro j _ hji
      simp [Pi.single_eq_of_ne hji.symm]
    · intro hni
      exact False.elim (hni hi)
  exact Infinite.not_finite hli.finite

private def shiftRightSeq (f : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | n + 1 => f n

private theorem memℓp_shift_right (p : ℝ≥0∞) (hp : 0 < p.toReal)
    (f : lp (fun _ : ℕ ↦ ℂ) p) :
    Memℓp (shiftRightSeq f) p := by
  refine (memℓp_gen_iff hp).mpr ?_
  rw [← summable_nat_add_iff 1]
  exact f.2.summable hp

/-- The unilateral left-shift $\mathbb{BC}$-linear operator on `TwistedLp1Lp2`, shifting both the
$\ell^1(\mathbb{N}, \mathbb{C})$ and $\ell^2(\mathbb{N}, \mathbb{C})$ components by one index. -/
def twistedLeftShift : TwistedLp1Lp2 →ₗ[Bicomplex ℝ] TwistedLp1Lp2 where
  toFun x :=
    ⟨⟨fun n ↦ x.fst (n + 1),
        have hp₁ : (0 : ℝ) < (1 : ℝ≥0∞).toReal := by rw [ENNReal.toReal_one]; exact one_pos
        (memℓp_gen_iff hp₁).mpr ((summable_nat_add_iff 1).mpr (x.fst.2.summable hp₁))⟩,
     ⟨fun n ↦ x.snd (n + 1),
        have hp₂ : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by rw [ENNReal.toReal_ofNat]; norm_num
        (memℓp_gen_iff hp₂).mpr ((summable_nat_add_iff 1).mpr (x.snd.2.summable hp₂))⟩⟩
  map_add' x y := by ext <;> rfl
  map_smul' μ x := by ext <;> rfl

theorem twistedLeftShift_fst_def (x : TwistedLp1Lp2) (n : ℕ) :
    (twistedLeftShift x).fst n = x.fst (n + 1) := by
  rfl

theorem twistedLeftShift_snd_def (x : TwistedLp1Lp2) (n : ℕ) :
    (twistedLeftShift x).snd n = x.snd (n + 1) := by
  rfl

@[simp]
theorem twistedLeftShift_apply_fst (x : TwistedLp1Lp2) (n : ℕ) :
    (twistedLeftShift x).fst n = x.fst (n + 1) := by
  rfl

@[simp]
theorem twistedLeftShift_apply_snd (x : TwistedLp1Lp2) (n : ℕ) :
    (twistedLeftShift x).snd n = x.snd (n + 1) := by
  rfl

/-- `twistedLeftShift` is nonzero. -/
theorem twistedLeftShift_ne_zero : twistedLeftShift ≠ 0 := by
  intro h
  have h0 : (twistedLeftShift ⟨lp.single 1 1 (1 : ℂ), 0⟩).fst 0 =
      ((0 : TwistedLp1Lp2 →ₗ[Bicomplex ℝ] TwistedLp1Lp2)
        ⟨lp.single 1 1 (1 : ℂ), 0⟩).fst 0 :=
    congrArg (fun z : TwistedLp1Lp2 ↦ z.fst 0) (DFunLike.congr_fun h _)
  simp at h0

/-- `twistedLeftShift` has nontrivial kernel and is therefore not injective. -/
theorem not_injective_twistedLeftShift : ¬ Function.Injective twistedLeftShift := by
  intro hinj
  let v : TwistedLp1Lp2 := ⟨lp.single 1 0 (1 : ℂ), lp.single 2 0 (1 : ℂ)⟩
  have hv_shift : twistedLeftShift v = twistedLeftShift 0 := by
    rw [map_zero]
    ext n
    · simp [v, lp.single_apply]
    · simp [v, lp.single_apply]
  have hv0 : v = 0 := hinj hv_shift
  have h1 : v.fst 0 = (0 : TwistedLp1Lp2).fst 0 := congrArg (fun z : TwistedLp1Lp2 ↦ z.fst 0) hv0
  simp [v] at h1

/-- `twistedLeftShift` is surjective onto `TwistedLp1Lp2`. -/
theorem surjective_twistedLeftShift : Function.Surjective twistedLeftShift := by
  intro y
  have hp₁ : (0 : ℝ) < (1 : ℝ≥0∞).toReal := by rw [ENNReal.toReal_one]; exact one_pos
  have hp₂ : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by rw [ENNReal.toReal_ofNat]; norm_num
  let u₁ : lp (fun _ : ℕ ↦ ℂ) 1 := ⟨shiftRightSeq y.fst, memℓp_shift_right 1 hp₁ y.fst⟩
  let u₂ : lp (fun _ : ℕ ↦ ℂ) 2 := ⟨shiftRightSeq y.snd, memℓp_shift_right 2 hp₂ y.snd⟩
  refine ⟨⟨u₁, u₂⟩, ?_⟩
  ext n <;> rfl

/-- `twistedLeftShift` has closed graph in `TwistedLp1Lp2 × TwistedLp1Lp2` (proved directly from
coordinatewise convergence without invoking operator boundedness). -/
theorem isClosedBicomplexLinearMap_twistedLeftShift :
    IsClosedBicomplexLinearMap twistedLeftShift := by
  rw [isClosedBicomplexLinearMap_iff_sequential]
  intro u x y hu hTu
  have hprod_u : Tendsto (TwistedDirectSum.toProdCLE _ _ ∘ u) atTop
      (𝓝 (TwistedDirectSum.toProdCLE _ _ x)) :=
    (TwistedDirectSum.toProdCLE _ _).continuous.continuousAt.tendsto.comp hu
  have hprod_Tu : Tendsto (TwistedDirectSum.toProdCLE _ _ ∘ fun k ↦ twistedLeftShift (u k))
      atTop (𝓝 (TwistedDirectSum.toProdCLE _ _ y)) :=
    (TwistedDirectSum.toProdCLE _ _).continuous.continuousAt.tendsto.comp hTu
  have hu₁ : Tendsto (fun k ↦ (u k).fst) atTop (𝓝 x.fst) := by
    simpa using (continuous_fst.continuousAt.tendsto.comp hprod_u).congr (fun _ ↦ by simp)
  have hu₂ : Tendsto (fun k ↦ (u k).snd) atTop (𝓝 x.snd) := by
    simpa using (continuous_snd.continuousAt.tendsto.comp hprod_u).congr (fun _ ↦ by simp)
  have hTu₁ : Tendsto (fun k ↦ (twistedLeftShift (u k)).fst) atTop (𝓝 y.fst) := by
    simpa using (continuous_fst.continuousAt.tendsto.comp hprod_Tu).congr (fun _ ↦ by simp)
  have hTu₂ : Tendsto (fun k ↦ (twistedLeftShift (u k)).snd) atTop (𝓝 y.snd) := by
    simpa using (continuous_snd.continuousAt.tendsto.comp hprod_Tu).congr (fun _ ↦ by simp)
  ext n
  · have hlim₁ : Tendsto (fun k ↦ (u k).fst (n + 1)) atTop (𝓝 (x.fst (n + 1))) :=
      (lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 1 (n + 1)).continuous.continuousAt.tendsto.comp hu₁
    have hlim₂ : Tendsto (fun k ↦ (u k).fst (n + 1)) atTop (𝓝 (y.fst n)) :=
      (lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 1 n).continuous.continuousAt.tendsto.comp hTu₁
    simpa using tendsto_nhds_unique hlim₁ hlim₂
  · have hlim₁ : Tendsto (fun k ↦ (u k).snd (n + 1)) atTop (𝓝 (x.snd (n + 1))) :=
      (lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 (n + 1)).continuous.continuousAt.tendsto.comp hu₂
    have hlim₂ : Tendsto (fun k ↦ (u k).snd (n + 1)) atTop (𝓝 (y.snd n)) :=
      (lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 n).continuous.continuousAt.tendsto.comp hTu₂
    simpa using tendsto_nhds_unique hlim₁ hlim₂

/-- The $n$-th bicomplex coordinate-evaluation $\mathbb{BC}$-linear functional on `TwistedLp1Lp2`,
sending $(u, v) \mapsto u_n e_+ + v_n e_- \in \mathbb{BC}$. -/
def twistedCoordMap (n : ℕ) : TwistedLp1Lp2 →ₗ[Bicomplex ℝ] Bicomplex ℝ where
  toFun x :=
    Bicomplex.ofComplexIReal (x.fst n) * Bicomplex.ePlus +
      Bicomplex.ofComplexIReal (x.snd n) * Bicomplex.eMinus
  map_add' x y := by
    simp only [TwistedDirectSum.fst_add, TwistedDirectSum.snd_add, lp.coeFn_add, Pi.add_apply,
      map_add, add_mul]
    abel
  map_smul' μ x := by
    simp only [TwistedDirectSum.fst_smul, TwistedDirectSum.snd_smul, lp.coeFn_smul,
      Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    apply Bicomplex.ext_peirce
    · simp only [Bicomplex.peircePlus_add, Bicomplex.peircePlus_mul,
        Bicomplex.peircePlus_ofComplexIReal, Bicomplex.peircePlus_ePlus,
        Bicomplex.peircePlus_eMinus, mul_one, mul_zero, add_zero]
    · simp only [Bicomplex.peirceMinus_add, Bicomplex.peirceMinus_mul,
        Bicomplex.peirceMinus_ofComplexIReal, Bicomplex.peirceMinus_ePlus,
        Bicomplex.peirceMinus_eMinus, mul_one, mul_zero, zero_add]

theorem twistedCoordMap_def (n : ℕ) (x : TwistedLp1Lp2) :
    twistedCoordMap n x =
      Bicomplex.ofComplexIReal (x.fst n) * Bicomplex.ePlus +
        Bicomplex.ofComplexIReal (x.snd n) * Bicomplex.eMinus := by
  rfl

@[simp]
theorem twistedCoordMap_apply (n : ℕ) (x : TwistedLp1Lp2) :
    twistedCoordMap n x =
      Bicomplex.ofComplexIReal (x.fst n) * Bicomplex.ePlus +
        Bicomplex.ofComplexIReal (x.snd n) * Bicomplex.eMinus := by
  rfl

/-- Distinct indices yield distinct coordinate functionals on `TwistedLp1Lp2`. -/
theorem injective_twistedCoordMap : Function.Injective twistedCoordMap := by
  intro m n hmn
  by_contra hne
  let z : TwistedLp1Lp2 := ⟨lp.single 1 m (1 : ℂ), 0⟩
  have hz : twistedCoordMap m z = twistedCoordMap n z := DFunLike.congr_fun hmn z
  have h1 : (twistedCoordMap m z).peircePlus = (twistedCoordMap n z).peircePlus :=
    congrArg Bicomplex.peircePlus hz
  simp [z, lp.single_apply, Pi.single_eq_of_ne (Ne.symm hne)] at h1

private theorem hnorm_twistedCoordMap_le (n : ℕ) (x : TwistedLp1Lp2) :
    hnorm (twistedCoordMap n x) ≤ hnorm x := by
  rw [Bicomplex.hnorm_eq_hmod, TwistedDirectSum.hnorm_def, SplitComplex.le_def]
  have h1 : ‖x.fst n‖ ≤ ‖x.fst‖ := lp.norm_apply_le_norm one_ne_zero x.fst n
  have h2 : ‖x.snd n‖ ≤ ‖x.snd‖ := lp.norm_apply_le_norm two_ne_zero x.snd n
  exact ⟨by simpa [Bicomplex.peircePlus_ofComplexIReal] using h1,
    by simpa [Bicomplex.peirceMinus_ofComplexIReal] using h2⟩

/-- Every coordinate evaluation functional `twistedCoordMap n` is continuous. -/
theorem continuous_twistedCoordMap (n : ℕ) : Continuous (twistedCoordMap n) :=
  (BoundedBicomplexLinearMap.continuous_iff_isDBounded (twistedCoordMap n)).mpr
    ((isDBoundedLinearMap_def _).mpr
      ⟨1, zero_le_one, fun x ↦ by simpa using hnorm_twistedCoordMap_le n x⟩)

/-- For each $x \in \mathrm{TwistedLp1Lp2}$, the range of coordinate norms
$\{\|\mathrm{twistedCoordMap}_n(x)\|_{\mathbb{D}} \mid n \in \mathbb{N}\}$ is
$\mathbb{D}$-bounded. -/
theorem isDBounded_range_hnorm_twistedCoordMap (x : TwistedLp1Lp2) :
    SplitComplex.IsDBounded (Set.range fun n : ℕ ↦ hnorm (twistedCoordMap n x)) := by
  refine (SplitComplex.isDBounded_def _).mpr ⟨hnorm x, hnorm_nonneg x, ?_⟩
  rintro _ ⟨n, rfl⟩
  rw [SplitComplex.habs_of_nonneg (hnorm_nonneg _)]
  exact hnorm_twistedCoordMap_le n x

/-- The infinite family of continuous coordinate hyperbolic seminorms
$p_n(x) = \|\mathrm{twistedCoordMap}_n(x)\|_{\mathbb{D}}$ on `TwistedLp1Lp2`. -/
def twistedCoordSeminorms : Set (HyperbolicSeminorm TwistedLp1Lp2) :=
  Set.range fun n : ℕ ↦ (hnormSeminorm (Bicomplex ℝ)).compLinearMap (twistedCoordMap n)

theorem twistedCoordSeminorms_def :
    twistedCoordSeminorms =
      Set.range fun n : ℕ ↦ (hnormSeminorm (Bicomplex ℝ)).compLinearMap (twistedCoordMap n) := by
  rfl

/-- `twistedCoordSeminorms` is an infinite set of hyperbolic seminorms on `TwistedLp1Lp2`. -/
theorem infinite_twistedCoordSeminorms : twistedCoordSeminorms.Infinite := by
  refine Set.infinite_range_of_injective fun m n hmn ↦ ?_
  by_contra hne
  let z : TwistedLp1Lp2 := ⟨lp.single 1 m (1 : ℂ), 0⟩
  have hz : hnorm (twistedCoordMap m z) = hnorm (twistedCoordMap n z) := by
    simpa only [HyperbolicSeminorm.compLinearMap_apply, hnormSeminorm_apply] using
      DFunLike.congr_fun hmn z
  have h1 : (hnorm (twistedCoordMap m z)).idempPlus = (hnorm (twistedCoordMap n z)).idempPlus :=
    congrArg SplitComplex.idempPlus hz
  have hm : (hnorm (twistedCoordMap m z)).idempPlus = 1 := by
    rw [Bicomplex.hnorm_eq_hmod, Bicomplex.idempPlus_hmod]
    have hp : (twistedCoordMap m z).peircePlus = 1 := by
      simp [z, lp.single_apply]; rfl
    rw [hp, norm_one]
  have hn : (hnorm (twistedCoordMap n z)).idempPlus = 0 := by
    rw [Bicomplex.hnorm_eq_hmod, Bicomplex.idempPlus_hmod]
    have hp : (twistedCoordMap n z).peircePlus = 0 := by
      simp [z, lp.single_apply, Pi.single_eq_of_ne (Ne.symm hne)]; rfl
    rw [hp, norm_zero]
  exact one_ne_zero (hm.symm.trans (h1.trans hn))

/-- Every seminorm in `twistedCoordSeminorms` is continuous. -/
theorem continuous_of_mem_twistedCoordSeminorms :
    ∀ p ∈ twistedCoordSeminorms, Continuous p := by
  rintro _ ⟨n, rfl⟩
  exact (continuous_hnorm.comp (continuous_twistedCoordMap n)).congr fun x ↦ by
    simp only [Function.comp_apply, HyperbolicSeminorm.compLinearMap_apply, hnormSeminorm_apply]

/-- Pointwise $\mathbb{D}$-boundedness of `twistedCoordSeminorms` at every
$x \in \mathrm{TwistedLp1Lp2}$. -/
theorem isDBounded_image_twistedCoordSeminorms (x : TwistedLp1Lp2) :
    SplitComplex.IsDBounded
      ((fun p : HyperbolicSeminorm TwistedLp1Lp2 ↦ p x) '' twistedCoordSeminorms) := by
  rw [twistedCoordSeminorms_def, ← Set.range_comp]
  have himg : ((fun p : HyperbolicSeminorm TwistedLp1Lp2 ↦ p x) ∘
      fun n ↦ (hnormSeminorm (Bicomplex ℝ)).compLinearMap (twistedCoordMap n)) =
      fun n ↦ hnorm (twistedCoordMap n x) := by
    funext n
    simp only [Function.comp_apply, HyperbolicSeminorm.compLinearMap_apply, hnormSeminorm_apply]
  rw [himg]
  exact isDBounded_range_hnorm_twistedCoordMap x

/-- Joint non-vacuity witness on the infinite-dimensional $\mathrm{F}$-$\mathbb{BC}$ module
`TwistedLp1Lp2`, certifying that the hypotheses and conclusions of the Closed Graph Theorem, both
Uniform Boundedness Principles, and the Open Mapping Theorem hold simultaneously on concrete
non-degenerate operators and infinite seminorm families. -/
theorem joint_witness_twistedLp1Lp2 :
    Nontrivial TwistedLp1Lp2 ∧
      ¬ Module.Finite ℂ TwistedLp1Lp2 ∧
      twistedLeftShift ≠ 0 ∧
      ¬ Function.Injective twistedLeftShift ∧
      Function.Surjective twistedLeftShift ∧
      IsClosedBicomplexLinearMap twistedLeftShift ∧
      (IsDBoundedLinearMap twistedLeftShift ∧
        Continuous twistedLeftShift ∧
        IsOpenMap twistedLeftShift) ∧
      twistedCoordSeminorms.Infinite ∧
      (∃ δ : SplitComplex ℝ, 0 ≤ δ ∧
        ∀ p ∈ twistedCoordSeminorms, ∀ x : TwistedLp1Lp2, p x ≤ δ * hnorm x) ∧
      SplitComplex.IsDBounded
        (Set.range fun n : ℕ ↦
          (BoundedBicomplexLinearMap.ofContinuous (twistedCoordMap n)
            (continuous_twistedCoordMap n)).hOpNorm) :=
  ⟨nontrivial_twistedLp1Lp2,
    infiniteDimensional_twistedLp1Lp2,
    twistedLeftShift_ne_zero,
    not_injective_twistedLeftShift,
    surjective_twistedLeftShift,
    isClosedBicomplexLinearMap_twistedLeftShift,
    open_mapping_theorem surjective_twistedLeftShift isClosedBicomplexLinearMap_twistedLeftShift,
    infinite_twistedCoordSeminorms,
    uniform_boundedness_seminorms continuous_of_mem_twistedCoordSeminorms
      isDBounded_image_twistedCoordSeminorms,
    uniform_boundedness_operators continuous_twistedCoordMap isDBounded_range_hnorm_twistedCoordMap⟩

end Papers.arxiv_2402_06631

end
