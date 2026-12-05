module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kiarash Banihashem, MohammadTaghi
   Hajiaghayi, Dariusz R. Kowalski, Jan Olkowski, Max Springer, "Dynamic Metric Embedding into
   $\ell_p$ Space", arXiv:2406.17210, https://arxiv.org/abs/2406.17210. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_17210.Defs
public import Papers.arxiv_2406_17210.StaticCuts
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Product
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Static Characteristic Embedding into $\ell_p$ Space

This module formalizes Section 4.2 (`main.tex:674-736`) and its Appendix B.1 proof
(`main.tex:869-1047`, Claim 1, Claim 2, and Theorem 4.8 `thm:static`) of Banihashem et al.,
*"Dynamic Metric Embedding into $\ell_p$ Space"* (`arXiv:2406.17210`).

## Main definitions

* `scaleParam`: dyadic scale `R_i = 2^{i - 1}` for 0-indexed `i : Fin (logDelta + 1)`
  (matching 1-indexed `R_j = 2^{j - 2}` for `j = 1, ..., log Δ + 1` in `main.tex:724`).

## Main results

* `static_embedding_lower_bound`: Claim 1 (`main.tex:876-882`),
  `d_G(u, v) / 4 ≤ E[d'_∞(u, v)] ≤ E[d'_p(u, v)]`.
* `static_embedding_upper_bound_general`: parametric Claim 2 upper bound yielding both
  `O(log^2 n)` when `β_i = O(log n / R_i)` and `O(log^3 n)` when `β_i = O(log^2 n / R_i)`.
* `static_characteristic_embedding`: Theorem 4.8 (`thm:static`, `main.tex:718-732`),
  `d_G(u, v) / 4 ≤ E[‖ρ(u) - ρ(v)‖_p] ≤ O(log^3 n) * d_G(u, v)` for all `p ∈ [1, ∞)`.
* `static_embedding_from_bartal_cuts`: unconditional `O(log^2 n)` expected-distortion static
  embedding obtained by combining Theorem 4.8 with Lemma 4.2.
* `claim2_literal_counterexample`: compiling counterexample demonstrating that Claim 2's literal
  `O(log^2 n)` statement at `main.tex:939` cannot hold uniformly under Theorem 4.8's hypothesis
  `β_i = O(log^2 n / R_i)` (repaired to `O(log^3 n)` matching `main.tex:730, 1034, 1042`).
-/

public section

namespace Papers.arxiv_2406_17210

open scoped BigOperators ENNReal

/-! ### Dyadic Scale Parameters -/

/-- Dyadic cut scale `R_i = 2^{i - 1}` for 0-indexed `i : Fin (logDelta + 1)`, matching
`R_j = 2^{j - 2}` for 1-indexed `j = 1, ..., logDelta + 1` (`main.tex:724`). -/
noncomputable def scaleParam (logDelta : ℕ) (i : Fin (logDelta + 1)) : ℝ :=
  (2 : ℝ) ^ ((i.val : ℤ) - 1)

theorem scaleParam_pos (logDelta : ℕ) (i : Fin (logDelta + 1)) :
    0 < scaleParam logDelta i := by
  unfold scaleParam
  exact zpow_pos zero_lt_two _

theorem scaleParam_zero (logDelta : ℕ) :
    scaleParam logDelta ⟨0, Nat.zero_lt_succ logDelta⟩ = 1 / 2 := by
  unfold scaleParam
  norm_num

theorem scaleParam_succ (logDelta : ℕ) {i : ℕ} (hi : i + 1 < logDelta + 1) :
    scaleParam logDelta ⟨i + 1, hi⟩ = 2 * scaleParam logDelta ⟨i, by omega⟩ := by
  unfold scaleParam
  have hexp : ((i + 1 : ℕ) : ℤ) - 1 = ((i : ℤ) - 1) + 1 := by omega
  rw [hexp, zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]
  ring

theorem two_mul_scaleParam_last (logDelta : ℕ) :
    2 * scaleParam logDelta ⟨logDelta, Nat.lt_succ_self logDelta⟩ = (2 : ℝ) ^ logDelta := by
  unfold scaleParam
  have hexp : ((logDelta : ℤ) - 1) + 1 = (logDelta : ℤ) := by omega
  calc
    2 * (2 : ℝ) ^ ((logDelta : ℤ) - 1)
        = (2 : ℝ) ^ (((logDelta : ℤ) - 1) + 1) := by
          rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring
    _ = (2 : ℝ) ^ (logDelta : ℤ) := by rw [hexp]
    _ = (2 : ℝ) ^ logDelta := zpow_natCast 2 logDelta

theorem scaleParam_mono (logDelta : ℕ) {i j : Fin (logDelta + 1)} (hij : i.val ≤ j.val) :
    scaleParam logDelta i ≤ scaleParam logDelta j := by
  unfold scaleParam
  exact zpow_le_zpow_right₀ one_le_two (by omega)

theorem scaleParam_eq_pow_nat {logDelta : ℕ} {i : Fin (logDelta + 1)} (hi : 1 ≤ i.val) :
    scaleParam logDelta i = (2 : ℝ) ^ (i.val - 1) := by
  unfold scaleParam
  have hexp : (i.val : ℤ) - 1 = ((i.val - 1 : ℕ) : ℤ) := by omega
  rw [hexp, zpow_natCast]

private theorem dist_charEmb_infty_le {V : Type*} {r : ℕ} {p : ℝ≥0∞} (hp : 0 < p.toReal)
    (S : Fin r → V → Bool) (R : Fin r → ℝ) (u v : V) :
    dist (characteristicEmbedding ⊤ S R u) (characteristicEmbedding ⊤ S R v) ≤
      dist (characteristicEmbedding p S R u) (characteristicEmbedding p S R v) := by
  have heq : ∀ q : ℝ≥0∞, ∀ x : V,
      characteristicEmbedding q S R x = WithLp.toLp q (fun i ↦ if S i x then R i else 0) := by
    intro q x
    ext i
    exact characteristicEmbedding_apply q S R x i
  rw [heq ⊤ u, heq ⊤ v, heq p u, heq p v]
  exact dist_lpSpace_infty_le hp _ _

private theorem dist_charEmb_le_one {V : Type*} {r : ℕ} {p : ℝ≥0∞} (hp1 : 1 ≤ p.toReal)
    (S : Fin r → V → Bool) (R : Fin r → ℝ) (u v : V) :
    dist (characteristicEmbedding p S R u) (characteristicEmbedding p S R v) ≤
      dist (characteristicEmbedding 1 S R u) (characteristicEmbedding 1 S R v) := by
  have heq : ∀ q : ℝ≥0∞, ∀ x : V,
      characteristicEmbedding q S R x = WithLp.toLp q (fun i ↦ if S i x then R i else 0) := by
    intro q x
    ext i
    exact characteristicEmbedding_apply q S R x i
  rw [heq p u, heq p v, heq 1 u, heq 1 v]
  exact dist_lpSpace_le_one hp1 _ _

/-! ### Claim 1: Lower Bound on Expected $\ell_p$ Distance -/

/-- Claim 1 (`main.tex:876-882`, proof `L884-932`): for every `p ∈ [1, ∞)` and every pair `u, v`,
`d_G(u, v) / 4 ≤ E[d'_∞(u, v)] ≤ E[d'_p(u, v)]`. -/
theorem static_embedding_lower_bound {V Ω : Type*} [Finite V] [Fintype Ω]
    (W : SimpleGraph.WeightedGraph V) {maxW : ℝ} (hW : HasBoundedWeights W maxW)
    (logDelta : ℕ) (hDelta : ∀ u v : V, wdist W u v ≤ (2 : ℝ) ^ logDelta)
    (μ : PMF Ω) (S : Ω → Fin (logDelta + 1) → V → Bool)
    (hfar : ∀ (i : Fin (logDelta + 1)) (u v : V),
      scaleParam logDelta i < wdist W u v →
        (1 / 2 : ℝ) ≤ pmfProb μ (fun ω ↦ cutEvent (S ω i) u v))
    (p : ℝ≥0∞) (hp1 : 1 ≤ p) (hptop : p ≠ ⊤) (u v : V) :
    wdist W u v / 4 ≤
      pmfExpect μ (fun ω ↦
        dist (characteristicEmbedding ⊤ (S ω) (scaleParam logDelta) u)
             (characteristicEmbedding ⊤ (S ω) (scaleParam logDelta) v)) ∧
    pmfExpect μ (fun ω ↦
        dist (characteristicEmbedding ⊤ (S ω) (scaleParam logDelta) u)
             (characteristicEmbedding ⊤ (S ω) (scaleParam logDelta) v)) ≤
      pmfExpect μ (fun ω ↦
        dist (characteristicEmbedding p (S ω) (scaleParam logDelta) u)
             (characteristicEmbedding p (S ω) (scaleParam logDelta) v)) := by
  classical
  have hp_pos : 0 < p.toReal := by
    have h1le : (1 : ℝ) ≤ p.toReal := by
      have := ENNReal.toReal_mono hptop hp1
      simpa using this
    linarith
  have hle_p :
      pmfExpect μ (fun ω ↦
          dist (characteristicEmbedding ⊤ (S ω) (scaleParam logDelta) u)
               (characteristicEmbedding ⊤ (S ω) (scaleParam logDelta) v)) ≤
        pmfExpect μ (fun ω ↦
          dist (characteristicEmbedding p (S ω) (scaleParam logDelta) u)
               (characteristicEmbedding p (S ω) (scaleParam logDelta) v)) := by
    refine pmfExpect_mono μ fun ω ↦ ?_
    exact dist_charEmb_infty_le hp_pos (S ω) (scaleParam logDelta) u v
  refine ⟨?_, hle_p⟩
  by_cases huv : u = v
  · subst huv
    rw [wdist_self, zero_div]
    refine pmfExpect_nonneg μ fun ω ↦ ?_
    exact dist_nonneg
  · have hd1 : 1 ≤ wdist W u v := one_le_wdist_of_ne hW huv
    have hd_le : wdist W u v ≤ (2 : ℝ) ^ logDelta := hDelta u v
    set I : Finset (Fin (logDelta + 1)) :=
      Finset.univ.filter fun i ↦ scaleParam logDelta i < wdist W u v
    have h0mem : (⟨0, Nat.zero_lt_succ logDelta⟩ : Fin (logDelta + 1)) ∈ I := by
      simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, scaleParam_zero]
      linarith
    have hIne : I.Nonempty := ⟨⟨0, Nat.zero_lt_succ logDelta⟩, h0mem⟩
    let i₀ : Fin (logDelta + 1) := I.max' hIne
    have hi₀_lt : scaleParam logDelta i₀ < wdist W u v :=
      (Finset.mem_filter.mp (Finset.max'_mem I hIne)).2
    have h2R_ge : wdist W u v ≤ 2 * scaleParam logDelta i₀ := by
      by_cases hlast : i₀.val = logDelta
      · have heq : i₀ = ⟨logDelta, Nat.lt_succ_self logDelta⟩ := Fin.ext hlast
        rw [heq, two_mul_scaleParam_last]
        exact hd_le
      · have hsucc_lt : i₀.val + 1 < logDelta + 1 := by
          have := i₀.isLt
          omega
        let i₁ : Fin (logDelta + 1) := ⟨i₀.val + 1, hsucc_lt⟩
        have hnotmem : i₁ ∉ I := by
          intro hmem
          have hle := Finset.le_max' I i₁ hmem
          have : i₀.val + 1 ≤ i₀.val := hle
          omega
        simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnotmem
        have hsc : scaleParam logDelta i₁ = 2 * scaleParam logDelta i₀ :=
          scaleParam_succ logDelta hsucc_lt
        linarith
    have hcoord_le : ∀ ω : Ω,
        (if cutEvent (S ω i₀) u v then scaleParam logDelta i₀ else 0) ≤
          dist (characteristicEmbedding ⊤ (S ω) (scaleParam logDelta) u)
               (characteristicEmbedding ⊤ (S ω) (scaleParam logDelta) v) := by
      intro ω
      rw [← abs_characteristicEmbedding_sub ⊤ (S ω)
        (fun i ↦ (scaleParam_pos logDelta i).le) u v i₀]
      rw [PiLp.dist_eq_iSup]
      have hbdd : BddAbove (Set.range fun i : Fin (logDelta + 1) ↦
          dist (characteristicEmbedding ⊤ (S ω) (scaleParam logDelta) u i)
               (characteristicEmbedding ⊤ (S ω) (scaleParam logDelta) v i)) :=
        (Set.finite_range _).bddAbove
      simpa only [Real.dist_eq] using le_ciSup hbdd i₀
    have hprob := hfar i₀ u v hi₀_lt
    have hexp_ge :
        scaleParam logDelta i₀ * pmfProb μ (fun ω ↦ cutEvent (S ω i₀) u v) ≤
          pmfExpect μ (fun ω ↦
            dist (characteristicEmbedding ⊤ (S ω) (scaleParam logDelta) u)
                 (characteristicEmbedding ⊤ (S ω) (scaleParam logDelta) v)) := by
      rw [← pmfExpect_ite_const]
      exact pmfExpect_mono μ hcoord_le
    have hmul : scaleParam logDelta i₀ / 2 ≤
        scaleParam logDelta i₀ * pmfProb μ (fun ω ↦ cutEvent (S ω i₀) u v) := by
      have := mul_le_mul_of_nonneg_left hprob (scaleParam_pos logDelta i₀).le
      linarith
    linarith

/-! ### Claim 2 (General Parametric Upper Bound) and Theorem 4.8 -/

private theorem sum_scaleParam_lt_le (logDelta : ℕ) {d : ℝ} (hd : 0 ≤ d) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin (logDelta + 1) ↦ scaleParam logDelta i < d),
      scaleParam logDelta i) ≤ 2 * d := by
  classical
  set F := Finset.univ.filter (fun i : Fin (logDelta + 1) ↦ scaleParam logDelta i < d)
  by_cases hne : F.Nonempty
  · let m : Fin (logDelta + 1) := F.max' hne
    have hm_lt : scaleParam logDelta m < d := (Finset.mem_filter.mp (Finset.max'_mem F hne)).2
    have hsub : F ⊆ Finset.univ.filter (fun i : Fin (logDelta + 1) ↦ i.val ≤ m.val) := by
      intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, Finset.le_max' F i hi⟩
    have hsum_le : ∑ i ∈ F, scaleParam logDelta i ≤
        ∑ i ∈ Finset.univ.filter (fun i : Fin (logDelta + 1) ↦ i.val ≤ m.val),
          scaleParam logDelta i :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦ (scaleParam_pos logDelta i).le
    have hgeom : ∀ k : ℕ, (hk : k < logDelta + 1) →
        (∑ i ∈ Finset.univ.filter (fun i : Fin (logDelta + 1) ↦ i.val ≤ k),
          scaleParam logDelta i) = 2 * scaleParam logDelta ⟨k, hk⟩ - 1 / 2 := by
      intro k
      induction k with
      | zero =>
        intro hk
        have hfilt : (Finset.univ.filter fun i : Fin (logDelta + 1) ↦ i.val ≤ 0) =
            {⟨0, hk⟩} := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro h; exact Fin.ext (Nat.le_zero.mp h)
          · rintro rfl; exact le_rfl
        rw [hfilt, Finset.sum_singleton, scaleParam_zero]
        ring
      | succ k ih =>
        intro hk
        have hfilt : (Finset.univ.filter fun i : Fin (logDelta + 1) ↦ i.val ≤ k + 1) =
            insert ⟨k + 1, hk⟩
              (Finset.univ.filter fun i : Fin (logDelta + 1) ↦ i.val ≤ k) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · intro h
            by_cases heq : i.val = k + 1
            · left; exact Fin.ext heq
            · right; omega
          · rintro (rfl | h)
            · exact le_rfl
            · omega
        have hnotmem : (⟨k + 1, hk⟩ : Fin (logDelta + 1)) ∉
            Finset.univ.filter (fun i : Fin (logDelta + 1) ↦ i.val ≤ k) := by
          simp
        rw [hfilt, Finset.sum_insert hnotmem, ih (by omega), scaleParam_succ logDelta hk]
        ring
    have hval := hgeom m.val m.isLt
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    linarith

private theorem card_scaleParam_window_le (logDelta : ℕ) {d c nR : ℝ}
    (_hd : 0 < d) (hc : 0 < c) (hnR : 0 < nR) (hcn : c ≤ nR) :
    ((Finset.univ.filter fun i : Fin (logDelta + 1) ↦
        c * scaleParam logDelta i / nR ≤ d ∧ d ≤ scaleParam logDelta i).card : ℝ) ≤
      Real.logb 2 (nR / c) + 1 := by
  classical
  set M := Finset.univ.filter fun i : Fin (logDelta + 1) ↦
    c * scaleParam logDelta i / nR ≤ d ∧ d ≤ scaleParam logDelta i
  by_cases hne : M.Nonempty
  · let lo : Fin (logDelta + 1) := M.min' hne
    let hi : Fin (logDelta + 1) := M.max' hne
    have hlo_mem := (Finset.mem_filter.mp (Finset.min'_mem M hne)).2
    have hhi_mem := (Finset.mem_filter.mp (Finset.max'_mem M hne)).2
    have hlo_le_hi : lo.val ≤ hi.val := Finset.min'_le M hi (Finset.max'_mem M hne)
    have hsub : M.image Fin.val ⊆ Finset.Icc lo.val hi.val := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨i, hiM, rfl⟩
      exact Finset.mem_Icc.mpr ⟨Finset.min'_le M i hiM, Finset.le_max' M i hiM⟩
    have hcard_le : M.card ≤ hi.val - lo.val + 1 := by
      have h1 : M.card = (M.image Fin.val).card :=
        (Finset.card_image_of_injective M Fin.val_injective).symm
      have h2 : (Finset.Icc lo.val hi.val).card = hi.val + 1 - lo.val := Nat.card_Icc lo.val hi.val
      have h3 := Finset.card_le_card hsub
      omega
    have hratio : (2 : ℝ) ^ (hi.val - lo.val) ≤ nR / c := by
      have h1 : c * scaleParam logDelta hi / nR ≤ scaleParam logDelta lo :=
        hhi_mem.1.trans hlo_mem.2
      have h2 : scaleParam logDelta hi / scaleParam logDelta lo ≤ nR / c := by
        have hlo_pos := scaleParam_pos logDelta lo
        rw [div_le_div_iff₀ hlo_pos hc]
        rw [div_le_iff₀ hnR] at h1
        linarith
      have hpow :
          scaleParam logDelta hi / scaleParam logDelta lo = (2 : ℝ) ^ (hi.val - lo.val) := by
        unfold scaleParam
        rw [← zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]
        have hexp : ((hi.val : ℤ) - 1) - ((lo.val : ℤ) - 1) = ((hi.val - lo.val : ℕ) : ℤ) := by
          omega
        rw [hexp, zpow_natCast]
      linarith
    have hlog_le : ((hi.val - lo.val : ℕ) : ℝ) ≤ Real.logb 2 (nR / c) := by
      have h1 : Real.logb 2 ((2 : ℝ) ^ (hi.val - lo.val)) ≤ Real.logb 2 (nR / c) :=
        Real.logb_le_logb_of_le one_lt_two (by positivity) hratio
      rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one] at h1
      exact h1
    have hcard_cast : (M.card : ℝ) ≤ ((hi.val - lo.val : ℕ) : ℝ) + 1 := by exact_mod_cast hcard_le
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
    have hge1 : 1 ≤ nR / c := (one_le_div hc).mpr hcn
    have hlog0 : 0 ≤ Real.logb 2 (nR / c) := Real.logb_nonneg one_lt_two hge1
    linarith

/-- General parametric upper bound covering Claim 2 (`main.tex:935-1045`): if each cut `S_i` is a
`(β_i, R_i, ε_i)`-distance preserving cut with `β_i ≤ B / R_i` and `c * R_i / n ≤ ε_i`, then for
every `p ∈ [1, ∞)` and every `u, v`,
`E[d'_p(u, v)] ≤ E[d'_1(u, v)] ≤ (2 + B * (Real.logb 2 (n / c) + 1)) * d_G(u, v)`. -/
theorem static_embedding_upper_bound_general {V Ω : Type*} [Fintype V] [Fintype Ω]
    (G : SimpleGraph V) (w : Sym2 V → ℝ) (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b))
    (logDelta : ℕ) {B c : ℝ} (hB : 0 ≤ B) (hc : 0 < c) (hcn : c ≤ (Fintype.card V : ℝ))
    (μ : PMF Ω) (S : Ω → Fin (logDelta + 1) → V → Bool)
    (β ε : Fin (logDelta + 1) → ℝ)
    (hcut : ∀ i : Fin (logDelta + 1),
      IsDistancePreservingCut G w (β i) (scaleParam logDelta i) (ε i) μ (fun ω ↦ S ω i))
    (hβ : ∀ i : Fin (logDelta + 1), β i ≤ B / scaleParam logDelta i)
    (hε : ∀ i : Fin (logDelta + 1),
      c * scaleParam logDelta i / (Fintype.card V : ℝ) ≤ ε i)
    (p : ℝ≥0∞) (hp1 : 1 ≤ p) (hptop : p ≠ ⊤) (u v : V) :
    pmfExpect μ (fun ω ↦
        dist (characteristicEmbedding p (S ω) (scaleParam logDelta) u)
             (characteristicEmbedding p (S ω) (scaleParam logDelta) v)) ≤
      pmfExpect μ (fun ω ↦
        dist (characteristicEmbedding 1 (S ω) (scaleParam logDelta) u)
             (characteristicEmbedding 1 (S ω) (scaleParam logDelta) v)) ∧
    pmfExpect μ (fun ω ↦
        dist (characteristicEmbedding 1 (S ω) (scaleParam logDelta) u)
             (characteristicEmbedding 1 (S ω) (scaleParam logDelta) v)) ≤
      (2 + B * (Real.logb 2 ((Fintype.card V : ℝ) / c) + 1)) *
        SimpleGraph.vertexDist G w u v := by
  classical
  have hp1R : (1 : ℝ) ≤ p.toReal := by
    have := ENNReal.toReal_mono hptop hp1
    simpa using this
  have hle_one :
      pmfExpect μ (fun ω ↦
          dist (characteristicEmbedding p (S ω) (scaleParam logDelta) u)
               (characteristicEmbedding p (S ω) (scaleParam logDelta) v)) ≤
        pmfExpect μ (fun ω ↦
          dist (characteristicEmbedding 1 (S ω) (scaleParam logDelta) u)
               (characteristicEmbedding 1 (S ω) (scaleParam logDelta) v)) :=
    pmfExpect_mono μ fun ω ↦ dist_charEmb_le_one hp1R (S ω) (scaleParam logDelta) u v
  refine ⟨hle_one, ?_⟩
  have hsum_eq :
      pmfExpect μ (fun ω ↦
          dist (characteristicEmbedding 1 (S ω) (scaleParam logDelta) u)
               (characteristicEmbedding 1 (S ω) (scaleParam logDelta) v)) =
        ∑ i : Fin (logDelta + 1),
          scaleParam logDelta i * pmfProb μ (fun ω ↦ cutEvent (S ω i) u v) := by
    have hpt : ∀ ω : Ω,
        dist (characteristicEmbedding 1 (S ω) (scaleParam logDelta) u)
             (characteristicEmbedding 1 (S ω) (scaleParam logDelta) v) =
        ∑ i : Fin (logDelta + 1),
          if cutEvent (S ω i) u v then scaleParam logDelta i else 0 := by
      intro ω
      rw [dist_lpSpace_one_eq_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact abs_characteristicEmbedding_sub 1 (S ω) (fun j ↦ (scaleParam_pos logDelta j).le) u v i
    simp_rw [hpt]
    rw [pmfExpect_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact pmfExpect_ite_const μ (fun ω ↦ cutEvent (S ω i) u v) (scaleParam logDelta i)
  rw [hsum_eq]
  set d : ℝ := SimpleGraph.vertexDist G w u v
  have hd_nonneg : 0 ≤ d := SimpleGraph.vertexDist_nonneg hw u v
  have hnR_pos : (0 : ℝ) < (Fintype.card V : ℝ) := lt_of_lt_of_le hc hcn
  by_cases hd0 : d = 0
  · have hzero : ∀ i : Fin (logDelta + 1),
        scaleParam logDelta i * pmfProb μ (fun ω ↦ cutEvent (S ω i) u v) = 0 := by
      intro i
      have hε_pos : 0 < ε i := lt_of_lt_of_le (by
        have := scaleParam_pos logDelta i
        positivity) (hε i)
      have hprob0 := ((isDistancePreservingCut_iff ..).mp (hcut i)).2.1 u v (by linarith)
      rw [hprob0, mul_zero]
    rw [Finset.sum_eq_zero fun i _ ↦ hzero i, hd0, mul_zero]
  · have hd_pos : 0 < d := lt_of_le_of_ne hd_nonneg (Ne.symm hd0)
    -- Split the sum into Case 1 (`R_i < d`), Case 2 (`d < ε_i`), and Case 3 (`ε_i ≤ d ≤ R_i`).
    set F1 := Finset.univ.filter fun i : Fin (logDelta + 1) ↦ scaleParam logDelta i < d
    set F3 := Finset.univ.filter fun i : Fin (logDelta + 1) ↦
      c * scaleParam logDelta i / (Fintype.card V : ℝ) ≤ d ∧ d ≤ scaleParam logDelta i
    have hpt_le : ∀ i : Fin (logDelta + 1),
        scaleParam logDelta i * pmfProb μ (fun ω ↦ cutEvent (S ω i) u v) ≤
          (if i ∈ F1 then scaleParam logDelta i else 0) +
          (if i ∈ F3 then B * d else 0) := by
      intro i
      have hRi_pos := scaleParam_pos logDelta i
      by_cases h1 : scaleParam logDelta i < d
      · have hmem1 : i ∈ F1 := Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩
        have hprob1 := pmfProb_le_one μ (fun ω ↦ cutEvent (S ω i) u v)
        have hbd2 : 0 ≤ (if i ∈ F3 then B * d else 0) := by
          split_ifs
          · exact mul_nonneg hB hd_nonneg
          · exact le_rfl
        simp only [hmem1, ↓reduceIte]
        nlinarith
      · have hnot1 : i ∉ F1 := by simp [F1, h1]
        have hd_le_R : d ≤ scaleParam logDelta i := le_of_not_gt h1
        by_cases h2 : d < ε i
        · have hprob0 := ((isDistancePreservingCut_iff ..).mp (hcut i)).2.1 u v h2
          rw [hprob0, mul_zero]
          simp only [hnot1, ↓reduceIte, zero_add]
          split_ifs
          · exact mul_nonneg hB hd_nonneg
          · exact le_rfl
        · have hε_le_d : ε i ≤ d := le_of_not_gt h2
          have hmem3 : i ∈ F3 :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ i, (hε i).trans hε_le_d, hd_le_R⟩
          have hprob_le := ((isDistancePreservingCut_iff ..).mp (hcut i)).1 u v
          have hβR : scaleParam logDelta i * β i ≤ B := by
            have := mul_le_mul_of_nonneg_left (hβ i) hRi_pos.le
            rwa [mul_div_cancel₀ _ hRi_pos.ne'] at this
          simp only [hnot1, hmem3, ↓reduceIte, zero_add]
          calc
            scaleParam logDelta i * pmfProb μ (fun ω ↦ cutEvent (S ω i) u v)
                ≤ scaleParam logDelta i * (β i * d) :=
                  mul_le_mul_of_nonneg_left hprob_le hRi_pos.le
            _ = (scaleParam logDelta i * β i) * d := by ring
            _ ≤ B * d := mul_le_mul_of_nonneg_right hβR hd_nonneg
    have hsum1 :
        (∑ i : Fin (logDelta + 1), if i ∈ F1 then scaleParam logDelta i else 0) ≤ 2 * d := by
      rw [← Finset.sum_filter]
      have hF1eq : Finset.univ.filter (fun i : Fin (logDelta + 1) ↦ i ∈ F1) = F1 := by
        ext i; simp
      rw [hF1eq]
      exact sum_scaleParam_lt_le logDelta hd_nonneg
    have hsum3 : (∑ i : Fin (logDelta + 1), if i ∈ F3 then B * d else 0) ≤
        B * (Real.logb 2 ((Fintype.card V : ℝ) / c) + 1) * d := by
      rw [← Finset.sum_filter]
      have hF3eq : Finset.univ.filter (fun i : Fin (logDelta + 1) ↦ i ∈ F3) = F3 := by
        ext i; simp
      rw [hF3eq, Finset.sum_const, nsmul_eq_mul]
      have hcard := card_scaleParam_window_le logDelta hd_pos hc hnR_pos hcn
      have hBd : 0 ≤ B * d := mul_nonneg hB hd_nonneg
      have hmul := mul_le_mul_of_nonneg_right hcard hBd
      linarith
    calc
      ∑ i : Fin (logDelta + 1), scaleParam logDelta i * pmfProb μ (fun ω ↦ cutEvent (S ω i) u v)
          ≤ ∑ i : Fin (logDelta + 1),
              ((if i ∈ F1 then scaleParam logDelta i else 0) +
               (if i ∈ F3 then B * d else 0)) := Finset.sum_le_sum fun i _ ↦ hpt_le i
      _ = (∑ i : Fin (logDelta + 1), if i ∈ F1 then scaleParam logDelta i else 0) +
          (∑ i : Fin (logDelta + 1), if i ∈ F3 then B * d else 0) := Finset.sum_add_distrib
      _ ≤ 2 * d + B * (Real.logb 2 ((Fintype.card V : ℝ) / c) + 1) * d := add_le_add hsum1 hsum3
      _ = (2 + B * (Real.logb 2 ((Fintype.card V : ℝ) / c) + 1)) * d := by ring

/-- Theorem 4.8 (`thm:static`, `main.tex:718-732`): given distance-preserving cuts
`S_1, ..., S_{log Δ + 1}` with `R_i = 2^{i - 2}`, `β_i ≤ C_β * (log_2 n)^2 / R_i`, and
`ε_i ≥ c_ε * R_i / n`, the characteristic embedding `ρ : V → LpSpace p (log Δ + 1)` satisfies
`d_G(u, v) / 4 ≤ E[‖ρ(u) - ρ(v)‖_p] ≤ O(log^3 n) * d_G(u, v)` for every `p ∈ [1, ∞)` and hence
has expected distortion `O(log^3 n)`. -/
theorem static_characteristic_embedding {V Ω : Type*} [Fintype V] [Fintype Ω]
    (W : SimpleGraph.WeightedGraph V) {maxW : ℝ} (hW : HasBoundedWeights W maxW)
    (hn : 2 ≤ Fintype.card V)
    (logDelta : ℕ) (hDelta : ∀ u v : V, wdist W u v ≤ (2 : ℝ) ^ logDelta)
    {Cβ cε : ℝ} (hCβ : 0 ≤ Cβ) (hcε : 0 < cε) (hcε1 : cε ≤ 1)
    (μ : PMF Ω) (S : Ω → Fin (logDelta + 1) → V → Bool)
    (β ε : Fin (logDelta + 1) → ℝ)
    (hcut : ∀ i : Fin (logDelta + 1),
      IsDistancePreservingCut W.graph W.weight (β i) (scaleParam logDelta i) (ε i) μ
        (fun ω ↦ S ω i))
    (hβ : ∀ i : Fin (logDelta + 1),
      β i ≤ Cβ * (Real.logb 2 (Fintype.card V : ℝ)) ^ 2 / scaleParam logDelta i)
    (hε : ∀ i : Fin (logDelta + 1),
      cε * scaleParam logDelta i / (Fintype.card V : ℝ) ≤ ε i)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hptop : p ≠ ⊤) :
    (∀ u v : V,
      wdist W u v / 4 ≤
        pmfExpect μ (fun ω ↦
          dist (characteristicEmbedding p (S ω) (scaleParam logDelta) u)
               (characteristicEmbedding p (S ω) (scaleParam logDelta) v)) ∧
      pmfExpect μ (fun ω ↦
          dist (characteristicEmbedding p (S ω) (scaleParam logDelta) u)
               (characteristicEmbedding p (S ω) (scaleParam logDelta) v)) ≤
        (2 + Cβ * (Real.logb 2 (Fintype.card V : ℝ)) ^ 2 *
          (Real.logb 2 ((Fintype.card V : ℝ) / cε) + 1)) * wdist W u v) ∧
    HasExpectedDistortion (wdist W) μ
      (fun ω v ↦ characteristicEmbedding p (S ω) (scaleParam logDelta) v)
      (4 * (2 + Cβ * (Real.logb 2 (Fintype.card V : ℝ)) ^ 2 *
        (Real.logb 2 ((Fintype.card V : ℝ) / cε) + 1))) := by
  have hp1 : 1 ≤ p := Fact.out
  have hnR : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
  have hcn : cε ≤ (Fintype.card V : ℝ) := by linarith
  have hB : 0 ≤ Cβ * (Real.logb 2 (Fintype.card V : ℝ)) ^ 2 := by positivity
  have hpair : ∀ u v : V,
      wdist W u v / 4 ≤
        pmfExpect μ (fun ω ↦
          dist (characteristicEmbedding p (S ω) (scaleParam logDelta) u)
               (characteristicEmbedding p (S ω) (scaleParam logDelta) v)) ∧
      pmfExpect μ (fun ω ↦
          dist (characteristicEmbedding p (S ω) (scaleParam logDelta) u)
               (characteristicEmbedding p (S ω) (scaleParam logDelta) v)) ≤
        (2 + Cβ * (Real.logb 2 (Fintype.card V : ℝ)) ^ 2 *
          (Real.logb 2 ((Fintype.card V : ℝ) / cε) + 1)) * wdist W u v := by
    intro u v
    have hlow := static_embedding_lower_bound W hW logDelta hDelta μ S
      (fun i a b hlt ↦ by
        rw [wdist_eq_vertexDist] at hlt
        exact ((isDistancePreservingCut_iff ..).mp (hcut i)).2.2 a b hlt)
      p hp1 hptop u v
    have hup := static_embedding_upper_bound_general W.graph W.weight W.weight_nonneg
      logDelta hB hcε hcn μ S β ε hcut hβ hε p hp1 hptop u v
    rw [← wdist_eq_vertexDist] at hup
    exact ⟨hlow.1.trans hlow.2, hup.1.trans hup.2⟩
  refine ⟨hpair, (hasExpectedDistortion_iff ..).mpr ?_⟩
  set U : ℝ := 2 + Cβ * (Real.logb 2 (Fintype.card V : ℝ)) ^ 2 *
    (Real.logb 2 ((Fintype.card V : ℝ) / cε) + 1)
  have hlog_ge0 : 0 ≤ Real.logb 2 ((Fintype.card V : ℝ) / cε) :=
    Real.logb_nonneg one_lt_two ((one_le_div hcε).mpr hcn)
  have hU_pos : 0 < U := by
    have : 0 ≤ Cβ * (Real.logb 2 (Fintype.card V : ℝ)) ^ 2 *
        (Real.logb 2 ((Fintype.card V : ℝ) / cε) + 1) := by positivity
    linarith
  refine ⟨4, U, (hasExpectedDistortionBounds_iff ..).mpr
    ⟨by norm_num, hU_pos, fun u v ↦ ?_⟩, le_rfl⟩
  have h := hpair u v
  exact ⟨by linarith [h.1], h.2⟩

/-- Unconditional static embedding combining Theorem 4.8 with Lemma 4.2
(`exists_distancePreservingCut`), achieving `O(log^2 n)` expected distortion into
`LpSpace p (logDelta + 1)`. -/
theorem static_embedding_from_bartal_cuts {V : Type*} [Fintype V]
    (W : SimpleGraph.WeightedGraph V) {maxW : ℝ} (hW : HasBoundedWeights W maxW)
    (hn : 2 ≤ Fintype.card V)
    (logDelta : ℕ) (hDelta : ∀ u v : V, wdist W u v ≤ (2 : ℝ) ^ logDelta)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hptop : p ≠ ⊤) :
    ∃ (Ω : Type) (_ : Fintype Ω) (μ : PMF Ω) (ρ : Ω → V → LpSpace p (logDelta + 1)),
      HasExpectedDistortion (wdist W) μ ρ
        (4 * (2 + 38 * Real.log (Fintype.card V : ℝ) *
          (Real.logb 2 ((Fintype.card V : ℝ) / (1 / 2)) + 1))) := by
  classical
  have hcut_ex : ∀ i : Fin (logDelta + 1),
      ∃ (Ωi : Type) (_ : Fintype Ωi) (μi : PMF Ωi) (Si : Ωi → V → Bool),
        IsDistancePreservingCut W.graph W.weight
          (38 * Real.log (Fintype.card V : ℝ) / scaleParam logDelta i)
          (scaleParam logDelta i) (scaleParam logDelta i / (2 * (Fintype.card V : ℝ))) μi Si :=
    fun i ↦ exists_distancePreservingCut W hn (scaleParam_pos logDelta i)
  let Ωi : Fin (logDelta + 1) → Type := fun i ↦ (hcut_ex i).choose
  let insti : ∀ i, Fintype (Ωi i) := fun i ↦ (hcut_ex i).choose_spec.choose
  let μi : ∀ i, PMF (Ωi i) := fun i ↦ (hcut_ex i).choose_spec.choose_spec.choose
  let Si : ∀ i, Ωi i → V → Bool := fun i ↦ (hcut_ex i).choose_spec.choose_spec.choose_spec.choose
  have hSi : ∀ i, IsDistancePreservingCut W.graph W.weight
      (38 * Real.log (Fintype.card V : ℝ) / scaleParam logDelta i)
      (scaleParam logDelta i) (scaleParam logDelta i / (2 * (Fintype.card V : ℝ))) (μi i) (Si i) :=
    fun i ↦ (hcut_ex i).choose_spec.choose_spec.choose_spec.choose_spec
  let Ω : Type := ∀ i : Fin (logDelta + 1), Ωi i
  let μ : PMF Ω := Cslib.Probability.PMF.pi μi
  let S : Ω → Fin (logDelta + 1) → V → Bool := fun ω i ↦ Si i (ω i)
  have hcut_joint : ∀ i : Fin (logDelta + 1),
      IsDistancePreservingCut W.graph W.weight
        (38 * Real.log (Fintype.card V : ℝ) / scaleParam logDelta i)
        (scaleParam logDelta i) (scaleParam logDelta i / (2 * (Fintype.card V : ℝ)))
        μ (fun ω ↦ S ω i) := by
    intro i
    have hprob_eq : ∀ u v : V,
        pmfProb μ (fun ω ↦ cutEvent (S ω i) u v) =
          pmfProb (μi i) (fun ωi ↦ cutEvent (Si i ωi) u v) := by
      intro u v
      have hmap : μ.map (fun ω : Ω ↦ ω i) = μi i := Cslib.Probability.PMF.pi_map_eval μi i
      calc
        pmfProb μ (fun ω ↦ cutEvent (S ω i) u v)
            = pmfProb (μ.map (fun ω : Ω ↦ ω i)) (fun ωi ↦ cutEvent (Si i ωi) u v) :=
              (pmfProb_map μ (fun ω : Ω ↦ ω i) (fun ωi ↦ cutEvent (Si i ωi) u v)).symm
        _ = pmfProb (μi i) (fun ωi ↦ cutEvent (Si i ωi) u v) := by rw [hmap]
    obtain ⟨h1, h2, h3⟩ := (isDistancePreservingCut_iff ..).mp (hSi i)
    rw [isDistancePreservingCut_iff]
    exact ⟨fun u v ↦ (hprob_eq u v).trans_le (h1 u v),
           fun u v hlt ↦ (hprob_eq u v).trans (h2 u v hlt),
           fun u v hgt ↦ (h3 u v hgt).trans_eq (hprob_eq u v).symm⟩
  have hp1 : 1 ≤ p := Fact.out
  have hnR : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
  have hB : 0 ≤ 38 * Real.log (Fintype.card V : ℝ) := by
    have : 0 ≤ Real.log (Fintype.card V : ℝ) := Real.log_nonneg (by linarith)
    positivity
  refine ⟨Ω, inferInstance, μ,
    fun ω v ↦ characteristicEmbedding p (S ω) (scaleParam logDelta) v,
    (hasExpectedDistortion_iff ..).mpr ?_⟩
  set U : ℝ := 2 + 38 * Real.log (Fintype.card V : ℝ) *
    (Real.logb 2 ((Fintype.card V : ℝ) / (1 / 2)) + 1)
  have hlog_nn : 0 ≤ Real.logb 2 ((Fintype.card V : ℝ) / (1 / 2)) :=
    Real.logb_nonneg one_lt_two (by linarith)
  have hU_pos : 0 < U := by
    have hnn : 0 ≤ 38 * Real.log (Fintype.card V : ℝ) *
        (Real.logb 2 ((Fintype.card V : ℝ) / (1 / 2)) + 1) := by positivity
    have hUeq : U = 2 + 38 * Real.log (Fintype.card V : ℝ) *
        (Real.logb 2 ((Fintype.card V : ℝ) / (1 / 2)) + 1) := rfl
    linarith
  refine ⟨4, U, (hasExpectedDistortionBounds_iff ..).mpr
    ⟨by norm_num, hU_pos, fun u v ↦ ?_⟩, le_rfl⟩
  have hlow := static_embedding_lower_bound W hW logDelta hDelta μ S
    (fun i a b hlt ↦ by
      rw [wdist_eq_vertexDist] at hlt
      exact ((isDistancePreservingCut_iff ..).mp (hcut_joint i)).2.2 a b hlt)
    p hp1 hptop u v
  have hup := static_embedding_upper_bound_general W.graph W.weight W.weight_nonneg
    logDelta hB (by norm_num : (0 : ℝ) < 1 / 2) (by linarith) μ S
    (fun i ↦ 38 * Real.log (Fintype.card V : ℝ) / scaleParam logDelta i)
    (fun i ↦ scaleParam logDelta i / (2 * (Fintype.card V : ℝ)))
    hcut_joint (fun _ ↦ le_rfl) (fun i ↦ by ring_nf; exact le_rfl) p hp1 hptop u v
  rw [← wdist_eq_vertexDist] at hup
  exact ⟨by linarith [hlow.1.trans hlow.2], hup.1.trans hup.2⟩

/-! ### Counterexample to Literal Claim 2 (`main.tex:939`) -/

private noncomputable def bernPMF (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : PMF Bool :=
  ⟨fun b ↦ ENNReal.ofReal (if b then q else 1 - q), by
    have hsum : (∑ b : Bool, ENNReal.ofReal (if b then q else 1 - q)) = 1 := by
      rw [Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true]
      rw [← ENNReal.ofReal_add hq0 (by linarith)]
      simp
    rw [← hsum]
    exact hasSum_fintype _⟩

private theorem bernPMF_prob_true (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    pmfProb (bernPMF q hq0 hq1) (fun b ↦ b = true) = q := by
  rw [pmfProb_eq_sum_ite, Fintype.sum_bool]
  simp only [↓reduceIte, Bool.false_eq_true, add_zero]
  unfold bernPMF
  exact ENNReal.toReal_ofReal hq0

private noncomputable def completeUnitGraph (n : ℕ) (hn : 0 < n) :
    SimpleGraph.WeightedGraph (Fin n) where
  graph := ⊤
  weight := fun _ ↦ 1
  weight_pos := fun _ _ _ ↦ zero_lt_one
  connected := by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact SimpleGraph.connected_top

private theorem completeUnitGraph_wdist {n : ℕ} {hn : 0 < n} {u v : Fin n} (hne : u ≠ v) :
    wdist (completeUnitGraph n hn) u v = 1 := by
  set Wg := completeUnitGraph n hn
  refine le_antisymm ?_ ?_
  · exact (wdist_adj_le Wg hne).trans_eq rfl
  · exact one_le_wdist_of_ne (maxW := 1)
      ((hasBoundedWeights_iff Wg 1).mpr fun _ _ _ ↦ ⟨le_rfl, le_rfl⟩) hne

private theorem uniformCut_ne_prob {n : ℕ} {u v : Fin n} (hne : u ≠ v) :
    pmfProb (Cslib.Probability.PMF.uniformOfFintype (Fin n → Bool)) (fun f ↦ cutEvent f u v) =
      1 / 2 := by
  have h1 : pmfProb (Cslib.Probability.PMF.uniformOfFintype (Fin n → Bool)) (fun f ↦ f u ≠ f v) =
      pmfProb (Cslib.Probability.PMF.uniformOfFintype (Fin n → Bool)) (fun f ↦ f u = f v) := by
    rw [pmfProb_eq_sum_ite, pmfProb_eq_sum_ite]
    let flip : (Fin n → Bool) ≃ (Fin n → Bool) :=
      { toFun := fun f ↦ Function.update f u (!f u)
        invFun := fun f ↦ Function.update f u (!f u)
        left_inv := fun f ↦ by
          funext k
          by_cases hk : k = u
          · subst hk; simp
          · simp [hk]
        right_inv := fun f ↦ by
          funext k
          by_cases hk : k = u
          · subst hk; simp
          · simp [hk] }
    refine Fintype.sum_equiv flip _ _ fun f ↦ ?_
    have hiff : (f u ≠ f v) ↔ (flip f u = flip f v) := by
      simp only [flip, Equiv.coe_fn_mk, Function.update_self, Function.update_of_ne hne.symm]
      cases f u <;> cases f v <;> decide
    by_cases h : f u ≠ f v
    · simp [h, hiff.mp h, Cslib.Probability.PMF.uniformOfFintype_apply]
    · simp [h, mt hiff.mpr h]
  have hadd := pmfProb_add_compl (Cslib.Probability.PMF.uniformOfFintype (Fin n → Bool))
    (fun f ↦ f u ≠ f v)
  have hnot : (fun f : Fin n → Bool ↦ ¬ (f u ≠ f v)) = (fun f : Fin n → Bool ↦ f u = f v) :=
    funext fun f ↦ propext not_not
  rw [hnot] at hadd
  change pmfProb (Cslib.Probability.PMF.uniformOfFintype (Fin n → Bool)) (fun f ↦ f u ≠ f v) = 1 / 2
  linarith

/-- Counterexample to the literal `O(log^2 n)` bound in Claim 2 (`main.tex:939`) under the
hypotheses of Theorem 4.8 (`main.tex:724`): for every candidate constant `C > 0`, there exist a
unit-weight connected graph `W` on `n = 2^k` vertices (`n ≥ 2`), `Δ = n ≥ diam(W)`, and valid
`(β_i, R_i, ε_i)`-distance preserving cuts with `β_i = (log_2 n)^2 / R_i` and `ε_i = R_i / n`
such that `E[‖ρ(u) - ρ(v)‖_1] > C * (log_2 n)^2 * d_G(u, v)` for a pair `u ≠ v`.
This reflects that Claim 2's proof (`main.tex:1034, 1042`) and Theorem 4.8 (`main.tex:730`)
yield `O(log^3 n)` rather than `O(log^2 n)`. -/
theorem claim2_literal_counterexample (C : ℝ) :
    ∃ (n : ℕ) (logDelta : ℕ) (W : SimpleGraph.WeightedGraph (Fin n))
      (Ω : Type) (_ : Fintype Ω) (μ : PMF Ω) (S : Ω → Fin (logDelta + 1) → Fin n → Bool)
      (u v : Fin n),
      2 ≤ n ∧
      HasBoundedWeights W 1 ∧
      (∀ x y : Fin n, wdist W x y ≤ (2 : ℝ) ^ logDelta) ∧
      (∀ i : Fin (logDelta + 1),
        IsDistancePreservingCut W.graph W.weight
          ((Real.logb 2 (n : ℝ)) ^ 2 / scaleParam logDelta i)
          (scaleParam logDelta i) (scaleParam logDelta i / (n : ℝ)) μ (fun ω ↦ S ω i)) ∧
      C * (Real.logb 2 (n : ℝ)) ^ 2 * wdist W u v <
        pmfExpect μ (fun ω ↦
          dist (characteristicEmbedding 1 (S ω) (scaleParam logDelta) u)
               (characteristicEmbedding 1 (S ω) (scaleParam logDelta) v)) := by
  classical
  let t : ℕ := max 6 (Nat.ceil (max C 0) + 4)
  have ht6 : 6 ≤ t := le_max_left _ _
  have htC : C < (2 * t : ℝ) := by
    have h1 : (Nat.ceil (max C 0) : ℝ) + 4 ≤ (t : ℝ) := by
      exact_mod_cast le_max_right 6 (Nat.ceil (max C 0) + 4)
    have h2 : max C 0 ≤ (Nat.ceil (max C 0) : ℝ) := Nat.le_ceil _
    linarith [le_max_left C 0]
  let k : ℕ := 2 ^ t
  have h4t_le_k : 4 * t ≤ k := by
    have hind : ∀ m : ℕ, 6 ≤ m → 4 * m ≤ 2 ^ m := by
      intro m hm
      induction m with
      | zero => omega
      | succ m ih =>
        by_cases hm6 : 6 ≤ m
        · have := ih hm6
          rw [pow_succ]
          omega
        · have hm5 : m = 5 := by omega
          subst hm5
          norm_num
    exact hind t ht6
  have hk2 : 2 ≤ k := by omega
  let n : ℕ := 2 ^ k
  have hn2 : 2 ≤ n := by
    have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    simpa using this
  have hn_pos : 0 < n := by omega
  have hlogb_n : Real.logb 2 (n : ℝ) = (k : ℝ) := by
    have hcast : (n : ℝ) = (2 : ℝ) ^ k := by simp [n]
    rw [hcast, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  let W : SimpleGraph.WeightedGraph (Fin n) := completeUnitGraph n hn_pos
  have hW_bd : HasBoundedWeights W 1 :=
    (hasBoundedWeights_iff W 1).mpr fun _ _ _ ↦ ⟨le_rfl, le_rfl⟩
  have hW_diam : ∀ x y : Fin n, wdist W x y ≤ (2 : ℝ) ^ k := by
    intro x y
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    by_cases hxy : x = y
    · rw [hxy, wdist_self]; linarith
    · rw [completeUnitGraph_wdist hxy]; exact h1
  -- For `i ≥ 2 * t + 1`, `scaleParam k i ≥ 2^(2t) = k^2`, so `q i = k^2 / R_i ∈ [0, 1]`.
  have hq_le_one : ∀ i : Fin (k + 1), 2 * t + 1 ≤ i.val →
      (k : ℝ) ^ 2 / scaleParam k i ≤ 1 := by
    intro i hi
    have hRpos := scaleParam_pos k i
    rw [div_le_one hRpos]
    have hpow : (2 : ℝ) ^ (2 * t) ≤ scaleParam k i := by
      rw [scaleParam_eq_pow_nat (by omega)]
      have hle : 2 * t ≤ i.val - 1 := by omega
      exact pow_le_pow_right₀ (by norm_num) hle
    have hk2eq : (k : ℝ) ^ 2 = (2 : ℝ) ^ (2 * t) := by
      have : (k : ℝ) = (2 : ℝ) ^ t := by simp [k]
      rw [this, ← pow_mul, mul_comm]
    linarith
  let factorPMF : Fin (k + 1) → PMF Bool := fun i ↦
    if h : 2 * t + 1 ≤ i.val then
      bernPMF ((k : ℝ) ^ 2 / scaleParam k i)
        (div_nonneg (sq_nonneg _) (scaleParam_pos k i).le) (hq_le_one i h)
    else PMF.pure false
  let Ω : Type := (Fin n → Bool) × (Fin (k + 1) → Bool)
  let μ₀ : PMF (Fin n → Bool) := Cslib.Probability.PMF.uniformOfFintype (Fin n → Bool)
  let μ₁ : PMF (Fin (k + 1) → Bool) := Cslib.Probability.PMF.pi factorPMF
  let μ : PMF Ω := μ₀.bind fun f ↦ μ₁.map fun g ↦ (f, g)
  let u₀ : Fin n := ⟨0, hn_pos⟩
  let v₀ : Fin n := ⟨1, by omega⟩
  have huv_ne : u₀ ≠ v₀ := by intro h; simp [u₀, v₀] at h
  let S : Ω → Fin (k + 1) → Fin n → Bool := fun ω i x ↦
    if i.val = 0 then ω.1 x
    else if 2 * t + 1 ≤ i.val then (x == u₀) && ω.2 i
    else false
  have hmap_fst : μ.map Prod.fst = μ₀ := by
    dsimp only [μ]
    rw [PMF.map_bind]
    have hinner : ∀ f : Fin n → Bool,
        (μ₁.map fun g ↦ (f, g)).map Prod.fst = PMF.pure f := fun f ↦ by
      rw [PMF.map_comp]
      change μ₁.map (fun _ ↦ f) = PMF.pure f
      ext x
      rw [PMF.map_apply, PMF.pure_apply]
      by_cases hxf : x = f
      · subst hxf
        simp only [↓reduceIte, tsum_fintype]
        exact μ₁.tsum_coe ▸ (tsum_fintype _).symm
      · simp only [hxf, ↓reduceIte, tsum_fintype, Finset.sum_const_zero]
    simp_rw [hinner]
    exact PMF.bind_pure μ₀
  have hmap_snd : μ.map Prod.snd = μ₁ := by
    dsimp only [μ]
    rw [PMF.map_bind]
    have hinner : ∀ f : Fin n → Bool,
        (μ₁.map fun g ↦ (f, g)).map Prod.snd = μ₁ := fun f ↦ by
      rw [PMF.map_comp]
      exact PMF.map_id μ₁
    simp_rw [hinner]
    ext g
    rw [PMF.bind_apply, ENNReal.tsum_mul_right, μ₀.tsum_coe, one_mul]
  have hcut_prob_0 : ∀ x y : Fin n, x ≠ y →
      pmfProb μ (fun ω ↦ cutEvent (S ω ⟨0, Nat.zero_lt_succ k⟩) x y) = 1 / 2 := by
    intro x y hxy
    have hrew : (fun ω : Ω ↦ cutEvent (S ω ⟨0, Nat.zero_lt_succ k⟩) x y) =
        fun ω : Ω ↦ cutEvent (Prod.fst ω) x y := by
      funext ω; simp [S]
    rw [hrew, ← pmfProb_map μ Prod.fst (fun f ↦ cutEvent f x y), hmap_fst]
    exact uniformCut_ne_prob hxy
  have hcut_prob_hi : ∀ (i : Fin (k + 1)) (hi : 2 * t + 1 ≤ i.val) (x y : Fin n),
      pmfProb μ (fun ω ↦ cutEvent (S ω i) x y) =
        if (x = u₀ ∧ y ≠ u₀) ∨ (x ≠ u₀ ∧ y = u₀) then (k : ℝ) ^ 2 / scaleParam k i else 0 := by
    intro i hi x y
    have hi0 : i.val ≠ 0 := by omega
    by_cases hcond : (x = u₀ ∧ y ≠ u₀) ∨ (x ≠ u₀ ∧ y = u₀)
    · simp only [hcond, ↓reduceIte]
      have hrew : (fun ω : Ω ↦ cutEvent (S ω i) x y) = fun ω : Ω ↦ ω.2 i = true := by
        funext ω
        apply propext
        rw [cutEvent_iff]
        dsimp only [S]
        simp only [hi0, hi, ↓reduceIte]
        rcases hcond with ⟨rfl, hy⟩ | ⟨hx, rfl⟩
        · have hyb : (y == u₀) = false := beq_false_of_ne hy
          simp [hyb]
        · have hxb : (x == u₀) = false := beq_false_of_ne hx
          simp only [hxb, beq_self_eq_true, Bool.false_and, Bool.true_and]
          cases ω.2 i <;> decide
      rw [hrew, ← pmfProb_map μ (fun ω : Ω ↦ ω.2 i) (fun b ↦ b = true)]
      have hcoord : μ.map (fun ω : Ω ↦ ω.2 i) = factorPMF i := by
        have hcomp : (fun ω : Ω ↦ ω.2 i) = (fun g : Fin (k + 1) → Bool ↦ g i) ∘ Prod.snd := rfl
        rw [hcomp, ← PMF.map_comp, hmap_snd]
        exact Cslib.Probability.PMF.pi_map_eval factorPMF i
      rw [hcoord]
      dsimp only [factorPMF]
      simp only [hi, ↓reduceDIte]
      exact bernPMF_prob_true _ _ _
    · simp only [hcond, ↓reduceIte]
      refine pmfProb_eq_zero_of_forall_not μ fun ω _ hc ↦ ?_
      rw [cutEvent_iff] at hc
      dsimp only [S] at hc
      simp only [hi0, hi, ↓reduceIte] at hc
      by_cases hx : x = u₀
      · have hy : y = u₀ := by tauto
        subst hx hy; exact hc rfl
      · have hy : y ≠ u₀ := by tauto
        have hxb : (x == u₀) = false := beq_false_of_ne hx
        have hyb : (y == u₀) = false := beq_false_of_ne hy
        simp [hxb, hyb] at hc
  have hcuts : ∀ i : Fin (k + 1),
      IsDistancePreservingCut W.graph W.weight
        ((Real.logb 2 (n : ℝ)) ^ 2 / scaleParam k i)
        (scaleParam k i) (scaleParam k i / (n : ℝ)) μ (fun ω ↦ S ω i) := by
    intro i
    rw [hlogb_n, isDistancePreservingCut_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro x y
      by_cases hxy : x = y
      · subst hxy
        have hp0 : pmfProb μ (fun ω ↦ cutEvent (S ω i) x x) = 0 :=
          pmfProb_eq_zero_of_forall_not μ fun _ _ h ↦ h rfl
        rw [hp0, SimpleGraph.vertexDist_self W.weight_nonneg, mul_zero]
      · have hd1 : SimpleGraph.vertexDist W.graph W.weight x y = 1 := by
          rw [← wdist_eq_vertexDist]; exact completeUnitGraph_wdist hxy
        rw [hd1, mul_one]
        by_cases hi0 : i.val = 0
        · have hi_eq : i = ⟨0, Nat.zero_lt_succ k⟩ := Fin.ext hi0
          rw [hi_eq, hcut_prob_0 x y hxy, scaleParam_zero]
          have hk4 : (4 : ℝ) ≤ (k : ℝ) ^ 2 := by
            have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
            nlinarith
          linarith
        · by_cases hi : 2 * t + 1 ≤ i.val
          · rw [hcut_prob_hi i hi x y]
            split_ifs
            · exact le_rfl
            · exact div_nonneg (sq_nonneg _) (scaleParam_pos k i).le
          · have hp0 : pmfProb μ (fun ω ↦ cutEvent (S ω i) x y) = 0 :=
              pmfProb_eq_zero_of_forall_not μ fun ω _ hc ↦ by
                rw [cutEvent_iff] at hc
                dsimp only [S] at hc
                simp only [hi0, hi, ↓reduceIte] at hc
                exact hc rfl
            rw [hp0]
            exact div_nonneg (sq_nonneg _) (scaleParam_pos k i).le
    · intro x y hlt
      by_cases hxy : x = y
      · subst hxy
        exact pmfProb_eq_zero_of_forall_not μ fun _ _ h ↦ h rfl
      · exfalso
        have hd1 : SimpleGraph.vertexDist W.graph W.weight x y = 1 := by
          rw [← wdist_eq_vertexDist]; exact completeUnitGraph_wdist hxy
        rw [hd1] at hlt
        have hR_le_n : scaleParam k i ≤ (n : ℝ) := by
          have h1 : scaleParam k i ≤ (2 : ℝ) ^ k := by
            by_cases hi0 : i.val = 0
            · have : i = ⟨0, Nat.zero_lt_succ k⟩ := Fin.ext hi0
              rw [this, scaleParam_zero]
              linarith [one_le_pow₀ (show (1 : ℝ) ≤ 2 by norm_num) (n := k)]
            · rw [scaleParam_eq_pow_nat (by omega)]
              exact pow_le_pow_right₀ (by norm_num) (by omega)
          have hcast : (n : ℝ) = (2 : ℝ) ^ k := by simp [n]
          linarith
        have hdiv : scaleParam k i / (n : ℝ) ≤ 1 :=
          (div_le_one (by exact_mod_cast hn_pos)).mpr hR_le_n
        linarith
    · intro x y hgt
      by_cases hxy : x = y
      · exfalso
        rw [hxy, SimpleGraph.vertexDist_self W.weight_nonneg] at hgt
        linarith [scaleParam_pos k i]
      · have hd1 : SimpleGraph.vertexDist W.graph W.weight x y = 1 := by
          rw [← wdist_eq_vertexDist]; exact completeUnitGraph_wdist hxy
        rw [hd1] at hgt
        have hi0 : i.val = 0 := by
          by_contra hne0
          have hge1 : (1 : ℝ) ≤ scaleParam k i := by
            rw [scaleParam_eq_pow_nat (by omega)]
            exact one_le_pow₀ (by norm_num)
          linarith
        have hi_eq : i = ⟨0, Nat.zero_lt_succ k⟩ := Fin.ext hi0
        rw [hi_eq]
        exact (hcut_prob_0 x y hxy).ge
  refine ⟨n, k, W, Ω, inferInstance, μ, S, u₀, v₀, hn2, hW_bd, hW_diam, hcuts, ?_⟩
  -- Compute exact expected `ℓ_1` distance between `u₀ = 0` and `v₀ = 1`.
  have hdist_eq : ∀ ω : Ω,
      dist (characteristicEmbedding 1 (S ω) (scaleParam k) u₀)
           (characteristicEmbedding 1 (S ω) (scaleParam k) v₀) =
        ∑ i : Fin (k + 1), if cutEvent (S ω i) u₀ v₀ then scaleParam k i else 0 := by
    intro ω
    rw [dist_lpSpace_one_eq_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact abs_characteristicEmbedding_sub 1 (S ω) (fun j ↦ (scaleParam_pos k j).le) u₀ v₀ i
  simp_rw [hdist_eq]
  rw [pmfExpect_sum]
  have hterm : ∀ i : Fin (k + 1),
      pmfExpect μ (fun ω ↦ if cutEvent (S ω i) u₀ v₀ then scaleParam k i else 0) =
        scaleParam k i * pmfProb μ (fun ω ↦ cutEvent (S ω i) u₀ v₀) :=
    fun i ↦ pmfExpect_ite_const μ (fun ω ↦ cutEvent (S ω i) u₀ v₀) (scaleParam k i)
  simp_rw [hterm]
  let high : Finset (Fin (k + 1)) := Finset.univ.filter fun i : Fin (k + 1) ↦ 2 * t + 1 ≤ i.val
  have hsum_ge : ∑ i ∈ high, scaleParam k i * pmfProb μ (fun ω ↦ cutEvent (S ω i) u₀ v₀) ≤
      ∑ i : Fin (k + 1), scaleParam k i * pmfProb μ (fun ω ↦ cutEvent (S ω i) u₀ v₀) :=
    Finset.sum_le_univ_sum_of_nonneg fun i ↦
      mul_nonneg (scaleParam_pos k i).le (pmfProb_nonneg μ _)
  have hhigh_eval : ∑ i ∈ high, scaleParam k i * pmfProb μ (fun ω ↦ cutEvent (S ω i) u₀ v₀) =
      (high.card : ℝ) * (k : ℝ) ^ 2 := by
    have hconst : ∀ i ∈ high,
        scaleParam k i * pmfProb μ (fun ω ↦ cutEvent (S ω i) u₀ v₀) = (k : ℝ) ^ 2 := by
      intro i hi
      have hge : 2 * t + 1 ≤ i.val := (Finset.mem_filter.mp hi).2
      rw [hcut_prob_hi i hge u₀ v₀]
      have hcond : (u₀ = u₀ ∧ v₀ ≠ u₀) ∨ (u₀ ≠ u₀ ∧ v₀ = u₀) := Or.inl ⟨rfl, huv_ne.symm⟩
      split_ifs
      · have hRpos := scaleParam_pos k i
        field_simp
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  have hcard : k - 2 * t ≤ high.card := by
    have hinj : (Finset.Ico (2 * t + 1) (k + 1)).card ≤ high.card := by
      refine Finset.card_le_card_of_injOn (fun m ↦ if h : m < k + 1 then ⟨m, h⟩ else ⟨0, by omega⟩)
        (fun m hm ↦ ?_) (fun m₁ hm₁ m₂ hm₂ heq ↦ ?_)
      · rw [Finset.mem_coe] at hm ⊢
        have hlt : m < k + 1 := (Finset.mem_Ico.mp hm).2
        have hge : 2 * t + 1 ≤ m := (Finset.mem_Ico.mp hm).1
        simp only [hlt, ↓reduceDIte, high, Finset.mem_filter, Finset.mem_univ, true_and, hge]
      · rw [Finset.mem_coe] at hm₁ hm₂
        have hlt₁ : m₁ < k + 1 := (Finset.mem_Ico.mp hm₁).2
        have hlt₂ : m₂ < k + 1 := (Finset.mem_Ico.mp hm₂).2
        simp only [hlt₁, hlt₂, ↓reduceDIte, Fin.mk.injEq] at heq
        exact heq
    rw [Nat.card_Ico] at hinj
    omega
  have hcardR : (2 * t : ℝ) ≤ (high.card : ℝ) := by
    have : 2 * t ≤ high.card := by omega
    exact_mod_cast this
  rw [hlogb_n, completeUnitGraph_wdist huv_ne, mul_one]
  have hk2_pos : (0 : ℝ) < (k : ℝ) ^ 2 := by
    have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    positivity
  have hstrict : C * (k : ℝ) ^ 2 < (high.card : ℝ) * (k : ℝ) ^ 2 :=
    mul_lt_mul_of_pos_right (lt_of_lt_of_le htC hcardR) hk2_pos
  linarith

end Papers.arxiv_2406_17210
