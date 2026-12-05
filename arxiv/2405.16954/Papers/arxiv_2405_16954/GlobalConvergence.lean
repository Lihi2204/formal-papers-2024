module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junwen Qiu, Bohao Ma, Andre Milzarek,
   "Convergence of SGD with momentum in the nonconvex case: A time window-based analysis",
   arXiv:2405.16954, https://arxiv.org/abs/2405.16954. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_16954.ApproxDescent

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Global Subsequential Convergence (`arXiv:2405.16954`)

This module formalizes Subsection 4.1 (`sec:subsequential`, `Prop:convergence`) of Junwen Qiu, Bohao
Ma, and Andre Milzarek, *Convergence of SGD with momentum in the nonconvex setting: A time
window-based analysis*, `arXiv:2405.16954` (2024):

1. **Error tail (`tailError`) and block membership helpers**: normalized aggregated error tails
   `u_k(ω) = (8 / ((1 - λ) * T)) * ∑' i, s_{k+i}(ω)^2` and time-window membership helpers.
2. **Global convergence (`Prop:convergence`)**: for `λ ∈ [0, 1)`, `ν ≥ 0`, and basic step sizes
   (`IsBasicStepSize α`), `d_k → 0`, `‖x^k - z^k‖ → 0`, `‖∇f(x^k)‖ → 0`, `‖∇f(z^k)‖ → 0`, and
   both `f(x^k)` and `f(z^k)` converge almost surely to a measurable random variable
   `fStar : Ω → ℝ`.

## Main declarations

* `Papers.arxiv_2405_16954.tailError`: normalized aggregated stochastic error tail `u_k`.
* `Papers.arxiv_2405_16954.exists_ge_mem_windowSet_of_lt`,
  `Papers.arxiv_2405_16954.norm_sub_windowIndex_le_of_le`: time-window index block lookup.
* `Papers.arxiv_2405_16954.global_convergence_pathwise`,
  `Papers.arxiv_2405_16954.global_convergence`: pathwise and almost-sure global convergence
  (`Prop:convergence`).

## Source correspondence

* `\label{Prop:convergence}` (`sgdm.tex`, lines 673–728):
  `global_convergence_pathwise`, `global_convergence`.

## Formalization Notes

None for `Prop:convergence`; the proof uses `approx_descent_unified` (`meritFirst`) so that all
`λ ∈ [0, 1)` and `ν ≥ 0` are covered uniformly.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2405_16954

section GlobalConvergenceHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Normalized tail of squared aggregated stochastic errors
`u_k(ω) = (8 / ((1 - λ) * T)) * ∑' i, s_{k + i}(ω)^2`. -/
def tailError {Ω : Type*} (lam T : ℝ) (α : ℕ → ℝ) (e : ℕ → Ω → E) (k : ℕ) (ω : Ω) : ℝ :=
  (8 / ((1 - lam) * T)) * ∑' i : ℕ, aggError α T e (k + i) ω ^ 2

/-- Definitional unfolding of `tailError`. -/
lemma tailError_def {Ω : Type*} (lam T : ℝ) (α : ℕ → ℝ) (e : ℕ → Ω → E) (k : ℕ) (ω : Ω) :
    tailError lam T α e k ω =
      (8 / ((1 - lam) * T)) * ∑' i : ℕ, aggError α T e (k + i) ω ^ 2 := by
  rfl

/-- Nonnegativity of `tailError` when `lam < 1` and `0 < T`. -/
lemma tailError_nonneg {Ω : Type*} {lam T : ℝ} (hlam : lam < 1) (hT : 0 < T)
    (α : ℕ → ℝ) (e : ℕ → Ω → E) (k : ℕ) (ω : Ω) :
    0 ≤ tailError lam T α e k ω := by
  rw [tailError_def]
  have h1lam : 0 < 1 - lam := sub_pos.mpr hlam
  exact mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ sq_nonneg _)

/-- One-step difference identity for `tailError` when `aggError α T e · ω ^ 2` is summable:
`tailError lam T α e k ω - tailError lam T α e (k + 1) ω = (8 / ((1 - lam) * T)) * s_k(ω)^2`. -/
lemma tailError_sub_succ {Ω : Type*} (lam T : ℝ) (α : ℕ → ℝ) (e : ℕ → Ω → E)
    {k : ℕ} {ω : Ω} (hsum : Summable fun j : ℕ ↦ aggError α T e j ω ^ 2) :
    tailError lam T α e k ω - tailError lam T α e (k + 1) ω =
      (8 / ((1 - lam) * T)) * aggError α T e k ω ^ 2 := by
  have hshift' : Summable fun i : ℕ ↦ aggError α T e (i + k) ω ^ 2 :=
    (summable_nat_add_iff k).mpr hsum
  have hshift : Summable fun i : ℕ ↦ aggError α T e (k + i) ω ^ 2 :=
    hshift'.congr fun i ↦ by rw [add_comm]
  have hsplit := hshift.tsum_eq_zero_add
  have heq : (∑' i : ℕ, aggError α T e (k + (i + 1)) ω ^ 2) =
      ∑' i : ℕ, aggError α T e (k + 1 + i) ω ^ 2 := by
    congr 1; ext i; rw [add_assoc, add_comm 1 i, ← add_assoc]
  rw [tailError_def, tailError_def, hsplit, Nat.add_zero, heq]
  ring

/-- Convergence `tailError lam T α e k ω → 0` as `k → ∞` whenever `s_j(ω)^2` is summable. -/
lemma tendsto_tailError_zero {Ω : Type*} (lam T : ℝ) (α : ℕ → ℝ) (e : ℕ → Ω → E)
    {ω : Ω} (hsum : Summable fun j : ℕ ↦ aggError α T e j ω ^ 2) :
    Tendsto (fun k : ℕ ↦ tailError lam T α e k ω) atTop (𝓝 0) := by
  have htail : Tendsto (fun k : ℕ ↦ ∑' i : ℕ, aggError α T e (k + i) ω ^ 2) atTop (𝓝 0) := by
    have heq : (fun k : ℕ ↦ ∑' i : ℕ, aggError α T e (k + i) ω ^ 2) =
        fun k ↦ (∑' j : ℕ, aggError α T e j ω ^ 2) -
          ∑ j ∈ Finset.range k, aggError α T e j ω ^ 2 := by
      ext k
      have h1 := hsum.sum_add_tsum_nat_add k
      have h2 : ∑' i : ℕ, aggError α T e (i + k) ω ^ 2 =
          ∑' i : ℕ, aggError α T e (k + i) ω ^ 2 := by
        congr 1; ext i; rw [add_comm]
      linarith
    rw [heq]
    have hlim : Tendsto (fun k : ℕ ↦ (∑' j : ℕ, aggError α T e j ω ^ 2) -
        ∑ j ∈ Finset.range k, aggError α T e j ω ^ 2) atTop
        (𝓝 ((∑' j : ℕ, aggError α T e j ω ^ 2) - ∑' j : ℕ, aggError α T e j ω ^ 2)) :=
      tendsto_const_nhds.sub hsum.hasSum.tendsto_sum_nat
    rw [sub_self] at hlim
    exact hlim
  simpa only [tailError_def, mul_zero] using htail.const_mul (8 / ((1 - lam) * T))

/-- If `windowIndex α T K < t`, then `t` belongs to `windowSet α T k` for some `k ≥ K`. -/
lemma exists_ge_mem_windowSet_of_lt {α : ℕ → ℝ} {T : ℝ} {K t : ℕ}
    (ht : windowIndex α T K < t) :
    ∃ k ≥ K, t ∈ windowSet α T k := by
  by_cases ht1 : 1 < t
  · obtain ⟨k, ⟨_, hk_mem⟩, _⟩ := exists_unique_mem_windowSet α T ht1
    refine ⟨k, ?_, hk_mem⟩
    rw [mem_windowSet_iff] at hk_mem
    by_contra hlt
    have hkK : k + 1 ≤ K := by omega
    have hle : windowIndex α T (k + 1) ≤ windowIndex α T K :=
      (windowIndex_strictMono α T).monotone hkK
    omega
  · have ht_pos : 0 < t := (Nat.zero_le (windowIndex α T K)).trans_lt ht
    have ht_eq : t = 1 := by omega
    have hK0 : K = 0 := by
      by_contra hne
      have h1K : 1 ≤ K := Nat.pos_of_ne_zero hne
      have hle : 1 ≤ windowIndex α T K := h1K.trans (le_windowIndex α T K)
      omega
    subst hK0 ht_eq
    refine ⟨0, le_rfl, ?_⟩
    rw [mem_windowSet_iff, windowIndex_zero, windowIndex_one]
    exact ⟨zero_lt_one, le_rfl⟩

/-- If `windowIndex α T K ≤ t`, there is `k ≥ K` such that `‖x t - x (windowIndex α T k)‖ ≤
windowDiam α T lam x k`. -/
lemma norm_sub_windowIndex_le_of_le {α : ℕ → ℝ} {T lam : ℝ} (x : ℕ → E) {K t : ℕ}
    (ht : windowIndex α T K ≤ t) :
    ∃ k ≥ K, ‖x t - x (windowIndex α T k)‖ ≤ windowDiam α T lam x k := by
  rcases eq_or_lt_of_le ht with rfl | hlt
  · refine ⟨K, le_rfl, ?_⟩
    simpa only [sub_self, norm_zero] using windowDiam_nonneg α T lam x K
  · obtain ⟨k, hkK, hk_mem⟩ := exists_ge_mem_windowSet_of_lt hlt
    exact ⟨k, hkK, norm_sub_windowIndex_le_windowDiam α T lam x hk_mem⟩

private lemma tendsto_auxZ_sub_self_zero_of_windowDiam {α : ℕ → ℝ} {T lam : ℝ}
    (hlam : lam ∈ Set.Ico (0 : ℝ) 1) (x : ℕ → E)
    (hd : Tendsto (fun k ↦ windowDiam α T lam x k) atTop (𝓝 0)) :
    Tendsto (fun t ↦ ‖x t - auxZ lam x t‖) atTop (𝓝 0) := by
  by_cases hlam0 : lam = 0
  · subst hlam0
    simpa only [auxZ_zero, sub_self, norm_zero] using tendsto_const_nhds
  · have h1lam : 0 < 1 - lam := sub_pos.mpr hlam.2
    have hblock : ∀ k ≥ 1, ∀ m ∈ windowSet α T k,
        ‖x m - auxZ lam x m‖ ≤ (2 * lam / (1 - lam)) * windowDiam α T lam x k := by
      intro k hk m hm
      have hmem := (mem_windowSet_iff α T k m).mp hm
      set g := windowIndex α T k
      have hm_le : ‖x m - x g‖ ≤ windowDiam α T lam x k :=
        norm_sub_windowIndex_le_windowDiam α T lam x hm
      have hm1_le : ‖x (m - 1) - x g‖ ≤ windowDiam α T lam x k := by
        rcases eq_or_lt_of_le (by omega : g ≤ m - 1) with heq | hlt
        · rw [← heq, sub_self, norm_zero]
          exact windowDiam_nonneg α T lam x k
        · exact norm_sub_windowIndex_le_windowDiam α T lam x
            ((mem_windowSet_iff α T k (m - 1)).mpr ⟨hlt, by omega⟩)
      have hdiff : ‖x m - x (m - 1)‖ ≤ 2 * windowDiam α T lam x k := by
        calc ‖x m - x (m - 1)‖
            = ‖(x m - x g) - (x (m - 1) - x g)‖ := by rw [sub_sub_sub_cancel_right]
          _ ≤ ‖x m - x g‖ + ‖x (m - 1) - x g‖ := norm_sub_le _ _
          _ ≤ windowDiam α T lam x k + windowDiam α T lam x k := add_le_add hm_le hm1_le
          _ = 2 * windowDiam α T lam x k := by ring
      have hid := auxZ_sub_self hlam.2.ne x m
      rw [norm_sub_rev, hid, norm_smul, Real.norm_of_nonneg (div_nonneg hlam.1 h1lam.le)]
      calc (lam / (1 - lam)) * ‖x m - x (m - 1)‖
          ≤ (lam / (1 - lam)) * (2 * windowDiam α T lam x k) :=
            mul_le_mul_of_nonneg_left hdiff (div_nonneg hlam.1 h1lam.le)
        _ = (2 * lam / (1 - lam)) * windowDiam α T lam x k := by ring
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hlim : Tendsto (fun k ↦ (2 * lam / (1 - lam)) * windowDiam α T lam x k) atTop (𝓝 0) := by
      simpa only [mul_zero] using hd.const_mul (2 * lam / (1 - lam))
    obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hε))
    refine ⟨windowIndex α T (max K₀ 1) + 1, fun t ht ↦ ?_⟩
    obtain ⟨k, hk_ge, hk_mem⟩ := exists_ge_mem_windowSet_of_lt (Nat.lt_of_succ_le ht)
    have hk1 : 1 ≤ k := (le_max_right K₀ 1).trans hk_ge
    have hkK₀ : K₀ ≤ k := (le_max_left K₀ 1).trans hk_ge
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    exact (hblock k hk1 t hk_mem).trans_lt (hK₀ k hkK₀)

private lemma tendsto_sub_prev_zero_of_windowDiam {α : ℕ → ℝ} {T lam : ℝ} (x : ℕ → E)
    (hd : Tendsto (fun k ↦ windowDiam α T lam x k) atTop (𝓝 0)) :
    Tendsto (fun t ↦ ‖x t - x (t - 1)‖) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlim : Tendsto (fun k ↦ 2 * windowDiam α T lam x k) atTop (𝓝 0) := by
    simpa only [mul_zero] using hd.const_mul 2
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hε))
  refine ⟨windowIndex α T (max K₀ 1) + 1, fun t ht ↦ ?_⟩
  obtain ⟨k, hk_ge, hk_mem⟩ := exists_ge_mem_windowSet_of_lt (Nat.lt_of_succ_le ht)
  have hkK₀ : K₀ ≤ k := (le_max_left K₀ 1).trans hk_ge
  have hmem := (mem_windowSet_iff α T k t).mp hk_mem
  set g := windowIndex α T k
  have ht_le : ‖x t - x g‖ ≤ windowDiam α T lam x k :=
    norm_sub_windowIndex_le_windowDiam α T lam x hk_mem
  have ht1_le : ‖x (t - 1) - x g‖ ≤ windowDiam α T lam x k := by
    rcases eq_or_lt_of_le (by omega : g ≤ t - 1) with heq | hlt
    · rw [← heq, sub_self, norm_zero]
      exact windowDiam_nonneg α T lam x k
    · exact norm_sub_windowIndex_le_windowDiam α T lam x
        ((mem_windowSet_iff α T k (t - 1)).mpr ⟨hlt, by omega⟩)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  calc ‖x t - x (t - 1)‖
      = ‖(x t - x g) - (x (t - 1) - x g)‖ := by rw [sub_sub_sub_cancel_right]
    _ ≤ ‖x t - x g‖ + ‖x (t - 1) - x g‖ := norm_sub_le _ _
    _ ≤ 2 * windowDiam α T lam x k := by linarith
    _ < ε := hK₀ k hkK₀

end GlobalConvergenceHelpers

section GlobalConvergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Pathwise global convergence (`Prop:convergence`) at any sample
`ω ∈ errorEvent α (fun _ ↦ 1) T e` with `T = canonicalWindow L lam nu`: proves monotonic descent
of `merit + tailError` to `fStar`, vanishing of `d_k`, `‖x^k - z^k‖`, `‖x^k - x^{k-1}‖`,
`‖∇f(x^k)‖`, and `‖∇f(z^k)‖`, and convergence of `f(x^k)` and `f(z^k)` to `fStar`. -/
theorem global_convergence_pathwise {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} {L fLow lam nu σ : ℝ} {f : E → ℝ}
    {α : ℕ → ℝ} {x e : ℕ → Ω → E}
    (hf : IsSmoothLowerBounded L fLow f) (hlam : lam ∈ Set.Ico (0 : ℝ) 1) (hnu : 0 ≤ nu)
    (hα : IsBasicStepSize α) (hx : IsSGDMProcess ℱ f lam nu α x e)
    (he : IsSGDMNoise e ℱ P σ) {ω : Ω}
    (hω : ω ∈ errorEvent α (fun _ ↦ 1) (canonicalWindow L lam nu) e) :
    let T := canonicalWindow L lam nu
    ∃ (fStar : ℝ) (K_T : ℕ), 1 ≤ K_T ∧
      (∀ k ≥ K_T,
        fStar ≤
          merit f L lam (meritFirst lam (fun j ↦ x j ω) (windowIndex α T k))
              (auxZ lam (fun j ↦ x j ω) (windowIndex α T k)) +
            tailError lam T α e k ω) ∧
      (∀ k ≥ K_T,
        merit f L lam (meritFirst lam (fun j ↦ x j ω) (windowIndex α T (k + 1)))
              (auxZ lam (fun j ↦ x j ω) (windowIndex α T (k + 1))) +
            tailError lam T α e (k + 1) ω +
          (L / 12) * windowDiam α T lam (fun j ↦ x j ω) k ^ 2 +
          (T / (100 * (1 - lam))) *
            ‖meritGrad f L lam (meritFirst lam (fun j ↦ x j ω) (windowIndex α T k))
              (auxZ lam (fun j ↦ x j ω) (windowIndex α T k))‖ ^ 2 ≤
        merit f L lam (meritFirst lam (fun j ↦ x j ω) (windowIndex α T k))
            (auxZ lam (fun j ↦ x j ω) (windowIndex α T k)) +
          tailError lam T α e k ω) ∧
      Tendsto (fun k ↦ windowDiam α T lam (fun j ↦ x j ω) k) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ‖x k ω - auxZ lam (fun j ↦ x j ω) k‖) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ‖x k ω - x (k - 1) ω‖) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ‖gradient f (x k ω)‖) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ‖gradient f (auxZ lam (fun j ↦ x j ω) k)‖) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ f (x k ω)) atTop (𝓝 fStar) ∧
      Tendsto (fun k ↦ f (auxZ lam (fun j ↦ x j ω) k)) atTop (𝓝 fStar) := by
  intro T
  have hL : 0 < L := hf.pos
  have h1lam : 0 < 1 - lam := sub_pos.mpr hlam.2
  have hT0 : 0 < T := canonicalWindow_pos hL hlam.2 hnu
  have hT_le : T ≤ (1 - lam) ^ 3 / (50 * L * (1 + 2 * nu) ^ 2) :=
    (canonicalWindow_mem_descentIoc hL hlam.2 hnu).2
  have hsum_s : Summable fun j : ℕ ↦ aggError α T e j ω ^ 2 := by
    simpa [mem_errorEvent_iff] using hω
  obtain ⟨K_T, hK_T1, hdesc⟩ :=
    approx_descent_unified hf hlam hnu hα.isAdmissibleStepSize hx he hT0 hT_le
  let M : ℕ → ℝ := fun k ↦
    merit f L lam (meritFirst lam (fun j ↦ x j ω) (windowIndex α T k))
      (auxZ lam (fun j ↦ x j ω) (windowIndex α T k))
  let U : ℕ → ℝ := fun k ↦ M k + tailError lam T α e k ω
  have hstep : ∀ k ≥ K_T,
      U (k + 1) + (L / 12) * windowDiam α T lam (fun j ↦ x j ω) k ^ 2 +
        (T / (100 * (1 - lam))) *
          ‖meritGrad f L lam (meritFirst lam (fun j ↦ x j ω) (windowIndex α T k))
            (auxZ lam (fun j ↦ x j ω) (windowIndex α T k))‖ ^ 2 ≤ U k := by
    intro k hk
    have hd := hdesc ω k hk
    have hu := tailError_sub_succ lam T α e hsum_s (k := k)
    dsimp only [U, M] at hd ⊢
    linarith
  have hU_anti : Antitone (fun m : ℕ ↦ U (m + K_T)) := by
    refine antitone_nat_of_succ_le fun m ↦ ?_
    have hs := hstep (m + K_T) (Nat.le_add_left K_T m)
    have h1 : 0 ≤ (L / 12) * windowDiam α T lam (fun j ↦ x j ω) (m + K_T) ^ 2 :=
      mul_nonneg (by positivity) (sq_nonneg _)
    have h2 : 0 ≤ (T / (100 * (1 - lam))) *
        ‖meritGrad f L lam (meritFirst lam (fun j ↦ x j ω) (windowIndex α T (m + K_T)))
          (auxZ lam (fun j ↦ x j ω) (windowIndex α T (m + K_T)))‖ ^ 2 :=
      mul_nonneg (by positivity) (sq_nonneg _)
    rw [show m + 1 + K_T = m + K_T + 1 by omega]
    linarith
  have hU_low : ∀ k : ℕ, fLow ≤ U k := fun k ↦ by
    have hm := merit_ge_of_lowerBounded hL hlam.2 hf.le_apply
      (meritFirst lam (fun j ↦ x j ω) (windowIndex α T k))
      (auxZ lam (fun j ↦ x j ω) (windowIndex α T k))
    have hu := tailError_nonneg hlam.2 hT0 α e k ω
    dsimp only [U, M]
    linarith
  have hU_bdd : BddBelow (Set.range fun m : ℕ ↦ U (m + K_T)) :=
    ⟨fLow, by rintro y ⟨m, rfl⟩; exact hU_low (m + K_T)⟩
  let fStar : ℝ := ⨅ m : ℕ, U (m + K_T)
  have hU_lim_shift : Tendsto (fun m : ℕ ↦ U (m + K_T)) atTop (𝓝 fStar) :=
    tendsto_atTop_ciInf hU_anti hU_bdd
  have hU_lim : Tendsto U atTop (𝓝 fStar) :=
    (tendsto_add_atTop_iff_nat K_T).mp hU_lim_shift
  have hfStar_le : ∀ k ≥ K_T, fStar ≤ U k := fun k hk ↦ by
    have hle : k - K_T + K_T = k := Nat.sub_add_cancel hk
    rw [← hle]
    exact ciInf_le hU_bdd (k - K_T)
  let a : ℕ → ℝ := fun k ↦ (L / 12) * windowDiam α T lam (fun j ↦ x j ω) k ^ 2
  let b : ℕ → ℝ := fun k ↦ (T / (100 * (1 - lam))) *
    ‖meritGrad f L lam (meritFirst lam (fun j ↦ x j ω) (windowIndex α T k))
      (auxZ lam (fun j ↦ x j ω) (windowIndex α T k))‖ ^ 2
  have ha_nn : ∀ k, 0 ≤ a k := fun k ↦ mul_nonneg (by positivity) (sq_nonneg _)
  have hb_nn : ∀ k, 0 ≤ b k := fun k ↦ mul_nonneg (by positivity) (sq_nonneg _)
  have hsum_partial : ∀ N : ℕ,
      ∑ j ∈ Finset.range N, (a (j + K_T) + b (j + K_T)) ≤ U K_T - fStar := by
    intro N
    have htel : ∀ M' : ℕ,
        ∑ j ∈ Finset.range M', (a (j + K_T) + b (j + K_T)) ≤ U K_T - U (M' + K_T) := by
      intro M'
      induction M' with
      | zero => simp
      | succ m ih =>
        have hs := hstep (m + K_T) (Nat.le_add_left K_T m)
        rw [Finset.sum_range_succ, show m + 1 + K_T = m + K_T + 1 by omega]
        dsimp only [a, b]
        linarith
    have hf_le := hfStar_le (N + K_T) (Nat.le_add_left K_T N)
    linarith [htel N]
  have hab_sum : Summable (fun j : ℕ ↦ a (j + K_T) + b (j + K_T)) :=
    summable_of_sum_range_le (fun j ↦ add_nonneg (ha_nn _) (hb_nn _)) hsum_partial
  have ha_sum : Summable a := by
    rw [← summable_nat_add_iff K_T]
    exact Summable.of_nonneg_of_le (fun j ↦ ha_nn _)
      (fun j ↦ le_add_of_nonneg_right (hb_nn _)) hab_sum
  have hb_sum : Summable b := by
    rw [← summable_nat_add_iff K_T]
    exact Summable.of_nonneg_of_le (fun j ↦ hb_nn _)
      (fun j ↦ le_add_of_nonneg_left (ha_nn _)) hab_sum
  have hd_sq_lim : Tendsto (fun k ↦ windowDiam α T lam (fun j ↦ x j ω) k ^ 2) atTop (𝓝 0) := by
    have ha_lim := ha_sum.tendsto_atTop_zero.const_mul (L / 12)⁻¹
    rw [mul_zero] at ha_lim
    refine ha_lim.congr fun k ↦ ?_
    dsimp only [a]
    rw [← mul_assoc, inv_mul_cancel₀ (by positivity : L / 12 ≠ 0), one_mul]
  have hd_lim : Tendsto (fun k ↦ windowDiam α T lam (fun j ↦ x j ω) k) atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hd_sq_lim
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun k ↦ Real.sqrt_sq (windowDiam_nonneg α T lam _ k)
  have hmg_sq_lim : Tendsto (fun k ↦
      ‖meritGrad f L lam (meritFirst lam (fun j ↦ x j ω) (windowIndex α T k))
        (auxZ lam (fun j ↦ x j ω) (windowIndex α T k))‖ ^ 2) atTop (𝓝 0) := by
    have hb_lim := hb_sum.tendsto_atTop_zero.const_mul (T / (100 * (1 - lam)))⁻¹
    rw [mul_zero] at hb_lim
    refine hb_lim.congr fun k ↦ ?_
    dsimp only [b]
    rw [← mul_assoc, inv_mul_cancel₀ (by positivity : T / (100 * (1 - lam)) ≠ 0), one_mul]
  have hdiff_mf_lim : Tendsto (fun k ↦
      ‖meritFirst lam (fun j ↦ x j ω) (windowIndex α T k) -
        auxZ lam (fun j ↦ x j ω) (windowIndex α T k)‖ ^ 2) atTop (𝓝 0) := by
    have hζ : 0 < 4 * meritZeta L lam ^ 2 := by
      have := meritZeta_pos hL hlam.2
      positivity
    refine squeeze_zero (fun k ↦ sq_nonneg _) (fun k ↦ (le_div_iff₀' hζ).mpr
        (four_meritZeta_sq_mul_norm_sq_le_norm_meritGrad_sq f L lam
          (meritFirst lam (fun j ↦ x j ω) (windowIndex α T k))
          (auxZ lam (fun j ↦ x j ω) (windowIndex α T k)))) ?_
    simpa only [zero_div] using hmg_sq_lim.div_const (4 * meritZeta L lam ^ 2)
  have hgrad_z_γ_sq_lim : Tendsto (fun k ↦
      ‖gradient f (auxZ lam (fun j ↦ x j ω) (windowIndex α T k))‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun k ↦ sq_nonneg _)
      (fun k ↦ norm_gradient_sq_le_two_mul_norm_meritGrad_sq f L lam
        (meritFirst lam (fun j ↦ x j ω) (windowIndex α T k))
        (auxZ lam (fun j ↦ x j ω) (windowIndex α T k))) ?_
    simpa only [mul_zero] using hmg_sq_lim.const_mul 2
  have hgrad_z_γ_lim : Tendsto (fun k ↦
      ‖gradient f (auxZ lam (fun j ↦ x j ω) (windowIndex α T k))‖) atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hgrad_z_γ_sq_lim
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)
  have hxz_lim := tendsto_auxZ_sub_self_zero_of_windowDiam hlam (fun j ↦ x j ω) hd_lim
  have hxprev_lim := tendsto_sub_prev_zero_of_windowDiam (fun j ↦ x j ω) hd_lim
  have hxz_γ_lim : Tendsto (fun k ↦
      ‖x (windowIndex α T k) ω - auxZ lam (fun j ↦ x j ω) (windowIndex α T k)‖) atTop (𝓝 0) :=
    hxz_lim.comp (windowIndex_strictMono α T).tendsto_atTop
  have hgrad_x_γ_lim : Tendsto (fun k ↦
      ‖gradient f (x (windowIndex α T k) ω)‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun k ↦ norm_nonneg _) (fun k ↦ ?_)
      (by simpa only [add_zero, mul_zero] using hgrad_z_γ_lim.add (hxz_γ_lim.const_mul L))
    calc ‖gradient f (x (windowIndex α T k) ω)‖
        = ‖gradient f (auxZ lam (fun j ↦ x j ω) (windowIndex α T k)) +
            (gradient f (x (windowIndex α T k) ω) -
              gradient f (auxZ lam (fun j ↦ x j ω) (windowIndex α T k)))‖ := by
          rw [add_sub_cancel]
      _ ≤ ‖gradient f (auxZ lam (fun j ↦ x j ω) (windowIndex α T k))‖ +
            ‖gradient f (x (windowIndex α T k) ω) -
              gradient f (auxZ lam (fun j ↦ x j ω) (windowIndex α T k))‖ := norm_add_le _ _
      _ ≤ ‖gradient f (auxZ lam (fun j ↦ x j ω) (windowIndex α T k))‖ +
            L * ‖x (windowIndex α T k) ω - auxZ lam (fun j ↦ x j ω) (windowIndex α T k)‖ :=
          add_le_add le_rfl (hf.hasLipschitzGrad.2.2 _ _)
  have hgrad_x_lim : Tendsto (fun t ↦ ‖gradient f (x t ω)‖) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hcomb : Tendsto (fun k ↦ ‖gradient f (x (windowIndex α T k) ω)‖ +
        L * windowDiam α T lam (fun j ↦ x j ω) k) atTop (𝓝 0) := by
      simpa only [add_zero, mul_zero] using hgrad_x_γ_lim.add (hd_lim.const_mul L)
    obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (hcomb.eventually (gt_mem_nhds hε))
    refine ⟨windowIndex α T K₀, fun t ht ↦ ?_⟩
    obtain ⟨k, hkK₀, hk_diam⟩ := norm_sub_windowIndex_le_of_le (fun j ↦ x j ω) (lam := lam) ht
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    calc ‖gradient f (x t ω)‖
        = ‖gradient f (x (windowIndex α T k) ω) +
            (gradient f (x t ω) - gradient f (x (windowIndex α T k) ω))‖ := by
          rw [add_sub_cancel]
      _ ≤ ‖gradient f (x (windowIndex α T k) ω)‖ +
            ‖gradient f (x t ω) - gradient f (x (windowIndex α T k) ω)‖ := norm_add_le _ _
      _ ≤ ‖gradient f (x (windowIndex α T k) ω)‖ +
            L * ‖x t ω - x (windowIndex α T k) ω‖ :=
          add_le_add le_rfl (hf.hasLipschitzGrad.2.2 _ _)
      _ ≤ ‖gradient f (x (windowIndex α T k) ω)‖ +
            L * windowDiam α T lam (fun j ↦ x j ω) k :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hk_diam hL.le)
      _ < ε := hK₀ k hkK₀
  have hgrad_z_lim : Tendsto (fun t ↦ ‖gradient f (auxZ lam (fun j ↦ x j ω) t)‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_)
      (by simpa only [add_zero, mul_zero] using hgrad_x_lim.add (hxz_lim.const_mul L))
    calc ‖gradient f (auxZ lam (fun j ↦ x j ω) t)‖
        = ‖gradient f (x t ω) +
            (gradient f (auxZ lam (fun j ↦ x j ω) t) - gradient f (x t ω))‖ := by
          rw [add_sub_cancel]
      _ ≤ ‖gradient f (x t ω)‖ +
            ‖gradient f (auxZ lam (fun j ↦ x j ω) t) - gradient f (x t ω)‖ := norm_add_le _ _
      _ ≤ ‖gradient f (x t ω)‖ + L * ‖auxZ lam (fun j ↦ x j ω) t - x t ω‖ :=
          add_le_add le_rfl (hf.hasLipschitzGrad.2.2 _ _)
      _ = ‖gradient f (x t ω)‖ + L * ‖x t ω - auxZ lam (fun j ↦ x j ω) t‖ := by
          rw [norm_sub_rev]
  have hu_lim := tendsto_tailError_zero lam T α e hsum_s
  have hfz_γ_lim : Tendsto (fun k ↦ f (auxZ lam (fun j ↦ x j ω) (windowIndex α T k)))
      atTop (𝓝 fStar) := by
    have heq : (fun k ↦ f (auxZ lam (fun j ↦ x j ω) (windowIndex α T k))) =
        fun k ↦ U k - tailError lam T α e k ω - meritZeta L lam *
          ‖auxZ lam (fun j ↦ x j ω) (windowIndex α T k) -
            meritFirst lam (fun j ↦ x j ω) (windowIndex α T k)‖ ^ 2 := by
      ext k; dsimp only [U, M]; rw [merit_def]; ring
    have hdiff_symm : Tendsto (fun k ↦
        ‖auxZ lam (fun j ↦ x j ω) (windowIndex α T k) -
          meritFirst lam (fun j ↦ x j ω) (windowIndex α T k)‖ ^ 2) atTop (𝓝 0) := by
      simpa only [norm_sub_rev] using hdiff_mf_lim
    rw [heq]
    simpa only [sub_zero, mul_zero] using
      (hU_lim.sub hu_lim).sub (hdiff_symm.const_mul (meritZeta L lam))
  have hfx_γ_lim : Tendsto (fun k ↦ f (x (windowIndex α T k) ω)) atTop (𝓝 fStar) := by
    have hdiff0 : Tendsto (fun k ↦
        |f (x (windowIndex α T k) ω) - f (auxZ lam (fun j ↦ x j ω) (windowIndex α T k))|)
        atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ abs_nonneg _)
        (fun k ↦ smooth_abs_sub_le hf (x (windowIndex α T k) ω)
          (auxZ lam (fun j ↦ x j ω) (windowIndex α T k))) ?_
      have hsq1 : Tendsto (fun k ↦ ‖gradient f (x (windowIndex α T k) ω)‖ ^ 2) atTop (𝓝 0) := by
        simpa using hgrad_x_γ_lim.pow 2
      have hsq2 : Tendsto (fun k ↦ ‖x (windowIndex α T k) ω -
          auxZ lam (fun j ↦ x j ω) (windowIndex α T k)‖ ^ 2) atTop (𝓝 0) := by
        simpa using hxz_γ_lim.pow 2
      simpa only [max_self, zero_div, mul_zero, add_zero] using
        ((hsq1.max hgrad_z_γ_sq_lim).div_const (2 * L)).add (hsq2.const_mul L)
    rw [tendsto_iff_norm_sub_tendsto_zero] at hfz_γ_lim ⊢
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (by simpa using hdiff0.add hfz_γ_lim)
    simpa only [Real.norm_eq_abs] using abs_sub_le (f (x (windowIndex α T k) ω))
      (f (auxZ lam (fun j ↦ x j ω) (windowIndex α T k))) fStar
  have hfx_lim : Tendsto (fun t ↦ f (x t ω)) atTop (𝓝 fStar) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hgx_sq : Tendsto (fun t ↦ ‖gradient f (x t ω)‖ ^ 2 / (2 * L)) atTop (𝓝 0) := by
      simpa only [zero_pow two_ne_zero, zero_div] using (hgrad_x_lim.pow 2).div_const (2 * L)
    have hd_sq_L : Tendsto (fun k ↦ L * windowDiam α T lam (fun j ↦ x j ω) k ^ 2) atTop (𝓝 0) := by
      simpa only [mul_zero] using hd_sq_lim.const_mul L
    obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp hfx_γ_lim (ε / 4) (by positivity)
    obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.mp hd_sq_L (ε / 4) (by positivity)
    obtain ⟨K₃, hK₃⟩ := Metric.tendsto_atTop.mp hgx_sq (ε / 4) (by positivity)
    let K₀ : ℕ := max K₁ (max K₂ K₃)
    refine ⟨windowIndex α T K₀, fun t ht ↦ ?_⟩
    obtain ⟨k, hkK₀, hk_diam⟩ := norm_sub_windowIndex_le_of_le (fun j ↦ x j ω) (lam := lam) ht
    have hk₁ : K₁ ≤ k := (le_max_left _ _).trans hkK₀
    have hk₂ : K₂ ≤ k := ((le_max_left _ _).trans (le_max_right _ _)).trans hkK₀
    have hk₃ : K₃ ≤ k := ((le_max_right _ _).trans (le_max_right _ _)).trans hkK₀
    have ht₃ : K₃ ≤ t :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans ((le_windowIndex α T K₀).trans ht)
    have hγk₃ : K₃ ≤ windowIndex α T k := hk₃.trans (le_windowIndex α T k)
    have h1 := hK₁ k hk₁
    have h2 := hK₂ k hk₂
    have h3 := hK₃ t ht₃
    have h4 := hK₃ (windowIndex α T k) hγk₃
    rw [Real.dist_eq] at h1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hL.le (sq_nonneg _))] at h2
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (sq_nonneg _) (by positivity))] at h3 h4
    have hsmooth := smooth_abs_sub_le hf (x t ω) (x (windowIndex α T k) ω)
    have hmax_le : max (‖gradient f (x t ω)‖ ^ 2) (‖gradient f (x (windowIndex α T k) ω)‖ ^ 2) /
        (2 * L) ≤ ‖gradient f (x t ω)‖ ^ 2 / (2 * L) +
          ‖gradient f (x (windowIndex α T k) ω)‖ ^ 2 / (2 * L) := by
      rcases le_total (‖gradient f (x t ω)‖ ^ 2)
          (‖gradient f (x (windowIndex α T k) ω)‖ ^ 2) with hle | hle
      · rw [max_eq_right hle]
        exact le_add_of_nonneg_left (div_nonneg (sq_nonneg _) (by positivity))
      · rw [max_eq_left hle]
        exact le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (by positivity))
    have hL_diam : L * ‖x t ω - x (windowIndex α T k) ω‖ ^ 2 ≤
        L * windowDiam α T lam (fun j ↦ x j ω) k ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hk_diam 2) hL.le
    rw [Real.dist_eq]
    have htri := abs_sub_le (f (x t ω)) (f (x (windowIndex α T k) ω)) fStar
    linarith
  have hfz_lim : Tendsto (fun t ↦ f (auxZ lam (fun j ↦ x j ω) t)) atTop (𝓝 fStar) := by
    have hdiff0 : Tendsto (fun t ↦
        |f (auxZ lam (fun j ↦ x j ω) t) - f (x t ω)|) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ abs_nonneg _)
        (fun t ↦ smooth_abs_sub_le hf (auxZ lam (fun j ↦ x j ω) t) (x t ω)) ?_
      have hsq1 : Tendsto (fun t ↦ ‖gradient f (auxZ lam (fun j ↦ x j ω) t)‖ ^ 2) atTop (𝓝 0) := by
        simpa using hgrad_z_lim.pow 2
      have hsq2 : Tendsto (fun t ↦ ‖gradient f (x t ω)‖ ^ 2) atTop (𝓝 0) := by
        simpa using hgrad_x_lim.pow 2
      have hsq3 : Tendsto (fun t ↦ ‖auxZ lam (fun j ↦ x j ω) t - x t ω‖ ^ 2) atTop (𝓝 0) := by
        simpa only [norm_sub_rev, zero_pow two_ne_zero] using hxz_lim.pow 2
      simpa only [max_self, zero_div, mul_zero, add_zero] using
        ((hsq1.max hsq2).div_const (2 * L)).add (hsq3.const_mul L)
    rw [tendsto_iff_norm_sub_tendsto_zero] at hfx_lim ⊢
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_) (by simpa using hdiff0.add hfx_lim)
    simpa only [Real.norm_eq_abs] using abs_sub_le (f (auxZ lam (fun j ↦ x j ω) t))
      (f (x t ω)) fStar
  exact ⟨fStar, K_T, hK_T1, hfStar_le, hstep, hd_lim, hxz_lim, hxprev_lim, hgrad_x_lim,
    hgrad_z_lim, hfx_lim, hfz_lim⟩

/-- **Global Convergence (`Prop:convergence`)**: for any `L`-smooth lower-bounded `f`, momentum
parameters `λ ∈ [0, 1)`, `ν ≥ 0`, and basic step sizes (`IsBasicStepSize α`), `d_k → 0`,
`‖x^k - z^k‖ → 0`, `‖∇f(x^k)‖ → 0`, `‖∇f(z^k)‖ → 0`, and `f(x^k)` and `f(z^k)` both converge
almost surely to a measurable limit random variable `fStar : Ω → ℝ`. -/
theorem global_convergence {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {L fLow lam nu σ : ℝ} {f : E → ℝ} {α : ℕ → ℝ} {x e : ℕ → Ω → E}
    (hf : IsSmoothLowerBounded L fLow f) (hlam : lam ∈ Set.Ico (0 : ℝ) 1) (hnu : 0 ≤ nu)
    (hα : IsBasicStepSize α) (hx : IsSGDMProcess ℱ f lam nu α x e)
    (he : IsSGDMNoise e ℱ P σ) :
    let T := canonicalWindow L lam nu
    ∃ fStar : Ω → ℝ, Measurable fStar ∧
      ∀ᵐ ω ∂P,
        Tendsto (fun k ↦ windowDiam α T lam (fun j ↦ x j ω) k) atTop (𝓝 0) ∧
        Tendsto (fun k ↦ ‖x k ω - auxZ lam (fun j ↦ x j ω) k‖) atTop (𝓝 0) ∧
        Tendsto (fun k ↦ ‖gradient f (x k ω)‖) atTop (𝓝 0) ∧
        Tendsto (fun k ↦ ‖gradient f (auxZ lam (fun j ↦ x j ω) k)‖) atTop (𝓝 0) ∧
        Tendsto (fun k ↦ f (x k ω)) atTop (𝓝 (fStar ω)) ∧
        Tendsto (fun k ↦ f (auxZ lam (fun j ↦ x j ω) k)) atTop (𝓝 (fStar ω)) := by
  intro T
  let fStar : Ω → ℝ := fun ω ↦ (Filter.liminf (fun k ↦ (f (x k ω) : EReal)) atTop).toReal
  have hfx_meas : ∀ k : ℕ, Measurable (fun ω ↦ f (x k ω)) := fun k ↦
    (hf.hasLipschitzGrad.continuous.comp_stronglyMeasurable
      ((hx.stronglyAdapted k).mono (ℱ.le k))).measurable
  have hfStar_meas : Measurable fStar :=
    (Measurable.liminf fun k ↦ (hfx_meas k).coe_real_ereal).ereal_toReal
  refine ⟨fStar, hfStar_meas, ?_⟩
  filter_upwards [ae_mem_errorEvent he hα.isAdmissibleStepSize (T := T)] with ω hω
  obtain ⟨c, _, _, _, _, hd, hxz, _, hgx, hgz, hfx, hfz⟩ :=
    global_convergence_pathwise hf hlam hnu hα hx he hω
  have hfStar_eq : fStar ω = c := by
    have hc : Tendsto (fun k ↦ (f (x k ω) : EReal)) atTop (𝓝 (c : EReal)) :=
      (continuous_coe_real_ereal.tendsto c).comp hfx
    dsimp only [fStar]
    rw [hc.liminf_eq, EReal.toReal_coe]
  rw [hfStar_eq]
  exact ⟨hd, hxz, hgx, hgz, hfx, hfz⟩

end GlobalConvergence

end Papers.arxiv_2405_16954
