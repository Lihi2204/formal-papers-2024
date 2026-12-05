module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
S. Akansha, "Exploring Chebyshev Polynomial Approximations: Error Estimates for Functions of
Bounded Variation", arXiv:2404.18723 (v1), https://arxiv.org/abs/2404.18723. Original paper
copyright (c) 2024 S. Akansha, licensed under Creative Commons Attribution 4.0 International
(CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2404_18723.DecayBounds

import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable

/-!
# Section 4: $L^1$ Error Estimates for Quadrature-Approximated Chebyshev Series

This module formalizes Section 4 (`Error Estimate for Chebyshev Approximation`) of S. Akansha,
*Exploring Chebyshev Polynomial Approximations: Error Estimates for Functions of Bounded
Variation* (`arXiv:2404.18723v1`), under standard Lean axioms:

* **Majidian rational products (`\label{PI.def}`)**:
  $\Pi_{\alpha, \beta}(\eta) := \bigl(\prod_{i = -s}^{s - \alpha} (\eta + 2i + \beta)\bigr)^{-1}$.
* **Theorem 4.1 (`\label{thm:errestimate}`)**: unweighted $L^1([a, b])$ error bound
  $\|f - \mathsf{C}_{d, n}[f]\|_{L^1([a, b])} \le \mathbb{T}_{d, n}^{\mathrm{Maj}}$ for
  $n - 1 \ge k \ge 1$ and $k \le d \le 2n - k - 1$, separated into $d = n - l$ ($1 \le l \le n - k$)
  and $d = n + l$ ($0 \le l \le n - k - 1$).
* **Remark 4.1 (`\label{UB.behavior.remark}`)**: exact symmetry
  $\mathbb{T}_{n - l - 1, n}^{\mathrm{Maj}} = \frac{2}{3}\mathbb{T}_{n + l, n}^{\mathrm{Maj}}$
  ($0 \le l \le n - k - 1$), decrease of $\mathbb{T}_{d, n}^{\mathrm{Maj}}$ for $d < n$, and
  increase of $\mathbb{T}_{d, n}^{\mathrm{Maj}}$ for $d \ge n$.
* **Theorem 4.2 (`\label{thm:errestxiang18}`)**: sharper unweighted $L^1([a, b])$ error bound
  $\|f - \mathsf{C}_{d, n}[f]\|_{L^1([a, b])} \le \mathbb{T}_{d, n}^{\mathrm{Xiang}}$ derived
  from Xiang's bounded-variation coefficient decay estimate (`thm_decayc_jinV_k`) via
  falling-product telescoping.

## Main declarations

* `Papers.«arxiv-2404.18723».majidianPiDenom`, `Papers.«arxiv-2404.18723».majidianPiProd`
* `Papers.«arxiv-2404.18723».majidianErrBound`
* `Papers.«arxiv-2404.18723».thm_errestimate`,
  `Papers.«arxiv-2404.18723».thm_errestimate_eLpNorm`
* `Papers.«arxiv-2404.18723».remark_ub_behavior_symmetry`,
  `Papers.«arxiv-2404.18723».remark_ub_behavior_anti_lt`,
  `Papers.«arxiv-2404.18723».remark_ub_behavior_mono_ge`
* `Papers.«arxiv-2404.18723».xiangErrBound`
* `Papers.«arxiv-2404.18723».thm_errestxiang18`,
  `Papers.«arxiv-2404.18723».thm_errestxiang18_eLpNorm`

## Source correspondence

`errestimates.tex` (`arXiv:2404.18723v1`, Section 4, lines 483–601):
* Theorem 4.1 (`\label{thm:errestimate}`, lines 486–545): `majidianPiDenom`, `majidianPiProd`,
  `majidianErrBound`, `thm_errestimate`, `thm_errestimate_eLpNorm`.
* Remark 4.1 (`\label{UB.behavior.remark}`, lines 547–550): `remark_ub_behavior_symmetry`,
  `remark_ub_behavior_anti_lt`, `remark_ub_behavior_mono_ge`.
* Theorem 4.2 (`\label{thm:errestxiang18}`, lines 554–600): `xiangErrBound`, `thm_errestxiang18`,
  `thm_errestxiang18_eLpNorm`.
-/

@[expose] public section

open Filter MeasureTheory Polynomial.Chebyshev Set Topology
open scoped Polynomial Real ENNReal

namespace Papers.arxiv_2404_18723

/-! ### Majidian rational products `\Pi_{\alpha, \beta}(\eta)` (`\label{PI.def}`) -/

/-- Denominator product $\prod_{i = -s}^{s - \alpha} (\eta + 2i + \beta)$ for Eq. (4.4). -/
def majidianPiDenom (s : ℕ) (α β : ℤ) (η : ℝ) : ℝ :=
  ∏ i ∈ Finset.Icc (-(s : ℤ)) ((s : ℤ) - α), (η + 2 * (i : ℝ) + (β : ℝ))

theorem majidianPiDenom_def (s : ℕ) (α β : ℤ) (η : ℝ) :
    majidianPiDenom s α β η =
      ∏ i ∈ Finset.Icc (-(s : ℤ)) ((s : ℤ) - α), (η + 2 * (i : ℝ) + (β : ℝ)) :=
  rfl

/-- Majidian's rational product $\Pi_{\alpha, \beta}(\eta)$ (Eq. 4.4 `\label{PI.def}`):
$\Pi_{\alpha, \beta}(\eta) := \left(\prod_{i = -s}^{s - \alpha} (\eta + 2i + \beta)\right)^{-1}$. -/
noncomputable def majidianPiProd (s : ℕ) (α β : ℤ) (η : ℝ) : ℝ :=
  (majidianPiDenom s α β η)⁻¹

theorem majidianPiProd_def (s : ℕ) (α β : ℤ) (η : ℝ) :
    majidianPiProd s α β η = (majidianPiDenom s α β η)⁻¹ :=
  rfl

private lemma prod_le_prod_real {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfga := hfg a (Finset.mem_insert_self a s)
    have hprod_nn : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul hfga (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi))) hprod_nn (hfa.trans hfga)

private lemma one_le_prod_real {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    simpa using mul_le_mul hfa hfs zero_le_one (zero_le_one.trans hfa)

theorem majidianPiProd_add_one_beta (s : ℕ) (α β : ℤ) (η : ℝ) :
    majidianPiProd s α (β + 1) η = majidianPiProd s α β (η + 1) := by
  unfold majidianPiProd majidianPiDenom
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  push_cast; ring

theorem majidianPiProd_sub_one_beta (s : ℕ) (α β : ℤ) (η : ℝ) :
    majidianPiProd s α (β - 1) η = majidianPiProd s α β (η - 1) := by
  unfold majidianPiProd majidianPiDenom
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  push_cast; ring

theorem majidianPiDenom_pos {s : ℕ} {α β : ℤ} {η : ℝ}
    (hη : 2 * (s : ℝ) - (β : ℝ) < η) : 0 < majidianPiDenom s α β η := by
  unfold majidianPiDenom
  refine Finset.prod_pos fun i hi ↦ ?_
  rw [Finset.mem_Icc] at hi
  have hi_ge : -(s : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi.1
  linarith

theorem majidianPiProd_pos {s : ℕ} {α β : ℤ} {η : ℝ}
    (hη : 2 * (s : ℝ) - (β : ℝ) < η) : 0 < majidianPiProd s α β η :=
  inv_pos.mpr (majidianPiDenom_pos hη)

theorem majidianPiProd_anti_eta {s : ℕ} {α β : ℤ} {η₁ η₂ : ℝ}
    (hη₁ : 2 * (s : ℝ) - (β : ℝ) < η₁) (h12 : η₁ ≤ η₂) :
    majidianPiProd s α β η₂ ≤ majidianPiProd s α β η₁ := by
  unfold majidianPiProd
  refine inv_anti₀ (majidianPiDenom_pos hη₁) ?_
  unfold majidianPiDenom
  refine prod_le_prod_real _ (fun i hi ↦ ?_) (fun _ _ ↦ by linarith)
  rw [Finset.mem_Icc] at hi
  have hi_ge : -(s : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi.1
  linarith

/-! ### Majidian $L^1$ error bound and Theorem 4.1 (`\label{thm:errestimate}`) -/

/-- Majidian's $L^1([a, b])$ error bound $\mathbb{T}_{d, n}^{\mathrm{Maj}}$
(Eqs. 4.2–4.3 `\label{eq:totalL1err}`):
* for $d < n$ (writing $d = n - l$ with $l = n - d \ge 1$),
  $\left(\frac{b - a}{2}\right)^{k + 2}\frac{4 V_k}{k \pi}(\Pi_{1, 1}(d) + \Pi_{1, 2}(d))$ if
  $k = 2s$, and $\left(\frac{b - a}{2}\right)^{k + 2}\frac{4 V_k}{k \pi}(\Pi_{0, 0}(d) +
  \Pi_{0, 1}(d))$ if $k = 2s + 1$;
* for $d \ge n$ (writing $d = n + l$ with $l = d - n \ge 0$, so $n - l = 2n - d$),
  $\left(\frac{b - a}{2}\right)^{k + 2}\frac{6 V_k}{k \pi}(\Pi_{1, 0}(2n - d) +
  \Pi_{1, 1}(2n - d))$ if $k = 2s$, and $\left(\frac{b - a}{2}\right)^{k + 2}\frac{6 V_k}{k \pi}
  (\Pi_{0, -1}(2n - d) + \Pi_{0, 0}(2n - d))$ if $k = 2s + 1$. -/
noncomputable def majidianErrBound (a b V : ℝ) (k n d : ℕ) : ℝ :=
  let s := k / 2
  if d < n then
    if k % 2 = 0 then
      ((b - a) / 2) ^ (k + 2) * (4 * V / ((k : ℝ) * Real.pi)) *
        (majidianPiProd s 1 1 (d : ℝ) + majidianPiProd s 1 2 (d : ℝ))
    else
      ((b - a) / 2) ^ (k + 2) * (4 * V / ((k : ℝ) * Real.pi)) *
        (majidianPiProd s 0 0 (d : ℝ) + majidianPiProd s 0 1 (d : ℝ))
  else
    let η : ℝ := ((2 * n - d : ℕ) : ℝ)
    if k % 2 = 0 then
      ((b - a) / 2) ^ (k + 2) * (6 * V / ((k : ℝ) * Real.pi)) *
        (majidianPiProd s 1 0 η + majidianPiProd s 1 1 η)
    else
      ((b - a) / 2) ^ (k + 2) * (6 * V / ((k : ℝ) * Real.pi)) *
        (majidianPiProd s 0 (-1) η + majidianPiProd s 0 0 η)

theorem majidianErrBound_def (a b V : ℝ) (k n d : ℕ) :
    majidianErrBound a b V k n d =
      let s := k / 2
      if d < n then
        if k % 2 = 0 then
          ((b - a) / 2) ^ (k + 2) * (4 * V / ((k : ℝ) * Real.pi)) *
            (majidianPiProd s 1 1 (d : ℝ) + majidianPiProd s 1 2 (d : ℝ))
        else
          ((b - a) / 2) ^ (k + 2) * (4 * V / ((k : ℝ) * Real.pi)) *
            (majidianPiProd s 0 0 (d : ℝ) + majidianPiProd s 0 1 (d : ℝ))
      else
        let η : ℝ := ((2 * n - d : ℕ) : ℝ)
        if k % 2 = 0 then
          ((b - a) / 2) ^ (k + 2) * (6 * V / ((k : ℝ) * Real.pi)) *
            (majidianPiProd s 1 0 η + majidianPiProd s 1 1 η)
        else
          ((b - a) / 2) ^ (k + 2) * (6 * V / ((k : ℝ) * Real.pi)) *
            (majidianPiProd s 0 (-1) η + majidianPiProd s 0 0 η) :=
  rfl

theorem majidianErrBound_sub_eq_even (a b V : ℝ) {s n l : ℕ} (hl1 : 1 ≤ l) (hln : l ≤ n) :
    majidianErrBound a b V (2 * s) n (n - l) =
      ((b - a) / 2) ^ (2 * s + 2) * (4 * V / (((2 * s : ℕ) : ℝ) * Real.pi)) *
        (majidianPiProd s 1 1 ((n - l : ℕ) : ℝ) + majidianPiProd s 1 2 ((n - l : ℕ) : ℝ)) := by
  have hlt : n - l < n := by omega
  simp [majidianErrBound, hlt]

theorem majidianErrBound_sub_eq_odd (a b V : ℝ) {s n l : ℕ} (hl1 : 1 ≤ l) (hln : l ≤ n) :
    majidianErrBound a b V (2 * s + 1) n (n - l) =
      ((b - a) / 2) ^ (2 * s + 3) * (4 * V / (((2 * s + 1 : ℕ) : ℝ) * Real.pi)) *
        (majidianPiProd s 0 0 ((n - l : ℕ) : ℝ) + majidianPiProd s 0 1 ((n - l : ℕ) : ℝ)) := by
  have hlt : n - l < n := by omega
  simp [majidianErrBound, hlt, Nat.add_div]

theorem majidianErrBound_add_eq_even (a b V : ℝ) {s n l : ℕ} (hln : l ≤ n) :
    majidianErrBound a b V (2 * s) n (n + l) =
      ((b - a) / 2) ^ (2 * s + 2) * (6 * V / (((2 * s : ℕ) : ℝ) * Real.pi)) *
        (majidianPiProd s 1 0 ((n - l : ℕ) : ℝ) + majidianPiProd s 1 1 ((n - l : ℕ) : ℝ)) := by
  have hge : ¬(n + l < n) := by omega
  have hidx : 2 * n - (n + l) = n - l := by omega
  simp [majidianErrBound, hge, hidx]

theorem majidianErrBound_add_eq_odd (a b V : ℝ) {s n l : ℕ} (hln : l ≤ n) :
    majidianErrBound a b V (2 * s + 1) n (n + l) =
      ((b - a) / 2) ^ (2 * s + 3) * (6 * V / (((2 * s + 1 : ℕ) : ℝ) * Real.pi)) *
        (majidianPiProd s 0 (-1) ((n - l : ℕ) : ℝ) + majidianPiProd s 0 0 ((n - l : ℕ) : ℝ)) := by
  have hge : ¬(n + l < n) := by omega
  have hidx : 2 * n - (n + l) = n - l := by omega
  simp [majidianErrBound, hge, hidx, Nat.add_div]

private lemma majidianEvenProd_step_two (j s : ℕ) :
    majidianEvenProd j s =
      majidianPiDenom s 1 1 ((j : ℝ) - 1) * ((j : ℝ) + 2 * (s : ℝ)) ∧
    majidianEvenProd j s =
      ((j : ℝ) - 2 * (s : ℝ)) * majidianPiDenom s 1 1 ((j : ℝ) + 1) := by
  constructor
  · have hset : Finset.Icc (-(s : ℤ)) (s : ℤ) =
        insert (s : ℤ) (Finset.Icc (-(s : ℤ)) ((s : ℤ) - 1)) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : (s : ℤ) ∉ Finset.Icc (-(s : ℤ)) ((s : ℤ) - 1) := by
      simp only [Finset.mem_Icc]; omega
    rw [majidianEvenProd_def, majidianPiDenom_def, hset, Finset.prod_insert hnot, mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    push_cast; ring
  · have hset : Finset.Icc (-(s : ℤ)) (s : ℤ) =
        insert (-(s : ℤ)) (Finset.Icc (-(s : ℤ) + 1) (s : ℤ)) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : -(s : ℤ) ∉ Finset.Icc (-(s : ℤ) + 1) (s : ℤ) := by
      simp only [Finset.mem_Icc]; omega
    rw [majidianEvenProd_def, majidianPiDenom_def, hset, Finset.prod_insert hnot]
    congr 1
    · push_cast; ring
    · refine Finset.prod_bij (fun (i : ℤ) _ ↦ i - 1) ?_ ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_Icc] at hi ⊢; omega
      · intro i₁ _ i₂ _ h; omega
      · intro r hr; rw [Finset.mem_Icc] at hr
        exact ⟨r + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro i _; push_cast; ring

private lemma majidianOddProd_step_two (j s : ℕ) :
    majidianOddProd j s =
      majidianPiDenom s 0 0 ((j : ℝ) - 1) * ((j : ℝ) + 2 * (s : ℝ) + 1) ∧
    majidianOddProd j s =
      ((j : ℝ) - (2 * (s : ℝ) + 1)) * majidianPiDenom s 0 0 ((j : ℝ) + 1) := by
  constructor
  · have hset : Finset.Icc (-(s : ℤ)) ((s : ℤ) + 1) =
        insert ((s : ℤ) + 1) (Finset.Icc (-(s : ℤ)) (s : ℤ)) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : ((s : ℤ) + 1) ∉ Finset.Icc (-(s : ℤ)) (s : ℤ) := by
      simp only [Finset.mem_Icc]; omega
    rw [majidianOddProd_def, majidianPiDenom_def, hset, Finset.prod_insert hnot, mul_comm]
    congr 1
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      push_cast; ring
    · push_cast; ring
  · have hset : Finset.Icc (-(s : ℤ)) ((s : ℤ) + 1) =
        insert (-(s : ℤ)) (Finset.Icc (-(s : ℤ) + 1) ((s : ℤ) + 1)) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : -(s : ℤ) ∉ Finset.Icc (-(s : ℤ) + 1) ((s : ℤ) + 1) := by
      simp only [Finset.mem_Icc]; omega
    rw [majidianOddProd_def, majidianPiDenom_def, hset, Finset.prod_insert hnot]
    congr 1
    · push_cast; ring
    · refine Finset.prod_bij (fun (i : ℤ) _ ↦ i - 1) ?_ ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_Icc] at hi ⊢; omega
      · intro i₁ _ i₂ _ h; omega
      · intro r hr; rw [Finset.mem_Icc] at hr
        exact ⟨r + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro i _; push_cast; ring

private lemma hasSum_step_two_telescope {v : ℕ → ℝ}
    (hv_anti : Antitone v) (hv_lim : Tendsto v atTop (𝓝 0)) :
    HasSum (fun j : ℕ ↦ v j - v (j + 2)) (v 0 + v 1) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg fun j ↦ sub_nonneg.mpr (hv_anti (by omega))]
  have hpart : ∀ N : ℕ,
      (∑ j ∈ Finset.range (N + 2), (v j - v (j + 2))) =
        v 0 + v 1 - (v (N + 2) + v (N + 3)) := by
    intro N
    induction N with
    | zero =>
      simp only [zero_add, Finset.sum_range_succ, Finset.sum_range_zero]
      ring
    | succ N ih =>
      rw [Finset.sum_range_succ _ (N + 2), ih]
      have hidx1 : N + 1 + 2 = N + 3 := by omega
      have hidx2 : N + 1 + 3 = N + 2 + 2 := by omega
      rw [hidx1, hidx2]
      ring
  have hlim_sub : Tendsto (fun N : ℕ ↦ v (N + 2) + v (N + 3)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, add_zero] using
      (hv_lim.comp (tendsto_add_atTop_nat 2)).add (hv_lim.comp (tendsto_add_atTop_nat 3))
  have hlim_shift :
      Tendsto (fun N : ℕ ↦ v 0 + v 1 - (v (N + 2) + v (N + 3))) atTop (𝓝 (v 0 + v 1)) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hlim_sub
  rw [← tendsto_add_atTop_iff_nat 2]
  exact hlim_shift.congr fun N ↦ (hpart N).symm

private lemma majidianPiDenom_ge_one_add_of_pos {s : ℕ} {α β : ℤ} {η : ℝ}
    (hη : 2 * (s : ℝ) - (β : ℝ) + 1 ≤ η) :
    1 ≤ majidianPiDenom s α β η := by
  unfold majidianPiDenom
  refine one_le_prod_real _ fun i hi ↦ ?_
  rw [Finset.mem_Icc] at hi
  have hi_ge : -(s : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi.1
  linarith

private lemma majidianPiProd_le_inv_first_factor {s : ℕ} {α β : ℤ} {η : ℝ}
    (hα : α ≤ 2 * (s : ℤ)) (hη : 2 * (s : ℝ) - (β : ℝ) + 1 ≤ η) :
    majidianPiProd s α β η ≤ (η - 2 * (s : ℝ) + (β : ℝ))⁻¹ := by
  have hfirst_pos : 0 < η - 2 * (s : ℝ) + (β : ℝ) := by linarith
  have hmem : -(s : ℤ) ∈ Finset.Icc (-(s : ℤ)) ((s : ℤ) - α) := by
    rw [Finset.mem_Icc]; omega
  have hset : Finset.Icc (-(s : ℤ)) ((s : ℤ) - α) =
      insert (-(s : ℤ)) ((Finset.Icc (-(s : ℤ)) ((s : ℤ) - α)).erase (-(s : ℤ))) :=
    (Finset.insert_erase hmem).symm
  have hrem_ge : 1 ≤ ∏ i ∈ (Finset.Icc (-(s : ℤ)) ((s : ℤ) - α)).erase (-(s : ℤ)),
      (η + 2 * (i : ℝ) + (β : ℝ)) := by
    refine one_le_prod_real _ fun i hi ↦ ?_
    rw [Finset.mem_erase, Finset.mem_Icc] at hi
    have hi_ge : -(s : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi.2.1
    linarith
  have h1_nn : 0 ≤ η + 2 * ((-(s : ℤ) : ℤ) : ℝ) + (β : ℝ) := by push_cast; linarith
  have hdenom_ge : η - 2 * (s : ℝ) + (β : ℝ) ≤ majidianPiDenom s α β η := by
    unfold majidianPiDenom
    rw [hset, Finset.prod_insert (Finset.notMem_erase _ _)]
    calc η - 2 * (s : ℝ) + (β : ℝ)
        = (η + 2 * ((-(s : ℤ) : ℤ) : ℝ) + (β : ℝ)) * 1 := by push_cast; ring
      _ ≤ (η + 2 * ((-(s : ℤ) : ℤ) : ℝ) + (β : ℝ)) *
            ∏ i ∈ (Finset.Icc (-(s : ℤ)) ((s : ℤ) - α)).erase (-(s : ℤ)),
              (η + 2 * (i : ℝ) + (β : ℝ)) :=
          mul_le_mul_of_nonneg_left hrem_ge h1_nn
  exact inv_anti₀ hfirst_pos hdenom_ge

private lemma hasSum_inv_majidianEvenProd {s M : ℕ} (hs : 1 ≤ s) (hM : 2 * s + 1 ≤ M) :
    HasSum (fun j : ℕ ↦ (majidianEvenProd (j + M) s)⁻¹)
      ((1 / (4 * (s : ℝ))) *
        (majidianPiProd s 1 1 ((M - 1 : ℕ) : ℝ) + majidianPiProd s 1 1 (M : ℝ))) := by
  let v : ℕ → ℝ := fun n ↦
    (1 / (4 * (s : ℝ))) * majidianPiProd s 1 1 ((n + (M - 1) : ℕ) : ℝ)
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have h_id : ∀ j : ℕ, (majidianEvenProd (j + M) s)⁻¹ = v j - v (j + 2) := by
    intro j
    obtain ⟨h1, h2⟩ := majidianEvenProd_step_two (j + M) s
    have hp1 : 0 < majidianPiDenom s 1 1 (((j + M : ℕ) : ℝ) - 1) := by
      refine majidianPiDenom_pos ?_
      have : ((2 * s + 1 : ℕ) : ℝ) ≤ ((j + M : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
      push_cast at this ⊢; linarith
    have hp2 : 0 < majidianPiDenom s 1 1 (((j + M : ℕ) : ℝ) + 1) := by
      refine majidianPiDenom_pos ?_
      have : ((2 * s + 1 : ℕ) : ℝ) ≤ ((j + M : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
      push_cast at this ⊢; linarith
    have hp0 : 0 < majidianEvenProd (j + M) s := by
      rw [h1]; exact mul_pos hp1 (by positivity)
    have hq1 : (majidianPiDenom s 1 1 (((j + M : ℕ) : ℝ) - 1))⁻¹ =
        (((j + M : ℕ) : ℝ) + 2 * (s : ℝ)) * (majidianEvenProd (j + M) s)⁻¹ := by
      rw [h1]; field_simp [hp1.ne', hp0.ne']
    have hq2 : (majidianPiDenom s 1 1 (((j + M : ℕ) : ℝ) + 1))⁻¹ =
        (((j + M : ℕ) : ℝ) - 2 * (s : ℝ)) * (majidianEvenProd (j + M) s)⁻¹ := by
      have hne : (((j + M : ℕ) : ℝ) - 2 * (s : ℝ)) ≠ 0 := by
        have : ((2 * s + 1 : ℕ) : ℝ) ≤ ((j + M : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
        push_cast at this ⊢; linarith
      rw [h2]; field_simp [hp2.ne', hp0.ne', hne]
    have hcast1 : ((j + (M - 1) : ℕ) : ℝ) = ((j + M : ℕ) : ℝ) - 1 := by
      have heq : j + (M - 1) = j + M - 1 := by omega
      rw [heq, Nat.cast_sub (by omega : 1 ≤ j + M), Nat.cast_one]
    have hcast2 : ((j + 2 + (M - 1) : ℕ) : ℝ) = ((j + M : ℕ) : ℝ) + 1 := by
      have heq : j + 2 + (M - 1) = j + M + 1 := by omega
      rw [heq]; push_cast; ring
    dsimp only [v, majidianPiProd]
    rw [hcast1, hcast2, hq1, hq2]
    field_simp [hs_pos.ne']
    ring
  have hv_nn : ∀ n, 0 ≤ v n := fun n ↦ by
    dsimp only [v]
    refine mul_nonneg (by positivity) (majidianPiProd_pos ?_).le
    have : ((2 * s : ℕ) : ℝ) ≤ ((n + (M - 1) : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
    push_cast at this ⊢; linarith
  have hv_anti : Antitone v := fun n₁ n₂ h12 ↦ by
    dsimp only [v]
    refine mul_le_mul_of_nonneg_left (majidianPiProd_anti_eta ?_ (Nat.cast_le.mpr (by omega)))
      (by positivity)
    have : ((2 * s : ℕ) : ℝ) ≤ ((n₁ + (M - 1) : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
    push_cast at this ⊢; linarith
  have hv_lim : Tendsto v atTop (𝓝 0) := by
    have hmaj : ∀ n : ℕ, v n ≤ (1 / (4 * (s : ℝ))) * ((n : ℝ) + 1)⁻¹ := fun n ↦ by
      dsimp only [v]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hge : 2 * (s : ℝ) - (1 : ℤ) + 1 ≤ ((n + (M - 1) : ℕ) : ℝ) := by
        have : ((2 * s : ℕ) : ℝ) ≤ ((n + (M - 1) : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
        push_cast at this ⊢; linarith
      refine (majidianPiProd_le_inv_first_factor (by omega) hge).trans ?_
      refine inv_anti₀ (by positivity) ?_
      have : ((n + 2 * s : ℕ) : ℝ) ≤ ((n + (M - 1) : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
      push_cast at this ⊢; linarith
    have h0 : Tendsto (fun n : ℕ ↦ (1 / (4 * (s : ℝ))) * ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero] using
        (tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).const_mul
          (1 / (4 * (s : ℝ)))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 hv_nn hmaj
  have hsum := hasSum_step_two_telescope hv_anti hv_lim
  have hv0 : v 0 = (1 / (4 * (s : ℝ))) * majidianPiProd s 1 1 ((M - 1 : ℕ) : ℝ) := by
    simp [v]
  have hv1 : v 1 = (1 / (4 * (s : ℝ))) * majidianPiProd s 1 1 (M : ℝ) := by
    dsimp only [v]
    congr 2
    exact_mod_cast (show 1 + (M - 1) = M by omega)
  rw [hv0, hv1, ← mul_add] at hsum
  exact hsum.congr_fun h_id

private lemma hasSum_inv_majidianOddProd (s : ℕ) {M : ℕ} (hM : 2 * s + 2 ≤ M) :
    HasSum (fun j : ℕ ↦ (majidianOddProd (j + M) s)⁻¹)
      ((1 / (2 * ((2 * s + 1 : ℕ) : ℝ))) *
        (majidianPiProd s 0 0 ((M - 1 : ℕ) : ℝ) + majidianPiProd s 0 0 (M : ℝ))) := by
  let v : ℕ → ℝ := fun n ↦
    (1 / (2 * ((2 * s + 1 : ℕ) : ℝ))) * majidianPiProd s 0 0 ((n + (M - 1) : ℕ) : ℝ)
  have hodd_pos : (0 : ℝ) < ((2 * s + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have h_id : ∀ j : ℕ, (majidianOddProd (j + M) s)⁻¹ = v j - v (j + 2) := by
    intro j
    obtain ⟨h1, h2⟩ := majidianOddProd_step_two (j + M) s
    have hp1 : 0 < majidianPiDenom s 0 0 (((j + M : ℕ) : ℝ) - 1) := by
      refine majidianPiDenom_pos ?_
      have : ((2 * s + 2 : ℕ) : ℝ) ≤ ((j + M : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
      push_cast at this ⊢; linarith
    have hp2 : 0 < majidianPiDenom s 0 0 (((j + M : ℕ) : ℝ) + 1) := by
      refine majidianPiDenom_pos ?_
      have : ((2 * s + 2 : ℕ) : ℝ) ≤ ((j + M : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
      push_cast at this ⊢; linarith
    have hp0 : 0 < majidianOddProd (j + M) s := by
      rw [h1]; exact mul_pos hp1 (by positivity)
    have hq1 : (majidianPiDenom s 0 0 (((j + M : ℕ) : ℝ) - 1))⁻¹ =
        (((j + M : ℕ) : ℝ) + 2 * (s : ℝ) + 1) * (majidianOddProd (j + M) s)⁻¹ := by
      rw [h1]; field_simp [hp1.ne', hp0.ne']
    have hq2 : (majidianPiDenom s 0 0 (((j + M : ℕ) : ℝ) + 1))⁻¹ =
        (((j + M : ℕ) : ℝ) - (2 * (s : ℝ) + 1)) * (majidianOddProd (j + M) s)⁻¹ := by
      have hne : (((j + M : ℕ) : ℝ) - (2 * (s : ℝ) + 1)) ≠ 0 := by
        have : ((2 * s + 2 : ℕ) : ℝ) ≤ ((j + M : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
        push_cast at this ⊢; linarith
      rw [h2]; field_simp [hp2.ne', hp0.ne', hne]
    have hcast1 : ((j + (M - 1) : ℕ) : ℝ) = ((j + M : ℕ) : ℝ) - 1 := by
      have heq : j + (M - 1) = j + M - 1 := by omega
      rw [heq, Nat.cast_sub (by omega : 1 ≤ j + M), Nat.cast_one]
    have hcast2 : ((j + 2 + (M - 1) : ℕ) : ℝ) = ((j + M : ℕ) : ℝ) + 1 := by
      have heq : j + 2 + (M - 1) = j + M + 1 := by omega
      rw [heq]; push_cast; ring
    dsimp only [v, majidianPiProd]
    rw [hcast1, hcast2, hq1, hq2]
    field_simp [hodd_pos.ne']
    push_cast; ring
  have hv_nn : ∀ n, 0 ≤ v n := fun n ↦ by
    dsimp only [v]
    refine mul_nonneg (by positivity) (majidianPiProd_pos ?_).le
    have : ((2 * s + 1 : ℕ) : ℝ) ≤ ((n + (M - 1) : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
    push_cast at this ⊢; linarith
  have hv_anti : Antitone v := fun n₁ n₂ h12 ↦ by
    dsimp only [v]
    refine mul_le_mul_of_nonneg_left (majidianPiProd_anti_eta ?_ (Nat.cast_le.mpr (by omega)))
      (by positivity)
    have : ((2 * s + 1 : ℕ) : ℝ) ≤ ((n₁ + (M - 1) : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
    push_cast at this ⊢; linarith
  have hv_lim : Tendsto v atTop (𝓝 0) := by
    have hmaj : ∀ n : ℕ, v n ≤ (1 / (2 * ((2 * s + 1 : ℕ) : ℝ))) * ((n : ℝ) + 1)⁻¹ := fun n ↦ by
      dsimp only [v]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hge : 2 * (s : ℝ) - (0 : ℤ) + 1 ≤ ((n + (M - 1) : ℕ) : ℝ) := by
        have : ((2 * s + 1 : ℕ) : ℝ) ≤ ((n + (M - 1) : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
        push_cast at this ⊢; linarith
      refine (majidianPiProd_le_inv_first_factor (by omega) hge).trans ?_
      refine inv_anti₀ (by positivity) ?_
      have : ((n + (2 * s + 1) : ℕ) : ℝ) ≤ ((n + (M - 1) : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
      push_cast at this ⊢; linarith
    have h0 : Tendsto (fun n : ℕ ↦
        (1 / (2 * ((2 * s + 1 : ℕ) : ℝ))) * ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero] using
        (tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).const_mul
          (1 / (2 * ((2 * s + 1 : ℕ) : ℝ)))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 hv_nn hmaj
  have hsum := hasSum_step_two_telescope hv_anti hv_lim
  have hv0 : v 0 =
      (1 / (2 * ((2 * s + 1 : ℕ) : ℝ))) * majidianPiProd s 0 0 ((M - 1 : ℕ) : ℝ) := by
    simp [v]
  have hv1 : v 1 = (1 / (2 * ((2 * s + 1 : ℕ) : ℝ))) * majidianPiProd s 0 0 (M : ℝ) := by
    dsimp only [v]
    congr 2
    exact_mod_cast (show 1 + (M - 1) = M by omega)
  rw [hv0, hv1, ← mul_add] at hsum
  exact hsum.congr_fun h_id

private lemma hasSum_majidianDecayBound (a b V : ℝ) {k M : ℕ} (hk1 : 1 ≤ k) (hM : k + 1 ≤ M) :
    Summable (fun j : ℕ ↦ majidianDecayBound a b V k (j + M)) ∧
    (k % 2 = 0 →
      (∑' j : ℕ, majidianDecayBound a b V k (j + M)) =
        ((b - a) / 2) ^ (k + 1) * (V / ((k : ℝ) * Real.pi)) *
          (majidianPiProd (k / 2) 1 1 ((M - 1 : ℕ) : ℝ) +
            majidianPiProd (k / 2) 1 1 (M : ℝ))) ∧
    (k % 2 ≠ 0 →
      (∑' j : ℕ, majidianDecayBound a b V k (j + M)) =
        ((b - a) / 2) ^ (k + 1) * (V / ((k : ℝ) * Real.pi)) *
          (majidianPiProd (k / 2) 0 0 ((M - 1 : ℕ) : ℝ) +
            majidianPiProd (k / 2) 0 0 (M : ℝ))) := by
  rcases Nat.even_or_odd' k with ⟨s, rfl | rfl⟩
  · have hs1 : 1 ≤ s := by omega
    have hsum := hasSum_inv_majidianEvenProd hs1 (by omega : 2 * s + 1 ≤ M)
    have hterm : (fun j : ℕ ↦ majidianDecayBound a b V (2 * s) (j + M)) =
        fun j : ℕ ↦ (((b - a) / 2) ^ (2 * s + 1) * (2 * V / Real.pi)) *
          (majidianEvenProd (j + M) s)⁻¹ := by
      ext j; rw [majidianDecayBound_even]; ring
    have hsum_scaled := hsum.mul_left (((b - a) / 2) ^ (2 * s + 1) * (2 * V / Real.pi))
    rw [← hterm] at hsum_scaled
    refine ⟨hsum_scaled.summable, fun _ ↦ ?_, fun hodd ↦ absurd (by simp) hodd⟩
    rw [hsum_scaled.tsum_eq]
    have hdiv : (2 * s) / 2 = s := by omega
    have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs1
    rw [hdiv]
    push_cast
    field_simp [hs_pos.ne', Real.pi_ne_zero]
    ring
  · have hsum := hasSum_inv_majidianOddProd s (by omega : 2 * s + 2 ≤ M)
    have hterm : (fun j : ℕ ↦ majidianDecayBound a b V (2 * s + 1) (j + M)) =
        fun j : ℕ ↦ (((b - a) / 2) ^ (2 * s + 2) * (2 * V / Real.pi)) *
          (majidianOddProd (j + M) s)⁻¹ := by
      ext j; rw [majidianDecayBound_odd]; ring
    have hsum_scaled := hsum.mul_left (((b - a) / 2) ^ (2 * s + 2) * (2 * V / Real.pi))
    rw [← hterm] at hsum_scaled
    refine ⟨hsum_scaled.summable, fun heven ↦ absurd heven (by omega),
      fun _ ↦ ?_⟩
    rw [hsum_scaled.tsum_eq]
    have hdiv : (2 * s + 1) / 2 = s := by omega
    have hodd_pos : (0 : ℝ) < ((2 * s + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [hdiv]
    push_cast at hodd_pos ⊢
    field_simp [hodd_pos.ne', Real.pi_ne_zero]

private lemma continuousOn_of_ftc {a b : ℝ} (hab : a ≤ b) {f f' : ℝ → ℝ}
    (hftc : ∀ x ∈ Set.Icc a b, f x - f a = ∫ t in a..x, f' t)
    (hint_ab : IntervalIntegrable f' volume a b) :
    ContinuousOn f (Set.Icc a b) := by
  have hcont : ContinuousOn (fun x : ℝ ↦ f a + ∫ t in a..x, f' t) (Set.Icc a b) := by
    refine continuousOn_const.add ?_
    have h0 := (hint_ab.absolutelyContinuousOnInterval_intervalIntegral
      (c := a) left_mem_uIcc).continuousOn
    rwa [Set.uIcc_of_le hab] at h0
  refine hcont.congr fun x hx ↦ ?_
  linarith [hftc x hx]

private lemma summable_intervalChebyshevCoeff_of_thm_coeffbound {a b : ℝ} (hab : a < b)
    {f : ℝ → ℝ} {k : ℕ} {derivIter : ℕ → ℝ → ℝ} (h0 : derivIter 0 = f)
    (hftc : ∀ r < k, ∀ x ∈ Set.Icc a b,
      derivIter r x - derivIter r a = ∫ t in a..x, derivIter (r + 1) t)
    (hint_ab : ∀ r < k, IntervalIntegrable (derivIter (r + 1)) volume a b)
    (hint : ∀ r < k,
      IntervalIntegrable (fun θ ↦ derivIter (r + 1) (affineMap a b (Real.cos θ))) volume 0 Real.pi)
    (hbv : BoundedVariationOn (derivIter k) (Set.Icc a b))
    (hca : ContinuousWithinAt (derivIter k) (Set.Icc a b) a)
    (hcb : ContinuousWithinAt (derivIter k) (Set.Icc a b) b)
    (hrc : ∀ x ∈ Set.Ioo a b, ContinuousWithinAt (derivIter k) (Set.Ici x) x)
    (hvt : chebyshevTVar a b (derivIter k) ≠ ⊤) (hk1 : 1 ≤ k) :
    Summable (fun m : ℕ ↦ |intervalChebyshevCoeff a b f m|) := by
  rw [← summable_nat_add_iff (k + 1)]
  obtain ⟨hsum_maj, _, _⟩ := hasSum_majidianDecayBound a b
    (chebyshevTVar a b (derivIter k)).toReal hk1 (le_rfl : k + 1 ≤ k + 1)
  exact Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
    (fun j ↦ thm_coeffbound hab h0 hftc hint_ab hint hbv hca hcb hrc hvt (by omega)) hsum_maj

/-- **Theorem 4.1 (`\label{thm:errestimate}`, interval-integral form)**:
under the hypotheses of Theorem 3.1 with $k \ge 1$, for all integers $n, d$ with $n - 1 \ge k$
and $k \le d \le 2n - k - 1$,
$\int_a^b |f(x) - \mathsf{C}_{d, n}[f](x)|\,\mathrm{d}x \le \mathbb{T}_{d, n}^{\mathrm{Maj}}$. -/
theorem thm_errestimate {a b : ℝ} (hab : a < b) {f : ℝ → ℝ} {k n d : ℕ}
    (hk1 : 1 ≤ k) (hkn : k + 1 ≤ n) (hkd : k ≤ d) (hdn : d ≤ 2 * n - k - 1)
    {derivIter : ℕ → ℝ → ℝ} (h0 : derivIter 0 = f)
    (hftc : ∀ r < k, ∀ x ∈ Set.Icc a b,
      derivIter r x - derivIter r a = ∫ t in a..x, derivIter (r + 1) t)
    (hint_ab : ∀ r < k, IntervalIntegrable (derivIter (r + 1)) volume a b)
    (hint : ∀ r < k,
      IntervalIntegrable (fun θ ↦ derivIter (r + 1) (affineMap a b (Real.cos θ))) volume 0 Real.pi)
    (hbv : BoundedVariationOn (derivIter k) (Set.Icc a b))
    (hca : ContinuousWithinAt (derivIter k) (Set.Icc a b) a)
    (hcb : ContinuousWithinAt (derivIter k) (Set.Icc a b) b)
    (hrc : ∀ x ∈ Set.Ioo a b, ContinuousWithinAt (derivIter k) (Set.Ici x) x)
    (hvt : chebyshevTVar a b (derivIter k) ≠ ⊤) :
    ∫ x in a..b, |f x - chebyshevApproxPartialSum a b n f d x| ≤
      majidianErrBound a b (chebyshevTVar a b (derivIter k)).toReal k n d := by
  have hf_cont : ContinuousOn f (Set.Icc a b) :=
    continuousOn_of_ftc hab.le (h0 ▸ hftc 0 hk1) (hint_ab 0 hk1)
  have hsum_all := summable_intervalChebyshevCoeff_of_thm_coeffbound hab h0 hftc hint_ab hint hbv
    hca hcb hrc hvt hk1
  set V : ℝ := (chebyshevTVar a b (derivIter k)).toReal
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  by_cases hlt : d < n
  · set l : ℕ := n - d
    have hd_eq : d = n - l := by omega
    have hlt' : n - l < n := by omega
    rw [hd_eq]
    have h_tail := integral_abs_sub_chebyshevApproxPartialSum_le_two_mul_tsum hab
      (by omega : 1 ≤ l) (by omega : l ≤ n) hf_cont hsum_all
    obtain ⟨hsum_maj, h_even, h_odd⟩ := hasSum_majidianDecayBound a b V hk1
      (by omega : k + 1 ≤ n - l + 1)
    have h_tsum_le : (∑' j : ℕ, |intervalChebyshevCoeff a b f (j + (n - l + 1))|) ≤
        ∑' j : ℕ, majidianDecayBound a b V k (j + (n - l + 1)) :=
      ((summable_nat_add_iff (n - l + 1)).mpr hsum_all).tsum_le_tsum
        (fun j ↦ thm_coeffbound hab h0 hftc hint_ab hint hbv hca hcb hrc hvt (by omega)) hsum_maj
    refine h_tail.trans ((mul_le_mul_of_nonneg_left h_tsum_le (by positivity)).trans_eq ?_)
    have hm1 : n - l + 1 - 1 = n - l := by omega
    have hshift : ((n - l + 1 : ℕ) : ℝ) = ((n - l : ℕ) : ℝ) + 1 := by push_cast; ring
    by_cases hpar : k % 2 = 0
    · rw [h_even hpar, hm1, hshift, ← majidianPiProd_add_one_beta]
      simp [majidianErrBound, hlt', hpar]
      ring
    · rw [h_odd hpar, hm1, hshift, ← majidianPiProd_add_one_beta]
      simp [majidianErrBound, hlt', hpar]
      ring
  · set l : ℕ := d - n
    have hd_eq : d = n + l := by omega
    have hge' : ¬(n + l < n) := by omega
    rw [hd_eq]
    have h_tail := integral_abs_sub_chebyshevApproxPartialSum_le_three_mul_tsum hab
      (by omega : l < n) hf_cont hsum_all
    obtain ⟨hsum_maj, h_even, h_odd⟩ := hasSum_majidianDecayBound a b V hk1
      (by omega : k + 1 ≤ n - l)
    have h_tsum_le : (∑' j : ℕ, |intervalChebyshevCoeff a b f (j + (n - l))|) ≤
        ∑' j : ℕ, majidianDecayBound a b V k (j + (n - l)) :=
      ((summable_nat_add_iff (n - l)).mpr hsum_all).tsum_le_tsum
        (fun j ↦ thm_coeffbound hab h0 hftc hint_ab hint hbv hca hcb hrc hvt (by omega)) hsum_maj
    refine h_tail.trans ((mul_le_mul_of_nonneg_left h_tsum_le (by positivity)).trans_eq ?_)
    have hm1 : ((n - l - 1 : ℕ) : ℝ) = ((n - l : ℕ) : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n - l), Nat.cast_one]
    have hidx : 2 * n - (n + l) = n - l := by omega
    by_cases hpar : k % 2 = 0
    · rw [h_even hpar, hm1, ← majidianPiProd_sub_one_beta]
      simp [majidianErrBound, hge', hpar, hidx, sub_eq_add_neg]
      ring
    · rw [h_odd hpar, hm1, ← majidianPiProd_sub_one_beta]
      simp [majidianErrBound, hge', hpar, hidx, sub_eq_add_neg]
      ring

/-- **Theorem 4.1 (`\label{thm:errestimate}`, `MeasureTheory.eLpNorm` form)**:
$\|f - \mathsf{C}_{d, n}[f]\|_{L^1([a, b])} \le \mathbb{T}_{d, n}^{\mathrm{Maj}}$. -/
theorem thm_errestimate_eLpNorm {a b : ℝ} (hab : a < b) {f : ℝ → ℝ} {k n d : ℕ}
    (hk1 : 1 ≤ k) (hkn : k + 1 ≤ n) (hkd : k ≤ d) (hdn : d ≤ 2 * n - k - 1)
    {derivIter : ℕ → ℝ → ℝ} (h0 : derivIter 0 = f)
    (hftc : ∀ r < k, ∀ x ∈ Set.Icc a b,
      derivIter r x - derivIter r a = ∫ t in a..x, derivIter (r + 1) t)
    (hint_ab : ∀ r < k, IntervalIntegrable (derivIter (r + 1)) volume a b)
    (hint : ∀ r < k,
      IntervalIntegrable (fun θ ↦ derivIter (r + 1) (affineMap a b (Real.cos θ))) volume 0 Real.pi)
    (hbv : BoundedVariationOn (derivIter k) (Set.Icc a b))
    (hca : ContinuousWithinAt (derivIter k) (Set.Icc a b) a)
    (hcb : ContinuousWithinAt (derivIter k) (Set.Icc a b) b)
    (hrc : ∀ x ∈ Set.Ioo a b, ContinuousWithinAt (derivIter k) (Set.Ici x) x)
    (hvt : chebyshevTVar a b (derivIter k) ≠ ⊤) :
    (MeasureTheory.eLpNorm (fun x ↦ f x - chebyshevApproxPartialSum a b n f d x) 1
      (MeasureTheory.volume.restrict (Set.Icc a b))).toReal ≤
      majidianErrBound a b (chebyshevTVar a b (derivIter k)).toReal k n d := by
  have hf_cont : ContinuousOn f (Set.Icc a b) :=
    continuousOn_of_ftc hab.le (h0 ▸ hftc 0 hk1) (hint_ab 0 hk1)
  have hsum_all := summable_intervalChebyshevCoeff_of_thm_coeffbound hab h0 hftc hint_ab hint hbv
    hca hcb hrc hvt hk1
  set V : ℝ := (chebyshevTVar a b (derivIter k)).toReal
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  by_cases hlt : d < n
  · set l : ℕ := n - d
    have hd_eq : d = n - l := by omega
    have hlt' : n - l < n := by omega
    rw [hd_eq]
    have h_tail := toReal_eLpNorm_sub_chebyshevApproxPartialSum_le_two_mul_tsum hab
      (by omega : 1 ≤ l) (by omega : l ≤ n) hf_cont hsum_all
    obtain ⟨hsum_maj, h_even, h_odd⟩ := hasSum_majidianDecayBound a b V hk1
      (by omega : k + 1 ≤ n - l + 1)
    have h_tsum_le : (∑' j : ℕ, |intervalChebyshevCoeff a b f (j + (n - l + 1))|) ≤
        ∑' j : ℕ, majidianDecayBound a b V k (j + (n - l + 1)) :=
      ((summable_nat_add_iff (n - l + 1)).mpr hsum_all).tsum_le_tsum
        (fun j ↦ thm_coeffbound hab h0 hftc hint_ab hint hbv hca hcb hrc hvt (by omega)) hsum_maj
    refine h_tail.trans ((mul_le_mul_of_nonneg_left h_tsum_le (by positivity)).trans_eq ?_)
    have hm1 : n - l + 1 - 1 = n - l := by omega
    have hshift : ((n - l + 1 : ℕ) : ℝ) = ((n - l : ℕ) : ℝ) + 1 := by push_cast; ring
    by_cases hpar : k % 2 = 0
    · rw [h_even hpar, hm1, hshift, ← majidianPiProd_add_one_beta]
      simp [majidianErrBound, hlt', hpar]
      ring
    · rw [h_odd hpar, hm1, hshift, ← majidianPiProd_add_one_beta]
      simp [majidianErrBound, hlt', hpar]
      ring
  · set l : ℕ := d - n
    have hd_eq : d = n + l := by omega
    have hge' : ¬(n + l < n) := by omega
    rw [hd_eq]
    have h_tail := toReal_eLpNorm_sub_chebyshevApproxPartialSum_le_three_mul_tsum hab
      (by omega : l < n) hf_cont hsum_all
    obtain ⟨hsum_maj, h_even, h_odd⟩ := hasSum_majidianDecayBound a b V hk1
      (by omega : k + 1 ≤ n - l)
    have h_tsum_le : (∑' j : ℕ, |intervalChebyshevCoeff a b f (j + (n - l))|) ≤
        ∑' j : ℕ, majidianDecayBound a b V k (j + (n - l)) :=
      ((summable_nat_add_iff (n - l)).mpr hsum_all).tsum_le_tsum
        (fun j ↦ thm_coeffbound hab h0 hftc hint_ab hint hbv hca hcb hrc hvt (by omega)) hsum_maj
    refine h_tail.trans ((mul_le_mul_of_nonneg_left h_tsum_le (by positivity)).trans_eq ?_)
    have hm1 : ((n - l - 1 : ℕ) : ℝ) = ((n - l : ℕ) : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n - l), Nat.cast_one]
    have hidx : 2 * n - (n + l) = n - l := by omega
    by_cases hpar : k % 2 = 0
    · rw [h_even hpar, hm1, ← majidianPiProd_sub_one_beta]
      simp [majidianErrBound, hge', hpar, hidx, sub_eq_add_neg]
      ring
    · rw [h_odd hpar, hm1, ← majidianPiProd_sub_one_beta]
      simp [majidianErrBound, hge', hpar, hidx, sub_eq_add_neg]
      ring

/-! ### Remark 4.1 (`\label{UB.behavior.remark}`): symmetry and monotonicity in $d$ -/

/-- **Remark 4.1 (`\label{UB.behavior.remark}`, symmetry identity)**:
for $0 \le l \le n - k - 1$ and $k \ge 1$,
$\mathbb{T}_{n - l - 1, n}^{\mathrm{Maj}} = \frac{2}{3}\mathbb{T}_{n + l, n}^{\mathrm{Maj}}$. -/
theorem remark_ub_behavior_symmetry (a b V : ℝ) {k n l : ℕ}
    (hk1 : 1 ≤ k) (hln : l + k + 1 ≤ n) :
    majidianErrBound a b V k n (n - l - 1) = (2 / 3) * majidianErrBound a b V k n (n + l) := by
  have hlt : n - l - 1 < n := by omega
  have hge : ¬(n + l < n) := by omega
  have hidx1 : 2 * n - (n + l) = n - l := by omega
  have hidx2 : ((n - l - 1 : ℕ) : ℝ) = ((n - l : ℕ) : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n - l), Nat.cast_one]
  by_cases hpar : k % 2 = 0
  · simp only [majidianErrBound, hlt, ↓reduceIte, hge, hpar, hidx1, hidx2,
      ← majidianPiProd_sub_one_beta]
    have h0 : (1 : ℤ) - 1 = 0 := rfl
    have h1 : (2 : ℤ) - 1 = 1 := rfl
    rw [h0, h1]
    ring
  · simp only [majidianErrBound, hlt, ↓reduceIte, hge, hpar, hidx1, hidx2,
      ← majidianPiProd_sub_one_beta]
    have h0 : (0 : ℤ) - 1 = -1 := rfl
    have h1 : (1 : ℤ) - 1 = 0 := rfl
    rw [h0, h1]
    ring

/-- **Remark 4.1 (`\label{UB.behavior.remark}`, decrease for $d < n$)**:
for fixed $n$ and $k \le d_1 \le d_2 < n$ ($k \ge 1$, $a \le b$, $0 \le V$),
$\mathbb{T}_{d_2, n}^{\mathrm{Maj}} \le \mathbb{T}_{d_1, n}^{\mathrm{Maj}}$. -/
theorem remark_ub_behavior_anti_lt {a b V : ℝ} (hab : a ≤ b) (hV : 0 ≤ V) {k n d₁ d₂ : ℕ}
    (hk1 : 1 ≤ k) (hkd₁ : k ≤ d₁) (hd12 : d₁ ≤ d₂) (hd₂n : d₂ < n) :
    majidianErrBound a b V k n d₂ ≤ majidianErrBound a b V k n d₁ := by
  have hd₁n : d₁ < n := lt_of_le_of_lt hd12 hd₂n
  have hba : 0 ≤ (b - a) / 2 := by linarith
  by_cases hpar : k % 2 = 0
  · obtain ⟨s, rfl⟩ : ∃ s, k = 2 * s := ⟨k / 2, by omega⟩
    simp only [majidianErrBound, hd₁n, hd₂n, ↓reduceIte, hpar]
    have hdiv : (2 * s) / 2 = s := by omega
    rw [hdiv]
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · refine majidianPiProd_anti_eta ?_ (Nat.cast_le.mpr hd12)
      have : ((2 * s : ℕ) : ℝ) ≤ (d₁ : ℝ) := Nat.cast_le.mpr hkd₁
      push_cast at this ⊢; linarith
    · refine majidianPiProd_anti_eta ?_ (Nat.cast_le.mpr hd12)
      have : ((2 * s : ℕ) : ℝ) ≤ (d₁ : ℝ) := Nat.cast_le.mpr hkd₁
      push_cast at this ⊢; linarith
  · obtain ⟨s, rfl⟩ : ∃ s, k = 2 * s + 1 := ⟨k / 2, by omega⟩
    simp only [majidianErrBound, hd₁n, hd₂n, ↓reduceIte, hpar]
    have hdiv : (2 * s + 1) / 2 = s := by omega
    rw [hdiv]
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · refine majidianPiProd_anti_eta ?_ (Nat.cast_le.mpr hd12)
      have : ((2 * s + 1 : ℕ) : ℝ) ≤ (d₁ : ℝ) := Nat.cast_le.mpr hkd₁
      push_cast at this ⊢; linarith
    · refine majidianPiProd_anti_eta ?_ (Nat.cast_le.mpr hd12)
      have : ((2 * s + 1 : ℕ) : ℝ) ≤ (d₁ : ℝ) := Nat.cast_le.mpr hkd₁
      push_cast at this ⊢; linarith

/-- **Remark 4.1 (`\label{UB.behavior.remark}`, increase for $d \ge n$)**:
for fixed $n \ge k \ge 1$ and $n \le d_1 \le d_2 \le 2n - k - 1$ ($a \le b$, $0 \le V$),
$\mathbb{T}_{d_1, n}^{\mathrm{Maj}} \le \mathbb{T}_{d_2, n}^{\mathrm{Maj}}$. -/
theorem remark_ub_behavior_mono_ge {a b V : ℝ} (hab : a ≤ b) (hV : 0 ≤ V) {k n d₁ d₂ : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (hnd₁ : n ≤ d₁) (hd12 : d₁ ≤ d₂) (hd₂n : d₂ ≤ 2 * n - k - 1) :
    majidianErrBound a b V k n d₁ ≤ majidianErrBound a b V k n d₂ := by
  have hge₁ : ¬(d₁ < n) := by omega
  have hge₂ : ¬(d₂ < n) := by omega
  have hba : 0 ≤ (b - a) / 2 := by linarith
  have h_eta_le : ((2 * n - d₂ : ℕ) : ℝ) ≤ ((2 * n - d₁ : ℕ) : ℝ) :=
    Nat.cast_le.mpr (by omega)
  by_cases hpar : k % 2 = 0
  · obtain ⟨s, rfl⟩ : ∃ s, k = 2 * s := ⟨k / 2, by omega⟩
    have hlow_nat : 2 * s + 1 ≤ 2 * n - d₂ := by clear hpar; omega
    have hlow : ((2 * s + 1 : ℕ) : ℝ) ≤ ((2 * n - d₂ : ℕ) : ℝ) := Nat.cast_le.mpr hlow_nat
    simp only [majidianErrBound, hge₁, hge₂, ↓reduceIte, hpar]
    have hdiv : (2 * s) / 2 = s := by omega
    rw [hdiv]
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · refine majidianPiProd_anti_eta ?_ h_eta_le
      push_cast at hlow ⊢; linarith
    · refine majidianPiProd_anti_eta ?_ h_eta_le
      push_cast at hlow ⊢; linarith
  · obtain ⟨s, rfl⟩ : ∃ s, k = 2 * s + 1 := ⟨k / 2, by omega⟩
    have hlow_nat : 2 * s + 2 ≤ 2 * n - d₂ := by clear hpar; omega
    have hlow : ((2 * s + 2 : ℕ) : ℝ) ≤ ((2 * n - d₂ : ℕ) : ℝ) := Nat.cast_le.mpr hlow_nat
    simp only [majidianErrBound, hge₁, hge₂, ↓reduceIte, hpar]
    have hdiv : (2 * s + 1) / 2 = s := by omega
    rw [hdiv]
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · refine majidianPiProd_anti_eta ?_ h_eta_le
      push_cast at hlow ⊢; linarith
    · refine majidianPiProd_anti_eta ?_ h_eta_le
      push_cast at hlow ⊢; linarith

/-! ### Xiang $L^1$ error bound and Theorem 4.2 (`\label{thm:errestxiang18}`) -/

/-- Xiang-based $L^1([a, b])$ error bound $\mathbb{T}_{d, n}^{\mathrm{Xiang}}$
(Theorem 4.2, Eqs. 4.8–4.9):
* for $d < n$ ($d = n - l$),
  $\frac{4 V_k (b - a)^{k + 1}}{4^k k \pi}\sum_{j = 0}^{k} \binom{k}{j}
  \frac{1}{(d + j)(d + j - 1)\cdots(d + j - k + 1)}$;
* for $d \ge n$ ($d = n + l$, so $n - l = 2n - d$),
  $\frac{6 V_k (b - a)^{k + 1}}{4^k k \pi}\sum_{j = 0}^{k} \binom{k}{j}
  \frac{1}{(2n - d + j - 1)(2n - d + j - 2)\cdots(2n - d + j - k)}$. -/
noncomputable def xiangErrBound (a b V : ℝ) (k n d : ℕ) : ℝ :=
  if d < n then
    (4 * V * (b - a) ^ (k + 1) / ((4 : ℝ) ^ k * (k : ℝ) * Real.pi)) *
      ∑ j ∈ Finset.range (k + 1),
        ((Nat.choose k j : ℝ) / fallingProd ((d + j : ℕ) : ℝ) (k - 1))
  else
    (6 * V * (b - a) ^ (k + 1) / ((4 : ℝ) ^ k * (k : ℝ) * Real.pi)) *
      ∑ j ∈ Finset.range (k + 1),
        ((Nat.choose k j : ℝ) / fallingProd (((2 * n - d + j : ℕ) : ℝ) - 1) (k - 1))

theorem xiangErrBound_def (a b V : ℝ) (k n d : ℕ) :
    xiangErrBound a b V k n d =
      if d < n then
        (4 * V * (b - a) ^ (k + 1) / ((4 : ℝ) ^ k * (k : ℝ) * Real.pi)) *
          ∑ j ∈ Finset.range (k + 1),
            ((Nat.choose k j : ℝ) / fallingProd ((d + j : ℕ) : ℝ) (k - 1))
      else
        (6 * V * (b - a) ^ (k + 1) / ((4 : ℝ) ^ k * (k : ℝ) * Real.pi)) *
          ∑ j ∈ Finset.range (k + 1),
            ((Nat.choose k j : ℝ) / fallingProd (((2 * n - d + j : ℕ) : ℝ) - 1) (k - 1)) :=
  rfl

private lemma fallingProd_mono_of_pos {x₁ x₂ : ℝ} {m : ℕ} (hx₁ : (m : ℝ) < x₁) (h12 : x₁ ≤ x₂) :
    fallingProd x₁ m ≤ fallingProd x₂ m := by
  rw [fallingProd_def, fallingProd_def]
  refine prod_le_prod_real _ (fun r hr ↦ ?_) (fun _ _ ↦ by linarith)
  have hr_le : (r : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))
  linarith

private lemma fallingProd_ge_first_of_ge {x : ℝ} {m : ℕ} (hx : (m : ℝ) + 1 ≤ x) :
    x ≤ fallingProd x m := by
  have hx_nn : 0 ≤ x := by linarith
  have hmem : 0 ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ m)
  have hset : Finset.range (m + 1) = insert 0 ((Finset.range (m + 1)).erase 0) :=
    (Finset.insert_erase hmem).symm
  have hrem_ge : 1 ≤ ∏ r ∈ (Finset.range (m + 1)).erase 0, (x - (r : ℝ)) := by
    refine one_le_prod_real _ fun r hr ↦ ?_
    rw [Finset.mem_erase, Finset.mem_range] at hr
    have hr_le : (r : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (Nat.lt_succ_iff.mp hr.2)
    linarith
  rw [fallingProd_def, hset, Finset.prod_insert (Finset.notMem_erase _ _)]
  simp only [Nat.cast_zero, sub_zero]
  calc x = x * 1 := (mul_one x).symm
    _ ≤ x * ∏ r ∈ (Finset.range (m + 1)).erase 0, (x - (r : ℝ)) :=
        mul_le_mul_of_nonneg_left hrem_ge hx_nn

private lemma hasSum_inv_fallingProd {k m₀ : ℕ} (hk : 1 ≤ k) (hm₀ : k + 1 ≤ m₀) :
    HasSum (fun j : ℕ ↦ (fallingProd ((j + m₀ : ℕ) : ℝ) k)⁻¹)
      ((1 / (k : ℝ)) * (fallingProd ((m₀ : ℝ) - 1) (k - 1))⁻¹) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [Nat.succ_eq_add_one] at hm₀ ⊢
  simp only [add_tsub_cancel_right]
  have hm₀_ge : (m : ℝ) + 2 ≤ (m₀ : ℝ) := by
    have h := Nat.cast_le (α := ℝ).mpr hm₀
    push_cast at h
    linarith
  let u : ℕ → ℝ := fun j ↦
    (1 / ((m + 1 : ℕ) : ℝ)) * (fallingProd ((j : ℝ) + (m₀ : ℝ) - 1) m)⁻¹
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hu_pos : ∀ j : ℕ, 0 < fallingProd ((j : ℝ) + (m₀ : ℝ) - 1) m := fun j ↦ by
    refine fallingProd_pos ?_
    have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    linarith
  have h_id : ∀ j : ℕ, (fallingProd ((j + m₀ : ℕ) : ℝ) (m + 1))⁻¹ = u j - u (j + 1) := by
    intro j
    have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    let y : ℝ := (j : ℝ) + (m₀ : ℝ) - 1
    have hy_gt : (m : ℝ) < y := by dsimp [y]; linarith
    have hy1_gt : 0 < y + 1 := by linarith
    have hy1 : ((j + m₀ : ℕ) : ℝ) = y + 1 := by dsimp [y]; push_cast; ring
    have hy2 : ((j + 1 : ℕ) : ℝ) + (m₀ : ℝ) - 1 = y + 1 := by dsimp [y]; push_cast; ring
    have hfp_l : fallingProd (y + 1) (m + 1) = (y + 1) * fallingProd y m :=
      fallingProd_succ_left y m
    have hfp_r : fallingProd (y + 1) (m + 1) =
        fallingProd (y + 1) m * ((y + 1) - ((m + 1 : ℕ) : ℝ)) :=
      fallingProd_succ_right (y + 1) m
    have hq1 : (fallingProd y m)⁻¹ = (y + 1) * (fallingProd (y + 1) (m + 1))⁻¹ := by
      rw [hfp_l, mul_inv, mul_left_comm, ← mul_assoc, inv_mul_cancel₀ hy1_gt.ne', one_mul]
    have hq2 : (fallingProd (y + 1) m)⁻¹ =
        ((y + 1) - ((m + 1 : ℕ) : ℝ)) * (fallingProd (y + 1) (m + 1))⁻¹ := by
      have hfac_ne : (y + 1) - ((m + 1 : ℕ) : ℝ) ≠ 0 := by push_cast; linarith
      rw [hfp_r, mul_inv, mul_comm (fallingProd (y + 1) m)⁻¹, ← mul_assoc,
        mul_inv_cancel₀ hfac_ne, one_mul]
    have hsum_fac : (y + 1) - ((y + 1) - ((m + 1 : ℕ) : ℝ)) = ((m + 1 : ℕ) : ℝ) := by ring
    dsimp only [u]
    rw [hy1, hy2]
    calc (fallingProd (y + 1) (m + 1))⁻¹
        = (1 / ((m + 1 : ℕ) : ℝ)) * (((m + 1 : ℕ) : ℝ) * (fallingProd (y + 1) (m + 1))⁻¹) := by
            rw [← mul_assoc, one_div_mul_cancel hm1_pos.ne', one_mul]
      _ = (1 / ((m + 1 : ℕ) : ℝ)) *
            (((y + 1) - ((y + 1) - ((m + 1 : ℕ) : ℝ))) * (fallingProd (y + 1) (m + 1))⁻¹) := by
            rw [hsum_fac]
      _ = (1 / ((m + 1 : ℕ) : ℝ)) * (fallingProd y m)⁻¹ -
            (1 / ((m + 1 : ℕ) : ℝ)) * (fallingProd (y + 1) m)⁻¹ := by
            rw [sub_mul, mul_sub, hq1, hq2]
  have hu_nn : ∀ j, 0 ≤ u j := fun j ↦ mul_nonneg (by positivity) (inv_pos.mpr (hu_pos j)).le
  have hu_anti : Antitone u := fun j₁ j₂ h12 ↦ by
    dsimp only [u]
    refine mul_le_mul_of_nonneg_left (inv_anti₀ (hu_pos j₁) (fallingProd_mono_of_pos ?_ ?_))
      (by positivity)
    · have hj_nn : (0 : ℝ) ≤ (j₁ : ℝ) := Nat.cast_nonneg j₁
      linarith
    · have : (j₁ : ℝ) ≤ (j₂ : ℝ) := Nat.cast_le.mpr h12
      linarith
  have hu_lim : Tendsto u atTop (𝓝 0) := by
    have hmaj : ∀ j : ℕ, u j ≤ (1 / ((m + 1 : ℕ) : ℝ)) * ((j : ℝ) + 1)⁻¹ := fun j ↦ by
      dsimp only [u]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      have hge : (m : ℝ) + 1 ≤ (j : ℝ) + (m₀ : ℝ) - 1 := by linarith
      refine (inv_anti₀ (by linarith) (fallingProd_ge_first_of_ge hge)).trans ?_
      refine inv_anti₀ (by positivity) ?_
      linarith
    have h0 : Tendsto (fun j : ℕ ↦ (1 / ((m + 1 : ℕ) : ℝ)) * ((j : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      have h_add : Tendsto (fun j : ℕ ↦ (j : ℝ) + 1) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      simpa only [Function.comp_def, mul_zero] using
        (tendsto_inv_atTop_zero.comp h_add).const_mul (1 / ((m + 1 : ℕ) : ℝ))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 hu_nn hmaj
  rw [hasSum_iff_tendsto_nat_of_nonneg fun j ↦ by
    rw [h_id j]; exact sub_nonneg.mpr (hu_anti (Nat.le_succ j))]
  have hpart : ∀ N : ℕ, (∑ j ∈ Finset.range N, (fallingProd ((j + m₀ : ℕ) : ℝ) (m + 1))⁻¹) =
      u 0 - u N := fun N ↦ by
    simp_rw [h_id]
    exact Finset.sum_range_sub' u N
  simp_rw [hpart]
  have hu0 : u 0 = (1 / ((m + 1 : ℕ) : ℝ)) * (fallingProd ((m₀ : ℝ) - 1) m)⁻¹ := by
    simp [u]
  rw [hu0]
  simpa only [sub_zero] using tendsto_const_nhds.sub hu_lim

private lemma hasSum_xiangDecayBound (a b V : ℝ) {k M : ℕ} (hk1 : 1 ≤ k) (hM : k + 1 ≤ M) :
    Summable (fun j : ℕ ↦ xiangDecayBound a b V k (j + M)) ∧
    (∑' j : ℕ, xiangDecayBound a b V k (j + M)) =
      (2 * V * ((b - a) / 4) ^ k / ((k : ℝ) * Real.pi)) *
        ∑ i ∈ Finset.range (k + 1),
          ((Nat.choose k i : ℝ) / fallingProd (((M + i : ℕ) : ℝ) - 1) (k - 1)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hterm_hasSum : ∀ i ∈ Finset.range (k + 1),
      HasSum (fun j : ℕ ↦
        (Nat.choose k i : ℝ) / fallingProd (((j + M) + i : ℕ) : ℝ) k)
        ((Nat.choose k i : ℝ) *
          ((1 / (k : ℝ)) * (fallingProd (((M + i : ℕ) : ℝ) - 1) (k - 1))⁻¹)) := by
    intro i _
    have hs := (hasSum_inv_fallingProd hk1 (by omega : k + 1 ≤ M + i)).mul_left (Nat.choose k i : ℝ)
    refine hs.congr_fun fun j ↦ ?_
    have hidx : j + (M + i) = (j + M) + i := by omega
    rw [hidx, div_eq_mul_inv]
  have hsum_inner : HasSum
      (fun j : ℕ ↦ ∑ i ∈ Finset.range (k + 1),
        (Nat.choose k i : ℝ) / fallingProd (((j + M) + i : ℕ) : ℝ) k)
      (∑ i ∈ Finset.range (k + 1),
        (Nat.choose k i : ℝ) *
          ((1 / (k : ℝ)) * (fallingProd (((M + i : ℕ) : ℝ) - 1) (k - 1))⁻¹)) :=
    hasSum_sum hterm_hasSum
  have hsum_full := hsum_inner.mul_left ((2 * V / Real.pi) * ((b - a) / 4) ^ k)
  have hfn_eq : (fun j : ℕ ↦ xiangDecayBound a b V k (j + M)) =
      fun j : ℕ ↦ ((2 * V / Real.pi) * ((b - a) / 4) ^ k) *
        ∑ i ∈ Finset.range (k + 1),
          (Nat.choose k i : ℝ) / fallingProd (((j + M) + i : ℕ) : ℝ) k := by
    ext j; rfl
  rw [← hfn_eq] at hsum_full
  refine ⟨hsum_full.summable, ?_⟩
  rw [hsum_full.tsum_eq]
  have hfact : ∀ i ∈ Finset.range (k + 1),
      (Nat.choose k i : ℝ) *
        ((1 / (k : ℝ)) * (fallingProd (((M + i : ℕ) : ℝ) - 1) (k - 1))⁻¹) =
      (1 / (k : ℝ)) *
        ((Nat.choose k i : ℝ) / fallingProd (((M + i : ℕ) : ℝ) - 1) (k - 1)) := by
    intro i _; ring
  rw [Finset.sum_congr rfl hfact, ← Finset.mul_sum (a := 1 / (k : ℝ))]
  ring

private lemma summable_intervalChebyshevCoeff_of_thm_decayc {a b : ℝ} (hab : a < b)
    {f : ℝ → ℝ} {k : ℕ} {derivIter : ℕ → ℝ → ℝ} (h0 : derivIter 0 = f)
    (hftc : ∀ r < k, ∀ x ∈ Set.Icc a b,
      derivIter r x - derivIter r a = ∫ t in a..x, derivIter (r + 1) t)
    (hint_ab : ∀ r < k, IntervalIntegrable (derivIter (r + 1)) volume a b)
    (hint : ∀ r < k,
      IntervalIntegrable (fun θ ↦ derivIter (r + 1) (affineMap a b (Real.cos θ))) volume 0 Real.pi)
    (hbv : BoundedVariationOn (derivIter k) (Set.Icc a b)) (hk1 : 1 ≤ k) :
    Summable (fun m : ℕ ↦ |intervalChebyshevCoeff a b f m|) := by
  rw [← summable_nat_add_iff (k + 1)]
  obtain ⟨_, hdecay⟩ := thm_decayc_jinV_k hab h0 hftc hint_ab hint hbv
  obtain ⟨hsum_x, _⟩ := hasSum_xiangDecayBound a b
    (eVariationOn (derivIter k) (Set.Icc a b)).toReal hk1 (le_rfl : k + 1 ≤ k + 1)
  exact Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
    (fun j ↦ hdecay hk1 (by omega)) hsum_x

/-- **Theorem 4.2 (`\label{thm:errestxiang18}`, interval-integral form)**:
under the hypotheses of Theorem 3.2 with $k \ge 1$, for all integers $n, d$ with $n \ge k$ and
$k \le d \le 2n - k - 1$,
$\int_a^b |f(x) - \mathsf{C}_{d, n}[f](x)|\,\mathrm{d}x \le \mathbb{T}_{d, n}^{\mathrm{Xiang}}$. -/
theorem thm_errestxiang18 {a b : ℝ} (hab : a < b) {f : ℝ → ℝ} {k n d : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (hkd : k ≤ d) (hdn : d ≤ 2 * n - k - 1)
    {derivIter : ℕ → ℝ → ℝ} (h0 : derivIter 0 = f)
    (hftc : ∀ r < k, ∀ x ∈ Set.Icc a b,
      derivIter r x - derivIter r a = ∫ t in a..x, derivIter (r + 1) t)
    (hint_ab : ∀ r < k, IntervalIntegrable (derivIter (r + 1)) volume a b)
    (hint : ∀ r < k,
      IntervalIntegrable (fun θ ↦ derivIter (r + 1) (affineMap a b (Real.cos θ))) volume 0 Real.pi)
    (hbv : BoundedVariationOn (derivIter k) (Set.Icc a b)) :
    ∫ x in a..b, |f x - chebyshevApproxPartialSum a b n f d x| ≤
      xiangErrBound a b (eVariationOn (derivIter k) (Set.Icc a b)).toReal k n d := by
  have hf_cont : ContinuousOn f (Set.Icc a b) :=
    continuousOn_of_ftc hab.le (h0 ▸ hftc 0 hk1) (hint_ab 0 hk1)
  have hsum_all := summable_intervalChebyshevCoeff_of_thm_decayc hab h0 hftc hint_ab hint hbv hk1
  obtain ⟨_, hdecay⟩ := thm_decayc_jinV_k hab h0 hftc hint_ab hint hbv
  set V : ℝ := (eVariationOn (derivIter k) (Set.Icc a b)).toReal
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  by_cases hlt : d < n
  · set l : ℕ := n - d
    have hd_eq : d = n - l := by omega
    have hlt' : n - l < n := by omega
    rw [hd_eq]
    have h_tail := integral_abs_sub_chebyshevApproxPartialSum_le_two_mul_tsum hab
      (by omega : 1 ≤ l) (by omega : l ≤ n) hf_cont hsum_all
    obtain ⟨hsum_x, htsum_x⟩ := hasSum_xiangDecayBound a b V hk1 (by omega : k + 1 ≤ n - l + 1)
    have h_tsum_le : (∑' j : ℕ, |intervalChebyshevCoeff a b f (j + (n - l + 1))|) ≤
        ∑' j : ℕ, xiangDecayBound a b V k (j + (n - l + 1)) :=
      ((summable_nat_add_iff (n - l + 1)).mpr hsum_all).tsum_le_tsum
        (fun j ↦ hdecay hk1 (by omega)) hsum_x
    refine h_tail.trans ((mul_le_mul_of_nonneg_left h_tsum_le (by positivity)).trans_eq ?_)
    rw [htsum_x]
    simp only [xiangErrBound, hlt', ↓reduceIte]
    have h_sum_eq :
        (∑ i ∈ Finset.range (k + 1),
          ((Nat.choose k i : ℝ) / fallingProd ((((n - l + 1) + i : ℕ) : ℝ) - 1) (k - 1))) =
        ∑ i ∈ Finset.range (k + 1),
          ((Nat.choose k i : ℝ) / fallingProd ((n - l + i : ℕ) : ℝ) (k - 1)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 2
      have hidx : (n - l + 1) + i = (n - l + i) + 1 := by omega
      rw [hidx]; push_cast; ring
    rw [h_sum_eq, div_pow, pow_succ]
    field_simp [hk_pos.ne', Real.pi_ne_zero]
    ring
  · set l : ℕ := d - n
    have hd_eq : d = n + l := by omega
    have hge' : ¬(n + l < n) := by omega
    rw [hd_eq]
    have h_tail := integral_abs_sub_chebyshevApproxPartialSum_le_three_mul_tsum hab
      (by omega : l < n) hf_cont hsum_all
    obtain ⟨hsum_x, htsum_x⟩ := hasSum_xiangDecayBound a b V hk1 (by omega : k + 1 ≤ n - l)
    have h_tsum_le : (∑' j : ℕ, |intervalChebyshevCoeff a b f (j + (n - l))|) ≤
        ∑' j : ℕ, xiangDecayBound a b V k (j + (n - l)) :=
      ((summable_nat_add_iff (n - l)).mpr hsum_all).tsum_le_tsum
        (fun j ↦ hdecay hk1 (by omega)) hsum_x
    refine h_tail.trans ((mul_le_mul_of_nonneg_left h_tsum_le (by positivity)).trans_eq ?_)
    rw [htsum_x]
    have hidx : 2 * n - (n + l) = n - l := by omega
    simp only [xiangErrBound, hge', ↓reduceIte, hidx]
    rw [div_pow, pow_succ]
    field_simp [hk_pos.ne', Real.pi_ne_zero]
    ring

/-- **Theorem 4.2 (`\label{thm:errestxiang18}`, `MeasureTheory.eLpNorm` form)**:
$\|f - \mathsf{C}_{d, n}[f]\|_{L^1([a, b])} \le \mathbb{T}_{d, n}^{\mathrm{Xiang}}$. -/
theorem thm_errestxiang18_eLpNorm {a b : ℝ} (hab : a < b) {f : ℝ → ℝ} {k n d : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (hkd : k ≤ d) (hdn : d ≤ 2 * n - k - 1)
    {derivIter : ℕ → ℝ → ℝ} (h0 : derivIter 0 = f)
    (hftc : ∀ r < k, ∀ x ∈ Set.Icc a b,
      derivIter r x - derivIter r a = ∫ t in a..x, derivIter (r + 1) t)
    (hint_ab : ∀ r < k, IntervalIntegrable (derivIter (r + 1)) volume a b)
    (hint : ∀ r < k,
      IntervalIntegrable (fun θ ↦ derivIter (r + 1) (affineMap a b (Real.cos θ))) volume 0 Real.pi)
    (hbv : BoundedVariationOn (derivIter k) (Set.Icc a b)) :
    (MeasureTheory.eLpNorm (fun x ↦ f x - chebyshevApproxPartialSum a b n f d x) 1
      (MeasureTheory.volume.restrict (Set.Icc a b))).toReal ≤
      xiangErrBound a b (eVariationOn (derivIter k) (Set.Icc a b)).toReal k n d := by
  have hf_cont : ContinuousOn f (Set.Icc a b) :=
    continuousOn_of_ftc hab.le (h0 ▸ hftc 0 hk1) (hint_ab 0 hk1)
  have hsum_all := summable_intervalChebyshevCoeff_of_thm_decayc hab h0 hftc hint_ab hint hbv hk1
  obtain ⟨_, hdecay⟩ := thm_decayc_jinV_k hab h0 hftc hint_ab hint hbv
  set V : ℝ := (eVariationOn (derivIter k) (Set.Icc a b)).toReal
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  by_cases hlt : d < n
  · set l : ℕ := n - d
    have hd_eq : d = n - l := by omega
    have hlt' : n - l < n := by omega
    rw [hd_eq]
    have h_tail := toReal_eLpNorm_sub_chebyshevApproxPartialSum_le_two_mul_tsum hab
      (by omega : 1 ≤ l) (by omega : l ≤ n) hf_cont hsum_all
    obtain ⟨hsum_x, htsum_x⟩ := hasSum_xiangDecayBound a b V hk1 (by omega : k + 1 ≤ n - l + 1)
    have h_tsum_le : (∑' j : ℕ, |intervalChebyshevCoeff a b f (j + (n - l + 1))|) ≤
        ∑' j : ℕ, xiangDecayBound a b V k (j + (n - l + 1)) :=
      ((summable_nat_add_iff (n - l + 1)).mpr hsum_all).tsum_le_tsum
        (fun j ↦ hdecay hk1 (by omega)) hsum_x
    refine h_tail.trans ((mul_le_mul_of_nonneg_left h_tsum_le (by positivity)).trans_eq ?_)
    rw [htsum_x]
    simp only [xiangErrBound, hlt', ↓reduceIte]
    have h_sum_eq :
        (∑ i ∈ Finset.range (k + 1),
          ((Nat.choose k i : ℝ) / fallingProd ((((n - l + 1) + i : ℕ) : ℝ) - 1) (k - 1))) =
        ∑ i ∈ Finset.range (k + 1),
          ((Nat.choose k i : ℝ) / fallingProd ((n - l + i : ℕ) : ℝ) (k - 1)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 2
      have hidx : (n - l + 1) + i = (n - l + i) + 1 := by omega
      rw [hidx]; push_cast; ring
    rw [h_sum_eq, div_pow, pow_succ]
    field_simp [hk_pos.ne', Real.pi_ne_zero]
    ring
  · set l : ℕ := d - n
    have hd_eq : d = n + l := by omega
    have hge' : ¬(n + l < n) := by omega
    rw [hd_eq]
    have h_tail := toReal_eLpNorm_sub_chebyshevApproxPartialSum_le_three_mul_tsum hab
      (by omega : l < n) hf_cont hsum_all
    obtain ⟨hsum_x, htsum_x⟩ := hasSum_xiangDecayBound a b V hk1 (by omega : k + 1 ≤ n - l)
    have h_tsum_le : (∑' j : ℕ, |intervalChebyshevCoeff a b f (j + (n - l))|) ≤
        ∑' j : ℕ, xiangDecayBound a b V k (j + (n - l)) :=
      ((summable_nat_add_iff (n - l)).mpr hsum_all).tsum_le_tsum
        (fun j ↦ hdecay hk1 (by omega)) hsum_x
    refine h_tail.trans ((mul_le_mul_of_nonneg_left h_tsum_le (by positivity)).trans_eq ?_)
    rw [htsum_x]
    have hidx : 2 * n - (n + l) = n - l := by omega
    simp only [xiangErrBound, hge', ↓reduceIte, hidx]
    rw [div_pow, pow_succ]
    field_simp [hk_pos.ne', Real.pi_ne_zero]
    ring

end Papers.arxiv_2404_18723

end
