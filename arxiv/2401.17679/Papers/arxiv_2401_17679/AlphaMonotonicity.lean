module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Bakhtawar, C. Carminati, S. Marmi,
   "Global and local minima of $\alpha$-Brjuno functions", arXiv:2401.17679 (v2),
   https://arxiv.org/abs/2401.17679, DOI: https://doi.org/10.1007/s00605-025-02074-1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_17679.Defs
public import Papers.arxiv_2401_17679.MatchingFunction
public import Papers.arxiv_2401_17679.CaseAlphaHalf
public import Papers.arxiv_2401_17679.AlphaMatching
public import Papers.arxiv_2401_17679.AlphaErgodicVisitation
public import Papers.arxiv_2401_17679.GeneralComparison
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Monotonicity in $\alpha$ and Persistent Global Minimum at $\gamma$

Formalization of **Theorem 1.7** (`\label{monotonic}`, `BCM.tex`:
lines 320–324 and 1333–1337) and **Corollary 5.8** (`BCM.tex`: lines 328 and 1343–1348) of
Bakhtawar--Carminati--Marmi (`arXiv:2401.17679v2`) under standard Lean axioms only:

1. **Weak monotonicity for all $x \in \mathbb{R}$** (`thm_1_7_monotonic_weak`):
   - `brjunoFun_antitoneOn_silver_half`: $\alpha \mapsto B_\alpha(x)$ is antitone on
     $(\gamma, 1/2]$.
   - `brjunoFun_monotoneOn_half_gammaStar`: $\alpha \mapsto B_\alpha(x)$ is monotone on
     $[1/2, \gamma^*]$, proved by bridging arbitrary $\alpha' < \alpha$ along iterates of $\phi$
     via `exists_iterate_matchingPhi_gt`.
   - `brjunoFun_antitoneOn_gammaStar_Ico_goldenInv`, `exists_alphaOrbit_eq_goldenInv_left_nhds`,
     `brjunoFun_goldenInv_le_of_mem_Ico_gammaStar`, and `brjunoFun_antitoneOn_gammaStar_goldenInv`:
     $\alpha \mapsto B_\alpha(x)$ is antitone on $[\gamma^*, g)$, and extends to $[\gamma^*, g]$ via
     left-neighborhood orbit stabilization at $g$ from right-continuity of `Int.floor`.
2. **Simultaneous almost-everywhere strict monotonicity** (`thm_1_7_monotonic`):
   - `brjunoFun_strictAntiOn_silver_half_of_blocks`,
     `brjunoFun_strictMonoOn_half_gammaStar_of_blocks`, and
     `brjunoFun_strictAntiOn_gammaStar_goldenInv_of_blocks` derive strict monotonicity on all
     three intervals simultaneously for every Brjuno number $x$ visiting all finite positive
     continued-fraction blocks.
   - `ae_brjunoFun_strict_monotonicity`, `ae_brjunoFun_strictAntiOn_silver_half`,
     `ae_brjunoFun_strictMonoOn_half_gammaStar`, and `ae_brjunoFun_strictAntiOn_gammaStar_goldenInv`
     combine `ae_brjunoFun_one_ne_top` and `ae_forall_cfBlock_occurs` with a single full-measure set
     independent of $\alpha, \alpha'$.
3. **Corollary 5.8** (persistent global minimum at $\gamma$ for $\alpha \in (\gamma, \gamma^*]$):
   - `brjunoFun_eq_half_silverInv_of_mem_Ioc_gammaStar`: $B_\alpha(\gamma) = B_{1/2}(\gamma)$.
   - `brjunoFun_ge_silverInv_of_mem_Ioc_gammaStar`,
     `brjunoFun_isMinOn_silverInv_of_mem_Ioc_gammaStar`,
     `brjunoFun_iInf_eq_silverInv_of_mem_Ioc_gammaStar`,
     `infBrjunoFun_eq_silverInv_of_mem_Ioc_gammaStar`, and
     `brjunoFun_iInf_Icc_eq_silverInv_of_mem_Ioc_gammaStar`: global minimum at $\gamma$.
   - `brjunoFun_gt_silverInv_of_mem_Ioc_gammaStar`: strict uniqueness
     $B_\alpha(\gamma) < B_\alpha(x)$ for all $x \in (0, \bar{\alpha}) \setminus \{\gamma\}$,
     including $x = 1 - \gamma$ when $1/2 < \alpha \le \gamma^*$.
-/

public section

open Filter Function Set MeasureTheory
open scoped ENNReal

namespace Papers.arxiv_2401_17679

/-! ### Private Helpers -/

section Helpers

private lemma brjunoFun_ne_top_iff_of_pos {α α' : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hα'0 : 0 < α') (hα'1 : α' ≤ 1) (x : ℝ) :
    brjunoFun α x ≠ ⊤ ↔ brjunoFun α' x ≠ ⊤ :=
  (brjunoFun_ne_top_iff_brjunoFun_one_ne_top_of_pos hα0 hα1 x).trans
    (brjunoFun_ne_top_iff_brjunoFun_one_ne_top_of_pos hα'0 hα'1 x).symm

private lemma brjunoFun_half_silverInv_ne_top : brjunoFun (1 / 2) silverInv ≠ ⊤ := by
  rw [brjunoFun_half_silverInv]
  exact ENNReal.ofReal_ne_top

private lemma brjunoFun_le_of_matching_iterate_nonneg (x : ℝ) {α : ℝ} (hαγ : α ≤ gammaStar)
    (N : ℕ) :
    ∀ α' : ℝ, 1 / 2 ≤ α' → α' ≤ α → α ≤ matchingPhi^[N] α' →
      brjunoFun α' x ≤ brjunoFun α x := by
  induction N with
  | zero =>
    intro α' _ hα'α hα_le
    rw [Function.iterate_zero_apply] at hα_le
    have heq : α' = α := le_antisymm hα'α hα_le
    rw [heq]
  | succ N ih =>
    intro α' hα' hα'α hiter
    rcases eq_or_lt_of_le hα'α with rfl | hlt
    · exact le_rfl
    · rcases le_or_gt α (matchingPhi α') with hαφ | hφα
      · exact brjunoFun_le_of_R_nonneg hα' hlt hαφ hαγ x
      · have hα'0 : 0 ≤ α' := by linarith
        have hα'g : α' < goldenInv := hlt.trans (hαγ.trans_lt gammaStar_lt_goldenInv)
        have hlt_φ : α' < matchingPhi α' := lt_matchingPhi_of_mem_Ico hα'0 hα'g
        have hstep1 : brjunoFun α' x ≤ brjunoFun (matchingPhi α') x :=
          brjunoFun_le_of_R_nonneg hα' hlt_φ le_rfl (hφα.le.trans hαγ) x
        have hiter' : α ≤ matchingPhi^[N] (matchingPhi α') := by
          simpa only [Function.iterate_succ_apply] using hiter
        have hstep2 : brjunoFun (matchingPhi α') x ≤ brjunoFun α x :=
          ih (matchingPhi α') (hα'.trans hlt_φ.le) hφα.le hiter'
        exact hstep1.trans hstep2

private lemma brjunoFun_le_of_matching_iterate_nonpos (x : ℝ) {α : ℝ} (hαg : α < goldenInv)
    (N : ℕ) :
    ∀ α' : ℝ, gammaStar ≤ α' → α' ≤ α → α ≤ matchingPhi^[N] α' →
      brjunoFun α x ≤ brjunoFun α' x := by
  induction N with
  | zero =>
    intro α' _ hα'α hα_le
    rw [Function.iterate_zero_apply] at hα_le
    have heq : α' = α := le_antisymm hα'α hα_le
    rw [heq]
  | succ N ih =>
    intro α' hγα' hα'α hiter
    rcases eq_or_lt_of_le hα'α with rfl | hlt
    · exact le_rfl
    · rcases le_or_gt α (matchingPhi α') with hαφ | hφα
      · exact brjunoFun_le_of_R_nonpos hγα' hlt hαφ hαg x
      · have hα'0 : 0 ≤ α' := (one_half_lt_gammaStar.le.trans hγα').trans' (by norm_num)
        have hα'g : α' < goldenInv := hlt.trans hαg
        have hlt_φ : α' < matchingPhi α' := lt_matchingPhi_of_mem_Ico hα'0 hα'g
        have hstep1 : brjunoFun (matchingPhi α') x ≤ brjunoFun α' x :=
          brjunoFun_le_of_R_nonpos hγα' hlt_φ le_rfl (hφα.trans hαg) x
        have hiter' : α ≤ matchingPhi^[N] (matchingPhi α') := by
          simpa only [Function.iterate_succ_apply] using hiter
        have hstep2 : brjunoFun α x ≤ brjunoFun (matchingPhi α') x :=
          ih (matchingPhi α') (hγα'.trans hlt_φ.le) hφα.le hiter'
        exact hstep2.trans hstep1

private lemma brjunoFun_half_le_of_mem_Ioc_gammaStar {α : ℝ} (hγα : silverInv < α)
    (hαγ : α ≤ gammaStar) (x : ℝ) :
    brjunoFun (1 / 2) x ≤ brjunoFun α x := by
  rcases le_or_gt α (1 / 2) with hα_le | hα_gt
  · rcases eq_or_lt_of_le hα_le with rfl | hlt
    · exact le_rfl
    · exact brjunoFun_le_of_L hγα hlt le_rfl x
  · obtain ⟨N, hN⟩ := exists_iterate_matchingPhi_gt (by norm_num : (0 : ℝ) ≤ 1 / 2)
      one_half_lt_goldenInv (hαγ.trans_lt gammaStar_lt_goldenInv)
    exact brjunoFun_le_of_matching_iterate_nonneg x hαγ N (1 / 2) le_rfl hα_gt.le hN.le

end Helpers

/-! ### Weak Monotonicity for All $x \in \mathbb{R}$ (Theorem 1.7) -/

section WeakMonotonicity

/-- Weak antitone monotonicity of $\alpha \mapsto B_\alpha(x)$ on $(\gamma, 1/2]$
(Theorem 1.7). -/
theorem brjunoFun_antitoneOn_silver_half (x : ℝ) :
    AntitoneOn (fun α ↦ brjunoFun α x) (Ioc silverInv (1 / 2)) := by
  intro α hα α' hα' hle
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · exact brjunoFun_le_of_L hα.1 hlt hα'.2 x

/-- Weak monotone monotonicity of $\alpha \mapsto B_\alpha(x)$ on $[1/2, \gamma^*]$
(Theorem 1.7), bridging arbitrary pairs $\alpha' < \alpha$ along matching iterates. -/
theorem brjunoFun_monotoneOn_half_gammaStar (x : ℝ) :
    MonotoneOn (fun α ↦ brjunoFun α x) (Icc (1 / 2) gammaStar) := by
  intro α' hα' α hα hle
  have hα'0 : 0 ≤ α' := by linarith [hα'.1]
  have hα'g : α' < goldenInv := hα'.2.trans_lt gammaStar_lt_goldenInv
  have hαg : α < goldenInv := hα.2.trans_lt gammaStar_lt_goldenInv
  obtain ⟨N, hN⟩ := exists_iterate_matchingPhi_gt hα'0 hα'g hαg
  exact brjunoFun_le_of_matching_iterate_nonneg x hα.2 N α' hα'.1 hle hN.le

/-- Weak antitone monotonicity of $\alpha \mapsto B_\alpha(x)$ on $[\gamma^*, g)$
(Theorem 1.7). -/
theorem brjunoFun_antitoneOn_gammaStar_Ico_goldenInv (x : ℝ) :
    AntitoneOn (fun α ↦ brjunoFun α x) (Ico gammaStar goldenInv) := by
  intro α' hα' α hα hle
  have hα'0 : 0 ≤ α' := (one_half_lt_gammaStar.le.trans hα'.1).trans' (by norm_num)
  have hα'g : α' < goldenInv := hα'.2
  obtain ⟨N, hN⟩ := exists_iterate_matchingPhi_gt hα'0 hα'g hα.2
  exact brjunoFun_le_of_matching_iterate_nonpos x hα.2 N α' hα'.1 hle hN.le

/-- Left-neighborhood orbit stabilization at $\alpha = g$: for every irrational $x$ and
$K \in \mathbb{N}$, the $\alpha$-orbit agrees with the $g$-orbit up to step $K$ on a left
neighborhood $(g - \delta, g]$. -/
theorem exists_alphaOrbit_eq_goldenInv_left_nhds {x : ℝ} (hx : Irrational x) (K : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ α ∈ Ioc (goldenInv - δ) goldenInv, ∀ j ≤ K,
        alphaOrbit α x j = alphaOrbit goldenInv x j := by
  induction K with
  | zero =>
    let m₀ : ℤ := ⌊x - goldenInv + 1⌋
    let δ₀ : ℝ := min ((m₀ : ℝ) + 1 - (x - goldenInv + 1)) (goldenInv - 1 / 2)
    have hδ₀_pos : 0 < δ₀ :=
      lt_min (sub_pos.mpr (Int.lt_floor_add_one _)) (sub_pos.mpr one_half_lt_goldenInv)
    refine ⟨δ₀, hδ₀_pos, fun α hα j hj ↦ ?_⟩
    obtain rfl : j = 0 := Nat.le_zero.mp hj
    have hα_half : 1 / 2 ≤ α := by
      have hmin : δ₀ ≤ goldenInv - 1 / 2 := min_le_right _ _
      linarith [hα.1]
    have hm_lo : (m₀ : ℝ) ≤ x - α + 1 := by
      linarith [Int.floor_le (x - goldenInv + 1), hα.2]
    have hm_hi : x - α + 1 < (m₀ : ℝ) + 1 := by
      have hmin : δ₀ ≤ (m₀ : ℝ) + 1 - (x - goldenInv + 1) := min_le_left _ _
      linarith [hα.1]
    have hfl : ⌊x - α + 1⌋ = m₀ := Int.floor_eq_iff.mpr ⟨hm_lo, hm_hi⟩
    rw [alphaOrbit_zero, alphaOrbit_zero, alphaMod_of_ge_half hα_half,
      alphaMod_of_ge_half one_half_lt_goldenInv.le, hfl]
  | succ K ih =>
    obtain ⟨δ', hδ', hih⟩ := ih
    let u : ℝ := alphaOrbit goldenInv x K
    let m : ℤ := ⌊u⁻¹ - goldenInv + 1⌋
    let δ : ℝ := min δ' ((m : ℝ) + 1 - (u⁻¹ - goldenInv + 1))
    have hδ_pos : 0 < δ := lt_min hδ' (sub_pos.mpr (Int.lt_floor_add_one _))
    refine ⟨δ, hδ_pos, fun α hα j hj ↦ ?_⟩
    have hα' : α ∈ Ioc (goldenInv - δ') goldenInv :=
      ⟨by linarith [hα.1, min_le_left δ' ((m : ℝ) + 1 - (u⁻¹ - goldenInv + 1))], hα.2⟩
    rcases Nat.lt_or_eq_of_le hj with hj_lt | rfl
    · exact hih α hα' j (Nat.lt_succ_iff.mp hj_lt)
    · have hK : alphaOrbit α x K = u := hih α hα' K le_rfl
      have hu_ne : u ≠ 0 := (irrational_alphaOrbit hx K).ne_zero
      have hm_lo : (m : ℝ) ≤ u⁻¹ - α + 1 := by
        linarith [Int.floor_le (u⁻¹ - goldenInv + 1), hα.2]
      have hm_hi : u⁻¹ - α + 1 < (m : ℝ) + 1 := by
        have hmin : δ ≤ (m : ℝ) + 1 - (u⁻¹ - goldenInv + 1) := min_le_right _ _
        linarith [hα.1]
      have hfl : ⌊u⁻¹ - α + 1⌋ = m := Int.floor_eq_iff.mpr ⟨hm_lo, hm_hi⟩
      rw [alphaOrbit_succ, alphaOrbit_succ, hK, alphaGaussMap_of_ne_zero hu_ne,
        alphaGaussMap_of_ne_zero hu_ne, hfl]

/-- Endpoint bound at $\alpha = g$: $B_g(x) \le B_\alpha(x)$ for all $\alpha \in [\gamma^*, g)$ and
$x \in \mathbb{R}$. -/
theorem brjunoFun_goldenInv_le_of_mem_Ico_gammaStar {α : ℝ} (hγα : gammaStar ≤ α)
    (hαg : α < goldenInv) (x : ℝ) : brjunoFun goldenInv x ≤ brjunoFun α x := by
  by_cases hx : Irrational x
  · rw [brjunoFun_of_irrational hx, ENNReal.tsum_eq_iSup_nat]
    refine iSup_le fun N ↦ ?_
    cases N with
    | zero => simp
    | succ K =>
      obtain ⟨δ, hδ, hδ_eq⟩ := exists_alphaOrbit_eq_goldenInv_left_nhds hx K
      let α₁ : ℝ := (max α (goldenInv - δ) + goldenInv) / 2
      have hα₁_def : α₁ = (max α (goldenInv - δ) + goldenInv) / 2 := rfl
      have hmax_lt : max α (goldenInv - δ) < goldenInv := max_lt hαg (by linarith)
      have hα_le_α₁ : α ≤ α₁ := by linarith [hα₁_def, le_max_left α (goldenInv - δ)]
      have hα₁_lt : α₁ < goldenInv := by linarith [hα₁_def, hmax_lt]
      have hα₁_mem : α₁ ∈ Ioc (goldenInv - δ) goldenInv :=
        ⟨by linarith [hα₁_def, le_max_right α (goldenInv - δ), hmax_lt], hα₁_lt.le⟩
      have horb_eq : ∀ j ≤ K, alphaOrbit α₁ x j = alphaOrbit goldenInv x j := hδ_eq α₁ hα₁_mem
      have hbeta_eq : ∀ j ≤ K, alphaBeta α₁ x j = alphaBeta goldenInv x j := by
        intro j hj
        induction j with
        | zero => simp
        | succ m ih =>
          rw [alphaBeta_succ, alphaBeta_succ, ih (Nat.le_of_succ_le hj),
            horb_eq m (Nat.lt_of_succ_le hj).le]
      have hsum_eq :
          ∑ j ∈ Finset.range (K + 1),
              ENNReal.ofReal (alphaBeta goldenInv x j *
                Real.log (1 / alphaOrbit goldenInv x j)) =
            ∑ j ∈ Finset.range (K + 1),
              ENNReal.ofReal (alphaBeta α₁ x j * Real.log (1 / alphaOrbit α₁ x j)) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjK : j ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [horb_eq j hjK, hbeta_eq j hjK]
      have hle_α₁ :
          ∑ j ∈ Finset.range (K + 1),
              ENNReal.ofReal (alphaBeta α₁ x j * Real.log (1 / alphaOrbit α₁ x j)) ≤
            brjunoFun α₁ x := by
        rw [brjunoFun_of_irrational hx]
        exact sum_le_tsum (Finset.range (K + 1))
      have hα₁_le_α : brjunoFun α₁ x ≤ brjunoFun α x :=
        brjunoFun_antitoneOn_gammaStar_Ico_goldenInv x ⟨hγα, hαg⟩
          ⟨hγα.trans hα_le_α₁, hα₁_lt⟩ hα_le_α₁
      exact (hsum_eq ▸ hle_α₁).trans hα₁_le_α
  · simp [hx]

/-- Weak antitone monotonicity of $\alpha \mapsto B_\alpha(x)$ on the closed interval
$[\gamma^*, g]$ (Theorem 1.7). -/
theorem brjunoFun_antitoneOn_gammaStar_goldenInv (x : ℝ) :
    AntitoneOn (fun α ↦ brjunoFun α x) (Icc gammaStar goldenInv) := by
  intro α' hα' α hα hle
  rcases eq_or_lt_of_le hα.2 with rfl | hαg
  · rcases eq_or_lt_of_le hle with rfl | hα'g
    · exact le_rfl
    · exact brjunoFun_goldenInv_le_of_mem_Ico_gammaStar hα'.1 hα'g x
  · exact brjunoFun_antitoneOn_gammaStar_Ico_goldenInv x ⟨hα'.1, hle.trans_lt hαg⟩
      ⟨hα.1, hαg⟩ hle

/-- **Theorem 1.7** (weak monotonicity): for every $x \in \mathbb{R}$, $\alpha \mapsto B_\alpha(x)$
is antitone on $(\gamma, 1/2]$, monotone on $[1/2, \gamma^*]$, and antitone on $[\gamma^*, g]$. -/
theorem thm_1_7_monotonic_weak (x : ℝ) :
    AntitoneOn (fun α ↦ brjunoFun α x) (Ioc silverInv (1 / 2)) ∧
      MonotoneOn (fun α ↦ brjunoFun α x) (Icc (1 / 2) gammaStar) ∧
      AntitoneOn (fun α ↦ brjunoFun α x) (Icc gammaStar goldenInv) :=
  ⟨brjunoFun_antitoneOn_silver_half x, brjunoFun_monotoneOn_half_gammaStar x,
    brjunoFun_antitoneOn_gammaStar_goldenInv x⟩

end WeakMonotonicity

/-! ### Strict Monotonicity Almost Everywhere (Theorem 1.7) -/

section StrictMonotonicity

/-- Strict antitone monotonicity on $(\gamma, 1/2]$ for every Brjuno number $x$ visiting every
finite positive continued-fraction block. -/
theorem brjunoFun_strictAntiOn_silver_half_of_blocks {x : ℝ} (hfin1 : brjunoFun 1 x ≠ ⊤)
    (hblocks : Irrational x ∧ ∀ (L : List ℕ), (∀ d ∈ L, 1 ≤ d) →
      ∃ m : ℕ, ∀ i (hi : i < L.length), GenContFract.cfDigit (Int.fract x) (m + 1 + i) = L[i]) :
    StrictAntiOn (fun α ↦ brjunoFun α x) (Ioc silverInv (1 / 2)) := by
  intro α hα α' hα' hlt
  have hα0 : 0 < α := silverInv_pos.trans hα.1
  have hα1 : α ≤ 1 := hα.2.trans (by norm_num)
  have hα'1 : α' ≤ 1 := hα'.2.trans (by norm_num)
  have hfin : brjunoFun α x ≠ ⊤ :=
    (brjunoFun_ne_top_iff_brjunoFun_one_ne_top_of_pos hα0 hα1 x).mpr hfin1
  have hvisit := exists_alphaOrbit_one_sub_mem_Ioo_of_cfBlock hα0 hα1 le_rfl hlt hα'1 hblocks
  exact brjunoFun_lt_of_L_visit hα.1 hlt hα'.2 hfin hvisit

/-- Strict monotone monotonicity on $[1/2, \gamma^*]$ for every Brjuno number $x$ visiting every
finite positive continued-fraction block. -/
theorem brjunoFun_strictMonoOn_half_gammaStar_of_blocks {x : ℝ} (hfin1 : brjunoFun 1 x ≠ ⊤)
    (hblocks : Irrational x ∧ ∀ (L : List ℕ), (∀ d ∈ L, 1 ≤ d) →
      ∃ m : ℕ, ∀ i (hi : i < L.length), GenContFract.cfDigit (Int.fract x) (m + 1 + i) = L[i]) :
    StrictMonoOn (fun α ↦ brjunoFun α x) (Icc (1 / 2) gammaStar) := by
  intro α' hα' α hα hlt
  let β : ℝ := min α (matchingPhi α')
  have hα'0 : 0 ≤ α' := by linarith [hα'.1]
  have hα'g : α' < goldenInv := hα'.2.trans_lt gammaStar_lt_goldenInv
  have hα'β : α' < β := lt_min hlt (lt_matchingPhi_of_mem_Ico hα'0 hα'g)
  have hβα : β ≤ α := min_le_left _ _
  have hβφ : β ≤ matchingPhi α' := min_le_right _ _
  have hβγ : β ≤ gammaStar := hβα.trans hα.2
  have hβ_half : 1 / 2 ≤ β := hα'.1.trans hα'β.le
  have hβ0 : 0 < β := by linarith
  have hβ1 : β ≤ 1 := (hβγ.trans_lt gammaStar_lt_goldenInv).le.trans goldenInv_lt_one.le
  have hfinβ : brjunoFun β x ≠ ⊤ :=
    (brjunoFun_ne_top_iff_brjunoFun_one_ne_top_of_pos hβ0 hβ1 x).mpr hfin1
  have hvisit := exists_alphaOrbit_mem_Ioo_of_cfBlock hβ0 hβ1 hα'0 hα'β le_rfl hblocks
  have hstrict : brjunoFun α' x < brjunoFun β x :=
    brjunoFun_lt_of_R_pos_visit hα'.1 hα'β hβφ hβγ hfinβ hvisit
  have hweak : brjunoFun β x ≤ brjunoFun α x :=
    brjunoFun_monotoneOn_half_gammaStar x ⟨hβ_half, hβγ⟩ hα hβα
  exact hstrict.trans_le hweak

private theorem brjunoFun_strictAntiOn_gammaStar_Ico_goldenInv_of_blocks {x : ℝ}
    (hfin1 : brjunoFun 1 x ≠ ⊤)
    (hblocks : Irrational x ∧ ∀ (L : List ℕ), (∀ d ∈ L, 1 ≤ d) →
      ∃ m : ℕ, ∀ i (hi : i < L.length), GenContFract.cfDigit (Int.fract x) (m + 1 + i) = L[i]) :
    StrictAntiOn (fun α ↦ brjunoFun α x) (Ico gammaStar goldenInv) := by
  intro α' hα' α hα hlt
  let β : ℝ := min α (matchingPhi α')
  have hα'0 : 0 ≤ α' := (one_half_lt_gammaStar.le.trans hα'.1).trans' (by norm_num)
  have hα'β : α' < β := lt_min hlt (lt_matchingPhi_of_mem_Ico hα'0 hα'.2)
  have hβα : β ≤ α := min_le_left _ _
  have hβφ : β ≤ matchingPhi α' := min_le_right _ _
  have hβg : β < goldenInv := hβα.trans_lt hα.2
  have hγβ : gammaStar ≤ β := hα'.1.trans hα'β.le
  have hβ0 : 0 < β := (one_half_lt_gammaStar.trans_le hγβ).trans' (by norm_num)
  have hβ1 : β ≤ 1 := hβg.le.trans goldenInv_lt_one.le
  have hα'pos : 0 < α' := (one_half_lt_gammaStar.trans_le hα'.1).trans' (by norm_num)
  have hα'1 : α' ≤ 1 := hα'.2.le.trans goldenInv_lt_one.le
  have hfin' : brjunoFun α' x ≠ ⊤ :=
    (brjunoFun_ne_top_iff_brjunoFun_one_ne_top_of_pos hα'pos hα'1 x).mpr hfin1
  have hvisit := exists_alphaOrbit_mem_Ioo_of_cfBlock hβ0 hβ1 hα'0 hα'β le_rfl hblocks
  have hstrict : brjunoFun β x < brjunoFun α' x :=
    brjunoFun_lt_of_R_neg_visit hα'.1 hα'β hβφ hβg hfin' hvisit
  have hweak : brjunoFun α x ≤ brjunoFun β x :=
    brjunoFun_antitoneOn_gammaStar_Ico_goldenInv x ⟨hγβ, hβg⟩ hα hβα
  exact hweak.trans_lt hstrict

/-- Strict antitone monotonicity on $[\gamma^*, g]$ for every Brjuno number $x$ visiting every
finite positive continued-fraction block. -/
theorem brjunoFun_strictAntiOn_gammaStar_goldenInv_of_blocks {x : ℝ} (hfin1 : brjunoFun 1 x ≠ ⊤)
    (hblocks : Irrational x ∧ ∀ (L : List ℕ), (∀ d ∈ L, 1 ≤ d) →
      ∃ m : ℕ, ∀ i (hi : i < L.length), GenContFract.cfDigit (Int.fract x) (m + 1 + i) = L[i]) :
    StrictAntiOn (fun α ↦ brjunoFun α x) (Icc gammaStar goldenInv) := by
  intro α' hα' α hα hlt
  rcases eq_or_lt_of_le hα.2 with rfl | hαg
  · let α₁ : ℝ := (α' + goldenInv) / 2
    have hα₁_def : α₁ = (α' + goldenInv) / 2 := rfl
    have hα'α₁ : α' < α₁ := by linarith [hα₁_def]
    have hα₁g : α₁ < goldenInv := by linarith [hα₁_def]
    have hweak : brjunoFun goldenInv x ≤ brjunoFun α₁ x :=
      brjunoFun_goldenInv_le_of_mem_Ico_gammaStar (hα'.1.trans hα'α₁.le) hα₁g x
    have hstrict : brjunoFun α₁ x < brjunoFun α' x :=
      brjunoFun_strictAntiOn_gammaStar_Ico_goldenInv_of_blocks hfin1 hblocks
        ⟨hα'.1, hlt⟩ ⟨hα'.1.trans hα'α₁.le, hα₁g⟩ hα'α₁
    exact hweak.trans_lt hstrict
  · exact brjunoFun_strictAntiOn_gammaStar_Ico_goldenInv_of_blocks hfin1 hblocks
      ⟨hα'.1, hlt.trans hαg⟩ ⟨hα.1, hαg⟩ hlt

/-- **Theorem 1.7** (simultaneous almost-everywhere strict monotonicity): for Lebesgue-almost every
$x \in \mathbb{R}$, $\alpha \mapsto B_\alpha(x)$ is strictly antitone on $(\gamma, 1/2]$, strictly
monotone on $[1/2, \gamma^*]$, and strictly antitone on $[\gamma^*, g]$. -/
theorem ae_brjunoFun_strict_monotonicity :
    ∀ᵐ x ∂(volume : Measure ℝ),
      StrictAntiOn (fun α ↦ brjunoFun α x) (Ioc silverInv (1 / 2)) ∧
        StrictMonoOn (fun α ↦ brjunoFun α x) (Icc (1 / 2) gammaStar) ∧
        StrictAntiOn (fun α ↦ brjunoFun α x) (Icc gammaStar goldenInv) := by
  filter_upwards [ae_brjunoFun_one_ne_top, ae_forall_cfBlock_occurs] with x hfin1 hblocks
  exact ⟨brjunoFun_strictAntiOn_silver_half_of_blocks hfin1 hblocks,
    brjunoFun_strictMonoOn_half_gammaStar_of_blocks hfin1 hblocks,
    brjunoFun_strictAntiOn_gammaStar_goldenInv_of_blocks hfin1 hblocks⟩

/-- Almost-everywhere strict antitone monotonicity on $(\gamma, 1/2]$ (Theorem 1.7). -/
theorem ae_brjunoFun_strictAntiOn_silver_half :
    ∀ᵐ x ∂(volume : Measure ℝ), StrictAntiOn (fun α ↦ brjunoFun α x) (Ioc silverInv (1 / 2)) :=
  ae_brjunoFun_strict_monotonicity.mono fun _ h ↦ h.1

/-- Almost-everywhere strict monotone monotonicity on $[1/2, \gamma^*]$ (Theorem 1.7). -/
theorem ae_brjunoFun_strictMonoOn_half_gammaStar :
    ∀ᵐ x ∂(volume : Measure ℝ), StrictMonoOn (fun α ↦ brjunoFun α x) (Icc (1 / 2) gammaStar) :=
  ae_brjunoFun_strict_monotonicity.mono fun _ h ↦ h.2.1

/-- Almost-everywhere strict antitone monotonicity on $[\gamma^*, g]$ (Theorem 1.7). -/
theorem ae_brjunoFun_strictAntiOn_gammaStar_goldenInv :
    ∀ᵐ x ∂(volume : Measure ℝ), StrictAntiOn (fun α ↦ brjunoFun α x) (Icc gammaStar goldenInv) :=
  ae_brjunoFun_strict_monotonicity.mono fun _ h ↦ h.2.2

/-- **Theorem 1.7**: weak monotonicity for every $x \in \mathbb{R}$ and simultaneous strict
monotonicity for almost every $x \in \mathbb{R}$ on $(\gamma, 1/2]$, $[1/2, \gamma^*]$, and
$[\gamma^*, g]$. -/
theorem thm_1_7_monotonic :
    (∀ x : ℝ,
      AntitoneOn (fun α ↦ brjunoFun α x) (Ioc silverInv (1 / 2)) ∧
        MonotoneOn (fun α ↦ brjunoFun α x) (Icc (1 / 2) gammaStar) ∧
        AntitoneOn (fun α ↦ brjunoFun α x) (Icc gammaStar goldenInv)) ∧
      (∀ᵐ x ∂(volume : Measure ℝ),
        StrictAntiOn (fun α ↦ brjunoFun α x) (Ioc silverInv (1 / 2)) ∧
          StrictMonoOn (fun α ↦ brjunoFun α x) (Icc (1 / 2) gammaStar) ∧
          StrictAntiOn (fun α ↦ brjunoFun α x) (Icc gammaStar goldenInv)) :=
  ⟨thm_1_7_monotonic_weak, ae_brjunoFun_strict_monotonicity⟩

end StrictMonotonicity

/-! ### Corollary 5.8: Persistent Global Minimum at $\gamma$ on $(\gamma, \gamma^*]$ -/

section Corollary58

/-- **Corollary 5.8** (value invariance): $B_\alpha(\gamma) = B_{1/2}(\gamma)$ for all
$\alpha \in (\gamma, \gamma^*]$. -/
theorem brjunoFun_eq_half_silverInv_of_mem_Ioc_gammaStar {α : ℝ} (hγα : silverInv < α)
    (hαγ : α ≤ gammaStar) : brjunoFun α silverInv = brjunoFun (1 / 2) silverInv := by
  rw [brjunoFun_silverInv hγα (hαγ.trans_lt gammaStar_lt_goldenInv), brjunoFun_half_silverInv]

/-- **Corollary 5.8** (global lower bound on $\mathbb{R}$): $B_\alpha(\gamma) \le B_\alpha(x)$ for
all $\alpha \in (\gamma, \gamma^*]$ and $x \in \mathbb{R}$. -/
theorem brjunoFun_ge_silverInv_of_mem_Ioc_gammaStar {α : ℝ} (hγα : silverInv < α)
    (hαγ : α ≤ gammaStar) (x : ℝ) : brjunoFun α silverInv ≤ brjunoFun α x := by
  rw [brjunoFun_eq_half_silverInv_of_mem_Ioc_gammaStar hγα hαγ]
  exact (brjunoFun_half_ge_silverInv x).trans (brjunoFun_half_le_of_mem_Ioc_gammaStar hγα hαγ x)

/-- **Corollary 5.8** (`IsMinOn` on $[0, \bar{\alpha}]$): $\gamma$ minimizes $B_\alpha$ on
$[0, \bar{\alpha}]$ for all $\alpha \in (\gamma, \gamma^*]$. -/
theorem brjunoFun_isMinOn_silverInv_of_mem_Ioc_gammaStar {α : ℝ} (hγα : silverInv < α)
    (hαγ : α ≤ gammaStar) : IsMinOn (brjunoFun α) (Icc (0 : ℝ) (alphaBar α)) silverInv :=
  fun x _ ↦ brjunoFun_ge_silverInv_of_mem_Ioc_gammaStar hγα hαγ x

/-- **Corollary 5.8** (infimum over $\mathbb{R}$): $\inf_{x \in \mathbb{R}} B_\alpha(x) =
B_\alpha(\gamma)$ for all $\alpha \in (\gamma, \gamma^*]$. -/
theorem brjunoFun_iInf_eq_silverInv_of_mem_Ioc_gammaStar {α : ℝ} (hγα : silverInv < α)
    (hαγ : α ≤ gammaStar) : ⨅ x : ℝ, brjunoFun α x = brjunoFun α silverInv :=
  le_antisymm (iInf_le (brjunoFun α) silverInv)
    (le_iInf fun x ↦ brjunoFun_ge_silverInv_of_mem_Ioc_gammaStar hγα hαγ x)

/-- **Corollary 5.8** (`infBrjunoFun`): `infBrjunoFun α = brjunoFun α silverInv` for all
$\alpha \in (\gamma, \gamma^*]$. -/
theorem infBrjunoFun_eq_silverInv_of_mem_Ioc_gammaStar {α : ℝ} (hγα : silverInv < α)
    (hαγ : α ≤ gammaStar) : infBrjunoFun α = brjunoFun α silverInv := by
  rw [infBrjunoFun_def]
  exact brjunoFun_iInf_eq_silverInv_of_mem_Ioc_gammaStar hγα hαγ

/-- **Corollary 5.8** (infimum over $[0, \bar{\alpha}]$): $\inf_{x \in [0, \bar{\alpha}]}
B_\alpha(x) = B_\alpha(\gamma)$ for all $\alpha \in (\gamma, \gamma^*]$. -/
theorem brjunoFun_iInf_Icc_eq_silverInv_of_mem_Ioc_gammaStar {α : ℝ} (hγα : silverInv < α)
    (hαγ : α ≤ gammaStar) :
    ⨅ x ∈ Icc (0 : ℝ) (alphaBar α), brjunoFun α x = brjunoFun α silverInv := by
  have hmem : silverInv ∈ Icc (0 : ℝ) (alphaBar α) :=
    ⟨silverInv_pos.le, silverInv_lt_one_half.le.trans (one_half_le_alphaBar α)⟩
  exact le_antisymm (biInf_le (brjunoFun α) hmem)
    (le_iInf fun x ↦ le_iInf fun _ ↦ brjunoFun_ge_silverInv_of_mem_Ioc_gammaStar hγα hαγ x)

/-- **Corollary 5.8** (strict uniqueness on $(0, \bar{\alpha})$): for every
$\alpha \in (\gamma, \gamma^*]$ and $x \in (0, \bar{\alpha})$ with $x \neq \gamma$,
$B_\alpha(\gamma) < B_\alpha(x)$. -/
theorem brjunoFun_gt_silverInv_of_mem_Ioc_gammaStar {α : ℝ} (hγα : silverInv < α)
    (hαγ : α ≤ gammaStar) {x : ℝ} (hx0 : 0 < x) (hx1 : x < alphaBar α) (hne : x ≠ silverInv) :
    brjunoFun α silverInv < brjunoFun α x := by
  have hgt_half_of_ne_sym : ∀ y ∈ Ioo (0 : ℝ) 1, y ≠ 1 / 2 → y ≠ silverInv →
      y ≠ 1 - silverInv → brjunoFun (1 / 2) silverInv < brjunoFun (1 / 2) y := by
    intro y hy hhalf hy1 hy2
    rcases lt_trichotomy y (1 / 2) with hlt | heq | hgt
    · exact brjunoFun_half_gt_silverInv_of_ne ⟨hy.1, hlt⟩ hy1
    · exact absurd heq hhalf
    · have h1y_mem : 1 - y ∈ Ioo (0 : ℝ) (1 / 2) := ⟨by linarith [hy.2], by linarith⟩
      have h1y_ne : 1 - y ≠ silverInv := fun h ↦ hy2 (by linarith)
      have hsym : brjunoFun (1 / 2) y = brjunoFun (1 / 2) (1 - y) := by
        simpa using brjunoFun_one_sub_of_mem_Ioo le_rfl (by norm_num) h1y_mem.1
          (by linarith [h1y_mem.2])
      rw [hsym]
      exact brjunoFun_half_gt_silverInv_of_ne h1y_mem h1y_ne
  have hα_le_one : α ≤ 1 := (hαγ.trans_lt gammaStar_lt_goldenInv).le.trans goldenInv_lt_one.le
  have hx_lt_one : x < 1 :=
    hx1.trans_le (alphaBar_le_one (silverInv_pos.trans hγα).le hα_le_one)
  have hbase_le : brjunoFun (1 / 2) x ≤ brjunoFun α x :=
    brjunoFun_half_le_of_mem_Ioc_gammaStar hγα hαγ x
  rw [brjunoFun_eq_half_silverInv_of_mem_Ioc_gammaStar hγα hαγ]
  by_cases hhalf : x = 1 / 2
  · subst hhalf
    have htop : brjunoFun (1 / 2) (1 / 2) = ⊤ := by
      rw [show (1 / 2 : ℝ) = ((1 / 2 : ℚ) : ℝ) by norm_num, brjunoFun_rat]
    rw [htop, top_le_iff] at hbase_le
    rw [hbase_le]
    exact lt_top_iff_ne_top.mpr brjunoFun_half_silverInv_ne_top
  · rcases le_or_gt α (1 / 2) with hα_le | hα_gt
    · rw [alphaBar_of_le_half hα_le] at hx1
      have hne_sym : x ≠ 1 - silverInv := by linarith
      exact (hgt_half_of_ne_sym x ⟨hx0, hx_lt_one⟩ hhalf hne hne_sym).trans_le hbase_le
    · rw [alphaBar_of_ge_half hα_gt.le] at hx1
      by_cases hsym : x = 1 - silverInv
      · subst hsym
        have hαφ : α ≤ matchingPhi (1 / 2) := by
          rw [matchingPhi_half]
          exact hαγ.trans gammaStar_lt_three_fifths.le
        have hsym_eq : brjunoFun (1 / 2) (1 - silverInv) = brjunoFun (1 / 2) silverInv := by
          simpa using brjunoFun_one_sub_of_mem_Ioo le_rfl (by norm_num) silverInv_pos
            (by linarith [silverInv_lt_one_half])
        have hfin_half : brjunoFun (1 / 2) (1 - silverInv) ≠ ⊤ := by
          rw [hsym_eq]
          exact brjunoFun_half_silverInv_ne_top
        have hfin : brjunoFun α (1 - silverInv) ≠ ⊤ :=
          (brjunoFun_ne_top_iff_of_pos (by linarith) hα_le_one
            (by norm_num) (by norm_num) (1 - silverInv)).mpr hfin_half
        have hvisit : ∃ k : ℕ, alphaOrbit α (1 - silverInv) k ∈ Ioo (1 / 2) α := by
          refine ⟨0, ?_⟩
          rw [alphaOrbit_zero,
            alphaMod_eq_self hα_le_one (by linarith [silverInv_lt_one_half]) hx1]
          exact ⟨by linarith [silverInv_lt_one_half], hx1⟩
        have hlt := brjunoFun_lt_of_R_pos_visit le_rfl hα_gt hαφ hαγ hfin hvisit
        rwa [hsym_eq] at hlt
      · exact (hgt_half_of_ne_sym x ⟨hx0, hx_lt_one⟩ hhalf hne hsym).trans_le hbase_le

end Corollary58

end Papers.arxiv_2401_17679
