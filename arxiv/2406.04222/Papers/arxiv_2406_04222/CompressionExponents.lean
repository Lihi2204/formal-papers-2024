module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chiranjib Mukherjee, Konstantin Recke,
   "Coarse embeddability, $L^1$-compression and Percolations on General Graphs",
   arXiv:2406.04222, https://arxiv.org/abs/2406.04222. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_04222.PoissonPercolation
public import Papers.arxiv_2406_04222.LpCompressionBridge

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Sequences

/-!
# Percolation Characterization of $L^1$-Compression and $L^p$ Extensions

Percolation characterizations of $L^1$-compression functions and $L^1$-compression exponents for
locally finite connected graphs and finitely generated groups, quantitative Lipschitz constant
bounds, extensions to $L^p$-compression exponents ($p \ge 1$ and $p \in (1, 2]$), and explicit
non-vacuity witnesses on simplicial trees and `Multiplicative ℤ` for `arXiv:2406.04222v4`
("Coarse embeddability, $L^1$-compression and Percolations on General Graphs" by Chiranjib
Mukherjee and Konstantin Recke), proved under standard Lean axioms.

## Main declarations
- `rem_L1_Lipschitz_forward`, `rem_L1_Lipschitz_converse`, `theorem_L1_Compression_Functions`,
  `theorem_L1_Compression_Functions_real`.
- `HasStretchedExpPercolation`, `not_lpCompression_forall_zero_of_nonempty`,
  `not_stretchedExp_forall_zero_of_nonempty`,
  `hasLpCompressionExp_one_iff_hasStretchedExpPercolation`, `theorem_L1_Compression_Exponent`,
  `theorem_L1NE`, `lpCompressionExponent_one_eq_sSup_stretchedExp`, `cor_L1NE_groups`,
  `cor_L1NE_groups_lpCompressionExponent`, `cor_L1NE_groups_invariance`.
- `rem_Lp_compression_of_percolation`, `rem_Lp_exponent_ge`,
  `rem_Lp_percolation_of_compression_fun`, `rem_Lp_percolation_of_compression`.
- `isTree_stretchedExp_fkg_witness`, `isTree_mulCayley_intSymmGenSet`,
  `multiplicativeInt_compression_and_percolation_witness`, `multiplicativeInt_rem_Lp_witness`.

## Source correspondence
- `General_percolation.tex` (`20 October, 2026`):
  - `\label{theorem-L1-Compression-Functions}` and Section 4 Lipschitz-ratio remark:
    `rem_L1_Lipschitz_forward`, `rem_L1_Lipschitz_converse`, `theorem_L1_Compression_Functions`,
    `theorem_L1_Compression_Functions_real`.
  - `\label{theorem-L1NE}`, `\label{equ-TPFstretchedexp}`,
    `\label{theorem-L1-Compression-Exponent}`, `\label{equ-DefL1Compression}`:
    `HasStretchedExpPercolation`, `not_lpCompression_forall_zero_of_nonempty`,
    `not_stretchedExp_forall_zero_of_nonempty`,
    `hasLpCompressionExp_one_iff_hasStretchedExpPercolation`, `theorem_L1_Compression_Exponent`,
    `theorem_L1NE`, `lpCompressionExponent_one_eq_sSup_stretchedExp`.
  - `\label{cor-L1NE-groups}`: `cor_L1NE_groups`, `cor_L1NE_groups_lpCompressionExponent`,
    `cor_L1NE_groups_invariance`.
  - `\label{rem-Lp}`, `\label{equ-LpTPFDecay}`, `\label{equ-LpBound}`:
    `rem_Lp_compression_of_percolation`, `rem_Lp_exponent_ge`,
    `rem_Lp_percolation_of_compression_fun`, `rem_Lp_percolation_of_compression`.

## Formalization notes
- Literal $\alpha = 0$ diagonal convention at `u = v` in `\label{equ-DefL1Compression}`,
  `\label{equ-TPFstretchedexp}`, and `\label{rem-Lp}` (see `README.md#formalization-notes`,
  `not_lpCompression_forall_zero_of_nonempty`, and `not_stretchedExp_forall_zero_of_nonempty`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2406_04222

universe u w

/-! ### 1. Characterization of $L^1$-Compression Functions and Lipschitz Constants -/

section L1CompressionFunctions

private lemma expNeg_ofReal_mul {c r : ℝ} (hc : 0 ≤ c) (hr : 0 ≤ r) :
    ((ENNReal.expNeg (ENNReal.ofReal c * ENNReal.ofReal r) : ℝ≥0) : ℝ) = Real.exp (-c * r) := by
  have hcoe : ENNReal.ofReal (c * r) = (Real.toNNReal (c * r) : ℝ≥0∞) := rfl
  rw [← ENNReal.ofReal_mul hc, hcoe, ENNReal.expNeg_coe,
    Real.coe_toNNReal _ (Real.exp_nonneg _), Real.coe_toNNReal _ (mul_nonneg hc hr), neg_mul]

private lemma adj_dist_eq_one {V : Type u} {G : SimpleGraph V} (hG : G.Connected) {u v : V}
    (hadj : G.Adj u v) : G.dist u v = 1 :=
  le_antisymm (SimpleGraph.dist_le (.cons hadj .nil))
    (Nat.pos_of_ne_zero fun h0 ↦ hadj.ne (hG.dist_eq_zero_iff.mp h0))

private lemma tendsto_one_sub_exp_neg_mul_div (r : ℝ) {γ : ℕ → ℝ}
    (hγ_pos : ∀ n : ℕ, 0 < γ n) (hγ_tend : Tendsto γ atTop (𝓝 0)) :
    Tendsto (fun n ↦ (1 - Real.exp (-(r * γ n))) / γ n) atTop (𝓝 r) := by
  have hmul : HasDerivAt (fun t : ℝ ↦ -(r * t)) (-r) 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).const_mul r).neg
    refine h.congr_deriv ?_
    simp
  have hg : HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-(r * t))) r 0 := by
    convert (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub hmul.exp using 1; simp
  have hslope : Tendsto (fun t ↦ (1 - Real.exp (-(r * t))) / t) (𝓝[≠] (0 : ℝ)) (𝓝 r) := by
    refine (hasDerivAt_iff_tendsto_slope.mp hg).congr' (Eventually.of_forall fun t ↦ ?_)
    simp [slope_def_field]
  exact hslope.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hγ_tend
    (Eventually.of_forall fun n ↦ (hγ_pos n).ne'))

private lemma tendsto_gamma_zero_of_exp_decay {r₀ : ℝ} (hr₀ : 0 < r₀) {γ : ℕ → ℝ}
    (hγ_pos : ∀ n : ℕ, 0 < γ n)
    (hbound : ∀ n : ℕ, 1 - 1 / ((n : ℝ) + 2) < Real.exp (-γ n * r₀)) :
    Tendsto γ atTop (𝓝 0) := by
  have hbound' : ∀ n : ℕ, γ n ≤ (r₀ * ((n : ℝ) + 1))⁻¹ := fun n ↦ by
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have h1g : (0 : ℝ) < 1 + γ n * r₀ := by linarith [mul_pos (hγ_pos n) hr₀]
    have hexp_le : Real.exp (-γ n * r₀) ≤ (1 + γ n * r₀)⁻¹ := by
      rw [show -γ n * r₀ = -(γ n * r₀) by ring, Real.exp_neg]
      exact inv_anti₀ h1g (by linarith [Real.add_one_le_exp (γ n * r₀)])
    have hfrac_lt : ((n : ℝ) + 1) / ((n : ℝ) + 2) < (1 + γ n * r₀)⁻¹ := by
      calc ((n : ℝ) + 1) / ((n : ℝ) + 2) = 1 - 1 / ((n : ℝ) + 2) := by field_simp [hn2.ne']; ring
        _ < Real.exp (-γ n * r₀) := hbound n
        _ ≤ (1 + γ n * r₀)⁻¹ := hexp_le
    have hinv_lt : 1 + γ n * r₀ < ((n : ℝ) + 2) / ((n : ℝ) + 1) := by
      have h := (inv_lt_inv₀ (inv_pos.mpr h1g) (div_pos hn1 hn2)).mpr hfrac_lt
      rwa [inv_inv, inv_div] at h
    have hprod_lt : γ n * r₀ < 1 / ((n : ℝ) + 1) := by
      have hsplit : ((n : ℝ) + 2) / ((n : ℝ) + 1) = 1 + 1 / ((n : ℝ) + 1) := by
        field_simp [hn1.ne']; ring
      linarith
    calc γ n = (γ n * r₀) / r₀ := by field_simp [hr₀.ne']
      _ ≤ (1 / ((n : ℝ) + 1)) / r₀ := div_le_div_of_nonneg_right hprod_lt.le hr₀.le
      _ = (r₀ * ((n : ℝ) + 1))⁻¹ := by rw [one_div, div_eq_mul_inv, ← mul_inv, mul_comm]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_inv_atTop_zero.comp
      ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop hr₀))
    (fun n ↦ (hγ_pos n).le) hbound'

private lemma exists_adj_of_nontrivial {V : Type u} (G : SimpleGraph V) (hG : G.Connected)
    [Nontrivial V] : ∃ u₀ v₀ : V, G.Adj u₀ v₀ := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne V
  cases hG.geodesicWalk x y with
  | nil => exact absurd rfl hxy
  | cons hadj _ => exact ⟨_, _, hadj⟩

private lemma exists_pos_time_for_marginal {p δ : ℝ} (hp : p < 1) (hδ : 0 < δ) :
    ∃ t : ℝ, 0 < t ∧ ∀ x : ℝ, x ≤ δ → p < Real.exp (-t * x) := by
  let p₀ : ℝ := max p (1 / 2)
  have hp₀_pos : 0 < p₀ := lt_of_lt_of_le (by norm_num) (le_max_right p (1 / 2))
  have hlog : Real.log p₀ < 0 := Real.log_neg hp₀_pos (max_lt hp (by norm_num))
  let t : ℝ := (-Real.log p₀) / (2 * δ)
  have ht : 0 < t := div_pos (neg_pos.mpr hlog) (by positivity)
  refine ⟨t, ht, fun x hx ↦ (le_max_left p (1 / 2)).trans_lt ?_⟩
  change p₀ < Real.exp (-t * x)
  have hmul : t * x ≤ (-Real.log p₀) / 2 :=
    (mul_le_mul_of_nonneg_left hx ht.le).trans_eq (by dsimp [t]; field_simp [hδ.ne'])
  rw [← Real.exp_log hp₀_pos]
  exact Real.exp_lt_exp.mpr (by rw [neg_mul]; linarith)

private lemma exists_md_kernel_of_percolation_bounds {V : Type u} (G : SimpleGraph V)
    [G.LocallyFinite] (hG : G.Connected) (a b : V → V → ℝ)
    (ha_diag : ∀ u : V, a u u = 0)
    (hb0 : ∀ u v : V, 0 ≤ b u v) (hpos : ∀ u v : V, G.Adj u v → 0 < a u v)
    {C : ℝ} (hC : 0 < C)
    (hPerc : ∀ p : ℝ, p < 1 →
      ∃ (P : Measure (G.edgeSet → Bool)) (_ : IsProbabilityMeasure P) (β γ : ℝ),
        0 < β ∧ 0 < γ ∧ β / γ ≤ C ∧ HasMarginalsGt G P p ∧
        ∀ u v : V, Real.exp (-β * b u v) ≤ twoPointFun G P u v ∧
          twoPointFun G P u v ≤ Real.exp (-γ * a u v)) :
    ∃ k : V → V → ℝ, IsMeasureDefiniteKernel k ∧ ∀ u v : V, a u v ≤ k u v ∧ k u v ≤ C * b u v := by
  classical
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · refine ⟨0, IsMeasureDefiniteKernel.zero, fun u v ↦ ?_⟩
    obtain rfl : u = v := Subsingleton.elim u v
    rw [ha_diag u]; exact ⟨le_rfl, mul_nonneg hC.le (hb0 u u)⟩
  · obtain ⟨u₀, v₀, hadj⟩ := exists_adj_of_nontrivial G hG
    have hp_lt : ∀ n : ℕ, 1 - 1 / ((n : ℝ) + 2) < 1 := fun n ↦ by
      linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity]
    choose P hProb β γ hβ hγ hratio hMarg hTPF using fun n : ℕ ↦ hPerc _ (hp_lt n)
    have hγ_tend : Tendsto γ atTop (𝓝 0) :=
      tendsto_gamma_zero_of_exp_decay (hpos u₀ v₀ hadj) hγ fun n ↦
        ((hasMarginalsGt_iff.mp (hMarg n)) _).trans_le
          ((measureReal_edgeOpenEvent_le_twoPointFun G (P n) (G.mem_edgeSet.mpr hadj)).trans
            (hTPF n u₀ v₀).2)
    let k_seq (n : ℕ) (u v : V) : ℝ := (1 - twoPointFun G (P n) u v) / γ n
    have hk_md : ∀ n : ℕ, IsMeasureDefiniteKernel (k_seq n) := fun n ↦ by
      have heq : (fun u v : V ↦ (γ n)⁻¹ * (1 - twoPointFun G (P n) u v)) = k_seq n := by
        ext u v; simp [k_seq, div_eq_inv_mul]
      exact heq ▸ (lemma_TPF_MD G (P n)).smul (inv_nonneg.mpr (hγ n).le)
    have hk_bounds : ∀ n (q : V × V),
        k_seq n q.1 q.2 ∈ Set.Icc (0 : ℝ) (C * b q.1 q.2) := fun n q ↦ by
      refine ⟨div_nonneg (sub_nonneg.mpr (twoPointFun_le_one G (P n) q.1 q.2)) (hγ n).le, ?_⟩
      have hexp : 1 - Real.exp (-β n * b q.1 q.2) ≤ β n * b q.1 q.2 := by
        linarith [Real.add_one_le_exp (-β n * b q.1 q.2)]
      calc (1 - twoPointFun G (P n) q.1 q.2) / γ n
          ≤ (1 - Real.exp (-β n * b q.1 q.2)) / γ n :=
            div_le_div_of_nonneg_right (sub_le_sub_left (hTPF n q.1 q.2).1 1) (hγ n).le
        _ ≤ (β n * b q.1 q.2) / γ n := div_le_div_of_nonneg_right hexp (hγ n).le
        _ = (β n / γ n) * b q.1 q.2 := by ring
        _ ≤ C * b q.1 q.2 := mul_le_mul_of_nonneg_right (hratio n) (hb0 q.1 q.2)
    have _ : Countable V := hG.countable_of_locallyFinite
    obtain ⟨k₀, hk₀_mem, φ, hφ_mono, hφ_lim⟩ :=
      (isCompact_univ_pi (s := fun q : V × V ↦ Set.Icc (0 : ℝ) (C * b q.1 q.2))
        fun _ ↦ isCompact_Icc).tendsto_subseq (x := fun n (q : V × V) ↦ k_seq n q.1 q.2)
        fun n q _ ↦ hk_bounds n q
    let k (u v : V) : ℝ := k₀ (u, v)
    have hk_lim : ∀ u v : V, Tendsto (fun m ↦ k_seq (φ m) u v) atTop (𝓝 (k u v)) :=
      fun u v ↦ (tendsto_pi_nhds.mp hφ_lim) (u, v)
    refine ⟨k, prop_MD_PW_convergence (fun m ↦ hk_md (φ m)) hk_lim, fun u v ↦ ⟨?_, ?_⟩⟩
    · refine le_of_tendsto_of_tendsto (tendsto_one_sub_exp_neg_mul_div (a u v)
        (fun m ↦ hγ (φ m)) (hγ_tend.comp hφ_mono.tendsto_atTop)) (hk_lim u v)
        (Eventually.of_forall fun m ↦ div_le_div_of_nonneg_right (sub_le_sub_left
          (by simpa only [mul_comm, mul_neg] using (hTPF (φ m) u v).2) 1) (hγ (φ m)).le)
    · exact (hk₀_mem (u, v) (Set.mem_univ _)).2

private lemma lipschitz_pos_of_nontrivial {V Y : Type*} [PseudoMetricSpace Y]
    (G : SimpleGraph V) (hG : G.Connected) [Nontrivial V] {ρ : ℝ≥0∞ → ℝ≥0∞}
    (hρ : {x : ℝ≥0∞ | ρ x = 0} = {0}) {L : ℝ≥0} {c : ℝ} (hc : 0 < c) {f : V → Y}
    (hLip : @LipschitzWith V Y hG.metricSpace.toPseudoEMetricSpace _ L f)
    (hlow : ∀ u v : V,
      ENNReal.ofReal c * ρ (G.dist u v : ℝ≥0∞) ≤ ENNReal.ofReal (dist (f u) (f v))) :
    0 < (L : ℝ) := by
  let _ : MetricSpace V := hG.metricSpace
  obtain ⟨u₀, v₀, hadj⟩ := exists_adj_of_nontrivial G hG
  have hd1 : G.dist u₀ v₀ = 1 := adj_dist_eq_one hG hadj
  have hρ1 : ρ 1 ≠ 0 := fun h0 ↦ one_ne_zero ((Set.ext_iff.mp hρ 1).mp h0)
  have hcρ_pos : (0 : ℝ≥0∞) < ENNReal.ofReal c * ρ (G.dist u₀ v₀ : ℝ≥0∞) := by
    rw [hd1, Nat.cast_one]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hc).ne' hρ1
  have hdist_pos : 0 < dist (f u₀) (f v₀) := by
    by_contra hle
    have h0 : dist (f u₀) (f v₀) = 0 := le_antisymm (not_lt.mp hle) dist_nonneg
    have hbot := hcρ_pos.trans_le (hlow u₀ v₀)
    simp [h0] at hbot
  have hLip_le := hLip.dist_le_mul u₀ v₀
  rw [hG.metricSpace_dist_eq, hd1, Nat.cast_one, mul_one] at hLip_le
  exact hdist_pos.trans_le hLip_le

/-- Quantitative forward direction for $L^1$-compression functions: on any nontrivial locally
finite connected graph (`[Nontrivial V]`), an $L$-Lipschitz map $f : V \to L^1(\nu)$ with
$c \cdot \rho(d_G(u, v)) \le \|f(u) - f(v)\|$ ($\{\rho = 0\} = \{0\}$) yields FKG bond percolations
for every $p < 1$ with $\beta / \gamma \le L / c$ ($0 < L$ derived internally). -/
theorem rem_L1_Lipschitz_forward {V : Type u} {Y : Type w} [MeasurableSpace Y]
    (G : SimpleGraph V) [G.LocallyFinite] (hG : G.Connected) [Nontrivial V] {ν : Measure Y}
    {ρ : ℝ≥0∞ → ℝ≥0∞} (hρ : {x : ℝ≥0∞ | ρ x = 0} = {0}) {L : ℝ≥0} {c : ℝ}
    {f : V → Lp ℝ 1 ν} (hc : 0 < c)
    (hLip : @LipschitzWith V (Lp ℝ 1 ν) hG.metricSpace.toPseudoEMetricSpace _ L f)
    (hlow : ∀ u v : V, ENNReal.ofReal c * ρ (G.dist u v : ℝ≥0∞) ≤ ENNReal.ofReal ‖f u - f v‖) :
    ∀ p : ℝ, p < 1 →
      ∃ (P : Measure (G.edgeSet → Bool)) (_ : IsProbabilityMeasure P) (β γ : ℝ),
        0 < β ∧ 0 < γ ∧ β / γ ≤ (L : ℝ) / c ∧ HasMarginalsGt G P p ∧ SatisfiesFKG G P ∧
        ∀ u v : V, Real.exp (-β * (G.dist u v : ℝ)) ≤ twoPointFun G P u v ∧
          twoPointFun G P u v ≤
            (ENNReal.expNeg (ENNReal.ofReal γ * ρ (G.dist u v : ℝ≥0∞)) : ℝ) := by
  have hL : 0 < (L : ℝ) := lipschitz_pos_of_nontrivial G hG hρ hc hLip fun u v ↦ by
    simpa only [dist_eq_norm] using hlow u v
  let _ : MetricSpace V := hG.metricSpace
  let k (u v : V) : ℝ := ‖f u - f v‖
  have hk_adj : ∀ x y : V, G.Adj x y → k x y ≤ (L : ℝ) := fun x y hadj ↦ by
    have hle := hLip.dist_le_mul x y
    rw [dist_eq_norm, hG.metricSpace_dist_eq, adj_dist_eq_one hG hadj, Nat.cast_one, mul_one] at hle
    exact hle
  intro p hp
  obtain ⟨t, ht_pos, ht_marg⟩ := exists_pos_time_for_marginal hp hL
  obtain ⟨P, hProb, hFKG, hMargEq, hTPF, hδ⟩ :=
    cor_ConstructionL1_of_pos G hG (Or.inr (IsL1Kernel.of_lp ν f fun _ _ ↦ rfl)) ht_pos
  refine ⟨P, hProb, t * (L : ℝ), t * c, mul_pos ht_pos hL, mul_pos ht_pos hc,
    by rw [mul_div_mul_left _ _ ht_pos.ne'], hasMarginalsGt_iff.mpr fun e ↦ ?_, hFKG, ?_⟩
  · rcases e with ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ u v => rw [hMargEq u v hs]; exact ht_marg _ (hk_adj u v (G.mem_edgeSet.mp hs))
  · intro u v
    refine ⟨by simpa only [neg_mul] using hδ hL.le hk_adj u v, ?_⟩
    have hρ_ne_top : ρ (G.dist u v : ℝ≥0∞) ≠ ⊤ := fun htop ↦ by
      have hlt := (hlow u v).trans_lt ENNReal.ofReal_lt_top
      rw [htop, ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr hc)] at hlt
      exact lt_irrefl ⊤ hlt
    have hcρ : c * (ρ (G.dist u v : ℝ≥0∞)).toReal ≤ k u v := by
      have h := hlow u v
      rw [← ENNReal.ofReal_toReal hρ_ne_top, ← ENNReal.ofReal_mul hc.le] at h
      exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).mp h
    rw [← ENNReal.ofReal_toReal hρ_ne_top,
      expNeg_ofReal_mul (mul_pos ht_pos hc).le ENNReal.toReal_nonneg]
    exact (hTPF u v).2.trans (Real.exp_le_exp.mpr
      (by linarith [mul_le_mul_of_nonneg_left hcρ ht_pos.le]))

/-- Quantitative converse for $L^1$-compression functions: percolation decay with ratio
$\beta / \gamma \le C$ yields a $C$-Lipschitz map $f : V \to L^1(\nu)$ with
$\rho(d_G(u, v)) \le \|f(u) - f(v)\|$. -/
theorem rem_L1_Lipschitz_converse {V : Type u} (G : SimpleGraph V) [G.LocallyFinite]
    (hG : G.Connected) {ρ : ℝ≥0∞ → ℝ≥0∞} (hρ : {x : ℝ≥0∞ | ρ x = 0} = {0})
    {C : ℝ} (hC : 0 < C)
    (hPerc : ∀ p : ℝ, p < 1 →
      ∃ (P : Measure (G.edgeSet → Bool)) (_ : IsProbabilityMeasure P) (β γ : ℝ),
        0 < β ∧ 0 < γ ∧ β / γ ≤ C ∧ HasMarginalsGt G P p ∧
        ∀ u v : V, Real.exp (-β * (G.dist u v : ℝ)) ≤ twoPointFun G P u v ∧
          twoPointFun G P u v ≤ (ENNReal.expNeg (ENNReal.ofReal γ * ρ (G.dist u v : ℝ≥0∞)) : ℝ)) :
    ∃ (Y : Type u) (_ : MeasurableSpace Y) (ν : Measure Y) (f : V → Lp ℝ 1 ν),
      @LipschitzWith V (Lp ℝ 1 ν) hG.metricSpace.toPseudoEMetricSpace _ ⟨C, hC.le⟩ f ∧
        ∀ u v : V, ρ (G.dist u v : ℝ≥0∞) ≤ ENNReal.ofReal ‖f u - f v‖ := by
  let _ : MetricSpace V := hG.metricSpace
  have hρ_ne_top : ∀ u v : V, ρ (G.dist u v : ℝ≥0∞) ≠ ⊤ := by
    obtain ⟨P, _, β, γ, _, hγ, _, _, hTPF⟩ := hPerc 0 zero_lt_one
    intro u v htop
    have hlt : 0 < (ENNReal.expNeg (ENNReal.ofReal γ * ρ (G.dist u v : ℝ≥0∞)) : ℝ) :=
      (Real.exp_pos _).trans_le ((hTPF u v).1.trans (hTPF u v).2)
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr hγ), ENNReal.expNeg_top,
      NNReal.coe_zero] at hlt
    exact lt_irrefl 0 hlt
  have hρ0 : ρ 0 = 0 := (Set.ext_iff.mp hρ 0).mpr rfl
  have hρ1 : ρ 1 ≠ 0 := fun h0 ↦ one_ne_zero ((Set.ext_iff.mp hρ 1).mp h0)
  let a (u v : V) : ℝ := (ρ (G.dist u v : ℝ≥0∞)).toReal
  have hPerc' : ∀ p : ℝ, p < 1 →
      ∃ (P : Measure (G.edgeSet → Bool)) (_ : IsProbabilityMeasure P) (β γ : ℝ),
        0 < β ∧ 0 < γ ∧ β / γ ≤ C ∧ HasMarginalsGt G P p ∧
        ∀ u v : V, Real.exp (-β * (G.dist u v : ℝ)) ≤ twoPointFun G P u v ∧
          twoPointFun G P u v ≤ Real.exp (-γ * a u v) := fun p hp ↦ by
    obtain ⟨P, hProb, β, γ, hβ, hγ, hrat, hMarg, hTPF⟩ := hPerc p hp
    refine ⟨P, hProb, β, γ, hβ, hγ, hrat, hMarg, fun u v ↦ ⟨(hTPF u v).1, (hTPF u v).2.trans_eq ?_⟩⟩
    conv_lhs => rw [← ENNReal.ofReal_toReal (hρ_ne_top u v)]
    exact expNeg_ofReal_mul hγ.le ENNReal.toReal_nonneg
  have hpos : ∀ u v : V, G.Adj u v → 0 < a u v := fun u v hadj ↦ by
    dsimp only [a]; rw [adj_dist_eq_one hG hadj, Nat.cast_one]
    exact ENNReal.toReal_pos hρ1 (by simpa [adj_dist_eq_one hG hadj] using hρ_ne_top u v)
  obtain ⟨k, hk_md, hk_bd⟩ := exists_md_kernel_of_percolation_bounds G hG a
    (fun u v ↦ (G.dist u v : ℝ)) (fun u ↦ by simp [a, hρ0]) (fun _ _ ↦ Nat.cast_nonneg _)
    hpos hC hPerc'
  obtain ⟨Y, mY, ν, f, hf⟩ := isL1Kernel_iff.mp hk_md.isL1Kernel
  refine ⟨Y, mY, ν, f, LipschitzWith.of_dist_le_mul fun u v ↦ ?_, fun u v ↦ ?_⟩
  · rw [dist_eq_norm, ← hf u v, hG.metricSpace_dist_eq]; exact (hk_bd u v).2
  · rw [← ENNReal.ofReal_toReal (hρ_ne_top u v)]
    exact ENNReal.ofReal_le_ofReal ((hk_bd u v).1.trans_eq (hf u v))

/-- Characterization of general $L^1$-compression functions $\rho : [0, \infty] \to [0, \infty]$
with $\{\rho = 0\} = \{0\}$ via general bond percolations with arbitrarily large edge marginals
and two-point bounds. -/
theorem theorem_L1_Compression_Functions {V : Type u} (G : SimpleGraph V) [G.LocallyFinite]
    (hG : G.Connected) (ρ : ℝ≥0∞ → ℝ≥0∞) (hρ : {x : ℝ≥0∞ | ρ x = 0} = {0}) :
    (∃ (Y : Type u) (_ : MeasurableSpace Y) (ν : Measure Y) (L : ℝ≥0) (c : ℝ) (f : V → Lp ℝ 1 ν),
      0 < c ∧ @LipschitzWith V (Lp ℝ 1 ν) hG.metricSpace.toPseudoEMetricSpace _ L f ∧
        ∀ u v : V, ENNReal.ofReal c * ρ (G.dist u v : ℝ≥0∞) ≤ ENNReal.ofReal ‖f u - f v‖) ↔
      (∃ C : ℝ, 0 < C ∧ ∀ p : ℝ, p < 1 →
        ∃ (P : Measure (G.edgeSet → Bool)) (_ : IsProbabilityMeasure P) (β γ : ℝ),
          0 < β ∧ 0 < γ ∧ β / γ ≤ C ∧ HasMarginalsGt G P p ∧
          ∀ u v : V, Real.exp (-β * (G.dist u v : ℝ)) ≤ twoPointFun G P u v ∧
            twoPointFun G P u v ≤
              (ENNReal.expNeg (ENNReal.ofReal γ * ρ (G.dist u v : ℝ≥0∞)) : ℝ)) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨Y, _, ν, L, c, f, hc, hLip, hlow⟩
    rcases subsingleton_or_nontrivial V with hsub | hnt
    · refine ⟨(1 : ℝ), one_pos, fun p _ ↦
        ⟨G.bondMeasure (0 : unitInterval), inferInstance, (1 : ℝ), (1 : ℝ), one_pos, one_pos,
          le_of_eq (div_one (1 : ℝ)),
          hasMarginalsGt_iff.mpr fun e ↦ False.elim <| by
            rcases e with ⟨s, hs⟩
            induction s using Sym2.ind with
            | _ u v => exact (G.ne_of_adj (G.mem_edgeSet.mp hs)) (Subsingleton.elim u v),
          fun u v ↦ ?_⟩⟩
      obtain rfl : u = v := Subsingleton.elim u v
      have hρ0 : ρ 0 = 0 := (Set.ext_iff.mp hρ 0).mpr rfl
      simp [hρ0]
    · have hL : 0 < (L : ℝ) := lipschitz_pos_of_nontrivial G hG hρ hc hLip fun u v ↦ by
        simpa only [dist_eq_norm] using hlow u v
      refine ⟨(L : ℝ) / c, div_pos hL hc, fun p hp ↦ ?_⟩
      obtain ⟨P, hProb, β, γ, hβ, hγ, hrat, hMarg, _, hTPF⟩ :=
        rem_L1_Lipschitz_forward G hG hρ hc hLip hlow p hp
      exact ⟨P, hProb, β, γ, hβ, hγ, hrat, hMarg, hTPF⟩
  · rintro ⟨C, hC, hPerc⟩
    obtain ⟨Y, mY, ν, f, hLip, hlow⟩ := rem_L1_Lipschitz_converse G hG hρ hC hPerc
    refine ⟨Y, mY, ν, ⟨C, hC.le⟩, 1, f, one_pos, hLip, fun u v ↦ ?_⟩
    simpa only [ENNReal.ofReal_one, one_mul] using hlow u v

/-- Real-valued specialization of `theorem_L1_Compression_Functions` for functions
$\rho : \mathbb{R} \to \mathbb{R}$ vanishing only at $0$ on $[0, \infty)$. -/
theorem theorem_L1_Compression_Functions_real {V : Type u} (G : SimpleGraph V) [G.LocallyFinite]
    (hG : G.Connected) (ρ : ℝ → ℝ) (hρ0 : ∀ x ≥ 0, 0 ≤ ρ x)
    (hρz : ∀ x ≥ 0, ρ x = 0 ↔ x = 0) :
    (∃ (Y : Type u) (_ : MeasurableSpace Y) (ν : Measure Y) (L : ℝ≥0) (c : ℝ) (f : V → Lp ℝ 1 ν),
      0 < c ∧ @LipschitzWith V (Lp ℝ 1 ν) hG.metricSpace.toPseudoEMetricSpace _ L f ∧
        ∀ u v : V, c * ρ (G.dist u v : ℝ) ≤ ‖f u - f v‖) ↔
      (∃ C : ℝ, 0 < C ∧ ∀ p : ℝ, p < 1 →
        ∃ (P : Measure (G.edgeSet → Bool)) (_ : IsProbabilityMeasure P) (β γ : ℝ),
          0 < β ∧ 0 < γ ∧ β / γ ≤ C ∧ HasMarginalsGt G P p ∧
          ∀ u v : V, Real.exp (-β * (G.dist u v : ℝ)) ≤ twoPointFun G P u v ∧
            twoPointFun G P u v ≤ Real.exp (-γ * ρ (G.dist u v : ℝ))) := by
  let ρ' : ℝ≥0∞ → ℝ≥0∞ := fun x ↦ if x = ⊤ then 1 else ENNReal.ofReal (ρ x.toReal)
  have hρ' : {x : ℝ≥0∞ | ρ' x = 0} = {0} := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, ρ']
    by_cases hx : x = ⊤
    · simp [hx]
    · simp only [hx, ↓reduceIte, ENNReal.ofReal_eq_zero]
      exact ⟨fun hle ↦ ((ENNReal.toReal_eq_zero_iff x).mp ((hρz _ ENNReal.toReal_nonneg).mp
        (le_antisymm hle (hρ0 _ ENNReal.toReal_nonneg)))).resolve_right hx,
        by rintro rfl; simp [(hρz 0 le_rfl).mpr rfl]⟩
  have hρ'_nat : ∀ n : ℕ, ρ' (n : ℝ≥0∞) = ENNReal.ofReal (ρ (n : ℝ)) := fun n ↦ by
    simp [ρ', ENNReal.natCast_ne_top]
  have hexp_eq : ∀ {γ : ℝ} (hγ : 0 ≤ γ) (u v : V),
      ((ENNReal.expNeg (ENNReal.ofReal γ * ρ' (G.dist u v : ℝ≥0∞)) : ℝ≥0) : ℝ) =
        Real.exp (-γ * ρ (G.dist u v : ℝ)) := fun hγ u v ↦ by
    rw [hρ'_nat, expNeg_ofReal_mul hγ (hρ0 _ (Nat.cast_nonneg _))]
  have hiff := theorem_L1_Compression_Functions G hG ρ' hρ'
  refine ⟨fun ⟨Y, mY, ν, L, c, f, hc, hLip, hlow⟩ ↦ ?_, fun ⟨C, hC, hPerc⟩ ↦ ?_⟩
  · obtain ⟨C, hC, hPerc⟩ := hiff.mp ⟨Y, mY, ν, L, c, f, hc, hLip, fun u v ↦ by
      rw [hρ'_nat, ← ENNReal.ofReal_mul hc.le]; exact ENNReal.ofReal_le_ofReal (hlow u v)⟩
    refine ⟨C, hC, fun p hp ↦ ?_⟩
    obtain ⟨P, hProb, β, γ, hβ, hγ, hrat, hMarg, hTPF⟩ := hPerc p hp
    exact ⟨P, hProb, β, γ, hβ, hγ, hrat, hMarg,
      fun u v ↦ ⟨(hTPF u v).1, (hTPF u v).2.trans_eq (hexp_eq hγ.le u v)⟩⟩
  · obtain ⟨Y, mY, ν, L, c, f, hc, hLip, hlow'⟩ := hiff.mpr ⟨C, hC, fun p hp ↦ by
      obtain ⟨P, hProb, β, γ, hβ, hγ, hrat, hMarg, hTPF⟩ := hPerc p hp
      exact ⟨P, hProb, β, γ, hβ, hγ, hrat, hMarg,
        fun u v ↦ ⟨(hTPF u v).1, (hTPF u v).2.trans_eq (hexp_eq hγ.le u v).symm⟩⟩⟩
    refine ⟨Y, mY, ν, L, c, f, hc, hLip, fun u v ↦ ?_⟩
    have h := hlow' u v
    rw [hρ'_nat, ← ENNReal.ofReal_mul hc.le] at h
    exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).mp h

end L1CompressionFunctions

/-! ### 2. Stretched-Exponential Percolation and the $L^1$-Compression Exponent -/

section L1CompressionExponent

/-- Stretched-exponential two-point percolation condition at exponent $\alpha \in [0, 1]$: there
exists $C > 0$ such that for every $p < 1$ there exists a general bond percolation $P$ with
marginals $> p$ and $\exp(-\beta d_G(u, v)) \le \tau(u, v) \le \exp(-\gamma d_G(u, v)^\alpha)$
for all $u \ne v$ and some $\beta, \gamma > 0$ with $\beta / \gamma \le C$. -/
def HasStretchedExpPercolation {V : Type u} (G : SimpleGraph V) (α : ℝ) : Prop :=
  α ∈ Set.Icc (0 : ℝ) 1 ∧ ∃ C : ℝ, 0 < C ∧ ∀ p : ℝ, p < 1 →
    ∃ (P : Measure (G.edgeSet → Bool)) (_ : IsProbabilityMeasure P) (β γ : ℝ),
      0 < β ∧ 0 < γ ∧ β / γ ≤ C ∧ HasMarginalsGt G P p ∧
      ∀ u v : V, u ≠ v →
        Real.exp (-β * (G.dist u v : ℝ)) ≤ twoPointFun G P u v ∧
        twoPointFun G P u v ≤ Real.exp (-γ * (G.dist u v : ℝ) ^ α)

/-- Unfolding identity for `HasStretchedExpPercolation`. -/
theorem hasStretchedExpPercolation_def {V : Type u} (G : SimpleGraph V) (α : ℝ) :
    HasStretchedExpPercolation G α = (α ∈ Set.Icc (0 : ℝ) 1 ∧ ∃ C : ℝ, 0 < C ∧
      ∀ p : ℝ, p < 1 →
        ∃ (P : Measure (G.edgeSet → Bool)) (_ : IsProbabilityMeasure P) (β γ : ℝ),
          0 < β ∧ 0 < γ ∧ β / γ ≤ C ∧ HasMarginalsGt G P p ∧
          ∀ u v : V, u ≠ v →
            Real.exp (-β * (G.dist u v : ℝ)) ≤ twoPointFun G P u v ∧
            twoPointFun G P u v ≤ Real.exp (-γ * (G.dist u v : ℝ) ^ α)) := by
  rfl

/-- Characterization of `HasStretchedExpPercolation`. -/
@[simp, grind =] theorem hasStretchedExpPercolation_iff {V : Type u} {G : SimpleGraph V}
    {α : ℝ} : HasStretchedExpPercolation G α ↔ α ∈ Set.Icc (0 : ℝ) 1 ∧ ∃ C : ℝ, 0 < C ∧
      ∀ p : ℝ, p < 1 →
        ∃ (P : Measure (G.edgeSet → Bool)) (_ : IsProbabilityMeasure P) (β γ : ℝ),
          0 < β ∧ 0 < γ ∧ β / γ ≤ C ∧ HasMarginalsGt G P p ∧
          ∀ u v : V, u ≠ v →
            Real.exp (-β * (G.dist u v : ℝ)) ≤ twoPointFun G P u v ∧
            twoPointFun G P u v ≤ Real.exp (-γ * (G.dist u v : ℝ) ^ α) := by
  rfl

/-- For $\alpha > 0$, `HasStretchedExpPercolation` holds without the $u \ne v$ guard since
$0^\alpha = 0$. -/
theorem hasStretchedExpPercolation_iff_forall_of_pos {V : Type u} {G : SimpleGraph V} {α : ℝ}
    (hα : 0 < α) : HasStretchedExpPercolation G α ↔ α ≤ 1 ∧ ∃ C : ℝ, 0 < C ∧
      ∀ p : ℝ, p < 1 →
        ∃ (P : Measure (G.edgeSet → Bool)) (_ : IsProbabilityMeasure P) (β γ : ℝ),
          0 < β ∧ 0 < γ ∧ β / γ ≤ C ∧ HasMarginalsGt G P p ∧
          ∀ u v : V,
            Real.exp (-β * (G.dist u v : ℝ)) ≤ twoPointFun G P u v ∧
            twoPointFun G P u v ≤ Real.exp (-γ * (G.dist u v : ℝ) ^ α) := by
  rw [hasStretchedExpPercolation_def, Set.mem_Icc]
  refine ⟨fun ⟨⟨_, hα1⟩, C, hC, hPerc⟩ ↦ ⟨hα1, C, hC, fun p hp ↦ ?_⟩,
    fun ⟨hα1, C, hC, hPerc⟩ ↦ ⟨⟨hα.le, hα1⟩, C, hC, fun p hp ↦ ?_⟩⟩
  · obtain ⟨P, hProb, β, γ, hβ, hγ, hrat, hMarg, hTPF⟩ := hPerc p hp
    refine ⟨P, hProb, β, γ, hβ, hγ, hrat, hMarg, fun u v ↦ ?_⟩
    by_cases huv : u = v
    · subst huv; simp [Real.zero_rpow hα.ne']
    · exact hTPF u v huv
  · obtain ⟨P, hProb, β, γ, hβ, hγ, hrat, hMarg, hTPF⟩ := hPerc p hp
    exact ⟨P, hProb, β, γ, hβ, hγ, hrat, hMarg, fun u v _ ↦ hTPF u v⟩

/-- Counterexample showing why the diagonal guard $u \ne v$ is required in
`\eqref{equ-DefL1Compression}` and `\eqref{equ-LpBound}` at $\alpha = 0$: if $X$ is nonempty and
$0^0 = 1$, no $c > 0$ and map $f : X \to E$ into a normed space can satisfy
$c \, d(u, v)^0 \le \|f(u) - f(v)\|$ for all $u, v \in X$. -/
theorem not_lpCompression_forall_zero_of_nonempty {X : Type*} [PseudoMetricSpace X] [Nonempty X]
    {E : Type*} [SeminormedAddCommGroup E] (f : X → E) {c : ℝ} (hc : 0 < c) :
    ¬ ∀ u v : X, c * dist u v ^ (0 : ℝ) ≤ ‖f u - f v‖ := by
  intro h
  obtain ⟨x⟩ := ‹Nonempty X›
  have hx := h x x
  rw [dist_self, Real.rpow_zero, mul_one, sub_self, norm_zero] at hx
  linarith

/-- Counterexample showing why the diagonal guard $u \ne v$ is required at $\alpha = 0$: if
$V$ is nonempty and $0^0 = 1$ (under standard real power conventions), no probability measure $P$
with $\gamma > 0$ can satisfy $\tau(v, v) \le \exp(-\gamma \cdot d_G(v, v)^0) = \exp(-\gamma) < 1$,
even though every locally finite connected graph achieves exponent $0$ off the diagonal. -/
theorem not_stretchedExp_forall_zero_of_nonempty {V : Type u} [Nonempty V] (G : SimpleGraph V)
    (P : Measure (G.edgeSet → Bool)) [IsProbabilityMeasure P] {γ : ℝ} (hγ : 0 < γ) :
    ¬ ∀ u v : V, twoPointFun G P u v ≤ Real.exp (-γ * (G.dist u v : ℝ) ^ (0 : ℝ)) := by
  intro h
  obtain ⟨v⟩ := ‹Nonempty V›
  have hv := h v v
  rw [twoPointFun_self, SimpleGraph.dist_self, Nat.cast_zero, Real.rpow_zero, mul_one,
    Real.one_le_exp_iff] at hv
  linarith

/-- Equivalence between `HasLpCompressionExp 1` and `HasStretchedExpPercolation` at every exponent
$\alpha \in \mathbb{R}$ on a locally finite connected graph. -/
theorem hasLpCompressionExp_one_iff_hasStretchedExpPercolation {V : Type u} (G : SimpleGraph V)
    [G.LocallyFinite] (hG : G.Connected) (α : ℝ) :
    @HasLpCompressionExp 1 _ V hG.metricSpace.toPseudoMetricSpace α ↔
      HasStretchedExpPercolation G α := by
  by_cases hα : α ∈ Set.Icc (0 : ℝ) 1
  · let ρ_α : ℝ≥0∞ → ℝ≥0∞ :=
      fun x ↦ if x = 0 then 0 else if x = ⊤ then ⊤ else ENNReal.ofReal (x.toReal ^ α)
    have hρ_α : {x : ℝ≥0∞ | ρ_α x = 0} = {0} := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, ρ_α]
      by_cases hx0 : x = 0
      · simp [hx0]
      · by_cases hx_top : x = ⊤
        · simp [hx_top]
        · have hx_pos : 0 < x.toReal := ENNReal.toReal_pos hx0 hx_top
          simp [hx0, hx_top, (Real.rpow_pos_of_pos hx_pos α).not_ge]
    have hρ_val : ∀ {u v : V}, u ≠ v →
        ρ_α (G.dist u v : ℝ≥0∞) = ENNReal.ofReal ((G.dist u v : ℝ) ^ α) := fun {u v} huv ↦ by
      have hd_ne : G.dist u v ≠ 0 := fun h0 ↦ huv (hG.dist_eq_zero_iff.mp h0)
      simp [ρ_α, Nat.cast_ne_zero.mpr hd_ne, ENNReal.natCast_ne_top]
    have hiff := theorem_L1_Compression_Functions G hG ρ_α hρ_α
    have hlhs : @HasLpCompressionExp 1 _ V hG.metricSpace.toPseudoMetricSpace α ↔
        (∃ (Y : Type u) (_ : MeasurableSpace Y) (ν : Measure Y) (L : ℝ≥0) (c : ℝ)
          (f : V → Lp ℝ 1 ν), 0 < c ∧
          @LipschitzWith V (Lp ℝ 1 ν) hG.metricSpace.toPseudoEMetricSpace _ L f ∧
          ∀ u v : V, ENNReal.ofReal c * ρ_α (G.dist u v : ℝ≥0∞) ≤ ENNReal.ofReal ‖f u - f v‖) := by
      rw [@hasLpCompressionExp_iff 1 _ V hG.metricSpace.toPseudoMetricSpace α]
      refine ⟨fun ⟨_, Y, mY, ν, L, c, f, hc, hLip, hlow⟩ ↦
          ⟨Y, mY, ν, L, c, f, hc, hLip, fun u v ↦ ?_⟩,
        fun ⟨Y, mY, ν, L, c, f, hc, hLip, hlow⟩ ↦
          ⟨hα, Y, mY, ν, L, c, f, hc, hLip, fun u v huv ↦ ?_⟩⟩
      · by_cases huv : u = v
        · subst huv; simp [ρ_α]
        · rw [hρ_val huv, ← ENNReal.ofReal_mul hc.le]
          exact ENNReal.ofReal_le_ofReal (by simpa only [hG.metricSpace_dist_eq] using hlow u v huv)
      · have h := hlow u v
        rw [hρ_val huv, ← ENNReal.ofReal_mul hc.le] at h
        simpa only [hG.metricSpace_dist_eq] using
          (ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).mp h
    have hrhs : (∃ C : ℝ, 0 < C ∧ ∀ p : ℝ, p < 1 →
          ∃ (P : Measure (G.edgeSet → Bool)) (_ : IsProbabilityMeasure P) (β γ : ℝ),
            0 < β ∧ 0 < γ ∧ β / γ ≤ C ∧ HasMarginalsGt G P p ∧
            ∀ u v : V, Real.exp (-β * (G.dist u v : ℝ)) ≤ twoPointFun G P u v ∧
              twoPointFun G P u v ≤
                (ENNReal.expNeg (ENNReal.ofReal γ * ρ_α (G.dist u v : ℝ≥0∞)) : ℝ)) ↔
        HasStretchedExpPercolation G α := by
      rw [hasStretchedExpPercolation_def]
      refine ⟨fun ⟨C, hC, hPerc⟩ ↦ ⟨hα, C, hC, fun p hp ↦ ?_⟩,
        fun ⟨_, C, hC, hPerc⟩ ↦ ⟨C, hC, fun p hp ↦ ?_⟩⟩
      · obtain ⟨P, hProb, β, γ, hβ, hγ, hrat, hMarg, hTPF⟩ := hPerc p hp
        refine ⟨P, hProb, β, γ, hβ, hγ, hrat, hMarg, fun u v huv ↦ ⟨(hTPF u v).1, ?_⟩⟩
        refine (hTPF u v).2.trans_eq ?_
        rw [hρ_val huv, expNeg_ofReal_mul hγ.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
      · obtain ⟨P, hProb, β, γ, hβ, hγ, hrat, hMarg, hTPF⟩ := hPerc p hp
        refine ⟨P, hProb, β, γ, hβ, hγ, hrat, hMarg, fun u v ↦ ?_⟩
        by_cases huv : u = v
        · subst huv; simp [ρ_α]
        · refine ⟨(hTPF u v huv).1, (hTPF u v huv).2.trans_eq ?_⟩
          rw [hρ_val huv, expNeg_ofReal_mul hγ.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
    exact hlhs.trans (hiff.trans hrhs)
  · simp [hα]

/-- Every locally finite connected graph achieves `HasStretchedExpPercolation` at exponent $0$. -/
theorem hasStretchedExpPercolation_zero {V : Type u} (G : SimpleGraph V) [G.LocallyFinite]
    (hG : G.Connected) : HasStretchedExpPercolation G 0 :=
  (hasLpCompressionExp_one_iff_hasStretchedExpPercolation G hG 0).mp
    (hasLpCompressionExp_zero_of_connected (by simp) hG)

/-- Nonemptiness of the stretched-exponential percolation set `{α | HasStretchedExpPercolation G α}`
on any locally finite connected graph. -/
theorem hasStretchedExpPercolation_nonempty {V : Type u} (G : SimpleGraph V) [G.LocallyFinite]
    (hG : G.Connected) : {α : ℝ | HasStretchedExpPercolation G α}.Nonempty :=
  ⟨0, hasStretchedExpPercolation_zero G hG⟩

/-- Upper boundedness by $1$ of `{α | HasStretchedExpPercolation G α}`. -/
theorem hasStretchedExpPercolation_bddAbove {V : Type u} (G : SimpleGraph V) :
    BddAbove {α : ℝ | HasStretchedExpPercolation G α} :=
  ⟨1, fun _ hα ↦ ((hasStretchedExpPercolation_iff.mp hα).1).2⟩

/-- Characterization of the $L^1$-compression exponent $\alpha_1^*(G)$ of a locally finite
connected graph via stretched-exponential percolation decay. -/
theorem theorem_L1_Compression_Exponent {V : Type u} (G : SimpleGraph V) [G.LocallyFinite]
    (hG : G.Connected) :
    graphL1CompressionExp G hG = sSup {α : ℝ | HasStretchedExpPercolation G α} := by
  rw [graphL1CompressionExp_def, @l1CompressionExp_def V hG.metricSpace.toPseudoMetricSpace,
    @lpCompressionExp_def 1 _ V hG.metricSpace.toPseudoMetricSpace]
  congr 1; ext α
  exact hasLpCompressionExp_one_iff_hasStretchedExpPercolation G hG α

/-- Introductory equivalence between the $L^1$-compression exponent `graphL1CompressionExp G hG`
and the supremum of stretched-exponential percolation exponents on a locally finite connected
graph $G$. -/
theorem theorem_L1NE {V : Type u} (G : SimpleGraph V) [G.LocallyFinite] (hG : G.Connected) :
    graphL1CompressionExp G hG = sSup {α : ℝ | HasStretchedExpPercolation G α} :=
  theorem_L1_Compression_Exponent G hG

/-- Sequence-space $\ell^1(\mathbb{N})$ bridge equating `Metric.lpCompressionExponent 1` on $G$
to the stretched-exponential percolation supremum. -/
theorem lpCompressionExponent_one_eq_sSup_stretchedExp {V : Type u} (G : SimpleGraph V)
    [G.LocallyFinite] (hG : G.Connected) :
    @Metric.lpCompressionExponent 1 _ V hG.metricSpace.toPseudoMetricSpace =
      sSup {α : ℝ | HasStretchedExpPercolation G α} :=
  (graphL1CompressionExp_eq_lpCompressionExponent G hG).symm.trans
    (theorem_L1_Compression_Exponent G hG)

/-- For any finitely generated group $\Gamma$ and any Cayley generating set `IsCayleyGenSet S`,
`groupL1CompressionExp Γ` equals the stretched-exponential percolation supremum of
`SimpleGraph.mulCayley S`. -/
theorem cor_L1NE_groups {Γ : Type u} [Group Γ] [Group.FG Γ] (S : Set Γ) (hS : IsCayleyGenSet S) :
    groupL1CompressionExp Γ =
      sSup {α : ℝ | HasStretchedExpPercolation (SimpleGraph.mulCayley S) α} := by
  let _ : (SimpleGraph.mulCayley S).LocallyFinite := hS.locallyFinite_mulCayley
  exact hS.groupL1CompressionExp_eq_graphL1CompressionExp.trans
    (theorem_L1NE (SimpleGraph.mulCayley S) hS.connected_mulCayley)

/-- Canonical sequence-space $\ell^1(\mathbb{N})$ characterization of `groupL1CompressionExp` on
any finitely generated group $\Gamma$ equipped with the word metric of $\{1\} \cup S$. -/
theorem cor_L1NE_groups_lpCompressionExponent {Γ : Type u} [Group Γ] [Group.FG Γ] (S : Set Γ)
    (hS : IsCayleyGenSet S) :
    @Metric.lpCompressionExponent 1 _ Γ
        hS.isFiniteSymmGenSet_insert_one.wordMetricSpace.toPseudoMetricSpace =
      sSup {α : ℝ | HasStretchedExpPercolation (SimpleGraph.mulCayley S) α} :=
  hS.groupL1CompressionExp_eq_lpCompressionExponent.symm.trans (cor_L1NE_groups S hS)

/-- Cayley-graph invariance: the stretched-exponential percolation supremum of
`SimpleGraph.mulCayley S` is independent of the choice of finite symmetric generating set
`IsCayleyGenSet S`. -/
theorem cor_L1NE_groups_invariance {Γ : Type u} [Group Γ] [Group.FG Γ] {S₁ S₂ : Set Γ}
    (hS₁ : IsCayleyGenSet S₁) (hS₂ : IsCayleyGenSet S₂) :
    sSup {α : ℝ | HasStretchedExpPercolation (SimpleGraph.mulCayley S₁) α} =
      sSup {α : ℝ | HasStretchedExpPercolation (SimpleGraph.mulCayley S₂) α} :=
  (cor_L1NE_groups S₁ hS₁).symm.trans (cor_L1NE_groups S₂ hS₂)

end L1CompressionExponent

/-! ### 3. Extensions to $L^p$-Compression Exponents -/

section LpCompressionRemarks

private lemma real_le_rpow_of_nat {n : ℕ} {p : ℝ} (hp : 1 ≤ p) : (n : ℝ) ≤ (n : ℝ) ^ p := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Real.zero_rpow (by linarith : p ≠ 0)]
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn1 hp

/-- Forward $L^p$-extension ($p \ge 1$): percolation decay
$\exp(-\beta d_G^p) \le \tau \le \exp(-\gamma \rho(d_G)^p)$ with $\beta / \gamma \le C$ produces
both a measure definite kernel $\rho(d_G)^p \le k \le C d_G^p$ and an $L^p(\nu)$ Lipschitz
embedding with lower bound $\rho(d_G(u, v)) \le \|f(u) - f(v)\|$. -/
theorem rem_Lp_compression_of_percolation {V : Type u} (G : SimpleGraph V) [G.LocallyFinite]
    (hG : G.Connected) {p : ℝ} (hp : 1 ≤ p) {ρ : ℝ → ℝ} (hρ0 : ∀ x ≥ 0, 0 ≤ ρ x)
    (hρz : ∀ x ≥ 0, ρ x = 0 ↔ x = 0) {C : ℝ} (hC : 0 < C)
    (hPerc : ∀ q : ℝ, q < 1 →
      ∃ (P : Measure (G.edgeSet → Bool)) (_ : IsProbabilityMeasure P) (β γ : ℝ),
        0 < β ∧ 0 < γ ∧ β / γ ≤ C ∧ HasMarginalsGt G P q ∧
        ∀ u v : V, Real.exp (-β * (G.dist u v : ℝ) ^ p) ≤ twoPointFun G P u v ∧
          twoPointFun G P u v ≤ Real.exp (-γ * ρ (G.dist u v : ℝ) ^ p)) :
    (∃ k : V → V → ℝ, IsMeasureDefiniteKernel k ∧
      ∀ u v : V, ρ (G.dist u v : ℝ) ^ p ≤ k u v ∧ k u v ≤ C * (G.dist u v : ℝ) ^ p) ∧
    (let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
      ∃ (Y : Type u) (_ : MeasurableSpace Y) (ν : Measure Y) (L : ℝ≥0)
        (f : V → Lp ℝ (ENNReal.ofReal p) ν),
        @LipschitzWith V (Lp ℝ (ENNReal.ofReal p) ν) hG.metricSpace.toPseudoEMetricSpace _ L f ∧
          ∀ u v : V, ρ (G.dist u v : ℝ) ≤ ‖f u - f v‖) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hpos : ∀ u v : V, G.Adj u v → 0 < ρ (G.dist u v : ℝ) ^ p := fun u v hadj ↦ by
    rw [adj_dist_eq_one hG hadj, Nat.cast_one]
    exact Real.rpow_pos_of_pos
      (lt_of_le_of_ne (hρ0 1 zero_le_one) fun h0 ↦ one_ne_zero ((hρz 1 zero_le_one).mp h0.symm)) p
  obtain ⟨k, hk_md, hk_bd⟩ := exists_md_kernel_of_percolation_bounds G hG
    (fun u v ↦ ρ (G.dist u v : ℝ) ^ p) (fun u v ↦ (G.dist u v : ℝ) ^ p)
    (fun u ↦ by simp [(hρz 0 le_rfl).mpr rfl, Real.zero_rpow hp_pos.ne'])
    (fun u v ↦ Real.rpow_nonneg (Nat.cast_nonneg _) p) hpos hC hPerc
  refine ⟨⟨k, hk_md, hk_bd⟩, ?_⟩
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  let q : ℝ≥0∞ := ENNReal.ofReal p
  have hq0 : q ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hq_top : q ≠ ⊤ := ENNReal.ofReal_ne_top
  have hq_to : q.toReal = p := ENNReal.toReal_ofReal hp_pos.le
  obtain ⟨o⟩ := hG.nonempty
  obtain ⟨Ω, mΩ, μ, S, hmS, hS⟩ := isMeasureDefiniteKernel_iff.mp hk_md
  have hfin₁ : ∀ x : V, μ (S x \ S o) ≠ ⊤ := fun x ↦
    ((measure_mono (Set.symmDiff_def (S x) (S o) ▸ Set.subset_union_left)).trans_lt
      ((hS x o).2 ▸ ENNReal.ofReal_lt_top)).ne
  have hfin₂ : ∀ x : V, μ (S o \ S x) ≠ ⊤ := fun x ↦
    ((measure_mono (Set.symmDiff_def (S x) (S o) ▸ Set.subset_union_right)).trans_lt
      ((hS x o).2 ▸ ENNReal.ofReal_lt_top)).ne
  let f : V → Lp ℝ q μ := fun x ↦
    indicatorConstLp q ((hmS x).diff (hmS o)) (hfin₁ x) (1 : ℝ) -
      indicatorConstLp q ((hmS o).diff (hmS x)) (hfin₂ x) (1 : ℝ)
  have hae_x : ∀ z : V, (f z : Ω → ℝ) =ᵐ[μ]
      fun ω ↦ (S z).indicator (fun _ ↦ (1 : ℝ)) ω - (S o).indicator (fun _ ↦ (1 : ℝ)) ω := by
    intro z
    filter_upwards [Lp.coeFn_sub
        (indicatorConstLp q ((hmS z).diff (hmS o)) (hfin₁ z) (1 : ℝ))
        (indicatorConstLp q ((hmS o).diff (hmS z)) (hfin₂ z) (1 : ℝ)),
      indicatorConstLp_coeFn (p := q) (hs := (hmS z).diff (hmS o)) (hμs := hfin₁ z) (c := (1 : ℝ)),
      indicatorConstLp_coeFn (p := q) (hs := (hmS o).diff (hmS z)) (hμs := hfin₂ z) (c := (1 : ℝ))]
      with ω hsub h₁ h₂
    rw [hsub, Pi.sub_apply, h₁, h₂]
    by_cases hz : ω ∈ S z <;> by_cases ho : ω ∈ S o <;> simp [hz, ho]
  have hnorm_eq : ∀ u v : V, ‖f u - f v‖ = k u v ^ (1 / p) := fun u v ↦ by
    have hae_diff : ((f u - f v : Lp ℝ q μ) : Ω → ℝ) =ᵐ[μ]
        fun ω ↦ (S u).indicator (fun _ ↦ (1 : ℝ)) ω - (S v).indicator (fun _ ↦ (1 : ℝ)) ω := by
      filter_upwards [Lp.coeFn_sub (f u) (f v), hae_x u, hae_x v] with ω hsub hu hv
      rw [hsub, Pi.sub_apply, hu, hv]; ring
    have hasm : AEStronglyMeasurable
        (fun ω ↦ (S u).indicator (fun _ ↦ (1 : ℝ)) ω - (S v).indicator (fun _ ↦ (1 : ℝ)) ω) μ :=
      ((measurable_const.indicator (hmS u)).sub
        (measurable_const.indicator (hmS v))).aestronglyMeasurable
    have hpow_eq : (fun ω ↦ ‖(S u).indicator (fun _ ↦ (1 : ℝ)) ω -
        (S v).indicator (fun _ ↦ (1 : ℝ)) ω‖ₑ ^ p) =
        (symmDiff (S u) (S v)).indicator (1 : Ω → ℝ≥0∞) := by
      ext ω; by_cases hu : ω ∈ S u <;> by_cases hv : ω ∈ S v <;>
        simp [hu, hv, Set.symmDiff_def, ENNReal.zero_rpow_of_pos hp_pos]
    have hel : eLpNorm (f u - f v) q μ = ENNReal.ofReal (k u v) ^ (1 / p) := by
      rw [eLpNorm_congr_ae hae_diff, eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top hasm,
        hq_to, hpow_eq, lintegral_indicator_one ((hmS u).symmDiff (hmS v)), (hS u v).2]
    rw [Lp.norm_def, hel, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (hS u v).1]
  let L : ℝ≥0 := ⟨C ^ (1 / p), by positivity⟩
  refine ⟨Ω, mΩ, μ, L, f, ?_, fun u v ↦ ?_⟩
  · refine @LipschitzWith.of_dist_le_mul V (Lp ℝ q μ)
      hG.metricSpace.toPseudoMetricSpace _ L f fun u v ↦ ?_
    rw [dist_eq_norm, hnorm_eq u v, hG.metricSpace_dist_eq]
    calc k u v ^ (1 / p) ≤ (C * (G.dist u v : ℝ) ^ p) ^ (1 / p) :=
          Real.rpow_le_rpow (hS u v).1 (hk_bd u v).2 (by positivity)
      _ = C ^ (1 / p) * ((G.dist u v : ℝ) ^ p) ^ (1 / p) :=
          Real.mul_rpow hC.le (Real.rpow_nonneg (Nat.cast_nonneg _) p)
      _ = (L : ℝ) * (G.dist u v : ℝ) := by
          rw [← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
          rfl
  · rw [hnorm_eq u v]
    calc ρ (G.dist u v : ℝ) = (ρ (G.dist u v : ℝ) ^ p) ^ (1 / p) := by
          rw [← Real.rpow_mul (hρ0 _ (Nat.cast_nonneg _)), mul_one_div_cancel hp_pos.ne',
            Real.rpow_one]
      _ ≤ k u v ^ (1 / p) := Real.rpow_le_rpow
          (Real.rpow_nonneg (hρ0 _ (Nat.cast_nonneg _)) p) (hk_bd u v).1 (by positivity)

/-- Exponent lower bound in the $L^p$-extension ($p \ge 1$): stretched-exponential percolation
bounds with $\rho(t) = t^\alpha$ ($\alpha \in [0, 1]$, guarded off-diagonal $u \ne v$ for the
upper bound) yield $\alpha \le \alpha_p^*(G)$. -/
theorem rem_Lp_exponent_ge {V : Type u} (G : SimpleGraph V) [G.LocallyFinite] (hG : G.Connected)
    {p α : ℝ} (hp : 1 ≤ p) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hPerc : ∃ C : ℝ, 0 < C ∧ ∀ q : ℝ, q < 1 →
      ∃ (P : Measure (G.edgeSet → Bool)) (_ : IsProbabilityMeasure P) (β γ : ℝ),
        0 < β ∧ 0 < γ ∧ β / γ ≤ C ∧ HasMarginalsGt G P q ∧
        ∀ u v : V, Real.exp (-β * (G.dist u v : ℝ) ^ p) ≤ twoPointFun G P u v ∧
          (u ≠ v → twoPointFun G P u v ≤ Real.exp (-γ * (G.dist u v : ℝ) ^ (α * p)))) :
    let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
    α ≤ graphLpCompressionExp (ENNReal.ofReal p) G hG ∧
      α ≤ @Metric.lpCompressionExponent (ENNReal.ofReal p) _ V
        hG.metricSpace.toPseudoMetricSpace := by
  intro _
  let _ : PseudoMetricSpace V := hG.metricSpace.toPseudoMetricSpace
  rcases hα0.eq_or_lt with rfl | hα_pos
  · have hmem := graphLpCompressionExp_mem_Icc (ENNReal.ofReal_ne_top (r := p)) G hG
    exact ⟨hmem.1,
      hmem.1.trans_eq (graphLpCompressionExp_eq_lpCompressionExponent ENNReal.ofReal_ne_top G hG)⟩
  · obtain ⟨C, hC, hPerc'⟩ := hPerc
    obtain ⟨-, Y, _, ν, L, f, hLip, hlow⟩ := rem_Lp_compression_of_percolation G hG hp
      (fun x hx ↦ Real.rpow_nonneg hx α) (fun x hx ↦ Real.rpow_eq_zero hx hα_pos.ne') hC
      fun q hq ↦ by
        obtain ⟨P, hProb, β, γ, hβ, hγ, hrat, hMarg, hTPF⟩ := hPerc' q hq
        refine ⟨P, hProb, β, γ, hβ, hγ, hrat, hMarg, fun u v ↦ ⟨(hTPF u v).1, ?_⟩⟩
        by_cases huv : u = v
        · subst huv
          simp [Real.zero_rpow hα_pos.ne', Real.zero_rpow (zero_lt_one.trans_le hp).ne']
        · simpa only [← Real.rpow_mul (Nat.cast_nonneg _)] using (hTPF u v).2 huv
    have hExp : HasLpCompressionExp (ENNReal.ofReal p) V α :=
      HasLpCompressionExp.of_lp ⟨hα_pos.le, hα1⟩ ν (c := 1) one_pos hLip fun u v _ ↦ by
        simpa only [one_mul, hG.metricSpace_dist_eq] using hlow u v
    have hle : α ≤ graphLpCompressionExp (ENNReal.ofReal p) G hG := le_graphLpCompressionExp hG hExp
    exact ⟨hle,
      hle.trans_eq (graphLpCompressionExp_eq_lpCompressionExponent ENNReal.ofReal_ne_top G hG)⟩

/-- General-$\rho$ converse $L^p$-extension for $p \in (1, 2]$ on nontrivial graphs: an
$L$-Lipschitz map $f : V \to L^p(\nu)$ satisfying $c \, \rho(d_G(u, v)) \le \|f(u) - f(v)\|$
($\rho : \mathbb{R} \to \mathbb{R}$ with $\rho \ge 0$ on $[0, \infty)$ and $\{\rho = 0\} = \{0\}$)
yields FKG bond percolations for every $q < 1$ with $\beta / \gamma \le (L / c)^{p / 2}$ and
two-point decay $\exp(-\beta d_G^p) \le \tau \le \exp(-\gamma \rho(d_G)^{p / 2})$. -/
theorem rem_Lp_percolation_of_compression_fun {V : Type u} {Y : Type w} [MeasurableSpace Y]
    (G : SimpleGraph V) [G.LocallyFinite] (hG : G.Connected) [Nontrivial V] {p : ℝ}
    (hp1 : 1 < p) (hp2 : p ≤ 2) (ν : Measure Y) {ρ : ℝ → ℝ} (hρ0 : ∀ x ≥ 0, 0 ≤ ρ x)
    (hρz : ∀ x ≥ 0, ρ x = 0 ↔ x = 0) {L : ℝ≥0} {c : ℝ}
    {f : V → Lp ℝ (ENNReal.ofReal p) ν} :
    let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp1.le⟩
    0 < c →
    @LipschitzWith V (Lp ℝ (ENNReal.ofReal p) ν) hG.metricSpace.toPseudoEMetricSpace _ L f →
    (∀ u v : V, c * ρ (G.dist u v : ℝ) ≤ ‖f u - f v‖) →
    ∀ q : ℝ, q < 1 →
      ∃ (P : Measure (G.edgeSet → Bool)) (_ : IsProbabilityMeasure P) (β γ : ℝ),
        0 < β ∧ 0 < γ ∧ β / γ ≤ ((L : ℝ) / c) ^ (p / 2) ∧ HasMarginalsGt G P q ∧
        SatisfiesFKG G P ∧
        ∀ u v : V, Real.exp (-β * (G.dist u v : ℝ) ^ p) ≤ twoPointFun G P u v ∧
          twoPointFun G P u v ≤ Real.exp (-γ * Real.sqrt (ρ (G.dist u v : ℝ) ^ p)) := by
  intro _ hc hLip hlow q hq
  let ρ' : ℝ≥0∞ → ℝ≥0∞ := fun x ↦ if x = ⊤ then 1 else ENNReal.ofReal (ρ x.toReal)
  have hρ' : {x : ℝ≥0∞ | ρ' x = 0} = {0} := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, ρ']
    by_cases hx : x = ⊤
    · simp [hx]
    · simp only [hx, ↓reduceIte, ENNReal.ofReal_eq_zero]
      exact ⟨fun hle ↦ ((ENNReal.toReal_eq_zero_iff x).mp ((hρz _ ENNReal.toReal_nonneg).mp
        (le_antisymm hle (hρ0 _ ENNReal.toReal_nonneg)))).resolve_right hx,
        by rintro rfl; simp [(hρz 0 le_rfl).mpr rfl]⟩
  have hL : 0 < (L : ℝ) := lipschitz_pos_of_nontrivial G hG hρ' hc hLip fun u v ↦ by
    rw [dist_eq_norm, show ρ' (G.dist u v : ℝ≥0∞) = ENNReal.ofReal (ρ (G.dist u v : ℝ)) from by
      simp [ρ', ENNReal.natCast_ne_top], ← ENNReal.ofReal_mul hc.le]
    exact ENNReal.ofReal_le_ofReal (hlow u v)
  let _ : MetricSpace V := hG.metricSpace
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hsqrt_eq : ∀ u v : V, Real.sqrt (‖f u - f v‖ ^ p) = ‖f u - f v‖ ^ (p / 2) := fun u v ↦ by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (norm_nonneg _), mul_one_div]
  let δ : ℝ := (L : ℝ) ^ (p / 2)
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos hL (p / 2)
  have hδ_adj : ∀ x y : V, G.Adj x y → Real.sqrt (‖f x - f y‖ ^ p) ≤ δ := fun x y hadj ↦ by
    rw [hsqrt_eq x y]
    have hnorm : ‖f x - f y‖ ≤ (L : ℝ) := by
      have hd : dist x y = 1 := by
        rw [hG.metricSpace_dist_eq, adj_dist_eq_one hG hadj, Nat.cast_one]
      simpa only [dist_eq_norm, hd, mul_one] using hLip.dist_le_mul x y
    exact Real.rpow_le_rpow (norm_nonneg _) hnorm (by positivity)
  obtain ⟨t, ht_pos, ht_marg⟩ := exists_pos_time_for_marginal hq hδ_pos
  obtain ⟨P, hProb, hFKG, hMargEq, hTPF, hδ_low⟩ :=
    prop_GeneralConstruction_of_pos G hG (isCondNegDefKernel_lp_norm_rpow ν hp1 hp2 f) ht_pos
  refine ⟨P, hProb, t * δ, t * c ^ (p / 2), mul_pos ht_pos hδ_pos,
    mul_pos ht_pos (Real.rpow_pos_of_pos hc (p / 2)),
    by rw [mul_div_mul_left _ _ ht_pos.ne', Real.div_rpow hL.le hc.le],
    hasMarginalsGt_iff.mpr fun e ↦ ?_, hFKG, fun u v ↦ ⟨?_, ?_⟩⟩
  · rcases e with ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ u v => rw [hMargEq u v hs]; exact ht_marg _ (hδ_adj u v (G.mem_edgeSet.mp hs))
  · have hmul := mul_le_mul_of_nonneg_left (real_le_rpow_of_nat (n := G.dist u v) hp1.le)
      (mul_nonneg ht_pos.le hδ_pos.le)
    exact (Real.exp_le_exp.mpr (by linarith)).trans (hδ_low hδ_pos.le hδ_adj u v)
  · have hρp_nonneg : 0 ≤ ρ (G.dist u v : ℝ) ^ p :=
      Real.rpow_nonneg (hρ0 _ (Nat.cast_nonneg _)) p
    have hsqrt_ge : c ^ (p / 2) * Real.sqrt (ρ (G.dist u v : ℝ) ^ p) ≤
        Real.sqrt (‖f u - f v‖ ^ p) := by
      rw [hsqrt_eq u v, Real.sqrt_eq_rpow, ← Real.rpow_mul (hρ0 _ (Nat.cast_nonneg _)),
        mul_one_div, ← Real.mul_rpow hc.le (hρ0 _ (Nat.cast_nonneg _))]
      exact Real.rpow_le_rpow (mul_nonneg hc.le (hρ0 _ (Nat.cast_nonneg _)))
        (hlow u v) (by positivity)
    exact (hTPF u v).2.trans (Real.exp_le_exp.mpr
      (by linarith [mul_le_mul_of_nonneg_left hsqrt_ge ht_pos.le]))

/-- Converse $L^p$-extension for $p \in (1, 2]$ and power compression $\rho(t) = t^\alpha$
($\alpha \in [0, 1]$) on nontrivial graphs: an $L$-Lipschitz map $f : V \to L^p(\nu)$ with
$c \, d_G(u, v)^\alpha \le \|f(u) - f(v)\|$ for $u \ne v$ yields FKG bond percolations for every
$q < 1$ with $\beta / \gamma \le (L / c)^{p / 2}$ and off-diagonal decay exponent
$(\alpha / 2) p$. -/
theorem rem_Lp_percolation_of_compression {V : Type u} {Y : Type w} [MeasurableSpace Y]
    (G : SimpleGraph V) [G.LocallyFinite] (hG : G.Connected) [Nontrivial V] {p : ℝ}
    (hp1 : 1 < p) (hp2 : p ≤ 2) (ν : Measure Y) {L : ℝ≥0} {c α : ℝ}
    {f : V → Lp ℝ (ENNReal.ofReal p) ν} :
    let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp1.le⟩
    0 < c → 0 ≤ α →
    @LipschitzWith V (Lp ℝ (ENNReal.ofReal p) ν) hG.metricSpace.toPseudoEMetricSpace _ L f →
    (∀ u v : V, u ≠ v → c * (G.dist u v : ℝ) ^ α ≤ ‖f u - f v‖) →
    ∀ q : ℝ, q < 1 →
      ∃ (P : Measure (G.edgeSet → Bool)) (_ : IsProbabilityMeasure P) (β γ : ℝ),
        0 < β ∧ 0 < γ ∧ β / γ ≤ ((L : ℝ) / c) ^ (p / 2) ∧ HasMarginalsGt G P q ∧
        SatisfiesFKG G P ∧
        ∀ u v : V, Real.exp (-β * (G.dist u v : ℝ) ^ p) ≤ twoPointFun G P u v ∧
          (u ≠ v → twoPointFun G P u v ≤ Real.exp (-γ * (G.dist u v : ℝ) ^ ((α / 2) * p))) := by
  intro _ hc hα hLip hlow q hq
  let ρ : ℝ → ℝ := fun t ↦ if t = 0 then 0 else t ^ α
  have hρ0 : ∀ x ≥ 0, 0 ≤ ρ x := fun x hx ↦ by
    dsimp only [ρ]; split_ifs with h0
    · exact le_rfl
    · exact Real.rpow_nonneg hx α
  have hρz : ∀ x ≥ 0, ρ x = 0 ↔ x = 0 := fun x hx ↦ by
    dsimp only [ρ]; split_ifs with h0
    · simp [h0]
    · exact ⟨fun h ↦ absurd h (Real.rpow_pos_of_pos (lt_of_le_of_ne hx (Ne.symm h0)) α).ne',
        fun h ↦ absurd h h0⟩
  have hlow' : ∀ u v : V, c * ρ (G.dist u v : ℝ) ≤ ‖f u - f v‖ := fun u v ↦ by
    by_cases huv : u = v
    · subst huv; simp [ρ]
    · have hd0 : (G.dist u v : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr fun h0 ↦ huv (hG.dist_eq_zero_iff.mp h0)
      simpa only [ρ, hd0, ↓reduceIte] using hlow u v huv
  obtain ⟨P, hProb, β, γ, hβ, hγ, hrat, hMarg, hFKG, hTPF⟩ :=
    rem_Lp_percolation_of_compression_fun G hG hp1 hp2 ν hρ0 hρz hc hLip hlow' q hq
  refine ⟨P, hProb, β, γ, hβ, hγ, hrat, hMarg, hFKG, fun u v ↦ ⟨(hTPF u v).1, fun huv ↦ ?_⟩⟩
  have hd0 : (G.dist u v : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr fun h0 ↦ huv (hG.dist_eq_zero_iff.mp h0)
  have hsq : Real.sqrt (ρ (G.dist u v : ℝ) ^ p) = (G.dist u v : ℝ) ^ ((α / 2) * p) := by
    have hp0 : 0 < p := zero_lt_one.trans hp1
    simp only [ρ, hd0, ↓reduceIte, Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg _)]
    congr 1; ring
  simpa only [hsq] using (hTPF u v).2

end LpCompressionRemarks

/-! ### 4. Genuine Domain Non-Vacuity Witnesses (Trees and `Multiplicative ℤ`) -/

section DomainWitnesses

/-- Every locally finite simplicial tree has $L^1$-compression exponent equal to $1$, achieves
`HasStretchedExpPercolation` at every $\alpha \in [0, 1]$, and admits FKG stretched-exponential
percolations for all $p < 1$ and $\alpha \in [0, 1]$. -/
theorem isTree_stretchedExp_fkg_witness {V : Type u} (T : SimpleGraph V) [T.LocallyFinite]
    (hT : T.IsTree) :
    graphL1CompressionExp T hT.connected = 1 ∧
      sSup {α : ℝ | HasStretchedExpPercolation T α} = 1 ∧
      ∀ α ∈ Set.Icc (0 : ℝ) 1, HasStretchedExpPercolation T α ∧
        ∃ C : ℝ, 0 < C ∧ ∀ p : ℝ, p < 1 →
          ∃ (P : Measure (T.edgeSet → Bool)) (_ : IsProbabilityMeasure P) (β γ : ℝ),
            0 < β ∧ 0 < γ ∧ β / γ ≤ C ∧ HasMarginalsGt T P p ∧ SatisfiesFKG T P ∧
            ∀ u v : V, u ≠ v →
              Real.exp (-β * (T.dist u v : ℝ)) ≤ twoPointFun T P u v ∧
              twoPointFun T P u v ≤ Real.exp (-γ * (T.dist u v : ℝ) ^ α) := by
  have h1 : graphL1CompressionExp T hT.connected = 1 := graphL1CompressionExp_eq_one_of_isTree hT
  refine ⟨h1, (theorem_L1NE T hT.connected).symm.trans h1, fun α hα ↦ ?_⟩
  have hExp : @HasLpCompressionExp 1 _ V hT.connected.metricSpace.toPseudoMetricSpace α :=
    hasLpCompressionExp_one_of_isTree hT hα
  refine ⟨(hasLpCompressionExp_one_iff_hasStretchedExpPercolation T hT.connected α).mp hExp, ?_⟩
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · refine ⟨(1 : ℝ), one_pos, fun p _ ↦
      ⟨T.bondMeasure (0 : unitInterval), inferInstance, 1, 1, one_pos, one_pos,
        (div_self one_ne_zero).le,
        hasMarginalsGt_iff.mpr fun e ↦ False.elim <| by
          rcases e with ⟨s, hs⟩
          induction s using Sym2.ind with
          | _ u v => exact (T.ne_of_adj (T.mem_edgeSet.mp hs)) (Subsingleton.elim u v),
        satisfiesFKG_bondMeasure T _, fun u v huv ↦ False.elim (huv (Subsingleton.elim u v))⟩⟩
  · obtain ⟨_, Y, _, ν, L, c, f, hc, hLip, hlow⟩ :=
      (@hasLpCompressionExp_iff 1 _ V hT.connected.metricSpace.toPseudoMetricSpace α).mp hExp
    let ρ_α : ℝ≥0∞ → ℝ≥0∞ :=
      fun x ↦ if x = 0 then 0 else if x = ⊤ then ⊤ else ENNReal.ofReal (x.toReal ^ α)
    have hρ_α : {x : ℝ≥0∞ | ρ_α x = 0} = {0} := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, ρ_α]
      by_cases hx0 : x = 0
      · simp [hx0]
      · by_cases hx_top : x = ⊤
        · simp [hx_top]
        · simp [hx0, hx_top, (Real.rpow_pos_of_pos (ENNReal.toReal_pos hx0 hx_top) α).not_ge]
    have hρ_val : ∀ {u v : V}, u ≠ v →
        ρ_α (T.dist u v : ℝ≥0∞) = ENNReal.ofReal ((T.dist u v : ℝ) ^ α) := fun {u v} huv ↦ by
      have hd_ne : T.dist u v ≠ 0 := fun h0 ↦ huv (hT.connected.dist_eq_zero_iff.mp h0)
      simp [ρ_α, Nat.cast_ne_zero.mpr hd_ne, ENNReal.natCast_ne_top]
    have hlow' : ∀ u v : V,
        ENNReal.ofReal c * ρ_α (T.dist u v : ℝ≥0∞) ≤ ENNReal.ofReal ‖f u - f v‖ := fun u v ↦ by
      by_cases huv : u = v
      · subst huv; simp [ρ_α]
      · rw [hρ_val huv, ← ENNReal.ofReal_mul hc.le]
        exact ENNReal.ofReal_le_ofReal
          (by simpa only [hT.connected.metricSpace_dist_eq] using hlow u v huv)
    have hL : 0 < (L : ℝ) := lipschitz_pos_of_nontrivial T hT.connected hρ_α hc hLip fun u v ↦ by
      simpa only [dist_eq_norm] using hlow' u v
    refine ⟨(L : ℝ) / c, div_pos hL hc, fun p hp ↦ ?_⟩
    obtain ⟨P, hProb, β, γ, hβ, hγ, hrat, hMarg, hFKG, hTPF⟩ :=
      rem_L1_Lipschitz_forward T hT.connected hρ_α hc hLip hlow' p hp
    refine ⟨P, hProb, β, γ, hβ, hγ, hrat, hMarg, hFKG, fun u v huv ↦ ⟨(hTPF u v).1, ?_⟩⟩
    refine (hTPF u v).2.trans_eq ?_
    rw [hρ_val huv, expNeg_ofReal_mul hγ.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)]

/-- The Cayley graph `SimpleGraph.mulCayley Group.intSymmGenSet` of `Multiplicative ℤ` is a
locally finite simplicial tree. -/
theorem isTree_mulCayley_intSymmGenSet :
    (SimpleGraph.mulCayley Group.intSymmGenSet).IsTree := by
  let G := SimpleGraph.mulCayley Group.intSymmGenSet
  have hS : IsCayleyGenSet Group.intSymmGenSet :=
    IsCayleyGenSet.of_isFiniteSymmGenSet Group.isFiniteSymmGenSet_intSymmGenSet
  refine ⟨hS.connected_mulCayley, fun u w hw ↦ ?_⟩
  have hstep : ∀ x y : Multiplicative ℤ, G.Adj x y →
      Multiplicative.toAdd y = Multiplicative.toAdd x + 1 ∨
      Multiplicative.toAdd y = Multiplicative.toAdd x - 1 := fun x y hadj ↦ by
    rcases (SimpleGraph.mulCayley_adj Group.intSymmGenSet x y).mp hadj with ⟨hne, h₁ | h₂⟩
    · rcases Group.mem_intSymmGenSet_iff.mp h₁ with h | h | h
      · have := congrArg Multiplicative.toAdd h
        simp only [toAdd_mul, toAdd_inv, toAdd_ofAdd] at this; omega
      · have := congrArg Multiplicative.toAdd h
        simp only [toAdd_mul, toAdd_inv, toAdd_ofAdd] at this; omega
      · exact absurd (inv_mul_eq_one.mp h) hne
    · rcases Group.mem_intSymmGenSet_iff.mp h₂ with h | h | h
      · have := congrArg Multiplicative.toAdd h
        simp only [toAdd_mul, toAdd_inv, toAdd_ofAdd] at this; omega
      · have := congrArg Multiplicative.toAdd h
        simp only [toAdd_mul, toAdd_inv, toAdd_ofAdd] at this; omega
      · exact absurd (inv_mul_eq_one.mp h).symm hne
  obtain ⟨v, hv_mem, hv_max⟩ := w.support.toFinset.exists_max_image Multiplicative.toAdd
    ⟨u, List.mem_toFinset.mpr w.start_mem_support⟩
  have hv_sup : v ∈ w.support := List.mem_toFinset.mp hv_mem
  let c : G.Walk v v := w.rotate v hv_sup
  have hc : c.IsCycle := (SimpleGraph.Walk.isCycle_rotate hv_sup).mpr hw
  have hc_len : 3 ≤ c.length := (SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mp hc).2
  obtain ⟨x, hx_adj, q, hceq⟩ := SimpleGraph.Walk.not_nil_iff.mp hc.not_nil
  have hq_len : 2 ≤ q.length := by
    have h := congrArg SimpleGraph.Walk.length hceq
    rw [SimpleGraph.Walk.length_cons] at h; omega
  have hqrev_not_nil : ¬q.reverse.Nil := by
    rw [SimpleGraph.Walk.not_nil_iff_lt_length, SimpleGraph.Walk.length_reverse]
    omega
  obtain ⟨z, hz_adj, r, hqrev⟩ := SimpleGraph.Walk.not_nil_iff.mp hqrev_not_nil
  have hne_xz : x ≠ z := by
    intro hxz
    have hz_mem : s(v, z) ∈ q.edges := by
      rw [← List.mem_reverse, ← SimpleGraph.Walk.edges_reverse, hqrev]
      simp
    have hnodup : (s(v, x) :: q.edges).Nodup := by
      have h := hc.isTrail.edges_nodup; rwa [hceq] at h
    exact (List.nodup_cons.mp hnodup).1 (hxz ▸ hz_mem)
  have hx_sup : x ∈ w.support := by
    rw [← SimpleGraph.Walk.mem_support_rotate_iff w v hv_sup]
    change x ∈ c.support
    rw [hceq]
    simp
  have hz_sup : z ∈ w.support := by
    rw [← SimpleGraph.Walk.mem_support_rotate_iff w v hv_sup]
    change z ∈ c.support
    rw [hceq]
    right
    have hz' : z ∈ q.reverse.support := by rw [hqrev]; simp
    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz'
    exact hz'
  have hx_le := hv_max x (List.mem_toFinset.mpr hx_sup)
  have hz_le := hv_max z (List.mem_toFinset.mpr hz_sup)
  rcases hstep v x hx_adj with hx1 | hx1 <;> rcases hstep v z hz_adj with hz1 | hz1
  · omega
  · omega
  · omega
  · exact hne_xz (Multiplicative.toAdd.injective (by omega))

/-- Genuine domain non-vacuity witness on `Multiplicative ℤ`: instantiates `theorem_L1NE`,
`cor_L1NE_groups`, and `rem_L1_Lipschitz_forward` on `Group.intSymmGenSet` to show
$\alpha_1^*(\mathbb{Z}) = 1$ and that for every $\alpha \in [0, 1]$ and $p < 1$, FKG
stretched-exponential bond percolations exist on the standard Cayley graph of
`Multiplicative ℤ`. -/
theorem multiplicativeInt_compression_and_percolation_witness :
    let hS := IsCayleyGenSet.of_isFiniteSymmGenSet Group.isFiniteSymmGenSet_intSymmGenSet
    graphL1CompressionExp (SimpleGraph.mulCayley Group.intSymmGenSet)
        hS.connected_mulCayley = 1 ∧
      groupL1CompressionExp (Multiplicative ℤ) = 1 ∧
      sSup {α : ℝ | HasStretchedExpPercolation (SimpleGraph.mulCayley Group.intSymmGenSet) α} =
        1 ∧
      ∀ α ∈ Set.Icc (0 : ℝ) 1, ∃ C : ℝ, 0 < C ∧ ∀ p : ℝ, p < 1 →
        ∃ (P : Measure ((SimpleGraph.mulCayley Group.intSymmGenSet).edgeSet → Bool))
          (_ : IsProbabilityMeasure P) (β γ : ℝ),
          0 < β ∧ 0 < γ ∧ β / γ ≤ C ∧
          HasMarginalsGt (SimpleGraph.mulCayley Group.intSymmGenSet) P p ∧
          SatisfiesFKG (SimpleGraph.mulCayley Group.intSymmGenSet) P ∧
          ∀ u v : Multiplicative ℤ, u ≠ v →
            Real.exp (-β * ((SimpleGraph.mulCayley Group.intSymmGenSet).dist u v : ℝ)) ≤
              twoPointFun (SimpleGraph.mulCayley Group.intSymmGenSet) P u v ∧
            twoPointFun (SimpleGraph.mulCayley Group.intSymmGenSet) P u v ≤
              Real.exp (-γ * ((SimpleGraph.mulCayley Group.intSymmGenSet).dist u v : ℝ) ^ α) := by
  let hS := IsCayleyGenSet.of_isFiniteSymmGenSet Group.isFiniteSymmGenSet_intSymmGenSet
  let _ : (SimpleGraph.mulCayley Group.intSymmGenSet).LocallyFinite := hS.locallyFinite_mulCayley
  obtain ⟨hgraph, hsup, hper⟩ :=
    isTree_stretchedExp_fkg_witness (SimpleGraph.mulCayley Group.intSymmGenSet)
      isTree_mulCayley_intSymmGenSet
  exact ⟨hgraph, (cor_L1NE_groups Group.intSymmGenSet hS).trans hsup,
    hsup, fun α hα ↦ (hper α hα).2⟩

private lemma int_abs_sub_le_walk_length_intSymm :
    ∀ {x y : Multiplicative ℤ} (w : (SimpleGraph.mulCayley Group.intSymmGenSet).Walk x y),
      (Multiplicative.toAdd y - Multiplicative.toAdd x).natAbs ≤ w.length
  | _, _, .nil => by simp
  | x, y, .cons (v := z) hadj w => by
    have hstep : (Multiplicative.toAdd z - Multiplicative.toAdd x).natAbs = 1 := by
      rcases (SimpleGraph.mulCayley_adj Group.intSymmGenSet x z).mp hadj with ⟨hne, h₁ | h₂⟩
      · rcases Group.mem_intSymmGenSet_iff.mp h₁ with h | h | h
        · have := congrArg Multiplicative.toAdd h
          simp only [toAdd_mul, toAdd_inv, toAdd_ofAdd] at this; omega
        · have := congrArg Multiplicative.toAdd h
          simp only [toAdd_mul, toAdd_inv, toAdd_ofAdd] at this; omega
        · exact absurd (inv_mul_eq_one.mp h) hne
      · rcases Group.mem_intSymmGenSet_iff.mp h₂ with h | h | h
        · have := congrArg Multiplicative.toAdd h
          simp only [toAdd_mul, toAdd_inv, toAdd_ofAdd] at this; omega
        · have := congrArg Multiplicative.toAdd h
          simp only [toAdd_mul, toAdd_inv, toAdd_ofAdd] at this; omega
        · exact absurd (inv_mul_eq_one.mp h).symm hne
    have hih := int_abs_sub_le_walk_length_intSymm w
    rw [SimpleGraph.Walk.length_cons]
    omega

private lemma exists_walk_intSymm_le_natAbs :
    ∀ (k : ℕ) {x y : Multiplicative ℤ},
      (Multiplicative.toAdd y - Multiplicative.toAdd x).natAbs = k →
        ∃ w : (SimpleGraph.mulCayley Group.intSymmGenSet).Walk x y, w.length ≤ k
  | 0, x, y, hk => by
    have hxy : x = y := Multiplicative.toAdd.injective
      (sub_eq_zero.mp (Int.natAbs_eq_zero.mp hk)).symm
    subst hxy; exact ⟨.nil, le_rfl⟩
  | k + 1, x, y, hk => by
    let s : ℤ := if 0 ≤ Multiplicative.toAdd y - Multiplicative.toAdd x then 1 else -1
    let z : Multiplicative ℤ := x * Multiplicative.ofAdd s
    have hs_mem : Multiplicative.ofAdd s ∈ Group.intSymmGenSet := by
      dsimp [s]; split_ifs <;> simp
    have hxz_ne : x ≠ z := by
      intro hEq
      have hs0 : s = 0 := by
        have := congrArg Multiplicative.toAdd hEq
        simp only [z, toAdd_mul, toAdd_ofAdd] at this; omega
      dsimp [s] at hs0; split_ifs at hs0; omega
    have hadj : (SimpleGraph.mulCayley Group.intSymmGenSet).Adj x z :=
      (SimpleGraph.mulCayley_adj Group.intSymmGenSet x z).mpr ⟨hxz_ne, Or.inl (by simp [z, hs_mem])⟩
    have hrem : (Multiplicative.toAdd y - Multiplicative.toAdd z).natAbs = k := by
      have hto : Multiplicative.toAdd z = Multiplicative.toAdd x + s := by simp [z]
      rw [hto]; dsimp [s]; split_ifs <;> omega
    obtain ⟨w, hw⟩ := exists_walk_intSymm_le_natAbs k hrem
    refine ⟨.cons hadj w, ?_⟩
    rw [SimpleGraph.Walk.length_cons]
    exact Nat.add_le_add_right hw 1

/-- Joint non-vacuity witness for `rem_Lp_percolation_of_compression`, `rem_Lp_exponent_ge`, and
`rem_Lp_compression_of_percolation` on `Multiplicative ℤ` at $p = 2$: instantiates both
$\alpha = 0$ and $\alpha = 1$ with an explicit $1$-Lipschitz isometric embedding into
$L^2(\delta_{()})$, constructs FKG bond percolations for every $q < 1$ with two-point decay
exponent $(1 / 2) \cdot 2 = 1$, and recovers $\alpha_2^* \ge 1 / 2$ plus a measure definite
kernel $d_G \le k \le d_G^2$. -/
theorem multiplicativeInt_rem_Lp_witness :
    let hS := IsCayleyGenSet.of_isFiniteSymmGenSet Group.isFiniteSymmGenSet_intSymmGenSet
    let G := SimpleGraph.mulCayley Group.intSymmGenSet
    let _ : G.LocallyFinite := hS.locallyFinite_mulCayley
    let _ : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩
    (0 : ℝ) ≤ graphLpCompressionExp (ENNReal.ofReal (2 : ℝ)) G hS.connected_mulCayley ∧
      (∀ q : ℝ, q < 1 →
        ∃ (P : Measure (G.edgeSet → Bool)) (_ : IsProbabilityMeasure P) (β γ : ℝ),
          0 < β ∧ 0 < γ ∧ β / γ ≤ 1 ∧ HasMarginalsGt G P q ∧ SatisfiesFKG G P ∧
          ∀ u v : Multiplicative ℤ, Real.exp (-β * (G.dist u v : ℝ) ^ (2 : ℝ)) ≤
              twoPointFun G P u v ∧
            (u ≠ v → twoPointFun G P u v ≤ Real.exp (-γ * (G.dist u v : ℝ) ^ (0 : ℝ)))) ∧
      (((1 : ℝ) / 2) ≤ graphLpCompressionExp (ENNReal.ofReal (2 : ℝ)) G hS.connected_mulCayley ∧
        ∃ k : Multiplicative ℤ → Multiplicative ℤ → ℝ, IsMeasureDefiniteKernel k ∧
          ∀ u v : Multiplicative ℤ, (G.dist u v : ℝ) ≤ k u v ∧
            k u v ≤ (G.dist u v : ℝ) ^ (2 : ℝ)) := by
  let hS := IsCayleyGenSet.of_isFiniteSymmGenSet Group.isFiniteSymmGenSet_intSymmGenSet
  let G := SimpleGraph.mulCayley Group.intSymmGenSet
  let _ : G.LocallyFinite := hS.locallyFinite_mulCayley
  let _ : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩
  let ν : Measure Unit := Measure.dirac ()
  let e₀ : Lp ℝ (ENNReal.ofReal (2 : ℝ)) ν :=
    indicatorConstLp (ENNReal.ofReal (2 : ℝ)) MeasurableSet.univ (by simp) (1 : ℝ)
  let f : Multiplicative ℤ → Lp ℝ (ENNReal.ofReal (2 : ℝ)) ν :=
    fun x ↦ ((Multiplicative.toAdd x : ℤ) : ℝ) • e₀
  have he_norm : ‖e₀‖ = 1 := by
    dsimp only [e₀]
    rw [norm_indicatorConstLp (by norm_num) ENNReal.ofReal_ne_top]
    simp [ν]
  have hnorm_eq : ∀ u v : Multiplicative ℤ,
      ‖f u - f v‖ = |((Multiplicative.toAdd u : ℤ) : ℝ) - ((Multiplicative.toAdd v : ℤ) : ℝ)| := by
    intro u v
    have hdiff : f u - f v =
        (((Multiplicative.toAdd u : ℤ) : ℝ) - ((Multiplicative.toAdd v : ℤ) : ℝ)) • e₀ := by
      dsimp only [f]; rw [sub_smul]
    rw [hdiff, norm_smul, Real.norm_eq_abs, he_norm, mul_one]
  have hdist_nat : ∀ u v : Multiplicative ℤ,
      G.dist u v = (Multiplicative.toAdd v - Multiplicative.toAdd u).natAbs := fun u v ↦ by
    obtain ⟨w_geo, hw_geo⟩ := (hS.connected_mulCayley u v).exists_walk_length_eq_dist
    obtain ⟨w_up, hw_up⟩ := exists_walk_intSymm_le_natAbs _ rfl (x := u) (y := v)
    exact le_antisymm ((SimpleGraph.dist_le w_up).trans hw_up)
      (hw_geo ▸ int_abs_sub_le_walk_length_intSymm w_geo)
  have hdist_eq : ∀ u v : Multiplicative ℤ,
      |((Multiplicative.toAdd u : ℤ) : ℝ) - ((Multiplicative.toAdd v : ℤ) : ℝ)| =
        (G.dist u v : ℝ) := fun u v ↦ by
    rw [hdist_nat u v, Nat.cast_natAbs, Int.cast_abs]; push_cast; exact abs_sub_comm _ _
  have hLip : @LipschitzWith (Multiplicative ℤ) (Lp ℝ (ENNReal.ofReal (2 : ℝ)) ν)
      hS.connected_mulCayley.metricSpace.toPseudoEMetricSpace _ (1 : ℝ≥0) f := by
    refine @LipschitzWith.of_dist_le_mul (Multiplicative ℤ) (Lp ℝ (ENNReal.ofReal (2 : ℝ)) ν)
      hS.connected_mulCayley.metricSpace.toPseudoMetricSpace _ (1 : ℝ≥0) f fun u v ↦ ?_
    rw [dist_eq_norm, hnorm_eq, hdist_eq, hS.connected_mulCayley.metricSpace_dist_eq]
    change (G.dist u v : ℝ) ≤ (1 : ℝ) * (G.dist u v : ℝ)
    rw [one_mul]
  have hlow0 : ∀ u v : Multiplicative ℤ, u ≠ v →
      1 * (G.dist u v : ℝ) ^ (0 : ℝ) ≤ ‖f u - f v‖ := fun u v huv ↦ by
    have hd_pos : 1 ≤ G.dist u v := Nat.pos_of_ne_zero fun h0 ↦
      huv (hS.connected_mulCayley.dist_eq_zero_iff.mp h0)
    have hd1 : (1 : ℝ) ≤ (G.dist u v : ℝ) := by exact_mod_cast hd_pos
    rw [hnorm_eq, hdist_eq, Real.rpow_zero, mul_one]; exact hd1
  have hlow1 : ∀ u v : Multiplicative ℤ, u ≠ v →
      1 * (G.dist u v : ℝ) ^ (1 : ℝ) ≤ ‖f u - f v‖ := fun u v _ ↦ by
    rw [hnorm_eq, hdist_eq, Real.rpow_one, one_mul]
  have hPerc0 : ∀ q : ℝ, q < 1 →
      ∃ (P : Measure (G.edgeSet → Bool)) (_ : IsProbabilityMeasure P) (β γ : ℝ),
        0 < β ∧ 0 < γ ∧ β / γ ≤ 1 ∧ HasMarginalsGt G P q ∧ SatisfiesFKG G P ∧
        ∀ u v : Multiplicative ℤ, Real.exp (-β * (G.dist u v : ℝ) ^ (2 : ℝ)) ≤
            twoPointFun G P u v ∧
          (u ≠ v → twoPointFun G P u v ≤ Real.exp (-γ * (G.dist u v : ℝ) ^ (0 : ℝ))) :=
    fun q hq ↦ by
      obtain ⟨P, hProb, β, γ, hβ, hγ, hrat, hMarg, hFKG, hTPF⟩ :=
        rem_Lp_percolation_of_compression G hS.connected_mulCayley (by norm_num : (1 : ℝ) < 2)
          (le_rfl : (2 : ℝ) ≤ 2) ν one_pos le_rfl hLip hlow0 q hq
      exact ⟨P, hProb, β, γ, hβ, hγ, by simpa using hrat, hMarg, hFKG, fun u v ↦
        ⟨(hTPF u v).1, fun huv ↦ by simpa using (hTPF u v).2 huv⟩⟩
  have hPerc1 : ∀ q : ℝ, q < 1 →
      ∃ (P : Measure (G.edgeSet → Bool)) (_ : IsProbabilityMeasure P) (β γ : ℝ),
        0 < β ∧ 0 < γ ∧ β / γ ≤ 1 ∧ HasMarginalsGt G P q ∧
        ∀ u v : Multiplicative ℤ, Real.exp (-β * (G.dist u v : ℝ) ^ (2 : ℝ)) ≤
            twoPointFun G P u v ∧
          (u ≠ v → twoPointFun G P u v ≤
            Real.exp (-γ * (G.dist u v : ℝ) ^ (((1 : ℝ) / 2) * (2 : ℝ)))) :=
    fun q hq ↦ by
      obtain ⟨P, hProb, β, γ, hβ, hγ, hrat, hMarg, _, hTPF⟩ :=
        rem_Lp_percolation_of_compression G hS.connected_mulCayley (by norm_num : (1 : ℝ) < 2)
          (le_rfl : (2 : ℝ) ≤ 2) ν one_pos zero_le_one hLip hlow1 q hq
      exact ⟨P, hProb, β, γ, hβ, hγ, by simpa using hrat, hMarg, hTPF⟩
  have hExp0 : (0 : ℝ) ≤ graphLpCompressionExp (ENNReal.ofReal (2 : ℝ)) G hS.connected_mulCayley :=
    (rem_Lp_exponent_ge G hS.connected_mulCayley (by norm_num : (1 : ℝ) ≤ 2) le_rfl zero_le_one
      ⟨1, one_pos, fun q hq ↦ by
        obtain ⟨P, hProb, β, γ, hβ, hγ, hrat, hMarg, _, hTPF⟩ := hPerc0 q hq
        exact ⟨P, hProb, β, γ, hβ, hγ, hrat, hMarg, fun u v ↦
          ⟨(hTPF u v).1, fun huv ↦ by
            simpa only [zero_mul] using (hTPF u v).2 huv⟩⟩⟩).1
  have hExp12 :
      ((1 : ℝ) / 2) ≤ graphLpCompressionExp (ENNReal.ofReal (2 : ℝ)) G hS.connected_mulCayley :=
    (rem_Lp_exponent_ge G hS.connected_mulCayley (by norm_num : (1 : ℝ) ≤ 2) (by norm_num)
      (by norm_num) ⟨1, one_pos, hPerc1⟩).1
  obtain ⟨⟨k, hk_md, hk_bd⟩, -⟩ :=
    rem_Lp_compression_of_percolation G hS.connected_mulCayley (by norm_num : (1 : ℝ) ≤ 2)
      (ρ := fun x ↦ Real.sqrt (max x 0)) (fun _ _ ↦ Real.sqrt_nonneg _)
      (fun x hx ↦ by rw [Real.sqrt_eq_zero (le_max_right _ _), max_eq_left hx])
      one_pos fun q hq ↦ by
        obtain ⟨P, hProb, β, γ, hβ, hγ, hrat, hMarg, hTPF⟩ := hPerc1 q hq
        refine ⟨P, hProb, β, γ, hβ, hγ, hrat, hMarg, fun u v ↦ ⟨(hTPF u v).1, ?_⟩⟩
        by_cases huv : u = v
        · subst huv; simp
        · have h := (hTPF u v).2 huv
          have hmax : max (G.dist u v : ℝ) 0 = (G.dist u v : ℝ) := max_eq_left (Nat.cast_nonneg _)
          have hsq : Real.sqrt (G.dist u v : ℝ) ^ (2 : ℝ) =
              (G.dist u v : ℝ) ^ (((1 : ℝ) / 2) * (2 : ℝ)) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg _)]
          rw [hmax, hsq]
          exact h
  have hk_bd' : ∀ u v : Multiplicative ℤ, (G.dist u v : ℝ) ≤ k u v ∧
      k u v ≤ (G.dist u v : ℝ) ^ (2 : ℝ) := fun u v ↦ by
    have hlo : (G.dist u v : ℝ) ≤ Real.sqrt (max (G.dist u v : ℝ) 0) ^ (2 : ℝ) := by
      rw [max_eq_left (Nat.cast_nonneg _), Real.rpow_two,
        Real.sq_sqrt (Nat.cast_nonneg _)]
    exact ⟨hlo.trans (hk_bd u v).1, (hk_bd u v).2.trans_eq (one_mul _)⟩
  exact ⟨hExp0, hPerc0, hExp12, k, hk_md, hk_bd'⟩

end DomainWitnesses

end Papers.arxiv_2406_04222
