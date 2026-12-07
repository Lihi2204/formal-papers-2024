module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Zhao-Rong Lai, Xiaotian Wu, Liangda Fang, Ziliang Chen, and Cheng Li,
   "De-singularity Subgradient for the $q$-th-Powered $\ell_p$-Norm Weber Location Problem",
   arXiv:2412.15546 (v2), https://arxiv.org/abs/2412.15546.
   Original paper copyright (c) 2024 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2412_15546.AlgorithmBacktracking

import TauCeti.Analysis.Convex.Differentiability

/-!
# Cluster-Point Finiteness, Global Convergence of $q$P$p$NWAWS, and OPS Median Application

Formalization of repaired cluster-point finiteness and slice-optimality analysis, the four-part
global convergence theorem for $q$P$p$NWAWS, and the Section 4 online portfolio selection (OPS)
median specialization on `EuclideanSpace ℝ (Fin d)`.

## Main declarations

- `Papers.arxiv_2412_15546.weberCost_eq_of_mapClusterPt_of_isRepairedQPpNWAWSSeq`,
  `Papers.arxiv_2412_15546.weberCost_eq_of_mapClusterPt_of_isQPpNWAWSSeq`,
  `Papers.arxiv_2412_15546.mapClusterPt_weiszfeldPartialExt_eq_self`,
  `Papers.arxiv_2412_15546.mapClusterPt_isMinOn_slice_of_finite_singularHits`,
  `Papers.arxiv_2412_15546.finite_clusterPts_of_finite_singularHits`,
  `Papers.arxiv_2412_15546.finite_clusterPts_dim_two`: cluster-point and slice analysis.
- `Papers.arxiv_2412_15546.isMinOn_weberCost_iff_stopping`,
  `Papers.arxiv_2412_15546.tendsto_weberCost_of_isRepairedQPpNWAWSSeq`,
  `Papers.arxiv_2412_15546.tendsto_weberCost_of_isQPpNWAWSSeq`,
  `Papers.arxiv_2412_15546.tendsto_of_isQPpNWAWSSeq_of_finite_singularHits`,
  `Papers.arxiv_2412_15546.tendsto_uniqueMin_of_nonsingular_clusterPt`,
  `Papers.arxiv_2412_15546.qPpNWAWSSeq_convergence`: convergence theorem and Algorithm 1
  corollary.
- `Papers.arxiv_2412_15546.opsMedianCost` (`opsMedianCost_def`, `opsMedianCost_apply`),
  `Papers.arxiv_2412_15546.opsMedianCost_existsUnique_min`,
  `Papers.arxiv_2412_15546.opsMedian_qPpNWAWSSeq_convergence`: Section 4 OPS median
  specialization.

## Source correspondence

- `arXiv:2412.15546v2` (`AAAI_qppnwaws.tex`):
  - Section 3.3 & Supp. B.7:
    `finite_clusterPts_of_finite_singularHits`, `finite_clusterPts_dim_two`.
  - Section 3.3 & Supp. B.8:
    `isMinOn_weberCost_iff_stopping`, `tendsto_weberCost_*`,
    `tendsto_of_isQPpNWAWSSeq_of_finite_singularHits`,
    `tendsto_uniqueMin_of_nonsingular_clusterPt`.
  - Section 4: `opsMedianCost`, `opsMedianCost_existsUnique_min`,
    `opsMedian_qPpNWAWSSeq_convergence`.

## Formalization Notes

- Supp. B.7 claims $\mathcal{C}_a = \{y : C_{p,q}(y) = a\}$ has at
  most $d + 1$ points by normalizing linear dependence coefficients without $\zeta_j \ge 0$. Above
  the minimum in $d \ge 2$, $\mathcal{C}_a$ is infinite; in $d \ge 3$, $\mathcal{S}_p \cap
  \mathcal{C}_a$ is infinite in general. Finiteness holds unconditionally for $d = 2$
  (`Papers.arxiv_2412_15546.finite_clusterPts_dim_two`) and for any $d$ under finitely many
  singular hits (`Papers.arxiv_2412_15546.finite_clusterPts_of_finite_singularHits`).
- Supp. B.8 infers from another cluster point that
  `weiszfeldOp (y (k_v))` exits $B(y_{1*}, \delta)$ in one step;
  `tendsto_of_isQPpNWAWSSeq_of_finite_singularHits` extracts last exit indices from
  $B(y_{1*}, \delta)$ and applies
  `Papers.arxiv_2412_15546.mapClusterPt_weiszfeldPartialExt_eq_self`.
-/

public section

open Filter Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2412_15546

/-! ### Lemma 8 (Repaired): Cluster Points, Slice Optimality, and Finiteness -/

section ClusterPoints

private lemma strictConvexOn_weberCost_of_cond {m d : ℕ} {p q : ℝ} (hp1 : 1 < p) (hq1 : 1 ≤ q)
    (hm : 0 < m) {x : Fin m → EuclideanSpace ℝ (Fin d)} {ξ : Fin m → ℝ} (hξ : ∀ i, 0 < ξ i)
    (hcond : 1 < q ∨ ¬ Collinear ℝ (Set.range x)) :
    StrictConvexOn ℝ Set.univ (weberCost p q x ξ) :=
  hcond.elim (fun hq ↦ strictConvexOn_weberCost_of_one_lt_q hp1 hq hm x hξ)
    (fun hcol ↦ strictConvexOn_weberCost_of_not_collinear hp1 hq1 x hξ hcol)

private lemma step_eq_weiszfeldOp_of_notMem {m d : ℕ} {p q : ℝ} (hp1 : 1 ≤ p) (hp2 : p < 2)
    (hq1 : 1 ≤ q) (hqp : q ≤ p) (hm : 0 < m) {x : Fin m → EuclideanSpace ℝ (Fin d)}
    {ξ : Fin m → ℝ} (hξ : ∀ i, 0 < ξ i) {y : ℕ → EuclideanSpace ℝ (Fin d)}
    (hy : IsQPpNWAWSSeq p q x ξ y) {k : ℕ} (hk : y k ∉ singularSet x) :
    y (k + 1) = weiszfeldOp p q x ξ (y k) := by
  rcases (isQPpNWAWSSeq_iff.1 hy) k with ⟨hmin_eq, hns_eq, -⟩
  by_cases hmin : IsMinOn (weberCost p q x ξ) Set.univ (y k)
  · rw [hmin_eq hmin, (weiszfeldOp_eq_self_iff_isMinOn hp1 hp2 hq1 hqp hm x hξ hk).2 hmin]
  · exact hns_eq hmin hk

/-- For any `IsRepairedQPpNWAWSSeq` with `1 ≤ p < 2`, `1 ≤ q ≤ p`, `0 < m`, and positive weights,
the objective sequence converges to some `a : ℝ` and every cluster point of `y` attains `a`. -/
theorem weberCost_eq_of_mapClusterPt_of_isRepairedQPpNWAWSSeq {m d : ℕ} {p q : ℝ} (hp1 : 1 ≤ p)
    (hp2 : p < 2) (hq1 : 1 ≤ q) (hqp : q ≤ p) (hm : 0 < m) {x : Fin m → EuclideanSpace ℝ (Fin d)}
    {ξ : Fin m → ℝ} (hξ : ∀ i, 0 < ξ i) {y : ℕ → EuclideanSpace ℝ (Fin d)}
    (hy : IsRepairedQPpNWAWSSeq p q x ξ y) :
    ∃ a : ℝ, Tendsto (fun k ↦ weberCost p q x ξ (y k)) atTop (𝓝 a) ∧
      ∀ z : EuclideanSpace ℝ (Fin d), MapClusterPt z atTop y → weberCost p q x ξ z = a := by
  have hanti := antitone_weberCost_of_isRepairedQPpNWAWSSeq hp1 hp2 hq1 hqp hm hξ hy
  have htend := tendsto_atTop_ciInf hanti
    ⟨0, by rintro _ ⟨k, rfl⟩; exact weberCost_nonneg p q x (fun i ↦ (hξ i).le) (y k)⟩
  refine ⟨⨅ k, weberCost p q x ξ (y k), htend, fun z hz ↦ ?_⟩
  obtain ⟨φ, hφ_mono, hφ_lim⟩ := hz.tendsto_subseq
  exact tendsto_nhds_unique ((continuous_weberCost (zero_lt_one.trans_le hp1)
    (zero_lt_one.trans_le hq1) x ξ).continuousAt.tendsto.comp hφ_lim)
    (htend.comp hφ_mono.tendsto_atTop)

/-- For any `IsQPpNWAWSSeq` with `1 < p < 2`, `1 ≤ q ≤ p`, `0 < m`, and positive weights, the
objective sequence converges to some `a : ℝ` and every cluster point of `y` attains `a`. -/
theorem weberCost_eq_of_mapClusterPt_of_isQPpNWAWSSeq {m d : ℕ} {p q : ℝ} (hp1 : 1 < p)
    (hp2 : p < 2) (hq1 : 1 ≤ q) (hqp : q ≤ p) (hm : 0 < m) {x : Fin m → EuclideanSpace ℝ (Fin d)}
    {ξ : Fin m → ℝ} (hξ : ∀ i, 0 < ξ i) {y : ℕ → EuclideanSpace ℝ (Fin d)}
    (hy : IsQPpNWAWSSeq p q x ξ y) :
    ∃ a : ℝ, Tendsto (fun k ↦ weberCost p q x ξ (y k)) atTop (𝓝 a) ∧
      ∀ z : EuclideanSpace ℝ (Fin d), MapClusterPt z atTop y → weberCost p q x ξ z = a :=
  weberCost_eq_of_mapClusterPt_of_isRepairedQPpNWAWSSeq hp1.le hp2 hq1 hqp hm hξ
    (hy.isRepairedQPpNWAWSSeq hp1)

/-- When `y` hits `singularSet x` only finitely many times, every cluster point `z` of `y` is a
fixed point of `weiszfeldPartialExt p q x ξ`. -/
theorem mapClusterPt_weiszfeldPartialExt_eq_self {m d : ℕ} {p q : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
    (hq1 : 1 ≤ q) (hqp : q ≤ p) (hm : 0 < m) {x : Fin m → EuclideanSpace ℝ (Fin d)}
    {ξ : Fin m → ℝ} (hξ : ∀ i, 0 < ξ i) {y : ℕ → EuclideanSpace ℝ (Fin d)}
    (hy : IsQPpNWAWSSeq p q x ξ y) (hfin : {k | y k ∈ singularSet x}.Finite)
    {z : EuclideanSpace ℝ (Fin d)} (hz : MapClusterPt z atTop y) :
    weiszfeldPartialExt p q x ξ z = z := by
  obtain ⟨M, hM⟩ := hfin.bddAbove
  obtain ⟨a, ha_tend, ha_eq⟩ :=
    weberCost_eq_of_mapClusterPt_of_isQPpNWAWSSeq hp1 hp2 hq1 hqp hm hξ hy
  obtain ⟨φ, hφ_mono, hφ_lim⟩ := hz.tendsto_subseq
  have hev_ns : ∀ᶠ n in atTop, y (φ n) ∈ (singularSet x)ᶜ :=
    (hφ_mono.tendsto_atTop.eventually (eventually_ge_atTop (M + 1))).mono fun n hn hmem ↦ by
      have := hM hmem; omega
  have hlim_succ : Tendsto (fun n ↦ y (φ n + 1)) atTop (𝓝 (weiszfeldPartialExt p q x ξ z)) :=
    ((tendsto_weiszfeldOp_weiszfeldPartialExt hq1 hqp hp2 hm x hξ z).comp
      (tendsto_nhdsWithin_iff.2 ⟨hφ_lim, hev_ns⟩)).congr' (hev_ns.mono fun n hn ↦
        (step_eq_weiszfeldOp_of_notMem hp1.le hp2 hq1 hqp hm hξ hy hn).symm)
  have heq_cost : weberCost p q x ξ (weiszfeldPartialExt p q x ξ z) = weberCost p q x ξ z := by
    rw [ha_eq z hz]
    exact tendsto_nhds_unique ((continuous_weberCost (zero_lt_one.trans hp1)
      (zero_lt_one.trans_le hq1) x ξ).continuousAt.tendsto.comp hlim_succ)
      (ha_tend.comp (tendsto_atTop_mono (fun n ↦ Nat.le_succ (φ n)) hφ_mono.tendsto_atTop))
  exact by_contra fun hne ↦
    (weberCost_weiszfeldPartialExt_lt_of_ne hp1.le hp2 hq1 hqp hm x hξ hne).ne heq_cost

/-- Under finitely many singular hits, every cluster point `z` of `y` minimizes `weberCost p q x ξ`
over the affine slice fixing all coordinates `t` where `(singularPoints x z t).Nonempty`. -/
theorem mapClusterPt_isMinOn_slice_of_finite_singularHits {m d : ℕ} {p q : ℝ} (hp1 : 1 < p)
    (hp2 : p < 2) (hq1 : 1 ≤ q) (hqp : q ≤ p) (hm : 0 < m) {x : Fin m → EuclideanSpace ℝ (Fin d)}
    {ξ : Fin m → ℝ} (hξ : ∀ i, 0 < ξ i) {y : ℕ → EuclideanSpace ℝ (Fin d)}
    (hy : IsQPpNWAWSSeq p q x ξ y) (hfin : {k | y k ∈ singularSet x}.Finite)
    {z : EuclideanSpace ℝ (Fin d)} (hz : MapClusterPt z atTop y) :
    ∀ w : EuclideanSpace ℝ (Fin d), (∀ t : Fin d, (singularPoints x z t).Nonempty → w t = z t) →
      weberCost p q x ξ z ≤ weberCost p q x ξ w := by
  intro w hw; rcases eq_or_ne w z with rfl | hwz
  · exact le_rfl
  · have hz_not_range : z ∉ Set.range x := fun ⟨i, hi⟩ ↦ hwz <| by
      ext t; exact hw t ⟨i, mem_singularPoints_iff.2
        (congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v t) hi.symm)⟩
    have hfix := mapClusterPt_weiszfeldPartialExt_eq_self hp1 hp2 hq1 hqp hm hξ hy hfin hz
    have hinner : ⟪desingSubgrad p q x ξ z, w - z⟫_ℝ = 0 := by
      rw [PiLp.inner_apply]; refine Finset.sum_eq_zero fun t _ ↦ ?_
      simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply]
      by_cases ht : (singularPoints x z t).Nonempty
      · simp [hw t ht]
      · have hzt : weiszfeldOp p q x ξ z t = z t := by
          simpa [weiszfeldPartialExt_apply, ht] using
            congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v t) hfix
        have hWpos : 0 < ∑ i : Fin m, weiszfeldCoordWeight p q x ξ z t i :=
          Finset.sum_pos (fun i _ ↦ weiszfeldCoordWeight_pos (zero_lt_one.trans hp1) q (hξ i)
            fun hyt ↦ ht ⟨i, mem_singularPoints_iff.2 hyt⟩) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
        rw [weiszfeldOp_apply, div_eq_iff hWpos.ne', mul_comm (z t), Finset.sum_mul] at hzt
        have hgrad_zero : desingSubgrad p q x ξ z t = 0 := by
          rw [desingSubgrad_apply, Finset.not_nonempty_iff_eq_empty.1 ht, Finset.compl_empty]
          have hsum_eq : ∑ i : Fin m, q * ξ i * lpNorm p (z - x i) ^ (q - p) *
                |z t - x i t| ^ (p - 2) * (z t - x i t) =
              q * ∑ i : Fin m, weiszfeldCoordWeight p q x ξ z t i * (z t - x i t) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ by rw [weiszfeldCoordWeight_def]; ring
          rw [hsum_eq, mul_eq_zero]; right; simp only [mul_sub, Finset.sum_sub_distrib]; linarith
        rw [hgrad_zero, mul_zero]
    have hgrad := hasGradientAt_weberCost_of_notMem_range hp1 hq1 x ξ hz_not_range
    have htan := (convexOn_weberCost hp1.le hq1 x (fun i ↦ (hξ i).le)).inner_gradient_sub_le
      hgrad.differentiableAt w
    rw [hgrad.gradient] at htan; linarith

/-- For `1 < p < 2`, `1 ≤ q ≤ p`, `0 < m`, positive `ξ`, `(1 < q ∨ ¬ Collinear ℝ (Set.range x))`,
and an `IsQPpNWAWSSeq` hitting `singularSet x` finitely many times, the set of cluster points is
finite. -/
theorem finite_clusterPts_of_finite_singularHits {m d : ℕ} {p q : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
    (hq1 : 1 ≤ q) (hqp : q ≤ p) (hm : 0 < m) {x : Fin m → EuclideanSpace ℝ (Fin d)}
    {ξ : Fin m → ℝ} (hξ : ∀ i, 0 < ξ i) (hcond : 1 < q ∨ ¬ Collinear ℝ (Set.range x))
    {y : ℕ → EuclideanSpace ℝ (Fin d)} (hy : IsQPpNWAWSSeq p q x ξ y)
    (hfin : {k | y k ∈ singularSet x}.Finite) :
    {z : EuclideanSpace ℝ (Fin d) | MapClusterPt z atTop y}.Finite := by
  classical
  let tag : EuclideanSpace ℝ (Fin d) → (Fin d → Option (Fin m)) := fun z t ↦
    if h : (singularPoints x z t).Nonempty then some (Finset.min' (singularPoints x z t) h)
    else none
  refine Set.Finite.of_finite_image (f := tag) (Set.toFinite _) fun z₁ hz₁ z₂ hz₂ htag ↦
    by_contra fun hne ↦ ?_
  have hslice : ∀ t : Fin d, (singularPoints x z₁ t).Nonempty → z₂ t = z₁ t := by
    intro t ht₁; have htag_t := congrFun htag t
    let i₁ := Finset.min' (singularPoints x z₁ t) ht₁
    have hi₁_mem : i₁ ∈ singularPoints x z₁ t := Finset.min'_mem _ ht₁
    rw [show tag z₁ t = some i₁ from dite_eq_left ht₁] at htag_t
    have ht₂ : (singularPoints x z₂ t).Nonempty := by_contra fun hnot ↦ by
      rw [show tag z₂ t = none from dite_eq_right hnot] at htag_t; simp at htag_t
    rw [show tag z₂ t = some (Finset.min' (singularPoints x z₂ t) ht₂) from dite_eq_left ht₂,
      Option.some.injEq] at htag_t
    have hi₁_mem2 : i₁ ∈ singularPoints x z₂ t := htag_t ▸ Finset.min'_mem _ ht₂
    rw [mem_singularPoints_iff] at hi₁_mem hi₁_mem2; rw [hi₁_mem2, hi₁_mem]
  let w : EuclideanSpace ℝ (Fin d) := (2⁻¹ : ℝ) • z₁ + (2⁻¹ : ℝ) • z₂
  have hle := mapClusterPt_isMinOn_slice_of_finite_singularHits hp1 hp2 hq1 hqp hm hξ hy hfin hz₁ w
    fun t ht ↦ by simp only [w, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hslice t ht]; ring
  obtain ⟨a, _, ha_eq⟩ := weberCost_eq_of_mapClusterPt_of_isQPpNWAWSSeq hp1 hp2 hq1 hqp hm hξ hy
  have hlt := (strictConvexOn_weberCost_of_cond hp1 hq1 hm hξ hcond).2 (mem_univ z₁)
    (mem_univ z₂) hne (by norm_num : (0 : ℝ) < 2⁻¹) (by norm_num : (0 : ℝ) < 2⁻¹) (by norm_num)
  simp only [smul_eq_mul, ha_eq z₁ hz₁, ha_eq z₂ hz₂] at hlt
  dsimp only [w] at hle; rw [ha_eq z₁ hz₁] at hle; linarith

private lemma isMinOn_of_nonsingular_clusterPt {m d : ℕ} {p q : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
    (hq1 : 1 ≤ q) (hqp : q ≤ p) (hm : 0 < m) {x : Fin m → EuclideanSpace ℝ (Fin d)}
    {ξ : Fin m → ℝ} (hξ : ∀ i, 0 < ξ i) {y : ℕ → EuclideanSpace ℝ (Fin d)}
    (hy : IsQPpNWAWSSeq p q x ξ y) {z : EuclideanSpace ℝ (Fin d)}
    (hz : MapClusterPt z atTop y) (hz_ns : z ∉ singularSet x) :
    IsMinOn (weberCost p q x ξ) Set.univ z := by
  obtain ⟨a, ha_tend, ha_eq⟩ :=
    weberCost_eq_of_mapClusterPt_of_isQPpNWAWSSeq hp1 hp2 hq1 hqp hm hξ hy
  obtain ⟨φ, hφ_mono, hφ_lim⟩ := hz.tendsto_subseq
  have hev_ns : ∀ᶠ n in atTop, y (φ n) ∉ singularSet x :=
    hφ_lim.eventually ((isClosed_singularSet x).isOpen_compl.mem_nhds hz_ns)
  have hlim_op : Tendsto (fun n ↦ y (φ n + 1)) atTop (𝓝 (weiszfeldOp p q x ξ z)) :=
    ((continuousAt_weiszfeldOp_of_notMem (zero_lt_one.trans hp1) q hm x hξ hz_ns).tendsto.comp
      hφ_lim).congr' (hev_ns.mono fun n hn ↦
        (step_eq_weiszfeldOp_of_notMem hp1.le hp2 hq1 hqp hm hξ hy hn).symm)
  have hcost_eq : weberCost p q x ξ (weiszfeldOp p q x ξ z) = weberCost p q x ξ z := by
    rw [ha_eq z hz]
    exact tendsto_nhds_unique ((continuous_weberCost (zero_lt_one.trans hp1)
      (zero_lt_one.trans_le hq1) x ξ).continuousAt.tendsto.comp hlim_op)
      (ha_tend.comp (tendsto_atTop_mono (fun n ↦ Nat.le_succ (φ n)) hφ_mono.tendsto_atTop))
  exact (weiszfeldOp_eq_self_iff_isMinOn hp1.le hp2 hq1 hqp hm x hξ hz_ns).1
    ((weberCost_weiszfeldOp_eq_iff hp1.le hp2 hq1 hqp hm x hξ hz_ns).1 hcost_eq)

private lemma false_of_strictConvexOn_ordered {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : StrictConvexOn ℝ Set.univ f) {t s : Fin 2} (huniv : ∀ u : Fin 2, u = t ∨ u = s)
    {c a : ℝ} {p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 2)} (ht₁ : p₁ t = c) (ht₂ : p₂ t = c)
    (ht₃ : p₃ t = c) (hs₁₂ : p₁ s < p₂ s) (hs₂₃ : p₂ s < p₃ s) (hf₁ : f p₁ = a) (hf₂ : f p₂ = a)
    (hf₃ : f p₃ = a) : False := by
  have hs₁₃ : 0 < p₃ s - p₁ s := by linarith
  let α : ℝ := (p₃ s - p₂ s) / (p₃ s - p₁ s); let β : ℝ := (p₂ s - p₁ s) / (p₃ s - p₁ s)
  have hsum : α + β = 1 := by dsimp only [α, β]; field_simp [hs₁₃.ne']; ring
  have hcomb : α • p₁ + β • p₃ = p₂ := by
    ext u; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rcases huniv u with rfl | rfl
    · rw [ht₁, ht₂, ht₃, ← add_mul, hsum, one_mul]
    · dsimp only [α, β]; field_simp [hs₁₃.ne']; ring
  have hne : p₁ ≠ p₃ := fun heq ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v s) heq; linarith
  have hlt := hf.2 (mem_univ p₁) (mem_univ p₃) hne (div_pos (sub_pos.2 hs₂₃) hs₁₃)
    (div_pos (sub_pos.2 hs₁₂) hs₁₃) hsum
  rw [hcomb, hf₁, hf₂, hf₃, smul_eq_mul, smul_eq_mul, ← add_mul, hsum, one_mul] at hlt
  exact lt_irrefl a hlt

private lemma finite_line_inter_level_dim_two {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : StrictConvexOn ℝ Set.univ f) (t : Fin 2) (c a : ℝ) :
    {z : EuclideanSpace ℝ (Fin 2) | z t = c ∧ f z = a}.Finite := by
  let S : Set (EuclideanSpace ℝ (Fin 2)) := {z | z t = c ∧ f z = a}; change S.Finite
  let s : Fin 2 := ⟨1 - t.val, by omega⟩
  have huniv : ∀ u : Fin 2, u = t ∨ u = s := fun u ↦ by fin_cases t <;> fin_cases u <;> simp [s]
  have hs_ne {p q : EuclideanSpace ℝ (Fin 2)} (hp : p t = c) (hq : q t = c) (hpq : p ≠ q) :
      p s ≠ q s := fun heq ↦ hpq <| by
    ext u; rcases huniv u with rfl | rfl <;> [rw [hp, hq]; exact heq]
  have hno3 {p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 2)} (h₁ : p₁ ∈ S) (h₂ : p₂ ∈ S) (h₃ : p₃ ∈ S)
      (h12 : p₁ ≠ p₂) (h23 : p₂ ≠ p₃) (h13 : p₁ ≠ p₃) : False := by
    rcases lt_or_gt_of_ne (hs_ne h₁.1 h₂.1 h12) with l12 | l21 <;>
      rcases lt_or_gt_of_ne (hs_ne h₂.1 h₃.1 h23) with l23 | l32 <;>
      rcases lt_or_gt_of_ne (hs_ne h₁.1 h₃.1 h13) with l13 | l31 <;> first
      | exact false_of_strictConvexOn_ordered hf huniv h₁.1 h₂.1 h₃.1 l12 l23 h₁.2 h₂.2 h₃.2
      | exact false_of_strictConvexOn_ordered hf huniv h₁.1 h₃.1 h₂.1 l13 l32 h₁.2 h₃.2 h₂.2
      | exact false_of_strictConvexOn_ordered hf huniv h₃.1 h₁.1 h₂.1 l31 l12 h₃.2 h₁.2 h₂.2
      | exact false_of_strictConvexOn_ordered hf huniv h₂.1 h₁.1 h₃.1 l21 l13 h₂.2 h₁.2 h₃.2
      | exact false_of_strictConvexOn_ordered hf huniv h₂.1 h₃.1 h₁.1 l23 l31 h₂.2 h₃.2 h₁.2
      | exact false_of_strictConvexOn_ordered hf huniv h₃.1 h₂.1 h₁.1 l32 l21 h₃.2 h₂.2 h₁.2
  rcases S.eq_empty_or_nonempty with h0 | ⟨z₁, hz₁⟩
  · rw [h0]; exact finite_empty
  · have hss : (S \ {z₁}).Subsingleton := fun z₂ hz₂ z₃ hz₃ ↦
      by_contra fun h23 ↦ hno3 hz₁ hz₂.1 hz₃.1 (Ne.symm hz₂.2) h23 (Ne.symm hz₃.2)
    exact (hss.finite.insert z₁).subset fun z hz ↦
      (eq_or_ne z z₁).elim (fun h ↦ h ▸ mem_insert _ _) (fun h ↦ mem_insert_of_mem _ ⟨hz, h⟩)

/-- When `d = 2`, `1 < p < 2`, `1 ≤ q ≤ p`, `0 < m`, positive `ξ`, and
`(1 < q ∨ ¬ Collinear ℝ (Set.range x))`, any `IsQPpNWAWSSeq` has finitely many cluster points
even without assuming finitely many singular hits. -/
theorem finite_clusterPts_dim_two {m : ℕ} {p q : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
    (hq1 : 1 ≤ q) (hqp : q ≤ p) (hm : 0 < m) {x : Fin m → EuclideanSpace ℝ (Fin 2)}
    {ξ : Fin m → ℝ} (hξ : ∀ i, 0 < ξ i) (hcond : 1 < q ∨ ¬ Collinear ℝ (Set.range x))
    {y : ℕ → EuclideanSpace ℝ (Fin 2)} (hy : IsQPpNWAWSSeq p q x ξ y) :
    {z : EuclideanSpace ℝ (Fin 2) | MapClusterPt z atTop y}.Finite := by
  obtain ⟨a, _, ha_eq⟩ := weberCost_eq_of_mapClusterPt_of_isQPpNWAWSSeq hp1 hp2 hq1 hqp hm hξ hy
  have hsc := strictConvexOn_weberCost_of_cond hp1 hq1 hm hξ hcond
  have hss :
      {z : EuclideanSpace ℝ (Fin 2) | IsMinOn (weberCost p q x ξ) Set.univ z}.Subsingleton :=
    fun u hu v hv ↦ hsc.eq_of_isMinOn hu hv (mem_univ u) (mem_univ v)
  refine (hss.finite.union (Set.finite_iUnion fun i ↦ Set.finite_iUnion fun t ↦
    finite_line_inter_level_dim_two hsc t (x i t) a)).subset fun z hz ↦ ?_
  by_cases hzs : z ∈ singularSet x
  · right; obtain ⟨i, t, hit⟩ := mem_singularSet_iff.1 hzs
    exact mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨t, hit, ha_eq z hz⟩⟩
  · left; exact isMinOn_of_nonsingular_clusterPt hp1 hp2 hq1 hqp hm hξ hy hz hzs

end ClusterPoints

/-! ### Theorem 9: Global Convergence of $q$P$p$NWAWS -/

section ConvergenceTheorem

/-- Global optimality of `y` for `weberCost p q x ξ` is equivalent to the $q$P$p$NWAWS stopping
conditions outside and inside `singularSet x` across `1 ≤ p < 2`, `1 ≤ q ≤ p`, `0 < m`, injective
`x`, and positive weights `ξ`. -/
theorem isMinOn_weberCost_iff_stopping {m d : ℕ} {p q : ℝ} (hp1 : 1 ≤ p) (hp2 : p < 2)
    (hq1 : 1 ≤ q) (hqp : q ≤ p) (hm : 0 < m) (x : Fin m → EuclideanSpace ℝ (Fin d))
    (hinj : Function.Injective x) {ξ : Fin m → ℝ} (hξ : ∀ i, 0 < ξ i)
    (y : EuclideanSpace ℝ (Fin d)) :
    IsMinOn (weberCost p q x ξ) Set.univ y ↔
      (y ∉ singularSet x → weiszfeldOp p q x ξ y = y) ∧
      (y ∈ singularSet x →
        (p = 1 ∧ q = 1 →
          ∀ t : Fin d, |desingSubgrad 1 1 x ξ y t| ≤ singularWeightSum 1 x ξ y t) ∧
        (1 < p ∧ q = 1 →
          (∀ l : Fin m, y = x l → lpNorm (p / (p - 1)) (desingSubgrad p 1 x ξ y) ≤ ξ l) ∧
          (y ∉ Set.range x → desingSubgrad p 1 x ξ y = 0)) ∧
        (1 < p ∧ 1 < q → desingSubgrad p q x ξ y = 0)) := by
  have hξ_nn : ∀ i, 0 ≤ ξ i := fun i ↦ (hξ i).le
  refine ⟨fun hmin ↦ ⟨fun hns ↦ (weiszfeldOp_eq_self_iff_isMinOn hp1 hp2 hq1 hqp hm x hξ hns).2
    hmin, fun _ ↦ ⟨?_, fun ⟨hp_gt, hq_eq⟩ ↦ ⟨?_, ?_⟩, ?_⟩⟩, fun ⟨hns_cond, hs_cond⟩ ↦ ?_⟩
  · rintro ⟨rfl, rfl⟩; exact (isMinOn_weberCost_one_one_iff x hξ_nn y).1 hmin
  · intro l rfl; subst hq_eq
    exact (isMinOn_weberCost_one_at_dataPoint_iff
      ((Real.holderConjugate_iff_eq_conjExponent hp_gt).2 rfl) x hinj hξ l).1 hmin
  · intro hyr; subst hq_eq
    exact (isMinOn_weberCost_one_of_notMem_range_iff hp_gt x hξ_nn hyr).1 hmin
  · rintro ⟨hp_gt, hq_gt⟩; exact (isMinOn_weberCost_of_one_lt_q_iff hp_gt hq_gt x hξ_nn y).1 hmin
  · by_cases hns : y ∉ singularSet x
    · exact (weiszfeldOp_eq_self_iff_isMinOn hp1 hp2 hq1 hqp hm x hξ hns).1 (hns_cond hns)
    · rcases hs_cond (not_not.1 hns) with ⟨h11, h1q, hgt⟩
      rcases hp1.eq_or_lt with rfl | hp_gt
      · have hq : q = 1 := le_antisymm hqp hq1; subst hq
        exact (isMinOn_weberCost_one_one_iff x hξ_nn y).2 (h11 ⟨rfl, rfl⟩)
      · rcases hq1.eq_or_lt with rfl | hq_gt
        · by_cases hyr : y ∈ Set.range x
          · obtain ⟨l, rfl⟩ := hyr
            exact (isMinOn_weberCost_one_at_dataPoint_iff
              ((Real.holderConjugate_iff_eq_conjExponent hp_gt).2 rfl) x hinj hξ l).2
              ((h1q ⟨hp_gt, rfl⟩).1 l rfl)
          · exact (isMinOn_weberCost_one_of_notMem_range_iff hp_gt x hξ_nn hyr).2
              ((h1q ⟨hp_gt, rfl⟩).2 hyr)
        · exact (isMinOn_weberCost_of_one_lt_q_iff hp_gt hq_gt x hξ_nn y).2 (hgt ⟨hp_gt, hq_gt⟩)

/-- Along any `IsRepairedQPpNWAWSSeq` with `1 ≤ p < 2`, `1 ≤ q ≤ p`, `0 < m`, and positive `ξ`,
the cost sequence converges to a finite limit. -/
theorem tendsto_weberCost_of_isRepairedQPpNWAWSSeq {m d : ℕ} {p q : ℝ} (hp1 : 1 ≤ p) (hp2 : p < 2)
    (hq1 : 1 ≤ q) (hqp : q ≤ p) (hm : 0 < m) {x : Fin m → EuclideanSpace ℝ (Fin d)}
    {ξ : Fin m → ℝ} (hξ : ∀ i, 0 < ξ i) {y : ℕ → EuclideanSpace ℝ (Fin d)}
    (hy : IsRepairedQPpNWAWSSeq p q x ξ y) :
    ∃ a : ℝ, Tendsto (fun k ↦ weberCost p q x ξ (y k)) atTop (𝓝 a) :=
  let ⟨a, ha, _⟩ := weberCost_eq_of_mapClusterPt_of_isRepairedQPpNWAWSSeq hp1 hp2 hq1 hqp hm hξ hy
  ⟨a, ha⟩

/-- Along any `IsQPpNWAWSSeq` with `1 < p < 2`, `1 ≤ q ≤ p`, `0 < m`, and positive `ξ`, the cost
sequence converges to a finite limit. -/
theorem tendsto_weberCost_of_isQPpNWAWSSeq {m d : ℕ} {p q : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
    (hq1 : 1 ≤ q) (hqp : q ≤ p) (hm : 0 < m) {x : Fin m → EuclideanSpace ℝ (Fin d)}
    {ξ : Fin m → ℝ} (hξ : ∀ i, 0 < ξ i) {y : ℕ → EuclideanSpace ℝ (Fin d)}
    (hy : IsQPpNWAWSSeq p q x ξ y) :
    ∃ a : ℝ, Tendsto (fun k ↦ weberCost p q x ξ (y k)) atTop (𝓝 a) :=
  tendsto_weberCost_of_isRepairedQPpNWAWSSeq hp1.le hp2 hq1 hqp hm hξ
    (hy.isRepairedQPpNWAWSSeq hp1)

/-- When `1 < p < 2`, `1 ≤ q ≤ p`, `0 < m`, positive `ξ`, `(1 < q ∨ ¬ Collinear ℝ (Set.range x))`,
and `y` hits `singularSet x` finitely many times, the entire sequence `y` converges. -/
theorem tendsto_of_isQPpNWAWSSeq_of_finite_singularHits {m d : ℕ} {p q : ℝ} (hp1 : 1 < p)
    (hp2 : p < 2) (hq1 : 1 ≤ q) (hqp : q ≤ p) (hm : 0 < m)
    {x : Fin m → EuclideanSpace ℝ (Fin d)} {ξ : Fin m → ℝ} (hξ : ∀ i, 0 < ξ i)
    (hcond : 1 < q ∨ ¬ Collinear ℝ (Set.range x)) {y : ℕ → EuclideanSpace ℝ (Fin d)}
    (hy : IsQPpNWAWSSeq p q x ξ y) (hfin : {k | y k ∈ singularSet x}.Finite) :
    ∃ z : EuclideanSpace ℝ (Fin d), Tendsto y atTop (𝓝 z) := by
  classical
  obtain ⟨z₁, hz₁⟩ := nonempty_clusterPts_of_isQPpNWAWSSeq hp1 hp2 hq1 hqp hm hξ hy
  have hSfin := finite_clusterPts_of_finite_singularHits hp1 hp2 hq1 hqp hm hξ hcond hy hfin
  have hanti := antitone_weberCost_of_isQPpNWAWSSeq hp1 hp2 hq1 hqp hm hξ hy
  have hcomp := isCompact_sublevel_weberCost hp1.le hq1 hm x hξ (weberCost p q x ξ (y 0))
  refine ⟨z₁, hcomp.tendsto_nhds_of_unique_mapClusterPt
    (Eventually.of_forall fun k ↦ hanti (Nat.zero_le k)) fun z₂ _ hz₂ ↦ by_contra fun hne ↦ ?_⟩
  let S₀ : Finset (EuclideanSpace ℝ (Fin d)) := hSfin.toFinset.erase z₁
  have hz₂_mem : z₂ ∈ S₀ := Finset.mem_erase.2 ⟨hne, hSfin.mem_toFinset.2 hz₂⟩
  let dmin : ℝ := S₀.inf' ⟨z₂, hz₂_mem⟩ (fun w ↦ dist z₁ w)
  have hdmin_pos : 0 < dmin := (Finset.lt_inf'_iff ⟨z₂, hz₂_mem⟩).2 fun w hw ↦
    dist_pos.2 (Ne.symm (Finset.ne_of_mem_erase hw))
  let δ : ℝ := dmin / 2; have hδ : 0 < δ := half_pos hdmin_pos
  have hball_unique : ∀ w, MapClusterPt w atTop y → w ∈ Metric.closedBall z₁ δ → w = z₁ := by
    intro w hw hwb; by_contra hwne
    have hle := Finset.inf'_le (fun u ↦ dist z₁ u)
      (Finset.mem_erase.2 ⟨hwne, hSfin.mem_toFinset.2 hw⟩)
    rw [Metric.mem_closedBall, dist_comm] at hwb; dsimp only [δ, dmin] at hwb hle; linarith
  have hfreq_in : ∃ᶠ k in atTop, y k ∈ Metric.ball z₁ δ := frequently_map.1
    (clusterPt_iff_frequently.1 hz₁ (Metric.ball z₁ δ) (Metric.ball_mem_nhds z₁ hδ))
  have hfreq_out : ∃ᶠ k in atTop, y k ∉ Metric.ball z₁ δ := by
    refine (frequently_map.1 (clusterPt_iff_frequently.1 hz₂ (Metric.ball z₂ δ)
      (Metric.ball_mem_nhds z₂ hδ))).mono fun k hk hkb ↦ ?_
    have hle := Finset.inf'_le (fun u ↦ dist z₁ u) hz₂_mem; have htri := dist_triangle z₁ (y k) z₂
    rw [Metric.mem_ball, dist_comm] at hkb; rw [Metric.mem_ball] at hk
    dsimp only [δ, dmin] at hkb hk hle; linarith
  have hfreq_jump : ∃ᶠ j in atTop, y j ∈ Metric.ball z₁ δ ∧ y (j + 1) ∉ Metric.ball z₁ δ := by
    rw [frequently_atTop] at hfreq_in hfreq_out ⊢
    intro N; obtain ⟨m₀, hm₀N, hm₀⟩ := hfreq_in N; obtain ⟨n₀, hn₀m, hn₀⟩ := hfreq_out (m₀ + 1)
    have hex : ∃ j, m₀ ≤ j ∧ y (j + 1) ∉ Metric.ball z₁ δ :=
      ⟨n₀ - 1, by omega, by simpa only [Nat.sub_add_cancel (by omega : 1 ≤ n₀)] using hn₀⟩
    let j := Nat.find hex; have hj_spec := Nat.find_spec hex
    refine ⟨j, le_trans hm₀N hj_spec.1, ?_, hj_spec.2⟩
    rcases eq_or_lt_of_le hj_spec.1 with heq | _
    · dsimp only [j]; rw [← heq]; exact hm₀
    · have hmin_j := Nat.find_min hex (by omega : j - 1 < j)
      push Not at hmin_j; have hnot := hmin_j (by omega)
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ j)] at hnot
  obtain ⟨M, hM⟩ := hfin.bddAbove
  have hfreq_full : ∃ᶠ j in atTop, M + 1 ≤ j ∧
      y j ∈ Metric.closedBall z₁ δ ∩ {w | weberCost p q x ξ w ≤ weberCost p q x ξ (y 0)} ∧
      y (j + 1) ∉ Metric.ball z₁ δ :=
    (hfreq_jump.and_eventually (eventually_ge_atTop (M + 1))).mono fun j ⟨hj1, hj2⟩ ↦
      ⟨hj2, ⟨Metric.ball_subset_closedBall hj1.1, hanti (Nat.zero_le j)⟩, hj1.2⟩
  obtain ⟨φ, hφ_mono, hφ_prop⟩ := extraction_of_frequently_atTop hfreq_full
  obtain ⟨w, hw_mem, ψ, hψ_mono, hψ_lim⟩ :=
    (hcomp.inter_left Metric.isClosed_closedBall).tendsto_subseq (fun n ↦ (hφ_prop n).2.1)
  have hψ_cluster : MapClusterPt w atTop y := Filter.map_neBot.mono <| le_inf hψ_lim <| by
    change map (y ∘ (φ ∘ ψ)) atTop ≤ map y atTop
    rw [← Filter.map_map]; exact Filter.map_mono (hφ_mono.comp hψ_mono).tendsto_atTop
  rw [hball_unique w hψ_cluster hw_mem.1] at hψ_lim
  have hns_sub : ∀ n, y (φ (ψ n)) ∉ singularSet x := fun n hmem ↦ by
    have := (hφ_prop (ψ n)).1; have := hM hmem; omega
  have hlim_op := (tendsto_weiszfeldOp_weiszfeldPartialExt hq1 hqp hp2 hm x hξ z₁).comp
    (tendsto_nhdsWithin_iff.2 ⟨hψ_lim, Eventually.of_forall hns_sub⟩)
  rw [mapClusterPt_weiszfeldPartialExt_eq_self hp1 hp2 hq1 hqp hm hξ hy hfin hz₁] at hlim_op
  have hlim_succ : Tendsto (fun n ↦ y (φ (ψ n) + 1)) atTop (𝓝 z₁) := hlim_op.congr'
    (Eventually.of_forall fun n ↦
      (step_eq_weiszfeldOp_of_notMem hp1.le hp2 hq1 hqp hm hξ hy (hns_sub n)).symm)
  obtain ⟨n, hn⟩ := (hlim_succ.eventually (Metric.ball_mem_nhds z₁ hδ)).exists
  exact (hφ_prop (ψ n)).2.2 hn

/-- If an `IsQPpNWAWSSeq` has a nonsingular cluster point `z ∉ singularSet x` when `1 < p < 2`,
`1 ≤ q ≤ p`, `0 < m`, positive `ξ`, and `(1 < q ∨ ¬ Collinear ℝ (Set.range x))`, then `z` is the
unique global minimizer of `weberCost p q x ξ` and the entire sequence converges to `z`. -/
theorem tendsto_uniqueMin_of_nonsingular_clusterPt {m d : ℕ} {p q : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
    (hq1 : 1 ≤ q) (hqp : q ≤ p) (hm : 0 < m) {x : Fin m → EuclideanSpace ℝ (Fin d)}
    {ξ : Fin m → ℝ} (hξ : ∀ i, 0 < ξ i) (hcond : 1 < q ∨ ¬ Collinear ℝ (Set.range x))
    {y : ℕ → EuclideanSpace ℝ (Fin d)} (hy : IsQPpNWAWSSeq p q x ξ y)
    {z : EuclideanSpace ℝ (Fin d)} (hz : MapClusterPt z atTop y) (hz_ns : z ∉ singularSet x) :
    IsMinOn (weberCost p q x ξ) Set.univ z ∧ Tendsto y atTop (𝓝 z) := by
  have hz_min := isMinOn_of_nonsingular_clusterPt hp1 hp2 hq1 hqp hm hξ hy hz hz_ns
  obtain ⟨a, _, ha_eq⟩ := weberCost_eq_of_mapClusterPt_of_isQPpNWAWSSeq hp1 hp2 hq1 hqp hm hξ hy
  have hanti := antitone_weberCost_of_isQPpNWAWSSeq hp1 hp2 hq1 hqp hm hξ hy
  refine ⟨hz_min, (isCompact_sublevel_weberCost hp1.le hq1 hm x hξ
    (weberCost p q x ξ (y 0))).tendsto_nhds_of_unique_mapClusterPt
    (Eventually.of_forall fun k ↦ hanti (Nat.zero_le k)) fun w _ hw ↦ ?_⟩
  have hw_min : IsMinOn (weberCost p q x ξ) Set.univ w := fun u hu ↦ by
    rw [ha_eq w hw, ← ha_eq z hz]; exact hz_min hu
  exact (strictConvexOn_weberCost_of_cond hp1 hq1 hm hξ hcond).eq_of_isMinOn
    hw_min hz_min (mem_univ w) (mem_univ z)

/-- Convergence guarantees for the backtracking sequence `qPpNWAWSSeq p q ρ x ξ y₀` when
`1 < p < 2`, `1 ≤ q ≤ p`, `0 < m`, injective `x`, positive `ξ`,
`(1 < q ∨ ¬ Collinear ℝ (Set.range x))`, and `0 < ρ < 1`. -/
theorem qPpNWAWSSeq_convergence {m d : ℕ} {p q ρ : ℝ} (hp1 : 1 < p) (hp2 : p < 2) (hq1 : 1 ≤ q)
    (hqp : q ≤ p) (hm : 0 < m) (x : Fin m → EuclideanSpace ℝ (Fin d)) (hinj : Function.Injective x)
    {ξ : Fin m → ℝ} (hξ : ∀ i, 0 < ξ i) (hcond : 1 < q ∨ ¬ Collinear ℝ (Set.range x)) (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) (y₀ : EuclideanSpace ℝ (Fin d)) :
    (∃ a : ℝ, Tendsto (fun k ↦ weberCost p q x ξ (qPpNWAWSSeq p q ρ x ξ y₀ k)) atTop (𝓝 a)) ∧
    ({k | qPpNWAWSSeq p q ρ x ξ y₀ k ∈ singularSet x}.Finite →
      ∃ z : EuclideanSpace ℝ (Fin d), Tendsto (qPpNWAWSSeq p q ρ x ξ y₀) atTop (𝓝 z)) ∧
    (∀ z : EuclideanSpace ℝ (Fin d),
      MapClusterPt z atTop (qPpNWAWSSeq p q ρ x ξ y₀) → z ∉ singularSet x →
      IsMinOn (weberCost p q x ξ) Set.univ z ∧
        Tendsto (qPpNWAWSSeq p q ρ x ξ y₀) atTop (𝓝 z)) := by
  have hy := isQPpNWAWSSeq_qPpNWAWSSeq hp1 hp2 hq1 hqp x hinj hξ hρ0 hρ1 y₀
  exact ⟨tendsto_weberCost_of_isQPpNWAWSSeq hp1 hp2 hq1 hqp hm hξ hy,
    fun hfin ↦ tendsto_of_isQPpNWAWSSeq_of_finite_singularHits hp1 hp2 hq1 hqp hm hξ hcond hy hfin,
    fun z hz hns ↦
      tendsto_uniqueMin_of_nonsingular_clusterPt hp1 hp2 hq1 hqp hm hξ hcond hy hz hns⟩

end ConvergenceTheorem

/-! ### Online Portfolio Selection (OPS) Median Problem -/

section OPSMedian

/-- The unweighted $q$-th-powered $\ell_p$-norm median objective $\sum_{i=1}^m \|y - x_i\|_p^q$
for online portfolio selection (OPS). -/
noncomputable def opsMedianCost {m d : ℕ} (p q : ℝ) (x : Fin m → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) → ℝ := weberCost p q x (fun _ ↦ 1)

/-- Definitional unfolding of `opsMedianCost`. -/
theorem opsMedianCost_def {m d : ℕ} (p q : ℝ) (x : Fin m → EuclideanSpace ℝ (Fin d)) :
    opsMedianCost p q x = weberCost p q x (fun _ ↦ 1) := by
  rfl

/-- Evaluation of `opsMedianCost`. -/
@[simp, grind =]
theorem opsMedianCost_apply {m d : ℕ} (p q : ℝ) (x : Fin m → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin d)) : opsMedianCost p q x y = weberCost p q x (fun _ ↦ 1) y := by
  rfl

/-- Existence and uniqueness of the OPS $q$-th-powered $\ell_p$-norm median when `1 < p`, `1 ≤ q`,
`0 < m`, and `(1 < q ∨ ¬ Collinear ℝ (Set.range x))`. -/
theorem opsMedianCost_existsUnique_min {m d : ℕ} {p q : ℝ} (hp : 1 < p) (hq : 1 ≤ q) (hm : 0 < m)
    (x : Fin m → EuclideanSpace ℝ (Fin d)) (hcond : 1 < q ∨ ¬ Collinear ℝ (Set.range x)) :
    ∃! y : EuclideanSpace ℝ (Fin d), IsMinOn (opsMedianCost p q x) Set.univ y := by
  rw [opsMedianCost_def]
  exact existsUnique_isMinOn_weberCost hp hq hm x (fun _ ↦ zero_lt_one) hcond

/-- Convergence of `qPpNWAWSSeq` on the OPS median objective `opsMedianCost p q x` when
`1 < p < 2`, `1 ≤ q ≤ p`, `0 < m`, injective `x`, `(1 < q ∨ ¬ Collinear ℝ (Set.range x))`, and
`0 < ρ < 1`. -/
theorem opsMedian_qPpNWAWSSeq_convergence {m d : ℕ} {p q ρ : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
    (hq1 : 1 ≤ q) (hqp : q ≤ p) (hm : 0 < m) (x : Fin m → EuclideanSpace ℝ (Fin d))
    (hinj : Function.Injective x) (hcond : 1 < q ∨ ¬ Collinear ℝ (Set.range x)) (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) (y₀ : EuclideanSpace ℝ (Fin d)) :
    (∃ a : ℝ, Tendsto (fun k ↦ opsMedianCost p q x
      (qPpNWAWSSeq p q ρ x (fun _ ↦ 1) y₀ k)) atTop (𝓝 a)) ∧
    ({k | qPpNWAWSSeq p q ρ x (fun _ ↦ 1) y₀ k ∈ singularSet x}.Finite →
      ∃ z : EuclideanSpace ℝ (Fin d), Tendsto (qPpNWAWSSeq p q ρ x (fun _ ↦ 1) y₀) atTop (𝓝 z)) ∧
    (∀ z : EuclideanSpace ℝ (Fin d),
      MapClusterPt z atTop (qPpNWAWSSeq p q ρ x (fun _ ↦ 1) y₀) → z ∉ singularSet x →
      IsMinOn (opsMedianCost p q x) Set.univ z ∧
        Tendsto (qPpNWAWSSeq p q ρ x (fun _ ↦ 1) y₀) atTop (𝓝 z)) := by
  simpa only [opsMedianCost_def] using
    qPpNWAWSSeq_convergence hp1 hp2 hq1 hqp hm x hinj (fun _ ↦ zero_lt_one) hcond hρ0 hρ1 y₀

end OPSMedian

end Papers.arxiv_2412_15546
