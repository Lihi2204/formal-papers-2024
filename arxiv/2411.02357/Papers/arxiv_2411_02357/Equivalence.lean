module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milan Paštéka, "On statistical independence
   and density independence", arXiv:2411.02357 (v1), https://arxiv.org/abs/2411.02357v1. Original
   paper copyright (c) 2024 Milan Paštéka, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5, see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md. -/

public import PaperLib.Analysis.RiemannStieltjes.Integrability
public import Papers.arxiv_2411_02357.SelectiveDensity

/-!
# Weyl Criterion for $\kappa$-Measurable Sequences and Main Equivalence Theorem

This module formalizes the Riemann--Stieltjes Weyl criterion (Section 2) and the main equivalence
theorem (Section 3, Theorem 1) of Milan Paštéka, *"On statistical independence and density
independence"* (`arXiv:2411.02357v1`), under standard Lean axioms:

1. **Section 2 — Weyl criterion and product-integral identity**:
   For a strictly increasing subsequence $\kappa$ and a $\kappa$-measurable sequence $v$ taking
   values in $[a, b]$ with $F(b) = 1$ (in particular whenever $\sup_{n \ge 1} v(n) < b$),
   empirical averages $\frac{1}{k_N} \sum_{n=1}^{k_N} f(v(n))$ converge to the Riemann--Stieltjes
   integral $\int_a^b f(x)\,dF(x)$ for every Riemann--Stieltjes integrable $f$
   (`tendsto_seqAvg_of_isKappaMeasurableSeq`), and marginal empirical products $\delta_{k_N}(h_1,
   \dots, h_m)$ converge to $\prod_{i=1}^m \int_a^b h_i(x)\,dF_i(x)$
   (`tendsto_seqMarginalProd_eq_prod_riemannStieltjesIntegral`).
2. **Section 3, Theorem 1 `(i) => (ii)` — Statistical independence implies $\kappa$-independence**:
   Continuous piecewise-linear sandwiching of half-open interval indicators $\mathbf{1}_{[a, y)}$
   at continuity points of $F_i$ (`exists_continuous_sandwich_indicator_Ico`), empirical form
   sandwiching (`seqJointAvg_sandwich_indicator_Ico`, `seqMarginalProd_sandwich_indicator_Ico`),
   and limit passage establishing `isKappaIndependent_of_isStatisticallyIndependent`.
3. **Section 3, Theorem 1 `(ii) => (i)` and full equivalence**:
   Multilinear step-function identity at continuity nodes
   (`tendsto_seqJointAvg_step_of_isKappaIndependent`), simultaneous nonnegative step-function
   sandwiching (`exists_subdivision_step_sandwich_of_continuousOn`), subsequence convergence
   $\Delta_{k_N}(f) - \delta_{k_N}(f) \to 0$
   (`tendsto_seqJointAvg_sub_seqMarginalProd_subseq_of_isKappaIndependent`), and Helly's selection
   principle establishing `isStatisticallyIndependent_of_forall_isKappaIndependent` and
   `isStatisticallyIndependent_iff_forall_isKappaIndependent`.

## Main declarations

- `tendsto_seqAvg_of_isKappaMeasurableSeq`,
  `tendsto_seqAvg_of_isKappaMeasurableSeq_of_lt_upper`,
  `tendsto_seqMarginalProd_eq_prod_riemannStieltjesIntegral`: Section 2 Weyl criterion
  (Equation `\label{wk}`) and marginal integral-product limit (Equation `\label{produktintegral}`).
- `exists_continuous_sandwich_indicator_Ico`,
  `seqJointAvg_sandwich_indicator_Ico`, `seqMarginalProd_sandwich_indicator_Ico`,
  `isKappaIndependent_of_isStatisticallyIndependent`: continuous indicator sandwiching
  (Equations `\label{chinerovnost}`--`\label{delta}`) and Theorem 1 `(i) => (ii)`.
- `tendsto_seqJointAvg_indicator_Ico_of_isKappaIndependent`,
  `tendsto_seqJointAvg_step_of_isKappaIndependent`,
  `tendsto_seqJointAvg_sub_seqMarginalProd_subseq_of_isKappaIndependent`,
  `isStatisticallyIndependent_of_forall_isKappaIndependent`,
  `isStatisticallyIndependent_iff_forall_isKappaIndependent`: step-function identity
  (Equation `\label{z1}`), subsequence limit (Equation `\label{LS}`), and Theorem 1 `(ii) <=> (i)`.

## Source correspondence

In `main.tex` (`arXiv:2411.02357v1`):
- Section 2, Equation `\label{wk}`: `tendsto_seqAvg_of_isKappaMeasurableSeq`,
  `tendsto_seqAvg_of_isKappaMeasurableSeq_of_lt_upper`.
- Section 2, Equation `\label{produktintegral}`:
  `tendsto_seqMarginalProd_eq_prod_riemannStieltjesIntegral`.
- Section 3, Theorem 1 `(i) => (ii)`, Equations `\label{chinerovnost}`, `\label{delta}`:
  `exists_continuous_sandwich_indicator_Ico`,
  `seqJointAvg_sandwich_indicator_Ico`, `seqMarginalProd_sandwich_indicator_Ico`,
  `isKappaIndependent_of_isStatisticallyIndependent`.
- Section 3, Theorem 1 `(ii) => (i)`, Equations `\label{z1}`,
  `\label{LS}`: `tendsto_seqJointAvg_indicator_Ico_of_isKappaIndependent`,
  `tendsto_seqJointAvg_step_of_isKappaIndependent`,
  `tendsto_seqJointAvg_sub_seqMarginalProd_subseq_of_isKappaIndependent`,
  `isStatisticallyIndependent_of_forall_isKappaIndependent`,
  `isStatisticallyIndependent_iff_forall_isKappaIndependent`.

## Formalization Notes

1. **Right-endpoint normalization in Equations `\label{wk}` and `\label{produktintegral}`**:
   Because $F(x) = d_\kappa(v^{-1}((-\infty, x)))$ uses the open lower ray $(-\infty, x)$, any mass
   of $v$ at the right endpoint $b$ is omitted from $F(b)$; hence $F(b) = 1$ (automatic whenever
   $b > \sup_{n \ge 1} v(n)$) is required in `tendsto_seqAvg_of_isKappaMeasurableSeq` and
   `tendsto_seqMarginalProd_eq_prod_riemannStieltjesIntegral`.
2. **Non-strict vs. strict inequality in Equation `\label{chinerovnost}`**: Section 3 writes
   $0 \le f_i < \mathcal{X}_{[a, x_i)} < \overline{f}_i$, which cannot hold where
   $\mathcal{X}_{[a, x_i)} = 0$; the intended sandwich is non-strict
   $0 \le f_i \le \mathcal{X}_{[a, x_i)} \le \overline{f}_i \le 1$
   (`exists_continuous_sandwich_indicator_Ico`).
-/

@[expose] public section

open Filter Real Set
open scoped Topology

namespace Papers.arxiv_2411_02357

open MeasureTheory

/-! ### Section 2: Weyl Criterion and Marginal Integral-Product Limit -/

private lemma tendsto_finset_sum_atTop {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {L : ι → ℝ}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (L i))) :
    Filter.Tendsto (fun N ↦ ∑ i ∈ s, f i N) Filter.atTop (nhds (∑ i ∈ s, L i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_finset_prod_atTop {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {L : ι → ℝ}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (L i))) :
    Filter.Tendsto (fun N ↦ ∏ i ∈ s, f i N) Filter.atTop (nhds (∏ i ∈ s, L i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma hasKappaDensity_preimage_singleton_right_zero {k : ℕ → ℕ} (hk : StrictMono k)
    {v : ℕ → ℝ} {a b : ℝ} (hv : IsKappaMeasurableSeq k v)
    (hv_mem : ∀ n ≥ 1, v n ∈ Set.Icc a b) (hFb : kappaDistFun k v b = 1) :
    HasKappaDensity k (v ⁻¹' {b}) 0 := by
  have hcompl := (hv.hasKappaDensity_Iio b).compl hk
  rw [hFb, sub_self] at hcompl
  refine hcompl.congr_of_ge_one fun n hn ↦ ?_
  have hle : v n ≤ b := (hv_mem n hn).2
  simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_Iio, not_lt, Set.mem_singleton_iff]
  exact ⟨fun hge ↦ le_antisymm hle hge, fun heq ↦ heq.ge⟩

/-- **Weyl criterion for $\kappa$-measurable sequences** (Equation `\label{wk}`): if $\kappa$ is
strictly increasing, $v$ is $\kappa$-measurable with $v(n) \in [a, b]$ for all $n \ge 1$ and
$F(b) = 1$ (so no asymptotic mass accumulates at $b$), and $f$ is Riemann--Stieltjes integrable
with respect to $F = \mathrm{kappaDistFun}\, k\, v$ on $[a, b]$, then
$\lim_{N \to \infty} k_N^{-1} \sum_{n=1}^{k_N} f(v(n)) = \int_a^b f(x)\,dF(x)$. -/
theorem tendsto_seqAvg_of_isKappaMeasurableSeq {k : ℕ → ℕ} (hk : StrictMono k)
    {v : ℕ → ℝ} {f : ℝ → ℝ} {a b : ℝ}
    (hv : IsKappaMeasurableSeq k v) (hv_mem : ∀ n ≥ 1, v n ∈ Set.Icc a b)
    (hFb : kappaDistFun k v b = 1)
    (hf : RiemannStieltjesIntegrableOn f (kappaDistFun k v) a b) :
    Filter.Tendsto
      (fun N : ℕ ↦ ((k N : ℝ))⁻¹ * ∑ n ∈ Finset.Icc 1 (k N), f (v n))
      Filter.atTop (nhds (riemannStieltjesIntegral f (kappaDistFun k v) a b)) := by
  have hab_lt : a < b := by
    by_contra hle
    have hba : b ≤ a := not_lt.mp hle
    have h0 := kappaDistFun_eq_zero_of_le k (fun n hn ↦ (hv_mem n hn).1) hba
    linarith
  let F : ℝ → ℝ := kappaDistFun k v
  have hF_mono : MonotoneOn F (Set.Icc a b) := hv.monotone_kappaDistFun.monotoneOn _
  have hfbdd := hf.isBoundedOnIcc
  obtain ⟨A, hA⟩ := hfbdd.bddBelow
  obtain ⟨B, hB⟩ := hfbdd.bddAbove
  let Mf : ℝ := max |A| |B|
  have hMf_nonneg : 0 ≤ Mf := by positivity
  have hMf_bound : ∀ x ∈ Set.Icc a b, |f x| ≤ Mf := fun x hx ↦ by
    have hlo : A ≤ f x := hA ⟨x, hx, rfl⟩
    have hhi : f x ≤ B := hB ⟨x, hx, rfl⟩
    exact abs_le.mpr ⟨by linarith [neg_abs_le A, le_max_left |A| |B|],
      by linarith [le_abs_self B, le_max_right |A| |B|]⟩
  have hsing : HasKappaDensity k (v ⁻¹' {b}) 0 :=
    hasKappaDensity_preimage_singleton_right_zero hk hv hv_mem hFb
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨P, hP_gap⟩ := hf.exists_subdivision_upper_sub_lower_lt hF_mono (half_pos hε)
  let mCell : Fin P.n → ℝ := fun j ↦ sInf (f '' Set.Icc (P.pts j.castSucc) (P.pts j.succ))
  let MCell : Fin P.n → ℝ := fun j ↦ sSup (f '' Set.Icc (P.pts j.castSucc) (P.pts j.succ))
  let lo : ℕ → ℝ := fun n ↦
    (∑ j : Fin P.n,
      (v ⁻¹' Set.Ico (P.pts j.castSucc) (P.pts j.succ)).indicator (fun _ ↦ mCell j) n) -
      Mf * (v ⁻¹' {b}).indicator (1 : ℕ → ℝ) n
  let hi : ℕ → ℝ := fun n ↦
    (∑ j : Fin P.n,
      (v ⁻¹' Set.Ico (P.pts j.castSucc) (P.pts j.succ)).indicator (fun _ ↦ MCell j) n) +
      Mf * (v ⁻¹' {b}).indicator (1 : ℕ → ℝ) n
  have hpointwise : ∀ n ≥ 1, lo n ≤ f (v n) ∧ f (v n) ≤ hi n := by
    intro n hn
    have hvn := hv_mem n hn
    rcases eq_or_lt_of_le hvn.2 with hvb | hvlt
    · have hnot : ∀ j : Fin P.n, n ∉ v ⁻¹' Set.Ico (P.pts j.castSucc) (P.pts j.succ) :=
        fun j hj ↦ by
          have hlt : v n < P.pts j.succ := hj.2
          have hle : P.pts j.succ ≤ b := (P.pts_mem_Icc j.succ).2
          linarith
      have hsum0 : ∀ w : Fin P.n → ℝ,
          (∑ j : Fin P.n,
            (v ⁻¹' Set.Ico (P.pts j.castSucc) (P.pts j.succ)).indicator (fun _ ↦ w j) n) = 0 :=
        fun w ↦ Finset.sum_eq_zero fun j _ ↦
          Set.indicator_of_notMem (hnot j) (fun _ ↦ w j)
      have hb_ind : (v ⁻¹' {b}).indicator (1 : ℕ → ℝ) n = 1 := by
        rw [Set.indicator_of_mem (Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr hvb)),
          Pi.one_apply]
      dsimp only [lo, hi]
      rw [hsum0, hsum0, hb_ind, mul_one, zero_sub, zero_add]
      exact abs_le.mp (hMf_bound (v n) hvn)
    · obtain ⟨r, hr, hruniq⟩ := P.isIntervalSubdivision.existsUnique_mem_Ico ⟨hvn.1, hvlt⟩
      have hb_ind : (v ⁻¹' {b}).indicator (1 : ℕ → ℝ) n = 0 :=
        Set.indicator_of_notMem (fun hb ↦ hvlt.ne hb) (1 : ℕ → ℝ)
      have hsum_eq : ∀ w : Fin P.n → ℝ,
          (∑ j : Fin P.n,
            (v ⁻¹' Set.Ico (P.pts j.castSucc) (P.pts j.succ)).indicator (fun _ ↦ w j) n) = w r := by
        intro w
        rw [Finset.sum_eq_single r]
        · exact Set.indicator_of_mem hr (fun _ ↦ w r)
        · intro j _ hjr
          exact Set.indicator_of_notMem (fun hj ↦ hjr (hruniq j hj)) (fun _ ↦ w j)
        · intro hr_abs; exact absurd (Finset.mem_univ r) hr_abs
      dsimp only [lo, hi]
      rw [hsum_eq mCell, hsum_eq MCell, hb_ind, mul_zero, sub_zero, add_zero]
      have hmem_cell : f (v n) ∈ f '' Set.Icc (P.pts r.castSucc) (P.pts r.succ) :=
        ⟨v n, Set.Ico_subset_Icc_self hr, rfl⟩
      exact ⟨csInf_le (P.bddBelow_cellImage hfbdd.bddBelow r) hmem_cell,
        le_csSup (P.bddAbove_cellImage hfbdd.bddAbove r) hmem_cell⟩
  have hlo_tendsto : Filter.Tendsto
      (fun N : ℕ ↦ ((k N : ℝ))⁻¹ * ∑ n ∈ Finset.Icc 1 (k N), lo n)
      Filter.atTop (nhds (P.lowerStieltjesSum f F)) := by
    have heq : (fun N : ℕ ↦ ((k N : ℝ))⁻¹ * ∑ n ∈ Finset.Icc 1 (k N), lo n) =
        fun N : ℕ ↦
          (∑ j : Fin P.n,
            mCell j * (((k N : ℝ))⁻¹ *
              ∑ n ∈ Finset.Icc 1 (k N),
                (v ⁻¹' Set.Ico (P.pts j.castSucc) (P.pts j.succ)).indicator (1 : ℕ → ℝ) n)) -
          Mf * (((k N : ℝ))⁻¹ *
            ∑ n ∈ Finset.Icc 1 (k N), (v ⁻¹' {b}).indicator (1 : ℕ → ℝ) n) := by
      ext N
      dsimp only [lo]
      rw [Finset.sum_sub_distrib, Finset.sum_comm, mul_sub, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hterm : (∑ n ∈ Finset.Icc 1 (k N),
            (v ⁻¹' Set.Ico (P.pts j.castSucc) (P.pts j.succ)).indicator (fun _ ↦ mCell j) n) =
            mCell j * ∑ n ∈ Finset.Icc 1 (k N),
              (v ⁻¹' Set.Ico (P.pts j.castSucc) (P.pts j.succ)).indicator (1 : ℕ → ℝ) n := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          by_cases hn : n ∈ v ⁻¹' Set.Ico (P.pts j.castSucc) (P.pts j.succ) <;> simp [hn]
        rw [hterm, mul_left_comm]
      · rw [← Finset.mul_sum, mul_left_comm]
    rw [heq, P.lowerStieltjesSum_def]
    have hsum_lim : Filter.Tendsto
        (fun N : ℕ ↦ ∑ j : Fin P.n,
          mCell j * (((k N : ℝ))⁻¹ *
            ∑ n ∈ Finset.Icc 1 (k N),
              (v ⁻¹' Set.Ico (P.pts j.castSucc) (P.pts j.succ)).indicator (1 : ℕ → ℝ) n))
        Filter.atTop
        (nhds (∑ j : Fin P.n, mCell j * (F (P.pts j.succ) - F (P.pts j.castSucc)))) := by
      refine tendsto_finset_sum_atTop Finset.univ fun j _ ↦ ?_
      have hd := hasKappaDensity_iff_tendsto_sum_indicator.mp
        (hv.hasKappaDensity_Ico (P.pts_castSucc_le_succ j))
      exact hd.const_mul (mCell j)
    have hsing_lim := (hasKappaDensity_iff_tendsto_sum_indicator.mp hsing).const_mul Mf
    simpa only [mul_zero, sub_zero] using hsum_lim.sub hsing_lim
  have hhi_tendsto : Filter.Tendsto
      (fun N : ℕ ↦ ((k N : ℝ))⁻¹ * ∑ n ∈ Finset.Icc 1 (k N), hi n)
      Filter.atTop (nhds (P.upperStieltjesSum f F)) := by
    have heq : (fun N : ℕ ↦ ((k N : ℝ))⁻¹ * ∑ n ∈ Finset.Icc 1 (k N), hi n) =
        fun N : ℕ ↦
          (∑ j : Fin P.n,
            MCell j * (((k N : ℝ))⁻¹ *
              ∑ n ∈ Finset.Icc 1 (k N),
                (v ⁻¹' Set.Ico (P.pts j.castSucc) (P.pts j.succ)).indicator (1 : ℕ → ℝ) n)) +
          Mf * (((k N : ℝ))⁻¹ *
            ∑ n ∈ Finset.Icc 1 (k N), (v ⁻¹' {b}).indicator (1 : ℕ → ℝ) n) := by
      ext N
      dsimp only [hi]
      rw [Finset.sum_add_distrib, Finset.sum_comm, mul_add, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hterm : (∑ n ∈ Finset.Icc 1 (k N),
            (v ⁻¹' Set.Ico (P.pts j.castSucc) (P.pts j.succ)).indicator (fun _ ↦ MCell j) n) =
            MCell j * ∑ n ∈ Finset.Icc 1 (k N),
              (v ⁻¹' Set.Ico (P.pts j.castSucc) (P.pts j.succ)).indicator (1 : ℕ → ℝ) n := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          by_cases hn : n ∈ v ⁻¹' Set.Ico (P.pts j.castSucc) (P.pts j.succ) <;> simp [hn]
        rw [hterm, mul_left_comm]
      · rw [← Finset.mul_sum, mul_left_comm]
    rw [heq, P.upperStieltjesSum_def]
    have hsum_lim : Filter.Tendsto
        (fun N : ℕ ↦ ∑ j : Fin P.n,
          MCell j * (((k N : ℝ))⁻¹ *
            ∑ n ∈ Finset.Icc 1 (k N),
              (v ⁻¹' Set.Ico (P.pts j.castSucc) (P.pts j.succ)).indicator (1 : ℕ → ℝ) n))
        Filter.atTop
        (nhds (∑ j : Fin P.n, MCell j * (F (P.pts j.succ) - F (P.pts j.castSucc)))) := by
      refine tendsto_finset_sum_atTop Finset.univ fun j _ ↦ ?_
      have hd := hasKappaDensity_iff_tendsto_sum_indicator.mp
        (hv.hasKappaDensity_Ico (P.pts_castSucc_le_succ j))
      exact hd.const_mul (MCell j)
    have hsing_lim := (hasKappaDensity_iff_tendsto_sum_indicator.mp hsing).const_mul Mf
    simpa only [mul_zero, add_zero] using hsum_lim.add hsing_lim
  let η : ℝ := (ε - (P.upperStieltjesSum f F - P.lowerStieltjesSum f F)) / 2
  have hη : 0 < η := by dsimp [η]; linarith
  have hI_lo : P.lowerStieltjesSum f F ≤ riemannStieltjesIntegral f F a b :=
    hf.lowerStieltjesSum_le_riemannStieltjesIntegral hF_mono P
  have hI_hi : riemannStieltjesIntegral f F a b ≤ P.upperStieltjesSum f F :=
    hf.riemannStieltjesIntegral_le_upperStieltjesSum hF_mono P
  filter_upwards [Metric.tendsto_nhds.mp hlo_tendsto η hη,
    Metric.tendsto_nhds.mp hhi_tendsto η hη] with N hN_lo hN_hi
  rw [Real.dist_eq] at hN_lo hN_hi ⊢
  have havg_lo : ((k N : ℝ))⁻¹ * ∑ n ∈ Finset.Icc 1 (k N), lo n ≤
      ((k N : ℝ))⁻¹ * ∑ n ∈ Finset.Icc 1 (k N), f (v n) :=
    mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun n hn ↦ (hpointwise n (Finset.mem_Icc.mp hn).1).1)
      (inv_nonneg.mpr (Nat.cast_nonneg _))
  have havg_hi : ((k N : ℝ))⁻¹ * ∑ n ∈ Finset.Icc 1 (k N), f (v n) ≤
      ((k N : ℝ))⁻¹ * ∑ n ∈ Finset.Icc 1 (k N), hi n :=
    mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun n hn ↦ (hpointwise n (Finset.mem_Icc.mp hn).1).2)
      (inv_nonneg.mpr (Nat.cast_nonneg _))
  have hlo_gt : P.lowerStieltjesSum f F - η <
      ((k N : ℝ))⁻¹ * ∑ n ∈ Finset.Icc 1 (k N), lo n := by
    linarith [(abs_lt.mp hN_lo).1]
  have hhi_lt : ((k N : ℝ))⁻¹ * ∑ n ∈ Finset.Icc 1 (k N), hi n <
      P.upperStieltjesSum f F + η := by
    linarith [(abs_lt.mp hN_hi).2]
  rw [abs_lt]
  constructor <;> dsimp [η] at hlo_gt hhi_lt ⊢ <;> linarith

/-- Corollary of `tendsto_seqAvg_of_isKappaMeasurableSeq` when $v(n) \in [a, c]$ with $c < b$:
then $F(b) = 1$ holds automatically, so $\frac{1}{k_N} \sum_{n=1}^{k_N} f(v(n)) \to
\int_a^b f(x)\,dF(x)$ without an explicit endpoint hypothesis. -/
theorem tendsto_seqAvg_of_isKappaMeasurableSeq_of_lt_upper {k : ℕ → ℕ} (hk : StrictMono k)
    {v : ℕ → ℝ} {f : ℝ → ℝ} {a c b : ℝ} (hcb : c < b)
    (hv : IsKappaMeasurableSeq k v) (hv_mem : ∀ n ≥ 1, v n ∈ Set.Icc a c)
    (hf : RiemannStieltjesIntegrableOn f (kappaDistFun k v) a b) :
    Filter.Tendsto
      (fun N : ℕ ↦ ((k N : ℝ))⁻¹ * ∑ n ∈ Finset.Icc 1 (k N), f (v n))
      Filter.atTop (nhds (riemannStieltjesIntegral f (kappaDistFun k v) a b)) :=
  tendsto_seqAvg_of_isKappaMeasurableSeq hk hv
    (fun n hn ↦ ⟨(hv_mem n hn).1, (hv_mem n hn).2.trans hcb.le⟩)
    (kappaDistFun_eq_one_of_forall_lt hk fun n hn ↦ (hv_mem n hn).2.trans_lt hcb) hf

/-- **Marginal Riemann--Stieltjes integral-product limit** (Equation `\label{produktintegral}`):
if each $v_i$ ($i = 1, \dots, m$) is $\kappa$-measurable in $[a, b]$ with $F_i(b) = 1$ and each
$h_i$ is Riemann--Stieltjes integrable with respect to $F_i$ on $[a, b]$, then
$\lim_{N \to \infty} \delta_{k_N}(h_1, \dots, h_m) = \prod_{i=1}^m \int_a^b h_i(x)\,dF_i(x)$. -/
theorem tendsto_seqMarginalProd_eq_prod_riemannStieltjesIntegral {m : ℕ} {k : ℕ → ℕ}
    (hk : StrictMono k) {v : Fin m → ℕ → ℝ} {h : Fin m → ℝ → ℝ} {a b : ℝ}
    (hv : ∀ i : Fin m, IsKappaMeasurableSeq k (v i))
    (hv_mem : ∀ i : Fin m, ∀ n ≥ 1, v i n ∈ Set.Icc a b)
    (hFb : ∀ i : Fin m, kappaDistFun k (v i) b = 1)
    (hh : ∀ i : Fin m, RiemannStieltjesIntegrableOn (h i) (kappaDistFun k (v i)) a b) :
    Filter.Tendsto (fun N : ℕ ↦ seqMarginalProd v h (k N)) Filter.atTop
      (nhds (∏ i : Fin m, riemannStieltjesIntegral (h i) (kappaDistFun k (v i)) a b)) := by
  simp only [seqMarginalProd_def]
  exact tendsto_finset_prod_atTop Finset.univ fun i _ ↦
    tendsto_seqAvg_of_isKappaMeasurableSeq hk (hv i) (hv_mem i) (hFb i) (hh i)

/-! ### Section 3, Theorem 1 `(i) => (ii)`: Continuous Sandwiching and $\kappa$-Independence -/

private noncomputable def rampUp (u w x : ℝ) : ℝ :=
  max 0 (min 1 ((x - u) / (w - u)))

private noncomputable def rampDown (u w x : ℝ) : ℝ :=
  max 0 (min 1 ((w - x) / (w - u)))

private lemma continuous_rampUp (u w : ℝ) : Continuous (rampUp u w) :=
  continuous_const.max (continuous_const.min ((continuous_id.sub continuous_const).div_const _))

private lemma continuous_rampDown (u w : ℝ) : Continuous (rampDown u w) :=
  continuous_const.max (continuous_const.min ((continuous_const.sub continuous_id).div_const _))

private lemma rampUp_nonneg (u w x : ℝ) : 0 ≤ rampUp u w x :=
  le_max_left _ _

private lemma rampUp_le_one (u w x : ℝ) : rampUp u w x ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

private lemma rampUp_eq_zero_of_le {u w x : ℝ} (huw : u < w) (hxu : x ≤ u) :
    rampUp u w x = 0 := by
  dsimp only [rampUp]
  have hle : (x - u) / (w - u) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  exact max_eq_left ((min_le_right _ _).trans hle)

private lemma rampUp_eq_one_of_ge {u w x : ℝ} (huw : u < w) (hwx : w ≤ x) :
    rampUp u w x = 1 := by
  dsimp only [rampUp]
  have hge : 1 ≤ (x - u) / (w - u) := (one_le_div (by linarith)).mpr (by linarith)
  rw [min_eq_left hge, max_eq_right zero_le_one]

private lemma rampDown_nonneg (u w x : ℝ) : 0 ≤ rampDown u w x :=
  le_max_left _ _

private lemma rampDown_le_one (u w x : ℝ) : rampDown u w x ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

private lemma rampDown_eq_one_of_le {u w x : ℝ} (huw : u < w) (hxu : x ≤ u) :
    rampDown u w x = 1 := by
  dsimp only [rampDown]
  have hge : 1 ≤ (w - x) / (w - u) := (one_le_div (by linarith)).mpr (by linarith)
  rw [min_eq_left hge, max_eq_right zero_le_one]

private lemma rampDown_eq_zero_of_ge {u w x : ℝ} (huw : u < w) (hwx : w ≤ x) :
    rampDown u w x = 0 := by
  dsimp only [rampDown]
  have hle : (w - x) / (w - u) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  exact max_eq_left ((min_le_right _ _).trans hle)

private lemma continuousAt_of_eventually_eq_zero {F : ℝ → ℝ} {c z : ℝ}
    (hF : ∀ t < c, F t = 0) (hz : z < c) : ContinuousAt F z := by
  refine (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (0 : ℝ)) z).congr ?_
  filter_upwards [Iio_mem_nhds hz] with t ht
  exact (hF t (Set.mem_Iio.mp ht)).symm

/-- **Continuous piecewise-linear sandwiching of $\mathbf{1}_{[a, y)}$** (Equations
`\label{chinerovnost}` and `\label{chiepsilon}`): given $a < b$, a monotone nondecreasing
$F : \mathbb{R} \to \mathbb{R}$ with $F = 0$ on $(-\infty, a + 1/2)$, a continuity point
$y \in (a, b]$ of $F$, and $\varepsilon > 0$, there exist continuous functions
$f_{\mathrm{lo}}, f_{\mathrm{hi}} : \mathbb{R} \to \mathbb{R}$ with
$0 \le f_{\mathrm{lo}} \le \mathbf{1}_{[a, y)} \le f_{\mathrm{hi}} \le 1$ everywhere and
$\int_{a-1}^{b+1} f_{\mathrm{hi}}\,dF - \int_{a-1}^{b+1} f_{\mathrm{lo}}\,dF \le \varepsilon$. -/
theorem exists_continuous_sandwich_indicator_Ico {F : ℝ → ℝ} {a b y ε : ℝ}
    (hF_mono : Monotone F) (hF_left : ∀ z < a + 1 / 2, F z = 0)
    (hy : y ∈ Set.Ioc a b) (hFy : ContinuousAt F y) (hε : 0 < ε) :
    ∃ f_lo f_hi : ℝ → ℝ,
      Continuous f_lo ∧ Continuous f_hi ∧
      (∀ x : ℝ, 0 ≤ f_lo x ∧ f_lo x ≤ (Set.Ico a y).indicator (1 : ℝ → ℝ) x ∧
        (Set.Ico a y).indicator (1 : ℝ → ℝ) x ≤ f_hi x ∧ f_hi x ≤ 1) ∧
      riemannStieltjesIntegral f_hi F (a - 1) (b + 1) -
        riemannStieltjesIntegral f_lo F (a - 1) (b + 1) ≤ ε := by
  let u₁ : ℝ := a + min (1 / 4) ((y - a) / 2)
  have ha_u₁ : a < u₁ := by
    dsimp [u₁]
    have : 0 < min (1 / 4 : ℝ) ((y - a) / 2) := lt_min (by norm_num) (by linarith [hy.1])
    linarith
  have hu₁_y : u₁ < y := by
    dsimp [u₁]; linarith [min_le_right (1 / 4 : ℝ) ((y - a) / 2), hy.1]
  have hu₁_left : u₁ < a + 1 / 2 := by
    dsimp [u₁]; linarith [min_le_left (1 / 4 : ℝ) ((y - a) / 2)]
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hFy (ε / 2) (half_pos hε)
  have hdense : Dense (⋂ _ : Unit, {z : ℝ | ContinuousAt F z}) :=
    dense_iInter_continuousAt_of_monotone fun _ ↦ hF_mono
  have hI_lo_ne : (Set.Ioo (max u₁ (y - δ)) y).Nonempty :=
    Set.nonempty_Ioo.mpr (max_lt hu₁_y (by linarith))
  obtain ⟨u₂, hu₂_mem, hu₂_cont_mem⟩ :=
    Dense.inter_open_nonempty hdense _ isOpen_Ioo hI_lo_ne
  have hu₂_cont : ContinuousAt F u₂ := Set.mem_iInter.mp hu₂_cont_mem ()
  have hu₁_u₂ : u₁ < u₂ := (le_max_left _ _).trans_lt hu₂_mem.1
  have hu₂_y : u₂ < y := hu₂_mem.2
  have hu₂_dist : dist u₂ y < δ := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hu₂_y)]
    linarith [(le_max_right u₁ (y - δ)).trans_lt hu₂_mem.1]
  have hI_hi_ne : (Set.Ioo y (min (b + 1) (y + δ))).Nonempty :=
    Set.nonempty_Ioo.mpr (lt_min (by linarith [hy.2]) (by linarith))
  obtain ⟨w, hw_mem, hw_cont_mem⟩ :=
    Dense.inter_open_nonempty hdense _ isOpen_Ioo hI_hi_ne
  have hw_cont : ContinuousAt F w := Set.mem_iInter.mp hw_cont_mem ()
  have hy_w : y < w := hw_mem.1
  have hw_b1 : w < b + 1 := hw_mem.2.trans_le (min_le_left _ _)
  have hw_dist : dist w y < δ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hy_w)]
    linarith [hw_mem.2.trans_le (min_le_right (b + 1) (y + δ))]
  let f_lo : ℝ → ℝ := fun x ↦ min (rampUp a u₁ x) (rampDown u₂ y x)
  let f_hi : ℝ → ℝ := fun x ↦ min (rampUp (a - 1) a x) (rampDown y w x)
  have hf_lo_cont : Continuous f_lo := (continuous_rampUp a u₁).min (continuous_rampDown u₂ y)
  have hf_hi_cont : Continuous f_hi := (continuous_rampUp (a - 1) a).min (continuous_rampDown y w)
  have hpointwise : ∀ x : ℝ, 0 ≤ f_lo x ∧ f_lo x ≤ (Set.Ico a y).indicator (1 : ℝ → ℝ) x ∧
      (Set.Ico a y).indicator (1 : ℝ → ℝ) x ≤ f_hi x ∧ f_hi x ≤ 1 := by
    intro x
    have h0_lo : 0 ≤ f_lo x := le_min (rampUp_nonneg a u₁ x) (rampDown_nonneg u₂ y x)
    have hhi_1 : f_hi x ≤ 1 := (min_le_left _ _).trans (rampUp_le_one (a - 1) a x)
    by_cases hx : x ∈ Set.Ico a y
    · rw [Set.indicator_of_mem hx, Pi.one_apply]
      have hlo_1 : f_lo x ≤ 1 := (min_le_left _ _).trans (rampUp_le_one a u₁ x)
      have h1_hi : 1 ≤ f_hi x := le_min
        (rampUp_eq_one_of_ge (by linarith : a - 1 < a) hx.1).ge
        (rampDown_eq_one_of_le hy_w hx.2.le).ge
      exact ⟨h0_lo, hlo_1, h1_hi, hhi_1⟩
    · rw [Set.indicator_of_notMem hx]
      have h0_hi : 0 ≤ f_hi x := le_min (rampUp_nonneg (a - 1) a x) (rampDown_nonneg y w x)
      have hlo_0 : f_lo x ≤ 0 := by
        simp only [Set.mem_Ico, not_and, not_lt] at hx
        by_cases hxa : x < a
        · exact (min_le_left _ _).trans (rampUp_eq_zero_of_le ha_u₁ hxa.le).le
        · exact (min_le_right _ _).trans (rampDown_eq_zero_of_ge hu₂_y (hx (not_lt.mp hxa))).le
      exact ⟨h0_lo, hlo_0, h0_hi, hhi_1⟩
  have hsub_lo : ∀ x ∈ Set.Icc (a - 1) (b + 1),
      (Set.Ico u₁ u₂).indicator (1 : ℝ → ℝ) x ≤ f_lo x := by
    intro x _
    by_cases hx : x ∈ Set.Ico u₁ u₂
    · rw [Set.indicator_of_mem hx, Pi.one_apply]
      exact le_min (rampUp_eq_one_of_ge ha_u₁ hx.1).ge (rampDown_eq_one_of_le hu₂_y hx.2.le).ge
    · rw [Set.indicator_of_notMem hx]
      exact (hpointwise x).1
  have hsub_hi : ∀ x ∈ Set.Icc (a - 1) (b + 1),
      f_hi x ≤ (Set.Ico (a - 1) w).indicator (1 : ℝ → ℝ) x := by
    intro x _
    by_cases hx : x ∈ Set.Ico (a - 1) w
    · rw [Set.indicator_of_mem hx, Pi.one_apply]
      exact (hpointwise x).2.2.2
    · rw [Set.indicator_of_notMem hx]
      simp only [Set.mem_Ico, not_and, not_lt] at hx
      by_cases hxa : x < a - 1
      · exact (min_le_left _ _).trans (rampUp_eq_zero_of_le (by linarith) hxa.le).le
      · exact (min_le_right _ _).trans (rampDown_eq_zero_of_ge hy_w (hx (not_lt.mp hxa))).le
  have hab1 : a - 1 ≤ b + 1 := by linarith
  have hF_monoOn : MonotoneOn F (Set.Icc (a - 1) (b + 1)) := hF_mono.monotoneOn _
  have hint_lo := hf_lo_cont.riemannStieltjesIntegrableOn_of_monotone hab1 hF_mono
  have hint_hi := hf_hi_cont.riemannStieltjesIntegrableOn_of_monotone hab1 hF_mono
  have hu₁_cont : ContinuousAt F u₁ := continuousAt_of_eventually_eq_zero hF_left hu₁_left
  have hint_ind_lo : RiemannStieltjesIntegrableOn ((Set.Ico u₁ u₂).indicator (1 : ℝ → ℝ)) F
      (a - 1) (b + 1) :=
    riemannStieltjesIntegrableOn_indicator_Ico (by linarith) hu₁_u₂.le (by linarith)
      hF_monoOn hu₁_cont.continuousWithinAt hu₂_cont.continuousWithinAt
  have hint_ind_hi : RiemannStieltjesIntegrableOn ((Set.Ico (a - 1) w).indicator (1 : ℝ → ℝ)) F
      (a - 1) (b + 1) :=
    riemannStieltjesIntegrableOn_indicator_Ico_left (by linarith) ⟨by linarith, hw_b1.le⟩
      hF_monoOn hw_cont.continuousWithinAt
  have heq_ind_lo : riemannStieltjesIntegral ((Set.Ico u₁ u₂).indicator (1 : ℝ → ℝ)) F
      (a - 1) (b + 1) = F u₂ := by
    rw [riemannStieltjesIntegral_indicator_Ico (by linarith) hu₁_u₂.le (by linarith)
      hF_monoOn hu₁_cont.continuousWithinAt hu₂_cont.continuousWithinAt,
      hF_left u₁ hu₁_left, sub_zero]
  have heq_ind_hi : riemannStieltjesIntegral ((Set.Ico (a - 1) w).indicator (1 : ℝ → ℝ)) F
      (a - 1) (b + 1) = F w := by
    rw [riemannStieltjesIntegral_indicator_Ico_left (by linarith) ⟨by linarith, hw_b1.le⟩
      hF_monoOn hw_cont.continuousWithinAt,
      hF_left (a - 1) (by linarith only [show (-1 : ℝ) < 1 / 2 by norm_num]), sub_zero]
  have hle_lo : F u₂ ≤ riemannStieltjesIntegral f_lo F (a - 1) (b + 1) :=
    heq_ind_lo ▸ riemannStieltjesIntegral_mono hint_ind_lo hint_lo hF_monoOn hsub_lo
  have hle_hi : riemannStieltjesIntegral f_hi F (a - 1) (b + 1) ≤ F w :=
    heq_ind_hi ▸ riemannStieltjesIntegral_mono hint_hi hint_ind_hi hF_monoOn hsub_hi
  have hFu₂ : |F u₂ - F y| < ε / 2 := Real.dist_eq _ _ ▸ hball hu₂_dist
  have hFw : |F w - F y| < ε / 2 := Real.dist_eq _ _ ▸ hball hw_dist
  refine ⟨f_lo, f_hi, hf_lo_cont, hf_hi_cont, hpointwise, ?_⟩
  linarith [(abs_lt.mp hFu₂).1, (abs_lt.mp hFw).2]

/-- Joint empirical average sandwiching (Equation `\label{Delta}`): if
$0 \le f_{\mathrm{lo}, i} \le \mathbf{1}_{[a, y_i)} \le f_{\mathrm{hi}, i}$, then
$\Delta_N(f_{\mathrm{lo}}) \le N^{-1} \sum_{n=1}^N \mathbf{1}_S(n) \le \Delta_N(f_{\mathrm{hi}})$
where $S = \bigcap_i v_i^{-1}([a, y_i))$. -/
theorem seqJointAvg_sandwich_indicator_Ico {m : ℕ} (v : Fin m → ℕ → ℝ) (a : ℝ) (y : Fin m → ℝ)
    {f_lo f_hi : Fin m → ℝ → ℝ}
    (hsand : ∀ i x, 0 ≤ f_lo i x ∧ f_lo i x ≤ (Set.Ico a (y i)).indicator (1 : ℝ → ℝ) x ∧
      (Set.Ico a (y i)).indicator (1 : ℝ → ℝ) x ≤ f_hi i x)
    (N : ℕ) :
    seqJointAvg v f_lo N ≤
      (N : ℝ)⁻¹ *
        ∑ n ∈ Finset.Icc 1 N,
          (⋂ i : Fin m, (v i) ⁻¹' Set.Ico a (y i)).indicator (1 : ℕ → ℝ) n ∧
    (N : ℝ)⁻¹ *
      ∑ n ∈ Finset.Icc 1 N,
        (⋂ i : Fin m, (v i) ⁻¹' Set.Ico a (y i)).indicator (1 : ℕ → ℝ) n ≤
      seqJointAvg v f_hi N := by
  rw [← seqJointAvg_indicator_Ico_eq v a y N]
  refine ⟨seqJointAvg_mono fun i n _ ↦ ⟨(hsand i (v i n)).1, (hsand i (v i n)).2.1⟩,
    seqJointAvg_mono fun i n _ ↦ ⟨(hsand i (v i n)).1.trans (hsand i (v i n)).2.1,
      (hsand i (v i n)).2.2⟩⟩

/-- Marginal empirical product sandwiching (Equation `\label{delta}`): if
$0 \le f_{\mathrm{lo}, i} \le \mathbf{1}_{[a, y_i)} \le f_{\mathrm{hi}, i}$, then
$\delta_N(f_{\mathrm{lo}}) \le \delta_N(\mathbf{1}_{[a, y)}) \le \delta_N(f_{\mathrm{hi}})$. -/
theorem seqMarginalProd_sandwich_indicator_Ico {m : ℕ} (v : Fin m → ℕ → ℝ) (a : ℝ) (y : Fin m → ℝ)
    {f_lo f_hi : Fin m → ℝ → ℝ}
    (hsand : ∀ i x, 0 ≤ f_lo i x ∧ f_lo i x ≤ (Set.Ico a (y i)).indicator (1 : ℝ → ℝ) x ∧
      (Set.Ico a (y i)).indicator (1 : ℝ → ℝ) x ≤ f_hi i x)
    (N : ℕ) :
    seqMarginalProd v f_lo N ≤
      seqMarginalProd v (fun i ↦ (Set.Ico a (y i)).indicator (1 : ℝ → ℝ)) N ∧
    seqMarginalProd v (fun i ↦ (Set.Ico a (y i)).indicator (1 : ℝ → ℝ)) N ≤
      seqMarginalProd v f_hi N :=
  ⟨seqMarginalProd_mono fun i n _ ↦ ⟨(hsand i (v i n)).1, (hsand i (v i n)).2.1⟩,
    seqMarginalProd_mono fun i n _ ↦ ⟨(hsand i (v i n)).1.trans (hsand i (v i n)).2.1,
      (hsand i (v i n)).2.2⟩⟩

private lemma prod_add_sub_prod_le {ι : Type*} (s : Finset ι) {α : ι → ℝ} {η : ℝ}
    (hα0 : ∀ i ∈ s, 0 ≤ α i) (hα1 : ∀ i ∈ s, α i ≤ 1) (hη : 0 ≤ η) :
    (∏ i ∈ s, (α i + η)) - ∏ i ∈ s, α i ≤ (1 + η) ^ s.card - 1 := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s has ih =>
    rw [Finset.prod_cons, Finset.prod_cons, Finset.card_cons, pow_succ']
    have ha0 : 0 ≤ α a := hα0 a (Finset.mem_cons_self a s)
    have ha1 : α a ≤ 1 := hα1 a (Finset.mem_cons_self a s)
    have hs0 : ∀ i ∈ s, 0 ≤ α i := fun i hi ↦ hα0 i (Finset.mem_cons_of_mem hi)
    have hs1 : ∀ i ∈ s, α i ≤ 1 := fun i hi ↦ hα1 i (Finset.mem_cons_of_mem hi)
    have hprod_le : (∏ i ∈ s, (α i + η)) ≤ (1 + η) ^ s.card := by
      calc (∏ i ∈ s, (α i + η)) ≤ ∏ _i ∈ s, (1 + η) :=
            Finset.prod_le_prod₀ (fun i hi ↦ add_nonneg (hs0 i hi) hη)
              (fun i hi ↦ add_le_add_left (hs1 i hi) η)
        _ = (1 + η) ^ s.card := by rw [Finset.prod_const, Finset.card_def]
    have hdiff_nonneg : 0 ≤ (∏ i ∈ s, (α i + η)) - ∏ i ∈ s, α i :=
      sub_nonneg.mpr (Finset.prod_le_prod₀ hs0 fun i hi ↦ le_add_of_nonneg_right hη)
    have h1 : α a * ((∏ i ∈ s, (α i + η)) - ∏ i ∈ s, α i) ≤ 1 * ((1 + η) ^ s.card - 1) :=
      mul_le_mul ha1 (ih hs0 hs1) hdiff_nonneg zero_le_one
    have h2 : η * ∏ i ∈ s, (α i + η) ≤ η * (1 + η) ^ s.card :=
      mul_le_mul_of_nonneg_left hprod_le hη
    linarith

private lemma exists_uniform_box {m : ℕ} {v : Fin m → ℕ → ℝ}
    (hbdd : ∀ i : Fin m, Bornology.IsBounded (Set.range (v i))) :
    ∃ a b : ℝ, a < b ∧ ∀ i : Fin m, ∀ n : ℕ, v i n ∈ Set.Icc (a + 1) (b - 1) := by
  have hex : ∀ i : Fin m, ∃ R : ℝ, 0 ≤ R ∧ ∀ n, v i n ∈ Set.Icc (-R) R := fun i ↦ by
    obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp (hbdd i)
    refine ⟨max R 0, le_max_right R 0, fun n ↦ ?_⟩
    have hmem : v i n ∈ Metric.closedBall (0 : ℝ) R := hR ⟨n, rfl⟩
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem
    exact abs_le.mp (hmem.trans (le_max_left R 0))
  choose R hR0 hvR using hex
  let B : ℝ := ∑ i : Fin m, R i
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun i _ ↦ hR0 i
  refine ⟨-B - 1, B + 1, by linarith, fun i n ↦ ?_⟩
  have hi : R i ≤ B := Finset.single_le_sum (fun j _ ↦ hR0 j) (Finset.mem_univ i)
  exact ⟨by linarith [(hvR i n).1], by linarith [(hvR i n).2]⟩

/-- **Theorem 1 `(i) => (ii)`**: if $v_1, \dots, v_m$ are bounded and statistically independent,
then they are $\kappa$-independent for every strictly increasing $\kappa$ along which they are
$\kappa$-measurable. -/
theorem isKappaIndependent_of_isStatisticallyIndependent {m : ℕ} {v : Fin m → ℕ → ℝ}
    (hbdd : ∀ i : Fin m, Bornology.IsBounded (Set.range (v i)))
    (hsi : IsStatisticallyIndependent v) {k : ℕ → ℕ} (hk : StrictMono k)
    (hv : ∀ i : Fin m, IsKappaMeasurableSeq k (v i)) :
    IsKappaIndependent k v := by
  rw [isKappaIndependent_iff]
  intro x hcont
  obtain ⟨a, b, hab, hv_box⟩ := exists_uniform_box hbdd
  let F : Fin m → ℝ → ℝ := fun i ↦ kappaDistFun k (v i)
  have hF_left : ∀ i z, z < a + 1 / 2 → F i z = 0 := fun i z hz ↦
    kappaDistFun_eq_zero_of_le k (fun n _ ↦ (hv_box i n).1) (by linarith)
  have hF_right : ∀ i z, z > b - 1 / 2 → F i z = 1 := fun i z hz ↦
    kappaDistFun_eq_one_of_forall_lt hk fun n _ ↦ by linarith [(hv_box i n).2]
  by_cases hlow : ∃ i : Fin m, x i ≤ a
  · obtain ⟨i₀, hi₀⟩ := hlow
    have hF0 : F i₀ (x i₀) = 0 :=
      kappaDistFun_eq_zero_of_le k (fun n _ ↦ (hv_box i₀ n).1) (by linarith)
    rw [Finset.prod_eq_zero (Finset.mem_univ i₀) hF0]
    refine (hasKappaDensity_empty k).congr_of_ge_one fun n _ ↦ ?_
    simp only [Set.mem_empty_iff_false, Set.mem_iInter, Set.mem_preimage, Set.mem_Iio,
      false_iff, not_forall, not_lt]
    exact ⟨i₀, by linarith [(hv_box i₀ n).1]⟩
  · push Not at hlow
    let y : Fin m → ℝ := fun i ↦ min (x i) b
    have hy_mem : ∀ i : Fin m, y i ∈ Set.Ioc a b := fun i ↦
      ⟨lt_min (hlow i) hab, min_le_right _ _⟩
    have hy_cont : ∀ i : Fin m, ContinuousAt (F i) (y i) := fun i ↦ by
      rcases le_or_gt (x i) b with hxb | hbx
      · simpa only [y, min_eq_left hxb] using hcont i
      · rw [show y i = b from min_eq_right hbx.le]
        refine (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (1 : ℝ)) b).congr ?_
        filter_upwards [Ioi_mem_nhds (by linarith : b - 1 / 2 < b)] with z hz
        exact (hF_right i z (Set.mem_Ioi.mp hz)).symm
    have hF_yx : ∀ i : Fin m, F i (y i) = F i (x i) := fun i ↦ by
      rcases le_or_gt (x i) b with hxb | hbx
      · simp [y, min_eq_left hxb]
      · rw [show y i = b from min_eq_right hbx.le, hF_right i b (by linarith),
          hF_right i (x i) (by linarith)]
    have hprod_eq : (∏ i : Fin m, F i (y i)) = ∏ i : Fin m, F i (x i) :=
      Finset.prod_congr rfl fun i _ ↦ hF_yx i
    rw [← hprod_eq]
    refine ((hasKappaDensity_iff_tendsto_sum_indicator
      (S := ⋂ i : Fin m, (v i) ⁻¹' Set.Ico a (y i))).mpr ?_).congr_of_ge_one fun n _ ↦ ?_
    swap
    · simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_Ico, Set.mem_Iio, y, lt_min_iff]
      refine forall_congr' fun i ↦ ?_
      have h1 : a ≤ v i n := by linarith [(hv_box i n).1]
      have h2 : v i n < b := by linarith [(hv_box i n).2]
      exact ⟨fun ⟨_, hlt, _⟩ ↦ hlt, fun hlt ↦ ⟨h1, hlt, h2⟩⟩
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hpoly_cont : ContinuousAt (fun t : ℝ ↦ (1 + t) ^ m - 1) 0 :=
      ((continuous_const.add continuous_id).pow m).sub continuous_const |>.continuousAt
    have hpoly_0 : (1 + (0 : ℝ)) ^ m - 1 < ε / 2 := by norm_num; linarith
    obtain ⟨δη, hδη, hpoly_lt⟩ := Metric.continuousAt_iff.mp hpoly_cont
      (ε / 2 - ((1 + (0 : ℝ)) ^ m - 1)) (by linarith)
    let η : ℝ := min 1 (δη / 2)
    have hη_pos : 0 < η := lt_min zero_lt_one (half_pos hδη)
    have hη_poly : (1 + η) ^ m - 1 < ε / 2 := by
      have hdist : dist η 0 < δη := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hη_pos]; linarith [min_le_right 1 (δη / 2)]
      have hlt := hpoly_lt hdist
      rw [Real.dist_eq] at hlt
      linarith [(abs_lt.mp hlt).2]
    have hex_sand : ∀ i : Fin m, ∃ f_lo f_hi : ℝ → ℝ,
        Continuous f_lo ∧ Continuous f_hi ∧
        (∀ z : ℝ, 0 ≤ f_lo z ∧ f_lo z ≤ (Set.Ico a (y i)).indicator (1 : ℝ → ℝ) z ∧
          (Set.Ico a (y i)).indicator (1 : ℝ → ℝ) z ≤ f_hi z ∧ f_hi z ≤ 1) ∧
        riemannStieltjesIntegral f_hi (F i) (a - 1) (b + 1) -
          riemannStieltjesIntegral f_lo (F i) (a - 1) (b + 1) ≤ η := fun i ↦
      exists_continuous_sandwich_indicator_Ico (hv i).monotone_kappaDistFun
        (hF_left i) (hy_mem i) (hy_cont i) hη_pos
    choose f_lo f_hi hf_lo_cont hf_hi_cont hsand hint_gap using hex_sand
    have hab1 : a - 1 ≤ b + 1 := by linarith
    have hF_monoOn : ∀ i : Fin m, MonotoneOn (F i) (Set.Icc (a - 1) (b + 1)) := fun i ↦
      (hv i).monotone_kappaDistFun.monotoneOn _
    have hint_ind : ∀ i : Fin m,
        RiemannStieltjesIntegrableOn ((Set.Ico a (y i)).indicator (1 : ℝ → ℝ)) (F i)
          (a - 1) (b + 1) := fun i ↦
      riemannStieltjesIntegrableOn_indicator_Ico (by linarith [(hy_mem i).1]) (hy_mem i).1.le
        (by linarith [(hy_mem i).2]) (hF_monoOn i)
        (continuousAt_of_eventually_eq_zero (hF_left i) (by linarith)).continuousWithinAt
        (hy_cont i).continuousWithinAt
    have heq_ind : ∀ i : Fin m,
        riemannStieltjesIntegral ((Set.Ico a (y i)).indicator (1 : ℝ → ℝ)) (F i)
          (a - 1) (b + 1) = F i (y i) := fun i ↦ by
      rw [riemannStieltjesIntegral_indicator_Ico (by linarith [(hy_mem i).1]) (hy_mem i).1.le
        (by linarith [(hy_mem i).2]) (hF_monoOn i)
        (continuousAt_of_eventually_eq_zero (hF_left i) (by linarith)).continuousWithinAt
        (hy_cont i).continuousWithinAt, hF_left i a (by linarith), sub_zero]
    have hint_lo_i : ∀ i : Fin m, RiemannStieltjesIntegrableOn (f_lo i) (F i) (a - 1) (b + 1) :=
      fun i ↦
        (hf_lo_cont i).riemannStieltjesIntegrableOn_of_monotone hab1 (hv i).monotone_kappaDistFun
    have hint_hi_i : ∀ i : Fin m, RiemannStieltjesIntegrableOn (f_hi i) (F i) (a - 1) (b + 1) :=
      fun i ↦
        (hf_hi_cont i).riemannStieltjesIntegrableOn_of_monotone hab1 (hv i).monotone_kappaDistFun
    have hI_lo_le : ∀ i : Fin m,
        riemannStieltjesIntegral (f_lo i) (F i) (a - 1) (b + 1) ≤ F i (y i) := fun i ↦
      heq_ind i ▸ riemannStieltjesIntegral_mono (hint_lo_i i) (hint_ind i) (hF_monoOn i)
        fun z _ ↦ (hsand i z).2.1
    have hI_le_hi : ∀ i : Fin m,
        F i (y i) ≤ riemannStieltjesIntegral (f_hi i) (F i) (a - 1) (b + 1) := fun i ↦
      heq_ind i ▸ riemannStieltjesIntegral_mono (hint_ind i) (hint_hi_i i) (hF_monoOn i)
        fun z _ ↦ (hsand i z).2.2.1
    have hI_lo_nonneg : ∀ i : Fin m,
        0 ≤ riemannStieltjesIntegral (f_lo i) (F i) (a - 1) (b + 1) := fun i ↦ by
      have h0 : riemannStieltjesIntegral (fun _ : ℝ ↦ (0 : ℝ)) (F i) (a - 1) (b + 1) = 0 := by
        rw [riemannStieltjesIntegral_const_left hab1, zero_mul]
      rw [← h0]
      exact riemannStieltjesIntegral_mono
        (continuous_const.riemannStieltjesIntegrableOn_of_monotone
          hab1 (hv i).monotone_kappaDistFun)
        (hint_lo_i i) (hF_monoOn i) fun z _ ↦ (hsand i z).1
    have hprod_lo_le : (∏ i : Fin m, riemannStieltjesIntegral (f_lo i) (F i) (a - 1) (b + 1)) ≤
        ∏ i : Fin m, F i (y i) :=
      Finset.prod_le_prod₀ (fun i _ ↦ hI_lo_nonneg i) (fun i _ ↦ hI_lo_le i)
    have hprod_le_hi : (∏ i : Fin m, F i (y i)) ≤
        ∏ i : Fin m, riemannStieltjesIntegral (f_hi i) (F i) (a - 1) (b + 1) :=
      Finset.prod_le_prod₀ (fun i _ ↦ kappaDistFun_nonneg k (v i) (y i)) (fun i _ ↦ hI_le_hi i)
    have hprod_gap : (∏ i : Fin m, riemannStieltjesIntegral (f_hi i) (F i) (a - 1) (b + 1)) -
        (∏ i : Fin m, riemannStieltjesIntegral (f_lo i) (F i) (a - 1) (b + 1)) < ε / 2 := by
      have hle1 : (∏ i : Fin m, riemannStieltjesIntegral (f_hi i) (F i) (a - 1) (b + 1)) ≤
          ∏ i : Fin m, (riemannStieltjesIntegral (f_lo i) (F i) (a - 1) (b + 1) + η) :=
        Finset.prod_le_prod₀
          (fun i _ ↦ (kappaDistFun_nonneg k (v i) (y i)).trans (hI_le_hi i))
          (fun i _ ↦ by linarith [hint_gap i])
      have hle2 := prod_add_sub_prod_le Finset.univ
        (fun i _ ↦ hI_lo_nonneg i)
        (fun i _ ↦ (hI_lo_le i).trans (kappaDistFun_le_one k (v i) (y i)))
        hη_pos.le
      simp only [Finset.card_univ, Fintype.card_fin] at hle2
      linarith
    have hv_mem_box : ∀ i : Fin m, ∀ n ≥ 1, v i n ∈ Set.Icc (a - 1) (b + 1) := fun i n _ ↦
      ⟨by linarith [(hv_box i n).1], by linarith [(hv_box i n).2]⟩
    have hFb1 : ∀ i : Fin m, F i (b + 1) = 1 := fun i ↦ hF_right i (b + 1) (by linarith)
    have hmarg_lo := tendsto_seqMarginalProd_eq_prod_riemannStieltjesIntegral hk hv
      hv_mem_box hFb1 hint_lo_i
    have hmarg_hi := tendsto_seqMarginalProd_eq_prod_riemannStieltjesIntegral hk hv
      hv_mem_box hFb1 hint_hi_i
    have hjoint_lo : Filter.Tendsto (fun N ↦ seqJointAvg v f_lo (k N)) Filter.atTop
        (nhds (∏ i : Fin m, riemannStieltjesIntegral (f_lo i) (F i) (a - 1) (b + 1))) := by
      have hdiff := (hsi f_lo hf_lo_cont).comp hk.tendsto_atTop
      simpa only [Function.comp_apply, sub_add_cancel, zero_add] using hdiff.add hmarg_lo
    have hjoint_hi : Filter.Tendsto (fun N ↦ seqJointAvg v f_hi (k N)) Filter.atTop
        (nhds (∏ i : Fin m, riemannStieltjesIntegral (f_hi i) (F i) (a - 1) (b + 1))) := by
      have hdiff := (hsi f_hi hf_hi_cont).comp hk.tendsto_atTop
      simpa only [Function.comp_apply, sub_add_cancel, zero_add] using hdiff.add hmarg_hi
    let τ : ℝ := (ε / 2 -
      ((∏ i : Fin m, riemannStieltjesIntegral (f_hi i) (F i) (a - 1) (b + 1)) -
        (∏ i : Fin m, riemannStieltjesIntegral (f_lo i) (F i) (a - 1) (b + 1)))) / 2
    have hτ : 0 < τ := by dsimp [τ]; linarith
    filter_upwards [Metric.tendsto_nhds.mp hjoint_lo τ hτ,
      Metric.tendsto_nhds.mp hjoint_hi τ hτ] with N hN_lo hN_hi
    rw [Real.dist_eq] at hN_lo hN_hi ⊢
    have hsandN := seqJointAvg_sandwich_indicator_Ico v a y
      (fun i z ↦ ⟨(hsand i z).1, (hsand i z).2.1, (hsand i z).2.2.1⟩) (k N)
    rw [abs_lt]
    constructor <;> dsimp [τ] at hN_lo hN_hi ⊢ <;>
      linarith [(abs_lt.mp hN_lo).1, (abs_lt.mp hN_hi).2, hsandN.1, hsandN.2]

/-! ### Section 3, Theorem 1 `(ii) => (i)` and Full Equivalence -/

private lemma tendsto_seqJointAvg_sub_of_choices {m : ℕ} {k : ℕ → ℕ} {v : Fin m → ℕ → ℝ}
    {A B : Fin m → ℝ → ℝ} {α β : Fin m → ℝ}
    (hlim : ∀ s : Finset (Fin m),
      Filter.Tendsto
        (fun N ↦ seqJointAvg v (fun i ↦ if i ∈ s then A i else B i) (k N))
        Filter.atTop (nhds (∏ i : Fin m, if i ∈ s then α i else β i))) :
    Filter.Tendsto
      (fun N ↦ seqJointAvg v (fun i x ↦ A i x - B i x) (k N))
      Filter.atTop (nhds (∏ i : Fin m, (α i - β i))) := by
  suffices hstep : ∀ (t s : Finset (Fin m)), Disjoint t s →
      Filter.Tendsto
        (fun N ↦
          seqJointAvg v
            (fun i ↦ if i ∈ t then fun x ↦ A i x - B i x else if i ∈ s then A i else B i) (k N))
        Filter.atTop
        (nhds (∏ i : Fin m, if i ∈ t then α i - β i else if i ∈ s then α i else β i)) by
    simpa only [Finset.mem_univ, ↓reduceIte] using
      hstep Finset.univ ∅ (Finset.disjoint_empty_right _)
  intro t
  induction t using Finset.induction_on with
  | empty =>
    intro s _
    simpa only [Finset.notMem_empty, ↓reduceIte] using hlim s
  | insert i₀ t hi₀ ih =>
    intro s hdisj
    have hi₀s : i₀ ∉ s := Finset.disjoint_left.mp hdisj (Finset.mem_insert_self i₀ t)
    have hdisj_t : Disjoint t s := hdisj.mono_left (Finset.subset_insert i₀ t)
    have hdisj_ins : Disjoint t (insert i₀ s) := by
      rw [Finset.disjoint_insert_right]
      exact ⟨hi₀, hdisj_t⟩
    let base : Fin m → ℝ → ℝ :=
      fun i ↦ if i ∈ t then fun x ↦ A i x - B i x else if i ∈ s then A i else B i
    have h_upd_sub :
        (fun i ↦ if i ∈ insert i₀ t then fun x ↦ A i x - B i x
          else if i ∈ s then A i else B i) =
        Function.update base i₀ (fun x ↦ A i₀ x - B i₀ x) := by
      ext i x
      rcases eq_or_ne i i₀ with rfl | hne <;> simp [base, *]
    have h_upd_A :
        (fun i ↦ if i ∈ t then fun x ↦ A i x - B i x
          else if i ∈ insert i₀ s then A i else B i) =
        Function.update base i₀ (A i₀) := by
      ext i x
      rcases eq_or_ne i i₀ with rfl | hne
      · simp [base, hi₀]
      · simp [base, hne]
    have h_upd_B : base = Function.update base i₀ (B i₀) := by
      ext i x
      rcases eq_or_ne i i₀ with rfl | hne
      · simp [base, hi₀, hi₀s]
      · simp [base, hne]
    let val : Fin m → ℝ :=
      fun i ↦ if i ∈ t then α i - β i else if i ∈ s then α i else β i
    have hprod_eq :
        (∏ i : Fin m, if i ∈ insert i₀ t then α i - β i else if i ∈ s then α i else β i) =
        (∏ i : Fin m, if i ∈ t then α i - β i else if i ∈ insert i₀ s then α i else β i) -
        (∏ i : Fin m, if i ∈ t then α i - β i else if i ∈ s then α i else β i) := by
      have p1 : (∏ i : Fin m, if i ∈ insert i₀ t then α i - β i else if i ∈ s then α i else β i) =
          (α i₀ - β i₀) * ∏ j ∈ Finset.univ.erase i₀, val j := by
        have hu : (fun i ↦ if i ∈ insert i₀ t then α i - β i else if i ∈ s then α i else β i) =
            Function.update val i₀ (α i₀ - β i₀) := by
          ext i; rcases eq_or_ne i i₀ with rfl | hne <;> simp [val, *]
        rw [hu, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), Function.update_self]
        congr 1
        exact Finset.prod_congr rfl fun j hj ↦ Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
      have p2 : (∏ i : Fin m, if i ∈ t then α i - β i else if i ∈ insert i₀ s then α i else β i) =
          α i₀ * ∏ j ∈ Finset.univ.erase i₀, val j := by
        have hu : (fun i ↦ if i ∈ t then α i - β i else if i ∈ insert i₀ s then α i else β i) =
            Function.update val i₀ (α i₀) := by
          ext i; rcases eq_or_ne i i₀ with rfl | hne
          · simp [val, hi₀]
          · simp [val, hne]
        rw [hu, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), Function.update_self]
        congr 1
        exact Finset.prod_congr rfl fun j hj ↦ Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
      have p3 : (∏ i : Fin m, if i ∈ t then α i - β i else if i ∈ s then α i else β i) =
          β i₀ * ∏ j ∈ Finset.univ.erase i₀, val j := by
        have hu : (fun i ↦ if i ∈ t then α i - β i else if i ∈ s then α i else β i) =
            Function.update val i₀ (β i₀) := by
          ext i; rcases eq_or_ne i i₀ with rfl | hne
          · simp [val, hi₀, hi₀s]
          · simp [val, hne]
        rw [hu, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), Function.update_self]
      rw [p1, p2, p3]; ring
    have hdiff := (ih (insert i₀ s) hdisj_ins).sub (ih s hdisj_t)
    rw [← hprod_eq] at hdiff
    refine hdiff.congr fun N ↦ ?_
    rw [h_upd_sub, h_upd_A, seqJointAvg_update_sub, ← h_upd_B]

/-- Under $\kappa$-independence, the joint empirical average $\Delta_{k_N}(\mathbf{1}_{[c_1, d_1)},
\dots, \mathbf{1}_{[c_m, d_m)})$ converges to $\prod_{i=1}^m (F_i(d_i) - F_i(c_i))$ whenever
$a \le c_i \le d_i \le b$ are continuity points of $F_i$. -/
theorem tendsto_seqJointAvg_indicator_Ico_of_isKappaIndependent {m : ℕ} {k : ℕ → ℕ}
    {v : Fin m → ℕ → ℝ} {a b : ℝ} (hv_mem : ∀ i : Fin m, ∀ n ≥ 1, v i n ∈ Set.Icc a b)
    (hki : IsKappaIndependent k v) {c d : Fin m → ℝ}
    (hcd : ∀ i : Fin m, a ≤ c i ∧ c i ≤ d i ∧ d i ≤ b)
    (hc_cont : ∀ i : Fin m, ContinuousAt (kappaDistFun k (v i)) (c i))
    (hd_cont : ∀ i : Fin m, ContinuousAt (kappaDistFun k (v i)) (d i)) :
    Filter.Tendsto
      (fun N ↦ seqJointAvg v (fun i ↦ (Set.Ico (c i) (d i)).indicator (1 : ℝ → ℝ)) (k N))
      Filter.atTop
      (nhds (∏ i : Fin m, (kappaDistFun k (v i) (d i) - kappaDistFun k (v i) (c i)))) := by
  let A : Fin m → ℝ → ℝ := fun i ↦ (Set.Ico a (d i)).indicator (1 : ℝ → ℝ)
  let B : Fin m → ℝ → ℝ := fun i ↦ (Set.Ico a (c i)).indicator (1 : ℝ → ℝ)
  have hcongr : ∀ N,
      seqJointAvg v (fun i ↦ (Set.Ico (c i) (d i)).indicator (1 : ℝ → ℝ)) (k N) =
      seqJointAvg v (fun i x ↦ A i x - B i x) (k N) := fun N ↦ by
    refine seqJointAvg_congr fun i n hn ↦ ?_
    have hvin := hv_mem i n (Finset.mem_Icc.mp hn).1
    obtain ⟨hac, hcid, _⟩ := hcd i
    dsimp only [A, B]
    by_cases h1 : v i n < c i
    · have h2 : v i n < d i := h1.trans_le hcid
      simp [Set.mem_Ico, hvin.1, h1, h2]
    · push Not at h1
      by_cases h2 : v i n < d i
      · simp [Set.mem_Ico, hvin.1, h1, h2]
      · simp [Set.mem_Ico, h1, h2]
  simp_rw [hcongr]
  refine tendsto_seqJointAvg_sub_of_choices fun s ↦ ?_
  let y : Fin m → ℝ := fun i ↦ if i ∈ s then d i else c i
  have hy_cont : ∀ i, ContinuousAt (kappaDistFun k (v i)) (y i) := fun i ↦ by
    by_cases hi : i ∈ s <;> simp [y, hi, hd_cont i, hc_cont i]
  have hy_eq : (fun i ↦ if i ∈ s then A i else B i) =
      fun i ↦ (Set.Ico a (y i)).indicator (1 : ℝ → ℝ) := by
    ext i x; by_cases hi : i ∈ s <;> simp [y, A, B, hi]
  have hprod_eq : (∏ i : Fin m, if i ∈ s then kappaDistFun k (v i) (d i)
      else kappaDistFun k (v i) (c i)) =
      ∏ i : Fin m, kappaDistFun k (v i) (y i) :=
    Finset.prod_congr rfl fun i _ ↦ by by_cases hi : i ∈ s <;> simp [y, hi]
  rw [hy_eq, hprod_eq]
  have hon := (hki.isKappaIndependentOn (b := b) fun i n hn ↦ (hv_mem i n hn).1) y
    (fun i ↦ by
      obtain ⟨hac, hcid, hdb⟩ := hcd i
      by_cases hi : i ∈ s
      · simp [y, hi, hac.trans hcid, hdb]
      · simp [y, hi, hac, hcid.trans hdb])
    hy_cont
  have hlim := hasKappaDensity_iff_tendsto_sum_indicator.mp hon
  refine hlim.congr fun N ↦ ?_
  rw [seqJointAvg_indicator_Ico_eq]

/-- **Step-function expectation limit under $\kappa$-independence** (Equation `\label{z1}`):
when $v_i(n) \in [a, c]$ with $c < b$ and $v_1, \dots, v_m$ are $\kappa$-independent, for any tuple
of step functions $g_i$ built from half-open cells of subdivisions $P_i$ whose nodes are continuity
points of $F_i$, $\lim_{N \to \infty} \Delta_{k_N}(g_1, \dots, g_m) = \prod_{i=1}^m \int_a^b
g_i(x)\,dF_i(x)$. -/
theorem tendsto_seqJointAvg_step_of_isKappaIndependent {m : ℕ} {k : ℕ → ℕ}
    {v : Fin m → ℕ → ℝ} {a c b : ℝ} (hcb : c < b)
    (hv : ∀ i : Fin m, IsKappaMeasurableSeq k (v i))
    (hv_mem : ∀ i : Fin m, ∀ n ≥ 1, v i n ∈ Set.Icc a c)
    (hki : IsKappaIndependent k v)
    (P : Fin m → IntervalSubdivision a b)
    (w : ∀ i : Fin m, Fin (P i).n → ℝ) (ptVal : Fin m → ℝ)
    (hP_cont : ∀ i : Fin m, ∀ j : Fin ((P i).n + 1),
      ContinuousAt (kappaDistFun k (v i)) ((P i).pts j)) :
    let g : Fin m → ℝ → ℝ := fun i x ↦
      (∑ r : Fin (P i).n,
        (Set.Ico ((P i).pts r.castSucc) ((P i).pts r.succ)).indicator (fun _ ↦ w i r) x) +
        ({b} : Set ℝ).indicator (fun _ ↦ ptVal i) x
    Filter.Tendsto (fun N ↦ seqJointAvg v g (k N)) Filter.atTop
      (nhds (∏ i : Fin m, riemannStieltjesIntegral (g i) (kappaDistFun k (v i)) a b)) := by
  intro g
  let F : Fin m → ℝ → ℝ := fun i ↦ kappaDistFun k (v i)
  have hint_eq : ∀ i : Fin m, riemannStieltjesIntegral (g i) (F i) a b =
      ∑ r : Fin (P i).n, w i r * (F i ((P i).pts r.succ) - F i ((P i).pts r.castSucc)) := fun i ↦
    riemannStieltjesIntegral_step_Ico_add_singleton (P i) (w i)
      ((hv i).monotone_kappaDistFun.monotoneOn _) fun j ↦ (hP_cont i j).continuousWithinAt
  have hprod_eq : (∏ i : Fin m, riemannStieltjesIntegral (g i) (F i) a b) =
      ∏ i : Fin m, ∑ r : Fin (P i).n,
        w i r * (F i ((P i).pts r.succ) - F i ((P i).pts r.castSucc)) :=
    Finset.prod_congr rfl fun i _ ↦ hint_eq i
  rw [hprod_eq]
  let cell : ∀ i : Fin m, Fin (P i).n → ℝ → ℝ := fun i r x ↦
    w i r * (Set.Ico ((P i).pts r.castSucc) ((P i).pts r.succ)).indicator (1 : ℝ → ℝ) x
  have hcongr : ∀ N, seqJointAvg v g (k N) =
      seqJointAvg v (fun i x ↦ ∑ r : Fin (P i).n, cell i r x) (k N) := fun N ↦ by
    refine seqJointAvg_congr fun i n hn ↦ ?_
    have hvlt : v i n < b := (hv_mem i n (Finset.mem_Icc.mp hn).1).2.trans_lt hcb
    dsimp only [g, cell]
    rw [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hvlt.ne), add_zero]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    by_cases hr : v i n ∈ Set.Ico ((P i).pts r.castSucc) ((P i).pts r.succ) <;> simp [hr]
  simp_rw [hcongr]
  have hbase : ∀ (r : ∀ i : Fin m, Fin (P i).n),
      Filter.Tendsto (fun N ↦ seqJointAvg v (fun i ↦ cell i (r i)) (k N)) Filter.atTop
        (nhds (∏ i : Fin m,
          w i (r i) * (F i ((P i).pts (r i).succ) - F i ((P i).pts (r i).castSucc)))) := by
    intro r
    have hind := tendsto_seqJointAvg_indicator_Ico_of_isKappaIndependent
      (fun i n hn ↦ ⟨(hv_mem i n hn).1, (hv_mem i n hn).2.trans hcb.le⟩) hki
      (fun i ↦ ⟨((P i).pts_mem_Icc (r i).castSucc).1,
        (P i).pts_castSucc_le_succ (r i), ((P i).pts_mem_Icc (r i).succ).2⟩)
      (fun i ↦ hP_cont i (r i).castSucc) (fun i ↦ hP_cont i (r i).succ)
    have hmul := hind.const_mul (∏ i : Fin m, w i (r i))
    have hlim_eq : (∏ i : Fin m, w i (r i)) *
        (∏ i : Fin m, (F i ((P i).pts (r i).succ) - F i ((P i).pts (r i).castSucc))) =
        ∏ i : Fin m, w i (r i) * (F i ((P i).pts (r i).succ) - F i ((P i).pts (r i).castSucc)) :=
      (Finset.prod_mul_distrib).symm
    rw [hlim_eq] at hmul
    refine hmul.congr fun N ↦ ?_
    simp only [seqJointAvg_def, cell, Finset.prod_mul_distrib, ← Finset.mul_sum]
    ring
  suffices hstep : ∀ (t : Finset (Fin m)) (r : ∀ i : Fin m, Fin (P i).n),
      Filter.Tendsto
        (fun N ↦
          seqJointAvg v
            (fun i ↦ if i ∈ t then (fun x ↦ ∑ q : Fin (P i).n, cell i q x) else cell i (r i))
            (k N))
        Filter.atTop
        (nhds (∏ i : Fin m,
          if i ∈ t then
            ∑ q : Fin (P i).n, w i q * (F i ((P i).pts q.succ) - F i ((P i).pts q.castSucc))
          else w i (r i) * (F i ((P i).pts (r i).succ) - F i ((P i).pts (r i).castSucc)))) by
    simpa only [Finset.mem_univ, ↓reduceIte] using
      hstep Finset.univ (fun i ↦ ⟨0, (P i).hn⟩)
  intro t
  induction t using Finset.induction_on with
  | empty =>
    intro r
    simpa only [Finset.notMem_empty, ↓reduceIte] using hbase r
  | insert i₀ t hi₀ ih =>
    intro r
    let cur : Fin m → ℝ → ℝ :=
      fun i ↦ if i ∈ t then (fun x ↦ ∑ q : Fin (P i).n, cell i q x) else cell i (r i)
    have h_upd_lhs :
        (fun i ↦ if i ∈ insert i₀ t then (fun x ↦ ∑ q : Fin (P i).n, cell i q x)
          else cell i (r i)) =
        Function.update cur i₀ (fun x ↦ ∑ q : Fin (P i₀).n, cell i₀ q x) := by
      ext i x; rcases eq_or_ne i i₀ with rfl | hne <;> simp [cur, *]
    have h_upd_branch : ∀ q : Fin (P i₀).n,
        (fun i ↦ if i ∈ t then (fun x ↦ ∑ q' : Fin (P i).n, cell i q' x)
          else cell i (Function.update r i₀ q i)) =
        Function.update cur i₀ (cell i₀ q) := by
      intro q; ext i x; rcases eq_or_ne i i₀ with rfl | hne
      · simp [cur, hi₀]
      · simp [cur, hne]
    let vcur : Fin m → ℝ := fun i ↦
      if i ∈ t then ∑ q : Fin (P i).n, w i q * (F i ((P i).pts q.succ) - F i ((P i).pts q.castSucc))
      else w i (r i) * (F i ((P i).pts (r i).succ) - F i ((P i).pts (r i).castSucc))
    have hprod_sum :
        (∏ i : Fin m,
          if i ∈ insert i₀ t then
            ∑ q : Fin (P i).n, w i q * (F i ((P i).pts q.succ) - F i ((P i).pts q.castSucc))
          else w i (r i) * (F i ((P i).pts (r i).succ) - F i ((P i).pts (r i).castSucc))) =
        ∑ q : Fin (P i₀).n,
          ∏ i : Fin m,
            if i ∈ t then
              ∑ q' : Fin (P i).n, w i q' * (F i ((P i).pts q'.succ) - F i ((P i).pts q'.castSucc))
            else w i (Function.update r i₀ q i) *
              (F i ((P i).pts (Function.update r i₀ q i).succ) -
                F i ((P i).pts (Function.update r i₀ q i).castSucc)) := by
      have hlhs :
          (∏ i : Fin m,
            if i ∈ insert i₀ t then
              ∑ q : Fin (P i).n, w i q * (F i ((P i).pts q.succ) - F i ((P i).pts q.castSucc))
            else w i (r i) * (F i ((P i).pts (r i).succ) - F i ((P i).pts (r i).castSucc))) =
          (∑ q : Fin (P i₀).n,
            w i₀ q * (F i₀ ((P i₀).pts q.succ) - F i₀ ((P i₀).pts q.castSucc))) *
          ∏ j ∈ Finset.univ.erase i₀, vcur j := by
        have hu :
            (fun i ↦
              if i ∈ insert i₀ t then
                ∑ q : Fin (P i).n, w i q * (F i ((P i).pts q.succ) - F i ((P i).pts q.castSucc))
              else w i (r i) * (F i ((P i).pts (r i).succ) - F i ((P i).pts (r i).castSucc))) =
            Function.update vcur i₀
              (∑ q : Fin (P i₀).n,
                w i₀ q * (F i₀ ((P i₀).pts q.succ) - F i₀ ((P i₀).pts q.castSucc))) := by
          ext i; rcases eq_or_ne i i₀ with rfl | hne <;> simp [vcur, *]
        rw [hu, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), Function.update_self]
        congr 1
        exact Finset.prod_congr rfl fun j hj ↦
          Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
      rw [hlhs, Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      have hu :
          (fun i ↦
            if i ∈ t then
              ∑ q' : Fin (P i).n, w i q' * (F i ((P i).pts q'.succ) - F i ((P i).pts q'.castSucc))
            else w i (Function.update r i₀ q i) *
              (F i ((P i).pts (Function.update r i₀ q i).succ) -
                F i ((P i).pts (Function.update r i₀ q i).castSucc))) =
          Function.update vcur i₀
            (w i₀ q * (F i₀ ((P i₀).pts q.succ) - F i₀ ((P i₀).pts q.castSucc))) := by
        ext i; rcases eq_or_ne i i₀ with rfl | hne
        · simp [vcur, hi₀]
        · simp [vcur, hne]
      rw [hu, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), Function.update_self]
      congr 1
      exact Finset.prod_congr rfl fun j hj ↦
        (Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _).symm
    rw [hprod_sum]
    have hsum_tendsto := tendsto_finset_sum_atTop Finset.univ fun q _ ↦ ih (Function.update r i₀ q)
    refine hsum_tendsto.congr fun N ↦ ?_
    rw [h_upd_lhs, seqJointAvg_update_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [h_upd_branch q]

private lemma prod_add_sub_prod_le_of_bound {ι : Type*} (s : Finset ι) {α : ι → ℝ} {M η : ℝ}
    (hα0 : ∀ i ∈ s, 0 ≤ α i) (hαM : ∀ i ∈ s, α i ≤ M) (hM : 0 ≤ M) (hη : 0 ≤ η) :
    (∏ i ∈ s, (α i + η)) - ∏ i ∈ s, α i ≤ (M + η) ^ s.card - M ^ s.card := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s has ih =>
    rw [Finset.prod_cons, Finset.prod_cons, Finset.card_cons, pow_succ', pow_succ']
    have ha0 : 0 ≤ α a := hα0 a (Finset.mem_cons_self a s)
    have haM : α a ≤ M := hαM a (Finset.mem_cons_self a s)
    have hs0 : ∀ i ∈ s, 0 ≤ α i := fun i hi ↦ hα0 i (Finset.mem_cons_of_mem hi)
    have hsM : ∀ i ∈ s, α i ≤ M := fun i hi ↦ hαM i (Finset.mem_cons_of_mem hi)
    have hprod_le : (∏ i ∈ s, (α i + η)) ≤ (M + η) ^ s.card := by
      calc (∏ i ∈ s, (α i + η)) ≤ ∏ _i ∈ s, (M + η) :=
            Finset.prod_le_prod₀ (fun i hi ↦ add_nonneg (hs0 i hi) hη)
              (fun i hi ↦ add_le_add_left (hsM i hi) η)
        _ = (M + η) ^ s.card := by rw [Finset.prod_const, Finset.card_def]
    have hdiff_nonneg : 0 ≤ (∏ i ∈ s, (α i + η)) - ∏ i ∈ s, α i :=
      sub_nonneg.mpr (Finset.prod_le_prod₀ hs0 fun i hi ↦ le_add_of_nonneg_right hη)
    have h1 : α a * ((∏ i ∈ s, (α i + η)) - ∏ i ∈ s, α i) ≤ M * ((M + η) ^ s.card - M ^ s.card) :=
      mul_le_mul haM (ih hs0 hsM) hdiff_nonneg hM
    have h2 : η * ∏ i ∈ s, (α i + η) ≤ η * (M + η) ^ s.card :=
      mul_le_mul_of_nonneg_left hprod_le hη
    linarith

/-- **Subsequence convergence along $\kappa$-measurable $\kappa$-independent sequences**
(Equation `\label{LS}`): for bounded $v_1, \dots, v_m$, strictly increasing $\kappa$ along which
all $v_i$ are $\kappa$-measurable and $\kappa$-independent, and strictly positive continuous
observables $f_1, \dots, f_m$, $\lim_{N \to \infty} (\Delta_{k_N}(f) - \delta_{k_N}(f)) = 0$. -/
theorem tendsto_seqJointAvg_sub_seqMarginalProd_subseq_of_isKappaIndependent {m : ℕ}
    {v : Fin m → ℕ → ℝ} (hbdd : ∀ i : Fin m, Bornology.IsBounded (Set.range (v i)))
    {k : ℕ → ℕ} (hk : StrictMono k) (hv : ∀ i : Fin m, IsKappaMeasurableSeq k (v i))
    (hki : IsKappaIndependent k v) {f : Fin m → ℝ → ℝ}
    (hf_cont : ∀ i : Fin m, Continuous (f i)) (hf_pos : ∀ i : Fin m, ∀ x : ℝ, 0 < f i x) :
    Filter.Tendsto (fun N ↦ seqJointAvg v f (k N) - seqMarginalProd v f (k N))
      Filter.atTop (nhds 0) := by
  obtain ⟨a, b, hab, hv_box⟩ := exists_uniform_box hbdd
  let F : Fin m → ℝ → ℝ := fun i ↦ kappaDistFun k (v i)
  have hF_monoOn : ∀ i : Fin m, MonotoneOn (F i) (Set.Icc a b) := fun i ↦
    (hv i).monotone_kappaDistFun.monotoneOn _
  have hFa : ∀ i : Fin m, ContinuousAt (F i) a := fun i ↦
    continuousAt_kappaDistFun_of_lt_lower k (fun n _ ↦ (hv_box i n).1) (by linarith)
  have hFb_cont : ∀ i : Fin m, ContinuousAt (F i) b := fun i ↦
    continuousAt_kappaDistFun_of_gt_upper hk (fun n _ ↦ (hv_box i n).2) (by linarith)
  have hFb_one : ∀ i : Fin m, F i b = 1 := fun i ↦
    kappaDistFun_eq_one_of_forall_lt hk fun n _ ↦ by linarith [(hv_box i n).2]
  have hint_f : ∀ i : Fin m, RiemannStieltjesIntegrableOn (f i) (F i) a b := fun i ↦
    (hf_cont i).riemannStieltjesIntegrableOn_of_monotone hab.le (hv i).monotone_kappaDistFun
  let M : ℝ := 1 + ∑ i : Fin m, riemannStieltjesIntegral (f i) (F i) a b
  have hIf_nonneg : ∀ i : Fin m, 0 ≤ riemannStieltjesIntegral (f i) (F i) a b := fun i ↦ by
    have h0 : riemannStieltjesIntegral (fun _ : ℝ ↦ (0 : ℝ)) (F i) a b = 0 := by
      rw [riemannStieltjesIntegral_const_left hab.le, zero_mul]
    rw [← h0]
    exact riemannStieltjesIntegral_mono
      (continuous_const.riemannStieltjesIntegrableOn_of_monotone
        hab.le (hv i).monotone_kappaDistFun)
      (hint_f i) (hF_monoOn i) fun x _ ↦ (hf_pos i x).le
  have hM_pos : 0 < M := by
    have hsum0 : 0 ≤ ∑ i : Fin m, riemannStieltjesIntegral (f i) (F i) a b :=
      Finset.sum_nonneg fun i _ ↦ hIf_nonneg i
    dsimp [M]; linarith
  have hIf_le_M : ∀ i : Fin m, riemannStieltjesIntegral (f i) (F i) a b ≤ M := fun i ↦ by
    have hle : riemannStieltjesIntegral (f i) (F i) a b ≤
        ∑ j : Fin m, riemannStieltjesIntegral (f j) (F j) a b :=
      Finset.single_le_sum (fun j _ ↦ hIf_nonneg j) (Finset.mem_univ i)
    dsimp [M]; linarith
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hpoly_cont : ContinuousAt (fun t : ℝ ↦ (M + t) ^ m - M ^ m) 0 :=
    ((continuous_const.add continuous_id).pow m).sub continuous_const |>.continuousAt
  have hpoly_0 : (M + (0 : ℝ)) ^ m - M ^ m < ε / 4 := by simp; linarith
  obtain ⟨δη, hδη, hpoly_lt⟩ := Metric.continuousAt_iff.mp hpoly_cont
    (ε / 4 - ((M + (0 : ℝ)) ^ m - M ^ m)) (by linarith)
  let η : ℝ := min 1 (δη / 2)
  have hη_pos : 0 < η := lt_min zero_lt_one (half_pos hδη)
  have hη_poly : (M + η) ^ m - M ^ m < ε / 4 := by
    have hdist : dist η 0 < δη := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hη_pos]; linarith [min_le_right 1 (δη / 2)]
    have hlt := hpoly_lt hdist
    rw [Real.dist_eq] at hlt
    linarith [(abs_lt.mp hlt).2]
  have hex_step : ∀ i : Fin m,
      ∃ (P : IntervalSubdivision a b) (mw Mw : Fin P.n → ℝ),
        (∀ j : Fin (P.n + 1), ContinuousAt (F i) (P.pts j)) ∧
        let s : ℝ → ℝ := fun x ↦
          (∑ r : Fin P.n, (Set.Ico (P.pts r.castSucc) (P.pts r.succ)).indicator (fun _ ↦ mw r) x) +
            ({b} : Set ℝ).indicator (fun _ ↦ f i b) x
        let S : ℝ → ℝ := fun x ↦
          (∑ r : Fin P.n, (Set.Ico (P.pts r.castSucc) (P.pts r.succ)).indicator (fun _ ↦ Mw r) x) +
            ({b} : Set ℝ).indicator (fun _ ↦ f i b) x
        (∀ x : ℝ, 0 ≤ s x ∧ 0 ≤ S x) ∧
        (∀ x ∈ Set.Icc a b, s x ≤ f i x ∧ f i x ≤ S x) ∧
        RiemannStieltjesIntegrableOn s (F i) a b ∧
        RiemannStieltjesIntegrableOn S (F i) a b ∧
        0 ≤ riemannStieltjesIntegral S (F i) a b - riemannStieltjesIntegral s (F i) a b ∧
        riemannStieltjesIntegral S (F i) a b - riemannStieltjesIntegral s (F i) a b < η := by
    intro i
    obtain ⟨P, mw, Mw, _, hP_cont, _, hpos, hsand, hint, hgap⟩ :=
      exists_subdivision_step_sandwich_of_continuousOn (ι := Unit) hab
        (fun _ ↦ (hv i).monotone_kappaDistFun) (fun _ ↦ hFa i) (fun _ ↦ hFb_cont i)
        (hf_cont i).continuousOn (fun x _ ↦ (hf_pos i x).le) hη_pos
    exact ⟨P, mw, Mw, fun j ↦ hP_cont j (), hpos, hsand, (hint ()).1, (hint ()).2,
      (hgap ()).1, (hgap ()).2⟩
  choose P mw Mw hP_cont hs_pos hstep_sand hs_int hS_int hgap_nonneg hgap_lt using hex_step
  let s : Fin m → ℝ → ℝ := fun i x ↦
    (∑ r : Fin (P i).n,
      (Set.Ico ((P i).pts r.castSucc) ((P i).pts r.succ)).indicator (fun _ ↦ mw i r) x) +
      ({b} : Set ℝ).indicator (fun _ ↦ f i b) x
  let S : Fin m → ℝ → ℝ := fun i x ↦
    (∑ r : Fin (P i).n,
      (Set.Ico ((P i).pts r.castSucc) ((P i).pts r.succ)).indicator (fun _ ↦ Mw i r) x) +
      ({b} : Set ℝ).indicator (fun _ ↦ f i b) x
  have hIs_nonneg : ∀ i : Fin m, 0 ≤ riemannStieltjesIntegral (s i) (F i) a b := fun i ↦ by
    have h0 : riemannStieltjesIntegral (fun _ : ℝ ↦ (0 : ℝ)) (F i) a b = 0 := by
      rw [riemannStieltjesIntegral_const_left hab.le, zero_mul]
    rw [← h0]
    exact riemannStieltjesIntegral_mono
      (continuous_const.riemannStieltjesIntegrableOn_of_monotone
        hab.le (hv i).monotone_kappaDistFun)
      (hs_int i) (hF_monoOn i) fun x _ ↦ (hs_pos i x).1
  have hIs_le_M : ∀ i : Fin m, riemannStieltjesIntegral (s i) (F i) a b ≤ M := fun i ↦
    (riemannStieltjesIntegral_mono (hs_int i) (hint_f i) (hF_monoOn i)
      fun x hx ↦ (hstep_sand i x hx).1).trans (hIf_le_M i)
  have hprod_s_le_S :
      (∏ i : Fin m, riemannStieltjesIntegral (s i) (F i) a b) ≤
      ∏ i : Fin m, riemannStieltjesIntegral (S i) (F i) a b :=
    Finset.prod_le_prod₀ (fun i _ ↦ hIs_nonneg i) (fun i _ ↦ by linarith [hgap_nonneg i])
  have hprod_gap :
      (∏ i : Fin m, riemannStieltjesIntegral (S i) (F i) a b) -
      (∏ i : Fin m, riemannStieltjesIntegral (s i) (F i) a b) < ε / 4 := by
    have hle1 : (∏ i : Fin m, riemannStieltjesIntegral (S i) (F i) a b) ≤
        ∏ i : Fin m, (riemannStieltjesIntegral (s i) (F i) a b + η) :=
      Finset.prod_le_prod₀
        (fun i _ ↦ (hIs_nonneg i).trans (by linarith [hgap_nonneg i]))
        (fun i _ ↦ by linarith [hgap_lt i])
    have hle2 := prod_add_sub_prod_le_of_bound Finset.univ
      (fun i _ ↦ hIs_nonneg i) (fun i _ ↦ hIs_le_M i) hM_pos.le hη_pos.le
    simp only [Finset.card_univ, Fintype.card_fin] at hle2
    linarith
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hkN : 1 ≤ k N := hN.trans (hk.id_le N)
    have hkN0 : (k N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have heq0 : seqJointAvg v f (k N) - seqMarginalProd v f (k N) = 0 := by
      simp [seqJointAvg_def, seqMarginalProd_def, Nat.card_Icc, show k N + 1 - 1 = k N by omega,
        inv_mul_cancel₀ hkN0]
    rw [heq0, dist_self]
    exact hε
  have hv_Icc_sub : ∀ i : Fin m, ∀ n ≥ 1, v i n ∈ Set.Icc a (b - 1) := fun i n _ ↦
    ⟨by linarith [(hv_box i n).1], (hv_box i n).2⟩
  have hv_Icc : ∀ i : Fin m, ∀ n : ℕ, v i n ∈ Set.Icc a b := fun i n ↦
    ⟨by linarith [(hv_box i n).1], by linarith [(hv_box i n).2]⟩
  have hcb_lt : b - 1 < b := by linarith
  have hjoint_s := tendsto_seqJointAvg_step_of_isKappaIndependent
    hcb_lt hv hv_Icc_sub hki P mw (fun i ↦ f i b) hP_cont
  have hjoint_S := tendsto_seqJointAvg_step_of_isKappaIndependent
    hcb_lt hv hv_Icc_sub hki P Mw (fun i ↦ f i b) hP_cont
  have hmarg_s := tendsto_seqMarginalProd_eq_prod_riemannStieltjesIntegral hk hv
    (fun i n _ ↦ hv_Icc i n) hFb_one hs_int
  have hmarg_S := tendsto_seqMarginalProd_eq_prod_riemannStieltjesIntegral hk hv
    (fun i n _ ↦ hv_Icc i n) hFb_one hS_int
  let τ : ℝ := ε / 8
  have hτ : 0 < τ := by dsimp [τ]; linarith
  filter_upwards [Metric.tendsto_nhds.mp hjoint_s τ hτ,
    Metric.tendsto_nhds.mp hjoint_S τ hτ,
    Metric.tendsto_nhds.mp hmarg_s τ hτ,
    Metric.tendsto_nhds.mp hmarg_S τ hτ] with N hjs hjS hms hmS
  rw [Real.dist_eq] at hjs hjS hms hmS ⊢
  have hjoint_mono_lo : seqJointAvg v s (k N) ≤ seqJointAvg v f (k N) :=
    seqJointAvg_mono fun i n _ ↦
      ⟨(hs_pos i (v i n)).1, (hstep_sand i (v i n) (hv_Icc i n)).1⟩
  have hjoint_mono_hi : seqJointAvg v f (k N) ≤ seqJointAvg v S (k N) :=
    seqJointAvg_mono fun i n _ ↦
      ⟨(hf_pos i (v i n)).le, (hstep_sand i (v i n) (hv_Icc i n)).2⟩
  have hmarg_mono_lo : seqMarginalProd v s (k N) ≤ seqMarginalProd v f (k N) :=
    seqMarginalProd_mono fun i n _ ↦
      ⟨(hs_pos i (v i n)).1, (hstep_sand i (v i n) (hv_Icc i n)).1⟩
  have hmarg_mono_hi : seqMarginalProd v f (k N) ≤ seqMarginalProd v S (k N) :=
    seqMarginalProd_mono fun i n _ ↦
      ⟨(hf_pos i (v i n)).le, (hstep_sand i (v i n) (hv_Icc i n)).2⟩
  rw [sub_zero, abs_lt]
  constructor <;> dsimp [τ] at hjs hjS hms hmS ⊢ <;>
    linarith [(abs_lt.mp hjs).1, (abs_lt.mp hjS).2, (abs_lt.mp hms).1, (abs_lt.mp hmS).2,
      hjoint_mono_lo, hjoint_mono_hi, hmarg_mono_lo, hmarg_mono_hi, hprod_s_le_S, hprod_gap]

/-- **Theorem 1 `(ii) => (i)`**: if $v_1, \dots, v_m$ are bounded and $\kappa$-independent for
every strictly increasing $\kappa$ along which they are $\kappa$-measurable, then they are
statistically independent. -/
theorem isStatisticallyIndependent_of_forall_isKappaIndependent {m : ℕ} {v : Fin m → ℕ → ℝ}
    (hbdd : ∀ i : Fin m, Bornology.IsBounded (Set.range (v i)))
    (hki : ∀ k : ℕ → ℕ, StrictMono k → (∀ i : Fin m, IsKappaMeasurableSeq k (v i)) →
      IsKappaIndependent k v) :
    IsStatisticallyIndependent v := by
  refine isStatisticallyIndependent_of_pos_continuous hbdd fun f hf_cont hf_pos ↦ ?_
  by_contra hnot
  rw [Metric.tendsto_nhds] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hex⟩ := hnot
  rw [Filter.frequently_atTop] at hex
  have hstep : ∀ M : ℕ, ∃ N : ℕ, M ≤ N ∧ ε ≤ |seqJointAvg v f N - seqMarginalProd v f N| := by
    intro M
    obtain ⟨N, hMN, hge⟩ := hex M
    rw [Real.dist_eq, sub_zero] at hge
    exact ⟨N, hMN, hge⟩
  choose next hnext_ge hnext_eps using hstep
  let k₀ : ℕ → ℕ := Nat.rec (next 0) (fun _ prev ↦ next (prev + 1))
  have hk₀_strict : StrictMono k₀ := strictMono_nat_of_lt_succ fun r ↦ by
    have hge : k₀ r + 1 ≤ next (k₀ r + 1) := hnext_ge (k₀ r + 1)
    change k₀ r < next (k₀ r + 1)
    omega
  have hk₀_eps : ∀ r : ℕ, ε ≤ |seqJointAvg v f (k₀ r) - seqMarginalProd v f (k₀ r)| := by
    intro r
    cases r with
    | zero => exact hnext_eps 0
    | succ r => exact hnext_eps (k₀ r + 1)
  obtain ⟨φ, hφ_strict, hv_meas⟩ := exists_strictMono_subseq_isKappaMeasurableSeq v hk₀_strict
  have hlim := tendsto_seqJointAvg_sub_seqMarginalProd_subseq_of_isKappaIndependent
    hbdd (hk₀_strict.comp hφ_strict) hv_meas (hki (k₀ ∘ φ) (hk₀_strict.comp hφ_strict) hv_meas)
    hf_cont hf_pos
  obtain ⟨R, hR⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hlim ε hε)
  have hlt := hR R le_rfl
  rw [Real.dist_eq, sub_zero, Function.comp_apply] at hlt
  linarith [hk₀_eps (φ R)]

/-- **Main Theorem (Theorem 1 of Paštéka, `arXiv:2411.02357v1`)**: a finite family of bounded real
sequences $v_1, \dots, v_m$ is statistically independent if and only if it is $\kappa$-independent
for every strictly increasing subsequence $\kappa$ along which $v_1, \dots, v_m$ are
$\kappa$-measurable. -/
theorem isStatisticallyIndependent_iff_forall_isKappaIndependent {m : ℕ} {v : Fin m → ℕ → ℝ}
    (hbdd : ∀ i : Fin m, Bornology.IsBounded (Set.range (v i))) :
    IsStatisticallyIndependent v ↔
      ∀ k : ℕ → ℕ, StrictMono k → (∀ i : Fin m, IsKappaMeasurableSeq k (v i)) →
        IsKappaIndependent k v :=
  ⟨fun hsi _ hk hv ↦ isKappaIndependent_of_isStatisticallyIndependent hbdd hsi hk hv,
    isStatisticallyIndependent_of_forall_isKappaIndependent hbdd⟩

end Papers.arxiv_2411_02357
