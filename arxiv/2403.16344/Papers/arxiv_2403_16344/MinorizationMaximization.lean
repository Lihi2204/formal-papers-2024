module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Ali Khan, Raviraj Adve, "Percentile
   Optimization in Wireless Networks- Part I: Power Control for Max-Min-Rate to Sum-Rate
   Maximization (and Everything in Between)", arXiv:2403.16344 (v1),
   https://arxiv.org/abs/2403.16344v1, DOI: https://doi.org/10.1109/TSP.2024.3372250. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.LowerDiniSubgradient
public import Papers.arxiv_2403_16344.FractionalTransforms

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Appendix C Non-Smooth Minorization-Maximization Framework and Surrogate Calculus

Formalizes Appendix C of `arXiv:2403.16344v1` under standard Lean axioms: the non-smooth
minorization-maximization (MM) convergence framework for `lowerDiniDeriv` directional
stationarity, continuity and interference-free upper bounds for `shortTermSLqPObj`, compactness
of superlevel sets, and Fréchet derivative and continuity lemmas for the QFT and LFT surrogates.

## Main declarations

- **Appendix C Non-Smooth MM Framework**:
  `Papers.arxiv_2403_16344.directionalStationarySet`,
  `Papers.arxiv_2403_16344.mmMinorizerGap`,
  `Papers.arxiv_2403_16344.lowerDiniDeriv_comp_eq_of_hasFDerivAt`,
  `Papers.arxiv_2403_16344.mm_monotone_tendsto_and_clusterPt`,
  `Papers.arxiv_2403_16344.mm_local_clusterPt_stationary`,
  `Papers.arxiv_2403_16344.mm_global_convergence`.
- **Objective Continuity, Upper Bound, and Superlevel Compactness**:
  `Papers.arxiv_2403_16344.continuousOn_shortTermSLqPObj`,
  `Papers.arxiv_2403_16344.shortTermSLqPObj_le_sum_sup`,
  `Papers.arxiv_2403_16344.isCompact_shortTermSLqPObj_superlevel`.
- **Shared Rate and Surrogate Calculus / Continuity**:
  `Papers.arxiv_2403_16344.interfRateFDeriv`,
  `Papers.arxiv_2403_16344.hasFDerivAt_interfRate`,
  `Papers.arxiv_2403_16344.hasFDerivAt_qftAuxRate_qftOptX`,
  `Papers.arxiv_2403_16344.hasFDerivAt_lftAuxRate_lftOptX`,
  `Papers.arxiv_2403_16344.exists_nhds_qftMinorant_continuousOn`.

## Source correspondence

- `bare_jrnl.tex` (`arXiv:2403.16344v1`, Appendix C, lines
  998–1063): `\label{MM_proof}`, and `\label{minorizing_inequalities}`.

## Formalization Notes

In Appendix C Condition 2 (lines 1033–1036 and 1058), $\hat{r}_k(x_k, p)$ involves
$\sqrt{A_k(p)} = \sqrt{p_k |h_{k \to k}|^2}$, which fails to be differentiable at $p_k = 0$
whenever $h_{k \to k} \ne 0$. Accordingly, `hasFDerivAt_qftAuxRate_qftOptX` proves Fréchet
tangency under the sharp regularity condition $0 < p^*_k \lor h_{k \to k} = 0$, whereas
`hasFDerivAt_lftAuxRate_lftOptX` holds unconditionally across `shortTermFeasibleSet K Pmax`.
-/

public section

namespace Papers.arxiv_2403_16344

open Filter Topology

/-! ### 1. General Non-Smooth Minorization-Maximization Framework -/

/-- Directional stationary set $\mathcal{P}^* = \{ p \in \mathcal{P} \mid \forall d,\,
p + d \in \mathcal{P} \implies f'(p, d) \le 0 \}$ defined via `lowerDiniDeriv`. -/
def directionalStationarySet {n : ℕ} (f : (Fin n → ℝ) → ℝ) (P : Set (Fin n → ℝ)) :
    Set (Fin n → ℝ) :=
  {p ∈ P | ∀ d : Fin n → ℝ, p + d ∈ P → lowerDiniDeriv f p d ≤ 0}

lemma directionalStationarySet_def {n : ℕ} (f : (Fin n → ℝ) → ℝ) (P : Set (Fin n → ℝ)) :
    directionalStationarySet f P =
      {p ∈ P | ∀ d : Fin n → ℝ, p + d ∈ P → lowerDiniDeriv f p d ≤ 0} := by rfl

@[simp]
theorem mem_directionalStationarySet_iff {n : ℕ} {f : (Fin n → ℝ) → ℝ} {P : Set (Fin n → ℝ)}
    {p : Fin n → ℝ} :
    p ∈ directionalStationarySet f P ↔
      p ∈ P ∧ ∀ d : Fin n → ℝ, p + d ∈ P → lowerDiniDeriv f p d ≤ 0 := by rfl

/-- Minorizer gap $c(q) = f(q) - g(q \mid q)$ between an objective $f$ and surrogate $g$. -/
def mmMinorizerGap {n : ℕ} (f : (Fin n → ℝ) → ℝ) (g : (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (q : Fin n → ℝ) : ℝ :=
  f q - g q q

lemma mmMinorizerGap_def {n : ℕ} (f : (Fin n → ℝ) → ℝ) (g : (Fin n → ℝ) → (Fin n → ℝ) → ℝ) :
    mmMinorizerGap f g = fun q ↦ f q - g q q := by rfl

@[simp]
theorem mmMinorizerGap_apply {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (g : (Fin n → ℝ) → (Fin n → ℝ) → ℝ) (q : Fin n → ℝ) :
    mmMinorizerGap f g q = f q - g q q := by rfl

private lemma tendsto_sum_finset {ι α : Type*} {l : Filter α} {s : Finset ι} {f : ι → α → ℝ}
    {a : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert j t hjt ih =>
    simp only [Finset.sum_insert hjt]
    exact (hf j (Finset.mem_insert_self j t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_sum_finset {ι X : Type*} [TopologicalSpace X] {s : Finset ι}
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert j t hjt ih =>
    have heq : (fun x ↦ ∑ i ∈ insert j t, f i x) = fun x ↦ f j x + ∑ i ∈ t, f i x := by
      ext x; exact Finset.sum_insert hjt
    rw [heq]
    exact (hf j (Finset.mem_insert_self j t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousAt_log_comp {X : Type*} [TopologicalSpace X] {g : X → ℝ} {x : X}
    (hg : ContinuousAt g x) (hne : g x ≠ 0) :
    ContinuousAt (fun z ↦ Real.log (g z)) x :=
  ContinuousAt.comp (g := Real.log) (f := g) (Real.continuousAt_log hne) hg

private lemma lowerDiniDeriv_le_of_tendsto_secant_diff {E : Type*} [AddCommGroup E] [Module ℝ E]
    {F₁ F₂ : E → ℝ} {p₀ d : E}
    (htend : Tendsto (fun t : ℝ ↦ (F₁ (p₀ + t • d) - F₁ p₀) / t - (F₂ (p₀ + t • d) - F₂ p₀) / t)
      (𝓝[>] 0) (𝓝 0)) :
    lowerDiniDeriv F₁ p₀ d ≤ lowerDiniDeriv F₂ p₀ d := by
  refine le_of_forall_gt fun y hy ↦ ?_
  obtain ⟨c₁, hlt₁, hc₁y⟩ := EReal.exists_between_coe_real hy
  obtain ⟨c₂, hc₁c₂, hc₂y⟩ := EReal.exists_between_coe_real hc₁y
  have hε : 0 < c₂ - c₁ := sub_pos.mpr (EReal.coe_lt_coe_iff.mp hc₁c₂)
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      |(F₁ (p₀ + t • d) - F₁ p₀) / t - (F₂ (p₀ + t • d) - F₂ p₀) / t| < c₂ - c₁ := by
    simpa [Real.dist_eq] using Metric.tendsto_nhds.mp htend (c₂ - c₁) hε
  have hfreq : ∃ᶠ t in 𝓝[>] (0 : ℝ), (F₂ (p₀ + t • d) - F₂ p₀) / t < c₁ := by
    by_contra hnot
    rw [Filter.not_frequently] at hnot
    have hge : (c₁ : EReal) ≤ lowerDiniDeriv F₂ p₀ d :=
      le_lowerDiniDeriv_of_eventually <| hnot.mono fun _ ht ↦
        EReal.coe_le_coe_iff.mpr (not_lt.mp ht)
    exact not_le_of_gt hlt₁ hge
  refine (lowerDiniDeriv_le_of_frequently ?_).trans_lt hc₂y
  exact (hfreq.and_eventually hev).mono fun t ⟨ht₁, ht₂⟩ ↦
    EReal.coe_le_coe_iff.mpr (by linarith [(abs_lt.mp ht₂).2])

/-- Tangent inner maps with identical values and Fréchet derivatives at $p_0$ induce identical
`lowerDiniDeriv` under any $\ell_1$-Lipschitz outer map $\Phi$. -/
theorem lowerDiniDeriv_comp_eq_of_hasFDerivAt {K n : ℕ} {Φ : (Fin K → ℝ) → ℝ}
    (hΦ : ∀ u v : Fin K → ℝ, |Φ u - Φ v| ≤ ∑ k, |u k - v k|)
    {r g : Fin K → (Fin n → ℝ) → ℝ} {L : Fin K → (Fin n → ℝ) →L[ℝ] ℝ} {p₀ d : Fin n → ℝ}
    (hval : ∀ k, r k p₀ = g k p₀)
    (hderiv : ∀ k, HasFDerivAt (r k) (L k) p₀ ∧ HasFDerivAt (g k) (L k) p₀) :
    lowerDiniDeriv (fun p ↦ Φ (fun k ↦ r k p)) p₀ d =
      lowerDiniDeriv (fun p ↦ Φ (fun k ↦ g k p)) p₀ d := by
  have hsec : ∀ {r' g' : Fin K → (Fin n → ℝ) → ℝ},
      (∀ k, r' k p₀ = g' k p₀) →
      (∀ k, HasFDerivAt (r' k) (L k) p₀ ∧ HasFDerivAt (g' k) (L k) p₀) →
      Tendsto (fun t : ℝ ↦
        (Φ (fun k ↦ r' k (p₀ + t • d)) - Φ (fun k ↦ r' k p₀)) / t -
          (Φ (fun k ↦ g' k (p₀ + t • d)) - Φ (fun k ↦ g' k p₀)) / t)
        (𝓝[>] 0) (𝓝 0) := by
    intro r' g' hv hd
    have h₀ : (fun k ↦ r' k p₀) = fun k ↦ g' k p₀ := funext hv
    have hrayDeriv : HasDerivAt (fun s : ℝ ↦ p₀ + s • d) d 0 := by
      have h1 : HasDerivAt (fun s : ℝ ↦ s • d) ((1 : ℝ) • d) 0 := (hasDerivAt_id 0).smul_const d
      rw [one_smul] at h1
      exact h1.const_add p₀
    have hk_lim : ∀ k : Fin K, Tendsto (fun t : ℝ ↦
        |(r' k (p₀ + t • d) - r' k p₀) / t - (g' k (p₀ + t • d) - g' k p₀) / t|)
        (𝓝[>] 0) (𝓝 0) := fun k ↦ by
      have hp0 : p₀ = p₀ + (0 : ℝ) • d := by simp
      have hdr : HasDerivAt (fun s : ℝ ↦ r' k (p₀ + s • d)) (L k d) 0 :=
        (hd k).1.comp_hasDerivAt_of_eq 0 hrayDeriv hp0
      have hdg : HasDerivAt (fun s : ℝ ↦ g' k (p₀ + s • d)) (L k d) 0 :=
        (hd k).2.comp_hasDerivAt_of_eq 0 hrayDeriv hp0
      have hsub := (hdr.sub hdg).tendsto_slope_zero_right
      rw [sub_self] at hsub
      have hsub' : Tendsto (fun t : ℝ ↦
          (r' k (p₀ + t • d) - r' k p₀) / t - (g' k (p₀ + t • d) - g' k p₀) / t)
          (𝓝[>] 0) (𝓝 0) :=
        hsub.congr fun t ↦ by dsimp; simp [div_eq_inv_mul]; ring
      simpa using hsub'.abs
    have hsum_lim : Tendsto (fun t : ℝ ↦ ∑ k : Fin K,
        |(r' k (p₀ + t • d) - r' k p₀) / t - (g' k (p₀ + t • d) - g' k p₀) / t|)
        (𝓝[>] 0) (𝓝 0) := by
      simpa using tendsto_sum_finset (s := (Finset.univ : Finset (Fin K))) fun k _ ↦ hk_lim k
    refine squeeze_zero_norm' ?_ hsum_lim
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [Real.norm_eq_abs, h₀, show (Φ (fun k ↦ r' k (p₀ + t • d)) - Φ (fun k ↦ g' k p₀)) / t -
        (Φ (fun k ↦ g' k (p₀ + t • d)) - Φ (fun k ↦ g' k p₀)) / t =
      (Φ (fun k ↦ r' k (p₀ + t • d)) - Φ (fun k ↦ g' k (p₀ + t • d))) / t by ring,
      abs_div, abs_of_pos ht]
    calc
      |Φ (fun k ↦ r' k (p₀ + t • d)) - Φ (fun k ↦ g' k (p₀ + t • d))| / t
        ≤ (∑ k, |r' k (p₀ + t • d) - g' k (p₀ + t • d)|) / t :=
          div_le_div_of_nonneg_right (hΦ _ _) ht.le
      _ = ∑ k, |(r' k (p₀ + t • d) - r' k p₀) / t - (g' k (p₀ + t • d) - g' k p₀) / t| := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [hv k, show (r' k (p₀ + t • d) - g' k p₀) / t -
              (g' k (p₀ + t • d) - g' k p₀) / t =
            (r' k (p₀ + t • d) - g' k (p₀ + t • d)) / t by ring, abs_div, abs_of_pos ht]
  exact le_antisymm (lowerDiniDeriv_le_of_tendsto_secant_diff (hsec hval hderiv))
    (lowerDiniDeriv_le_of_tendsto_secant_diff
      (hsec (fun k ↦ (hval k).symm) (fun k ↦ ⟨(hderiv k).2, (hderiv k).1⟩)))

/-- Objective convergence and cluster-point existence for any monotone sequence in $P$ with
compact initial superlevel set $S_0 = \{ y \in P \mid f(p_0) \le f(y) \}$. -/
theorem mm_monotone_tendsto_and_clusterPt {n : ℕ} {f : (Fin n → ℝ) → ℝ} {P : Set (Fin n → ℝ)}
    (hf_cont : ContinuousOn f P) {p : ℕ → Fin n → ℝ} (hp : ∀ i, p i ∈ P)
    (hmono : Monotone (fun i ↦ f (p i))) (hS₀ : IsCompact {y ∈ P | f (p 0) ≤ f y}) :
    (∃ vStar : ℝ, Tendsto (fun i ↦ f (p i)) atTop (𝓝 vStar)) ∧
      (∃ pStar ∈ {y ∈ P | f (p 0) ≤ f y}, MapClusterPt pStar atTop p) := by
  have hpS₀ : ∀ i, p i ∈ {y ∈ P | f (p 0) ≤ f y} := fun i ↦ ⟨hp i, hmono (Nat.zero_le i)⟩
  have hbdd_img : BddAbove (f '' {y ∈ P | f (p 0) ≤ f y}) :=
    (hS₀.image_of_continuousOn (hf_cont.mono fun _ hy ↦ hy.1)).bddAbove
  obtain ⟨M, hM⟩ := hbdd_img
  have hbdd_range : BddAbove (Set.range (fun i ↦ f (p i))) :=
    ⟨M, by rintro _ ⟨i, rfl⟩; exact hM ⟨p i, hpS₀ i, rfl⟩⟩
  refine ⟨⟨_, tendsto_atTop_ciSup hmono hbdd_range⟩,
    hS₀.exists_mapClusterPt (Filter.tendsto_principal.mpr (Filter.Eventually.of_forall hpS₀))⟩

/-- General local-domain MM stationarity theorem: if a cluster point $p^*$ of a monotone sequence
$p_i \in P$ admits a neighborhood $W \in \mathcal{N}(p^*)$ on which the surrogate $g$ is jointly
continuous, satisfies the step inequality $g(y \mid p_i) + c(p_i) \le f(p_{i+1})$, and shares its
`lowerDiniDeriv` with $f$ along feasible directions, then
$p^* \in \mathrm{directionalStationarySet}(f, P)$. -/
theorem mm_local_clusterPt_stationary {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    {g : (Fin n → ℝ) → (Fin n → ℝ) → ℝ} {P : Set (Fin n → ℝ)} (hP : Convex ℝ P)
    (hf_cont : ContinuousOn f P) {p : ℕ → Fin n → ℝ} (hp : ∀ i, p i ∈ P)
    (hmono : Monotone (fun i ↦ f (p i))) (hS₀ : IsCompact {y ∈ P | f (p 0) ≤ f y})
    {pStar : Fin n → ℝ} (hclus : MapClusterPt pStar atTop p)
    {W : Set (Fin n → ℝ)} (hW : W ∈ 𝓝 pStar)
    (hg_cont : ContinuousOn (fun yq : (Fin n → ℝ) × (Fin n → ℝ) ↦ g yq.1 yq.2)
      ((W ∩ P) ×ˢ (W ∩ P)))
    (hstep : ∀ i, p i ∈ W ∩ P → ∀ y ∈ W ∩ P, g y (p i) + mmMinorizerGap f g (p i) ≤ f (p (i + 1)))
    (hdini : ∀ d : Fin n → ℝ, pStar + d ∈ P →
      lowerDiniDeriv f pStar d = lowerDiniDeriv (fun y ↦ g y pStar) pStar d) :
    pStar ∈ directionalStationarySet f P := by
  obtain ⟨⟨vStar, hvStar⟩, _⟩ := mm_monotone_tendsto_and_clusterPt hf_cont hp hmono hS₀
  obtain ⟨ψ, hψ_mono, hψ_lim⟩ := hclus.tendsto_subseq
  have hpS₀ : ∀ i, p i ∈ {y ∈ P | f (p 0) ≤ f y} := fun i ↦ ⟨hp i, hmono (Nat.zero_le i)⟩
  have hpStar_mem : pStar ∈ P :=
    (hS₀.isClosed.mem_of_tendsto hψ_lim (Filter.Eventually.of_forall fun j ↦ hpS₀ (ψ j))).1
  have hf_sub : Tendsto (fun j ↦ f (p (ψ j))) atTop (𝓝 (f pStar)) :=
    (hf_cont pStar hpStar_mem).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hψ_lim
        (Filter.Eventually.of_forall fun j ↦ hp (ψ j)))
  have hv_eq : vStar = f pStar := tendsto_nhds_unique (hvStar.comp hψ_mono.tendsto_atTop) hf_sub
  subst hv_eq
  refine ⟨hpStar_mem, fun d hd ↦ ?_⟩
  rw [hdini d hd]
  have hray_cont : Continuous (fun t : ℝ ↦ pStar + t • d) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hray_W : ∀ᶠ t in 𝓝 (0 : ℝ), pStar + t • d ∈ W :=
    hray_cont.continuousAt.preimage_mem_nhds (by simpa using hW)
  have hev_t : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < 1 ∧ pStar + t • d ∈ W :=
    eventually_nhdsWithin_of_eventually_nhds (Filter.inter_mem (Iio_mem_nhds zero_lt_one) hray_W)
  refine lowerDiniDeriv_le_of_frequently ?_
  refine (hev_t.and self_mem_nhdsWithin).frequently.mono fun t ⟨⟨ht1, htW⟩, (ht0 : 0 < t)⟩ ↦ ?_
  have htP : pStar + t • d ∈ P := by
    have hcomb : (1 - t) • pStar + t • (pStar + d) = pStar + t • d := by
      ext k; simp [Pi.add_apply, Pi.smul_apply]; ring
    rw [← hcomb]
    exact hP hpStar_mem hd (by linarith) ht0.le (by ring)
  have htWP : pStar + t • d ∈ W ∩ P := ⟨htW, htP⟩
  have hpStarWP : pStar ∈ W ∩ P := ⟨mem_of_mem_nhds hW, hpStar_mem⟩
  have hψ_WP : ∀ᶠ j in atTop, p (ψ j) ∈ W ∩ P :=
    (hψ_lim.eventually hW).mono fun j hj ↦ ⟨hj, hp (ψ j)⟩
  have hg_yt :
      Tendsto (fun j ↦ g (pStar + t • d) (p (ψ j))) atTop (𝓝 (g (pStar + t • d) pStar)) := by
    have hpair : Tendsto (fun j ↦ (pStar + t • d, p (ψ j))) atTop
        (𝓝[(W ∩ P) ×ˢ (W ∩ P)] (pStar + t • d, pStar)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_const_nhds.prodMk_nhds hψ_lim) (hψ_WP.mono fun j hj ↦ ⟨htWP, hj⟩)
    exact (hg_cont (pStar + t • d, pStar) ⟨htWP, hpStarWP⟩).tendsto.comp hpair
  have hg_diag : Tendsto (fun j ↦ g (p (ψ j)) (p (ψ j))) atTop (𝓝 (g pStar pStar)) := by
    have hpair : Tendsto (fun j ↦ (p (ψ j), p (ψ j))) atTop
        (𝓝[(W ∩ P) ×ˢ (W ∩ P)] (pStar, pStar)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (hψ_lim.prodMk_nhds hψ_lim) (hψ_WP.mono fun j hj ↦ ⟨hj, hj⟩)
    exact (hg_cont (pStar, pStar) ⟨hpStarWP, hpStarWP⟩).tendsto.comp hpair
  have hf_next : Tendsto (fun j ↦ f (p (ψ j + 1))) atTop (𝓝 (f pStar)) :=
    hvStar.comp (StrictMono.tendsto_atTop fun a b hab ↦ Nat.add_lt_add_right (hψ_mono hab) 1)
  have hlim_lhs : Tendsto (fun j ↦ g (pStar + t • d) (p (ψ j)) + mmMinorizerGap f g (p (ψ j)))
      atTop (𝓝 (g (pStar + t • d) pStar + (f pStar - g pStar pStar))) :=
    hg_yt.add (hf_sub.sub hg_diag)
  have hineq : g (pStar + t • d) pStar + (f pStar - g pStar pStar) ≤ f pStar :=
    le_of_tendsto_of_tendsto hlim_lhs hf_next
      (hψ_WP.mono fun j hj ↦ hstep (ψ j) hj (pStar + t • d) htWP)
  have hle_val : g (pStar + t • d) pStar ≤ g pStar pStar := by linarith
  exact EReal.coe_le_coe_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) ht0.le)

/-- Global-minorant MM convergence theorem matching Appendix C Conditions 1–3 verbatim. -/
theorem mm_global_convergence {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    {g : (Fin n → ℝ) → (Fin n → ℝ) → ℝ} {P : Set (Fin n → ℝ)} (hP : Convex ℝ P)
    (hf_cont : ContinuousOn f P)
    (hg_cont : ContinuousOn (fun yq : (Fin n → ℝ) × (Fin n → ℝ) ↦ g yq.1 yq.2) (P ×ˢ P))
    (hminor : ∀ y ∈ P, ∀ q ∈ P, g y q + mmMinorizerGap f g q ≤ f y)
    (hdini : ∀ q ∈ P, ∀ d : Fin n → ℝ, q + d ∈ P →
      lowerDiniDeriv f q d = lowerDiniDeriv (fun y ↦ g y q) q d)
    {p : ℕ → Fin n → ℝ} (hp : ∀ i, p i ∈ P)
    (hmax : ∀ i, IsMaxOn (fun y ↦ g y (p i)) P (p (i + 1)))
    (hS₀ : IsCompact {y ∈ P | f (p 0) ≤ f y}) :
    Monotone (fun i ↦ f (p i)) ∧
      (∃ vStar : ℝ, Tendsto (fun i ↦ f (p i)) atTop (𝓝 vStar)) ∧
      (∃ pStar ∈ {y ∈ P | f (p 0) ≤ f y},
        MapClusterPt pStar atTop p ∧ pStar ∈ directionalStationarySet f P) ∧
      (∀ pStar, MapClusterPt pStar atTop p → pStar ∈ directionalStationarySet f P) ∧
      Tendsto (fun i ↦ Metric.infDist (p i) (directionalStationarySet f P)) atTop (𝓝 0) ∧
      (∀ pStar, Tendsto p atTop (𝓝 pStar) → pStar ∈ directionalStationarySet f P) := by
  have hstep_all : ∀ i, ∀ y ∈ P, g y (p i) + mmMinorizerGap f g (p i) ≤ f (p (i + 1)) := by
    intro i y hy
    have h1 : g y (p i) ≤ g (p (i + 1)) (p i) := hmax i hy
    have h2 := hminor (p (i + 1)) (hp (i + 1)) (p i) (hp i)
    linarith
  have hmono : Monotone (fun i ↦ f (p i)) := monotone_nat_of_le_succ fun i ↦ by
    have h := hstep_all i (p i) (hp i)
    rw [mmMinorizerGap_apply] at h; linarith
  obtain ⟨hv, ⟨pStar₀, hpStar₀_S₀, hclus₀⟩⟩ :=
    mm_monotone_tendsto_and_clusterPt hf_cont hp hmono hS₀
  have hclus_stat : ∀ pStar, MapClusterPt pStar atTop p →
      pStar ∈ directionalStationarySet f P := fun pStar hcl ↦ by
    obtain ⟨ψ, _, hψ_lim⟩ := hcl.tendsto_subseq
    have hpS₀ : ∀ i, p i ∈ {y ∈ P | f (p 0) ≤ f y} := fun i ↦ ⟨hp i, hmono (Nat.zero_le i)⟩
    have hpStarP : pStar ∈ P :=
      (hS₀.isClosed.mem_of_tendsto hψ_lim (Filter.Eventually.of_forall fun j ↦ hpS₀ (ψ j))).1
    exact mm_local_clusterPt_stationary hP hf_cont hp hmono hS₀ hcl Filter.univ_mem
      (by simpa [Set.univ_inter] using hg_cont)
      (fun i _ y hy ↦ hstep_all i y hy.2) (hdini pStar hpStarP)
  have hdist : Tendsto (fun i ↦ Metric.infDist (p i) (directionalStationarySet f P))
      atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    by_contra hnot
    rw [Filter.not_eventually] at hnot
    have hpS₀ : ∀ i, p i ∈ {y ∈ P | f (p 0) ≤ f y} := fun i ↦ ⟨hp i, hmono (Nat.zero_le i)⟩
    have hfreq : ∃ᶠ i in atTop, p i ∈ {y ∈ P | f (p 0) ≤ f y} ∩
        {y | ε ≤ Metric.infDist y (directionalStationarySet f P)} := by
      refine hnot.mono fun i hi ↦ ⟨hpS₀ i, ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg] at hi
      exact not_lt.mp hi
    have hcomp : IsCompact ({y ∈ P | f (p 0) ≤ f y} ∩
        {y | ε ≤ Metric.infDist y (directionalStationarySet f P)}) :=
      hS₀.inter_right (isClosed_le continuous_const (Metric.continuous_infDist_pt _))
    obtain ⟨qStar, ⟨_, hε_le⟩, hq_clus⟩ := hcomp.exists_mapClusterPt_of_frequently hfreq
    change ε ≤ Metric.infDist qStar (directionalStationarySet f P) at hε_le
    have hzero := Metric.infDist_zero_of_mem (hclus_stat qStar hq_clus)
    linarith
  refine ⟨hmono, hv, ⟨pStar₀, hpStar₀_S₀, hclus₀, hclus_stat pStar₀ hclus₀⟩, hclus_stat, hdist,
    fun pStar hlim ↦ hclus_stat pStar hlim.mapClusterPt⟩

/-! ### 2. Continuity, Interference-Free Upper Bound, and Superlevel Compactness -/

/-- Continuity of `signalPower` in the power vector $p$ for each user $k$. -/
theorem continuous_signalPower {K : ℕ} (h : Fin K → Fin K → ℂ) (k : Fin K) :
    Continuous (fun p : Fin K → ℝ ↦ signalPower h p k) := by
  have heq : (fun p : Fin K → ℝ ↦ signalPower h p k) = fun p ↦ p k * ‖h k k‖ ^ 2 := by
    ext p; exact signalPower_apply h p k
  rw [heq]; exact (continuous_apply k).mul continuous_const

/-- Continuity of `interfNoisePower` in the power vector $p$ for each user $k$. -/
theorem continuous_interfNoisePower {K : ℕ} (h : Fin K → Fin K → ℂ) (σSq : ℝ)
    (k : Fin K) : Continuous (fun p : Fin K → ℝ ↦ interfNoisePower h σSq p k) := by
  have heq : (fun p : Fin K → ℝ ↦ interfNoisePower h σSq p k) =
      fun p ↦ (∑ j ∈ Finset.univ.erase k, p j * ‖h j k‖ ^ 2) + σSq := by
    ext p; exact interfNoisePower_apply h σSq p k
  rw [heq]
  exact (continuous_sum_finset fun j _ ↦ (continuous_apply j).mul continuous_const).add
    continuous_const

/-- Joint continuity of `qftInnerArg` in `(x, p)` for each user $k$. -/
theorem continuous_qftInnerArg_pair {K : ℕ} (h : Fin K → Fin K → ℂ) (σSq : ℝ) (k : Fin K) :
    Continuous (fun xp : (Fin K → ℝ) × (Fin K → ℝ) ↦ qftInnerArg h σSq xp.1 xp.2 k) := by
  have heq : (fun xp : (Fin K → ℝ) × (Fin K → ℝ) ↦ qftInnerArg h σSq xp.1 xp.2 k) =
      fun xp ↦ 1 + 2 * xp.1 k * Real.sqrt (signalPower h xp.2 k) -
        (xp.1 k) ^ 2 * interfNoisePower h σSq xp.2 k := by
    ext xp; exact qftInnerArg_apply h σSq xp.1 xp.2 k
  rw [heq]
  have hx : Continuous (fun xp : (Fin K → ℝ) × (Fin K → ℝ) ↦ xp.1 k) :=
    (continuous_apply k).comp (continuous_fst (X := Fin K → ℝ) (Y := Fin K → ℝ))
  have hsig : Continuous (fun xp : (Fin K → ℝ) × (Fin K → ℝ) ↦ signalPower h xp.2 k) :=
    (continuous_signalPower h k).comp (continuous_snd (X := Fin K → ℝ) (Y := Fin K → ℝ))
  have hint : Continuous (fun xp : (Fin K → ℝ) × (Fin K → ℝ) ↦ interfNoisePower h σSq xp.2 k) :=
    (continuous_interfNoisePower h σSq k).comp (continuous_snd (X := Fin K → ℝ) (Y := Fin K → ℝ))
  exact (continuous_const.add ((continuous_const.mul hx).mul (Real.continuous_sqrt.comp hsig))).sub
    ((hx.pow 2).mul hint)

/-- Continuity of `shortTermSLqPObj` on `shortTermFeasibleSet K Pmax` when $\sigma^2 > 0$. -/
theorem continuousOn_shortTermSLqPObj {K : ℕ} (m : ℕ) (h : Fin K → Fin K → ℂ) {σSq : ℝ}
    (hσ : 0 < σSq) (Pmax : ℝ) :
    ContinuousOn (shortTermSLqPObj m h σSq) (shortTermFeasibleSet K Pmax) := by
  have hr : ContinuousOn (interfRate h σSq) (shortTermFeasibleSet K Pmax) := by
    rw [continuousOn_pi]
    intro k p hp
    have hp_nn : ∀ j, 0 ≤ p j := fun j ↦ (mem_shortTermFeasibleSet_iff.mp hp j).1
    have hB_pos := interfNoisePower_pos h hσ hp_nn k
    have hratio_cont : ContinuousAt (fun q : Fin K → ℝ ↦
        1 + signalPower h q k / interfNoisePower h σSq q k) p :=
      continuousAt_const.add ((continuous_signalPower h k).continuousAt.div
        (continuous_interfNoisePower h σSq k).continuousAt hB_pos.ne')
    have hpos : 0 < 1 + signalPower h p k / interfNoisePower h σSq p k := by
      linarith [div_nonneg (signalPower_nonneg h (hp_nn k)) hB_pos.le]
    have hlog := continuousAt_log_comp hratio_cont hpos.ne'
    have heq : (fun q ↦ interfRate h σSq q k) =
        fun q ↦ Real.log (1 + signalPower h q k / interfNoisePower h σSq q k) := by
      ext q; exact interfRate_apply h σSq q k
    rw [heq]; exact hlog.continuousWithinAt
  have heq : shortTermSLqPObj m h σSq = (slqp m) ∘ (interfRate h σSq) := by
    ext p; exact shortTermSLqPObj_apply m h σSq p
  rw [heq]; exact (continuous_slqp m).comp_continuousOn hr

/-- Interference-free sum-rate upper bound on `shortTermSLqPObj` over `shortTermFeasibleSet`. -/
theorem shortTermSLqPObj_le_sum_sup {K : ℕ} [NeZero K] (m : ℕ) (h : Fin K → Fin K → ℂ)
    {σSq Pmax : ℝ} (hσ : 0 < σSq) (hm : m ≤ K) {p : Fin K → ℝ}
    (hp : p ∈ shortTermFeasibleSet K Pmax) :
    shortTermSLqPObj m h σSq p ≤
      (K : ℝ) * Finset.univ.sup' Finset.univ_nonempty
        (fun k ↦ Real.log (1 + Pmax * ‖h k k‖ ^ 2 / σSq)) := by
  have hp_nn : ∀ j, 0 ≤ p j := fun j ↦ (mem_shortTermFeasibleSet_iff.mp hp j).1
  have hr_nn : 0 ≤ interfRate h σSq p := fun k ↦ interfRate_nonneg h hσ hp_nn k
  let U := Finset.univ.sup' Finset.univ_nonempty
    (fun k : Fin K ↦ Real.log (1 + Pmax * ‖h k k‖ ^ 2 / σSq))
  have hr_le : ∀ k : Fin K, interfRate h σSq p k ≤ U := fun k ↦ by
    have hpk := (mem_shortTermFeasibleSet_iff.mp hp k).2
    have hA_le : signalPower h p k ≤ Pmax * ‖h k k‖ ^ 2 := by
      rw [signalPower_apply]; exact mul_le_mul_of_nonneg_right hpk (sq_nonneg _)
    have hB_ge : σSq ≤ interfNoisePower h σSq p k := le_interfNoisePower h σSq hp_nn k
    have hB_pos : 0 < interfNoisePower h σSq p k := interfNoisePower_pos h hσ hp_nn k
    have hdiv_le : signalPower h p k / interfNoisePower h σSq p k ≤ Pmax * ‖h k k‖ ^ 2 / σSq := by
      calc
        signalPower h p k / interfNoisePower h σSq p k
          ≤ (Pmax * ‖h k k‖ ^ 2) / interfNoisePower h σSq p k :=
            div_le_div_of_nonneg_right hA_le hB_pos.le
        _ ≤ Pmax * ‖h k k‖ ^ 2 / σSq :=
            div_le_div_of_nonneg_left (mul_nonneg (hp_nn k |>.trans hpk) (sq_nonneg _)) hσ hB_ge
    have hpos : 0 < 1 + signalPower h p k / interfNoisePower h σSq p k := by
      linarith [div_nonneg (signalPower_nonneg h (hp_nn k)) hB_pos.le]
    rw [interfRate_apply]
    exact (Real.log_le_log hpos (by linarith)).trans
      (Finset.le_sup' (fun j : Fin K ↦ Real.log (1 + Pmax * ‖h j j‖ ^ 2 / σSq))
        (Finset.mem_univ k))
  calc
    shortTermSLqPObj m h σSq p = slqp m (interfRate h σSq p) := shortTermSLqPObj_apply m h σSq p
    _ ≤ slqp K (interfRate h σSq p) := slqp_le_slqp_of_le hr_nn hm
    _ = ∑ k, interfRate h σSq p k := slqp_full_eq_sum _
    _ ≤ ∑ _k : Fin K, U := Finset.sum_le_sum fun k _ ↦ hr_le k
    _ = (K : ℝ) * U := by simp [Finset.sum_const, nsmul_eq_mul]

/-- Compactness of every superlevel set of `shortTermSLqPObj` on `shortTermFeasibleSet K Pmax`. -/
theorem isCompact_shortTermSLqPObj_superlevel {K : ℕ} (m : ℕ) (h : Fin K → Fin K → ℂ)
    {σSq : ℝ} (hσ : 0 < σSq) (Pmax c : ℝ) :
    IsCompact {p ∈ shortTermFeasibleSet K Pmax | c ≤ shortTermSLqPObj m h σSq p} := by
  refine (isCompact_shortTermFeasibleSet K Pmax).of_isClosed_subset ?_ fun _ hp ↦ hp.1
  have heq : {p ∈ shortTermFeasibleSet K Pmax | c ≤ shortTermSLqPObj m h σSq p} =
      shortTermFeasibleSet K Pmax ∩ shortTermSLqPObj m h σSq ⁻¹' Set.Ici c := by
    ext p; simp [Set.mem_Ici]
  rw [heq]
  exact (continuousOn_shortTermSLqPObj m h hσ Pmax).preimage_isClosed_of_isClosed
    (isClosed_shortTermFeasibleSet K Pmax) isClosed_Ici

/-! ### 3. Shared Surrogate Fréchet Derivatives and Continuity -/

private lemma hasFDerivAt_signalPower {K : ℕ} (h : Fin K → Fin K → ℂ) (p₀ : Fin K → ℝ)
    (k : Fin K) :
    HasFDerivAt (fun p ↦ signalPower h p k)
      ((‖h k k‖ ^ 2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) k) p₀ := by
  have heq : (fun p : Fin K → ℝ ↦ signalPower h p k) = fun p ↦ ‖h k k‖ ^ 2 * p k := by
    ext p; rw [signalPower_apply]; ring
  rw [heq]
  exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) k).hasFDerivAt).const_mul
    (‖h k k‖ ^ 2)

private lemma hasFDerivAt_interfNoisePower {K : ℕ} (h : Fin K → Fin K → ℂ) (σSq : ℝ)
    (p₀ : Fin K → ℝ) (k : Fin K) :
    HasFDerivAt (fun p ↦ interfNoisePower h σSq p k)
      (∑ j ∈ Finset.univ.erase k,
        (‖h j k‖ ^ 2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) j) p₀ := by
  have hsum : HasFDerivAt
      (∑ j ∈ Finset.univ.erase k, fun p : Fin K → ℝ ↦ ‖h j k‖ ^ 2 * p j)
      (∑ j ∈ Finset.univ.erase k,
        (‖h j k‖ ^ 2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) j) p₀ :=
    HasFDerivAt.sum fun j _ ↦
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) j).hasFDerivAt).const_mul
        (‖h j k‖ ^ 2)
  refine (hsum.add_const σSq).congr_of_eventuallyEq (Eventually.of_forall fun p ↦ ?_)
  dsimp
  rw [interfNoisePower_apply, Finset.sum_apply]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Exact Fréchet derivative of user $k$'s rate $r_k(p) = \log(1 + A_k(p)/B_k(p))$ at $p_0$. -/
noncomputable def interfRateFDeriv {K : ℕ} (h : Fin K → Fin K → ℂ) (σSq : ℝ)
    (p₀ : Fin K → ℝ) (k : Fin K) : (Fin K → ℝ) →L[ℝ] ℝ :=
  let LA := (‖h k k‖ ^ 2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) k
  let LB := ∑ j ∈ Finset.univ.erase k,
    (‖h j k‖ ^ 2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) j
  (signalPower h p₀ k + interfNoisePower h σSq p₀ k)⁻¹ • (LA + LB) -
    (interfNoisePower h σSq p₀ k)⁻¹ • LB

lemma interfRateFDeriv_def {K : ℕ} (h : Fin K → Fin K → ℂ) (σSq : ℝ)
    (p₀ : Fin K → ℝ) (k : Fin K) :
    interfRateFDeriv h σSq p₀ k =
      ((signalPower h p₀ k + interfNoisePower h σSq p₀ k)⁻¹ •
        (((‖h k k‖ ^ 2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) k) +
          ∑ j ∈ Finset.univ.erase k,
            (‖h j k‖ ^ 2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) j) -
        (interfNoisePower h σSq p₀ k)⁻¹ •
          ∑ j ∈ Finset.univ.erase k,
            (‖h j k‖ ^ 2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) j) := by
  rfl

/-- Fréchet differentiability of `interfRate` at every feasible power vector $p_0$ (including
zero-power boundary points). -/
theorem hasFDerivAt_interfRate {K : ℕ} (h : Fin K → Fin K → ℂ) {σSq Pmax : ℝ} (hσ : 0 < σSq)
    {p₀ : Fin K → ℝ} (hp₀ : p₀ ∈ shortTermFeasibleSet K Pmax) (k : Fin K) :
    HasFDerivAt (fun p ↦ interfRate h σSq p k) (interfRateFDeriv h σSq p₀ k) p₀ := by
  have hp_nn : ∀ j, 0 ≤ p₀ j := fun j ↦ (mem_shortTermFeasibleSet_iff.mp hp₀ j).1
  let LA := (‖h k k‖ ^ 2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) k
  let LB := ∑ j ∈ Finset.univ.erase k,
    (‖h j k‖ ^ 2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) j
  have hA_fd := hasFDerivAt_signalPower h p₀ k
  have hB_fd := hasFDerivAt_interfNoisePower h σSq p₀ k
  have hB_pos := interfNoisePower_pos h hσ hp_nn k
  have hAB_pos : 0 < signalPower h p₀ k + interfNoisePower h σSq p₀ k :=
    add_pos_of_nonneg_of_pos (signalPower_nonneg h (hp_nn k)) hB_pos
  have hAB_fd : HasFDerivAt (fun p ↦ signalPower h p k + interfNoisePower h σSq p k)
      (LA + LB) p₀ := hA_fd.add hB_fd
  have hlogAB : HasFDerivAt
      (fun p ↦ Real.log (signalPower h p k + interfNoisePower h σSq p k))
      ((signalPower h p₀ k + interfNoisePower h σSq p₀ k)⁻¹ • (LA + LB)) p₀ :=
    (Real.hasDerivAt_log hAB_pos.ne').comp_hasFDerivAt
      (f := fun p ↦ signalPower h p k + interfNoisePower h σSq p k) p₀ hAB_fd
  have hlogB : HasFDerivAt (fun p ↦ Real.log (interfNoisePower h σSq p k))
      ((interfNoisePower h σSq p₀ k)⁻¹ • LB) p₀ :=
    (Real.hasDerivAt_log hB_pos.ne').comp_hasFDerivAt
      (f := fun p ↦ interfNoisePower h σSq p k) p₀ hB_fd
  have hopen : IsOpen {p : Fin K → ℝ | 0 < interfNoisePower h σSq p k ∧
      0 < signalPower h p k + interfNoisePower h σSq p k} :=
    (isOpen_lt continuous_const (continuous_interfNoisePower h σSq k)).inter
      (isOpen_lt continuous_const
        ((continuous_signalPower h k).add (continuous_interfNoisePower h σSq k)))
  have hev_pos : ∀ᶠ p in 𝓝 p₀, 0 < interfNoisePower h σSq p k ∧
      0 < signalPower h p k + interfNoisePower h σSq p k :=
    hopen.mem_nhds ⟨hB_pos, hAB_pos⟩
  rw [interfRateFDeriv_def]
  refine (hlogAB.sub hlogB).congr_of_eventuallyEq (hev_pos.mono fun p ⟨hBp, hABp⟩ ↦ ?_)
  dsimp
  rw [interfRate_apply, show 1 + signalPower h p k / interfNoisePower h σSq p k =
      (signalPower h p k + interfNoisePower h σSq p k) / interfNoisePower h σSq p k by
        field_simp [hBp.ne']; ring,
    Real.log_div hABp.ne' hBp.ne']

/-- Fréchet tangency of user $k$'s QFT auxiliary rate $\hat{r}_k(x_{\mathrm{opt}}(p^*), \cdot)$
with `interfRateFDeriv` whenever $0 < p^*_k \lor h_{k \to k} = 0$. -/
theorem hasFDerivAt_qftAuxRate_qftOptX {K : ℕ} (h : Fin K → Fin K → ℂ) {σSq Pmax : ℝ}
    (hσ : 0 < σSq) {pStar : Fin K → ℝ} (hpStar : pStar ∈ shortTermFeasibleSet K Pmax)
    (k : Fin K) (hreg : 0 < pStar k ∨ h k k = 0) :
    HasFDerivAt (fun p ↦ qftAuxRate h σSq (qftOptX h σSq pStar) p k)
      (interfRateFDeriv h σSq pStar k) pStar := by
  have hp_nn : ∀ j, 0 ≤ pStar j := fun j ↦ (mem_shortTermFeasibleSet_iff.mp hpStar j).1
  have hB_pos : 0 < interfNoisePower h σSq pStar k := interfNoisePower_pos h hσ hp_nn k
  by_cases hhk : h k k = 0
  · have hg0 : (fun p : Fin K → ℝ ↦ qftAuxRate h σSq (qftOptX h σSq pStar) p k) = fun _ ↦ 0 := by
      ext p; rw [qftAuxRate_apply, qftInnerArg_apply, qftOptX_apply, signalPower_apply]; simp [hhk]
    have hL0 : interfRateFDeriv h σSq pStar k = 0 := by
      ext v
      rw [interfRateFDeriv_def]
      simp [signalPower_apply, hhk]
    rw [hg0, hL0]
    exact hasFDerivAt_const (0 : ℝ) pStar
  · have hp_pos : 0 < pStar k := hreg.resolve_right hhk
    have hA_pos : 0 < signalPower h pStar k := by
      rw [signalPower_apply]; exact mul_pos hp_pos (sq_pos_of_pos (norm_pos_iff.mpr hhk))
    have hAB_pos : 0 < signalPower h pStar k + interfNoisePower h σSq pStar k := by linarith
    let LA := (‖h k k‖ ^ 2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) k
    let LB := ∑ j ∈ Finset.univ.erase k,
      (‖h j k‖ ^ 2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) j
    have hA_fd := hasFDerivAt_signalPower h pStar k
    have hB_fd := hasFDerivAt_interfNoisePower h σSq pStar k
    let Linner : (Fin K → ℝ) →L[ℝ] ℝ :=
      (interfNoisePower h σSq pStar k)⁻¹ • LA -
        (signalPower h pStar k / interfNoisePower h σSq pStar k ^ 2) • LB
    have hinner_qft : HasFDerivAt
        (fun p ↦ qftInnerArg h σSq (qftOptX h σSq pStar) p k) Linner pStar := by
      have hsqrt_fd : HasFDerivAt (fun p ↦ Real.sqrt (signalPower h p k))
          ((1 / (2 * Real.sqrt (signalPower h pStar k))) • LA) pStar :=
        (Real.hasDerivAt_sqrt hA_pos.ne').comp_hasFDerivAt
          (f := fun p ↦ signalPower h p k) pStar hA_fd
      have h1 := (hsqrt_fd.const_mul (2 * qftOptX h σSq pStar k)).const_add 1
      have h2 := hB_fd.const_mul ((qftOptX h σSq pStar k) ^ 2)
      have hsub := h1.sub h2
      have heq_fn : (fun p ↦ qftInnerArg h σSq (qftOptX h σSq pStar) p k) =
          fun p ↦ (1 + (2 * qftOptX h σSq pStar k) * Real.sqrt (signalPower h p k)) -
            (qftOptX h σSq pStar k) ^ 2 * interfNoisePower h σSq p k := by
        ext p; rw [qftInnerArg_apply]
      rw [heq_fn]
      refine hsub.congr_fderiv ?_
      ext v
      have hsqrt_pos : 0 < Real.sqrt (signalPower h pStar k) := Real.sqrt_pos.mpr hA_pos
      have hsq : Real.sqrt (signalPower h pStar k) ^ 2 = signalPower h pStar k :=
        Real.sq_sqrt hA_pos.le
      simp only [Linner, qftOptX_apply, sub_apply, smul_apply, smul_eq_mul]
      field_simp [hB_pos.ne', hsqrt_pos.ne']
      linear_combination -(LB v) * hsq
    have hu_pos : 0 < 1 + signalPower h pStar k / interfNoisePower h σSq pStar k := by
      linarith [div_nonneg hA_pos.le hB_pos.le]
    have hu_eq : qftInnerArg h σSq (qftOptX h σSq pStar) pStar k =
        1 + signalPower h pStar k / interfNoisePower h σSq pStar k :=
      qftInnerArg_qftOptX h hσ hpStar k
    have hqft_pos : 0 < qftInnerArg h σSq (qftOptX h σSq pStar) pStar k := by linarith
    have heq : (fun p ↦ qftAuxRate h σSq (qftOptX h σSq pStar) p k) =
        fun p ↦ Real.log (qftInnerArg h σSq (qftOptX h σSq pStar) p k) := by
      ext p; exact qftAuxRate_apply h σSq (qftOptX h σSq pStar) p k
    rw [heq]
    have hg_fd := (Real.hasDerivAt_log hqft_pos.ne').comp_hasFDerivAt
      (f := fun p ↦ qftInnerArg h σSq (qftOptX h σSq pStar) p k) pStar hinner_qft
    refine hg_fd.congr_fderiv ?_
    ext v
    rw [interfRateFDeriv_def, hu_eq]
    simp only [Linner, LA, LB, add_apply, sub_apply, smul_apply, smul_eq_mul]
    field_simp [hB_pos.ne', hAB_pos.ne', hu_pos.ne']
    ring

/-- Unconditional Fréchet tangency of user $k$'s LFT auxiliary rate
$\check{r}_k(x_{\mathrm{opt}}(p_0), \cdot)$ with `interfRateFDeriv` at every feasible $p_0$. -/
theorem hasFDerivAt_lftAuxRate_lftOptX {K : ℕ} (h : Fin K → Fin K → ℂ) {σSq Pmax : ℝ}
    (hσ : 0 < σSq) {p₀ : Fin K → ℝ} (hp₀ : p₀ ∈ shortTermFeasibleSet K Pmax) (k : Fin K) :
    HasFDerivAt (fun p ↦ lftAuxRate h σSq (lftOptX h σSq p₀) p k)
      (interfRateFDeriv h σSq p₀ k) p₀ := by
  have hp_nn : ∀ j, 0 ≤ p₀ j := fun j ↦ (mem_shortTermFeasibleSet_iff.mp hp₀ j).1
  let LA := (‖h k k‖ ^ 2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) k
  let LB := ∑ j ∈ Finset.univ.erase k,
    (‖h j k‖ ^ 2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) j
  have hA_fd := hasFDerivAt_signalPower h p₀ k
  have hB_fd := hasFDerivAt_interfNoisePower h σSq p₀ k
  have hB_pos := interfNoisePower_pos h hσ hp_nn k
  have hAB_pos : 0 < signalPower h p₀ k + interfNoisePower h σSq p₀ k :=
    add_pos_of_nonneg_of_pos (signalPower_nonneg h (hp_nn k)) hB_pos
  have hAB_fd : HasFDerivAt (fun p ↦ signalPower h p k + interfNoisePower h σSq p k)
      (LA + LB) p₀ := hA_fd.add hB_fd
  have hlogAB : HasFDerivAt
      (fun p ↦ Real.log (signalPower h p k + interfNoisePower h σSq p k))
      ((signalPower h p₀ k + interfNoisePower h σSq p₀ k)⁻¹ • (LA + LB)) p₀ :=
    (Real.hasDerivAt_log hAB_pos.ne').comp_hasFDerivAt
      (f := fun p ↦ signalPower h p k + interfNoisePower h σSq p k) p₀ hAB_fd
  have hlinB : HasFDerivAt
      (fun p ↦ (interfNoisePower h σSq p₀ k)⁻¹ * interfNoisePower h σSq p k)
      ((interfNoisePower h σSq p₀ k)⁻¹ • LB) p₀ :=
    hB_fd.const_mul (interfNoisePower h σSq p₀ k)⁻¹
  have hc := (hlogAB.sub hlinB).add_const (Real.log ((interfNoisePower h σSq p₀ k)⁻¹) + 1)
  have hopen : IsOpen {p : Fin K → ℝ | 0 < signalPower h p k + interfNoisePower h σSq p k} :=
    isOpen_lt continuous_const
      ((continuous_signalPower h k).add (continuous_interfNoisePower h σSq k))
  have hev_pos : ∀ᶠ p in 𝓝 p₀, 0 < signalPower h p k + interfNoisePower h σSq p k :=
    hopen.mem_nhds hAB_pos
  rw [interfRateFDeriv_def]
  refine hc.congr_of_eventuallyEq (hev_pos.mono fun p hABp ↦ ?_)
  dsimp
  have hx_pos : 0 < (interfNoisePower h σSq p₀ k)⁻¹ := inv_pos.mpr hB_pos
  rw [lftAuxRate_apply, lftOptX_apply, one_div, Real.log_mul hx_pos.ne' hABp.ne']
  ring

/-- Local joint positivity and continuity of the QFT minorant on a neighborhood of any feasible
point $p^* \in \mathrm{shortTermFeasibleSet}\,K\,P_{\max}$. -/
theorem exists_nhds_qftMinorant_continuousOn {K : ℕ} (m : ℕ) (h : Fin K → Fin K → ℂ)
    {σSq Pmax : ℝ} (hσ : 0 < σSq) {pStar : Fin K → ℝ}
    (hpStar : pStar ∈ shortTermFeasibleSet K Pmax) :
    ∃ W ∈ 𝓝 pStar,
      (∀ y ∈ W ∩ shortTermFeasibleSet K Pmax, ∀ q ∈ W ∩ shortTermFeasibleSet K Pmax,
        ∀ k, 0 < qftInnerArg h σSq (qftOptX h σSq q) y k) ∧
      ContinuousOn (fun yq : (Fin K → ℝ) × (Fin K → ℝ) ↦
        qftAuxObj m h σSq (qftOptX h σSq yq.2) yq.1)
        ((W ∩ shortTermFeasibleSet K Pmax) ×ˢ (W ∩ shortTermFeasibleSet K Pmax)) := by
  let P := shortTermFeasibleSet K Pmax
  let optSafe : (Fin K → ℝ) → Fin K → ℝ := fun q k ↦
    Real.sqrt (signalPower h q k) / max (interfNoisePower h σSq q k) σSq
  have hoptSafe_cont : Continuous optSafe := by
    refine continuous_pi fun k ↦ ?_
    refine (Real.continuous_sqrt.comp (continuous_signalPower h k)).div
      ((continuous_interfNoisePower h σSq k).max continuous_const) fun q ↦ ?_
    exact (lt_max_of_lt_right hσ).ne'
  have hoptSafe_eq : ∀ q ∈ P, optSafe q = qftOptX h σSq q := fun q hq ↦ by
    ext k
    have hq_nn : ∀ j, 0 ≤ q j := fun j ↦ (mem_shortTermFeasibleSet_iff.mp hq j).1
    rw [qftOptX_apply]
    simp only [optSafe, max_eq_left (le_interfNoisePower h σSq hq_nn k)]
  let argSafe : (Fin K → ℝ) × (Fin K → ℝ) → Fin K → ℝ := fun yq k ↦
    qftInnerArg h σSq (optSafe yq.2) yq.1 k
  have hargSafe_cont : Continuous argSafe :=
    continuous_pi fun k ↦ (continuous_qftInnerArg_pair h σSq k).comp
      ((hoptSafe_cont.comp (continuous_snd (X := Fin K → ℝ) (Y := Fin K → ℝ))).prodMk
        (continuous_fst (X := Fin K → ℝ) (Y := Fin K → ℝ)))
  have hargSafe_pStar : ∀ k, (1 / 2 : ℝ) < argSafe (pStar, pStar) k := fun k ↦ by
    change (1 / 2 : ℝ) < qftInnerArg h σSq (optSafe pStar) pStar k
    rw [hoptSafe_eq pStar hpStar]
    linarith [one_le_qftInnerArg_qftOptX h hσ hpStar k]
  have hopen_pair : IsOpen {yq : (Fin K → ℝ) × (Fin K → ℝ) | ∀ k, (1 / 2 : ℝ) < argSafe yq k} := by
    have heq : {yq : (Fin K → ℝ) × (Fin K → ℝ) | ∀ k, (1 / 2 : ℝ) < argSafe yq k} =
        ⋂ k : Fin K, {yq | (1 / 2 : ℝ) < argSafe yq k} := by ext yq; simp
    rw [heq]
    exact isOpen_iInter_of_finite fun k ↦
      isOpen_lt continuous_const ((continuous_apply k).comp hargSafe_cont)
  have hnhds_pair : {yq : (Fin K → ℝ) × (Fin K → ℝ) | ∀ k, (1 / 2 : ℝ) < argSafe yq k} ∈
      𝓝 (pStar, pStar) := hopen_pair.mem_nhds hargSafe_pStar
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hnhds_pair
  obtain ⟨U₁, hU₁, U₂, hU₂, hsub_U⟩ := hnhds_pair
  let W := U₁ ∩ U₂
  have hW : W ∈ 𝓝 pStar := Filter.inter_mem hU₁ hU₂
  have hW_pos : ∀ y ∈ W ∩ P, ∀ q ∈ W ∩ P, ∀ k, 0 < qftInnerArg h σSq (qftOptX h σSq q) y k := by
    intro y hy q hq k
    have hgt : (1 / 2 : ℝ) < argSafe (y, q) k := hsub_U ⟨hy.1.1, hq.1.2⟩ k
    change (1 / 2 : ℝ) < qftInnerArg h σSq (optSafe q) y k at hgt
    rw [hoptSafe_eq q hq.2] at hgt
    linarith
  refine ⟨W, hW, hW_pos, ?_⟩
  have hr : ContinuousOn (fun yq : (Fin K → ℝ) × (Fin K → ℝ) ↦
      qftAuxRate h σSq (qftOptX h σSq yq.2) yq.1) ((W ∩ P) ×ˢ (W ∩ P)) := by
    rw [continuousOn_pi]
    intro k yq ⟨hy, hq⟩
    have hpos : 0 < argSafe yq k := by
      change 0 < qftInnerArg h σSq (optSafe yq.2) yq.1 k
      rw [hoptSafe_eq yq.2 hq.2]; exact hW_pos yq.1 hy yq.2 hq k
    have hc : ContinuousAt (fun z : (Fin K → ℝ) × (Fin K → ℝ) ↦ Real.log (argSafe z k)) yq :=
      continuousAt_log_comp (((continuous_apply k).comp hargSafe_cont).continuousAt) hpos.ne'
    refine hc.continuousWithinAt.congr (fun z ⟨_, hzq⟩ ↦ ?_) ?_
    · dsimp [argSafe]; rw [qftAuxRate_apply, hoptSafe_eq z.2 hzq.2]
    · dsimp [argSafe]; rw [qftAuxRate_apply, hoptSafe_eq yq.2 hq.2]
  have heq : (fun yq : (Fin K → ℝ) × (Fin K → ℝ) ↦ qftAuxObj m h σSq (qftOptX h σSq yq.2) yq.1) =
      (slqp m) ∘ (fun yq : (Fin K → ℝ) × (Fin K → ℝ) ↦
        qftAuxRate h σSq (qftOptX h σSq yq.2) yq.1) := by
    ext yq; exact qftAuxObj_apply m h σSq _ _
  rw [heq]; exact (continuous_slqp m).comp_continuousOn hr

end Papers.arxiv_2403_16344
