module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jugal Garg, Yixin Tao, László A. Végh,
   "Approximating Competitive Equilibrium by Nash Welfare", arXiv:2402.09994 (v3),
   https://arxiv.org/abs/2402.09994v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_09994.Market
public import Papers.arxiv_2402_09994.Separable

/-!
# Disconnected Competitive Equilibria and Best-CE Inapproximability (`arxiv-2402.09994`)

Pareto-efficiency and compactness obstruction to simultaneous best-CE approximation (`intro.tex`
Remark 1.7, lines 125--127), isolated thrifty competitive equilibria (`examples.tex` Appendix E,
Example E.1 `\label{eg:1}`, lines 10--30), and isolated competitive equilibria without thriftiness
(`examples.tex` Example E.2 `\label{eg:non-thrifty}`, lines 33--61).

## Main declarations

- **Best-CE inapproximability**: `not_exists_forall_ge_max_thriftyCE`,
  `isCompact_setOf_isFeasibleAllocation`, `exists_eps_pos_not_exists_approx_best_thriftyCE`.
- **Disconnected thrifty CE (`eg:1`)**: `exA1Market`,
  `exA1_isThriftyCompetitiveEquilibrium_one`, `exA1_isThriftyCompetitiveEquilibrium_two`,
  `exA1_price2_isolated`, `exA1_alloc2_isolated`, `exA1_no_ptas_simultaneous_best_ce`.
- **Disconnected non-thrifty CE (`eg:non-thrifty`)**: `exA2Market`,
  `exA2_isCompetitiveEquilibrium_one`, `exA2_isCompetitiveEquilibrium_two`, `exA2_ce_price2_pos`,
  `exA2_ce_alloc02_eq_zero`, `exA2_ce_price0_pos_and_price1_pos`,
  `exA2_ce_alloc20_eq_zero_and_alloc21_eq_zero`, `exA2_ce_sum_prices_eq_three`,
  `exA2_price2_isolated`, `exA2_alloc2_isolated`.

## Source correspondence

- `intro.tex`, Remark 1.7 (lines 125--127):
  `not_exists_forall_ge_max_thriftyCE`, `exists_eps_pos_not_exists_approx_best_thriftyCE`.
- `examples.tex`, Appendix E:
  Example E.1 (`\label{eg:1}`, lines 10--30, `exA1_*`) and Example E.2
  (`\label{eg:non-thrifty}`, lines 33--61, `exA2_*`).

## Formalization notes

- None.
-/

@[expose] public section

open Filter
open scoped Topology

namespace Papers.arxiv_2402_09994

/-! ### Pareto and compactness obstruction to simultaneous best-CE approximation -/

/-- No feasible allocation simultaneously attains the agentwise maximum utility of two thrifty
competitive equilibria that differ in utility for at least one agent. -/
theorem not_exists_forall_ge_max_thriftyCE {A M : Type*} [Fintype A] [Fintype M]
    (FM : FisherMarket A M) {x₁ x₂ : A → M → ℝ} {p₁ p₂ : M → ℝ}
    (htce₁ : FM.IsThriftyCompetitiveEquilibrium x₁ p₁)
    (htce₂ : FM.IsThriftyCompetitiveEquilibrium x₂ p₂)
    (hne : ∃ i₀, FM.u i₀ (x₁ i₀) ≠ FM.u i₀ (x₂ i₀)) :
    ¬ ∃ z, IsFeasibleAllocation z ∧
      ∀ i, max (FM.u i (x₁ i)) (FM.u i (x₂ i)) ≤ FM.u i (z i) := by
  rintro ⟨z, hz_feas, hz_ge⟩; obtain ⟨i₀, hi₀⟩ := hne
  rcases lt_or_gt_of_ne hi₀ with hlt | hgt
  · have heq := pareto_efficient_of_isThriftyCompetitiveEquilibrium htce₁ hz_feas
      (fun i => le_trans (le_max_left _ _) (hz_ge i)) i₀
    linarith [le_trans (le_max_right (FM.u i₀ (x₁ i₀)) (FM.u i₀ (x₂ i₀))) (hz_ge i₀)]
  · have heq := pareto_efficient_of_isThriftyCompetitiveEquilibrium htce₂ hz_feas
      (fun i => le_trans (le_max_right _ _) (hz_ge i)) i₀
    linarith [le_trans (le_max_left (FM.u i₀ (x₁ i₀)) (FM.u i₀ (x₂ i₀))) (hz_ge i₀)]
/-- The set of feasible allocations in a finite-agent Fisher market is compact. -/
theorem isCompact_setOf_isFeasibleAllocation {A M : Type*} [Fintype A] :
    IsCompact {z : A → M → ℝ | IsFeasibleAllocation z} := by
  have hbox : IsCompact (Set.pi Set.univ fun _ : A => Set.pi Set.univ fun _ : M =>
      Set.Icc (0 : ℝ) 1) := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hclosed : IsClosed {z : A → M → ℝ | IsFeasibleAllocation z} := by
    simp only [isFeasibleAllocation_iff, mem_nonnegOrthant_iff, Set.ofPred_and, Set.ofPred_forall]
    exact (isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_le continuous_const ((continuous_apply j).comp (continuous_apply i))).inter
      (isClosed_iInter fun j => isClosed_le
        (show Continuous fun z : A → M → ℝ => ∑ i, z i j by fun_prop) continuous_const)
  refine hbox.of_isClosed_subset hclosed fun z hz i _ j _ => ?_
  rw [Set.mem_ofPred] at hz; rcases isFeasibleAllocation_iff.mp hz with ⟨hz_nn, hz_sum⟩
  exact ⟨hz_nn i j, le_trans (Finset.single_le_sum (fun i' _ => hz_nn i' j)
    (Finset.mem_univ i)) (hz_sum j)⟩
/-- If two thrifty equilibria yield distinct utility profiles, some `ε > 0` rules out
simultaneously `(1 - ε)`-approximating both equilibrium utilities. -/
theorem exists_eps_pos_not_exists_approx_best_thriftyCE {A M : Type*} [Fintype A] [Fintype M]
    (FM : FisherMarket A M) {x₁ x₂ : A → M → ℝ} {p₁ p₂ : M → ℝ}
    (htce₁ : FM.IsThriftyCompetitiveEquilibrium x₁ p₁)
    (htce₂ : FM.IsThriftyCompetitiveEquilibrium x₂ p₂)
    (hne : ∃ i₀, FM.u i₀ (x₁ i₀) ≠ FM.u i₀ (x₂ i₀)) :
    ∃ ε > 0, ¬ ∃ z, IsFeasibleAllocation z ∧
      ∀ i, (1 - ε) * max (FM.u i (x₁ i)) (FM.u i (x₂ i)) ≤ FM.u i (z i) := by
  by_contra hall; push Not at hall
  choose z hz_feas hz_ge using fun k : ℕ => hall (1 / ((k : ℝ) + 1)) (by positivity)
  obtain ⟨zStar, hzStar_feas, φ, hφ_mono, hzStar_lim⟩ :=
    isCompact_setOf_isFeasibleAllocation.tendsto_subseq fun k => hz_feas k
  rw [Set.mem_ofPred] at hzStar_feas
  refine not_exists_forall_ge_max_thriftyCE FM htce₁ htce₂ hne ⟨zStar, hzStar_feas, fun i => ?_⟩
  have hzi_nhds : Tendsto (fun k => z (φ k) i) atTop (𝓝[nonnegOrthant M] (zStar i)) :=
    tendsto_nhdsWithin_iff.mpr ⟨((continuous_apply i).tendsto zStar).comp hzStar_lim,
      Filter.Eventually.of_forall fun k => (isFeasibleAllocation_iff.mp (hz_feas (φ k))).1 i⟩
  have hu_lim : Tendsto (fun k => FM.u i (z (φ k) i)) atTop (𝓝 (FM.u i (zStar i))) :=
    ((FM.u_util i).continuousOn (zStar i)
      ((isFeasibleAllocation_iff.mp hzStar_feas).1 i)).tendsto.comp hzi_nhds
  set mi : ℝ := max (FM.u i (x₁ i)) (FM.u i (x₂ i))
  have hinv := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ_mono.tendsto_atTop
  have h1_lim : Tendsto (fun k => (1 - 1 / ((φ k : ℝ) + 1)) * mi) atTop (𝓝 mi) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).mul (tendsto_const_nhds (x := mi))
  exact le_of_tendsto_of_tendsto h1_lim hu_lim
    (Filter.Eventually.of_forall fun k => hz_ge (φ k) i)

/-! ### Shared helpers for piecewise-linear capped separable utilities -/

private lemma forall_fin2 {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ i, P i :=
  Fin.forall_fin_two.mpr ⟨h0, h1⟩
private lemma forall_fin3 {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i, P i :=
  Fin.forall_fin_succ.mpr ⟨h0, Fin.forall_fin_two.mpr ⟨h1, h2⟩⟩
private lemma concaveOn_term {c cap d : ℝ} (hc : 0 ≤ c) :
    ConcaveOn ℝ (Set.Ici (0 : ℝ)) fun t => c * min t cap + d * t := by
  refine ⟨convex_Ici 0, fun x _ y _ a b ha hb hab => ?_⟩; simp only [smul_eq_mul]
  have h1 := add_le_add (mul_le_mul_of_nonneg_left (min_le_left x cap) ha)
    (mul_le_mul_of_nonneg_left (min_le_left y cap) hb)
  have h2 := (add_le_add (mul_le_mul_of_nonneg_left (min_le_right x cap) ha)
    (mul_le_mul_of_nonneg_left (min_le_right y cap) hb)).trans_eq
    (by rw [← add_mul, hab, one_mul])
  linarith [mul_le_mul_of_nonneg_left (le_min h1 h2) hc]
private lemma monotoneOn_term {c cap d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) :
    MonotoneOn (fun t => c * min t cap + d * t) (Set.Ici (0 : ℝ)) :=
  fun _ _ _ _ h => add_le_add (mul_le_mul_of_nonneg_left (min_le_min_right cap h) hc)
    (mul_le_mul_of_nonneg_left h hd)
private lemma isUtilityFun_capped {M : Type*} [Fintype M] (c cap d : M → ℝ)
    (hc : ∀ j, 0 ≤ c j) (hcap : ∀ j, 0 ≤ cap j) (hd : ∀ j, 0 ≤ d j)
    (x₀ : M → ℝ) (hx₀ : x₀ ∈ nonnegOrthant M)
    (hpos : 0 < ∑ j, (c j * min (x₀ j) (cap j) + d j * x₀ j))
    {u : (M → ℝ) → ℝ} (hu : ∀ x, u x = ∑ j, (c j * min (x j) (cap j) + d j * x j)) :
    IsUtilityFun u := by
  rw [show u = fun x => ∑ j, (c j * min (x j) (cap j) + d j * x j) from funext hu]
  exact isUtilityFun_of_separable (fun j => by simp [min_eq_left (hcap j)])
    (fun j => concaveOn_term (hc j))
    (fun j => ((continuous_const.mul (continuous_id.min continuous_const)).add
      (continuous_const.mul continuous_id)).continuousOn)
    (fun j => monotoneOn_term (hc j) (hd j)) ⟨x₀, hx₀, hpos⟩
private lemma mul_min_le_linear {c cap α t : ℝ} (hα0 : 0 ≤ α) (hαc : α ≤ c) :
    c * min t cap ≤ c * cap + α * (t - cap) := by
  rcases le_or_gt t cap with h | h <;> [rw [min_eq_left h]; rw [min_eq_right h.le]] <;> nlinarith
private lemma eq_cap_of_mul_min_ge_linear {c cap α t : ℝ} (hα0 : 0 < α) (hαc : α < c)
    (hge : c * cap + α * (t - cap) ≤ c * min t cap) : t = cap := by
  rcases le_or_gt t cap with h | h <;>
    [rw [min_eq_left h] at hge; rw [min_eq_right h.le] at hge] <;> nlinarith
private lemma agent0_price_eq_of_alloc2 {p0 p1 : ℝ} (hp0 : 5 / 4 < p0) (hp1 : 0 < p1)
    (hb : p0 * (7 / 10) + p1 * (1 / 5) ≤ 1)
    (hopt : ∀ y0 y1 : ℝ, 0 ≤ y0 → 0 ≤ y1 → p0 * y0 + p1 * y1 ≤ 1 →
      (13 / 10) * min y0 (4 / 5) + (9 / 20) * y1 ≤ 1) : p0 = 13 / 10 ∧ p1 = 9 / 20 := by
  have hp0_pos : 0 < p0 := by linarith
  have hu0 := hopt (1 / p0) 0 (by positivity) le_rfl (by simp [hp0_pos.ne'])
  rw [min_eq_left ((div_lt_iff₀ hp0_pos).mpr (by linarith)).le, mul_zero, add_zero,
    mul_one_div] at hu0
  have hu1 := hopt 0 (1 / p1) le_rfl (by positivity) (by simp [hp1.ne'])
  rw [min_eq_left (by norm_num), mul_zero, zero_add, mul_one_div] at hu1
  have hge0 := (div_le_iff₀ hp0_pos).mp hu0; have hge1 := (div_le_iff₀ hp1).mp hu1
  exact ⟨by linarith, by linarith⟩
private lemma agent0_price_ratio_of_interior {p0 p1 : ℝ} (x0 x1 : ℝ) (hp0 : 0 ≤ p0)
    (hp1 : 0 ≤ p1) (hx0_pos : 0 < x0) (hx0_lt : x0 < 4 / 5) (hx1_pos : 0 < x1)
    (hopt : ∀ y0 y1 : ℝ, 0 ≤ y0 → 0 ≤ y1 → p0 * y0 + p1 * y1 ≤ p0 * x0 + p1 * x1 →
      (13 / 10) * min y0 (4 / 5) + (9 / 20) * y1 ≤
        (13 / 10) * min x0 (4 / 5) + (9 / 20) * x1) :
    0 < p0 ∧ 0 < p1 ∧ (9 / 20) * p0 = (13 / 10) * p1 := by
  have hp1_pos : 0 < p1 := (eq_or_lt_of_le hp1).elim
    (fun h0 => by subst h0; linarith [hopt x0 (x1 + 1) hx0_pos.le (by linarith) (by linarith)]) id
  have hp0_pos : 0 < p0 := (eq_or_lt_of_le hp0).elim (fun h0 => by
    subst h0; have h := hopt (4 / 5) x1 (by norm_num) hx1_pos.le (by linarith)
    rw [min_self, min_eq_left hx0_lt.le] at h; linarith) id
  refine ⟨hp0_pos, hp1_pos, le_antisymm ?_ ?_⟩
  · have h := hopt 0 (x1 + (p0 * x0) / p1) le_rfl (by positivity)
      (by rw [mul_zero, zero_add, mul_add, mul_div_cancel₀ _ hp1_pos.ne']; linarith)
    rw [min_eq_left (by norm_num), min_eq_left hx0_lt.le, mul_zero, zero_add] at h
    have hm : (9 / 20) * (p0 * x0) ≤ (13 / 10) * x0 * p1 :=
      (div_le_iff₀ hp1_pos).mp (by rw [mul_div_assoc]; linarith)
    nlinarith
  · set δ : ℝ := min (4 / 5 - x0) ((p1 * x1) / p0)
    have hδ_pos : 0 < δ := lt_min (sub_pos.mpr hx0_lt) (by positivity)
    have hδ1 : x0 + δ ≤ 4 / 5 := by linarith [min_le_left (4 / 5 - x0) ((p1 * x1) / p0)]
    have hm0 := mul_le_mul_of_nonneg_left (min_le_right (4 / 5 - x0) ((p1 * x1) / p0)) hp0
    rw [mul_div_cancel₀ _ hp0_pos.ne'] at hm0
    have h := hopt (x0 + δ) (x1 - (p0 * δ) / p1) (by linarith)
      (sub_nonneg.mpr ((div_le_iff₀' hp1_pos).mpr hm0))
      (by rw [mul_add, mul_sub, mul_div_cancel₀ _ hp1_pos.ne']; linarith)
    rw [min_eq_left hδ1, min_eq_left hx0_lt.le] at h
    have hm : (13 / 10) * δ * p1 ≤ (9 / 20) * (p0 * δ) :=
      (le_div_iff₀ hp1_pos).mp (by rw [← mul_div_assoc']; linarith)
    nlinarith
private lemma u0_bound_price1 (y0 y1 : ℝ) :
    (13 / 10) * min y0 (4 / 5) + (9 / 20) * y1 ≤ 17 / 25 + (9 / 20) * (y0 + y1) := by
  linarith [min_le_left y0 (4 / 5), min_le_right y0 (4 / 5)]
private lemma u1_bound_price1 (y0 y1 : ℝ) :
    (1 / 100) * min y0 (3 / 10) + 2 * min y1 (4 / 5) ≤ 398 / 250 + (1 / 100) * (y0 + y1) := by
  linarith [min_le_left y0 (3 / 10), min_le_left y1 (4 / 5), min_le_right y1 (4 / 5)]

/-! ### Disconnected and isolated thrifty competitive equilibrium in a two-good market -/

/-- First agent's separable utility `(13/10) * min (x 0) (4/5) + (9/20) * x 1`. -/
noncomputable def exA1Util0 (x : Fin 2 → ℝ) : ℝ := (13 / 10) * min (x 0) (4 / 5) + (9 / 20) * x 1
theorem exA1Util0_def :
    exA1Util0 = fun x : Fin 2 → ℝ => (13 / 10) * min (x 0) (4 / 5) + (9 / 20) * x 1 := rfl
@[simp, grind =] theorem exA1Util0_apply (x : Fin 2 → ℝ) :
    exA1Util0 x = (13 / 10) * min (x 0) (4 / 5) + (9 / 20) * x 1 := rfl
/-- `exA1Util0` satisfies the Fisher market utility axioms. -/
theorem isUtilityFun_exA1Util0 : IsUtilityFun exA1Util0 :=
  isUtilityFun_capped ![13 / 10, 0] ![4 / 5, 0] ![0, 9 / 20]
    (fun j => by fin_cases j <;> norm_num) (fun j => by fin_cases j <;> norm_num)
    (fun j => by fin_cases j <;> norm_num) ![1, 1] (forall_fin2 zero_le_one zero_le_one)
    (by norm_num [Fin.sum_univ_two]) fun x => by simp [Fin.sum_univ_two]
/-- `exA1Util0` is non-satiable. -/
theorem isNonSatiable_exA1Util0 : IsNonSatiable exA1Util0 := fun x hx =>
  ⟨![x 0, x 1 + 1], forall_fin2 (hx 0) (by dsimp; linarith [hx 1]), by simp⟩
/-- Second agent's satiable utility `(1/100) * min (x 0) (3/10) + 2 * min (x 1) (4/5)`. -/
noncomputable def exA1Util1 (x : Fin 2 → ℝ) : ℝ :=
  (1 / 100) * min (x 0) (3 / 10) + 2 * min (x 1) (4 / 5)
theorem exA1Util1_def : exA1Util1 = fun x : Fin 2 → ℝ =>
    (1 / 100) * min (x 0) (3 / 10) + 2 * min (x 1) (4 / 5) := rfl
@[simp, grind =] theorem exA1Util1_apply (x : Fin 2 → ℝ) :
    exA1Util1 x = (1 / 100) * min (x 0) (3 / 10) + 2 * min (x 1) (4 / 5) := rfl
/-- `exA1Util1` satisfies the Fisher market utility axioms. -/
theorem isUtilityFun_exA1Util1 : IsUtilityFun exA1Util1 :=
  isUtilityFun_capped ![1 / 100, 2] ![3 / 10, 4 / 5] 0
    (fun j => by fin_cases j <;> norm_num) (fun j => by fin_cases j <;> norm_num)
    (fun _ => le_rfl) ![1, 1] (forall_fin2 zero_le_one zero_le_one)
    (by norm_num [Fin.sum_univ_two]) fun x => by simp [Fin.sum_univ_two]
/-- Two-agent, two-good unit-budget Fisher market exhibiting disconnected thrifty equilibria. -/
noncomputable def exA1Market : FisherMarket (Fin 2) (Fin 2) :=
  ⟨![exA1Util0, exA1Util1], fun _ => 1,
    Fin.forall_fin_two.mpr ⟨isUtilityFun_exA1Util0, isUtilityFun_exA1Util1⟩, fun _ => zero_lt_one⟩
@[simp] theorem exA1Market_u_zero : exA1Market.u 0 = exA1Util0 := rfl
@[simp] theorem exA1Market_u_one : exA1Market.u 1 = exA1Util1 := rfl
@[simp] theorem exA1Market_b (i : Fin 2) : exA1Market.b i = 1 := rfl
/-- Every agent in `exA1Market` has a separable utility function. -/
theorem isSeparableUtility_exA1Market (i : Fin 2) : IsSeparableUtility (exA1Market.u i) := by
  fin_cases i
  · exact ⟨![fun t => (13 / 10) * min t (4 / 5), fun t => (9 / 20) * t],
      fun x _ => by simp [Fin.sum_univ_two]⟩
  · exact ⟨![fun t => (1 / 100) * min t (3 / 10), fun t => 2 * min t (4 / 5)],
      fun x _ => by simp [Fin.sum_univ_two]⟩
/-- First thrifty equilibrium price vector `![1, 1]` for `exA1Market`. -/
def exA1Price1 : Fin 2 → ℝ := ![1, 1]
theorem exA1Price1_def : exA1Price1 = ![1, 1] := rfl
@[simp] theorem exA1Price1_apply (j : Fin 2) : exA1Price1 j = ![1, 1] j := rfl
/-- First thrifty equilibrium allocation `![![4/5, 1/5], ![1/5, 4/5]]` for `exA1Market`. -/
noncomputable def exA1Alloc1 : Fin 2 → Fin 2 → ℝ := ![![4 / 5, 1 / 5], ![1 / 5, 4 / 5]]
theorem exA1Alloc1_def : exA1Alloc1 = ![![4 / 5, 1 / 5], ![1 / 5, 4 / 5]] := rfl
@[simp] theorem exA1Alloc1_apply (i : Fin 2) :
    exA1Alloc1 i = ![![4 / 5, 1 / 5], ![1 / 5, 4 / 5]] i := rfl
/-- Second thrifty equilibrium price vector `![13/10, 9/20]` for `exA1Market`. -/
noncomputable def exA1Price2 : Fin 2 → ℝ := ![13 / 10, 9 / 20]
theorem exA1Price2_def : exA1Price2 = ![13 / 10, 9 / 20] := rfl
@[simp] theorem exA1Price2_apply (j : Fin 2) : exA1Price2 j = ![13 / 10, 9 / 20] j := rfl
/-- Second thrifty equilibrium allocation `![![7/10, 1/5], ![3/10, 4/5]]` for `exA1Market`. -/
noncomputable def exA1Alloc2 : Fin 2 → Fin 2 → ℝ := ![![7 / 10, 1 / 5], ![3 / 10, 4 / 5]]
theorem exA1Alloc2_def : exA1Alloc2 = ![![7 / 10, 1 / 5], ![3 / 10, 4 / 5]] := rfl
@[simp] theorem exA1Alloc2_apply (i : Fin 2) :
    exA1Alloc2 i = ![![7 / 10, 1 / 5], ![3 / 10, 4 / 5]] i := rfl
private lemma mem_demand_fin2 {u : (Fin 2 → ℝ) → ℝ} {p x : Fin 2 → ℝ} (hx0 : 0 ≤ x 0)
    (hx1 : 0 ≤ x 1) (hb : p 0 * x 0 + p 1 * x 1 ≤ 1)
    (hopt : ∀ y : Fin 2 → ℝ, p 0 * y 0 + p 1 * y 1 ≤ 1 → u y ≤ u x) : x ∈ demandSet u p 1 :=
  mem_demandSet_iff.mpr ⟨forall_fin2 hx0 hx1, by simpa [dotProduct, Fin.sum_univ_two] using hb,
    fun y _ hy => hopt y (by simpa [dotProduct, Fin.sum_univ_two] using hy)⟩
private lemma exA1_satiated_ge (z : Fin 2 → ℝ)
    (hge : (1 / 100) * (3 / 10) + 2 * (4 / 5) ≤ exA1Util1 z) :
    3 / 10 ≤ z 0 ∧ 4 / 5 ≤ z 1 := by
  simp only [exA1Util1_apply] at hge
  exact ⟨le_trans (by linarith [min_le_right (z 1) (4 / 5)]) (min_le_left (z 0) (3 / 10)),
    le_trans (by linarith [min_le_right (z 0) (3 / 10)]) (min_le_left (z 1) (4 / 5))⟩
private lemma exA1_alloc_eq_of_pos_prices {x' : Fin 2 → Fin 2 → ℝ} {p' : Fin 2 → ℝ}
    (htce : exA1Market.IsThriftyCompetitiveEquilibrium x' p') (hp0 : 0 < p' 0) (hp1 : 0 < p' 1)
    (haff : p' 0 * (3 / 10) + p' 1 * (4 / 5) ≤ 1) : x' = exA1Alloc2 := by
  rcases isThriftyCompetitiveEquilibrium_iff.mp htce with ⟨hce, hthr⟩
  rcases isCompetitiveEquilibrium_iff.mp hce with ⟨_, hdem, _, hclear⟩
  let w₀ : Fin 2 → ℝ := ![3 / 10, 4 / 5]
  have hw₀_dem : w₀ ∈ demandSet exA1Util1 p' 1 := mem_demand_fin2 (by norm_num [w₀])
    (by norm_num [w₀]) (by simpa [w₀] using haff) fun y _ => by
      simp only [w₀, exA1Util1_apply, Matrix.cons_val_zero, Matrix.cons_val_one, min_self]
      linarith [min_le_right (y 0) (3 / 10), min_le_right (y 1) (4 / 5)]
  have hu_ge := (mem_demandSet_iff.mp (hdem 1)).2.2 w₀ hw₀_dem.1 hw₀_dem.2.1
  simp only [exA1Market_u_one, w₀, exA1Util1_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    min_self] at hu_ge
  obtain ⟨hz0_ge, hz1_ge⟩ := exA1_satiated_ge (x' 1) (by simpa [exA1Util1_apply] using hu_ge)
  have hcost : p' 0 * x' 1 0 + p' 1 * x' 1 1 ≤ p' 0 * (3 / 10) + p' 1 * (4 / 5) := by
    simpa [w₀, dotProduct, Fin.sum_univ_two] using hthr 1 w₀ hw₀_dem
  have ⟨hx10, hx11⟩ : x' 1 0 = 3 / 10 ∧ x' 1 1 = 4 / 5 := ⟨by nlinarith, by nlinarith⟩
  have hc0 : x' 0 0 + x' 1 0 = 1 := by simpa [Fin.sum_univ_two] using hclear 0 hp0
  have hc1 : x' 0 1 + x' 1 1 = 1 := by simpa [Fin.sum_univ_two] using hclear 1 hp1
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [hx10, hx11, show x' 0 0 = 7 / 10 by linarith, show x' 0 1 = 1 / 5 by linarith]
/-- `(exA1Alloc1, exA1Price1)` is a thrifty competitive equilibrium of `exA1Market`. -/
theorem exA1_isThriftyCompetitiveEquilibrium_one :
    exA1Market.IsThriftyCompetitiveEquilibrium exA1Alloc1 exA1Price1 := by
  rw [isThriftyCompetitiveEquilibrium_iff, isCompetitiveEquilibrium_iff]
  have hd0 : exA1Alloc1 0 ∈ demandSet exA1Util0 exA1Price1 1 := mem_demand_fin2 (by norm_num)
    (by norm_num) (by norm_num) fun y hy => by
      dsimp [exA1Price1, exA1Util0, exA1Alloc1] at hy ⊢
      norm_num; linarith [u0_bound_price1 (y 0) (y 1)]
  have hd1 : exA1Alloc1 1 ∈ demandSet exA1Util1 exA1Price1 1 := mem_demand_fin2 (by norm_num)
    (by norm_num) (by norm_num) fun y hy => by
      dsimp [exA1Price1, exA1Util1, exA1Alloc1] at hy ⊢
      norm_num; linarith [u1_bound_price1 (y 0) (y 1)]
  refine ⟨⟨forall_fin2 zero_le_one zero_le_one, forall_fin2 hd0 hd1,
      fun j => by fin_cases j <;> norm_num [Fin.sum_univ_two],
      fun j _ => by fin_cases j <;> norm_num [Fin.sum_univ_two]⟩,
    forall_fin2 (fun z hz => ?_) (fun z hz => ?_)⟩
  · have hge := (mem_demandSet_iff.mp hz).2.2 _ hd0.1 hd0.2.1
    dsimp [exA1Util0, exA1Alloc1] at hge; norm_num at hge
    simp only [dotProduct, Fin.sum_univ_two, exA1Price1_apply, exA1Alloc1_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]; linarith [u0_bound_price1 (z 0) (z 1)]
  · have hge := (mem_demandSet_iff.mp hz).2.2 _ hd1.1 hd1.2.1
    dsimp [exA1Util1, exA1Alloc1] at hge; norm_num at hge
    simp only [dotProduct, Fin.sum_univ_two, exA1Price1_apply, exA1Alloc1_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]; linarith [u1_bound_price1 (z 0) (z 1)]
/-- `(exA1Alloc2, exA1Price2)` is a thrifty competitive equilibrium of `exA1Market`. -/
theorem exA1_isThriftyCompetitiveEquilibrium_two :
    exA1Market.IsThriftyCompetitiveEquilibrium exA1Alloc2 exA1Price2 := by
  rw [isThriftyCompetitiveEquilibrium_iff, isCompetitiveEquilibrium_iff]
  have hd0 : exA1Alloc2 0 ∈ demandSet exA1Util0 exA1Price2 1 := mem_demand_fin2 (by norm_num)
    (by norm_num) (by norm_num) fun y hy => by
      dsimp [exA1Price2, exA1Util0, exA1Alloc2] at hy ⊢
      norm_num; linarith [min_le_left (y 0) (4 / 5)]
  have hd1 : exA1Alloc2 1 ∈ demandSet exA1Util1 exA1Price2 1 := mem_demand_fin2 (by norm_num)
    (by norm_num) (by norm_num) fun y _ => by
      dsimp [exA1Util1, exA1Alloc2]; norm_num
      linarith [min_le_right (y 0) (3 / 10), min_le_right (y 1) (4 / 5)]
  refine ⟨⟨forall_fin2 (by norm_num) (by norm_num), forall_fin2 hd0 hd1,
      fun j => by fin_cases j <;> norm_num [Fin.sum_univ_two],
      fun j _ => by fin_cases j <;> norm_num [Fin.sum_univ_two]⟩,
    forall_fin2 (fun z hz => ?_) (fun z hz => ?_)⟩
  · have hge := (mem_demandSet_iff.mp hz).2.2 _ hd0.1 hd0.2.1
    dsimp [exA1Util0, exA1Alloc2] at hge; norm_num at hge
    simp only [dotProduct, Fin.sum_univ_two, exA1Price2_apply, exA1Alloc2_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]; linarith [min_le_left (z 0) (4 / 5)]
  · obtain ⟨hz0, hz1⟩ := exA1_satiated_ge z (by
      have hge := (mem_demandSet_iff.mp hz).2.2 _ hd1.1 hd1.2.1
      dsimp [exA1Market, exA1Util1, exA1Alloc2] at hge ⊢; norm_num at hge ⊢; linarith)
    simp only [dotProduct, Fin.sum_univ_two, exA1Price2_apply, exA1Alloc2_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
/-- Price isolation of `(exA1Alloc2, exA1Price2)` among thrifty competitive equilibria. -/
theorem exA1_price2_isolated {x' : Fin 2 → Fin 2 → ℝ} {p' : Fin 2 → ℝ}
    (htce : exA1Market.IsThriftyCompetitiveEquilibrium x' p')
    (hp' : ∀ j, |p' j - exA1Price2 j| < 1 / 20) :
    p' = exA1Price2 ∧ x' = exA1Alloc2 := by
  have hp0_abs : -(1 / 20) < p' 0 - 13 / 10 ∧ p' 0 - 13 / 10 < 1 / 20 := abs_lt.mp (hp' 0)
  have hp1_abs : -(1 / 20) < p' 1 - 9 / 20 ∧ p' 1 - 9 / 20 < 1 / 20 := abs_lt.mp (hp' 1)
  have hx'_eq : x' = exA1Alloc2 :=
    exA1_alloc_eq_of_pos_prices htce (by linarith) (by linarith) (by linarith)
  have hd0 := mem_demandSet_iff.mp ((isCompetitiveEquilibrium_iff.mp htce.1).2.1 0)
  have hb0 : p' 0 * (7 / 10) + p' 1 * (1 / 5) ≤ 1 := by
    simpa [dotProduct, Fin.sum_univ_two, hx'_eq] using hd0.2.1
  have hu0_val : exA1Util0 (x' 0) = 1 := by simp [hx'_eq]; norm_num
  obtain ⟨hp'0, hp'1⟩ := agent0_price_eq_of_alloc2 (by linarith) (by linarith) hb0
    fun y0 y1 hy0 hy1 hyb => by
      have hm := hd0.2.2 ![y0, y1] (forall_fin2 hy0 hy1)
        (by simpa [dotProduct, Fin.sum_univ_two] using hyb)
      rw [exA1Market_u_zero, hu0_val] at hm; simpa using hm
  exact ⟨by ext j; fin_cases j <;> simp [hp'0, hp'1], hx'_eq⟩
/-- Allocation isolation of `(exA1Alloc2, exA1Price2)` among thrifty competitive equilibria. -/
theorem exA1_alloc2_isolated {x' : Fin 2 → Fin 2 → ℝ} {p' : Fin 2 → ℝ}
    (htce : exA1Market.IsThriftyCompetitiveEquilibrium x' p')
    (hx' : ∀ i j, |x' i j - exA1Alloc2 i j| < 1 / 20) :
    x' = exA1Alloc2 ∧ p' = exA1Price2 := by
  rcases isCompetitiveEquilibrium_iff.mp htce.1 with ⟨hp_nn, hdem, _, _⟩
  have hx00_abs : -(1 / 20) < x' 0 0 - 7 / 10 ∧ x' 0 0 - 7 / 10 < 1 / 20 := abs_lt.mp (hx' 0 0)
  have hx01_abs : -(1 / 20) < x' 0 1 - 1 / 5 ∧ x' 0 1 - 1 / 5 < 1 / 20 := abs_lt.mp (hx' 0 1)
  have hb0_eq : p' 0 * x' 0 0 + p' 1 * x' 0 1 = 1 := by
    simpa [dotProduct, Fin.sum_univ_two] using (show IsNonSatiable (exA1Market.u 0) from
      isNonSatiable_exA1Util0).dotProduct_eq_of_mem_demandSet (hdem 0)
  obtain ⟨hp0_pos, hp1_pos, hratio⟩ := agent0_price_ratio_of_interior (x' 0 0) (x' 0 1)
    (hp_nn 0) (hp_nn 1) (by linarith) (by linarith) (by linarith) fun y0 y1 hy0 hy1 hyb => by
      simpa using (mem_demandSet_iff.mp (hdem 0)).2.2 ![y0, y1] (forall_fin2 hy0 hy1)
        (by simpa [dotProduct, Fin.sum_univ_two] using hyb.trans_eq hb0_eq)
  have hp0_rel : p' 0 = (26 / 9) * p' 1 := by linarith
  have hp1_lt : p' 1 < 36 / 73 := by nlinarith
  have hx'_eq : x' = exA1Alloc2 := exA1_alloc_eq_of_pos_prices htce hp0_pos hp1_pos (by linarith)
  have hp'1 : p' 1 = 9 / 20 := by
    rw [show x' 0 0 = 7 / 10 by simp [hx'_eq], show x' 0 1 = 1 / 5 by simp [hx'_eq],
      hp0_rel] at hb0_eq; linarith
  exact ⟨hx'_eq, by ext j; fin_cases j <;> simp [hp'1, show p' 0 = 13 / 10 by linarith]⟩
/-- Agentwise maximum thrifty equilibrium utilities `(113/100, 1603/1000)` in `exA1Market`. -/
theorem exA1_max_thriftyCE_util :
    (fun i => max (exA1Market.u i (exA1Alloc1 i)) (exA1Market.u i (exA1Alloc2 i))) =
      ![113 / 100, 1603 / 1000] := by ext i; fin_cases i <;> simp <;> norm_num
/-- Simultaneous best-CE approximation impossibility on `exA1Market`, with explicit threshold
`ε = 1 / 5000` against `(113/100, 1603/1000)`. -/
theorem exA1_no_ptas_simultaneous_best_ce :
    (∃ ε > 0, ¬ ∃ z, IsFeasibleAllocation z ∧
      ∀ i, (1 - ε) * max (exA1Market.u i (exA1Alloc1 i)) (exA1Market.u i (exA1Alloc2 i)) ≤
        exA1Market.u i (z i)) ∧
    ¬ ∃ z, IsFeasibleAllocation z ∧
      ∀ i, (1 - 1 / 5000) * (![113 / 100, 1603 / 1000] : Fin 2 → ℝ) i ≤
        exA1Market.u i (z i) := by
  refine ⟨exists_eps_pos_not_exists_approx_best_thriftyCE exA1Market
    exA1_isThriftyCompetitiveEquilibrium_one exA1_isThriftyCompetitiveEquilibrium_two
    ⟨0, by simp; norm_num⟩, fun ⟨z, hz_feas, hz_ge⟩ => ?_⟩
  rcases isFeasibleAllocation_iff.mp hz_feas with ⟨_, hz_sum⟩
  have hs0 : z 0 0 + z 1 0 ≤ 1 := by simpa [Fin.sum_univ_two] using hz_sum 0
  have hs1 : z 0 1 + z 1 1 ≤ 1 := by simpa [Fin.sum_univ_two] using hz_sum 1
  have hu0 := hz_ge 0; dsimp [exA1Market, exA1Util0] at hu0
  have hu1 := hz_ge 1; dsimp [exA1Market, exA1Util1] at hu1
  linarith [u0_bound_price1 (z 0 0) (z 0 1), u1_bound_price1 (z 1 0) (z 1 1)]

/-! ### Disconnected and isolated competitive equilibrium without the thrifty assumption -/

/-- First agent's utility `(13/10) * min (x 0) (4/5) + (9/20) * x 1` in the three-good market. -/
noncomputable def exA2Util0 (x : Fin 3 → ℝ) : ℝ := (13 / 10) * min (x 0) (4 / 5) + (9 / 20) * x 1
theorem exA2Util0_def :
    exA2Util0 = fun x : Fin 3 → ℝ => (13 / 10) * min (x 0) (4 / 5) + (9 / 20) * x 1 := rfl
@[simp, grind =] theorem exA2Util0_apply (x : Fin 3 → ℝ) :
    exA2Util0 x = (13 / 10) * min (x 0) (4 / 5) + (9 / 20) * x 1 := rfl
/-- `exA2Util0` satisfies the Fisher market utility axioms. -/
theorem isUtilityFun_exA2Util0 : IsUtilityFun exA2Util0 :=
  isUtilityFun_capped ![13 / 10, 0, 0] ![4 / 5, 0, 0] ![0, 9 / 20, 0]
    (fun j => by fin_cases j <;> norm_num) (fun j => by fin_cases j <;> norm_num)
    (fun j => by fin_cases j <;> norm_num) ![1, 1, 0]
    (forall_fin3 zero_le_one zero_le_one le_rfl)
    (by norm_num [Fin.sum_univ_three]) fun x => by simp [Fin.sum_univ_three]
/-- `exA2Util0` is non-satiable. -/
theorem isNonSatiable_exA2Util0 : IsNonSatiable exA2Util0 := fun x hx =>
  ⟨![x 0, x 1 + 1, x 2], forall_fin3 (hx 0) (by dsimp; linarith [hx 1]) (hx 2), by simp⟩
/-- Second agent's utility `(1/100)*min (x 0) (3/10) + 2*min (x 1) (4/5) + (1/10^10)*x 2`. -/
noncomputable def exA2Util1 (x : Fin 3 → ℝ) : ℝ :=
  (1 / 100) * min (x 0) (3 / 10) + 2 * min (x 1) (4 / 5) + (1 / 10 ^ 10) * x 2
theorem exA2Util1_def : exA2Util1 = fun x : Fin 3 → ℝ =>
    (1 / 100) * min (x 0) (3 / 10) + 2 * min (x 1) (4 / 5) + (1 / 10 ^ 10) * x 2 := rfl
@[simp, grind =] theorem exA2Util1_apply (x : Fin 3 → ℝ) : exA2Util1 x =
    (1 / 100) * min (x 0) (3 / 10) + 2 * min (x 1) (4 / 5) + (1 / 10 ^ 10) * x 2 := rfl
/-- `exA2Util1` satisfies the Fisher market utility axioms. -/
theorem isUtilityFun_exA2Util1 : IsUtilityFun exA2Util1 :=
  isUtilityFun_capped ![1 / 100, 2, 0] ![3 / 10, 4 / 5, 0] ![0, 0, 1 / 10 ^ 10]
    (fun j => by fin_cases j <;> norm_num) (fun j => by fin_cases j <;> norm_num)
    (fun j => by fin_cases j <;> norm_num) ![1, 1, 1]
    (forall_fin3 zero_le_one zero_le_one zero_le_one)
    (by norm_num [Fin.sum_univ_three]) fun x => by simp [Fin.sum_univ_three]
/-- `exA2Util1` is non-satiable. -/
theorem isNonSatiable_exA2Util1 : IsNonSatiable exA2Util1 := fun x hx =>
  ⟨![x 0, x 1, x 2 + 1], forall_fin3 (hx 0) (hx 1) (by dsimp; linarith [hx 2]), by simp⟩
/-- Third agent's linear utility `x 2` valuing only the third good. -/
def exA2Util2 (x : Fin 3 → ℝ) : ℝ := x 2
theorem exA2Util2_def : exA2Util2 = fun x : Fin 3 → ℝ => x 2 := rfl
@[simp, grind =] theorem exA2Util2_apply (x : Fin 3 → ℝ) : exA2Util2 x = x 2 := rfl
/-- `exA2Util2` satisfies the Fisher market utility axioms. -/
theorem isUtilityFun_exA2Util2 : IsUtilityFun exA2Util2 :=
  ⟨rfl, ⟨convex_nonnegOrthant (Fin 3), fun _ _ _ _ _ _ _ _ _ => by simp [smul_eq_mul]⟩,
    (continuous_apply 2).continuousOn, fun _ _ _ _ hxy => hxy 2,
    ⟨![0, 0, 1], forall_fin3 le_rfl le_rfl zero_le_one, zero_lt_one⟩⟩
/-- `exA2Util2` is non-satiable. -/
theorem isNonSatiable_exA2Util2 : IsNonSatiable exA2Util2 := fun x hx =>
  ⟨![x 0, x 1, x 2 + 1], forall_fin3 (hx 0) (hx 1) (by dsimp; linarith [hx 2]), by simp⟩
/-- Three-agent, three-good unit-budget Fisher market with disconnected competitive equilibria. -/
noncomputable def exA2Market : FisherMarket (Fin 3) (Fin 3) :=
  ⟨![exA2Util0, exA2Util1, exA2Util2], fun _ => 1, Fin.forall_fin_succ.mpr
    ⟨isUtilityFun_exA2Util0, Fin.forall_fin_two.mpr
      ⟨isUtilityFun_exA2Util1, isUtilityFun_exA2Util2⟩⟩, fun _ => zero_lt_one⟩
@[simp] theorem exA2Market_u_zero : exA2Market.u 0 = exA2Util0 := rfl
@[simp] theorem exA2Market_u_one : exA2Market.u 1 = exA2Util1 := rfl
@[simp] theorem exA2Market_u_two : exA2Market.u 2 = exA2Util2 := rfl
@[simp] theorem exA2Market_b (i : Fin 3) : exA2Market.b i = 1 := rfl
/-- Every agent in `exA2Market` has a separable utility function. -/
theorem isSeparableUtility_exA2Market (i : Fin 3) : IsSeparableUtility (exA2Market.u i) := by
  fin_cases i
  · exact ⟨![fun t => (13 / 10) * min t (4 / 5), fun t => (9 / 20) * t, fun _ => 0],
      fun x _ => by simp [Fin.sum_univ_three]⟩
  · exact ⟨![fun t => (1 / 100) * min t (3 / 10), fun t => 2 * min t (4 / 5),
      fun t => (1 / 10 ^ 10) * t], fun x _ => by simp [Fin.sum_univ_three]⟩
  · exact ⟨![fun _ => 0, fun _ => 0, id], fun x _ => by simp [Fin.sum_univ_three]⟩
/-- First competitive equilibrium price vector `![1, 1, 1]` for `exA2Market`. -/
def exA2Price1 : Fin 3 → ℝ := ![1, 1, 1]
theorem exA2Price1_def : exA2Price1 = ![1, 1, 1] := rfl
@[simp] theorem exA2Price1_apply (j : Fin 3) : exA2Price1 j = ![1, 1, 1] j := rfl
/-- First competitive equilibrium allocation for `exA2Market`. -/
noncomputable def exA2Alloc1 : Fin 3 → Fin 3 → ℝ :=
  ![![4 / 5, 1 / 5, 0], ![1 / 5, 4 / 5, 0], ![0, 0, 1]]
theorem exA2Alloc1_def : exA2Alloc1 = ![![4 / 5, 1 / 5, 0], ![1 / 5, 4 / 5, 0], ![0, 0, 1]] := rfl
@[simp] theorem exA2Alloc1_apply (i : Fin 3) :
    exA2Alloc1 i = ![![4 / 5, 1 / 5, 0], ![1 / 5, 4 / 5, 0], ![0, 0, 1]] i := rfl
/-- Second competitive equilibrium price vector `![13/10, 9/20, 5/4]` for `exA2Market`. -/
noncomputable def exA2Price2 : Fin 3 → ℝ := ![13 / 10, 9 / 20, 5 / 4]
theorem exA2Price2_def : exA2Price2 = ![13 / 10, 9 / 20, 5 / 4] := rfl
@[simp] theorem exA2Price2_apply (j : Fin 3) : exA2Price2 j = ![13 / 10, 9 / 20, 5 / 4] j := rfl
/-- Second competitive equilibrium allocation for `exA2Market`. -/
noncomputable def exA2Alloc2 : Fin 3 → Fin 3 → ℝ :=
  ![![7 / 10, 1 / 5, 0], ![3 / 10, 4 / 5, 1 / 5], ![0, 0, 4 / 5]]
theorem exA2Alloc2_def :
    exA2Alloc2 = ![![7 / 10, 1 / 5, 0], ![3 / 10, 4 / 5, 1 / 5], ![0, 0, 4 / 5]] := rfl
@[simp] theorem exA2Alloc2_apply (i : Fin 3) :
    exA2Alloc2 i = ![![7 / 10, 1 / 5, 0], ![3 / 10, 4 / 5, 1 / 5], ![0, 0, 4 / 5]] i := rfl
private lemma mem_demand_fin3 {u : (Fin 3 → ℝ) → ℝ} {p x : Fin 3 → ℝ}
    (hx : x ∈ nonnegOrthant (Fin 3)) (hb : p 0 * x 0 + p 1 * x 1 + p 2 * x 2 ≤ 1)
    (hopt : ∀ y ∈ nonnegOrthant (Fin 3), p 0 * y 0 + p 1 * y 1 + p 2 * y 2 ≤ 1 → u y ≤ u x) :
    x ∈ demandSet u p 1 :=
  mem_demandSet_iff.mpr ⟨hx, by simpa [dotProduct, Fin.sum_univ_three] using hb,
    fun y hy_nn hy => hopt y hy_nn (by simpa [dotProduct, Fin.sum_univ_three] using hy)⟩
/-- `(exA2Alloc1, exA2Price1)` is a competitive equilibrium of `exA2Market`. -/
theorem exA2_isCompetitiveEquilibrium_one :
    exA2Market.IsCompetitiveEquilibrium exA2Alloc1 exA2Price1 := by
  rw [isCompetitiveEquilibrium_iff]
  refine ⟨forall_fin3 zero_le_one zero_le_one zero_le_one, forall_fin3 ?_ ?_ ?_,
    fun j => by fin_cases j <;> norm_num [Fin.sum_univ_three],
    fun j _ => by fin_cases j <;> norm_num [Fin.sum_univ_three]⟩
  · refine mem_demand_fin3 (forall_fin3 (by norm_num) (by norm_num) le_rfl) (by norm_num)
      fun y hy_nn hy_b => ?_
    dsimp [exA2Price1, exA2Util0, exA2Alloc1] at hy_b ⊢; norm_num
    linarith [u0_bound_price1 (y 0) (y 1), hy_nn 2]
  · refine mem_demand_fin3 (forall_fin3 (by norm_num) (by norm_num) le_rfl) (by norm_num)
      fun y hy_nn hy_b => ?_
    have h2_le : ((1 : ℝ) / 10 ^ 10) * y 2 ≤ (1 / 100) * y 2 :=
      mul_le_mul_of_nonneg_right (by norm_num) (hy_nn 2)
    dsimp [exA2Price1, exA2Util1, exA2Alloc1] at hy_b ⊢; norm_num
    linarith [u1_bound_price1 (y 0) (y 1), hy_nn 2]
  · refine mem_demand_fin3 (forall_fin3 le_rfl le_rfl zero_le_one) (by norm_num)
      fun y hy_nn hy_b => ?_
    dsimp [exA2Price1, exA2Util2, exA2Alloc1] at hy_b ⊢; linarith [hy_nn 0, hy_nn 1]
private lemma exA2_agent1_demand_near_price2 {p : Fin 3 → ℝ}
    (hp0_pos : 0 < p 0) (hp1_pos : 0 < p 1) (hp2_pos : 0 < p 2)
    (haff : p 0 * (3 / 10) + p 1 * (4 / 5) ≤ 1)
    (hr0 : (((1 : ℝ) / 10 ^ 10) / p 2) * p 0 < 1 / 100)
    (hr1 : (((1 : ℝ) / 10 ^ 10) / p 2) * p 1 < 2) :
    let w : Fin 3 → ℝ := ![3 / 10, 4 / 5, (1 - p 0 * (3 / 10) - p 1 * (4 / 5)) / p 2]
    w ∈ demandSet exA2Util1 p 1 ∧ ∀ z ∈ demandSet exA2Util1 p 1, z 0 = 3 / 10 ∧ z 1 = 4 / 5 := by
  intro w; set lam : ℝ := ((1 : ℝ) / 10 ^ 10) / p 2
  have hlam_pos : 0 < lam := div_pos (by norm_num) hp2_pos
  have hw_nn : w ∈ nonnegOrthant (Fin 3) :=
    forall_fin3 (by norm_num [w]) (by norm_num [w]) (div_nonneg (by linarith) hp2_pos.le)
  have hw_b : p ⬝ᵥ w = 1 := by
    simp only [w, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]; rw [mul_div_cancel₀ _ hp2_pos.ne']; ring
  have hgap : ∀ y : Fin 3 → ℝ, p ⬝ᵥ y ≤ 1 →
      ((1 / 100) * (3 / 10) + lam * p 0 * (y 0 - 3 / 10) - (1 / 100) * min (y 0) (3 / 10)) +
      (2 * (4 / 5) + lam * p 1 * (y 1 - 4 / 5) - 2 * min (y 1) (4 / 5)) ≤
      exA2Util1 w - exA2Util1 y := fun y hy_b => by
    have h2 : ((1 : ℝ) / 10 ^ 10) * y 2 =
        ((1 : ℝ) / 10 ^ 10) * w 2 + lam * p 2 * (y 2 - w 2) := by
      simp only [lam]; rw [div_mul_cancel₀ _ hp2_pos.ne']; ring
    have hd : lam * p 0 * (y 0 - 3 / 10) + lam * p 1 * (y 1 - 4 / 5) + lam * p 2 * (y 2 - w 2) =
        lam * (p ⬝ᵥ y - 1) := by
      rw [← hw_b]; simp only [w, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]; ring
    have hbd := mul_nonpos_of_nonneg_of_nonpos hlam_pos.le (sub_nonpos.mpr hy_b)
    simp only [exA2Util1_apply, w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      min_self] at h2 hd ⊢; linarith
  have hnn0 (t) :
      0 ≤ (1 / 100) * (3 / 10) + lam * p 0 * (t - 3 / 10) - (1 / 100) * min t (3 / 10) :=
    sub_nonneg.mpr (mul_min_le_linear (mul_nonneg hlam_pos.le hp0_pos.le) hr0.le)
  have hnn1 (t) : 0 ≤ 2 * (4 / 5) + lam * p 1 * (t - 4 / 5) - 2 * min t (4 / 5) :=
    sub_nonneg.mpr (mul_min_le_linear (mul_nonneg hlam_pos.le hp1_pos.le) hr1.le)
  refine ⟨mem_demandSet_iff.mpr ⟨hw_nn, hw_b.le, fun y _ hy_b => by
    linarith [hgap y hy_b, hnn0 (y 0), hnn1 (y 1)]⟩, fun z hz => ?_⟩
  rcases mem_demandSet_iff.mp hz with ⟨_, hz_b, hz_max⟩
  have hg := hgap z hz_b; have hge := hz_max w hw_nn hw_b.le
  exact ⟨eq_cap_of_mul_min_ge_linear (mul_pos hlam_pos hp0_pos) hr0 (by linarith [hnn1 (z 1)]),
    eq_cap_of_mul_min_ge_linear (mul_pos hlam_pos hp1_pos) hr1 (by linarith [hnn0 (z 0)])⟩
/-- `(exA2Alloc2, exA2Price2)` is a competitive equilibrium of `exA2Market`. -/
theorem exA2_isCompetitiveEquilibrium_two :
    exA2Market.IsCompetitiveEquilibrium exA2Alloc2 exA2Price2 := by
  rw [isCompetitiveEquilibrium_iff]
  refine ⟨forall_fin3 (by norm_num) (by norm_num) (by norm_num), forall_fin3 ?_ ?_ ?_,
    fun j => by fin_cases j <;> norm_num [Fin.sum_univ_three],
    fun j _ => by fin_cases j <;> norm_num [Fin.sum_univ_three]⟩
  · refine mem_demand_fin3 (forall_fin3 (by norm_num) (by norm_num) le_rfl) (by norm_num)
      fun y hy_nn hy_b => ?_
    dsimp [exA2Price2, exA2Util0, exA2Alloc2] at hy_b ⊢; norm_num
    linarith [min_le_left (y 0) (4 / 5), hy_nn 2]
  · have hdem := (exA2_agent1_demand_near_price2 (p := exA2Price2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
    have hw_eq : exA2Alloc2 1 =
        ![3 / 10, 4 / 5, (1 - exA2Price2 0 * (3 / 10) - exA2Price2 1 * (4 / 5)) / exA2Price2 2] :=
      by ext j; fin_cases j <;> norm_num
    rw [exA2Market_u_one, exA2Market_b, hw_eq]; exact hdem
  · refine mem_demand_fin3 (forall_fin3 le_rfl le_rfl (by norm_num)) (by norm_num)
      fun y hy_nn hy_b => ?_
    dsimp [exA2Price2, exA2Util2, exA2Alloc2] at hy_b ⊢; linarith [hy_nn 0, hy_nn 1]
/-- In every competitive equilibrium of `exA2Market`, `0 < p 2`. -/
theorem exA2_ce_price2_pos {x : Fin 3 → Fin 3 → ℝ} {p : Fin 3 → ℝ}
    (hce : exA2Market.IsCompetitiveEquilibrium x p) : 0 < p 2 := by
  rcases isCompetitiveEquilibrium_iff.mp hce with ⟨hp_nn, hdem, _, _⟩
  refine (eq_or_lt_of_le (hp_nn 2)).elim (fun hp20 => False.elim ?_) id
  rcases mem_demandSet_iff.mp (hdem 2) with ⟨hx2_nn, _, hx2_max⟩
  have hle := hx2_max ![0, 0, x 2 2 + 1]
    (forall_fin3 le_rfl le_rfl (by dsimp; linarith [hx2_nn 2]))
    (by simp [dotProduct, Fin.sum_univ_three, ← hp20])
  simp only [exA2Market_u_two, exA2Util2_apply, Matrix.cons_val] at hle; linarith
/-- In every competitive equilibrium of `exA2Market`, `x 0 2 = 0`. -/
theorem exA2_ce_alloc02_eq_zero {x : Fin 3 → Fin 3 → ℝ} {p : Fin 3 → ℝ}
    (hce : exA2Market.IsCompetitiveEquilibrium x p) : x 0 2 = 0 := by
  have hp2_pos := exA2_ce_price2_pos hce; rcases isCompetitiveEquilibrium_iff.mp hce with
    ⟨hp_nn, hdem, _, _⟩
  rcases mem_demandSet_iff.mp (hdem 0) with ⟨hx0_nn, hx0_b, hx0_max⟩
  set δ : ℝ := (p 2 * x 0 2) / (p 1 + 1)
  have hδ_nn : 0 ≤ δ := div_nonneg (mul_nonneg hp2_pos.le (hx0_nn 2)) (by linarith [hp_nn 1])
  have hp1_δ : p 1 * δ ≤ p 2 * x 0 2 := by
    rw [mul_div_assoc', div_le_iff₀ (by linarith [hp_nn 1])]; nlinarith [hp_nn 1, hx0_nn 2]
  have hy_b : p ⬝ᵥ ![x 0 0, x 0 1 + δ, 0] ≤ 1 := le_trans (by
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, mul_zero, add_zero]; linarith) hx0_b
  have hle := hx0_max ![x 0 0, x 0 1 + δ, 0]
    (forall_fin3 (hx0_nn 0) (by dsimp; linarith [hx0_nn 1]) le_rfl) hy_b
  simp only [exA2Market_u_zero, exA2Util0_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hle
  have hp2x : p 2 * x 0 2 = 0 :=
    (div_eq_zero_iff.mp (le_antisymm (by linarith) hδ_nn)).resolve_right (by linarith [hp_nn 1])
  exact (mul_eq_zero.mp hp2x).resolve_left hp2_pos.ne'
/-- In every competitive equilibrium of `exA2Market`, `0 < p 0` and `0 < p 1`. -/
theorem exA2_ce_price0_pos_and_price1_pos {x : Fin 3 → Fin 3 → ℝ} {p : Fin 3 → ℝ}
    (hce : exA2Market.IsCompetitiveEquilibrium x p) : 0 < p 0 ∧ 0 < p 1 := by
  rcases isCompetitiveEquilibrium_iff.mp hce with ⟨hp_nn, hdem, hsup, _⟩
  rcases mem_demandSet_iff.mp (hdem 0) with ⟨hx0_nn, hx0_b, hx0_max⟩
  rcases mem_demandSet_iff.mp (hdem 1) with ⟨hx1_nn, hx1_b, hx1_max⟩
  refine ⟨(eq_or_lt_of_le (hp_nn 0)).elim (fun hp00 => False.elim ?_) id,
    (eq_or_lt_of_le (hp_nn 1)).elim (fun hp10 => False.elim ?_) id⟩
  · have h0 : 4 / 5 ≤ x 0 0 := by
      simpa using hx0_max ![4 / 5, x 0 1, x 0 2]
        (forall_fin3 (by norm_num) (hx0_nn 1) (hx0_nn 2))
        (by simpa [dotProduct, Fin.sum_univ_three, ← hp00] using hx0_b)
    have h1 : 3 / 10 ≤ x 1 0 := by
      simpa using hx1_max ![3 / 10, x 1 1, x 1 2]
        (forall_fin3 (by norm_num) (hx1_nn 1) (hx1_nn 2))
        (by simpa [dotProduct, Fin.sum_univ_three, ← hp00] using hx1_b)
    have hs0 : x 0 0 + x 1 0 + x 2 0 ≤ 1 := by simpa [Fin.sum_univ_three] using hsup 0
    linarith [(mem_demandSet_iff.mp (hdem 2)).1 0]
  · have h := hx0_max ![x 0 0, x 0 1 + 1, x 0 2]
      (forall_fin3 (hx0_nn 0) (by dsimp; linarith [hx0_nn 1]) (hx0_nn 2))
      (by simpa [dotProduct, Fin.sum_univ_three, ← hp10] using hx0_b)
    simp only [exA2Market_u_zero, exA2Util0_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h; linarith
/-- In every competitive equilibrium of `exA2Market`, `x 2 0 = 0` and `x 2 1 = 0`. -/
theorem exA2_ce_alloc20_eq_zero_and_alloc21_eq_zero {x : Fin 3 → Fin 3 → ℝ} {p : Fin 3 → ℝ}
    (hce : exA2Market.IsCompetitiveEquilibrium x p) : x 2 0 = 0 ∧ x 2 1 = 0 := by
  obtain ⟨hp0, hp1⟩ := exA2_ce_price0_pos_and_price1_pos hce; have hp2 := exA2_ce_price2_pos hce
  rcases mem_demandSet_iff.mp ((isCompetitiveEquilibrium_iff.mp hce).2.1 2) with
    ⟨hx2_nn, hx2_b, hx2_max⟩
  set δ : ℝ := (p 0 * x 2 0 + p 1 * x 2 1) / p 2
  have hδ_nn : 0 ≤ δ := div_nonneg (by nlinarith [hx2_nn 0, hx2_nn 1]) hp2.le
  have hy_b : p ⬝ᵥ ![0, 0, x 2 2 + δ] ≤ 1 := le_trans (by
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, mul_zero, zero_add, mul_add, δ, mul_div_cancel₀ _ hp2.ne']; linarith) hx2_b
  have hle := hx2_max ![0, 0, x 2 2 + δ]
    (forall_fin3 le_rfl le_rfl (by dsimp; linarith [hx2_nn 2])) hy_b
  simp only [exA2Market_u_two, exA2Util2_apply, Matrix.cons_val] at hle
  have hsum0 : p 0 * x 2 0 + p 1 * x 2 1 = 0 :=
    (div_eq_zero_iff.mp (le_antisymm (by linarith) hδ_nn)).resolve_right hp2.ne'
  exact ⟨by nlinarith [hx2_nn 0, hx2_nn 1], by nlinarith [hx2_nn 0, hx2_nn 1]⟩
private lemma isNonSatiable_exA2Market : ∀ i, IsNonSatiable (exA2Market.u i) :=
  forall_fin3 isNonSatiable_exA2Util0 isNonSatiable_exA2Util1 isNonSatiable_exA2Util2
/-- In every competitive equilibrium of `exA2Market`, `p 0 + p 1 + p 2 = 3`. -/
theorem exA2_ce_sum_prices_eq_three {x : Fin 3 → Fin 3 → ℝ} {p : Fin 3 → ℝ}
    (hce : exA2Market.IsCompetitiveEquilibrium x p) : p 0 + p 1 + p 2 = 3 := by
  obtain ⟨hp0, hp1⟩ := exA2_ce_price0_pos_and_price1_pos hce; have hp2 := exA2_ce_price2_pos hce
  rcases isCompetitiveEquilibrium_iff.mp hce with ⟨_, hdem, _, hcl⟩
  have hb : ∀ i, p ⬝ᵥ x i = 1 := fun i => by
    simpa using (isNonSatiable_exA2Market i).dotProduct_eq_of_mem_demandSet (hdem i)
  have hc : ∀ j, ∑ i, p j * x i j = p j := fun j => by
    rw [← Finset.mul_sum, hcl j (by fin_cases j <;> assumption), mul_one]
  have hs : ∑ i, p ⬝ᵥ x i = p 0 + p 1 + p 2 := by
    simp_rw [dotProduct]; rw [Finset.sum_comm]; simp [Fin.sum_univ_three, hc]
  linarith [show ∑ i : Fin 3, p ⬝ᵥ x i = 3 by simp [hb]]
/-- Price isolation of `(exA2Alloc2, exA2Price2)` among all competitive equilibria. -/
theorem exA2_price2_isolated {x' : Fin 3 → Fin 3 → ℝ} {p' : Fin 3 → ℝ}
    (hce : exA2Market.IsCompetitiveEquilibrium x' p')
    (hp' : ∀ j, |p' j - exA2Price2 j| < 1 / 20) :
    p' = exA2Price2 ∧ x' = exA2Alloc2 := by
  have hp0_abs : -(1 / 20) < p' 0 - 13 / 10 ∧ p' 0 - 13 / 10 < 1 / 20 := abs_lt.mp (hp' 0)
  have hp1_abs : -(1 / 20) < p' 1 - 9 / 20 ∧ p' 1 - 9 / 20 < 1 / 20 := abs_lt.mp (hp' 1)
  have hp2_abs : -(1 / 20) < p' 2 - 5 / 4 ∧ p' 2 - 5 / 4 < 1 / 20 := abs_lt.mp (hp' 2)
  have hx02 := exA2_ce_alloc02_eq_zero hce; have hp_sum := exA2_ce_sum_prices_eq_three hce
  obtain ⟨hx20, hx21⟩ := exA2_ce_alloc20_eq_zero_and_alloc21_eq_zero hce
  rcases isCompetitiveEquilibrium_iff.mp hce with ⟨_, hdem, _, hcl⟩
  have hp2_pos : 0 < p' 2 := by linarith
  obtain ⟨hx10, hx11⟩ := (exA2_agent1_demand_near_price2 (by linarith) (by linarith) hp2_pos
    (by linarith) (by rw [div_mul_eq_mul_div, div_lt_iff₀ hp2_pos]; linarith)
    (by rw [div_mul_eq_mul_div, div_lt_iff₀ hp2_pos]; linarith)).2 (x' 1) (hdem 1)
  have c0 := hcl 0 (by linarith); rw [Fin.sum_univ_three] at c0
  have c1 := hcl 1 (by linarith); rw [Fin.sum_univ_three] at c1
  have ⟨hx00, hx01⟩ : x' 0 0 = 7 / 10 ∧ x' 0 1 = 1 / 5 := ⟨by linarith, by linarith⟩
  have hd0 := mem_demandSet_iff.mp (hdem 0)
  have hb0 : p' 0 * (7 / 10) + p' 1 * (1 / 5) ≤ 1 := by
    simpa [dotProduct, Fin.sum_univ_three, hx00, hx01, hx02] using hd0.2.1
  have hu0_val : exA2Util0 (x' 0) = 1 := by simp [hx00, hx01]; norm_num
  obtain ⟨hp'0, hp'1⟩ := agent0_price_eq_of_alloc2 (by linarith) (by linarith) hb0
    fun y0 y1 hy0 hy1 hyb => by
      have hm := hd0.2.2 ![y0, y1, 0] (forall_fin3 hy0 hy1 le_rfl)
        (by simpa [dotProduct, Fin.sum_univ_three] using hyb)
      rw [exA2Market_u_zero, hu0_val] at hm; simpa using hm
  have hp'2 : p' 2 = 5 / 4 := by linarith
  have hb2 : (5 / 4) * x' 2 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_three, hx20, hx21, hp'2] using
      (isNonSatiable_exA2Market 2).dotProduct_eq_of_mem_demandSet (hdem 2)
  have c2 := hcl 2 hp2_pos; rw [Fin.sum_univ_three] at c2
  have ⟨hx22, hx12⟩ : x' 2 2 = 4 / 5 ∧ x' 1 2 = 1 / 5 := ⟨by linarith, by linarith⟩
  exact ⟨by ext j; fin_cases j <;> simp [hp'0, hp'1, hp'2],
    by ext i j; fin_cases i <;> fin_cases j <;>
      simp [hx00, hx01, hx02, hx10, hx11, hx12, hx20, hx21, hx22]⟩
/-- Allocation isolation of `(exA2Alloc2, exA2Price2)` among all competitive equilibria. -/
theorem exA2_alloc2_isolated {x' : Fin 3 → Fin 3 → ℝ} {p' : Fin 3 → ℝ}
    (hce : exA2Market.IsCompetitiveEquilibrium x' p')
    (hx' : ∀ i j, |x' i j - exA2Alloc2 i j| < 1 / 100) :
    x' = exA2Alloc2 ∧ p' = exA2Price2 := by
  have hx02 := exA2_ce_alloc02_eq_zero hce; have hp_sum := exA2_ce_sum_prices_eq_three hce
  rcases isCompetitiveEquilibrium_iff.mp hce with ⟨hp_nn, hdem, _, _⟩
  have hx00_abs : -(1 / 100) < x' 0 0 - 7 / 10 ∧ x' 0 0 - 7 / 10 < 1 / 100 := abs_lt.mp (hx' 0 0)
  have hx01_abs : -(1 / 100) < x' 0 1 - 1 / 5 ∧ x' 0 1 - 1 / 5 < 1 / 100 := abs_lt.mp (hx' 0 1)
  have hb0_eq : p' 0 * x' 0 0 + p' 1 * x' 0 1 = 1 := by
    simpa [dotProduct, Fin.sum_univ_three, hx02] using
      (isNonSatiable_exA2Market 0).dotProduct_eq_of_mem_demandSet (hdem 0)
  obtain ⟨_, _, hratio⟩ := agent0_price_ratio_of_interior (x' 0 0) (x' 0 1)
    (hp_nn 0) (hp_nn 1) (by linarith) (by linarith) (by linarith) fun y0 y1 hy0 hy1 hyb => by
      simpa using (mem_demandSet_iff.mp (hdem 0)).2.2 ![y0, y1, 0] (forall_fin3 hy0 hy1 le_rfl)
        (by simpa [dotProduct, Fin.sum_univ_three] using hyb.trans_eq hb0_eq)
  have hp0_rel : p' 0 = (26 / 9) * p' 1 := by linarith
  have ⟨hp1_lt, hp1_gt⟩ : p' 1 < 60 / 131 ∧ 180 / 407 < p' 1 := ⟨by nlinarith, by nlinarith⟩
  refine (exA2_price2_isolated hce (forall_fin3 ?_ ?_ ?_)).symm
  · change |p' 0 - 13 / 10| < 1 / 20; exact abs_lt.mpr ⟨by linarith, by linarith⟩
  · change |p' 1 - 9 / 20| < 1 / 20; exact abs_lt.mpr ⟨by linarith, by linarith⟩
  · change |p' 2 - 5 / 4| < 1 / 20; exact abs_lt.mpr ⟨by linarith, by linarith⟩

end Papers.arxiv_2402_09994
