module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Van Tuyen, Kwan Deok Bae, Do Sang
   Kim, "Optimality conditions at infinity for nonsmooth minimax programming", arXiv:2405.09869,
   https://arxiv.org/abs/2405.09869. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_09869.MinimaxOptimality

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Section 4 Vector Optimization Applications and Non-Vacuity Witness for `arXiv:2405.09869`

Formalizes Section 4 of Nguyen Van Tuyen, Kwan Deok Bae, and Do Sang Kim, *"Optimality
conditions at infinity for nonsmooth minimax programming"* (`arXiv:2405.09869`): the KKT
necessary optimality condition at infinity for weak Pareto values (`necessary-VOP`), sufficient
conditions for nonemptiness and compactness of the weak Pareto solution set (`Thrm-sufficient-1`)
and for nonemptiness and boundedness of the Pareto solution set (`Thrm-sufficient-2`), together
with explicit joint non-vacuity witnesses on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `Papers.arxiv_2405_09869.necessaryVOP` (`necessary-VOP`).
- `Papers.arxiv_2405_09869.sufficientVOP_weakPareto` (`Thrm-sufficient-1`).
- `Papers.arxiv_2405_09869.sufficientVOP_pareto` (`Thrm-sufficient-2`).
- `Papers.arxiv_2405_09869.jointNonvacuityWitness_vop`: concrete joint non-vacuity checks on
  `EuclideanSpace ℝ (Fin 2)` for bounded and unbounded feasible sets.

## Source correspondence

- `main.tex:518-553`: `necessaryVOP`.
- `main.tex:556-606`: `sufficientVOP_weakPareto`.
- `main.tex:609-622`: `sufficientVOP_pareto`.

## Formalization Notes

None in this module.
-/

public section

open Filter Set
open scoped Topology Pointwise InnerProductSpace

namespace Papers.arxiv_2405_09869

section VectorOptimization

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

omit [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] in
private lemma nontrivial_of_not_isBounded_vop {S : Set H} (hS : ¬ Bornology.IsBounded S) :
    Nontrivial H := by
  by_contra hsub
  rw [not_nontrivial_iff_subsingleton] at hsub
  apply hS
  refine isBounded_iff_forall_norm_le.2 ⟨0, fun z _ ↦ ?_⟩
  rw [Subsingleton.elim z 0, norm_zero]

omit [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] in
private lemma tendsto_finset_sum_vop {ι M α : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] {l : Filter α} (s : Finset ι) {f : ι → α → M} {a : ι → M}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert b t hb ih =>
    simpa [Finset.sum_insert hb] using
      (hf b (Finset.mem_insert_self b t)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

omit [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] in
private lemma isLocallyLipschitzWithAt_of_lip_at_inf_vop {f : H → ℝ} {L R : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ x x' : H, R < ‖x‖ → R < ‖x'‖ → |f x - f x'| ≤ L * ‖x - x'‖)
    {x : H} (hx : R + 1 < ‖x‖) :
    VariationalAnalysis.IsLocallyLipschitzWithAt L f x := by
  refine ⟨hL, Metric.ball x 1, Metric.ball_mem_nhds x zero_lt_one, fun a ha b hb ↦ ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at ha hb
  have haR : R < ‖a‖ := by
    have htri : ‖x‖ ≤ ‖a‖ + ‖a - x‖ := by
      calc ‖x‖ = ‖a - (a - x)‖ := by rw [sub_sub_cancel]
        _ ≤ ‖a‖ + ‖a - x‖ := norm_sub_le _ _
    linarith
  have hbR : R < ‖b‖ := by
    have htri : ‖x‖ ≤ ‖b‖ + ‖b - x‖ := by
      calc ‖x‖ = ‖b - (b - x)‖ := by rw [sub_sub_cancel]
        _ ≤ ‖b‖ + ‖b - x‖ := norm_sub_le _ _
    linarith
  exact hlip a b haR hbR

private lemma norm_le_of_lip_at_inf_vop {f : H → ℝ} {L R : ℝ} (hL : 0 < L)
    (hlip : ∀ x x' : H, R < ‖x‖ → R < ‖x'‖ → |f x - f x'| ≤ L * ‖x - x'‖)
    {x v : H} (hx : R + 1 < ‖x‖)
    (hv : v ∈ VariationalAnalysis.innerLimitingSubdiff (fun z ↦ (f z : EReal)) x) :
    ‖v‖ ≤ L := by
  have hwith := isLocallyLipschitzWithAt_of_lip_at_inf_vop hL.le hlip hx
  have hclarke : v ∈ VariationalAnalysis.clarkeGradSubdiff f x := by
    rw [VariationalAnalysis.clarkeGradSubdiff_eq_convexHull_innerLimitingSubdiff
      hwith.isLocallyLipschitzAt]
    exact subset_convexHull ℝ _ hv
  exact hwith.norm_le_of_mem_clarkeGradSubdiff hclarke

omit [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] in
private lemma uniform_lip_at_inf_fin_vop (p : ℕ) [NeZero p] {g : Fin p → H → ℝ}
    (hg_lip : ∀ j, VariationalAnalysis.IsLipschitzAtInfinity (g j)) :
    ∃ L > (0 : ℝ), ∃ R₀ > (0 : ℝ), ∀ (j : Fin p) (x x' : H), R₀ < ‖x‖ → R₀ < ‖x'‖ →
      |g j x - g j x'| ≤ L * ‖x - x'‖ := by
  choose Lj hLj Rj hRj hlipj using hg_lip
  let L : ℝ := Finset.univ.sup' Finset.univ_nonempty Lj
  let R₀ : ℝ := Finset.univ.sup' Finset.univ_nonempty Rj
  refine ⟨L, lt_of_lt_of_le (hLj 0) (Finset.le_sup' Lj (Finset.mem_univ 0)),
    R₀, lt_of_lt_of_le (hRj 0) (Finset.le_sup' Rj (Finset.mem_univ 0)),
    fun j x x' hx hx' ↦ ?_⟩
  have h1 := hlipj j x x' (lt_of_le_of_lt (Finset.le_sup' Rj (Finset.mem_univ j)) hx)
    (lt_of_le_of_lt (Finset.le_sup' Rj (Finset.mem_univ j)) hx')
  exact h1.trans (mul_le_mul_of_nonneg_right (Finset.le_sup' Lj (Finset.mem_univ j))
    (norm_nonneg _))

omit [FiniteDimensional ℝ H] in
private lemma limitingSubdiffAtInfinity_sub_const (f : H → ℝ) (c : ℝ) :
    VariationalAnalysis.limitingSubdiffAtInfinity (fun z ↦ ((f z - c : ℝ) : EReal)) =
      VariationalAnalysis.limitingSubdiffAtInfinity (fun z ↦ (f z : EReal)) := by
  have heq_loc : ∀ z : H,
      VariationalAnalysis.innerLimitingSubdiff (fun u ↦ ((f u - c : ℝ) : EReal)) z =
        VariationalAnalysis.innerLimitingSubdiff (fun u ↦ (f u : EReal)) z := fun z ↦ by
    have hfun : (fun u : H ↦ ((f u - c : ℝ) : EReal)) =
        fun u ↦ (f u : EReal) + ((-c : ℝ) : EReal) := funext fun u ↦ by
      rw [← EReal.coe_add]
      rfl
    ext v
    rw [hfun, VariationalAnalysis.mem_innerLimitingSubdiff_iff,
      VariationalAnalysis.mem_innerLimitingSubdiff_iff,
      VariationalAnalysis.mem_limitingSubdiff_add_coe_iff_of_contDiffAt contDiffAt_const,
      fderiv_const_apply, sub_zero]
  ext u
  simp only [VariationalAnalysis.mem_limitingSubdiffAtInfinity_iff_exists_innerLimitingSubdiff,
    heq_loc]

omit [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] in
private lemma exists_subseq_norm_atTop_of_unbdd_seq {x : ℕ → H}
    (hunbdd : ¬ ∃ R : ℝ, ∀ k, ‖x k‖ ≤ R) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun k ↦ ‖x (φ k)‖) atTop atTop := by
  push Not at hunbdd
  have hfar : ∀ (N : ℕ) (B : ℝ), ∃ k ≥ N, B < ‖x k‖ := by
    intro N B
    by_contra hnone
    push Not at hnone
    obtain ⟨k, hk⟩ := hunbdd (max B (∑ j ∈ Finset.range N, ‖x j‖))
    by_cases hkN : N ≤ k
    · exact (lt_of_le_of_lt (le_max_left _ _) hk).not_ge (hnone k hkN)
    · have hk_lt : k ∈ Finset.range N := Finset.mem_range.2 (Nat.lt_of_not_le hkN)
      exact (lt_of_le_of_lt (le_max_right _ _) hk).not_ge
        (Finset.single_le_sum (fun j _ ↦ norm_nonneg (x j)) hk_lt)
  let φ : ℕ → ℕ := Nat.rec (Classical.choose (hfar 0 1))
    fun k prev ↦ Classical.choose (hfar (prev + 1) ((k : ℝ) + 2))
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦ by
    have hge := (Classical.choose_spec (hfar (φ k + 1) ((k : ℝ) + 2))).1
    change φ k < Classical.choose (hfar (φ k + 1) ((k : ℝ) + 2))
    omega
  have hφ_norm : ∀ k : ℕ, (k : ℝ) + 1 < ‖x (φ k)‖ := fun k ↦ by
    cases k with
    | zero => dsimp [φ]; simpa using (Classical.choose_spec (hfar 0 1)).2
    | succ k =>
      simpa [Nat.cast_add, add_assoc, one_add_one_eq_two] using
        (Classical.choose_spec (hfar (φ k + 1) ((k : ℝ) + 2))).2
  refine ⟨φ, hφ_mono, tendsto_atTop_mono (fun k ↦ (hφ_norm k).le) ?_⟩
  exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds

/-- **KKT necessary optimality condition at infinity for weak Pareto values** (`necessary-VOP`,
`main.tex:518-553`): if `yBar ∈ val^w(VP)`, `(CQ)` holds at infinity, and `x k ∈ F` satisfies
`‖x k‖ → ∞` and `f(x k) → yBar`, then there exist `α ∈ ℝ^m_+ \ {0}`, `β ∈ ℝ^p_+`,
`u_i ∈ ∂ f_i(∞)`, `v_j ∈ ∂ g_j(∞)`, and `w ∈ N_Ω(∞)` with
`∑ α_i u_i + ∑ β_j v_j + w = 0`. -/
theorem necessaryVOP
    {m p : ℕ} [NeZero m] {Ω : Set H} {f : Fin m → H → ℝ} {g : Fin p → H → ℝ}
    (hΩ_cl : IsClosed Ω)
    (hf_lsc : ∀ i, LowerSemicontinuous (f i))
    (hg_lsc : ∀ j, LowerSemicontinuous (g j))
    (hf_lip : ∀ i, VariationalAnalysis.IsLipschitzAtInfinity (f i))
    (hg_lip : ∀ j, VariationalAnalysis.IsLipschitzAtInfinity (g j))
    (hcq : SatisfiesCQAtInfinity Ω g)
    {yBar : Fin m → ℝ} (hy_val : yBar ∈ weakParetoVal (feasibleSet Ω g) f)
    {x : ℕ → H} (hx_mem : ∀ k, x k ∈ feasibleSet Ω g)
    (hx_inf : Tendsto (fun k ↦ ‖x k‖) atTop atTop)
    (hf_lim : Tendsto (fun k i ↦ f i (x k)) atTop (𝓝 yBar)) :
    ∃ (alpha : Fin m → ℝ) (u : Fin m → H) (beta : Fin p → ℝ) (v : Fin p → H) (w : H),
      (∀ i, 0 ≤ alpha i) ∧ alpha ≠ 0 ∧ (∀ j, 0 ≤ beta j) ∧
      (∀ i, u i ∈ VariationalAnalysis.limitingSubdiffAtInfinity (fun z ↦ (f i z : EReal))) ∧
      (∀ j, v j ∈ VariationalAnalysis.limitingSubdiffAtInfinity (fun z ↦ (g j z : EReal))) ∧
      w ∈ VariationalAnalysis.normalConeAtInfinity Ω ∧
      ∑ i, alpha i • u i + ∑ j, beta j • v j + w = 0 := by
  let fHat : Fin m → H → ℝ := fun i z ↦ f i z - yBar i
  let φHat : H → ℝ := fun z ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ fHat i z)
  have hfHat_lsc : ∀ i, LowerSemicontinuous (fHat i) := fun i ↦ by
    simpa [fHat, sub_eq_add_neg] using (hf_lsc i).add continuous_const.lowerSemicontinuous
  have hfHat_lip : ∀ i, VariationalAnalysis.IsLipschitzAtInfinity (fHat i) := fun i ↦ by
    obtain ⟨L, hL, R, hR, hlip⟩ := hf_lip i
    exact ⟨L, hL, R, hR, fun a b ha hb ↦ by
      simpa [fHat, sub_sub_sub_cancel_right] using hlip a b ha hb⟩
  have hφ_nonneg : ∀ z ∈ feasibleSet Ω g, 0 ≤ φHat z := fun z hz ↦ by
    obtain ⟨i, hi⟩ := (mem_weakParetoVal_iff.1 hy_val).2 z hz
    exact (sub_nonneg.2 hi).trans (Finset.le_sup' (fun j ↦ fHat j z) (Finset.mem_univ i))
  have hφ_lim0 : Tendsto (fun k ↦ φHat (x k)) atTop (𝓝 0) := by
    have hsum_lim : Tendsto (fun k ↦ ∑ i : Fin m, |f i (x k) - yBar i|) atTop (𝓝 0) := by
      have heq : (0 : ℝ) = ∑ _ : Fin m, (0 : ℝ) := by simp
      rw [heq]
      refine tendsto_finset_sum_vop Finset.univ fun i _ ↦ ?_
      have hi : Tendsto (fun k ↦ f i (x k)) atTop (𝓝 (yBar i)) :=
        ((continuous_apply i).tendsto yBar).comp hf_lim
      simpa [sub_self, abs_zero] using (hi.sub (tendsto_const_nhds (x := yBar i))).abs
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_lim
      (Eventually.of_forall fun k ↦ hφ_nonneg (x k) (hx_mem k))
      (Eventually.of_forall fun k ↦ Finset.sup'_le _ _ fun i _ ↦ ?_)
    exact (le_abs_self (f i (x k) - yBar i)).trans
      (Finset.single_le_sum (fun j _ ↦ abs_nonneg (f j (x k) - yBar j)) (Finset.mem_univ i))
  have hφ_inf : sInf (φHat '' feasibleSet Ω g) = 0 := by
    have hne : (φHat '' feasibleSet Ω g).Nonempty :=
      ⟨φHat (x 0), mem_image_of_mem φHat (hx_mem 0)⟩
    refine le_antisymm ?_ (le_csInf hne fun _ ⟨z, hz, hfz⟩ ↦ hfz ▸ hφ_nonneg z hz)
    exact ge_of_tendsto hφ_lim0 (Eventually.of_forall fun k ↦
      csInf_le ⟨0, fun _ ⟨z, hz, hfz⟩ ↦ hfz ▸ hφ_nonneg z hz⟩
        (mem_image_of_mem φHat (hx_mem k)))
  have hφ_lim : Tendsto (fun k ↦ φHat (x k)) atTop (𝓝 (sInf (φHat '' feasibleSet Ω g))) := by
    rwa [hφ_inf]
  obtain ⟨alpha, u, beta, v, w, halpha_nn, halpha_ne, hbeta_nn, hu_mem, hv_mem, hw_mem, hsum⟩ :=
    kktNecessaryAtInfinity hΩ_cl hfHat_lsc hg_lsc hfHat_lip hg_lip ⟨0, hφ_nonneg⟩ hcq
      hx_mem hx_inf hφ_lim
  refine ⟨alpha, u, beta, v, w, halpha_nn, halpha_ne, hbeta_nn, fun i ↦ ?_, hv_mem, hw_mem, hsum⟩
  have hui := hu_mem i
  dsimp only [fHat] at hui
  rwa [limitingSubdiffAtInfinity_sub_const (f i) (yBar i)] at hui

private lemma exists_mem_feasible_le_of_mem_weakParetoVal
    {m p : ℕ} [NeZero m] {Ω : Set H} {f : Fin m → H → ℝ} {g : Fin p → H → ℝ}
    (hΩ_cl : IsClosed Ω)
    (hf_lsc : ∀ i, LowerSemicontinuous (f i))
    (hg_lsc : ∀ j, LowerSemicontinuous (g j))
    (hf_lip : ∀ i, VariationalAnalysis.IsLipschitzAtInfinity (f i))
    (hg_lip : ∀ j, VariationalAnalysis.IsLipschitzAtInfinity (g j))
    (hcq : SatisfiesCQAtInfinity Ω g)
    (hno0 : (0 : H) ∉
      coFamily (fun i ↦ VariationalAnalysis.limitingSubdiffAtInfinity (fun z ↦ (f i z : EReal))) +
        posFamily (fun j ↦ VariationalAnalysis.limitingSubdiffAtInfinity
          (fun z ↦ (g j z : EReal))) +
        VariationalAnalysis.normalConeAtInfinity Ω)
    {yBar : Fin m → ℝ} (hy_val : yBar ∈ weakParetoVal (feasibleSet Ω g) f) :
    ∃ xBar ∈ feasibleSet Ω g, ∀ i, f i xBar ≤ yBar i := by
  obtain ⟨ySeq, hySeq_mem, hySeq_lim⟩ :=
    mem_closure_iff_seq_limit.1 (mem_weakParetoVal_iff.1 hy_val).1
  have hex : ∀ k : ℕ, ∃ x ∈ feasibleSet Ω g, (fun i ↦ f i x) = ySeq k := fun k ↦ hySeq_mem k
  choose x hx_mem hfx_eq using hex
  have hf_lim : Tendsto (fun k i ↦ f i (x k)) atTop (𝓝 yBar) := by
    have heq : (fun k i ↦ f i (x k)) = ySeq := funext fun k ↦ hfx_eq k
    rwa [heq]
  have hx_bdd : ∃ R : ℝ, ∀ k, ‖x k‖ ≤ R := by
    by_contra hunbdd
    obtain ⟨φ, hφ_mono, hx_inf⟩ := exists_subseq_norm_atTop_of_unbdd_seq hunbdd
    obtain ⟨alpha, u, beta, v, w, halpha_nn, halpha_ne, hbeta_nn, hu_mem, hv_mem, hw_mem, hsum⟩ :=
      necessaryVOP hΩ_cl hf_lsc hg_lsc hf_lip hg_lip hcq hy_val (fun k ↦ hx_mem (φ k)) hx_inf
        (hf_lim.comp hφ_mono.tendsto_atTop)
    have halpha_pos : ∃ i₀ : Fin m, 0 < alpha i₀ := by
      by_contra hall
      push Not at hall
      apply halpha_ne
      ext i
      exact le_antisymm (hall i) (halpha_nn i)
    obtain ⟨i₀, hi₀_pos⟩ := halpha_pos
    let S : ℝ := ∑ i, alpha i
    have hS_pos : 0 < S :=
      lt_of_lt_of_le hi₀_pos (Finset.single_le_sum (fun i _ ↦ halpha_nn i) (Finset.mem_univ i₀))
    apply hno0
    have hco : ∑ i, (S⁻¹ * alpha i) • u i ∈ coFamily fun i ↦
        VariationalAnalysis.limitingSubdiffAtInfinity (fun z ↦ (f i z : EReal)) := by
      refine ⟨fun i ↦ S⁻¹ * alpha i, u, fun i ↦ mul_nonneg (inv_nonneg.2 hS_pos.le) (halpha_nn i),
        ?_, hu_mem, rfl⟩
      rw [← Finset.mul_sum]
      exact inv_mul_cancel₀ hS_pos.ne'
    have hpos : ∑ j, (S⁻¹ * beta j) • v j ∈ posFamily fun j ↦
        VariationalAnalysis.limitingSubdiffAtInfinity (fun z ↦ (g j z : EReal)) :=
      ⟨fun j ↦ S⁻¹ * beta j, v, fun j ↦ mul_nonneg (inv_nonneg.2 hS_pos.le) (hbeta_nn j),
        hv_mem, rfl⟩
    have hw_smul : S⁻¹ • w ∈ VariationalAnalysis.normalConeAtInfinity Ω :=
      VariationalAnalysis.smul_mem_normalConeAtInfinity (inv_nonneg.2 hS_pos.le) hw_mem
    refine Set.mem_add.2 ⟨_, Set.mem_add.2 ⟨_, hco, _, hpos, rfl⟩, _, hw_smul, ?_⟩
    have hscaled : ∑ i, (S⁻¹ * alpha i) • u i + ∑ j, (S⁻¹ * beta j) • v j + S⁻¹ • w =
        S⁻¹ • (∑ i, alpha i • u i + ∑ j, beta j • v j + w) := by
      rw [smul_add, smul_add, Finset.smul_sum, Finset.smul_sum]
      congr 1
      congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ (smul_smul _ _ _).symm
    rw [hscaled, hsum, smul_zero]
  obtain ⟨R, hR⟩ := hx_bdd
  have hF_cl : IsClosed (feasibleSet Ω g) := isClosed_feasibleSet hΩ_cl hg_lsc
  have hK_cpt : IsCompact (feasibleSet Ω g ∩ Metric.closedBall (0 : H) R) :=
    (isCompact_closedBall (0 : H) R).inter_left hF_cl
  obtain ⟨xBar, hxBar_mem, ψ, hψ_mono, hx_lim⟩ :=
    hK_cpt.tendsto_subseq fun k ↦ ⟨hx_mem k, mem_closedBall_zero_iff.2 (hR k)⟩
  refine ⟨xBar, hxBar_mem.1, fun i ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  have hfi_lim : Tendsto (fun k ↦ f i (x (ψ k))) atTop (𝓝 (yBar i)) :=
    ((continuous_apply i).tendsto yBar).comp (hf_lim.comp hψ_mono.tendsto_atTop)
  let mid : ℝ := (yBar i + f i xBar) / 2
  have hlt_left : yBar i < mid := by dsimp [mid]; linarith
  have hlt_right : mid < f i xBar := by dsimp [mid]; linarith
  obtain ⟨N₁', hN₁'⟩ := eventually_atTop.1 (hx_lim.eventually (hf_lsc i xBar mid hlt_right))
  obtain ⟨N₂', hN₂'⟩ := eventually_atTop.1 (hfi_lim.eventually (Iio_mem_nhds hlt_left))
  have h1 := hN₁' (max N₁' N₂') (le_max_left _ _)
  change mid < f i (x (ψ (max N₁' N₂'))) at h1
  have h2 := hN₂' (max N₁' N₂') (le_max_right _ _)
  linarith

/-- **Sufficient optimality condition at infinity for weak Pareto solutions**
(`Thrm-sufficient-1`, `main.tex:556-606`): if `val^w(VP)` is nonempty, `(CQ)` holds at infinity,
and `0 ∉ co {∂ f_i(∞)} + pos {∂ g_j(∞)} + N_Ω(∞)`, then `sol^w(VP)` is nonempty and compact. -/
theorem sufficientVOP_weakPareto
    {m p : ℕ} [NeZero m] {Ω : Set H} {f : Fin m → H → ℝ} {g : Fin p → H → ℝ}
    (hΩ_cl : IsClosed Ω)
    (hf_lsc : ∀ i, LowerSemicontinuous (f i))
    (hg_lsc : ∀ j, LowerSemicontinuous (g j))
    (hf_lip : ∀ i, VariationalAnalysis.IsLipschitzAtInfinity (f i))
    (hg_lip : ∀ j, VariationalAnalysis.IsLipschitzAtInfinity (g j))
    (hval_ne : (weakParetoVal (feasibleSet Ω g) f).Nonempty)
    (hcq : SatisfiesCQAtInfinity Ω g)
    (hno0 : (0 : H) ∉
      coFamily (fun i ↦ VariationalAnalysis.limitingSubdiffAtInfinity (fun z ↦ (f i z : EReal))) +
        posFamily (fun j ↦ VariationalAnalysis.limitingSubdiffAtInfinity
          (fun z ↦ (g j z : EReal))) +
        VariationalAnalysis.normalConeAtInfinity Ω) :
    (weakParetoSol (feasibleSet Ω g) f).Nonempty ∧
      IsCompact (weakParetoSol (feasibleSet Ω g) f) := by
  have hne : (weakParetoSol (feasibleSet Ω g) f).Nonempty := by
    obtain ⟨yBar, hy_val⟩ := hval_ne
    obtain ⟨xBar, hxBar_F, hxBar_le⟩ :=
      exists_mem_feasible_le_of_mem_weakParetoVal hΩ_cl hf_lsc hg_lsc hf_lip hg_lip hcq hno0 hy_val
    refine ⟨xBar, mem_weakParetoSol_iff.2 ⟨hxBar_F, fun z hz ↦ ?_⟩⟩
    obtain ⟨i, hi⟩ := (mem_weakParetoVal_iff.1 hy_val).2 z hz
    exact ⟨i, (hxBar_le i).trans hi⟩
  have hbdd : Bornology.IsBounded (weakParetoSol (feasibleSet Ω g) f) := by
    by_contra hunbdd
    have hΩ_unbdd : ¬ Bornology.IsBounded Ω := fun hb ↦
      hunbdd (hb.subset fun _ hx ↦ (mem_weakParetoSol_iff.1 hx).1.1)
    have : Nontrivial H := nontrivial_of_not_isBounded_vop hΩ_unbdd
    have hex : ∀ k : ℕ, ∃ x ∈ weakParetoSol (feasibleSet Ω g) f, (k : ℝ) + 1 < ‖x‖ := by
      intro k
      by_contra hnone
      push Not at hnone
      exact hunbdd (isBounded_iff_forall_norm_le.2 ⟨(k : ℝ) + 1, fun z hz ↦ hnone z hz⟩)
    choose x hx_sol hx_norm using hex
    have hx_inf : Tendsto (fun k ↦ ‖x k‖) atTop atTop :=
      tendsto_atTop_mono (fun k ↦ (hx_norm k).le)
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    obtain ⟨R_cq, _, hR_cq⟩ := eventually_local_cq_of_satisfiesCQAtInfinity hΩ_cl hg_lip hcq
    obtain ⟨L_f, hL_f, R_f, _, hflip⟩ := uniform_lip_at_inf_fin_vop m hf_lip
    have hglip_ex : ∃ L_g > (0 : ℝ), ∃ R_g > (0 : ℝ),
        ∀ (j : Fin p) (z z' : H), R_g < ‖z‖ → R_g < ‖z'‖ → |g j z - g j z'| ≤ L_g * ‖z - z'‖ := by
      by_cases hp : p = 0
      · subst hp
        exact ⟨1, zero_lt_one, 1, zero_lt_one, fun j ↦ Fin.elim0 j⟩
      · have : NeZero p := ⟨hp⟩
        exact uniform_lip_at_inf_fin_vop p hg_lip
    obtain ⟨L_g, hL_g, R_g, _, hglip⟩ := hglip_ex
    let R : ℝ := max R_cq (max (R_f + 1) (R_g + 1))
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (tendsto_atTop.1 hx_inf (R + 1))
    have hkkt_seq : ∀ k : ℕ, ∃ (alpha : Fin m → ℝ) (u : Fin m → H) (beta : Fin p → ℝ)
        (v : Fin p → H) (w : H),
        (∀ i, 0 ≤ alpha i) ∧ (∀ j, 0 ≤ beta j) ∧ ∑ i, alpha i + ∑ j, beta j = 1 ∧
        (∀ i, u i ∈ VariationalAnalysis.innerLimitingSubdiff (fun z ↦ (f i z : EReal))
          (x (N₀ + k))) ∧
        (∀ j, v j ∈ VariationalAnalysis.innerLimitingSubdiff (fun z ↦ (g j z : EReal))
          (x (N₀ + k))) ∧
        (∀ i, ‖u i‖ ≤ L_f) ∧ (∀ j, ‖v j‖ ≤ L_g) ∧
        w ∈ VariationalAnalysis.innerLimitingNormalCone Ω (x (N₀ + k)) ∧
        ∑ i, alpha i • u i + ∑ j, beta j • v j + w = 0 := fun k ↦ by
      have hR_lt : R < ‖x (N₀ + k)‖ :=
        lt_of_lt_of_le (lt_add_one R) (hN₀ (N₀ + k) (Nat.le_add_right N₀ k))
      have hRcq_lt : R_cq < ‖x (N₀ + k)‖ := lt_of_le_of_lt (le_max_left _ _) hR_lt
      have hRf_lt : R_f + 1 < ‖x (N₀ + k)‖ :=
        lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hR_lt
      have hRg_lt : R_g + 1 < ‖x (N₀ + k)‖ :=
        lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hR_lt
      have hx_mem_k := (mem_weakParetoSol_iff.1 (hx_sol (N₀ + k))).1
      have hx_weak_k := (mem_weakParetoSol_iff.1 (hx_sol (N₀ + k))).2
      obtain ⟨alpha, u, beta, v, w, halpha_nn, hbeta_nn, hsum1, hu_mem, hv_mem, hw_mem, hsum0⟩ :=
        local_weakPareto_kkt_of_cq hΩ_cl hg_lsc
          (fun i ↦ (isLocallyLipschitzWithAt_of_lip_at_inf_vop hL_f.le (hflip i)
            hRf_lt).isLocallyLipschitzAt)
          (fun j ↦ (isLocallyLipschitzWithAt_of_lip_at_inf_vop hL_g.le (hglip j)
            hRg_lt).isLocallyLipschitzAt)
          hx_mem_k hx_weak_k
          (fun beta v w hnn _ hv hw hsum ↦
            hR_cq (x (N₀ + k)) hx_mem_k.1 hRcq_lt beta v w hnn hv hw hsum)
      refine ⟨alpha, u, beta, v, w, halpha_nn, hbeta_nn, hsum1, hu_mem, hv_mem, ?_, ?_,
        hw_mem, hsum0⟩
      · exact fun i ↦ norm_le_of_lip_at_inf_vop hL_f (hflip i) hRf_lt (hu_mem i)
      · exact fun j ↦ norm_le_of_lip_at_inf_vop hL_g (hglip j) hRg_lt (hv_mem j)
    choose alpha u beta v w halpha_nn hbeta_nn hsum1 hu_mem hv_mem hu_norm hv_norm hw_mem
      hsum0 using hkkt_seq
    have halpha_box : ∀ k : ℕ, alpha k ∈ {μ : Fin m → ℝ | ∀ i, μ i ∈ Set.Icc (0 : ℝ) 1} :=
      fun k i ↦ ⟨halpha_nn k i, by
        have hle : alpha k i ≤ ∑ i', alpha k i' :=
          Finset.single_le_sum (fun i' _ ↦ halpha_nn k i') (Finset.mem_univ i)
        have hβ_nn : 0 ≤ ∑ j, beta k j := Finset.sum_nonneg fun j _ ↦ hbeta_nn k j
        linarith [hsum1 k]⟩
    have hbeta_box : ∀ k : ℕ, beta k ∈ {μ : Fin p → ℝ | ∀ j, μ j ∈ Set.Icc (0 : ℝ) 1} :=
      fun k j ↦ ⟨hbeta_nn k j, by
        have hle : beta k j ≤ ∑ j', beta k j' :=
          Finset.single_le_sum (fun j' _ ↦ hbeta_nn k j') (Finset.mem_univ j)
        have hα_nn : 0 ≤ ∑ i, alpha k i := Finset.sum_nonneg fun i _ ↦ halpha_nn k i
        linarith [hsum1 k]⟩
    have hu_box : ∀ k : ℕ, u k ∈ {q : Fin m → H | ∀ i, q i ∈ Metric.closedBall (0 : H) L_f} :=
      fun k i ↦ mem_closedBall_zero_iff.2 (hu_norm k i)
    have hv_box : ∀ k : ℕ, v k ∈ {q : Fin p → H | ∀ j, q j ∈ Metric.closedBall (0 : H) L_g} :=
      fun k j ↦ mem_closedBall_zero_iff.2 (hv_norm k j)
    obtain ⟨alpha₀, halpha₀_mem, φ₁, hφ₁_mono, halpha_lim⟩ :=
      (isCompact_pi_infinite fun _ : Fin m ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1)).tendsto_subseq
        halpha_box
    obtain ⟨beta₀, hbeta₀_mem, φ₂, hφ₂_mono, hbeta_lim⟩ :=
      (isCompact_pi_infinite fun _ : Fin p ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1)).tendsto_subseq
        (fun k ↦ hbeta_box (φ₁ k))
    obtain ⟨u₀, _, φ₃, hφ₃_mono, hu_lim⟩ :=
      (isCompact_pi_infinite fun _ : Fin m ↦ isCompact_closedBall (0 : H) L_f).tendsto_subseq
        (fun k ↦ hu_box (φ₁ (φ₂ k)))
    obtain ⟨v₀, _, φ₄, hφ₄_mono, hv_lim⟩ :=
      (isCompact_pi_infinite fun _ : Fin p ↦ isCompact_closedBall (0 : H) L_g).tendsto_subseq
        (fun k ↦ hv_box (φ₁ (φ₂ (φ₃ k))))
    let ρ : ℕ → ℕ := fun k ↦ φ₁ (φ₂ (φ₃ (φ₄ k)))
    have hρ_mono : StrictMono ρ := hφ₁_mono.comp (hφ₂_mono.comp (hφ₃_mono.comp hφ₄_mono))
    have halpha_lim_i : ∀ i, Tendsto (fun k ↦ alpha (ρ k) i) atTop (𝓝 (alpha₀ i)) := fun i ↦
      ((continuous_apply i).tendsto alpha₀).comp
        (halpha_lim.comp (hφ₂_mono.comp (hφ₃_mono.comp hφ₄_mono)).tendsto_atTop)
    have hbeta_lim_j : ∀ j, Tendsto (fun k ↦ beta (ρ k) j) atTop (𝓝 (beta₀ j)) := fun j ↦
      ((continuous_apply j).tendsto beta₀).comp
        (hbeta_lim.comp (hφ₃_mono.comp hφ₄_mono).tendsto_atTop)
    have hu_lim_i : ∀ i, Tendsto (fun k ↦ u (ρ k) i) atTop (𝓝 (u₀ i)) := fun i ↦
      ((continuous_apply i).tendsto u₀).comp (hu_lim.comp hφ₄_mono.tendsto_atTop)
    have hv_lim_j : ∀ j, Tendsto (fun k ↦ v (ρ k) j) atTop (𝓝 (v₀ j)) := fun j ↦
      ((continuous_apply j).tendsto v₀).comp hv_lim
    have hx_shift : Tendsto (fun k ↦ ‖x (N₀ + ρ k)‖) atTop atTop := by
      have hadd : Tendsto (fun k : ℕ ↦ N₀ + ρ k) atTop atTop := by
        simpa only [Function.comp_def, add_comm] using
          (tendsto_add_atTop_nat N₀).comp hρ_mono.tendsto_atTop
      exact hx_inf.comp hadd
    have hu₀_mem : ∀ i, u₀ i ∈ VariationalAnalysis.limitingSubdiffAtInfinity
        (fun z ↦ (f i z : EReal)) := fun i ↦
      VariationalAnalysis.mem_limitingSubdiffAtInfinity_iff_exists_innerLimitingSubdiff.2
        ⟨fun k ↦ x (N₀ + ρ k), fun k ↦ u (ρ k) i, fun k ↦ hu_mem (ρ k) i, hx_shift, hu_lim_i i⟩
    have hv₀_mem : ∀ j, v₀ j ∈ VariationalAnalysis.limitingSubdiffAtInfinity
        (fun z ↦ (g j z : EReal)) := fun j ↦
      VariationalAnalysis.mem_limitingSubdiffAtInfinity_iff_exists_innerLimitingSubdiff.2
        ⟨fun k ↦ x (N₀ + ρ k), fun k ↦ v (ρ k) j, fun k ↦ hv_mem (ρ k) j, hx_shift, hv_lim_j j⟩
    let w₀ : H := -(∑ i, alpha₀ i • u₀ i + ∑ j, beta₀ j • v₀ j)
    have hw_lim : Tendsto (fun k ↦ w (ρ k)) atTop (𝓝 w₀) := by
      have heq : (fun k ↦ w (ρ k)) =
          fun k ↦ -(∑ i, alpha (ρ k) i • u (ρ k) i + ∑ j, beta (ρ k) j • v (ρ k) j) :=
        funext fun k ↦ eq_neg_of_add_eq_zero_right (hsum0 (ρ k))
      rw [heq]
      exact ((tendsto_finset_sum_vop Finset.univ fun i _ ↦
        (halpha_lim_i i).smul (hu_lim_i i)).add
        (tendsto_finset_sum_vop Finset.univ fun j _ ↦
          (hbeta_lim_j j).smul (hv_lim_j j))).neg
    have hw₀_mem : w₀ ∈ VariationalAnalysis.normalConeAtInfinity Ω :=
      (VariationalAnalysis.mem_normalConeAtInfinity_iff_exists_innerLimitingNormalCone
        fun _ _ ↦ ⟨1, zero_lt_one, hΩ_cl.inter Metric.isClosed_closedBall⟩).2
        ⟨fun k ↦ x (N₀ + ρ k), fun k ↦ w (ρ k),
          fun k ↦ (mem_weakParetoSol_iff.1 (hx_sol (N₀ + ρ k))).1.1, hx_shift,
          fun k ↦ hw_mem (ρ k), hw_lim⟩
    have hsum1₀ : ∑ i, alpha₀ i + ∑ j, beta₀ j = 1 := by
      have hlim_sum := (tendsto_finset_sum_vop Finset.univ fun i _ ↦ halpha_lim_i i).add
        (tendsto_finset_sum_vop Finset.univ fun j _ ↦ hbeta_lim_j j)
      have hone : (fun k ↦ ∑ i, alpha (ρ k) i + ∑ j, beta (ρ k) j) = fun _ ↦ (1 : ℝ) :=
        funext fun k ↦ hsum1 (ρ k)
      rw [hone] at hlim_sum
      exact tendsto_nhds_unique hlim_sum tendsto_const_nhds
    have hsum0₀ : ∑ i, alpha₀ i • u₀ i + ∑ j, beta₀ j • v₀ j + w₀ = 0 := add_neg_cancel _
    by_cases halpha_pos : 0 < ∑ i, alpha₀ i
    · apply hno0
      let S : ℝ := ∑ i, alpha₀ i
      have hco : ∑ i, (S⁻¹ * alpha₀ i) • u₀ i ∈ coFamily fun i ↦
          VariationalAnalysis.limitingSubdiffAtInfinity (fun z ↦ (f i z : EReal)) := by
        refine ⟨fun i ↦ S⁻¹ * alpha₀ i, u₀,
          fun i ↦ mul_nonneg (inv_nonneg.2 halpha_pos.le) (halpha₀_mem i).1, ?_, hu₀_mem, rfl⟩
        rw [← Finset.mul_sum]
        exact inv_mul_cancel₀ halpha_pos.ne'
      have hpos : ∑ j, (S⁻¹ * beta₀ j) • v₀ j ∈ posFamily fun j ↦
          VariationalAnalysis.limitingSubdiffAtInfinity (fun z ↦ (g j z : EReal)) :=
        ⟨fun j ↦ S⁻¹ * beta₀ j, v₀,
          fun j ↦ mul_nonneg (inv_nonneg.2 halpha_pos.le) (hbeta₀_mem j).1, hv₀_mem, rfl⟩
      have hw_smul : S⁻¹ • w₀ ∈ VariationalAnalysis.normalConeAtInfinity Ω :=
        VariationalAnalysis.smul_mem_normalConeAtInfinity (inv_nonneg.2 halpha_pos.le) hw₀_mem
      refine Set.mem_add.2 ⟨_, Set.mem_add.2 ⟨_, hco, _, hpos, rfl⟩, _, hw_smul, ?_⟩
      have hscaled : ∑ i, (S⁻¹ * alpha₀ i) • u₀ i + ∑ j, (S⁻¹ * beta₀ j) • v₀ j + S⁻¹ • w₀ =
          S⁻¹ • (∑ i, alpha₀ i • u₀ i + ∑ j, beta₀ j • v₀ j + w₀) := by
        rw [smul_add, smul_add, Finset.smul_sum, Finset.smul_sum]
        congr 1
        congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ (smul_smul _ _ _).symm
      rw [hscaled, hsum0₀, smul_zero]
    · have halpha_sum0 : ∑ i, alpha₀ i = 0 :=
        le_antisymm (le_of_not_gt halpha_pos) (Finset.sum_nonneg fun i _ ↦ (halpha₀_mem i).1)
      have halpha_all0 : ∀ i, alpha₀ i = 0 := fun i ↦
        (Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦ (halpha₀_mem i').1).1 halpha_sum0 i
          (Finset.mem_univ i)
      have hbeta_sum1 : ∑ j, beta₀ j = 1 := by linarith
      have hbeta_sum0 : ∑ j, beta₀ j • v₀ j + w₀ = 0 := by
        simpa [halpha_all0] using hsum0₀
      have hbeta_all0 := (satisfiesCQAtInfinity_iff.1 hcq) beta₀ v₀ w₀
        (fun j ↦ (hbeta₀_mem j).1) hv₀_mem hw₀_mem hbeta_sum0
      simp [hbeta_all0] at hbeta_sum1
  have hcl : IsClosed (weakParetoSol (feasibleSet Ω g) f) := by
    rw [← isSeqClosed_iff_isClosed]
    intro x xBar hx_sol hx_lim
    have hF_cl : IsClosed (feasibleSet Ω g) := isClosed_feasibleSet hΩ_cl hg_lsc
    have hxBar_F : xBar ∈ feasibleSet Ω g :=
      hF_cl.mem_of_tendsto hx_lim
        (Eventually.of_forall fun k ↦ (mem_weakParetoSol_iff.1 (hx_sol k)).1)
    rw [mem_weakParetoSol_iff]
    refine ⟨hxBar_F, ?_⟩
    by_contra hno
    push Not at hno
    obtain ⟨z, hzF, hlt⟩ := hno
    have hev : ∀ᶠ k in atTop, ∀ i : Fin m, f i z < f i (x k) :=
      Filter.eventually_all.2 fun i ↦ hx_lim.eventually (hf_lsc i xBar (f i z) (hlt i))
    obtain ⟨k, hk⟩ := hev.exists
    obtain ⟨i, hi⟩ := (mem_weakParetoSol_iff.1 (hx_sol k)).2 z hzF
    linarith [hk i]
  exact ⟨hne, Metric.isCompact_iff_isClosed_bounded.2 ⟨hcl, hbdd⟩⟩

/-- **Sufficient optimality condition at infinity for Pareto solutions** (`Thrm-sufficient-2`,
`main.tex:609-622`): if `val(VP)` is nonempty, `(CQ)` holds at infinity, and
`0 ∉ co {∂ f_i(∞)} + pos {∂ g_j(∞)} + N_Ω(∞)`, then `sol(VP)` is nonempty and bounded. -/
theorem sufficientVOP_pareto
    {m p : ℕ} [NeZero m] {Ω : Set H} {f : Fin m → H → ℝ} {g : Fin p → H → ℝ}
    (hΩ_cl : IsClosed Ω)
    (hf_lsc : ∀ i, LowerSemicontinuous (f i))
    (hg_lsc : ∀ j, LowerSemicontinuous (g j))
    (hf_lip : ∀ i, VariationalAnalysis.IsLipschitzAtInfinity (f i))
    (hg_lip : ∀ j, VariationalAnalysis.IsLipschitzAtInfinity (g j))
    (hval_ne : (paretoVal (feasibleSet Ω g) f).Nonempty)
    (hcq : SatisfiesCQAtInfinity Ω g)
    (hno0 : (0 : H) ∉
      coFamily (fun i ↦ VariationalAnalysis.limitingSubdiffAtInfinity (fun z ↦ (f i z : EReal))) +
        posFamily (fun j ↦ VariationalAnalysis.limitingSubdiffAtInfinity
          (fun z ↦ (g j z : EReal))) +
        VariationalAnalysis.normalConeAtInfinity Ω) :
    (paretoSol (feasibleSet Ω g) f).Nonempty ∧
      Bornology.IsBounded (paretoSol (feasibleSet Ω g) f) := by
  obtain ⟨yBar, hy_pareto⟩ := hval_ne
  have hy_weak : yBar ∈ weakParetoVal (feasibleSet Ω g) f :=
    paretoVal_subset_weakParetoVal (feasibleSet Ω g) f hy_pareto
  have hne : (paretoSol (feasibleSet Ω g) f).Nonempty := by
    obtain ⟨xBar, hxBar_F, hxBar_le⟩ :=
      exists_mem_feasible_le_of_mem_weakParetoVal hΩ_cl hf_lsc hg_lsc hf_lip hg_lip hcq hno0 hy_weak
    refine ⟨xBar, mem_paretoSol_iff.2 ⟨hxBar_F, fun z hz hle ↦ ?_⟩⟩
    have hzy : ∀ i, f i z ≤ yBar i := fun i ↦ (hle i).trans (hxBar_le i)
    have hzeq : (fun i ↦ f i z) = yBar := (mem_paretoVal_iff.1 hy_pareto).2 z hz hzy
    ext i
    have hfi : f i z = yBar i := congrFun hzeq i
    exact le_antisymm (hle i) (by linarith [hxBar_le i, hfi])
  have hweak_cpt := (sufficientVOP_weakPareto hΩ_cl hf_lsc hg_lsc hf_lip hg_lip
    ⟨yBar, hy_weak⟩ hcq hno0).2
  exact ⟨hne, hweak_cpt.isBounded.subset (paretoSol_subset_weakParetoSol (feasibleSet Ω g) f)⟩

private lemma limitingSubdiffAtInfinity_affine_coord0 (c d : ℝ) :
    VariationalAnalysis.limitingSubdiffAtInfinity
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ ((c * x 0 + d : ℝ) : EReal)) =
      {c • EuclideanSpace.single 0 (1 : ℝ)} := by
  let L₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let v₀ : EuclideanSpace ℝ (Fin 2) := c • EuclideanSpace.single 0 (1 : ℝ)
  let gFun : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ c * x 0 + d
  have hgFun_eq : gFun = fun x ↦ (c • L₀) x + d := funext fun x ↦ by
    simp [gFun, L₀, smul_apply, smul_eq_mul]
  have hgFun_cd : ContDiff ℝ 1 gFun := by
    rw [hgFun_eq]
    exact (c • L₀).contDiff.add contDiff_const
  have hgFun_fderiv : ∀ x, HasFDerivAt gFun (innerSL ℝ v₀) x := fun x ↦ by
    have h1 : HasFDerivAt gFun (c • L₀) x := by
      rw [hgFun_eq]
      exact (c • L₀).hasFDerivAt.add_const d
    refine h1.congr_fderiv (ContinuousLinearMap.ext fun z ↦ ?_)
    simp [L₀, v₀, smul_apply, PiLp.inner_apply, mul_comm]
  have hloc : ∀ x : EuclideanSpace ℝ (Fin 2),
      VariationalAnalysis.innerLimitingSubdiff (fun z ↦ (gFun z : EReal)) x = {v₀} := fun x ↦ by
    ext u
    rw [VariationalAnalysis.mem_innerLimitingSubdiff_iff,
      VariationalAnalysis.limitingSubdiff_coe_eq_singleton_of_contDiffAt
        (hgFun_cd.contDiffAt),
      (hgFun_fderiv x).fderiv, Set.mem_singleton_iff, Set.mem_singleton_iff]
    exact innerSL_inj
  ext u
  rw [VariationalAnalysis.mem_limitingSubdiffAtInfinity_iff_exists_innerLimitingSubdiff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨x, w, hw, _, hw_lim⟩
    have hw_eq : w = fun _ ↦ v₀ := funext fun k ↦ by
      have hk := hw k
      rw [hloc (x k), Set.mem_singleton_iff] at hk
      exact hk
    rw [hw_eq] at hw_lim
    exact tendsto_nhds_unique hw_lim tendsto_const_nhds
  · rintro rfl
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
    refine ⟨fun k ↦ ((k : ℝ) + 1) • e₀, fun _ ↦ v₀, fun k ↦ ?_, ?_, tendsto_const_nhds⟩
    · rw [hloc _, Set.mem_singleton_iff]
    · have heq : (fun k : ℕ ↦ ‖((k : ℝ) + 1) • e₀‖) = fun k : ℕ ↦ (k : ℝ) + 1 := funext fun k ↦ by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), he₀_norm, mul_one]
      rw [heq]
      exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds

private lemma affine_coord0_isLipschitzAtInfinity (c d : ℝ) :
    VariationalAnalysis.IsLipschitzAtInfinity
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ c * x 0 + d) := by
  refine ⟨|c| + 1, by positivity, 1, zero_lt_one, fun x y _ _ ↦ ?_⟩
  have hcoord : |x 0 - y 0| ≤ ‖x - y‖ := by
    have h := PiLp.norm_apply_le (x - y) 0
    simpa [Real.norm_eq_abs] using h
  calc |c * x 0 + d - (c * y 0 + d)| = |c| * |x 0 - y 0| := by
        rw [show c * x 0 + d - (c * y 0 + d) = c * (x 0 - y 0) from by ring, abs_mul]
    _ ≤ (|c| + 1) * ‖x - y‖ :=
        mul_le_mul (le_add_of_nonneg_right zero_le_one) hcoord (abs_nonneg _) (by positivity)

private lemma coord0_zero_of_mem_normalConeAtInfinity_ray
    {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ_eq : Ω = {x | 0 ≤ x 0 ∧ x 1 = 0} ∨ Ω = {x | x 1 = 0})
    {w : EuclideanSpace ℝ (Fin 2)} (hw : w ∈ VariationalAnalysis.normalConeAtInfinity Ω) :
    w 0 = 0 := by
  obtain ⟨x, wSeq, hxΩ, hx_inf, hw_fre, hw_lim⟩ :=
    VariationalAnalysis.mem_normalConeAtInfinity_iff.1 hw
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hx0_abs : ∀ k, ‖x k‖ = |x k 0| := fun k ↦ by
    have hx1 : x k 1 = 0 := by
      rcases hΩ_eq with rfl | rfl
      · exact (hxΩ k).2
      · exact hxΩ k
    refine (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).1 ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hx1]
    simp [Real.norm_eq_abs]
  obtain ⟨N, hN⟩ := eventually_atTop.1 (tendsto_atTop.1 hx_inf 2)
  have hwSeq0 : ∀ k ≥ N, wSeq k 0 = 0 := fun k hk ↦ by
    have hxk2 : 2 ≤ |x k 0| := by simpa [hx0_abs k] using hN k hk
    have hpair : ∀ {t : ℝ}, 0 < t → t < 1 → x k + t • e₀ ∈ Ω ∧ x k - t • e₀ ∈ Ω := by
      intro t ht0 ht1
      rcases hΩ_eq with rfl | rfl
      · have hpos : 0 ≤ x k 0 := (hxΩ k).1
        have hx0_ge2 : 2 ≤ x k 0 := by rwa [abs_of_nonneg hpos] at hxk2
        have hx1 : x k 1 = 0 := (hxΩ k).2
        refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
          simp [e₀, hx1] <;> linarith
      · have hx1 : x k 1 = 0 := hxΩ k
        refine ⟨?_, ?_⟩ <;> simp [e₀, hx1]
    have hinner_eq : ∀ z : EuclideanSpace ℝ (Fin 2), ⟪z, e₀⟫_ℝ = z 0 := fun z ↦ by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp [e₀]
    have hzero : ⟪wSeq k, e₀⟫_ℝ = 0 := by
      by_contra hne
      obtain ⟨_, hball⟩ :=
        VariationalAnalysis.mem_innerFrechetNormalCone_iff_exists_pos.1 (hw_fre k)
      obtain ⟨δ, hδ, hδ_ball⟩ := hball (|⟪wSeq k, e₀⟫_ℝ| / 2) (half_pos (abs_pos.2 hne))
      let t : ℝ := min (1 / 2) (δ / 2)
      have ht_pos : 0 < t := lt_min (by norm_num) (half_pos hδ)
      have ht_lt1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
      have ht_lt_δ : t < δ := (min_le_right _ _).trans_lt (half_lt_self hδ)
      have hplus : ‖(x k + t • e₀) - x k‖ < δ := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le, he₀_norm, mul_one]
        exact ht_lt_δ
      have hminus : ‖(x k - t • e₀) - x k‖ < δ := by
        rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg ht_pos.le, he₀_norm,
          mul_one]
        exact ht_lt_δ
      have hp := hδ_ball (x k + t • e₀) (hpair ht_pos ht_lt1).1 hplus
      have hm := hδ_ball (x k - t • e₀) (hpair ht_pos ht_lt1).2 hminus
      rw [add_sub_cancel_left, inner_smul_right, norm_smul, Real.norm_of_nonneg ht_pos.le,
        he₀_norm, mul_one] at hp
      rw [sub_sub_cancel_left, inner_neg_right, inner_smul_right, norm_neg, norm_smul,
        Real.norm_of_nonneg ht_pos.le, he₀_norm, mul_one] at hm
      have h1 : ⟪wSeq k, e₀⟫_ℝ ≤ |⟪wSeq k, e₀⟫_ℝ| / 2 := by nlinarith
      have h2 : -⟪wSeq k, e₀⟫_ℝ ≤ |⟪wSeq k, e₀⟫_ℝ| / 2 := by nlinarith
      have habs : |⟪wSeq k, e₀⟫_ℝ| ≤ |⟪wSeq k, e₀⟫_ℝ| / 2 := abs_le.2 ⟨by linarith, h1⟩
      linarith [abs_pos.2 hne]
    rwa [← hinner_eq (wSeq k)]
  have hlim0 : Tendsto (fun k ↦ wSeq k 0) atTop (𝓝 (w 0)) :=
    ((EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.tendsto w).comp hw_lim
  exact tendsto_nhds_unique hlim0 (tendsto_const_nhds.congr'
    (eventually_atTop.2 ⟨N, fun k hk ↦ (hwSeq0 k hk).symm⟩))

/-- **Joint non-vacuity witnesses on `EuclideanSpace ℝ (Fin 2)`**:
1. An unbounded `p = 1` vector/minimax problem (`Ω = {x | x 1 = 0}`, `g 0 x = x 0`,
   `f 0 x = 1 / (|x 0| + 1)`, `f 1 x = 0`) jointly satisfying all hypotheses of `necessaryVOP`
   and `kktNecessaryAtInfinity` along `x k = (-k, 0)`.
2. A constrained `p = 1` problem (`Ω = {x | 0 ≤ x 0 ∧ x 1 = 0}`, `g 0 x = x 0 - 1`,
   `f 0 x = x 0`, `f 1 x = 2 * x 0 + 1`) jointly satisfying all hypotheses of
   `sufficientVOP_weakPareto`, `sufficientVOP_pareto`, and `minimaxSufficientAtInfinity`.
3. An unbounded-feasible-set `p = 0` problem on the same unbounded closed ray `Ω` jointly
   satisfying all hypotheses of `sufficientVOP_weakPareto`, `sufficientVOP_pareto`, and
   `minimaxSufficientAtInfinity`. -/
theorem jointNonvacuityWitness_vop :
    ∃ (Ω₁ : Set (EuclideanSpace ℝ (Fin 2)))
      (f₁ : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (g₁ : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (x₁ : ℕ → EuclideanSpace ℝ (Fin 2))
      (y₁ : Fin 2 → ℝ),
      ¬ Bornology.IsBounded (feasibleSet Ω₁ g₁) ∧
      IsClosed Ω₁ ∧
      (∀ i, LowerSemicontinuous (f₁ i)) ∧
      (∀ j, LowerSemicontinuous (g₁ j)) ∧
      (∀ i, VariationalAnalysis.IsLipschitzAtInfinity (f₁ i)) ∧
      (∀ j, VariationalAnalysis.IsLipschitzAtInfinity (g₁ j)) ∧
      SatisfiesCQAtInfinity Ω₁ g₁ ∧
      y₁ ∈ weakParetoVal (feasibleSet Ω₁ g₁) f₁ ∧
      (∀ k, x₁ k ∈ feasibleSet Ω₁ g₁) ∧
      Tendsto (fun k ↦ ‖x₁ k‖) atTop atTop ∧
      Tendsto (fun k i ↦ f₁ i (x₁ k)) atTop (𝓝 y₁) ∧
      (∃ (Ω₂ : Set (EuclideanSpace ℝ (Fin 2)))
        (f₂ : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ)
        (g₂ : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ)
        (f₃_g : Fin 0 → EuclideanSpace ℝ (Fin 2) → ℝ),
        ¬ Bornology.IsBounded Ω₂ ∧
        IsClosed Ω₂ ∧
        (feasibleSet Ω₂ g₂).Nonempty ∧
        (paretoVal (feasibleSet Ω₂ g₂) f₂).Nonempty ∧
        (∀ i, LowerSemicontinuous (f₂ i)) ∧
        (∀ j, LowerSemicontinuous (g₂ j)) ∧
        (∀ i, VariationalAnalysis.IsLipschitzAtInfinity (f₂ i)) ∧
        (∀ j, VariationalAnalysis.IsLipschitzAtInfinity (g₂ j)) ∧
        SatisfiesCQAtInfinity Ω₂ g₂ ∧
        ((0 : EuclideanSpace ℝ (Fin 2)) ∉
          coFamily (fun i ↦ VariationalAnalysis.limitingSubdiffAtInfinity
            (fun z ↦ (f₂ i z : EReal))) +
            posFamily (fun j ↦ VariationalAnalysis.limitingSubdiffAtInfinity
              (fun z ↦ (g₂ j z : EReal))) +
            VariationalAnalysis.normalConeAtInfinity Ω₂) ∧
        ¬ Bornology.IsBounded (feasibleSet Ω₂ f₃_g) ∧
        (paretoVal (feasibleSet Ω₂ f₃_g) f₂).Nonempty ∧
        SatisfiesCQAtInfinity Ω₂ f₃_g ∧
        ((0 : EuclideanSpace ℝ (Fin 2)) ∉
          coFamily (fun i ↦ VariationalAnalysis.limitingSubdiffAtInfinity
            (fun z ↦ (f₂ i z : EReal))) +
            posFamily (fun j ↦ VariationalAnalysis.limitingSubdiffAtInfinity
              (fun z ↦ (f₃_g j z : EReal))) +
            VariationalAnalysis.normalConeAtInfinity Ω₂)) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let Ω₁ : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 1 = 0}
  let f₁₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ 1 / (|x 0| + 1)
  let f₁₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 0
  let f₁ : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := ![f₁₀, f₁₁]
  let g₁ : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ x ↦ 1 * x 0 + 0
  let x₁ : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ (-(k : ℝ)) • e₀
  let y₁ : Fin 2 → ℝ := 0
  have hΩ₁_cl : IsClosed Ω₁ :=
    isClosed_eq (EuclideanSpace.proj 1).continuous continuous_const
  have hF₁_iff : ∀ x, x ∈ feasibleSet Ω₁ g₁ ↔ x 1 = 0 ∧ x 0 ≤ 0 := fun x ↦ by
    rw [mem_feasibleSet_iff, Fin.forall_fin_one]
    simp [Ω₁, g₁]
  have hx₁_mem : ∀ k, x₁ k ∈ feasibleSet Ω₁ g₁ := fun k ↦ by
    rw [hF₁_iff]
    refine ⟨?_, ?_⟩ <;> simp [x₁, e₀]
  have hx₁_inf : Tendsto (fun k ↦ ‖x₁ k‖) atTop atTop := by
    have heq : (fun k ↦ ‖x₁ k‖) = Nat.cast := funext fun k ↦ by
      dsimp [x₁]
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (Nat.cast_nonneg k),
        show ‖e₀‖ = 1 from by simp [e₀], mul_one]
    rw [heq]
    exact tendsto_natCast_atTop_atTop
  have hF₁_unbdd : ¬ Bornology.IsBounded (feasibleSet Ω₁ g₁) := by
    intro hb
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hb
    obtain ⟨k, hk⟩ := (tendsto_atTop.1 hx₁_inf (R + 1)).exists
    linarith [hR (x₁ k) (hx₁_mem k)]
  have hf₁_lsc : ∀ i, LowerSemicontinuous (f₁ i) := fun i ↦ by
    fin_cases i
    · refine Continuous.lowerSemicontinuous ?_
      exact continuous_const.div ((EuclideanSpace.proj 0).continuous.abs.add continuous_const)
        fun z ↦ (add_pos_of_nonneg_of_pos (abs_nonneg _) zero_lt_one).ne'
    · exact continuous_const.lowerSemicontinuous
  have hg₁_lsc : ∀ j, LowerSemicontinuous (g₁ j) := fun j ↦ by
    fin_cases j
    exact ((continuous_const.mul (EuclideanSpace.proj 0).continuous).add
      continuous_const).lowerSemicontinuous
  have hf₁_lip : ∀ i, VariationalAnalysis.IsLipschitzAtInfinity (f₁ i) := fun i ↦ by
    fin_cases i
    · refine ⟨1, zero_lt_one, 1, zero_lt_one, fun x y _ _ ↦ ?_⟩
      dsimp [f₁, f₁₀]
      have hx_pos : (0 : ℝ) < |x 0| + 1 := by positivity
      have hy_pos : (0 : ℝ) < |y 0| + 1 := by positivity
      have hdiff : 1 / (|x 0| + 1) - 1 / (|y 0| + 1) =
          (|y 0| - |x 0|) / ((|x 0| + 1) * (|y 0| + 1)) := by
        field_simp; ring
      rw [hdiff, abs_div, abs_of_pos (mul_pos hx_pos hy_pos), one_mul]
      have hnum : |(|y 0| - |x 0|)| ≤ ‖x - y‖ := by
        have h1 : |(|y 0| - |x 0|)| ≤ |x 0 - y 0| := by
          rw [abs_sub_comm (x 0) (y 0)]
          exact abs_abs_sub_abs_le_abs_sub (y 0) (x 0)
        have h2 : |x 0 - y 0| ≤ ‖x - y‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 0
        exact h1.trans h2
      have hden : (1 : ℝ) ≤ (|x 0| + 1) * (|y 0| + 1) := by
        nlinarith [abs_nonneg (x 0), abs_nonneg (y 0)]
      calc |(|y 0| - |x 0|)| / ((|x 0| + 1) * (|y 0| + 1))
          ≤ ‖x - y‖ / ((|x 0| + 1) * (|y 0| + 1)) :=
            div_le_div_of_nonneg_right hnum (by positivity)
        _ ≤ ‖x - y‖ := div_le_self (norm_nonneg _) hden
    · exact ⟨1, zero_lt_one, 1, zero_lt_one, fun _ _ _ _ ↦ by simp [f₁, f₁₁]⟩
  have hg₁_lip : ∀ j, VariationalAnalysis.IsLipschitzAtInfinity (g₁ j) := fun j ↦ by
    fin_cases j
    exact affine_coord0_isLipschitzAtInfinity 1 0
  have hcq₁ : SatisfiesCQAtInfinity Ω₁ g₁ := by
    rw [satisfiesCQAtInfinity_iff]
    intro beta v w _ hv hw hsum j
    fin_cases j
    have hv0 : v 0 = e₀ := by
      have hsub := hv 0
      dsimp only [g₁] at hsub
      rw [limitingSubdiffAtInfinity_affine_coord0 1 0, one_smul, Set.mem_singleton_iff] at hsub
      exact hsub
    have hw0 : w 0 = 0 := coord0_zero_of_mem_normalConeAtInfinity_ray (Or.inr rfl) hw
    have hcoord := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hsum
    rw [PiLp.add_apply, PiLp.zero_apply, Fin.sum_univ_one, PiLp.smul_apply, smul_eq_mul,
      hv0, hw0, add_zero] at hcoord
    simpa [e₀] using hcoord
  have hf₁_lim : Tendsto (fun k i ↦ f₁ i (x₁ k)) atTop (𝓝 y₁) := by
    rw [tendsto_pi_nhds]
    intro i
    fin_cases i
    · have heq : (fun k : ℕ ↦ f₁ 0 (x₁ k)) = fun k : ℕ ↦ 1 / ((k : ℝ) + 1) := funext fun k ↦ by
        have h0 : x₁ k 0 = -(k : ℝ) := by simp [x₁, e₀]
        dsimp [f₁, f₁₀]
        rw [h0, abs_neg, abs_of_nonneg (Nat.cast_nonneg k)]
      change Tendsto (fun k ↦ f₁ 0 (x₁ k)) atTop (𝓝 (0 : ℝ))
      rw [heq]
      exact tendsto_one_div_add_atTop_nhds_zero_nat
    · simp [f₁, f₁₁, y₁]
  have hy₁_val : y₁ ∈ weakParetoVal (feasibleSet Ω₁ g₁) f₁ := by
    rw [mem_weakParetoVal_iff]
    refine ⟨mem_closure_iff_seq_limit.2
        ⟨fun k i ↦ f₁ i (x₁ k), fun k ↦ ⟨x₁ k, hx₁_mem k, rfl⟩, hf₁_lim⟩,
      fun _ _ ↦ ⟨1, le_rfl⟩⟩
  let Ω₂ : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 ≤ x 0 ∧ x 1 = 0}
  let f₂₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ 1 * x 0 + 0
  let f₂₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ 2 * x 0 + 1
  let f₂ : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := ![f₂₀, f₂₁]
  let g₂ : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ x ↦ 1 * x 0 + (-1)
  let f₃_g : Fin 0 → EuclideanSpace ℝ (Fin 2) → ℝ := Fin.elim0
  have hΩ₂_cl : IsClosed Ω₂ :=
    (isClosed_le continuous_const (EuclideanSpace.proj 0).continuous).inter
      (isClosed_eq (EuclideanSpace.proj 1).continuous continuous_const)
  have hΩ₂_unbdd : ¬ Bornology.IsBounded Ω₂ := by
    intro hb
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hb
    obtain ⟨k, hk⟩ := exists_nat_gt R
    have hk_mem : ((k : ℝ) • e₀) ∈ Ω₂ := by
      refine ⟨?_, ?_⟩ <;> simp [e₀]
    have hnorm : ‖(k : ℝ) • e₀‖ = (k : ℝ) := by
      rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg k),
        show ‖e₀‖ = 1 from by simp [e₀], mul_one]
    linarith [hR _ hk_mem]
  have hf₂_lsc : ∀ i, LowerSemicontinuous (f₂ i) := fun i ↦ by
    fin_cases i <;>
      exact ((continuous_const.mul (EuclideanSpace.proj 0).continuous).add
        continuous_const).lowerSemicontinuous
  have hg₂_lsc : ∀ j, LowerSemicontinuous (g₂ j) := fun j ↦ by
    fin_cases j
    exact ((continuous_const.mul (EuclideanSpace.proj 0).continuous).add
      continuous_const).lowerSemicontinuous
  have hf₂_lip : ∀ i, VariationalAnalysis.IsLipschitzAtInfinity (f₂ i) := fun i ↦ by
    fin_cases i
    · exact affine_coord0_isLipschitzAtInfinity 1 0
    · exact affine_coord0_isLipschitzAtInfinity 2 1
  have hg₂_lip : ∀ j, VariationalAnalysis.IsLipschitzAtInfinity (g₂ j) := fun j ↦ by
    fin_cases j
    exact affine_coord0_isLipschitzAtInfinity 1 (-1)
  have hcq₂ : SatisfiesCQAtInfinity Ω₂ g₂ := by
    rw [satisfiesCQAtInfinity_iff]
    intro beta v w _ hv hw hsum j
    fin_cases j
    have hv0 : v 0 = e₀ := by
      have hsub := hv 0
      dsimp only [g₂] at hsub
      rw [limitingSubdiffAtInfinity_affine_coord0 1 (-1), one_smul, Set.mem_singleton_iff] at hsub
      exact hsub
    have hw0 : w 0 = 0 := coord0_zero_of_mem_normalConeAtInfinity_ray (Or.inl rfl) hw
    have hcoord := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hsum
    rw [PiLp.add_apply, PiLp.zero_apply, Fin.sum_univ_one, PiLp.smul_apply, smul_eq_mul,
      hv0, hw0, add_zero] at hcoord
    simpa [e₀] using hcoord
  have h0_mem_F₂ : (0 : EuclideanSpace ℝ (Fin 2)) ∈ feasibleSet Ω₂ g₂ := by
    rw [mem_feasibleSet_iff, Fin.forall_fin_one]
    exact ⟨⟨le_rfl, rfl⟩, by simp [g₂]⟩
  have hpareto₂ : (fun i ↦ f₂ i 0) ∈ paretoVal (feasibleSet Ω₂ g₂) f₂ := by
    rw [mem_paretoVal_iff]
    refine ⟨subset_closure ⟨0, h0_mem_F₂, rfl⟩, fun x hx hle ↦ ?_⟩
    have hx0_nn : 0 ≤ x 0 := hx.1.1
    have hx0_le : f₂ 0 x ≤ f₂ 0 0 := hle 0
    have hx0_eq : x 0 = 0 := by
      dsimp [f₂, f₂₀] at hx0_le
      linarith
    ext i
    fin_cases i <;> simp [f₂, f₂₀, f₂₁, hx0_eq]
  have hno0₂ : (0 : EuclideanSpace ℝ (Fin 2)) ∉
      coFamily (fun i ↦ VariationalAnalysis.limitingSubdiffAtInfinity
        (fun z ↦ (f₂ i z : EReal))) +
        posFamily (fun j ↦ VariationalAnalysis.limitingSubdiffAtInfinity
          (fun z ↦ (g₂ j z : EReal))) +
        VariationalAnalysis.normalConeAtInfinity Ω₂ := by
    rintro ⟨_, ⟨_, ⟨lam, u, hlam_nn, hlam_sum, hu, rfl⟩,
      _, ⟨beta, v, hbeta_nn, hv, rfl⟩, rfl⟩, w, hw, hsum⟩
    have hu0 : u 0 = e₀ := by
      have h := hu 0
      change u 0 ∈ VariationalAnalysis.limitingSubdiffAtInfinity
        (fun z ↦ ((1 * z 0 + 0 : ℝ) : EReal)) at h
      rw [limitingSubdiffAtInfinity_affine_coord0 1 0, one_smul, Set.mem_singleton_iff] at h
      exact h
    have hu1 : u 1 = (2 : ℝ) • e₀ := by
      have h := hu 1
      change u 1 ∈ VariationalAnalysis.limitingSubdiffAtInfinity
        (fun z ↦ ((2 * z 0 + 1 : ℝ) : EReal)) at h
      rw [limitingSubdiffAtInfinity_affine_coord0 2 1, Set.mem_singleton_iff] at h
      exact h
    have hv0 : v 0 = e₀ := by
      have h := hv 0
      change v 0 ∈ VariationalAnalysis.limitingSubdiffAtInfinity
        (fun z ↦ ((1 * z 0 + (-1) : ℝ) : EReal)) at h
      rw [limitingSubdiffAtInfinity_affine_coord0 1 (-1), one_smul, Set.mem_singleton_iff] at h
      exact h
    have hw0 : w 0 = 0 := coord0_zero_of_mem_normalConeAtInfinity_ray (Or.inl rfl) hw
    have hcoord := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hsum
    rw [PiLp.add_apply, PiLp.add_apply, PiLp.zero_apply, hw0, add_zero,
      Fin.sum_univ_two, Fin.sum_univ_one] at hcoord
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hu0, hu1, hv0, e₀] at hcoord
    simp at hcoord
    rw [Fin.sum_univ_two] at hlam_sum
    have h0nn : 0 ≤ lam 0 := hlam_nn 0
    have h1nn : 0 ≤ lam 1 := hlam_nn 1
    have hbnn : 0 ≤ beta 0 := hbeta_nn 0
    linarith
  have hF₃_eq : feasibleSet Ω₂ f₃_g = Ω₂ := by
    ext x
    simp [mem_feasibleSet_iff]
  have hpareto₃ : (fun i ↦ f₂ i 0) ∈ paretoVal (feasibleSet Ω₂ f₃_g) f₂ := by
    rw [hF₃_eq, mem_paretoVal_iff]
    refine ⟨subset_closure ⟨0, ⟨le_rfl, rfl⟩, rfl⟩, fun x hx hle ↦ ?_⟩
    have hx0_nn : 0 ≤ x 0 := hx.1
    have hx0_le : f₂ 0 x ≤ f₂ 0 0 := hle 0
    have hx0_eq : x 0 = 0 := by
      dsimp [f₂, f₂₀] at hx0_le
      linarith
    ext i
    fin_cases i <;> simp [f₂, f₂₀, f₂₁, hx0_eq]
  have hcq₃ : SatisfiesCQAtInfinity Ω₂ f₃_g := by
    rw [satisfiesCQAtInfinity_iff]
    intro _ _ _ _ _ _ _ j
    exact Fin.elim0 j
  have hno0₃ : (0 : EuclideanSpace ℝ (Fin 2)) ∉
      coFamily (fun i ↦ VariationalAnalysis.limitingSubdiffAtInfinity
        (fun z ↦ (f₂ i z : EReal))) +
        posFamily (fun j ↦ VariationalAnalysis.limitingSubdiffAtInfinity
          (fun z ↦ (f₃_g j z : EReal))) +
        VariationalAnalysis.normalConeAtInfinity Ω₂ := by
    rintro ⟨_, ⟨_, ⟨lam, u, hlam_nn, hlam_sum, hu, rfl⟩,
      _, ⟨beta, v, _, _, rfl⟩, rfl⟩, w, hw, hsum⟩
    have hu0 : u 0 = e₀ := by
      have h := hu 0
      change u 0 ∈ VariationalAnalysis.limitingSubdiffAtInfinity
        (fun z ↦ ((1 * z 0 + 0 : ℝ) : EReal)) at h
      rw [limitingSubdiffAtInfinity_affine_coord0 1 0, one_smul, Set.mem_singleton_iff] at h
      exact h
    have hu1 : u 1 = (2 : ℝ) • e₀ := by
      have h := hu 1
      change u 1 ∈ VariationalAnalysis.limitingSubdiffAtInfinity
        (fun z ↦ ((2 * z 0 + 1 : ℝ) : EReal)) at h
      rw [limitingSubdiffAtInfinity_affine_coord0 2 1, Set.mem_singleton_iff] at h
      exact h
    have hw0 : w 0 = 0 := coord0_zero_of_mem_normalConeAtInfinity_ray (Or.inl rfl) hw
    have hcoord := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hsum
    rw [PiLp.add_apply, PiLp.add_apply, PiLp.zero_apply, hw0, add_zero, Fin.sum_univ_two,
      Finset.univ_eq_empty, Finset.sum_empty, PiLp.zero_apply, add_zero] at hcoord
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hu0, hu1, e₀] at hcoord
    simp at hcoord
    rw [Fin.sum_univ_two] at hlam_sum
    have h0nn : 0 ≤ lam 0 := hlam_nn 0
    have h1nn : 0 ≤ lam 1 := hlam_nn 1
    linarith
  exact ⟨Ω₁, f₁, g₁, x₁, y₁, hF₁_unbdd, hΩ₁_cl, hf₁_lsc, hg₁_lsc, hf₁_lip, hg₁_lip, hcq₁,
    hy₁_val, hx₁_mem, hx₁_inf, hf₁_lim,
    ⟨Ω₂, f₂, g₂, f₃_g, hΩ₂_unbdd, hΩ₂_cl, ⟨0, h0_mem_F₂⟩, ⟨_, hpareto₂⟩,
      hf₂_lsc, hg₂_lsc, hf₂_lip, hg₂_lip, hcq₂, hno0₂,
      by rwa [hF₃_eq], ⟨_, hpareto₃⟩, hcq₃, hno0₃⟩⟩

end VectorOptimization

end Papers.arxiv_2405_09869
