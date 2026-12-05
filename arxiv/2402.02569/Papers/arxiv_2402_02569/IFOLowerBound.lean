module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunyan Bai, Yuxing Liu, Luo Luo, "On the
   Complexity of Finite-Sum Smooth Optimization under the Polyak-{\L}ojasiewicz Condition",
   arXiv:2402.02569v1, https://arxiv.org/abs/2402.02569v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_02569.HardInstance
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Matrix.PosDef
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Incremental and Decentralized Local First-Order Lower Bounds (`arXiv:2402.02569v1`)

This module formalizes the incremental first-order oracle (IFO) lower bounds in Section 3.2 and
Appendices A.3--A.5 (Theorems 3.4 and 3.5, Corollary 3.6) together with the decentralized local
first-order oracle (LFO) lower bound on fully connected networks in Section 4 (Corollary 4.4) of
`arXiv:2402.02569v1`, under standard Lean axioms:

- **Theorem 3.4**: $\Omega(\kappa \sqrt{n} \log(\Delta / \epsilon))$ IFO lower
  bound in deterministic (`IsIFOTrajectory`) and randomized (`RandomizedIFORun`) forms when
  $L \ge 37 a \sqrt{n} \mu$ and $\epsilon < 0.005 \Delta$.
- **Theorem 3.5**: $\Omega(n)$ IFO lower bound in deterministic and randomized
  forms when $L \ge \mu$ and $\epsilon < \Delta / 2$.
- **Boundary counterexamples at $L = \mu$**: explicit $n$-call IFO and complete-graph DFO
  constructions achieving exact global optimality $f(\hat{\mathbf{x}}) = f^*$ simultaneously for all
  $\epsilon > 0$ whenever $L = \mu > 0$.
- **Corollary 3.6** and **Corollary 4.4**:
  repaired $\Omega(n + \kappa \sqrt{n} \log(\Delta / \epsilon))$ IFO and decentralized LFO lower
  bounds under $L \ge 37 a \sqrt{n} \mu$, full $\mu \le L$ regime splits, and the complete-graph
  mixing matrix with exact spectral gap $\gamma \in (0, 1]$ for $n \ge 2$.

## Main declarations

- `Papers.arxiv_2402_02569.queryCount`: per-component IFO query counter up to round $r$.
- `Papers.arxiv_2402_02569.thm_ifo_large_kappa`: Theorem 3.4.
- `Papers.arxiv_2402_02569.uVec`, `thm_ifo_large_n`: block indicator vectors and Theorem 3.5.
- `Papers.arxiv_2402_02569.completeGraphMixing`, `isMixingMatrix_completeGraph`,
  `spectralGap_completeGraphMixing`: complete-network mixing matrix for $\gamma \in (0, 1]$.
- `Papers.arxiv_2402_02569.dfoExecution_outVec_mem_span_queries`,
  `dfoExecution_to_ifoTrajectory`: simulation of discrete `DFOExecution` runs by sequential IFO
  trajectories with matching oracle call count.
- `Papers.arxiv_2402_02569.ifo_counterexample_L_eq_mu`,
  `decentralized_lfo_counterexample_L_eq_mu`, `ifo_disproof_unrepaired_cor`,
  `decentralized_lfo_disproof_unrepaired_cor`: $L = \mu$ boundary counterexamples.
- `Papers.arxiv_2402_02569.cor_ifo_repaired`, `cor_ifo_regime_split`,
  `cor_decentralized_lfo_repaired`, `cor_decentralized_lfo_regime_split`: repaired Corollaries 3.6
  and 4.4.

## Source correspondence

- `main.tex`, lines 344--356 and 830--900 (Theorem 3.4
  `\label{thm:kn}`).
- `main.tex`, lines 359--370 and 903--969 (Theorem 3.5
  `\label{thm:n}`).
- `main.tex`, lines 372--377 and 971--975 (Corollary 3.6
  `\label{cor:ifo}`).
- `main.tex`, lines 441--448 (Corollary 4.4
  `\label{cor:decentralized-lfo}`).

## Formalization Notes

- Corollaries 3.6 and 4.4 state the combined $\Omega(n + \kappa \sqrt{n} \log(1 / \epsilon))$ lower
  bound for all $L \ge \mu$, whereas Theorem 3.4 requires $L \ge 37 a \sqrt{n} \mu$: at
  $L = \mu > 0$ ($\kappa = 1$), every $L$-mean-squared smooth family whose average $f$ is $L$-PL
  satisfies $f(\mathbf{0} - L^{-1}\nabla f(\mathbf{0})) = f^*$, so $n$ IFO calls (or $n$ LFO calls
  and $n - 1$ communication rounds on any connected mixing network $(G, \mathbf{W})$) achieve exact
  global optimality simultaneously for all $\epsilon > 0$ (`ifo_counterexample_L_eq_mu`,
  `decentralized_lfo_counterexample_L_eq_mu`). Both corollaries hold under
  $L \ge 37 a \sqrt{n} \mu$ and give $\Omega(n)$ on $\mu \le L < 37 a \sqrt{n} \mu$.
- Theorem 3.4 inherits the repaired block-count parameter `hardTParam` from Lemma 3.1(e).
-/

public section

namespace Papers.arxiv_2402_02569

open MeasureTheory Filter Topology BigOperators
open scoped RealInnerProductSpace

/-! ### Expectation, counting, and calculus helpers -/

private theorem lt_integral_of_forall_lt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {φ : Ω → ℝ} {c : ℝ} (hφ : Integrable φ P)
    (h : ∀ ω : Ω, c < φ ω) : c < ∫ ω, φ ω ∂P := by
  have hsub_int : Integrable (fun ω ↦ φ ω - c) P := hφ.sub (integrable_const c)
  have hsupp : Function.support (fun ω ↦ φ ω - c) = Set.univ :=
    Set.eq_univ_of_forall fun ω ↦ (sub_pos.mpr (h ω)).ne'
  have hpos : 0 < ∫ ω, (φ ω - c) ∂P := by
    rw [MeasureTheory.integral_pos_iff_support_of_nonneg (fun ω ↦ (sub_pos.mpr (h ω)).le) hsub_int,
      hsupp]; simp
  rw [integral_sub hφ (integrable_const c), integral_const] at hpos
  have hp1 : P.real Set.univ = 1 := by simp [Measure.real]
  rw [hp1, one_smul] at hpos; linarith

private theorem card_filter_add_not {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter fun a ↦ ¬ p a).card = s.card := by
  classical
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1)]
  congr 1; ext a; simp only [Finset.mem_union, Finset.mem_filter]; tauto

/-- Number of rounds $s < r$ at which an IFO index sequence `idx` queries component $i$. -/
def queryCount {n : ℕ} (idx : ℕ → Fin n) (r : ℕ) (i : Fin n) : ℕ :=
  ((Finset.range r).filter (fun s ↦ idx s = i)).card

theorem queryCount_def {n : ℕ} (idx : ℕ → Fin n) (r : ℕ) (i : Fin n) :
    queryCount idx r i = ((Finset.range r).filter (fun s ↦ idx s = i)).card := by rfl

private theorem queryCount_succ_le_of_lt {n : ℕ} (idx : ℕ → Fin n) {s r : ℕ} (hsr : s < r)
    {i : Fin n} (hi : idx s = i) : queryCount idx s i + 1 ≤ queryCount idx r i := by
  rw [queryCount_def, queryCount_def]
  have hnotmem : s ∉ (Finset.range s).filter (fun u ↦ idx u = i) := by simp
  rw [← Finset.card_insert_of_notMem hnotmem]
  refine Finset.card_le_card fun u hu ↦ ?_
  rcases Finset.mem_insert.mp hu with rfl | hu'
  · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hsr, hi⟩
  · obtain ⟨hu_lt, hu_eq⟩ := Finset.mem_filter.mp hu'
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_trans (Finset.mem_range.mp hu_lt) hsr),
      hu_eq⟩

private theorem sum_queryCount {n : ℕ} (idx : ℕ → Fin n) (r : ℕ) :
    ∑ i : Fin n, queryCount idx r i = r := by
  simp only [queryCount_def]; rw [Finset.sum_card_fiberwise_eq_card_filter]; simp

/-! ### Large-$\kappa$ IFO lower bound -/

private theorem large_kappa_log_bounds {Δ ε : ℝ} (hΔ : 0 < Δ) (hε : 0 < ε)
    (hεΔ : ε < 5 / 1000 * Δ) :
    0 < 2 * ε / Δ ∧ 2 * ε / Δ < 1 / 100 ∧ 30 ≤ hardTParam (2 * ε / Δ) ∧
      Even (hardTParam (2 * ε / Δ)) ∧
      (hardTParam (2 * ε / Δ) : ℝ) ≤ Real.log (Δ / (3 * ε)) / Real.log (8 / 7) ∧
      4 * Real.log (Δ / ε) < (hardTParam (2 * ε / Δ) : ℝ) := by
  set δ := 2 * ε / Δ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ < 1 / 100 := by dsimp [δ]; rw [div_lt_iff₀ hΔ]; linarith
  have hratio : 2 / (3 * δ) = Δ / (3 * ε) := by dsimp [δ]; field_simp [hΔ.ne', hε.ne']
  have hbase : (1 : ℝ) < 8 / 7 := by norm_num
  have hlog87_pos : 0 < Real.log (8 / 7) := Real.log_pos hbase
  have hlog87_le : Real.log (8 / 7) ≤ 1 / 7 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 8 / 7)]
  have h200 : 200 < Δ / ε := by rw [lt_div_iff₀ hε]; linarith
  have harg3_gt : 200 / 3 < Δ / (3 * ε) := by rw [lt_div_iff₀ (by positivity)]; linarith
  have h30 : (30 : ℝ) ≤ Real.logb (8 / 7) (2 / (3 * δ)) := by
    rw [hratio, Real.le_logb_iff_rpow_le hbase (by positivity),
      show ((8 : ℝ) / 7) ^ (30 : ℝ) = ((8 : ℝ) / 7) ^ (30 : ℕ) by norm_cast]
    linarith [show ((8 : ℝ) / 7) ^ (30 : ℕ) ≤ 200 / 3 by norm_num]
  set k := Nat.floor ((1 / 2 : ℝ) * Real.logb (8 / 7) (2 / (3 * δ)))
  have htk : hardTParam δ = 2 * k := hardTParam_def δ
  have hk15 : 15 ≤ k := Nat.le_floor (by linarith)
  have hk_le : (k : ℝ) ≤ (1 / 2 : ℝ) * Real.logb (8 / 7) (2 / (3 * δ)) :=
    Nat.floor_le (by linarith)
  have ht_cast : (hardTParam δ : ℝ) = 2 * (k : ℝ) := by rw [htk]; push_cast; ring
  have ht_up : (hardTParam δ : ℝ) ≤ Real.log (Δ / (3 * ε)) / Real.log (8 / 7) := by
    have hb : Real.logb (8 / 7) (2 / (3 * δ)) = Real.log (Δ / (3 * ε)) / Real.log (8 / 7) := by
      rw [hratio, Real.logb]
    linarith
  have hu33 : 33 < Real.logb (8 / 7) (Δ / ε) := by
    rw [Real.lt_logb_iff_rpow_lt hbase (by positivity),
      show ((8 : ℝ) / 7) ^ (33 : ℝ) = ((8 : ℝ) / 7) ^ (33 : ℕ) by norm_cast]
    linarith [show ((8 : ℝ) / 7) ^ (33 : ℕ) < 200 by norm_num]
  have hlog3 : Real.logb (8 / 7) 3 < 9 := by
    rw [Real.logb_lt_iff_lt_rpow hbase (by norm_num),
      show ((8 : ℝ) / 7) ^ (9 : ℝ) = ((8 : ℝ) / 7) ^ (9 : ℕ) by norm_cast]
    norm_num
  have hb_diff : Real.logb (8 / 7) (2 / (3 * δ)) =
      Real.logb (8 / 7) (Δ / ε) - Real.logb (8 / 7) 3 := by
    rw [hratio, show Δ / (3 * ε) = (Δ / ε) / 3 by ring,
      Real.logb_div (by positivity) (by norm_num)]
  have hk_gt : (1 / 2 : ℝ) * Real.logb (8 / 7) (2 / (3 * δ)) < (k : ℝ) + 1 :=
    Nat.lt_floor_add_one ((1 / 2 : ℝ) * Real.logb (8 / 7) (2 / (3 * δ)))
  have hlog_pos : 0 < Real.log (Δ / ε) := Real.log_pos (by linarith)
  have hu_ge : 7 * Real.log (Δ / ε) ≤ Real.logb (8 / 7) (Δ / ε) := by
    rw [Real.logb, le_div_iff₀ hlog87_pos]; nlinarith
  exact ⟨hδ0, hδ1, by omega, ⟨k, by omega⟩, ht_up, by linarith⟩

private theorem isSupportedPrefix_large_kappa_traj {T t n : ℕ} (hT : 0 < T) {α β : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin ((T * t) * n))} {idx : ℕ → Fin n}
    (htraj : IsIFOTrajectory
      (fun i z ↦ α * gHard T t (β • blockProj (T * t) n i z)) 0 x idx) :
    ∀ (r : ℕ) (i : Fin n),
      IsSupportedPrefix (queryCount idx r i) (blockProj (T * t) n i (x r)) := by
  have hghat_diff : Differentiable ℝ (fun y : EuclideanSpace ℝ (Fin (T * t)) ↦
      α * gHard T t (β • y)) :=
    fun y ↦ (hasGradientAt_scale (isSmooth_gHard hT).differentiable α β y).differentiableAt
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro i
    refine Submodule.span_induction ?_ ?_ ?_ ?_ (htraj.mem_span_gradients_of_zero r)
    · rintro v ⟨s, hs, rfl⟩
      have hgrad := gradient_comp_blockProj (n := n) hghat_diff (idx s) (x s)
      rw [hgrad, gradient_scale (isSmooth_gHard hT).differentiable α β]
      by_cases hji : idx s = i
      · subst hji
        have hproj : ∀ w : EuclideanSpace ℝ (Fin (T * t)),
            blockProj (T * t) n (idx s) (blockEmbed (T * t) n (idx s) w) = w := fun w ↦ by
          ext l; rw [blockProj_apply, blockEmbed_apply_same]
        rw [hproj]
        exact ((gHard_zero_chain hT (queryCount idx s (idx s)) _
          ((ih s hs (idx s)).smul β)).smul (α * β)).mono (queryCount_succ_le_of_lt idx hs rfl)
      · rw [show blockProj (T * t) n i (blockEmbed (T * t) n (idx s) _) = 0 from by
          ext l; rw [blockProj_apply, blockEmbed_apply_other (T * t) n hji _ l]; rfl]
        exact isSupportedPrefix_zero_vec _
    · rw [map_zero]; exact isSupportedPrefix_zero_vec _
    · intro u w _ _ hu hw; rw [map_add]; exact hu.add hw
    · intro c u _ hu; rw [map_smul]; exact hu.smul c

private theorem pigeonhole_good_blocks {n m r : ℕ} {idx : ℕ → Fin n} (hm_even : Even m)
    (hm30 : 30 ≤ m) (hr_le : r ≤ n * m / 4) :
    n ≤ 2 * (Finset.univ.filter fun i : Fin n ↦ queryCount idx r i ≤ m / 2).card := by
  classical
  set h := m / 2
  obtain ⟨k, hk⟩ := hm_even
  have hm2 : m = 2 * h := by omega
  have hh_pos : 0 < h := by omega
  set good := Finset.univ.filter fun i : Fin n ↦ queryCount idx r i ≤ h
  set bad := Finset.univ.filter fun i : Fin n ↦ ¬ (queryCount idx r i ≤ h)
  have hpart : good.card + bad.card = n := by
    simpa [good, bad] using
      card_filter_add_not (Finset.univ : Finset (Fin n)) (fun i ↦ queryCount idx r i ≤ h)
  have hbad_sum : bad.card * (h + 1) ≤ r := by
    calc
      bad.card * (h + 1) = ∑ _i ∈ bad, (h + 1) := by simp
      _ ≤ ∑ i ∈ bad, queryCount idx r i := Finset.sum_le_sum fun i hi ↦ by
          have := (Finset.mem_filter.mp hi).2; omega
      _ ≤ ∑ i : Fin n, queryCount idx r i :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ Nat.zero_le _
      _ = r := sum_queryCount idx r
  have h4r : 4 * r ≤ 2 * (n * h) := by
    have h1 : 4 * (n * m / 4) ≤ n * m := Nat.mul_div_le (n * m) 4
    have h2 : n * m = 2 * (n * h) := by rw [hm2]; ring
    omega
  have hbad_le : 2 * bad.card ≤ n := by
    by_contra hgt
    have : n * h < 2 * bad.card * h := Nat.mul_lt_mul_of_pos_right (by omega) hh_pos
    have : 2 * bad.card * h ≤ 2 * (bad.card * (h + 1)) := by nlinarith
    omega
  omega

/-- For any $n \ge 1$ and positive parameters $L, \mu, \Delta, \epsilon$ with
$\epsilon < 0.005 \Delta$ and $L \ge 37 a \sqrt{n} \mu$, there exists an $L$-mean-squared smooth
family $\{f_i : \mathbb{R}^d \to \mathbb{R}\}_{i=1}^n$ with
$d \le \frac{1}{37 a \log(8/7)} \kappa \sqrt{n} \log(\Delta / (3\epsilon))$ whose average $f$ is
$\mu$-PL with $f(\mathbf{0}) - f^* \le \Delta$, such that every deterministic or randomized IFO
algorithm starting at $\mathbf{0}$ incurs strict suboptimality $> \epsilon$ for all rounds
$r < N_0$ with $N_0 \ge \frac{1}{74 a} \kappa \sqrt{n} \log(\Delta / \epsilon)$. -/
theorem thm_ifo_large_kappa.{u} {n : ℕ} (hn : 1 ≤ n) {L μ Δ ε : ℝ}
    (hμ : 0 < μ) (hΔ : 0 < Δ) (hε : 0 < ε) (hεΔ : ε < 5 / 1000 * Δ)
    (hL : 37 * plConstA * Real.sqrt n * μ ≤ L) :
    ∃ (d : ℕ) (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (N₀ : ℕ),
      (d : ℝ) ≤ (1 / (37 * plConstA * Real.log (8 / 7))) * conditionNumber L μ *
        Real.sqrt n * Real.log (Δ / (3 * ε)) ∧
      IsMeanSquaredSmooth L f ∧
      IsPL μ (TauCeti.finiteSumObj f) ∧
      TauCeti.finiteSumObj f 0 - optVal (TauCeti.finiteSumObj f) ≤ Δ ∧
      (1 / (74 * plConstA)) * conditionNumber L μ * Real.sqrt n * Real.log (Δ / ε) ≤
        (N₀ : ℝ) ∧
      (∀ (x : ℕ → EuclideanSpace ℝ (Fin d)) (idx : ℕ → Fin n),
        IsIFOTrajectory f 0 x idx → ∀ r < N₀,
          ε < TauCeti.finiteSumObj f (x r) - optVal (TauCeti.finiteSumObj f) ∧
          ¬ IsEpsSuboptimal ε (TauCeti.finiteSumObj f) (x r)) ∧
      (∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (run : RandomizedIFORun Ω f 0) (r : ℕ),
        r < N₀ → Integrable (fun ω ↦ TauCeti.finiteSumObj f (run.x r ω)) P →
          ε < ∫ ω, (TauCeti.finiteSumObj f (run.x r ω) - optVal (TauCeti.finiteSumObj f)) ∂P) := by
  have hn_real : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_real
  have ha_pos : 0 < plConstA := by rw [plConstA_def]; norm_num
  have hdenom_pos : 0 < 37 * plConstA * Real.sqrt n * μ := by positivity
  have hL_pos : 0 < L := lt_of_lt_of_le hdenom_pos hL
  let T : ℕ := Nat.floor (L / (37 * plConstA * Real.sqrt n * μ))
  have hquot_ge1 : ((1 : ℕ) : ℝ) ≤ L / (37 * plConstA * Real.sqrt n * μ) := by
    simpa using (one_le_div hdenom_pos).mpr hL
  have hT1 : 1 ≤ T := Nat.le_floor hquot_ge1
  have hT_real_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT1
  have hT_le : (T : ℝ) ≤ L / (37 * plConstA * Real.sqrt n * μ) :=
    Nat.floor_le (by positivity)
  have hT_gt : L / (74 * plConstA * Real.sqrt n * μ) < (T : ℝ) := by
    have hlt1 := Nat.lt_floor_add_one (L / (37 * plConstA * Real.sqrt n * μ))
    have hT_ge1 : (1 : ℝ) ≤ T := by exact_mod_cast hT1
    linarith [show L / (74 * plConstA * Real.sqrt n * μ) =
      (L / (37 * plConstA * Real.sqrt n * μ)) / 2 by ring]
  let δ : ℝ := 2 * ε / Δ
  let t : ℕ := hardTParam δ
  obtain ⟨hδ0, hδ1, ht30, ht_even, ht_upper, ht_lower⟩ := large_kappa_log_bounds hΔ hε hεΔ
  let m : ℕ := T * t
  let d : ℕ := m * n
  let α : ℝ := Δ / (3 * (T : ℝ))
  let β : ℝ := Real.sqrt (3 * Real.sqrt n * L * (T : ℝ) / (37 * Δ))
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hβ_pos : 0 < β := Real.sqrt_pos.mpr (by positivity)
  have hβ_sq : β ^ 2 = 3 * Real.sqrt n * L * (T : ℝ) / (37 * Δ) := Real.sq_sqrt (by positivity)
  let f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun i x ↦ α * gHard T t (β • blockProj m n i x)
  let N₀ : ℕ := n * m / 4 + 1
  obtain ⟨hghat_sm, hghat_pl, hghat_opt, hghat_gap⟩ :=
    scale_smooth_pl (isSmooth_gHard hT1) (isPL_gHard hT1) hα_pos hβ_pos
  obtain ⟨hf_ms0, _, hf_pl0, hf_opt, hf_gap⟩ :=
    finite_sum_block_smooth_pl hn hghat_sm hghat_pl
  have hL_param : α * β ^ 2 * 37 / Real.sqrt n = L := by
    rw [hβ_sq]; dsimp [α]; field_simp [hT_real_pos.ne', hΔ.ne', hsqrt_pos.ne']
  have hmu_param : μ ≤ α * β ^ 2 * (1 / (plConstA * (T : ℝ))) / (n : ℝ) := by
    rw [hβ_sq]; dsimp [α]
    have hrhs : Δ / (3 * (T : ℝ)) * (3 * Real.sqrt n * L * (T : ℝ) / (37 * Δ)) *
        (1 / (plConstA * (T : ℝ))) / (n : ℝ) =
        L / (37 * plConstA * Real.sqrt n * (T : ℝ)) := by
      field_simp [hT_real_pos.ne', hΔ.ne', hsqrt_pos.ne', ha_pos.ne', hn_real.ne']
      rw [Real.sq_sqrt hn_real.le]
    rw [hrhs, le_div_iff₀ (by positivity)]
    linarith [(le_div_iff₀ hdenom_pos).mp hT_le]
  have hf_init : TauCeti.finiteSumObj f 0 - optVal (TauCeti.finiteSumObj f) ≤ Δ := by
    calc
      TauCeti.finiteSumObj f 0 - optVal (TauCeti.finiteSumObj f)
          = α * (gHard T t 0 - optVal (gHard T t)) := by rw [hf_gap, hghat_gap]
      _ ≤ α * (3 * (T : ℝ)) := mul_le_mul_of_nonneg_left (gHard_zero_le hT1) hα_pos.le
      _ = Δ := by dsimp [α]; field_simp [hT_real_pos.ne']
  have hf_opt0 : optVal (TauCeti.finiteSumObj f) = 0 := by
    rw [hf_opt, hghat_opt, optVal_gHard hT1, mul_zero]
  have hd_bound : (d : ℝ) ≤ (1 / (37 * plConstA * Real.log (8 / 7))) * conditionNumber L μ *
      Real.sqrt n * Real.log (Δ / (3 * ε)) := by
    have hTn : (T : ℝ) * (n : ℝ) ≤ (1 / (37 * plConstA)) * conditionNumber L μ * Real.sqrt n := by
      calc
        (T : ℝ) * (n : ℝ) ≤ (L / (37 * plConstA * Real.sqrt n * μ)) * (n : ℝ) :=
          mul_le_mul_of_nonneg_right hT_le hn_real.le
        _ = (1 / (37 * plConstA)) * conditionNumber L μ * Real.sqrt n := by
          rw [conditionNumber_def]
          field_simp [ha_pos.ne', hsqrt_pos.ne', hμ.ne']
          rw [Real.sq_sqrt hn_real.le]
    have hlog87_pos : 0 < Real.log (8 / 7) := Real.log_pos (by norm_num)
    rw [show (d : ℝ) = ((T : ℝ) * (n : ℝ)) * (t : ℝ) by dsimp [d, m]; push_cast; ring]
    calc
      ((T : ℝ) * (n : ℝ)) * (t : ℝ)
          ≤ ((1 / (37 * plConstA)) * conditionNumber L μ * Real.sqrt n) *
              (Real.log (Δ / (3 * ε)) / Real.log (8 / 7)) :=
            mul_le_mul hTn ht_upper (Nat.cast_nonneg t) (by rw [conditionNumber_def]; positivity)
      _ = (1 / (37 * plConstA * Real.log (8 / 7))) * conditionNumber L μ *
            Real.sqrt n * Real.log (Δ / (3 * ε)) := by
          field_simp [ha_pos.ne', hlog87_pos.ne']
  have hN0_bound : (1 / (74 * plConstA)) * conditionNumber L μ * Real.sqrt n *
      Real.log (Δ / ε) ≤ (N₀ : ℝ) := by
    have hnT_gt : (1 / (74 * plConstA)) * conditionNumber L μ * Real.sqrt n <
        (n : ℝ) * (T : ℝ) := by
      calc
        (1 / (74 * plConstA)) * conditionNumber L μ * Real.sqrt n
            = (n : ℝ) * (L / (74 * plConstA * Real.sqrt n * μ)) := by
              rw [conditionNumber_def]
              field_simp [ha_pos.ne', hsqrt_pos.ne', hμ.ne']
              rw [Real.sq_sqrt hn_real.le]
        _ < (n : ℝ) * (T : ℝ) := mul_lt_mul_of_pos_left hT_gt hn_real
    have hlog_pos : 0 < Real.log (Δ / ε) := Real.log_pos (by rw [one_lt_div hε]; linarith)
    have h1 := mul_lt_mul'' hnT_gt ht_lower
      (by rw [conditionNumber_def]; positivity) (by positivity)
    have hN0_nat : n * m < 4 * N₀ := by dsimp [N₀]; omega
    have hN0_real : (n : ℝ) * (T : ℝ) * (t : ℝ) < 4 * (N₀ : ℝ) := by
      have hcast : ((n * m : ℕ) : ℝ) < ((4 * N₀ : ℕ) : ℝ) := by exact_mod_cast hN0_nat
      dsimp [m] at hcast; push_cast at hcast; linarith
    linarith
  have hdet : ∀ (x : ℕ → EuclideanSpace ℝ (Fin d)) (idx : ℕ → Fin n),
      IsIFOTrajectory f 0 x idx → ∀ r < N₀,
        ε < TauCeti.finiteSumObj f (x r) - optVal (TauCeti.finiteSumObj f) := by
    intro x idx htraj r hr
    classical
    obtain ⟨k_ev, hk_ev⟩ := ht_even
    have hm_even : Even m := ⟨T * k_ev, by change T * hardTParam δ = _; rw [hk_ev]; ring⟩
    have hm30 : 30 ≤ m := by dsimp [m]; nlinarith [hT1, ht30]
    let good := Finset.univ.filter fun i : Fin n ↦ queryCount idx r i ≤ m / 2
    have hgood_card : n ≤ 2 * good.card :=
      pigeonhole_good_blocks hm_even hm30 (by dsimp [N₀] at hr; omega)
    have hgood_ne : good.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp; rw [hemp, Finset.card_empty] at hgood_card; omega
    have hfi_gt : ∀ i ∈ good, 2 * ε < f i (x r) := by
      intro i hi
      have hqi : queryCount idx r i ≤ T * t / 2 := (Finset.mem_filter.mp hi).2
      have hsupp := ((isSupportedPrefix_large_kappa_traj hT1 htraj r i).mono hqi).smul β
      have hglb := gHard_lower_bound_repaired hT1 hδ0 hδ1 rfl hsupp
      rw [optVal_gHard hT1, sub_zero] at hglb
      have hmul := mul_lt_mul_of_pos_left hglb hα_pos
      have hlhs : α * (3 * (T : ℝ) * δ) = 2 * ε := by
        dsimp [α, δ]; field_simp [hT_real_pos.ne', hΔ.ne']
      rwa [hlhs] at hmul
    have hsum_gt : (good.card : ℝ) * (2 * ε) < ∑ i : Fin n, f i (x r) := by
      calc
        (good.card : ℝ) * (2 * ε) = ∑ _i ∈ good, 2 * ε := by simp
        _ < ∑ i ∈ good, f i (x r) := Finset.sum_lt_sum_of_nonempty hgood_ne hfi_gt
        _ ≤ ∑ i : Fin n, f i (x r) := Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.subset_univ _) fun i _ _ ↦ mul_nonneg hα_pos.le (gHard_nonneg _)
    rw [hf_opt0, sub_zero, TauCeti.finiteSumObj_def]
    have hgood_real : (n : ℝ) ≤ 2 * (good.card : ℝ) := by exact_mod_cast hgood_card
    have h1 : 1 ≤ (2 * (good.card : ℝ)) / (n : ℝ) := (one_le_div hn_real).mpr hgood_real
    have h2 : ε ≤ (n : ℝ)⁻¹ * ((good.card : ℝ) * (2 * ε)) := by
      rw [show (n : ℝ)⁻¹ * ((good.card : ℝ) * (2 * ε)) =
        ((2 * (good.card : ℝ)) / (n : ℝ)) * ε by ring]; nlinarith
    linarith [mul_lt_mul_of_pos_left hsum_gt (inv_pos.mpr hn_real)]
  refine ⟨d, f, N₀, hd_bound, hL_param ▸ hf_ms0, hf_pl0.mono hμ hmu_param, hf_init, hN0_bound,
    fun x idx htraj r hr ↦ ⟨hdet x idx htraj r hr,
      fun hsub ↦ not_le_of_gt (hdet x idx htraj r hr) (isEpsSuboptimal_iff.mp hsub).2⟩,
    fun Ω _ P _ run r hr hint ↦ lt_integral_of_forall_lt (hint.sub (integrable_const _))
      (fun ω ↦ hdet _ _ (run.isTrajectory ω) r hr)⟩

/-! ### Large-$n$ IFO lower bound -/

/-- Block indicator vector $\mathbf{u}_i \in \mathbb{R}^{2n^2}$ equal to $1$ on coordinates
$k \in \{2ni, \dots, 2ni + 2n - 1\}$ and $0$ elsewhere. -/
noncomputable def uVec (n : ℕ) (i : Fin n) : EuclideanSpace ℝ (Fin (2 * n * n)) :=
  WithLp.toLp 2 fun k ↦ if k.val / (2 * n) = i.val then 1 else 0

@[simp]
theorem uVec_apply (n : ℕ) (i : Fin n) (k : Fin (2 * n * n)) :
    uVec n i k = if k.val / (2 * n) = i.val then 1 else 0 := by rfl

private theorem hasGradientAt_half_norm_sq_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (L : ℝ) (x₀ x : E) :
    HasGradientAt (fun y : E ↦ L / 2 * ‖y - x₀‖ ^ 2) (L • (x - x₀)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h0 : HasFDerivAt (fun y : E ↦ ‖y - x₀‖ ^ 2) (innerSL ℝ ((2 : ℝ) • (x - x₀))) x :=
    hasGradientAt_iff_hasFDerivAt.mp (TauCeti.hasGradientAt_norm_sq_sub x₀ x)
  refine (h0.const_mul (L / 2)).congr_fderiv ?_
  ext v; change L / 2 * ⟪(2 : ℝ) • (x - x₀), v⟫ = ⟪L • (x - x₀), v⟫
  rw [real_inner_smul_left, real_inner_smul_left]; ring

private theorem hasGradientAt_large_n_comp {n : ℕ} (c L : ℝ) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin (2 * n * n))) :
    HasGradientAt (fun y ↦ c * ⟪uVec n i, y⟫ + L / 2 * ‖y‖ ^ 2)
      (c • uVec n i + L • x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hlin : HasFDerivAt (fun y ↦ c * ⟪uVec n i, y⟫) (innerSL ℝ (c • uVec n i)) x := by
    refine ((innerSL ℝ (uVec n i)).hasFDerivAt.const_mul c).congr_fderiv ?_
    ext v; change c * ⟪uVec n i, v⟫ = ⟪c • uVec n i, v⟫; rw [real_inner_smul_left]
  have hquad : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (2 * n * n)) ↦ L / 2 * ‖y - 0‖ ^ 2)
      (innerSL ℝ (L • (x - 0))) x :=
    hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_half_norm_sq_sub L 0 x)
  simp only [sub_zero] at hquad
  refine (hlin.add hquad).congr_fderiv ?_; ext v; simp

private theorem mem_span_uVec_of_ifoTrajectory {n : ℕ} {c L : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin (2 * n * n))} {idx : ℕ → Fin n}
    (htraj : IsIFOTrajectory
      (fun i y ↦ c * ⟪uVec n i, y⟫ + L / 2 * ‖y‖ ^ 2) 0 x idx) (r : ℕ) :
    x r ∈ Submodule.span ℝ {v | ∃ s < r, v = uVec n (idx s)} := by
  obtain ⟨hx0, hstep⟩ := isIFOTrajectory_def _ 0 x idx ▸ htraj
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · rw [hx0]; exact Submodule.zero_mem _
    · refine Submodule.span_le.mpr ?_ (hstep r hr)
      rintro v (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
      · refine Submodule.span_mono ?_ (ih s hs)
        rintro w ⟨u, hu, rfl⟩; exact ⟨u, lt_trans hu hs, rfl⟩
      · rw [(hasGradientAt_large_n_comp c L (idx s) (x s)).gradient]
        refine Submodule.add_mem _ (Submodule.smul_mem _ c (Submodule.subset_span ⟨s, hs, rfl⟩))
          (Submodule.smul_mem _ L (Submodule.span_mono ?_ (ih s hs)))
        rintro w ⟨u, hu, rfl⟩; exact ⟨u, lt_trans hu hs, rfl⟩

/-- For any $n \ge 1$, $\mu, \Delta > 0$ with $\mu \le L$, and $\epsilon < \Delta / 2$, there
exists an $L$-mean-squared smooth family $\{f_i : \mathbb{R}^d \to \mathbb{R}\}_{i=1}^n$ in
dimension $d = 2n^2$ whose average $f$ is $\mu$-PL with $f(\mathbf{0}) - f^* = \Delta$, such that
every deterministic or randomized IFO algorithm starting at $\mathbf{0}$ incurs strict
suboptimality $> \epsilon$ for all rounds $r \le \lfloor n / 2 \rfloor$ (so reaching
$\epsilon$-suboptimality requires at least $\lfloor n / 2 \rfloor + 1 > n / 2$ IFO calls). -/
theorem thm_ifo_large_n.{u} {n : ℕ} (hn : 1 ≤ n) {L μ Δ ε : ℝ}
    (hμ : 0 < μ) (hL : μ ≤ L) (hΔ : 0 < Δ) (hεΔ : ε < Δ / 2) :
    ∃ (d : ℕ) (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ),
      d = 2 * n ^ 2 ∧
      IsMeanSquaredSmooth L f ∧
      IsPL μ (TauCeti.finiteSumObj f) ∧
      TauCeti.finiteSumObj f 0 - optVal (TauCeti.finiteSumObj f) = Δ ∧
      (∀ (x : ℕ → EuclideanSpace ℝ (Fin d)) (idx : ℕ → Fin n),
        IsIFOTrajectory f 0 x idx → ∀ r ≤ n / 2,
          ε < TauCeti.finiteSumObj f (x r) - optVal (TauCeti.finiteSumObj f) ∧
          ¬ IsEpsSuboptimal ε (TauCeti.finiteSumObj f) (x r)) ∧
      (∀ (x : ℕ → EuclideanSpace ℝ (Fin d)) (idx : ℕ → Fin n) (T : ℕ),
        IsIFOTrajectory f 0 x idx → IsEpsSuboptimal ε (TauCeti.finiteSumObj f) (x T) →
          n / 2 + 1 ≤ T ∧ (n : ℝ) / 2 < (T : ℝ)) ∧
      (∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (run : RandomizedIFORun Ω f 0) (r : ℕ),
        r ≤ n / 2 → Integrable (fun ω ↦ TauCeti.finiteSumObj f (run.x r ω)) P →
          ε < ∫ ω, (TauCeti.finiteSumObj f (run.x r ω) - optVal (TauCeti.finiteSumObj f)) ∂P) := by
  have hL_pos : 0 < L := lt_of_lt_of_le hμ hL
  have hn_real : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let d : ℕ := 2 * n * n
  let c : ℝ := Real.sqrt (L * Δ)
  have hc_sq : c ^ 2 = L * Δ := Real.sq_sqrt (by positivity)
  let f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun i x ↦ c * ⟪uVec n i, x⟫ + L / 2 * ‖x‖ ^ 2
  have hf_smooth : ∀ i : Fin n, IsSmooth L (f i) := fun i ↦
    (isSmooth_of_hasGradientAt hL_pos.le (hasGradientAt_large_n_comp c L i) fun x y ↦ by
      rw [show (c • uVec n i + L • x) - (c • uVec n i + L • y) = L • (x - y) by module,
        norm_smul, Real.norm_of_nonneg hL_pos.le]).1
  let xStar : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun _ ↦ -(c / (L * (n : ℝ)))
  have hsum_inner : ∀ x : EuclideanSpace ℝ (Fin d),
      ∑ i : Fin n, ⟪uVec n i, x⟫ = ∑ k : Fin d, x k := fun x ↦ by
    simp_rw [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    let ik : Fin n := ⟨k.val / (2 * n), div_lt_of_lt_mul (by omega) k.isLt⟩
    rw [Finset.sum_eq_single ik]
    · simp [ik]
    · intro i _ hne
      simp [uVec_apply, show k.val / (2 * n) ≠ i.val from fun h ↦ hne (Fin.ext h.symm)]
    · intro hik; exact absurd (Finset.mem_univ ik) hik
  have hF_eq : ∀ x : EuclideanSpace ℝ (Fin d),
      TauCeti.finiteSumObj f x = -Δ + L / 2 * ‖x - xStar‖ ^ 2 := fun x ↦ by
    rw [TauCeti.finiteSumObj_def]
    have hsum_f : ∑ i : Fin n, f i x = c * (∑ k : Fin d, x k) + (n : ℝ) * (L / 2 * ‖x‖ ^ 2) := by
      simp only [f, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_inner, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hnx : ‖x‖ ^ 2 = ∑ k : Fin d, (x k) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]; simp [Real.norm_eq_abs]
    have hnd : ‖x - xStar‖ ^ 2 = ∑ k : Fin d, (x k + c / (L * (n : ℝ))) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change ‖x k - (-(c / (L * (n : ℝ))))‖ ^ 2 = _
      rw [sub_neg_eq_add, Real.norm_eq_abs, sq_abs]
    have hexp : ∑ k : Fin d, (x k + c / (L * (n : ℝ))) ^ 2 =
        (∑ k : Fin d, (x k) ^ 2) + 2 * (c / (L * (n : ℝ))) * (∑ k : Fin d, x k) +
          (2 * (n : ℝ) ^ 2) * (c / (L * (n : ℝ))) ^ 2 := by
      simp_rw [show ∀ k : Fin d, (x k + c / (L * (n : ℝ))) ^ 2 =
        (x k) ^ 2 + 2 * (c / (L * (n : ℝ))) * x k + (c / (L * (n : ℝ))) ^ 2 from fun _ ↦ by ring,
        Finset.sum_add_distrib, ← Finset.mul_sum]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, d]
      push_cast; ring
    rw [hsum_f, hnx, hnd, hexp]
    field_simp [hn_real.ne', hL_pos.ne']
    rw [hc_sq]; ring
  have hopt : optVal (TauCeti.finiteSumObj f) = -Δ := by
    rw [optVal_eq_of_isMin (xStar := xStar) fun x ↦ by
      rw [hF_eq xStar, hF_eq x, sub_self, norm_zero]; nlinarith [sq_nonneg ‖x - xStar‖],
      hF_eq xStar, sub_self, norm_zero]; ring
  have hf_gap : TauCeti.finiteSumObj f 0 - optVal (TauCeti.finiteSumObj f) = Δ := by
    rw [show TauCeti.finiteSumObj f 0 = 0 by rw [TauCeti.finiteSumObj_def]; simp [f], hopt]; ring
  have hF_grad : ∀ x : EuclideanSpace ℝ (Fin d),
      HasGradientAt (TauCeti.finiteSumObj f) (L • (x - xStar)) x := fun x ↦ by
    rw [funext hF_eq, hasGradientAt_iff_hasFDerivAt]
    have h1 := hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_half_norm_sq_sub L xStar x)
    exact ((hasFDerivAt_const (-Δ) x).add h1).congr_fderiv (zero_add _)
  have hf_plL : IsPL L (TauCeti.finiteSumObj f) := by
    refine IsPL.mk hL_pos (isLowerBounded_of_forall_le (c := -Δ) fun x ↦ by
        rw [hF_eq x]; nlinarith [sq_nonneg ‖x - xStar‖])
      (fun x ↦ (hF_grad x).differentiableAt) fun x ↦ ?_
    rw [hopt, hF_eq x, (hF_grad x).gradient, norm_smul, Real.norm_of_nonneg hL_pos.le, mul_pow]
    exact le_of_eq (by field_simp [hL_pos.ne']; ring)
  have hdet : ∀ (x : ℕ → EuclideanSpace ℝ (Fin d)) (idx : ℕ → Fin n),
      IsIFOTrajectory f 0 x idx → ∀ r ≤ n / 2,
        ε < TauCeti.finiteSumObj f (x r) - optVal (TauCeti.finiteSumObj f) := by
    intro x idx htraj r hr
    classical
    let active : Finset (Fin n) := (Finset.range r).image idx
    set inactive : Finset (Fin n) := Finset.univ.filter fun i ↦ i ∉ active
    have hinact_card : n ≤ 2 * inactive.card := by
      have hact_le : active.card ≤ r := Finset.card_image_le.trans (by simp)
      have hpart : active.card + inactive.card = n := by
        have hp := card_filter_add_not (Finset.univ : Finset (Fin n)) (fun i ↦ i ∈ active)
        rw [Finset.filter_univ_mem, Finset.card_univ, Fintype.card_fin] at hp
        exact hp
      omega
    have hzero_coord : ∀ i ∈ inactive, ∀ j : Fin (2 * n),
        x r ⟨i.val * (2 * n) + j.val, block_index_lt i j⟩ = 0 := by
      intro i hi j
      let k : Fin d := ⟨i.val * (2 * n) + j.val, block_index_lt i j⟩
      have hk_div : k.val / (2 * n) = i.val := by
        dsimp [k]; rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt j.isLt, add_zero]
      refine Submodule.span_induction (p := fun v _ ↦ v k = 0) ?_ (by simp)
        (fun u w _ _ hu hw ↦ by simp [hu, hw]) (fun α_s u _ hu ↦ by simp [hu])
        (mem_span_uVec_of_ifoTrajectory htraj r)
      rintro v ⟨s, hs, rfl⟩
      have hs_mem : idx s ∈ active := Finset.mem_image.mpr ⟨s, Finset.mem_range.mpr hs, rfl⟩
      have hne : k.val / (2 * n) ≠ (idx s).val := by
        rw [hk_div]; exact fun hv ↦ (Finset.mem_filter.mp hi).2 (Fin.ext hv ▸ hs_mem)
      simp [uVec_apply, hne]
    let emb : Fin n × Fin (2 * n) ↪ Fin d :=
      { toFun := fun p ↦ ⟨p.1.val * (2 * n) + p.2.val, block_index_lt p.1 p.2⟩
        inj' := fun p₁ p₂ hp ↦ by
          have hval : p₁.1.val * (2 * n) + p₁.2.val = p₂.1.val * (2 * n) + p₂.2.val :=
            congr_arg Fin.val hp
          have hm : 0 < 2 * n := by omega
          have hd1 : (p₁.1.val * (2 * n) + p₁.2.val) / (2 * n) = p₁.1.val := by
            rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt p₁.2.isLt, add_zero]
          have hd2 : (p₂.1.val * (2 * n) + p₂.2.val) / (2 * n) = p₂.1.val := by
            rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt p₂.2.isLt, add_zero]
          have hi_eq : p₁.1.val = p₂.1.val := by rw [← hd1, hval, hd2]
          rw [hi_eq] at hval
          exact Prod.ext (Fin.ext hi_eq) (Fin.ext (Nat.add_left_cancel hval)) }
    have hnorm_lb : Δ / L ≤ ‖x r - xStar‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      let S_idx := (inactive ×ˢ (Finset.univ : Finset (Fin (2 * n)))).map emb
      have hsub_sum : ∑ k ∈ S_idx, ‖(x r - xStar) k‖ ^ 2 ≤ ∑ k : Fin d, ‖(x r - xStar) k‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
      have heval_S : ∑ k ∈ S_idx, ‖(x r - xStar) k‖ ^ 2 =
          ((2 * (inactive.card : ℝ)) / (n : ℝ)) * (Δ / L) := by
        rw [Finset.sum_map, Finset.sum_product]
        have hterm : ∀ i ∈ inactive, ∑ j : Fin (2 * n), ‖(x r - xStar) (emb (i, j))‖ ^ 2 =
            (2 * (n : ℝ)) * (c / (L * (n : ℝ))) ^ 2 := fun i hi ↦ by
          have hj_eq : ∀ j : Fin (2 * n), ‖(x r - xStar) (emb (i, j))‖ ^ 2 =
              (c / (L * (n : ℝ))) ^ 2 := fun j ↦ by
            change ‖x r ⟨i.val * (2 * n) + j.val, block_index_lt i j⟩ -
              (-(c / (L * (n : ℝ))))‖ ^ 2 = _
            rw [hzero_coord i hi j, zero_sub, neg_neg, Real.norm_eq_abs, sq_abs]
          simp_rw [hj_eq]; simp [Finset.sum_const]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
        field_simp [hn_real.ne', hL_pos.ne']
        rw [hc_sq]; ring
      have hinact_real : (n : ℝ) ≤ 2 * (inactive.card : ℝ) := by exact_mod_cast hinact_card
      have h1 : 1 ≤ (2 * (inactive.card : ℝ)) / (n : ℝ) := (one_le_div hn_real).mpr hinact_real
      nlinarith [div_pos hΔ hL_pos]
    rw [hF_eq (x r), hopt]
    have hmul := mul_le_mul_of_nonneg_left hnorm_lb (by positivity : 0 ≤ L / 2)
    have hcancel : L / 2 * (Δ / L) = Δ / 2 := by field_simp [hL_pos.ne']
    linarith
  refine ⟨d, f, by dsimp [d]; ring, isMeanSquaredSmooth_of_forall_isSmooth hL_pos.le hf_smooth,
    hf_plL.mono hμ hL, hf_gap,
    fun x idx htraj r hr ↦ ⟨hdet x idx htraj r hr,
      fun hsub ↦ not_le_of_gt (hdet x idx htraj r hr) (isEpsSuboptimal_iff.mp hsub).2⟩,
    fun x idx T htraj hsub ↦ ?_,
    fun Ω _ P _ run r hr hint ↦ lt_integral_of_forall_lt (hint.sub (integrable_const _))
      (fun ω ↦ hdet _ _ (run.isTrajectory ω) r hr)⟩
  have hnot : ¬ (T ≤ n / 2) :=
    fun hle ↦ not_le_of_gt (hdet x idx htraj T hle) (isEpsSuboptimal_iff.mp hsub).2
  have hnat_gt : n < 2 * T := by omega
  have hreal_gt : (n : ℝ) < 2 * (T : ℝ) := by exact_mod_cast hnat_gt
  exact ⟨by omega, by linarith⟩

/-! ### Complete-graph mixing matrix and sequential simulation of DFO executions -/

/-- Complete-graph mixing matrix $\mathbf{W}_{n,\gamma} \in \mathbb{R}^{n \times n}$, equal to
$\mathbf{I}_n$ for $n \le 1$ and
$(1 - \gamma)\mathbf{I}_n + \frac{\gamma}{n}\mathbf{1}\mathbf{1}^\top$ for $n \ge 2$. -/
noncomputable def completeGraphMixing (n : ℕ) (γ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  if n ≤ 1 then 1 else (1 - γ) • 1 + (γ / (n : ℝ)) • Matrix.of fun _ _ ↦ 1

theorem completeGraphMixing_def (n : ℕ) (γ : ℝ) :
    completeGraphMixing n γ =
      if n ≤ 1 then 1 else (1 - γ) • 1 + (γ / (n : ℝ)) • Matrix.of fun _ _ ↦ 1 := by rfl

private theorem sq_sum_le_nat_mul_sum_sq_fin {n : ℕ} (x : Fin n → ℝ) :
    (∑ i : Fin n, x i) ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, (x i) ^ 2 := by
  have hnn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, (x i - x j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hexp : ∑ i : Fin n, ∑ j : Fin n, (x i - x j) ^ 2 =
      2 * ((n : ℝ) * ∑ i : Fin n, (x i) ^ 2 - (∑ i : Fin n, x i) ^ 2) := by
    have h1 : ∀ i : Fin n, ∑ j : Fin n, (x i - x j) ^ 2 =
        (n : ℝ) * (x i) ^ 2 - 2 * x i * (∑ j : Fin n, x j) + ∑ j : Fin n, (x j) ^ 2 := fun i ↦ by
      rw [show (∑ j : Fin n, (x i - x j) ^ 2) =
        ∑ j : Fin n, ((x i) ^ 2 - 2 * x i * x j + (x j) ^ 2) from
          Finset.sum_congr rfl fun _ _ ↦ by ring,
        Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp [Finset.sum_const]
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc,
      ← Finset.mul_sum]
    ring
  linarith

private theorem isHermitian_completeGraphMixing (n : ℕ) (γ : ℝ) :
    (completeGraphMixing n γ).IsHermitian := by
  rw [Matrix.IsHermitian]; ext i j; rw [completeGraphMixing_def]
  split_ifs <;> simp [Matrix.one_apply, eq_comm]

private theorem mulVec_completeGraphMixing_of_two_le {n : ℕ} (hn : 2 ≤ n) (γ : ℝ)
    (x : Fin n → ℝ) (i : Fin n) :
    ((completeGraphMixing n γ).mulVec x) i =
      (1 - γ) * x i + (γ / (n : ℝ)) * ∑ j : Fin n, x j := by
  have hnot1 : ¬ (n ≤ 1) := by omega
  rw [completeGraphMixing_def]
  simp only [hnot1, ↓reduceIte, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  congr 2; simp [Matrix.mulVec, dotProduct]

private theorem secondEigenvalue_completeGraphMixing_of_two_le {n : ℕ} (hn : 2 ≤ n)
    {γ : ℝ} (hγ : γ ∈ Set.Ioc 0 1) (hH : (completeGraphMixing n γ).IsHermitian) :
    secondEigenvalue (completeGraphMixing n γ) hH = 1 - γ := by
  have hn_real : (0 : ℝ) < n := by positivity
  obtain ⟨hγ0, _⟩ := hγ
  let b := hH.eigenvectorBasis
  let ev := hH.eigenvalues
  let s : Fin n → ℝ := fun j ↦ ∑ k : Fin n, (b j).ofLp k
  have heig_eq : ∀ j i : Fin n, (ev j - (1 - γ)) * (b j).ofLp i = (γ / (n : ℝ)) * s j := by
    intro j i
    have hm := congr_fun (hH.mulVec_eigenvectorBasis j) i
    rw [mulVec_completeGraphMixing_of_two_le hn γ (b j).ofLp i, Pi.smul_apply, smul_eq_mul] at hm
    dsimp [s, ev] at hm ⊢; linarith
  have hev_of_s_zero : ∀ j : Fin n, s j = 0 → ev j = 1 - γ := fun j hs0 ↦ by
    by_contra hne
    have hzero_vec : b j = 0 := by
      ext i; have hi := heig_eq j i; rw [hs0, mul_zero] at hi
      exact (mul_eq_zero.mp hi).resolve_left (sub_ne_zero.mpr hne)
    have hnorm := b.orthonormal.1 j; rw [hzero_vec, norm_zero] at hnorm; norm_num at hnorm
  have hev_of_s_ne : ∀ j : Fin n, s j ≠ 0 →
      ev j = 1 ∧ ∀ i : Fin n, (b j).ofLp i = s j / (n : ℝ) := fun j hs_ne ↦ by
    have hsum := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦ heig_eq j i
    rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hsum
    have hsum' : (ev j - (1 - γ)) * s j = γ * s j := by
      rw [hsum]; field_simp [hn_real.ne']
    have hev1 : ev j = 1 := by linarith [mul_right_cancel₀ hs_ne hsum']
    refine ⟨hev1, fun i ↦ ?_⟩
    have hi := heig_eq j i; rw [hev1, show (1 : ℝ) - (1 - γ) = γ by ring] at hi
    exact mul_left_cancel₀ hγ0.ne' (by rw [hi]; ring)
  have hs_unique : ∀ j₁ j₂ : Fin n, s j₁ ≠ 0 → s j₂ ≠ 0 → j₁ = j₂ := fun j₁ j₂ hs1 hs2 ↦ by
    by_contra hne
    have horth : ⟪b j₁, b j₂⟫ = 0 := b.orthonormal.2 hne
    rw [PiLp.inner_apply] at horth
    simp only [RCLike.inner_apply, conj_trivial, (hev_of_s_ne j₁ hs1).2,
      (hev_of_s_ne j₂ hs2).2, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at horth
    have hprod_ne : (n : ℝ) * (s j₂ / (n : ℝ) * (s j₁ / (n : ℝ))) ≠ 0 := by
      rw [show (n : ℝ) * (s j₂ / (n : ℝ) * (s j₁ / (n : ℝ))) = (s j₁ * s j₂) / (n : ℝ) by
        field_simp [hn_real.ne']]
      exact div_ne_zero (mul_ne_zero hs1 hs2) hn_real.ne'
    exact hprod_ne horth
  have hex_s_ne : ∃ j₀ : Fin n, s j₀ ≠ 0 := by
    by_contra hall; push Not at hall
    let onesE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun _ ↦ 1
    have hrepr := b.sum_repr' onesE
    have h0 : ∀ j : Fin n, ⟪b j, onesE⟫ = 0 := fun j ↦ by
      rw [PiLp.inner_apply]; simpa [onesE, s] using hall j
    simp only [h0, zero_smul, Finset.sum_const_zero] at hrepr
    have h10 := congr_arg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨0, by omega⟩) hrepr
    change (0 : ℝ) = 1 at h10; norm_num at h10
  obtain ⟨j₀, hs_j0⟩ := hex_s_ne
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  let k₀ : Fin (Fintype.card (Fin n)) := e.symm j₀
  have hk0_val : hH.eigenvalues₀ k₀ = 1 := by
    rw [← hH.eigenvalues_apply_equivOfCardEq k₀, e.apply_symm_apply]
    exact (hev_of_s_ne j₀ hs_j0).1
  have hk_other : ∀ k : Fin (Fintype.card (Fin n)), k ≠ k₀ → hH.eigenvalues₀ k = 1 - γ := by
    intro k hk_ne; rw [← hH.eigenvalues_apply_equivOfCardEq k]
    have he_ne : e k ≠ j₀ := fun heq ↦ hk_ne (by dsimp [k₀]; rw [← heq, e.symm_apply_apply])
    exact hev_of_s_zero (e k) (by_contra fun hs_ek ↦ he_ne (hs_unique (e k) j₀ hs_ek hs_j0))
  have hk0_eq_zero : k₀ = ⟨0, by simp; omega⟩ := by
    by_contra hne0
    have h0_val := hk_other ⟨0, by simp; omega⟩ (Ne.symm hne0)
    have hle : (⟨0, by simp; omega⟩ : Fin (Fintype.card (Fin n))) ≤ k₀ :=
      Fin.le_def.mpr (Nat.zero_le k₀.val)
    linarith [hH.eigenvalues₀_antitone hle]
  rw [secondEigenvalue_of_one_lt hn]
  exact hk_other ⟨1, by simp; omega⟩ (by rw [hk0_eq_zero]; intro h; simpa using congr_arg Fin.val h)

/-- For any $n \ge 1$ and $\gamma \in (0, 1]$, `completeGraphMixing n γ` is a valid mixing matrix
over the complete network $\top : \mathrm{SimpleGraph}(\mathrm{Fin}\, n)$ with spectral gap at
least $\gamma$. -/
theorem isMixingMatrix_completeGraph {n : ℕ} (hn : 1 ≤ n) {γ : ℝ} (hγ : γ ∈ Set.Ioc 0 1) :
    IsMixingMatrix (⊤ : SimpleGraph (Fin n)) γ (completeGraphMixing n γ) := by
  have hH := isHermitian_completeGraphMixing n γ
  by_cases hn1 : n ≤ 1
  · obtain rfl : n = 1 := by omega
    have hW1 : completeGraphMixing 1 γ = 1 := by simp [completeGraphMixing_def]
    refine
      { isHermitian := hH
        mulVec_ones := by rw [hW1, Matrix.one_mulVec]
        posSemidef := Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hH, fun x ↦ by
          rw [hW1, Matrix.one_mulVec]
          simp only [dotProduct, star_trivial, Fin.sum_univ_one]
          exact mul_self_nonneg (x 0)⟩
        one_sub_posSemidef := Matrix.posSemidef_iff_dotProduct_mulVec.mpr
          ⟨Matrix.isHermitian_one.sub hH, fun x ↦ by rw [hW1, sub_self]; simp⟩
        entry_pos_iff := fun i j ↦ by
          obtain rfl : i = j := Subsingleton.elim i j; rw [hW1]; simp
        entry_eq_zero_of_not := fun i j hnot ↦ absurd (Or.inr (Subsingleton.elim i j)) hnot
        gamma_mem := hγ
        gap_ge := by rw [spectralGap_def, secondEigenvalue_def]; simp [hγ.2] }
  · have hn2 : 2 ≤ n := by omega
    have hn_real : (0 : ℝ) < n := by positivity
    refine
      { isHermitian := hH
        mulVec_ones := by
          ext i; rw [mulVec_completeGraphMixing_of_two_le hn2 γ _ i]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
          field_simp [hn_real.ne']; ring
        posSemidef := Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hH, fun x ↦ by
          have hdot : dotProduct (star x) ((completeGraphMixing n γ).mulVec x) =
              (1 - γ) * (∑ i : Fin n, (x i) ^ 2) + (γ / (n : ℝ)) * (∑ i : Fin n, x i) ^ 2 := by
            simp only [dotProduct, star_trivial, mulVec_completeGraphMixing_of_two_le hn2]
            simp_rw [show ∀ i : Fin n, x i * ((1 - γ) * x i + γ / (n : ℝ) * ∑ j : Fin n, x j) =
              (1 - γ) * (x i) ^ 2 + (γ / (n : ℝ) * ∑ j : Fin n, x j) * x i from fun _ ↦ by ring,
              Finset.sum_add_distrib, ← Finset.mul_sum]; ring
          rw [hdot]
          have : 0 ≤ 1 - γ := sub_nonneg.mpr hγ.2
          have : 0 ≤ ∑ i : Fin n, (x i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
          have hγ0 := hγ.1
          positivity⟩
        one_sub_posSemidef := Matrix.posSemidef_iff_dotProduct_mulVec.mpr
          ⟨Matrix.isHermitian_one.sub hH, fun x ↦ by
            have hdot : dotProduct (star x) ((1 - completeGraphMixing n γ).mulVec x) =
                (γ / (n : ℝ)) *
                  ((n : ℝ) * (∑ i : Fin n, (x i) ^ 2) - (∑ i : Fin n, x i) ^ 2) := by
              simp only [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct, star_trivial,
                Pi.sub_apply, mulVec_completeGraphMixing_of_two_le hn2]
              simp_rw [show ∀ i : Fin n,
                x i * (x i - ((1 - γ) * x i + γ / (n : ℝ) * ∑ j : Fin n, x j)) =
                γ * (x i) ^ 2 - (γ / (n : ℝ) * ∑ j : Fin n, x j) * x i from fun _ ↦ by ring,
                Finset.sum_sub_distrib, ← Finset.mul_sum]
              field_simp [hn_real.ne']
            rw [hdot]
            have hγ0 := hγ.1
            exact mul_nonneg (by positivity) (sub_nonneg.mpr (sq_sum_le_nat_mul_sum_sq_fin x))⟩
        entry_pos_iff := fun i j ↦ by
          have hadj : (⊤ : SimpleGraph (Fin n)).Adj i j ∨ i = j :=
            if hij : i = j then Or.inr hij else Or.inl hij
          simp only [hadj, iff_true, completeGraphMixing_def, hn1, ↓reduceIte]
          have hγ0 := hγ.1
          by_cases hij : i = j
          · subst hij; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
              Matrix.of_apply, smul_eq_mul, mul_one]; linarith [div_pos hγ0 hn_real, hγ.2]
          · simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hij,
              Matrix.of_apply, smul_eq_mul, mul_zero, mul_one, zero_add]
            exact div_pos hγ0 hn_real
        entry_eq_zero_of_not := fun i j hnot ↦
          absurd (if hij : i = j then Or.inr hij else Or.inl hij) hnot
        gamma_mem := hγ
        gap_ge := by
          rw [spectralGap_def, secondEigenvalue_completeGraphMixing_of_two_le hn2 hγ hH]; linarith }

/-- When $n \ge 2$ and $\gamma \in (0, 1]$, `completeGraphMixing n γ` has exact spectral gap
$\gamma(\mathbf{W}) = \gamma$. -/
theorem spectralGap_completeGraphMixing {n : ℕ} (hn : 2 ≤ n) {γ : ℝ} (hγ : γ ∈ Set.Ioc 0 1) :
    spectralGap (completeGraphMixing n γ)
      (isMixingMatrix_completeGraph (by omega) hγ).isHermitian = γ := by
  rw [spectralGap_def, secondEigenvalue_completeGraphMixing_of_two_le hn hγ]; ring

private noncomputable def stepQueries {n d : ℕ} (s : DFOStep n d) :
    List (Fin n × EuclideanSpace ℝ (Fin d)) :=
  match s with
  | DFOStep.comp queries =>
      (List.finRange n).flatMap fun i ↦ (queries i).toList.map fun q ↦ (i, q)
  | DFOStep.comm => []

private theorem length_stepQueries {n d : ℕ} (s : DFOStep n d) :
    (stepQueries s).length =
      match s with | DFOStep.comp queries => ∑ i : Fin n, (queries i).card | DFOStep.comm => 0 := by
  cases s with
  | comm => rfl
  | comp queries =>
    simp only [stepQueries, List.length_flatMap, List.length_map, Finset.length_toList]
    rw [Fin.sum_univ_def]

private theorem mem_stepQueries_comp {n d : ℕ}
    (queries : Fin n → Finset (EuclideanSpace ℝ (Fin d)))
    (p : Fin n × EuclideanSpace ℝ (Fin d)) :
    p ∈ stepQueries (DFOStep.comp queries) ↔ p.2 ∈ queries p.1 := by
  rcases p with ⟨i, q⟩; simp [stepQueries, List.mem_flatMap, List.mem_finRange]

private noncomputable def stepsQueries {n d : ℕ} (steps : List (DFOStep n d)) :
    List (Fin n × EuclideanSpace ℝ (Fin d)) :=
  steps.flatMap stepQueries

private theorem length_stepsQueries {n d : ℕ} (steps : List (DFOStep n d)) :
    (stepsQueries steps).length = dfoLFOCalls steps := by
  induction steps with
  | nil => simp [stepsQueries]
  | cons s rest ih =>
    rw [stepsQueries, List.flatMap_cons, List.length_append, length_stepQueries]
    cases s with
    | comm => rw [zero_add, dfoLFOCalls_cons_comm, ← ih]; rfl
    | comp q => rw [dfoLFOCalls_cons_comp, ← ih]; rfl

private theorem mem_stepsQueries_iff {n d : ℕ} (steps : List (DFOStep n d))
    (p : Fin n × EuclideanSpace ℝ (Fin d)) :
    p ∈ stepsQueries steps ↔
      ∃ queries : Fin n → Finset (EuclideanSpace ℝ (Fin d)),
        DFOStep.comp queries ∈ steps ∧ p.2 ∈ queries p.1 := by
  simp only [stepsQueries, List.mem_flatMap]
  refine ⟨?_, fun ⟨queries, hs, hq⟩ ↦
    ⟨DFOStep.comp queries, hs, (mem_stepQueries_comp queries p).mpr hq⟩⟩
  rintro ⟨s, hs, hp⟩
  cases s with
  | comm => simp [stepQueries] at hp
  | comp queries => exact ⟨queries, hs, (mem_stepQueries_comp queries p).mp hp⟩

private noncomputable def gradTraceSpan {n d : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (tr : List (Fin n × EuclideanSpace ℝ (Fin d))) : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
  Submodule.span ℝ {v | ∃ p ∈ tr, v = gradient (f p.1) p.2}

private theorem gradTraceSpan_mono {n d : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    {tr₁ tr₂ : List (Fin n × EuclideanSpace ℝ (Fin d))} (hsub : ∀ p ∈ tr₁, p ∈ tr₂) :
    gradTraceSpan f tr₁ ≤ gradTraceSpan f tr₂ :=
  Submodule.span_mono fun _ ⟨p, hp, hv⟩ ↦ ⟨p, hsub p hp, hv⟩

private def ValidQueryTrace {n d : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (tr : List (Fin n × EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ (k : ℕ) (hk : k < tr.length), (tr[k]).2 ∈ gradTraceSpan f (tr.take k)

private theorem validQueryTrace_append {n d : ℕ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {tr₁ tr₂ : List (Fin n × EuclideanSpace ℝ (Fin d))} (h₁ : ValidQueryTrace f tr₁)
    (h₂ : ∀ p ∈ tr₂, p.2 ∈ gradTraceSpan f tr₁) : ValidQueryTrace f (tr₁ ++ tr₂) := by
  intro k hk
  by_cases hlt : k < tr₁.length
  · rw [List.getElem_append_left hlt, List.take_append_of_le_length hlt.le]; exact h₁ k hlt
  · have hge : tr₁.length ≤ k := Nat.le_of_not_lt hlt
    rw [List.getElem_append_right hge]
    have hp_mem : tr₂[k - tr₁.length]'(by rw [List.length_append] at hk; omega) ∈ tr₂ :=
      List.getElem_mem _
    refine gradTraceSpan_mono f (fun p hp ↦ ?_) (h₂ _ hp_mem)
    rw [List.take_append, List.take_of_length_le hge]; exact List.mem_append_left _ hp

private theorem dfoExecution_trace_invariant {n d : ℕ} {G : SimpleGraph (Fin n)}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (exec : DFOExecution G f 0) :
    ∀ (r : ℕ) (hr : r ≤ exec.steps.length),
      ValidQueryTrace f (stepsQueries (exec.steps.take r)) ∧
        ∀ i : Fin n, exec.mem ⟨r, Nat.lt_succ_of_le hr⟩ i ≤
          gradTraceSpan f (stepsQueries (exec.steps.take r)) := by
  have hvalid := validDFOMemory_def G f exec.steps exec.mem ▸ exec.valid
  intro r; induction r with
  | zero =>
    intro _
    simp only [List.take_zero, stepsQueries, List.flatMap_nil]
    refine ⟨fun k hk ↦ absurd hk (by simp), fun i ↦ ?_⟩
    exact (by simpa using exec.init_mem i : exec.mem 0 i ≤ ⊥).trans (by simp [gradTraceSpan])
  | succ r ih =>
    intro hr_lt
    obtain ⟨htr_r, hmem_r⟩ := ih (Nat.le_of_lt hr_lt)
    have htake : exec.steps.take (r + 1) = exec.steps.take r ++ [exec.steps[r]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hr_lt]; rfl
    have hsq : stepsQueries (exec.steps.take (r + 1)) =
        stepsQueries (exec.steps.take r) ++ stepQueries exec.steps[r] := by
      rw [stepsQueries, stepsQueries, htake, List.flatMap_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil]
    rw [hsq]
    have hval := hvalid r hr_lt
    cases hs : exec.steps[r] with
    | comm =>
      rw [hs] at hval; simp only [stepQueries, List.append_nil]
      refine ⟨htr_r, fun i ↦ (hval i).trans (Submodule.span_le.mpr ?_)⟩
      rintro v hv; simp only [Set.mem_iUnion, SetLike.mem_coe] at hv
      obtain ⟨j, _, hj⟩ := hv; exact hmem_r j hj
    | comp queries =>
      rw [hs] at hval
      have hnew : ∀ p ∈ stepQueries (DFOStep.comp queries),
          p.2 ∈ gradTraceSpan f (stepsQueries (exec.steps.take r)) :=
        fun p hp ↦ hmem_r p.1 ((hval p.1).1 p.2 ((mem_stepQueries_comp queries p).mp hp))
      refine ⟨validQueryTrace_append htr_r hnew,
        fun i ↦ (hval i).2.trans (Submodule.span_le.mpr ?_)⟩
      rintro v (hv_mem | ⟨q, hq, rfl⟩)
      · exact gradTraceSpan_mono f (fun p hp ↦ List.mem_append_left _ hp) (hmem_r i hv_mem)
      · exact Submodule.subset_span
          ⟨(i, q), List.mem_append_right _ ((mem_stepQueries_comp queries (i, q)).mpr hq), rfl⟩

/-- Every local output vector of a discrete `DFOExecution` starting from $\mathbf{0}$ lies in the
linear span of all local gradients queried across all computation steps. -/
theorem dfoExecution_outVec_mem_span_queries {n d : ℕ} {G : SimpleGraph (Fin n)}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (exec : DFOExecution G f 0) (i₀ : Fin n) :
    exec.outVec i₀ ∈ Submodule.span ℝ
      {v | ∃ (i : Fin n) (queries : Fin n → Finset (EuclideanSpace ℝ (Fin d)))
        (q : EuclideanSpace ℝ (Fin d)),
        DFOStep.comp queries ∈ exec.steps ∧ q ∈ queries i ∧ v = gradient (f i) q} := by
  obtain ⟨_, hmem_end⟩ := dfoExecution_trace_invariant exec exec.steps.length le_rfl
  have hout : exec.outVec i₀ ∈ gradTraceSpan f (stepsQueries exec.steps) := by
    simpa [Fin.last, List.take_length] using hmem_end i₀ (exec.out_mem i₀)
  refine Submodule.span_mono ?_ hout
  rintro v ⟨⟨i, q⟩, hp, rfl⟩
  obtain ⟨queries, hcomp, hq⟩ := (mem_stepsQueries_iff exec.steps (i, q)).mp hp
  exact ⟨i, queries, q, hcomp, hq, rfl⟩

/-- Any discrete `DFOExecution` over any network $G$ starting at $\mathbf{0}$ with $n \ge 1$ can
be simulated for any chosen output agent $i_0$ by a sequential `IsIFOTrajectory` whose iterate at
step `dfoLFOCalls exec.steps` equals `exec.outVec i₀`. -/
theorem dfoExecution_to_ifoTrajectory {n d : ℕ} (hn : 1 ≤ n) {G : SimpleGraph (Fin n)}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (exec : DFOExecution G f 0) (i₀ : Fin n) :
    ∃ (x : ℕ → EuclideanSpace ℝ (Fin d)) (idx : ℕ → Fin n),
      IsIFOTrajectory f 0 x idx ∧ x (dfoLFOCalls exec.steps) = exec.outVec i₀ := by
  obtain ⟨htr_inv, hmem_end⟩ := dfoExecution_trace_invariant exec exec.steps.length le_rfl
  rw [List.take_length] at htr_inv hmem_end
  set tr := stepsQueries exec.steps
  have hlen : tr.length = dfoLFOCalls exec.steps := length_stepsQueries exec.steps
  have hout : exec.outVec i₀ ∈ gradTraceSpan f tr := hmem_end i₀ (exec.out_mem i₀)
  have hbot : gradTraceSpan f [] = ⊥ := by simp [gradTraceSpan]
  rcases Nat.eq_zero_or_pos tr.length with htr0 | htr_pos
  · have hout0 : exec.outVec i₀ = 0 := by
      rw [List.eq_nil_of_length_eq_zero htr0, hbot] at hout
      exact (Submodule.mem_bot ℝ).mp hout
    refine ⟨fun _ ↦ 0, fun _ ↦ ⟨0, hn⟩, ?_, by rw [← hlen, htr0, hout0]⟩
    rw [isIFOTrajectory_def]; exact ⟨rfl, fun _ _ ↦ Submodule.zero_mem _⟩
  · let x : ℕ → EuclideanSpace ℝ (Fin d) :=
      fun t ↦ if ht : t < tr.length then (tr[t]).2 else exec.outVec i₀
    let idx : ℕ → Fin n := fun t ↦ if ht : t < tr.length then (tr[t]).1 else ⟨0, hn⟩
    refine ⟨x, idx, ?_, by rw [← hlen]; simp only [x, lt_irrefl, ↓reduceDIte]⟩
    rw [isIFOTrajectory_def]
    refine ⟨?_, fun t _ ↦ ?_⟩
    · simp only [x, htr_pos, ↓reduceDIte]
      have h0 := htr_inv 0 htr_pos
      rw [List.take_zero, hbot] at h0
      exact (Submodule.mem_bot ℝ).mp h0
    · by_cases hlt : t < tr.length
      · simp only [x, hlt, ↓reduceDIte]
        refine Submodule.span_mono ?_ (htr_inv t hlt)
        rintro v ⟨p, hp, rfl⟩
        obtain ⟨s, hs_len, rfl⟩ := List.mem_iff_getElem.mp hp
        rw [List.length_take, min_eq_left hlt.le] at hs_len
        rw [List.getElem_take]
        have hs_tr : s < tr.length := lt_trans hs_len hlt
        exact Or.inr ⟨s, hs_len, by simp only [idx, hs_tr, ↓reduceDIte]⟩
      · simp only [x, hlt, ↓reduceDIte]
        refine Submodule.span_mono ?_ hout
        rintro v ⟨p, hp, rfl⟩
        obtain ⟨s, hs_tr, rfl⟩ := List.mem_iff_getElem.mp hp
        exact Or.inr ⟨s, lt_of_lt_of_le hs_tr (Nat.le_of_not_lt hlt),
          by simp only [idx, hs_tr, ↓reduceDIte]⟩

/-! ### Boundary counterexamples at $L = \mu$ -/

/-- When $L = \mu > 0$ and $n \ge 1$, for every $L$-mean-squared smooth family
$\{f_i : \mathbb{R}^d \to \mathbb{R}\}_{i=1}^n$ whose average $f$ is $L$-PL, there exists a
deterministic IFO trajectory starting at $\mathbf{0}$ whose iterate $\mathbf{x}^n$ after $n$ IFO
calls attains the exact global minimum $f(\mathbf{x}^n) = f^*$, achieving $\epsilon$-suboptimality
simultaneously for all $\epsilon > 0$. -/
theorem ifo_counterexample_L_eq_mu {n d : ℕ} (hn : 1 ≤ n) {L : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hms : IsMeanSquaredSmooth L f) (hpl : IsPL L (TauCeti.finiteSumObj f)) :
    ∃ (x : ℕ → EuclideanSpace ℝ (Fin d)) (idx : ℕ → Fin n),
      IsIFOTrajectory f 0 x idx ∧
      TauCeti.finiteSumObj f (x n) = optVal (TauCeti.finiteSumObj f) ∧
      ∀ ε > 0, IsEpsSuboptimal ε (TauCeti.finiteSumObj f) (x n) := by
  let xOpt : EuclideanSpace ℝ (Fin d) := 0 - L⁻¹ • gradient (TauCeti.finiteSumObj f) 0
  let x : ℕ → EuclideanSpace ℝ (Fin d) := fun t ↦ if t < n then 0 else xOpt
  let idx : ℕ → Fin n := fun s ↦ if hs : s < n then ⟨s, hs⟩ else ⟨0, hn⟩
  have hopt_eq : TauCeti.finiteSumObj f xOpt = optVal (TauCeti.finiteSumObj f) :=
    apply_sub_inv_smul_grad_eq_optVal_of_eq (meanSquaredSmooth_imp_smooth hms).1 hpl 0
  refine ⟨x, idx, ?_, by simp only [x, lt_irrefl, ↓reduceIte, hopt_eq], fun ε hε ↦ ?_⟩
  · rw [isIFOTrajectory_def]
    refine ⟨by simp only [x, show 0 < n from hn, ↓reduceIte], fun t _ ↦ ?_⟩
    by_cases hlt : t < n
    · simp only [x, hlt, ↓reduceIte]; exact Submodule.zero_mem _
    · simp only [x, hlt, ↓reduceIte]
      have hxOpt_eq : xOpt = -(L⁻¹ * (n : ℝ)⁻¹) • ∑ i : Fin n, gradient (f i) 0 := by
        dsimp [xOpt]
        rw [zero_sub, gradient_finiteSumObj hms.differentiable 0, TauCeti.finiteSumGrad_def,
          smul_smul, neg_smul]
      rw [hxOpt_eq]
      refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ ↦ ?_)
      exact Submodule.subset_span (Or.inr ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_not_lt hlt),
        by simp only [idx, i.isLt, ↓reduceDIte, ↓reduceIte]⟩)
  · rw [isEpsSuboptimal_iff_of_isLowerBounded hpl.isLowerBounded]
    simp only [x, lt_irrefl, ↓reduceIte, hopt_eq, sub_self]; exact hε.le

private theorem dfoLFOCalls_replicate_comm {n d : ℕ} (k : ℕ) :
    dfoLFOCalls (List.replicate k (DFOStep.comm : DFOStep n d)) = 0 := by
  induction k with
  | zero => simp
  | succ k ih => simpa [List.replicate_succ] using ih

private theorem dfoCommRounds_replicate_comm {n d : ℕ} (k : ℕ) :
    dfoCommRounds (List.replicate k (DFOStep.comm : DFOStep n d)) = k := by
  induction k with
  | zero => simp
  | succ k ih => simpa [List.replicate_succ] using ih

private theorem edist_le_succ_iff {n : ℕ} {G : SimpleGraph (Fin n)} {i j : Fin n} {r : ℕ}
    (h : G.edist i j ≤ ((r + 1 : ℕ) : ℕ∞)) :
    G.edist i j ≤ (r : ℕ∞) ∨ ∃ l : Fin n, G.Adj i l ∧ G.edist l j ≤ (r : ℕ∞) := by
  have hlt : G.edist i j < ((r + 2 : ℕ) : ℕ∞) :=
    lt_of_le_of_lt h (Nat.cast_lt.mpr (by omega))
  change (⨅ p : G.Walk i j, (p.length : ℕ∞)) < ((r + 2 : ℕ) : ℕ∞) at hlt
  obtain ⟨p, hp⟩ := iInf_lt_iff.mp hlt
  have hlen : p.length ≤ r + 1 := by
    have hnat : p.length < r + 2 := Nat.cast_lt.mp hp
    omega
  cases p with
  | nil => left; simp
  | @cons _ l _ hadj q =>
    right
    refine ⟨l, hadj, (SimpleGraph.Walk.edist_le q).trans ?_⟩
    simp only [SimpleGraph.Walk.length_cons] at hlen
    exact_mod_cast (by omega : q.length ≤ r)

private theorem edist_le_pred_of_connected {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.Connected)
    (i j : Fin n) : G.edist i j ≤ ((n - 1 : ℕ) : ℕ∞) := by
  obtain ⟨p⟩ := hG.preconnected i j
  have hlt : p.bypass.length < Fintype.card (Fin n) := p.bypass_isPath.length_lt
  rw [Fintype.card_fin] at hlt
  exact (SimpleGraph.Walk.edist_le p.bypass).trans
    (by exact_mod_cast (by omega : p.bypass.length ≤ n - 1))

/-- When $L = \mu > 0$ and $n \ge 1$, over **any** network $(G, \mathbf{W})$ satisfying
Assumption 2.6 (`IsMixingMatrix G γ W`, which forces $G$ connected), every $L$-mean-squared
smooth family whose average $f$ is $L$-PL admits a discrete `DFOExecution` using $n$ LFO calls
and $n - 1$ communication rounds whose output at every agent attains exact global optimality
$f(\mathbf{x}_i^{\mathrm{out}}) = f^*$ simultaneously for all $\epsilon > 0$. -/
theorem decentralized_lfo_counterexample_L_eq_mu {n d : ℕ} (hn : 1 ≤ n)
    {G : SimpleGraph (Fin n)} {γ : ℝ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsMixingMatrix G γ W) {L : ℝ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hms : IsMeanSquaredSmooth L f) (hpl : IsPL L (TauCeti.finiteSumObj f)) :
    ∃ exec : DFOExecution G f 0,
      dfoLFOCalls exec.steps = n ∧
      dfoCommRounds exec.steps = n - 1 ∧
      ∀ i : Fin n,
        TauCeti.finiteSumObj f (exec.outVec i) = optVal (TauCeti.finiteSumObj f) ∧
        ∀ ε > 0, IsEpsSuboptimal ε (TauCeti.finiteSumObj f) (exec.outVec i) := by
  let q0 : Fin n → Finset (EuclideanSpace ℝ (Fin d)) := fun _ ↦ {0}
  let steps : List (DFOStep n d) := DFOStep.comp q0 :: List.replicate (n - 1) DFOStep.comm
  have hlen : steps.length = n := by simp [steps]; omega
  let mem : Fin (steps.length + 1) → Fin n → Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
    fun r i ↦
      if r.val = 0 then ⊥
      else Submodule.span ℝ
        { v | ∃ j : Fin n, G.edist i j ≤ ((r.val - 1 : ℕ) : ℕ∞) ∧ v = gradient (f j) 0 }
  let xOpt : EuclideanSpace ℝ (Fin d) := 0 - L⁻¹ • gradient (TauCeti.finiteSumObj f) 0
  have hopt_eq : TauCeti.finiteSumObj f xOpt = optVal (TauCeti.finiteSumObj f) :=
    apply_sub_inv_smul_grad_eq_optVal_of_eq (meanSquaredSmooth_imp_smooth hms).1 hpl 0
  have hgrad_mem : ∀ i j : Fin n,
      gradient (f j) 0 ∈ mem (Fin.last steps.length) i := by
    intro i j
    have hconn := hW.connected hn
    have hedist := edist_le_pred_of_connected G hconn i j
    have hne : (Fin.last steps.length).val ≠ 0 := by simp [hlen]; omega
    change gradient (f j) 0 ∈
      if (Fin.last steps.length).val = 0 then ⊥
      else Submodule.span ℝ { v | ∃ j' : Fin n,
        G.edist i j' ≤ (((Fin.last steps.length).val - 1 : ℕ) : ℕ∞) ∧
        v = gradient (f j') 0 }
    simp only [hne, ↓reduceIte]
    refine Submodule.subset_span ⟨j, ?_, rfl⟩
    simpa [hlen] using hedist
  have hxOpt_mem : ∀ i : Fin n, xOpt ∈ mem (Fin.last steps.length) i := by
    intro i
    rw [show xOpt = -(L⁻¹ * (n : ℝ)⁻¹) • ∑ j : Fin n, gradient (f j) 0 by
      dsimp [xOpt]
      rw [zero_sub, gradient_finiteSumObj hms.differentiable 0, TauCeti.finiteSumGrad_def,
        smul_smul, neg_smul]]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ ↦ hgrad_mem i j)
  let exec : DFOExecution G f 0 :=
    { steps := steps
      mem := mem
      init_mem := fun _ ↦ by simp [mem]
      valid := by
        rw [validDFOMemory_def]
        intro r hr
        rcases r with _ | k
        · change ∀ i : Fin n,
            (∀ x ∈ q0 i, x ∈ mem ⟨0, Nat.lt_succ_of_lt hr⟩ i) ∧
            mem ⟨1, Nat.succ_lt_succ hr⟩ i ≤
              Submodule.span ℝ ((mem ⟨0, Nat.lt_succ_of_lt hr⟩ i : Set _) ∪
                (gradient (f i) '' (q0 i : Set _)))
          intro i
          refine ⟨fun x hx ↦ by rw [Finset.mem_singleton.mp hx]; exact Submodule.zero_mem _, ?_⟩
          change (if (1 : ℕ) = 0 then ⊥ else Submodule.span ℝ
            { v | ∃ j : Fin n, G.edist i j ≤ ((0 : ℕ) : ℕ∞) ∧ v = gradient (f j) 0 }) ≤ _
          simp only [Nat.one_ne_zero, ↓reduceIte]
          refine Submodule.span_mono ?_
          rintro v ⟨j, hj, rfl⟩
          have h0 : G.edist i j = 0 := le_zero_iff.mp (by simpa using hj)
          have hij : i = j := SimpleGraph.edist_eq_zero_iff.mp h0
          subst hij
          exact Or.inr ⟨0, by simp [q0], rfl⟩
        · have hk_rep : k < n - 1 := by simp [steps] at hr; omega
          have hstep : steps[k + 1] = DFOStep.comm := by
            change (DFOStep.comp q0 :: List.replicate (n - 1) DFOStep.comm)[k + 1] = _
            rw [List.getElem_cons_succ, List.getElem_replicate]
          rw [hstep]
          intro i
          change (if (k + 2 : ℕ) = 0 then ⊥ else Submodule.span ℝ
            { v | ∃ j : Fin n,
              G.edist i j ≤ (((k + 2 - 1 : ℕ) : ℕ∞)) ∧ v = gradient (f j) 0 }) ≤ _
          simp only [show (k + 2 : ℕ) ≠ 0 by omega, ↓reduceIte]
          refine Submodule.span_mono ?_
          rintro v ⟨j, hj, rfl⟩
          simp only [Set.mem_iUnion, SetLike.mem_coe]
          have hne_prev : (k + 1 : ℕ) ≠ 0 := by omega
          rcases edist_le_succ_iff (by simpa using hj) with hle | ⟨l, hadj, hl⟩
          · refine ⟨i, Or.inr rfl, ?_⟩
            change gradient (f j) 0 ∈
              if (k + 1 : ℕ) = 0 then ⊥ else Submodule.span ℝ
                { v | ∃ j' : Fin n,
                  G.edist i j' ≤ (((k + 1 - 1 : ℕ) : ℕ∞)) ∧ v = gradient (f j') 0 }
            simp only [hne_prev, ↓reduceIte]
            exact Submodule.subset_span ⟨j, by simpa using hle, rfl⟩
          · refine ⟨l, Or.inl hadj, ?_⟩
            change gradient (f j) 0 ∈
              if (k + 1 : ℕ) = 0 then ⊥ else Submodule.span ℝ
                { v | ∃ j' : Fin n,
                  G.edist l j' ≤ (((k + 1 - 1 : ℕ) : ℕ∞)) ∧ v = gradient (f j') 0 }
            simp only [hne_prev, ↓reduceIte]
            exact Submodule.subset_span ⟨j, by simpa using hl, rfl⟩
      outVec := fun _ ↦ xOpt
      out_mem := hxOpt_mem }
  refine ⟨exec, ?_, ?_, fun i ↦ ⟨hopt_eq, fun ε hε ↦ ?_⟩⟩
  · simp [exec, steps, q0, dfoLFOCalls_replicate_comm]
  · simp [exec, steps, dfoCommRounds_replicate_comm]
  · rw [isEpsSuboptimal_iff_of_isLowerBounded hpl.isLowerBounded]
    change TauCeti.finiteSumObj f xOpt - optVal (TauCeti.finiteSumObj f) ≤ ε
    rw [hopt_eq, sub_self]; exact hε.le

private theorem exists_eps_gt_nat_calls {n : ℕ} (hn : 1 ≤ n) {μ Δ c : ℝ}
    (hμ : 0 < μ) (hΔ : 0 < Δ) (hc : 0 < c) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 5 / 1000 * Δ ∧
      (n : ℝ) < c * ((n : ℝ) + conditionNumber μ μ * Real.sqrt n * Real.log (Δ / ε)) := by
  have hn_real : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_real
  let M : ℝ := (n : ℝ) / (c * Real.sqrt n) + 1
  let ε : ℝ := min (Δ / 400) (Δ * Real.exp (-M))
  have hε_pos : 0 < ε := lt_min (by positivity) (mul_pos hΔ (Real.exp_pos _))
  have hε_lt : ε < 5 / 1000 * Δ := by linarith [min_le_left (Δ / 400) (Δ * Real.exp (-M))]
  have hlog_ge : M ≤ Real.log (Δ / ε) := by
    have hexp_le : Real.exp M ≤ Δ / ε := by
      rw [le_div_iff₀ hε_pos]
      calc
        Real.exp M * ε ≤ Real.exp M * (Δ * Real.exp (-M)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (Real.exp_pos M).le
        _ = Δ * (Real.exp M * Real.exp (-M)) := by ring
        _ = Δ := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos M) hexp_le
  refine ⟨ε, hε_pos, hε_lt, ?_⟩
  rw [conditionNumber_def, div_self hμ.ne', one_mul]
  have h1 : (n : ℝ) / c + Real.sqrt n ≤ Real.sqrt n * Real.log (Δ / ε) := by
    calc
      (n : ℝ) / c + Real.sqrt n = Real.sqrt n * M := by
        dsimp [M]; field_simp [hc.ne', hsqrt_pos.ne']
      _ ≤ Real.sqrt n * Real.log (Δ / ε) := mul_le_mul_of_nonneg_left hlog_ge hsqrt_pos.le
  have hm := mul_le_mul_of_nonneg_left h1 hc.le
  have hlhs : c * ((n : ℝ) / c + Real.sqrt n) = (n : ℝ) + c * Real.sqrt n := by
    field_simp [hc.ne']
  nlinarith

/-- Disproof of the unguarded $L \ge \mu$ IFO lower bound at $L = \mu$: for any $n \ge 1$,
$\mu, \Delta, c > 0$, at $L = \mu$ the problem class is nonempty, yet there exists
$\epsilon \in (0, 0.005 \Delta)$ such that every instance is solved to $\epsilon$-suboptimality in
$n < c(n + \kappa \sqrt{n} \log(\Delta / \epsilon))$ IFO calls. -/
theorem ifo_disproof_unrepaired_cor {n : ℕ} (hn : 1 ≤ n) {μ Δ c : ℝ}
    (hμ : 0 < μ) (hΔ : 0 < Δ) (hc : 0 < c) :
    let L := μ
    (∃ (d : ℕ) (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ),
      IsMeanSquaredSmooth L f ∧ IsPL μ (TauCeti.finiteSumObj f) ∧
      TauCeti.finiteSumObj f 0 - optVal (TauCeti.finiteSumObj f) ≤ Δ) ∧
    ∃ ε : ℝ, 0 < ε ∧ ε < 5 / 1000 * Δ ∧
      ∀ (d : ℕ) (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ),
        IsMeanSquaredSmooth L f → IsPL μ (TauCeti.finiteSumObj f) →
        ∃ (x : ℕ → EuclideanSpace ℝ (Fin d)) (idx : ℕ → Fin n) (T : ℕ),
          IsIFOTrajectory f 0 x idx ∧
          IsEpsSuboptimal ε (TauCeti.finiteSumObj f) (x T) ∧
          (T : ℝ) < c * ((n : ℝ) + conditionNumber L μ * Real.sqrt n * Real.log (Δ / ε)) := by
  intro L
  obtain ⟨d₀, f₀, _, hms₀, hpl₀, hgap₀, _, _, _⟩ :=
    thm_ifo_large_n.{0} hn hμ (le_refl μ) hΔ (by linarith : Δ / 4 < Δ / 2)
  obtain ⟨ε, hε0, hεΔ, hn_lt⟩ := exists_eps_gt_nat_calls hn hμ hΔ hc
  refine ⟨⟨d₀, f₀, hms₀, hpl₀, hgap₀.le⟩, ε, hε0, hεΔ, fun d f hms hpl ↦ ?_⟩
  obtain ⟨x, idx, htraj, _, hsub⟩ := ifo_counterexample_L_eq_mu hn hms hpl
  exact ⟨x, idx, n, htraj, hsub ε hε0, hn_lt⟩

/-- Disproof of the unguarded $L \ge \mu$ decentralized LFO lower bound at $L = \mu$: for any
$n \ge 1$, $\mu, \Delta, c > 0$, and $\gamma \in (0, 1]$, at $L = \mu$ the problem class is
nonempty, yet there exists $\epsilon \in (0, 0.005 \Delta)$ such that for **every** mixing
network $(G, \mathbf{W})$ satisfying Assumption 2.6 and every $L$-mean-squared smooth, $\mu$-PL
instance, a DFO execution attains $\epsilon$-suboptimality in
$n < c(n + \kappa \sqrt{n} \log(\Delta / \epsilon))$ LFO calls. -/
theorem decentralized_lfo_disproof_unrepaired_cor {n : ℕ} (hn : 1 ≤ n) {μ Δ γ c : ℝ}
    (hμ : 0 < μ) (hΔ : 0 < Δ) (hγ : γ ∈ Set.Ioc 0 1) (hc : 0 < c) :
    let L := μ
    (∃ (G : SimpleGraph (Fin n)) (W : Matrix (Fin n) (Fin n) ℝ) (d : ℕ)
      (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ),
      IsMixingMatrix G γ W ∧ IsMeanSquaredSmooth L f ∧ IsPL μ (TauCeti.finiteSumObj f) ∧
      TauCeti.finiteSumObj f 0 - optVal (TauCeti.finiteSumObj f) ≤ Δ) ∧
    ∃ ε : ℝ, 0 < ε ∧ ε < 5 / 1000 * Δ ∧
      ∀ (G : SimpleGraph (Fin n)) (W : Matrix (Fin n) (Fin n) ℝ),
        IsMixingMatrix G γ W →
        ∀ (d : ℕ) (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ),
          IsMeanSquaredSmooth L f → IsPL μ (TauCeti.finiteSumObj f) →
          ∃ exec : DFOExecution G f 0,
            (∀ i : Fin n, IsEpsSuboptimal ε (TauCeti.finiteSumObj f) (exec.outVec i)) ∧
            (dfoLFOCalls exec.steps : ℝ) <
              c * ((n : ℝ) + conditionNumber L μ * Real.sqrt n * Real.log (Δ / ε)) := by
  intro L
  obtain ⟨d₀, f₀, _, hms₀, hpl₀, hgap₀, _, _, _⟩ :=
    thm_ifo_large_n.{0} hn hμ (le_refl μ) hΔ (by linarith : Δ / 4 < Δ / 2)
  obtain ⟨ε, hε0, hεΔ, hn_lt⟩ := exists_eps_gt_nat_calls hn hμ hΔ hc
  refine ⟨⟨⊤, completeGraphMixing n γ, d₀, f₀, isMixingMatrix_completeGraph hn hγ,
    hms₀, hpl₀, hgap₀.le⟩, ε, hε0, hεΔ, fun G W hW d f hms hpl ↦ ?_⟩
  obtain ⟨exec, hcalls, _, hout⟩ := decentralized_lfo_counterexample_L_eq_mu hn hW hms hpl
  refine ⟨exec, fun i ↦ (hout i).2 ε hε0, ?_⟩
  rw [hcalls]; exact hn_lt

/-! ### Repaired Corollaries 3.6 and 4.4 -/

/-- Repaired combined IFO lower bound in the large-$\kappa$ regime $L \ge 37 a \sqrt{n} \mu$: for
any $n \ge 1$, $\mu, \Delta, \epsilon > 0$ with $\epsilon < 0.005 \Delta$, there exists an
$L$-mean-squared smooth family $\{f_i : \mathbb{R}^d \to \mathbb{R}\}_{i=1}^n$ with
$d \le 2n^2 + \frac{1}{37 a \log(8/7)} \kappa \sqrt{n} \log(\Delta / \epsilon)$ whose average $f$
is $\mu$-PL with $f(\mathbf{0}) - f^* \le \Delta$, requiring at least
$N_0 \ge \frac{1}{148 a}(n + \kappa \sqrt{n} \log(\Delta / \epsilon))$ IFO calls in both
deterministic and randomized models. -/
theorem cor_ifo_repaired.{u} {n : ℕ} (hn : 1 ≤ n) {L μ Δ ε : ℝ}
    (hμ : 0 < μ) (hΔ : 0 < Δ) (hε : 0 < ε) (hεΔ : ε < 5 / 1000 * Δ)
    (hL : 37 * plConstA * Real.sqrt n * μ ≤ L) :
    ∃ (d : ℕ) (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (N₀ : ℕ),
      (d : ℝ) ≤ 2 * (n : ℝ) ^ 2 + (1 / (37 * plConstA * Real.log (8 / 7))) *
        conditionNumber L μ * Real.sqrt n * Real.log (Δ / ε) ∧
      IsMeanSquaredSmooth L f ∧
      IsPL μ (TauCeti.finiteSumObj f) ∧
      TauCeti.finiteSumObj f 0 - optVal (TauCeti.finiteSumObj f) ≤ Δ ∧
      (1 / (148 * plConstA)) *
        ((n : ℝ) + conditionNumber L μ * Real.sqrt n * Real.log (Δ / ε)) ≤ (N₀ : ℝ) ∧
      (∀ (x : ℕ → EuclideanSpace ℝ (Fin d)) (idx : ℕ → Fin n),
        IsIFOTrajectory f 0 x idx → ∀ r < N₀,
          ε < TauCeti.finiteSumObj f (x r) - optVal (TauCeti.finiteSumObj f) ∧
          ¬ IsEpsSuboptimal ε (TauCeti.finiteSumObj f) (x r)) ∧
      (∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (run : RandomizedIFORun Ω f 0) (r : ℕ),
        r < N₀ → Integrable (fun ω ↦ TauCeti.finiteSumObj f (run.x r ω)) P →
          ε < ∫ ω, (TauCeti.finiteSumObj f (run.x r ω) - optVal (TauCeti.finiteSumObj f)) ∂P) := by
  have hn_real : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsqrt_ge1 : 1 ≤ Real.sqrt n := (Real.le_sqrt zero_le_one (by positivity)).mpr (by linarith)
  have hmu_le_L : μ ≤ L := by have hL' := hL; rw [plConstA_def] at hL'; nlinarith
  have hL_pos : 0 < L := lt_of_lt_of_le hμ hmu_le_L
  have ha_pos : 0 < plConstA := by rw [plConstA_def]; norm_num
  have hlog87_pos : 0 < Real.log (8 / 7) := Real.log_pos (by norm_num)
  have hlog_pos : 0 < Real.log (Δ / ε) := Real.log_pos (by rw [one_lt_div hε]; linarith)
  have hterm_pos : 0 < conditionNumber L μ * Real.sqrt n * Real.log (Δ / ε) := by
    rw [conditionNumber_def]; positivity
  by_cases hreg : (n : ℝ) ≤ conditionNumber L μ * Real.sqrt n * Real.log (Δ / ε)
  · obtain ⟨d, f, N₀, hd, hms, hpl, hgap, hN0, hdet, hrand⟩ :=
      thm_ifo_large_kappa.{u} hn hμ hΔ hε hεΔ hL
    have hlog_le : Real.log (Δ / (3 * ε)) ≤ Real.log (Δ / ε) :=
      Real.log_le_log (by positivity) (div_le_div_of_nonneg_left hΔ.le hε (by linarith))
    have hd' : (d : ℝ) ≤ 2 * (n : ℝ) ^ 2 + (1 / (37 * plConstA * Real.log (8 / 7))) *
        conditionNumber L μ * Real.sqrt n * Real.log (Δ / ε) := by
      have h1 := mul_le_mul_of_nonneg_left hlog_le
        (by rw [conditionNumber_def]; positivity :
          0 ≤ (1 / (37 * plConstA * Real.log (8 / 7))) * conditionNumber L μ * Real.sqrt n)
      nlinarith
    have hN0' : (1 / (148 * plConstA)) *
        ((n : ℝ) + conditionNumber L μ * Real.sqrt n * Real.log (Δ / ε)) ≤ (N₀ : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left (show (n : ℝ) +
          conditionNumber L μ * Real.sqrt n * Real.log (Δ / ε) ≤
          2 * (conditionNumber L μ * Real.sqrt n * Real.log (Δ / ε)) by linarith)
        (by positivity : 0 ≤ 1 / (148 * plConstA))
      have h2 : (1 / (148 * plConstA)) *
          (2 * (conditionNumber L μ * Real.sqrt n * Real.log (Δ / ε))) =
          (1 / (74 * plConstA)) * conditionNumber L μ * Real.sqrt n * Real.log (Δ / ε) := by ring
      linarith
    exact ⟨d, f, N₀, hd', hms, hpl, hgap, hN0', hdet, hrand⟩
  · push Not at hreg
    obtain ⟨d, f, hd, hms, hpl, hgap, hdet, _, hrand⟩ :=
      thm_ifo_large_n.{u} hn hμ hmu_le_L hΔ (by linarith : ε < Δ / 2)
    let N₀ : ℕ := n / 2 + 1
    have hd' : (d : ℝ) ≤ 2 * (n : ℝ) ^ 2 + (1 / (37 * plConstA * Real.log (8 / 7))) *
        conditionNumber L μ * Real.sqrt n * Real.log (Δ / ε) := by
      rw [hd]; push_cast
      have : 0 ≤ (1 / (37 * plConstA * Real.log (8 / 7))) *
          conditionNumber L μ * Real.sqrt n * Real.log (Δ / ε) := by
        rw [conditionNumber_def]; positivity
      linarith
    have hnat : n < 2 * N₀ := by dsimp [N₀]; omega
    have hreal : (n : ℝ) < 2 * (N₀ : ℝ) := by exact_mod_cast hnat
    have hc_le : 1 / (148 * plConstA) ≤ (1 / 4 : ℝ) := by rw [plConstA_def]; norm_num
    have hN0' : (1 / (148 * plConstA)) *
        ((n : ℝ) + conditionNumber L μ * Real.sqrt n * Real.log (Δ / ε)) ≤ (N₀ : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right hc_le (by linarith : 0 ≤ (n : ℝ) +
        conditionNumber L μ * Real.sqrt n * Real.log (Δ / ε))
      linarith
    exact ⟨d, f, N₀, hd', hms, hpl, hgap.le, hN0',
      fun x idx htraj r hr ↦ hdet x idx htraj r (by dsimp [N₀] at hr; omega),
      fun Ω _ P _ run r hr hint ↦ hrand Ω P run r (by dsimp [N₀] at hr; omega) hint⟩

/-- Full $\mu \le L$ regime-split IFO lower bound: yields
$\Omega(n + \kappa \sqrt{n} \log(\Delta / \epsilon))$ when $L \ge 37 a \sqrt{n} \mu$ and
$> n / 2$ when $\mu \le L < 37 a \sqrt{n} \mu$. -/
theorem cor_ifo_regime_split.{u} {n : ℕ} (hn : 1 ≤ n) {L μ Δ ε : ℝ}
    (hμ : 0 < μ) (hL : μ ≤ L) (hΔ : 0 < Δ) (hε : 0 < ε) (hεΔ : ε < 5 / 1000 * Δ) :
    ∃ (d : ℕ) (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (N₀ : ℕ),
      (d : ℝ) ≤ 2 * (n : ℝ) ^ 2 + (1 / (37 * plConstA * Real.log (8 / 7))) *
        conditionNumber L μ * Real.sqrt n * Real.log (Δ / ε) ∧
      IsMeanSquaredSmooth L f ∧
      IsPL μ (TauCeti.finiteSumObj f) ∧
      TauCeti.finiteSumObj f 0 - optVal (TauCeti.finiteSumObj f) ≤ Δ ∧
      (if 37 * plConstA * Real.sqrt n * μ ≤ L then
        (1 / (148 * plConstA)) *
          ((n : ℝ) + conditionNumber L μ * Real.sqrt n * Real.log (Δ / ε))
       else (n : ℝ) / 2) ≤ (N₀ : ℝ) ∧
      (∀ (x : ℕ → EuclideanSpace ℝ (Fin d)) (idx : ℕ → Fin n),
        IsIFOTrajectory f 0 x idx → ∀ r < N₀,
          ε < TauCeti.finiteSumObj f (x r) - optVal (TauCeti.finiteSumObj f) ∧
          ¬ IsEpsSuboptimal ε (TauCeti.finiteSumObj f) (x r)) ∧
      (∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (run : RandomizedIFORun Ω f 0) (r : ℕ),
        r < N₀ → Integrable (fun ω ↦ TauCeti.finiteSumObj f (run.x r ω)) P →
          ε < ∫ ω, (TauCeti.finiteSumObj f (run.x r ω) - optVal (TauCeti.finiteSumObj f)) ∂P) := by
  by_cases hLbig : 37 * plConstA * Real.sqrt n * μ ≤ L
  · simp only [hLbig, ↓reduceIte]
    exact cor_ifo_repaired.{u} hn hμ hΔ hε hεΔ hLbig
  · simp only [hLbig, ↓reduceIte]
    obtain ⟨d, f, hd, hms, hpl, hgap, hdet, _, hrand⟩ :=
      thm_ifo_large_n.{u} hn hμ hL hΔ (by linarith : ε < Δ / 2)
    let N₀ : ℕ := n / 2 + 1
    have hL_pos : 0 < L := lt_of_lt_of_le hμ hL
    have ha_pos : 0 < plConstA := by rw [plConstA_def]; norm_num
    have hlog87_pos : 0 < Real.log (8 / 7) := Real.log_pos (by norm_num)
    have hlog_pos : 0 < Real.log (Δ / ε) := Real.log_pos (by rw [one_lt_div hε]; linarith)
    have hd' : (d : ℝ) ≤ 2 * (n : ℝ) ^ 2 + (1 / (37 * plConstA * Real.log (8 / 7))) *
        conditionNumber L μ * Real.sqrt n * Real.log (Δ / ε) := by
      rw [hd]; push_cast
      have : 0 ≤ (1 / (37 * plConstA * Real.log (8 / 7))) *
          conditionNumber L μ * Real.sqrt n * Real.log (Δ / ε) := by
        rw [conditionNumber_def]; positivity
      linarith
    have hnat : n < 2 * N₀ := by dsimp [N₀]; omega
    have hreal : (n : ℝ) < 2 * (N₀ : ℝ) := by exact_mod_cast hnat
    exact ⟨d, f, N₀, hd', hms, hpl, hgap.le, by linarith,
      fun x idx htraj r hr ↦ hdet x idx htraj r (by dsimp [N₀] at hr; omega),
      fun Ω _ P _ run r hr hint ↦ hrand Ω P run r (by dsimp [N₀] at hr; omega) hint⟩

/-- Repaired decentralized LFO lower bound in the large-$\kappa$ regime
$L \ge 37 a \sqrt{n} \mu$: for any $n \ge 1$, $\gamma \in (0, 1]$, and $\mu, \Delta, \epsilon > 0$
with $\epsilon < 0.005 \Delta$, there exist a mixing matrix $\mathbf{W}$ over $\top$ with
$1 - \lambda_2(\mathbf{W}) \ge \gamma$ (and $\gamma(\mathbf{W}) = \gamma$ for $n \ge 2$) and an
$L$-mean-squared smooth family $\{f_i : \mathbb{R}^d \to \mathbb{R}\}_{i=1}^n$ with
$d \le 2n^2 + \frac{1}{37 a \log(8/7)} \kappa \sqrt{n} \log(\Delta / \epsilon)$ whose average $f$
is $\mu$-PL with $f(\mathbf{0}) - f^* \le \Delta$, such that any discrete `DFOExecution` over any
network $G$ starting at $\mathbf{0}$ requires at least
$N_0 \ge \frac{1}{148 a}(n + \kappa \sqrt{n} \log(\Delta / \epsilon))$ LFO calls before any agent
outputs an $\epsilon$-suboptimal point. -/
theorem cor_decentralized_lfo_repaired {n : ℕ} (hn : 1 ≤ n) {L μ Δ γ ε : ℝ}
    (hμ : 0 < μ) (hΔ : 0 < Δ) (hγ : γ ∈ Set.Ioc 0 1) (hε : 0 < ε) (hεΔ : ε < 5 / 1000 * Δ)
    (hL : 37 * plConstA * Real.sqrt n * μ ≤ L) :
    ∃ (W : Matrix (Fin n) (Fin n) ℝ) (d : ℕ) (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
      (N₀ : ℕ),
      ∃ hW : IsMixingMatrix (⊤ : SimpleGraph (Fin n)) γ W,
        (2 ≤ n → spectralGap W hW.isHermitian = γ) ∧
        (d : ℝ) ≤ 2 * (n : ℝ) ^ 2 + (1 / (37 * plConstA * Real.log (8 / 7))) *
          conditionNumber L μ * Real.sqrt n * Real.log (Δ / ε) ∧
        IsMeanSquaredSmooth L f ∧
        IsPL μ (TauCeti.finiteSumObj f) ∧
        TauCeti.finiteSumObj f 0 - optVal (TauCeti.finiteSumObj f) ≤ Δ ∧
        (1 / (148 * plConstA)) *
          ((n : ℝ) + conditionNumber L μ * Real.sqrt n * Real.log (Δ / ε)) ≤ (N₀ : ℝ) ∧
        ∀ (G : SimpleGraph (Fin n)) (exec : DFOExecution G f 0) (i₀ : Fin n),
          (dfoLFOCalls exec.steps < N₀ →
            ε < TauCeti.finiteSumObj f (exec.outVec i₀) - optVal (TauCeti.finiteSumObj f) ∧
            ¬ IsEpsSuboptimal ε (TauCeti.finiteSumObj f) (exec.outVec i₀)) ∧
          (IsEpsSuboptimal ε (TauCeti.finiteSumObj f) (exec.outVec i₀) →
            N₀ ≤ dfoLFOCalls exec.steps) := by
  obtain ⟨d, f, N₀, hd, hms, hpl, hgap, hN0, hdet, _⟩ :=
    cor_ifo_repaired.{0} hn hμ hΔ hε hεΔ hL
  refine ⟨completeGraphMixing n γ, d, f, N₀, isMixingMatrix_completeGraph hn hγ,
    fun hn2 ↦ spectralGap_completeGraphMixing hn2 hγ, hd, hms, hpl, hgap, hN0, ?_⟩
  intro G exec i₀
  obtain ⟨x, idx, htraj, hx_eq⟩ := dfoExecution_to_ifoTrajectory hn exec i₀
  refine ⟨fun hlt ↦ by simpa [hx_eq] using hdet x idx htraj _ hlt, fun hsub ↦ ?_⟩
  by_contra hlt
  exact (hx_eq ▸ (hdet x idx htraj _ (Nat.lt_of_not_ge hlt)).2) hsub

/-- Full $\mu \le L$ regime-split decentralized LFO lower bound over the complete network $\top$
with mixing matrix `completeGraphMixing n γ`. -/
theorem cor_decentralized_lfo_regime_split {n : ℕ} (hn : 1 ≤ n) {L μ Δ γ ε : ℝ}
    (hμ : 0 < μ) (hL : μ ≤ L) (hΔ : 0 < Δ) (hγ : γ ∈ Set.Ioc 0 1)
    (hε : 0 < ε) (hεΔ : ε < 5 / 1000 * Δ) :
    ∃ (W : Matrix (Fin n) (Fin n) ℝ) (d : ℕ) (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
      (N₀ : ℕ),
      ∃ hW : IsMixingMatrix (⊤ : SimpleGraph (Fin n)) γ W,
        (2 ≤ n → spectralGap W hW.isHermitian = γ) ∧
        (d : ℝ) ≤ 2 * (n : ℝ) ^ 2 + (1 / (37 * plConstA * Real.log (8 / 7))) *
          conditionNumber L μ * Real.sqrt n * Real.log (Δ / ε) ∧
        IsMeanSquaredSmooth L f ∧
        IsPL μ (TauCeti.finiteSumObj f) ∧
        TauCeti.finiteSumObj f 0 - optVal (TauCeti.finiteSumObj f) ≤ Δ ∧
        (if 37 * plConstA * Real.sqrt n * μ ≤ L then
          (1 / (148 * plConstA)) *
            ((n : ℝ) + conditionNumber L μ * Real.sqrt n * Real.log (Δ / ε))
         else (n : ℝ) / 2) ≤ (N₀ : ℝ) ∧
        ∀ (G : SimpleGraph (Fin n)) (exec : DFOExecution G f 0) (i₀ : Fin n),
          (dfoLFOCalls exec.steps < N₀ →
            ε < TauCeti.finiteSumObj f (exec.outVec i₀) - optVal (TauCeti.finiteSumObj f) ∧
            ¬ IsEpsSuboptimal ε (TauCeti.finiteSumObj f) (exec.outVec i₀)) ∧
          (IsEpsSuboptimal ε (TauCeti.finiteSumObj f) (exec.outVec i₀) →
            N₀ ≤ dfoLFOCalls exec.steps) := by
  obtain ⟨d, f, N₀, hd, hms, hpl, hgap, hN0, hdet, _⟩ :=
    cor_ifo_regime_split.{0} hn hμ hL hΔ hε hεΔ
  refine ⟨completeGraphMixing n γ, d, f, N₀, isMixingMatrix_completeGraph hn hγ,
    fun hn2 ↦ spectralGap_completeGraphMixing hn2 hγ, hd, hms, hpl, hgap, hN0, ?_⟩
  intro G exec i₀
  obtain ⟨x, idx, htraj, hx_eq⟩ := dfoExecution_to_ifoTrajectory hn exec i₀
  refine ⟨fun hlt ↦ by simpa [hx_eq] using hdet x idx htraj _ hlt, fun hsub ↦ ?_⟩
  by_contra hlt
  exact (hx_eq ▸ (hdet x idx htraj _ (Nat.lt_of_not_ge hlt)).2) hsub

end Papers.arxiv_2402_02569
