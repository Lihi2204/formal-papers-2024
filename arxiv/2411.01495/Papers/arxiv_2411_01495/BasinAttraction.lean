module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakub Bielawski, Thiparat Chotibut,
   Fryderyk Falniowski, Michał Misiurewicz, Georgios Piliouras, "Interval maps mimicking circle
   rotations", arXiv:2411.01495, https://arxiv.org/abs/2411.01495. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Interval.RepellerMeasureZero
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Papers.arxiv_2411_01495.PeriodicOrbit

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.Compact

/-!
# Immediate Basin of Critical Points and Lebesgue Almost-Everywhere Attraction

This module formalizes the immediate-basin membership of both critical points $y_+, y_-$ in
**Lemma 3.1** (`\label{le}`, lines 331–332) and **Lemma 3.2** (`\label{lee}`, lines 389–437) of
Bielawski, Chotibut, Falniowski, Misiurewicz, and Piliouras, *Interval maps mimicking circle
rotations* (`arXiv:2411.01495`), showing that for every map $F \in \mathfrak{F}$, both critical
points lie in the immediate basin of attraction of the attracting period-$n$ orbit and the full
forward trajectories of Lebesgue almost all points of $\mathbb{R}$ converge to that periodic orbit.

## Main declarations

- `Papers.arxiv_2411_01495.IsAttractingLapOrbit`: predicate characterizing an attracting
  period-$n$ orbit in $(b - 1, b)$ whose iterates lie in the first and third laps
  $(-\infty, y_-)$ and $(y_+, \infty)$ according to the rotation cell itinerary.
- `Papers.arxiv_2411_01495.IsRotationMimickingMap.critical_pts_mem_immediate_basin`: both
  critical points $y_+$ and $y_-$ lie in the connected components (`connectedComponentIn`) of the
  basin containing points of the attracting period-$n$ orbit from Lemma 3.1.
- `Papers.arxiv_2411_01495.IsRotationMimickingMap.ae_attracted_of_periodic_witness`:
  any periodic orbit witness $(v, z)$ produced by Lemma 3.1 attracts trajectories of Lebesgue
  almost every point $x \in \mathbb{R}$.
- `Papers.arxiv_2411_01495.IsRotationMimickingMap.lemma_3_2_attracting_periodic_orbit_ae`:
  **Lemma 3.2 (`lee`)**, existence of an attracting period-$n$ orbit in $(b - 1, b)$ lying in
  the first and third laps whose basin has full Lebesgue measure in $\mathbb{R}$.
- `Papers.arxiv_2411_01495.IsRotationMimickingMap.lemma_3_2_full_trajectory_ae`:
  full-trajectory distance convergence `Metric.infDist (F^[m] x) ((fun j ↦ F^[j] z) '' Set.Iio n)`
  to `0` as `m → ∞` for Lebesgue almost every $x \in \mathbb{R}$.
- `Papers.arxiv_2411_01495.subseqBasin_eq_orbitBasin`: equivalence between the subsequence
  basin of attraction of a minimal period-$n$ orbit and the full-trajectory distance-to-orbit
  basin for any continuous real map.
- `Papers.arxiv_2411_01495.IsRotationMimickingMap.critical_pts_mem_immediate_orbit_basin`:
  both critical points $y_+$ and $y_-$ lie in the connected components (`connectedComponentIn`) of
  the full-trajectory orbit basin containing points of the attracting period-$n$ orbit.

## Source correspondence

- `rotation-arXiv.tex`, Section `Section3`:
  - Lemma `le` immediate basin claim (lines 331–332):
    `Papers.arxiv_2411_01495.IsRotationMimickingMap.critical_pts_mem_immediate_basin`
  - Lemma `lee` (lines 389–437):
    `Papers.arxiv_2411_01495.IsRotationMimickingMap.lemma_3_2_attracting_periodic_orbit_ae`,
    `Papers.arxiv_2411_01495.IsRotationMimickingMap.lemma_3_2_full_trajectory_ae`

## Formalization notes

None.
-/

public section

open Filter MeasureTheory Topology Set Dynamics

namespace Papers.arxiv_2411_01495

/-- Predicate characterizing a point $z \in (b - 1, b)$ generating an attracting period-$n$
orbit of $F = \mathrm{intervalMap}\,(k/n)\,g$ whose iterates remain in $(b - 1, b)$ and lie in
the first lap $(-\infty, y_-)$ when $c_j < 0$ and in the third lap $(y_+, \infty)$ when
$c_j \ge 0$. -/
@[expose] noncomputable def IsAttractingLapOrbit
    (k n : ℕ) (g : ℝ → ℝ) (yMinus yPlus z : ℝ) : Prop :=
  let b := (k : ℝ) / (n : ℝ)
  let F := intervalMap b g
  z ∈ Set.Ioo (b - 1) b ∧
    F^[n] z = z ∧
    0 < deriv (F^[n]) z ∧
    deriv (F^[n]) z < 1 ∧
    (∀ i : ℕ, 1 ≤ i → i < n → F^[i] z ≠ z) ∧
    (∀ j < n,
      F^[j] z ∈ Set.Ioo (b - 1) b ∧
      (rotationCellIndex k n j < 0 → F^[j] z < yMinus) ∧
      (0 ≤ rotationCellIndex k n j → yPlus < F^[j] z))

/-- Defining formula for `IsAttractingLapOrbit`. -/
theorem isAttractingLapOrbit_def (k n : ℕ) (g : ℝ → ℝ) (yMinus yPlus z : ℝ) :
    IsAttractingLapOrbit k n g yMinus yPlus z =
      (let b := (k : ℝ) / (n : ℝ)
      let F := intervalMap b g
      z ∈ Set.Ioo (b - 1) b ∧
        F^[n] z = z ∧
        0 < deriv (F^[n]) z ∧
        deriv (F^[n]) z < 1 ∧
        (∀ i : ℕ, 1 ≤ i → i < n → F^[i] z ≠ z) ∧
        (∀ j < n,
          F^[j] z ∈ Set.Ioo (b - 1) b ∧
          (rotationCellIndex k n j < 0 → F^[j] z < yMinus) ∧
          (0 ≤ rotationCellIndex k n j → yPlus < F^[j] z))) := rfl

/-- Pointwise characterization of `IsAttractingLapOrbit`. -/
@[simp]
theorem isAttractingLapOrbit_iff (k n : ℕ) (g : ℝ → ℝ) (yMinus yPlus z : ℝ) :
    IsAttractingLapOrbit k n g yMinus yPlus z ↔
      ((k : ℝ) / (n : ℝ) - 1 < z ∧ z < (k : ℝ) / (n : ℝ)) ∧
        (intervalMap ((k : ℝ) / (n : ℝ)) g)^[n] z = z ∧
        0 < deriv ((intervalMap ((k : ℝ) / (n : ℝ)) g)^[n]) z ∧
        deriv ((intervalMap ((k : ℝ) / (n : ℝ)) g)^[n]) z < 1 ∧
        (∀ i : ℕ, 1 ≤ i → i < n → (intervalMap ((k : ℝ) / (n : ℝ)) g)^[i] z ≠ z) ∧
        (∀ j < n,
          ((k : ℝ) / (n : ℝ) - 1 < (intervalMap ((k : ℝ) / (n : ℝ)) g)^[j] z ∧
            (intervalMap ((k : ℝ) / (n : ℝ)) g)^[j] z < (k : ℝ) / (n : ℝ)) ∧
          (rotationCellIndex k n j < 0 →
            (intervalMap ((k : ℝ) / (n : ℝ)) g)^[j] z < yMinus) ∧
          (0 ≤ rotationCellIndex k n j →
            yPlus < (intervalMap ((k : ℝ) / (n : ℝ)) g)^[j] z)) :=
  Iff.rfl

namespace IsRotationMimickingMap

variable {k n : ℕ} {g : ℝ → ℝ} {yMinus yPlus ε : ℝ}

/-- Positive distance separation between a nonempty compact set $K \subseteq \mathbb{R}$ and a
point $p \notin K$. -/
private lemma exists_pos_dist_point_of_compact {K : Set ℝ} (hK : IsCompact K) (hKne : K.Nonempty)
    {p : ℝ} (hp : p ∉ K) :
    ∃ d > 0, ∀ y ∈ K, d ≤ |p - y| := by
  obtain ⟨y₀, hy₀, hmin⟩ := IsCompact.exists_isMinOn hK hKne
    (continuous_const.sub continuous_id).abs.continuousOn
  refine ⟨|p - y₀|, abs_pos.mpr (sub_ne_zero.mpr fun heq ↦ hp (by subst heq; exact hy₀)),
    fun y hy ↦ hmin hy⟩

/-- Positive distance separation between a nonempty compact set $K \subseteq \mathbb{R}$ and a
closed interval $[a, b]$ disjoint from $K$. -/
private lemma exists_pos_dist_Icc_of_compact {K : Set ℝ} (hK : IsCompact K) (hKne : K.Nonempty)
    {a b : ℝ} (hab : a ≤ b) (hdisj : Disjoint K (Set.Icc a b)) :
    ∃ d > 0, ∀ y ∈ K, ∀ w ∈ Set.Icc a b, d ≤ |w - y| := by
  obtain ⟨y₀, hy₀, hmin⟩ := IsCompact.exists_isMinOn hK hKne
    (Metric.continuous_infDist_pt (Set.Icc a b)).continuousOn
  have hy₀_notMem : y₀ ∉ Set.Icc a b := Set.disjoint_left.mp hdisj hy₀
  have hpos : 0 < Metric.infDist y₀ (Set.Icc a b) :=
    (isClosed_Icc.notMem_iff_infDist_pos (Set.nonempty_Icc.mpr hab)).mp hy₀_notMem
  refine ⟨Metric.infDist y₀ (Set.Icc a b), hpos, fun y hy w hw ↦ ?_⟩
  have h1 : Metric.infDist y₀ (Set.Icc a b) ≤ Metric.infDist y (Set.Icc a b) := hmin hy
  have h2 : Metric.infDist y (Set.Icc a b) ≤ dist y w := Metric.infDist_le_dist_of_mem hw
  rw [Real.dist_eq, abs_sub_comm] at h2
  exact le_trans h1 h2

/-- Given any periodic-orbit witness $(v, z)$ from Lemma 3.1, the complement of the basin of
attraction of the orbit $\{z, F(z), \dots, F^{n-1}(z)\}$ has Lebesgue measure zero in
$\mathbb{R}$. -/
theorem ae_attracted_of_periodic_witness
    (h : IsRotationMimickingMap k n g yMinus yPlus ε) {v z : ℝ}
    (hyp_lt : yPlus < 1 / (2 * (n : ℝ))) (hv_gt : 1 / (2 * (n : ℝ)) < v)
    (hz_Ioo : z ∈ Set.Ioo yPlus v)
    (hlap_props : ∀ r ≤ n - 1,
      StrictMonoOn ((intervalMap ((k : ℝ) / (n : ℝ)) g)^[r]) (Set.Icc yPlus v) ∧
      (intervalMap ((k : ℝ) / (n : ℝ)) g)^[r] '' Set.Icc yPlus v =
        Set.Icc ((intervalMap ((k : ℝ) / (n : ℝ)) g)^[r] yPlus)
          ((intervalMap ((k : ℝ) / (n : ℝ)) g)^[r] v) ∧
      (rotationCellIndex k n r < 0 →
        Set.Icc ((intervalMap ((k : ℝ) / (n : ℝ)) g)^[r] yPlus)
          ((intervalMap ((k : ℝ) / (n : ℝ)) g)^[r] v) ⊆ Set.Iic yMinus) ∧
      (0 ≤ rotationCellIndex k n r →
        Set.Icc ((intervalMap ((k : ℝ) / (n : ℝ)) g)^[r] yPlus)
          ((intervalMap ((k : ℝ) / (n : ℝ)) g)^[r] v) ⊆ Set.Ici yPlus) ∧
      (intervalMap ((k : ℝ) / (n : ℝ)) g)^[r] v -
        (rotationCellIndex k n r : ℝ) / (n : ℝ) < 3 / (2 * (n : ℝ)))
    (hFn_dIcc : ∀ x ∈ Set.Icc yPlus v,
      0 ≤ deriv ((intervalMap ((k : ℝ) / (n : ℝ)) g)^[n]) x ∧
        deriv ((intervalMap ((k : ℝ) / (n : ℝ)) g)^[n]) x < 1)
    (hz_fix : (intervalMap ((k : ℝ) / (n : ℝ)) g)^[n] z = z)
    (hconv_images : ∀ j < n, ∀ w ∈ Set.Icc
      ((intervalMap ((k : ℝ) / (n : ℝ)) g)^[j] yPlus)
      ((intervalMap ((k : ℝ) / (n : ℝ)) g)^[j] v),
      Tendsto (fun m : ℕ ↦ (intervalMap ((k : ℝ) / (n : ℝ)) g)^[m * n] w) atTop
        (𝓝 ((intervalMap ((k : ℝ) / (n : ℝ)) g)^[j] z)))
    (hyPlus_basin : yPlus ∈ ⋃ j < n, Set.Icc
      ((intervalMap ((k : ℝ) / (n : ℝ)) g)^[j] yPlus)
      ((intervalMap ((k : ℝ) / (n : ℝ)) g)^[j] v))
    (hyMinus_basin : yMinus ∈ ⋃ j < n, Set.Icc
      ((intervalMap ((k : ℝ) / (n : ℝ)) g)^[j] yPlus)
      ((intervalMap ((k : ℝ) / (n : ℝ)) g)^[j] v)) :
    let b := (k : ℝ) / (n : ℝ)
    let F := intervalMap b g
    volume {x : ℝ | ¬ ∃ j < n, Tendsto (fun m : ℕ ↦ F^[m * n] x) atTop (𝓝 (F^[j] z))} = 0 ∧
      ∀ᵐ x ∂volume, ∃ j < n, Tendsto (fun m : ℕ ↦ F^[m * n] x) atTop (𝓝 (F^[j] z)) := by
  intro b F
  have hn_ge1 : 1 ≤ n := lt_trans h.k_pos h.k_lt_n
  have hyp_lt_v : yPlus < v := hyp_lt.trans hv_gt
  have hFn_v : F^[n] v < v := by
    obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope (F^[n]) hz_Ioo.2
      (h.continuous_F.iterate n).continuousOn
      (fun x _ ↦ (h.differentiable_F.iterate n x).differentiableWithinAt)
    have hξ_mem : ξ ∈ Set.Icc yPlus v :=
      ⟨le_trans hz_Ioo.1.le hξ.1.le, hξ.2.le⟩
    have hd_lt1 : deriv (F^[n]) ξ < 1 := (hFn_dIcc ξ hξ_mem).2
    have hvz_pos : 0 < v - z := sub_pos.mpr hz_Ioo.2
    rw [hz_fix] at hslope
    have hdiv : (F^[n] v - z) / (v - z) < 1 := hslope ▸ hd_lt1
    have hsub := (div_lt_one hvz_pos).mp hdiv
    linarith
  let U : Set ℝ := {x : ℝ | ∃ j < n, Tendsto (fun m : ℕ ↦ F^[m * n] x) atTop (𝓝 (F^[j] z))}
  let V : Set ℝ := ⋃ j < n, Set.Ioo (F^[j] yPlus) (F^[j] v)
  have hIcc_sub_U : ∀ j < n, Set.Icc (F^[j] yPlus) (F^[j] v) ⊆ U :=
    fun j hj w hw ↦ ⟨j, hj, hconv_images j hj w hw⟩
  have hV_sub_U : V ⊆ U := by
    intro w hw
    rcases Set.mem_iUnion.mp hw with ⟨j, hjw⟩
    rcases Set.mem_iUnion.mp hjw with ⟨hj, hw_Ioo⟩
    exact hIcc_sub_U j hj (Ioo_subset_Icc_self hw_Ioo)
  have hU_fwd : Set.MapsTo F U U := by
    intro x hx
    rcases hx with ⟨j, hj, htend⟩
    have hcont : ContinuousAt F (F^[j] z) := h.continuous_F.continuousAt
    have htend1 : Tendsto (fun m : ℕ ↦ F^[m * n] (F x)) atTop (𝓝 (F (F^[j] z))) := by
      refine (hcont.tendsto.comp htend).congr fun m ↦ ?_
      simp only [Function.comp_apply, ← Function.iterate_succ_apply' F (m * n) x,
        Function.iterate_succ_apply F (m * n) x]
    by_cases hj1 : j + 1 < n
    · refine ⟨j + 1, hj1, ?_⟩
      rwa [Function.iterate_succ_apply' F j z]
    · have hjn : j + 1 = n := by omega
      refine ⟨0, hn_ge1, ?_⟩
      rw [← Function.iterate_succ_apply' F j z, Nat.succ_eq_add_one, hjn, hz_fix] at htend1
      simpa only [Function.iterate_zero_apply] using htend1
  have hU_bwd : F ⁻¹' U ⊆ U := by
    intro x hx
    rcases hx with ⟨j, hj, htend⟩
    have hcont : ContinuousAt (F^[n - 1]) (F^[j] z) :=
      (h.continuous_F.iterate (n - 1)).continuousAt
    have htend_shift :
        Tendsto (fun m : ℕ ↦ F^[(m + 1) * n] x) atTop (𝓝 (F^[n - 1] (F^[j] z))) := by
      refine (hcont.tendsto.comp htend).congr fun m ↦ ?_
      dsimp only [Function.comp_apply]
      rw [← Function.iterate_succ_apply F (m * n) x, ← Function.iterate_add_apply]
      congr 1
      calc (n - 1) + (m * n).succ = m * n + n := by omega
        _ = (m + 1) * n := by ring
    have htend_n : Tendsto (fun m : ℕ ↦ F^[m * n] x) atTop (𝓝 (F^[n - 1] (F^[j] z))) :=
      (tendsto_add_atTop_iff_nat 1).mp htend_shift
    have horb_eq : F^[n - 1] (F^[j] z) = F^[(j + (n - 1)) % n] z := by
      rw [← Function.iterate_add_apply, add_comm]
      have hdiv := Nat.div_add_mod (j + (n - 1)) n
      conv_lhs =>
        rw [← hdiv, add_comm (n * ((j + (n - 1)) / n)) ((j + (n - 1)) % n),
          Function.iterate_add_apply, Function.iterate_mul,
          Function.iterate_fixed hz_fix ((j + (n - 1)) / n)]
    exact ⟨(j + (n - 1)) % n, Nat.mod_lt _ hn_ge1, horb_eq ▸ htend_n⟩
  have hV_fwd : Set.MapsTo F V V := by
    intro y hy
    rcases Set.mem_iUnion.mp hy with ⟨r, hry⟩
    rcases Set.mem_iUnion.mp hry with ⟨hr, hy_Ioo⟩
    have hIcc_r := (hlap_props r (by omega)).2.1
    have hy_img : y ∈ F^[r] '' Set.Icc yPlus v := hIcc_r ▸ Ioo_subset_Icc_self hy_Ioo
    obtain ⟨x₀, hx₀, rfl⟩ := hy_img
    have hx₀_Ioo : x₀ ∈ Set.Ioo yPlus v :=
      ⟨lt_of_le_of_ne hx₀.1 (by rintro rfl; exact lt_irrefl _ hy_Ioo.1),
       lt_of_le_of_ne hx₀.2 (by rintro rfl; exact lt_irrefl _ hy_Ioo.2)⟩
    by_cases hr1 : r + 1 < n
    · refine Set.mem_iUnion.mpr ⟨r + 1, Set.mem_iUnion.mpr ⟨hr1, ?_⟩⟩
      have hmono_succ := (hlap_props (r + 1) (by omega)).1
      rw [← Function.iterate_succ_apply' F r _]
      exact ⟨hmono_succ (left_mem_Icc.mpr hyp_lt_v.le) hx₀ hx₀_Ioo.1,
        hmono_succ hx₀ (right_mem_Icc.mpr hyp_lt_v.le) hx₀_Ioo.2⟩
    · have hrn : r + 1 = n := by omega
      refine Set.mem_iUnion.mpr ⟨0, Set.mem_iUnion.mpr ⟨hn_ge1, ?_⟩⟩
      rw [Function.iterate_zero_apply]
      have hF_mono : StrictMonoOn F (Set.Icc (F^[r] yPlus) (F^[r] v)) := by
        by_cases hneg : rotationCellIndex k n r < 0
        · exact h.strictMonoOn_F_left.mono ((hlap_props r (by omega)).2.2.1 hneg)
        · exact h.strictMonoOn_F_right.mono ((hlap_props r (by omega)).2.2.2.1 (not_lt.mp hneg))
      have hFy_gt : F (F^[r] yPlus) < F (F^[r] x₀) :=
        hF_mono (left_mem_Icc.mpr (hy_Ioo.1.trans hy_Ioo.2).le)
          (Ioo_subset_Icc_self hy_Ioo) hy_Ioo.1
      have hFy_lt : F (F^[r] x₀) < F (F^[r] v) :=
        hF_mono (Ioo_subset_Icc_self hy_Ioo)
          (right_mem_Icc.mpr (hy_Ioo.1.trans hy_Ioo.2).le) hy_Ioo.2
      rw [← Function.iterate_succ_apply' F r yPlus, Nat.succ_eq_add_one, hrn] at hFy_gt
      rw [← Function.iterate_succ_apply' F r v, Nat.succ_eq_add_one, hrn] at hFy_lt
      exact ⟨lt_trans h.yPlus_lt_iterate_n hFy_gt, lt_trans hFy_lt hFn_v⟩
  have hU_enter : ∀ w ∈ U, ∃ N : ℕ, ∀ m ≥ N, F^[m] w ∈ V := by
    intro w hw
    rcases hw with ⟨j, hj, htend⟩
    have hzj_Ioo : F^[j] z ∈ Set.Ioo (F^[j] yPlus) (F^[j] v) := by
      have hmono := (hlap_props j (by omega)).1
      have hz_mem_Icc : z ∈ Set.Icc yPlus v := Ioo_subset_Icc_self hz_Ioo
      exact ⟨hmono (left_mem_Icc.mpr hyp_lt_v.le) hz_mem_Icc hz_Ioo.1,
        hmono hz_mem_Icc (right_mem_Icc.mpr hyp_lt_v.le) hz_Ioo.2⟩
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (htend (isOpen_Ioo.mem_nhds hzj_Ioo))
    refine ⟨M * n, fun m hm ↦ ?_⟩
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [add_comm, Function.iterate_add_apply]
    exact hV_fwd.iterate t (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hj, hM M le_rfl⟩⟩)
  have hV_open : IsOpen V := isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ isOpen_Ioo
  have hU_eq_iUnion : U = ⋃ N : ℕ, (F^[N]) ⁻¹' V := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_preimage]
    refine ⟨fun hx ↦ ?_, ?_⟩
    · obtain ⟨N, hN⟩ := hU_enter x hx
      exact ⟨N, hN N le_rfl⟩
    · rintro ⟨N, hxV⟩
      have hback : ∀ M : ℕ, F^[M] x ∈ U → x ∈ U := by
        intro M
        induction M with
        | zero => intro hx0; simpa using hx0
        | succ M ih =>
          intro hxM
          rw [Function.iterate_succ_apply'] at hxM
          exact ih (hU_bwd hxM)
      exact hback N (hV_sub_U hxV)
  have hU_open : IsOpen U := by
    rw [hU_eq_iUnion]
    exact isOpen_iUnion fun N ↦ hV_open.preimage (h.continuous_F.iterate N)
  have hyp_in_U : yPlus ∈ U := by
    rcases Set.mem_iUnion.mp hyPlus_basin with ⟨j, hj⟩
    rcases Set.mem_iUnion.mp hj with ⟨hj_lt, hy_mem⟩
    exact hIcc_sub_U j hj_lt hy_mem
  have hym_in_U : yMinus ∈ U := by
    rcases Set.mem_iUnion.mp hyMinus_basin with ⟨j, hj⟩
    rcases Set.mem_iUnion.mp hj with ⟨hj_lt, hy_mem⟩
    exact hIcc_sub_U j hj_lt hy_mem
  have hcrit_U : ∀ c : ℝ, deriv F c = 0 → c ∈ U := by
    intro c hc
    rcases (h.deriv_F_eq_zero_iff c).mp hc with rfl | rfl
    · exact hym_in_U
    · exact hyp_in_U
  let K : Set ℝ := Set.Icc (b - 1) b \ U
  have hK_compact : IsCompact K := isCompact_Icc.diff hU_open
  have hsep_exists : ∃ d₀ > 0,
      (∀ y ∈ K, ∀ w ∈ V, d₀ ≤ |w - y|) ∧
      (∀ y ∈ K, ∀ c : ℝ, deriv F c = 0 → ∀ m : ℕ, 1 ≤ m → d₀ ≤ |F^[m] c - y|) := by
    by_cases hKne : K.Nonempty
    · have hsep_j : ∀ j < n, ∃ d > 0,
          ∀ y ∈ K, ∀ w ∈ Set.Icc (F^[j] yPlus) (F^[j] v), d ≤ |w - y| := by
        intro j hj
        have hmono := (hlap_props j (by omega)).1
        have hab : F^[j] yPlus ≤ F^[j] v :=
          hmono.monotoneOn (left_mem_Icc.mpr hyp_lt_v.le) (right_mem_Icc.mpr hyp_lt_v.le)
            hyp_lt_v.le
        have hdisj : Disjoint K (Set.Icc (F^[j] yPlus) (F^[j] v)) :=
          Set.disjoint_left.mpr fun y hyK hyIcc ↦ hyK.2 (hIcc_sub_U j hj hyIcc)
        exact exists_pos_dist_Icc_of_compact hK_compact hKne hab hdisj
      have hsep_V_all : ∀ m ≤ n, ∃ d > 0,
          ∀ j < m, ∀ y ∈ K, ∀ w ∈ Set.Icc (F^[j] yPlus) (F^[j] v), d ≤ |w - y| := by
        intro m
        induction m with
        | zero => intro _; exact ⟨1, zero_lt_one, fun _ hlt ↦ (Nat.not_lt_zero _ hlt).elim⟩
        | succ m ih =>
          intro hm
          obtain ⟨d₁, hd₁, h1⟩ := ih (by omega)
          obtain ⟨d₂, hd₂, h2⟩ := hsep_j m (by omega)
          refine ⟨min d₁ d₂, lt_min hd₁ hd₂, fun j hj y hy w hw ↦ ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
          · exact le_trans (min_le_left _ _) (h1 j hlt y hy w hw)
          · exact le_trans (min_le_right _ _) (h2 y hy w hw)
      obtain ⟨dV, hdV, hV_sep_Icc⟩ := hsep_V_all n le_rfl
      have hV_sep : ∀ y ∈ K, ∀ w ∈ V, dV ≤ |w - y| := by
        intro y hy w hw
        rcases Set.mem_iUnion.mp hw with ⟨j, hjw⟩
        rcases Set.mem_iUnion.mp hjw with ⟨hj, hw_Ioo⟩
        exact hV_sep_Icc j hj y hy w (Ioo_subset_Icc_self hw_Ioo)
      obtain ⟨Np, hNp⟩ := hU_enter yPlus hyp_in_U
      obtain ⟨Nm, hNm⟩ := hU_enter yMinus hym_in_U
      let Ncrit := max Np Nm
      have hsep_crit_step : ∀ m : ℕ, ∃ d > 0,
          ∀ y ∈ K, d ≤ |F^[m] yPlus - y| ∧ d ≤ |F^[m] yMinus - y| := by
        intro m
        have hFp_U : F^[m] yPlus ∈ U := hU_fwd.iterate m hyp_in_U
        have hFm_U : F^[m] yMinus ∈ U := hU_fwd.iterate m hym_in_U
        obtain ⟨dp, hdp, hp⟩ := exists_pos_dist_point_of_compact hK_compact hKne
          (fun hmem ↦ hmem.2 hFp_U)
        obtain ⟨dm, hdm, hm⟩ := exists_pos_dist_point_of_compact hK_compact hKne
          (fun hmem ↦ hmem.2 hFm_U)
        exact ⟨min dp dm, lt_min hdp hdm, fun y hy ↦
          ⟨le_trans (min_le_left _ _) (hp y hy), le_trans (min_le_right _ _) (hm y hy)⟩⟩
      have hsep_crit_all : ∀ B : ℕ, ∃ d > 0,
          ∀ m < B, ∀ y ∈ K, d ≤ |F^[m] yPlus - y| ∧ d ≤ |F^[m] yMinus - y| := by
        intro B
        induction B with
        | zero => exact ⟨1, zero_lt_one, fun _ hlt ↦ (Nat.not_lt_zero _ hlt).elim⟩
        | succ B ih =>
          obtain ⟨d₁, hd₁, h1⟩ := ih
          obtain ⟨d₂, hd₂, h2⟩ := hsep_crit_step B
          refine ⟨min d₁ d₂, lt_min hd₁ hd₂, fun m hm y hy ↦ ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
          · exact ⟨le_trans (min_le_left _ _) (h1 m hlt y hy).1,
              le_trans (min_le_left _ _) (h1 m hlt y hy).2⟩
          · exact ⟨le_trans (min_le_right _ _) (h2 y hy).1,
              le_trans (min_le_right _ _) (h2 y hy).2⟩
      obtain ⟨dc, hdc, hcrit_fin⟩ := hsep_crit_all Ncrit
      refine ⟨min dV dc, lt_min hdV hdc,
        fun y hy w hw ↦ le_trans (min_le_left _ _) (hV_sep y hy w hw),
        fun y hy c hc m _ ↦ ?_⟩
      by_cases hm_lt : m < Ncrit
      · rcases (h.deriv_F_eq_zero_iff c).mp hc with hc_ym | hc_yp
        · rw [hc_ym]; exact le_trans (min_le_right _ _) (hcrit_fin m hm_lt y hy).2
        · rw [hc_yp]; exact le_trans (min_le_right _ _) (hcrit_fin m hm_lt y hy).1
      · have hm_ge : Ncrit ≤ m := not_lt.mp hm_lt
        rcases (h.deriv_F_eq_zero_iff c).mp hc with hc_ym | hc_yp
        · rw [hc_ym]
          exact le_trans (min_le_left _ _)
            (hV_sep y hy (F^[m] yMinus) (hNm m (le_trans (le_max_right _ _) hm_ge)))
        · rw [hc_yp]
          exact le_trans (min_le_left _ _)
            (hV_sep y hy (F^[m] yPlus) (hNp m (le_trans (le_max_left _ _) hm_ge)))
    · refine ⟨1, zero_lt_one, fun y hy ↦ absurd ⟨y, hy⟩ hKne, fun y hy ↦ absurd ⟨y, hy⟩ hKne⟩
  obtain ⟨d₀, hd₀, hKV_sep, hKcrit_sep⟩ := hsep_exists
  have hU_compl_null : volume Uᶜ = 0 :=
    h.neg_schwarzian.measure_compl_basin_eq_zero h.abs_F_sub_self_le_one h.mapsTo_Icc
      (fun _ hx ↦ h.left_trapping hx) (fun _ hx ↦ h.right_trapping hx)
      hU_open hU_fwd hU_bwd hcrit_U hd₀ hU_enter hKV_sep hKcrit_sep
  refine ⟨hU_compl_null, ?_⟩
  rwa [ae_iff]

/-- **Lemma 3.1 (`le`, immediate basin of critical points)**: for every $F \in \mathfrak{F}$,
both critical points $y_+$ and $y_-$ lie in the immediate basin of attraction of the attracting
period-$n$ orbit $\{z, F(z), \dots, F^{n-1}(z)\}$, i.e., in the connected components of the basin
containing points of the periodic orbit (`rotation-arXiv.tex:331-332`). -/
theorem critical_pts_mem_immediate_basin
    (h : IsRotationMimickingMap k n g yMinus yPlus ε) :
    let F := intervalMap ((k : ℝ) / (n : ℝ)) g
    ∃ z : ℝ,
      IsAttractingLapOrbit k n g yMinus yPlus z ∧
      let basin : Set ℝ :=
        {x : ℝ | ∃ j < n, Tendsto (fun m : ℕ ↦ F^[m * n] x) atTop (𝓝 (F^[j] z))}
      yPlus ∈ connectedComponentIn basin z ∧
      ∃ j < n, yMinus ∈ connectedComponentIn basin (F^[j] z) := by
  intro F
  have hn_pos : 0 < n := lt_trans h.k_pos h.k_lt_n
  obtain ⟨v, z, hyp_lt, hv_gt, hz_Ioo, hlap_props, _, _, hz_fix, _, hz_dpos, hz_dlt1,
    hz_min_per, hz_orbit_bounds, hconv_images, _, hyMinus_basin⟩ :=
    h.lemma_3_1_attracting_periodic_orbit
  have hyp_lt_v : yPlus < v := hyp_lt.trans hv_gt
  let basin : Set ℝ :=
    {x : ℝ | ∃ j < n, Tendsto (fun m : ℕ ↦ F^[m * n] x) atTop (𝓝 (F^[j] z))}
  have hIcc_sub_comp : ∀ j < n,
      Set.Icc (F^[j] yPlus) (F^[j] v) ⊆ connectedComponentIn basin (F^[j] z) := by
    intro j hj
    have hmono := (hlap_props j (by omega)).1
    have hzj_mem : F^[j] z ∈ Set.Icc (F^[j] yPlus) (F^[j] v) :=
      ⟨hmono.monotoneOn (left_mem_Icc.mpr hyp_lt_v.le) (Ioo_subset_Icc_self hz_Ioo)
        hz_Ioo.1.le,
       hmono.monotoneOn (Ioo_subset_Icc_self hz_Ioo) (right_mem_Icc.mpr hyp_lt_v.le)
        hz_Ioo.2.le⟩
    have hsub_basin : Set.Icc (F^[j] yPlus) (F^[j] v) ⊆ basin :=
      fun w hw ↦ ⟨j, hj, hconv_images j hj w hw⟩
    exact isPreconnected_Icc.subset_connectedComponentIn hzj_mem hsub_basin
  have hyp_in_comp : yPlus ∈ connectedComponentIn basin z := by
    have h0 := hIcc_sub_comp 0 hn_pos
    simp only [Function.iterate_zero_apply] at h0
    exact h0 (left_mem_Icc.mpr hyp_lt_v.le)
  have hym_in_comp : ∃ j < n, yMinus ∈ connectedComponentIn basin (F^[j] z) := by
    rcases Set.mem_iUnion.mp hyMinus_basin with ⟨j, hj⟩
    rcases Set.mem_iUnion.mp hj with ⟨hj_lt, hy_mem⟩
    exact ⟨j, hj_lt, hIcc_sub_comp j hj_lt hy_mem⟩
  exact ⟨z, ⟨(hz_orbit_bounds 0 hn_pos).1, hz_fix, hz_dpos, hz_dlt1, hz_min_per,
    hz_orbit_bounds⟩, hyp_in_comp, hym_in_comp⟩

/-- **Lemma 3.2 (`lee`)**: for every $F \in \mathfrak{F}$, the attracting periodic orbit of
minimal period $n$ from Lemma 3.1 attracts trajectories of Lebesgue almost all points of
$\mathbb{R}$. -/
theorem lemma_3_2_attracting_periodic_orbit_ae
    (h : IsRotationMimickingMap k n g yMinus yPlus ε) :
    let F := intervalMap ((k : ℝ) / (n : ℝ)) g
    ∃ z : ℝ,
      IsAttractingLapOrbit k n g yMinus yPlus z ∧
      volume {x : ℝ |
        ¬ ∃ j < n, Tendsto (fun m : ℕ ↦ F^[m * n] x) atTop (𝓝 (F^[j] z))} = 0 ∧
      ∀ᵐ x ∂volume, ∃ j < n, Tendsto (fun m : ℕ ↦ F^[m * n] x) atTop (𝓝 (F^[j] z)) := by
  intro F
  have hn_ge1 : 1 ≤ n := lt_trans h.k_pos h.k_lt_n
  obtain ⟨_, z, hyp_lt, hv_gt, hz_Ioo, hlap_props, _, hFn_dIcc, hz_fix, _, hz_dpos, hz_dlt1,
    hz_min_per, hz_orbit_bounds, hconv_images, hyPlus_basin, hyMinus_basin⟩ :=
    h.lemma_3_1_attracting_periodic_orbit
  obtain ⟨hvol, hae⟩ := h.ae_attracted_of_periodic_witness hyp_lt hv_gt hz_Ioo hlap_props
    hFn_dIcc hz_fix hconv_images hyPlus_basin hyMinus_basin
  exact ⟨z, ⟨(hz_orbit_bounds 0 hn_ge1).1, hz_fix, hz_dpos, hz_dlt1, hz_min_per,
    hz_orbit_bounds⟩, hvol, hae⟩

private lemma tendsto_infDist_orbit_of_subseq {f : ℝ → ℝ} (hf : Continuous f)
    {n : ℕ} (hn_pos : 0 < n) {z x : ℝ} (hz_fix : f^[n] z = z)
    (hsub : ∃ j < n, Tendsto (fun q : ℕ ↦ f^[q * n] x) atTop (𝓝 (f^[j] z))) :
    Tendsto (fun m : ℕ ↦ Metric.infDist (f^[m] x) ((fun i ↦ f^[i] z) '' Set.Iio n))
      atTop (𝓝 0) := by
  rcases hsub with ⟨j, _, hj_tend⟩
  let O : Set ℝ := (fun i ↦ f^[i] z) '' Set.Iio n
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hbranch : ∀ r : Fin n,
      ∃ Qr : ℕ, ∀ q ≥ Qr, dist (f^[q * n + r.1] x) (f^[(r.1 + j) % n] z) < ε := by
    intro r
    have hcont : ContinuousAt (f^[r.1]) (f^[j] z) := (hf.iterate r.1).continuousAt
    have horb : f^[r.1] (f^[j] z) = f^[(r.1 + j) % n] z := by
      rw [← Function.iterate_add_apply]
      conv_lhs =>
        rw [← Nat.mod_add_div (r.1 + j) n, Function.iterate_add_apply,
          Function.iterate_mul, Function.iterate_fixed hz_fix]
    have htend : Tendsto (fun q : ℕ ↦ f^[q * n + r.1] x) atTop (𝓝 (f^[(r.1 + j) % n] z)) := by
      rw [← horb]
      refine (hcont.tendsto.comp hj_tend).congr fun q ↦ ?_
      dsimp only [Function.comp_apply]
      rw [← Function.iterate_add_apply, add_comm]
    exact (Metric.tendsto_atTop.mp htend) ε hε
  choose Q hQ using hbranch
  let N₀ : ℕ := Finset.univ.sup Q
  refine ⟨N₀ * n, fun m hm ↦ ?_⟩
  let q : ℕ := m / n
  let r : Fin n := ⟨m % n, Nat.mod_lt m hn_pos⟩
  have hq_ge : Q r ≤ q :=
    le_trans (Finset.le_sup (Finset.mem_univ r)) ((Nat.le_div_iff_mul_le hn_pos).mpr hm)
  have hm_eq : q * n + r.1 = m := Nat.div_add_mod' m n
  have hdist : dist (f^[m] x) (f^[(r.1 + j) % n] z) < ε := hm_eq ▸ hQ r q hq_ge
  have hmem_O : f^[(r.1 + j) % n] z ∈ O := Set.mem_image_of_mem _ (Nat.mod_lt _ hn_pos)
  have hinf_le : Metric.infDist (f^[m] x) O ≤ dist (f^[m] x) (f^[(r.1 + j) % n] z) :=
    Metric.infDist_le_dist_of_mem hmem_O
  rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg]
  exact lt_of_le_of_lt hinf_le hdist

/-- **Lemma 3.2 (`lee`, full trajectory distance convergence)**: for every $F \in \mathfrak{F}$
and Lebesgue almost every $x \in \mathbb{R}$, the full forward trajectory $F^m(x)$ approaches the
attracting period-$n$ orbit $\{z, F(z), \dots, F^{n-1}(z)\}$ in distance as $m \to \infty$
(`rotation-arXiv.tex:390-391`). -/
theorem lemma_3_2_full_trajectory_ae
    (h : IsRotationMimickingMap k n g yMinus yPlus ε) :
    let F := intervalMap ((k : ℝ) / (n : ℝ)) g
    ∃ z : ℝ,
      IsAttractingLapOrbit k n g yMinus yPlus z ∧
      volume {x : ℝ | ¬ Tendsto (fun m : ℕ ↦
        Metric.infDist (F^[m] x) ((fun j ↦ F^[j] z) '' Set.Iio n)) atTop (𝓝 0)} = 0 ∧
      ∀ᵐ x ∂volume, Tendsto (fun m : ℕ ↦
        Metric.infDist (F^[m] x) ((fun j ↦ F^[j] z) '' Set.Iio n)) atTop (𝓝 0) := by
  intro F
  have hn_pos : 0 < n := lt_trans h.k_pos h.k_lt_n
  obtain ⟨z, hz_orb, _, hae⟩ := h.lemma_3_2_attracting_periodic_orbit_ae
  have hae_full : ∀ᵐ x ∂volume, Tendsto (fun m : ℕ ↦
      Metric.infDist (F^[m] x) ((fun j ↦ F^[j] z) '' Set.Iio n)) atTop (𝓝 0) :=
    hae.mono fun x hx ↦ tendsto_infDist_orbit_of_subseq h.continuous_F hn_pos hz_orb.2.1 hx
  exact ⟨z, hz_orb, ae_iff.mp hae_full, hae_full⟩

end IsRotationMimickingMap

/-- For a continuous map $F : \mathbb{R} \to \mathbb{R}$ and a periodic point $z$ of minimal
period $n \ge 1$, the subsequence basin of attraction agrees with the full-trajectory
distance-to-orbit basin. -/
theorem subseqBasin_eq_orbitBasin {F : ℝ → ℝ} (hF : Continuous F) {n : ℕ} (hn : 0 < n)
    {z : ℝ} (hz_fix : F^[n] z = z) (hz_min : ∀ i : ℕ, 1 ≤ i → i < n → F^[i] z ≠ z) :
    {x : ℝ | ∃ j < n, Tendsto (fun m : ℕ ↦ F^[m * n] x) atTop (𝓝 (F^[j] z))} =
      {x : ℝ | Tendsto (fun m : ℕ ↦
        Metric.infDist (F^[m] x) ((fun j ↦ F^[j] z) '' Set.Iio n)) atTop (𝓝 0)} := by
  ext x
  refine ⟨fun hx ↦ IsRotationMimickingMap.tendsto_infDist_orbit_of_subseq hF hn hz_fix hx,
    fun htend ↦ ?_⟩
  let O : Set ℝ := (fun j ↦ F^[j] z) '' Set.Iio n
  have hO_ne : O.Nonempty := ⟨z, 0, hn, rfl⟩
  have hpair : ∀ i < n, ∀ j < n, i ≠ j → F^[i] z ≠ F^[j] z := by
    suffices hlt : ∀ i j : ℕ, i < j → j < n → F^[i] z ≠ F^[j] z by
      intro i hi j hj hij heq
      rcases lt_trichotomy i j with hij_lt | rfl | hji_lt
      · exact hlt i j hij_lt hj heq
      · exact hij rfl
      · exact hlt j i hji_lt hi heq.symm
    intro i j hij hj heq
    have heq' := congrArg (F^[n - j]) heq
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply] at heq'
    have hnj : n - j + j = n := Nat.sub_add_cancel hj.le
    rw [hnj, hz_fix] at heq'
    exact hz_min (n - j + i) (by omega) (by omega) heq'
  by_cases hn1 : n = 1
  · subst hn1
    refine ⟨0, Nat.zero_lt_one, ?_⟩
    have hO_eq : ((fun j ↦ F^[j] z) '' Set.Iio 1) = {z} := by
      ext y
      simp only [Set.mem_image, Set.mem_Iio, Nat.lt_one_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨j, hj, rfl⟩
        rw [hj]
        rfl
      · rintro rfl
        exact ⟨0, rfl, rfl⟩
    simp only [mul_one, Function.iterate_zero_apply]
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp htend ε hε
    refine ⟨M, fun m hm ↦ ?_⟩
    have hmem := hM m hm
    change dist (Metric.infDist (F^[m] x) ((fun j ↦ F^[j] z) '' Set.Iio 1)) 0 < ε at hmem
    rwa [hO_eq, Metric.infDist_singleton, Real.dist_eq, sub_zero,
      abs_of_nonneg dist_nonneg] at hmem
  have hn2 : 2 ≤ n := by omega
  let P : Finset (Fin n × Fin n) := (Finset.univ : Finset (Fin n)).offDiag
  have hP_ne : P.Nonempty := by
    refine ⟨(⟨0, hn⟩, ⟨1, by omega⟩),
      Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, ?_⟩⟩
    intro heq
    have h01 : (0 : ℕ) = 1 := congrArg Fin.val heq
    omega
  let d : ℝ := P.inf' hP_ne (fun p ↦ dist (F^[p.1.1] z) (F^[p.2.1] z))
  have hd_pos : 0 < d := by
    rw [Finset.lt_inf'_iff]
    intro p hp
    rw [Finset.mem_offDiag] at hp
    have hne_val : p.1.1 ≠ p.2.1 := fun hval ↦ hp.2.2 (Fin.ext hval)
    exact dist_pos.mpr (hpair p.1.1 p.1.2 p.2.1 p.2.2 hne_val)
  have hd_le : ∀ i j : Fin n, i ≠ j → d ≤ dist (F^[i.1] z) (F^[j.1] z) := by
    intro i j hij
    have hij_mem : (i, j) ∈ P :=
      Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hij⟩
    exact (Finset.inf'_le_iff hP_ne).mpr ⟨(i, j), hij_mem, le_rfl⟩
  have hcont_fin : ∀ j : Fin n, ∃ δj > 0,
      ∀ y : ℝ, dist y (F^[j.1] z) < δj → dist (F y) (F (F^[j.1] z)) < d / 3 := by
    intro j
    obtain ⟨δj, hδj_pos, hδj⟩ :=
      (Metric.continuousAt_iff.mp hF.continuousAt) (d / 3) (div_pos hd_pos (by norm_num))
    exact ⟨δj, hδj_pos, fun y hy ↦ hδj hy⟩
  choose δ hδ_pos hδ_spec using hcont_fin
  have huniv_ne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  let δmin : ℝ := (Finset.univ : Finset (Fin n)).inf' huniv_ne δ
  have hδmin_pos : 0 < δmin := by
    rw [Finset.lt_inf'_iff]
    intro j _
    exact hδ_pos j
  have hδmin_le : ∀ j : Fin n, δmin ≤ δ j := fun j ↦
    (Finset.inf'_le_iff huniv_ne).mpr ⟨j, Finset.mem_univ j, le_rfl⟩
  let r : ℝ := min (d / 3) δmin
  have hr_pos : 0 < r := lt_min (div_pos hd_pos (by norm_num)) hδmin_pos
  have hinf_lt : ∀ m : ℕ, ∀ ε' : ℝ,
      Metric.infDist (F^[m] x) O < ε' → ∃ j : Fin n, dist (F^[m] x) (F^[j.1] z) < ε' := by
    intro m ε' hm
    obtain ⟨y, hyO, hy_dist⟩ := (Metric.infDist_lt_iff hO_ne).mp hm
    rcases hyO with ⟨j, hj, rfl⟩
    exact ⟨⟨j, hj⟩, hy_dist⟩
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp htend r hr_pos
  have hM_inf : ∀ m ≥ M, Metric.infDist (F^[m] x) O < r := by
    intro m hm
    have hdist := hM m hm
    change dist (Metric.infDist (F^[m] x) O) 0 < r at hdist
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg] at hdist
  obtain ⟨j₀, hj₀⟩ := hinf_lt M r (hM_inf M le_rfl)
  have hiter_mod : ∀ a : ℕ, F^[a] z = F^[a % n] z := by
    intro a
    conv_lhs =>
      rw [← Nat.div_add_mod a n, add_comm (n * (a / n)) (a % n),
        Function.iterate_add_apply, Function.iterate_mul,
        Function.iterate_fixed hz_fix (a / n)]
  have ht_ind : ∀ t : ℕ, dist (F^[M + t] x) (F^[(j₀.1 + t) % n] z) < r := by
    intro t
    induction t with
    | zero =>
      rw [add_zero, add_zero, Nat.mod_eq_of_lt j₀.2]
      exact hj₀
    | succ t ih =>
      let j : Fin n := ⟨(j₀.1 + t) % n, Nat.mod_lt _ hn⟩
      let j1 : Fin n := ⟨(j₀.1 + (t + 1)) % n, Nat.mod_lt _ hn⟩
      have hlt_δ : dist (F^[M + t] x) (F^[j.1] z) < δ j :=
        lt_of_lt_of_le ih (le_trans (min_le_right _ _) (hδmin_le j))
      have hdist_F : dist (F (F^[M + t] x)) (F (F^[j.1] z)) < d / 3 :=
        hδ_spec j (F^[M + t] x) hlt_δ
      have hFj : F (F^[j.1] z) = F^[j1.1] z := by
        change F (F^[(j₀.1 + t) % n] z) = F^[(j₀.1 + (t + 1)) % n] z
        rw [← hiter_mod (j₀.1 + t), ← Function.iterate_succ_apply' F (j₀.1 + t) z,
          Nat.succ_eq_add_one, add_assoc, hiter_mod (j₀.1 + (t + 1))]
      have hFx : F (F^[M + t] x) = F^[M + (t + 1)] x := by
        rw [← Function.iterate_succ_apply' F (M + t) x, Nat.succ_eq_add_one, add_assoc]
      have hdist_d3 : dist (F^[M + (t + 1)] x) (F^[j1.1] z) < d / 3 := by
        rw [hFx, hFj] at hdist_F
        exact hdist_F
      have hM_le : M ≤ M + (t + 1) := Nat.le_add_right M (t + 1)
      obtain ⟨j', hj'⟩ := hinf_lt (M + (t + 1)) r (hM_inf (M + (t + 1)) hM_le)
      have hj'_eq : j' = j1 := by
        by_contra hne
        have hd_le_tri : d ≤ dist (F^[j1.1] z) (F^[j'.1] z) :=
          hd_le j1 j' (Ne.symm hne)
        have htri : dist (F^[j1.1] z) (F^[j'.1] z) ≤
            dist (F^[j1.1] z) (F^[M + (t + 1)] x) +
              dist (F^[M + (t + 1)] x) (F^[j'.1] z) :=
          dist_triangle _ _ _
        rw [dist_comm (F^[j1.1] z) (F^[M + (t + 1)] x)] at htri
        have hr_le : r ≤ d / 3 := min_le_left _ _
        linarith
      change dist (F^[M + (t + 1)] x) (F^[j1.1] z) < r
      rwa [hj'_eq] at hj'
  let jStar : Fin n := ⟨(j₀.1 + (n - M % n)) % n, Nat.mod_lt _ hn⟩
  refine ⟨jStar.1, jStar.2, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  let ε' : ℝ := min ε r
  have hε'_pos : 0 < ε' := lt_min hε hr_pos
  obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp htend ε' hε'_pos
  have hadd_mul_mod : ∀ a b : ℕ, (a + b * n) % n = a % n := by
    intro a b
    rw [Nat.add_mod, Nat.mul_mod, Nat.mod_self, mul_zero, Nat.zero_mod, add_zero, Nat.mod_mod]
  have hM_comp : M + (n - M % n) = (M / n + 1) * n := by
    have hdiv : n * (M / n) + M % n = M := Nat.div_add_mod M n
    have hsub : M % n + (n - M % n) = n := Nat.add_sub_of_le (Nat.mod_lt M hn).le
    calc M + (n - M % n)
        = n * (M / n) + (M % n + (n - M % n)) := by omega
      _ = n * (M / n) + n := by rw [hsub]
      _ = (M / n + 1) * n := by ring
  refine ⟨max M M₀, fun q hq ↦ ?_⟩
  have hq_le_qn : q ≤ q * n := by
    calc q = q * 1 := (mul_one q).symm
      _ ≤ q * n := Nat.mul_le_mul_left q hn
  have hM_le_qn : M ≤ q * n := le_trans (le_max_left M M₀) (le_trans hq hq_le_qn)
  have hM0_le_qn : M₀ ≤ q * n := le_trans (le_max_right M M₀) (le_trans hq hq_le_qn)
  let t : ℕ := q * n - M
  have ht_mod : (j₀.1 + t) % n = jStar.1 := by
    have htM : t + M = q * n := Nat.sub_add_cancel hM_le_qn
    have h1 : (j₀.1 + t + (M + (n - M % n))) % n = (j₀.1 + t) % n := by
      rw [hM_comp, hadd_mul_mod]
    have h2 : (j₀.1 + t + (M + (n - M % n))) % n = (j₀.1 + (n - M % n)) % n := by
      have hassoc : j₀.1 + t + (M + (n - M % n)) = j₀.1 + (n - M % n) + q * n := by omega
      rw [hassoc, hadd_mul_mod]
    exact h1.symm.trans h2
  have hdist_r : dist (F^[q * n] x) (F^[jStar.1] z) < r := by
    have h := ht_ind t
    rwa [Nat.add_sub_of_le hM_le_qn, ht_mod] at h
  have hinf_ε' : Metric.infDist (F^[q * n] x) O < ε' := by
    have h := hM₀ (q * n) hM0_le_qn
    change dist (Metric.infDist (F^[q * n] x) O) 0 < ε' at h
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg] at h
  obtain ⟨j', hj'⟩ := hinf_lt (q * n) ε' hinf_ε'
  have hj'_eq : j' = jStar := by
    by_contra hne
    have hd_le_tri : d ≤ dist (F^[jStar.1] z) (F^[j'.1] z) :=
      hd_le jStar j' (Ne.symm hne)
    have htri : dist (F^[jStar.1] z) (F^[j'.1] z) ≤
        dist (F^[jStar.1] z) (F^[q * n] x) + dist (F^[q * n] x) (F^[j'.1] z) :=
      dist_triangle _ _ _
    rw [dist_comm (F^[jStar.1] z) (F^[q * n] x)] at htri
    have hr_le : r ≤ d / 3 := min_le_left _ _
    have hε'_le : ε' ≤ r := min_le_right _ _
    linarith
  have hdist_ε' : dist (F^[q * n] x) (F^[jStar.1] z) < ε' := hj'_eq ▸ hj'
  exact lt_of_lt_of_le hdist_ε' (min_le_left ε r)

namespace IsRotationMimickingMap

/-- **Lemma 3.1 (`le`, immediate orbit-basin version)**: for every $F \in \mathfrak{F}$, both
critical points $y_+$ and $y_-$ lie in the connected components of the full-trajectory orbit basin
containing points of the attracting period-$n$ orbit $\{z, F(z), \dots, F^{n-1}(z)\}$. -/
theorem critical_pts_mem_immediate_orbit_basin
    {k n : ℕ} {g : ℝ → ℝ} {yMinus yPlus ε : ℝ}
    (h : IsRotationMimickingMap k n g yMinus yPlus ε) :
    let F := intervalMap ((k : ℝ) / (n : ℝ)) g
    ∃ z : ℝ,
      IsAttractingLapOrbit k n g yMinus yPlus z ∧
      let orbitBasin : Set ℝ :=
        {x : ℝ | Tendsto (fun m : ℕ ↦
          Metric.infDist (F^[m] x) ((fun j ↦ F^[j] z) '' Set.Iio n)) atTop (𝓝 0)}
      yPlus ∈ connectedComponentIn orbitBasin z ∧
      ∃ j < n, yMinus ∈ connectedComponentIn orbitBasin (F^[j] z) := by
  intro F
  have hn_pos : 0 < n := lt_trans h.k_pos h.k_lt_n
  obtain ⟨z, hz_orb, hyp, hym⟩ := h.critical_pts_mem_immediate_basin
  have heq := subseqBasin_eq_orbitBasin h.continuous_F hn_pos hz_orb.2.1 hz_orb.2.2.2.2.1
  refine ⟨z, hz_orb, ?_⟩
  dsimp only at hyp hym ⊢
  rw [heq] at hyp hym
  exact ⟨hyp, hym⟩

end IsRotationMimickingMap

end Papers.arxiv_2411_01495
