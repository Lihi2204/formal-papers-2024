module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jesús F. Espinoza, Cynthia G. Esquer-Pérez,
   "Intersection properties of finite disk collections", arXiv:2401.05661,
   https://arxiv.org/abs/2401.05661. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_05661.Defs
public import Papers.arxiv_2401_05661.SphereSystems

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Radon
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Vietoris-Rips and Čech Systems, Scales, and Algorithms (Section 3)

Formalization of Section 3 (`main.tex:430-594`) of
"Intersection properties of finite disk collections" (`arXiv:2401.05661`):

- **Section 3 properties** (`main.tex:442-453`): attainment and characterizations of the
  Vietoris-Rips scale `ν_M` and Čech scale `μ_M`, closed-form formula
  `ν_M = max_{i < j} ‖c_i - c_j‖ / (r_i + r_j)`, and coincidence `ν_M = μ_M` for `m ≤ 2`.
- **Remark 8** (`Remark:unique-point`, `main.tex:457-460`,
  `DiskSystem.cechScale_intersection_unique`): the `μ_M`-rescaled system intersects in a unique
  point.
- **Helly reduction** (`main.tex:87, 485`, `DiskSystem.isCech_iff_subsystems_card_eq`):
  for `m ≥ d + 1`, `M` is a Čech system iff every `(d + 1)`-disk subsystem is a Čech system.
- **Lemma 9** (`Lemma:VR-generalized`, `main.tex:464-467`,
  `DiskSystem.generalized_vietoris_rips`): every Vietoris-Rips system rescaled by
  `√(2d / (d + 1))` is a Čech system, proved via Helly's theorem and weighted Jung's inequality.
- **Corollary 10** (`Corollary:Cech-system`, `main.tex:471-474`):
  - `DiskSystem.cechScale_bounds`: `ν_M ≤ μ_M ≤ √(2d / (d + 1)) ν_M`.
  - `DiskSystem.isScaledCech_sqrt_mul_ripsScale`: `M_{√(2d / (d + 1)) ν_M}` is a Čech system.
  - `DiskSystem.isCech_of_sqrt_mul_ripsScale_le_one`: sharp repair of the final sentence
    (`√(2d / (d + 1)) ν_M ≤ 1 → M` is a Čech system).
  - `corollary_cech_system_last_sentence_counterexample`: compiling counterexample to the literal
    final sentence claiming `M_{ν_M}` is a Čech system (documented in `README.md`
    `## Formalization Notes`).
- **Algorithm 1 & Theorem 11** (`Subsection:Cech.system`, `main.tex:489-522`,
  `DiskSystem.cechSystemAlgo` and `DiskSystem.isCech_iff_cechSystemAlgo`).
- **Algorithm 2** (`Section:cech.scale`, `main.tex:531-554`, `DiskSystem.cechScaleBisect` and
  `DiskSystem.cechScaleBisect_spec`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2401_05661

namespace DiskSystem

variable {d m : ℕ}

/-! ### Properties of the Vietoris-Rips scale `ν_M` and Čech scale `μ_M` (`main.tex:442-453`) -/

private lemma exists_isScaledCech (M : DiskSystem d m) (hm : 0 < m) :
    ∃ t : ℝ, M.IsScaledCech t := by
  let i₀ : Fin m := ⟨0, hm⟩
  let t : ℝ := Finset.univ.sup' ⟨i₀, Finset.mem_univ i₀⟩
    (fun i : Fin m ↦ dist (0 : Euc d) (M.center i) / M.radius i)
  refine ⟨t, (M.isScaledCech_iff t).mpr ⟨?_, 0, ?_⟩⟩
  · calc
      0 ≤ dist (0 : Euc d) (M.center i₀) / M.radius i₀ :=
        div_nonneg dist_nonneg (M.radius_pos i₀).le
      _ ≤ t := Finset.le_sup' (fun i : Fin m ↦ dist (0 : Euc d) (M.center i) / M.radius i)
        (Finset.mem_univ i₀)
  · rw [mem_scaledIntersection_iff]
    intro i
    have hle : dist (0 : Euc d) (M.center i) / M.radius i ≤ t :=
      Finset.le_sup' (fun j : Fin m ↦ dist (0 : Euc d) (M.center j) / M.radius j)
        (Finset.mem_univ i)
    exact (div_le_iff₀ (M.radius_pos i)).mp hle

private lemma bddBelow_isScaledVietorisRips (M : DiskSystem d m) :
    BddBelow {t : ℝ | M.IsScaledVietorisRips t} :=
  ⟨0, fun t ht ↦ ((M.isScaledVietorisRips_iff t).mp ht).1⟩

private lemma bddBelow_isScaledCech (M : DiskSystem d m) :
    BddBelow {t : ℝ | M.IsScaledCech t} :=
  ⟨0, fun t ht ↦ ((M.isScaledCech_iff t).mp ht).1⟩

/-- The Vietoris-Rips scale `ν_M` is nonnegative. -/
theorem ripsScale_nonneg (M : DiskSystem d m) (hm : 0 < m) : 0 ≤ M.ripsScale := by
  obtain ⟨t, ht⟩ := M.exists_isScaledCech hm
  rw [M.ripsScale_eq_sInf]
  exact le_csInf ⟨t, isScaledCech_imp_isScaledVietorisRips ht⟩
    fun s hs ↦ ((M.isScaledVietorisRips_iff s).mp hs).1

/-- The Čech scale `μ_M` is nonnegative. -/
theorem cechScale_nonneg (M : DiskSystem d m) (hm : 0 < m) : 0 ≤ M.cechScale := by
  obtain ⟨t, ht⟩ := M.exists_isScaledCech hm
  rw [M.cechScale_eq_sInf]
  exact le_csInf ⟨t, ht⟩ fun s hs ↦ ((M.isScaledCech_iff s).mp hs).1

/-- Closed-form pairwise maximum formula for the Vietoris-Rips scale (`main.tex:451`). -/
theorem ripsScale_eq_sup (M : DiskSystem d m) (hm : 0 < m) :
    M.ripsScale =
      (Finset.univ : Finset (Fin m × Fin m)).sup'
        ⟨(⟨0, hm⟩, ⟨0, hm⟩), Finset.mem_univ _⟩
        (fun p ↦ dist (M.center p.1) (M.center p.2) / (M.radius p.1 + M.radius p.2)) := by
  let i₀ : Fin m := ⟨0, hm⟩
  let S := (Finset.univ : Finset (Fin m × Fin m)).sup' ⟨(i₀, i₀), Finset.mem_univ _⟩
    (fun p ↦ dist (M.center p.1) (M.center p.2) / (M.radius p.1 + M.radius p.2))
  have hS_nonneg : 0 ≤ S := by
    calc
      0 = dist (M.center i₀) (M.center i₀) / (M.radius i₀ + M.radius i₀) := by simp
      _ ≤ S := Finset.le_sup'
        (fun p : Fin m × Fin m ↦ dist (M.center p.1) (M.center p.2) / (M.radius p.1 + M.radius p.2))
        (Finset.mem_univ (i₀, i₀))
  have hS_vr : M.IsScaledVietorisRips S := by
    rw [isScaledVietorisRips_iff]
    refine ⟨hS_nonneg, fun i j ↦ ?_⟩
    have hrad : 0 < M.radius i + M.radius j := add_pos (M.radius_pos i) (M.radius_pos j)
    have hle : dist (M.center i) (M.center j) / (M.radius i + M.radius j) ≤ S :=
      Finset.le_sup'
        (fun p : Fin m × Fin m ↦ dist (M.center p.1) (M.center p.2) / (M.radius p.1 + M.radius p.2))
        (Finset.mem_univ (i, j))
    exact (div_le_iff₀ hrad).mp hle
  rw [M.ripsScale_eq_sInf]
  refine le_antisymm ?_ ?_
  · exact csInf_le M.bddBelow_isScaledVietorisRips hS_vr
  · refine le_csInf ⟨S, hS_vr⟩ ?_
    intro t ht
    rw [Set.mem_ofPred_eq, isScaledVietorisRips_iff] at ht
    refine Finset.sup'_le _ _ ?_
    rintro ⟨i, j⟩ _
    have hrad : 0 < M.radius i + M.radius j := add_pos (M.radius_pos i) (M.radius_pos j)
    exact (div_le_iff₀ hrad).mpr (ht.2 i j)

/-- Exact strict-pair formula `ν_M = max_{i < j} ‖c_i - c_j‖ / (r_i + r_j)` for `m ≥ 2`
(`main.tex:451`). -/
theorem ripsScale_eq_sup_lt (M : DiskSystem d m) (hm : 2 ≤ m) :
    let pairs := (Finset.univ : Finset (Fin m × Fin m)).filter fun p ↦ p.1 < p.2
    have hne : pairs.Nonempty :=
      ⟨(⟨0, by omega⟩, ⟨1, by omega⟩),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.mk_lt_mk.mpr Nat.zero_lt_one⟩⟩
    M.ripsScale =
      pairs.sup' hne
        (fun p ↦ dist (M.center p.1) (M.center p.2) / (M.radius p.1 + M.radius p.2)) := by
  intro pairs hne
  let f : Fin m × Fin m → ℝ :=
    fun p ↦ dist (M.center p.1) (M.center p.2) / (M.radius p.1 + M.radius p.2)
  rw [M.ripsScale_eq_sup (by omega)]
  change Finset.univ.sup' _ f = pairs.sup' hne f
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ ?_
    rintro ⟨i, j⟩ _
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact Finset.le_sup' f (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩)
    · let p₀ : Fin m × Fin m := (⟨0, by omega⟩, ⟨1, by omega⟩)
      have hp₀ : p₀ ∈ pairs :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.mk_lt_mk.mpr Nat.zero_lt_one⟩
      calc
        f (i, i) = 0 := by simp [f]
        _ ≤ f p₀ :=
          div_nonneg dist_nonneg (add_pos (M.radius_pos p₀.1) (M.radius_pos p₀.2)).le
        _ ≤ pairs.sup' hne f := Finset.le_sup' f hp₀
    · have heq : f (i, j) = f (j, i) := by
        dsimp [f]
        rw [dist_comm, add_comm]
      rw [heq]
      exact Finset.le_sup' f (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji⟩)
  · refine Finset.sup'_le _ _ ?_
    intro p _
    exact Finset.le_sup' f (Finset.mem_univ p)

/-- The infimum `ν_M` is attained: `M_{ν_M}` is a Vietoris-Rips system. -/
theorem isScaledVietorisRips_ripsScale (M : DiskSystem d m) (hm : 0 < m) :
    M.IsScaledVietorisRips M.ripsScale := by
  rw [M.ripsScale_eq_sup hm, isScaledVietorisRips_iff]
  refine ⟨?_, fun i j ↦ ?_⟩
  · let i₀ : Fin m := ⟨0, hm⟩
    calc
      0 = dist (M.center i₀) (M.center i₀) / (M.radius i₀ + M.radius i₀) := by simp
      _ ≤ _ := Finset.le_sup'
        (fun p : Fin m × Fin m ↦ dist (M.center p.1) (M.center p.2) / (M.radius p.1 + M.radius p.2))
        (Finset.mem_univ (i₀, i₀))
  · have hrad : 0 < M.radius i + M.radius j := add_pos (M.radius_pos i) (M.radius_pos j)
    exact (div_le_iff₀ hrad).mp (Finset.le_sup'
      (fun p : Fin m × Fin m ↦ dist (M.center p.1) (M.center p.2) / (M.radius p.1 + M.radius p.2))
      (Finset.mem_univ (i, j)))

/-- `M_t` is a Vietoris-Rips system iff `ν_M ≤ t`. -/
theorem isScaledVietorisRips_iff_ripsScale_le (M : DiskSystem d m) (hm : 0 < m) (t : ℝ) :
    M.IsScaledVietorisRips t ↔ M.ripsScale ≤ t := by
  rw [M.ripsScale_eq_sInf]
  exact ⟨fun ht ↦ csInf_le M.bddBelow_isScaledVietorisRips ht,
    fun hle ↦ isScaledVietorisRips_mono (M.ripsScale_eq_sInf ▸ M.isScaledVietorisRips_ripsScale hm)
      hle⟩

/-- `M` is a Vietoris-Rips system iff `ν_M ≤ 1` (`main.tex:448`). -/
theorem isVietorisRips_iff_ripsScale_le_one (M : DiskSystem d m) (hm : 0 < m) :
    M.IsVietorisRipsSystem ↔ M.ripsScale ≤ 1 := by
  rw [← isScaledVietorisRips_one_iff, M.isScaledVietorisRips_iff_ripsScale_le hm]

/-- When `ν_M > 0`, the rescaled system `M_{ν_M}` has Vietoris-Rips scale `1` (`main.tex:448`). -/
theorem ripsScale_rescale_eq_one (M : DiskSystem d m) (hm : 0 < m) (hpos : 0 < M.ripsScale) :
    (M.rescale M.ripsScale hpos).ripsScale = 1 := by
  have hle : (M.rescale M.ripsScale hpos).ripsScale ≤ 1 := by
    rw [← (M.rescale M.ripsScale hpos).isVietorisRips_iff_ripsScale_le_one hm,
      isVietorisRipsSystem_iff]
    have hvr := (M.isScaledVietorisRips_iff _).mp (M.isScaledVietorisRips_ripsScale hm)
    intro i j
    rw [(M.rescale M.ripsScale hpos).disk_inter_nonempty_iff]
    simp only [rescale_center, rescale_radius]
    linarith [hvr.2 i j]
  refine le_antisymm hle ?_
  have hvr := ((M.rescale M.ripsScale hpos).isScaledVietorisRips_iff _).mp
    ((M.rescale M.ripsScale hpos).isScaledVietorisRips_ripsScale hm)
  have hMvr : M.IsScaledVietorisRips ((M.rescale M.ripsScale hpos).ripsScale * M.ripsScale) := by
    rw [isScaledVietorisRips_iff]
    refine ⟨mul_nonneg hvr.1 hpos.le, fun i j ↦ ?_⟩
    have h := hvr.2 i j
    simp only [rescale_center, rescale_radius] at h
    linarith
  have hbound : M.ripsScale ≤ (M.rescale M.ripsScale hpos).ripsScale * M.ripsScale :=
    (M.isScaledVietorisRips_iff_ripsScale_le hm _).mp hMvr
  nlinarith

/-- The infimum `μ_M` is attained: `M_{μ_M}` is a Čech system. -/
theorem isScaledCech_cechScale (M : DiskSystem d m) (hm : 0 < m) :
    M.IsScaledCech M.cechScale := by
  have hμ_nonneg : 0 ≤ M.cechScale := M.cechScale_nonneg hm
  obtain ⟨t₀, ht₀⟩ := M.exists_isScaledCech hm
  have hseq : ∀ n : ℕ, ∃ t : ℝ, M.IsScaledCech t ∧ t < M.cechScale + 1 / ((n : ℝ) + 1) := by
    intro n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    rw [M.cechScale_eq_sInf]
    obtain ⟨t, ht_mem, ht_lt⟩ :=
      Real.lt_sInf_add_pos (s := {t : ℝ | M.IsScaledCech t}) ⟨t₀, ht₀⟩ hpos
    exact ⟨t, ht_mem, ht_lt⟩
  choose t ht_cech ht_lt using hseq
  choose x hx using fun n ↦ ((M.isScaledCech_iff (t n)).mp (ht_cech n)).2
  let i₀ : Fin m := ⟨0, hm⟩
  have hK_mem : ∀ n : ℕ,
      x n ∈ Metric.closedBall (M.center i₀) ((M.cechScale + 1) * M.radius i₀) := by
    intro n
    rw [Metric.mem_closedBall]
    have h1 : dist (x n) (M.center i₀) ≤ t n * M.radius i₀ :=
      (M.mem_scaledIntersection_iff (t n) (x n)).mp (hx n) i₀
    have h2 : t n ≤ M.cechScale + 1 := by
      have hdiv : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith
      linarith [ht_lt n]
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (M.radius_pos i₀).le)
  have hK_compact : IsCompact (Metric.closedBall (M.center i₀) ((M.cechScale + 1) * M.radius i₀)) :=
    isCompact_closedBall _ _
  obtain ⟨p, _, φ, hφ_mono, hφ_tendsto⟩ := hK_compact.tendsto_subseq hK_mem
  rw [isScaledCech_iff]
  refine ⟨hμ_nonneg, p, ?_⟩
  rw [mem_scaledIntersection_iff]
  intro i
  have hdist_tendsto : Filter.Tendsto (fun n ↦ dist (x (φ n)) (M.center i)) Filter.atTop
      (nhds (dist p (M.center i))) :=
    (continuous_id.dist continuous_const).tendsto p |>.comp hφ_tendsto
  have hrhs_tendsto : Filter.Tendsto
      (fun n ↦ (M.cechScale + 1 / ((φ n : ℝ) + 1)) * M.radius i) Filter.atTop
      (nhds (M.cechScale * M.radius i)) := by
    have h1 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((φ n : ℝ) + 1)) Filter.atTop (nhds 0) := by
      have hnat : Filter.Tendsto (fun n : ℕ ↦ ((φ n : ℝ) + 1)) Filter.atTop Filter.atTop := by
        have hcomp : Filter.Tendsto (fun n : ℕ ↦ (φ n : ℝ)) Filter.atTop Filter.atTop :=
          (tendsto_natCast_atTop_atTop).comp hφ_mono.tendsto_atTop
        exact Filter.tendsto_atTop_add_const_right Filter.atTop 1 hcomp
      exact tendsto_const_nhds.div_atTop hnat
    have h2 : Filter.Tendsto (fun n : ℕ ↦ M.cechScale + 1 / ((φ n : ℝ) + 1)) Filter.atTop
        (nhds (M.cechScale + 0)) := tendsto_const_nhds.add h1
    simpa [add_zero] using h2.mul_const (M.radius i)
  refine le_of_tendsto_of_tendsto hdist_tendsto hrhs_tendsto ?_
  refine Filter.Eventually.of_forall fun n ↦ ?_
  have h1 := (M.mem_scaledIntersection_iff (t (φ n)) (x (φ n))).mp (hx (φ n)) i
  have h2 := (ht_lt (φ n)).le
  exact h1.trans (mul_le_mul_of_nonneg_right h2 (M.radius_pos i).le)

/-- `M_t` is a Čech system iff `μ_M ≤ t`. -/
theorem isScaledCech_iff_cechScale_le (M : DiskSystem d m) (hm : 0 < m) (t : ℝ) :
    M.IsScaledCech t ↔ M.cechScale ≤ t := by
  rw [M.cechScale_eq_sInf]
  exact ⟨fun ht ↦ csInf_le M.bddBelow_isScaledCech ht,
    fun hle ↦ isScaledCech_mono (M.cechScale_eq_sInf ▸ M.isScaledCech_cechScale hm) hle⟩

/-- `M` is a Čech system iff `μ_M ≤ 1` (`main.tex:448`). -/
theorem isCech_iff_cechScale_le_one (M : DiskSystem d m) (hm : 0 < m) :
    M.IsCechSystem ↔ M.cechScale ≤ 1 := by
  rw [← isScaledCech_one_iff, M.isScaledCech_iff_cechScale_le hm]

/-- The Vietoris-Rips scale never exceeds the Čech scale (`main.tex:472`). -/
theorem ripsScale_le_cechScale (M : DiskSystem d m) (hm : 0 < m) :
    M.ripsScale ≤ M.cechScale :=
  (M.isScaledVietorisRips_iff_ripsScale_le hm M.cechScale).mp
    (isScaledCech_imp_isScaledVietorisRips (M.isScaledCech_cechScale hm))

/-- For a system of one or two disks, the Vietoris-Rips scale and Čech scale coincide
(`main.tex:452`). -/
theorem ripsScale_eq_cechScale_of_le_two (M : DiskSystem d m) (hm : 0 < m) (hm2 : m ≤ 2) :
    M.ripsScale = M.cechScale := by
  refine le_antisymm (M.ripsScale_le_cechScale hm) ?_
  rw [← M.isScaledCech_iff_cechScale_le hm, isScaledCech_iff]
  have hvr := (M.isScaledVietorisRips_iff _).mp (M.isScaledVietorisRips_ripsScale hm)
  refine ⟨hvr.1, ?_⟩
  by_cases h1 : m = 1
  · subst h1
    refine ⟨M.center 0, ?_⟩
    rw [mem_scaledIntersection_iff]
    intro i
    fin_cases i
    simp [mul_nonneg hvr.1 (M.radius_pos 0).le]
  · have h2 : m = 2 := by omega
    subst h2
    have hinter :
        (Metric.closedBall (M.center 0) (M.ripsScale * M.radius 0) ∩
          Metric.closedBall (M.center 1) (M.ripsScale * M.radius 1)).Nonempty :=
      (closedBall_inter_nonempty_iff (mul_nonneg hvr.1 (M.radius_pos 0).le)
        (mul_nonneg hvr.1 (M.radius_pos 1).le)).mpr (by linarith [hvr.2 0 1])
    obtain ⟨x, hx0, hx1⟩ := hinter
    refine ⟨x, ?_⟩
    rw [mem_scaledIntersection_iff]
    intro i
    fin_cases i
    · exact Metric.mem_closedBall.mp hx0
    · exact Metric.mem_closedBall.mp hx1

/-- **Remark 8** (`Remark:unique-point`, `main.tex:457-460`): At the Čech scale `μ_M`, the
rescaled system `M_{μ_M}` has a unique point in its intersection `⋂ D_i(c_i; μ_M r_i)`. -/
theorem cechScale_intersection_unique (M : DiskSystem d m) (hm : 0 < m) :
    ∃! x : Euc d, x ∈ M.scaledIntersection M.cechScale := by
  obtain ⟨hμ, x, hx⟩ := (M.isScaledCech_iff _).mp (M.isScaledCech_cechScale hm)
  refine ⟨x, hx, fun y hy ↦ ?_⟩
  by_contra hne
  let z : Euc d := (1 / 2 : ℝ) • (x + y)
  have hxy_pos : 0 < ‖x - y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne)))
  have hstrict : ∀ i : Fin m, dist z (M.center i) < M.cechScale * M.radius i := by
    intro i
    have hxi : ‖x - M.center i‖ ≤ M.cechScale * M.radius i := by
      simpa [dist_eq_norm] using (M.mem_scaledIntersection_iff M.cechScale x).mp hx i
    have hyi : ‖y - M.center i‖ ≤ M.cechScale * M.radius i := by
      simpa [dist_eq_norm] using (M.mem_scaledIntersection_iff M.cechScale y).mp hy i
    have hpar : ‖(x - M.center i) + (y - M.center i)‖ ^ 2 +
        ‖(x - M.center i) - (y - M.center i)‖ ^ 2 =
        2 * ‖x - M.center i‖ ^ 2 + 2 * ‖y - M.center i‖ ^ 2 := by
      rw [norm_add_sq_real (x - M.center i) (y - M.center i),
        norm_sub_sq_real (x - M.center i) (y - M.center i)]
      ring
    have hz_eq : z - M.center i = (1 / 2 : ℝ) • ((x - M.center i) + (y - M.center i)) := by
      dsimp [z]
      module
    have hdiff_eq : (x - M.center i) - (y - M.center i) = x - y := by abel
    rw [hdiff_eq] at hpar
    have hz_sq : 4 * ‖z - M.center i‖ ^ 2 =
        2 * ‖x - M.center i‖ ^ 2 + 2 * ‖y - M.center i‖ ^ 2 - ‖x - y‖ ^ 2 := by
      rw [hz_eq, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_pow]
      linarith
    have hsq_lt : ‖z - M.center i‖ ^ 2 < (M.cechScale * M.radius i) ^ 2 := by
      have hxi2 : ‖x - M.center i‖ ^ 2 ≤ (M.cechScale * M.radius i) ^ 2 := by
        nlinarith [norm_nonneg (x - M.center i), mul_nonneg hμ (M.radius_pos i).le]
      have hyi2 : ‖y - M.center i‖ ^ 2 ≤ (M.cechScale * M.radius i) ^ 2 := by
        nlinarith [norm_nonneg (y - M.center i), mul_nonneg hμ (M.radius_pos i).le]
      linarith
    rw [dist_eq_norm]
    nlinarith [norm_nonneg (z - M.center i), mul_nonneg hμ (M.radius_pos i).le]
  let i₀ : Fin m := ⟨0, hm⟩
  have hne_univ : (Finset.univ : Finset (Fin m)).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
  let t : ℝ := Finset.univ.sup' hne_univ
    (fun i : Fin m ↦ dist z (M.center i) / M.radius i)
  have ht_lt : t < M.cechScale := by
    dsimp only [t]
    rw [Finset.sup'_lt_iff]
    intro i _
    exact (div_lt_iff₀ (M.radius_pos i)).mpr (hstrict i)
  have ht_nonneg : 0 ≤ t := by
    calc
      0 ≤ dist z (M.center i₀) / M.radius i₀ := div_nonneg dist_nonneg (M.radius_pos i₀).le
      _ ≤ t := Finset.le_sup' (fun i : Fin m ↦ dist z (M.center i) / M.radius i)
        (Finset.mem_univ i₀)
  have ht_cech : M.IsScaledCech t := by
    rw [isScaledCech_iff]
    refine ⟨ht_nonneg, z, ?_⟩
    rw [mem_scaledIntersection_iff]
    intro i
    exact (div_le_iff₀ (M.radius_pos i)).mp
      (Finset.le_sup' (fun j : Fin m ↦ dist z (M.center j) / M.radius j) (Finset.mem_univ i))
  have hle : M.cechScale ≤ t := (M.isScaledCech_iff_cechScale_le hm t).mp ht_cech
  linarith

/-! ### Helly reduction and Lemma 9 (Generalized Vietoris-Rips) -/

/-- Helly's theorem reduction for finite disk systems (`main.tex:87, 485`): `M` is a Čech system iff
every subsystem of at most `d + 1` disks has nonempty intersection. -/
theorem isCech_iff_subsystems_card_le (M : DiskSystem d m) :
    M.IsCechSystem ↔
      ∀ J : Finset (Fin m), J.card ≤ d + 1 → (M.subIntersection J).Nonempty := by
  rw [isCechSystem_iff]
  constructor
  · rintro ⟨x, hx⟩ J _
    refine ⟨x, ?_⟩
    rw [mem_subIntersection_iff]
    intro i _
    exact (M.mem_disk_iff i x).mpr ((M.mem_intersection_iff x).mp hx i)
  · intro hsub
    have hhelly := Convex.helly_theorem' (𝕜 := ℝ) (E := Euc d) (F := M.disk)
      (s := Finset.univ) (fun i _ ↦ M.convex_disk i)
    have hfin : Module.finrank ℝ (Euc d) = d := finrank_euclideanSpace_fin
    rw [hfin] at hhelly
    have hres := hhelly fun J _ hcard ↦ by
      obtain ⟨x, hx⟩ := hsub J hcard
      refine ⟨x, ?_⟩
      simp only [Set.mem_iInter]
      intro i hi
      exact (M.mem_subIntersection_iff J x).mp hx i hi
    obtain ⟨x, hx⟩ := hres
    refine ⟨x, ?_⟩
    rw [mem_intersection_iff]
    intro i
    have hi : x ∈ M.disk i := by
      simp only [Set.mem_iInter, Finset.mem_univ, forall_true_left] at hx
      exact hx i
    exact (M.mem_disk_iff i x).mp hi

/-- Helly's theorem reduction for `m ≥ d + 1` (`main.tex:87, 485`): `M` is a Čech system iff every
subsystem of exactly `d + 1` disks has nonempty intersection. -/
theorem isCech_iff_subsystems_card_eq (M : DiskSystem d m) (hm : d + 1 ≤ m) :
    M.IsCechSystem ↔
      ∀ J : Finset (Fin m), J.card = d + 1 → (M.subIntersection J).Nonempty := by
  rw [isCechSystem_iff]
  constructor
  · rintro ⟨x, hx⟩ J _
    refine ⟨x, ?_⟩
    rw [mem_subIntersection_iff]
    intro i _
    exact (M.mem_disk_iff i x).mpr ((M.mem_intersection_iff x).mp hx i)
  · intro hsub
    have hhelly := Convex.helly_theorem (𝕜 := ℝ) (E := Euc d) (F := M.disk)
      (s := Finset.univ)
    have hfin : Module.finrank ℝ (Euc d) = d := finrank_euclideanSpace_fin
    rw [hfin] at hhelly
    have hcard : d + 1 ≤ (Finset.univ : Finset (Fin m)).card := by simpa using hm
    have hres := hhelly hcard (fun i _ ↦ M.convex_disk i) fun J _ hc ↦ by
      obtain ⟨x, hx⟩ := hsub J hc
      refine ⟨x, ?_⟩
      simp only [Set.mem_iInter]
      intro i hi
      exact (M.mem_subIntersection_iff J x).mp hx i hi
    obtain ⟨x, hx⟩ := hres
    refine ⟨x, ?_⟩
    rw [mem_intersection_iff]
    intro i
    have hi : x ∈ M.disk i := by
      simp only [Set.mem_iInter, Finset.mem_univ, forall_true_left] at hx
      exact hx i
    exact (M.mem_disk_iff i x).mp hi

private lemma exists_weights_of_mem_convexHull_image {α : Type*}
    {I : Finset α} {f : α → Euc d} {x : Euc d}
    (hx : x ∈ convexHull ℝ (f '' (I : Set α))) :
    ∃ w : α → ℝ, (∀ i ∈ I, 0 ≤ w i) ∧ ∑ i ∈ I, w i = 1 ∧ ∑ i ∈ I, w i • f i = x := by
  classical
  have hx' : x ∈ convexHull ℝ ((I.image f : Finset (Euc d)) : Set (Euc d)) := by
    simpa [Finset.coe_image] using hx
  rw [Finset.mem_convexHull'] at hx'
  obtain ⟨u, hu_nonneg, hu_sum, hu_eq⟩ := hx'
  have hpre : ∀ y ∈ I.image f, ∃ i ∈ I, f i = y := fun y hy ↦ Finset.mem_image.mp hy
  choose g hg_mem hg_eq using fun y : {y // y ∈ I.image f} ↦ hpre y.1 y.2
  let w : α → ℝ := fun i ↦
    ∑ y ∈ (I.image f).attach, if g y = i then u y.1 else 0
  have hw_nonneg : ∀ i ∈ I, 0 ≤ w i := fun i _ ↦
    Finset.sum_nonneg fun y _ ↦ by
      split_ifs
      · exact hu_nonneg y.1 y.2
      · exact le_rfl
  have hw_sum : ∑ i ∈ I, w i = 1 := by
    dsimp [w]
    rw [Finset.sum_comm]
    have hterm : ∀ y ∈ (I.image f).attach,
        (∑ i ∈ I, if g y = i then u y.1 else 0) = u y.1 := by
      intro y _
      rw [Finset.sum_ite_eq I (g y) (fun _ ↦ u y.1)]
      simp [hg_mem y]
    calc
      ∑ y ∈ (I.image f).attach, ∑ i ∈ I, (if g y = i then u y.1 else 0)
        = ∑ y ∈ (I.image f).attach, u y.1 := Finset.sum_congr rfl hterm
      _ = ∑ y ∈ I.image f, u y := Finset.sum_attach (I.image f) u
      _ = 1 := hu_sum
  have hw_eq : ∑ i ∈ I, w i • f i = x := by
    have hsmul : ∀ i ∈ I, w i • f i =
        ∑ y ∈ (I.image f).attach, (if g y = i then u y.1 else 0) • f i := by
      intro i _
      dsimp [w]
      rw [Finset.sum_smul]
    calc
      ∑ i ∈ I, w i • f i
        = ∑ i ∈ I, ∑ y ∈ (I.image f).attach, (if g y = i then u y.1 else 0) • f i :=
          Finset.sum_congr rfl hsmul
      _ = ∑ y ∈ (I.image f).attach, ∑ i ∈ I, (if g y = i then u y.1 else 0) • f i :=
          Finset.sum_comm
      _ = ∑ y ∈ (I.image f).attach, u y.1 • y.1 := by
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          have hite : ∀ i : α, (if g y = i then u y.1 else 0) • f i =
              if g y = i then u y.1 • f i else 0 := by
            intro i; split_ifs <;> simp
          simp_rw [hite]
          rw [Finset.sum_ite_eq I (g y) (fun i ↦ u y.1 • f i)]
          simp [hg_mem y, hg_eq y]
      _ = ∑ y ∈ I.image f, u y • y := Finset.sum_attach (I.image f) (fun y ↦ u y • y)
      _ = x := hu_eq
  exact ⟨w, hw_nonneg, hw_sum, hw_eq⟩

private lemma cechScale_le_sqrt_of_vr_card_le {d k : ℕ} (N : DiskSystem d k)
    (hk : 0 < k) (hkd : k ≤ d + 1) (hd : 0 < d) (hvr : N.IsVietorisRipsSystem) :
    N.cechScale ≤ Real.sqrt (2 * (d : ℝ) / ((d : ℝ) + 1)) := by
  classical
  let μ : ℝ := N.cechScale
  have hratio_ge1 : (1 : ℝ) ≤ 2 * (d : ℝ) / ((d : ℝ) + 1) := by
    rw [one_le_div (by positivity)]
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  by_cases hμ1 : μ ≤ 1
  · calc
      μ ≤ 1 := hμ1
      _ = Real.sqrt 1 := by simp
      _ ≤ Real.sqrt (2 * (d : ℝ) / ((d : ℝ) + 1)) := Real.sqrt_le_sqrt hratio_ge1
  push Not at hμ1
  have hμ_pos : 0 < μ := by linarith
  obtain ⟨_, p, hp⟩ := (N.isScaledCech_iff _).mp (N.isScaledCech_cechScale hk)
  let I : Finset (Fin k) := Finset.univ.filter fun i ↦ dist p (N.center i) = μ * N.radius i
  have hp_mem_hull : p ∈ convexHull ℝ (N.center '' (I : Set (Fin k))) := by
    by_contra hnot
    have hconv : Convex ℝ (convexHull ℝ (N.center '' (I : Set (Fin k)))) :=
      convex_convexHull _ _
    have hclosed : IsClosed (convexHull ℝ (N.center '' (I : Set (Fin k)))) :=
      ((I.finite_toSet.image N.center).isCompact_convexHull (𝕜 := ℝ)).isClosed
    obtain ⟨f, u, hfp, hfu⟩ := geometric_hahn_banach_point_closed hconv hclosed hnot
    let v : Euc d := (InnerProductSpace.toDual ℝ (Euc d)).symm f
    have hf_eq : ∀ y : Euc d, f y = @inner ℝ _ _ v y := fun y ↦ by
      simp [v]
    have hinner_pos : ∀ i ∈ I, 0 < @inner ℝ _ _ v (N.center i - p) := by
      intro i hi
      have hmem : N.center i ∈ convexHull ℝ (N.center '' (I : Set (Fin k))) :=
        subset_convexHull ℝ _ ⟨i, Finset.mem_coe.mpr hi, rfl⟩
      have h1 : f p < f (N.center i) := hfp.trans (hfu _ hmem)
      rw [hf_eq p, hf_eq (N.center i)] at h1
      rw [inner_sub_right]
      linarith
    let step : Fin k → ℝ := fun i ↦
      if hi : i ∈ I then
        @inner ℝ _ _ v (N.center i - p) / (‖v‖ ^ 2 + 1)
      else
        (μ * N.radius i - dist p (N.center i)) / (‖v‖ + 1)
    have hstep_pos : ∀ i : Fin k, 0 < step i := by
      intro i
      dsimp [step]
      split_ifs with hi
      · exact div_pos (hinner_pos i hi) (by positivity)
      · have hle : dist p (N.center i) ≤ μ * N.radius i :=
          (N.mem_scaledIntersection_iff μ p).mp hp i
        have hne : dist p (N.center i) ≠ μ * N.radius i := by
          intro heq
          exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, heq⟩)
        exact div_pos (sub_pos.mpr (lt_of_le_of_ne hle hne)) (by positivity)
    let i₀ : Fin k := ⟨0, hk⟩
    let t : ℝ := Finset.univ.inf' ⟨i₀, Finset.mem_univ i₀⟩ step
    have ht_pos : 0 < t := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hstep_pos i
    have ht_le : ∀ i : Fin k, t ≤ step i := fun i ↦ Finset.inf'_le step (Finset.mem_univ i)
    let p' : Euc d := p + t • v
    have hp'_lt : ∀ i : Fin k, dist p' (N.center i) < μ * N.radius i := by
      intro i
      by_cases hi : i ∈ I
      · have hdi : ‖p - N.center i‖ = μ * N.radius i := by
          simpa [dist_eq_norm] using (Finset.mem_filter.mp hi).2
        have hti : t ≤ @inner ℝ _ _ v (N.center i - p) / (‖v‖ ^ 2 + 1) := by
          have := ht_le i
          simpa [step, hi] using this
        have hti' : t * (‖v‖ ^ 2 + 1) ≤ @inner ℝ _ _ v (N.center i - p) :=
          (le_div_iff₀ (by positivity)).mp hti
        have hsq : ‖p' - N.center i‖ ^ 2 < (μ * N.radius i) ^ 2 := by
          have hsub : p' - N.center i = (p - N.center i) + t • v := by dsimp [p']; abel
          rw [hsub, norm_add_sq_real, hdi, inner_smul_right, norm_smul,
            Real.norm_of_nonneg ht_pos.le, mul_pow]
          have hneg : @inner ℝ _ _ (p - N.center i) v = -@inner ℝ _ _ v (N.center i - p) := by
            rw [real_inner_comm, ← inner_neg_right]
            have : -(N.center i - p) = p - N.center i := by abel
            rw [this]
          rw [hneg]
          nlinarith [sq_nonneg ‖v‖]
        rw [dist_eq_norm]
        nlinarith [norm_nonneg (p' - N.center i), mul_pos hμ_pos (N.radius_pos i)]
      · have hti : t ≤ (μ * N.radius i - dist p (N.center i)) / (‖v‖ + 1) := by
          have := ht_le i
          simpa [step, hi] using this
        have hti' : t * (‖v‖ + 1) ≤ μ * N.radius i - dist p (N.center i) :=
          (le_div_iff₀ (by positivity)).mp hti
        calc
          dist p' (N.center i) ≤ dist p' p + dist p (N.center i) := dist_triangle _ _ _
          _ = t * ‖v‖ + dist p (N.center i) := by
            rw [dist_eq_norm, show p' - p = t • v by dsimp [p']; abel, norm_smul,
              Real.norm_of_nonneg ht_pos.le]
          _ < μ * N.radius i := by linarith
    let t' : ℝ := Finset.univ.sup' ⟨i₀, Finset.mem_univ i₀⟩
      (fun i : Fin k ↦ dist p' (N.center i) / N.radius i)
    have ht'_lt : t' < μ := (Finset.sup'_lt_iff _).mpr fun i _ ↦
      (div_lt_iff₀ (N.radius_pos i)).mpr (hp'_lt i)
    have ht'_nonneg : 0 ≤ t' := by
      calc
        0 ≤ dist p' (N.center i₀) / N.radius i₀ := div_nonneg dist_nonneg (N.radius_pos i₀).le
        _ ≤ t' := Finset.le_sup' (fun i : Fin k ↦ dist p' (N.center i) / N.radius i)
          (Finset.mem_univ i₀)
    have ht'_cech : N.IsScaledCech t' := by
      rw [isScaledCech_iff]
      refine ⟨ht'_nonneg, p', ?_⟩
      rw [mem_scaledIntersection_iff]
      intro i
      exact (div_le_iff₀ (N.radius_pos i)).mp
        (Finset.le_sup' (fun j : Fin k ↦ dist p' (N.center j) / N.radius j) (Finset.mem_univ i))
    have hle : μ ≤ t' := (N.isScaledCech_iff_cechScale_le hk t').mp ht'_cech
    linarith
  obtain ⟨α, hα_nonneg, hα_sum, hα_eq⟩ := exists_weights_of_mem_convexHull_image hp_mem_hull
  have hI_nonempty : I.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, Finset.sum_empty] at hα_sum
    norm_num at hα_sum
  let S : ℝ := ∑ i ∈ I, α i * N.radius i
  have hS_pos : 0 < S := by
    obtain ⟨j, hjI, hαj⟩ : ∃ j ∈ I, 0 < α j := by
      by_contra hall
      push Not at hall
      have h0 : ∑ i ∈ I, α i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ le_antisymm (hall i hi) (hα_nonneg i hi)
      linarith
    have hterm : 0 < α j * N.radius j := mul_pos hαj (N.radius_pos j)
    have hle : α j * N.radius j ≤ S :=
      Finset.single_le_sum (fun i hi ↦ mul_nonneg (hα_nonneg i hi) (N.radius_pos i).le) hjI
    linarith
  let γ : Fin k → ℝ := fun i ↦ α i * N.radius i / S
  let v : Fin k → Euc d := fun i ↦ (μ * N.radius i)⁻¹ • (N.center i - p)
  have hγ_nonneg : ∀ i ∈ I, 0 ≤ γ i := fun i hi ↦
    div_nonneg (mul_nonneg (hα_nonneg i hi) (N.radius_pos i).le) hS_pos.le
  have hγ_sum : ∑ i ∈ I, γ i = 1 := by
    dsimp [γ]
    rw [← Finset.sum_div, div_self hS_pos.ne']
  have hv_norm : ∀ i ∈ I, ‖v i‖ = 1 := by
    intro i hi
    have hdi : ‖N.center i - p‖ = μ * N.radius i := by
      have := (Finset.mem_filter.mp hi).2
      rw [dist_comm, dist_eq_norm] at this
      exact this
    dsimp [v]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (mul_pos hμ_pos (N.radius_pos i)).le),
      hdi, inv_mul_cancel₀ (mul_pos hμ_pos (N.radius_pos i)).ne']
  have hγv_zero : ∑ i ∈ I, γ i • v i = 0 := by
    have hterm : ∀ i ∈ I, γ i • v i = (μ * S)⁻¹ • (α i • (N.center i - p)) := by
      intro i _
      dsimp [γ, v]
      rw [smul_smul, smul_smul]
      congr 1
      have hri : N.radius i ≠ 0 := (N.radius_pos i).ne'
      field_simp [hS_pos.ne', hμ_pos.ne', hri]
    calc
      ∑ i ∈ I, γ i • v i
        = ∑ i ∈ I, (μ * S)⁻¹ • (α i • (N.center i - p)) := Finset.sum_congr rfl hterm
      _ = (μ * S)⁻¹ • ∑ i ∈ I, α i • (N.center i - p) := (Finset.smul_sum).symm
      _ = (μ * S)⁻¹ • ((∑ i ∈ I, α i • N.center i) - (∑ i ∈ I, α i) • p) := by
          congr 1
          simp_rw [smul_sub]
          rw [Finset.sum_sub_distrib, Finset.sum_smul]
      _ = 0 := by rw [hα_eq, hα_sum, one_smul, sub_self, smul_zero]
  have hinner_ge : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → μ ^ 2 - 2 ≤ μ ^ 2 * @inner ℝ _ _ (v i) (v j) := by
    intro i hi j hj _
    have hdist : ‖N.center i - N.center j‖ ≤ N.radius i + N.radius j := by
      simpa [dist_eq_norm] using (N.disk_inter_nonempty_iff i j).mp
        ((N.isVietorisRipsSystem_iff).mp hvr i j)
    have hsq : ‖N.center i - N.center j‖ ^ 2 ≤ (N.radius i + N.radius j) ^ 2 := by
      nlinarith [norm_nonneg (N.center i - N.center j), N.radius_pos i, N.radius_pos j]
    have hci : N.center i - p = (μ * N.radius i) • v i := by
      dsimp [v]
      rw [smul_smul, mul_inv_cancel₀ (mul_pos hμ_pos (N.radius_pos i)).ne', one_smul]
    have hcj : N.center j - p = (μ * N.radius j) • v j := by
      dsimp [v]
      rw [smul_smul, mul_inv_cancel₀ (mul_pos hμ_pos (N.radius_pos j)).ne', one_smul]
    have hdiff : N.center i - N.center j = (μ * N.radius i) • v i - (μ * N.radius j) • v j := by
      rw [← hci, ← hcj]
      abel
    have hni : ‖(μ * N.radius i) • v i‖ = μ * N.radius i := by
      rw [norm_smul, hv_norm i hi, mul_one,
        Real.norm_of_nonneg (mul_pos hμ_pos (N.radius_pos i)).le]
    have hnj : ‖(μ * N.radius j) • v j‖ = μ * N.radius j := by
      rw [norm_smul, hv_norm j hj, mul_one,
        Real.norm_of_nonneg (mul_pos hμ_pos (N.radius_pos j)).le]
    rw [hdiff, norm_sub_sq_real, hni, hnj, inner_smul_left, inner_smul_right] at hsq
    simp only [conj_trivial] at hsq
    have hri := N.radius_pos i
    have hrj := N.radius_pos j
    have hamgm : 2 * N.radius i * N.radius j ≤ N.radius i ^ 2 + N.radius j ^ 2 := by
      nlinarith [sq_nonneg (N.radius i - N.radius j)]
    have hμsq_sub : 0 ≤ μ ^ 2 - 1 := by nlinarith
    have h1 : (μ ^ 2 - 1) * (2 * N.radius i * N.radius j) ≤
        (μ ^ 2 - 1) * (N.radius i ^ 2 + N.radius j ^ 2) :=
      mul_le_mul_of_nonneg_left hamgm hμsq_sub
    have h2 : (μ ^ 2 - 1) * (N.radius i ^ 2 + N.radius j ^ 2) ≤
        2 * N.radius i * N.radius j * (1 + μ ^ 2 * @inner ℝ _ _ (v i) (v j)) := by linarith
    have hprod_pos : 0 < 2 * N.radius i * N.radius j := by positivity
    nlinarith
  have hzero_expand : (0 : ℝ) =
      ∑ i ∈ I, ∑ j ∈ I, γ i * γ j * (μ ^ 2 * @inner ℝ _ _ (v i) (v j)) := by
    have h0 : μ ^ 2 * ‖∑ i ∈ I, γ i • v i‖ ^ 2 = 0 := by rw [hγv_zero]; simp
    rw [← real_inner_self_eq_norm_sq, sum_inner] at h0
    have hterm : ∀ i ∈ I,
        @inner ℝ _ _ (γ i • v i) (∑ j ∈ I, γ j • v j) =
          ∑ j ∈ I, γ i * γ j * @inner ℝ _ _ (v i) (v j) := by
      intro i _
      rw [inner_smul_left, inner_sum]
      simp only [conj_trivial, inner_smul_right, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [Finset.sum_congr rfl hterm, Finset.mul_sum] at h0
    have hterm2 : ∀ i ∈ I,
        μ ^ 2 * ∑ j ∈ I, γ i * γ j * @inner ℝ _ _ (v i) (v j) =
          ∑ j ∈ I, γ i * γ j * (μ ^ 2 * @inner ℝ _ _ (v i) (v j)) := by
      intro i _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [Finset.sum_congr rfl hterm2] at h0
    exact h0.symm
  have hbound_sum :
      (μ ^ 2 - 2) + 2 * ∑ i ∈ I, γ i ^ 2 ≤
        ∑ i ∈ I, ∑ j ∈ I, γ i * γ j * (μ ^ 2 * @inner ℝ _ _ (v i) (v j)) := by
    have hsplit : ∀ i ∈ I,
        ∑ j ∈ I, γ i * γ j * (μ ^ 2 - 2) + 2 * γ i ^ 2 ≤
          ∑ j ∈ I, γ i * γ j * (μ ^ 2 * @inner ℝ _ _ (v i) (v j)) := by
      intro i hi
      rw [← Finset.add_sum_erase I _ hi, ← Finset.add_sum_erase I _ hi]
      have hdiag : γ i * γ i * (μ ^ 2 * @inner ℝ _ _ (v i) (v i)) =
          γ i * γ i * (μ ^ 2 - 2) + 2 * γ i ^ 2 := by
        rw [real_inner_self_eq_norm_sq, hv_norm i hi]
        ring
      have hoff : ∑ j ∈ I.erase i, γ i * γ j * (μ ^ 2 - 2) ≤
          ∑ j ∈ I.erase i, γ i * γ j * (μ ^ 2 * @inner ℝ _ _ (v i) (v j)) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hjI : j ∈ I := Finset.mem_of_mem_erase hj
        have hne : i ≠ j := (Finset.ne_of_mem_erase hj).symm
        exact mul_le_mul_of_nonneg_left (hinner_ge i hi j hjI hne)
          (mul_nonneg (hγ_nonneg i hi) (hγ_nonneg j hjI))
      linarith
    have hsum_le := Finset.sum_le_sum hsplit
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_le
    have hconst : ∑ i ∈ I, ∑ j ∈ I, γ i * γ j * (μ ^ 2 - 2) = μ ^ 2 - 2 := by
      have hfactor : ∀ i ∈ I, ∑ j ∈ I, γ i * γ j * (μ ^ 2 - 2) =
          (γ i * (μ ^ 2 - 2)) * ∑ j ∈ I, γ j := by
        intro i _
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [Finset.sum_congr rfl hfactor]
      simp_rw [hγ_sum, mul_one]
      rw [← Finset.sum_mul, hγ_sum, one_mul]
    linarith
  have hcs : (1 : ℝ) ≤ (I.card : ℝ) * ∑ i ∈ I, γ i ^ 2 := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq I (fun _ ↦ (1 : ℝ)) γ
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, hγ_sum] at h1
    exact h1
  have hI_le : (I.card : ℝ) ≤ (d : ℝ) + 1 := by
    have h1 : I.card ≤ k := (Finset.card_le_univ I).trans (by simp)
    exact_mod_cast h1.trans hkd
  have hI_pos : (0 : ℝ) < (I.card : ℝ) := by exact_mod_cast hI_nonempty.card_pos
  have hsum_sq_ge : 1 / ((d : ℝ) + 1) ≤ ∑ i ∈ I, γ i ^ 2 := by
    calc
      1 / ((d : ℝ) + 1) ≤ 1 / (I.card : ℝ) :=
        one_div_le_one_div_of_le hI_pos hI_le
      _ ≤ ∑ i ∈ I, γ i ^ 2 := (div_le_iff₀ hI_pos).mpr (by linarith)
  have hμsq : μ ^ 2 ≤ 2 * (d : ℝ) / ((d : ℝ) + 1) := by
    have hstep : μ ^ 2 ≤ 2 - 2 * ∑ i ∈ I, γ i ^ 2 := by linarith
    have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
    have h2 : 2 - 2 * (1 / ((d : ℝ) + 1)) = 2 * (d : ℝ) / ((d : ℝ) + 1) := by
      field_simp [hd1.ne']
      ring
    linarith
  calc
    μ = Real.sqrt (μ ^ 2) := (Real.sqrt_sq hμ_pos.le).symm
    _ ≤ Real.sqrt (2 * (d : ℝ) / ((d : ℝ) + 1)) := Real.sqrt_le_sqrt hμsq

/-- **Lemma 9** (`Lemma:VR-generalized`, `main.tex:464-467`): If `M` is a Vietoris-Rips system in
`ℝ^d`, then the rescaled system `M_{√(2d / (d + 1))}` is a Čech system. -/
theorem generalized_vietoris_rips (M : DiskSystem d m)
    (hvr : M.IsVietorisRipsSystem) :
    (M.scaledIntersection (Real.sqrt (2 * (d : ℝ) / ((d : ℝ) + 1)))).Nonempty := by
  by_cases hd : d = 0
  · subst hd
    refine ⟨0, ?_⟩
    rw [mem_scaledIntersection_iff]
    intro i
    have hc : (0 : Euc 0) = M.center i := Subsingleton.elim _ _
    rw [hc, dist_self]
    simp
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
  let s : ℝ := Real.sqrt (2 * (d : ℝ) / ((d : ℝ) + 1))
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  let M' : DiskSystem d m := M.rescale s hs_pos
  rw [← M.rescale_intersection hs_pos, ← M'.isCechSystem_iff, M'.isCech_iff_subsystems_card_le]
  intro J hJ_card
  by_cases hJ_empty : J = ∅
  · subst hJ_empty
    refine ⟨0, ?_⟩
    rw [mem_subIntersection_iff]
    intro i hi
    exact (Finset.notMem_empty i hi).elim
  have hJ_pos : 0 < J.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hJ_empty)
  let e : Fin J.card ≃ {i : Fin m // i ∈ J} := (Fintype.equivFinOfCardEq (Fintype.card_coe J)).symm
  let N : DiskSystem d J.card :=
    { center := fun j ↦ M.center (e j).1
      radius := fun j ↦ M.radius (e j).1
      radius_pos := fun j ↦ M.radius_pos (e j).1 }
  have hN_vr : N.IsVietorisRipsSystem := by
    rw [isVietorisRipsSystem_iff]
    intro i j
    rw [N.disk_inter_nonempty_iff]
    exact (M.disk_inter_nonempty_iff (e i).1 (e j).1).mp
      ((M.isVietorisRipsSystem_iff).mp hvr (e i).1 (e j).1)
  have hN_cech : N.cechScale ≤ s := cechScale_le_sqrt_of_vr_card_le N hJ_pos hJ_card hd_pos hN_vr
  have hN_scaled : N.IsScaledCech s := (N.isScaledCech_iff_cechScale_le hJ_pos s).mpr hN_cech
  obtain ⟨_, p, hp⟩ := (N.isScaledCech_iff s).mp hN_scaled
  refine ⟨p, ?_⟩
  rw [mem_subIntersection_iff]
  intro i hi
  rw [M.rescale_disk hs_pos, mem_scaledDisk_iff]
  have hmem := (N.mem_scaledIntersection_iff s p).mp hp (e.symm ⟨i, hi⟩)
  simpa [N] using hmem

/-! ### Corollary 10 and counterexample to its literal last sentence (`main.tex:471-474`) -/

/-- **Corollary 10 (first claim)** (`Corollary:Cech-system`, `main.tex:472`):
For any `d`-disk system `M` (`0 < m`), `ν_M ≤ μ_M ≤ √(2d / (d + 1)) ν_M`. -/
theorem cechScale_bounds (M : DiskSystem d m) (hm : 0 < m) :
    M.ripsScale ≤ M.cechScale ∧
      M.cechScale ≤ Real.sqrt (2 * (d : ℝ) / ((d : ℝ) + 1)) * M.ripsScale := by
  refine ⟨M.ripsScale_le_cechScale hm, ?_⟩
  have hν_nonneg : 0 ≤ M.ripsScale := M.ripsScale_nonneg hm
  rcases hν_nonneg.eq_or_lt with hzero | hpos
  · have hvr := M.isScaledVietorisRips_ripsScale hm
    rw [← hzero, isScaledVietorisRips_iff] at hvr
    let i₀ : Fin m := ⟨0, hm⟩
    have hcech0 : M.IsScaledCech 0 := by
      rw [isScaledCech_iff]
      refine ⟨le_rfl, M.center i₀, ?_⟩
      rw [mem_scaledIntersection_iff]
      intro i
      have hdist := hvr.2 i₀ i
      simp only [zero_mul] at hdist
      have heq : M.center i₀ = M.center i := dist_le_zero.mp hdist
      simp [heq]
    have hμ_le0 : M.cechScale ≤ 0 := (M.isScaledCech_iff_cechScale_le hm 0).mp hcech0
    rw [← hzero, mul_zero]
    exact hμ_le0
  · let M' := M.rescale M.ripsScale hpos
    have hM'_vr : M'.IsVietorisRipsSystem := by
      rw [isVietorisRipsSystem_iff]
      have hvr := (M.isScaledVietorisRips_iff _).mp (M.isScaledVietorisRips_ripsScale hm)
      intro i j
      rw [M'.disk_inter_nonempty_iff]
      simp only [M', rescale_center, rescale_radius]
      linarith [hvr.2 i j]
    obtain ⟨p, hp⟩ := M'.generalized_vietoris_rips hM'_vr
    have hcech : M.IsScaledCech (Real.sqrt (2 * (d : ℝ) / ((d : ℝ) + 1)) * M.ripsScale) := by
      rw [isScaledCech_iff]
      refine ⟨mul_nonneg (Real.sqrt_nonneg _) hpos.le, p, ?_⟩
      rw [mem_scaledIntersection_iff] at hp ⊢
      intro i
      have h := hp i
      simp only [M', rescale_center, rescale_radius] at h
      linarith
    exact (M.isScaledCech_iff_cechScale_le hm _).mp hcech

/-- **Corollary 10 (second claim)** (`Corollary:Cech-system`, `main.tex:472`):
For every `d`-disk system `M` (`0 < m`), `M_{√(2d / (d + 1)) ν_M}` is a Čech system. -/
theorem isScaledCech_sqrt_mul_ripsScale (M : DiskSystem d m) (hm : 0 < m) :
    M.IsScaledCech (Real.sqrt (2 * (d : ℝ) / ((d : ℝ) + 1)) * M.ripsScale) :=
  (M.isScaledCech_iff_cechScale_le hm _).mpr (M.cechScale_bounds hm).2

/-- **Repaired Corollary 10 (final claim)** (`Corollary:Cech-system`, `main.tex:473`):
If `√(2d / (d + 1)) ν_M ≤ 1`, then `M` itself (not `M_{ν_M}`) is a Čech system. -/
theorem isCech_of_sqrt_mul_ripsScale_le_one (M : DiskSystem d m) (hm : 0 < m)
    (h : Real.sqrt (2 * (d : ℝ) / ((d : ℝ) + 1)) * M.ripsScale ≤ 1) :
    M.IsCechSystem :=
  (M.isCech_iff_cechScale_le_one hm).mpr ((M.cechScale_bounds hm).2.trans h)

end DiskSystem

/-- **Counterexample to the literal final sentence of Corollary 10** (`Corollary:Cech-system`,
`main.tex:473`): for three unit disks in `ℝ²` centered at the vertices of an equilateral triangle of
side length `1/5`, `ν_M = 1/10` satisfies `√(2·2 / (2 + 1)) · ν_M ≤ 1`, yet `M_{ν_M}` is NOT a
Čech system (its three disks of radius `1/10` have empty triple intersection). -/
theorem corollary_cech_system_last_sentence_counterexample :
    ∃ M : DiskSystem 2 3,
      M.ripsScale = 1 / 10 ∧
      Real.sqrt (2 * (2 : ℝ) / ((2 : ℝ) + 1)) * M.ripsScale ≤ 1 ∧
      ¬ M.IsScaledCech M.ripsScale := by
  let c₀ : Euc 2 := !₂[0, 0]
  let c₁ : Euc 2 := !₂[1 / 5, 0]
  let c₂ : Euc 2 := !₂[1 / 10, Real.sqrt 3 / 10]
  let M : DiskSystem 2 3 :=
    { center := ![c₀, c₁, c₂]
      radius := fun _ ↦ 1
      radius_pos := fun _ ↦ zero_lt_one }
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hd01 : dist c₀ c₁ = 1 / 5 := by
    rw [dist_eq_norm]
    have hsq : ‖c₀ - c₁‖ ^ 2 = (1 / 5 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [c₀, c₁, Fin.sum_univ_two]
    nlinarith [norm_nonneg (c₀ - c₁)]
  have hd02 : dist c₀ c₂ = 1 / 5 := by
    rw [dist_eq_norm]
    have hsq : ‖c₀ - c₂‖ ^ 2 = (1 / 5 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [PiLp.sub_apply, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, c₀, c₂,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith
    nlinarith [norm_nonneg (c₀ - c₂)]
  have hd12 : dist c₁ c₂ = 1 / 5 := by
    rw [dist_eq_norm]
    have hsq : ‖c₁ - c₂‖ ^ 2 = (1 / 5 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [PiLp.sub_apply, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, c₁, c₂,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith
    nlinarith [norm_nonneg (c₁ - c₂)]
  have hrips : M.ripsScale = 1 / 10 := by
    rw [M.ripsScale_eq_sup (by decide)]
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ ?_
      rintro ⟨i, j⟩ _
      have hdist_le : dist (M.center i) (M.center j) ≤ 1 / 5 := by
        fin_cases i <;> fin_cases j
        · simp [M]
        · simpa [M] using hd01.le
        · simpa [M] using hd02.le
        · rw [dist_comm]; simpa [M] using hd01.le
        · simp [M]
        · simpa [M] using hd12.le
        · rw [dist_comm]; simpa [M] using hd02.le
        · rw [dist_comm]; simpa [M] using hd12.le
        · simp [M]
      have hrad : M.radius i + M.radius j = 2 := by norm_num [M]
      rw [hrad]
      linarith
    · have hle := Finset.le_sup'
        (fun p : Fin 3 × Fin 3 ↦ dist (M.center p.1) (M.center p.2) / (M.radius p.1 + M.radius p.2))
        (Finset.mem_univ ((0 : Fin 3), (1 : Fin 3)))
      have hval : dist (M.center 0) (M.center 1) / (M.radius 0 + M.radius 1) = 1 / 10 := by
        change dist c₀ c₁ / (1 + 1) = 1 / 10
        rw [hd01]
        norm_num
      linarith
  have hbound : Real.sqrt (2 * (2 : ℝ) / ((2 : ℝ) + 1)) * M.ripsScale ≤ 1 := by
    rw [hrips]
    have h1 : Real.sqrt (2 * (2 : ℝ) / ((2 : ℝ) + 1)) ≤ 2 := by
      calc
        Real.sqrt (2 * (2 : ℝ) / ((2 : ℝ) + 1)) ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by norm_num)
        _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have hnot : ¬ M.IsScaledCech M.ripsScale := by
    rw [hrips, M.isScaledCech_iff]
    rintro ⟨_, x, hx⟩
    rw [DiskSystem.mem_scaledIntersection_iff] at hx
    have hx0 : ‖x - c₀‖ ≤ 1 / 10 := by simpa [M, dist_eq_norm] using hx 0
    have hx1 : ‖x - c₁‖ ≤ 1 / 10 := by simpa [M, dist_eq_norm] using hx 1
    have hx2 : ‖x - c₂‖ ≤ 1 / 10 := by simpa [M, dist_eq_norm] using hx 2
    have hsq0 : (x 0) ^ 2 + (x 1) ^ 2 ≤ 1 / 100 := by
      have h := EuclideanSpace.norm_sq_eq (x - c₀)
      simp only [PiLp.sub_apply, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, c₀,
        Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero] at h
      nlinarith [norm_nonneg (x - c₀)]
    have hsq1 : (x 0 - 1 / 5) ^ 2 + (x 1) ^ 2 ≤ 1 / 100 := by
      have h := EuclideanSpace.norm_sq_eq (x - c₁)
      simp only [PiLp.sub_apply, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, c₁,
        Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero] at h
      nlinarith [norm_nonneg (x - c₁)]
    have hsq2 : (x 0 - 1 / 10) ^ 2 + (x 1 - Real.sqrt 3 / 10) ^ 2 ≤ 1 / 100 := by
      have h := EuclideanSpace.norm_sq_eq (x - c₂)
      simp only [PiLp.sub_apply, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, c₂,
        Matrix.cons_val_zero, Matrix.cons_val_one] at h
      nlinarith [norm_nonneg (x - c₂)]
    have hsum : 3 * (x 0 - 1 / 10) ^ 2 + 3 * (x 1 - Real.sqrt 3 / 30) ^ 2 + 1 / 25 =
        ((x 0) ^ 2 + (x 1) ^ 2) + ((x 0 - 1 / 5) ^ 2 + (x 1) ^ 2) +
          ((x 0 - 1 / 10) ^ 2 + (x 1 - Real.sqrt 3 / 10) ^ 2) := by
      nlinarith
    nlinarith [sq_nonneg (x 0 - 1 / 10), sq_nonneg (x 1 - Real.sqrt 3 / 30)]
  exact ⟨M, hrips, hbound, hnot⟩

/-! ### Subsection 3.1: Algorithm 1 (`Cech.system`) and Theorem 11 (`main.tex:489-522`) -/

namespace DiskSystem

variable {d m : ℕ}

/-- **Algorithm 1 (`Cech.system`)** (`Algorithm:intersection_property`, `main.tex:489-513`):
exhaustive search over all nonempty sub-sphere intersections `S = ⋂_{j ∈ J} ∂D_j` and coordinate
directions `q ∈ Fin d`, returning `True` iff some `e_q`-pole `s` of `S` lies in `⋂_{j=1}^m D_j`. -/
public def cechSystemAlgo (M : DiskSystem d m) : Prop :=
  ∃ (J : Finset (Fin m)), J.Nonempty ∧
    ∃ (q : Fin d) (s : Euc d), IsPole q (M.subSphereIntersection J) s ∧ s ∈ M.intersection

/-- **Theorem 11** (`main.tex:515-522`): A `d`-disk system `M` (`0 < d`, `0 < m`) is a Čech system
if and only if Algorithm 1 (`Cech.system`) returns `True`. -/
theorem isCech_iff_cechSystemAlgo (M : DiskSystem d m) (hd : 0 < d) (hm : 0 < m) :
    M.IsCechSystem ↔ M.cechSystemAlgo := by
  rw [isCechSystem_iff]
  constructor
  · intro hcech
    let q₀ : Fin d := ⟨0, hd⟩
    have hcomp : IsCompact M.intersection := M.isCompact_intersection hm
    have hcont : ContinuousOn (fun x : Euc d ↦ x q₀) M.intersection :=
      (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) q₀).continuousOn
    obtain ⟨p, hp_mem, hp_min⟩ := hcomp.exists_isMinOn hcech hcont
    obtain ⟨J, _, hJ_ne, _, _, hsp⟩ := M.extreme_min_isSouthPole q₀ hp_mem fun x hx ↦ hp_min hx
    exact ⟨J, hJ_ne, q₀, p, (isPole_iff _ _ _).mpr (Or.inr hsp), hp_mem⟩
  · rintro ⟨_, _, _, s, _, hs_mem⟩
    exact ⟨s, hs_mem⟩

/-! ### Subsection 3.2: Algorithm 2 (`Cech.scale`) (`main.tex:531-554`) -/

/-- Pure bisection step iterator matching the `while` loop of Algorithm 2 (`main.tex:545-551`). -/
public noncomputable def bisectLoop (P : ℝ → Prop) : ℕ → ℝ → ℝ → ℝ
  | 0, _, b => b
  | n + 1, a, b => by
    classical
    exact if P ((a + b) / 2) then bisectLoop P n a ((a + b) / 2)
      else bisectLoop P n ((a + b) / 2) b

private lemma exists_bisect_steps (w : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ n : ℕ, w / (2 : ℝ) ^ n ≤ η := by
  have hlim : Filter.Tendsto (fun n : ℕ ↦ w / (2 : ℝ) ^ n) Filter.atTop (nhds 0) := by
    have h2 : Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ n) Filter.atTop Filter.atTop :=
      tendsto_pow_atTop_atTop_of_one_lt one_lt_two
    exact tendsto_const_nhds.div_atTop h2
  have hev := (tendsto_order.mp hlim).2 η hη
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  exact ⟨N, (hN N le_rfl).le⟩

/-- Number of bisection iterations executed by Algorithm 2 (`main.tex:545`) before the bracket
width falls to `≤ η`. -/
public noncomputable def bisectSteps (w η : ℝ) (hη : 0 < η) : ℕ :=
  Nat.find (exists_bisect_steps w hη)

/-- **Algorithm 2 (`Cech.scale`)** (`Algorithm:cech.scale`, `main.tex:531-554`):
returns `ν_M` immediately if `M_{ν_M}` is already a Čech system; otherwise runs bisection on
`[ν_M, √(2d / (d + 1)) ν_M]` until the bracket width is at most `η`. -/
public noncomputable def cechScaleBisect (M : DiskSystem d m) (η : ℝ) (hη : 0 < η) : ℝ := by
  classical
  exact if M.IsScaledCech M.ripsScale then
    M.ripsScale
  else
    let a₀ := M.ripsScale
    let b₀ := Real.sqrt (2 * (d : ℝ) / ((d : ℝ) + 1)) * M.ripsScale
    bisectLoop (fun t ↦ M.IsScaledCech t) (bisectSteps (b₀ - a₀) η hη) a₀ b₀

private lemma bisectLoop_spec {P : ℝ → Prop} {μ : ℝ}
    (hP : ∀ t, P t ↔ μ ≤ t) :
    ∀ (n : ℕ) (a b : ℝ), a < μ → μ ≤ b →
      μ ≤ bisectLoop P n a b ∧ bisectLoop P n a b - μ ≤ (b - a) / (2 : ℝ) ^ n
  | 0, a, b, ha, hb => by
    simp only [bisectLoop, pow_zero, div_one]
    exact ⟨hb, by linarith⟩
  | n + 1, a, b, ha, hb => by
    classical
    dsimp [bisectLoop]
    split_ifs with hmid
    · have hle : μ ≤ (a + b) / 2 := (hP _).mp hmid
      obtain ⟨h1, h2⟩ := bisectLoop_spec hP n a ((a + b) / 2) ha hle
      refine ⟨h1, ?_⟩
      have hdiv : ((a + b) / 2 - a) / (2 : ℝ) ^ n = (b - a) / (2 : ℝ) ^ (n + 1) := by
        rw [pow_succ]
        ring
      linarith
    · have hlt : (a + b) / 2 < μ := lt_of_not_ge (fun hle ↦ hmid ((hP _).mpr hle))
      obtain ⟨h1, h2⟩ := bisectLoop_spec hP n ((a + b) / 2) b hlt hb
      refine ⟨h1, ?_⟩
      have hdiv : (b - (a + b) / 2) / (2 : ℝ) ^ n = (b - a) / (2 : ℝ) ^ (n + 1) := by
        rw [pow_succ]
        ring
      linarith

/-- Exactness of Algorithm 2 on the early-exit branch (`main.tex:540-542`):
if `M_{ν_M}` is a Čech system, `Cech.scale` returns the exact Čech scale `μ_M = ν_M`. -/
theorem cechScaleBisect_eq_of_isScaledCech (M : DiskSystem d m) (hm : 0 < m)
    {η : ℝ} (hη : 0 < η) (h : M.IsScaledCech M.ripsScale) :
    M.cechScaleBisect η hη = M.cechScale := by
  classical
  have hle : M.cechScale ≤ M.ripsScale := (M.isScaledCech_iff_cechScale_le hm _).mp h
  have hge : M.ripsScale ≤ M.cechScale := M.ripsScale_le_cechScale hm
  have heq : M.ripsScale = M.cechScale := le_antisymm hge hle
  rw [cechScaleBisect]
  simp only [h, ↓reduceIte]
  exact heq

/-- **Correctness and error bound of Algorithm 2 (`Cech.scale`)** (`main.tex:531-587`):
for any `d`-disk system `M` (`0 < m`) and precision `η > 0`, the output
`μ̂ = cechScaleBisect M η hη` is a valid upper approximation satisfying `μ_M ≤ μ̂ ≤ μ_M + η`. -/
theorem cechScaleBisect_spec (M : DiskSystem d m) (hm : 0 < m) {η : ℝ} (hη : 0 < η) :
    M.cechScale ≤ M.cechScaleBisect η hη ∧ M.cechScaleBisect η hη - M.cechScale ≤ η := by
  classical
  by_cases h : M.IsScaledCech M.ripsScale
  · rw [M.cechScaleBisect_eq_of_isScaledCech hm hη h]
    exact ⟨le_rfl, by linarith⟩
  · have ha : M.ripsScale < M.cechScale := by
      have hnot : ¬ M.cechScale ≤ M.ripsScale := fun hle ↦
        h ((M.isScaledCech_iff_cechScale_le hm _).mpr hle)
      exact lt_of_not_ge hnot
    have hb : M.cechScale ≤ Real.sqrt (2 * (d : ℝ) / ((d : ℝ) + 1)) * M.ripsScale :=
      (M.cechScale_bounds hm).2
    let a₀ := M.ripsScale
    let b₀ := Real.sqrt (2 * (d : ℝ) / ((d : ℝ) + 1)) * M.ripsScale
    let n := bisectSteps (b₀ - a₀) η hη
    have hspec := bisectLoop_spec (M.isScaledCech_iff_cechScale_le hm) n a₀ b₀ ha hb
    have hwidth : (b₀ - a₀) / (2 : ℝ) ^ n ≤ η := Nat.find_spec (exists_bisect_steps (b₀ - a₀) hη)
    have hdef : M.cechScaleBisect η hη = bisectLoop (fun t ↦ M.IsScaledCech t) n a₀ b₀ := by
      simp [cechScaleBisect, h, a₀, b₀, n]
    rw [hdef]
    exact ⟨hspec.1, hspec.2.trans hwidth⟩

end DiskSystem

end Papers.arxiv_2401_05661
