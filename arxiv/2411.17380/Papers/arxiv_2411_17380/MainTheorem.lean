module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Aleksei Kulikov and Feng Shao,
"Fekete's lemma in Banach spaces", arXiv:2411.17380 (v1), https://arxiv.org/abs/2411.17380v1.
Original paper copyright (c) 2024 Aleksei Kulikov and Feng Shao, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.Subadditive.PositiveFekete
public import Mathlib.Analysis.Convex.StrictConvexSpace
public import Mathlib.Analysis.Convex.Uniform
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Subadditive

import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Fekete's Lemma in Uniformly Convex Banach Spaces

Formalization of Sections 1 and 2, together with the subset uniform convexity machinery from
Section 5, of Aleksei Kulikov and Feng Shao, *Fekete's lemma in Banach spaces*
(`arXiv:2411.17380v1`, <https://arxiv.org/abs/2411.17380v1>):

1. **Convexity & subset uniform convexity**: unit-sphere characterizations of `StrictConvexSpace`
   and `UniformConvexSpace`, plus `IsUniformConvexSet` (monotonicity, sphere-disjointness
   criterion, and `isUniformConvexSet_univ_iff`).
2. **Scalar norm Fekete helper**: positive-index subadditivity of `n ↦ ‖v n‖` and convergence of
   `‖v n‖ / n` to `feketeNormLim v`, plus failure of convergence under the reversed inequality
   `‖v (n + m)‖ ≥ ‖v n + v m‖`.
3. **Petrov's geometric lemma**: norm contraction `‖u + v‖ ≤ ‖u‖ + γ * ‖v‖` (`γ ∈ [0, 1)`) for
   separated unit directions with `‖v‖ ≤ C * ‖u‖`, plus the converse characterization.
4. **Cauchy engine, main theorem & witness**: bounded-ratio closeness (`N ≤ n ≤ m ≤ 4 * n`),
   Cauchyness of `‖v n‖⁻¹ • v n`, Banach convergence of `(n : ℝ)⁻¹ • v n`, and a non-additive
   witness in `lp (fun _ : ℕ ↦ ℝ) 2`.

## Main declarations & Source correspondence

Corresponds to `main.tex` (`arXiv:2411.17380v1`):
* **Section 1, Definitions 1–2 (lines 203–208) & Section 5, Definition 3 / Remark 5.1
  (lines 392–399)**: `strictConvexSpace_iff_unit_sphere_norm_add_lt_two`,
  `uniformConvexSpace_iff_unit_sphere`, `IsUniformConvexSet`, `isUniformConvexSet_def`,
  `isUniformConvexSet_iff`, `IsUniformConvexSet.mono`, `isUniformConvexSet_of_disjoint_sphere`,
  `isUniformConvexSet_univ_iff`.
* **Section 1, reversed inequality remark (line 219)**:
  `not_exists_tendsto_inv_smul_alternating_natCast`.
* **Section 2, scalar Fekete reduction (line 240)**: `posSubadditive_norm`, `feketeNormLim`,
  `feketeNormLim_def`, `feketeNormLim_nonneg`, `natCast_mul_feketeNormLim_le`,
  `ne_zero_of_feketeNormLim_pos`, `tendsto_norm_div_feketeNormLim`, `feketeNormLim_eq_of_tendsto`.
* **Section 2, `\label{lem}` (lines 241–252) and Remarks 2.2–2.3 (lines 253–259)**:
  `IsUniformConvexSet.exists_lt_one_norm_add_le_of_ratio`,
  `exists_mem_Ico_norm_add_le_of_ratio`, `exists_lt_one_norm_add_le_of_ratio`,
  `exists_lt_one_norm_add_le`, `uniformConvexSpace_iff_exists_lt_one_norm_add_le`.
* **Section 1, `\label{main}` (lines 214–216) & Section 2, `\label{prop}` and Cauchy proof
  (lines 262–290)**: `IsUniformConvexSet.norm_unit_sub_lt_of_le_four_mul`,
  `IsUniformConvexSet.cauchySeq_inv_norm_smul`,
  `exists_tendsto_inv_smul_of_isUniformConvexSet`, `norm_unit_sub_lt_of_le_four_mul`,
  `exists_tendsto_inv_smul_of_norm_add_le`, `lp_two_nat_fekete_nonvacuity_witness`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter NormedSpace Set
open scoped Topology

namespace Papers.arxiv_2411_17380

/-! ### 1. Convexity, uniform convexity, and subset uniform convexity -/

/-- A real normed space is strictly convex if and only if every pair of distinct unit vectors `u`
and `v` satisfies `‖u + v‖ < 2`. -/
theorem strictConvexSpace_iff_unit_sphere_norm_add_lt_two
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    StrictConvexSpace ℝ X ↔ ∀ u v : X, u ≠ v → ‖u‖ = 1 → ‖v‖ = 1 → ‖u + v‖ < 2 := by
  refine ⟨fun _ u v huv hu hv ↦ ?_, fun h ↦
    StrictConvexSpace.of_norm_add_ne_two fun u v hu hv huv ↦ (h u v huv hu hv).ne⟩
  have hlt := norm_combo_lt_of_ne hu.le hv.le huv one_half_pos one_half_pos (add_halves 1)
  have hhalf : ‖(1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v‖ = ‖u + v‖ / 2 := by
    rw [← smul_add, norm_smul, Real.norm_of_nonneg one_half_pos.le]
    ring
  linarith

/-- A seminormed real space is uniformly convex if and only if for every `ε > 0` there exists
`δ > 0` such that unit vectors `u, v` with `ε ≤ ‖u - v‖` satisfy `‖u + v‖ ≤ 2 - δ`. -/
theorem uniformConvexSpace_iff_unit_sphere {X : Type*} [SeminormedAddCommGroup X] :
    UniformConvexSpace X ↔
      ∀ ε > 0, ∃ δ > 0, ∀ u v : X, ‖u‖ = 1 → ‖v‖ = 1 → ε ≤ ‖u - v‖ → ‖u + v‖ ≤ 2 - δ := by
  refine ⟨fun h ε hε ↦ ?_, fun h ↦ ⟨fun ε hε ↦ ?_⟩⟩
  · obtain ⟨δ, hδ, huv⟩ := @UniformConvexSpace.uniform_convex X _ h ε hε
    exact ⟨δ, hδ, fun u v hu hv hsub ↦ huv hu hv hsub⟩
  · obtain ⟨δ, hδ, huv⟩ := h ε hε
    exact ⟨δ, hδ, fun u hu v hv hsub ↦ huv u v hu hv hsub⟩

/-- A subset `S` of a seminormed group `X` is uniformly convex if for every `ε > 0` there exists
`δ ∈ (0, 1)` such that all unit vectors `u, v ∈ S` with `ε ≤ ‖u - v‖` satisfy
`‖u + v‖ ≤ 2 - δ`. -/
def IsUniformConvexSet {X : Type*} [SeminormedAddCommGroup X] (S : Set X) : Prop :=
  ∀ ε > 0, ∃ δ ∈ Set.Ioo (0 : ℝ) 1,
    ∀ u ∈ S, ∀ v ∈ S, ‖u‖ = 1 → ‖v‖ = 1 → ε ≤ ‖u - v‖ → ‖u + v‖ ≤ 2 - δ

/-- Definitional equality expanding `IsUniformConvexSet`. -/
theorem isUniformConvexSet_def {X : Type*} [SeminormedAddCommGroup X] (S : Set X) :
    IsUniformConvexSet S = (∀ ε > 0, ∃ δ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ u ∈ S, ∀ v ∈ S, ‖u‖ = 1 → ‖v‖ = 1 → ε ≤ ‖u - v‖ → ‖u + v‖ ≤ 2 - δ) := rfl

/-- Characterization of `IsUniformConvexSet` in terms of separated unit vectors. -/
@[simp, grind =]
theorem isUniformConvexSet_iff {X : Type*} [SeminormedAddCommGroup X] {S : Set X} :
    IsUniformConvexSet S ↔ ∀ ε > 0, ∃ δ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ u ∈ S, ∀ v ∈ S, ‖u‖ = 1 → ‖v‖ = 1 → ε ≤ ‖u - v‖ → ‖u + v‖ ≤ 2 - δ := Iff.rfl

/-- Subset monotonicity of `IsUniformConvexSet`. -/
theorem IsUniformConvexSet.mono {X : Type*} [SeminormedAddCommGroup X] {S T : Set X}
    (hT : IsUniformConvexSet T) (hST : S ⊆ T) : IsUniformConvexSet S := by
  intro ε hε
  obtain ⟨δ, hδ, huv⟩ := hT ε hε
  exact ⟨δ, hδ, fun u hu v hv ↦ huv u (hST hu) v (hST hv)⟩

/-- Any subset disjoint from the unit sphere `Metric.sphere (0 : X) 1` is vacuously uniformly
convex. -/
theorem isUniformConvexSet_of_disjoint_sphere {X : Type*} [SeminormedAddCommGroup X]
    {S : Set X} (hS : Disjoint S (Metric.sphere (0 : X) 1)) : IsUniformConvexSet S := by
  intro ε _
  refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, fun u hu _ _ hu1 _ _ ↦ ?_⟩
  exact False.elim (Set.disjoint_left.mp hS hu (mem_sphere_zero_iff_norm.mpr hu1))

/-- The ambient space `Set.univ : Set X` is a uniformly convex subset if and only if `X` is a
`UniformConvexSpace`. -/
theorem isUniformConvexSet_univ_iff {X : Type*} [SeminormedAddCommGroup X] :
    IsUniformConvexSet (Set.univ : Set X) ↔ UniformConvexSpace X := by
  refine ⟨fun h ↦ ⟨fun ε hε ↦ ?_⟩, fun h ε hε ↦ ?_⟩
  · obtain ⟨δ, hδ, huv⟩ := h ε hε
    exact ⟨δ, hδ.1, fun u hu v hv hsub ↦ huv u (Set.mem_univ u) v (Set.mem_univ v) hu hv hsub⟩
  · obtain ⟨δ, hδ, huv⟩ := @UniformConvexSpace.uniform_convex X _ h ε hε
    refine ⟨min (δ / 2) (1 / 2), ⟨lt_min (half_pos hδ) (by norm_num),
      (min_le_right _ _).trans_lt (by norm_num)⟩, fun u _ v _ hu hv hsub ↦ ?_⟩
    exact (huv hu hv hsub).trans (by linarith [min_le_left (δ / 2) (1 / 2)])

/-! ### 2. Scalar norm Fekete helper -/

/-- If `v : ℕ → X` satisfies `‖v (n + m)‖ ≤ ‖v n + v m‖` for all `1 ≤ n, m`, then `n ↦ ‖v n‖`
is positive-index subadditive. -/
theorem posSubadditive_norm {X : Type*} [SeminormedAddCommGroup X] {v : ℕ → X}
    (hv : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → ‖v (n + m)‖ ≤ ‖v n + v m‖) :
    Subadditive.PosSubadditive (fun n : ℕ ↦ ‖v n‖) :=
  fun m n hm hn ↦ (hv m n hm hn).trans (norm_add_le (v m) (v n))

/-- The Fekete infimum `sInf {‖v n‖ / n | n ≥ 1}` associated with a sequence `v : ℕ → X`. -/
noncomputable def feketeNormLim {X : Type*} [SeminormedAddCommGroup X] (v : ℕ → X) : ℝ :=
  sInf ((fun n : ℕ ↦ ‖v n‖ / (n : ℝ)) '' Set.Ici 1)

/-- Definitional equality expanding `feketeNormLim`. -/
theorem feketeNormLim_def {X : Type*} [SeminormedAddCommGroup X] (v : ℕ → X) :
    feketeNormLim v = sInf ((fun n : ℕ ↦ ‖v n‖ / (n : ℝ)) '' Set.Ici 1) := rfl

private lemma bddBelow_norm_div_image {X : Type*} [SeminormedAddCommGroup X] (v : ℕ → X) :
    BddBelow ((fun n : ℕ ↦ ‖v n‖ / (n : ℝ)) '' Set.Ici 1) :=
  ⟨0, by rintro _ ⟨n, _, rfl⟩; positivity⟩

/-- `feketeNormLim v` is always nonnegative. -/
theorem feketeNormLim_nonneg {X : Type*} [SeminormedAddCommGroup X] (v : ℕ → X) :
    0 ≤ feketeNormLim v := by
  rw [feketeNormLim_def]
  exact le_csInf ⟨_, ⟨(1 : ℕ), (le_rfl : (1 : ℕ) ≤ 1), rfl⟩⟩
    (by rintro _ ⟨n, _, rfl⟩; positivity)

/-- For every `n ≥ 1`, `(n : ℝ) * feketeNormLim v ≤ ‖v n‖`. -/
theorem natCast_mul_feketeNormLim_le {X : Type*} [SeminormedAddCommGroup X] (v : ℕ → X)
    {n : ℕ} (hn : 1 ≤ n) : (n : ℝ) * feketeNormLim v ≤ ‖v n‖ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hle : feketeNormLim v ≤ ‖v n‖ / (n : ℝ) := by
    rw [feketeNormLim_def]
    exact csInf_le (bddBelow_norm_div_image v) ⟨n, hn, rfl⟩
  exact ((le_div_iff₀ hn_pos).mp hle).trans_eq' (mul_comm _ _)

/-- If `0 < feketeNormLim v`, then `v n ≠ 0` for every `n ≥ 1`. -/
theorem ne_zero_of_feketeNormLim_pos {X : Type*} [SeminormedAddCommGroup X] {v : ℕ → X}
    (hpos : 0 < feketeNormLim v) {n : ℕ} (hn : 1 ≤ n) : v n ≠ 0 := by
  intro hv0
  have hle := natCast_mul_feketeNormLim_le v hn
  rw [hv0, norm_zero] at hle
  have hmul_pos : 0 < (n : ℝ) * feketeNormLim v := mul_pos (Nat.cast_pos.mpr hn) hpos
  linarith

/-- If `v : ℕ → X` satisfies `‖v (n + m)‖ ≤ ‖v n + v m‖` for `1 ≤ n, m`, then `‖v n‖ / n`
converges to `feketeNormLim v`. -/
theorem tendsto_norm_div_feketeNormLim {X : Type*} [SeminormedAddCommGroup X] {v : ℕ → X}
    (hv : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → ‖v (n + m)‖ ≤ ‖v n + v m‖) :
    Tendsto (fun n : ℕ ↦ ‖v n‖ / (n : ℝ)) atTop (𝓝 (feketeNormLim v)) := by
  let a : ℕ → ℝ := Subadditive.posZeroExtend (fun n : ℕ ↦ ‖v n‖)
  have ha : Subadditive a :=
    Subadditive.subadditive_posZeroExtend_iff.mpr (posSubadditive_norm hv)
  have hbdd : BddBelow (Set.range fun n : ℕ ↦ a n / (n : ℝ)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · dsimp only [a]
      rw [Subadditive.posZeroExtend_of_pos _ hn]
      positivity
  have hlim_a : Tendsto (fun n : ℕ ↦ a n / (n : ℝ)) atTop (𝓝 ha.lim) := ha.tendsto_lim hbdd
  have hlim_v : Tendsto (fun n : ℕ ↦ ‖v n‖ / (n : ℝ)) atTop (𝓝 ha.lim) :=
    hlim_a.congr' (Subadditive.posZeroExtend_div_eventuallyEq (fun n ↦ ‖v n‖))
  have h1 : ha.lim ≤ feketeNormLim v := by
    rw [feketeNormLim_def]
    refine le_csInf ⟨_, ⟨(1 : ℕ), (le_rfl : (1 : ℕ) ≤ 1), rfl⟩⟩ ?_
    rintro _ ⟨n, hn, rfl⟩
    have hdiv := ha.lim_le_div hbdd (Nat.ne_of_gt hn)
    dsimp only [a] at hdiv; rwa [Subadditive.posZeroExtend_of_pos _ hn] at hdiv
  have h2 : feketeNormLim v ≤ ha.lim :=
    ge_of_tendsto hlim_v ((eventually_ge_atTop 1).mono fun n hn ↦ (le_div_iff₀
      (Nat.cast_pos.mpr hn)).mpr ((mul_comm _ _).trans_le (natCast_mul_feketeNormLim_le v hn)))
  rwa [le_antisymm h1 h2] at hlim_v

/-- Any limit of `‖v n‖ / n` for a sequence satisfying `‖v (n + m)‖ ≤ ‖v n + v m‖` coincides with
`feketeNormLim v`. -/
theorem feketeNormLim_eq_of_tendsto {X : Type*} [SeminormedAddCommGroup X] {v : ℕ → X}
    (hv : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → ‖v (n + m)‖ ≤ ‖v n + v m‖) {L : ℝ}
    (hlim : Tendsto (fun n : ℕ ↦ ‖v n‖ / (n : ℝ)) atTop (𝓝 L)) :
    feketeNormLim v = L :=
  tendsto_nhds_unique (tendsto_norm_div_feketeNormLim hv) hlim

/-! ### 3. Geometric contraction lemma on uniformly convex sets and spaces -/

/-- Geometric contraction for separated directions on a uniformly convex subset `S`: for any
`C > 0` and `ε > 0`, there exists `γ ∈ [0, 1)` such that whenever nonzero vectors `u, v` have
unit directions in `S` separated by at least `ε` and satisfy `‖v‖ ≤ C * ‖u‖`, we have
`‖u + v‖ ≤ ‖u‖ + γ * ‖v‖`. -/
theorem IsUniformConvexSet.exists_lt_one_norm_add_le_of_ratio
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {S : Set X} (hS : IsUniformConvexSet S) {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    ∃ γ ∈ Set.Ico (0 : ℝ) 1, ∀ {u v : X}, u ≠ 0 → v ≠ 0 →
      ‖u‖⁻¹ • u ∈ S → ‖v‖⁻¹ • v ∈ S →
      ε ≤ ‖‖u‖⁻¹ • u - ‖v‖⁻¹ • v‖ → ‖v‖ ≤ C * ‖u‖ → ‖u + v‖ ≤ ‖u‖ + γ * ‖v‖ := by
  obtain ⟨δ, hδ, hδ_uc⟩ := (isUniformConvexSet_iff.mp hS) ε hε
  set M : ℝ := max C 1
  have hM_pos : 0 < M := zero_lt_one.trans_le (le_max_right C 1)
  have hM_ne : M ≠ 0 := hM_pos.ne'
  refine ⟨1 - δ / (2 * M), ⟨sub_nonneg.mpr ((div_lt_one (by positivity)).mpr
      (by linarith [hδ.2, le_max_right C 1])).le, sub_lt_self 1 (div_pos hδ.1 (by positivity))⟩,
    fun {u v} hu hv huS hvS hsep hnorm ↦ ?_⟩
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let t : ℝ := ‖v‖ / (2 * M * ‖u‖)
  have ht_le : t ≤ 1 / 2 := by
    dsimp only [t]; rw [div_le_div_iff₀ (by positivity) zero_lt_two]
    have hv_le_M : ‖v‖ ≤ M * ‖u‖ :=
      hnorm.trans (mul_le_mul_of_nonneg_right (le_max_left C 1) hu_pos.le)
    linarith
  have h1mt_nonneg : 0 ≤ 1 - t := by linarith
  let u₁ : X := t • u
  let u₂ : X := (1 - t) • u
  let α : ℝ := (2 * M - 1) / (2 * M)
  let β : ℝ := (2 * M)⁻¹
  have hα_nonneg : 0 ≤ α := div_nonneg (by linarith [le_max_right C 1]) (by positivity)
  have hu_split : u = u₁ + u₂ := by dsimp only [u₁, u₂]; rw [← add_smul, add_sub_cancel, one_smul]
  have hv_split : v = α • v + β • v := by
    dsimp only [α, β]; rw [← add_smul, show (2 * M - 1) / (2 * M) + (2 * M)⁻¹ = 1 by
      field_simp [hM_ne]; ring, one_smul]
  have h_sum_split : u + v = u₂ + α • v + (u₁ + β • v) := calc
    u + v = (u₁ + u₂) + (α • v + β • v) := by rw [← hu_split, ← hv_split]
    _ = u₂ + α • v + (u₁ + β • v) := by abel
  have h_mid : u₁ + β • v = (‖v‖ / (2 * M)) • (‖u‖⁻¹ • u + ‖v‖⁻¹ • v) := by
    have hu₁_eq : u₁ = (‖v‖ / (2 * M)) • (‖u‖⁻¹ • u) := by
      dsimp only [u₁, t]; rw [smul_smul]; congr 1; field_simp [hu_pos.ne', hM_ne]
    have hβv_eq : β • v = (‖v‖ / (2 * M)) • (‖v‖⁻¹ • v) := by
      dsimp only [β]; rw [smul_smul]; congr 1; field_simp [hv_pos.ne', hM_ne]
    rw [hu₁_eq, hβv_eq, ← smul_add]
  have h_uc := hδ_uc _ huS _ hvS
    (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hu_pos.ne'])
    (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv_pos.ne']) hsep
  have h_norm_mid : ‖u₁ + β • v‖ ≤ (‖v‖ / (2 * M)) * (2 - δ) := by
    rw [h_mid, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left h_uc (by positivity)
  have h_norm_u₂ : ‖u₂‖ = ‖u‖ - ‖v‖ / (2 * M) := by
    have htu : t * ‖u‖ = ‖v‖ / (2 * M) := by dsimp only [t]; field_simp [hu_pos.ne', hM_ne]
    dsimp only [u₂]; rw [norm_smul, Real.norm_of_nonneg h1mt_nonneg, sub_mul, one_mul, htu]
  have h_norm_αv : ‖α • v‖ = α * ‖v‖ := by rw [norm_smul, Real.norm_of_nonneg hα_nonneg]
  calc
    ‖u + v‖ = ‖u₂ + α • v + (u₁ + β • v)‖ := by rw [h_sum_split]
    _ ≤ ‖u₂‖ + ‖α • v‖ + ‖u₁ + β • v‖ := norm_add₃_le
    _ ≤ (‖u‖ - ‖v‖ / (2 * M)) + α * ‖v‖ + (‖v‖ / (2 * M)) * (2 - δ) := by
      rw [← h_norm_u₂, ← h_norm_αv]; gcongr
    _ = ‖u‖ + (1 - δ / (2 * M)) * ‖v‖ := by dsimp only [α]; field_simp [hM_ne]; ring

/-- Geometric contraction in `[0, 1)` for arbitrary positive ratio bound `C > 0` in a uniformly
convex normed space. -/
theorem exists_mem_Ico_norm_add_le_of_ratio {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [UniformConvexSpace X] {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    ∃ γ ∈ Set.Ico (0 : ℝ) 1, ∀ {u v : X}, u ≠ 0 → v ≠ 0 →
      ε ≤ ‖‖u‖⁻¹ • u - ‖v‖⁻¹ • v‖ → ‖v‖ ≤ C * ‖u‖ → ‖u + v‖ ≤ ‖u‖ + γ * ‖v‖ := by
  obtain ⟨γ, hγ, h⟩ :=
    (isUniformConvexSet_univ_iff (X := X).mpr inferInstance).exists_lt_one_norm_add_le_of_ratio
      hC hε
  exact ⟨γ, hγ, fun hu hv hsep hnorm ↦ h hu hv (Set.mem_univ _) (Set.mem_univ _) hsep hnorm⟩

/-- Geometric contraction for arbitrary positive ratio bound `C > 0` in a uniformly convex normed
space. -/
theorem exists_lt_one_norm_add_le_of_ratio {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [UniformConvexSpace X] {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    ∃ γ < 1, ∀ {u v : X}, u ≠ 0 → v ≠ 0 →
      ε ≤ ‖‖u‖⁻¹ • u - ‖v‖⁻¹ • v‖ → ‖v‖ ≤ C * ‖u‖ → ‖u + v‖ ≤ ‖u‖ + γ * ‖v‖ :=
  let ⟨γ, hγ, h⟩ := exists_mem_Ico_norm_add_le_of_ratio (X := X) hC hε
  ⟨γ, hγ.2, h⟩

/-- Geometric contraction with ratio bound `‖v‖ ≤ 2 * ‖u‖` in a uniformly convex normed space. -/
theorem exists_lt_one_norm_add_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [UniformConvexSpace X] {ε : ℝ} (hε : 0 < ε) :
    ∃ γ < 1, ∀ {u v : X}, u ≠ 0 → v ≠ 0 →
      ε ≤ ‖‖u‖⁻¹ • u - ‖v‖⁻¹ • v‖ → ‖v‖ ≤ 2 * ‖u‖ → ‖u + v‖ ≤ ‖u‖ + γ * ‖v‖ :=
  exists_lt_one_norm_add_le_of_ratio zero_lt_two hε

/-- A real normed space is uniformly convex if and only if it satisfies the geometric contraction
bound for separated vectors with `‖v‖ ≤ 2 * ‖u‖`. -/
theorem uniformConvexSpace_iff_exists_lt_one_norm_add_le
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    UniformConvexSpace X ↔ ∀ ε > 0, ∃ γ < 1, ∀ {u v : X}, u ≠ 0 → v ≠ 0 →
      ε ≤ ‖‖u‖⁻¹ • u - ‖v‖⁻¹ • v‖ → ‖v‖ ≤ 2 * ‖u‖ → ‖u + v‖ ≤ ‖u‖ + γ * ‖v‖ := by
  refine ⟨fun h ε hε ↦ @exists_lt_one_norm_add_le X _ _ h ε hε, fun h ↦ ?_⟩
  rw [uniformConvexSpace_iff_unit_sphere]
  intro ε hε
  obtain ⟨γ, hγ, hcont⟩ := h ε hε
  refine ⟨1 - γ, sub_pos.mpr hγ, fun u v hu hv hsub ↦ ?_⟩
  have hu0 : u ≠ 0 := by intro h0; rw [h0, norm_zero] at hu; norm_num at hu
  have hv0 : v ≠ 0 := by intro h0; rw [h0, norm_zero] at hv; norm_num at hv
  have hsep : ε ≤ ‖‖u‖⁻¹ • u - ‖v‖⁻¹ • v‖ := by
    simpa [hu, hv] using hsub
  have hle : ‖u + v‖ ≤ ‖u‖ + γ * ‖v‖ := hcont hu0 hv0 hsep (by linarith)
  rw [hu, hv] at hle
  linarith

/-! ### 4. Bounded-ratio oscillation, Cauchy engine, and main theorem -/

private lemma norm_le_two_mul_of_le {X : Type*} [SeminormedAddCommGroup X] {v : ℕ → X}
    {a p : ℕ} {δ : ℝ} (ha : 1 ≤ a) (hap : a ≤ p) (hδ : δ < 1)
    (hupper : ‖v a‖ / (a : ℝ) < 1 + δ) (hlower : (p : ℝ) ≤ ‖v p‖) :
    ‖v a‖ ≤ 2 * ‖v p‖ := by
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  calc
    ‖v a‖ ≤ (1 + δ) * (a : ℝ) := ((div_lt_iff₀ ha_pos).mp hupper).le
    _ ≤ 2 * (a : ℝ) := by nlinarith
    _ ≤ 2 * (p : ℝ) := by gcongr
    _ ≤ 2 * ‖v p‖ := by gcongr

private lemma false_of_fekete_ratio_bound {a b c k δ γ : ℝ} (ha : 0 < a) (hk : 0 < k)
    (hδ : 0 ≤ δ) (hbc : b ≤ c * k * a) (hgap : c * δ < 1 - (1 + δ) * γ)
    (hcomb : k * a + b ≤ (1 + δ) * b + k * γ * ((1 + δ) * a)) : False := by
  have h1 : (1 - (1 + δ) * γ) * (k * a) ≤ δ * b := by linarith
  have h2 : (1 - (1 + δ) * γ) * (k * a) ≤ (c * δ) * (k * a) :=
    h1.trans ((mul_le_mul_of_nonneg_left hbc hδ).trans_eq (by ring))
  linarith [le_of_mul_le_mul_right h2 (mul_pos hk ha)]

private lemma norm_unit_sub_lt_of_le_four_mul_one
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {v : ℕ → X}
    (hUC : IsUniformConvexSet ((fun n : ℕ ↦ ‖v n‖⁻¹ • v n) '' Set.Ici 1))
    (hv : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → ‖v (n + m)‖ ≤ ‖v n + v m‖)
    (hlim : Tendsto (fun n : ℕ ↦ ‖v n‖ / (n : ℝ)) atTop (𝓝 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n m : ℕ, N ≤ n → n ≤ m → m ≤ 4 * n →
      ‖‖v n‖⁻¹ • v n - ‖v m‖⁻¹ • v m‖ < ε := by
  have hFekete : feketeNormLim v = 1 := feketeNormLim_eq_of_tendsto hv hlim
  have h_lower : ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ ‖v k‖ := fun k hk ↦ by
    simpa [hFekete] using natCast_mul_feketeNormLim_le v hk
  obtain ⟨γ, hγ, hcontr⟩ := hUC.exists_lt_one_norm_add_le_of_ratio zero_lt_two hε
  set δ : ℝ := (1 - γ) / 10
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith [hγ.2]
  have hδ_lt1 : δ < 1 := by dsimp only [δ]; linarith [hγ.1]
  have hδ_gap : 4 * δ < 1 - (1 + δ) * γ := by
    have h1 : (4 + γ) * δ < 5 * δ := by nlinarith [hγ.2]
    have h2 : 5 * δ < 1 - γ := by dsimp only [δ]; linarith [hγ.2]
    linarith
  obtain ⟨N₀, hN₀⟩ :=
    eventually_atTop.mp (hlim.eventually (Iio_mem_nhds (lt_add_of_pos_right 1 hδ_pos)))
  refine ⟨max N₀ 1, le_max_right N₀ 1, fun n m hn hnm hm4 ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_right N₀ 1).trans hn
  have hm1 : 1 ≤ m := hn1.trans hnm
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  have hn_div := hN₀ n ((le_max_left N₀ 1).trans hn)
  have hm_div := hN₀ m ((le_max_left N₀ 1).trans (hn.trans hnm))
  by_contra! hsep
  have hvn0 : v n ≠ 0 :=
    ne_zero_of_feketeNormLim_pos (by linarith [hFekete] : 0 < feketeNormLim v) hn1
  have hvm0 : v m ≠ 0 :=
    ne_zero_of_feketeNormLim_pos (by linarith [hFekete] : 0 < feketeNormLim v) hm1
  have hratio : ‖v n‖ ≤ 2 * ‖v m‖ :=
    norm_le_two_mul_of_le hn1 hnm hδ_lt1 hn_div (h_lower m hm1)
  have hadd := hcontr hvm0 hvn0 (mem_image_of_mem _ hm1) (mem_image_of_mem _ hn1)
    (by rwa [norm_sub_rev]) hratio
  have hn_upper : ‖v n‖ ≤ (1 + δ) * (n : ℝ) := ((div_lt_iff₀ hn_pos).mp hn_div).le
  have hm_upper : ‖v m‖ ≤ (1 + δ) * (m : ℝ) := ((div_lt_iff₀ hm_pos).mp hm_div).le
  have hcomb : (1 : ℝ) * (n : ℝ) + (m : ℝ) ≤
      (1 + δ) * (m : ℝ) + 1 * γ * ((1 + δ) * (n : ℝ)) := calc
    (1 : ℝ) * (n : ℝ) + (m : ℝ) = ((m + n : ℕ) : ℝ) := by push_cast; ring
    _ ≤ ‖v (m + n)‖ := h_lower (m + n) (le_add_right hm1)
    _ ≤ ‖v m + v n‖ := hv m n hm1 hn1
    _ ≤ ‖v m‖ + γ * ‖v n‖ := hadd
    _ ≤ (1 + δ) * (m : ℝ) + 1 * γ * ((1 + δ) * (n : ℝ)) := by
      have : γ * ‖v n‖ ≤ γ * ((1 + δ) * (n : ℝ)) := mul_le_mul_of_nonneg_left hn_upper hγ.1
      linarith
  exact false_of_fekete_ratio_bound (c := 4) hn_pos one_pos hδ_pos.le
    (by simpa only [mul_one] using (by exact_mod_cast hm4 : (m : ℝ) ≤ 4 * (n : ℝ))) hδ_gap hcomb

private lemma cauchySeq_inv_norm_smul_one
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {v : ℕ → X}
    (hUC : IsUniformConvexSet ((fun n : ℕ ↦ ‖v n‖⁻¹ • v n) '' Set.Ici 1))
    (hv : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → ‖v (n + m)‖ ≤ ‖v n + v m‖)
    (hlim : Tendsto (fun n : ℕ ↦ ‖v n‖ / (n : ℝ)) atTop (𝓝 1)) :
    CauchySeq (fun n : ℕ ↦ ‖v n‖⁻¹ • v n) := by
  have hFekete : feketeNormLim v = 1 := feketeNormLim_eq_of_tendsto hv hlim
  have h_lower : ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ ‖v k‖ := fun k hk ↦ by
    simpa [hFekete] using natCast_mul_feketeNormLim_le v hk
  rw [Metric.cauchySeq_iff]
  intro ε₀ hε₀
  set ε : ℝ := ε₀ / 2
  have hε : 0 < ε := half_pos hε₀
  obtain ⟨γ, hγ, hcontr⟩ := hUC.exists_lt_one_norm_add_le_of_ratio zero_lt_two hε
  set δ : ℝ := (1 - γ) / 4
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith [hγ.2]
  have hδ_lt1 : δ < 1 := by dsimp only [δ]; linarith [hγ.1]
  have hδ_gap : δ < 1 - (1 + δ) * γ := by
    have h1 : (1 + γ) * δ < 2 * δ := by nlinarith [hγ.2]
    have h2 : 2 * δ < 1 - γ := by dsimp only [δ]; linarith [hγ.2]
    linarith
  obtain ⟨N₁, hN₁_ge1, hprop⟩ := norm_unit_sub_lt_of_le_four_mul_one hUC hv hlim hε
  obtain ⟨N₂, hN₂⟩ :=
    eventually_atTop.mp (hlim.eventually (Iio_mem_nhds (lt_add_of_pos_right 1 hδ_pos)))
  set N : ℕ := max N₁ N₂
  refine ⟨N, fun n hn m hm ↦ ?_⟩
  suffices hord : ∀ a b : ℕ, N ≤ a → a ≤ b →
      ‖‖v a‖⁻¹ • v a - ‖v b‖⁻¹ • v b‖ < ε₀ by
    rcases le_total n m with hnm | hmn
    · simpa [dist_eq_norm] using hord n m hn hnm
    · simpa [dist_eq_norm, norm_sub_rev] using hord m n hm hmn
  intro a b ha hab
  rcases le_or_gt b (4 * a) with hb4 | hb4
  · exact (hprop a b ((le_max_left N₁ N₂).trans ha) hab hb4).trans (by dsimp only [ε]; linarith)
  · by_contra! hsep2
    have h2ε : 2 * ε ≤ ‖‖v a‖⁻¹ • v a - ‖v b‖⁻¹ • v b‖ := by dsimp only [ε]; linarith
    have ha1 : 1 ≤ a := hN₁_ge1.trans ((le_max_left N₁ N₂).trans ha)
    have hb1 : 1 ≤ b := ha1.trans hab
    set k : ℕ := (b + a - 1) / a
    have hdiv_eq : k * a + (b + a - 1) % a = b + a - 1 := by
      rw [mul_comm]; exact Nat.div_add_mod (b + a - 1) a
    have hmod_lt : (b + a - 1) % a < a := Nat.mod_lt (b + a - 1) ha1
    have hb_le_ka : b ≤ k * a := by omega
    have hk_pos : 1 ≤ k := Nat.div_pos (by omega) ha1
    have ha_div := hN₂ a ((le_max_right N₁ N₂).trans ha)
    have hva0 : v a ≠ 0 :=
      ne_zero_of_feketeNormLim_pos (by linarith [hFekete] : 0 < feketeNormLim v) ha1
    have h_ind : ∀ r : ℕ, r ≤ k → ‖v (r * a + b)‖ ≤ ‖v b‖ + (r : ℝ) * γ * ‖v a‖ := by
      intro r hr
      induction r with
      | zero => simp
      | succ r ih =>
        have hr1_le_k : (r + 1) * a ≤ k * a := Nat.mul_le_mul_right a hr
        rw [Nat.add_one_mul] at hr1_le_k
        have hra_lt_b : r * a < b := by omega
        set p : ℕ := r * a + b
        have hp1 : 1 ≤ p := hb1.trans (Nat.le_add_left b (r * a))
        have hbp : b ≤ p := Nat.le_add_left b (r * a)
        have h_bp_close : ‖‖v b‖⁻¹ • v b - ‖v p‖⁻¹ • v p‖ < ε :=
          hprop b p ((le_max_left N₁ N₂).trans (ha.trans hab)) hbp (by dsimp only [p]; omega)
        have h_ap_sep : ε ≤ ‖‖v p‖⁻¹ • v p - ‖v a‖⁻¹ • v a‖ := by
          have htri : ‖‖v a‖⁻¹ • v a - ‖v b‖⁻¹ • v b‖ ≤
              ‖‖v a‖⁻¹ • v a - ‖v p‖⁻¹ • v p‖ + ‖‖v p‖⁻¹ • v p - ‖v b‖⁻¹ • v b‖ := by
            rw [show ‖v a‖⁻¹ • v a - ‖v b‖⁻¹ • v b =
              (‖v a‖⁻¹ • v a - ‖v p‖⁻¹ • v p) + (‖v p‖⁻¹ • v p - ‖v b‖⁻¹ • v b) by abel]
            exact norm_add_le _ _
          rw [norm_sub_rev (‖v p‖⁻¹ • v p) (‖v b‖⁻¹ • v b)] at htri
          rw [norm_sub_rev (‖v p‖⁻¹ • v p) (‖v a‖⁻¹ • v a)]; linarith
        have hvp0 : v p ≠ 0 :=
          ne_zero_of_feketeNormLim_pos (by linarith [hFekete] : 0 < feketeNormLim v) hp1
        have hstep := hcontr hvp0 hva0 (mem_image_of_mem _ hp1) (mem_image_of_mem _ ha1)
          h_ap_sep (norm_le_two_mul_of_le ha1 (hab.trans hbp) hδ_lt1 ha_div (h_lower p hp1))
        calc
          ‖v ((r + 1) * a + b)‖ = ‖v (p + a)‖ := by rw [show (r + 1) * a + b = p + a by
            dsimp only [p]; ring]
          _ ≤ ‖v p + v a‖ := hv p a hp1 ha1
          _ ≤ ‖v p‖ + γ * ‖v a‖ := hstep
          _ ≤ (‖v b‖ + (r : ℝ) * γ * ‖v a‖) + γ * ‖v a‖ := by
            linarith [ih (Nat.lt_of_succ_le hr).le]
          _ = ‖v b‖ + ((r + 1 : ℕ) : ℝ) * γ * ‖v a‖ := by push_cast; ring
    have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha1
    have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb1
    have ha_upper : ‖v a‖ ≤ (1 + δ) * (a : ℝ) := ((div_lt_iff₀ ha_pos).mp ha_div).le
    have hb_upper : ‖v b‖ ≤ (1 + δ) * (b : ℝ) :=
      ((div_lt_iff₀ hb_pos).mp (hN₂ b ((le_max_right N₁ N₂).trans (ha.trans hab)))).le
    have hk_cast_nonneg : (0 : ℝ) ≤ (k : ℝ) * γ := mul_nonneg (Nat.cast_nonneg k) hγ.1
    have hcomb : (k : ℝ) * (a : ℝ) + (b : ℝ) ≤
        (1 + δ) * (b : ℝ) + (k : ℝ) * γ * ((1 + δ) * (a : ℝ)) := calc
      (k : ℝ) * (a : ℝ) + (b : ℝ) = ((k * a + b : ℕ) : ℝ) := by push_cast; ring
      _ ≤ ‖v (k * a + b)‖ := h_lower (k * a + b) (hb1.trans (Nat.le_add_left b (k * a)))
      _ ≤ ‖v b‖ + (k : ℝ) * γ * ‖v a‖ := h_ind k le_rfl
      _ ≤ (1 + δ) * (b : ℝ) + (k : ℝ) * γ * ((1 + δ) * (a : ℝ)) := by gcongr
    exact false_of_fekete_ratio_bound (c := 1) ha_pos (Nat.cast_pos.mpr hk_pos) hδ_pos.le
      (by simpa only [one_mul] using (by exact_mod_cast hb_le_ka : (b : ℝ) ≤ (k : ℝ) * (a : ℝ)))
      (by simpa only [one_mul] using hδ_gap) hcomb

private lemma inv_norm_smul_const_smul {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {c : ℝ} (hc : 0 < c) (x : X) :
    ‖c • x‖⁻¹ • (c • x) = ‖x‖⁻¹ • x := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [norm_smul, Real.norm_of_nonneg hc.le, smul_smul]
    congr 1; field_simp [hc.ne', (norm_pos_iff.mpr hx).ne']

private lemma scaled_inv_smul_props {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {v : ℕ → X} (hUC : IsUniformConvexSet ((fun n : ℕ ↦ ‖v n‖⁻¹ • v n) '' Set.Ici 1))
    (hv : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → ‖v (n + m)‖ ≤ ‖v n + v m‖)
    {L : ℝ} (hL : 0 < L) (hlim : Tendsto (fun n : ℕ ↦ ‖v n‖ / (n : ℝ)) atTop (𝓝 L)) :
    let w : ℕ → X := fun n ↦ L⁻¹ • v n
    (∀ n : ℕ, ‖w n‖⁻¹ • w n = ‖v n‖⁻¹ • v n) ∧
      IsUniformConvexSet ((fun n : ℕ ↦ ‖w n‖⁻¹ • w n) '' Set.Ici 1) ∧
      (∀ n m : ℕ, 1 ≤ n → 1 ≤ m → ‖w (n + m)‖ ≤ ‖w n + w m‖) ∧
      Tendsto (fun n : ℕ ↦ ‖w n‖ / (n : ℝ)) atTop (𝓝 1) := by
  intro w
  have hunit_eq : ∀ n : ℕ, ‖w n‖⁻¹ • w n = ‖v n‖⁻¹ • v n :=
    fun n ↦ inv_norm_smul_const_smul (inv_pos.mpr hL) (v n)
  have hwUC : IsUniformConvexSet ((fun n : ℕ ↦ ‖w n‖⁻¹ • w n) '' Set.Ici 1) := by
    simpa only [hunit_eq] using hUC
  have hw_sub : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → ‖w (n + m)‖ ≤ ‖w n + w m‖ := fun n m hn hm ↦ by
    dsimp only [w]; rw [← smul_add, norm_smul, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hL).le]
    exact mul_le_mul_of_nonneg_left (hv n m hn hm) (inv_pos.mpr hL).le
  have hw_lim : Tendsto (fun n : ℕ ↦ ‖w n‖ / (n : ℝ)) atTop (𝓝 1) := by
    have h_eq : (fun n : ℕ ↦ ‖w n‖ / (n : ℝ)) = fun n : ℕ ↦ L⁻¹ * (‖v n‖ / (n : ℝ)) := by
      ext n; dsimp only [w]; rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hL).le, mul_div_assoc]
    rw [h_eq, ← inv_mul_cancel₀ hL.ne']; exact hlim.const_mul L⁻¹
  exact ⟨hunit_eq, hwUC, hw_sub, hw_lim⟩

/-- Bounded-ratio closeness of normalized vectors `‖v n‖⁻¹ • v n` on a uniformly convex image
subset: if `‖v (n + m)‖ ≤ ‖v n + v m‖` for `1 ≤ n, m`, `‖v n‖ / n → L > 0`, and the image of
unit directions is uniformly convex, then `‖‖v n‖⁻¹ • v n - ‖v m‖⁻¹ • v m‖ < ε` for all
sufficiently large `N ≤ n ≤ m ≤ 4 * n`. -/
theorem IsUniformConvexSet.norm_unit_sub_lt_of_le_four_mul
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {v : ℕ → X}
    (hUC : IsUniformConvexSet ((fun n : ℕ ↦ ‖v n‖⁻¹ • v n) '' Set.Ici 1))
    (hv : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → ‖v (n + m)‖ ≤ ‖v n + v m‖)
    {L : ℝ} (hL : 0 < L) (hlim : Tendsto (fun n : ℕ ↦ ‖v n‖ / (n : ℝ)) atTop (𝓝 L))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n m : ℕ, N ≤ n → n ≤ m → m ≤ 4 * n →
      ‖‖v n‖⁻¹ • v n - ‖v m‖⁻¹ • v m‖ < ε := by
  obtain ⟨hunit_eq, hwUC, hw_sub, hw_lim⟩ := scaled_inv_smul_props hUC hv hL hlim
  obtain ⟨N, hN1, hclose⟩ := norm_unit_sub_lt_of_le_four_mul_one hwUC hw_sub hw_lim hε
  exact ⟨N, hN1, fun n m hn hnm hm4 ↦ by simpa only [hunit_eq] using hclose n m hn hnm hm4⟩

/-- Cauchyness of the unit direction sequence `n ↦ ‖v n‖⁻¹ • v n` when `‖v (n + m)‖ ≤ ‖v n + v m‖`
for `1 ≤ n, m`, `‖v n‖ / n → L > 0`, and the image of unit directions is uniformly convex. -/
theorem IsUniformConvexSet.cauchySeq_inv_norm_smul
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {v : ℕ → X}
    (hUC : IsUniformConvexSet ((fun n : ℕ ↦ ‖v n‖⁻¹ • v n) '' Set.Ici 1))
    (hv : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → ‖v (n + m)‖ ≤ ‖v n + v m‖)
    {L : ℝ} (hL : 0 < L) (hlim : Tendsto (fun n : ℕ ↦ ‖v n‖ / (n : ℝ)) atTop (𝓝 L)) :
    CauchySeq (fun n : ℕ ↦ ‖v n‖⁻¹ • v n) := by
  obtain ⟨hunit_eq, hwUC, hw_sub, hw_lim⟩ := scaled_inv_smul_props hUC hv hL hlim
  have hfun : (fun n : ℕ ↦ ‖L⁻¹ • v n‖⁻¹ • (L⁻¹ • v n)) = fun n ↦ ‖v n‖⁻¹ • v n :=
    funext hunit_eq
  rw [← hfun]
  exact cauchySeq_inv_norm_smul_one hwUC hw_sub hw_lim

/-- In a Banach space, if `v : ℕ → X` satisfies `‖v (n + m)‖ ≤ ‖v n + v m‖` for `1 ≤ n, m`,
`0 < feketeNormLim v`, and the image `{‖v n‖⁻¹ • v n | 1 ≤ n}` is uniformly convex, then
`(n : ℝ)⁻¹ • v n` converges in `X`. -/
theorem exists_tendsto_inv_smul_of_isUniformConvexSet
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] {v : ℕ → X}
    (hv : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → ‖v (n + m)‖ ≤ ‖v n + v m‖)
    (hpos : 0 < feketeNormLim v)
    (hUC : IsUniformConvexSet ((fun n : ℕ ↦ ‖v n‖⁻¹ • v n) '' Set.Ici 1)) :
    ∃ l : X, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • v n) atTop (𝓝 l) := by
  have hlim : Tendsto (fun n : ℕ ↦ ‖v n‖ / (n : ℝ)) atTop (𝓝 (feketeNormLim v)) :=
    tendsto_norm_div_feketeNormLim hv
  have hcauchy : CauchySeq (fun n : ℕ ↦ ‖v n‖⁻¹ • v n) :=
    hUC.cauchySeq_inv_norm_smul hv hpos hlim
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨feketeNormLim v • u, (hlim.smul hu).congr' ?_⟩
  refine (eventually_ge_atTop 1).mono fun n hn ↦ ?_
  have hvn0 : v n ≠ 0 := ne_zero_of_feketeNormLim_pos hpos hn
  have hnorm0 : ‖v n‖ ≠ 0 := (norm_pos_iff.mpr hvn0).ne'
  dsimp only
  rw [smul_smul, div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ hnorm0, one_mul]

/-- In a uniformly convex normed space, if `v : ℕ → X` satisfies `‖v (n + m)‖ ≤ ‖v n + v m‖`
for `1 ≤ n, m` and `‖v n‖ / n → 1`, then for every `ε > 0` there exists `N ≥ 1` such that
`‖‖v n‖⁻¹ • v n - ‖v m‖⁻¹ • v m‖ < ε` whenever `N ≤ n ≤ m ≤ 4 * n`. -/
theorem norm_unit_sub_lt_of_le_four_mul {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [UniformConvexSpace X] {v : ℕ → X}
    (hv : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → ‖v (n + m)‖ ≤ ‖v n + v m‖)
    (hlim : Tendsto (fun n : ℕ ↦ ‖v n‖ / (n : ℝ)) atTop (𝓝 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n m : ℕ, N ≤ n → n ≤ m → m ≤ 4 * n →
      ‖‖v n‖⁻¹ • v n - ‖v m‖⁻¹ • v m‖ < ε :=
  ((isUniformConvexSet_univ_iff.mpr inferInstance).mono
    (Set.subset_univ _)).norm_unit_sub_lt_of_le_four_mul hv zero_lt_one hlim hε

/-- Banach-space Fekete lemma: if `v : ℕ → X` is a sequence in a uniformly convex Banach space
satisfying `‖v (n + m)‖ ≤ ‖v n + v m‖` for all `1 ≤ n, m`, then `(n : ℝ)⁻¹ • v n` converges
in `X`. -/
theorem exists_tendsto_inv_smul_of_norm_add_le {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [UniformConvexSpace X]
    {v : ℕ → X} (hv : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → ‖v (n + m)‖ ≤ ‖v n + v m‖) :
    ∃ l : X, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • v n) atTop (𝓝 l) := by
  rcases eq_or_lt_of_le (feketeNormLim_nonneg v) with hzero | hpos
  · refine ⟨0, tendsto_zero_iff_norm_tendsto_zero.mpr ?_⟩
    have hlim : Tendsto (fun n : ℕ ↦ ‖v n‖ / (n : ℝ)) atTop (𝓝 0) := by
      simpa only [← hzero] using tendsto_norm_div_feketeNormLim hv
    refine hlim.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
    dsimp only
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)), inv_mul_eq_div]
  · exact exists_tendsto_inv_smul_of_isUniformConvexSet hv hpos
      ((isUniformConvexSet_univ_iff.mpr inferInstance).mono (Set.subset_univ _))

/-! ### 5. Concrete non-vacuity witness on `lp (fun _ : ℕ ↦ ℝ) 2` -/

/-- Non-vacuity witness in the infinite-dimensional uniformly convex Banach space
`lp (fun _ : ℕ ↦ ℝ) 2`: the non-additive sequence `v n = (n + 1 : ℝ) • lp.single 2 0 (1 : ℝ)`
satisfies `‖v (n + m)‖ < ‖v n + v m‖` for all `1 ≤ n, m` and `(n : ℝ)⁻¹ • v n` converges to
`lp.single 2 0 (1 : ℝ)`. -/
theorem lp_two_nat_fekete_nonvacuity_witness :
    let e₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
    let v : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 := fun n ↦ ((n : ℝ) + 1) • e₀
    (∀ n m : ℕ, 1 ≤ n → 1 ≤ m → ‖v (n + m)‖ < ‖v n + v m‖) ∧
      (∀ n m : ℕ, 1 ≤ n → 1 ≤ m → ‖v (n + m)‖ ≤ ‖v n + v m‖) ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • v n) atTop (𝓝 e₀) := by
  intro e₀ v
  have he₀ : ‖e₀‖ = 1 := by
    dsimp only [e₀]
    rw [lp.norm_single (E := fun _ : ℕ ↦ ℝ) (p := 2) (by norm_num) 0 (1 : ℝ), norm_one]
  have hv_strict : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → ‖v (n + m)‖ < ‖v n + v m‖ := fun n m _ _ ↦ by
    have h1 : ‖v (n + m)‖ = (n : ℝ) + (m : ℝ) + 1 := by
      dsimp only [v]; rw [norm_smul, Real.norm_of_nonneg (by positivity), he₀, mul_one]; push_cast
      ring
    have h2 : ‖v n + v m‖ = (n : ℝ) + (m : ℝ) + 2 := by
      dsimp only [v]; rw [← add_smul, norm_smul, Real.norm_of_nonneg (by positivity), he₀, mul_one]
      ring
    linarith
  have hv_sub : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → ‖v (n + m)‖ ≤ ‖v n + v m‖ :=
    fun n m hn hm ↦ (hv_strict n m hn hm).le
  obtain ⟨l, hl⟩ := exists_tendsto_inv_smul_of_norm_add_le hv_sub
  have he₀_lim : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • v n) atTop (𝓝 e₀) := by
    have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) + (n : ℝ)⁻¹) atTop (𝓝 1) := by
      simpa only [add_zero, Function.comp_def] using (tendsto_const_nhds (x := (1 : ℝ))).add
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    have hsmul : Tendsto (fun n : ℕ ↦ ((1 : ℝ) + (n : ℝ)⁻¹) • e₀) atTop (𝓝 e₀) := by
      simpa only [one_smul] using hinv.smul_const e₀
    refine hsmul.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    dsimp only [v]; rw [smul_smul]; congr 1; field_simp [hn0]
  exact ⟨hv_strict, hv_sub, tendsto_nhds_unique hl he₀_lim ▸ hl⟩

/-- Failure of Fekete's lemma under the reversed inequality `‖v (n + m)‖ ≥ ‖v n + v m‖`: in any
nontrivial real normed space `X` (`v₀ ≠ 0`), the sequence `v n = ((-1 : ℝ) ^ n * (n : ℝ)) • v₀`
has constant ratio `‖v n‖ / n = ‖v₀‖` and satisfies `‖v n + v m‖ ≤ ‖v (n + m)‖` for all
`n, m : ℕ`, yet `(n : ℝ)⁻¹ • v n` does not converge. -/
theorem not_exists_tendsto_inv_smul_alternating_natCast
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {v₀ : X} (hv₀ : v₀ ≠ 0) :
    let v : ℕ → X := fun n ↦ ((-1 : ℝ) ^ n * (n : ℝ)) • v₀
    (∀ n : ℕ, 1 ≤ n → ‖v n‖ / (n : ℝ) = ‖v₀‖) ∧
      (∀ n m : ℕ, ‖v n + v m‖ ≤ ‖v (n + m)‖) ∧
      ¬ ∃ l : X, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • v n) atTop (𝓝 l) := by
  intro v
  have hnorm : ∀ n : ℕ, ‖v n‖ = (n : ℝ) * ‖v₀‖ := fun n ↦ by
    dsimp only [v]
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      Nat.abs_cast]
  refine ⟨fun n hn ↦ ?_, fun n m ↦ ?_, fun ⟨l, hl⟩ ↦ ?_⟩
  · rw [hnorm n, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (by omega))]
  · calc
      ‖v n + v m‖ ≤ ‖v n‖ + ‖v m‖ := norm_add_le _ _
      _ = ((n + m : ℕ) : ℝ) * ‖v₀‖ := by rw [hnorm n, hnorm m]; push_cast; ring
      _ = ‖v (n + m)‖ := (hnorm (n + m)).symm
  · have hφ₁ : StrictMono (fun k : ℕ ↦ 2 * (k + 1)) := fun a b hab ↦ by dsimp only; omega
    have hφ₂ : StrictMono (fun k : ℕ ↦ 2 * k + 1) := fun a b hab ↦ by dsimp only; omega
    have heven : Tendsto (fun _ : ℕ ↦ v₀) atTop (𝓝 l) := by
      refine (hl.comp hφ₁.tendsto_atTop).congr fun k ↦ ?_
      dsimp only [Function.comp_def, v]
      have hcast : ((2 * (k + 1) : ℕ) : ℝ) = 2 * ((k + 1 : ℕ) : ℝ) := by push_cast; rfl
      rw [pow_mul, neg_one_sq, one_pow, one_mul, hcast, inv_smul_smul₀ (by positivity)]
    have hodd : Tendsto (fun _ : ℕ ↦ -v₀) atTop (𝓝 l) := by
      refine (hl.comp hφ₂.tendsto_atTop).congr fun k ↦ ?_
      dsimp only [Function.comp_def, v]
      have hcast : ((2 * k + 1 : ℕ) : ℝ) = 2 * (k : ℝ) + 1 := by push_cast; rfl
      rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one, neg_one_mul, neg_smul,
        hcast, smul_neg, inv_smul_smul₀ (by positivity)]
    have h1 : v₀ = l := tendsto_nhds_unique tendsto_const_nhds heven
    have h2 : -v₀ = l := tendsto_nhds_unique tendsto_const_nhds hodd
    have h3 : v₀ = -v₀ := h1.trans h2.symm
    have h2v : (2 : ℝ) • v₀ = 0 := by
      rw [two_smul]
      conv_lhs => rhs; rw [h3]
      exact add_neg_cancel v₀
    exact hv₀ ((smul_eq_zero.mp h2v).resolve_left (by norm_num))

end Papers.arxiv_2411_17380
