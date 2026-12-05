module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Chi-Kwong Li, Ming-Cheng Tsai, Ya-Shu Wang, and Ngai-Ching Wong, "Linear maps preserving
ℓ_p-norm parallel vectors", arXiv:2407.19276 (v1), https://arxiv.org/abs/2407.19276.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2407_19276.AMatrix
public import Papers.arxiv_2407_19276.InfiniteChar

/-!
# Characterization of TEA and Norm-Parallel Preservers on `c₀(Λ)`

Formalizes Theorem 3.4 from Section 3 (`\label{s:inf-dim}`,
`main.tex:1104-1243`) of `arXiv:2407.19276v1` over `𝕜 ∈ {ℝ, ℂ}` (`[RCLike 𝕜]`) for an infinite
discrete index space `Λ`, together with a Case-1 erratum counterexample for the unnormalized
inequality `(3.3)` (`\label{eq:Lambda_2}`, `main.tex:1123`). All results are proved under standard
Lean axioms.

## Main declarations

- `ZeroAtInftyContinuousMap.preservesTEAPairsBothWays_tfae`:
  Theorem 3.4 TFAE equivalence between two-way TEA-pair preservation, two-way norm-parallel
  preservation, and being a positive real scalar multiple of a (not necessarily surjective) linear
  isometry on `C₀(Λ, 𝕜)`.
- `ZeroAtInftyContinuousMap.exists_coord_rep_of_preservesNormParallelBothWays`:
  explicit coordinate representation on the disjoint union `Λ₁ = ⋃ α, peakSet (T (single α 1))`
  and the sharp bound `‖T x β'‖ ≤ γ * ‖x‖` for `β' ∉ Λ₁`.
- `ZeroAtInftyContinuousMap.exists_coord_rep_of_isometry`:
  Holsztyński-style coordinate representation (Theorem 3.4, `main.tex:1241-1242`) for any
  linear isometry `S : C₀(Λ, 𝕜) →ₗᵢ[𝕜] C₀(Λ, 𝕜)`.
- `ZeroAtInftyContinuousMap.exists_counterexample_eq_Lambda_2_unbounded_norm`:
  Case-1 erratum counterexample on `C₀(ℕ, 𝕜)` constructing a nonzero linear isometry `T`
  (satisfying the repaired normalized bound `‖T y β'‖ ≤ γ * ‖y‖`) for which no tuple
  `(γ, Λ₁, μ, τ)` can simultaneously satisfy `(3.2)` and the unnormalized inequality `(3.3)`.

## Source correspondence

- Section 3 (`\label{s:inf-dim}`, `arXiv:2407.19276v1`, lines 1104–1243):
  - `\label{thm:c_0}` (Theorem 3.4):
    `ZeroAtInftyContinuousMap.preservesTEAPairsBothWays_tfae`,
    `ZeroAtInftyContinuousMap.exists_coord_rep_of_preservesNormParallelBothWays`,
    `ZeroAtInftyContinuousMap.exists_coord_rep_of_isometry`
    (with `(3.2)` corresponding to the coordinate formula on `Λ₁` and the sharp normalized form
    of `(3.3)` corresponding to `‖T x β'‖ ≤ γ * ‖x‖` for `β' ∉ Λ₁`).

## Formalization Notes

- **Equation `(3.3)` (`\label{eq:Lambda_2}`, `main.tex:1123`)**: the paper states
  `|y_{β'}| ≤ γ` for `β' ∈ Λ \ Λ₁` and arbitrary `x ∈ c₀(Λ)`, omitting the factor `‖x‖_∞`
  from the proof's unit-vector normalization (`main.tex:1232`). The sharp bound is
  `‖T x β'‖ ≤ γ * ‖x‖`, established in
  `ZeroAtInftyContinuousMap.exists_coord_rep_of_preservesNormParallelBothWays`, and the literal
  unnormalized conjunction `(3.2) ∧ (3.3)` is refuted for all `(γ, Λ₁, μ, τ)` on `C₀(ℕ, 𝕜)` by
  `ZeroAtInftyContinuousMap.exists_counterexample_eq_Lambda_2_unbounded_norm`.
-/

public section

open Filter Topology
open scoped ENNReal Matrix ZeroAtInfty

namespace Papers.arxiv_2407_19276

open _root_.ZeroAtInftyContinuousMap

namespace ZeroAtInftyContinuousMap

section Helpers

private lemma norm_sub_sq_rclike {𝕜 : Type*} [RCLike 𝕜] (x y : 𝕜) :
    ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * RCLike.re (star x * y) + ‖y‖ ^ 2 := by
  have h1 : ((‖x - y‖ ^ 2 : ℝ) : 𝕜) =
      ((‖x‖ ^ 2 - 2 * RCLike.re (star x * y) + ‖y‖ ^ 2 : ℝ) : 𝕜) := by
    have hconj : star y * x = (starRingEnd 𝕜) (star x * y) := by
      rw [map_mul, RCLike.star_def, starRingEnd_self_apply, mul_comm]
    calc
      ((‖x - y‖ ^ 2 : ℝ) : 𝕜) = star (x - y) * (x - y) := by
        rw [RCLike.star_def, RCLike.conj_mul, RCLike.ofReal_pow]
      _ = star x * x - (star x * y + star y * x) + star y * y := by
        rw [star_sub]; ring
      _ = ((‖x‖ ^ 2 : ℝ) : 𝕜) - ((2 * RCLike.re (star x * y) : ℝ) : 𝕜) +
            ((‖y‖ ^ 2 : ℝ) : 𝕜) := by
        rw [hconj, RCLike.add_conj, RCLike.star_def, RCLike.conj_mul, RCLike.conj_mul,
          RCLike.ofReal_pow, RCLike.ofReal_pow, RCLike.ofReal_mul, RCLike.ofReal_ofNat]
      _ = ((‖x‖ ^ 2 - 2 * RCLike.re (star x * y) + ‖y‖ ^ 2 : ℝ) : 𝕜) := by
        push_cast; ring
  exact RCLike.ofReal_injective h1

private lemma parallelogram_rclike {𝕜 : Type*} [RCLike 𝕜] (x y : 𝕜) :
    ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  have h1 := norm_sub_sq_rclike x (-y)
  have h2 := norm_sub_sq_rclike x y
  simp only [sub_neg_eq_add, norm_neg, mul_neg, map_neg] at h1
  linarith

private lemma star_mul_self_of_norm_eq_one_c0 {𝕜 : Type*} [RCLike 𝕜] {z : 𝕜} (hz : ‖z‖ = 1) :
    star z * z = 1 := by
  rw [RCLike.star_def, RCLike.conj_mul, hz, RCLike.ofReal_one, one_pow]

private lemma mul_star_self_of_norm_eq_one_c0 {𝕜 : Type*} [RCLike 𝕜] {z : 𝕜} (hz : ‖z‖ = 1) :
    z * star z = 1 := by
  rw [mul_comm, star_mul_self_of_norm_eq_one_c0 hz]

private lemma eq_left_of_mul_eq_of_le_c0 {a b c d : ℝ} (ha0 : 0 ≤ a)
    (hc0 : 0 < c) (hd0 : 0 < d) (hac : a ≤ c) (hbd : b ≤ d) (hprod : a * b = c * d) :
    a = c ∧ b = d := by
  have ha : a = c := by
    by_contra hne
    have hlt : a < c := lt_of_le_of_ne hac hne
    have hmul : a * b < c * d :=
      (mul_le_mul_of_nonneg_left hbd ha0).trans_lt (mul_lt_mul_of_pos_right hlt hd0)
    linarith
  have hb : b = d := by nlinarith
  exact ⟨ha, hb⟩

private lemma le_of_forall_Ioo_lt_one {p q : ℝ}
    (h : ∀ t : ℝ, 0 < t → t < 1 → t * p ≤ q) : p ≤ q := by
  by_contra hlt
  push Not at hlt
  rcases le_or_gt p 0 with hp0 | hp0
  · have hhalf := h (1 / 2) (by norm_num) (by norm_num)
    linarith
  · set δ : ℝ := p - q
    have hδ : 0 < δ := sub_pos.mpr hlt
    set s : ℝ := min (1 / 2) (δ / (2 * p))
    have hs_pos : 0 < s := lt_min (by norm_num) (div_pos hδ (by positivity))
    have hs_le_half : s ≤ 1 / 2 := min_le_left _ _
    have hs_le_err : s ≤ δ / (2 * p) := min_le_right _ _
    have ht := h (1 - s) (by linarith) (by linarith)
    have hsp : s * p ≤ δ / 2 := by
      calc s * p ≤ (δ / (2 * p)) * p := mul_le_mul_of_nonneg_right hs_le_err hp0.le
        _ = δ / 2 := by field_simp [hp0.ne']
    linarith

private lemma nonempty_inter_peakSet_of_isNormParallel {𝕜 Λ : Type*} [RCLike 𝕜]
    [TopologicalSpace Λ] [DiscreteTopology Λ] {x y : C₀(Λ, 𝕜)}
    (hx : x ≠ 0) (hy : y ≠ 0) (hpar : NormedSpace.IsNormParallel 𝕜 x y) :
    (peakSet x ∩ peakSet y).Nonempty := by
  have hne : Nonempty Λ := not_isEmpty_iff.mp fun _ ↦ hx (eq_of_empty x 0)
  obtain ⟨l, hl⟩ := ZeroAtInftyContinuousMap.isNormParallel_iff.mp hpar
  rw [norm_mul, norm_star] at hl
  obtain ⟨hx_eq, hy_eq⟩ := eq_left_of_mul_eq_of_le_c0 (norm_nonneg _)
    (norm_pos_iff.mpr hx) (norm_pos_iff.mpr hy)
    (norm_coe_le_norm x l) (norm_coe_le_norm y l) hl
  exact ⟨l, mem_peakSet.mpr hx_eq, mem_peakSet.mpr hy_eq⟩

private lemma injective_of_preservesNormParallelBothWays {𝕜 Λ : Type*} [RCLike 𝕜]
    [TopologicalSpace Λ] [DiscreteTopology Λ] [Infinite Λ]
    {T : C₀(Λ, 𝕜) →ₗ[𝕜] C₀(Λ, 𝕜)} (hT : NormedSpace.PreservesNormParallelBothWays T) :
    Function.Injective T := by
  classical
  rw [injective_iff_map_eq_zero]
  intro x hx
  by_contra hx_ne
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
  have huniv : (Set.univ : Set Λ) ⊆ peakSet x := by
    intro l _
    have hpar_T : NormedSpace.IsNormParallel 𝕜 (T x) (T (single l 1)) := by
      rw [hx]
      exact NormedSpace.isNormParallel_zero_left _
    have hpar_x : NormedSpace.IsNormParallel 𝕜 x (single l (1 : 𝕜)) :=
      (hT x (single l 1)).mp hpar_T
    obtain ⟨k, hk⟩ := ZeroAtInftyContinuousMap.isNormParallel_iff.mp hpar_x
    rw [norm_single, norm_one, mul_one, norm_mul, norm_star] at hk
    have hkl : k = l := by
      by_contra hne
      simp [single_apply, hne] at hk
      exact hx_pos.ne' hk.symm
    subst hkl
    simpa [mem_peakSet] using hk
  exact Set.infinite_univ ((finite_peakSet hx_ne).subset huniv)

private lemma disjoint_peakSet_of_not_isNormParallel {𝕜 Λ : Type*} [RCLike 𝕜]
    [TopologicalSpace Λ] [DiscreteTopology Λ]
    {T : C₀(Λ, 𝕜) →ₗ[𝕜] C₀(Λ, 𝕜)} (hT : NormedSpace.PreservesNormParallelBothWays T)
    {u v : C₀(Λ, 𝕜)} (huv : ¬ NormedSpace.IsNormParallel 𝕜 u v) :
    Disjoint (peakSet (T u)) (peakSet (T v)) := by
  refine Set.disjoint_left.mpr fun β hβu hβv ↦ huv ?_
  have hne : Nonempty Λ := ⟨β⟩
  refine (hT u v).mp (ZeroAtInftyContinuousMap.isNormParallel_iff.mpr ⟨β, ?_⟩)
  rw [norm_mul, norm_star, mem_peakSet.mp hβu, mem_peakSet.mp hβv]

private lemma exists_off_peak_bound {𝕜 Λ : Type*} [RCLike 𝕜] [TopologicalSpace Λ]
    [DiscreteTopology Λ] {f : C₀(Λ, 𝕜)} (hf : f ≠ 0) :
    ∃ b < ‖f‖, ∀ γ, γ ∉ peakSet f → ‖f γ‖ ≤ b := by
  classical
  have hf_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf
  have hhalf : 0 < ‖f‖ / 2 := half_pos hf_pos
  have hfin : {γ : Λ | ¬ ‖f γ‖ < ‖f‖ / 2}.Finite :=
    Filter.eventually_cofinite.mp (NormedAddGroup.tendsto_nhds_zero.mp f.tendsto_cofinite _ hhalf)
  let F : Finset Λ := hfin.toFinset.filter (fun γ ↦ γ ∉ peakSet f)
  by_cases hF : F.Nonempty
  · refine ⟨F.sup' hF (fun γ ↦ ‖f γ‖), ?_, fun γ hγ ↦ ?_⟩
    · obtain ⟨γ₀, hγ₀, hsup⟩ := Finset.exists_mem_eq_sup' hF (fun γ ↦ ‖f γ‖)
      rw [hsup]
      have hnot : γ₀ ∉ peakSet f := (Finset.mem_filter.mp hγ₀).2
      exact lt_of_le_of_ne (norm_coe_le_norm f γ₀) fun heq ↦ hnot (mem_peakSet.mpr heq)
    · by_cases hlt : ‖f γ‖ < ‖f‖ / 2
      · obtain ⟨γ₀, hγ₀_mem⟩ := hF
        have hγ₀_ge : ‖f‖ / 2 ≤ ‖f γ₀‖ :=
          not_lt.mp (hfin.mem_toFinset.mp (Finset.mem_filter.mp hγ₀_mem).1)
        exact hlt.le.trans (hγ₀_ge.trans (Finset.le_sup' (fun x ↦ ‖f x‖) hγ₀_mem))
      · refine Finset.le_sup' (fun x ↦ ‖f x‖) (Finset.mem_filter.mpr ⟨?_, hγ⟩)
        exact hfin.mem_toFinset.mpr hlt
  · refine ⟨‖f‖ / 2, half_lt_self hf_pos, fun γ hγ ↦ ?_⟩
    by_contra hgt
    push Not at hgt
    have hnot : ¬ ‖f γ‖ < ‖f‖ / 2 := not_lt.mpr hgt.le
    exact hF ⟨γ, Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr hnot, hγ⟩⟩

private lemma two_vector_combo_properties {𝕜 Λ : Type*} [RCLike 𝕜] [TopologicalSpace Λ]
    [DiscreteTopology Λ] {u₁ u₂ : C₀(Λ, 𝕜)} {α₁ α₂ : Λ}
    (hu₁_norm : ‖u₁‖ = 1) (hu₂_norm : ‖u₂‖ = 1)
    (hu₁_diag : u₁ α₁ = 1) (hu₂_diag : u₂ α₂ = 1)
    (hdisj : ∀ l : Λ, u₁ l = 0 ∨ u₂ l = 0) :
    u₁ α₂ = 0 ∧ u₂ α₁ = 0 ∧ ¬ NormedSpace.IsNormParallel 𝕜 u₁ u₂ ∧
    (∀ {s : ℝ} {ω : 𝕜}, 0 < s → s < 1 → ‖ω‖ = 1 →
      ‖((s : ℝ) : 𝕜) • u₁ + ω • u₂‖ = 1 ∧
      NormedSpace.IsTEAPair (((s : ℝ) : 𝕜) • u₁ + ω • u₂) (ω • u₂)) ∧
    (∀ {t : ℝ} {ω : 𝕜}, 0 < t → t < 1 → ‖ω‖ = 1 →
      ‖u₁ + (((t : ℝ) : 𝕜) * ω) • u₂‖ = 1 ∧
      NormedSpace.IsTEAPair (u₁ + (((t : ℝ) : 𝕜) * ω) • u₂) u₁ ∧
      NormedSpace.IsTEAPair (u₁ + (((t : ℝ) : 𝕜) * ω) • u₂)
        (u₁ - (((t : ℝ) : 𝕜) * ω) • u₂)) := by
  have hu₁_α₂ : u₁ α₂ = 0 := (hdisj α₂).resolve_right (by rw [hu₂_diag]; exact one_ne_zero)
  have hu₂_α₁ : u₂ α₁ = 0 := (hdisj α₁).resolve_left (by rw [hu₁_diag]; exact one_ne_zero)
  have hnot_par : ¬ NormedSpace.IsNormParallel 𝕜 u₁ u₂ := by
    intro hpar
    have hne : Nonempty Λ := ⟨α₁⟩
    obtain ⟨l, hl⟩ := ZeroAtInftyContinuousMap.isNormParallel_iff.mp hpar
    rw [hu₁_norm, hu₂_norm, mul_one] at hl
    rcases hdisj l with h0 | h0 <;> simp [h0] at hl
  refine ⟨hu₁_α₂, hu₂_α₁, hnot_par, ?_, ?_⟩
  · intro s ω hs0 hs1 hω
    have hn1 : ‖((s : ℝ) : 𝕜) • u₁ + ω • u₂‖ = 1 := by
      refine le_antisymm ((norm_le zero_le_one).mpr fun l ↦ ?_) ?_
      · rcases hdisj l with h0 | h0
        · simp [h0, norm_mul, hω, hu₂_norm ▸ norm_coe_le_norm u₂ l]
        · calc ‖(((s : ℝ) : 𝕜) • u₁ + ω • u₂) l‖ = s * ‖u₁ l‖ := by
                rw [_root_.add_apply, _root_.smul_apply, _root_.smul_apply, h0, smul_zero, add_zero,
                  smul_eq_mul, norm_mul, RCLike.norm_ofReal, abs_of_pos hs0]
            _ ≤ s * 1 := mul_le_mul_of_nonneg_left (hu₁_norm ▸ norm_coe_le_norm u₁ l) hs0.le
            _ ≤ 1 := by linarith
      · have hval : ‖(((s : ℝ) : 𝕜) • u₁ + ω • u₂) α₂‖ = 1 := by
          simp [hu₁_α₂, hu₂_diag, hω]
        exact hval ▸ norm_coe_le_norm _ α₂
    have hn2 : ‖(((s : ℝ) : 𝕜) • u₁ + ω • u₂) + ω • u₂‖ = 2 := by
      refine le_antisymm ((norm_le (by norm_num)).mpr fun l ↦ ?_) ?_
      · rcases hdisj l with h0 | h0
        · calc ‖((((s : ℝ) : 𝕜) • u₁ + ω • u₂) + ω • u₂) l‖ = 2 * ‖u₂ l‖ := by
                simp [h0, ← two_mul, norm_mul, hω]
            _ ≤ 2 * 1 := mul_le_mul_of_nonneg_left (hu₂_norm ▸ norm_coe_le_norm u₂ l) (by norm_num)
            _ = 2 := mul_one 2
        · calc ‖((((s : ℝ) : 𝕜) • u₁ + ω • u₂) + ω • u₂) l‖ = s * ‖u₁ l‖ := by
                rw [_root_.add_apply, _root_.add_apply, _root_.smul_apply, _root_.smul_apply, h0,
                  smul_zero, add_zero, add_zero, smul_eq_mul, norm_mul, RCLike.norm_ofReal,
                  abs_of_pos hs0]
            _ ≤ s * 1 := mul_le_mul_of_nonneg_left (hu₁_norm ▸ norm_coe_le_norm u₁ l) hs0.le
            _ ≤ 2 := by linarith
      · have hval : ‖((((s : ℝ) : 𝕜) • u₁ + ω • u₂) + ω • u₂) α₂‖ = 2 := by
          simp [hu₁_α₂, hu₂_diag, ← two_mul, hω]
        exact hval ▸ norm_coe_le_norm _ α₂
    have hnω : ‖ω • u₂‖ = 1 := by rw [norm_smul, hω, hu₂_norm, mul_one]
    exact ⟨hn1, by rw [NormedSpace.isTEAPair_iff, hn1, hnω, hn2]; norm_num⟩
  · intro t ω ht0 ht1 hω
    have hn1 : ‖u₁ + (((t : ℝ) : 𝕜) * ω) • u₂‖ = 1 := by
      refine le_antisymm ((norm_le zero_le_one).mpr fun l ↦ ?_) ?_
      · rcases hdisj l with h0 | h0
        · calc ‖(u₁ + (((t : ℝ) : 𝕜) * ω) • u₂) l‖ = t * ‖u₂ l‖ := by
                simp [h0, norm_mul, abs_of_pos ht0, hω]
            _ ≤ t * 1 := mul_le_mul_of_nonneg_left (hu₂_norm ▸ norm_coe_le_norm u₂ l) ht0.le
            _ ≤ 1 := by linarith
        · simp [h0, hu₁_norm ▸ norm_coe_le_norm u₁ l]
      · have hval : ‖(u₁ + (((t : ℝ) : 𝕜) * ω) • u₂) α₁‖ = 1 := by
          simp [hu₁_diag, hu₂_α₁]
        exact hval ▸ norm_coe_le_norm _ α₁
    have hn1_neg : ‖u₁ - (((t : ℝ) : 𝕜) * ω) • u₂‖ = 1 := by
      refine le_antisymm ((norm_le zero_le_one).mpr fun l ↦ ?_) ?_
      · rcases hdisj l with h0 | h0
        · calc ‖(u₁ - (((t : ℝ) : 𝕜) * ω) • u₂) l‖ = t * ‖u₂ l‖ := by
                simp [h0, norm_mul, abs_of_pos ht0, hω]
            _ ≤ t * 1 := mul_le_mul_of_nonneg_left (hu₂_norm ▸ norm_coe_le_norm u₂ l) ht0.le
            _ ≤ 1 := by linarith
        · simp [h0, hu₁_norm ▸ norm_coe_le_norm u₁ l]
      · have hval : ‖(u₁ - (((t : ℝ) : 𝕜) * ω) • u₂) α₁‖ = 1 := by
          simp [hu₁_diag, hu₂_α₁]
        exact hval ▸ norm_coe_le_norm _ α₁
    have hn_sum_u1 : ‖(u₁ + (((t : ℝ) : 𝕜) * ω) • u₂) + u₁‖ = 2 := by
      refine le_antisymm ((norm_le (by norm_num)).mpr fun l ↦ ?_) ?_
      · rcases hdisj l with h0 | h0
        · calc ‖((u₁ + (((t : ℝ) : 𝕜) * ω) • u₂) + u₁) l‖ = t * ‖u₂ l‖ := by
                simp [h0, norm_mul, abs_of_pos ht0, hω]
            _ ≤ t * 1 := mul_le_mul_of_nonneg_left (hu₂_norm ▸ norm_coe_le_norm u₂ l) ht0.le
            _ ≤ 2 := by linarith
        · calc ‖((u₁ + (((t : ℝ) : 𝕜) * ω) • u₂) + u₁) l‖ = 2 * ‖u₁ l‖ := by
                simp [h0, ← two_mul]
            _ ≤ 2 * 1 := mul_le_mul_of_nonneg_left (hu₁_norm ▸ norm_coe_le_norm u₁ l) (by norm_num)
            _ = 2 := mul_one 2
      · have hval : ‖((u₁ + (((t : ℝ) : 𝕜) * ω) • u₂) + u₁) α₁‖ = 2 := by
          simp [hu₁_diag, hu₂_α₁, ← two_mul]
        exact hval ▸ norm_coe_le_norm _ α₁
    have hn_sum_pm :
        ‖(u₁ + (((t : ℝ) : 𝕜) * ω) • u₂) + (u₁ - (((t : ℝ) : 𝕜) * ω) • u₂)‖ = 2 := by
      have heq : (u₁ + (((t : ℝ) : 𝕜) * ω) • u₂) + (u₁ - (((t : ℝ) : 𝕜) * ω) • u₂) =
          (2 : 𝕜) • u₁ := by rw [two_smul]; abel
      rw [heq, norm_smul, hu₁_norm, mul_one]
      norm_num
    refine ⟨hn1, ?_, ?_⟩
    · rw [NormedSpace.isTEAPair_iff, hn1, hu₁_norm, hn_sum_u1]
      norm_num
    · rw [NormedSpace.isTEAPair_iff, hn1, hn1_neg, hn_sum_pm]
      norm_num

private lemma two_vector_norm_ge_and_collinear {𝕜 Λ : Type*} [RCLike 𝕜] [TopologicalSpace Λ]
    [DiscreteTopology Λ] {T : C₀(Λ, 𝕜) →ₗ[𝕜] C₀(Λ, 𝕜)}
    (hT : NormedSpace.PreservesNormParallelBothWays T) (hT_inj : Function.Injective T)
    {u₁ u₂ : C₀(Λ, 𝕜)} {α₁ α₂ : Λ}
    (hu₁_norm : ‖u₁‖ = 1) (hu₂_norm : ‖u₂‖ = 1)
    (hu₁_diag : u₁ α₁ = 1) (hu₂_diag : u₂ α₂ = 1)
    (hdisj : ∀ l : Λ, u₁ l = 0 ∨ u₂ l = 0) :
    ‖T u₂‖ ≤ ‖T u₁‖ ∧
      ∃ c : 𝕜, ‖c‖ < 1 ∧ ∀ β ∈ peakSet (T u₁), T u₂ β = c * T u₁ β := by
  classical
  have htwo := two_vector_combo_properties hu₁_norm hu₂_norm hu₁_diag hu₂_diag hdisj
  rcases htwo with ⟨_, _, hnot_par, _, hcombo_t⟩
  have hu₁_ne : u₁ ≠ 0 := fun h ↦ by simp [h] at hu₁_norm
  have hu₂_ne : u₂ ≠ 0 := fun h ↦ by simp [h] at hu₂_norm
  have hTu₁_ne : T u₁ ≠ 0 := fun h ↦ hu₁_ne (hT_inj (h.trans (map_zero T).symm))
  have hTu₂_ne : T u₂ ≠ 0 := fun h ↦ hu₂_ne (hT_inj (h.trans (map_zero T).symm))
  set a₁ : ℝ := ‖T u₁‖
  set a₂ : ℝ := ‖T u₂‖
  have ha₁_pos : 0 < a₁ := norm_pos_iff.mpr hTu₁_ne
  have ha₂_pos : 0 < a₂ := norm_pos_iff.mpr hTu₂_ne
  have hP₁_fin : (peakSet (T u₁)).Finite := finite_peakSet hTu₁_ne
  have hP₂_fin : (peakSet (T u₂)).Finite := finite_peakSet hTu₂_ne
  let F₁ : Finset Λ := hP₁_fin.toFinset
  let F₂ : Finset Λ := hP₂_fin.toFinset
  have hF₁_ne : F₁.Nonempty := by
    obtain ⟨β, hβ⟩ := nonempty_peakSet hTu₁_ne
    exact ⟨β, hP₁_fin.mem_toFinset.mpr hβ⟩
  have hF₂_ne : F₂.Nonempty := by
    obtain ⟨β, hβ⟩ := nonempty_peakSet hTu₂_ne
    exact ⟨β, hP₂_fin.mem_toFinset.mpr hβ⟩
  have hdisj_P : Disjoint (peakSet (T u₁)) (peakSet (T u₂)) :=
    disjoint_peakSet_of_not_isNormParallel hT hnot_par
  set M₁₂ : ℝ := F₁.sup' hF₁_ne (fun β ↦ ‖T u₂ β‖)
  set M₂₁ : ℝ := F₂.sup' hF₂_ne (fun β ↦ ‖T u₁ β‖)
  have hM₁₂_nonneg : 0 ≤ M₁₂ := by
    obtain ⟨β, _, heq⟩ := Finset.exists_mem_eq_sup' hF₁_ne (fun β ↦ ‖T u₂ β‖)
    rw [show M₁₂ = ‖T u₂ β‖ from heq]
    exact norm_nonneg _
  have hM₂₁_nonneg : 0 ≤ M₂₁ := by
    obtain ⟨β, _, heq⟩ := Finset.exists_mem_eq_sup' hF₂_ne (fun β ↦ ‖T u₁ β‖)
    rw [show M₂₁ = ‖T u₁ β‖ from heq]
    exact norm_nonneg _
  have hM₂₁_lt_a₁ : M₂₁ < a₁ := by
    obtain ⟨β, hβ, heq⟩ := Finset.exists_mem_eq_sup' hF₂_ne (fun β ↦ ‖T u₁ β‖)
    rw [show M₂₁ = ‖T u₁ β‖ from heq]
    have hβ₂ : β ∈ peakSet (T u₂) := hP₂_fin.mem_toFinset.mp hβ
    have hβ₁ : β ∉ peakSet (T u₁) := Set.disjoint_right.mp hdisj_P hβ₂
    exact lt_of_le_of_ne (norm_coe_le_norm (T u₁) β) fun eq ↦ hβ₁ (mem_peakSet.mpr eq)
  obtain ⟨β₀, hβ₀_mem, hβ₀_eq_raw⟩ := Finset.exists_mem_eq_sup' hF₁_ne (fun β ↦ ‖T u₂ β‖)
  have hβ₀_eq : M₁₂ = ‖T u₂ β₀‖ := hβ₀_eq_raw
  have hβ₀_peak : ‖T u₁ β₀‖ = a₁ := mem_peakSet.mp (hP₁_fin.mem_toFinset.mp hβ₀_mem)
  obtain ⟨ω, hω, hω_align⟩ :=
    RCLike.exists_unimodular_mul_eq_norm (star (T u₁ β₀) * T u₂ β₀)
  have halign_prod : star (T u₁ β₀) * (ω * T u₂ β₀) = ((a₁ * M₁₂ : ℝ) : 𝕜) := by
    rw [← mul_left_comm, hω_align, norm_mul, norm_star, hβ₀_peak, ← hβ₀_eq]
  have hsum_ineq : ∀ {v₁ v₂ : C₀(Λ, 𝕜)} {γ₁ γ₂ : Λ},
      ‖v₁‖ = 1 → ‖v₂‖ = 1 → v₁ γ₁ = 1 → v₂ γ₂ = 1 →
      (∀ l, v₁ l = 0 ∨ v₂ l = 0) →
      ∀ (bv : Λ) (_ : bv ∈ peakSet (T v₁)) (M₁₂' M₂₁' : ℝ),
        ‖T v₂ bv‖ = M₁₂' → (∀ δ ∈ peakSet (T v₂), ‖T v₁ δ‖ ≤ M₂₁') →
        ‖T v₁‖ + M₁₂' ≤ ‖T v₂‖ + M₂₁' := by
    intro v₁ v₂ γ₁ γ₂ hv₁n hv₂n hv₁d hv₂d hvdisj bv hbv M₁₂' M₂₁' hM1 hM2
    obtain ⟨ω', hω', hω'_eq⟩ :=
      RCLike.exists_unimodular_mul_eq_norm (star (T v₁ bv) * T v₂ bv)
    have hbv_eq : ‖T v₁ bv‖ = ‖T v₁‖ := mem_peakSet.mp hbv
    have hprod' : star (T v₁ bv) * (ω' * T v₂ bv) = ((‖T v₁‖ * M₁₂' : ℝ) : 𝕜) := by
      rw [← mul_left_comm, hω'_eq, norm_mul, norm_star, hbv_eq, hM1]
    have hcs := two_vector_combo_properties hv₁n hv₂n hv₁d hv₂d hvdisj
    have hv₂_ne : v₂ ≠ 0 := fun h ↦ by simp [h] at hv₂n
    have hTv₂_ne : T v₂ ≠ 0 := fun h ↦ hv₂_ne (hT_inj (h.trans (map_zero T).symm))
    have hs_le : ∀ s : ℝ, 0 < s → s < 1 → s * (‖T v₁‖ - M₂₁') ≤ ‖T v₂‖ - M₁₂' := by
      intro s hs0 hs1
      obtain ⟨hsn, htea⟩ := hcs.2.2.2.1 hs0 hs1 hω'
      have hcomb_ne : ((s : ℝ) : 𝕜) • v₁ + ω' • v₂ ≠ 0 := by
        intro h
        rw [h, norm_zero] at hsn
        exact one_ne_zero hsn.symm
      have hTcomb_ne : T (((s : ℝ) : 𝕜) • v₁ + ω' • v₂) ≠ 0 :=
        fun h ↦ hcomb_ne (hT_inj (h.trans (map_zero T).symm))
      have hTωv₂_ne : T (ω' • v₂) ≠ 0 := by
        rw [map_smul]
        exact smul_ne_zero (norm_ne_zero_iff.mp (by rw [hω']; exact one_ne_zero)) hTv₂_ne
      have hpar := (hT _ _).mpr htea.isNormParallel
      obtain ⟨δ, hδ_comb, hδ_v₂⟩ := nonempty_inter_peakSet_of_isNormParallel hTcomb_ne hTωv₂_ne hpar
      have hδ_peak : δ ∈ peakSet (T v₂) := by
        rw [mem_peakSet] at hδ_v₂ ⊢
        rw [map_smul, _root_.smul_apply, smul_eq_mul, norm_mul, hω', one_mul, norm_smul, hω',
          one_mul] at hδ_v₂
        exact hδ_v₂
      have htri_bv : s * ‖T v₁‖ + M₁₂' ≤ ‖T (((s : ℝ) : 𝕜) • v₁ + ω' • v₂)‖ := by
        have halg : star (((s : ℝ) : 𝕜) * T v₁ bv) * (ω' * T v₂ bv) =
            ((s * (‖T v₁‖ * M₁₂') : ℝ) : 𝕜) := by
          calc star (((s : ℝ) : 𝕜) * T v₁ bv) * (ω' * T v₂ bv)
              = ((s : ℝ) : 𝕜) * (star (T v₁ bv) * (ω' * T v₂ bv)) := by
                  rw [star_mul, RCLike.star_def, RCLike.conj_ofReal]
                  ring
            _ = ((s * (‖T v₁‖ * M₁₂') : ℝ) : 𝕜) := by
                  rw [hprod', ← RCLike.ofReal_mul]
        have hnn : RCLike.IsNonnegReal (star (((s : ℝ) : 𝕜) * T v₁ bv) * (ω' * T v₂ bv)) :=
          RCLike.isNonnegReal_iff.mpr
            ⟨s * (‖T v₁‖ * M₁₂'), mul_nonneg hs0.le (mul_nonneg (norm_nonneg _)
              (hM1 ▸ norm_nonneg _)), halg⟩
        have heq := RCLike.norm_add_eq_iff_isNonnegReal_conj_mul.mpr hnn
        rw [norm_mul, RCLike.norm_ofReal, abs_of_pos hs0, hbv_eq, norm_mul, hω', one_mul,
          hM1] at heq
        calc s * ‖T v₁‖ + M₁₂' = ‖((s : ℝ) : 𝕜) * T v₁ bv + ω' * T v₂ bv‖ := heq.symm
          _ = ‖T (((s : ℝ) : 𝕜) • v₁ + ω' • v₂) bv‖ := by
              rw [map_add, map_smul, map_smul, _root_.add_apply, _root_.smul_apply,
                _root_.smul_apply, smul_eq_mul, smul_eq_mul]
          _ ≤ ‖T (((s : ℝ) : 𝕜) • v₁ + ω' • v₂)‖ := norm_coe_le_norm _ bv
      have htri_δ : ‖T (((s : ℝ) : 𝕜) • v₁ + ω' • v₂)‖ ≤ s * M₂₁' + ‖T v₂‖ := by
        rw [← mem_peakSet.mp hδ_comb]
        rw [map_add, map_smul, map_smul, _root_.add_apply, _root_.smul_apply,
          _root_.smul_apply, smul_eq_mul, smul_eq_mul]
        calc ‖((s : ℝ) : 𝕜) * T v₁ δ + ω' * T v₂ δ‖
            ≤ ‖((s : ℝ) : 𝕜) * T v₁ δ‖ + ‖ω' * T v₂ δ‖ := norm_add_le _ _
          _ = s * ‖T v₁ δ‖ + ‖T v₂ δ‖ := by
              rw [norm_mul, RCLike.norm_ofReal, abs_of_pos hs0, norm_mul, hω', one_mul]
          _ ≤ s * M₂₁' + ‖T v₂‖ :=
              add_le_add (mul_le_mul_of_nonneg_left (hM2 δ hδ_peak) hs0.le)
                (norm_coe_le_norm (T v₂) δ)
      linarith
    linarith [le_of_forall_Ioo_lt_one hs_le]
  have hsum_le₁ : a₁ + M₁₂ ≤ a₂ + M₂₁ :=
    hsum_ineq hu₁_norm hu₂_norm hu₁_diag hu₂_diag hdisj β₀ (hP₁_fin.mem_toFinset.mp hβ₀_mem)
      M₁₂ M₂₁ hβ₀_eq.symm
      (fun δ hδ ↦ Finset.le_sup' (fun x ↦ ‖T u₁ x‖) (hP₂_fin.mem_toFinset.mpr hδ))
  obtain ⟨δ₀, hδ₀_mem, hδ₀_eq_raw⟩ := Finset.exists_mem_eq_sup' hF₂_ne (fun β ↦ ‖T u₁ β‖)
  have hδ₀_eq : M₂₁ = ‖T u₁ δ₀‖ := hδ₀_eq_raw
  have hδ₀_peak : ‖T u₂ δ₀‖ = a₂ := mem_peakSet.mp (hP₂_fin.mem_toFinset.mp hδ₀_mem)
  have hsum_le₂ : a₂ + M₂₁ ≤ a₁ + M₁₂ :=
    hsum_ineq hu₂_norm hu₁_norm hu₂_diag hu₁_diag (fun l ↦ (hdisj l).symm) δ₀
      (hP₂_fin.mem_toFinset.mp hδ₀_mem) M₂₁ M₁₂ hδ₀_eq.symm
      (fun δ hδ ↦ Finset.le_sup' (fun x ↦ ‖T u₂ x‖) (hP₁_fin.mem_toFinset.mpr hδ))
  have hsum_eq : a₁ + M₁₂ = a₂ + M₂₁ := le_antisymm hsum_le₁ hsum_le₂
  by_cases hM₁₂_zero : M₁₂ = 0
  · refine ⟨by linarith [hM₂₁_nonneg], 0, by norm_num, fun β hβ ↦ ?_⟩
    have hle0 : ‖T u₂ β‖ ≤ 0 := hM₁₂_zero ▸ Finset.le_sup' (fun x ↦ ‖T u₂ x‖)
      (hP₁_fin.mem_toFinset.mpr hβ)
    rw [norm_eq_zero.mp (le_antisymm hle0 (norm_nonneg _)), zero_mul]
  have hM₁₂_pos : 0 < M₁₂ := lt_of_le_of_ne hM₁₂_nonneg (Ne.symm hM₁₂_zero)
  obtain ⟨b₁, hb₁_lt, hb₁_bound⟩ := exists_off_peak_bound hTu₁_ne
  set t₀ : ℝ := min (1 / 2) (min (a₁ / (2 * M₁₂)) ((a₁ - b₁) / (2 * (a₂ + M₁₂))))
  have ht₀_pos : 0 < t₀ :=
    lt_min (by norm_num) (lt_min (div_pos ha₁_pos (by positivity))
      (div_pos (sub_pos.mpr hb₁_lt) (by positivity)))
  have ht₀_lt_one : t₀ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have ht₀_M₁₂ : t₀ * M₁₂ < a₁ := by
    have h1 : t₀ ≤ a₁ / (2 * M₁₂) := (min_le_right _ _).trans (min_le_left _ _)
    calc t₀ * M₁₂ ≤ (a₁ / (2 * M₁₂)) * M₁₂ := mul_le_mul_of_nonneg_right h1 hM₁₂_nonneg
      _ = a₁ / 2 := by field_simp [hM₁₂_pos.ne']
      _ < a₁ := half_lt_self ha₁_pos
  have ht₀_b₁ : b₁ + t₀ * a₂ < a₁ - t₀ * M₁₂ := by
    have h1 : t₀ ≤ (a₁ - b₁) / (2 * (a₂ + M₁₂)) := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : t₀ * (a₂ + M₁₂) ≤ (a₁ - b₁) / 2 := by
      calc t₀ * (a₂ + M₁₂) ≤ ((a₁ - b₁) / (2 * (a₂ + M₁₂))) * (a₂ + M₁₂) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (a₁ - b₁) / 2 := by field_simp [(by positivity : 0 < a₂ + M₁₂).ne']
    linarith
  have hplus_norm : ∀ {t : ℝ}, 0 < t → t < 1 →
      ‖T (u₁ + (((t : ℝ) : 𝕜) * ω) • u₂)‖ = a₁ + t * M₁₂ := by
    intro t ht0 ht1
    obtain ⟨hn_t, htea_t, _⟩ := hcombo_t ht0 ht1 hω
    have hne_t : u₁ + (((t : ℝ) : 𝕜) * ω) • u₂ ≠ 0 := fun h ↦ by simp [h] at hn_t
    have hT_ne_t : T (u₁ + (((t : ℝ) : 𝕜) * ω) • u₂) ≠ 0 :=
      fun h ↦ hne_t (hT_inj (h.trans (map_zero T).symm))
    obtain ⟨δ, hδ_t, hδ_u₁⟩ := nonempty_inter_peakSet_of_isNormParallel hT_ne_t hTu₁_ne
      ((hT _ _).mpr htea_t.isNormParallel)
    have hle : ‖T (u₁ + (((t : ℝ) : 𝕜) * ω) • u₂)‖ ≤ a₁ + t * M₁₂ := by
      rw [← mem_peakSet.mp hδ_t]
      rw [map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
      calc ‖T u₁ δ + ((t : ℝ) : 𝕜) * ω * T u₂ δ‖
          ≤ ‖T u₁ δ‖ + ‖((t : ℝ) : 𝕜) * ω * T u₂ δ‖ := norm_add_le _ _
        _ = a₁ + t * ‖T u₂ δ‖ := by
            rw [mem_peakSet.mp hδ_u₁, norm_mul, norm_mul, RCLike.norm_ofReal, abs_of_pos ht0,
              hω, mul_one]
        _ ≤ a₁ + t * M₁₂ := by
            have hsup : ‖T u₂ δ‖ ≤ M₁₂ :=
              Finset.le_sup' (fun x ↦ ‖T u₂ x‖) (hP₁_fin.mem_toFinset.mpr hδ_u₁)
            linarith [mul_le_mul_of_nonneg_left hsup ht0.le]
    have hge : a₁ + t * M₁₂ ≤ ‖T (u₁ + (((t : ℝ) : 𝕜) * ω) • u₂)‖ := by
      have halg : star (T u₁ β₀) * (((t : ℝ) : 𝕜) * ω * T u₂ β₀) =
          ((t * (a₁ * M₁₂) : ℝ) : 𝕜) := by
        calc star (T u₁ β₀) * (((t : ℝ) : 𝕜) * ω * T u₂ β₀)
            = ((t : ℝ) : 𝕜) * (star (T u₁ β₀) * (ω * T u₂ β₀)) := by ring
          _ = ((t * (a₁ * M₁₂) : ℝ) : 𝕜) := by rw [halign_prod, ← RCLike.ofReal_mul]
      have hnn : RCLike.IsNonnegReal (star (T u₁ β₀) * (((t : ℝ) : 𝕜) * ω * T u₂ β₀)) :=
        RCLike.isNonnegReal_iff.mpr ⟨t * (a₁ * M₁₂), mul_nonneg ht0.le
          (mul_nonneg ha₁_pos.le hM₁₂_nonneg), halg⟩
      have heq := RCLike.norm_add_eq_iff_isNonnegReal_conj_mul.mpr hnn
      rw [hβ₀_peak, norm_mul, norm_mul, RCLike.norm_ofReal, abs_of_pos ht0, hω, mul_one,
        ← hβ₀_eq] at heq
      calc a₁ + t * M₁₂ = ‖T u₁ β₀ + (((t : ℝ) : 𝕜) * ω) * T u₂ β₀‖ := heq.symm
        _ = ‖T (u₁ + (((t : ℝ) : 𝕜) * ω) • u₂) β₀‖ := by simp [map_add, map_smul]
        _ ≤ ‖T (u₁ + (((t : ℝ) : 𝕜) * ω) • u₂)‖ := norm_coe_le_norm _ β₀
    exact le_antisymm hle hge
  have hminus_ge_β₀ : ∀ {t : ℝ}, 0 < t → t < 1 → t * M₁₂ < a₁ →
      a₁ - t * M₁₂ ≤ ‖T (u₁ - (((t : ℝ) : 𝕜) * ω) • u₂)‖ := by
    intro t ht0 ht1 htM
    have heq : ‖T u₁ β₀ - (((t : ℝ) : 𝕜) * ω) * T u₂ β₀‖ = a₁ - t * M₁₂ := by
      have hsq : ‖T u₁ β₀ - (((t : ℝ) : 𝕜) * ω) * T u₂ β₀‖ ^ 2 = (a₁ - t * M₁₂) ^ 2 := by
        rw [norm_sub_sq_rclike, hβ₀_peak, norm_mul, norm_mul, RCLike.norm_ofReal, abs_of_pos ht0,
          hω, mul_one, ← hβ₀_eq]
        have halg : star (T u₁ β₀) * (((t : ℝ) : 𝕜) * ω * T u₂ β₀) =
            ((t * (a₁ * M₁₂) : ℝ) : 𝕜) := by
          calc star (T u₁ β₀) * (((t : ℝ) : 𝕜) * ω * T u₂ β₀)
              = ((t : ℝ) : 𝕜) * (star (T u₁ β₀) * (ω * T u₂ β₀)) := by ring
            _ = ((t * (a₁ * M₁₂) : ℝ) : 𝕜) := by rw [halign_prod, ← RCLike.ofReal_mul]
        rw [halg, RCLike.ofReal_re]
        ring
      have h0 : 0 ≤ ‖T u₁ β₀ - (((t : ℝ) : 𝕜) * ω) * T u₂ β₀‖ := norm_nonneg _
      have h1 : 0 ≤ a₁ - t * M₁₂ := sub_nonneg.mpr htM.le
      nlinarith
    calc a₁ - t * M₁₂ = ‖T (u₁ - (((t : ℝ) : 𝕜) * ω) • u₂) β₀‖ := by
          simpa [map_sub, map_smul] using heq.symm
      _ ≤ ‖T (u₁ - (((t : ℝ) : 𝕜) * ω) • u₂)‖ := norm_coe_le_norm _ β₀
  have hminus_t₀_norm : ‖T (u₁ - (((t₀ : ℝ) : 𝕜) * ω) • u₂)‖ = a₁ - t₀ * M₁₂ := by
    obtain ⟨hn_p, _, htea_pm⟩ := hcombo_t ht₀_pos ht₀_lt_one hω
    have hω_neg : ‖-ω‖ = 1 := by rw [norm_neg, hω]
    obtain ⟨hn_m, _, _⟩ := hcombo_t ht₀_pos ht₀_lt_one hω_neg
    have hn_m' : ‖u₁ - (((t₀ : ℝ) : 𝕜) * ω) • u₂‖ = 1 := by
      simpa [mul_neg, neg_smul, sub_eq_add_neg] using hn_m
    have hp_ne : u₁ + (((t₀ : ℝ) : 𝕜) * ω) • u₂ ≠ 0 := fun h ↦ by simp [h] at hn_p
    have hm_ne : u₁ - (((t₀ : ℝ) : 𝕜) * ω) • u₂ ≠ 0 := fun h ↦ by simp [h] at hn_m'
    have hTp_ne : T (u₁ + (((t₀ : ℝ) : 𝕜) * ω) • u₂) ≠ 0 :=
      fun h ↦ hp_ne (hT_inj (h.trans (map_zero T).symm))
    have hTm_ne : T (u₁ - (((t₀ : ℝ) : 𝕜) * ω) • u₂) ≠ 0 :=
      fun h ↦ hm_ne (hT_inj (h.trans (map_zero T).symm))
    obtain ⟨γ, hγp, hγm⟩ := nonempty_inter_peakSet_of_isNormParallel
      hTp_ne hTm_ne ((hT _ _).mpr htea_pm.isNormParallel)
    have hγ_P₁ : γ ∈ peakSet (T u₁) := by
      by_contra hnot
      have hbd := hb₁_bound γ hnot
      have hp_eq := hplus_norm ht₀_pos ht₀_lt_one
      have hval : ‖T (u₁ + (((t₀ : ℝ) : 𝕜) * ω) • u₂) γ‖ ≤ b₁ + t₀ * a₂ := by
        rw [map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
        calc ‖T u₁ γ + ((t₀ : ℝ) : 𝕜) * ω * T u₂ γ‖
            ≤ ‖T u₁ γ‖ + ‖((t₀ : ℝ) : 𝕜) * ω * T u₂ γ‖ := norm_add_le _ _
          _ ≤ b₁ + t₀ * a₂ := add_le_add hbd (by
              rw [norm_mul, norm_mul, RCLike.norm_ofReal, abs_of_pos ht₀_pos, hω, mul_one]
              exact mul_le_mul_of_nonneg_left (norm_coe_le_norm (T u₂) γ) ht₀_pos.le)
      rw [mem_peakSet.mp hγp, hp_eq] at hval
      linarith [ht₀_b₁, mul_pos ht₀_pos hM₁₂_pos]
    have hpar_γ := parallelogram_rclike (T u₁ γ) ((((t₀ : ℝ) : 𝕜) * ω) * T u₂ γ)
    have hp_γ : ‖T u₁ γ + (((t₀ : ℝ) : 𝕜) * ω) * T u₂ γ‖ = a₁ + t₀ * M₁₂ := by
      rw [← hplus_norm ht₀_pos ht₀_lt_one, ← mem_peakSet.mp hγp]
      simp [map_add, map_smul]
    have hm_γ : ‖T u₁ γ - (((t₀ : ℝ) : 𝕜) * ω) * T u₂ γ‖ =
        ‖T (u₁ - (((t₀ : ℝ) : 𝕜) * ω) • u₂)‖ := by
      rw [← mem_peakSet.mp hγm]
      simp [map_sub, map_smul]
    have hTu₂_γ : ‖(((t₀ : ℝ) : 𝕜) * ω) * T u₂ γ‖ ≤ t₀ * M₁₂ := by
      rw [norm_mul, norm_mul, RCLike.norm_ofReal, abs_of_pos ht₀_pos, hω, mul_one]
      exact mul_le_mul_of_nonneg_left (Finset.le_sup' (fun x ↦ ‖T u₂ x‖)
        (hP₁_fin.mem_toFinset.mpr hγ_P₁)) ht₀_pos.le
    have hTu₂_sq : ‖(((t₀ : ℝ) : 𝕜) * ω) * T u₂ γ‖ ^ 2 ≤ (t₀ * M₁₂) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hTu₂_γ 2
    rw [hp_γ, hm_γ, mem_peakSet.mp hγ_P₁, show ‖T u₁‖ = a₁ from rfl] at hpar_γ
    have hsq_le : ‖T (u₁ - (((t₀ : ℝ) : 𝕜) * ω) • u₂)‖ ^ 2 ≤ (a₁ - t₀ * M₁₂) ^ 2 := by
      linarith [hpar_γ, hTu₂_sq]
    have hle := le_of_pow_le_pow_left₀ (by norm_num) (sub_nonneg.mpr ht₀_M₁₂.le) hsq_le
    exact le_antisymm hle (hminus_ge_β₀ ht₀_pos ht₀_lt_one ht₀_M₁₂)
  let c : 𝕜 := star ω * ((M₁₂ / a₁ : ℝ) : 𝕜)
  have hc_col : ∀ β ∈ peakSet (T u₁), T u₂ β = c * T u₁ β := by
    intro β hβ
    set z : 𝕜 := T u₁ β
    set w : 𝕜 := T u₂ β
    have hz_norm : ‖z‖ = a₁ := mem_peakSet.mp hβ
    have hw_le : ‖w‖ ≤ M₁₂ := Finset.le_sup' (fun x ↦ ‖T u₂ x‖) (hP₁_fin.mem_toFinset.mpr hβ)
    have hdiff_le : ‖z - (((t₀ : ℝ) : 𝕜) * ω) * w‖ ≤ a₁ - t₀ * M₁₂ := by
      calc ‖z - (((t₀ : ℝ) : 𝕜) * ω) * w‖ = ‖T (u₁ - (((t₀ : ℝ) : 𝕜) * ω) • u₂) β‖ := by
            simp [z, w, map_sub, map_smul]
        _ ≤ ‖T (u₁ - (((t₀ : ℝ) : 𝕜) * ω) • u₂)‖ := norm_coe_le_norm _ β
        _ = a₁ - t₀ * M₁₂ := hminus_t₀_norm
    have hdiff_ge : a₁ - t₀ * ‖w‖ ≤ ‖z - (((t₀ : ℝ) : 𝕜) * ω) * w‖ := by
      have htri := norm_sub_norm_le z ((((t₀ : ℝ) : 𝕜) * ω) * w)
      rw [hz_norm, norm_mul, norm_mul, RCLike.norm_ofReal, abs_of_pos ht₀_pos, hω, mul_one] at htri
      exact htri
    have hw_ge : M₁₂ ≤ ‖w‖ := by
      have hmul : t₀ * M₁₂ ≤ t₀ * ‖w‖ := by linarith
      exact le_of_mul_le_mul_left hmul ht₀_pos
    have hw_eq : ‖w‖ = M₁₂ := le_antisymm hw_le hw_ge
    have hdiff_eq : ‖z - (((t₀ : ℝ) : 𝕜) * ω) * w‖ = a₁ - t₀ * M₁₂ :=
      le_antisymm hdiff_le (hw_eq ▸ hdiff_ge)
    have hre : RCLike.re (star z * (ω * w)) = a₁ * M₁₂ := by
      have hsq := norm_sub_sq_rclike z ((((t₀ : ℝ) : 𝕜) * ω) * w)
      rw [hdiff_eq, hz_norm, norm_mul, norm_mul, RCLike.norm_ofReal, abs_of_pos ht₀_pos, hω,
        mul_one, hw_eq] at hsq
      have halg : star z * (((t₀ : ℝ) : 𝕜) * ω * w) = ((t₀ : ℝ) : 𝕜) * (star z * (ω * w)) := by
        ring
      rw [halg, ← RCLike.real_smul_eq_coe_mul, RCLike.smul_re] at hsq
      have hmul : t₀ * RCLike.re (star z * (ω * w)) = t₀ * (a₁ * M₁₂) := by linarith
      exact mul_left_cancel₀ ht₀_pos.ne' hmul
    have hzero_sq : ‖((M₁₂ : ℝ) : 𝕜) * z - ((a₁ : ℝ) : 𝕜) * (ω * w)‖ ^ 2 = 0 := by
      rw [norm_sub_sq_rclike, norm_mul, norm_mul, RCLike.norm_ofReal, RCLike.norm_ofReal,
        abs_of_nonneg hM₁₂_nonneg, abs_of_pos ha₁_pos, hz_norm, norm_mul, hω, one_mul, hw_eq]
      have halg' : star (((M₁₂ : ℝ) : 𝕜) * z) * (((a₁ : ℝ) : 𝕜) * (ω * w)) =
          ((M₁₂ * a₁ : ℝ) : 𝕜) * (star z * (ω * w)) := by
        rw [star_mul, RCLike.star_def, RCLike.conj_ofReal, RCLike.ofReal_mul]
        ring
      rw [halg', ← RCLike.real_smul_eq_coe_mul, RCLike.smul_re, hre]
      ring
    have hzero : ((M₁₂ : ℝ) : 𝕜) * z - ((a₁ : ℝ) : 𝕜) * (ω * w) = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp hzero_sq)
    have ha₁_ne : ((a₁ : ℝ) : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr ha₁_pos.ne'
    have hωw : ω * w = ((M₁₂ / a₁ : ℝ) : 𝕜) * z := by
      have h1 : ((a₁ : ℝ) : 𝕜) * (ω * w) = ((M₁₂ : ℝ) : 𝕜) * z := (sub_eq_zero.mp hzero).symm
      rw [RCLike.ofReal_div]
      apply mul_left_cancel₀ ha₁_ne
      calc ((a₁ : ℝ) : 𝕜) * (ω * w) = ((M₁₂ : ℝ) : 𝕜) * z := h1
        _ = ((a₁ : ℝ) : 𝕜) * ((((M₁₂ : ℝ) : 𝕜) / ((a₁ : ℝ) : 𝕜)) * z) := by
            rw [← mul_assoc, mul_div_cancel₀ _ ha₁_ne]
    calc w = (star ω * ω) * w := by rw [star_mul_self_of_norm_eq_one_c0 hω, one_mul]
      _ = star ω * (ω * w) := by ring
      _ = star ω * (((M₁₂ / a₁ : ℝ) : 𝕜) * z) := by rw [hωw]
      _ = c * z := by dsimp [c]; ring
  have hminus_all : ∀ {t : ℝ}, 0 < t → t < 1 →
      ‖T (u₁ - (((t : ℝ) : 𝕜) * ω) • u₂)‖ = |a₁ - t * M₁₂| := by
    intro t ht0 ht1
    have hω_neg : ‖-ω‖ = 1 := by rw [norm_neg, hω]
    obtain ⟨hn_m, htea_m, _⟩ := hcombo_t ht0 ht1 hω_neg
    have hn_m' : ‖u₁ - (((t : ℝ) : 𝕜) * ω) • u₂‖ = 1 := by
      simpa [mul_neg, neg_smul, sub_eq_add_neg] using hn_m
    have htea_m' : NormedSpace.IsTEAPair (u₁ - (((t : ℝ) : 𝕜) * ω) • u₂) u₁ := by
      simpa [mul_neg, neg_smul, sub_eq_add_neg] using htea_m
    have hm_ne : u₁ - (((t : ℝ) : 𝕜) * ω) • u₂ ≠ 0 := fun h ↦ by simp [h] at hn_m'
    have hTm_ne : T (u₁ - (((t : ℝ) : 𝕜) * ω) • u₂) ≠ 0 :=
      fun h ↦ hm_ne (hT_inj (h.trans (map_zero T).symm))
    obtain ⟨δ, hδ_m, hδ_u₁⟩ := nonempty_inter_peakSet_of_isNormParallel hTm_ne hTu₁_ne
      ((hT _ _).mpr htea_m'.isNormParallel)
    rw [← mem_peakSet.mp hδ_m]
    rw [map_sub, map_smul, _root_.sub_apply, _root_.smul_apply, smul_eq_mul]
    rw [hc_col δ hδ_u₁]
    have hω_mul : ω * star ω = 1 := mul_star_self_of_norm_eq_one_c0 hω
    have hfac : T u₁ δ - ((t : ℝ) : 𝕜) * ω * (c * T u₁ δ) =
        ((1 - t * (M₁₂ / a₁) : ℝ) : 𝕜) * T u₁ δ := by
      dsimp [c]
      calc T u₁ δ - ((t : ℝ) : 𝕜) * ω * (star ω * ((M₁₂ / a₁ : ℝ) : 𝕜) * T u₁ δ)
          = (1 - ((t : ℝ) : 𝕜) * (ω * star ω) * ((M₁₂ / a₁ : ℝ) : 𝕜)) * T u₁ δ := by ring
        _ = (1 - ((t : ℝ) : 𝕜) * ((M₁₂ / a₁ : ℝ) : 𝕜)) * T u₁ δ := by rw [hω_mul, mul_one]
        _ = ((1 - t * (M₁₂ / a₁) : ℝ) : 𝕜) * T u₁ δ := by push_cast; ring
    rw [hfac, norm_mul, RCLike.norm_ofReal, mem_peakSet.mp hδ_u₁]
    have habs_a₁ : a₁ = |a₁| := (abs_of_pos ha₁_pos).symm
    change |1 - t * (M₁₂ / a₁)| * a₁ = |a₁ - t * M₁₂|
    conv_lhs => rhs; rw [habs_a₁]
    rw [← abs_mul]
    congr 1
    field_simp [ha₁_pos.ne']
  have hM₁₂_lt_a₁ : M₁₂ < a₁ := by
    by_contra hge
    push Not at hge
    rcases lt_or_eq_of_le hge with hgt | heq
    · have ht0 : 0 < a₁ / M₁₂ := div_pos ha₁_pos hM₁₂_pos
      have ht1 : a₁ / M₁₂ < 1 := (div_lt_one hM₁₂_pos).mpr hgt
      have hnorm0 := hminus_all ht0 ht1
      have hcancel : a₁ - (a₁ / M₁₂) * M₁₂ = 0 := by field_simp [hM₁₂_pos.ne']; ring
      rw [hcancel, abs_zero] at hnorm0
      have hT0 : T (u₁ - (((a₁ / M₁₂ : ℝ) : 𝕜) * ω) • u₂) = 0 := norm_eq_zero.mp hnorm0
      have hu0 : u₁ - (((a₁ / M₁₂ : ℝ) : 𝕜) * ω) • u₂ = 0 := hT_inj (hT0.trans (map_zero T).symm)
      have hω_neg : ‖-ω‖ = 1 := by rw [norm_neg, hω]
      obtain ⟨hn, _, _⟩ := hcombo_t ht0 ht1 hω_neg
      have hn' : u₁ + (((a₁ / M₁₂ : ℝ) : 𝕜) * (-ω)) • u₂ =
          u₁ - (((a₁ / M₁₂ : ℝ) : 𝕜) * ω) • u₂ := by
        rw [mul_neg, neg_smul, ← sub_eq_add_neg]
      rw [hn', hu0, norm_zero] at hn
      exact zero_ne_one hn
    · have ht_ineq : ∀ t : ℝ, 0 < t → t < 1 → t * (a₂ + a₁) ≤ a₁ + M₂₁ := by
        intro t ht0 ht1
        have hnorm := hminus_all ht0 ht1
        rw [← heq, show a₁ - t * a₁ = a₁ * (1 - t) by ring,
          abs_of_nonneg (mul_nonneg ha₁_pos.le (sub_nonneg.mpr ht1.le))] at hnorm
        have htri : t * a₂ - M₂₁ ≤ ‖T (u₁ - (((t : ℝ) : 𝕜) * ω) • u₂) δ₀‖ := by
          have hrev := norm_sub_norm_le ((((t : ℝ) : 𝕜) * ω) * T u₂ δ₀) (T u₁ δ₀)
          rw [norm_sub_rev, norm_mul, norm_mul, RCLike.norm_ofReal, abs_of_pos ht0, hω, mul_one,
            hδ₀_peak, ← hδ₀_eq] at hrev
          rw [map_sub, map_smul, _root_.sub_apply, _root_.smul_apply, smul_eq_mul]
          exact hrev
        have hle := htri.trans (norm_coe_le_norm _ δ₀)
        rw [hnorm] at hle
        linarith
      have hlim := le_of_forall_Ioo_lt_one ht_ineq
      linarith
  have hge_final : a₂ ≤ a₁ := by
    have ht_ineq : ∀ t : ℝ, 0 < t → t < 1 → t * (a₂ + M₁₂) ≤ a₁ + M₂₁ := by
      intro t ht0 ht1
      have hnorm := hminus_all ht0 ht1
      have hpos : 0 ≤ a₁ - t * M₁₂ := by nlinarith
      rw [abs_of_nonneg hpos] at hnorm
      have htri : t * a₂ - M₂₁ ≤ ‖T (u₁ - (((t : ℝ) : 𝕜) * ω) • u₂) δ₀‖ := by
        have hrev := norm_sub_norm_le ((((t : ℝ) : 𝕜) * ω) * T u₂ δ₀) (T u₁ δ₀)
        rw [norm_sub_rev, norm_mul, norm_mul, RCLike.norm_ofReal, abs_of_pos ht0, hω, mul_one,
          hδ₀_peak, ← hδ₀_eq] at hrev
        rw [map_sub, map_smul, _root_.sub_apply, _root_.smul_apply, smul_eq_mul]
        exact hrev
      have hle := htri.trans (norm_coe_le_norm _ δ₀)
      rw [hnorm] at hle
      linarith
    have hlim := le_of_forall_Ioo_lt_one ht_ineq
    linarith
  have hc_norm : ‖c‖ < 1 := by
    dsimp [c]
    rw [norm_mul, RCLike.norm_conj, hω, one_mul, RCLike.norm_ofReal,
      abs_of_nonneg (div_nonneg hM₁₂_nonneg ha₁_pos.le)]
    exact (div_lt_one ha₁_pos).mpr hM₁₂_lt_a₁
  exact ⟨hge_final, c, hc_norm, hc_col⟩

private lemma three_vector_orthogonality {𝕜 Λ : Type*} [RCLike 𝕜] [TopologicalSpace Λ]
    [DiscreteTopology Λ] {T : C₀(Λ, 𝕜) →ₗ[𝕜] C₀(Λ, 𝕜)}
    (hT : NormedSpace.PreservesNormParallelBothWays T) (hT_inj : Function.Injective T)
    (u : Fin 3 → C₀(Λ, 𝕜)) (α : Fin 3 → Λ)
    (hu_norm : ∀ i, ‖u i‖ = 1) (hu_diag : ∀ i, u i (α i) = 1)
    (hu_disj : ∀ i j : Fin 3, i ≠ j → ∀ l : Λ, u i l = 0 ∨ u j l = 0) :
    (∀ i j : Fin 3, ‖T (u i)‖ = ‖T (u j)‖) ∧
      (∀ i j : Fin 3, i ≠ j → ∀ β ∈ peakSet (T (u i)), T (u j) β = 0) := by
  classical
  have hpair : ∀ i j : Fin 3, ∃ c : 𝕜,
      ‖T (u j)‖ ≤ ‖T (u i)‖ ∧
      (i = j → c = 1) ∧
      (i ≠ j → ‖c‖ < 1 ∧ ∀ β ∈ peakSet (T (u i)), T (u j) β = c * T (u i) β) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      exact ⟨1, le_rfl, fun _ ↦ rfl, fun h ↦ (h rfl).elim⟩
    · obtain ⟨hle, c, hcn, hcol⟩ := two_vector_norm_ge_and_collinear hT hT_inj
        (hu_norm i) (hu_norm j) (hu_diag i) (hu_diag j) (hu_disj i j hij)
      exact ⟨c, hle, fun h ↦ (hij h).elim, fun _ ↦ ⟨hcn, hcol⟩⟩
  choose c hc_le hc_eq hc_ne using hpair
  have hnorm_eq : ∀ i j : Fin 3, ‖T (u i)‖ = ‖T (u j)‖ :=
    fun i j ↦ le_antisymm (hc_le j i) (hc_le i j)
  set a : ℝ := ‖T (u 0)‖
  have hu_ne : ∀ i : Fin 3, u i ≠ 0 := fun i h ↦ by have := hu_norm i; simp [h] at this
  have hTu_ne : ∀ i : Fin 3, T (u i) ≠ 0 :=
    fun i h ↦ hu_ne i (hT_inj (h.trans (map_zero T).symm))
  have ha_pos : 0 < a := norm_pos_iff.mpr (hTu_ne 0)
  let A : Matrix (Fin 3) (Fin 3) 𝕜 := Matrix.of fun k j ↦ c j k
  have hdom : (∀ j k : Fin 3, j ≠ k → ∃ r : ℝ, A j j = (r : 𝕜) ∧ ‖A k j‖ < r) := by
    intro j k hjk
    refine ⟨1, ?_, ?_⟩
    · simp [A, hc_eq j j rfl]
    · simp only [A, Matrix.of_apply]
      simpa using (hc_ne j k hjk).1
  have hpres : ∀ (x : Fin 3 → 𝕜) (r : Fin 3),
      (∀ s : Fin 3, s ≠ r → ‖x s‖ < ‖x r‖) →
        ∀ s : Fin 3, s ≠ r → ‖(Aᵀ *ᵥ x) s‖ ≤ ‖(Aᵀ *ᵥ x) r‖ := by
    intro x r hxr s hsr
    let v : C₀(Λ, 𝕜) := ∑ k : Fin 3, x k • u k
    have hv_apply : ∀ l : Λ, v l = ∑ k : Fin 3, x k * u k l := by
      intro l
      simp [v]
    have hv_αr : v (α r) = x r := by
      rw [hv_apply, Finset.sum_eq_single r]
      · rw [hu_diag r, mul_one]
      · intro k _ hkr
        have hk0 : u k (α r) = 0 :=
          (hu_disj k r hkr (α r)).resolve_right (by rw [hu_diag r]; exact one_ne_zero)
        rw [hk0, mul_zero]
      · intro hr; exact (hr (Finset.mem_univ r)).elim
    have hv_norm : ‖v‖ = ‖x r‖ := by
      refine le_antisymm ((norm_le (norm_nonneg _)).mpr fun l ↦ ?_) ?_
      · rw [hv_apply]
        by_cases hex : ∃ k : Fin 3, u k l ≠ 0
        · obtain ⟨k, hk⟩ := hex
          rw [Finset.sum_eq_single k]
          · rw [norm_mul]
            calc ‖x k‖ * ‖u k l‖ ≤ ‖x k‖ * 1 :=
                  mul_le_mul_of_nonneg_left (hu_norm k ▸ norm_coe_le_norm (u k) l) (norm_nonneg _)
              _ = ‖x k‖ := mul_one _
              _ ≤ ‖x r‖ := by
                  by_cases hkr : k = r
                  · rw [hkr]
                  · exact (hxr k hkr).le
          · intro m _ hmk
            have hm0 : u m l = 0 := (hu_disj m k hmk l).resolve_right hk
            rw [hm0, mul_zero]
          · intro hk_mem; exact (hk_mem (Finset.mem_univ k)).elim
        · push Not at hex
          simp [hex]
      · calc ‖x r‖ = ‖v (α r)‖ := by rw [hv_αr]
          _ ≤ ‖v‖ := norm_coe_le_norm v (α r)
    have hxr_pos : 0 < ‖x r‖ := lt_of_le_of_lt (norm_nonneg (x s)) (hxr s hsr)
    have hv_ne : v ≠ 0 := fun h ↦ by simp [h] at hv_norm; exact hxr_pos.ne' hv_norm.symm
    have hTv_ne : T v ≠ 0 := fun h ↦ hv_ne (hT_inj (h.trans (map_zero T).symm))
    have hpar_v : NormedSpace.IsNormParallel 𝕜 v (u r) := by
      have hne : Nonempty Λ := ⟨α r⟩
      refine ZeroAtInftyContinuousMap.isNormParallel_iff.mpr ⟨α r, ?_⟩
      rw [norm_mul, norm_star, hv_αr, hu_diag r, norm_one, mul_one, hv_norm, hu_norm r, mul_one]
    obtain ⟨β, hβ_v, hβ_r⟩ := nonempty_inter_peakSet_of_isNormParallel hTv_ne (hTu_ne r)
      ((hT _ _).mpr hpar_v)
    obtain ⟨δ, hδ_s⟩ := nonempty_peakSet (hTu_ne s)
    have hcol_val : ∀ (i : Fin 3) (γ : Λ), γ ∈ peakSet (T (u i)) →
        T v γ = (Aᵀ *ᵥ x) i * T (u i) γ := by
      intro i γ hγ
      have hTv_eq : T v = ∑ k : Fin 3, x k • T (u k) := by
        simp [v, map_sum, map_smul]
      rw [hTv_eq, coe_sum, Finset.sum_apply]
      have hterm : ∀ k : Fin 3, (x k • T (u k)) γ = (c i k * x k) * T (u i) γ := by
        intro k
        rw [_root_.smul_apply, smul_eq_mul]
        by_cases hik : i = k
        · subst hik; rw [hc_eq i i rfl, one_mul, mul_comm]
        · rw [(hc_ne i k hik).2 γ hγ]; ring
      simp_rw [hterm, ← Finset.sum_mul]
      congr 1
    have hle_pt : ‖T v δ‖ ≤ ‖T v β‖ := by
      rw [mem_peakSet.mp hβ_v]
      exact norm_coe_le_norm (T v) δ
    rw [hcol_val s δ hδ_s, hcol_val r β hβ_r, norm_mul, norm_mul,
      mem_peakSet.mp hδ_s, mem_peakSet.mp hβ_r, hnorm_eq s 0, hnorm_eq r 0] at hle_pt
    exact le_of_mul_le_mul_right hle_pt ha_pos
  obtain ⟨γ₀, hγ₀_pos, hA_eq⟩ := Matrix.strictlyDiagDom_three_eq_smul_one A (Or.inr hdom) hpres
  have hγ₀_one : γ₀ = 1 := by
    have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) 𝕜 ↦ M 0 0) hA_eq
    simp only [A, Matrix.of_apply, hc_eq 0 0 rfl, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one] at h00
    exact RCLike.ofReal_injective (h00.symm.trans RCLike.ofReal_one.symm)
  rw [hγ₀_one, RCLike.ofReal_one, one_smul] at hA_eq
  refine ⟨hnorm_eq, fun i j hij β hβ ↦ ?_⟩
  have hcij : c i j = 0 := by
    have hji := congrArg (fun M : Matrix (Fin 3) (Fin 3) 𝕜 ↦ M j i) hA_eq
    simpa [A, Matrix.one_apply_ne (Ne.symm hij)] using hji
  rw [(hc_ne i j hij).2 β hβ, hcij, zero_mul]

end Helpers

/-- **Theorem 3.4** (`\label{thm:c_0}`, coordinate representation part) for `c₀(Λ)`:
a nonzero `𝕜`-linear map `T : C₀(Λ, 𝕜) →ₗ[𝕜] C₀(Λ, 𝕜)` on an infinite discrete index space `Λ`
that preserves norm-parallel pairs in both directions is a positive real multiple `γ • S` of a
(not necessarily surjective) linear isometry `S : C₀(Λ, 𝕜) →ₗᵢ[𝕜] C₀(Λ, 𝕜)` and admits the
coordinate representation `T x β = γ * μ β * x (τ β)` on `Λ₁ = ⋃ α, peakSet (T (single α 1))`,
with the sharp bound `‖T x β'‖ ≤ γ * ‖x‖` for `β' ∉ Λ₁`. -/
theorem exists_coord_rep_of_preservesNormParallelBothWays {𝕜 Λ : Type*} [RCLike 𝕜]
    [TopologicalSpace Λ] [DiscreteTopology Λ] [Infinite Λ]
    {T : C₀(Λ, 𝕜) →ₗ[𝕜] C₀(Λ, 𝕜)} (_hT_ne : T ≠ 0)
    (hT : NormedSpace.PreservesNormParallelBothWays T) :
    ∃ (γ : ℝ) (Λ₁ : Set Λ) (μ : Λ → 𝕜) (τ : Λ₁ → Λ) (S : C₀(Λ, 𝕜) →ₗᵢ[𝕜] C₀(Λ, 𝕜)),
      0 < γ ∧
      (∀ β ∈ Λ₁, ‖μ β‖ = 1) ∧
      Function.Surjective τ ∧
      T = ((γ : ℝ) : 𝕜) • S.toLinearMap ∧
      (∀ (x : C₀(Λ, 𝕜)) (β : Λ₁), T x β.1 = ((γ : ℝ) : 𝕜) * μ β.1 * x (τ β)) ∧
      (∀ (x : C₀(Λ, 𝕜)) (β' : Λ), β' ∉ Λ₁ → ‖T x β'‖ ≤ γ * ‖x‖) := by
  classical
  have hT_inj : Function.Injective T := injective_of_preservesNormParallelBothWays hT
  have hsingle_ne : ∀ α : Λ, single α (1 : 𝕜) ≠ 0 := fun α h ↦ by
    have := congrArg (fun f : C₀(Λ, 𝕜) ↦ f α) h
    simp at this
  have hTsingle_ne : ∀ α : Λ, T (single α (1 : 𝕜)) ≠ 0 :=
    fun α h ↦ hsingle_ne α (hT_inj (h.trans (map_zero T).symm))
  have hsingle_not_par : ∀ α₁ α₂ : Λ, α₁ ≠ α₂ →
      ¬ NormedSpace.IsNormParallel 𝕜 (single α₁ (1 : 𝕜)) (single α₂ (1 : 𝕜)) := by
    intro α₁ α₂ hne hpar
    have hnon : Nonempty Λ := ⟨α₁⟩
    obtain ⟨l, hl⟩ := ZeroAtInftyContinuousMap.isNormParallel_iff.mp hpar
    rw [norm_single, norm_single, norm_one, mul_one] at hl
    by_cases hl1 : l = α₁
    · subst hl1; simp [single_apply, hne] at hl
    · simp [single_apply, hl1] at hl
  have hthree_single : ∀ α₀ α₁ α₂ : Λ, α₀ ≠ α₁ → α₀ ≠ α₂ → α₁ ≠ α₂ →
      (∀ i j : Fin 3, ‖T (![single α₀ 1, single α₁ 1, single α₂ 1] i)‖ =
        ‖T (![single α₀ 1, single α₁ 1, single α₂ 1] j)‖) ∧
      (∀ i j : Fin 3, i ≠ j →
        ∀ β ∈ peakSet (T (![single α₀ 1, single α₁ 1, single α₂ 1] i)),
          T (![single α₀ 1, single α₁ 1, single α₂ 1] j) β = 0) := by
    intro α₀ α₁ α₂ h01 h02 h12
    refine three_vector_orthogonality hT hT_inj ![single α₀ 1, single α₁ 1, single α₂ 1]
      ![α₀, α₁, α₂] (fun i ↦ by fin_cases i <;> simp)
      (fun i ↦ by fin_cases i <;> simp) ?_
    intro i j hij l
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · by_cases hl : l = α₀ <;> simp [hl, h01]
    · by_cases hl : l = α₀ <;> simp [hl, h02]
    · by_cases hl : l = α₁ <;> simp [hl, h01.symm]
    · exact (hij rfl).elim
    · by_cases hl : l = α₁ <;> simp [hl, h12]
    · by_cases hl : l = α₀ <;> simp [hl, h02]
    · by_cases hl : l = α₁ <;> simp [hl, h12.symm]
    · exact (hij rfl).elim
  obtain ⟨α₀⟩ := (inferInstance : Nonempty Λ)
  set γ : ℝ := ‖T (single α₀ (1 : 𝕜))‖
  have hγ_pos : 0 < γ := norm_pos_iff.mpr (hTsingle_ne α₀)
  have hsingle_norm : ∀ α : Λ, ‖T (single α (1 : 𝕜))‖ = γ := by
    intro α
    by_cases hα : α = α₀
    · rw [hα]
    · obtain ⟨α₂, hα₂⟩ := Infinite.exists_notMem_finset ({α₀, α} : Finset Λ)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hα₂
      exact ((hthree_single α₀ α α₂ (Ne.symm hα) (Ne.symm hα₂.1) (Ne.symm hα₂.2)).1 1 0)
  have hsingle_ortho : ∀ α₁ α₂ : Λ, α₁ ≠ α₂ →
      ∀ β ∈ peakSet (T (single α₁ (1 : 𝕜))), T (single α₂ (1 : 𝕜)) β = 0 := by
    intro α₁ α₂ h12 β hβ
    obtain ⟨α₃, hα₃⟩ := Infinite.exists_notMem_finset ({α₁, α₂} : Finset Λ)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hα₃
    exact (hthree_single α₁ α₂ α₃ h12 (Ne.symm hα₃.1) (Ne.symm hα₃.2)).2 0 1
      (by decide) β hβ
  let Λ₁ : Set Λ := ⋃ α : Λ, peakSet (T (single α (1 : 𝕜)))
  let τ : Λ₁ → Λ := fun β ↦ Classical.choose (Set.mem_iUnion.mp β.2)
  have hτ_mem : ∀ β : Λ₁, β.1 ∈ peakSet (T (single (τ β) (1 : 𝕜))) :=
    fun β ↦ Classical.choose_spec (Set.mem_iUnion.mp β.2)
  have hτ_eq : ∀ {β : Λ₁} {α : Λ}, β.1 ∈ peakSet (T (single α (1 : 𝕜))) → τ β = α := by
    intro β α hβα
    by_contra hne
    have hdisj := disjoint_peakSet_of_not_isNormParallel hT (hsingle_not_par (τ β) α hne)
    exact Set.disjoint_left.mp hdisj (hτ_mem β) hβα
  have hτ_surj : Function.Surjective τ := by
    intro α
    obtain ⟨β, hβ⟩ := nonempty_peakSet (hTsingle_ne α)
    exact ⟨⟨β, Set.mem_iUnion.mpr ⟨α, hβ⟩⟩, hτ_eq hβ⟩
  let μ : Λ → 𝕜 := fun β ↦
    if hβ : β ∈ Λ₁ then T (single (τ ⟨β, hβ⟩) (1 : 𝕜)) β / ((γ : ℝ) : 𝕜) else 1
  have hμ_norm : ∀ β ∈ Λ₁, ‖μ β‖ = 1 := by
    intro β hβ
    dsimp [μ]
    simp only [hβ, ↓reduceDIte]
    rw [norm_div, RCLike.norm_ofReal, abs_of_pos hγ_pos]
    have hpeak : ‖T (single (τ ⟨β, hβ⟩) (1 : 𝕜)) β‖ = γ := by
      rw [mem_peakSet.mp (hτ_mem ⟨β, hβ⟩), hsingle_norm]
    rw [hpeak, div_self hγ_pos.ne']
  have hμ_eq : ∀ β : Λ₁, ((γ : ℝ) : 𝕜) * μ β.1 = T (single (τ β) (1 : 𝕜)) β.1 := by
    intro β
    dsimp [μ]
    simp only [β.2, ↓reduceDIte]
    exact mul_div_cancel₀ _ (RCLike.ofReal_ne_zero.mpr hγ_pos.ne')
  have hunit_norm : ∀ x : C₀(Λ, 𝕜), ‖x‖ = 1 → ‖T x‖ = γ := by
    intro x hx_norm
    have hx_ne : x ≠ 0 := fun h ↦ by simp [h] at hx_norm
    obtain ⟨α₁, hα₁⟩ := nonempty_peakSet hx_ne
    have hxα₁_norm : ‖x α₁‖ = 1 := by rw [mem_peakSet.mp hα₁, hx_norm]
    have hxα₁_ne : x α₁ ≠ 0 := norm_ne_zero_iff.mp (by rw [hxα₁_norm]; exact one_ne_zero)
    let y : C₀(Λ, 𝕜) := (x α₁)⁻¹ • x
    have hy_norm : ‖y‖ = 1 := by
      rw [norm_smul, norm_inv, hxα₁_norm, inv_one, one_mul, hx_norm]
    have hy_α₁ : y α₁ = 1 := by
      simp [y, inv_mul_cancel₀ hxα₁_ne]
    have hTy_norm : ‖T y‖ = ‖T x‖ := by
      rw [map_smul, norm_smul, norm_inv, hxα₁_norm, inv_one, one_mul]
    suffices hTy : ‖T y‖ = γ from hTy_norm.symm.trans hTy
    by_contra hne
    have hdist_pos : 0 < |‖T y‖ - γ| := abs_pos.mpr (sub_ne_zero.mpr hne)
    set ε : ℝ := |‖T y‖ - γ| / 2
    have hε : 0 < ε := half_pos hdist_pos
    have hfin : {α : Λ | ¬ ‖y α‖ < ε / (2 * γ + 1)}.Finite :=
      Filter.eventually_cofinite.mp
        (NormedAddGroup.tendsto_nhds_zero.mp y.tendsto_cofinite _ (div_pos hε (by positivity)))
    obtain ⟨α₂, hα₂⟩ := Infinite.exists_notMem_finset (insert α₁ hfin.toFinset)
    obtain ⟨α₃, hα₃⟩ := Infinite.exists_notMem_finset (insert α₂ (insert α₁ hfin.toFinset))
    simp only [Finset.mem_insert, hfin.mem_toFinset, Set.mem_ofPred_eq, not_or, not_not]
      at hα₂ hα₃
    have h12 : α₁ ≠ α₂ := Ne.symm hα₂.1
    have h13 : α₁ ≠ α₃ := Ne.symm hα₃.2.1
    have h23 : α₂ ≠ α₃ := Ne.symm hα₃.1
    let y' : C₀(Λ, 𝕜) := y - y α₂ • single α₂ 1 - y α₃ • single α₃ 1
    have hy'_diag : y' α₁ = 1 := by
      simp [y', hy_α₁, single_apply, h12, h13]
    have hy'_α₂ : y' α₂ = 0 := by simp [y', single_apply, h23]
    have hy'_α₃ : y' α₃ = 0 := by simp [y', single_apply, h23.symm]
    have hy'_norm : ‖y'‖ = 1 := by
      refine le_antisymm ((norm_le zero_le_one).mpr fun l ↦ ?_) ?_
      · by_cases hl2 : l = α₂
        · simp [hl2, hy'_α₂]
        · by_cases hl3 : l = α₃
          · simp [hl3, hy'_α₃]
          · simp [y', single_apply, hl2, hl3, hy_norm ▸ norm_coe_le_norm y l]
      · exact (by simp [hy'_diag] : (1 : ℝ) = ‖y' α₁‖) ▸ norm_coe_le_norm y' α₁
    have hthree := three_vector_orthogonality hT hT_inj
      ![y', single α₂ 1, single α₃ 1] ![α₁, α₂, α₃]
      (fun i ↦ by fin_cases i <;> simp [hy'_norm])
      (fun i ↦ by fin_cases i <;> simp [hy'_diag])
      (fun i j hij l ↦ by
        fin_cases i <;> fin_cases j
        · exact (hij rfl).elim
        · by_cases hl : l = α₂ <;> simp [hl, hy'_α₂]
        · by_cases hl : l = α₃ <;> simp [hl, hy'_α₃]
        · by_cases hl : l = α₂ <;> simp [hl, hy'_α₂]
        · exact (hij rfl).elim
        · by_cases hl : l = α₂ <;> simp [hl, h23]
        · by_cases hl : l = α₃ <;> simp [hl, hy'_α₃]
        · by_cases hl : l = α₂ <;> simp [hl, h23.symm]
        · exact (hij rfl).elim)
    have hTy'_norm : ‖T y'‖ = γ := by
      have h01 := hthree.1 0 1
      simpa [hsingle_norm α₂] using h01
    have hdiff : ‖T y - T y'‖ ≤ (‖y α₂‖ + ‖y α₃‖) * γ := by
      have hsub : T y - T y' = y α₂ • T (single α₂ 1) + y α₃ • T (single α₃ 1) := by
        rw [← map_sub]
        have hy_sub : y - y' = y α₂ • single α₂ 1 + y α₃ • single α₃ 1 := by
          dsimp [y']; abel
        rw [hy_sub, map_add, map_smul, map_smul]
      rw [hsub]
      calc ‖y α₂ • T (single α₂ 1) + y α₃ • T (single α₃ 1)‖
          ≤ ‖y α₂ • T (single α₂ 1)‖ + ‖y α₃ • T (single α₃ 1)‖ := norm_add_le _ _
        _ = ‖y α₂‖ * γ + ‖y α₃‖ * γ := by
            rw [norm_smul, norm_smul, hsingle_norm α₂, hsingle_norm α₃]
        _ = (‖y α₂‖ + ‖y α₃‖) * γ := by ring
    have hsmall : (‖y α₂‖ + ‖y α₃‖) * γ < ε := by
      have hlt : ‖y α₂‖ + ‖y α₃‖ < 2 * (ε / (2 * γ + 1)) := by linarith [hα₂.2, hα₃.2]
      calc (‖y α₂‖ + ‖y α₃‖) * γ
          ≤ (2 * (ε / (2 * γ + 1))) * γ := (mul_le_mul_of_nonneg_right hlt.le hγ_pos.le)
        _ = ε * (2 * γ / (2 * γ + 1)) := by ring
        _ < ε * 1 := mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).mpr (by linarith)) hε
        _ = ε := mul_one ε
    have hdist_le : |‖T y‖ - γ| ≤ ε := calc
      |‖T y‖ - γ| = |‖T y‖ - ‖T y'‖| := by rw [hTy'_norm]
      _ ≤ ‖T y - T y'‖ := abs_norm_sub_norm_le _ _
      _ ≤ (‖y α₂‖ + ‖y α₃‖) * γ := hdiff
      _ ≤ ε := hsmall.le
    dsimp [ε] at hdist_le
    linarith
  have hT_norm : ∀ x : C₀(Λ, 𝕜), ‖T x‖ = γ * ‖x‖ := by
    intro x
    by_cases hx : x = 0
    · simp [hx]
    · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      let u : C₀(Λ, 𝕜) := ((‖x‖⁻¹ : ℝ) : 𝕜) • x
      have hu_norm : ‖u‖ = 1 := by
        rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr hx_pos.le),
          inv_mul_cancel₀ hx_pos.ne']
      have hTu : ‖T u‖ = γ := hunit_norm u hu_norm
      have hx_eq : x = ((‖x‖ : ℝ) : 𝕜) • u := by
        dsimp [u]
        rw [smul_smul, ← RCLike.ofReal_mul, mul_inv_cancel₀ hx_pos.ne', RCLike.ofReal_one, one_smul]
      conv_lhs => rw [hx_eq]
      rw [map_smul, norm_smul, RCLike.norm_ofReal, abs_of_pos hx_pos, hTu, mul_comm]
  let S : C₀(Λ, 𝕜) →ₗᵢ[𝕜] C₀(Λ, 𝕜) :=
    { toLinearMap := ((γ⁻¹ : ℝ) : 𝕜) • T
      norm_map' := fun x ↦ by
        rw [LinearMap.smul_apply, norm_smul, RCLike.norm_ofReal,
          abs_of_nonneg (inv_nonneg.mpr hγ_pos.le), hT_norm x, ← mul_assoc,
          inv_mul_cancel₀ hγ_pos.ne', one_mul] }
  have hTS : T = ((γ : ℝ) : 𝕜) • S.toLinearMap := by
    ext x l
    dsimp [S]
    rw [_root_.smul_apply, _root_.smul_apply, smul_eq_mul, smul_eq_mul, RCLike.ofReal_inv,
      ← mul_assoc, mul_inv_cancel₀ (RCLike.ofReal_ne_zero.mpr hγ_pos.ne'), one_mul]
  let T_CLM : C₀(Λ, 𝕜) →L[𝕜] C₀(Λ, 𝕜) :=
    LinearMap.mkContinuous T γ (fun x ↦ (hT_norm x).le)
  have hcoord : ∀ (x : C₀(Λ, 𝕜)) (β : Λ₁), T x β.1 = ((γ : ℝ) : 𝕜) * μ β.1 * x (τ β) := by
    intro x β
    have hsum : HasSum (fun α : Λ ↦ x α * T (single α (1 : 𝕜)) β.1) (T x β.1) := by
      have h1 := ((hasSum_smul_single_one x).mapL T_CLM).mapL (evalCLM 𝕜 β.1)
      rw [evalCLM_apply] at h1
      refine h1.congr_fun fun α ↦ ?_
      rw [evalCLM_apply]
      simp [T_CLM, map_smul]
    have hsum_pt : HasSum (fun α : Λ ↦ x α * T (single α (1 : 𝕜)) β.1)
        (((γ : ℝ) : 𝕜) * μ β.1 * x (τ β)) := by
      have heq_fn : (fun α : Λ ↦ x α * T (single α (1 : 𝕜)) β.1) =
          (fun α : Λ ↦ if α = τ β then ((γ : ℝ) : 𝕜) * μ β.1 * x (τ β) else 0) := by
        ext α
        by_cases hα : α = τ β
        · subst hα
          simp only [↓reduceIte, hμ_eq β]
          ring
        · simp only [hα, ↓reduceIte, hsingle_ortho (τ β) α (Ne.symm hα) β.1 (hτ_mem β),
            mul_zero]
      rw [heq_fn]
      exact hasSum_ite_eq (τ β) (((γ : ℝ) : 𝕜) * μ β.1 * x (τ β))
    exact hsum.unique hsum_pt
  have hoff : ∀ (x : C₀(Λ, 𝕜)) (β' : Λ), β' ∉ Λ₁ → ‖T x β'‖ ≤ γ * ‖x‖ :=
    fun x β' _ ↦ (norm_coe_le_norm (T x) β').trans (hT_norm x).le
  exact ⟨γ, Λ₁, μ, τ, S, hγ_pos, hμ_norm, hτ_surj, hTS, hcoord, hoff⟩

/-- **Theorem 3.4** (`\label{thm:c_0}`, TFAE characterization) for `c₀(Λ)`:
for a nonzero `𝕜`-linear map `T : C₀(Λ, 𝕜) →ₗ[𝕜] C₀(Λ, 𝕜)` on an infinite discrete index space
`Λ`, two-way TEA-pair preservation, two-way norm-parallel preservation, and being a positive real
multiple of a (not necessarily surjective) linear isometry are equivalent. -/
theorem preservesTEAPairsBothWays_tfae {𝕜 Λ : Type*} [RCLike 𝕜] [TopologicalSpace Λ]
    [DiscreteTopology Λ] [Infinite Λ] {T : C₀(Λ, 𝕜) →ₗ[𝕜] C₀(Λ, 𝕜)} (hT_ne : T ≠ 0) :
    List.TFAE [
      NormedSpace.PreservesTEAPairsBothWays T,
      NormedSpace.PreservesNormParallelBothWays T,
      ∃ (γ : ℝ) (S : C₀(Λ, 𝕜) →ₗᵢ[𝕜] C₀(Λ, 𝕜)),
        0 < γ ∧ T = ((γ : ℝ) : 𝕜) • S.toLinearMap
    ] := by
  tfae_have 1 → 2 := fun h ↦ h.preservesNormParallelBothWays
  tfae_have 2 → 3 := fun h ↦ by
    obtain ⟨γ, _, _, _, S, hγ, _, _, hTS, _, _⟩ :=
      exists_coord_rep_of_preservesNormParallelBothWays hT_ne h
    exact ⟨γ, S, hγ, hTS⟩
  tfae_have 3 → 1 := by
    rintro ⟨γ, S, hγ, rfl⟩
    refine NormedSpace.preservesTEAPairsBothWays_of_smul_isometry hγ fun x ↦ ?_
    rw [LinearMap.smul_apply, norm_smul, RCLike.norm_ofReal, abs_of_pos hγ]
    exact congrArg (γ * ·) (S.norm_map x)
  tfae_finish

/-- Holsztyński-style coordinate representation (Theorem 3.4, `main.tex:1241-1242`) deduced for
any linear isometry `S : C₀(Λ, 𝕜) →ₗᵢ[𝕜] C₀(Λ, 𝕜)` on an infinite discrete space `Λ`. -/
theorem exists_coord_rep_of_isometry {𝕜 Λ : Type*} [RCLike 𝕜] [TopologicalSpace Λ]
    [DiscreteTopology Λ] [Infinite Λ] (S : C₀(Λ, 𝕜) →ₗᵢ[𝕜] C₀(Λ, 𝕜)) :
    ∃ (Λ₁ : Set Λ) (μ : Λ → 𝕜) (τ : Λ₁ → Λ),
      (∀ β ∈ Λ₁, ‖μ β‖ = 1) ∧
      Function.Surjective τ ∧
      (∀ (x : C₀(Λ, 𝕜)) (β : Λ₁), S x β.1 = μ β.1 * x (τ β)) ∧
      (∀ (x : C₀(Λ, 𝕜)) (β' : Λ), β' ∉ Λ₁ → ‖S x β'‖ ≤ ‖x‖) := by
  classical
  have hS_ne : S.toLinearMap ≠ 0 := by
    intro h0
    obtain ⟨α⟩ := (inferInstance : Nonempty Λ)
    have hnorm := S.norm_map (single α (1 : 𝕜))
    have hS0 : S (single α (1 : 𝕜)) = 0 := congrArg (· (single α (1 : 𝕜))) h0
    rw [hS0, norm_zero, norm_single, norm_one] at hnorm
    exact zero_ne_one hnorm
  have hPar : NormedSpace.PreservesNormParallelBothWays S.toLinearMap :=
    (NormedSpace.preservesTEAPairsBothWays_of_smul_isometry zero_lt_one fun x ↦ by
      rw [one_mul]
      exact S.norm_map x).preservesNormParallelBothWays
  obtain ⟨γ, Λ₁, μ, τ, S', hγ, hμ, hτ, hEq, hcoord, hoff⟩ :=
    exists_coord_rep_of_preservesNormParallelBothWays hS_ne hPar
  have hγ1 : γ = 1 := by
    obtain ⟨α⟩ := (inferInstance : Nonempty Λ)
    have h1 : ‖S.toLinearMap (single α (1 : 𝕜))‖ = 1 := by
      change ‖S (single α (1 : 𝕜))‖ = 1
      rw [S.norm_map, norm_single, norm_one]
    have h2 : ‖S.toLinearMap (single α (1 : 𝕜))‖ = γ * ‖S' (single α (1 : 𝕜))‖ := by
      rw [hEq, LinearMap.smul_apply, norm_smul, RCLike.norm_ofReal, abs_of_pos hγ]
      rfl
    rw [S'.norm_map, norm_single, norm_one, mul_one] at h2
    exact h2.symm.trans h1
  refine ⟨Λ₁, μ, τ, hμ, hτ, fun x β ↦ ?_, fun x β' hβ' ↦ ?_⟩
  · simpa [hγ1] using hcoord x β
  · simpa [hγ1] using hoff x β' hβ'

/-- **Case-1 Erratum Counterexample for `(3.3)` (`\label{eq:Lambda_2}`, `main.tex:1123`)**:
the linear isometry `S` on `C₀(ℕ, 𝕜)` defined by `(S y) 0 = y 0`, `(S y) 1 = (1 / 2) * y 0`, and
`(S y) (n + 2) = y (n + 1)` preserves both TEA pairs and norm-parallel pairs in both directions,
satisfies the repaired normalized representation with `‖T y β'‖ ≤ γ * ‖y‖` for `β' ∉ Λ₁`, and
admits **no** tuple `(γ, Λ₁, μ, τ)` satisfying both `(3.2)` and the literal unnormalized
inequality `(3.3)` (`‖T y β'‖ ≤ γ` for `β' ∉ Λ₁` and all `y : C₀(ℕ, 𝕜)`). -/
theorem exists_counterexample_eq_Lambda_2_unbounded_norm {𝕜 : Type*} [RCLike 𝕜] :
    ∃ (T : C₀(ℕ, 𝕜) →ₗ[𝕜] C₀(ℕ, 𝕜)) (S : C₀(ℕ, 𝕜) →ₗᵢ[𝕜] C₀(ℕ, 𝕜)),
      T ≠ 0 ∧
      NormedSpace.PreservesTEAPairsBothWays T ∧
      NormedSpace.PreservesNormParallelBothWays T ∧
      T = S.toLinearMap ∧
      (∃ (γ : ℝ) (Λ₁ : Set ℕ) (μ : ℕ → 𝕜) (τ : Λ₁ → ℕ),
        0 < γ ∧ (∀ β ∈ Λ₁, ‖μ β‖ = 1) ∧ Function.Surjective τ ∧
        (∀ (y : C₀(ℕ, 𝕜)) (β : Λ₁), T y β.1 = ((γ : ℝ) : 𝕜) * μ β.1 * y (τ β)) ∧
        (∀ (y : C₀(ℕ, 𝕜)) (β' : ℕ), β' ∉ Λ₁ → ‖T y β'‖ ≤ γ * ‖y‖)) ∧
      ¬ ∃ (γ : ℝ) (Λ₁ : Set ℕ) (μ : ℕ → 𝕜) (τ : Λ₁ → ℕ),
        0 < γ ∧ (∀ β ∈ Λ₁, ‖μ β‖ = 1) ∧ Function.Surjective τ ∧
        (∀ (y : C₀(ℕ, 𝕜)) (β : Λ₁), T y β.1 = ((γ : ℝ) : 𝕜) * μ β.1 * y (τ β)) ∧
        (∀ (y : C₀(ℕ, 𝕜)) (β' : ℕ), β' ∉ Λ₁ → ‖T y β'‖ ≤ γ) := by
  let f : C₀(ℕ, 𝕜) → ℕ → 𝕜 := fun y n ↦
    match n with
    | 0 => y 0
    | 1 => (1 / 2 : 𝕜) * y 0
    | n + 2 => y (n + 1)
  have hf_tendsto : ∀ y : C₀(ℕ, 𝕜), Tendsto (f y) cofinite (𝓝 0) := by
    intro y
    rw [Nat.cofinite_eq_atTop, ← tendsto_add_atTop_iff_nat 2]
    have hy : Tendsto (fun n ↦ y (n + 1)) atTop (𝓝 0) :=
      (tendsto_add_atTop_iff_nat 1).mpr (Nat.cofinite_eq_atTop ▸ y.tendsto_cofinite)
    simpa [f] using hy
  have hhalf_norm : ‖(1 / 2 : 𝕜)‖ = 1 / 2 := by
    have hcast : (1 / 2 : 𝕜) = ((1 / 2 : ℝ) : 𝕜) := by push_cast; rfl
    rw [hcast, RCLike.norm_ofReal, abs_of_pos (by norm_num)]
  let S_fun : C₀(ℕ, 𝕜) → C₀(ℕ, 𝕜) := fun y ↦ mkOfDiscrete (f y) (hf_tendsto y)
  have hS_fun (y : C₀(ℕ, 𝕜)) (n : ℕ) : S_fun y n = f y n :=
    congrFun (coe_mkOfDiscrete (f y) (hf_tendsto y)) n
  let S : C₀(ℕ, 𝕜) →ₗᵢ[𝕜] C₀(ℕ, 𝕜) :=
    { toFun := S_fun
      map_add' := fun y₁ y₂ ↦ by
        ext n
        simp only [FunLike.coe_add, Pi.add_apply, hS_fun]
        rcases n with _ | _ | n <;> simp [f, mul_add]
      map_smul' := fun c y ↦ by
        ext n
        simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hS_fun]
        rcases n with _ | _ | n <;> simp [f, mul_left_comm]
      norm_map' := fun y ↦ by
        refine le_antisymm ((norm_le (norm_nonneg y)).mpr fun n ↦ ?_)
          ((norm_le (norm_nonneg _)).mpr fun n ↦ ?_)
        · change ‖S_fun y n‖ ≤ ‖y‖
          rw [hS_fun]
          rcases n with _ | _ | n
          · exact norm_coe_le_norm y 0
          · dsimp [f]
            rw [norm_mul, hhalf_norm]
            linarith [norm_coe_le_norm y 0, norm_nonneg (y 0)]
          · exact norm_coe_le_norm y (n + 1)
        · rcases n with _ | n
          · calc ‖y 0‖ = ‖S_fun y 0‖ := by rw [hS_fun]
              _ ≤ ‖S_fun y‖ := norm_coe_le_norm (S_fun y) 0
          · calc ‖y (n + 1)‖ = ‖S_fun y (n + 2)‖ := by rw [hS_fun]
              _ ≤ ‖S_fun y‖ := norm_coe_le_norm (S_fun y) (n + 2) }
  let T : C₀(ℕ, 𝕜) →ₗ[𝕜] C₀(ℕ, 𝕜) := S.toLinearMap
  have hT_apply (y : C₀(ℕ, 𝕜)) (n : ℕ) : T y n = f y n := hS_fun y n
  let Λ₀ : Set ℕ := ({1} : Set ℕ)ᶜ
  let τ₀ : Λ₀ → ℕ := fun β ↦ if β.1 = 0 then 0 else β.1 - 1
  have hT_ne : T ≠ 0 := by
    intro h0
    have hval := congrArg (fun L : C₀(ℕ, 𝕜) →ₗ[𝕜] C₀(ℕ, 𝕜) ↦ L (single 0 1) 0) h0
    rw [hT_apply] at hval
    simp [f] at hval
  have hTEA : NormedSpace.PreservesTEAPairsBothWays T :=
    NormedSpace.preservesTEAPairsBothWays_of_smul_isometry zero_lt_one fun y ↦ by
      rw [one_mul]
      exact S.norm_map y
  have hPar : NormedSpace.PreservesNormParallelBothWays T :=
    hTEA.preservesNormParallelBothWays
  have hτ_surj : Function.Surjective τ₀ := by
    intro n
    rcases n with _ | n
    · refine ⟨⟨0, by simp [Λ₀]⟩, ?_⟩
      simp [τ₀]
    · refine ⟨⟨n + 2, by simp [Λ₀]⟩, ?_⟩
      simp [τ₀]
  have hcoord₀ : ∀ (y : C₀(ℕ, 𝕜)) (β : Λ₀),
      T y β.1 = ((1 : ℝ) : 𝕜) * (1 : 𝕜) * y (τ₀ β) := by
    intro y ⟨k, hk⟩
    simp only [Λ₀, Set.mem_compl_iff, Set.mem_singleton_iff] at hk
    rw [hT_apply]
    rcases k with _ | _ | n
    · simp [f, τ₀]
    · exact (hk rfl).elim
    · simp [f, τ₀]
  have hoff₀ : ∀ (y : C₀(ℕ, 𝕜)) (α' : ℕ), α' ∉ Λ₀ → ‖T y α'‖ ≤ 1 * ‖y‖ := by
    intro y α' hα'
    simp only [Λ₀, Set.mem_compl_iff, Set.mem_singleton_iff, not_not] at hα'
    subst hα'
    rw [hT_apply]
    dsimp [f]
    rw [norm_mul, hhalf_norm, one_mul]
    linarith [norm_coe_le_norm y 0, norm_nonneg (y 0)]
  refine ⟨T, S, hT_ne, hTEA, hPar, rfl,
    ⟨1, Λ₀, fun _ ↦ 1, τ₀, zero_lt_one, fun _ _ ↦ norm_one, hτ_surj, hcoord₀, hoff₀⟩, ?_⟩
  rintro ⟨γ, Λ₁, μ, τ, hγ, hμ, hτ, hcoord, hoff⟩
  obtain ⟨β₀, hβ₀⟩ := hτ 1
  have hβ₀_norm : ‖T (single 1 (1 : 𝕜)) β₀.1‖ = γ := by
    rw [hcoord (single 1 (1 : 𝕜)) β₀, hβ₀, single_eq_same, mul_one, norm_mul,
      RCLike.norm_ofReal, abs_of_pos hγ, hμ β₀.1 β₀.2, mul_one]
  have hγ_eq : γ = 1 := by
    rw [hT_apply] at hβ₀_norm
    rcases hk : β₀.1 with _ | _ | _ | n
    · rw [hk] at hβ₀_norm
      dsimp [f] at hβ₀_norm
      simp [single_apply] at hβ₀_norm
      linarith
    · rw [hk] at hβ₀_norm
      dsimp [f] at hβ₀_norm
      simp [single_apply] at hβ₀_norm
      linarith
    · rw [hk] at hβ₀_norm
      dsimp [f] at hβ₀_norm
      rw [single_eq_same, norm_one] at hβ₀_norm
      exact hβ₀_norm.symm
    · rw [hk] at hβ₀_norm
      dsimp [f] at hβ₀_norm
      simp [single_apply] at hβ₀_norm
      linarith
  have h1_not : 1 ∉ Λ₁ := by
    intro h1
    let m : ℕ := τ ⟨1, h1⟩
    have hm_norm : ‖T (single m (1 : 𝕜)) 1‖ = 1 := by
      have hc := hcoord (single m (1 : 𝕜)) ⟨1, h1⟩
      change T (single m (1 : 𝕜)) 1 = ((γ : ℝ) : 𝕜) * μ 1 * single m (1 : 𝕜) m at hc
      rw [hc, single_eq_same, mul_one, norm_mul, RCLike.norm_ofReal, abs_of_pos hγ,
        hμ 1 h1, mul_one, hγ_eq]
    rw [hT_apply] at hm_norm
    dsimp [f] at hm_norm
    rw [norm_mul, hhalf_norm] at hm_norm
    have hle : ‖(single m (1 : 𝕜)) 0‖ ≤ 1 := by
      rw [single_apply]
      split_ifs <;> simp
    nlinarith
  have hbound := hoff (single 0 (3 : 𝕜)) 1 h1_not
  have hx_val : ‖T (single 0 (3 : 𝕜)) 1‖ = 3 / 2 := by
    rw [hT_apply]
    dsimp [f]
    rw [single_eq_same]
    have hcast : (1 / 2 : 𝕜) * (3 : 𝕜) = ((3 / 2 : ℝ) : 𝕜) := by push_cast; ring
    rw [hcast, RCLike.norm_ofReal, abs_of_pos (by norm_num)]
  linarith

end ZeroAtInftyContinuousMap

end Papers.arxiv_2407_19276
