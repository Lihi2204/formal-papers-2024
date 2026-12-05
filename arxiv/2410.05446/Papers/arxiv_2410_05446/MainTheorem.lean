module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Balan, Efstratios Tsoukanis, Matthias
   Wellershoff, "Stability of sorting based embeddings", arXiv:2410.05446,
   https://arxiv.org/abs/2410.05446. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_05446.SpanObstruction

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Main Bi-Lipschitz Stability Theorem for Sorting-Based Embeddings

This module formalizes the inductive lower-Lipschitz step and the main theorem of Balan,
Tsoukanis, and Wellershoff, *Stability of sorting based embeddings* (`arXiv:2410.05446`), together
with a concrete non-degenerate intended-domain witness, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2410_05446.exists_induction_step_vec`:
  induction step producing a nonzero orthogonal vector `f_next` satisfying the nested
  hyperplane-distance and stabiliser-gap inequalities along with vanishing local lower Lipschitz
  constant at `∑ j, f j + f_next` (generalizing the source statement by omitting the unused
  assumption `‖f 0‖ = 1` and allowing `p = 0`).
* `Papers.arxiv_2410_05446.separatesOrbits_iff_satisfiesBiLipschitz`:
  orbit separation `SeparatesOrbits G (sortEmbedding e α Φ)` holds if and only if
  `SatisfiesBiLipschitz G (sortEmbedding e α Φ)` holds.
* `Papers.arxiv_2410_05446.injective_quotientEmbedding_iff_biLipschitzWith`:
  quotient metric characterization showing injectivity of `quotientEmbedding e α Φ` on
  `MulAction.orbitRel.Quotient G V` is equivalent to `BiLipschitzWith K₁ K₂` for some `K₁ K₂`.
* `Papers.arxiv_2410_05446.thm_main_nondegenerate_witness`:
  concrete non-degenerate intended-domain witness with `S₂` acting on `ℝ²` by coordinate swaps.

## Source correspondence

Read against `main.tex` (`arXiv:2410.05446`):

* `\label{lem:induction_step:sec:D}`: `exists_induction_step_vec`.
* `\label{thm:main}`: `separatesOrbits_iff_satisfiesBiLipschitz`,
  `injective_quotientEmbedding_iff_biLipschitzWith`.

## Formalization Notes

None for the statements formalized in this module; the induction step uses the repaired strict
perturbation lemmas from `Papers.arxiv_2410_05446.Combinatorics`.
-/

@[expose] public section

open scoped InnerProductSpace NNReal Topology
open Filter Finset Function PaperLib

namespace Papers.arxiv_2410_05446

/-! ### Local Helpers for Induction Step and Main Proof -/

section LocalHelpers

private lemma orbitRel_smul_right_iff {G V : Type*} [Group G] [MulAction G V]
    (g : G) (v w : V) :
    MulAction.orbitRel G V v (g • w) ↔ MulAction.orbitRel G V v w := by
  simp only [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  exact ⟨fun ⟨h, hh⟩ ↦ ⟨h * g, by rw [mul_smul, hh]⟩,
    fun ⟨h, hh⟩ ↦ ⟨h * g⁻¹, by rw [mul_smul, inv_smul_smul, hh]⟩⟩

private lemma norm_eq_of_tendsto_const_norm {V : Type*} [NormedAddCommGroup V]
    {s : ℕ → V} {z : V} {R : ℝ} (hs : Tendsto s atTop (𝓝 z)) (hnorm : ∀ n, ‖s n‖ = R) :
    ‖z‖ = R := by
  have hlim : Tendsto (fun n ↦ ‖s n‖) atTop (𝓝 ‖z‖) :=
    continuous_norm.continuousAt.tendsto.comp hs
  rw [show (fun n ↦ ‖s n‖) = fun _ ↦ R from funext hnorm] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

private lemma coorbit_ofLp_sum {G V : Type*} {M p : ℕ}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [SMul G V]
    (e : Fin M ≃ G) (φ : V) (s : Finset (Fin p)) (f : Fin p → V) :
    (coorbit e φ (∑ j ∈ s, f j)).ofLp = ∑ j ∈ s, (coorbit e φ (f j)).ofLp := by
  rw [map_sum]; ext k; simp [Finset.sum_apply]

private lemma span_orthogonal_repr {V : Type*} {p : ℕ}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {f : Fin p → V} (hf_ne : ∀ j, f j ≠ 0)
    (hf_ortho : ∀ ⦃i j : Fin p⦄, i ≠ j → ⟪f i, f j⟫_ℝ = 0)
    {z : V} (hz : z ∈ Submodule.span ℝ (Set.range f)) :
    z = ∑ j : Fin p, (⟪z, f j⟫_ℝ / ‖f j‖ ^ 2) • f j := by
  rcases (Submodule.mem_span_range_iff_exists_fun ℝ).mp hz with ⟨a, rfl⟩
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hinner : ⟪∑ i : Fin p, a i • f i, f j⟫_ℝ = a j * ‖f j‖ ^ 2 := by
    rw [sum_inner, Finset.sum_eq_single j (fun i _ hij ↦ by
      rw [real_inner_smul_left, hf_ortho hij, mul_zero]) (fun h ↦ absurd (Finset.mem_univ j) h),
      real_inner_smul_left, real_inner_self_eq_norm_sq]
  rw [hinner, mul_div_cancel_right₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr (hf_ne j)))]

private lemma linearIndependent_of_orthogonal {V : Type*} {p : ℕ}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {f : Fin p → V} (hf_ne : ∀ j, f j ≠ 0)
    (hf_ortho : ∀ ⦃i j : Fin p⦄, i ≠ j → ⟪f i, f j⟫_ℝ = 0) :
    LinearIndependent ℝ f := by
  rw [Fintype.linearIndependent_iff]
  intro a ha j
  have hinner : ⟪∑ i : Fin p, a i • f i, f j⟫_ℝ = 0 := by rw [ha, inner_zero_left]
  rw [sum_inner, Finset.sum_eq_single j (fun i _ hij ↦ by
    rw [real_inner_smul_left, hf_ortho hij, mul_zero]) (fun h ↦ absurd (Finset.mem_univ j) h),
    real_inner_smul_left, real_inner_self_eq_norm_sq] at hinner
  exact (mul_eq_zero.mp hinner).resolve_right (pow_ne_zero 2 (norm_ne_zero_iff.mpr (hf_ne j)))

private lemma exists_pos_four_mul_lt_stabiliserGap {G V : Type*} [Group G] [Finite G]
    [NormedAddCommGroup V] [MulAction G V] (v : V) :
    ∃ R : ℝ, 0 < R ∧ ((4 * R : ℝ) : WithTop ℝ) < stabiliserGap G v := by
  cases hs : stabiliserGap G v with
  | top => exact ⟨1, zero_lt_one, WithTop.coe_lt_top _⟩
  | coe s =>
    have hs_pos : 0 < s := WithTop.coe_lt_coe.1 (hs ▸ stabiliserGap_pos G v)
    exact ⟨s / 8, by linarith, by rw [WithTop.coe_lt_coe]; linarith⟩

private lemma exists_pos_le_fin {N : ℕ} (a : Fin N → ℝ) (ha : ∀ ℓ, 0 < a ℓ) (b : ℝ) (hb : 0 < b) :
    ∃ R : ℝ, 0 < R ∧ (∀ ℓ : Fin N, R ≤ a ℓ) ∧ R ≤ b := by
  by_cases hN : N = 0
  · subst hN; exact ⟨b, hb, fun ℓ ↦ Fin.elim0 ℓ, le_rfl⟩
  · have : Nonempty (Fin N) := ⟨⟨0, Nat.pos_of_ne_zero hN⟩⟩
    exact ⟨min b (Finset.univ.inf' Finset.univ_nonempty a),
      lt_min hb ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun ℓ _ ↦ ha ℓ),
      fun ℓ ↦ (min_le_right _ _).trans (Finset.inf'_le a (Finset.mem_univ ℓ)),
      min_le_left _ _⟩

private lemma eventually_minMaxDiff_coorbit_lt_half {G V : Type*} {M : ℕ}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [SMul G V]
    (e : Fin M ≃ G) (φ : V) (x : Fin M → ℝ) {z : ℕ → V} (hz : Tendsto z atTop (𝓝 0)) :
    ∀ᶠ i in atTop, ((minMaxDiff (coorbit e φ (z i)).ofLp : ℝ) : WithTop ℝ) <
      ((1 / 2 : ℝ) : WithTop ℝ) * hyperplaneDist x := by
  have h_le : ∀ i, minMaxDiff (coorbit e φ (z i)).ofLp ≤ √2 * ‖coorbit e φ‖ * ‖z i‖ := fun i ↦
    (minMaxDiff_le_sqrt_two_mul_norm _).trans <| by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (ContinuousLinearMap.le_opNorm (coorbit e φ) (z i)) (Real.sqrt_nonneg 2)
  have h_lim : Tendsto (fun i ↦ minMaxDiff (coorbit e φ (z i)).ofLp) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ minMaxDiff_nonneg _) h_le
      (by simpa using tendsto_const_nhds.mul (continuous_norm.continuousAt.tendsto.comp hz))
  cases hd : hyperplaneDist x with
  | top =>
    rw [WithTop.mul_top (WithTop.coe_ne_zero.2 (by norm_num))]
    exact Eventually.of_forall fun _ ↦ WithTop.coe_lt_top _
  | coe r =>
    have hr_pos : 0 < r := WithTop.coe_lt_coe.1 (hd ▸ hyperplaneDist_pos x)
    have h_ev := (tendsto_order.1 h_lim).2 ((1 / 2 : ℝ) * r) (by positivity)
    exact h_ev.mono fun i hi ↦ by rw [← WithTop.coe_mul, WithTop.coe_lt_coe]; exact hi

private lemma filter_lt_succ_eq_insert' {p m : ℕ} (hm : m < p) :
    Finset.univ.filter (fun j : Fin p ↦ j.val < m + 1) =
      insert ⟨m, hm⟩ (Finset.Iio ⟨m, hm⟩) := by
  ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_Iio, Fin.ext_iff, Fin.lt_def]; omega

private lemma filter_lt_eq_Iio' {p m : ℕ} (hm : m < p) :
    Finset.univ.filter (fun j : Fin p ↦ j.val < m) = Finset.Iio ⟨m, hm⟩ := by
  ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio, Fin.lt_def]

private lemma filter_lt_eq_Iic' {p m : ℕ} (hm : m < p) :
    Finset.univ.filter (fun j : Fin p ↦ j.val < m + 1) = Finset.Iic ⟨m, hm⟩ := by
  ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic, Fin.le_def]; omega

private lemma groupStabiliser_sum_le_Iic {G V : Type*} {p : ℕ} [Group G] [Finite G]
    [NormedAddCommGroup V] [DistribMulAction G V] [IsIsometricSMul G V]
    {f : Fin p → V}
    (h_nest : ∀ ⦃k : Fin p⦄, 0 < k.val →
      ((‖f k‖ : ℝ) : WithTop ℝ) <
        ((1 / 2 : ℝ) : WithTop ℝ) * stabiliserGap G (∑ j ∈ Finset.Iio k, f j))
    (k : Fin p) :
    groupStabiliser G (∑ j, f j) ≤ groupStabiliser G (∑ j ∈ Finset.Iic k, f j) := by
  suffices h : ∀ d : ℕ, ∀ m : ℕ, (hm : m < p) → m + 1 + d = p →
      groupStabiliser G (∑ j, f j) ≤
        groupStabiliser G (∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ j.val < m + 1), f j) by
    simpa only [filter_lt_eq_Iic' k.isLt] using h (p - (k.val + 1)) k.val k.isLt (by omega)
  intro d
  induction d with
  | zero =>
    intro m hm hmp
    have hfull : Finset.univ.filter (fun j : Fin p ↦ j.val < m + 1) = Finset.univ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
    rw [hfull]
  | succ d ih =>
    intro m hm hmp
    have hm1 : m + 1 < p := by omega
    let k' : Fin p := ⟨m + 1, hm1⟩
    have hsub := ih (m + 1) hm1 (by omega)
    have hsum : (∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ j.val < m + 2), f j) =
        (∑ j ∈ Finset.Iio k', f j) + f k' := by
      rw [filter_lt_succ_eq_insert' hm1, Finset.sum_insert Finset.notMem_Iio_self, add_comm]
    have hinc : groupStabiliser G ((∑ j ∈ Finset.Iio k', f j) + f k') ≤
        groupStabiliser G (∑ j ∈ Finset.Iio k', f j) :=
      groupStabiliser_add_le (h_nest (by simp [k'] : 0 < k'.val))
    rw [← hsum, ← filter_lt_eq_Iio' hm1] at hinc
    exact hsub.trans hinc

private lemma smul_eq_self_of_mem_groupStabiliser_sum {G V : Type*} {p : ℕ} [Group G] [Finite G]
    [NormedAddCommGroup V] [DistribMulAction G V] [IsIsometricSMul G V]
    {f : Fin p → V}
    (h_nest : ∀ ⦃k : Fin p⦄, 0 < k.val →
      ((‖f k‖ : ℝ) : WithTop ℝ) <
        ((1 / 2 : ℝ) : WithTop ℝ) * stabiliserGap G (∑ j ∈ Finset.Iio k, f j))
    {g : G} (hg : g ∈ groupStabiliser G (∑ j, f j)) (k : Fin p) :
    g • f k = f k := by
  have hprefix : ∀ m : Fin p,
      g • (∑ j ∈ Finset.Iic m, f j) = ∑ j ∈ Finset.Iic m, f j := fun m ↦
    MulAction.mem_stabilizer_iff.mp (groupStabiliser_sum_le_Iic h_nest m hg)
  rcases k with ⟨kv, hkv⟩
  cases kv with
  | zero =>
    have hIic : (Finset.Iic (⟨0, hkv⟩ : Fin p)) = {⟨0, hkv⟩} := by
      ext j; simp [Fin.ext_iff, Fin.le_def]
    simpa [hIic] using hprefix ⟨0, hkv⟩
  | succ kv =>
    let k0 : Fin p := ⟨kv, by omega⟩
    let k1 : Fin p := ⟨kv + 1, hkv⟩
    have hIic : Finset.Iic k1 = insert k1 (Finset.Iic k0) := by
      ext j; simp only [Finset.mem_Iic, Finset.mem_insert, Fin.ext_iff, Fin.le_def, k0, k1]; omega
    have hnot : k1 ∉ Finset.Iic k0 := by simp [Finset.mem_Iic, Fin.le_def, k0, k1]
    have h1 := hprefix k1
    rw [hIic, Finset.sum_insert hnot, smul_add, hprefix k0] at h1
    exact add_right_cancel h1

private lemma tendsto_if_atTop {V : Type*} [NormedAddCommGroup V]
    {P : ℕ → Prop} [DecidablePred P] {a b : ℕ → V} {z : V}
    (ha : Tendsto a atTop (𝓝 z)) (hb : Tendsto b atTop (𝓝 z)) :
    Tendsto (fun i ↦ if P i then a i else b i) atTop (𝓝 z) := by
  rw [Metric.tendsto_atTop] at ha hb ⊢
  intro ε hε
  obtain ⟨Na, hNa⟩ := ha ε hε
  obtain ⟨Nb, hNb⟩ := hb ε hε
  refine ⟨max Na Nb, fun i hi ↦ ?_⟩
  split_ifs
  · exact hNa i ((le_max_left _ _).trans hi)
  · exact hNb i ((le_max_right _ _).trans hi)

end LocalHelpers

/-! ### Induction Step -/

section InductionStep

variable {G V : Type*} {M N D : ℕ}

private lemma coe_lt_half_stabiliserGap_of_four_mul {G V : Type*} [Group G]
    [NormedAddCommGroup V] [MulAction G V] {v : V} {R : ℝ} (hR_pos : 0 < R)
    (hR : ((4 * R : ℝ) : WithTop ℝ) < stabiliserGap G v) :
    ((R : ℝ) : WithTop ℝ) < ((1 / 2 : ℝ) : WithTop ℝ) * stabiliserGap G v := by
  cases hs : stabiliserGap G v with
  | top =>
    rw [WithTop.mul_top (WithTop.coe_ne_zero.2 (by norm_num))]
    exact WithTop.coe_lt_top _
  | coe s =>
    rw [hs, WithTop.coe_lt_coe] at hR
    rw [← WithTop.coe_mul, WithTop.coe_lt_coe]
    linarith

private lemma coe_lt_hyperplaneDist_of_lt_half {M : ℕ} {x y : Fin M → ℝ}
    (h : ((minMaxDiff y : ℝ) : WithTop ℝ) < ((1 / 2 : ℝ) : WithTop ℝ) * hyperplaneDist x) :
    ((minMaxDiff y : ℝ) : WithTop ℝ) < hyperplaneDist x := by
  cases hd : hyperplaneDist x with
  | top => exact WithTop.coe_lt_top _
  | coe d =>
    have hd_pos : 0 < d := WithTop.coe_lt_coe.1 (hd ▸ hyperplaneDist_pos x)
    rw [hd, ← WithTop.coe_mul, WithTop.coe_lt_coe] at h
    rw [WithTop.coe_lt_coe]; linarith

private lemma induction_step_sortedCoorbits_eq {G V : Type*} {M N : ℕ}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [SMul G V]
    (e : Fin M ≃ G) (Φ : Fin N → V) {f_sum Pv vi wi vorthi ui v'i w'i : V}
    {ti R : ℝ} (hti_gt : 1 < ti)
    (hvi_dec : vi = Pv + vorthi) (hwi_dec : wi = Pv + ui)
    (hv'i_dec : v'i = f_sum + ti • vorthi) (hw'i_dec : w'i = f_sum + ti • ui)
    (htv_norm : ‖ti • vorthi‖ ≤ R) (htu_norm : ‖ti • ui‖ = R)
    (hR_delta : ∀ ℓ : Fin N,
      ((√2 * ‖coorbit e (Φ ℓ)‖ * R : ℝ) : WithTop ℝ) <
        hyperplaneDist (coorbit e (Φ ℓ) f_sum).ofLp)
    (hc23 : ∀ ℓ : Fin N,
      sortingPerms (coorbit e (Φ ℓ) vi).ofLp =
        sortingPerms (coorbit e (Φ ℓ) (f_sum + vorthi)).ofLp ∧
      sortingPerms (coorbit e (Φ ℓ) (f_sum + vorthi)).ofLp ⊆
        sortingPerms (coorbit e (Φ ℓ) f_sum).ofLp ∧
      sortingPerms (coorbit e (Φ ℓ) f_sum).ofLp =
        sortingPerms (coorbit e (Φ ℓ) Pv).ofLp ∧
      sortingPerms (coorbit e (Φ ℓ) wi).ofLp =
        sortingPerms (coorbit e (Φ ℓ) (f_sum + ui)).ofLp ∧
      sortingPerms (coorbit e (Φ ℓ) (f_sum + ui)).ofLp ⊆
        sortingPerms (coorbit e (Φ ℓ) f_sum).ofLp) :
    sortedCoorbits e Φ v'i - sortedCoorbits e Φ w'i =
      ti • (sortedCoorbits e Φ vi - sortedCoorbits e Φ wi) := by
  have hti_pos : 0 < ti := zero_lt_one.trans hti_gt
  choose σ hσ using fun ℓ : Fin N ↦ sortingPerms_nonempty (coorbit e (Φ ℓ) vi).ofLp
  choose τ hτ using fun ℓ : Fin N ↦ sortingPerms_nonempty (coorbit e (Φ ℓ) wi).ofLp
  ext k ℓ
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sortedCoorbits_apply]
  have hσ_fv : σ ℓ ∈ sortingPerms (coorbit e (Φ ℓ) (f_sum + vorthi)).ofLp := (hc23 ℓ).1 ▸ hσ ℓ
  have hσ_f : σ ℓ ∈ sortingPerms (coorbit e (Φ ℓ) f_sum).ofLp := (hc23 ℓ).2.1 hσ_fv
  have hσ_Pv : σ ℓ ∈ sortingPerms (coorbit e (Φ ℓ) Pv).ofLp := (hc23 ℓ).2.2.1 ▸ hσ_f
  have hτ_fu : τ ℓ ∈ sortingPerms (coorbit e (Φ ℓ) (f_sum + ui)).ofLp := (hc23 ℓ).2.2.2.1 ▸ hτ ℓ
  have hτ_f : τ ℓ ∈ sortingPerms (coorbit e (Φ ℓ) f_sum).ofLp := (hc23 ℓ).2.2.2.2 hτ_fu
  have hτ_Pv : τ ℓ ∈ sortingPerms (coorbit e (Φ ℓ) Pv).ofLp := (hc23 ℓ).2.2.1 ▸ hτ_f
  have hseg : ∀ {z z' : V}, z' = f_sum + ti • z → ‖ti • z‖ ≤ R →
      sortingPerms (coorbit e (Φ ℓ) z').ofLp =
        sortingPerms (coorbit e (Φ ℓ) (f_sum + z)).ofLp := by
    intro z z' hz' hz_norm
    have hlt : ((minMaxDiff (coorbit e (Φ ℓ) (ti • z)).ofLp : ℝ) : WithTop ℝ) <
        hyperplaneDist (coorbit e (Φ ℓ) f_sum).ofLp := by
      refine lt_of_le_of_lt (WithTop.coe_le_coe.mpr ?_) (hR_delta ℓ)
      calc minMaxDiff (coorbit e (Φ ℓ) (ti • z)).ofLp
          ≤ √2 * ‖coorbit e (Φ ℓ) (ti • z)‖ := minMaxDiff_le_sqrt_two_mul_norm _
        _ ≤ √2 * (‖coorbit e (Φ ℓ)‖ * ‖ti • z‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (Real.sqrt_nonneg 2)
        _ ≤ √2 * (‖coorbit e (Φ ℓ)‖ * R) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz_norm (norm_nonneg _))
              (Real.sqrt_nonneg 2)
        _ = √2 * ‖coorbit e (Φ ℓ)‖ * R := by ring
    have hseg := sortingPerms_add_smul_eq hlt
      (⟨inv_pos.mpr hti_pos, inv_le_one_of_one_le₀ hti_gt.le⟩ : ti⁻¹ ∈ Set.Ioc (0 : ℝ) 1)
    have h1 : (coorbit e (Φ ℓ) f_sum).ofLp + ti⁻¹ • (coorbit e (Φ ℓ) (ti • z)).ofLp =
        (coorbit e (Φ ℓ) (f_sum + z)).ofLp := by ext m; simp [inv_smul_smul₀ hti_pos.ne']
    have h2 : (coorbit e (Φ ℓ) f_sum).ofLp + (coorbit e (Φ ℓ) (ti • z)).ofLp =
        (coorbit e (Φ ℓ) z').ofLp := by ext m; simp [hz']
    rw [h1, h2] at hseg; exact hseg.symm
  have hσ_v' : σ ℓ ∈ sortingPerms (coorbit e (Φ ℓ) v'i).ofLp :=
    (hseg hv'i_dec htv_norm).symm ▸ hσ_fv
  have hτ_w' : τ ℓ ∈ sortingPerms (coorbit e (Φ ℓ) w'i).ofLp :=
    (hseg hw'i_dec htu_norm.le).symm ▸ hτ_fu
  have hf_eq : permAct (σ ℓ) (coorbit e (Φ ℓ) f_sum).ofLp k =
      permAct (τ ℓ) (coorbit e (Φ ℓ) f_sum).ofLp k :=
    congr_fun ((mem_sortingPerms_iff.mp hσ_f).trans (mem_sortingPerms_iff.mp hτ_f).symm) k
  have hPv_eq : permAct (σ ℓ) (coorbit e (Φ ℓ) Pv).ofLp k =
      permAct (τ ℓ) (coorbit e (Φ ℓ) Pv).ofLp k :=
    congr_fun ((mem_sortingPerms_iff.mp hσ_Pv).trans (mem_sortingPerms_iff.mp hτ_Pv).symm) k
  have hv_eq' : TauCeti.decSort (coorbit e (Φ ℓ) v'i).ofLp k =
      permAct (σ ℓ) (coorbit e (Φ ℓ) f_sum).ofLp k +
        ti * permAct (σ ℓ) (coorbit e (Φ ℓ) vorthi).ofLp k := by
    rw [← mem_sortingPerms_iff.mp hσ_v', hv'i_dec]; simp [permAct_apply, coorbit_apply]
  have hw_eq' : TauCeti.decSort (coorbit e (Φ ℓ) w'i).ofLp k =
      permAct (τ ℓ) (coorbit e (Φ ℓ) f_sum).ofLp k +
        ti * permAct (τ ℓ) (coorbit e (Φ ℓ) ui).ofLp k := by
    rw [← mem_sortingPerms_iff.mp hτ_w', hw'i_dec]; simp [permAct_apply, coorbit_apply]
  have hv_eq : TauCeti.decSort (coorbit e (Φ ℓ) vi).ofLp k =
      permAct (σ ℓ) (coorbit e (Φ ℓ) Pv).ofLp k +
        permAct (σ ℓ) (coorbit e (Φ ℓ) vorthi).ofLp k := by
    rw [← mem_sortingPerms_iff.mp (hσ ℓ), hvi_dec]; simp [permAct_apply, coorbit_apply]
  have hw_eq : TauCeti.decSort (coorbit e (Φ ℓ) wi).ofLp k =
      permAct (τ ℓ) (coorbit e (Φ ℓ) Pv).ofLp k +
        permAct (τ ℓ) (coorbit e (Φ ℓ) ui).ofLp k := by
    rw [← mem_sortingPerms_iff.mp (hτ ℓ), hwi_dec]; simp [permAct_apply, coorbit_apply]
  rw [hv_eq', hw_eq', hv_eq, hw_eq, hf_eq, hPv_eq]; ring

/-- **Induction step**: given an orthogonal nonzero sequence `f : Fin p → V` (`p < finrank ℝ V`)
whose sum `f_sum = ∑ j, f j` has vanishing local lower Lipschitz constant and satisfies the nested
hyperplane-distance and stabiliser-gap bounds, if `sortEmbedding e α Φ` separates orbits, then
there exists a nonzero vector `f_next ∈ (span (range f))ᗮ` extending these properties to
`f_sum + f_next`. -/
theorem exists_induction_step_vec
    [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [DistribMulAction G V] [SMulCommClass ℝ G V] [IsIsometricSMul G V]
    (e : Fin M ≃ G) (α : Matrix (Fin M) (Fin N) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin D))
    (Φ : Fin N → V) {p : ℕ} (hp : p < Module.finrank ℝ V)
    (f : Fin p → V) (hf_ne : ∀ j, f j ≠ 0)
    (hf_ortho : ∀ ⦃i j : Fin p⦄, i ≠ j → ⟪f i, f j⟫_ℝ = 0)
    (h_nest_delta : ∀ (ℓ : Fin N) ⦃k : Fin p⦄, 0 < k.val →
      ((minMaxDiff (coorbit e (Φ ℓ) (f k)).ofLp : ℝ) : WithTop ℝ) <
        hyperplaneDist (∑ j ∈ Finset.Iio k, (coorbit e (Φ ℓ) (f j)).ofLp))
    (h_nest_stab : ∀ ⦃k : Fin p⦄, 0 < k.val →
      ((‖f k‖ : ℝ) : WithTop ℝ) <
        ((1 / 2 : ℝ) : WithTop ℝ) * stabiliserGap G (∑ j ∈ Finset.Iio k, f j))
    (hsep : SeparatesOrbits G (sortEmbedding e α Φ))
    (hvan : LocalLowerLipVanishesAt e α Φ (∑ j, f j)) :
    ∃ f_next ∈ (Submodule.span ℝ (Set.range f))ᗮ, f_next ≠ 0 ∧
      LocalLowerLipVanishesAt e α Φ (∑ j, f j + f_next) ∧
      (∀ ℓ : Fin N,
        ((minMaxDiff (coorbit e (Φ ℓ) f_next).ofLp : ℝ) : WithTop ℝ) <
          hyperplaneDist (coorbit e (Φ ℓ) (∑ j, f j)).ofLp) ∧
      ((‖f_next‖ : ℝ) : WithTop ℝ) <
        ((1 / 2 : ℝ) : WithTop ℝ) * stabiliserGap G (∑ j, f j) := by
  classical
  have : Finite G := Finite.of_equiv (Fin M) e
  have := SMulCommClass.symm ℝ G V
  let F : Submodule ℝ V := Submodule.span ℝ (Set.range f)
  let P : V →L[ℝ] V := F.starProjection
  set f_sum : V := ∑ j : Fin p, f j
  have hf_sum_mem : f_sum ∈ F :=
    Submodule.sum_mem F fun j _ ↦ Submodule.subset_span ⟨j, rfl⟩
  obtain ⟨v₀, w₀, hrel₀, hv₀_lim, hw₀_lim, hrat₀_lim⟩ :=
    (localLowerLipVanishesAt_iff e α Φ _).mp hvan
  have hv₀_ev : ∀ᶠ i in atTop, v₀ i - P (v₀ i) ≠ 0 ∨ w₀ i - P (w₀ i) ≠ 0 := by
    by_contra h_freq
    rw [Filter.not_eventually] at h_freq
    simp only [not_or, not_ne_iff] at h_freq
    obtain ⟨φ, hφ_mono, hφ⟩ := Filter.extraction_of_frequently_atTop h_freq
    have hvan_span : LocalLowerLipVanishesOn e α Φ (F : Set V) f_sum := by
      rw [localLowerLipVanishesOn_iff]
      refine ⟨v₀ ∘ φ, w₀ ∘ φ, fun i ↦ ?_, fun i ↦ hrel₀ (φ i),
        hv₀_lim.comp hφ_mono.tendsto_atTop, hw₀_lim.comp hφ_mono.tendsto_atTop,
        hrat₀_lim.comp hφ_mono.tendsto_atTop⟩
      refine ⟨?_, ?_⟩
      · change v₀ (φ i) ∈ (F : Set V)
        rw [sub_eq_zero.mp (hφ i).1]; exact F.starProjection_apply_mem _
      · change w₀ (φ i) ∈ (F : Set V)
        rw [sub_eq_zero.mp (hφ i).2]; exact F.starProjection_apply_mem _
    exact not_separatesOrbits_of_localLowerLipVanishesOn_span e α Φ hp.le f hf_ne hf_ortho
      h_nest_delta hvan_span hsep
  obtain ⟨I₀, hI₀⟩ := eventually_atTop.mp hv₀_ev
  let v₁ : ℕ → V := fun i ↦ v₀ (i + I₀)
  let w₁ : ℕ → V := fun i ↦ w₀ (i + I₀)
  have hshift : Tendsto (fun i : ℕ ↦ i + I₀) atTop atTop := tendsto_add_atTop_nat I₀
  have hv₁_lim : Tendsto v₁ atTop (𝓝 f_sum) := hv₀_lim.comp hshift
  have hw₁_lim : Tendsto w₁ atTop (𝓝 f_sum) := hw₀_lim.comp hshift
  have hrel₁ : ∀ i, ¬ MulAction.orbitRel G V (v₁ i) (w₁ i) := fun i ↦ hrel₀ (i + I₀)
  have hrat₁_lim : Tendsto (fun i ↦
      ‖sortEmbedding e α Φ (v₁ i) - sortEmbedding e α Φ (w₁ i)‖ /
        MulAction.orbitDist G (Quotient.mk (MulAction.orbitRel G V) (v₁ i))
          (Quotient.mk (MulAction.orbitRel G V) (w₁ i))) atTop (𝓝 0) :=
    hrat₀_lim.comp hshift
  let v : ℕ → V := fun i ↦ if ‖v₁ i - P (v₁ i)‖ ≤ ‖w₁ i - P (w₁ i)‖ then v₁ i else w₁ i
  let w : ℕ → V := fun i ↦ if ‖v₁ i - P (v₁ i)‖ ≤ ‖w₁ i - P (w₁ i)‖ then w₁ i else v₁ i
  let vorth : ℕ → V := fun i ↦ v i - P (v i)
  let worth : ℕ → V := fun i ↦ w i - P (w i)
  have hvorth_mem : ∀ i, vorth i ∈ Fᗮ := fun i ↦ F.sub_starProjection_mem_orthogonal (v i)
  have hworth_mem : ∀ i, worth i ∈ Fᗮ := fun i ↦ F.sub_starProjection_mem_orthogonal (w i)
  have hvorth_le : ∀ i, ‖vorth i‖ ≤ ‖worth i‖ := fun i ↦ by
    dsimp only [vorth, worth, v, w]; split_ifs with h <;> [exact h; exact le_of_not_ge h]
  have hworth_ne : ∀ i, worth i ≠ 0 := fun i hw0 ↦ by
    have hv0 : vorth i = 0 := norm_eq_zero.mp (le_antisymm
      ((hvorth_le i).trans (by rw [hw0, norm_zero])) (norm_nonneg _))
    have hne := hI₀ (i + I₀) (Nat.le_add_left _ _)
    dsimp only [vorth, worth, v, w, v₁, w₁] at hv0 hw0
    split_ifs at hv0 hw0 <;> exact hne.elim (fun h ↦ h (by assumption)) (fun h ↦ h (by assumption))
  have hv_lim : Tendsto v atTop (𝓝 f_sum) := tendsto_if_atTop hv₁_lim hw₁_lim
  have hw_lim : Tendsto w atTop (𝓝 f_sum) := tendsto_if_atTop hw₁_lim hv₁_lim
  have hrel : ∀ i, ¬ MulAction.orbitRel G V (v i) (w i) := fun i hrel ↦ by
    dsimp only [v, w] at hrel; split_ifs at hrel
    · exact hrel₁ i hrel
    · exact hrel₁ i ((MulAction.orbitRel G V).symm hrel)
  have hrat_lim : Tendsto (fun i ↦
      ‖sortEmbedding e α Φ (v i) - sortEmbedding e α Φ (w i)‖ /
        MulAction.orbitDist G (Quotient.mk (MulAction.orbitRel G V) (v i))
          (Quotient.mk (MulAction.orbitRel G V) (w i))) atTop (𝓝 0) := by
    have hrat_eq : (fun i ↦
        ‖sortEmbedding e α Φ (v i) - sortEmbedding e α Φ (w i)‖ /
          MulAction.orbitDist G (Quotient.mk (MulAction.orbitRel G V) (v i))
            (Quotient.mk (MulAction.orbitRel G V) (w i))) =
        (fun i ↦
          ‖sortEmbedding e α Φ (v₁ i) - sortEmbedding e α Φ (w₁ i)‖ /
            MulAction.orbitDist G (Quotient.mk (MulAction.orbitRel G V) (v₁ i))
              (Quotient.mk (MulAction.orbitRel G V) (w₁ i))) := by
      ext i; dsimp only [v, w]; split_ifs
      · rfl
      · rw [norm_sub_rev, MulAction.orbitDist_comm]
    rw [hrat_eq]; exact hrat₁_lim
  let c : ℕ → Fin p → ℝ := fun i j ↦ ⟪P (v i), f j⟫_ℝ / ‖f j‖ ^ 2
  let d : ℕ → Fin p → ℝ := fun i j ↦ ⟪P (w i), f j⟫_ℝ / ‖f j‖ ^ 2
  have hPv : ∀ i, P (v i) = ∑ j : Fin p, c i j • f j := fun i ↦
    span_orthogonal_repr hf_ne hf_ortho (F.starProjection_apply_mem (v i))
  have hPw : ∀ i, P (w i) = ∑ j : Fin p, d i j • f j := fun i ↦
    span_orthogonal_repr hf_ne hf_ortho (F.starProjection_apply_mem (w i))
  let u : ℕ → V := fun i ↦ w i - v i + vorth i
  have hu_eq : ∀ i, u i = (∑ j : Fin p, (d i j - c i j) • f j) + worth i := fun i ↦ by
    have hv_dec : v i = P (v i) + vorth i := by dsimp [vorth]; abel
    have hw_dec : w i = P (w i) + worth i := by dsimp [worth]; abel
    calc u i = w i - v i + vorth i := rfl
      _ = (P (w i) + worth i) - (P (v i) + vorth i) + vorth i := by rw [← hv_dec, ← hw_dec]
      _ = (P (w i) - P (v i)) + worth i := by abel
      _ = (∑ j : Fin p, (d i j - c i j) • f j) + worth i := by
          rw [hPw i, hPv i, ← Finset.sum_sub_distrib]
          exact congrArg (· + worth i) (Finset.sum_congr rfl fun j _ ↦ (sub_smul _ _ _).symm)
  have hworth_le_u : ∀ i, ‖worth i‖ ≤ ‖u i‖ := fun i ↦ by
    have horth : ⟪∑ j : Fin p, (d i j - c i j) • f j, worth i⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal F _).mp (hworth_mem i) _
        (Submodule.sum_mem F fun j _ ↦ F.smul_mem _ (Submodule.subset_span ⟨j, rfl⟩))
    have hsq : ‖worth i‖ ^ 2 ≤ ‖u i‖ ^ 2 := by
      rw [hu_eq i, norm_add_sq_real, horth, mul_zero, add_zero]
      linarith [sq_nonneg ‖∑ j : Fin p, (d i j - c i j) • f j‖]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hsq
  have hu_pos : ∀ i, 0 < ‖u i‖ := fun i ↦
    lt_of_lt_of_le (norm_pos_iff.mpr (hworth_ne i)) (hworth_le_u i)
  have hPf : P f_sum = f_sum := F.starProjection_eq_self_iff.mpr hf_sum_mem
  have hvorth_lim : Tendsto vorth atTop (𝓝 0) := by
    simpa only [vorth, hPf, sub_self, Function.comp_def] using
      hv_lim.sub (P.continuous.tendsto f_sum |>.comp hv_lim)
  have hu_lim : Tendsto u atTop (𝓝 0) := by
    simpa only [u, sub_self, zero_add] using (hw_lim.sub hv_lim).add hvorth_lim
  have hR_delta : ∀ ℓ : Fin N, ∃ R : ℝ, 0 < R ∧
      ((√2 * ‖coorbit e (Φ ℓ)‖ * R : ℝ) : WithTop ℝ) <
        hyperplaneDist (coorbit e (Φ ℓ) f_sum).ofLp := fun ℓ ↦ by
    obtain ⟨R, hR_pos, hR⟩ := exists_pos_mul_lt_hyperplaneDist
      (√2 * ‖coorbit e (Φ ℓ)‖) (mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg _))
      (coorbit e (Φ ℓ) f_sum).ofLp
    exact ⟨R / 2, half_pos hR_pos, by
      simpa only [mul_comm (R / 2) _] using hR (R / 2) ⟨half_pos hR_pos, half_lt_self hR_pos⟩⟩
  choose R_delta hR_delta_pos hR_delta_lt using hR_delta
  obtain ⟨R_stab, hR_stab_pos, hR_stab_lt⟩ := exists_pos_four_mul_lt_stabiliserGap (G := G) f_sum
  obtain ⟨R, hR_pos, hR_le_delta, hR_le_stab⟩ :=
    exists_pos_le_fin R_delta hR_delta_pos R_stab hR_stab_pos
  have hR_delta_bound : ∀ ℓ : Fin N,
      ((√2 * ‖coorbit e (Φ ℓ)‖ * R : ℝ) : WithTop ℝ) <
        hyperplaneDist (coorbit e (Φ ℓ) f_sum).ofLp := fun ℓ ↦
    lt_of_le_of_lt (WithTop.coe_le_coe.mpr (mul_le_mul_of_nonneg_left (hR_le_delta ℓ)
      (mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg _)))) (hR_delta_lt ℓ)
  have hR_stab_bound : ((4 * R : ℝ) : WithTop ℝ) < stabiliserGap G f_sum :=
    lt_of_le_of_lt (WithTop.coe_le_coe.mpr (by linarith)) hR_stab_lt
  let t : ℕ → ℝ := fun i ↦ R / ‖u i‖
  have ht_pos : ∀ i, 0 < t i := fun i ↦ div_pos hR_pos (hu_pos i)
  have htu_norm : ∀ i, ‖t i • u i‖ = R := fun i ↦ by
    simp only [t, norm_smul, Real.norm_eq_abs, abs_of_pos (ht_pos i)]
    exact div_mul_cancel₀ R (hu_pos i).ne'
  have htvorth_norm : ∀ i, ‖t i • vorth i‖ ≤ R := fun i ↦ calc
    ‖t i • vorth i‖ = t i * ‖vorth i‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (ht_pos i)]
    _ ≤ t i * ‖worth i‖ := mul_le_mul_of_nonneg_left (hvorth_le i) (ht_pos i).le
    _ ≤ t i * ‖u i‖ := mul_le_mul_of_nonneg_left (hworth_le_u i) (ht_pos i).le
    _ = R := div_mul_cancel₀ R (hu_pos i).ne'
  have ht_gt_one_ev : ∀ᶠ i in atTop, 1 < t i := by
    have hnorm_u_lim : Tendsto (fun i ↦ ‖u i‖) atTop (𝓝 0) := by
      simpa only [norm_zero, Function.comp_def] using
        continuous_norm.continuousAt.tendsto.comp hu_lim
    exact ((tendsto_order.1 hnorm_u_lim).2 R hR_pos).mono fun i hi ↦ (one_lt_div (hu_pos i)).mpr hi
  have hclaim23_ev : ∀ᶠ i in atTop, ∀ ℓ : Fin N,
      sortingPerms (coorbit e (Φ ℓ) (v i)).ofLp =
        sortingPerms (coorbit e (Φ ℓ) (f_sum + vorth i)).ofLp ∧
      sortingPerms (coorbit e (Φ ℓ) (f_sum + vorth i)).ofLp ⊆
        sortingPerms (coorbit e (Φ ℓ) f_sum).ofLp ∧
      sortingPerms (coorbit e (Φ ℓ) f_sum).ofLp =
        sortingPerms (coorbit e (Φ ℓ) (P (v i))).ofLp ∧
      sortingPerms (coorbit e (Φ ℓ) (w i)).ofLp =
        sortingPerms (coorbit e (Φ ℓ) (f_sum + u i)).ofLp ∧
      sortingPerms (coorbit e (Φ ℓ) (f_sum + u i)).ofLp ⊆
        sortingPerms (coorbit e (Φ ℓ) f_sum).ofLp := by
    rw [eventually_all]
    intro ℓ
    let x : Fin p → Fin M → ℝ := fun j ↦ (coorbit e (Φ ℓ) (f j)).ofLp
    have hx_sum : ∑ j : Fin p, x j = (coorbit e (Φ ℓ) f_sum).ofLp :=
      (coorbit_ofLp_sum e (Φ ℓ) Finset.univ f).symm
    have hP_diff_lim : Tendsto (fun i ↦ P (v i) - f_sum) atTop (𝓝 0) := by
      simpa only [hPf, sub_self, Function.comp_def] using
        (P.continuous.tendsto f_sum |>.comp hv_lim).sub_const f_sum
    have h1 := eventually_minMaxDiff_coorbit_lt_half e (Φ ℓ) (∑ j : Fin p, x j) hP_diff_lim
    have h2 := eventually_minMaxDiff_coorbit_lt_half e (Φ ℓ) (∑ j : Fin p, x j) hvorth_lim
    have h3 := eventually_minMaxDiff_coorbit_lt_half e (Φ ℓ) (∑ j : Fin p, x j) hu_lim
    refine (h1.and (h2.and h3)).mono fun i ⟨hPv_lt, hvorth_lt, hu_lt⟩ ↦ ?_
    have hPv_err : ∑ j : Fin p, (c i j - 1) • x j = (coorbit e (Φ ℓ) (P (v i) - f_sum)).ofLp := by
      have hdiff : P (v i) - f_sum = ∑ j : Fin p, (c i j - 1) • f j := by
        rw [hPv i]
        dsimp only [f_sum]
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [sub_smul, one_smul]
      rw [hdiff, coorbit_ofLp_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ext k; simp [x]
    have hPv_sum : ∑ j : Fin p, c i j • x j = (coorbit e (Φ ℓ) (P (v i))).ofLp := by
      rw [hPv i, coorbit_ofLp_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ext k; simp [x]
    have hv_sum : ∑ j : Fin p, c i j • x j + (coorbit e (Φ ℓ) (vorth i)).ofLp =
        (coorbit e (Φ ℓ) (v i)).ofLp := by rw [hPv_sum]; ext k; simp [vorth]
    have hw_sum : ∑ j : Fin p, c i j • x j + (coorbit e (Φ ℓ) (u i)).ofLp =
        (coorbit e (Φ ℓ) (w i)).ofLp := by rw [hPv_sum]; ext k; simp [u, vorth]
    have hfv_sum : ∑ j : Fin p, x j + (coorbit e (Φ ℓ) (vorth i)).ofLp =
        (coorbit e (Φ ℓ) (f_sum + vorth i)).ofLp := by rw [hx_sum]; ext k; simp
    have hfu_sum : ∑ j : Fin p, x j + (coorbit e (Φ ℓ) (u i)).ofLp =
        (coorbit e (Φ ℓ) (f_sum + u i)).ofLp := by rw [hx_sum]; ext k; simp
    rw [← hPv_err] at hPv_lt
    have hv_eq := sortingPerms_linearCombo_add_eq' (h_nest_delta ℓ) hPv_lt hvorth_lt.le
    have hw_eq := sortingPerms_linearCombo_add_eq' (h_nest_delta ℓ) hPv_lt hu_lt.le
    have hPv_eq := sortingPerms_linearCombo_eq ⟨by norm_num, by norm_num⟩ (h_nest_delta ℓ) hPv_lt.le
    have hv_sub := sortingPerms_add_subset (coe_lt_hyperplaneDist_of_lt_half hvorth_lt)
    have hw_sub := sortingPerms_add_subset (coe_lt_hyperplaneDist_of_lt_half hu_lt)
    rw [hfv_sum, hv_sum] at hv_eq; rw [hfu_sum, hw_sum] at hw_eq; rw [hx_sum, hPv_sum] at hPv_eq
    rw [hfv_sum, hx_sum] at hv_sub; rw [hfu_sum, hx_sum] at hw_sub
    exact ⟨hv_eq.symm, hv_sub, hPv_eq, hw_eq.symm, hw_sub⟩
  let v' : ℕ → V := fun i ↦ f_sum + t i • vorth i
  let w' : ℕ → V := fun i ↦ f_sum + t i • u i
  have hclaim1_ev : ∀ᶠ i in atTop,
      ¬ MulAction.orbitRel G V (v' i) (w' i) ∧
      ‖sortEmbedding e α Φ (v' i) - sortEmbedding e α Φ (w' i)‖ /
        MulAction.orbitDist G (Quotient.mk (MulAction.orbitRel G V) (v' i))
          (Quotient.mk (MulAction.orbitRel G V) (w' i)) ≤
        ‖sortEmbedding e α Φ (v i) - sortEmbedding e α Φ (w i)‖ /
          MulAction.orbitDist G (Quotient.mk (MulAction.orbitRel G V) (v i))
            (Quotient.mk (MulAction.orbitRel G V) (w i)) := by
    refine (ht_gt_one_ev.and hclaim23_ev).mono fun i ⟨ht1, hc23⟩ ↦ ?_
    obtain ⟨g, hg⟩ := exists_norm_sub_smul_eq_orbitDist (G := G) (v' i) (w' i)
    have hg_stab : g ∈ groupStabiliser G f_sum := by
      by_contra hg_not
      have hgap : ((4 * R : ℝ) : WithTop ℝ) < ((‖f_sum - g • f_sum‖ : ℝ) : WithTop ℝ) :=
        lt_of_lt_of_le hR_stab_bound (stabiliserGap_le_norm_sub hg_not)
      rw [WithTop.coe_lt_coe] at hgap
      have hrew : v' i - g • w' i = (f_sum - g • f_sum) + (t i • vorth i - g • (t i • u i)) := by
        dsimp only [v', w']; rw [smul_add]; abel
      have hnorm_tail : ‖t i • vorth i - g • (t i • u i)‖ ≤ 2 * R := by
        calc ‖t i • vorth i - g • (t i • u i)‖
            ≤ ‖t i • vorth i‖ + ‖g • (t i • u i)‖ := norm_sub_le _ _
          _ = ‖t i • vorth i‖ + ‖t i • u i‖ := by rw [norm_smul_of_isIsometricSMul]
          _ ≤ R + R := add_le_add (htvorth_norm i) (htu_norm i).le
          _ = 2 * R := by ring
      have hge : 2 * R < ‖v' i - g • w' i‖ := by
        have htri := norm_sub_norm_le (f_sum - g • f_sum) (-(t i • vorth i - g • (t i • u i)))
        rw [norm_neg, sub_neg_eq_add, ← hrew] at htri; linarith
      have hle : MulAction.orbitDist G (Quotient.mk (MulAction.orbitRel G V) (v' i))
          (Quotient.mk (MulAction.orbitRel G V) (w' i)) ≤ 2 * R := by
        calc MulAction.orbitDist G (Quotient.mk (MulAction.orbitRel G V) (v' i))
              (Quotient.mk (MulAction.orbitRel G V) (w' i))
            ≤ ‖v' i - w' i‖ := orbitDist_le_norm_sub _ _
          _ = ‖t i • vorth i - t i • u i‖ := by dsimp only [v', w']; abel_nf
          _ ≤ ‖t i • vorth i‖ + ‖t i • u i‖ := norm_sub_le _ _
          _ ≤ R + R := add_le_add (htvorth_norm i) (htu_norm i).le
          _ = 2 * R := by ring
      linarith
    have hg_f : g • f_sum = f_sum := MulAction.mem_stabilizer_iff.mp hg_stab
    have hg_fj : ∀ j : Fin p, g • f j = f j :=
      smul_eq_self_of_mem_groupStabiliser_sum h_nest_stab hg_stab
    have hg_Pv : g • P (v i) = P (v i) := by
      rw [hPv i, smul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_comm, hg_fj j]
    have hg_Pw : g • P (w i) = P (w i) := by
      rw [hPw i, smul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_comm, hg_fj j]
    have hdenom_eq : v' i - g • w' i = t i • (v i - g • w i) := by
      have hv_dec : v i = P (v i) + vorth i := by dsimp [vorth]; abel
      have hw_dec : w i = P (w i) + worth i := by dsimp [worth]; abel
      have hu_dec : u i = P (w i) - P (v i) + worth i := by
        conv_lhs => rw [show u i = w i - v i + vorth i from rfl, hv_dec, hw_dec]
        abel
      have hgu : g • u i = P (w i) - P (v i) + g • worth i := by
        rw [hu_dec, smul_add, smul_sub, hg_Pw, hg_Pv]
      calc v' i - g • w' i = f_sum + t i • vorth i - (g • f_sum + g • (t i • u i)) := by
            dsimp only [v', w']; rw [smul_add]
        _ = t i • vorth i - t i • (g • u i) := by rw [hg_f, smul_comm g (t i) (u i)]; abel
        _ = t i • (vorth i - (P (w i) - P (v i) + g • worth i)) := by rw [hgu, ← smul_sub]
        _ = t i • ((P (v i) + vorth i) - (g • P (w i) + g • worth i)) := by
            rw [hg_Pw]; congr 1; abel
        _ = t i • (v i - g • w i) := by rw [← hv_dec, ← smul_add, ← hw_dec]
    have hdenom_ge : t i * MulAction.orbitDist G (Quotient.mk (MulAction.orbitRel G V) (v i))
        (Quotient.mk (MulAction.orbitRel G V) (w i)) ≤
        MulAction.orbitDist G (Quotient.mk (MulAction.orbitRel G V) (v' i))
          (Quotient.mk (MulAction.orbitRel G V) (w' i)) := by
      rw [← hg, hdenom_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (ht_pos i)]
      exact mul_le_mul_of_nonneg_left (orbitDist_le_norm_sub_smul g (v i) (w i)) (ht_pos i).le
    have hd_pos : 0 < MulAction.orbitDist G (Quotient.mk (MulAction.orbitRel G V) (v i))
        (Quotient.mk (MulAction.orbitRel G V) (w i)) :=
      lt_of_le_of_ne (MulAction.orbitDist_nonneg _ _)
        (fun h0 ↦ hrel i (orbitDist_eq_zero_iff.mp h0.symm))
    have hd'_pos : 0 < MulAction.orbitDist G (Quotient.mk (MulAction.orbitRel G V) (v' i))
        (Quotient.mk (MulAction.orbitRel G V) (w' i)) :=
      lt_of_lt_of_le (mul_pos (ht_pos i) hd_pos) hdenom_ge
    have hnum_eq := induction_step_sortedCoorbits_eq e Φ ht1 (by dsimp [vorth]; abel)
      (by dsimp [u, vorth]; abel) rfl rfl (htvorth_norm i) (htu_norm i) hR_delta_bound hc23
    have hnum_norm : ‖sortEmbedding e α Φ (v' i) - sortEmbedding e α Φ (w' i)‖ =
        t i * ‖sortEmbedding e α Φ (v i) - sortEmbedding e α Φ (w i)‖ := by
      have hvec : sortEmbedding e α Φ (v' i) - sortEmbedding e α Φ (w' i) =
          t i • (sortEmbedding e α Φ (v i) - sortEmbedding e α Φ (w i)) := by
        rw [sortEmbedding_def, sortEmbedding_def, sortEmbedding_def, sortEmbedding_def,
          ← map_sub, ← map_sub, hnum_eq, map_smul]
      rw [hvec, norm_smul, Real.norm_eq_abs, abs_of_pos (ht_pos i)]
    refine ⟨fun h ↦ hd'_pos.ne' (orbitDist_eq_zero_iff.mpr h), ?_⟩
    rw [hnum_norm]
    calc t i * ‖sortEmbedding e α Φ (v i) - sortEmbedding e α Φ (w i)‖ /
          MulAction.orbitDist G (Quotient.mk (MulAction.orbitRel G V) (v' i))
            (Quotient.mk (MulAction.orbitRel G V) (w' i))
        ≤ (t i * ‖sortEmbedding e α Φ (v i) - sortEmbedding e α Φ (w i)‖) /
            (t i * MulAction.orbitDist G (Quotient.mk (MulAction.orbitRel G V) (v i))
              (Quotient.mk (MulAction.orbitRel G V) (w i))) :=
          div_le_div_of_nonneg_left (mul_nonneg (ht_pos i).le (norm_nonneg _))
            (mul_pos (ht_pos i) hd_pos) hdenom_ge
      _ = ‖sortEmbedding e α Φ (v i) - sortEmbedding e α Φ (w i)‖ /
            MulAction.orbitDist G (Quotient.mk (MulAction.orbitRel G V) (v i))
              (Quotient.mk (MulAction.orbitRel G V) (w i)) :=
          mul_div_mul_left _ _ (ht_pos i).ne'
  obtain ⟨I₁, hI₁⟩ := eventually_atTop.mp hclaim1_ev
  let shift₁ : ℕ → ℕ := fun i ↦ i + I₁
  obtain ⟨u_lim, _, φ₁, hφ₁_mono, hφ₁_lim⟩ := (isCompact_closedBall (0 : V) R).tendsto_subseq
    (fun i ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using (htu_norm (shift₁ i)).le)
  obtain ⟨f_next, _, φ₂, hφ₂_mono, hφ₂_lim⟩ := (isCompact_closedBall (0 : V) R).tendsto_subseq
    (fun i ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using
      htvorth_norm (shift₁ (φ₁ i)))
  let φ : ℕ → ℕ := fun n ↦ shift₁ (φ₁ (φ₂ n))
  have hφ_ge : ∀ n, I₁ ≤ φ n := fun n ↦ Nat.le_add_left _ _
  have hφ_mono : StrictMono φ := fun a b hab ↦
    Nat.add_lt_add_right (hφ₁_mono (hφ₂_mono hab)) I₁
  have htu_lim : Tendsto (fun n ↦ t (φ n) • u (φ n)) atTop (𝓝 u_lim) :=
    hφ₁_lim.comp hφ₂_mono.tendsto_atTop
  have hu_lim_norm : ‖u_lim‖ = R := norm_eq_of_tendsto_const_norm htu_lim (fun n ↦ htu_norm (φ n))
  have hf_next_orth : f_next ∈ Fᗮ := (Submodule.isClosed_orthogonal F).mem_of_tendsto hφ₂_lim
    (Eventually.of_forall fun n ↦ Fᗮ.smul_mem _ (hvorth_mem (φ n)))
  have hf_next_norm_le : ‖f_next‖ ≤ R :=
    le_of_tendsto (continuous_norm.continuousAt.tendsto.comp hφ₂_lim)
      (Eventually.of_forall fun n ↦ htvorth_norm (φ n))
  let v'' : ℕ → V := fun n ↦ v' (φ n)
  let w'' : ℕ → V := fun n ↦ w' (φ n)
  have hdist'' : ∀ n, MulAction.orbitDist G (Quotient.mk (MulAction.orbitRel G V) (v'' n))
      (Quotient.mk (MulAction.orbitRel G V) (w'' n)) ≤ 2 * R := fun n ↦ calc
    MulAction.orbitDist G (Quotient.mk (MulAction.orbitRel G V) (v'' n))
        (Quotient.mk (MulAction.orbitRel G V) (w'' n))
      ≤ ‖v'' n - w'' n‖ := orbitDist_le_norm_sub _ _
    _ = ‖t (φ n) • vorth (φ n) - t (φ n) • u (φ n)‖ := by dsimp [v'', w'', v', w']; abel_nf
    _ ≤ ‖t (φ n) • vorth (φ n)‖ + ‖t (φ n) • u (φ n)‖ := norm_sub_le _ _
    _ ≤ R + R := add_le_add (htvorth_norm (φ n)) (htu_norm (φ n)).le
    _ = 2 * R := by ring
  have hrat''_lim : Tendsto (fun n ↦
      ‖sortEmbedding e α Φ (v'' n) - sortEmbedding e α Φ (w'' n)‖ /
        MulAction.orbitDist G (Quotient.mk (MulAction.orbitRel G V) (v'' n))
          (Quotient.mk (MulAction.orbitRel G V) (w'' n))) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ div_nonneg (norm_nonneg _) (MulAction.orbitDist_nonneg _ _))
      (fun n ↦ (hI₁ (φ n) (hφ_ge n)).2) (hrat_lim.comp hφ_mono.tendsto_atTop)
  have hγ''_eq : sortEmbedding e α Φ (f_sum + f_next) = sortEmbedding e α Φ (f_sum + u_lim) :=
    sortEmbedding_eq_of_tendsto_ratio_zero e α Φ (fun n ↦ (hI₁ (φ n) (hφ_ge n)).1) hdist''
      (tendsto_const_nhds.add hφ₂_lim) (tendsto_const_nhds.add htu_lim) hrat''_lim
  obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.mp ((MulAction.orbitRel G V).symm (hsep _ _ hγ''_eq))
  dsimp only at hg
  have hg_stab : g ∈ groupStabiliser G f_sum := by
    by_contra hg_not
    have hgap : ((4 * R : ℝ) : WithTop ℝ) < ((‖f_sum - g • f_sum‖ : ℝ) : WithTop ℝ) :=
      lt_of_lt_of_le hR_stab_bound (stabiliserGap_le_norm_sub hg_not)
    rw [WithTop.coe_lt_coe] at hgap
    have hrew : g • (f_sum + f_next) - (f_sum + u_lim) =
        (g • f_sum - f_sum) + (g • f_next - u_lim) := by rw [smul_add]; abel
    have htail : ‖g • f_next - u_lim‖ ≤ 2 * R := calc
      ‖g • f_next - u_lim‖ ≤ ‖g • f_next‖ + ‖u_lim‖ := norm_sub_le _ _
      _ = ‖f_next‖ + ‖u_lim‖ := by rw [norm_smul_of_isIsometricSMul]
      _ ≤ R + R := add_le_add hf_next_norm_le hu_lim_norm.le
      _ = 2 * R := by ring
    have htri := norm_sub_norm_le (g • f_sum - f_sum) (-(g • f_next - u_lim))
    rw [norm_neg, sub_neg_eq_add, ← hrew, sub_eq_zero.mpr hg, norm_zero, norm_sub_rev] at htri
    linarith
  have hg_f : g • f_sum = f_sum := MulAction.mem_stabilizer_iff.mp hg_stab
  have hg_fn : g • f_next = u_lim := by
    have h := hg; rw [smul_add, hg_f] at h; exact add_left_cancel h
  have hf_next_norm : ‖f_next‖ = R := by
    rw [← norm_smul_of_isIsometricSMul g f_next, hg_fn, hu_lim_norm]
  refine ⟨f_next, hf_next_orth, norm_ne_zero_iff.mp (by rw [hf_next_norm]; exact hR_pos.ne'),
    ?_, ?_, ?_⟩
  · rw [localLowerLipVanishesAt_iff]
    refine ⟨v'', fun n ↦ g⁻¹ • w'' n, fun n ↦ ?_, tendsto_const_nhds.add hφ₂_lim, ?_, ?_⟩
    · rw [orbitRel_smul_right_iff]; exact (hI₁ (φ n) (hφ_ge n)).1
    · have hlim_inv : g⁻¹ • (f_sum + u_lim) = f_sum + f_next := by rw [← hg, inv_smul_smul]
      simpa only [hlim_inv, w'', w', Function.comp_def] using
        ((isometry_smul V g⁻¹).continuous.tendsto (f_sum + u_lim)).comp
          (tendsto_const_nhds.add htu_lim)
    · simpa only [sortEmbedding_smul, Quotient.sound (MulAction.orbitRel_apply.mpr ⟨g⁻¹, rfl⟩)]
        using hrat''_lim
  · intro ℓ
    refine lt_of_le_of_lt (WithTop.coe_le_coe.mpr ?_) (hR_delta_bound ℓ)
    calc minMaxDiff (coorbit e (Φ ℓ) f_next).ofLp
        ≤ √2 * ‖coorbit e (Φ ℓ) f_next‖ := minMaxDiff_le_sqrt_two_mul_norm _
      _ ≤ √2 * (‖coorbit e (Φ ℓ)‖ * ‖f_next‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (Real.sqrt_nonneg 2)
      _ = √2 * ‖coorbit e (Φ ℓ)‖ * R := by rw [hf_next_norm]; ring
  · rw [hf_next_norm]; exact coe_lt_half_stabiliserGap_of_four_mul hR_pos hR_stab_bound

end InductionStep

/-! ### Main Theorem and Concrete Witness -/

section MainTheorem

variable {G V : Type*} {M N D : ℕ}

private lemma sum_Iio_snoc_last {V : Type*} [AddCommMonoid V] {p : ℕ}
    (f : Fin p → V) (x : V) :
    ∑ j ∈ Finset.Iio (Fin.last p), Fin.snoc (α := fun _ ↦ V) f x j = ∑ j : Fin p, f j := by
  have hbi : ∑ j ∈ Finset.Iio (Fin.last p), Fin.snoc (α := fun _ ↦ V) f x j =
      ∑ j : Fin p, Fin.snoc (α := fun _ ↦ V) f x (Fin.castSucc j) := by
    refine Finset.sum_bij (fun j hj ↦ ⟨j.val, Fin.val_lt_last (Finset.mem_Iio.mp hj).ne⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun j _ ↦ ⟨Fin.castSucc j, Finset.mem_Iio.mpr (Fin.castSucc_lt_last j), rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hbi]; exact Finset.sum_congr rfl fun j _ ↦ Fin.snoc_castSucc (α := fun _ ↦ V) x f j

private lemma sum_Iio_snoc_castSucc {V : Type*} [AddCommMonoid V] {p : ℕ}
    (f : Fin p → V) (x : V) (k : Fin p) :
    ∑ j ∈ Finset.Iio (Fin.castSucc k), Fin.snoc (α := fun _ ↦ V) f x j =
      ∑ j ∈ Finset.Iio k, f j := by
  have hbi : ∑ j ∈ Finset.Iio (Fin.castSucc k), Fin.snoc (α := fun _ ↦ V) f x j =
      ∑ j ∈ Finset.Iio k, Fin.snoc (α := fun _ ↦ V) f x (Fin.castSucc j) := by
    refine Finset.sum_bij
      (fun j hj ↦ ⟨j.val, lt_trans (Fin.lt_def.mp (Finset.mem_Iio.mp hj)) k.isLt⟩)
      (fun j hj ↦ Finset.mem_Iio.mpr (Fin.lt_def.mpr
        (Fin.lt_def.mp (Finset.mem_Iio.mp hj) : (j : ℕ) < k)))
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun j hj ↦ ⟨Fin.castSucc j, Finset.mem_Iio.mpr (Fin.castSucc_lt_castSucc_iff.mpr
        (Finset.mem_Iio.mp hj)), rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hbi]; exact Finset.sum_congr rfl fun j _ ↦ Fin.snoc_castSucc (α := fun _ ↦ V) x f j

/-- **Main theorem**: `sortEmbedding e α Φ` separates $G$-orbits if and only if it satisfies the
bi-Lipschitz condition `SatisfiesBiLipschitz G (sortEmbedding e α Φ)`. -/
theorem separatesOrbits_iff_satisfiesBiLipschitz
    [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [DistribMulAction G V] [SMulCommClass ℝ G V] [IsIsometricSMul G V]
    (e : Fin M ≃ G) (α : Matrix (Fin M) (Fin N) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin D))
    (Φ : Fin N → V) :
    SeparatesOrbits G (sortEmbedding e α Φ) ↔ SatisfiesBiLipschitz G (sortEmbedding e α Φ) := by
  classical
  have : Finite G := Finite.of_equiv (Fin M) e
  refine ⟨fun hsep ↦ ?_, fun hbl ↦ hbl.separatesOrbits⟩
  by_contra hnot
  by_cases hd0 : Module.finrank ℝ V = 0
  · have hsub : Subsingleton V := Module.finrank_zero_iff.mp hd0
    apply hnot
    rw [satisfiesBiLipschitz_iff_exists_lower_bound]
    exact ⟨1, zero_lt_one, fun v w ↦ by rw [Subsingleton.elim v w]; simp⟩
  · have hd_pos : 0 < Module.finrank ℝ V := Nat.pos_of_ne_zero hd0
    obtain ⟨z₁, hz₁_norm, hz₁_van⟩ :=
      exists_localLowerLipVanishesAt_of_not_lower_lipschitz e α Φ hsep hnot
    have hz₁_ne : z₁ ≠ 0 := norm_ne_zero_iff.mp (by rw [hz₁_norm]; exact one_ne_zero)
    have hind : ∀ p : ℕ, 0 < p → p ≤ Module.finrank ℝ V →
        ∃ f : Fin p → V, (∀ j, f j ≠ 0) ∧
          (∀ ⦃i j : Fin p⦄, i ≠ j → ⟪f i, f j⟫_ℝ = 0) ∧
          (∀ (ℓ : Fin N) ⦃k : Fin p⦄, 0 < k.val →
            ((minMaxDiff (coorbit e (Φ ℓ) (f k)).ofLp : ℝ) : WithTop ℝ) <
              hyperplaneDist (∑ j ∈ Finset.Iio k, (coorbit e (Φ ℓ) (f j)).ofLp)) ∧
          (∀ ⦃k : Fin p⦄, 0 < k.val →
            ((‖f k‖ : ℝ) : WithTop ℝ) <
              ((1 / 2 : ℝ) : WithTop ℝ) * stabiliserGap G (∑ j ∈ Finset.Iio k, f j)) ∧
          LocalLowerLipVanishesAt e α Φ (∑ j, f j) := by
      intro p
      induction p with
      | zero => intro hp0; exact absurd hp0 (lt_irrefl 0)
      | succ p ih =>
        intro _ hpd
        cases p with
        | zero =>
          refine ⟨fun _ ↦ z₁, fun _ ↦ hz₁_ne,
            fun i j hij ↦ absurd (by rw [Fin.eq_zero i, Fin.eq_zero j]) hij,
            fun _ _ hk ↦ absurd hk (by omega), fun _ hk ↦ absurd hk (by omega), ?_⟩
          rw [Fin.sum_univ_one]; exact hz₁_van
        | succ q =>
          have hqd : q + 1 < Module.finrank ℝ V := hpd
          obtain ⟨f, hf_ne, hf_ortho, h_delta, h_stab, hvan⟩ := ih (Nat.succ_pos q) hqd.le
          obtain ⟨f_next, hf_orth, hf_next_ne, hvan_next, h_delta_next, h_stab_next⟩ :=
            exists_induction_step_vec e α Φ hqd f hf_ne hf_ortho h_delta h_stab hsep hvan
          refine ⟨Fin.snoc (α := fun _ ↦ V) f f_next, ?_, ?_, ?_, ?_, ?_⟩
          · intro j
            refine Fin.lastCases (by simpa only [Fin.snoc_last] using hf_next_ne)
              (fun i ↦ by simpa only [Fin.snoc_castSucc] using hf_ne i) j
          · intro i j hij
            cases i using Fin.lastCases <;> cases j using Fin.lastCases
            · exact absurd rfl hij
            · rw [Fin.snoc_last, Fin.snoc_castSucc, inner_eq_zero_symm]
              exact (Submodule.mem_orthogonal _ _).mp hf_orth _
                (Submodule.subset_span ⟨_, rfl⟩)
            · rw [Fin.snoc_castSucc, Fin.snoc_last]
              exact (Submodule.mem_orthogonal _ _).mp hf_orth _
                (Submodule.subset_span ⟨_, rfl⟩)
            · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
              exact hf_ortho (fun h ↦ hij (congrArg Fin.castSucc h))
          · intro ℓ k hk
            refine Fin.lastCases (fun _ ↦ ?_) (fun k₀ hk' ↦ ?_) k hk
            · rw [Fin.snoc_last, ← coorbit_ofLp_sum, sum_Iio_snoc_last]; exact h_delta_next ℓ
            · rw [Fin.snoc_castSucc, ← coorbit_ofLp_sum, sum_Iio_snoc_castSucc, coorbit_ofLp_sum]
              exact h_delta ℓ hk'
          · intro k hk
            refine Fin.lastCases (fun _ ↦ ?_) (fun k₀ hk' ↦ ?_) k hk
            · rw [Fin.snoc_last, sum_Iio_snoc_last]; exact h_stab_next
            · rw [Fin.snoc_castSucc, sum_Iio_snoc_castSucc]; exact h_stab hk'
          · simpa only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last] using hvan_next
    obtain ⟨f, hf_ne, hf_ortho, h_delta, _, hvan⟩ := hind (Module.finrank ℝ V) hd_pos le_rfl
    have hspan_top : Submodule.span ℝ (Set.range f) = ⊤ :=
      Submodule.eq_top_of_finrank_eq
        (by rw [finrank_span_eq_card (linearIndependent_of_orthogonal hf_ne hf_ortho),
          Fintype.card_fin])
    have hvan_span : LocalLowerLipVanishesOn e α Φ (Submodule.span ℝ (Set.range f) : Set V)
        (∑ j, f j) := by
      rwa [hspan_top, Submodule.top_coe, ← localLowerLipVanishesAt_def]
    exact not_separatesOrbits_of_localLowerLipVanishesOn_span e α Φ le_rfl f hf_ne hf_ortho
      h_delta hvan_span hsep

/-- **Main theorem (quotient metric form)**: `quotientEmbedding e α Φ` is injective on
`MulAction.orbitRel.Quotient G V` if and only if it is `BiLipschitzWith K₁ K₂` for some
`K₁ K₂ : ℝ≥0` with respect to `orbitMetric G V`. -/
theorem injective_quotientEmbedding_iff_biLipschitzWith
    [Group G] [Finite G] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [DistribMulAction G V] [SMulCommClass ℝ G V] [IsIsometricSMul G V]
    (e : Fin M ≃ G) (α : Matrix (Fin M) (Fin N) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin D))
    (Φ : Fin N → V) :
    Function.Injective (quotientEmbedding e α Φ) ↔
      ∃ K₁ K₂ : ℝ≥0,
        @BiLipschitzWith _ _ (orbitMetric G V).toPseudoEMetricSpace _ K₁ K₂
          (quotientEmbedding e α Φ) := by
  rw [← separatesOrbits_sortEmbedding_iff_injective_quotientEmbedding,
    separatesOrbits_iff_satisfiesBiLipschitz,
    satisfiesBiLipschitz_iff_biLipschitzWith_quotientEmbedding]

namespace Witness

/-- Scoped coordinate-permutation `SMul` of `Equiv.Perm (Fin 2)` on
`EuclideanSpace ℝ (Fin 2)`. -/
scoped instance permFin2SMul :
    SMul (Equiv.Perm (Fin 2)) (EuclideanSpace ℝ (Fin 2)) where
  smul σ v := WithLp.toLp 2 fun i ↦ v (σ⁻¹ i)

private lemma permFin2_smul_apply (σ : Equiv.Perm (Fin 2))
    (v : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) : (σ • v) i = v (σ⁻¹ i) := rfl

/-- Scoped coordinate-permutation `DistribMulAction` of `Equiv.Perm (Fin 2)` on
`EuclideanSpace ℝ (Fin 2)`. -/
scoped instance permFin2DistribMulAction :
    DistribMulAction (Equiv.Perm (Fin 2)) (EuclideanSpace ℝ (Fin 2)) where
  one_smul v := by ext i; rw [permFin2_smul_apply]; rfl
  mul_smul σ τ v := by
    ext i; simp only [permFin2_smul_apply, mul_inv_rev, Equiv.Perm.mul_apply]
  smul_zero σ := by ext i; rw [permFin2_smul_apply]; simp
  smul_add σ v w := by ext i; simp only [permFin2_smul_apply, PiLp.add_apply]

scoped instance permFin2SMulCommClass :
    SMulCommClass ℝ (Equiv.Perm (Fin 2)) (EuclideanSpace ℝ (Fin 2)) where
  smul_comm r σ v := by ext i; simp only [permFin2_smul_apply, PiLp.smul_apply, smul_eq_mul]

scoped instance permFin2IsIsometricSMul :
    IsIsometricSMul (Equiv.Perm (Fin 2)) (EuclideanSpace ℝ (Fin 2)) where
  isometry_smul σ := Isometry.of_dist_eq fun v w ↦ by
    refine (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ?_
    rw [EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq]
    simpa only [permFin2_smul_apply] using Equiv.sum_comp σ⁻¹ fun i ↦ dist (v i) (w i) ^ 2

end Witness

open scoped Witness

/-- **Non-degenerate intended-domain witness**: for `G = Equiv.Perm (Fin 2)` acting by coordinate
swaps on `V = EuclideanSpace ℝ (Fin 2)`, with `N = 1, M = 2, D = 2`, window
`Φ = ![EuclideanSpace.single 0 1]`, and `α` extracting column `0`, `sortEmbedding e α Φ` separates
orbits and hence satisfies `SatisfiesBiLipschitz` by `separatesOrbits_iff_satisfiesBiLipschitz`. -/
theorem thm_main_nondegenerate_witness :
    let e : Fin 2 ≃ Equiv.Perm (Fin 2) :=
      { toFun := fun i ↦ if i = 0 then 1 else Equiv.swap 0 1
        invFun := fun σ ↦ if σ 0 = 0 then 0 else 1
        left_inv := fun i ↦ by fin_cases i <;> decide
        right_inv := fun σ ↦ by
          ext i
          have h0 : σ 0 = 0 ∨ σ 0 = 1 := by have := (σ 0).isLt; omega
          have h1 : σ 1 = 0 ∨ σ 1 = 1 := by have := (σ 1).isLt; omega
          fin_cases i
          · rcases h0 with h0 | h0 <;> simp [h0]
          · rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
            · exact absurd (σ.injective (h0.trans h1.symm)) (by decide)
            · simp [h0, h1]
            · simp [h0, h1]
            · exact absurd (σ.injective (h0.trans h1.symm)) (by decide) }
    let α : Matrix (Fin 2) (Fin 1) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      { toFun := fun A ↦ WithLp.toLp 2 fun i ↦ A i 0
        map_add' := fun _ _ ↦ by ext i; rfl
        map_smul' := fun _ _ ↦ by ext i; rfl }
    let Φ : Fin 1 → EuclideanSpace ℝ (Fin 2) := ![EuclideanSpace.single 0 (1 : ℝ)]
    SeparatesOrbits (Equiv.Perm (Fin 2)) (sortEmbedding e α Φ) ∧
      SatisfiesBiLipschitz (Equiv.Perm (Fin 2)) (sortEmbedding e α Φ) := by
  intro e α Φ
  have hcoorbit : ∀ v : EuclideanSpace ℝ (Fin 2), (coorbit e (Φ 0) v).ofLp = v.ofLp := by
    intro v; ext i; fin_cases i
    · change ⟪v, (1 : Equiv.Perm (Fin 2)) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)⟫_ℝ = v 0
      rw [one_smul, EuclideanSpace.inner_single_right]; simp
    · change ⟪v, Equiv.swap (0 : Fin 2) 1 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)⟫_ℝ = v 1
      have hswap : Equiv.swap (0 : Fin 2) 1 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) =
          EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
        ext j; fin_cases j <;> simp [Witness.permFin2_smul_apply, EuclideanSpace.single]
      rw [hswap, EuclideanSpace.inner_single_right]; simp
  have hsep : SeparatesOrbits (Equiv.Perm (Fin 2)) (sortEmbedding e α Φ) := by
    intro v w hvw
    have hsort : TauCeti.decSort v.ofLp = TauCeti.decSort w.ofLp := by
      ext i
      have hi := congr_arg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) hvw
      simpa [sortEmbedding_def, α, sortedCoorbits_apply, hcoorbit] using hi
    obtain ⟨σ, hσ⟩ := sortingPerms_nonempty v.ofLp
    obtain ⟨τ, hτ⟩ := sortingPerms_nonempty w.ofLp
    have hperm : permAct σ v.ofLp = permAct τ w.ofLp :=
      (mem_sortingPerms_iff.mp hσ).trans (hsort.trans (mem_sortingPerms_iff.mp hτ).symm)
    have hact : (σ⁻¹ * τ) • w = v := by
      ext i
      have h' := congr_fun (congrArg (permAct σ⁻¹) hperm.symm) i
      rw [permAct_inv_cancel, ← permAct_mul] at h'
      exact h'
    exact MulAction.orbitRel_apply.mpr ⟨σ⁻¹ * τ, hact⟩
  exact ⟨hsep, (separatesOrbits_iff_satisfiesBiLipschitz e α Φ).mp hsep⟩

end MainTheorem

end Papers.arxiv_2410_05446
