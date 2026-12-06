module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio Cabello, Panos Giannopoulos,
   "Searching in Euclidean Spaces with Predictions", arXiv:2408.04964,
   https://arxiv.org/abs/2408.04964. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_04964.Prelims

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Compactness.Compact

/-!
# Searching in Euclidean Spaces with Predictions — Observations About the Problem Setup

Formalization of Section 3 (`main.tex:437-806`) of Sergio Cabello and Panos Giannopoulos,
"Searching in Euclidean Spaces with Predictions" (`arXiv:2408.04964`).

## Main definitions

* `Papers.arxiv_2408_04964.inferredPrediction`: the triangle-inequality inferred prediction
  `p ↦ inf { |pp'| + λ(p') | p' ∈ X }` (`main.tex:686-688`).

## Main results

* `Papers.arxiv_2408_04964.pathLength_eq_top_of_closedBall_subset_range`: Lemma `lem:bound`
  (`main.tex:481-486`), showing that any continuous curve in `ℝ^2` covering a closed disk
  `B(p, r)` (`r > 0`) has infinite length.
* `Papers.arxiv_2408_04964.exists_open_cPrediction_extension`: Proposition `pro:flexibility`
  (`main.tex:518-528`), showing that after exploring a compact set `X ∌ t` under a continuous
  open `c`-prediction `λ`, every `t'` in a sufficiently small ball `B(t, ε)` admits a continuous
  open `c`-prediction agreeing with `λ` on `X`.
* `Papers.arxiv_2408_04964.lipschitzWith_one_inferredPrediction`,
  `Papers.arxiv_2408_04964.isCPrediction_min_inferredPrediction`, and
  `Papers.arxiv_2408_04964.inferredPrediction_lipschitz_and_cPrediction`: Lemma `lem:Lipschitz`
  (`main.tex:681-694`).
* `Papers.arxiv_2408_04964.exists_searchStrategy_one_competitive`: Proposition (Case `c = 1`)
  (`main.tex:768-771`), constructing a deterministic online search strategy for `1`-predictions
  with competitive ratio `1 + ε` for every `ε > 0`.
-/

public section

namespace Papers.arxiv_2408_04964

open scoped ENNReal unitInterval RealInnerProductSpace
open Set

private theorem norm_euclideanSingle_one {d : ℕ} (k : Fin d) :
    ‖(EuclideanSpace.single k (1 : ℝ) : EuclideanSpace ℝ (Fin d))‖ = 1 := by
  have hsq : ‖(EuclideanSpace.single k (1 : ℝ) : EuclideanSpace ℝ (Fin d))‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [EuclideanSpace.single]
  have hnn : 0 ≤ ‖(EuclideanSpace.single k (1 : ℝ) : EuclideanSpace ℝ (Fin d))‖ := norm_nonneg _
  exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith)

/-! ### Lemma `lem:bound` (`main.tex:481-486`) -/

/-- **Lemma `lem:bound`** (`main.tex:481-486`): for every `r > 0` and `p ∈ ℝ^2`, any continuous
curve whose image covers the closed disk `B(p, r)` has infinite length. -/
theorem pathLength_eq_top_of_closedBall_subset_range
    {p : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : 0 < r)
    (π : C(I, EuclideanSpace ℝ (Fin 2)))
    (hcov : Metric.closedBall p r ⊆ Set.range π) :
    pathLength π = ⊤ := by
  classical
  by_contra hne
  set L : ℝ := (pathLength π).toReal
  have hL_eq : pathLength π = ENNReal.ofReal L := (ENNReal.ofReal_toReal hne).symm
  have hL_nonneg : 0 ≤ L := ENNReal.toReal_nonneg
  let n : ℕ := ⌈4 * L / r⌉₊ + 2
  have hn2 : 2 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by positivity
  let step : ℝ := r / (2 * (n : ℝ))
  have hstep_pos : 0 < step := by positivity
  let g : Fin n × Fin n → EuclideanSpace ℝ (Fin 2) := fun ij =>
    WithLp.toLp 2 (fun k : Fin 2 =>
      p.ofLp k + step * (if k = 0 then (ij.1.val : ℝ) else (ij.2.val : ℝ)))
  have hg_mem : ∀ ij, g ij ∈ Metric.closedBall p r := by
    intro ⟨i, j⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hsq : ‖g (i, j) - p‖ ^ 2 ≤ r ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [g, PiLp.sub_apply, Fin.isValue, ↓reduceIte,
        show (1 : Fin 2) ≠ 0 by decide, add_sub_cancel_left, Real.norm_eq_abs, sq_abs]
      have hi : (i.val : ℝ) ≤ n := Nat.cast_le.mpr i.isLt.le
      have hj : (j.val : ℝ) ≤ n := Nat.cast_le.mpr j.isLt.le
      have h1 : step * (i.val : ℝ) ≤ r / 2 := by
        dsimp [step]
        have : r / (2 * (n : ℝ)) * (i.val : ℝ) ≤ r / (2 * (n : ℝ)) * (n : ℝ) :=
          mul_le_mul_of_nonneg_left hi hstep_pos.le
        have hEq : r / (2 * (n : ℝ)) * (n : ℝ) = r / 2 := by field_simp [hn_pos.ne']
        linarith
      have h2 : step * (j.val : ℝ) ≤ r / 2 := by
        dsimp [step]
        have : r / (2 * (n : ℝ)) * (j.val : ℝ) ≤ r / (2 * (n : ℝ)) * (n : ℝ) :=
          mul_le_mul_of_nonneg_left hj hstep_pos.le
        have hEq : r / (2 * (n : ℝ)) * (n : ℝ) = r / 2 := by field_simp [hn_pos.ne']
        linarith
      have h10 : 0 ≤ step * (i.val : ℝ) := by positivity
      have h20 : 0 ≤ step * (j.val : ℝ) := by positivity
      nlinarith
    exact le_of_sq_le_sq hsq hr.le
  have hsq_ge_one (a b : ℕ) (hne_ab : a ≠ b) : (1 : ℝ) ≤ ((a : ℝ) - (b : ℝ)) ^ 2 := by
    rcases lt_or_gt_of_ne hne_ab with hlt | hgt
    · have h1 : (1 : ℝ) ≤ (b : ℝ) - (a : ℝ) := by
        have : a + 1 ≤ b := hlt
        have hcast : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast this
        linarith
      nlinarith
    · have h1 : (1 : ℝ) ≤ (a : ℝ) - (b : ℝ) := by
        have : b + 1 ≤ a := hgt
        have hcast : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast this
        linarith
      nlinarith
  have hg_sep : ∀ ij₁ ij₂, ij₁ ≠ ij₂ → step ≤ dist (g ij₁) (g ij₂) := by
    intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hneq
    rw [dist_eq_norm]
    have hsq : step ^ 2 ≤ ‖g (i₁, j₁) - g (i₂, j₂)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [g, PiLp.sub_apply, Fin.isValue, ↓reduceIte,
        show (1 : Fin 2) ≠ 0 by decide, Real.norm_eq_abs, sq_abs]
      have hcoord :
          (p.ofLp 0 + step * (i₁.val : ℝ) - (p.ofLp 0 + step * (i₂.val : ℝ))) ^ 2 =
            step ^ 2 * ((i₁.val : ℝ) - (i₂.val : ℝ)) ^ 2 := by ring
      have hcoord1 :
          (p.ofLp 1 + step * (j₁.val : ℝ) - (p.ofLp 1 + step * (j₂.val : ℝ))) ^ 2 =
            step ^ 2 * ((j₁.val : ℝ) - (j₂.val : ℝ)) ^ 2 := by ring
      rw [hcoord, hcoord1]
      by_cases hi : i₁ = i₂
      · have hj : j₁.val ≠ j₂.val := fun h => hneq (Prod.ext hi (Fin.ext h))
        have hsq1 := hsq_ge_one j₁.val j₂.val hj
        nlinarith [sq_nonneg (step * ((i₁.val : ℝ) - (i₂.val : ℝ))), sq_nonneg step]
      · have hi' : i₁.val ≠ i₂.val := fun h => hi (Fin.ext h)
        have hsq1 := hsq_ge_one i₁.val i₂.val hi'
        nlinarith [sq_nonneg (step * ((j₁.val : ℝ) - (j₂.val : ℝ))), sq_nonneg step]
    exact le_of_sq_le_sq hsq (norm_nonneg _)
  have hg_inj : Function.Injective g := fun a b hab => by
    by_contra hne_ab
    have hle := hg_sep a b hne_ab
    rw [hab, dist_self] at hle
    linarith
  have hpre : ∀ ij, ∃ t : I, π t = g ij := fun ij => hcov (hg_mem ij)
  choose t ht using hpre
  have ht_inj : Function.Injective t := fun a b hab =>
    hg_inj (by rw [← ht a, ← ht b, hab])
  let S : Finset I := Finset.univ.image t
  have hScard : S.card = n * n := by
    rw [Finset.card_image_of_injective _ ht_inj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin]
  let e : Fin (n * n) ≃o S := S.orderIsoOfFin hScard
  have hnn_pos : 0 < n * n := Nat.mul_pos (by omega) (by omega)
  let u : ℕ → I := fun k =>
    if hk : k < n * n then (e ⟨k, hk⟩).1 else (e ⟨n * n - 1, by omega⟩).1
  have hu_mono : Monotone u := by
    intro a b hab
    dsimp only [u]
    split_ifs with ha hb hb
    · exact e.monotone (Fin.mk_le_mk.mpr hab)
    · exact e.monotone (Fin.mk_le_mk.mpr (by omega))
    · omega
    · exact le_rfl
  have hstep_edist : ∀ k ∈ Finset.range (n * n - 1),
      ENNReal.ofReal step ≤ edist (π (u (k + 1))) (π (u k)) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hk1 : k < n * n := by omega
    have hk2 : k + 1 < n * n := by omega
    have hu1 : u k = (e ⟨k, hk1⟩).1 := by simp only [u, hk1, ↓reduceDIte]
    have hu2 : u (k + 1) = (e ⟨k + 1, hk2⟩).1 := by simp only [u, hk2, ↓reduceDIte]
    have hlt : (e ⟨k, hk1⟩).1 < (e ⟨k + 1, hk2⟩).1 :=
      e.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
    have hmem1 : u k ∈ S := hu1 ▸ (e ⟨k, hk1⟩).2
    have hmem2 : u (k + 1) ∈ S := hu2 ▸ (e ⟨k + 1, hk2⟩).2
    obtain ⟨ij₁, _, hij₁⟩ := Finset.mem_image.mp hmem1
    obtain ⟨ij₂, _, hij₂⟩ := Finset.mem_image.mp hmem2
    have hij_ne : ij₂ ≠ ij₁ := fun h => by
      have heq : u k = u (k + 1) := by rw [← hij₁, ← hij₂, h]
      rw [hu1, hu2] at heq
      exact hlt.ne heq
    rw [edist_dist, ← hij₁, ← hij₂, ht ij₁, ht ij₂]
    exact ENNReal.ofReal_le_ofReal (hg_sep ij₂ ij₁ hij_ne)
  have hsum_le : ((n * n - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal step ≤ pathLength π := by
    calc ((n * n - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal step
        = ∑ _k ∈ Finset.range (n * n - 1), ENNReal.ofReal step := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.range (n * n - 1), edist (π (u (k + 1))) (π (u k)) :=
          Finset.sum_le_sum hstep_edist
      _ ≤ pathLength π := by
          rw [pathLength_eq_eVariationOn]
          exact eVariationOn.sum_le hu_mono (fun _ => Set.mem_univ _)
  rw [hL_eq, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_le_ofReal_iff hL_nonneg] at hsum_le
  have hcast : ((n * n - 1 : ℕ) : ℝ) = (n : ℝ) * (n : ℝ) - 1 := by
    rw [Nat.cast_sub hnn_pos, Nat.cast_mul, Nat.cast_one]
  rw [hcast] at hsum_le
  have h1 : r * (n : ℝ) / 4 ≤ ((n : ℝ) * (n : ℝ) - 1) * step := by
    dsimp [step]
    have hnn4 : (n : ℝ) * (n : ℝ) / 2 ≤ (n : ℝ) * (n : ℝ) - 1 := by
      have hn2r : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn2
      nlinarith
    have h2 : (n : ℝ) * (n : ℝ) / 2 * (r / (2 * (n : ℝ))) = r * (n : ℝ) / 4 := by
      field_simp [hn_pos.ne']
      ring
    nlinarith [mul_le_mul_of_nonneg_right hnn4 hstep_pos.le]
  have hgt : L < r * (n : ℝ) / 4 := by
    have hceil : 4 * L / r ≤ (⌈4 * L / r⌉₊ : ℝ) := Nat.le_ceil _
    have hn_ge : 4 * L / r + 2 ≤ (n : ℝ) := by
      dsimp [n]
      push_cast
      linarith
    have hmul := mul_le_mul_of_nonneg_left hn_ge hr.le
    have hsimp : r * (4 * L / r + 2) = 4 * L + 2 * r := by
      field_simp [hr.ne']
    linarith
  linarith

/-! ### Proposition `pro:flexibility` (`main.tex:518-528`) -/

/-- Ray length `s(w, R, u) = -⟪w, u⟫ + √(⟪w, u⟫² + R² - ‖w‖²)` along unit direction `u` from
an interior point `t' = t + w` (`‖w‖ < R`) to the sphere `S(t, R)`. -/
private noncomputable def rayScale {d : ℕ} (w u : EuclideanSpace ℝ (Fin d)) (R : ℝ) : ℝ :=
  -⟪w, u⟫ + Real.sqrt (⟪w, u⟫ ^ 2 + (R ^ 2 - ‖w‖ ^ 2))

private theorem rayScale_pos {d : ℕ} {w u : EuclideanSpace ℝ (Fin d)} {R : ℝ}
    (hR : 0 < R) (hw : ‖w‖ < R) :
    0 < rayScale w u R := by
  unfold rayScale
  have hdiff : 0 < R ^ 2 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  have hsq : |⟪w, u⟫| < Real.sqrt (⟪w, u⟫ ^ 2 + (R ^ 2 - ‖w‖ ^ 2)) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  linarith [le_abs_self ⟪w, u⟫, neg_le_abs ⟪w, u⟫]

private theorem rayScale_quad {d : ℕ} {w u : EuclideanSpace ℝ (Fin d)} {R : ℝ}
    (hR : 0 < R) (hw : ‖w‖ < R) :
    rayScale w u R ^ 2 + 2 * ⟪w, u⟫ * rayScale w u R + (‖w‖ ^ 2 - R ^ 2) = 0 := by
  unfold rayScale
  have hnonneg : 0 ≤ ⟪w, u⟫ ^ 2 + (R ^ 2 - ‖w‖ ^ 2) := by
    nlinarith [sq_nonneg ⟪w, u⟫, norm_nonneg w]
  have hsq : Real.sqrt (⟪w, u⟫ ^ 2 + (R ^ 2 - ‖w‖ ^ 2)) ^ 2 =
      ⟪w, u⟫ ^ 2 + (R ^ 2 - ‖w‖ ^ 2) :=
    Real.sq_sqrt hnonneg
  nlinarith

/-- Ray-projection extension of a continuous open `c`-prediction from the sphere `S(t, R)` to all
of `ℝ^d` (`main.tex:541-560`). -/
private noncomputable def sphereRayExtend {d : ℕ} (t t' : EuclideanSpace ℝ (Fin d)) (R : ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (p : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if p = t' then 0
  else
    let u := (‖p - t'‖)⁻¹ • (p - t')
    let s := rayScale (t' - t) u R
    (‖p - t'‖ / s) * g (t' + s • u)

private theorem sphereRayExtend_props {d : ℕ} {c R : ℝ} (hR : 0 < R)
    {t t' : EuclideanSpace ℝ (Fin d)} (ht' : dist t' t < R)
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_cont : Continuous g)
    (hg_open : ∀ q, dist q t = R → dist q t' < g q ∧ g q < c * dist q t') :
    IsOpenCPrediction c t' (sphereRayExtend t t' R g) ∧
    Continuous (sphereRayExtend t t' R g) ∧
    ∀ p, dist p t = R → sphereRayExtend t t' R g p = g p := by
  have hw : ‖t' - t‖ < R := by rwa [← dist_eq_norm]
  have hray_sphere : ∀ p, p ≠ t' →
      let u := (‖p - t'‖)⁻¹ • (p - t')
      let s := rayScale (t' - t) u R
      dist (t' + s • u) t = R ∧ dist (t' + s • u) t' = s ∧ 0 < s := by
    intro p hp
    dsimp only
    set u := (‖p - t'‖)⁻¹ • (p - t')
    set s := rayScale (t' - t) u R
    have hnorm_pos : 0 < ‖p - t'‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hp)
    have hu_norm : ‖u‖ = 1 := by
      simp only [u, norm_smul, norm_inv, norm_norm]
      exact inv_mul_cancel₀ hnorm_pos.ne'
    have hs_pos : 0 < s := rayScale_pos hR hw
    have hdist_t' : dist (t' + s • u) t' = s := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos,
        hu_norm, mul_one]
    have hdist_t : dist (t' + s • u) t = R := by
      rw [dist_eq_norm]
      have hsq : ‖t' + s • u - t‖ ^ 2 = R ^ 2 := by
        have hrew : t' + s • u - t = (t' - t) + s • u := by abel
        rw [hrew, norm_add_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos, hu_norm,
          mul_one, real_inner_smul_right]
        have hq := rayScale_quad (u := u) hR hw
        linarith
      exact (sq_eq_sq₀ (norm_nonneg _) hR.le).mp hsq
    exact ⟨hdist_t, hdist_t', hs_pos⟩
  have hopen : IsOpenCPrediction c t' (sphereRayExtend t t' R g) := by
    rw [isOpenCPrediction_iff, isCPrediction_iff]
    have hstrict : ∀ p, p ≠ t' →
        dist p t' < sphereRayExtend t t' R g p ∧
        sphereRayExtend t t' R g p < c * dist p t' := by
      intro p hp
      obtain ⟨hsph, hdt', hspos⟩ := hray_sphere p hp
      set u := (‖p - t'‖)⁻¹ • (p - t')
      set s := rayScale (t' - t) u R
      have hgop := hg_open (t' + s • u) hsph
      rw [hdt'] at hgop
      have hval : sphereRayExtend t t' R g p = (‖p - t'‖ / s) * g (t' + s • u) := by
        simp [sphereRayExtend, hp, u, s]
      rw [hval, dist_eq_norm]
      have hnp : 0 < ‖p - t'‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hp)
      have hratio : 0 < ‖p - t'‖ / s := div_pos hnp hspos
      constructor
      · calc ‖p - t'‖ = (‖p - t'‖ / s) * s := by field_simp [hspos.ne']
          _ < (‖p - t'‖ / s) * g (t' + s • u) := mul_lt_mul_of_pos_left hgop.1 hratio
      · calc (‖p - t'‖ / s) * g (t' + s • u)
            < (‖p - t'‖ / s) * (c * s) := mul_lt_mul_of_pos_left hgop.2 hratio
          _ = c * ‖p - t'‖ := by field_simp [hspos.ne']
    refine ⟨fun p => ?_, hstrict⟩
    by_cases hp : p = t'
    · subst hp
      simp [sphereRayExtend]
    · exact ⟨(hstrict p hp).1.le, (hstrict p hp).2.le⟩
  have hcont : Continuous (sphereRayExtend t t' R g) := by
    rw [continuous_iff_continuousAt]
    intro p
    by_cases hp : p = t'
    · subst p
      rw [Metric.continuousAt_iff]
      intro ε hε
      have hval0 : sphereRayExtend t t' R g t' = 0 := by simp [sphereRayExtend]
      rw [hval0]
      let K : ℝ := max c 1
      have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right c 1)
      refine ⟨ε / K, div_pos hε hK_pos, fun q hq => ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hopen.toCPrediction.nonneg q)]
      have hle : sphereRayExtend t t' R g q ≤ K * dist q t' :=
        (hopen.toCPrediction.le_mul_dist q).trans
          (mul_le_mul_of_nonneg_right (le_max_left c 1) dist_nonneg)
      have hlt : K * dist q t' < K * (ε / K) := mul_lt_mul_of_pos_left hq hK_pos
      rw [mul_div_cancel₀ _ hK_pos.ne'] at hlt
      exact hle.trans_lt hlt
    · let expr : EuclideanSpace ℝ (Fin d) → ℝ := fun q =>
        let u := (‖q - t'‖)⁻¹ • (q - t')
        let s := rayScale (t' - t) u R
        (‖q - t'‖ / s) * g (t' + s • u)
      have hcont_expr : ContinuousAt expr p := by
        have hsub : ContinuousAt (fun q => q - t') p :=
          (continuous_id.sub continuous_const).continuousAt
        have hnorm : ContinuousAt (fun q => ‖q - t'‖) p := continuous_norm.continuousAt.comp hsub
        have hnp : ‖p - t'‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hp)
        have hu : ContinuousAt (fun q => (‖q - t'‖)⁻¹ • (q - t')) p :=
          (hnorm.inv₀ hnp).smul hsub
        have hinner : ContinuousAt (fun q => ⟪t' - t, (‖q - t'‖)⁻¹ • (q - t')⟫) p :=
          (continuous_const.inner continuous_id).continuousAt.comp hu
        have hs : ContinuousAt (fun q => rayScale (t' - t) ((‖q - t'‖)⁻¹ • (q - t')) R) p := by
          unfold rayScale
          exact hinner.neg.add (Real.continuous_sqrt.continuousAt.comp
            ((hinner.pow 2).add continuousAt_const))
        have hs_ne : rayScale (t' - t) ((‖p - t'‖)⁻¹ • (p - t')) R ≠ 0 :=
          (rayScale_pos hR hw).ne'
        have hρ : ContinuousAt (fun q =>
            t' + rayScale (t' - t) ((‖q - t'‖)⁻¹ • (q - t')) R •
              ((‖q - t'‖)⁻¹ • (q - t'))) p :=
          continuousAt_const.add (hs.smul hu)
        exact (hnorm.div hs hs_ne).mul (hg_cont.continuousAt.comp hρ)
      have hev : expr =ᶠ[nhds p] sphereRayExtend t t' R g := by
        filter_upwards [IsOpen.mem_nhds isOpen_ne hp] with q hq
        simp only [sphereRayExtend, hq, ↓reduceIte, expr]
      exact hcont_expr.congr hev
  have hext : ∀ p, dist p t = R → sphereRayExtend t t' R g p = g p := by
    intro p hpR
    have hp : p ≠ t' := fun h => by subst h; linarith
    set u := (‖p - t'‖)⁻¹ • (p - t')
    set s := rayScale (t' - t) u R
    have hnp : 0 < ‖p - t'‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hp)
    have hs_pos : 0 < s := rayScale_pos hR hw
    have hu_norm : ‖u‖ = 1 := by
      simp only [u, norm_smul, norm_inv, norm_norm]
      exact inv_mul_cancel₀ hnp.ne'
    have hp_eq : p - t' = ‖p - t'‖ • u := by
      simp only [u, smul_smul, mul_inv_cancel₀ hnp.ne', one_smul]
    have hquad_p : ‖p - t'‖ ^ 2 + 2 * ⟪t' - t, u⟫ * ‖p - t'‖ + (‖t' - t‖ ^ 2 - R ^ 2) = 0 := by
      have hsq : ‖(t' - t) + ‖p - t'‖ • u‖ ^ 2 = R ^ 2 := by
        have hrew : (t' - t) + ‖p - t'‖ • u = p - t := by rw [← hp_eq]; abel
        rw [hrew, ← dist_eq_norm, hpR]
      rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos hnp, hu_norm, mul_one,
        real_inner_smul_right] at hsq
      linarith
    have hquad_s := rayScale_quad (u := u) hR hw
    have hs_eq : s = ‖p - t'‖ := by
      have hfac : (s - ‖p - t'‖) * (s + ‖p - t'‖ + 2 * ⟪t' - t, u⟫) = 0 := by
        dsimp only [s] at hquad_s ⊢
        nlinarith
      rcases mul_eq_zero.mp hfac with h1 | h2
      · linarith
      · exfalso
        have hprod_pos : 0 < s * ‖p - t'‖ := mul_pos hs_pos hnp
        have hdiff_neg : ‖t' - t‖ ^ 2 - R ^ 2 < 0 := by nlinarith [norm_nonneg (t' - t)]
        have hquad_s' : s ^ 2 + 2 * ⟪t' - t, u⟫ * s + (‖t' - t‖ ^ 2 - R ^ 2) = 0 := hquad_s
        nlinarith
    simp only [sphereRayExtend, hp, ↓reduceIte, u, s, hs_eq, div_self hnp.ne', one_mul]
    rw [← hp_eq, add_sub_cancel]
  exact ⟨hopen, hcont, hext⟩

/-- **Proposition `pro:flexibility`** (`main.tex:518-528`): if `X ⊆ ℝ^d` is compact with `t ∉ X`
and `f` is a continuous open `c`-prediction for `t`, then there exists `ε > 0` such that every
`t' ∈ B(t, ε)` admits a continuous open `c`-prediction `f'` agreeing with `f` on `X`. -/
theorem exists_open_cPrediction_extension {d : ℕ} {c : ℝ}
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX : IsCompact X)
    {t : EuclideanSpace ℝ (Fin d)} (ht : t ∉ X)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_open : IsOpenCPrediction c t f)
    (hf_cont : Continuous f) :
    ∃ ε > 0, ∀ t' ∈ Metric.closedBall t ε,
      ∃ f' : EuclideanSpace ℝ (Fin d) → ℝ,
        IsOpenCPrediction c t' f' ∧ Continuous f' ∧ ∀ p ∈ X, f' p = f p := by
  rcases X.eq_empty_or_nonempty with rfl | hXne
  · rcases Nat.eq_zero_or_pos d with rfl | hd
    · refine ⟨1, zero_lt_one, fun t' _ => ⟨f, ?_, hf_cont, fun _ h => h.elim⟩⟩
      have heq : t' = t := Subsingleton.elim t' t
      rwa [heq]
    · let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
      have hne : t + e₀ ≠ t := by
        intro heq
        have : e₀ = 0 := by simpa using heq
        have h1 : (e₀.ofLp ⟨0, hd⟩ : ℝ) = 1 := by simp [e₀]
        have h0 : (e₀.ofLp ⟨0, hd⟩ : ℝ) = 0 := by simp [this]
        linarith
      have hdpos : 0 < dist (t + e₀) t := dist_pos.mpr hne
      have hc1 : 1 < c := by
        have hlo := hf_open.dist_lt hne
        have hhi := hf_open.lt_mul_dist hne
        nlinarith
      refine ⟨1, zero_lt_one, fun t' _ => ⟨fun p => ((1 + c) / 2) * dist p t', ?_,
        by fun_prop, fun _ h => h.elim⟩⟩
      rw [isOpenCPrediction_iff, isCPrediction_iff]
      refine ⟨fun p => ⟨by nlinarith [dist_nonneg (x := p) (y := t')],
        by nlinarith [dist_nonneg (x := p) (y := t')]⟩, fun p hp => ?_⟩
      have hdp : 0 < dist p t' := dist_pos.mpr hp
      exact ⟨by nlinarith, by nlinarith⟩
  · -- Nonempty compact `X` with `t ∉ X`: follow `main.tex:570-646`
    obtain ⟨pA, hpA_mem, hpA_min⟩ :=
      hX.exists_isMinOn hXne (continuous_id.dist continuous_const).continuousOn
    obtain ⟨pB, hpB_mem, hpB_max⟩ :=
      hX.exists_isMaxOn hXne (continuous_id.dist continuous_const).continuousOn
    set A : ℝ := dist pA t
    set B : ℝ := dist pB t
    have hA_pos : 0 < A := dist_pos.mpr (fun h => ht (h ▸ hpA_mem))
    have hAB : A ≤ B := hpA_min hpB_mem
    have hB_pos : 0 < B := hA_pos.trans_le hAB
    have hc1 : 1 < c := by
      have hne : pA ≠ t := fun h => ht (h ▸ hpA_mem)
      have hlo := hf_open.dist_lt hne
      have hhi := hf_open.lt_mul_dist hne
      nlinarith
    have hc_pos : 0 < c := by linarith
    have hX_sub : X ⊆ sphericalShell t A B := by
      intro p hp
      rw [mem_sphericalShell, dist_comm]
      exact ⟨hpA_min hp, hpB_max hp⟩
    have hS_comp : IsCompact (sphericalShell t A B) := isCompact_sphericalShell t A B
    have hS_ne : (sphericalShell t A B).Nonempty := hXne.mono hX_sub
    obtain ⟨q₁, hq₁_mem, hq₁_min⟩ :=
      hS_comp.exists_isMinOn hS_ne (hf_cont.sub (continuous_id.dist continuous_const)).continuousOn
    obtain ⟨q₂, hq₂_mem, hq₂_min⟩ :=
      hS_comp.exists_isMinOn hS_ne
        ((continuous_id.dist continuous_const).sub (hf_cont.div_const c)).continuousOn
    set ε' : ℝ := f q₁ - dist q₁ t
    set ε'' : ℝ := dist q₂ t - f q₂ / c
    have hq₁_ne : q₁ ≠ t := by
      intro h
      rw [h, mem_sphericalShell, dist_self] at hq₁_mem
      linarith [hq₁_mem.1]
    have hq₂_ne : q₂ ≠ t := by
      intro h
      rw [h, mem_sphericalShell, dist_self] at hq₂_mem
      linarith [hq₂_mem.1]
    have hε'_pos : 0 < ε' := by
      have := hf_open.dist_lt hq₁_ne
      linarith
    have hε''_pos : 0 < ε'' := by
      have hlt := hf_open.lt_mul_dist hq₂_ne
      have hdiv : f q₂ / c < dist q₂ t := (div_lt_iff₀ hc_pos).mpr (by linarith)
      linarith
    set ε : ℝ := min ε' ε'' / 2
    have hε_pos : 0 < ε := by positivity
    have hε_lt_A : ε < A := by
      have hpA_in_S : pA ∈ sphericalShell t A B := hX_sub hpA_mem
      have hle : ε'' ≤ dist pA t - f pA / c := hq₂_min hpA_in_S
      have hfpA_pos : 0 < f pA := hA_pos.trans (hf_open.dist_lt (fun h => ht (h ▸ hpA_mem)))
      have hdiv_pos : 0 < f pA / c := div_pos hfpA_pos hc_pos
      have h1 : ε'' < A := by linarith
      have h2 : ε ≤ ε'' / 2 := by
        dsimp [ε]
        linarith [min_le_right ε' ε'']
      linarith
    refine ⟨ε, hε_pos, fun t' ht' => ?_⟩
    rw [Metric.mem_closedBall] at ht'
    have ht'_lt_A : dist t' t < A := ht'.trans_lt hε_lt_A
    have ht'_lt_B : dist t' t < B := ht'_lt_A.trans_le hAB
    have hshell_open : ∀ p ∈ sphericalShell t A B, dist p t' < f p ∧ f p < c * dist p t' := by
      intro p hp
      have h1 : ε' ≤ f p - dist p t := hq₁_min hp
      have h2 : ε'' ≤ dist p t - f p / c := hq₂_min hp
      have hε1 : ε < ε' := by
        dsimp [ε]
        linarith [min_le_left ε' ε'']
      have hε2 : ε < ε'' := by
        dsimp [ε]
        linarith [min_le_right ε' ε'']
      have htri1 : dist p t' ≤ dist p t + dist t' t := by
        rw [dist_comm t' t]
        exact dist_triangle p t t'
      have htri2 : dist p t ≤ dist p t' + dist t' t := dist_triangle p t' t
      have hlo : dist p t' < f p := by linarith
      have hhi_div : f p / c < dist p t - ε := by linarith
      have hhi : f p < c * (dist p t - ε) := by
        have := (div_lt_iff₀ hc_pos).mp hhi_div
        linarith
      have hhi' : f p < c * dist p t' := by nlinarith
      exact ⟨hlo, hhi'⟩
    have hSA_open : ∀ q, dist q t = A → dist q t' < f q ∧ f q < c * dist q t' := fun q hq =>
      hshell_open q (by rw [mem_sphericalShell, dist_comm, hq]; exact ⟨le_rfl, hAB⟩)
    have hSB_open : ∀ q, dist q t = B → dist q t' < f q ∧ f q < c * dist q t' := fun q hq =>
      hshell_open q (by rw [mem_sphericalShell, dist_comm, hq]; exact ⟨hAB, le_rfl⟩)
    obtain ⟨hfA_open, hfA_cont, hfA_ext⟩ := sphereRayExtend_props hA_pos ht'_lt_A hf_cont hSA_open
    obtain ⟨hfB_open, hfB_cont, hfB_ext⟩ := sphereRayExtend_props hB_pos ht'_lt_B hf_cont hSB_open
    let fA := sphereRayExtend t t' A f
    let fB := sphereRayExtend t t' B f
    let f'' : EuclideanSpace ℝ (Fin d) → ℝ := fun p =>
      if dist p t ≤ A then fA p
      else if dist p t ≤ B then f p
      else fB p
    have hf''_eq_A : ∀ p, dist p t ≤ A → f'' p = fA p := fun p hp => by simp [f'', hp]
    have hf''_eq_S : ∀ p ∈ sphericalShell t A B, f'' p = f p := by
      intro p hp
      rw [mem_sphericalShell, dist_comm] at hp
      dsimp only [f'']
      split_ifs with h1 h2
      · exact hfA_ext p (le_antisymm h1 hp.1)
      · rfl
      · exact (h2 hp.2).elim
    have hf''_eq_B : ∀ p, B ≤ dist p t → f'' p = fB p := by
      intro p hp
      dsimp only [f'']
      split_ifs with h1 h2
      · have hABeq : dist p t = A := le_antisymm h1 (hAB.trans hp)
        have hBeq : dist p t = B := le_antisymm (h1.trans hAB) hp
        dsimp only [fA, fB]
        rw [hfA_ext p hABeq, hfB_ext p hBeq]
      · exact (hfB_ext p (le_antisymm h2 hp)).symm
      · rfl
    have hf''_cont : Continuous f'' := by
      rw [← continuousOn_univ]
      let C1 : Set (EuclideanSpace ℝ (Fin d)) := { p | dist p t ≤ A }
      let C2 : Set (EuclideanSpace ℝ (Fin d)) := sphericalShell t A B
      let C3 : Set (EuclideanSpace ℝ (Fin d)) := { p | B ≤ dist p t }
      have hC1 : IsClosed C1 := isClosed_le (continuous_id.dist continuous_const) continuous_const
      have hC2 : IsClosed C2 := isClosed_sphericalShell t A B
      have hC3 : IsClosed C3 := isClosed_le continuous_const (continuous_id.dist continuous_const)
      have hcov_univ : (Set.univ : Set (EuclideanSpace ℝ (Fin d))) = (C1 ∪ C2) ∪ C3 := by
        ext p
        simp only [Set.mem_univ, Set.mem_union, C1, C2, C3, Set.mem_ofPred_eq, mem_sphericalShell,
          dist_comm t p, true_iff]
        by_cases h1 : dist p t ≤ A
        · exact Or.inl (Or.inl h1)
        · by_cases h2 : dist p t ≤ B
          · exact Or.inl (Or.inr ⟨le_of_not_ge h1, h2⟩)
          · exact Or.inr (le_of_not_ge h2)
      rw [hcov_univ]
      have hc1' : ContinuousOn f'' C1 := hfA_cont.continuousOn.congr (fun p hp => hf''_eq_A p hp)
      have hc2' : ContinuousOn f'' C2 := hf_cont.continuousOn.congr (fun p hp => hf''_eq_S p hp)
      have hc3' : ContinuousOn f'' C3 := hfB_cont.continuousOn.congr (fun p hp => hf''_eq_B p hp)
      exact (hc1'.union_of_isClosed hc2' hC1 hC2).union_of_isClosed hc3' (hC1.union hC2) hC3
    have hf''_open : IsOpenCPrediction c t' f'' := by
      rw [isOpenCPrediction_iff, isCPrediction_iff]
      refine ⟨fun p => ?_, fun p hp => ?_⟩
      · by_cases h1 : dist p t ≤ A
        · rw [hf''_eq_A p h1]
          exact ⟨hfA_open.toCPrediction.dist_le p, hfA_open.toCPrediction.le_mul_dist p⟩
        · by_cases h2 : dist p t ≤ B
          · have hmem : p ∈ sphericalShell t A B := by
              rw [mem_sphericalShell, dist_comm]; exact ⟨le_of_not_ge h1, h2⟩
            rw [hf''_eq_S p hmem]
            exact ⟨(hshell_open p hmem).1.le, (hshell_open p hmem).2.le⟩
          · rw [hf''_eq_B p (le_of_not_ge h2)]
            exact ⟨hfB_open.toCPrediction.dist_le p, hfB_open.toCPrediction.le_mul_dist p⟩
      · by_cases h1 : dist p t ≤ A
        · rw [hf''_eq_A p h1]; exact ⟨hfA_open.dist_lt hp, hfA_open.lt_mul_dist hp⟩
        · by_cases h2 : dist p t ≤ B
          · have hmem : p ∈ sphericalShell t A B := by
              rw [mem_sphericalShell, dist_comm]; exact ⟨le_of_not_ge h1, h2⟩
            rw [hf''_eq_S p hmem]
            exact hshell_open p hmem
          · rw [hf''_eq_B p (le_of_not_ge h2)]; exact ⟨hfB_open.dist_lt hp, hfB_open.lt_mul_dist hp⟩
    exact ⟨f'', hf''_open, hf''_cont, fun p hp => hf''_eq_S p (hX_sub hp)⟩

/-! ### Lemma `lem:Lipschitz` (`main.tex:681-694`) -/

/-- The inferred prediction function `p ↦ inf { |pp'| + λ(p') | p' ∈ X }` (`main.tex:686-688`). -/
noncomputable def inferredPrediction {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (p : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sInf ((fun p' => dist p p' + f p') '' X)

/-- Evaluation formula for `inferredPrediction`. -/
theorem inferredPrediction_eq {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (p : EuclideanSpace ℝ (Fin d)) :
    inferredPrediction X f p = sInf ((fun p' => dist p p' + f p') '' X) := by
  rfl

private theorem bddBelow_inferredPrediction {d : ℕ} {c : ℝ}
    {X : Set (EuclideanSpace ℝ (Fin d))} {t : EuclideanSpace ℝ (Fin d)}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsCPrediction c t f)
    (p : EuclideanSpace ℝ (Fin d)) :
    BddBelow ((fun p' => dist p p' + f p') '' X) := by
  refine ⟨dist p t, ?_⟩
  rintro _ ⟨p', _, rfl⟩
  linarith [dist_triangle p p' t, hf.dist_le p']

/-- First part of **Lemma `lem:Lipschitz`** (`main.tex:681-694`): `inferredPrediction X f` is
`1`-Lipschitz whenever `X` is nonempty and `f` is a `c`-prediction. -/
theorem lipschitzWith_one_inferredPrediction {d : ℕ} {c : ℝ}
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX : X.Nonempty)
    {t : EuclideanSpace ℝ (Fin d)} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsCPrediction c t f) :
    LipschitzWith 1 (inferredPrediction X f) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro p q
  rw [NNReal.coe_one, one_mul, Real.dist_eq]
  have hbound (a b : EuclideanSpace ℝ (Fin d)) :
      inferredPrediction X f a - inferredPrediction X f b ≤ dist a b := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hne : ((fun p' => dist b p' + f p') '' X).Nonempty := hX.image _
    obtain ⟨y, ⟨p', hp', rfl⟩, hy⟩ := Real.lt_sInf_add_pos hne hε
    change dist b p' + f p' < inferredPrediction X f b + ε at hy
    have ha_le : inferredPrediction X f a ≤ dist a p' + f p' :=
      csInf_le (bddBelow_inferredPrediction hf a) ⟨p', hp', rfl⟩
    have htri : dist a p' ≤ dist a b + dist b p' := dist_triangle a b p'
    linarith
  rw [abs_le]
  exact ⟨by linarith [hbound q p, dist_comm p q], hbound p q⟩

/-- Second part of **Lemma `lem:Lipschitz`** (`main.tex:681-694`):
`p ↦ min (f p) (inferredPrediction X f p)` is a `c`-prediction for `t`. -/
theorem isCPrediction_min_inferredPrediction {d : ℕ} {c : ℝ}
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX : X.Nonempty)
    {t : EuclideanSpace ℝ (Fin d)} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsCPrediction c t f) :
    IsCPrediction c t (fun p => min (f p) (inferredPrediction X f p)) := by
  rw [isCPrediction_iff]
  intro p
  refine ⟨?_, (min_le_left _ _).trans (hf.le_mul_dist p)⟩
  refine le_min (hf.dist_le p) ?_
  refine le_csInf (hX.image _) ?_
  rintro _ ⟨p', _, rfl⟩
  linarith [dist_triangle p p' t, hf.dist_le p']

/-- **Lemma `lem:Lipschitz`** (`main.tex:681-694`): for any nonempty `X ⊆ ℝ^d` and `c`-prediction
`f` for `t`, `inferredPrediction X f` is `1`-Lipschitz and `min f (inferredPrediction X f)` is
a `c`-prediction for `t`. -/
theorem inferredPrediction_lipschitz_and_cPrediction {d : ℕ} {c : ℝ}
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX : X.Nonempty)
    {t : EuclideanSpace ℝ (Fin d)} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsCPrediction c t f) :
    LipschitzWith 1 (inferredPrediction X f) ∧
    IsCPrediction c t (fun p => min (f p) (inferredPrediction X f p)) :=
  ⟨lipschitzWith_one_inferredPrediction hX hf, isCPrediction_min_inferredPrediction hX hf⟩

/-! ### Proposition (Case `c = 1`) (`main.tex:768-771`) -/

/-- Vertices of the axis-probing strategy for `1`-predictions in `ℝ^d` (`d ≥ 1`, `ε > 0`). -/
private noncomputable def caseOneVertices {d : ℕ} (ε : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) : Fin (2 * d + 2) → EuclideanSpace ℝ (Fin d) :=
  fun j =>
    if f 0 ≤ 0 then 0
    else
      let δ : ℝ := f 0 * ε / (2 * (d : ℝ))
      if hj : j.val < 2 * d then
        if j.val % 2 = 0 then 0
        else δ • EuclideanSpace.single ⟨j.val / 2, by omega⟩ 1
      else if j.val = 2 * d then 0
      else
        WithLp.toLp 2 (fun k : Fin d =>
          (f 0 ^ 2 + δ ^ 2 - f (δ • EuclideanSpace.single k 1) ^ 2) / (2 * δ))

/-- **Proposition (Case `c = 1`)** (`main.tex:768-771`): for `1`-predictions in `ℝ^d` and every
`ε > 0`, there exists a deterministic online search strategy with competitive ratio `1 + ε`. -/
theorem exists_searchStrategy_one_competitive (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : SearchStrategy d (IsCPredictionFamily 1), S.IsCompetitive (1 + ε) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · let S : SearchStrategy 0 (IsCPredictionFamily 1) :=
      { path := fun _ _ => ContinuousMap.const I 0
        start_zero := fun _ _ => rfl
        causal := fun _ _ _ _ _ _ _ => ⟨1, zero_lt_one, fun _ _ => rfl⟩ }
    refine ⟨S, ?_⟩
    rw [SearchStrategy.isCompetitive_iff]
    intro t f hf
    exact ⟨Subsingleton.elim _ _, by simp [S]⟩
  · have hm : 0 < 2 * d + 1 := by omega
    have hm_pos : (0 : ℝ) < (2 * d + 1 : ℕ) := Nat.cast_pos.mpr hm
    let S : SearchStrategy d (IsCPredictionFamily 1) :=
      { path := fun f _ => polygonalPath hm (caseOneVertices ε f)
        start_zero := fun f _ => by
          rw [polygonalPath_zero]
          simp [caseOneVertices, hd]
        causal := fun f _ g _ s _hs hfg => by
          have h0_eq : f 0 = g 0 := by
            have h := hfg 0 (Set.Icc.coe_nonneg s)
            have hfz : polygonalPath hm (caseOneVertices ε f) 0 = 0 := by
              rw [polygonalPath_zero]; simp [caseOneVertices, hd]
            rwa [hfz] at h
          by_cases hf0 : f 0 ≤ 0
          · have hg0 : g 0 ≤ 0 := h0_eq ▸ hf0
            have hv : caseOneVertices ε f = caseOneVertices ε g := by
              ext j i; simp [caseOneVertices, hf0, hg0]
            exact ⟨1, zero_lt_one, fun u _ => by rw [hv]⟩
          · have hg0 : ¬ g 0 ≤ 0 := h0_eq ▸ hf0
            have hprefix : ∀ j : Fin (2 * d + 2), j.val ≤ 2 * d →
                caseOneVertices ε f j = caseOneVertices ε g j := by
              intro j hj
              simp only [caseOneVertices, h0_eq, hg0, ↓reduceIte]
              split_ifs
              · rfl
              · rfl
              · rfl
              · omega
            by_cases hs : (s : ℝ) < ((2 * d : ℕ) : ℝ) / (2 * d + 1 : ℕ)
            · refine ⟨((2 * d : ℕ) : ℝ) / (2 * d + 1 : ℕ) - (s : ℝ), sub_pos.mpr hs,
                fun u hu => ?_⟩
              exact polygonalPath_eq_of_eq_le hm (k := 2 * d) (by omega) hprefix (by linarith)
            · push Not at hs
              have hprobes : ∀ k : Fin d,
                  f ((f 0 * ε / (2 * (d : ℝ))) • EuclideanSpace.single k 1) =
                    g ((f 0 * ε / (2 * (d : ℝ))) • EuclideanSpace.single k 1) := by
                intro k
                let tIdx : Fin (2 * d + 2) := ⟨2 * k.val + 1, by omega⟩
                let tTime : I := ⟨(tIdx.val : ℝ) / (2 * d + 1 : ℕ), by
                  refine ⟨by positivity, (div_le_one hm_pos).mpr ?_⟩
                  exact_mod_cast Nat.le_of_lt_succ tIdx.isLt⟩
                have ht_le_s : tTime ≤ s := by
                  change ((2 * k.val + 1 : ℕ) : ℝ) / (2 * d + 1 : ℕ) ≤ (s : ℝ)
                  have h1 : ((2 * k.val + 1 : ℕ) : ℝ) ≤ ((2 * d : ℕ) : ℝ) := by
                    have : 2 * k.val + 1 ≤ 2 * d := by omega
                    exact_mod_cast this
                  have h2 : ((2 * k.val + 1 : ℕ) : ℝ) / (2 * d + 1 : ℕ) ≤
                      ((2 * d : ℕ) : ℝ) / (2 * d + 1 : ℕ) :=
                    div_le_div_of_nonneg_right h1 hm_pos.le
                  linarith
                have hval : polygonalPath hm (caseOneVertices ε f) tTime =
                    (f 0 * ε / (2 * (d : ℝ))) • EuclideanSpace.single k 1 := by
                  rw [polygonalPath_at_grid hm (caseOneVertices ε f) tIdx]
                  have hklt : 2 * k.val + 1 < 2 * d := by omega
                  have hodd : (2 * k.val + 1) % 2 ≠ 0 := by omega
                  simp only [caseOneVertices, tIdx, hf0, hklt, hodd, ↓reduceIte, ↓reduceDIte]
                  congr 2
                  ext
                  change (2 * k.val + 1) / 2 = k.val
                  omega
                have h := hfg tTime ht_le_s
                rwa [hval] at h
              have hv : caseOneVertices ε f = caseOneVertices ε g := by
                ext j i
                by_cases hj : j.val ≤ 2 * d
                · exact congrArg (fun x => x.ofLp i) (hprefix j hj)
                · have hj_not_lt : ¬ j.val < 2 * d := by omega
                  have hj_ne : j.val ≠ 2 * d := by omega
                  simp only [caseOneVertices, h0_eq, hg0, hj_not_lt, hj_ne, ↓reduceIte,
                    ↓reduceDIte, WithLp.ofLp_toLp]
                  rw [← h0_eq, hprobes i]
              exact ⟨1, zero_lt_one, fun u _ => by rw [hv]⟩ }
    refine ⟨S, ?_⟩
    rw [SearchStrategy.isCompetitive_iff]
    intro t f hf
    have hf_eq : ∀ p, f p = dist p t := hf.eq_dist_of_one
    have hf0_eq : f 0 = ‖t‖ := by rw [hf_eq 0, dist_zero_left]
    by_cases ht0 : t = 0
    · subst ht0
      have hf0 : f 0 ≤ 0 := by simp [hf0_eq]
      have hv0 : caseOneVertices ε f = fun _ => 0 := by
        ext j i; simp [caseOneVertices, hf0]
      refine ⟨?_, ?_⟩
      · change polygonalPath hm (caseOneVertices ε f) 1 = 0
        rw [polygonalPath_one, hv0]
      · change pathLength (polygonalPath hm (caseOneVertices ε f)) ≤
          ENNReal.ofReal ((1 + ε) * dist 0 0)
        refine (pathLength_polygonalPath_le hm _).trans ?_
        simp [hv0]
    · have ht_pos : 0 < ‖t‖ := norm_pos_iff.mpr ht0
      have hf0_pos : 0 < f 0 := hf0_eq ▸ ht_pos
      have hf0_not : ¬ f 0 ≤ 0 := not_le.mpr hf0_pos
      have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
      set δ : ℝ := f 0 * ε / (2 * (d : ℝ)) with hδ_def
      have hδ_pos : 0 < δ := by positivity
      have hend : polygonalPath hm (caseOneVertices ε f) 1 = t := by
        rw [polygonalPath_one]
        ext k
        simp only [caseOneVertices, hf0_not,
          show ¬ 2 * d + 1 < 2 * d by omega, ↓reduceDIte,
          show 2 * d + 1 ≠ 2 * d by omega, ↓reduceIte, WithLp.ofLp_toLp]
        rw [← hδ_def]
        have hdist_sq : f (δ • EuclideanSpace.single k 1) ^ 2 =
            ‖t‖ ^ 2 - 2 * δ * t.ofLp k + δ ^ 2 := by
          rw [hf_eq, dist_eq_norm, norm_sub_sq_real, norm_smul, norm_euclideanSingle_one,
            Real.norm_eq_abs, abs_of_pos hδ_pos, mul_one, real_inner_smul_left,
            EuclideanSpace.inner_single_left]
          simp only [one_mul, RCLike.conj_to_real]
          ring
        rw [hdist_sq, hf0_eq]
        field_simp [hδ_pos.ne']
        ring
      refine ⟨hend, ?_⟩
      change pathLength (polygonalPath hm (caseOneVertices ε f)) ≤
        ENNReal.ofReal ((1 + ε) * dist 0 t)
      refine (pathLength_polygonalPath_le hm (caseOneVertices ε f)).trans ?_
      have hsum_edist :
          ∑ j : Fin (2 * d + 1),
            edist (caseOneVertices ε f j.castSucc) (caseOneVertices ε f j.succ) =
            ENNReal.ofReal ((1 + ε) * dist 0 t) := by
        rw [Fin.sum_univ_castSucc]
        have hlast :
            edist (caseOneVertices ε f (Fin.last (2 * d)).castSucc)
              (caseOneVertices ε f (Fin.last (2 * d)).succ) = ENNReal.ofReal (dist 0 t) := by
          have hv_mid : caseOneVertices ε f (Fin.last (2 * d)).castSucc = 0 := by
            simp [caseOneVertices, hf0_not]
          have hv_end : caseOneVertices ε f (Fin.last (2 * d)).succ = t := by
            have h1 : (Fin.last (2 * d)).succ = ⟨2 * d + 1, Nat.lt_succ_self (2 * d + 1)⟩ := by
              ext; simp
            rw [h1, ← polygonalPath_one hm (caseOneVertices ε f)]
            exact hend
          rw [hv_mid, hv_end, edist_dist]
        have hterm (j : Fin (2 * d)) :
            edist (caseOneVertices ε f j.castSucc.castSucc)
              (caseOneVertices ε f j.castSucc.succ) = ENNReal.ofReal δ := by
          rw [edist_dist]
          by_cases heven : j.val % 2 = 0
          · have hodd : (j.val + 1) % 2 ≠ 0 := by omega
            have h1 : caseOneVertices ε f j.castSucc.castSucc = 0 := by
              simp [caseOneVertices, hf0_not, j.isLt, heven]
            have h2 : caseOneVertices ε f j.castSucc.succ =
                δ • EuclideanSpace.single ⟨(j.val + 1) / 2, by omega⟩ 1 := by
              have hlt : j.val + 1 < 2 * d := by omega
              simp [caseOneVertices, hf0_not, hlt, hodd, hδ_def]
            rw [h1, h2, dist_zero_left, norm_smul, norm_euclideanSingle_one, Real.norm_eq_abs,
              abs_of_pos hδ_pos, mul_one]
          · have heven' : (j.val + 1) % 2 = 0 := by omega
            have h1 : caseOneVertices ε f j.castSucc.castSucc =
                δ • EuclideanSpace.single ⟨j.val / 2, by omega⟩ 1 := by
              simp [caseOneVertices, hf0_not, j.isLt, heven, hδ_def]
            have h2 : caseOneVertices ε f j.castSucc.succ = 0 := by
              by_cases hlt : j.val + 1 < 2 * d
              · simp [caseOneVertices, hf0_not, hlt, heven']
              · have heq : j.val + 1 = 2 * d := by omega
                simp [caseOneVertices, hf0_not, heq]
            rw [h1, h2, dist_zero_right, norm_smul, norm_euclideanSingle_one, Real.norm_eq_abs,
              abs_of_pos hδ_pos, mul_one]
        rw [hlast]
        calc (∑ j : Fin (2 * d),
              edist (caseOneVertices ε f j.castSucc.castSucc)
                (caseOneVertices ε f j.castSucc.succ)) + ENNReal.ofReal (dist 0 t)
            = (∑ _j : Fin (2 * d), ENNReal.ofReal δ) + ENNReal.ofReal (dist 0 t) := by
              congr 1
              exact Finset.sum_congr rfl fun j _ => hterm j
          _ = ((2 * d : ℕ) : ℝ≥0∞) * ENNReal.ofReal δ + ENNReal.ofReal (dist 0 t) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ = ENNReal.ofReal ((2 * (d : ℝ)) * δ + dist 0 t) := by
              rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
                ← ENNReal.ofReal_add (by positivity) dist_nonneg]
              push_cast
              rfl
          _ = ENNReal.ofReal ((1 + ε) * dist 0 t) := by
              congr 1
              rw [hδ_def, hf0_eq, dist_zero_left]
              field_simp [hd_pos.ne']
              ring
      exact hsum_edist.le

end Papers.arxiv_2408_04964
