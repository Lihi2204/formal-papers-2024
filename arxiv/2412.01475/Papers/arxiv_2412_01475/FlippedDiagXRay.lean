module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Haddad, "Planar radial mean bodies are
   convex", arXiv:2412.01475, https://arxiv.org/abs/2412.01475, DOI:
   https://doi.org/10.1090/proc/17444. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_01475.FlippedXRay

/-!
# Parallel-Diagonal Flipped-Generator Second-Order Contact Estimate

This module proves the exact four-term residual integral identity and the quadratic contact bound
$|f_Z(x)^{-1/p} - \|x\|_{R_p K}| \le C \|x - u_0\|^2$ across a single flipped interior generator
$z_{k_0} = \lambda u_0$ ($2 \le k_0$, $k_0 + 1 < m$, $k_0$ even).

## Main declarations

- `Papers.arxiv_2412_01475.altFunF_sub_radialMeanNorm_rpow_eq_mid_integral`.
- `Papers.arxiv_2412_01475.exists_quadratic_bound_of_flipped_mid`.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2412.01475`):
- Section `\label{sec_cones}`, Proposition `\label{prop_cone_union_tangent}`, equations (13)–(16).

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2412_01475

open Convex

/-! ### Exact residual integral for a flipped interior generator -/

section FlippedDiagonal

/-- **Residual integral across a flipped interior generator**: when $z \colon \mathrm{Fin}\,m \to
\mathbb{R}^2$ generates $K$, $2 \le k_0$, $k_0 + 1 < m$, $k_0$ is even, and a unit vector
$u \in C_Z'$ satisfies $\langle z_{k_0}, R u \rangle < 0$ while $\langle z_j, R u \rangle > 0$
for all $j \ne k_0$, the difference $(p + 1) \mathrm{vol}(K) (f_Z(u) - \|u\|_{R_p K}^{-p})$
equals the four-term integral over $[t_{k_0+1}, t_{k_0}]$. -/
theorem altFunF_sub_radialMeanNorm_rpow_eq_mid_integral
    {K : Set (EuclideanSpace ℝ (Fin 2))} {m k₀ : ℕ} {z : Fin m → EuclideanSpace ℝ (Fin 2)}
    (hgen : IsGeneratedBy K z) (hnop : HasNoOppositeParallelSides K)
    {p : ℝ} (hp1 : -1 < p) (hp0 : p < 0)
    (hk₀_ge2 : 2 ≤ k₀) (hk₀_lt : k₀ + 1 < m) (hk₀_ev : k₀ % 2 = 0)
    {u : EuclideanSpace ℝ (Fin 2)} (hu_norm : ‖u‖ = 1) (hu_open : u ∈ altOpenCone z)
    (hzk0_neg : ⟪z ⟨k₀, by omega⟩, rotRight u⟫ < 0)
    (hz_pos : ∀ j : Fin m, j.1 ≠ k₀ → 0 < ⟪z j, rotRight u⟫) :
    let hm := hgen.two_le
    let tk0 := ⟪altVertex z ⟨k₀, by omega⟩, rotRight u⟫
    let tk01 := ⟪altVertex z ⟨k₀ + 1, by omega⟩, rotRight u⟫
    (p + 1) * volume.real K * (altFunF K z p u - (radialMeanNorm K p u) ^ (-p)) =
      ∫ v in tk01..tk0,
        ((fLine hm z u ⟨k₀, by omega⟩ v - fLine hm z u ⟨k₀ - 1, by omega⟩ v) ^ (1 + p) -
         (fLine hm z u ⟨k₀, by omega⟩ v - fLine hm z u ⟨k₀ + 1, by omega⟩ v) ^ (1 + p) +
         (fLine hm z u ⟨k₀ + 2, by omega⟩ v - fLine hm z u ⟨k₀ + 1, by omega⟩ v) ^ (1 + p) -
         (fLine hm z u ⟨k₀ + 2, by omega⟩ v - fLine hm z u ⟨k₀ - 1, by omega⟩ v) ^ (1 + p)) := by
  intro hm tk0 tk01
  have hden_pos : ∀ r : Fin (m + 1), 0 < ⟪altExtSide hm z r, rotRight u⟫ := by
    intro r
    by_cases hr0 : r.1 = 0
    · rw [show altExtSide hm z r = z ⟨0, by omega⟩ by simp [altExtSide_def, hr0]]
      exact hz_pos ⟨0, by omega⟩ (by dsimp; omega)
    · by_cases hrm : r.1 = m
      · rw [show altExtSide hm z r = z ⟨m - 1, by omega⟩ by
          simp [altExtSide_def, show m ≠ 0 by omega, hrm]]
        exact hz_pos ⟨m - 1, by omega⟩ (by dsimp; omega)
      · rw [show altExtSide hm z r = altSide z (r.1 - 1) (by omega) by
          simp [altExtSide_def, hr0, hrm]]
        exact inner_altSide_rotRight_pos_of_openCone hgen.isAlternating hu_open (by omega)
  have hden_ne : ∀ r : Fin (m + 1), ⟪altExtSide hm z r, rotRight u⟫ ≠ 0 := fun r ↦ (hden_pos r).ne'
  let t : ℕ → ℝ := fun j ↦ ⟪altVertex z ⟨min j m, Nat.lt_succ_of_le (min_le_right j m)⟩, rotRight u⟫
  have htk0_eq : t k₀ = tk0 := by simp [t, tk0, Nat.min_eq_left (by omega : k₀ ≤ m)]
  have htk01_eq : t (k₀ + 1) = tk01 := by simp [t, tk01, Nat.min_eq_left (by omega : k₀ + 1 ≤ m)]
  have ht_step : ∀ j : ℕ, j < m → j ≠ k₀ → t j < t (j + 1) := fun j hjm hjne ↦ by
    simp only [t, Nat.min_eq_left hjm.le, Nat.min_eq_left (by omega : j + 1 ≤ m)]
    have : ⟪altVertex z ⟨j + 1, by omega⟩, rotRight u⟫ -
        ⟪altVertex z ⟨j, by omega⟩, rotRight u⟫ = ⟪z ⟨j, hjm⟩, rotRight u⟫ := by
      rw [← inner_sub_left, altVertex_succ_sub z hjm]
    linarith [hz_pos ⟨j, hjm⟩ hjne]
  have ht_k01_lt_k0 : t (k₀ + 1) < t k₀ := by
    simp only [t, Nat.min_eq_left (by omega : k₀ ≤ m), Nat.min_eq_left (by omega : k₀ + 1 ≤ m)]
    have : ⟪altVertex z ⟨k₀ + 1, by omega⟩, rotRight u⟫ -
        ⟪altVertex z ⟨k₀, by omega⟩, rotRight u⟫ = ⟪z ⟨k₀, by omega⟩, rotRight u⟫ := by
      rw [← inner_sub_left, altVertex_succ_sub z (by omega)]
    linarith [hzk0_neg]
  have ht_k0m1_lt_k01 : t (k₀ - 1) < t (k₀ + 1) := by
    have hside : altExtSide hm z ⟨k₀, by omega⟩ =
        altVertex z ⟨k₀ + 1, by omega⟩ - altVertex z ⟨k₀ - 1, by omega⟩ := by
      have h := (altVertex_fEnd_sub_fStart hm z ⟨k₀, by omega⟩).symm
      simpa [fStartIdx_def, fEndIdx_def, show k₀ ≠ 0 by omega, show k₀ ≠ m by omega] using h
    have hp := hden_pos ⟨k₀, by omega⟩
    rw [hside, inner_sub_left] at hp
    simp only [t, Nat.min_eq_left (by omega : k₀ - 1 ≤ m), Nat.min_eq_left (by omega : k₀ + 1 ≤ m)]
    linarith
  have ht_k0_lt_k02 : t k₀ < t (k₀ + 2) := by
    have hside : altExtSide hm z ⟨k₀ + 1, by omega⟩ =
        altVertex z ⟨k₀ + 2, by omega⟩ - altVertex z ⟨k₀, by omega⟩ := by
      have h := (altVertex_fEnd_sub_fStart hm z ⟨k₀ + 1, by omega⟩).symm
      simpa [fStartIdx_def, fEndIdx_def, show k₀ + 1 ≠ m by omega] using h
    have hp := hden_pos ⟨k₀ + 1, by omega⟩
    rw [hside, inner_sub_left] at hp
    simp only [t, Nat.min_eq_left (by omega : k₀ ≤ m), Nat.min_eq_left (by omega : k₀ + 2 ≤ m)]
    linarith
  have ht_mono_lo : ∀ a b : ℕ, a ≤ b → b ≤ k₀ → t a ≤ t b := by
    intro a b hab hb
    induction b with
    | zero =>
      have ha0 : a = 0 := by omega
      subst ha0; exact le_rfl
    | succ b' ih =>
      rcases Nat.eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · exact (ih (by omega) (by omega)).trans (ht_step b' (by omega) (by omega)).le
  have ht_mono_hi : ∀ a b : ℕ, k₀ + 1 ≤ a → a ≤ b → b ≤ m → t a ≤ t b := by
    intro a b ha hab hb
    induction b with
    | zero => omega
    | succ b' ih =>
      rcases Nat.eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · exact (ih (by omega) (by omega)).trans (ht_step b' (by omega) (by omega)).le
  have ht_Icc : ∀ j : Fin (m + 1), ⟪altVertex z j, rotRight u⟫ ∈ Icc (t 0) (t m) := fun j ↦ by
    have hj_eq : ⟪altVertex z j, rotRight u⟫ = t j.1 := by
      simp only [t, Nat.min_eq_left (by omega : j.1 ≤ m)]
    rw [hj_eq]
    by_cases hle : j.1 ≤ k₀
    · exact ⟨ht_mono_lo 0 j.1 (Nat.zero_le _) hle,
        (ht_mono_lo j.1 k₀ hle le_rfl).trans
          (ht_k0_lt_k02.le.trans (ht_mono_hi (k₀ + 2) m (by omega) (by omega) le_rfl))⟩
    · exact ⟨(ht_mono_lo 0 (k₀ - 1) (Nat.zero_le _) (by omega)).trans
          (ht_k0m1_lt_k01.le.trans (ht_mono_hi (k₀ + 1) j.1 le_rfl (by omega) (by omega))),
        ht_mono_hi j.1 m (by omega) (by omega) le_rfl⟩
  let g : ℝ → ℝ := fun v ↦ (xrayLength K u (v • rotRight u)) ^ (1 + p)
  have hlow_side : ∀ r : Fin (m + 1), r.1 % 2 = 1 →
      ∀ v s : ℝ, v • rotRight u + s • u ∈ K → fLine hm z u r v ≤ s := by
    intro r hr_odd v s hmem
    have hpos := hden_pos r
    have hin := fLine_inward_product hgen hu_norm r hpos.ne' hmem
    rw [(inner_add_smul_rotRight hu_norm v s).1, (inner_add_smul_rotRight hu_norm v s).2] at hin
    have hpow : (-1 : ℝ) ^ (r.1 + 1) = 1 := (Nat.even_iff.mpr (by omega)).neg_one_pow
    rw [hpow, one_mul] at hin
    linarith [nonneg_of_mul_nonneg_right hin hpos]
  have hhigh_side : ∀ r : Fin (m + 1), r.1 % 2 = 0 →
      ∀ v s : ℝ, v • rotRight u + s • u ∈ K → s ≤ fLine hm z u r v := by
    intro r hr_ev v s hmem
    have hpos := hden_pos r
    have hin := fLine_inward_product hgen hu_norm r hpos.ne' hmem
    rw [(inner_add_smul_rotRight hu_norm v s).1, (inner_add_smul_rotRight hu_norm v s).2] at hin
    have hpow : (-1 : ℝ) ^ (r.1 + 1) = -1 := (Nat.odd_iff.mpr (by omega)).neg_one_pow
    rw [hpow, neg_one_mul] at hin
    have hnn : 0 ≤ -⟪altExtSide hm z r, rotRight u⟫ * (s - fLine hm z u r v) := by simpa using hin
    have hle0 : s - fLine hm z u r v ≤ 0 := by
      rcases mul_nonneg_iff.mp hnn with ⟨h1, _⟩ | ⟨_, h2⟩
      · linarith
      · exact h2
    linarith
  have hfLine_mem : ∀ r : Fin (m + 1), ∀ v : ℝ,
      ⟪altVertex z (fStartIdx m r), rotRight u⟫ ≤ v →
      v ≤ ⟪altVertex z (fEndIdx m r), rotRight u⟫ →
      v • rotRight u + fLine hm z u r v • u ∈ K := by
    intro r v hv1 hv2
    have hpos := hden_pos r
    have hdiff : ⟪altExtSide hm z r, rotRight u⟫ =
        ⟪altVertex z (fEndIdx m r), rotRight u⟫ - ⟪altVertex z (fStartIdx m r), rotRight u⟫ := by
      rw [← inner_sub_left, altVertex_fEnd_sub_fStart hm z r]
    refine fLine_mem_K_of_between hgen hu_norm r hpos.ne'
      (div_nonneg (sub_nonneg.mpr hv1) hpos.le) ?_
    rw [div_le_one hpos, hdiff]; linarith
  have hstart_t : ∀ r : Fin (m + 1),
      ⟪altVertex z (fStartIdx m r), rotRight u⟫ = if r.1 = 0 then t 0 else t (r.1 - 1) := by
    intro r; by_cases hr0 : r.1 = 0
    · simp [fStartIdx_def, hr0, t]
    · simp [fStartIdx_def, hr0, t]
  have hend_t : ∀ r : Fin (m + 1),
      ⟪altVertex z (fEndIdx m r), rotRight u⟫ = if r.1 = m then t m else t (r.1 + 1) := by
    intro r; by_cases hrm : r.1 = m
    · simp [fEndIdx_def, hrm, t]
    · simp [fEndIdx_def, hrm, t, Nat.min_eq_left (by omega : r.1 + 1 ≤ m)]
  -- X-ray formula for standard intervals k < k₀ - 1 or k₀ + 2 ≤ k < m
  have hxray_std : ∀ (k : ℕ) (hkm : k < m), (k < k₀ - 1 ∨ k₀ + 2 ≤ k) →
      ∀ v ∈ Icc (t k) (t (k + 1)),
      xrayLength K u (v • rotRight u) = (-1 : ℝ) ^ k *
        (fLine hm z u ⟨k, by omega⟩ v - fLine hm z u ⟨k + 1, by omega⟩ v) := by
    intro k hkm hrange v hv
    have hst_k : ⟪altVertex z (fStartIdx m ⟨k, by omega⟩), rotRight u⟫ ≤ t k := by
      rw [hstart_t]; split_ifs with hk0
      · dsimp only at hk0; rw [hk0]
      · rcases hrange with hlt | hge
        · exact ht_mono_lo (k - 1) k (by omega) (by omega)
        · exact ht_mono_hi (k - 1) k (by omega) (by omega) (by omega)
    have hend_k : t (k + 1) ≤ ⟪altVertex z (fEndIdx m ⟨k, by omega⟩), rotRight u⟫ := by
      rw [hend_t]; simp [show k ≠ m by omega]
    have hst_kp : ⟪altVertex z (fStartIdx m ⟨k + 1, by omega⟩), rotRight u⟫ ≤ t k := by
      rw [hstart_t]; simp
    have hend_kp : t (k + 1) ≤ ⟪altVertex z (fEndIdx m ⟨k + 1, by omega⟩), rotRight u⟫ := by
      rw [hend_t]; split_ifs with hkm1
      · dsimp only at hkm1; rw [hkm1]
      · dsimp only at hkm1
        rcases hrange with hlt | hge
        · exact ht_mono_lo (k + 1) (k + 2) (by omega) (by omega)
        · exact ht_mono_hi (k + 1) (k + 2) (by omega) (by omega) (by omega)
    have hmem_k := hfLine_mem ⟨k, by omega⟩ v (hst_k.trans hv.1) (hv.2.trans hend_k)
    have hmem_kp := hfLine_mem ⟨k + 1, by omega⟩ v (hst_kp.trans hv.1) (hv.2.trans hend_kp)
    rcases Nat.even_or_odd k with hk_ev | hk_odd
    · rw [hk_ev.neg_one_pow, one_mul]
      exact xrayLength_eq_sub_of_fLine_bounds hgen hu_norm hmem_kp hmem_k
        (hlow_side ⟨k + 1, by omega⟩ (by dsimp; have := Nat.even_iff.mp hk_ev; omega) v)
        (hhigh_side ⟨k, by omega⟩ (by dsimp; exact Nat.even_iff.mp hk_ev) v)
    · rw [hk_odd.neg_one_pow, neg_one_mul, neg_sub]
      exact xrayLength_eq_sub_of_fLine_bounds hgen hu_norm hmem_k hmem_kp
        (hlow_side ⟨k, by omega⟩ (by dsimp; exact Nat.odd_iff.mp hk_odd) v)
        (hhigh_side ⟨k + 1, by omega⟩ (by dsimp; have := Nat.odd_iff.mp hk_odd; omega) v)
  -- X-ray formula on [t (k₀ - 1), t (k₀ + 1)]
  have hxray_left : ∀ v ∈ Icc (t (k₀ - 1)) (t (k₀ + 1)),
      xrayLength K u (v • rotRight u) =
        fLine hm z u ⟨k₀, by omega⟩ v - fLine hm z u ⟨k₀ - 1, by omega⟩ v := by
    intro v hv
    have hmem_m1 : v • rotRight u + fLine hm z u ⟨k₀ - 1, by omega⟩ v • u ∈ K := by
      refine hfLine_mem ⟨k₀ - 1, by omega⟩ v ?_ ?_
      · rw [hstart_t]; simp only [show k₀ - 1 ≠ 0 by omega, ↓reduceIte]
        exact (ht_mono_lo (k₀ - 1 - 1) (k₀ - 1) (by omega) (by omega)).trans hv.1
      · rw [hend_t]; simp only [show k₀ - 1 ≠ m by omega, ↓reduceIte,
          show k₀ - 1 + 1 = k₀ by omega]
        exact hv.2.trans ht_k01_lt_k0.le
    have hmem_0 : v • rotRight u + fLine hm z u ⟨k₀, by omega⟩ v • u ∈ K := by
      refine hfLine_mem ⟨k₀, by omega⟩ v ?_ ?_
      · rw [hstart_t]; simp only [show k₀ ≠ 0 by omega, ↓reduceIte]; exact hv.1
      · rw [hend_t]; simp only [show k₀ ≠ m by omega, ↓reduceIte]; exact hv.2
    exact xrayLength_eq_sub_of_fLine_bounds hgen hu_norm hmem_m1 hmem_0
      (hlow_side ⟨k₀ - 1, by omega⟩ (by dsimp; omega) v)
      (hhigh_side ⟨k₀, by omega⟩ (by dsimp; exact hk₀_ev) v)
  -- X-ray formula on [t (k₀ + 1), t k₀]
  have hxray_mid : ∀ v ∈ Icc (t (k₀ + 1)) (t k₀),
      xrayLength K u (v • rotRight u) =
        fLine hm z u ⟨k₀ + 2, by omega⟩ v - fLine hm z u ⟨k₀ - 1, by omega⟩ v := by
    intro v hv
    have hmem_m1 : v • rotRight u + fLine hm z u ⟨k₀ - 1, by omega⟩ v • u ∈ K := by
      refine hfLine_mem ⟨k₀ - 1, by omega⟩ v ?_ ?_
      · rw [hstart_t]; simp only [show k₀ - 1 ≠ 0 by omega, ↓reduceIte]
        exact ((ht_mono_lo (k₀ - 1 - 1) (k₀ - 1) (by omega) (by omega)).trans
          ht_k0m1_lt_k01.le).trans hv.1
      · rw [hend_t]; simp only [show k₀ - 1 ≠ m by omega, ↓reduceIte,
          show k₀ - 1 + 1 = k₀ by omega]
        exact hv.2
    have hmem_p2 : v • rotRight u + fLine hm z u ⟨k₀ + 2, by omega⟩ v • u ∈ K := by
      refine hfLine_mem ⟨k₀ + 2, by omega⟩ v ?_ ?_
      · rw [hstart_t]; simp only [show k₀ + 2 ≠ 0 by omega, ↓reduceIte,
          show k₀ + 2 - 1 = k₀ + 1 by omega]
        exact hv.1
      · rw [hend_t]; split_ifs with hkm
        · dsimp only at hkm; exact hv.2.trans (ht_k0_lt_k02.le.trans_eq (by rw [hkm]))
        · dsimp only at hkm
          exact hv.2.trans (ht_k0_lt_k02.le.trans (ht_mono_hi (k₀ + 2) (k₀ + 3) (by omega)
            (by omega) (by omega)))
    exact xrayLength_eq_sub_of_fLine_bounds hgen hu_norm hmem_m1 hmem_p2
      (hlow_side ⟨k₀ - 1, by omega⟩ (by dsimp; omega) v)
      (hhigh_side ⟨k₀ + 2, by omega⟩ (by dsimp; omega) v)
  -- X-ray formula on [t k₀, t (k₀ + 2)]
  have hxray_right : ∀ v ∈ Icc (t k₀) (t (k₀ + 2)),
      xrayLength K u (v • rotRight u) =
        fLine hm z u ⟨k₀ + 2, by omega⟩ v - fLine hm z u ⟨k₀ + 1, by omega⟩ v := by
    intro v hv
    have hmem_p1 : v • rotRight u + fLine hm z u ⟨k₀ + 1, by omega⟩ v • u ∈ K := by
      refine hfLine_mem ⟨k₀ + 1, by omega⟩ v ?_ ?_
      · rw [hstart_t]; simp only [show k₀ + 1 ≠ 0 by omega, ↓reduceIte,
          show k₀ + 1 - 1 = k₀ by omega]; exact hv.1
      · rw [hend_t]; simp only [show k₀ + 1 ≠ m by omega, ↓reduceIte]; exact hv.2
    have hmem_p2 : v • rotRight u + fLine hm z u ⟨k₀ + 2, by omega⟩ v • u ∈ K := by
      refine hfLine_mem ⟨k₀ + 2, by omega⟩ v ?_ ?_
      · rw [hstart_t]; simp only [show k₀ + 2 ≠ 0 by omega, ↓reduceIte,
          show k₀ + 2 - 1 = k₀ + 1 by omega]
        exact ht_k01_lt_k0.le.trans hv.1
      · rw [hend_t]; split_ifs with hkm
        · dsimp only at hkm; exact hv.2.trans_eq (by rw [hkm])
        · dsimp only at hkm
          exact hv.2.trans (ht_mono_hi (k₀ + 2) (k₀ + 3) (by omega) (by omega) (by omega))
    exact xrayLength_eq_sub_of_fLine_bounds hgen hu_norm hmem_p1 hmem_p2
      (hlow_side ⟨k₀ + 1, by omega⟩ (by dsimp; omega) v)
      (hhigh_side ⟨k₀ + 2, by omega⟩ (by dsimp; omega) v)
  -- Piece integrals for altFunF
  have hpiece_eq : ∀ k : ℕ, (hk : k < m) →
      ⟪z ⟨k, hk⟩, rotRight u⟫ *
        ∫ s in (0 : ℝ)..1, ((1 - s) * altXrayVal z u k + s * altXrayVal z u (k + 1)) ^ (1 + p) =
        ∫ v in (t k)..(t (k + 1)), ((-1 : ℝ) ^ k *
          (fLine hm z u ⟨k, by omega⟩ v - fLine hm z u ⟨k + 1, by omega⟩ v)) ^ (1 + p) := by
    intro k hk
    have hstep_ne : ⟪z ⟨k, hk⟩, rotRight u⟫ ≠ 0 := by
      by_cases hk0 : k = k₀
      · subst hk0; exact hzk0_neg.ne
      · exact (hz_pos ⟨k, hk⟩ hk0).ne'
    simpa [t, Nat.min_eq_left hk.le, Nat.min_eq_left (by omega : k + 1 ≤ m)] using
      intervalIntegral_fLine_diff_rpow hm hu_norm hden_ne p hk hstep_ne
  have hint_fLine : ∀ (r₁ r₂ : Fin (m + 1)) (sgn a b : ℝ),
      IntervalIntegrable (fun v ↦ (sgn * (fLine hm z u r₁ v - fLine hm z u r₂ v)) ^ (1 + p))
        volume a b := fun r₁ r₂ sgn a b ↦
    (ContinuousOn.rpow_const (by simp only [fLine_def]; fun_prop)
      fun _ _ ↦ Or.inr (by linarith : 0 ≤ 1 + p)).intervalIntegrable
  have hint_diff : ∀ (r₁ r₂ : Fin (m + 1)) (a b : ℝ),
      IntervalIntegrable (fun v ↦ (fLine hm z u r₁ v - fLine hm z u r₂ v) ^ (1 + p))
        volume a b := fun r₁ r₂ a b ↦
    (ContinuousOn.rpow_const (by simp only [fLine_def]; fun_prop)
      fun _ _ ↦ Or.inr (by linarith : 0 ≤ 1 + p)).intervalIntegrable
  -- Prefix sum 0 .. k₀ - 2
  have hg_std : ∀ (k : ℕ) (hkm : k < m), (k < k₀ - 1 ∨ k₀ + 2 ≤ k) →
      IntervalIntegrable g volume (t k) (t (k + 1)) ∧
      ∫ v in (t k)..(t (k + 1)), ((-1 : ℝ) ^ k *
        (fLine hm z u ⟨k, by omega⟩ v - fLine hm z u ⟨k + 1, by omega⟩ v)) ^ (1 + p) =
      ∫ v in (t k)..(t (k + 1)), g v := fun k hkm hrange ↦ by
    have hle : t k ≤ t (k + 1) := (ht_step k hkm (by omega)).le
    refine ⟨(hint_fLine ⟨k, by omega⟩ ⟨k + 1, by omega⟩ ((-1 : ℝ) ^ k) (t k) (t (k + 1))).congr
      fun v hv ↦ ?_, intervalIntegral.integral_congr fun v hv ↦ ?_⟩
    · rw [uIoc_of_le hle] at hv; dsimp only [g]
      exact (congrArg (· ^ (1 + p)) (hxray_std k hkm hrange v (Ioc_subset_Icc_self hv))).symm
    · rw [uIcc_of_le hle] at hv; dsimp only [g]
      exact (congrArg (· ^ (1 + p)) (hxray_std k hkm hrange v hv)).symm
  have hpref_int : IntervalIntegrable g volume (t 0) (t (k₀ - 1)) :=
    IntervalIntegrable.trans_iterate_Ico (f := g) (μ := volume) (a := t) (m := 0) (n := k₀ - 1)
      (Nat.zero_le _) fun j hj ↦ (hg_std j (by have := hj.2; omega) (Or.inl hj.2)).1
  have hpref_sum : ∑ j ∈ Finset.range (k₀ - 1), ∫ v in (t j)..(t (j + 1)), g v =
      ∫ v in (t 0)..(t (k₀ - 1)), g v :=
    intervalIntegral.sum_integral_adjacent_intervals (f := g) (μ := volume) (a := t)
      (n := k₀ - 1) fun j hj ↦ (hg_std j (by omega) (Or.inl hj)).1
  have hsuff_int : IntervalIntegrable g volume (t (k₀ + 2)) (t m) :=
    IntervalIntegrable.trans_iterate_Ico (f := g) (μ := volume) (a := t) (m := k₀ + 2) (n := m)
      (by omega) fun j hj ↦ (hg_std j hj.2 (Or.inr hj.1)).1
  have hsuff_sum : ∑ j ∈ Finset.range (m - (k₀ + 2)),
      ∫ v in (t (k₀ + 2 + j))..(t (k₀ + 2 + j + 1)), g v =
      ∫ v in (t (k₀ + 2))..(t m), g v := by
    have hadj := intervalIntegral.sum_integral_adjacent_intervals (f := g) (μ := volume)
      (a := fun j : ℕ ↦ t (k₀ + 2 + j)) (n := m - (k₀ + 2))
      fun j hj ↦ (hg_std (k₀ + 2 + j) (by omega) (Or.inr (by omega))).1
    simpa [Nat.add_sub_cancel' (by omega : k₀ + 2 ≤ m), ← add_assoc] using hadj
  -- Middle three terms of altFunF
  have hg_left : IntervalIntegrable g volume (t (k₀ - 1)) (t (k₀ + 1)) :=
    (hint_diff ⟨k₀, by omega⟩ ⟨k₀ - 1, by omega⟩ (t (k₀ - 1)) (t (k₀ + 1))).congr fun v hv ↦ by
      rw [uIoc_of_le ht_k0m1_lt_k01.le] at hv; dsimp only [g]
      exact (congrArg (· ^ (1 + p)) (hxray_left v (Ioc_subset_Icc_self hv))).symm
  have hg_mid : IntervalIntegrable g volume (t (k₀ + 1)) (t k₀) :=
    (hint_diff ⟨k₀ + 2, by omega⟩ ⟨k₀ - 1, by omega⟩ (t (k₀ + 1)) (t k₀)).congr fun v hv ↦ by
      rw [uIoc_of_le ht_k01_lt_k0.le] at hv; dsimp only [g]
      exact (congrArg (· ^ (1 + p)) (hxray_mid v (Ioc_subset_Icc_self hv))).symm
  have hg_right : IntervalIntegrable g volume (t k₀) (t (k₀ + 2)) :=
    (hint_diff ⟨k₀ + 2, by omega⟩ ⟨k₀ + 1, by omega⟩ (t k₀) (t (k₀ + 2))).congr fun v hv ↦ by
      rw [uIoc_of_le ht_k0_lt_k02.le] at hv; dsimp only [g]
      exact (congrArg (· ^ (1 + p)) (hxray_right v (Ioc_subset_Icc_self hv))).symm
  have hmid_Y : ∫ v in (t (k₀ - 1))..(t k₀), ((-1 : ℝ) ^ (k₀ - 1) *
      (fLine hm z u ⟨k₀ - 1, by omega⟩ v - fLine hm z u ⟨k₀, by omega⟩ v)) ^ (1 + p) =
      (∫ v in (t (k₀ - 1))..(t (k₀ + 1)), g v) +
      (∫ v in (t (k₀ + 1))..(t k₀),
        (fLine hm z u ⟨k₀, by omega⟩ v - fLine hm z u ⟨k₀ - 1, by omega⟩ v) ^ (1 + p)) := by
    have hpow : (-1 : ℝ) ^ (k₀ - 1) = -1 := (Nat.odd_iff.mpr (by omega)).neg_one_pow
    simp_rw [hpow, neg_one_mul, neg_sub]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hint_diff ⟨k₀, by omega⟩ ⟨k₀ - 1, by omega⟩ (t (k₀ - 1)) (t (k₀ + 1)))
      (hint_diff ⟨k₀, by omega⟩ ⟨k₀ - 1, by omega⟩ (t (k₀ + 1)) (t k₀))]
    congr 1
    exact intervalIntegral.integral_congr fun v hv ↦ by
      rw [uIcc_of_le ht_k0m1_lt_k01.le] at hv; dsimp only [g]; rw [hxray_left v hv]
  have hmid_Z : ∫ v in (t k₀)..(t (k₀ + 1)), ((-1 : ℝ) ^ k₀ *
      (fLine hm z u ⟨k₀, by omega⟩ v - fLine hm z u ⟨k₀ + 1, by omega⟩ v)) ^ (1 + p) =
      -(∫ v in (t (k₀ + 1))..(t k₀),
        (fLine hm z u ⟨k₀, by omega⟩ v - fLine hm z u ⟨k₀ + 1, by omega⟩ v) ^ (1 + p)) := by
    have hpow : (-1 : ℝ) ^ k₀ = 1 := (Nat.even_iff.mpr hk₀_ev).neg_one_pow
    simp_rw [hpow, one_mul]; rw [intervalIntegral.integral_symm]
  have hmid_W : ∫ v in (t (k₀ + 1))..(t (k₀ + 2)), ((-1 : ℝ) ^ (k₀ + 1) *
      (fLine hm z u ⟨k₀ + 1, by omega⟩ v - fLine hm z u ⟨k₀ + 2, by omega⟩ v)) ^ (1 + p) =
      (∫ v in (t (k₀ + 1))..(t k₀),
        (fLine hm z u ⟨k₀ + 2, by omega⟩ v - fLine hm z u ⟨k₀ + 1, by omega⟩ v) ^ (1 + p)) +
      (∫ v in (t k₀)..(t (k₀ + 2)), g v) := by
    have hpow : (-1 : ℝ) ^ (k₀ + 1) = -1 := (Nat.odd_iff.mpr (by omega)).neg_one_pow
    simp_rw [hpow, neg_one_mul, neg_sub]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hint_diff ⟨k₀ + 2, by omega⟩ ⟨k₀ + 1, by omega⟩ (t (k₀ + 1)) (t k₀))
      (hint_diff ⟨k₀ + 2, by omega⟩ ⟨k₀ + 1, by omega⟩ (t k₀) (t (k₀ + 2)))]
    congr 1
    exact intervalIntegral.integral_congr fun v hv ↦ by
      rw [uIcc_of_le ht_k0_lt_k02.le] at hv; dsimp only [g]; rw [hxray_right v hv]
  -- Split total sum over Finset.range m
  let piece : ℕ → ℝ := fun k ↦ if hk : k < m then ⟪z ⟨k, hk⟩, rotRight u⟫ *
    ∫ s in (0 : ℝ)..1,
      ((1 - s) * altXrayVal z u k + s * altXrayVal z u (k + 1)) ^ (1 + p) else 0
  have hsplit_range : ∑ k ∈ Finset.range m, piece k =
      (∑ j ∈ Finset.range (k₀ - 1), piece j) +
      (piece (k₀ - 1) + piece k₀ + piece (k₀ + 1)) +
      ∑ j ∈ Finset.range (m - (k₀ + 2)), piece (k₀ + 2 + j) := by
    have hm1 : m = (k₀ + 2) + (m - (k₀ + 2)) := by omega
    have hk2 : k₀ + 2 = (k₀ - 1) + 3 := by omega
    have hsum3 : ∑ x ∈ Finset.range 3, piece (k₀ - 1 + x) =
        piece (k₀ - 1) + piece k₀ + piece (k₀ + 1) := by
      simp [Finset.sum_range_succ, show k₀ - 1 + 1 = k₀ by omega,
        show k₀ - 1 + 2 = k₀ + 1 by omega]
    conv_lhs => rw [hm1, Finset.sum_range_add]
    rw [hk2, Finset.sum_range_add, hsum3]
  have hval_altFunF : (p + 1) * volume.real K * altFunF K z p u =
      (∫ v in (t 0)..(t (k₀ - 1)), g v) + (∫ v in (t (k₀ - 1))..(t (k₀ + 1)), g v) +
      (∫ v in (t k₀)..(t (k₀ + 2)), g v) + (∫ v in (t (k₀ + 2))..(t m), g v) +
      ((∫ v in (t (k₀ + 1))..(t k₀),
          (fLine hm z u ⟨k₀, by omega⟩ v - fLine hm z u ⟨k₀ - 1, by omega⟩ v) ^ (1 + p)) -
       (∫ v in (t (k₀ + 1))..(t k₀),
          (fLine hm z u ⟨k₀, by omega⟩ v - fLine hm z u ⟨k₀ + 1, by omega⟩ v) ^ (1 + p)) +
       (∫ v in (t (k₀ + 1))..(t k₀),
          (fLine hm z u ⟨k₀ + 2, by omega⟩ v - fLine hm z u ⟨k₀ + 1, by omega⟩ v) ^ (1 + p))) := by
    rw [altFunF_eq_sum_piece_integrals hgen hnop hp1 hu_open]
    change ∑ k ∈ Finset.range m, piece k = _
    rw [hsplit_range]
    have hp_pref : ∑ j ∈ Finset.range (k₀ - 1), piece j = ∫ v in (t 0)..(t (k₀ - 1)), g v := by
      rw [← hpref_sum]
      exact Finset.sum_congr rfl fun j hj ↦ by
        have hjm : j < m := by rw [Finset.mem_range] at hj; omega
        simp only [piece, hjm, ↓reduceDIte]
        rw [hpiece_eq j hjm, (hg_std j hjm (Or.inl (Finset.mem_range.mp hj))).2]
    have hp_suff : ∑ j ∈ Finset.range (m - (k₀ + 2)), piece (k₀ + 2 + j) =
        ∫ v in (t (k₀ + 2))..(t m), g v := by
      rw [← hsuff_sum]
      exact Finset.sum_congr rfl fun j hj ↦ by
        have hjm : k₀ + 2 + j < m := by rw [Finset.mem_range] at hj; omega
        simp only [piece, hjm, ↓reduceDIte]
        rw [hpiece_eq (k₀ + 2 + j) hjm, (hg_std (k₀ + 2 + j) hjm (Or.inr (by omega))).2]
    have hp_m1 : piece (k₀ - 1) = (∫ v in (t (k₀ - 1))..(t (k₀ + 1)), g v) +
        (∫ v in (t (k₀ + 1))..(t k₀),
          (fLine hm z u ⟨k₀, by omega⟩ v - fLine hm z u ⟨k₀ - 1, by omega⟩ v) ^ (1 + p)) := by
      simp only [piece, show k₀ - 1 < m by omega, ↓reduceDIte]
      rw [hpiece_eq (k₀ - 1) (by omega)]
      have hidx : (⟨k₀ - 1 + 1, by omega⟩ : Fin (m + 1)) = ⟨k₀, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      have ht_eq : t (k₀ - 1 + 1) = t k₀ := congrArg t (by omega)
      rw [hidx, ht_eq]
      exact hmid_Y
    have hp_0 : piece k₀ = -(∫ v in (t (k₀ + 1))..(t k₀),
        (fLine hm z u ⟨k₀, by omega⟩ v - fLine hm z u ⟨k₀ + 1, by omega⟩ v) ^ (1 + p)) := by
      simp only [piece, show k₀ < m by omega, ↓reduceDIte]
      rw [hpiece_eq k₀ (by omega), hmid_Z]
    have hp_p1 : piece (k₀ + 1) = (∫ v in (t (k₀ + 1))..(t k₀),
        (fLine hm z u ⟨k₀ + 2, by omega⟩ v - fLine hm z u ⟨k₀ + 1, by omega⟩ v) ^ (1 + p)) +
        (∫ v in (t k₀)..(t (k₀ + 2)), g v) := by
      simp only [piece, show k₀ + 1 < m by omega, ↓reduceDIte]
      rw [hpiece_eq (k₀ + 1) (by omega), hmid_W]
    rw [hp_pref, hp_suff, hp_m1, hp_0, hp_p1]; ring
  -- Total X-ray integral for radialMeanNorm K p u
  have hnorm_total : (p + 1) * volume.real K * (radialMeanNorm K p u) ^ (-p) =
      (∫ v in (t 0)..(t (k₀ - 1)), g v) + (∫ v in (t (k₀ - 1))..(t (k₀ + 1)), g v) +
      (∫ v in (t (k₀ + 1))..(t k₀), g v) + (∫ v in (t k₀)..(t (k₀ + 2)), g v) +
      (∫ v in (t (k₀ + 2))..(t m), g v) := by
    have hvol_pos : 0 < (p + 1) * volume.real K :=
      mul_pos (by linarith) hgen.isConvexBody.volumeReal_pos
    have hint_nn : 0 ≤ ((p + 1) * volume.real K)⁻¹ * ∫ v : ℝ, g v :=
      mul_nonneg (inv_nonneg.mpr hvol_pos.le)
        (MeasureTheory.integral_nonneg fun v ↦ Real.rpow_nonneg
          (by rw [xrayLength_unit K hu_norm]; exact measureReal_nonneg) _)
    have hpow_eq : (radialMeanNorm K p u) ^ (-p) = ((p + 1) * volume.real K)⁻¹ * ∫ v : ℝ, g v := by
      rw [radialMeanNorm_eq_xray_integral_planar hgen.isConvexBody hp1 hp0.ne hu_norm,
        ← Real.rpow_mul hint_nn, show (-p⁻¹) * (-p) = 1 by field_simp [hp0.ne], Real.rpow_one]
    have htotal_int : ∫ v : ℝ, g v = ∫ v in (t 0)..(t m), g v := by
      have ht0_le_tm : t 0 ≤ t m := (ht_mono_lo 0 k₀ (Nat.zero_le _) le_rfl).trans
        (ht_k0_lt_k02.le.trans (ht_mono_hi (k₀ + 2) m (by omega) (by omega) le_rfl))
      rw [intervalIntegral.integral_of_le ht0_le_tm, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
      refine (MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv ↦ ?_).symm
      dsimp only [g]
      rw [xrayLength_eq_zero_of_outside_vertex_bounds hgen hu_norm ht_Icc hv,
        Real.zero_rpow (by linarith : 1 + p ≠ 0)]
    rw [hpow_eq, ← mul_assoc, mul_inv_cancel₀ hvol_pos.ne', one_mul, htotal_int]
    symm
    rw [intervalIntegral.integral_add_adjacent_intervals hpref_int hg_left,
      intervalIntegral.integral_add_adjacent_intervals (hpref_int.trans hg_left) hg_mid,
      intervalIntegral.integral_add_adjacent_intervals ((hpref_int.trans hg_left).trans hg_mid)
        hg_right,
      intervalIntegral.integral_add_adjacent_intervals
        (((hpref_int.trans hg_left).trans hg_mid).trans hg_right) hsuff_int]
  have hmid_g_eq : ∫ v in (t (k₀ + 1))..(t k₀), g v = ∫ v in (t (k₀ + 1))..(t k₀),
      (fLine hm z u ⟨k₀ + 2, by omega⟩ v - fLine hm z u ⟨k₀ - 1, by omega⟩ v) ^ (1 + p) :=
    intervalIntegral.integral_congr fun v hv ↦ by
      rw [uIcc_of_le ht_k01_lt_k0.le] at hv; dsimp only [g]; rw [hxray_mid v hv]
  rw [mul_sub, hval_altFunF, hnorm_total, hmid_g_eq]
  have hI1 := hint_diff ⟨k₀, by omega⟩ ⟨k₀ - 1, by omega⟩ (t (k₀ + 1)) (t k₀)
  have hI2 := hint_diff ⟨k₀, by omega⟩ ⟨k₀ + 1, by omega⟩ (t (k₀ + 1)) (t k₀)
  have hI3 := hint_diff ⟨k₀ + 2, by omega⟩ ⟨k₀ + 1, by omega⟩ (t (k₀ + 1)) (t k₀)
  have hI4 := hint_diff ⟨k₀ + 2, by omega⟩ ⟨k₀ - 1, by omega⟩ (t (k₀ + 1)) (t k₀)
  rw [← htk0_eq, ← htk01_eq, intervalIntegral.integral_sub ((hI1.sub hI2).add hI3) hI4,
    intervalIntegral.integral_add (hI1.sub hI2) hI3, intervalIntegral.integral_sub hI1 hI2]
  ring

/-! ### Quadratic contact bound near a parallel diagonal direction -/

/-- **Quadratic contact bound across a parallel diagonal**: under the parallel-diagonal
configuration (`2 ≤ k₀`, `k₀ + 1 < m`, `k₀` even, `z_{k₀} = λ u₀` with `λ > 0`, `u₀ ∈ altCone z`),
there exist $\delta > 0$ and $C \ge 0$ such that for every $x \in B(u_0, \delta)$ with
$\langle x, R u_0 \rangle > 0$,
$$|f_Z(x)^{-1/p} - \|x\|_{R_p K}| \le C \|x - u_0\|^2.$$ -/
theorem exists_quadratic_bound_of_flipped_mid
    {K : Set (EuclideanSpace ℝ (Fin 2))} {m k₀ : ℕ} {z : Fin m → EuclideanSpace ℝ (Fin 2)}
    (hgen : IsGeneratedBy K z) (hnop : HasNoOppositeParallelSides K)
    {p : ℝ} (hp1 : -1 < p) (hp0 : p < 0)
    (hk₀_ge2 : 2 ≤ k₀) (hk₀_lt : k₀ + 1 < m) (hk₀_ev : k₀ % 2 = 0)
    {u₀ : EuclideanSpace ℝ (Fin 2)} (hu₀ : ‖u₀‖ = 1) (hu₀_cone : u₀ ∈ altCone z)
    {lam : ℝ} (hlam : 0 < lam) (hzk0 : z ⟨k₀, by omega⟩ = lam • u₀)
    {ε : ℝ} (hε : 0 < ε)
    (hball : ∀ x ∈ ball u₀ ε, ∀ j : Fin m, j.1 ≠ k₀ → 0 < ⟪z j, rotRight x⟫) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ x ∈ ball u₀ δ, 0 < ⟪x, rotRight u₀⟫ →
      |(altFunF K z p x) ^ (-p⁻¹) - radialMeanNorm K p x| ≤ C * ‖x - u₀‖ ^ 2 := by
  have hm := hgen.two_le
  have hu₀_open : u₀ ∈ altOpenCone z := altCone_subset_altOpenCone hgen.isAlternating hu₀_cone
  -- Side denominators at u₀ for the 4 active extended sides
  have hden_u₀ : ∀ r : Fin (m + 1), 0 < ⟪altExtSide hm z r, rotRight u₀⟫ := by
    intro r
    by_cases hr0 : r.1 = 0
    · rw [show altExtSide hm z r = z ⟨0, by omega⟩ by simp [altExtSide_def, hr0]]
      exact hball u₀ (mem_ball_self hε) ⟨0, by omega⟩ (by dsimp; omega)
    · by_cases hrm : r.1 = m
      · rw [show altExtSide hm z r = z ⟨m - 1, by omega⟩ by
          simp [altExtSide_def, show m ≠ 0 by omega, hrm]]
        exact hball u₀ (mem_ball_self hε) ⟨m - 1, by omega⟩ (by dsimp; omega)
      · rw [show altExtSide hm z r = altSide z (r.1 - 1) (by omega) by
          simp [altExtSide_def, hr0, hrm]]
        exact inner_altSide_rotRight_pos_of_openCone hgen.isAlternating hu₀_open (by omega)
  let rA : Fin (m + 1) := ⟨k₀ - 1, by omega⟩
  let rB : Fin (m + 1) := ⟨k₀, by omega⟩
  let rC : Fin (m + 1) := ⟨k₀ + 1, by omega⟩
  let rD : Fin (m + 1) := ⟨k₀ + 2, by omega⟩
  let slope : Fin (m + 1) → EuclideanSpace ℝ (Fin 2) → ℝ := fun r x ↦
    ⟪altExtSide hm z r, x⟫ / ⟪altExtSide hm z r, rotRight x⟫
  let tk0Fn : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ⟪altVertex z ⟨k₀, by omega⟩, rotRight x⟫
  let baseFn : Fin (m + 1) → EuclideanSpace ℝ (Fin 2) → ℝ := fun r x ↦
    fLine hm z x r (tk0Fn x)
  have hcont_den : ∀ r : Fin (m + 1),
      Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ ⟪altExtSide hm z r, rotRight x⟫) :=
    fun r ↦ continuous_const.inner (rotRight.continuous)
  have hcont_num : ∀ r : Fin (m + 1),
      Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ ⟪altExtSide hm z r, x⟫) :=
    fun r ↦ continuous_const.inner continuous_id
  have hcont_slope : ∀ r : Fin (m + 1), ContinuousAt (slope r) u₀ := fun r ↦
    (hcont_num r).continuousAt.div (hcont_den r).continuousAt (hden_u₀ r).ne'
  have hcont_base : ∀ r : Fin (m + 1), ContinuousAt (baseFn r) u₀ := fun r ↦ by
    unfold baseFn tk0Fn
    simp only [fLine_def]
    refine ((continuous_const.inner continuous_id).continuousAt).add ?_
    refine (((continuous_const.inner rotRight.continuous).sub
      (continuous_const.inner rotRight.continuous)).continuousAt.div
      (hcont_den r).continuousAt (hden_u₀ r).ne').mul (hcont_num r).continuousAt
  -- Exact values of baseFn at u₀
  have hstep_u₀ : altVertex z ⟨k₀ + 1, by omega⟩ - altVertex z ⟨k₀, by omega⟩ = lam • u₀ :=
    (altVertex_succ_sub z (j := k₀) (by omega)).trans hzk0
  have hht_eq_u₀ : ⟪altVertex z ⟨k₀ + 1, by omega⟩, rotRight u₀⟫ = tk0Fn u₀ := by
    have h0 : ⟪altVertex z ⟨k₀ + 1, by omega⟩ - altVertex z ⟨k₀, by omega⟩, rotRight u₀⟫ = 0 := by
      rw [hstep_u₀, real_inner_smul_left, real_inner_comm, inner_rotRight_self, mul_zero]
    rw [inner_sub_left] at h0; dsimp only [tk0Fn]; linarith
  have hdiff_u_u₀ : ⟪altVertex z ⟨k₀ + 1, by omega⟩, u₀⟫ - ⟪altVertex z ⟨k₀, by omega⟩, u₀⟫ =
      lam := by
    rw [← inner_sub_left, hstep_u₀, real_inner_smul_left, real_inner_self_eq_norm_sq, hu₀,
      one_pow, mul_one]
  have hbase_rA : baseFn rA u₀ = ⟪altVertex z ⟨k₀, by omega⟩, u₀⟫ := by
    have h := fLine_at_end hm (r := rA) (hden_u₀ rA).ne'
    have hend : fEndIdx m rA = ⟨k₀, by omega⟩ := by
      simp only [fEndIdx_def, rA, show k₀ - 1 ≠ m by omega, ↓reduceDIte]
      exact Fin.ext (by dsimp; omega)
    rwa [hend] at h
  have hbase_rC : baseFn rC u₀ = ⟪altVertex z ⟨k₀, by omega⟩, u₀⟫ := by
    have h := fLine_at_start hm z u₀ rC
    have hst : fStartIdx m rC = ⟨k₀, by omega⟩ := by simp [fStartIdx_def, rC]
    rwa [hst] at h
  have hbase_rB : baseFn rB u₀ = ⟪altVertex z ⟨k₀ + 1, by omega⟩, u₀⟫ := by
    have h := fLine_at_end hm (r := rB) (hden_u₀ rB).ne'
    have hend : fEndIdx m rB = ⟨k₀ + 1, by omega⟩ := by
      simp only [fEndIdx_def, rB, show k₀ ≠ m by omega, ↓reduceDIte]
    rw [hend, hht_eq_u₀] at h; exact h
  have hbase_rD : baseFn rD u₀ = ⟪altVertex z ⟨k₀ + 1, by omega⟩, u₀⟫ := by
    have h := fLine_at_start hm z u₀ rD
    have hst : fStartIdx m rD = ⟨k₀ + 1, by omega⟩ := by simp [fStartIdx_def, rD]
    rw [hst, hht_eq_u₀] at h; exact h
  -- Continuity of altFunF and radialMeanNorm ^ (-p) at u₀
  set v₀ : ℝ := altFunF K z p u₀
  have hv₀_pos : 0 < v₀ := altFunF_pos_of_mem_altCone hgen hnop hp1 hu₀_cone
  have hnorm_u₀_eq : (radialMeanNorm K p u₀) ^ (-p) = v₀ := by
    rw [radialMeanNorm_eq_altFunF hgen hnop hp1 hp0.ne hu₀_cone, ← Real.rpow_mul hv₀_pos.le,
      show (-p⁻¹) * (-p) = 1 by field_simp [hp0.ne], Real.rpow_one]
  have hcont_f : ContinuousAt (altFunF K z p) u₀ :=
    (contDiffOn_altFunF K z p).continuousOn.continuousAt
      ((isOpen_altOpenCone hm z).mem_nhds hu₀_open)
  have hcont_nr : ContinuousAt (fun x ↦ (radialMeanNorm K p x) ^ (-p)) u₀ :=
    (Real.continuousAt_rpow_const _ (-p)
      (Or.inl (radialMeanNorm_pos hgen.isConvexBody hp1 (by intro h; simp [h] at hu₀)).ne')).comp
      (continuous_radialMeanNorm hgen.isConvexBody hp1).continuousAt
  -- Combine all neighborhood conditions near u₀ via Metric.eventually_nhds_iff_ball
  set M : ℝ := max (|slope rA u₀|) (max (|slope rB u₀|) (max (|slope rC u₀|) (|slope rD u₀|))) + 1
  have hM_pos : 0 < M := by positivity
  have hev_open : ∀ᶠ u in 𝓝 u₀, u ∈ altOpenCone z :=
    (isOpen_altOpenCone hm z).mem_nhds hu₀_open
  have hev_slope : ∀ r : Fin (m + 1), |slope r u₀| < M → ∀ᶠ u in 𝓝 u₀, |slope r u| ≤ M :=
    fun r hlt ↦ ((hcont_slope r).abs.eventually (gt_mem_nhds hlt)).mono fun _ hu ↦ hu.le
  have hev_diff : ∀ r₁ r₂ : Fin (m + 1), baseFn r₁ u₀ - baseFn r₂ u₀ = lam →
      ∀ᶠ u in 𝓝 u₀, 3 * lam / 4 ≤ baseFn r₁ u - baseFn r₂ u := fun r₁ r₂ heq ↦
    (((hcont_base r₁).sub (hcont_base r₂)).eventually
      (lt_mem_nhds (by change 3 * lam / 4 < baseFn r₁ u₀ - baseFn r₂ u₀; rw [heq]; linarith))).mono
      fun _ hu ↦ hu.le
  have hev_f : ∀ᶠ u in 𝓝 u₀, altFunF K z p u ∈ Icc (v₀ / 2) (2 * v₀) :=
    (hcont_f.eventually (Ioo_mem_nhds (by linarith) (by linarith))).mono fun _ hu ↦
      ⟨hu.1.le, hu.2.le⟩
  have hev_nr : ∀ᶠ u in 𝓝 u₀, (radialMeanNorm K p u) ^ (-p) ∈ Icc (v₀ / 2) (2 * v₀) :=
    (hcont_nr.eventually (Ioo_mem_nhds
      (by change v₀ / 2 < (radialMeanNorm K p u₀) ^ (-p); rw [hnorm_u₀_eq]; linarith)
      (by change (radialMeanNorm K p u₀) ^ (-p) < 2 * v₀; rw [hnorm_u₀_eq]; linarith))).mono
      fun _ hu ↦ ⟨hu.1.le, hu.2.le⟩
  have hev_all : ∀ᶠ u in 𝓝 u₀,
      u ∈ altOpenCone z ∧
      |slope rA u| ≤ M ∧ |slope rB u| ≤ M ∧ |slope rC u| ≤ M ∧ |slope rD u| ≤ M ∧
      3 * lam / 4 ≤ baseFn rB u - baseFn rA u ∧
      3 * lam / 4 ≤ baseFn rB u - baseFn rC u ∧
      3 * lam / 4 ≤ baseFn rD u - baseFn rC u ∧
      3 * lam / 4 ≤ baseFn rD u - baseFn rA u ∧
      altFunF K z p u ∈ Icc (v₀ / 2) (2 * v₀) ∧
      (radialMeanNorm K p u) ^ (-p) ∈ Icc (v₀ / 2) (2 * v₀) := by
    have hM_A : |slope rA u₀| < M :=
      lt_add_of_le_of_pos (le_max_left _ _) one_pos
    have hM_B : |slope rB u₀| < M :=
      lt_add_of_le_of_pos (by simp [le_max_iff]) one_pos
    have hM_C : |slope rC u₀| < M :=
      lt_add_of_le_of_pos (by simp [le_max_iff]) one_pos
    have hM_D : |slope rD u₀| < M :=
      lt_add_of_le_of_pos (by simp [le_max_iff]) one_pos
    refine hev_open.and ((hev_slope rA hM_A).and ((hev_slope rB hM_B).and
      ((hev_slope rC hM_C).and ((hev_slope rD hM_D).and
      ((hev_diff rB rA (by rw [hbase_rB, hbase_rA, hdiff_u_u₀])).and
      ((hev_diff rB rC (by rw [hbase_rB, hbase_rC, hdiff_u_u₀])).and
      ((hev_diff rD rC (by rw [hbase_rD, hbase_rC, hdiff_u_u₀])).and
      ((hev_diff rD rA (by rw [hbase_rD, hbase_rA, hdiff_u_u₀])).and
      (hev_f.and hev_nr)))))))))
  obtain ⟨r₀, hr₀_pos, hr₀_ball⟩ := Metric.eventually_nhds_iff_ball.mp hev_all
  set r₁ : ℝ := min (min r₀ ε) (min (1 / 2) (1 / (8 * M)))
  have hr₁_pos : 0 < r₁ := lt_min (lt_min hr₀_pos hε) (lt_min (by norm_num) (by positivity))
  set δ : ℝ := r₁ / 4
  have hδ_pos : 0 < δ := by positivity
  -- Constants for Lipschitz bounds
  set Lp : ℝ := (1 + p) * (lam / 2) ^ p
  have hLp_pos : 0 < Lp := mul_pos (by linarith) (Real.rpow_pos_of_pos (half_pos hlam) p)
  have hvol_pos : 0 < (p + 1) * volume.real K :=
    mul_pos (by linarith) hgen.isConvexBody.volumeReal_pos
  have hexp_pos : (0 : ℝ) < -p⁻¹ := neg_pos.mpr (inv_lt_zero.mpr hp0)
  set Lpow : ℝ := (-p⁻¹) * max ((v₀ / 2) ^ (-p⁻¹ - 1)) ((2 * v₀) ^ (-p⁻¹ - 1))
  have hLpow_nn : 0 ≤ Lpow := mul_nonneg hexp_pos.le
    (le_max_of_le_left (Real.rpow_pos_of_pos (half_pos hv₀_pos) _).le)
  set C_unit : ℝ := Lpow * (4 * Lp * M * lam ^ 2 / ((p + 1) * volume.real K))
  have hC_unit_nn : 0 ≤ C_unit := mul_nonneg hLpow_nn (div_nonneg (by positivity) hvol_pos.le)
  refine ⟨δ, hδ_pos, 24 * C_unit, by linarith, fun x hx hpos_rot ↦ ?_⟩
  rw [mem_ball, dist_eq_norm] at hx
  have hδ_le_half : δ ≤ 1 / 8 := by
    have : r₁ ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
    dsimp only [δ]; linarith
  have hnx_lo : 1 / 2 ≤ ‖x‖ := by
    have h1 : |‖x‖ - ‖u₀‖| ≤ ‖x - u₀‖ := abs_norm_sub_norm_le x u₀
    rw [hu₀] at h1; linarith [(abs_le.mp h1).1]
  have hnx_hi : ‖x‖ ≤ 3 / 2 := by
    have h1 : |‖x‖ - ‖u₀‖| ≤ ‖x - u₀‖ := abs_norm_sub_norm_le x u₀
    rw [hu₀] at h1; linarith [(abs_le.mp h1).2]
  have hnx_pos : 0 < ‖x‖ := by linarith
  set u : EuclideanSpace ℝ (Fin 2) := ‖x‖⁻¹ • x
  have hu_norm : ‖u‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnx_pos.ne']
  have hu_dist : ‖u - u₀‖ ≤ 4 * ‖x - u₀‖ := by
    have hdiff : u - u₀ = ‖x‖⁻¹ • ((x - u₀) + (1 - ‖x‖) • u₀) := by
      dsimp only [u]
      rw [smul_add, smul_sub, smul_smul,
        show ‖x‖⁻¹ * (1 - ‖x‖) = ‖x‖⁻¹ - 1 by field_simp [hnx_pos.ne']]
      module
    have h1 : |1 - ‖x‖| ≤ ‖x - u₀‖ := by
      rw [abs_sub_comm]; simpa [hu₀] using abs_norm_sub_norm_le x u₀
    rw [hdiff, norm_smul, norm_inv, norm_norm]
    calc ‖x‖⁻¹ * ‖(x - u₀) + (1 - ‖x‖) • u₀‖
        ≤ ‖x‖⁻¹ * (‖x - u₀‖ + ‖(1 - ‖x‖) • u₀‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) (inv_nonneg.mpr hnx_pos.le)
      _ = ‖x‖⁻¹ * (‖x - u₀‖ + |1 - ‖x‖|) := by rw [norm_smul, Real.norm_eq_abs, hu₀, mul_one]
      _ ≤ 2 * (‖x - u₀‖ + ‖x - u₀‖) := by
          have hinv : ‖x‖⁻¹ ≤ 2 := by
            rw [inv_le_comm₀ hnx_pos (by norm_num)]; linarith
          have hsum : ‖x - u₀‖ + |1 - ‖x‖| ≤ ‖x - u₀‖ + ‖x - u₀‖ := by linarith
          exact mul_le_mul hinv hsum (by positivity) (by norm_num)
      _ = 4 * ‖x - u₀‖ := by ring
  have hu_r1 : ‖u - u₀‖ < r₁ := lt_of_le_of_lt hu_dist (by dsimp only [δ] at hx; linarith)
  have hu_r0 : u ∈ ball u₀ r₀ := by
    rw [mem_ball, dist_eq_norm]
    exact hu_r1.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hu_eps : u ∈ ball u₀ ε := by
    rw [mem_ball, dist_eq_norm]
    exact hu_r1.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  obtain ⟨hu_open, hsA, hsB, hsC, hsD, hBA, hBC, hDC, hDA, hf_Icc, hnr_Icc⟩ := hr₀_ball u hu_r0
  have hu_rot_pos : 0 < ⟪u, rotRight u₀⟫ := by
    dsimp only [u]; rw [real_inner_smul_left]; exact mul_pos (inv_pos.mpr hnx_pos) hpos_rot
  have hu_rot_le : ⟪u, rotRight u₀⟫ ≤ ‖u - u₀‖ := by
    have h0 : ⟪u₀, rotRight u₀⟫ = 0 := by rw [real_inner_comm, inner_rotRight_self]
    rw [show ⟪u, rotRight u₀⟫ = ⟪u - u₀, rotRight u₀⟫ by rw [inner_sub_left, h0, sub_zero]]
    calc ⟪u - u₀, rotRight u₀⟫ ≤ |⟪u - u₀, rotRight u₀⟫| := le_abs_self _
      _ ≤ ‖u - u₀‖ * ‖rotRight u₀‖ := abs_real_inner_le_norm _ _
      _ = ‖u - u₀‖ := by rw [norm_rotRight, hu₀, mul_one]
  have hrot_anti : ⟪u₀, rotRight u⟫ = -⟪u, rotRight u₀⟫ := by
    have hrl : rotLeft u₀ = -rotRight u₀ := by rw [rotRight_eq_neg_rotLeft, neg_neg]
    rw [real_inner_comm, inner_rotRight_left, hrl, inner_neg_right]
  have hzk0_neg : ⟪z ⟨k₀, by omega⟩, rotRight u⟫ < 0 := by
    rw [hzk0, real_inner_smul_left, hrot_anti]
    nlinarith [mul_pos hlam hu_rot_pos]
  have hΔ_eq : ⟪altVertex z ⟨k₀, by omega⟩, rotRight u⟫ -
      ⟪altVertex z ⟨k₀ + 1, by omega⟩, rotRight u⟫ = lam * ⟪u, rotRight u₀⟫ := by
    have hsub := altVertex_succ_sub z (j := k₀) (by omega)
    rw [← inner_sub_left, ← neg_sub, inner_neg_left, hsub, hzk0, real_inner_smul_left, hrot_anti]
    ring
  set tk0 := ⟪altVertex z ⟨k₀, by omega⟩, rotRight u⟫
  set tk01 := ⟪altVertex z ⟨k₀ + 1, by omega⟩, rotRight u⟫
  have hΔ_pos : 0 < tk0 - tk01 := by rw [hΔ_eq]; exact mul_pos hlam hu_rot_pos
  have hΔ_le : tk0 - tk01 ≤ lam * ‖u - u₀‖ := by
    rw [hΔ_eq]; exact mul_le_mul_of_nonneg_left hu_rot_le hlam.le
  have hΔ_small : 2 * M * (tk0 - tk01) ≤ lam / 4 := by
    have hr1_M : r₁ ≤ 1 / (8 * M) := (min_le_right _ _).trans (min_le_right _ _)
    have h1 : 2 * M * r₁ ≤ 1 / 4 :=
      (mul_le_mul_of_nonneg_left hr1_M (by positivity)).trans_eq (by field_simp [hM_pos.ne']; ring)
    have h2 : tk0 - tk01 ≤ lam * r₁ := hΔ_le.trans (mul_le_mul_of_nonneg_left hu_r1.le hlam.le)
    calc 2 * M * (tk0 - tk01) ≤ 2 * M * (lam * r₁) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = lam * (2 * M * r₁) := by ring
      _ ≤ lam * (1 / 4) := mul_le_mul_of_nonneg_left h1 hlam.le
      _ = lam / 4 := by ring
  -- Step 1: exact residual integral at unit vector u
  have hresid := altFunF_sub_radialMeanNorm_rpow_eq_mid_integral hgen hnop hp1 hp0 hk₀_ge2 hk₀_lt
    hk₀_ev hu_norm hu_open hzk0_neg (hball u hu_eps)
  dsimp only at hresid
  -- Helper: fLine r v = baseFn r u + (v - tk0) * slope r u
  have hfLine_shift : ∀ (r : Fin (m + 1)) (v : ℝ),
      fLine hm z u r v = baseFn r u + (v - tk0) * slope r u := fun r v ↦ by
    dsimp only [baseFn, slope, tk0Fn, tk0]; rw [fLine_def, fLine_def]; ring
  -- Helper: baseFn rC u = baseFn rA u = ⟪altVertex z k₀, u⟫
  have hbase_CA_u : baseFn rC u = baseFn rA u := by
    have hdenA : ⟪altExtSide hm z rA, rotRight u⟫ ≠ 0 := by
      rw [show altExtSide hm z rA = altSide z (k₀ - 2) (by omega) by
        simp [altExtSide_def, rA, show k₀ - 1 ≠ 0 by omega, show k₀ - 1 ≠ m by omega,
          show k₀ - 1 - 1 = k₀ - 2 by omega]]
      exact (inner_altSide_rotRight_pos_of_openCone hgen.isAlternating hu_open (by omega)).ne'
    have hA := fLine_at_end hm (x := u) (r := rA) hdenA
    have hendA : fEndIdx m rA = ⟨k₀, by omega⟩ := by
      simp only [fEndIdx_def, rA, show k₀ - 1 ≠ m by omega, ↓reduceDIte]
      exact Fin.ext (by dsimp; omega)
    have hC := fLine_at_start hm z u rC
    have hstC : fStartIdx m rC = ⟨k₀, by omega⟩ := by simp [fStartIdx_def, rC]
    rw [hendA] at hA; rw [hstC] at hC
    exact hC.trans hA.symm
  -- Pointwise bound on the integrand for v ∈ Icc tk01 tk0
  have hintegrand_bd : ∀ v ∈ Icc tk01 tk0,
      |(fLine hm z u rB v - fLine hm z u rA v) ^ (1 + p) -
       (fLine hm z u rB v - fLine hm z u rC v) ^ (1 + p) +
       (fLine hm z u rD v - fLine hm z u rC v) ^ (1 + p) -
       (fLine hm z u rD v - fLine hm z u rA v) ^ (1 + p)| ≤
      4 * Lp * M * (tk0 - tk01) := by
    intro v hv
    have hv_dist : |v - tk0| ≤ tk0 - tk01 := by
      rw [abs_of_nonpos (sub_nonpos.mpr hv.2)]; linarith [hv.1]
    have hlower : ∀ (r₁ r₂ : Fin (m + 1)),
        3 * lam / 4 ≤ baseFn r₁ u - baseFn r₂ u → |slope r₁ u| ≤ M → |slope r₂ u| ≤ M →
        lam / 2 ≤ fLine hm z u r₁ v - fLine hm z u r₂ v := by
      intro r₁ r₂ hbase hs1 hs2
      rw [hfLine_shift r₁ v, hfLine_shift r₂ v]
      have hsub_eq : (baseFn r₁ u + (v - tk0) * slope r₁ u) -
          (baseFn r₂ u + (v - tk0) * slope r₂ u) =
          (baseFn r₁ u - baseFn r₂ u) + (v - tk0) * (slope r₁ u - slope r₂ u) := by ring
      rw [hsub_eq]
      have habs : |(v - tk0) * (slope r₁ u - slope r₂ u)| ≤ 2 * M * (tk0 - tk01) := by
        rw [abs_mul]
        have hsd : |slope r₁ u - slope r₂ u| ≤ 2 * M := by
          calc |slope r₁ u - slope r₂ u| ≤ |slope r₁ u| + |slope r₂ u| := abs_sub _ _
            _ ≤ M + M := add_le_add hs1 hs2
            _ = 2 * M := by ring
        calc |v - tk0| * |slope r₁ u - slope r₂ u|
            ≤ (tk0 - tk01) * (2 * M) := mul_le_mul hv_dist hsd (abs_nonneg _) hΔ_pos.le
          _ = 2 * M * (tk0 - tk01) := by ring
      linarith [(abs_le.mp habs).1]
    have hY_ge : lam / 2 ≤ fLine hm z u rB v - fLine hm z u rA v := hlower rB rA hBA hsB hsA
    have hZ_ge : lam / 2 ≤ fLine hm z u rB v - fLine hm z u rC v := hlower rB rC hBC hsB hsC
    have hW_ge : lam / 2 ≤ fLine hm z u rD v - fLine hm z u rC v := hlower rD rC hDC hsD hsC
    have hX_ge : lam / 2 ≤ fLine hm z u rD v - fLine hm z u rA v := hlower rD rA hDA hsD hsA
    have hCA_bd : |fLine hm z u rC v - fLine hm z u rA v| ≤ 2 * M * (tk0 - tk01) := by
      rw [hfLine_shift rC v, hfLine_shift rA v, hbase_CA_u,
        show (baseFn rA u + (v - tk0) * slope rC u) - (baseFn rA u + (v - tk0) * slope rA u) =
          (v - tk0) * (slope rC u - slope rA u) by ring, abs_mul]
      have hsd : |slope rC u - slope rA u| ≤ 2 * M := by
        calc |slope rC u - slope rA u| ≤ |slope rC u| + |slope rA u| := abs_sub _ _
          _ ≤ M + M := add_le_add hsC hsA
          _ = 2 * M := by ring
      calc |v - tk0| * |slope rC u - slope rA u|
          ≤ (tk0 - tk01) * (2 * M) := mul_le_mul hv_dist hsd (abs_nonneg _) hΔ_pos.le
        _ = 2 * M * (tk0 - tk01) := by ring
    have h1 := abs_rpow_sub_le_of_ge (q := 1 + p) (by linarith) (by linarith) (half_pos hlam)
      hY_ge hZ_ge
    have h2 := abs_rpow_sub_le_of_ge (q := 1 + p) (by linarith) (by linarith) (half_pos hlam)
      hW_ge hX_ge
    have hexp : 1 + p - 1 = p := by ring
    rw [hexp] at h1 h2
    have hd1 : (fLine hm z u rB v - fLine hm z u rA v) - (fLine hm z u rB v - fLine hm z u rC v) =
        fLine hm z u rC v - fLine hm z u rA v := by ring
    have hd2 : (fLine hm z u rD v - fLine hm z u rC v) - (fLine hm z u rD v - fLine hm z u rA v) =
        -(fLine hm z u rC v - fLine hm z u rA v) := by ring
    rw [hd1] at h1; rw [hd2, abs_neg] at h2
    have htri : |(fLine hm z u rB v - fLine hm z u rA v) ^ (1 + p) -
        (fLine hm z u rB v - fLine hm z u rC v) ^ (1 + p) +
        (fLine hm z u rD v - fLine hm z u rC v) ^ (1 + p) -
        (fLine hm z u rD v - fLine hm z u rA v) ^ (1 + p)| ≤
        |(fLine hm z u rB v - fLine hm z u rA v) ^ (1 + p) -
          (fLine hm z u rB v - fLine hm z u rC v) ^ (1 + p)| +
        |(fLine hm z u rD v - fLine hm z u rC v) ^ (1 + p) -
          (fLine hm z u rD v - fLine hm z u rA v) ^ (1 + p)| := by
      have hre : ∀ a b c d : ℝ, a - b + c - d = (a - b) + (c - d) := fun _ _ _ _ ↦ by ring
      rw [hre]; exact abs_add_le _ _
    have hLp1 : (1 + p) * (lam / 2) ^ p * |fLine hm z u rC v - fLine hm z u rA v| ≤
        2 * Lp * M * (tk0 - tk01) := by
      calc (1 + p) * (lam / 2) ^ p * |fLine hm z u rC v - fLine hm z u rA v|
          = Lp * |fLine hm z u rC v - fLine hm z u rA v| := rfl
        _ ≤ Lp * (2 * M * (tk0 - tk01)) := mul_le_mul_of_nonneg_left hCA_bd hLp_pos.le
        _ = 2 * Lp * M * (tk0 - tk01) := by ring
    linarith
  -- Step 2: bound the residual integral at unit vector u
  have hresid_bd : |(p + 1) * volume.real K * (altFunF K z p u - (radialMeanNorm K p u) ^ (-p))| ≤
      4 * Lp * M * lam ^ 2 * ‖u - u₀‖ ^ 2 := by
    rw [hresid]
    have hnorm_int := intervalIntegral.norm_integral_le_of_norm_le_const (a := tk01) (b := tk0)
      (C := 4 * Lp * M * (tk0 - tk01))
      (f := fun v ↦
        (fLine hm z u rB v - fLine hm z u rA v) ^ (1 + p) -
        (fLine hm z u rB v - fLine hm z u rC v) ^ (1 + p) +
        (fLine hm z u rD v - fLine hm z u rC v) ^ (1 + p) -
        (fLine hm z u rD v - fLine hm z u rA v) ^ (1 + p))
      fun v hv ↦ by
        rw [uIoc_of_le (sub_pos.mp hΔ_pos).le] at hv
        simpa [Real.norm_eq_abs] using hintegrand_bd v (Ioc_subset_Icc_self hv)
    rw [Real.norm_eq_abs, abs_of_pos hΔ_pos] at hnorm_int
    calc _ ≤ 4 * Lp * M * (tk0 - tk01) * (tk0 - tk01) := hnorm_int
      _ = 4 * Lp * M * (tk0 - tk01) ^ 2 := by ring
      _ ≤ 4 * Lp * M * (lam * ‖u - u₀‖) ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact pow_le_pow_left₀ hΔ_pos.le hΔ_le 2
      _ = 4 * Lp * M * lam ^ 2 * ‖u - u₀‖ ^ 2 := by ring
  -- Step 3: apply MVT for s ↦ s ^ (-p⁻¹) on [v₀ / 2, 2 * v₀]
  have hf_sub_bd : |altFunF K z p u - (radialMeanNorm K p u) ^ (-p)| ≤
      (4 * Lp * M * lam ^ 2 / ((p + 1) * volume.real K)) * ‖u - u₀‖ ^ 2 := by
    rw [abs_mul, abs_of_pos hvol_pos] at hresid_bd
    rw [div_mul_eq_mul_div, le_div_iff₀' hvol_pos]; exact hresid_bd
  have hunit_bd : |(altFunF K z p u) ^ (-p⁻¹) - radialMeanNorm K p u| ≤
      C_unit * ‖u - u₀‖ ^ 2 := by
    have hu_ne : u ≠ 0 := fun h ↦ by simp [h] at hu_norm
    have hrad_eq : ((radialMeanNorm K p u) ^ (-p)) ^ (-p⁻¹) = radialMeanNorm K p u := by
      rw [← Real.rpow_mul (radialMeanNorm_pos hgen.isConvexBody hp1 hu_ne).le,
        show (-p) * (-p⁻¹) = 1 by field_simp [hp0.ne], Real.rpow_one]
    rw [← hrad_eq]
    calc |(altFunF K z p u) ^ (-p⁻¹) - ((radialMeanNorm K p u) ^ (-p)) ^ (-p⁻¹)|
        ≤ Lpow * |altFunF K z p u - (radialMeanNorm K p u) ^ (-p)| :=
          abs_rpow_sub_le_on_Icc hexp_pos (half_pos hv₀_pos) hf_Icc hnr_Icc
      _ ≤ Lpow * ((4 * Lp * M * lam ^ 2 / ((p + 1) * volume.real K)) * ‖u - u₀‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hf_sub_bd hLpow_nn
      _ = C_unit * ‖u - u₀‖ ^ 2 := by dsimp only [C_unit]; ring
  -- Step 4: rescale from u to x via 1-homogeneity
  have hx_eq : x = ‖x‖ • u := by simp [u, smul_smul, mul_inv_cancel₀ hnx_pos.ne']
  have hf_u_nn : 0 ≤ altFunF K z p u := (half_pos hv₀_pos).le.trans hf_Icc.1
  calc |(altFunF K z p x) ^ (-p⁻¹) - radialMeanNorm K p x|
      = |‖x‖ * (altFunF K z p u) ^ (-p⁻¹) - ‖x‖ * radialMeanNorm K p u| := by
        conv_lhs => rw [hx_eq, altFunF_rpow_smul_pos K hp0.ne hnx_pos hu_open hf_u_nn,
          radialMeanNorm_smul_pos K hp0.ne hnx_pos u]
    _ = ‖x‖ * |(altFunF K z p u) ^ (-p⁻¹) - radialMeanNorm K p u| := by
        rw [← mul_sub, abs_mul, abs_of_pos hnx_pos]
    _ ≤ (3 / 2) * (C_unit * ‖u - u₀‖ ^ 2) :=
        mul_le_mul hnx_hi hunit_bd (abs_nonneg _) (by positivity)
    _ ≤ (3 / 2) * (C_unit * (4 * ‖x - u₀‖) ^ 2) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hC_unit_nn) (by norm_num)
        exact pow_le_pow_left₀ (norm_nonneg _) hu_dist 2
    _ = 24 * C_unit * ‖x - u₀‖ ^ 2 := by ring

end FlippedDiagonal

end Papers.arxiv_2412_01475
