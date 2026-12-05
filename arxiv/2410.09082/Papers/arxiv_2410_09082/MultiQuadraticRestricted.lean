module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abderrahman Baza, Mohamed Rossafi, Mohammed
   Mouniane, "Hyperstability of some functional equations in modular spaces", arXiv:2410.09082,
   https://arxiv.org/abs/2410.09082. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_09082.Quadratic
public import Papers.arxiv_2410_09082.MultiQuadratic
public import Papers.arxiv_2410_09082.QuadraticToMultiQuadratic
public import Papers.arxiv_2410_09082.MultiQuadraticProbe

/-!
# Restricted-Domain Power-Product Hyperstability for $m$-Dimensional Quadratic Equations

Formalization of the restricted-domain (`E \ {0}`) cases of Corollary 3 and
Corollary 4 (line 605) of Baza, Rossafi, and Mouniane (`arXiv:2410.09082`), showing that when
`∃ w ∈ E, w ≠ 0` and the power-product bound
`ρ (multiQuadraticDefect m f x) ≤ θ * ∏ i, ‖x i‖ ^ p` (`p < 0`) holds for all tuples
`x₁, ..., x_m ∈ E \ {0}`, the $m$-dimensional quadratic functional equation `\eqref{eqnd}` holds
across **all** of `E` (including `0` and repeated entries).

## Main declarations

* `Papers.arxiv_2410_09082.hyperstability_multi_quadratic_rpow_ne_zero`: restricted-domain
  (`E \ {0}`) version of Corollary 3 (`\label{eq1cor1}` of `arXiv:2410.09082`) in a convex modular
  space with the $\Delta_2$-condition.
* `Papers.arxiv_2410_09082.hyperstability_multi_quadratic_banach_rpow_ne_zero`: restricted-domain
  (`E \ {0}`) version of Corollary 4 (line 605 of `arXiv:2410.09082`) in a normed/Banach space.

## Formalization Notes

* In Corollary 3 (`\label{eq1cor1}`, line 521) and Corollary 4 (line 610), the source assumes the
  power-product bound on `E \ {0}` (written `X \ {0}` in line 610) while concluding `\eqref{eqnd}`
  on all of `E`. When `E = {0}` (`E \ {0} = ∅`), the bound is vacuous and `f 0 ≠ 0` violates
  `\eqref{eqnd}` at `(0, ..., 0)`; assuming `∃ w ∈ E, w ≠ 0` eliminates this degenerate case and
  forces `f 0 = 0` and `IsMultiQuadraticOn m E f`. See `README.md#formalization-notes`.
-/

@[expose] public section

open Filter Finset Function Set
open NormedSpace
open scoped Topology

namespace Papers.arxiv_2410_09082

section MultiQuadraticRestricted
/-- **Corollary 3** (`\label{eq1cor1}` of `arXiv:2410.09082`, restricted domain `E \ {0}`):
hyperstability of the $m$-dimensional quadratic functional equation (`2 ≤ m`) in a convex modular
space under the power-product control `θ * ∏ i, ‖x i‖ ^ p` (`p < 0`) for `x₁, ..., x_m ∈ E \ {0}`,
assuming `∃ w ∈ E, w ≠ 0`. -/
theorem hyperstability_multi_quadratic_rpow_ne_zero {𝕜 𝕜' X Y : Type*} [RCLike 𝕜] [RCLike 𝕜']
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [AddCommGroup Y] [Module 𝕜' Y] {E : Set X}
    (hE : IsSymmetricLinearClosed 𝕜 E) (hE_ne : ∃ w ∈ E, w ≠ 0) {ρ : Y → ℝ}
    (hρ : IsConvexModular 𝕜' ρ) {τ : ℝ} (hΔ : HasDeltaCondition 𝕜' ρ 2 τ) {m : ℕ}
    (hm : 2 ≤ m) {θ p : ℝ} (hp : p < 0) {f : X → Y}
    (hf : ∀ x : Fin m → X, (∀ i : Fin m, x i ∈ E ∧ x i ≠ 0) →
      ρ (multiQuadraticDefect m f x) ≤ θ * ∏ i : Fin m, ‖x i‖ ^ p) :
    IsMultiQuadraticOn m E f := by
  by_cases hm2 : m = 2
  · subst hm2
    have hq_bound : ∀ x ∈ E, x ≠ 0 → ∀ y ∈ E, y ≠ 0 →
        ρ (quadraticDefect f x y) ≤ θ * ‖x‖ ^ p * ‖y‖ ^ p := by
      intro x hx hx0 y hy hy0
      let tup : Fin 2 → X := fun i ↦ if i.1 = 0 then x else y
      have htup_mem : ∀ i : Fin 2, tup i ∈ E ∧ tup i ≠ 0 := by
        intro i
        fin_cases i <;> simp [tup, hx, hx0, hy, hy0]
      have hsp2 : strictPairs 2 = {(⟨0, by omega⟩, ⟨1, by omega⟩)} := by
        ext ⟨i, j⟩
        fin_cases i <;> fin_cases j <;> simp
      have hdef_eq : multiQuadraticDefect 2 f tup = quadraticDefect f x y := by
        rw [multiQuadraticDefect_def, quadraticDefect_def, Fin.sum_univ_two, Fin.sum_univ_two,
          hsp2, Finset.sum_singleton]
        simp only [tup, Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero]
        abel
      have hprod_eq : θ * ∏ i : Fin 2, ‖tup i‖ ^ p = θ * ‖x‖ ^ p * ‖y‖ ^ p := by
        rw [Fin.prod_univ_two]
        simp only [tup, Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero]
        ring
      rw [← hdef_eq, ← hprod_eq]
      exact hf tup htup_mem
    let : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
    have hquad := hyperstability_quadratic_rpow hE hE_ne hρ hΔ (add_neg hp hp) hq_bound
    exact isMultiQuadraticOn_of_isQuadraticOn (𝕜' := 𝕜') hE hquad 2
  · have hm3 : 3 ≤ m := by omega
    set c : Y := shiftConst 𝕜' m f
    have hS_tendsto : ∀ z ∈ E, z ≠ 0 →
        Tendsto (fun n : ℕ ↦ ρ (multiApproxR 𝕜' m f n z - (f z - c))) atTop (nhds 0) := by
      intro z hz hz0
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (tendsto_rpow_probeTuple_res (𝕜 := 𝕜) (θ := θ) hm hp hz0)
        (Eventually.of_forall fun _ ↦ hρ.nonneg _) ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      rw [multiApproxR_sub_self hm f n z]
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      have h1m : ‖((1 / (m : ℝ) : ℝ) : 𝕜')‖ ≤ 1 := by
        rw [RCLike.norm_ofReal, abs_of_pos (div_pos zero_lt_one hm_pos), div_le_one hm_pos]
        exact_mod_cast (by omega : 1 ≤ m)
      have hprobe_mem : ∀ i : Fin m, multiProbeTuple m n z i ∈ E ∧ multiProbeTuple m n z i ≠ 0 := by
        intro i
        rw [multiProbeTuple_apply]
        split_ifs with hi0
        · exact ⟨hz, hz0⟩
        · refine ⟨hE.nsmul_mem n hz, ?_⟩
          rw [← Nat.cast_smul_eq_nsmul 𝕜 n]
          exact smul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hz0
      calc
        ρ (((1 / (m : ℝ) : ℝ) : 𝕜') • multiQuadraticDefect m f (multiProbeTuple m n z))
          ≤ ρ (multiQuadraticDefect m f (multiProbeTuple m n z)) :=
              hρ.toIsModular.smul_le_of_norm_le_one h1m _
        _ ≤ θ * ∏ i : Fin m, ‖multiProbeTuple m n z i‖ ^ p := hf _ hprobe_mem
    have hdef_nz : ∀ (y : Fin m → X), (∀ i : Fin m, y i ∈ E) → (∀ i : Fin m, y i ≠ 0) →
        ∑ i : Fin m, y i ≠ 0 → (∀ p ∈ strictPairs m, y p.1 - y p.2 ≠ 0) →
        multiQuadraticDefect m f y =
          ((1 + (strictPairs m).card : ℤ) - (m * m : ℤ)) • shiftConst 𝕜' m f :=
      fun y hy_mem hy_ne hsum hdiff ↦
        defect_eq_shiftConst_of_all_nonzero hE hρ hΔ hm3 hp hf hS_tendsto hy_mem hy_ne hsum hdiff
    have hf0 : f 0 = 0 := map_zero_eq_zero_of_three_le hE hE_ne hρ hm3 hp hf hdef_nz
    have hc0 : c = 0 := by
      dsimp only [c]
      rw [shiftConst_def, hf0, smul_zero]
    have hS0 : ∀ n : ℕ, ρ (multiApproxR 𝕜' m f n 0 - (f 0 - c)) = 0 := by
      intro n
      rw [multiApproxR_def]
      simp [hf0, hc0, hρ.map_zero]
    have h_all_nz : ∀ y : Fin m → X, (∀ i : Fin m, y i ∈ E ∧ y i ≠ 0) →
        multiQuadraticDefect m f y = 0 := by
      intro y hy
      -- Reuse `defect_eq_shiftConst_of_all_nonzero`? Note `∑ y` or `y p.1 - y p.2` might be `0`,
      -- so we evaluate at `z = 0` via `hS0` as well:
      have hS_all : ∀ z ∈ E,
          Tendsto (fun n : ℕ ↦ ρ (multiApproxR 𝕜' m f n z - f z)) atTop (nhds 0) := by
        intro z hz
        rcases eq_or_ne z 0 with rfl | hz0
        · have heq : (fun n : ℕ ↦ ρ (multiApproxR 𝕜' m f n 0 - f 0)) = fun _ ↦ 0 := by
            ext n
            have := hS0 n
            rw [hc0, sub_zero] at this
            exact this
          rw [heq]
          exact tendsto_const_nhds
        · have ht := hS_tendsto z hz hz0
          rw [hc0, sub_zero] at ht
          exact ht
      have hsum_mem : ∑ i : Fin m, y i ∈ E :=
        Finset.sum_induction y (fun z ↦ z ∈ E) (fun u v hu hv ↦ hE.add_mem hu hv) hE.zero_mem
          (fun i _ ↦ (hy i).1)
      have hpair_mem : ∀ q ∈ strictPairs m, y q.1 - y q.2 ∈ E :=
        fun q _ ↦ hE.sub_mem (hy q.1).1 (hy q.2).1
      -- Show `ρ (((1 / 4) : 𝕜') • multiQuadraticDefect m f y) = 0` using `hS_all`
      have h_rem_tendsto :
          Tendsto (fun n : ℕ ↦ ρ (multiQuadraticDefect m (multiApproxR 𝕜' m f n) y))
            atTop (nhds 0) := by
        have h_bound : ∀ n : ℕ, 2 ≤ n →
            ρ (multiQuadraticDefect m (multiApproxR 𝕜' m f n) y) ≤
              (τ / (2 * (m : ℝ))) * (θ * ∏ i : Fin m, ‖(1 + m * n - n) • y i‖ ^ p) +
              (τ ^ 2 * ((m - 1 : ℕ) : ℝ) / (4 * (m : ℝ))) *
                (θ * ∏ i : Fin m, ‖(n - 1) • (-y i)‖ ^ p) +
              (τ ^ (m + 1) / 4) * (θ * ∏ i : Fin m, ‖n • y i‖ ^ p) := by
          intro n hn
          rw [multiQuadraticDefect_multiApproxR (by omega : 0 < m) f n y]
          set D₁ : Y := multiQuadraticDefect m f (fun i ↦ (1 + m * n - n) • y i)
          set D₂ : Y := multiQuadraticDefect m f (fun i ↦ (1 - (n : ℤ)) • y i)
          set D₃ : Y := multiQuadraticDefect m f (fun i ↦ n • y i)
          set W₂ : Y :=
            ((1 / (2 : ℝ) : ℝ) : 𝕜') • ((((m - 1 : ℕ) / (m : ℝ) : ℝ) : 𝕜') • D₂) +
            ((1 / (2 : ℝ) : ℝ) : 𝕜') • ((-(((m - 1 : ℕ) : ℝ) : 𝕜')) • D₃)
          set W₁ : Y :=
            ((1 / (2 : ℝ) : ℝ) : 𝕜') • (((1 / (m : ℝ) : ℝ) : 𝕜') • D₁) +
            ((1 / (2 : ℝ) : ℝ) : 𝕜') • (((2 : ℝ) : 𝕜') • W₂)
          have hsplit : ((1 / (m : ℝ) : ℝ) : 𝕜') • D₁ +
              (((m - 1 : ℕ) / (m : ℝ) : ℝ) : 𝕜') • D₂ - (m - 1) • D₃ =
              ((2 : ℝ) : 𝕜') • W₁ := by
            dsimp only [W₁, W₂]
            rw [← Nat.cast_smul_eq_nsmul 𝕜' (m - 1)]
            simp only [smul_add, smul_smul, ← RCLike.ofReal_mul, ← RCLike.ofReal_neg]
            have hc1 : ((2 : ℝ) * ((1 / 2) * (1 / (m : ℝ))) : ℝ) = 1 / (m : ℝ) := by ring
            have hc2 :
                ((2 : ℝ) * ((1 / 2) * ((2 : ℝ) * ((1 / 2) * (((m - 1 : ℕ) : ℝ) / (m : ℝ))))) : ℝ) =
                ((m - 1 : ℕ) : ℝ) / (m : ℝ) := by ring
            have hc3 :
                ((2 : ℝ) * ((1 / 2) * ((2 : ℝ) * ((1 / 2) * (-((m - 1 : ℕ) : ℝ))))) : ℝ) =
                  -((m - 1 : ℕ) : ℝ) := by
              ring
            rw [hc1, hc2, hc3, RCLike.ofReal_neg, neg_smul, ← sub_eq_add_neg]
            abel_nf
            rw [RCLike.ofReal_natCast]
          have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
          have hΔ_outer : ρ (((2 : ℝ) : 𝕜') • W₁) ≤ τ * ρ W₁ := hΔ.le (hρ.memModularSpace W₁)
          have hconv1 := hρ.convex_comb_le (by norm_num : (0 : ℝ) ≤ 1 / 2)
            (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
            (((1 / (m : ℝ) : ℝ) : 𝕜') • D₁) (((2 : ℝ) : 𝕜') • W₂)
          have hΔ_inner : ρ (((2 : ℝ) : 𝕜') • W₂) ≤ τ * ρ W₂ := hΔ.le (hρ.memModularSpace W₂)
          have hconv2 := hρ.convex_comb_le (by norm_num : (0 : ℝ) ≤ 1 / 2)
            (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
            ((((m - 1 : ℕ) / (m : ℝ) : ℝ) : 𝕜') • D₂) ((-(((m - 1 : ℕ) : ℝ) : 𝕜')) • D₃)
          have hD₁_scale : ρ (((1 / (m : ℝ) : ℝ) : 𝕜') • D₁) ≤ (1 / (m : ℝ)) * ρ D₁ := by
            have h1m : 1 / (m : ℝ) ≤ 1 := by
              rw [div_le_one hm_pos]
              exact_mod_cast (by omega : 1 ≤ m)
            simpa only [smul_zero, add_zero, hρ.map_zero, mul_zero] using
              hρ.convex_comb_le (div_nonneg zero_le_one hm_pos.le) (sub_nonneg.mpr h1m)
                (add_sub_cancel _ _) D₁ 0
          have hD₂_scale : ρ ((((m - 1 : ℕ) / (m : ℝ) : ℝ) : 𝕜') • D₂) ≤
              (((m - 1 : ℕ) : ℝ) / (m : ℝ)) * ρ D₂ := by
            have hle1 : ((m - 1 : ℕ) : ℝ) / (m : ℝ) ≤ 1 := by
              rw [div_le_one hm_pos]
              exact_mod_cast Nat.sub_le m 1
            simpa only [smul_zero, add_zero, hρ.map_zero, mul_zero] using
              hρ.convex_comb_le (div_nonneg (Nat.cast_nonneg _) hm_pos.le) (sub_nonneg.mpr hle1)
                (add_sub_cancel _ _) D₂ 0
          have hD₃_scale : ρ ((-(((m - 1 : ℕ) : ℝ) : 𝕜')) • D₃) ≤ τ ^ (m - 1) * ρ D₃ := by
            have hm1_le : ((m - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (m - 1) := by
              exact_mod_cast (Nat.le_of_lt Nat.lt_two_pow_self)
            rw [neg_smul, hρ.neg]
            exact le_trans (hρ.toIsModular.monotone_smul (Nat.cast_nonneg _) hm1_le D₃)
              (hΔ.pow_smul_le hρ.toIsModular (m - 1) (hρ.memModularSpace D₃))
          have hD₁_mem : ∀ i : Fin m, (1 + m * n - n) • y i ∈ E ∧ (1 + m * n - n) • y i ≠ 0 := by
            intro i
            refine ⟨hE.nsmul_mem _ (hy i).1, ?_⟩
            rw [← Nat.cast_smul_eq_nsmul 𝕜]
            have hpos : 0 < 1 + m * n - n := by
              have : 3 * n ≤ m * n := Nat.mul_le_mul_right n hm3
              omega
            exact smul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (hy i).2
          have hD₂_eq : ∀ i : Fin m, (1 - (n : ℤ)) • y i = (n - 1) • (-y i) := by
            intro i
            have hcast : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := Nat.cast_sub (by omega : 1 ≤ n)
            rw [← natCast_zsmul, hcast, smul_neg, ← neg_smul]
            congr 1
            omega
          have hD₂_mem : ∀ i : Fin m, (1 - (n : ℤ)) • y i ∈ E ∧ (1 - (n : ℤ)) • y i ≠ 0 := by
            intro i
            rw [hD₂_eq i]
            refine ⟨hE.nsmul_mem _ (hE.neg_mem (hy i).1), ?_⟩
            rw [← Nat.cast_smul_eq_nsmul 𝕜]
            exact smul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (neg_ne_zero.mpr (hy i).2)
          have hD₃_mem : ∀ i : Fin m, n • y i ∈ E ∧ n • y i ≠ 0 := by
            intro i
            refine ⟨hE.nsmul_mem _ (hy i).1, ?_⟩
            rw [← Nat.cast_smul_eq_nsmul 𝕜]
            exact smul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (hy i).2
          have hD₁_le : ρ D₁ ≤ θ * ∏ i : Fin m, ‖(1 + m * n - n) • y i‖ ^ p := hf _ hD₁_mem
          have hD₂_le : ρ D₂ ≤ θ * ∏ i : Fin m, ‖(n - 1) • (-y i)‖ ^ p := by
            have hD₂' : D₂ = multiQuadraticDefect m f (fun i ↦ (n - 1) • (-y i)) := by
              dsimp only [D₂]
              simp_rw [hD₂_eq]
            have hD₂_mem' : ∀ i : Fin m, (n - 1) • (-y i) ∈ E ∧ (n - 1) • (-y i) ≠ 0 :=
              fun i ↦ by simpa only [hD₂_eq i] using hD₂_mem i
            rw [hD₂']
            exact hf _ hD₂_mem'
          have hD₃_le : ρ D₃ ≤ θ * ∏ i : Fin m, ‖n • y i‖ ^ p := hf _ hD₃_mem
          have hτ_pos := hΔ.tau_pos
          have h_alg :
              τ * ((1 / (2 : ℝ)) * ((1 / (m : ℝ)) * ρ D₁) +
                (1 / (2 : ℝ)) * (τ * ((1 / (2 : ℝ)) * ((((m - 1 : ℕ) : ℝ) / (m : ℝ)) * ρ D₂) +
                  (1 / (2 : ℝ)) * (τ ^ (m - 1) * ρ D₃)))) ≤
              (τ / (2 * (m : ℝ))) * (θ * ∏ i : Fin m, ‖(1 + m * n - n) • y i‖ ^ p) +
              (τ ^ 2 * ((m - 1 : ℕ) : ℝ) / (4 * (m : ℝ))) *
                (θ * ∏ i : Fin m, ‖(n - 1) • (-y i)‖ ^ p) +
              (τ ^ (m + 1) / 4) * (θ * ∏ i : Fin m, ‖n • y i‖ ^ p) := by
            have hpow_m : τ * (1 / 2 * (τ * (1 / 2 * τ ^ (m - 1)))) = τ ^ (m + 1) / 4 := by
              have : τ ^ (m - 1) * τ * τ = τ ^ (m + 1) := by
                rw [← pow_succ, ← pow_succ]
                congr 1
                omega
              linarith
            have h1 : τ * (1 / 2 * (1 / (m : ℝ) * ρ D₁)) ≤
                (τ / (2 * (m : ℝ))) * (θ * ∏ i : Fin m, ‖(1 + m * n - n) • y i‖ ^ p) := by
              have hc : τ * (1 / 2 * (1 / (m : ℝ) * ρ D₁)) = (τ / (2 * (m : ℝ))) * ρ D₁ := by ring
              rw [hc]
              exact mul_le_mul_of_nonneg_left hD₁_le (by positivity)
            have h2 : τ * (1 / 2 * (τ * (1 / 2 * ((((m - 1 : ℕ) : ℝ) / (m : ℝ)) * ρ D₂)))) ≤
                (τ ^ 2 * ((m - 1 : ℕ) : ℝ) / (4 * (m : ℝ))) *
                  (θ * ∏ i : Fin m, ‖(n - 1) • (-y i)‖ ^ p) := by
              have hc : τ * (1 / 2 * (τ * (1 / 2 * ((((m - 1 : ℕ) : ℝ) / (m : ℝ)) * ρ D₂)))) =
                  (τ ^ 2 * ((m - 1 : ℕ) : ℝ) / (4 * (m : ℝ))) * ρ D₂ := by ring
              rw [hc]
              exact mul_le_mul_of_nonneg_left hD₂_le (by positivity)
            have h3 : τ * (1 / 2 * (τ * (1 / 2 * (τ ^ (m - 1) * ρ D₃)))) ≤
                (τ ^ (m + 1) / 4) * (θ * ∏ i : Fin m, ‖n • y i‖ ^ p) := by
              have hc : τ * (1 / 2 * (τ * (1 / 2 * (τ ^ (m - 1) * ρ D₃)))) =
                  (τ * (1 / 2 * (τ * (1 / 2 * τ ^ (m - 1))))) * ρ D₃ := by ring
              rw [hc, hpow_m]
              exact mul_le_mul_of_nonneg_left hD₃_le (by positivity)
            linarith
          calc
            ρ (((1 / (m : ℝ) : ℝ) : 𝕜') • D₁ +
                (((m - 1 : ℕ) / (m : ℝ) : ℝ) : 𝕜') • D₂ - (m - 1) • D₃)
              = ρ (((2 : ℝ) : 𝕜') • W₁) := by rw [hsplit]
            _ ≤ τ * ρ W₁ := hΔ_outer
            _ ≤ τ * ((1 / (2 : ℝ)) * ρ (((1 / (m : ℝ) : ℝ) : 𝕜') • D₁) +
                  (1 / (2 : ℝ)) * ρ (((2 : ℝ) : 𝕜') • W₂)) :=
                  mul_le_mul_of_nonneg_left hconv1 hτ_pos.le
            _ ≤ τ * ((1 / (2 : ℝ)) * ((1 / (m : ℝ)) * ρ D₁) +
                  (1 / (2 : ℝ)) * (τ * ((1 / (2 : ℝ)) * ((((m - 1 : ℕ) : ℝ) / (m : ℝ)) * ρ D₂) +
                    (1 / (2 : ℝ)) * (τ ^ (m - 1) * ρ D₃)))) := by
                  have hW₂_le : ρ (((2 : ℝ) : 𝕜') • W₂) ≤
                      τ * ((1 / (2 : ℝ)) * ((((m - 1 : ℕ) : ℝ) / (m : ℝ)) * ρ D₂) +
                        (1 / (2 : ℝ)) * (τ ^ (m - 1) * ρ D₃)) :=
                    hΔ_inner.trans (mul_le_mul_of_nonneg_left
                      (hconv2.trans (add_le_add
                        (mul_le_mul_of_nonneg_left hD₂_scale (by norm_num : (0 : ℝ) ≤ 1 / 2))
                        (mul_le_mul_of_nonneg_left hD₃_scale (by norm_num : (0 : ℝ) ≤ 1 / 2))))
                      hτ_pos.le)
                  exact mul_le_mul_of_nonneg_left
                    (add_le_add
                      (mul_le_mul_of_nonneg_left hD₁_scale (by norm_num : (0 : ℝ) ≤ 1 / 2))
                      (mul_le_mul_of_nonneg_left hW₂_le (by norm_num : (0 : ℝ) ≤ 1 / 2)))
                    hτ_pos.le
            _ ≤ (τ / (2 * (m : ℝ))) * (θ * ∏ i : Fin m, ‖(1 + m * n - n) • y i‖ ^ p) +
                  (τ ^ 2 * ((m - 1 : ℕ) : ℝ) / (4 * (m : ℝ))) *
                    (θ * ∏ i : Fin m, ‖(n - 1) • (-y i)‖ ^ p) +
                  (τ ^ (m + 1) / 4) * (θ * ∏ i : Fin m, ‖n • y i‖ ^ p) := h_alg
        have hg_top : Tendsto (fun n : ℕ ↦ 1 + m * n - n) atTop atTop := by
          refine tendsto_atTop_mono (fun n ↦ ?_) tendsto_id
          change n ≤ 1 + m * n - n
          have hle : 2 * n ≤ m * n := Nat.mul_le_mul_right n (by omega)
          omega
        have ht1 : Tendsto (fun n : ℕ ↦
            (τ / (2 * (m : ℝ))) * (θ * ∏ i : Fin m, ‖(1 + m * n - n) • y i‖ ^ p))
            atTop (nhds 0) := by
          have hcomp := (tendsto_rpow_diag_res (𝕜 := 𝕜) (θ := θ) (by omega) hp
            (fun i ↦ (hy i).2)).comp hg_top
          simpa only [Function.comp_def, mul_zero] using hcomp.const_mul (τ / (2 * (m : ℝ)))
        have ht2 : Tendsto (fun n : ℕ ↦
            (τ ^ 2 * ((m - 1 : ℕ) : ℝ) / (4 * (m : ℝ))) *
              (θ * ∏ i : Fin m, ‖(n - 1) • (-y i)‖ ^ p)) atTop (nhds 0) := by
          have hbase := tendsto_rpow_diag_res (𝕜 := 𝕜) (θ := θ) (by omega) hp
            (fun i ↦ neg_ne_zero.mpr (hy i).2)
          have hshift : Tendsto (fun n : ℕ ↦ θ * ∏ i : Fin m, ‖(n - 1) • (-y i)‖ ^ p)
              atTop (nhds 0) := by
            rw [Metric.tendsto_atTop] at hbase ⊢
            intro ε hε
            obtain ⟨N, hN⟩ := hbase ε hε
            exact ⟨N + 1, fun n hn ↦ hN (n - 1) (by omega)⟩
          simpa only [mul_zero] using
            hshift.const_mul (τ ^ 2 * ((m - 1 : ℕ) : ℝ) / (4 * (m : ℝ)))
        have ht3 : Tendsto (fun n : ℕ ↦
            (τ ^ (m + 1) / 4) * (θ * ∏ i : Fin m, ‖n • y i‖ ^ p)) atTop (nhds 0) := by
          simpa only [mul_zero] using
            (tendsto_rpow_diag_res (𝕜 := 𝕜) (by omega) hp
              (fun i ↦ (hy i).2)).const_mul (τ ^ (m + 1) / 4)
        have h_rhs : Tendsto (fun n : ℕ ↦
            (τ / (2 * (m : ℝ))) * (θ * ∏ i : Fin m, ‖(1 + m * n - n) • y i‖ ^ p) +
            (τ ^ 2 * ((m - 1 : ℕ) : ℝ) / (4 * (m : ℝ))) *
              (θ * ∏ i : Fin m, ‖(n - 1) • (-y i)‖ ^ p) +
            (τ ^ (m + 1) / 4) * (θ * ∏ i : Fin m, ‖n • y i‖ ^ p)) atTop (nhds 0) := by
          simpa only [add_zero] using (ht1.add ht2).add ht3
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_rhs
          (Eventually.of_forall fun _ ↦ hρ.nonneg _) ?_
        filter_upwards [eventually_ge_atTop 2] with n hn
        exact h_bound n hn
      set D : Y := multiQuadraticDefect m f y
      have h_four : Tendsto (fun _ : ℕ ↦ ρ (((1 / 4 : ℝ) : 𝕜') • D)) atTop (nhds 0) := by
        have h_upper : Tendsto (fun n : ℕ ↦
            (1 / 4) * ρ (multiApproxR 𝕜' m f n (∑ i : Fin m, y i) - f (∑ i : Fin m, y i)) +
            (1 / 4) * (τ ^ ((strictPairs m).card + 1) *
              ∑ q ∈ strictPairs m, ρ (multiApproxR 𝕜' m f n (y q.1 - y q.2) - f (y q.1 - y q.2))) +
            (1 / 4) * (τ ^ (m + 1) *
              ∑ i : Fin m, τ ^ m * ρ (multiApproxR 𝕜' m f n (y i) - f (y i))) +
            (1 / 4) * ρ (multiQuadraticDefect m (multiApproxR 𝕜' m f n) y)) atTop (nhds 0) := by
          have u1 : Tendsto (fun n : ℕ ↦
              (1 / 4) * ρ (multiApproxR 𝕜' m f n (∑ i : Fin m, y i) - f (∑ i : Fin m, y i)))
              atTop (nhds 0) := by
            simpa only [mul_zero] using (hS_all _ hsum_mem).const_mul (1 / 4 : ℝ)
          have u2 : Tendsto (fun n : ℕ ↦
              (1 / 4) * (τ ^ ((strictPairs m).card + 1) *
                ∑ q ∈ strictPairs m, ρ (multiApproxR 𝕜' m f n (y q.1 - y q.2) - f (y q.1 - y q.2))))
              atTop (nhds 0) := by
            have hsum : Tendsto (fun n : ℕ ↦
                ∑ q ∈ strictPairs m, ρ (multiApproxR 𝕜' m f n (y q.1 - y q.2) - f (y q.1 - y q.2)))
                atTop (nhds 0) := by
              have hgen : ∀ S : Finset (Fin m × Fin m), (∀ q ∈ S, q ∈ strictPairs m) →
                  Tendsto (fun n : ℕ ↦
                    ∑ q ∈ S, ρ (multiApproxR 𝕜' m f n (y q.1 - y q.2) - f (y q.1 - y q.2)))
                    atTop (nhds 0) := by
                intro S
                induction S using Finset.induction_on with
                | empty => intro _; simp
                | @insert q s hq ih =>
                  intro hS
                  simp only [Finset.sum_insert hq]
                  have hq_sp := hS q (Finset.mem_insert_self q s)
                  have hq0 := hS_all _ (hpair_mem q hq_sp)
                  have ih0 := ih fun r hr ↦ hS r (Finset.mem_insert_of_mem hr)
                  simpa only [add_zero] using hq0.add ih0
              exact hgen (strictPairs m) fun _ hq ↦ hq
            simpa only [mul_zero] using
              (hsum.const_mul (τ ^ ((strictPairs m).card + 1))).const_mul (1 / 4 : ℝ)
          have u3 : Tendsto (fun n : ℕ ↦
              (1 / 4) * (τ ^ (m + 1) *
                ∑ i : Fin m, τ ^ m * ρ (multiApproxR 𝕜' m f n (y i) - f (y i))))
              atTop (nhds 0) := by
            have hsum : Tendsto (fun n : ℕ ↦
                ∑ i : Fin m, τ ^ m * ρ (multiApproxR 𝕜' m f n (y i) - f (y i)))
                atTop (nhds 0) := by
              have hgen : ∀ S : Finset (Fin m),
                  Tendsto (fun n : ℕ ↦
                    ∑ i ∈ S, τ ^ m * ρ (multiApproxR 𝕜' m f n (y i) - f (y i)))
                    atTop (nhds 0) := by
                intro S
                induction S using Finset.induction_on with
                | empty => simp
                | @insert i s hi ih =>
                  simp only [Finset.sum_insert hi]
                  have hi0 : Tendsto (fun n : ℕ ↦
                      τ ^ m * ρ (multiApproxR 𝕜' m f n (y i) - f (y i))) atTop (nhds 0) := by
                    simpa only [mul_zero] using (hS_all _ (hy i).1).const_mul (τ ^ m)
                  simpa only [add_zero] using hi0.add ih
              exact hgen Finset.univ
            simpa only [mul_zero] using (hsum.const_mul (τ ^ (m + 1))).const_mul (1 / 4 : ℝ)
          have u4 : Tendsto (fun n : ℕ ↦
              (1 / 4) * ρ (multiQuadraticDefect m (multiApproxR 𝕜' m f n) y)) atTop (nhds 0) := by
            simpa only [mul_zero] using h_rem_tendsto.const_mul (1 / 4 : ℝ)
          simpa only [add_zero] using ((u1.add u2).add u3).add u4
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_upper
          (fun _ ↦ hρ.nonneg _) (fun n ↦ ?_)
        set S := multiApproxR 𝕜' m f n
        set B₁ : Y := f (∑ i : Fin m, y i) - S (∑ i : Fin m, y i)
        set B₂ : Y := ∑ q ∈ strictPairs m, (f (y q.1 - y q.2) - S (y q.1 - y q.2))
        set B₃ : Y := ∑ i : Fin m, m • (S (y i) - f (y i))
        set B₄ : Y := multiQuadraticDefect m S y
        have hD_eq : D = B₁ + B₂ + B₃ + B₄ := by
          have hB₁ : B₁ = f (∑ i : Fin m, y i) - S (∑ i : Fin m, y i) := rfl
          have hB₂ : B₂ = ∑ q ∈ strictPairs m, (f (y q.1 - y q.2) - S (y q.1 - y q.2)) := rfl
          have hB₃ : B₃ = ∑ i : Fin m, m • (S (y i) - f (y i)) := rfl
          have hB₄ : B₄ = multiQuadraticDefect m S y := rfl
          simp only [B₁, B₂, B₃, B₄, D, multiQuadraticDefect_def, Finset.sum_sub_distrib,
            ← Finset.smul_sum, nsmul_sub]
          clear_value S
          abel
        have hconv : ρ (((1 / 4 : ℝ) : 𝕜') • D) ≤
            (1 / 4) * ρ B₁ + (1 / 4) * ρ B₂ + (1 / 4) * ρ B₃ + (1 / 4) * ρ B₄ := by
          rw [hD_eq]
          exact four_part_convex_bound_res hρ B₁ B₂ B₃ B₄
        have hB₁_le : ρ B₁ = ρ (S (∑ i : Fin m, y i) - f (∑ i : Fin m, y i)) :=
          hρ.sub_rev (f (∑ i : Fin m, y i)) (S (∑ i : Fin m, y i))
        have hB₂_le : ρ B₂ ≤ τ ^ ((strictPairs m).card + 1) *
            ∑ q ∈ strictPairs m, ρ (S (y q.1 - y q.2) - f (y q.1 - y q.2)) := by
          have h1 := finset_delta_sum_bound_res hρ hΔ (strictPairs m)
            (fun q ↦ f (y q.1 - y q.2) - S (y q.1 - y q.2))
          have h2 : ∑ q ∈ strictPairs m, ρ (f (y q.1 - y q.2) - S (y q.1 - y q.2)) =
              ∑ q ∈ strictPairs m, ρ (S (y q.1 - y q.2) - f (y q.1 - y q.2)) :=
            Finset.sum_congr rfl fun q _ ↦ hρ.sub_rev _ _
          rwa [h2] at h1
        have hB₃_le : ρ B₃ ≤ τ ^ (m + 1) * ∑ i : Fin m, τ ^ m * ρ (S (y i) - f (y i)) := by
          have h1 := finset_delta_sum_bound_res hρ hΔ (Finset.univ : Finset (Fin m))
            (fun i ↦ m • (S (y i) - f (y i)))
          rw [Finset.card_univ, Fintype.card_fin] at h1
          have h2 : ∑ i : Fin m, ρ (m • (S (y i) - f (y i))) ≤
              ∑ i : Fin m, τ ^ m * ρ (S (y i) - f (y i)) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hm_le_pow : (m : ℝ) ≤ (2 : ℝ) ^ m := by
              exact_mod_cast (Nat.le_of_lt Nat.lt_two_pow_self)
            calc
              ρ (m • (S (y i) - f (y i)))
                = ρ (((m : ℝ) : 𝕜') • (S (y i) - f (y i))) := by
                  rw [← Nat.cast_smul_eq_nsmul 𝕜' m, RCLike.ofReal_natCast]
              _ ≤ ρ ((((2 : ℝ) ^ m : ℝ) : 𝕜') • (S (y i) - f (y i))) :=
                  hρ.toIsModular.monotone_smul (by positivity) hm_le_pow _
              _ ≤ τ ^ m * ρ (S (y i) - f (y i)) :=
                  hΔ.pow_smul_le hρ.toIsModular m (hρ.memModularSpace _)
          have hτ_pow_nonneg : 0 ≤ τ ^ (m + 1) := pow_nonneg hΔ.tau_pos.le (m + 1)
          nlinarith
        linarith
      have h0 : ρ (((1 / 4 : ℝ) : 𝕜') • D) = 0 :=
        tendsto_nhds_unique
          (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ ρ (((1 / 4 : ℝ) : 𝕜') • D)) atTop (nhds _))
          h_four
      have hscaled0 : ((1 / 4 : ℝ) : 𝕜') • D = 0 := (hρ.eq_zero_iff _).mp h0
      have h4 : ((4 : ℝ) : 𝕜') • (((1 / 4 : ℝ) : 𝕜') • D) = 0 := by rw [hscaled0, smul_zero]
      rw [smul_smul, ← RCLike.ofReal_mul] at h4
      norm_num at h4
      exact h4
    -- Now deduce `f (-z) = f z` for all `z ∈ E`
    have h_even_2 : ∀ u ∈ E, u ≠ 0 → f (-((2 : ℕ) • u)) = f ((2 : ℕ) • u) := by
      intro u hu hu0
      have h1 := h_all_nz (fun i : Fin m ↦ if i.1 = 0 then u else if i.1 = 1 then -u else u) (by
        intro i
        split_ifs <;> exact ⟨by first | exact hu | exact hE.neg_mem hu,
          by first | exact hu0 | exact neg_ne_zero.mpr hu0⟩)
      have h2 := h_all_nz (fun i : Fin m ↦ if i.1 = 0 then -u else if i.1 = 1 then u else u) (by
        intro i
        split_ifs <;> exact ⟨by first | exact hu | exact hE.neg_mem hu,
          by first | exact hu0 | exact neg_ne_zero.mpr hu0⟩)
      rw [multiQuadraticDefect_twoEntryTuple hm3 hf0 u (-u) u, sub_eq_zero] at h1
      rw [multiQuadraticDefect_twoEntryTuple hm3 hf0 (-u) u u, sub_eq_zero] at h2
      have hsum1 : u + -u + (m - 2) • u = -u + u + (m - 2) • u := by abel
      have hdiff1 : u - -u = (2 : ℕ) • u := by module
      have hdiff2 : -u - u = -((2 : ℕ) • u) := by module
      have hpair_swap : (m - 2) • f (u - u) + (m - 2) • f (-u - u) =
          (m - 2) • f (-u - u) + (m - 2) • f (u - u) := add_comm _ _
      have hrhs_swap : m • (f u + f (-u) + (m - 2) • f u) =
          m • (f (-u) + f u + (m - 2) • f u) := by
        congr 2
        exact add_comm _ _
      rw [hsum1, hdiff1, add_assoc (f (-u + u + (m - 2) • u) + f ((2 : ℕ) • u)), hpair_swap,
        ← add_assoc (f (-u + u + (m - 2) • u) + f ((2 : ℕ) • u)), hrhs_swap] at h1
      rw [hdiff2] at h1 h2
      have heq := h1.trans h2.symm
      have hsub := congr_arg (fun z : Y ↦ z - f (-u + u + (m - 2) • u) -
        ((m - 2) • f (-((2 : ℕ) • u)) + (m - 2) • f (u - u))) heq
      abel_nf at hsub
      rw [neg_zsmul] at hsub
      exact_mod_cast hsub.symm
    have h_even : ∀ z ∈ E, f (-z) = f z := by
      intro z hz
      rcases eq_or_ne z 0 with rfl | hz0
      · simp
      · have hhalf_mem : ((2 : 𝕜)⁻¹) • z ∈ E := hE.smul_mem (2 : 𝕜)⁻¹ hz
        have hhalf_ne : ((2 : 𝕜)⁻¹) • z ≠ 0 := smul_ne_zero (inv_ne_zero two_ne_zero) hz0
        have h2eq : (2 : ℕ) • (((2 : 𝕜)⁻¹) • z) = z := by
          rw [← Nat.cast_smul_eq_nsmul 𝕜 2, smul_smul, Nat.cast_ofNat,
            mul_inv_cancel₀ two_ne_zero, one_smul]
        have h := h_even_2 (((2 : 𝕜)⁻¹) • z) hhalf_mem hhalf_ne
        rwa [h2eq] at h
    -- Deduce `f ((2 : ℕ) • u) = (4 : ℕ) • f u` for all `u ∈ E \ {0}`
    have h_double : ∀ u ∈ E, u ≠ 0 → f ((2 : ℕ) • u) = (4 : ℕ) • f u := by
      intro u hu hu0
      have hku_mem : ∀ k : ℕ, 1 ≤ k → k • u ∈ E ∧ k • u ≠ 0 := by
        intro k hk
        refine ⟨hE.nsmul_mem k hu, ?_⟩
        rw [← Nat.cast_smul_eq_nsmul 𝕜 k]
        exact smul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hu0
      -- Tuple 1: `(u, ..., u)` -> `f (m • u) = (m * m) • f u`
      have eq1 : f (m • u) = (m * m) • f u := by
        have h := h_all_nz (fun _ : Fin m ↦ u) (fun _ ↦ ⟨hu, hu0⟩)
        rw [multiQuadraticDefect_def] at h
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, sub_self, hf0,
          nsmul_zero, add_zero, ← mul_nsmul', sub_eq_zero] at h
        exact h
      -- Tuple 2: `(-u, u, ..., u)` -> `f ((m - 2) • u) + (m - 1) • f ((2 : ℕ) • u) = (m * m) • f u`
      have eq2 : f ((m - 2) • u) + (m - 1) • f ((2 : ℕ) • u) = (m * m) • f u := by
        let i₀ : Fin m := ⟨0, by omega⟩
        let t2 : Fin m → X := fun i ↦ if i.1 = 0 then -u else u
        have h := h_all_nz t2 (fun i ↦ by
          dsimp only [t2]
          split_ifs
          · exact ⟨hE.neg_mem hu, neg_ne_zero.mpr hu0⟩
          · exact ⟨hu, hu0⟩)
        rw [multiQuadraticDefect_def] at h
        have hsum : ∑ i : Fin m, t2 i = (m - 2) • u := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
          have h0 : t2 i₀ = -u := by simp [t2, i₀]
          have hrest : ∑ i ∈ Finset.univ.erase i₀, t2 i = (m - 1) • u := by
            have heq : ∀ i ∈ Finset.univ.erase i₀, t2 i = u := by
              intro i hi
              have hv : i.1 ≠ 0 := fun hv ↦ Finset.ne_of_mem_erase hi (Fin.ext hv)
              simp [t2, hv]
            rw [Finset.sum_congr rfl heq, Finset.sum_const,
              Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
          rw [h0, hrest]
          have hm1 : m - 1 = (m - 2) + 1 := by omega
          rw [hm1, add_nsmul, one_nsmul]
          abel
        have hpairs : ∑ p ∈ strictPairs m, f (t2 p.1 - t2 p.2) = (m - 1) • f ((2 : ℕ) • u) := by
          rw [← Finset.sum_filter_add_sum_filter_not (strictPairs m) (fun p ↦ p.1 = i₀)]
          have hp1 : ∑ p ∈ (strictPairs m).filter (fun p ↦ p.1 = i₀), f (t2 p.1 - t2 p.2) =
              (m - 1) • f ((2 : ℕ) • u) := by
            have hbi : ∑ p ∈ (strictPairs m).filter (fun p ↦ p.1 = i₀), f (t2 p.1 - t2 p.2) =
                ∑ _j ∈ Finset.univ.erase i₀, f ((2 : ℕ) • u) := by
              refine Finset.sum_bij (fun p _ ↦ p.2) ?_ ?_ ?_ ?_
              · intro ⟨a, b⟩ hp
                simp only [Finset.mem_filter, mem_strictPairs] at hp
                rcases hp with ⟨hlt, rfl⟩
                exact Finset.mem_erase.mpr ⟨hlt.ne', Finset.mem_univ _⟩
              · intro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ hb
                simp only [Finset.mem_filter] at hp₁ hp₂
                exact Prod.ext (hp₁.2.trans hp₂.2.symm) hb
              · intro j hj
                have hpos : 0 < j.1 :=
                  Nat.pos_of_ne_zero fun hv ↦ Finset.ne_of_mem_erase hj (Fin.ext hv)
                refine ⟨(i₀, j), ?_, rfl⟩
                simp only [Finset.mem_filter, mem_strictPairs]
                exact ⟨hpos, trivial⟩
              · intro ⟨a, b⟩ hp
                simp only [Finset.mem_filter, mem_strictPairs] at hp
                rcases hp with ⟨hlt, rfl⟩
                have hb0 : b.1 ≠ 0 := by
                  have : 0 < b.1 := hlt
                  omega
                have hdiff : t2 i₀ - t2 b = -((2 : ℕ) • u) := by
                  simp only [t2, i₀, ↓reduceIte, hb0]
                  module
                rw [hdiff, h_even _ (hku_mem 2 (by omega)).1]
            rw [hbi, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
              Finset.card_univ, Fintype.card_fin]
          have hp2 : ∑ p ∈ (strictPairs m).filter (fun p ↦ ¬ p.1 = i₀),
              f (t2 p.1 - t2 p.2) = 0 := by
            refine Finset.sum_eq_zero fun ⟨a, b⟩ hp ↦ ?_
            simp only [Finset.mem_filter, mem_strictPairs] at hp
            have ha0 : a.1 ≠ 0 := fun hv ↦ hp.2 (Fin.ext hv)
            have hb0 : b.1 ≠ 0 := by
              have : a.1 < b.1 := hp.1
              omega
            simp [t2, ha0, hb0, hf0]
          rw [hp1, hp2, add_zero]
        have hsingle : m • ∑ i : Fin m, f (t2 i) = (m * m) • f u := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
          have h0 : f (t2 i₀) = f u := by
            simp only [t2, i₀, ↓reduceIte]
            exact h_even u hu
          have hrest : ∑ i ∈ Finset.univ.erase i₀, f (t2 i) = (m - 1) • f u := by
            have heq : ∀ i ∈ Finset.univ.erase i₀, f (t2 i) = f u := by
              intro i hi
              have hv : i.1 ≠ 0 := fun hv ↦ Finset.ne_of_mem_erase hi (Fin.ext hv)
              simp [t2, hv]
            rw [Finset.sum_congr rfl heq, Finset.sum_const,
              Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
          rw [h0, hrest]
          nth_rw 1 [← one_nsmul (f u)]
          rw [← add_nsmul, ← mul_nsmul']
          congr 1
          have hm1 : 1 + (m - 1) = m := by omega
          rw [hm1]
        change f (∑ i : Fin m, t2 i) + ∑ p ∈ strictPairs m, f (t2 p.1 - t2 p.2) -
          m • ∑ i : Fin m, f (t2 i) = 0 at h
        rw [hsum, hpairs, hsingle, sub_eq_zero] at h
        exact h
      -- Tuple 3: `(2 • u, -(2 • u), u, ..., u)`
      have eq3 : f ((m - 2) • u) + f ((4 : ℕ) • u) + (m - 2) • f u +
          (m - 2) • f ((3 : ℕ) • u) =
          (2 * m) • f ((2 : ℕ) • u) + (m * (m - 2)) • f u := by
        have h := h_all_nz
          (fun i : Fin m ↦ if i.1 = 0 then (2 : ℕ) • u else if i.1 = 1 then -((2 : ℕ) • u) else u)
          (fun i ↦ by
            split_ifs
            · exact hku_mem 2 (by omega)
            · exact ⟨hE.neg_mem (hku_mem 2 (by omega)).1, neg_ne_zero.mpr (hku_mem 2 (by omega)).2⟩
            · exact ⟨hu, hu0⟩)
        rw [multiQuadraticDefect_twoEntryTuple hm3 hf0 ((2 : ℕ) • u) (-((2 : ℕ) • u)) u,
          sub_eq_zero] at h
        have e_sum : (2 : ℕ) • u + -((2 : ℕ) • u) + (m - 2) • u = (m - 2) • u := by abel
        have e_4 : (2 : ℕ) • u - -((2 : ℕ) • u) = (4 : ℕ) • u := by module
        have e_1 : (2 : ℕ) • u - u = u := by module
        have e_3 : -((2 : ℕ) • u) - u = -((3 : ℕ) • u) := by module
        rw [e_sum, e_4, e_1, e_3, h_even _ (hku_mem 3 (by omega)).1,
          h_even _ (hku_mem 2 (by omega)).1] at h
        rw [h, nsmul_add, nsmul_add, ← two_nsmul, ← mul_nsmul', ← mul_nsmul']
      -- Tuple 4: `(3 • u, -u, u, ..., u)`
      have eq4 : f (m • u) + f ((4 : ℕ) • u) + (2 * (m - 2)) • f ((2 : ℕ) • u) =
          m • f ((3 : ℕ) • u) + (m * (m - 1)) • f u := by
        have h := h_all_nz
          (fun i : Fin m ↦ if i.1 = 0 then (3 : ℕ) • u else if i.1 = 1 then -u else u)
          (fun i ↦ by
            split_ifs
            · exact hku_mem 3 (by omega)
            · exact ⟨hE.neg_mem hu, neg_ne_zero.mpr hu0⟩
            · exact ⟨hu, hu0⟩)
        rw [multiQuadraticDefect_twoEntryTuple hm3 hf0 ((3 : ℕ) • u) (-u) u, sub_eq_zero] at h
        have e_sum : (3 : ℕ) • u + -u + (m - 2) • u = m • u := by
          have : (3 : ℕ) • u + -u = (2 : ℕ) • u := by module
          rw [this, ← add_nsmul]
          congr 1
          omega
        have e_4 : (3 : ℕ) • u - -u = (4 : ℕ) • u := by module
        have e_2a : (3 : ℕ) • u - u = (2 : ℕ) • u := by module
        have e_2b : -u - u = -((2 : ℕ) • u) := by module
        rw [e_sum, e_4, e_2a, e_2b, h_even _ (hku_mem 2 (by omega)).1, h_even u hu] at h
        have hcomb : (m - 2) • f ((2 : ℕ) • u) + (m - 2) • f ((2 : ℕ) • u) =
            (2 * (m - 2)) • f ((2 : ℕ) • u) := by
          rw [← two_nsmul, ← mul_nsmul']
        have hm1 : m • f u + (m * (m - 2)) • f u = (m * (m - 1)) • f u := by
          nth_rw 1 [← mul_one m]
          rw [← add_nsmul]
          congr 1
          have : 1 + (m - 2) = m - 1 := by omega
          calc
            m * 1 + m * (m - 2) = m * (1 + (m - 2)) := (Nat.mul_add _ _ _).symm
            _ = m * (m - 1) := by rw [this]
        rw [← hcomb, ← add_assoc, h, nsmul_add, nsmul_add, ← mul_nsmul', add_assoc, hm1]
      -- Tuple 5: `(3 • u, -u, -u, u, ..., u)`
      have eq5 : f ((m - 2) • u) + (2 : ℕ) • f ((4 : ℕ) • u) +
          (3 * (m - 3)) • f ((2 : ℕ) • u) =
          m • f ((3 : ℕ) • u) + (m * (m - 1)) • f u := by
        let i₀ : Fin m := ⟨0, by omega⟩
        let i₁ : Fin m := ⟨1, by omega⟩
        let i₂ : Fin m := ⟨2, by omega⟩
        let t5 : Fin m → X :=
          fun i ↦ if i.1 = 0 then (3 : ℕ) • u else if i.1 = 1 ∨ i.1 = 2 then -u else u
        have h := h_all_nz t5 (fun i ↦ by
          dsimp only [t5]
          split_ifs
          · exact hku_mem 3 (by omega)
          · exact ⟨hE.neg_mem hu, neg_ne_zero.mpr hu0⟩
          · exact ⟨hu, hu0⟩)
        rw [multiQuadraticDefect_def] at h
        have hi1_mem : i₁ ∈ Finset.univ.erase i₀ :=
          Finset.mem_erase.mpr ⟨by simp [i₀, i₁], Finset.mem_univ _⟩
        have hi2_mem : i₂ ∈ (Finset.univ.erase i₀).erase i₁ :=
          Finset.mem_erase.mpr ⟨by simp [i₁, i₂],
            Finset.mem_erase.mpr ⟨by simp [i₀, i₂], Finset.mem_univ _⟩⟩
        have hsum5 : ∑ i : Fin m, t5 i = (m - 2) • u := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
            ← Finset.add_sum_erase (Finset.univ.erase i₀) _ hi1_mem,
            ← Finset.add_sum_erase ((Finset.univ.erase i₀).erase i₁) _ hi2_mem]
          have h0 : t5 i₀ = (3 : ℕ) • u := by simp [t5, i₀]
          have h1 : t5 i₁ = -u := by simp [t5, i₁]
          have h2 : t5 i₂ = -u := by simp [t5, i₂]
          have hrest : ∑ i ∈ ((Finset.univ.erase i₀).erase i₁).erase i₂, t5 i = (m - 3) • u := by
            have heq : ∀ i ∈ ((Finset.univ.erase i₀).erase i₁).erase i₂, t5 i = u := by
              intro i hi
              have hne2 : i ≠ i₂ := Finset.ne_of_mem_erase hi
              have hne1 : i ≠ i₁ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
              have hne0 : i ≠ i₀ :=
                Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi))
              have hv0 : i.1 ≠ 0 := fun hv ↦ hne0 (Fin.ext hv)
              have hv1 : i.1 ≠ 1 := fun hv ↦ hne1 (Fin.ext hv)
              have hv2 : i.1 ≠ 2 := fun hv ↦ hne2 (Fin.ext hv)
              simp [t5, hv0, hv1, hv2]
            rw [Finset.sum_congr rfl heq, Finset.sum_const, Finset.card_erase_of_mem hi2_mem,
              Finset.card_erase_of_mem hi1_mem, Finset.card_erase_of_mem (Finset.mem_univ _),
              Finset.card_univ, Fintype.card_fin]
            congr 1
          rw [h0, h1, h2, hrest]
          have hm2 : m - 2 = 1 + (m - 3) := by omega
          rw [hm2, add_nsmul, one_nsmul]
          module
        have hpairs5 : ∑ p ∈ strictPairs m, f (t5 p.1 - t5 p.2) =
            (2 : ℕ) • f ((4 : ℕ) • u) + (3 * (m - 3)) • f ((2 : ℕ) • u) := by
          -- Decompose `strictPairs m` according to whether `p.1 ∈ {i₀, i₁, i₂}`
          let S3 : Finset (Fin m) := {i₀, i₁, i₂}
          have hS3_rest : Finset.univ \ S3 = ((Finset.univ.erase i₀).erase i₁).erase i₂ := by
            ext x
            simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton, Finset.mem_erase, S3]
            tauto
          have hcard_rest : (Finset.univ \ S3).card = m - 3 := by
            rw [hS3_rest, Finset.card_erase_of_mem hi2_mem, Finset.card_erase_of_mem hi1_mem,
              Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
            omega
          -- Partition `strictPairs m` into `p.1 = i₀`, `p.1 = i₁`, `p.1 = i₂`, and `p.1 ∉ S3`
          rw [← Finset.sum_filter_add_sum_filter_not (strictPairs m) (fun p ↦ p.1 = i₀)]
          have hp_i0 : ∑ p ∈ (strictPairs m).filter (fun p ↦ p.1 = i₀), f (t5 p.1 - t5 p.2) =
              (2 : ℕ) • f ((4 : ℕ) • u) + (m - 3) • f ((2 : ℕ) • u) := by
            have hbi : ∑ p ∈ (strictPairs m).filter (fun p ↦ p.1 = i₀), f (t5 p.1 - t5 p.2) =
                ∑ j ∈ Finset.univ.erase i₀, f (t5 i₀ - t5 j) := by
              refine Finset.sum_bij (fun p _ ↦ p.2) ?_ ?_ ?_ ?_
              · intro ⟨a, b⟩ hp
                simp only [Finset.mem_filter, mem_strictPairs] at hp
                rcases hp with ⟨hlt, rfl⟩
                exact Finset.mem_erase.mpr ⟨hlt.ne', Finset.mem_univ _⟩
              · intro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ hb
                simp only [Finset.mem_filter] at hp₁ hp₂
                exact Prod.ext (hp₁.2.trans hp₂.2.symm) hb
              · intro j hj
                have hpos : 0 < j.1 :=
                  Nat.pos_of_ne_zero fun hv ↦ Finset.ne_of_mem_erase hj (Fin.ext hv)
                refine ⟨(i₀, j), ?_, rfl⟩
                simp only [Finset.mem_filter, mem_strictPairs]
                exact ⟨hpos, trivial⟩
              · intro ⟨a, b⟩ hp
                simp only [Finset.mem_filter] at hp
                rw [hp.2]
            rw [hbi, ← Finset.add_sum_erase (Finset.univ.erase i₀) _ hi1_mem,
              ← Finset.add_sum_erase ((Finset.univ.erase i₀).erase i₁) _ hi2_mem]
            have hv1 : f (t5 i₀ - t5 i₁) = f ((4 : ℕ) • u) := by
              have : t5 i₀ - t5 i₁ = (4 : ℕ) • u := by
                simp only [t5, i₀, i₁, ↓reduceIte, one_ne_zero, true_or]
                module
              rw [this]
            have hv2 : f (t5 i₀ - t5 i₂) = f ((4 : ℕ) • u) := by
              have : t5 i₀ - t5 i₂ = (4 : ℕ) • u := by
                simp only [t5, i₀, i₂, ↓reduceIte, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one,
                  or_true]
                module
              rw [this]
            have hrest : ∑ j ∈ ((Finset.univ.erase i₀).erase i₁).erase i₂, f (t5 i₀ - t5 j) =
                (m - 3) • f ((2 : ℕ) • u) := by
              have heq : ∀ j ∈ ((Finset.univ.erase i₀).erase i₁).erase i₂,
                  f (t5 i₀ - t5 j) = f ((2 : ℕ) • u) := by
                intro j hj
                have hne2 : j ≠ i₂ := Finset.ne_of_mem_erase hj
                have hne1 : j ≠ i₁ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
                have hne0 : j ≠ i₀ :=
                  Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hj))
                have hv0 : j.1 ≠ 0 := fun hv ↦ hne0 (Fin.ext hv)
                have hv1' : j.1 ≠ 1 := fun hv ↦ hne1 (Fin.ext hv)
                have hv2' : j.1 ≠ 2 := fun hv ↦ hne2 (Fin.ext hv)
                have : t5 i₀ - t5 j = (2 : ℕ) • u := by
                  simp only [t5, i₀, ↓reduceIte, hv0, hv1', hv2', or_self]
                  module
                rw [this]
              rw [Finset.sum_congr rfl heq, Finset.sum_const, Finset.card_erase_of_mem hi2_mem,
                Finset.card_erase_of_mem hi1_mem, Finset.card_erase_of_mem (Finset.mem_univ _),
                Finset.card_univ, Fintype.card_fin]
              congr 1
            rw [hv1, hv2, hrest, ← add_assoc, ← two_nsmul]
          rw [hp_i0, ← Finset.sum_filter_add_sum_filter_not
            ((strictPairs m).filter (fun p ↦ ¬ p.1 = i₀)) (fun p ↦ p.1 = i₁)]
          have hp_i1 : ∑ p ∈ ((strictPairs m).filter (fun p ↦ ¬ p.1 = i₀)).filter
              (fun p ↦ p.1 = i₁), f (t5 p.1 - t5 p.2) = (m - 3) • f ((2 : ℕ) • u) := by
            have hbi : ∑ p ∈ ((strictPairs m).filter (fun p ↦ ¬ p.1 = i₀)).filter
                (fun p ↦ p.1 = i₁), f (t5 p.1 - t5 p.2) =
                ∑ j ∈ (Finset.univ.erase i₀).erase i₁, f (t5 i₁ - t5 j) := by
              refine Finset.sum_bij (fun p _ ↦ p.2) ?_ ?_ ?_ ?_
              · intro ⟨a, b⟩ hp
                simp only [Finset.mem_filter, mem_strictPairs] at hp
                rcases hp with ⟨⟨hlt, _⟩, rfl⟩
                have hb1 : b ≠ i₁ := hlt.ne'
                have hb0 : b ≠ i₀ := fun hb0 ↦ by
                  rw [hb0] at hlt
                  exact Nat.not_lt_zero _ hlt
                exact Finset.mem_erase.mpr ⟨hb1, Finset.mem_erase.mpr ⟨hb0, Finset.mem_univ _⟩⟩
              · intro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ hb
                simp only [Finset.mem_filter] at hp₁ hp₂
                exact Prod.ext (hp₁.2.trans hp₂.2.symm) hb
              · intro j hj
                have hne1 : j ≠ i₁ := Finset.ne_of_mem_erase hj
                have hne0 : j ≠ i₀ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
                have h1lt : 1 < j.1 := by
                  have hv0 : j.1 ≠ 0 := fun hv ↦ hne0 (Fin.ext hv)
                  have hv1' : j.1 ≠ 1 := fun hv ↦ hne1 (Fin.ext hv)
                  omega
                refine ⟨(i₁, j), ?_, rfl⟩
                simp only [Finset.mem_filter, mem_strictPairs]
                exact ⟨⟨h1lt, by simp [i₀, i₁]⟩, trivial⟩
              · intro ⟨a, b⟩ hp
                simp only [Finset.mem_filter] at hp
                rw [hp.2]
            rw [hbi, ← Finset.add_sum_erase ((Finset.univ.erase i₀).erase i₁) _ hi2_mem]
            have hv2 : f (t5 i₁ - t5 i₂) = 0 := by
              have : t5 i₁ - t5 i₂ = 0 := by
                simp only [t5, i₁, i₂, one_ne_zero, ↓reduceIte, true_or, OfNat.ofNat_ne_zero,
                  OfNat.ofNat_ne_one, or_true, sub_self]
              rw [this, hf0]
            have hrest : ∑ j ∈ ((Finset.univ.erase i₀).erase i₁).erase i₂, f (t5 i₁ - t5 j) =
                (m - 3) • f ((2 : ℕ) • u) := by
              have heq : ∀ j ∈ ((Finset.univ.erase i₀).erase i₁).erase i₂,
                  f (t5 i₁ - t5 j) = f ((2 : ℕ) • u) := by
                intro j hj
                have hne2 : j ≠ i₂ := Finset.ne_of_mem_erase hj
                have hne1 : j ≠ i₁ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
                have hne0 : j ≠ i₀ :=
                  Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hj))
                have hv0 : j.1 ≠ 0 := fun hv ↦ hne0 (Fin.ext hv)
                have hv1' : j.1 ≠ 1 := fun hv ↦ hne1 (Fin.ext hv)
                have hv2' : j.1 ≠ 2 := fun hv ↦ hne2 (Fin.ext hv)
                have hdiff : t5 i₁ - t5 j = -((2 : ℕ) • u) := by
                  simp only [t5, i₁, one_ne_zero, ↓reduceIte, true_or, hv0, hv1', hv2', or_self]
                  module
                rw [hdiff, h_even _ (hku_mem 2 (by omega)).1]
              rw [Finset.sum_congr rfl heq, Finset.sum_const, Finset.card_erase_of_mem hi2_mem,
                Finset.card_erase_of_mem hi1_mem, Finset.card_erase_of_mem (Finset.mem_univ _),
                Finset.card_univ, Fintype.card_fin]
              congr 1
            rw [hv2, zero_add, hrest]
          rw [hp_i1, ← Finset.sum_filter_add_sum_filter_not
            (((strictPairs m).filter (fun p ↦ ¬ p.1 = i₀)).filter (fun p ↦ ¬ p.1 = i₁))
            (fun p ↦ p.1 = i₂)]
          have hp_i2 : ∑ p ∈ (((strictPairs m).filter (fun p ↦ ¬ p.1 = i₀)).filter
              (fun p ↦ ¬ p.1 = i₁)).filter (fun p ↦ p.1 = i₂), f (t5 p.1 - t5 p.2) =
              (m - 3) • f ((2 : ℕ) • u) := by
            have hbi : ∑ p ∈ (((strictPairs m).filter (fun p ↦ ¬ p.1 = i₀)).filter
                (fun p ↦ ¬ p.1 = i₁)).filter (fun p ↦ p.1 = i₂), f (t5 p.1 - t5 p.2) =
                ∑ j ∈ ((Finset.univ.erase i₀).erase i₁).erase i₂, f (t5 i₂ - t5 j) := by
              refine Finset.sum_bij (fun p _ ↦ p.2) ?_ ?_ ?_ ?_
              · intro ⟨a, b⟩ hp
                simp only [Finset.mem_filter, mem_strictPairs] at hp
                rcases hp with ⟨⟨⟨hlt, _⟩, _⟩, rfl⟩
                have hb2 : b ≠ i₂ := hlt.ne'
                have hb1 : b ≠ i₁ := fun hb1 ↦ by
                  rw [hb1] at hlt
                  exact Nat.not_lt_of_ge (by decide : 1 ≤ 2) hlt
                have hb0 : b ≠ i₀ := fun hb0 ↦ by
                  rw [hb0] at hlt
                  exact Nat.not_lt_zero _ hlt
                exact Finset.mem_erase.mpr ⟨hb2,
                  Finset.mem_erase.mpr ⟨hb1, Finset.mem_erase.mpr ⟨hb0, Finset.mem_univ _⟩⟩⟩
              · intro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ hb
                simp only [Finset.mem_filter] at hp₁ hp₂
                exact Prod.ext (hp₁.2.trans hp₂.2.symm) hb
              · intro j hj
                have hne2 : j ≠ i₂ := Finset.ne_of_mem_erase hj
                have hne1 : j ≠ i₁ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
                have hne0 : j ≠ i₀ :=
                  Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hj))
                have h2lt : 2 < j.1 := by
                  have hv0 : j.1 ≠ 0 := fun hv ↦ hne0 (Fin.ext hv)
                  have hv1' : j.1 ≠ 1 := fun hv ↦ hne1 (Fin.ext hv)
                  have hv2' : j.1 ≠ 2 := fun hv ↦ hne2 (Fin.ext hv)
                  omega
                refine ⟨(i₂, j), ?_, rfl⟩
                simp only [Finset.mem_filter, mem_strictPairs]
                exact ⟨⟨⟨h2lt, by simp [i₀, i₂]⟩, by simp [i₁, i₂]⟩, trivial⟩
              · intro ⟨a, b⟩ hp
                simp only [Finset.mem_filter] at hp
                rw [hp.2]
            rw [hbi]
            have heq : ∀ j ∈ ((Finset.univ.erase i₀).erase i₁).erase i₂,
                f (t5 i₂ - t5 j) = f ((2 : ℕ) • u) := by
              intro j hj
              have hne2 : j ≠ i₂ := Finset.ne_of_mem_erase hj
              have hne1 : j ≠ i₁ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
              have hne0 : j ≠ i₀ :=
                Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hj))
              have hv0 : j.1 ≠ 0 := fun hv ↦ hne0 (Fin.ext hv)
              have hv1' : j.1 ≠ 1 := fun hv ↦ hne1 (Fin.ext hv)
              have hv2' : j.1 ≠ 2 := fun hv ↦ hne2 (Fin.ext hv)
              have hdiff : t5 i₂ - t5 j = -((2 : ℕ) • u) := by
                simp only [t5, i₂, OfNat.ofNat_ne_zero, ↓reduceIte, OfNat.ofNat_ne_one, or_true,
                  hv0, hv1', hv2', or_self]
                module
              rw [hdiff, h_even _ (hku_mem 2 (by omega)).1]
            rw [Finset.sum_congr rfl heq, Finset.sum_const, Finset.card_erase_of_mem hi2_mem,
              Finset.card_erase_of_mem hi1_mem, Finset.card_erase_of_mem (Finset.mem_univ _),
              Finset.card_univ, Fintype.card_fin]
            congr 1
          have hp_rest : ∑ p ∈ (((strictPairs m).filter (fun p ↦ ¬ p.1 = i₀)).filter
              (fun p ↦ ¬ p.1 = i₁)).filter (fun p ↦ ¬ p.1 = i₂), f (t5 p.1 - t5 p.2) = 0 := by
            refine Finset.sum_eq_zero fun ⟨a, b⟩ hp ↦ ?_
            simp only [Finset.mem_filter, mem_strictPairs] at hp
            rcases hp with ⟨⟨⟨hlt, ha0⟩, ha1⟩, ha2⟩
            have ha0' : a.1 ≠ 0 := fun hv ↦ ha0 (Fin.ext hv)
            have ha1' : a.1 ≠ 1 := fun hv ↦ ha1 (Fin.ext hv)
            have ha2' : a.1 ≠ 2 := fun hv ↦ ha2 (Fin.ext hv)
            have hb0' : b.1 ≠ 0 := by
              have : a.1 < b.1 := hlt
              omega
            have hb1' : b.1 ≠ 1 := by
              have : a.1 < b.1 := hlt
              omega
            have hb2' : b.1 ≠ 2 := by
              have : a.1 < b.1 := hlt
              omega
            simp [t5, ha0', ha1', ha2', hb0', hb1', hb2', hf0]
          rw [hp_i2, hp_rest, add_zero]
          have h3m3 : (m - 3) • f ((2 : ℕ) • u) + (m - 3) • f ((2 : ℕ) • u) +
              (m - 3) • f ((2 : ℕ) • u) = (3 * (m - 3)) • f ((2 : ℕ) • u) := by
            rw [← add_nsmul, ← add_nsmul]
            congr 1
            omega
          calc
            (2 : ℕ) • f ((4 : ℕ) • u) + (m - 3) • f ((2 : ℕ) • u) +
                ((m - 3) • f ((2 : ℕ) • u) + (m - 3) • f ((2 : ℕ) • u))
              = (2 : ℕ) • f ((4 : ℕ) • u) +
                  ((m - 3) • f ((2 : ℕ) • u) + (m - 3) • f ((2 : ℕ) • u) +
                    (m - 3) • f ((2 : ℕ) • u)) := by abel
            _ = (2 : ℕ) • f ((4 : ℕ) • u) + (3 * (m - 3)) • f ((2 : ℕ) • u) := by rw [h3m3]
        have hsingle5 : m • ∑ i : Fin m, f (t5 i) = m • f ((3 : ℕ) • u) + (m * (m - 1)) • f u := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
            ← Finset.add_sum_erase (Finset.univ.erase i₀) _ hi1_mem,
            ← Finset.add_sum_erase ((Finset.univ.erase i₀).erase i₁) _ hi2_mem]
          have h0 : f (t5 i₀) = f ((3 : ℕ) • u) := by simp [t5, i₀]
          have h1 : f (t5 i₁) = f u := by
            simp only [t5, i₁, one_ne_zero, ↓reduceIte, true_or]
            exact h_even u hu
          have h2 : f (t5 i₂) = f u := by
            simp only [t5, i₂, OfNat.ofNat_ne_zero, ↓reduceIte, OfNat.ofNat_ne_one, or_true]
            exact h_even u hu
          have hrest :
              ∑ i ∈ ((Finset.univ.erase i₀).erase i₁).erase i₂, f (t5 i) = (m - 3) • f u := by
            have heq : ∀ i ∈ ((Finset.univ.erase i₀).erase i₁).erase i₂, f (t5 i) = f u := by
              intro i hi
              have hne2 : i ≠ i₂ := Finset.ne_of_mem_erase hi
              have hne1 : i ≠ i₁ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
              have hne0 : i ≠ i₀ :=
                Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi))
              have hv0 : i.1 ≠ 0 := fun hv ↦ hne0 (Fin.ext hv)
              have hv1 : i.1 ≠ 1 := fun hv ↦ hne1 (Fin.ext hv)
              have hv2 : i.1 ≠ 2 := fun hv ↦ hne2 (Fin.ext hv)
              simp [t5, hv0, hv1, hv2]
            rw [Finset.sum_congr rfl heq, Finset.sum_const, Finset.card_erase_of_mem hi2_mem,
              Finset.card_erase_of_mem hi1_mem, Finset.card_erase_of_mem (Finset.mem_univ _),
              Finset.card_univ, Fintype.card_fin]
            congr 1
          rw [h0, h1, h2, hrest, nsmul_add]
          congr 1
          nth_rw 1 [← one_nsmul (f u)]
          nth_rw 2 [← one_nsmul (f u)]
          rw [← add_nsmul, ← add_nsmul, ← mul_nsmul']
          congr 1
          congr 1
          omega
        change f (∑ i : Fin m, t5 i) + ∑ p ∈ strictPairs m, f (t5 p.1 - t5 p.2) -
          m • ∑ i : Fin m, f (t5 i) = 0 at h
        rw [hsum5, hpairs5, hsingle5, sub_eq_zero, ← add_assoc] at h
        exact h
      -- Combine `eq1`..`eq5` over `𝕜'` to obtain `f ((2 : ℕ) • u) = (4 : ℕ) • f u`
      set X₁ : Y := f u
      set X₂ : Y := f ((2 : ℕ) • u)
      set X₃ : Y := f ((3 : ℕ) • u)
      set X₄ : Y := f ((4 : ℕ) • u)
      set mk : 𝕜' := (m : 𝕜')
      have hmk_sub1 : mk - 1 ≠ 0 := by
        have hcast : ((m - 1 : ℕ) : 𝕜') = mk - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
        rw [← hcast]
        exact Nat.cast_ne_zero.mpr (by omega)
      have hmk_ne : mk ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have c1 : f (m • u) = (mk ^ 2) • X₁ := by
        rw [eq1, ← Nat.cast_smul_eq_nsmul 𝕜' (m * m) X₁, Nat.cast_mul, sq]
      have c2 : f ((m - 2) • u) + (mk - 1) • X₂ = (mk ^ 2) • X₁ := by
        have h := eq2
        rw [← Nat.cast_smul_eq_nsmul 𝕜' (m - 1) X₂, ← Nat.cast_smul_eq_nsmul 𝕜' (m * m) X₁,
          Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one, Nat.cast_mul, ← sq] at h
        exact h
      have c3 : f ((m - 2) • u) + X₄ + (mk - 2) • X₁ + (mk - 2) • X₃ =
          (2 * mk) • X₂ + (mk * (mk - 2)) • X₁ := by
        have h := eq3
        rw [← Nat.cast_smul_eq_nsmul 𝕜' (m - 2) X₁, ← Nat.cast_smul_eq_nsmul 𝕜' (m - 2) X₃,
          ← Nat.cast_smul_eq_nsmul 𝕜' (2 * m) X₂,
          ← Nat.cast_smul_eq_nsmul 𝕜' (m * (m - 2)) X₁, Nat.cast_sub (by omega : 2 ≤ m),
          Nat.cast_ofNat, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul,
          Nat.cast_sub (by omega : 2 ≤ m), Nat.cast_ofNat] at h
        exact h
      have c4 : f (m • u) + X₄ + (2 * (mk - 2)) • X₂ = mk • X₃ + (mk * (mk - 1)) • X₁ := by
        have h := eq4
        rw [← Nat.cast_smul_eq_nsmul 𝕜' (2 * (m - 2)) X₂, ← Nat.cast_smul_eq_nsmul 𝕜' m X₃,
          ← Nat.cast_smul_eq_nsmul 𝕜' (m * (m - 1)) X₁, Nat.cast_mul, Nat.cast_ofNat,
          Nat.cast_sub (by omega : 2 ≤ m), Nat.cast_ofNat, Nat.cast_mul,
          Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one] at h
        exact h
      have c5 : f ((m - 2) • u) + (2 : 𝕜') • X₄ + (3 * (mk - 3)) • X₂ =
          mk • X₃ + (mk * (mk - 1)) • X₁ := by
        have h := eq5
        rw [← Nat.cast_smul_eq_nsmul 𝕜' 2 X₄, ← Nat.cast_smul_eq_nsmul 𝕜' (3 * (m - 3)) X₂,
          ← Nat.cast_smul_eq_nsmul 𝕜' m X₃, ← Nat.cast_smul_eq_nsmul 𝕜' (m * (m - 1)) X₁,
          Nat.cast_ofNat, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega : 3 ≤ m),
          Nat.cast_ofNat, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one] at h
        exact h
      -- From `c4` and `c1`, `X₄ + (2 * mk - 4) • X₂ + mk • X₁ = mk • X₃`
      have hX3 : mk • X₃ = X₄ + (2 * mk - 4) • X₂ + mk • X₁ := by
        rw [c1] at c4
        have hsub := congr_arg (fun z : Y ↦ z - (mk * (mk - 1)) • X₁) c4
        simp only [add_sub_cancel_right] at hsub
        rw [← hsub]
        have h1 : (mk ^ 2) • X₁ - (mk * (mk - 1)) • X₁ = mk • X₁ := by
          rw [← sub_smul]
          congr 1
          ring
        have h2 : (2 * (mk - 2)) • X₂ = (2 * mk - 4) • X₂ := by
          congr 1
          ring
        rw [h2]
        calc
          (mk ^ 2) • X₁ + X₄ + (2 * mk - 4) • X₂ - (mk * (mk - 1)) • X₁
            = X₄ + (2 * mk - 4) • X₂ + ((mk ^ 2) • X₁ - (mk * (mk - 1)) • X₁) := by abel
          _ = X₄ + (2 * mk - 4) • X₂ + mk • X₁ := by rw [h1]
      -- From `c5` and `c2` and `hX3`, `X₄ = (4 : 𝕜') • X₂`
      have hX4 : X₄ = (4 : 𝕜') • X₂ := by
        have hsub := congr_arg (fun z : Y ↦ z - (f ((m - 2) • u) + (mk - 1) • X₂)) c5
        rw [c2, hX3] at hsub
        have hlhs : f ((m - 2) • u) + (2 : 𝕜') • X₄ + (3 * (mk - 3)) • X₂ -
            (f ((m - 2) • u) + (mk - 1) • X₂) =
            (2 : 𝕜') • X₄ + (2 * mk - 8) • X₂ := by
          have hc : (3 * (mk - 3) - (mk - 1)) • X₂ = (2 * mk - 8) • X₂ := by
            congr 1
            ring
          rw [sub_smul] at hc
          calc
            f ((m - 2) • u) + (2 : 𝕜') • X₄ + (3 * (mk - 3)) • X₂ -
                (f ((m - 2) • u) + (mk - 1) • X₂)
              = (2 : 𝕜') • X₄ + ((3 * (mk - 3)) • X₂ - (mk - 1) • X₂) := by abel
            _ = (2 : 𝕜') • X₄ + (2 * mk - 8) • X₂ := by rw [hc]
        have hrhs : X₄ + (2 * mk - 4) • X₂ + mk • X₁ + (mk * (mk - 1)) • X₁ - (mk ^ 2) • X₁ =
            X₄ + (2 * mk - 4) • X₂ := by
          have hc : (mk + mk * (mk - 1) - mk ^ 2) • X₁ = 0 := by
            have : mk + mk * (mk - 1) - mk ^ 2 = 0 := by ring
            rw [this, zero_smul]
          rw [sub_smul, add_smul] at hc
          calc
            X₄ + (2 * mk - 4) • X₂ + mk • X₁ + (mk * (mk - 1)) • X₁ - (mk ^ 2) • X₁
              = X₄ + (2 * mk - 4) • X₂ + (mk • X₁ + (mk * (mk - 1)) • X₁ - (mk ^ 2) • X₁) := by
                abel
            _ = X₄ + (2 * mk - 4) • X₂ + 0 := by rw [hc]
            _ = X₄ + (2 * mk - 4) • X₂ := add_zero _
        have hsub' : f ((m - 2) • u) + (2 : 𝕜') • X₄ + (3 * (mk - 3)) • X₂ -
            (f ((m - 2) • u) + (mk - 1) • X₂) =
            X₄ + (2 * mk - 4) • X₂ + mk • X₁ + (mk * (mk - 1)) • X₁ - (mk ^ 2) • X₁ := by
          rw [c2]
          exact hsub
        rw [hlhs, hrhs] at hsub'
        have hsub2 := congr_arg (fun z : Y ↦ z - X₄ - (2 * mk - 8) • X₂) hsub'
        have hl2 : (2 : 𝕜') • X₄ + (2 * mk - 8) • X₂ - X₄ - (2 * mk - 8) • X₂ = X₄ := by
          have : (2 : 𝕜') • X₄ = X₄ + X₄ := two_smul 𝕜' X₄
          rw [this]
          abel
        have hr2 : X₄ + (2 * mk - 4) • X₂ - X₄ - (2 * mk - 8) • X₂ = (4 : 𝕜') • X₂ := by
          have hc : ((2 * mk - 4) - (2 * mk - 8)) • X₂ = (4 : 𝕜') • X₂ := by
            congr 1
            ring
          rw [sub_smul] at hc
          calc
            X₄ + (2 * mk - 4) • X₂ - X₄ - (2 * mk - 8) • X₂
              = (2 * mk - 4) • X₂ - (2 * mk - 8) • X₂ := by abel
            _ = (4 : 𝕜') • X₂ := hc
        rw [hl2, hr2] at hsub2
        exact hsub2
      -- Plug `hX4` into `hX3` to get `X₃ = (2 : 𝕜') • X₂ + X₁`, then plug into `c3 - c2`
      have hX3' : X₃ = (2 : 𝕜') • X₂ + X₁ := by
        rw [hX4] at hX3
        have hcomb : (4 : 𝕜') • X₂ + (2 * mk - 4) • X₂ + mk • X₁ =
            mk • ((2 : 𝕜') • X₂ + X₁) := by
          rw [smul_add, smul_smul, ← add_smul]
          congr 2
          ring
        rw [hcomb] at hX3
        have hmul := congr_arg (fun z : Y ↦ mk⁻¹ • z) hX3
        rw [smul_smul, smul_smul, inv_mul_cancel₀ hmk_ne, one_smul, one_smul] at hmul
        exact hmul
      have hsub32 := congr_arg (fun z : Y ↦ z - (f ((m - 2) • u) + (mk - 1) • X₂)) c3
      rw [c2, hX4, hX3'] at hsub32
      have hfinal : (mk - 1) • (X₂ - (4 : 𝕜') • X₁) = 0 := by
        have hlhs : f ((m - 2) • u) + (4 : 𝕜') • X₂ + (mk - 2) • X₁ +
            (mk - 2) • ((2 : 𝕜') • X₂ + X₁) - (f ((m - 2) • u) + (mk - 1) • X₂) =
            (mk + 1) • X₂ + (2 * mk - 4) • X₁ := by
          rw [smul_add, smul_smul]
          have hc2 : (4 : 𝕜') • X₂ + ((mk - 2) * 2) • X₂ - (mk - 1) • X₂ =
              (mk + 1) • X₂ := by
            rw [← add_smul, ← sub_smul]
            congr 1
            ring
          have hc1 : (mk - 2) • X₁ + (mk - 2) • X₁ = (2 * mk - 4) • X₁ := by
            rw [← add_smul]
            congr 1
            ring
          calc
            f ((m - 2) • u) + (4 : 𝕜') • X₂ + (mk - 2) • X₁ +
                (((mk - 2) * 2) • X₂ + (mk - 2) • X₁) - (f ((m - 2) • u) + (mk - 1) • X₂)
              = ((4 : 𝕜') • X₂ + ((mk - 2) * 2) • X₂ - (mk - 1) • X₂) +
                  ((mk - 2) • X₁ + (mk - 2) • X₁) := by abel
            _ = (mk + 1) • X₂ + (2 * mk - 4) • X₁ := by rw [hc2, hc1]
        have hrhs : (2 * mk) • X₂ + (mk * (mk - 2)) • X₁ - (mk ^ 2) • X₁ =
            (2 * mk) • X₂ + (-2 * mk) • X₁ := by
          have hc1 : (mk * (mk - 2) - mk ^ 2) • X₁ = (-2 * mk) • X₁ := by
            congr 1
            ring
          rw [sub_smul] at hc1
          calc
            (2 * mk) • X₂ + (mk * (mk - 2)) • X₁ - (mk ^ 2) • X₁
              = (2 * mk) • X₂ + ((mk * (mk - 2)) • X₁ - (mk ^ 2) • X₁) := by abel
            _ = (2 * mk) • X₂ + (-2 * mk) • X₁ := by rw [hc1]
        have hsub32' : f ((m - 2) • u) + (4 : 𝕜') • X₂ + (mk - 2) • X₁ +
            (mk - 2) • ((2 : 𝕜') • X₂ + X₁) - (f ((m - 2) • u) + (mk - 1) • X₂) =
            (2 * mk) • X₂ + (mk * (mk - 2)) • X₁ - (mk ^ 2) • X₁ := by
          rw [c2]
          exact hsub32
        rw [hlhs, hrhs] at hsub32'
        have hdiff0 := congr_arg (fun z : Y ↦ z - ((mk + 1) • X₂ + (2 * mk - 4) • X₁)) hsub32'
        rw [sub_self] at hdiff0
        have heq_form : (2 * mk) • X₂ + (-2 * mk) • X₁ - ((mk + 1) • X₂ + (2 * mk - 4) • X₁) =
            (mk - 1) • (X₂ - (4 : 𝕜') • X₁) := by
          rw [smul_sub, smul_smul]
          have hc2 : (2 * mk - (mk + 1)) • X₂ = (mk - 1) • X₂ := by
            congr 1
            ring
          have hc1 : (-2 * mk - (2 * mk - 4)) • X₁ = -(((mk - 1) * 4) • X₁) := by
            rw [← neg_smul]
            congr 1
            ring
          rw [sub_smul] at hc2 hc1
          calc
            (2 * mk) • X₂ + (-2 * mk) • X₁ - ((mk + 1) • X₂ + (2 * mk - 4) • X₁)
              = ((2 * mk) • X₂ - (mk + 1) • X₂) + ((-2 * mk) • X₁ - (2 * mk - 4) • X₁) := by
                abel
            _ = (mk - 1) • X₂ + -(((mk - 1) * 4) • X₁) := by rw [hc2, hc1]
            _ = (mk - 1) • X₂ - ((mk - 1) * 4) • X₁ := (sub_eq_add_neg _ _).symm
        rw [heq_form] at hdiff0
        exact hdiff0.symm
      have hmul := congr_arg (fun z : Y ↦ (mk - 1)⁻¹ • z) hfinal
      rw [smul_smul, inv_mul_cancel₀ hmk_sub1, one_smul, smul_zero, sub_eq_zero] at hmul
      rw [← Nat.cast_smul_eq_nsmul 𝕜' 4 X₁, Nat.cast_ofNat]
      exact hmul
    -- Finally prove `IsQuadraticOn E f` and conclude `IsMultiQuadraticOn m E f`
    have hquad : IsQuadraticOn E f := by
      intro u hu v hv
      rcases eq_or_ne u 0 with rfl | hu0
      · rw [zero_add, zero_sub, hf0, h_even v hv, nsmul_zero, zero_add, two_nsmul]
      · rcases eq_or_ne v 0 with rfl | hv0
        · rw [add_zero, sub_zero, hf0, nsmul_zero, add_zero, two_nsmul]
        · have h := h_all_nz
            (fun i : Fin m ↦ if i.1 = 0 then u else if i.1 = 1 then -u else v)
            (fun i ↦ by
              split_ifs
              · exact ⟨hu, hu0⟩
              · exact ⟨hE.neg_mem hu, neg_ne_zero.mpr hu0⟩
              · exact ⟨hv, hv0⟩)
          rw [multiQuadraticDefect_twoEntryTuple hm3 hf0 u (-u) v, sub_eq_zero] at h
          have esum : u + -u + (m - 2) • v = (m - 2) • v := by abel
          have ediff1 : u - -u = (2 : ℕ) • u := by module
          have ediff2 : -u - v = -(u + v) := by abel
          rw [esum, ediff1, ediff2, h_even (u + v) (hE.add_mem hu hv), h_even u hu] at h
          -- Substitute `f ((2 : ℕ) • u) = (4 : ℕ) • f u` and `f ((m - 2) • v)`
          have hmv : f ((m - 2) • v) = (m * m - 4 * (m - 1)) • f v := by
            have h2 := h_all_nz (fun i : Fin m ↦ if i.1 = 0 then -v else v) (fun i ↦ by
              split_ifs
              · exact ⟨hE.neg_mem hv, neg_ne_zero.mpr hv0⟩
              · exact ⟨hv, hv0⟩)
            have h2v := h_double v hv hv0
            have h2eq : (fun i : Fin m ↦ if i.1 = 0 then -v else v) =
                (fun i : Fin m ↦ if i.1 = 0 then -v else if i.1 = 1 then v else v) := by
              ext i
              split_ifs <;> rfl
            rw [h2eq, multiQuadraticDefect_twoEntryTuple hm3 hf0 (-v) v v, sub_eq_zero] at h2
            have es : -v + v + (m - 2) • v = (m - 2) • v := by abel
            have ed : -v - v = -((2 : ℕ) • v) := by module
            rw [es, ed, sub_self, hf0, nsmul_zero, add_zero, h_even _ (hE.nsmul_mem 2 hv),
              h_even v hv, h2v] at h2
            change f ((m - 2) • v) + (4 : ℕ) • f v + (m - 2) • ((4 : ℕ) • f v) =
              m • (f v + f v + (m - 2) • f v) at h2
            have hcomb : (4 : ℕ) • f v + (m - 2) • ((4 : ℕ) • f v) = (4 * (m - 1)) • f v := by
              rw [← mul_nsmul', mul_comm (m - 2) 4]
              nth_rw 1 [← mul_one 4]
              rw [← add_nsmul]
              congr 1
              have : 1 + (m - 2) = m - 1 := by omega
              calc
                4 * 1 + 4 * (m - 2) = 4 * (1 + (m - 2)) := (Nat.mul_add _ _ _).symm
                _ = 4 * (m - 1) := by rw [this]
            have hrhs : m • (f v + f v + (m - 2) • f v) = (m * m) • f v := by
              nth_rw 1 [← one_nsmul (f v)]
              nth_rw 2 [← one_nsmul (f v)]
              rw [← add_nsmul, ← add_nsmul, ← mul_nsmul']
              congr 1
              have : 1 + 1 + (m - 2) = m := by omega
              rw [this]
            rw [add_assoc, hcomb, hrhs] at h2
            have hle : 4 * (m - 1) ≤ m * m := by
              have h1 : 4 * (m - 1) ≤ 4 * m := Nat.mul_le_mul_left 4 (Nat.sub_le m 1)
              have h2' : 4 * m ≤ m * m + 4 := by
                have hm_int : (3 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm3
                have : (4 : ℤ) * (m : ℤ) ≤ (m : ℤ) * (m : ℤ) + 4 := by nlinarith
                exact_mod_cast this
              omega
            have hsub : (m * m - 4 * (m - 1)) • f v + (4 * (m - 1)) • f v = (m * m) • f v := by
              rw [← add_nsmul, Nat.sub_add_cancel hle]
            exact add_right_cancel (h2.trans hsub.symm)
          rw [hmv, h_double u hu hu0] at h
          -- Convert to `𝕜'`-scalar multiples and cancel `(m : 𝕜') - 2`
          set mk : 𝕜' := (m : 𝕜')
          have hmk2 : mk - 2 ≠ 0 := by
            have hcast : ((m - 2 : ℕ) : 𝕜') = mk - 2 := by
              rw [Nat.cast_sub (by omega : 2 ≤ m), Nat.cast_ofNat]
            rw [← hcast]
            exact Nat.cast_ne_zero.mpr (by omega)
          have hle_sub : 4 * (m - 1) ≤ m * m := by
            have h1 : 4 * (m - 1) ≤ 4 * m := Nat.mul_le_mul_left 4 (Nat.sub_le m 1)
            have hm_int : (3 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm3
            have h2' : (4 : ℤ) * (m : ℤ) ≤ (m : ℤ) * (m : ℤ) + 4 := by nlinarith
            have h2'' : 4 * m ≤ m * m + 4 := by exact_mod_cast h2'
            omega
          rw [← Nat.cast_smul_eq_nsmul 𝕜' (m * m - 4 * (m - 1)) (f v),
            ← Nat.cast_smul_eq_nsmul 𝕜' 4 (f u),
            ← Nat.cast_smul_eq_nsmul 𝕜' (m - 2) (f (u - v)),
            ← Nat.cast_smul_eq_nsmul 𝕜' (m - 2) (f (u + v)),
            ← Nat.cast_smul_eq_nsmul 𝕜' m (f u + f u + (m - 2) • f v),
            ← Nat.cast_smul_eq_nsmul 𝕜' (m - 2) (f v),
            Nat.cast_sub hle_sub, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat,
            Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one,
            Nat.cast_sub (by omega : 2 ≤ m), Nat.cast_ofNat] at h
          have hlin : (mk - 2) • (f (u + v) + f (u - v) - ((2 : 𝕜') • f u + (2 : 𝕜') • f v)) =
              0 := by
            rw [smul_sub, smul_add, smul_add, smul_smul, smul_smul]
            have hc1 : (mk ^ 2 - 4 * (mk - 1)) • f v + (mk - 2) • f (u + v) +
                (mk - 2) • f (u - v) = mk • (f u + f u + (mk - 2) • f v) - (4 : 𝕜') • f u := by
              rw [sq]
              have h' : ((mk * mk - 4 * (mk - 1)) • f v + (mk - 2) • f (u + v) +
                  (mk - 2) • f (u - v)) + (4 : 𝕜') • f u =
                  mk • (f u + f u + (mk - 2) • f v) := by
                calc
                  ((mk * mk - 4 * (mk - 1)) • f v + (mk - 2) • f (u + v) +
                      (mk - 2) • f (u - v)) + (4 : 𝕜') • f u
                    = (mk * mk - 4 * (mk - 1)) • f v + (4 : 𝕜') • f u +
                        (mk - 2) • f (u - v) + (mk - 2) • f (u + v) := by abel
                  _ = mk • (f u + f u + (mk - 2) • f v) := h
              exact eq_sub_of_add_eq h'
            have hc2 : mk • (f u + f u + (mk - 2) • f v) - (4 : 𝕜') • f u -
                (mk ^ 2 - 4 * (mk - 1)) • f v =
                ((mk - 2) * 2) • f u + ((mk - 2) * 2) • f v := by
              rw [smul_add, smul_add, smul_smul]
              have hu_c : (mk + mk - 4) • f u = ((mk - 2) * 2) • f u := by
                congr 1
                ring
              have hv_c : (mk * (mk - 2) - (mk ^ 2 - 4 * (mk - 1))) • f v =
                  ((mk - 2) * 2) • f v := by
                congr 1
                ring
              rw [sub_smul, add_smul] at hu_c
              rw [sub_smul] at hv_c
              calc
                mk • f u + mk • f u + (mk * (mk - 2)) • f v - (4 : 𝕜') • f u -
                    (mk ^ 2 - 4 * (mk - 1)) • f v
                  = (mk • f u + mk • f u - (4 : 𝕜') • f u) +
                      ((mk * (mk - 2)) • f v - (mk ^ 2 - 4 * (mk - 1)) • f v) := by abel
                _ = ((mk - 2) * 2) • f u + ((mk - 2) * 2) • f v := by rw [hu_c, hv_c]
            calc
              (mk - 2) • f (u + v) + (mk - 2) • f (u - v) -
                  (((mk - 2) * 2) • f u + ((mk - 2) * 2) • f v)
                = ((mk ^ 2 - 4 * (mk - 1)) • f v + (mk - 2) • f (u + v) +
                    (mk - 2) • f (u - v)) - (mk ^ 2 - 4 * (mk - 1)) • f v -
                    (((mk - 2) * 2) • f u + ((mk - 2) * 2) • f v) := by abel
              _ = (mk • (f u + f u + (mk - 2) • f v) - (4 : 𝕜') • f u -
                    (mk ^ 2 - 4 * (mk - 1)) • f v) -
                    (((mk - 2) * 2) • f u + ((mk - 2) * 2) • f v) := by rw [hc1]
              _ = 0 := by rw [hc2, sub_self]
          have hmul := congr_arg (fun z : Y ↦ (mk - 2)⁻¹ • z) hlin
          rw [smul_smul, inv_mul_cancel₀ hmk2, one_smul, smul_zero, sub_eq_zero,
            two_smul, two_smul, ← two_nsmul, ← two_nsmul] at hmul
          exact hmul
    exact isMultiQuadraticOn_of_isQuadraticOn (𝕜' := 𝕜') hE hquad m

/-- **Corollary 4** (line 605 of `arXiv:2410.09082`, restricted domain `E \ {0}`):
hyperstability of the $m$-dimensional quadratic functional equation (`2 ≤ m`) in a normed/Banach
space `Y` under the power-product control `θ * ∏ i, ‖x i‖ ^ p` (`p < 0`) for
`x₁, ..., x_m ∈ E \ {0}`, assuming `∃ w ∈ E, w ≠ 0`. -/
theorem hyperstability_multi_quadratic_banach_rpow_ne_zero {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {E : Set X} (hE : IsSymmetricLinearClosed 𝕜 E) (hE_ne : ∃ w ∈ E, w ≠ 0) {m : ℕ}
    (hm : 2 ≤ m) {θ p : ℝ} (hp : p < 0) {f : X → Y}
    (hf : ∀ x : Fin m → X, (∀ i : Fin m, x i ∈ E ∧ x i ≠ 0) →
      ‖multiQuadraticDefect m f x‖ ≤ θ * ∏ i : Fin m, ‖x i‖ ^ p) :
    IsMultiQuadraticOn m E f :=
  hyperstability_multi_quadratic_rpow_ne_zero (𝕜' := ℝ) hE hE_ne (IsConvexModular.ofNormedSpace ℝ)
    (hasDeltaCondition_ofNormedSpace ℝ two_pos) hm hp hf

end MultiQuadraticRestricted

end Papers.arxiv_2410_09082
