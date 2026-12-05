module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos Gustavo Moreira, Jinghua Xi and
   Yiwei Zhang, "Graphs of continuous but non-affine functions are never self-similar",
   arXiv:2410.12962 (v1), https://arxiv.org/abs/2410.12962v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_12962.LipschitzCover

import Mathlib.Analysis.Calculus.Rademacher

/-!
# Affine Rigidity of Self-Similar Continuous Function Graphs

Formalization of Section 3.4 (`claimfinal`, `lem:attacher`, `thm:maintheormrigidity`) and
Section 1 Takagi-function witness (`fig:takagi`, `main.tex:800, 846`) of C. G. Moreira, J. Xi, and
Y. Zhang, *Graphs of continuous but non-affine functions are never self-similar*
(`arXiv:2410.12962`), together with the full `O(2)` generalization via Rademacher's theorem and
Bandt–Kravchenko blowup:

1. **Slope preservation and rotation-similitude attacher (`claimfinal`, `lem_attacher_rot`)**:
   Every contracting rotation similitude preserving a continuous function graph on `[0, 1]`
   preserves secant slopes (`claimfinal`). For any self-similar graph under rotation similitudes,
   every subinterval `[a, b] ⊆ [0, 1]` contains a word subinterval `[s, t]` around `(a + b) / 2`
   of comparable length `c * (b - a) ≤ t - s ≤ (1 / 2) * (b - a)` whose secant slope equals
   `f 1 - f 0` (`lem_attacher_rot`).
2. **Binary Cantor-stage rigidity for `IsSelfSimilarRot` (`cantorStage`,
   `isAffineOn_imp_isSelfSimilarRot`, `thm_maintheormrigidity_rot`,
   `thm_maintheormrigidity_rot_Icc`)**:
   Iterative splitting of `[a, b]` produces `2 ^ n` complementary intervals with total length
   at most `(1 - c) ^ n * (b - a)` and exact discrepancy conservation; combining with
   `prop_Vitalicovering_rot` proves `IsAffineOn f (Set.Icc 0 1)` and the full equivalence
   `thm_maintheormrigidity_rot` / `thm_maintheormrigidity_rot_Icc`.
3. **General `O(2)` rigidity (`thm_maintheormrigidity_zero_one`, `thm_maintheormrigidity_Icc`,
   `thm_maintheormrigidity`, `cor_non_affine_not_selfSimilar`, `lem_attacher`)**:
   Applying `prop_Vitalicovering` and Rademacher's theorem (`LipschitzWith.ae_differentiableAt`) to
   the clamped extension of `f` produces an interior differentiability point `x₀ ∈ (0, 1)`; a
   subsequential word blowup via `exists_pair_ortho_covering_wordOrtho` forces the entire graph to
   lie on an affine line, yielding the complete `O(2)` rigidity theorem on any compact interval
   `I ⊆ ℝ`.
4. **Benchmark and non-vacuity witnesses (`witness_affine_selfSimilarRot`,
   `witness_abs_not_selfSimilar`, `takagiFun`, `witness_takagi_not_selfSimilar`)**:
   Explicit positive affine witness, non-self-similar V-shaped graph, and the continuous
   nowhere-differentiable Takagi function.

## Main declarations

* `Papers.arxiv_2410_12962.claimfinal`
* `Papers.arxiv_2410_12962.lem_attacher_rot`
* `Papers.arxiv_2410_12962.cantorStage`
* `Papers.arxiv_2410_12962.isAffineOn_imp_isSelfSimilarRot`
* `Papers.arxiv_2410_12962.isAffineOn_imp_isSelfSimilar`
* `Papers.arxiv_2410_12962.thm_maintheormrigidity_rot`
* `Papers.arxiv_2410_12962.thm_maintheormrigidity_rot_Icc`
* `Papers.arxiv_2410_12962.thm_maintheormrigidity_zero_one`
* `Papers.arxiv_2410_12962.thm_maintheormrigidity_Icc`
* `Papers.arxiv_2410_12962.thm_maintheormrigidity`
* `Papers.arxiv_2410_12962.cor_non_affine_not_selfSimilar`
* `Papers.arxiv_2410_12962.lem_attacher`
* `Papers.arxiv_2410_12962.witness_affine_selfSimilarRot`
* `Papers.arxiv_2410_12962.witness_abs_not_selfSimilar`
* `Papers.arxiv_2410_12962.takagiFun`
* `Papers.arxiv_2410_12962.takagiFun_def`
* `Papers.arxiv_2410_12962.takagiFun_apply`
* `Papers.arxiv_2410_12962.continuous_takagiFun`
* `Papers.arxiv_2410_12962.takagiFun_zero`
* `Papers.arxiv_2410_12962.takagiFun_one`
* `Papers.arxiv_2410_12962.takagiFun_half`
* `Papers.arxiv_2410_12962.not_isAffineOn_takagiFun`
* `Papers.arxiv_2410_12962.witness_takagi_not_selfSimilar`

## Source correspondence

* `main.tex`:
  - `\label{claimfinal}` (lines 1530–1539): `Papers.arxiv_2410_12962.claimfinal`.
  - `\label{lem:attacher}` (lines 1496–1575): `Papers.arxiv_2410_12962.lem_attacher_rot`,
    `Papers.arxiv_2410_12962.lem_attacher`.
  - `\label{thm:maintheormrigidity}` (lines 837–843, 1587–1651):
    `Papers.arxiv_2410_12962.cantorStage`,
    `Papers.arxiv_2410_12962.isAffineOn_imp_isSelfSimilarRot`,
    `Papers.arxiv_2410_12962.thm_maintheormrigidity_rot`,
    `Papers.arxiv_2410_12962.thm_maintheormrigidity_rot_Icc`,
    `Papers.arxiv_2410_12962.thm_maintheormrigidity_zero_one`,
    `Papers.arxiv_2410_12962.thm_maintheormrigidity_Icc`,
    `Papers.arxiv_2410_12962.thm_maintheormrigidity`,
    `Papers.arxiv_2410_12962.cor_non_affine_not_selfSimilar`.
  - Takagi-function example (`lines 800, 846`, `\label{fig:takagi}`):
    `Papers.arxiv_2410_12962.takagiFun`,
    `Papers.arxiv_2410_12962.witness_takagi_not_selfSimilar`.
-/

public section

open Filter MeasureTheory Set
open scoped NNReal Real Topology

namespace Papers.arxiv_2410_12962

private lemma fin2_ext {x y : EuclideanSpace ℝ (Fin 2)} (h0 : x 0 = y 0) (h1 : x 1 = y 1) :
    x = y := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-! ### Section 1: Slope Preservation and Attacher Proposition (`claimfinal`, `lem:attacher`) -/

section Attacher

private lemma claimfinal_ordered {f : ℝ → ℝ} {r θ : ℝ} {b : EuclideanSpace ℝ (Fin 2)}
    (hr0 : r ≠ 0)
    (hO : planarClockRot θ = .refl ℝ (EuclideanSpace ℝ (Fin 2)) ∨ planarClockRot θ = .neg ℝ)
    {a b' u v : ℝ} (huv : u ≠ v)
    (ha : (!₂[a, f a] : EuclideanSpace ℝ (Fin 2)) =
      contractingSimilitude r (planarClockRot θ) b !₂[u, f u])
    (hb : (!₂[b', f b'] : EuclideanSpace ℝ (Fin 2)) =
      contractingSimilitude r (planarClockRot θ) b !₂[v, f v]) :
    a ≠ b' ∧ (f b' - f a) / (b' - a) = (f v - f u) / (v - u) := by
  have ha0 := congr_arg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) ha
  have ha1 := congr_arg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) ha
  have hb0 := congr_arg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) hb
  have hb1 := congr_arg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) hb
  have huv_sub : v - u ≠ 0 := sub_ne_zero.mpr huv.symm
  rcases hO with hrefl | hneg
  · simp only [contractingSimilitude_apply, hrefl, LinearIsometryEquiv.coe_refl, id_eq,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one] at ha0 ha1 hb0 hb1
    have hba0 : b' - a = r * (v - u) := by linarith
    have hba_ne : b' - a ≠ 0 := by rw [hba0]; exact mul_ne_zero hr0 huv_sub
    refine ⟨sub_ne_zero.mp hba_ne |>.symm, ?_⟩
    have hfba : f b' - f a = r * (f v - f u) := by linarith
    rw [hfba, hba0]
    field_simp [hr0, huv_sub]
  · simp only [contractingSimilitude_apply, hneg, LinearIsometryEquiv.coe_neg, PiLp.add_apply,
      PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one] at ha0 ha1 hb0 hb1
    have hba0 : b' - a = -r * (v - u) := by linarith
    have hba_ne : b' - a ≠ 0 := by rw [hba0]; exact mul_ne_zero (neg_ne_zero.mpr hr0) huv_sub
    refine ⟨sub_ne_zero.mp hba_ne |>.symm, ?_⟩
    have hfba : f b' - f a = -r * (f v - f u) := by linarith
    rw [hfba, hba0]
    field_simp [hr0, huv_sub]

/-- Slope preservation (`\label{claimfinal}`): any strict contracting rotation similitude mapping
the continuous graph of `f` on `[0, 1]` into itself preserves secant slopes between distinct
points. -/
theorem claimfinal {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1))
    {r θ : ℝ} {b : EuclideanSpace ℝ (Fin 2)} (hr0 : 0 < r) (hr1 : r < 1)
    (hSG : contractingSimilitude r (planarClockRot θ) b '' functionGraphOn f (Set.Icc 0 1) ⊆
      functionGraphOn f (Set.Icc 0 1))
    {a b' c d : ℝ} (hcd : c ≠ d)
    (hset : ({!₂[a, f a], !₂[b', f b']} : Set (EuclideanSpace ℝ (Fin 2))) =
      {contractingSimilitude r (planarClockRot θ) b !₂[c, f c],
       contractingSimilitude r (planarClockRot θ) b !₂[d, f d]}) :
    a ≠ b' ∧ (f b' - f a) / (b' - a) = (f d - f c) / (d - c) := by
  have hO := prop_rigidrotation hf hr0 hr1 rfl hSG
  let T := contractingSimilitude r (planarClockRot θ) b
  have hT_inj : Function.Injective T :=
    (isContractingSimilitude_contractingSimilitude hr0 hr1 (planarClockRot θ) b).injective
  have hcd_pt : (!₂[c, f c] : EuclideanSpace ℝ (Fin 2)) ≠ !₂[d, f d] := fun h ↦
    hcd (by simpa using congr_arg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h)
  have hq_ne : T !₂[c, f c] ≠ T !₂[d, f d] := fun h ↦ hcd_pt (hT_inj h)
  have hp1_mem : (!₂[a, f a] : EuclideanSpace ℝ (Fin 2)) ∈
      ({T !₂[c, f c], T !₂[d, f d]} : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [← hset]; exact Or.inl rfl
  have hp2_mem : (!₂[b', f b'] : EuclideanSpace ℝ (Fin 2)) ∈
      ({T !₂[c, f c], T !₂[d, f d]} : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [← hset]; exact Or.inr rfl
  have hq1_mem : T !₂[c, f c] ∈ ({!₂[a, f a], !₂[b', f b']} : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [hset]; exact Or.inl rfl
  have hq2_mem : T !₂[d, f d] ∈ ({!₂[a, f a], !₂[b', f b']} : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [hset]; exact Or.inr rfl
  rcases hp1_mem with h1 | h1 <;> rcases hp2_mem with h2 | h2
  · exfalso
    rcases hq2_mem with hq2 | hq2
    · exact hq_ne (hq2.trans h1).symm
    · exact hq_ne (hq2.trans h2).symm
  · exact claimfinal_ordered hr0.ne' hO hcd h1 h2
  · obtain ⟨hab, hslope⟩ := claimfinal_ordered hr0.ne' hO hcd.symm h1 h2
    refine ⟨hab, ?_⟩
    rw [hslope, ← neg_sub (f d) (f c), ← neg_sub d c, neg_div_neg_eq]
  · exfalso
    rcases hq1_mem with hq1 | hq1
    · exact hq_ne (hq1.trans h1)
    · exact hq_ne (hq1.trans h2)

private lemma word_endpoints_eq_image_zero_one {f : ℝ → ℝ} {r : ℝ}
    {O : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hO : O = .refl ℝ (EuclideanSpace ℝ (Fin 2)) ∨ O = .neg ℝ)
    (b : EuclideanSpace ℝ (Fin 2)) {s t : ℝ} (hlen : t - s = r)
    (himg : contractingSimilitude r O b '' functionGraphOn f (Set.Icc 0 1) =
      functionGraphOn f (Set.Icc s t)) :
    ({!₂[s, f s], !₂[t, f t]} : Set (EuclideanSpace ℝ (Fin 2))) =
      {contractingSimilitude r O b !₂[0, f 0], contractingSimilitude r O b !₂[1, f 1]} := by
  let T := contractingSimilitude r O b
  have h0G : (!₂[(0 : ℝ), f 0] : EuclideanSpace ℝ (Fin 2)) ∈ functionGraphOn f (Set.Icc 0 1) :=
    mem_functionGraphOn_iff.mpr ⟨⟨le_rfl, zero_le_one⟩, by simp⟩
  have h1G : (!₂[(1 : ℝ), f 1] : EuclideanSpace ℝ (Fin 2)) ∈ functionGraphOn f (Set.Icc 0 1) :=
    mem_functionGraphOn_iff.mpr ⟨⟨zero_le_one, le_rfl⟩, by simp⟩
  have hT0G : T !₂[(0 : ℝ), f 0] ∈ functionGraphOn f (Set.Icc s t) :=
    himg ▸ mem_image_of_mem T h0G
  have hT1G : T !₂[(1 : ℝ), f 1] ∈ functionGraphOn f (Set.Icc s t) :=
    himg ▸ mem_image_of_mem T h1G
  have hT0_mem := mem_functionGraphOn_iff.mp hT0G
  have hT1_mem := mem_functionGraphOn_iff.mp hT1G
  rcases hO with hO_eq | hO_eq
  · have hx0 : (T !₂[(0 : ℝ), f 0]) 0 = b 0 := by
      simp [T, hO_eq, contractingSimilitude_apply]
    have hx1 : (T !₂[(1 : ℝ), f 1]) 0 = r + b 0 := by
      simp [T, hO_eq, contractingSimilitude_apply]
    have h0s : (T !₂[(0 : ℝ), f 0]) 0 = s := by linarith [hT0_mem.1.1, hT1_mem.1.2]
    have h1t : (T !₂[(1 : ℝ), f 1]) 0 = t := by linarith [hT0_mem.1.1, hT1_mem.1.2]
    have hpt0 : T !₂[(0 : ℝ), f 0] = !₂[s, f s] :=
      fin2_ext h0s (by rw [hT0_mem.2, h0s]; simp)
    have hpt1 : T !₂[(1 : ℝ), f 1] = !₂[t, f t] :=
      fin2_ext h1t (by rw [hT1_mem.2, h1t]; simp)
    change ({!₂[s, f s], !₂[t, f t]} : Set (EuclideanSpace ℝ (Fin 2))) =
      {T !₂[(0 : ℝ), f 0], T !₂[(1 : ℝ), f 1]}
    rw [hpt0, hpt1]
  · have hx0 : (T !₂[(0 : ℝ), f 0]) 0 = b 0 := by
      simp [T, hO_eq, contractingSimilitude_apply]
    have hx1 : (T !₂[(1 : ℝ), f 1]) 0 = -r + b 0 := by
      simp [T, hO_eq, contractingSimilitude_apply]
    have h1s : (T !₂[(1 : ℝ), f 1]) 0 = s := by linarith [hT1_mem.1.1, hT0_mem.1.2]
    have h0t : (T !₂[(0 : ℝ), f 0]) 0 = t := by linarith [hT1_mem.1.1, hT0_mem.1.2]
    have hpt0 : T !₂[(0 : ℝ), f 0] = !₂[t, f t] :=
      fin2_ext h0t (by rw [hT0_mem.2, h0t]; simp)
    have hpt1 : T !₂[(1 : ℝ), f 1] = !₂[s, f s] :=
      fin2_ext h1s (by rw [hT1_mem.2, h1s]; simp)
    change ({!₂[s, f s], !₂[t, f t]} : Set (EuclideanSpace ℝ (Fin 2))) =
      {T !₂[(0 : ℝ), f 0], T !₂[(1 : ℝ), f 1]}
    rw [hpt0, hpt1, Set.pair_comm]

/-- Rotation-similitude attacher proposition (`\label{lem:attacher}`): if `f` is continuous on
`[0, 1]` and its graph satisfies `IsSelfSimilarRot`, then there is a uniform constant
`c ∈ (0, 1 / 2)` such that every nondegenerate compact subinterval `[a, b] ⊆ [0, 1]` contains a
subinterval `[s, t] ⊆ [a, b]` around `(a + b) / 2` with `c * (b - a) ≤ t - s ≤ (1 / 2) * (b - a)`
and secant slope `(f t - f s) / (t - s) = f 1 - f 0`. -/
theorem lem_attacher_rot {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1))
    (hself : IsSelfSimilarRot (functionGraphOn f (Set.Icc 0 1))) :
    ∃ c : ℝ, 0 < c ∧ c < 1 / 2 ∧
      ∀ {a b : ℝ}, 0 ≤ a → a < b → b ≤ 1 →
        ∃ s t : ℝ, s < t ∧ Set.Icc s t ⊆ Set.Icc a b ∧
          (a + b) / 2 ∈ Set.Icc s t ∧
          c * (b - a) ≤ t - s ∧ t - s ≤ (1 / 2) * (b - a) ∧
          (f t - f s) / (t - s) = f 1 - f 0 := by
  classical
  rw [isSelfSimilarRot_iff] at hself
  obtain ⟨_, k, S, hk_pos, hS_rot, hG_eq⟩ := hself
  choose r θ bS hr0 hr1 hS_eq using fun i ↦ isRotSimilitude_iff.mp (hS_rot i)
  have hSG : ∀ i, contractingSimilitude (r i) (planarClockRot (θ i)) (bS i) ''
      functionGraphOn f (Set.Icc 0 1) ⊆ functionGraphOn f (Set.Icc 0 1) := by
    intro i
    rw [← hS_eq i]
    calc S i '' functionGraphOn f (Set.Icc 0 1)
        ⊆ ⋃ j, S j '' functionGraphOn f (Set.Icc 0 1) :=
          Set.subset_iUnion (fun j ↦ S j '' functionGraphOn f (Set.Icc 0 1)) i
      _ = functionGraphOn f (Set.Icc 0 1) := hG_eq.symm
  have hS_fun : S = fun i ↦ contractingSimilitude (r i) (planarClockRot (θ i)) (bS i) :=
    funext hS_eq
  let i₀ : Fin k := ⟨0, hk_pos⟩
  have hk_ne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
  let r_min : ℝ := Finset.inf' Finset.univ hk_ne r
  let r_max : ℝ := Finset.sup' Finset.univ hk_ne r
  have hr_min_pos : 0 < r_min := (Finset.lt_inf'_iff hk_ne).mpr fun i _ ↦ hr0 i
  have hr_min_le : ∀ i, r_min ≤ r i := fun i ↦ Finset.inf'_le r (Finset.mem_univ i)
  have hr_min_lt1 : r_min < 1 := (hr_min_le i₀).trans_lt (hr1 i₀)
  have hr_max_lt1 : r_max < 1 := (Finset.sup'_lt_iff hk_ne).mpr fun i _ ↦ hr1 i
  have hr_le_max : ∀ i, r i ≤ r_max := fun i ↦ Finset.le_sup' r (Finset.mem_univ i)
  refine ⟨r_min / 2, half_pos hr_min_pos, by linarith, fun {a b} ha0 hab hb1 ↦ ?_⟩
  have hspec : ∀ α : List (Fin k), ∃ s t : ℝ,
      s < t ∧ t - s = wordRatio r α ∧ Set.Icc s t ⊆ Set.Icc 0 1 ∧
        wordMap S α '' functionGraphOn f (Set.Icc 0 1) = functionGraphOn f (Set.Icc s t) := by
    intro α
    obtain ⟨s, t, hst, hlen, hsub, _, hgr, _, _⟩ :=
      wordMap_framingRect_spec hf hr0 hr1 hSG α
    rw [← hS_fun] at hgr
    exact ⟨s, t, hst, hlen, hsub, hgr⟩
  choose u v huv_lt huv_len huv_sub huv_gr using hspec
  let m : ℝ := (a + b) / 2
  have hm01 : m ∈ Set.Icc (0 : ℝ) 1 := ⟨by dsimp only [m]; linarith, by dsimp only [m]; linarith⟩
  let P : ℕ → Prop := fun n ↦
    ∃ α : List (Fin k), α.length = n ∧ m ∈ Set.Icc (u α) (v α) ∧ v α - u α ≤ (b - a) / 2
  have hP_exists : ∃ n : ℕ, P n := by
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (half_pos (sub_pos.mpr hab)) hr_max_lt1
    have hm_pt : (!₂[m, f m] : EuclideanSpace ℝ (Fin 2)) ∈ functionGraphOn f (Set.Icc 0 1) :=
      mem_functionGraphOn_iff.mpr ⟨hm01, by simp⟩
    rw [iUnion_wordMap_list_eq S hG_eq N] at hm_pt
    simp only [Set.mem_iUnion, exists_prop] at hm_pt
    obtain ⟨α, hα_len, hα_mem⟩ := hm_pt
    change α.length = N at hα_len
    rw [huv_gr α, mem_functionGraphOn_iff] at hα_mem
    have hpow : wordRatio r α ≤ r_max ^ N := by
      have h1 := wordRatio_le_pow (fun i ↦ (hr0 i).le) hr_le_max α
      rwa [hα_len] at h1
    refine ⟨N, α, hα_len, by simpa using hα_mem.1, ?_⟩
    rw [huv_len α]
    exact hpow.trans hN.le
  let n_star : ℕ := Nat.find hP_exists
  obtain ⟨α, hα_len, hm_mem, hα_le⟩ := Nat.find_spec hP_exists
  have hn_pos : 0 < n_star := by
    by_contra h0
    have hn0 : n_star = 0 := by omega
    change α.length = n_star at hα_len
    rw [hn0, List.length_eq_zero_iff] at hα_len
    subst hα_len
    rw [huv_len [], wordRatio_nil] at hα_le
    linarith
  have hα_ne : α ≠ [] := fun hnil ↦ by
    rw [hnil, List.length_nil] at hα_len
    omega
  obtain ⟨i, α', rfl⟩ := List.exists_cons_of_ne_nil hα_ne
  have hα'_len : α'.length = n_star - 1 := by
    change (i :: α').length = n_star at hα_len
    simp [← hα_len]
  have hcons_sub : wordMap S (i :: α') '' functionGraphOn f (Set.Icc 0 1) ⊆
      wordMap S α' '' functionGraphOn f (Set.Icc 0 1) := by
    refine wordMap_cons_image_subset S ?_ α'
    rw [hS_fun]
    exact Set.mapsTo_iff_image_subset.mpr (hSG i)
  have hm_mem' : m ∈ Set.Icc (u α') (v α') := by
    have hm_gr : (!₂[m, f m] : EuclideanSpace ℝ (Fin 2)) ∈
        functionGraphOn f (Set.Icc (u (i :: α')) (v (i :: α'))) :=
      mem_functionGraphOn_iff.mpr ⟨hm_mem, by simp⟩
    rw [← huv_gr (i :: α')] at hm_gr
    have hm_gr' := hcons_sub hm_gr
    rw [huv_gr α', mem_functionGraphOn_iff] at hm_gr'
    simpa using hm_gr'.1
  have hnot_prev : ¬ P (n_star - 1) :=
    Nat.find_min hP_exists (Nat.sub_lt hn_pos Nat.zero_lt_one)
  have hα'_gt : (b - a) / 2 < v α' - u α' := by
    by_contra hle
    exact hnot_prev ⟨α', hα'_len, hm_mem', not_lt.mp hle⟩
  have hlen_lo : (r_min / 2) * (b - a) ≤ v (i :: α') - u (i :: α') := by
    rw [huv_len (i :: α'), wordRatio_cons]
    rw [huv_len α'] at hα'_gt
    have hmul : (b - a) / 2 * r_min ≤ wordRatio r α' * r i :=
      mul_le_mul hα'_gt.le (hr_min_le i) hr_min_pos.le (wordRatio_nonneg (fun j ↦ (hr0 j).le) α')
    linarith
  have hsub_ab : Set.Icc (u (i :: α')) (v (i :: α')) ⊆ Set.Icc a b := by
    intro x hx
    dsimp only [m] at hm_mem
    refine ⟨?_, ?_⟩ <;> linarith [hx.1, hx.2, hm_mem.1, hm_mem.2, hα_le]
  let α_full : List (Fin k) := i :: α'
  obtain ⟨bα, hbα⟩ := wordMap_contractingSimilitude r (fun j ↦ planarClockRot (θ j)) bS α_full
  let T := contractingSimilitude (wordRatio r α_full) (planarClockRot (wordClockAngle θ α_full)) bα
  have hT_eq : wordMap S α_full = T := by
    rw [hS_fun, hbα, wordOrtho_planarClockRot]
  have hT_sub : T '' functionGraphOn f (Set.Icc 0 1) ⊆ functionGraphOn f (Set.Icc 0 1) := by
    rw [← hT_eq]
    refine wordMap_image_subset_of_mapsTo S (fun j ↦ ?_) α_full
    rw [hS_fun]
    exact Set.mapsTo_iff_image_subset.mpr (hSG j)
  have hT_img : T '' functionGraphOn f (Set.Icc 0 1) =
      functionGraphOn f (Set.Icc (u α_full) (v α_full)) := by
    rw [← hT_eq]
    exact huv_gr α_full
  have hOα : planarClockRot (wordClockAngle θ α_full) = .refl ℝ (EuclideanSpace ℝ (Fin 2)) ∨
      planarClockRot (wordClockAngle θ α_full) = .neg ℝ := by
    rw [← wordOrtho_planarClockRot]
    exact wordOrtho_planarClockRot_eq_refl_or_neg hf hr0 hr1 hSG α_full
  have hset_eq := word_endpoints_eq_image_zero_one hOα bα (huv_len α_full) hT_img
  have hratio_lt1 : wordRatio r α_full < 1 :=
    wordRatio_lt_one_of_nonempty (fun j ↦ (hr0 j).le) hr1 (List.cons_ne_nil i α')
  have hslope := (claimfinal hf (wordRatio_pos hr0 α_full) hratio_lt1 hT_sub
    zero_ne_one hset_eq).2
  have hslope' : (f (v α_full) - f (u α_full)) / (v α_full - u α_full) = f 1 - f 0 := by
    simpa only [sub_zero, div_one] using hslope
  exact ⟨u α_full, v α_full, huv_lt α_full, hsub_ab, hm_mem, hlen_lo, by linarith, hslope'⟩

end Attacher

/-! ### Section 2: Cantor-Stage Rigidity for `IsSelfSimilarRot` -/

section CantorRigidity

/-- Binary Cantor-stage decomposition for a continuous graph satisfying `IsSelfSimilarRot`
(`\label{thm:maintheormrigidity}`): given `0 ≤ a < b ≤ 1`, produces `c ∈ (0, 1 / 2)` and a
sequence `stages n : Fin (2 ^ n) → ℝ × ℝ` of subintervals `[u_i, v_i] ⊆ [a, b]` whose total
length decays as `(1 - c) ^ n * (b - a)` while preserving the affine discrepancy
`(f b - f a) - (f 1 - f 0) * (b - a)` across stages. -/
theorem cantorStage {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1))
    (hself : IsSelfSimilarRot (functionGraphOn f (Set.Icc 0 1)))
    {a b : ℝ} (ha0 : 0 ≤ a) (hab : a < b) (hb1 : b ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ c < 1 / 2 ∧
      ∃ stages : (n : ℕ) → Fin (2 ^ n) → ℝ × ℝ, ∀ n : ℕ,
        (∀ i : Fin (2 ^ n), a ≤ (stages n i).1 ∧ (stages n i).1 ≤ (stages n i).2 ∧
          (stages n i).2 ≤ b) ∧
        (∑ i : Fin (2 ^ n), ((stages n i).2 - (stages n i).1) ≤ (1 - c) ^ n * (b - a)) ∧
        ((f b - f a) - (f 1 - f 0) * (b - a) =
          ∑ i : Fin (2 ^ n),
            ((f (stages n i).2 - f (stages n i).1) -
              (f 1 - f 0) * ((stages n i).2 - (stages n i).1))) := by
  classical
  obtain ⟨c, hc0, hc1, hattach⟩ := lem_attacher_rot hf hself
  let split : ℝ × ℝ → (ℝ × ℝ) × (ℝ × ℝ) := fun uv ↦
    if h : 0 ≤ uv.1 ∧ uv.1 < uv.2 ∧ uv.2 ≤ 1 then
      let s := Classical.choose (hattach h.1 h.2.1 h.2.2)
      let t := Classical.choose (Classical.choose_spec (hattach h.1 h.2.1 h.2.2))
      ((uv.1, s), (t, uv.2))
    else
      ((uv.1, uv.1), (uv.1, uv.1))
  have hsplit_spec : ∀ uv : ℝ × ℝ, a ≤ uv.1 → uv.1 ≤ uv.2 → uv.2 ≤ b →
      (a ≤ (split uv).1.1 ∧ (split uv).1.1 ≤ (split uv).1.2 ∧ (split uv).1.2 ≤ b) ∧
      (a ≤ (split uv).2.1 ∧ (split uv).2.1 ≤ (split uv).2.2 ∧ (split uv).2.2 ≤ b) ∧
      (((split uv).1.2 - (split uv).1.1) + ((split uv).2.2 - (split uv).2.1) ≤
        (1 - c) * (uv.2 - uv.1)) ∧
      (((f (split uv).1.2 - f (split uv).1.1) -
          (f 1 - f 0) * ((split uv).1.2 - (split uv).1.1)) +
        ((f (split uv).2.2 - f (split uv).2.1) -
          (f 1 - f 0) * ((split uv).2.2 - (split uv).2.1)) =
        (f uv.2 - f uv.1) - (f 1 - f 0) * (uv.2 - uv.1)) := by
    intro uv hau huv hvb
    rcases uv with ⟨u, v⟩
    dsimp only at hau huv hvb
    rcases eq_or_lt_of_le huv with huv_eq | huv_lt
    · subst huv_eq
      have hnot : ¬ (0 ≤ u ∧ u < u ∧ u ≤ 1) := fun h ↦ lt_irrefl u h.2.1
      change (a ≤ (split (u, u)).1.1 ∧ (split (u, u)).1.1 ≤ (split (u, u)).1.2 ∧
          (split (u, u)).1.2 ≤ b) ∧
        (a ≤ (split (u, u)).2.1 ∧ (split (u, u)).2.1 ≤ (split (u, u)).2.2 ∧
          (split (u, u)).2.2 ≤ b) ∧
        (((split (u, u)).1.2 - (split (u, u)).1.1) + ((split (u, u)).2.2 - (split (u, u)).2.1) ≤
          (1 - c) * (u - u)) ∧
        (((f (split (u, u)).1.2 - f (split (u, u)).1.1) -
            (f 1 - f 0) * ((split (u, u)).1.2 - (split (u, u)).1.1)) +
          ((f (split (u, u)).2.2 - f (split (u, u)).2.1) -
            (f 1 - f 0) * ((split (u, u)).2.2 - (split (u, u)).2.1)) =
          (f u - f u) - (f 1 - f 0) * (u - u))
      simp only [split, dite_eq_right hnot, sub_self, add_zero, mul_zero]
      exact ⟨⟨hau, le_rfl, hvb⟩, ⟨hau, le_rfl, hvb⟩, le_rfl, trivial⟩
    · have hcond : 0 ≤ u ∧ u < v ∧ v ≤ 1 := ⟨ha0.trans hau, huv_lt, hvb.trans hb1⟩
      let s := Classical.choose (hattach hcond.1 hcond.2.1 hcond.2.2)
      let hs_ex := Classical.choose_spec (hattach hcond.1 hcond.2.1 hcond.2.2)
      let t := Classical.choose hs_ex
      obtain ⟨hst, hsub, _, hlen_lo, _, hslope⟩ := Classical.choose_spec hs_ex
      have hsplit_eq' : split (u, v) = ((u, s), (t, v)) := by
        dsimp only [split]
        exact dite_eq_left hcond
      have hs_mem : s ∈ Set.Icc u v := hsub ⟨le_rfl, hst.le⟩
      have ht_mem : t ∈ Set.Icc u v := hsub ⟨hst.le, le_rfl⟩
      have hdiff_eq : f t - f s = (f 1 - f 0) * (t - s) := by
        have hts0 : t - s ≠ 0 := sub_ne_zero.mpr hst.ne'
        exact (div_eq_iff hts0).mp hslope
      rw [hsplit_eq']
      refine ⟨⟨hau, hs_mem.1, hs_mem.2.trans hvb⟩, ⟨hau.trans ht_mem.1, ht_mem.2, hvb⟩, ?_, ?_⟩
      · dsimp only
        linarith
      · dsimp only
        linarith
  let stages : (n : ℕ) → Fin (2 ^ n) → ℝ × ℝ := Nat.rec (fun _ ↦ (a, b))
    (fun n prev i ↦
      if h : i.1 < 2 ^ n then (split (prev ⟨i.1, h⟩)).1
      else (split (prev ⟨i.1 - 2 ^ n, by
        have hi : i.1 < 2 ^ n * 2 := by simpa [Nat.pow_succ] using i.2
        omega⟩)).2)
  have hstages_succ : ∀ (n : ℕ) (i : Fin (2 ^ (n + 1))),
      stages (n + 1) i =
        if h : i.1 < 2 ^ n then (split (stages n ⟨i.1, h⟩)).1
        else (split (stages n ⟨i.1 - 2 ^ n, by
          have hi : i.1 < 2 ^ n * 2 := by simpa [Nat.pow_succ] using i.2
          omega⟩)).2 := fun _ _ ↦ rfl
  have hsum_split : ∀ (n : ℕ) (g : ℝ × ℝ → ℝ),
      ∑ i : Fin (2 ^ (n + 1)), g (stages (n + 1) i) =
        ∑ j : Fin (2 ^ n), (g (split (stages n j)).1 + g (split (stages n j)).2) := by
    intro n g
    have h2 : 2 ^ n + 2 ^ n = 2 ^ (n + 1) := by rw [pow_succ, mul_two]
    have h1 : ∑ i : Fin (2 ^ (n + 1)), g (stages (n + 1) i) =
        ∑ i : Fin (2 ^ n + 2 ^ n), g (stages (n + 1) (Fin.cast h2 i)) :=
      (Fintype.sum_equiv (Fin.castOrderIso h2).toEquiv _ _ fun _ ↦ rfl).symm
    rw [h1, Fin.sum_univ_add]
    have hleft : ∀ j : Fin (2 ^ n),
        stages (n + 1) (Fin.cast h2 (Fin.castAdd (2 ^ n) j)) = (split (stages n j)).1 := by
      intro j
      have hj : (Fin.cast h2 (Fin.castAdd (2 ^ n) j)).1 < 2 ^ n := by simp [j.2]
      rw [hstages_succ n (Fin.cast h2 (Fin.castAdd (2 ^ n) j)), dite_eq_left hj]
      rfl
    have hright : ∀ j : Fin (2 ^ n),
        stages (n + 1) (Fin.cast h2 (Fin.natAdd (2 ^ n) j)) = (split (stages n j)).2 := by
      intro j
      have hj : ¬ (Fin.cast h2 (Fin.natAdd (2 ^ n) j)).1 < 2 ^ n := by simp
      rw [hstages_succ n (Fin.cast h2 (Fin.natAdd (2 ^ n) j)), dite_eq_right hj]
      have hidx : (⟨(Fin.cast h2 (Fin.natAdd (2 ^ n) j)).1 - 2 ^ n, by
          have hi : (Fin.cast h2 (Fin.natAdd (2 ^ n) j)).1 < 2 ^ n * 2 := by
            simp [Nat.pow_succ]
          omega⟩ : Fin (2 ^ n)) = j := Fin.ext (by simp)
      rw [hidx]
    simp only [hleft, hright, Finset.sum_add_distrib]
  refine ⟨c, hc0, hc1, stages, fun n ↦ ?_⟩
  induction n with
  | zero =>
    have huniv : (Finset.univ : Finset (Fin (2 ^ 0))) = {0} := by
      ext i; simp [Fin.eq_zero i]
    refine ⟨fun i ↦ ⟨le_rfl, hab.le, le_rfl⟩, ?_, ?_⟩
    · rw [huniv, Finset.sum_singleton]; simp [stages]
    · rw [huniv, Finset.sum_singleton]; simp [stages]
  | succ n ih =>
    obtain ⟨ih_mem, ih_len, ih_disc⟩ := ih
    refine ⟨fun i ↦ ?_, ?_, ?_⟩
    · by_cases hi : i.1 < 2 ^ n
      · have hval : stages (n + 1) i = (split (stages n ⟨i.1, hi⟩)).1 := by
          rw [hstages_succ, dite_eq_left hi]
        rw [hval]
        exact (hsplit_spec _ (ih_mem _).1 (ih_mem _).2.1 (ih_mem _).2.2).1
      · have hi' : i.1 - 2 ^ n < 2 ^ n := by
          have hi2 : i.1 < 2 ^ n * 2 := by simpa [Nat.pow_succ] using i.2
          omega
        have hval : stages (n + 1) i = (split (stages n ⟨i.1 - 2 ^ n, hi'⟩)).2 := by
          rw [hstages_succ, dite_eq_right hi]
        rw [hval]
        exact (hsplit_spec _ (ih_mem _).1 (ih_mem _).2.1 (ih_mem _).2.2).2.1
    · calc ∑ i : Fin (2 ^ (n + 1)), ((stages (n + 1) i).2 - (stages (n + 1) i).1)
          = ∑ j : Fin (2 ^ n), (((split (stages n j)).1.2 - (split (stages n j)).1.1) +
              ((split (stages n j)).2.2 - (split (stages n j)).2.1)) :=
            hsum_split n (fun uv ↦ uv.2 - uv.1)
        _ ≤ ∑ j : Fin (2 ^ n), (1 - c) * ((stages n j).2 - (stages n j).1) :=
            Finset.sum_le_sum fun j _ ↦
              (hsplit_spec _ (ih_mem j).1 (ih_mem j).2.1 (ih_mem j).2.2).2.2.1
        _ = (1 - c) * ∑ j : Fin (2 ^ n), ((stages n j).2 - (stages n j).1) := by
            rw [Finset.mul_sum]
        _ ≤ (1 - c) * ((1 - c) ^ n * (b - a)) :=
            mul_le_mul_of_nonneg_left ih_len (by linarith)
        _ = (1 - c) ^ (n + 1) * (b - a) := by rw [pow_succ']; ring
    · calc (f b - f a) - (f 1 - f 0) * (b - a)
          = ∑ j : Fin (2 ^ n), ((f (stages n j).2 - f (stages n j).1) -
              (f 1 - f 0) * ((stages n j).2 - (stages n j).1)) := ih_disc
        _ = ∑ j : Fin (2 ^ n), (((f (split (stages n j)).1.2 - f (split (stages n j)).1.1) -
                (f 1 - f 0) * ((split (stages n j)).1.2 - (split (stages n j)).1.1)) +
              ((f (split (stages n j)).2.2 - f (split (stages n j)).2.1) -
                (f 1 - f 0) * ((split (stages n j)).2.2 - (split (stages n j)).2.1))) :=
            Finset.sum_congr rfl fun j _ ↦
              ((hsplit_spec _ (ih_mem j).1 (ih_mem j).2.1 (ih_mem j).2.2).2.2.2).symm
        _ = ∑ i : Fin (2 ^ (n + 1)), ((f (stages (n + 1) i).2 - f (stages (n + 1) i).1) -
              (f 1 - f 0) * ((stages (n + 1) i).2 - (stages (n + 1) i).1)) :=
            (hsum_split n (fun uv ↦ (f uv.2 - f uv.1) - (f 1 - f 0) * (uv.2 - uv.1))).symm

/-- Any affine function on `[a₀, b₀]` (`a₀ ≤ b₀`) has a graph that is self-similar under
contracting rotation similitudes (`IsSelfSimilarRot`). -/
theorem isAffineOn_imp_isSelfSimilarRot {f : ℝ → ℝ} {a₀ b₀ : ℝ} (hab : a₀ ≤ b₀)
    (haff : IsAffineOn f (Set.Icc a₀ b₀)) :
    IsSelfSimilarRot (functionGraphOn f (Set.Icc a₀ b₀)) := by
  rw [isAffineOn_iff] at haff
  obtain ⟨α, β, hfac⟩ := haff
  have hf_cont : ContinuousOn f (Set.Icc a₀ b₀) :=
    ((continuous_const.mul continuous_id).add continuous_const).continuousOn.congr
      fun x hx ↦ hfac x hx
  let S₁ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    contractingSimilitude (1 / 2) (planarClockRot 0) ((1 / 2 : ℝ) • !₂[a₀, α * a₀ + β])
  let S₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    contractingSimilitude (1 / 2) (planarClockRot 0) ((1 / 2 : ℝ) • !₂[b₀, α * b₀ + β])
  let S : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := ![S₁, S₂]
  have hS_rot : ∀ i : Fin 2, IsRotSimilitude (S i) := fun i ↦ by
    fin_cases i
    · exact isRotSimilitude_iff.mpr ⟨1 / 2, 0, _, by norm_num, by norm_num, rfl⟩
    · exact isRotSimilitude_iff.mpr ⟨1 / 2, 0, _, by norm_num, by norm_num, rfl⟩
  refine isSelfSimilarRot_iff.mpr ⟨isCompact_functionGraphOn isCompact_Icc hf_cont,
    2, S, by norm_num, hS_rot, ?_⟩
  ext p
  simp only [Set.mem_iUnion, Fin.exists_fin_two, Set.mem_image, mem_functionGraphOn_iff,
    Matrix.cons_val_zero, Matrix.cons_val_one, S]
  constructor
  · rintro ⟨hp0, hp1⟩
    by_cases hmid : p 0 ≤ (a₀ + b₀) / 2
    · left
      let y : ℝ := 2 * p 0 - a₀
      have hy : y ∈ Set.Icc a₀ b₀ := ⟨by linarith [hp0.1], by linarith⟩
      refine ⟨!₂[y, f y], ⟨hy, by simp⟩, ?_⟩
      refine fin2_ext ?_ ?_
      · simp [S₁, contractingSimilitude_apply, planarClockRot_zero, y]; ring
      · simp only [S₁, contractingSimilitude_apply, planarClockRot_zero,
          LinearIsometryEquiv.coe_refl, id_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [hfac y hy, hp1, hfac (p 0) hp0]
        dsimp only [y]
        ring
    · right
      let y : ℝ := 2 * p 0 - b₀
      have hy : y ∈ Set.Icc a₀ b₀ := ⟨by linarith, by linarith [hp0.2]⟩
      refine ⟨!₂[y, f y], ⟨hy, by simp⟩, ?_⟩
      refine fin2_ext ?_ ?_
      · simp [S₂, contractingSimilitude_apply, planarClockRot_zero, y]; ring
      · simp only [S₂, contractingSimilitude_apply, planarClockRot_zero,
          LinearIsometryEquiv.coe_refl, id_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [hfac y hy, hp1, hfac (p 0) hp0]
        dsimp only [y]
        ring
  · rintro (⟨q, ⟨hq0, hq1⟩, rfl⟩ | ⟨q, ⟨hq0, hq1⟩, rfl⟩)
    · simp only [S₁, contractingSimilitude_apply, planarClockRot_zero, LinearIsometryEquiv.coe_refl,
        id_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      have hx_mem : (1 / 2 : ℝ) * q 0 + (1 / 2 : ℝ) * a₀ ∈ Set.Icc a₀ b₀ :=
        ⟨by linarith [hq0.1], by linarith [hq0.2, hab]⟩
      refine ⟨hx_mem, ?_⟩
      rw [hfac _ hx_mem, hq1, hfac (q 0) hq0]
      ring
    · simp only [S₂, contractingSimilitude_apply, planarClockRot_zero, LinearIsometryEquiv.coe_refl,
        id_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      have hx_mem : (1 / 2 : ℝ) * q 0 + (1 / 2 : ℝ) * b₀ ∈ Set.Icc a₀ b₀ :=
        ⟨by linarith [hq0.1, hab], by linarith [hq0.2]⟩
      refine ⟨hx_mem, ?_⟩
      rw [hfac _ hx_mem, hq1, hfac (q 0) hq0]
      ring

/-- Any affine function on `[a₀, b₀]` (`a₀ ≤ b₀`) has a self-similar graph (`IsSelfSimilar`). -/
theorem isAffineOn_imp_isSelfSimilar {f : ℝ → ℝ} {a₀ b₀ : ℝ} (hab : a₀ ≤ b₀)
    (haff : IsAffineOn f (Set.Icc a₀ b₀)) :
    IsSelfSimilar (functionGraphOn f (Set.Icc a₀ b₀)) :=
  (isAffineOn_imp_isSelfSimilarRot hab haff).isSelfSimilar

/-- Main rigidity theorem on `[0, 1]` for rotation similitudes (`\label{thm:maintheormrigidity}`):
a continuous function `f` on `[0, 1]` has a rotation-self-similar graph if and only if `f` is
affine on `[0, 1]`. -/
theorem thm_maintheormrigidity_rot {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1)) :
    IsSelfSimilarRot (functionGraphOn f (Set.Icc 0 1)) ↔ IsAffineOn f (Set.Icc 0 1) := by
  constructor
  · intro hself
    rw [isAffineOn_iff_const_slope zero_lt_one]
    intro a ha b hb hab
    obtain ⟨c, hc0, hc1, stages, hstages⟩ := cantorStage hf hself ha.1 hab hb.2
    have hLip := prop_Vitalicovering_rot hf hself
    let L : ℝ := 4 * oscillationOn f (Set.Icc 0 1)
    have hbound : ∀ n : ℕ,
        |(f b - f a) - (f 1 - f 0) * (b - a)| ≤
          (L + |f 1 - f 0|) * (1 - c) ^ n * (b - a) := by
      intro n
      obtain ⟨hmem, hlen, hdisc⟩ := hstages n
      rw [hdisc]
      calc |∑ i : Fin (2 ^ n), ((f (stages n i).2 - f (stages n i).1) -
            (f 1 - f 0) * ((stages n i).2 - (stages n i).1))|
          ≤ ∑ i : Fin (2 ^ n), |(f (stages n i).2 - f (stages n i).1) -
              (f 1 - f 0) * ((stages n i).2 - (stages n i).1)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin (2 ^ n), (L + |f 1 - f 0|) * ((stages n i).2 - (stages n i).1) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hi := hmem i
            have hu01 : (stages n i).1 ∈ Set.Icc (0 : ℝ) 1 :=
              ⟨ha.1.trans hi.1, (hi.2.1.trans hi.2.2).trans hb.2⟩
            have hv01 : (stages n i).2 ∈ Set.Icc (0 : ℝ) 1 :=
              ⟨ha.1.trans (hi.1.trans hi.2.1), hi.2.2.trans hb.2⟩
            have hdist := hLip.dist_le_mul (stages n i).2 hv01 (stages n i).1 hu01
            rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hi.2.1)] at hdist
            have hdist' : |f (stages n i).2 - f (stages n i).1| ≤
                L * ((stages n i).2 - (stages n i).1) := hdist
            calc |(f (stages n i).2 - f (stages n i).1) -
                  (f 1 - f 0) * ((stages n i).2 - (stages n i).1)|
                ≤ |f (stages n i).2 - f (stages n i).1| +
                    |(f 1 - f 0) * ((stages n i).2 - (stages n i).1)| := abs_sub _ _
              _ = |f (stages n i).2 - f (stages n i).1| +
                    |f 1 - f 0| * ((stages n i).2 - (stages n i).1) := by
                  rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hi.2.1)]
              _ ≤ L * ((stages n i).2 - (stages n i).1) +
                    |f 1 - f 0| * ((stages n i).2 - (stages n i).1) := add_le_add hdist' le_rfl
              _ = (L + |f 1 - f 0|) * ((stages n i).2 - (stages n i).1) := by ring
        _ = (L + |f 1 - f 0|) * ∑ i : Fin (2 ^ n), ((stages n i).2 - (stages n i).1) := by
            rw [Finset.mul_sum]
        _ ≤ (L + |f 1 - f 0|) * ((1 - c) ^ n * (b - a)) :=
            mul_le_mul_of_nonneg_left hlen (by
              have hL0 : 0 ≤ L := mul_nonneg (by norm_num) (oscillationOn_nonneg f (Set.Icc 0 1))
              linarith [abs_nonneg (f 1 - f 0)])
        _ = (L + |f 1 - f 0|) * (1 - c) ^ n * (b - a) := by ring
    have htend : Tendsto (fun n : ℕ ↦ (L + |f 1 - f 0|) * (1 - c) ^ n * (b - a)) atTop (𝓝 0) := by
      have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1 - c) (by linarith) (by linarith)
      simpa using ((tendsto_const_nhds.mul hpow).mul tendsto_const_nhds)
    have hle0 : |(f b - f a) - (f 1 - f 0) * (b - a)| ≤ 0 :=
      le_of_tendsto_of_tendsto tendsto_const_nhds htend (Eventually.of_forall hbound)
    have hzero : (f b - f a) - (f 1 - f 0) * (b - a) = 0 :=
      abs_nonpos_iff.mp hle0
    have hba0 : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
    have heq : f b - f a = (f 1 - f 0) * (b - a) := sub_eq_zero.mp hzero
    rw [heq, mul_div_cancel_right₀ _ hba0, sub_zero, div_one]
  · exact isAffineOn_imp_isSelfSimilarRot zero_le_one

/-- Main rigidity theorem on any compact interval `[a₀, b₀]` (`a₀ ≤ b₀`) for rotation similitudes:
a continuous function `f` on `[a₀, b₀]` has a rotation-self-similar graph if and only if `f` is
affine on `[a₀, b₀]`. -/
theorem thm_maintheormrigidity_rot_Icc {f : ℝ → ℝ} {a₀ b₀ : ℝ} (hab : a₀ ≤ b₀)
    (hf : ContinuousOn f (Set.Icc a₀ b₀)) :
    IsSelfSimilarRot (functionGraphOn f (Set.Icc a₀ b₀)) ↔ IsAffineOn f (Set.Icc a₀ b₀) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · have haff : IsAffineOn f (Set.Icc a₀ a₀) := isAffineOn_iff.mpr ⟨0, f a₀, fun x hx ↦ by
      have hx_eq : x = a₀ := le_antisymm hx.2 hx.1
      subst hx_eq; ring⟩
    exact ⟨fun _ ↦ haff, fun _ ↦ isAffineOn_imp_isSelfSimilarRot le_rfl haff⟩
  · rw [← isSelfSimilarRot_rescaledGraphFun_iff hlt,
      thm_maintheormrigidity_rot (continuousOn_rescaledGraphFun hlt hf),
      isAffineOn_rescaledGraphFun_iff hlt]

end CantorRigidity

/-! ### Section 3: General `O(2)` Rigidity via Rademacher and Bandt–Kravchenko Blowup -/

section GeneralRigidity

private lemma abs_clamp01_sub_le (x y : ℝ) :
    |max (0 : ℝ) (min x 1) - max 0 (min y 1)| ≤ |x - y| := by
  have hmin : |min x 1 - min y 1| ≤ |x - y| := by
    rcases le_total x 1 with hx | hx <;> rcases le_total y 1 with hy | hy
    · simp [min_eq_left hx, min_eq_left hy]
    · simp only [min_eq_left hx, min_eq_right hy]
      rw [abs_sub_le_iff]
      constructor <;> linarith [le_abs_self (x - y), neg_le_abs (x - y)]
    · simp only [min_eq_right hx, min_eq_left hy]
      rw [abs_sub_le_iff]
      constructor <;> linarith [le_abs_self (x - y), neg_le_abs (x - y)]
    · simp [min_eq_right hx, min_eq_right hy]
  have hmax : ∀ u v : ℝ, |max (0 : ℝ) u - max 0 v| ≤ |u - v| := fun u v ↦ by
    rcases le_total 0 u with hu | hu <;> rcases le_total 0 v with hv | hv
    · simp [max_eq_right hu, max_eq_right hv]
    · simp only [max_eq_right hu, max_eq_left hv]
      rw [abs_sub_le_iff]
      constructor <;> linarith [le_abs_self (u - v), neg_le_abs (u - v)]
    · simp only [max_eq_left hu, max_eq_right hv]
      rw [abs_sub_le_iff]
      constructor <;> linarith [le_abs_self (u - v), neg_le_abs (u - v)]
    · simp [max_eq_left hu, max_eq_left hv]
  exact (hmax (min x 1) (min y 1)).trans hmin

private lemma exists_infinite_nat_subseq {P : ℕ → Prop} (hinf : {n : ℕ | P n}.Infinite) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ m : ℕ, P (φ m) := by
  classical
  have hex : ∀ m : ℕ, ∃ n : ℕ, m < n ∧ P n := fun m ↦
    let ⟨n, hnP, hmn⟩ := hinf.exists_gt m
    ⟨n, hmn, hnP⟩
  let φ : ℕ → ℕ := Nat.rec (Classical.choose (hex 0))
    (fun _ prev ↦ Classical.choose (hex prev))
  refine ⟨φ, strictMono_nat_of_lt_succ fun m ↦ (Classical.choose_spec (hex (φ m))).1, ?_⟩
  intro m
  cases m with
  | zero => exact (Classical.choose_spec (hex 0)).2
  | succ m => exact (Classical.choose_spec (hex (φ m))).2

private lemma planarCross_eq_zero_of_ortho_ne_zero
    {u v m : EuclideanSpace ℝ (Fin 2)} (hm : m ≠ 0)
    (hu : inner ℝ u m = 0) (hv : inner ℝ v m = 0) :
    EuclideanGeometry.planarCross u v = 0 := by
  have hu' : u 0 * m 0 + u 1 * m 1 = 0 := by
    simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm] using hu
  have hv' : v 0 * m 0 + v 1 * m 1 = 0 := by
    simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm] using hv
  have hm01 : m 0 ≠ 0 ∨ m 1 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hm (fin2_ext hcon.1 hcon.2)
  rw [EuclideanGeometry.planarCross_def]
  rcases hm01 with hm0 | hm1
  · have hmul : (u 0 * v 1 - u 1 * v 0) * m 0 = 0 := by
      calc (u 0 * v 1 - u 1 * v 0) * m 0
          = (u 0 * m 0) * v 1 - u 1 * (v 0 * m 0) := by ring
        _ = (-(u 1 * m 1)) * v 1 - u 1 * (-(v 1 * m 1)) := by
            rw [show u 0 * m 0 = -(u 1 * m 1) by linarith,
              show v 0 * m 0 = -(v 1 * m 1) by linarith]
        _ = 0 := by ring
    exact (mul_eq_zero.mp hmul).resolve_right hm0
  · have hmul : (u 0 * v 1 - u 1 * v 0) * m 1 = 0 := by
      calc (u 0 * v 1 - u 1 * v 0) * m 1
          = u 0 * (v 1 * m 1) - (u 1 * m 1) * v 0 := by ring
        _ = u 0 * (-(v 0 * m 0)) - (-(u 0 * m 0)) * v 0 := by
            rw [show v 1 * m 1 = -(v 0 * m 0) by linarith,
              show u 1 * m 1 = -(u 0 * m 0) by linarith]
        _ = 0 := by ring
    exact (mul_eq_zero.mp hmul).resolve_right hm1

/-- Main rigidity theorem on `[0, 1]` for arbitrary `O(2)` contracting similitudes
(`\label{thm:maintheormrigidity}`): a continuous function `f` on `[0, 1]` has a self-similar graph
if and only if `f` is affine on `[0, 1]`. -/
theorem thm_maintheormrigidity_zero_one {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1)) :
    IsSelfSimilar (functionGraphOn f (Set.Icc 0 1)) ↔ IsAffineOn f (Set.Icc 0 1) := by
  classical
  constructor
  · intro hself
    by_contra hnaff
    obtain ⟨C, hC⟩ := prop_Vitalicovering hf hself
    let clamp01 : ℝ → ℝ := fun x ↦ max 0 (min x 1)
    have hclamp_mem : ∀ x : ℝ, clamp01 x ∈ Set.Icc (0 : ℝ) 1 := fun x ↦
      ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
    let fClamp : ℝ → ℝ := fun x ↦ f (clamp01 x)
    have hfClamp_lip : LipschitzWith C fClamp := by
      refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      rw [Real.dist_eq, Real.dist_eq]
      have h1 := hC.dist_le_mul (clamp01 x) (hclamp_mem x) (clamp01 y) (hclamp_mem y)
      rw [Real.dist_eq, Real.dist_eq] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (abs_clamp01_sub_le x y) C.coe_nonneg)
    have hae : ∀ᵐ x ∂(volume : Measure ℝ), DifferentiableAt ℝ fClamp x :=
      hfClamp_lip.ae_differentiableAt
    have hex_diff : ∃ x₀ ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ fClamp x₀ := by
      by_contra hnone
      push Not at hnone
      have hsub : Set.Ioo (0 : ℝ) 1 ⊆ {x : ℝ | ¬ DifferentiableAt ℝ fClamp x} := hnone
      have hle : (volume : Measure ℝ) (Set.Ioo (0 : ℝ) 1) ≤ 0 :=
        (MeasureTheory.measure_mono hsub).trans (MeasureTheory.ae_iff.mp hae).le
      have hvol : (volume : Measure ℝ) (Set.Ioo (0 : ℝ) 1) = 1 := by simp
      rw [hvol] at hle
      norm_num at hle
    obtain ⟨x₀, hx₀_mem, hx₀_diff⟩ := hex_diff
    have hf_ev : f =ᶠ[𝓝 x₀] fClamp := by
      filter_upwards [isOpen_Ioo.mem_nhds hx₀_mem] with x hx
      have hcx : clamp01 x = x := by
        dsimp only [clamp01]
        rw [min_eq_left hx.2.le, max_eq_right hx.1.le]
      simp only [fClamp, hcx]
    let c₀ : ℝ := deriv fClamp x₀
    have hf_deriv : HasDerivAt f c₀ x₀ :=
      hx₀_diff.hasDerivAt.congr_of_eventuallyEq hf_ev
    let p₀ : EuclideanSpace ℝ (Fin 2) := !₂[x₀, f x₀]
    have hp₀_mem : p₀ ∈ functionGraphOn f (Set.Icc 0 1) :=
      mem_functionGraphOn_iff.mpr ⟨⟨hx₀_mem.1.le, hx₀_mem.2.le⟩, by simp [p₀]⟩
    let n₀ : EuclideanSpace ℝ (Fin 2) := !₂[-c₀, 1]
    have hn₀_ne : n₀ ≠ 0 := fun h ↦ by
      have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
      simp [n₀] at h1
    have htan : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ p ∈ functionGraphOn f (Set.Icc 0 1),
          ‖p - p₀‖ < δ → |inner ℝ (p - p₀) n₀| ≤ ε * ‖p - p₀‖ := by
      intro ε hε
      have hlo := hasDerivAt_iff_isLittleO.mp hf_deriv
      have hbound := hlo.bound hε
      obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp hbound
      refine ⟨δ, hδ, fun p hp hp_dist ↦ ?_⟩
      have hp_mem := mem_functionGraphOn_iff.mp hp
      have hx_ball : p 0 ∈ Metric.ball x₀ δ := by
        rw [Metric.mem_ball, Real.dist_eq]
        have h0_le : |p 0 - x₀| ≤ ‖p - p₀‖ := by
          simpa [p₀, Real.norm_eq_abs] using PiLp.norm_apply_le (p - p₀) 0
        exact h0_le.trans_lt hp_dist
      have hspec := hball (p 0) hx_ball
      simp only [Real.norm_eq_abs, smul_eq_mul] at hspec
      have hinner_eq : inner ℝ (p - p₀) n₀ = f (p 0) - f x₀ - (p 0 - x₀) * c₀ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp only [dotProduct, star_trivial, Fin.sum_univ_two, PiLp.sub_apply, p₀, n₀,
          Matrix.cons_val_zero, Matrix.cons_val_one, hp_mem.2]
        ring
      have h0_le : |p 0 - x₀| ≤ ‖p - p₀‖ := by
        simpa [p₀, Real.norm_eq_abs] using PiLp.norm_apply_le (p - p₀) 0
      rw [hinner_eq]
      exact hspec.trans (mul_le_mul_of_nonneg_left h0_le hε.le)
    rw [isSelfSimilar_iff] at hself
    obtain ⟨hG_comp, k, S, hk_pos, hS_con, hG_eq⟩ := hself
    choose r O b hr0 hr1 hS_eq using fun i ↦ isContractingSimilitude_iff.mp (hS_con i)
    have hSG : ∀ i, contractingSimilitude (r i) (O i) (b i) ''
        functionGraphOn f (Set.Icc 0 1) ⊆ functionGraphOn f (Set.Icc 0 1) := by
      intro i
      rw [← hS_eq i]
      calc S i '' functionGraphOn f (Set.Icc 0 1)
          ⊆ ⋃ j, S j '' functionGraphOn f (Set.Icc 0 1) :=
            Set.subset_iUnion (fun j ↦ S j '' functionGraphOn f (Set.Icc 0 1)) i
        _ = functionGraphOn f (Set.Icc 0 1) := hG_eq.symm
    have hS_fun : S = fun i ↦ contractingSimilitude (r i) (O i) (b i) := funext hS_eq
    have hpre : ∀ n : ℕ, ∃ (α : List (Fin k)) (q : EuclideanSpace ℝ (Fin 2)),
        α.length = n ∧ q ∈ functionGraphOn f (Set.Icc 0 1) ∧ wordMap S α q = p₀ := by
      intro n
      have hp_mem : p₀ ∈ ⋃ α ∈ {w : List (Fin k) | w.length = n},
          wordMap S α '' functionGraphOn f (Set.Icc 0 1) := by
        rw [← iUnion_wordMap_list_eq S hG_eq n]
        exact hp₀_mem
      simp only [Set.mem_iUnion, exists_prop] at hp_mem
      obtain ⟨α, hα_len, q, hqG, hqp⟩ := hp_mem
      exact ⟨α, q, hα_len, hqG, hqp⟩
    choose α q hα_len hqG hqp using hpre
    obtain ⟨R, hR⟩ := exists_pair_ortho_covering_wordOrtho hf hr0 hr1 hSG
    let orthoFin : Fin 4 → (EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) :=
      ![.refl ℝ (EuclideanSpace ℝ (Fin 2)), .neg ℝ, R, R.trans (.neg ℝ)]
    have hcover_fin4 : ∀ n : ℕ, ∃ j : Fin 4, wordOrtho O (α n) = orthoFin j := fun n ↦ by
      rcases hR (α n) with h | h | h | h
      · exact ⟨0, by simpa [orthoFin] using h⟩
      · exact ⟨1, by simpa [orthoFin] using h⟩
      · exact ⟨2, by simpa [orthoFin] using h⟩
      · exact ⟨3, by simpa [orthoFin] using h⟩
    choose idx hidx using hcover_fin4
    obtain ⟨j_star, hj_inf⟩ := Finite.exists_infinite_fiber idx
    let O_star := orthoFin j_star
    have hj_inf_set : {n : ℕ | idx n = j_star}.Infinite := Set.infinite_coe_iff.mp hj_inf
    obtain ⟨φ, hφ_mono, hφ_eq⟩ := exists_infinite_nat_subseq hj_inf_set
    obtain ⟨q_star, hq_starG, ψ, hψ_mono, hψ_tendsto⟩ :=
      hG_comp.tendsto_subseq (fun m ↦ hqG (φ m))
    let η : ℕ → ℕ := φ ∘ ψ
    have hη_mono : StrictMono η := hφ_mono.comp hψ_mono
    have hη_ortho : ∀ m : ℕ, wordOrtho O (α (η m)) = O_star := fun m ↦ by
      rw [hidx (η m)]
      exact congr_arg orthoFin (hφ_eq (ψ m))
    let i₀ : Fin k := ⟨0, hk_pos⟩
    let r_max : ℝ := Finset.sup' Finset.univ ⟨i₀, Finset.mem_univ i₀⟩ r
    have hr_max_lt1 : r_max < 1 :=
      (Finset.sup'_lt_iff ⟨i₀, Finset.mem_univ i₀⟩).mpr fun i _ ↦ hr1 i
    have hr_max_nonneg : 0 ≤ r_max :=
      (hr0 i₀).le.trans (Finset.le_sup' r (Finset.mem_univ i₀))
    have hr_le_max : ∀ i, r i ≤ r_max :=
      fun i ↦ Finset.le_sup' r (Finset.mem_univ i)
    have hflat : ∀ y ∈ functionGraphOn f (Set.Icc 0 1),
        inner ℝ (O_star (y - q_star)) n₀ = 0 := by
      intro y hy
      have heps : ∀ ε : ℝ, 0 < ε → |inner ℝ (O_star (y - q_star)) n₀| ≤ ε * ‖y - q_star‖ := by
        intro ε hε
        obtain ⟨δ, hδ_pos, htan_bound⟩ := htan ε hε
        have hword_spec : ∀ m : ℕ, ∃ b_m : EuclideanSpace ℝ (Fin 2),
            wordMap S (α (η m)) = contractingSimilitude (wordRatio r (α (η m))) O_star b_m := by
          intro m
          obtain ⟨b_m, hb_m⟩ := wordMap_contractingSimilitude r O b (α (η m))
          refine ⟨b_m, ?_⟩
          rw [hS_fun, hb_m, hη_ortho m]
        choose b_m hb_m using hword_spec
        let ρ : ℕ → ℝ := fun m ↦ wordRatio r (α (η m))
        have hρ_pos : ∀ m : ℕ, 0 < ρ m := fun m ↦ wordRatio_pos hr0 (α (η m))
        have hρ_tendsto : Tendsto ρ atTop (𝓝 0) := by
          have hpow_le : ∀ m : ℕ, ρ m ≤ r_max ^ (η m) := fun m ↦ by
            have h1 := wordRatio_le_pow (fun i ↦ (hr0 i).le) hr_le_max (α (η m))
            rwa [hα_len (η m)] at h1
          have hr_pow : Tendsto (fun m : ℕ ↦ r_max ^ (η m)) atTop (𝓝 0) :=
            (tendsto_pow_atTop_nhds_zero_of_lt_one hr_max_nonneg hr_max_lt1).comp
              hη_mono.tendsto_atTop
          exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hr_pow
            (fun m ↦ (hρ_pos m).le) hpow_le
        have hdiff_eq : ∀ m : ℕ,
            wordMap S (α (η m)) y - p₀ = ρ m • O_star (y - q (η m)) := fun m ↦ by
          rw [← hqp (η m), hb_m m]
          simp only [contractingSimilitude_apply, map_sub, smul_sub, ρ]
          abel
        have hnorm_tendsto : Tendsto (fun m : ℕ ↦ ‖wordMap S (α (η m)) y - p₀‖) atTop (𝓝 0) := by
          have hnorm_eq : (fun m : ℕ ↦ ‖wordMap S (α (η m)) y - p₀‖) =
              fun m : ℕ ↦ ρ m * ‖y - q (η m)‖ := funext fun m ↦ by
            rw [hdiff_eq m, norm_smul, Real.norm_of_nonneg (hρ_pos m).le, O_star.norm_map]
          rw [hnorm_eq]
          have hq_norm : Tendsto (fun m : ℕ ↦ ‖y - q (η m)‖) atTop (𝓝 ‖y - q_star‖) :=
            (tendsto_const_nhds.sub hψ_tendsto).norm
          simpa using hρ_tendsto.mul hq_norm
        have hlt_δ : ∀ᶠ m : ℕ in atTop, ‖wordMap S (α (η m)) y - p₀‖ < δ :=
          hnorm_tendsto.eventually (gt_mem_nhds hδ_pos)
        have hineq_ev : ∀ᶠ m : ℕ in atTop,
            |inner ℝ (O_star (y - q (η m))) n₀| ≤ ε * ‖y - q (η m)‖ := by
          filter_upwards [hlt_δ] with m hm_dist
          have hymG : wordMap S (α (η m)) y ∈ functionGraphOn f (Set.Icc 0 1) := by
            have hmaps := wordMap_image_subset_of_mapsTo S
              (fun i ↦ by rw [hS_fun]; exact Set.mapsTo_iff_image_subset.mpr (hSG i)) (α (η m))
            exact hmaps (mem_image_of_mem _ hy)
          have htan_m := htan_bound (wordMap S (α (η m)) y) hymG hm_dist
          rw [hdiff_eq m, real_inner_smul_left, abs_mul, abs_of_pos (hρ_pos m), norm_smul,
            Real.norm_of_nonneg (hρ_pos m).le, O_star.norm_map] at htan_m
          have htan_m' : ρ m * |inner ℝ (O_star (y - q (η m))) n₀| ≤ ρ m * (ε * ‖y - q (η m)‖) := by
            linarith
          exact le_of_mul_le_mul_left htan_m' (hρ_pos m)
        have hlim_lhs : Tendsto (fun m : ℕ ↦ |inner ℝ (O_star (y - q (η m))) n₀|)
            atTop (𝓝 |inner ℝ (O_star (y - q_star)) n₀|) := by
          have hcont : Continuous (fun w : EuclideanSpace ℝ (Fin 2) ↦
              |inner ℝ (O_star (y - w)) n₀|) :=
            ((O_star.continuous.comp (continuous_const.sub continuous_id)).inner
              continuous_const).abs
          exact hcont.continuousAt.tendsto.comp hψ_tendsto
        have hlim_rhs : Tendsto (fun m : ℕ ↦ ε * ‖y - q (η m)‖) atTop (𝓝 (ε * ‖y - q_star‖)) :=
          tendsto_const_nhds.mul (tendsto_const_nhds.sub hψ_tendsto).norm
        exact le_of_tendsto_of_tendsto hlim_lhs hlim_rhs hineq_ev
      by_contra hne
      have hpos : 0 < |inner ℝ (O_star (y - q_star)) n₀| := abs_pos.mpr hne
      let ε₀ : ℝ := |inner ℝ (O_star (y - q_star)) n₀| / (2 * (‖y - q_star‖ + 1))
      have hden_pos : 0 < 2 * (‖y - q_star‖ + 1) := by positivity
      have hε₀_pos : 0 < ε₀ := div_pos hpos hden_pos
      have hle_ε₀ := heps ε₀ hε₀_pos
      have hlt_abs : ε₀ * ‖y - q_star‖ < |inner ℝ (O_star (y - q_star)) n₀| := by
        dsimp only [ε₀]
        rw [div_mul_eq_mul_div, div_lt_iff₀ hden_pos]
        nlinarith [norm_nonneg (y - q_star)]
      linarith
    let m₀ : EuclideanSpace ℝ (Fin 2) := O_star.symm n₀
    have hm₀_ne : m₀ ≠ 0 := fun h ↦ hn₀_ne (by
      have h1 := congr_arg O_star h
      simpa [m₀] using h1)
    have hflat_m₀ : ∀ y ∈ functionGraphOn f (Set.Icc 0 1), inner ℝ (y - q_star) m₀ = 0 := by
      intro y hy
      calc inner ℝ (y - q_star) m₀
          = inner ℝ (O_star (y - q_star)) (O_star m₀) := (O_star.inner_map_map _ _).symm
        _ = inner ℝ (O_star (y - q_star)) n₀ := by simp [m₀]
        _ = 0 := hflat y hy
    apply hnaff
    refine isAffineOn_of_collinear fun p hp q' hq' s hs ↦ ?_
    have hqp_ortho : inner ℝ (q' - p) m₀ = 0 := by
      rw [show q' - p = (q' - q_star) - (p - q_star) by abel, inner_sub_left,
        hflat_m₀ q' hq', hflat_m₀ p hp, sub_self]
    have hsp_ortho : inner ℝ (s - p) m₀ = 0 := by
      rw [show s - p = (s - q_star) - (p - q_star) by abel, inner_sub_left,
        hflat_m₀ s hs, hflat_m₀ p hp, sub_self]
    exact planarCross_eq_zero_of_ortho_ne_zero hm₀_ne hqp_ortho hsp_ortho
  · exact isAffineOn_imp_isSelfSimilar zero_le_one

/-- Main rigidity theorem on any compact interval `[a₀, b₀]` (`a₀ ≤ b₀`) for arbitrary `O(2)`
contracting similitudes: a continuous function `f` on `[a₀, b₀]` has a self-similar graph if and
only if `f` is affine on `[a₀, b₀]`. -/
theorem thm_maintheormrigidity_Icc {f : ℝ → ℝ} {a₀ b₀ : ℝ} (hab : a₀ ≤ b₀)
    (hf : ContinuousOn f (Set.Icc a₀ b₀)) :
    IsSelfSimilar (functionGraphOn f (Set.Icc a₀ b₀)) ↔ IsAffineOn f (Set.Icc a₀ b₀) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · have haff : IsAffineOn f (Set.Icc a₀ a₀) := isAffineOn_iff.mpr ⟨0, f a₀, fun x hx ↦ by
      have hx_eq : x = a₀ := le_antisymm hx.2 hx.1
      subst hx_eq; ring⟩
    exact ⟨fun _ ↦ haff, fun _ ↦ isAffineOn_imp_isSelfSimilar le_rfl haff⟩
  · rw [← isSelfSimilar_rescaledGraphFun_iff hlt,
      thm_maintheormrigidity_zero_one (continuousOn_rescaledGraphFun hlt hf),
      isAffineOn_rescaledGraphFun_iff hlt]

/-- Main rigidity theorem (`\label{thm:maintheormrigidity}`): for any nonempty compact connected
interval `I ⊆ ℝ` and continuous function `f` on `I`, the graph `functionGraphOn f I` is
self-similar if and only if `f` is affine on `I`. -/
theorem thm_maintheormrigidity {I : Set ℝ} {f : ℝ → ℝ}
    (hI_comp : IsCompact I) (hI_ne : I.Nonempty) (hI_conn : IsPreconnected I)
    (hf : ContinuousOn f I) :
    IsSelfSimilar (functionGraphOn f I) ↔ IsAffineOn f I := by
  have hI_eq : I = Set.Icc (sInf I) (sSup I) :=
    eq_Icc_of_connected_compact ⟨hI_ne, hI_conn⟩ hI_comp
  have hab : sInf I ≤ sSup I := Set.nonempty_Icc.mp (hI_eq ▸ hI_ne)
  rw [hI_eq] at hf ⊢
  exact thm_maintheormrigidity_Icc hab hf

/-- Contrapositive of `thm_maintheormrigidity`: the graph of a continuous, non-affine function on a
nonempty compact interval `I` is never self-similar. -/
theorem cor_non_affine_not_selfSimilar {I : Set ℝ} {f : ℝ → ℝ}
    (hI_comp : IsCompact I) (hI_ne : I.Nonempty) (hI_conn : IsPreconnected I)
    (hf : ContinuousOn f I) (hnaff : ¬ IsAffineOn f I) :
    ¬ IsSelfSimilar (functionGraphOn f I) :=
  (thm_maintheormrigidity hI_comp hI_ne hI_conn hf).not.mpr hnaff

/-- General `O(2)` attacher proposition (`\label{lem:attacher}`): if `f` is continuous on `[0, 1]`
and its graph is self-similar (`IsSelfSimilar`), then there exists `c ∈ (0, 1 / 2)` such that
every nondegenerate subinterval `[a, b] ⊆ [0, 1]` contains a subinterval `[s, t]` around
`(a + b) / 2` with `c * (b - a) ≤ t - s ≤ (1 / 2) * (b - a)` and secant slope `f 1 - f 0`. -/
theorem lem_attacher {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1))
    (hself : IsSelfSimilar (functionGraphOn f (Set.Icc 0 1))) :
    ∃ c : ℝ, 0 < c ∧ c < 1 / 2 ∧
      ∀ {a b : ℝ}, 0 ≤ a → a < b → b ≤ 1 →
        ∃ s t : ℝ, s < t ∧ Set.Icc s t ⊆ Set.Icc a b ∧
          (a + b) / 2 ∈ Set.Icc s t ∧
          c * (b - a) ≤ t - s ∧ t - s ≤ (1 / 2) * (b - a) ∧
          (f t - f s) / (t - s) = f 1 - f 0 :=
  lem_attacher_rot hf
    (isAffineOn_imp_isSelfSimilarRot zero_le_one ((thm_maintheormrigidity_zero_one hf).mp hself))

end GeneralRigidity

/-! ### Section 4: Intended-Domain Non-Vacuity and Takagi-Function Witness -/

section Witnesses

/-- Positive intended-domain witness: the affine function `x ↦ 2 * x + 1` on `[0, 1]` is
continuous, affine, and has a graph satisfying both `IsSelfSimilarRot` and `IsSelfSimilar`. -/
theorem witness_affine_selfSimilarRot :
    let f := fun x : ℝ ↦ 2 * x + 1
    ContinuousOn f (Set.Icc 0 1) ∧
      IsAffineOn f (Set.Icc 0 1) ∧
      IsSelfSimilarRot (functionGraphOn f (Set.Icc 0 1)) ∧
      IsSelfSimilar (functionGraphOn f (Set.Icc 0 1)) := by
  let f : ℝ → ℝ := fun x ↦ 2 * x + 1
  have hcont : ContinuousOn f (Set.Icc 0 1) :=
    ((continuous_const.mul continuous_id).add continuous_const).continuousOn
  have haff : IsAffineOn f (Set.Icc 0 1) := isAffineOn_iff.mpr ⟨2, 1, fun _ _ ↦ rfl⟩
  have hrot : IsSelfSimilarRot (functionGraphOn f (Set.Icc 0 1)) :=
    isAffineOn_imp_isSelfSimilarRot zero_le_one haff
  exact ⟨hcont, haff, hrot, hrot.isSelfSimilar⟩

/-- Negative witness: the continuous non-affine function `x ↦ |x - 1 / 2|` on `[0, 1]` has a
non-self-similar graph. -/
theorem witness_abs_not_selfSimilar :
    ContinuousOn (fun x : ℝ ↦ |x - (1 / 2 : ℝ)|) (Set.Icc 0 1) ∧
      ¬ IsSelfSimilar (functionGraphOn (fun x : ℝ ↦ |x - (1 / 2 : ℝ)|) (Set.Icc 0 1)) := by
  let f : ℝ → ℝ := fun x ↦ |x - (1 / 2 : ℝ)|
  have hcont : ContinuousOn f (Set.Icc 0 1) :=
    (continuous_id.sub continuous_const).abs.continuousOn
  have hnaff : ¬ IsAffineOn f (Set.Icc 0 1) := by
    rw [isAffineOn_iff]
    rintro ⟨a, b, hab⟩
    have h0 := hab 0 ⟨le_rfl, zero_le_one⟩
    have hh := hab (1 / 2) ⟨by norm_num, by norm_num⟩
    have h1 := hab 1 ⟨zero_le_one, le_rfl⟩
    norm_num [f] at h0 hh h1
    linarith
  exact ⟨hcont, cor_non_affine_not_selfSimilar isCompact_Icc (nonempty_Icc.mpr zero_le_one)
    isPreconnected_Icc hcont hnaff⟩

/-- The Takagi (blancmange) function
`T(x) = ∑' n : ℕ, (1 / 2) ^ n * dist(2 ^ n * x, ℤ)`. -/
noncomputable def takagiFun (x : ℝ) : ℝ :=
  ∑' n : ℕ, (1 / 2 : ℝ) ^ n * Metric.infDist ((2 : ℝ) ^ n * x) (Set.range ((↑) : ℤ → ℝ))

/-- Definitional unfolding of `Papers.arxiv_2410_12962.takagiFun`. -/
theorem takagiFun_def :
    takagiFun = fun x : ℝ ↦
      ∑' n : ℕ, (1 / 2 : ℝ) ^ n * Metric.infDist ((2 : ℝ) ^ n * x) (Set.range ((↑) : ℤ → ℝ)) := by
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2410_12962.takagiFun`. -/
@[simp, grind =]
theorem takagiFun_apply (x : ℝ) :
    takagiFun x =
      ∑' n : ℕ, (1 / 2 : ℝ) ^ n * Metric.infDist ((2 : ℝ) ^ n * x) (Set.range ((↑) : ℤ → ℝ)) := by
  rfl

private lemma infDist_intRange_eq_abs_sub_round (y : ℝ) :
    Metric.infDist y (Set.range ((↑) : ℤ → ℝ)) = |y - round y| := by
  have hne : (Set.range ((↑) : ℤ → ℝ)).Nonempty := ⟨0, 0, Int.cast_zero⟩
  apply le_antisymm
  · exact (Metric.infDist_le_dist_of_mem (Set.mem_range_self (round y))).trans_eq (Real.dist_eq _ _)
  · refine (Metric.le_infDist hne).mpr ?_
    rintro _ ⟨k, rfl⟩
    rw [Real.dist_eq]
    exact round_le y k

/-- The Takagi function `takagiFun` is everywhere continuous on `ℝ`. -/
theorem continuous_takagiFun : Continuous takagiFun := by
  rw [takagiFun_def]
  refine continuous_tsum ?_
    ((summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_right
      (1 / 2)) ?_
  · intro n
    exact continuous_const.mul ((Metric.continuous_infDist_pt _).comp
      (continuous_const.mul continuous_id))
  · intro n x
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (by norm_num) n),
      abs_of_nonneg Metric.infDist_nonneg, infDist_intRange_eq_abs_sub_round]
    exact mul_le_mul_of_nonneg_left (abs_sub_round _) (pow_nonneg (by norm_num) n)

/-- `takagiFun 0 = 0`. -/
theorem takagiFun_zero : takagiFun 0 = 0 := by
  rw [takagiFun_apply]
  have hterm : ∀ n : ℕ, (1 / 2 : ℝ) ^ n *
      Metric.infDist ((2 : ℝ) ^ n * 0) (Set.range ((↑) : ℤ → ℝ)) = 0 := fun n ↦ by
    have h0mem : (0 : ℝ) ∈ Set.range ((↑) : ℤ → ℝ) := ⟨0, by simp⟩
    rw [mul_zero, Metric.infDist_zero_of_mem h0mem, mul_zero]
  simp_rw [hterm, tsum_zero]

/-- `takagiFun 1 = 0`. -/
theorem takagiFun_one : takagiFun 1 = 0 := by
  rw [takagiFun_apply]
  have hterm : ∀ n : ℕ, (1 / 2 : ℝ) ^ n *
      Metric.infDist ((2 : ℝ) ^ n * 1) (Set.range ((↑) : ℤ → ℝ)) = 0 := fun n ↦ by
    have hmem : (2 : ℝ) ^ n * 1 ∈ Set.range ((↑) : ℤ → ℝ) :=
      ⟨(2 ^ n : ℕ), by simp⟩
    rw [Metric.infDist_zero_of_mem hmem, mul_zero]
  simp_rw [hterm, tsum_zero]

/-- `takagiFun (1 / 2) = 1 / 2`. -/
theorem takagiFun_half : takagiFun (1 / 2) = 1 / 2 := by
  rw [takagiFun_apply, tsum_eq_single 0]
  · rw [pow_zero, pow_zero, one_mul, one_mul, infDist_intRange_eq_abs_sub_round]
    norm_num
  · intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    have hpow : (2 : ℝ) ^ (m + 1) * (1 / 2 : ℝ) = ((2 ^ m : ℕ) : ℤ) := by
      rw [pow_succ]
      push_cast
      ring
    have hmem : (2 : ℝ) ^ (m + 1) * (1 / 2 : ℝ) ∈ Set.range ((↑) : ℤ → ℝ) :=
      ⟨(2 ^ m : ℕ), hpow.symm⟩
    rw [Metric.infDist_zero_of_mem hmem, mul_zero]

/-- `takagiFun` is not affine on `[0, 1]`. -/
theorem not_isAffineOn_takagiFun : ¬ IsAffineOn takagiFun (Set.Icc 0 1) := by
  rw [isAffineOn_iff]
  rintro ⟨a, b, hab⟩
  have h0 := hab 0 ⟨le_rfl, zero_le_one⟩
  have hh := hab (1 / 2) ⟨by norm_num, by norm_num⟩
  have h1 := hab 1 ⟨zero_le_one, le_rfl⟩
  rw [takagiFun_zero] at h0
  rw [takagiFun_half] at hh
  rw [takagiFun_one] at h1
  linarith

/-- Takagi-function benchmark witness (`\label{fig:takagi}`, `main.tex:800, 846`):
`takagiFun` is everywhere continuous, non-affine on `[0, 1]`, and its graph on `[0, 1]` is not
self-similar. -/
theorem witness_takagi_not_selfSimilar :
    Continuous takagiFun ∧
      ¬ IsAffineOn takagiFun (Set.Icc 0 1) ∧
      ¬ IsSelfSimilar (functionGraphOn takagiFun (Set.Icc 0 1)) :=
  ⟨continuous_takagiFun, not_isAffineOn_takagiFun,
    cor_non_affine_not_selfSimilar isCompact_Icc (nonempty_Icc.mpr zero_le_one)
      isPreconnected_Icc continuous_takagiFun.continuousOn not_isAffineOn_takagiFun⟩

end Witnesses

end Papers.arxiv_2410_12962
