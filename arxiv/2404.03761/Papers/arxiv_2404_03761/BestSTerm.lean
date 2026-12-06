module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ben Adcock, Simone Brugiapaglia, Nick Dexter, and Sebastian Moraga,
"Learning smooth functions in high dimensions: from sparse polynomials to deep neural networks",
arXiv:2404.03761 (v1), https://arxiv.org/abs/2404.03761. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2404_03761.BernsteinMajorants

/-!
# Best $s$-Term, Lower/Anchored-Set, and Weighted Legendre Convergence

Formalizes Theorems `t:best-s-term`, `t:best-s-term-anchored`, and `t:best-s-term-weighted`
from Sections 4.4, 6.3, and 6.4 of `arXiv:2404.03761v1`, together with Hilbert $L^2_{\varrho}$
and uniform $L^{\infty}$ hyperbolic-cross truncation bounds and the explicit counterexample
refuting the literal $\sigma_s(\bm{c})_{p; \cV}$ subscript typo in Theorem `t:best-s-term`.

## Main declarations

* **Best $s$-term algebraic convergence (`\label{t:best-s-term}`)**:
  `best_s_term_algebraic_convergence`, `best_s_term_l2_convergence`,
  `best_s_term_p_subscript_counterexample`.
* **Lower and anchored sets & hyperbolic cross (`\label{t:best-s-term-anchored}`)**:
  `best_s_term_lowerSet_convergence`, `best_s_term_anchoredSet_convergence`,
  `l2BochnerNorm_sub_hyperbolicCross_le`, `norm_sub_hyperbolicCross_le`.
* **Weighted $k$-term approximation (`\label{t:best-s-term-weighted}`)**:
  `best_s_term_weighted_convergence`, `best_s_term_weighted_l2_convergence`.

## Source correspondence

* `adcock-smooth-high-dim-arXiv.tex` (`arXiv:2404.03761v1`):
  - Section 4.4 (`\label{t:best-s-term}`): `best_s_term_algebraic_convergence`,
    `best_s_term_l2_convergence`, `best_s_term_p_subscript_counterexample`.
  - Section 6.3 (`\label{t:best-s-term-anchored}`, `\label{HCI-def}`):
    `best_s_term_lowerSet_convergence`, `best_s_term_anchoredSet_convergence`,
    `l2BochnerNorm_sub_hyperbolicCross_le`, `norm_sub_hyperbolicCross_le`.
  - Section 6.4 (`\label{t:best-s-term-weighted}`):
    `best_s_term_weighted_convergence`, `best_s_term_weighted_l2_convergence`.

## Formalization notes

See `Papers/arxiv-2404.03761/README.md` (`## Formalization Notes`) for Theorem `t:best-s-term`'s
left-hand subscript `\sigma_s(c)_{p;V}` vs. `\sigma_s(c)_{q;V}`.
-/

public section

open Filter MeasureTheory Topology
open scoped BigOperators ENNReal NNReal Real

namespace Papers.arxiv_2404_03761

/-! ### 1. Best `s`-Term Algebraic Convergence (`\label{t:best-s-term}`) & Counterexample -/

section BestSTermUnstructured

private lemma majorant_norm_le_of_weighted {p : ℝ} {d : (ℕ →₀ ℕ) → ℝ}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : UnitCubeInf → V} (h : ∀ ν : ℕ →₀ ℕ,
      (legendreWeight ν) ^ (2 / p) * ‖legendreCoeff f ν‖ ≤ d ν ∧
        legendreWeight ν * ‖legendreCoeff f ν‖ ≤ d ν) (ν : ℕ →₀ ℕ) :
    ‖legendreCoeff f ν‖ ≤ d ν :=
  (le_mul_of_one_le_left (norm_nonneg _) (one_le_legendreWeight ν)).trans (h ν).2

/-- **Algebraic convergence of the best `s`-term approximation (`\label{t:best-s-term}`, repaired
subscript `q`)**: for `0 < p < 1` and `b ∈ ℓ^p(ℕ)` (`b ≥ 0`), there exists `C > 0` depending only
on `b` and `p` such that for every `1 ≤ s`, `p ≤ q ≤ 2`, Banach space `V`, and
`f ∈ InHoloClass b`, there exists a finite index set `S` (uniform over `V` and `f`) with
`S.card ≤ s` such that
`bestSTermError s q (legendreCoeff f) ≤ (∑' ν, if ν ∈ S then 0 else ‖c_ν‖^q)^(1/q)` and this
tail is `≤ C s^{1/q - 1/p}`. -/
theorem best_s_term_algebraic_convergence {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {b : ℕ → ℝ}
    (hb : ∀ j, 0 ≤ b j) (hb_lp : InLpSeq p b) :
    ∃ C : ℝ, 0 < C ∧ ∀ {s : ℕ}, 1 ≤ s → ∀ {q : ℝ}, p ≤ q → q ≤ 2 →
      ∃ S : Finset (ℕ →₀ ℕ), S.card ≤ s ∧
        ∀ {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
          {f : UnitCubeInf → V}, InHoloClass b f →
            bestSTermError s q (legendreCoeff f) ≤
              (∑' ν : ℕ →₀ ℕ, if ν ∈ S then 0 else ‖legendreCoeff f ν‖ ^ q) ^ (1 / q) ∧
            (∑' ν : ℕ →₀ ℕ, if ν ∈ S then 0 else ‖legendreCoeff f ν‖ ^ q) ^ (1 / q) ≤
              C * (s : ℝ) ^ (1 / q - 1 / p) := by
  obtain ⟨d, hd_nn, hd_anti, hd_sum, hd_maj⟩ :=
    exists_antitone_majorant_legendreCoeff hp0 hp1 hb hb_lp
  let D := (∑' ν : ℕ →₀ ℕ, (d ν) ^ p) ^ (1 / p)
  have hD_nn : 0 ≤ D := Real.rpow_nonneg (tsum_nonneg fun ν ↦ Real.rpow_nonneg (hd_nn ν) _) _
  refine ⟨1 + D, by linarith, fun {s} hs {q} hpq _hq2 ↦ ?_⟩
  obtain ⟨S, _, hScard, htail⟩ :=
    exists_lowerSet_stechkin_of_majorant (V := ℝ) hd_nn hd_anti hp0 hpq hd_sum hs
  have hScardR : S.card ≤ s := hScard
  refine ⟨S, hScardR, fun {V} _ _ _ {f} hf ↦ ?_⟩
  have hq : 0 < q := lt_of_lt_of_le hp0 hpq
  have h1 := bestSTermError_le_tsum_compl (c := legendreCoeff f) hq hScardR
  have hmaj_real : ∀ ν : ℕ →₀ ℕ, ‖‖legendreCoeff f ν‖‖ ≤ d ν := fun ν ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    exact majorant_norm_le_of_weighted (hd_maj hf) ν
  have h2 := htail (fun ν ↦ ‖legendreCoeff f ν‖) hmaj_real
  have hnorm_eq : ∀ ν : ℕ →₀ ℕ, ‖‖legendreCoeff f ν‖‖ ^ q = ‖legendreCoeff f ν‖ ^ q := fun ν ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  simp_rw [hnorm_eq] at h2
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hs_rpow_nn : 0 ≤ (s : ℝ) ^ (1 / q - 1 / p) := Real.rpow_nonneg hs_pos.le _
  have hD_le : (s : ℝ) ^ (1 / q - 1 / p) * D ≤ (1 + D) * (s : ℝ) ^ (1 / q - 1 / p) := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right (by linarith) hs_rpow_nn
  exact ⟨h1, h2.trans hD_le⟩

/-- **Hilbert-space `L^2_ϱ(U; V)` best `s`-term convergence** (`q = 2` corollary of
`t:best-s-term`). -/
theorem best_s_term_l2_convergence {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {b : ℕ → ℝ}
    (hb : ∀ j, 0 ≤ b j) (hb_lp : InLpSeq p b) :
    ∃ C : ℝ, 0 < C ∧ ∀ {s : ℕ}, 1 ≤ s →
      ∃ S : Finset (ℕ →₀ ℕ), S.card ≤ s ∧
        ∀ {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
          {f : UnitCubeInf → V}, InHoloClass b f →
            bestSTermError s 2 (legendreCoeff f) ≤ C * (s : ℝ) ^ (1 / (2 : ℝ) - 1 / p) ∧
            l2BochnerNorm (fun y ↦ f y - legendrePartialSum S (legendreCoeff f) y) ≤
              C * (s : ℝ) ^ (1 / (2 : ℝ) - 1 / p) := by
  obtain ⟨C, hC_pos, hmain⟩ := best_s_term_algebraic_convergence hp0 hp1 hb hb_lp
  refine ⟨C, hC_pos, fun {s} hs ↦ ?_⟩
  obtain ⟨S, hScard, hS⟩ := hmain hs (by linarith) le_rfl
  refine ⟨S, hScard, fun {V} _ _ _ {f} hf ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hS hf
  refine ⟨h1.trans h2, ?_⟩
  rw [l2BochnerNorm_def,
    l2BochnerNorm_sub_legendrePartialSum_sq_of_continuous (continuous_of_inHoloClass hf) S,
    Real.sqrt_eq_rpow]
  have heq : (∑' ν : ℕ →₀ ℕ, if ν ∈ S then 0 else ‖legendreCoeff f ν‖ ^ 2) =
      ∑' ν : ℕ →₀ ℕ, if ν ∈ S then 0 else ‖legendreCoeff f ν‖ ^ (2 : ℝ) :=
    tsum_congr fun ν ↦ by split_ifs <;> [rfl; rw [Real.rpow_two]]
  exact heq ▸ h2

/-- **Explicit counterexample refuting the literal left-hand subscript `\sigma_s(c)_{p;V}` in
`\label{t:best-s-term}`**: for `V = ℝ`, `p = 1/2`, `q = 2`, and `s = 1`, there exist `b ≥ 0`
(`b = ![1/4, 1/4, 1/4, 0, ...]`) in `ℓ^{1/2}(ℕ)` and `f ∈ InHoloClass b`
(`f(y) = (1/15)(y_0 + y_1 + y_2)`) such that for every `S` with `S.card ≤ 1`,
`bestSTermError 1 (1/2) (legendreCoeff f) >
(∑' ν, if ν ∈ S then 0 else ‖legendreCoeff f ν‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ))` (`≤ √3 c < 4 c`). -/
theorem best_s_term_p_subscript_counterexample :
    ∃ (b : ℕ → ℝ) (f : UnitCubeInf → ℝ),
      (∀ j, 0 ≤ b j) ∧ InLpSeq (1 / 2) b ∧ InHoloClass b f ∧
      ∀ S : Finset (ℕ →₀ ℕ), S.card ≤ 1 →
        (∑' ν : ℕ →₀ ℕ, if ν ∈ S then 0 else ‖legendreCoeff f ν‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) <
          bestSTermError 1 (1 / 2) (legendreCoeff f) := by
  let b : ℕ → ℝ := fun j ↦ if j < 3 then 1 / 4 else 0
  have hb_nn : ∀ j, 0 ≤ b j := fun j ↦ by dsimp [b]; split_ifs <;> norm_num
  have hb_lp : InLpSeq (1 / 2) b := inLpSeq_of_finset_support (by norm_num) (Finset.range 3)
    fun j hj ↦ by
      dsimp [b]; rw [Finset.mem_range] at hj; exact ite_eq_right_iff.mpr fun h ↦ absurd h hj
  let ρbar : Fin 3 → ℝ := fun _ ↦ invBernsteinExcess 4
  have hρbar : ∀ i : Fin 3, 1 < ρbar i := fun _ ↦ one_lt_invBernsteinExcess (by norm_num)
  have ha_val : ∀ i : Fin 3, Complex.bernsteinSemiMajor (ρbar i) = 5 := fun _ ↦ by
    have := bernsteinExcess_invBernsteinExcess (t := 4) (by norm_num)
    rw [bernsteinExcess_def] at this; linarith
  let α : ℝ := 1 / 15
  let f₀ : (Fin 3 → Set.Icc (-1 : ℝ) 1) → ℝ := fun x ↦ α * ((x 0 : ℝ) + (x 1 : ℝ) + (x 2 : ℝ))
  let F₀ : (Fin 3 → ℂ) → ℂ := fun z ↦ (α : ℂ) * (z 0 + z 1 + z 2)
  have hF₀_diff : Differentiable ℂ F₀ :=
    (((differentiable_apply (0 : Fin 3)).add (differentiable_apply (1 : Fin 3))).add
      (differentiable_apply (2 : Fin 3))).const_mul (α : ℂ)
  have hf_hol₀ : InHoloClass (fun j ↦ if h : j < 3 then 1 / bernsteinExcess (ρbar ⟨j, h⟩) else 0)
      (fun y : UnitCubeInf ↦ f₀ (fun i : Fin 3 ↦ y i.1)) :=
    inHoloClass_finDim hρbar isOpen_univ (Set.subset_univ _) hF₀_diff.differentiableOn
      (fun z hz ↦ by
        have hzi : ∀ i : Fin 3, ‖z i‖ ≤ 5 := fun i ↦ (ha_val i) ▸
          norm_le_bernsteinSemiMajor_of_mem_closedBernsteinEllipse
            (hρbar i).le (hz i (Set.mem_univ _))
        have htri : ‖z 0 + z 1 + z 2‖ ≤ ‖z 0‖ + ‖z 1‖ + ‖z 2‖ := by
          have h1 := norm_add_le (z 0 + z 1) (z 2)
          have h2 := norm_add_le (z 0) (z 1)
          linarith
        calc ‖F₀ z‖ = α * ‖z 0 + z 1 + z 2‖ := by
              dsimp [F₀]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          _ ≤ α * (‖z 0‖ + ‖z 1‖ + ‖z 2‖) := mul_le_mul_of_nonneg_left htri (by positivity)
          _ ≤ (1 / 15 : ℝ) * (5 + 5 + 5) := by
              have h0 := hzi 0; have h1 := hzi 1; have h2 := hzi 2; dsimp [α]; gcongr
          _ = 1 := by norm_num)
      (fun x ↦ by dsimp [F₀, f₀]; push_cast; ring)
  have hb_eq : (fun j : ℕ ↦ if h : j < 3 then 1 / bernsteinExcess (ρbar ⟨j, h⟩) else 0) = b := by
    ext j; by_cases hj : j < 3
    · simp [b, hj, ρbar, bernsteinExcess_invBernsteinExcess (t := 4) (by norm_num)]
    · simp [b, hj]
  let f : UnitCubeInf → ℝ := fun y ↦ f₀ (fun i : Fin 3 ↦ y i.1)
  have hf_hol : InHoloClass b f := hb_eq ▸ hf_hol₀
  let c : ℝ := α / Real.sqrt 3
  have hc_pos : 0 < c := div_pos (by positivity) (Real.sqrt_pos.mpr (by norm_num))
  let T : Finset (ℕ →₀ ℕ) := {Finsupp.single 0 1, Finsupp.single 1 1, Finsupp.single 2 1}
  let cHat : (ℕ →₀ ℕ) → ℝ := fun _ ↦ c
  have hf_eq : f = legendrePartialSum T cHat := by
    ext y; rw [legendrePartialSum_def]
    have h01 : Finsupp.single 0 (1 : ℕ) ≠ Finsupp.single 1 1 := fun h ↦ by
      simpa using DFunLike.congr_fun h 0
    have h02 : Finsupp.single 0 (1 : ℕ) ≠ Finsupp.single 2 1 := fun h ↦ by
      simpa using DFunLike.congr_fun h 0
    have h12 : Finsupp.single 1 (1 : ℕ) ≠ Finsupp.single 2 1 := fun h ↦ by
      simpa using DFunLike.congr_fun h 1
    rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
      Finset.sum_singleton]
    simp only [cHat, smul_eq_mul, legendreMultiCube_single, legendre1D_one]
    have hsq : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    dsimp [f, f₀, c]; field_simp [hsq]; ring
  have hcoeff : ∀ ν : ℕ →₀ ℕ, legendreCoeff f ν = if ν ∈ T then c else 0 := fun ν ↦ by
    rw [hf_eq, legendreCoeff_legendrePartialSum]
  have h01 : Finsupp.single 0 (1 : ℕ) ≠ Finsupp.single 1 1 := fun h ↦ by
    simpa using DFunLike.congr_fun h 0
  have h02 : Finsupp.single 0 (1 : ℕ) ≠ Finsupp.single 2 1 := fun h ↦ by
    simpa using DFunLike.congr_fun h 0
  have h12 : Finsupp.single 1 (1 : ℕ) ≠ Finsupp.single 2 1 := fun h ↦ by
    simpa using DFunLike.congr_fun h 1
  have hT_card : T.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h01, h02]),
      Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]
  have hbest_ge : 4 * c ≤ bestSTermError 1 (1 / 2) (legendreCoeff f) := by
    rw [bestSTermError_def]
    refine le_csInf ⟨_, 0, by simp, by simp, rfl⟩ ?_
    rintro r ⟨z, hfin, hcard, rfl⟩
    have hcard_supp : (Function.support z ∩ (T : Set (ℕ →₀ ℕ))).ncard ≤ 1 :=
      (Set.ncard_le_ncard Set.inter_subset_left hfin).trans hcard
    have hT_ncard : (T : Set (ℕ →₀ ℕ)).ncard = 3 := by rw [Set.ncard_coe_finset, hT_card]
    have hsub_ncard : 2 ≤ ((T : Set (ℕ →₀ ℕ)) \ Function.support z).ncard := by
      have hdisj :=
        Set.ncard_inter_add_ncard_sdiff_eq_ncard (T : Set (ℕ →₀ ℕ)) (Function.support z)
          T.finite_toSet
      rw [Set.inter_comm] at hdisj; omega
    obtain ⟨ν₁, hν₁_mem, ν₂, hν₂_mem, hν₁₂⟩ :=
      (Set.one_lt_ncard (T.finite_toSet.subset Set.sdiff_subset)).mp (by omega :
        1 < ((T : Set (ℕ →₀ ℕ)) \ Function.support z).ncard)
    have hν₁T : ν₁ ∈ T := hν₁_mem.1
    have hν₂T : ν₂ ∈ T := hν₂_mem.1
    have hz₁ : z ν₁ = 0 := by
      by_contra h; exact hν₁_mem.2 (Function.mem_support.mpr h)
    have hz₂ : z ν₂ = 0 := by
      by_contra h; exact hν₂_mem.2 (Function.mem_support.mpr h)
    have hterm_ge : ∀ ν ∈ ({ν₁, ν₂} : Finset (ℕ →₀ ℕ)),
        c ^ (1 / 2 : ℝ) ≤ ‖legendreCoeff f ν - z ν‖ ^ (1 / 2 : ℝ) := fun ν hν ↦ by
      rcases Finset.mem_insert.mp hν with rfl | hν'
      · simp [hcoeff, hν₁T, hz₁, Real.norm_of_nonneg hc_pos.le]
      · rw [Finset.mem_singleton.mp hν']
        simp [hcoeff, hν₂T, hz₂, Real.norm_of_nonneg hc_pos.le]
    have hsum_ge :
        2 * c ^ (1 / 2 : ℝ) ≤ ∑' ν : ℕ →₀ ℕ, ‖legendreCoeff f ν - z ν‖ ^ (1 / 2 : ℝ) := by
      let Ssub : Finset (ℕ →₀ ℕ) := {ν₁, ν₂}
      have hcard2 : Ssub.card = 2 := by rw [Finset.card_insert_of_notMem (by simp [hν₁₂]),
        Finset.card_singleton]
      have hfin_sum :
          2 * c ^ (1 / 2 : ℝ) ≤ ∑ ν ∈ Ssub, ‖legendreCoeff f ν - z ν‖ ^ (1 / 2 : ℝ) := by
        calc 2 * c ^ (1 / 2 : ℝ) = ∑ _ν ∈ Ssub, c ^ (1 / 2 : ℝ) := by
              rw [Finset.sum_const, hcard2, nsmul_eq_mul]; ring
          _ ≤ ∑ ν ∈ Ssub, ‖legendreCoeff f ν - z ν‖ ^ (1 / 2 : ℝ) := Finset.sum_le_sum hterm_ge
      have hsumm : Summable fun ν ↦ ‖legendreCoeff f ν - z ν‖ ^ (1 / 2 : ℝ) := by
        have hdom_fin : (Function.support z ∪ T).Finite := hfin.union T.finite_toSet
        refine summable_of_ne_finset_zero (s := hdom_fin.toFinset) fun ν hν ↦ ?_
        have h1 : ν ∉ Function.support z := fun h ↦ hν (hdom_fin.mem_toFinset.mpr (Or.inl h))
        have h2 : ν ∉ T := fun h ↦ hν (hdom_fin.mem_toFinset.mpr (Or.inr h))
        rw [Function.notMem_support.mp h1, hcoeff ν, ite_eq_right_iff.mpr fun h ↦ absurd h h2,
          sub_zero, norm_zero, Real.zero_rpow (by norm_num)]
      exact hfin_sum.trans (hsumm.sum_le_tsum Ssub fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
    have hrpow := Real.rpow_le_rpow (by positivity) hsum_ge
      (by norm_num : (0 : ℝ) ≤ 1 / (1 / 2 : ℝ))
    have hlhs : (2 * c ^ (1 / 2 : ℝ)) ^ (1 / (1 / 2 : ℝ)) = 4 * c := by
      rw [show (1 / (1 / 2 : ℝ) : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, mul_pow,
        ← Real.rpow_natCast (c ^ (1 / 2 : ℝ)), ← Real.rpow_mul hc_pos.le]
      norm_num
    exact hlhs ▸ hrpow
  refine ⟨b, f, hb_nn, hb_lp, hf_hol, fun S _ ↦ ?_⟩
  have hsum_eq : ∑' ν : ℕ →₀ ℕ, (if ν ∈ S then 0 else ‖legendreCoeff f ν‖ ^ (2 : ℝ)) =
      ∑ ν ∈ T, (if ν ∈ S then 0 else ‖legendreCoeff f ν‖ ^ (2 : ℝ)) := by
    refine tsum_eq_sum fun ν hν ↦ ?_
    by_cases hνS : ν ∈ S
    · simp [hνS]
    · simp [hνS, hcoeff ν, hν]
  have hsum_le : ∑' ν : ℕ →₀ ℕ, (if ν ∈ S then 0 else ‖legendreCoeff f ν‖ ^ (2 : ℝ)) ≤
      3 * c ^ 2 := by
    rw [hsum_eq]
    calc ∑ ν ∈ T, (if ν ∈ S then 0 else ‖legendreCoeff f ν‖ ^ (2 : ℝ))
        ≤ ∑ ν ∈ T, c ^ 2 := Finset.sum_le_sum fun ν hν ↦ by
          by_cases hνS : ν ∈ S
          · simp [hνS, sq_nonneg]
          · simp [hνS, hcoeff ν, hν, Real.norm_of_nonneg hc_pos.le]
      _ = 3 * c ^ 2 := by rw [Finset.sum_const, hT_card, nsmul_eq_mul]; norm_num
  have hrpow_le : (∑' ν : ℕ →₀ ℕ, (if ν ∈ S then 0 else ‖legendreCoeff f ν‖ ^ (2 : ℝ))) ^
      (1 / (2 : ℝ)) ≤ Real.sqrt 3 * c := by
    refine (Real.rpow_le_rpow (tsum_nonneg fun _ ↦ by split_ifs <;> positivity) hsum_le
      (by norm_num)).trans_eq ?_
    rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num), Real.sqrt_sq hc_pos.le]
  have hsqrt3 : Real.sqrt 3 < 4 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  nlinarith

end BestSTermUnstructured

/-! ### 2. Lower Sets, Anchored Sets, and Hyperbolic Cross (`\label{t:best-s-term-anchored}`) -/

section LowerAnchoredAndHyperbolicCross

/-- **Algebraic convergence in lower sets (`\label{t:best-s-term-anchored}`)**: for `0 < p < 1`
and `b ∈ ℓ^p(ℕ)` (`b ≥ 0`), there exists a uniform finite lower set `S` with `S.card ≤ s`
attaining the `C s^{1/q - 1/p}` tail bound uniformly over all `f ∈ InHoloClass b`. -/
theorem best_s_term_lowerSet_convergence {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {b : ℕ → ℝ}
    (hb : ∀ j, 0 ≤ b j) (hb_lp : InLpSeq p b) :
    ∃ C : ℝ, 0 < C ∧ ∀ {s : ℕ}, 1 ≤ s → ∀ {q : ℝ}, p ≤ q → q ≤ 2 →
      ∃ S : Finset (ℕ →₀ ℕ), IsLowerSet (S : Set (ℕ →₀ ℕ)) ∧ S.card ≤ s ∧
        ∀ {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
          {f : UnitCubeInf → V}, InHoloClass b f →
            (∑' ν : ℕ →₀ ℕ, if ν ∈ S then 0 else ‖legendreCoeff f ν‖ ^ q) ^ (1 / q) ≤
              C * (s : ℝ) ^ (1 / q - 1 / p) := by
  obtain ⟨d, hd_nn, hd_anti, hd_sum, hd_maj⟩ :=
    exists_antitone_majorant_legendreCoeff hp0 hp1 hb hb_lp
  let D := (∑' ν : ℕ →₀ ℕ, (d ν) ^ p) ^ (1 / p)
  have hD_nn : 0 ≤ D := Real.rpow_nonneg (tsum_nonneg fun ν ↦ Real.rpow_nonneg (hd_nn ν) _) _
  refine ⟨1 + D, by linarith, fun {s} hs {q} hpq _ ↦ ?_⟩
  obtain ⟨S, hS_low, hScard, htail⟩ :=
    exists_lowerSet_stechkin_of_majorant (V := ℝ) hd_nn hd_anti hp0 hpq hd_sum hs
  refine ⟨S, hS_low, hScard, fun {V} _ _ _ {f} hf ↦ ?_⟩
  have h2 := htail (fun ν ↦ ‖legendreCoeff f ν‖) fun ν ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    exact majorant_norm_le_of_weighted (hd_maj hf) ν
  have hnorm_eq : ∀ ν : ℕ →₀ ℕ, ‖‖legendreCoeff f ν‖‖ ^ q = ‖legendreCoeff f ν‖ ^ q := fun ν ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  simp_rw [hnorm_eq] at h2
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hle : (s : ℝ) ^ (1 / q - 1 / p) * D ≤ (1 + D) * (s : ℝ) ^ (1 / q - 1 / p) := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hs_pos.le _)
  exact h2.trans hle

/-- **Algebraic convergence in anchored sets (`\label{t:best-s-term-anchored}`)**: under
`InMonotoneLp p b` (`0 < p < 1`, `b ≥ 0`), the uniform near-best set `S` (`S.card ≤ s`) can be
chosen to be anchored (`IsAnchoredSet`). -/
theorem best_s_term_anchoredSet_convergence {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {b : ℕ → ℝ}
    (hb : ∀ j, 0 ≤ b j) (hb_mon : InMonotoneLp p b) :
    ∃ C : ℝ, 0 < C ∧ ∀ {s : ℕ}, 1 ≤ s → ∀ {q : ℝ}, p ≤ q → q ≤ 2 →
      ∃ S : Finset (ℕ →₀ ℕ), IsAnchoredSet (S : Set (ℕ →₀ ℕ)) ∧ S.card ≤ s ∧
        ∀ {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
          {f : UnitCubeInf → V}, InHoloClass b f →
            (∑' ν : ℕ →₀ ℕ, if ν ∈ S then 0 else ‖legendreCoeff f ν‖ ^ q) ^ (1 / q) ≤
              C * (s : ℝ) ^ (1 / q - 1 / p) := by
  obtain ⟨d, hd_nn, hd_anti, hd_coord, hd_sum, hd_maj⟩ :=
    exists_anchored_majorant_legendreCoeff hp0 hp1 hb hb_mon
  let D := (∑' ν : ℕ →₀ ℕ, (d ν) ^ p) ^ (1 / p)
  have hD_nn : 0 ≤ D := Real.rpow_nonneg (tsum_nonneg fun ν ↦ Real.rpow_nonneg (hd_nn ν) _) _
  refine ⟨1 + D, by linarith, fun {s} hs {q} hpq _ ↦ ?_⟩
  obtain ⟨S, hS_anch, hScard, htail⟩ :=
    exists_anchoredSet_stechkin_of_majorant (V := ℝ) hd_nn hd_anti hd_coord hp0 hpq hd_sum hs
  refine ⟨S, hS_anch, hScard, fun {V} _ _ _ {f} hf ↦ ?_⟩
  have h2 := htail (fun ν ↦ ‖legendreCoeff f ν‖) fun ν ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    exact majorant_norm_le_of_weighted (hd_maj hf) ν
  have hnorm_eq : ∀ ν : ℕ →₀ ℕ, ‖‖legendreCoeff f ν‖‖ ^ q = ‖legendreCoeff f ν‖ ^ q := fun ν ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  simp_rw [hnorm_eq] at h2
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hle : (s : ℝ) ^ (1 / q - 1 / p) * D ≤ (1 + D) * (s : ℝ) ^ (1 / q - 1 / p) := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hs_pos.le _)
  exact h2.trans hle

/-- **Hilbert `L^2_ϱ(U; V)` hyperbolic cross truncation bound**: when `b ∈ ℓ^p_M(ℕ)` (`0 < p < 1`,
`b ≥ 0`), `l2BochnerNorm (f - f_{Λ^{HCI}_s}) ≤ C s^{1/2 - 1/p}` uniformly for all `s ≥ 1` and
all `f ∈ InHoloClass b`. -/
theorem l2BochnerNorm_sub_hyperbolicCross_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {b : ℕ → ℝ}
    (hb : ∀ j, 0 ≤ b j) (hb_mon : InMonotoneLp p b) :
    ∃ C : ℝ, 0 < C ∧ ∀ {s : ℕ}, 1 ≤ s →
      ∀ {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
        {f : UnitCubeInf → V}, InHoloClass b f →
          l2BochnerNorm (fun y ↦
            f y - legendrePartialSum (hyperbolicCross s) (legendreCoeff f) y) ≤
            C * (s : ℝ) ^ (1 / (2 : ℝ) - 1 / p) := by
  obtain ⟨C, hC_pos, hmain⟩ := best_s_term_anchoredSet_convergence hp0 hp1 hb hb_mon
  refine ⟨C, hC_pos, fun {s} hs {V} _ _ _ {f} hf ↦ ?_⟩
  obtain ⟨S, hS_anch, hScard, hS⟩ := hmain hs (by linarith) le_rfl
  have hsub : S ⊆ hyperbolicCross s := subset_hyperbolicCross_of_isAnchoredSet hS_anch hs hScard
  have hcont := continuous_of_inHoloClass hf
  have hsum2 := summable_norm_sq_legendreCoeff_of_continuous hcont
  have hsum_S : Summable fun ν : ℕ →₀ ℕ ↦ if ν ∈ S then 0 else ‖legendreCoeff f ν‖ ^ 2 :=
    hsum2.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
      (fun _ ↦ by split_ifs <;> [exact sq_nonneg _; exact le_rfl])
  have hsum_HC : Summable fun ν : ℕ →₀ ℕ ↦
      if ν ∈ hyperbolicCross s then 0 else ‖legendreCoeff f ν‖ ^ 2 :=
    hsum2.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
      (fun _ ↦ by split_ifs <;> [exact sq_nonneg _; exact le_rfl])
  have htsum_le : (∑' ν : ℕ →₀ ℕ, if ν ∈ hyperbolicCross s then 0 else ‖legendreCoeff f ν‖ ^ 2) ≤
      ∑' ν : ℕ →₀ ℕ, if ν ∈ S then 0 else ‖legendreCoeff f ν‖ ^ 2 :=
    hsum_HC.tsum_le_tsum (fun ν ↦ by
      by_cases hνS : ν ∈ S
      · simp [hνS, hsub hνS]
      · by_cases hνH : ν ∈ hyperbolicCross s <;> simp [hνS, hνH]) hsum_S
  rw [l2BochnerNorm_def,
    l2BochnerNorm_sub_legendrePartialSum_sq_of_continuous hcont (hyperbolicCross s),
    Real.sqrt_eq_rpow]
  refine (Real.rpow_le_rpow (tsum_nonneg fun _ ↦ by split_ifs <;> positivity) htsum_le
    (by positivity)).trans ?_
  have heq : (∑' ν : ℕ →₀ ℕ, if ν ∈ S then 0 else ‖legendreCoeff f ν‖ ^ 2) =
      ∑' ν : ℕ →₀ ℕ, if ν ∈ S then 0 else ‖legendreCoeff f ν‖ ^ (2 : ℝ) :=
    tsum_congr fun ν ↦ by split_ifs <;> [rfl; rw [Real.rpow_two]]
  exact heq ▸ hS hf

/-- **Uniform `L^∞` hyperbolic-cross truncation and `ℓ^1_u` coefficient bound**: for `0 < p < 1`
and `b ∈ ℓ^p_M(ℕ)` (`b ≥ 0`), there exists `C > 0` such that for every `s ≥ 1`, Hilbert space `V`,
and `f ∈ InHoloClass b`, `‖f y - f_{Λ^{HCI}_s}(y)‖ ≤ C s^{1 - 1/p}` everywhere on `UnitCubeInf`,
and `∑_{ν ∈ Λ^{HCI}_s} u_ν ‖c_ν‖ ≤ C`. -/
theorem norm_sub_hyperbolicCross_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {b : ℕ → ℝ}
    (hb : ∀ j, 0 ≤ b j) (hb_mon : InMonotoneLp p b) :
    ∃ C : ℝ, 0 < C ∧ ∀ {s : ℕ}, 1 ≤ s →
      ∀ {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
        {f : UnitCubeInf → V}, InHoloClass b f →
          (∀ y : UnitCubeInf,
            ‖f y - legendrePartialSum (hyperbolicCross s) (legendreCoeff f) y‖ ≤
              C * (s : ℝ) ^ (1 - 1 / p)) ∧
          ∑ ν ∈ hyperbolicCross s, legendreWeight ν * ‖legendreCoeff f ν‖ ≤ C := by
  obtain ⟨d, hd_nn, hd_anti, hd_coord, hd_sum, hd_maj⟩ :=
    exists_anchored_majorant_legendreCoeff hp0 hp1 hb hb_mon
  let Dp := (∑' ν : ℕ →₀ ℕ, (d ν) ^ p) ^ (1 / p)
  have hd_lp : InLpSeq p d := (inLpSeq_def p d).mpr (hd_sum.congr fun ν ↦ by
    rw [Real.norm_of_nonneg (hd_nn ν)])
  have hd_l1 : Summable d := (hd_lp.mono_exponent hp0 hp1.le).congr fun ν ↦ by
    rw [Real.norm_of_nonneg (hd_nn ν), Real.rpow_one]
  let D1 := ∑' ν : ℕ →₀ ℕ, d ν
  let C := 1 + Dp + D1
  have hDp_nn : 0 ≤ Dp := Real.rpow_nonneg (tsum_nonneg fun ν ↦ Real.rpow_nonneg (hd_nn ν) _) _
  have hD1_nn : 0 ≤ D1 := tsum_nonneg hd_nn
  refine ⟨C, by linarith, fun {s} hs {V} _ _ _ {f} hf ↦ ?_⟩
  obtain ⟨S, hS_anch, hScard, htail⟩ :=
    exists_anchoredSet_stechkin_of_majorant (V := ℝ) hd_nn hd_anti hd_coord hp0 hp1.le hd_sum hs
  have hsub : S ⊆ hyperbolicCross s := subset_hyperbolicCross_of_isAnchoredSet hS_anch hs hScard
  have hsum_w :=
    summable_legendreWeight_mul_norm_legendreCoeff hp0 hp1 hb (hb_mon.inLpSeq hp0.le) hf
  have hsum_S :
      Summable fun ν : ℕ →₀ ℕ ↦ if ν ∈ S then 0 else legendreWeight ν * ‖legendreCoeff f ν‖ :=
    hsum_w.of_nonneg_of_le
      (fun ν ↦ by
        by_cases h : ν ∈ S <;> simp [h, mul_nonneg (legendreWeight_pos _).le (norm_nonneg _)])
      (fun ν ↦ by
        by_cases h : ν ∈ S <;> simp [h, mul_nonneg (legendreWeight_pos _).le (norm_nonneg _)])
  have hsum_HC : Summable fun ν : ℕ →₀ ℕ ↦
      if ν ∈ hyperbolicCross s then 0 else legendreWeight ν * ‖legendreCoeff f ν‖ :=
    hsum_w.of_nonneg_of_le
      (fun ν ↦ by
        by_cases h : ν ∈ hyperbolicCross s <;>
          simp [h, mul_nonneg (legendreWeight_pos _).le (norm_nonneg _)])
      (fun ν ↦ by
        by_cases h : ν ∈ hyperbolicCross s <;>
          simp [h, mul_nonneg (legendreWeight_pos _).le (norm_nonneg _)])
  have hS_bound := htail (fun ν ↦ legendreWeight ν * ‖legendreCoeff f ν‖) fun ν ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (legendreWeight_pos _).le (norm_nonneg _))]
    exact (hd_maj hf ν).2
  have hS_rew :
      (∑' ν : ℕ →₀ ℕ, if ν ∈ S then 0 else ‖legendreWeight ν * ‖legendreCoeff f ν‖‖ ^ (1 : ℝ)) ^
          (1 / (1 : ℝ)) =
        ∑' ν : ℕ →₀ ℕ, if ν ∈ S then 0 else legendreWeight ν * ‖legendreCoeff f ν‖ := by
    rw [div_one, Real.rpow_one]
    exact tsum_congr fun ν ↦ by
      split_ifs
      · rfl
      · rw [Real.norm_of_nonneg (mul_nonneg (legendreWeight_pos _).le (norm_nonneg _)),
          Real.rpow_one]
  rw [hS_rew, div_one] at hS_bound
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hinf : ∀ y : UnitCubeInf,
      ‖f y - legendrePartialSum (hyperbolicCross s) (legendreCoeff f) y‖ ≤
        C * (s : ℝ) ^ (1 - 1 / p) :=
    fun y ↦ by
      have h1 := norm_sub_legendrePartialSum_le_tsum hp0 hp1 hb (hb_mon.inLpSeq hp0.le) hf
        (hyperbolicCross s) y
      have htsum_le := hsum_HC.tsum_le_tsum (fun ν ↦ by
        by_cases hνS : ν ∈ S
        · simp [hνS, hsub hνS]
        · by_cases hνH : ν ∈ hyperbolicCross s <;>
            simp [hνS, hνH, mul_nonneg (legendreWeight_pos _).le (norm_nonneg _)]) hsum_S
      have hC_le : (s : ℝ) ^ (1 - 1 / p) * Dp ≤ C * (s : ℝ) ^ (1 - 1 / p) := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hs_pos.le _)
      exact (h1.trans (htsum_le.trans hS_bound)).trans hC_le
  have hl1 : ∑ ν ∈ hyperbolicCross s, legendreWeight ν * ‖legendreCoeff f ν‖ ≤ C := by
    calc ∑ ν ∈ hyperbolicCross s, legendreWeight ν * ‖legendreCoeff f ν‖
        ≤ ∑ ν ∈ hyperbolicCross s, d ν := Finset.sum_le_sum fun ν _ ↦ (hd_maj hf ν).2
      _ ≤ D1 := hd_l1.sum_le_tsum (hyperbolicCross s) fun ν _ ↦ hd_nn ν
      _ ≤ C := by linarith
  exact ⟨hinf, hl1⟩

end LowerAnchoredAndHyperbolicCross

/-! ### 3. Weighted `k`-Term Approximation (`\label{t:best-s-term-weighted}`) -/

section WeightedBestSTerm

/-- **Algebraic convergence of the weighted best `k`-term approximation
(`\label{t:best-s-term-weighted}`)**: for `0 < p < 1` and `b ∈ ℓ^p(ℕ)` (`b ≥ 0`), there exists
`C > 0` depending only on `b` and `p` such that for every `k > 0` and `p ≤ q ≤ 2`, there exists
a finite index set `S` (uniform over `V` and `f`) with
`Matrix.weightedSupportCard legendreWeight S ≤ k` and
`weightedLpNorm q legendreWeight (tail_S c) ≤ C * k^{1/q - 1/p}` for every Banach space `V` and
`f ∈ InHoloClass b`. -/
theorem best_s_term_weighted_convergence {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {b : ℕ → ℝ}
    (hb : ∀ j, 0 ≤ b j) (hb_lp : InLpSeq p b) :
    ∃ C : ℝ, 0 < C ∧ ∀ {k : ℝ}, 0 < k → ∀ {q : ℝ}, p ≤ q → q ≤ 2 →
      ∃ S : Finset (ℕ →₀ ℕ), Matrix.weightedSupportCard legendreWeight S ≤ k ∧
        ∀ {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
          {f : UnitCubeInf → V}, InHoloClass b f →
            weightedLpNorm q legendreWeight
                (fun ν ↦ if ν ∈ S then 0 else legendreCoeff f ν) ≤
              C * k ^ (1 / q - 1 / p) := by
  obtain ⟨d, hd_nn, _, hd_sum, hd_maj⟩ := exists_antitone_majorant_legendreCoeff hp0 hp1 hb hb_lp
  let d_u : (ℕ →₀ ℕ) → ℝ := fun ν ↦ d ν / (legendreWeight ν) ^ (2 / p)
  have hdu_nn : ∀ ν, 0 ≤ d_u ν := fun ν ↦
    div_nonneg (hd_nn ν) (Real.rpow_nonneg (legendreWeight_pos ν).le _)
  have hdu_eq : ∀ ν, (legendreWeight ν) ^ 2 * (d_u ν) ^ p = (d ν) ^ p := fun ν ↦ by
    have hw_pos := legendreWeight_pos ν
    dsimp [d_u]
    rw [Real.div_rpow (hd_nn ν) (Real.rpow_nonneg hw_pos.le _),
      ← Real.rpow_mul hw_pos.le, div_mul_cancel₀ _ hp0.ne',
      Real.rpow_two, mul_div_cancel₀ _ (sq_pos_of_pos hw_pos).ne']
  have hdu_sum : Summable (fun ν ↦ (legendreWeight ν) ^ 2 * (d_u ν) ^ p) :=
    hd_sum.congr fun ν ↦ (hdu_eq ν).symm
  let D := (∑' ν : ℕ →₀ ℕ, (d ν) ^ p) ^ (1 / p)
  have hD_nn : 0 ≤ D := Real.rpow_nonneg (tsum_nonneg fun ν ↦ Real.rpow_nonneg (hd_nn ν) _) _
  refine ⟨1 + D, by linarith, fun {k} hk {q} hpq _hq2 ↦ ?_⟩
  have hq : 0 < q := lt_of_lt_of_le hp0 hpq
  obtain ⟨S, _, hcard, hq_sum, hbound⟩ := exists_finset_weighted_stechkin_of_majorant
    one_le_legendreWeight hdu_nn hp0 hpq hdu_sum hk
  refine ⟨S, hcard, fun {V} _ _ _ {f} hf ↦ ?_⟩
  have hcw_le : ∀ ν : ℕ →₀ ℕ, ‖legendreCoeff f ν‖ / legendreWeight ν ≤ d_u ν := fun ν ↦ by
    have hw1 := one_le_legendreWeight ν
    rw [div_le_div_iff₀ (legendreWeight_pos ν) (Real.rpow_pos_of_pos (legendreWeight_pos ν) _)]
    have h1 := (hd_maj hf ν).1
    calc ‖legendreCoeff f ν‖ * (legendreWeight ν) ^ (2 / p)
        = (legendreWeight ν) ^ (2 / p) * ‖legendreCoeff f ν‖ := mul_comm _ _
      _ ≤ d ν := h1
      _ ≤ d ν * legendreWeight ν := le_mul_of_one_le_right (hd_nn ν) hw1
  have hterm_le : ∀ ν : ℕ →₀ ℕ,
      (legendreWeight ν) ^ (2 - q) * ‖if ν ∈ S then (0 : V) else legendreCoeff f ν‖ ^ q ≤
        if ν ∈ S then 0 else (legendreWeight ν) ^ 2 * (d_u ν) ^ q := fun ν ↦ by
    by_cases hν : ν ∈ S
    · simp [hν, hq.ne']
    · simp only [hν, ↓reduceIte]
      have hw_pos := legendreWeight_pos ν
      calc (legendreWeight ν) ^ (2 - q) * ‖legendreCoeff f ν‖ ^ q
          = (legendreWeight ν) ^ 2 * (‖legendreCoeff f ν‖ / legendreWeight ν) ^ q := by
            rw [Real.div_rpow (norm_nonneg _) hw_pos.le, Real.rpow_sub hw_pos,
              Real.rpow_two (legendreWeight ν), div_eq_mul_inv, div_eq_mul_inv]
            ring
        _ ≤ (legendreWeight ν) ^ 2 * (d_u ν) ^ q := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (div_nonneg (norm_nonneg _) hw_pos.le) (hcw_le ν) hq.le)
            (sq_nonneg _)
  have hc_sum : Summable (fun ν : ℕ →₀ ℕ ↦
      (legendreWeight ν) ^ (2 - q) * ‖if ν ∈ S then (0 : V) else legendreCoeff f ν‖ ^ q) := by
    exact hq_sum.of_nonneg_of_le (fun ν ↦ mul_nonneg (Real.rpow_nonneg (legendreWeight_pos ν).le _)
      (Real.rpow_nonneg (norm_nonneg _) _)) hterm_le
  rw [weightedLpNorm_def]
  have htsum := Real.rpow_le_rpow (tsum_nonneg fun ν ↦ mul_nonneg
    (Real.rpow_nonneg (legendreWeight_pos ν).le _) (Real.rpow_nonneg (norm_nonneg _) _))
    (hc_sum.tsum_le_tsum hterm_le hq_sum) (one_div_nonneg.mpr hq.le)
  have hD_eq : (∑' ν : ℕ →₀ ℕ, (legendreWeight ν) ^ 2 * (d_u ν) ^ p) ^ (1 / p) = D := by
    congr 1; exact tsum_congr hdu_eq
  rw [hD_eq] at hbound
  have hD_le : k ^ (1 / q - 1 / p) * D ≤ (1 + D) * k ^ (1 / q - 1 / p) := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hk.le _)
  exact (htsum.trans hbound).trans hD_le

/-- **Hilbert `L^2_ϱ(U; V)` weighted `k`-term convergence** (`q = 2` corollary of
`t:best-s-term-weighted`). -/
theorem best_s_term_weighted_l2_convergence {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {b : ℕ → ℝ}
    (hb : ∀ j, 0 ≤ b j) (hb_lp : InLpSeq p b) :
    ∃ C : ℝ, 0 < C ∧ ∀ {k : ℝ}, 0 < k →
      ∃ S : Finset (ℕ →₀ ℕ), Matrix.weightedSupportCard legendreWeight S ≤ k ∧
        ∀ {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
          {f : UnitCubeInf → V}, InHoloClass b f →
            l2BochnerNorm (fun y ↦ f y - legendrePartialSum S (legendreCoeff f) y) ≤
              C * k ^ (1 / (2 : ℝ) - 1 / p) := by
  obtain ⟨C, hC_pos, hmain⟩ := best_s_term_weighted_convergence hp0 hp1 hb hb_lp
  refine ⟨C, hC_pos, fun {k} hk ↦ ?_⟩
  obtain ⟨S, hcard, hS⟩ := hmain hk (by linarith) le_rfl
  refine ⟨S, hcard, fun {V} _ _ _ {f} hf ↦ ?_⟩
  have h2 := hS hf
  rw [weightedLpNorm_two_eq legendreWeight_pos] at h2
  rw [l2BochnerNorm_def,
    l2BochnerNorm_sub_legendrePartialSum_sq_of_continuous (continuous_of_inHoloClass hf) S,
    Real.sqrt_eq_rpow]
  have heq : (∑' ν : ℕ →₀ ℕ, if ν ∈ S then 0 else ‖legendreCoeff f ν‖ ^ 2) =
      ∑' ν : ℕ →₀ ℕ, ‖if ν ∈ S then (0 : V) else legendreCoeff f ν‖ ^ 2 :=
    tsum_congr fun ν ↦ by split_ifs <;> simp
  exact heq ▸ h2

end WeightedBestSTerm

end Papers.arxiv_2404_03761
