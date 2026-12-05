module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Kushpel, "Optimal linear
   approximation and isometric extensions", arXiv:2402.05475v1, https://arxiv.org/abs/2402.05475.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2402.05475/README.md.
-/

public import PaperLib.Analysis.Approximation.FiniteDimWidth

import PaperLib.Combinatorics.SetFamily.HausslerPacking
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.InformationTheory.Hamming

/-!
# Finite-Dimensional `PiLp` Kolmogorov Width Lower Bounds

Deterministic finite-dimensional Kolmogorov width lower bounds supporting Section 3 of Alexander
Kushpel, *"Optimal linear approximation and isometric extensions"* (`arXiv:2402.05475v1`), proved
under standard Lean axioms:

1. `exists_M_lt_kolmogorovWidth_piLp_idCLM_of_le`: Gluskin–Maiorov lower bound `1 / 4 < d_n` for
   `1 ≤ r₁`, `1 ≤ r₂ < ∞` at `M = ⌈4 * n ^ (max r₂ 2 / 2)⌉`.
2. `le_kolmogorovWidth_piLp_idCLM_infty_one`: Schläfli sign-pattern / Hamming-ball lower bound
   `n ≤ d_n(id : ℓ_∞^{16 n} → ℓ_1^{16 n})` for all `n ≥ 1`.
-/

public section

noncomputable section

open Metric Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2402_05475

section FiniteDimLowerBounds

/-- For `1 ≤ r₁`, `1 ≤ r₂ < ∞` and `1 ≤ n`, taking `M = ⌈4 * n ^ (max r₂.toReal 2 / 2)⌉` gives
`1 ≤ M`, `M ≤ 5 * n ^ (max r₂.toReal 2 / 2)`, and
`1 / 4 < kolmogorovWidth ℝ ((PiLp.idCLM ℝ (Fin M) r₁ r₂) '' closedBall 0 1) n`. -/
theorem exists_M_lt_kolmogorovWidth_piLp_idCLM_of_le {r₁ r₂ : ℝ≥0∞}
    [Fact (1 ≤ r₁)] [Fact (1 ≤ r₂)] (hr₂_top : r₂ ≠ ∞) {n : ℕ} (hn : 1 ≤ n) :
    let M : ℕ := Nat.ceil (4 * (n : ℝ) ^ (max r₂.toReal 2 / 2))
    1 ≤ M ∧ (M : ℝ) ≤ 5 * (n : ℝ) ^ (max r₂.toReal 2 / 2) ∧
      1 / 4 <
        Metric.kolmogorovWidth ℝ
          ((PiLp.idCLM ℝ (Fin M) r₁ r₂) '' Metric.closedBall 0 1) n := by
  intro M
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hexp_nn : 0 ≤ max r₂.toReal 2 / 2 := by positivity
  have hpow_ge1 : 1 ≤ (n : ℝ) ^ (max r₂.toReal 2 / 2) :=
    Real.one_le_rpow hn1 hexp_nn
  have hM_ge : 4 * (n : ℝ) ^ (max r₂.toReal 2 / 2) ≤ (M : ℝ) := Nat.le_ceil _
  have hM1 : 1 ≤ M := by
    have hMpos : (0 : ℝ) < M := lt_of_lt_of_le (by positivity) hM_ge
    exact_mod_cast (by linarith : (0 : ℝ) < M)
  have hM_le : (M : ℝ) ≤ 5 * (n : ℝ) ^ (max r₂.toReal 2 / 2) := by
    have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ 4 * (n : ℝ) ^ (max r₂.toReal 2 / 2))
    linarith
  refine ⟨hM1, hM_le, ?_⟩
  by_cases h2r : (2 : ℝ≥0∞) ≤ r₂
  · have h2r' : 2 ≤ r₂.toReal := by
      simpa using ENNReal.toReal_mono hr₂_top h2r
    have hmax : max r₂.toReal 2 / 2 = r₂.toReal / 2 := by
      rw [max_eq_left h2r']
    rw [hmax] at hM_ge
    exact Metric.lt_kolmogorovWidth_piLp_idCLM_ennreal hn r₁ r₂ h2r hr₂_top hM_ge
  · push Not at h2r
    have h2r' : r₂.toReal ≤ 2 := by
      simpa using ENNReal.toReal_mono (by simp) h2r.le
    have hmax : max r₂.toReal 2 / 2 = (2 : ℝ≥0∞).toReal / 2 := by
      rw [max_eq_right h2r', ENNReal.toReal_ofNat]
    rw [hmax] at hM_ge
    have hlow : 1 / 4 <
        Metric.kolmogorovWidth ℝ
          ((PiLp.idCLM ℝ (Fin M) r₁ 2) '' Metric.closedBall 0 1) n :=
      Metric.lt_kolmogorovWidth_piLp_idCLM_ennreal hn r₁ 2 le_rfl (by norm_num) hM_ge
    have himg : (PiLp.idCLM ℝ (Fin M) r₁ 2) '' Metric.closedBall 0 1 =
        (PiLp.idCLM ℝ (Fin M) r₂ 2) ''
          ((PiLp.idCLM ℝ (Fin M) r₁ r₂) '' Metric.closedBall 0 1) := by
      rw [← Set.image_comp, ← ContinuousLinearMap.coe_comp, PiLp.idCLM_comp]
    have hbdd : Bornology.IsBounded
        ((PiLp.idCLM ℝ (Fin M) r₁ r₂) '' Metric.closedBall 0 1) :=
      (PiLp.idCLM ℝ (Fin M) r₁ r₂).lipschitzWith.isBounded_image Metric.isBounded_closedBall
    let _ : Nonempty (Fin M) := ⟨⟨0, hM1⟩⟩
    have hup : Metric.kolmogorovWidth ℝ
          ((PiLp.idCLM ℝ (Fin M) r₁ 2) '' Metric.closedBall 0 1) n ≤
        1 * Metric.kolmogorovWidth ℝ
          ((PiLp.idCLM ℝ (Fin M) r₁ r₂) '' Metric.closedBall 0 1) n := by
      rw [himg]
      refine (Metric.kolmogorovWidth_image_clm_le (PiLp.idCLM ℝ (Fin M) r₂ 2) hbdd n).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (Metric.kolmogorovWidth_nonneg ℝ _ n)
      rw [PiLp.norm_idCLM_of_le h2r.le]
    linarith

private def posPattern {M : ℕ} (v : Fin M → ℝ) : Fin M → Bool :=
  fun j ↦ decide (0 < v j)

private noncomputable def posPatternFinset (M : ℕ)
    (W : Submodule ℝ (Fin M → ℝ)) : Finset (Fin M → Bool) := by
  classical exact Finset.univ.filter fun σ ↦ ∃ v ∈ W, posPattern v = σ

private lemma mem_posPatternFinset {M : ℕ} {W : Submodule ℝ (Fin M → ℝ)}
    {σ : Fin M → Bool} :
    σ ∈ posPatternFinset M W ↔ ∃ v ∈ W, posPattern v = σ := by
  classical simp [posPatternFinset]

private lemma card_posPatternFinset_le :
    ∀ (M d : ℕ) (W : Submodule ℝ (Fin M → ℝ)),
      Module.finrank ℝ W ≤ d →
      (posPatternFinset M W).card ≤ ∑ k ∈ Finset.Iic d, Nat.choose M k
  | 0, d, W, _ => by
    have hle : (posPatternFinset 0 W).card ≤ Fintype.card (Fin 0 → Bool) := by
      rw [← Finset.card_univ]; exact Finset.card_le_univ _
    have hc : Fintype.card (Fin 0 → Bool) = 1 := by simp
    have hsum : 1 ≤ ∑ k ∈ Finset.Iic d, Nat.choose 0 k := by
      have h0 : Nat.choose 0 0 ≤ ∑ k ∈ Finset.Iic d, Nat.choose 0 k :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_Iic.mpr (Nat.zero_le d))
      simpa using h0
    omega
  | M + 1, 0, W, hW => by
    have hW0 : W = ⊥ := Submodule.finrank_eq_zero.mp (Nat.le_zero.mp hW)
    have hsub : posPatternFinset (M + 1) W ⊆ {posPattern (0 : Fin (M + 1) → ℝ)} := by
      intro σ hσ
      rcases mem_posPatternFinset.mp hσ with ⟨v, hv, rfl⟩
      rw [hW0, Submodule.mem_bot] at hv
      simp [hv]
    calc (posPatternFinset (M + 1) W).card
        ≤ ({posPattern (0 : Fin (M + 1) → ℝ)} : Finset _).card := Finset.card_le_card hsub
      _ = 1 := Finset.card_singleton _
      _ = ∑ k ∈ Finset.Iic 0, Nat.choose (M + 1) k := by
          simp [Finset.Iic_eq_Icc]
  | M + 1, d + 1, W, hW => by
    classical
    let π : (Fin (M + 1) → ℝ) →ₗ[ℝ] (Fin M → ℝ) :=
      { toFun := fun v j ↦ v j.castSucc
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    let W' : Submodule ℝ (Fin M → ℝ) := W.map π
    have hW' : Module.finrank ℝ W' ≤ d + 1 := (Submodule.finrank_map_le π W).trans hW
    have ih₁ := card_posPatternFinset_le M (d + 1) W' hW'
    let P := posPatternFinset (M + 1) W
    let Q := posPatternFinset M W'
    by_cases hall0 : ∀ v ∈ W, v (Fin.last M) = 0
    · have hinj : Set.InjOn (fun σ : Fin (M + 1) → Bool ↦ fun j : Fin M ↦ σ j.castSucc) P := by
        intro σ₁ h₁ σ₂ h₂ heq
        rcases mem_posPatternFinset.mp h₁ with ⟨v₁, hv₁, rfl⟩
        rcases mem_posPatternFinset.mp h₂ with ⟨v₂, hv₂, rfl⟩
        ext j
        refine Fin.lastCases ?_ (fun i ↦ congrFun heq i) j
        simp [posPattern, hall0 v₁ hv₁, hall0 v₂ hv₂]
      have himg : Finset.image (fun σ : Fin (M + 1) → Bool ↦ fun j : Fin M ↦ σ j.castSucc) P ⊆
          Q := by
        intro τ hτ
        rcases Finset.mem_image.mp hτ with ⟨σ, hσ, rfl⟩
        rcases mem_posPatternFinset.mp hσ with ⟨v, hv, rfl⟩
        exact mem_posPatternFinset.mpr ⟨π v, Submodule.mem_map_of_mem hv, rfl⟩
      have hcard : P.card ≤ Q.card :=
        (Finset.card_image_of_injOn hinj).symm.trans_le (Finset.card_le_card himg)
      calc P.card ≤ ∑ k ∈ Finset.Iic (d + 1), Nat.choose M k := hcard.trans ih₁
        _ ≤ ∑ k ∈ Finset.Iic (d + 1), Nat.choose (M + 1) k :=
            Finset.sum_le_sum fun k _ ↦ Nat.choose_le_succ M k
    · push Not at hall0
      obtain ⟨v₀, hv₀, hv₀_ne⟩ := hall0
      let evalLast : W →ₗ[ℝ] ℝ :=
        { toFun := fun v ↦ v.1 (Fin.last M)
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      have hsurj : LinearMap.range evalLast = ⊤ := by
        rw [Submodule.eq_top_iff']
        intro r
        refine ⟨(r / v₀ (Fin.last M)) • ⟨v₀, hv₀⟩, ?_⟩
        change (r / v₀ (Fin.last M)) * v₀ (Fin.last M) = r
        exact div_mul_cancel₀ r hv₀_ne
      have hker_fin : Module.finrank ℝ (LinearMap.ker evalLast) ≤ d := by
        have hrk := LinearMap.finrank_range_add_finrank_ker evalLast
        rw [hsurj, finrank_top, Module.finrank_self] at hrk
        omega
      let W₀ : Submodule ℝ (Fin M → ℝ) := (LinearMap.ker evalLast).map (π.comp W.subtype)
      have hW₀ : Module.finrank ℝ W₀ ≤ d :=
        (Submodule.finrank_map_le (π.comp W.subtype) _).trans hker_fin
      have ih₀ := card_posPatternFinset_le M d W₀ hW₀
      let R := posPatternFinset M W₀
      let flipLast (σ : Fin (M + 1) → Bool) : Fin (M + 1) → Bool :=
        Function.update σ (Fin.last M) false
      let enc (σ : Fin (M + 1) → Bool) : (Fin M → Bool) ⊕ (Fin M → Bool) :=
        if σ (Fin.last M) = true ∧ flipLast σ ∈ P then Sum.inr (fun j ↦ σ j.castSucc)
        else Sum.inl (fun j ↦ σ j.castSucc)
      have henc_inj : Set.InjOn enc P := by
        intro σ₁ h₁ σ₂ h₂ heq
        by_cases hc1 : σ₁ (Fin.last M) = true ∧ flipLast σ₁ ∈ P <;>
          by_cases hc2 : σ₂ (Fin.last M) = true ∧ flipLast σ₂ ∈ P
        · simp only [enc, hc1, hc2, and_self, ↓reduceIte, Sum.inr.injEq] at heq
          refine funext (Fin.lastCases ?_ (fun i ↦ congrFun heq i))
          rw [hc1.1, hc2.1]
        · simp only [enc, hc1, hc2, and_self, ↓reduceIte, reduceCtorEq] at heq
        · simp only [enc, hc1, hc2, and_self, ↓reduceIte, reduceCtorEq] at heq
        · simp only [enc, hc1, hc2, ↓reduceIte, Sum.inl.injEq] at heq
          by_cases hs1 : σ₁ (Fin.last M) = σ₂ (Fin.last M)
          · exact funext (Fin.lastCases hs1 (fun i ↦ congrFun heq i))
          · exfalso
            cases hb1 : σ₁ (Fin.last M) <;> cases hb2 : σ₂ (Fin.last M)
            · exact hs1 (hb1.trans hb2.symm)
            · have hupd : flipLast σ₂ = σ₁ := by
                ext j
                refine Fin.lastCases ?_ (fun i ↦ ?_) j
                · simp [flipLast, hb1]
                · simp [flipLast, congrFun heq i]
              exact hc2 ⟨hb2, hupd ▸ h₁⟩
            · have hupd : flipLast σ₁ = σ₂ := by
                ext j
                refine Fin.lastCases ?_ (fun i ↦ ?_) j
                · simp [flipLast, hb2]
                · simp [flipLast, congrFun heq i]
              exact hc1 ⟨hb1, hupd ▸ h₂⟩
            · exact hs1 (hb1.trans hb2.symm)
      have henc_mem : ∀ σ ∈ P, enc σ ∈ Q.disjSum R := by
        intro σ hσ
        rcases mem_posPatternFinset.mp hσ with ⟨v₁, hv₁, rfl⟩
        dsimp only [enc]
        split_ifs with hc
        · refine Finset.mem_disjSum.mpr (Or.inr ⟨_, mem_posPatternFinset.mpr ?_, rfl⟩)
          rcases mem_posPatternFinset.mp hc.2 with ⟨v₂, hv₂, hv₂_eq⟩
          have hv₁_pos : 0 < v₁ (Fin.last M) := by
            simpa [posPattern] using hc.1
          have hv₂_nonpos : v₂ (Fin.last M) ≤ 0 := by
            have hfl : posPattern v₂ (Fin.last M) = false := by
              rw [hv₂_eq]; simp [flipLast]
            simpa [posPattern] using hfl
          have hsub_eq : ∀ j : Fin M, posPattern v₂ j.castSucc = posPattern v₁ j.castSucc := by
            intro j
            have := congrFun hv₂_eq j.castSucc
            simpa [flipLast, Function.update_of_ne (Fin.castSucc_lt_last j).ne] using this
          rcases hv₂_nonpos.eq_or_lt with hv₂0 | hv₂_neg
          · refine ⟨π v₂, Submodule.mem_map.mpr ⟨⟨v₂, hv₂⟩, hv₂0, rfl⟩, ?_⟩
            ext j; exact hsub_eq j
          · let a : ℝ := -v₂ (Fin.last M)
            let b : ℝ := v₁ (Fin.last M)
            have ha : 0 < a := neg_pos.mpr hv₂_neg
            have hb : 0 < b := hv₁_pos
            let w : Fin (M + 1) → ℝ := a • v₁ + b • v₂
            have hwW : w ∈ W := W.add_mem (W.smul_mem a hv₁) (W.smul_mem b hv₂)
            have hw_last : w (Fin.last M) = 0 := by
              dsimp only [w, a, b, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
            refine ⟨π w, Submodule.mem_map.mpr ⟨⟨w, hwW⟩, hw_last, rfl⟩, ?_⟩
            ext j
            dsimp only [posPattern, π, LinearMap.coe_mk, AddHom.coe_mk, w, Pi.add_apply,
              Pi.smul_apply, smul_eq_mul]
            have heqj := hsub_eq j
            simp only [posPattern] at heqj
            by_cases hpos : 0 < v₁ j.castSucc
            · have hpos₂ : 0 < v₂ j.castSucc := by
                have : decide (0 < v₂ j.castSucc) = true := by simpa [hpos] using heqj
                simpa using this
              simp [hpos, add_pos (mul_pos ha hpos) (mul_pos hb hpos₂)]
            · have hle₁ : v₁ j.castSucc ≤ 0 := not_lt.mp hpos
              have hle₂ : v₂ j.castSucc ≤ 0 := by
                have : decide (0 < v₂ j.castSucc) = false := by simpa [hpos] using heqj
                simpa using this
              have hsum_le : a * v₁ j.castSucc + b * v₂ j.castSucc ≤ 0 :=
                add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha.le hle₁)
                  (mul_nonpos_of_nonneg_of_nonpos hb.le hle₂)
              simp [hpos, not_lt.mpr hsum_le]
        · exact Finset.mem_disjSum.mpr
            (Or.inl ⟨_, mem_posPatternFinset.mpr ⟨π v₁, Submodule.mem_map_of_mem hv₁, rfl⟩, rfl⟩)
      have hcard_le : P.card ≤ Q.card + R.card := by
        calc P.card ≤ (Q.disjSum R).card := Finset.card_le_card_of_injOn enc henc_mem henc_inj
          _ = Q.card + R.card := Finset.card_disjSum Q R
      have hIic_split (N : ℕ) :
          ∑ k ∈ Finset.Iic (d + 1), Nat.choose N k =
            Nat.choose N 0 + ∑ k ∈ Finset.Icc 1 (d + 1), Nat.choose N k := by
        have hins : Finset.Iic (d + 1) = insert 0 (Finset.Icc 1 (d + 1)) := by
          ext k; simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_Icc]; omega
        rw [hins, Finset.sum_insert (by simp)]
      have hIcc_shift :
          ∑ k ∈ Finset.Iic d, Nat.choose M k =
            ∑ k ∈ Finset.Icc 1 (d + 1), Nat.choose M (k - 1) := by
        have himg : Finset.Icc 1 (d + 1) = (Finset.Iic d).image (· + 1) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_Iic]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨k - 1, by omega, by omega⟩, by rintro ⟨m, hm, rfl⟩; omega⟩
        rw [himg, Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
        refine Finset.sum_congr rfl fun k _ ↦ by simp
      have hsum_eq :
          (∑ k ∈ Finset.Iic (d + 1), Nat.choose M k) +
              (∑ k ∈ Finset.Iic d, Nat.choose M k) =
            ∑ k ∈ Finset.Iic (d + 1), Nat.choose (M + 1) k := by
        rw [hIic_split M, hIic_split (M + 1), hIcc_shift, Nat.choose_zero_right,
          Nat.choose_zero_right, add_assoc, ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rcases k with _ | k'
        · simp at hk
        · simp only [Nat.add_sub_cancel, Nat.choose_succ_succ, add_comm]
      calc P.card ≤ Q.card + R.card := hcard_le
        _ ≤ (∑ k ∈ Finset.Iic (d + 1), Nat.choose M k) +
              (∑ k ∈ Finset.Iic d, Nat.choose M k) := add_le_add ih₁ ih₀
        _ = ∑ k ∈ Finset.Iic (d + 1), Nat.choose (M + 1) k := hsum_eq

private lemma card_hammingBall_le {M d : ℕ} (σ : Fin M → Bool) :
    (Finset.univ.filter fun ε : Fin M → Bool ↦ hammingDist ε σ ≤ d).card ≤
      ∑ k ∈ Finset.Iic d, Nat.choose M k := by
  let enc (ε : Fin M → Bool) : Finset (Fin M) := Finset.univ.filter fun j ↦ ε j ≠ σ j
  have hinj : Function.Injective enc := by
    intro ε₁ ε₂ heq
    ext j
    have hj : (j ∈ enc ε₁) ↔ (j ∈ enc ε₂) := by rw [heq]
    simp only [enc, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    cases h1 : ε₁ j <;> cases h2 : ε₂ j <;> cases hσ : σ j <;> simp_all
  let B : Finset (Finset (Fin M)) :=
    (Finset.Iic d).biUnion fun k ↦ Finset.powersetCard k Finset.univ
  have hmem : ∀ ε ∈ Finset.univ.filter (fun ε : Fin M → Bool ↦ hammingDist ε σ ≤ d),
      enc ε ∈ B := by
    intro ε hε
    rw [Finset.mem_filter] at hε
    refine Finset.mem_biUnion.mpr ⟨(enc ε).card, Finset.mem_Iic.mpr ?_,
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩⟩
    simpa [enc, hammingDist] using hε.2
  have hcard : (Finset.univ.filter fun ε : Fin M → Bool ↦ hammingDist ε σ ≤ d).card ≤ B.card :=
    Finset.card_le_card_of_injOn enc hmem (fun _ _ _ _ h ↦ hinj h)
  refine hcard.trans (Finset.card_biUnion_le.trans ?_)
  exact Finset.sum_le_sum fun k _ ↦ by simp

/-- Deterministic Schläfli sign-pattern lower bound: for `1 ≤ n` and `M = 16 * n`,
`(n : ℝ) ≤ Metric.kolmogorovWidth ℝ ((PiLp.idCLM ℝ (Fin M) ⊤ 1) '' Metric.closedBall 0 1) n`. -/
theorem le_kolmogorovWidth_piLp_idCLM_infty_one {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ≤
      Metric.kolmogorovWidth ℝ
        ((PiLp.idCLM ℝ (Fin (16 * n)) ⊤ 1) '' Metric.closedBall 0 1) n := by
  classical
  let M : ℕ := 16 * n
  have hbdd : Bornology.IsBounded
      ((PiLp.idCLM ℝ (Fin M) ⊤ 1) '' Metric.closedBall 0 1) :=
    (PiLp.idCLM ℝ (Fin M) ⊤ 1).lipschitzWith.isBounded_image Metric.isBounded_closedBall
  rw [Metric.le_kolmogorovWidth_iff hbdd]
  intro V hV_rank
  let W₀ : Submodule ℝ (Fin M → ℝ) :=
    V.map (WithLp.linearEquiv 1 ℝ (Fin M → ℝ)).toLinearMap
  have hfinW₀ : Module.finrank ℝ W₀ ≤ n := by
    have hV_fin : Module.Finite ℝ V :=
      Module.rank_lt_aleph0_iff.mp (hV_rank.trans_lt Cardinal.natCast_lt_aleph0)
    have hfr_V : (Module.finrank ℝ V : Cardinal) ≤ n := by
      rwa [Module.finrank_eq_rank]
    have hW₀_le : Module.finrank ℝ W₀ ≤ Module.finrank ℝ V := Submodule.finrank_map_le _ _
    exact hW₀_le.trans (by exact_mod_cast hfr_V)
  let P := posPatternFinset M W₀
  have hP_card : P.card ≤ ∑ k ∈ Finset.Iic n, Nat.choose M k :=
    card_posPatternFinset_le M n W₀ hfinW₀
  have hsum_le : (∑ k ∈ Finset.Iic n, (Nat.choose M k : ℝ)) ≤ (16 * Real.exp 1) ^ n := by
    have h1 := Finset.sum_Iic_choose_le hn (by dsimp [M]; omega : n ≤ M)
    have hM_div : Real.exp 1 * (M : ℝ) / (n : ℝ) = 16 * Real.exp 1 := by
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      dsimp [M]; push_cast; field_simp [hn_ne]
    rwa [hM_div] at h1
  let U := P.biUnion fun σ ↦ Finset.univ.filter fun ε : Fin M → Bool ↦ hammingDist ε σ ≤ n
  have hU_lt : (U.card : ℝ) < (Fintype.card (Fin M → Bool) : ℝ) := by
    have hU_nat : U.card ≤ P.card * ∑ k ∈ Finset.Iic n, Nat.choose M k := by
      refine Finset.card_biUnion_le.trans ?_
      calc ∑ σ ∈ P, (Finset.univ.filter fun ε : Fin M → Bool ↦ hammingDist ε σ ≤ n).card
          ≤ ∑ _σ ∈ P, ∑ k ∈ Finset.Iic n, Nat.choose M k :=
            Finset.sum_le_sum fun σ _ ↦ card_hammingBall_le σ
        _ = P.card * ∑ k ∈ Finset.Iic n, Nat.choose M k := by simp
    have hU_real : (U.card : ℝ) ≤ (16 * Real.exp 1) ^ (2 * n) := by
      let S : ℝ := ∑ k ∈ Finset.Iic n, (Nat.choose M k : ℝ)
      have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
      have hU' : (U.card : ℝ) ≤ (P.card : ℝ) * S := by
        dsimp only [S]
        exact_mod_cast hU_nat
      have hP' : (P.card : ℝ) ≤ S := by
        dsimp only [S]
        exact_mod_cast hP_card
      calc (U.card : ℝ) ≤ S * S := hU'.trans (mul_le_mul_of_nonneg_right hP' hS_nn)
        _ ≤ (16 * Real.exp 1) ^ n * (16 * Real.exp 1) ^ n := mul_le_mul hsum_le hsum_le hS_nn
            (by positivity)
        _ = (16 * Real.exp 1) ^ (2 * n) := by rw [← pow_add, two_mul]
    have hexp_lt3 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    have hlt_pow : (16 * Real.exp 1) ^ (2 * n) < (2 : ℝ) ^ (16 * n) := by
      have hbase : (16 * Real.exp 1) ^ 2 < (2 : ℝ) ^ 16 := by nlinarith [Real.exp_pos 1]
      rw [pow_mul, show (2 : ℝ) ^ (16 * n) = ((2 : ℝ) ^ 16) ^ n by rw [← pow_mul]]
      exact pow_lt_pow_left₀ hbase (by positivity) (Nat.ne_of_gt hn)
    have hcard_bool : (Fintype.card (Fin M → Bool) : ℝ) = (2 : ℝ) ^ (16 * n) := by
      simp [M]
    exact hU_real.trans_lt (hlt_pow.trans_eq hcard_bool.symm)
  have hU_card_lt : U.card < (Finset.univ : Finset (Fin M → Bool)).card := by
    have hlt : (U.card : ℝ) < ((Finset.univ : Finset (Fin M → Bool)).card : ℝ) := by
      simpa using hU_lt
    exact_mod_cast hlt
  obtain ⟨ε, -, hε_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hU_card_lt
  let x : PiLp ⊤ (fun _ : Fin M ↦ ℝ) := WithLp.toLp ⊤ fun j ↦ if ε j then (1 : ℝ) else (-1 : ℝ)
  have hx_mem : x ∈ Metric.closedBall (0 : PiLp ⊤ (fun _ : Fin M ↦ ℝ)) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hM_pos : 0 < M := by dsimp [M]; omega
    let _ : Nonempty (Fin M) := ⟨⟨0, hM_pos⟩⟩
    refine (PiLp.norm_eq_ciSup _).trans_le (ciSup_le fun j ↦ ?_)
    by_cases hj : ε j <;> simp [x, hj]
  let y : PiLp 1 (fun _ : Fin M ↦ ℝ) := PiLp.idCLM ℝ (Fin M) ⊤ 1 x
  have hy_mem : y ∈ (PiLp.idCLM ℝ (Fin M) ⊤ 1) '' Metric.closedBall 0 1 := ⟨x, hx_mem, rfl⟩
  have hy_dist : (n : ℝ) ≤ Metric.infDist y (V : Set _) := by
    rw [Metric.le_infDist ⟨0, V.zero_mem⟩]
    intro v hv
    have hvW : v.ofLp ∈ W₀ := Submodule.mem_map.mpr ⟨v, hv, rfl⟩
    let σ : Fin M → Bool := posPattern v.ofLp
    have hσP : σ ∈ P := mem_posPatternFinset.mpr ⟨v.ofLp, hvW, rfl⟩
    have hdist_gt : n < hammingDist ε σ := by
      by_contra hle; push Not at hle
      exact hε_not (Finset.mem_biUnion.mpr ⟨σ, hσP,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩⟩)
    rw [dist_eq_norm, PiLp.norm_eq_of_L1]
    let diff := Finset.univ.filter fun j : Fin M ↦ ε j ≠ σ j
    have hdiff_ge : (n : ℝ) ≤ (diff.card : ℝ) := by
      have : n < diff.card := by simpa [diff, hammingDist] using hdist_gt
      exact_mod_cast this.le
    refine hdiff_ge.trans ?_
    have hterm : ∀ j ∈ diff, (1 : ℝ) ≤ ‖(y - v) j‖ := fun j hj ↦ by
      have hj_ne := (Finset.mem_filter.mp hj).2
      have hyj : y j = if ε j then (1 : ℝ) else (-1 : ℝ) := by
        simp [y, x, PiLp.idCLM_apply]
      rw [PiLp.sub_apply, hyj, Real.norm_eq_abs]
      cases hεj : ε j
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hpos : 0 < v.ofLp j := by
          have : σ j = true := by
            cases hσj : σ j
            · exact absurd (hεj.trans hσj.symm) hj_ne
            · rfl
          simpa [σ, posPattern] using this
        rw [abs_of_nonpos (by linarith)]; linarith
      · simp only [↓reduceIte]
        have hle0 : v.ofLp j ≤ 0 := by
          have : σ j = false := by
            cases hσj : σ j
            · rfl
            · exact absurd (hεj.trans hσj.symm) hj_ne
          simpa [σ, posPattern] using this
        rw [abs_of_nonneg (by linarith)]; linarith
    calc (diff.card : ℝ) = ∑ _j ∈ diff, (1 : ℝ) := by simp
      _ ≤ ∑ j ∈ diff, ‖(y - v) j‖ := Finset.sum_le_sum hterm
      _ ≤ ∑ j : Fin M, ‖(y - v) j‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ norm_nonneg _
  have hbdd_dist : BddAbove ((fun z ↦ Metric.infDist z (V : Set _)) ''
      ((PiLp.idCLM ℝ (Fin M) ⊤ 1) '' Metric.closedBall 0 1)) := by
    obtain ⟨C, hC⟩ := hbdd.subset_closedBall 0
    refine ⟨C, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact (Metric.infDist_le_dist_of_mem V.zero_mem).trans
      (by simpa [Metric.mem_closedBall] using hC hz)
  exact hy_dist.trans (le_csSup hbdd_dist ⟨y, hy_mem, rfl⟩)

end FiniteDimLowerBounds

end Papers.arxiv_2402_05475
