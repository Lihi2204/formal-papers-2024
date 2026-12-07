module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clotilde Djuikem, Julien Arino,
   "Transmission of multiple pathogens across species", arXiv:2405.20264 (v2),
   https://arxiv.org/abs/2405.20264, DOI: https://doi.org/10.1007/s11538-025-01469-3.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_20264.BranchingExtinction
public import Papers.arxiv_2405_20264.NGMAnalysis
public import PaperLib.LinearAlgebra.Matrix.PerronReducible
public import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

import PaperLib.LinearAlgebra.Matrix.SmallGain
import Mathlib.Tactic.Positivity

/-!
# Repaired Theorem 3 and MBPA Threshold Analysis (`arXiv:2405.20264v2`, Section 2.5 & Appendix C)

This module formalizes the multitype branching process approximation (MBPA) fixed-point and
threshold theory (`main.tex:451-508, 1629-1682`) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. `bpaPGF_fixedPt_pos` and `bpaPGF_fixedPt_iff_tildeY`: positivity and latent survival-deficit
   characterization of `bpaPGF p` fixed points.
2. `bpaPGF_fixedPt_eq_one_of_R0v_le_one`, `bpaPGF_fixedPt_eq_one_of_R0_le_one`, and
   `bpa_extinction_eq_one_of_R0_le_one`: subcritical/critical extinction (`R0 ≤ 1`).
3. `bpa_extinctionFixedPt_lt_one_of_one_lt_R0v`, `bpa_extinction_lt_one_of_one_lt_R0`, and
   `bpa_extinction_prob_lt_one_of_pos_init`: supercritical outbreak threshold (`1 < R0`).
4. `bpa_unique_fixedPt_of_forall_supercritical_isIrreducible`: uniqueness of the fixed point in
   `[0, 1)^{2PV}` when every pathogen block is supercritical and irreducible.
-/

noncomputable section

namespace Papers.arxiv_2405_20264

open PaperLib
open scoped Matrix

public section

/-! ### 1. Fixed-Point Analysis and Repaired Theorem 3 (`th:exists-q-multi-pv`) -/

section FixedPointAnalysis

/-- Every fixed point of `bpaPGF p` in `[0, 1]^{2PV}` has strictly positive coordinates. -/
theorem bpaPGF_fixedPt_pos {σ ν : Type*} [Fintype σ] [Fintype ν]
    [DecidableEq σ] [DecidableEq ν] (p : ModelParams σ ν) {u : InfIdx σ ν → ℝ}
    (hu : u ∈ Set.Icc (0 : InfIdx σ ν → ℝ) 1) (hfix : bpaPGF p u = u) (idx : InfIdx σ ν) :
    0 < u idx := by
  have hinr (q : σ) (v : ν) : 0 < u (Sum.inr (q, v)) := by
    have h := congrFun hfix (Sum.inr (q, v))
    rw [bpaPGF_apply_inr] at h
    rw [← h]
    have hsum : 0 ≤ ∑ r : σ, p.β r q v * S0 p r * u (Sum.inl (r, v)) :=
      Finset.sum_nonneg fun r _ ↦
        mul_nonneg (mul_nonneg (p.hβ r q v) (S0_pos p r).le) (hu.1 (Sum.inl (r, v)))
    have hnum : 0 < (∑ r : σ, p.β r q v * S0 p r * u (Sum.inl (r, v))) * u (Sum.inr (q, v)) +
        (p.γ q v + p.d q) :=
      add_pos_of_nonneg_of_pos (mul_nonneg hsum (hu.1 (Sum.inr (q, v))))
        (add_pos (p.hγ q v) (p.hd q))
    exact div_pos hnum (trueLambda_pos p q v)
  rcases idx with ⟨q, v⟩ | ⟨q, v⟩
  · have h := congrFun hfix (Sum.inl (q, v))
    rw [bpaPGF_apply_inl] at h
    rw [← h]
    exact div_pos
      (add_pos_of_nonneg_of_pos (mul_nonneg (p.hε q v).le (hinr q v).le) (p.hd q))
      (add_pos (p.hε q v) (p.hd q))
  · exact hinr q v

private lemma bvMatrix_transpose_mulVec_one_sub {σ ν : Type*} [Fintype σ]
    (p : ModelParams σ ν) (u : InfIdx σ ν → ℝ) (v : ν) (q : σ) :
    ((BvMatrix p v)ᵀ *ᵥ (fun r ↦ 1 - u (Sum.inl (r, v)))) q =
      (p.ε q v / ((p.ε q v + p.d q) * (p.γ q v + p.d q))) *
        ∑ r : σ, p.β r q v * S0 p r * (1 - u (Sum.inl (r, v))) := by
  have hεd : p.ε q v + p.d q ≠ 0 := (add_pos (p.hε q v) (p.hd q)).ne'
  have hγd : p.γ q v + p.d q ≠ 0 := (add_pos (p.hγ q v) (p.hd q)).ne'
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, BvMatrix_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  field_simp [hεd, hγd]

private lemma sum_beta_S0_one_sub {σ ν : Type*} [Fintype σ] (p : ModelParams σ ν)
    (u : InfIdx σ ν → ℝ) (q : σ) (v : ν) :
    u (Sum.inr (q, v)) * ∑ r : σ, p.β r q v * S0 p r * (1 - u (Sum.inl (r, v))) =
      u (Sum.inr (q, v)) * (∑ r : σ, p.β r q v * S0 p r) -
        (∑ r : σ, p.β r q v * S0 p r * u (Sum.inl (r, v))) * u (Sum.inr (q, v)) := by
  simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
  rw [mul_sub]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  exact congrArg₂ (· - ·)
    (Finset.sum_congr rfl fun r _ ↦ by ring)
    (Finset.sum_congr rfl fun r _ ↦ by ring)

/-- Algebraic characterization of fixed points of `bpaPGF p` in terms of the latent
survival deficit `tildeY v q := 1 - u (Sum.inl (q, v))` and the transpose `(BvMatrix p v)ᵀ`. -/
theorem bpaPGF_fixedPt_iff_tildeY {σ ν : Type*} [Fintype σ] [Fintype ν]
    [DecidableEq σ] [DecidableEq ν] (p : ModelParams σ ν) (u : InfIdx σ ν → ℝ) :
    bpaPGF p u = u ↔
      (∀ q v, u (Sum.inl (q, v)) =
        (p.ε q v * u (Sum.inr (q, v)) + p.d q) / (p.ε q v + p.d q)) ∧
      let tildeY : ν → σ → ℝ := fun v q ↦ 1 - u (Sum.inl (q, v))
      ∀ v q, tildeY v q = u (Sum.inr (q, v)) * ((BvMatrix p v)ᵀ *ᵥ tildeY v) q := by
  dsimp only
  have hLHS (hinl : ∀ q v, u (Sum.inl (q, v)) =
      (p.ε q v * u (Sum.inr (q, v)) + p.d q) / (p.ε q v + p.d q)) (q : σ) (v : ν) :
      1 - u (Sum.inl (q, v)) = (p.ε q v / (p.ε q v + p.d q)) * (1 - u (Sum.inr (q, v))) := by
    have hεd : p.ε q v + p.d q ≠ 0 := (add_pos (p.hε q v) (p.hd q)).ne'
    rw [hinl q v]; field_simp [hεd]; ring
  constructor
  · intro hfix
    have hinl (q : σ) (v : ν) :
        u (Sum.inl (q, v)) = (p.ε q v * u (Sum.inr (q, v)) + p.d q) / (p.ε q v + p.d q) :=
      (congrFun hfix (Sum.inl (q, v))).symm.trans (bpaPGF_apply_inl p u q v)
    refine ⟨hinl, fun v q ↦ ?_⟩
    have hinr := congrFun hfix (Sum.inr (q, v))
    rw [bpaPGF_apply_inr] at hinr
    have hmul : ((∑ r : σ, p.β r q v * S0 p r * u (Sum.inl (r, v))) * u (Sum.inr (q, v)) +
        (p.γ q v + p.d q)) = u (Sum.inr (q, v)) * trueLambda p q v :=
      (div_eq_iff (trueLambda_pos p q v).ne').mp hinr
    rw [trueLambda_apply] at hmul
    have hbal : (p.γ q v + p.d q) * (1 - u (Sum.inr (q, v))) =
        u (Sum.inr (q, v)) * ∑ r : σ, p.β r q v * S0 p r * (1 - u (Sum.inl (r, v))) := by
      linarith [hmul, sum_beta_S0_one_sub p u q v]
    have hεd : p.ε q v + p.d q ≠ 0 := (add_pos (p.hε q v) (p.hd q)).ne'
    have hγd : p.γ q v + p.d q ≠ 0 := (add_pos (p.hγ q v) (p.hd q)).ne'
    rw [hLHS hinl q v, bvMatrix_transpose_mulVec_one_sub]
    calc
      p.ε q v / (p.ε q v + p.d q) * (1 - u (Sum.inr (q, v)))
          = (p.ε q v / ((p.ε q v + p.d q) * (p.γ q v + p.d q))) *
              ((p.γ q v + p.d q) * (1 - u (Sum.inr (q, v)))) := by field_simp [hεd, hγd]
      _ = _ := by rw [hbal]; ring
  · rintro ⟨hinl, htilde⟩
    funext idx
    rcases idx with ⟨q, v⟩ | ⟨q, v⟩
    · rw [bpaPGF_apply_inl, hinl q v]
    · have hε : p.ε q v ≠ 0 := (p.hε q v).ne'
      have hεd : p.ε q v + p.d q ≠ 0 := (add_pos (p.hε q v) (p.hd q)).ne'
      have hγd : p.γ q v + p.d q ≠ 0 := (add_pos (p.hγ q v) (p.hd q)).ne'
      have hlam : trueLambda p q v ≠ 0 := (trueLambda_pos p q v).ne'
      have hq := htilde v q
      rw [hLHS hinl q v, bvMatrix_transpose_mulVec_one_sub] at hq
      have hscale : (p.ε q v / (p.ε q v + p.d q)) * (1 - u (Sum.inr (q, v))) =
          (p.ε q v / (p.ε q v + p.d q)) *
            (u (Sum.inr (q, v)) *
              (∑ r : σ, p.β r q v * S0 p r * (1 - u (Sum.inl (r, v)))) / (p.γ q v + p.d q)) := by
        rw [hq]; field_simp [hεd, hγd]
      have hdiv := mul_left_cancel₀ (div_ne_zero hε hεd) hscale
      have hbal : (p.γ q v + p.d q) * (1 - u (Sum.inr (q, v))) =
          u (Sum.inr (q, v)) * ∑ r : σ, p.β r q v * S0 p r * (1 - u (Sum.inl (r, v))) :=
        (mul_comm _ _).trans ((eq_div_iff hγd).mp hdiv)
      rw [bpaPGF_apply_inr, div_eq_iff hlam, trueLambda_apply]
      linarith [hbal, sum_beta_S0_one_sub p u q v]

private lemma inl_eq_one_iff_inr_eq_one {σ ν : Type*} (p : ModelParams σ ν)
    {u : InfIdx σ ν → ℝ}
    (hinl : ∀ q v, u (Sum.inl (q, v)) =
      (p.ε q v * u (Sum.inr (q, v)) + p.d q) / (p.ε q v + p.d q))
    (q : σ) (v : ν) :
    u (Sum.inl (q, v)) = 1 ↔ u (Sum.inr (q, v)) = 1 := by
  have hεd : p.ε q v + p.d q ≠ 0 := (add_pos (p.hε q v) (p.hd q)).ne'
  rw [hinl q v, div_eq_one_iff_eq hεd]
  constructor <;> intro h <;> nlinarith [p.hε q v]

/-- Subcritical/critical pathogen theorem: if `R_0^v ≤ 1`, any fixed point of `bpaPGF p` in
`[0, 1]^{2PV}` equals `1` on every compartment of pathogen `v`. -/
theorem bpaPGF_fixedPt_eq_one_of_R0v_le_one {σ ν : Type*} [Fintype σ] [Fintype ν]
    [DecidableEq σ] [DecidableEq ν] (p : ModelParams σ ν) (v : ν) (hv : R0v p v ≤ 1)
    {u : InfIdx σ ν → ℝ} (hu : u ∈ Set.Icc (0 : InfIdx σ ν → ℝ) 1)
    (hfix : bpaPGF p u = u) (q : σ) :
    u (Sum.inl (q, v)) = 1 ∧ u (Sum.inr (q, v)) = 1 := by
  classical
  obtain ⟨hinl, htilde⟩ := (bpaPGF_fixedPt_iff_tildeY p u).mp hfix
  have heqv (r : σ) : u (Sum.inl (r, v)) = 1 ↔ u (Sum.inr (r, v)) = 1 :=
    inl_eq_one_iff_inr_eq_one p hinl r v
  by_contra hnot
  have hnot_inl : ∃ q₀ : σ, u (Sum.inl (q₀, v)) ≠ 1 := by
    by_contra hall; push Not at hall; exact hnot ⟨hall q, (heqv q).mp (hall q)⟩
  rcases hnot_inl with ⟨q₀, hq₀⟩
  let y : σ → ℝ := fun r ↦ 1 - u (Sum.inl (r, v))
  have hy_nn (r : σ) : 0 ≤ y r := sub_nonneg.mpr (hu.2 (Sum.inl (r, v)))
  have hy_q₀ : 0 < y q₀ := lt_of_le_of_ne (hy_nn q₀) (sub_ne_zero.mpr (Ne.symm hq₀)).symm
  let J : Set σ := {r : σ | 0 < y r}
  have : Nonempty J := ⟨⟨q₀, hy_q₀⟩⟩
  let M : Matrix σ σ ℝ := (BvMatrix p v)ᵀ
  let MJ : Matrix J J ℝ := Matrix.submatrixClass M J
  let yJ : J → ℝ := fun r ↦ y r.1
  have hyJ_pos (r : J) : 0 < yJ r := r.2
  have hyJ_nn : 0 ≤ yJ := fun r ↦ (hyJ_pos r).le
  have hyJ_ne : yJ ≠ 0 := fun h0 ↦ (hyJ_pos ⟨q₀, hy_q₀⟩).ne' (congrFun h0 ⟨q₀, hy_q₀⟩)
  have hmul_eq (r : J) : (MJ *ᵥ yJ) r = (M *ᵥ y) r.1 := by
    simp only [Matrix.mulVec, dotProduct, MJ, Matrix.submatrixClass_apply, yJ]
    rw [← Fintype.sum_subtype_add_sum_subtype (p := (· ∈ J))]
    have hzero : (∑ x : {x : σ // x ∉ J}, M r.1 x.1 * y x.1) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by
        simp [le_antisymm (not_lt.mp x.2) (hy_nn x.1)]
    rw [hzero, add_zero]
  have hlt_J (r : J) : yJ r < (MJ *ᵥ yJ) r := by
    have hr_pos := bpaPGF_fixedPt_pos p hu hfix (Sum.inr (r.1, v))
    have hr_lt : u (Sum.inr (r.1, v)) < 1 :=
      lt_of_le_of_ne (hu.2 (Sum.inr (r.1, v)))
        ((heqv r.1).not.mp fun h1 ↦ (hyJ_pos r).ne' (by simp [yJ, y, h1]))
    have hstep : yJ r = u (Sum.inr (r.1, v)) * (MJ *ᵥ yJ) r := by
      rw [hmul_eq r]; exact htilde v r.1
    have hMJ_pos : 0 < (MJ *ᵥ yJ) r := by
      by_contra hle; push Not at hle
      have := mul_nonpos_of_nonneg_of_nonpos hr_pos.le hle
      linarith [hyJ_pos r, hstep]
    calc
      yJ r = u (Sum.inr (r.1, v)) * (MJ *ᵥ yJ) r := hstep
      _ < 1 * (MJ *ᵥ yJ) r := mul_lt_mul_of_pos_right hr_lt hMJ_pos
      _ = (MJ *ᵥ yJ) r := one_mul _
  let t : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun r : J ↦ (MJ *ᵥ yJ) r / yJ r)
  have ht_gt : 1 < t :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun r _ ↦ (one_lt_div (hyJ_pos r)).mpr (hlt_J r)
  have ht_mul : t • yJ ≤ MJ *ᵥ yJ := fun r ↦ by
    rw [Pi.smul_apply, smul_eq_mul, ← le_div_iff₀ (hyJ_pos r)]
    exact Finset.inf'_le _ (Finset.mem_univ r)
  have hM_nn : ∀ a b : σ, 0 ≤ M a b := fun a b ↦ BvMatrix_nonneg p v b a
  have hMJ_nn : ∀ a b : J, 0 ≤ MJ a b := fun a b ↦ hM_nn a.1 b.1
  have hspec := Matrix.ofReal_le_spectralRadius_of_smul_le_mulVec hMJ_nn hyJ_nn hyJ_ne ht_mul
  rw [← Matrix.spectralRadius_map_ofReal_eq_ofReal_perronRoot] at hspec
  have ht_le := (ENNReal.ofReal_le_ofReal_iff (Matrix.perronRoot_nonneg MJ)).mp hspec
  have hsub := Matrix.perronRoot_submatrixClass_le hM_nn J
  have htr : M.perronRoot = R0v p v := by rw [Matrix.perronRoot_transpose, ← R0v_def]
  linarith [ht_gt, ht_le, hsub, htr, hv]

/-- When `R0 p ≤ 1` (`[Nonempty σ] [Nonempty ν]`), the sole fixed point of `bpaPGF p` in
`[0, 1]^{2PV}` is `1`. -/
theorem bpaPGF_fixedPt_eq_one_of_R0_le_one {σ ν : Type*} [Fintype σ] [Fintype ν]
    [DecidableEq σ] [DecidableEq ν] [Nonempty σ] [Nonempty ν]
    (p : ModelParams σ ν) (hR0 : R0 p ≤ 1) {u : InfIdx σ ν → ℝ}
    (hu : u ∈ Set.Icc (0 : InfIdx σ ν → ℝ) 1) (hfix : bpaPGF p u = u) :
    u = 1 := by
  rw [R0_eq_sup_R0v] at hR0
  funext idx
  have hv (v : ν) : R0v p v ≤ 1 :=
    (Finset.le_sup' (f := R0v p) (Finset.mem_univ v)).trans hR0
  rcases idx with ⟨q, v⟩ | ⟨q, v⟩
  · exact (bpaPGF_fixedPt_eq_one_of_R0v_le_one p v (hv v) hu hfix q).1
  · exact (bpaPGF_fixedPt_eq_one_of_R0v_le_one p v (hv v) hu hfix q).2

/-- Subcritical/critical regime of Repaired Theorem 3 (`th:exists-q-multi-pv`, `main.tex:485`):
if `R0 p ≤ 1`, then the minimal extinction vector equals `1`, `1` is the unique fixed point of
`bpaPGF p` in `[0, 1]^{2PV}`, and extinction occurs with probability `1` for every `α₀`. -/
theorem bpa_extinction_eq_one_of_R0_le_one {σ ν : Type*} [Fintype σ] [Fintype ν]
    [DecidableEq σ] [DecidableEq ν] [Nonempty σ] [Nonempty ν]
    (p : ModelParams σ ν) (hR0 : R0 p ≤ 1) :
    let _ : MeasurableSpace (OffspringEvent σ) := ⊤
    ProbabilityTheory.extinctionFixedPt (bpaOffspringLaw p) = 1 ∧
      (∀ u ∈ Set.Icc (0 : InfIdx σ ν → ℝ) 1, bpaPGF p u = u → u = 1) ∧
      ∀ α₀ : InfIdx σ ν → ℕ,
        (ProbabilityTheory.canonicalSubstMeasure (bpaEventPMF p)).real
          {ω | ∃ t : ℕ, ProbabilityTheory.canonicalSubstProcess bpaOffspring α₀ t ω = 0} =
          1 := by
  intro m
  have huniq : ∀ u ∈ Set.Icc (0 : InfIdx σ ν → ℝ) 1, bpaPGF p u = u → u = 1 :=
    fun u hu hfix ↦ bpaPGF_fixedPt_eq_one_of_R0_le_one p hR0 hu hfix
  have hq : ProbabilityTheory.extinctionFixedPt (bpaOffspringLaw p) = 1 := by
    refine huniq _ (ProbabilityTheory.extinctionFixedPt_mem_Icc _) ?_
    rw [bpaPGF_def]; exact ProbabilityTheory.extinctionFixedPt_fixed _
  refine ⟨hq, huniq, fun α₀ ↦ ?_⟩
  rw [bpa_extinction_prob_eq p α₀, hq]
  refine Finset.prod_eq_one fun pv _ ↦ ?_
  have hεd : p.ε pv.1 pv.2 + p.d pv.1 ≠ 0 := (add_pos (p.hε pv.1 pv.2) (p.hd pv.1)).ne'
  simp [div_self hεd]

/-- On any supercritical pathogen block `1 < R_0^v`, the minimal fixed point `q` of `bpaPGF p`
has at least one species `r` with both `q(L_{rv}) < 1` and `q(I_{rv}) < 1`. -/
theorem bpa_extinctionFixedPt_lt_one_of_one_lt_R0v {σ ν : Type*} [Fintype σ] [Fintype ν]
    [DecidableEq σ] [DecidableEq ν] [Nonempty σ]
    (p : ModelParams σ ν) (v : ν) (hv : 1 < R0v p v) :
    let q := ProbabilityTheory.extinctionFixedPt (bpaOffspringLaw p)
    ∃ r : σ, q (Sum.inl (r, v)) < 1 ∧ q (Sum.inr (r, v)) < 1 := by
  classical
  intro q
  let M : Matrix σ σ ℝ := (BvMatrix p v)ᵀ
  have hM_nn : ∀ a b : σ, 0 ≤ M a b := fun a b ↦ BvMatrix_nonneg p v b a
  obtain ⟨r, hr0, hspec, y, hy0, hyne, hMy⟩ := Matrix.exists_mulVec_eq_smul_of_nonneg hM_nn
  have hr_eq : r = R0v p v := by
    have hto := congrArg ENNReal.toReal hspec
    rw [ENNReal.toReal_ofReal hr0, ← Matrix.perronRoot_def, Matrix.perronRoot_transpose,
      ← R0v_def] at hto
    exact hto.symm
  have hr_gt : 1 < r := hr_eq ▸ hv
  let c : σ → ℝ := fun s ↦ (p.ε s v + p.d s) / p.ε s v
  have hc_gt (s : σ) : 1 < c s := by
    dsimp only [c]; rw [one_lt_div (p.hε s v)]; linarith [p.hd s]
  have hy_pos : ∃ r₀ : σ, 0 < y r₀ := by
    by_contra hall; push Not at hall
    exact hyne (funext fun s ↦ le_antisymm (hall s) (hy0 s))
  rcases hy_pos with ⟨r₀, hr₀⟩
  let Kmax : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun s : σ ↦ c s * y s)
  have hKmax_pos : 0 < Kmax :=
    (mul_pos (zero_lt_one.trans (hc_gt r₀)) hr₀).trans_le
      (Finset.le_sup' (fun s : σ ↦ c s * y s) (Finset.mem_univ r₀))
  let δ : ℝ := (r - 1) / (2 * r * Kmax)
  have hδ_pos : 0 < δ := div_pos (sub_pos.mpr hr_gt) (by positivity)
  let u : InfIdx σ ν → ℝ
    | Sum.inl (s, v') => if v' = v then 1 - δ * y s else 1
    | Sum.inr (s, v') => if v' = v then 1 - δ * c s * y s else 1
  have hc_prod (s : σ) : δ * c s * y s ≤ (r - 1) / (2 * r) := by
    have hle := Finset.le_sup' (fun t : σ ↦ c t * y t) (Finset.mem_univ s)
    calc
      δ * c s * y s = δ * (c s * y s) := by ring
      _ ≤ δ * Kmax := mul_le_mul_of_nonneg_left hle hδ_pos.le
      _ = (r - 1) / (2 * r) := by dsimp only [δ]; field_simp [hKmax_pos.ne']
  have hfrac_lt : (r - 1) / (2 * r) < 1 := by rw [div_lt_one (by positivity)]; linarith [hr_gt]
  have hu_mem : u ∈ Set.Icc (0 : InfIdx σ ν → ℝ) 1 := by
    refine ⟨fun idx ↦ ?_, fun idx ↦ ?_⟩ <;> simp only [Pi.zero_apply, Pi.one_apply]
    · rcases idx with ⟨s, v'⟩ | ⟨s, v'⟩ <;> dsimp only [u] <;> split_ifs
      · have hle : δ * y s ≤ δ * c s * y s := by
          have : y s ≤ c s * y s := le_mul_of_one_le_left (hy0 s) (hc_gt s).le
          linarith [mul_le_mul_of_nonneg_left this hδ_pos.le]
        linarith [hc_prod s, hfrac_lt]
      · exact zero_le_one
      · linarith [hc_prod s, hfrac_lt]
      · exact zero_le_one
    · rcases idx with ⟨s, v'⟩ | ⟨s, v'⟩ <;> dsimp only [u] <;> split_ifs
      · exact sub_le_self _ (mul_nonneg hδ_pos.le (hy0 s))
      · exact le_rfl
      · exact sub_le_self _ (mul_nonneg (mul_nonneg hδ_pos.le (zero_lt_one.trans (hc_gt s)).le)
          (hy0 s))
      · exact le_rfl
  have hu_sub : bpaPGF p u ≤ u := fun idx ↦ by
    rcases idx with ⟨s, v'⟩ | ⟨s, v'⟩
    · rw [bpaPGF_apply_inl]; dsimp only [u]
      split_ifs with hv'
      · have hεd : p.ε s v + p.d s ≠ 0 := (add_pos (p.hε s v) (p.hd s)).ne'
        have hε : p.ε s v ≠ 0 := (p.hε s v).ne'
        subst hv'; dsimp only [c]
        have heq : (p.ε s v' * (1 - δ * ((p.ε s v' + p.d s) / p.ε s v') * y s) + p.d s) /
            (p.ε s v' + p.d s) = 1 - δ * y s := by field_simp [hε, hεd]; ring
        rw [heq]
      · rw [mul_one, div_self (add_pos (p.hε s v') (p.hd s)).ne']
    · rw [bpaPGF_apply_inr]
      by_cases hv' : v' = v
      · subst hv'
        have hε_pos := p.hε s v'
        have hεd_pos := add_pos hε_pos (p.hd s)
        have hγd_pos := add_pos (p.hγ s v') (p.hd s)
        simp only [u, ↓reduceIte]
        rw [div_le_iff₀ (trueLambda_pos p s v'), trueLambda_apply]
        have hsum_split : (∑ r' : σ, p.β r' s v' * S0 p r' * (1 - δ * y r')) =
            (∑ r' : σ, p.β r' s v' * S0 p r') -
              δ * ∑ r' : σ, p.β r' s v' * S0 p r' * y r' := by
          simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, Finset.mul_sum]
          congr 1; exact Finset.sum_congr rfl fun r' _ ↦ by ring
        have hMy_s := congrFun hMy s
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, BvMatrix_apply,
          Pi.smul_apply, smul_eq_mul, M] at hMy_s
        have hsum_y : p.ε s v' / ((p.ε s v' + p.d s) * (p.γ s v' + p.d s)) *
            ∑ r' : σ, p.β r' s v' * S0 p r' * y r' = r * y s := by
          rw [← hMy_s, Finset.mul_sum]
          exact Finset.sum_congr rfl fun r' _ ↦ by field_simp [hεd_pos.ne', hγd_pos.ne']
        have hsum_y' : ∑ r' : σ, p.β r' s v' * S0 p r' * y r' =
            ((p.ε s v' + p.d s) * (p.γ s v' + p.d s) / p.ε s v') * (r * y s) := by
          rw [← hsum_y]; field_simp [hε_pos.ne', hεd_pos.ne', hγd_pos.ne']
        have hr_u : 1 ≤ r * (1 - δ * c s * y s) := by
          have h1 : r * (1 - δ * c s * y s) ≥ r * (1 - (r - 1) / (2 * r)) :=
            mul_le_mul_of_nonneg_left (sub_le_sub_left (hc_prod s) 1) hr0
          have h2 : r * (1 - (r - 1) / (2 * r)) = (r + 1) / 2 := by
            field_simp [(zero_lt_one.trans hr_gt).ne']; ring
          linarith [h1, h2, hr_gt]
        have hineq : δ * y s ≤ δ * (1 - δ * c s * y s) * (r * y s) := by
          calc
            δ * y s = δ * (y s * 1) := by ring
            _ ≤ δ * (y s * (r * (1 - δ * c s * y s))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr_u (hy0 s)) hδ_pos.le
            _ = δ * (1 - δ * c s * y s) * (r * y s) := by ring
        have hLHS_eq : ((∑ r' : σ, p.β r' s v' * S0 p r' * (1 - δ * y r')) *
            (1 - δ * c s * y s) + (p.γ s v' + p.d s)) =
            (1 - δ * c s * y s) * ((∑ r' : σ, p.β r' s v' * S0 p r') +
              p.γ s v' + p.d s) +
              ((p.γ s v' + p.d s) * (δ * c s * y s) -
                (1 - δ * c s * y s) * (δ * ∑ r' : σ, p.β r' s v' * S0 p r' * y r')) := by
          rw [hsum_split]; ring
        have hdiff_nonpos : (p.γ s v' + p.d s) * (δ * c s * y s) -
            (1 - δ * c s * y s) * (δ * ∑ r' : σ, p.β r' s v' * S0 p r' * y r') ≤ 0 := by
          rw [hsum_y']
          have hc_eq : (p.γ s v' + p.d s) * (δ * c s * y s) =
              ((p.ε s v' + p.d s) * (p.γ s v' + p.d s) / p.ε s v') * (δ * y s) := by
            dsimp only [c]; field_simp [hε_pos.ne']
          have hsub : (1 - δ * c s * y s) *
              (δ * (((p.ε s v' + p.d s) * (p.γ s v' + p.d s) / p.ε s v') * (r * y s))) =
              ((p.ε s v' + p.d s) * (p.γ s v' + p.d s) / p.ε s v') *
                (δ * (1 - δ * c s * y s) * (r * y s)) := by ring
          rw [hc_eq, hsub, ← mul_sub]
          exact mul_nonpos_of_nonneg_of_nonpos
            (div_nonneg (mul_pos hεd_pos hγd_pos).le hε_pos.le) (sub_nonpos.mpr hineq)
        rw [hLHS_eq]; linarith
      · simp only [u, hv', ↓reduceIte, mul_one]
        rw [div_le_one (trueLambda_pos p s v'), trueLambda_apply]
        linarith
  have hle_u : q ≤ u :=
    ProbabilityTheory.extinctionFixedPt_le_of_map_le hu_mem (by rwa [← bpaPGF_def])
  refine ⟨r₀, ?_, ?_⟩
  · exact (by simpa [u] using hle_u (Sum.inl (r₀, v)) : q (Sum.inl (r₀, v)) ≤ 1 - δ * y r₀).trans_lt
      (sub_lt_self 1 (mul_pos hδ_pos hr₀))
  · exact (by simpa [u] using hle_u (Sum.inr (r₀, v)) :
      q (Sum.inr (r₀, v)) ≤ 1 - δ * c r₀ * y r₀).trans_lt
      (sub_lt_self 1 (mul_pos (mul_pos hδ_pos (zero_lt_one.trans (hc_gt r₀))) hr₀))

/-- Supercritical regime of Repaired Theorem 3 (`th:exists-q-multi-pv`, `main.tex:486`):
when `1 < R0 p`, the minimal extinction vector `q` satisfies `0 < q idx` everywhere, `q ≠ 1`,
`bpaPGF p q = q`, is the least fixed point of `bpaPGF p` in `[0, 1]^{2PV}`, and satisfies
`q(L_{rv}) < 1 ∧ q(I_{rv}) < 1` for at least one species `r` on every supercritical block
`1 < R_0^v`. -/
theorem bpa_extinction_lt_one_of_one_lt_R0 {σ ν : Type*} [Fintype σ] [Fintype ν]
    [DecidableEq σ] [DecidableEq ν] [Nonempty σ] [Nonempty ν]
    (p : ModelParams σ ν) (hR0 : 1 < R0 p) :
    let q := ProbabilityTheory.extinctionFixedPt (bpaOffspringLaw p)
    q ∈ Set.Icc (0 : InfIdx σ ν → ℝ) 1 ∧ (∀ idx, 0 < q idx) ∧ q ≠ 1 ∧ bpaPGF p q = q ∧
      IsLeast {u ∈ Set.Icc (0 : InfIdx σ ν → ℝ) 1 | bpaPGF p u = u} q ∧
      ∀ v : ν, 1 < R0v p v → ∃ r : σ, q (Sum.inl (r, v)) < 1 ∧ q (Sum.inr (r, v)) < 1 := by
  intro q
  have hmem := ProbabilityTheory.extinctionFixedPt_mem_Icc (bpaOffspringLaw p)
  have hfix : bpaPGF p q = q := by
    rw [bpaPGF_def]; exact ProbabilityTheory.extinctionFixedPt_fixed (bpaOffspringLaw p)
  have hpos : ∀ idx, 0 < q idx := fun idx ↦ bpaPGF_fixedPt_pos p hmem hfix idx
  have hleast : IsLeast {u ∈ Set.Icc (0 : InfIdx σ ν → ℝ) 1 | bpaPGF p u = u} q := by
    simpa [bpaPGF_def] using
      ProbabilityTheory.isLeast_fixedPoints_unitCube_extinctionFixedPt (bpaOffspringLaw p)
  have hblock : ∀ v : ν, 1 < R0v p v →
      ∃ r : σ, q (Sum.inl (r, v)) < 1 ∧ q (Sum.inr (r, v)) < 1 :=
    fun v hv ↦ bpa_extinctionFixedPt_lt_one_of_one_lt_R0v p v hv
  have hne : q ≠ 1 := by
    rw [R0_eq_sup_R0v] at hR0
    obtain ⟨v₀, _, hv₀⟩ := (Finset.lt_sup'_iff Finset.univ_nonempty).mp hR0
    obtain ⟨r₀, hr₀, _⟩ := hblock v₀ hv₀
    intro h1
    have hq1 := congrFun h1 (Sum.inl (r₀, v₀))
    simp only [Pi.one_apply] at hq1
    linarith
  exact ⟨hmem, hpos, hne, hfix, hleast, hblock⟩

/-- When `1 < R0 p` and every infected compartment has positive initial count (`0 < α₀ idx`),
the MBPA extinction probability is strictly less than `1`. -/
theorem bpa_extinction_prob_lt_one_of_pos_init {σ ν : Type*} [Fintype σ] [Fintype ν]
    [DecidableEq σ] [DecidableEq ν] [Nonempty σ] [Nonempty ν]
    (p : ModelParams σ ν) (hR0 : 1 < R0 p) {α₀ : InfIdx σ ν → ℕ}
    (hα₀ : ∀ idx, 0 < α₀ idx) :
    let _ : MeasurableSpace (OffspringEvent σ) := ⊤
    (ProbabilityTheory.canonicalSubstMeasure (bpaEventPMF p)).real
      {ω | ∃ t : ℕ, ProbabilityTheory.canonicalSubstProcess bpaOffspring α₀ t ω = 0} < 1 := by
  intro m
  have hm : @MeasurableSingletonClass (OffspringEvent σ) m := ⟨fun _ ↦ trivial⟩
  have hlaw :
      (fun j : InfIdx σ ν ↦ (bpaEventPMF p j).map (bpaOffspring j)) = bpaOffspringLaw p := by
    funext j; exact (bpaOffspringLaw_def p j).symm
  rw [canonicalSubstProcess_extinction_prob_eq, hlaw]
  let q := ProbabilityTheory.extinctionFixedPt (bpaOffspringLaw p)
  obtain ⟨hmem, _, _, _, _, hblock⟩ := bpa_extinction_lt_one_of_one_lt_R0 p hR0
  rw [R0_eq_sup_R0v] at hR0
  obtain ⟨v₀, _, hv₀⟩ := (Finset.lt_sup'_iff Finset.univ_nonempty).mp hR0
  obtain ⟨r₀, hr₀_lt, _⟩ := hblock v₀ hv₀
  have hterm_nn (idx : InfIdx σ ν) : 0 ≤ q idx ^ α₀ idx := pow_nonneg (hmem.1 idx) (α₀ idx)
  have hterm_le (idx : InfIdx σ ν) : q idx ^ α₀ idx ≤ 1 := pow_le_one₀ (hmem.1 idx) (hmem.2 idx)
  have hlt0 : q (Sum.inl (r₀, v₀)) ^ α₀ (Sum.inl (r₀, v₀)) < 1 :=
    pow_lt_one₀ (hmem.1 _) hr₀_lt (hα₀ _).ne'
  rw [← Finset.mul_prod_erase Finset.univ (fun idx : InfIdx σ ν ↦ q idx ^ α₀ idx)
    (Finset.mem_univ (Sum.inl (r₀, v₀)))]
  have hrest_le : ∏ idx ∈ Finset.univ.erase (Sum.inl (r₀, v₀)), q idx ^ α₀ idx ≤ 1 :=
    Finset.prod_le_one₀ (fun idx _ ↦ hterm_nn idx) (fun idx _ ↦ hterm_le idx)
  calc
    q (Sum.inl (r₀, v₀)) ^ α₀ (Sum.inl (r₀, v₀)) *
        ∏ idx ∈ Finset.univ.erase (Sum.inl (r₀, v₀)), q idx ^ α₀ idx
        ≤ q (Sum.inl (r₀, v₀)) ^ α₀ (Sum.inl (r₀, v₀)) * 1 :=
      mul_le_mul_of_nonneg_left hrest_le (hterm_nn _)
    _ = q (Sum.inl (r₀, v₀)) ^ α₀ (Sum.inl (r₀, v₀)) := mul_one _
    _ < 1 := hlt0

private lemma bpaPGF_fixedPt_lt_one_on_block_of_isIrreducible {σ ν : Type*} [Fintype σ] [Fintype ν]
    [DecidableEq σ] [DecidableEq ν] (p : ModelParams σ ν) (v : ν)
    (hirred : (BvMatrix p v).IsIrreducible) {w : InfIdx σ ν → ℝ}
    (hw : w ∈ Set.Icc (0 : InfIdx σ ν → ℝ) 1) (hfix : bpaPGF p w = w)
    (hstrict : ∃ q₀ : σ, w (Sum.inl (q₀, v)) < 1 ∨ w (Sum.inr (q₀, v)) < 1) :
    ∀ r : σ, w (Sum.inl (r, v)) < 1 ∧ w (Sum.inr (r, v)) < 1 := by
  obtain ⟨hinl, htilde⟩ := (bpaPGF_fixedPt_iff_tildeY p w).mp hfix
  let y : σ → ℝ := fun r ↦ 1 - w (Sum.inl (r, v))
  have hy_eq_inr (r : σ) :
      y r = (p.ε r v / (p.ε r v + p.d r)) * (1 - w (Sum.inr (r, v))) := by
    dsimp only [y]; rw [hinl r v]
    field_simp [(add_pos (p.hε r v) (p.hd r)).ne']; ring
  have hy_pos_iff_inr (r : σ) : 0 < y r ↔ w (Sum.inr (r, v)) < 1 := by
    rw [hy_eq_inr r,
      mul_pos_iff_of_pos_left (div_pos (p.hε r v) (add_pos (p.hε r v) (p.hd r))), sub_pos]
  obtain ⟨q₀, hq₀⟩ := hstrict
  have hq₀_pos : 0 < y q₀ := hq₀.elim sub_pos.mpr (hy_pos_iff_inr q₀).mpr
  let M : Matrix σ σ ℝ := (BvMatrix p v)ᵀ
  have hM_nn : ∀ a b : σ, 0 ≤ M a b := fun a b ↦ BvMatrix_nonneg p v b a
  have hy_nn : ∀ r : σ, 0 ≤ y r := fun r ↦ sub_nonneg.mpr (hw.2 (Sum.inl (r, v)))
  have hpow_nn (m : ℕ) : ∀ i j : σ, 0 ≤ (M ^ m) i j := by
    induction m with
    | zero => intro i j; by_cases hij : i = j <;> simp [hij]
    | succ n ih =>
        intro i j
        rw [pow_succ', Matrix.mul_apply]
        exact Finset.sum_nonneg fun l _ ↦ mul_nonneg (hM_nn i l) (ih l j)
  have hprop (m : ℕ) : ∀ b a : σ, 0 < y b → 0 < (M ^ m) a b → 0 < y a := by
    induction m with
    | zero =>
        intro b a hyb hab
        rw [pow_zero] at hab
        by_cases h : a = b
        · subst h; exact hyb
        · simp [Matrix.one_apply_ne h] at hab
    | succ m ih =>
        intro b a hyb hab
        rw [pow_succ', Matrix.mul_apply] at hab
        have hpos_term : ∃ k : σ, 0 < M a k * (M ^ m) k b := by
          by_contra hle; push Not at hle
          have hsum_np : ∑ k : σ, M a k * (M ^ m) k b ≤ 0 := Finset.sum_nonpos fun k _ ↦ hle k
          linarith
        rcases hpos_term with ⟨k, hk⟩
        have hMak : 0 < M a k := by
          by_contra h0
          have h0' : M a k = 0 := le_antisymm (not_lt.mp h0) (hM_nn a k)
          simp [h0'] at hk
        have hMmkb : 0 < (M ^ m) k b := by
          by_contra h0
          have h0' : (M ^ m) k b = 0 := le_antisymm (not_lt.mp h0) (hpow_nn m k b)
          simp [h0'] at hk
        have hMy_pos : 0 < (M *ᵥ y) a := by
          rw [Matrix.mulVec, dotProduct]
          exact (mul_pos hMak (ih b k hyb hMmkb)).trans_le
            (Finset.single_le_sum (fun l _ ↦ mul_nonneg (hM_nn a l) (hy_nn l)) (Finset.mem_univ k))
        have hya : y a = w (Sum.inr (a, v)) * (M *ᵥ y) a := htilde v a
        rw [hya]
        exact mul_pos (bpaPGF_fixedPt_pos p hw hfix (Sum.inr (a, v))) hMy_pos
  intro r
  obtain ⟨m, _, hm_pos⟩ :=
    (Matrix.hasAccess_iff_exists_pos M r q₀).mp (hirred.transpose.hasAccess r q₀)
  have hyr : 0 < y r := hprop m q₀ r hq₀_pos hm_pos
  exact ⟨sub_pos.mp hyr, (hy_pos_iff_inr r).mp hyr⟩

/-- Uniqueness refinement of Repaired Theorem 3 (`th:exists-q-multi-pv`, `main.tex:486`):
when every pathogen block satisfies `1 < R_0^v` and `(BvMatrix p v).IsIrreducible`, the minimal
extinction vector `q` lies strictly in `(0, 1)^{2PV}` and is the unique fixed point of
`bpaPGF p` in `[0, 1)^{2PV}`. -/
theorem bpa_unique_fixedPt_of_forall_supercritical_isIrreducible {σ ν : Type*}
    [Fintype σ] [Fintype ν] [DecidableEq σ] [DecidableEq ν] [Nonempty σ]
    (p : ModelParams σ ν) (hsup : ∀ v : ν, 1 < R0v p v ∧ (BvMatrix p v).IsIrreducible) :
    let q := ProbabilityTheory.extinctionFixedPt (bpaOffspringLaw p)
    (∀ idx, 0 < q idx ∧ q idx < 1) ∧ bpaPGF p q = q ∧
      ∀ w : InfIdx σ ν → ℝ, (∀ idx, 0 ≤ w idx ∧ w idx < 1) → bpaPGF p w = w → w = q := by
  intro q
  have hmem := ProbabilityTheory.extinctionFixedPt_mem_Icc (bpaOffspringLaw p)
  have hfix : bpaPGF p q = q := by
    rw [bpaPGF_def]; exact ProbabilityTheory.extinctionFixedPt_fixed (bpaOffspringLaw p)
  have hq_pos : ∀ idx, 0 < q idx := fun idx ↦ bpaPGF_fixedPt_pos p hmem hfix idx
  have hq_lt : ∀ idx, q idx < 1 := by
    have hblock (v : ν) : ∀ r : σ, q (Sum.inl (r, v)) < 1 ∧ q (Sum.inr (r, v)) < 1 := by
      obtain ⟨q₀, h1, _⟩ := bpa_extinctionFixedPt_lt_one_of_one_lt_R0v p v (hsup v).1
      exact bpaPGF_fixedPt_lt_one_on_block_of_isIrreducible p v (hsup v).2 hmem hfix
        ⟨q₀, Or.inl h1⟩
    intro idx; rcases idx with ⟨r, v⟩ | ⟨r, v⟩
    · exact (hblock v r).1
    · exact (hblock v r).2
  refine ⟨fun idx ↦ ⟨hq_pos idx, hq_lt idx⟩, hfix, fun w hw hw_fix ↦ ?_⟩
  have hw_mem : w ∈ Set.Icc (0 : InfIdx σ ν → ℝ) 1 :=
    ⟨fun idx ↦ (hw idx).1, fun idx ↦ (hw idx).2.le⟩
  have hleast : IsLeast {u ∈ Set.Icc (0 : InfIdx σ ν → ℝ) 1 | bpaPGF p u = u} q := by
    simpa [bpaPGF_def] using
      ProbabilityTheory.isLeast_fixedPoints_unitCube_extinctionFixedPt (bpaOffspringLaw p)
  have hqw : q ≤ w := hleast.2 ⟨hw_mem, hw_fix⟩
  by_contra hwne
  have hstrict_idx : ∃ idx : InfIdx σ ν, q idx < w idx := by
    by_contra hall; push Not at hall
    exact hwne (funext fun idx ↦ le_antisymm (hall idx) (hqw idx))
  have hstrict_inl : ∃ (r₀ : σ) (v₀ : ν), q (Sum.inl (r₀, v₀)) < w (Sum.inl (r₀, v₀)) := by
    rcases hstrict_idx with ⟨⟨r₀, v₀⟩ | ⟨r₀, v₀⟩, hlt⟩
    · exact ⟨r₀, v₀, hlt⟩
    · refine ⟨r₀, v₀, ?_⟩
      have hq_inl := ((bpaPGF_fixedPt_iff_tildeY p q).mp hfix).1 r₀ v₀
      have hw_inl := ((bpaPGF_fixedPt_iff_tildeY p w).mp hw_fix).1 r₀ v₀
      rw [hq_inl, hw_inl]
      have hεd : 0 < p.ε r₀ v₀ + p.d r₀ := add_pos (p.hε r₀ v₀) (p.hd r₀)
      exact div_lt_div_of_pos_right
        (add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hlt (p.hε r₀ v₀)) le_rfl) hεd
  rcases hstrict_inl with ⟨r₀, v, hr₀⟩
  let x : σ → ℝ := fun r ↦ 1 - q (Sum.inl (r, v))
  let y : σ → ℝ := fun r ↦ 1 - w (Sum.inl (r, v))
  have hx_pos (r : σ) : 0 < x r := sub_pos.mpr (hq_lt (Sum.inl (r, v)))
  have hy_pos (r : σ) : 0 < y r := sub_pos.mpr (hw (Sum.inl (r, v))).2
  let α : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun r : σ ↦ y r / x r)
  obtain ⟨q₀, _, hα_eq⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun r : σ ↦ y r / x r)
  have hα_pos : 0 < α := by dsimp only [α]; rw [hα_eq]; exact div_pos (hy_pos q₀) (hx_pos q₀)
  have hα_lt : α < 1 :=
    (Finset.inf'_le (fun r : σ ↦ y r / x r) (Finset.mem_univ r₀)).trans_lt
      ((div_lt_one (hx_pos r₀)).mpr (sub_lt_sub_left hr₀ 1))
  have hαx_le_y (r : σ) : α * x r ≤ y r :=
    (le_div_iff₀ (hx_pos r)).mp (Finset.inf'_le (fun s : σ ↦ y s / x s) (Finset.mem_univ r))
  have hyq₀ : y q₀ = α * x q₀ := by
    dsimp only [α] at hα_eq ⊢; rw [hα_eq, div_mul_cancel₀ _ (hx_pos q₀).ne']
  have hy_lt_xq₀ : y q₀ < x q₀ := by rw [hyq₀]; nlinarith [hx_pos q₀, hα_lt]
  have hq_inr_lt : q (Sum.inr (q₀, v)) < w (Sum.inr (q₀, v)) := by
    have hq_inl := ((bpaPGF_fixedPt_iff_tildeY p q).mp hfix).1 q₀ v
    have hw_inl := ((bpaPGF_fixedPt_iff_tildeY p w).mp hw_fix).1 q₀ v
    have hεd : 0 < p.ε q₀ v + p.d q₀ := add_pos (p.hε q₀ v) (p.hd q₀)
    have h1 : q (Sum.inl (q₀, v)) < w (Sum.inl (q₀, v)) := by
      dsimp only [x, y] at hy_lt_xq₀; linarith
    rw [hq_inl, hw_inl, div_lt_div_iff_of_pos_right hεd] at h1
    nlinarith [p.hε q₀ v]
  let M : Matrix σ σ ℝ := (BvMatrix p v)ᵀ
  have hM_nn : ∀ a b : σ, 0 ≤ M a b := fun a b ↦ BvMatrix_nonneg p v b a
  have hqx := ((bpaPGF_fixedPt_iff_tildeY p q).mp hfix).2 v q₀
  have hwy := ((bpaPGF_fixedPt_iff_tildeY p w).mp hw_fix).2 v q₀
  have hq_inr_pos : 0 < q (Sum.inr (q₀, v)) := hq_pos (Sum.inr (q₀, v))
  have hw_inr_pos : 0 < w (Sum.inr (q₀, v)) := bpaPGF_fixedPt_pos p hw_mem hw_fix (Sum.inr (q₀, v))
  have hMy_eq : (M *ᵥ y) q₀ = y q₀ / w (Sum.inr (q₀, v)) := by
    change y q₀ = w (Sum.inr (q₀, v)) * (M *ᵥ y) q₀ at hwy
    exact (eq_div_iff hw_inr_pos.ne').mpr ((mul_comm _ _).trans hwy.symm)
  have hMx_eq : (M *ᵥ x) q₀ = x q₀ / q (Sum.inr (q₀, v)) := by
    change x q₀ = q (Sum.inr (q₀, v)) * (M *ᵥ x) q₀ at hqx
    exact (eq_div_iff hq_inr_pos.ne').mpr ((mul_comm _ _).trans hqx.symm)
  have hlt_chain : (M *ᵥ y) q₀ < (M *ᵥ (α • x)) q₀ := by
    have hsmul : (M *ᵥ (α • x)) q₀ = α * (M *ᵥ x) q₀ := by
      rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    rw [hMy_eq, hsmul, hMx_eq, hyq₀, mul_div_assoc']
    exact div_lt_div_of_pos_left (mul_pos hα_pos (hx_pos q₀)) hq_inr_pos hq_inr_lt
  have hle_chain : (M *ᵥ (α • x)) q₀ ≤ (M *ᵥ y) q₀ := by
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left (hαx_le_y r) (hM_nn q₀ r)
  linarith

end FixedPointAnalysis

end

end Papers.arxiv_2405_20264
