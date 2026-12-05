module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lénaïc Chizat, "Annealed Sinkhorn for
   Optimal Transport: convergence, regularization path and debiasing", arXiv:2408.11620 (v1),
   https://arxiv.org/abs/2408.11620v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_11620.Defs
import Papers.arxiv_2408_11620.KLDivergence
import Papers.arxiv_2408_11620.EntropicOT
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic

/-!
# The Regularization Path and Online Path for Annealed Sinkhorn

Section 3 of Chizat (2024): online path (`eq:online-path`), regularization path and Fenchel
duality (`eq:Fprox`, `lem:duality-proxy`, `eq:proxy-dual`, `eq:proxy-primal-dual`), online vs.
regularization path (`prop:onl-vs-reg`), `ℓ₁` marginal bound (`lem:ell1-regpath`), convergence
rate (`thm:regularization-path`, `eq:reg-path-bound`, `eq:rate-reg-path`), and a counterexample
to the literal inequality `eq:reg-path-bound` missing `* ‖c‖_osc`.

## Formalization notes

* `thm:regularization-path` (`eq:reg-path-bound`, `main.tex:417, 457`): the literal inequality in
  `main.tex:417` omits `* ‖c‖_osc` from `lem:altschuler` (`main.tex:457`). We prove a
  counterexample (`reg_path_bound_missing_oscNorm_counterexample`,
  `not_forall_reg_path_bound_literal`) and the repaired bound (`thm_regularization_path`),
  preserving `eq:rate-reg-path` (`thm_regularization_path_poly`).
* All results use standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2408_11620

/-! ### Private auxiliary lemmas -/

private noncomputable def sKL (x y : ℝ) : ℝ := x * Real.log (x / y) - x + y

private noncomputable def klFyGap (x y z : ℝ) : ℝ := sKL x y - (x * z - y * (Real.exp z - 1))

private lemma klFyGap_nonneg {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 < y) : 0 ≤ klFyGap x y z :=
  sub_nonneg.mpr (scalar_kl_fenchel_young hx hy)

private lemma klFyGap_eq_zero_iff {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    klFyGap x y z = 0 ↔ x = Real.exp z * y := by
  rw [klFyGap, sub_eq_zero, eq_comm, mul_comm (Real.exp z)]
  exact scalar_kl_fenchel_young_eq_iff hx hy

private lemma refPlan_pos {m n : ℕ} [NeZero m] [NeZero n] (i : Fin m) (j : Fin n) :
    0 < refPlan m n i j :=
  (refPlan_apply m n i j) ▸ inv_pos.mpr
    (mul_pos (Nat.cast_pos.mpr (NeZero.pos m)) (Nat.cast_pos.mpr (NeZero.pos n)))

private lemma continuous_entry {m n : ℕ} (i : Fin m) (j : Fin n) :
    Continuous fun π : Matrix (Fin m) (Fin n) ℝ ↦ π i j :=
  (continuous_apply j).comp (continuous_apply i)

private lemma continuous_matInner {m n : ℕ} (c : Matrix (Fin m) (Fin n) ℝ) :
    Continuous fun π : Matrix (Fin m) (Fin n) ℝ ↦ matInner c π := by
  simp_rw [matInner_def]
  exact continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
    continuous_const.mul (continuous_entry i j)

private lemma continuous_rowMarginals {m n : ℕ} :
    Continuous fun π : Matrix (Fin m) (Fin n) ℝ ↦ rowMarginals π :=
  continuous_pi fun i ↦ by
    simp_rw [rowMarginals_apply]; exact continuous_finsetSum _ fun j _ ↦ continuous_entry i j

private lemma sum_eq_pair {m : ℕ} {i₁ i₂ : Fin m} (hne : i₁ ≠ i₂) {f : Fin m → ℝ}
    (hf : ∀ i, i ≠ i₁ → i ≠ i₂ → f i = 0) : ∑ i, f i = f i₁ + f i₂ := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ ({i₁, i₂} : Finset (Fin m))) fun i _ hi ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi; exact hf i hi.1 hi.2,
    Finset.sum_pair hne]

private lemma scalarKL_midpoint_id {x y r : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hr : 0 < r) :
    (1 / 2 : ℝ) * sKL x r + (1 / 2 : ℝ) * sKL y r - sKL ((x + y) / 2) r =
      (1 / 2 : ℝ) * sKL x ((x + y) / 2) + (1 / 2 : ℝ) * sKL y ((x + y) / 2) := by
  let z := (x + y) / 2; simp only [sKL]
  rcases (show 0 ≤ z by dsimp [z]; linarith).eq_or_lt with hz_eq | hz_pos
  · have hx0 : x = 0 := by dsimp [z] at hz_eq; linarith
    have hy0 : y = 0 := by dsimp [z] at hz_eq; linarith
    simp [hx0, hy0]; ring
  · have hstep : ∀ w : ℝ, 0 ≤ w →
        w * Real.log (w / r) - w * Real.log (w / z) = w * Real.log (z / r) := fun w hw ↦ by
      rcases hw.eq_or_lt with rfl | hw_pos; · simp
      · rw [Real.log_div hw_pos.ne' hr.ne', Real.log_div hw_pos.ne' hz_pos.ne',
          Real.log_div hz_pos.ne' hr.ne']; ring
    have hx_id := hstep x hx; have hy_id := hstep y hy
    change (1 / 2 : ℝ) * (x * Real.log (x / r) - x + r) + (1 / 2 : ℝ) *
      (y * Real.log (y / r) - y + r) - (z * Real.log (z / r) - z + r) = (1 / 2 : ℝ) *
      (x * Real.log (x / z) - x + z) + (1 / 2 : ℝ) * (y * Real.log (y / z) - y + z)
    linarith [show (1 / 2 : ℝ) * (x * Real.log (z / r)) + (1 / 2 : ℝ) * (y * Real.log (z / r)) =
      z * Real.log (z / r) by dsimp [z]; ring]

/-! ### Online path existence (`eq:online-path`) -/

/-- Objective of the online path (`eq:online-path`), coinciding with `omdStepObj`. -/
noncomputable def onlinePathObj {m n : ℕ} (c : Matrix (Fin m) (Fin n) ℝ) (p : Fin m → ℝ)
    (α : ℝ) (π : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  omdStepObj c p α π

theorem onlinePathObj_def {m n : ℕ} (c : Matrix (Fin m) (Fin n) ℝ) (p : Fin m → ℝ)
    (α : ℝ) (π : Matrix (Fin m) (Fin n) ℝ) :
    onlinePathObj c p α π = omdStepObj c p α π :=
  (rfl)

private lemma inGibbsCone_iff_rank_le_one {m n : ℕ} (β : ℝ) (c : Matrix (Fin m) (Fin n) ℝ)
    (π : Matrix (Fin m) (Fin n) ℝ) :
    InGibbsCone β c π ↔ (∀ i j, 0 ≤ π i j) ∧
      ∀ i₁ i₂ j₁ j₂, (π i₁ j₁ / gibbsKernel β c i₁ j₁) * (π i₂ j₂ / gibbsKernel β c i₂ j₂) =
        (π i₁ j₂ / gibbsKernel β c i₁ j₂) * (π i₂ j₁ / gibbsKernel β c i₂ j₁) := by
  have hKpos : ∀ i j, 0 < gibbsKernel β c i j := fun i j ↦
    (gibbsKernel_apply β c i j).symm ▸ Real.exp_pos _
  constructor
  · intro h; obtain ⟨a, b, ha, hb, rfl⟩ := (inGibbsCone_def β c π).mp h
    refine ⟨fun i j ↦ (diagScale_apply _ _ _ _ _).symm ▸
      mul_nonneg (mul_nonneg (ha i) (hKpos i j).le) (hb j), fun i₁ i₂ j₁ j₂ ↦ ?_⟩
    have hdiv : ∀ i j, diagScale a (gibbsKernel β c) b i j / gibbsKernel β c i j = a i * b j :=
      fun i j ↦ by rw [diagScale_apply]; field_simp [(hKpos i j).ne']
    simp only [hdiv]; ring
  · rintro ⟨hπ0, hcross⟩; classical
    let M : Fin m → Fin n → ℝ := fun i j ↦ π i j / gibbsKernel β c i j
    have hM0 : ∀ i j, 0 ≤ M i j := fun i j ↦ div_nonneg (hπ0 i j) (hKpos i j).le
    by_cases hall : ∀ i j, M i j = 0
    · refine (inGibbsCone_def β c π).mpr ⟨0, 0, fun _ ↦ le_refl 0, fun _ ↦ le_refl 0, ?_⟩
      ext i j; rw [diagScale_apply, Pi.zero_apply, zero_mul, zero_mul]
      exact (div_eq_zero_iff.mp (hall i j)).resolve_right (hKpos i j).ne'
    · push Not at hall; obtain ⟨i₀, j₀, hne⟩ := hall
      have hpos : 0 < M i₀ j₀ := lt_of_le_of_ne (hM0 i₀ j₀) (Ne.symm hne)
      refine (inGibbsCone_def β c π).mpr ⟨fun i ↦ M i j₀ / M i₀ j₀, fun j ↦ M i₀ j,
        fun i ↦ div_nonneg (hM0 i j₀) hpos.le, fun j ↦ hM0 i₀ j, ?_⟩
      ext i j; rw [diagScale_apply]
      have hMij : M i j = (M i j₀ / M i₀ j₀) * M i₀ j := by
        rw [div_mul_eq_mul_div, ← hcross i i₀ j j₀, mul_div_cancel_right₀ _ hpos.ne']
      rw [(div_mul_cancel₀ (π i j) (hKpos i j).ne').symm,
        show π i j / gibbsKernel β c i j = M i j from rfl, hMij]; ring

private lemma isClosed_inGibbsCone {m n : ℕ} (β : ℝ) (c : Matrix (Fin m) (Fin n) ℝ) :
    IsClosed { π : Matrix (Fin m) (Fin n) ℝ | InGibbsCone β c π } := by
  have hc : ∀ i j, Continuous fun π : Matrix (Fin m) (Fin n) ℝ ↦ π i j / gibbsKernel β c i j :=
    fun i j ↦ (continuous_entry i j).div_const _
  rw [show { π : Matrix (Fin m) (Fin n) ℝ | InGibbsCone β c π } =
      (⋂ i : Fin m, ⋂ j : Fin n, { π | 0 ≤ π i j }) ∩
      (⋂ i₁ : Fin m, ⋂ i₂ : Fin m, ⋂ j₁ : Fin n, ⋂ j₂ : Fin n,
        { π | (π i₁ j₁ / gibbsKernel β c i₁ j₁) * (π i₂ j₂ / gibbsKernel β c i₂ j₂) =
          (π i₁ j₂ / gibbsKernel β c i₁ j₂) * (π i₂ j₁ / gibbsKernel β c i₂ j₁) }) by
    ext π; simp [inGibbsCone_iff_rank_le_one]]
  exact (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
      isClosed_le continuous_const (continuous_entry i j)).inter
    (isClosed_iInter fun i₁ ↦ isClosed_iInter fun i₂ ↦ isClosed_iInter fun j₁ ↦
      isClosed_iInter fun j₂ ↦ isClosed_eq ((hc i₁ j₁).mul (hc i₂ j₂)) ((hc i₁ j₂).mul (hc i₂ j₁)))

/-- Existence of a minimizer defining the online path (`eq:online-path`, `main.tex:371-376`). -/
theorem onlinePath_exists {m n : ℕ} [NeZero m]
    (c : Matrix (Fin m) (Fin n) ℝ) {p : Fin m → ℝ} {q : Fin n → ℝ}
    (hp : InOpenSimplex p) (hq : InOpenSimplex q) (α β : ℝ) :
    ∃ π_onl, InGibbsCone β c π_onl ∧ InRowFreePolytope q π_onl ∧
      ∀ π, InGibbsCone β c π → InRowFreePolytope q π →
        omdStepObj c p α π_onl ≤ omdStepObj c p α π := by
  have hcomp : IsCompact { π : Matrix (Fin m) (Fin n) ℝ |
      InGibbsCone β c π ∧ InRowFreePolytope q π } :=
    (isCompact_inRowFreePolytope q).inter_left (isClosed_inGibbsCone β c)
  have hne : ({ π : Matrix (Fin m) (Fin n) ℝ |
      InGibbsCone β c π ∧ InRowFreePolytope q π }).Nonempty := by
    let b : Fin n → ℝ := fun j ↦ q j / ∑ i, gibbsKernel β c i j
    have hKpos : ∀ i j, 0 < gibbsKernel β c i j := fun i j ↦
      (gibbsKernel_apply β c i j).symm ▸ Real.exp_pos _
    have hs : ∀ j, 0 < ∑ i : Fin m, gibbsKernel β c i j := fun j ↦
      Finset.sum_pos (fun i _ ↦ hKpos i j) Finset.univ_nonempty
    have hb0 : ∀ j, 0 ≤ b j := fun j ↦ div_nonneg (((inOpenSimplex_def q).mp hq).1 j).le (hs j).le
    refine ⟨diagScale (fun _ ↦ 1) (gibbsKernel β c) b,
      (inGibbsCone_def β c _).mpr ⟨fun _ ↦ 1, b, fun _ ↦ zero_le_one, hb0, rfl⟩,
      (inRowFreePolytope_def q _).mpr ⟨fun i j ↦ (diagScale_apply _ _ _ _ _).symm ▸
        mul_nonneg (mul_nonneg zero_le_one (hKpos i j).le) (hb0 j), fun j ↦ by
        rw [colMarginals_apply]; simp only [diagScale_apply, one_mul, ← Finset.sum_mul, b]
        exact mul_div_cancel₀ (q j) (hs j).ne'⟩⟩
  have hcont : Continuous fun π : Matrix (Fin m) (Fin n) ℝ ↦ omdStepObj c p α π := by
    simp_rw [omdStepObj_def]
    exact (continuous_const.mul (continuous_matInner c)).add
      ((continuous_klVec_left ((inOpenSimplex_def p).mp hp).1).comp continuous_rowMarginals)
  obtain ⟨π_onl, ⟨hG, hRF⟩, hmin⟩ := hcomp.exists_isMinOn hne hcont.continuousOn
  exact ⟨π_onl, hG, hRF, fun π hπG hπRF ↦ hmin ⟨hπG, hπRF⟩⟩

/-! ### Regularization path existence, uniqueness, and Fenchel duality (`lem:duality-proxy`) -/

/-- Optimal value `F^* = inf_{π ∈ Γ(*, q)} F^{reg}_{α, β}(π)` of the regularization path. -/
noncomputable def regPathVal {m n : ℕ} (c : Matrix (Fin m) (Fin n) ℝ)
    (p : Fin m → ℝ) (q : Fin n → ℝ) (α β : ℝ) : ℝ :=
  sInf { r : ℝ | ∃ π, InRowFreePolytope q π ∧ r = regPathObj c p α β π }

theorem regPathVal_def {m n : ℕ} (c : Matrix (Fin m) (Fin n) ℝ)
    (p : Fin m → ℝ) (q : Fin n → ℝ) (α β : ℝ) :
    regPathVal c p q α β =
      sInf { r : ℝ | ∃ π, InRowFreePolytope q π ∧ r = regPathObj c p α β π } :=
  (rfl)

/-- Existence and uniqueness of the regularization path minimizer on `Γ(*, q)` (`eq:Fprox`). -/
theorem regPathObj_exists_unique_min {m n : ℕ} [NeZero m] [NeZero n]
    (c : Matrix (Fin m) (Fin n) ℝ) {p : Fin m → ℝ} {q : Fin n → ℝ}
    (hp : InOpenSimplex p) (hq : InOpenSimplex q) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∃! π, InRowFreePolytope q π ∧ regPathObj c p α β π = regPathVal c p q α β ∧
      ∀ γ, InRowFreePolytope q γ → regPathObj c p α β π ≤ regPathObj c p α β γ := by
  have hp_pos : ∀ i, 0 < p i := ((inOpenSimplex_def p).mp hp).1
  have hcont : Continuous fun π : Matrix (Fin m) (Fin n) ℝ ↦ regPathObj c p α β π := by
    simp_rw [regPathObj_def]
    exact ((continuous_matInner c).add (continuous_const.mul
      ((continuous_klVec_left hp_pos).comp continuous_rowMarginals))).add
      (continuous_const.mul (continuous_klMat_left refPlan_pos))
  have hne : ({ π : Matrix (Fin m) (Fin n) ℝ | InRowFreePolytope q π }).Nonempty :=
    let ⟨π₀, hπ₀⟩ := inTransportPolytope_nonempty hp.inSimplex hq.inSimplex
    ⟨π₀, hπ₀.inRowFreePolytope⟩
  obtain ⟨π, hπ_in, hπ_min⟩ := (isCompact_inRowFreePolytope q).exists_isMinOn hne hcont.continuousOn
  have hval : regPathObj c p α β π = regPathVal c p q α β :=
    (regPathVal_def _ _ _ _ _).symm ▸ le_antisymm
      (le_csInf ⟨regPathObj c p α β π, π, hπ_in, rfl⟩ fun _ ⟨γ, hγ, h⟩ ↦ h ▸ hπ_min hγ)
      (csInf_le ⟨regPathObj c p α β π, fun _ ⟨γ, hγ, h⟩ ↦ h ▸ hπ_min hγ⟩ ⟨π, hπ_in, rfl⟩)
  refine ⟨π, ⟨hπ_in, hval, fun γ hγ ↦ hπ_min hγ⟩, fun γ ⟨hγ_in, hγ_eq, _⟩ ↦ ?_⟩
  let mid : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j ↦ (γ i j + π i j) / 2
  obtain ⟨hγ0, hγcol⟩ := (inRowFreePolytope_def q γ).mp hγ_in
  obtain ⟨hπ0, hπcol⟩ := (inRowFreePolytope_def q π).mp hπ_in
  have hmid_in : InRowFreePolytope q mid := (inRowFreePolytope_def q mid).mpr
    ⟨fun i j ↦ by simp only [mid, Matrix.of_apply]; linarith [hγ0 i j, hπ0 i j], fun j ↦ by
      rw [colMarginals_apply]
      simp only [mid, Matrix.of_apply, add_div, Finset.sum_add_distrib, ← Finset.sum_div,
        ← colMarginals_apply, hγcol j, hπcol j]; ring⟩
  have hmid0 := ((inRowFreePolytope_def q mid).mp hmid_in).1
  have hrow_mid : ∀ i, rowMarginals mid i = (rowMarginals γ i + rowMarginals π i) / 2 := fun i ↦ by
    rw [rowMarginals_apply]; simp only [mid, Matrix.of_apply, add_div, Finset.sum_add_distrib,
      ← Finset.sum_div, ← rowMarginals_apply]
  have hrγ0 : ∀ i, 0 ≤ rowMarginals γ i := fun i ↦
    (rowMarginals_apply γ i).symm ▸ Finset.sum_nonneg fun j _ ↦ hγ0 i j
  have hrπ0 : ∀ i, 0 ≤ rowMarginals π i := fun i ↦
    (rowMarginals_apply π i).symm ▸ Finset.sum_nonneg fun j _ ↦ hπ0 i j
  have hrm0 : ∀ i, 0 ≤ rowMarginals mid i := fun i ↦
    (rowMarginals_apply mid i).symm ▸ Finset.sum_nonneg fun j _ ↦ hmid0 i j
  have hmid_klv : (1 / 2 : ℝ) * klVec (rowMarginals γ) p +
      (1 / 2 : ℝ) * klVec (rowMarginals π) p - klVec (rowMarginals mid) p =
      (1 / 2 : ℝ) * klVec (rowMarginals γ) (rowMarginals mid) +
      (1 / 2 : ℝ) * klVec (rowMarginals π) (rowMarginals mid) := by
    simp only [klVec_def, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦
      hrow_mid i ▸ scalarKL_midpoint_id (hrγ0 i) (hrπ0 i) (hp_pos i)
  have hmid_klm : (1 / 2 : ℝ) * klMat γ (refPlan m n) +
      (1 / 2 : ℝ) * klMat π (refPlan m n) - klMat mid (refPlan m n) =
      (1 / 2 : ℝ) * klMat γ mid + (1 / 2 : ℝ) * klMat π mid := by
    simp only [klMat_def, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      scalarKL_midpoint_id (hγ0 i j) (hπ0 i j) (refPlan_pos i j)
  have hmid_lin : matInner c mid = (1 / 2 : ℝ) * matInner c γ + (1 / 2 : ℝ) * matInner c π := by
    simp only [matInner_def, mid, Matrix.of_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hgap : (1 / 2 : ℝ) * regPathObj c p α β γ + (1 / 2 : ℝ) * regPathObj c p α β π -
      regPathObj c p α β mid =
      (1 / 2 : ℝ) * α⁻¹ * klVec (rowMarginals γ) (rowMarginals mid) +
      (1 / 2 : ℝ) * α⁻¹ * klVec (rowMarginals π) (rowMarginals mid) +
      (1 / 2 : ℝ) * β⁻¹ * klMat γ mid + (1 / 2 : ℝ) * β⁻¹ * klMat π mid := by
    rw [regPathObj_def, regPathObj_def, regPathObj_def, hmid_lin]
    linarith [congrArg (α⁻¹ * ·) hmid_klv, congrArg (β⁻¹ * ·) hmid_klm]
  have hsupp_γ : ∀ i j, mid i j = 0 → γ i j = 0 := fun i j hm0 ↦ by
    simp only [mid, Matrix.of_apply] at hm0; linarith [hγ0 i j, hπ0 i j]
  have hsupp_π : ∀ i j, mid i j = 0 → π i j = 0 := fun i j hm0 ↦ by
    simp only [mid, Matrix.of_apply] at hm0; linarith [hγ0 i j, hπ0 i j]
  have hca : 0 < (1 / 2 : ℝ) * α⁻¹ := mul_pos (by norm_num) (inv_pos.mpr hα)
  have hcb : 0 < (1 / 2 : ℝ) * β⁻¹ := mul_pos (by norm_num) (inv_pos.mpr hβ)
  have hv1 := mul_nonneg hca.le (klVec_nonneg_of_support hrγ0 hrm0 fun i hm0 ↦ by
    rw [hrow_mid i] at hm0; linarith [hrγ0 i, hrπ0 i])
  have hv2 := mul_nonneg hca.le (klVec_nonneg_of_support hrπ0 hrm0 fun i hm0 ↦ by
    rw [hrow_mid i] at hm0; linarith [hrγ0 i, hrπ0 i])
  have hm1 := klMat_nonneg_of_support hγ0 hmid0 hsupp_γ
  have hm2 := klMat_nonneg_of_support hπ0 hmid0 hsupp_π
  have hmin_mid : regPathObj c p α β π ≤ regPathObj c p α β mid := hπ_min hmid_in
  have hγπ : regPathObj c p α β γ = regPathObj c p α β π := hγ_eq.trans hval.symm
  have h1 : klMat γ mid = 0 := le_antisymm
    (nonpos_of_mul_nonpos_right (by linarith [mul_nonneg hcb.le hm2]) hcb) hm1
  have h2 : klMat π mid = 0 := le_antisymm
    (nonpos_of_mul_nonpos_right (by linarith [mul_nonneg hcb.le hm1]) hcb) hm2
  exact ((klMat_eq_zero_iff_of_support hγ0 hmid0 hsupp_γ).mp h1).trans
    ((klMat_eq_zero_iff_of_support hπ0 hmid0 hsupp_π).mp h2).symm

private lemma regPathObj_sub_regPathDualObj_eq {m n : ℕ} [NeZero m] [NeZero n]
    (c : Matrix (Fin m) (Fin n) ℝ) (p : Fin m → ℝ) {q : Fin n → ℝ}
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {π : Matrix (Fin m) (Fin n) ℝ}
    (hπ : InRowFreePolytope q π) (u : Fin m → ℝ) (v : Fin n → ℝ) :
    regPathObj c p α β π - regPathDualObj c p q α β u v =
      α⁻¹ * (∑ i, klFyGap (rowMarginals π i) (p i) (-α * u i)) +
      β⁻¹ * (∑ i, ∑ j, klFyGap (π i j) (refPlan m n i j) (β * (u i + v j - c i j))) := by
  have hcol := ((inRowFreePolytope_def q π).mp hπ).2
  have href := ((inMatSimplex_def _).mp (refPlan_inMatSimplex m n)).2
  have hsum1 : ∑ i, klFyGap (rowMarginals π i) (p i) (-α * u i) =
      klVec (rowMarginals π) p + α * (∑ i, rowMarginals π i * u i) -
        ∑ i, (1 - Real.exp (-α * u i)) * p i := by
    simp only [klFyGap, sKL, klVec_def, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hlin2 : ∑ i, ∑ j, π i j * (β * (u i + v j - c i j)) =
      β * ((∑ i, rowMarginals π i * u i) + vecInner v q - matInner c π) := by
    have hu : ∑ i, ∑ j, π i j * u i = ∑ i, rowMarginals π i * u i :=
      Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.sum_mul, rowMarginals_apply]
    have hv : ∑ i, ∑ j, π i j * v j = vecInner v q := by
      rw [Finset.sum_comm, vecInner_def]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [← Finset.sum_mul, ← colMarginals_apply, hcol j, mul_comm]
    have hc : ∑ i, ∑ j, π i j * c i j = matInner c π :=
      (matInner_def c π).symm ▸ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        mul_comm _ _
    rw [← hu, ← hv, ← hc, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hexp2 : ∑ i, ∑ j, refPlan m n i j * (Real.exp (β * (u i + v j - c i j)) - 1) =
      matInner (Matrix.of fun i j ↦ Real.exp (β * (u i + v j - c i j))) (refPlan m n) - 1 := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, href]; congr 1
    rw [matInner_def]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      simp only [Matrix.of_apply, mul_comm]
  have hsum2 : ∑ i, ∑ j, klFyGap (π i j) (refPlan m n i j) (β * (u i + v j - c i j)) =
      klMat π (refPlan m n) - β * ((∑ i, rowMarginals π i * u i) + vecInner v q - matInner c π) +
        (matInner (Matrix.of fun i j ↦ Real.exp (β * (u i + v j - c i j))) (refPlan m n) - 1) := by
    simp only [klFyGap, sKL, Finset.sum_sub_distrib, ← klMat_def, hlin2, hexp2]; ring
  rw [hsum1, hsum2, regPathObj_def, regPathDualObj_def]
  have ha : α⁻¹ * (α * ∑ i, rowMarginals π i * u i) = ∑ i, rowMarginals π i * u i := by
    rw [← mul_assoc, inv_mul_cancel₀ hα.ne', one_mul]
  have hb : β⁻¹ * (β * ((∑ i, rowMarginals π i * u i) + vecInner v q - matInner c π)) =
      (∑ i, rowMarginals π i * u i) + vecInner v q - matInner c π := by
    rw [← mul_assoc, inv_mul_cancel₀ hβ.ne', one_mul]
  linarith [show α⁻¹ * (klVec (rowMarginals π) p + α * ∑ i, rowMarginals π i * u i -
      ∑ i, (1 - Real.exp (-α * u i)) * p i) =
      α⁻¹ * klVec (rowMarginals π) p + α⁻¹ * (α * ∑ i, rowMarginals π i * u i) -
      α⁻¹ * ∑ i, (1 - Real.exp (-α * u i)) * p i by ring,
    show β⁻¹ * (klMat π (refPlan m n) -
      β * ((∑ i, rowMarginals π i * u i) + vecInner v q - matInner c π) +
      (matInner (Matrix.of fun i j ↦ Real.exp (β * (u i + v j - c i j))) (refPlan m n) - 1)) =
      β⁻¹ * klMat π (refPlan m n) -
      β⁻¹ * (β * ((∑ i, rowMarginals π i * u i) + vecInner v q - matInner c π)) +
      β⁻¹ * matInner (Matrix.of fun i j ↦ Real.exp (β * (u i + v j - c i j))) (refPlan m n) -
      β⁻¹ by ring]

/-- Weak duality for the regularization path (`lem:duality-proxy`):
`regPathDualObj c p q α β u v ≤ regPathObj c p α β π` for any `π ∈ Γ(*, q)`. -/
theorem regPathDualObj_le_regPathObj {m n : ℕ} [NeZero m] [NeZero n]
    (c : Matrix (Fin m) (Fin n) ℝ) {p : Fin m → ℝ} {q : Fin n → ℝ}
    (hp : InOpenSimplex p) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {π : Matrix (Fin m) (Fin n) ℝ} (hπ : InRowFreePolytope q π)
    (u : Fin m → ℝ) (v : Fin n → ℝ) :
    regPathDualObj c p q α β u v ≤ regPathObj c p α β π := by
  have hπ0 := ((inRowFreePolytope_def q π).mp hπ).1
  have hp0 := ((inOpenSimplex_def p).mp hp).1
  have h1 : 0 ≤ ∑ i, klFyGap (rowMarginals π i) (p i) (-α * u i) :=
    Finset.sum_nonneg fun i _ ↦ klFyGap_nonneg
      ((rowMarginals_apply π i).symm ▸ Finset.sum_nonneg fun j _ ↦ hπ0 i j) (hp0 i)
  have h2 : 0 ≤ ∑ i, ∑ j, klFyGap (π i j) (refPlan m n i j) (β * (u i + v j - c i j)) :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      klFyGap_nonneg (hπ0 i j) (refPlan_pos i j)
  linarith [regPathObj_sub_regPathDualObj_eq c p hα hβ hπ u v,
    mul_nonneg (inv_pos.mpr hα).le h1, mul_nonneg (inv_pos.mpr hβ).le h2]

/-- Primal-dual equality characterization (`eq:proxy-primal-dual`) for the regularization path. -/
theorem regPathDualObj_eq_regPathObj_iff {m n : ℕ} [NeZero m] [NeZero n]
    (c : Matrix (Fin m) (Fin n) ℝ) {p : Fin m → ℝ} {q : Fin n → ℝ}
    (hp : InOpenSimplex p) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {π : Matrix (Fin m) (Fin n) ℝ} (hπ : InRowFreePolytope q π)
    (u : Fin m → ℝ) (v : Fin n → ℝ) :
    regPathDualObj c p q α β u v = regPathObj c p α β π ↔
      (∀ i, rowMarginals π i = Real.exp (-α * u i) * p i) ∧
      (∀ i j, π i j = Real.exp (β * (u i + v j - c i j)) * refPlan m n i j) := by
  have hπ0 := ((inRowFreePolytope_def q π).mp hπ).1; have hp0 := ((inOpenSimplex_def p).mp hp).1
  have hr0 : ∀ i, 0 ≤ rowMarginals π i := fun i ↦
    (rowMarginals_apply π i).symm ▸ Finset.sum_nonneg fun j _ ↦ hπ0 i j
  have hgap := regPathObj_sub_regPathDualObj_eq c p hα hβ hπ u v
  constructor
  · intro heq
    have hs1_nn : (0 : ℝ) ≤ ∑ i, klFyGap (rowMarginals π i) (p i) (-α * u i) :=
      Finset.sum_nonneg fun i _ ↦ klFyGap_nonneg (hr0 i) (hp0 i)
    have hs2_nn : (0 : ℝ) ≤
        ∑ i, ∑ j, klFyGap (π i j) (refPlan m n i j) (β * (u i + v j - c i j)) :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
        klFyGap_nonneg (hπ0 i j) (refPlan_pos i j)
    have hs1 : ∑ i, klFyGap (rowMarginals π i) (p i) (-α * u i) = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right
        (by linarith [mul_nonneg (inv_pos.mpr hβ).le hs2_nn]) (inv_pos.mpr hα)) hs1_nn
    have hs2 : ∑ i, ∑ j, klFyGap (π i j) (refPlan m n i j) (β * (u i + v j - c i j)) = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right
        (by linarith [mul_nonneg (inv_pos.mpr hα).le hs1_nn]) (inv_pos.mpr hβ)) hs2_nn
    refine ⟨fun i ↦ (klFyGap_eq_zero_iff (hr0 i) (hp0 i)).mp <|
        (Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦ klFyGap_nonneg (hr0 i') (hp0 i')).mp
          hs1 i (Finset.mem_univ i),
      fun i j ↦ (klFyGap_eq_zero_iff (hπ0 i j) (refPlan_pos i j)).mp <|
        (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦
            klFyGap_nonneg (hπ0 i j') (refPlan_pos i j')).mp
          ((Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦
            klFyGap_nonneg (hπ0 i' j') (refPlan_pos i' j')).mp hs2 i (Finset.mem_univ i))
          j (Finset.mem_univ j)⟩
  · rintro ⟨h1, h2⟩
    have hs1 : ∑ i, klFyGap (rowMarginals π i) (p i) (-α * u i) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ (klFyGap_eq_zero_iff (hr0 i) (hp0 i)).mpr (h1 i)
    have hs2 : ∑ i, ∑ j, klFyGap (π i j) (refPlan m n i j) (β * (u i + v j - c i j)) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦
        (klFyGap_eq_zero_iff (hπ0 i j) (refPlan_pos i j)).mpr (h2 i j)
    rw [hs1, hs2, mul_zero, mul_zero, add_zero] at hgap; linarith

/-! #### Shared column perturbation helpers -/

private noncomputable def colPerturb {m n : ℕ} (π : Matrix (Fin m) (Fin n) ℝ)
    (i₁ i₂ : Fin m) (j₀ : Fin n) (t : ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if j = j₀ then (if i = i₁ then π i₁ j₀ + t else if i = i₂ then π i₂ j₀ - t else π i j)
    else π i j

private lemma colPerturb_inRowFreePolytope {m n : ℕ} {q : Fin n → ℝ}
    {π : Matrix (Fin m) (Fin n) ℝ} (hπ : InRowFreePolytope q π)
    {i₁ i₂ : Fin m} (hne : i₁ ≠ i₂) (j₀ : Fin n) {t : ℝ}
    (ht1 : -π i₁ j₀ ≤ t) (ht2 : t ≤ π i₂ j₀) :
    InRowFreePolytope q (colPerturb π i₁ i₂ j₀ t) := by
  classical
  obtain ⟨hπ0, hπcol⟩ := (inRowFreePolytope_def q π).mp hπ
  refine (inRowFreePolytope_def q _).mpr ⟨fun i j ↦ ?_, fun j ↦ ?_⟩
  · simp only [colPerturb, Matrix.of_apply]; split_ifs <;> first | linarith | exact hπ0 i j
  · rw [colMarginals_apply]
    by_cases hj : j = j₀
    · subst hj
      have hdiff : ∑ i, (colPerturb π i₁ i₂ j t i j - π i j) = 0 := by
        rw [sum_eq_pair hne fun i h1 h2 ↦ by simp [colPerturb, h1, h2]]
        simp [colPerturb, hne.symm]
      rw [Finset.sum_sub_distrib] at hdiff
      have hq := hπcol j; rw [colMarginals_apply] at hq; linarith
    · exact (Finset.sum_congr rfl fun i _ ↦ by simp [colPerturb, hj]).trans
        ((colMarginals_apply π j).symm.trans (hπcol j))

private lemma rowMarginals_colPerturb {m n : ℕ} (π : Matrix (Fin m) (Fin n) ℝ)
    {i₁ i₂ : Fin m} (hne : i₁ ≠ i₂) (j₀ : Fin n) (t : ℝ) (i : Fin m) :
    rowMarginals (colPerturb π i₁ i₂ j₀ t) i =
      if i = i₁ then rowMarginals π i₁ + t
      else if i = i₂ then rowMarginals π i₂ - t else rowMarginals π i := by
  classical
  have hdiff : rowMarginals (colPerturb π i₁ i₂ j₀ t) i - rowMarginals π i =
      colPerturb π i₁ i₂ j₀ t i j₀ - π i j₀ := by
    rw [rowMarginals_apply, rowMarginals_apply, ← Finset.sum_sub_distrib]
    exact Finset.sum_eq_single j₀ (fun j _ hj ↦ by simp [colPerturb, hj])
      (fun h ↦ absurd (Finset.mem_univ j₀) h)
  split_ifs with h1 h2
  · subst h1; linarith [show colPerturb π i i₂ j₀ t i j₀ = π i j₀ + t by simp [colPerturb]]
  · subst h2
    linarith [show colPerturb π i₁ i j₀ t i j₀ = π i j₀ - t by simp [colPerturb, hne.symm]]
  · linarith [show colPerturb π i₁ i₂ j₀ t i j₀ = π i j₀ by simp [colPerturb, h1, h2]]

private lemma matInner_colPerturb {m n : ℕ} (c π : Matrix (Fin m) (Fin n) ℝ)
    {i₁ i₂ : Fin m} (hne : i₁ ≠ i₂) (j₀ : Fin n) (t : ℝ) :
    matInner c (colPerturb π i₁ i₂ j₀ t) = matInner c π + (c i₁ j₀ - c i₂ j₀) * t := by
  classical
  have hdiff : matInner c (colPerturb π i₁ i₂ j₀ t) - matInner c π = (c i₁ j₀ - c i₂ j₀) * t := by
    rw [matInner_def, matInner_def, ← Finset.sum_sub_distrib]
    have h1 : ∀ i, ∑ j, (c i j * colPerturb π i₁ i₂ j₀ t i j - c i j * π i j) =
        c i j₀ * (colPerturb π i₁ i₂ j₀ t i j₀ - π i j₀) := fun i ↦ by
      rw [Finset.sum_eq_single j₀ (fun j _ hj ↦ by simp [colPerturb, hj])
        (fun h ↦ absurd (Finset.mem_univ j₀) h)]; ring
    simp_rw [← Finset.sum_sub_distrib, h1]
    rw [sum_eq_pair hne fun i h1 h2 ↦ by simp [colPerturb, h1, h2]]
    simp [colPerturb, hne.symm]; ring
  linarith

private lemma sKL_sub_eps_le {a y ε : ℝ} (ha : 0 < a) (hy : 0 < y)
    (hε0 : 0 < ε) (hεa : ε < a) : sKL (a - ε) y - sKL a y ≤ ε * (1 - Real.log (a / y)) := by
  have haε : 0 < a - ε := sub_pos.mpr hεa
  have hlog : Real.log ((a - ε) / y) = Real.log ((a - ε) / a) + Real.log (a / y) := by
    rw [← Real.log_mul (div_pos haε ha).ne' (div_pos ha hy).ne']; congr 1; field_simp [ha.ne',
      hy.ne']
  have hneg : (a - ε) * Real.log ((a - ε) / a) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos haε.le
    (Real.log_nonpos (div_pos haε ha).le ((div_le_one ha).mpr (by linarith)))
  simp only [sKL]; rw [hlog]; linarith

private lemma sKL_add_eps_linear_ub {r y : ℝ} (hr : 0 ≤ r) (hy : 0 < y) :
    ∃ δ C : ℝ, 0 < δ ∧ ∀ ε, 0 < ε → ε < δ → sKL (r + ε) y - sKL r y ≤ C * ε := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · refine ⟨y, 0, hy, fun ε hε0 hεy ↦ ?_⟩
    simp only [sKL, zero_add, zero_div, Real.log_zero, mul_zero, sub_zero, zero_mul]
    have hlog := Real.log_nonpos (div_pos hε0 hy).le ((div_le_one hy).mpr hεy.le)
    linarith [mul_nonpos_of_nonneg_of_nonpos hε0.le hlog]
  · refine ⟨r, Real.log (r / y) + 1, hr_pos, fun ε hε0 hεr ↦ ?_⟩
    have hrε : 0 < r + ε := by linarith
    have hlog : Real.log ((r + ε) / y) = Real.log ((r + ε) / r) + Real.log (r / y) := by
      rw [← Real.log_mul (div_pos hrε hr_pos).ne' (div_pos hr_pos hy).ne']
      congr 1; field_simp [hr_pos.ne', hy.ne']
    have hub : Real.log ((r + ε) / r) ≤ ε / r := by
      have h := Real.log_le_sub_one_of_pos (div_pos hrε hr_pos)
      have heq : (r + ε) / r - 1 = ε / r := by field_simp [hr_pos.ne']; ring
      linarith
    have hmul : (r + ε) * Real.log ((r + ε) / r) ≤ ε + ε * (ε / r) := by
      have h1 := mul_le_mul_of_nonneg_left hub hrε.le
      have h2 : (r + ε) * (ε / r) = ε + ε * (ε / r) := by field_simp [hr_pos.ne']
      linarith
    have hsq : ε * (ε / r) ≤ ε :=
      (mul_le_mul_of_nonneg_left ((div_le_one hr_pos).mpr hεr.le) hε0.le).trans_eq (mul_one ε)
    simp only [sKL]; rw [hlog]; linarith

private lemma regPathObj_min_pos {m n : ℕ} [NeZero m] [NeZero n]
    (c : Matrix (Fin m) (Fin n) ℝ) {p : Fin m → ℝ} {q : Fin n → ℝ}
    (hp : InOpenSimplex p) (hq : InOpenSimplex q) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {πStar : Matrix (Fin m) (Fin n) ℝ} (hπ_in : InRowFreePolytope q πStar)
    (hπ_min : ∀ π, InRowFreePolytope q π → regPathObj c p α β πStar ≤ regPathObj c p α β π) :
    ∀ i j, 0 < πStar i j := by
  classical
  obtain ⟨hπ0, hπcol⟩ := (inRowFreePolytope_def q πStar).mp hπ_in
  have hp0 := ((inOpenSimplex_def p).mp hp).1; have hq0 := ((inOpenSimplex_def q).mp hq).1
  intro i₀ j₀; by_contra hnot
  have h0 : πStar i₀ j₀ = 0 := le_antisymm (not_lt.mp hnot) (hπ0 i₀ j₀)
  have hex : ∃ i₁ : Fin m, 0 < πStar i₁ j₀ := by
    by_contra hall; push Not at hall
    have hz : ∑ i, πStar i j₀ = 0 := Finset.sum_eq_zero fun i _ ↦ le_antisymm (hall i) (hπ0 i j₀)
    have hqj := hπcol j₀; rw [colMarginals_apply] at hqj; linarith [hq0 j₀]
  obtain ⟨i₁, hi₁_pos⟩ := hex
  have hne : i₀ ≠ i₁ := fun h ↦ by subst h; linarith
  have hR₀_nn : 0 ≤ rowMarginals πStar i₀ :=
    (rowMarginals_apply πStar i₀).symm ▸ Finset.sum_nonneg fun j _ ↦ hπ0 i₀ j
  have hR₁_ge : πStar i₁ j₀ ≤ rowMarginals πStar i₁ :=
    (rowMarginals_apply πStar i₁).symm ▸
      Finset.single_le_sum (fun j _ ↦ hπ0 i₁ j) (Finset.mem_univ j₀)
  obtain ⟨δ₀, C₀, hδ₀_pos, hC₀⟩ := sKL_add_eps_linear_ub hR₀_nn (hp0 i₀)
  let δ : ℝ := min (πStar i₁ j₀) δ₀; have hδ_pos : 0 < δ := lt_min hi₁_pos hδ₀_pos
  let r : ℝ := refPlan m n i₀ j₀; have hr_pos : 0 < r := refPlan_pos i₀ j₀
  have href_eq : refPlan m n i₁ j₀ = r := by dsimp [r]; rw [refPlan_apply, refPlan_apply]
  let M : ℝ := (c i₀ j₀ - c i₁ j₀) + α⁻¹ * (C₀ + (1 - Real.log (rowMarginals πStar i₁ / p i₁))) +
    β⁻¹ * (-Real.log r - Real.log (πStar i₁ j₀ / r))
  let ε : ℝ := min (δ / 2) (Real.exp (-β * (|M| + 1)))
  have hε_pos : 0 < ε := lt_min (half_pos hδ_pos) (Real.exp_pos _)
  have hε_lt_δ : ε < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
  have hε_lt_a : ε < πStar i₁ j₀ := lt_of_lt_of_le hε_lt_δ (min_le_left _ _)
  let π := colPerturb πStar i₀ i₁ j₀ ε
  have hπ_feas := colPerturb_inRowFreePolytope hπ_in hne j₀ (by linarith) hε_lt_a.le
  have hlin_diff : matInner c π - matInner c πStar = ε * (c i₀ j₀ - c i₁ j₀) := by
    rw [matInner_colPerturb c πStar hne j₀ ε]; ring
  have hklv_diff : klVec (rowMarginals π) p - klVec (rowMarginals πStar) p ≤
      ε * (C₀ + (1 - Real.log (rowMarginals πStar i₁ / p i₁))) := by
    rw [klVec_def, klVec_def]
    change (∑ i, sKL (rowMarginals π i) (p i)) - (∑ i, sKL (rowMarginals πStar i) (p i)) ≤ _
    rw [← Finset.sum_sub_distrib, sum_eq_pair hne fun i h1 h2 ↦ by
      rw [rowMarginals_colPerturb πStar hne j₀ ε i, ite_eq_right_iff.mpr fun h ↦ absurd h h1,
        ite_eq_right_iff.mpr fun h ↦ absurd h h2, sub_self]]
    rw [rowMarginals_colPerturb πStar hne j₀ ε i₀, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
      rowMarginals_colPerturb πStar hne j₀ ε i₁, ite_eq_right_iff.mpr fun h ↦ absurd h hne.symm,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    linarith [hC₀ ε hε_pos (lt_of_lt_of_le hε_lt_δ (min_le_right _ _)),
      sKL_sub_eps_le (lt_of_lt_of_le hi₁_pos hR₁_ge) (hp0 i₁) hε_pos
        (lt_of_lt_of_le hε_lt_a hR₁_ge)]
  have hklm_diff : klMat π (refPlan m n) - klMat πStar (refPlan m n) ≤
      ε * (Real.log ε - Real.log r - Real.log (πStar i₁ j₀ / r)) := by
    rw [klMat_def, klMat_def]
    change (∑ i, ∑ j, sKL (π i j) (refPlan m n i j)) -
      (∑ i, ∑ j, sKL (πStar i j) (refPlan m n i j)) ≤ _
    rw [← Finset.sum_sub_distrib]
    have hinner : ∀ i, (∑ j, sKL (π i j) (refPlan m n i j)) -
        (∑ j, sKL (πStar i j) (refPlan m n i j)) =
        sKL (π i j₀) (refPlan m n i j₀) - sKL (πStar i j₀) (refPlan m n i j₀) := fun i ↦ by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_eq_single j₀ (fun j _ hj ↦ by simp [π, colPerturb, hj])
        (fun h ↦ absurd (Finset.mem_univ j₀) h)
    simp_rw [hinner]; rw [sum_eq_pair hne fun i h1 h2 ↦ by simp [π, colPerturb, h1, h2]]
    have h_i₀ : sKL (π i₀ j₀) (refPlan m n i₀ j₀) - sKL (πStar i₀ j₀) (refPlan m n i₀ j₀) =
        ε * (Real.log ε - Real.log r - 1) := by
      rw [show π i₀ j₀ = ε by simp [π, colPerturb, h0], h0]; change sKL ε r - sKL 0 r = _
      simp only [sKL, zero_div, Real.log_zero, mul_zero, sub_zero, zero_add]
      rw [Real.log_div hε_pos.ne' hr_pos.ne']; ring
    have h_i₁ : sKL (π i₁ j₀) (refPlan m n i₁ j₀) - sKL (πStar i₁ j₀) (refPlan m n i₁ j₀) ≤
        ε * (1 - Real.log (πStar i₁ j₀ / r)) := by
      rw [show π i₁ j₀ = πStar i₁ j₀ - ε by simp [π, colPerturb, hne.symm], href_eq]
      exact sKL_sub_eps_le hi₁_pos hr_pos hε_pos hε_lt_a
    linarith
  have hobj_diff : regPathObj c p α β π - regPathObj c p α β πStar ≤
      ε * (β⁻¹ * Real.log ε + M) := by
    rw [regPathObj_def, regPathObj_def]; dsimp only [M]
    linarith [mul_le_mul_of_nonneg_left hklv_diff (inv_pos.mpr hα).le,
      mul_le_mul_of_nonneg_left hklm_diff (inv_pos.mpr hβ).le]
  have hlog_ε : Real.log ε ≤ -β * (|M| + 1) := by
    simpa only [Real.log_exp] using Real.log_le_log hε_pos (min_le_right _ _)
  have hneg : β⁻¹ * Real.log ε + M ≤ -1 := by
    have hmul := mul_le_mul_of_nonneg_left hlog_ε (inv_pos.mpr hβ).le
    rw [show β⁻¹ * (-β * (|M| + 1)) = -(|M| + 1) by field_simp [hβ.ne']] at hmul
    linarith [le_abs_self M]
  have hlt : regPathObj c p α β π - regPathObj c p α β πStar < 0 :=
    hobj_diff.trans_lt (mul_neg_of_pos_of_neg hε_pos (by linarith))
  linarith [hπ_min π hπ_feas]

private lemma hasDerivAt_sKL_shift {x y s : ℝ} (hx : 0 < x) (hy : 0 < y) :
    HasDerivAt (fun t : ℝ ↦ sKL (x + s * t) y) (s * Real.log (x / y)) 0 := by
  have hlin : HasDerivAt (fun t : ℝ ↦ x + s * t) s 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul s).const_add x
  have hlog : HasDerivAt (fun t : ℝ ↦ Real.log ((x + s * t) / y)) (s / x) 0 := by
    have h0 : (x + s * 0) / y = x / y := by ring
    refine ((Real.hasDerivAt_log (h0 ▸ (div_pos hx hy).ne')).comp 0
      (hlin.div_const y)).congr_deriv ?_
    rw [h0]; field_simp [hx.ne', hy.ne']
  refine (((hlin.mul hlog).sub hlin).add_const y).congr_deriv ?_
  rw [show x + s * 0 = x by ring]; field_simp [hx.ne']; ring

/-- Fenchel duality for the regularization path (`lem:duality-proxy`, `eq:proxy-dual`,
`eq:proxy-primal-dual`, `main.tex:501-535`). -/
theorem lem_duality_proxy {m n : ℕ} [NeZero m] [NeZero n]
    (c : Matrix (Fin m) (Fin n) ℝ) {p : Fin m → ℝ} {q : Fin n → ℝ}
    (hp : InOpenSimplex p) (hq : InOpenSimplex q) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {πStar : Matrix (Fin m) (Fin n) ℝ} (hπStar_in : InRowFreePolytope q πStar)
    (hπStar_min : ∀ π, InRowFreePolytope q π →
      regPathObj c p α β πStar ≤ regPathObj c p α β π) :
    ∃! uv : (Fin m → ℝ) × (Fin n → ℝ),
      regPathDualObj c p q α β uv.1 uv.2 = regPathVal c p q α β ∧
      (∀ u v, regPathDualObj c p q α β u v ≤ regPathDualObj c p q α β uv.1 uv.2) ∧
      (∀ i, rowMarginals πStar i = Real.exp (-α * uv.1 i) * p i) ∧
      (∀ i j, πStar i j = Real.exp (β * (uv.1 i + uv.2 j - c i j)) * refPlan m n i j) := by
  classical
  have hval : regPathObj c p α β πStar = regPathVal c p q α β :=
    (regPathVal_def _ _ _ _ _).symm ▸ le_antisymm
      (le_csInf ⟨regPathObj c p α β πStar, πStar, hπStar_in, rfl⟩
        fun _ ⟨γ, hγ, h⟩ ↦ h ▸ hπStar_min γ hγ)
      (csInf_le ⟨regPathObj c p α β πStar, fun _ ⟨γ, hγ, h⟩ ↦ h ▸ hπStar_min γ hγ⟩
        ⟨πStar, hπStar_in, rfl⟩)
  have hπ_pos := regPathObj_min_pos c hp hq hα hβ hπStar_in hπStar_min
  have hp0 := ((inOpenSimplex_def p).mp hp).1
  have hR_pos : ∀ i, 0 < rowMarginals πStar i := fun i ↦
    (rowMarginals_apply πStar i).symm ▸ Finset.sum_pos (fun j _ ↦ hπ_pos i j) Finset.univ_nonempty
  let g : Fin m → Fin n → ℝ := fun i j ↦
    c i j + α⁻¹ * Real.log (rowMarginals πStar i / p i) +
      β⁻¹ * Real.log (πStar i j / refPlan m n i j)
  have hg_const : ∀ j (i₁ i₂ : Fin m), g i₁ j = g i₂ j := by
    intro j i₁ i₂; by_cases h12 : i₁ = i₂; · rw [h12]
    let πt : ℝ → Matrix (Fin m) (Fin n) ℝ := colPerturb πStar i₁ i₂ j
    have hπ0 : πt 0 = πStar := by
      ext i j'; simp only [πt, colPerturb, Matrix.of_apply]; split_ifs <;> simp_all
    have hloc : IsLocalMin (fun t ↦ regPathObj c p α β (πt t)) 0 :=
      Filter.mem_of_superset (Metric.ball_mem_nhds 0 (lt_min (hπ_pos i₁ j) (hπ_pos i₂ j)))
        fun t ht ↦ by
          change regPathObj c p α β (πt 0) ≤ regPathObj c p α β (πt t); rw [hπ0]
          have hlt : |t| < min (πStar i₁ j) (πStar i₂ j) := by simpa [Real.dist_eq] using ht
          exact hπStar_min (πt t) (colPerturb_inRowFreePolytope hπStar_in h12 j
            (by linarith [(abs_lt.mp hlt).1, min_le_left (πStar i₁ j) (πStar i₂ j)])
            (by linarith [(abs_lt.mp hlt).2, min_le_right (πStar i₁ j) (πStar i₂ j)]))
    have hd_lin : HasDerivAt (fun t ↦ matInner c (πt t)) (c i₁ j - c i₂ j) 0 := by
      simp_rw [πt, matInner_colPerturb c πStar h12 j]
      simpa using
        ((hasDerivAt_id' (0 : ℝ)).const_mul (c i₁ j - c i₂ j)).const_add (matInner c πStar)
    have hd_klv : HasDerivAt (fun t ↦ klVec (rowMarginals (πt t)) p)
        (Real.log (rowMarginals πStar i₁ / p i₁) - Real.log (rowMarginals πStar i₂ / p i₂)) 0 := by
      simp_rw [klVec_def]; change HasDerivAt (fun t ↦ ∑ i, sKL (rowMarginals (πt t) i) (p i)) _ 0
      let d : Fin m → ℝ := fun i ↦
        if i = i₁ then 1 * Real.log (rowMarginals πStar i₁ / p i₁)
        else if i = i₂ then (-1) * Real.log (rowMarginals πStar i₂ / p i₂) else 0
      have hterm : ∀ i ∈ (Finset.univ : Finset (Fin m)),
          HasDerivAt (fun t ↦ sKL (rowMarginals (πt t) i) (p i)) (d i) 0 := fun i _ ↦ by
        dsimp only [d]
        by_cases h1 : i = i₁
        · subst h1; simp only [ite_true]
          exact (hasDerivAt_sKL_shift (hR_pos i) (hp0 i)).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun t ↦ by
              dsimp only [πt]
              rw [rowMarginals_colPerturb πStar h12 j t i, ite_eq_left rfl, one_mul])
        · by_cases h2 : i = i₂
          · subst h2; simp only [h1, ite_false, ite_true]
            exact (hasDerivAt_sKL_shift (hR_pos i) (hp0 i)).congr_of_eventuallyEq
              (Filter.Eventually.of_forall fun t ↦ by
                dsimp only [πt]
                rw [rowMarginals_colPerturb πStar h12 j t i, ite_eq_right h1, ite_eq_left rfl,
                  neg_one_mul, sub_eq_add_neg])
          · simp only [h1, h2, ite_false]
            exact (hasDerivAt_const (0 : ℝ)
              (sKL (rowMarginals πStar i) (p i))).congr_of_eventuallyEq
              (Filter.Eventually.of_forall fun t ↦ by
                dsimp only [πt]
                rw [rowMarginals_colPerturb πStar h12 j t i, ite_eq_right h1, ite_eq_right h2])
      refine (HasDerivAt.fun_sum hterm).congr_deriv ?_
      dsimp only [d]
      rw [sum_eq_pair h12 fun i h1 h2 ↦ by simp [h1, h2]]; simp [Ne.symm h12]; ring
    have hd_klm : HasDerivAt (fun t ↦ klMat (πt t) (refPlan m n))
        (Real.log (πStar i₁ j / refPlan m n i₁ j) -
          Real.log (πStar i₂ j / refPlan m n i₂ j)) 0 := by
      simp_rw [klMat_def]
      change HasDerivAt (fun t ↦ ∑ i, ∑ j', sKL (πt t i j') (refPlan m n i j')) _ 0
      let dm : Fin m → Fin n → ℝ := fun i j' ↦
        if j' = j then (if i = i₁ then 1 * Real.log (πStar i₁ j / refPlan m n i₁ j)
          else if i = i₂ then (-1) * Real.log (πStar i₂ j / refPlan m n i₂ j) else 0) else 0
      have hterm : ∀ i ∈ (Finset.univ : Finset (Fin m)), ∀ j' ∈ (Finset.univ : Finset (Fin n)),
          HasDerivAt (fun t ↦ sKL (πt t i j') (refPlan m n i j')) (dm i j') 0 := fun i _ j' _ ↦ by
        dsimp only [dm]
        by_cases hj' : j' = j
        · subst hj'; simp only [ite_true]
          by_cases h1 : i = i₁
          · subst h1; simp only [ite_true]
            exact (hasDerivAt_sKL_shift (hπ_pos i j') (refPlan_pos i j')).congr_of_eventuallyEq
              (Filter.Eventually.of_forall fun t ↦ by simp [πt, colPerturb])
          · by_cases h2 : i = i₂
            · subst h2; simp only [h1, ite_false, ite_true]
              exact (hasDerivAt_sKL_shift (hπ_pos i j') (refPlan_pos i j')).congr_of_eventuallyEq
                (Filter.Eventually.of_forall fun t ↦ by
                  simp [πt, colPerturb, h1, sub_eq_add_neg])
            · simp only [h1, h2, ite_false]
              exact (hasDerivAt_const (0 : ℝ)
                (sKL (πStar i j') (refPlan m n i j'))).congr_of_eventuallyEq
                (Filter.Eventually.of_forall fun t ↦ by simp [πt, colPerturb, h1, h2])
        · simp only [hj', ite_false]
          exact (hasDerivAt_const (0 : ℝ)
            (sKL (πStar i j') (refPlan m n i j'))).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun t ↦ by simp [πt, colPerturb, hj'])
      refine (HasDerivAt.fun_sum fun i hi ↦ HasDerivAt.fun_sum (hterm i hi)).congr_deriv ?_
      dsimp only [dm]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [sum_eq_pair h12 fun i h1 h2 ↦ by simp [h1, h2]]; simp [Ne.symm h12]; ring
    have hd_tot : HasDerivAt (fun t ↦ regPathObj c p α β (πt t)) (g i₁ j - g i₂ j) 0 := by
      simp_rw [regPathObj_def]
      exact ((hd_lin.add (hd_klv.const_mul α⁻¹)).add (hd_klm.const_mul β⁻¹)).congr_deriv
        (by dsimp only [g]; ring)
    linarith [hloc.hasDerivAt_eq_zero hd_tot]
  let i₀ : Fin m := ⟨0, NeZero.pos m⟩
  let uStar : Fin m → ℝ := fun i ↦ -α⁻¹ * Real.log (rowMarginals πStar i / p i)
  let vStar : Fin n → ℝ := fun j ↦ g i₀ j
  have hpd1 : ∀ i, rowMarginals πStar i = Real.exp (-α * uStar i) * p i := fun i ↦ by
    dsimp only [uStar]
    rw [show -α * (-α⁻¹ * Real.log (rowMarginals πStar i / p i)) =
        Real.log (rowMarginals πStar i / p i) by field_simp [hα.ne'],
      Real.exp_log (div_pos (hR_pos i) (hp0 i)), div_mul_cancel₀ _ (hp0 i).ne']
  have hpd2 : ∀ i j, πStar i j =
      Real.exp (β * (uStar i + vStar j - c i j)) * refPlan m n i j := fun i j ↦ by
    have hgi : g i j = vStar j := hg_const j i i₀
    have h1 : uStar i + vStar j - c i j = β⁻¹ * Real.log (πStar i j / refPlan m n i j) := by
      dsimp only [uStar, g] at hgi ⊢; linarith
    rw [h1, ← mul_assoc, mul_inv_cancel₀ hβ.ne', one_mul,
      Real.exp_log (div_pos (hπ_pos i j) (refPlan_pos i j)),
      div_mul_cancel₀ _ (refPlan_pos i j).ne']
  have hdual_eq : regPathDualObj c p q α β uStar vStar = regPathObj c p α β πStar :=
    (regPathDualObj_eq_regPathObj_iff c hp hα hβ hπStar_in uStar vStar).mpr ⟨hpd1, hpd2⟩
  refine ⟨(uStar, vStar), ⟨hdual_eq.trans hval, fun u v ↦
      (regPathDualObj_le_regPathObj c hp hα hβ hπStar_in u v).trans hdual_eq.ge, hpd1, hpd2⟩, ?_⟩
  rintro ⟨u, v⟩ ⟨heq, -, -, -⟩
  have hpd := (regPathDualObj_eq_regPathObj_iff c hp hα hβ hπStar_in u v).mp (heq.trans hval.symm)
  have hu : u = uStar := funext fun i ↦ mul_left_cancel₀ (neg_ne_zero.mpr hα.ne') <|
    Real.exp_injective (mul_right_cancel₀ (hp0 i).ne' ((hpd.1 i).symm.trans (hpd1 i)))
  have hv : v = vStar := funext fun j ↦ by
    have hb := mul_left_cancel₀ hβ.ne' <| Real.exp_injective <|
      mul_right_cancel₀ (refPlan_pos i₀ j).ne' ((hpd.2 i₀ j).symm.trans (hpd2 i₀ j))
    rw [hu] at hb; linarith
  exact Prod.ext hu hv

/-! ### Online path vs. regularization path (`prop:onl-vs-reg`) -/

private lemma klVec_le_mul_regPathObj_sub {m n : ℕ} [NeZero m] [NeZero n]
    (c : Matrix (Fin m) (Fin n) ℝ) {p : Fin m → ℝ} {q : Fin n → ℝ}
    (hp : InOpenSimplex p) (hq : InOpenSimplex q) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {π_reg : Matrix (Fin m) (Fin n) ℝ} (hπ_in : InRowFreePolytope q π_reg)
    (hπ_min : ∀ π, InRowFreePolytope q π → regPathObj c p α β π_reg ≤ regPathObj c p α β π)
    {π : Matrix (Fin m) (Fin n) ℝ} (hγ_in : InRowFreePolytope q π) :
    klVec (rowMarginals π) (rowMarginals π_reg) ≤
      α * (regPathObj c p α β π - regPathObj c p α β π_reg) := by
  obtain ⟨⟨uStar, vStar⟩, ⟨-, -, hpd1, hpd2⟩, -⟩ :=
    lem_duality_proxy c hp hq hα hβ hπ_in hπ_min
  have hp0 := ((inOpenSimplex_def p).mp hp).1
  have hr_pos : ∀ i, 0 < rowMarginals π_reg i := fun i ↦
    (hpd1 i).symm ▸ mul_pos (Real.exp_pos _) (hp0 i)
  have hexp_sum : matInner (refPlan m n)
      (Matrix.of fun i j ↦ Real.exp (β * (uStar i + vStar j - c i j))) = 1 :=
    ((matInner_def _ _).trans (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      simp only [Matrix.of_apply, mul_comm (refPlan m n i j), ← hpd2 i j])).trans
      ((inMatSimplex_def _).mp (hπ_in.inMatSimplex hq.inSimplex)).2
  have hπ_tp : InTransportPolytope (rowMarginals π) q π :=
    (inTransportPolytope_def _ _ _).mpr ⟨((inRowFreePolytope_def q π).mp hγ_in).1,
      (Matrix.hasMarginals_def _ _ _).mpr ⟨fun i ↦ (rowMarginals_apply π i).symm,
        fun j ↦ (colMarginals_apply π j).symm.trans (((inRowFreePolytope_def q π).mp hγ_in).2 j)⟩⟩
  have hdual_le : vecInner (rowMarginals π) uStar + vecInner q vStar ≤ eotObj c β π := by
    have h := eotDualObj_le_eotObj c hβ hπ_tp uStar vStar
    rwa [eotDualObj_def, hexp_sum, sub_self, mul_zero, add_zero] at h
  have hreg_eot : eotObj c β π_reg = vecInner (rowMarginals π_reg) uStar + vecInner q vStar := by
    have hkl : klMat π_reg (refPlan m n) =
        β * (vecInner (rowMarginals π_reg) uStar + vecInner q vStar - matInner c π_reg) := by
      have href := ((inMatSimplex_def _).mp (refPlan_inMatSimplex m n)).2
      have hsum_reg := ((inMatSimplex_def _).mp (hπ_in.inMatSimplex hq.inSimplex)).2
      have hlog : ∀ i j, Real.log (π_reg i j / refPlan m n i j) =
          β * (uStar i + vStar j - c i j) := fun i j ↦ by
        rw [hpd2 i j, mul_div_cancel_right₀ _ (refPlan_pos i j).ne', Real.log_exp]
      rw [klMat_def]
      calc ∑ i, ∑ j, (π_reg i j * Real.log (π_reg i j / refPlan m n i j) -
              π_reg i j + refPlan m n i j)
          = ∑ i, ∑ j, (β * (π_reg i j * uStar i + π_reg i j * vStar j - c i j * π_reg i j) -
              π_reg i j + refPlan m n i j) :=
            Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hlog i j]; ring
        _ = β * ((∑ i, ∑ j, π_reg i j * uStar i) + (∑ i, ∑ j, π_reg i j * vStar j) -
              matInner c π_reg) - (∑ i, ∑ j, π_reg i j) + ∑ i, ∑ j, refPlan m n i j := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
              ← matInner_def]
        _ = β * (vecInner (rowMarginals π_reg) uStar + vecInner q vStar - matInner c π_reg) := by
            have hu : ∑ i, ∑ j, π_reg i j * uStar i = vecInner (rowMarginals π_reg) uStar :=
              (vecInner_def _ _).symm ▸ Finset.sum_congr rfl fun i _ ↦ by
                rw [← Finset.sum_mul, rowMarginals_apply]
            have hv : ∑ i, ∑ j, π_reg i j * vStar j = vecInner q vStar := by
              rw [Finset.sum_comm, vecInner_def]
              exact Finset.sum_congr rfl fun j _ ↦ by
                rw [← Finset.sum_mul, ← colMarginals_apply,
                  ((inRowFreePolytope_def q π_reg).mp hπ_in).2 j]
            rw [hu, hv, hsum_reg, href]; ring
    rw [eotObj_def, hkl, ← mul_assoc, inv_mul_cancel₀ hβ.ne', one_mul]; ring
  have hlog_u : ∀ i, Real.log (rowMarginals π_reg i / p i) = -α * uStar i := fun i ↦ by
    rw [hpd1 i, mul_div_cancel_right₀ _ (hp0 i).ne', Real.log_exp]
  have h3 := klVec_three_point (x := rowMarginals π) hr_pos hp0
  have hinner : ∑ i, (rowMarginals π i - rowMarginals π_reg i) *
      Real.log (rowMarginals π_reg i / p i) =
      -α * (vecInner (rowMarginals π) uStar - vecInner (rowMarginals π_reg) uStar) := by
    simp only [hlog_u, vecInner_def, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hreg_split : ∀ γ : Matrix (Fin m) (Fin n) ℝ,
      α * regPathObj c p α β γ = klVec (rowMarginals γ) p + α * eotObj c β γ := fun γ ↦ by
    rw [regPathObj_def, eotObj_def]
    have ha : α * (α⁻¹ * klVec (rowMarginals γ) p) = klVec (rowMarginals γ) p := by
      rw [← mul_assoc, mul_inv_cancel₀ hα.ne', one_mul]
    linarith [show α * (matInner c γ + α⁻¹ * klVec (rowMarginals γ) p +
        β⁻¹ * klMat γ (refPlan m n)) = α * (α⁻¹ * klVec (rowMarginals γ) p) +
        α * (matInner c γ + β⁻¹ * klMat γ (refPlan m n)) by ring]
  linarith [mul_le_mul_of_nonneg_left (by linarith : vecInner (rowMarginals π) uStar -
    vecInner (rowMarginals π_reg) uStar ≤ eotObj c β π - eotObj c β π_reg) hα.le,
    hreg_split π, hreg_split π_reg]

/-- Online vs. regularization path comparison (`prop:onl-vs-reg`, `main.tex:384-409`):
`‖π^onl 1 - π^reg 1‖_1 ≤ √(2 α log(mn) / β)`. -/
theorem prop_onl_vs_reg {m n : ℕ} [NeZero m] [NeZero n]
    (c : Matrix (Fin m) (Fin n) ℝ) {p : Fin m → ℝ} {q : Fin n → ℝ}
    (hp : InOpenSimplex p) (hq : InOpenSimplex q) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {π_onl π_reg : Matrix (Fin m) (Fin n) ℝ}
    (honl_RF : InRowFreePolytope q π_onl)
    (honl_min : ∀ π, InGibbsCone β c π → InRowFreePolytope q π →
      omdStepObj c p α π_onl ≤ omdStepObj c p α π)
    (hreg_RF : InRowFreePolytope q π_reg)
    (hreg_min : ∀ π, InRowFreePolytope q π →
      regPathObj c p α β π_reg ≤ regPathObj c p α β π) :
    l1NormVec (fun i ↦ rowMarginals π_onl i - rowMarginals π_reg i) ≤
      Real.sqrt (2 * α * Real.log ((m : ℝ) * (n : ℝ)) / β) := by
  obtain ⟨⟨uStar, vStar⟩, ⟨-, -, hpd1, hpd2⟩, -⟩ :=
    lem_duality_proxy c hp hq hα hβ hreg_RF hreg_min
  have hreg_G : InGibbsCone β c π_reg :=
    (inGibbsCone_def β c π_reg).mpr ⟨fun i ↦ Real.exp (β * uStar i) * ((m : ℝ) * (n : ℝ))⁻¹,
      fun j ↦ Real.exp (β * vStar j),
      fun i ↦ mul_nonneg (Real.exp_pos _).le (inv_nonneg.mpr (by positivity)),
      fun j ↦ (Real.exp_pos _).le, by
        ext i j; rw [hpd2 i j, diagScale_apply, gibbsKernel_apply, refPlan_apply,
          show β * (uStar i + vStar j - c i j) = β * uStar i + (-β * c i j) + β * vStar j by ring,
          Real.exp_add, Real.exp_add]; ring⟩
  have homd := honl_min π_reg hreg_G hreg_RF
  have hkl_onl := klMat_refPlan_le_log (honl_RF.inMatSimplex hq.inSimplex)
  have hkl_reg := klMat_nonneg ((inRowFreePolytope_def q π_reg).mp hreg_RF).1 refPlan_pos
  have hrew : ∀ γ : Matrix (Fin m) (Fin n) ℝ,
      α * regPathObj c p α β γ = omdStepObj c p α γ + (α / β) * klMat γ (refPlan m n) := fun γ ↦ by
    rw [regPathObj_def, omdStepObj_def]
    have ha : α * (α⁻¹ * klVec (rowMarginals γ) p) = klVec (rowMarginals γ) p := by
      rw [← mul_assoc, mul_inv_cancel₀ hα.ne', one_mul]
    linarith [show α * (matInner c γ + α⁻¹ * klVec (rowMarginals γ) p +
        β⁻¹ * klMat γ (refPlan m n)) = α * matInner c γ + α * (α⁻¹ * klVec (rowMarginals γ) p) +
        (α / β) * klMat γ (refPlan m n) by ring]
  have hreg_diff : α * (regPathObj c p α β π_onl - regPathObj c p α β π_reg) ≤
      α * Real.log ((m : ℝ) * (n : ℝ)) / β := by
    rw [mul_sub, hrew π_onl, hrew π_reg]
    have hmul := mul_le_mul_of_nonneg_left (sub_le_sub hkl_onl hkl_reg) (div_nonneg hα.le hβ.le)
    linarith [show (α / β) * (Real.log ((m : ℝ) * (n : ℝ)) - 0) =
      α * Real.log ((m : ℝ) * (n : ℝ)) / β by ring]
  have hkl_bound := (klVec_le_mul_regPathObj_sub c hp hq hα hβ hreg_RF hreg_min honl_RF).trans
    hreg_diff
  have hr_reg_open : InOpenSimplex (rowMarginals π_reg) := (inOpenSimplex_def _).mpr
    ⟨fun i ↦ (hpd1 i).symm ▸ mul_pos (Real.exp_pos _) (((inOpenSimplex_def p).mp hp).1 i),
     ((inSimplex_def _).mp (hreg_RF.rowMarginals_inSimplex hq.inSimplex)).2⟩
  exact (l1NormVec_sub_le_sqrt_two_mul_klVec
    (honl_RF.rowMarginals_inSimplex hq.inSimplex) hr_reg_open).trans (Real.sqrt_le_sqrt
      (by linarith [show 2 * (α * Real.log ((m : ℝ) * (n : ℝ)) / β) =
        2 * α * Real.log ((m : ℝ) * (n : ℝ)) / β by ring]))

private lemma one_sub_rpow_div_le {κ t : ℝ} (hκ : 0 < κ) (ht : 1 ≤ t) :
    1 - (t / (1 + t)) ^ κ ≤ κ * max 1 ((1 / 2 : ℝ) ^ (κ - 1)) / t := by
  have ht0 : 0 < t := by linarith
  have ht1 : 0 < 1 + t := by linarith
  let x : ℝ := t / (1 + t)
  have hx_lt : x < 1 := (div_lt_one ht1).mpr (by linarith)
  have hx_ge : (1 / 2 : ℝ) ≤ x := by
    dsimp only [x]; rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) ht1]; linarith
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ ↦ s ^ κ)
    (fun s ↦ κ * s ^ (κ - 1)) hx_lt
    (fun s hs ↦ (Real.continuousAt_rpow_const s κ (Or.inl (by linarith [hs.1]))).continuousWithinAt)
    (fun s hs ↦ Real.hasDerivAt_rpow_const (Or.inl (by linarith [hs.1])))
  rw [Real.one_rpow] at hslope
  have hξ_bd : ξ ^ (κ - 1) ≤ max 1 ((1 / 2 : ℝ) ^ (κ - 1)) := by
    rcases le_or_gt 1 κ with hκ1 | hκ1
    · exact le_trans (Real.rpow_le_one (by linarith [hξ.1]) hξ.2.le (by linarith)) (le_max_left _ _)
    · exact le_trans (Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith [hξ.1])
        (by linarith)) (le_max_right _ _)
  rw [show 1 - x ^ κ = κ * ξ ^ (κ - 1) * (1 / (1 + t)) by
    rw [hslope, show 1 / (1 + t) = 1 - x by dsimp only [x]; field_simp [ht1.ne']; ring,
      div_mul_cancel₀ _ (sub_pos.mpr hx_lt).ne']]
  have hM : 0 ≤ κ * max 1 ((1 / 2 : ℝ) ^ (κ - 1)) :=
    mul_nonneg hκ.le (le_trans zero_le_one (le_max_left _ _))
  calc κ * ξ ^ (κ - 1) * (1 / (1 + t))
      ≤ κ * max 1 ((1 / 2 : ℝ) ^ (κ - 1)) * (1 / (1 + t)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hξ_bd hκ.le) (by positivity)
    _ ≤ κ * max 1 ((1 / 2 : ℝ) ^ (κ - 1)) * (1 / t) :=
        mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le ht0 (by linarith)) hM
    _ = κ * max 1 ((1 / 2 : ℝ) ^ (κ - 1)) / t := by ring

/-- Polynomial-schedule `O(t^{-1/2})` rate for the online vs. regularization path bound
(`prop:onl-vs-reg`, `main.tex:388`). -/
theorem prop_onl_vs_reg_poly {m n : ℕ} [NeZero m] [NeZero n]
    {β₀ κ : ℝ} (hβ₀ : 0 < β₀) (hκ : 0 < κ) :
    let β : ℕ → ℝ := fun t ↦ β₀ * (1 + (t : ℝ)) ^ κ
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℕ, 1 ≤ t →
      Real.sqrt (2 * scheduleDiff β t * Real.log ((m : ℝ) * (n : ℝ)) / β t) ≤
        C * (t : ℝ) ^ (-(1 / 2 : ℝ)) := by
  intro β
  let M : ℝ := κ * max 1 ((1 / 2 : ℝ) ^ (κ - 1))
  have hM : 0 ≤ M := mul_nonneg hκ.le (le_trans zero_le_one (le_max_left _ _))
  have hlog_nn : 0 ≤ Real.log ((m : ℝ) * (n : ℝ)) := Real.log_nonneg <| by
    have hm : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr (NeZero.pos m)
    have hn : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (NeZero.pos n)
    exact one_le_mul_of_one_le_of_one_le hm hn
  refine ⟨Real.sqrt (2 * M * Real.log ((m : ℝ) * (n : ℝ))), Real.sqrt_nonneg _, fun t ht ↦ ?_⟩
  have ht_r : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.mpr ht
  have ht0 : (0 : ℝ) < (t : ℝ) := by linarith
  have ht1 : (0 : ℝ) < 1 + (t : ℝ) := by linarith
  have hratio : scheduleDiff β t / β t = 1 - ((t : ℝ) / (1 + (t : ℝ))) ^ κ := by
    rw [scheduleDiff_def]; dsimp only [β]
    rw [show 1 + ((t - 1 : ℕ) : ℝ) = (t : ℝ) by rw [Nat.cast_sub ht, Nat.cast_one]; ring,
      sub_div, div_self (mul_pos hβ₀ (Real.rpow_pos_of_pos ht1 κ)).ne',
      mul_div_mul_left _ _ hβ₀.ne', Real.div_rpow ht0.le ht1.le]
  have hbound : 2 * scheduleDiff β t * Real.log ((m : ℝ) * (n : ℝ)) / β t ≤
      2 * M * Real.log ((m : ℝ) * (n : ℝ)) / (t : ℝ) := by
    rw [show 2 * scheduleDiff β t * Real.log ((m : ℝ) * (n : ℝ)) / β t =
      2 * Real.log ((m : ℝ) * (n : ℝ)) * (scheduleDiff β t / β t) by ring, hratio]
    have hmul := mul_le_mul_of_nonneg_left (one_sub_rpow_div_le hκ ht_r) (by linarith :
      0 ≤ 2 * Real.log ((m : ℝ) * (n : ℝ)))
    linarith [show 2 * Real.log ((m : ℝ) * (n : ℝ)) * (M / (t : ℝ)) =
      2 * M * Real.log ((m : ℝ) * (n : ℝ)) / (t : ℝ) by ring]
  calc Real.sqrt (2 * scheduleDiff β t * Real.log ((m : ℝ) * (n : ℝ)) / β t)
      ≤ Real.sqrt (2 * M * Real.log ((m : ℝ) * (n : ℝ)) / (t : ℝ)) := Real.sqrt_le_sqrt hbound
    _ = Real.sqrt (2 * M * Real.log ((m : ℝ) * (n : ℝ))) * Real.sqrt (t : ℝ)⁻¹ := by
        rw [div_eq_mul_inv, Real.sqrt_mul (by positivity)]
    _ = Real.sqrt (2 * M * Real.log ((m : ℝ) * (n : ℝ))) * (t : ℝ) ^ (-(1 / 2 : ℝ)) := by
        congr 1; rw [Real.sqrt_eq_rpow, Real.inv_rpow ht0.le, Real.rpow_neg ht0.le]

/-! ### `ℓ₁` marginal bound along the regularization path (`lem:ell1-regpath`) -/

private lemma abs_exp_neg_sub_one_le_two_mul {x : ℝ} (hx : |x| ≤ 1) :
    |Real.exp (-x) - 1| ≤ 2 * |x| := by
  rcases le_or_gt 0 x with hx0 | hx0
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr (by linarith))),
      abs_of_nonneg hx0, neg_sub]
    linarith [Real.add_one_le_exp (-x)]
  · let t : ℝ := -x; have ht0 : 0 < t := neg_pos.mpr hx0
    have ht1 : t ≤ 1 := by linarith [(abs_le.mp hx).1]
    rw [show |Real.exp (-x) - 1| = Real.exp t - 1 from
        abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp ht0.le)),
      show |x| = t from abs_of_neg hx0]
    have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
      (sub_nonneg.mpr ht1) ht0.le (by ring : (1 - t) + t = 1)
    simp only [smul_eq_mul, mul_zero, zero_add, mul_one, Real.exp_zero] at hconv
    have he : t * Real.exp 1 ≤ 3 * t :=
      (mul_le_mul_of_nonneg_left (by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤
        3) ht0.le).trans_eq
        (mul_comm _ _)
    linarith

/-- `ℓ₁` marginal error bound for the regularization path (`lem:ell1-regpath`,
`main.tex:463-499`):
`‖π^reg 1 - p‖_1 ≤ (2 α β / (α + β)) * (4 ‖log p‖_∞ / β + ‖c‖_osc)`. -/
theorem lem_ell1_regpath {m n : ℕ} [NeZero m] [NeZero n]
    (c : Matrix (Fin m) (Fin n) ℝ) {p : Fin m → ℝ} {q : Fin n → ℝ}
    (hp : InOpenSimplex p) (hq : InOpenSimplex q) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {π_reg : Matrix (Fin m) (Fin n) ℝ} (hπ_in : InRowFreePolytope q π_reg)
    (hπ_min : ∀ π, InRowFreePolytope q π →
      regPathObj c p α β π_reg ≤ regPathObj c p α β π) :
    l1NormVec (fun i ↦ rowMarginals π_reg i - p i) ≤
      (2 * α * β / (α + β)) *
        (4 * supNormVec (fun i ↦ Real.log (p i)) / β + oscNorm c) := by
  obtain ⟨⟨u, v⟩, ⟨-, -, hpd1, hpd2⟩, -⟩ :=
    lem_duality_proxy c hp hq hα hβ hπ_in hπ_min
  have hp0 := ((inOpenSimplex_def p).mp hp).1; have hpsum := ((inOpenSimplex_def p).mp hp).2
  have hab_pos : 0 < α + β := by linarith
  let S : Fin m → ℝ := fun i ↦ ∑ j, Real.exp (β * (v j - c i j)) * refPlan m n i j
  have hS_pos : ∀ i, 0 < S i := fun i ↦
    Finset.sum_pos (fun j _ ↦ mul_pos (Real.exp_pos _) (refPlan_pos i j)) Finset.univ_nonempty
  have hu_formula : ∀ i, u i = (α + β)⁻¹ * (Real.log (p i) - Real.log (S i)) := fun i ↦ by
    have hrow : Real.exp (-α * u i) * p i = Real.exp (β * u i) * S i := by
      rw [← hpd1 i, rowMarginals_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hpd2 i j, show β * (u i + v j - c i j) = β * u i + β * (v j - c i j) by ring,
        Real.exp_add]; ring
    have hlog := congrArg Real.log hrow
    rw [Real.log_mul (Real.exp_pos _).ne' (hp0 i).ne', Real.log_exp,
      Real.log_mul (Real.exp_pos _).ne' (hS_pos i).ne', Real.log_exp] at hlog
    rw [show Real.log (p i) - Real.log (S i) = (α + β) * u i by linarith, ← mul_assoc,
      inv_mul_cancel₀ hab_pos.ne', one_mul]
  have hS_lip : ∀ i i', Real.log (S i) - Real.log (S i') ≤ β * oscNorm c := fun i i' ↦ by
    have hle : S i ≤ Real.exp (β * oscNorm c) * S i' := by
      dsimp only [S]; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
      have hdiff := mul_le_mul_of_nonneg_left (abs_le.mp (abs_sub_le_oscNorm c i' i j j)).2 hβ.le
      rw [show refPlan m n i j = refPlan m n i' j by rw [refPlan_apply, refPlan_apply],
        ← mul_assoc, ← Real.exp_add]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (refPlan_pos i' j).le
    have hlog := Real.log_le_log (hS_pos i) hle
    rw [Real.log_mul (Real.exp_pos _).ne' (hS_pos i').ne', Real.log_exp] at hlog; linarith
  let B : ℝ := (β / (α + β)) * (4 * supNormVec (fun i ↦ Real.log (p i)) / β + oscNorm c)
  have hu_osc : ∀ i i', |u i - u i'| ≤ B := fun i i' ↦ by
    rw [hu_formula i, hu_formula i', ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hab_pos)]
    have h1 : |Real.log (p i) - Real.log (p i')| ≤ 4 * supNormVec (fun k ↦ Real.log (p k)) := by
      linarith [abs_sub (Real.log (p i)) (Real.log (p i')),
        abs_le_supNormVec (fun k ↦ Real.log (p k)) i, abs_le_supNormVec (fun k ↦ Real.log (p k)) i',
        supNormVec_nonneg (fun k ↦ Real.log (p k))]
    have h2 : |Real.log (S i) - Real.log (S i')| ≤ β * oscNorm c :=
      abs_le.mpr ⟨by linarith [hS_lip i' i], hS_lip i i'⟩
    have h3 : |(Real.log (p i) - Real.log (S i)) - (Real.log (p i') - Real.log (S i'))| ≤
        4 * supNormVec (fun k ↦ Real.log (p k)) + β * oscNorm c := by
      rw [show (Real.log (p i) - Real.log (S i)) - (Real.log (p i') - Real.log (S i')) =
        (Real.log (p i) - Real.log (p i')) - (Real.log (S i) - Real.log (S i')) by ring]
      linarith [abs_sub (Real.log (p i) - Real.log (p i')) (Real.log (S i) - Real.log (S i'))]
    have hmul := mul_le_mul_of_nonneg_left h3 (inv_pos.mpr hab_pos).le
    linarith [show (α + β)⁻¹ * (4 * supNormVec (fun k ↦ Real.log (p k)) + β * oscNorm c) = B by
      dsimp only [B]; field_simp [hβ.ne', hab_pos.ne']]
  have hsum_exp : ∑ i, Real.exp (-α * u i) * p i = 1 :=
    (Finset.sum_congr rfl fun i _ ↦ (hpd1 i).symm).trans
      ((inSimplex_def _).mp (hπ_in.rowMarginals_inSimplex hq.inSimplex)).2
  have hex_le0 : ∃ i_min, u i_min ≤ 0 := by
    by_contra h; push Not at h
    have := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦
      (mul_lt_mul_of_pos_right
        (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hα) (h i)))
        (hp0 i)).trans_eq (one_mul _)
    linarith
  have hex_ge0 : ∃ i_max, 0 ≤ u i_max := by
    by_contra h; push Not at h
    have := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦
      (one_mul (p i)).symm.trans_lt (mul_lt_mul_of_pos_right
        (Real.one_lt_exp_iff.mpr (mul_pos_of_neg_of_neg (neg_lt_zero.mpr hα) (h i))) (hp0 i))
    linarith
  obtain ⟨i_min, hi_min⟩ := hex_le0; obtain ⟨i_max, hi_max⟩ := hex_ge0
  have hu_abs : ∀ i, |u i| ≤ B := fun i ↦ by
    rcases le_or_gt 0 (u i) with h | h
    · rw [abs_of_nonneg h]; exact (by linarith : u i ≤ u i - u i_min).trans
        ((le_abs_self _).trans (hu_osc i i_min))
    · rw [abs_of_neg h]; exact (by linarith : -u i ≤ u i_max - u i).trans
        ((le_abs_self _).trans (hu_osc i_max i))
  rw [show (2 * α * β / (α + β)) *
    (4 * supNormVec (fun i ↦ Real.log (p i)) / β + oscNorm c) = 2 * α * B by dsimp only [B]; ring]
  by_cases hR : α * B ≤ 1
  · rw [l1NormVec_def]
    calc ∑ i, |rowMarginals π_reg i - p i|
        = ∑ i, |Real.exp (-α * u i) - 1| * p i := Finset.sum_congr rfl fun i _ ↦ by
            rw [hpd1 i, show Real.exp (-α * u i) * p i - p i = (Real.exp (-α * u i) - 1) * p i
              by ring, abs_mul, abs_of_pos (hp0 i)]
      _ ≤ ∑ i, (2 * (α * B)) * p i := Finset.sum_le_sum fun i _ ↦ by
            have hax : |α * u i| ≤ 1 := by
              rw [abs_mul, abs_of_pos hα]
              exact (mul_le_mul_of_nonneg_left (hu_abs i) hα.le).trans hR
            have hexp := abs_exp_neg_sub_one_le_two_mul hax
            rw [show -(α * u i) = -α * u i by ring, abs_mul, abs_of_pos hα] at hexp
            have hle := hexp.trans (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hu_abs i) hα.le) (by norm_num))
            exact mul_le_mul_of_nonneg_right hle (hp0 i).le
      _ = 2 * α * B := by rw [← Finset.mul_sum, hpsum]; ring
  · have hr_simp := (inSimplex_def _).mp (hπ_in.rowMarginals_inSimplex hq.inSimplex)
    have hl1_le2 : l1NormVec (fun i ↦ rowMarginals π_reg i - p i) ≤ 2 := by
      rw [l1NormVec_def]
      calc ∑ i, |rowMarginals π_reg i - p i| ≤ ∑ i, (|rowMarginals π_reg i| + |p i|) :=
              Finset.sum_le_sum fun i _ ↦ abs_sub _ _
        _ = (∑ i, rowMarginals π_reg i) + ∑ i, p i := by
              rw [Finset.sum_add_distrib]; congr 1
              · exact Finset.sum_congr rfl fun i _ ↦ abs_of_nonneg (hr_simp.1 i)
              · exact Finset.sum_congr rfl fun i _ ↦ abs_of_pos (hp0 i)
        _ = 2 := by rw [hr_simp.2, hpsum]; norm_num
    linarith [not_le.mp hR]

/-! ### Convergence rate of the regularization path (`thm:regularization-path`) -/

/-- Repaired convergence bound for the projected regularization path (`thm:regularization-path`,
`eq:reg-path-bound`, `main.tex:414-418`, restoring `* ‖c‖_osc` from `lem:altschuler`). -/
theorem thm_regularization_path {m n : ℕ} [NeZero m] [NeZero n]
    (c : Matrix (Fin m) (Fin n) ℝ) {p : Fin m → ℝ} {q : Fin n → ℝ}
    (hp : InOpenSimplex p) (hq : InOpenSimplex q) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {π_reg : Matrix (Fin m) (Fin n) ℝ} (hπ_in : InRowFreePolytope q π_reg)
    (hπ_min : ∀ π, InRowFreePolytope q π →
      regPathObj c p α β π_reg ≤ regPathObj c p α β π) :
    InTransportPolytope p q (projectTransportPlan p q π_reg) ∧
    matInner c (projectTransportPlan p q π_reg) - otVal c p q ≤
      Real.log ((m : ℝ) * (n : ℝ)) / β +
        (8 * α * β / (α + β)) *
          (4 * supNormVec (fun i ↦ Real.log (p i)) / β + oscNorm c) * oscNorm c := by
  refine ⟨projectTransportPlan_inTransportPolytope hp.inSimplex hq.inSimplex
    ((inRowFreePolytope_def q π_reg).mp hπ_in).1, ?_⟩
  obtain ⟨⟨u, v⟩, ⟨-, -, -, hpd2⟩, -⟩ := lem_duality_proxy c hp hq hα hβ hπ_in hπ_min
  have hπ_eq : π_reg = diagScale (fun i ↦ Real.exp (β * u i) * ((m : ℝ) * (n : ℝ))⁻¹)
      (gibbsKernel β c) (fun j ↦ Real.exp (β * v j)) := by
    ext i j; rw [hpd2 i j, diagScale_apply, gibbsKernel_apply, refPlan_apply,
      show β * (u i + v j - c i j) = β * u i + (-β * c i j) + β * v j by ring,
      Real.exp_add, Real.exp_add]; ring
  have halt := lem_altschuler c hp.inSimplex hq.inSimplex (hπ_in.inMatSimplex hq.inSimplex) hβ
    (fun i ↦ mul_nonneg (Real.exp_pos _).le (inv_nonneg.mpr (by positivity)))
    (fun j ↦ (Real.exp_pos _).le) hπ_eq
  have hcol0 : l1NormVec (fun j ↦ colMarginals π_reg j - q j) = 0 :=
    (l1NormVec_def _).symm ▸ Finset.sum_eq_zero fun j _ ↦ by
      rw [((inRowFreePolytope_def q π_reg).mp hπ_in).2 j, sub_self, abs_zero]
  rw [hcol0, add_zero] at halt
  have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (lem_ell1_regpath c hp hq hα hβ hπ_in hπ_min) (by norm_num : (0 : ℝ) ≤ 4)) (oscNorm_nonneg c)
  linarith [show β⁻¹ * Real.log ((m : ℝ) * (n : ℝ)) = Real.log ((m : ℝ) * (n : ℝ)) / β by ring,
    show 4 * ((2 * α * β / (α + β)) *
      (4 * supNormVec (fun i ↦ Real.log (p i)) / β + oscNorm c)) * oscNorm c =
      (8 * α * β / (α + β)) *
      (4 * supNormVec (fun i ↦ Real.log (p i)) / β + oscNorm c) * oscNorm c by ring]

private lemma scheduleDiff_poly_bounds {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) {t : ℕ} (ht : 1 ≤ t) :
    let β : ℕ → ℝ := fun s ↦ (1 + (s : ℝ)) ^ κ
    0 < β t ∧ 1 ≤ β t ∧ 0 < scheduleDiff β t ∧
      scheduleDiff β t ≤ κ * (t : ℝ) ^ (κ - 1) ∧ (β t)⁻¹ ≤ (t : ℝ) ^ (-κ) := by
  intro β
  have ht_r : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.mpr ht
  have ht0 : (0 : ℝ) < (t : ℝ) := by linarith
  have ht1 : (0 : ℝ) < 1 + (t : ℝ) := by linarith
  have hdiff_eq : scheduleDiff β t = (1 + (t : ℝ)) ^ κ - (t : ℝ) ^ κ := by
    rw [scheduleDiff_def]; dsimp only [β]
    rw [show 1 + ((t - 1 : ℕ) : ℝ) = (t : ℝ) by rw [Nat.cast_sub ht, Nat.cast_one]; ring]
  refine ⟨Real.rpow_pos_of_pos ht1 κ, Real.one_le_rpow (by linarith) hκ0.le,
    hdiff_eq ▸ sub_pos.mpr (Real.rpow_lt_rpow ht0.le (by linarith) hκ0), ?_, ?_⟩
  · rw [hdiff_eq]
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ ↦ s ^ κ)
      (fun s ↦ κ * s ^ (κ - 1)) (by linarith : (t : ℝ) < 1 + (t : ℝ))
      (fun s hs ↦
        (Real.continuousAt_rpow_const s κ (Or.inl (by linarith [hs.1]))).continuousWithinAt)
      (fun s hs ↦ Real.hasDerivAt_rpow_const (Or.inl (by linarith [hs.1])))
    rw [show (1 + (t : ℝ)) - (t : ℝ) = 1 by ring, div_one] at hslope
    rw [← hslope]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos ht0 hξ.1.le (by linarith)) hκ0.le
  · rw [Real.rpow_neg ht0.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos ht0 κ) (Real.rpow_le_rpow ht0.le (by linarith) hκ0.le)

/-- Polynomial annealing rate `O(t^{-κ}) + O(t^{κ - 1})` for `β_t = (1 + t)^κ`, `κ ∈ (0, 1)`
(`thm:regularization-path`, `eq:rate-reg-path`, `main.tex:419-423`). -/
theorem thm_regularization_path_poly {m n : ℕ} [NeZero m] [NeZero n]
    (c : Matrix (Fin m) (Fin n) ℝ) {p : Fin m → ℝ} {q : Fin n → ℝ}
    (hp : InOpenSimplex p) (hq : InOpenSimplex q) {κ : ℝ} (hκ : κ ∈ Set.Ioo (0 : ℝ) 1)
    {π_reg : ℕ → Matrix (Fin m) (Fin n) ℝ}
    (hπ_in : ∀ t ≥ 1, InRowFreePolytope q (π_reg t))
    (hπ_min : ∀ t ≥ 1, ∀ π, InRowFreePolytope q π →
      regPathObj c p (scheduleDiff (fun s ↦ (1 + (s : ℝ)) ^ κ) t) ((1 + (t : ℝ)) ^ κ) (π_reg t) ≤
        regPathObj c p (scheduleDiff (fun s ↦ (1 + (s : ℝ)) ^ κ) t) ((1 + (t : ℝ)) ^ κ) π) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ t : ℕ, 1 ≤ t →
      matInner c (projectTransportPlan p q (π_reg t)) - otVal c p q ≤
        C₁ * (t : ℝ) ^ (-κ) + C₂ * (t : ℝ) ^ (κ - 1) := by
  let β : ℕ → ℝ := fun s ↦ (1 + (s : ℝ)) ^ κ
  have hlog_nn : 0 ≤ Real.log ((m : ℝ) * (n : ℝ)) := Real.log_nonneg <|
    one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr (NeZero.pos m))
      (Nat.one_le_cast.mpr (NeZero.pos n))
  let A : ℝ := 4 * supNormVec (fun i ↦ Real.log (p i)) + oscNorm c
  have hA_nn : 0 ≤ A := add_nonneg (mul_nonneg (by norm_num) (supNormVec_nonneg _))
    (oscNorm_nonneg c)
  have hC₂_nn : 0 ≤ 8 * κ * A * oscNorm c :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hκ.1.le) hA_nn) (oscNorm_nonneg c)
  refine ⟨Real.log ((m : ℝ) * (n : ℝ)), 8 * κ * A * oscNorm c, hlog_nn, hC₂_nn, fun t ht ↦ ?_⟩
  obtain ⟨hβ_pos, hβ_ge1, hα_pos, hα_le, hinv_le⟩ := scheduleDiff_poly_bounds hκ.1 hκ.2 ht
  have hmain := (thm_regularization_path c hp hq hα_pos hβ_pos (hπ_in t ht) (hπ_min t ht)).2
  have hterm1 : Real.log ((m : ℝ) * (n : ℝ)) / β t ≤
      Real.log ((m : ℝ) * (n : ℝ)) * (t : ℝ) ^ (-κ) := by
    rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hinv_le hlog_nn
  have hharm : scheduleDiff β t * β t / (scheduleDiff β t + β t) ≤ scheduleDiff β t := by
    rw [div_le_iff₀ (by linarith)]
    linarith [mul_nonneg hα_pos.le hα_pos.le]
  have hmid : 4 * supNormVec (fun i ↦ Real.log (p i)) / β t + oscNorm c ≤ A := by
    have hdiv := div_le_self (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4)
      (supNormVec_nonneg fun i ↦ Real.log (p i))) hβ_ge1
    dsimp only [A]; linarith
  have hmid_nn : 0 ≤ 4 * supNormVec (fun i ↦ Real.log (p i)) / β t + oscNorm c :=
    add_nonneg (div_nonneg (mul_nonneg (by norm_num) (supNormVec_nonneg _)) hβ_pos.le)
      (oscNorm_nonneg c)
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 : 8 * scheduleDiff β t * β t / (scheduleDiff β t + β t) ≤
      8 * (κ * (t : ℝ) ^ (κ - 1)) := by
    linarith [show 8 * scheduleDiff β t * β t / (scheduleDiff β t + β t) =
      8 * (scheduleDiff β t * β t / (scheduleDiff β t + β t)) by ring]
  have h2 := mul_le_mul_of_nonneg_right (mul_le_mul h1 hmid hmid_nn
    (mul_nonneg (by norm_num) (mul_nonneg hκ.1.le (Real.rpow_pos_of_pos ht_pos _).le)))
    (oscNorm_nonneg c)
  linarith [show 8 * (κ * (t : ℝ) ^ (κ - 1)) * A * oscNorm c =
    8 * κ * A * oscNorm c * (t : ℝ) ^ (κ - 1) by ring]

/-- Optimal `O(t^{-1/2})` rate achieved at `κ = 1/2` (`thm:regularization-path`,
`main.tex:423`). -/
theorem thm_regularization_path_poly_half {m n : ℕ} [NeZero m] [NeZero n]
    (c : Matrix (Fin m) (Fin n) ℝ) {p : Fin m → ℝ} {q : Fin n → ℝ}
    (hp : InOpenSimplex p) (hq : InOpenSimplex q)
    {π_reg : ℕ → Matrix (Fin m) (Fin n) ℝ}
    (hπ_in : ∀ t ≥ 1, InRowFreePolytope q (π_reg t))
    (hπ_min : ∀ t ≥ 1, ∀ π, InRowFreePolytope q π →
      regPathObj c p (scheduleDiff (fun s ↦ (1 + (s : ℝ)) ^ (1 / 2 : ℝ)) t)
          ((1 + (t : ℝ)) ^ (1 / 2 : ℝ)) (π_reg t) ≤
        regPathObj c p (scheduleDiff (fun s ↦ (1 + (s : ℝ)) ^ (1 / 2 : ℝ)) t)
          ((1 + (t : ℝ)) ^ (1 / 2 : ℝ)) π) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℕ, 1 ≤ t →
      matInner c (projectTransportPlan p q (π_reg t)) - otVal c p q ≤
        C * (t : ℝ) ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hbd⟩ := thm_regularization_path_poly c hp hq
    (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Set.Ioo 0 1) hπ_in hπ_min
  refine ⟨C₁ + C₂, by linarith, fun t ht ↦ ?_⟩
  have h := hbd t ht; rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num] at h; linarith

/-- Optimality of the exponent `κ = 1/2` for balancing `t^{-κ}` and `t^{κ - 1}`
(`main.tex:423`). -/
theorem max_neg_sub_one_ge_neg_half (κ : ℝ) :
    -(1 / 2 : ℝ) ≤ max (-κ) (κ - 1) ∧
      (max (-κ) (κ - 1) = -(1 / 2 : ℝ) ↔ κ = 1 / 2) := by
  refine ⟨?_, ⟨fun heq ↦ ?_, fun h ↦ by subst h; norm_num⟩⟩
  · rcases le_or_gt κ (1 / 2) with h | h
    · exact le_trans (by linarith) (le_max_left _ _)
    · exact le_trans (by linarith) (le_max_right _ _)
  · have h1 : -κ ≤ -(1 / 2 : ℝ) := heq ▸ le_max_left (-κ) (κ - 1)
    have h2 : κ - 1 ≤ -(1 / 2 : ℝ) := heq ▸ le_max_right (-κ) (κ - 1)
    linarith

/-! ### Counterexample to literal `eq:reg-path-bound` missing `* ‖c‖_osc` -/

/-- Counterexample showing that the literal inequality `eq:reg-path-bound` (`main.tex:417`)
without the trailing factor `* oscNorm c` fails on a genuine `2 × 2` optimal transport problem. -/
theorem reg_path_bound_missing_oscNorm_counterexample :
    ∃ (c : Matrix (Fin 2) (Fin 2) ℝ) (p q : Fin 2 → ℝ) (α β : ℝ)
      (π_reg : Matrix (Fin 2) (Fin 2) ℝ),
      InOpenSimplex p ∧ InOpenSimplex q ∧ 0 < α ∧ 0 < β ∧
      InRowFreePolytope q π_reg ∧
      (∀ π, InRowFreePolytope q π → regPathObj c p α β π_reg ≤ regPathObj c p α β π) ∧
      Real.log ((2 : ℝ) * (2 : ℝ)) / β +
          (8 * α * β / (α + β)) *
            (4 * supNormVec (fun i ↦ Real.log (p i)) / β + oscNorm c) <
        matInner c (projectTransportPlan p q π_reg) - otVal c p q := by
  let c : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 then 0 else if j = 0 then 200000 else 100000
  let p : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let α : ℝ := 1 / 200; let β : ℝ := 100
  have hp : InOpenSimplex p := (inOpenSimplex_def p).mpr
    ⟨fun _ ↦ by dsimp [p]; norm_num, by simp [p]⟩
  have hα : 0 < α := by dsimp [α]; norm_num
  have hβ : 0 < β := by dsimp [β]; norm_num
  obtain ⟨π_reg, ⟨hπ_in, -, hπ_min⟩, -⟩ := regPathObj_exists_unique_min c hp hp hα hβ
  refine ⟨c, p, p, α, β, π_reg, hp, hp, hα, hβ, hπ_in, hπ_min, ?_⟩
  have hlog2 : Real.log 2 < 1 :=
    (Real.log_lt_iff_lt_exp (by norm_num)).mpr (by linarith [Real.exp_one_gt_d9])
  have hlog4 : Real.log ((2 : ℝ) * (2 : ℝ)) < 2 := by
    rw [Real.log_mul (by norm_num) (by norm_num)]; linarith
  have hsup_logp : supNormVec (fun i ↦ Real.log (p i)) ≤ 1 := supNormVec_le_of_forall fun _ ↦ by
    dsimp only [p]; rw [one_div, Real.log_inv, abs_neg, abs_of_pos (Real.log_pos (by norm_num))]
    exact hlog2.le
  have hosc_le : oscNorm c ≤ 200000 := by
    rw [oscNorm_def]
    have hsup : Finset.sup' Finset.univ Finset.univ_nonempty
        (fun x : Fin 2 × Fin 2 ↦ c x.1 x.2) ≤ 200000 :=
      Finset.sup'_le _ _ fun ⟨i, j⟩ _ ↦ by
        simp only [c, Matrix.of_apply]; split_ifs <;> norm_num
    have hinf : (0 : ℝ) ≤ Finset.inf' Finset.univ Finset.univ_nonempty
        (fun x : Fin 2 × Fin 2 ↦ c x.1 x.2) :=
      Finset.le_inf' _ _ fun ⟨i, j⟩ _ ↦ by
        simp only [c, Matrix.of_apply]; split_ifs <;> norm_num
    linarith
  have hRHS : Real.log ((2 : ℝ) * (2 : ℝ)) / β + (8 * α * β / (α + β)) *
      (4 * supNormVec (fun i ↦ Real.log (p i)) / β + oscNorm c) < 9000 := by
    have hfac : 8 * α * β / (α + β) ≤ 1 / 25 := by dsimp [α, β]; norm_num
    have hinner_nn : 0 ≤ 4 * supNormVec (fun i ↦ Real.log (p i)) / β + oscNorm c :=
      add_nonneg (div_nonneg (mul_nonneg (by norm_num) (supNormVec_nonneg _)) hβ.le)
        (oscNorm_nonneg c)
    have hinner_le : 4 * supNormVec (fun i ↦ Real.log (p i)) / β + oscNorm c ≤ 200001 := by
      dsimp only [β]; linarith
    have hprod := mul_le_mul hfac hinner_le hinner_nn (by norm_num : (0 : ℝ) ≤ 1 / 25)
    have hlog_div : Real.log ((2 : ℝ) * (2 : ℝ)) / β < 2 / 100 := by
      dsimp only [β]; exact div_lt_div_of_pos_right hlog4 (by norm_num)
    linarith
  have hot_le : otVal c p p ≤ 50000 := by
    let π_opt : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 1 / 2 else 0
    have hopt_in : InTransportPolytope p p π_opt := (inTransportPolytope_def p p π_opt).mpr
      ⟨fun i j ↦ by simp only [π_opt, Matrix.of_apply]; split_ifs <;> norm_num,
       (Matrix.hasMarginals_def π_opt p p).mpr
        ⟨fun i ↦ by fin_cases i <;> simp [π_opt, p],
         fun j ↦ by fin_cases j <;> simp [π_opt, p]⟩⟩
    exact (otVal_le_matInner c hopt_in).trans (show matInner c π_opt = 50000 by
      rw [matInner_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [c, π_opt]; norm_num).le
  let π₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 / 2 else 0
  have hπ₀_in : InRowFreePolytope p π₀ := (inRowFreePolytope_def p π₀).mpr
    ⟨fun i j ↦ by simp only [π₀, Matrix.of_apply]; split_ifs <;> norm_num,
     fun j ↦ by rw [colMarginals_apply, Fin.sum_univ_two]; simp [π₀, p]⟩
  have hπ₀_obj : regPathObj c p α β π₀ < 201 := by
    rw [regPathObj_def]
    have hmat0 : matInner c π₀ = 0 := by
      rw [matInner_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]; simp [c, π₀]
    have hklv0 : klVec (rowMarginals π₀) p = Real.log 2 := by
      rw [klVec_def, Fin.sum_univ_two,
        show rowMarginals π₀ 0 =
          1 by rw [rowMarginals_apply, Fin.sum_univ_two]; simp [π₀]; norm_num,
        show rowMarginals π₀ 1 = 0 by rw [rowMarginals_apply, Fin.sum_univ_two]; simp [π₀]]
      dsimp only [p]; norm_num; ring
    have hklm0 : klMat π₀ (refPlan 2 2) ≤ Real.log ((2 : ℝ) * (2 : ℝ)) := by
      simpa only [Nat.cast_ofNat] using klMat_refPlan_le_log (hπ₀_in.inMatSimplex hp.inSimplex)
    rw [hmat0, hklv0]; dsimp only [α, β]; linarith
  have hπ_pos := regPathObj_min_pos c hp hp hα hβ hπ_in hπ_min
  have hmat_le : matInner c π_reg < 201 := by
    have h1 := hπ_min π₀ hπ₀_in; rw [regPathObj_def] at h1
    have hklv_nn := mul_nonneg (inv_pos.mpr hα).le (klVec_nonneg (fun i ↦
      (rowMarginals_apply π_reg i).symm ▸ Finset.sum_nonneg fun j _ ↦ (hπ_pos i j).le)
      (((inOpenSimplex_def p).mp hp).1))
    have hklm_nn := mul_nonneg (inv_pos.mpr hβ).le
      (klMat_nonneg (fun i j ↦ (hπ_pos i j).le) refPlan_pos)
    linarith
  have hmat_eq : matInner c π_reg = 200000 * π_reg 1 0 + 100000 * π_reg 1 1 := by
    rw [matInner_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]; simp [c]
  have hrow1 : rowMarginals π_reg 1 = π_reg 1 0 + π_reg 1 1 := by
    rw [rowMarginals_apply, Fin.sum_univ_two]
  have hr1_lt : rowMarginals π_reg 1 < 1 / 100 := by linarith [hπ_pos 1 0, hπ_pos 1 1]
  have hr_sum : rowMarginals π_reg 0 + rowMarginals π_reg 1 = 1 := by
    simpa [Fin.sum_univ_two] using
      ((inSimplex_def _).mp (hπ_in.rowMarginals_inSimplex hp.inSimplex)).2
  have hr0_gt : (99 : ℝ) / 100 < rowMarginals π_reg 0 := by linarith
  have hc0 : π_reg 0 0 + π_reg 1 0 = 1 / 2 := by
    simpa [colMarginals_apply, Fin.sum_univ_two,
      p] using ((inRowFreePolytope_def p π_reg).mp hπ_in).2 0
  have hc1 : π_reg 0 1 + π_reg 1 1 = 1 / 2 := by
    simpa [colMarginals_apply, Fin.sum_univ_two,
      p] using ((inRowFreePolytope_def p π_reg).mp hπ_in).2 1
  let a : Fin 2 → ℝ := fun i ↦ min 1 (p i / rowMarginals π_reg i)
  let π₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ a i * π_reg i j
  let b : Fin 2 → ℝ := fun j ↦ min 1 (p j / colMarginals π₁ j)
  let π₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ π₁ i j * b j
  let Δp : Fin 2 → ℝ := fun i ↦ p i - rowMarginals π₂ i
  let Δq : Fin 2 → ℝ := fun j ↦ p j - colMarginals π₂ j
  have ha0 : a 0 = (1 / 2) / rowMarginals π_reg 0 := by
    dsimp only [a, p]; exact min_eq_right ((div_le_one (by linarith)).mpr (by linarith))
  have ha1 : a 1 = 1 := by
    dsimp only [a, p]
    exact min_eq_left ((one_le_div (by linarith [hπ_pos 1 0, hπ_pos 1 1])).mpr (by linarith))
  have ha0_le : a 0 ≤ 50 / 99 := by
    rw [ha0, div_le_div_iff₀ (by linarith) (by norm_num : (0 : ℝ) < 99)]; linarith
  have ha0_pos : 0 < a 0 := by rw [ha0]; positivity
  have hcol1_0_lt : colMarginals π₁ 0 < 27 / 100 := by
    rw [colMarginals_apply, Fin.sum_univ_two]; simp only [π₁, Matrix.of_apply, ha1, one_mul]
    have h00 := mul_le_mul ha0_le (by linarith [hπ_pos 1 0] : π_reg 0 0 ≤ 1 / 2) (hπ_pos 0 0).le
      (by norm_num)
    linarith [hπ_pos 1 1]
  have hcol1_1_lt : colMarginals π₁ 1 < 27 / 100 := by
    rw [colMarginals_apply, Fin.sum_univ_two]; simp only [π₁, Matrix.of_apply, ha1, one_mul]
    have h01 := mul_le_mul ha0_le (by linarith [hπ_pos 1 1] : π_reg 0 1 ≤ 1 / 2) (hπ_pos 0 1).le
      (by norm_num)
    linarith [hπ_pos 1 0]
  have hb_eq : ∀ j : Fin 2, b j = 1 := fun j ↦ by
    have hpos : 0 < colMarginals π₁ j := by
      rw [colMarginals_apply, Fin.sum_univ_two]; simp only [π₁, Matrix.of_apply, ha1, one_mul]
      exact add_pos (mul_pos ha0_pos (hπ_pos 0 j)) (hπ_pos 1 j)
    refine min_eq_left ((one_le_div hpos).mpr ?_)
    fin_cases j
    · exact hcol1_0_lt.le.trans (by dsimp [p]; norm_num)
    · exact hcol1_1_lt.le.trans (by dsimp [p]; norm_num)
  have hπ₂_eq : π₂ = π₁ := by ext i j; simp [π₂, hb_eq j]
  have hΔp0 : Δp 0 = 0 := by
    dsimp only [Δp, p]; rw [hπ₂_eq, rowMarginals_apply, Fin.sum_univ_two]
    simp only [π₁, Matrix.of_apply, ← mul_add, ← Fin.sum_univ_two, ← rowMarginals_apply, ha0,
      div_mul_cancel₀ _ (by linarith : rowMarginals π_reg 0 ≠ 0), sub_self]
  have hΔp1_pos : 0 < Δp 1 := by
    dsimp only [Δp, p]; rw [hπ₂_eq, rowMarginals_apply, Fin.sum_univ_two]
    simp only [π₁, Matrix.of_apply, ha1, one_mul]; linarith
  have hmass_eq : l1NormVec Δp = Δp 1 := by
    rw [l1NormVec_def, Fin.sum_univ_two, hΔp0, abs_zero, zero_add, abs_of_pos hΔp1_pos]
  have hproj_10 : (23 : ℝ) / 100 < projectTransportPlan p p π_reg 1 0 := by
    rw [projectTransportPlan_apply]
    change (23 : ℝ) / 100 < π₂ 1 0 + Δp 1 * Δq 0 / l1NormVec Δp
    rw [hmass_eq, mul_div_cancel_left₀ _ hΔp1_pos.ne', hπ₂_eq]
    have : 0 ≤ π₁ 1 0 := by simp [π₁, ha1, (hπ_pos 1 0).le]
    dsimp only [Δq, p]; rw [hπ₂_eq]; linarith
  have hproj_11 : (23 : ℝ) / 100 < projectTransportPlan p p π_reg 1 1 := by
    rw [projectTransportPlan_apply]
    change (23 : ℝ) / 100 < π₂ 1 1 + Δp 1 * Δq 1 / l1NormVec Δp
    rw [hmass_eq, mul_div_cancel_left₀ _ hΔp1_pos.ne', hπ₂_eq]
    have : 0 ≤ π₁ 1 1 := by simp [π₁, ha1, (hπ_pos 1 1).le]
    dsimp only [Δq, p]; rw [hπ₂_eq]; linarith
  have hproj_cost : 69000 < matInner c (projectTransportPlan p p π_reg) := by
    rw [matInner_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [c]
    linarith
  linarith

/-- Negation of the universally quantified literal inequality `eq:reg-path-bound`
(`main.tex:417`) missing the `* oscNorm c` factor. -/
theorem not_forall_reg_path_bound_literal :
    ¬ (∀ (c : Matrix (Fin 2) (Fin 2) ℝ) (p q : Fin 2 → ℝ) (α β : ℝ)
        (π_reg : Matrix (Fin 2) (Fin 2) ℝ),
        InOpenSimplex p → InOpenSimplex q → 0 < α → 0 < β →
        InRowFreePolytope q π_reg →
        (∀ π, InRowFreePolytope q π → regPathObj c p α β π_reg ≤ regPathObj c p α β π) →
        matInner c (projectTransportPlan p q π_reg) - otVal c p q ≤
          Real.log ((2 : ℝ) * (2 : ℝ)) / β +
            (8 * α * β / (α + β)) *
              (4 * supNormVec (fun i ↦ Real.log (p i)) / β + oscNorm c)) := by
  intro hall
  obtain ⟨c, p, q, α, β, π_reg, hp, hq, hα, hβ, hπ_in, hπ_min, hlt⟩ :=
    reg_path_bound_missing_oscNorm_counterexample
  exact not_le_of_gt hlt (hall c p q α β π_reg hp hq hα hβ hπ_in hπ_min)

/-- Joint non-vacuity witness for `onlinePath_exists`, `regPathObj_exists_unique_min`,
`prop_onl_vs_reg`, and `thm_regularization_path_poly` on a non-degenerate `2 × 2` problem. -/
theorem regPath_nonvacuity :
    let c : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 2, 4]
    let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let q : Fin 2 → ℝ := ![2 / 3, 1 / 3]
    let κ : ℝ := 1 / 2
    let β : ℕ → ℝ := fun t ↦ (1 + (t : ℝ)) ^ κ
    InOpenSimplex p ∧ InOpenSimplex q ∧ κ ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∃ (π_onl π_reg : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (C₁ C₂ : ℝ),
        0 ≤ C₁ ∧ 0 ≤ C₂ ∧
        (∀ t ≥ 1,
          InGibbsCone (β t) c (π_onl t) ∧ InRowFreePolytope q (π_onl t) ∧
          InRowFreePolytope q (π_reg t) ∧
          l1NormVec (fun i ↦ rowMarginals (π_onl t) i - rowMarginals (π_reg t) i) ≤
            Real.sqrt (2 * scheduleDiff β t * Real.log ((2 : ℝ) * (2 : ℝ)) / β t) ∧
          matInner c (projectTransportPlan p q (π_reg t)) - otVal c p q ≤
            C₁ * (t : ℝ) ^ (-κ) + C₂ * (t : ℝ) ^ (κ - 1)) := by
  intro c p q κ β
  have hp : InOpenSimplex p := (inOpenSimplex_def p).mpr
    ⟨fun i ↦ by fin_cases i <;> norm_num [p], by simp [Fin.sum_univ_two, p]; norm_num⟩
  have hq : InOpenSimplex q := (inOpenSimplex_def q).mpr
    ⟨fun j ↦ by fin_cases j <;> norm_num [q], by simp [Fin.sum_univ_two, q]; norm_num⟩
  have hκ : κ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hαβ : ∀ t ≥ 1, 0 < scheduleDiff β t ∧ 0 < β t := fun t ht ↦ by
    have hbd := scheduleDiff_poly_bounds hκ.1 hκ.2 ht
    exact ⟨hbd.2.2.1, hbd.1⟩
  choose π_onl hπ_onl using fun t : ℕ ↦
    onlinePath_exists c hp hq (scheduleDiff β (max t 1)) (β (max t 1))
  choose π_reg hπ_reg _ using fun t : ℕ ↦
    regPathObj_exists_unique_min c hp hq (hαβ (max t 1) (le_max_right t 1)).1
      (hαβ (max t 1) (le_max_right t 1)).2
  have honl_spec : ∀ t ≥ 1, InGibbsCone (β t) c (π_onl t) ∧ InRowFreePolytope q (π_onl t) ∧
      ∀ γ, InGibbsCone (β t) c γ → InRowFreePolytope q γ →
        omdStepObj c p (scheduleDiff β t) (π_onl t) ≤ omdStepObj c p (scheduleDiff β t) γ :=
    fun t ht ↦ by
      have h := hπ_onl t; rw [max_eq_left ht] at h; exact h
  have hreg_spec : ∀ t ≥ 1, InRowFreePolytope q (π_reg t) ∧
      ∀ γ, InRowFreePolytope q γ →
        regPathObj c p (scheduleDiff β t) (β t) (π_reg t) ≤
          regPathObj c p (scheduleDiff β t) (β t) γ :=
    fun t ht ↦ by
      have h := hπ_reg t; rw [max_eq_left ht] at h; exact ⟨h.1, h.2.2⟩
  obtain ⟨C₁, C₂, hC₁, hC₂, hpoly⟩ := thm_regularization_path_poly c hp hq hκ
    (fun t ht ↦ (hreg_spec t ht).1) (fun t ht ↦ (hreg_spec t ht).2)
  refine ⟨hp, hq, hκ, π_onl, π_reg, C₁, C₂, hC₁, hC₂, fun t ht ↦ ?_⟩
  have honl := honl_spec t ht; have hreg := hreg_spec t ht
  exact ⟨honl.1, honl.2.1, hreg.1,
    prop_onl_vs_reg c hp hq (hαβ t ht).1 (hαβ t ht).2 honl.2.1 honl.2.2 hreg.1 hreg.2,
    hpoly t ht⟩

end Papers.arxiv_2408_11620
