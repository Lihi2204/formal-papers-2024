module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Eleutério, R. Vilela Mendes,
   "Brownian and fractional polymers with self-repulsion", arXiv:2408.11503 (v1),
   https://arxiv.org/abs/2408.11503v1, DOI: https://doi.org/10.1063/5.0234625. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Core Definitions for Brownian and Fractional Polymers with Self-Repulsion (`arXiv:2408.11503v1`)

Defines the discrete-time Gaussian polymer model of Eleutério and Vilela Mendes,
*"Brownian and fractional polymers with self-repulsion"* (`arXiv:2408.11503v1`, Sections 2–4),
together with same-file API lemmas and quadratic-form positivity results.

## Main declarations

- `molchanConst`, `molchanKernel`, `discreteMolchanKernel`, `brownianDiscreteKernel` —
  Molchan normalization constant (Eq. `(1.3c)`), continuous Molchan kernel (Eq. `(1.3b)`),
  midpoint-discretized kernel, and Brownian indicator kernel (Eq. `(1.2b)`).
- `PolymerConfig`, `monomerPos`, `InteractionPair` — `L`-monomer `n`-dimensional configuration
  space `EuclideanSpace ℝ (Fin L × Fin n)`, monomer positions, and ordered monomer pairs.
- `pairMatrix`, `endToEndMatrix` — interaction matrices `A_{α,α'}` (Eq. `(GF4)`) and end-to-end
  matrix `B`.
- `gaussianPotential`, `gaussianGibbsFactor`, `stepGibbsFactor` — Gaussian repulsive potential
  (Eq. `(3.4)`), Gaussian Gibbs factor (Eq. `(3.2)`), and step Gibbs factor
  (Eqs. `(3.1a)`, `(SF1)`).
- `polymerPartition`, `avgSqLength`, `gaussianPartition`, `gaussianAvgSqLength`,
  `stepPartition`, `stepAvgSqLength` — partition functions and average squared end-to-end
  lengths for general potentials (Eqs. `(2.7)`–`(2.8)`), Gaussian factors (Eqs. `(GF0)`–`(GF0a)`),
  and step factors (Eq. `(SF2)`).
- `inner_pairMatrix_eq_norm_sq`, `inner_endToEndMatrix_eq_norm_sq`,
  `posDef_one_add_two_mul_sq_sum_pairMatrix` — quadratic-form identities and positive
  definiteness of `I + 2 β^2 ∑_{e ∈ S} A_e`.

## Source correspondence

- `Poly_repul_F.tex`: Eqs. `(1.2b)`, `(1.3b)`–`(1.3c)`,
  `(2.1)`–`(2.3)`, `(2.7)`–`(2.8)`, `(3.1a)`, `(3.4)`, `(3.2)`, `(GF0)`–`(GF0a)`, `(GF4)`,
  `(SF1)`–`(SF2)`.

## Formalization Notes

- In `Poly_repul_F.tex:486,488`, the midpoint-discretized Molchan kernel replaces
  `α - (i - 1/2) = α - i + 1/2` and `u - (i - 1/2) = u - i + 1/2` with `α - i - 1/2` and
  `u - i - 1/2`. `discreteMolchanKernel` uses the midpoint `s_i = i + 1/2` (0-indexed).
-/

namespace Papers.arxiv_2408_11503

open scoped InnerProductSpace Real
open MeasureTheory

public section

/-- Normalization constant `c_H` in the Molchan representation of fractional Brownian motion
(Eq. `(1.3c)`). -/
noncomputable def molchanConst (H : ℝ) : ℝ :=
  Real.sqrt (2 * H * Real.Gamma (3 / 2 - H) /
    (Real.Gamma (H + 1 / 2) * Real.Gamma (2 - 2 * H)))

theorem molchanConst_def (H : ℝ) :
    molchanConst H = Real.sqrt (2 * H * Real.Gamma (3 / 2 - H) /
      (Real.Gamma (H + 1 / 2) * Real.Gamma (2 - 2 * H))) := by
  rfl

lemma molchanConst_nonneg (H : ℝ) : 0 ≤ molchanConst H := by
  rw [molchanConst_def]
  exact Real.sqrt_nonneg _

lemma molchanConst_half : molchanConst (1 / 2) = 1 := by
  rw [molchanConst_def]
  have h1 : (2 : ℝ) * (1 / 2) = 1 := by norm_num
  have h2 : (3 / 2 : ℝ) - 1 / 2 = 1 := by norm_num
  have h3 : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  have h4 : (2 : ℝ) - 1 = 1 := by norm_num
  rw [h1, h2, h3, h4, Real.Gamma_one]
  norm_num

@[simp]
lemma molchanConst_inv_two : molchanConst 2⁻¹ = 1 := by
  simpa only [one_div] using molchanConst_half

/-- Continuous Molchan kernel `M_t^{(H)}(s)` for `0 < s < t` (Eq. `(1.3b)`), extended by `0`
outside `0 < s < t`. -/
noncomputable def molchanKernel (H t s : ℝ) : ℝ :=
  if 0 < s ∧ s < t then
    molchanConst H * ((t / s) ^ (H - 1 / 2) * (t - s) ^ (H - 1 / 2) -
      (H - 1 / 2) * s ^ (1 / 2 - H) *
        ∫ u in s..t, u ^ (H - 3 / 2) * (u - s) ^ (H - 1 / 2))
  else 0

theorem molchanKernel_def (H t s : ℝ) :
    molchanKernel H t s = if 0 < s ∧ s < t then
      molchanConst H * ((t / s) ^ (H - 1 / 2) * (t - s) ^ (H - 1 / 2) -
        (H - 1 / 2) * s ^ (1 / 2 - H) *
          ∫ u in s..t, u ^ (H - 3 / 2) * (u - s) ^ (H - 1 / 2))
    else 0 := by
  rfl

@[simp]
lemma molchanKernel_of_not_mem {H t s : ℝ} (h : ¬ (0 < s ∧ s < t)) :
    molchanKernel H t s = 0 := by
  rw [molchanKernel_def]
  simp [h]

lemma molchanKernel_half (t s : ℝ) :
    molchanKernel (1 / 2) t s = if 0 < s ∧ s < t then 1 else 0 := by
  rw [molchanKernel_def]
  split_ifs with h
  · simp
  · rfl

@[simp]
lemma molchanKernel_inv_two (t s : ℝ) :
    molchanKernel 2⁻¹ t s = if 0 < s ∧ s < t then 1 else 0 := by
  simpa only [one_div] using molchanKernel_half t s

/-- Discrete Brownian step kernel `χ_{[0, α]}(i)` (Eq. `(1.2b)`), equal to `1` for `i < α`
(0-indexed monomer `i + 1 ≤ α`) and `0` otherwise. -/
def brownianDiscreteKernel (α i : ℕ) : ℝ :=
  if i < α then 1 else 0

theorem brownianDiscreteKernel_def (α i : ℕ) :
    brownianDiscreteKernel α i = if i < α then 1 else 0 := by
  rfl

@[simp]
lemma brownianDiscreteKernel_of_lt {α i : ℕ} (h : i < α) :
    brownianDiscreteKernel α i = 1 := by
  rw [brownianDiscreteKernel_def]
  simp [h]

@[simp]
lemma brownianDiscreteKernel_of_ge {α i : ℕ} (h : α ≤ i) :
    brownianDiscreteKernel α i = 0 := by
  rw [brownianDiscreteKernel_def]
  simp [not_lt.mpr h]

/-- Midpoint-discretized Molchan kernel `M_α^{(H)}(i)` for 0-indexed step `i < α`, evaluated at the
interval midpoint `s_i = i + 1/2`. -/
noncomputable def discreteMolchanKernel (H : ℝ) (α i : ℕ) : ℝ :=
  if i < α then molchanKernel H (α : ℝ) ((i : ℝ) + 1 / 2) else 0

theorem discreteMolchanKernel_def (H : ℝ) (α i : ℕ) :
    discreteMolchanKernel H α i =
      if i < α then molchanKernel H (α : ℝ) ((i : ℝ) + 1 / 2) else 0 := by
  rfl

@[simp]
lemma discreteMolchanKernel_of_ge {H : ℝ} {α i : ℕ} (h : α ≤ i) :
    discreteMolchanKernel H α i = 0 := by
  rw [discreteMolchanKernel_def]
  simp [not_lt.mpr h]

lemma discreteMolchanKernel_half (α i : ℕ) :
    discreteMolchanKernel (1 / 2) α i = brownianDiscreteKernel α i := by
  rw [discreteMolchanKernel_def, brownianDiscreteKernel_def]
  split_ifs with h
  · rw [molchanKernel_half, ite_eq_left_iff]
    intro hnot
    exfalso
    apply hnot
    refine ⟨by positivity, ?_⟩
    have hi : (i : ℝ) + 1 ≤ (α : ℝ) := by exact_mod_cast h
    linarith
  · rfl

@[simp]
lemma discreteMolchanKernel_inv_two (α i : ℕ) :
    discreteMolchanKernel 2⁻¹ α i = brownianDiscreteKernel α i := by
  simpa only [one_div] using discreteMolchanKernel_half α i

/-- Euclidean configuration space `(ℝ^n)^L` for an `L`-monomer polymer in `ℝ^n`. -/
abbrev PolymerConfig (L n : ℕ) : Type :=
  EuclideanSpace ℝ (Fin L × Fin n)

/-- Spatial position `⟨y | M_{α+1}^{(H)}⟩ ∈ ℝ^n` of monomer `α` (`0 ≤ α < L`) under discrete
fractional/Brownian evolution with Hurst parameter `H`. -/
noncomputable def monomerPos (H : ℝ) {L n : ℕ} (y : PolymerConfig L n) (α : Fin L) :
    EuclideanSpace ℝ (Fin n) :=
  (WithLp.equiv 2 (Fin n → ℝ)).symm fun j ↦
    ∑ i : Fin L, discreteMolchanKernel H (α.1 + 1) i.1 * y (i, j)

@[simp]
lemma monomerPos_apply (H : ℝ) {L n : ℕ} (y : PolymerConfig L n) (α : Fin L) (j : Fin n) :
    monomerPos H y α j = ∑ i : Fin L, discreteMolchanKernel H (α.1 + 1) i.1 * y (i, j) := by
  rfl

lemma continuous_monomerPos (H : ℝ) (L n : ℕ) (α : Fin L) :
    Continuous (fun y : PolymerConfig L n ↦ monomerPos H y α) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ ?_)
  fun_prop

lemma measurable_monomerPos (H : ℝ) (L n : ℕ) (α : Fin L) :
    Measurable (fun y : PolymerConfig L n ↦ monomerPos H y α) :=
  (continuous_monomerPos H L n α).measurable

/-- Ordered pairs `(α, α')` of distinct monomer indices `α < α'` in `Fin L`. -/
abbrev InteractionPair (L : ℕ) : Type :=
  {p : Fin L × Fin L // p.1 < p.2}

private lemma sum_range_pred_sub (L : ℕ) :
    ∑ x ∈ Finset.range L, (L - 1 - x) = L * (L - 1) / 2 := by
  induction L with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hsub : m + 1 - 1 - m = 0 := by omega
    rw [hsub, add_zero]
    have hshift : ∑ x ∈ Finset.range m, (m + 1 - 1 - x) =
        ∑ x ∈ Finset.range m, (m - 1 - x) + m := by
      have hterm : ∀ x ∈ Finset.range m, m + 1 - 1 - x = (m - 1 - x) + 1 := by
        intro x hx
        rw [Finset.mem_range] at hx
        omega
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_range, smul_eq_mul, mul_one]
    rw [hshift, ih]
    cases m with
    | zero => simp
    | succ k =>
      have hk1 : (k + 1) * (k + 1 - 1) = k * (k + 1) := by
        change (k + 1) * k = k * (k + 1)
        ring
      have hk2 : (k + 1 + 1) * (k + 1 + 1 - 1) = k * (k + 1) + (k + 1) * 2 := by
        change (k + 2) * (k + 1) = k * (k + 1) + (k + 1) * 2
        ring
      rw [hk1, hk2, Nat.add_mul_div_right _ _ (by norm_num : 0 < 2)]

/-- The number of ordered monomer interaction pairs in an `L`-monomer chain is `L(L - 1)/2`. -/
theorem card_interactionPair (L : ℕ) :
    Fintype.card (InteractionPair L) = L * (L - 1) / 2 := by
  rw [Fintype.card_subtype]
  have hfilter : (Finset.univ.filter fun p : Fin L × Fin L ↦ p.1 < p.2).card =
      ∑ a : Fin L, (Finset.univ.filter fun b : Fin L ↦ a < b).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun p _ ↦ ⟨p.1, p.2⟩) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp [hp]
    · intro p₁ _ p₂ _ h
      cases p₁; cases p₂; cases h; rfl
    · intro s hs
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hs
      exact ⟨(s.1, s.2), by simp [hs], rfl⟩
  have hrow : ∀ a : Fin L, (Finset.univ.filter fun b : Fin L ↦ a < b).card = L - 1 - a.1 := by
    intro a
    have hbij : (Finset.univ.filter fun b : Fin L ↦ a < b).card =
        (Finset.Ioo a.1 L).card := by
      refine Finset.card_bij (fun b _ ↦ b.1) ?_ ?_ ?_
      · intro b hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
        exact Finset.mem_Ioo.mpr ⟨hb, b.2⟩
      · intro b₁ _ b₂ _ h
        exact Fin.ext h
      · intro k hk
        rcases Finset.mem_Ioo.mp hk with ⟨hk1, hk2⟩
        refine ⟨⟨k, hk2⟩, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hk1
    rw [hbij, Nat.card_Ioo]
    omega
  rw [hfilter]
  simp_rw [hrow]
  rw [Fin.sum_univ_eq_sum_range]
  exact sum_range_pred_sub L

/-- Difference weight `M_{α+1}^{(H)}(k) - M_{α'+1}^{(H)}(k)` for an ordered pair `e = (α, α')`. -/
noncomputable def pairWeight (H : ℝ) (L : ℕ) (e : InteractionPair L) (k : Fin L) : ℝ :=
  discreteMolchanKernel H (e.1.1.1 + 1) k.1 - discreteMolchanKernel H (e.1.2.1 + 1) k.1

theorem pairWeight_def (H : ℝ) (L : ℕ) (e : InteractionPair L) (k : Fin L) :
    pairWeight H L e k =
      discreteMolchanKernel H (e.1.1.1 + 1) k.1 -
        discreteMolchanKernel H (e.1.2.1 + 1) k.1 := by
  rfl

/-- Pairwise interaction matrix `A_{α,α'}` on `Fin L × Fin n` (Eq. `(GF4)`). -/
noncomputable def pairMatrix (H : ℝ) (L n : ℕ) (e : InteractionPair L) :
    Matrix (Fin L × Fin n) (Fin L × Fin n) ℝ :=
  fun p q ↦ if p.2 = q.2 then pairWeight H L e p.1 * pairWeight H L e q.1 else 0

@[simp]
lemma pairMatrix_apply (H : ℝ) (L n : ℕ) (e : InteractionPair L) (p q : Fin L × Fin n) :
    pairMatrix H L n e p q =
      if p.2 = q.2 then pairWeight H L e p.1 * pairWeight H L e q.1 else 0 := by
  rfl

/-- End-to-end quadratic-form matrix `B` on `Fin L × Fin n` (`Poly_repul_F.tex:619-620`). -/
noncomputable def endToEndMatrix (H : ℝ) (L n : ℕ) :
    Matrix (Fin L × Fin n) (Fin L × Fin n) ℝ :=
  fun p q ↦ if p.2 = q.2 then
    discreteMolchanKernel H L p.1.1 * discreteMolchanKernel H L q.1.1 else 0

@[simp]
lemma endToEndMatrix_apply (H : ℝ) (L n : ℕ) (p q : Fin L × Fin n) :
    endToEndMatrix H L n p q =
      if p.2 = q.2 then
        discreteMolchanKernel H L p.1.1 * discreteMolchanKernel H L q.1.1 else 0 := by
  rfl

lemma isHermitian_pairMatrix (H : ℝ) (L n : ℕ) (e : InteractionPair L) :
    (pairMatrix H L n e).IsHermitian := by
  ext p q
  simp only [Matrix.conjTranspose_apply, star_trivial, pairMatrix_apply]
  split_ifs with h1 h2 h2
  · exact mul_comm _ _
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · rfl

lemma isHermitian_endToEndMatrix (H : ℝ) (L n : ℕ) :
    (endToEndMatrix H L n).IsHermitian := by
  ext p q
  simp only [Matrix.conjTranspose_apply, star_trivial, endToEndMatrix_apply]
  split_ifs with h1 h2 h2
  · exact mul_comm _ _
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · rfl

private lemma toEuclideanLin_apply_coord {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (y : EuclideanSpace ℝ ι) (p : ι) :
    (Matrix.toEuclideanLin M y) p = ∑ q : ι, M p q * y q := by
  rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
  rfl

/-- Quadratic form of `pairMatrix` equals the squared Euclidean separation
`‖⟨y | M_{α+1}^{(H)}⟩ - ⟨y | M_{α'+1}^{(H)}⟩‖^2` (`Poly_repul_F.tex:570`). -/
theorem inner_pairMatrix_eq_norm_sq (H : ℝ) {L n : ℕ} (e : InteractionPair L)
    (y : PolymerConfig L n) :
    ⟪y, Matrix.toEuclideanLin (pairMatrix H L n e) y⟫_ℝ =
      ‖monomerPos H y e.1.1 - monomerPos H y e.1.2‖ ^ 2 := by
  rw [PiLp.inner_apply, EuclideanSpace.norm_sq_eq]
  simp_rw [toEuclideanLin_apply_coord, RCLike.inner_apply, conj_trivial, Fintype.sum_prod_type,
    pairMatrix_apply, Real.norm_eq_abs, sq_abs]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h1 : ∀ i : Fin L,
      ∑ k : Fin L, ∑ m : Fin n,
        (if j = m then pairWeight H L e i * pairWeight H L e k else 0) * y (k, m) =
      pairWeight H L e i * ∑ k : Fin L, pairWeight H L e k * y (k, j) := by
    intro i
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  simp_rw [h1]
  have h2 : ∑ i : Fin L,
        (pairWeight H L e i * ∑ k : Fin L, pairWeight H L e k * y (k, j)) * y (i, j) =
      (∑ i : Fin L, pairWeight H L e i * y (i, j)) ^ 2 := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [h2]
  congr 1
  simp only [PiLp.sub_apply, monomerPos_apply, pairWeight_def, sub_mul, Finset.sum_sub_distrib]

/-- Quadratic form of `endToEndMatrix` equals the squared end-to-end norm
`‖⟨y | M_L^{(H)}⟩‖^2` (`Poly_repul_F.tex:619-620`). -/
theorem inner_endToEndMatrix_eq_norm_sq (H : ℝ) {L n : ℕ} (hL : 0 < L)
    (y : PolymerConfig L n) :
    ⟪y, Matrix.toEuclideanLin (endToEndMatrix H L n) y⟫_ℝ =
      ‖monomerPos H y ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩‖ ^ 2 := by
  rw [PiLp.inner_apply, EuclideanSpace.norm_sq_eq]
  simp_rw [toEuclideanLin_apply_coord, RCLike.inner_apply, conj_trivial, Fintype.sum_prod_type,
    endToEndMatrix_apply, Real.norm_eq_abs, sq_abs]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h1 : ∀ i : Fin L,
      ∑ k : Fin L, ∑ m : Fin n,
        (if j = m then discreteMolchanKernel H L i.1 * discreteMolchanKernel H L k.1 else 0) *
          y (k, m) =
      discreteMolchanKernel H L i.1 * ∑ k : Fin L, discreteMolchanKernel H L k.1 * y (k, j) := by
    intro i
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  simp_rw [h1]
  have h2 : ∑ i : Fin L,
        (discreteMolchanKernel H L i.1 *
          ∑ k : Fin L, discreteMolchanKernel H L k.1 * y (k, j)) * y (i, j) =
      (∑ i : Fin L, discreteMolchanKernel H L i.1 * y (i, j)) ^ 2 := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [h2]
  congr 1
  have hLsub : L - 1 + 1 = L := Nat.sub_add_cancel hL
  simp only [monomerPos_apply, hLsub]

lemma posSemidef_pairMatrix (H : ℝ) (L n : ℕ) (e : InteractionPair L) :
    (pairMatrix H L n e).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_pairMatrix H L n e, fun x ↦ ?_⟩
  let y : PolymerConfig L n := (WithLp.equiv 2 (Fin L × Fin n → ℝ)).symm x
  have hinner : star x ⬝ᵥ (pairMatrix H L n e).mulVec x =
      ⟪y, Matrix.toEuclideanLin (pairMatrix H L n e) y⟫_ℝ := by
    rw [PiLp.inner_apply]
    simp_rw [toEuclideanLin_apply_coord, RCLike.inner_apply, conj_trivial]
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    change x p * ∑ q, pairMatrix H L n e p q * x q =
      (∑ q, pairMatrix H L n e p q * x q) * x p
    ring
  rw [hinner, inner_pairMatrix_eq_norm_sq]
  positivity

lemma posSemidef_endToEndMatrix (H : ℝ) (L n : ℕ) :
    (endToEndMatrix H L n).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_endToEndMatrix H L n, fun x ↦ ?_⟩
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp [dotProduct]
  · let y : PolymerConfig L n := (WithLp.equiv 2 (Fin L × Fin n → ℝ)).symm x
    have hinner : star x ⬝ᵥ (endToEndMatrix H L n).mulVec x =
        ⟪y, Matrix.toEuclideanLin (endToEndMatrix H L n) y⟫_ℝ := by
      rw [PiLp.inner_apply]
      simp_rw [toEuclideanLin_apply_coord, RCLike.inner_apply, conj_trivial]
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      change x p * ∑ q, endToEndMatrix H L n p q * x q =
        (∑ q, endToEndMatrix H L n p q * x q) * x p
      ring
    rw [hinner, inner_endToEndMatrix_eq_norm_sq H hL]
    positivity

open scoped ComplexOrder in
/-- For every subset `S` of interaction pairs and every `β : ℝ`, `I + 2 β^2 ∑_{e ∈ S} A_e` is
symmetric positive definite (`Poly_repul_F.tex:604-615`). -/
theorem posDef_one_add_two_mul_sq_sum_pairMatrix (H β : ℝ) (L n : ℕ)
    (S : Finset (InteractionPair L)) :
    (1 + (2 * β ^ 2) • ∑ e ∈ S, pairMatrix H L n e).PosDef := by
  have hsum : (∑ e ∈ S, pairMatrix H L n e).PosSemidef := by
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact Matrix.PosSemidef.zero
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (posSemidef_pairMatrix H L n a).add ih
  have hsmul : ((2 * β ^ 2) • ∑ e ∈ S, pairMatrix H L n e).PosSemidef :=
    hsum.smul (by positivity)
  exact Matrix.PosDef.one.add_posSemidef hsmul

/-- Repulsive potential `ϕ_β(r) = log (1 / (1 - exp(-β^2 r^2)))` for the Gaussian Gibbs factor
(Eq. `(3.4)`). -/
noncomputable def gaussianPotential (β r : ℝ) : ℝ :=
  Real.log (1 / (1 - Real.exp (-β ^ 2 * r ^ 2)))

theorem gaussianPotential_def (β r : ℝ) :
    gaussianPotential β r = Real.log (1 / (1 - Real.exp (-β ^ 2 * r ^ 2))) := by
  rfl

/-- Gaussian Gibbs factor `1 - exp(-β^2 ‖x‖^2)` (Eq. `(3.2)`). -/
noncomputable def gaussianGibbsFactor (β : ℝ) {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  1 - Real.exp (-β ^ 2 * ‖x‖ ^ 2)

theorem gaussianGibbsFactor_def (β : ℝ) {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    gaussianGibbsFactor β x = 1 - Real.exp (-β ^ 2 * ‖x‖ ^ 2) := by
  rfl

lemma gaussianGibbsFactor_nonneg (β : ℝ) {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ gaussianGibbsFactor β x := by
  rw [gaussianGibbsFactor_def, sub_nonneg, Real.exp_le_one_iff]
  nlinarith [sq_nonneg β, sq_nonneg ‖x‖]

lemma gaussianGibbsFactor_le_one (β : ℝ) {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    gaussianGibbsFactor β x ≤ 1 := by
  rw [gaussianGibbsFactor_def]
  linarith [Real.exp_pos (-β ^ 2 * ‖x‖ ^ 2)]

lemma gaussianGibbsFactor_eq_exp_neg_gaussianPotential {β : ℝ} (hβ : β ≠ 0) {n : ℕ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    gaussianGibbsFactor β x = Real.exp (-gaussianPotential β ‖x‖) := by
  rw [gaussianGibbsFactor_def, gaussianPotential_def]
  have hpos : 0 < 1 - Real.exp (-β ^ 2 * ‖x‖ ^ 2) := by
    rw [sub_pos, Real.exp_lt_one_iff]
    have hx' : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hβ' : 0 < β ^ 2 := sq_pos_of_ne_zero hβ
    nlinarith [sq_pos_of_pos hx']
  rw [one_div, Real.log_inv, neg_neg, Real.exp_log hpos]

/-- Step Gibbs factor `θ(‖x‖^2 - ε^2)` equal to `1` when `ε^2 < ‖x‖^2` and `0` otherwise
(Eqs. `(3.1a)`, `(SF1)`). -/
noncomputable def stepGibbsFactor (ε : ℝ) {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if ε ^ 2 < ‖x‖ ^ 2 then 1 else 0

theorem stepGibbsFactor_def (ε : ℝ) {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    stepGibbsFactor ε x = if ε ^ 2 < ‖x‖ ^ 2 then 1 else 0 := by
  rfl

lemma stepGibbsFactor_nonneg (ε : ℝ) {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ stepGibbsFactor ε x := by
  rw [stepGibbsFactor_def]
  split_ifs <;> norm_num

lemma stepGibbsFactor_le_one (ε : ℝ) {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    stepGibbsFactor ε x ≤ 1 := by
  rw [stepGibbsFactor_def]
  split_ifs <;> norm_num

/-- Product of pairwise Gibbs weights `∏_{α' > α} exp(-Φ(‖⟨y|M_α⟩ - ⟨y|M_{α'}⟩‖))`
(Eq. `(2.1)`). -/
noncomputable def generalGibbsWeight (H : ℝ) (L n : ℕ) (Φ : ℝ → ℝ)
    (y : PolymerConfig L n) : ℝ :=
  ∏ e : InteractionPair L, Real.exp (-Φ ‖monomerPos H y e.1.1 - monomerPos H y e.1.2‖)

theorem generalGibbsWeight_def (H : ℝ) (L n : ℕ) (Φ : ℝ → ℝ) (y : PolymerConfig L n) :
    generalGibbsWeight H L n Φ y =
      ∏ e : InteractionPair L, Real.exp (-Φ ‖monomerPos H y e.1.1 - monomerPos H y e.1.2‖) := by
  rfl

/-- Partition function `Z` for a general radial pair potential `Φ` (Eq. `(2.8)`). -/
noncomputable def polymerPartition (H : ℝ) (L n : ℕ) (Φ : ℝ → ℝ) : ℝ :=
  ∫ y : PolymerConfig L n, Real.exp (-(1 / 2 : ℝ) * ‖y‖ ^ 2) * generalGibbsWeight H L n Φ y

theorem polymerPartition_def (H : ℝ) (L n : ℕ) (Φ : ℝ → ℝ) :
    polymerPartition H L n Φ =
      ∫ y : PolymerConfig L n,
        Real.exp (-(1 / 2 : ℝ) * ‖y‖ ^ 2) * generalGibbsWeight H L n Φ y := by
  rfl

/-- Average squared end-to-end length `𝔼[x^2(L)]` for a general potential `Φ` (Eq. `(2.7)`). -/
noncomputable def avgSqLength (H : ℝ) (L n : ℕ) (Φ : ℝ → ℝ) : ℝ :=
  if hL : 0 < L then
    (∫ y : PolymerConfig L n,
      Real.exp (-(1 / 2 : ℝ) * ‖y‖ ^ 2) *
        ‖monomerPos H y ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩‖ ^ 2 *
        generalGibbsWeight H L n Φ y) /
      polymerPartition H L n Φ
  else 0

theorem avgSqLength_def (H : ℝ) (L n : ℕ) (Φ : ℝ → ℝ) :
    avgSqLength H L n Φ = if hL : 0 < L then
      (∫ y : PolymerConfig L n,
        Real.exp (-(1 / 2 : ℝ) * ‖y‖ ^ 2) *
          ‖monomerPos H y ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩‖ ^ 2 *
          generalGibbsWeight H L n Φ y) /
        polymerPartition H L n Φ
    else 0 := by
  rfl

/-- Product of Gaussian Gibbs factors `∏_{α' > α} (1 - exp(-β^2 ‖⟨y|M_α⟩ - ⟨y|M_{α'}⟩‖^2))`
(Eq. `(GF0)`). -/
noncomputable def gaussianGibbsWeight (H β : ℝ) (L n : ℕ) (y : PolymerConfig L n) : ℝ :=
  ∏ e : InteractionPair L, gaussianGibbsFactor β (monomerPos H y e.1.1 - monomerPos H y e.1.2)

theorem gaussianGibbsWeight_def (H β : ℝ) (L n : ℕ) (y : PolymerConfig L n) :
    gaussianGibbsWeight H β L n y =
      ∏ e : InteractionPair L,
        gaussianGibbsFactor β (monomerPos H y e.1.1 - monomerPos H y e.1.2) := by
  rfl

/-- Partition function `Z_G` for the Gaussian Gibbs factor (Eq. `(GF0a)`). -/
noncomputable def gaussianPartition (H β : ℝ) (L n : ℕ) : ℝ :=
  ∫ y : PolymerConfig L n, Real.exp (-(1 / 2 : ℝ) * ‖y‖ ^ 2) * gaussianGibbsWeight H β L n y

theorem gaussianPartition_def (H β : ℝ) (L n : ℕ) :
    gaussianPartition H β L n =
      ∫ y : PolymerConfig L n,
        Real.exp (-(1 / 2 : ℝ) * ‖y‖ ^ 2) * gaussianGibbsWeight H β L n y := by
  rfl

/-- Average squared end-to-end length `𝔼[x^2(L)]_G` for the Gaussian Gibbs factor
(Eq. `(GF0)`). -/
noncomputable def gaussianAvgSqLength (H β : ℝ) (L n : ℕ) : ℝ :=
  if hL : 0 < L then
    (∫ y : PolymerConfig L n,
      Real.exp (-(1 / 2 : ℝ) * ‖y‖ ^ 2) *
        ‖monomerPos H y ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩‖ ^ 2 *
        gaussianGibbsWeight H β L n y) /
      gaussianPartition H β L n
  else 0

theorem gaussianAvgSqLength_def (H β : ℝ) (L n : ℕ) :
    gaussianAvgSqLength H β L n = if hL : 0 < L then
      (∫ y : PolymerConfig L n,
        Real.exp (-(1 / 2 : ℝ) * ‖y‖ ^ 2) *
          ‖monomerPos H y ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩‖ ^ 2 *
          gaussianGibbsWeight H β L n y) /
        gaussianPartition H β L n
    else 0 := by
  rfl

/-- Product of step Gibbs factors `∏_{α' > α} θ(‖⟨y|M_α⟩ - ⟨y|M_{α'}⟩‖^2 - ε^2)`
(Eq. `(SF2)`). -/
noncomputable def stepGibbsWeight (H ε : ℝ) (L n : ℕ) (y : PolymerConfig L n) : ℝ :=
  ∏ e : InteractionPair L, stepGibbsFactor ε (monomerPos H y e.1.1 - monomerPos H y e.1.2)

theorem stepGibbsWeight_def (H ε : ℝ) (L n : ℕ) (y : PolymerConfig L n) :
    stepGibbsWeight H ε L n y =
      ∏ e : InteractionPair L, stepGibbsFactor ε (monomerPos H y e.1.1 - monomerPos H y e.1.2) := by
  rfl

/-- Partition function `ℤ` for the step Gibbs factor (`Poly_repul_F.tex:647-654`). -/
noncomputable def stepPartition (H ε : ℝ) (L n : ℕ) : ℝ :=
  ∫ y : PolymerConfig L n, Real.exp (-(1 / 2 : ℝ) * ‖y‖ ^ 2) * stepGibbsWeight H ε L n y

theorem stepPartition_def (H ε : ℝ) (L n : ℕ) :
    stepPartition H ε L n =
      ∫ y : PolymerConfig L n, Real.exp (-(1 / 2 : ℝ) * ‖y‖ ^ 2) * stepGibbsWeight H ε L n y := by
  rfl

/-- Average squared end-to-end length `𝔼[x^2(L)]_S` for the step Gibbs factor (Eq. `(SF2)`). -/
noncomputable def stepAvgSqLength (H ε : ℝ) (L n : ℕ) : ℝ :=
  if hL : 0 < L then
    (∫ y : PolymerConfig L n,
      Real.exp (-(1 / 2 : ℝ) * ‖y‖ ^ 2) *
        ‖monomerPos H y ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩‖ ^ 2 *
        stepGibbsWeight H ε L n y) /
      stepPartition H ε L n
  else 0

theorem stepAvgSqLength_def (H ε : ℝ) (L n : ℕ) :
    stepAvgSqLength H ε L n = if hL : 0 < L then
      (∫ y : PolymerConfig L n,
        Real.exp (-(1 / 2 : ℝ) * ‖y‖ ^ 2) *
          ‖monomerPos H y ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩‖ ^ 2 *
          stepGibbsWeight H ε L n y) /
        stepPartition H ε L n
    else 0 := by
  rfl

end

end Papers.arxiv_2408_11503
