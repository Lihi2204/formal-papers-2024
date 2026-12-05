module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wonjun Lee, Hyukjoon Kwon, Gil Young Cho,
   "Fast pseudothermalization", arXiv:2411.03974, https://arxiv.org/abs/2411.03974. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_03974.Defs
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Haar `t`-Copy Moment Identity and Symmetric Subspace Projector (`arXiv:2411.03974`)

This module proves Section V (**Theorem 7**, lines 399–423) of Wonjun Lee, Hyukjoon Kwon, and
Gil Young Cho, *Fast pseudothermalization* (`arXiv:2411.03974`), unconditionally under standard
Lean axioms (with zero external megatheorems):

1. **Symmetric subspace projector `symProj`** and exact **Haar `t`-copy moment identity**:
   `\rho_{\mathrm{Haar}}(n, t) = \binom{2^n + t - 1}{t}^{-1} \Pi_{\mathrm{sym}}`,
   derived from `MeasureTheory.Measure.toSphere` via polar/Cartesian Gaussian integration.
2. **Aaronson et al. (2024) Theorem 2.1**: explicit non-asymptotic trace-distance bound
   `\mathrm{TD}(\sigma_{n,k,t}, \rho_{\mathrm{Haar}}(n, t)) \le t^2 / 2^k + t^2 / 2^n`,
   yielding `Negligible` trace distance whenever `k = \omega(\log n)` and `t = \mathrm{poly}(n)`.
3. **Theorem 7 (Section V)**: if `\rho_n = (1 - p_{\mathrm{fail}}(n)) \sigma_n +
   p_{\mathrm{fail}}(n) \sigma_{E,n}` with `p_{\mathrm{fail}}` negligible, then
   `\mathrm{TD}(\rho_n, \rho_{\mathrm{Haar}}(n, t_n))` is negligible.
-/

public section

namespace Papers.arxiv_2411_03974

open scoped BigOperators NNReal ENNReal ComplexOrder Matrix Topology
open Filter MeasureTheory Set

/-! ### Symmetric Subspace Projector `symProj` -/

/-- Multiplicity of `a` in a tuple `x : Fin t → ι`. -/
def tupleMult {ι : Type*} [DecidableEq ι] {t : ℕ} (x : Fin t → ι) (a : ι) : ℕ :=
  (Finset.univ.filter fun r : Fin t => x r = a).card

/-- Evaluation of `tupleMult` as the cardinality of the fiber `{r | x r = a}`. -/
theorem tupleMult_eq_card_filter {ι : Type*} [DecidableEq ι] {t : ℕ}
    (x : Fin t → ι) (a : ι) :
    tupleMult x a = (Finset.univ.filter fun r : Fin t => x r = a).card := by
  rfl

private theorem tupleMult_comp_perm {ι : Type*} [DecidableEq ι] {t : ℕ} (x : Fin t → ι)
    (π : Equiv.Perm (Fin t)) (a : ι) :
    tupleMult (x ∘ π) a = tupleMult x a := by
  unfold tupleMult
  refine Finset.card_bij (fun r _ => π r) ?_ ?_ ?_
  · intro r hr
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩
  · intro r₁ _ r₂ _ h
    exact π.injective h
  · intro r hr
    exact ⟨π.symm r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      simpa [Function.comp] using (Finset.mem_filter.mp hr).2⟩, π.apply_symm_apply r⟩

/-- Product over a tuple grouped by multiplicities of values. -/
theorem prod_fiberwise_tupleMult {ι M : Type*} [Fintype ι] [DecidableEq ι] [CommMonoid M]
    {t : ℕ} (x : Fin t → ι) (f : ι → M) :
    (∏ r : Fin t, f (x r)) = ∏ a : ι, (f a) ^ (tupleMult x a) := by
  rw [← Finset.prod_fiberwise (Finset.univ : Finset (Fin t)) x (fun r => f (x r))]
  refine Finset.prod_congr rfl fun a _ => ?_
  have hc : ∀ r ∈ Finset.univ.filter (fun r : Fin t => x r = a), f (x r) = f a :=
    fun r hr => by rw [(Finset.mem_filter.mp hr).2]
  rw [Finset.prod_congr rfl hc, Finset.prod_const]; rfl

/-- Sum of multiplicities of a `t`-tuple equals `t`. -/
theorem sum_tupleMult {ι : Type*} [Fintype ι] [DecidableEq ι] {t : ℕ}
    (x : Fin t → ι) : ∑ a : ι, tupleMult x a = t := by
  classical
  have h1 : ∑ a : ι, (Finset.univ.filter fun r : Fin t => x r = a).card =
      (Finset.univ : Finset (Fin t)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext r
      simp
    · intro a _ b _ hab
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro r hra hrb
      exact hab ((Finset.mem_filter.mp hra).2.symm.trans (Finset.mem_filter.mp hrb).2)
  simpa [tupleMult] using h1

private theorem card_perm_comp_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {t : ℕ}
    (x y : Fin t → ι) :
    (Finset.univ.filter fun π : Equiv.Perm (Fin t) => x ∘ π = y).card =
      if tupleMult x = tupleMult y then ∏ a : ι, (tupleMult x a).factorial else 0 := by
  classical
  by_cases hmult : tupleMult x = tupleMult y
  · rw [ite_eq_left_iff.mpr fun h => absurd hmult h]
    let fiberX (a : ι) : Finset (Fin t) := Finset.univ.filter fun r => x r = a
    let fiberY (a : ι) : Finset (Fin t) := Finset.univ.filter fun r => y r = a
    have hcard_eq : ∀ a : ι, (fiberX a).card = (fiberY a).card := fun a => congrFun hmult a
    have hcast_symm : ∀ (e : ∀ a : ι, fiberY a ≃ fiberX a) {a₁ a₂ : ι} (ha : a₁ = a₂)
        (r : Fin t) (hr₁ : r ∈ fiberX a₁) (hr₂ : r ∈ fiberX a₂),
        ((e a₁).symm ⟨r, hr₁⟩).1 = ((e a₂).symm ⟨r, hr₂⟩).1 := by
      intro e a₁ a₂ ha r hr₁ hr₂; subst ha; rfl
    have hcast_apply : ∀ (e : ∀ a : ι, fiberY a ≃ fiberX a) {a₁ a₂ : ι} (ha : a₁ = a₂)
        (r : Fin t) (hr₁ : r ∈ fiberY a₁) (hr₂ : r ∈ fiberY a₂),
        (e a₁ ⟨r, hr₁⟩).1 = (e a₂ ⟨r, hr₂⟩).1 := by
      intro e a₁ a₂ ha r hr₁ hr₂; subst ha; rfl
    have hbij : Fintype.card {π : Equiv.Perm (Fin t) // x ∘ π = y} =
        Fintype.card (∀ a : ι, fiberY a ≃ fiberX a) := by
      refine Fintype.card_congr
        { toFun := fun ⟨π, hπ⟩ a =>
            { toFun := fun ⟨r, hr⟩ =>
                ⟨π r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                  have h1 := congrFun hπ r
                  have h2 := (Finset.mem_filter.mp hr).2
                  simpa [Function.comp, h2] using h1⟩⟩
              invFun := fun ⟨r, hr⟩ =>
                ⟨π.symm r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                  have h1 := congrFun hπ (π.symm r)
                  have h2 := (Finset.mem_filter.mp hr).2
                  simpa [Function.comp, h2] using h1.symm⟩⟩
              left_inv := fun ⟨r, _⟩ => Subtype.ext (π.symm_apply_apply r)
              right_inv := fun ⟨r, _⟩ => Subtype.ext (π.apply_symm_apply r) }
          invFun := fun e =>
            let f : Fin t → Fin t := fun r =>
              (e (y r) ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩).1
            let g : Fin t → Fin t := fun r =>
              ((e (x r)).symm ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩).1
            have hfx : ∀ r, x (f r) = y r := fun r =>
              (Finset.mem_filter.mp
                (e (y r) ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩).2).2
            have hgy : ∀ r, y (g r) = x r := fun r =>
              (Finset.mem_filter.mp
                ((e (x r)).symm ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩).2).2
            ⟨{ toFun := f
               invFun := g
               left_inv := fun r => by
                 dsimp only [f, g]
                 rw [hcast_symm e (hfx r) (f r)
                   (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
                   (e (y r) ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩).2]
                 exact congrArg Subtype.val ((e (y r)).symm_apply_apply
                   ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩)
               right_inv := fun r => by
                 dsimp only [f, g]
                 rw [hcast_apply e (hgy r) (g r)
                   (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
                   ((e (x r)).symm ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩).2]
                 exact congrArg Subtype.val ((e (x r)).apply_symm_apply
                   ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩) },
             funext hfx⟩
          left_inv := fun ⟨π, hπ⟩ => by
            apply Subtype.ext
            ext r
            rfl
          right_inv := fun e => by
            funext a
            ext ⟨r, hr⟩
            have hyr : y r = a := (Finset.mem_filter.mp hr).2
            subst hyr
            rfl }
    rw [← Fintype.card_coe]
    have hcoe : Fintype.card (Finset.univ.filter fun π : Equiv.Perm (Fin t) => x ∘ π = y) =
        Fintype.card {π : Equiv.Perm (Fin t) // x ∘ π = y} :=
      Fintype.card_congr
        { toFun := fun ⟨π, hπ⟩ => ⟨π, (Finset.mem_filter.mp hπ).2⟩
          invFun := fun ⟨π, hπ⟩ => ⟨π, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hπ⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [hcoe, hbij, Fintype.card_pi]
    refine Finset.prod_congr rfl fun a _ => ?_
    have hca : Fintype.card (fiberY a) = Fintype.card (fiberX a) := by
      rw [Fintype.card_coe, Fintype.card_coe, hcard_eq a]
    have heq : fiberY a ≃ fiberX a := Fintype.equivOfCardEq hca
    calc
      Fintype.card (fiberY a ≃ fiberX a) = Fintype.card (Equiv.Perm (fiberX a)) :=
        Fintype.card_congr (Equiv.equivCongr heq (Equiv.refl _))
      _ = (Fintype.card (fiberX a)).factorial := Fintype.card_perm
      _ = (tupleMult x a).factorial := by rw [Fintype.card_coe]; rfl
  · simp only [hmult, ↓reduceIte]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro π _ hπ
    exact hmult (funext fun a => by rw [← hπ, tupleMult_comp_perm])

/-- The orthogonal projector `\Pi_{\mathrm{sym}}` onto the symmetric subspace of
`(\mathbb{C}^\iota)^{\otimes t}`: average over all `t!` permutation matrices. -/
noncomputable def symProj (ι : Type*) [DecidableEq ι] (t : ℕ) :
    Matrix (Fin t → ι) (Fin t → ι) ℂ :=
  ((Nat.factorial t : ℂ)⁻¹) •
    ∑ π : Equiv.Perm (Fin t), Matrix.of fun x y : Fin t → ι =>
      if x ∘ π = y then (1 : ℂ) else 0

theorem symProj_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (t : ℕ)
    (x y : Fin t → ι) :
    symProj ι t x y =
      if tupleMult x = tupleMult y then
        ((Nat.factorial t : ℂ)⁻¹) * ∏ a : ι, ((tupleMult x a).factorial : ℂ)
      else 0 := by
  simp only [symProj, Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply, smul_eq_mul]
  have hsum : (∑ π : Equiv.Perm (Fin t), if x ∘ π = y then (1 : ℂ) else 0) =
      ((Finset.univ.filter fun π : Equiv.Perm (Fin t) => x ∘ π = y).card : ℂ) := by
    rw [Finset.sum_boole]
  rw [hsum, card_perm_comp_eq]
  split_ifs
  · push_cast; rfl
  · simp

theorem symProj_isHermitian (ι : Type*) [DecidableEq ι] (t : ℕ) :
    (symProj ι t).IsHermitian := by
  ext x y
  simp only [symProj, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.sum_apply,
    Matrix.of_apply, smul_eq_mul, star_mul', star_inv₀, star_natCast, star_sum]
  congr 1
  refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin t))) _ _ fun π => ?_
  have hiff : y ∘ ⇑π = x ↔ x ∘ ⇑π.symm = y := by
    constructor
    · intro h; funext r; rw [← h]; simp
    · intro h; funext r; rw [← h]; simp
  by_cases h : y ∘ ⇑π = x
  · simp [h, hiff.mp h]
  · simp [h, mt hiff.mpr h]

theorem symProj_mul_symProj (ι : Type*) [Fintype ι] [DecidableEq ι] (t : ℕ) :
    symProj ι t * symProj ι t = symProj ι t := by
  let P (π : Equiv.Perm (Fin t)) : Matrix (Fin t → ι) (Fin t → ι) ℂ :=
    Matrix.of fun x y => if x ∘ π = y then 1 else 0
  have hPmul : ∀ π σ : Equiv.Perm (Fin t), P π * P σ = P (π * σ) := by
    intro π σ
    ext x y
    simp only [P, Matrix.mul_apply, Matrix.of_apply]
    have h1 : ∀ z : Fin t → ι,
        (if x ∘ π = z then (1 : ℂ) else 0) * (if z ∘ σ = y then 1 else 0) =
          if z = x ∘ π then (if (x ∘ π) ∘ σ = y then 1 else 0) else 0 := by
      intro z
      by_cases hz : z = x ∘ π
      · subst hz; simp
      · have hne : x ∘ π ≠ z := Ne.symm hz
        simp [hz, hne]
    simp only [h1, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rfl
  have hsum : (∑ π : Equiv.Perm (Fin t), P π) * (∑ σ : Equiv.Perm (Fin t), P σ) =
      (Nat.factorial t : ℂ) • ∑ τ : Equiv.Perm (Fin t), P τ := by
    rw [Finset.sum_mul]
    have hinner : ∀ π : Equiv.Perm (Fin t),
        P π * (∑ σ : Equiv.Perm (Fin t), P σ) = ∑ τ : Equiv.Perm (Fin t), P τ := by
      intro π
      rw [Finset.mul_sum]
      simp_rw [hPmul]
      exact Fintype.sum_equiv (Equiv.mulLeft π) _ _ fun _ => rfl
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℂ]
  have hfac : (Nat.factorial t : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero t)
  change ((Nat.factorial t : ℂ)⁻¹ • ∑ π : Equiv.Perm (Fin t), P π) *
      ((Nat.factorial t : ℂ)⁻¹ • ∑ σ : Equiv.Perm (Fin t), P σ) =
      ((Nat.factorial t : ℂ)⁻¹ • ∑ π : Equiv.Perm (Fin t), P π)
  rw [Matrix.smul_mul, Matrix.mul_smul, hsum, smul_smul, smul_smul]
  congr 1
  field_simp [hfac]

theorem symProj_posSemidef (ι : Type*) [Finite ι] [DecidableEq ι] (t : ℕ) :
    (symProj ι t).PosSemidef := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have heq : (symProj ι t)ᴴ * symProj ι t = symProj ι t := by
    rw [(symProj_isHermitian ι t).eq, symProj_mul_symProj]
  exact heq ▸ Matrix.posSemidef_conjTranspose_mul_self (symProj ι t)

/-! ### Gaussian & Radial Integration for the Haar Moment Identity -/

private theorem integrableOn_pow_mul_exp_neg_sq (m : ℕ) :
    IntegrableOn (fun r : ℝ => r ^ m * Real.exp (-r ^ 2)) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_sq (b := 1) (by norm_num) (s := (m : ℝ))
    (by linarith [Nat.cast_nonneg (α := ℝ) m])
  refine h.congr_fun (fun r hr => ?_) measurableSet_Ioi
  simp only [Real.rpow_natCast, neg_mul, one_mul]

private theorem tendsto_pow_mul_exp_neg_sq_atTop (m : ℕ) :
    Tendsto (fun r : ℝ => r ^ m * Real.exp (-r ^ 2)) atTop (𝓝 0) := by
  have h := (rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg (b := 1) (by norm_num)
    (m : ℝ)).tendsto_div_nhds_zero
  have hexp0 : Tendsto (fun r : ℝ => Real.exp (-(1 / 2 : ℝ) * r)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ => -(1 / 2 : ℝ) * r) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by norm_num) tendsto_id
    exact Real.tendsto_exp_atBot.comp h1
  have hmul : Tendsto (fun r : ℝ =>
      ((r ^ (m : ℝ) * Real.exp (-1 * r ^ 2)) / Real.exp (-(1 / 2 : ℝ) * r)) *
        Real.exp (-(1 / 2 : ℝ) * r)) atTop (𝓝 (0 * 0)) := h.mul hexp0
  rw [zero_mul] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
  have hne : Real.exp (-(1 / 2 : ℝ) * r) ≠ 0 := (Real.exp_pos _).ne'
  rw [div_mul_cancel₀ _ hne, Real.rpow_natCast, neg_one_mul]

/-- Exact odd-power Gaussian radial integral:
`\int_0^\infty r^{2k + 1} e^{-r^2}\,dr = k! / 2`. -/
private theorem integral_Ioi_pow_mul_exp_neg_sq (k : ℕ) :
    ∫ r in Ioi (0 : ℝ), r ^ (2 * k + 1) * Real.exp (-r ^ 2) = (Nat.factorial k : ℝ) / 2 := by
  induction k with
  | zero =>
    have hderiv : ∀ r ∈ Ici (0 : ℝ),
        HasDerivAt (fun x : ℝ => -(1 / 2 : ℝ) * Real.exp (-x ^ 2))
          (r ^ (2 * 0 + 1) * Real.exp (-r ^ 2)) r := by
      intro r _
      have h1 : HasDerivAt (fun x : ℝ => -x ^ 2) (-(2 * r)) r := by
        simpa [neg_one_mul, pow_one] using (hasDerivAt_pow 2 r).const_mul (-1 : ℝ)
      have h2 := (Real.hasDerivAt_exp (-r ^ 2)).comp r h1
      have h3 := h2.const_mul (-(1 / 2 : ℝ))
      have hfn : (fun y : ℝ => -(1 / 2 : ℝ) * (Real.exp ∘ fun x : ℝ => -x ^ 2) y) =
          (fun x : ℝ => -(1 / 2 : ℝ) * Real.exp (-x ^ 2)) := rfl
      rw [hfn] at h3
      convert h3 using 1
      ring
    have htend : Tendsto (fun x : ℝ => -(1 / 2 : ℝ) * Real.exp (-x ^ 2)) atTop (𝓝 0) := by
      have h0 := tendsto_pow_mul_exp_neg_sq_atTop 0
      simpa using h0.const_mul (-(1 / 2 : ℝ))
    have hint := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv
      (fun r hr => mul_nonneg (pow_nonneg hr.out.le _) (Real.exp_pos _).le) htend
    simpa [Nat.factorial] using hint
  | succ k ih =>
    have hderiv : ∀ r ∈ Ici (0 : ℝ),
        HasDerivAt (fun x : ℝ => -(1 / 2 : ℝ) * x ^ (2 * k + 2) * Real.exp (-x ^ 2))
          (r ^ (2 * (k + 1) + 1) * Real.exp (-r ^ 2) -
            ((k + 1 : ℕ) : ℝ) * (r ^ (2 * k + 1) * Real.exp (-r ^ 2))) r := by
      intro r _
      have h1 : HasDerivAt (fun x : ℝ => -(1 / 2 : ℝ) * x ^ (2 * k + 2))
          (-(1 / 2 : ℝ) * ((2 * k + 2 : ℕ) * r ^ (2 * k + 1))) r := by
        simpa [Nat.add_sub_cancel] using (hasDerivAt_pow (2 * k + 2) r).const_mul (-(1 / 2 : ℝ))
      have h2 : HasDerivAt (fun x : ℝ => Real.exp (-x ^ 2))
          (Real.exp (-r ^ 2) * -(2 * r)) r := by
        have hsq : HasDerivAt (fun x : ℝ => -x ^ 2) (-(2 * r)) r := by
          simpa [neg_one_mul, pow_one] using (hasDerivAt_pow 2 r).const_mul (-1 : ℝ)
        exact (Real.hasDerivAt_exp (-r ^ 2)).comp r hsq
      convert h1.mul h2 using 1
      push_cast
      have hpow : r ^ (2 * (k + 1) + 1) = r ^ (2 * k + 2) * r := by
        rw [show 2 * (k + 1) + 1 = (2 * k + 2) + 1 by omega, pow_succ]
      rw [hpow]
      ring
    have hint1 := integrableOn_pow_mul_exp_neg_sq (2 * (k + 1) + 1)
    have hint2 := (integrableOn_pow_mul_exp_neg_sq (2 * k + 1)).const_mul ((k + 1 : ℕ) : ℝ)
    have htend : Tendsto (fun x : ℝ => -(1 / 2 : ℝ) * x ^ (2 * k + 2) * Real.exp (-x ^ 2))
        atTop (𝓝 0) := by
      have h0 := (tendsto_pow_mul_exp_neg_sq_atTop (2 * k + 2)).const_mul (-(1 / 2 : ℝ))
      simpa [mul_assoc] using h0
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (hint1.sub hint2) htend
    rw [integral_sub hint1 hint2, integral_const_mul, ih] at hftc
    simp only [zero_pow (by omega : 2 * k + 2 ≠ 0), mul_zero, zero_mul, sub_zero] at hftc
    rw [Nat.factorial_succ]
    push_cast at hftc ⊢
    linarith

private theorem integral_complex_ofReal {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : α → ℝ) : ∫ x, (f x : ℂ) ∂μ = ((∫ x, f x ∂μ : ℝ) : ℂ) :=
  integral_ofReal

/-- One-dimensional complex Gaussian moment:
`\int_{\mathbb{C}} e^{-|w|^2} w^a \overline{w}^b \, dw` vanishes for `a ≠ b`. -/
private theorem complex_gaussian_moment_eq_zero {a b : ℕ} (hab : a ≠ b) :
    ∫ w : ℂ, (Real.exp (-‖w‖ ^ 2) : ℂ) * w ^ a * (star w) ^ b ∂volume = 0 := by
  have hsub_ne : ((a : ℝ) - (b : ℝ)) ≠ 0 := by
    intro h; exact hab (Nat.cast_injective (sub_eq_zero.mp h))
  let θ : ℝ := Real.pi / ((a : ℝ) - (b : ℝ))
  let c : ℂ := Complex.exp (Complex.I * (θ : ℂ))
  have hc_norm : ‖c‖ = 1 := by simp [c]
  have hc_star : star c = c⁻¹ := by
    rw [Complex.star_def]
    exact eq_inv_of_mul_eq_one_right (by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hc_norm]; norm_num)
  let rot : ℂ ≃ₗᵢ[ℝ] ℂ :=
    { toFun := fun w => c * w
      invFun := fun w => c⁻¹ * w
      left_inv := fun w => by
        dsimp only
        rw [← mul_assoc, inv_mul_cancel₀ (by intro h; simp [h] at hc_norm), one_mul]
      right_inv := fun w => by
        dsimp only
        rw [← mul_assoc, mul_inv_cancel₀ (by intro h; simp [h] at hc_norm), one_mul]
      map_add' := fun x y => mul_add c x y
      map_smul' := fun r x => by simp only [Complex.real_smul, RingHom.id_apply]; ring
      norm_map' := fun w => by change ‖c * w‖ = ‖w‖; rw [norm_mul, hc_norm, one_mul] }
  have hmp : MeasurePreserving rot volume volume := rot.measurePreserving
  have hpow_c : c ^ a * (star c) ^ b = -1 := by
    rw [hc_star, ← zpow_natCast c a, inv_pow, ← zpow_natCast c b, ← zpow_neg,
      ← zpow_add₀ (by intro h; simp [h] at hc_norm)]
    have hexp : ∀ k : ℤ, c ^ k = Complex.exp (Complex.I * ((k : ℝ) * θ : ℂ)) := fun k => by
      simp only [c, ← Complex.exp_int_mul]; congr 1; push_cast; ring
    rw [hexp ((a : ℤ) + -(b : ℤ))]
    have harg : ((((a : ℤ) + -(b : ℤ) : ℤ) : ℝ) * θ) = Real.pi := by
      push_cast; dsimp only [θ]
      rw [show ((a : ℝ) + -(b : ℝ)) = (a : ℝ) - (b : ℝ) by ring, mul_div_cancel₀ _ hsub_ne]
    rw [show ((((a : ℤ) + -(b : ℤ) : ℤ) : ℝ) * θ : ℂ) = (Real.pi : ℂ) by exact_mod_cast harg,
      mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I]
  have hchg : (∫ w : ℂ, (Real.exp (-‖w‖ ^ 2) : ℂ) * w ^ a * (star w) ^ b ∂volume) =
      ∫ w : ℂ, (Real.exp (-‖rot w‖ ^ 2) : ℂ) * (rot w) ^ a * (star (rot w)) ^ b ∂volume :=
    (hmp.integral_comp' (f := rot.toHomeomorph.toMeasurableEquiv)
      (g := fun w => (Real.exp (-‖w‖ ^ 2) : ℂ) * w ^ a * (star w) ^ b)).symm
  have hneg : (∫ w : ℂ, (Real.exp (-‖rot w‖ ^ 2) : ℂ) * (rot w) ^ a * (star (rot w)) ^ b ∂volume) =
      -(∫ w : ℂ, (Real.exp (-‖w‖ ^ 2) : ℂ) * w ^ a * (star w) ^ b ∂volume) := by
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    dsimp only
    rw [rot.norm_map w]
    change (Real.exp (-‖w‖ ^ 2) : ℂ) * (c * w) ^ a * (star (c * w)) ^ b =
      -((Real.exp (-‖w‖ ^ 2) : ℂ) * w ^ a * (star w) ^ b)
    rw [mul_pow, star_mul', mul_pow]
    calc
      (Real.exp (-‖w‖ ^ 2) : ℂ) * (c ^ a * w ^ a) * ((star c) ^ b * (star w) ^ b)
        = (c ^ a * (star c) ^ b) * ((Real.exp (-‖w‖ ^ 2) : ℂ) * w ^ a * (star w) ^ b) := by ring
      _ = -((Real.exp (-‖w‖ ^ 2) : ℂ) * w ^ a * (star w) ^ b) := by rw [hpow_c]; ring
  rw [hneg] at hchg
  have h2 : (2 : ℂ) * (∫ w : ℂ, (Real.exp (-‖w‖ ^ 2) : ℂ) * w ^ a * (star w) ^ b ∂volume) = 0 := by
    linear_combination hchg
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- Diagonal 1D complex Gaussian moment ratio:
`\int_{\mathbb{C}} e^{-|w|^2} |w|^{2a} dw = a! \cdot \int_{\mathbb{C}} e^{-|w|^2} dw`. -/
private theorem complex_gaussian_moment_diag (a : ℕ) :
    (∫ w : ℂ, (Real.exp (-‖w‖ ^ 2) : ℂ) * w ^ a * (star w) ^ a ∂volume) =
      (a.factorial : ℂ) * (∫ w : ℂ, (Real.exp (-‖w‖ ^ 2) : ℂ) ∂volume) := by
  have hreal_lhs : (∫ w : ℂ, (Real.exp (-‖w‖ ^ 2) : ℂ) * w ^ a * (star w) ^ a ∂volume) =
      ((∫ w : ℂ, Real.exp (-‖w‖ ^ 2) * ‖w‖ ^ (2 * a) ∂volume : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    dsimp only
    have hmul : w ^ a * (star w) ^ a = ((‖w‖ ^ (2 * a) : ℝ) : ℂ) := by
      rw [← mul_pow, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        ← Complex.ofReal_pow, ← pow_mul, mul_comm 2 a]
    rw [mul_assoc, hmul, Complex.ofReal_mul]
  rw [hreal_lhs, integral_complex_ofReal, ← Complex.ofReal_natCast, ← Complex.ofReal_mul]
  congr 1
  have h1 := integral_fun_norm_addHaar (volume : Measure ℂ)
    (fun r : ℝ => Real.exp (-r ^ 2) * r ^ (2 * a))
  have h0 := integral_fun_norm_addHaar (volume : Measure ℂ)
    (fun r : ℝ => Real.exp (-r ^ 2))
  simp only [Complex.finrank_real_complex, show (2 : ℕ) - 1 = 1 from rfl, pow_one, smul_eq_mul,
    nsmul_eq_mul] at h1 h0
  have hint1 : (∫ r in Ioi (0 : ℝ), r * (Real.exp (-r ^ 2) * r ^ (2 * a))) =
      (a.factorial : ℝ) / 2 := by
    have hcongr : (fun r : ℝ => r * (Real.exp (-r ^ 2) * r ^ (2 * a))) =
        (fun r : ℝ => r ^ (2 * a + 1) * Real.exp (-r ^ 2)) := by
      funext r; rw [pow_succ]; ring
    rw [hcongr, integral_Ioi_pow_mul_exp_neg_sq a]
  have hint0 : (∫ r in Ioi (0 : ℝ), r * Real.exp (-r ^ 2)) = 1 / 2 := by
    have hcongr : (fun r : ℝ => r * Real.exp (-r ^ 2)) =
        (fun r : ℝ => r ^ (2 * 0 + 1) * Real.exp (-r ^ 2)) := by
      funext r; simp
    rw [hcongr, integral_Ioi_pow_mul_exp_neg_sq 0]
    norm_num [Nat.factorial]
  rw [h1, h0, hint1, hint0]
  ring

private theorem complex_gaussian_integral_pos :
    0 < ∫ w : ℂ, Real.exp (-‖w‖ ^ 2) ∂volume := by
  have h0 := integral_fun_norm_addHaar (volume : Measure ℂ) (fun r : ℝ => Real.exp (-r ^ 2))
  simp only [Complex.finrank_real_complex, show (2 : ℕ) - 1 = 1 from rfl, pow_one, smul_eq_mul,
    nsmul_eq_mul] at h0
  have hint0 : (∫ r in Ioi (0 : ℝ), r * Real.exp (-r ^ 2)) = 1 / 2 := by
    have hcongr : (fun r : ℝ => r * Real.exp (-r ^ 2)) =
        (fun r : ℝ => r ^ (2 * 0 + 1) * Real.exp (-r ^ 2)) := by
      funext r; simp
    rw [hcongr, integral_Ioi_pow_mul_exp_neg_sq 0]
    norm_num [Nat.factorial]
  rw [h0, hint0]
  have hball : 0 < (volume : Measure ℂ).real (Metric.ball (0 : ℂ) 1) := by
    rw [Measure.real]
    exact ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : ℂ) zero_lt_one).ne'
      (measure_ball_lt_top.ne)
  positivity

private theorem haarStateMeasure_eq_of_isAddHaarMeasure (n : ℕ)
    (ν : Measure (Cslib.Quantum.Qubits n)) [ν.IsAddHaarMeasure] :
    haarStateMeasure n = (ν.toSphere Set.univ)⁻¹ • ν.toSphere := by
  let c : ℝ≥0 := Measure.addHaarScalarFactor (volume : Measure (Cslib.Quantum.Qubits n)) ν
  have hc_pos : 0 < c := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure volume ν
  have hvol : (volume : Measure (Cslib.Quantum.Qubits n)) = c • ν :=
    Measure.isAddLeftInvariant_eq_smul volume ν
  have hsph : (volume : Measure (Cslib.Quantum.Qubits n)).toSphere = c • ν.toSphere := by
    ext s hs
    rw [Measure.toSphere_apply' (volume : Measure (Cslib.Quantum.Qubits n)) hs,
      smul_apply, Measure.toSphere_apply' ν hs, hvol, smul_apply,
      ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul, smul_eq_mul]
    ring
  have hc_ne0 : (c : ℝ≥0∞) ≠ 0 := by exact_mod_cast hc_pos.ne'
  have hc_netop : (c : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  ext s _
  rw [haarStateMeasure_apply, hsph, smul_apply, smul_apply, smul_apply,
    ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    ENNReal.mul_inv (Or.inl hc_ne0) (Or.inl hc_netop)]
  rw [mul_comm ((c : ℝ≥0∞)⁻¹), mul_assoc, ← mul_assoc ((c : ℝ≥0∞)⁻¹) (c : ℝ≥0∞),
    ENNReal.inv_mul_cancel hc_ne0 hc_netop, one_mul]

private theorem isAddHaarMeasure_map_toLp (n : ℕ) :
    (Measure.map (WithLp.toLp 2 : ((Fin n → Bool) → ℂ) → Cslib.Quantum.Qubits n)
      (volume : Measure ((Fin n → Bool) → ℂ))).IsAddHaarMeasure := by
  let e : ((Fin n → Bool) → ℂ) ≃L[ℝ] Cslib.Quantum.Qubits n :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n → Bool => ℂ)).symm
  have hmap : Measure.map (WithLp.toLp 2 : ((Fin n → Bool) → ℂ) → Cslib.Quantum.Qubits n)
      (volume : Measure ((Fin n → Bool) → ℂ)) = Measure.map e volume := rfl
  rw [hmap]
  exact e.isAddHaarMeasure_map volume

private theorem finrank_real_qubits (n : ℕ) :
    Module.finrank ℝ (Cslib.Quantum.Qubits n) = 2 * 2 ^ n := by
  let e : Cslib.Quantum.Qubits n ≃ₗ[ℝ] ((Fin n → Bool) → ℂ) :=
    WithLp.linearEquiv 2 ℝ ((Fin n → Bool) → ℂ)
  rw [e.finrank_eq, Module.finrank_pi_fintype]
  simp [Complex.finrank_real_complex, Fintype.card_bool, Fintype.card_fin]
  ring

/-- **Haar `t`-copy moment identity** (proved unconditionally under standard Lean axioms):
`\rho_{\mathrm{Haar}}(n, t) = \binom{2^n + t - 1}{t}^{-1} \Pi_{\mathrm{sym}}`. -/
theorem haarEnsembleDensity_eq_symProj (n t : ℕ) :
    haarEnsembleDensity n t =
      ((Nat.choose (2 ^ n + t - 1) t : ℂ)⁻¹) • symProj (Fin n → Bool) t := by
  let ι := Fin n → Bool
  let E := Cslib.Quantum.Qubits n
  let d : ℕ := 2 ^ n
  have hd_pos : 0 < d := Nat.two_pow_pos n
  have hcard_ι : Fintype.card ι = d := by
    simp [ι, d, Fintype.card_bool, Fintype.card_fin]
  have hdimE : Module.finrank ℝ E = 2 * d := finrank_real_qubits n
  have : Nontrivial E := by
    refine ⟨⟨WithLp.toLp 2 (fun _ => (1 : ℂ)), 0, fun h => ?_⟩⟩
    have h0 := congrFun (congrArg WithLp.ofLp h) (fun _ => false)
    exact one_ne_zero h0
  let ν : Measure E := Measure.map (WithLp.toLp 2) (volume : Measure (ι → ℂ))
  have : ν.IsAddHaarMeasure := isAddHaarMeasure_map_toLp n
  have hmeas_eq : haarStateMeasure n = (ν.toSphere Set.univ)⁻¹ • ν.toSphere :=
    haarStateMeasure_eq_of_isAddHaarMeasure n ν
  have hsph_ne0 : ν.toSphere Set.univ ≠ 0 := by
    intro h0
    exact (Measure.toSphere_ne_zero (μ := ν)) (Measure.measure_univ_eq_zero.mp h0)
  have hsph_netop : ν.toSphere Set.univ ≠ ⊤ := measure_ne_top _ _
  have hsph_pos : 0 < ν.toSphere.real Set.univ := ENNReal.toReal_pos hsph_ne0 hsph_netop
  -- Define the complex Gaussian integral `I x y` over `E` with respect to `ν`.
  let I (x y : Fin t → ι) : ℂ :=
    ∫ ψ : E, (Real.exp (-‖ψ‖ ^ 2) : ℂ) * tensorPowerPureState t ψ x y ∂ν
  -- Way 1: Polar-coordinate factorization via `measurePreserving_homeomorphUnitSphereProd`.
  have hpolar : ∀ x y : Fin t → ι,
      I x y =
        (∫ u : Metric.sphere (0 : E) 1, tensorPowerPureState t u.1 x y ∂ν.toSphere) *
          (((Nat.factorial (d + t - 1) : ℝ) / 2 : ℝ) : ℂ) := by
    intro x y
    let f : E → ℂ := fun ψ => (Real.exp (-‖ψ‖ ^ 2) : ℂ) * tensorPowerPureState t ψ x y
    have hstep1 : I x y = ∫ ψ : ({(0 : E)}ᶜ : Set E), f ψ.1 ∂(ν.comap Subtype.val) := by
      change ∫ ψ : E, f ψ ∂ν = _
      rw [integral_subtype_comap (measurableSet_singleton (0 : E)).compl f,
        restrict_compl_singleton]
    have hmp := ν.measurePreserving_homeomorphUnitSphereProd
    have hstep2 : (∫ ψ : ({(0 : E)}ᶜ : Set E), f ψ.1 ∂(ν.comap Subtype.val)) =
        ∫ p : Metric.sphere (0 : E) 1 × Ioi (0 : ℝ),
          tensorPowerPureState t p.1.1 x y *
            ((Real.exp (-p.2.1 ^ 2) * p.2.1 ^ (2 * t) : ℝ) : ℂ)
          ∂(ν.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ E - 1))) := by
      have hcomp := hmp.integral_comp (Homeomorph.measurableEmbedding _)
        (fun p : Metric.sphere (0 : E) 1 × Ioi (0 : ℝ) =>
          f ((homeomorphUnitSphereProd E).symm p).1)
      have hleft : (fun ψ : ({(0 : E)}ᶜ : Set E) =>
          f ((homeomorphUnitSphereProd E).symm (homeomorphUnitSphereProd E ψ)).1) =
          (fun ψ => f ψ.1) := by
        funext ψ; simp
      rw [hleft] at hcomp
      rw [hcomp]
      refine integral_congr_ae (Eventually.of_forall fun ⟨u, r⟩ => ?_)
      have hval : ((homeomorphUnitSphereProd E).symm (u, r)).1 = r.1 • u.1 := rfl
      have hnorm : ‖r.1 • u.1‖ = r.1 := by
        rw [norm_smul, Real.norm_of_nonneg r.2.out.le, mem_sphere_zero_iff_norm.mp u.2, mul_one]
      have hpow : tensorPowerPureState t (r.1 • u.1) x y =
          ((r.1 ^ (2 * t) : ℝ) : ℂ) * tensorPowerPureState t u.1 x y := by
        simp only [tensorPowerPureState_apply]
        have hfactor : ∀ k : Fin t,
            (r.1 • u.1).ofLp (x k) * star ((r.1 • u.1).ofLp (y k)) =
              ((r.1 : ℂ) ^ 2) * (u.1.ofLp (x k) * star (u.1.ofLp (y k))) := by
          intro k
          have hx_smul : (r.1 • u.1).ofLp (x k) = (r.1 : ℂ) * u.1.ofLp (x k) := by
            change (r.1 : ℝ) • u.1.ofLp (x k) = _; rw [Complex.real_smul]
          have hy_smul : (r.1 • u.1).ofLp (y k) = (r.1 : ℂ) * u.1.ofLp (y k) := by
            change (r.1 : ℝ) • u.1.ofLp (y k) = _; rw [Complex.real_smul]
          rw [hx_smul, hy_smul, star_mul', Complex.star_def, Complex.conj_ofReal]
          ring
        simp_rw [hfactor]
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ← pow_mul, mul_comm 2 t, Complex.ofReal_pow]
      simp only [f, hval, hnorm, hpow, Complex.ofReal_mul]
      ring
    have hstep3 :
        (∫ p : Metric.sphere (0 : E) 1 × Ioi (0 : ℝ),
          tensorPowerPureState t p.1.1 x y *
            ((Real.exp (-p.2.1 ^ 2) * p.2.1 ^ (2 * t) : ℝ) : ℂ)
          ∂(ν.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ E - 1)))) =
        (∫ u : Metric.sphere (0 : E) 1, tensorPowerPureState t u.1 x y ∂ν.toSphere) *
          (∫ r : Ioi (0 : ℝ), ((Real.exp (-r.1 ^ 2) * r.1 ^ (2 * t) : ℝ) : ℂ)
            ∂(Measure.volumeIoiPow (Module.finrank ℝ E - 1))) := by
      convert integral_prod_mul
        (fun u : Metric.sphere (0 : E) 1 => tensorPowerPureState t u.1 x y)
        (fun r : Ioi (0 : ℝ) => ((Real.exp (-r.1 ^ 2) * r.1 ^ (2 * t) : ℝ) : ℂ))
      · infer_instance
      · infer_instance
    have hrad : (∫ r : Ioi (0 : ℝ), ((Real.exp (-r.1 ^ 2) * r.1 ^ (2 * t) : ℝ) : ℂ)
        ∂(Measure.volumeIoiPow (Module.finrank ℝ E - 1))) =
        (((Nat.factorial (d + t - 1) : ℝ) / 2 : ℝ) : ℂ) := by
      rw [integral_complex_ofReal]
      congr 1
      simp only [Measure.volumeIoiPow, ENNReal.ofReal]
      rw [integral_withDensity_eq_integral_smul
        ((measurable_subtype_coe.pow_const _).real_toNNReal),
        integral_subtype_comap measurableSet_Ioi
          (fun a : ℝ => Real.toNNReal (a ^ (Module.finrank ℝ E - 1)) •
            (Real.exp (-a ^ 2) * a ^ (2 * t)))]
      have hcongr : Set.EqOn
          (fun a : ℝ => Real.toNNReal (a ^ (Module.finrank ℝ E - 1)) •
            (Real.exp (-a ^ 2) * a ^ (2 * t)))
          (fun a : ℝ => a ^ (2 * (d + t - 1) + 1) * Real.exp (-a ^ 2)) (Ioi 0) := by
        intro a ha
        simp only [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (pow_nonneg ha.out.le _)]
        have hexp : Module.finrank ℝ E - 1 + 2 * t = 2 * (d + t - 1) + 1 := by omega
        rw [← hexp, pow_add]
        ring
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
      exact integral_Ioi_pow_mul_exp_neg_sq (d + t - 1)
    rw [hstep1, hstep2, hstep3, hrad]
  -- Way 1 for `I_0 := ∫ ψ, exp(-‖ψ‖^2) ∂ν`.
  let I0 : ℝ := ∫ ψ : E, Real.exp (-‖ψ‖ ^ 2) ∂ν
  have hI0_polar : I0 = ν.toSphere.real Set.univ * ((Nat.factorial (d - 1) : ℝ) / 2) := by
    have h := integral_fun_norm_addHaar ν (fun r : ℝ => Real.exp (-r ^ 2))
    simp only [nsmul_eq_mul, smul_eq_mul, ← mul_assoc] at h
    rw [← Measure.toSphere_real_apply_univ] at h
    have hexp : Module.finrank ℝ E - 1 = 2 * (d - 1) + 1 := by omega
    have hcongr : (fun y : ℝ => y ^ (Module.finrank ℝ E - 1) * Real.exp (-y ^ 2)) =
        (fun y : ℝ => y ^ (2 * (d - 1) + 1) * Real.exp (-y ^ 2)) := by
      funext y; rw [hexp]
    rw [hcongr, integral_Ioi_pow_mul_exp_neg_sq (d - 1)] at h
    exact h
  -- Way 2: Cartesian product factorization of `I x y` and `I0`.
  let g1 : ℝ := ∫ w : ℂ, Real.exp (-‖w‖ ^ 2) ∂volume
  have hg1_pos : 0 < g1 := complex_gaussian_integral_pos
  have hI0_prod : I0 = g1 ^ d := by
    let e_toLp : (ι → ℂ) ≃ᵐ E := MeasurableEquiv.toLp 2 (ι → ℂ)
    have hmp : MeasurePreserving e_toLp volume ν := e_toLp.measurable.measurePreserving volume
    have hstep := (hmp.integral_comp' (f := e_toLp) (g := fun ψ : E => Real.exp (-‖ψ‖ ^ 2))).symm
    change I0 = _ at hstep
    rw [hstep]
    have hfactor : (fun z : ι → ℂ => Real.exp (-‖e_toLp z‖ ^ 2)) =
        (fun z : ι → ℂ => ∏ a : ι, Real.exp (-‖z a‖ ^ 2)) := by
      funext z
      have hnsq : ‖e_toLp z‖ ^ 2 = ∑ a : ι, ‖z a‖ ^ 2 := by
        change ‖WithLp.toLp 2 z‖ ^ 2 = ∑ a : ι, ‖z a‖ ^ 2
        exact EuclideanSpace.norm_sq_eq (WithLp.toLp 2 z)
      rw [hnsq, ← Finset.sum_neg_distrib, Real.exp_sum]
    rw [hfactor]
    simpa [hcard_ι, g1] using
      integral_fintype_prod_volume_eq_pow (ι := ι) (fun w : ℂ => Real.exp (-‖w‖ ^ 2))
  have hI_prod : ∀ x y : Fin t → ι,
      I x y = if tupleMult x = tupleMult y then
        ((∏ a : ι, ((tupleMult x a).factorial : ℂ)) * ((g1 ^ d : ℝ) : ℂ)) else 0 := by
    intro x y
    let e_toLp : (ι → ℂ) ≃ᵐ E := MeasurableEquiv.toLp 2 (ι → ℂ)
    have hmp : MeasurePreserving e_toLp volume ν := e_toLp.measurable.measurePreserving volume
    have hstep := (hmp.integral_comp' (f := e_toLp)
      (g := fun ψ : E => (Real.exp (-‖ψ‖ ^ 2) : ℂ) * tensorPowerPureState t ψ x y)).symm
    change I x y = _ at hstep
    rw [hstep]
    have hfactor : (fun z : ι → ℂ =>
        (Real.exp (-‖e_toLp z‖ ^ 2) : ℂ) * tensorPowerPureState t (e_toLp z) x y) =
        (fun z : ι → ℂ =>
          ∏ a : ι, (Real.exp (-‖z a‖ ^ 2) : ℂ) * (z a) ^ (tupleMult x a) *
            (star (z a)) ^ (tupleMult y a)) := by
      funext z
      have hnsq : ‖e_toLp z‖ ^ 2 = ∑ a : ι, ‖z a‖ ^ 2 := by
        change ‖WithLp.toLp 2 z‖ ^ 2 = ∑ a : ι, ‖z a‖ ^ 2
        exact EuclideanSpace.norm_sq_eq (WithLp.toLp 2 z)
      have hexp : (Real.exp (-‖e_toLp z‖ ^ 2) : ℂ) = ∏ a : ι, (Real.exp (-‖z a‖ ^ 2) : ℂ) := by
        rw [hnsq, ← Finset.sum_neg_distrib, Real.exp_sum, Complex.ofReal_prod]
      have htens : tensorPowerPureState t (e_toLp z) x y =
          (∏ r : Fin t, z (x r)) * (∏ r : Fin t, star (z (y r))) := by
        change tensorPowerPureState t (WithLp.toLp 2 z) x y = _
        simp [tensorPowerPureState_apply, Finset.prod_mul_distrib]
      rw [hexp, htens, prod_fiberwise_tupleMult x z,
        prod_fiberwise_tupleMult y (fun a => star (z a)),
        ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun a _ => by ring
    rw [hfactor]
    have hprod_int : (∫ z : ι → ℂ, ∏ a : ι, (Real.exp (-‖z a‖ ^ 2) : ℂ) * (z a) ^ (tupleMult x a) *
        (star (z a)) ^ (tupleMult y a) ∂volume) =
        ∏ a : ι, ∫ w : ℂ, (Real.exp (-‖w‖ ^ 2) : ℂ) * w ^ (tupleMult x a) *
          (star w) ^ (tupleMult y a) ∂volume :=
      integral_fintype_prod_volume_eq_prod
        (fun (a : ι) (w : ℂ) => (Real.exp (-‖w‖ ^ 2) : ℂ) * w ^ (tupleMult x a) *
          (star w) ^ (tupleMult y a))
    rw [hprod_int]
    by_cases hmult : tupleMult x = tupleMult y
    · simp only [hmult, ↓reduceIte]
      have hterm : ∀ a : ι,
          (∫ w : ℂ, (Real.exp (-‖w‖ ^ 2) : ℂ) * w ^ tupleMult y a *
            (star w) ^ tupleMult y a ∂volume) =
            ((tupleMult y a).factorial : ℂ) * (g1 : ℂ) := fun a => by
        rw [complex_gaussian_moment_diag (tupleMult y a), integral_complex_ofReal]
      simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hcard_ι,
        Complex.ofReal_pow]
    · simp only [hmult, ↓reduceIte]
      have hex : ∃ a : ι, tupleMult x a ≠ tupleMult y a := by
        by_contra hall
        push Not at hall
        exact hmult (funext hall)
      rcases hex with ⟨a0, ha0⟩
      exact Finset.prod_eq_zero (Finset.mem_univ a0) (complex_gaussian_moment_eq_zero ha0)
  -- Equate Way 1 and Way 2 entrywise.
  ext x y
  rw [haarEnsembleDensity_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, symProj_apply]
  rw [hmeas_eq, integral_smul_measure, ENNReal.toReal_inv]
  change ((ν.toSphere.real Set.univ)⁻¹ : ℝ) •
      (∫ u : Metric.sphere (0 : E) 1, tensorPowerPureState t u.1 x y ∂ν.toSphere) = _
  rw [Complex.real_smul]
  have hfac_pos : (((Nat.factorial (d + t - 1) : ℝ) / 2 : ℝ) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < (Nat.factorial (d + t - 1) : ℝ) / 2 := by positivity
    exact_mod_cast this.ne'
  have hsph_c : (ν.toSphere.real Set.univ : ℂ) ≠ 0 := by exact_mod_cast hsph_pos.ne'
  have hI0_eq : ((g1 ^ d : ℝ) : ℂ) =
      (ν.toSphere.real Set.univ : ℂ) * (((Nat.factorial (d - 1) : ℝ) / 2 : ℝ) : ℂ) := by
    exact_mod_cast (hI0_polar.symm.trans hI0_prod).symm
  have hint_eq : (∫ u : Metric.sphere (0 : E) 1, tensorPowerPureState t u.1 x y ∂ν.toSphere) =
      I x y / (((Nat.factorial (d + t - 1) : ℝ) / 2 : ℝ) : ℂ) := by
    rw [hpolar x y, mul_div_cancel_right₀ _ hfac_pos]
  rw [hint_eq, hI_prod x y]
  by_cases hmult : tupleMult x = tupleMult y
  · simp only [hmult, ↓reduceIte]
    have hch_id : ((Nat.choose (d + t - 1) t : ℂ) * (Nat.factorial t : ℂ)) *
        (Nat.factorial (d - 1) : ℂ) = (Nat.factorial (d + t - 1) : ℂ) := by
      have hnat : Nat.choose (d + t - 1) t * Nat.factorial t * Nat.factorial (d - 1) =
          Nat.factorial (d + t - 1) := by
        have hsub : d + t - 1 - t = d - 1 := by omega
        have h1 := Nat.choose_mul_factorial_mul_factorial (show t ≤ d + t - 1 by omega)
        rwa [hsub] at h1
      exact_mod_cast hnat
    have hch_ne : (Nat.choose (d + t - 1) t : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    have ht_ne : (Nat.factorial t : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero t)
    have hfac_ne : (Nat.factorial (d + t - 1) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (d + t - 1))
    rw [hI0_eq, Complex.ofReal_inv, Complex.ofReal_div, Complex.ofReal_div,
      Complex.ofReal_natCast, Complex.ofReal_natCast, Complex.ofReal_ofNat]
    change _ = (Nat.choose (d + t - 1) t : ℂ)⁻¹ * _
    field_simp [hsph_c, hch_ne, ht_ne, hfac_ne]
    rw [← hch_id]; ring
  · simp [hmult]

/-- The `t`-copy Haar random state ensemble density matrix is a genuine density matrix
(`PosSemidef` and `trace = 1`). -/
theorem isDensityMatrix_haarEnsembleDensity (n t : ℕ) :
    Cslib.Quantum.IsDensityMatrix (haarEnsembleDensity n t) := by
  have hpos : (haarEnsembleDensity n t).PosSemidef := by
    rw [haarEnsembleDensity_eq_symProj]
    have hc : (0 : ℂ) ≤ ((Nat.choose (2 ^ n + t - 1) t : ℂ)⁻¹) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.nonneg_iff]
      exact ⟨by simp, by simp⟩
    exact (symProj_posSemidef (Fin n → Bool) t).smul hc
  refine ⟨hpos, ?_⟩
  let E := Cslib.Quantum.Qubits n
  have : Nontrivial E := by
    refine ⟨⟨WithLp.toLp 2 (fun _ => (1 : ℂ)), 0, fun h => ?_⟩⟩
    exact one_ne_zero (congrFun (congrArg WithLp.ofLp h) (fun _ => false))
  have hsph_ne0 : (volume : Measure E).toSphere Set.univ ≠ 0 := fun h0 =>
    (Measure.toSphere_ne_zero (μ := (volume : Measure E))) (Measure.measure_univ_eq_zero.mp h0)
  have hsph_netop : (volume : Measure E).toSphere Set.univ ≠ ⊤ := measure_ne_top _ _
  have : IsProbabilityMeasure (haarStateMeasure n) :=
    ⟨by rw [haarStateMeasure_apply, ENNReal.inv_mul_cancel hsph_ne0 hsph_netop]⟩
  have hint_diag : ∀ x : Fin t → Fin n → Bool,
      Integrable (fun ψ : Metric.sphere (0 : E) 1 => tensorPowerPureState t ψ.1 x x)
        (haarStateMeasure n) := fun x => by
    refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
    have heq : (fun ψ : Metric.sphere (0 : E) 1 => tensorPowerPureState t ψ.1 x x) =
        fun ψ => ∏ r : Fin t, (ψ.1.ofLp (x r) * star (ψ.1.ofLp (x r))) :=
      funext fun ψ => tensorPowerPureState_apply t ψ.1 x x
    rw [heq]
    have hcoord : ∀ r : Fin t, Continuous (fun ψ : Metric.sphere (0 : E) 1 => ψ.1.ofLp (x r)) :=
      fun r => (PiLp.continuous_apply 2 (fun _ : Fin n → Bool => ℂ) (x r)).comp
        continuous_subtype_val
    have hprod : ∀ s : Finset (Fin t),
        Continuous (fun ψ : Metric.sphere (0 : E) 1 =>
          ∏ r ∈ s, (ψ.1.ofLp (x r) * star (ψ.1.ofLp (x r)))) := by
      classical
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert r s hr ih =>
        have hrew : (fun ψ : Metric.sphere (0 : E) 1 =>
            ∏ j ∈ insert r s, (ψ.1.ofLp (x j) * star (ψ.1.ofLp (x j)))) =
            fun ψ => (ψ.1.ofLp (x r) * star (ψ.1.ofLp (x r))) *
              ∏ j ∈ s, (ψ.1.ofLp (x j) * star (ψ.1.ofLp (x j))) :=
          funext fun _ => Finset.prod_insert hr
        rw [hrew]
        exact ((hcoord r).mul (continuous_star.comp (hcoord r))).mul ih
    exact hprod Finset.univ
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, haarEnsembleDensity_apply]
  have hsum_int : ∀ s : Finset (Fin t → Fin n → Bool),
      ((∑ x ∈ s, ∫ ψ : Metric.sphere (0 : E) 1,
          tensorPowerPureState t ψ.1 x x ∂(haarStateMeasure n)) =
        ∫ ψ : Metric.sphere (0 : E) 1,
          (∑ x ∈ s, tensorPowerPureState t ψ.1 x x) ∂(haarStateMeasure n)) ∧
      Integrable (fun ψ : Metric.sphere (0 : E) 1 =>
          ∑ x ∈ s, tensorPowerPureState t ψ.1 x x) (haarStateMeasure n) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨by simp, by simp⟩
    | insert a s ha ih =>
      have hrew : (fun ψ : Metric.sphere (0 : E) 1 =>
          ∑ x ∈ insert a s, tensorPowerPureState t ψ.1 x x) =
          fun ψ => tensorPowerPureState t ψ.1 a a +
            ∑ x ∈ s, tensorPowerPureState t ψ.1 x x :=
        funext fun _ => Finset.sum_insert ha
      refine ⟨?_, ?_⟩
      · rw [Finset.sum_insert ha, ih.1, hrew, ← integral_add (hint_diag a) ih.2]
      · rw [hrew]
        exact (hint_diag a).add ih.2
  rw [(hsum_int Finset.univ).1]
  have htr_one : ∀ ψ : Metric.sphere (0 : E) 1,
      (∑ x : Fin t → Fin n → Bool, tensorPowerPureState t ψ.1 x x) = 1 := fun ψ => by
    simpa [Matrix.trace, Matrix.diag_apply] using
      (isDensityMatrix_tensorPowerPureState t (mem_sphere_zero_iff_norm.mp ψ.2)).trace_eq_one
  simp_rw [htr_one]
  simp [Measure.real]


end Papers.arxiv_2411_03974

end
