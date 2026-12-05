module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Riccardo Morandin, Dorothea Hinsen,
   "Dissipative energy functionals of passive linear time-varying systems", arXiv:2412.16347,
   https://arxiv.org/abs/2412.16347. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_16347.Defs
public import Papers.arxiv_2412_16347.Regularity

/-!
# The Available Storage of Passive LTV Systems (Section 4)

This module formalizes Section 4 of Riccardo Morandin and Dorothea Hinsen,
*Dissipative energy functionals of passive linear time-varying systems* (`arXiv:2412.16347`,
`main.tex`, lines 667–886), under standard Lean axioms:

* `availableStorage` — Definition 4.1 (`def:avstor`, eq. `eq:availableStorage`): the available
  storage $V_a(t_0, x_0) \in [0, +\infty]$, together with `availableStorage_nonneg` and the dual
  infimum characterization `availableStorage_eq_neg_sInf`.
* `availableStorage_tfae` and `availableStorage_isStorageFunction` — Theorem 4.2
  (`thm:availableStorage`): equivalence of passivity, lower boundedness of the supplied energy,
  finiteness of the available storage, and quadratic representation $V_a = V_Q$ for a pointwise
  positive semidefinite matrix function $Q$, plus the fact that $V_a$ is a storage function for
  every passive LTV system.
* `availableStorage_minimum_and_auc` — Corollary 4.3 (`cor:availableStorageMinimumAndAUC`): for a
  passive LTV system, $V_a = V_Q$ with $Q \in \mathrm{AUC}_{\mathrm{loc}}(\mathbb{T},
  \mathcal{S}_+^n(\mathbb{C}))$ is the minimal storage function.
* `passive_exists_quadraticStorage` — Corollary 4.4 (`cor:Pa_to_quadraticStorage`): every passive
  LTV system admits a quadratic storage function $V_Q$ with
  $Q \in \mathrm{AUC}_{\mathrm{loc}}(\mathbb{T}, \mathcal{S}_+^n(\mathbb{C}))$.
-/

public section

noncomputable section

namespace Papers.arxiv_2412_16347

open Filter Matrix MeasureTheory Set Topology intervalIntegral
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder ENNReal

/-! ### Definition of the available storage -/

/-- The available storage `V_a(t₀, x₀) ∈ [0, +∞]` of an LTV system, defined as the supremum of
`- ∫_{t₀}^{t₁} Re(y(t)ᴴ u(t)) dt` over all times `t₁ ∈ T` with `t₀ ≤ t₁` and state-input-output
solutions `(x, u, y)` satisfying `x(t₀) = x₀`. -/
def availableStorage {n m : ℕ} {T : Set ℝ} (sys : LTVSystem n m T)
    (t₀ : ℝ) (x₀ : Fin n → ℂ) : EReal :=
  sSup {v : EReal | ∃ (t₁ : ℝ) (x : ℝ → Fin n → ℂ) (u y : ℝ → Fin m → ℂ),
    t₁ ∈ T ∧ t₀ ≤ t₁ ∧ IsStateInputOutputSol sys x u y ∧ x t₀ = x₀ ∧
    v = (-(∫ t in t₀..t₁, supplyRate u y t) : ℝ)}

/-- Definitional unfolding of `availableStorage`. -/
theorem availableStorage_def {n m : ℕ} {T : Set ℝ} (sys : LTVSystem n m T)
    (t₀ : ℝ) (x₀ : Fin n → ℂ) :
    availableStorage sys t₀ x₀ =
      sSup {v : EReal | ∃ (t₁ : ℝ) (x : ℝ → Fin n → ℂ) (u y : ℝ → Fin m → ℂ),
        t₁ ∈ T ∧ t₀ ≤ t₁ ∧ IsStateInputOutputSol sys x u y ∧ x t₀ = x₀ ∧
        v = (-(∫ t in t₀..t₁, supplyRate u y t) : ℝ)} := by rfl

private theorem le_availableStorage {n m : ℕ} {T : Set ℝ} {sys : LTVSystem n m T}
    {t₀ t₁ : ℝ} {x : ℝ → Fin n → ℂ} {u y : ℝ → Fin m → ℂ} {x₀ : Fin n → ℂ}
    (ht₁ : t₁ ∈ T) (hle : t₀ ≤ t₁) (hsol : IsStateInputOutputSol sys x u y)
    (hx₀ : x t₀ = x₀) :
    ((-(∫ t in t₀..t₁, supplyRate u y t) : ℝ) : EReal) ≤ availableStorage sys t₀ x₀ := by
  rw [availableStorage_def]
  exact le_sSup ⟨t₁, x, u, y, ht₁, hle, hsol, hx₀, rfl⟩

private theorem availableStorage_le {n m : ℕ} {T : Set ℝ} {sys : LTVSystem n m T}
    {t₀ : ℝ} {x₀ : Fin n → ℂ} {c : EReal}
    (hc : ∀ (t₁ : ℝ) (x : ℝ → Fin n → ℂ) (u y : ℝ → Fin m → ℂ),
      t₁ ∈ T → t₀ ≤ t₁ → IsStateInputOutputSol sys x u y → x t₀ = x₀ →
      ((-(∫ t in t₀..t₁, supplyRate u y t) : ℝ) : EReal) ≤ c) :
    availableStorage sys t₀ x₀ ≤ c := by
  rw [availableStorage_def]
  refine sSup_le ?_
  rintro v ⟨t₁, x, u, y, ht₁, hle, hsol, hx₀, rfl⟩
  exact hc t₁ x u y ht₁ hle hsol hx₀

/-- The available storage is always nonnegative for `t₀ ∈ T`. -/
theorem availableStorage_nonneg {n m : ℕ} {T : Set ℝ} (hT : IsOpenInterval T)
    (sys : LTVSystem n m T) {t₀ : ℝ} (ht₀ : t₀ ∈ T) (x₀ : Fin n → ℂ) :
    0 ≤ availableStorage sys t₀ x₀ := by
  obtain ⟨x, y, hsol, hx₀⟩ := solution_tv_exists hT sys ht₀ x₀ TauCeti.memLpLocReal_zero
  have hle := le_availableStorage ht₀ le_rfl hsol hx₀
  simpa using hle

/-- Dual infimum formula for the available storage:
`V_a(t₀, x₀) = - inf { ∫_{t₀}^{t₁} Re(y(t)ᴴ u(t)) dt | t₁ ∈ T, t₀ ≤ t₁, (x, u, y) sol,
x(t₀) = x₀ }`. -/
theorem availableStorage_eq_neg_sInf {n m : ℕ} {T : Set ℝ} (sys : LTVSystem n m T)
    (t₀ : ℝ) (x₀ : Fin n → ℂ) :
    availableStorage sys t₀ x₀ =
      -sInf {w : EReal | ∃ (t₁ : ℝ) (x : ℝ → Fin n → ℂ) (u y : ℝ → Fin m → ℂ),
        t₁ ∈ T ∧ t₀ ≤ t₁ ∧ IsStateInputOutputSol sys x u y ∧ x t₀ = x₀ ∧
        w = ((∫ t in t₀..t₁, supplyRate u y t : ℝ) : EReal)} := by
  apply le_antisymm
  · refine availableStorage_le fun t₁ x u y ht₁ hle hsol hx₀ => ?_
    rw [EReal.coe_neg]
    exact EReal.neg_le_neg_iff.mpr (sInf_le ⟨t₁, x, u, y, ht₁, hle, hsol, hx₀, rfl⟩)
  · rw [← neg_neg (availableStorage sys t₀ x₀), EReal.neg_le_neg_iff]
    refine le_sInf ?_
    rintro w ⟨t₁, x, u, y, ht₁, hle, hsol, hx₀, rfl⟩
    rw [← EReal.neg_le_neg_iff, neg_neg, ← EReal.coe_neg]
    exact le_availableStorage ht₁ hle hsol hx₀

private theorem availableStorage_coe_toReal {n m : ℕ} {T : Set ℝ} (hT : IsOpenInterval T)
    {sys : LTVSystem n m T} {t₀ : ℝ} (ht₀ : t₀ ∈ T) {x₀ : Fin n → ℂ}
    (hfin : availableStorage sys t₀ x₀ < ⊤) :
    ((availableStorage sys t₀ x₀).toReal : EReal) = availableStorage sys t₀ x₀ := by
  have h0 : (0 : EReal) ≤ availableStorage sys t₀ x₀ := availableStorage_nonneg hT sys ht₀ x₀
  have hne_bot : availableStorage sys t₀ x₀ ≠ ⊥ := by
    intro hbot
    rw [hbot] at h0
    exact not_le_of_gt (EReal.bot_lt_coe 0) h0
  exact EReal.coe_toReal hfin.ne hne_bot

private theorem availableStorage_exists_gt {n m : ℕ} {T : Set ℝ} (hT : IsOpenInterval T)
    {sys : LTVSystem n m T} {t₀ : ℝ} (ht₀ : t₀ ∈ T) {x₀ : Fin n → ℂ}
    (hfin : availableStorage sys t₀ x₀ < ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∃ (t₁ : ℝ) (x : ℝ → Fin n → ℂ) (u y : ℝ → Fin m → ℂ),
      t₁ ∈ T ∧ t₀ ≤ t₁ ∧ IsStateInputOutputSol sys x u y ∧ x t₀ = x₀ ∧
      (availableStorage sys t₀ x₀).toReal - ε < -(∫ t in t₀..t₁, supplyRate u y t) := by
  by_contra h
  push Not at h
  have hle : availableStorage sys t₀ x₀ ≤
      (((availableStorage sys t₀ x₀).toReal - ε : ℝ) : EReal) :=
    availableStorage_le fun t₁ x u y ht₁ hle hsol hx₀ =>
      EReal.coe_le_coe_iff.mpr (h t₁ x u y ht₁ hle hsol hx₀)
  have hcoe := availableStorage_coe_toReal hT ht₀ hfin
  rw [← hcoe, EReal.toReal_coe, EReal.coe_le_coe_iff] at hle
  linarith

/-! ### Jordan–von Neumann representation of nonnegative Hermitian quadratic forms on `ℂ^n` -/

private theorem herm_quadForm_of_parallelogram {n : ℕ} (f : (Fin n → ℂ) → ℝ)
    (hf_nonneg : ∀ x, 0 ≤ f x)
    (hf_smul : ∀ (c : ℂ) (x : Fin n → ℂ), f (c • x) = ‖c‖ ^ 2 * f x)
    (hf_para : ∀ x y : Fin n → ℂ, f (x + y) + f (x - y) = 2 * f x + 2 * f y) :
    ∃! Q : Matrix (Fin n) (Fin n) ℂ,
      Q.PosSemidef ∧ ∀ x : Fin n → ℂ, f x = (1 / 2 : ℝ) * (star x ⬝ᵥ Q *ᵥ x).re := by
  have hf_zero : f 0 = 0 := by simpa using hf_smul 0 0
  have hf_neg : ∀ x, f (-x) = f x := fun x => by simpa using hf_smul (-1 : ℂ) x
  have hf_I : ∀ x, f (Complex.I • x) = f x := fun x => by simpa using hf_smul Complex.I x
  have hf_real_smul : ∀ (r : ℝ) (x : Fin n → ℂ), f (r • x) = r ^ 2 * f x := by
    intro r x
    have hr : r • x = ((r : ℂ) • x) := by ext i; simp [Complex.real_smul]
    rw [hr, hf_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  let g : (Fin n → ℂ) → (Fin n → ℂ) → ℝ := fun x y => (1 / 2 : ℝ) * (f (x + y) - f (x - y))
  have hg_symm : ∀ x y, g x y = g y x := by
    intro x y
    simp only [g]
    have h1 : y + x = x + y := add_comm y x
    have h2 : y - x = -(x - y) := by abel
    rw [h1, h2, hf_neg]
  have hg_zero : ∀ x, g x 0 = 0 := fun x => by simp [g]
  have hg_neg : ∀ x y, g x (-y) = -g x y := by
    intro x y
    simp only [g, sub_neg_eq_add, ← sub_eq_add_neg]
    ring
  have hg_diag : ∀ x, g x x = 2 * f x := by
    intro x
    have h2 : x + x = (2 : ℝ) • x := by ext i; simp [two_smul]
    simp only [g, h2, sub_self, hf_zero, hf_real_smul]
    ring
  have hg_I_both : ∀ x y, g (Complex.I • x) (Complex.I • y) = g x y := by
    intro x y
    simp only [g, ← smul_add, ← smul_sub, hf_I]
  have hg_I_symm : ∀ x y, g (Complex.I • x) y = -g x (Complex.I • y) := by
    intro x y
    have h1 : Complex.I • (Complex.I • x) = -x := by
      rw [smul_smul, Complex.I_mul_I, neg_one_smul]
    calc
      g (Complex.I • x) y = g (Complex.I • (Complex.I • x)) (Complex.I • y) :=
        (hg_I_both _ _).symm
      _ = g (-x) (Complex.I • y) := by rw [h1]
      _ = g (Complex.I • y) (-x) := hg_symm _ _
      _ = -g (Complex.I • y) x := hg_neg _ _
      _ = -g x (Complex.I • y) := by rw [hg_symm]
  have hg_I_diag : ∀ x, g x (Complex.I • x) = 0 := by
    intro x
    have h := hg_I_symm x x
    rw [hg_symm (Complex.I • x) x] at h
    linarith
  have hg_add : ∀ x y z, g x (y + z) = g x y + g x z := by
    intro x y z
    have h1 := hf_para (x + y) z
    have h2 := hf_para (x - y) z
    have h3 := hf_para (x + z) y
    have h4 := hf_para (x - z) y
    have e1 : x + y + z = x + z + y := by abel
    have e2 : x - y - z = x - z - y := by abel
    have e3 : x + y - z = x - z + y := by abel
    have e4 : x - y + z = x + z - y := by abel
    have e5 : x + (y + z) = x + y + z := by abel
    have e6 : x - (y + z) = x - y - z := by abel
    simp only [g, e5, e6, e1, e2]
    rw [e1, e3] at h1
    rw [e2, e4] at h2
    linarith
  have hg_nsmul : ∀ (k : ℕ) (x y : Fin n → ℂ), g x (k • y) = (k : ℝ) * g x y := by
    intro k x y
    induction k with
    | zero => simp [hg_zero]
    | succ k ih =>
      rw [succ_nsmul, hg_add, ih, Nat.cast_succ]
      ring
  have hg_zsmul : ∀ (k : ℤ) (x y : Fin n → ℂ), g x (k • y) = (k : ℝ) * g x y := by
    intro k x y
    cases k with
    | ofNat m => simpa using hg_nsmul m x y
    | negSucc m =>
      rw [negSucc_zsmul, hg_neg, hg_nsmul, Int.cast_negSucc]
      ring
  have hg_qsmul : ∀ (q : ℚ) (x y : Fin n → ℂ), g x ((q : ℝ) • y) = (q : ℝ) * g x y := by
    intro q x y
    have hden_pos : (0 : ℝ) < (q.den : ℝ) := Nat.cast_pos.mpr q.den_pos
    have hsmul : q.den • ((q : ℝ) • y) = q.num • y := by
      ext i
      simp only [Pi.smul_apply, Complex.real_smul, nsmul_eq_mul, zsmul_eq_mul]
      have hq : ((q : ℝ) : ℂ) * (q.den : ℂ) = (q.num : ℂ) := by
        exact_mod_cast Rat.mul_den_eq_num q
      calc
        (q.den : ℂ) * (((q : ℝ) : ℂ) * y i) = (((q : ℝ) : ℂ) * (q.den : ℂ)) * y i := by ring
        _ = (q.num : ℂ) * y i := by rw [hq]
    have h1 := hg_nsmul q.den x ((q : ℝ) • y)
    rw [hsmul, hg_zsmul] at h1
    have hq_mul : (q.den : ℝ) * (q : ℝ) = (q.num : ℝ) := by
      have h : (q : ℝ) * (q.den : ℝ) = (q.num : ℝ) := by exact_mod_cast Rat.mul_den_eq_num q
      linarith
    apply mul_left_cancel₀ hden_pos.ne'
    calc
      (q.den : ℝ) * g x ((q : ℝ) • y) = (q.num : ℝ) * g x y := h1.symm
      _ = ((q.den : ℝ) * (q : ℝ)) * g x y := by rw [hq_mul]
      _ = (q.den : ℝ) * ((q : ℝ) * g x y) := by ring
  have hg_abs_le : ∀ (q : ℚ), 0 < q → ∀ x z,
      |g x z| ≤ (q : ℝ) * f x + (q : ℝ)⁻¹ * f z := by
    intro q hq x z
    have hq_pos : (0 : ℝ) < (q : ℝ) := Rat.cast_pos.mpr hq
    have hbound : ∀ w, g x w ≤ (q : ℝ) * f x + (q : ℝ)⁻¹ * f w := by
      intro w
      have h1 : (q : ℝ) * g x w = g ((q : ℝ) • x) w := by
        rw [hg_symm, ← hg_qsmul q w x, hg_symm]
      have hpara := hf_para ((q : ℝ) • x) w
      have hnonneg : 0 ≤ f ((q : ℝ) • x - w) := hf_nonneg _
      have h2 : g ((q : ℝ) • x) w ≤ (1 / 2 : ℝ) * f ((q : ℝ) • x + w) := by
        simp only [g]; linarith
      have h3 : (1 / 2 : ℝ) * f ((q : ℝ) • x + w) ≤ f ((q : ℝ) • x) + f w := by linarith
      have h4 : (q : ℝ) * g x w ≤ (q : ℝ) ^ 2 * f x + f w := by
        rw [h1, ← hf_real_smul (q : ℝ) x]
        linarith
      have h5 : g x w ≤ ((q : ℝ) ^ 2 * f x + f w) / (q : ℝ) :=
        (le_div_iff₀' hq_pos).mpr h4
      have h6 : ((q : ℝ) ^ 2 * f x + f w) / (q : ℝ) = (q : ℝ) * f x + (q : ℝ)⁻¹ * f w := by
        field_simp [hq_pos.ne']
      linarith
    rw [abs_le]
    refine ⟨?_, hbound z⟩
    have hneg := hbound (-z)
    rw [hg_neg, hf_neg] at hneg
    linarith
  have hg_rsmul : ∀ (t : ℝ) (x y : Fin n → ℂ), g x (t • y) = t * g x y := by
    intro t x y
    suffices h : ∀ ε > 0, |g x (t • y) - t * g x y| ≤ ε by
      by_contra hne
      have hpos : 0 < |g x (t • y) - t * g x y| := abs_pos.mpr (sub_ne_zero.mpr hne)
      have hle := h (|g x (t • y) - t * g x y| / 2) (half_pos hpos)
      linarith
    intro ε hε
    have hfx_pos : 0 < f x + 1 := by linarith [hf_nonneg x]
    obtain ⟨q, hq_pos, hq_lt⟩ :=
      exists_rat_btwn (show (0 : ℝ) < ε / (3 * (f x + 1)) by positivity)
    have hq_rat_pos : (0 : ℚ) < q := Rat.cast_pos.mp hq_pos
    have hq_fx : (q : ℝ) * f x < ε / 3 := by
      have h1 : (q : ℝ) * (f x + 1) < ε / 3 := by
        have hlt := mul_lt_mul_of_pos_right hq_lt hfx_pos
        have hcalc : ε / (3 * (f x + 1)) * (f x + 1) = ε / 3 := by
          field_simp [hfx_pos.ne']
        linarith
      linarith
    let A : ℝ := |g x y| + 1
    let C : ℝ := (q : ℝ)⁻¹ * f y + 1
    have hA_pos : 0 < A := by positivity
    have hC_pos : 0 < C := by
      have : 0 ≤ (q : ℝ)⁻¹ * f y := mul_nonneg (inv_nonneg.mpr hq_pos.le) (hf_nonneg y)
      linarith
    let δ : ℝ := min 1 (min (ε / (3 * A)) (ε / (3 * C)))
    have hδ_pos : 0 < δ := by
      simp only [δ, lt_min_iff]
      exact ⟨zero_lt_one, by positivity, by positivity⟩
    obtain ⟨r, hr_gt, hr_lt⟩ := exists_rat_btwn (show t < t + δ by linarith)
    have htr_abs : |t - (r : ℝ)| < δ := by
      rw [abs_lt]
      constructor <;> linarith
    have htr_le1 : |t - (r : ℝ)| ≤ 1 := htr_abs.le.trans (min_le_left _ _)
    have htr_A : |t - (r : ℝ)| * |g x y| < ε / 3 := by
      have h1 : |t - (r : ℝ)| < ε / (3 * A) :=
        lt_of_lt_of_le htr_abs ((min_le_right _ _).trans (min_le_left _ _))
      have h2 : |t - (r : ℝ)| * A < ε / 3 := by
        have hlt := mul_lt_mul_of_pos_right h1 hA_pos
        have hcalc : ε / (3 * A) * A = ε / 3 := by field_simp [hA_pos.ne']
        linarith
      have h3 : |t - (r : ℝ)| * |g x y| ≤ |t - (r : ℝ)| * A :=
        mul_le_mul_of_nonneg_left (by simp [A]) (abs_nonneg _)
      linarith
    have htr_C : (q : ℝ)⁻¹ * (t - (r : ℝ)) ^ 2 * f y < ε / 3 := by
      have hsq : (t - (r : ℝ)) ^ 2 ≤ |t - (r : ℝ)| := by
        rw [← sq_abs]
        nlinarith [abs_nonneg (t - (r : ℝ))]
      have h1 : |t - (r : ℝ)| < ε / (3 * C) :=
        lt_of_lt_of_le htr_abs ((min_le_right _ _).trans (min_le_right _ _))
      have h2 : |t - (r : ℝ)| * C < ε / 3 := by
        have hlt := mul_lt_mul_of_pos_right h1 hC_pos
        have hcalc : ε / (3 * C) * C = ε / 3 := by field_simp [hC_pos.ne']
        linarith
      have h3 : (q : ℝ)⁻¹ * (t - (r : ℝ)) ^ 2 * f y ≤ |t - (r : ℝ)| * C := by
        have hfy : 0 ≤ (q : ℝ)⁻¹ * f y := mul_nonneg (inv_nonneg.mpr hq_pos.le) (hf_nonneg y)
        have h4 : (q : ℝ)⁻¹ * (t - (r : ℝ)) ^ 2 * f y =
            (t - (r : ℝ)) ^ 2 * ((q : ℝ)⁻¹ * f y) := by ring
        rw [h4]
        calc
          (t - (r : ℝ)) ^ 2 * ((q : ℝ)⁻¹ * f y) ≤ |t - (r : ℝ)| * ((q : ℝ)⁻¹ * f y) :=
            mul_le_mul_of_nonneg_right hsq hfy
          _ ≤ |t - (r : ℝ)| * C := mul_le_mul_of_nonneg_left (by simp [C]) (abs_nonneg _)
      linarith
    have hsplit : g x (t • y) - t * g x y = g x ((t - (r : ℝ)) • y) - (t - (r : ℝ)) * g x y := by
      have hy : t • y = (t - (r : ℝ)) • y + (r : ℝ) • y := by rw [← add_smul, sub_add_cancel]
      rw [hy, hg_add, hg_qsmul]
      ring
    have hbd := hg_abs_le q hq_rat_pos x ((t - (r : ℝ)) • y)
    rw [hf_real_smul] at hbd
    have htri : |g x (t • y) - t * g x y| ≤
        |g x ((t - (r : ℝ)) • y)| + |t - (r : ℝ)| * |g x y| := by
      rw [hsplit]
      calc
        |g x ((t - (r : ℝ)) • y) - (t - (r : ℝ)) * g x y|
            ≤ |g x ((t - (r : ℝ)) • y)| + |(t - (r : ℝ)) * g x y| := abs_sub _ _
        _ = |g x ((t - (r : ℝ)) • y)| + |t - (r : ℝ)| * |g x y| := by
            rw [abs_mul (t - (r : ℝ)) (g x y)]
    have hcalc : (q : ℝ)⁻¹ * ((t - (r : ℝ)) ^ 2 * f y) = (q : ℝ)⁻¹ * (t - (r : ℝ)) ^ 2 * f y := by
      ring
    linarith
  -- Construct the Hermitian sesquilinear form B(x, y) = g(x, y) - i g(x, i y)
  let B : (Fin n → ℂ) → (Fin n → ℂ) → ℂ :=
    fun x y => (g x y : ℂ) - Complex.I * (g x (Complex.I • y) : ℂ)
  have hB_herm : ∀ x y, star (B y x) = B x y := by
    intro x y
    simp only [B, star_sub, star_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
    rw [hg_symm y x, hg_symm y (Complex.I • x), hg_I_symm x y]
    simp [sub_eq_add_neg, mul_comm]
  have hB_add_right : ∀ x y z, B x (y + z) = B x y + B x z := by
    intro x y z
    simp only [B, smul_add, hg_add, Complex.ofReal_add]
    ring
  have hB_add_left : ∀ x y z, B (x + y) z = B x z + B y z := by
    intro x y z
    have h := congrArg star (hB_add_right z x y)
    simpa only [star_add, hB_herm] using h
  have hB_I_right : ∀ x y, B x (Complex.I • y) = Complex.I * B x y := by
    intro x y
    have hII : Complex.I • (Complex.I • y) = -y := by
      rw [smul_smul, Complex.I_mul_I, neg_one_smul]
    simp only [B, hII, hg_neg, Complex.ofReal_neg]
    ring_nf
    simp [Complex.I_sq]
  have hB_rsmul_right : ∀ (r : ℝ) x y, B x (r • y) = (r : ℂ) * B x y := by
    intro r x y
    have hcomm : Complex.I • (r • y) = r • (Complex.I • y) := by
      ext i; simp [Complex.real_smul]; ring
    simp only [B, hcomm, hg_rsmul, Complex.ofReal_mul]
    ring
  have hB_csmul_right : ∀ (c : ℂ) x y, B x (c • y) = c * B x y := by
    intro c x y
    have hc : c • y = c.re • y + c.im • (Complex.I • y) := by
      ext i
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Complex.real_smul]
      nth_rw 1 [← Complex.re_add_im c]
      ring
    rw [hc, hB_add_right, hB_rsmul_right, hB_rsmul_right, hB_I_right]
    nth_rw 3 [← Complex.re_add_im c]
    ring
  have hB_csmul_left : ∀ (c : ℂ) x y, B (c • x) y = star c * B x y := by
    intro c x y
    calc
      B (c • x) y = star (B y (c • x)) := (hB_herm _ _).symm
      _ = star (c * B y x) := by rw [hB_csmul_right]
      _ = star c * star (B y x) := by rw [star_mul']
      _ = star c * B x y := by rw [hB_herm]
  have hB_diag : ∀ x, B x x = ((2 * f x : ℝ) : ℂ) := by
    intro x
    simp [B, hg_diag, hg_I_diag]
  let Q : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => B (Pi.single i 1) (Pi.single j 1)
  have hQ_herm : Q.IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, Q, Matrix.of_apply]
    exact hB_herm (Pi.single i 1) (Pi.single j 1)
  have hB_sum_right : ∀ x (s : Finset (Fin n)) (v : Fin n → Fin n → ℂ),
      B x (∑ j ∈ s, v j) = ∑ j ∈ s, B x (v j) := by
    intro x s v
    classical
    induction s using Finset.induction_on with
    | empty => simp [B, hg_zero]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, hB_add_right, ih]
  have hB_sum_left : ∀ (s : Finset (Fin n)) (v : Fin n → Fin n → ℂ) y,
      B (∑ i ∈ s, v i) y = ∑ i ∈ s, B (v i) y := by
    intro s v y
    classical
    induction s using Finset.induction_on with
    | empty =>
      have h0 : B 0 y = 0 := by
        rw [← hB_herm, show B y 0 = 0 by simp [B, hg_zero], star_zero]
      simp [h0]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, hB_add_left, ih]
  have hQ_eq : ∀ x y : Fin n → ℂ, star x ⬝ᵥ Q *ᵥ y = B x y := by
    intro x y
    have hx : x = ∑ i : Fin n, x i • Pi.single i (1 : ℂ) := by
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    have hy : y = ∑ j : Fin n, y j • Pi.single j (1 : ℂ) := by
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hx, hy]
    rw [hB_sum_left]
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Q, Matrix.of_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hB_csmul_left, hB_sum_right, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hB_csmul_right]
    ring
  have hQ_psd : Q.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hQ_herm, fun x => ?_⟩
    rw [hQ_eq x x, hB_diag x]
    rw [Complex.le_def]
    exact ⟨by simp [hf_nonneg x], by simp⟩
  have hQ_repr : ∀ x : Fin n → ℂ, f x = (1 / 2 : ℝ) * (star x ⬝ᵥ Q *ᵥ x).re := by
    intro x
    rw [hQ_eq x x, hB_diag x, Complex.ofReal_re]
    ring
  refine ⟨Q, ⟨hQ_psd, hQ_repr⟩, ?_⟩
  intro Q' ⟨hQ'_psd, hQ'_repr⟩
  have hle1 : Q' ≤ Q := by
    rw [isHermitian_le_iff_re_dotProduct hQ'_psd.isHermitian hQ_herm]
    intro x
    have h1 := hQ'_repr x
    have h2 := hQ_repr x
    linarith
  have hle2 : Q ≤ Q' := by
    rw [isHermitian_le_iff_re_dotProduct hQ_herm hQ'_psd.isHermitian]
    intro x
    have h1 := hQ'_repr x
    have h2 := hQ_repr x
    linarith
  exact le_antisymm hle1 hle2

/-! ### Causality and gluing helpers for `L²_loc` inputs -/

private theorem memLpLocReal_indicator {m : ℕ} {T s : Set ℝ} (hs : MeasurableSet s)
    {u : ℝ → Fin m → ℂ} (hu : TauCeti.MemLpLocReal 2 T u) :
    TauCeti.MemLpLocReal 2 T (s.indicator u) := by
  rw [TauCeti.memLpLocReal_iff] at hu ⊢
  exact fun K hKT hK => (hu K hKT hK).indicator hs.nullMeasurableSet

private theorem supplyRate_smul {m : ℕ} (c : ℂ) (u y : ℝ → Fin m → ℂ) (t : ℝ) :
    supplyRate (fun s => c • u s) (fun s => c • y s) t = ‖c‖ ^ 2 * supplyRate u y t := by
  simp only [supplyRate_apply, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  have hcc : star c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_mul', Complex.norm_eq_sqrt_sq_add_sq]
    simp
  calc
    (c * (star c * (star (y t) ⬝ᵥ u t))).re
        = ((star c * c) * (star (y t) ⬝ᵥ u t)).re := by congr 1; ring
    _ = (((‖c‖ ^ 2 : ℝ) : ℂ) * (star (y t) ⬝ᵥ u t)).re := by rw [hcc]
    _ = ‖c‖ ^ 2 * (star (y t) ⬝ᵥ u t).re := Complex.re_ofReal_mul _ _

private theorem supplyRate_parallelogram {m : ℕ} (u₁ u₂ y₁ y₂ : ℝ → Fin m → ℂ) (t : ℝ) :
    supplyRate (u₁ + u₂) (y₁ + y₂) t + supplyRate (u₁ - u₂) (y₁ - y₂) t =
      2 * supplyRate u₁ y₁ t + 2 * supplyRate u₂ y₂ t := by
  simp only [supplyRate_apply, Pi.add_apply, Pi.sub_apply, star_add, star_sub,
    add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub,
    Complex.add_re, Complex.sub_re]
  ring

private theorem intervalIntegral_supplyRate_congr_ae {m : ℕ} {a b : ℝ} (hab : a ≤ b)
    {u₁ u₂ y₁ y₂ : ℝ → Fin m → ℂ}
    (hu : u₁ =ᵐ[volume.restrict (Icc a b)] u₂)
    (hy : y₁ =ᵐ[volume.restrict (Icc a b)] y₂) :
    ∫ t in a..b, supplyRate u₁ y₁ t = ∫ t in a..b, supplyRate u₂ y₂ t := by
  refine intervalIntegral.integral_congr_ae ?_
  rw [uIoc_of_le hab]
  have hu' := (ae_restrict_iff' measurableSet_Icc).mp hu
  have hy' := (ae_restrict_iff' measurableSet_Icc).mp hy
  filter_upwards [hu', hy'] with t htu hty ht
  have ht_Icc : t ∈ Icc a b := Ioc_subset_Icc_self ht
  simp only [supplyRate_apply, htu ht_Icc, hty ht_Icc]

/-- Extending a trajectory from `[t₀, t₁]` to `[t₀, t₂]` by zero input on `(t₁, t₂]` leaves the
supplied energy unchanged by causality. -/
private theorem exists_sol_extend_zero {n m : ℕ} {T : Set ℝ} (hT : IsOpenInterval T)
    (sys : LTVSystem n m T) {t₀ t₁ t₂ : ℝ} (ht₀ : t₀ ∈ T) (ht₁ : t₁ ∈ T) (ht₂ : t₂ ∈ T)
    (h01 : t₀ ≤ t₁) (h12 : t₁ ≤ t₂)
    {x : ℝ → Fin n → ℂ} {u y : ℝ → Fin m → ℂ} {x₀ : Fin n → ℂ}
    (hsol : IsStateInputOutputSol sys x u y) (hx₀ : x t₀ = x₀) :
    ∃ (x' : ℝ → Fin n → ℂ) (u' y' : ℝ → Fin m → ℂ),
      IsStateInputOutputSol sys x' u' y' ∧ x' t₀ = x₀ ∧
      ∫ t in t₀..t₂, supplyRate u' y' t = ∫ t in t₀..t₁, supplyRate u y t := by
  have hu : TauCeti.MemLpLocReal 2 T u := (isStateInputOutputSol_iff.mp hsol).2.1
  let u' : ℝ → Fin m → ℂ := (Iic t₁).indicator u
  have hu' : TauCeti.MemLpLocReal 2 T u' := memLpLocReal_indicator measurableSet_Iic hu
  obtain ⟨x', y', hsol', hx'₀⟩ := solution_tv_exists hT sys ht₀ x₀ hu'
  have hu_eq : u' =ᵐ[volume.restrict (Icc t₀ t₁)] u := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Icc]
    exact Filter.Eventually.of_forall fun t ht => Set.indicator_of_mem ht.2 u
  have hy_eq : y' =ᵐ[volume.restrict (Icc t₀ t₁)] y :=
    (solution_tv_causal hT hsol' hsol ht₀ ht₁ h01 (hx'₀.trans hx₀.symm) hu_eq).2
  have hsol'' := isStateInputOutputSol_iff.mp hsol'
  have hsup' : TauCeti.MemLpLocReal 1 T (supplyRate u' y') :=
    memLpLocReal_supplyRate hsol''.2.1 hsol''.2.2.1
  have hint01 : IntervalIntegrable (supplyRate u' y') volume t₀ t₁ :=
    memLpLocReal_one_intervalIntegrable hT hsup' ht₀ ht₁
  have hint12 : IntervalIntegrable (supplyRate u' y') volume t₁ t₂ :=
    memLpLocReal_one_intervalIntegrable hT hsup' ht₁ ht₂
  have hsplit : ∫ t in t₀..t₂, supplyRate u' y' t =
      (∫ t in t₀..t₁, supplyRate u' y' t) + (∫ t in t₁..t₂, supplyRate u' y' t) :=
    (intervalIntegral.integral_add_adjacent_intervals hint01 hint12).symm
  have hpart1 : ∫ t in t₀..t₁, supplyRate u' y' t = ∫ t in t₀..t₁, supplyRate u y t :=
    intervalIntegral_supplyRate_congr_ae h01 hu_eq hy_eq
  have hpart2 : ∫ t in t₁..t₂, supplyRate u' y' t = 0 := by
    have hzero : ∫ t in t₁..t₂, supplyRate u' y' t = ∫ _ in t₁..t₂, (0 : ℝ) := by
      refine intervalIntegral.integral_congr_ae ?_
      rw [uIoc_of_le h12]
      exact Filter.Eventually.of_forall fun t ht => by
        have hnot : t ∉ Iic t₁ := not_le.mpr ht.1
        simp [supplyRate_apply, u', Set.indicator_of_notMem hnot]
    rw [hzero, intervalIntegral.integral_zero]
  refine ⟨x', u', y', hsol', hx'₀, ?_⟩
  rw [hsplit, hpart1, hpart2, add_zero]

/-- Dissipation inequality for the real-valued available storage whenever it is finite on `T`. -/
private theorem availableStorage_dissipation {n m : ℕ} {T : Set ℝ} (hT : IsOpenInterval T)
    (sys : LTVSystem n m T)
    (hfin : ∀ t₀ ∈ T, ∀ x₀ : Fin n → ℂ, availableStorage sys t₀ x₀ < ⊤)
    {x : ℝ → Fin n → ℂ} {u y : ℝ → Fin m → ℂ}
    (hsol : IsStateInputOutputSol sys x u y)
    {t₀ t₁ : ℝ} (ht₀ : t₀ ∈ T) (ht₁ : t₁ ∈ T) (h01 : t₀ ≤ t₁) :
    (availableStorage sys t₁ (x t₁)).toReal - (availableStorage sys t₀ (x t₀)).toReal ≤
      ∫ t in t₀..t₁, supplyRate u y t := by
  have hgoal : availableStorage sys t₁ (x t₁) ≤
      (((availableStorage sys t₀ (x t₀)).toReal +
        ∫ t in t₀..t₁, supplyRate u y t : ℝ) : EReal) := by
    refine availableStorage_le fun t₂ xw w yw ht₂ h12 hsol_w hxw_init => ?_
    have hu : TauCeti.MemLpLocReal 2 T u := (isStateInputOutputSol_iff.mp hsol).2.1
    have hw : TauCeti.MemLpLocReal 2 T w := (isStateInputOutputSol_iff.mp hsol_w).2.1
    let ug : ℝ → Fin m → ℂ := (Iic t₁).indicator u + (Ioi t₁).indicator w
    have hug : TauCeti.MemLpLocReal 2 T ug :=
      (memLpLocReal_indicator measurableSet_Iic hu).add
        (memLpLocReal_indicator measurableSet_Ioi hw)
    obtain ⟨xg, yg, hsol_g, hxg_init⟩ := solution_tv_exists hT sys ht₀ (x t₀) hug
    have hu_eq1 : ug =ᵐ[volume.restrict (Icc t₀ t₁)] u := by
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Icc]
      exact Filter.Eventually.of_forall fun t ht => by
        have hmem : t ∈ Iic t₁ := Set.mem_Iic.mpr ht.2
        have hnot : t ∉ Ioi t₁ := not_lt.mpr ht.2
        simp [ug, Set.indicator_of_mem hmem, Set.indicator_of_notMem hnot]
    have hcausal1 := solution_tv_causal hT hsol_g hsol ht₀ ht₁ h01 hxg_init hu_eq1
    have hxg_t1 : xg t₁ = xw t₁ := by
      rw [hcausal1.1 (right_mem_Icc.mpr h01), hxw_init]
    have hu_eq2 : ug =ᵐ[volume.restrict (Icc t₁ t₂)] w := by
      rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc, Filter.EventuallyEq,
        ae_restrict_iff' measurableSet_Ioc]
      exact Filter.Eventually.of_forall fun t ht => by
        have hmem : t ∈ Ioi t₁ := Set.mem_Ioi.mpr ht.1
        have hnot : t ∉ Iic t₁ := not_le.mpr ht.1
        simp [ug, Set.indicator_of_notMem hnot, Set.indicator_of_mem hmem]
    have hcausal2 := solution_tv_causal hT hsol_g hsol_w ht₁ ht₂ h12 hxg_t1 hu_eq2
    have hsol_g' := isStateInputOutputSol_iff.mp hsol_g
    have hsup_g : TauCeti.MemLpLocReal 1 T (supplyRate ug yg) :=
      memLpLocReal_supplyRate hsol_g'.2.1 hsol_g'.2.2.1
    have hint01 : IntervalIntegrable (supplyRate ug yg) volume t₀ t₁ :=
      memLpLocReal_one_intervalIntegrable hT hsup_g ht₀ ht₁
    have hint12 : IntervalIntegrable (supplyRate ug yg) volume t₁ t₂ :=
      memLpLocReal_one_intervalIntegrable hT hsup_g ht₁ ht₂
    have hsplit : ∫ t in t₀..t₂, supplyRate ug yg t =
        (∫ t in t₀..t₁, supplyRate u y t) + (∫ t in t₁..t₂, supplyRate w yw t) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals hint01 hint12,
        intervalIntegral_supplyRate_congr_ae h01 hu_eq1 hcausal1.2,
        intervalIntegral_supplyRate_congr_ae h12 hu_eq2 hcausal2.2]
    have hle_t0 : ((-(∫ t in t₀..t₂, supplyRate ug yg t) : ℝ) : EReal) ≤
        availableStorage sys t₀ (x t₀) :=
      le_availableStorage ht₂ (h01.trans h12) hsol_g hxg_init
    rw [← availableStorage_coe_toReal hT ht₀ (hfin t₀ ht₀ (x t₀)), EReal.coe_le_coe_iff] at hle_t0
    rw [EReal.coe_le_coe_iff]
    linarith
  rw [← availableStorage_coe_toReal hT ht₁ (hfin t₁ ht₁ (x t₁)), EReal.coe_le_coe_iff] at hgoal
  linarith

/-! ### Characterization of passivity via the available storage -/

/-- Equivalence of passivity, lower boundedness of the supplied energy, finiteness of the
available storage, and positive semidefinite quadratic representation of the available storage. -/
theorem availableStorage_tfae {n m : ℕ} {T : Set ℝ} (hT : IsOpenInterval T)
    (sys : LTVSystem n m T) :
    List.TFAE [
      IsPassive sys,
      ∃ β : ℝ → (Fin n → ℂ) → ℝ, ∀ x u y, IsStateInputOutputSol sys x u y →
        ∀ t₀ ∈ T, ∀ t₁ ∈ T, t₀ ≤ t₁ → β t₀ (x t₀) ≤ ∫ t in t₀..t₁, supplyRate u y t,
      ∀ t₀ ∈ T, ∀ x₀ : Fin n → ℂ, availableStorage sys t₀ x₀ < ⊤,
      ∃ Q : ℝ → Matrix (Fin n) (Fin n) ℂ, (∀ t ∈ T, (Q t).PosSemidef) ∧
        ∀ t₀ ∈ T, ∀ x₀ : Fin n → ℂ, availableStorage sys t₀ x₀ = (quadStorage Q t₀ x₀ : EReal)
    ] := by
  tfae_have 1 → 2 := by
    intro hpass
    obtain ⟨V, hV⟩ := isPassive_iff.mp hpass
    rw [isStorageFunction_iff] at hV
    refine ⟨fun t x => -V t x, fun x u y hsol t₀ ht₀ t₁ ht₁ hle => ?_⟩
    have hdiss := hV.2.2 x u y hsol t₀ ht₀ t₁ ht₁ hle
    have hnonneg := hV.1 t₁ ht₁ (x t₁)
    linarith
  tfae_have 2 → 3 := by
    rintro ⟨β, hβ⟩ t₀ ht₀ x₀
    have hle : availableStorage sys t₀ x₀ ≤ ((-β t₀ x₀ : ℝ) : EReal) := by
      refine availableStorage_le fun t₁ x u y ht₁ hle hsol hx₀ => ?_
      rw [EReal.coe_le_coe_iff]
      have h := hβ x u y hsol t₀ ht₀ t₁ ht₁ hle
      rw [hx₀] at h
      linarith
    exact lt_of_le_of_lt hle (EReal.coe_lt_top _)
  tfae_have 3 → 4 := by
    intro hfin
    have hpoint : ∀ t₀ ∈ T, ∃ Q₀ : Matrix (Fin n) (Fin n) ℂ,
        Q₀.PosSemidef ∧ ∀ x₀ : Fin n → ℂ,
          (availableStorage sys t₀ x₀).toReal = (1 / 2 : ℝ) * (star x₀ ⬝ᵥ Q₀ *ᵥ x₀).re := by
      intro t₀ ht₀
      let f : (Fin n → ℂ) → ℝ := fun x₀ => (availableStorage sys t₀ x₀).toReal
      have hf_coe : ∀ x₀, (f x₀ : EReal) = availableStorage sys t₀ x₀ := fun x₀ =>
        availableStorage_coe_toReal hT ht₀ (hfin t₀ ht₀ x₀)
      have hf_nonneg : ∀ x₀, 0 ≤ f x₀ := fun x₀ =>
        EReal.toReal_nonneg (availableStorage_nonneg hT sys ht₀ x₀)
      have hf_smul_le : ∀ (c : ℂ), c ≠ 0 → ∀ x₀, f (c • x₀) ≤ ‖c‖ ^ 2 * f x₀ := by
        intro c hc x₀
        have hc_pos : 0 < ‖c‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hc)
        have hle : availableStorage sys t₀ (c • x₀) ≤ ((‖c‖ ^ 2 * f x₀ : ℝ) : EReal) := by
          refine availableStorage_le fun t₁ x u y ht₁ hle hsol hx₀ => ?_
          have hsol_inv := IsStateInputOutputSol.smul hT.isOpen c⁻¹ hsol
          have hinit_inv : (fun t => c⁻¹ • x t) t₀ = x₀ := by
            simp [hx₀, inv_smul_smul₀ hc]
          have hbound := le_availableStorage ht₁ hle hsol_inv hinit_inv
          rw [← hf_coe x₀, EReal.coe_le_coe_iff] at hbound
          have hint_eq : ∫ t in t₀..t₁, supplyRate (fun s => c⁻¹ • u s) (fun s => c⁻¹ • y s) t =
              ‖c⁻¹‖ ^ 2 * ∫ t in t₀..t₁, supplyRate u y t := by
            simp_rw [supplyRate_smul]
            exact intervalIntegral.integral_const_mul _ _
          rw [hint_eq, norm_inv, inv_pow] at hbound
          rw [EReal.coe_le_coe_iff]
          have hmul := mul_le_mul_of_nonneg_left hbound hc_pos.le
          have hcancel : ‖c‖ ^ 2 * -((‖c‖ ^ 2)⁻¹ * ∫ t in t₀..t₁, supplyRate u y t) =
              -(∫ t in t₀..t₁, supplyRate u y t) := by
            field_simp [hc_pos.ne']
          linarith
        rwa [← hf_coe (c • x₀), EReal.coe_le_coe_iff] at hle
      have hf_smul : ∀ (c : ℂ) (x₀ : Fin n → ℂ), f (c • x₀) = ‖c‖ ^ 2 * f x₀ := by
        intro c x₀
        by_cases hc : c = 0
        · subst hc
          have h2 : f ((2 : ℂ) • (0 : Fin n → ℂ)) ≤ ‖(2 : ℂ)‖ ^ 2 * f 0 :=
            hf_smul_le 2 (by norm_num) 0
          have hhalf : f ((2⁻¹ : ℂ) • (0 : Fin n → ℂ)) ≤ ‖(2⁻¹ : ℂ)‖ ^ 2 * f 0 :=
            hf_smul_le 2⁻¹ (by norm_num) 0
          simp only [smul_zero, zero_smul, norm_zero, sq, zero_mul, norm_inv,
            Complex.norm_ofNat] at hhalf ⊢
          linarith [hf_nonneg 0]
        · have h1 := hf_smul_le c hc x₀
          have h2 := hf_smul_le c⁻¹ (inv_ne_zero hc) (c • x₀)
          rw [inv_smul_smul₀ hc, norm_inv, inv_pow] at h2
          have hc_pos : 0 < ‖c‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hc)
          have h3 := mul_le_mul_of_nonneg_left h2 hc_pos.le
          have hcancel : ‖c‖ ^ 2 * ((‖c‖ ^ 2)⁻¹ * f (c • x₀)) = f (c • x₀) := by
            field_simp [hc_pos.ne']
          linarith
      have hf_para_ge : ∀ x₀ y₀ : Fin n → ℂ, 2 * f x₀ + 2 * f y₀ ≤ f (x₀ + y₀) + f (x₀ - y₀) := by
        intro x₀ y₀
        suffices h : ∀ ε > 0, 2 * f x₀ + 2 * f y₀ - 4 * ε ≤ f (x₀ + y₀) + f (x₀ - y₀) by
          by_contra hlt
          push Not at hlt
          have hε : 0 < (2 * f x₀ + 2 * f y₀ - (f (x₀ + y₀) + f (x₀ - y₀))) / 8 := by linarith
          linarith [h _ hε]
        intro ε hε
        obtain ⟨t₁, x₁, u₁, y₁, ht₁, h01, hsol₁, hx₁, hgt₁⟩ :=
          availableStorage_exists_gt hT ht₀ (hfin t₀ ht₀ x₀) hε
        obtain ⟨t₂, x₂, u₂, y₂, ht₂, h02, hsol₂, hx₂, hgt₂⟩ :=
          availableStorage_exists_gt hT ht₀ (hfin t₀ ht₀ y₀) hε
        let tM : ℝ := max t₁ t₂
        have htM : tM ∈ T := by
          rcases le_total t₁ t₂ with h | h
          · simpa [tM, max_eq_right h] using ht₂
          · simpa [tM, max_eq_left h] using ht₁
        have h0M : t₀ ≤ tM := h01.trans (le_max_left t₁ t₂)
        obtain ⟨x₁', u₁', y₁', hsol₁', hx₁', heq₁⟩ :=
          exists_sol_extend_zero hT sys ht₀ ht₁ htM h01 (le_max_left t₁ t₂) hsol₁ hx₁
        obtain ⟨x₂', u₂', y₂', hsol₂', hx₂', heq₂⟩ :=
          exists_sol_extend_zero hT sys ht₀ ht₂ htM h02 (le_max_right t₁ t₂) hsol₂ hx₂
        have hsol_add := IsStateInputOutputSol.add hT.isOpen hsol₁' hsol₂'
        have hsol_sub := IsStateInputOutputSol.sub hT.isOpen hsol₁' hsol₂'
        have hle_add := le_availableStorage (x₀ := x₀ + y₀) htM h0M hsol_add
          (by simp [hx₁', hx₂'])
        have hle_sub := le_availableStorage (x₀ := x₀ - y₀) htM h0M hsol_sub
          (by simp [hx₁', hx₂'])
        rw [← hf_coe (x₀ + y₀), EReal.coe_le_coe_iff] at hle_add
        rw [← hf_coe (x₀ - y₀), EReal.coe_le_coe_iff] at hle_sub
        have hs1 := isStateInputOutputSol_iff.mp hsol₁'
        have hs2 := isStateInputOutputSol_iff.mp hsol₂'
        have hsa := isStateInputOutputSol_iff.mp hsol_add
        have hss := isStateInputOutputSol_iff.mp hsol_sub
        have hi1 : IntervalIntegrable (supplyRate u₁' y₁') volume t₀ tM :=
          memLpLocReal_one_intervalIntegrable hT (memLpLocReal_supplyRate hs1.2.1 hs1.2.2.1)
            ht₀ htM
        have hi2 : IntervalIntegrable (supplyRate u₂' y₂') volume t₀ tM :=
          memLpLocReal_one_intervalIntegrable hT (memLpLocReal_supplyRate hs2.2.1 hs2.2.2.1)
            ht₀ htM
        have hia : IntervalIntegrable (supplyRate (u₁' + u₂') (y₁' + y₂')) volume t₀ tM :=
          memLpLocReal_one_intervalIntegrable hT (memLpLocReal_supplyRate hsa.2.1 hsa.2.2.1)
            ht₀ htM
        have his : IntervalIntegrable (supplyRate (u₁' - u₂') (y₁' - y₂')) volume t₀ tM :=
          memLpLocReal_one_intervalIntegrable hT (memLpLocReal_supplyRate hss.2.1 hss.2.2.1)
            ht₀ htM
        have hpara_int :
            (∫ t in t₀..tM, supplyRate (u₁' + u₂') (y₁' + y₂') t) +
              (∫ t in t₀..tM, supplyRate (u₁' - u₂') (y₁' - y₂') t) =
              2 * (∫ t in t₀..tM, supplyRate u₁' y₁' t) +
                2 * (∫ t in t₀..tM, supplyRate u₂' y₂' t) := by
          rw [← intervalIntegral.integral_add hia his]
          have hcongr : ∫ t in t₀..tM,
              (supplyRate (u₁' + u₂') (y₁' + y₂') t + supplyRate (u₁' - u₂') (y₁' - y₂') t) =
              ∫ t in t₀..tM, (2 * supplyRate u₁' y₁' t + 2 * supplyRate u₂' y₂' t) :=
            intervalIntegral.integral_congr fun t _ => supplyRate_parallelogram u₁' u₂' y₁' y₂' t
          rw [hcongr, intervalIntegral.integral_add (hi1.const_mul 2) (hi2.const_mul 2),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
        change f x₀ - ε < -(∫ t in t₀..t₁, supplyRate u₁ y₁ t) at hgt₁
        change f y₀ - ε < -(∫ t in t₀..t₂, supplyRate u₂ y₂ t) at hgt₂
        linarith
      have hf_para : ∀ x₀ y₀ : Fin n → ℂ,
          f (x₀ + y₀) + f (x₀ - y₀) = 2 * f x₀ + 2 * f y₀ := by
        intro x₀ y₀
        have hge := hf_para_ge x₀ y₀
        let a : Fin n → ℂ := (2⁻¹ : ℂ) • (x₀ + y₀)
        let b : Fin n → ℂ := (2⁻¹ : ℂ) • (x₀ - y₀)
        have hab1 : a + b = x₀ := by
          ext i; simp only [a, b, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
        have hab2 : a - b = y₀ := by
          ext i; simp only [a, b, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
        have hle := hf_para_ge a b
        rw [hab1, hab2] at hle
        have hfa : f a = (1 / 4 : ℝ) * f (x₀ + y₀) := by
          simp only [a, hf_smul, norm_inv, Complex.norm_ofNat]; ring
        have hfb : f b = (1 / 4 : ℝ) * f (x₀ - y₀) := by
          simp only [b, hf_smul, norm_inv, Complex.norm_ofNat]; ring
        rw [hfa, hfb] at hle
        linarith
      obtain ⟨Q₀, ⟨hQ₀_psd, hQ₀_eq⟩, _⟩ :=
        herm_quadForm_of_parallelogram f hf_nonneg hf_smul hf_para
      exact ⟨Q₀, hQ₀_psd, hQ₀_eq⟩
    classical
    let Q : ℝ → Matrix (Fin n) (Fin n) ℂ :=
      fun t => if ht : t ∈ T then (hpoint t ht).choose else 0
    refine ⟨Q, fun t ht => ?_, fun t₀ ht₀ x₀ => ?_⟩
    · simp only [Q]
      split_ifs
      exact (hpoint t ht).choose_spec.1
    · have hspec := (hpoint t₀ ht₀).choose_spec.2 x₀
      rw [← availableStorage_coe_toReal hT ht₀ (hfin t₀ ht₀ x₀)]
      congr 1
      simp only [quadStorage_apply, Q]
      split_ifs
      exact hspec
  tfae_have 4 → 1 := by
    rintro ⟨Q, hQ_psd, hQ_eq⟩
    rw [isPassive_iff]
    refine ⟨quadStorage Q, ?_⟩
    have hfin : ∀ t₀ ∈ T, ∀ x₀ : Fin n → ℂ, availableStorage sys t₀ x₀ < ⊤ := by
      intro t₀ ht₀ x₀
      rw [hQ_eq t₀ ht₀ x₀]
      exact EReal.coe_lt_top _
    rw [isStorageFunction_iff]
    refine ⟨fun t ht x => quadStorage_nonneg (hQ_psd t ht) x,
      fun t _ => quadStorage_zero Q t, ?_⟩
    intro x u y hsol t₀ ht₀ t₁ ht₁ h01
    have hdiss := availableStorage_dissipation hT sys hfin hsol ht₀ ht₁ h01
    rw [hQ_eq t₁ ht₁ (x t₁), hQ_eq t₀ ht₀ (x t₀), EReal.toReal_coe, EReal.toReal_coe] at hdiss
    exact hdiss
  tfae_finish

/-- For any passive LTV system, the real-valued available storage `(t, x) ↦ V_a(t, x)` is a
storage function. -/
theorem availableStorage_isStorageFunction {n m : ℕ} {T : Set ℝ} (hT : IsOpenInterval T)
    (sys : LTVSystem n m T) (hpass : IsPassive sys) :
    IsStorageFunction sys (fun t x => (availableStorage sys t x).toReal) := by
  have hfin : ∀ t₀ ∈ T, ∀ x₀ : Fin n → ℂ, availableStorage sys t₀ x₀ < ⊤ :=
    (availableStorage_tfae hT sys).out 1 3 |>.mp hpass
  obtain ⟨Q, _, hQ_eq⟩ := (availableStorage_tfae hT sys).out 1 4 |>.mp hpass
  rw [isStorageFunction_iff]
  refine ⟨fun t ht x => EReal.toReal_nonneg (availableStorage_nonneg hT sys ht x),
    fun t ht => ?_, fun x u y hsol t₀ ht₀ t₁ ht₁ h01 =>
      availableStorage_dissipation hT sys hfin hsol ht₀ ht₁ h01⟩
  rw [hQ_eq t ht 0, EReal.toReal_coe, quadStorage_zero]

/-! ### Minimality and regularity of the available storage -/

/-- The available storage of a passive LTV system is a quadratic storage function `V_Q` with
`Q ∈ AUC_loc(T, S_+^n(ℂ))`, and is minimal among all storage functions of the system. -/
theorem availableStorage_minimum_and_auc {n m : ℕ} {T : Set ℝ} (hT : IsOpenInterval T)
    (sys : LTVSystem n m T) (hpass : IsPassive sys) :
    ∃ Q : ℝ → Matrix (Fin n) (Fin n) ℂ,
      (∀ t ∈ T, (Q t).PosSemidef) ∧
      IsMatrixAUCLoc T Q ∧
      IsStorageFunction sys (quadStorage Q) ∧
      (∀ t₀ ∈ T, ∀ x₀ : Fin n → ℂ,
        availableStorage sys t₀ x₀ = (quadStorage Q t₀ x₀ : EReal)) ∧
      (∀ V, IsStorageFunction sys V →
        ∀ t₀ ∈ T, ∀ x₀ : Fin n → ℂ, quadStorage Q t₀ x₀ ≤ V t₀ x₀) := by
  obtain ⟨Q, hQ_psd, hQ_eq⟩ := (availableStorage_tfae hT sys).out 1 4 |>.mp hpass
  have hVa_stor := availableStorage_isStorageFunction hT sys hpass
  have hQ_stor : IsStorageFunction sys (quadStorage Q) := by
    rw [isStorageFunction_iff] at hVa_stor ⊢
    refine ⟨fun t ht x => quadStorage_nonneg (hQ_psd t ht) x,
      fun t _ => quadStorage_zero Q t, fun x u y hsol t₀ ht₀ t₁ ht₁ hle => ?_⟩
    have hdiss := hVa_stor.2.2 x u y hsol t₀ ht₀ t₁ ht₁ hle
    rw [hQ_eq t₁ ht₁ (x t₁), hQ_eq t₀ ht₀ (x t₀), EReal.toReal_coe, EReal.toReal_coe] at hdiss
    exact hdiss
  have hQ_auc : IsMatrixAUCLoc T Q := storageFunction_auc hT sys hQ_psd hQ_stor
  have hmin : ∀ V, IsStorageFunction sys V →
      ∀ t₀ ∈ T, ∀ x₀ : Fin n → ℂ, quadStorage Q t₀ x₀ ≤ V t₀ x₀ := by
    intro V hV t₀ ht₀ x₀
    rw [isStorageFunction_iff] at hV
    have hle : availableStorage sys t₀ x₀ ≤ (V t₀ x₀ : EReal) := by
      refine availableStorage_le fun t₁ x u y ht₁ h01 hsol hx₀ => ?_
      rw [EReal.coe_le_coe_iff]
      have hdiss := hV.2.2 x u y hsol t₀ ht₀ t₁ ht₁ h01
      have hnonneg := hV.1 t₁ ht₁ (x t₁)
      rw [hx₀] at hdiss
      linarith
    rw [hQ_eq t₀ ht₀ x₀, EReal.coe_le_coe_iff] at hle
    exact hle
  exact ⟨Q, hQ_psd, hQ_auc, hQ_stor, hQ_eq, hmin⟩

/-- Every passive LTV system admits a quadratic storage function `V_Q` with
`Q ∈ AUC_loc(T, S_+^n(ℂ))`. -/
theorem passive_exists_quadraticStorage {n m : ℕ} {T : Set ℝ} (hT : IsOpenInterval T)
    (sys : LTVSystem n m T) (hpass : IsPassive sys) :
    ∃ Q : ℝ → Matrix (Fin n) (Fin n) ℂ,
      (∀ t ∈ T, (Q t).PosSemidef) ∧
      IsMatrixAUCLoc T Q ∧
      IsStorageFunction sys (quadStorage Q) := by
  obtain ⟨Q, hQ_psd, hQ_auc, hQ_stor, _, _⟩ := availableStorage_minimum_and_auc hT sys hpass
  exact ⟨Q, hQ_psd, hQ_auc, hQ_stor⟩

end Papers.arxiv_2412_16347
