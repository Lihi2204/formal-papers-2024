module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Ali Khan, Raviraj Adve, "Percentile
   Optimization in Wireless Networks- Part I: Power Control for Max-Min-Rate to Sum-Rate
   Maximization (and Everything in Between)", arXiv:2403.16344 (v1),
   https://arxiv.org/abs/2403.16344v1, DOI: https://doi.org/10.1109/TSP.2024.3372250. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2403_16344.PercentileProperties

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quadratic and Logarithmic Fractional Transforms for SLqP Optimization

Formalizes the quadratic fractional transform (QFT) and logarithmic fractional transform (LFT)
reformulations and block-concavity theory of Section IV-B and Appendix B of `arXiv:2403.16344v1`
under standard Lean axioms.

## Main declarations

- **Lemma 1 (Quadratic Fractional Transform)**:
  `Papers.arxiv_2403_16344.quadFracAux`, `Papers.arxiv_2403_16344.quadFracAux_eq_sub_sq`,
  `Papers.arxiv_2403_16344.strictConcaveOn_quadFracAux`,
  `Papers.arxiv_2403_16344.hasDerivAt_quadFracAux`,
  `Papers.arxiv_2403_16344.quadFracAux_le_div`,
  `Papers.arxiv_2403_16344.quadFracAux_eq_div_iff`,
  `Papers.arxiv_2403_16344.quadFracAux_isMaxOn_iff`,
  `Papers.arxiv_2403_16344.quadFracAux_sSup_eq`.
- **Theorem 2 & Appendix B (QFT SLqP Equivalence)**:
  `Papers.arxiv_2403_16344.qftInnerArg`, `Papers.arxiv_2403_16344.qftAuxRate`,
  `Papers.arxiv_2403_16344.qftAuxObj`, `Papers.arxiv_2403_16344.qftFeasibleDomain`,
  `Papers.arxiv_2403_16344.qftOptX`, `Papers.arxiv_2403_16344.qftAuxObj_le_shortTermSLqPObj`,
  `Papers.arxiv_2403_16344.qft_isMaxOn_iff`, `Papers.arxiv_2403_16344.qft_sSup_eq`.
- **Remark 8 & Remark 9 (Non-Uniqueness, Unique Rate Equivalence, and QFT Block Concavity)**:
  `Papers.arxiv_2403_16344.exists_infinite_qftAuxObj_maximizers_ne_qftOptX`,
  `Papers.arxiv_2403_16344.qftAuxRate_eq_interfRate_iff_eq_qftOptX`,
  `Papers.arxiv_2403_16344.qftAuxObj_full_eq_shortTermSLqPObj_iff_eq_qftOptX`,
  `Papers.arxiv_2403_16344.convex_shortTermFeasibleSet_qftInnerArg_pos`,
  `Papers.arxiv_2403_16344.concaveOn_qftAuxObj`.
- **Theorem 5 (Logarithmic Fractional Transform)**:
  `Papers.arxiv_2403_16344.logFracAux`, `Papers.arxiv_2403_16344.logFracAux_eq_log_add_gap`,
  `Papers.arxiv_2403_16344.strictConcaveOn_logFracAux`,
  `Papers.arxiv_2403_16344.hasDerivAt_logFracAux`, `Papers.arxiv_2403_16344.logFracAux_le_log`,
  `Papers.arxiv_2403_16344.logFracAux_eq_log_iff`,
  `Papers.arxiv_2403_16344.logFracAux_isMaxOn_iff`,
  `Papers.arxiv_2403_16344.logFracAux_sSup_eq`.
- **Theorem 6 & Remark 10 (LFT SLqP Equivalence and Block Concavity)**:
  `Papers.arxiv_2403_16344.lftAuxRate`, `Papers.arxiv_2403_16344.lftAuxObj`,
  `Papers.arxiv_2403_16344.lftFeasibleDomain`, `Papers.arxiv_2403_16344.lftOptX`,
  `Papers.arxiv_2403_16344.lftAuxObj_le_shortTermSLqPObj`,
  `Papers.arxiv_2403_16344.lft_isMaxOn_iff`, `Papers.arxiv_2403_16344.lft_sSup_eq`,
  `Papers.arxiv_2403_16344.concaveOn_lftAuxObj`.

## Source correspondence

- `bare_jrnl.tex` (`arXiv:2403.16344v1`, Section IV-B, lines
  565–740, and Appendix B, lines 943–955 and 993–996): `\label{quadratic_transform}`, and
  `\label{h_quad_proof}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_16344

private lemma csSup_eq_of_upperBounds_eq {t₁ t₂ : Set ℝ} (h₁ : t₁.Nonempty) (h₂ : t₂.Nonempty)
    (hub : upperBounds t₁ = upperBounds t₂) : sSup t₁ = sSup t₂ := by
  by_cases hb₂ : BddAbove t₂
  · have hb₁ : BddAbove t₁ := by rwa [BddAbove, hub]
    have hm₂ : sSup t₂ ∈ upperBounds t₁ := by rw [hub]; exact fun _ hy ↦ le_csSup hb₂ hy
    have hm₁ : sSup t₁ ∈ upperBounds t₂ := by rw [← hub]; exact fun _ hy ↦ le_csSup hb₁ hy
    exact le_antisymm (csSup_le h₁ hm₂) (csSup_le h₂ hm₁)
  · have hb₁ : ¬ BddAbove t₁ := by rwa [BddAbove, hub]
    rw [Real.sSup_of_not_bddAbove hb₁, Real.sSup_of_not_bddAbove hb₂]

private lemma concaveOn_slqp_comp {P : Type*} [AddCommGroup P] [Module ℝ P] {K : ℕ} (m : ℕ)
    {S : Set P} (hS : Convex ℝ S) {r : P → Fin K → ℝ}
    (hr : ∀ k, ConcaveOn ℝ S (fun p ↦ r p k)) : ConcaveOn ℝ S (fun p ↦ slqp m (r p)) := by
  refine ⟨hS, fun p₁ hp₁ p₂ hp₂ a b ha hb hab ↦ ?_⟩
  exact ((concaveOn_slqp m).2 trivial trivial ha hb hab).trans
    (slqp_mono m fun k ↦ (hr k).2 hp₁ hp₂ ha hb hab)

private lemma nonneg_of_mem_shortTerm {K : ℕ} {Pmax : ℝ} {p : Fin K → ℝ}
    (hp : p ∈ shortTermFeasibleSet K Pmax) (j : Fin K) : 0 ≤ p j :=
  (mem_shortTermFeasibleSet_iff.mp hp j).1

/-! ### 1. Quadratic Fractional Transform -/

/-- Auxiliary objective $2 x \sqrt{A(p)} - x^2 B(p)$ of the quadratic fractional transform. -/
noncomputable def quadFracAux {P : Type*} (A B : P → ℝ) (x : ℝ) (p : P) : ℝ :=
  2 * x * Real.sqrt (A p) - x ^ 2 * B p

lemma quadFracAux_def {P : Type*} (A B : P → ℝ) :
    quadFracAux A B = fun x p ↦ 2 * x * Real.sqrt (A p) - x ^ 2 * B p := by rfl

@[simp]
theorem quadFracAux_apply {P : Type*} (A B : P → ℝ) (x : ℝ) (p : P) :
    quadFracAux A B x p = 2 * x * Real.sqrt (A p) - x ^ 2 * B p := by rfl

/-- Completion of the square for the quadratic fractional transform objective. -/
theorem quadFracAux_eq_sub_sq {P : Type*} (A B : P → ℝ) (x : ℝ) {p : P}
    (hA : 0 ≤ A p) (hB : 0 < B p) :
    quadFracAux A B x p = A p / B p - B p * (x - Real.sqrt (A p) / B p) ^ 2 := by
  rw [quadFracAux_apply]
  set s := Real.sqrt (A p)
  have hs : A p = s ^ 2 := (Real.sq_sqrt hA).symm
  rw [hs]; field_simp [hB.ne']; ring

/-- Strict concavity of `quadFracAux` in the auxiliary variable $x$ when $B(p) > 0$. -/
theorem strictConcaveOn_quadFracAux {P : Type*} (A B : P → ℝ) {p : P} (hB : 0 < B p) :
    StrictConcaveOn ℝ Set.univ (fun x ↦ quadFracAux A B x p) := by
  refine ⟨convex_univ, fun x _ y _ hxy u v hu hv huv ↦ ?_⟩
  simp only [quadFracAux_apply, smul_eq_mul]
  have hdiff : (2 * (u * x + v * y) * Real.sqrt (A p) - (u * x + v * y) ^ 2 * B p) -
      (u * (2 * x * Real.sqrt (A p) - x ^ 2 * B p) +
        v * (2 * y * Real.sqrt (A p) - y ^ 2 * B p)) = B p * u * v * (x - y) ^ 2 := by
    have hv_eq : v = 1 - u := by linarith
    rw [hv_eq]; ring
  have hsq : 0 < (x - y) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hxy)
  have hpos : 0 < B p * u * v * (x - y) ^ 2 := by positivity
  linarith

theorem concaveOn_quadFracAux {P : Type*} (A B : P → ℝ) {p : P} (hB : 0 < B p) :
    ConcaveOn ℝ Set.univ (fun x ↦ quadFracAux A B x p) :=
  (strictConcaveOn_quadFracAux A B hB).concaveOn

/-- Derivative of `quadFracAux` with respect to the auxiliary scalar $x$. -/
theorem hasDerivAt_quadFracAux {P : Type*} (A B : P → ℝ) (x : ℝ) (p : P) :
    HasDerivAt (fun y ↦ quadFracAux A B y p) (2 * Real.sqrt (A p) - 2 * x * B p) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ 2 * y * Real.sqrt (A p)) (2 * Real.sqrt (A p)) x := by
    simpa [mul_assoc] using ((hasDerivAt_id x).const_mul 2).mul_const (Real.sqrt (A p))
  have h2 : HasDerivAt (fun y : ℝ ↦ y ^ 2 * B p) (2 * x * B p) x := by
    simpa [pow_one] using (hasDerivAt_pow 2 x).mul_const (B p)
  exact h1.sub h2

/-- First-order optimality condition for `quadFracAux` with respect to $x$. -/
theorem quadFracAux_deriv_eq_zero_iff {P : Type*} (A B : P → ℝ) (x : ℝ) {p : P} (hB : 0 < B p) :
    2 * Real.sqrt (A p) - 2 * x * B p = 0 ↔ x = Real.sqrt (A p) / B p := by
  refine ⟨fun h ↦ (eq_div_iff hB.ne').mpr (by linarith), ?_⟩
  rintro rfl; field_simp [hB.ne']; ring

theorem deriv_quadFracAux_eq_zero_iff {P : Type*} (A B : P → ℝ) (x : ℝ) {p : P} (hB : 0 < B p) :
    deriv (fun y ↦ quadFracAux A B y p) x = 0 ↔ x = Real.sqrt (A p) / B p := by
  rw [(hasDerivAt_quadFracAux A B x p).deriv, quadFracAux_deriv_eq_zero_iff A B x hB]

theorem quadFracAux_eval_opt {P : Type*} (A B : P → ℝ) {p : P} (hA : 0 ≤ A p) (hB : 0 < B p) :
    quadFracAux A B (Real.sqrt (A p) / B p) p = A p / B p := by
  rw [quadFracAux_eq_sub_sq A B _ hA hB, sub_self]; ring

theorem quadFracAux_le_div {P : Type*} (A B : P → ℝ) (x : ℝ) {p : P}
    (hA : 0 ≤ A p) (hB : 0 < B p) : quadFracAux A B x p ≤ A p / B p := by
  rw [quadFracAux_eq_sub_sq A B x hA hB]
  linarith [show 0 ≤ B p * (x - Real.sqrt (A p) / B p) ^ 2 by positivity]

theorem quadFracAux_eq_div_iff {P : Type*} (A B : P → ℝ) (x : ℝ) {p : P}
    (hA : 0 ≤ A p) (hB : 0 < B p) :
    quadFracAux A B x p = A p / B p ↔ x = Real.sqrt (A p) / B p := by
  rw [quadFracAux_eq_sub_sq A B x hA hB]
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  rcases mul_eq_zero.mp (by linarith : B p * (x - Real.sqrt (A p) / B p) ^ 2 = 0) with h0 | h0
  · exact absurd h0 hB.ne'
  · linarith [sq_eq_zero_iff.mp h0]

/-- Equivalence of maximizers for the quadratic fractional transform on $S \subseteq P$. -/
theorem quadFracAux_isMaxOn_iff {P : Type*} {A B : P → ℝ} {S : Set P}
    (hA : ∀ q ∈ S, 0 ≤ A q) (hB : ∀ q ∈ S, 0 < B q) {x : ℝ} {p : P} (hp : p ∈ S) :
    IsMaxOn (fun xp : ℝ × P ↦ quadFracAux A B xp.1 xp.2) (Set.univ ×ˢ S) (x, p) ↔
      IsMaxOn (fun q ↦ A q / B q) S p ∧ x = Real.sqrt (A p) / B p := by
  constructor
  · intro hmax
    have hmem_p : (Real.sqrt (A p) / B p, p) ∈ Set.univ ×ˢ S := ⟨trivial, hp⟩
    have hopt : quadFracAux A B (Real.sqrt (A p) / B p) p ≤ quadFracAux A B x p := hmax hmem_p
    rw [quadFracAux_eval_opt A B (hA p hp) (hB p hp)] at hopt
    have heq := le_antisymm (quadFracAux_le_div A B x (hA p hp) (hB p hp)) hopt
    refine ⟨fun q hq ↦ ?_, (quadFracAux_eq_div_iff A B x (hA p hp) (hB p hp)).mp heq⟩
    have hmem_q : (Real.sqrt (A q) / B q, q) ∈ Set.univ ×ˢ S := ⟨trivial, hq⟩
    have hq_le : quadFracAux A B (Real.sqrt (A q) / B q) q ≤ quadFracAux A B x p := hmax hmem_q
    rwa [quadFracAux_eval_opt A B (hA q hq) (hB q hq), heq] at hq_le
  · rintro ⟨hmax, rfl⟩ ⟨y, q⟩ ⟨_, hq⟩
    change quadFracAux A B y q ≤ quadFracAux A B (Real.sqrt (A p) / B p) p
    rw [quadFracAux_eval_opt A B (hA p hp) (hB p hp)]
    exact (quadFracAux_le_div A B y (hA q hq) (hB q hq)).trans (hmax hq)

/-- Equality of optimal objective values for the quadratic fractional transform. -/
theorem quadFracAux_sSup_eq {P : Type*} {A B : P → ℝ} {S : Set P}
    (hA : ∀ q ∈ S, 0 ≤ A q) (hB : ∀ q ∈ S, 0 < B q) (hS : S.Nonempty) :
    sSup ((fun xp : ℝ × P ↦ quadFracAux A B xp.1 xp.2) '' (Set.univ ×ˢ S)) =
      sSup ((fun q ↦ A q / B q) '' S) := by
  obtain ⟨p₀, hp₀⟩ := hS
  refine csSup_eq_of_upperBounds_eq ⟨_, ⟨(0, p₀), ⟨trivial, hp₀⟩, rfl⟩⟩ ⟨_, p₀, hp₀, rfl⟩ ?_
  ext M
  simp only [mem_upperBounds, Set.mem_image, Prod.exists, Set.mem_prod, Set.mem_univ, true_and]
  constructor
  · rintro hM _ ⟨q, hq, rfl⟩
    exact hM _ ⟨Real.sqrt (A q) / B q, q, hq, quadFracAux_eval_opt A B (hA q hq) (hB q hq)⟩
  · rintro hM _ ⟨y, q, hq, rfl⟩
    exact (quadFracAux_le_div A B y (hA q hq) (hB q hq)).trans (hM _ ⟨q, hq, rfl⟩)

/-! ### 2. QFT SLqP Problem Equivalence -/

/-- Argument $1 + 2 x_k \sqrt{A_k(p)} - x_k^2 B_k(p)$ inside the QFT auxiliary rate logarithm. -/
noncomputable def qftInnerArg {K : ℕ} (h : Fin K → Fin K → ℂ) (σSq : ℝ) (x p : Fin K → ℝ)
    (k : Fin K) : ℝ :=
  1 + 2 * x k * Real.sqrt (signalPower h p k) - (x k) ^ 2 * interfNoisePower h σSq p k

lemma qftInnerArg_def {K : ℕ} (h : Fin K → Fin K → ℂ) (σSq : ℝ) (x p : Fin K → ℝ) :
    qftInnerArg h σSq x p = fun k ↦ 1 + 2 * x k * Real.sqrt (signalPower h p k) -
      (x k) ^ 2 * interfNoisePower h σSq p k := by rfl

@[simp]
theorem qftInnerArg_apply {K : ℕ} (h : Fin K → Fin K → ℂ) (σSq : ℝ) (x p : Fin K → ℝ)
    (k : Fin K) : qftInnerArg h σSq x p k =
      1 + 2 * x k * Real.sqrt (signalPower h p k) - (x k) ^ 2 * interfNoisePower h σSq p k := by
  rfl

theorem qftInnerArg_eq_one_add_quadFracAux {K : ℕ} (h : Fin K → Fin K → ℂ) (σSq : ℝ)
    (x p : Fin K → ℝ) (k : Fin K) : qftInnerArg h σSq x p k =
      1 + quadFracAux (fun q ↦ signalPower h q k) (fun q ↦ interfNoisePower h σSq q k) (x k) p := by
  simp [quadFracAux_apply]; ring

/-- QFT auxiliary rate $\hat{r}_k(x_k, p) = \log(1 + 2 x_k \sqrt{A_k(p)} - x_k^2 B_k(p))$. -/
noncomputable def qftAuxRate {K : ℕ} (h : Fin K → Fin K → ℂ) (σSq : ℝ) (x p : Fin K → ℝ)
    (k : Fin K) : ℝ :=
  Real.log (qftInnerArg h σSq x p k)

lemma qftAuxRate_def {K : ℕ} (h : Fin K → Fin K → ℂ) (σSq : ℝ) (x p : Fin K → ℝ) :
    qftAuxRate h σSq x p = fun k ↦ Real.log (qftInnerArg h σSq x p k) := by rfl

@[simp]
theorem qftAuxRate_apply {K : ℕ} (h : Fin K → Fin K → ℂ) (σSq : ℝ) (x p : Fin K → ℝ)
    (k : Fin K) : qftAuxRate h σSq x p k = Real.log (qftInnerArg h σSq x p k) := by rfl

/-- QFT auxiliary SLqP objective $f_m(\hat{r}_1(x_1, p), \ldots, \hat{r}_K(x_K, p))$. -/
noncomputable def qftAuxObj {K : ℕ} (m : ℕ) (h : Fin K → Fin K → ℂ) (σSq : ℝ)
    (x p : Fin K → ℝ) : ℝ :=
  slqp m (qftAuxRate h σSq x p)

lemma qftAuxObj_def {K : ℕ} (m : ℕ) (h : Fin K → Fin K → ℂ) (σSq : ℝ) :
    qftAuxObj m h σSq = fun x p ↦ slqp m (qftAuxRate h σSq x p) := by rfl

@[simp]
theorem qftAuxObj_apply {K : ℕ} (m : ℕ) (h : Fin K → Fin K → ℂ) (σSq : ℝ) (x p : Fin K → ℝ) :
    qftAuxObj m h σSq x p = slqp m (qftAuxRate h σSq x p) := by rfl

/-- Domain of the QFT auxiliary problem guarding positivity of every logarithm argument on
`shortTermFeasibleSet K Pmax`. -/
def qftFeasibleDomain (K : ℕ) (h : Fin K → Fin K → ℂ) (σSq Pmax : ℝ) :
    Set ((Fin K → ℝ) × (Fin K → ℝ)) :=
  {xp | xp.2 ∈ shortTermFeasibleSet K Pmax ∧ ∀ k, 0 < qftInnerArg h σSq xp.1 xp.2 k}

lemma qftFeasibleDomain_def (K : ℕ) (h : Fin K → Fin K → ℂ) (σSq Pmax : ℝ) :
    qftFeasibleDomain K h σSq Pmax =
      {xp | xp.2 ∈ shortTermFeasibleSet K Pmax ∧ ∀ k, 0 < qftInnerArg h σSq xp.1 xp.2 k} := by rfl

@[simp]
theorem mem_qftFeasibleDomain_iff {K : ℕ} {h : Fin K → Fin K → ℂ} {σSq Pmax : ℝ}
    {xp : (Fin K → ℝ) × (Fin K → ℝ)} : xp ∈ qftFeasibleDomain K h σSq Pmax ↔
      xp.2 ∈ shortTermFeasibleSet K Pmax ∧ ∀ k, 0 < qftInnerArg h σSq xp.1 xp.2 k := by rfl

/-- Optimal QFT auxiliary variable update $x_k = \sqrt{A_k(p)} / B_k(p)$. -/
noncomputable def qftOptX {K : ℕ} (h : Fin K → Fin K → ℂ) (σSq : ℝ) (p : Fin K → ℝ)
    (k : Fin K) : ℝ :=
  Real.sqrt (signalPower h p k) / interfNoisePower h σSq p k

lemma qftOptX_def {K : ℕ} (h : Fin K → Fin K → ℂ) (σSq : ℝ) (p : Fin K → ℝ) :
    qftOptX h σSq p = fun k ↦ Real.sqrt (signalPower h p k) / interfNoisePower h σSq p k := by rfl

@[simp]
theorem qftOptX_apply {K : ℕ} (h : Fin K → Fin K → ℂ) (σSq : ℝ) (p : Fin K → ℝ) (k : Fin K) :
    qftOptX h σSq p k = Real.sqrt (signalPower h p k) / interfNoisePower h σSq p k := by rfl

theorem qftOptX_nonneg {K : ℕ} (h : Fin K → Fin K → ℂ) {σSq Pmax : ℝ} (hσ : 0 < σSq)
    {p : Fin K → ℝ} (hp : p ∈ shortTermFeasibleSet K Pmax) (k : Fin K) :
    0 ≤ qftOptX h σSq p k :=
  div_nonneg (Real.sqrt_nonneg _) (interfNoisePower_pos h hσ (nonneg_of_mem_shortTerm hp) k).le

theorem qftInnerArg_qftOptX {K : ℕ} (h : Fin K → Fin K → ℂ) {σSq Pmax : ℝ} (hσ : 0 < σSq)
    {p : Fin K → ℝ} (hp : p ∈ shortTermFeasibleSet K Pmax) (k : Fin K) :
    qftInnerArg h σSq (qftOptX h σSq p) p k =
      1 + signalPower h p k / interfNoisePower h σSq p k := by
  have hp_nn := nonneg_of_mem_shortTerm hp
  rw [qftInnerArg_eq_one_add_quadFracAux, qftOptX_apply,
    quadFracAux_eval_opt (fun q ↦ signalPower h q k) (fun q ↦ interfNoisePower h σSq q k)
      (signalPower_nonneg h (hp_nn k)) (interfNoisePower_pos h hσ hp_nn k)]

theorem one_le_qftInnerArg_qftOptX {K : ℕ} (h : Fin K → Fin K → ℂ) {σSq Pmax : ℝ} (hσ : 0 < σSq)
    {p : Fin K → ℝ} (hp : p ∈ shortTermFeasibleSet K Pmax) (k : Fin K) :
    1 ≤ qftInnerArg h σSq (qftOptX h σSq p) p k := by
  have hp_nn := nonneg_of_mem_shortTerm hp
  rw [qftInnerArg_qftOptX h hσ hp k]
  linarith [div_nonneg (signalPower_nonneg h (hp_nn k))
    (interfNoisePower_pos h hσ hp_nn k).le]

theorem qftInnerArg_qftOptX_pos {K : ℕ} (h : Fin K → Fin K → ℂ) {σSq Pmax : ℝ} (hσ : 0 < σSq)
    {p : Fin K → ℝ} (hp : p ∈ shortTermFeasibleSet K Pmax) (k : Fin K) :
    0 < qftInnerArg h σSq (qftOptX h σSq p) p k :=
  zero_lt_one.trans_le (one_le_qftInnerArg_qftOptX h hσ hp k)

theorem qftOptX_mem_qftFeasibleDomain {K : ℕ} (h : Fin K → Fin K → ℂ) {σSq Pmax : ℝ}
    (hσ : 0 < σSq) {p : Fin K → ℝ} (hp : p ∈ shortTermFeasibleSet K Pmax) :
    (qftOptX h σSq p, p) ∈ qftFeasibleDomain K h σSq Pmax :=
  ⟨hp, qftInnerArg_qftOptX_pos h hσ hp⟩

theorem qftAuxRate_qftOptX {K : ℕ} (h : Fin K → Fin K → ℂ) {σSq Pmax : ℝ} (hσ : 0 < σSq)
    {p : Fin K → ℝ} (hp : p ∈ shortTermFeasibleSet K Pmax) :
    qftAuxRate h σSq (qftOptX h σSq p) p = interfRate h σSq p := by
  ext k; rw [qftAuxRate_apply, qftInnerArg_qftOptX h hσ hp k, interfRate_apply]

theorem qftAuxObj_qftOptX {K : ℕ} (m : ℕ) (h : Fin K → Fin K → ℂ) {σSq Pmax : ℝ} (hσ : 0 < σSq)
    {p : Fin K → ℝ} (hp : p ∈ shortTermFeasibleSet K Pmax) :
    qftAuxObj m h σSq (qftOptX h σSq p) p = shortTermSLqPObj m h σSq p := by
  rw [qftAuxObj_apply, qftAuxRate_qftOptX h hσ hp, shortTermSLqPObj_apply]

theorem qftAuxRate_le_interfRate {K : ℕ} (h : Fin K → Fin K → ℂ) {σSq Pmax : ℝ} (hσ : 0 < σSq)
    {x p : Fin K → ℝ} (hxp : (x, p) ∈ qftFeasibleDomain K h σSq Pmax) (k : Fin K) :
    qftAuxRate h σSq x p k ≤ interfRate h σSq p k := by
  have hp_nn := nonneg_of_mem_shortTerm hxp.1
  rw [qftAuxRate_apply, interfRate_apply]
  refine Real.log_le_log (hxp.2 k) ?_
  rw [qftInnerArg_eq_one_add_quadFracAux]
  linarith [quadFracAux_le_div (fun q ↦ signalPower h q k) (fun q ↦ interfNoisePower h σSq q k)
    (x k) (signalPower_nonneg h (hp_nn k)) (interfNoisePower_pos h hσ hp_nn k)]

theorem qftAuxRate_eq_interfRate_iff {K : ℕ} (h : Fin K → Fin K → ℂ) {σSq Pmax : ℝ}
    (hσ : 0 < σSq) {x p : Fin K → ℝ} (hxp : (x, p) ∈ qftFeasibleDomain K h σSq Pmax) (k : Fin K) :
    qftAuxRate h σSq x p k = interfRate h σSq p k ↔ x k = qftOptX h σSq p k := by
  have hp_nn := nonneg_of_mem_shortTerm hxp.1
  have hA := signalPower_nonneg h (hp_nn k)
  have hB := interfNoisePower_pos h hσ hp_nn k
  have hrhs_pos : 0 < 1 + signalPower h p k / interfNoisePower h σSq p k := by
    linarith [div_nonneg hA hB.le]
  rw [qftAuxRate_apply, interfRate_apply, Real.log_injOn_pos.eq_iff (hxp.2 k) hrhs_pos,
    qftInnerArg_eq_one_add_quadFracAux, add_left_cancel_iff,
    quadFracAux_eq_div_iff (fun q ↦ signalPower h q k) (fun q ↦ interfNoisePower h σSq q k)
      (x k) hA hB, qftOptX_apply]

theorem qftAuxObj_le_shortTermSLqPObj {K : ℕ} (m : ℕ) (h : Fin K → Fin K → ℂ) {σSq Pmax : ℝ}
    (hσ : 0 < σSq) {x p : Fin K → ℝ} (hxp : (x, p) ∈ qftFeasibleDomain K h σSq Pmax) :
    qftAuxObj m h σSq x p ≤ shortTermSLqPObj m h σSq p := by
  rw [qftAuxObj_apply, shortTermSLqPObj_apply]
  exact slqp_mono m fun k ↦ qftAuxRate_le_interfRate h hσ hxp k

/-- Equivalence of maximizers between the QFT auxiliary problem and the short-term SLqP problem. -/
theorem qft_isMaxOn_iff {K : ℕ} (m : ℕ) (h : Fin K → Fin K → ℂ) {σSq Pmax : ℝ} (hσ : 0 < σSq)
    {x p : Fin K → ℝ} (hxp : (x, p) ∈ qftFeasibleDomain K h σSq Pmax) :
    IsMaxOn (fun xp ↦ qftAuxObj m h σSq xp.1 xp.2) (qftFeasibleDomain K h σSq Pmax) (x, p) ↔
      IsMaxOn (shortTermSLqPObj m h σSq) (shortTermFeasibleSet K Pmax) p ∧
        qftAuxObj m h σSq x p = shortTermSLqPObj m h σSq p := by
  constructor
  · intro hmax
    have hge : shortTermSLqPObj m h σSq p ≤ qftAuxObj m h σSq x p := by
      rw [← qftAuxObj_qftOptX m h hσ hxp.1]
      exact hmax (qftOptX_mem_qftFeasibleDomain h hσ hxp.1)
    have heq := le_antisymm (qftAuxObj_le_shortTermSLqPObj m h hσ hxp) hge
    refine ⟨fun q hq ↦ ?_, heq⟩
    have hq_le : qftAuxObj m h σSq (qftOptX h σSq q) q ≤ qftAuxObj m h σSq x p :=
      hmax (qftOptX_mem_qftFeasibleDomain h hσ hq)
    rwa [qftAuxObj_qftOptX m h hσ hq, heq] at hq_le
  · rintro ⟨hmax, heq⟩ ⟨y, q⟩ hyq
    change qftAuxObj m h σSq y q ≤ qftAuxObj m h σSq x p
    rw [heq]
    exact (qftAuxObj_le_shortTermSLqPObj m h hσ hyq).trans (hmax hyq.1)

theorem qft_mem_and_isMaxOn_iff {K : ℕ} (m : ℕ) (h : Fin K → Fin K → ℂ) {σSq Pmax : ℝ}
    (hσ : 0 < σSq) {x p : Fin K → ℝ} :
    ((x, p) ∈ qftFeasibleDomain K h σSq Pmax ∧
        IsMaxOn (fun xp ↦ qftAuxObj m h σSq xp.1 xp.2) (qftFeasibleDomain K h σSq Pmax) (x, p)) ↔
      IsMaxOn (shortTermSLqPObj m h σSq) (shortTermFeasibleSet K Pmax) p ∧
        (x, p) ∈ qftFeasibleDomain K h σSq Pmax ∧
        qftAuxObj m h σSq x p = shortTermSLqPObj m h σSq p := by
  by_cases hxp : (x, p) ∈ qftFeasibleDomain K h σSq Pmax
  · simp only [hxp, true_and, qft_isMaxOn_iff m h hσ hxp]
  · simp only [hxp, false_and, and_false]

theorem qft_isMaxOn_qftOptX_iff {K : ℕ} (m : ℕ) (h : Fin K → Fin K → ℂ) {σSq Pmax : ℝ}
    (hσ : 0 < σSq) {p : Fin K → ℝ} (hp : p ∈ shortTermFeasibleSet K Pmax) :
    IsMaxOn (fun xp ↦ qftAuxObj m h σSq xp.1 xp.2) (qftFeasibleDomain K h σSq Pmax)
      (qftOptX h σSq p, p) ↔
      IsMaxOn (shortTermSLqPObj m h σSq) (shortTermFeasibleSet K Pmax) p := by
  rw [qft_isMaxOn_iff m h hσ (qftOptX_mem_qftFeasibleDomain h hσ hp),
    qftAuxObj_qftOptX m h hσ hp, and_iff_left rfl]

/-- Equality of optimal objective values between the QFT auxiliary problem and the short-term SLqP
problem. -/
theorem qft_sSup_eq {K : ℕ} (m : ℕ) (h : Fin K → Fin K → ℂ) {σSq Pmax : ℝ}
    (hσ : 0 < σSq) (hP : 0 ≤ Pmax) :
    sSup ((fun xp ↦ qftAuxObj m h σSq xp.1 xp.2) '' qftFeasibleDomain K h σSq Pmax) =
      sSup (shortTermSLqPObj m h σSq '' shortTermFeasibleSet K Pmax) := by
  obtain ⟨p₀, hp₀⟩ := nonempty_shortTermFeasibleSet K hP
  refine csSup_eq_of_upperBounds_eq
    ⟨_, ⟨(qftOptX h σSq p₀, p₀), qftOptX_mem_qftFeasibleDomain h hσ hp₀, rfl⟩⟩
    ⟨_, p₀, hp₀, rfl⟩ ?_
  ext M
  simp only [mem_upperBounds, Set.mem_image, Prod.exists]
  constructor
  · rintro hM _ ⟨q, hq, rfl⟩
    exact hM _ ⟨qftOptX h σSq q, q, qftOptX_mem_qftFeasibleDomain h hσ hq,
      qftAuxObj_qftOptX m h hσ hq⟩
  · rintro hM _ ⟨y, q, hyq, rfl⟩
    exact (qftAuxObj_le_shortTermSLqPObj m h hσ hyq).trans (hM _ ⟨q, hyq.1, rfl⟩)

/-! ### 3. Non-Uniqueness of QFT Auxiliary Maximizers and Unique Rate Preservation -/

/-- Non-uniqueness of optimal QFT auxiliary variables when $m < K$: for $K = 2$ and $m = 1$, there
exist a channel matrix $h$, a feasible power vector $p$, and an injective family $t \mapsto x_t$
such that every $t \in (1, 2)$ yields $x_t \ne \mathrm{qftOptX}(p)$ while maximizing `qftAuxObj`
and attaining `shortTermSLqPObj`. -/
theorem exists_infinite_qftAuxObj_maximizers_ne_qftOptX :
    ∃ (h : Fin 2 → Fin 2 → ℂ) (p : Fin 2 → ℝ) (xFam : ℝ → Fin 2 → ℝ),
      p ∈ shortTermFeasibleSet 2 1 ∧
      Function.Injective xFam ∧
      ∀ t ∈ Set.Ioo (1 : ℝ) 2,
        xFam t ≠ qftOptX h 1 p ∧
        (xFam t, p) ∈ qftFeasibleDomain 2 h 1 1 ∧
        qftAuxObj 1 h 1 (xFam t) p = shortTermSLqPObj 1 h 1 p ∧
        IsMaxOn (fun x ↦ qftAuxObj 1 h 1 x p) {x | (x, p) ∈ qftFeasibleDomain 2 h 1 1}
          (xFam t) := by
  let h : Fin 2 → Fin 2 → ℂ := fun j k ↦ if j = k then (if k = 0 then 1 else 2) else 0
  let p : Fin 2 → ℝ := fun _ ↦ 1
  let xFam : ℝ → Fin 2 → ℝ := fun t k ↦ if k = 0 then 1 else t
  have hk2 : ∀ k : Fin 2, k = 0 ∨ k = 1 := fun k ↦ by fin_cases k <;> simp
  have hp : p ∈ shortTermFeasibleSet 2 1 :=
    mem_shortTermFeasibleSet_iff.mpr fun _ ↦ ⟨zero_le_one, le_rfl⟩
  have hinj : Function.Injective xFam := fun _ _ ht ↦ by simpa [xFam] using congrFun ht 1
  have hsig0 : signalPower h p 0 = 1 := by simp [signalPower_apply, h, p]
  have hsig1 : signalPower h p 1 = 4 := by norm_num [signalPower_apply, h, p]
  have hint0 : interfNoisePower h 1 p 0 = 1 := by
    simp [interfNoisePower_apply, Fin.sum_univ_two, h, p]
  have hint1 : interfNoisePower h 1 p 1 = 1 := by
    simp [interfNoisePower_apply, Fin.sum_univ_two, h, p]
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hopt1 : qftOptX h 1 p 1 = 2 := by rw [qftOptX_apply, hsig1, hint1, hsqrt4, div_one]
  have hrate0 : interfRate h 1 p 0 = Real.log 2 := by rw [interfRate_apply, hsig0, hint0]; norm_num
  have hrate1 : interfRate h 1 p 1 = Real.log 5 := by rw [interfRate_apply, hsig1, hint1]; norm_num
  have hobj_p : shortTermSLqPObj 1 h 1 p = Real.log 2 := by
    rw [shortTermSLqPObj_apply, slqp_one_eq_inf']
    refine le_antisymm (hrate0 ▸ Finset.inf'_le _ (Finset.mem_univ 0))
      (Finset.le_inf' _ _ fun k _ ↦ ?_)
    rcases hk2 k with rfl | rfl
    · exact hrate0.ge
    · rw [hrate1]; exact Real.log_le_log (by norm_num) (by norm_num)
  refine ⟨h, p, xFam, hp, hinj, fun t ⟨ht1, ht2⟩ ↦ ?_⟩
  have hx1 : xFam t 1 = t := by simp [xFam]
  have hne : xFam t ≠ qftOptX h 1 p := fun heq ↦ by
    have h1 := congrFun heq 1
    rw [hx1, hopt1] at h1; linarith
  have harg0 : qftInnerArg h 1 (xFam t) p 0 = 2 := by
    rw [qftInnerArg_apply, hsig0, hint0]; simp [xFam]
  have harg1 : qftInnerArg h 1 (xFam t) p 1 = 5 - (t - 2) ^ 2 := by
    rw [qftInnerArg_apply, hsig1, hint1, hsqrt4, hx1]; ring
  have harg1_gt4 : 4 < qftInnerArg h 1 (xFam t) p 1 := by rw [harg1]; nlinarith
  have hmem : (xFam t, p) ∈ qftFeasibleDomain 2 h 1 1 :=
    ⟨hp, fun k ↦ by rcases hk2 k with rfl | rfl <;> linarith⟩
  have haux_eq : qftAuxObj 1 h 1 (xFam t) p = shortTermSLqPObj 1 h 1 p := by
    rw [qftAuxObj_apply, slqp_one_eq_inf', hobj_p]
    have hr0 : qftAuxRate h 1 (xFam t) p 0 = Real.log 2 := by rw [qftAuxRate_apply, harg0]
    refine le_antisymm (hr0 ▸ Finset.inf'_le _ (Finset.mem_univ 0))
      (Finset.le_inf' _ _ fun k _ ↦ ?_)
    rcases hk2 k with rfl | rfl
    · exact hr0.ge
    · rw [qftAuxRate_apply]; exact Real.log_le_log (by norm_num) (by linarith)
  refine ⟨hne, hmem, haux_eq, fun y hy ↦ ?_⟩
  change qftAuxObj 1 h 1 y p ≤ qftAuxObj 1 h 1 (xFam t) p
  rw [haux_eq]
  exact qftAuxObj_le_shortTermSLqPObj 1 h zero_lt_one hy

/-- Componentwise rate equality $\hat{r}(x, p) = r(p)$ on `qftFeasibleDomain` holds uniquely for
$x = \mathrm{qftOptX}(p)$. -/
theorem qftAuxRate_eq_interfRate_iff_eq_qftOptX {K : ℕ} (h : Fin K → Fin K → ℂ) {σSq Pmax : ℝ}
    (hσ : 0 < σSq) {x p : Fin K → ℝ} (hp : p ∈ shortTermFeasibleSet K Pmax) :
    ((x, p) ∈ qftFeasibleDomain K h σSq Pmax ∧ qftAuxRate h σSq x p = interfRate h σSq p) ↔
      x = qftOptX h σSq p := by
  refine ⟨fun ⟨hxp, hrate⟩ ↦ funext fun k ↦
    (qftAuxRate_eq_interfRate_iff h hσ hxp k).mp (congrFun hrate k), ?_⟩
  rintro rfl
  exact ⟨qftOptX_mem_qftFeasibleDomain h hσ hp, qftAuxRate_qftOptX h hσ hp⟩

/-- At $m = K$ (sum-rate / $100^{\mathrm{th}}$-percentile utility), equality of the QFT auxiliary
objective and `shortTermSLqPObj` uniquely characterizes $x = \mathrm{qftOptX}(p)$. -/
theorem qftAuxObj_full_eq_shortTermSLqPObj_iff_eq_qftOptX {K : ℕ} (h : Fin K → Fin K → ℂ)
    {σSq Pmax : ℝ} (hσ : 0 < σSq) {x p : Fin K → ℝ} (hp : p ∈ shortTermFeasibleSet K Pmax) :
    ((x, p) ∈ qftFeasibleDomain K h σSq Pmax ∧
        qftAuxObj K h σSq x p = shortTermSLqPObj K h σSq p) ↔
      x = qftOptX h σSq p := by
  constructor
  · rintro ⟨hxp, hsum⟩
    rw [qftAuxObj_apply, shortTermSLqPObj_apply, slqp_full_eq_sum, slqp_full_eq_sum] at hsum
    have hall := (Finset.sum_eq_sum_iff_of_le
      (fun k _ ↦ qftAuxRate_le_interfRate h hσ hxp k)).mp hsum
    exact funext fun k ↦ (qftAuxRate_eq_interfRate_iff h hσ hxp k).mp (hall k (Finset.mem_univ k))
  · rintro rfl
    exact ⟨qftOptX_mem_qftFeasibleDomain h hσ hp, qftAuxObj_qftOptX K h hσ hp⟩

/-! ### 4. QFT Block Concavity in Power Variables -/

private lemma signalPower_combo {K : ℕ} (h : Fin K → Fin K → ℂ) (p₁ p₂ : Fin K → ℝ)
    (a b : ℝ) (k : Fin K) :
    signalPower h (a • p₁ + b • p₂) k = a * signalPower h p₁ k + b * signalPower h p₂ k := by
  simp [signalPower_apply, smul_eq_mul]; ring

private lemma interfNoisePower_combo {K : ℕ} (h : Fin K → Fin K → ℂ) (σSq : ℝ)
    (p₁ p₂ : Fin K → ℝ) {a b : ℝ} (hab : a + b = 1) (k : Fin K) :
    interfNoisePower h σSq (a • p₁ + b • p₂) k =
      a * interfNoisePower h σSq p₁ k + b * interfNoisePower h σSq p₂ k := by
  simp only [interfNoisePower_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hsum : ∑ j ∈ Finset.univ.erase k, (a * p₁ j + b * p₂ j) * ‖h j k‖ ^ 2 =
      a * (∑ j ∈ Finset.univ.erase k, p₁ j * ‖h j k‖ ^ 2) +
        b * ∑ j ∈ Finset.univ.erase k, p₂ j * ‖h j k‖ ^ 2 := by
    simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum]; linear_combination σSq * hab.symm

private lemma pos_convex_combo {u₁ u₂ a b : ℝ} (hu₁ : 0 < u₁) (hu₂ : 0 < u₂)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) : 0 < a * u₁ + b * u₂ := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · rw [show b = 1 by linarith]; linarith
  · linarith [mul_pos ha_pos hu₁, mul_nonneg hb hu₂.le]

/-- Concavity of $p \mapsto \mathrm{qftInnerArg}(x, p)_k$ on the non-negative orthant when
$x_k \ge 0$. -/
theorem concaveOn_qftInnerArg {K : ℕ} (h : Fin K → Fin K → ℂ) (σSq : ℝ) {x : Fin K → ℝ}
    {k : Fin K} (hx : 0 ≤ x k) :
    ConcaveOn ℝ {p : Fin K → ℝ | ∀ j, 0 ≤ p j} (fun p ↦ qftInnerArg h σSq x p k) := by
  refine ⟨fun p₁ hp₁ p₂ hp₂ a b ha hb _ j ↦ add_nonneg (mul_nonneg ha (hp₁ j))
    (mul_nonneg hb (hp₂ j)), fun p₁ hp₁ p₂ hp₂ a b ha hb hab ↦ ?_⟩
  have hsqrt_conc : a * Real.sqrt (signalPower h p₁ k) + b * Real.sqrt (signalPower h p₂ k) ≤
      Real.sqrt (signalPower h (a • p₁ + b • p₂) k) := by
    rw [signalPower_combo]; exact Real.strictConcaveOn_sqrt.concaveOn.2
      (signalPower_nonneg h (hp₁ k)) (signalPower_nonneg h (hp₂ k)) ha hb hab
  have hmul_conc := mul_le_mul_of_nonneg_left hsqrt_conc (show 0 ≤ 2 * x k by positivity)
  simp only [qftInnerArg_apply, smul_eq_mul]
  rw [interfNoisePower_combo h σSq p₁ p₂ hab k]
  linear_combination hmul_conc + hab

/-- Convexity of the fixed-$x$ feasible power domain
$\{ p \in \mathcal{P} \mid \forall k, 0 < \mathrm{qftInnerArg}(x, p)_k \}$ when $x \ge 0$. -/
theorem convex_shortTermFeasibleSet_qftInnerArg_pos {K : ℕ} (h : Fin K → Fin K → ℂ)
    (σSq Pmax : ℝ) {x : Fin K → ℝ} (hx : ∀ k, 0 ≤ x k) :
    Convex ℝ {p ∈ shortTermFeasibleSet K Pmax | ∀ k, 0 < qftInnerArg h σSq x p k} := by
  rintro p₁ ⟨hp₁, hpos₁⟩ p₂ ⟨hp₂, hpos₂⟩ a b ha hb hab
  refine ⟨(convex_shortTermFeasibleSet K Pmax) hp₁ hp₂ ha hb hab, fun k ↦ ?_⟩
  have hconc := (concaveOn_qftInnerArg h σSq (hx k)).2
    (nonneg_of_mem_shortTerm hp₁) (nonneg_of_mem_shortTerm hp₂) ha hb hab
  simp only [smul_eq_mul] at hconc
  exact (pos_convex_combo (hpos₁ k) (hpos₂ k) ha hb hab).trans_le hconc

theorem concaveOn_qftAuxRate {K : ℕ} (h : Fin K → Fin K → ℂ) (σSq Pmax : ℝ) {x : Fin K → ℝ}
    (hx : ∀ k, 0 ≤ x k) (k : Fin K) :
    ConcaveOn ℝ {p ∈ shortTermFeasibleSet K Pmax | ∀ j, 0 < qftInnerArg h σSq x p j}
      (fun p ↦ qftAuxRate h σSq x p k) := by
  refine ⟨convex_shortTermFeasibleSet_qftInnerArg_pos h σSq Pmax hx,
    fun p₁ ⟨hp₁, hpos₁⟩ p₂ ⟨hp₂, hpos₂⟩ a b ha hb hab ↦ ?_⟩
  have hconc_arg := (concaveOn_qftInnerArg h σSq (hx k)).2
    (nonneg_of_mem_shortTerm hp₁) (nonneg_of_mem_shortTerm hp₂) ha hb hab
  simp only [smul_eq_mul] at hconc_arg
  have hlog_conc := strictConcaveOn_log_Ioi.concaveOn.2 (hpos₁ k) (hpos₂ k) ha hb hab
  simp only [qftAuxRate_apply, smul_eq_mul] at hlog_conc ⊢
  exact hlog_conc.trans
    (Real.log_le_log (pos_convex_combo (hpos₁ k) (hpos₂ k) ha hb hab) hconc_arg)

/-- Block concavity of the QFT auxiliary objective `qftAuxObj` in the power vector $p$ for fixed
$x \ge 0$. -/
theorem concaveOn_qftAuxObj {K : ℕ} (m : ℕ) (h : Fin K → Fin K → ℂ) (σSq Pmax : ℝ)
    {x : Fin K → ℝ} (hx : ∀ k, 0 ≤ x k) :
    ConcaveOn ℝ {p ∈ shortTermFeasibleSet K Pmax | ∀ k, 0 < qftInnerArg h σSq x p k}
      (fun p ↦ qftAuxObj m h σSq x p) :=
  concaveOn_slqp_comp m (convex_shortTermFeasibleSet_qftInnerArg_pos h σSq Pmax hx)
    (concaveOn_qftAuxRate h σSq Pmax hx)

/-! ### 5. Logarithmic Fractional Transform -/

/-- Auxiliary objective $-x B(p) + \log(x (A(p) + B(p))) + 1$ of the logarithmic fractional
transform. -/
noncomputable def logFracAux {P : Type*} (A B : P → ℝ) (x : ℝ) (p : P) : ℝ :=
  -x * B p + Real.log (x * (A p + B p)) + 1

lemma logFracAux_def {P : Type*} (A B : P → ℝ) :
    logFracAux A B = fun x p ↦ -x * B p + Real.log (x * (A p + B p)) + 1 := by rfl

@[simp]
theorem logFracAux_apply {P : Type*} (A B : P → ℝ) (x : ℝ) (p : P) :
    logFracAux A B x p = -x * B p + Real.log (x * (A p + B p)) + 1 := by rfl

/-- Exact decomposition of `logFracAux` into $\log(1 + A(p) / B(p))$ plus the non-positive gap
$\log(x B(p)) - (x B(p) - 1)$ for $x > 0$, $A(p) \ge 0$, and $B(p) > 0$. -/
theorem logFracAux_eq_log_add_gap {P : Type*} (A B : P → ℝ) {x : ℝ} {p : P}
    (hx : 0 < x) (hA : 0 ≤ A p) (hB : 0 < B p) :
    logFracAux A B x p = Real.log (1 + A p / B p) + (Real.log (x * B p) - (x * B p - 1)) := by
  have hxB : 0 < x * B p := mul_pos hx hB
  have hratio : 0 < 1 + A p / B p := by linarith [div_nonneg hA hB.le]
  have hfac : x * (A p + B p) = (x * B p) * (1 + A p / B p) := by field_simp [hB.ne']; ring
  rw [logFracAux_apply, hfac, Real.log_mul hxB.ne' hratio.ne']; ring

/-- Strict concavity of `logFracAux` in the auxiliary scalar $x$ on $(0, \infty)$. -/
theorem strictConcaveOn_logFracAux {P : Type*} (A B : P → ℝ) {p : P}
    (hA : 0 ≤ A p) (hB : 0 < B p) :
    StrictConcaveOn ℝ (Set.Ioi (0 : ℝ)) (fun x ↦ logFracAux A B x p) := by
  have hAB : 0 < A p + B p := by linarith
  refine ⟨convex_Ioi 0, fun x hx y hy hxy u v hu hv huv ↦ ?_⟩
  have hx' : 0 < x := hx; have hy' : 0 < y := hy
  have huxvy : 0 < u * x + v * y := by positivity
  have hlog := strictConcaveOn_log_Ioi.2 hx hy hxy hu hv huv
  simp only [logFracAux_apply, smul_eq_mul] at hlog ⊢
  rw [Real.log_mul hx'.ne' hAB.ne', Real.log_mul hy'.ne' hAB.ne', Real.log_mul huxvy.ne' hAB.ne']
  linear_combination hlog + (Real.log (A p + B p) + 1) * huv

theorem concaveOn_logFracAux {P : Type*} (A B : P → ℝ) {p : P}
    (hA : 0 ≤ A p) (hB : 0 < B p) :
    ConcaveOn ℝ (Set.Ioi (0 : ℝ)) (fun x ↦ logFracAux A B x p) :=
  (strictConcaveOn_logFracAux A B hA hB).concaveOn

/-- Derivative of `logFracAux` with respect to $x$ on $(0, \infty)$. -/
theorem hasDerivAt_logFracAux {P : Type*} (A B : P → ℝ) {x : ℝ} {p : P}
    (hx : 0 < x) (hA : 0 ≤ A p) (hB : 0 < B p) :
    HasDerivAt (fun y ↦ logFracAux A B y p) (-B p + x⁻¹) x := by
  have hAB : 0 < A p + B p := by linarith
  have hlin : HasDerivAt (fun y : ℝ ↦ -y * B p) (-B p) x := by
    simpa using (hasDerivAt_id x).neg.mul_const (B p)
  have hmul : HasDerivAt (fun y : ℝ ↦ y * (A p + B p)) (A p + B p) x := by
    simpa using (hasDerivAt_id x).mul_const (A p + B p)
  have hlog : HasDerivAt (fun y : ℝ ↦ Real.log (y * (A p + B p))) x⁻¹ x := by
    have hcomp := (Real.hasDerivAt_log (mul_pos hx hAB).ne').comp x hmul
    rwa [show (x * (A p + B p))⁻¹ * (A p + B p) = x⁻¹ by field_simp [hx.ne', hAB.ne']] at hcomp
  simpa using (hlin.add hlog).add_const 1

/-- First-order optimality condition for `logFracAux` on $(0, \infty)$. -/
theorem logFracAux_deriv_eq_zero_iff {P : Type*} (B : P → ℝ) {x : ℝ} {p : P} :
    -B p + x⁻¹ = 0 ↔ x = 1 / B p := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, one_div, inv_inv, neg_add_cancel]⟩
  have hinv : x⁻¹ = B p := by linarith
  rw [← hinv, one_div, inv_inv]

theorem deriv_logFracAux_eq_zero_iff {P : Type*} (A B : P → ℝ) {x : ℝ} {p : P}
    (hx : 0 < x) (hA : 0 ≤ A p) (hB : 0 < B p) :
    deriv (fun y ↦ logFracAux A B y p) x = 0 ↔ x = 1 / B p := by
  rw [(hasDerivAt_logFracAux A B hx hA hB).deriv, logFracAux_deriv_eq_zero_iff]

theorem logFracAux_eval_opt {P : Type*} (A B : P → ℝ) {p : P} (hA : 0 ≤ A p) (hB : 0 < B p) :
    logFracAux A B (1 / B p) p = Real.log (1 + A p / B p) := by
  rw [logFracAux_eq_log_add_gap A B (one_div_pos.mpr hB) hA hB, one_div_mul_cancel hB.ne',
    Real.log_one]; ring

theorem logFracAux_le_log {P : Type*} (A B : P → ℝ) {x : ℝ} {p : P}
    (hx : 0 < x) (hA : 0 ≤ A p) (hB : 0 < B p) :
    logFracAux A B x p ≤ Real.log (1 + A p / B p) := by
  rw [logFracAux_eq_log_add_gap A B hx hA hB]
  linarith [Real.log_le_sub_one_of_pos (mul_pos hx hB)]

theorem logFracAux_eq_log_iff {P : Type*} (A B : P → ℝ) {x : ℝ} {p : P}
    (hx : 0 < x) (hA : 0 ≤ A p) (hB : 0 < B p) :
    logFracAux A B x p = Real.log (1 + A p / B p) ↔ x = 1 / B p := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ logFracAux_eval_opt A B hA hB⟩
  rw [logFracAux_eq_log_add_gap A B hx hA hB] at h
  have hxB_eq : x * B p = 1 := by
    by_contra hne
    linarith [Real.log_lt_sub_one_of_pos (mul_pos hx hB) hne]
  exact (eq_div_iff hB.ne').mpr hxB_eq

/-- Equivalence of maximizers for the logarithmic fractional transform on $(0, \infty) \times S$. -/
theorem logFracAux_isMaxOn_iff {P : Type*} {A B : P → ℝ} {S : Set P}
    (hA : ∀ q ∈ S, 0 ≤ A q) (hB : ∀ q ∈ S, 0 < B q) {x : ℝ} {p : P} (hx : 0 < x) (hp : p ∈ S) :
    IsMaxOn (fun xp : ℝ × P ↦ logFracAux A B xp.1 xp.2) (Set.Ioi 0 ×ˢ S) (x, p) ↔
      IsMaxOn (fun q ↦ Real.log (1 + A q / B q)) S p ∧ x = 1 / B p := by
  constructor
  · intro hmax
    have hmem_p : (1 / B p, p) ∈ Set.Ioi 0 ×ˢ S := ⟨one_div_pos.mpr (hB p hp), hp⟩
    have hopt : logFracAux A B (1 / B p) p ≤ logFracAux A B x p := hmax hmem_p
    rw [logFracAux_eval_opt A B (hA p hp) (hB p hp)] at hopt
    have heq := le_antisymm (logFracAux_le_log A B hx (hA p hp) (hB p hp)) hopt
    refine ⟨fun q hq ↦ ?_, (logFracAux_eq_log_iff A B hx (hA p hp) (hB p hp)).mp heq⟩
    have hmem_q : (1 / B q, q) ∈ Set.Ioi 0 ×ˢ S := ⟨one_div_pos.mpr (hB q hq), hq⟩
    have hq_le : logFracAux A B (1 / B q) q ≤ logFracAux A B x p := hmax hmem_q
    rwa [logFracAux_eval_opt A B (hA q hq) (hB q hq), heq] at hq_le
  · rintro ⟨hmax, rfl⟩ ⟨y, q⟩ ⟨hy, hq⟩
    change logFracAux A B y q ≤ logFracAux A B (1 / B p) p
    rw [logFracAux_eval_opt A B (hA p hp) (hB p hp)]
    exact (logFracAux_le_log A B hy (hA q hq) (hB q hq)).trans (hmax hq)

/-- Equality of optimal objective values for the logarithmic fractional transform. -/
theorem logFracAux_sSup_eq {P : Type*} {A B : P → ℝ} {S : Set P}
    (hA : ∀ q ∈ S, 0 ≤ A q) (hB : ∀ q ∈ S, 0 < B q) (hS : S.Nonempty) :
    sSup ((fun xp : ℝ × P ↦ logFracAux A B xp.1 xp.2) '' (Set.Ioi 0 ×ˢ S)) =
      sSup ((fun q ↦ Real.log (1 + A q / B q)) '' S) := by
  obtain ⟨p₀, hp₀⟩ := hS
  refine csSup_eq_of_upperBounds_eq ⟨_, ⟨(1, p₀), ⟨zero_lt_one, hp₀⟩, rfl⟩⟩ ⟨_, p₀, hp₀, rfl⟩ ?_
  ext M
  simp only [mem_upperBounds, Set.mem_image, Prod.exists, Set.mem_prod, Set.mem_Ioi]
  constructor
  · rintro hM _ ⟨q, hq, rfl⟩
    exact hM _ ⟨1 / B q, q, ⟨one_div_pos.mpr (hB q hq), hq⟩,
      logFracAux_eval_opt A B (hA q hq) (hB q hq)⟩
  · rintro hM _ ⟨y, q, ⟨hy, hq⟩, rfl⟩
    exact (logFracAux_le_log A B hy (hA q hq) (hB q hq)).trans (hM _ ⟨q, hq, rfl⟩)

/-! ### 6. LFT SLqP Problem Equivalence and Block Concavity -/

/-- LFT auxiliary rate $\check{r}_k(x_k, p) = -x_k B_k(p) + \log(x_k (A_k(p) + B_k(p))) + 1$. -/
noncomputable def lftAuxRate {K : ℕ} (h : Fin K → Fin K → ℂ) (σSq : ℝ) (x p : Fin K → ℝ)
    (k : Fin K) : ℝ :=
  -x k * interfNoisePower h σSq p k +
    Real.log (x k * (signalPower h p k + interfNoisePower h σSq p k)) + 1

lemma lftAuxRate_def {K : ℕ} (h : Fin K → Fin K → ℂ) (σSq : ℝ) (x p : Fin K → ℝ) :
    lftAuxRate h σSq x p = fun k ↦ -x k * interfNoisePower h σSq p k +
      Real.log (x k * (signalPower h p k + interfNoisePower h σSq p k)) + 1 := by rfl

@[simp]
theorem lftAuxRate_apply {K : ℕ} (h : Fin K → Fin K → ℂ) (σSq : ℝ) (x p : Fin K → ℝ)
    (k : Fin K) : lftAuxRate h σSq x p k = -x k * interfNoisePower h σSq p k +
      Real.log (x k * (signalPower h p k + interfNoisePower h σSq p k)) + 1 := by rfl

theorem lftAuxRate_eq_logFracAux {K : ℕ} (h : Fin K → Fin K → ℂ) (σSq : ℝ) (x p : Fin K → ℝ)
    (k : Fin K) : lftAuxRate h σSq x p k =
      logFracAux (fun q ↦ signalPower h q k) (fun q ↦ interfNoisePower h σSq q k) (x k) p := by
  rfl

/-- LFT auxiliary SLqP objective $f_m(\check{r}_1(x_1, p), \ldots, \check{r}_K(x_K, p))$. -/
noncomputable def lftAuxObj {K : ℕ} (m : ℕ) (h : Fin K → Fin K → ℂ) (σSq : ℝ)
    (x p : Fin K → ℝ) : ℝ :=
  slqp m (lftAuxRate h σSq x p)

lemma lftAuxObj_def {K : ℕ} (m : ℕ) (h : Fin K → Fin K → ℂ) (σSq : ℝ) :
    lftAuxObj m h σSq = fun x p ↦ slqp m (lftAuxRate h σSq x p) := by rfl

@[simp]
theorem lftAuxObj_apply {K : ℕ} (m : ℕ) (h : Fin K → Fin K → ℂ) (σSq : ℝ) (x p : Fin K → ℝ) :
    lftAuxObj m h σSq x p = slqp m (lftAuxRate h σSq x p) := by rfl

/-- Feasible domain $\mathbb{R}_{++}^K \times \mathcal{P}$ of the LFT auxiliary problem. -/
def lftFeasibleDomain (K : ℕ) (Pmax : ℝ) : Set ((Fin K → ℝ) × (Fin K → ℝ)) :=
  {xp : (Fin K → ℝ) × (Fin K → ℝ) | (∀ k, 0 < xp.1 k) ∧ xp.2 ∈ shortTermFeasibleSet K Pmax}

lemma lftFeasibleDomain_def (K : ℕ) (Pmax : ℝ) :
    lftFeasibleDomain K Pmax = {xp : (Fin K → ℝ) × (Fin K → ℝ) |
      (∀ k, 0 < xp.1 k) ∧ xp.2 ∈ shortTermFeasibleSet K Pmax} := by rfl

@[simp]
theorem mem_lftFeasibleDomain_iff {K : ℕ} {Pmax : ℝ} {xp : (Fin K → ℝ) × (Fin K → ℝ)} :
    xp ∈ lftFeasibleDomain K Pmax ↔ (∀ k, 0 < xp.1 k) ∧ xp.2 ∈ shortTermFeasibleSet K Pmax := by
  rfl

/-- Optimal LFT auxiliary variable update $x_k = 1 / B_k(p)$. -/
noncomputable def lftOptX {K : ℕ} (h : Fin K → Fin K → ℂ) (σSq : ℝ) (p : Fin K → ℝ)
    (k : Fin K) : ℝ :=
  1 / interfNoisePower h σSq p k

lemma lftOptX_def {K : ℕ} (h : Fin K → Fin K → ℂ) (σSq : ℝ) (p : Fin K → ℝ) :
    lftOptX h σSq p = fun k ↦ 1 / interfNoisePower h σSq p k := by rfl

@[simp]
theorem lftOptX_apply {K : ℕ} (h : Fin K → Fin K → ℂ) (σSq : ℝ) (p : Fin K → ℝ) (k : Fin K) :
    lftOptX h σSq p k = 1 / interfNoisePower h σSq p k := by rfl

theorem lftOptX_pos {K : ℕ} (h : Fin K → Fin K → ℂ) {σSq Pmax : ℝ} (hσ : 0 < σSq)
    {p : Fin K → ℝ} (hp : p ∈ shortTermFeasibleSet K Pmax) (k : Fin K) :
    0 < lftOptX h σSq p k :=
  one_div_pos.mpr (interfNoisePower_pos h hσ (nonneg_of_mem_shortTerm hp) k)

theorem lftOptX_mem_lftFeasibleDomain {K : ℕ} (h : Fin K → Fin K → ℂ) {σSq Pmax : ℝ}
    (hσ : 0 < σSq) {p : Fin K → ℝ} (hp : p ∈ shortTermFeasibleSet K Pmax) :
    (lftOptX h σSq p, p) ∈ lftFeasibleDomain K Pmax :=
  ⟨lftOptX_pos h hσ hp, hp⟩

theorem lftAuxRate_lftOptX {K : ℕ} (h : Fin K → Fin K → ℂ) {σSq Pmax : ℝ} (hσ : 0 < σSq)
    {p : Fin K → ℝ} (hp : p ∈ shortTermFeasibleSet K Pmax) :
    lftAuxRate h σSq (lftOptX h σSq p) p = interfRate h σSq p := by
  have hp_nn := nonneg_of_mem_shortTerm hp
  ext k
  rw [lftAuxRate_eq_logFracAux, lftOptX_apply,
    logFracAux_eval_opt (fun q ↦ signalPower h q k) (fun q ↦ interfNoisePower h σSq q k)
      (signalPower_nonneg h (hp_nn k)) (interfNoisePower_pos h hσ hp_nn k),
    interfRate_apply]

theorem lftAuxObj_lftOptX {K : ℕ} (m : ℕ) (h : Fin K → Fin K → ℂ) {σSq Pmax : ℝ} (hσ : 0 < σSq)
    {p : Fin K → ℝ} (hp : p ∈ shortTermFeasibleSet K Pmax) :
    lftAuxObj m h σSq (lftOptX h σSq p) p = shortTermSLqPObj m h σSq p := by
  rw [lftAuxObj_apply, lftAuxRate_lftOptX h hσ hp, shortTermSLqPObj_apply]

theorem lftAuxRate_le_interfRate {K : ℕ} (h : Fin K → Fin K → ℂ) {σSq Pmax : ℝ} (hσ : 0 < σSq)
    {x p : Fin K → ℝ} (hxp : (x, p) ∈ lftFeasibleDomain K Pmax) (k : Fin K) :
    lftAuxRate h σSq x p k ≤ interfRate h σSq p k := by
  have hp_nn := nonneg_of_mem_shortTerm hxp.2
  rw [lftAuxRate_eq_logFracAux, interfRate_apply]
  exact logFracAux_le_log (fun q ↦ signalPower h q k) (fun q ↦ interfNoisePower h σSq q k)
    (hxp.1 k) (signalPower_nonneg h (hp_nn k)) (interfNoisePower_pos h hσ hp_nn k)

theorem lftAuxRate_eq_interfRate_iff {K : ℕ} (h : Fin K → Fin K → ℂ) {σSq Pmax : ℝ}
    (hσ : 0 < σSq) {x p : Fin K → ℝ} (hxp : (x, p) ∈ lftFeasibleDomain K Pmax) (k : Fin K) :
    lftAuxRate h σSq x p k = interfRate h σSq p k ↔ x k = lftOptX h σSq p k := by
  have hp_nn := nonneg_of_mem_shortTerm hxp.2
  rw [lftAuxRate_eq_logFracAux, interfRate_apply, lftOptX_apply]
  exact logFracAux_eq_log_iff (fun q ↦ signalPower h q k) (fun q ↦ interfNoisePower h σSq q k)
    (hxp.1 k) (signalPower_nonneg h (hp_nn k)) (interfNoisePower_pos h hσ hp_nn k)

theorem lftAuxObj_le_shortTermSLqPObj {K : ℕ} (m : ℕ) (h : Fin K → Fin K → ℂ) {σSq Pmax : ℝ}
    (hσ : 0 < σSq) {x p : Fin K → ℝ} (hxp : (x, p) ∈ lftFeasibleDomain K Pmax) :
    lftAuxObj m h σSq x p ≤ shortTermSLqPObj m h σSq p := by
  rw [lftAuxObj_apply, shortTermSLqPObj_apply]
  exact slqp_mono m fun k ↦ lftAuxRate_le_interfRate h hσ hxp k

/-- Equivalence of maximizers between the LFT auxiliary problem and the short-term SLqP problem. -/
theorem lft_isMaxOn_iff {K : ℕ} (m : ℕ) (h : Fin K → Fin K → ℂ) {σSq Pmax : ℝ} (hσ : 0 < σSq)
    {x p : Fin K → ℝ} (hxp : (x, p) ∈ lftFeasibleDomain K Pmax) :
    IsMaxOn (fun xp ↦ lftAuxObj m h σSq xp.1 xp.2) (lftFeasibleDomain K Pmax) (x, p) ↔
      IsMaxOn (shortTermSLqPObj m h σSq) (shortTermFeasibleSet K Pmax) p ∧
        lftAuxObj m h σSq x p = shortTermSLqPObj m h σSq p := by
  constructor
  · intro hmax
    have hge : shortTermSLqPObj m h σSq p ≤ lftAuxObj m h σSq x p := by
      rw [← lftAuxObj_lftOptX m h hσ hxp.2]
      exact hmax (lftOptX_mem_lftFeasibleDomain h hσ hxp.2)
    have heq := le_antisymm (lftAuxObj_le_shortTermSLqPObj m h hσ hxp) hge
    refine ⟨fun q hq ↦ ?_, heq⟩
    have hq_le : lftAuxObj m h σSq (lftOptX h σSq q) q ≤ lftAuxObj m h σSq x p :=
      hmax (lftOptX_mem_lftFeasibleDomain h hσ hq)
    rwa [lftAuxObj_lftOptX m h hσ hq, heq] at hq_le
  · rintro ⟨hmax, heq⟩ ⟨y, q⟩ hyq
    change lftAuxObj m h σSq y q ≤ lftAuxObj m h σSq x p
    rw [heq]
    exact (lftAuxObj_le_shortTermSLqPObj m h hσ hyq).trans (hmax hyq.2)

theorem lft_mem_and_isMaxOn_iff {K : ℕ} (m : ℕ) (h : Fin K → Fin K → ℂ) {σSq Pmax : ℝ}
    (hσ : 0 < σSq) {x p : Fin K → ℝ} :
    ((x, p) ∈ lftFeasibleDomain K Pmax ∧
        IsMaxOn (fun xp ↦ lftAuxObj m h σSq xp.1 xp.2) (lftFeasibleDomain K Pmax) (x, p)) ↔
      IsMaxOn (shortTermSLqPObj m h σSq) (shortTermFeasibleSet K Pmax) p ∧
        (x, p) ∈ lftFeasibleDomain K Pmax ∧
        lftAuxObj m h σSq x p = shortTermSLqPObj m h σSq p := by
  by_cases hxp : (x, p) ∈ lftFeasibleDomain K Pmax
  · simp only [hxp, true_and, lft_isMaxOn_iff m h hσ hxp]
  · simp only [hxp, false_and, and_false]

theorem lft_isMaxOn_lftOptX_iff {K : ℕ} (m : ℕ) (h : Fin K → Fin K → ℂ) {σSq Pmax : ℝ}
    (hσ : 0 < σSq) {p : Fin K → ℝ} (hp : p ∈ shortTermFeasibleSet K Pmax) :
    IsMaxOn (fun xp ↦ lftAuxObj m h σSq xp.1 xp.2) (lftFeasibleDomain K Pmax)
      (lftOptX h σSq p, p) ↔
      IsMaxOn (shortTermSLqPObj m h σSq) (shortTermFeasibleSet K Pmax) p := by
  rw [lft_isMaxOn_iff m h hσ (lftOptX_mem_lftFeasibleDomain h hσ hp),
    lftAuxObj_lftOptX m h hσ hp, and_iff_left rfl]

/-- Equality of optimal objective values between the LFT auxiliary problem and the short-term SLqP
problem. -/
theorem lft_sSup_eq {K : ℕ} (m : ℕ) (h : Fin K → Fin K → ℂ) {σSq Pmax : ℝ}
    (hσ : 0 < σSq) (hP : 0 ≤ Pmax) :
    sSup ((fun xp ↦ lftAuxObj m h σSq xp.1 xp.2) '' lftFeasibleDomain K Pmax) =
      sSup (shortTermSLqPObj m h σSq '' shortTermFeasibleSet K Pmax) := by
  obtain ⟨p₀, hp₀⟩ := nonempty_shortTermFeasibleSet K hP
  refine csSup_eq_of_upperBounds_eq
    ⟨_, ⟨(lftOptX h σSq p₀, p₀), lftOptX_mem_lftFeasibleDomain h hσ hp₀, rfl⟩⟩
    ⟨_, p₀, hp₀, rfl⟩ ?_
  ext M
  simp only [mem_upperBounds, Set.mem_image, Prod.exists]
  constructor
  · rintro hM _ ⟨q, hq, rfl⟩
    exact hM _ ⟨lftOptX h σSq q, q, lftOptX_mem_lftFeasibleDomain h hσ hq,
      lftAuxObj_lftOptX m h hσ hq⟩
  · rintro hM _ ⟨y, q, hyq, rfl⟩
    exact (lftAuxObj_le_shortTermSLqPObj m h hσ hyq).trans (hM _ ⟨q, hyq.2, rfl⟩)

theorem concaveOn_lftAuxRate {K : ℕ} (h : Fin K → Fin K → ℂ) {σSq : ℝ} (hσ : 0 < σSq)
    (Pmax : ℝ) {x : Fin K → ℝ} (hx : ∀ k, 0 < x k) (k : Fin K) :
    ConcaveOn ℝ (shortTermFeasibleSet K Pmax) (fun p ↦ lftAuxRate h σSq x p k) := by
  refine ⟨convex_shortTermFeasibleSet K Pmax, fun p₁ hp₁ p₂ hp₂ a b ha hb hab ↦ ?_⟩
  have hp₁_nn := nonneg_of_mem_shortTerm hp₁
  have hp₂_nn := nonneg_of_mem_shortTerm hp₂
  have hu₁ : 0 < x k * (signalPower h p₁ k + interfNoisePower h σSq p₁ k) :=
    mul_pos (hx k) (add_pos_of_nonneg_of_pos (signalPower_nonneg h (hp₁_nn k))
      (interfNoisePower_pos h hσ hp₁_nn k))
  have hu₂ : 0 < x k * (signalPower h p₂ k + interfNoisePower h σSq p₂ k) :=
    mul_pos (hx k) (add_pos_of_nonneg_of_pos (signalPower_nonneg h (hp₂_nn k))
      (interfNoisePower_pos h hσ hp₂_nn k))
  have hlog_conc := strictConcaveOn_log_Ioi.concaveOn.2 hu₁ hu₂ ha hb hab
  simp only [lftAuxRate_apply, smul_eq_mul] at hlog_conc ⊢
  have harg_aff :
      x k * (signalPower h (a • p₁ + b • p₂) k + interfNoisePower h σSq (a • p₁ + b • p₂) k) =
        a * (x k * (signalPower h p₁ k + interfNoisePower h σSq p₁ k)) +
          b * (x k * (signalPower h p₂ k + interfNoisePower h σSq p₂ k)) := by
    rw [signalPower_combo, interfNoisePower_combo h σSq p₁ p₂ hab k]; ring
  rw [harg_aff, interfNoisePower_combo h σSq p₁ p₂ hab k]
  linear_combination hlog_conc + hab

/-- Block concavity of the LFT auxiliary objective `lftAuxObj` on the entire feasible box
`shortTermFeasibleSet K Pmax` for fixed $x \in \mathbb{R}_{++}^K$ and $\sigma^2 > 0$. -/
theorem concaveOn_lftAuxObj {K : ℕ} (m : ℕ) (h : Fin K → Fin K → ℂ) {σSq : ℝ} (hσ : 0 < σSq)
    (Pmax : ℝ) {x : Fin K → ℝ} (hx : ∀ k, 0 < x k) :
    ConcaveOn ℝ (shortTermFeasibleSet K Pmax) (fun p ↦ lftAuxObj m h σSq x p) :=
  concaveOn_slqp_comp m (convex_shortTermFeasibleSet K Pmax) (concaveOn_lftAuxRate h hσ Pmax hx)

end Papers.arxiv_2403_16344
