module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanislav Morozov, Dmitry Zheltkov,
   Alexander Osinsky, "Accelerated alternating minimization algorithm for low-rank
   approximations in the Chebyshev norm", arXiv:2410.05247 (v2),
   https://arxiv.org/abs/2410.05247. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_05247.Equioscillation
public import Papers.arxiv_2410_05247.InterchangeSign

import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.Topology.Semicontinuity.Defs

/-!
# Alternating Minimization Properties and Alternance Lemmas for `arXiv:2410.05247`

Formalization of `alternance.tex` (§6.1) and
`appendix_theorems.tex` from Morozov–Zheltkov–Osinsky,
*Accelerated alternating minimization algorithm for low-rank approximations in the Chebyshev norm*,
under standard Lean axioms:

* `am_error_antitone` and `am_smul_equivariance`: basic monotonicity and scaling invariance of the
  alternating minimization method (`lemma:basic_prop` (i)–(ii)).
* `amLimitError_nonneg`, `amLimitError_smul`, `amLimitError_amStep`, `tendsto_am_error`,
  `amLimitError_le_step`, `amLimitError_le_init`, and `upperSemicontinuousAt_amLimitError`:
  convergence and basic properties of the limit error `E(A, V)` (`lemma:basic_prop_E` (i)–(iii)).
* `amNormalizedStep`, `amNormalizedIter`, `amNormalizedIter_eq_scale`: the renormalized iteration
  procedure of `alg:alternating_minimization` and its equivalence to rescaled unnormalized iterates.
* `alt_basic1`: existence of an alternating `(r + 1)`-column selection for every active row
  (`lemma:alt_basic1`).
* `alt_basic2_activeSet_subset` and `alt_basic2_tfae`: active-set containment and three-way
  characterization of active columns when one half-step preserves error (`lemma:alt_basic2`).
* `alt_basic3`: existence of a `2`-way alternance of rank `r` when both error and active set
  stabilize across one half-step (`lemma:alt_basic3`).
* `alt_basic4`: backward propagation of a `2`-way alternance of rank `r` across one full step
  when error is preserved (`lemma:alt_basic4`).
* `existence_alternance1`: limit-point error identity `E(A, Ξ) = ‖A - φ(A, Ξ) Ξᵀ‖ = E(A, V)`
  under the repaired hypothesis `IsAMCorrect A Ξ` (`lemma:existence_alternance1`).
* `existence_alternance2`: finite stabilization and `2`-way alternance whenever
  `‖A - φ(A, V) Vᵀ‖ = E(A, V)` (`lemma:existence_alternance2`).
-/

public section

namespace Papers.arxiv_2410_05247

open scoped Matrix Matrix.Norms.Elementwise

/-! ### Basic properties of alternating minimization (`lemma:basic_prop`) -/

/-- Monotonicity of Chebyshev residual errors along alternating minimization
(`lemma:basic_prop` (i), `alternance.tex:48-53`): for all `t : ℕ`,
`‖A - U^{(t+1)} (V^{(t)})ᵀ‖ ≥ ‖A - U^{(t+1)} (V^{(t+1)})ᵀ‖ ≥ ‖A - U^{(t+2)} (V^{(t+1)})ᵀ‖`. -/
theorem am_error_antitone {m n r : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (V0 : Matrix (Fin n) (Fin r) ℝ) (t : ℕ) :
    ‖A - amU A V0 (t + 1) * (amV A V0 (t + 1))ᵀ‖ ≤
      ‖A - amU A V0 t * (amV A V0 (t + 1))ᵀ‖ ∧
    ‖A - amU A V0 t * (amV A V0 (t + 1))ᵀ‖ ≤
      ‖A - amU A V0 t * (amV A V0 t)ᵀ‖ := by
  refine ⟨?_, ?_⟩
  · rw [amU_eq]
    exact norm_sub_phi_mul_transpose_le A (amU A V0 t) (amV A V0 (t + 1))
  · rw [amV_succ]
    exact norm_sub_mul_psi_transpose_le A (amU A V0 t) (amV A V0 t)

/-- Monotonicity of the sequence `t ↦ ‖A - U^{(t+1)} (V^{(t+1)})ᵀ‖`. -/
theorem antitone_am_error {m n r : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (V0 : Matrix (Fin n) (Fin r) ℝ) :
    Antitone fun t : ℕ ↦ ‖A - amU A V0 t * (amV A V0 (t + 1))ᵀ‖ := by
  refine antitone_nat_of_succ_le fun t ↦ ?_
  have h1 := (am_error_antitone A V0 t).1
  have h2 := (am_error_antitone A V0 (t + 1)).2
  exact h2.trans h1

/-- Scaling equivariance of alternating minimization (`lemma:basic_prop` (ii),
`alternance.tex:54`): scaling the initial Chebyshev matrix `V0` by `α ≠ 0` scales `U^{(t+1)}` by
`α⁻¹` and `V^{(t)}` by `α`. -/
theorem am_smul_equivariance {m n r : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {V0 : Matrix (Fin n) (Fin r) ℝ}
    {U U' : ℕ → Matrix (Fin m) (Fin r) ℝ} {V V' : ℕ → Matrix (Fin n) (Fin r) ℝ}
    {α : ℝ} (hα : α ≠ 0)
    (hAM : IsAlternatingMinimization A V0 U V)
    (hAM' : IsAlternatingMinimization A (α • V0) U' V') :
    ∀ t : ℕ, U' t = α⁻¹ • U t ∧ V' t = α • V t := by
  obtain ⟨hcorr, rfl, rfl⟩ := (isAlternatingMinimization_iff A V0 U V).mp hAM
  obtain ⟨_, rfl, rfl⟩ := (isAlternatingMinimization_iff A (α • V0) U' V').mp hAM'
  intro t
  exact ⟨(hcorr.amV_smul_and_amU_smul hα t).2, (hcorr.amV_smul_and_amU_smul hα t).1⟩

/-! ### Convergence and properties of `E(A, V)` (`lemma:basic_prop_E`) -/

/-- The alternating minimization error sequence converges to `amLimitError A V0`. -/
theorem tendsto_am_error {m n r : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (V0 : Matrix (Fin n) (Fin r) ℝ) :
    Filter.Tendsto (fun t : ℕ ↦ ‖A - amU A V0 t * (amV A V0 (t + 1))ᵀ‖)
      Filter.atTop (nhds (amLimitError A V0)) := by
  rw [amLimitError_def]
  exact tendsto_atTop_ciInf (antitone_am_error A V0) ⟨0, by rintro _ ⟨t, rfl⟩; exact norm_nonneg _⟩

/-- The alternating minimization error sequence `‖A - U^{(t+1)} (V^{(t)})ᵀ‖` also converges to
`amLimitError A V0`. -/
theorem tendsto_am_error_half {m n r : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (V0 : Matrix (Fin n) (Fin r) ℝ) :
    Filter.Tendsto (fun t : ℕ ↦ ‖A - amU A V0 t * (amV A V0 t)ᵀ‖)
      Filter.atTop (nhds (amLimitError A V0)) := by
  have ht := tendsto_am_error A V0
  have hshift : Filter.Tendsto (fun t : ℕ ↦ ‖A - amU A V0 (t + 1) * (amV A V0 (t + 1))ᵀ‖)
      Filter.atTop (nhds (amLimitError A V0)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun t : ℕ ↦ ‖A - amU A V0 (t + 1) * (amV A V0 (t + 2))ᵀ‖)
      (h := fun t : ℕ ↦ ‖A - amU A V0 t * (amV A V0 (t + 1))ᵀ‖)
      (ht.comp (Filter.tendsto_add_atTop_nat 1)) ht ?_ ?_
    · intro t
      exact (am_error_antitone A V0 (t + 1)).2
    · intro t
      exact (am_error_antitone A V0 t).1
  exact (Filter.tendsto_add_atTop_iff_nat 1).mp hshift

/-- `amLimitError A V0` is bounded above by the error after `t + 1` steps. -/
theorem amLimitError_le_step {m n r : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (V0 : Matrix (Fin n) (Fin r) ℝ) (t : ℕ) :
    amLimitError A V0 ≤ ‖A - amU A V0 t * (amV A V0 (t + 1))ᵀ‖ := by
  rw [amLimitError_def]
  exact ciInf_le ⟨0, by rintro _ ⟨s, rfl⟩; exact norm_nonneg _⟩ t

/-- `amLimitError A V0` is bounded above by the initial half-step error `‖A - φ(A, V0) V0ᵀ‖`. -/
theorem amLimitError_le_init {m n r : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (V0 : Matrix (Fin n) (Fin r) ℝ) :
    amLimitError A V0 ≤ ‖A - phi A V0 * V0ᵀ‖ := by
  calc amLimitError A V0
      ≤ ‖A - amU A V0 0 * (amV A V0 1)ᵀ‖ := amLimitError_le_step A V0 0
    _ ≤ ‖A - amU A V0 0 * (amV A V0 0)ᵀ‖ := (am_error_antitone A V0 0).2
    _ = ‖A - phi A V0 * V0ᵀ‖ := by simp

/-- Nonnegativity of the limit error `E(A, V) ≥ 0` (`lemma:basic_prop_E` (i),
`alternance.tex:77`). -/
theorem amLimitError_nonneg {m n r : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (V0 : Matrix (Fin n) (Fin r) ℝ) :
    0 ≤ amLimitError A V0 := by
  rw [amLimitError_def]
  exact le_ciInf fun t ↦ norm_nonneg _

/-- Scaling invariance of the limit error `E(A, α V) = E(A, V)` for `α ≠ 0`
(`lemma:basic_prop_E` (i), `alternance.tex:77`). -/
theorem amLimitError_smul {m n r : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {V0 : Matrix (Fin n) (Fin r) ℝ} (hcorr : IsAMCorrect A V0) {α : ℝ} (hα : α ≠ 0) :
    amLimitError A (α • V0) = amLimitError A V0 := by
  rw [amLimitError_def, amLimitError_def]
  congr 1
  funext t
  have hU := (hcorr.amV_smul_and_amU_smul hα t).2
  have hV := (hcorr.amV_smul_and_amU_smul hα (t + 1)).1
  rw [hU, hV, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    inv_mul_cancel₀ hα, one_smul]

/-- One-step invariance of the limit error `E(A, ψ(A, φ(A, V))) = E(A, V)`
(`lemma:basic_prop_E` (ii), `alternance.tex:78`). -/
theorem amLimitError_amStep {m n r : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (V0 : Matrix (Fin n) (Fin r) ℝ) :
    amLimitError A (amStep A V0) = amLimitError A V0 := by
  have h1 : Filter.Tendsto
      (fun t : ℕ ↦ ‖A - amU A (amStep A V0) t * (amV A (amStep A V0) (t + 1))ᵀ‖)
      Filter.atTop (nhds (amLimitError A (amStep A V0))) :=
    tendsto_am_error A (amStep A V0)
  have hfun :
      (fun t : ℕ ↦ ‖A - amU A (amStep A V0) t * (amV A (amStep A V0) (t + 1))ᵀ‖) =
        fun t : ℕ ↦ ‖A - amU A V0 (t + 1) * (amV A V0 (t + 2))ᵀ‖ := by
    funext t
    have hstep1 : amStep A V0 = amV A V0 1 := by
      rw [amV_succ, amStep_def, amU_zero]
    have hV1 : amV A (amStep A V0) (t + 1) = amV A V0 (t + 2) := by
      rw [hstep1, amV_add]
    have hU1 : amU A (amStep A V0) t = amU A V0 (t + 1) := by
      rw [hstep1, amU_add]
    rw [hV1, hU1]
  rw [hfun] at h1
  have h2 : Filter.Tendsto (fun t : ℕ ↦ ‖A - amU A V0 (t + 1) * (amV A V0 (t + 2))ᵀ‖)
      Filter.atTop (nhds (amLimitError A V0)) :=
    (tendsto_am_error A V0).comp (Filter.tendsto_add_atTop_nat 1)
  exact tendsto_nhds_unique h1 h2

/-- Multi-step invariance `E(A, V^{(t)}) = E(A, V0)`. -/
theorem amLimitError_amV {m n r : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (V0 : Matrix (Fin n) (Fin r) ℝ) (t : ℕ) :
    amLimitError A (amV A V0 t) = amLimitError A V0 := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hstep : amV A V0 (t + 1) = amStep A (amV A V0 t) := by
      rw [amV_succ, amStep_def, amU_eq]
    rw [hstep, amLimitError_amStep, ih]

/-- Continuity of `W ↦ amV A W t` and `W ↦ amU A W t` at any `V` where alternating minimization
is correct. -/
theorem IsAMCorrect.continuousAt_amV_and_amU {m n r : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {V : Matrix (Fin n) (Fin r) ℝ} (hcorr : IsAMCorrect A V) (t : ℕ) :
    ContinuousAt (fun W ↦ amV A W t) V ∧ ContinuousAt (fun W ↦ amU A W t) V := by
  have hcorr' := (isAMCorrect_def A V).mp hcorr
  induction t with
  | zero =>
    have h0V : (fun W : Matrix (Fin n) (Fin r) ℝ ↦ amV A W 0) = id := by
      funext W; exact amV_zero A W
    have h0U : (fun W : Matrix (Fin n) (Fin r) ℝ ↦ amU A W 0) = phi A := by
      funext W; exact amU_zero A W
    have hVcheb : V.IsChebyshev := by
      simpa only [amV_zero] using (hcorr' 0).1
    rw [h0V, h0U]
    exact ⟨continuousAt_id, continuousAt_phi A hVcheb⟩
  | succ t ih =>
    have hVnext : ContinuousAt (fun W ↦ amV A W (t + 1)) V := by
      have hfun : (fun W : Matrix (Fin n) (Fin r) ℝ ↦ amV A W (t + 1)) =
          fun W ↦ psi A (amU A W t) := by
        funext W
        exact amV_succ A W t
      rw [hfun]
      exact ContinuousAt.comp (f := fun W ↦ amU A W t) (g := psi A)
        (continuousAt_psi A (hcorr' t).2) ih.2
    refine ⟨hVnext, ?_⟩
    have hfun : (fun W : Matrix (Fin n) (Fin r) ℝ ↦ amU A W (t + 1)) =
        fun W ↦ phi A (amV A W (t + 1)) := by
      funext W
      exact amU_eq A W (t + 1)
    rw [hfun]
    exact ContinuousAt.comp (f := fun W ↦ amV A W (t + 1)) (g := phi A)
      (continuousAt_phi A (hcorr' (t + 1)).1) hVnext

private lemma continuousAt_matrix_mul_transpose {m n r : ℕ} {X : Type*} [TopologicalSpace X]
    {f : X → Matrix (Fin m) (Fin r) ℝ} {g : X → Matrix (Fin n) (Fin r) ℝ} {x : X}
    (hf : ContinuousAt f x) (hg : ContinuousAt g x) :
    ContinuousAt (fun w ↦ f w * (g w)ᵀ) x := by
  have hcomp : ∀ i : Fin m, ∀ j : Fin n, ContinuousAt (fun w ↦ (f w * (g w)ᵀ) i j) x := by
    intro i j
    have hterm : ∀ k : Fin r, ContinuousAt (fun w ↦ f w i k * g w j k) x := fun k ↦
      ((continuousAt_pi.mp (continuousAt_pi.mp hf i) k).mul
        (continuousAt_pi.mp (continuousAt_pi.mp hg j) k))
    have hsum : ∀ s : Finset (Fin r), ContinuousAt (fun w ↦ ∑ k ∈ s, f w i k * g w j k) x := by
      intro s
      classical
      induction s using Finset.induction with
      | empty => simpa using continuousAt_const
      | @insert a s ha ihs =>
        have hfun : (fun w ↦ ∑ k ∈ insert a s, f w i k * g w j k) =
            fun w ↦ f w i a * g w j a + ∑ k ∈ s, f w i k * g w j k := by
          funext w
          exact Finset.sum_insert ha
        rw [hfun]
        exact (hterm a).add ihs
    simpa only [Matrix.mul_apply, Matrix.transpose_apply] using hsum Finset.univ
  exact continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦ hcomp i j

/-- Continuity of the `t`-th alternating minimization residual error `W ↦ ‖A - U^{(t+1)}(W)
(V^{(t+1)}(W))ᵀ‖` at any `V` where `IsAMCorrect A V`. -/
theorem IsAMCorrect.continuousAt_am_error {m n r : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {V : Matrix (Fin n) (Fin r) ℝ} (hcorr : IsAMCorrect A V) (t : ℕ) :
    ContinuousAt (fun W ↦ ‖A - amU A W t * (amV A W (t + 1))ᵀ‖) V := by
  have hU : ContinuousAt (fun W ↦ amU A W t) V := (hcorr.continuousAt_amV_and_amU t).2
  have hV : ContinuousAt (fun W ↦ amV A W (t + 1)) V := (hcorr.continuousAt_amV_and_amU (t + 1)).1
  exact (continuousAt_const.sub (continuousAt_matrix_mul_transpose hU hV)).norm

/-- Upper semi-continuity of `W ↦ E(A, W)` at any `V` where alternating minimization is correct
(`lemma:basic_prop_E` (iii), `alternance.tex:79`). -/
theorem upperSemicontinuousAt_amLimitError {m n r : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {V : Matrix (Fin n) (Fin r) ℝ} (hcorr : IsAMCorrect A V) :
    UpperSemicontinuousAt (fun W ↦ amLimitError A W) V := by
  intro y hy
  have ht := tendsto_am_error A V
  have hev : ∀ᶠ t : ℕ in Filter.atTop, ‖A - amU A V t * (amV A V (t + 1))ᵀ‖ < y :=
    ht.eventually (gt_mem_nhds hy)
  obtain ⟨t, htlt⟩ := hev.exists
  have hcont := hcorr.continuousAt_am_error t
  have hnbhd : ∀ᶠ W in nhds V, ‖A - amU A W t * (amV A W (t + 1))ᵀ‖ < y :=
    hcont.eventually (gt_mem_nhds htlt)
  filter_upwards [hnbhd] with W hW
  exact (amLimitError_le_step A W t).trans_lt hW

/-! ### Renormalized alternating minimization procedure (`alg:alternating_minimization`) -/

/-- One renormalized alternating minimization step (`alg:alternating_minimization`,
`alternance.tex:90-109`), producing `(U_norm, V_norm)` with equal Chebyshev norms
`√(‖U‖ · ‖V‖)` and identical outer product `U_norm * V_normᵀ = U * Vᵀ`. -/
noncomputable def amNormalizedStep {m n r : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (Vprev : Matrix (Fin n) (Fin r) ℝ) :
    Matrix (Fin m) (Fin r) ℝ × Matrix (Fin n) (Fin r) ℝ :=
  let U := phi A Vprev
  let V := psi A U
  let C := Real.sqrt (‖U‖ * ‖V‖)
  ((C / ‖U‖) • U, (C / ‖V‖) • V)

/-- Definitional unfolding of `amNormalizedStep`. -/
theorem amNormalizedStep_def {m n r : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (Vprev : Matrix (Fin n) (Fin r) ℝ) :
    amNormalizedStep A Vprev =
      let U := phi A Vprev
      let V := psi A U
      let C := Real.sqrt (‖U‖ * ‖V‖)
      ((C / ‖U‖) • U, (C / ‖V‖) • V) := by
  rfl

/-- Product invariance and balanced norms for one renormalized step of
`alg:alternating_minimization` when both `U = φ(A, Vprev)` and `V = ψ(A, U)` are nonzero. -/
theorem amNormalizedStep_mul_transpose_and_norms {m n r : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (Vprev : Matrix (Fin n) (Fin r) ℝ)
    (hU : phi A Vprev ≠ 0) (hV : psi A (phi A Vprev) ≠ 0) :
    (amNormalizedStep A Vprev).1 * (amNormalizedStep A Vprev).2ᵀ =
      phi A Vprev * (psi A (phi A Vprev))ᵀ ∧
    ‖(amNormalizedStep A Vprev).1‖ = Real.sqrt (‖phi A Vprev‖ * ‖psi A (phi A Vprev)‖) ∧
    ‖(amNormalizedStep A Vprev).2‖ = Real.sqrt (‖phi A Vprev‖ * ‖psi A (phi A Vprev)‖) := by
  set U := phi A Vprev
  set V := psi A U
  set C := Real.sqrt (‖U‖ * ‖V‖)
  have hUn : 0 < ‖U‖ := norm_pos_iff.mpr hU
  have hVn : 0 < ‖V‖ := norm_pos_iff.mpr hV
  have hC0 : 0 ≤ C := Real.sqrt_nonneg _
  have hCsq : C * C = ‖U‖ * ‖V‖ := Real.mul_self_sqrt (mul_nonneg hUn.le hVn.le)
  have hprod : (C / ‖U‖) * (C / ‖V‖) = 1 := by
    field_simp [hUn.ne', hVn.ne']
    linarith [hCsq, sq C]
  refine ⟨?_, ?_, ?_⟩
  · change ((C / ‖U‖) • U) * ((C / ‖V‖) • V)ᵀ = U * Vᵀ
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hprod, one_smul]
  · change ‖(C / ‖U‖) • U‖ = C
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hC0 hUn.le), div_mul_cancel₀ _ hUn.ne']
  · change ‖(C / ‖V‖) • V‖ = C
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hC0 hVn.le), div_mul_cancel₀ _ hVn.ne']

/-- Sequence of renormalized pairs `(U_norm^{(t)}, V_norm^{(t)})` generated by
`alg:alternating_minimization`, starting from `V0` (with `t = 0` returning `(φ(A, V0), V0)` and
each subsequent step applying `amNormalizedStep`). -/
noncomputable def amNormalizedIter {m n r : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (V0 : Matrix (Fin n) (Fin r) ℝ) :
    ℕ → Matrix (Fin m) (Fin r) ℝ × Matrix (Fin n) (Fin r) ℝ
  | 0 => (phi A V0, V0)
  | t + 1 => amNormalizedStep A (amNormalizedIter A V0 t).2

/-- Equivalence between `alg:alternating_minimization` and unnormalized alternating minimization
(`alternance.tex:86`): when `IsAMCorrect A V0` and `0 < r`, every renormalized iterate is a
positive scalar multiple of the corresponding unnormalized iterate and preserves the exact
rank-`r` approximation `U^{(t)} (V^{(t)})ᵀ`. -/
theorem amNormalizedIter_eq_scale {m n r : ℕ} (hr : 0 < r)
    {A : Matrix (Fin m) (Fin n) ℝ} {V0 : Matrix (Fin n) (Fin r) ℝ}
    (hcorr : IsAMCorrect A V0) :
    ∀ t : ℕ, ∃ c : ℝ, 0 < c ∧
      (amNormalizedIter A V0 (t + 1)).1 = c⁻¹ • amU A V0 t ∧
      (amNormalizedIter A V0 (t + 1)).2 = c • amV A V0 (t + 1) ∧
      (amNormalizedIter A V0 (t + 1)).1 * (amNormalizedIter A V0 (t + 1)).2ᵀ =
        amU A V0 t * (amV A V0 (t + 1))ᵀ := by
  have hcorr' := (isAMCorrect_def A V0).mp hcorr
  have hcheb_ne : ∀ {p : ℕ} {M : Matrix (Fin p) (Fin r) ℝ}, M.IsChebyshev → M ≠ 0 := by
    intro p M hM h0
    obtain ⟨⟨e⟩, hdet⟩ := Matrix.isChebyshev_iff.mp hM
    have hzero : (M.submatrix e id).det = 0 := by
      rw [h0]
      have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
      have hsub0 : ((0 : Matrix (Fin p) (Fin r) ℝ).submatrix e id) = 0 := rfl
      rw [hsub0, Matrix.det_zero]
    exact hdet e hzero
  have hV_scale : ∀ t : ℕ, ∃ α : ℝ, 0 < α ∧ (amNormalizedIter A V0 t).2 = α • amV A V0 t := by
    intro t
    induction t with
    | zero => exact ⟨1, one_pos, by simp [amNormalizedIter]⟩
    | succ t ih =>
      obtain ⟨α, hα, hVt⟩ := ih
      have hU_eq : phi A (amNormalizedIter A V0 t).2 = α⁻¹ • amU A V0 t := by
        rw [hVt, phi_smul A (hcorr' t).1 hα.ne', amU_eq]
      have hV_eq : psi A (phi A (amNormalizedIter A V0 t).2) = α • amV A V0 (t + 1) := by
        rw [hU_eq, psi_smul A (hcorr' t).2 (inv_ne_zero hα.ne'), inv_inv, amV_succ]
      set U1 := phi A (amNormalizedIter A V0 t).2
      set V1 := psi A U1
      have hU1_ne : U1 ≠ 0 := by
        rw [hU_eq]
        exact smul_ne_zero (inv_ne_zero hα.ne') (hcheb_ne (hcorr' t).2)
      have hV1_ne : V1 ≠ 0 := by
        rw [hV_eq]
        exact smul_ne_zero hα.ne' (hcheb_ne (hcorr' (t + 1)).1)
      have hC_pos : 0 < Real.sqrt (‖U1‖ * ‖V1‖) :=
        Real.sqrt_pos.mpr (mul_pos (norm_pos_iff.mpr hU1_ne) (norm_pos_iff.mpr hV1_ne))
      have hc_pos : 0 < (Real.sqrt (‖U1‖ * ‖V1‖) / ‖V1‖) * α :=
        mul_pos (div_pos hC_pos (norm_pos_iff.mpr hV1_ne)) hα
      refine ⟨(Real.sqrt (‖U1‖ * ‖V1‖) / ‖V1‖) * α, hc_pos, ?_⟩
      change (Real.sqrt (‖U1‖ * ‖V1‖) / ‖V1‖) • V1 = _
      rw [hV_eq, smul_smul]
  intro t
  obtain ⟨α, hα, hVt⟩ := hV_scale t
  have hU_eq : phi A (amNormalizedIter A V0 t).2 = α⁻¹ • amU A V0 t := by
    rw [hVt, phi_smul A (hcorr' t).1 hα.ne', amU_eq]
  have hV_eq : psi A (phi A (amNormalizedIter A V0 t).2) = α • amV A V0 (t + 1) := by
    rw [hU_eq, psi_smul A (hcorr' t).2 (inv_ne_zero hα.ne'), inv_inv, amV_succ]
  set U1 := phi A (amNormalizedIter A V0 t).2
  set V1 := psi A U1
  have hU1_ne : U1 ≠ 0 := by
    rw [hU_eq]
    exact smul_ne_zero (inv_ne_zero hα.ne') (hcheb_ne (hcorr' t).2)
  have hV1_ne : V1 ≠ 0 := by
    rw [hV_eq]
    exact smul_ne_zero hα.ne' (hcheb_ne (hcorr' (t + 1)).1)
  have hUn : 0 < ‖U1‖ := norm_pos_iff.mpr hU1_ne
  have hVn : 0 < ‖V1‖ := norm_pos_iff.mpr hV1_ne
  set C := Real.sqrt (‖U1‖ * ‖V1‖)
  have hC_pos : 0 < C := Real.sqrt_pos.mpr (mul_pos hUn hVn)
  set c : ℝ := (C / ‖V1‖) * α
  have hc_pos : 0 < c := mul_pos (div_pos hC_pos hVn) hα
  have hCsq : C * C = ‖U1‖ * ‖V1‖ := Real.mul_self_sqrt (mul_nonneg hUn.le hVn.le)
  have hcinv : c⁻¹ = (C / ‖U1‖) * α⁻¹ := by
    dsimp only [c]
    field_simp [hUn.ne', hVn.ne', hα.ne', hC_pos.ne']
    linarith [hCsq]
  have h1 : (amNormalizedIter A V0 (t + 1)).1 = c⁻¹ • amU A V0 t := by
    calc (amNormalizedIter A V0 (t + 1)).1
        = (C / ‖U1‖) • U1 := rfl
      _ = (C / ‖U1‖) • (α⁻¹ • amU A V0 t) := by rw [hU_eq]
      _ = ((C / ‖U1‖) * α⁻¹) • amU A V0 t := smul_smul _ _ _
      _ = c⁻¹ • amU A V0 t := by rw [hcinv]
  have h2 : (amNormalizedIter A V0 (t + 1)).2 = c • amV A V0 (t + 1) := by
    calc (amNormalizedIter A V0 (t + 1)).2
        = (C / ‖V1‖) • V1 := rfl
      _ = (C / ‖V1‖) • (α • amV A V0 (t + 1)) := by rw [hV_eq]
      _ = c • amV A V0 (t + 1) := smul_smul _ _ _
  refine ⟨c, hc_pos, h1, h2, ?_⟩
  rw [h1, h2, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    inv_mul_cancel₀ hc_pos.ne', one_smul]

/-! ### Technical alternance lemmas (`appendix_theorems.tex`) -/

/-- `lemma:alt_basic1` (`appendix_theorems.tex:3-32`): for Chebyshev `V` and `U = φ(A, V)` with
`r < A.rank`, every active row `i ∈ activeRows A U V` admits a strictly increasing selection
`J : Fin (r + 1) → Fin n` of active entries `(i, J k) ∈ activeSet A U V` whose weighted residuals
`(A - U Vᵀ)_{i, J k} D_k(V(J))` strictly alternate in sign. -/
theorem alt_basic1 {m n r : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} (hr : r < A.rank)
    {V : Matrix (Fin n) (Fin r) ℝ} (hV : V.IsChebyshev)
    {i : Fin m} (hi : i ∈ activeRows A (phi A V) V) :
    ∃ J : Fin (r + 1) → Fin n,
      StrictMono J ∧
      (∀ k : Fin (r + 1), (i, J k) ∈ activeSet A (phi A V) V) ∧
      AlternatingSigns fun k : Fin (r + 1) ↦
        (A - phi A V * Vᵀ) i (J k) * (V.submatrix J id).omitRowDet k := by
  set U := phi A V
  obtain ⟨j₀, hj₀⟩ := mem_activeRows_iff.mp hi
  have hj₀_abs : |(A - U * Vᵀ) i j₀| = ‖A - U * Vᵀ‖ := mem_activeSet_iff.mp hj₀
  have hrow_eq : ‖A i - V *ᵥ U i‖ = ‖A - U * Vᵀ‖ := by
    refine le_antisymm ?_ ?_
    · rw [← sub_mul_transpose_row]
      exact norm_row_le_matrixNorm (A - U * Vᵀ) i
    · calc ‖A - U * Vᵀ‖ = |(A - U * Vᵀ) i j₀| := hj₀_abs.symm
        _ = ‖(A - U * Vᵀ) i j₀‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖(A - U * Vᵀ) i‖ := norm_le_pi_norm _ j₀
        _ = ‖A i - V *ᵥ U i‖ := by rw [sub_mul_transpose_row]
  have hpos : 0 < ‖A i - V *ᵥ U i‖ := by
    rw [hrow_eq]
    exact matrixNorm_sub_mul_transpose_pos_of_rank_lt hr U V
  have hbest : V.IsBestUniformApprox (A i) (U i) := by
    simpa only [U, phi_row] using Matrix.isBestUniformApprox_bestUniformApprox V (A i)
  obtain ⟨J, hJ_mono, hJ_abs, hJ_alt⟩ :=
    exists_submatrix_alternating_of_isBestUniformApprox hV hbest hpos
  refine ⟨J, hJ_mono, fun k ↦ ?_, ?_⟩
  · rw [mem_activeSet_iff]
    have hcomp : (A - U * Vᵀ) i (J k) = (A i - V *ᵥ U i) (J k) :=
      congr_fun (sub_mul_transpose_row A U V i) (J k)
    rw [hcomp, hJ_abs k, hrow_eq]
  · have hfun :
        (fun k : Fin (r + 1) ↦ (A - U * Vᵀ) i (J k) * (V.submatrix J id).omitRowDet k) =
          fun k : Fin (r + 1) ↦ (A i - V *ᵥ U i) (J k) * (V.submatrix J id).omitRowDet k := by
      funext k
      rw [congr_fun (sub_mul_transpose_row A U V i) (J k)]
    rw [hfun]
    exact hJ_alt

/-- Active-set containment and three-way characterization of active columns (`lemma:alt_basic2`,
`appendix_theorems.tex:36-134`): if `r < A.rank`, `U = φ(A, V)` is Chebyshev, `Ṽ = ψ(A, U)`, and
`‖A - U Vᵀ‖ = ‖A - U Ṽᵀ‖`, then `activeSet A U Ṽ ⊆ activeSet A U V` and the following are
equivalent for every column index `j : Fin n`:
1. `j ∈ activeCols A U Ṽ`,
2. `j ∈ activeCols A U V ∧ V j = Ṽ j`,
3. there exists a strictly increasing `I : Fin (r + 1) → Fin m` with `(I k, j) ∈ activeSet A U V`
   and alternating `(A - U Vᵀ)_{I k, j} D_k(U(I))`. -/
theorem alt_basic2_tfae {m n r : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} (hr : r < A.rank)
    {V : Matrix (Fin n) (Fin r) ℝ}
    (hU : (phi A V).IsChebyshev)
    (hnorm : ‖A - phi A V * Vᵀ‖ = ‖A - phi A V * (psi A (phi A V))ᵀ‖)
    (j : Fin n) :
    List.TFAE
      [ j ∈ activeCols A (phi A V) (psi A (phi A V)),
        j ∈ activeCols A (phi A V) V ∧ V j = psi A (phi A V) j,
        ∃ I : Fin (r + 1) → Fin m,
          StrictMono I ∧
          (∀ k : Fin (r + 1), (I k, j) ∈ activeSet A (phi A V) V) ∧
          AlternatingSigns fun k : Fin (r + 1) ↦
            (A - phi A V * Vᵀ) (I k) j * ((phi A V).submatrix I id).omitRowDet k ] := by
  set U := phi A V
  set Vt := psi A U
  have hbest_Vt : U.IsBestUniformApprox (Aᵀ j) (Vt j) := by
    simpa only [Vt, psi_row] using Matrix.isBestUniformApprox_bestUniformApprox U (Aᵀ j)
  have hcol_norm_le : ∀ W : Matrix (Fin n) (Fin r) ℝ,
      ‖Aᵀ j - U *ᵥ W j‖ ≤ ‖A - U * Wᵀ‖ := fun W ↦ by
    rw [← sub_mul_transpose_col]
    exact norm_col_le_matrixNorm (A - U * Wᵀ) j
  have hcol_eq_of_mem : ∀ {W : Matrix (Fin n) (Fin r) ℝ},
      j ∈ activeCols A U W → ‖Aᵀ j - U *ᵥ W j‖ = ‖A - U * Wᵀ‖ := by
    intro W hjW
    obtain ⟨i, hi⟩ := mem_activeCols_iff.mp hjW
    have hi_abs : |(A - U * Wᵀ) i j| = ‖A - U * Wᵀ‖ := mem_activeSet_iff.mp hi
    refine le_antisymm (hcol_norm_le W) ?_
    calc ‖A - U * Wᵀ‖ = |(A - U * Wᵀ) i j| := hi_abs.symm
      _ = ‖(A - U * Wᵀ) i j‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖fun i' ↦ (A - U * Wᵀ) i' j‖ := norm_le_pi_norm (fun i' ↦ (A - U * Wᵀ) i' j) i
      _ = ‖Aᵀ j - U *ᵥ W j‖ := by rw [sub_mul_transpose_col]
  have h12 : j ∈ activeCols A U Vt → j ∈ activeCols A U V ∧ V j = Vt j := by
    intro hjVt
    have hnorm_Vt : ‖Aᵀ j - U *ᵥ Vt j‖ = ‖A - U * Vtᵀ‖ := hcol_eq_of_mem hjVt
    have hle : ‖Aᵀ j - U *ᵥ Vt j‖ ≤ ‖Aᵀ j - U *ᵥ V j‖ :=
      (Matrix.isBestUniformApprox_iff.mp hbest_Vt) (V j)
    have hnorm_V_eq : ‖Aᵀ j - U *ᵥ V j‖ = ‖A - U * Vᵀ‖ :=
      le_antisymm (hcol_norm_le V) (by linarith [hnorm_Vt, hnorm, hle])
    have hbest_V : U.IsBestUniformApprox (Aᵀ j) (V j) := by
      rw [Matrix.isBestUniformApprox_iff]
      intro u
      have hu := (Matrix.isBestUniformApprox_iff.mp hbest_Vt) u
      linarith [hnorm_V_eq, hnorm_Vt, hnorm]
    have hVj_eq : V j = Vt j :=
      (hU.existsUnique_isBestUniformApprox (Aᵀ j)).unique hbest_V hbest_Vt
    refine ⟨?_, hVj_eq⟩
    obtain ⟨i, hi⟩ := mem_activeCols_iff.mp hjVt
    rw [mem_activeCols_iff]
    refine ⟨i, mem_activeSet_iff.mpr ?_⟩
    have hcomp : (A - U * Vᵀ) i j = (A - U * Vtᵀ) i j := by
      rw [congr_fun (sub_mul_transpose_col A U V j) i,
        congr_fun (sub_mul_transpose_col A U Vt j) i, hVj_eq]
    rw [hcomp, mem_activeSet_iff.mp hi, ← hnorm]
  have h23 : (j ∈ activeCols A U V ∧ V j = Vt j) →
      ∃ I : Fin (r + 1) → Fin m,
        StrictMono I ∧
        (∀ k : Fin (r + 1), (I k, j) ∈ activeSet A U V) ∧
        AlternatingSigns fun k : Fin (r + 1) ↦
          (A - U * Vᵀ) (I k) j * (U.submatrix I id).omitRowDet k := by
    rintro ⟨hjV, hVj⟩
    have hcol_V : ‖Aᵀ j - U *ᵥ V j‖ = ‖A - U * Vᵀ‖ := hcol_eq_of_mem hjV
    have hpos : 0 < ‖Aᵀ j - U *ᵥ V j‖ := by
      rw [hcol_V]
      exact matrixNorm_sub_mul_transpose_pos_of_rank_lt hr U V
    have hbest_V : U.IsBestUniformApprox (Aᵀ j) (V j) := by
      rw [hVj]
      exact hbest_Vt
    obtain ⟨I, hI_mono, hI_abs, hI_alt⟩ :=
      exists_submatrix_alternating_of_isBestUniformApprox hU hbest_V hpos
    refine ⟨I, hI_mono, fun k ↦ ?_, ?_⟩
    · rw [mem_activeSet_iff]
      have hcomp : (A - U * Vᵀ) (I k) j = (Aᵀ j - U *ᵥ V j) (I k) :=
        congr_fun (sub_mul_transpose_col A U V j) (I k)
      rw [hcomp, hI_abs k, hcol_V]
    · have hfun :
          (fun k : Fin (r + 1) ↦ (A - U * Vᵀ) (I k) j * (U.submatrix I id).omitRowDet k) =
            fun k : Fin (r + 1) ↦ (Aᵀ j - U *ᵥ V j) (I k) * (U.submatrix I id).omitRowDet k := by
        funext k
        rw [congr_fun (sub_mul_transpose_col A U V j) (I k)]
      rw [hfun]
      exact hI_alt
  have h31 : (∃ I : Fin (r + 1) → Fin m,
      StrictMono I ∧
      (∀ k : Fin (r + 1), (I k, j) ∈ activeSet A U V) ∧
      AlternatingSigns fun k : Fin (r + 1) ↦
        (A - U * Vᵀ) (I k) j * (U.submatrix I id).omitRowDet k) →
      j ∈ activeCols A U Vt := by
    rintro ⟨I, hI_mono, hI_act, hI_alt⟩
    have hjV : j ∈ activeCols A U V := mem_activeCols_iff.mpr ⟨I 0, hI_act 0⟩
    have hcol_V : ‖Aᵀ j - U *ᵥ V j‖ = ‖A - U * Vᵀ‖ := hcol_eq_of_mem hjV
    have hI_abs : ∀ k : Fin (r + 1), |(Aᵀ j - U *ᵥ V j) (I k)| = ‖Aᵀ j - U *ᵥ V j‖ := fun k ↦ by
      rw [← congr_fun (sub_mul_transpose_col A U V j) (I k), mem_activeSet_iff.mp (hI_act k),
        hcol_V]
    have hI_alt' : AlternatingSigns fun k : Fin (r + 1) ↦
        (Aᵀ j - U *ᵥ V j) (I k) * (U.submatrix I id).omitRowDet k := by
      have hfun :
          (fun k : Fin (r + 1) ↦ (Aᵀ j - U *ᵥ V j) (I k) * (U.submatrix I id).omitRowDet k) =
            fun k : Fin (r + 1) ↦ (A - U * Vᵀ) (I k) j * (U.submatrix I id).omitRowDet k := by
        funext k
        rw [congr_fun (sub_mul_transpose_col A U V j) (I k)]
      rw [hfun]
      exact hI_alt
    have hbest_V : U.IsBestUniformApprox (Aᵀ j) (V j) :=
      isBestUniformApprox_of_residual_alternating_signs hU hI_mono hI_abs hI_alt'
    have hVj_eq : V j = Vt j :=
      (hU.existsUnique_isBestUniformApprox (Aᵀ j)).unique hbest_V hbest_Vt
    rw [mem_activeCols_iff]
    refine ⟨I 0, mem_activeSet_iff.mpr ?_⟩
    have hcomp : (A - U * Vtᵀ) (I 0) j = (A - U * Vᵀ) (I 0) j := by
      rw [congr_fun (sub_mul_transpose_col A U Vt j) (I 0),
        congr_fun (sub_mul_transpose_col A U V j) (I 0), hVj_eq]
    rw [hcomp, mem_activeSet_iff.mp (hI_act 0), hnorm]
  tfae_have 1 → 2 := h12
  tfae_have 2 → 3 := h23
  tfae_have 3 → 1 := h31
  tfae_finish

/-- Active-set containment part of `lemma:alt_basic2` (`appendix_theorems.tex:40, 124-133`):
when `r < A.rank`, `U = φ(A, V)` is Chebyshev, `Ṽ = ψ(A, U)`, and `‖A - U Vᵀ‖ = ‖A - U Ṽᵀ‖`,
we have `activeSet A U Ṽ ⊆ activeSet A U V`. -/
theorem alt_basic2_activeSet_subset {m n r : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} (hr : r < A.rank)
    {V : Matrix (Fin n) (Fin r) ℝ} (hU : (phi A V).IsChebyshev)
    (hnorm : ‖A - phi A V * Vᵀ‖ = ‖A - phi A V * (psi A (phi A V))ᵀ‖) :
    activeSet A (phi A V) (psi A (phi A V)) ⊆ activeSet A (phi A V) V := by
  set U := phi A V
  set Vt := psi A U
  intro p hp
  have hj : p.2 ∈ activeCols A U Vt := mem_activeCols_iff.mpr ⟨p.1, hp⟩
  have h12 : p.2 ∈ activeCols A U Vt ↔ p.2 ∈ activeCols A U V ∧ V p.2 = Vt p.2 :=
    (alt_basic2_tfae hr hU hnorm p.2).out 1 2
  have hVj : V p.2 = Vt p.2 := (h12.mp hj).2
  rw [mem_activeSet_iff]
  have hcomp : (A - U * Vᵀ) p.1 p.2 = (A - U * Vtᵀ) p.1 p.2 := by
    rw [congr_fun (sub_mul_transpose_col A U V p.2) p.1,
      congr_fun (sub_mul_transpose_col A U Vt p.2) p.1, hVj]
  rw [hcomp, mem_activeSet_iff.mp hp, ← hnorm]

/-- Transpose version of `alt_basic2_activeSet_subset`: when `Ṽ = ψ(A, U)` is Chebyshev,
`Ũ = φ(A, Ṽ)`, and `‖A - U Ṽᵀ‖ = ‖A - Ũ Ṽᵀ‖`, we have
`activeSet A Ũ Ṽ ⊆ activeSet A U Ṽ` and `U i = Ũ i` for every `i ∈ activeRows A Ũ Ṽ`. -/
theorem alt_basic2_transpose_subset {m n r : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} (hr : r < A.rank)
    {U : Matrix (Fin m) (Fin r) ℝ}
    (hVt : (psi A U).IsChebyshev)
    (hnorm : ‖A - U * (psi A U)ᵀ‖ = ‖A - phi A (psi A U) * (psi A U)ᵀ‖) :
    activeSet A (phi A (psi A U)) (psi A U) ⊆ activeSet A U (psi A U) ∧
      ∀ i ∈ activeRows A (phi A (psi A U)) (psi A U), U i = phi A (psi A U) i := by
  set Vt := psi A U
  set Ut := phi A Vt
  have hrT : r < Aᵀ.rank := by simpa [Matrix.rank_transpose] using hr
  have hVt_eq : phi Aᵀ U = Vt := (psi_def A U).symm
  have hUt_eq : psi Aᵀ (phi Aᵀ U) = Ut := by
    rw [psi_def, Matrix.transpose_transpose, hVt_eq]
  have hnormT : ‖Aᵀ - phi Aᵀ U * Uᵀ‖ = ‖Aᵀ - phi Aᵀ U * (psi Aᵀ (phi Aᵀ U))ᵀ‖ := by
    have h1 : (A - U * Vtᵀ)ᵀ = Aᵀ - phi Aᵀ U * Uᵀ := by
      simp [Matrix.transpose_sub, Matrix.transpose_mul, hVt_eq]
    have h2 : (A - Ut * Vtᵀ)ᵀ = Aᵀ - phi Aᵀ U * (psi Aᵀ (phi Aᵀ U))ᵀ := by
      rw [hUt_eq, hVt_eq, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [← h1, ← h2, Matrix.norm_transpose, Matrix.norm_transpose]
    exact hnorm
  have hsubT : activeSet Aᵀ (phi Aᵀ U) (psi Aᵀ (phi Aᵀ U)) ⊆ activeSet Aᵀ (phi Aᵀ U) U :=
    alt_basic2_activeSet_subset hrT (by rwa [hVt_eq]) hnormT
  refine ⟨fun p hp ↦ ?_, fun i hi ↦ ?_⟩
  · have hpT : (p.2, p.1) ∈ activeSet Aᵀ Vt Ut := mem_activeSet_transpose_iff.mpr hp
    have hpT1 : (p.2, p.1) ∈ activeSet Aᵀ (phi Aᵀ U) (psi Aᵀ (phi Aᵀ U)) := by
      rw [hUt_eq, hVt_eq]
      exact hpT
    have hpT' : (p.2, p.1) ∈ activeSet Aᵀ Vt U := by
      rw [← hVt_eq]
      exact hsubT hpT1
    exact mem_activeSet_transpose_iff.mp hpT'
  · obtain ⟨j, hj⟩ := mem_activeRows_iff.mp hi
    have hiT : i ∈ activeCols Aᵀ (phi Aᵀ U) (psi Aᵀ (phi Aᵀ U)) := by
      rw [mem_activeCols_iff]
      refine ⟨j, ?_⟩
      rw [hUt_eq, hVt_eq]
      exact mem_activeSet_transpose_iff.mpr hj
    have h12 :
        i ∈ activeCols Aᵀ (phi Aᵀ U) (psi Aᵀ (phi Aᵀ U)) ↔
          i ∈ activeCols Aᵀ (phi Aᵀ U) U ∧ U i = psi Aᵀ (phi Aᵀ U) i :=
      (alt_basic2_tfae hrT (by rwa [hVt_eq]) hnormT i).out 1 2
    have heq := (h12.mp hiT).2
    rw [hUt_eq] at heq
    exact heq

/-- `lemma:alt_basic3` (`appendix_theorems.tex:202-254`): if `r < A.rank`, `V`, `U = φ(A, V)` are
Chebyshev, `Ṽ = ψ(A, U)`, `‖A - U Vᵀ‖ = ‖A - U Ṽᵀ‖`, and `activeSet A U V = activeSet A U Ṽ`,
then `(A, U, V)` possesses a `2`-way alternance of rank `r` (witnessed by `𝒜 = activeSet A U V`). -/
theorem alt_basic3 {m n r : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} (hr : r < A.rank)
    {V : Matrix (Fin n) (Fin r) ℝ} (hV : V.IsChebyshev) (hU : (phi A V).IsChebyshev)
    (hnorm : ‖A - phi A V * Vᵀ‖ = ‖A - phi A V * (psi A (phi A V))ᵀ‖)
    (hS : activeSet A (phi A V) V = activeSet A (phi A V) (psi A (phi A V))) :
    HasTwoWayAlternance A (phi A V) V := by
  set U := phi A V
  set Vt := psi A U
  have hm : 0 < m := by
    have hle := Matrix.rank_le_height A
    omega
  have hn : 0 < n := by
    have hle := Matrix.rank_le_width A
    omega
  have hpos : 0 < ‖A - U * Vᵀ‖ := matrixNorm_sub_mul_transpose_pos_of_rank_lt hr U V
  rw [hasTwoWayAlternance_def]
  refine ⟨activeSet A U V, activeSet_nonempty hm hn A U V, Finset.Subset.refl _, fun p hp ↦ ?_⟩
  rcases p with ⟨i, j⟩
  have hne_ij : (A - U * Vᵀ) i j ≠ 0 := by
    intro h0
    have habs := mem_activeSet_iff.mp hp
    rw [h0, abs_zero] at habs
    linarith
  refine ⟨?_, ?_⟩
  · have hj_act : j ∈ activeCols A U Vt := by
      rw [mem_activeCols_iff]
      exact ⟨i, hS ▸ hp⟩
    have h13 :
        j ∈ activeCols A U Vt ↔
          ∃ I : Fin (r + 1) → Fin m,
            StrictMono I ∧
            (∀ k : Fin (r + 1), (I k, j) ∈ activeSet A U V) ∧
            AlternatingSigns fun k : Fin (r + 1) ↦
              (A - U * Vᵀ) (I k) j * (U.submatrix I id).omitRowDet k :=
      (alt_basic2_tfae hr hU hnorm j).out 1 3
    obtain ⟨I, hI_mono, hI_act, hI_alt⟩ := h13.mp hj_act
    by_cases hiI : i ∈ Set.range I
    · exact ⟨I, hI_mono, hiI, hI_act, hI_alt⟩
    · obtain ⟨I', hI'_mono, hiI', hI'_sub, hI'_alt⟩ :=
        exists_strictMono_replace_alternatingSigns
          (w := fun i' ↦ (A - U * Vᵀ) i' j) hU hI_mono hiI hne_ij hI_alt
      refine ⟨I', hI'_mono, hiI', fun k ↦ ?_, hI'_alt⟩
      have hmem : I' k ∈ insert i (Set.range I) := hI'_sub ⟨k, rfl⟩
      rcases Set.mem_insert_iff.mp hmem with heq | ⟨t, ht⟩
      · rw [heq]; exact hp
      · rw [← ht]; exact hI_act t
  · have hi_act : i ∈ activeRows A U V := mem_activeRows_iff.mpr ⟨j, hp⟩
    obtain ⟨J, hJ_mono, hJ_act, hJ_alt⟩ := alt_basic1 hr hV hi_act
    by_cases hjJ : j ∈ Set.range J
    · exact ⟨J, hJ_mono, hjJ, hJ_act, hJ_alt⟩
    · obtain ⟨J', hJ'_mono, hjJ', hJ'_sub, hJ'_alt⟩ :=
        exists_strictMono_replace_alternatingSigns
          (w := fun j' ↦ (A - U * Vᵀ) i j') hV hJ_mono hjJ hne_ij hJ_alt
      refine ⟨J', hJ'_mono, hjJ', fun k ↦ ?_, hJ'_alt⟩
      have hmem : J' k ∈ insert j (Set.range J) := hJ'_sub ⟨k, rfl⟩
      rcases Set.mem_insert_iff.mp hmem with heq | ⟨t, ht⟩
      · rw [heq]; exact hp
      · rw [← ht]; exact hJ_act t

/-- `lemma:alt_basic4` (`appendix_theorems.tex:257-285`): if `r < A.rank`, `U = φ(A, V)` and
`Ṽ = ψ(A, U)` are Chebyshev, `Ũ = φ(A, Ṽ)`, `‖A - Ũ Ṽᵀ‖ = ‖A - U Vᵀ‖`, and `(A, Ũ, Ṽ)`
possesses a `2`-way alternance of rank `r`, then `(A, U, V)` also possesses a `2`-way alternance
of rank `r` (witnessed by the same alternance set `𝒜`). -/
theorem alt_basic4 {m n r : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} (hr : r < A.rank)
    {V : Matrix (Fin n) (Fin r) ℝ}
    (hU : (phi A V).IsChebyshev)
    (hVt : (psi A (phi A V)).IsChebyshev)
    (hnorm : ‖A - phi A (psi A (phi A V)) * (psi A (phi A V))ᵀ‖ = ‖A - phi A V * Vᵀ‖)
    (halt : HasTwoWayAlternance A (phi A (psi A (phi A V))) (psi A (phi A V))) :
    HasTwoWayAlternance A (phi A V) V := by
  set U := phi A V
  set Vt := psi A U
  set Ut := phi A Vt
  have hle1 : ‖A - U * Vtᵀ‖ ≤ ‖A - U * Vᵀ‖ := norm_sub_mul_psi_transpose_le A U V
  have hle2 : ‖A - Ut * Vtᵀ‖ ≤ ‖A - U * Vtᵀ‖ := norm_sub_phi_mul_transpose_le A U Vt
  have hnorm1 : ‖A - U * Vᵀ‖ = ‖A - U * Vtᵀ‖ := le_antisymm (by linarith) hle1
  have hnorm2 : ‖A - U * Vtᵀ‖ = ‖A - Ut * Vtᵀ‖ := le_antisymm (by linarith) hle2
  have hS1 : activeSet A U Vt ⊆ activeSet A U V := alt_basic2_activeSet_subset hr hU hnorm1
  have ⟨hS2, hU_eq⟩ := alt_basic2_transpose_subset hr hVt hnorm2
  have hS : activeSet A Ut Vt ⊆ activeSet A U V := hS2.trans hS1
  have hV_eq : ∀ j ∈ activeCols A Ut Vt, V j = Vt j := by
    intro j hj
    obtain ⟨i, hi⟩ := mem_activeCols_iff.mp hj
    have hj1 : j ∈ activeCols A U Vt := mem_activeCols_iff.mpr ⟨i, hS2 hi⟩
    have h12 : j ∈ activeCols A U Vt ↔ j ∈ activeCols A U V ∧ V j = Vt j :=
      (alt_basic2_tfae hr hU hnorm1 j).out 1 2
    exact (h12.mp hj1).2
  rw [hasTwoWayAlternance_def] at halt ⊢
  obtain ⟨𝒜, hAne, hAsub, hprop⟩ := halt
  refine ⟨𝒜, hAne, hAsub.trans hS, fun p hp ↦ ?_⟩
  obtain ⟨⟨I, hI_mono, hpI, hI_mem, hI_alt⟩, ⟨J, hJ_mono, hpJ, hJ_mem, hJ_alt⟩⟩ := hprop p hp
  have hUI : U.submatrix I id = Ut.submatrix I id := by
    ext k c
    have hik : I k ∈ activeRows A Ut Vt := mem_activeRows_iff.mpr ⟨p.2, hAsub (hI_mem k)⟩
    exact congr_fun (hU_eq (I k) hik) c
  have hVJ : V.submatrix J id = Vt.submatrix J id := by
    ext k c
    have hjk : J k ∈ activeCols A Ut Vt := mem_activeCols_iff.mpr ⟨p.1, hAsub (hJ_mem k)⟩
    exact congr_fun (hV_eq (J k) hjk) c
  have hp2_eq : V p.2 = Vt p.2 :=
    hV_eq p.2 (mem_activeCols_iff.mpr ⟨p.1, hAsub hp⟩)
  have hp1_eq : U p.1 = Ut p.1 :=
    hU_eq p.1 (mem_activeRows_iff.mpr ⟨p.2, hAsub hp⟩)
  refine ⟨⟨I, hI_mono, hpI, hI_mem, ?_⟩, ⟨J, hJ_mono, hpJ, hJ_mem, ?_⟩⟩
  · have hfun :
        (fun k : Fin (r + 1) ↦ (A - U * Vᵀ) (I k) p.2 * (U.submatrix I id).omitRowDet k) =
          fun k : Fin (r + 1) ↦ (A - Ut * Vtᵀ) (I k) p.2 * (Ut.submatrix I id).omitRowDet k := by
      funext k
      have hik : I k ∈ activeRows A Ut Vt := mem_activeRows_iff.mpr ⟨p.2, hAsub (hI_mem k)⟩
      have hUik : U (I k) = Ut (I k) := hU_eq (I k) hik
      have hres : (A - U * Vᵀ) (I k) p.2 = (A - Ut * Vtᵀ) (I k) p.2 := by
        simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply]
        congr 1
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [congr_fun hUik c, congr_fun hp2_eq c]
      rw [hres, hUI]
    rw [hfun]
    exact hI_alt
  · have hfun :
        (fun k : Fin (r + 1) ↦ (A - U * Vᵀ) p.1 (J k) * (V.submatrix J id).omitRowDet k) =
          fun k : Fin (r + 1) ↦ (A - Ut * Vtᵀ) p.1 (J k) * (Vt.submatrix J id).omitRowDet k := by
      funext k
      have hjk : J k ∈ activeCols A Ut Vt := mem_activeCols_iff.mpr ⟨p.1, hAsub (hJ_mem k)⟩
      have hVjk : V (J k) = Vt (J k) := hV_eq (J k) hjk
      have hres : (A - U * Vᵀ) p.1 (J k) = (A - Ut * Vtᵀ) p.1 (J k) := by
        simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply]
        congr 1
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [congr_fun hp1_eq c, congr_fun hVjk c]
      rw [hres, hVJ]
    rw [hfun]
    exact hJ_alt

/-! ### Limit-point and stabilization lemmas (`lemma:existence_alternance1`,
`lemma:existence_alternance2`) -/

/-- `lemma:existence_alternance1` (`appendix_theorems.tex:289-333`, repaired with `IsAMCorrect A Ξ`;
see `ErrataWitnesses.counterexample_unrepaired_2d_alternance` for the necessity of this
hypothesis): if `IsAMCorrect A V0`, `IsAMCorrect A Ξ`, and a subsequence of normalized iterates
`‖V^{(t)}‖⁻¹ • V^{(t)}` converges to `Ξ`, then
`E(A, Ξ) = ‖A - φ(A, Ξ) Ξᵀ‖ = E(A, V0)`. -/
theorem existence_alternance1 {m n r : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {V0 Ξ : Matrix (Fin n) (Fin r) ℝ}
    (hcorr : IsAMCorrect A V0) (hcorrΞ : IsAMCorrect A Ξ)
    {l : ℕ → ℕ} (hl : StrictMono l)
    (hlim : Filter.Tendsto (fun t ↦ (‖amV A V0 (l t)‖)⁻¹ • amV A V0 (l t))
      Filter.atTop (nhds Ξ)) :
    amLimitError A Ξ = ‖A - phi A Ξ * Ξᵀ‖ ∧ ‖A - phi A Ξ * Ξᵀ‖ = amLimitError A V0 := by
  have hcorr' := (isAMCorrect_def A V0).mp hcorr
  have hcorrΞ' := (isAMCorrect_def A Ξ).mp hcorrΞ
  cases r with
  | zero =>
    have hmul_zero : ∀ (U : Matrix (Fin m) (Fin 0) ℝ) (V : Matrix (Fin n) (Fin 0) ℝ),
        U * Vᵀ = 0 := by
      intro U V
      ext i j
      simp [Matrix.mul_apply]
    have hE_eq : ∀ W : Matrix (Fin n) (Fin 0) ℝ, amLimitError A W = ‖A‖ := by
      intro W
      rw [amLimitError_def]
      have hconst : (fun t : ℕ ↦ ‖A - amU A W t * (amV A W (t + 1))ᵀ‖) = fun _ ↦ ‖A‖ := by
        funext t
        rw [hmul_zero, sub_zero]
      rw [hconst, ciInf_const]
    rw [hE_eq Ξ, hE_eq V0, hmul_zero, sub_zero]
    exact ⟨rfl, rfl⟩
  | succ r' =>
    have hnorm_pos : ∀ t : ℕ, 0 < ‖amV A V0 (l t)‖ := by
      intro t
      by_contra hle
      push Not at hle
      have hzero : amV A V0 (l t) = 0 := norm_le_zero_iff.mp hle
      have hcheb := (hcorr' (l t)).1
      obtain ⟨⟨e⟩, hdet⟩ := Matrix.isChebyshev_iff.mp hcheb
      have hdet0 : ((amV A V0 (l t)).submatrix e id).det = 0 := by
        rw [hzero]
        have hsub0 : ((0 : Matrix (Fin n) (Fin (r' + 1)) ℝ).submatrix e id) = 0 := rfl
        rw [hsub0, Matrix.det_zero]
      exact hdet e hdet0
    have hE_eq : ∀ t : ℕ, amLimitError A ((‖amV A V0 (l t)‖)⁻¹ • amV A V0 (l t)) =
        amLimitError A V0 := by
      intro t
      have hcorr_lt : IsAMCorrect A (amV A V0 (l t)) := by
        rw [isAMCorrect_def]
        intro s
        rw [amV_add, amU_add]
        exact hcorr' (s + l t)
      rw [amLimitError_smul hcorr_lt (inv_ne_zero (hnorm_pos t).ne'), amLimitError_amV]
    have hE_ge : amLimitError A V0 ≤ amLimitError A Ξ := by
      by_contra hlt
      push Not at hlt
      have husc := upperSemicontinuousAt_amLimitError hcorrΞ (amLimitError A V0) hlt
      have hev : ∀ᶠ t in Filter.atTop,
          amLimitError A ((‖amV A V0 (l t)‖)⁻¹ • amV A V0 (l t)) < amLimitError A V0 :=
        hlim.eventually husc
      obtain ⟨t, ht⟩ := hev.exists
      rw [hE_eq t] at ht
      exact lt_irrefl _ ht
    have hE_le : amLimitError A Ξ ≤ ‖A - phi A Ξ * Ξᵀ‖ := amLimitError_le_init A Ξ
    have hΞcheb : Ξ.IsChebyshev := by
      simpa only [amV_zero] using (hcorrΞ' 0).1
    have hcont_init : ContinuousAt (fun W ↦ ‖A - phi A W * Wᵀ‖) Ξ := by
      have hphi := continuousAt_phi A hΞcheb
      exact (continuousAt_const.sub (continuousAt_matrix_mul_transpose hphi continuousAt_id)).norm
    have hlim1 : Filter.Tendsto
        (fun t ↦ ‖A - phi A ((‖amV A V0 (l t)‖)⁻¹ • amV A V0 (l t)) *
          ((‖amV A V0 (l t)‖)⁻¹ • amV A V0 (l t))ᵀ‖)
        Filter.atTop (nhds ‖A - phi A Ξ * Ξᵀ‖) :=
      hcont_init.tendsto.comp hlim
    have hfun_eq :
        (fun t ↦ ‖A - phi A ((‖amV A V0 (l t)‖)⁻¹ • amV A V0 (l t)) *
          ((‖amV A V0 (l t)‖)⁻¹ • amV A V0 (l t))ᵀ‖) =
        fun t ↦ ‖A - amU A V0 (l t) * (amV A V0 (l t))ᵀ‖ := by
      funext t
      set Vlt := amV A V0 (l t)
      set α : ℝ := (‖Vlt‖)⁻¹
      have hα : α ≠ 0 := inv_ne_zero (hnorm_pos t).ne'
      have hmul_eq : phi A (α • Vlt) * (α • Vlt)ᵀ = amU A V0 (l t) * Vltᵀ := by
        rw [phi_smul A (hcorr' (l t)).1 hα, Matrix.transpose_smul, Matrix.smul_mul,
          Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hα, one_smul, amU_eq]
      rw [hmul_eq]
    rw [hfun_eq] at hlim1
    have hlim2 : Filter.Tendsto (fun t ↦ ‖A - amU A V0 (l t) * (amV A V0 (l t))ᵀ‖)
        Filter.atTop (nhds (amLimitError A V0)) :=
      (tendsto_am_error_half A V0).comp hl.tendsto_atTop
    have hphi_eq : ‖A - phi A Ξ * Ξᵀ‖ = amLimitError A V0 := tendsto_nhds_unique hlim1 hlim2
    exact ⟨le_antisymm hE_le (by linarith), hphi_eq⟩

/-- `lemma:existence_alternance2` (`appendix_theorems.tex:336-352`): if `r < A.rank`,
`IsAMCorrect A V`, and `‖A - φ(A, V) Vᵀ‖ = E(A, V)`, then `(A, φ(A, V), V)` possesses a
`2`-way alternance of rank `r`. -/
theorem existence_alternance2 {m n r : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} (hr : r < A.rank)
    {V : Matrix (Fin n) (Fin r) ℝ} (hcorr : IsAMCorrect A V)
    (heq : ‖A - phi A V * Vᵀ‖ = amLimitError A V) :
    HasTwoWayAlternance A (phi A V) V := by
  have hcorr' := (isAMCorrect_def A V).mp hcorr
  have hnorm_half : ∀ t : ℕ, ‖A - amU A V t * (amV A V t)ᵀ‖ = amLimitError A V := by
    intro t
    induction t with
    | zero => simpa using heq
    | succ t ih =>
      have h1 := (am_error_antitone A V t).1
      have h2 := (am_error_antitone A V t).2
      have h3 := (am_error_antitone A V (t + 1)).2
      have hle := amLimitError_le_step A V (t + 1)
      linarith
  have hnorm_full : ∀ t : ℕ, ‖A - amU A V t * (amV A V (t + 1))ᵀ‖ = amLimitError A V := by
    intro t
    have hle := amLimitError_le_step A V t
    have h2 := (am_error_antitone A V t).2
    linarith [hnorm_half t]
  have hS_sub_half : ∀ t : ℕ,
      activeSet A (amU A V t) (amV A V (t + 1)) ⊆ activeSet A (amU A V t) (amV A V t) := by
    intro t
    have hUcheb : (phi A (amV A V t)).IsChebyshev := by
      rw [← amU_eq]
      exact (hcorr' t).2
    rw [amU_eq, amV_succ, amU_eq]
    refine alt_basic2_activeSet_subset hr hUcheb ?_
    rw [← amU_eq, ← amV_succ, hnorm_half t, hnorm_full t]
  have hS_sub_next : ∀ t : ℕ,
      activeSet A (amU A V (t + 1)) (amV A V (t + 1)) ⊆
        activeSet A (amU A V t) (amV A V (t + 1)) := by
    intro t
    have hU1 : amU A V (t + 1) = phi A (psi A (amU A V t)) := by
      rw [amU_eq, amV_succ]
    have hV1 : amV A V (t + 1) = psi A (amU A V t) := amV_succ A V t
    rw [hU1, hV1]
    refine (alt_basic2_transpose_subset hr (by rw [← hV1]; exact (hcorr' (t + 1)).1) ?_).1
    rw [← hU1, ← hV1, hnorm_full t, hnorm_half (t + 1)]
  have hexists_eq : ∃ t : ℕ,
      activeSet A (amU A V t) (amV A V t) = activeSet A (amU A V t) (amV A V (t + 1)) := by
    by_contra hall
    push Not at hall
    have hstrict : ∀ t : ℕ,
        (activeSet A (amU A V (t + 1)) (amV A V (t + 1))).card <
          (activeSet A (amU A V t) (amV A V t)).card := by
      intro t
      have hssub : activeSet A (amU A V t) (amV A V (t + 1)) ⊂
          activeSet A (amU A V t) (amV A V t) :=
        Finset.ssubset_iff_subset_ne.mpr ⟨hS_sub_half t, (hall t).symm⟩
      exact (Finset.card_le_card (hS_sub_next t)).trans_lt (Finset.card_lt_card hssub)
    have hdesc : ∀ t : ℕ,
        (activeSet A (amU A V t) (amV A V t)).card + t ≤
          (activeSet A (amU A V 0) (amV A V 0)).card := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        have hlt := hstrict t
        omega
    have hcontra := hdesc ((activeSet A (amU A V 0) (amV A V 0)).card + 1)
    omega
  obtain ⟨t₀, ht₀⟩ := hexists_eq
  have halt_t₀ : HasTwoWayAlternance A (amU A V t₀) (amV A V t₀) := by
    have hUcheb : (phi A (amV A V t₀)).IsChebyshev := by
      rw [← amU_eq]
      exact (hcorr' t₀).2
    rw [amU_eq]
    refine alt_basic3 hr (hcorr' t₀).1 hUcheb ?_ ?_
    · rw [← amU_eq, ← amV_succ, hnorm_half t₀, hnorm_full t₀]
    · rw [← amU_eq, ← amV_succ]
      exact ht₀
  have hback : ∀ k : ℕ, k ≤ t₀ →
      HasTwoWayAlternance A (amU A V (t₀ - k)) (amV A V (t₀ - k)) := by
    intro k
    induction k with
    | zero =>
      intro _
      simpa using halt_t₀
    | succ k ih =>
      intro hk
      have hprev := ih (Nat.le_of_succ_le hk)
      set s : ℕ := t₀ - (k + 1)
      have hs : t₀ - k = s + 1 := by omega
      rw [hs] at hprev
      have hU_succ : amU A V (s + 1) = phi A (psi A (phi A (amV A V s))) := by
        rw [amU_eq, amV_succ, amU_eq]
      have hV_succ : amV A V (s + 1) = psi A (phi A (amV A V s)) := by
        rw [amV_succ, amU_eq]
      have hUcheb : (phi A (amV A V s)).IsChebyshev := by
        rw [← amU_eq]
        exact (hcorr' s).2
      rw [amU_eq]
      refine alt_basic4 hr hUcheb (by rw [← hV_succ]; exact (hcorr' (s + 1)).1) ?_ ?_
      · rw [← hU_succ, ← hV_succ, ← amU_eq, hnorm_half (s + 1), hnorm_half s]
      · rw [← hU_succ, ← hV_succ]
        exact hprev
  have h0 := hback t₀ le_rfl
  simpa using h0

end Papers.arxiv_2410_05247
