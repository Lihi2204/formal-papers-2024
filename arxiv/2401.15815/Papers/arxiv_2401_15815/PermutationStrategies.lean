module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao-Wen Chang, Yingzi XU, "Success
   probability of the $L_0$-regularized box-constrained Babai point and column permutation
   strategies", arXiv:2401.15815 (v1), https://arxiv.org/abs/2401.15815. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.LovaszPermReduction
public import Papers.arxiv_2401_15815.OptimalityAndMonotonicity

/-!
# Permuted QR Babai Detector and Column Permutation Strategies (LSP, V-BLAST, GSP, MSP)

This module formalizes the column-permuted QR linear model and $L_0$-regularized Babai detector
from Section 2.2, together with the three success-probability-based column permutation strategies
(LSP, GSP, and MSP) and the equivalence between LSP and V-BLAST from Section 6 of Chang and Xu
(`arXiv:2401.15815v1`).

## Main declarations

* `permutedBabaiRB`, `permutedBabaiRB_def`, `permutedBabaiRB_successProb_eq`: column-permuted
  $L_0$-regularized Babai detector `x^{RB} = P z^{RB}` and its exact closed-form success
  probability `P^{RB}(R(\sigma))`.
* `swapWithCol`, `extendPermLast`, `permFromStepCol`: column transposition, leading principal
  permutation extension, and recursive backward column-permutation builder.
* `lspStepCol`, `vblastMaxDiagCol`, `vblastStepCol`, `lspStepCol_eq_vblastMaxDiagCol`,
  `vblastMaxDiagCol_eq_vblastStepCol`, `lspStepCol_eq_vblastStepCol`, `vblastPerm`, `lspPerm`,
  `lspPerm_eq_vblastPerm`: stagewise and full equivalence between the local success probability
  strategy (LSP) and the V-BLAST strategy (Algorithm 2).
* `gspStepCol`, `gspPerm`, `successProbRB_gspStepCol_ge`, `successProbRB_gspPerm_ge`,
  `permutedBabaiRB_gspPerm_successProb_ge`: global success probability strategy (GSP, Algorithm 3)
  and guarantee that `P^{RB}` does not decrease.
* `mspStepCol`, `mspPerm`, `successProbRB_mspStepCol_ge`, `successProbRB_mspPerm_ge`,
  `permutedBabaiRB_mspPerm_successProb_ge`: mixed success probability strategy (MSP, Algorithm 4)
  and guarantee that `P^{RB}` does not decrease.

## Source correspondence

- `main.tex` (`arXiv:2401.15815v1`):
  - Section 2.2 (`\eqref{eq:pqr}`–`\eqref{eq:l0rbils-p}`): `permutedBabaiRB`,
    `permutedBabaiRB_def`, `permutedBabaiRB_successProb_eq`.
  - Section 2.2 & Section 6.1 (`\eqref{eq:col}`, `\eqref{eq:lspn}`,
    Algorithm 2 `\label{alg:vblast}`): `swapWithCol`, `lspStepCol`, `vblastMaxDiagCol`,
    `vblastStepCol`, `lspStepCol_eq_vblastMaxDiagCol`, `vblastMaxDiagCol_eq_vblastStepCol`,
    `lspStepCol_eq_vblastStepCol`, `vblastPerm`, `lspPerm`, `lspPerm_eq_vblastPerm`.
  - Section 6.2 (`\eqref{eq:gspn}`, Algorithm 3 `\label{alg:gsp}`): `gspStepCol`, `gspPerm`,
    `successProbRB_gspStepCol_ge`, `successProbRB_gspPerm_ge`,
    `permutedBabaiRB_gspPerm_successProb_ge`.
  - Section 6.3 (Algorithm 4 `\label{alg:msp}`): `mspStepCol`, `mspPerm`,
    `successProbRB_mspStepCol_ge`, `successProbRB_mspPerm_ge`,
    `permutedBabaiRB_mspPerm_successProb_ge`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal Matrix

namespace Papers.arxiv_2401_15815

/-! ### 1. Permuted QR model and success probability (`\eqref{eq:pqr}`–`\eqref{eq:l0rbils-p}`) -/

/-- Column-permuted $L_0$-regularized box-constrained Babai detector `x^{RB} = P z^{RB}`
associated with `R * P_perm = Qhat * Rhat`. -/
noncomputable def permutedBabaiRB {n : ℕ} (M : ℕ) (R : Matrix (Fin n) (Fin n) ℝ)
    (perm : Equiv.Perm (Fin n)) (yTilde : EuclideanSpace ℝ (Fin n)) (lam : ℝ) : Fin n → ℤ :=
  let Qhat := Matrix.qrPermOrth R perm
  let Rhat := Matrix.qrPermFactor R perm
  let yhat : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Qhatᵀ *ᵥ yTilde.ofLp)
  let zRB := babaiRB M Rhat yhat lam
  fun i ↦ zRB (perm⁻¹ i)

/-- Definitional expansion of `permutedBabaiRB`. -/
theorem permutedBabaiRB_def {n : ℕ} (M : ℕ) (R : Matrix (Fin n) (Fin n) ℝ)
    (perm : Equiv.Perm (Fin n)) (yTilde : EuclideanSpace ℝ (Fin n)) (lam : ℝ) :
    permutedBabaiRB M R perm yTilde lam = fun i ↦
      babaiRB M (Matrix.qrPermFactor R perm)
        (WithLp.toLp 2 ((Matrix.qrPermOrth R perm)ᵀ *ᵥ yTilde.ofLp)) lam (perm⁻¹ i) := by rfl

private lemma transpose_qrPermOrth_mul_babaiObs {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    (perm : Equiv.Perm (Fin n)) (ω : (Fin n → ℤ) × EuclideanSpace ℝ (Fin n)) :
    WithLp.toLp 2 ((Matrix.qrPermOrth R perm)ᵀ *ᵥ (babaiObs R ω).ofLp) =
      babaiObs (Matrix.qrPermFactor R perm)
        (fun i ↦ ω.1 (perm i), WithLp.toLp 2 ((Matrix.qrPermOrth R perm)ᵀ *ᵥ ω.2.ofLp)) := by
  let Qhat := Matrix.qrPermOrth R perm
  let Rhat := Matrix.qrPermFactor R perm
  have hQ : Qhat ∈ Matrix.unitaryGroup (Fin n) ℝ := Matrix.qrPermOrth_mem_unitaryGroup R perm
  have hQ_orth : Qhatᵀ * Qhat = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.mp hQ
    simpa [Matrix.star_eq_conjTranspose] using h
  have hx_perm : (fun i ↦ (ω.1 i : ℝ)) =
      Matrix.permMatrixHom perm *ᵥ (fun j ↦ (ω.1 (perm j) : ℝ)) := by
    rw [Matrix.permMatrixHom_mulVec]
    funext i; simp
  rw [babaiObs_def, babaiObs_def]
  ext i
  change (Qhatᵀ *ᵥ (R *ᵥ (fun j ↦ (ω.1 j : ℝ)) + ω.2.ofLp)) i =
    (Rhat *ᵥ (fun j ↦ (ω.1 (perm j) : ℝ)) + Qhatᵀ *ᵥ ω.2.ofLp) i
  rw [Matrix.mulVec_add, hx_perm, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_assoc Qhatᵀ, Matrix.mul_permMatrixHom_eq_qrPermOrth_mul R perm,
    ← Matrix.mul_assoc, hQ_orth, Matrix.one_mul]

private lemma map_perm_measure_pi {n : ℕ} {α : Type*} [MeasurableSpace α]
    (μ₀ : Measure α) [IsProbabilityMeasure μ₀] (perm : Equiv.Perm (Fin n)) :
    (Measure.pi fun _ : Fin n ↦ μ₀).map (fun x i ↦ x (perm i)) =
      Measure.pi fun _ : Fin n ↦ μ₀ := by
  have hmeas : Measurable (fun (x : Fin n → α) i ↦ x (perm i)) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply (perm i)
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have hpre : (fun (x : Fin n → α) i ↦ x (perm i)) ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun i ↦ s (perm⁻¹ i)) := by
    ext x; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left]
    exact ⟨fun h i ↦ by simpa using h (perm⁻¹ i), fun h i ↦ by simpa using h (perm i)⟩
  rw [hpre, Measure.pi_pi]
  exact Equiv.prod_comp perm⁻¹ (fun i ↦ μ₀ (s i))

private lemma map_orth_babaiNoiseLaw {n : ℕ} (σ : ℝ) {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.unitaryGroup (Fin n) ℝ) :
    (babaiNoiseLaw n σ).map (fun v : EuclideanSpace ℝ (Fin n) ↦ WithLp.toLp 2 (Qᵀ *ᵥ v.ofLp)) =
      babaiNoiseLaw n σ := by
  rw [babaiNoiseLaw_def]
  have hS : (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (sq_nonneg σ)
  have hlin : (fun v : EuclideanSpace ℝ (Fin n) ↦ WithLp.toLp 2 (Qᵀ *ᵥ v.ofLp)) =
      fun v ↦ Qᵀ.toEuclideanLin v + 0 := by
    ext v i; simp [Matrix.toEuclideanLin]
  rw [hlin, TauCeti.Probability.map_affine_multivariateGaussian 0 hS Qᵀ 0]
  have hQ_orth : Qᵀ * Q = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.mp hQ
    simpa [Matrix.star_eq_conjTranspose] using h
  simp [hQ_orth]

private lemma measurable_roundConstellation_aux (M : ℕ) : Measurable (roundConstellation M) := by
  have hceil : Measurable (fun x : ℝ ↦ ⌈x / 2⌉) :=
    (Monotone.measurable fun _ _ h ↦ Int.ceil_le_ceil h).comp (measurable_id.div_const 2)
  have hpos : Measurable (fun x : ℝ ↦
      if M = 0 then (0 : ℤ) else if x ≤ 1 / 2 then 0 else 2 * (min M ⌈x / 2⌉.toNat : ℤ) - 1) :=
    Measurable.ite (by by_cases hM0 : M = 0 <;> simp [hM0]) measurable_const
      (Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const
        ((measurable_from_top (f := fun z : ℤ ↦ 2 * (min M z.toNat : ℤ) - 1)).comp hceil))
  rw [funext fun x ↦ roundConstellation_def M x]
  exact Measurable.ite (measurableSet_le measurable_const measurable_id) hpos
    (measurable_from_top.comp (hpos.comp measurable_neg))

private lemma measurable_babaiRB_aux {n : ℕ} (M : ℕ) (R : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ)
    (k : Fin n) :
    Measurable (fun yTilde : EuclideanSpace ℝ (Fin n) ↦ babaiRB M R yTilde lam k) := by
  have hcast : Measurable (Int.cast : ℤ → ℝ) := measurable_from_top
  have hround := measurable_roundConstellation_aux M
  have haux : ∀ d : ℕ, ∀ i : Fin n, n - 1 - i.val = d →
      Measurable (fun yTilde : EuclideanSpace ℝ (Fin n) ↦ babaiRB M R yTilde lam i) := by
    intro d; induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro i hi
      have hind : ∀ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j),
          Measurable (fun yTilde : EuclideanSpace ℝ (Fin n) ↦
            R i j * (babaiRB M R yTilde lam j : ℝ)) := by
        intro j hj; have hlt := (Finset.mem_filter.mp hj).2; have := j.isLt
        exact measurable_const.mul (hcast.comp (ih (n - 1 - j.val) (by omega) j rfl))
      have hck : Measurable (fun yTilde : EuclideanSpace ℝ (Fin n) ↦ babaiCk M R yTilde lam i) := by
        simp only [babaiCk_def]
        exact (((measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 (Fin n → ℝ))).sub
          (Finset.measurable_sum _ hind)).div_const (R i i)
      have hrx : Measurable (fun yTilde : EuclideanSpace ℝ (Fin n) ↦
          (roundConstellation M (babaiCk M R yTilde lam i) : ℝ)) :=
        hcast.comp (hround.comp hck)
      rw [funext fun yTilde ↦ babaiRB_apply M R yTilde lam i]
      simp only [babaiGk_def]
      exact Measurable.ite (measurableSet_le measurable_const
        (((measurable_const.mul (hrx.pow_const 2)).sub ((measurable_const.mul hrx).mul hck)).add
          measurable_const)) measurable_const (hround.comp hck)
  exact haux (n - 1 - k.val) k rfl

private lemma measurable_babaiObs_aux {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) :
    Measurable (babaiObs R) := by
  have hcast : Measurable (Int.cast : ℤ → ℝ) := measurable_from_top
  rw [funext fun ω ↦ babaiObs_def R ω]
  refine ((WithLp.measurable_toLp 2 (Fin n → ℝ)).comp (Measurable.of_eval fun i ↦ ?_)).add
    (measurable_snd : Measurable fun ω : (Fin n → ℤ) × EuclideanSpace ℝ (Fin n) ↦ ω.2)
  change Measurable (fun ω : (Fin n → ℤ) × EuclideanSpace ℝ (Fin n) ↦
    ∑ j : Fin n, R i j * (ω.1 j : ℝ))
  exact Finset.measurable_sum _ fun j _ ↦ measurable_const.mul
    (hcast.comp ((measurable_pi_apply j).comp measurable_fst))

/-- Exact closed-form success probability `\Pr(x^{RB}(\sigma) = x^*) = P^{RB}(R(\sigma))` of
the column-permuted $L_0$-regularized Babai detector (`\eqref{eq:pqr}`–`\eqref{eq:l0rbils-p}`). -/
theorem permutedBabaiRB_successProb_eq {n M : ℕ} {p lam σ : ℝ} (hM : 1 ≤ M) (hp0 : 0 < p)
    (hpM : p ≤ 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) (hσ : 0 < σ) (hlam : 0 ≤ lam)
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.IsUpperTriangularPosDiag)
    (perm : Equiv.Perm (Fin n)) :
    (babaiJointLaw n M p hM hp0 hpM σ).real
        {ω | permutedBabaiRB M R perm (babaiObs R ω) lam = ω.1} =
      successProbRB M p lam σ (Matrix.qrPermFactor R perm) := by
  let Qhat := Matrix.qrPermOrth R perm
  let Rhat := Matrix.qrPermFactor R perm
  let T₁ : (Fin n → ℤ) → (Fin n → ℤ) := fun x i ↦ x (perm i)
  let T₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun v ↦ WithLp.toLp 2 (Qhatᵀ *ᵥ v.ofLp)
  have hT₁_meas : Measurable T₁ := Measurable.of_eval fun i ↦ measurable_pi_apply (perm i)
  have hT₂_meas : Measurable T₂ := by
    refine (WithLp.measurable_toLp 2 (Fin n → ℝ)).comp (Measurable.of_eval fun i ↦ ?_)
    change Measurable (fun v : EuclideanSpace ℝ (Fin n) ↦ ∑ j : Fin n, Qhatᵀ i j * v.ofLp j)
    exact Finset.measurable_sum _ fun j _ ↦ measurable_const.mul
      ((measurable_pi_apply j).comp (WithLp.measurable_ofLp 2 (Fin n → ℝ)))
  have hnoise_prob : IsProbabilityMeasure (babaiNoiseLaw n σ) := by
    rw [babaiNoiseLaw_def]; infer_instance
  have hT_mp : (babaiJointLaw n M p hM hp0 hpM σ).map (Prod.map T₁ T₂) =
      babaiJointLaw n M p hM hp0 hpM σ := by
    rw [babaiJointLaw_def,
      ← Measure.map_prod_map (babaiSignalLaw n M p hM hp0 hpM) (babaiNoiseLaw n σ)
        hT₁_meas hT₂_meas,
      babaiSignalLaw_def, map_perm_measure_pi _ perm,
      map_orth_babaiNoiseLaw σ (Matrix.qrPermOrth_mem_unitaryGroup R perm)]
  let E : Set ((Fin n → ℤ) × EuclideanSpace ℝ (Fin n)) :=
    {ω | babaiRB M Rhat (babaiObs Rhat ω) lam = ω.1}
  have hE_meas : MeasurableSet E :=
    measurableSet_eq_fun
      (Measurable.of_eval fun k ↦ (measurable_babaiRB_aux M Rhat lam k).comp
        (measurable_babaiObs_aux Rhat))
      measurable_fst
  have hpre : Prod.map T₁ T₂ ⁻¹' E =
      {ω | permutedBabaiRB M R perm (babaiObs R ω) lam = ω.1} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, E, permutedBabaiRB_def, Prod.map_def]
    dsimp only [T₁, T₂]
    rw [← transpose_qrPermOrth_mul_babaiObs R perm ω, funext_iff, funext_iff]
    exact ⟨fun h i ↦ by simpa using h (perm⁻¹ i), fun h j ↦ by simpa using h (perm j)⟩
  have hRhat := Matrix.qrPermFactor_isUpperTriangularPosDiag hR perm
  rw [← hpre, ← map_measureReal_apply (hT₁_meas.prodMap hT₂_meas) hE_meas, hT_mp]
  exact babaiRB_successProb_eq hM hp0 hpM hσ hlam hRhat.isUpperTriangular hRhat.diag_pos

/-! ### 2. Stagewise argmax selection and recursive permutation builders -/

private noncomputable def argmaxIic {n : ℕ} (f : Fin n → ℝ) (k : Fin n) : Fin n :=
  ((Finset.Iic k).sort (· ≤ ·)).foldl (fun best j ↦ if f best < f j then j else best) k

private lemma argmaxIic_mem {n : ℕ} (f : Fin n → ℝ) (k : Fin n) :
    argmaxIic f k ∈ Finset.Iic k := by
  have hfold : ∀ (l : List (Fin n)) (acc : Fin n),
      acc ∈ Finset.Iic k → (∀ x ∈ l, x ∈ Finset.Iic k) →
      l.foldl (fun best j ↦ if f best < f j then j else best) acc ∈ Finset.Iic k := by
    intro l; induction l with
    | nil => intro acc hacc _; exact hacc
    | cons x xs ih =>
      intro acc hacc hxs; simp only [List.foldl_cons]
      apply ih
      · split_ifs
        · exact hxs x (List.mem_cons_self ..)
        · exact hacc
      · intro y hy; exact hxs y (List.mem_cons_of_mem _ hy)
  exact hfold _ k (Finset.mem_Iic.mpr le_rfl) (fun x hx ↦ (Finset.mem_sort (· ≤ ·)).mp hx)

private lemma le_argmaxIic {n : ℕ} (f : Fin n → ℝ) (k : Fin n) {j : Fin n}
    (hj : j ∈ Finset.Iic k) : f j ≤ f (argmaxIic f k) := by
  have hfold : ∀ (l : List (Fin n)) (acc : Fin n),
      ∀ x ∈ acc :: l, f x ≤ f (l.foldl (fun best y ↦ if f best < f y then y else best) acc) := by
    intro l; induction l with
    | nil =>
      intro acc x hx; simp only [List.mem_singleton] at hx; subst hx; simp
    | cons y ys ih =>
      intro acc x hx; simp only [List.foldl_cons]
      set acc' := if f acc < f y then y else acc
      have hacc : f acc ≤ f acc' := by dsimp only [acc']; split_ifs <;> linarith
      have hy : f y ≤ f acc' := by dsimp only [acc']; split_ifs <;> linarith
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hacc.trans (ih acc' acc' (List.mem_cons_self ..))
      · rcases List.mem_cons.mp hx' with rfl | hx''
        · exact hy.trans (ih acc' acc' (List.mem_cons_self ..))
        · exact ih acc' x (List.mem_cons_of_mem _ hx'')
  exact hfold _ k j (List.mem_cons_of_mem _ ((Finset.mem_sort (· ≤ ·)).mpr hj))

private lemma argmaxIic_congr_lt {n : ℕ} {f g : Fin n → ℝ} (k : Fin n)
    (hiff : ∀ a ∈ Finset.Iic k, ∀ b ∈ Finset.Iic k, f a < f b ↔ g a < g b) :
    argmaxIic f k = argmaxIic g k := by
  have hfold : ∀ (l : List (Fin n)) (acc : Fin n),
      acc ∈ Finset.Iic k → (∀ x ∈ l, x ∈ Finset.Iic k) →
      l.foldl (fun best j ↦ if f best < f j then j else best) acc =
        l.foldl (fun best j ↦ if g best < g j then j else best) acc := by
    intro l; induction l with
    | nil => intro acc _ _; rfl
    | cons x xs ih =>
      intro acc hacc hxs; simp only [List.foldl_cons]
      have hx : x ∈ Finset.Iic k := hxs x (List.mem_cons_self ..)
      have hcond : (if f acc < f x then x else acc) = (if g acc < g x then x else acc) := by
        by_cases h : f acc < f x
        · have hg := (hiff acc hacc x hx).mp h
          simp only [h, hg, ↓reduceIte]
        · have hg : ¬ g acc < g x := fun hg ↦ h ((hiff acc hacc x hx).mpr hg)
          simp only [h, hg, ↓reduceIte]
      rw [hcond]
      apply ih
      · split_ifs <;> assumption
      · intro y hy; exact hxs y (List.mem_cons_of_mem _ hy)
  exact hfold _ k (Finset.mem_Iic.mpr le_rfl) (fun x hx ↦ (Finset.mem_sort (· ≤ ·)).mp hx)

/-- Candidate column transposition exchanging columns `j` and `k`. -/
def swapWithCol {n : ℕ} (j k : Fin n) : Equiv.Perm (Fin n) :=
  Equiv.swap j k

/-- Definitional expansion of `swapWithCol`. -/
theorem swapWithCol_def {n : ℕ} (j k : Fin n) :
    swapWithCol j k = Equiv.swap j k := by rfl

/-- Extend a permutation on `Fin m` to `Fin (m + 1)` by fixing `Fin.last m`. -/
def extendPermLast {m : ℕ} (τ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m + 1)) where
  toFun := Fin.lastCases (Fin.last m) (fun i ↦ (τ i).castSucc)
  invFun := Fin.lastCases (Fin.last m) (fun i ↦ (τ⁻¹ i).castSucc)
  left_inv x := Fin.lastCases (by simp) (fun i ↦ by simp) x
  right_inv x := Fin.lastCases (by simp) (fun i ↦ by simp) x

/-- `extendPermLast τ` fixes `Fin.last m`. -/
@[simp]
theorem extendPermLast_last {m : ℕ} (τ : Equiv.Perm (Fin m)) :
    extendPermLast τ (Fin.last m) = Fin.last m := by simp [extendPermLast]

/-- On `i.castSucc`, `extendPermLast τ` acts by `(τ i).castSucc`. -/
@[simp]
theorem extendPermLast_castSucc {m : ℕ} (τ : Equiv.Perm (Fin m)) (i : Fin m) :
    extendPermLast τ i.castSucc = (τ i).castSucc := by simp [extendPermLast]

private lemma extendPermLast_fixes_ge {m : ℕ} (τ : Equiv.Perm (Fin m))
    (i : Fin (m + 1)) (hi : m ≤ i.val) : extendPermLast τ i = i := by
  have hlast : i = Fin.last m := Fin.ext (by simp only [Fin.val_last]; omega)
  subst hlast; exact extendPermLast_last τ

private lemma restrictPerm_extendPermLast {m : ℕ} (τ : Equiv.Perm (Fin m)) :
    Matrix.restrictPerm (Nat.le_succ m) (extendPermLast τ) (extendPermLast_fixes_ge τ) = τ := by
  refine Equiv.ext fun i ↦ Fin.castLE_injective (Nat.le_succ m) ?_
  rw [Matrix.castLE_restrictPerm]
  exact extendPermLast_castSucc τ i

/-- Recursively construct a full column permutation on `Fin n` from a stage-`k` column selector
`stepCol`, selecting the last column via `stepCol R (Fin.last m)` and recursing on the leading
`m × m` principal submatrix. -/
noncomputable def permFromStepCol
    (stepCol : ∀ {m : ℕ}, Matrix (Fin m) (Fin m) ℝ → Fin m → Fin m) :
    ∀ {n : ℕ}, Matrix (Fin n) (Fin n) ℝ → Equiv.Perm (Fin n)
  | 0, _ => 1
  | m + 1, R =>
    let k : Fin (m + 1) := Fin.last m
    let j : Fin (m + 1) := stepCol R k
    let τ₁ : Equiv.Perm (Fin (m + 1)) := swapWithCol j k
    let R₁ := Matrix.qrPermFactor R τ₁
    let Rsub : Matrix (Fin m) (Fin m) ℝ := R₁.submatrix Fin.castSucc Fin.castSucc
    τ₁ * extendPermLast (permFromStepCol stepCol Rsub)

/-- Base case (`n = 0`) of `permFromStepCol`. -/
theorem permFromStepCol_zero
    (stepCol : ∀ {m : ℕ}, Matrix (Fin m) (Fin m) ℝ → Fin m → Fin m)
    (R : Matrix (Fin 0) (Fin 0) ℝ) :
    permFromStepCol stepCol R = 1 := by simp [permFromStepCol]

/-- Inductive step (`n = m + 1`) of `permFromStepCol`. -/
theorem permFromStepCol_succ
    (stepCol : ∀ {m : ℕ}, Matrix (Fin m) (Fin m) ℝ → Fin m → Fin m)
    {m : ℕ} (R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    permFromStepCol stepCol R =
      let k : Fin (m + 1) := Fin.last m
      let j : Fin (m + 1) := stepCol R k
      let τ₁ := swapWithCol j k
      let R₁ := Matrix.qrPermFactor R τ₁
      τ₁ * extendPermLast (permFromStepCol stepCol (R₁.submatrix Fin.castSucc Fin.castSucc)) := by
  simp [permFromStepCol]

private lemma submatrix_castSucc_isUpperTriangularPosDiag {m : ℕ}
    {R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hR : R.IsUpperTriangularPosDiag) :
    (R.submatrix Fin.castSucc Fin.castSucc).IsUpperTriangularPosDiag :=
  Matrix.isUpperTriangularPosDiag_iff.mpr
    ⟨fun _ _ hji ↦ hR.isUpperTriangular (Fin.castSucc_lt_castSucc_iff.mpr hji),
     fun i ↦ hR.diag_pos i.castSucc⟩

/-! ### 3. LSP and V-BLAST equivalence (Section 6.1, `\eqref{eq:col}`–`\eqref{eq:lspn}`) -/

/-- Column index `j ≤ k` chosen at stage `k` by the local success probability strategy (LSP,
`\eqref{eq:col}`), maximizing `\rho_k^{RB}(r_{kk}^{(k, j)})` at `\lambda = \lambda^*`. -/
noncomputable def lspStepCol {n : ℕ} (M : ℕ) (p σ : ℝ) (R : Matrix (Fin n) (Fin n) ℝ)
    (k : Fin n) : Fin n :=
  argmaxIic (fun j ↦ rhoRB M p (lambdaStar M p σ) σ
    (Matrix.qrPermFactor R (swapWithCol j k) k k)) k

/-- Column index `j ≤ k` chosen at stage `k` by maximizing the post-swap diagonal entry
`r_{kk}^{(k, j)}` (`\eqref{eq:lspn}`). -/
noncomputable def vblastMaxDiagCol {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) (k : Fin n) : Fin n :=
  argmaxIic (fun j ↦ Matrix.qrPermFactor R (swapWithCol j k) k k) k

/-- Column index `j ≤ k` chosen at stage `k` by the V-BLAST inverse-transpose norm criterion
(Algorithm 2), minimizing `\sum_{i=j}^k ((R^{-\top})_{ij})^2`. -/
noncomputable def vblastStepCol {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) (k : Fin n) : Fin n :=
  argmaxIic (fun j ↦ -∑ i ∈ Finset.Icc j k, (((R⁻¹)ᵀ) i j) ^ 2) k

/-- At `\lambda = \lambda^*`, `lspStepCol` coincides with `vblastMaxDiagCol` (`\eqref{eq:lspn}`)
by strict monotonicity of `\rho_k^{RB}` in `r_{kk} > 0`. -/
theorem lspStepCol_eq_vblastMaxDiagCol {n M : ℕ} {p σ : ℝ} (hM : 1 ≤ M) (hp0 : 0 < p)
    (hpM : p ≤ 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) (hσ : 0 < σ)
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.IsUpperTriangularPosDiag) (k : Fin n) :
    lspStepCol M p σ R k = vblastMaxDiagCol R k := by
  refine argmaxIic_congr_lt k fun a _ b _ ↦ ?_
  have ha_pos : 0 < Matrix.qrPermFactor R (swapWithCol a k) k k :=
    (Matrix.qrPermFactor_isUpperTriangularPosDiag hR _).diag_pos k
  have hb_pos : 0 < Matrix.qrPermFactor R (swapWithCol b k) k k :=
    (Matrix.qrPermFactor_isUpperTriangularPosDiag hR _).diag_pos k
  exact (strictMonoOn_rhoRB_rkk hM hp0 hpM hσ).lt_iff_lt ha_pos hb_pos

/-- `vblastMaxDiagCol` coincides with `vblastStepCol` (Algorithm 2) by the inverse-transpose
column-norm identity for column swaps. -/
theorem vblastMaxDiagCol_eq_vblastStepCol {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : R.IsUpperTriangularPosDiag) (k : Fin n) :
    vblastMaxDiagCol R k = vblastStepCol R k := by
  refine argmaxIic_congr_lt k fun a ha b hb ↦ ?_
  obtain ⟨hda_pos, hda_eq⟩ := Matrix.qrPermFactor_swap_diag_eq_inv_norm hR (Finset.mem_Iic.mp ha)
  obtain ⟨hdb_pos, hdb_eq⟩ := Matrix.qrPermFactor_swap_diag_eq_inv_norm hR (Finset.mem_Iic.mp hb)
  dsimp only [swapWithCol]
  rw [hda_eq, hdb_eq, inv_lt_inv₀ (Real.sqrt_pos.mpr hda_pos) (Real.sqrt_pos.mpr hdb_pos),
    Real.sqrt_lt_sqrt_iff hdb_pos.le, neg_lt_neg_iff]

/-- Stagewise equivalence between the LSP column choice and the V-BLAST column choice. -/
theorem lspStepCol_eq_vblastStepCol {n M : ℕ} {p σ : ℝ} (hM : 1 ≤ M) (hp0 : 0 < p)
    (hpM : p ≤ 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) (hσ : 0 < σ)
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.IsUpperTriangularPosDiag) (k : Fin n) :
    lspStepCol M p σ R k = vblastStepCol R k :=
  (lspStepCol_eq_vblastMaxDiagCol hM hp0 hpM hσ hR k).trans
    (vblastMaxDiagCol_eq_vblastStepCol hR k)

/-- Full column permutation produced by the V-BLAST strategy (Algorithm 2). -/
noncomputable def vblastPerm {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) : Equiv.Perm (Fin n) :=
  permFromStepCol (fun R' k ↦ vblastStepCol R' k) R

/-- Full column permutation produced by the local success probability strategy (LSP,
`\eqref{eq:col}`–`\eqref{eq:lspn}`). -/
noncomputable def lspPerm {n : ℕ} (M : ℕ) (p σ : ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) : Equiv.Perm (Fin n) :=
  permFromStepCol (fun R' k ↦ lspStepCol M p σ R' k) R

/-- Section 6.1 equivalence: at `\lambda = \lambda^*`, the LSP permutation strategy produces the
exact same column ordering as V-BLAST. -/
theorem lspPerm_eq_vblastPerm {n M : ℕ} {p σ : ℝ} (hM : 1 ≤ M) (hp0 : 0 < p)
    (hpM : p ≤ 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) (hσ : 0 < σ)
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.IsUpperTriangularPosDiag) :
    lspPerm M p σ R = vblastPerm R := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [lspPerm, vblastPerm, permFromStepCol_succ]
    have hj : lspStepCol M p σ R (Fin.last m) = vblastStepCol R (Fin.last m) :=
      lspStepCol_eq_vblastStepCol hM hp0 hpM hσ hR (Fin.last m)
    rw [hj]
    congr 2
    have hR₁ := Matrix.qrPermFactor_isUpperTriangularPosDiag hR
      (swapWithCol (vblastStepCol R (Fin.last m)) (Fin.last m))
    exact ih (submatrix_castSucc_isUpperTriangularPosDiag hR₁)

/-! ### 4. Global and mixed strategies GSP and MSP (Sections 6.2–6.3, Algorithms 3–4) -/

/-- Column index `j ≤ k` chosen at stage `k` by the global success probability strategy (GSP,
`\eqref{eq:gspn}`, Algorithm 3), maximizing `P^{RB}(R^{(k, j)})` and
defaulting to `k` on ties. -/
noncomputable def gspStepCol {n : ℕ} (M : ℕ) (p lam σ : ℝ) (R : Matrix (Fin n) (Fin n) ℝ)
    (k : Fin n) : Fin n :=
  argmaxIic (fun j ↦ successProbRB M p lam σ (Matrix.qrPermFactor R (swapWithCol j k))) k

/-- Full column permutation produced by the global success probability strategy (GSP,
Algorithm 3). -/
noncomputable def gspPerm {n : ℕ} (M : ℕ) (p lam σ : ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) : Equiv.Perm (Fin n) :=
  permFromStepCol (fun R' k ↦ gspStepCol M p lam σ R' k) R

/-- A single stage of GSP never decreases `P^{RB}(R)`. -/
theorem successProbRB_gspStepCol_ge {n M : ℕ} {p lam σ : ℝ}
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.IsUpperTriangularPosDiag) (k : Fin n) :
    successProbRB M p lam σ R ≤
      successProbRB M p lam σ
        (Matrix.qrPermFactor R (Equiv.swap (gspStepCol M p lam σ R k) k)) := by
  have hmax := le_argmaxIic
    (fun j ↦ successProbRB M p lam σ (Matrix.qrPermFactor R (swapWithCol j k)))
    k (Finset.mem_Iic.mpr le_rfl)
  rw [swapWithCol_def, Equiv.swap_self, Matrix.qrPermFactor_refl hR] at hmax
  exact hmax

/-- Column index `j ≤ k` chosen at stage `k` by the mixed success probability strategy (MSP,
Algorithm 4): tests the V-BLAST/LSP column `j_k^L` first and falls back to
`gspStepCol` if `P^{RB}(R^{(k, j_k^L)}) < P^{RB}(R)`. -/
noncomputable def mspStepCol {n : ℕ} (M : ℕ) (p lam σ : ℝ) (R : Matrix (Fin n) (Fin n) ℝ)
    (k : Fin n) : Fin n :=
  let jL := vblastStepCol R k
  if successProbRB M p lam σ R ≤
      successProbRB M p lam σ (Matrix.qrPermFactor R (swapWithCol jL k)) then
    jL
  else
    gspStepCol M p lam σ R k

/-- Full column permutation produced by the mixed success probability strategy (MSP,
Algorithm 4). -/
noncomputable def mspPerm {n : ℕ} (M : ℕ) (p lam σ : ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) : Equiv.Perm (Fin n) :=
  permFromStepCol (fun R' k ↦ mspStepCol M p lam σ R' k) R

/-- A single stage of MSP never decreases `P^{RB}(R)`. -/
theorem successProbRB_mspStepCol_ge {n M : ℕ} {p lam σ : ℝ}
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.IsUpperTriangularPosDiag) (k : Fin n) :
    successProbRB M p lam σ R ≤
      successProbRB M p lam σ
        (Matrix.qrPermFactor R (Equiv.swap (mspStepCol M p lam σ R k) k)) := by
  dsimp only [mspStepCol]
  split_ifs with hle
  · exact hle
  · exact successProbRB_gspStepCol_ge hR k

private lemma successProbRB_permFromStepCol_ge {M : ℕ} {p lam σ : ℝ} (hM : 1 ≤ M) (hp0 : 0 < p)
    (hpM : p ≤ 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) (hlam : 0 ≤ lam) (hσ : 0 < σ)
    (stepCol : ∀ {m : ℕ}, Matrix (Fin m) (Fin m) ℝ → Fin m → Fin m)
    (hstep : ∀ {m : ℕ} {R : Matrix (Fin m) (Fin m) ℝ}, R.IsUpperTriangularPosDiag → ∀ (k : Fin m),
      successProbRB M p lam σ R ≤
        successProbRB M p lam σ (Matrix.qrPermFactor R (Equiv.swap (stepCol R k) k))) :
    ∀ {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}, R.IsUpperTriangularPosDiag →
      successProbRB M p lam σ R ≤
        successProbRB M p lam σ (Matrix.qrPermFactor R (permFromStepCol stepCol R))
  | 0, R, hR => by
    rw [permFromStepCol_zero, Matrix.qrPermFactor_one hR]
  | m + 1, R, hR => by
    rw [permFromStepCol_succ]
    dsimp only
    let k : Fin (m + 1) := Fin.last m
    let j : Fin (m + 1) := stepCol R k
    let τ₁ : Equiv.Perm (Fin (m + 1)) := swapWithCol j k
    let R₁ := Matrix.qrPermFactor R τ₁
    let Rsub : Matrix (Fin m) (Fin m) ℝ := R₁.submatrix Fin.castSucc Fin.castSucc
    let σsub := permFromStepCol stepCol Rsub
    let τ₂ := extendPermLast σsub
    have hR₁ : R₁.IsUpperTriangularPosDiag := Matrix.qrPermFactor_isUpperTriangularPosDiag hR τ₁
    have hRsub : Rsub.IsUpperTriangularPosDiag := submatrix_castSucc_isUpperTriangularPosDiag hR₁
    have hstep_le : successProbRB M p lam σ R ≤ successProbRB M p lam σ R₁ := hstep hR k
    have hsub := Matrix.submatrix_qrPermFactor_of_fixes_ge (Nat.le_succ m) hR₁ τ₂
      (extendPermLast_fixes_ge σsub)
    have hcast : (Fin.castSucc : Fin m → Fin (m + 1)) = Fin.castLE (Nat.le_succ m) := by
      ext; rfl
    have hsub_eq : (Matrix.qrPermFactor R₁ τ₂).submatrix Fin.castSucc Fin.castSucc =
        Matrix.qrPermFactor Rsub σsub := by
      have h1 := hsub.1
      rw [restrictPerm_extendPermLast, ← hcast] at h1
      exact h1
    have hlast_eq : Matrix.qrPermFactor R₁ τ₂ k k = R₁ k k :=
      hsub.2 k le_rfl
    have hprod_R₁ : successProbRB M p lam σ R₁ =
        successProbRB M p lam σ Rsub * rhoRB M p lam σ (R₁ k k) := by
      rw [successProbRB_def, successProbRB_def, Fin.prod_univ_castSucc]; rfl
    have hprod_R₂ : successProbRB M p lam σ (Matrix.qrPermFactor R (τ₁ * τ₂)) =
        successProbRB M p lam σ (Matrix.qrPermFactor Rsub σsub) * rhoRB M p lam σ (R₁ k k) := by
      rw [← Matrix.qrPermFactor_mul hR τ₁ τ₂, successProbRB_def, Fin.prod_univ_castSucc, hlast_eq]
      congr 1
      rw [successProbRB_def]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hi := congrFun (congrFun hsub_eq i) i
      simpa only [Matrix.submatrix_apply] using congrArg (rhoRB M p lam σ) hi
    have hih : successProbRB M p lam σ Rsub ≤
        successProbRB M p lam σ (Matrix.qrPermFactor Rsub σsub) :=
      successProbRB_permFromStepCol_ge hM hp0 hpM hlam hσ stepCol hstep hRsub
    have hlast_nonneg : 0 ≤ rhoRB M p lam σ (R₁ k k) :=
      (rhoRB_pos hM hp0 hpM hlam hσ (hR₁.diag_pos k)).le
    rw [hprod_R₂]
    exact hstep_le.trans (hprod_R₁.trans_le (mul_le_mul_of_nonneg_right hih hlast_nonneg))

/-- Section 6.2 main guarantee: applying the GSP column permutation strategy never decreases
`P^{RB}(R)`. -/
theorem successProbRB_gspPerm_ge {n M : ℕ} {p lam σ : ℝ} (hM : 1 ≤ M) (hp0 : 0 < p)
    (hpM : p ≤ 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) (hlam : 0 ≤ lam) (hσ : 0 < σ)
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.IsUpperTriangularPosDiag) :
    successProbRB M p lam σ R ≤
      successProbRB M p lam σ (Matrix.qrPermFactor R (gspPerm M p lam σ R)) :=
  successProbRB_permFromStepCol_ge hM hp0 hpM hlam hσ
    (fun R' k ↦ gspStepCol M p lam σ R' k)
    (fun hR' k ↦ successProbRB_gspStepCol_ge hR' k) hR

/-- Section 6.3 main guarantee: applying the MSP column permutation strategy never decreases
`P^{RB}(R)`. -/
theorem successProbRB_mspPerm_ge {n M : ℕ} {p lam σ : ℝ} (hM : 1 ≤ M) (hp0 : 0 < p)
    (hpM : p ≤ 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) (hlam : 0 ≤ lam) (hσ : 0 < σ)
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.IsUpperTriangularPosDiag) :
    successProbRB M p lam σ R ≤
      successProbRB M p lam σ (Matrix.qrPermFactor R (mspPerm M p lam σ R)) :=
  successProbRB_permFromStepCol_ge hM hp0 hpM hlam hσ
    (fun R' k ↦ mspStepCol M p lam σ R' k)
    (fun hR' k ↦ successProbRB_mspStepCol_ge hR' k) hR

/-- Operational success-probability guarantee for GSP: the column-permuted Babai detector under
`gspPerm` achieves success probability at least that of the unpermuted Babai detector. -/
theorem permutedBabaiRB_gspPerm_successProb_ge {n M : ℕ} {p lam σ : ℝ} (hM : 1 ≤ M) (hp0 : 0 < p)
    (hpM : p ≤ 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) (hlam : 0 ≤ lam) (hσ : 0 < σ)
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.IsUpperTriangularPosDiag) :
    (babaiJointLaw n M p hM hp0 hpM σ).real
        {ω | babaiRB M R (babaiObs R ω) lam = ω.1} ≤
      (babaiJointLaw n M p hM hp0 hpM σ).real
        {ω | permutedBabaiRB M R (gspPerm M p lam σ R) (babaiObs R ω) lam = ω.1} := by
  rw [babaiRB_successProb_eq hM hp0 hpM hσ hlam hR.isUpperTriangular hR.diag_pos,
    permutedBabaiRB_successProb_eq hM hp0 hpM hσ hlam hR]
  exact successProbRB_gspPerm_ge hM hp0 hpM hlam hσ hR

/-- Operational success-probability guarantee for MSP: the column-permuted Babai detector under
`mspPerm` achieves success probability at least that of the unpermuted Babai detector. -/
theorem permutedBabaiRB_mspPerm_successProb_ge {n M : ℕ} {p lam σ : ℝ} (hM : 1 ≤ M) (hp0 : 0 < p)
    (hpM : p ≤ 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) (hlam : 0 ≤ lam) (hσ : 0 < σ)
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.IsUpperTriangularPosDiag) :
    (babaiJointLaw n M p hM hp0 hpM σ).real
        {ω | babaiRB M R (babaiObs R ω) lam = ω.1} ≤
      (babaiJointLaw n M p hM hp0 hpM σ).real
        {ω | permutedBabaiRB M R (mspPerm M p lam σ R) (babaiObs R ω) lam = ω.1} := by
  rw [babaiRB_successProb_eq hM hp0 hpM hσ hlam hR.isUpperTriangular hR.diag_pos,
    permutedBabaiRB_successProb_eq hM hp0 hpM hσ hlam hR]
  exact successProbRB_mspPerm_ge hM hp0 hpM hlam hσ hR

end Papers.arxiv_2401_15815
