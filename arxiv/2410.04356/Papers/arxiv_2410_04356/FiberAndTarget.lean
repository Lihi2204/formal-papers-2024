module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongru Zhao, Aaron J. Molstad, Adam J.
   Rothman, "Subspace decompositions for association structure learning in multivariate
   categorical response regression", arXiv:2410.04356 (v1), https://arxiv.org/abs/2410.04356.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_04356.AssociationStructure
public import Papers.arxiv_2410_04356.ScoreConcentration
public import Papers.arxiv_2410_04356.RestrictedStrongConvexity

/-!
# Equivalence Fiber, Identifiable Target Parameter (Lemma S8), and Deterministic RSC Oracle Bounds

Formalization of the identifiable target construction (`\label{equ:33_theta}`, Lemma S8 /
`\label{def:true_par}`), order-truncated embedding `\hat{\beta}_0` (`d^* \le d`), automatic
vanishing of the overall intercept-effect block `\hat{\beta}_{\emptyset}` under multinomial
group-lasso penalization, and deterministic RSC estimation error bounds for Poisson and
multinomial categorical response estimators (`arXiv:2410.04356v1`, Section 6), under standard
Lean axioms.
-/

public section

namespace Papers.arxiv_2410_04356

open Optimization Real
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace BigOperators

/-! ### 1. Square Completeness of `stackedBasis J U q` and Equivalence Fiber (`equ:33_theta`) -/

section FiberAndBasis

/-- Full-order orthogonal completeness: `stackedBasis J U q * (stackedBasis J U q)ᵀ = 1`
whenever every `U k` is a contrast basis. -/
theorem stackedBasis_mul_transpose_full {q : ℕ} {J : Fin q → ℕ}
    {U : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ}
    (hU : ∀ k, IsContrastBasis (U k)) :
    stackedBasis J U q * (stackedBasis J U q)ᵀ = 1 := by
  rw [← sum_interactionBasis_mul_transpose_eq_one hU]
  ext r₁ r₂; rw [Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun S _ ↦ by simp [Matrix.mul_apply]

/-- Every matrix parameter `Θ` lies in the full-order subspace `modelSubspace J U q`. -/
theorem mem_modelSubspace_full {q P : ℕ} {J : Fin q → ℕ}
    {U : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ}
    (hU : ∀ k, IsContrastBasis (U k)) (Θ : Matrix (Fin (∏ k, J k)) (Fin P) ℝ) :
    Θ ∈ modelSubspace J U q :=
  mem_modelSubspace.mpr ⟨(stackedBasis J U q)ᵀ * Θ, by
    rw [← Matrix.mul_assoc, stackedBasis_mul_transpose_full hU, Matrix.one_mul]⟩

/-- Shift invariance of `softmaxProb`: adding `c` to every coordinate leaves `softmaxProb`
unchanged. -/
theorem softmaxProb_add_const {K : ℕ} (η : Fin K → ℝ) (c : ℝ) :
    softmaxProb (fun k ↦ η k + c) = softmaxProb η := by
  ext k; simp only [softmaxProb_apply, Real.exp_add, ← Finset.sum_mul]
  exact mul_div_mul_right _ _ (Real.exp_pos c).ne'

/-- Projecting logits onto `identifiabilitySubspace K` preserves `softmaxProb` when `0 < K`. -/
theorem softmaxProb_identifiabilityProj_mulVec {K : ℕ} (_hK : 0 < K) (η : Fin K → ℝ) :
    softmaxProb (identifiabilityProj K *ᵥ η) = softmaxProb η := by
  have h : (fun k ↦ (identifiabilityProj K *ᵥ η) k + (K : ℝ)⁻¹ * ∑ j, η j) = η := by
    ext k; rw [identifiabilityProj_mulVec_apply]; ring
  have h1 := softmaxProb_add_const (identifiabilityProj K *ᵥ η) ((K : ℝ)⁻¹ * ∑ j, η j)
  rw [h] at h1; exact h1.symm

/-- Two logit vectors induce the same `softmaxProb` iff they have identical
`identifiabilityProj K` projections (when `0 < K`). -/
theorem softmaxProb_eq_iff_identifiabilityProj_mulVec {K : ℕ} (hK : 0 < K) (η₁ η₂ : Fin K → ℝ) :
    softmaxProb η₁ = softmaxProb η₂ ↔
      identifiabilityProj K *ᵥ η₁ = identifiabilityProj K *ᵥ η₂ := by
  constructor
  · intro h
    have hlog : ∀ k : Fin K, η₁ k - η₂ k =
        Real.log (∑ j, Real.exp (η₁ j)) - Real.log (∑ j, Real.exp (η₂ j)) := fun k ↦ by
      have hk := congrArg Real.log (congrFun h k)
      have hS₁ : 0 < ∑ j, Real.exp (η₁ j) :=
        Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨k, Finset.mem_univ k⟩
      have hS₂ : 0 < ∑ j, Real.exp (η₂ j) :=
        Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨k, Finset.mem_univ k⟩
      simp only [softmaxProb_apply, Real.log_div (Real.exp_pos _).ne' hS₁.ne',
        Real.log_div (Real.exp_pos _).ne' hS₂.ne', Real.log_exp] at hk
      linarith
    ext k; rw [identifiabilityProj_mulVec_apply, identifiabilityProj_mulVec_apply]
    have hc : (∑ j : Fin K, η₁ j) - ∑ j : Fin K, η₂ j =
        (K : ℝ) * (Real.log (∑ j, Real.exp (η₁ j)) - Real.log (∑ j, Real.exp (η₂ j))) := by
      rw [← Finset.sum_sub_distrib,
        Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin K))) rfl fun j _ ↦ hlog j,
        Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
    have hdiff : (K : ℝ)⁻¹ * ∑ j, η₁ j - (K : ℝ)⁻¹ * ∑ j, η₂ j =
        Real.log (∑ r, Real.exp (η₁ r)) - Real.log (∑ r, Real.exp (η₂ r)) := by
      rw [← mul_sub, hc, ← mul_assoc, inv_mul_cancel₀ hK_pos.ne', one_mul]
    linarith [hlog k]
  · intro h
    rw [← softmaxProb_identifiabilityProj_mulVec hK η₁, h,
      softmaxProb_identifiabilityProj_mulVec hK η₂]

/-- Shift invariance of `multinomialUnitLoss` under additive constants when `0 < K`. -/
theorem multinomialUnitLoss_add_const {K : ℕ} (hK : 0 < K) (η y : Fin K → ℝ) (c : ℝ) :
    multinomialUnitLoss (fun k ↦ η k + c) y = multinomialUnitLoss η y := by
  have hS : 0 < ∑ k : Fin K, Real.exp (η k) :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨⟨0, hK⟩, Finset.mem_univ _⟩
  simp only [multinomialUnitLoss_apply, Real.exp_add, ← Finset.sum_mul,
    Real.log_mul hS.ne' (Real.exp_pos c).ne', Real.log_exp, dotProduct]
  simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]; ring

/-- Equivalence fiber `\mathcal{F}_{\theta^*}` (`\label{equ:33_theta}`) of full-order
coefficient matrices `β` yielding the same projected natural parameter `P_V * θStar`. -/
noncomputable def equivFiber {q P : ℕ} (J : Fin q → ℕ)
    (U : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ)
    (P_V : Matrix (Fin (∏ k, J k)) (Fin (∏ k, J k)) ℝ)
    (θStar : Matrix (Fin (∏ k, J k)) (Fin P) ℝ) :
    Set (Matrix (Σ S : {S // S ∈ assocSpace q q}, Fin (interactionParamCount J S.1)) (Fin P) ℝ) :=
  {β | P_V * θStar = P_V * (stackedBasis J U q * β)}
theorem equivFiber_def {q P : ℕ} (J : Fin q → ℕ)
    (U : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ)
    (P_V : Matrix (Fin (∏ k, J k)) (Fin (∏ k, J k)) ℝ)
    (θStar : Matrix (Fin (∏ k, J k)) (Fin P) ℝ) :
    equivFiber J U P_V θStar = {β | P_V * θStar = P_V * (stackedBasis J U q * β)} := by rfl
@[simp, grind =] theorem mem_equivFiber {q P : ℕ} {J : Fin q → ℕ}
    {U : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ}
    {P_V : Matrix (Fin (∏ k, J k)) (Fin (∏ k, J k)) ℝ}
    {θStar : Matrix (Fin (∏ k, J k)) (Fin P) ℝ}
    {β : Matrix (Σ S : {S // S ∈ assocSpace q q}, Fin (interactionParamCount J S.1)) (Fin P) ℝ} :
    β ∈ equivFiber J U P_V θStar ↔ P_V * θStar = P_V * (stackedBasis J U q * β) := by rfl

/-- Characterization `\label{equ:33_theta}` for Poisson loss: `equivFiber J U 1 θStar` equals
the set of `β` inducing identical `poissonUnitLoss` for all `(x, y)`. -/
theorem equivFiber_poisson_eq_loss_fiber {q P : ℕ} (J : Fin q → ℕ)
    (U : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ)
    (θStar : Matrix (Fin (∏ k, J k)) (Fin P) ℝ) :
    equivFiber J U 1 θStar =
      {β | ∀ (x : Fin P → ℝ) (y : Fin (∏ k, J k) → ℝ),
        poissonUnitLoss (θStar *ᵥ x) y = poissonUnitLoss ((stackedBasis J U q * β) *ᵥ x) y} := by
  ext β; simp only [mem_equivFiber, Matrix.one_mul, Set.mem_ofPred_eq]; constructor
  · intro h x y; rw [← h]
  · intro h; ext k j
    have h0 := h (Pi.single j 1) 0
    have hk := h (Pi.single j 1) (Pi.single k 1)
    simp only [poissonUnitLoss_apply, zero_dotProduct] at h0
    simp only [poissonUnitLoss_apply, single_dotProduct, one_mul] at hk
    have hsub : (θStar *ᵥ Pi.single j 1) k = ((stackedBasis J U q * β) *ᵥ Pi.single j 1) k := by
      linarith [h0, hk]
    simpa only [Matrix.mulVec, dotProduct_single, mul_one] using hsub

/-- Poisson mean characterization of `equivFiber J U 1 θStar`. -/
theorem equivFiber_poisson_eq_mean_fiber {q P : ℕ} (J : Fin q → ℕ)
    (U : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ)
    (θStar : Matrix (Fin (∏ k, J k)) (Fin P) ℝ) :
    equivFiber J U 1 θStar =
      {β | ∀ x : Fin P → ℝ,
        poissonMean (θStar *ᵥ x) = poissonMean ((stackedBasis J U q * β) *ᵥ x)} := by
  ext β; simp only [mem_equivFiber, Matrix.one_mul, Set.mem_ofPred_eq]; constructor
  · intro h x; rw [← h]
  · intro h; ext k j
    have hk := congrFun (h (Pi.single j 1)) k
    simp only [poissonMean_apply, Real.exp_eq_exp, Matrix.mulVec, dotProduct_single, mul_one] at hk
    exact hk

/-- Characterization `\label{equ:33_theta}` for multinomial loss:
`equivFiber J U (identifiabilityProj (∏ k, J k)) θStar` equals the set of `β` inducing identical
`multinomialUnitLoss` for all `(x, y)` whenever `0 < ∏ k, J k`. -/
theorem equivFiber_multinomial_eq_loss_fiber {q P : ℕ} {J : Fin q → ℕ}
    (hK : 0 < ∏ k, J k) (U : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ)
    (θStar : Matrix (Fin (∏ k, J k)) (Fin P) ℝ) :
    equivFiber J U (identifiabilityProj (∏ k, J k)) θStar =
      {β | ∀ (x : Fin P → ℝ) (y : Fin (∏ k, J k) → ℝ),
        multinomialUnitLoss (θStar *ᵥ x) y =
          multinomialUnitLoss ((stackedBasis J U q * β) *ᵥ x) y} := by
  let P_V := identifiabilityProj (∏ k, J k)
  ext β; simp only [mem_equivFiber, Set.mem_ofPred_eq]; constructor
  · intro h x y
    have hvec : P_V *ᵥ (θStar *ᵥ x) = P_V *ᵥ ((stackedBasis J U q * β) *ᵥ x) := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h]
    let c : ℝ := ((∏ k, J k : ℕ) : ℝ)⁻¹ * ∑ r, (θStar *ᵥ x) r -
      ((∏ k, J k : ℕ) : ℝ)⁻¹ * ∑ r, ((stackedBasis J U q * β) *ᵥ x) r
    have heq : (θStar *ᵥ x) = fun k ↦ ((stackedBasis J U q * β) *ᵥ x) k + c := by
      ext k
      have hk := congrFun hvec k
      rw [identifiabilityProj_mulVec_apply, identifiabilityProj_mulVec_apply] at hk
      dsimp [c]; linarith
    rw [heq, multinomialUnitLoss_add_const hK]
  · intro h; ext k j
    have hsoft : ∀ r : Fin (∏ l, J l),
        softmaxProb (θStar *ᵥ Pi.single j 1) r =
          softmaxProb ((stackedBasis J U q * β) *ᵥ Pi.single j 1) r := fun r ↦ by
      have hr := h (Pi.single j 1) (Pi.single r 1)
      have hr' : -Real.log (softmaxProb (θStar *ᵥ Pi.single j 1) r) =
          -Real.log (softmaxProb ((stackedBasis J U q * β) *ᵥ Pi.single j 1) r) := by
        simpa only [multinomialUnitLoss_apply, single_dotProduct, one_mul, Finset.sum_pi_single',
          Finset.mem_univ, ↓reduceIte, softmaxProb_apply, Real.log_div (Real.exp_pos _).ne'
            (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨r, Finset.mem_univ r⟩).ne',
          Real.log_exp, neg_sub, neg_add_eq_sub] using hr
      exact Real.log_injOn_pos (softmaxProb_pos _ r) (softmaxProb_pos _ r) (neg_inj.mp hr')
    have hPV := (softmaxProb_eq_iff_identifiabilityProj_mulVec hK _ _).mp (funext hsoft)
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at hPV
    have hk := congrFun hPV k
    simpa only [Matrix.mulVec, dotProduct_single, mul_one] using hk

/-- Softmax PMF characterization of `equivFiber J U (identifiabilityProj (∏ k, J k)) θStar`. -/
theorem equivFiber_multinomial_eq_prob_fiber {q P : ℕ} {J : Fin q → ℕ}
    (hK : 0 < ∏ k, J k) (U : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ)
    (θStar : Matrix (Fin (∏ k, J k)) (Fin P) ℝ) :
    equivFiber J U (identifiabilityProj (∏ k, J k)) θStar =
      {β | ∀ x : Fin P → ℝ, softmaxProb (θStar *ᵥ x) =
        softmaxProb ((stackedBasis J U q * β) *ᵥ x)} := by
  ext β; simp only [mem_equivFiber, Set.mem_ofPred_eq]; constructor
  · intro h x
    exact (softmaxProb_eq_iff_identifiabilityProj_mulVec hK _ _).mpr (by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h])
  · intro h; ext k j
    have hPV := (softmaxProb_eq_iff_identifiabilityProj_mulVec hK _ _).mp (h (Pi.single j 1))
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at hPV
    have hk := congrFun hPV k
    simpa only [Matrix.mulVec, dotProduct_single, mul_one] using hk

end FiberAndBasis

/-! ### 2. Identifiable Target Parameter and Lemma S8 (`def:true_par`) -/

section TargetAndLemmaS8

/-- Identifiable target parameter matrix $\boldsymbol{\theta}^\dagger = \mathbf{P}_{\mathcal{V}}
\boldsymbol{\theta}^*$. -/
noncomputable def thetaDag {K P : ℕ} (P_V : Matrix (Fin K) (Fin K) ℝ)
    (θStar : Matrix (Fin K) (Fin P) ℝ) : Matrix (Fin K) (Fin P) ℝ :=
  P_V * θStar
theorem thetaDag_def {K P : ℕ} (P_V : Matrix (Fin K) (Fin K) ℝ)
    (θStar : Matrix (Fin K) (Fin P) ℝ) : thetaDag P_V θStar = P_V * θStar := by rfl
@[simp, grind =] theorem thetaDag_apply {K P : ℕ} (P_V : Matrix (Fin K) (Fin K) ℝ)
    (θStar : Matrix (Fin K) (Fin P) ℝ) (i : Fin K) (j : Fin P) :
    thetaDag P_V θStar i j = (P_V * θStar) i j := by rfl

/-- Identifiable reparameterized coefficient matrix $\boldsymbol{\beta}^\dagger =
\mathbf{H}_{\mathrm{full}}^\top \boldsymbol{\theta}^\dagger$ (`\label{def:true_par}`). -/
noncomputable def betaDag {q P : ℕ} (J : Fin q → ℕ)
    (U : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ)
    (P_V : Matrix (Fin (∏ k, J k)) (Fin (∏ k, J k)) ℝ)
    (θStar : Matrix (Fin (∏ k, J k)) (Fin P) ℝ) :
    Matrix (Σ S : {S // S ∈ assocSpace q q}, Fin (interactionParamCount J S.1)) (Fin P) ℝ :=
  (stackedBasis J U q)ᵀ * thetaDag P_V θStar
theorem betaDag_def {q P : ℕ} (J : Fin q → ℕ)
    (U : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ)
    (P_V : Matrix (Fin (∏ k, J k)) (Fin (∏ k, J k)) ℝ)
    (θStar : Matrix (Fin (∏ k, J k)) (Fin P) ℝ) :
    betaDag J U P_V θStar = (stackedBasis J U q)ᵀ * thetaDag P_V θStar := by rfl
@[simp, grind =] theorem betaDag_apply {q P : ℕ} (J : Fin q → ℕ)
    (U : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ)
    (P_V : Matrix (Fin (∏ k, J k)) (Fin (∏ k, J k)) ℝ)
    (θStar : Matrix (Fin (∏ k, J k)) (Fin P) ℝ)
    (sc : Σ S : {S // S ∈ assocSpace q q}, Fin (interactionParamCount J S.1)) (j : Fin P) :
    betaDag J U P_V θStar sc j = ((stackedBasis J U q)ᵀ * thetaDag P_V θStar) sc j := by rfl

/-- `stackedBasis J U q * betaDag J U P_V θStar = thetaDag P_V θStar`. -/
theorem stackedBasis_mul_betaDag {q P : ℕ} {J : Fin q → ℕ}
    {U : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ}
    (hU : ∀ k, IsContrastBasis (U k))
    (P_V : Matrix (Fin (∏ k, J k)) (Fin (∏ k, J k)) ℝ)
    (θStar : Matrix (Fin (∏ k, J k)) (Fin P) ℝ) :
    stackedBasis J U q * betaDag J U P_V θStar = thetaDag P_V θStar := by
  rw [betaDag_def, ← Matrix.mul_assoc, stackedBasis_mul_transpose_full hU, Matrix.one_mul]

/-- `betaDag` always lies in the equivalence fiber `equivFiber J U P_V θStar` when `P_V` is a
projection (`1` or `identifiabilityProj`). -/
theorem betaDag_mem_equivFiber {q P : ℕ} {J : Fin q → ℕ}
    {U : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ}
    (hU : ∀ k, IsContrastBasis (U k))
    {P_V : Matrix (Fin (∏ k, J k)) (Fin (∏ k, J k)) ℝ}
    (hPV : P_V = 1 ∨ P_V = identifiabilityProj (∏ k, J k))
    (θStar : Matrix (Fin (∏ k, J k)) (Fin P) ℝ) :
    betaDag J U P_V θStar ∈ equivFiber J U P_V θStar := by
  rw [mem_equivFiber, stackedBasis_mul_betaDag hU, thetaDag_def, ← Matrix.mul_assoc,
    proj_mul_self hU hPV]

/-- In the multinomial model (`P_V = identifiabilityProj`), the `S = ∅` row block of `betaDag`
vanishes identically. -/
theorem betaSlice_empty_betaDag_multinomial {q P : ℕ} {J : Fin q → ℕ}
    {U : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ}
    (hU : ∀ k, IsContrastBasis (U k)) (θStar : Matrix (Fin (∏ k, J k)) (Fin P) ℝ)
    (hmem : (∅ : Finset (Fin q)) ∈ assocSpace q q := mem_assocSpace.mpr (by simp)) :
    betaSlice (betaDag J U (identifiabilityProj (∏ k, J k)) θStar) ⟨∅, hmem⟩ = 0 := by
  rw [betaDag_def, thetaDag_def, betaSlice_transpose_stackedBasis_mul, ← Matrix.mul_assoc,
    ← identifiabilityProj_transpose, ← Matrix.transpose_mul,
    identifiabilityProj_mul_interactionBasis_empty (fun k ↦ (hU k).pos),
    Matrix.transpose_zero, Matrix.zero_mul]

/-- Under Poisson loss (`P_V = 1`), `equivFiber J U 1 θStar` is the singleton
`{betaDag J U 1 θStar}`, yielding Lemma S8 (`\label{def:true_par}`). -/
theorem equivFiber_poisson_eq_singleton {q P : ℕ} {J : Fin q → ℕ}
    {U : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ}
    (hU : ∀ k, IsContrastBasis (U k)) (θStar : Matrix (Fin (∏ k, J k)) (Fin P) ℝ) :
    equivFiber J U 1 θStar = {betaDag J U 1 θStar} := by
  ext β; simp only [mem_equivFiber, Matrix.one_mul, Set.mem_singleton_iff]; constructor
  · intro h
    calc β = (stackedBasis J U q)ᵀ * (stackedBasis J U q * β) := by
          rw [← Matrix.mul_assoc,
            Matrix.isOrthonormalCols_iff.mp (isOrthonormalCols_stackedBasis hU q),
            Matrix.one_mul]
      _ = (stackedBasis J U q)ᵀ * θStar := by rw [← h]
      _ = betaDag J U 1 θStar := by rw [betaDag_def, thetaDag_def, Matrix.one_mul]
  · intro h; rw [h, stackedBasis_mul_betaDag hU, thetaDag_def, Matrix.one_mul]

/-- Lemma S8 (`\label{def:true_par}`), Poisson case: `betaDag J U 1 θStar` minimizes both the
penalized Poisson objective and the group-lasso penalty over `equivFiber J U 1 θStar`, and the two
`argmin` sets coincide. -/
theorem lemma_S8_poisson {q t n : ℕ} {J : Fin q → ℕ}
    {U : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ}
    (hU : ∀ k, IsContrastBasis (U k)) (pBlk : Fin t → ℕ)
    (w : Finset (Fin q) → Fin t → ℝ)
    (x : Fin n → Fin (∑ j, pBlk j) → ℝ) (y : Fin n → Fin (∏ k, J k) → ℝ)
    (θStar : Matrix (Fin (∏ k, J k)) (Fin (∑ j, pBlk j)) ℝ) (lam : ℝ) :
    let F := equivFiber J U 1 θStar
    let bDag := betaDag J U 1 θStar
    bDag ∈ F ∧
      IsMinOn (fun B ↦ reparamPoissonLoss J U x y B +
        lam * groupLassoPenalty J pBlk w (betaSlice B)) F bDag ∧
      IsMinOn (fun B ↦ groupLassoPenalty J pBlk w (betaSlice B)) F bDag ∧
      {B ∈ F | IsMinOn (fun B ↦ reparamPoissonLoss J U x y B +
          lam * groupLassoPenalty J pBlk w (betaSlice B)) F B} =
        {B ∈ F | IsMinOn (fun B ↦ groupLassoPenalty J pBlk w (betaSlice B)) F B} := by
  intro F bDag
  have hF : F = {bDag} := equivFiber_poisson_eq_singleton hU θStar
  have h1 : IsMinOn (fun B ↦ reparamPoissonLoss J U x y B +
      lam * groupLassoPenalty J pBlk w (betaSlice B)) F bDag := fun B hB ↦ by
    rw [hF, Set.mem_singleton_iff] at hB; simp [hB]
  have h2 : IsMinOn (fun B ↦ groupLassoPenalty J pBlk w (betaSlice B)) F bDag := fun B hB ↦ by
    rw [hF, Set.mem_singleton_iff] at hB; simp [hB]
  refine ⟨hF ▸ rfl, h1, h2, ?_⟩
  ext B; constructor
  · rintro ⟨hB, _⟩
    have hEq : B = bDag := by simpa [hF] using hB
    exact ⟨hB, hEq ▸ h2⟩
  · rintro ⟨hB, _⟩
    have hEq : B = bDag := by simpa [hF] using hB
    exact ⟨hB, hEq ▸ h1⟩

/-- Lemma S8 (`\label{def:true_par}`), multinomial case: `betaDag` minimizes both the penalized
multinomial objective and `groupLassoPenalty` over `equivFiber`, and when `0 < lam` the two
`argmin` sets coincide identically. -/
theorem lemma_S8_multinomial {q t n : ℕ} {J : Fin q → ℕ}
    {U : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ}
    (hU : ∀ k, IsContrastBasis (U k)) (pBlk : Fin t → ℕ)
    {w : Finset (Fin q) → Fin t → ℝ} (hw : ∀ S ∈ assocSpace q q, ∀ j, 0 ≤ w S j)
    (x : Fin n → Fin (∑ j, pBlk j) → ℝ) (y : Fin n → Fin (∏ k, J k) → ℝ)
    (θStar : Matrix (Fin (∏ k, J k)) (Fin (∑ j, pBlk j)) ℝ)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    let P_V := identifiabilityProj (∏ k, J k)
    let F := equivFiber J U P_V θStar
    let bDag := betaDag J U P_V θStar
    bDag ∈ F ∧
      (∀ B ∈ F, reparamMultinomialLoss J U x y B = multinomialLoss x y θStar) ∧
      IsMinOn (fun B ↦ groupLassoPenalty J pBlk w (betaSlice B)) F bDag ∧
      IsMinOn (fun B ↦ reparamMultinomialLoss J U x y B +
        lam * groupLassoPenalty J pBlk w (betaSlice B)) F bDag ∧
      (0 < lam →
        {B ∈ F | IsMinOn (fun B ↦ reparamMultinomialLoss J U x y B +
            lam * groupLassoPenalty J pBlk w (betaSlice B)) F B} =
          {B ∈ F | IsMinOn (fun B ↦ groupLassoPenalty J pBlk w (betaSlice B)) F B}) := by
  intro P_V F bDag
  have hK : 0 < ∏ k, J k := Finset.prod_pos fun k _ ↦ (hU k).pos
  have hmem : bDag ∈ F := betaDag_mem_equivFiber hU (Or.inr rfl) θStar
  have hloss : ∀ B ∈ F,
      reparamMultinomialLoss J U x y B = multinomialLoss x y θStar := fun B hB ↦ by
    have hunit : B ∈ {β | ∀ (x : Fin (∑ j, pBlk j) → ℝ) (y : Fin (∏ k, J k) → ℝ),
        multinomialUnitLoss (θStar *ᵥ x) y =
          multinomialUnitLoss ((stackedBasis J U q * β) *ᵥ x) y} := by
      rwa [← equivFiber_multinomial_eq_loss_fiber hK U θStar]
    simp only [reparamMultinomialLoss_apply, multinomialLoss_apply]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ (hunit (x i) (y i)).symm
  have hpen : IsMinOn (fun B ↦ groupLassoPenalty J pBlk w (betaSlice B)) F bDag := fun B hB ↦ by
    simp only [groupLassoPenalty_apply]
    refine Finset.sum_le_sum fun S _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    by_cases hS : S.1 = ∅
    · have h0 : colBlock pBlk (betaSlice bDag S) j = 0 := by
        obtain rfl : S = ⟨∅, mem_assocSpace.mpr (by simp)⟩ := Subtype.ext hS
        rw [betaSlice_empty_betaDag_multinomial hU θStar, colBlock_zero]
      rw [h0, norm_zero, mul_zero]; exact mul_nonneg (hw S.1 S.2 j) (norm_nonneg _)
    · have hS_orth : (interactionBasis J U S.1)ᵀ * P_V = (interactionBasis J U S.1)ᵀ := by
        dsimp only [P_V]
        rw [← identifiabilityProj_transpose, ← Matrix.transpose_mul,
          identifiabilityProj_mul_interactionBasis_of_ne_empty hU hS]
      have hS_eq : betaSlice bDag S = betaSlice B S := by
        calc betaSlice bDag S
            = (interactionBasis J U S.1)ᵀ * (P_V * θStar) := by
                dsimp only [bDag]
                rw [betaDag_def, thetaDag_def, betaSlice_transpose_stackedBasis_mul]
          _ = ((interactionBasis J U S.1)ᵀ * P_V) * (stackedBasis J U q * B) := by
                rw [mem_equivFiber.mp hB, Matrix.mul_assoc]
          _ = betaSlice ((stackedBasis J U q)ᵀ * (stackedBasis J U q * B)) S := by
                rw [hS_orth, betaSlice_transpose_stackedBasis_mul]
          _ = betaSlice B S := by
                rw [← Matrix.mul_assoc,
                  Matrix.isOrthonormalCols_iff.mp (isOrthonormalCols_stackedBasis hU q),
                  Matrix.one_mul]
      rw [hS_eq]
  refine ⟨hmem, hloss, hpen, fun B hB ↦ ?_, fun hlam_pos ↦ ?_⟩
  · have h1 : groupLassoPenalty J pBlk w (betaSlice bDag) ≤
        groupLassoPenalty J pBlk w (betaSlice B) := hpen hB
    change reparamMultinomialLoss J U x y bDag + lam * groupLassoPenalty J pBlk w (betaSlice bDag) ≤
      reparamMultinomialLoss J U x y B + lam * groupLassoPenalty J pBlk w (betaSlice B)
    rw [hloss bDag hmem, hloss B hB]
    linarith [mul_le_mul_of_nonneg_left h1 hlam]
  · ext B; refine and_congr_right fun hB ↦ ⟨fun hmin B' hB' ↦ ?_, fun hmin B' hB' ↦ ?_⟩
    · have hobj : reparamMultinomialLoss J U x y B +
          lam * groupLassoPenalty J pBlk w (betaSlice B) ≤
          reparamMultinomialLoss J U x y B' +
          lam * groupLassoPenalty J pBlk w (betaSlice B') := hmin hB'
      rw [hloss B hB, hloss B' hB'] at hobj
      exact le_of_mul_le_mul_left (by linarith) hlam_pos
    · have hobj : groupLassoPenalty J pBlk w (betaSlice B) ≤
          groupLassoPenalty J pBlk w (betaSlice B') := hmin hB'
      change reparamMultinomialLoss J U x y B + lam * groupLassoPenalty J pBlk w (betaSlice B) ≤
        reparamMultinomialLoss J U x y B' + lam * groupLassoPenalty J pBlk w (betaSlice B')
      rw [hloss B hB, hloss B' hB']
      linarith [mul_le_mul_of_nonneg_left hobj hlam_pos.le]

end TargetAndLemmaS8

/-! ### 3. Order-Truncated Embedding, True Support, and True Order `d^*` -/

section OrderEmbedding

/-- Zero-padded embedding of an order-`d` coefficient matrix `B` into the full-order (`q`) space
(`Section 6`, `\widehat{\boldsymbol{\beta}}_0`). -/
def embedBeta {q d P : ℕ} {J : Fin q → ℕ}
    (B : Matrix (Σ S : {S // S ∈ assocSpace q d}, Fin (interactionParamCount J S.1)) (Fin P) ℝ) :
    Matrix (Σ S : {S // S ∈ assocSpace q q}, Fin (interactionParamCount J S.1)) (Fin P) ℝ :=
  Matrix.of fun ⟨S, c⟩ j ↦ if h : S.1 ∈ assocSpace q d then B ⟨⟨S.1, h⟩, c⟩ j else 0
theorem embedBeta_def {q d P : ℕ} {J : Fin q → ℕ}
    (B : Matrix (Σ S : {S // S ∈ assocSpace q d}, Fin (interactionParamCount J S.1)) (Fin P) ℝ) :
    embedBeta B = Matrix.of fun ⟨S, c⟩ j ↦
      if h : S.1 ∈ assocSpace q d then B ⟨⟨S.1, h⟩, c⟩ j else 0 := by rfl
@[simp, grind =] theorem embedBeta_apply {q d P : ℕ} {J : Fin q → ℕ}
    (B : Matrix (Σ S : {S // S ∈ assocSpace q d}, Fin (interactionParamCount J S.1)) (Fin P) ℝ)
    (S : {S // S ∈ assocSpace q q}) (c : Fin (interactionParamCount J S.1)) (j : Fin P) :
    embedBeta B ⟨S, c⟩ j = if h : S.1 ∈ assocSpace q d then B ⟨⟨S.1, h⟩, c⟩ j else 0 := by rfl

/-- Restriction of a full-order (`q`) coefficient matrix `B` to order-`d` rows. -/
def truncBeta {q d P : ℕ} {J : Fin q → ℕ}
    (B : Matrix (Σ S : {S // S ∈ assocSpace q q}, Fin (interactionParamCount J S.1)) (Fin P) ℝ) :
    Matrix (Σ S : {S // S ∈ assocSpace q d}, Fin (interactionParamCount J S.1)) (Fin P) ℝ :=
  Matrix.of fun ⟨S, c⟩ j ↦ B ⟨⟨S.1, mem_assocSpace.mpr (by simpa using S.1.card_le_univ)⟩, c⟩ j
theorem truncBeta_def {q d P : ℕ} {J : Fin q → ℕ}
    (B : Matrix (Σ S : {S // S ∈ assocSpace q q}, Fin (interactionParamCount J S.1)) (Fin P) ℝ) :
    truncBeta (d := d) B = Matrix.of fun ⟨S, c⟩ j ↦
      B ⟨⟨S.1, mem_assocSpace.mpr (by simpa using S.1.card_le_univ)⟩, c⟩ j := by rfl
@[simp, grind =] theorem truncBeta_apply {q d P : ℕ} {J : Fin q → ℕ}
    (B : Matrix (Σ S : {S // S ∈ assocSpace q q}, Fin (interactionParamCount J S.1)) (Fin P) ℝ)
    (S : {S // S ∈ assocSpace q d}) (c : Fin (interactionParamCount J S.1)) (j : Fin P) :
    truncBeta (d := d) B ⟨S, c⟩ j =
      B ⟨⟨S.1, mem_assocSpace.mpr (by simpa using S.1.card_le_univ)⟩, c⟩ j := by rfl

@[simp, grind =] theorem betaSlice_embedBeta_of_mem {q d P : ℕ} {J : Fin q → ℕ}
    (B : Matrix (Σ S : {S // S ∈ assocSpace q d}, Fin (interactionParamCount J S.1)) (Fin P) ℝ)
    {S : {S // S ∈ assocSpace q q}} (hS : S.1 ∈ assocSpace q d) :
    betaSlice (embedBeta B) S = betaSlice B ⟨S.1, hS⟩ := by
  ext c j; simp [hS]

@[simp, grind =] theorem betaSlice_embedBeta_of_notMem {q d P : ℕ} {J : Fin q → ℕ}
    (B : Matrix (Σ S : {S // S ∈ assocSpace q d}, Fin (interactionParamCount J S.1)) (Fin P) ℝ)
    {S : {S // S ∈ assocSpace q q}} (hS : S.1 ∉ assocSpace q d) :
    betaSlice (embedBeta B) S = 0 := by
  ext c j; simp [hS]

@[simp, grind =] theorem betaSlice_truncBeta {q d P : ℕ} {J : Fin q → ℕ}
    (B : Matrix (Σ S : {S // S ∈ assocSpace q q}, Fin (interactionParamCount J S.1)) (Fin P) ℝ)
    (S : {S // S ∈ assocSpace q d}) :
    betaSlice (truncBeta (d := d) B) S =
      betaSlice B ⟨S.1, mem_assocSpace.mpr (by simpa using S.1.card_le_univ)⟩ := by
  ext c j; simp only [betaSlice_apply, truncBeta_apply]

/-- Left multiplication by `stackedBasis J U q` on `embedBeta B` equals `stackedBasis J U d * B`. -/
theorem stackedBasis_mul_embedBeta {q d P : ℕ} (J : Fin q → ℕ)
    (U : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ)
    (B : Matrix (Σ S : {S // S ∈ assocSpace q d}, Fin (interactionParamCount J S.1)) (Fin P) ℝ) :
    stackedBasis J U q * embedBeta B = stackedBasis J U d * B := by
  conv_lhs => rw [← stackBeta_betaSlice (embedBeta B), stackedBasis_mul_stackBeta]
  conv_rhs => rw [← stackBeta_betaSlice B, stackedBasis_mul_stackBeta]
  let f : Finset (Fin q) → Matrix (Fin (∏ k, J k)) (Fin P) ℝ := fun S ↦
    if h : S ∈ assocSpace q d then
      interactionBasis J U S * betaSlice B ⟨S, h⟩ else 0
  have h1 : (∑ S : {S // S ∈ assocSpace q q},
      interactionBasis J U S.1 * betaSlice (embedBeta B) S) = ∑ S ∈ assocSpace q q, f S := by
    rw [← Finset.sum_coe_sort (assocSpace q q)]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    dsimp [f]; split_ifs with hS
    · rw [betaSlice_embedBeta_of_mem B hS]
    · rw [betaSlice_embedBeta_of_notMem B hS, Matrix.mul_zero]
  have h2 : (∑ S : {S // S ∈ assocSpace q d},
      interactionBasis J U S.1 * betaSlice B S) = ∑ S ∈ assocSpace q d, f S := by
    rw [← Finset.sum_coe_sort (assocSpace q d)]
    exact Finset.sum_congr rfl fun S _ ↦ by dsimp [f]; simp [S.2]
  rw [h1, h2]
  refine (Finset.sum_subset (fun S _ ↦ mem_assocSpace.mpr (by simpa using S.card_le_univ))
    fun S _ hS ↦ by dsimp [f]; simp [hS]).symm

/-- Active support set `\mathcal{S}(B)` of group blocks `(S, j)` where
`colBlock pBlk (betaSlice B S) j ≠ 0`. -/
noncomputable def groupSupport {q d t : ℕ} (J : Fin q → ℕ) (pBlk : Fin t → ℕ)
    (B : Matrix (Σ S : {S // S ∈ assocSpace q d}, Fin (interactionParamCount J S.1))
      (Fin (∑ j, pBlk j)) ℝ) :
    Finset ({S // S ∈ assocSpace q d} × Fin t) :=
  @Finset.filter ({S // S ∈ assocSpace q d} × Fin t)
    (fun g ↦ colBlock pBlk (betaSlice B g.1) g.2 ≠ 0) (Classical.decPred _) Finset.univ
theorem groupSupport_def {q d t : ℕ} (J : Fin q → ℕ) (pBlk : Fin t → ℕ)
    (B : Matrix (Σ S : {S // S ∈ assocSpace q d}, Fin (interactionParamCount J S.1))
      (Fin (∑ j, pBlk j)) ℝ) :
    groupSupport J pBlk B =
      @Finset.filter _ (fun g ↦ colBlock pBlk (betaSlice B g.1) g.2 ≠ 0)
        (Classical.decPred _) Finset.univ := by
  rfl
@[simp, grind =] theorem mem_groupSupport {q d t : ℕ} {J : Fin q → ℕ} {pBlk : Fin t → ℕ}
    {B : Matrix (Σ S : {S // S ∈ assocSpace q d}, Fin (interactionParamCount J S.1))
      (Fin (∑ j, pBlk j)) ℝ} {g : {S // S ∈ assocSpace q d} × Fin t} :
    g ∈ groupSupport J pBlk B ↔ colBlock pBlk (betaSlice B g.1) g.2 ≠ 0 := by
  rw [groupSupport_def, @Finset.mem_filter _ _ (Classical.decPred _)]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ _, h⟩⟩

/-- True maximal interaction order `d^* = \max \{ |S| : (S, j) \in \mathcal{S}(B) \}`. -/
noncomputable def trueMaxOrder {q d t : ℕ} (J : Fin q → ℕ) (pBlk : Fin t → ℕ)
    (B : Matrix (Σ S : {S // S ∈ assocSpace q d}, Fin (interactionParamCount J S.1))
      (Fin (∑ j, pBlk j)) ℝ) : ℕ :=
  (groupSupport J pBlk B).sup fun g ↦ g.1.1.card
theorem trueMaxOrder_def {q d t : ℕ} (J : Fin q → ℕ) (pBlk : Fin t → ℕ)
    (B : Matrix (Σ S : {S // S ∈ assocSpace q d}, Fin (interactionParamCount J S.1))
      (Fin (∑ j, pBlk j)) ℝ) :
    trueMaxOrder J pBlk B = (groupSupport J pBlk B).sup fun g ↦ g.1.1.card := by rfl

/-- When `trueMaxOrder J pBlk B ≤ d`, zero-padding `truncBeta B` recovers `B`. -/
theorem embedBeta_truncBeta_of_trueMaxOrder_le {q d t : ℕ} {J : Fin q → ℕ} {pBlk : Fin t → ℕ}
    {B : Matrix (Σ S : {S // S ∈ assocSpace q q}, Fin (interactionParamCount J S.1))
      (Fin (∑ j, pBlk j)) ℝ} (hd : trueMaxOrder J pBlk B ≤ d) :
    embedBeta (truncBeta (d := d) B) = B := by
  ext ⟨S, c⟩ col; rw [embedBeta_apply]
  split_ifs with hS
  · rfl
  · obtain ⟨⟨j, c'⟩, hcol⟩ := finSigmaFinEquiv.surjective col; rw [← hcol]
    have hmem : ¬ (S, j) ∈ groupSupport J pBlk B := fun hmem ↦ hS <| mem_assocSpace.mpr <|
      (Finset.le_sup (f := fun g : {S // S ∈ assocSpace q q} × Fin t ↦ g.1.1.card) hmem).trans hd
    rw [mem_groupSupport, not_not] at hmem
    simpa [colBlock_apply, betaSlice_apply] using
      (congrArg (fun M ↦ M c c') hmem).symm

/-- When `trueMaxOrder J pBlk B_full ≤ d`, the Frobenius error `‖H_d B - H_q B_full‖` equals
both `‖embedBeta B - B_full‖` and `‖B - truncBeta B_full‖`. -/
theorem norm_stackedBasis_mul_sub_eq {q d t : ℕ} {J : Fin q → ℕ}
    {U : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ}
    (hU : ∀ k, IsContrastBasis (U k)) {pBlk : Fin t → ℕ}
    (B : Matrix (Σ S : {S // S ∈ assocSpace q d}, Fin (interactionParamCount J S.1))
      (Fin (∑ j, pBlk j)) ℝ)
    {B_full : Matrix (Σ S : {S // S ∈ assocSpace q q}, Fin (interactionParamCount J S.1))
      (Fin (∑ j, pBlk j)) ℝ} (hd : trueMaxOrder J pBlk B_full ≤ d) :
    ‖stackedBasis J U d * B - stackedBasis J U q * B_full‖ = ‖embedBeta B - B_full‖ ∧
      ‖embedBeta B - B_full‖ = ‖B - truncBeta (d := d) B_full‖ := by
  have hnorm1 : ‖stackedBasis J U d * B - stackedBasis J U q * B_full‖ =
      ‖embedBeta B - B_full‖ := by
    rw [← stackedBasis_mul_embedBeta J U B, ← Matrix.mul_sub]
    exact frobenius_norm_mul_left_eq_of_isOrthonormalCols (isOrthonormalCols_stackedBasis hU q) _
  have hnorm2 : ‖embedBeta B - B_full‖ = ‖B - truncBeta (d := d) B_full‖ := by
    conv_lhs =>
      rw [← embedBeta_truncBeta_of_trueMaxOrder_le hd,
        ← frobenius_norm_mul_left_eq_of_isOrthonormalCols (isOrthonormalCols_stackedBasis hU q),
        Matrix.mul_sub, stackedBasis_mul_embedBeta, stackedBasis_mul_embedBeta, ← Matrix.mul_sub]
    exact frobenius_norm_mul_left_eq_of_isOrthonormalCols (isOrthonormalCols_stackedBasis hU d) _
  exact ⟨hnorm1, hnorm2⟩

/-- Matching subspace compatibility between `groupSupport J pBlk (truncBeta B_full)` and
`groupSupport J pBlk B_full` when `trueMaxOrder J pBlk B_full ≤ d`. -/
theorem groupCompatibility_truncBeta_eq {q d t : ℕ} {J : Fin q → ℕ} {pBlk : Fin t → ℕ}
    (w : Finset (Fin q) → Fin t → ℝ)
    {B_full : Matrix (Σ S : {S // S ∈ assocSpace q q}, Fin (interactionParamCount J S.1))
      (Fin (∑ j, pBlk j)) ℝ} (hd : trueMaxOrder J pBlk B_full ≤ d) :
    groupCompatibility (groupSupport J pBlk (truncBeta (d := d) B_full))
        (fun g : {S // S ∈ assocSpace q d} × Fin t ↦ w g.1.1 g.2) =
      groupCompatibility (groupSupport J pBlk B_full)
        (fun g : {S // S ∈ assocSpace q q} × Fin t ↦ w g.1.1 g.2) := by
  simp only [groupCompatibility_def]; congr 1
  have hsub : ∀ g : {S // S ∈ assocSpace q q} × Fin t, g ∈ groupSupport J pBlk B_full →
      g.1.1 ∈ assocSpace q d := fun g hg ↦ mem_assocSpace.mpr
    ((Finset.le_sup (f := fun g' : {S // S ∈ assocSpace q q} × Fin t ↦ g'.1.1.card) hg).trans hd)
  refine Finset.sum_bij
    (fun g _ ↦ ⟨⟨g.1.1, mem_assocSpace.mpr (by simpa using g.1.1.card_le_univ)⟩, g.2⟩)
    (fun g hg ↦ by simpa only [mem_groupSupport, betaSlice_truncBeta] using hg)
    (fun g₁ _ g₂ _ h ↦ by
      cases g₁; cases g₂; obtain ⟨h1, rfl⟩ := Prod.mk.inj h
      exact Prod.ext (Subtype.ext (congrArg (fun x : {S // S ∈ assocSpace q q} ↦ x.1) h1)) rfl)
    (fun g hg ↦ ⟨⟨⟨g.1.1, hsub g hg⟩, g.2⟩,
      by simpa only [mem_groupSupport, betaSlice_truncBeta] using hg, rfl⟩)
    (fun _ _ ↦ rfl)

end OrderEmbedding

/-! ### 4. Multinomial Empty-Block Vanishing and Deterministic RSC Oracle Bounds -/

section DeterministicOracleBounds

/-- Zeroing out the `S = ∅` interaction block of a stacked parameter matrix `B`. -/
def zeroEmptyBlock {q d P : ℕ} {J : Fin q → ℕ}
    (B : Matrix (Σ S : {S // S ∈ assocSpace q d}, Fin (interactionParamCount J S.1)) (Fin P) ℝ) :
    Matrix (Σ S : {S // S ∈ assocSpace q d}, Fin (interactionParamCount J S.1)) (Fin P) ℝ :=
  Matrix.of fun ⟨S, c⟩ j ↦ if S.1 = ∅ then 0 else B ⟨S, c⟩ j
theorem zeroEmptyBlock_def {q d P : ℕ} {J : Fin q → ℕ}
    (B : Matrix (Σ S : {S // S ∈ assocSpace q d}, Fin (interactionParamCount J S.1)) (Fin P) ℝ) :
    zeroEmptyBlock B = Matrix.of fun ⟨S, c⟩ j ↦ if S.1 = ∅ then 0 else B ⟨S, c⟩ j := by rfl
@[simp, grind =] theorem betaSlice_zeroEmptyBlock_of_empty {q d P : ℕ} {J : Fin q → ℕ}
    (B : Matrix (Σ S : {S // S ∈ assocSpace q d}, Fin (interactionParamCount J S.1)) (Fin P) ℝ)
    (hmem : (∅ : Finset (Fin q)) ∈ assocSpace q d := mem_assocSpace.mpr (Nat.zero_le d)) :
    betaSlice (zeroEmptyBlock B) ⟨∅, hmem⟩ = 0 := by ext c j; simp [zeroEmptyBlock_def]
@[simp, grind =] theorem betaSlice_zeroEmptyBlock_of_ne_empty {q d P : ℕ} {J : Fin q → ℕ}
    (B : Matrix (Σ S : {S // S ∈ assocSpace q d}, Fin (interactionParamCount J S.1)) (Fin P) ℝ)
    {S : {S // S ∈ assocSpace q d}} (hS : S.1 ≠ ∅) :
    betaSlice (zeroEmptyBlock B) S = betaSlice B S := by ext c j; simp [zeroEmptyBlock_def, hS]

/-- Zeroing out the `S = ∅` block leaves `reparamMultinomialLoss` unchanged when `0 < ∏ k, J k`. -/
theorem reparamMultinomialLoss_zeroEmptyBlock {q d P n : ℕ} {J : Fin q → ℕ} (hK : 0 < ∏ k, J k)
    (U : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ)
    (x : Fin n → Fin P → ℝ) (y : Fin n → Fin (∏ k, J k) → ℝ)
    (B : Matrix (Σ S : {S // S ∈ assocSpace q d}, Fin (interactionParamCount J S.1)) (Fin P) ℝ) :
    reparamMultinomialLoss J U x y (zeroEmptyBlock B) = reparamMultinomialLoss J U x y B := by
  simp only [reparamMultinomialLoss_apply, multinomialLoss_apply]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hmem : (∅ : Finset (Fin q)) ∈ assocSpace q d := mem_assocSpace.mpr (Nat.zero_le d)
  have hdiff : stackedBasis J U d * B =
      interactionBasis J U ∅ * betaSlice B ⟨∅, hmem⟩ +
        stackedBasis J U d * zeroEmptyBlock B := by
    conv_lhs => rw [← stackBeta_betaSlice B, stackedBasis_mul_stackBeta]
    conv_rhs => rw [← stackBeta_betaSlice (zeroEmptyBlock B), stackedBasis_mul_stackBeta]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ⟨∅, hmem⟩)]
    conv_rhs =>
      arg 2
      rw [← Finset.add_sum_erase Finset.univ _
        (Finset.mem_univ (⟨∅, hmem⟩ : {S // S ∈ assocSpace q d})),
        betaSlice_zeroEmptyBlock_of_empty, Matrix.mul_zero, zero_add]
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun S hS ↦ ?_)
    have hne : S.1 ≠ ∅ := fun h ↦ (Finset.mem_erase.mp hS).1 (Subtype.ext h)
    rw [betaSlice_zeroEmptyBlock_of_ne_empty B hne]
  let c : ℝ := ((interactionBasis J U ∅ * betaSlice B ⟨∅, hmem⟩) *ᵥ x i) ⟨0, hK⟩
  have hconst : ∀ k : Fin (∏ l, J l),
      ((interactionBasis J U ∅ * betaSlice B ⟨∅, hmem⟩) *ᵥ x i) k = c := fun k ↦ by
    dsimp only [c, Matrix.mulVec, dotProduct, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ ↦ congrArg (· * x i j) ?_
    exact Finset.sum_congr rfl fun c' _ ↦ by
      rw [interactionBasis_empty_apply, interactionBasis_empty_apply]
  have hvec : (stackedBasis J U d * B) *ᵥ x i =
      fun k ↦ ((stackedBasis J U d * zeroEmptyBlock B) *ᵥ x i) k + c := by
    ext k; rw [hdiff, Matrix.add_mulVec, Pi.add_apply, hconst k, add_comm]
  rw [hvec, multinomialUnitLoss_add_const hK]

/-- Any global minimizer of the multinomial group-lasso objective automatically has zero
`S = ∅` intercept block when `0 < lam` and `∀ j, 0 < w ∅ j`. -/
theorem betaSlice_empty_eq_zero_of_isMinOn_multinomial {q d t n : ℕ} {J : Fin q → ℕ}
    (hK : 0 < ∏ k, J k) (U : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ)
    (pBlk : Fin t → ℕ) {w : Finset (Fin q) → Fin t → ℝ} (hw : ∀ j, 0 < w ∅ j)
    (x : Fin n → Fin (∑ j, pBlk j) → ℝ) (y : Fin n → Fin (∏ k, J k) → ℝ)
    {lam : ℝ} (hlam : 0 < lam)
    {BHat : Matrix (Σ S : {S // S ∈ assocSpace q d}, Fin (interactionParamCount J S.1))
      (Fin (∑ j, pBlk j)) ℝ}
    (hmin : IsMinOn (fun B ↦ reparamMultinomialLoss J U x y B +
      lam * groupLassoPenalty J pBlk w (betaSlice B)) Set.univ BHat)
    (hmem : (∅ : Finset (Fin q)) ∈ assocSpace q d := mem_assocSpace.mpr (Nat.zero_le d)) :
    betaSlice BHat ⟨∅, hmem⟩ = 0 := by
  have hle :
      reparamMultinomialLoss J U x y BHat + lam * groupLassoPenalty J pBlk w (betaSlice BHat) ≤
      reparamMultinomialLoss J U x y (zeroEmptyBlock BHat) +
        lam * groupLassoPenalty J pBlk w (betaSlice (zeroEmptyBlock BHat)) :=
    hmin (Set.mem_univ (zeroEmptyBlock BHat))
  rw [reparamMultinomialLoss_zeroEmptyBlock hK] at hle
  have hpen : groupLassoPenalty J pBlk w (betaSlice BHat) ≤
      groupLassoPenalty J pBlk w (betaSlice (zeroEmptyBlock BHat)) :=
    le_of_mul_le_mul_left (by linarith) hlam
  simp only [groupLassoPenalty_apply] at hpen
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ⟨∅, hmem⟩),
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨∅, hmem⟩ : {S // S ∈ assocSpace q d}))]
    at hpen
  have hrest : (∑ S ∈ Finset.univ.erase ⟨∅, hmem⟩,
        ∑ j : Fin t, w S.1 j * ‖colBlock pBlk (betaSlice (zeroEmptyBlock BHat) S) j‖) =
      ∑ S ∈ Finset.univ.erase ⟨∅, hmem⟩,
        ∑ j : Fin t, w S.1 j * ‖colBlock pBlk (betaSlice BHat S) j‖ :=
    Finset.sum_congr rfl fun S hS ↦ by
      have hne : S.1 ≠ ∅ := fun h ↦ (Finset.mem_erase.mp hS).1 (Subtype.ext h)
      simp [hne]
  have h0sum : ∑ j : Fin t, w ∅ j * ‖colBlock pBlk (betaSlice (zeroEmptyBlock BHat) ⟨∅, hmem⟩) j‖ =
      0 := by
    simp [betaSlice_zeroEmptyBlock_of_empty BHat hmem]
  rw [hrest, h0sum, zero_add] at hpen
  have hcol0 : ∀ j : Fin t, colBlock pBlk (betaSlice BHat ⟨∅, hmem⟩) j = 0 := fun j ↦ by
    have hj_le : w ∅ j * ‖colBlock pBlk (betaSlice BHat ⟨∅, hmem⟩) j‖ ≤ 0 := by
      have hterm : w ∅ j * ‖colBlock pBlk (betaSlice BHat ⟨∅, hmem⟩) j‖ ≤
          ∑ j' : Fin t, w ∅ j' * ‖colBlock pBlk (betaSlice BHat ⟨∅, hmem⟩) j'‖ :=
        Finset.single_le_sum (fun j' _ ↦ mul_nonneg (hw j').le (norm_nonneg _)) (Finset.mem_univ j)
      linarith
    exact norm_eq_zero.mp (le_antisymm
      (le_of_mul_le_mul_left (hj_le.trans_eq (mul_zero _).symm) (hw j)) (norm_nonneg _))
  ext c col
  obtain ⟨⟨j, c'⟩, hcol⟩ := finSigmaFinEquiv.surjective col
  rw [← hcol]
  simpa [colBlock_apply] using congrArg (fun M ↦ M c c') (hcol0 j)

private lemma inner_matrixToEuclidean {a b : ℕ} (A B : Matrix (Fin a) (Fin b) ℝ) :
    inner ℝ (matrixToEuclidean a b A) (matrixToEuclidean a b B) = ⟪A, B⟫_ℝ := by
  rw [PiLp.inner_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type,
    Matrix.frobenius_real_inner_eq_sum_mul]
  exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ by
    simp [matrixToEuclidean_apply, mul_comm]

/-- Linear equivalence flattening stacked coefficient matrices into groupwise Euclidean blocks. -/
noncomputable def betaToGroupVec {q d t : ℕ} (J : Fin q → ℕ) (pBlk : Fin t → ℕ) :
    Matrix (Σ S : {S // S ∈ assocSpace q d}, Fin (interactionParamCount J S.1))
        (Fin (∑ j, pBlk j)) ℝ ≃ₗ[ℝ]
      (∀ g : {S // S ∈ assocSpace q d} × Fin t,
        EuclideanSpace ℝ (Fin (interactionParamCount J g.1.1 * pBlk g.2))) where
  toFun B g := matrixToEuclidean _ _ (colBlock pBlk (betaSlice B g.1) g.2)
  invFun v := Matrix.of fun ⟨S, r⟩ col ↦
    (matrixToEuclidean _ _).symm (v (S, (finSigmaFinEquiv.symm col).1)) r
      (finSigmaFinEquiv.symm col).2
  left_inv B := by
    ext ⟨S, r⟩ col
    simp only [Matrix.of_apply, LinearIsometryEquiv.symm_apply_apply, colBlock_apply,
      betaSlice_apply, Sigma.eta, Equiv.apply_symm_apply]
  right_inv v := by
    ext ⟨S, j⟩ k
    simp only [matrixToEuclidean_apply, colBlock_apply, betaSlice_apply, Matrix.of_apply,
      matrixToEuclidean_symm_apply]
    have hsig : finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨j, (finProdFinEquiv.symm k).2⟩) =
        ⟨j, (finProdFinEquiv.symm k).2⟩ := Equiv.symm_apply_apply _ _
    cases hp : finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨j, (finProdFinEquiv.symm k).2⟩) with
    | mk j' c' =>
      rw [hp] at hsig
      obtain ⟨rfl, hc⟩ := Sigma.mk.inj hsig
      rw [eq_of_heq hc, Prod.mk.eta, Equiv.apply_symm_apply]
  map_add' A B := by ext ⟨S, j⟩ k; simp [map_add]
  map_smul' c A := by ext ⟨S, j⟩ k; simp [map_smul]

@[simp] private lemma betaToGroupVec_apply {q d t : ℕ} (J : Fin q → ℕ) (pBlk : Fin t → ℕ)
    (B : Matrix (Σ S : {S // S ∈ assocSpace q d}, Fin (interactionParamCount J S.1))
      (Fin (∑ j, pBlk j)) ℝ) (g : {S // S ∈ assocSpace q d} × Fin t) :
    betaToGroupVec J pBlk B g = matrixToEuclidean _ _ (colBlock pBlk (betaSlice B g.1) g.2) := rfl

private lemma sum_sq_norm_betaToGroupVec {q d t : ℕ} (J : Fin q → ℕ) (pBlk : Fin t → ℕ)
    (B : Matrix (Σ S : {S // S ∈ assocSpace q d}, Fin (interactionParamCount J S.1))
      (Fin (∑ j, pBlk j)) ℝ) :
    (∑ g : {S // S ∈ assocSpace q d} × Fin t, ‖betaToGroupVec J pBlk B g‖ ^ 2) = ‖B‖ ^ 2 := by
  rw [Fintype.sum_prod_type]
  have h1 : ∀ S : {S // S ∈ assocSpace q d},
      (∑ j : Fin t, ‖betaToGroupVec J pBlk B (S, j)‖ ^ 2) = ‖betaSlice B S‖ ^ 2 := fun S ↦ by
    rw [frobenius_norm_sq_eq_sum_colBlock pBlk]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [betaToGroupVec_apply, (matrixToEuclidean _ _).norm_map]
  simp_rw [h1, ← frobenius_norm_sq_stackBeta, stackBeta_betaSlice]

private lemma sum_inner_betaToGroupVec {q d t : ℕ} (J : Fin q → ℕ) (pBlk : Fin t → ℕ)
    (A B : Matrix (Σ S : {S // S ∈ assocSpace q d}, Fin (interactionParamCount J S.1))
      (Fin (∑ j, pBlk j)) ℝ) :
    (∑ g : {S // S ∈ assocSpace q d} × Fin t,
        inner ℝ (betaToGroupVec J pBlk A g) (betaToGroupVec J pBlk B g)) = ⟪A, B⟫_ℝ := by
  rw [Fintype.sum_prod_type]
  have h1 : ∀ S : {S // S ∈ assocSpace q d},
      (∑ j : Fin t, inner ℝ (betaToGroupVec J pBlk A (S, j)) (betaToGroupVec J pBlk B (S, j))) =
        ⟪betaSlice A S, betaSlice B S⟫_ℝ := fun S ↦ by
    rw [frobenius_inner_eq_sum_colBlock pBlk]
    exact Finset.sum_congr rfl fun j _ ↦ inner_matrixToEuclidean _ _
  simp_rw [h1, ← frobenius_inner_stackBeta, stackBeta_betaSlice]

private lemma groupLassoNorm_betaToGroupVec {q d t : ℕ} (J : Fin q → ℕ) (pBlk : Fin t → ℕ)
    (w : Finset (Fin q) → Fin t → ℝ)
    (B : Matrix (Σ S : {S // S ∈ assocSpace q d}, Fin (interactionParamCount J S.1))
      (Fin (∑ j, pBlk j)) ℝ) :
    groupLassoNorm (G := {S // S ∈ assocSpace q d} × Fin t)
        (fun g ↦ w g.1.1 g.2) (betaToGroupVec J pBlk B) =
      groupLassoPenalty J pBlk w (betaSlice B) := by
  simp only [groupLassoNorm_def, groupLassoPenalty_apply, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun S _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [betaToGroupVec_apply, (matrixToEuclidean _ _).norm_map]

private lemma inner_transpose_mul_eq {L M N : Type*} [Fintype L] [Fintype M] [Fintype N]
    (H : Matrix L M ℝ) (G : Matrix L N ℝ) (Δ : Matrix M N ℝ) :
    ⟪Hᵀ * G, Δ⟫_ℝ = ⟪G, H * Δ⟫_ℝ := by
  simp only [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.sum_mul, Finset.mul_sum]
  calc
    ∑ m, ∑ n, ∑ l, H l m * G l n * Δ m n
      = ∑ m, ∑ l, ∑ n, G l n * (H l m * Δ m n) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm.trans
          (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)
    _ = ∑ l, ∑ m, ∑ n, G l n * (H l m * Δ m n) := Finset.sum_comm
    _ = ∑ l, ∑ n, ∑ m, G l n * (H l m * Δ m n) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

/-- Global nonnegativity of the Poisson Bregman remainder. -/
theorem bregmanRem_poissonLoss_nonneg {K P n : ℕ} (x : Fin n → Fin P → ℝ)
    (y : Fin n → Fin K → ℝ) (θDag Δθ : Matrix (Fin K) (Fin P) ℝ) :
    0 ≤ bregmanRem (poissonLoss x y) (poissonLossGrad x y) θDag Δθ := by
  rw [bregmanRem_poissonLoss]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun k _ ↦
      mul_nonneg (Real.exp_pos _).le (by linarith [Real.add_one_le_exp ((Δθ *ᵥ x i) k)]))

/-- Nonnegativity of the multinomial Bregman remainder when `0 < K` and `∀ i, 0 ≤ ∑ k, y i k`. -/
theorem bregmanRem_multinomialLoss_nonneg {K P n : ℕ} (hK : 0 < K) (x : Fin n → Fin P → ℝ)
    {y : Fin n → Fin K → ℝ} (hy : ∀ i : Fin n, 0 ≤ ∑ k : Fin K, y i k)
    (θDag Δθ : Matrix (Fin K) (Fin P) ℝ) :
    0 ≤ bregmanRem (multinomialLoss x y) (multinomialLossGrad x y) θDag Δθ := by
  rw [bregmanRem_multinomialLoss]
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (Finset.sum_nonneg fun i _ ↦ ?_)
  refine mul_nonneg (hy i) ?_
  simpa only [Matrix.add_mulVec, Pi.add_apply] using
    bregmanUnitMult_nonneg hK (θDag *ᵥ x i) (Δθ *ᵥ x i)

/-- Bregman remainder expansion for `reparamPoissonLoss`. -/
theorem bregmanRem_reparamPoissonLoss {q d P n : ℕ} (J : Fin q → ℕ)
    (U : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ)
    (x : Fin n → Fin P → ℝ) (y : Fin n → Fin (∏ k, J k) → ℝ)
    (B ΔB : Matrix (Σ S : {S // S ∈ assocSpace q d}, Fin (interactionParamCount J S.1))
      (Fin P) ℝ) :
    reparamPoissonLoss J U x y (B + ΔB) - reparamPoissonLoss J U x y B -
        ⟪reparamPoissonLossGrad J U x y B, ΔB⟫_ℝ =
      bregmanRem (poissonLoss x y) (poissonLossGrad x y)
        (stackedBasis J U d * B) (stackedBasis J U d * ΔB) := by
  simp only [bregmanRem_apply, reparamPoissonLoss_apply, reparamPoissonLossGrad_apply,
    Matrix.mul_add, inner_transpose_mul_eq]

/-- Bregman remainder expansion for `reparamMultinomialLoss`. -/
theorem bregmanRem_reparamMultinomialLoss {q d P n : ℕ} (J : Fin q → ℕ)
    (U : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ)
    (x : Fin n → Fin P → ℝ) (y : Fin n → Fin (∏ k, J k) → ℝ)
    (B ΔB : Matrix (Σ S : {S // S ∈ assocSpace q d}, Fin (interactionParamCount J S.1))
      (Fin P) ℝ) :
    reparamMultinomialLoss J U x y (B + ΔB) - reparamMultinomialLoss J U x y B -
        ⟪reparamMultinomialLossGrad J U x y B, ΔB⟫_ℝ =
      bregmanRem (multinomialLoss x y) (multinomialLossGrad x y)
        (stackedBasis J U d * B) (stackedBasis J U d * ΔB) := by
  simp only [bregmanRem_apply, reparamMultinomialLoss_apply, reparamMultinomialLossGrad_apply,
    Matrix.mul_add, inner_transpose_mul_eq]

/-- Poisson `SatisfiesRSC` is independent of the observed counts `y`. -/
theorem satisfiesRSC_poisson_congr {q d t n : ℕ} {J : Fin q → ℕ}
    {U : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ} {pBlk : Fin t → ℕ}
    {w : Finset (Fin q) → Fin t → ℝ} {P_V : Matrix (Fin (∏ k, J k)) (Fin (∏ k, J k)) ℝ}
    {x : Fin n → Fin (∑ j, pBlk j) → ℝ} (y₁ y₂ : Fin n → Fin (∏ k, J k) → ℝ)
    {θDag : Matrix (Fin (∏ k, J k)) (Fin (∑ j, pBlk j)) ℝ} {R A C kappa : ℝ} :
    SatisfiesRSC (n := n) J U d pBlk w P_V (poissonLoss x y₁) (poissonLossGrad x y₁)
        θDag R A C kappa ↔
      SatisfiesRSC (n := n) J U d pBlk w P_V (poissonLoss x y₂) (poissonLossGrad x y₂)
        θDag R A C kappa := by
  simp only [satisfiesRSC_iff, bregmanRem_poissonLoss]

/-- Multinomial `SatisfiesRSC` depends on `y` only through the per-observation totals
`∑ k, y i k`. -/
theorem satisfiesRSC_multinomial_congr {q d t n : ℕ} {J : Fin q → ℕ}
    {U : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ} {pBlk : Fin t → ℕ}
    {w : Finset (Fin q) → Fin t → ℝ} {P_V : Matrix (Fin (∏ k, J k)) (Fin (∏ k, J k)) ℝ}
    {x : Fin n → Fin (∑ j, pBlk j) → ℝ} {y₁ y₂ : Fin n → Fin (∏ k, J k) → ℝ}
    (hysum : ∀ i : Fin n, ∑ k : Fin (∏ l, J l), y₁ i k = ∑ k : Fin (∏ l, J l), y₂ i k)
    {θDag : Matrix (Fin (∏ k, J k)) (Fin (∑ j, pBlk j)) ℝ} {R A C kappa : ℝ} :
    SatisfiesRSC (n := n) J U d pBlk w P_V (multinomialLoss x y₁) (multinomialLossGrad x y₁)
        θDag R A C kappa ↔
      SatisfiesRSC (n := n) J U d pBlk w P_V (multinomialLoss x y₂) (multinomialLossGrad x y₂)
        θDag R A C kappa := by
  simp only [satisfiesRSC_iff, bregmanRem_multinomialLoss]
  refine forall₂_congr fun Δθ _ ↦ forall_congr' fun _ ↦ ?_
  have hsum : (∑ i : Fin n, (∑ k : Fin (∏ l, J l), y₁ i k) *
        (Real.log (∑ k, Real.exp (((θDag + Δθ) *ᵥ x i) k)) -
          Real.log (∑ k, Real.exp ((θDag *ᵥ x i) k)) -
          softmaxProb (θDag *ᵥ x i) ⬝ᵥ (Δθ *ᵥ x i))) =
      ∑ i : Fin n, (∑ k : Fin (∏ l, J l), y₂ i k) *
        (Real.log (∑ k, Real.exp (((θDag + Δθ) *ᵥ x i) k)) -
          Real.log (∑ k, Real.exp ((θDag *ᵥ x i) k)) -
          softmaxProb (θDag *ᵥ x i) ⬝ᵥ (Δθ *ᵥ x i)) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [hysum i]
  rw [hsum]

private lemma stackedBasis_mul_truncBeta_betaDag {q d t : ℕ} {J : Fin q → ℕ}
    {U : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ}
    (hU : ∀ k, IsContrastBasis (U k)) {pBlk : Fin t → ℕ}
    (P_V : Matrix (Fin (∏ k, J k)) (Fin (∏ k, J k)) ℝ)
    (θStar : Matrix (Fin (∏ k, J k)) (Fin (∑ j, pBlk j)) ℝ)
    (hd : trueMaxOrder J pBlk (betaDag J U P_V θStar) ≤ d) :
    stackedBasis J U d * truncBeta (d := d) (betaDag J U P_V θStar) = thetaDag P_V θStar := by
  rw [← stackedBasis_mul_embedBeta, embedBeta_truncBeta_of_trueMaxOrder_le hd,
    stackedBasis_mul_betaDag hU]

private lemma betaToGroupVec_reparamPoissonLossGrad {q d t n : ℕ} {J : Fin q → ℕ}
    {U : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ} (hU : ∀ k, IsContrastBasis (U k))
    (pBlk : Fin t → ℕ) (x : Fin n → Fin (∑ j, pBlk j) → ℝ) (y : Fin n → Fin (∏ k, J k) → ℝ)
    (θStar : Matrix (Fin (∏ k, J k)) (Fin (∑ j, pBlk j)) ℝ)
    (hd : trueMaxOrder J pBlk (betaDag J U 1 θStar) ≤ d) :
    betaToGroupVec J pBlk
        (reparamPoissonLossGrad J U x y (truncBeta (d := d) (betaDag J U 1 θStar))) =
      scoreBlockVec J U pBlk x (fun i ↦ poissonMean (thetaDag 1 θStar *ᵥ x i)) y := by
  ext ⟨S, j⟩ idx
  have hgrad : poissonLossGrad x y (stackedBasis J U d *
        truncBeta (d := d) (betaDag J U 1 θStar)) =
      (n : ℝ)⁻¹ • ∑ i : Fin n,
        singleObsResid (poissonMean (thetaDag 1 θStar *ᵥ x i)) (y i) (x i) := by
    rw [stackedBasis_mul_truncBeta_betaDag hU 1 θStar hd]
    ext k c; simp only [poissonLossGrad_apply, poissonUnitLossGrad_apply, Matrix.smul_apply,
      Matrix.sum_apply, singleObsResid_apply, smul_eq_mul]
  rw [betaToGroupVec_apply, matrixToEuclidean_apply, reparamPoissonLossGrad_apply, hgrad,
    ← scoreBlockMatrix_eq_colBlock_betaSlice, scoreBlockVec_apply]

private lemma betaToGroupVec_reparamMultinomialLossGrad {q d t n : ℕ} {J : Fin q → ℕ}
    {U : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ} (hU : ∀ k, IsContrastBasis (U k))
    (pBlk : Fin t → ℕ) (x : Fin n → Fin (∑ j, pBlk j) → ℝ) {y : Fin n → Fin (∏ k, J k) → ℝ}
    (hy : ∀ i : Fin n, (∑ k : Fin (∏ l, J l), y i k) = 1)
    (θStar : Matrix (Fin (∏ k, J k)) (Fin (∑ j, pBlk j)) ℝ)
    (hd : trueMaxOrder J pBlk
      (betaDag J U (identifiabilityProj (∏ k, J k)) θStar) ≤ d) :
    betaToGroupVec J pBlk (reparamMultinomialLossGrad J U x y
        (truncBeta (d := d) (betaDag J U (identifiabilityProj (∏ k, J k)) θStar))) =
      scoreBlockVec J U pBlk x
        (fun i ↦ softmaxProb (thetaDag (identifiabilityProj (∏ k, J k)) θStar *ᵥ x i)) y := by
  let P_V := identifiabilityProj (∏ k, J k)
  ext ⟨S, j⟩ idx
  have hgrad : multinomialLossGrad x y (stackedBasis J U d *
        truncBeta (d := d) (betaDag J U P_V θStar)) =
      (n : ℝ)⁻¹ • ∑ i : Fin n,
        singleObsResid (softmaxProb (thetaDag P_V θStar *ᵥ x i)) (y i) (x i) := by
    rw [stackedBasis_mul_truncBeta_betaDag hU P_V θStar hd]
    ext k c; simp only [multinomialLossGrad_apply, multinomialUnitLossGrad_apply, hy, one_mul,
      Matrix.smul_apply, Matrix.sum_apply, singleObsResid_apply, smul_eq_mul]
  rw [betaToGroupVec_apply, matrixToEuclidean_apply, reparamMultinomialLossGrad_apply, hgrad,
    ← scoreBlockMatrix_eq_colBlock_betaSlice, scoreBlockVec_apply]

private lemma reparamGroupLassoPenalty_stackedBasis_mul {q d t : ℕ} {J : Fin q → ℕ}
    {U : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ} (hU : ∀ k, IsContrastBasis (U k))
    (pBlk : Fin t → ℕ) (w : Finset (Fin q) → Fin t → ℝ)
    (ΔB : Matrix (Σ S : {S // S ∈ assocSpace q d}, Fin (interactionParamCount J S.1))
      (Fin (∑ j, pBlk j)) ℝ) :
    reparamGroupLassoPenalty J U d pBlk w (stackedBasis J U d * ΔB) =
      groupLassoPenalty J pBlk w (betaSlice ΔB) := by
  rw [reparamGroupLassoPenalty_apply, ← Matrix.mul_assoc,
    Matrix.isOrthonormalCols_iff.mp (isOrthonormalCols_stackedBasis hU d), Matrix.one_mul]

/-- Deterministic RSC oracle bound for the group-lasso penalized Poisson categorical response
estimator (`\label{thm:main_1}` (i) deterministic step). -/
theorem oracle_bound_poisson_deterministic {q d t n : ℕ} {J : Fin q → ℕ}
    {U : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ}
    (hU : ∀ k, IsContrastBasis (U k)) (ht : 0 < t)
    (pBlk : Fin t → ℕ) {w : Finset (Fin q) → Fin t → ℝ}
    (hw : ∀ S ∈ assocSpace q d, ∀ j : Fin t, 0 < w S j)
    (x : Fin n → Fin (∑ j, pBlk j) → ℝ) (y : Fin n → Fin (∏ k, J k) → ℝ)
    (θStar : Matrix (Fin (∏ k, J k)) (Fin (∑ j, pBlk j)) ℝ)
    {R A C kappa lam : ℝ} (hR : 0 < R) (hkappa : 0 < kappa) (hlam : 0 < lam)
    {BHat : Matrix (Σ S : {S // S ∈ assocSpace q d}, Fin (interactionParamCount J S.1))
      (Fin (∑ j, pBlk j)) ℝ}
    (hd : trueMaxOrder J pBlk (betaDag J U 1 θStar) ≤ d)
    (hcompat : 96 * max (A * C ^ 2 * (Real.log (Fintype.card
        ({S // S ∈ assocSpace q d} × Fin t) : ℝ) / (n : ℝ) +
      ((Finset.univ.sup fun g : {S // S ∈ assocSpace q d} × Fin t ↦
        interactionParamCount J g.1.1 * pBlk g.2 : ℕ) : ℝ) / (n : ℝ))) 0 *
      groupCompatibility (groupSupport J pBlk (betaDag J U 1 θStar))
        (fun g ↦ w g.1.1 g.2) ^ 2 ≤ kappa)
    (hsmall : lam * groupCompatibility (groupSupport J pBlk (betaDag J U 1 θStar))
      (fun g ↦ w g.1.1 g.2) ≤ R * kappa / 6)
    (hrsc : SatisfiesRSC (n := n) J U d pBlk w 1 (poissonLoss x y) (poissonLossGrad x y)
      (thetaDag 1 θStar) R A C kappa)
    (hdual : have : Nonempty ({S // S ∈ assocSpace q d} × Fin t) := nonempty_assocGroup ht
      groupLassoDualNorm (G := {S // S ∈ assocSpace q d} × Fin t) (fun g ↦ w g.1.1 g.2)
        (scoreBlockMatrix J U pBlk x (fun i ↦ poissonMean (thetaDag 1 θStar *ᵥ x i)) y) ≤
          lam / 2)
    (hmin : IsMinOn (fun B ↦ reparamPoissonLoss J U x y B +
      lam * groupLassoPenalty J pBlk w (betaSlice B)) Set.univ BHat) :
    ‖stackedBasis J U d * BHat - thetaDag 1 θStar‖ =
        ‖embedBeta BHat - betaDag J U 1 θStar‖ ∧
      ‖embedBeta BHat - betaDag J U 1 θStar‖ ≤
        6 * lam * groupCompatibility (groupSupport J pBlk (betaDag J U 1 θStar))
          (fun g ↦ w g.1.1 g.2) / kappa := by
  have _ : Nonempty ({S // S ∈ assocSpace q d} × Fin t) := nonempty_assocGroup ht
  let G := {S // S ∈ assocSpace q d} × Fin t
  let bDag := betaDag J U 1 θStar
  let bDag_d := truncBeta (d := d) bDag
  let θDag := thetaDag 1 θStar
  let e := betaToGroupVec (d := d) J pBlk
  let xStar := e bDag_d
  let xHat := e BHat
  let delta := xHat - xStar
  let S_d := groupSupport J pBlk bDag_d
  let w' : G → ℝ := fun g ↦ w g.1.1 g.2
  let loss_vec := fun v ↦ reparamPoissonLoss J U x y (e.symm v)
  let grad_vec := e (reparamPoissonLossGrad J U x y bDag_d)
  let G_card := Fintype.card G
  let m : ℕ := Finset.univ.sup fun g : G ↦ interactionParamCount J g.1.1 * pBlk g.2
  let tau : ℝ := max (A * C ^ 2 * (Real.log (G_card : ℝ) / (n : ℝ) + (m : ℝ) / (n : ℝ))) 0
  have hΨ_eq : groupCompatibility S_d w' =
      groupCompatibility (groupSupport J pBlk bDag) (fun g ↦ w g.1.1 g.2) :=
    groupCompatibility_truncBeta_eq w hd
  have hcompat' : 96 * tau * groupCompatibility S_d w' ^ 2 ≤ kappa := by rw [hΨ_eq]; exact hcompat
  have hsmall' : lam * groupCompatibility S_d w' ≤ R * kappa / 6 := by rw [hΨ_eq]; exact hsmall
  have hsupp : ∀ g ∉ S_d, xStar g = 0 := fun g hg ↦ by
    rw [mem_groupSupport, not_not] at hg
    simp only [xStar, e, betaToGroupVec_apply, hg, map_zero]
  have hloss_conv : ConvexOn ℝ Set.univ loss_vec :=
    (convexOn_reparamPoissonLoss J U x y).comp_linearMap e.symm.toLinearMap
  have hconv : ∀ d_vec,
      0 ≤ loss_vec (xStar + d_vec) - loss_vec xStar - ∑ g : G, inner ℝ (grad_vec g) (d_vec g) :=
    fun d_vec ↦ by
      have h_in : (∑ g : G, inner ℝ (grad_vec g) (d_vec g)) =
          ⟪reparamPoissonLossGrad J U x y bDag_d, e.symm d_vec⟫_ℝ := by
        have h1 := sum_inner_betaToGroupVec J pBlk
          (reparamPoissonLossGrad J U x y bDag_d) (e.symm d_vec)
        change (∑ g : G, inner ℝ (grad_vec g) ((e (e.symm d_vec)) g)) = _ at h1
        rwa [e.apply_symm_apply] at h1
      dsimp only [loss_vec, xStar]
      rw [map_add, e.symm_apply_apply, h_in, bregmanRem_reparamPoissonLoss]
      exact bregmanRem_poissonLoss_nonneg x y _ _
  have hdual' : groupLassoDualNorm w' grad_vec ≤ lam / 2 := by
    rw [show grad_vec = scoreBlockVec J U pBlk x (fun i ↦ poissonMean (θDag *ᵥ x i)) y from
        betaToGroupVec_reparamPoissonLossGrad hU pBlk x y θStar hd,
      ← groupLassoDualNorm_scoreBlock_eq]
    exact hdual
  have hrsc' : ∀ d_vec, Real.sqrt (∑ g : G, ‖d_vec g‖ ^ 2) ≤ R →
      (kappa / 2) * (∑ g : G, ‖d_vec g‖ ^ 2) - tau * groupLassoNorm w' d_vec ^ 2 ≤
        loss_vec (xStar + d_vec) - loss_vec xStar - ∑ g : G, inner ℝ (grad_vec g) (d_vec g) :=
    fun d_vec hdR ↦ by
      let ΔB := e.symm d_vec
      let Δθ := stackedBasis J U d * ΔB
      let I_mat : Matrix (Fin (∏ k, J k)) (Fin (∏ k, J k)) ℝ := 1
      have hΔmem : Δθ ∈ modelSubspace J U d := mem_modelSubspace.mpr ⟨ΔB, rfl⟩
      have hΔnorm_eq : ‖Δθ‖ = Real.sqrt (∑ g : G, ‖d_vec g‖ ^ 2) := by
        rw [frobenius_norm_mul_left_eq_of_isOrthonormalCols (isOrthonormalCols_stackedBasis hU d),
          ← Real.sqrt_sq (norm_nonneg ΔB), ← sum_sq_norm_betaToGroupVec J pBlk ΔB,
          show e ΔB = d_vec from e.apply_symm_apply d_vec]
      have hrsc_spec := (satisfiesRSC_iff.mp hrsc) Δθ hΔmem (hΔnorm_eq.symm ▸ hdR)
      change (kappa / 2) * ‖I_mat * Δθ‖ ^ 2 -
          A * C ^ 2 * (Real.log (G_card : ℝ) / (n : ℝ) + (m : ℝ) / (n : ℝ)) *
            sInf ((fun Δθ' ↦ reparamGroupLassoPenalty J U d pBlk w Δθ' ^ 2) ''
              {Δθ' | I_mat * Δθ = I_mat * Δθ'}) ≤
        bregmanRem (poissonLoss x y) (poissonLossGrad x y) θDag Δθ at hrsc_spec
      have hPV_sq : ‖I_mat * Δθ‖ ^ 2 = ∑ g : G, ‖d_vec g‖ ^ 2 := by
        rw [show I_mat * Δθ = Δθ from Matrix.one_mul Δθ, hΔnorm_eq,
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      have hsInf_le : sInf ((fun Δθ' ↦ reparamGroupLassoPenalty J U d pBlk w Δθ' ^ 2) ''
            {Δθ' | I_mat * Δθ = I_mat * Δθ'}) ≤ groupLassoNorm w' d_vec ^ 2 := by
        have hbb : BddBelow ((fun Δθ' ↦ reparamGroupLassoPenalty J U d pBlk w Δθ' ^ 2) ''
            {Δθ' | I_mat * Δθ = I_mat * Δθ'}) := ⟨0, fun _ ⟨_, _, h⟩ ↦ h ▸ sq_nonneg _⟩
        refine (csInf_le hbb ⟨Δθ, rfl, rfl⟩).trans_eq ?_
        dsimp only
        rw [reparamGroupLassoPenalty_stackedBasis_mul hU, ← groupLassoNorm_betaToGroupVec J pBlk,
          e.apply_symm_apply]
      have htau_ge : A * C ^ 2 * (Real.log (G_card : ℝ) / (n : ℝ) + (m : ℝ) / (n : ℝ)) *
          sInf ((fun Δθ' ↦ reparamGroupLassoPenalty J U d pBlk w Δθ' ^ 2) ''
            {Δθ' | I_mat * Δθ = I_mat * Δθ'}) ≤ tau * groupLassoNorm w' d_vec ^ 2 := by
        have hs_nn : 0 ≤ sInf ((fun Δθ' ↦ reparamGroupLassoPenalty J U d pBlk w Δθ' ^ 2) ''
            {Δθ' | I_mat * Δθ = I_mat * Δθ'}) :=
          Real.sInf_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ sq_nonneg _
        exact mul_le_mul (le_max_left _ _) hsInf_le hs_nn (le_max_right _ _)
      have hbreg_eq : loss_vec (xStar + d_vec) - loss_vec xStar -
            ∑ g : G, inner ℝ (grad_vec g) (d_vec g) =
          bregmanRem (poissonLoss x y) (poissonLossGrad x y) θDag Δθ := by
        have h_in : (∑ g : G, inner ℝ (grad_vec g) (d_vec g)) =
            ⟪reparamPoissonLossGrad J U x y bDag_d, ΔB⟫_ℝ := by
          have h1 := sum_inner_betaToGroupVec J pBlk (reparamPoissonLossGrad J U x y bDag_d) ΔB
          change (∑ g : G, inner ℝ (grad_vec g) ((e ΔB) g)) = _ at h1
          rwa [show e ΔB = d_vec from e.apply_symm_apply d_vec] at h1
        dsimp only [loss_vec, xStar]
        rw [map_add, e.symm_apply_apply, h_in, bregmanRem_reparamPoissonLoss,
          stackedBasis_mul_truncBeta_betaDag hU 1 θStar hd]
      rw [hbreg_eq]; rw [hPV_sq] at hrsc_spec; linarith only [hrsc_spec, htau_ge]
  have hopt : loss_vec (xStar + delta) + lam * groupLassoNorm w' (xStar + delta) ≤
      loss_vec xStar + lam * groupLassoNorm w' xStar := by
    have hadd : xStar + delta = xHat := add_sub_cancel xStar xHat
    rw [hadd]; dsimp only [loss_vec, xHat, xStar, w']
    rw [e.symm_apply_apply, e.symm_apply_apply, groupLassoNorm_betaToGroupVec,
      groupLassoNorm_betaToGroupVec]
    exact hmin (Set.mem_univ bDag_d)
  have hbound := Optimization.groupLasso_rsc_norm_sub_le_of_convexOn (G := G)
    (fun g ↦ hw g.1.1 g.1.2 g.2) hsupp hlam hR hkappa (le_max_right _ _) hcompat' hsmall'
    hloss_conv hconv hdual' hrsc' hopt
  have hnorm_eq : Real.sqrt (∑ g : G, ‖delta g‖ ^ 2) = ‖BHat - bDag_d‖ := by
    rw [show delta = e (BHat - bDag_d) from (map_sub e BHat bDag_d).symm,
      sum_sq_norm_betaToGroupVec, Real.sqrt_sq (norm_nonneg _)]
  have hnorm_all := norm_stackedBasis_mul_sub_eq hU BHat hd
  rw [stackedBasis_mul_betaDag hU] at hnorm_all
  refine ⟨hnorm_all.1, hnorm_all.2.trans_le ?_⟩
  rw [← hnorm_eq, ← hΨ_eq]; exact hbound

/-- Deterministic RSC oracle bound for the group-lasso penalized multinomial categorical response
estimator (`\label{thm:main_1}` (ii) deterministic step). -/
theorem oracle_bound_multinomial_deterministic {q d t n : ℕ} {J : Fin q → ℕ}
    {U : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ}
    (hU : ∀ k, IsContrastBasis (U k)) (ht : 0 < t)
    (pBlk : Fin t → ℕ) {w : Finset (Fin q) → Fin t → ℝ}
    (hw : ∀ S ∈ assocSpace q d, ∀ j : Fin t, 0 < w S j)
    (x : Fin n → Fin (∑ j, pBlk j) → ℝ) {y : Fin n → Fin (∏ k, J k) → ℝ}
    (hy : ∀ i : Fin n, (∑ k : Fin (∏ l, J l), y i k) = 1)
    (θStar : Matrix (Fin (∏ k, J k)) (Fin (∑ j, pBlk j)) ℝ)
    {R A C kappa lam : ℝ} (hR : 0 < R) (hkappa : 0 < kappa) (hlam : 0 < lam)
    {BHat : Matrix (Σ S : {S // S ∈ assocSpace q d}, Fin (interactionParamCount J S.1))
      (Fin (∑ j, pBlk j)) ℝ}
    (hd : trueMaxOrder J pBlk (betaDag J U (identifiabilityProj (∏ k, J k)) θStar) ≤ d)
    (hcompat : 96 * max (A * C ^ 2 * (Real.log (Fintype.card
        ({S // S ∈ assocSpace q d} × Fin t) : ℝ) / (n : ℝ) +
      ((Finset.univ.sup fun g : {S // S ∈ assocSpace q d} × Fin t ↦
        interactionParamCount J g.1.1 * pBlk g.2 : ℕ) : ℝ) / (n : ℝ))) 0 *
      groupCompatibility (groupSupport J pBlk
        (betaDag J U (identifiabilityProj (∏ k, J k)) θStar)) (fun g ↦ w g.1.1 g.2) ^ 2 ≤
          kappa)
    (hsmall : lam * groupCompatibility (groupSupport J pBlk
        (betaDag J U (identifiabilityProj (∏ k, J k)) θStar)) (fun g ↦ w g.1.1 g.2) ≤
      R * kappa / 6)
    (hrsc : SatisfiesRSC (n := n) J U d pBlk w (identifiabilityProj (∏ k, J k))
      (multinomialLoss x y) (multinomialLossGrad x y)
      (thetaDag (identifiabilityProj (∏ k, J k)) θStar) R A C kappa)
    (hdual : have : Nonempty ({S // S ∈ assocSpace q d} × Fin t) := nonempty_assocGroup ht
      groupLassoDualNorm (G := {S // S ∈ assocSpace q d} × Fin t) (fun g ↦ w g.1.1 g.2)
        (scoreBlockMatrix J U pBlk x
          (fun i ↦ softmaxProb (thetaDag (identifiabilityProj (∏ k, J k)) θStar *ᵥ x i)) y) ≤
            lam / 2)
    (hmin : IsMinOn (fun B ↦ reparamMultinomialLoss J U x y B +
      lam * groupLassoPenalty J pBlk w (betaSlice B)) Set.univ BHat) :
    ‖stackedBasis J U d * BHat - thetaDag (identifiabilityProj (∏ k, J k)) θStar‖ =
        ‖embedBeta BHat - betaDag J U (identifiabilityProj (∏ k, J k)) θStar‖ ∧
      ‖embedBeta BHat - betaDag J U (identifiabilityProj (∏ k, J k)) θStar‖ ≤
        6 * lam * groupCompatibility (groupSupport J pBlk
          (betaDag J U (identifiabilityProj (∏ k, J k)) θStar))
          (fun g ↦ w g.1.1 g.2) / kappa := by
  classical
  have hK : 0 < ∏ k, J k := Finset.prod_pos fun k _ ↦ (hU k).pos
  let P_V := identifiabilityProj (∏ k, J k)
  let bDag := betaDag J U P_V θStar
  let bDag_d := truncBeta (d := d) bDag
  let θDag := thetaDag P_V θStar
  have hmem_empty : (∅ : Finset (Fin q)) ∈ assocSpace q d := mem_assocSpace.mpr (Nat.zero_le d)
  have hBHat_empty : betaSlice BHat ⟨∅, hmem_empty⟩ = 0 :=
    betaSlice_empty_eq_zero_of_isMinOn_multinomial hK U pBlk (hw ∅ hmem_empty) x y hlam hmin
  have hbDag_empty : betaSlice bDag_d ⟨∅, hmem_empty⟩ = 0 := by
    rw [betaSlice_truncBeta]; exact betaSlice_empty_betaDag_multinomial hU θStar
  have hnorm_all := norm_stackedBasis_mul_sub_eq hU BHat hd
  rw [stackedBasis_mul_betaDag hU] at hnorm_all
  let G := {S // S ∈ assocSpace q d} × Fin t
  let G_ne := {g : G // g.1.1 ≠ ∅}
  by_cases hGne : Nonempty G_ne
  · have _ : Nonempty G_ne := hGne
    have _ : Nonempty G := nonempty_assocGroup ht
    let E (g : G) := EuclideanSpace ℝ (Fin (interactionParamCount J g.1.1 * pBlk g.2))
    let e := betaToGroupVec (d := d) J pBlk
    let liftNe : ((g : G_ne) → E g.1) →ₗ[ℝ] (∀ g : G, E g) :=
      { toFun := fun v g ↦ if h : g.1.1 ≠ ∅ then v ⟨g, h⟩ else 0
        map_add' := fun u v ↦ funext fun g ↦ by
          change (if h : g.1.1 ≠ ∅ then u ⟨g, h⟩ + v ⟨g, h⟩ else (0 : E g)) =
            (if h : g.1.1 ≠ ∅ then u ⟨g, h⟩ else (0 : E g)) +
            (if h : g.1.1 ≠ ∅ then v ⟨g, h⟩ else (0 : E g))
          by_cases h : g.1.1 ≠ ∅
          · rw [dite_eq_left h, dite_eq_left h, dite_eq_left h]
          · rw [dite_eq_right h, dite_eq_right h, dite_eq_right h, add_zero]
        map_smul' := fun c u ↦ funext fun g ↦ by
          change (if h : g.1.1 ≠ ∅ then c • u ⟨g, h⟩ else (0 : E g)) =
            c • (if h : g.1.1 ≠ ∅ then u ⟨g, h⟩ else (0 : E g))
          by_cases h : g.1.1 ≠ ∅
          · rw [dite_eq_left h, dite_eq_left h]
          · rw [dite_eq_right h, dite_eq_right h, smul_zero] }
    let restrictNe : (∀ g : G, E g) →ₗ[ℝ] (∀ g : G_ne, E g.1) :=
      { toFun := fun v g ↦ v g.1
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    let B_ne : (∀ g : G_ne, E g.1) →ₗ[ℝ]
        Matrix (Σ S : {S // S ∈ assocSpace q d}, Fin (interactionParamCount J S.1))
          (Fin (∑ j, pBlk j)) ℝ :=
      e.symm.toLinearMap.comp liftNe
    have hB_ne_apply : ∀ v, e (B_ne v) = liftNe v := fun v ↦ e.apply_symm_apply (liftNe v)
    have hB_empty : ∀ v, betaSlice (B_ne v) ⟨∅, hmem_empty⟩ = 0 := fun v ↦ by
      ext c col; obtain ⟨⟨j, c'⟩, hcol⟩ := finSigmaFinEquiv.surjective col; rw [← hcol]
      have h0 : e (B_ne v) (⟨∅, hmem_empty⟩, j) = 0 := by rw [hB_ne_apply]; simp [liftNe]
      have h1 := congrArg (fun x ↦ (matrixToEuclidean _ _).symm x c c') h0
      simpa [e, betaToGroupVec_apply, colBlock_apply, betaSlice_apply] using h1
    have hB_lift_eq : ∀ B : Matrix (Σ S : {S // S ∈ assocSpace q d},
          Fin (interactionParamCount J S.1)) (Fin (∑ j, pBlk j)) ℝ,
        betaSlice B ⟨∅, hmem_empty⟩ = 0 → B_ne (restrictNe (e B)) = B := fun B hB0 ↦ by
      apply e.injective
      ext g idx; rw [hB_ne_apply]
      dsimp only [liftNe, restrictNe, LinearMap.coe_mk, AddHom.coe_mk]
      split_ifs with hne
      · rfl
      · have hg1 : g.1 = ⟨∅, hmem_empty⟩ := Subtype.ext (not_not.mp hne)
        have h0 : betaSlice B g.1 = 0 := hg1 ▸ hB0
        have hcomp : e B g = 0 := by simp [e, betaToGroupVec_apply, h0]
        simp [hcomp]
    have hPV_mul_B : ∀ v, P_V * (stackedBasis J U d * B_ne v) = stackedBasis J U d * B_ne v :=
      fun v ↦ by
        rw [← stackBeta_betaSlice (B_ne v), stackedBasis_mul_stackBeta, Matrix.mul_sum]
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        by_cases hS : S.1 = ∅
        · obtain rfl : S = ⟨∅, hmem_empty⟩ := Subtype.ext hS
          rw [hB_empty v, Matrix.mul_zero, Matrix.mul_zero]
        · rw [← Matrix.mul_assoc, identifiabilityProj_mul_interactionBasis_of_ne_empty hU hS]
    have hsum_sq : ∀ v : ∀ g : G_ne, E g.1,
        (∑ g : G_ne, ‖v g‖ ^ 2) = ‖B_ne v‖ ^ 2 := fun v ↦ by
      rw [← sum_sq_norm_betaToGroupVec J pBlk (B_ne v), hB_ne_apply]
      have hzero : ∑ g : G, ‖liftNe v g‖ ^ 2 =
          ∑ g ∈ Finset.univ.filter (fun g : G ↦ g.1.1 ≠ ∅), ‖liftNe v g‖ ^ 2 := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun g : G ↦ g.1.1 ≠ ∅)]
        suffices ∑ g ∈ Finset.univ.filter (fun g : G ↦ ¬ g.1.1 ≠ ∅), ‖liftNe v g‖ ^ 2 = 0 by
          linarith
        exact Finset.sum_eq_zero fun g hg ↦ by
          have hg' : ¬ g.1.1 ≠ ∅ := (Finset.mem_filter.mp hg).2
          dsimp only [liftNe, LinearMap.coe_mk, AddHom.coe_mk]
          rw [dite_eq_right hg', norm_zero, sq, mul_zero]
      rw [hzero]; refine Finset.sum_bij (fun g _ ↦ g.1) (fun g _ ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, g.2⟩) (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun g hg ↦ ⟨⟨g, (Finset.mem_filter.mp hg).2⟩, Finset.mem_univ _, rfl⟩)
        (fun g _ ↦ by
          dsimp only [liftNe, LinearMap.coe_mk, AddHom.coe_mk]; rw [dite_eq_left g.2])
    let w_ne : G_ne → ℝ := fun g ↦ w g.1.1.1 g.1.2
    have hpen_eq : ∀ v : ∀ g : G_ne, E g.1,
        groupLassoNorm w_ne v = groupLassoPenalty J pBlk w (betaSlice (B_ne v)) := fun v ↦ by
      rw [← groupLassoNorm_betaToGroupVec J pBlk, hB_ne_apply]
      simp only [groupLassoNorm_def]
      have hzero : ∑ g : G, w g.1.1 g.2 * ‖liftNe v g‖ =
          ∑ g ∈ Finset.univ.filter (fun g : G ↦ g.1.1 ≠ ∅), w g.1.1 g.2 * ‖liftNe v g‖ := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun g : G ↦ g.1.1 ≠ ∅)]
        suffices ∑ g ∈ Finset.univ.filter (fun g : G ↦ ¬ g.1.1 ≠ ∅),
            w g.1.1 g.2 * ‖liftNe v g‖ = 0 by linarith
        exact Finset.sum_eq_zero fun g hg ↦ by
          have hg' : ¬ g.1.1 ≠ ∅ := (Finset.mem_filter.mp hg).2
          dsimp only [liftNe, LinearMap.coe_mk, AddHom.coe_mk]
          rw [dite_eq_right hg', norm_zero, mul_zero]
      rw [hzero]; refine Finset.sum_bij (fun g _ ↦ g.1) (fun g _ ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, g.2⟩) (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun g hg ↦ ⟨⟨g, (Finset.mem_filter.mp hg).2⟩, Finset.mem_univ _, rfl⟩)
        (fun g _ ↦ by
          dsimp only [liftNe, w_ne, LinearMap.coe_mk, AddHom.coe_mk]; rw [dite_eq_left g.2])
    have hinner_eq : ∀ (A : Matrix _ _ ℝ) (v : ∀ g : G_ne, E g.1),
        (∑ g : G_ne, inner ℝ (restrictNe (e A) g) (v g)) = ⟪A, B_ne v⟫_ℝ := fun A v ↦ by
      rw [← sum_inner_betaToGroupVec J pBlk A (B_ne v), hB_ne_apply]
      have hzero : ∑ g : G, inner ℝ (e A g) (liftNe v g) =
          ∑ g ∈ Finset.univ.filter (fun g : G ↦ g.1.1 ≠ ∅), inner ℝ (e A g) (liftNe v g) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun g : G ↦ g.1.1 ≠ ∅)]
        suffices ∑ g ∈ Finset.univ.filter (fun g : G ↦ ¬ g.1.1 ≠ ∅),
            inner ℝ (e A g) (liftNe v g) = 0 by linarith
        exact Finset.sum_eq_zero fun g hg ↦ by
          have hg' : ¬ g.1.1 ≠ ∅ := (Finset.mem_filter.mp hg).2
          dsimp only [liftNe, LinearMap.coe_mk, AddHom.coe_mk]
          rw [dite_eq_right hg', inner_zero_right]
      rw [hzero]; refine Finset.sum_bij (fun g _ ↦ g.1) (fun g _ ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, g.2⟩) (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun g hg ↦ ⟨⟨g, (Finset.mem_filter.mp hg).2⟩, Finset.mem_univ _, rfl⟩)
        (fun g _ ↦ by
          dsimp only [liftNe, restrictNe, LinearMap.coe_mk, AddHom.coe_mk]; rw [dite_eq_left g.2])
    let xStar := restrictNe (e bDag_d)
    let xHat := restrictNe (e BHat)
    let delta := xHat - xStar
    let S_ne : Finset G_ne := Finset.univ.filter fun g ↦
      colBlock pBlk (betaSlice bDag_d g.1.1) g.1.2 ≠ 0
    let S_d := groupSupport J pBlk bDag_d
    have hΨ_ne : groupCompatibility S_ne w_ne =
        groupCompatibility S_d (fun g ↦ w g.1.1 g.2) := by
      simp only [groupCompatibility_def]; congr 1
      refine Finset.sum_bij (fun g _ ↦ g.1)
        (fun g hg ↦ mem_groupSupport.mpr (Finset.mem_filter.mp hg).2)
        (fun _ _ _ _ h ↦ Subtype.ext h) (fun g hg ↦ ?_) (fun _ _ ↦ rfl)
      have hne : g.1.1 ≠ ∅ := fun heq ↦ by
        have hmem := mem_groupSupport.mp hg
        obtain h0 : g.1 = ⟨∅, hmem_empty⟩ := Subtype.ext heq
        rw [h0, hbDag_empty, colBlock_zero] at hmem; exact hmem rfl
      exact ⟨⟨g, hne⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_groupSupport.mp hg⟩, rfl⟩
    have hΨ_eq : groupCompatibility S_d (fun g ↦ w g.1.1 g.2) =
        groupCompatibility (groupSupport J pBlk bDag) (fun g ↦ w g.1.1 g.2) :=
      groupCompatibility_truncBeta_eq w hd
    let G_card := Fintype.card G
    let m : ℕ := Finset.univ.sup fun g : G ↦ interactionParamCount J g.1.1 * pBlk g.2
    let tau : ℝ := max (A * C ^ 2 * (Real.log (G_card : ℝ) / (n : ℝ) + (m : ℝ) / (n : ℝ))) 0
    have hcompat' : 96 * tau * groupCompatibility S_ne w_ne ^ 2 ≤ kappa := by
      rw [hΨ_ne, hΨ_eq]; exact hcompat
    have hsmall' : lam * groupCompatibility S_ne w_ne ≤ R * kappa / 6 := by
      rw [hΨ_ne, hΨ_eq]; exact hsmall
    have hsupp : ∀ g ∉ S_ne, xStar g = 0 := fun g hg ↦ by
      simp only [S_ne, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hg
      simp only [xStar, restrictNe, LinearMap.coe_mk, AddHom.coe_mk, e, betaToGroupVec_apply,
        hg, map_zero]
    let loss_vec := fun v : ∀ g : G_ne, E g.1 ↦ reparamMultinomialLoss J U x y (B_ne v)
    let grad_vec := restrictNe (e (reparamMultinomialLossGrad J U x y bDag_d))
    have hloss_conv : ConvexOn ℝ Set.univ loss_vec :=
      (convexOn_reparamMultinomialLoss J hK U x
        fun i ↦ (hy i).symm ▸ zero_le_one).comp_linearMap B_ne
    have hconv : ∀ d_vec,
        0 ≤ loss_vec (xStar + d_vec) - loss_vec xStar -
          ∑ g : G_ne, inner ℝ (grad_vec g) (d_vec g) := fun d_vec ↦ by
      dsimp only [loss_vec, xStar, grad_vec]
      rw [map_add, hB_lift_eq bDag_d hbDag_empty, hinner_eq, bregmanRem_reparamMultinomialLoss]
      exact bregmanRem_multinomialLoss_nonneg hK x (fun i ↦ (hy i).symm ▸ zero_le_one) _ _
    have hdual' : groupLassoDualNorm w_ne grad_vec ≤ lam / 2 := by
      refine (groupLassoDualNorm_le_iff (G := G_ne) (fun g ↦ hw g.1.1.1 g.1.1.2 g.1.2)).mpr
        fun g ↦ ?_
      have hfull : groupLassoDualNorm (G := G) (fun g' ↦ w g'.1.1 g'.2)
          (e (reparamMultinomialLossGrad J U x y bDag_d)) ≤ lam / 2 := by
        rw [betaToGroupVec_reparamMultinomialLossGrad hU pBlk x hy θStar hd,
          ← groupLassoDualNorm_scoreBlock_eq]
        exact hdual
      exact (groupLassoDualNorm_le_iff (G := G) (fun g' ↦ hw g'.1.1 g'.1.2 g'.2)).mp hfull g.1
    have hrsc' : ∀ d_vec : ∀ g : G_ne, E g.1,
        Real.sqrt (∑ g : G_ne, ‖d_vec g‖ ^ 2) ≤ R →
        (kappa / 2) * (∑ g : G_ne, ‖d_vec g‖ ^ 2) - tau * groupLassoNorm w_ne d_vec ^ 2 ≤
          loss_vec (xStar + d_vec) - loss_vec xStar -
            ∑ g : G_ne, inner ℝ (grad_vec g) (d_vec g) := fun d_vec hdR ↦ by
      let ΔB := B_ne d_vec
      let Δθ := stackedBasis J U d * ΔB
      have hΔmem : Δθ ∈ modelSubspace J U d := mem_modelSubspace.mpr ⟨ΔB, rfl⟩
      have hΔnorm_eq : ‖Δθ‖ = Real.sqrt (∑ g : G_ne, ‖d_vec g‖ ^ 2) := by
        rw [frobenius_norm_mul_left_eq_of_isOrthonormalCols (isOrthonormalCols_stackedBasis hU d),
          ← Real.sqrt_sq (norm_nonneg ΔB), ← hsum_sq d_vec]
      have hrsc_spec := (satisfiesRSC_iff.mp hrsc) Δθ hΔmem (hΔnorm_eq.symm ▸ hdR)
      change (kappa / 2) * ‖P_V * Δθ‖ ^ 2 -
          A * C ^ 2 * (Real.log (G_card : ℝ) / (n : ℝ) + (m : ℝ) / (n : ℝ)) *
            sInf ((fun Δθ' ↦ reparamGroupLassoPenalty J U d pBlk w Δθ' ^ 2) ''
              {Δθ' | P_V * Δθ = P_V * Δθ'}) ≤
        bregmanRem (multinomialLoss x y) (multinomialLossGrad x y) θDag Δθ at hrsc_spec
      have hPV_sq : ‖P_V * Δθ‖ ^ 2 = ∑ g : G_ne, ‖d_vec g‖ ^ 2 := by
        rw [hPV_mul_B, hΔnorm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      have hsInf_le : sInf ((fun Δθ' ↦ reparamGroupLassoPenalty J U d pBlk w Δθ' ^ 2) ''
            {Δθ' | P_V * Δθ = P_V * Δθ'}) ≤ groupLassoNorm w_ne d_vec ^ 2 := by
        have hbb : BddBelow ((fun Δθ' ↦ reparamGroupLassoPenalty J U d pBlk w Δθ' ^ 2) ''
            {Δθ' | P_V * Δθ = P_V * Δθ'}) := ⟨0, fun _ ⟨_, _, h⟩ ↦ h ▸ sq_nonneg _⟩
        refine (csInf_le hbb ⟨Δθ, rfl, rfl⟩).trans_eq ?_
        dsimp only
        rw [reparamGroupLassoPenalty_stackedBasis_mul hU, ← hpen_eq d_vec]
      have htau_ge : A * C ^ 2 * (Real.log (G_card : ℝ) / (n : ℝ) + (m : ℝ) / (n : ℝ)) *
          sInf ((fun Δθ' ↦ reparamGroupLassoPenalty J U d pBlk w Δθ' ^ 2) ''
            {Δθ' | P_V * Δθ = P_V * Δθ'}) ≤ tau * groupLassoNorm w_ne d_vec ^ 2 := by
        have hs_nn : 0 ≤ sInf ((fun Δθ' ↦ reparamGroupLassoPenalty J U d pBlk w Δθ' ^ 2) ''
            {Δθ' | P_V * Δθ = P_V * Δθ'}) :=
          Real.sInf_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ sq_nonneg _
        exact mul_le_mul (le_max_left _ _) hsInf_le hs_nn (le_max_right _ _)
      have hbreg_eq : loss_vec (xStar + d_vec) - loss_vec xStar -
            ∑ g : G_ne, inner ℝ (grad_vec g) (d_vec g) =
          bregmanRem (multinomialLoss x y) (multinomialLossGrad x y) θDag Δθ := by
        dsimp only [loss_vec, xStar, grad_vec]
        rw [map_add, hB_lift_eq bDag_d hbDag_empty, hinner_eq, bregmanRem_reparamMultinomialLoss,
          stackedBasis_mul_truncBeta_betaDag hU P_V θStar hd]
      rw [hbreg_eq]; rw [hPV_sq] at hrsc_spec; linarith only [hrsc_spec, htau_ge]
    have hopt : loss_vec (xStar + delta) + lam * groupLassoNorm w_ne (xStar + delta) ≤
        loss_vec xStar + lam * groupLassoNorm w_ne xStar := by
      have hadd : xStar + delta = xHat := add_sub_cancel xStar xHat
      rw [hadd]; dsimp only [loss_vec, xHat, xStar]
      rw [hpen_eq, hpen_eq, hB_lift_eq BHat hBHat_empty, hB_lift_eq bDag_d hbDag_empty]
      exact hmin (Set.mem_univ bDag_d)
    have hbound := Optimization.groupLasso_rsc_norm_sub_le_of_convexOn (G := G_ne)
      (fun g ↦ hw g.1.1.1 g.1.1.2 g.1.2) hsupp hlam hR hkappa (le_max_right _ _) hcompat' hsmall'
      hloss_conv hconv hdual' hrsc' hopt
    have hnorm_eq : Real.sqrt (∑ g : G_ne, ‖delta g‖ ^ 2) = ‖BHat - bDag_d‖ := by
      rw [hsum_sq, map_sub, show B_ne xHat = BHat from hB_lift_eq BHat hBHat_empty,
        show B_ne xStar = bDag_d from hB_lift_eq bDag_d hbDag_empty,
        Real.sqrt_sq (norm_nonneg _)]
    refine ⟨hnorm_all.1, hnorm_all.2.trans_le ?_⟩
    rw [← hnorm_eq, ← hΨ_eq, ← hΨ_ne]; exact hbound
  · have hAllEmpty : ∀ S : {S // S ∈ assocSpace q d}, S.1 = ∅ := fun S ↦ by
      by_contra hne
      exact hGne ⟨⟨(S, ⟨0, ht⟩), hne⟩⟩
    have hBHat0 : BHat = 0 := by
      ext ⟨S, c⟩ j
      obtain rfl : S = ⟨∅, hmem_empty⟩ := Subtype.ext (hAllEmpty S)
      simpa only [betaSlice_apply, Matrix.zero_apply] using congrArg (fun M ↦ M c j) hBHat_empty
    have hbDag0 : bDag_d = 0 := by
      ext ⟨S, c⟩ j
      obtain rfl : S = ⟨∅, hmem_empty⟩ := Subtype.ext (hAllEmpty S)
      simpa only [betaSlice_apply, Matrix.zero_apply] using congrArg (fun M ↦ M c j) hbDag_empty
    refine ⟨hnorm_all.1, hnorm_all.2.trans_le ?_⟩
    rw [hBHat0, show truncBeta (d := d) (betaDag J U (identifiabilityProj (∏ k, J k)) θStar) = 0
      from hbDag0, sub_zero, norm_zero]
    exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hlam.le) (groupCompatibility_nonneg _ _))
      hkappa.le

end DeterministicOracleBounds
end Papers.arxiv_2410_04356
