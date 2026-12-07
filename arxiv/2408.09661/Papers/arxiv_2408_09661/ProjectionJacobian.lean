module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengwei Xu, Yu-Hong Dai, Xin-Wei Liu, Bo
   Wang, "Enhanced Barrier-Smoothing Technique for Bilevel Optimization with Nonsmooth
   Mappings", arXiv:2408.09661v2, https://arxiv.org/abs/2408.09661v2. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_09661.Defs
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Projection Generalized Jacobians and Sensitivity Operator Nonsingularity

Bouligand and Clarke generalized Jacobians of the nonpositive-orthant projector
$\Pi_{\mathbb{R}_-^m}$, affine hull of the critical cone, uniform nonsingularity of
$\mathcal{A}(x, W)$, and compactness of the generalized Jacobian bound sets $M(x)$ and $M^B(x)$.

## Main declarations

- `Papers.arxiv_2408_09661.mem_bouligandJacobian_negOrthantProj_iff`,
  `mem_clarkeJacobian_negOrthantProj_iff`.
- `Papers.arxiv_2408_09661.BilevelProblem.isLowerKKT_iff_negOrthantProj`,
  `BilevelProblem.affineSpan_criticalCone_eq`, `BilevelProblem.bijective_kktOperatorA`,
  `BilevelProblem.exists_uniform_bound_kktOperatorA_inv`,
  `BilevelProblem.isCompact_clarkeBoundSet`, `BilevelProblem.isCompact_bouligandBoundSet`,
  `BilevelProblem.isCompact_clarkePrimalBoundSet`,
  `BilevelProblem.isCompact_bouligandPrimalBoundSet`.

## Source correspondence

- `arXiv:2408.09661v2`, Section 2.1 (`\label{strongregular}`,
  lines 495-650).
-/

public section

namespace Papers.arxiv_2408_09661

open Filter Topology BigOperators VariationalAnalysis
open ContinuousLinearMap (compL adjoint smulRight)
open scoped Gradient NNReal

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev Sol (l m : ℕ) := WithLp 2 (Euc l × Euc m)
private abbrev Tot (d l m : ℕ) := WithLp 2 (Euc d × Sol l m)
private noncomputable abbrev ep {n : ℕ} (i : Fin n) : Euc n →L[ℝ] ℝ := EuclideanSpace.proj i

private lemma lpInj {A B : Type*} {x y : WithLp 2 (A × B)}
    (h1 : x.ofLp.1 = y.ofLp.1) (h2 : x.ofLp.2 = y.ofLp.2) : x = y :=
  WithLp.ofLp_injective 2 (Prod.ext h1 h2)

private lemma subseqInv {X : Type*} [PseudoMetricSpace X] {f : ℕ → X} {a : X}
    {φ : ℕ → ℕ} (hφ : StrictMono φ) (hf : ∀ k, dist (f k) a < 1 / ((k : ℝ) + 1)) :
    Tendsto (fun k ↦ f (φ k)) atTop (𝓝 a) :=
  Metric.tendsto_nhds.mpr fun _ hε ↦ (((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
    hφ.tendsto_atTop).eventually (gt_mem_nhds hε)).mono fun k hk ↦ (hf (φ k)).trans hk

private noncomputable def diagLin (m : ℕ) : (Fin m → ℝ) →ₗ[ℝ] (Euc m →L[ℝ] Euc m) where
  toFun := diagEuclideanCLM
  map_add' _ _ := ContinuousLinearMap.ext fun _ ↦ PiLp.ext fun _ ↦ by simp [add_mul]
  map_smul' _ _ := ContinuousLinearMap.ext fun _ ↦ PiLp.ext fun _ ↦ by simp [mul_assoc]

private noncomputable def toUnitCLE {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {T : E →L[ℝ] E} (h : Function.Bijective T) : E ≃L[ℝ] E :=
  (LinearEquiv.ofBijective T.toLinearMap h).toContinuousLinearEquiv

private lemma cleSymmEqInv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃L[ℝ] E) :
    (e.symm : E →L[ℝ] E) = Ring.inverse (e : E →L[ℝ] E) :=
  (Ring.inverse_unit e.toUnit).symm ▸ ContinuousLinearMap.ext fun _ ↦ rfl

private lemma ofUnitSymm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : (E →L[ℝ] E)ˣ) :
    ((ContinuousLinearEquiv.ofUnit u).symm : E →L[ℝ] E) = Ring.inverse (u : E →L[ℝ] E) :=
  (Ring.inverse_unit u).symm ▸ ContinuousLinearMap.ext fun _ ↦ rfl

private lemma fdNegOrthantNe {m : ℕ} {v : Euc m} (hv : ∀ i, v i ≠ 0) :
    HasFDerivAt (negOrthantProj m)
      (diagEuclideanCLM (fun i ↦ if v i < 0 then (1 : ℝ) else 0)) v := by
  let U : Set (Euc m) := ⋂ i : Fin m, {z | (0 < v i → 0 < z i) ∧ (v i < 0 → z i < 0)}
  have hU : IsOpen U := isOpen_iInter_of_finite fun i ↦ IsOpen.and
    (by by_cases h : 0 < v i <;> [simpa [h] using isOpen_lt continuous_const (ep i).continuous;
      simp [h]])
    (by by_cases h : v i < 0 <;> [simpa [h] using isOpen_lt (ep i).continuous continuous_const;
      simp [h]])
  refine (diagEuclideanCLM _).hasFDerivAt.congr_of_eventuallyEq
    (Filter.eventually_of_mem (hU.mem_nhds (by simp [U])) fun z hz ↦ ?_)
  ext i; simp only [U, Set.mem_iInter] at hz; rw [negOrthantProj_apply, diagEuclideanCLM_apply]
  rcases lt_trichotomy (v i) 0 with hn | h0 | hp
  · simp [hn, min_eq_left ((hz i).2 hn).le]
  · exact absurd h0 (hv i)
  · simp [not_lt.mpr hp.le, min_eq_right ((hz i).1 hp).le]

/-- Exact diagonal characterization of the Bouligand generalized Jacobian
$\partial_B \Pi_{\mathbb{R}_-^m}(v)$ of the nonpositive-orthant projector. -/
theorem mem_bouligandJacobian_negOrthantProj_iff {m : ℕ} {v : EuclideanSpace ℝ (Fin m)}
    {W : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)} :
    W ∈ VariationalAnalysis.bouligandJacobian (negOrthantProj m) v ↔
      ∃ w : Fin m → ℝ, W = diagEuclideanCLM w ∧
        (∀ i : Fin m, 0 < v i → w i = 0) ∧
        (∀ i : Fin m, v i < 0 → w i = 1) ∧
        (∀ i : Fin m, v i = 0 → w i = 0 ∨ w i = 1) := by
  rw [mem_bouligandJacobian_iff]; constructor
  · rintro ⟨u, hu, hdiff, hfderiv⟩
    let wS : ℕ → Fin m → ℝ := fun k i ↦ if u k i < 0 then 1 else 0
    have hne : ∀ k i, u k i ≠ 0 := fun k i h0 ↦
      BoxProjection.not_differentiableAt_extendedEuclideanBoxProj_of_active_bound
        (l := fun _ ↦ (⊥ : EReal)) (u := fun _ ↦ ((0 : ℝ) : EReal)) (i := i)
        (by simp) (Or.inr (by simp [h0])) (negOrthantProj_def m ▸ hdiff k)
    have hfd : ∀ k, fderiv ℝ (negOrthantProj m) (u k) = diagEuclideanCLM (wS k) :=
      fun k ↦ (fdNegOrthantNe (hne k)).fderiv
    let w : Fin m → ℝ := fun i ↦ W (EuclideanSpace.single i 1) i
    have hwt : ∀ i, Tendsto (fun k ↦ wS k i) atTop (𝓝 (w i)) := fun i ↦
      ((((ep i).continuous.comp (ContinuousLinearMap.apply ℝ _
        (EuclideanSpace.single i 1)).continuous).tendsto W).comp hfderiv).congr'
        (Eventually.of_forall fun k ↦ by simp [Function.comp_apply, hfd k])
    have hui : ∀ i, Tendsto (fun k ↦ u k i) atTop (𝓝 (v i)) := fun i ↦
      ((ep i).continuous.tendsto v).comp hu
    refine ⟨w, tendsto_nhds_unique (hfderiv.congr hfd)
        (((diagLin m).continuous_of_finiteDimensional.tendsto w).comp (tendsto_pi_nhds.mpr hwt)),
      fun i hp ↦ tendsto_nhds_unique (hwt i) (tendsto_const_nhds.congr' <|
        ((hui i).eventually (lt_mem_nhds hp)).mono fun k hk ↦ by simp [wS, not_lt.mpr hk.le]),
      fun i hn ↦ tendsto_nhds_unique (hwt i) (tendsto_const_nhds.congr' <|
        ((hui i).eventually (gt_mem_nhds hn)).mono fun k hk ↦ by simp [wS, hk]),
      fun i _ ↦ (isClosed_singleton.union isClosed_singleton).mem_of_tendsto (hwt i)
        (Eventually.of_forall fun k ↦ by by_cases h : u k i < 0 <;> simp [wS, h])⟩
  · rintro ⟨w, rfl, hp, hn, hz⟩
    let s : Fin m → ℝ := fun i ↦ if w i = 0 then 1 else -1
    let u : ℕ → Euc m := fun k ↦ WithLp.toLp 2 fun i ↦
      if v i = 0 then s i / ((k : ℝ) + 1) else v i
    have hudef (k : ℕ) (i : Fin m) :
        u k i = if v i = 0 then s i / ((k : ℝ) + 1) else v i := rfl
    have hinv : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hut : Tendsto u atTop (𝓝 v) :=
      ((PiLp.homeomorph 2 (fun _ : Fin m ↦ ℝ)).symm.continuous.tendsto v.ofLp).comp
        (tendsto_pi_nhds.mpr fun i ↦ by
          by_cases hvi : v i = 0
          · by_cases hwi : w i = 0 <;>
              [simpa [hudef, s, hvi, hwi] using hinv;
                simpa [hudef, s, hvi, hwi, neg_div] using hinv.neg]
          · simp [hvi])
    have hfd : ∀ k, HasFDerivAt (negOrthantProj m) (diagEuclideanCLM w) (u k) := fun k ↦ by
      have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hne : ∀ i, u k i ≠ 0 := fun i ↦ by
        rw [hudef]; split_ifs with h0
        · exact div_ne_zero (by by_cases hw : w i = 0 <;> simp [s, hw]) hk.ne'
        · exact h0
      refine (congr_arg diagEuclideanCLM (funext fun i ↦ ?_)) ▸ fdNegOrthantNe hne
      rcases lt_trichotomy (v i) 0 with hlt | heq | hgt
      · simp [hudef, hlt.ne, hlt, hn i hlt]
      · rcases hz i heq with hw | hw
        · have : 0 < u k i := by simp only [hudef, heq, s, hw, ↓reduceIte]; positivity
          simp [not_lt.mpr this.le, hw]
        · have : u k i < 0 := by
            simp only [hudef, heq, s, hw, one_ne_zero, ↓reduceIte, neg_div]
            exact neg_lt_zero.mpr (by positivity)
          simp [this, hw]
      · simp [hudef, hgt.ne', not_lt.mpr hgt.le, hp i hgt]
    exact ⟨u, hut, fun k ↦ (hfd k).differentiableAt,
      tendsto_const_nhds.congr fun k ↦ (hfd k).fderiv.symm⟩

/-- Exact diagonal characterization of the Clarke generalized Jacobian
$\partial_C \Pi_{\mathbb{R}_-^m}(v)$ of the nonpositive-orthant projector. -/
theorem mem_clarkeJacobian_negOrthantProj_iff {m : ℕ} {v : EuclideanSpace ℝ (Fin m)}
    {W : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)} :
    W ∈ VariationalAnalysis.clarkeJacobian (negOrthantProj m) v ↔
      ∃ w : Fin m → ℝ, W = diagEuclideanCLM w ∧
        (∀ i : Fin m, 0 < v i → w i = 0) ∧
        (∀ i : Fin m, v i < 0 → w i = 1) ∧
        (∀ i : Fin m, v i = 0 → w i ∈ Set.Icc (0 : ℝ) 1) := by
  classical
  let S : Set (Euc m →L[ℝ] Euc m) :=
    {W' | ∃ w : Fin m → ℝ, W' = diagEuclideanCLM w ∧ (∀ i, 0 < v i → w i = 0) ∧
      (∀ i, v i < 0 → w i = 1) ∧ (∀ i, v i = 0 → w i ∈ Set.Icc (0 : ℝ) 1)}
  constructor
  · intro hW; rw [clarkeJacobian_def] at hW; change W ∈ S
    refine convexHull_min (fun W' hW' ↦ ?_) ?_ hW
    · rcases mem_bouligandJacobian_negOrthantProj_iff.mp hW' with ⟨w, rfl, hp, hn, hz⟩
      exact ⟨w, rfl, hp, hn, fun i hvi ↦ (hz i hvi).elim (by simp [·]) (by simp [·])⟩
    · rintro _ ⟨w₁, rfl, hp₁, hn₁, hz₁⟩ _ ⟨w₂, rfl, hp₂, hn₂, hz₂⟩ a b ha hb hab
      refine ⟨a • w₁ + b • w₂, ((diagLin m).map_smul a w₁ ▸ (diagLin m).map_smul b w₂ ▸
          (diagLin m).map_add (a • w₁) (b • w₂)).symm,
        fun i hi ↦ by simp [hp₁ i hi, hp₂ i hi], fun i hi ↦ by simp [hn₁ i hi, hn₂ i hi, hab],
        fun i hi ↦ (convex_Icc 0 1) (hz₁ i hi) (hz₂ i hi) ha hb hab⟩
  · rintro ⟨w, rfl, hp, hn, hz⟩
    suffices h : ∀ (F : Finset (Fin m)) (w' : Fin m → ℝ),
        (∀ i, 0 < v i → w' i = 0) → (∀ i, v i < 0 → w' i = 1) →
        (∀ i, v i = 0 → w' i ∈ Set.Icc (0 : ℝ) 1) → (∀ i, i ∉ F → w' i = 0 ∨ w' i = 1) →
        diagEuclideanCLM w' ∈ clarkeJacobian (negOrthantProj m) v from
      h Finset.univ w hp hn hz fun i hi ↦ absurd (Finset.mem_univ i) hi
    intro F; induction F using Finset.induction_on with
    | empty =>
      intro w' hp' hn' _ hc
      exact bouligandJacobian_subset_clarkeJacobian _ _
        (mem_bouligandJacobian_negOrthantProj_iff.mpr
          ⟨w', rfl, hp', hn', fun i _ ↦ hc i (Finset.notMem_empty i)⟩)
    | @insert j F' hj ih =>
      intro w' hp' hn' hz' hc
      by_cases hvj : v j = 0
      · let t := w' j; have ht := hz' j hvj
        have hupd : ∀ c : ℝ, (c = 0 ∨ c = 1) → diagEuclideanCLM (Function.update w' j c) ∈
            clarkeJacobian (negOrthantProj m) v := fun c hc' ↦
          ih (Function.update w' j c)
            (fun i hi ↦ by simp [show i ≠ j by rintro rfl; linarith, hp' i hi])
            (fun i hi ↦ by simp [show i ≠ j by rintro rfl; linarith, hn' i hi])
            (fun i hi ↦ by rcases eq_or_ne i j with rfl | hij <;>
              [rcases hc' with rfl | rfl <;> simp; simp [hij, hz' i hi]])
            (fun i hi ↦ by
              rcases eq_or_ne i j with rfl | hij
              · simpa using hc'
              · simpa [hij] using hc i fun hm ↦ (Finset.mem_insert.mp hm).elim hij hi)
        have hcomb : (1 - t) • Function.update w' j 0 + t • Function.update w' j 1 = w' := by
          ext i; rcases eq_or_ne i j with rfl | hij <;> [simp [t]; (simp [hij]; ring)]
        have hlin : (1 - t) • diagLin m (Function.update w' j 0) +
            t • diagLin m (Function.update w' j 1) = diagEuclideanCLM w' := by
          rw [← (diagLin m).map_smul, ← (diagLin m).map_smul, ← (diagLin m).map_add, hcomb]; rfl
        exact hlin ▸ (convex_clarkeJacobian (negOrthantProj m) v) (hupd 0 (Or.inl rfl))
          (hupd 1 (Or.inr rfl)) (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
      · refine ih w' hp' hn' hz' fun i hi ↦ (eq_or_ne i j).elim ?_
          (fun hij ↦ hc i fun hm ↦ (Finset.mem_insert.mp hm).elim hij hi)
        rintro rfl; exact (lt_or_gt_of_ne hvj).elim (fun h ↦ Or.inr (hn' i h))
          (fun h ↦ Or.inl (hp' i h))

namespace BilevelProblem

variable {d l m p q : ℕ}

/-- Nonpositive-orthant projection reformulation of the lower-level KKT conditions:
$\nabla_y \mathcal{L}(x, y, u) = 0$ and $\Pi_{\mathbb{R}_-^m}(u + g(x, y)) - g(x, y) = 0$. -/
theorem isLowerKKT_iff_negOrthantProj (P : BilevelProblem d l m p q)
    {x : EuclideanSpace ℝ (Fin d)} {y : EuclideanSpace ℝ (Fin l)}
    {u : EuclideanSpace ℝ (Fin m)} :
    P.IsLowerKKT x y u ↔
      ∇ (P.lowerObj x) y + ∑ i : Fin m, u i • ∇ (fun y' ↦ P.lowerIneq x y' i) y = 0 ∧
        negOrthantProj m (u + P.lowerIneq x y) - P.lowerIneq x y = 0 := by
  rw [P.isLowerKKT_iff_gradient]
  have h1 : ∀ {a b : ℝ}, min (a + b) 0 - b = 0 ↔ b ≤ 0 ∧ 0 ≤ a ∧ a * b = 0 := fun {a b} ↦
    ⟨fun h ↦ by
      have hm : min (a + b) 0 = b := sub_eq_zero.mp h
      refine ⟨hm ▸ min_le_right _ _, by linarith [min_le_left (a + b) 0], ?_⟩
      rcases min_cases (a + b) 0 with ⟨h1, _⟩ | ⟨h2, _⟩ <;>
        [simp [show a = 0 by linarith [hm.symm.trans h1]]; simp [hm.symm.trans h2]],
     fun ⟨hb, ha, hab⟩ ↦ by rcases mul_eq_zero.mp hab with rfl | rfl <;> simp [hb, ha]⟩
  have hproj : negOrthantProj m (u + P.lowerIneq x y) - P.lowerIneq x y = 0 ↔
      ∀ i : Fin m, P.lowerIneq x y i ≤ 0 ∧ 0 ≤ u i ∧ u i * P.lowerIneq x y i = 0 :=
    ⟨fun h i ↦ h1.mp (by simpa using congr_arg (fun z : Euc m ↦ z i) h),
      fun h ↦ by ext i; simp [h1.mpr (h i)]⟩
  rw [hproj]; aesop

private lemma activeLeftInv (P : BilevelProblem d l m p q) {x : Euc d} {y : Euc l}
    (hlicq : (P.lowerLevelNLP x).HasLICQ y) :
    let F : Finset (Fin m) := Finset.univ.filter fun i ↦ P.lowerIneq x y i = 0
    ∃ L : Euc l →L[ℝ] (F → ℝ),
      ∀ c : F → ℝ, L (∑ i : F, c i • ∇ (fun y' ↦ P.lowerIneq x y' i.1) y) = c := by
  classical
  intro F
  let A₀ : (F → ℝ) →ₗ[ℝ] Euc l :=
    { toFun := fun c ↦ ∑ i : F, c i • ∇ (fun y' ↦ P.lowerIneq x y' i.1) y
      map_add' := fun _ _ ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [Finset.smul_sum, mul_smul] }
  have hker : LinearMap.ker A₀ = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro c hc
    let lam : Fin m → ℝ := fun j ↦ if hj : j ∈ F then c ⟨j, hj⟩ else 0
    have hsum : ∑ j : Fin m, lam j • ∇ (fun y' ↦ P.lowerIneq x y' j) y = 0 := by
      have heq : A₀ c = ∑ j ∈ F, lam j • ∇ (fun y' ↦ P.lowerIneq x y' j) y :=
        Finset.sum_bij (fun (i : F) _ ↦ i.1) (fun i _ ↦ i.2) (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun j hj ↦ ⟨⟨j, hj⟩, Finset.mem_univ _, rfl⟩) (fun i _ ↦ by simp [lam, i.2])
      rw [← Finset.sum_subset (Finset.subset_univ F) fun j _ hj ↦ by simp [lam, hj], ← heq]
      exact LinearMap.mem_ker.mp hc
    ext i; simpa [lam, i.2] using (P.lowerLevelNLP_hasLICQ_iff x y).mp hlicq lam
      (fun j hj ↦ by simp [lam, F, hj]) hsum i.1
  obtain ⟨L₀, hL₀⟩ := LinearMap.exists_leftInverse_of_injective A₀ hker
  exact ⟨L₀.toContinuousLinearMap, fun c ↦ LinearMap.congr_fun hL₀ c⟩

private lemma memCritConeKKT (P : BilevelProblem d l m p q) {x : Euc d} {y : Euc l} {u : Euc m}
    (hkkt : P.IsLowerKKT x y u) {dy : Euc l} :
    dy ∈ P.criticalCone x y ↔
      (∀ i : Fin m, 0 < u i → inner ℝ (∇ (fun y' ↦ P.lowerIneq x y' i) y) dy = 0) ∧
        (∀ i : Fin m, P.lowerIneq x y i = 0 → u i = 0 →
          inner ℝ (∇ (fun y' ↦ P.lowerIneq x y' i) y) dy ≤ 0) := by
  rcases P.isLowerKKT_iff_gradient.mp hkkt with ⟨_, hu, hcompl, hstat⟩
  rw [P.mem_criticalCone_iff]
  have hif : inner ℝ (∇ (P.lowerObj x) y) dy =
      -∑ i : Fin m, u i * inner ℝ (∇ (fun y' ↦ P.lowerIneq x y' i) y) dy := by
    rw [eq_neg_of_add_eq_zero_left hstat, inner_neg_left, sum_inner]
    exact congr_arg Neg.neg (Finset.sum_congr rfl fun i _ ↦ real_inner_smul_left _ _ _)
  refine ⟨fun ⟨hact, _⟩ ↦ ⟨fun i hui ↦ ?_, fun i hgi _ ↦ hact i hgi⟩,
    fun ⟨hpe, hbi⟩ ↦ ⟨fun i hgi ↦ ?_, ?_⟩⟩
  · have hnp : ∀ j ∈ Finset.univ,
        0 ≤ -(u j * inner ℝ (∇ (fun y' ↦ P.lowerIneq x y' j) y) dy) := fun j _ ↦
      neg_nonneg.mpr <| if hgj : P.lowerIneq x y j = 0 then
        mul_nonpos_of_nonneg_of_nonpos (hu j) (hact j hgj)
      else by simp [(mul_eq_zero.mp (hcompl j)).resolve_right hgj]
    have h0 : ∑ j : Fin m, -(u j * inner ℝ (∇ (fun y' ↦ P.lowerIneq x y' j) y) dy) = 0 := by
      have hnn := Finset.sum_nonneg hnp; rw [Finset.sum_neg_distrib] at hnn ⊢; linarith
    have hi0 := (Finset.sum_eq_zero_iff_of_nonneg hnp).mp h0 i (Finset.mem_univ i)
    exact (mul_eq_zero.mp (by linarith)).resolve_left hui.ne'
  · exact (hu i).eq_or_lt.elim (fun h0 ↦ hbi i hgi h0.symm) (fun hp ↦ by rw [hpe i hp])
  · rw [hif, Finset.sum_eq_zero fun i _ ↦ (hu i).eq_or_lt.elim
      (fun h0 ↦ by simp [← h0]) (fun hp ↦ by rw [hpe i hp, mul_zero]), neg_zero]

/-- Characterization of the affine hull of the critical cone $C_x(y)$ under KKT and LICQ:
$\mathrm{aff}\, C_x(y) = \{d_y \in \mathbb{R}^l : \langle \nabla_y g_i(x, y), d_y \rangle = 0
\text{ for all } i \text{ with } u_i > 0\}$. -/
theorem affineSpan_criticalCone_eq (P : BilevelProblem d l m p q)
    {x : EuclideanSpace ℝ (Fin d)} {y : EuclideanSpace ℝ (Fin l)}
    {u : EuclideanSpace ℝ (Fin m)}
    (hkkt : P.IsLowerKKT x y u) (hlicq : (P.lowerLevelNLP x).HasLICQ y) :
    (affineSpan ℝ (P.criticalCone x y) : Set (EuclideanSpace ℝ (Fin l))) =
      {dy | ∀ i : Fin m, 0 < u i → inner ℝ (∇ (fun y' ↦ P.lowerIneq x y' i) y) dy = 0} := by
  classical
  rcases P.isLowerKKT_iff_gradient.mp hkkt with ⟨_, _, hcompl, _⟩
  let S : Submodule ℝ (Euc l) :=
    { carrier := {dy | ∀ i : Fin m, 0 < u i → inner ℝ (∇ (fun y' ↦ P.lowerIneq x y' i) y) dy = 0}
      add_mem' := fun {a b} ha hb i hi ↦ by
        change inner ℝ _ (a + b) = 0; rw [inner_add_right, ha i hi, hb i hi, add_zero]
      zero_mem' := fun _ _ ↦ inner_zero_right _
      smul_mem' := fun c {a} ha i hi ↦ by
        change inner ℝ _ (c • a) = 0; rw [real_inner_smul_right, ha i hi, mul_zero] }
  refine Set.Subset.antisymm (SetLike.coe_subset_coe.mpr (affineSpan_le.mpr
    (show P.criticalCone x y ⊆ S.toAffineSubspace from
      fun dy hdy ↦ ((P.memCritConeKKT hkkt).mp hdy).1))) fun dy hdy ↦ ?_
  obtain ⟨L, hL⟩ := P.activeLeftInv hlicq
  let F : Finset (Fin m) := Finset.univ.filter fun i ↦ P.lowerIneq x y i = 0
  let d₀ : Euc l := (InnerProductSpace.toDual ℝ (Euc l)).symm
    (∑ j : F, (if 0 < u j.1 then (0 : ℝ) else -1) • (ContinuousLinearMap.proj j).comp L)
  have hd₀ : ∀ i : Fin m, P.lowerIneq x y i = 0 →
      inner ℝ (∇ (fun y' ↦ P.lowerIneq x y' i) y) d₀ = if 0 < u i then 0 else -1 := fun i hi ↦ by
    let i₀ : F := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    have hsum1 : ∇ (fun y' ↦ P.lowerIneq x y' i) y = ∑ k : F,
        (Pi.single i₀ (1 : ℝ) : F → ℝ) k • ∇ (fun y' ↦ P.lowerIneq x y' k.1) y := by
      rw [Finset.sum_eq_single i₀ (fun _ _ hk ↦ by simp [hk]) (by simp)]; simp [i₀]
    rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
    simp only [sum_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply]
    rw [hsum1, hL (Pi.single i₀ 1), Finset.sum_eq_single i₀ (fun _ _ hk ↦ by simp [hk]) (by simp)]
    simp [i₀]
  let M : ℝ := 1 + ∑ i : Fin m, |inner ℝ (∇ (fun y' ↦ P.lowerIneq x y' i) y) dy|
  have hM : 0 < M := by
    linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦
      abs_nonneg (inner ℝ (∇ (fun y' ↦ P.lowerIneq x y' i) y) dy)]
  have hMd₀ : M • d₀ ∈ P.criticalCone x y := (P.memCritConeKKT hkkt).mpr
    ⟨fun i hui ↦ by
      rw [real_inner_smul_right, hd₀ i ((mul_eq_zero.mp (hcompl i)).resolve_left hui.ne')]
      simp [hui],
     fun i hgi hui0 ↦ by rw [real_inner_smul_right, hd₀ i hgi]; simp [hui0]; linarith⟩
  have hadd : dy + M • d₀ ∈ P.criticalCone x y := (P.memCritConeKKT hkkt).mpr
    ⟨fun i hui ↦ by
      rw [inner_add_right, real_inner_smul_right, hdy i hui,
        hd₀ i ((mul_eq_zero.mp (hcompl i)).resolve_left hui.ne')]; simp [hui],
     fun i hgi hui0 ↦ by
      have habs : inner ℝ (∇ (fun y' ↦ P.lowerIneq x y' i) y) dy ≤
          ∑ j : Fin m, |inner ℝ (∇ (fun y' ↦ P.lowerIneq x y' j) y) dy| :=
        (le_abs_self _).trans (Finset.single_le_sum (f := fun j ↦
          |inner ℝ (∇ (fun y' ↦ P.lowerIneq x y' j) y) dy|) (fun _ _ ↦ abs_nonneg _)
          (Finset.mem_univ i))
      rw [inner_add_right, real_inner_smul_right, hd₀ i hgi,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr (by linarith)))]; dsimp [M]; linarith⟩
  simpa using AffineSubspace.vadd_mem_of_mem_direction
    (AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ hadd) (subset_affineSpan ℝ _ hMd₀))
    (subset_affineSpan ℝ _ (P.zero_mem_criticalCone x y))

private lemma fdToLp {D A B : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    {f : D → A} {g : D → B} {df : D →L[ℝ] A} {dg : D →L[ℝ] B} {x : D}
    (hf : HasFDerivAt f df x) (hg : HasFDerivAt g dg x) :
    HasFDerivAt (fun x' ↦ WithLp.toLp 2 (f x', g x')) (colCLM df dg) x :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ A B).symm.hasFDerivAt.comp x (hf.prodMk hg)).congr_fderiv
    (ContinuousLinearMap.ext fun _ ↦ by simp)

private lemma fdCompToLp {D A B C : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
    {Φ : WithLp 2 (A × B) → C} {f : D → A} {g : D → B} {df : D →L[ℝ] A} {dg : D →L[ℝ] B} {x : D}
    (hΦ : DifferentiableAt ℝ Φ (WithLp.toLp 2 (f x, g x)))
    (hf : HasFDerivAt f df x) (hg : HasFDerivAt g dg x) :
    HasFDerivAt (fun x' ↦ Φ (WithLp.toLp 2 (f x', g x')))
      ((fderiv ℝ (fun a' ↦ Φ (WithLp.toLp 2 (a', g x))) (f x)).comp df +
        (fderiv ℝ (fun b' ↦ Φ (WithLp.toLp 2 (f x, b'))) (g x)).comp dg) x := by
  have h1 : fderiv ℝ (fun a' ↦ Φ (WithLp.toLp 2 (a', g x))) (f x) =
      (fderiv ℝ Φ (WithLp.toLp 2 (f x, g x))).comp (colCLM (.id ℝ A) 0) :=
    (hΦ.hasFDerivAt.comp (f x)
      (fdToLp (hasFDerivAt_id (f x)) (hasFDerivAt_const (g x) (f x)))).fderiv
  have h2 : fderiv ℝ (fun b' ↦ Φ (WithLp.toLp 2 (f x, b'))) (g x) =
      (fderiv ℝ Φ (WithLp.toLp 2 (f x, g x))).comp (colCLM 0 (.id ℝ B)) :=
    (hΦ.hasFDerivAt.comp (g x)
      (fdToLp (hasFDerivAt_const (f x) (g x)) (hasFDerivAt_id (g x)))).fderiv
  have heq : (fderiv ℝ Φ (WithLp.toLp 2 (f x, g x))).comp (colCLM df dg) =
      (fderiv ℝ (fun a' ↦ Φ (WithLp.toLp 2 (a', g x))) (f x)).comp df +
        (fderiv ℝ (fun b' ↦ Φ (WithLp.toLp 2 (f x, b'))) (g x)).comp dg := by
    rw [h1, h2]; refine ContinuousLinearMap.ext fun dx ↦ ?_
    simp only [add_apply, ContinuousLinearMap.comp_apply, ← map_add]
    exact congr_arg _ (lpInj (by simp) (by simp))
  exact heq ▸ hΦ.hasFDerivAt.comp x (fdToLp hf hg)

private lemma cdSlice {A B C : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
    {Φ : WithLp 2 (A × B) → C} (hΦ : ContDiff ℝ 2 Φ) :
    ContDiff ℝ 1 (fun ab : WithLp 2 (A × B) ↦
      fderiv ℝ (fun b' ↦ Φ (WithLp.toLp 2 (ab.ofLp.1, b'))) ab.ofLp.2) ∧
    ContDiff ℝ 1 (fun ab : WithLp 2 (A × B) ↦
      fderiv ℝ (fun a' ↦ Φ (WithLp.toLp 2 (a', ab.ofLp.2))) ab.ofLp.1) := by
  let hy := (compL ℝ B (WithLp 2 (A × B)) C).flip (colCLM 0 (.id ℝ B))
  let hx := (compL ℝ A (WithLp 2 (A × B)) C).flip (colCLM (.id ℝ A) 0)
  have h1 : (fun ab : WithLp 2 (A × B) ↦
      fderiv ℝ (fun b' ↦ Φ (WithLp.toLp 2 (ab.ofLp.1, b'))) ab.ofLp.2) = ⇑hy ∘ fderiv ℝ Φ :=
    funext fun ab ↦ ((hΦ.differentiable (by norm_num) ab).hasFDerivAt.comp ab.ofLp.2
      (fdToLp (hasFDerivAt_const ab.ofLp.1 ab.ofLp.2) (hasFDerivAt_id ab.ofLp.2))).fderiv
  have h2 : (fun ab : WithLp 2 (A × B) ↦
      fderiv ℝ (fun a' ↦ Φ (WithLp.toLp 2 (a', ab.ofLp.2))) ab.ofLp.1) = ⇑hx ∘ fderiv ℝ Φ :=
    funext fun ab ↦ ((hΦ.differentiable (by norm_num) ab).hasFDerivAt.comp ab.ofLp.1
      (fdToLp (hasFDerivAt_id ab.ofLp.1) (hasFDerivAt_const ab.ofLp.2 ab.ofLp.1))).fderiv
  exact ⟨h1 ▸ hy.contDiff.comp (hΦ.fderiv_right (m := 1) (by norm_num)),
    h2 ▸ hx.contDiff.comp (hΦ.fderiv_right (m := 1) (by norm_num))⟩

private lemma adjIneqY (P : BilevelProblem d l m p q) {x : Euc d} {y : Euc l}
    (hg : DifferentiableAt ℝ (P.lowerIneq x) y) (du : Euc m) :
    (fderiv ℝ (P.lowerIneq x) y).adjoint du =
      ∑ i : Fin m, du i • ∇ (fun y' ↦ P.lowerIneq x y' i) y := by
  refine ext_inner_right ℝ fun z ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, sum_inner, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi := (ep i).hasFDerivAt.comp y hg.hasFDerivAt
  rw [real_inner_smul_left, inner_gradient_left]; simp only [RCLike.inner_apply, conj_trivial]
  have hfi := congr_arg (fun T : Euc l →L[ℝ] ℝ ↦ T z) hi.fderiv
  change (fderiv ℝ (fun y' ↦ P.lowerIneq x y' i) y) z = ((fderiv ℝ (P.lowerIneq x) y) z) i at hfi
  rw [hfi, mul_comm]

private noncomputable def fstT (d l m : ℕ) : Tot d l m →L[ℝ] Euc d := WithLp.fstL 2 ℝ _ _
private noncomputable def yOfT (d l m : ℕ) : Tot d l m →L[ℝ] Euc l :=
  (WithLp.fstL 2 ℝ _ _).comp (WithLp.sndL 2 ℝ _ _)
private noncomputable def uOfT (d l m : ℕ) : Tot d l m →L[ℝ] Euc m :=
  (WithLp.sndL 2 ℝ _ _).comp (WithLp.sndL 2 ℝ _ _)
private noncomputable def totXY (d l m : ℕ) : Tot d l m →L[ℝ] WithLp 2 (Euc d × Euc l) :=
  colCLM (fstT d l m) (yOfT d l m)
private noncomputable def embX (d l m : ℕ) : Euc d →L[ℝ] Tot d l m := colCLM (.id ℝ _) 0
private noncomputable def embY (d l m : ℕ) : Euc l →L[ℝ] Tot d l m := colCLM 0 (colCLM (.id ℝ _) 0)
private noncomputable def embU (d l m : ℕ) : Euc m →L[ℝ] Tot d l m := colCLM 0 (colCLM 0 (.id ℝ _))

@[simp] private lemma fstT_apply (z : Tot d l m) : fstT d l m z = z.ofLp.1 := rfl
@[simp] private lemma yOfT_apply (z : Tot d l m) : yOfT d l m z = z.ofLp.2.ofLp.1 := rfl
@[simp] private lemma uOfT_apply (z : Tot d l m) : uOfT d l m z = z.ofLp.2.ofLp.2 := rfl
@[simp] private lemma totXY_apply (z : Tot d l m) :
    totXY d l m z = WithLp.toLp 2 (z.ofLp.1, z.ofLp.2.ofLp.1) := by simp [totXY]
@[simp] private lemma embX_apply (v : Euc d) :
    embX d l m v = WithLp.toLp 2 (v, (0 : Sol l m)) := by simp [embX]
@[simp] private lemma embY_apply (v : Euc l) :
    embY d l m v = WithLp.toLp 2 (0, WithLp.toLp 2 (v, 0)) := by simp [embY]
@[simp] private lemma embU_apply (v : Euc m) :
    embU d l m v = WithLp.toLp 2 (0, WithLp.toLp 2 (0, v)) := by simp [embU]

private noncomputable def psi1 (P : BilevelProblem d l m p q) (z : Tot d l m) : Euc l :=
  ∇ (P.lowerObj z.ofLp.1) z.ofLp.2.ofLp.1 +
    ∑ i : Fin m, z.ofLp.2.ofLp.2 i • ∇ (fun y' ↦ P.lowerIneq z.ofLp.1 y' i) z.ofLp.2.ofLp.1

private lemma cdGrads (P : BilevelProblem d l m p q) (hs : P.HasStandingSmoothness) :
    ContDiff ℝ 1 (fun xy : WithLp 2 (Euc d × Euc l) ↦ ∇ (P.lowerObj xy.ofLp.1) xy.ofLp.2) ∧
    ∀ i : Fin m, ContDiff ℝ 1 (fun xy : WithLp 2 (Euc d × Euc l) ↦
      ∇ (fun y' ↦ P.lowerIneq xy.ofLp.1 y' i) xy.ofLp.2) :=
  ⟨(InnerProductSpace.toDual ℝ (Euc l)).symm.toLinearIsometry.contDiff.comp
    (cdSlice (P.hasStandingSmoothness_def ▸ hs).2.2.2.1).1,
   fun i ↦ (InnerProductSpace.toDual ℝ (Euc l)).symm.toLinearIsometry.contDiff.comp
    (cdSlice ((ep i).contDiff.comp (P.hasStandingSmoothness_def ▸ hs).2.2.2.2)).1⟩

private lemma diffAtIneqY (P : BilevelProblem d l m p q) (hs : P.HasStandingSmoothness)
    (x : Euc d) (y : Euc l) : DifferentiableAt ℝ (P.lowerIneq x) y := by
  have h1 : HasFDerivAt (fun xy : WithLp 2 (Euc d × Euc l) ↦ P.lowerIneq xy.ofLp.1 xy.ofLp.2)
      (fderiv ℝ (fun xy : WithLp 2 (Euc d × Euc l) ↦ P.lowerIneq xy.ofLp.1 xy.ofLp.2)
        (WithLp.toLp 2 (x, y))) (WithLp.toLp 2 (x, y)) :=
    ((P.hasStandingSmoothness_def ▸ hs).2.2.2.2.differentiable (by norm_num) _).hasFDerivAt
  exact (h1.comp y (fdToLp (hasFDerivAt_const x y) (hasFDerivAt_id y))).differentiableAt

private lemma fdPsi1 (P : BilevelProblem d l m p q) (hs : P.HasStandingSmoothness)
    (z : Tot d l m) :
    HasFDerivAt P.psi1
      ((P.lowerLagrangianHessianXY z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2).comp (fstT d l m) +
        (P.lowerLagrangianHessianYY z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2).comp (yOfT d l m) +
        (fderiv ℝ (P.lowerIneq z.ofLp.1) z.ofLp.2.ofLp.1).adjoint.comp (uOfT d l m)) z := by
  let x := z.ofLp.1; let y := z.ofLp.2.ofLp.1; let u := z.ofLp.2.ofLp.2
  have hg := P.diffAtIneqY hs x y; rcases P.cdGrads hs with ⟨hgf_cd, hgi_cd⟩
  have hf := fdCompToLp (hgf_cd.differentiable one_ne_zero (WithLp.toLp 2 (x, y)))
    (fstT d l m).hasFDerivAt (yOfT d l m).hasFDerivAt
  have hgi : ∀ i ∈ Finset.univ, HasFDerivAt
      (fun z' : Tot d l m ↦ z'.ofLp.2.ofLp.2 i •
        ∇ (fun y' ↦ P.lowerIneq z'.ofLp.1 y' i) z'.ofLp.2.ofLp.1)
      (u i • ((fderiv ℝ (fun x' ↦ ∇ (fun w ↦ P.lowerIneq x' w i) y) x).comp (fstT d l m) +
          (fderiv ℝ (fun y' ↦ ∇ (fun w ↦ P.lowerIneq x w i) y') y).comp (yOfT d l m)) +
        ((ep i).comp (uOfT d l m)).smulRight (∇ (fun y' ↦ P.lowerIneq x y' i) y)) z := fun i _ ↦
    (((ep i).comp (uOfT d l m)).hasFDerivAt).smul
      (fdCompToLp ((hgi_cd i).differentiable one_ne_zero (WithLp.toLp 2 (x, y)))
        (fstT d l m).hasFDerivAt (yOfT d l m).hasFDerivAt)
  refine (hf.add (HasFDerivAt.fun_sum hgi)).congr_fderiv (ContinuousLinearMap.ext fun dz ↦ ?_)
  simp only [add_apply, ContinuousLinearMap.comp_apply, sum_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, P.lowerLagrangianHessianXY_apply,
    P.lowerLagrangianHessianYY_apply, EuclideanSpace.coe_proj, Finset.sum_add_distrib, fstT_apply,
    yOfT_apply, uOfT_apply, smul_add]
  dsimp only [x, y, u]; rw [P.adjIneqY hg]; abel

private lemma cdPsi1 (P : BilevelProblem d l m p q) (hs : P.HasStandingSmoothness) :
    ContDiff ℝ 1 P.psi1 := by
  rcases P.cdGrads hs with ⟨hgf_cd, hgi_cd⟩
  have hxy : (fun z : Tot d l m ↦ WithLp.toLp 2 (z.ofLp.1, z.ofLp.2.ofLp.1)) = ⇑(totXY d l m) :=
    funext fun _ ↦ by simp
  exact (hgf_cd.comp (hxy ▸ (totXY d l m).contDiff)).add (ContDiff.sum (s := Finset.univ)
    (f := fun (i : Fin m) (z : Tot d l m) ↦
      z.ofLp.2.ofLp.2 i • ∇ (fun y' ↦ P.lowerIneq z.ofLp.1 y' i) z.ofLp.2.ofLp.1)
    fun i _ ↦ (((ep i).comp (uOfT d l m)).contDiff).smul
      ((hgi_cd i).comp (hxy ▸ (totXY d l m).contDiff)))

private lemma contHessOps (P : BilevelProblem d l m p q) (hs : P.HasStandingSmoothness) :
    Continuous (fun p : (Euc d × Euc l) × Euc m ↦ P.lowerLagrangianHessianYY p.1.1 p.1.2 p.2) ∧
    Continuous (fun p : ((Euc d × Euc l) × Euc m) × (Euc m →L[ℝ] Euc m) ↦
      P.kktOperatorA p.1.1.1 p.1.1.2 p.1.2 p.2) ∧
    Continuous (fun p : ((Euc d × Euc l) × Euc m) × (Euc m →L[ℝ] Euc m) ↦
      P.kktOperatorRhs p.1.1.1 p.1.1.2 p.1.2 p.2) := by
  have hpsi := (P.cdPsi1 hs).continuous_fderiv one_ne_zero
  let toT3 : (Euc d × Euc l) × Euc m → Tot d l m :=
    fun p ↦ WithLp.toLp 2 (p.1.1, WithLp.toLp 2 (p.1.2, p.2))
  have htoT3 : Continuous toT3 := (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.continuous.comp
    ((continuous_fst.comp continuous_fst).prodMk
      ((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.continuous.comp
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))
  have hYY : Continuous (fun p : (Euc d × Euc l) × Euc m ↦
      P.lowerLagrangianHessianYY p.1.1 p.1.2 p.2) :=
    (((compL ℝ _ _ _).flip (embY d l m)).continuous.comp (hpsi.comp htoT3)).congr fun p ↦ by
      change (fderiv ℝ P.psi1 (toT3 p)).comp _ = _; rw [(P.fdPsi1 hs (toT3 p)).fderiv]
      exact ContinuousLinearMap.ext fun _ ↦ by simp [toT3]
  have hXY : Continuous (fun p : ((Euc d × Euc l) × Euc m) × (Euc m →L[ℝ] Euc m) ↦
      P.lowerLagrangianHessianXY p.1.1.1 p.1.1.2 p.1.2) :=
    (((compL ℝ _ _ _).flip (embX d l m)).continuous.comp
      (hpsi.comp (htoT3.comp continuous_fst))).congr fun p ↦ by
        change (fderiv ℝ P.psi1 (toT3 p.1)).comp _ = _; rw [(P.fdPsi1 hs (toT3 p.1)).fderiv]
        exact ContinuousLinearMap.ext fun _ ↦ by simp [toT3]
  let hg2 := (P.hasStandingSmoothness_def ▸ hs).2.2.2.2
  have hxy : Continuous (fun p : ((Euc d × Euc l) × Euc m) × (Euc m →L[ℝ] Euc m) ↦
      WithLp.toLp 2 (p.1.1.1, p.1.1.2)) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.continuous.comp
      (continuous_fst.comp continuous_fst)
  have hfgy := (cdSlice hg2).1.continuous.comp hxy; have hfgx := (cdSlice hg2).2.continuous.comp hxy
  let B : (((Euc l →L[ℝ] Euc l) × (Euc m →L[ℝ] Euc l)) ×
      ((Euc l →L[ℝ] Euc m) × (Euc m →L[ℝ] Euc m))) →ₗ[ℝ] (Sol l m →L[ℝ] Sol l m) :=
    { toFun := fun q ↦ blockCLM q.1.1 q.1.2 q.2.1 q.2.2
      map_add' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ lpInj (by simp; abel) (by simp; abel)
      map_smul' := fun _ _ ↦
        ContinuousLinearMap.ext fun _ ↦ lpInj (by simp [smul_add]) (by simp [smul_add]) }
  let C : ((Euc d →L[ℝ] Euc l) × (Euc d →L[ℝ] Euc m)) →ₗ[ℝ] (Euc d →L[ℝ] Sol l m) :=
    { toFun := fun q ↦ colCLM q.1 q.2
      map_add' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ lpInj (by simp) (by simp)
      map_smul' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ lpInj (by simp) (by simp) }
  refine ⟨hYY, (B.continuous_of_finiteDimensional.comp
    (((hYY.comp continuous_fst).prodMk (adjoint.continuous.comp hfgy)).prodMk
      ((((compL ℝ (Euc l) (Euc m) (Euc m)).continuous₂).comp₂
        (continuous_snd.sub continuous_const) hfgy).prodMk continuous_snd))).congr
      fun p ↦ (P.kktOperatorA_def p.1.1.1 p.1.1.2 p.1.2 p.2).symm,
    (C.continuous_of_finiteDimensional.comp
      ((hXY.prodMk (((compL ℝ (Euc d) (Euc m) (Euc m)).continuous₂).comp₂
        (continuous_snd.sub continuous_const) hfgx)))).congr
      fun p ↦ (P.kktOperatorRhs_def p.1.1.1 p.1.1.2 p.1.2 p.2).symm⟩

/-- Nonsingularity of the implicit sensitivity operator $\mathcal{A}(x, W)$ for all
$W \in \partial_C \Pi_{\mathbb{R}_-^m}(u + g(x, y))$ under lower-level KKT and strong
regularity. -/
theorem bijective_kktOperatorA (P : BilevelProblem d l m p q)
    {x : EuclideanSpace ℝ (Fin d)} {y : EuclideanSpace ℝ (Fin l)}
    {u : EuclideanSpace ℝ (Fin m)}
    {W : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (hsmooth : P.HasStandingSmoothness)
    (hkkt : P.IsLowerKKT x y u) (hsr : P.HasLowerStrongRegularity x y u)
    (hW : W ∈ VariationalAnalysis.clarkeJacobian (negOrthantProj m) (u + P.lowerIneq x y)) :
    Function.Bijective (P.kktOperatorA x y u W) := by
  have hg := P.diffAtIneqY hsmooth x y
  rcases P.hasLowerStrongRegularity_iff.mp hsr with ⟨hlicq, hssosc⟩
  have hinj : Function.Injective (P.kktOperatorA x y u W).toLinearMap := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro v hv
    have hv0 := P.kktOperatorA_apply x y u W v ▸ LinearMap.mem_ker.mp hv
    let dy := v.ofLp.1; let du := v.ofLp.2
    have hrow1 : P.lowerLagrangianHessianYY x y u dy +
        (fderiv ℝ (P.lowerIneq x) y).adjoint du = 0 := by
      simpa [dy, du] using congr_arg (fun z : Sol l m ↦ z.ofLp.1) hv0
    have hrow2 : (W - ContinuousLinearMap.id ℝ (Euc m)) (fderiv ℝ (P.lowerIneq x) y dy) +
        W du = 0 := by
      simpa [dy, du] using congr_arg (fun z : Sol l m ↦ z.ofLp.2) hv0
    rcases mem_clarkeJacobian_negOrthantProj_iff.mp hW with ⟨w, rfl, hw_pos, hw_neg, hw_zero⟩
    rcases P.isLowerKKT_iff_gradient.mp hkkt with ⟨hg_le, hu_nn, hcompl, _⟩
    have hc2 : ∀ i : Fin m,
        (w i - 1) * inner ℝ (∇ (fun y' ↦ P.lowerIneq x y' i) y) dy + w i * du i = 0 := fun i ↦ by
      have hi := congr_arg (fun z : Euc m ↦ z i) hrow2
      have hfi : fderiv ℝ (P.lowerIneq x) y dy i =
          inner ℝ (∇ (fun y' ↦ P.lowerIneq x y' i) y) dy := by
        rw [inner_gradient_left]
        exact (congr_arg (· dy) ((ep i).hasFDerivAt.comp y hg.hasFDerivAt).fderiv).symm
      simp only [PiLp.add_apply, sub_apply, ContinuousLinearMap.id_apply, PiLp.sub_apply,
        diagEuclideanCLM_apply, PiLp.zero_apply] at hi
      rw [hfi] at hi; linarith
    have hact_s : ∀ i : Fin m, 0 < u i → inner ℝ (∇ (fun y' ↦ P.lowerIneq x y' i) y) dy = 0 :=
      fun i hui ↦ by
        have hc := hc2 i
        rw [hw_pos i (by simp [(mul_eq_zero.mp (hcompl i)).resolve_left hui.ne', hui])] at hc
        linarith
    have hinact : ∀ i : Fin m, P.lowerIneq x y i ≠ 0 → du i = 0 := fun i hgi ↦ by
      have hc := hc2 i
      rw [hw_neg i (by simp [(mul_eq_zero.mp (hcompl i)).resolve_right hgi,
        lt_of_le_of_ne (hg_le i) hgi])] at hc
      linarith
    have hprod_nn : ∀ i : Fin m, 0 ≤ du i * inner ℝ (∇ (fun y' ↦ P.lowerIneq x y' i) y) dy :=
      fun i ↦ by
        by_cases hgi : P.lowerIneq x y i = 0
        · rcases (hu_nn i).eq_or_lt with hui0 | hui_pos
          · have hwi := hw_zero i (by simp [← hui0, hgi])
            by_cases hwi0 : w i = 0
            · have hc := hc2 i; rw [hwi0] at hc
              rw [show inner ℝ (∇ (fun y' ↦ P.lowerIneq x y' i) y) dy = 0 by linarith, mul_zero]
            · have hw_p : 0 < w i := lt_of_le_of_ne hwi.1 (Ne.symm hwi0)
              have hdu : du i =
                  ((1 - w i) / w i) * inner ℝ (∇ (fun y' ↦ P.lowerIneq x y' i) y) dy := by
                have hc := hc2 i; field_simp [hw_p.ne']; linarith
              rw [hdu, mul_assoc]
              exact mul_nonneg (div_nonneg (sub_nonneg.mpr hwi.2) hw_p.le) (mul_self_nonneg _)
          · rw [hact_s i hui_pos, mul_zero]
        · rw [hinact i hgi, zero_mul]
    have hdy0 : dy = 0 := by
      by_contra hdy_ne
      have hH_pos := hssosc dy ((P.affineSpan_criticalCone_eq hkkt hlicq).symm ▸ hact_s) hdy_ne
      have h0 := congr_arg (fun z ↦ inner ℝ z dy) hrow1
      rw [inner_zero_left, inner_add_left, P.adjIneqY hg du, sum_inner] at h0
      have hpair : inner ℝ (P.lowerLagrangianHessianYY x y u dy) dy +
          ∑ i : Fin m, du i * inner ℝ (∇ (fun y' ↦ P.lowerIneq x y' i) y) dy = 0 := by
        convert h0 using 2; exact Finset.sum_congr rfl fun i _ ↦ (real_inner_smul_left _ _ _).symm
      linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ hprod_nn i]
    have hadj0 : ∑ i : Fin m, du i • ∇ (fun y' ↦ P.lowerIneq x y' i) y = 0 := by
      rw [← P.adjIneqY hg du]; simpa [hdy0] using hrow1
    exact lpInj hdy0 (by ext i; exact (P.lowerLevelNLP_hasLICQ_iff x y).mp hlicq du hinact hadj0 i)
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- Local uniform inverse-norm bound for $\mathcal{A}(x, \mathrm{diag}(w))$ near a strongly
regular KKT triple $(\bar{x}, \bar{y}, \bar{u})$ over all diagonal weights $w \in [0, 1]^m$
satisfying $w_i = 0$ on $\bar{u}_i > 0$ and $w_i = 1$ on $g_i(\bar{x}, \bar{y}) < 0$. -/
theorem exists_uniform_bound_kktOperatorA_inv (P : BilevelProblem d l m p q)
    {xBar : EuclideanSpace ℝ (Fin d)} {yBar : EuclideanSpace ℝ (Fin l)}
    {uBar : EuclideanSpace ℝ (Fin m)} (hsmooth : P.HasStandingSmoothness)
    (hkkt : P.IsLowerKKT xBar yBar uBar) (hsr : P.HasLowerStrongRegularity xBar yBar uBar) :
    ∃ δ₁ > (0 : ℝ), ∃ μ₁ > (0 : ℝ),
      ∀ (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l))
        (u : EuclideanSpace ℝ (Fin m)) (w : Fin m → ℝ),
        x ∈ Metric.ball xBar δ₁ →
        WithLp.toLp 2 (y, u) ∈ Metric.ball (WithLp.toLp 2 (yBar, uBar)) δ₁ →
        (∀ i : Fin m, w i ∈ Set.Icc (0 : ℝ) 1) →
        (∀ i : Fin m, 0 < uBar i → w i = 0) →
        (∀ i : Fin m, P.lowerIneq xBar yBar i < 0 → w i = 1) →
        HasBoundedInverseCLM (P.kktOperatorA x y u (diagEuclideanCLM w)) μ₁ := by
  classical
  by_contra hcontra; push Not at hcontra
  choose xs ys us ws hxs hys hw_icc hw_pos hw_neg hnot using fun k : ℕ ↦
    hcontra ((1 : ℝ) / ((k : ℝ) + 1)) (by positivity) ((k : ℝ) + 1) (by positivity)
  let KW : Set (Fin m → ℝ) := Set.univ.pi fun i ↦ Set.Icc (0 : ℝ) 1 ∩
    (if 0 < uBar i then {0} else Set.univ) ∩ (if P.lowerIneq xBar yBar i < 0 then {1} else Set.univ)
  have hKW : IsCompact KW := isCompact_univ_pi fun i ↦ (isCompact_Icc.inter_right
    (by split_ifs <;> [exact isClosed_singleton; exact isClosed_univ])).inter_right
      (by split_ifs <;> [exact isClosed_singleton; exact isClosed_univ])
  obtain ⟨wBar, hwBar, φ, hφ, hw_t⟩ := hKW.tendsto_subseq fun k i _ ↦
    ⟨⟨hw_icc k i, by split_ifs with h <;> [exact hw_pos k i h; trivial]⟩,
      by split_ifs with h <;> [exact hw_neg k i h; trivial]⟩
  rcases P.isLowerKKT_iff_gradient.mp hkkt with ⟨hg_le, hu_nn, _, _⟩
  have hwBar_c : diagEuclideanCLM wBar ∈
      clarkeJacobian (negOrthantProj m) (uBar + P.lowerIneq xBar yBar) :=
    mem_clarkeJacobian_negOrthantProj_iff.mpr ⟨wBar, rfl,
      fun i hi ↦ by
        have h1 := (hwBar i (Set.mem_univ i)).1.2
        have hlt : 0 < uBar i := by
          have := hg_le i; simp only [PiLp.add_apply] at hi; linarith
        simpa [hlt] using h1,
      fun i hi ↦ by
        have h1 := (hwBar i (Set.mem_univ i)).2
        have hlt : P.lowerIneq xBar yBar i < 0 := by
          have := hu_nn i; simp only [PiLp.add_apply] at hi; linarith
        simpa [hlt] using h1,
      fun i _ ↦ (hwBar i (Set.mem_univ i)).1.1⟩
  let u₀ := (toUnitCLE (P.bijective_kktOperatorA hsmooth hkkt hsr hwBar_c)).toUnit
  have hx_t := subseqInv hφ fun k ↦ Metric.mem_ball.mp (hxs k)
  have hyu_t := subseqInv hφ (f := fun k ↦ WithLp.toLp 2 (ys k, us k))
    fun k ↦ Metric.mem_ball.mp (hys k)
  have hT_t := ((P.contHessOps hsmooth).2.1.tendsto
    (((xBar, yBar), uBar), diagEuclideanCLM wBar)).comp
      (((hx_t.prodMk_nhds (((WithLp.fstL 2 ℝ _ _).continuous.tendsto _).comp hyu_t)).prodMk_nhds
        (((WithLp.sndL 2 ℝ _ _).continuous.tendsto _).comp hyu_t)).prodMk_nhds
          (((diagLin m).continuous_of_finiteDimensional.tendsto wBar).comp hw_t))
  have hnorm_t := (continuous_norm.tendsto _).comp
    ((NormedRing.inverse_continuousAt u₀).tendsto.comp hT_t)
  obtain ⟨N, hN⟩ := exists_nat_ge
    (‖Ring.inverse (P.kktOperatorA xBar yBar uBar (diagEuclideanCLM wBar))‖ + 1)
  have hev_big : ∀ᶠ k : ℕ in atTop,
      ‖Ring.inverse (P.kktOperatorA xBar yBar uBar (diagEuclideanCLM wBar))‖ + 1 ≤
        ((φ k : ℕ) : ℝ) + 1 := (Filter.eventually_ge_atTop N).mono fun k hk ↦ by
    linarith [hN, show (N : ℝ) ≤ (φ k : ℝ) from Nat.cast_le.mpr (hk.trans (hφ.id_le k))]
  obtain ⟨k, ⟨uk, huk⟩, hnk, hbk⟩ := ((hT_t.eventually (Units.isOpen.mem_nhds u₀.isUnit)).and
    ((hnorm_t.eventually (gt_mem_nhds (lt_add_one _))).and hev_big)).exists
  refine hnot (φ k) (hasBoundedInverseCLM_iff.mpr ⟨ContinuousLinearEquiv.ofUnit uk, huk, ?_⟩)
  change ‖((ContinuousLinearEquiv.ofUnit uk).symm : Sol l m →L[ℝ] Sol l m)‖ ≤ _
  rw [ofUnitSymm, huk]; exact hnk.le.trans hbk

private lemma isCompactBoundSet (P : BilevelProblem d l m p q) {x : Euc d} {y : Euc l} {u : Euc m}
    (hs : P.HasStandingSmoothness) (hkkt : P.IsLowerKKT x y u)
    (hsr : P.HasLowerStrongRegularity x y u)
    {SW : Set (Euc m →L[ℝ] Euc m)} (hSW : IsCompact SW)
    (hsub : SW ⊆ clarkeJacobian (negOrthantProj m) (u + P.lowerIneq x y)) :
    IsCompact {V | ∃ W ∈ SW, ∃ e : Sol l m ≃L[ℝ] Sol l m,
      e.toContinuousLinearMap = P.kktOperatorA x y u W ∧
        V = -e.symm.toContinuousLinearMap.comp (P.kktOperatorRhs x y u W)} := by
  let F : (Euc m →L[ℝ] Euc m) → (Euc d →L[ℝ] Sol l m) :=
    fun W ↦ -(Ring.inverse (P.kktOperatorA x y u W)).comp (P.kktOperatorRhs x y u W)
  have himg : {V | ∃ W ∈ SW, ∃ e : Sol l m ≃L[ℝ] Sol l m,
      e.toContinuousLinearMap = P.kktOperatorA x y u W ∧
        V = -e.symm.toContinuousLinearMap.comp (P.kktOperatorRhs x y u W)} = F '' SW := by
    ext V; simp only [Set.mem_ofPred, Set.mem_image, F]
    refine ⟨fun ⟨W, hW, e, he, hV⟩ ↦ ⟨W, hW, ?_⟩, fun ⟨W, hW, hV⟩ ↦ ?_⟩
    · rw [hV, cleSymmEqInv, he]
    · let e := toUnitCLE (P.bijective_kktOperatorA hs hkkt hsr (hsub hW))
      refine ⟨W, hW, e, rfl, ?_⟩; rw [← hV, cleSymmEqInv]; rfl
  rw [himg]; refine hSW.image_of_continuousOn fun W hW ↦ ContinuousAt.continuousWithinAt ?_
  have hA := ((P.contHessOps hs).2.1.comp
    ((continuous_const (y := ((x, y), u))).prodMk continuous_id)).continuousAt (x := W)
  have ha := ((P.contHessOps hs).2.2.comp
    ((continuous_const (y := ((x, y), u))).prodMk continuous_id)).continuousAt (x := W)
  let e := toUnitCLE (P.bijective_kktOperatorA hs hkkt hsr (hsub hW))
  have hi := NormedRing.inverse_continuousAt e.toUnit
  rw [show (e.toUnit : Sol l m →L[ℝ] Sol l m) = P.kktOperatorA x y u W from
    ContinuousLinearMap.ext fun _ ↦ rfl] at hi
  exact (((compL ℝ (Euc d) (Sol l m) (Sol l m)).continuous₂.tendsto (_, _)).comp
    ((hi.comp hA).tendsto.prodMk_nhds ha.tendsto)).neg

/-- Compactness of the Clarke upper-bound set $M(x)$ under lower-level KKT and strong
regularity. -/
theorem isCompact_clarkeBoundSet (P : BilevelProblem d l m p q)
    {x : EuclideanSpace ℝ (Fin d)} {y : EuclideanSpace ℝ (Fin l)}
    {u : EuclideanSpace ℝ (Fin m)} (hsmooth : P.HasStandingSmoothness)
    (hkkt : P.IsLowerKKT x y u) (hsr : P.HasLowerStrongRegularity x y u) :
    IsCompact (P.clarkeBoundSet x y u) :=
  P.clarkeBoundSet_def x y u ▸ P.isCompactBoundSet hsmooth hkkt hsr
    (isCompact_clarkeJacobian Filter.univ_mem (lipschitzWith_one_negOrthantProj m).lipschitzOnWith)
    Set.Subset.rfl

/-- Compactness of the Bouligand upper-bound set $M^B(x)$ under lower-level KKT and strong
regularity. -/
theorem isCompact_bouligandBoundSet (P : BilevelProblem d l m p q)
    {x : EuclideanSpace ℝ (Fin d)} {y : EuclideanSpace ℝ (Fin l)}
    {u : EuclideanSpace ℝ (Fin m)} (hsmooth : P.HasStandingSmoothness)
    (hkkt : P.IsLowerKKT x y u) (hsr : P.HasLowerStrongRegularity x y u) :
    IsCompact (P.bouligandBoundSet x y u) :=
  P.bouligandBoundSet_def x y u ▸ P.isCompactBoundSet hsmooth hkkt hsr
    (isCompact_bouligandJacobian Filter.univ_mem
      (lipschitzWith_one_negOrthantProj m).lipschitzOnWith)
    (bouligandJacobian_subset_clarkeJacobian _ _)

/-- Compactness of the primal Clarke upper-bound set $M_y(x)$ under lower-level KKT and strong
regularity. -/
theorem isCompact_clarkePrimalBoundSet (P : BilevelProblem d l m p q)
    {x : EuclideanSpace ℝ (Fin d)} {y : EuclideanSpace ℝ (Fin l)}
    {u : EuclideanSpace ℝ (Fin m)} (hsmooth : P.HasStandingSmoothness)
    (hkkt : P.IsLowerKKT x y u) (hsr : P.HasLowerStrongRegularity x y u) :
    IsCompact (P.clarkePrimalBoundSet x y u) :=
  P.clarkePrimalBoundSet_def x y u ▸ (P.isCompact_clarkeBoundSet hsmooth hkkt hsr).image
    ((compL ℝ (Euc d) (Sol l m) (Euc l) (primalProjCLM (Euc l) (Euc m))).continuous)

/-- Compactness of the primal Bouligand upper-bound set $M_y^B(x)$ under lower-level KKT and
strong regularity. -/
theorem isCompact_bouligandPrimalBoundSet (P : BilevelProblem d l m p q)
    {x : EuclideanSpace ℝ (Fin d)} {y : EuclideanSpace ℝ (Fin l)}
    {u : EuclideanSpace ℝ (Fin m)} (hsmooth : P.HasStandingSmoothness)
    (hkkt : P.IsLowerKKT x y u) (hsr : P.HasLowerStrongRegularity x y u) :
    IsCompact (P.bouligandPrimalBoundSet x y u) :=
  P.bouligandPrimalBoundSet_def x y u ▸ (P.isCompact_bouligandBoundSet hsmooth hkkt hsr).image
    ((compL ℝ (Euc d) (Sol l m) (Euc l) (primalProjCLM (Euc l) (Euc m))).continuous)

end BilevelProblem

end Papers.arxiv_2408_09661
