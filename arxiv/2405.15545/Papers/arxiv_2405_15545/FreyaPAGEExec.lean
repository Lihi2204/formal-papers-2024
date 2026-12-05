module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Tyurin, Kaja Gruntkowska, Peter
   Richtárik, "Freya PAGE: First Optimal Time Complexity for Large-Scale Nonconvex Finite-Sum
   Optimization with Heterogeneous Asynchronous Computations", arXiv:2405.15545,
   https://arxiv.org/abs/2405.15545. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2405_15545/README.md.
-/

public import Papers.arxiv_2405_15545.FreyaPAGE
public import Papers.arxiv_2405_15545.AsyncCollectionTime

/-!
# Coupled Stochastic Execution Traces of Freya PAGE

Coupled probability mass functions over complete `Freya PAGE` execution traces (combining the
initial `ComputeGradient` execution, per-step `Bernoulli(p)` full-gradient vs. batch-difference
coin flips, minibatch draws, and asynchronous worker subroutine executions) and exact marginal
identities for both optimization iterates and wall-clock completion times under standard Lean
axioms.

## Main declarations

* **Product & pair PMFs**: `Papers.arxiv_2405_15545.pairPMF`,
  `Papers.arxiv_2405_15545.bernoulliPMF`, `Papers.arxiv_2405_15545.piFinPMF`,
  `Papers.arxiv_2405_15545.pageTrajGradAvg`, `Papers.arxiv_2405_15545.unifBatchWeight`,
  `Papers.arxiv_2405_15545.niceBatchWeight`.
* **Coupled `Freya PAGE` execution (`ComputeBatchDifference`)**:
  `Papers.arxiv_2405_15545.PageDetDiffTrace`, `Papers.arxiv_2405_15545.freyaPAGEDetDiffPMF`,
  `Papers.arxiv_2405_15545.freyaPAGEDetDiffTimeENN`,
  `Papers.arxiv_2405_15545.freyaPAGEExpectedTimeENN`,
  `Papers.arxiv_2405_15545.freyaPAGEExpectedTime`,
  `Papers.arxiv_2405_15545.freyaPAGEDetDiffGradSq`,
  `Papers.arxiv_2405_15545.freyaPAGEDetDiffGradSq_eq`,
  `Papers.arxiv_2405_15545.freyaPAGEExpectedTimeENN_eq`,
  `Papers.arxiv_2405_15545.toReal_freyaPAGEExpectedTimeENN_eq`,
  `Papers.arxiv_2405_15545.freyaPAGEExpectedTime_eq`.
* **Coupled `Freya PAGE` execution (`ComputeBatchDifferenceAnySampling`)**:
  `Papers.arxiv_2405_15545.PageAnyExecTrace`, `Papers.arxiv_2405_15545.freyaPAGEAnyExecPMF`,
  `Papers.arxiv_2405_15545.freyaPAGEAnyTraceTimeENN`,
  `Papers.arxiv_2405_15545.freyaPAGEAnyExpectedTimeENN`,
  `Papers.arxiv_2405_15545.freyaPAGEAnyExpectedTime`,
  `Papers.arxiv_2405_15545.freyaPAGEAnyGradSq`,
  `Papers.arxiv_2405_15545.freyaPAGEAnyGradSq_eq`,
  `Papers.arxiv_2405_15545.freyaPAGEAnyExpectedTimeENN_eq`,
  `Papers.arxiv_2405_15545.toReal_freyaPAGEAnyExpectedTimeENN_eq`,
  `Papers.arxiv_2405_15545.freyaPAGEAnyExpectedTime_eq`.

## Source correspondence

From `neurips_2024.tex` (`arXiv:2405.15545v1`):
* Algorithm 1: `PageDetDiffTrace`, `freyaPAGEDetDiffPMF`,
  `freyaPAGEDetDiffTimeENN`, `freyaPAGEExpectedTimeENN`, `freyaPAGEExpectedTime`.
* Algorithm 3/7: `PageAnyExecTrace`,
  `freyaPAGEAnyExecPMF`, `freyaPAGEAnyTraceTimeENN`, `freyaPAGEAnyExpectedTimeENN`,
  `freyaPAGEAnyExpectedTime`.

## Formalization Notes

None.
-/

public section

open Finset TauCeti
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2405_15545

section ProductPMF

private lemma sum_ennreal_pmf_eq_one {α : Type*} [Fintype α] (μ : PMF α) :
    ∑ a : α, μ a = 1 :=
  (tsum_eq_sum fun _ h ↦ (h <| Finset.mem_univ _).elim).symm.trans μ.tsum_coe

/-- Independent product probability mass function on `α × β` for finite types. -/
noncomputable def pairPMF {α β : Type*} [Fintype α] [Fintype β] (μ : PMF α) (ν : PMF β) :
    PMF (α × β) :=
  PMF.ofFintype (fun p ↦ μ p.1 * ν p.2) (by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, sum_ennreal_pmf_eq_one, mul_one]
    exact sum_ennreal_pmf_eq_one μ)

@[simp, grind =]
theorem pairPMF_apply {α β : Type*} [Fintype α] [Fintype β] (μ : PMF α) (ν : PMF β)
    (p : α × β) : pairPMF μ ν p = μ p.1 * ν p.2 := by rfl

/-- Bernoulli probability mass function on `Bool` with `true`-probability `p ∈ [0, 1]`. -/
noncomputable def bernoulliPMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b : Bool ↦ ENNReal.ofReal (if b then p else 1 - p)) (by
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true]
    rw [← ENNReal.ofReal_add hp0 (sub_nonneg.2 hp1), add_sub_cancel, ENNReal.ofReal_one])

@[simp, grind =]
theorem bernoulliPMF_apply (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool) :
    bernoulliPMF p hp0 hp1 b = ENNReal.ofReal (if b then p else 1 - p) := by rfl

/-- Independent dependent-product probability mass function over `∀ k : Fin K, β k`. -/
noncomputable def piFinPMF {K : ℕ} {β : Fin K → Type*} [∀ k, Fintype (β k)]
    (μ : ∀ k : Fin K, PMF (β k)) : PMF (∀ k : Fin K, β k) :=
  PMF.ofFintype (fun x ↦ ∏ k : Fin K, μ k (x k)) (by
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun k _ ↦ sum_ennreal_pmf_eq_one (μ k))

@[simp, grind =]
theorem piFinPMF_apply {K : ℕ} {β : Fin K → Type*} [∀ k, Fintype (β k)]
    (μ : ∀ k : Fin K, PMF (β k)) (x : ∀ k : Fin K, β k) :
    piFinPMF μ x = ∏ k : Fin K, μ k (x k) := by rfl

private lemma toReal_piFinPMF : ∀ {K : ℕ} {β : Fin K → Type*} [∀ k, Fintype (β k)]
    (μ : ∀ k : Fin K, PMF (β k)) (x : ∀ k : Fin K, β k),
    (piFinPMF μ x).toReal = ∏ k : Fin K, (μ k (x k)).toReal
  | 0, _, _, _, _ => by simp [piFinPMF]
  | _ + 1, _, _, μ, x => by
    rw [piFinPMF_apply, Fin.prod_univ_succ, ENNReal.toReal_mul, Fin.prod_univ_succ]
    exact congrArg _ (toReal_piFinPMF (fun j ↦ μ j.succ) (fun j ↦ x j.succ))

private lemma sum_pairPMF_add {α β : Type*} [Fintype α] [Fintype β] (μ : PMF α) (ν : PMF β)
    (g : α → ℝ≥0∞) (h : β → ℝ≥0∞) :
    ∑ p : α × β, pairPMF μ ν p * (g p.1 + h p.2) =
      (∑ a : α, μ a * g a) + (∑ b : β, ν b * h b) := by
  rw [Fintype.sum_prod_type]
  have h1 : ∀ a : α, ∑ b : β, μ a * ν b * (g a + h b) =
      μ a * g a + μ a * ∑ b : β, ν b * h b := fun a ↦ by
    simp_rw [mul_add, Finset.sum_add_distrib]
    congr 1
    · rw [show ∑ b : β, μ a * ν b * g a = (μ a * g a) * ∑ b : β, ν b by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
        sum_ennreal_pmf_eq_one, mul_one]
    · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [pairPMF_apply, h1, Finset.sum_add_distrib, ← Finset.sum_mul, sum_ennreal_pmf_eq_one,
    one_mul]

private lemma sum_pairPMF_snd_real {α β : Type*} [Fintype α] [Fintype β] (μ : PMF α) (ν : PMF β)
    (φ : β → ℝ) :
    ∑ p : α × β, (pairPMF μ ν p).toReal * φ p.2 = ∑ b : β, (ν b).toReal * φ b := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have h1 : ∀ a : α, (pairPMF μ ν (a, b)).toReal * φ b = (μ a).toReal * ((ν b).toReal * φ b) :=
    fun a ↦ by rw [pairPMF_apply, ENNReal.toReal_mul, mul_assoc]
  simp_rw [h1, ← Finset.sum_mul, sum_toReal_pmf_eq_one, one_mul]

private lemma sum_piFinPMF_proj : ∀ {K : ℕ} {β : Fin K → Type*} [∀ k, Fintype (β k)]
    (μ : ∀ k : Fin K, PMF (β k)) (k₀ : Fin K) (g : β k₀ → ℝ≥0∞),
    ∑ x : ∀ k : Fin K, β k, piFinPMF μ x * g (x k₀) = ∑ b : β k₀, μ k₀ b * g b
  | 0, _, _, _, k₀, _ => k₀.elim0
  | K + 1, β, _, μ, k₀, g => by
    let e := Fin.consEquiv β
    rw [← Fintype.sum_equiv e _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
    have hprod : ∀ (b : β 0) (x' : ∀ j : Fin K, β j.succ),
        piFinPMF μ (e (b, x')) = μ 0 b * piFinPMF (fun j ↦ μ j.succ) x' := fun b x' ↦ by
      simp only [e, Fin.consEquiv, Equiv.coe_fn_mk, piFinPMF_apply, Fin.prod_univ_succ,
        Fin.cons_zero, Fin.cons_succ]
    revert g
    refine Fin.cases ?_ (fun j₀ ↦ ?_) k₀
    · intro g
      simp_rw [hprod, show ∀ (b : β 0) (x' : ∀ j : Fin K, β j.succ),
        g (e (b, x') 0) = g b from fun _ _ ↦ rfl]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [show ∑ x', μ 0 b * piFinPMF (fun j ↦ μ j.succ) x' * g b =
        (μ 0 b * g b) * ∑ x', piFinPMF (fun j ↦ μ j.succ) x' by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
        sum_ennreal_pmf_eq_one, mul_one]
    · intro g
      simp_rw [hprod, show ∀ (b : β 0) (x' : ∀ j : Fin K, β j.succ),
        g (e (b, x') j₀.succ) = g (x' j₀) from fun _ _ ↦ rfl]
      have hinner : ∀ b : β 0,
          ∑ x', μ 0 b * piFinPMF (fun j ↦ μ j.succ) x' * g (x' j₀) =
            μ 0 b * ∑ y : β j₀.succ, μ j₀.succ y * g y := fun b ↦ by
        rw [← sum_piFinPMF_proj (fun j ↦ μ j.succ) j₀ g, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      simp_rw [hinner, ← Finset.sum_mul, sum_ennreal_pmf_eq_one, one_mul]

private lemma sum_piFinPMF_sum {K : ℕ} {β : Fin K → Type*} [∀ k, Fintype (β k)]
    (μ : ∀ k : Fin K, PMF (β k)) (g : ∀ k : Fin K, β k → ℝ≥0∞) :
    ∑ x : ∀ k : Fin K, β k, piFinPMF μ x * (∑ k : Fin K, g k (x k)) =
      ∑ k : Fin K, ∑ b : β k, μ k b * g k b := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ sum_piFinPMF_proj μ k (g k)

private lemma sum_piFinPMF_fst_real : ∀ {K : ℕ} {γ : Type*} [Fintype γ]
    {δ : Fin K → Type*} [∀ k, Fintype (δ k)]
    (ν : Fin K → PMF γ) (η : ∀ k : Fin K, PMF (δ k)) (φ : (Fin K → γ) → ℝ),
    ∑ x : ∀ k : Fin K, γ × δ k,
        (piFinPMF (fun k ↦ pairPMF (ν k) (η k)) x).toReal * φ (fun k ↦ (x k).1) =
      ∑ ξ : Fin K → γ, (piFinPMF ν ξ).toReal * φ ξ
  | 0, γ, _, _, _, ν, η, φ => by
    rw [Fintype.sum_unique, Fintype.sum_unique]
    have h0 : (piFinPMF (fun k : Fin 0 ↦ pairPMF (ν k) (η k)) default).toReal = 1 := by simp
    have h0' : (piFinPMF ν default).toReal = 1 := by simp
    rw [h0, h0', one_mul, one_mul]
    congr 1; funext k; exact k.elim0
  | K + 1, γ, _, δ, _, ν, η, φ => by
    let e₁ := Fin.consEquiv (fun k : Fin (K + 1) ↦ γ × δ k)
    let e₂ := Fin.consEquiv (fun _ : Fin (K + 1) ↦ γ)
    rw [← Fintype.sum_equiv e₁ _ _ (fun _ ↦ rfl), ← Fintype.sum_equiv e₂ _ _ (fun _ ↦ rfl),
      Fintype.sum_prod_type, Fintype.sum_prod_type]
    have hprod₁ : ∀ (p : γ × δ 0) (x' : ∀ j : Fin K, γ × δ j.succ),
        (piFinPMF (fun k ↦ pairPMF (ν k) (η k)) (e₁ (p, x'))).toReal =
          (ν 0 p.1).toReal * (η 0 p.2).toReal *
            (piFinPMF (fun j ↦ pairPMF (ν j.succ) (η j.succ)) x').toReal := fun p x' ↦ by
      rw [toReal_piFinPMF, Fin.prod_univ_succ, toReal_piFinPMF]
      simp only [e₁, Fin.consEquiv, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ, pairPMF_apply,
        ENNReal.toReal_mul]
    have hprod₂ : ∀ (g : γ) (ξ' : Fin K → γ),
        (piFinPMF ν (e₂ (g, ξ'))).toReal =
          (ν 0 g).toReal * (piFinPMF (fun j ↦ ν j.succ) ξ').toReal := fun g ξ' ↦ by
      rw [toReal_piFinPMF, Fin.prod_univ_succ, toReal_piFinPMF]
      simp only [e₂, Fin.consEquiv, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ]
    have hcons : ∀ (p : γ × δ 0) (x' : ∀ j : Fin K, γ × δ j.succ),
        (fun k : Fin (K + 1) ↦ (e₁ (p, x') k).1) = e₂ (p.1, fun j ↦ (x' j).1) := fun p x' ↦ by
      ext k; refine Fin.cases rfl (fun _ ↦ rfl) k
    have houter : ∀ g : γ,
        (∑ d : δ 0, ∑ x' : ∀ j : Fin K, γ × δ j.succ,
          (piFinPMF (fun k ↦ pairPMF (ν k) (η k)) (e₁ ((g, d), x'))).toReal *
            φ (fun k ↦ (e₁ ((g, d), x') k).1)) =
        ∑ ξ' : Fin K → γ, (piFinPMF ν (e₂ (g, ξ'))).toReal * φ (e₂ (g, ξ')) := fun g ↦ by
      simp_rw [hprod₁, hprod₂, hcons]
      have hinner : ∀ d : δ 0,
          ∑ x', (ν 0 g).toReal * (η 0 d).toReal *
              (piFinPMF (fun j ↦ pairPMF (ν j.succ) (η j.succ)) x').toReal *
              φ (e₂ (g, fun j ↦ (x' j).1)) =
            (η 0 d).toReal * ∑ ξ', (ν 0 g).toReal * (piFinPMF (fun j ↦ ν j.succ) ξ').toReal *
              φ (e₂ (g, ξ')) := fun d ↦ by
        have hrec := sum_piFinPMF_fst_real (fun j ↦ ν j.succ) (fun j ↦ η j.succ)
          (fun ξ' ↦ φ (e₂ (g, ξ')))
        calc ∑ x', (ν 0 g).toReal * (η 0 d).toReal *
                (piFinPMF (fun j ↦ pairPMF (ν j.succ) (η j.succ)) x').toReal *
                φ (e₂ (g, fun j ↦ (x' j).1))
            = (η 0 d).toReal * ((ν 0 g).toReal * ∑ x',
                (piFinPMF (fun j ↦ pairPMF (ν j.succ) (η j.succ)) x').toReal *
                  φ (e₂ (g, fun j ↦ (x' j).1))) := by
                rw [Finset.mul_sum, Finset.mul_sum]
                exact Finset.sum_congr rfl fun _ _ ↦ by ring
          _ = (η 0 d).toReal * ((ν 0 g).toReal * ∑ ξ',
                (piFinPMF (fun j ↦ ν j.succ) ξ').toReal * φ (e₂ (g, ξ'))) := by rw [hrec]
          _ = (η 0 d).toReal * ∑ ξ', (ν 0 g).toReal * (piFinPMF (fun j ↦ ν j.succ) ξ').toReal *
                φ (e₂ (g, ξ')) := by
                congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      simp_rw [hinner, ← Finset.sum_mul, sum_toReal_pmf_eq_one, one_mul]
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun g _ ↦ houter g

private lemma sum_piFinPMF_fst_assoc_real {K : ℕ} {γ₁ γ₂ : Type*} [Fintype γ₁] [Fintype γ₂]
    {δ : Fin K → Type*} [∀ k, Fintype (δ k)]
    (ν₁ : Fin K → PMF γ₁) (ν₂ : Fin K → PMF γ₂) (η : ∀ k : Fin K, PMF (δ k))
    (φ : (Fin K → γ₁ × γ₂) → ℝ) :
    ∑ x : ∀ k : Fin K, γ₁ × γ₂ × δ k,
        (piFinPMF (fun k ↦ pairPMF (ν₁ k) (pairPMF (ν₂ k) (η k))) x).toReal *
          φ (fun k ↦ ((x k).1, (x k).2.1)) =
      ∑ ξ : Fin K → γ₁ × γ₂, (piFinPMF (fun k ↦ pairPMF (ν₁ k) (ν₂ k)) ξ).toReal * φ ξ := by
  let e := Equiv.piCongrRight fun k : Fin K ↦ Equiv.prodAssoc γ₁ γ₂ (δ k)
  rw [← Fintype.sum_equiv e _ _ (fun _ ↦ rfl)]
  have hpmf : ∀ y : ∀ k : Fin K, (γ₁ × γ₂) × δ k,
      piFinPMF (fun k ↦ pairPMF (ν₁ k) (pairPMF (ν₂ k) (η k))) (e y) =
        piFinPMF (fun k ↦ pairPMF (pairPMF (ν₁ k) (ν₂ k)) (η k)) y := fun y ↦ by
    simp only [piFinPMF_apply]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    simp [e, Equiv.piCongrRight, Equiv.prodAssoc, pairPMF_apply, mul_assoc]
  have hproj : ∀ y : ∀ k : Fin K, (γ₁ × γ₂) × δ k,
      (fun k : Fin K ↦ ((e y k).1, (e y k).2.1)) = (fun k : Fin K ↦ (y k).1) := fun y ↦ by
    ext k <;> rfl
  simp_rw [hpmf, hproj]
  exact sum_piFinPMF_fst_real (fun k ↦ pairPMF (ν₁ k) (ν₂ k)) η φ

/-- Output squared gradient norm of `K`-step PAGE along a trajectory `ξ : Fin K → Bool × α`. -/
@[expose] noncomputable def pageTrajGradAvg {E α : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {m K : ℕ} (f : Fin m → E → ℝ)
    (diffEst : E → E → α → E) (γ : ℝ) (x0 : E) (ξ : Fin K → Bool × α) : ℝ :=
  match K with
  | 0 => ‖gradient (finiteSumObj f) x0‖ ^ 2
  | K' + 1 => ((K' + 1 : ℕ) : ℝ)⁻¹ * ∑ k : Fin (K' + 1),
      ‖gradient (finiteSumObj f) (pageState f diffEst γ x0 ξ k.castSucc).1‖ ^ 2

private lemma sum_piFinPMF_pageTrajGradAvg {E α : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [Fintype α] {m K : ℕ}
    (f : Fin m → E → ℝ) (diffEst : E → E → α → E) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {w : α → ℝ} (hw_nn : ∀ s : α, 0 ≤ w s) (hw_sum : ∑ s : α, w s = 1) (γ : ℝ) (x0 : E) :
    let wPMF : PMF α := PMF.ofFintype (fun s ↦ ENNReal.ofReal (w s)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun s _ ↦ hw_nn s, hw_sum, ENNReal.ofReal_one])
    ∑ ξ : Fin K → Bool × α,
      (piFinPMF (fun _ : Fin K ↦ pairPMF (bernoulliPMF p hp0 hp1) wPMF) ξ).toReal *
        pageTrajGradAvg f diffEst γ x0 ξ = pageExpectedGradSq f diffEst p w γ x0 K := by
  intro wPMF
  have hw_eq : ∀ ξ : Fin K → Bool × α,
      (piFinPMF (fun _ : Fin K ↦ pairPMF (bernoulliPMF p hp0 hp1) wPMF) ξ).toReal =
        pageTrajWeight p w ξ := fun ξ ↦ by
    rw [toReal_piFinPMF, pageTrajWeight_def]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [pairPMF_apply, ENNReal.toReal_mul, bernoulliPMF_apply,
      ENNReal.toReal_ofReal (by split_ifs; exacts [hp0, sub_nonneg.2 hp1])]
    have hw_apply : wPMF (ξ k).2 = ENNReal.ofReal (w (ξ k).2) := by rfl
    rw [hw_apply, ENNReal.toReal_ofReal (hw_nn (ξ k).2)]
  simp_rw [hw_eq]
  cases K with
  | zero =>
    rw [Fintype.sum_unique]
    have h1 : pageTrajWeight p w (default : Fin 0 → Bool × α) = 1 := by
      rw [pageTrajWeight_def]; simp
    rw [h1, one_mul, pageExpectedGradSq_zero]; rfl
  | succ K' =>
    rw [pageExpectedGradSq_succ]
    dsimp only [pageTrajGradAvg]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact Finset.sum_congr rfl fun ξ _ ↦ by ring

end ProductPMF

section CoupledExecution

/-- Uniform sampling weight `(Fintype.card (Fin S → Fin m) : ℝ)⁻¹` over `S`-minibatches. -/
@[expose] noncomputable def unifBatchWeight (m S : ℕ) : (Fin S → Fin m) → ℝ :=
  fun _ ↦ (Fintype.card (Fin S → Fin m) : ℝ)⁻¹

theorem unifBatchWeight_nonneg (m S : ℕ) (σ : Fin S → Fin m) : 0 ≤ unifBatchWeight m S σ :=
  inv_nonneg.2 (Nat.cast_nonneg _)

theorem sum_unifBatchWeight_eq_one {m S : ℕ} (hm : 0 < m) :
    ∑ σ : Fin S → Fin m, unifBatchWeight m S σ = 1 := by
  have : Nonempty (Fin S → Fin m) := ⟨fun _ ↦ ⟨0, hm⟩⟩
  dsimp only [unifBatchWeight]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]

/-- Uniform nice-sampling weight `(Nat.choose m S : ℝ)⁻¹` over `S`-element subsets of `Fin m`. -/
@[expose] noncomputable def niceBatchWeight (m S : ℕ) : {s : Finset (Fin m) // s.card = S} → ℝ :=
  fun _ ↦ (Nat.choose m S : ℝ)⁻¹

theorem niceBatchWeight_nonneg (m S : ℕ) (s : {s : Finset (Fin m) // s.card = S}) :
    0 ≤ niceBatchWeight m S s := inv_nonneg.2 (Nat.cast_nonneg _)

theorem sum_niceBatchWeight_eq_one {m S : ℕ} (hSm : S ≤ m) :
    ∑ s : {s : Finset (Fin m) // s.card = S}, niceBatchWeight m S s = 1 := by
  have hc : (∑ _s : {s : Finset (Fin m) // s.card = S}, (1 : ℕ)) =
      ∑ _s ∈ Finset.powersetCard S (Finset.univ : Finset (Fin m)), 1 :=
    (Finset.sum_subtype (Finset.powersetCard S (Finset.univ : Finset (Fin m)))
      (fun s ↦ by simp [Finset.mem_powersetCard]) (fun _ ↦ 1)).symm
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
    Finset.card_powersetCard, Fintype.card_fin] at hc
  dsimp only [niceBatchWeight]
  rw [Finset.sum_const, Finset.card_univ, hc, nsmul_eq_mul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.2 (Nat.choose_pos hSm).ne')]

/-- Coupled execution trace of `K`-step `Freya PAGE` (preprocessing `ComputeGradient` state,
plus per-step Bernoulli coin, minibatch draw, and `ComputeGradient` state). -/
abbrev PageDetDiffTrace (n m S K : ℕ) : Type :=
  BatchCtrlState n m × (Fin K → Bool × (Fin S → Fin m) × BatchCtrlState n m)

/-- Joint probability mass function over `PageDetDiffTrace n m S K`. -/
noncomputable def freyaPAGEDetDiffPMF {n m S : ℕ} (K : ℕ) (hn : 0 < n) (hm : 0 < m)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {w : (Fin S → Fin m) → ℝ}
    (hw_nn : ∀ σ, 0 ≤ w σ) (hw_sum : ∑ σ, w σ = 1)
    (d_init : AsyncSchedule n) (d_grad : ℕ → AsyncSchedule n) :
    PMF (PageDetDiffTrace n m S K) :=
  let wPMF : PMF (Fin S → Fin m) := PMF.ofFintype (fun σ ↦ ENNReal.ofReal (w σ)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun σ _ ↦ hw_nn σ, hw_sum, ENNReal.ofReal_one])
  pairPMF (batchCtrlPMF hn hm d_init)
    (piFinPMF fun k : Fin K ↦
      pairPMF (bernoulliPMF p hp0 hp1) (pairPMF wPMF (batchCtrlPMF hn hm (d_grad k.1))))

/-- Pathwise wall-clock execution time of `K`-step `Freya PAGE` in `ℝ≥0∞`. -/
noncomputable def freyaPAGEDetDiffTimeENN {n m S K : ℕ} (d_init : AsyncSchedule n)
    (d_grad d_diff : ℕ → AsyncSchedule n) (tr : PageDetDiffTrace n m S K) : ℝ≥0∞ :=
  ctrlTime d_init tr.1 + ∑ k : Fin K,
    if (tr.2 k).1 then ctrlTime (d_grad k.1) (tr.2 k).2.2
    else batchFinishTime (d_diff k.1) S

/-- Expected wall-clock completion time of `Freya PAGE` in `ℝ≥0∞` over coupled traces. -/
noncomputable def freyaPAGEExpectedTimeENN {n m S : ℕ} (K : ℕ) (hn : 0 < n) (hm : 0 < m)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {w : (Fin S → Fin m) → ℝ}
    (hw_nn : ∀ σ, 0 ≤ w σ) (hw_sum : ∑ σ, w σ = 1)
    (d_init : AsyncSchedule n) (d_grad d_diff : ℕ → AsyncSchedule n) : ℝ≥0∞ :=
  ∑ tr : PageDetDiffTrace n m S K,
    freyaPAGEDetDiffPMF K hn hm hp0 hp1 hw_nn hw_sum d_init d_grad tr *
      freyaPAGEDetDiffTimeENN d_init d_grad d_diff tr

/-- Expected wall-clock completion time of `Freya PAGE` in `ℝ` over coupled traces. -/
noncomputable def freyaPAGEExpectedTime {n m S : ℕ} (K : ℕ) (hn : 0 < n) (hm : 0 < m)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {w : (Fin S → Fin m) → ℝ}
    (hw_nn : ∀ σ, 0 ≤ w σ) (hw_sum : ∑ σ, w σ = 1)
    (d_init : AsyncSchedule n) (d_grad d_diff : ℕ → AsyncSchedule n) : ℝ :=
  ∑ tr : PageDetDiffTrace n m S K,
    (freyaPAGEDetDiffPMF K hn hm hp0 hp1 hw_nn hw_sum d_init d_grad tr).toReal *
      (freyaPAGEDetDiffTimeENN d_init d_grad d_diff tr).toReal

/-- Expected squared gradient norm of `Freya PAGE` over coupled execution traces. -/
noncomputable def freyaPAGEDetDiffGradSq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {n m S : ℕ} (K : ℕ) (hn : 0 < n) (hm : 0 < m)
    (f : Fin m → E → ℝ) (diffEst : E → E → (Fin S → Fin m) → E)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {w : (Fin S → Fin m) → ℝ}
    (hw_nn : ∀ σ, 0 ≤ w σ) (hw_sum : ∑ σ, w σ = 1)
    (d_init : AsyncSchedule n) (d_grad : ℕ → AsyncSchedule n) (γ : ℝ) (x0 : E) : ℝ :=
  ∑ tr : PageDetDiffTrace n m S K,
    (freyaPAGEDetDiffPMF K hn hm hp0 hp1 hw_nn hw_sum d_init d_grad tr).toReal *
      pageTrajGradAvg f diffEst γ x0 (fun k ↦ ((tr.2 k).1, (tr.2 k).2.1))

/-- The optimization marginal of `freyaPAGEDetDiffGradSq` equals `pageExpectedGradSq`. -/
theorem freyaPAGEDetDiffGradSq_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {n m S : ℕ} (K : ℕ) (hn : 0 < n) (hm : 0 < m) (f : Fin m → E → ℝ)
    (diffEst : E → E → (Fin S → Fin m) → E) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {w : (Fin S → Fin m) → ℝ} (hw_nn : ∀ σ, 0 ≤ w σ) (hw_sum : ∑ σ, w σ = 1)
    (d_init : AsyncSchedule n) (d_grad : ℕ → AsyncSchedule n) (γ : ℝ) (x0 : E) :
    freyaPAGEDetDiffGradSq K hn hm f diffEst hp0 hp1 hw_nn hw_sum d_init d_grad γ x0 =
      pageExpectedGradSq f diffEst p w γ x0 K := by
  let wPMF : PMF (Fin S → Fin m) := PMF.ofFintype (fun σ ↦ ENNReal.ofReal (w σ)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun σ _ ↦ hw_nn σ, hw_sum, ENNReal.ofReal_one])
  have h1 := sum_pairPMF_snd_real (batchCtrlPMF hn hm d_init)
    (piFinPMF fun k : Fin K ↦
      pairPMF (bernoulliPMF p hp0 hp1) (pairPMF wPMF (batchCtrlPMF hn hm (d_grad k.1))))
    (fun x ↦ pageTrajGradAvg f diffEst γ x0 (fun k ↦ ((x k).1, (x k).2.1)))
  dsimp only [freyaPAGEDetDiffGradSq, freyaPAGEDetDiffPMF]
  rw [h1, sum_piFinPMF_fst_assoc_real (fun _ ↦ bernoulliPMF p hp0 hp1) (fun _ ↦ wPMF)
    (fun k ↦ batchCtrlPMF hn hm (d_grad k.1)) (pageTrajGradAvg f diffEst γ x0)]
  exact sum_piFinPMF_pageTrajGradAvg f diffEst hp0 hp1 hw_nn hw_sum γ x0

/-- Exact runtime marginal of `freyaPAGEExpectedTimeENN` in `ℝ≥0∞`. -/
theorem freyaPAGEExpectedTimeENN_eq {n m S : ℕ} (K : ℕ) (hn : 0 < n) (hm : 0 < m)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {w : (Fin S → Fin m) → ℝ}
    (hw_nn : ∀ σ, 0 ≤ w σ) (hw_sum : ∑ σ, w σ = 1)
    (d_init : AsyncSchedule n) (d_grad d_diff : ℕ → AsyncSchedule n) :
    freyaPAGEExpectedTimeENN K hn hm hp0 hp1 hw_nn hw_sum d_init d_grad d_diff =
      computeBatchAnyExpectedTimeENN hn d_init m + ∑ k : Fin K,
        (ENNReal.ofReal p * computeBatchAnyExpectedTimeENN hn (d_grad k.1) m +
          ENNReal.ofReal (1 - p) * batchFinishTime (d_diff k.1) S) := by
  let wPMF : PMF (Fin S → Fin m) := PMF.ofFintype (fun σ ↦ ENNReal.ofReal (w σ)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun σ _ ↦ hw_nn σ, hw_sum, ENNReal.ofReal_one])
  have h1 := sum_pairPMF_add (batchCtrlPMF hn hm d_init)
    (piFinPMF fun k : Fin K ↦
      pairPMF (bernoulliPMF p hp0 hp1) (pairPMF wPMF (batchCtrlPMF hn hm (d_grad k.1))))
    (ctrlTime d_init)
    (fun x ↦ ∑ k : Fin K, if (x k).1 then ctrlTime (d_grad k.1) (x k).2.2
      else batchFinishTime (d_diff k.1) S)
  have h2 := sum_piFinPMF_sum
    (fun k : Fin K ↦
      pairPMF (bernoulliPMF p hp0 hp1) (pairPMF wPMF (batchCtrlPMF hn hm (d_grad k.1))))
    (fun k step ↦ if step.1 then ctrlTime (d_grad k.1) step.2.2
      else batchFinishTime (d_diff k.1) S)
  dsimp only [freyaPAGEExpectedTimeENN, freyaPAGEDetDiffPMF, freyaPAGEDetDiffTimeENN]
  rw [h1, ← computeBatchAnyExpectedTimeENN_of_pos hn d_init hm, h2]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [pairPMF_apply, bernoulliPMF_apply, ↓reduceIte, Bool.false_eq_true]
  simp_rw [Fintype.sum_prod_type]
  have hw_apply : ∀ σ : Fin S → Fin m, wPMF σ = ENNReal.ofReal (w σ) := fun _ ↦ by rfl
  simp_rw [hw_apply]
  have hw1 : (∑ σ : Fin S → Fin m, ENNReal.ofReal (w σ)) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun σ _ ↦ hw_nn σ, hw_sum, ENNReal.ofReal_one]
  congr 1
  · have hinner : ∀ σ : Fin S → Fin m,
        (∑ st, ENNReal.ofReal p *
          (ENNReal.ofReal (w σ) * batchCtrlPMF hn hm (d_grad k.1) st) *
          ctrlTime (d_grad k.1) st) =
        ENNReal.ofReal (w σ) * (ENNReal.ofReal p *
          ∑ st, batchCtrlPMF hn hm (d_grad k.1) st * ctrlTime (d_grad k.1) st) := fun σ ↦ by
      simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [hinner, ← Finset.sum_mul, hw1, one_mul,
      ← computeBatchAnyExpectedTimeENN_of_pos hn (d_grad k.1) hm]
  · have hinner : ∀ σ : Fin S → Fin m,
        (∑ st, ENNReal.ofReal (1 - p) *
          (ENNReal.ofReal (w σ) * batchCtrlPMF hn hm (d_grad k.1) st) *
          batchFinishTime (d_diff k.1) S) =
        ENNReal.ofReal (w σ) * (ENNReal.ofReal (1 - p) *
          (batchFinishTime (d_diff k.1) S *
            ∑ st, batchCtrlPMF hn hm (d_grad k.1) st)) := fun σ ↦ by
      simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [hinner, ← Finset.sum_mul, hw1, one_mul, sum_ennreal_pmf_eq_one, mul_one]

/-- Bridge between `ENNReal` and `ℝ` expected `Freya PAGE` completion times when finite. -/
theorem toReal_freyaPAGEExpectedTimeENN_eq {n m S : ℕ} (K : ℕ) (hn : 0 < n) (hm : 0 < m)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {w : (Fin S → Fin m) → ℝ}
    (hw_nn : ∀ σ, 0 ≤ w σ) (hw_sum : ∑ σ, w σ = 1)
    (d_init : AsyncSchedule n) (d_grad d_diff : ℕ → AsyncSchedule n)
    (hne : freyaPAGEExpectedTimeENN K hn hm hp0 hp1 hw_nn hw_sum d_init d_grad d_diff ≠ ⊤) :
    (freyaPAGEExpectedTimeENN K hn hm hp0 hp1 hw_nn hw_sum d_init d_grad d_diff).toReal =
      freyaPAGEExpectedTime K hn hm hp0 hp1 hw_nn hw_sum d_init d_grad d_diff := by
  dsimp only [freyaPAGEExpectedTimeENN] at hne
  have hterms := ENNReal.sum_lt_top.1 (lt_top_iff_ne_top.2 hne)
  dsimp only [freyaPAGEExpectedTimeENN, freyaPAGEExpectedTime]
  rw [ENNReal.toReal_sum (fun tr _ ↦ (hterms tr (Finset.mem_univ tr)).ne)]
  exact Finset.sum_congr rfl fun _ _ ↦ ENNReal.toReal_mul

/-- Exact runtime marginal of `freyaPAGEExpectedTime` in `ℝ` when finite. -/
theorem freyaPAGEExpectedTime_eq {n m S : ℕ} (K : ℕ) (hn : 0 < n) (hm : 0 < m)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {w : (Fin S → Fin m) → ℝ}
    (hw_nn : ∀ σ, 0 ≤ w σ) (hw_sum : ∑ σ, w σ = 1)
    (d_init : AsyncSchedule n) (d_grad d_diff : ℕ → AsyncSchedule n)
    (hinit : computeBatchAnyExpectedTimeENN hn d_init m ≠ ⊤)
    (hgrad : ∀ k : Fin K, computeBatchAnyExpectedTimeENN hn (d_grad k.1) m ≠ ⊤)
    (hdiff : ∀ k : Fin K, batchFinishTime (d_diff k.1) S ≠ ⊤) :
    freyaPAGEExpectedTime K hn hm hp0 hp1 hw_nn hw_sum d_init d_grad d_diff =
      computeBatchAnyExpectedTime hn d_init m + ∑ k : Fin K,
        (p * computeBatchAnyExpectedTime hn (d_grad k.1) m +
          (1 - p) * (batchFinishTime (d_diff k.1) S).toReal) := by
  have hstep_ne : ∀ k ∈ (Finset.univ : Finset (Fin K)),
      ENNReal.ofReal p * computeBatchAnyExpectedTimeENN hn (d_grad k.1) m +
        ENNReal.ofReal (1 - p) * batchFinishTime (d_diff k.1) S ≠ ⊤ := fun k _ ↦
    ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hgrad k),
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hdiff k)⟩
  have hsum_ne :
      (∑ k : Fin K, (ENNReal.ofReal p * computeBatchAnyExpectedTimeENN hn (d_grad k.1) m +
        ENNReal.ofReal (1 - p) * batchFinishTime (d_diff k.1) S)) ≠ ⊤ :=
    (ENNReal.sum_lt_top.2 fun k hk ↦ lt_top_iff_ne_top.2 (hstep_ne k hk)).ne
  have heq := freyaPAGEExpectedTimeENN_eq K hn hm hp0 hp1 hw_nn hw_sum d_init d_grad d_diff
  have hne : freyaPAGEExpectedTimeENN K hn hm hp0 hp1 hw_nn hw_sum d_init d_grad d_diff ≠ ⊤ :=
    heq ▸ ENNReal.add_ne_top.2 ⟨hinit, hsum_ne⟩
  rw [← toReal_freyaPAGEExpectedTimeENN_eq K hn hm hp0 hp1 hw_nn hw_sum d_init d_grad d_diff hne,
    heq, ENNReal.toReal_add hinit hsum_ne,
    toReal_computeBatchAnyExpectedTimeENN_eq hn d_init m hinit, ENNReal.toReal_sum hstep_ne]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hgrad k))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hdiff k)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hp0,
    ENNReal.toReal_ofReal (sub_nonneg.2 hp1),
    toReal_computeBatchAnyExpectedTimeENN_eq hn (d_grad k.1) m (hgrad k)]

/-- Coupled execution trace of `K`-step `Freya PAGE (any sampling)` over batch space `α`. -/
abbrev PageAnyExecTrace (α : Type*) (n m S K : ℕ) : Type _ :=
  BatchCtrlState n m × (Fin K → Bool × α × BatchCtrlState n m × BatchCtrlState n S)

/-- Joint probability mass function over `PageAnyExecTrace α n m S K`. -/
noncomputable def freyaPAGEAnyExecPMF {α : Type*} [Fintype α] {n m : ℕ} (S K : ℕ)
    (hn : 0 < n) (hm : 0 < m) (hS : 0 < S) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {w : α → ℝ} (hw_nn : ∀ s, 0 ≤ w s) (hw_sum : ∑ s, w s = 1)
    (d_init : AsyncSchedule n) (d_grad d_diff : ℕ → AsyncSchedule n) :
    PMF (PageAnyExecTrace α n m S K) :=
  let wPMF : PMF α := PMF.ofFintype (fun s ↦ ENNReal.ofReal (w s)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun s _ ↦ hw_nn s, hw_sum, ENNReal.ofReal_one])
  pairPMF (batchCtrlPMF hn hm d_init)
    (piFinPMF fun k : Fin K ↦ pairPMF (bernoulliPMF p hp0 hp1)
      (pairPMF wPMF
        (pairPMF (batchCtrlPMF hn hm (d_grad k.1)) (batchCtrlPMF hn hS (d_diff k.1)))))

/-- Pathwise wall-clock execution time of `K`-step `Freya PAGE (any sampling)` in `ℝ≥0∞`. -/
noncomputable def freyaPAGEAnyTraceTimeENN {α : Type*} {n m S K : ℕ} (d_init : AsyncSchedule n)
    (d_grad d_diff : ℕ → AsyncSchedule n) (tr : PageAnyExecTrace α n m S K) : ℝ≥0∞ :=
  ctrlTime d_init tr.1 + ∑ k : Fin K,
    if (tr.2 k).1 then ctrlTime (d_grad k.1) (tr.2 k).2.2.1
    else ctrlTime (d_diff k.1) (tr.2 k).2.2.2

/-- Expected wall-clock completion time of `Freya PAGE (any sampling)` in `ℝ≥0∞`. -/
noncomputable def freyaPAGEAnyExpectedTimeENN {α : Type*} [Fintype α] {n m : ℕ} (S K : ℕ)
    (hn : 0 < n) (hm : 0 < m) (hS : 0 < S) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {w : α → ℝ} (hw_nn : ∀ s, 0 ≤ w s) (hw_sum : ∑ s, w s = 1)
    (d_init : AsyncSchedule n) (d_grad d_diff : ℕ → AsyncSchedule n) : ℝ≥0∞ :=
  ∑ tr : PageAnyExecTrace α n m S K,
    freyaPAGEAnyExecPMF S K hn hm hS hp0 hp1 hw_nn hw_sum d_init d_grad d_diff tr *
      freyaPAGEAnyTraceTimeENN d_init d_grad d_diff tr

/-- Expected wall-clock completion time of `Freya PAGE (any sampling)` in `ℝ`. -/
noncomputable def freyaPAGEAnyExpectedTime {α : Type*} [Fintype α] {n m : ℕ} (S K : ℕ)
    (hn : 0 < n) (hm : 0 < m) (hS : 0 < S) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {w : α → ℝ} (hw_nn : ∀ s, 0 ≤ w s) (hw_sum : ∑ s, w s = 1)
    (d_init : AsyncSchedule n) (d_grad d_diff : ℕ → AsyncSchedule n) : ℝ :=
  ∑ tr : PageAnyExecTrace α n m S K,
    (freyaPAGEAnyExecPMF S K hn hm hS hp0 hp1 hw_nn hw_sum d_init d_grad d_diff tr).toReal *
      (freyaPAGEAnyTraceTimeENN d_init d_grad d_diff tr).toReal

/-- Expected squared gradient norm of `Freya PAGE (any sampling)` over coupled traces. -/
noncomputable def freyaPAGEAnyGradSq {E α : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [Fintype α] {n m : ℕ} (S K : ℕ)
    (hn : 0 < n) (hm : 0 < m) (hS : 0 < S) (f : Fin m → E → ℝ) (diffEst : E → E → α → E)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {w : α → ℝ} (hw_nn : ∀ s, 0 ≤ w s)
    (hw_sum : ∑ s, w s = 1) (d_init : AsyncSchedule n) (d_grad d_diff : ℕ → AsyncSchedule n)
    (γ : ℝ) (x0 : E) : ℝ :=
  ∑ tr : PageAnyExecTrace α n m S K,
    (freyaPAGEAnyExecPMF S K hn hm hS hp0 hp1 hw_nn hw_sum d_init d_grad d_diff tr).toReal *
      pageTrajGradAvg f diffEst γ x0 (fun k ↦ ((tr.2 k).1, (tr.2 k).2.1))

/-- The optimization marginal of `freyaPAGEAnyGradSq` equals `pageExpectedGradSq`. -/
theorem freyaPAGEAnyGradSq_eq {E α : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [Fintype α] {n m : ℕ} (S K : ℕ) (hn : 0 < n) (hm : 0 < m) (hS : 0 < S)
    (f : Fin m → E → ℝ) (diffEst : E → E → α → E) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {w : α → ℝ} (hw_nn : ∀ s, 0 ≤ w s) (hw_sum : ∑ s, w s = 1)
    (d_init : AsyncSchedule n) (d_grad d_diff : ℕ → AsyncSchedule n) (γ : ℝ) (x0 : E) :
    freyaPAGEAnyGradSq S K hn hm hS f diffEst hp0 hp1 hw_nn hw_sum d_init d_grad d_diff γ x0 =
      pageExpectedGradSq f diffEst p w γ x0 K := by
  let wPMF : PMF α := PMF.ofFintype (fun s ↦ ENNReal.ofReal (w s)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun s _ ↦ hw_nn s, hw_sum, ENNReal.ofReal_one])
  have h1 := sum_pairPMF_snd_real (batchCtrlPMF hn hm d_init)
    (piFinPMF fun k : Fin K ↦ pairPMF (bernoulliPMF p hp0 hp1)
      (pairPMF wPMF
        (pairPMF (batchCtrlPMF hn hm (d_grad k.1)) (batchCtrlPMF hn hS (d_diff k.1)))))
    (fun x ↦ pageTrajGradAvg f diffEst γ x0 (fun k ↦ ((x k).1, (x k).2.1)))
  dsimp only [freyaPAGEAnyGradSq, freyaPAGEAnyExecPMF]
  rw [h1, sum_piFinPMF_fst_assoc_real (fun _ ↦ bernoulliPMF p hp0 hp1) (fun _ ↦ wPMF)
    (fun k ↦ pairPMF (batchCtrlPMF hn hm (d_grad k.1)) (batchCtrlPMF hn hS (d_diff k.1)))
    (pageTrajGradAvg f diffEst γ x0)]
  exact sum_piFinPMF_pageTrajGradAvg f diffEst hp0 hp1 hw_nn hw_sum γ x0

/-- Exact runtime marginal of `freyaPAGEAnyExpectedTimeENN` in `ℝ≥0∞`. -/
theorem freyaPAGEAnyExpectedTimeENN_eq {α : Type*} [Fintype α] {n m : ℕ} (S K : ℕ)
    (hn : 0 < n) (hm : 0 < m) (hS : 0 < S) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {w : α → ℝ} (hw_nn : ∀ s, 0 ≤ w s) (hw_sum : ∑ s, w s = 1)
    (d_init : AsyncSchedule n) (d_grad d_diff : ℕ → AsyncSchedule n) :
    freyaPAGEAnyExpectedTimeENN S K hn hm hS hp0 hp1 hw_nn hw_sum d_init d_grad d_diff =
      computeBatchAnyExpectedTimeENN hn d_init m + ∑ k : Fin K,
        (ENNReal.ofReal p * computeBatchAnyExpectedTimeENN hn (d_grad k.1) m +
          ENNReal.ofReal (1 - p) * computeBatchAnyExpectedTimeENN hn (d_diff k.1) S) := by
  let wPMF : PMF α := PMF.ofFintype (fun s ↦ ENNReal.ofReal (w s)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun s _ ↦ hw_nn s, hw_sum, ENNReal.ofReal_one])
  have h1 := sum_pairPMF_add (batchCtrlPMF hn hm d_init)
    (piFinPMF fun k : Fin K ↦ pairPMF (bernoulliPMF p hp0 hp1)
      (pairPMF wPMF
        (pairPMF (batchCtrlPMF hn hm (d_grad k.1)) (batchCtrlPMF hn hS (d_diff k.1)))))
    (ctrlTime d_init)
    (fun x ↦ ∑ k : Fin K, if (x k).1 then ctrlTime (d_grad k.1) (x k).2.2.1
      else ctrlTime (d_diff k.1) (x k).2.2.2)
  have h2 := sum_piFinPMF_sum
    (fun k : Fin K ↦ pairPMF (bernoulliPMF p hp0 hp1)
      (pairPMF wPMF
        (pairPMF (batchCtrlPMF hn hm (d_grad k.1)) (batchCtrlPMF hn hS (d_diff k.1)))))
    (fun k step ↦ if step.1 then ctrlTime (d_grad k.1) step.2.2.1
      else ctrlTime (d_diff k.1) step.2.2.2)
  dsimp only [freyaPAGEAnyExpectedTimeENN, freyaPAGEAnyExecPMF, freyaPAGEAnyTraceTimeENN]
  rw [h1, ← computeBatchAnyExpectedTimeENN_of_pos hn d_init hm, h2]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [pairPMF_apply, bernoulliPMF_apply, ↓reduceIte, Bool.false_eq_true]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  have hw_apply : ∀ s : α, wPMF s = ENNReal.ofReal (w s) := fun _ ↦ by rfl
  simp_rw [hw_apply]
  have hw1 : (∑ s : α, ENNReal.ofReal (w s)) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun s _ ↦ hw_nn s, hw_sum, ENNReal.ofReal_one]
  congr 1
  · have hinner : ∀ s : α,
        (∑ st : BatchCtrlState n m × BatchCtrlState n S,
          ENNReal.ofReal p * (ENNReal.ofReal (w s) *
            (batchCtrlPMF hn hm (d_grad k.1) st.1 * batchCtrlPMF hn hS (d_diff k.1) st.2)) *
            ctrlTime (d_grad k.1) st.1) =
        ENNReal.ofReal (w s) * (ENNReal.ofReal p *
          ∑ st : BatchCtrlState n m × BatchCtrlState n S,
            pairPMF (batchCtrlPMF hn hm (d_grad k.1)) (batchCtrlPMF hn hS (d_diff k.1)) st *
              (ctrlTime (d_grad k.1) st.1 + 0)) := fun s ↦ by
      simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun st _ ↦ ?_
      rw [pairPMF_apply, add_zero]; ring
    simp_rw [hinner, ← Finset.sum_mul, hw1, one_mul]
    rw [sum_pairPMF_add (batchCtrlPMF hn hm (d_grad k.1)) (batchCtrlPMF hn hS (d_diff k.1))
        (ctrlTime (d_grad k.1)) (fun _ ↦ 0),
      ← computeBatchAnyExpectedTimeENN_of_pos hn (d_grad k.1) hm]
    simp
  · have hinner : ∀ s : α,
        (∑ st : BatchCtrlState n m × BatchCtrlState n S,
          ENNReal.ofReal (1 - p) * (ENNReal.ofReal (w s) *
            (batchCtrlPMF hn hm (d_grad k.1) st.1 * batchCtrlPMF hn hS (d_diff k.1) st.2)) *
            ctrlTime (d_diff k.1) st.2) =
        ENNReal.ofReal (w s) * (ENNReal.ofReal (1 - p) *
          ∑ st : BatchCtrlState n m × BatchCtrlState n S,
            pairPMF (batchCtrlPMF hn hm (d_grad k.1)) (batchCtrlPMF hn hS (d_diff k.1)) st *
              ((0 : ℝ≥0∞) + ctrlTime (d_diff k.1) st.2)) := fun s ↦ by
      simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun st _ ↦ ?_
      rw [pairPMF_apply, zero_add]; ring
    simp_rw [hinner, ← Finset.sum_mul, hw1, one_mul]
    rw [sum_pairPMF_add (batchCtrlPMF hn hm (d_grad k.1)) (batchCtrlPMF hn hS (d_diff k.1))
        (fun _ ↦ 0) (ctrlTime (d_diff k.1)),
      ← computeBatchAnyExpectedTimeENN_of_pos hn (d_diff k.1) hS]
    simp

/-- Bridge between `ENNReal` and `ℝ` expected `Freya PAGE (any sampling)` times when finite. -/
theorem toReal_freyaPAGEAnyExpectedTimeENN_eq {α : Type*} [Fintype α] {n m : ℕ} (S K : ℕ)
    (hn : 0 < n) (hm : 0 < m) (hS : 0 < S) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {w : α → ℝ} (hw_nn : ∀ s, 0 ≤ w s) (hw_sum : ∑ s, w s = 1)
    (d_init : AsyncSchedule n) (d_grad d_diff : ℕ → AsyncSchedule n)
    (hne : freyaPAGEAnyExpectedTimeENN S K hn hm hS hp0 hp1 hw_nn hw_sum d_init d_grad d_diff ≠
      ⊤) :
    (freyaPAGEAnyExpectedTimeENN S K hn hm hS hp0 hp1 hw_nn hw_sum d_init d_grad d_diff).toReal =
      freyaPAGEAnyExpectedTime S K hn hm hS hp0 hp1 hw_nn hw_sum d_init d_grad d_diff := by
  dsimp only [freyaPAGEAnyExpectedTimeENN] at hne
  have hterms := ENNReal.sum_lt_top.1 (lt_top_iff_ne_top.2 hne)
  dsimp only [freyaPAGEAnyExpectedTimeENN, freyaPAGEAnyExpectedTime]
  rw [ENNReal.toReal_sum (fun tr _ ↦ (hterms tr (Finset.mem_univ tr)).ne)]
  exact Finset.sum_congr rfl fun _ _ ↦ ENNReal.toReal_mul

/-- Exact runtime marginal of `freyaPAGEAnyExpectedTime` in `ℝ` when finite. -/
theorem freyaPAGEAnyExpectedTime_eq {α : Type*} [Fintype α] {n m : ℕ} (S K : ℕ)
    (hn : 0 < n) (hm : 0 < m) (hS : 0 < S) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {w : α → ℝ} (hw_nn : ∀ s, 0 ≤ w s) (hw_sum : ∑ s, w s = 1)
    (d_init : AsyncSchedule n) (d_grad d_diff : ℕ → AsyncSchedule n)
    (hinit : computeBatchAnyExpectedTimeENN hn d_init m ≠ ⊤)
    (hgrad : ∀ k : Fin K, computeBatchAnyExpectedTimeENN hn (d_grad k.1) m ≠ ⊤)
    (hdiff : ∀ k : Fin K, computeBatchAnyExpectedTimeENN hn (d_diff k.1) S ≠ ⊤) :
    freyaPAGEAnyExpectedTime S K hn hm hS hp0 hp1 hw_nn hw_sum d_init d_grad d_diff =
      computeBatchAnyExpectedTime hn d_init m + ∑ k : Fin K,
        (p * computeBatchAnyExpectedTime hn (d_grad k.1) m +
          (1 - p) * computeBatchAnyExpectedTime hn (d_diff k.1) S) := by
  have hstep_ne : ∀ k ∈ (Finset.univ : Finset (Fin K)),
      ENNReal.ofReal p * computeBatchAnyExpectedTimeENN hn (d_grad k.1) m +
        ENNReal.ofReal (1 - p) * computeBatchAnyExpectedTimeENN hn (d_diff k.1) S ≠ ⊤ := fun k _ ↦
    ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hgrad k),
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hdiff k)⟩
  have hsum_ne :
      (∑ k : Fin K, (ENNReal.ofReal p * computeBatchAnyExpectedTimeENN hn (d_grad k.1) m +
        ENNReal.ofReal (1 - p) * computeBatchAnyExpectedTimeENN hn (d_diff k.1) S)) ≠ ⊤ :=
    (ENNReal.sum_lt_top.2 fun k hk ↦ lt_top_iff_ne_top.2 (hstep_ne k hk)).ne
  have heq := freyaPAGEAnyExpectedTimeENN_eq S K hn hm hS hp0 hp1 hw_nn hw_sum d_init d_grad d_diff
  have hne : freyaPAGEAnyExpectedTimeENN S K hn hm hS hp0 hp1 hw_nn hw_sum d_init d_grad d_diff ≠
      ⊤ := heq ▸ ENNReal.add_ne_top.2 ⟨hinit, hsum_ne⟩
  rw [← toReal_freyaPAGEAnyExpectedTimeENN_eq S K hn hm hS hp0 hp1 hw_nn hw_sum
      d_init d_grad d_diff hne,
    heq, ENNReal.toReal_add hinit hsum_ne,
    toReal_computeBatchAnyExpectedTimeENN_eq hn d_init m hinit, ENNReal.toReal_sum hstep_ne]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hgrad k))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hdiff k)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hp0,
    ENNReal.toReal_ofReal (sub_nonneg.2 hp1),
    toReal_computeBatchAnyExpectedTimeENN_eq hn (d_grad k.1) m (hgrad k),
    toReal_computeBatchAnyExpectedTimeENN_eq hn (d_diff k.1) S (hdiff k)]

end CoupledExecution

end Papers.arxiv_2405_15545
