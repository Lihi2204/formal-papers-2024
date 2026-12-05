module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingcong Li, Ankit Singh Rawat, Samet
   Oymak, "Fine-grained Analysis of In-context Linear Estimation: Data, Architecture, and
   Beyond", arXiv:2407.10005 (v1), https://arxiv.org/abs/2407.10005. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_10005.DataAssumptions

/-!
# Monomial-Polynomial Integrability and Orthogonality Toolkit

Develops the inductive monomial-polynomial closure `IsMonomialPoly` for polynomial functions of
$(X, x, \beta, \xi, \xi_{\mathrm{query}})$, together with integrability and odd-order
orthogonality lemmas used in model equivalence and strong convexity.

## Main declarations

- `Papers.arxiv_2407_10005.integral_pgdPred_add_attResidual_sq`,
  `Papers.arxiv_2407_10005.integral_wpgdPred_add_ssmResidual_sq`:
  orthogonal expectation splitting for `pgdPred + attResidual` and `wpgdPred + ssmResidual`.
- `Papers.arxiv_2407_10005.integrable_attResidual_sq`:
  square-integrability of `attResidual`.
- `Papers.arxiv_2407_10005.integrable_wpgd_exchangeable_terms`:
  integrability of WPGD fluctuation and exchangeability terms.
- `Papers.arxiv_2407_10005.integrable_pgdRisk_terms`:
  integrability and signal-noise orthogonality for the quadratic expansion of `pgdRisk`.

## Source correspondence

- `app/simplified.tex`:
  `\eqref{risk gap}`, `\eqref{risk gap ssm}`, `\eqref{cvx eq 1}`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix
open scoped Matrix NNReal

namespace Papers.arxiv_2407_10005

section MonomialPoly

variable {Ω : Type*} {n d : ℕ}

private inductive IsMonomialPoly
    {X : Ω → Matrix (Fin n) (Fin d) ℝ} {x β : Ω → Fin d → ℝ}
    {ξ : Ω → Fin n → ℝ} {ξ_query : Ω → ℝ} (p : ℕ → ℕ → Prop) : (Ω → ℝ) → Prop
  | monomial {l k : ℕ} (hlk : p l k)
      (idx_ξ : Fin l → Fin (n + 1)) (idx_d : Fin k → DataCoordIdx n d) :
      IsMonomialPoly p
        (fun ω ↦ (∏ r : Fin l, noiseCoord (ξ ω) (ξ_query ω) (idx_ξ r)) *
          (∏ s : Fin k, dataCoord (X ω) (x ω) (β ω) (idx_d s)))
  | zero : IsMonomialPoly p (fun _ ↦ 0)
  | add {f g : Ω → ℝ} : IsMonomialPoly p f → IsMonomialPoly p g →
      IsMonomialPoly p (fun ω ↦ f ω + g ω)
  | sub {f g : Ω → ℝ} : IsMonomialPoly p f → IsMonomialPoly p g →
      IsMonomialPoly p (fun ω ↦ f ω - g ω)
  | const_mul (c : ℝ) {f : Ω → ℝ} : IsMonomialPoly p f → IsMonomialPoly p (fun ω ↦ c * f ω)
  | ext_eq {f g : Ω → ℝ} : IsMonomialPoly p f → (∀ ω, f ω = g ω) → IsMonomialPoly p g

private lemma IsMonomialPoly.sum {ι : Type*} {p : ℕ → ℕ → Prop}
    {X : Ω → Matrix (Fin n) (Fin d) ℝ} {x β : Ω → Fin d → ℝ}
    {ξ : Ω → Fin n → ℝ} {ξ_query : Ω → ℝ} (s : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s,
      IsMonomialPoly (X := X) (x := x) (β := β) (ξ := ξ) (ξ_query := ξ_query) p (f i)) :
    IsMonomialPoly (X := X) (x := x) (β := β) (ξ := ξ) (ξ_query := ξ_query) p
      (fun ω ↦ ∑ i ∈ s, f i ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact IsMonomialPoly.zero.ext_eq fun _ ↦ by simp
  | @insert a s ha ih =>
    exact (IsMonomialPoly.add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))).ext_eq fun ω ↦
        (Finset.sum_insert (f := fun i ↦ f i ω) ha).symm

private lemma IsMonomialPoly.mul {p₁ p₂ p₃ : ℕ → ℕ → Prop}
    {X : Ω → Matrix (Fin n) (Fin d) ℝ} {x β : Ω → Fin d → ℝ}
    {ξ : Ω → Fin n → ℝ} {ξ_query : Ω → ℝ}
    (hp : ∀ l₁ k₁ l₂ k₂, p₁ l₁ k₁ → p₂ l₂ k₂ → p₃ (l₁ + l₂) (k₁ + k₂)) {f g : Ω → ℝ}
    (hf : IsMonomialPoly (X := X) (x := x) (β := β) (ξ := ξ) (ξ_query := ξ_query) p₁ f)
    (hg : IsMonomialPoly (X := X) (x := x) (β := β) (ξ := ξ) (ξ_query := ξ_query) p₂ g) :
    IsMonomialPoly (X := X) (x := x) (β := β) (ξ := ξ) (ξ_query := ξ_query) p₃
      (fun ω ↦ f ω * g ω) := by
  induction hf generalizing g with
  | monomial hlk₁ idx_ξ₁ idx_d₁ =>
    induction hg with
    | monomial hlk₂ idx_ξ₂ idx_d₂ =>
      refine (IsMonomialPoly.monomial (hp _ _ _ _ hlk₁ hlk₂)
        (Fin.append idx_ξ₁ idx_ξ₂) (Fin.append idx_d₁ idx_d₂)).ext_eq fun ω ↦ ?_
      simp only [Fin.prod_univ_add, Fin.append_left, Fin.append_right]; ring
    | zero => exact IsMonomialPoly.zero.ext_eq fun _ ↦ by ring
    | add _ _ ih₁ ih₂ => exact (ih₁.add ih₂).ext_eq fun _ ↦ by ring
    | sub _ _ ih₁ ih₂ => exact (ih₁.sub ih₂).ext_eq fun _ ↦ by ring
    | const_mul c _ ih => exact (ih.const_mul c).ext_eq fun _ ↦ by ring
    | ext_eq _ hgg' ih => exact ih.ext_eq fun ω ↦ by rw [hgg' ω]
  | zero => exact IsMonomialPoly.zero.ext_eq fun _ ↦ by ring
  | add _ _ ihf₁ ihf₂ => exact ((ihf₁ hg).add (ihf₂ hg)).ext_eq fun _ ↦ by ring
  | sub _ _ ihf₁ ihf₂ => exact ((ihf₁ hg).sub (ihf₂ hg)).ext_eq fun _ ↦ by ring
  | const_mul c _ ihf => exact ((ihf hg).const_mul c).ext_eq fun _ ↦ by ring
  | ext_eq _ hff' ihf => exact (ihf hg).ext_eq fun ω ↦ by rw [hff' ω]

private lemma IsMonomialPoly.sq {p₁ p₂ : ℕ → ℕ → Prop}
    {X : Ω → Matrix (Fin n) (Fin d) ℝ} {x β : Ω → Fin d → ℝ}
    {ξ : Ω → Fin n → ℝ} {ξ_query : Ω → ℝ}
    (hp : ∀ l₁ k₁ l₂ k₂, p₁ l₁ k₁ → p₁ l₂ k₂ → p₂ (l₁ + l₂) (k₁ + k₂)) {f : Ω → ℝ}
    (hf : IsMonomialPoly (X := X) (x := x) (β := β) (ξ := ξ) (ξ_query := ξ_query) p₁ f) :
    IsMonomialPoly (X := X) (x := x) (β := β) (ξ := ξ) (ξ_query := ξ_query) p₂
      (fun ω ↦ (f ω) ^ 2) := (hf.mul hp hf).ext_eq fun _ ↦ by ring

private lemma IsMonomialPoly.weaken {p₁ p₂ : ℕ → ℕ → Prop}
    {X : Ω → Matrix (Fin n) (Fin d) ℝ} {x β : Ω → Fin d → ℝ}
    {ξ : Ω → Fin n → ℝ} {ξ_query : Ω → ℝ} (hp : ∀ l k, p₁ l k → p₂ l k) {f : Ω → ℝ}
    (hf : IsMonomialPoly (X := X) (x := x) (β := β) (ξ := ξ) (ξ_query := ξ_query) p₁ f) :
    IsMonomialPoly (X := X) (x := x) (β := β) (ξ := ξ) (ξ_query := ξ_query) p₂ f := by
  induction hf with
  | monomial hlk idx_ξ idx_d => exact IsMonomialPoly.monomial (hp _ _ hlk) idx_ξ idx_d
  | zero => exact IsMonomialPoly.zero
  | add _ _ ihf ihg => exact ihf.add ihg
  | sub _ _ ihf ihg => exact ihf.sub ihg
  | const_mul c _ ihf => exact ihf.const_mul c
  | ext_eq _ hfg ihf => exact ihf.ext_eq hfg

private lemma isMonomialPoly_noiseCoord {p : ℕ → ℕ → Prop}
    {X : Ω → Matrix (Fin n) (Fin d) ℝ} {x β : Ω → Fin d → ℝ}
    {ξ : Ω → Fin n → ℝ} {ξ_query : Ω → ℝ} (hp : p 1 0) (r : Fin (n + 1)) :
    IsMonomialPoly (X := X) (x := x) (β := β) (ξ := ξ) (ξ_query := ξ_query) p
      (fun ω ↦ noiseCoord (ξ ω) (ξ_query ω) r) :=
  (IsMonomialPoly.monomial hp (fun _ : Fin 1 ↦ r) Fin.elim0).ext_eq fun _ ↦ by simp

private lemma isMonomialPoly_dataCoord {p : ℕ → ℕ → Prop}
    {X : Ω → Matrix (Fin n) (Fin d) ℝ} {x β : Ω → Fin d → ℝ}
    {ξ : Ω → Fin n → ℝ} {ξ_query : Ω → ℝ} (hp : p 0 1) (u : DataCoordIdx n d) :
    IsMonomialPoly (X := X) (x := x) (β := β) (ξ := ξ) (ξ_query := ξ_query) p
      (fun ω ↦ dataCoord (X ω) (x ω) (β ω) u) :=
  (IsMonomialPoly.monomial hp Fin.elim0 (fun _ : Fin 1 ↦ u)).ext_eq fun _ ↦ by simp

private lemma isMonomialPoly_X (X : Ω → Matrix (Fin n) (Fin d) ℝ) (x β : Ω → Fin d → ℝ)
    (ξ : Ω → Fin n → ℝ) (ξ_query : Ω → ℝ) (i : Fin n) (k : Fin d) :
    IsMonomialPoly (X := X) (x := x) (β := β) (ξ := ξ) (ξ_query := ξ_query)
      (fun _ k ↦ Odd k) (fun ω ↦ X ω i k) := isMonomialPoly_dataCoord odd_one (Sum.inl (i, k))

private lemma isMonomialPoly_x (X : Ω → Matrix (Fin n) (Fin d) ℝ) (x β : Ω → Fin d → ℝ)
    (ξ : Ω → Fin n → ℝ) (ξ_query : Ω → ℝ) (k : Fin d) :
    IsMonomialPoly (X := X) (x := x) (β := β) (ξ := ξ) (ξ_query := ξ_query)
      (fun _ k ↦ Odd k) (fun ω ↦ x ω k) := isMonomialPoly_dataCoord odd_one (Sum.inr (Sum.inl k))

private lemma isMonomialPoly_β (X : Ω → Matrix (Fin n) (Fin d) ℝ) (x β : Ω → Fin d → ℝ)
    (ξ : Ω → Fin n → ℝ) (ξ_query : Ω → ℝ) (k : Fin d) :
    IsMonomialPoly (X := X) (x := x) (β := β) (ξ := ξ) (ξ_query := ξ_query)
      (fun _ k ↦ Odd k) (fun ω ↦ β ω k) := isMonomialPoly_dataCoord odd_one (Sum.inr (Sum.inr k))

private lemma isMonomialPoly_X₀ (X : Ω → Matrix (Fin n) (Fin d) ℝ) (x β : Ω → Fin d → ℝ)
    (ξ : Ω → Fin n → ℝ) (ξ_query : Ω → ℝ) (i : Fin n) (k : Fin d) :
    IsMonomialPoly (X := X) (x := x) (β := β) (ξ := ξ) (ξ_query := ξ_query)
      (fun l k ↦ l = 0 ∧ Odd k) (fun ω ↦ X ω i k) :=
  isMonomialPoly_dataCoord ⟨rfl, odd_one⟩ (Sum.inl (i, k))

private lemma isMonomialPoly_x₀ (X : Ω → Matrix (Fin n) (Fin d) ℝ) (x β : Ω → Fin d → ℝ)
    (ξ : Ω → Fin n → ℝ) (ξ_query : Ω → ℝ) (k : Fin d) :
    IsMonomialPoly (X := X) (x := x) (β := β) (ξ := ξ) (ξ_query := ξ_query)
      (fun l k ↦ l = 0 ∧ Odd k) (fun ω ↦ x ω k) :=
  isMonomialPoly_dataCoord ⟨rfl, odd_one⟩ (Sum.inr (Sum.inl k))

private lemma isMonomialPoly_β₀ (X : Ω → Matrix (Fin n) (Fin d) ℝ) (x β : Ω → Fin d → ℝ)
    (ξ : Ω → Fin n → ℝ) (ξ_query : Ω → ℝ) (k : Fin d) :
    IsMonomialPoly (X := X) (x := x) (β := β) (ξ := ξ) (ξ_query := ξ_query)
      (fun l k ↦ l = 0 ∧ Odd k) (fun ω ↦ β ω k) :=
  isMonomialPoly_dataCoord ⟨rfl, odd_one⟩ (Sum.inr (Sum.inr k))

private lemma isMonomialPoly_ξ (X : Ω → Matrix (Fin n) (Fin d) ℝ) (x β : Ω → Fin d → ℝ)
    (ξ : Ω → Fin n → ℝ) (ξ_query : Ω → ℝ) (i : Fin n) :
    IsMonomialPoly (X := X) (x := x) (β := β) (ξ := ξ) (ξ_query := ξ_query)
      (fun l k ↦ Odd l ∧ Even k) (fun ω ↦ ξ ω i) :=
  (isMonomialPoly_noiseCoord ⟨odd_one, Even.zero⟩ i.castSucc).ext_eq fun _ ↦ by simp

private lemma isMonomialPoly_ξ_query (X : Ω → Matrix (Fin n) (Fin d) ℝ) (x β : Ω → Fin d → ℝ)
    (ξ : Ω → Fin n → ℝ) (ξ_query : Ω → ℝ) :
    IsMonomialPoly (X := X) (x := x) (β := β) (ξ := ξ) (ξ_query := ξ_query)
      (fun l k ↦ Odd l ∧ Even k) ξ_query :=
  (isMonomialPoly_noiseCoord ⟨odd_one, Even.zero⟩ (Fin.last n)).ext_eq fun _ ↦ by simp

private lemma isMonomialPoly_x_dot_β (X : Ω → Matrix (Fin n) (Fin d) ℝ) (x β : Ω → Fin d → ℝ)
    (ξ : Ω → Fin n → ℝ) (ξ_query : Ω → ℝ) :
    IsMonomialPoly (X := X) (x := x) (β := β) (ξ := ξ) (ξ_query := ξ_query)
      (fun l k ↦ l = 0 ∧ Even k) (fun ω ↦ x ω ⬝ᵥ β ω) :=
  (IsMonomialPoly.sum Finset.univ fun k _ ↦
    (isMonomialPoly_x₀ X x β ξ ξ_query k).mul
      (p₃ := fun l k ↦ l = 0 ∧ Even k)
      (fun _ _ _ _ ⟨hl₁, hk₁⟩ ⟨hl₂, hk₂⟩ ↦ ⟨by simp [hl₁, hl₂], hk₁.add_odd hk₂⟩)
      (isMonomialPoly_β₀ X x β ξ ξ_query k)).ext_eq fun _ ↦ rfl

private lemma isMonomialPoly_x_W_XtX_β (X : Ω → Matrix (Fin n) (Fin d) ℝ) (x β : Ω → Fin d → ℝ)
    (ξ : Ω → Fin n → ℝ) (ξ_query : Ω → ℝ) (W : Matrix (Fin d) (Fin d) ℝ) :
    IsMonomialPoly (X := X) (x := x) (β := β) (ξ := ξ) (ξ_query := ξ_query)
      (fun l k ↦ l = 0 ∧ Even k)
      (fun ω ↦ x ω ⬝ᵥ (W * (X ω)ᵀ * X ω).mulVec (β ω)) := by
  refine (IsMonomialPoly.sum Finset.univ fun i _ ↦
    (IsMonomialPoly.sum Finset.univ fun k _ ↦ IsMonomialPoly.sum Finset.univ fun l _ ↦
      ((isMonomialPoly_x₀ X x β ξ ξ_query k).mul
        (p₃ := fun l k ↦ l = 0 ∧ Even k)
        (fun _ _ _ _ ⟨hl₁, hk₁⟩ ⟨hl₂, hk₂⟩ ↦ ⟨by simp [hl₁, hl₂], hk₁.add_odd hk₂⟩)
        (isMonomialPoly_X₀ X x β ξ ξ_query i l)).const_mul (W k l)).mul
      (p₃ := fun l k ↦ l = 0 ∧ Even k)
      (fun _ _ _ _ ⟨hl₁, hk₁⟩ ⟨hl₂, hk₂⟩ ↦ ⟨by simp [hl₁, hl₂], hk₁.add hk₂⟩)
      (IsMonomialPoly.sum Finset.univ fun m _ ↦
        (isMonomialPoly_X₀ X x β ξ ξ_query i m).mul
          (p₃ := fun l k ↦ l = 0 ∧ Even k)
          (fun _ _ _ _ ⟨hl₁, hm₁⟩ ⟨hl₂, hm₂⟩ ↦ ⟨by simp [hl₁, hl₂], hm₁.add_odd hm₂⟩)
          (isMonomialPoly_β₀ X x β ξ ξ_query m))).ext_eq fun ω ↦ ?_
  simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun l _ ↦ by ring

private lemma isMonomialPoly_x_W_Xt_ξ (X : Ω → Matrix (Fin n) (Fin d) ℝ) (x β : Ω → Fin d → ℝ)
    (ξ : Ω → Fin n → ℝ) (ξ_query : Ω → ℝ) (W : Matrix (Fin d) (Fin d) ℝ) :
    IsMonomialPoly (X := X) (x := x) (β := β) (ξ := ξ) (ξ_query := ξ_query)
      (fun l k ↦ Odd l ∧ Even k)
      (fun ω ↦ x ω ⬝ᵥ (W * (X ω)ᵀ).mulVec (ξ ω)) := by
  refine (IsMonomialPoly.sum Finset.univ fun i _ ↦
    (isMonomialPoly_ξ X x β ξ ξ_query i).mul
      (p₃ := fun l k ↦ Odd l ∧ Even k)
      (fun _ _ _ _ ⟨hl₁, hk₁⟩ ⟨hl₂, hk₂⟩ ↦ ⟨by simpa [hl₂] using hl₁, hk₁.add hk₂⟩)
      (IsMonomialPoly.sum Finset.univ fun k _ ↦ IsMonomialPoly.sum Finset.univ fun l _ ↦
        ((isMonomialPoly_x₀ X x β ξ ξ_query k).mul
          (p₃ := fun l k ↦ l = 0 ∧ Even k)
          (fun _ _ _ _ ⟨hl₁, hk₁⟩ ⟨hl₂, hk₂⟩ ↦ ⟨by simp [hl₁, hl₂], hk₁.add_odd hk₂⟩)
          (isMonomialPoly_X₀ X x β ξ ξ_query i l)).const_mul (W k l))).ext_eq fun ω ↦ ?_
  simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ ↦ by ring

private lemma isMonomialPoly_linearDemoLabels (X : Ω → Matrix (Fin n) (Fin d) ℝ)
    (x β : Ω → Fin d → ℝ) (ξ : Ω → Fin n → ℝ) (ξ_query : Ω → ℝ) (i : Fin n) :
    IsMonomialPoly (X := X) (x := x) (β := β) (ξ := ξ) (ξ_query := ξ_query) (fun _ k ↦ Even k)
      (fun ω ↦ linearDemoLabels (X ω) (β ω) (ξ ω) i) :=
  ((IsMonomialPoly.sum Finset.univ fun k _ ↦
    (isMonomialPoly_X X x β ξ ξ_query i k).mul (fun _ _ _ _ hk₁ hk₂ ↦ hk₁.add_odd hk₂)
      (isMonomialPoly_β X x β ξ ξ_query k)).add
    ((isMonomialPoly_ξ X x β ξ ξ_query i).weaken (fun _ _ ⟨_, hk⟩ ↦ hk))).ext_eq
    fun _ ↦ by simp [linearDemoLabels_apply, dotProduct]

private lemma isMonomialPoly_linearQueryLabel (X : Ω → Matrix (Fin n) (Fin d) ℝ)
    (x β : Ω → Fin d → ℝ) (ξ : Ω → Fin n → ℝ) (ξ_query : Ω → ℝ) :
    IsMonomialPoly (X := X) (x := x) (β := β) (ξ := ξ) (ξ_query := ξ_query) (fun _ k ↦ Even k)
      (fun ω ↦ linearQueryLabel (x ω) (β ω) (ξ_query ω)) :=
  ((IsMonomialPoly.sum Finset.univ fun k _ ↦
    (isMonomialPoly_x X x β ξ ξ_query k).mul (fun _ _ _ _ hk₁ hk₂ ↦ hk₁.add_odd hk₂)
      (isMonomialPoly_β X x β ξ ξ_query k)).add
    ((isMonomialPoly_ξ_query X x β ξ ξ_query).weaken (fun _ _ ⟨_, hk⟩ ↦ hk))).ext_eq
    fun _ ↦ by simp [linearQueryLabel_def, dotProduct]

private lemma isMonomialPoly_demoTerm (X : Ω → Matrix (Fin n) (Fin d) ℝ)
    (x β : Ω → Fin d → ℝ) (ξ : Ω → Fin n → ℝ) (ξ_query : Ω → ℝ)
    (W : Matrix (Fin d) (Fin d) ℝ) (i : Fin n) :
    IsMonomialPoly (X := X) (x := x) (β := β) (ξ := ξ) (ξ_query := ξ_query) (fun _ k ↦ Even k)
      (fun ω ↦ (x ω ⬝ᵥ W.mulVec (X ω i)) * linearDemoLabels (X ω) (β ω) (ξ ω) i) := by
  have hxW : IsMonomialPoly (X := X) (x := x) (β := β) (ξ := ξ) (ξ_query := ξ_query)
      (fun _ k ↦ Even k) (fun ω ↦ x ω ⬝ᵥ W.mulVec (X ω i)) := by
    refine (IsMonomialPoly.sum Finset.univ fun k _ ↦ IsMonomialPoly.sum Finset.univ fun l _ ↦
      (((isMonomialPoly_x X x β ξ ξ_query k).mul (fun _ _ _ _ hk₁ hk₂ ↦ hk₁.add_odd hk₂)
        (isMonomialPoly_X X x β ξ ξ_query i l)).const_mul (W k l))).ext_eq fun ω ↦ ?_
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  exact hxW.mul (fun _ _ _ _ hk₁ hk₂ ↦ hk₁.add hk₂)
    (isMonomialPoly_linearDemoLabels X x β ξ ξ_query i)

private lemma isMonomialPoly_wpgdPred (X : Ω → Matrix (Fin n) (Fin d) ℝ)
    (x β : Ω → Fin d → ℝ) (ξ : Ω → Fin n → ℝ) (ξ_query : Ω → ℝ)
    (W : Matrix (Fin d) (Fin d) ℝ) (ω_w : Fin n → ℝ) :
    IsMonomialPoly (X := X) (x := x) (β := β) (ξ := ξ) (ξ_query := ξ_query) (fun _ k ↦ Even k)
      (fun ω ↦ wpgdPred W ω_w (X ω) (linearDemoLabels (X ω) (β ω) (ξ ω)) (x ω)) := by
  refine (IsMonomialPoly.sum Finset.univ fun i _ ↦
    (isMonomialPoly_demoTerm X x β ξ ξ_query W i).const_mul (ω_w i)).ext_eq fun ω ↦ ?_
  rw [wpgdPred_eq_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

private lemma isMonomialPoly_attResidual (X : Ω → Matrix (Fin n) (Fin d) ℝ)
    (x β : Ω → Fin d → ℝ) (ξ : Ω → Fin n → ℝ) (ξ_query : Ω → ℝ)
    (Wk Wq Wv : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (v : Fin (d + 1) → ℝ) :
    IsMonomialPoly (X := X) (x := x) (β := β) (ξ := ξ) (ξ_query := ξ_query) (fun _ k ↦ Odd k)
      (fun ω ↦ attResidual Wk Wq Wv v (X ω) (linearDemoLabels (X ω) (β ω) (ξ ω)) (x ω)) := by
  let W_bar := (Wq * Wkᵀ).submatrix Fin.castSucc Fin.castSucc
  let w₁ : Fin d → ℝ := fun k ↦ (Wq * Wkᵀ) k.castSucc (Fin.last d)
  let v₁ : Fin d → ℝ := fun k ↦ (Wv.mulVec v) k.castSucc
  let v_s : ℝ := (Wv.mulVec v) (Fin.last d)
  have h1 : IsMonomialPoly (X := X) (x := x) (β := β) (ξ := ξ) (ξ_query := ξ_query)
      (fun _ k ↦ Odd k) (fun ω ↦ x ω ⬝ᵥ (W_bar * (X ω)ᵀ * (X ω)).mulVec v₁) := by
    refine (IsMonomialPoly.sum Finset.univ fun k _ ↦
      (isMonomialPoly_x X x β ξ ξ_query k).mul (fun _ _ _ _ hk₁ hk₂ ↦ hk₁.add_even hk₂)
        (IsMonomialPoly.sum Finset.univ fun l' _ ↦
          (IsMonomialPoly.sum Finset.univ fun i _ ↦
            (IsMonomialPoly.sum Finset.univ fun l _ ↦
              (isMonomialPoly_X X x β ξ ξ_query i l).const_mul (W_bar k l)).mul
              (fun _ _ _ _ hk₁ hk₂ ↦ hk₁.add_odd hk₂)
              (isMonomialPoly_X X x β ξ ξ_query i l')).const_mul (v₁ l'))).ext_eq fun ω ↦ ?_
    simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; congr 1
    exact Finset.sum_congr rfl fun l' _ ↦ by ring
  have h2 : IsMonomialPoly (X := X) (x := x) (β := β) (ξ := ξ) (ξ_query := ξ_query)
      (fun _ k ↦ Odd k) (fun ω ↦ x ω ⬝ᵥ ((v_s *
        (linearDemoLabels (X ω) (β ω) (ξ ω) ⬝ᵥ linearDemoLabels (X ω) (β ω) (ξ ω))) • w₁)) := by
    refine (IsMonomialPoly.sum Finset.univ fun k _ ↦
      ((isMonomialPoly_x X x β ξ ξ_query k).mul (fun _ _ _ _ hk₁ hk₂ ↦ hk₁.add_even hk₂)
        (IsMonomialPoly.sum Finset.univ fun i _ ↦
          (isMonomialPoly_linearDemoLabels X x β ξ ξ_query i).sq
            (fun _ _ _ _ hk₁ hk₂ ↦ hk₁.add hk₂))).const_mul (v_s * w₁ k)).ext_eq fun ω ↦ ?_
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul, sq]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  refine (h1.add h2).ext_eq fun ω ↦ ?_
  rw [attResidual_def]; exact (dotProduct_add _ _ _).symm

private lemma isMonomialPoly_ssmResidual (X : Ω → Matrix (Fin n) (Fin d) ℝ)
    (x β : Ω → Fin d → ℝ) (ξ : Ω → Fin n → ℝ) (ξ_query : Ω → ℝ)
    (Wk Wq Wv : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (v : Fin (d + 1) → ℝ)
    (f : Fin (n + 1) → ℝ) :
    IsMonomialPoly (X := X) (x := x) (β := β) (ξ := ξ) (ξ_query := ξ_query) (fun _ k ↦ Odd k)
      (fun ω ↦ ssmResidual Wk Wq Wv v f (X ω) (linearDemoLabels (X ω) (β ω) (ξ ω)) (x ω)) := by
  have h1 : IsMonomialPoly (X := X) (x := x) (β := β) (ξ := ξ) (ξ_query := ξ_query)
      (fun _ k ↦ Odd k) (fun ω ↦ ssmCubicResidual Wk Wq Wv v f (X ω) (x ω)) :=
    (IsMonomialPoly.sum Finset.univ fun i _ ↦
      (IsMonomialPoly.sum Finset.univ fun j _ ↦
        (((IsMonomialPoly.sum Finset.univ fun k _ ↦
            (isMonomialPoly_x X x β ξ ξ_query k).const_mul (Wq k.castSucc j)).mul
          (p₃ := fun _ k ↦ Even k) (fun _ _ _ _ hk₁ hk₂ ↦ hk₁.add_odd hk₂)
          (IsMonomialPoly.sum Finset.univ fun l _ ↦
            (isMonomialPoly_X X x β ξ ξ_query i l).const_mul (Wk l.castSucc j))).mul
          (fun _ _ _ _ hk₁ hk₂ ↦ hk₁.add_odd hk₂)
          (IsMonomialPoly.sum Finset.univ fun l' _ ↦
            (isMonomialPoly_X X x β ξ ξ_query i l').const_mul (Wv l'.castSucc j))).const_mul
          (v j)).const_mul (ssmEffectiveOmega f i)).ext_eq fun _ ↦ (ssmCubicResidual_def ..).symm
  have h2 : IsMonomialPoly (X := X) (x := x) (β := β) (ξ := ξ) (ξ_query := ξ_query)
      (fun _ k ↦ Odd k)
      (fun ω ↦ ssmQuadResidual Wk Wq Wv v f (linearDemoLabels (X ω) (β ω) (ξ ω)) (x ω)) :=
    ((IsMonomialPoly.sum Finset.univ fun k _ ↦
      (isMonomialPoly_x X x β ξ ξ_query k).const_mul (ssmQuadWeight Wk Wq Wv v k)).mul
      (fun _ _ _ _ hk₁ hk₂ ↦ hk₁.add_even hk₂)
      (IsMonomialPoly.sum Finset.univ fun i _ ↦
        ((isMonomialPoly_linearDemoLabels X x β ξ ξ_query i).sq
          (fun _ _ _ _ hk₁ hk₂ ↦ hk₁.add hk₂)).const_mul (ssmEffectiveOmega f i))).ext_eq
      fun _ ↦ (ssmQuadResidual_def ..).symm
  exact (h1.add h2).ext_eq fun _ ↦ (ssmResidual_def ..).symm

section Integration

variable [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Matrix (Fin n) (Fin d) ℝ}
  {x β : Ω → Fin d → ℝ} {ξ : Ω → Fin n → ℝ} {ξ_query : Ω → ℝ}

private lemma IsMonomialPoly.integrable {p : ℕ → ℕ → Prop} {f : Ω → ℝ}
    (h_int : HasDataMoments P X x β)
    (h_noise : HasIndependentZeroOddNoise P X x β ξ ξ_query)
    (hf : IsMonomialPoly (X := X) (x := x) (β := β) (ξ := ξ) (ξ_query := ξ_query) p f) :
    Integrable f P := by
  induction hf with
  | monomial _ idx_ξ idx_d =>
    exact (integrable_and_integral_noiseCoord_prod_mul_dataCoord_prod h_int h_noise idx_ξ idx_d).1
  | zero => exact integrable_zero _ _ _
  | add _ _ ihf ihg => exact ihf.add ihg
  | sub _ _ ihf ihg => exact ihf.sub ihg
  | const_mul c _ ihf => exact ihf.const_mul c
  | ext_eq _ hfg ihf => have h := funext hfg; rwa [← h]

private lemma IsMonomialPoly.integral_eq_zero_of_odd_noise {p : ℕ → ℕ → Prop} {f : Ω → ℝ}
    (h_int : HasDataMoments P X x β)
    (h_noise : HasIndependentZeroOddNoise P X x β ξ ξ_query)
    (hp : ∀ l k, p l k → Odd l)
    (hf : IsMonomialPoly (X := X) (x := x) (β := β) (ξ := ξ) (ξ_query := ξ_query) p f) :
    ∫ ω, f ω ∂P = 0 := by
  induction hf with
  | monomial hlk idx_ξ idx_d =>
    rw [(integrable_and_integral_noiseCoord_prod_mul_dataCoord_prod h_int h_noise idx_ξ idx_d).2]
    rw [h_noise.2.2.2 _ idx_ξ (hp _ _ hlk), zero_mul]
  | zero => simp
  | add hf' hg' ihf ihg =>
    rw [integral_add (hf'.integrable h_int h_noise) (hg'.integrable h_int h_noise), ihf, ihg,
      add_zero]
  | sub hf' hg' ihf ihg =>
    rw [integral_sub (hf'.integrable h_int h_noise) (hg'.integrable h_int h_noise), ihf, ihg,
      sub_zero]
  | const_mul c _ ihf => rw [integral_const_mul, ihf, mul_zero]
  | ext_eq _ hfg ihf => have h := funext hfg; rwa [← h]

private lemma IsMonomialPoly.integral_eq_zero {p : ℕ → ℕ → Prop} {f : Ω → ℝ}
    (h_data : HasZeroOddDataMoments P X x β)
    (h_noise : HasIndependentZeroOddNoise P X x β ξ ξ_query)
    (hp : ∀ l k, p l k → Odd l ∨ Odd k)
    (hf : IsMonomialPoly (X := X) (x := x) (β := β) (ξ := ξ) (ξ_query := ξ_query) p f) :
    ∫ ω, f ω ∂P = 0 := by
  induction hf with
  | monomial hlk idx_ξ idx_d =>
    rw [(integrable_and_integral_noiseCoord_prod_mul_dataCoord_prod h_data.1 h_noise idx_ξ idx_d).2]
    rcases hp _ _ hlk with hl | hk
    · rw [h_noise.2.2.2 _ idx_ξ hl, zero_mul]
    · rw [h_data.2 _ idx_d hk, mul_zero]
  | zero => simp
  | add hf' hg' ihf ihg =>
    rw [integral_add (hf'.integrable h_data.1 h_noise) (hg'.integrable h_data.1 h_noise), ihf,
      ihg, add_zero]
  | sub hf' hg' ihf ihg =>
    rw [integral_sub (hf'.integrable h_data.1 h_noise) (hg'.integrable h_data.1 h_noise), ihf,
      ihg, sub_zero]
  | const_mul c _ ihf => rw [integral_const_mul, ihf, mul_zero]
  | ext_eq _ hfg ihf => have h := funext hfg; rwa [← h]

private lemma integral_sub_add_sq_eq_of_even_odd_data {g₀ r : Ω → ℝ}
    (h_data : HasZeroOddDataMoments P X x β)
    (h_noise : HasIndependentZeroOddNoise P X x β ξ ξ_query)
    (hg₀ : IsMonomialPoly (X := X) (x := x) (β := β) (ξ := ξ) (ξ_query := ξ_query)
      (fun _ k ↦ Even k) g₀)
    (hr : IsMonomialPoly (X := X) (x := x) (β := β) (ξ := ξ) (ξ_query := ξ_query)
      (fun _ k ↦ Odd k) r) :
    ∫ ω, (linearQueryLabel (x ω) (β ω) (ξ_query ω) - (g₀ ω + r ω)) ^ 2 ∂P =
      (∫ ω, (linearQueryLabel (x ω) (β ω) (ξ_query ω) - g₀ ω) ^ 2 ∂P) + ∫ ω, (r ω) ^ 2 ∂P := by
  have hd := (isMonomialPoly_linearQueryLabel X x β ξ ξ_query).sub hg₀
  let d_fn : Ω → ℝ := fun ω ↦ linearQueryLabel (x ω) (β ω) (ξ_query ω) - g₀ ω
  let c_fn : Ω → ℝ := fun ω ↦ 2 * (d_fn ω * r ω)
  let r2_fn : Ω → ℝ := fun ω ↦ (r ω) ^ 2
  have hd2_int : Integrable (fun ω ↦ (d_fn ω) ^ 2) P :=
    (hd.sq (p₂ := fun _ k ↦ Even k) fun _ _ _ _ hk₁ hk₂ ↦ hk₁.add hk₂).integrable
      h_data.1 h_noise
  have hr2_int : Integrable r2_fn P :=
    (hr.sq (p₂ := fun _ k ↦ Even k) fun _ _ _ _ hk₁ hk₂ ↦ hk₁.add_odd hk₂).integrable
      h_data.1 h_noise
  have hcross : IsMonomialPoly (X := X) (x := x) (β := β) (ξ := ξ) (ξ_query := ξ_query)
      (fun _ k ↦ Odd k) c_fn :=
    (hd.mul (fun _ _ _ _ hk₁ hk₂ ↦ hk₁.add_odd hk₂) hr).const_mul 2
  have hcross_int : Integrable c_fn P := hcross.integrable h_data.1 h_noise
  have hsplit : ∀ ω, (linearQueryLabel (x ω) (β ω) (ξ_query ω) - (g₀ ω + r ω)) ^ 2 =
      ((d_fn ω) ^ 2 - c_fn ω) + r2_fn ω := fun ω ↦ by dsimp [d_fn, c_fn, r2_fn]; ring
  have hdsub : Integrable (fun ω ↦ (d_fn ω) ^ 2 - c_fn ω) P := hd2_int.sub hcross_int
  simp_rw [hsplit]
  rw [integral_add hdsub hr2_int, integral_sub hd2_int hcross_int,
    hcross.integral_eq_zero h_data h_noise (fun _ _ hk ↦ Or.inr hk), sub_zero]

/-- Orthogonal expectation splitting for `pgdPred + attResidual`. -/
theorem integral_pgdPred_add_attResidual_sq
    (h_data : HasZeroOddDataMoments P X x β)
    (h_noise : HasIndependentZeroOddNoise P X x β ξ ξ_query)
    (Wk Wq Wv : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (v : Fin (d + 1) → ℝ) :
    ∫ ω, (linearQueryLabel (x ω) (β ω) (ξ_query ω) -
        (pgdPred (attEffectiveWeight Wk Wq Wv v) (X ω) (linearDemoLabels (X ω) (β ω) (ξ ω))
          (x ω) +
          attResidual Wk Wq Wv v (X ω) (linearDemoLabels (X ω) (β ω) (ξ ω)) (x ω))) ^ 2 ∂P =
      pgdRisk P X x β ξ ξ_query (attEffectiveWeight Wk Wq Wv v) +
        ∫ ω, (attResidual Wk Wq Wv v (X ω) (linearDemoLabels (X ω) (β ω) (ξ ω)) (x ω)) ^ 2 ∂P :=
  integral_sub_add_sq_eq_of_even_odd_data h_data h_noise
    ((isMonomialPoly_wpgdPred X x β ξ ξ_query _ (fun _ ↦ 1)).ext_eq fun _ ↦ wpgdPred_ones _ _ _ _)
    (isMonomialPoly_attResidual X x β ξ ξ_query Wk Wq Wv v)

/-- Orthogonal expectation splitting for `wpgdPred + ssmResidual`. -/
theorem integral_wpgdPred_add_ssmResidual_sq
    (h_data : HasZeroOddDataMoments P X x β)
    (h_noise : HasIndependentZeroOddNoise P X x β ξ ξ_query)
    (Wk Wq Wv : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (v : Fin (d + 1) → ℝ)
    (f : Fin (n + 1) → ℝ) :
    ∫ ω, (linearQueryLabel (x ω) (β ω) (ξ_query ω) -
        (wpgdPred (ssmEffectiveWeight Wk Wq Wv v) (ssmEffectiveOmega f) (X ω)
          (linearDemoLabels (X ω) (β ω) (ξ ω)) (x ω) +
          ssmResidual Wk Wq Wv v f (X ω) (linearDemoLabels (X ω) (β ω) (ξ ω)) (x ω))) ^ 2 ∂P =
      wpgdRisk P X x β ξ ξ_query (ssmEffectiveWeight Wk Wq Wv v) (ssmEffectiveOmega f) +
        ∫ ω, (ssmResidual Wk Wq Wv v f (X ω) (linearDemoLabels (X ω) (β ω) (ξ ω)) (x ω)) ^ 2 ∂P :=
  integral_sub_add_sq_eq_of_even_odd_data h_data h_noise
    (isMonomialPoly_wpgdPred X x β ξ ξ_query _ _)
    (isMonomialPoly_ssmResidual X x β ξ ξ_query Wk Wq Wv v f)

/-- Integrability of `(attResidual ...)^2` under `HasDataMoments` and `HasIndependentZeroOddNoise`.
-/
theorem integrable_attResidual_sq
    (h_int : HasDataMoments P X x β)
    (h_noise : HasIndependentZeroOddNoise P X x β ξ ξ_query)
    (Wk Wq Wv : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (v : Fin (d + 1) → ℝ) :
    Integrable (fun ω ↦
      (attResidual Wk Wq Wv v (X ω) (linearDemoLabels (X ω) (β ω) (ξ ω)) (x ω)) ^ 2) P :=
  ((isMonomialPoly_attResidual X x β ξ ξ_query Wk Wq Wv v).sq
    (p₂ := fun _ k ↦ Even k) fun _ _ _ _ hk₁ hk₂ ↦ hk₁.add_odd hk₂).integrable h_int h_noise

/-- Individual demo-term product integrability for `wpgdRisk` exchangeability expansions. -/
theorem integrable_wpgd_demoTerm_products
    (h_int : HasDataMoments P X x β)
    (h_noise : HasIndependentZeroOddNoise P X x β ξ ξ_query)
    (W : Matrix (Fin d) (Fin d) ℝ) :
    let Z_i : Fin n → Ω → ℝ := fun i ω ↦
      (x ω ⬝ᵥ W.mulVec (X ω i)) * linearDemoLabels (X ω) (β ω) (ξ ω) i
    let y_q : Ω → ℝ := fun ω ↦ linearQueryLabel (x ω) (β ω) (ξ_query ω)
    (∀ i : Fin n, Integrable (fun ω ↦ y_q ω * Z_i i ω) P) ∧
    (∀ i j : Fin n, Integrable (fun ω ↦ Z_i i ω * Z_i j ω) P) := by
  dsimp only
  let Z_i : Fin n → Ω → ℝ := fun i ω ↦
    (x ω ⬝ᵥ W.mulVec (X ω i)) * linearDemoLabels (X ω) (β ω) (ξ ω) i
  let y_q : Ω → ℝ := fun ω ↦ linearQueryLabel (x ω) (β ω) (ξ_query ω)
  have hZ : ∀ i, IsMonomialPoly (X := X) (x := x) (β := β) (ξ := ξ) (ξ_query := ξ_query)
      (fun _ k ↦ Even k) (Z_i i) := fun i ↦ isMonomialPoly_demoTerm X x β ξ ξ_query W i
  have hy : IsMonomialPoly (X := X) (x := x) (β := β) (ξ := ξ) (ξ_query := ξ_query)
      (fun _ k ↦ Even k) y_q := isMonomialPoly_linearQueryLabel X x β ξ ξ_query
  exact ⟨fun i ↦ (hy.mul (p₃ := fun _ k ↦ Even k)
      (fun _ _ _ _ hk₁ hk₂ ↦ hk₁.add hk₂) (hZ i)).integrable h_int h_noise,
    fun i j ↦ ((hZ i).mul (p₃ := fun _ k ↦ Even k)
      (fun _ _ _ _ hk₁ hk₂ ↦ hk₁.add hk₂) (hZ j)).integrable h_int h_noise⟩

/-- Integrability toolkit for `wpgdRisk` fluctuation and exchangeability moment expansions. -/
theorem integrable_wpgd_exchangeable_terms
    (h_int : HasDataMoments P X x β)
    (h_noise : HasIndependentZeroOddNoise P X x β ξ ξ_query)
    (W : Matrix (Fin d) (Fin d) ℝ) (ω_w : Fin n → ℝ) (c : ℝ) :
    let Z_i : Fin n → Ω → ℝ := fun i ω ↦
      (x ω ⬝ᵥ W.mulVec (X ω i)) * linearDemoLabels (X ω) (β ω) (ξ ω) i
    let y_q : Ω → ℝ := fun ω ↦ linearQueryLabel (x ω) (β ω) (ξ_query ω)
    let Δ : Ω → ℝ := fun ω ↦ ∑ i : Fin n, (ω_w i - c) * Z_i i ω
    let g₀ : Ω → ℝ := fun ω ↦
      pgdPred (c • W) (X ω) (linearDemoLabels (X ω) (β ω) (ξ ω)) (x ω)
    Integrable (fun ω ↦ (y_q ω - g₀ ω) ^ 2) P ∧
    Integrable (fun ω ↦ (Δ ω) ^ 2) P ∧
    Integrable (fun ω ↦ 2 * ((y_q ω - g₀ ω) * Δ ω)) P ∧
    Integrable (fun ω ↦ ∑ i : Fin n, (ω_w i - c) * (y_q ω * Z_i i ω)) P ∧
    Integrable (fun ω ↦ ∑ i : Fin n, (ω_w i - c) * (g₀ ω * Z_i i ω)) P ∧
    (∀ i j : Fin n, Integrable (fun ω ↦ c * (Z_i i ω * Z_i j ω)) P) := by
  dsimp only
  let Z_i : Fin n → Ω → ℝ := fun i ω ↦
    (x ω ⬝ᵥ W.mulVec (X ω i)) * linearDemoLabels (X ω) (β ω) (ξ ω) i
  let y_q : Ω → ℝ := fun ω ↦ linearQueryLabel (x ω) (β ω) (ξ_query ω)
  let δ : Fin n → ℝ := fun i ↦ ω_w i - c
  let Δ : Ω → ℝ := fun ω ↦ ∑ i : Fin n, δ i * Z_i i ω
  let g₀ : Ω → ℝ := fun ω ↦ pgdPred (c • W) (X ω) (linearDemoLabels (X ω) (β ω) (ξ ω)) (x ω)
  have hZ : ∀ i, IsMonomialPoly (X := X) (x := x) (β := β) (ξ := ξ) (ξ_query := ξ_query)
      (fun _ k ↦ Even k) (Z_i i) := fun i ↦ isMonomialPoly_demoTerm X x β ξ ξ_query W i
  have hy : IsMonomialPoly (X := X) (x := x) (β := β) (ξ := ξ) (ξ_query := ξ_query)
      (fun _ k ↦ Even k) y_q := isMonomialPoly_linearQueryLabel X x β ξ ξ_query
  have hg₀ : IsMonomialPoly (X := X) (x := x) (β := β) (ξ := ξ) (ξ_query := ξ_query)
      (fun _ k ↦ Even k) g₀ :=
    (isMonomialPoly_wpgdPred X x β ξ ξ_query (c • W) (fun _ ↦ 1)).ext_eq fun _ ↦
      wpgdPred_ones _ _ _ _
  have hΔ : IsMonomialPoly (X := X) (x := x) (β := β) (ξ := ξ) (ξ_query := ξ_query)
      (fun _ k ↦ Even k) Δ := IsMonomialPoly.sum Finset.univ fun i _ ↦ (hZ i).const_mul (δ i)
  have hd := hy.sub hg₀
  refine ⟨?_, ?_, ?_, ?_, ?_, fun i j ↦ ?_⟩
  · exact (hd.sq (p₂ := fun _ k ↦ Even k) fun _ _ _ _ hk₁ hk₂ ↦ hk₁.add hk₂).integrable
      h_int h_noise
  · exact (hΔ.sq (p₂ := fun _ k ↦ Even k) fun _ _ _ _ hk₁ hk₂ ↦ hk₁.add hk₂).integrable
      h_int h_noise
  · exact ((hd.mul (p₃ := fun _ k ↦ Even k) (fun _ _ _ _ hk₁ hk₂ ↦ hk₁.add hk₂) hΔ).const_mul
      2).integrable h_int h_noise
  · exact (IsMonomialPoly.sum Finset.univ fun i _ ↦
      (hy.mul (p₃ := fun _ k ↦ Even k) (fun _ _ _ _ hk₁ hk₂ ↦ hk₁.add hk₂) (hZ i)).const_mul
        (δ i)).integrable h_int h_noise
  · exact (IsMonomialPoly.sum Finset.univ fun i _ ↦
      (hg₀.mul (p₃ := fun _ k ↦ Even k) (fun _ _ _ _ hk₁ hk₂ ↦ hk₁.add hk₂) (hZ i)).const_mul
        (δ i)).integrable h_int h_noise
  · exact (((hZ i).mul (p₃ := fun _ k ↦ Even k) (fun _ _ _ _ hk₁ hk₂ ↦ hk₁.add hk₂)
      (hZ j)).const_mul c).integrable h_int h_noise

/-- Integrability and signal-noise orthogonality for the quadratic expansion of `pgdRisk` under
`HasDataMoments` and `HasIndependentZeroOddNoise`. -/
theorem integrable_pgdRisk_terms
    (h_int : HasDataMoments P X x β)
    (h_noise : HasIndependentZeroOddNoise P X x β ξ ξ_query)
    (W : Matrix (Fin d) (Fin d) ℝ) :
    let sig : Ω → ℝ := fun ω ↦
      x ω ⬝ᵥ β ω - x ω ⬝ᵥ (W * (X ω)ᵀ * X ω).mulVec (β ω)
    let noi : Ω → ℝ := fun ω ↦
      ξ_query ω - x ω ⬝ᵥ (W * (X ω)ᵀ).mulVec (ξ ω)
    Integrable (fun ω ↦ (sig ω) ^ 2) P ∧
    Integrable (fun ω ↦ (noi ω) ^ 2) P ∧
    Integrable (fun ω ↦ 2 * (sig ω * noi ω)) P ∧
    Integrable (fun ω ↦ (x ω ⬝ᵥ (W * (X ω)ᵀ * X ω).mulVec (β ω)) ^ 2) P ∧
    Integrable (fun ω ↦ (x ω ⬝ᵥ β ω) ^ 2) P ∧
    Integrable (fun ω ↦ 2 * ((x ω ⬝ᵥ β ω) * (x ω ⬝ᵥ (W * (X ω)ᵀ * X ω).mulVec (β ω)))) P ∧
    Integrable (fun ω ↦ (x ω ⬝ᵥ (W * (X ω)ᵀ).mulVec (ξ ω)) ^ 2) P ∧
    Integrable (fun ω ↦ (ξ_query ω) ^ 2) P ∧
    Integrable (fun ω ↦ 2 * (ξ_query ω * (x ω ⬝ᵥ (W * (X ω)ᵀ).mulVec (ξ ω)))) P ∧
    ∫ ω, sig ω * noi ω ∂P = 0 := by
  dsimp only
  have hxb := isMonomialPoly_x_dot_β X x β ξ ξ_query
  have hxW := isMonomialPoly_x_W_XtX_β X x β ξ ξ_query W
  have hsig := hxb.sub hxW
  have hξq := isMonomialPoly_ξ_query X x β ξ ξ_query
  have hxWξ := isMonomialPoly_x_W_Xt_ξ X x β ξ ξ_query W
  have hnoi := hξq.sub hxWξ
  have hsig_noi := hsig.mul (p₃ := fun l k ↦ Odd l ∧ Even k)
    (fun l₁ k₁ l₂ k₂ ⟨hl₁, hk₁⟩ ⟨hl₂, hk₂⟩ ↦ ⟨by simpa [hl₁] using hl₂, hk₁.add hk₂⟩) hnoi
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hsig.sq (p₂ := fun _ k ↦ Even k) fun _ _ _ _ ⟨_, hk₁⟩ ⟨_, hk₂⟩ ↦
      hk₁.add hk₂).integrable h_int h_noise
  · exact (hnoi.sq (p₂ := fun _ k ↦ Even k) fun _ _ _ _ ⟨_, hk₁⟩ ⟨_, hk₂⟩ ↦
      hk₁.add hk₂).integrable h_int h_noise
  · exact (hsig_noi.const_mul 2).integrable h_int h_noise
  · exact (hxW.sq (p₂ := fun _ k ↦ Even k) fun _ _ _ _ ⟨_, hk₁⟩ ⟨_, hk₂⟩ ↦
      hk₁.add hk₂).integrable h_int h_noise
  · exact (hxb.sq (p₂ := fun _ k ↦ Even k) fun _ _ _ _ ⟨_, hk₁⟩ ⟨_, hk₂⟩ ↦
      hk₁.add hk₂).integrable h_int h_noise
  · exact ((hxb.mul (p₃ := fun _ k ↦ Even k) (fun _ _ _ _ ⟨_, hk₁⟩ ⟨_, hk₂⟩ ↦
      hk₁.add hk₂) hxW).const_mul 2).integrable h_int h_noise
  · exact (hxWξ.sq (p₂ := fun _ k ↦ Even k) fun _ _ _ _ ⟨_, hk₁⟩ ⟨_, hk₂⟩ ↦
      hk₁.add hk₂).integrable h_int h_noise
  · exact (hξq.sq (p₂ := fun _ k ↦ Even k) fun _ _ _ _ ⟨_, hk₁⟩ ⟨_, hk₂⟩ ↦
      hk₁.add hk₂).integrable h_int h_noise
  · exact ((hξq.mul (p₃ := fun _ k ↦ Even k) (fun _ _ _ _ ⟨_, hk₁⟩ ⟨_, hk₂⟩ ↦
      hk₁.add hk₂) hxWξ).const_mul 2).integrable h_int h_noise
  · exact hsig_noi.integral_eq_zero_of_odd_noise h_int h_noise fun _ _ ⟨hl, _⟩ ↦ hl

end Integration

end MonomialPoly

end Papers.arxiv_2407_10005
