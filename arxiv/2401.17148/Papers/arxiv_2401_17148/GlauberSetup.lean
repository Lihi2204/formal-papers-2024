module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pietro Caputo, Florentin Münch, Justin
   Salez, "Entropy and curvature: Beyond the Peres-Tetali conjecture", arXiv:2401.17148,
   https://arxiv.org/abs/2401.17148, DOI: https://doi.org/10.1090/tran/9395. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_17148.MainTheorem

/-!
# Glauber Dynamics: Setup and Combinatorial Metric (Section 3.4)

Foundational definitions and metric geometry for the Glauber dynamics (Gibbs sampler) in
Section 3.4 of Caputo, Münch, and Salez, *Entropy and curvature: beyond the Peres-Tetali
conjecture* (`arXiv:2401.17148`), formalized under standard Lean axioms:

1. **Glauber dynamics**: support space $\mathcal{X} = \{x \in \mathcal{S}^n : \pi(x) > 0\}$,
   single-site conditional laws $\pi_i(\sigma \mid x)$, the Glauber transition matrix
   `glauberMatrix`, stochasticity, reversibility, stationarity, and self-adjointness in
   $L^2(\pi|_{\mathcal{X}})$.
2. **Combinatorial distance**: $\dist(x, y) = \min\{k \in \mathbb{N} : P^k(x, y) > 0\}$ under
   single-coordinate connectedness `IsSingleCoordConnected`, `glauberMetricSpace`, and geodesic
   generation by single-coordinate flips `glauberGenSet`.

## Main declarations

* `Papers.arxiv_2401_17148.HasEntropicContraction.mono`.
* `Papers.arxiv_2401_17148.GlauberSupport`,
  `Papers.arxiv_2401_17148.glauberSupportDist`,
  `Papers.arxiv_2401_17148.glauberCond`,
  `Papers.arxiv_2401_17148.glauberMatrix`,
  `Papers.arxiv_2401_17148.isStochasticMatrix_glauberMatrix`,
  `Papers.arxiv_2401_17148.isReversibleMeasure_glauberMatrix`,
  `Papers.arxiv_2401_17148.isStationaryMeasure_glauberMatrix`,
  `Papers.arxiv_2401_17148.adjointMatrix_glauberMatrix`.
* `Papers.arxiv_2401_17148.IsSingleCoordConnected`,
  `Papers.arxiv_2401_17148.isSingleCoordConnected_of_pos`,
  `Papers.arxiv_2401_17148.glauberDist`,
  `Papers.arxiv_2401_17148.glauberMetricSpace`,
  `Papers.arxiv_2401_17148.glauberGenSet`,
  `Papers.arxiv_2401_17148.isGeneratingSet_glauberGenSet`.

## Source correspondence

* Section 3.4 (Glauber Dynamics):
  * Eq. (`def:Glauber`): `glauberCond`, `glauberMatrix`,
    `isStochasticMatrix_glauberMatrix`, `isReversibleMeasure_glauberMatrix`.
  * Combinatorial distance and single-coordinate generating pairs: `IsSingleCoordConnected`,
    `glauberDist`, `glauberMetricSpace`, `glauberGenSet`, `isGeneratingSet_glauberGenSet`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix
open Finset ProbabilityTheory

namespace Papers.arxiv_2401_17148

/-! ### 1. Glauber dynamics and support space -/

section GlauberSetup

private lemma matrix_pow_nonneg {X : Type*} [Fintype X] [DecidableEq X]
    {M : Matrix X X ℝ} (hM : ∀ x y, 0 ≤ M x y) (k : ℕ) (x y : X) :
    0 ≤ (M ^ k) x y := by
  induction k generalizing x with
  | zero => by_cases h : x = y <;> simp [h]
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply]
    exact Finset.sum_nonneg fun z _ ↦ mul_nonneg (hM x z) (ih z)

private lemma exists_pos_of_sum_pos {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    (h : 0 < ∑ i ∈ s, f i) : ∃ i ∈ s, 0 < f i := by
  by_contra hall
  push Not at hall
  exact not_lt_of_ge (Finset.sum_nonpos hall) h

/-- Monotonicity of entropic contraction in the contraction rate $\kappa$. -/
lemma HasEntropicContraction.mono {X : Type*} [Fintype X] {P : Matrix X X ℝ} {π : X → ℝ}
    {κ₁ κ₂ : ℝ} (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x)
    (hEC : HasEntropicContraction P π κ₂) (hκ : κ₁ ≤ κ₂) :
    HasEntropicContraction P π κ₁ := fun μ hμ ↦
  (hEC μ hμ).trans (mul_le_mul_of_nonneg_right (by linarith) (relEntropy_nonneg hμ hπ hπ_pos))

/-- Support $\mathcal{X} = \{x \in \mathcal{S}^n : \pi(x) > 0\}$ of a probability distribution
$\pi$ on $\mathcal{S}^n$. -/
abbrev GlauberSupport {n : ℕ} {S : Type*} (π : (Fin n → S) → ℝ) : Type _ :=
  {x : Fin n → S // 0 < π x}

/-- Restriction of $\pi$ to its support $\mathcal{X}$. -/
def glauberSupportDist {n : ℕ} {S : Type*} (π : (Fin n → S) → ℝ) : GlauberSupport π → ℝ :=
  fun x ↦ π x.1

/-- Definitional unfolding of `glauberSupportDist`. -/
lemma glauberSupportDist_def {n : ℕ} {S : Type*} (π : (Fin n → S) → ℝ) :
    glauberSupportDist π = fun x : GlauberSupport π ↦ π x.1 := by
  rfl

/-- Pointwise evaluation of `glauberSupportDist`. -/
@[simp, grind =]
lemma glauberSupportDist_apply {n : ℕ} {S : Type*} (π : (Fin n → S) → ℝ)
    (x : GlauberSupport π) : glauberSupportDist π x = π x.1 := by
  rfl

/-- Positivity of `glauberSupportDist` on the support $\mathcal{X}$. -/
lemma glauberSupportDist_pos {n : ℕ} {S : Type*} (π : (Fin n → S) → ℝ)
    (x : GlauberSupport π) : 0 < glauberSupportDist π x := by
  exact x.2

/-- Restricting a probability distribution $\pi$ to its support $\mathcal{X}$ yields a probability
distribution. -/
lemma isProbDist_glauberSupportDist {n : ℕ} {S : Type*} [Fintype S]
    {π : (Fin n → S) → ℝ} (hπ : IsProbDist π) : IsProbDist (glauberSupportDist π) := by
  classical
  refine ⟨fun x ↦ x.2.le, ?_⟩
  simp only [glauberSupportDist_apply]
  have hsub : ∑ x : GlauberSupport π, π x.1 =
      ∑ x ∈ Finset.univ.filter (fun x ↦ 0 < π x), π x :=
    (Finset.sum_subtype (Finset.univ.filter fun x ↦ 0 < π x) (fun _ ↦ by simp) π).symm
  rw [hsub, ← hπ.sum_eq_one]
  refine Finset.sum_subset (Finset.filter_subset _ _) fun x _ hx ↦ ?_
  have hle : π x ≤ 0 := not_lt.mp fun h ↦ hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  exact le_antisymm hle (hπ.nonneg x)

/-- Single-coordinate conditional law $\pi_i(\sigma \mid x) =
\pi(x^{i,\sigma}) / \sum_{\sigma' \in \mathcal{S}} \pi(x^{i,\sigma'})$. -/
noncomputable def glauberCond {n : ℕ} {S : Type*} [Fintype S]
    (π : (Fin n → S) → ℝ) (i : Fin n) (σ : S) (x : Fin n → S) : ℝ :=
  π (Function.update x i σ) / ∑ σ' : S, π (Function.update x i σ')

/-- Definitional unfolding of `glauberCond`. -/
lemma glauberCond_def {n : ℕ} {S : Type*} [Fintype S]
    (π : (Fin n → S) → ℝ) (i : Fin n) (σ : S) (x : Fin n → S) :
    glauberCond π i σ x = π (Function.update x i σ) / ∑ σ' : S, π (Function.update x i σ') := by
  rfl

/-- Nonnegativity of `glauberCond` for nonnegative weights $\pi$. -/
lemma glauberCond_nonneg {n : ℕ} {S : Type*} [Fintype S]
    {π : (Fin n → S) → ℝ} (hπ : ∀ z, 0 ≤ π z) (i : Fin n) (σ : S) (x : Fin n → S) :
    0 ≤ glauberCond π i σ x :=
  div_nonneg (hπ _) (Finset.sum_nonneg fun _ _ ↦ hπ _)

/-- Positivity of the normalizing denominator $\sum_{\sigma'} \pi(x^{i,\sigma'})$ for
$x \in \mathcal{X}$. -/
lemma glauberCond_denom_pos {n : ℕ} {S : Type*} [Fintype S]
    {π : (Fin n → S) → ℝ} (hπ : ∀ z, 0 ≤ π z) {x : Fin n → S} (hx : 0 < π x) (i : Fin n) :
    0 < ∑ σ' : S, π (Function.update x i σ') := by
  have hle : π (Function.update x i (x i)) ≤ ∑ σ' : S, π (Function.update x i σ') :=
    Finset.single_le_sum (fun _ _ ↦ hπ _) (Finset.mem_univ (x i))
  rw [Function.update_eq_self] at hle
  exact hx.trans_le hle

/-- The single-coordinate conditional law sums to $1$ for every $x \in \mathcal{X}$. -/
lemma sum_glauberCond_eq_one {n : ℕ} {S : Type*} [Fintype S]
    {π : (Fin n → S) → ℝ} (hπ : ∀ z, 0 ≤ π z) {x : Fin n → S} (hx : 0 < π x) (i : Fin n) :
    ∑ σ : S, glauberCond π i σ x = 1 := by
  simp only [glauberCond_def, ← Finset.sum_div]
  exact div_self (glauberCond_denom_pos hπ hx i).ne'

/-- Upper bound $\pi_i(\sigma \mid x) \le 1$ for every $x \in \mathcal{X}$. -/
lemma glauberCond_le_one {n : ℕ} {S : Type*} [Fintype S]
    {π : (Fin n → S) → ℝ} (hπ : ∀ z, 0 ≤ π z) {x : Fin n → S} (hx : 0 < π x)
    (i : Fin n) (σ : S) : glauberCond π i σ x ≤ 1 := by
  rw [glauberCond_def, div_le_one (glauberCond_denom_pos hπ hx i)]
  exact Finset.single_le_sum (fun _ _ ↦ hπ _) (Finset.mem_univ σ)

/-- Positivity of $\pi_i(\sigma \mid x)$ implies $x^{i, \sigma} \in \mathcal{X}$. -/
lemma pos_of_glauberCond_pos {n : ℕ} {S : Type*} [Fintype S]
    {π : (Fin n → S) → ℝ} (hπ : ∀ z, 0 ≤ π z) {i : Fin n} {σ : S} {x : Fin n → S}
    (hc : 0 < glauberCond π i σ x) : 0 < π (Function.update x i σ) := by
  rw [glauberCond_def] at hc
  by_contra hle
  have h0 : π (Function.update x i σ) = 0 := le_antisymm (not_lt.mp hle) (hπ _)
  simp [h0] at hc

/-- Invariance of $\pi_i(\cdot \mid x)$ when changing only the $i$-th coordinate of $x$. -/
lemma glauberCond_eq_of_update_eq {n : ℕ} {S : Type*} [Fintype S]
    (π : (Fin n → S) → ℝ) {i : Fin n} {x y : Fin n → S} (hxy : y = Function.update x i (y i))
    (σ : S) : glauberCond π i σ x = glauberCond π i σ y := by
  have hup (τ : S) : Function.update y i τ = Function.update x i τ := by
    rw [hxy, Function.update_idem]
  simp only [glauberCond_def, hup]

/-- Symmetry of single-coordinate updates: $y = x^{i, y_i}$ implies $x = y^{i, x_i}$. -/
lemma update_symm_of_update_eq {n : ℕ} {S : Type*} {i : Fin n} {x y : Fin n → S}
    (hxy : y = Function.update x i (y i)) : x = Function.update y i (x i) := by
  ext k
  by_cases hk : k = i
  · subst hk; simp
  · have h := congrFun hxy k
    simp only [Function.update_of_ne hk] at h ⊢
    exact h.symm

/-- Agreement off coordinate $i$ when $y = x^{i, y_i}$. -/
lemma apply_eq_of_update_eq_of_ne {n : ℕ} {S : Type*} {i j : Fin n} {x y : Fin n → S}
    (hxy : y = Function.update x i (y i)) (hji : j ≠ i) : y j = x j := by
  have h := congrFun hxy j
  simpa [Function.update_of_ne hji] using h

/-- Distinctness at coordinate $i$ when $x \ne y$ and $y = x^{i, y_i}$. -/
lemma apply_ne_of_update_eq {n : ℕ} {S : Type*} {i : Fin n} {x y : Fin n → S}
    (hne : x ≠ y) (hxy : y = Function.update x i (y i)) : x i ≠ y i := by
  intro heq
  apply hne
  rw [hxy, ← heq, Function.update_eq_self]

/-- Transition matrix of the Glauber dynamics (Gibbs sampler) for $\pi$ on its support
$\mathcal{X}$. -/
noncomputable def glauberMatrix {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (π : (Fin n → S) → ℝ) : Matrix (GlauberSupport π) (GlauberSupport π) ℝ :=
  Matrix.of fun x y ↦
    (1 / (n : ℝ)) * ∑ i : Fin n, ∑ σ : S,
      if y.1 = Function.update x.1 i σ then glauberCond π i σ x.1 else 0

/-- Definitional unfolding of `glauberMatrix`. -/
lemma glauberMatrix_def {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (π : (Fin n → S) → ℝ) :
    glauberMatrix π = Matrix.of fun x y ↦
      (1 / (n : ℝ)) * ∑ i : Fin n, ∑ σ : S,
        if y.1 = Function.update x.1 i σ then glauberCond π i σ x.1 else 0 := by
  rfl

/-- Pointwise evaluation of `glauberMatrix`. -/
lemma glauberMatrix_apply {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (π : (Fin n → S) → ℝ) (x y : GlauberSupport π) :
    glauberMatrix π x y =
      (1 / (n : ℝ)) * ∑ i : Fin n, ∑ σ : S,
        if y.1 = Function.update x.1 i σ then glauberCond π i σ x.1 else 0 := by
  rfl

/-- Entrywise formula for `glauberMatrix` collapsing the inner spin sum. -/
lemma glauberMatrix_apply_eq_sum_ite {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (π : (Fin n → S) → ℝ) (x y : GlauberSupport π) :
    glauberMatrix π x y =
      (1 / (n : ℝ)) * ∑ i : Fin n,
        if y.1 = Function.update x.1 i (y.1 i) then glauberCond π i (y.1 i) x.1 else 0 := by
  rw [glauberMatrix_apply]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hy : y.1 = Function.update x.1 i (y.1 i)
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hy h]
    rw [Finset.sum_eq_single (y.1 i) (fun σ _ hσ ↦ ?_) (by simp)]
    · exact ite_eq_left_iff.mpr fun h ↦ absurd hy h
    · exact ite_eq_right_iff.mpr fun heq ↦ absurd (by simpa using (congrFun heq i).symm) hσ
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hy]
    refine Finset.sum_eq_zero fun σ _ ↦ ?_
    refine ite_eq_right_iff.mpr fun heq ↦ ?_
    have hσ : y.1 i = σ := by simpa using congrFun heq i
    exact absurd (hσ ▸ heq) hy

private lemma glauberMatrix_nonneg {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    {π : (Fin n → S) → ℝ} (hπ : ∀ z, 0 ≤ π z) (x y : GlauberSupport π) :
    0 ≤ glauberMatrix π x y := by
  rw [glauberMatrix_apply]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by
    split_ifs <;> [exact glauberCond_nonneg hπ _ _ _; exact le_rfl])

/-- The Glauber transition matrix is row-stochastic whenever $n > 0$ and $\pi$ is a probability
distribution. -/
theorem isStochasticMatrix_glauberMatrix {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (hn : 0 < n) {π : (Fin n → S) → ℝ} (hπ : IsProbDist π) :
    IsStochasticMatrix (glauberMatrix π) := by
  refine ⟨fun x y ↦ glauberMatrix_nonneg hπ.nonneg x y, fun x ↦ ?_⟩
  simp only [glauberMatrix_apply, ← Finset.mul_sum]
  have hswap : (∑ y : GlauberSupport π, ∑ i : Fin n, ∑ σ : S,
        if y.1 = Function.update x.1 i σ then glauberCond π i σ x.1 else 0) =
      ∑ i : Fin n, ∑ σ : S, glauberCond π i σ x.1 := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
    by_cases hpos : 0 < π (Function.update x.1 i σ)
    · let z : GlauberSupport π := ⟨Function.update x.1 i σ, hpos⟩
      rw [Finset.sum_eq_single z (fun y _ hy ↦ ite_eq_right_iff.mpr fun heq ↦
        absurd (Subtype.ext heq) hy) (fun h ↦ absurd (Finset.mem_univ z) h)]
      exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h
    · have h0 : π (Function.update x.1 i σ) = 0 :=
        le_antisymm (not_lt.mp hpos) (hπ.nonneg _)
      have hc0 : glauberCond π i σ x.1 = 0 := by simp [glauberCond_def, h0]
      rw [hc0]
      exact Finset.sum_eq_zero fun y _ ↦ by split_ifs <;> rfl
  rw [hswap]
  have hi : ∑ i : Fin n, ∑ σ : S, glauberCond π i σ x.1 = (n : ℝ) := by
    simp [sum_glauberCond_eq_one hπ.nonneg x.2]
  rw [hi]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp [hn0]

/-- Reversibility of the Glauber dynamics with respect to $\pi|_{\mathcal{X}}$. -/
theorem isReversibleMeasure_glauberMatrix {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    {π : (Fin n → S) → ℝ} :
    IsReversibleMeasure (glauberMatrix π) (glauberSupportDist π) := by
  intro x y
  simp only [glauberSupportDist_apply, glauberMatrix_apply_eq_sum_ite]
  rw [mul_left_comm (π x.1) (1 / (n : ℝ)), mul_left_comm (π y.1) (1 / (n : ℝ))]
  congr 1
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hxy : y.1 = Function.update x.1 i (y.1 i)
  · have hyx : x.1 = Function.update y.1 i (x.1 i) := update_symm_of_update_eq hxy
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hxy h, ite_eq_left_iff.mpr fun h ↦ absurd hyx h]
    have hcond_eq (σ' : S) : Function.update x.1 i σ' = Function.update y.1 i σ' := by
      rw [hxy, Function.update_idem]
    simp only [glauberCond_def, hcond_eq]
    rw [Function.update_eq_self, ← hyx]
    ring
  · have hyx : x.1 ≠ Function.update y.1 i (x.1 i) := fun h ↦
      hxy (update_symm_of_update_eq h)
    simp [hxy, hyx]

/-- Stationarity of $\pi|_{\mathcal{X}}$ for the Glauber transition matrix. -/
theorem isStationaryMeasure_glauberMatrix {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (hn : 0 < n) {π : (Fin n → S) → ℝ} (hπ : IsProbDist π) :
    IsStationaryMeasure (glauberMatrix π) (glauberSupportDist π) := by
  rw [isStationaryMeasure_iff]
  ext y
  simp only [Matrix.vecMul, dotProduct]
  have hrev (x : GlauberSupport π) :
      glauberSupportDist π x * glauberMatrix π x y =
        glauberSupportDist π y * glauberMatrix π y x :=
    isReversibleMeasure_glauberMatrix x y
  simp_rw [hrev]
  rw [← Finset.mul_sum, (isStochasticMatrix_glauberMatrix hn hπ).row_sum y, mul_one]

/-- Self-adjointness of `glauberMatrix π` in $L^2(\pi|_{\mathcal{X}})$. -/
theorem adjointMatrix_glauberMatrix {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    {π : (Fin n → S) → ℝ} :
    adjointMatrix (glauberMatrix π) (glauberSupportDist π) = glauberMatrix π := by
  ext x y
  rw [adjointMatrix_apply]
  have hrev := isReversibleMeasure_glauberMatrix (π := π) x y
  have hx : glauberSupportDist π x ≠ 0 := (glauberSupportDist_pos π x).ne'
  calc
    (glauberSupportDist π x)⁻¹ * glauberMatrix π y x * glauberSupportDist π y
        = (glauberSupportDist π x)⁻¹ * (glauberSupportDist π y * glauberMatrix π y x) := by ring
    _ = (glauberSupportDist π x)⁻¹ * (glauberSupportDist π x * glauberMatrix π x y) := by
        rw [hrev]
    _ = glauberMatrix π x y := inv_mul_cancel_left₀ hx _

/-- Positive transition probability along any single-coordinate update within $\mathcal{X}$. -/
lemma glauberMatrix_pos_of_update {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (hn : 0 < n) {π : (Fin n → S) → ℝ} (hπ : ∀ z, 0 ≤ π z) {x y : GlauberSupport π}
    {i : Fin n} (hxy : y.1 = Function.update x.1 i (y.1 i)) :
    0 < glauberMatrix π x y := by
  rw [glauberMatrix_apply_eq_sum_ite]
  refine mul_pos (by positivity) (Finset.sum_pos' (fun j _ ↦ by
    split_ifs <;> [exact glauberCond_nonneg hπ _ _ _; exact le_rfl]) ⟨i, Finset.mem_univ _, ?_⟩)
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hxy h, glauberCond_def]
  exact div_pos (by rw [← hxy]; exact y.2) (glauberCond_denom_pos hπ x.2 i)

end GlauberSetup

/-! ### 2. Combinatorial distance on the Glauber support -/

section GlauberMetric

/-- Single-coordinate connectedness of the support $\mathcal{X} = \{x \in \mathcal{S}^n :
\pi(x) > 0\}$. -/
def IsSingleCoordConnected {n : ℕ} {S : Type*} (π : (Fin n → S) → ℝ) : Prop :=
  ∀ x y : GlauberSupport π, ∃ (k : ℕ) (γ : Fin (k + 1) → GlauberSupport π),
    γ 0 = x ∧ γ (Fin.last k) = y ∧
    ∀ t : Fin k, ∃ i : Fin n, (γ t.succ).1 = Function.update (γ t.castSucc).1 i ((γ t.succ).1 i)

/-- Definitional unfolding of `IsSingleCoordConnected`. -/
lemma isSingleCoordConnected_def {n : ℕ} {S : Type*} (π : (Fin n → S) → ℝ) :
    IsSingleCoordConnected π =
      (∀ x y : GlauberSupport π, ∃ (k : ℕ) (γ : Fin (k + 1) → GlauberSupport π),
        γ 0 = x ∧ γ (Fin.last k) = y ∧
        ∀ t : Fin k, ∃ i : Fin n,
          (γ t.succ).1 = Function.update (γ t.castSucc).1 i ((γ t.succ).1 i)) := by
  rfl

/-- Characterization of `IsSingleCoordConnected`. -/
@[simp, grind =]
lemma isSingleCoordConnected_iff {n : ℕ} {S : Type*} (π : (Fin n → S) → ℝ) :
    IsSingleCoordConnected π ↔
      ∀ x y : GlauberSupport π, ∃ (k : ℕ) (γ : Fin (k + 1) → GlauberSupport π),
        γ 0 = x ∧ γ (Fin.last k) = y ∧
        ∀ t : Fin k, ∃ i : Fin n,
          (γ t.succ).1 = Function.update (γ t.castSucc).1 i ((γ t.succ).1 i) := by
  rfl

/-- Any strictly positive weight function $\pi$ on $\mathcal{S}^n$ has single-coordinate
connected support. -/
lemma isSingleCoordConnected_of_pos {n : ℕ} {S : Type*} {π : (Fin n → S) → ℝ}
    (hπ_pos : ∀ x, 0 < π x) : IsSingleCoordConnected π := by
  rw [isSingleCoordConnected_iff]
  intro x y
  let γ : Fin (n + 1) → GlauberSupport π := fun k ↦
    ⟨fun i ↦ if i.1 < k.1 then y.1 i else x.1 i,
      hπ_pos (fun i ↦ if i.1 < k.1 then y.1 i else x.1 i)⟩
  refine ⟨n, γ, Subtype.ext (by ext i; simp [γ]),
    Subtype.ext (by ext i; simp [γ, i.2]), fun t ↦ ⟨t, ?_⟩⟩
  ext i
  dsimp only [γ]
  by_cases hi : i = t
  · subst hi; simp
  · simp only [Function.update_of_ne hi]
    have hiff : (i.1 < t.1 + 1) ↔ (i.1 < t.1) := by
      have hne_val : i.1 ≠ t.1 := fun h ↦ hi (Fin.ext h)
      omega
    simp [hiff]

/-- Irreducibility (reachability in finite steps) of `glauberMatrix π` under
`IsSingleCoordConnected`. -/
lemma exists_pow_pos_of_isSingleCoordConnected {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (hn : 0 < n) {π : (Fin n → S) → ℝ} (hπ : ∀ z, 0 ≤ π z) (hconn : IsSingleCoordConnected π)
    (x y : GlauberSupport π) : ∃ k : ℕ, 0 < (glauberMatrix π ^ k) x y := by
  obtain ⟨k, γ, h0, hk, hstep⟩ := (isSingleCoordConnected_iff π).mp hconn x y
  refine ⟨k, ?_⟩
  have hchain (m : ℕ) (hm : m ≤ k) :
      0 < (glauberMatrix π ^ m) (γ 0) (γ ⟨m, Nat.lt_succ_of_le hm⟩) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hm' : m ≤ k := Nat.le_of_lt hm
      obtain ⟨i, hi⟩ := hstep ⟨m, hm⟩
      have hpos_step : 0 < glauberMatrix π (γ ⟨m, Nat.lt_succ_of_le hm'⟩)
          (γ ⟨m + 1, Nat.lt_succ_of_le hm⟩) := glauberMatrix_pos_of_update hn hπ hi
      rw [pow_succ, Matrix.mul_apply]
      refine Finset.sum_pos' (fun z _ ↦ mul_nonneg
        (matrix_pow_nonneg (glauberMatrix_nonneg hπ) m _ z) (glauberMatrix_nonneg hπ z _))
        ⟨γ ⟨m, Nat.lt_succ_of_le hm'⟩, Finset.mem_univ _, mul_pos (ih hm') hpos_step⟩
  have hres := hchain k le_rfl
  change 0 < (glauberMatrix π ^ k) (γ 0) (γ (Fin.last k)) at hres
  rwa [h0, hk] at hres

/-- Combinatorial distance $\dist(x, y) = \min\{k \in \mathbb{N} : P^k(x, y) > 0\}$ on the
Glauber support $\mathcal{X}$. -/
noncomputable def glauberDist {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (hn : 0 < n) {π : (Fin n → S) → ℝ} (hπ : ∀ z, 0 ≤ π z) (hconn : IsSingleCoordConnected π)
    (x y : GlauberSupport π) : ℝ := by
  classical
  exact (Nat.find (exists_pow_pos_of_isSingleCoordConnected hn hπ hconn x y) : ℝ)

/-- Definitional unfolding of `glauberDist`. -/
lemma glauberDist_def {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (hn : 0 < n) {π : (Fin n → S) → ℝ} (hπ : ∀ z, 0 ≤ π z) (hconn : IsSingleCoordConnected π)
    (x y : GlauberSupport π) :
    glauberDist hn hπ hconn x y =
      by classical
         exact (Nat.find (exists_pow_pos_of_isSingleCoordConnected hn hπ hconn x y) : ℝ) := by
  rfl

private lemma glauberDistNat_le_of_pos {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (hn : 0 < n) {π : (Fin n → S) → ℝ} (hπ : ∀ z, 0 ≤ π z) (hconn : IsSingleCoordConnected π)
    {x y : GlauberSupport π} {k : ℕ} (hk : 0 < (glauberMatrix π ^ k) x y) :
    glauberDist hn hπ hconn x y ≤ (k : ℝ) := by
  classical
  rw [glauberDist_def]
  exact_mod_cast Nat.find_min' (exists_pow_pos_of_isSingleCoordConnected hn hπ hconn x y) hk

/-- Explicit `MetricSpace` on `GlauberSupport π` equipped with `glauberDist` (not registered as a
global instance to avoid diamonds). -/
@[instance_reducible]
noncomputable def glauberMetricSpace {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (hn : 0 < n) {π : (Fin n → S) → ℝ} (hπ : ∀ z, 0 ≤ π z) (hconn : IsSingleCoordConnected π) :
    MetricSpace (GlauberSupport π) where
  dist := glauberDist hn hπ hconn
  edist x y := ENNReal.ofReal (glauberDist hn hπ hconn x y)
  dist_self x := by
    classical
    rw [glauberDist_def, Nat.cast_eq_zero]
    exact Nat.eq_zero_of_le_zero
      (Nat.find_min' (exists_pow_pos_of_isSingleCoordConnected hn hπ hconn x x) (by simp))
  dist_comm x y := by
    classical
    have hpow_pos_iff (a b : GlauberSupport π) (k : ℕ) :
        0 < (glauberMatrix π ^ k) a b ↔ 0 < (glauberMatrix π ^ k) b a := by
      have hrev : π a.1 * (glauberMatrix π ^ k) a b = π b.1 * (glauberMatrix π ^ k) b a := by
        induction k generalizing a b with
        | zero =>
          by_cases hab : a = b
          · subst hab; simp
          · simp [Matrix.one_apply_ne hab, Matrix.one_apply_ne (Ne.symm hab)]
        | succ k ih =>
          calc
            π a.1 * (glauberMatrix π ^ (k + 1)) a b
                = π a.1 * ∑ z : GlauberSupport π,
                    (glauberMatrix π ^ k) a z * glauberMatrix π z b := by
                  rw [pow_succ, Matrix.mul_apply]
            _ = ∑ z : GlauberSupport π,
                  (π a.1 * (glauberMatrix π ^ k) a z) * glauberMatrix π z b := by
                  rw [Finset.mul_sum]
                  exact Finset.sum_congr rfl fun z _ ↦ by ring
            _ = ∑ z : GlauberSupport π,
                  (π z.1 * glauberMatrix π z b) * (glauberMatrix π ^ k) z a := by
                  refine Finset.sum_congr rfl fun z _ ↦ ?_
                  rw [ih a z]; ring
            _ = ∑ z : GlauberSupport π,
                  π b.1 * (glauberMatrix π b z * (glauberMatrix π ^ k) z a) := by
                  refine Finset.sum_congr rfl fun z _ ↦ ?_
                  have h2 := isReversibleMeasure_glauberMatrix (π := π) z b
                  simp only [glauberSupportDist_apply] at h2
                  rw [h2]; ring
            _ = π b.1 * (glauberMatrix π ^ (k + 1)) b a := by
                  rw [← Finset.mul_sum, pow_succ', Matrix.mul_apply]
      constructor <;> intro hk
      · have hmul : 0 < π a.1 * (glauberMatrix π ^ k) a b := mul_pos a.2 hk
        rw [hrev] at hmul; exact (mul_pos_iff_of_pos_left b.2).mp hmul
      · have hmul : 0 < π b.1 * (glauberMatrix π ^ k) b a := mul_pos b.2 hk
        rw [← hrev] at hmul; exact (mul_pos_iff_of_pos_left a.2).mp hmul
    simp only [glauberDist_def]; congr 1
    exact le_antisymm
      (Nat.find_min' (exists_pow_pos_of_isSingleCoordConnected hn hπ hconn x y)
        ((hpow_pos_iff x y _).mpr
          (Nat.find_spec (exists_pow_pos_of_isSingleCoordConnected hn hπ hconn y x))))
      (Nat.find_min' (exists_pow_pos_of_isSingleCoordConnected hn hπ hconn y x)
        ((hpow_pos_iff x y _).mp
          (Nat.find_spec (exists_pow_pos_of_isSingleCoordConnected hn hπ hconn x y))))
  dist_triangle x y z := by
    classical
    have hx := Nat.find_spec (exists_pow_pos_of_isSingleCoordConnected hn hπ hconn x y)
    have hy := Nat.find_spec (exists_pow_pos_of_isSingleCoordConnected hn hπ hconn y z)
    have hmul : 0 < (glauberMatrix π ^
        (Nat.find (exists_pow_pos_of_isSingleCoordConnected hn hπ hconn x y) +
          Nat.find (exists_pow_pos_of_isSingleCoordConnected hn hπ hconn y z))) x z := by
      rw [pow_add, Matrix.mul_apply]
      refine Finset.sum_pos' (fun w _ ↦ mul_nonneg
        (matrix_pow_nonneg (glauberMatrix_nonneg hπ) _ _ _)
        (matrix_pow_nonneg (glauberMatrix_nonneg hπ) _ _ _))
        ⟨y, Finset.mem_univ _, mul_pos hx hy⟩
    exact (glauberDistNat_le_of_pos hn hπ hconn hmul).trans_eq (by simp [glauberDist_def])
  eq_of_dist_eq_zero {x y} h := by
    classical
    simp only [glauberDist_def, Nat.cast_eq_zero] at h
    have h0 := Nat.find_spec (exists_pow_pos_of_isSingleCoordConnected hn hπ hconn x y)
    rw [h, pow_zero] at h0
    by_contra hne; simp [Matrix.one_apply_ne hne] at h0
  edist_dist _ _ := rfl

/-- Pointwise distance of `glauberMetricSpace`. -/
lemma glauberMetricSpace_dist {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (hn : 0 < n) {π : (Fin n → S) → ℝ} (hπ : ∀ z, 0 ≤ π z) (hconn : IsSingleCoordConnected π)
    (x y : GlauberSupport π) :
    @dist (GlauberSupport π) (glauberMetricSpace hn hπ hconn).toDist x y =
      glauberDist hn hπ hconn x y := by
  rfl

/-- Generating pairs for the Glauber combinatorial metric: distinct pairs $(x, y) \in
\mathcal{X}^2$ differing at a single coordinate $i \in [n]$. -/
def glauberGenSet {n : ℕ} {S : Type*} (π : (Fin n → S) → ℝ) :
    Set (GlauberSupport π × GlauberSupport π) :=
  {p | p.1 ≠ p.2 ∧ ∃ i : Fin n, p.2.1 = Function.update p.1.1 i (p.2.1 i)}

/-- Definitional unfolding of `glauberGenSet`. -/
lemma glauberGenSet_def {n : ℕ} {S : Type*} (π : (Fin n → S) → ℝ) :
    glauberGenSet π =
      {p | p.1 ≠ p.2 ∧ ∃ i : Fin n, p.2.1 = Function.update p.1.1 i (p.2.1 i)} := by
  rfl

/-- Membership characterization of `glauberGenSet`. -/
@[simp, grind =]
lemma mem_glauberGenSet_iff {n : ℕ} {S : Type*} {π : (Fin n → S) → ℝ}
    {p : GlauberSupport π × GlauberSupport π} :
    p ∈ glauberGenSet π ↔
      p.1 ≠ p.2 ∧ ∃ i : Fin n, p.2.1 = Function.update p.1.1 i (p.2.1 i) := by
  rfl

/-- Pairs at unit combinatorial distance are precisely the single-coordinate generating pairs. -/
lemma glauberDist_eq_one_iff {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (hn : 0 < n) {π : (Fin n → S) → ℝ} (hπ : ∀ z, 0 ≤ π z) (hconn : IsSingleCoordConnected π)
    {x y : GlauberSupport π} :
    glauberDist hn hπ hconn x y = 1 ↔ (x, y) ∈ glauberGenSet π := by
  classical
  constructor
  · intro h1
    rw [glauberDist_def] at h1
    have hfind : Nat.find (exists_pow_pos_of_isSingleCoordConnected hn hπ hconn x y) = 1 := by
      exact_mod_cast h1
    have hne : x ≠ y := by
      intro hxy; subst hxy
      have h0 : Nat.find (exists_pow_pos_of_isSingleCoordConnected hn hπ hconn x x) = 0 :=
        Nat.eq_zero_of_le_zero
          (Nat.find_min' (exists_pow_pos_of_isSingleCoordConnected hn hπ hconn x x) (by simp))
      omega
    have hpos := Nat.find_spec (exists_pow_pos_of_isSingleCoordConnected hn hπ hconn x y)
    rw [hfind, pow_one, glauberMatrix_apply_eq_sum_ite] at hpos
    have hsum : 0 < ∑ i : Fin n,
        if y.1 = Function.update x.1 i (y.1 i) then glauberCond π i (y.1 i) x.1 else 0 :=
      (mul_pos_iff_of_pos_left (by positivity)).mp hpos
    obtain ⟨i, -, hi⟩ := exists_pos_of_sum_pos hsum
    split_ifs at hi with hy
    · exact (mem_glauberGenSet_iff).mpr ⟨hne, i, hy⟩
    · simp at hi
  · intro hmem
    obtain ⟨hne, i, hy⟩ := (mem_glauberGenSet_iff).mp hmem
    have hpos1 : 0 < (glauberMatrix π ^ 1) x y := by
      rw [pow_one]
      exact glauberMatrix_pos_of_update hn hπ hy
    have hle : glauberDist hn hπ hconn x y ≤ 1 := by
      simpa using glauberDistNat_le_of_pos hn hπ hconn hpos1
    have hfind_ge : 1 ≤ Nat.find (exists_pow_pos_of_isSingleCoordConnected hn hπ hconn x y) := by
      by_contra hlt
      have h0 : Nat.find (exists_pow_pos_of_isSingleCoordConnected hn hπ hconn x y) = 0 := by omega
      have hp0 := Nat.find_spec (exists_pow_pos_of_isSingleCoordConnected hn hπ hconn x y)
      rw [h0, pow_zero, Matrix.one_apply_ne hne] at hp0
      exact lt_irrefl 0 hp0
    have hge : (1 : ℝ) ≤ glauberDist hn hπ hconn x y := by
      rw [glauberDist_def]; exact_mod_cast hfind_ge
    exact le_antisymm hle hge

/-- Upper bound `glauberDist x y ≤ 1` whenever $y$ agrees with $x$ off a single coordinate $i$. -/
lemma glauberDist_le_one_of_update {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (hn : 0 < n) {π : (Fin n → S) → ℝ} (hπ : ∀ z, 0 ≤ π z) (hconn : IsSingleCoordConnected π)
    {x y : GlauberSupport π} {i : Fin n} (hxy : y.1 = Function.update x.1 i (y.1 i)) :
    glauberDist hn hπ hconn x y ≤ 1 := by
  have hpos1 : 0 < (glauberMatrix π ^ 1) x y := by
    rw [pow_one]
    exact glauberMatrix_pos_of_update hn hπ hxy
  simpa using glauberDistNat_le_of_pos hn hπ hconn hpos1

/-- Single-coordinate flips `glauberGenSet π` geodesically generate `glauberMetricSpace`. -/
theorem isGeneratingSet_glauberGenSet {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (hn : 0 < n) {π : (Fin n → S) → ℝ} (hπ : ∀ z, 0 ≤ π z) (hconn : IsSingleCoordConnected π) :
    @IsGeneratingSet (GlauberSupport π) (glauberMetricSpace hn hπ hconn) (glauberGenSet π) := by
  classical
  let _ := glauberMetricSpace hn hπ hconn
  intro x y
  let k := Nat.find (exists_pow_pos_of_isSingleCoordConnected hn hπ hconn x y)
  have hk_spec : 0 < (glauberMatrix π ^ k) x y :=
    Nat.find_spec (exists_pow_pos_of_isSingleCoordConnected hn hπ hconn x y)
  have hpath : ∀ (m : ℕ) (a b : GlauberSupport π), 0 < (glauberMatrix π ^ m) a b →
      ∃ γ : Fin (m + 1) → GlauberSupport π, γ 0 = a ∧ γ (Fin.last m) = b ∧
        ∀ t : Fin m, 0 < glauberMatrix π (γ t.castSucc) (γ t.succ) := by
    intro m
    induction m with
    | zero =>
      intro a b hab; rw [pow_zero] at hab
      have heq : a = b := by by_contra hne; simp [Matrix.one_apply_ne hne] at hab
      subst heq; exact ⟨fun _ ↦ a, rfl, rfl, fun t ↦ Fin.elim0 t⟩
    | succ m ih =>
      intro a b hab; rw [pow_succ, Matrix.mul_apply] at hab
      obtain ⟨z, -, hz⟩ := exists_pos_of_sum_pos hab
      have hm_nonneg : 0 ≤ (glauberMatrix π ^ m) a z :=
        matrix_pow_nonneg (glauberMatrix_nonneg hπ) m a z
      have hzb : 0 < glauberMatrix π z b := by
        by_contra hle
        exact absurd hz (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hm_nonneg (not_lt.mp hle)))
      have haz : 0 < (glauberMatrix π ^ m) a z := by
        by_contra hle
        exact absurd hz (not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hle) hzb.le))
      obtain ⟨γ', h0', hm', hstep'⟩ := ih a z haz
      refine ⟨Fin.snoc γ' b, by simp [h0'], by simp, fun t ↦ ?_⟩
      refine Fin.lastCases ?_ (fun t' ↦ ?_) t
      · simp only [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, hm']; exact hzb
      · simp only [Fin.succ_castSucc, Fin.snoc_castSucc]; exact hstep' t'
  obtain ⟨γ, h0, hk, hstep⟩ := hpath k x y hk_spec
  have hmem (t : Fin k) : (γ t.castSucc, γ t.succ) ∈ glauberGenSet π := by
    have hpos := hstep t
    have hne : γ t.castSucc ≠ γ t.succ := by
      intro heq
      have hchain (m : ℕ) (a b : GlauberSupport π) (γ' : Fin (m + 1) → GlauberSupport π)
          (h0' : γ' 0 = a) (hm' : γ' (Fin.last m) = b)
          (hs' : ∀ u : Fin m, 0 < glauberMatrix π (γ' u.castSucc) (γ' u.succ)) :
          0 < (glauberMatrix π ^ m) a b := by
        clear * - h0' hm' hs' hπ
        induction m generalizing a b with
        | zero => subst h0' hm'; simp
        | succ m ih =>
          rw [pow_succ, Matrix.mul_apply]
          refine Finset.sum_pos' (fun w _ ↦ mul_nonneg
            (matrix_pow_nonneg (glauberMatrix_nonneg hπ) _ _ _) (glauberMatrix_nonneg hπ _ _))
            ⟨γ' (Fin.castSucc (Fin.last m)), Finset.mem_univ _, mul_pos
              (ih a _ (fun u ↦ γ' u.castSucc) h0' rfl (fun u ↦ by
                simpa only [Fin.succ_castSucc] using hs' u.castSucc))
              (by simpa only [Fin.succ_last, hm'] using hs' (Fin.last m))⟩
      have ht_lt : t.1 < k := t.2
      let γ_short : Fin (k - 1 + 1) → GlauberSupport π := fun u ↦
        if hu : u.1 ≤ t.1 then γ ⟨u.1, by have := u.2; omega⟩
        else γ ⟨u.1 + 1, by have := u.2; omega⟩
      have h0s : γ_short 0 = x := by simp [γ_short, h0]
      have hks : γ_short (Fin.last (k - 1)) = y := by
        dsimp only [γ_short]; split_ifs with hu
        · simp only [Fin.val_last] at hu
          have h1 : γ ⟨(Fin.last (k - 1)).1, by simp only [Fin.val_last]; omega⟩ =
              γ t.castSucc := by
            congr 1; apply Fin.ext; simp only [Fin.val_last, Fin.val_castSucc]; omega
          have h2 : γ t.succ = γ (Fin.last k) := by
            congr 1; apply Fin.ext; simp only [Fin.val_succ, Fin.val_last]; omega
          exact h1.trans (heq.trans (h2.trans hk))
        · simp only [Fin.val_last] at hu
          refine Eq.trans ?_ hk
          congr 1; apply Fin.ext; simp only [Fin.val_last]; omega
      have hss : ∀ u : Fin (k - 1),
          0 < glauberMatrix π (γ_short u.castSucc) (γ_short u.succ) := by
        intro u
        have hu_lt : u.1 < k - 1 := u.2
        have huc : u.castSucc.1 = u.1 := Fin.val_castSucc u
        have hus : u.succ.1 = u.1 + 1 := Fin.val_succ u
        dsimp only [γ_short]; split_ifs with h1 h2 h2
        · exact hstep ⟨u.1, by omega⟩
        · have h1' : γ ⟨u.castSucc.1, by omega⟩ =
              γ (⟨t.1 + 1, by omega⟩ : Fin k).castSucc := by
            have hidx : (⟨u.castSucc.1, by omega⟩ : Fin (k + 1)) = t.castSucc := by
              apply Fin.ext; dsimp; omega
            rw [hidx, heq]; rfl
          have h2' : γ ⟨u.succ.1 + 1, by omega⟩ =
              γ (⟨t.1 + 1, by omega⟩ : Fin k).succ := by
            congr 1; apply Fin.ext; dsimp; omega
          have hs := hstep ⟨t.1 + 1, by omega⟩
          rw [← h1', ← h2'] at hs
          exact hs
        · omega
        · exact hstep ⟨u.1 + 1, by omega⟩
      have hshort_pos : 0 < (glauberMatrix π ^ (k - 1)) x y :=
        hchain (k - 1) x y γ_short h0s hks hss
      have hmin : k ≤ k - 1 :=
        Nat.find_min' (exists_pow_pos_of_isSingleCoordConnected hn hπ hconn x y) hshort_pos
      omega
    rw [glauberMatrix_apply_eq_sum_ite] at hpos
    have hsum := (mul_pos_iff_of_pos_left (by positivity)).mp hpos
    obtain ⟨i, -, hi⟩ := exists_pos_of_sum_pos hsum
    split_ifs at hi with hy
    · exact (mem_glauberGenSet_iff).mpr ⟨hne, i, hy⟩
    · simp at hi
  refine ⟨k, γ, h0, hk, hmem, ?_⟩
  have h1 (t : Fin k) : dist (γ t.castSucc) (γ t.succ) = 1 :=
    (glauberDist_eq_one_iff hn hπ hconn).mpr (hmem t)
  simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact (glauberMetricSpace_dist hn hπ hconn x y).symm

end GlauberMetric

end Papers.arxiv_2401_17148
