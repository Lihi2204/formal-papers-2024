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

public import Papers.arxiv_2401_17148.GlauberDynamics

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# High-Temperature Pairwise Spin Systems (Section 3.4)

Formalization of Corollary 6 (`cor:hightemp`) and Eq. (`def:spin`) from Section 3.4 of
Caputo, Münch, and Salez, *Entropy and curvature: beyond the Peres-Tetali conjecture*
(`arXiv:2401.17148`), under standard Lean axioms:

1. **Pairwise-interaction Gibbs measures (`def:spin`)**: `symInteraction`, `spinGibbsWeight`,
   `spinGibbsDist`, positivity, probability distribution law, and single-coordinate connectedness.
2. **Influence matrix and maximal influence**: `spinInfluence` ($J_{ij}$) and `spinMaxInfluence`
   ($\|J\|$).
3. **Explicit conditional law (`conditional`) and sharp sensitivity bounds**:
   `glauberCond_spinGibbsDist`, `inv_one_add_sum_exp_lipschitz`,
   `abs_glauberCond_spinGibbsDist_sub_le`, and the sharp exponential-tilt TV bound establishing
   `HasGlauberWeakDep` for all $|\mathcal{S}| \ge 2$ whenever $\|J\| \le 1/3$.
4. **High-temperature entropic contraction (`cor:hightemp`)**:
   `highTempSpin_hasEntropicContraction_one_third`, `highTempSpin_hasEntropicContraction`, and
   the concrete $3$-site, $3$-color Potts witness `highTempSpin_nonVacuity_witness`.

## Main declarations

* `symInteraction`, `spinGibbsWeight`, `spinGibbsDist`, `isProbDist_spinGibbsDist`,
  `isSingleCoordConnected_spinGibbsDist`, `spinInfluence`, `spinMaxInfluence`.
* `glauberCond_spinGibbsDist`, `inv_one_add_sum_exp_lipschitz`,
  `abs_glauberCond_spinGibbsDist_sub_le`, `glauberCond_spinGibbsDist_ge`,
  `hasGlauberWeakDep_spinGibbsDist`, `le_glauberKappa_spinGibbsDist`.
* `highTempSpin_hasEntropicContraction_one_third`, `highTempSpin_hasEntropicContraction`,
  `highTempSpin_nonVacuity_witness`.

## Source correspondence

* Section 3.4: Eq. (`def:spin`) (`symInteraction`, `spinGibbsWeight`, `spinGibbsDist`),
  Eq. (`conditional`) (`glauberCond_spinGibbsDist`), and Corollary 6 (`cor:hightemp`)
  (`highTempSpin_hasEntropicContraction_one_third`, `highTempSpin_hasEntropicContraction`).

## Formalization Notes

None.
-/

public section

open scoped BigOperators
open Finset ProbabilityTheory

namespace Papers.arxiv_2401_17148

/-! ### 1. Symmetric pairwise interaction and Gibbs measure -/

section SpinGibbs

/-- Symmetrized zero-diagonal pairwise interaction obtained from potentials $\psi_{ij}$ ($i < j$)
by setting $\tilde{\psi}_{ij}(\sigma, \tau) = \psi_{ji}(\tau, \sigma)$ for $i > j$ and
$\tilde{\psi}_{ii}(\sigma, \tau) = 0$. -/
def symInteraction {n : ℕ} {S : Type*} (ψ : Fin n → Fin n → S → S → ℝ)
    (i j : Fin n) (σ τ : S) : ℝ :=
  if i < j then ψ i j σ τ else if j < i then ψ j i τ σ else 0

/-- Definitional unfolding of `symInteraction`. -/
lemma symInteraction_def {n : ℕ} {S : Type*} (ψ : Fin n → Fin n → S → S → ℝ) :
    symInteraction ψ = fun i j σ τ ↦
      if i < j then ψ i j σ τ else if j < i then ψ j i τ σ else 0 := by rfl

/-- Pointwise evaluation of `symInteraction`. -/
@[simp, grind =]
lemma symInteraction_apply {n : ℕ} {S : Type*} (ψ : Fin n → Fin n → S → S → ℝ)
    (i j : Fin n) (σ τ : S) :
    symInteraction ψ i j σ τ =
      if i < j then ψ i j σ τ else if j < i then ψ j i τ σ else 0 := by rfl

/-- Symmetry of the symmetrized pairwise interaction:
$\tilde{\psi}_{ij}(\sigma, \tau) = \tilde{\psi}_{ji}(\tau, \sigma)$. -/
lemma symInteraction_symm {n : ℕ} {S : Type*} (ψ : Fin n → Fin n → S → S → ℝ)
    (i j : Fin n) (σ τ : S) : symInteraction ψ i j σ τ = symInteraction ψ j i τ σ := by
  simp only [symInteraction_apply]
  rcases lt_trichotomy i j with hij | rfl | hji <;> simp [*, not_lt_of_gt]

/-- Vanishing of the symmetrized pairwise interaction on the diagonal $i = j$. -/
lemma symInteraction_self {n : ℕ} {S : Type*} (ψ : Fin n → Fin n → S → S → ℝ)
    (i : Fin n) (σ τ : S) : symInteraction ψ i i σ τ = 0 := by simp

/-- Unnormalized Gibbs weight $\exp\bigl(\sum_{i < j} \psi_{ij}(x_i, x_j)\bigr)$ for pairwise
potentials $\psi$. -/
noncomputable def spinGibbsWeight {n : ℕ} {S : Type*} (ψ : Fin n → Fin n → S → S → ℝ)
    (x : Fin n → S) : ℝ :=
  Real.exp (∑ i : Fin n, ∑ j : Fin n, if i < j then ψ i j (x i) (x j) else 0)

/-- Definitional unfolding of `spinGibbsWeight`. -/
lemma spinGibbsWeight_def {n : ℕ} {S : Type*} (ψ : Fin n → Fin n → S → S → ℝ) :
    spinGibbsWeight ψ = fun x ↦
      Real.exp (∑ i : Fin n, ∑ j : Fin n, if i < j then ψ i j (x i) (x j) else 0) := by rfl

/-- Pointwise evaluation of `spinGibbsWeight`. -/
@[simp, grind =]
lemma spinGibbsWeight_apply {n : ℕ} {S : Type*} (ψ : Fin n → Fin n → S → S → ℝ)
    (x : Fin n → S) :
    spinGibbsWeight ψ x =
      Real.exp (∑ i : Fin n, ∑ j : Fin n, if i < j then ψ i j (x i) (x j) else 0) := by rfl

/-- Strict positivity of `spinGibbsWeight` on all configurations. -/
lemma spinGibbsWeight_pos {n : ℕ} {S : Type*} (ψ : Fin n → Fin n → S → S → ℝ)
    (x : Fin n → S) : 0 < spinGibbsWeight ψ x := Real.exp_pos _

/-- Normalized pairwise-interaction Gibbs probability distribution on $\mathcal{S}^n$. -/
noncomputable def spinGibbsDist {n : ℕ} {S : Type*} [Fintype S]
    (ψ : Fin n → Fin n → S → S → ℝ) (x : Fin n → S) : ℝ :=
  spinGibbsWeight ψ x / ∑ y : Fin n → S, spinGibbsWeight ψ y

/-- Definitional unfolding of `spinGibbsDist`. -/
lemma spinGibbsDist_def {n : ℕ} {S : Type*} [Fintype S] (ψ : Fin n → Fin n → S → S → ℝ) :
    spinGibbsDist ψ = fun x ↦
      spinGibbsWeight ψ x / ∑ y : Fin n → S, spinGibbsWeight ψ y := by rfl

/-- Pointwise evaluation of `spinGibbsDist`. -/
@[simp, grind =]
lemma spinGibbsDist_apply {n : ℕ} {S : Type*} [Fintype S]
    (ψ : Fin n → Fin n → S → S → ℝ) (x : Fin n → S) :
    spinGibbsDist ψ x = spinGibbsWeight ψ x / ∑ y : Fin n → S, spinGibbsWeight ψ y := by rfl

private lemma spinGibbsPartition_pos {n : ℕ} {S : Type*} [Fintype S] [Nonempty S]
    (ψ : Fin n → Fin n → S → S → ℝ) : 0 < ∑ y : Fin n → S, spinGibbsWeight ψ y :=
  Finset.sum_pos (fun y _ ↦ spinGibbsWeight_pos ψ y) Finset.univ_nonempty

/-- Strict positivity of `spinGibbsDist` on all configurations whenever $\mathcal{S}$ is
nonempty. -/
lemma spinGibbsDist_pos {n : ℕ} {S : Type*} [Fintype S] [Nonempty S]
    (ψ : Fin n → Fin n → S → S → ℝ) (x : Fin n → S) : 0 < spinGibbsDist ψ x :=
  div_pos (spinGibbsWeight_pos ψ x) (spinGibbsPartition_pos ψ)

/-- `spinGibbsDist ψ` is a probability distribution on $\mathcal{S}^n$ whenever $\mathcal{S}$ is
nonempty. -/
theorem isProbDist_spinGibbsDist {n : ℕ} {S : Type*} [Fintype S] [Nonempty S]
    (ψ : Fin n → Fin n → S → S → ℝ) : IsProbDist (spinGibbsDist ψ) := by
  refine ⟨fun x ↦ (spinGibbsDist_pos ψ x).le, ?_⟩
  simp only [spinGibbsDist_apply, ← Finset.sum_div]
  exact div_self (spinGibbsPartition_pos ψ).ne'

/-- `spinGibbsDist ψ` has single-coordinate connected support whenever $\mathcal{S}$ is
nonempty. -/
theorem isSingleCoordConnected_spinGibbsDist {n : ℕ} {S : Type*} [Fintype S] [Nonempty S]
    (ψ : Fin n → Fin n → S → S → ℝ) : IsSingleCoordConnected (spinGibbsDist ψ) :=
  isSingleCoordConnected_of_pos (spinGibbsDist_pos ψ)

private lemma spinGibbsWeight_update_div {n : ℕ} {S : Type*}
    (ψ : Fin n → Fin n → S → S → ℝ) (x : Fin n → S) (j : Fin n) (σ' σ : S) :
    spinGibbsWeight ψ (Function.update x j σ') / spinGibbsWeight ψ (Function.update x j σ) =
      Real.exp (∑ k : Fin n,
        (symInteraction ψ j k σ' (x k) - symInteraction ψ j k σ (x k))) := by
  simp only [spinGibbsWeight_apply, ← Real.exp_sub]; congr 1; rw [← Finset.sum_sub_distrib]
  have hrow (a : Fin n) :
      (∑ b : Fin n, if a < b then ψ a b (Function.update x j σ' a)
          (Function.update x j σ' b) else 0) -
      (∑ b : Fin n, if a < b then ψ a b (Function.update x j σ a)
          (Function.update x j σ b) else 0) =
      if a = j then ∑ k : Fin n, if j < k then ψ j k σ' (x k) - ψ j k σ (x k) else 0
      else if a < j then ψ a j (x a) σ' - ψ a j (x a) σ else 0 := by
    rw [← Finset.sum_sub_distrib]
    by_cases haj : a = j
    · subst haj; simp only [↓reduceIte]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      by_cases hjb : a < b
      · simp [hjb, Function.update_of_ne (ne_of_lt hjb).symm]
      · simp [hjb]
    · simp only [haj, ↓reduceIte]
      rw [Finset.sum_eq_single j (fun b _ hbj ↦ by
          by_cases hab : a < b <;> simp [hab, Function.update_of_ne haj, Function.update_of_ne hbj])
        (fun h ↦ absurd (Finset.mem_univ j) h)]
      by_cases hlt : a < j <;> simp [hlt, Function.update_of_ne haj]
  rw [Finset.sum_congr rfl fun a _ ↦ hrow a,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
  simp only [↓reduceIte]
  have herase :
      (∑ a ∈ Finset.univ.erase j,
        if a = j then ∑ k : Fin n, if j < k then ψ j k σ' (x k) - ψ j k σ (x k) else 0
        else if a < j then ψ a j (x a) σ' - ψ a j (x a) σ else 0) =
      ∑ k : Fin n, if k < j then ψ k j (x k) σ' - ψ k j (x k) σ else 0 := by
    rw [← Finset.add_sum_erase Finset.univ
      (fun k ↦ if k < j then ψ k j (x k) σ' - ψ k j (x k) σ else 0) (Finset.mem_univ j)]
    simp only [lt_irrefl, ↓reduceIte, zero_add]
    exact Finset.sum_congr rfl fun a ha ↦ by simp [(Finset.mem_erase.mp ha).1]
  rw [herase, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [symInteraction_apply]
  rcases lt_trichotomy j k with hjk | rfl | hkj <;> simp [*, not_lt_of_gt]

end SpinGibbs

/-! ### 2. Influence matrix and maximal influence -/

section SpinInfluence

/-- Pairwise influence
$J_{ij} = \frac{1}{2} \max_{\sigma, \sigma', \tau \in \mathcal{S}}
|\tilde{\psi}_{ij}(\sigma, \tau) - \tilde{\psi}_{ij}(\sigma', \tau)|$
of site $i$ on site $j$ ($0$ when $\mathcal{S}$ is empty). -/
noncomputable def spinInfluence {n : ℕ} {S : Type*} [Fintype S]
    (ψ : Fin n → Fin n → S → S → ℝ) (i j : Fin n) : ℝ :=
  if h : (Finset.univ : Finset (S × S × S)).Nonempty then
    (1 / 2 : ℝ) * Finset.univ.sup' h fun t : S × S × S ↦
      |symInteraction ψ i j t.1 t.2.2 - symInteraction ψ i j t.2.1 t.2.2|
  else 0

/-- Definitional unfolding of `spinInfluence`. -/
lemma spinInfluence_def {n : ℕ} {S : Type*} [Fintype S]
    (ψ : Fin n → Fin n → S → S → ℝ) (i j : Fin n) :
    spinInfluence ψ i j =
      if h : (Finset.univ : Finset (S × S × S)).Nonempty then
        (1 / 2 : ℝ) * Finset.univ.sup' h fun t : S × S × S ↦
          |symInteraction ψ i j t.1 t.2.2 - symInteraction ψ i j t.2.1 t.2.2|
      else 0 := by rfl

/-- Nonnegativity of the pairwise influence $J_{ij}$. -/
lemma spinInfluence_nonneg {n : ℕ} {S : Type*} [Fintype S]
    (ψ : Fin n → Fin n → S → S → ℝ) (i j : Fin n) : 0 ≤ spinInfluence ψ i j := by
  rw [spinInfluence_def]; split_ifs with h
  · obtain ⟨t, ht⟩ := h
    exact mul_nonneg (by positivity) (le_trans (abs_nonneg _)
      (Finset.le_sup' (f := fun t : S × S × S ↦
        |symInteraction ψ i j t.1 t.2.2 - symInteraction ψ i j t.2.1 t.2.2|) ht))
  · exact le_rfl

/-- Zero self-influence $J_{ii} = 0$. -/
@[simp]
lemma spinInfluence_self {n : ℕ} {S : Type*} [Fintype S]
    (ψ : Fin n → Fin n → S → S → ℝ) (i : Fin n) : spinInfluence ψ i i = 0 := by
  rw [spinInfluence_def]; split_ifs with h
  · have hsup : Finset.univ.sup' h (fun t : S × S × S ↦
        |symInteraction ψ i i t.1 t.2.2 - symInteraction ψ i i t.2.1 t.2.2|) = 0 := by simp
    rw [hsup, mul_zero]
  · rfl

/-- Pointwise oscillation bound from `spinInfluence`:
$|\tilde{\psi}_{ij}(\sigma, \tau) - \tilde{\psi}_{ij}(\sigma', \tau)| \le 2 J_{ij}$. -/
lemma abs_symInteraction_sub_le {n : ℕ} {S : Type*} [Fintype S]
    (ψ : Fin n → Fin n → S → S → ℝ) (i j : Fin n) (σ σ' τ : S) :
    |symInteraction ψ i j σ τ - symInteraction ψ i j σ' τ| ≤ 2 * spinInfluence ψ i j := by
  have hne : (Finset.univ : Finset (S × S × S)).Nonempty := ⟨(σ, σ', τ), Finset.mem_univ _⟩
  rw [spinInfluence_def]; split_ifs
  linarith [Finset.le_sup' (f := fun t : S × S × S ↦
    |symInteraction ψ i j t.1 t.2.2 - symInteraction ψ i j t.2.1 t.2.2|)
    (Finset.mem_univ (σ, σ', τ))]

/-- Upper bound on `spinInfluence ψ i j` from a uniform pairwise oscillation bound. -/
lemma spinInfluence_le {n : ℕ} {S : Type*} [Fintype S]
    {ψ : Fin n → Fin n → S → S → ℝ} {i j : Fin n} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ σ σ' τ : S, |symInteraction ψ i j σ τ - symInteraction ψ i j σ' τ| ≤ 2 * B) :
    spinInfluence ψ i j ≤ B := by
  rw [spinInfluence_def]; split_ifs with hne
  · linarith [Finset.sup'_le hne (fun t : S × S × S ↦
      |symInteraction ψ i j t.1 t.2.2 - symInteraction ψ i j t.2.1 t.2.2|)
      fun t _ ↦ h t.1 t.2.1 t.2.2]
  · exact hB

/-- Maximal influence $\|J\| = (|\mathcal{S}| - 1) \max_{i \in [n]} \sum_{j=1}^n J_{ij}$
($0$ when $n = 0$ or $|\mathcal{S}| \le 1$). -/
noncomputable def spinMaxInfluence {n : ℕ} {S : Type*} [Fintype S]
    (ψ : Fin n → Fin n → S → S → ℝ) : ℝ :=
  if h : (Finset.univ : Finset (Fin n)).Nonempty ∧ 1 < Fintype.card S then
    ((Fintype.card S : ℝ) - 1) *
      Finset.univ.sup' h.1 fun i : Fin n ↦ ∑ j : Fin n, spinInfluence ψ i j
  else 0

/-- Definitional unfolding of `spinMaxInfluence`. -/
lemma spinMaxInfluence_def {n : ℕ} {S : Type*} [Fintype S]
    (ψ : Fin n → Fin n → S → S → ℝ) :
    spinMaxInfluence ψ =
      if h : (Finset.univ : Finset (Fin n)).Nonempty ∧ 1 < Fintype.card S then
        ((Fintype.card S : ℝ) - 1) *
          Finset.univ.sup' h.1 fun i : Fin n ↦ ∑ j : Fin n, spinInfluence ψ i j
      else 0 := by rfl

/-- Nonnegativity of the maximal influence $\|J\|$. -/
lemma spinMaxInfluence_nonneg {n : ℕ} {S : Type*} [Fintype S]
    (ψ : Fin n → Fin n → S → S → ℝ) : 0 ≤ spinMaxInfluence ψ := by
  rw [spinMaxInfluence_def]; split_ifs with h
  · obtain ⟨i, hi⟩ := h.1
    have h1 : (1 : ℝ) < (Fintype.card S : ℝ) := by exact_mod_cast h.2
    have hnn := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ spinInfluence_nonneg ψ i j
    exact mul_nonneg (by linarith) (le_trans hnn
      (Finset.le_sup' (f := fun k : Fin n ↦ ∑ j : Fin n, spinInfluence ψ k j) hi))
  · exact le_rfl

/-- Row-sum bound from `spinMaxInfluence`: for $|\mathcal{S}| \ge 2$ and every site $i$,
$(|\mathcal{S}| - 1) \sum_j J_{ij} \le \|J\|$. -/
lemma mul_sum_spinInfluence_le {n : ℕ} {S : Type*} [Fintype S]
    (ψ : Fin n → Fin n → S → S → ℝ) (hcard : 1 < Fintype.card S) (i : Fin n) :
    ((Fintype.card S : ℝ) - 1) * ∑ j : Fin n, spinInfluence ψ i j ≤ spinMaxInfluence ψ := by
  have hcond : (Finset.univ : Finset (Fin n)).Nonempty ∧ 1 < Fintype.card S :=
    ⟨⟨i, Finset.mem_univ i⟩, hcard⟩
  have h1 : (1 : ℝ) < (Fintype.card S : ℝ) := by exact_mod_cast hcard
  rw [spinMaxInfluence_def]; split_ifs
  exact mul_le_mul_of_nonneg_left
    (Finset.le_sup' (f := fun k : Fin n ↦ ∑ j : Fin n, spinInfluence ψ k j) (Finset.mem_univ i))
    (by linarith)

/-- Upper bound on `spinMaxInfluence ψ` from a uniform row-sum bound. -/
lemma spinMaxInfluence_le {n : ℕ} {S : Type*} [Fintype S]
    {ψ : Fin n → Fin n → S → S → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i : Fin n, ((Fintype.card S : ℝ) - 1) * ∑ j : Fin n, spinInfluence ψ i j ≤ B) :
    spinMaxInfluence ψ ≤ B := by
  rw [spinMaxInfluence_def]; split_ifs with hc
  · have hq : (0 : ℝ) < (Fintype.card S : ℝ) - 1 := by
      have : (1 : ℝ) < (Fintype.card S : ℝ) := by exact_mod_cast hc.2
      linarith
    rw [mul_comm, ← le_div_iff₀ hq]
    exact Finset.sup'_le hc.1 _ fun i _ ↦ (le_div_iff₀ hq).mpr (by rw [mul_comm]; exact h i)
  · exact hB

end SpinInfluence

/-! ### 3. Explicit conditional formula, Lipschitz bound, and sharp TV bound -/

section ConditionalAndBounds

/-- Explicit conditional law for the pairwise Gibbs measure `spinGibbsDist ψ`:
$\pi_j(\sigma \mid x) = \bigl(1 + \sum_{\sigma' \ne \sigma} \exp(\sum_k
(\tilde{\psi}_{jk}(\sigma', x_k) - \tilde{\psi}_{jk}(\sigma, x_k)))\bigr)^{-1}$. -/
theorem glauberCond_spinGibbsDist {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    (ψ : Fin n → Fin n → S → S → ℝ) (j : Fin n) (σ : S) (x : Fin n → S) :
    glauberCond (spinGibbsDist ψ) j σ x =
      (1 + ∑ σ' ∈ Finset.univ.erase σ,
        Real.exp (∑ k : Fin n,
          (symInteraction ψ j k σ' (x k) - symInteraction ψ j k σ (x k))))⁻¹ := by
  rw [glauberCond_def]
  simp only [spinGibbsDist_apply, ← Finset.sum_div]
  rw [div_div_div_cancel_right₀ (spinGibbsPartition_pos ψ).ne']
  have hsum_div :
      (∑ σ' : S, spinGibbsWeight ψ (Function.update x j σ')) /
        spinGibbsWeight ψ (Function.update x j σ) =
      1 + ∑ σ' ∈ Finset.univ.erase σ,
        Real.exp (∑ k : Fin n,
          (symInteraction ψ j k σ' (x k) - symInteraction ψ j k σ (x k))) := by
    rw [Finset.sum_div, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ σ),
      div_self (spinGibbsWeight_pos ψ _).ne']
    exact congrArg (1 + ·) (Finset.sum_congr rfl fun σ' _ ↦ spinGibbsWeight_update_div ψ x j σ' σ)
  rw [← hsum_div, inv_div]

private lemma exp_sub_one_div_add_one_le {t : ℝ} (ht : 0 ≤ t) :
    (Real.exp (2 * t) - 1) / (Real.exp (2 * t) + 1) ≤ t := by
  let g : ℝ → ℝ := fun s ↦ s * (Real.exp (2 * s) + 1) - (Real.exp (2 * s) - 1)
  have hderiv (s : ℝ) : HasDerivAt g (1 + (2 * s - 1) * Real.exp (2 * s)) s := by
    have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (2 * u)) (Real.exp (2 * s) * 2) s :=
      (by simpa using (hasDerivAt_id s).const_mul (2 : ℝ) :
        HasDerivAt (fun u : ℝ ↦ (2 : ℝ) * u) 2 s).exp
    have hmul : HasDerivAt (fun u : ℝ ↦ u * (Real.exp (2 * u) + 1))
        (1 * (Real.exp (2 * s) + 1) + s * (Real.exp (2 * s) * 2)) s :=
      (hasDerivAt_id s).mul (hexp.add_const 1)
    convert hmul.sub (hexp.sub_const 1) using 1; ring
  have hmono : Monotone g := by
    refine monotone_of_deriv_nonneg (fun s ↦ (hderiv s).differentiableAt) fun s ↦ ?_
    rw [(hderiv s).deriv]
    have h1 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-2 * s)) (Real.exp_pos (2 * s)).le
    have h2 : Real.exp (-2 * s) * Real.exp (2 * s) = 1 := by rw [← Real.exp_add]; simp
    linarith
  have hgt : 0 ≤ g t := (by simp [g] : g 0 = 0) ▸ hmono ht
  rw [div_le_iff₀ (by positivity)]; dsimp only [g] at hgt; linarith

private lemma inv_one_add_sub_le_of_mul_le {s₁ s₂ M : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂)
    (hM : 0 ≤ M) (hle : s₂ ≤ Real.exp M * s₁) :
    (1 + s₁)⁻¹ - (1 + s₂)⁻¹ ≤ (1 / 4 : ℝ) * M := by
  let r : ℝ := Real.exp (M / 2)
  have hr1 : 1 ≤ r := Real.one_le_exp (by linarith)
  have hr_sq : r ^ 2 = Real.exp M := by rw [sq, ← Real.exp_add]; congr 1; ring
  have hinv : (1 + r ^ 2 * s₁)⁻¹ ≤ (1 + s₂)⁻¹ :=
    inv_anti₀ (by linarith) (by rw [hr_sq]; linarith)
  have hstep2 : (1 + s₁)⁻¹ - (1 + r ^ 2 * s₁)⁻¹ ≤ (r - 1) / (r + 1) := by
    have h1 : 0 < 1 + s₁ := by linarith
    have h2 : 0 < 1 + r ^ 2 * s₁ := by positivity
    have hdiff : (1 + s₁)⁻¹ - (1 + r ^ 2 * s₁)⁻¹ =
        (r ^ 2 - 1) * s₁ / ((1 + s₁) * (1 + r ^ 2 * s₁)) := by
      field_simp [h1.ne', h2.ne']; ring
    rw [hdiff, div_le_div_iff₀ (mul_pos h1 h2) (by linarith)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hr1) (sq_nonneg (1 - r * s₁))]
  have ht := exp_sub_one_div_add_one_le (t := M / 4) (by linarith)
  rw [show (2 : ℝ) * (M / 4) = M / 2 by ring] at ht
  linarith

/-- Elementary $\ell^\infty$-Lipschitz estimate for $F(u) = (1 + \sum_k a_k e^{u_k})^{-1}$ with
nonnegative weights $a_k \ge 0$: $|F(u) - F(v)| \le \frac{1}{4} \|u - v\|_\infty$. -/
lemma inv_one_add_sum_exp_lipschitz {ι : Type*} [Fintype ι] {a : ι → ℝ} (ha : ∀ k, 0 ≤ a k)
    {u v : ι → ℝ} {M : ℝ} (hM : 0 ≤ M) (huv : ∀ k, |u k - v k| ≤ M) :
    |(1 + ∑ k : ι, a k * Real.exp (u k))⁻¹ - (1 + ∑ k : ι, a k * Real.exp (v k))⁻¹| ≤
      (1 / 4 : ℝ) * M := by
  have hnn (w : ι → ℝ) : 0 ≤ ∑ k : ι, a k * Real.exp (w k) :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (ha k) (Real.exp_pos _).le
  have hle_dir {w₁ w₂ : ι → ℝ} (hw : ∀ k, w₂ k - w₁ k ≤ M) :
      ∑ k : ι, a k * Real.exp (w₂ k) ≤ Real.exp M * ∑ k : ι, a k * Real.exp (w₁ k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    calc
      a k * Real.exp (w₂ k) ≤ a k * Real.exp (M + w₁ k) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hw k])) (ha k)
      _ = Real.exp M * (a k * Real.exp (w₁ k)) := by rw [Real.exp_add]; ring
  rw [abs_sub_le_iff]
  exact ⟨inv_one_add_sub_le_of_mul_le (hnn u) (hnn v) hM
      (hle_dir fun k ↦ by linarith [(abs_sub_le_iff.mp (huv k)).2]),
    inv_one_add_sub_le_of_mul_le (hnn v) (hnn u) hM
      (hle_dir fun k ↦ by linarith [(abs_sub_le_iff.mp (huv k)).1])⟩

/-- Coordinate-wise conditional sensitivity for `spinGibbsDist ψ`: whenever $x$ and $y$ agree off
coordinate $i$, $|\pi_j(\sigma \mid x) - \pi_j(\sigma \mid y)| \le J_{ij}$. -/
theorem abs_glauberCond_spinGibbsDist_sub_le {n : ℕ} {S : Type*} [Fintype S] [Nonempty S]
    (ψ : Fin n → Fin n → S → S → ℝ) {i : Fin n} (j : Fin n) (σ : S)
    {x y : Fin n → S} (hxy : y = Function.update x i (y i)) :
    |glauberCond (spinGibbsDist ψ) j σ x - glauberCond (spinGibbsDist ψ) j σ y| ≤
      spinInfluence ψ i j := by
  classical
  by_cases hji : j = i
  · subst hji; rw [glauberCond_eq_of_update_eq _ hxy σ, sub_self, abs_zero]
    exact spinInfluence_nonneg ψ j j
  · rw [glauberCond_spinGibbsDist, glauberCond_spinGibbsDist]
    let s : Finset S := Finset.univ.erase σ
    let f (z : Fin n → S) (σ' : s) : ℝ :=
      ∑ k : Fin n, (symInteraction ψ j k σ'.1 (z k) - symInteraction ψ j k σ (z k))
    have hsum (z : Fin n → S) :
        (∑ σ' ∈ s, Real.exp (∑ k : Fin n,
          (symInteraction ψ j k σ' (z k) - symInteraction ψ j k σ (z k)))) =
        ∑ σ' : s, (1 : ℝ) * Real.exp (f z σ') := by
      simp only [one_mul, f]
      exact (Finset.sum_coe_sort s fun σ' ↦ Real.exp (∑ k : Fin n,
        (symInteraction ψ j k σ' (z k) - symInteraction ψ j k σ (z k)))).symm
    change |(1 + ∑ σ' ∈ s, Real.exp _)⁻¹ - (1 + ∑ σ' ∈ s, Real.exp _)⁻¹| ≤ _
    rw [hsum x, hsum y]
    have huv (σ' : s) : |f x σ' - f y σ'| ≤ 4 * spinInfluence ψ i j := by
      have hdiff : f x σ' - f y σ' =
          (symInteraction ψ i j (x i) σ'.1 - symInteraction ψ i j (y i) σ'.1) +
          (symInteraction ψ i j (y i) σ - symInteraction ψ i j (x i) σ) := by
        dsimp only [f]
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i
          (fun k _ hki ↦ by rw [apply_eq_of_update_eq_of_ne hxy hki, sub_self])
          (fun h ↦ absurd (Finset.mem_univ i) h)]
        rw [symInteraction_symm ψ j i σ'.1 (x i), symInteraction_symm ψ j i σ (x i),
          symInteraction_symm ψ j i σ'.1 (y i), symInteraction_symm ψ j i σ (y i)]
        ring
      rw [hdiff]
      linarith [abs_add_le (symInteraction ψ i j (x i) σ'.1 - symInteraction ψ i j (y i) σ'.1)
          (symInteraction ψ i j (y i) σ - symInteraction ψ i j (x i) σ),
        abs_symInteraction_sub_le ψ i j (x i) (y i) σ'.1,
        abs_symInteraction_sub_le ψ i j (y i) (x i) σ]
    linarith [inv_one_add_sum_exp_lipschitz (a := fun _ : s ↦ (1 : ℝ)) (fun _ ↦ zero_le_one)
      (mul_nonneg (by norm_num) (spinInfluence_nonneg ψ i j)) huv]

private lemma tv_tilt_le {S : Type*} [Fintype S] {p h : S → ℝ}
    (hp_nn : ∀ σ, 0 ≤ p σ) (hp_sum : ∑ σ : S, p σ = 1)
    {M : ℝ} (hM : 0 ≤ M) (hosc : ∀ σ σ' : S, |h σ - h σ'| ≤ M) :
    let q : S → ℝ := fun σ ↦ p σ * Real.exp (h σ) / ∑ τ : S, p τ * Real.exp (h τ)
    ∑ σ : S, max (q σ - p σ) 0 ≤ M / 4 := by
  classical
  intro q
  have hZ_pos : 0 < ∑ τ : S, p τ * Real.exp (h τ) := by
    have hne : ∃ σ : S, 0 < p σ := by
      by_contra hall; push Not at hall
      linarith [Finset.sum_nonpos (s := Finset.univ) fun σ _ ↦ hall σ]
    obtain ⟨σ₀, hσ₀⟩ := hne
    exact Finset.sum_pos' (fun τ _ ↦ mul_nonneg (hp_nn τ) (Real.exp_pos _).le)
      ⟨σ₀, Finset.mem_univ σ₀, mul_pos hσ₀ (Real.exp_pos _)⟩
  have hq_sum : ∑ σ : S, q σ = 1 := by
    simp only [q, ← Finset.sum_div]; exact div_self hZ_pos.ne'
  let E : Finset S := Finset.univ.filter fun σ ↦ p σ < q σ
  have hsum_pos : ∑ σ : S, max (q σ - p σ) 0 = ∑ σ ∈ E, (q σ - p σ) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun σ ↦ p σ < q σ),
      Finset.sum_congr rfl fun σ hσ ↦
        max_eq_left (sub_nonneg.mpr (Finset.mem_filter.mp hσ).2.le),
      Finset.sum_eq_zero fun σ hσ ↦
        max_eq_right (sub_nonpos.mpr (not_lt.mp (Finset.mem_filter.mp hσ).2)), add_zero]
  rw [hsum_pos]
  by_cases hE : E.Nonempty
  · by_cases hEc : Eᶜ.Nonempty
    · obtain ⟨σ_hi, -, hσ_hi⟩ := E.exists_max_image h hE
      obtain ⟨σ_lo, -, hσ_lo⟩ := Eᶜ.exists_min_image h hEc
      set a : ℝ := ∑ σ ∈ E, p σ
      set NE : ℝ := ∑ σ ∈ E, p σ * Real.exp (h σ)
      set NEc : ℝ := ∑ σ ∈ Eᶜ, p σ * Real.exp (h σ)
      have ha_nn : 0 ≤ a := Finset.sum_nonneg fun σ _ ↦ hp_nn σ
      have ha_comp : ∑ σ ∈ Eᶜ, p σ = 1 - a := by linarith [Finset.sum_add_sum_compl E p]
      have h1a_nn : 0 ≤ 1 - a := ha_comp ▸ Finset.sum_nonneg fun σ _ ↦ hp_nn σ
      have hZ_eq : ∑ τ : S, p τ * Real.exp (h τ) = NE + NEc := (Finset.sum_add_sum_compl E _).symm
      have hNE_le : NE ≤ a * Real.exp M * Real.exp (h σ_lo) := by
        have hexp_hi : Real.exp (h σ_hi) ≤ Real.exp M * Real.exp (h σ_lo) := by
          rw [← Real.exp_add]
          exact Real.exp_le_exp.mpr (by linarith [(abs_sub_le_iff.mp (hosc σ_hi σ_lo)).1])
        calc
          NE ≤ a * Real.exp (h σ_hi) := by
            rw [Finset.sum_mul]; exact Finset.sum_le_sum fun σ hσ ↦
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hσ_hi σ hσ)) (hp_nn σ)
          _ ≤ a * (Real.exp M * Real.exp (h σ_lo)) := mul_le_mul_of_nonneg_left hexp_hi ha_nn
          _ = a * Real.exp M * Real.exp (h σ_lo) := by ring
      have hNEc_ge : (1 - a) * Real.exp (h σ_lo) ≤ NEc := by
        rw [← ha_comp, Finset.sum_mul]
        exact Finset.sum_le_sum fun σ hσ ↦
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hσ_lo σ hσ)) (hp_nn σ)
      have hqE : ∑ σ ∈ E, q σ = NE / (NE + NEc) := by simp only [q, hZ_eq, ← Finset.sum_div]; rfl
      have hden_pos : 0 < a * Real.exp M + (1 - a) := by nlinarith [Real.one_le_exp hM]
      have hfrac : NE / (NE + NEc) ≤ (a * Real.exp M) / (a * Real.exp M + (1 - a)) := by
        rw [div_le_div_iff₀ (hZ_eq ▸ hZ_pos) hden_pos]
        have hcross : NE * (1 - a) * Real.exp (h σ_lo) ≤
            (a * Real.exp M * NEc) * Real.exp (h σ_lo) := by
          have := mul_le_mul hNE_le hNEc_ge (mul_nonneg h1a_nn (Real.exp_pos _).le)
            (mul_nonneg (mul_nonneg ha_nn (Real.exp_pos _).le) (Real.exp_pos _).le)
          linarith
        have hcancel := le_of_mul_le_mul_right hcross (Real.exp_pos (h σ_lo))
        linarith
      let r : ℝ := Real.exp (M / 2)
      have hr1 : 1 ≤ r := Real.one_le_exp (by linarith)
      have hr_sq : r ^ 2 = Real.exp M := by rw [sq, ← Real.exp_add]; congr 1; ring
      have hmid : (a * Real.exp M) / (a * Real.exp M + (1 - a)) - a ≤ (r - 1) / (r + 1) := by
        have hsub : (a * Real.exp M) / (a * Real.exp M + (1 - a)) - a =
            a * (1 - a) * (r ^ 2 - 1) / (a * r ^ 2 + (1 - a)) := by
          have hden_r : a * r ^ 2 + (1 - a) ≠ 0 := by rw [hr_sq]; exact hden_pos.ne'
          rw [← hr_sq]; field_simp [hden_r]; ring
        rw [hsub, div_le_div_iff₀ (by rw [hr_sq]; exact hden_pos) (by linarith)]
        nlinarith [mul_nonneg (sub_nonneg.mpr hr1) (sq_nonneg (a * (r + 1) - 1))]
      have ht := exp_sub_one_div_add_one_le (t := M / 4) (by linarith)
      rw [show (2 : ℝ) * (M / 4) = M / 2 by ring] at ht
      rw [Finset.sum_sub_distrib, hqE]; linarith
    · have hE_univ : E = Finset.univ := by
        rw [← compl_compl E, Finset.not_nonempty_iff_eq_empty.mp hEc, Finset.compl_empty]
      rw [hE_univ, Finset.sum_sub_distrib, hq_sum, hp_sum, sub_self]; linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hE, Finset.sum_empty]; linarith

private lemma sum_posPart_glauberCond_spinGibbsDist_le {n : ℕ} {S : Type*} [Fintype S] [Nonempty S]
    (ψ : Fin n → Fin n → S → S → ℝ) {i j : Fin n} (hji : j ≠ i)
    {x y : Fin n → S} (hxy : y = Function.update x i (y i)) :
    ∑ σ : S, max (glauberCond (spinGibbsDist ψ) j σ y -
        glauberCond (spinGibbsDist ψ) j σ x) 0 ≤ spinInfluence ψ i j := by
  let p : S → ℝ := fun σ ↦ glauberCond (spinGibbsDist ψ) j σ x
  let h : S → ℝ := fun σ ↦ symInteraction ψ i j (y i) σ - symInteraction ψ i j (x i) σ
  let c : ℝ := ∑ k ∈ Finset.univ.erase j,
    (symInteraction ψ i k (y i) (x k) - symInteraction ψ i k (x i) (x k))
  have hw_ratio (σ : S) :
      spinGibbsWeight ψ (Function.update y j σ) =
        spinGibbsWeight ψ (Function.update x j σ) * Real.exp c * Real.exp (h σ) := by
    let z : Fin n → S := Function.update x j σ
    have hyj : Function.update y j σ = Function.update z i (y i) := by
      dsimp only [z]; nth_rw 1 [hxy]; rw [Function.update_comm hji]
    have hxj : Function.update x j σ = Function.update z i (x i) := by
      dsimp only [z]; rw [← Function.update_of_ne hji.symm σ x, Function.update_eq_self]
    have hdiv := spinGibbsWeight_update_div ψ z i (y i) (x i)
    rw [← hyj, ← hxj] at hdiv
    have hexp_sum :
        ∑ k : Fin n, (symInteraction ψ i k (y i) (z k) - symInteraction ψ i k (x i) (z k)) =
          c + h σ := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), add_comm]
      exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun k hk ↦ by
        rw [show z k = x k from Function.update_of_ne (Finset.mem_erase.mp hk).1 σ x])
        (by simp [z, h])
    rw [hexp_sum, Real.exp_add] at hdiv
    have hwx := (spinGibbsWeight_pos ψ (Function.update x j σ)).ne'
    calc
      spinGibbsWeight ψ (Function.update y j σ)
          = (spinGibbsWeight ψ (Function.update y j σ) /
              spinGibbsWeight ψ (Function.update x j σ)) *
            spinGibbsWeight ψ (Function.update x j σ) := (div_mul_cancel₀ _ hwx).symm
      _ = spinGibbsWeight ψ (Function.update x j σ) * Real.exp c * Real.exp (h σ) := by
          rw [hdiv]; ring
  have hcond_tilt (σ : S) :
      glauberCond (spinGibbsDist ψ) j σ y =
        p σ * Real.exp (h σ) / ∑ τ : S, p τ * Real.exp (h τ) := by
    have hZ : (∑ z : Fin n → S, spinGibbsWeight ψ z) ≠ 0 := (spinGibbsPartition_pos ψ).ne'
    set Dx : ℝ := ∑ τ : S, spinGibbsWeight ψ (Function.update x j τ)
    have hDx : Dx ≠ 0 :=
      (Finset.sum_pos (fun τ _ ↦ spinGibbsWeight_pos ψ _) Finset.univ_nonempty).ne'
    have hp_eq (τ : S) : p τ = spinGibbsWeight ψ (Function.update x j τ) / Dx := by
      dsimp only [p]; rw [glauberCond_def]; simp only [spinGibbsDist_apply, ← Finset.sum_div]
      exact div_div_div_cancel_right₀ hZ _ _
    rw [glauberCond_def]; simp only [spinGibbsDist_apply, ← Finset.sum_div]
    rw [div_div_div_cancel_right₀ hZ]; simp_rw [hw_ratio, hp_eq]
    have hnum : spinGibbsWeight ψ (Function.update x j σ) * Real.exp c * Real.exp (h σ) =
        (Real.exp c * Dx) * (spinGibbsWeight ψ (Function.update x j σ) / Dx * Real.exp (h σ)) := by
      field_simp [hDx]
    have hden : (∑ τ : S, spinGibbsWeight ψ (Function.update x j τ) * Real.exp c * Real.exp (h τ)) =
        (Real.exp c * Dx) * ∑ τ : S,
          spinGibbsWeight ψ (Function.update x j τ) / Dx * Real.exp (h τ) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun τ _ ↦ by field_simp [hDx]
    rw [hnum, hden]; exact mul_div_mul_left _ _ (mul_ne_zero (Real.exp_pos c).ne' hDx)
  have hosc (σ σ' : S) : |h σ - h σ'| ≤ 4 * spinInfluence ψ i j := by
    linarith [abs_sub (h σ) (h σ'), abs_symInteraction_sub_le ψ i j (y i) (x i) σ,
      abs_symInteraction_sub_le ψ i j (y i) (x i) σ']
  have htv := tv_tilt_le
    (fun σ ↦ glauberCond_nonneg (fun z ↦ (spinGibbsDist_pos ψ z).le) j σ x)
    (sum_glauberCond_eq_one (fun z ↦ (spinGibbsDist_pos ψ z).le) (spinGibbsDist_pos ψ x) j)
    (mul_nonneg (by norm_num) (spinInfluence_nonneg ψ i j)) hosc
  simp_rw [hcond_tilt]; linarith

private lemma exp_two_thirds_le_two : Real.exp (2 / 3 : ℝ) ≤ 2 := by
  have hcube : Real.exp (2 / 3 : ℝ) ^ 3 ≤ (2 : ℝ) ^ 3 := by
    have h1 : Real.exp (2 / 3 : ℝ) ^ 3 = Real.exp 1 ^ 2 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
    rw [h1]; nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  have hpos : 0 < Real.exp (2 / 3 : ℝ) ^ 2 + 2 * Real.exp (2 / 3 : ℝ) + 4 := by
    nlinarith [Real.exp_pos (2 / 3 : ℝ)]
  nlinarith [show (Real.exp (2 / 3 : ℝ) - 2) *
      (Real.exp (2 / 3 : ℝ) ^ 2 + 2 * Real.exp (2 / 3 : ℝ) + 4) ≤ 0 by linarith]

/-- Lower bound on the single-site conditional probability in terms of `spinMaxInfluence ψ`:
for $|\mathcal{S}| \ge 2$ with $q = |\mathcal{S}| - 1$,
$\pi_i(\sigma \mid x) \ge (1 + q \exp(2 \|J\| / q))^{-1}$. -/
lemma glauberCond_spinGibbsDist_ge {n : ℕ} {S : Type*} [Fintype S] [Nonempty S]
    (ψ : Fin n → Fin n → S → S → ℝ) (hcard : 1 < Fintype.card S) (i : Fin n) (σ : S)
    (x : Fin n → S) :
    (1 + ((Fintype.card S : ℝ) - 1) *
      Real.exp (2 * spinMaxInfluence ψ / ((Fintype.card S : ℝ) - 1)))⁻¹ ≤
      glauberCond (spinGibbsDist ψ) i σ x := by
  classical
  set q : ℝ := (Fintype.card S : ℝ) - 1
  have hq_pos : 0 < q := by linarith [(Nat.one_lt_cast.mpr hcard : (1 : ℝ) < Fintype.card S)]
  rw [glauberCond_spinGibbsDist]
  have hden_pos : 0 < 1 + ∑ σ' ∈ Finset.univ.erase σ, Real.exp (∑ k : Fin n,
      (symInteraction ψ i k σ' (x k) - symInteraction ψ i k σ (x k))) := by
    have : 0 ≤ ∑ σ' ∈ Finset.univ.erase σ, Real.exp (∑ k : Fin n,
        (symInteraction ψ i k σ' (x k) - symInteraction ψ i k σ (x k))) :=
      Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le
    linarith
  refine inv_anti₀ hden_pos (add_le_add_right ?_ 1)
  have hsum_J : ∑ k : Fin n, spinInfluence ψ i k ≤ spinMaxInfluence ψ / q := by
    rw [le_div_iff₀ hq_pos, mul_comm]; exact mul_sum_spinInfluence_le ψ hcard i
  have hterm (σ' : S) :
      Real.exp (∑ k : Fin n, (symInteraction ψ i k σ' (x k) - symInteraction ψ i k σ (x k))) ≤
        Real.exp (2 * spinMaxInfluence ψ / q) := by
    refine Real.exp_le_exp.mpr ?_
    calc
      ∑ k : Fin n, (symInteraction ψ i k σ' (x k) - symInteraction ψ i k σ (x k))
          ≤ ∑ k : Fin n, 2 * spinInfluence ψ i k := Finset.sum_le_sum fun k _ ↦
            le_trans (le_abs_self _) (abs_symInteraction_sub_le ψ i k σ' σ (x k))
      _ = 2 * ∑ k : Fin n, spinInfluence ψ i k := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * spinMaxInfluence ψ / q := by
        rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hsum_J (by norm_num)
  calc
    ∑ σ' ∈ Finset.univ.erase σ, Real.exp (∑ k : Fin n,
        (symInteraction ψ i k σ' (x k) - symInteraction ψ i k σ (x k)))
        ≤ ∑ _σ' ∈ Finset.univ.erase σ, Real.exp (2 * spinMaxInfluence ψ / q) :=
      Finset.sum_le_sum fun σ' _ ↦ hterm σ'
    _ = q * Real.exp (2 * spinMaxInfluence ψ / q) := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ σ),
        Finset.card_univ, Nat.cast_sub (Nat.one_le_of_lt hcard), Nat.cast_one]

/-- Weak dependency holds for `spinGibbsDist ψ` whenever $\|J\| \le 1 / 3$. -/
theorem hasGlauberWeakDep_spinGibbsDist {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    [Nonempty S] (ψ : Fin n → Fin n → S → S → ℝ) (hJ : spinMaxInfluence ψ ≤ 1 / 3) :
    HasGlauberWeakDep (spinGibbsDist ψ) := by
  rw [hasGlauberWeakDep_iff]
  intro i x y hne hxy
  by_cases hcard : 1 < Fintype.card S
  · set q : ℝ := (Fintype.card S : ℝ) - 1
    have hq_ge_one : 1 ≤ q := by
      linarith [(Nat.ofNat_le_cast.mpr hcard : (2 : ℝ) ≤ Fintype.card S)]
    have hq_pos : 0 < q := by linarith
    have hrhs : ∑ j ∈ Finset.univ.erase i, ∑ σ ∈ Finset.univ.erase (x.1 j),
        max (glauberCond (spinGibbsDist ψ) j σ y.1 - glauberCond (spinGibbsDist ψ) j σ x.1) 0 ≤
        spinMaxInfluence ψ / q := calc
      _ ≤ ∑ j ∈ Finset.univ.erase i, ∑ σ : S,
            max (glauberCond (spinGibbsDist ψ) j σ y.1 -
              glauberCond (spinGibbsDist ψ) j σ x.1) 0 :=
        Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.erase_subset _ _) fun _ _ _ ↦ le_max_right _ _
      _ ≤ ∑ j ∈ Finset.univ.erase i, spinInfluence ψ i j := Finset.sum_le_sum fun j hj ↦
          sum_posPart_glauberCond_spinGibbsDist_le ψ (Finset.mem_erase.mp hj).1 hxy
      _ ≤ ∑ j : Fin n, spinInfluence ψ i j := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.erase_subset _ _) fun j _ _ ↦ spinInfluence_nonneg ψ i j
      _ ≤ spinMaxInfluence ψ / q := by
        rw [le_div_iff₀ hq_pos, mul_comm]; exact mul_sum_spinInfluence_le ψ hcard i
    have hexp : Real.exp (2 * spinMaxInfluence ψ / q) ≤ 2 := by
      refine (Real.exp_le_exp.mpr ?_).trans exp_two_thirds_le_two
      rw [div_le_iff₀ hq_pos]; nlinarith [spinMaxInfluence_nonneg ψ]
    have hinv_ge : spinMaxInfluence ψ / q ≤ (1 + q * Real.exp (2 * spinMaxInfluence ψ / q))⁻¹ :=
      calc
        spinMaxInfluence ψ / q ≤ (1 / 3 : ℝ) / q := div_le_div_of_nonneg_right hJ hq_pos.le
        _ = (3 * q)⁻¹ := by field_simp [hq_pos.ne']
        _ ≤ (1 + q * Real.exp (2 * spinMaxInfluence ψ / q))⁻¹ :=
          inv_anti₀ (by positivity) (by nlinarith)
    exact hrhs.trans (hinv_ge.trans (glauberCond_spinGibbsDist_ge ψ hcard i (y.1 i) x.1))
  · exfalso
    have : Subsingleton S := Fintype.card_le_one_iff_subsingleton.mp (not_lt.mp hcard)
    exact hne (Subtype.ext (funext fun _ ↦ Subsingleton.elim _ _))

/-- Lower bound on `glauberKappa (spinGibbsDist ψ)`: $(1 - \|J\|) / n \le \kappa(\pi)$. -/
theorem le_glauberKappa_spinGibbsDist {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    [Nonempty S] (hn : 0 < n) (ψ : Fin n → Fin n → S → S → ℝ) :
    (1 - spinMaxInfluence ψ) / (n : ℝ) ≤ glauberKappa (spinGibbsDist ψ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  refine le_glauberKappa_of_forall
    (div_le_div_of_nonneg_right (by linarith [spinMaxInfluence_nonneg ψ]) hn_pos.le)
    fun i x y hne hxy ↦ ?_
  have hcard : 1 < Fintype.card S := by
    by_contra hle
    have : Subsingleton S := Fintype.card_le_one_iff_subsingleton.mp (not_lt.mp hle)
    exact hne (Subtype.ext (funext fun _ ↦ Subsingleton.elim _ _))
  have hq_nn : (0 : ℝ) ≤ (Fintype.card S : ℝ) - 1 := by
    linarith [(Nat.one_lt_cast.mpr hcard : (1 : ℝ) < Fintype.card S)]
  have hsum_le : ∑ j ∈ Finset.univ.erase i, ∑ σ ∈ Finset.univ.erase (x.1 j),
      |glauberCond (spinGibbsDist ψ) j σ y.1 - glauberCond (spinGibbsDist ψ) j σ x.1| ≤
      spinMaxInfluence ψ := calc
    _ ≤ ∑ j ∈ Finset.univ.erase i, ∑ _σ ∈ Finset.univ.erase (x.1 j), spinInfluence ψ i j :=
      Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun σ _ ↦ by
        rw [abs_sub_comm]; exact abs_glauberCond_spinGibbsDist_sub_le ψ j σ hxy
    _ = ((Fintype.card S : ℝ) - 1) * ∑ j ∈ Finset.univ.erase i, spinInfluence ψ i j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Nat.cast_sub (Nat.one_le_of_lt hcard), Nat.cast_one]
    _ ≤ ((Fintype.card S : ℝ) - 1) * ∑ j : Fin n, spinInfluence ψ i j :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
        fun j _ _ ↦ spinInfluence_nonneg ψ i j) hq_nn
    _ ≤ spinMaxInfluence ψ := mul_sum_spinInfluence_le ψ hcard i
  rw [div_eq_inv_mul, ← one_div]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

end ConditionalAndBounds

/-! ### 4. High-temperature entropic contraction and concrete witness -/

section HighTempMain

/-- High-temperature entropic contraction for pairwise spin systems with explicit threshold
$\varepsilon = 1/3$: whenever $\|J\| \le 1/3$, the Glauber dynamics for `spinGibbsDist ψ`
satisfies entropic contraction with rate $(1 - \|J\|) / n$. -/
theorem highTempSpin_hasEntropicContraction_one_third {n : ℕ} {S : Type*}
    [Fintype S] [DecidableEq S] [Nonempty S] (hn : 0 < n)
    (ψ : Fin n → Fin n → S → S → ℝ) (hJ : spinMaxInfluence ψ ≤ 1 / 3) :
    HasEntropicContraction (glauberMatrix (spinGibbsDist ψ))
      (glauberSupportDist (spinGibbsDist ψ)) ((1 - spinMaxInfluence ψ) / (n : ℝ)) := by
  have hπ := isProbDist_spinGibbsDist ψ
  have hEC := (glauberMatrix_hasEntropicContraction hn hπ
    (isSingleCoordConnected_spinGibbsDist ψ) (hasGlauberWeakDep_spinGibbsDist ψ hJ)).1
  exact hEC.mono (isProbDist_glauberSupportDist hπ) (glauberSupportDist_pos _)
    (le_glauberKappa_spinGibbsDist hn ψ)

/-- Existence of a universal high-temperature threshold $\varepsilon \in (0, 1)$ (witnessed by
$\varepsilon = 1/3$) such that any pairwise spin system with $\|J\| \le \varepsilon$ exhibits
entropic contraction at rate $(1 - \|J\|) / n$. -/
theorem highTempSpin_hasEntropicContraction.{u} :
    ∃ ε ∈ Set.Ioo (0 : ℝ) 1,
      ∀ (n : ℕ) (S : Type u) [Fintype S] [DecidableEq S] [Nonempty S],
        0 < n → ∀ ψ : Fin n → Fin n → S → S → ℝ,
          spinMaxInfluence ψ ≤ ε →
            HasEntropicContraction (glauberMatrix (spinGibbsDist ψ))
              (glauberSupportDist (spinGibbsDist ψ)) ((1 - spinMaxInfluence ψ) / (n : ℝ)) :=
  ⟨1 / 3, by norm_num, fun _ _ _ _ _ hn ψ hJ ↦
    highTempSpin_hasEntropicContraction_one_third hn ψ hJ⟩

/-- Concrete $3$-site, $3$-color ferromagnetic Potts witness on `Fin 3 → Fin 3` with coupling
$1/12$: $0 < \|J\| = 1/6 \le 1/3$ and the Glauber dynamics satisfies entropic contraction with
positive rate $(1 - \|J\|) / 3 = 5 / 18$. -/
theorem highTempSpin_nonVacuity_witness :
    let ψ : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ :=
      fun _ _ σ τ ↦ if σ = τ then 1 / 12 else 0
    0 < spinMaxInfluence ψ ∧ spinMaxInfluence ψ ≤ 1 / 3 ∧
      0 < (1 - spinMaxInfluence ψ) / (3 : ℝ) ∧
      HasEntropicContraction (glauberMatrix (spinGibbsDist ψ))
        (glauberSupportDist (spinGibbsDist ψ)) ((1 - spinMaxInfluence ψ) / (3 : ℝ)) := by
  intro ψ
  have hsym_ne {i j : Fin 3} (hij : i ≠ j) (σ τ : Fin 3) :
      symInteraction ψ i j σ τ = if σ = τ then 1 / 12 else 0 := by
    simp only [symInteraction_apply, ψ]
    rcases lt_trichotomy i j with h | h | h
    · simp [h]
    · exact absurd h hij
    · simp [h, not_lt_of_gt h, eq_comm]
  have hJ_ne {i j : Fin 3} (hij : i ≠ j) : spinInfluence ψ i j = 1 / 24 := by
    refine le_antisymm
      (spinInfluence_le (by norm_num) fun σ σ' τ ↦ by
        rw [hsym_ne hij, hsym_ne hij]; split_ifs <;> norm_num) ?_
    have hle := abs_symInteraction_sub_le ψ i j (0 : Fin 3) (1 : Fin 3) (0 : Fin 3)
    rw [hsym_ne hij, hsym_ne hij] at hle; norm_num at hle; linarith
  have hrow_sum (i : Fin 3) : ∑ j : Fin 3, spinInfluence ψ i j = 1 / 12 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), spinInfluence_self, zero_add,
      Finset.sum_congr rfl fun j hj ↦ hJ_ne (Finset.mem_erase.mp hj).1.symm,
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin]
    norm_num
  have hmax_eq : spinMaxInfluence ψ = 1 / 6 := by
    refine le_antisymm
      (spinMaxInfluence_le (by norm_num) fun i ↦ by rw [hrow_sum i, Fintype.card_fin]; norm_num) ?_
    have hle := mul_sum_spinInfluence_le ψ (by simp : 1 < Fintype.card (Fin 3)) (0 : Fin 3)
    rw [hrow_sum 0, Fintype.card_fin] at hle; norm_num at hle; exact hle
  have hJ_le : spinMaxInfluence ψ ≤ 1 / 3 := by rw [hmax_eq]; norm_num
  refine ⟨by rw [hmax_eq]; norm_num, hJ_le, by rw [hmax_eq]; norm_num,
    highTempSpin_hasEntropicContraction_one_third (by omega : 0 < 3) ψ hJ_le⟩

end HighTempMain

end Papers.arxiv_2401_17148
