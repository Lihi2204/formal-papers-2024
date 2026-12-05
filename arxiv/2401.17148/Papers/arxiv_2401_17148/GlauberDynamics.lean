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

public import Papers.arxiv_2401_17148.GlauberSetup

/-!
# Glauber Dynamics: Sectional Curvature and Entropic Contraction (Section 3.4)

Formalization of Corollary 5 (`co:Glauber`) from Section 3.4 of Caputo, Münch, and Salez,
*Entropy and curvature: beyond the Peres-Tetali conjecture* (`arXiv:2401.17148`), under standard
Lean axioms, building on `Papers.arxiv_2401_17148.GlauberSetup`:

* **Weak dependency condition (`assume:weakdep`)**: `HasGlauberWeakDep`.
* **Contraction constant (`def:kappa`)**: `glauberKappa`, `glauberKappa_le_of_update`,
  `le_glauberKappa_of_forall`, and `glauberKappa_nonneg`.
* **7-branch coupling and entropic contraction (`co:Glauber`)**:
  `glauberMatrix_hasNonnegSectionalCurvature`, `glauberMatrix_hasGeometricContraction`,
  `glauberMatrix_hasEntropicContraction`, and the concrete correlated $2$-site Ising witness
  `glauber_ising_two_witness`.

## Main declarations

* `Papers.arxiv_2401_17148.HasGlauberWeakDep`,
  `Papers.arxiv_2401_17148.glauberKappa`,
  `Papers.arxiv_2401_17148.glauberKappa_le_of_update`,
  `Papers.arxiv_2401_17148.le_glauberKappa_of_forall`,
  `Papers.arxiv_2401_17148.glauberKappa_nonneg`.
* `Papers.arxiv_2401_17148.glauberMatrix_hasNonnegSectionalCurvature`,
  `Papers.arxiv_2401_17148.glauberMatrix_hasGeometricContraction`,
  `Papers.arxiv_2401_17148.glauberMatrix_hasEntropicContraction`,
  `Papers.arxiv_2401_17148.glauber_ising_two_witness`.

## Source correspondence

* Section 3.4 (Glauber Dynamics), Corollary 5 (`co:Glauber`):
  * Eq. (`assume:weakdep`): `HasGlauberWeakDep`.
  * Eq. (`def:kappa`): `glauberKappa`, `glauberKappa_nonneg`.
  * Explicit 7-branch coupling, non-negative sectional curvature, geometric contraction, and
    entropic contraction: `glauberMatrix_hasNonnegSectionalCurvature`,
    `glauberMatrix_hasGeometricContraction`, `glauberMatrix_hasEntropicContraction`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix
open Finset ProbabilityTheory

namespace Papers.arxiv_2401_17148

/-! ### Weak dependency coupling and entropic contraction -/

section GlauberContraction

/-- Weak dependency condition for a probability distribution $\pi$ on $\mathcal{S}^n$: for every
coordinate $i \in [n]$ and all $x, y \in \mathcal{X}$ differing exactly at coordinate $i$,
$\sum_{j \ne i} \sum_{\sigma \ne x_j} (\pi_j(\sigma \mid y) - \pi_j(\sigma \mid x))_+ \le
\pi_i(y_i \mid x)$. -/
def HasGlauberWeakDep {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (π : (Fin n → S) → ℝ) : Prop :=
  ∀ (i : Fin n) (x y : GlauberSupport π),
    x ≠ y → y.1 = Function.update x.1 i (y.1 i) →
      ∑ j ∈ Finset.univ.erase i, ∑ σ ∈ Finset.univ.erase (x.1 j),
        max (glauberCond π j σ y.1 - glauberCond π j σ x.1) 0 ≤
        glauberCond π i (y.1 i) x.1

/-- Definitional unfolding of `HasGlauberWeakDep`. -/
lemma hasGlauberWeakDep_def {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (π : (Fin n → S) → ℝ) :
    HasGlauberWeakDep π =
      (∀ (i : Fin n) (x y : GlauberSupport π),
        x ≠ y → y.1 = Function.update x.1 i (y.1 i) →
          ∑ j ∈ Finset.univ.erase i, ∑ σ ∈ Finset.univ.erase (x.1 j),
            max (glauberCond π j σ y.1 - glauberCond π j σ x.1) 0 ≤
            glauberCond π i (y.1 i) x.1) := by
  rfl

/-- Characterization of `HasGlauberWeakDep`. -/
@[simp, grind =]
lemma hasGlauberWeakDep_iff {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (π : (Fin n → S) → ℝ) :
    HasGlauberWeakDep π ↔
      ∀ (i : Fin n) (x y : GlauberSupport π),
        x ≠ y → y.1 = Function.update x.1 i (y.1 i) →
          ∑ j ∈ Finset.univ.erase i, ∑ σ ∈ Finset.univ.erase (x.1 j),
            max (glauberCond π j σ y.1 - glauberCond π j σ x.1) 0 ≤
            glauberCond π i (y.1 i) x.1 := by
  rfl

private noncomputable def glauberFlipTriples {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (π : (Fin n → S) → ℝ) : Finset (Fin n × GlauberSupport π × GlauberSupport π) :=
  Finset.univ.filter fun t ↦
    t.2.1 ≠ t.2.2 ∧ t.2.2.1 = Function.update t.2.1.1 t.1 (t.2.2.1 t.1)

/-- Entropic contraction constant for the Glauber dynamics:
$\kappa = \frac{1}{n} \min_{i, x, y} \bigl(1 - \sum_{j \ne i} \sum_{\sigma \ne x_j}
|\pi_j(\sigma \mid y) - \pi_j(\sigma \mid x)|\bigr)$, taking value $1/n$ on trivial supports
with no single-coordinate flips. -/
noncomputable def glauberKappa {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (π : (Fin n → S) → ℝ) : ℝ :=
  if h : (glauberFlipTriples π).Nonempty then
    (1 / (n : ℝ)) * (glauberFlipTriples π).inf' h fun t ↦
      1 - ∑ j ∈ Finset.univ.erase t.1, ∑ σ ∈ Finset.univ.erase (t.2.1.1 j),
        |glauberCond π j σ t.2.2.1 - glauberCond π j σ t.2.1.1|
  else 1 / (n : ℝ)

/-- Upper bound on `glauberKappa` from any single-coordinate flip triple `(i, x, y)`. -/
lemma glauberKappa_le_of_update {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (π : (Fin n → S) → ℝ) {i : Fin n} {x y : GlauberSupport π}
    (hne : x ≠ y) (hxy : y.1 = Function.update x.1 i (y.1 i)) :
    glauberKappa π ≤ (1 / (n : ℝ)) *
      (1 - ∑ j ∈ Finset.univ.erase i, ∑ σ ∈ Finset.univ.erase (x.1 j),
        |glauberCond π j σ y.1 - glauberCond π j σ x.1|) := by
  have hmem : (i, x, y) ∈ glauberFlipTriples π :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, hxy⟩
  have hne_s : (glauberFlipTriples π).Nonempty := ⟨(i, x, y), hmem⟩
  rw [glauberKappa]
  split_ifs
  exact mul_le_mul_of_nonneg_left (Finset.inf'_le _ hmem) (by positivity)

/-- Lower bound on `glauberKappa` from a uniform lower bound over all single-coordinate flips. -/
lemma le_glauberKappa_of_forall {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    {π : (Fin n → S) → ℝ} {c : ℝ} (hc_top : c ≤ 1 / (n : ℝ))
    (h : ∀ (i : Fin n) (x y : GlauberSupport π),
      x ≠ y → y.1 = Function.update x.1 i (y.1 i) →
      c ≤ (1 / (n : ℝ)) *
        (1 - ∑ j ∈ Finset.univ.erase i, ∑ σ ∈ Finset.univ.erase (x.1 j),
          |glauberCond π j σ y.1 - glauberCond π j σ x.1|)) :
    c ≤ glauberKappa π := by
  rw [glauberKappa]
  split_ifs with hne_s
  · by_cases hn0 : n = 0
    · subst hn0
      simp only [Nat.cast_zero, div_zero, zero_mul] at hc_top ⊢
      exact hc_top
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hn_pos]
      refine Finset.le_inf' hne_s _ fun t ht ↦ ?_
      obtain ⟨-, hne, hxy⟩ := Finset.mem_filter.mp ht
      have h' := h t.1 t.2.1 t.2.2 hne hxy
      rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hn_pos] at h'
      exact h'
  · exact hc_top

private lemma abs_sub_eq_max_add_max (a b : ℝ) :
    |a - b| = max (a - b) 0 + max (b - a) 0 := by
  rcases le_total b a with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h), max_eq_left (sub_nonneg.mpr h),
      max_eq_right (sub_nonpos.mpr h), add_zero]
  · rw [abs_of_nonpos (sub_nonpos.mpr h), max_eq_right (sub_nonpos.mpr h),
      max_eq_left (sub_nonneg.mpr h), zero_add, neg_sub]

private lemma min_add_max_sub (a b : ℝ) : min a b + max (a - b) 0 = a := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h), add_zero]
  · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]; ring

/-- Under `HasGlauberWeakDep`, the contraction constant `glauberKappa π` is nonnegative. -/
theorem glauberKappa_nonneg {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    {π : (Fin n → S) → ℝ} (hπ : ∀ z, 0 ≤ π z) (hwd : HasGlauberWeakDep π) :
    0 ≤ glauberKappa π := by
  refine le_glauberKappa_of_forall (by positivity) fun i x y hne hxy ↦ ?_
  have hyx : x.1 = Function.update y.1 i (x.1 i) := update_symm_of_update_eq hxy
  have h1 := (hasGlauberWeakDep_iff π).mp hwd i x y hne hxy
  have h2 := (hasGlauberWeakDep_iff π).mp hwd i y x hne.symm hyx
  have h2' : ∑ j ∈ Finset.univ.erase i, ∑ σ ∈ Finset.univ.erase (x.1 j),
      max (glauberCond π j σ x.1 - glauberCond π j σ y.1) 0 ≤
      glauberCond π i (x.1 i) x.1 := by
    have hcongr : ∑ j ∈ Finset.univ.erase i, ∑ σ ∈ Finset.univ.erase (x.1 j),
        max (glauberCond π j σ x.1 - glauberCond π j σ y.1) 0 =
        ∑ j ∈ Finset.univ.erase i, ∑ σ ∈ Finset.univ.erase (y.1 j),
          max (glauberCond π j σ x.1 - glauberCond π j σ y.1) 0 :=
      Finset.sum_congr rfl fun j hj ↦ by
        rw [apply_eq_of_update_eq_of_ne hxy (Finset.mem_erase.mp hj).1]
    rw [hcongr, glauberCond_eq_of_update_eq π hxy (x.1 i)]
    exact h2
  have habs : ∑ j ∈ Finset.univ.erase i, ∑ σ ∈ Finset.univ.erase (x.1 j),
      |glauberCond π j σ y.1 - glauberCond π j σ x.1| ≤
      glauberCond π i (y.1 i) x.1 + glauberCond π i (x.1 i) x.1 := by
    simp_rw [abs_sub_eq_max_add_max, Finset.sum_add_distrib]
    exact add_le_add h1 h2'
  have hxi_ne : x.1 i ≠ y.1 i := apply_ne_of_update_eq (fun h ↦ hne (Subtype.ext h)) hxy
  have hpair_le : glauberCond π i (y.1 i) x.1 + glauberCond π i (x.1 i) x.1 ≤ 1 := by
    rw [← sum_glauberCond_eq_one hπ x.2 i]
    have hle := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ ({y.1 i, x.1 i} : Finset S))
      (fun σ _ _ ↦ glauberCond_nonneg hπ i σ x.1)
    rwa [Finset.sum_pair hxi_ne.symm] at hle
  exact mul_nonneg (by positivity) (by linarith)

private noncomputable def pairMass {n : ℕ} {S : Type*} [DecidableEq S] {π : (Fin n → S) → ℝ}
    (a b : Fin n → S) (w : ℝ) : Matrix (GlauberSupport π) (GlauberSupport π) ℝ :=
  Matrix.of fun u v ↦ if u.1 = a ∧ v.1 = b then w else 0

private lemma pairMass_nonneg {n : ℕ} {S : Type*} [DecidableEq S] {π : (Fin n → S) → ℝ}
    {a b : Fin n → S} {w : ℝ} (hw : 0 ≤ w) (u v : GlauberSupport π) :
    0 ≤ pairMass (π := π) a b w u v := by
  dsimp [pairMass]; split_ifs <;> [exact hw; exact le_rfl]

private lemma pairMass_transpose {n : ℕ} {S : Type*} [DecidableEq S] {π : (Fin n → S) → ℝ}
    (a b : Fin n → S) (w : ℝ) (u v : GlauberSupport π) :
    pairMass (π := π) a b w u v = pairMass (π := π) b a w v u := by
  simp [pairMass, and_comm]

private lemma pairMass_row_sum {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    {π : (Fin n → S) → ℝ} {a b : Fin n → S} {w : ℝ} (hb : w = 0 ∨ 0 < π b)
    (u : GlauberSupport π) :
    ∑ v : GlauberSupport π, pairMass (π := π) a b w u v = if u.1 = a then w else 0 := by
  rcases hb with rfl | hpos
  · simp [pairMass]
  · let b' : GlauberSupport π := ⟨b, hpos⟩
    rw [Finset.sum_eq_single b' (fun v _ hv ↦ by
        simp only [pairMass, Matrix.of_apply]
        exact ite_eq_right_iff.mpr fun h ↦ absurd (Subtype.ext h.2) hv)
      (fun h ↦ absurd (Finset.mem_univ b') h)]
    by_cases hu : u.1 = a <;> simp [pairMass, b', hu]

private lemma pairMass_total {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    {π : (Fin n → S) → ℝ} {a b : Fin n → S} {w : ℝ}
    (ha : w = 0 ∨ 0 < π a) (hb : w = 0 ∨ 0 < π b) :
    ∑ u : GlauberSupport π, ∑ v : GlauberSupport π, pairMass (π := π) a b w u v = w := by
  simp_rw [pairMass_row_sum hb]
  rcases ha with rfl | hpos
  · simp
  · let a' : GlauberSupport π := ⟨a, hpos⟩
    rw [Finset.sum_eq_single a' (fun u _ hu ↦
      ite_eq_right_iff.mpr fun h ↦ absurd (Subtype.ext h) hu)
      (fun h ↦ absurd (Finset.mem_univ a') h)]
    simp [a']

private lemma pairMass_eq_zero_of_ne {n : ℕ} {S : Type*} [DecidableEq S] {π : (Fin n → S) → ℝ}
    {a b : Fin n → S} {w : ℝ} {u v : GlauberSupport π} (h : ¬ (u.1 = a ∧ v.1 = b)) :
    pairMass (π := π) a b w u v = 0 := by
  simp [pairMass, h]

private lemma cond_stay_balance {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    {π : (Fin n → S) → ℝ} (hπ : ∀ z, 0 ≤ π z) {i j : Fin n} (hji : j ≠ i)
    {x y : GlauberSupport π} (hxy : y.1 = Function.update x.1 i (y.1 i)) :
    glauberCond π j (x.1 j) x.1 +
      ∑ σ ∈ Finset.univ.erase (x.1 j), max (glauberCond π j σ x.1 - glauberCond π j σ y.1) 0 =
    glauberCond π j (y.1 j) y.1 +
      ∑ σ ∈ Finset.univ.erase (x.1 j), max (glauberCond π j σ y.1 - glauberCond π j σ x.1) 0 := by
  have hxj : y.1 j = x.1 j := apply_eq_of_update_eq_of_ne hxy hji
  have hsx : glauberCond π j (x.1 j) x.1 +
      ∑ σ ∈ Finset.univ.erase (x.1 j), glauberCond π j σ x.1 = 1 := by
    rw [Finset.add_sum_erase Finset.univ (fun σ ↦ glauberCond π j σ x.1) (Finset.mem_univ _),
      sum_glauberCond_eq_one hπ x.2 j]
  have hsy : glauberCond π j (x.1 j) y.1 +
      ∑ σ ∈ Finset.univ.erase (x.1 j), glauberCond π j σ y.1 = 1 := by
    rw [Finset.add_sum_erase Finset.univ (fun σ ↦ glauberCond π j σ y.1) (Finset.mem_univ _),
      sum_glauberCond_eq_one hπ y.2 j]
  have hdiff : ∑ σ ∈ Finset.univ.erase (x.1 j),
      (max (glauberCond π j σ x.1 - glauberCond π j σ y.1) 0 -
        max (glauberCond π j σ y.1 - glauberCond π j σ x.1) 0) =
      ∑ σ ∈ Finset.univ.erase (x.1 j), (glauberCond π j σ x.1 - glauberCond π j σ y.1) := by
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rcases le_total (glauberCond π j σ y.1) (glauberCond π j σ x.1) with h | h
    · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h), sub_zero]
    · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]; ring
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at hdiff
  rw [hxj]
  linarith

private noncomputable def glauberFlipCouplingDiag {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (π : (Fin n → S) → ℝ) (i : Fin n) (x y : GlauberSupport π) :
    Matrix (GlauberSupport π) (GlauberSupport π) ℝ :=
  pairMass x.1 x.1 ((1 / (n : ℝ)) * (glauberCond π i (x.1 i) y.1 -
    ∑ j ∈ Finset.univ.erase i, ∑ σ ∈ Finset.univ.erase (x.1 j),
      max (glauberCond π j σ x.1 - glauberCond π j σ y.1) 0)) +
  pairMass y.1 y.1 ((1 / (n : ℝ)) * (glauberCond π i (y.1 i) x.1 -
    ∑ j ∈ Finset.univ.erase i, ∑ σ ∈ Finset.univ.erase (x.1 j),
      max (glauberCond π j σ y.1 - glauberCond π j σ x.1) 0)) +
  ∑ σ ∈ (Finset.univ.erase (x.1 i)).erase (y.1 i),
    pairMass (Function.update x.1 i σ) (Function.update x.1 i σ)
      ((1 / (n : ℝ)) * glauberCond π i σ x.1)

private noncomputable def glauberFlipCouplingOff {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (π : (Fin n → S) → ℝ) (i : Fin n) (x y : GlauberSupport π) :
    Matrix (GlauberSupport π) (GlauberSupport π) ℝ :=
  (∑ j ∈ Finset.univ.erase i, ∑ σ ∈ Finset.univ.erase (x.1 j),
    pairMass (Function.update x.1 j σ) (Function.update y.1 j σ)
      ((1 / (n : ℝ)) * min (glauberCond π j σ x.1) (glauberCond π j σ y.1))) +
  (∑ j ∈ Finset.univ.erase i, ∑ σ ∈ Finset.univ.erase (x.1 j),
    pairMass (Function.update x.1 j σ) x.1
      ((1 / (n : ℝ)) * max (glauberCond π j σ x.1 - glauberCond π j σ y.1) 0)) +
  (∑ j ∈ Finset.univ.erase i, ∑ σ ∈ Finset.univ.erase (x.1 j),
    pairMass y.1 (Function.update y.1 j σ)
      ((1 / (n : ℝ)) * max (glauberCond π j σ y.1 - glauberCond π j σ x.1) 0)) +
  pairMass x.1 y.1 ((1 / (n : ℝ)) *
    ∑ j ∈ Finset.univ.erase i, (glauberCond π j (x.1 j) x.1 +
      ∑ σ ∈ Finset.univ.erase (x.1 j),
        max (glauberCond π j σ x.1 - glauberCond π j σ y.1) 0))

private noncomputable def glauberFlipCoupling {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (π : (Fin n → S) → ℝ) (i : Fin n) (x y : GlauberSupport π) :
    Matrix (GlauberSupport π) (GlauberSupport π) ℝ :=
  glauberFlipCouplingDiag π i x y + glauberFlipCouplingOff π i x y

private lemma glauberFlipCoupling_transpose {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    {π : (Fin n → S) → ℝ} (hπ : ∀ z, 0 ≤ π z) {i : Fin n} {x y : GlauberSupport π}
    (hxy : y.1 = Function.update x.1 i (y.1 i)) (u v : GlauberSupport π) :
    glauberFlipCoupling π i x y u v = glauberFlipCoupling π i y x v u := by
  have herase_j (j : Fin n) (hj : j ∈ Finset.univ.erase i) :
      Finset.univ.erase (x.1 j) = Finset.univ.erase (y.1 j) := by
    rw [apply_eq_of_update_eq_of_ne hxy (Finset.mem_erase.mp hj).1]
  have hdiag : glauberFlipCouplingDiag π i x y u v = glauberFlipCouplingDiag π i y x v u := by
    simp only [glauberFlipCouplingDiag, Matrix.add_apply, Matrix.sum_apply]
    have h1 : pairMass (π := π) x.1 x.1 ((1 / (n : ℝ)) * (glauberCond π i (x.1 i) y.1 -
        ∑ j ∈ Finset.univ.erase i, ∑ σ ∈ Finset.univ.erase (x.1 j),
          max (glauberCond π j σ x.1 - glauberCond π j σ y.1) 0)) u v =
      pairMass (π := π) x.1 x.1 ((1 / (n : ℝ)) * (glauberCond π i (x.1 i) y.1 -
        ∑ j ∈ Finset.univ.erase i, ∑ σ ∈ Finset.univ.erase (y.1 j),
          max (glauberCond π j σ x.1 - glauberCond π j σ y.1) 0)) v u := by
      have hsum : ∑ j ∈ Finset.univ.erase i, ∑ σ ∈ Finset.univ.erase (x.1 j),
          max (glauberCond π j σ x.1 - glauberCond π j σ y.1) 0 =
        ∑ j ∈ Finset.univ.erase i, ∑ σ ∈ Finset.univ.erase (y.1 j),
          max (glauberCond π j σ x.1 - glauberCond π j σ y.1) 0 :=
        Finset.sum_congr rfl fun j hj ↦ by rw [herase_j j hj]
      rw [pairMass_transpose, hsum]
    have h2 : pairMass (π := π) y.1 y.1 ((1 / (n : ℝ)) * (glauberCond π i (y.1 i) x.1 -
        ∑ j ∈ Finset.univ.erase i, ∑ σ ∈ Finset.univ.erase (x.1 j),
          max (glauberCond π j σ y.1 - glauberCond π j σ x.1) 0)) u v =
      pairMass (π := π) y.1 y.1 ((1 / (n : ℝ)) * (glauberCond π i (y.1 i) x.1 -
        ∑ j ∈ Finset.univ.erase i, ∑ σ ∈ Finset.univ.erase (y.1 j),
          max (glauberCond π j σ y.1 - glauberCond π j σ x.1) 0)) v u := by
      have hsum : ∑ j ∈ Finset.univ.erase i, ∑ σ ∈ Finset.univ.erase (x.1 j),
          max (glauberCond π j σ y.1 - glauberCond π j σ x.1) 0 =
        ∑ j ∈ Finset.univ.erase i, ∑ σ ∈ Finset.univ.erase (y.1 j),
          max (glauberCond π j σ y.1 - glauberCond π j σ x.1) 0 :=
        Finset.sum_congr rfl fun j hj ↦ by rw [herase_j j hj]
      rw [pairMass_transpose, hsum]
    have h3 : (∑ σ ∈ (Finset.univ.erase (x.1 i)).erase (y.1 i),
        pairMass (π := π) (Function.update x.1 i σ) (Function.update x.1 i σ)
          ((1 / (n : ℝ)) * glauberCond π i σ x.1) u v) =
      ∑ σ ∈ (Finset.univ.erase (y.1 i)).erase (x.1 i),
        pairMass (π := π) (Function.update y.1 i σ) (Function.update y.1 i σ)
          ((1 / (n : ℝ)) * glauberCond π i σ y.1) v u := by
      rw [Finset.erase_right_comm]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [pairMass_transpose]
      have hup : Function.update x.1 i σ = Function.update y.1 i σ := by
        rw [hxy, Function.update_idem]
      rw [hup, glauberCond_eq_of_update_eq π hxy σ]
    rw [h1, h2, h3]; ring
  have hoff : glauberFlipCouplingOff π i x y u v = glauberFlipCouplingOff π i y x v u := by
    simp only [glauberFlipCouplingOff, Matrix.add_apply, Matrix.sum_apply]
    have h4 : (∑ j ∈ Finset.univ.erase i, ∑ σ ∈ Finset.univ.erase (x.1 j),
        pairMass (π := π) (Function.update x.1 j σ) (Function.update y.1 j σ)
          ((1 / (n : ℝ)) * min (glauberCond π j σ x.1) (glauberCond π j σ y.1)) u v) =
      ∑ j ∈ Finset.univ.erase i, ∑ σ ∈ Finset.univ.erase (y.1 j),
        pairMass (π := π) (Function.update y.1 j σ) (Function.update x.1 j σ)
          ((1 / (n : ℝ)) * min (glauberCond π j σ y.1) (glauberCond π j σ x.1)) v u := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [herase_j j hj]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [pairMass_transpose, min_comm]
    have h5 : (∑ j ∈ Finset.univ.erase i, ∑ σ ∈ Finset.univ.erase (x.1 j),
        pairMass (π := π) (Function.update x.1 j σ) x.1
          ((1 / (n : ℝ)) * max (glauberCond π j σ x.1 - glauberCond π j σ y.1) 0) u v) =
      ∑ j ∈ Finset.univ.erase i, ∑ σ ∈ Finset.univ.erase (y.1 j),
        pairMass (π := π) x.1 (Function.update x.1 j σ)
          ((1 / (n : ℝ)) * max (glauberCond π j σ x.1 - glauberCond π j σ y.1) 0) v u := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [herase_j j hj]
      exact Finset.sum_congr rfl fun σ _ ↦ pairMass_transpose _ _ _ u v
    have h6 : (∑ j ∈ Finset.univ.erase i, ∑ σ ∈ Finset.univ.erase (x.1 j),
        pairMass (π := π) y.1 (Function.update y.1 j σ)
          ((1 / (n : ℝ)) * max (glauberCond π j σ y.1 - glauberCond π j σ x.1) 0) u v) =
      ∑ j ∈ Finset.univ.erase i, ∑ σ ∈ Finset.univ.erase (y.1 j),
        pairMass (π := π) (Function.update y.1 j σ) y.1
          ((1 / (n : ℝ)) * max (glauberCond π j σ y.1 - glauberCond π j σ x.1) 0) v u := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [herase_j j hj]
      exact Finset.sum_congr rfl fun σ _ ↦ pairMass_transpose _ _ _ u v
    have h7 : pairMass (π := π) x.1 y.1 ((1 / (n : ℝ)) *
        ∑ j ∈ Finset.univ.erase i, (glauberCond π j (x.1 j) x.1 +
          ∑ σ ∈ Finset.univ.erase (x.1 j),
            max (glauberCond π j σ x.1 - glauberCond π j σ y.1) 0)) u v =
      pairMass (π := π) y.1 x.1 ((1 / (n : ℝ)) *
        ∑ j ∈ Finset.univ.erase i, (glauberCond π j (y.1 j) y.1 +
          ∑ σ ∈ Finset.univ.erase (y.1 j),
            max (glauberCond π j σ y.1 - glauberCond π j σ x.1) 0)) v u := by
      rw [pairMass_transpose]
      congr 2
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [cond_stay_balance hπ (Finset.mem_erase.mp hj).1 hxy, herase_j j hj]
    rw [h4, h5, h6, h7]; ring
  simp only [glauberFlipCoupling, Matrix.add_apply]
  rw [hdiag, hoff]

private lemma glauberFlipCoupling_row_sum {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    {π : (Fin n → S) → ℝ} (hπ : ∀ z, 0 ≤ π z) {i : Fin n} {x y : GlauberSupport π}
    (hne : x ≠ y) (hxy : y.1 = Function.update x.1 i (y.1 i)) (u : GlauberSupport π) :
    ∑ v : GlauberSupport π, glauberFlipCoupling π i x y u v = glauberMatrix π x u := by
  have hxi_ne : x.1 i ≠ y.1 i := apply_ne_of_update_eq (fun h ↦ hne (Subtype.ext h)) hxy
  let c (z : GlauberSupport π) (k : Fin n) (σ : S) : ℝ := glauberCond π k σ z.1
  have hcx_nn (k : Fin n) (σ : S) : 0 ≤ c x k σ := glauberCond_nonneg hπ k σ x.1
  have hcy_nn (k : Fin n) (σ : S) : 0 ≤ c y k σ := glauberCond_nonneg hπ k σ y.1
  have hpos3 (σ : S) : (1 / (n : ℝ)) * c x i σ = 0 ∨ 0 < π (Function.update x.1 i σ) := by
    by_cases h0 : c x i σ = 0
    · exact Or.inl (by simp [h0])
    · exact Or.inr (pos_of_glauberCond_pos hπ (lt_of_le_of_ne (hcx_nn i σ) (Ne.symm h0)))
  have hpos4y (j : Fin n) (σ : S) :
      (1 / (n : ℝ)) * min (c x j σ) (c y j σ) = 0 ∨ 0 < π (Function.update y.1 j σ) := by
    by_cases h0 : min (c x j σ) (c y j σ) = 0
    · exact Or.inl (by simp [h0])
    · have hp : 0 < min (c x j σ) (c y j σ) :=
        lt_of_le_of_ne (le_min (hcx_nn j σ) (hcy_nn j σ)) (Ne.symm h0)
      exact Or.inr (pos_of_glauberCond_pos hπ (lt_of_lt_of_le hp (min_le_right _ _)))
  have hpos6 (j : Fin n) (σ : S) :
      (1 / (n : ℝ)) * max (c y j σ - c x j σ) 0 = 0 ∨ 0 < π (Function.update y.1 j σ) := by
    by_cases h0 : max (c y j σ - c x j σ) 0 = 0
    · exact Or.inl (by simp [h0])
    · have hp : 0 < c y j σ - c x j σ := by
        by_contra hle; exact h0 (max_eq_right (not_lt.mp hle))
      exact Or.inr (pos_of_glauberCond_pos hπ (by linarith [hcx_nn j σ]))
  simp only [glauberFlipCoupling, glauberFlipCouplingDiag, glauberFlipCouplingOff,
    Matrix.add_apply, Matrix.sum_apply, Finset.sum_add_distrib]
  have hr1 : ∑ v, pairMass (π := π) x.1 x.1 ((1 / (n : ℝ)) * (c y i (x.1 i) -
      ∑ j ∈ Finset.univ.erase i, ∑ σ ∈ Finset.univ.erase (x.1 j),
        max (c x j σ - c y j σ) 0)) u v =
      if u.1 = x.1 then (1 / (n : ℝ)) * (c y i (x.1 i) -
        ∑ j ∈ Finset.univ.erase i, ∑ σ ∈ Finset.univ.erase (x.1 j),
          max (c x j σ - c y j σ) 0) else 0 := pairMass_row_sum (Or.inr x.2) u
  have hr2 : ∑ v, pairMass (π := π) y.1 y.1 ((1 / (n : ℝ)) * (c x i (y.1 i) -
      ∑ j ∈ Finset.univ.erase i, ∑ σ ∈ Finset.univ.erase (x.1 j),
        max (c y j σ - c x j σ) 0)) u v =
      if u.1 = y.1 then (1 / (n : ℝ)) * (c x i (y.1 i) -
        ∑ j ∈ Finset.univ.erase i, ∑ σ ∈ Finset.univ.erase (x.1 j),
          max (c y j σ - c x j σ) 0) else 0 := pairMass_row_sum (Or.inr y.2) u
  have hr3 : ∑ v, ∑ σ ∈ (Finset.univ.erase (x.1 i)).erase (y.1 i),
      pairMass (π := π) (Function.update x.1 i σ) (Function.update x.1 i σ)
        ((1 / (n : ℝ)) * c x i σ) u v =
      ∑ σ ∈ (Finset.univ.erase (x.1 i)).erase (y.1 i),
        if u.1 = Function.update x.1 i σ then (1 / (n : ℝ)) * c x i σ else 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun σ _ ↦ pairMass_row_sum (hpos3 σ) u
  have hr4 : ∑ v, ∑ j ∈ Finset.univ.erase i, ∑ σ ∈ Finset.univ.erase (x.1 j),
      pairMass (π := π) (Function.update x.1 j σ) (Function.update y.1 j σ)
        ((1 / (n : ℝ)) * min (c x j σ) (c y j σ)) u v =
      ∑ j ∈ Finset.univ.erase i, ∑ σ ∈ Finset.univ.erase (x.1 j),
        if u.1 = Function.update x.1 j σ then (1 / (n : ℝ)) * min (c x j σ) (c y j σ) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun σ _ ↦ pairMass_row_sum (hpos4y j σ) u
  have hr5 : ∑ v, ∑ j ∈ Finset.univ.erase i, ∑ σ ∈ Finset.univ.erase (x.1 j),
      pairMass (π := π) (Function.update x.1 j σ) x.1
        ((1 / (n : ℝ)) * max (c x j σ - c y j σ) 0) u v =
      ∑ j ∈ Finset.univ.erase i, ∑ σ ∈ Finset.univ.erase (x.1 j),
        if u.1 = Function.update x.1 j σ then
          (1 / (n : ℝ)) * max (c x j σ - c y j σ) 0 else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun σ _ ↦ pairMass_row_sum (Or.inr x.2) u
  have hr6 : ∑ v, ∑ j ∈ Finset.univ.erase i, ∑ σ ∈ Finset.univ.erase (x.1 j),
      pairMass (π := π) y.1 (Function.update y.1 j σ)
        ((1 / (n : ℝ)) * max (c y j σ - c x j σ) 0) u v =
      if u.1 = y.1 then
        (1 / (n : ℝ)) * ∑ j ∈ Finset.univ.erase i, ∑ σ ∈ Finset.univ.erase (x.1 j),
          max (c y j σ - c x j σ) 0 else 0 := by
    rw [Finset.sum_comm]
    have hinner : ∀ j ∈ Finset.univ.erase i, (∑ v, ∑ σ ∈ Finset.univ.erase (x.1 j),
        pairMass (π := π) y.1 (Function.update y.1 j σ)
          ((1 / (n : ℝ)) * max (c y j σ - c x j σ) 0) u v) =
        if u.1 = y.1 then
          (1 / (n : ℝ)) * ∑ σ ∈ Finset.univ.erase (x.1 j), max (c y j σ - c x j σ) 0 else 0 := by
      intro j _
      rw [Finset.sum_comm]
      have hpt : ∀ σ ∈ Finset.univ.erase (x.1 j),
          ∑ v, pairMass (π := π) y.1 (Function.update y.1 j σ)
            ((1 / (n : ℝ)) * max (c y j σ - c x j σ) 0) u v =
          if u.1 = y.1 then (1 / (n : ℝ)) * max (c y j σ - c x j σ) 0 else 0 :=
        fun σ _ ↦ pairMass_row_sum (hpos6 j σ) u
      rw [Finset.sum_congr rfl hpt]
      by_cases hu : u.1 = y.1
      · simp only [hu, ↓reduceIte, Finset.mul_sum]
      · simp [hu]
    rw [Finset.sum_congr rfl hinner]
    by_cases hu : u.1 = y.1
    · simp only [hu, ↓reduceIte, Finset.mul_sum]
    · simp [hu]
  have hr7 : ∑ v, pairMass (π := π) x.1 y.1 ((1 / (n : ℝ)) *
      (∑ j ∈ Finset.univ.erase i, c x j (x.1 j) +
        ∑ j ∈ Finset.univ.erase i, ∑ σ ∈ Finset.univ.erase (x.1 j),
          max (c x j σ - c y j σ) 0)) u v =
      if u.1 = x.1 then (1 / (n : ℝ)) * (∑ j ∈ Finset.univ.erase i, c x j (x.1 j) +
        ∑ j ∈ Finset.univ.erase i, ∑ σ ∈ Finset.univ.erase (x.1 j),
          max (c x j σ - c y j σ) 0) else 0 :=
    pairMass_row_sum (Or.inr y.2) u
  rw [hr1, hr2, hr3, hr4, hr5, hr6, hr7]
  have h17 : (if u.1 = x.1 then (1 / (n : ℝ)) * (c y i (x.1 i) -
        ∑ j ∈ Finset.univ.erase i, ∑ σ ∈ Finset.univ.erase (x.1 j),
          max (c x j σ - c y j σ) 0) else 0) +
      (if u.1 = x.1 then (1 / (n : ℝ)) * (∑ j ∈ Finset.univ.erase i, c x j (x.1 j) +
        ∑ j ∈ Finset.univ.erase i, ∑ σ ∈ Finset.univ.erase (x.1 j),
          max (c x j σ - c y j σ) 0) else 0) =
      (if u.1 = Function.update x.1 i (x.1 i) then (1 / (n : ℝ)) * c x i (x.1 i) else 0) +
      ∑ j ∈ Finset.univ.erase i,
        if u.1 = Function.update x.1 j (x.1 j) then (1 / (n : ℝ)) * c x j (x.1 j) else 0 := by
    have hci : c y i (x.1 i) = c x i (x.1 i) :=
      (glauberCond_eq_of_update_eq π hxy (x.1 i)).symm
    by_cases hu : u.1 = x.1
    · simp only [hu, ↓reduceIte, Function.update_eq_self, hci, ← Finset.mul_sum]
      ring
    · simp [hu, Function.update_eq_self]
  have h26 : (if u.1 = y.1 then (1 / (n : ℝ)) * (c x i (y.1 i) -
        ∑ j ∈ Finset.univ.erase i, ∑ σ ∈ Finset.univ.erase (x.1 j),
          max (c y j σ - c x j σ) 0) else 0) +
      (if u.1 = y.1 then (1 / (n : ℝ)) * ∑ j ∈ Finset.univ.erase i,
        ∑ σ ∈ Finset.univ.erase (x.1 j), max (c y j σ - c x j σ) 0 else 0) =
      if u.1 = Function.update x.1 i (y.1 i) then (1 / (n : ℝ)) * c x i (y.1 i) else 0 := by
    rw [← hxy]
    by_cases hu : u.1 = y.1
    · simp only [hu, ↓reduceIte]; ring
    · simp [hu]
  have h45 : (∑ j ∈ Finset.univ.erase i, ∑ σ ∈ Finset.univ.erase (x.1 j),
        if u.1 = Function.update x.1 j σ then (1 / (n : ℝ)) * min (c x j σ) (c y j σ) else 0) +
      (∑ j ∈ Finset.univ.erase i, ∑ σ ∈ Finset.univ.erase (x.1 j),
        if u.1 = Function.update x.1 j σ then
          (1 / (n : ℝ)) * max (c x j σ - c y j σ) 0 else 0) =
      ∑ j ∈ Finset.univ.erase i, ∑ σ ∈ Finset.univ.erase (x.1 j),
        if u.1 = Function.update x.1 j σ then (1 / (n : ℝ)) * c x j σ else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    split_ifs
    · rw [← mul_add, min_add_max_sub]
    · simp
  have hi_term :
      (if u.1 = Function.update x.1 i (x.1 i) then (1 / (n : ℝ)) * c x i (x.1 i) else 0) +
      (if u.1 = Function.update x.1 i (y.1 i) then (1 / (n : ℝ)) * c x i (y.1 i) else 0) +
      (∑ σ ∈ (Finset.univ.erase (x.1 i)).erase (y.1 i),
        if u.1 = Function.update x.1 i σ then (1 / (n : ℝ)) * c x i σ else 0) =
      ∑ σ : S, if u.1 = Function.update x.1 i σ then (1 / (n : ℝ)) * c x i σ else 0 := by
    have hy_mem : y.1 i ∈ Finset.univ.erase (x.1 i) :=
      Finset.mem_erase.mpr ⟨hxi_ne.symm, Finset.mem_univ _⟩
    let f : S → ℝ := fun σ ↦ if u.1 = Function.update x.1 i σ then (1 / (n : ℝ)) * c x i σ else 0
    change f (x.1 i) + f (y.1 i) + ∑ σ ∈ (Finset.univ.erase (x.1 i)).erase (y.1 i), f σ =
      ∑ σ : S, f σ
    rw [add_assoc, Finset.add_sum_erase _ f hy_mem,
      Finset.add_sum_erase _ f (Finset.mem_univ (x.1 i))]
  have hj_term :
      (∑ j ∈ Finset.univ.erase i,
        if u.1 = Function.update x.1 j (x.1 j) then (1 / (n : ℝ)) * c x j (x.1 j) else 0) +
      (∑ j ∈ Finset.univ.erase i, ∑ σ ∈ Finset.univ.erase (x.1 j),
        if u.1 = Function.update x.1 j σ then (1 / (n : ℝ)) * c x j σ else 0) =
      ∑ j ∈ Finset.univ.erase i, ∑ σ : S,
        if u.1 = Function.update x.1 j σ then (1 / (n : ℝ)) * c x j σ else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    let f : S → ℝ := fun σ ↦ if u.1 = Function.update x.1 j σ then (1 / (n : ℝ)) * c x j σ else 0
    exact Finset.add_sum_erase Finset.univ f (Finset.mem_univ (x.1 j))
  have hcomb :
      (if u.1 = Function.update x.1 i (x.1 i) then (1 / (n : ℝ)) * c x i (x.1 i) else 0) +
      (if u.1 = Function.update x.1 i (y.1 i) then (1 / (n : ℝ)) * c x i (y.1 i) else 0) +
      (∑ σ ∈ (Finset.univ.erase (x.1 i)).erase (y.1 i),
        if u.1 = Function.update x.1 i σ then (1 / (n : ℝ)) * c x i σ else 0) +
      ((∑ j ∈ Finset.univ.erase i,
          if u.1 = Function.update x.1 j (x.1 j) then (1 / (n : ℝ)) * c x j (x.1 j) else 0) +
        ∑ j ∈ Finset.univ.erase i, ∑ σ ∈ Finset.univ.erase (x.1 j),
          if u.1 = Function.update x.1 j σ then (1 / (n : ℝ)) * c x j σ else 0) =
      glauberMatrix π x u := by
    rw [hi_term, hj_term]
    let g : Fin n → ℝ := fun k ↦
      ∑ σ : S, if u.1 = Function.update x.1 k σ then (1 / (n : ℝ)) * c x k σ else 0
    change g i + ∑ j ∈ Finset.univ.erase i, g j = glauberMatrix π x u
    rw [Finset.add_sum_erase Finset.univ g (Finset.mem_univ i), glauberMatrix_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun σ _ ↦ by split_ifs <;> simp [c]
  linear_combination h17 + h26 + h45 + hcomb

private theorem exists_glauber_flip_coupling {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (hn : 0 < n) {π : (Fin n → S) → ℝ} (hπ : IsProbDist π) (hconn : IsSingleCoordConnected π)
    (hwd : HasGlauberWeakDep π) {i : Fin n} {x y : GlauberSupport π}
    (hne : x ≠ y) (hxy : y.1 = Function.update x.1 i (y.1 i)) :
    let _ := glauberMetricSpace hn hπ.nonneg hconn
    ∃ Γ : Matrix (GlauberSupport π) (GlauberSupport π) ℝ,
      IsCouplingMatrix Γ (glauberMatrix π x) (glauberMatrix π y) ∧
      (∀ u v : GlauberSupport π, dist x y < dist u v → Γ u v = 0) ∧
      ∑ u : GlauberSupport π, ∑ v : GlauberSupport π, Γ u v * dist u v ≤
        (1 - glauberKappa π) * dist x y := by
  let _ := glauberMetricSpace hn hπ.nonneg hconn
  have hyx : x.1 = Function.update y.1 i (x.1 i) := update_symm_of_update_eq hxy
  have hxi_ne : x.1 i ≠ y.1 i := apply_ne_of_update_eq (fun h ↦ hne (Subtype.ext h)) hxy
  have hdist_xy : dist x y = 1 := by
    rw [glauberMetricSpace_dist]
    exact (glauberDist_eq_one_iff hn hπ.nonneg hconn).mpr
      ((mem_glauberGenSet_iff).mpr ⟨hne, i, hxy⟩)
  let c (z : GlauberSupport π) (k : Fin n) (σ : S) : ℝ := glauberCond π k σ z.1
  have hcx_nn (k : Fin n) (σ : S) : 0 ≤ c x k σ := glauberCond_nonneg hπ.nonneg k σ x.1
  have hcy_nn (k : Fin n) (σ : S) : 0 ≤ c y k σ := glauberCond_nonneg hπ.nonneg k σ y.1
  have hw₁_nn : 0 ≤ (1 / (n : ℝ)) * (c y i (x.1 i) -
      ∑ j ∈ Finset.univ.erase i, ∑ σ ∈ Finset.univ.erase (x.1 j), max (c x j σ - c y j σ) 0) := by
    refine mul_nonneg (by positivity) (sub_nonneg.mpr ?_)
    have hcongr : ∑ j ∈ Finset.univ.erase i, ∑ σ ∈ Finset.univ.erase (x.1 j),
        max (c x j σ - c y j σ) 0 =
        ∑ j ∈ Finset.univ.erase i, ∑ σ ∈ Finset.univ.erase (y.1 j),
          max (c x j σ - c y j σ) 0 :=
      Finset.sum_congr rfl fun j hj ↦ by
        rw [apply_eq_of_update_eq_of_ne hxy (Finset.mem_erase.mp hj).1]
    rw [hcongr]
    exact (hasGlauberWeakDep_iff π).mp hwd i y x hne.symm hyx
  have hw₂_nn : 0 ≤ (1 / (n : ℝ)) * (c x i (y.1 i) -
      ∑ j ∈ Finset.univ.erase i, ∑ σ ∈ Finset.univ.erase (x.1 j), max (c y j σ - c x j σ) 0) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr ((hasGlauberWeakDep_iff π).mp hwd i x y hne hxy))
  have hw₇_nn : 0 ≤ (1 / (n : ℝ)) * ∑ j ∈ Finset.univ.erase i, (c x j (x.1 j) +
      ∑ σ ∈ Finset.univ.erase (x.1 j), max (c x j σ - c y j σ) 0) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦
      add_nonneg (hcx_nn _ _) (Finset.sum_nonneg fun _ _ ↦ le_max_right _ _))
  have hdiag_nn (u v : GlauberSupport π) : 0 ≤ glauberFlipCouplingDiag π i x y u v := by
    simp only [glauberFlipCouplingDiag, Matrix.add_apply, Matrix.sum_apply]
    refine add_nonneg (add_nonneg (pairMass_nonneg hw₁_nn u v) (pairMass_nonneg hw₂_nn u v))
      (Finset.sum_nonneg fun σ _ ↦
        pairMass_nonneg (mul_nonneg (by positivity) (hcx_nn i σ)) u v)
  have hoff_nn (u v : GlauberSupport π) : 0 ≤ glauberFlipCouplingOff π i x y u v := by
    simp only [glauberFlipCouplingOff, Matrix.add_apply, Matrix.sum_apply]
    refine add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) (pairMass_nonneg hw₇_nn u v)
    · exact Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun σ _ ↦
        pairMass_nonneg (mul_nonneg (by positivity) (le_min (hcx_nn j σ) (hcy_nn j σ))) u v
    · exact Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun σ _ ↦
        pairMass_nonneg (mul_nonneg (by positivity) (le_max_right _ _)) u v
    · exact Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun σ _ ↦
        pairMass_nonneg (mul_nonneg (by positivity) (le_max_right _ _)) u v
  have hrow (u : GlauberSupport π) :
      ∑ v, glauberFlipCoupling π i x y u v = glauberMatrix π x u :=
    glauberFlipCoupling_row_sum hπ.nonneg hne hxy u
  have hcol (v : GlauberSupport π) :
      ∑ u, glauberFlipCoupling π i x y u v = glauberMatrix π y v := by
    simp_rw [glauberFlipCoupling_transpose hπ.nonneg hxy]
    exact glauberFlipCoupling_row_sum hπ.nonneg hne.symm hyx v
  have hdiag_zero (u v : GlauberSupport π) (huv : u ≠ v) :
      glauberFlipCouplingDiag π i x y u v = 0 := by
    simp only [glauberFlipCouplingDiag, Matrix.add_apply, Matrix.sum_apply]
    rw [pairMass_eq_zero_of_ne fun h ↦ huv (Subtype.ext (h.1.trans h.2.symm)),
      pairMass_eq_zero_of_ne fun h ↦ huv (Subtype.ext (h.1.trans h.2.symm)),
      Finset.sum_eq_zero fun σ _ ↦
        pairMass_eq_zero_of_ne fun h ↦ huv (Subtype.ext (h.1.trans h.2.symm))]
    ring
  have hsupp (u v : GlauberSupport π) (hgt : dist x y < dist u v) :
      glauberFlipCoupling π i x y u v = 0 := by
    rw [hdist_xy] at hgt
    have huv : u ≠ v := fun h ↦ by subst h; rw [dist_self] at hgt; linarith
    simp only [glauberFlipCoupling, Matrix.add_apply]
    rw [hdiag_zero u v huv, zero_add]
    simp only [glauberFlipCouplingOff, Matrix.add_apply, Matrix.sum_apply]
    have h4 : ∑ j ∈ Finset.univ.erase i, ∑ σ ∈ Finset.univ.erase (x.1 j),
        pairMass (π := π) (Function.update x.1 j σ) (Function.update y.1 j σ)
          ((1 / (n : ℝ)) * min (c x j σ) (c y j σ)) u v = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ Finset.sum_eq_zero fun σ _ ↦
        pairMass_eq_zero_of_ne fun h ↦ ?_
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      have hup : v.1 = Function.update u.1 i (v.1 i) := by
        rw [h.1, h.2, hxy, Function.update_comm hji.symm, Function.update_self]
      have hle : dist u v ≤ 1 := by
        rw [glauberMetricSpace_dist]; exact glauberDist_le_one_of_update hn hπ.nonneg hconn hup
      linarith
    have h5 : ∑ j ∈ Finset.univ.erase i, ∑ σ ∈ Finset.univ.erase (x.1 j),
        pairMass (π := π) (Function.update x.1 j σ) x.1
          ((1 / (n : ℝ)) * max (c x j σ - c y j σ) 0) u v = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun σ _ ↦
        pairMass_eq_zero_of_ne fun h ↦ ?_
      have hup : v.1 = Function.update u.1 j (v.1 j) := by
        rw [h.1, h.2, Function.update_idem, Function.update_eq_self]
      have hle : dist u v ≤ 1 := by
        rw [glauberMetricSpace_dist]; exact glauberDist_le_one_of_update hn hπ.nonneg hconn hup
      linarith
    have h6 : ∑ j ∈ Finset.univ.erase i, ∑ σ ∈ Finset.univ.erase (x.1 j),
        pairMass (π := π) y.1 (Function.update y.1 j σ)
          ((1 / (n : ℝ)) * max (c y j σ - c x j σ) 0) u v = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun σ _ ↦
        pairMass_eq_zero_of_ne fun h ↦ ?_
      have hup : v.1 = Function.update u.1 j (v.1 j) := by
        rw [h.1, h.2, Function.update_self]
      have hle : dist u v ≤ 1 := by
        rw [glauberMetricSpace_dist]; exact glauberDist_le_one_of_update hn hπ.nonneg hconn hup
      linarith
    have h7 : pairMass (π := π) x.1 y.1 ((1 / (n : ℝ)) *
        ∑ j ∈ Finset.univ.erase i, (c x j (x.1 j) +
          ∑ σ ∈ Finset.univ.erase (x.1 j), max (c x j σ - c y j σ) 0)) u v = 0 :=
      pairMass_eq_zero_of_ne fun h ↦ by
        have hup : v.1 = Function.update u.1 i (v.1 i) := by
          rw [h.1, h.2, hxy, Function.update_self]
        have hle : dist u v ≤ 1 := by
          rw [glauberMetricSpace_dist]; exact glauberDist_le_one_of_update hn hπ.nonneg hconn hup
        linarith
    rw [h4, h5, h6, h7]; ring
  have hdiag_sum : ∑ u, ∑ v, glauberFlipCouplingDiag π i x y u v =
      (1 / (n : ℝ)) * (1 - ∑ j ∈ Finset.univ.erase i, ∑ σ ∈ Finset.univ.erase (x.1 j),
        |c y j σ - c x j σ|) := by
    have hpos3 (σ : S) : (1 / (n : ℝ)) * c x i σ = 0 ∨ 0 < π (Function.update x.1 i σ) := by
      by_cases h0 : c x i σ = 0
      · exact Or.inl (by simp [h0])
      · exact Or.inr (pos_of_glauberCond_pos hπ.nonneg
          (lt_of_le_of_ne (hcx_nn i σ) (Ne.symm h0)))
    simp only [glauberFlipCouplingDiag, Matrix.add_apply, Matrix.sum_apply, Finset.sum_add_distrib]
    rw [pairMass_total (Or.inr x.2) (Or.inr x.2), pairMass_total (Or.inr y.2) (Or.inr y.2)]
    have ht3 : ∑ u, ∑ v, ∑ σ ∈ (Finset.univ.erase (x.1 i)).erase (y.1 i),
        pairMass (π := π) (Function.update x.1 i σ) (Function.update x.1 i σ)
          ((1 / (n : ℝ)) * c x i σ) u v =
        (1 / (n : ℝ)) * ∑ σ ∈ (Finset.univ.erase (x.1 i)).erase (y.1 i), c x i σ := by
      calc
        ∑ u, ∑ v, ∑ σ ∈ (Finset.univ.erase (x.1 i)).erase (y.1 i),
            pairMass (π := π) (Function.update x.1 i σ) (Function.update x.1 i σ)
              ((1 / (n : ℝ)) * c x i σ) u v
            = ∑ u, ∑ σ ∈ (Finset.univ.erase (x.1 i)).erase (y.1 i), ∑ v,
                pairMass (π := π) (Function.update x.1 i σ) (Function.update x.1 i σ)
                  ((1 / (n : ℝ)) * c x i σ) u v :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ σ ∈ (Finset.univ.erase (x.1 i)).erase (y.1 i), ∑ u, ∑ v,
              pairMass (π := π) (Function.update x.1 i σ) (Function.update x.1 i σ)
                ((1 / (n : ℝ)) * c x i σ) u v := Finset.sum_comm
        _ = ∑ σ ∈ (Finset.univ.erase (x.1 i)).erase (y.1 i), (1 / (n : ℝ)) * c x i σ :=
              Finset.sum_congr rfl fun σ _ ↦ pairMass_total (hpos3 σ) (hpos3 σ)
        _ = (1 / (n : ℝ)) * ∑ σ ∈ (Finset.univ.erase (x.1 i)).erase (y.1 i), c x i σ :=
              (Finset.mul_sum _ _ _).symm
    rw [ht3]
    have hci : glauberCond π i (x.1 i) y.1 = glauberCond π i (x.1 i) x.1 :=
      (glauberCond_eq_of_update_eq π hxy (x.1 i)).symm
    have hsum_i : c x i (x.1 i) + c x i (y.1 i) +
        ∑ σ ∈ (Finset.univ.erase (x.1 i)).erase (y.1 i), c x i σ = 1 := by
      have hy_mem : y.1 i ∈ Finset.univ.erase (x.1 i) :=
        Finset.mem_erase.mpr ⟨hxi_ne.symm, Finset.mem_univ _⟩
      rw [add_assoc, Finset.add_sum_erase _ (fun σ ↦ c x i σ) hy_mem,
        Finset.add_sum_erase _ (fun σ ↦ c x i σ) (Finset.mem_univ (x.1 i))]
      exact sum_glauberCond_eq_one hπ.nonneg x.2 i
    have habs_sum :
        (∑ j ∈ Finset.univ.erase i, ∑ σ ∈ Finset.univ.erase (x.1 j),
          max (c y j σ - c x j σ) 0) +
        (∑ j ∈ Finset.univ.erase i, ∑ σ ∈ Finset.univ.erase (x.1 j),
          max (c x j σ - c y j σ) 0) =
        ∑ j ∈ Finset.univ.erase i, ∑ σ ∈ Finset.univ.erase (x.1 j), |c y j σ - c x j σ| := by
      simp_rw [abs_sub_eq_max_add_max, Finset.sum_add_distrib]
    dsimp only [c] at hsum_i habs_sum ⊢
    rw [hci]
    linear_combination (1 / (n : ℝ)) * hsum_i - (1 / (n : ℝ)) * habs_sum
  refine ⟨glauberFlipCoupling π i x y,
    ⟨fun u v ↦ add_nonneg (hdiag_nn u v) (hoff_nn u v), hrow, hcol⟩, hsupp, ?_⟩
  rw [hdist_xy, mul_one]
  have htot : ∑ u, ∑ v, glauberFlipCoupling π i x y u v = 1 := by
    simp_rw [hrow]
    exact (isStochasticMatrix_glauberMatrix hn hπ).row_sum x
  have hdist_le : ∑ u, ∑ v, glauberFlipCoupling π i x y u v * dist u v ≤
      ∑ u, ∑ v, glauberFlipCouplingOff π i x y u v := by
    refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
    by_cases huv : u = v
    · subst huv; simp only [dist_self, mul_zero]; exact hoff_nn u u
    · have hΓeq : glauberFlipCoupling π i x y u v = glauberFlipCouplingOff π i x y u v := by
        simp [glauberFlipCoupling, hdiag_zero u v huv]
      by_cases hle : dist u v ≤ 1
      · rw [hΓeq]; exact mul_le_of_le_one_right (hoff_nn u v) hle
      · have hgt : dist x y < dist u v := by rw [hdist_xy]; linarith
        rw [hsupp u v hgt, zero_mul]
        exact hoff_nn u v
  have hoff_sum : ∑ u, ∑ v, glauberFlipCouplingOff π i x y u v =
      1 - ∑ u, ∑ v, glauberFlipCouplingDiag π i x y u v := by
    have hadd : ∑ u, ∑ v, glauberFlipCouplingDiag π i x y u v +
        ∑ u, ∑ v, glauberFlipCouplingOff π i x y u v = 1 := by
      rw [← htot]; simp only [glauberFlipCoupling, Matrix.add_apply, Finset.sum_add_distrib]
    linarith
  have hκ_le := glauberKappa_le_of_update π hne hxy
  rw [hoff_sum, hdiag_sum] at hdist_le
  linarith

/-- Non-negative sectional curvature of the Glauber dynamics under weak dependency. -/
theorem glauberMatrix_hasNonnegSectionalCurvature {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (hn : 0 < n) {π : (Fin n → S) → ℝ} (hπ : IsProbDist π) (hconn : IsSingleCoordConnected π)
    (hwd : HasGlauberWeakDep π) :
    @HasNonnegSectionalCurvature (GlauberSupport π) _
      (glauberMetricSpace hn hπ.nonneg hconn) (glauberMatrix π) := by
  let _ := glauberMetricSpace hn hπ.nonneg hconn
  refine hasNonnegSectionalCurvature_of_isGeneratingSet
    (isStochasticMatrix_glauberMatrix hn hπ) (isGeneratingSet_glauberGenSet hn hπ.nonneg hconn)
    fun x y hxy ↦ ?_
  obtain ⟨hne, i, hup⟩ := (mem_glauberGenSet_iff).mp hxy
  obtain ⟨Γ, hΓ, hsupp, -⟩ := exists_glauber_flip_coupling hn hπ hconn hwd hne hup
  exact ⟨Γ, hΓ, hsupp⟩

/-- Geometric contraction of the Glauber dynamics at rate `glauberKappa π` under weak
dependency. -/
theorem glauberMatrix_hasGeometricContraction {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (hn : 0 < n) {π : (Fin n → S) → ℝ} (hπ : IsProbDist π) (hconn : IsSingleCoordConnected π)
    (hwd : HasGlauberWeakDep π) :
    @HasGeometricContraction (GlauberSupport π) _
      (glauberMetricSpace hn hπ.nonneg hconn) (glauberMatrix π) (glauberKappa π) := by
  let _ := glauberMetricSpace hn hπ.nonneg hconn
  have hP := isStochasticMatrix_glauberMatrix hn hπ
  refine hasGeometricContraction_of_isGeneratingSet hP
    (isGeneratingSet_glauberGenSet hn hπ.nonneg hconn) fun x y hxy ↦ ?_
  obtain ⟨hne, i, hup⟩ := (mem_glauberGenSet_iff).mp hxy
  obtain ⟨Γ, hΓ, -, hcost⟩ := exists_glauber_flip_coupling hn hπ hconn hwd hne hup
  exact (wassersteinDist_le_of_isCouplingMatrix (isProbDist_row hP x)
    (isProbDist_row hP y) hΓ).trans hcost

/-- Entropic contraction of the Glauber dynamics under weak dependency: `glauberMatrix π`
satisfies entropic contraction with nonnegative rate `glauberKappa π`. -/
theorem glauberMatrix_hasEntropicContraction {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (hn : 0 < n) {π : (Fin n → S) → ℝ} (hπ : IsProbDist π) (hconn : IsSingleCoordConnected π)
    (hwd : HasGlauberWeakDep π) :
    HasEntropicContraction (glauberMatrix π) (glauberSupportDist π) (glauberKappa π) ∧
      0 ≤ glauberKappa π := by
  let _ := glauberMetricSpace hn hπ.nonneg hconn
  have hSec : HasNonnegSectionalCurvature
      (adjointMatrix (glauberMatrix π) (glauberSupportDist π)) := by
    rw [adjointMatrix_glauberMatrix]
    exact glauberMatrix_hasNonnegSectionalCurvature hn hπ hconn hwd
  exact ⟨hasEntropicContraction_of_hasGeometricContraction
    (isStochasticMatrix_glauberMatrix hn hπ)
    (isStationaryMeasure_glauberMatrix hn hπ)
    (isProbDist_glauberSupportDist hπ)
    (glauberSupportDist_pos π)
    hSec
    (glauberMatrix_hasGeometricContraction hn hπ hconn hwd),
    glauberKappa_nonneg hπ.nonneg hwd⟩

/-- Concrete correlated $2$-site ferromagnetic Ising witness on `Fin 2 → Bool` ($\pi(x) = 3/10$
if $x_0 = x_1$, $2/10$ otherwise) satisfying `HasGlauberWeakDep`, `glauberKappa π = 2 / 5`, and
entropic contraction at rate `2 / 5`. -/
theorem glauber_ising_two_witness :
    let π : (Fin 2 → Bool) → ℝ := fun x ↦ if x 0 = x 1 then 3 / 10 else 2 / 10
    IsProbDist π ∧ IsSingleCoordConnected π ∧ HasGlauberWeakDep π ∧
      glauberKappa π = 2 / 5 ∧
      HasEntropicContraction (glauberMatrix π) (glauberSupportDist π) (2 / 5) := by
  intro π
  have hπ_pos (x : Fin 2 → Bool) : 0 < π x := by
    dsimp only [π]; split_ifs <;> norm_num
  have hπ_prob : IsProbDist π := by
    refine ⟨fun x ↦ (hπ_pos x).le, ?_⟩
    let e : (Bool × Bool) ≃ (Fin 2 → Bool) :=
      { toFun := fun p ↦ Fin.cons p.1 (Fin.cons p.2 Fin.elim0)
        invFun := fun f ↦ (f 0, f 1)
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun f ↦ by ext i; fin_cases i <;> rfl }
    have hsum : ∑ x : Fin 2 → Bool, π x =
        ∑ a : Bool, ∑ b : Bool, π (Fin.cons a (Fin.cons b Fin.elim0)) := by
      rw [← Fintype.sum_equiv e (fun p ↦ π (e p)) π (fun _ ↦ rfl), Fintype.sum_prod_type]
      rfl
    rw [hsum]; norm_num [π]
  have hconn : IsSingleCoordConnected π := isSingleCoordConnected_of_pos hπ_pos
  have hcond_eval (j : Fin 2) (σ : Bool) (x : Fin 2 → Bool) :
      glauberCond π j σ x = if σ = x (1 - j) then 3 / 5 else 2 / 5 := by
    rw [glauberCond_def]
    fin_cases j
    · simp only [Fin.zero_eta, sub_zero]
      have h1 : Function.update x 0 σ 0 = σ := Function.update_self 0 σ x
      have h2 : Function.update x 0 σ 1 = x 1 := Function.update_of_ne (by decide) σ x
      have hsum : ∑ σ' : Bool, π (Function.update x 0 σ') = 1 / 2 := by
        rw [Fintype.sum_bool]
        dsimp only [π]
        simp only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
        cases x 1 <;> norm_num
      rw [hsum]
      dsimp only [π]
      rw [h1, h2]
      cases σ <;> cases x 1 <;> norm_num
    · simp only [Fin.mk_one, sub_self]
      have h1 : Function.update x 1 σ 1 = σ := Function.update_self 1 σ x
      have h2 : Function.update x 1 σ 0 = x 0 := Function.update_of_ne (by decide) σ x
      have hsum : ∑ σ' : Bool, π (Function.update x 1 σ') = 1 / 2 := by
        rw [Fintype.sum_bool]
        dsimp only [π]
        simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
        cases x 0 <;> norm_num
      rw [hsum]
      dsimp only [π]
      rw [h1, h2]
      cases σ <;> cases x 0 <;> norm_num
  have hflip_other (i : Fin 2) : Finset.univ.erase i = {1 - i} := by fin_cases i <;> decide
  have herase (b : Bool) : Finset.univ.erase b = {!b} := by cases b <;> decide
  have hwd : HasGlauberWeakDep π := by
    rw [hasGlauberWeakDep_iff]
    intro i x y hne hxy
    have hxi_ne : x.1 i ≠ y.1 i := apply_ne_of_update_eq (fun h ↦ hne (Subtype.ext h)) hxy
    have h1i : 1 - (1 - i : Fin 2) = i := by fin_cases i <;> decide
    rw [hflip_other i, Finset.sum_singleton, herase, Finset.sum_singleton,
      hcond_eval, hcond_eval, hcond_eval, h1i]
    cases hx0 : x.1 i <;> cases hy0 : y.1 i <;> cases x.1 (1 - i)
    all_goals simp only [hx0, hy0, Bool.not_false, Bool.not_true, ne_eq,
      Bool.false_eq_true, Bool.true_eq_false, not_false_eq_true, not_true_eq_false] at hxi_ne ⊢
    all_goals norm_num
  have hκ_eq : glauberKappa π = 2 / 5 := by
    have hge : 2 / 5 ≤ glauberKappa π := by
      refine le_glauberKappa_of_forall (by norm_num) fun i x y hne hxy ↦ ?_
      have hxi_ne : x.1 i ≠ y.1 i := apply_ne_of_update_eq (fun h ↦ hne (Subtype.ext h)) hxy
      have h1i : 1 - (1 - i : Fin 2) = i := by fin_cases i <;> decide
      rw [hflip_other i, Finset.sum_singleton, herase, Finset.sum_singleton,
        hcond_eval, hcond_eval, h1i]
      cases hx0 : x.1 i <;> cases hy0 : y.1 i <;> cases x.1 (1 - i)
      all_goals simp only [hx0, hy0, Bool.not_false, Bool.not_true, ne_eq,
        Bool.false_eq_true, Bool.true_eq_false, not_false_eq_true, not_true_eq_false] at hxi_ne ⊢
      all_goals norm_num
    let x₀ : GlauberSupport π := ⟨fun _ ↦ false, hπ_pos (fun _ ↦ false)⟩
    let y₀ : GlauberSupport π :=
      ⟨Function.update (fun _ ↦ false) 0 true, hπ_pos (Function.update (fun _ ↦ false) 0 true)⟩
    have hne0 : x₀ ≠ y₀ := fun h ↦ by
      have := congrFun (congrArg Subtype.val h) 0; simp [x₀, y₀] at this
    have hup0 : y₀.1 = Function.update x₀.1 0 (y₀.1 0) := by
      ext k; fin_cases k <;> simp [x₀, y₀]
    have hle := glauberKappa_le_of_update π hne0 hup0
    rw [hflip_other 0, Finset.sum_singleton] at hle
    simp only [sub_zero, x₀, y₀] at hle
    rw [herase, Finset.sum_singleton, hcond_eval, hcond_eval] at hle
    simp only [show (1 - (1 : Fin 2)) = 0 by decide, Function.update_self, Bool.not_false] at hle
    norm_num at hle
    exact le_antisymm hle hge
  have hEC := (glauberMatrix_hasEntropicContraction (by omega : 0 < 2) hπ_prob hconn hwd).1
  rw [hκ_eq] at hEC
  exact ⟨hπ_prob, hconn, hwd, hκ_eq, hEC⟩

end GlauberContraction

end Papers.arxiv_2401_17148
