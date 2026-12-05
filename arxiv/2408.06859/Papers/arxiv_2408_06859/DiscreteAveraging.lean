module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nina Gantert, Timo Vilkas, "The averaging
   process on infinite graphs", arXiv:2408.06859v1, https://arxiv.org/abs/2408.06859. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Finset.Lattice.Fold

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Discrete Averaging Process and Sharing-a-Drink (SAD) Profiles

This module formalizes the deterministic single-edge averaging dynamics and the Sharing-a-Drink
(SAD) process on finite and infinite graphs, together with algebraic invariants, SAD duality,
weight simplification to half-updates, the Gollin–Hendon–Huynh–Pauli–Weltge SAD upper bound, and
connected-graph edge-discrepancy pigeonhole lemmas.

## Main declarations

- `edgeUpdate`: symmetric single-edge averaging update along an unordered pair `e : Sym2 V` with
  parameter `μ : ℝ`.
- `applyUpdates`: sequential application of a list of weighted edge updates.
- `diracProfile`, `sadProfile`: unit point-mass profile at a root vertex and the resulting SAD
  profile after a finite update sequence.
- `edgeUpdate_add`, `edgeUpdate_smul`, `applyUpdates_add`, `applyUpdates_smul`: linearity of
  averaging updates.
- `energy_sub_edgeUpdate`, `sum_sq_sub_edgeUpdate`: quadratic energy dissipation along an edge.
- `applyUpdates_eq_sum_sadProfile_reverse`, `applyUpdates_eq_sum_sadProfile`,
  `sadProfile_reverse_eq`: SAD duality expressing any vertex value as a convex combination of
  initial values weighted by the time-reversed SAD profile.
- `exists_half_sublist_sadProfile_le`: reduction of weights in `[0, 1/2]` to `1/2`-updates
  without decreasing the SAD level at a target vertex.
- `gollinPotential`, `sum_sadProfile_le_one_sub_gollinPotential`,
  `sadProfile_le_inv_dist_add_one`: Gollin et al. upper bound `1 / (d(r, v) + 1)` on SAD levels.
- `exists_adj_sq_diff_ge_of_finite`, `exists_adj_sq_diff_ge_of_infinite`: existence of an edge
  with quadratic discrepancy bounded below on connected finite and infinite graphs.

## Source correspondence

- `edgeUpdate`, `applyUpdates`: Definition 1 (`\label{basicdef}`, `\eqref{average}`) in
  `main.tex` (`arXiv:2408.06859`).
- `sadProfile`: Sharing-a-drink update (`\eqref{update}`) in Section 2.
- `applyUpdates_eq_sum_sadProfile_reverse`, `applyUpdates_eq_sum_sadProfile`: Lemma 2.2
  (`\label{dual}`, `\eqref{convcomb}`) and Corollary 2.3.
- `exists_half_sublist_sadProfile_le`: Lemma 2.4.
- `gollinPotential`, `sum_sadProfile_le_one_sub_gollinPotential`,
  `sadProfile_le_inv_dist_add_one`: Theorem 2.1 (`\label{globalbound}`, `\eqref{genineq}`).
- `exists_adj_sq_diff_ge_of_finite`, `exists_adj_sq_diff_ge_of_infinite`: discrete gap arguments
  in Lemma 2.6 and Lemma 3.2.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_06859

section Definitions

/-- Single-edge averaging update of a real-valued vertex profile `η` along an unordered vertex
pair `e : Sym2 V` with averaging weight `μ : ℝ`. Distinct endpoints `u ≠ w` are updated to
`(1 - μ) * η u + μ * η w` and `μ * η u + (1 - μ) * η w`, while all other vertices (and all
vertices when `e` is diagonal) remain unchanged. -/
@[expose] noncomputable def edgeUpdate {V : Type*} (e : Sym2 V) (μ : ℝ) (η : V → ℝ) : V → ℝ := by
  classical
  exact Sym2.lift ⟨fun u w v ↦
    if u = w then η v
    else if v = u then (1 - μ) * η u + μ * η w
    else if v = w then μ * η u + (1 - μ) * η w
    else η v, by
      intro u w
      ext v
      by_cases huw : u = w
      · subst huw; rfl
      · have hwu : w ≠ u := Ne.symm huw
        simp only [huw, hwu, ↓reduceIte]
        by_cases hvu : v = u
        · rw [hvu]; simp only [↓reduceIte, huw]; ring
        · by_cases hvw : v = w
          · rw [hvw]; simp only [↓reduceIte, hwu]; ring
          · simp [hvu, hvw]⟩ e

/-- Definitional unfolding of `edgeUpdate` as a symmetric lift on `Sym2 V`. -/
theorem edgeUpdate_def {V : Type*} (e : Sym2 V) (μ : ℝ) (η : V → ℝ) :
    edgeUpdate e μ η =
      let _ := Classical.decEq V
      Sym2.lift ⟨fun u w v ↦
        if u = w then η v
        else if v = u then (1 - μ) * η u + μ * η w
        else if v = w then μ * η u + (1 - μ) * η w
        else η v, by
          intro u w
          ext v
          by_cases huw : u = w
          · subst huw; rfl
          · have hwu : w ≠ u := Ne.symm huw
            simp only [huw, hwu, ↓reduceIte]
            by_cases hvu : v = u
            · rw [hvu]; simp only [↓reduceIte, huw]; ring
            · by_cases hvw : v = w
              · rw [hvw]; simp only [↓reduceIte, hwu]; ring
              · simp [hvu, hvw]⟩ e := by
  classical
  unfold edgeUpdate
  congr

@[simp]
theorem edgeUpdate_sym2_left {V : Type*} {u w : V} (huw : u ≠ w) (μ : ℝ) (η : V → ℝ) :
    edgeUpdate s(u, w) μ η u = (1 - μ) * η u + μ * η w := by
  classical
  simp [edgeUpdate, huw]

@[simp]
theorem edgeUpdate_sym2_right {V : Type*} {u w : V} (huw : u ≠ w) (μ : ℝ) (η : V → ℝ) :
    edgeUpdate s(u, w) μ η w = μ * η u + (1 - μ) * η w := by
  classical
  have hwu : w ≠ u := Ne.symm huw
  simp [edgeUpdate, huw, hwu]

@[simp]
theorem edgeUpdate_of_notMem {V : Type*} {e : Sym2 V} {v : V} (hv : v ∉ e) (μ : ℝ) (η : V → ℝ) :
    edgeUpdate e μ η v = η v := by
  classical
  induction e using Sym2.ind with
  | _ u w =>
    rw [Sym2.mem_iff, not_or] at hv
    simp [edgeUpdate, hv.1, hv.2]

@[simp]
theorem edgeUpdate_diag {V : Type*} (u : V) (μ : ℝ) (η : V → ℝ) :
    edgeUpdate s(u, u) μ η = η := by
  classical
  ext v
  simp [edgeUpdate]

@[simp]
theorem edgeUpdate_zero {V : Type*} (e : Sym2 V) (η : V → ℝ) :
    edgeUpdate e 0 η = η := by
  classical
  induction e using Sym2.ind with
  | _ u w =>
    ext v
    by_cases huw : u = w
    · subst huw; simp
    · by_cases hvu : v = u
      · rw [hvu]; simp [edgeUpdate_sym2_left huw]
      · by_cases hvw : v = w
        · rw [hvw]; simp [edgeUpdate_sym2_right huw]
        · have hv : v ∉ s(u, w) := by rw [Sym2.mem_iff]; push Not; exact ⟨hvu, hvw⟩
          simp [hv]

/-- Sequential application of a chronological list of weighted edge updates `φ` to an initial
profile `η`. -/
@[expose] noncomputable def applyUpdates {V : Type*} (φ : List (Sym2 V × ℝ)) (η : V → ℝ) : V → ℝ :=
  φ.foldl (fun acc p ↦ edgeUpdate p.1 p.2 acc) η

/-- Definitional equation for `applyUpdates`. -/
theorem applyUpdates_def {V : Type*} (φ : List (Sym2 V × ℝ)) (η : V → ℝ) :
    applyUpdates φ η = φ.foldl (fun acc p ↦ edgeUpdate p.1 p.2 acc) η := rfl

@[simp]
theorem applyUpdates_nil {V : Type*} (η : V → ℝ) :
    applyUpdates [] η = η := rfl

@[simp]
theorem applyUpdates_cons {V : Type*} (p : Sym2 V × ℝ) (φ : List (Sym2 V × ℝ)) (η : V → ℝ) :
    applyUpdates (p :: φ) η = applyUpdates φ (edgeUpdate p.1 p.2 η) := rfl

@[simp]
theorem applyUpdates_append {V : Type*} (φ₁ φ₂ : List (Sym2 V × ℝ)) (η : V → ℝ) :
    applyUpdates (φ₁ ++ φ₂) η = applyUpdates φ₂ (applyUpdates φ₁ η) := by
  simp [applyUpdates, List.foldl_append]

/-- Unit Dirac profile supported at vertex `r : V`. -/
@[expose] noncomputable def diracProfile {V : Type*} (r : V) : V → ℝ := by
  classical
  exact Pi.single r 1

/-- Definitional equation for `diracProfile`. -/
theorem diracProfile_def {V : Type*} (r : V) :
    diracProfile r =
      let _ := Classical.decEq V
      Pi.single r 1 := by
  classical
  unfold diracProfile
  congr

@[simp]
theorem diracProfile_self {V : Type*} (r : V) :
    diracProfile r r = 1 := by
  classical
  simp [diracProfile]

@[simp]
theorem diracProfile_of_ne {V : Type*} {r v : V} (h : v ≠ r) :
    diracProfile r v = 0 := by
  classical
  simp [diracProfile, h]

/-- Sharing-a-drink (SAD) profile started from unit mass at `r : V` after update list `φ`. -/
@[expose] noncomputable def sadProfile {V : Type*} (r : V) (φ : List (Sym2 V × ℝ)) : V → ℝ :=
  applyUpdates φ (diracProfile r)

/-- Definitional equation for `sadProfile`. -/
theorem sadProfile_def {V : Type*} (r : V) (φ : List (Sym2 V × ℝ)) :
    sadProfile r φ = applyUpdates φ (diracProfile r) := rfl

@[simp]
theorem sadProfile_nil {V : Type*} (r : V) :
    sadProfile r [] = diracProfile r := rfl

@[simp]
theorem sadProfile_cons {V : Type*} (r : V) (p : Sym2 V × ℝ) (φ : List (Sym2 V × ℝ)) :
    sadProfile r (p :: φ) = applyUpdates φ (edgeUpdate p.1 p.2 (diracProfile r)) := rfl

theorem sadProfile_append {V : Type*} (r : V) (φ₁ φ₂ : List (Sym2 V × ℝ)) :
    sadProfile r (φ₁ ++ φ₂) = applyUpdates φ₂ (sadProfile r φ₁) :=
  applyUpdates_append φ₁ φ₂ (diracProfile r)

end Definitions

section Invariants

/-- Additivity of `edgeUpdate e μ` in the vertex profile. -/
theorem edgeUpdate_add {V : Type*} (e : Sym2 V) (μ : ℝ) (η₁ η₂ : V → ℝ) :
    edgeUpdate e μ (η₁ + η₂) = edgeUpdate e μ η₁ + edgeUpdate e μ η₂ := by
  induction e using Sym2.ind with
  | _ u w =>
    ext v
    by_cases huw : u = w
    · subst huw; simp
    · by_cases hvu : v = u
      · rw [hvu]; simp only [Pi.add_apply, edgeUpdate_sym2_left huw]; ring
      · by_cases hvw : v = w
        · rw [hvw]; simp only [Pi.add_apply, edgeUpdate_sym2_right huw]; ring
        · have hv : v ∉ s(u, w) := by rw [Sym2.mem_iff]; push Not; exact ⟨hvu, hvw⟩
          simp [hv]

/-- Homogeneity of `edgeUpdate e μ` with respect to scalar multiplication. -/
theorem edgeUpdate_smul {V : Type*} (e : Sym2 V) (μ c : ℝ) (η : V → ℝ) :
    edgeUpdate e μ (c • η) = c • edgeUpdate e μ η := by
  induction e using Sym2.ind with
  | _ u w =>
    ext v
    by_cases huw : u = w
    · subst huw; simp
    · by_cases hvu : v = u
      · rw [hvu]; simp only [Pi.smul_apply, smul_eq_mul, edgeUpdate_sym2_left huw]; ring
      · by_cases hvw : v = w
        · rw [hvw]; simp only [Pi.smul_apply, smul_eq_mul, edgeUpdate_sym2_right huw]; ring
        · have hv : v ∉ s(u, w) := by rw [Sym2.mem_iff]; push Not; exact ⟨hvu, hvw⟩
          simp [hv]

/-- Additivity of `applyUpdates φ` in the initial profile. -/
theorem applyUpdates_add {V : Type*} (φ : List (Sym2 V × ℝ)) (η₁ η₂ : V → ℝ) :
    applyUpdates φ (η₁ + η₂) = applyUpdates φ η₁ + applyUpdates φ η₂ := by
  induction φ generalizing η₁ η₂ with
  | nil => rfl
  | cons p φ ih => simp [edgeUpdate_add, ih]

/-- Homogeneity of `applyUpdates φ` with respect to scalar multiplication. -/
theorem applyUpdates_smul {V : Type*} (φ : List (Sym2 V × ℝ)) (c : ℝ) (η : V → ℝ) :
    applyUpdates φ (c • η) = c • applyUpdates φ η := by
  induction φ generalizing η with
  | nil => rfl
  | cons p φ ih => simp [edgeUpdate_smul, ih]

/-- Pointwise monotonicity of `edgeUpdate e μ` for `μ ∈ [0, 1]`. -/
theorem edgeUpdate_mono {V : Type*} {e : Sym2 V} {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    {η₁ η₂ : V → ℝ} (h : η₁ ≤ η₂) :
    edgeUpdate e μ η₁ ≤ edgeUpdate e μ η₂ := by
  induction e using Sym2.ind with
  | _ u w =>
    intro v
    by_cases huw : u = w
    · subst huw; simp [h v]
    · by_cases hvu : v = u
      · rw [hvu]
        simp only [edgeUpdate_sym2_left huw]
        nlinarith [h u, h w]
      · by_cases hvw : v = w
        · rw [hvw]
          simp only [edgeUpdate_sym2_right huw]
          nlinarith [h u, h w]
        · have hv : v ∉ s(u, w) := by rw [Sym2.mem_iff]; push Not; exact ⟨hvu, hvw⟩
          simp [hv, h v]

/-- Preservation of nonnegativity under `edgeUpdate e μ` for `μ ∈ [0, 1]`. -/
theorem edgeUpdate_nonneg {V : Type*} {e : Sym2 V} {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    {η : V → ℝ} (hη : 0 ≤ η) :
    0 ≤ edgeUpdate e μ η := by
  have h0 : edgeUpdate e μ 0 = 0 := by
    have := edgeUpdate_smul e μ 0 η
    simpa using this
  rw [← h0]
  exact edgeUpdate_mono hμ0 hμ1 hη

/-- Preservation of nonnegativity under `applyUpdates φ` when all weights lie in `[0, 1]`. -/
theorem applyUpdates_nonneg {V : Type*} {φ : List (Sym2 V × ℝ)}
    (hφ : ∀ p ∈ φ, p.2 ∈ Set.Icc (0 : ℝ) 1) {η : V → ℝ} (hη : 0 ≤ η) :
    0 ≤ applyUpdates φ η := by
  induction φ generalizing η with
  | nil => exact hη
  | cons p φ ih =>
    have hp := hφ p List.mem_cons_self
    exact ih (fun q hq ↦ hφ q (List.mem_cons_of_mem p hq)) (edgeUpdate_nonneg hp.1 hp.2 hη)

/-- Every SAD profile with weights in `[0, 1]` is pointwise nonnegative. -/
theorem sadProfile_nonneg {V : Type*} (r : V) {φ : List (Sym2 V × ℝ)}
    (hφ : ∀ p ∈ φ, p.2 ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ sadProfile r φ := by
  apply applyUpdates_nonneg hφ
  intro v
  by_cases hvr : v = r
  · subst hvr; simp
  · simp [hvr]

/-- `edgeUpdate` preserves any global upper bound when `μ ∈ [0, 1]`. -/
theorem edgeUpdate_le_of_le {V : Type*} (e : Sym2 V) {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    {η : V → ℝ} {M : ℝ} (hM : ∀ v, η v ≤ M) (v : V) :
    edgeUpdate e μ η v ≤ M := by
  induction e using Sym2.ind with
  | _ u w =>
    by_cases huw : u = w
    · subst huw; simpa using hM v
    · by_cases hvu : v = u
      · rw [hvu]; simp only [edgeUpdate_sym2_left huw]; nlinarith [hM u, hM w]
      · by_cases hvw : v = w
        · rw [hvw]; simp only [edgeUpdate_sym2_right huw]; nlinarith [hM u, hM w]
        · have hv : v ∉ s(u, w) := by rw [Sym2.mem_iff]; push Not; exact ⟨hvu, hvw⟩
          simpa [hv] using hM v

/-- Every SAD profile with weights in `[0, 1]` is bounded above by `1`. -/
theorem sadProfile_le_one {V : Type*} (r : V) {φ : List (Sym2 V × ℝ)}
    (hφ : ∀ p ∈ φ, p.2 ∈ Set.Icc (0 : ℝ) 1) (v : V) :
    sadProfile r φ v ≤ 1 := by
  have hgen : ∀ (ψ : List (Sym2 V × ℝ)) (η : V → ℝ),
      (∀ p ∈ ψ, p.2 ∈ Set.Icc (0 : ℝ) 1) →
      (∀ w, η w ≤ 1) →
      ∀ w, applyUpdates ψ η w ≤ 1 := by
    intro ψ
    induction ψ with
    | nil => intro η _ hη w; exact hη w
    | cons p ψ ih =>
      intro η hp hη w
      have hp1 := hp p List.mem_cons_self
      exact ih (edgeUpdate p.1 p.2 η) (fun q hq ↦ hp q (List.mem_cons_of_mem p hq))
        (edgeUpdate_le_of_le p.1 hp1.1 hp1.2 hη) w
  refine hgen φ (diracProfile r) hφ (fun w ↦ ?_) v
  by_cases hwr : w = r
  · subst hwr; simp
  · simp [hwr]

/-- `edgeUpdate` preserves any global lower bound when `μ ∈ [0, 1]`. -/
theorem le_edgeUpdate_of_le {V : Type*} (e : Sym2 V) {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    {η : V → ℝ} {m : ℝ} (hm : ∀ v, m ≤ η v) (v : V) :
    m ≤ edgeUpdate e μ η v := by
  induction e using Sym2.ind with
  | _ u w =>
    by_cases huw : u = w
    · subst huw; simpa using hm v
    · by_cases hvu : v = u
      · rw [hvu]; simp only [edgeUpdate_sym2_left huw]; nlinarith [hm u, hm w]
      · by_cases hvw : v = w
        · rw [hvw]; simp only [edgeUpdate_sym2_right huw]; nlinarith [hm u, hm w]
        · have hv : v ∉ s(u, w) := by rw [Sym2.mem_iff]; push Not; exact ⟨hvu, hvw⟩
          simpa [hv] using hm v

private theorem exists_finset_containing_updates {V : Type*} (φ : List (Sym2 V × ℝ)) :
    ∃ S : Finset V, ∀ p ∈ φ, ∀ v ∈ p.1, v ∈ S := by
  classical
  induction φ with
  | nil => exact ⟨∅, by simp⟩
  | cons p φ ih =>
    obtain ⟨S', hS'⟩ := ih
    rcases p with ⟨e, μ⟩
    induction e using Sym2.ind with
    | _ u w =>
      refine ⟨insert u (insert w S'), fun q hq v hv ↦ ?_⟩
      rcases List.mem_cons.mp hq with rfl | hq'
      · rw [Sym2.mem_iff] at hv
        rcases hv with rfl | rfl
        · exact Finset.mem_insert_self v _
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_self v _)
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hS' q hq' v hv))

/-- Finite support preservation: if `η` vanishes outside a finite set `S` closed under the edges
of `φ`, then `applyUpdates φ η` also vanishes outside `S`. -/
theorem applyUpdates_eq_zero_of_notMem {V : Type*} {S : Finset V} {φ : List (Sym2 V × ℝ)}
    (hφ : ∀ p ∈ φ, ∀ v ∈ p.1, v ∈ S) {η : V → ℝ} (hη : ∀ v ∉ S, η v = 0)
    {v : V} (hv : v ∉ S) :
    applyUpdates φ η v = 0 := by
  induction φ generalizing η with
  | nil => exact hη v hv
  | cons p φ ih =>
    refine ih (fun q hq ↦ hφ q (List.mem_cons_of_mem p hq)) (fun w hw ↦ ?_)
    dsimp only
    have hwe : w ∉ p.1 := fun hmem ↦ hw (hφ p List.mem_cons_self w hmem)
    rw [edgeUpdate_of_notMem hwe]
    exact hη w hw

/-- Every SAD profile `sadProfile r φ` has finite support. -/
theorem exists_finset_support_sadProfile {V : Type*} (r : V) (φ : List (Sym2 V × ℝ)) :
    ∃ S : Finset V, r ∈ S ∧ (∀ p ∈ φ, ∀ v ∈ p.1, v ∈ S) ∧ (∀ v ∉ S, sadProfile r φ v = 0) := by
  classical
  obtain ⟨S₀, hS₀⟩ := exists_finset_containing_updates φ
  let S : Finset V := insert r S₀
  refine ⟨S, Finset.mem_insert_self r S₀, ?_, ?_⟩
  · intro p hp v hv
    exact Finset.mem_insert_of_mem (hS₀ p hp v hv)
  · intro v hv
    apply applyUpdates_eq_zero_of_notMem (S := S)
    · intro p hp w hw
      exact Finset.mem_insert_of_mem (hS₀ p hp w hw)
    · intro w hw
      have hwr : w ≠ r := fun h ↦ hw (h ▸ Finset.mem_insert_self r S₀)
      exact diracProfile_of_ne hwr
    · exact hv

/-- Conservation of total vertex mass under a single-edge update on any finite set `S`
containing the endpoints of `e`. -/
theorem sum_edgeUpdate_eq {V : Type*} {S : Finset V} {e : Sym2 V}
    (he : ∀ v ∈ e, v ∈ S) (μ : ℝ) (η : V → ℝ) :
    ∑ v ∈ S, edgeUpdate e μ η v = ∑ v ∈ S, η v := by
  classical
  induction e using Sym2.ind with
  | _ u w =>
    by_cases huw : u = w
    · subst huw; simp
    · have hu : u ∈ S := he u (Sym2.mem_mk_left u w)
      have hw : w ∈ S := he w (Sym2.mem_mk_right u w)
      have hw' : w ∈ S.erase u := Finset.mem_erase.mpr ⟨Ne.symm huw, hw⟩
      rw [← Finset.add_sum_erase S _ hu, ← Finset.add_sum_erase (S.erase u) _ hw']
      conv_rhs => rw [← Finset.add_sum_erase S _ hu, ← Finset.add_sum_erase (S.erase u) _ hw']
      have hrest : ∑ v ∈ (S.erase u).erase w, edgeUpdate s(u, w) μ η v =
          ∑ v ∈ (S.erase u).erase w, η v := by
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        have hv1 : v ≠ w := (Finset.mem_erase.mp hv).1
        have hv2 : v ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
        have hve : v ∉ s(u, w) := by rw [Sym2.mem_iff]; push Not; exact ⟨hv2, hv1⟩
        exact edgeUpdate_of_notMem hve μ η
      rw [hrest, edgeUpdate_sym2_left huw, edgeUpdate_sym2_right huw]
      ring

/-- Conservation of total vertex mass across a sequence of updates `φ`. -/
theorem sum_applyUpdates_eq {V : Type*} {S : Finset V} {φ : List (Sym2 V × ℝ)}
    (hφ : ∀ p ∈ φ, ∀ v ∈ p.1, v ∈ S) (η : V → ℝ) :
    ∑ v ∈ S, applyUpdates φ η v = ∑ v ∈ S, η v := by
  induction φ generalizing η with
  | nil => rfl
  | cons p φ ih =>
    rw [applyUpdates_cons, ih (fun q hq ↦ hφ q (List.mem_cons_of_mem p hq)),
      sum_edgeUpdate_eq (hφ p List.mem_cons_self)]

/-- Total mass of any SAD profile equals `1` on any finite set containing `r` and all endpoints
of updates in `φ`. -/
theorem sum_sadProfile_eq_one {V : Type*} {S : Finset V} {r : V} (hr : r ∈ S)
    {φ : List (Sym2 V × ℝ)} (hφ : ∀ p ∈ φ, ∀ v ∈ p.1, v ∈ S) :
    ∑ v ∈ S, sadProfile r φ v = 1 := by
  classical
  rw [sadProfile_def, sum_applyUpdates_eq hφ, ← Finset.add_sum_erase S _ hr, diracProfile_self]
  have hzero : ∑ v ∈ S.erase r, diracProfile r v = 0 :=
    Finset.sum_eq_zero fun v hv ↦ diracProfile_of_ne (Finset.mem_erase.mp hv).1
  rw [hzero, add_zero]

/-- Two-vertex quadratic energy dissipation identity for a single edge update. -/
theorem energy_sub_edgeUpdate {V : Type*} {u w : V} (huw : u ≠ w) (μ : ℝ) (η : V → ℝ) :
    η u ^ 2 + η w ^ 2 - (edgeUpdate s(u, w) μ η u ^ 2 + edgeUpdate s(u, w) μ η w ^ 2) =
      2 * μ * (1 - μ) * (η u - η w) ^ 2 := by
  simp only [edgeUpdate_sym2_left huw, edgeUpdate_sym2_right huw]
  ring

/-- Total quadratic energy drop over a finite set `S` containing `{u, w}`. -/
theorem sum_sq_sub_edgeUpdate {V : Type*} {S : Finset V} {u w : V}
    (hu : u ∈ S) (hw : w ∈ S) (huw : u ≠ w) (μ : ℝ) (η : V → ℝ) :
    ∑ v ∈ S, η v ^ 2 - ∑ v ∈ S, edgeUpdate s(u, w) μ η v ^ 2 =
      2 * μ * (1 - μ) * (η u - η w) ^ 2 := by
  classical
  have hw' : w ∈ S.erase u := Finset.mem_erase.mpr ⟨Ne.symm huw, hw⟩
  rw [← Finset.add_sum_erase S _ hu, ← Finset.add_sum_erase (S.erase u) _ hw']
  conv_lhs =>
    arg 2
    rw [← Finset.add_sum_erase S _ hu, ← Finset.add_sum_erase (S.erase u) _ hw']
  have hrest : ∑ v ∈ (S.erase u).erase w, edgeUpdate s(u, w) μ η v ^ 2 =
      ∑ v ∈ (S.erase u).erase w, η v ^ 2 := by
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hv1 : v ≠ w := (Finset.mem_erase.mp hv).1
    have hv2 : v ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
    have hve : v ∉ s(u, w) := by rw [Sym2.mem_iff]; push Not; exact ⟨hv2, hv1⟩
    rw [edgeUpdate_of_notMem hve]
  rw [hrest]
  have hcancel :
      (η u ^ 2 + (η w ^ 2 + ∑ v ∈ (S.erase u).erase w, η v ^ 2)) -
        (edgeUpdate s(u, w) μ η u ^ 2 +
          (edgeUpdate s(u, w) μ η w ^ 2 + ∑ v ∈ (S.erase u).erase w, η v ^ 2)) =
      η u ^ 2 + η w ^ 2 - (edgeUpdate s(u, w) μ η u ^ 2 + edgeUpdate s(u, w) μ η w ^ 2) := by
    ring
  rw [hcancel]
  exact energy_sub_edgeUpdate huw μ η

end Invariants

section DualityAndSimplification

private theorem sum_mul_edgeUpdate_eq {V : Type*} {S : Finset V} {e : Sym2 V}
    (he : ∀ v ∈ e, v ∈ S) (μ : ℝ) (ξ η : V → ℝ) :
    ∑ v ∈ S, ξ v * edgeUpdate e μ η v = ∑ v ∈ S, edgeUpdate e μ ξ v * η v := by
  classical
  induction e using Sym2.ind with
  | _ u w =>
    by_cases huw : u = w
    · subst huw; simp
    · have hu : u ∈ S := he u (Sym2.mem_mk_left u w)
      have hw : w ∈ S := he w (Sym2.mem_mk_right u w)
      have hw' : w ∈ S.erase u := Finset.mem_erase.mpr ⟨Ne.symm huw, hw⟩
      rw [← Finset.add_sum_erase S _ hu, ← Finset.add_sum_erase (S.erase u) _ hw']
      conv_rhs => rw [← Finset.add_sum_erase S _ hu, ← Finset.add_sum_erase (S.erase u) _ hw']
      have hrest : ∑ v ∈ (S.erase u).erase w, ξ v * edgeUpdate s(u, w) μ η v =
          ∑ v ∈ (S.erase u).erase w, edgeUpdate s(u, w) μ ξ v * η v := by
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        have hv1 : v ≠ w := (Finset.mem_erase.mp hv).1
        have hv2 : v ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
        have hve : v ∉ s(u, w) := by rw [Sym2.mem_iff]; push Not; exact ⟨hv2, hv1⟩
        rw [edgeUpdate_of_notMem hve, edgeUpdate_of_notMem hve]
      rw [hrest, edgeUpdate_sym2_left huw, edgeUpdate_sym2_right huw,
        edgeUpdate_sym2_left huw, edgeUpdate_sym2_right huw]
      ring

private theorem sum_mul_applyUpdates_eq {V : Type*} {S : Finset V} {φ : List (Sym2 V × ℝ)}
    (hφ : ∀ p ∈ φ, ∀ v ∈ p.1, v ∈ S) (ξ η : V → ℝ) :
    ∑ v ∈ S, ξ v * applyUpdates φ η v = ∑ v ∈ S, applyUpdates φ.reverse ξ v * η v := by
  induction φ generalizing ξ η with
  | nil => rfl
  | cons p φ ih =>
    rw [applyUpdates_cons, ih (fun q hq ↦ hφ q (List.mem_cons_of_mem p hq)),
      sum_mul_edgeUpdate_eq (hφ p List.mem_cons_self), List.reverse_cons, applyUpdates_append]
    rfl

/-- SAD Duality (Lemma 2.2): for any update sequence `φ` supported inside a
finite set `S` containing `r`, the value `applyUpdates φ η₀ r` equals the weighted combination
of `η₀` with weights given by the time-reversed SAD profile started at `r`. -/
theorem applyUpdates_eq_sum_sadProfile_reverse {V : Type*} {S : Finset V} {r : V} (hr : r ∈ S)
    {φ : List (Sym2 V × ℝ)} (hφ : ∀ p ∈ φ, ∀ v ∈ p.1, v ∈ S) (η₀ : V → ℝ) :
    applyUpdates φ η₀ r = ∑ v ∈ S, sadProfile r φ.reverse v * η₀ v := by
  classical
  have hdual := sum_mul_applyUpdates_eq hφ (diracProfile r) η₀
  have hlhs : ∑ v ∈ S, diracProfile r v * applyUpdates φ η₀ v = applyUpdates φ η₀ r := by
    rw [← Finset.add_sum_erase S _ hr, diracProfile_self, one_mul]
    have hzero : ∑ v ∈ S.erase r, diracProfile r v * applyUpdates φ η₀ v = 0 :=
      Finset.sum_eq_zero fun v hv ↦ by
        rw [diracProfile_of_ne (Finset.mem_erase.mp hv).1, zero_mul]
    rw [hzero, add_zero]
  rw [← hlhs, hdual]
  rfl

/-- Symmetry of SAD transition weights under time-reversal of the update list:
`sadProfile r φ.reverse u = sadProfile u φ r`. -/
theorem sadProfile_reverse_eq {V : Type*} (r u : V) (φ : List (Sym2 V × ℝ)) :
    sadProfile r φ.reverse u = sadProfile u φ r := by
  classical
  obtain ⟨S₀, hS₀⟩ := exists_finset_containing_updates φ
  let S : Finset V := insert r (insert u S₀)
  have hr : r ∈ S := Finset.mem_insert_self r _
  have hu : u ∈ S := Finset.mem_insert_of_mem (Finset.mem_insert_self u S₀)
  have hφ : ∀ p ∈ φ, ∀ v ∈ p.1, v ∈ S := fun p hp v hv ↦
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hS₀ p hp v hv))
  conv_rhs => rw [sadProfile_def]
  rw [applyUpdates_eq_sum_sadProfile_reverse hr hφ, ← Finset.add_sum_erase S _ hu,
    diracProfile_self, mul_one]
  have hzero : ∑ v ∈ S.erase u, sadProfile r φ.reverse v * diracProfile u v = 0 :=
    Finset.sum_eq_zero fun v hv ↦ by
      rw [diracProfile_of_ne (Finset.mem_erase.mp hv).1, mul_zero]
  rw [hzero, add_zero]

/-- SAD Duality in forward-time form: `applyUpdates φ η₀ r = ∑ v ∈ S, sadProfile v φ r * η₀ v`. -/
theorem applyUpdates_eq_sum_sadProfile {V : Type*} {S : Finset V} {r : V} (hr : r ∈ S)
    {φ : List (Sym2 V × ℝ)} (hφ : ∀ p ∈ φ, ∀ v ∈ p.1, v ∈ S) (η₀ : V → ℝ) :
    applyUpdates φ η₀ r = ∑ v ∈ S, sadProfile v φ r * η₀ v := by
  rw [applyUpdates_eq_sum_sadProfile_reverse hr hφ]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [sadProfile_reverse_eq]

/-- Finite-graph SAD Duality with reversed update list (`\eqref{convcomb}`). -/
theorem applyUpdates_eq_fintype_sum_sadProfile_reverse {V : Type*} [Fintype V] (r : V)
    (φ : List (Sym2 V × ℝ)) (η₀ : V → ℝ) :
    applyUpdates φ η₀ r = ∑ v : V, sadProfile r φ.reverse v * η₀ v :=
  applyUpdates_eq_sum_sadProfile_reverse (Finset.mem_univ r) (fun _ _ v _ ↦ Finset.mem_univ v) η₀

/-- Finite-graph SAD Duality in forward-time form. -/
theorem applyUpdates_eq_fintype_sum_sadProfile {V : Type*} [Fintype V] (r : V)
    (φ : List (Sym2 V × ℝ)) (η₀ : V → ℝ) :
    applyUpdates φ η₀ r = ∑ v : V, sadProfile v φ r * η₀ v :=
  applyUpdates_eq_sum_sadProfile (Finset.mem_univ r) (fun _ _ v _ ↦ Finset.mem_univ v) η₀

private theorem applyUpdates_edgeUpdate_le_max {V : Type*} (e : Sym2 V) {μ : ℝ}
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1 / 2) (φ : List (Sym2 V × ℝ)) (η : V → ℝ) (s : V) :
    applyUpdates φ (edgeUpdate e μ η) s ≤
      max (applyUpdates φ η s) (applyUpdates φ (edgeUpdate e (1 / 2) η) s) := by
  classical
  induction e using Sym2.ind with
  | _ u w =>
    by_cases huw : u = w
    · subst huw; simp
    · obtain ⟨S₀, hS₀⟩ := exists_finset_containing_updates φ
      let S : Finset V := insert s (insert u (insert w S₀))
      have hs : s ∈ S := Finset.mem_insert_self s _
      have hu : u ∈ S := Finset.mem_insert_of_mem (Finset.mem_insert_self u _)
      have hw : w ∈ S := Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem (Finset.mem_insert_self w S₀))
      have hφ : ∀ p ∈ φ, ∀ v ∈ p.1, v ∈ S := fun p hp v hv ↦
        Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (hS₀ p hp v hv)))
      let ξ := sadProfile s φ.reverse
      have hexp : ∀ α : ℝ, applyUpdates φ (edgeUpdate s(u, w) α η) s =
          ∑ v ∈ S, ξ v * η v + α * ((ξ u - ξ w) * (η w - η u)) := by
        intro α
        rw [applyUpdates_eq_sum_sadProfile_reverse hs hφ]
        have hw' : w ∈ S.erase u := Finset.mem_erase.mpr ⟨Ne.symm huw, hw⟩
        rw [← Finset.add_sum_erase S _ hu, ← Finset.add_sum_erase (S.erase u) _ hw']
        conv_rhs =>
          arg 1
          rw [← Finset.add_sum_erase S _ hu, ← Finset.add_sum_erase (S.erase u) _ hw']
        have hrest : ∑ v ∈ (S.erase u).erase w, ξ v * edgeUpdate s(u, w) α η v =
            ∑ v ∈ (S.erase u).erase w, ξ v * η v := by
          refine Finset.sum_congr rfl fun v hv ↦ ?_
          have hv1 : v ≠ w := (Finset.mem_erase.mp hv).1
          have hv2 : v ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
          have hve : v ∉ s(u, w) := by rw [Sym2.mem_iff]; push Not; exact ⟨hv2, hv1⟩
          rw [edgeUpdate_of_notMem hve]
        rw [hrest, edgeUpdate_sym2_left huw, edgeUpdate_sym2_right huw]
        ring
      rw [hexp μ, applyUpdates_eq_sum_sadProfile_reverse hs hφ η, hexp (1 / 2)]
      by_cases hsign : (ξ u - ξ w) * (η w - η u) ≤ 0
      · apply le_max_of_le_left
        nlinarith
      · push Not at hsign
        apply le_max_of_le_right
        nlinarith

private theorem exists_half_sublist_applyUpdates_le {V : Type*} (s : V) (η : V → ℝ)
    {φ : List (Sym2 V × ℝ)} (hφ : ∀ p ∈ φ, p.2 ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    ∃ ψ : List (Sym2 V × ℝ),
      ψ.Sublist (φ.map (fun p ↦ (p.1, (1 / 2 : ℝ)))) ∧ applyUpdates φ η s ≤ applyUpdates ψ η s := by
  induction φ generalizing η with
  | nil =>
    exact ⟨[], List.Sublist.slnil, le_rfl⟩
  | cons p φ ih =>
    have hp := hφ p List.mem_cons_self
    obtain ⟨ψ', hsub', hle'⟩ := ih (edgeUpdate p.1 p.2 η)
      (fun q hq ↦ hφ q (List.mem_cons_of_mem p hq))
    have hstep := applyUpdates_edgeUpdate_le_max p.1 hp.1 hp.2 ψ' η s
    rcases le_max_iff.mp (hle'.trans hstep) with hdrop | hkeep
    · exact ⟨ψ', List.Sublist.cons _ hsub', hdrop⟩
    · exact ⟨(p.1, (1 / 2 : ℝ)) :: ψ', List.Sublist.cons_cons _ hsub', hkeep⟩

/-- SAD Weight Simplification (Lemma 2.4): for any root `r`, target `s`, and
update sequence `φ` with weights in `[0, 1/2]`, there exists a sublist `ψ` of the `1/2`-weighted
update sequence (`ψ.length ≤ φ.length`, all weights equal to `1/2`) whose SAD level at `s` is at
least `sadProfile r φ s`. -/
theorem exists_half_sublist_sadProfile_le {V : Type*} (r s : V) {φ : List (Sym2 V × ℝ)}
    (hφ : ∀ p ∈ φ, p.2 ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    ∃ ψ : List (Sym2 V × ℝ),
      ψ.Sublist (φ.map (fun p ↦ (p.1, (1 / 2 : ℝ)))) ∧
        ψ.length ≤ φ.length ∧
        (∀ p ∈ ψ, p.2 = 1 / 2) ∧
        sadProfile r φ s ≤ sadProfile r ψ s := by
  obtain ⟨ψ, hsub, hle⟩ := exists_half_sublist_applyUpdates_le s (diracProfile r) hφ
  refine ⟨ψ, hsub, ?_, ?_, hle⟩
  · simpa using hsub.length_le
  · intro p hp
    have hmem := hsub.mem hp
    rcases List.mem_map.mp hmem with ⟨q, _, rfl⟩
    rfl

end DualityAndSimplification

section GollinBound

/-- The Gollin–Hendon–Huynh–Pauli–Weltge potential `∏ v ∈ S, d(r, v) / (d(r, v) + 1)` on finite
vertex subsets `S : Finset V`. -/
@[expose] noncomputable def gollinPotential {V : Type*} (G : SimpleGraph V) (r : V)
    (S : Finset V) : ℝ :=
  ∏ v ∈ S, ((G.dist r v : ℝ) / ((G.dist r v : ℝ) + 1))

/-- Definitional equation for `gollinPotential`. -/
theorem gollinPotential_def {V : Type*} (G : SimpleGraph V) (r : V) (S : Finset V) :
    gollinPotential G r S = ∏ v ∈ S, ((G.dist r v : ℝ) / ((G.dist r v : ℝ) + 1)) := rfl

private theorem gollinFactor_nonneg {V : Type*} (G : SimpleGraph V) (r v : V) :
    0 ≤ (G.dist r v : ℝ) / ((G.dist r v : ℝ) + 1) := by
  positivity

private theorem gollinFactor_le_one {V : Type*} (G : SimpleGraph V) (r v : V) :
    (G.dist r v : ℝ) / ((G.dist r v : ℝ) + 1) ≤ 1 := by
  have hd : (0 : ℝ) ≤ (G.dist r v : ℝ) := Nat.cast_nonneg _
  rw [div_le_one (by linarith)]
  linarith

/-- Nonnegativity of `gollinPotential`. -/
theorem gollinPotential_nonneg {V : Type*} (G : SimpleGraph V) (r : V) (S : Finset V) :
    0 ≤ gollinPotential G r S :=
  Finset.prod_nonneg fun v _ ↦ gollinFactor_nonneg G r v

/-- Upper bound `gollinPotential G r S ≤ 1`. -/
theorem gollinPotential_le_one {V : Type*} (G : SimpleGraph V) (r : V) (S : Finset V) :
    gollinPotential G r S ≤ 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [gollinPotential]
  | @insert a S ha ih =>
    rw [gollinPotential, Finset.prod_insert ha, ← gollinPotential_def]
    calc
      ((G.dist r a : ℝ) / ((G.dist r a : ℝ) + 1)) * gollinPotential G r S
        ≤ 1 * 1 := mul_le_mul (gollinFactor_le_one G r a) ih (gollinPotential_nonneg G r S)
            zero_le_one
      _ = 1 := one_mul 1

/-- Vanishing of `gollinPotential G r S` whenever `r ∈ S`. -/
theorem gollinPotential_eq_zero_of_mem {V : Type*} (G : SimpleGraph V) {r : V} {S : Finset V}
    (hr : r ∈ S) :
    gollinPotential G r S = 0 := by
  refine Finset.prod_eq_zero hr ?_
  simp

private theorem gollinFactor_adj_ineq {V : Type*} {G : SimpleGraph V} {u w : V}
    (hadj : G.Adj u w) (r : V) :
    2 * ((G.dist r u : ℝ) / ((G.dist r u : ℝ) + 1)) ≤
      ((G.dist r u : ℝ) / ((G.dist r u : ℝ) + 1)) *
        ((G.dist r w : ℝ) / ((G.dist r w : ℝ) + 1)) + 1 := by
  have hdist : G.dist r u ≤ G.dist r w + 1 := by
    rcases hadj.symm.diff_dist_adj (u := r) with h | h | h <;> omega
  have hdistR : (G.dist r u : ℝ) ≤ (G.dist r w : ℝ) + 1 := by exact_mod_cast hdist
  have ha : (0 : ℝ) ≤ (G.dist r u : ℝ) := Nat.cast_nonneg _
  have hb : (0 : ℝ) ≤ (G.dist r w : ℝ) := Nat.cast_nonneg _
  have ha1 : (0 : ℝ) < (G.dist r u : ℝ) + 1 := by linarith
  have hb1 : (0 : ℝ) < (G.dist r w : ℝ) + 1 := by linarith
  rw [div_mul_div_comm]
  have hpos : 0 < ((G.dist r u : ℝ) + 1) * ((G.dist r w : ℝ) + 1) := mul_pos ha1 hb1
  rw [← sub_nonneg]
  have hident :
      ((G.dist r u : ℝ) * (G.dist r w : ℝ)) /
          (((G.dist r u : ℝ) + 1) * ((G.dist r w : ℝ) + 1)) + 1 -
        2 * ((G.dist r u : ℝ) / ((G.dist r u : ℝ) + 1)) =
      ((G.dist r w : ℝ) + 1 - (G.dist r u : ℝ)) /
        (((G.dist r u : ℝ) + 1) * ((G.dist r w : ℝ) + 1)) := by
    field_simp
    ring
  rw [hident]
  exact div_nonneg (by linarith) hpos.le

private theorem sum_halfEdgeUpdate_gollin_step {V : Type*} {G : SimpleGraph V} {r : V}
    {ξ : V → ℝ} (hξ : ∀ S : Finset V, ∑ v ∈ S, ξ v ≤ 1 - gollinPotential G r S)
    {e : Sym2 V} (he : e ∈ G.edgeSet) (S : Finset V) :
    ∑ v ∈ S, edgeUpdate e (1 / 2) ξ v ≤ 1 - gollinPotential G r S := by
  classical
  induction e using Sym2.ind with
  | _ u w =>
    have hadj : G.Adj u w := he
    have huw : u ≠ w := hadj.ne
    have hstep : ∀ {a b : V}, G.Adj a b → a ≠ b → a ∈ S → b ∉ S →
        ∑ v ∈ S, edgeUpdate s(a, b) (1 / 2) ξ v ≤ 1 - gollinPotential G r S := by
      intro a b hab habne ha hb
      let S₀ := S.erase a
      have haS₀ : a ∉ S₀ := Finset.notMem_erase a S
      have hbS₀ : b ∉ S₀ := fun h ↦ hb (Finset.mem_of_mem_erase h)
      have hS_ins : insert a S₀ = S := Finset.insert_erase ha
      have hsum_new : ∑ v ∈ S, edgeUpdate s(a, b) (1 / 2) ξ v =
          (1 / 2) * (∑ v ∈ insert b S, ξ v + ∑ v ∈ S₀, ξ v) := by
        rw [← Finset.add_sum_erase S _ ha, Finset.sum_insert hb, ← Finset.add_sum_erase S _ ha]
        have hrest : ∑ v ∈ S₀, edgeUpdate s(a, b) (1 / 2) ξ v = ∑ v ∈ S₀, ξ v := by
          refine Finset.sum_congr rfl fun v hv ↦ ?_
          have hva : v ≠ a := (Finset.mem_erase.mp hv).1
          have hvb : v ≠ b := fun h ↦ hbS₀ (h ▸ hv)
          have hve : v ∉ s(a, b) := by rw [Sym2.mem_iff]; push Not; exact ⟨hva, hvb⟩
          exact edgeUpdate_of_notMem hve (1 / 2) ξ
        rw [hrest, edgeUpdate_sym2_left habne]
        ring
      have hpot_S : gollinPotential G r S =
          ((G.dist r a : ℝ) / ((G.dist r a : ℝ) + 1)) * gollinPotential G r S₀ := by
        rw [← hS_ins, gollinPotential, Finset.prod_insert haS₀]
        rfl
      have hpot_bS : gollinPotential G r (insert b S) =
          ((G.dist r b : ℝ) / ((G.dist r b : ℝ) + 1)) *
            (((G.dist r a : ℝ) / ((G.dist r a : ℝ) + 1)) * gollinPotential G r S₀) := by
        rw [gollinPotential, Finset.prod_insert hb, ← gollinPotential_def, hpot_S]
      have hih1 := hξ (insert b S)
      have hih2 := hξ S₀
      rw [hpot_bS] at hih1
      have hP₀ : 0 ≤ gollinPotential G r S₀ := gollinPotential_nonneg G r S₀
      have hfac := gollinFactor_adj_ineq hab r
      rw [hsum_new, hpot_S]
      nlinarith
    by_cases hu : u ∈ S
    · by_cases hw : w ∈ S
      · have hsum_eq : ∑ v ∈ S, edgeUpdate s(u, w) (1 / 2) ξ v = ∑ v ∈ S, ξ v := by
          have hw' : w ∈ S.erase u := Finset.mem_erase.mpr ⟨Ne.symm huw, hw⟩
          rw [← Finset.add_sum_erase S _ hu, ← Finset.add_sum_erase (S.erase u) _ hw']
          conv_rhs => rw [← Finset.add_sum_erase S _ hu, ← Finset.add_sum_erase (S.erase u) _ hw']
          have hrest : ∑ v ∈ (S.erase u).erase w, edgeUpdate s(u, w) (1 / 2) ξ v =
              ∑ v ∈ (S.erase u).erase w, ξ v := by
            refine Finset.sum_congr rfl fun v hv ↦ ?_
            have hv1 : v ≠ w := (Finset.mem_erase.mp hv).1
            have hv2 : v ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
            have hve : v ∉ s(u, w) := by rw [Sym2.mem_iff]; push Not; exact ⟨hv2, hv1⟩
            exact edgeUpdate_of_notMem hve (1 / 2) ξ
          rw [hrest, edgeUpdate_sym2_left huw, edgeUpdate_sym2_right huw]
          ring
        rw [hsum_eq]
        exact hξ S
      · exact hstep hadj huw hu hw
    · by_cases hw : w ∈ S
      · rw [Sym2.eq_swap]
        exact hstep hadj.symm (Ne.symm huw) hw hu
      · have hsum_eq : ∑ v ∈ S, edgeUpdate s(u, w) (1 / 2) ξ v = ∑ v ∈ S, ξ v := by
          refine Finset.sum_congr rfl fun v hv ↦ ?_
          have hvu : v ≠ u := fun h ↦ hu (h ▸ hv)
          have hvw : v ≠ w := fun h ↦ hw (h ▸ hv)
          have hve : v ∉ s(u, w) := by rw [Sym2.mem_iff]; push Not; exact ⟨hvu, hvw⟩
          exact edgeUpdate_of_notMem hve (1 / 2) ξ
        rw [hsum_eq]
        exact hξ S

/-- Subset mass inequality (`\eqref{genineq}`) for `1/2`-updates along edges of `G`: for any
finite subset `S : Finset V`, `∑ v ∈ S, sadProfile r φ v ≤ 1 - gollinPotential G r S`. -/
theorem sum_sadProfile_le_one_sub_gollinPotential {V : Type*} (G : SimpleGraph V) (r : V)
    {φ : List (Sym2 V × ℝ)} (hφ : ∀ p ∈ φ, p.1 ∈ G.edgeSet ∧ p.2 = 1 / 2) (S : Finset V) :
    ∑ v ∈ S, sadProfile r φ v ≤ 1 - gollinPotential G r S := by
  classical
  have hgen : ∀ (ψ : List (Sym2 V × ℝ)) (η : V → ℝ),
      (∀ p ∈ ψ, p.1 ∈ G.edgeSet ∧ p.2 = 1 / 2) →
      (∀ T : Finset V, ∑ v ∈ T, η v ≤ 1 - gollinPotential G r T) →
      ∀ T : Finset V, ∑ v ∈ T, applyUpdates ψ η v ≤ 1 - gollinPotential G r T := by
    intro ψ
    induction ψ with
    | nil =>
      intro η _ hη T
      exact hη T
    | cons p ψ ih =>
      intro η hp hη T
      obtain ⟨he, hμ⟩ := hp p List.mem_cons_self
      rw [applyUpdates_cons, hμ]
      exact ih (edgeUpdate p.1 (1 / 2) η) (fun q hq ↦ hp q (List.mem_cons_of_mem p hq))
        (sum_halfEdgeUpdate_gollin_step hη he) T
  refine hgen φ (diracProfile r) hφ (fun T ↦ ?_) S
  by_cases hrT : r ∈ T
  · rw [gollinPotential_eq_zero_of_mem G hrT, sub_zero, ← Finset.add_sum_erase T _ hrT,
      diracProfile_self]
    have hzero : ∑ v ∈ T.erase r, diracProfile r v = 0 :=
      Finset.sum_eq_zero fun v hv ↦ diracProfile_of_ne (Finset.mem_erase.mp hv).1
    rw [hzero, add_zero]
  · have hzero : ∑ v ∈ T, diracProfile r v = 0 :=
      Finset.sum_eq_zero fun v hv ↦ diracProfile_of_ne (fun h ↦ hrT (h ▸ hv))
    rw [hzero]
    linarith [gollinPotential_le_one G r T]

/-- Gollin et al. SAD Upper Bound (Theorem 2.1): for any graph `G`, root
`r`, target `v`, and update sequence `φ` along edges of `G` with weights in `[0, 1/2]`, the SAD
level at `v` is bounded above by `1 / (d(r, v) + 1)`. -/
theorem sadProfile_le_inv_dist_add_one {V : Type*} (G : SimpleGraph V) (r v : V)
    {φ : List (Sym2 V × ℝ)} (hφ : ∀ p ∈ φ, p.1 ∈ G.edgeSet ∧ p.2 ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    sadProfile r φ v ≤ 1 / ((G.dist r v : ℝ) + 1) := by
  obtain ⟨ψ, hsub, _, hhalf, hle⟩ :=
    exists_half_sublist_sadProfile_le r v (fun p hp ↦ (hφ p hp).2)
  have hψ_edges : ∀ p ∈ ψ, p.1 ∈ G.edgeSet ∧ p.2 = 1 / 2 := by
    intro p hp
    have hmem := hsub.mem hp
    rcases List.mem_map.mp hmem with ⟨q, hq, rfl⟩
    exact ⟨(hφ q hq).1, rfl⟩
  have hbound := sum_sadProfile_le_one_sub_gollinPotential G r hψ_edges {v}
  simp only [Finset.sum_singleton, gollinPotential_def, Finset.prod_singleton] at hbound
  have hd : (0 : ℝ) ≤ (G.dist r v : ℝ) := Nat.cast_nonneg _
  have hd1 : (0 : ℝ) < (G.dist r v : ℝ) + 1 := by linarith
  have heq : 1 - (G.dist r v : ℝ) / ((G.dist r v : ℝ) + 1) = 1 / ((G.dist r v : ℝ) + 1) := by
    field_simp
    ring
  linarith

end GollinBound

section GapLemmas

private theorem walk_diff_lt_of_adj_diff_lt {V : Type*} {G : SimpleGraph V} {η : V → ℝ}
    {δ : ℝ} (hadj : ∀ u w : V, G.Adj u w → η w - η u < δ)
    {a b : V} (p : G.Walk a b) (hp : 1 ≤ p.length) :
    η b - η a < (p.length : ℝ) * δ := by
  induction p with
  | nil => simp at hp
  | @cons x y z hxy q ih =>
    cases q with
    | nil =>
      simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil, zero_add,
        Nat.cast_one, one_mul]
      exact hadj x y hxy
    | @cons _ w _ hyw q' =>
      have hlen : 1 ≤ (SimpleGraph.Walk.cons hyw q').length := by simp
      have h1 := hadj x y hxy
      have h2 := ih hlen
      simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one] at h2 ⊢
      linarith

/-- Finite connected-graph discrepancy lemma: if `G` is connected on a finite vertex set of
cardinality at least `2` and the spread `sup η - inf η` is at least `ε > 0`, then there exists an
edge `{u, w}` of `G` with `(ε / |V|) ^ 2 ≤ (η u - η w) ^ 2`. -/
theorem exists_adj_sq_diff_ge_of_finite {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) (η : V → ℝ) {ε : ℝ} (hε : 0 < ε)
    (hgap : ε ≤ Finset.univ.sup' (Finset.univ_nonempty_iff.mpr
        (Fintype.card_pos_iff.mp (by omega))) η -
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr
        (Fintype.card_pos_iff.mp (by omega))) η) :
    ∃ u w : V, G.Adj u w ∧ (ε / (Fintype.card V : ℝ)) ^ 2 ≤ (η u - η w) ^ 2 := by
  classical
  have hne : (Finset.univ : Finset V).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp (by omega))
  by_contra hno
  push Not at hno
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast (by omega : 0 < Fintype.card V)
  let δ := ε / (Fintype.card V : ℝ)
  have hδ_pos : 0 < δ := div_pos hε hn_pos
  have hadj_lt : ∀ u w : V, G.Adj u w → η w - η u < δ := by
    intro u w huw
    have hsq := hno u w huw
    by_contra hge
    push Not at hge
    have hsq_ge : δ ^ 2 ≤ (η u - η w) ^ 2 := by nlinarith
    linarith
  obtain ⟨vmax, _, hmax⟩ := Finset.exists_mem_eq_sup' hne η
  obtain ⟨vmin, _, hmin⟩ := Finset.exists_mem_eq_inf' hne η
  obtain ⟨p⟩ := hconn vmin vmax
  let q := p.bypass
  have hq_path : q.IsPath := p.bypass_isPath
  have hq_len_le : q.length + 1 ≤ Fintype.card V := by
    rw [← SimpleGraph.Walk.length_support]
    exact hq_path.support_nodup.length_le_card
  have hq_len_pos : 1 ≤ q.length := by
    by_contra h0
    have hzero : q.length = 0 := by omega
    have heq : vmin = vmax := q.eq_of_length_eq_zero hzero
    rw [hmax, hmin, heq, sub_self] at hgap
    linarith
  have htele := walk_diff_lt_of_adj_diff_lt hadj_lt q hq_len_pos
  have hq_le_n : (q.length : ℝ) ≤ (Fintype.card V : ℝ) :=
    by exact_mod_cast (by omega : q.length ≤ Fintype.card V)
  have hprod : (q.length : ℝ) * δ ≤ (Fintype.card V : ℝ) * δ :=
    mul_le_mul_of_nonneg_right hq_le_n hδ_pos.le
  have hmul : (Fintype.card V : ℝ) * δ = ε := mul_div_cancel₀ ε hn_pos.ne'
  rw [hmax, hmin] at hgap
  linarith

private theorem walk_crosses_threshold {V : Type*} {G : SimpleGraph V} {η : V → ℝ} {a b : ℝ}
    (hab : a < b) {x y : V} (p : G.Walk x y) (hx : η x ≤ a) (hy : b ≤ η y)
    (hsplit : ∀ z : V, η z ≤ a ∨ b ≤ η z) :
    ∃ u w : V, G.Adj u w ∧ η u ≤ a ∧ b ≤ η w := by
  induction p with
  | nil => exact False.elim (by linarith)
  | @cons u v z huv q ih =>
    rcases hsplit v with hv_low | hv_high
    · exact ih hv_low hy
    · exact ⟨u, v, huv, hx, hv_high⟩

private theorem list_chain_diff_lt {l : List ℝ} {δ : ℝ} (hlen : 2 ≤ l.length)
    (hchain : l.IsChain (fun x y ↦ y - x < δ)) {x y : ℝ} (hx : l.head? = some x)
    (hy : l.getLast? = some y) :
    y - x < ((l.length - 1 : ℕ) : ℝ) * δ := by
  induction l generalizing x y with
  | nil => simp at hlen
  | cons a t ih =>
    simp only [List.head?_cons, Option.some.injEq] at hx
    subst hx
    cases t with
    | nil => simp at hlen
    | cons b t' =>
      rw [List.isChain_cons_cons] at hchain
      cases t' with
      | nil =>
        simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hy
        subst hy
        simpa using hchain.1
      | cons c t'' =>
        simp only [List.getLast?_cons_cons] at hy
        have htail := ih (by simp) hchain.2 rfl hy
        simp only [List.length_cons, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at htail ⊢
        linarith [hchain.1]

private theorem pairwise_le_of_le {l : List ℝ} (h : l.Pairwise (· ≤ ·)) {i j : ℕ}
    (hi : i < l.length) (hj : j < l.length) (hij : i ≤ j) :
    l[i] ≤ l[j] := by
  rcases Nat.eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact List.pairwise_iff_getElem.mp h i j hi hj hlt

/-- Infinite connected-graph discrepancy lemma: if `G` is connected on an infinite vertex set and
`η ≥ 0` is finitely supported with total sum `1` and maximum at least `ε > 0`, then there exists
an edge `{u, w}` of `G` with `(ε ^ 2 / 6) ^ 2 ≤ (η u - η w) ^ 2`. -/
theorem exists_adj_sq_diff_ge_of_infinite {V : Type*} [Infinite V] (G : SimpleGraph V)
    (hconn : G.Connected) (η : V → ℝ) (hη : ∀ v, 0 ≤ η v) {S : Finset V}
    (hsupp : ∀ v ∉ S, η v = 0) (hsum : ∑ v ∈ S, η v = 1)
    {v₀ : V} {ε : ℝ} (hε0 : 0 < ε) (hv₀ : ε ≤ η v₀) :
    ∃ u w : V, G.Adj u w ∧ (ε ^ 2 / 6) ^ 2 ≤ (η u - η w) ^ 2 := by
  classical
  let A : Finset V := S.filter (fun v ↦ ε / 2 ≤ η v)
  have hv₀S : v₀ ∈ S := by
    by_contra hnot
    linarith [hsupp v₀ hnot]
  have hv₀A : v₀ ∈ A := Finset.mem_filter.mpr ⟨hv₀S, by linarith⟩
  have hA_card_bound : (A.card : ℝ) * (ε / 2) ≤ 1 := by
    calc
      (A.card : ℝ) * (ε / 2) = ∑ _v ∈ A, (ε / 2) := by simp
      _ ≤ ∑ v ∈ A, η v := Finset.sum_le_sum fun v hv ↦ (Finset.mem_filter.mp hv).2
      _ ≤ ∑ v ∈ S, η v :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ S) fun v _ _ ↦ hη v
      _ = 1 := hsum
  let L : List ℝ := (A.image η).sort (· ≤ ·)
  let L' : List ℝ := (ε / 2) :: L
  have hL_sorted : L.Pairwise (· ≤ ·) := Finset.pairwise_sort (A.image η) (· ≤ ·)
  have hL'_sorted : L'.Pairwise (· ≤ ·) := by
    refine List.pairwise_cons.mpr ⟨?_, hL_sorted⟩
    intro x hx
    rw [Finset.mem_sort, Finset.mem_image] at hx
    rcases hx with ⟨v, hv, rfl⟩
    exact (Finset.mem_filter.mp hv).2
  have hv₀L : η v₀ ∈ L := by
    rw [Finset.mem_sort]
    exact Finset.mem_image_of_mem η hv₀A
  have hL_ne : L ≠ [] := List.ne_nil_of_mem hv₀L
  have hL_len : L.length ≤ A.card := by
    simpa [L] using Finset.card_image_le (s := A) (f := η)
  let δ := ε ^ 2 / 6
  have hδ_pos : 0 < δ := by positivity
  have hex_gap : ¬ L'.IsChain (fun x y ↦ y - x < δ) := by
    intro hchain
    have hlast_ge : η v₀ ≤ L.getLast hL_ne := by
      obtain ⟨i, hi, hvi⟩ := List.getElem_of_mem hv₀L
      have hlen_pos : 0 < L.length := List.length_pos_of_ne_nil hL_ne
      have hle_last : L[i] ≤ L[L.length - 1] :=
        pairwise_le_of_le hL_sorted hi (Nat.sub_lt hlen_pos Nat.one_pos)
          (Nat.le_sub_one_of_lt hi)
      rw [hvi, ← List.getLast_eq_getElem] at hle_last
      exact hle_last
    have hlast'_eq : L'.getLast? = some (L.getLast hL_ne) := by
      simp [L', List.getLast?_cons_of_ne_nil hL_ne, List.getLast?_eq_some_getLast hL_ne]
    have hL'_len : 2 ≤ L'.length := by
      have : 1 ≤ L.length := List.length_pos_of_ne_nil hL_ne
      simp only [L', List.length_cons]
      omega
    have hdiff := list_chain_diff_lt hL'_len hchain rfl hlast'_eq
    have hlen' : ((L'.length - 1 : ℕ) : ℝ) ≤ (A.card : ℝ) := by
      simp only [L', List.length_cons, Nat.add_sub_cancel]
      exact_mod_cast hL_len
    have h1 : (A.card : ℝ) * δ ≤ ε / 3 := by
      have : (A.card : ℝ) * ε ≤ 2 := by linarith
      dsimp [δ]
      nlinarith
    have h2 : ((L'.length - 1 : ℕ) : ℝ) * δ ≤ (A.card : ℝ) * δ :=
      mul_le_mul_of_nonneg_right hlen' hδ_pos.le
    linarith
  rw [List.isChain_iff_getElem] at hex_gap
  push Not at hex_gap
  obtain ⟨i, hi, hab_diff⟩ := hex_gap
  let a := L'[i]
  let b := L'[i + 1]
  have hab_lt : a < b := by linarith
  have ha_ge : ε / 2 ≤ a := by
    have h0 : L'[0] ≤ L'[i] :=
      pairwise_le_of_le hL'_sorted (by omega) (by omega) (Nat.zero_le i)
    simpa [L'] using h0
  have hb_mem_L : b ∈ L := by
    have hb_mem_L' : b ∈ L' := List.getElem_mem (by omega)
    rcases List.mem_cons.mp hb_mem_L' with hbe | hbL
    · linarith
    · exact hbL
  obtain ⟨v_high, _, hv_high⟩ := Finset.mem_image.mp ((Finset.mem_sort _).mp hb_mem_L)
  obtain ⟨v_out, hv_out⟩ := Infinite.exists_notMem_finset S
  have hv_out_le : η v_out ≤ a := by linarith [hsupp v_out hv_out]
  have hv_high_ge : b ≤ η v_high := by linarith
  have hsplit : ∀ z : V, η z ≤ a ∨ b ≤ η z := by
    intro z
    by_cases hzA : z ∈ A
    · have hzL : η z ∈ L := (Finset.mem_sort _).mpr (Finset.mem_image_of_mem η hzA)
      have hzL' : η z ∈ L' := List.mem_cons_of_mem (ε / 2) hzL
      obtain ⟨j, hj, hzj⟩ := List.getElem_of_mem hzL'
      by_cases hji : j ≤ i
      · left
        rw [← hzj]
        exact pairwise_le_of_le hL'_sorted hj (by omega) hji
      · right
        rw [← hzj]
        exact pairwise_le_of_le hL'_sorted (by omega) hj (by omega)
    · left
      by_cases hzS : z ∈ S
      · have hzlt : η z < ε / 2 := by
          by_contra hge
          exact hzA (Finset.mem_filter.mpr ⟨hzS, not_lt.mp hge⟩)
        linarith
      · linarith [hsupp z hzS]
  obtain ⟨p⟩ := hconn v_out v_high
  obtain ⟨u, w, hadj, hu_le, hw_ge⟩ := walk_crosses_threshold hab_lt p hv_out_le hv_high_ge hsplit
  refine ⟨u, w, hadj, ?_⟩
  have hdiff_uw : δ ≤ η w - η u := by linarith
  dsimp [δ] at hdiff_uw ⊢
  nlinarith

end GapLemmas

end Papers.arxiv_2408_06859
end
