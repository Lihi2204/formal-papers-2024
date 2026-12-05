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

public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.GroupTheory.Perm.Subgroup
public import Papers.arxiv_2401_17148.MainTheorem

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Generalized Interchange Processes (Section 3.3)

Formalization of Section 3.3 (Generalized Interchange Processes) of Caputo, Münch, and Salez,
*Entropy and curvature: beyond the Peres-Tetali conjecture* (`arXiv:2401.17148`), in Lean with
standard axioms:

1. **Transposition metric on $\mathfrak{S}_n$**: minimal swap word length `swapLength`,
   `transpositionDist`, `transpositionMetricSpace`, right-multiplication invariance, and
   geodesic generation by single transpositions `gipGenSet`.
2. **GIP generator and single-particle walks**: hypergraph shuffling generator `gipGenerator c`,
   uniform reversibility, single-particle conductances `gipConductance`, and coalescing two-walk
   meeting-time survival `gipMeetingTail`.
3. **Three-coalescing-walks intertwining**: triangle inequality for `gipMeetingTail`.
4. **Coalescing GIP coupling and entropic contraction**: non-negative sectional curvature of
   $e^{t L}$, differential comparison proving stochastic dominance of coalescence, the main
   entropic contraction bound (`corshuffle`), and segment / complete-graph corollaries.

## Main declarations

* `Papers.arxiv_2401_17148.transpositionDist`,
  `Papers.arxiv_2401_17148.transpositionMetricSpace`,
  `Papers.arxiv_2401_17148.gipGenerator`,
  `Papers.arxiv_2401_17148.gipConductance`,
  `Papers.arxiv_2401_17148.gipMeetingTail`,
  `Papers.arxiv_2401_17148.gipExp_hasNonnegSectionalCurvature`,
  `Papers.arxiv_2401_17148.gipExp_hasEntropicContraction`,
  `Papers.arxiv_2401_17148.gipComplete_hasEntropicContraction_exp`.

## Source correspondence

* Section 3.3 (Generalized Interchange Processes):
  * Eq. (`def:GIP`): `gipGenerator`, `gipGenerator_mulVec_apply`.
  * Eq. (`single`): `gipConductance`.
  * `Corollary 4` (`corshuffle`), Eq. (`GIP:decays`): `gipExp_hasEntropicContraction`.
  * Segment and complete-graph remarks: `gipConductance_gipSegmentRates`,
    `gipComplete_hasEntropicContraction_exp`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Matrix
open Finset ProbabilityTheory

namespace Papers.arxiv_2401_17148

/-! ### 1. Transposition metric on `Equiv.Perm (Fin n)` -/

section TranspositionMetric

lemma exists_swap_list {α : Type*} [Finite α] [DecidableEq α] (π : Equiv.Perm α) :
    ∃ l : List (Equiv.Perm α), (∀ s ∈ l, s.IsSwap) ∧ l.prod = π := by
  induction π using Equiv.Perm.swap_induction_on with
  | one => exact ⟨[], by simp, by simp⟩
  | swap_mul f x y hne ih =>
    obtain ⟨l, hl, hp⟩ := ih
    exact ⟨Equiv.swap x y :: l, fun s hs ↦ by
      rcases List.mem_cons.mp hs with rfl | hs'
      · exact ⟨x, y, hne, rfl⟩
      · exact hl s hs', by simp [hp]⟩

lemma exists_swap_list_length {α : Type*} [Finite α] [DecidableEq α] (π : Equiv.Perm α) :
    ∃ k : ℕ, ∃ l : List (Equiv.Perm α), l.length = k ∧ (∀ s ∈ l, s.IsSwap) ∧ l.prod = π :=
  let ⟨l, hl, hp⟩ := exists_swap_list π
  ⟨l.length, l, rfl, hl, hp⟩

/-- Minimal number of transpositions whose product equals $\pi \in \mathfrak{S}_n$. -/
noncomputable def swapLength {α : Type*} [Finite α] [DecidableEq α] (π : Equiv.Perm α) : ℕ := by
  classical exact Nat.find (exists_swap_list_length π)

private lemma swapLength_spec {α : Type*} [Finite α] [DecidableEq α] (π : Equiv.Perm α) :
    ∃ l : List (Equiv.Perm α), l.length = swapLength π ∧ (∀ s ∈ l, s.IsSwap) ∧ l.prod = π := by
  classical exact Nat.find_spec (exists_swap_list_length π)

private lemma swapLength_le_of_list {α : Type*} [Finite α] [DecidableEq α] {π : Equiv.Perm α}
    {l : List (Equiv.Perm α)} (hl : ∀ s ∈ l, s.IsSwap) (hp : l.prod = π) :
    swapLength π ≤ l.length := by
  classical exact Nat.find_min' (exists_swap_list_length π) ⟨l, rfl, hl, hp⟩

private lemma swapLength_one {α : Type*} [Finite α] [DecidableEq α] :
    swapLength (1 : Equiv.Perm α) = 0 :=
  Nat.eq_zero_of_le_zero (swapLength_le_of_list (l := []) (by simp) (by simp))

private lemma swapLength_eq_zero_iff {α : Type*} [Finite α] [DecidableEq α] {π : Equiv.Perm α} :
    swapLength π = 0 ↔ π = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ swapLength_one⟩
  obtain ⟨l, hlen, -, hp⟩ := swapLength_spec π
  rw [h, List.length_eq_zero_iff] at hlen; rw [← hp, hlen, List.prod_nil]

private lemma isSwap_inv {α : Type*} [DecidableEq α] {s : Equiv.Perm α} (hs : s.IsSwap) :
    s⁻¹.IsSwap := by
  obtain ⟨a, b, hab, rfl⟩ := hs; exact ⟨a, b, hab, Equiv.swap_inv a b⟩

private lemma swapLength_inv {α : Type*} [Finite α] [DecidableEq α] (π : Equiv.Perm α) :
    swapLength π⁻¹ = swapLength π := by
  have hle (τ : Equiv.Perm α) : swapLength τ⁻¹ ≤ swapLength τ := by
    obtain ⟨l, hlen, hl, hp⟩ := swapLength_spec τ
    have hid (m : List (Equiv.Perm α)) : (m.reverse.map (·⁻¹)).prod = m.prod⁻¹ := by
      induction m with
      | nil => simp
      | cons a t ih =>
        rw [List.reverse_cons, List.map_append, List.map_singleton, List.prod_append,
          List.prod_singleton, ih, List.prod_cons, mul_inv_rev]
    refine (swapLength_le_of_list ?_ ((hid l).trans (congrArg Inv.inv hp))).trans_eq
      (by simp [hlen])
    intro s hs; obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
    exact isSwap_inv (hl t (List.mem_reverse.mp ht))
  exact le_antisymm (hle π) (by simpa using hle π⁻¹)

private lemma swapLength_mul_le {α : Type*} [Finite α] [DecidableEq α] (π ρ : Equiv.Perm α) :
    swapLength (π * ρ) ≤ swapLength π + swapLength ρ := by
  obtain ⟨l₁, hl1, hs1, hp1⟩ := swapLength_spec π
  obtain ⟨l₂, hl2, hs2, hp2⟩ := swapLength_spec ρ
  refine (swapLength_le_of_list (l := l₁ ++ l₂) ?_ (by simp [hp1, hp2])).trans_eq
    (by simp [hl1, hl2])
  intro s hs; rcases List.mem_append.mp hs with h | h <;> [exact hs1 s h; exact hs2 s h]

private lemma conj_swap_eq {α : Type*} [DecidableEq α] (σ : Equiv.Perm α) (a b : α) :
    σ⁻¹ * Equiv.swap a b * σ = Equiv.swap (σ⁻¹ a) (σ⁻¹ b) := by
  ext z; simp only [Equiv.Perm.mul_apply]
  by_cases h1 : z = σ⁻¹ a
  · subst h1; simp [Equiv.swap_apply_left]
  · by_cases h2 : z = σ⁻¹ b
    · subst h2; simp [Equiv.swap_apply_right]
    · have ha : σ z ≠ a := fun h ↦ h1 (by simp [← h])
      have hb : σ z ≠ b := fun h ↦ h2 (by simp [← h])
      rw [Equiv.swap_apply_of_ne_of_ne ha hb, Equiv.swap_apply_of_ne_of_ne h1 h2]; simp

private lemma swapLength_conj {α : Type*} [Finite α] [DecidableEq α] (σ π : Equiv.Perm α) :
    swapLength (σ⁻¹ * π * σ) = swapLength π := by
  have hle (τ ρ : Equiv.Perm α) : swapLength (τ⁻¹ * ρ * τ) ≤ swapLength ρ := by
    obtain ⟨l, hlen, hl, hp⟩ := swapLength_spec ρ
    have hconj (m : List (Equiv.Perm α)) :
        (m.map fun s ↦ τ⁻¹ * s * τ).prod = τ⁻¹ * m.prod * τ := by
      induction m with
      | nil => simp
      | cons a t ih => simp only [List.map_cons, List.prod_cons, ih]; group
    refine (swapLength_le_of_list (l := l.map fun s ↦ τ⁻¹ * s * τ) ?_ ?_).trans_eq
      (by simp [hlen])
    · intro s hs; obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hs
      obtain ⟨a, b, hab, rfl⟩ := hl u hu
      exact ⟨τ⁻¹ a, τ⁻¹ b, fun h ↦ hab (τ⁻¹.injective h), conj_swap_eq τ a b⟩
    · rw [hconj, hp]
  exact le_antisymm (hle σ π) (by simpa [mul_assoc] using hle σ⁻¹ (σ⁻¹ * π * σ))

private lemma swapLength_swap {α : Type*} [Finite α] [DecidableEq α] {a b : α} (hab : a ≠ b) :
    swapLength (Equiv.swap a b) = 1 := by
  have hle : swapLength (Equiv.swap a b) ≤ 1 :=
    swapLength_le_of_list (l := [Equiv.swap a b]) (fun s hs ↦ by
      rw [List.mem_singleton] at hs; subst hs; exact ⟨a, b, hab, rfl⟩) (by simp)
  have hne : swapLength (Equiv.swap a b) ≠ 0 := fun h0 ↦
    hab (by simpa [Equiv.swap_apply_left] using
      (congrArg (fun f : Equiv.Perm α ↦ f a) (swapLength_eq_zero_iff.mp h0)).symm)
  omega

/-- The **transposition distance** $d(x, y)$ on $\mathfrak{S}_n$, defined as the minimal number
of transpositions needed to turn $x$ into $y$. -/
noncomputable def transpositionDist {n : ℕ} (x y : Equiv.Perm (Fin n)) : ℝ :=
  (swapLength (x⁻¹ * y) : ℝ)

/-- Definitional unfolding of `transpositionDist`. -/
lemma transpositionDist_def {n : ℕ} (x y : Equiv.Perm (Fin n)) :
    transpositionDist x y = (swapLength (x⁻¹ * y) : ℝ) := rfl

/-- Explicit `MetricSpace` on `Equiv.Perm (Fin n)` equipped with `transpositionDist` (not
registered as a global instance to avoid diamonds). -/
@[instance_reducible]
noncomputable def transpositionMetricSpace (n : ℕ) : MetricSpace (Equiv.Perm (Fin n)) where
  dist := transpositionDist
  edist x y := ENNReal.ofReal (transpositionDist x y)
  dist_self x := by simp [transpositionDist_def, swapLength_one]
  dist_comm x y := by
    simp only [transpositionDist_def, ← swapLength_inv (x⁻¹ * y), mul_inv_rev, inv_inv]
  dist_triangle x y z := by
    simp only [transpositionDist_def]
    rw [show x⁻¹ * z = (x⁻¹ * y) * (y⁻¹ * z) by group]
    exact_mod_cast swapLength_mul_le (x⁻¹ * y) (y⁻¹ * z)
  eq_of_dist_eq_zero {x y} h := by
    simp only [transpositionDist_def, Nat.cast_eq_zero, swapLength_eq_zero_iff] at h
    exact eq_of_inv_mul_eq_one h
  edist_dist _ _ := rfl

/-- Right-multiplication invariance of the transposition distance. -/
theorem transpositionDist_mul_right {n : ℕ} (x y σ : Equiv.Perm (Fin n)) :
    transpositionDist (x * σ) (y * σ) = transpositionDist x y := by
  simp only [transpositionDist_def]
  rw [show (x * σ)⁻¹ * (y * σ) = σ⁻¹ * (x⁻¹ * y) * σ by group, swapLength_conj]

/-- Distance between permutations differing by a single transposition equals `1`. -/
lemma transpositionDist_mul_swap {n : ℕ} (x : Equiv.Perm (Fin n)) {i j : Fin n} (hij : i ≠ j) :
    transpositionDist x (x * Equiv.swap i j) = 1 := by
  simp [transpositionDist_def, swapLength_swap hij]

/-- Generating pairs for the transposition metric on $\mathfrak{S}_n$: pairs $(x, y)$
differing by a single transposition $y = x (i\,j)$ with $i \ne j$. -/
def gipGenSet (n : ℕ) : Set (Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) :=
  {p | ∃ i j : Fin n, i ≠ j ∧ p.2 = p.1 * Equiv.swap i j}

/-- Unfolding characterization of `gipGenSet`. -/
@[simp, grind =]
lemma mem_gipGenSet_iff {n : ℕ} {p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n)} :
    p ∈ gipGenSet n ↔ ∃ i j : Fin n, i ≠ j ∧ p.2 = p.1 * Equiv.swap i j := Iff.rfl

private lemma list_take_succ {α : Type*} (l : List α) {i : ℕ} (hi : i < l.length) :
    l.take (i + 1) = l.take i ++ [l[i]] := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    cases i with
    | zero => simp
    | succ k =>
      rw [List.take_succ_cons, List.take_succ_cons, ih (Nat.succ_lt_succ_iff.mp hi),
        List.cons_append, List.getElem_cons_succ]

/-- Pairs differing by a single transposition geodesically generate the transposition metric on
$\mathfrak{S}_n$. -/
theorem isGeneratingSet_gipGenSet (n : ℕ) :
    @IsGeneratingSet (Equiv.Perm (Fin n)) (transpositionMetricSpace n) (gipGenSet n) := by
  let _ := transpositionMetricSpace n
  intro x y
  obtain ⟨l, hlen, hl, hp⟩ := swapLength_spec (x⁻¹ * y)
  have hstep (t : Fin (swapLength (x⁻¹ * y))) : ∃ a b : Fin n, a ≠ b ∧
      x * (l.take t.succ.1).prod = (x * (l.take t.castSucc.1).prod) * Equiv.swap a b := by
    have ht : t.1 < l.length := by rw [hlen]; exact t.isLt
    obtain ⟨a, b, hab, hswap⟩ := hl l[t.1] (List.getElem_mem ht)
    refine ⟨a, b, hab, ?_⟩
    rw [Fin.val_castSucc, Fin.val_succ, list_take_succ l ht, List.prod_append,
      List.prod_singleton, hswap, mul_assoc]
  refine ⟨swapLength (x⁻¹ * y), fun t ↦ x * (l.take t.1).prod, by simp, ?_, ?_, ?_⟩
  · change x * (l.take (Fin.last (swapLength (x⁻¹ * y))).1).prod = y
    rw [Fin.val_last, List.take_of_length_le hlen.le, hp]; group
  · exact hstep
  · calc
      ∑ t : Fin (swapLength (x⁻¹ * y)),
          dist (x * (l.take t.castSucc.1).prod) (x * (l.take t.succ.1).prod)
          = ∑ _t : Fin (swapLength (x⁻¹ * y)), (1 : ℝ) := by
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            obtain ⟨a, b, hab, hst⟩ := hstep t
            rw [hst]
            exact transpositionDist_mul_swap _ hab
      _ = (swapLength (x⁻¹ * y) : ℝ) := by simp
      _ = dist x y := (transpositionDist_def x y).symm

end TranspositionMetric

/-! ### 2. Generalized Interchange Process generator and single-particle walks -/

section GIPGenerator

/-- Off-diagonal jump rate of the Generalized Interchange Process with hypergraph weights `c`. -/
noncomputable def gipRate {n : ℕ} (c : Finset (Fin n) → ℝ) (x y : Equiv.Perm (Fin n)) : ℝ :=
  ∑ A : Finset (Fin n),
    if (∀ k : Fin n, k ∉ A → x k = y k) then c A / (A.card.factorial : ℝ) else 0

lemma gipRate_def {n : ℕ} (c : Finset (Fin n) → ℝ) (x y : Equiv.Perm (Fin n)) :
    gipRate c x y = ∑ A : Finset (Fin n),
      if (∀ k : Fin n, k ∉ A → x k = y k) then c A / (A.card.factorial : ℝ) else 0 := rfl

lemma gipRate_nonneg {n : ℕ} {c : Finset (Fin n) → ℝ} (hc : ∀ A, 0 ≤ c A)
    (x y : Equiv.Perm (Fin n)) : 0 ≤ gipRate c x y :=
  Finset.sum_nonneg fun A _ ↦ by
    split_ifs <;> [exact div_nonneg (hc A) (Nat.cast_nonneg _); exact le_rfl]

lemma gipRate_symm {n : ℕ} (c : Finset (Fin n) → ℝ) (x y : Equiv.Perm (Fin n)) :
    gipRate c x y = gipRate c y x :=
  Finset.sum_congr rfl fun A _ ↦ by
    simp [show (∀ k, k ∉ A → x k = y k) ↔ (∀ k, k ∉ A → y k = x k) from
      forall_congr' fun _ ↦ imp_congr_right fun _ ↦ eq_comm]

/-- Generator matrix `L` of the Generalized Interchange Process with hypergraph weights `c`. -/
noncomputable def gipGenerator {n : ℕ} (c : Finset (Fin n) → ℝ) :
    Matrix (Equiv.Perm (Fin n)) (Equiv.Perm (Fin n)) ℝ := jumpRateMatrix (gipRate c)

lemma gipGenerator_def {n : ℕ} (c : Finset (Fin n) → ℝ) :
    gipGenerator c = jumpRateMatrix (gipRate c) := rfl

private lemma ofSubtype_range_mem_iff {n : ℕ} (A : Finset (Fin n)) (x y : Equiv.Perm (Fin n)) :
    (∀ k : Fin n, k ∉ A → x k = y k) ↔
      ∃ σ : Equiv.Perm {k : Fin n // k ∈ A}, x * Equiv.Perm.ofSubtype σ = y := by
  constructor
  · intro h; let τ : Equiv.Perm (Fin n) := x⁻¹ * y
    have hτ : ∀ k : Fin n, k ∉ A → τ k = k := fun k hk ↦ by simp [τ, ← h k hk]
    refine ⟨(Equiv.Perm.subtypeEquivSubtypePerm (· ∈ A)).symm ⟨τ, hτ⟩, ?_⟩
    have hsub := congrArg Subtype.val
      ((Equiv.Perm.subtypeEquivSubtypePerm (· ∈ A)).apply_symm_apply ⟨τ, hτ⟩)
    change Equiv.Perm.ofSubtype _ = τ at hsub; rw [hsub]; dsimp only [τ]; rw [mul_inv_cancel_left]
  · rintro ⟨σ, rfl⟩ k hk; simp [Equiv.Perm.ofSubtype_apply_of_not_mem σ hk]

/-- Action of `gipGenerator c` on observables $f : \mathfrak{S}_n \to \mathbb{R}$, matching the
block-shuffling generator formula. -/
theorem gipGenerator_mulVec_apply {n : ℕ} (c : Finset (Fin n) → ℝ)
    (f : Equiv.Perm (Fin n) → ℝ) (x : Equiv.Perm (Fin n)) :
    (gipGenerator c *ᵥ f) x = ∑ A : Finset (Fin n), (c A / (A.card.factorial : ℝ)) *
      ∑ σ : Equiv.Perm {k : Fin n // k ∈ A}, (f (x * Equiv.Perm.ofSubtype σ) - f x) := by
  rw [gipGenerator_def, jumpRateMatrix_mulVec_apply, jumpGenerator_apply]
  simp only [gipRate_def, Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  have hite (y : Equiv.Perm (Fin n)) :
      (if ∀ k, k ∉ A → x k = y k then c A / (A.card.factorial : ℝ) else 0) * (f y - f x) =
        (c A / (A.card.factorial : ℝ)) *
          if ∀ k, k ∉ A → x k = y k then (f y - f x) else 0 := by split_ifs <;> ring
  simp_rw [hite, ← Finset.mul_sum]; congr 1; rw [← Finset.sum_filter]
  refine (Finset.sum_bij (fun σ _ ↦ x * Equiv.Perm.ofSubtype σ)
    (fun σ _ ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (ofSubtype_range_mem_iff A x _).mpr ⟨σ, rfl⟩⟩)
    (fun _ _ _ _ h ↦ Equiv.Perm.ofSubtype_injective (mul_left_cancel h))
    (fun y hy ↦ by
      obtain ⟨σ, rfl⟩ := (ofSubtype_range_mem_iff A x y).mp (Finset.mem_filter.mp hy).2
      exact ⟨σ, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)).symm

/-- `gipGenerator c` is a `Matrix.IsMarkovGenerator` whenever all hypergraph weights are
nonnegative. -/
theorem isMarkovGenerator_gipGenerator {n : ℕ} {c : Finset (Fin n) → ℝ}
    (hc : ∀ A, 0 ≤ c A) : (gipGenerator c).IsMarkovGenerator := by
  rw [gipGenerator_def, Matrix.isMarkovGenerator_jumpRateMatrix_iff, hasNonnegOffDiag_iff]
  exact fun x y _ ↦ gipRate_nonneg hc x y

/-- The uniform probability distribution $\pi(x) = 1 / n!$ on $\mathfrak{S}_n$. -/
noncomputable def gipUniformDist (n : ℕ) : Equiv.Perm (Fin n) → ℝ :=
  fun _ ↦ 1 / (n.factorial : ℝ)

lemma gipUniformDist_def (n : ℕ) :
    gipUniformDist n = fun _ : Equiv.Perm (Fin n) ↦ 1 / (n.factorial : ℝ) := rfl

lemma gipUniformDist_pos (n : ℕ) (x : Equiv.Perm (Fin n)) : 0 < gipUniformDist n x :=
  one_div_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos n))

lemma isProbDist_gipUniformDist (n : ℕ) : IsProbDist (gipUniformDist n) := by
  refine ⟨fun x ↦ (gipUniformDist_pos n x).le, ?_⟩
  simp [gipUniformDist_def, Fintype.card_perm, Fintype.card_fin]; field_simp

/-- `gipGenerator c` is reversible with respect to `gipUniformDist n`. -/
theorem isReversibleMeasure_gipGenerator {n : ℕ} (c : Finset (Fin n) → ℝ) :
    IsReversibleMeasure (gipGenerator c) (gipUniformDist n) := by
  intro x y; simp only [gipUniformDist_def]; congr 1
  by_cases hxy : x = y
  · subst hxy; rfl
  · rw [gipGenerator_def, jumpRateMatrix_of_ne _ hxy, jumpRateMatrix_of_ne _ (Ne.symm hxy),
      gipRate_symm]

/-- `gipUniformDist n` is stationary for `gipGenerator c`. -/
theorem gipUniformDist_vecMul_gipGenerator {n : ℕ} (c : Finset (Fin n) → ℝ) :
    gipUniformDist n ᵥ* gipGenerator c = 0 := by
  ext y; simp only [Matrix.vecMul, dotProduct, Pi.zero_apply]
  calc ∑ x : Equiv.Perm (Fin n), gipUniformDist n x * gipGenerator c x y
      = ∑ x : Equiv.Perm (Fin n), gipUniformDist n y * gipGenerator c y x :=
        Finset.sum_congr rfl fun x _ ↦ isReversibleMeasure_gipGenerator c x y
    _ = gipUniformDist n y * ∑ x : Equiv.Perm (Fin n), gipGenerator c y x :=
        (Finset.mul_sum _ _ _).symm
    _ = 0 := by rw [gipGenerator_def, sum_jumpRateMatrix_row, mul_zero]

/-- Single-particle edge conductances $\widehat{c}(i, j) = \sum_{A \supseteq \{i, j\}}
c(A) / |A|$. -/
noncomputable def gipConductance {n : ℕ} (c : Finset (Fin n) → ℝ) (i j : Fin n) : ℝ :=
  ∑ A : Finset (Fin n), if i ∈ A ∧ j ∈ A then c A / (A.card : ℝ) else 0

lemma gipConductance_def {n : ℕ} (c : Finset (Fin n) → ℝ) (i j : Fin n) :
    gipConductance c i j =
      ∑ A : Finset (Fin n), if i ∈ A ∧ j ∈ A then c A / (A.card : ℝ) else 0 := rfl

lemma gipConductance_nonneg {n : ℕ} {c : Finset (Fin n) → ℝ} (hc : ∀ A, 0 ≤ c A)
    (i j : Fin n) : 0 ≤ gipConductance c i j :=
  Finset.sum_nonneg fun A _ ↦ by
    split_ifs <;> [exact div_nonneg (hc A) (Nat.cast_nonneg _); exact le_rfl]

/-- Auxiliary rate kernel on `Fin n × Fin n` where two $\widehat{c}$-walks evolve independently
when apart and move together once coalesced on the diagonal. -/
noncomputable def gipMoveTogetherRate {n : ℕ} (c : Finset (Fin n) → ℝ)
    (p q : Fin n × Fin n) : ℝ :=
  if p.1 = p.2 then ∑ u : Fin n, if q = (u, u) then gipConductance c p.1 u else 0
  else (∑ u : Fin n, if q = (u, p.2) then gipConductance c p.1 u else 0) +
       (∑ v : Fin n, if q = (p.1, v) then gipConductance c p.2 v else 0)

private noncomputable def gipMoveTogetherGen {n : ℕ} (c : Finset (Fin n) → ℝ) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ := jumpRateMatrix (gipMoveTogetherRate c)

private lemma gipMoveTogetherRate_nonneg {n : ℕ} {c : Finset (Fin n) → ℝ} (hc : ∀ A, 0 ≤ c A)
    (p q : Fin n × Fin n) : 0 ≤ gipMoveTogetherRate c p q := by
  have hsum (a : Fin n) (F : Fin n → Fin n × Fin n) :
      0 ≤ ∑ u : Fin n, if q = F u then gipConductance c a u else 0 :=
    Finset.sum_nonneg fun u _ ↦ by split_ifs <;> [exact gipConductance_nonneg hc _ _; exact le_rfl]
  rw [gipMoveTogetherRate]; split_ifs
  · exact hsum _ _
  · exact add_nonneg (hsum _ _) (hsum _ _)

private lemma gipMoveTogetherGen_mulVec_apply {n : ℕ} (c : Finset (Fin n) → ℝ)
    (h : Fin n × Fin n → ℝ) (i j : Fin n) :
    (gipMoveTogetherGen c *ᵥ h) (i, j) =
      if i = j then ∑ u : Fin n, gipConductance c i u * (h (u, u) - h (i, i))
      else (∑ u : Fin n, gipConductance c i u * (h (u, j) - h (i, j))) +
           (∑ v : Fin n, gipConductance c j v * (h (i, v) - h (i, j))) := by
  rw [gipMoveTogetherGen, jumpRateMatrix_mulVec_apply, jumpGenerator_apply]
  simp only [gipMoveTogetherRate]; split_ifs with hij
  · subst hij; simp only [Finset.sum_mul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun u _ ↦ by simp [Finset.sum_ite_eq']
  · simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    congr 1 <;> [rw [Finset.sum_comm]; rw [Finset.sum_comm]] <;>
      exact Finset.sum_congr rfl fun u _ ↦ by simp [Finset.sum_ite_eq']

/-- Off-diagonal transition rates for two independent $\widehat{c}$-walks absorbed on the
diagonal `{(i, i)}`. -/
noncomputable def gipCoalescingPairRate {n : ℕ} (c : Finset (Fin n) → ℝ)
    (p q : Fin n × Fin n) : ℝ := if p.1 = p.2 then 0 else gipMoveTogetherRate c p q

/-- Generator on `Fin n × Fin n` of two independent $\widehat{c}$-walks absorbed on the
diagonal. -/
noncomputable def gipCoalescingPairGen {n : ℕ} (c : Finset (Fin n) → ℝ) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ := jumpRateMatrix (gipCoalescingPairRate c)

lemma gipCoalescingPairGen_def {n : ℕ} (c : Finset (Fin n) → ℝ) :
    gipCoalescingPairGen c = jumpRateMatrix (gipCoalescingPairRate c) := rfl

lemma isMarkovGenerator_gipCoalescingPairGen {n : ℕ} {c : Finset (Fin n) → ℝ}
    (hc : ∀ A, 0 ≤ c A) : (gipCoalescingPairGen c).IsMarkovGenerator := by
  rw [gipCoalescingPairGen_def, Matrix.isMarkovGenerator_jumpRateMatrix_iff, hasNonnegOffDiag_iff]
  intro p q _; rw [gipCoalescingPairRate]; split_ifs
  · exact le_rfl
  · exact gipMoveTogetherRate_nonneg hc p q

private lemma gipCoalescingPairGen_mulVec_apply {n : ℕ} (c : Finset (Fin n) → ℝ)
    (h : Fin n × Fin n → ℝ) (i j : Fin n) :
    (gipCoalescingPairGen c *ᵥ h) (i, j) =
      if i = j then 0
      else (∑ u : Fin n, gipConductance c i u * (h (u, j) - h (i, j))) +
           (∑ v : Fin n, gipConductance c j v * (h (i, v) - h (i, j))) := by
  rw [gipCoalescingPairGen_def, jumpRateMatrix_mulVec_apply, jumpGenerator_apply]
  simp only [gipCoalescingPairRate]; split_ifs with hij
  · simp
  · have hmt := gipMoveTogetherGen_mulVec_apply c h i j
    rw [gipMoveTogetherGen, jumpRateMatrix_mulVec_apply, jumpGenerator_apply] at hmt
    simpa [hij] using hmt

/-- Survival probability $\mathbb{P}_{i, j}(T_{\mathrm{meet}} > t)$ of the meeting time of two
independent $\widehat{c}$-walks started at $(i, j)$. -/
noncomputable def gipMeetingTail {n : ℕ} (c : Finset (Fin n) → ℝ) (i j : Fin n) (t : ℝ) : ℝ :=
  (NormedSpace.exp (t • gipCoalescingPairGen c) *ᵥ
    (fun p : Fin n × Fin n ↦ if p.1 ≠ p.2 then 1 else 0)) (i, j)

lemma gipMeetingTail_def {n : ℕ} (c : Finset (Fin n) → ℝ) (i j : Fin n) (t : ℝ) :
    gipMeetingTail c i j t = (NormedSpace.exp (t • gipCoalescingPairGen c) *ᵥ
      (fun p : Fin n × Fin n ↦ if p.1 ≠ p.2 then 1 else 0)) (i, j) := rfl

/-- Worst-case meeting-time survival $\max_{i, j} \mathbb{P}_{i, j}(T_{\mathrm{meet}} > t)$. -/
noncomputable def gipWorstMeetingTail {n : ℕ} (c : Finset (Fin n) → ℝ) (t : ℝ) : ℝ :=
  if h : 0 < n then
    have _ : Nonempty (Fin n) := ⟨⟨0, h⟩⟩
    Finset.univ.sup' Finset.univ_nonempty (fun p : Fin n × Fin n ↦ gipMeetingTail c p.1 p.2 t)
  else 0

lemma gipWorstMeetingTail_def {n : ℕ} (c : Finset (Fin n) → ℝ) (t : ℝ) :
    gipWorstMeetingTail c t = if h : 0 < n then
      have _ : Nonempty (Fin n) := ⟨⟨0, h⟩⟩
      Finset.univ.sup' Finset.univ_nonempty (fun p : Fin n × Fin n ↦ gipMeetingTail c p.1 p.2 t)
    else 0 := rfl

end GIPGenerator

/-! ### 3. Three-coalescing-walks intertwining and triangle inequality -/

section GIPTriangle

private lemma hasSum_exp_smul_mulVec {S : Type*} [Fintype S] [DecidableEq S]
    (Q : Matrix S S ℝ) (t : ℝ) (v : S → ℝ) :
    HasSum (fun k : ℕ ↦ (k.factorial : ℝ)⁻¹ • (((t • Q) ^ k) *ᵥ v))
      (NormedSpace.exp (t • Q) *ᵥ v) := by
  let mulV : Matrix S S ℝ →+ (S → ℝ) :=
    ⟨⟨fun A ↦ A *ᵥ v, Matrix.zero_mulVec v⟩, fun A B ↦ Matrix.add_mulVec A B v⟩
  have hcont : Continuous mulV := continuous_pi fun i ↦
    continuous_finsetSum Finset.univ fun j _ ↦ (continuous_apply_apply i j).mul continuous_const
  open scoped Matrix.Norms.Operator in
  refine ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • Q)).map mulV hcont).congr_fun
    fun k ↦ ?_
  change _ = ((k.factorial : ℝ)⁻¹ • (t • Q) ^ k) *ᵥ v; rw [Matrix.smul_mulVec]

private lemma gipMoveTogetherGen_eq_gipCoalescingPairGen_mulVec {n : ℕ}
    (c : Finset (Fin n) → ℝ) (t : ℝ) :
    NormedSpace.exp (t • gipMoveTogetherGen c) *ᵥ
        (fun p : Fin n × Fin n ↦ if p.1 ≠ p.2 then 1 else 0) =
      NormedSpace.exp (t • gipCoalescingPairGen c) *ᵥ
        (fun p : Fin n × Fin n ↦ if p.1 ≠ p.2 then 1 else 0) := by
  let indNe : Fin n × Fin n → ℝ := fun p ↦ if p.1 ≠ p.2 then 1 else 0
  have hpow (k : ℕ) :
      ((t • gipMoveTogetherGen c) ^ k) *ᵥ indNe =
          ((t • gipCoalescingPairGen c) ^ k) *ᵥ indNe ∧
        ∀ i : Fin n, (((t • gipCoalescingPairGen c) ^ k) *ᵥ indNe) (i, i) = 0 := by
    induction k with
    | zero => exact ⟨rfl, fun i ↦ by simp [indNe]⟩
    | succ k ih =>
      rcases ih with ⟨heq, hdiag⟩
      have hvec : (t • gipMoveTogetherGen c) *ᵥ (((t • gipCoalescingPairGen c) ^ k) *ᵥ indNe) =
          (t • gipCoalescingPairGen c) *ᵥ (((t • gipCoalescingPairGen c) ^ k) *ᵥ indNe) := by
        ext ⟨i, j⟩; simp only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]; congr 1
        rw [gipMoveTogetherGen_mulVec_apply, gipCoalescingPairGen_mulVec_apply]
        split_ifs
        · exact Finset.sum_eq_zero fun u _ ↦ by rw [hdiag u, hdiag i, sub_self, mul_zero]
        · rfl
      refine ⟨?_, fun i ↦ ?_⟩
      · rw [pow_succ', ← Matrix.mulVec_mulVec, heq, hvec, Matrix.mulVec_mulVec, ← pow_succ']
      · rw [pow_succ', ← Matrix.mulVec_mulVec, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
          gipCoalescingPairGen_mulVec_apply]; simp
  exact (hasSum_exp_smul_mulVec (gipMoveTogetherGen c) t indNe).unique
    ((hasSum_exp_smul_mulVec (gipCoalescingPairGen c) t indNe).congr_fun fun k ↦ by rw [(hpow k).1])

private noncomputable def gipTripleCoalRate {n : ℕ} (c : Finset (Fin n) → ℝ)
    (p q : Fin n × Fin n × Fin n) : ℝ :=
  let (i, j, k) := p
  if i = j then
    if j = k then ∑ u : Fin n, if q = (u, u, u) then gipConductance c i u else 0
    else (∑ u : Fin n, if q = (u, u, k) then gipConductance c i u else 0) +
         (∑ w : Fin n, if q = (i, i, w) then gipConductance c k w else 0)
  else if i = k then
    (∑ u : Fin n, if q = (u, j, u) then gipConductance c i u else 0) +
    (∑ v : Fin n, if q = (i, v, i) then gipConductance c j v else 0)
  else if j = k then
    (∑ u : Fin n, if q = (u, j, j) then gipConductance c i u else 0) +
    (∑ v : Fin n, if q = (i, v, v) then gipConductance c j v else 0)
  else
    (∑ u : Fin n, if q = (u, j, k) then gipConductance c i u else 0) +
    (∑ v : Fin n, if q = (i, v, k) then gipConductance c j v else 0) +
    (∑ w : Fin n, if q = (i, j, w) then gipConductance c k w else 0)

private noncomputable def gipTripleCoalGen {n : ℕ} (c : Finset (Fin n) → ℝ) :
    Matrix (Fin n × Fin n × Fin n) (Fin n × Fin n × Fin n) ℝ :=
  jumpRateMatrix (gipTripleCoalRate c)

private lemma isMarkovGenerator_gipTripleCoalGen {n : ℕ} {c : Finset (Fin n) → ℝ}
    (hc : ∀ A, 0 ≤ c A) : (gipTripleCoalGen c).IsMarkovGenerator := by
  rw [gipTripleCoalGen, Matrix.isMarkovGenerator_jumpRateMatrix_iff, hasNonnegOffDiag_iff]
  rintro ⟨i, j, k⟩ q _
  have hsum_nn (a : Fin n) (F : Fin n → Fin n × Fin n × Fin n) :
      0 ≤ ∑ u : Fin n, if q = F u then gipConductance c a u else 0 :=
    Finset.sum_nonneg fun u _ ↦ by
      split_ifs <;> [exact gipConductance_nonneg hc _ _; exact le_rfl]
  dsimp only [gipTripleCoalRate]; split_ifs <;> simp only [add_nonneg, hsum_nn]

private lemma gipTripleCoalGen_mulVec_apply {n : ℕ} (c : Finset (Fin n) → ℝ)
    (g : Fin n × Fin n × Fin n → ℝ) (i j k : Fin n) :
    (gipTripleCoalGen c *ᵥ g) (i, j, k) =
      if i = j then
        if j = k then ∑ u : Fin n, gipConductance c i u * (g (u, u, u) - g (i, j, k))
        else (∑ u : Fin n, gipConductance c i u * (g (u, u, k) - g (i, j, k))) +
             (∑ w : Fin n, gipConductance c k w * (g (i, i, w) - g (i, j, k)))
      else if i = k then
        (∑ u : Fin n, gipConductance c i u * (g (u, j, u) - g (i, j, k))) +
        (∑ v : Fin n, gipConductance c j v * (g (i, v, i) - g (i, j, k)))
      else if j = k then
        (∑ u : Fin n, gipConductance c i u * (g (u, j, j) - g (i, j, k))) +
        (∑ v : Fin n, gipConductance c j v * (g (i, v, v) - g (i, j, k)))
      else
        (∑ u : Fin n, gipConductance c i u * (g (u, j, k) - g (i, j, k))) +
        (∑ v : Fin n, gipConductance c j v * (g (i, v, k) - g (i, j, k))) +
        (∑ w : Fin n, gipConductance c k w * (g (i, j, w) - g (i, j, k))) := by
  rw [gipTripleCoalGen, jumpRateMatrix_mulVec_apply, jumpGenerator_apply]
  dsimp only [gipTripleCoalRate]
  have hcol (a : Fin n) (F : Fin n → Fin n × Fin n × Fin n) :
      (∑ q : Fin n × Fin n × Fin n,
        (∑ u : Fin n, if q = F u then gipConductance c a u else 0) * (g q - g (i, j, k))) =
        ∑ u : Fin n, gipConductance c a u * (g (F u) - g (i, j, k)) := by
    simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun u _ ↦ by simp [Finset.sum_ite_eq']
  split_ifs <;> simp only [add_mul, Finset.sum_add_distrib, hcol]

private lemma gipTripleCoalGen_intertwine {n : ℕ} (c : Finset (Fin n) → ℝ)
    (π : Fin n × Fin n × Fin n → Fin n × Fin n)
    (hπ : π = (fun p ↦ (p.1, p.2.1)) ∨ π = (fun p ↦ (p.2.1, p.2.2)) ∨
      π = (fun p ↦ (p.1, p.2.2))) :
    detKernel π * gipMoveTogetherGen c = gipTripleCoalGen c * detKernel π := by
  ext ⟨i, j, k⟩ ⟨a, b⟩
  let f : Fin n × Fin n → ℝ := fun q ↦ if q = (a, b) then 1 else 0
  have hL : (detKernel (R := ℝ) π * gipMoveTogetherGen c) (i, j, k) (a, b) =
      (gipMoveTogetherGen c *ᵥ f) (π (i, j, k)) := by
    rw [Matrix.mul_apply, Fintype.sum_eq_single (π (i, j, k))
      (fun q hq ↦ by simp [detKernel_apply, hq.symm])]
    simp [detKernel_apply, Matrix.mulVec, dotProduct, f]
  have hR : (gipTripleCoalGen c * detKernel (R := ℝ) π) (i, j, k) (a, b) =
      (gipTripleCoalGen c *ᵥ (f ∘ π)) (i, j, k) := by
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, detKernel_apply, f]
  rw [hL, hR, gipTripleCoalGen_mulVec_apply]
  rcases hπ with rfl | rfl | rfl <;>
    · dsimp only [Function.comp_def]; rw [gipMoveTogetherGen_mulVec_apply]
      by_cases hij : i = j
      · subst hij; by_cases hjk : i = k <;> simp [hjk]
      · by_cases hik : i = k
        · subst hik; simp [hij, Ne.symm hij, add_comm]
        · by_cases hjk : j = k
          · subst hjk; simp [hij]
          · simp [hij, hik, hjk]

private lemma exp_smul_mulVec_mono {S : Type*} [Fintype S] [DecidableEq S]
    {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) {t : ℝ} (ht : 0 ≤ t)
    {f g : S → ℝ} (hfg : ∀ x, f x ≤ g x) (x : S) :
    (NormedSpace.exp (t • Q) *ᵥ f) x ≤ (NormedSpace.exp (t • Q) *ᵥ g) x :=
  Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (hfg y)
    ((Matrix.isStochasticMatrix_exp_smul hQ ht).nonneg x y)

private lemma exp_smul_intertwine_mulVec {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] {Q : Matrix X X ℝ} {W : Matrix Y Y ℝ}
    {μ : Matrix X Y ℝ} (hInt : μ * W = Q * μ) (t : ℝ) (f : Y → ℝ) :
    NormedSpace.exp (t • Q) *ᵥ (μ *ᵥ f) = μ *ᵥ (NormedSpace.exp (t • W) *ᵥ f) := by
  have hpow (k : ℕ) : (t • Q) ^ k * μ = μ * (t • W) ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hsc : (t • Q) * μ = μ * (t • W) := by rw [Matrix.smul_mul, Matrix.mul_smul, hInt]
      rw [pow_succ, Matrix.mul_assoc, hsc, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, ← pow_succ]
  have hmat : NormedSpace.exp (t • Q) * μ = μ * NormedSpace.exp (t • W) := by
    let mulR : Matrix X X ℝ →+ Matrix X Y ℝ :=
      ⟨⟨fun B ↦ B * μ, Matrix.zero_mul μ⟩, fun _ _ ↦ Matrix.add_mul _ _ μ⟩
    let mulL : Matrix Y Y ℝ →+ Matrix X Y ℝ :=
      ⟨⟨fun A ↦ μ * A, Matrix.mul_zero μ⟩, fun _ _ ↦ Matrix.mul_add μ _ _⟩
    have hcontR : Continuous mulR := continuous_pi fun i ↦ continuous_pi fun j ↦
      continuous_finsetSum Finset.univ fun k _ ↦ (continuous_apply_apply i k).mul continuous_const
    have hcontL : Continuous mulL := continuous_pi fun i ↦ continuous_pi fun j ↦
      continuous_finsetSum Finset.univ fun k _ ↦ continuous_const.mul (continuous_apply_apply k j)
    open scoped Matrix.Norms.Operator in
    have hs1 : HasSum (fun k : ℕ ↦ (k.factorial : ℝ)⁻¹ • ((t • Q) ^ k * μ))
        (NormedSpace.exp (t • Q) * μ) := by
      refine ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • Q)).map mulR hcontR).congr_fun
        fun k ↦ ?_
      change _ = ((k.factorial : ℝ)⁻¹ • (t • Q) ^ k) * μ; rw [Matrix.smul_mul]
    open scoped Matrix.Norms.Operator in
    have hs2 : HasSum (fun k : ℕ ↦ (k.factorial : ℝ)⁻¹ • (μ * (t • W) ^ k))
        (μ * NormedSpace.exp (t • W)) := by
      refine ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • W)).map mulL hcontL).congr_fun
        fun k ↦ ?_
      change _ = μ * ((k.factorial : ℝ)⁻¹ • (t • W) ^ k); rw [Matrix.mul_smul]
    exact hs1.unique (hs2.congr_fun fun k ↦ by rw [hpow k])
  rw [Matrix.mulVec_mulVec, hmat, ← Matrix.mulVec_mulVec]

/-- On the diagonal, the meeting-time tail vanishes identically. -/
@[simp]
lemma gipMeetingTail_self {n : ℕ} (c : Finset (Fin n) → ℝ) (i : Fin n) (t : ℝ) :
    gipMeetingTail c i i t = 0 := by
  let indNe : Fin n × Fin n → ℝ := fun p ↦ if p.1 ≠ p.2 then 1 else 0
  have hpow (k : ℕ) : (((t • gipCoalescingPairGen c) ^ k) *ᵥ indNe) (i, i) = 0 := by
    induction k with
    | zero => simp [indNe]
    | succ k _ =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
        gipCoalescingPairGen_mulVec_apply]; simp
  have hs := (hasSum_exp_smul_mulVec (gipCoalescingPairGen c) t indNe).map
    (Pi.evalAddMonoidHom (fun _ : Fin n × Fin n ↦ ℝ) (i, i)) (continuous_apply (i, i))
  exact (hs.congr_fun fun k ↦ by simp [hpow k]).unique hasSum_zero

/-- Symmetry of the meeting-time survival probability: `gipMeetingTail c i j t =
gipMeetingTail c j i t`. -/
theorem gipMeetingTail_comm {n : ℕ} (c : Finset (Fin n) → ℝ) (i j : Fin n) (t : ℝ) :
    gipMeetingTail c i j t = gipMeetingTail c j i t := by
  let sw : Fin n × Fin n → Fin n × Fin n := Prod.swap
  have hInt : detKernel (R := ℝ) sw * gipCoalescingPairGen c =
      gipCoalescingPairGen c * detKernel (R := ℝ) sw := by
    ext ⟨a, b⟩ ⟨u, v⟩
    let f : Fin n × Fin n → ℝ := fun q ↦ if q = (u, v) then 1 else 0
    have hL : (detKernel (R := ℝ) sw * gipCoalescingPairGen c) (a, b) (u, v) =
        (gipCoalescingPairGen c *ᵥ f) (b, a) := by
      rw [Matrix.mul_apply, Fintype.sum_eq_single (b, a) (fun q hq ↦ by
        simp [detKernel_apply, sw, hq.symm])]
      simp [detKernel_apply, sw, Matrix.mulVec, dotProduct, f]
    have hR : (gipCoalescingPairGen c * detKernel (R := ℝ) sw) (a, b) (u, v) =
        (gipCoalescingPairGen c *ᵥ (f ∘ sw)) (a, b) := by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, detKernel_apply, f]
    rw [hL, hR, gipCoalescingPairGen_mulVec_apply, gipCoalescingPairGen_mulVec_apply]
    by_cases hab : a = b
    · subst hab; simp
    · simp only [hab, Ne.symm hab, ↓reduceIte, Function.comp_apply, sw, Prod.swap_prod_mk]
      rw [add_comm]
  let indNe : Fin n × Fin n → ℝ := fun p ↦ if p.1 ≠ p.2 then 1 else 0
  have hind : detKernel (R := ℝ) sw *ᵥ indNe = indNe := by
    ext ⟨a, b⟩
    dsimp only [Matrix.mulVec, dotProduct, detKernel_apply, sw, indNe]
    rw [Fintype.sum_eq_single (b, a) (fun q hq ↦ by simp [hq.symm])]
    simp [ne_comm]
  have hmv := exp_smul_intertwine_mulVec hInt t indNe
  rw [hind] at hmv
  have hev := congrFun hmv (i, j)
  have hdet : (detKernel (R := ℝ) sw *ᵥ (NormedSpace.exp (t • gipCoalescingPairGen c) *ᵥ indNe))
      (i, j) = (NormedSpace.exp (t • gipCoalescingPairGen c) *ᵥ indNe) (j, i) := by
    simp [Matrix.mulVec, dotProduct, detKernel_apply, sw]
  rw [hdet] at hev
  dsimp only [indNe] at hev
  rw [gipMeetingTail_def, gipMeetingTail_def, hev]

/-- Triangle inequality for meeting-time survival probabilities via the 3-coalescing-walks
intertwining. -/
theorem gipMeetingTail_triangle {n : ℕ} {c : Finset (Fin n) → ℝ} (hc : ∀ A, 0 ≤ c A)
    {t : ℝ} (ht : 0 ≤ t) (i j k : Fin n) :
    gipMeetingTail c i k t ≤ gipMeetingTail c i j t + gipMeetingTail c j k t := by
  let indNe : Fin n × Fin n → ℝ := fun p ↦ if p.1 ≠ p.2 then 1 else 0
  let π₁₂ : Fin n × Fin n × Fin n → Fin n × Fin n := fun p ↦ (p.1, p.2.1)
  let π₂₃ : Fin n × Fin n × Fin n → Fin n × Fin n := fun p ↦ (p.2.1, p.2.2)
  let π₁₃ : Fin n × Fin n × Fin n → Fin n × Fin n := fun p ↦ (p.1, p.2.2)
  have hpt : ∀ p : Fin n × Fin n × Fin n,
      (detKernel (R := ℝ) π₁₃ *ᵥ indNe) p ≤
        (detKernel (R := ℝ) π₁₂ *ᵥ indNe + detKernel (R := ℝ) π₂₃ *ᵥ indNe) p := by
    rintro ⟨a, b, d⟩
    dsimp only [Pi.add_apply, Matrix.mulVec, dotProduct, detKernel_apply, indNe, π₁₃, π₁₂, π₂₃]
    rw [Fintype.sum_eq_single (a, d) (fun q hq ↦ by simp [hq.symm]),
      Fintype.sum_eq_single (a, b) (fun q hq ↦ by simp [hq.symm]),
      Fintype.sum_eq_single (b, d) (fun q hq ↦ by simp [hq.symm])]
    simp; split_ifs <;> simp_all
  have hmono := exp_smul_mulVec_mono (isMarkovGenerator_gipTripleCoalGen hc) ht hpt (i, j, k)
  rw [Matrix.mulVec_add,
    exp_smul_intertwine_mulVec (gipTripleCoalGen_intertwine c π₁₃ (Or.inr (Or.inr rfl))) t indNe,
    exp_smul_intertwine_mulVec (gipTripleCoalGen_intertwine c π₁₂ (Or.inl rfl)) t indNe,
    exp_smul_intertwine_mulVec (gipTripleCoalGen_intertwine c π₂₃ (Or.inr (Or.inl rfl))) t indNe,
    Pi.add_apply, gipMoveTogetherGen_eq_gipCoalescingPairGen_mulVec] at hmono
  simpa [Matrix.mulVec, dotProduct, detKernel_apply, π₁₃, π₁₂, π₂₃, gipMeetingTail_def] using hmono

end GIPTriangle

/-! ### 4. Coalescing GIP coupling, sectional curvature, and `corshuffle` -/

section GIPCoupling

/-- Off-diagonal transition rates for the coalescing coupling of two Generalized Interchange
Processes on $\mathfrak{S}_n \times \mathfrak{S}_n$. -/
noncomputable def gipCoupledRate {n : ℕ} (c : Finset (Fin n) → ℝ)
    (p q : Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) : ℝ :=
  ∑ A : Finset (Fin n), (c A / (A.card.factorial : ℝ)) *
    ((Finset.univ : Finset (Equiv.Perm {k : Fin n // k ∈ A})).filter fun σ ↦
      (p.1 * Equiv.Perm.ofSubtype σ,
        if ∀ k : Fin n, k ∉ A → p.1 k = p.2 k then p.1 * Equiv.Perm.ofSubtype σ
        else p.2 * Equiv.Perm.ofSubtype σ) = q).card

/-- Generator matrix of the coalescing coupling on $\mathfrak{S}_n \times \mathfrak{S}_n$. -/
noncomputable def gipCoupledGenerator {n : ℕ} (c : Finset (Fin n) → ℝ) :
    Matrix (Equiv.Perm (Fin n) × Equiv.Perm (Fin n))
      (Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) ℝ := jumpRateMatrix (gipCoupledRate c)

private lemma isMarkovGenerator_gipCoupledGenerator {n : ℕ} {c : Finset (Fin n) → ℝ}
    (hc : ∀ A, 0 ≤ c A) : (gipCoupledGenerator c).IsMarkovGenerator := by
  rw [gipCoupledGenerator, Matrix.isMarkovGenerator_jumpRateMatrix_iff, hasNonnegOffDiag_iff]
  exact fun _ _ _ ↦ Finset.sum_nonneg fun A _ ↦
    mul_nonneg (div_nonneg (hc A) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

private lemma gipCoupledGenerator_mulVec_apply {n : ℕ} (c : Finset (Fin n) → ℝ)
    (g : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) → ℝ) (x y : Equiv.Perm (Fin n)) :
    (gipCoupledGenerator c *ᵥ g) (x, y) = ∑ A : Finset (Fin n),
      (c A / (A.card.factorial : ℝ)) * ∑ σ : Equiv.Perm {k : Fin n // k ∈ A},
        (g (x * Equiv.Perm.ofSubtype σ,
          if ∀ k : Fin n, k ∉ A → x k = y k then x * Equiv.Perm.ofSubtype σ
          else y * Equiv.Perm.ofSubtype σ) - g (x, y)) := by
  rw [gipCoupledGenerator, jumpRateMatrix_mulVec_apply, jumpGenerator_apply]
  simp only [gipCoupledRate, Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  calc ∑ q : Equiv.Perm (Fin n) × Equiv.Perm (Fin n), (c A / (A.card.factorial : ℝ)) *
        (((Finset.univ : Finset (Equiv.Perm {k : Fin n // k ∈ A})).filter fun σ ↦
          (x * Equiv.Perm.ofSubtype σ, if ∀ k, k ∉ A → x k = y k then x * Equiv.Perm.ofSubtype σ
            else y * Equiv.Perm.ofSubtype σ) = q).card : ℝ) * (g q - g (x, y))
      = (c A / (A.card.factorial : ℝ)) * ∑ q : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
          ∑ σ : Equiv.Perm {k : Fin n // k ∈ A}, (if (x * Equiv.Perm.ofSubtype σ,
            if ∀ k, k ∉ A → x k = y k then x * Equiv.Perm.ofSubtype σ
            else y * Equiv.Perm.ofSubtype σ) = q then 1 else 0) * (g q - g (x, y)) := by
        simp_rw [mul_assoc, ← Finset.mul_sum, Finset.card_filter, Nat.cast_sum, Nat.cast_ite,
          Nat.cast_one, Nat.cast_zero, Finset.sum_mul]
    _ = _ := by congr 1; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun σ _ ↦ by simp

private lemma gipCoupledGenerator_intertwine_fst {n : ℕ} (c : Finset (Fin n) → ℝ) :
    detKernel (R := ℝ) (Prod.fst : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) → Equiv.Perm (Fin n)) *
        gipGenerator c = gipCoupledGenerator c * detKernel (R := ℝ)
          (Prod.fst : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) → Equiv.Perm (Fin n)) := by
  let π₁ : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) → Equiv.Perm (Fin n) := Prod.fst
  ext ⟨x, y⟩ x'; let f : Equiv.Perm (Fin n) → ℝ := fun z ↦ if z = x' then 1 else 0
  have hL : (detKernel (R := ℝ) π₁ * gipGenerator c) (x, y) x' = (gipGenerator c *ᵥ f) x := by
    rw [Matrix.mul_apply, Fintype.sum_eq_single x fun z hz ↦ by
      simp [detKernel_apply, π₁, hz.symm]]
    simp [detKernel_apply, π₁, Matrix.mulVec, dotProduct, f]
  have hR : (gipCoupledGenerator c * detKernel (R := ℝ) π₁) (x, y) x' =
      (gipCoupledGenerator c *ᵥ (f ∘ π₁)) (x, y) := by
    rw [Matrix.mul_apply]; simp [Matrix.mulVec, dotProduct, detKernel_apply, π₁, f]
  rw [hL, hR, gipGenerator_mulVec_apply, gipCoupledGenerator_mulVec_apply]; simp [π₁]

private lemma gipCoupledGenerator_intertwine_snd {n : ℕ} (c : Finset (Fin n) → ℝ) :
    detKernel (R := ℝ) (Prod.snd : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) → Equiv.Perm (Fin n)) *
        gipGenerator c = gipCoupledGenerator c * detKernel (R := ℝ)
          (Prod.snd : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) → Equiv.Perm (Fin n)) := by
  let π₂ : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) → Equiv.Perm (Fin n) := Prod.snd
  ext ⟨x, y⟩ y'; let f : Equiv.Perm (Fin n) → ℝ := fun z ↦ if z = y' then 1 else 0
  have hL : (detKernel (R := ℝ) π₂ * gipGenerator c) (x, y) y' = (gipGenerator c *ᵥ f) y := by
    rw [Matrix.mul_apply, Fintype.sum_eq_single y fun z hz ↦ by
      simp [detKernel_apply, π₂, hz.symm]]
    simp [detKernel_apply, π₂, Matrix.mulVec, dotProduct, f]
  have hR : (gipCoupledGenerator c * detKernel (R := ℝ) π₂) (x, y) y' =
      (gipCoupledGenerator c *ᵥ (f ∘ π₂)) (x, y) := by
    rw [Matrix.mul_apply]; simp [Matrix.mulVec, dotProduct, detKernel_apply, π₂, f]
  rw [hL, hR, gipGenerator_mulVec_apply, gipCoupledGenerator_mulVec_apply]
  refine Finset.sum_congr rfl fun A _ ↦ congrArg _ ?_
  by_cases hagree : ∀ k, k ∉ A → x k = y k
  · obtain ⟨τ, hτ⟩ := (ofSubtype_range_mem_iff A x y).mp hagree
    refine Finset.sum_equiv (Equiv.mulLeft τ) (fun _ ↦ by simp) fun σ _ ↦ ?_
    rw [ite_eq_left hagree]; simp only [Function.comp_apply, π₂, Equiv.coe_mulLeft]
    rw [Equiv.Perm.ofSubtype.map_mul, ← mul_assoc, hτ]
  · simp [hagree, π₂]

private lemma gipCoupledRate_dist_le {n : ℕ} (c : Finset (Fin n) → ℝ)
    {x y x' y' : Equiv.Perm (Fin n)} (hgt : transpositionDist x y < transpositionDist x' y') :
    gipCoupledRate c (x, y) (x', y') = 0 := by
  refine Finset.sum_eq_zero fun A _ ↦ ?_
  have hzero : (Finset.univ.filter fun σ : Equiv.Perm {k : Fin n // k ∈ A} ↦
      (x * Equiv.Perm.ofSubtype σ,
        if ∀ k, k ∉ A → x k = y k then x * Equiv.Perm.ofSubtype σ
        else y * Equiv.Perm.ofSubtype σ) = (x', y')).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro σ _ hEq
    have hx' : x * Equiv.Perm.ofSubtype σ = x' := congrArg Prod.fst hEq
    have hy' : (if ∀ k, k ∉ A → x k = y k then x * Equiv.Perm.ofSubtype σ
        else y * Equiv.Perm.ofSubtype σ) = y' := congrArg Prod.snd hEq
    split_ifs at hy'
    · rw [← hx', ← hy'] at hgt
      simp only [transpositionDist_def] at hgt
      rw [inv_mul_cancel, swapLength_one, Nat.cast_zero] at hgt
      exact (Nat.cast_nonneg (swapLength (x⁻¹ * y))).not_gt hgt
    · rw [← hx', ← hy', transpositionDist_mul_right] at hgt
      exact hgt.false
  rw [hzero, Nat.cast_zero, mul_zero]

private lemma gipCoupledExp_dist_le {n : ℕ} {c : Finset (Fin n) → ℝ} (hc : ∀ A, 0 ≤ c A)
    {t : ℝ} (_ht : 0 ≤ t) {x y x' y' : Equiv.Perm (Fin n)}
    (hgt : transpositionDist x y < transpositionDist x' y') :
    NormedSpace.exp (t • gipCoupledGenerator c) (x, y) (x', y') = 0 := by
  let Q := gipCoupledGenerator c
  have hQ := isMarkovGenerator_gipCoupledGenerator hc
  let Λ : ℝ := Q.maxDepartureRate + 1
  have hΛpos : 0 < Λ := by linarith [Matrix.maxDepartureRate_nonneg hQ.isMetzler]
  let P := Matrix.uniformizedChain Q Λ
  have hpow (k : ℕ) : ∀ a b c' d' : Equiv.Perm (Fin n),
      transpositionDist a b < transpositionDist c' d' → (P ^ k) (a, b) (c', d') = 0 := by
    induction k with
    | zero =>
      intro a b c' d' hlt; rw [pow_zero]
      by_cases heq : (a, b) = (c', d')
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq; exact absurd hlt (lt_irrefl _)
      · simp [Matrix.one_apply_ne heq]
    | succ k ih =>
      intro a b c' d' hlt; rw [pow_succ', Matrix.mul_apply]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      rcases le_or_gt (transpositionDist r.1 r.2) (transpositionDist a b) with h1 | h1
      · rw [ih r.1 r.2 c' d' (h1.trans_lt hlt), mul_zero]
      · have hne : (a, b) ≠ r := fun heq ↦ by rw [← heq] at h1; exact h1.false
        have hP0 : P (a, b) r = 0 := by
          dsimp only [P]
          rw [Matrix.uniformizedChain_of_ne Q Λ hne]
          dsimp only [Q, gipCoupledGenerator]
          rw [jumpRateMatrix_of_ne _ hne, gipCoupledRate_dist_le c h1, mul_zero]
        rw [hP0, zero_mul]
  have hsum := Matrix.hasSum_exp_smul_uniformizedChain_apply Q hΛpos.ne' t (x, y) (x', y')
  have hzero : (fun k : ℕ ↦ Real.exp (-(Λ * t)) * ((Λ * t) ^ k / (k.factorial : ℝ)) *
      (P ^ k) (x, y) (x', y')) = 0 := by funext k; simp [P, hpow k x y x' y' hgt]
  rw [hzero] at hsum; exact hsum.unique hasSum_zero

private lemma gipCoupledExp_isCoupling {n : ℕ} {c : Finset (Fin n) → ℝ} (hc : ∀ A, 0 ≤ c A)
    {t : ℝ} (ht : 0 ≤ t) (x y : Equiv.Perm (Fin n)) :
    IsCouplingMatrix
      (Matrix.of fun x' y' ↦ NormedSpace.exp (t • gipCoupledGenerator c) (x, y) (x', y'))
      (NormedSpace.exp (t • gipGenerator c) x) (NormedSpace.exp (t • gipGenerator c) y) := by
  let Pt := NormedSpace.exp (t • gipGenerator c)
  let Q := gipCoupledGenerator c
  have hQt := Matrix.isStochasticMatrix_exp_smul (isMarkovGenerator_gipCoupledGenerator hc) ht
  refine ⟨fun x' y' ↦ hQt.nonneg (x, y) (x', y'), fun x' ↦ ?_, fun y' ↦ ?_⟩
  · have h1 := congrFun (exp_smul_intertwine_mulVec (gipCoupledGenerator_intertwine_fst c) t
      (fun z ↦ if z = x' then 1 else 0)) (x, y)
    simp only [Matrix.mulVec, dotProduct, detKernel_apply, Fintype.sum_prod_type] at h1
    rw [Finset.sum_comm] at h1; simpa [Pt, Q] using h1
  · have h2 := congrFun (exp_smul_intertwine_mulVec (gipCoupledGenerator_intertwine_snd c) t
      (fun z ↦ if z = y' then 1 else 0)) (x, y)
    simp only [Matrix.mulVec, dotProduct, detKernel_apply, Fintype.sum_prod_type] at h2
    simp only [Matrix.of_apply]; rw [Finset.sum_comm] at h2; simpa [Pt, Q] using h2

/-- Non-negative sectional curvature of the Generalized Interchange Process semigroup
$P_t = e^{t L}$ on $\mathfrak{S}_n$ with the transposition metric. -/
theorem gipExp_hasNonnegSectionalCurvature {n : ℕ} {c : Finset (Fin n) → ℝ} (hc : ∀ A, 0 ≤ c A)
    {t : ℝ} (ht : 0 ≤ t) :
    @HasNonnegSectionalCurvature (Equiv.Perm (Fin n)) _ (transpositionMetricSpace n)
      (NormedSpace.exp (t • gipGenerator c)) := by
  let _ := transpositionMetricSpace n
  intro x y
  refine ⟨_, gipCoupledExp_isCoupling hc ht x y, fun x' y' hgt ↦ ?_⟩
  have hgt' : transpositionDist x y < transpositionDist x' y' := by simpa [dist] using hgt
  exact gipCoupledExp_dist_le hc ht hgt'

private lemma hasDerivAt_exp_smul_apply {S : Type*} [Fintype S] [DecidableEq S]
    (Q : Matrix S S ℝ) (t : ℝ) (i j : S) :
    HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • Q) i j)
      ((NormedSpace.exp (t • Q) * Q) i j) t :=
  HasFDerivAtFilter.of_isLittleOTVS
    (((Matrix.hasDerivAt_exp_smul Q t).isLittleOTVS.proj i).proj j)

private lemma hasDerivAt_exp_smul_left_apply {S : Type*} [Fintype S] [DecidableEq S]
    (Q : Matrix S S ℝ) (t : ℝ) (i j : S) :
    HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • Q) i j)
      ((Q * NormedSpace.exp (t • Q)) i j) t :=
  HasFDerivAtFilter.of_isLittleOTVS
    (((Matrix.hasDerivAt_exp_smul_left Q t).isLittleOTVS.proj i).proj j)

private lemma sum_perm_eval_eq {B : Type*} [Fintype B] [DecidableEq B] [Nonempty B]
    (a : B) (g : B → ℝ) :
    ((Fintype.card B).factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm B, g (σ a) =
      ∑ u : B, g u / (Fintype.card B : ℝ) := by
  classical
  have hfib (u v : B) :
      (Finset.univ.filter fun σ : Equiv.Perm B ↦ σ a = u).card =
        (Finset.univ.filter fun σ : Equiv.Perm B ↦ σ a = v).card := by
    refine Finset.card_bij (fun σ _ ↦ Equiv.swap u v * σ)
      (fun σ hσ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simp [(Finset.mem_filter.mp hσ).2]⟩)
      (fun _ _ _ _ h ↦ mul_left_cancel h)
      (fun τ hτ ↦ ⟨Equiv.swap u v * τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simp [(Finset.mem_filter.mp hτ).2]⟩,
        by rw [← mul_assoc, Equiv.swap_mul_self, one_mul]⟩)
  obtain ⟨u₀⟩ := ‹Nonempty B›
  let m : ℕ := (Finset.univ.filter fun σ : Equiv.Perm B ↦ σ a = u₀).card
  have hcard_mul : Fintype.card B * m = Fintype.card (Equiv.Perm B) := by
    have hunion : (Finset.univ : Finset (Equiv.Perm B)) =
        Finset.univ.biUnion fun u : B ↦ Finset.univ.filter fun σ : Equiv.Perm B ↦ σ a = u := by
      ext σ; simp
    have hcu : Fintype.card (Equiv.Perm B) = (Finset.univ : Finset (Equiv.Perm B)).card :=
      (Finset.card_univ).symm
    rw [hcu, hunion, Finset.card_biUnion]
    · simp only [Finset.sum_congr rfl fun u _ ↦ hfib u u₀, Finset.sum_const, Finset.card_univ,
        smul_eq_mul, m]
    · intro u _ v _ huv
      exact Finset.disjoint_left.mpr fun σ h1 h2 ↦
        huv ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hm_real : (m : ℝ) = ((Fintype.card B).factorial : ℝ) / (Fintype.card B : ℝ) := by
    have hB : (Fintype.card B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [eq_div_iff hB, mul_comm]; exact_mod_cast hcard_mul.trans Fintype.card_perm
  have hsum : ∑ σ : Equiv.Perm B, g (σ a) = (m : ℝ) * ∑ u : B, g u := by
    rw [← Finset.sum_fiberwise Finset.univ (fun σ : Equiv.Perm B ↦ σ a) (fun σ ↦ g (σ a))]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_congr rfl fun σ hσ ↦ congrArg g (Finset.mem_filter.mp hσ).2]
    simp [hfib u u₀, m, mul_comm]
  have hfac : ((Fintype.card B).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hlhs : ((Fintype.card B).factorial : ℝ)⁻¹ *
      (((Fintype.card B).factorial : ℝ) / (Fintype.card B : ℝ) * ∑ u : B, g u) =
      ∑ u : B, g u / (Fintype.card B : ℝ) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    field_simp [hfac]
  rw [hsum, hm_real]; exact hlhs

private noncomputable def gipPairObservable {n : ℕ} (c : Finset (Fin n) → ℝ) (r : ℝ)
    (p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) : ℝ := by
  classical
  exact if h : ∃ i j : Fin n, i ≠ j ∧ p.2 = p.1 * Equiv.swap i j then
    gipMeetingTail c h.choose h.choose_spec.choose r else 0

private lemma gipPairObservable_self {n : ℕ} (c : Finset (Fin n) → ℝ) (r : ℝ)
    (x : Equiv.Perm (Fin n)) : gipPairObservable c r (x, x) = 0 := by
  classical
  rw [gipPairObservable, dite_eq_right]
  rintro ⟨i, j, hij, heq⟩
  have hswap : Equiv.swap i j = 1 := mul_left_cancel (heq.symm.trans (mul_one x).symm)
  exact hij (by simpa [Equiv.swap_apply_left] using
    (congrArg (fun σ : Equiv.Perm (Fin n) ↦ σ i) hswap).symm)

private lemma gipPairObservable_swap {n : ℕ} (c : Finset (Fin n) → ℝ) (r : ℝ)
    (x : Equiv.Perm (Fin n)) (a b : Fin n) :
    gipPairObservable c r (x, x * Equiv.swap a b) = gipMeetingTail c a b r := by
  classical
  by_cases hab : a = b
  · subst hab
    rw [Equiv.swap_self]
    change gipPairObservable c r (x, x * 1) = gipMeetingTail c a a r
    rw [mul_one, gipPairObservable_self, gipMeetingTail_self]
  · have hex : ∃ i j : Fin n, i ≠ j ∧ x * Equiv.swap a b = x * Equiv.swap i j := ⟨a, b, hab, rfl⟩
    rw [gipPairObservable, dite_eq_left hex]
    have hsw : Equiv.swap hex.choose hex.choose_spec.choose = Equiv.swap a b :=
      mul_left_cancel hex.choose_spec.choose_spec.2.symm
    suffices ∀ i j : Fin n, i ≠ j → Equiv.swap i j = Equiv.swap a b →
        gipMeetingTail c i j r = gipMeetingTail c a b r from
      this hex.choose hex.choose_spec.choose hex.choose_spec.choose_spec.1 hsw
    intro i j _ hswij
    have hval := congrArg (fun σ : Equiv.Perm (Fin n) ↦ σ a) hswij
    rw [Equiv.swap_apply_left] at hval
    by_cases hia : i = a
    · subst hia
      have hjb : j = b := by simpa [Equiv.swap_apply_left] using hval
      subst hjb; rfl
    · by_cases hja : j = a
      · subst hja
        have hib : i = b := by simpa [Equiv.swap_apply_right] using hval
        subst hib; exact gipMeetingTail_comm c i j r
      · exfalso; rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm hia) (Ne.symm hja)] at hval
        exact hab hval

private lemma sum_perm_swap_coord {n : ℕ} (c : Finset (Fin n) → ℝ) (A : Finset (Fin n))
    (r : ℝ) (x : Equiv.Perm (Fin n)) {a b : Fin n} (ha : a ∈ A) (h : Fin n → ℝ)
    (hfn : ∀ σ : Equiv.Perm {k : Fin n // k ∈ A},
      gipPairObservable c r (x * Equiv.Perm.ofSubtype σ,
        (x * Equiv.swap a b) * Equiv.Perm.ofSubtype σ) =
      h ((Equiv.Perm.ofSubtype σ)⁻¹ a)) :
    (c A / (A.card.factorial : ℝ)) *
        ∑ σ : Equiv.Perm {k : Fin n // k ∈ A},
          (gipPairObservable c r (x * Equiv.Perm.ofSubtype σ,
            (x * Equiv.swap a b) * Equiv.Perm.ofSubtype σ) - h a) =
      ∑ k ∈ A, (c A / (A.card : ℝ)) * (h k - h a) := by
  simp_rw [hfn]
  rw [← Equiv.sum_comp (Equiv.inv (Equiv.Perm {k : Fin n // k ∈ A}))]
  have happ (σ : Equiv.Perm {k : Fin n // k ∈ A}) :
      (Equiv.Perm.ofSubtype (σ⁻¹))⁻¹ a = (σ ⟨a, ha⟩ : Fin n) := by
    rw [← Equiv.Perm.ofSubtype.map_inv, inv_inv, Equiv.Perm.ofSubtype_apply_of_mem _ ha]
  simp only [Equiv.inv_apply, happ]
  have _ : Nonempty {k : Fin n // k ∈ A} := ⟨⟨a, ha⟩⟩
  have havg := sum_perm_eval_eq (a := (⟨a, ha⟩ : {k : Fin n // k ∈ A})) (fun u ↦ h u.1 - h a)
  rw [Fintype.card_coe A] at havg
  rw [div_eq_mul_inv, mul_assoc, havg, Finset.mul_sum,
    ← Finset.sum_coe_sort A (fun k ↦ (c A / (A.card : ℝ)) * (h k - h a))]
  exact Finset.sum_congr rfl fun u _ ↦ by ring

private lemma gipCoupled_sub_coalescing_le_zero {n : ℕ} {c : Finset (Fin n) → ℝ}
    (hc : ∀ A, 0 ≤ c A) {r : ℝ} (hr : 0 ≤ r) (x : Equiv.Perm (Fin n))
    {i j : Fin n} (hij : i ≠ j) :
    (gipCoupledGenerator c *ᵥ gipPairObservable c r) (x, x * Equiv.swap i j) -
      (gipCoalescingPairGen c *ᵥ (fun p : Fin n × Fin n ↦ gipMeetingTail c p.1 p.2 r)) (i, j) ≤
        0 := by
  let f : Fin n × Fin n → ℝ := fun p ↦ gipMeetingTail c p.1 p.2 r
  have hA_agree (A : Finset (Fin n)) :
      (∀ k : Fin n, k ∉ A → x k = (x * Equiv.swap i j) k) ↔ i ∈ A ∧ j ∈ A := by
    refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hi, hj⟩ k hk ↦ ?_⟩
    · by_contra hn; have := h i hn; simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left] at this
      exact hij (x.injective this)
    · by_contra hn; have := h j hn; simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_right] at this
      exact hij (x.injective this).symm
    · have hki : k ≠ i := fun h ↦ hk (h ▸ hi)
      have hkj : k ≠ j := fun h ↦ hk (h ▸ hj)
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hki hkj]
  have hmul_conj (A : Finset (Fin n)) (σ : Equiv.Perm {k : Fin n // k ∈ A}) :
      (x * Equiv.swap i j) * Equiv.Perm.ofSubtype σ =
        (x * Equiv.Perm.ofSubtype σ) * Equiv.swap ((Equiv.Perm.ofSubtype σ)⁻¹ i)
          ((Equiv.Perm.ofSubtype σ)⁻¹ j) := by
    rw [← conj_swap_eq (Equiv.Perm.ofSubtype σ) i j]; group
  have hQ1 : (gipCoupledGenerator c *ᵥ gipPairObservable c r) (x, x * Equiv.swap i j) =
      ∑ A : Finset (Fin n),
        if i ∈ A ∧ j ∈ A then -c A * f (i, j)
        else if i ∈ A then ∑ k ∈ A, (c A / (A.card : ℝ)) * (f (k, j) - f (i, j))
        else if j ∈ A then ∑ k ∈ A, (c A / (A.card : ℝ)) * (f (i, k) - f (i, j))
        else 0 := by
    rw [gipCoupledGenerator_mulVec_apply]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    simp_rw [hA_agree A, gipPairObservable_swap]
    by_cases hi : i ∈ A <;> by_cases hj : j ∈ A
    · simp only [hi, hj, and_self, ↓reduceIte, gipPairObservable_self, zero_sub]
      have hne : (A.card.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_coe,
        nsmul_eq_mul]
      dsimp only [f]; field_simp [hne]
    · simp only [hi, hj, and_false, ↓reduceIte]
      exact sum_perm_swap_coord c A r x hi (fun k ↦ f (k, j)) fun σ ↦ by
        have hfix : (Equiv.Perm.ofSubtype σ)⁻¹ j = j := by
          rw [← Equiv.Perm.ofSubtype.map_inv, Equiv.Perm.ofSubtype_apply_of_not_mem _ hj]
        rw [hmul_conj A σ, hfix, gipPairObservable_swap]
    · simp only [hi, hj, false_and, ↓reduceIte]
      have hsw := sum_perm_swap_coord c A r x hj (a := j) (b := i) (fun k ↦ f (i, k)) fun σ ↦ by
        have hfix : (Equiv.Perm.ofSubtype σ)⁻¹ i = i := by
          rw [← Equiv.Perm.ofSubtype.map_inv, Equiv.Perm.ofSubtype_apply_of_not_mem _ hi]
        rw [Equiv.swap_comm, hmul_conj A σ, hfix, gipPairObservable_swap]
      simp_rw [Equiv.swap_comm j i] at hsw
      simpa [f, gipMeetingTail_comm] using hsw
    · simp only [hi, hj, and_false, ↓reduceIte]
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun σ _ ↦ ?_)
      have hi' : (Equiv.Perm.ofSubtype σ)⁻¹ i = i := by
        rw [← Equiv.Perm.ofSubtype.map_inv, Equiv.Perm.ofSubtype_apply_of_not_mem _ hi]
      have hj' : (Equiv.Perm.ofSubtype σ)⁻¹ j = j := by
        rw [← Equiv.Perm.ofSubtype.map_inv, Equiv.Perm.ofSubtype_apply_of_not_mem _ hj]
      rw [hmul_conj A σ, hi', hj', gipPairObservable_swap, sub_self]
  have hQ2 : (gipCoalescingPairGen c *ᵥ f) (i, j) =
      ∑ A : Finset (Fin n),
        if i ∈ A ∧ j ∈ A then
          (∑ k ∈ A, (c A / (A.card : ℝ)) * (f (k, j) - f (i, j))) +
          (∑ k ∈ A, (c A / (A.card : ℝ)) * (f (i, k) - f (i, j)))
        else if i ∈ A then ∑ k ∈ A, (c A / (A.card : ℝ)) * (f (k, j) - f (i, j))
        else if j ∈ A then ∑ k ∈ A, (c A / (A.card : ℝ)) * (f (i, k) - f (i, j))
        else 0 := by
    rw [gipCoalescingPairGen_mulVec_apply, ite_eq_right hij]
    simp only [gipConductance_def, Finset.sum_mul]
    have hsplit (a : Fin n) (g : Fin n → ℝ) : ∑ u : Fin n, ∑ A : Finset (Fin n),
        (if a ∈ A ∧ u ∈ A then c A / (A.card : ℝ) else 0) * g u =
        ∑ A : Finset (Fin n), if a ∈ A then ∑ k ∈ A, (c A / (A.card : ℝ)) * g k else 0 := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun A _ ↦ ?_
      by_cases ha : a ∈ A
      · simp [ha, ite_mul, Finset.sum_ite_mem]
      · simp [ha]
    rw [hsplit i (fun u ↦ f (u, j) - f (i, j)), hsplit j (fun v ↦ f (i, v) - f (i, j)),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    by_cases hi : i ∈ A <;> by_cases hj : j ∈ A <;> simp [hi, hj]
  rw [hQ1, hQ2, ← Finset.sum_sub_distrib]
  refine Finset.sum_nonpos fun A _ ↦ ?_
  by_cases hi : i ∈ A <;> by_cases hj : j ∈ A
  · simp only [hi, hj, and_self, ↓reduceIte]
    have hcard : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨i, hi⟩).ne'
    have hdiag : -c A * f (i, j) = ∑ _k ∈ A, (c A / (A.card : ℝ)) * (-f (i, j)) := by
      simp only [Finset.sum_const, nsmul_eq_mul]; field_simp [hcard]
    rw [hdiag, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_nonpos fun k _ ↦ ?_
    have htri : f (i, j) - f (i, k) - f (k, j) ≤ 0 := by
      linarith [gipMeetingTail_triangle hc hr i k j]
    rw [show (c A / (A.card : ℝ)) * (-f (i, j)) -
        ((c A / (A.card : ℝ)) * (f (k, j) - f (i, j)) +
         (c A / (A.card : ℝ)) * (f (i, k) - f (i, j))) =
        (c A / (A.card : ℝ)) * (f (i, j) - f (i, k) - f (k, j)) by ring]
    exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg (hc A) (Nat.cast_nonneg _)) htri
  · simp [hi, hj]
  · simp [hi, hj]
  · simp [hi, hj]

private lemma dist_le_one_cases {n : ℕ} {x y : Equiv.Perm (Fin n)} (h : transpositionDist x y ≤ 1) :
    x = y ∨ ∃ i j : Fin n, i ≠ j ∧ y = x * Equiv.swap i j := by
  have hsl : swapLength (x⁻¹ * y) ≤ 1 := by
    exact_mod_cast (show (swapLength (x⁻¹ * y) : ℝ) ≤ 1 from h)
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hsl with h0 | h1
  · exact Or.inl (eq_of_inv_mul_eq_one (swapLength_eq_zero_iff.mp h0))
  · obtain ⟨l, hlen, hl, hp⟩ := swapLength_spec (x⁻¹ * y)
    rw [h1] at hlen
    obtain ⟨s, rfl⟩ : ∃ s, l = [s] := by
      cases l with
      | nil => simp at hlen
      | cons a t =>
        simp only [List.length_cons] at hlen
        obtain rfl : t = [] := List.length_eq_zero_iff.mp (by omega)
        exact ⟨a, rfl⟩
    obtain ⟨i, j, hij, rfl⟩ := hl s (by simp)
    exact Or.inr ⟨i, j, hij, eq_mul_of_inv_mul_eq (by simpa using hp.symm)⟩

private lemma dist_le_one_of_exp_ne_zero {n : ℕ} {c : Finset (Fin n) → ℝ} (hc : ∀ A, 0 ≤ c A)
    {s : ℝ} (hs : 0 ≤ s) {x₀ : Equiv.Perm (Fin n)} {i₀ j₀ : Fin n} (hij₀ : i₀ ≠ j₀)
    {q : Equiv.Perm (Fin n) × Equiv.Perm (Fin n)}
    (hq0 : NormedSpace.exp (s • gipCoupledGenerator c) (x₀, x₀ * Equiv.swap i₀ j₀) q ≠ 0) :
    transpositionDist q.1 q.2 ≤ 1 := by
  by_contra hlt
  have h1 : transpositionDist x₀ (x₀ * Equiv.swap i₀ j₀) < transpositionDist q.1 q.2 := by
    rw [transpositionDist_mul_swap x₀ hij₀]; exact lt_of_not_ge hlt
  exact hq0 (gipCoupledExp_dist_le hc hs h1)

/-- Geometric contraction of the Generalized Interchange Process semigroup $P_t = e^{t L}$ at
rate $1 - \max_{i, j} \mathbb{P}_{i, j}(T_{\mathrm{meet}} > t)$. -/
theorem gipExp_hasGeometricContraction {n : ℕ} {c : Finset (Fin n) → ℝ} (hc : ∀ A, 0 ≤ c A)
    {t : ℝ} (ht : 0 ≤ t) :
    @HasGeometricContraction (Equiv.Perm (Fin n)) _ (transpositionMetricSpace n)
      (NormedSpace.exp (t • gipGenerator c)) (1 - gipWorstMeetingTail c t) := by
  let _ := transpositionMetricSpace n
  let Pt := NormedSpace.exp (t • gipGenerator c)
  have hPt := Matrix.isStochasticMatrix_exp_smul (isMarkovGenerator_gipGenerator hc) ht
  refine (@hasGeometricContraction_iff_forall_dirac _ _ (transpositionMetricSpace n) Pt hPt _).mpr
    (fun x y ↦ (@hasGeometricContraction_iff_forall_dirac _ _ (transpositionMetricSpace n)
      Pt hPt _).mp (@hasGeometricContraction_of_isGeneratingSet _ _ (transpositionMetricSpace n) Pt
      hPt (gipGenSet n) (isGeneratingSet_gipGenSet n) (1 - gipWorstMeetingTail c t) ?_) x y)
  rintro x₀ y₀ ⟨i₀, j₀, hij₀, hy₀⟩
  dsimp only at hy₀
  subst hy₀
  let Q_coup := gipCoupledGenerator c
  let Q_pair := gipCoalescingPairGen c
  have hQc := isMarkovGenerator_gipCoupledGenerator hc
  let indNe : Fin n × Fin n → ℝ := fun p ↦ if p.1 ≠ p.2 then 1 else 0
  let vDeriv (r : ℝ) (q : Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) : ℝ := by
    classical
    exact if h : ∃ i j : Fin n, i ≠ j ∧ q.2 = q.1 * Equiv.swap i j then
      (Q_pair *ᵥ (fun p : Fin n × Fin n ↦ gipMeetingTail c p.1 p.2 r))
        (h.choose, h.choose_spec.choose)
    else 0
  let Φ (s : ℝ) : ℝ :=
    (NormedSpace.exp (s • Q_coup) *ᵥ gipPairObservable c (t - s)) (x₀, x₀ * Equiv.swap i₀ j₀)
  have hderiv (s : ℝ) : HasDerivAt Φ
      (∑ q : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
        NormedSpace.exp (s • Q_coup) (x₀, x₀ * Equiv.swap i₀ j₀) q *
          ((Q_coup *ᵥ gipPairObservable c (t - s)) q - vDeriv (t - s) q)) s := by
    have hterm (q : Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) :
        HasDerivAt (fun u ↦ NormedSpace.exp (u • Q_coup) (x₀, x₀ * Equiv.swap i₀ j₀) q *
            gipPairObservable c (t - u) q)
          ((NormedSpace.exp (s • Q_coup) * Q_coup) (x₀, x₀ * Equiv.swap i₀ j₀) q *
            gipPairObservable c (t - s) q -
          NormedSpace.exp (s • Q_coup) (x₀, x₀ * Equiv.swap i₀ j₀) q * vDeriv (t - s) q) s := by
      have h1 := hasDerivAt_exp_smul_apply Q_coup s (x₀, x₀ * Equiv.swap i₀ j₀) q
      have h2 : HasDerivAt (fun u : ℝ ↦ gipPairObservable c (t - u) q) (-vDeriv (t - s) q) s := by
        classical
        dsimp only [vDeriv]
        by_cases hq : ∃ i j : Fin n, i ≠ j ∧ q.2 = q.1 * Equiv.swap i j
        · rw [dite_eq_left hq]
          have hfn : (fun u : ℝ ↦ gipPairObservable c (t - u) q) =
              fun u ↦ gipMeetingTail c hq.choose hq.choose_spec.choose (t - u) :=
            funext fun u ↦ by rw [gipPairObservable, dite_eq_left hq]
          rw [hfn]
          have htail : HasDerivAt
              (fun r : ℝ ↦ gipMeetingTail c hq.choose hq.choose_spec.choose r)
              ((Q_pair *ᵥ fun p : Fin n × Fin n ↦ gipMeetingTail c p.1 p.2 (t - s))
                (hq.choose, hq.choose_spec.choose)) (t - s) := by
            have hsum : HasDerivAt (fun r : ℝ ↦ ∑ p : Fin n × Fin n,
                NormedSpace.exp (r • Q_pair) (hq.choose, hq.choose_spec.choose) p * indNe p)
                (∑ p : Fin n × Fin n, (Q_pair * NormedSpace.exp ((t - s) • Q_pair))
                  (hq.choose, hq.choose_spec.choose) p * indNe p) (t - s) :=
              (HasDerivAt.sum fun p (_ : p ∈ Finset.univ) ↦
                (hasDerivAt_exp_smul_left_apply Q_pair (t - s)
                  (hq.choose, hq.choose_spec.choose) p).mul_const (indNe p)).congr_of_eventuallyEq
                (Filter.Eventually.of_forall fun r ↦ by simp [Finset.sum_apply])
            refine hsum.congr_deriv ?_
            change ((Q_pair * NormedSpace.exp ((t - s) • Q_pair)) *ᵥ indNe) _ =
              (Q_pair *ᵥ (NormedSpace.exp ((t - s) • Q_pair) *ᵥ indNe)) _
            rw [Matrix.mulVec_mulVec]
          exact (htail.comp s ((hasDerivAt_id s).const_sub t)).congr_deriv (by ring)
        · rw [dite_eq_right hq]
          have hfn : (fun u : ℝ ↦ gipPairObservable c (t - u) q) = fun _ ↦ 0 :=
            funext fun u ↦ by rw [gipPairObservable, dite_eq_right hq]
          rw [hfn, neg_zero]; exact hasDerivAt_const s 0
      exact (h1.mul h2).congr_deriv (by ring)
    have hsum : HasDerivAt Φ
        (∑ q : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
          ((NormedSpace.exp (s • Q_coup) * Q_coup) (x₀, x₀ * Equiv.swap i₀ j₀) q *
              gipPairObservable c (t - s) q -
            NormedSpace.exp (s • Q_coup) (x₀, x₀ * Equiv.swap i₀ j₀) q *
              vDeriv (t - s) q)) s :=
      (HasDerivAt.sum fun q (_ : q ∈ Finset.univ) ↦ hterm q).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun u ↦ by simp [Φ, Matrix.mulVec, dotProduct])
    refine hsum.congr_deriv ?_
    simp only [Finset.sum_sub_distrib, mul_sub]; congr 1
    change ((NormedSpace.exp (s • Q_coup) * Q_coup) *ᵥ gipPairObservable c (t - s))
        (x₀, x₀ * Equiv.swap i₀ j₀) =
      (NormedSpace.exp (s • Q_coup) *ᵥ (Q_coup *ᵥ gipPairObservable c (t - s)))
        (x₀, x₀ * Equiv.swap i₀ j₀)
    rw [Matrix.mulVec_mulVec]
  have hanti : AntitoneOn Φ (Set.Icc 0 t) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t)
      (fun s _ ↦ (hderiv s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hderiv s).hasDerivWithinAt) fun s hs ↦ ?_
    have hs0 : 0 ≤ s := (interior_subset hs).1
    have hst : s ≤ t := (interior_subset hs).2
    have hexp := Matrix.isStochasticMatrix_exp_smul hQc hs0
    refine Finset.sum_nonpos fun q _ ↦ ?_
    by_cases hq0 : NormedSpace.exp (s • Q_coup) (x₀, x₀ * Equiv.swap i₀ j₀) q = 0
    · rw [hq0, zero_mul]
    · refine mul_nonpos_of_nonneg_of_nonpos (hexp.nonneg (x₀, x₀ * Equiv.swap i₀ j₀) q) ?_
      rcases dist_le_one_cases (dist_le_one_of_exp_ne_zero hc hs0 hij₀ hq0) with hqeq | hex
      · have hno : ¬ ∃ i j : Fin n, i ≠ j ∧ q.2 = q.1 * Equiv.swap i j := by
          rintro ⟨i, j, hij, heq⟩; rw [← hqeq] at heq
          have hsw : Equiv.swap i j = 1 := mul_left_cancel (heq.symm.trans (mul_one q.1).symm)
          exact hij (by simpa [Equiv.swap_apply_left] using
            (congrArg (fun σ : Equiv.Perm (Fin n) ↦ σ i) hsw).symm)
        have hv0 : vDeriv (t - s) q = 0 := by classical exact dite_eq_right hno
        have hQc0 : (Q_coup *ᵥ gipPairObservable c (t - s)) q = 0 := by
          rcases q with ⟨q1, q2⟩; dsimp only at hqeq; subst hqeq
          rw [gipCoupledGenerator_mulVec_apply]
          exact Finset.sum_eq_zero fun A _ ↦ mul_eq_zero_of_right _
            (Finset.sum_eq_zero fun σ _ ↦ by simp [gipPairObservable_self])
        rw [hv0, hQc0, sub_zero]
      · have hv_eq : vDeriv (t - s) q =
            (Q_pair *ᵥ (fun p : Fin n × Fin n ↦ gipMeetingTail c p.1 p.2 (t - s)))
              (hex.choose, hex.choose_spec.choose) := by classical exact dite_eq_left hex
        have hspec := hex.choose_spec.choose_spec
        rcases q with ⟨q1, q2⟩; dsimp only at hspec; rw [hv_eq]
        suffices ∀ u v : Fin n, u ≠ v → q2 = q1 * Equiv.swap u v →
            (Q_coup *ᵥ gipPairObservable c (t - s)) (q1, q2) -
              (Q_pair *ᵥ fun p : Fin n × Fin n ↦ gipMeetingTail c p.1 p.2 (t - s)) (u, v) ≤ 0 from
          this hex.choose hex.choose_spec.choose hspec.1 hspec.2
        intro u v huv hq2; rw [hq2]
        exact gipCoupled_sub_coalescing_le_zero hc (sub_nonneg.mpr hst) q1 huv
  have hPhi_le := hanti (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht
  have hPhi0 : Φ 0 = gipMeetingTail c i₀ j₀ t := by simp [Φ, gipPairObservable_swap]
  have hPhi_t : Φ t = ∑ q : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
      NormedSpace.exp (t • Q_coup) (x₀, x₀ * Equiv.swap i₀ j₀) q * transpositionDist q.1 q.2 := by
    simp only [Φ, sub_self, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    by_cases hq0 : NormedSpace.exp (t • Q_coup) (x₀, x₀ * Equiv.swap i₀ j₀) q = 0
    · simp [hq0]
    · congr 1
      rcases dist_le_one_cases (dist_le_one_of_exp_ne_zero hc ht hij₀ hq0) with
          hqeq | ⟨a, b, hab, hqeq⟩
      · rcases q with ⟨q1, q2⟩; dsimp only at hqeq; subst hqeq
        simp [gipPairObservable_self, transpositionDist_def, swapLength_one]
      · rcases q with ⟨q1, q2⟩; dsimp only at hqeq
        rw [hqeq, gipPairObservable_swap, transpositionDist_mul_swap _ hab]
        simp only [gipMeetingTail_def, Matrix.mulVec, dotProduct, zero_smul, NormedSpace.exp_zero,
          Matrix.one_apply]
        rw [Fintype.sum_eq_single (a, b) (fun x hx ↦ by simp [hx.symm])]; simp [hab]
  have hw_le : wassersteinDist (Pt x₀) (Pt (x₀ * Equiv.swap i₀ j₀)) ≤ Φ t := by
    refine (wassersteinDist_le_of_isCouplingMatrix (isProbDist_row hPt _) (isProbDist_row hPt _)
      (gipCoupledExp_isCoupling hc ht x₀ (x₀ * Equiv.swap i₀ j₀))).trans_eq ?_
    rw [hPhi_t, Fintype.sum_prod_type]; rfl
  have htail_le : gipMeetingTail c i₀ j₀ t ≤ gipWorstMeetingTail c t := by
    rw [gipWorstMeetingTail_def, dite_eq_left i₀.pos]
    exact Finset.le_sup' (fun p : Fin n × Fin n ↦ gipMeetingTail c p.1 p.2 t)
      (Finset.mem_univ (i₀, j₀))
  have hdist1 : dist x₀ (x₀ * Equiv.swap i₀ j₀) = 1 := transpositionDist_mul_swap x₀ hij₀
  rw [hdist1, mul_one, sub_sub_cancel]
  exact hw_le.trans (hPhi_le.trans (hPhi0 ▸ htail_le))

/-- **Entropic contraction for the Generalized Interchange Process**: for any hypergraph weights
$c : \mathcal{P}([n]) \to [0, \infty)$, every $t \ge 0$, and every distribution $\mu$ on
$\mathfrak{S}_n$,
$$H(\mu e^{t L} \mid \pi) \le H(\mu \mid \pi) \max_{i, j \in [n]}
\mathbb{P}_{i, j}(T_{\mathrm{meet}} > t).$$ -/
theorem gipExp_hasEntropicContraction {n : ℕ} {c : Finset (Fin n) → ℝ} (hc : ∀ A, 0 ≤ c A)
    {t : ℝ} (ht : 0 ≤ t) :
    HasEntropicContraction (NormedSpace.exp (t • gipGenerator c)) (gipUniformDist n)
      (1 - gipWorstMeetingTail c t) := by
  let _ := transpositionMetricSpace n
  have hrev_t : IsReversibleMeasure (NormedSpace.exp (t • gipGenerator c)) (gipUniformDist n) :=
    (isReversibleMeasure_gipGenerator c).exp_smul t
  have hadj : adjointMatrix (NormedSpace.exp (t • gipGenerator c)) (gipUniformDist n) =
      NormedSpace.exp (t • gipGenerator c) := by
    ext x y; rw [adjointMatrix_apply]
    have hπx : gipUniformDist n x ≠ 0 := (gipUniformDist_pos n x).ne'
    have hxy := hrev_t x y; field_simp [hπx]; linarith [hxy]
  have hSec : HasNonnegSectionalCurvature
      (adjointMatrix (NormedSpace.exp (t • gipGenerator c)) (gipUniformDist n)) := by
    rw [hadj]; exact gipExp_hasNonnegSectionalCurvature hc ht
  exact hasEntropicContraction_exp_smul (isMarkovGenerator_gipGenerator hc)
    (gipUniformDist_vecMul_gipGenerator c) (isProbDist_gipUniformDist n) (gipUniformDist_pos n)
    ht hSec (gipExp_hasGeometricContraction hc ht)

/-- Direct relative-entropy decay inequality for the Generalized Interchange Process. -/
theorem relEntropy_vecMul_gipExp_le {n : ℕ} {c : Finset (Fin n) → ℝ} (hc : ∀ A, 0 ≤ c A)
    {t : ℝ} (ht : 0 ≤ t) {μ : Equiv.Perm (Fin n) → ℝ} (hμ : IsProbDist μ) :
    relEntropy (μ ᵥ* NormedSpace.exp (t • gipGenerator c)) (gipUniformDist n) ≤
      gipWorstMeetingTail c t * relEntropy μ (gipUniformDist n) := by
  simpa [sub_sub_cancel] using gipExp_hasEntropicContraction hc ht μ hμ

/-- Hypergraph weights `c(A) = 2` on adjacent edges `{i, i + 1}` of `{0, ..., n - 1}`. -/
def gipSegmentRates (n : ℕ) (A : Finset (Fin n)) : ℝ :=
  if ∃ i : Fin n, ∃ h : i.1 + 1 < n, A = {i, ⟨i.1 + 1, h⟩} then 2 else 0

lemma gipSegmentRates_nonneg (n : ℕ) (A : Finset (Fin n)) : 0 ≤ gipSegmentRates n A := by
  rw [gipSegmentRates]; split_ifs <;> norm_num

/-- On the segment, distinct vertices $i \ne j$ have single-particle conductance `1` when
adjacent and `0` otherwise. -/
theorem gipConductance_gipSegmentRates {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    gipConductance (gipSegmentRates n) i j =
      if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then 1 else 0 := by
  rw [gipConductance_def]
  have hterm (A : Finset (Fin n)) :
      (if i ∈ A ∧ j ∈ A then gipSegmentRates n A / (A.card : ℝ) else 0) =
        if A = {i, j} ∧ (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) then 1 else 0 := by
    rw [gipSegmentRates]; by_cases hmem : i ∈ A ∧ j ∈ A
    · rw [ite_eq_left hmem]
      by_cases hex : ∃ k : Fin n, ∃ h : k.1 + 1 < n, A = {k, ⟨k.1 + 1, h⟩}
      · obtain ⟨k, hk, rfl⟩ := hex
        have hkne : k ≠ ⟨k.1 + 1, hk⟩ := fun h ↦ by
          have := congrArg Fin.val h; dsimp at this; omega
        have hcard : ({k, (⟨k.1 + 1, hk⟩ : Fin n)} : Finset (Fin n)).card = 2 :=
          Finset.card_pair hkne
        have hsub : {i, j} ⊆ ({k, (⟨k.1 + 1, hk⟩ : Fin n)} : Finset (Fin n)) := fun x hx ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> tauto
        have heq : ({k, (⟨k.1 + 1, hk⟩ : Fin n)} : Finset (Fin n)) = {i, j} :=
          (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hij, hcard])).symm
        have hadj : i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem.1 with rfl | rfl <;> rcases hmem.2 with rfl | rfl <;>
            first | exact absurd rfl hij | (left; rfl) | (right; rfl)
        rw [ite_eq_left ⟨k, hk, rfl⟩, hcard, ite_eq_left ⟨heq, hadj⟩]; norm_num
      · rw [ite_eq_right hex, zero_div, ite_eq_right]; rintro ⟨rfl, hadj⟩
        rcases hadj with h | h
        · exact hex ⟨i, h ▸ j.isLt, by ext x; simp [Fin.ext_iff, h]⟩
        · exact hex ⟨j, h ▸ i.isLt, by ext x; simp [Fin.ext_iff, h, or_comm]⟩
    · rw [ite_eq_right hmem, ite_eq_right]; rintro ⟨rfl, -⟩
      exact hmem ⟨Finset.mem_insert_self i {j},
        Finset.mem_insert_of_mem (Finset.mem_singleton_self j)⟩
  simp_rw [hterm]; by_cases hadj : i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 <;> simp [hadj]

/-- Hypergraph weights `4 / (n (n - 1))` on 2-element subsets, giving Random Transpositions on
the complete graph $K_n$. -/
noncomputable def gipCompleteRates (n : ℕ) (A : Finset (Fin n)) : ℝ :=
  if A.card = 2 then 4 / ((n : ℝ) * ((n : ℝ) - 1)) else 0

lemma gipCompleteRates_nonneg (n : ℕ) (A : Finset (Fin n)) : 0 ≤ gipCompleteRates n A := by
  rw [gipCompleteRates]; split_ifs
  · rcases n with _ | _ | k
    · norm_num
    · norm_num
    · have h1 : (1 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by norm_cast; omega
      exact div_nonneg (by norm_num) (mul_nonneg (by positivity) (by linarith))
  · exact le_rfl

/-- Single-particle conductance on $K_n$ between distinct vertices equals `2 / (n * (n - 1))`. -/
theorem gipConductance_gipCompleteRates {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    gipConductance (gipCompleteRates n) i j = 2 / ((n : ℝ) * ((n : ℝ) - 1)) := by
  rw [gipConductance_def]
  have hterm (A : Finset (Fin n)) :
      (if i ∈ A ∧ j ∈ A then gipCompleteRates n A / (A.card : ℝ) else 0) =
        if A = {i, j} then 2 / ((n : ℝ) * ((n : ℝ) - 1)) else 0 := by
    rw [gipCompleteRates]; by_cases hmem : i ∈ A ∧ j ∈ A
    · rw [ite_eq_left hmem]; by_cases hcard : A.card = 2
      · have hsub : {i, j} ⊆ A := fun x hx ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> tauto
        have heq : A = {i, j} :=
          (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hij, hcard])).symm
        rw [ite_eq_left hcard, hcard, ite_eq_left heq]; ring
      · rw [ite_eq_right hcard, zero_div, ite_eq_right]
        rintro rfl; exact hcard (Finset.card_pair hij)
    · rw [ite_eq_right hmem, ite_eq_right]; rintro rfl
      exact hmem ⟨Finset.mem_insert_self i {j},
        Finset.mem_insert_of_mem (Finset.mem_singleton_self j)⟩
  simp_rw [hterm]; simp

private lemma exp_smul_mulVec_of_eigenvector {S : Type*} [Fintype S] [DecidableEq S]
    {Q : Matrix S S ℝ} {v : S → ℝ} {lam : ℝ} (hv : Q *ᵥ v = lam • v) (t : ℝ) :
    NormedSpace.exp (t • Q) *ᵥ v = Real.exp (lam * t) • v := by
  have hpow (k : ℕ) : ((t • Q) ^ k) *ᵥ v = (lam * t) ^ k • v := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, Matrix.smul_mulVec, hv,
        smul_smul, smul_smul, pow_succ']; congr 1; ring
  have hs1 := (hasSum_exp_smul_mulVec Q t v).congr_fun fun k ↦ by rw [hpow k, smul_smul]
  have hs2 : HasSum (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹ * (lam * t) ^ k) • v)
      (Real.exp (lam * t) • v) := by
    have hsc := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (lam * t)).smul_const v
    rw [← Real.exp_eq_exp_ℝ] at hsc; exact hsc.congr_fun fun k ↦ by simp [smul_eq_mul, mul_comm]
  exact hs1.unique hs2

/-- Exact exponential relative-entropy decay (`MLSI`) for Random Transpositions on $K_n$
($n \ge 2$): $H(\mu e^{t L} \mid \pi) \le e^{-\frac{4 t}{n (n - 1)}} H(\mu \mid \pi)$. -/
theorem gipComplete_hasEntropicContraction_exp {n : ℕ} (hn : 2 ≤ n) (t : ℝ)
    {μ : Equiv.Perm (Fin n) → ℝ} (hμ : IsProbDist μ) (ht : 0 ≤ t) :
    relEntropy (μ ᵥ* NormedSpace.exp (t • gipGenerator (gipCompleteRates n)))
      (gipUniformDist n) ≤
      Real.exp (-((4 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))) * t) *
        relEntropy μ (gipUniformDist n) := by
  let indNe : Fin n × Fin n → ℝ := fun p ↦ if p.1 ≠ p.2 then 1 else 0
  let lam : ℝ := -((4 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)))
  have heig : gipCoalescingPairGen (gipCompleteRates n) *ᵥ indNe = lam • indNe := by
    ext ⟨i, j⟩; rw [gipCoalescingPairGen_mulVec_apply]
    by_cases hij : i = j
    · subst hij; simp [indNe]
    · rw [ite_eq_right hij, Pi.smul_apply, smul_eq_mul]
      have h1 : ∑ u : Fin n, gipConductance (gipCompleteRates n) i u *
          (indNe (u, j) - indNe (i, j)) = -(2 / ((n : ℝ) * ((n : ℝ) - 1))) := by
        have hpt (u : Fin n) : gipConductance (gipCompleteRates n) i u *
            (indNe (u, j) - indNe (i, j)) =
            if u = j then -(2 / ((n : ℝ) * ((n : ℝ) - 1))) else 0 := by
          by_cases hu : u = j <;> simp [hu, indNe, hij, gipConductance_gipCompleteRates]
        simp_rw [hpt]; simp
      have h2 : ∑ v : Fin n, gipConductance (gipCompleteRates n) j v *
          (indNe (i, v) - indNe (i, j)) = -(2 / ((n : ℝ) * ((n : ℝ) - 1))) := by
        have hpt (v : Fin n) : gipConductance (gipCompleteRates n) j v *
            (indNe (i, v) - indNe (i, j)) =
            if v = i then -(2 / ((n : ℝ) * ((n : ℝ) - 1))) else 0 := by
          by_cases hv : v = i
          · subst hv; simp [indNe, hij, Ne.symm hij, gipConductance_gipCompleteRates]
          · simp [hv, Ne.symm hv, indNe, hij]
        simp_rw [hpt]; simp
      rw [h1, h2]; simp [indNe, hij, lam]; ring
  have htail (i j : Fin n) : gipMeetingTail (gipCompleteRates n) i j t =
      Real.exp (lam * t) * indNe (i, j) := by
    rw [gipMeetingTail_def, exp_smul_mulVec_of_eigenvector heig t, Pi.smul_apply, smul_eq_mul]
  have hworst : gipWorstMeetingTail (gipCompleteRates n) t = Real.exp (lam * t) := by
    have hn0 : 0 < n := by omega
    rw [gipWorstMeetingTail_def, dite_eq_left hn0]
    refine le_antisymm (Finset.sup'_le _ _ fun p _ ↦ ?_) ?_
    · rw [htail p.1 p.2]; by_cases hp : p.1 = p.2 <;> simp [indNe, hp, (Real.exp_pos _).le]
    · have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
      have hle := Finset.le_sup' (fun p : Fin n × Fin n ↦
        gipMeetingTail (gipCompleteRates n) p.1 p.2 t)
        (Finset.mem_univ ((⟨0, by omega⟩ : Fin n), (⟨1, by omega⟩ : Fin n)))
      dsimp only at hle; rw [htail] at hle
      dsimp only [indNe] at hle; rw [ite_eq_left h01, mul_one] at hle; exact hle
  have hmain := relEntropy_vecMul_gipExp_le (gipCompleteRates_nonneg n) ht hμ
  rw [hworst] at hmain; exact hmain

end GIPCoupling

end Papers.arxiv_2401_17148
