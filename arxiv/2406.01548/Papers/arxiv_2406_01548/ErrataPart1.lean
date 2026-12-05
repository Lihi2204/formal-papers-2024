module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sadek Belamfedel Alaoui, Adnane Saoud, "How
   to discretize continuous state-action spaces in Q-learning: A symbolic control approach",
   arXiv:2406.01548 (v1), https://arxiv.org/abs/2406.01548. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_01548.Preliminaries
public import Mathlib.Analysis.Real.Sqrt

/-!
# Source Statement Discrepancies and Sharp Counterexamples (Part 1, arXiv:2406.01548v1)

Formal verification of Discrepancies 1–3 in `main.tex`
(`arXiv:2406.01548v1`), together with shared box-cell symbolic abstraction operators,
counterexamples on canonical Mathlib carriers, and proofs of the sharp repaired theorems under
standard Lean axioms:

1. **Box-cell symbolic abstraction infrastructure** (`boxCell`, `boxMidpoint`, `symmReachBall`,
   `symmTrans`, `symmEnabled`, `symmUpperReward`, `symmLowerReward`, `symmUpperQIter`,
   `symmLowerQIter`): cell-based symbolic abstraction API used across Discrepancies 1–4.
2. **Discrepancy 1**: `erratum1_lemma1_counterexample`,
   `erratum1_lemma1_repaired_finite`, `erratum1_lemma1_repaired_hausdorff`.
3. **Discrepancy 2**: `erratum2_thm4_counterexample`,
   `erratum2_eq21_step1_counterexample`, `erratum2_thm4_repaired`.
4. **Discrepancy 3**: `erratum3_thm3_counterexample`,
   `erratum3_thm3_repaired_lower`, `erratum3_thm3_repaired_upper`, `erratum3_thm3_repaired`.
-/

@[expose] public section
noncomputable section

open scoped BigOperators Topology

namespace Papers.arxiv_2406_01548

/-! ### Coordinate Box Cells and Symbolic Abstraction Operators -/

section SymbolicAbstraction

/-- Closed coordinate box $\prod_{i=1}^n [c_i, d_i]$ in `Fin n → ℝ`. -/
def boxCell {n : ℕ} (c d : Fin n → ℝ) : Set (Fin n → ℝ) := Set.univ.pi fun i ↦ Set.Icc (c i) (d i)
/-- Definitional unfolding of `boxCell`. -/
theorem boxCell_def {n : ℕ} (c d : Fin n → ℝ) :
    boxCell c d = Set.univ.pi fun i ↦ Set.Icc (c i) (d i) := rfl
/-- Membership characterization for `boxCell c d`. -/
@[simp, grind =] theorem mem_boxCell_iff {n : ℕ} {c d x : Fin n → ℝ} :
    x ∈ boxCell c d ↔ ∀ i, c i ≤ x i ∧ x i ≤ d i := by
  simp only [boxCell_def, Set.mem_univ_pi, Set.mem_Icc]
/-- A coordinate box `boxCell c d` is compact in `Fin n → ℝ`. -/
theorem isCompact_boxCell {n : ℕ} (c d : Fin n → ℝ) : IsCompact (boxCell c d) :=
  isCompact_univ_pi fun _ ↦ isCompact_Icc
/-- A coordinate box `boxCell c d` is nonempty whenever `c i ≤ d i` for all `i`. -/
theorem boxCell_nonempty {n : ℕ} {c d : Fin n → ℝ} (hcd : ∀ i, c i ≤ d i) :
    (boxCell c d).Nonempty := ⟨c, mem_boxCell_iff.mpr fun i ↦ ⟨le_rfl, hcd i⟩⟩

/-- Coordinatewise midpoint of a bounded nonempty subset `s ⊆ Fin n → ℝ`. -/
def boxMidpoint {n : ℕ} (s : Set (Fin n → ℝ)) : Fin n → ℝ :=
  fun i ↦ (sInf ((fun x : Fin n → ℝ ↦ x i) '' s) + sSup ((fun x : Fin n → ℝ ↦ x i) '' s)) / 2
/-- Definitional unfolding of `boxMidpoint`. -/
theorem boxMidpoint_def {n : ℕ} (s : Set (Fin n → ℝ)) : boxMidpoint s = fun i ↦
    (sInf ((fun x : Fin n → ℝ ↦ x i) '' s) + sSup ((fun x : Fin n → ℝ ↦ x i) '' s)) / 2 := rfl
/-- Coordinatewise evaluation of `boxMidpoint` on a nonempty coordinate box `boxCell c d`. -/
@[simp, grind =] theorem boxMidpoint_boxCell {n : ℕ} {c d : Fin n → ℝ} (hcd : ∀ i, c i ≤ d i) :
    boxMidpoint (boxCell c d) = fun i ↦ (c i + d i) / 2 := by
  ext i
  have himg : (fun x : Fin n → ℝ ↦ x i) '' boxCell c d = Set.Icc (c i) (d i) := by
    ext y; refine ⟨?_, fun hy ↦ ⟨Function.update c i y, mem_boxCell_iff.mpr fun j ↦ ?_, by simp⟩⟩
    · rintro ⟨x, hx, rfl⟩; exact (mem_boxCell_iff.mp hx) i
    · by_cases hij : j = i
      · subst hij; simpa using hy
      · simp [hij, hcd j]
  rw [boxMidpoint_def]; dsimp only; rw [himg, csInf_Icc (hcd i), csSup_Icc (hcd i)]

/-- Norm equals coordinate absolute value in `Fin 1 → ℝ`. -/
theorem norm_fin1_eq_abs (x : Fin 1 → ℝ) : ‖x‖ = |x 0| :=
  le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun i ↦ by fin_cases i; simp)
    (by simpa using norm_le_pi_norm x 0)

/-- Reachable over-approximation ball around `f (boxMidpoint s) (boxMidpoint a)`. -/
def symmReachBall {n m : ℕ} (f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)) (Lfξ Lfv η μ : ℝ)
    (s : Set (Fin n → ℝ)) (a : Set (Fin m → ℝ)) : Set (Fin n → ℝ) :=
  Metric.closedBall (f (boxMidpoint s) (boxMidpoint a)) (Lfξ * η + Lfv * μ)
/-- Definitional unfolding of `symmReachBall`. -/
theorem symmReachBall_def {n m : ℕ} (f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (Lfξ Lfv η μ : ℝ) (s : Set (Fin n → ℝ)) (a : Set (Fin m → ℝ)) :
    symmReachBall f Lfξ Lfv η μ s a =
      Metric.closedBall (f (boxMidpoint s) (boxMidpoint a)) (Lfξ * η + Lfv * μ) := rfl
/-- Membership characterization for `symmReachBall`. -/
@[simp, grind =] theorem mem_symmReachBall_iff {n m : ℕ}
    {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {Lfξ Lfv η μ : ℝ} {s : Set (Fin n → ℝ)}
    {a : Set (Fin m → ℝ)} {y : Fin n → ℝ} : y ∈ symmReachBall f Lfξ Lfv η μ s a ↔
      ‖y - f (boxMidpoint s) (boxMidpoint a)‖ ≤ Lfξ * η + Lfv * μ := by
  rw [symmReachBall_def, Metric.mem_closedBall, dist_eq_norm]

/-- Nondeterministic symbolic transition relation: successor cells intersecting `symmReachBall`. -/
def symmTrans {n m : ℕ} (S_D : Set (Set (Fin n → ℝ)))
    (f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)) (Lfξ Lfv η μ : ℝ) (s : Set (Fin n → ℝ))
    (a : Set (Fin m → ℝ)) : Set (Set (Fin n → ℝ)) :=
  {s' ∈ S_D | (s' ∩ symmReachBall f Lfξ Lfv η μ s a).Nonempty}
/-- Definitional unfolding of `symmTrans`. -/
theorem symmTrans_def {n m : ℕ} (S_D : Set (Set (Fin n → ℝ)))
    (f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)) (Lfξ Lfv η μ : ℝ) (s : Set (Fin n → ℝ))
    (a : Set (Fin m → ℝ)) : symmTrans S_D f Lfξ Lfv η μ s a =
    {s' ∈ S_D | (s' ∩ symmReachBall f Lfξ Lfv η μ s a).Nonempty} := rfl
/-- Membership characterization for `symmTrans`. -/
@[simp, grind =] theorem mem_symmTrans_iff {n m : ℕ} {S_D : Set (Set (Fin n → ℝ))}
    {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {Lfξ Lfv η μ : ℝ} {s s' : Set (Fin n → ℝ)}
    {a : Set (Fin m → ℝ)} : s' ∈ symmTrans S_D f Lfξ Lfv η μ s a ↔
      s' ∈ S_D ∧ (s' ∩ symmReachBall f Lfξ Lfv η μ s a).Nonempty := Iff.rfl

/-- Symbolic enabled actions at cell `s`: cells `a ∈ A_D` with `symmReachBall ... s a ⊆ S`. -/
def symmEnabled {n m : ℕ} (S : Set (Fin n → ℝ)) (A_D : Set (Set (Fin m → ℝ)))
    (f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)) (Lfξ Lfv η μ : ℝ) (s : Set (Fin n → ℝ)) :
    Set (Set (Fin m → ℝ)) := {a ∈ A_D | symmReachBall f Lfξ Lfv η μ s a ⊆ S}
/-- Definitional unfolding of `symmEnabled`. -/
theorem symmEnabled_def {n m : ℕ} (S : Set (Fin n → ℝ)) (A_D : Set (Set (Fin m → ℝ)))
    (f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)) (Lfξ Lfv η μ : ℝ) (s : Set (Fin n → ℝ)) :
    symmEnabled S A_D f Lfξ Lfv η μ s = {a ∈ A_D | symmReachBall f Lfξ Lfv η μ s a ⊆ S} := rfl
/-- Membership characterization for `symmEnabled`. -/
@[simp, grind =] theorem mem_symmEnabled_iff {n m : ℕ} {S : Set (Fin n → ℝ)}
    {A_D : Set (Set (Fin m → ℝ))} {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {Lfξ Lfv η μ : ℝ} {s : Set (Fin n → ℝ)} {a : Set (Fin m → ℝ)} :
    a ∈ symmEnabled S A_D f Lfξ Lfv η μ s ↔ a ∈ A_D ∧ symmReachBall f Lfξ Lfv η μ s a ⊆ S := Iff.rfl

/-- Maximal stage reward over continuous state-action pairs `(ξ, v) ∈ s ×ˢ a`. -/
def symmUpperReward {n m : ℕ} (g : (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (s : Set (Fin n → ℝ)) (a : Set (Fin m → ℝ)) : ℝ :=
  sSup ((fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ g p.1 p.2) '' (s ×ˢ a))
/-- Definitional unfolding of `symmUpperReward`. -/
theorem symmUpperReward_def {n m : ℕ} (g : (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (s : Set (Fin n → ℝ)) (a : Set (Fin m → ℝ)) : symmUpperReward g s a =
    sSup ((fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ g p.1 p.2) '' (s ×ˢ a)) := rfl

/-- Minimal stage reward over continuous state-action pairs `(ξ, v) ∈ s ×ˢ a`. -/
def symmLowerReward {n m : ℕ} (g : (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (s : Set (Fin n → ℝ)) (a : Set (Fin m → ℝ)) : ℝ :=
  sInf ((fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ g p.1 p.2) '' (s ×ˢ a))
/-- Definitional unfolding of `symmLowerReward`. -/
theorem symmLowerReward_def {n m : ℕ} (g : (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (s : Set (Fin n → ℝ)) (a : Set (Fin m → ℝ)) : symmLowerReward g s a =
    sInf ((fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ g p.1 p.2) '' (s ×ˢ a)) := rfl

/-- Optimistic (upper) symbolic Q-value iteration over state-action cell collections. -/
def symmUpperQIter {n m : ℕ} (S : Set (Fin n → ℝ)) (S_D : Set (Set (Fin n → ℝ)))
    (A_D : Set (Set (Fin m → ℝ))) (f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ) → ℝ) (Lfξ Lfv η μ γ : ℝ)
    (q₀ : Set (Fin n → ℝ) → Set (Fin m → ℝ) → ℝ) : ℕ → Set (Fin n → ℝ) → Set (Fin m → ℝ) → ℝ
  | 0 => q₀
  | k + 1 => fun s a ↦ symmUpperReward g s a + γ * sSup ((fun s' ↦ sSup ((fun a' ↦
      symmUpperQIter S S_D A_D f g Lfξ Lfv η μ γ q₀ k s' a') ''
      symmEnabled S A_D f Lfξ Lfv η μ s')) '' symmTrans S_D f Lfξ Lfv η μ s a)
/-- Base step of `symmUpperQIter` at `k = 0`. -/
@[simp, grind =] theorem symmUpperQIter_zero {n m : ℕ} (S : Set (Fin n → ℝ))
    (S_D : Set (Set (Fin n → ℝ))) (A_D : Set (Set (Fin m → ℝ)))
    (f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)) (g : (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (Lfξ Lfv η μ γ : ℝ) (q₀ : Set (Fin n → ℝ) → Set (Fin m → ℝ) → ℝ) :
    symmUpperQIter S S_D A_D f g Lfξ Lfv η μ γ q₀ 0 = q₀ := rfl
/-- Recursive step of `symmUpperQIter` at `k + 1`. -/
@[simp, grind =] theorem symmUpperQIter_succ {n m : ℕ} (S : Set (Fin n → ℝ))
    (S_D : Set (Set (Fin n → ℝ))) (A_D : Set (Set (Fin m → ℝ)))
    (f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)) (g : (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (Lfξ Lfv η μ γ : ℝ) (q₀ : Set (Fin n → ℝ) → Set (Fin m → ℝ) → ℝ) (k : ℕ)
    (s : Set (Fin n → ℝ)) (a : Set (Fin m → ℝ)) :
    symmUpperQIter S S_D A_D f g Lfξ Lfv η μ γ q₀ (k + 1) s a =
      symmUpperReward g s a + γ * sSup ((fun s' ↦ sSup ((fun a' ↦
        symmUpperQIter S S_D A_D f g Lfξ Lfv η μ γ q₀ k s' a') ''
        symmEnabled S A_D f Lfξ Lfv η μ s')) '' symmTrans S_D f Lfξ Lfv η μ s a) := rfl

/-- Pessimistic (lower) symbolic Q-value iteration over state-action cell collections. -/
def symmLowerQIter {n m : ℕ} (S : Set (Fin n → ℝ)) (S_D : Set (Set (Fin n → ℝ)))
    (A_D : Set (Set (Fin m → ℝ))) (f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ) → ℝ) (Lfξ Lfv η μ γ : ℝ)
    (q₀ : Set (Fin n → ℝ) → Set (Fin m → ℝ) → ℝ) : ℕ → Set (Fin n → ℝ) → Set (Fin m → ℝ) → ℝ
  | 0 => q₀
  | k + 1 => fun s a ↦ symmLowerReward g s a + γ * sInf ((fun s' ↦ sSup ((fun a' ↦
      symmLowerQIter S S_D A_D f g Lfξ Lfv η μ γ q₀ k s' a') ''
      symmEnabled S A_D f Lfξ Lfv η μ s')) '' symmTrans S_D f Lfξ Lfv η μ s a)
/-- Base step of `symmLowerQIter` at `k = 0`. -/
@[simp, grind =] theorem symmLowerQIter_zero {n m : ℕ} (S : Set (Fin n → ℝ))
    (S_D : Set (Set (Fin n → ℝ))) (A_D : Set (Set (Fin m → ℝ)))
    (f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)) (g : (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (Lfξ Lfv η μ γ : ℝ) (q₀ : Set (Fin n → ℝ) → Set (Fin m → ℝ) → ℝ) :
    symmLowerQIter S S_D A_D f g Lfξ Lfv η μ γ q₀ 0 = q₀ := rfl
/-- Recursive step of `symmLowerQIter` at `k + 1`. -/
@[simp, grind =] theorem symmLowerQIter_succ {n m : ℕ} (S : Set (Fin n → ℝ))
    (S_D : Set (Set (Fin n → ℝ))) (A_D : Set (Set (Fin m → ℝ)))
    (f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)) (g : (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (Lfξ Lfv η μ γ : ℝ) (q₀ : Set (Fin n → ℝ) → Set (Fin m → ℝ) → ℝ) (k : ℕ)
    (s : Set (Fin n → ℝ)) (a : Set (Fin m → ℝ)) :
    symmLowerQIter S S_D A_D f g Lfξ Lfv η μ γ q₀ (k + 1) s a =
      symmLowerReward g s a + γ * sInf ((fun s' ↦ sSup ((fun a' ↦
        symmLowerQIter S S_D A_D f g Lfξ Lfv η μ γ q₀ k s' a') ''
        symmEnabled S A_D f Lfξ Lfv η μ s')) '' symmTrans S_D f Lfξ Lfv η μ s a) := rfl

/-- Upper bound for `h x` over a finite set `T`. -/
theorem le_sSup_finite_image {α : Type*} {T : Set α} (hT : T.Finite) {h : α → ℝ} {x : α}
    (hx : x ∈ T) : h x ≤ sSup (h '' T) := le_csSup (hT.image h).bddAbove ⟨x, hx, rfl⟩
/-- Lower bound `sInf (h '' T) ≤ h x` over a finite set `T`. -/
theorem sInf_finite_image_le {α : Type*} {T : Set α} (hT : T.Finite) {h : α → ℝ} {x : α}
    (hx : x ∈ T) : sInf (h '' T) ≤ h x := csInf_le (hT.image h).bddBelow ⟨x, hx, rfl⟩
/-- Attainment of `sSup` on a finite nonempty set. -/
theorem exists_mem_finite_sSup_eq {α : Type*} {T : Set α} (hT : T.Finite)
    (hne : T.Nonempty) (h : α → ℝ) : ∃ x ∈ T, sSup (h '' T) = h x := by
  classical
  obtain ⟨x, hx, hm⟩ := hT.toFinset.exists_max_image h (hT.toFinset_nonempty.mpr hne)
  rw [hT.mem_toFinset] at hx
  refine ⟨x, hx, le_antisymm (csSup_le (hne.image h) ?_) (le_sSup_finite_image hT hx)⟩
  rintro _ ⟨y, hy, rfl⟩; exact hm y (hT.mem_toFinset.mpr hy)
/-- Attainment of `sInf` on a finite nonempty set. -/
theorem exists_mem_finite_sInf_eq {α : Type*} {T : Set α} (hT : T.Finite)
    (hne : T.Nonempty) (h : α → ℝ) : ∃ x ∈ T, sInf (h '' T) = h x := by
  classical
  obtain ⟨x, hx, hm⟩ := hT.toFinset.exists_min_image h (hT.toFinset_nonempty.mpr hne)
  rw [hT.mem_toFinset] at hx
  refine ⟨x, hx, le_antisymm (sInf_finite_image_le hT hx) (le_csInf (hne.image h) ?_)⟩
  rintro _ ⟨y, hy, rfl⟩; exact hm y (hT.mem_toFinset.mpr hy)

/-- Attainment witness for the one-step optimistic symbolic Bellman update. -/
theorem symmUpperStep_eq {n m : ℕ} {S : Set (Fin n → ℝ)} {S_D : Set (Set (Fin n → ℝ))}
    {A_D : Set (Set (Fin m → ℝ))} {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → (Fin m → ℝ) → ℝ} {Lfξ Lfv η μ γ : ℝ}
    {q₀ : Set (Fin n → ℝ) → Set (Fin m → ℝ) → ℝ} (hS : S_D.Finite) (hA : A_D.Finite)
    (hneA : ∀ s' ∈ S_D, (symmEnabled S A_D f Lfξ Lfv η μ s').Nonempty)
    {s : Set (Fin n → ℝ)} {a : Set (Fin m → ℝ)}
    (htr : (symmTrans S_D f Lfξ Lfv η μ s a).Nonempty) (k : ℕ) :
    ∃ s' ∈ symmTrans S_D f Lfξ Lfv η μ s a, ∃ a' ∈ symmEnabled S A_D f Lfξ Lfv η μ s',
      symmUpperQIter S S_D A_D f g Lfξ Lfv η μ γ q₀ (k + 1) s a =
        symmUpperReward g s a + γ * symmUpperQIter S S_D A_D f g Lfξ Lfv η μ γ q₀ k s' a' := by
  obtain ⟨s', hs'_tr, hs'_eq⟩ := exists_mem_finite_sSup_eq (hS.sep _) htr
    (fun s'' ↦ sSup ((fun a'' ↦ symmUpperQIter S S_D A_D f g Lfξ Lfv η μ γ q₀ k s'' a'') ''
      symmEnabled S A_D f Lfξ Lfv η μ s''))
  obtain ⟨a', ha', ha'_eq⟩ := exists_mem_finite_sSup_eq (hA.sep _) (hneA s' hs'_tr.1)
    (fun a'' ↦ symmUpperQIter S S_D A_D f g Lfξ Lfv η μ γ q₀ k s' a'')
  refine ⟨s', hs'_tr, a', ha', ?_⟩; rw [symmUpperQIter_succ]
  change symmUpperReward g s a + γ * sSup ((fun s'' ↦ sSup ((fun a'' ↦
      symmUpperQIter S S_D A_D f g Lfξ Lfv η μ γ q₀ k s'' a'') ''
      symmEnabled S A_D f Lfξ Lfv η μ s'')) '' {s'' ∈ S_D |
        (s'' ∩ symmReachBall f Lfξ Lfv η μ s a).Nonempty}) = _
  rw [hs'_eq]; exact congrArg (symmUpperReward g s a + γ * ·) ha'_eq

/-- Attainment witness for the one-step pessimistic symbolic Bellman infimum. -/
theorem symmLowerInf_eq {n m : ℕ} {S : Set (Fin n → ℝ)} {S_D : Set (Set (Fin n → ℝ))}
    {A_D : Set (Set (Fin m → ℝ))} {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → (Fin m → ℝ) → ℝ} {Lfξ Lfv η μ γ : ℝ}
    {q₀ : Set (Fin n → ℝ) → Set (Fin m → ℝ) → ℝ} (hS : S_D.Finite)
    {s : Set (Fin n → ℝ)} {a : Set (Fin m → ℝ)}
    (htr : (symmTrans S_D f Lfξ Lfv η μ s a).Nonempty) (k : ℕ) :
    ∃ s_ ∈ symmTrans S_D f Lfξ Lfv η μ s a,
      symmLowerQIter S S_D A_D f g Lfξ Lfv η μ γ q₀ (k + 1) s a =
        symmLowerReward g s a + γ * sSup ((fun a'' ↦
          symmLowerQIter S S_D A_D f g Lfξ Lfv η μ γ q₀ k s_ a'') ''
          symmEnabled S A_D f Lfξ Lfv η μ s_) := by
  obtain ⟨s_, hs__tr, hs__eq⟩ := exists_mem_finite_sInf_eq (hS.sep _) htr
    (fun s'' ↦ sSup ((fun a'' ↦ symmLowerQIter S S_D A_D f g Lfξ Lfv η μ γ q₀ k s'' a'') ''
      symmEnabled S A_D f Lfξ Lfv η μ s''))
  refine ⟨s_, hs__tr, ?_⟩; rw [symmLowerQIter_succ]
  change symmLowerReward g s a + γ * sInf ((fun s'' ↦ sSup ((fun a'' ↦
      symmLowerQIter S S_D A_D f g Lfξ Lfv η μ γ q₀ k s'' a'') ''
      symmEnabled S A_D f Lfξ Lfv η μ s'')) '' {s'' ∈ S_D |
        (s'' ∩ symmReachBall f Lfξ Lfv η μ s a).Nonempty}) = _
  rw [hs__eq]

end SymbolicAbstraction

/-! ### Discrepancy 1: All-Pairs Input Lipschitz Claim vs. Finite / Hausdorff Repairs -/

section Discrepancy1

/-- Counterexample to the un-repaired all-pairs input Lipschitz inequality on `[0, 1]`. -/
theorem erratum1_lemma1_counterexample :
    let S : Set (Fin 1 → ℝ) := boxCell (fun _ ↦ 0) (fun _ ↦ 1)
    let A : Set (Fin 1 → ℝ) := boxCell (fun _ ↦ 0) (fun _ ↦ 1)
    let f : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun _ _ ↦ 0
    let A_adm : (Fin 1 → ℝ) → Set (Fin 1 → ℝ) := enabledInputs S A f
    IsCompact S ∧ IsCompact A ∧ IsDynamicsLipschitz S A_adm f 0 0 ∧
      (∀ ξ ∈ S, (A_adm ξ).Nonempty ∧ IsCompact (A_adm ξ)) ∧
      ¬ ∃ LA : ℝ, 0 < LA ∧ ∀ ξ ∈ S, ∀ ξ' ∈ S, ξ ≠ ξ' →
        ∀ v ∈ A_adm ξ, ∀ v' ∈ A_adm ξ', ‖v - v'‖ ≤ LA * ‖ξ - ξ'‖ := by
  intro S A f A_adm
  have hAdm_eq : ∀ ξ ∈ S, A_adm ξ = A := fun ξ _ ↦ by
    ext v; simp only [A_adm, mem_enabledInputs_iff, and_iff_left_iff_imp]
    intro _; exact mem_boxCell_iff.mpr fun _ ↦ ⟨le_rfl, zero_le_one⟩
  refine ⟨isCompact_boxCell _ _, isCompact_boxCell _ _,
    ⟨le_rfl, le_rfl, fun _ _ _ _ _ _ _ _ ↦ by simp [f]⟩, fun ξ hξ ↦ by
      rw [hAdm_eq ξ hξ]; exact ⟨boxCell_nonempty fun _ ↦ zero_le_one, isCompact_boxCell _ _⟩,
    fun ⟨LA, _, hLA⟩ ↦ not_all_pairs_input_lipschitz_unitInterval
      ⟨LA, fun ξ hξ ξ' hξ' hne v hv v' hv' ↦
        hLA ξ (mem_boxCell_iff.mpr fun i ↦ Set.mem_univ_pi.mp hξ i)
          ξ' (mem_boxCell_iff.mpr fun i ↦ Set.mem_univ_pi.mp hξ' i) hne
          v ((hAdm_eq ξ (mem_boxCell_iff.mpr fun i ↦ Set.mem_univ_pi.mp hξ i)).symm ▸
            mem_boxCell_iff.mpr fun i ↦ Set.mem_univ_pi.mp hv i)
          v' ((hAdm_eq ξ' (mem_boxCell_iff.mpr fun i ↦ Set.mem_univ_pi.mp hξ' i)).symm ▸
            mem_boxCell_iff.mpr fun i ↦ Set.mem_univ_pi.mp hv' i)⟩⟩

/-- First sharp repair for the input-Lipschitz property on finite state spaces `S`. -/
theorem erratum1_lemma1_repaired_finite {n m : ℕ} {S : Set (Fin n → ℝ)}
    {A : Set (Fin m → ℝ)} {A_adm : (Fin n → ℝ) → Set (Fin m → ℝ)}
    (hS : S.Finite) (hA : IsCompact A) (hsub : ∀ ξ ∈ S, A_adm ξ ⊆ A) :
    ∃ LA : ℝ, 0 < LA ∧ ∀ ξ ∈ S, ∀ ξ' ∈ S, ξ ≠ ξ' →
      ∀ v ∈ A_adm ξ, ∀ v' ∈ A_adm ξ', ‖v - v'‖ ≤ LA * ‖ξ - ξ'‖ := by
  obtain ⟨LA, _, hbound⟩ := exists_input_lipschitz_of_finite hS hA hsub
  exact ⟨max LA 1, by positivity, fun ξ hξ ξ' hξ' hne v hv v' hv' ↦
    (hbound ξ hξ ξ' hξ' hne v hv v' hv').trans
      (mul_le_mul_of_nonneg_right (le_max_left LA 1) (norm_nonneg _))⟩

/-- Second sharp repair for continuous state spaces via `IsAdmissibleHausdorffLipschitz`. -/
theorem erratum1_lemma1_repaired_hausdorff {n m : ℕ} {S : Set (Fin n → ℝ)}
    {A : Set (Fin m → ℝ)} {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {g q₀ : (Fin n → ℝ) → (Fin m → ℝ) → ℝ} {γ Lfξ Lfv Lgξ Lgv Lξ₀ Lv₀ : ℝ}
    (hγ : 0 ≤ γ) (_ : IsCompact A) (hneA : A.Nonempty) (hinv : ∀ ξ ∈ S, ∀ v ∈ A, f ξ v ∈ S)
    (hf : IsDynamicsLipschitz S (enabledInputs S A f) f Lfξ Lfv)
    (hg : IsRewardLipschitz S (enabledInputs S A f) g Lgξ Lgv)
    (hq₀ : IsQInitLipschitz S (enabledInputs S A f) q₀ Lξ₀ Lv₀) :
    IsAdmissibleHausdorffLipschitz S (enabledInputs S A f) 0 ∧
      ∀ k : ℕ, ∀ ξ ∈ S, ∀ ξ' ∈ S, ∀ v ∈ enabledInputs S A f ξ, ∀ v' ∈ enabledInputs S A f ξ',
        |contQIter f g (enabledInputs S A f) γ q₀ k ξ v -
            contQIter f g (enabledInputs S A f) γ q₀ k ξ' v'| ≤
          contQLipState γ Lfξ Lfv 0 Lgξ Lgv Lξ₀ Lv₀ k * ‖ξ - ξ'‖ +
            contQLipAction γ Lfξ Lfv 0 Lgξ Lgv Lξ₀ Lv₀ k * ‖v - v'‖ := by
  have hadm := isAdmissibleHausdorffLipschitz_enabledInputs_of_invariant S A f hinv
  have hne : ∀ ξ ∈ S, (enabledInputs S A f ξ).Nonempty := fun ξ hξ ↦ by
    obtain ⟨v₀, hv₀⟩ := hneA; exact ⟨v₀, hv₀, hinv ξ hξ v₀ hv₀⟩
  have hcomp : ∀ ξ ∈ S, IsCompact (enabledInputs S A f ξ) := fun ξ hξ ↦ by
    have heq : enabledInputs S A f ξ = A := by
      ext v; simp only [mem_enabledInputs_iff, and_iff_left_iff_imp]; exact hinv ξ hξ v
    rwa [heq]
  exact ⟨hadm, fun k ξ hξ ξ' hξ' v hv v' hv' ↦ contQIter_lipschitz (g := g) (q₀ := q₀) hγ
    (fun _ _ _ hmem ↦ (mem_enabledInputs_iff.mp hmem).2) hne hcomp hf hadm hg hq₀ k hξ hξ' hv hv'⟩

end Discrepancy1

/-! ### Discrepancy 2: Unconditional Continuous Q-Lipschitz and Step-1 Counterexamples -/

section Discrepancy2

private abbrev e2State : Set (Fin 1 → ℝ) := boxCell (fun _ ↦ 0) (fun _ ↦ 1)
private abbrev e2Dyn (ξ v : Fin 1 → ℝ) : Fin 1 → ℝ := fun _ ↦ ξ 0 + (v 0) ^ 2
private abbrev e2Rew (ξ v : Fin 1 → ℝ) : ℝ := ξ 0 + v 0
private abbrev e2Adm : (Fin 1 → ℝ) → Set (Fin 1 → ℝ) := enabledInputs e2State e2State e2Dyn

private lemma e2_sys_props : IsDynamicsLipschitz e2State e2Adm e2Dyn 1 2 ∧
    IsRewardLipschitz e2State e2Adm e2Rew 1 1 ∧
    (∀ ξ ∈ e2State, e2Adm ξ = boxCell (fun _ ↦ 0) (fun _ ↦ Real.sqrt (1 - ξ 0))) := by
  refine ⟨⟨zero_le_one, by norm_num, fun ξ _ ξ' _ v hv v' hv' ↦ ?_⟩,
    ⟨zero_le_one, zero_le_one, fun ξ _ ξ' _ v _ v' _ ↦ ?_⟩, fun ξ hξ ↦ ?_⟩
  · have hvA := (mem_boxCell_iff.mp hv.1) 0; have hv'A := (mem_boxCell_iff.mp hv'.1) 0
    have hξ0 : |ξ 0 - ξ' 0| ≤ ‖ξ - ξ'‖ := by simpa using norm_le_pi_norm (ξ - ξ') 0
    have hv0 : |v 0 - v' 0| ≤ ‖v - v'‖ := by simpa using norm_le_pi_norm (v - v') 0
    rw [norm_fin1_eq_abs (e2Dyn ξ v - e2Dyn ξ' v')]
    change |(ξ 0 + (v 0) ^ 2) - (ξ' 0 + (v' 0) ^ 2)| ≤ 1 * ‖ξ - ξ'‖ + 2 * ‖v - v'‖
    have habs : |(ξ 0 - ξ' 0) + (v 0 + v' 0) * (v 0 - v' 0)| ≤
        |ξ 0 - ξ' 0| + |v 0 + v' 0| * |v 0 - v' 0| := by
      simpa [abs_mul] using abs_add_le (ξ 0 - ξ' 0) ((v 0 + v' 0) * (v 0 - v' 0))
    have hmul := mul_le_mul (abs_le.mpr ⟨by linarith, by linarith⟩ : |v 0 + v' 0| ≤ 2)
      hv0 (abs_nonneg _) zero_le_two
    rw [show (ξ 0 + (v 0) ^ 2) - (ξ' 0 + (v' 0) ^ 2) =
      (ξ 0 - ξ' 0) + (v 0 + v' 0) * (v 0 - v' 0) by ring]; linarith
  · have hξ0 : |ξ 0 - ξ' 0| ≤ ‖ξ - ξ'‖ := by simpa using norm_le_pi_norm (ξ - ξ') 0
    have hv0 : |v 0 - v' 0| ≤ ‖v - v'‖ := by simpa using norm_le_pi_norm (v - v') 0
    change |(ξ 0 + v 0) - (ξ' 0 + v' 0)| ≤ 1 * ‖ξ - ξ'‖ + 1 * ‖v - v'‖
    have habs := abs_add_le (ξ 0 - ξ' 0) (v 0 - v' 0)
    rw [show (ξ 0 + v 0) - (ξ' 0 + v' 0) = (ξ 0 - ξ' 0) + (v 0 - v' 0) by ring]; linarith
  · have hξ0 := (mem_boxCell_iff.mp hξ) 0; ext v
    rw [e2Adm, mem_enabledInputs_iff, mem_boxCell_iff, mem_boxCell_iff, mem_boxCell_iff,
      Fin.forall_fin_one, Fin.forall_fin_one, Fin.forall_fin_one]
    refine ⟨fun ⟨⟨hv0, _⟩, ⟨_, hfx1⟩⟩ ↦
      ⟨hv0, (Real.le_sqrt hv0 (by linarith)).mpr (by linarith [e2Dyn])⟩, fun ⟨hv0, hvrt⟩ ↦ ?_⟩
    have hvsq : (v 0) ^ 2 ≤ 1 - ξ 0 := (Real.le_sqrt hv0 (by linarith)).mp hvrt
    exact ⟨⟨hv0, by nlinarith⟩, ⟨by dsimp [e2Dyn]; nlinarith, by dsimp [e2Dyn]; linarith⟩⟩

/-- Counterexample to unconditional global Lipschitz continuity of `contQIter` on `[0, 1]`. -/
theorem erratum2_thm4_counterexample :
    let S : Set (Fin 1 → ℝ) := boxCell (fun _ ↦ 0) (fun _ ↦ 1)
    let A : Set (Fin 1 → ℝ) := boxCell (fun _ ↦ 0) (fun _ ↦ 1)
    let f : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun ξ v _ ↦ ξ 0 + (v 0) ^ 2
    let A_adm : (Fin 1 → ℝ) → Set (Fin 1 → ℝ) := enabledInputs S A f
    let g : (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ := fun ξ v ↦ ξ 0 + v 0
    let q₀ : (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ := fun _ _ ↦ 0; let γ : ℝ := 1 / 2
    IsCompact S ∧ IsCompact A ∧ IsDynamicsLipschitz S A_adm f 1 2 ∧
      IsRewardLipschitz S A_adm g 1 1 ∧ IsQInitLipschitz S A_adm q₀ 0 0 ∧
      (∀ ξ ∈ S, (A_adm ξ).Nonempty ∧ IsCompact (A_adm ξ)) ∧
      (∀ ξ ∈ S, contQIter f g A_adm γ q₀ 2 ξ 0 = 3 / 2 * ξ 0 + 1 / 2 * Real.sqrt (1 - ξ 0)) ∧
      ¬ ∃ Lξ2 Lv2 : ℝ, ∀ ξ ∈ S, ∀ ξ' ∈ S, ∀ v ∈ A_adm ξ, ∀ v' ∈ A_adm ξ',
        |contQIter f g A_adm γ q₀ 2 ξ v - contQIter f g A_adm γ q₀ 2 ξ' v'| ≤
          Lξ2 * ‖ξ - ξ'‖ + Lv2 * ‖v - v'‖ := by
  obtain ⟨hdyn, hrew, hadm_eq⟩ := e2_sys_props
  have hne_comp : ∀ ξ ∈ e2State, (e2Adm ξ).Nonempty ∧ IsCompact (e2Adm ξ) := fun ξ hξ ↦ by
    rw [hadm_eq ξ hξ]; exact ⟨boxCell_nonempty fun _ ↦ Real.sqrt_nonneg _, isCompact_boxCell _ _⟩
  have hq1 : ∀ x ∈ e2State, ∀ u ∈ e2Adm x,
      contQIter e2Dyn e2Rew e2Adm (1 / 2) (fun _ _ ↦ 0) 1 x u = x 0 + u 0 := by
    intro x _ u hu; obtain ⟨w, hw⟩ := (hne_comp (e2Dyn x u) hu.2).1
    have himg : (fun _ : Fin 1 → ℝ ↦ (0 : ℝ)) '' e2Adm (e2Dyn x u) = {0} := by
      ext y; simp only [Set.mem_image, Set.mem_singleton_iff]
      exact ⟨by rintro ⟨_, _, rfl⟩; rfl, fun hy ↦ ⟨w, hw, hy.symm⟩⟩
    rw [contQIter_succ]; simp [contQIter_zero, himg, e2Rew]
  have hq2 : ∀ ξ ∈ e2State, contQIter e2Dyn e2Rew e2Adm (1 / 2) (fun _ _ ↦ 0) 2 ξ 0 =
      3 / 2 * ξ 0 + 1 / 2 * Real.sqrt (1 - ξ 0) := by
    intro ξ hξ; have hf0 : e2Dyn ξ 0 = ξ := by ext i; fin_cases i; simp [e2Dyn]
    have hsup : sSup ((fun v' ↦ contQIter e2Dyn e2Rew e2Adm (1 / 2) (fun _ _ ↦ 0)
        1 (e2Dyn ξ 0) v') '' e2Adm (e2Dyn ξ 0)) = ξ 0 + Real.sqrt (1 - ξ 0) := by
      rw [hf0]; have hle : ∀ y ∈ (fun v' ↦ contQIter e2Dyn e2Rew e2Adm (1 / 2)
          (fun _ _ ↦ 0) 1 ξ v') '' e2Adm ξ, y ≤ ξ 0 + Real.sqrt (1 - ξ 0) := by
        rintro _ ⟨v', hv', rfl⟩; dsimp only; rw [hq1 ξ hξ v' hv']
        linarith [((mem_boxCell_iff.mp ((hadm_eq ξ hξ) ▸ hv')) 0).2]
      refine le_antisymm (csSup_le ((hne_comp ξ hξ).1.image _) hle) ?_
      let w : Fin 1 → ℝ := fun _ ↦ Real.sqrt (1 - ξ 0)
      have hw : w ∈ e2Adm ξ := by
        rw [hadm_eq ξ hξ, mem_boxCell_iff]; intro _; exact ⟨Real.sqrt_nonneg _, le_rfl⟩
      have hspec := le_csSup ⟨ξ 0 + Real.sqrt (1 - ξ 0), hle⟩ ⟨w, hw, rfl⟩
      dsimp only at hspec; rwa [hq1 ξ hξ w hw] at hspec
    rw [contQIter_succ, hsup]
    change (ξ 0 + (0 : ℝ)) + (1 / 2 : ℝ) * (ξ 0 + Real.sqrt (1 - ξ 0)) =
      3 / 2 * ξ 0 + 1 / 2 * Real.sqrt (1 - ξ 0); ring
  refine ⟨isCompact_boxCell _ _, isCompact_boxCell _ _, hdyn, hrew,
    isQInitLipschitz_zero e2State _, hne_comp, hq2, fun ⟨Lξ2, Lv2, hlip⟩ ↦ ?_⟩
  let c : ℝ := max Lξ2 0 + 3; have hc3 : 3 ≤ c := by linarith [le_max_right Lξ2 0]
  have hc_pos : 0 < c := by positivity
  let δ : ℝ := 1 / (4 * c ^ 2); have hδ_pos : 0 < δ := by positivity
  have hδ_le : δ ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
  let ξ : Fin 1 → ℝ := fun _ ↦ 1 - δ; let ξ' : Fin 1 → ℝ := fun _ ↦ 1
  have hξS : ξ ∈ e2State := mem_boxCell_iff.mpr fun _ ↦ ⟨by linarith, by linarith⟩
  have hξ'S : ξ' ∈ e2State := mem_boxCell_iff.mpr fun _ ↦ ⟨zero_le_one, le_rfl⟩
  have h0ξ : (0 : Fin 1 → ℝ) ∈ e2Adm ξ := by
    rw [hadm_eq ξ hξS, mem_boxCell_iff]; intro _; exact ⟨le_rfl, Real.sqrt_nonneg _⟩
  have h0ξ' : (0 : Fin 1 → ℝ) ∈ e2Adm ξ' := by
    rw [hadm_eq ξ' hξ'S, mem_boxCell_iff]; intro _; exact ⟨le_rfl, Real.sqrt_nonneg _⟩
  have hbound := hlip ξ hξS ξ' hξ'S 0 h0ξ 0 h0ξ'; rw [hq2 ξ hξS, hq2 ξ' hξ'S] at hbound
  have hsqrt : Real.sqrt (1 - ξ 0) = 1 / (2 * c) := by
    rw [show 1 - ξ 0 = (1 / (2 * c)) ^ 2 by simp only [ξ, δ]; field_simp; ring,
      Real.sqrt_sq (by positivity)]
  have hnorm_ξ : ‖ξ - ξ'‖ = δ := by
    rw [norm_fin1_eq_abs, Pi.sub_apply]; simp only [ξ, ξ']
    rw [show (1 - δ) - 1 = -δ by ring, abs_neg, abs_of_pos hδ_pos]
  rw [hsqrt, show 1 - ξ' 0 = 0 by simp [ξ'], Real.sqrt_zero, hnorm_ξ,
    sub_self, norm_zero, mul_zero, add_zero] at hbound
  have hdiff : 3 / 2 * ξ 0 + 1 / 2 * (1 / (2 * c)) - 3 / 2 * ξ' 0 =
      (2 * c - 3) / (8 * c ^ 2) := by simp only [ξ, ξ', δ]; field_simp; ring
  rw [hdiff, abs_of_pos (div_pos (by linarith) (by positivity))] at hbound
  have hLξ2 : Lξ2 ≤ c - 3 := by linarith [le_max_left Lξ2 0]
  have hrhs : Lξ2 * δ + Lv2 * 0 ≤ (2 * c - 6) / (8 * c ^ 2) := by
    rw [mul_zero, add_zero]; refine (mul_le_mul_of_nonneg_right hLξ2 hδ_pos.le).trans_eq ?_
    simp only [δ]; field_simp; ring
  have hmul8 := mul_le_mul_of_nonneg_right (hbound.trans hrhs) (by positivity : (0 : ℝ) ≤ 8 * c ^ 2)
  have hden : (8 * c ^ 2) ≠ 0 := by positivity
  rw [div_mul_cancel₀ _ hden, div_mul_cancel₀ _ hden] at hmul8; linarith

/-- Step-1 counterexample showing why `Lξ^(1) = Lgξ` fails when `q₀` depends on `v` (`Lv₀ = 1`)
and `LA > 0`: `|q^(1)(1, 0) - q^(1)(0, 0)| = 1/2 = Lgξ + γ * Lv₀ * LA * Lfξ`. -/
theorem erratum2_eq21_step1_counterexample :
    let S : Set (Fin 1 → ℝ) := boxCell (fun _ ↦ 0) (fun _ ↦ 1)
    let A : Set (Fin 1 → ℝ) := boxCell (fun _ ↦ 0) (fun _ ↦ 1)
    let f : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun ξ _ ↦ ξ
    let A_adm : (Fin 1 → ℝ) → Set (Fin 1 → ℝ) := fun ξ ↦ boxCell (fun _ ↦ 0) (fun _ ↦ ξ 0)
    let g : (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ := fun _ _ ↦ 0
    let q₀ : (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ := fun _ v ↦ v 0; let γ : ℝ := 1 / 2
    IsDynamicsLipschitz S A_adm f 1 0 ∧ IsAdmissibleHausdorffLipschitz S A_adm 1 ∧
      IsRewardLipschitz S A_adm g 0 0 ∧ IsQInitLipschitz S A_adm q₀ 0 1 ∧
      (∀ ξ ∈ S, ∀ ξ' ∈ S, ∀ v ∈ A, q₀ ξ v = q₀ ξ' v) ∧
      |contQIter f g A_adm γ q₀ 1 (fun _ ↦ 1) 0 -
          contQIter f g A_adm γ q₀ 1 (fun _ ↦ 0) 0| = 1 / 2 ∧
      contQLipState γ 1 0 1 0 0 0 1 1 = 1 / 2 := by
  intro S A f A_adm g q₀ γ
  have hadm : IsAdmissibleHausdorffLipschitz S A_adm 1 := ⟨zero_le_one, fun ξ _ ξ' hξ' v hv ↦ by
    have hξ'0 := (mem_boxCell_iff.mp hξ') 0; have hv0 := (mem_boxCell_iff.mp hv) 0
    let v' : Fin 1 → ℝ := fun _ ↦ min (v 0) (ξ' 0)
    refine ⟨v', mem_boxCell_iff.mpr fun _ ↦ ⟨le_min hv0.1 hξ'0.1, min_le_right _ _⟩, ?_⟩
    rw [one_mul, norm_fin1_eq_abs, Pi.sub_apply]
    have hξ0 : |ξ 0 - ξ' 0| ≤ ‖ξ - ξ'‖ := by simpa using norm_le_pi_norm (ξ - ξ') 0
    by_cases hle : v 0 ≤ ξ' 0
    · simp [v', min_eq_left hle, norm_nonneg]
    · push Not at hle; rw [show v' 0 = ξ' 0 from min_eq_right hle.le, abs_of_pos (sub_pos.mpr hle)]
      linarith [(le_abs_self (ξ 0 - ξ' 0)).trans hξ0, hv0.2]⟩
  have h1 : contQIter f g A_adm γ q₀ 1 (fun _ ↦ 1) 0 = 1 / 2 := by
    have himg : (fun v' ↦ q₀ (fun _ ↦ 1) v') '' A_adm (fun _ ↦ 1) = Set.Icc (0 : ℝ) 1 := by
      ext y; simp only [A_adm, q₀, Set.mem_image, mem_boxCell_iff, Fin.forall_fin_one, Set.mem_Icc]
      exact ⟨by rintro ⟨v', hv', rfl⟩; exact hv', fun hy ↦ ⟨fun _ ↦ y, hy, rfl⟩⟩
    rw [contQIter_succ]
    simp only [g, f, contQIter_zero, himg, csSup_Icc zero_le_one, zero_add, mul_one, γ]
  have h0 : contQIter f g A_adm γ q₀ 1 (fun _ ↦ 0) 0 = 0 := by
    have himg : (fun v' ↦ q₀ (fun _ ↦ 0) v') '' A_adm (fun _ ↦ 0) = {0} := by
      ext y; simp only [A_adm, q₀, Set.mem_image, mem_boxCell_iff, Fin.forall_fin_one,
        Set.mem_singleton_iff]
      refine ⟨by rintro ⟨v', ⟨h1, h2⟩, rfl⟩; linarith, fun hy ↦ ⟨0, ⟨le_rfl, le_rfl⟩, by simp [hy]⟩⟩
    rw [contQIter_succ]; simp only [g, f, contQIter_zero, himg, csSup_singleton, mul_zero, add_zero]
  refine ⟨⟨zero_le_one, le_rfl, fun ξ _ ξ' _ v _ v' _ ↦ by simp [f]⟩, hadm,
    ⟨le_rfl, le_rfl, fun _ _ _ _ _ _ _ _ ↦ by simp [g]⟩,
    ⟨le_rfl, zero_le_one, fun _ _ _ _ v _ v' _ ↦ by simpa [q₀] using norm_le_pi_norm (v - v') 0⟩,
    fun _ _ _ _ _ _ ↦ rfl, by rw [h1, h0, sub_zero, abs_of_pos (by norm_num)],
    by simp [contQLipState_succ, γ]⟩

/-- Sharp repaired continuous Q-iteration Lipschitz theorem under `IsAdmissibleHausdorffLipschitz`
and `IsQInitLipschitz`, reducing at `k = 1, Lξ₀ = 0` to `Lgξ + γ * Lv₀ * LA * Lfξ`. -/
theorem erratum2_thm4_repaired {n m : ℕ} {S : Set (Fin n → ℝ)}
    {A_adm : (Fin n → ℝ) → Set (Fin m → ℝ)} {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {g q₀ : (Fin n → ℝ) → (Fin m → ℝ) → ℝ} {γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ : ℝ}
    (hγ : 0 ≤ γ) (hinv : ∀ ξ ∈ S, ∀ v ∈ A_adm ξ, f ξ v ∈ S)
    (hne : ∀ ξ ∈ S, (A_adm ξ).Nonempty) (hcomp : ∀ ξ ∈ S, IsCompact (A_adm ξ))
    (hf : IsDynamicsLipschitz S A_adm f Lfξ Lfv) (hA : IsAdmissibleHausdorffLipschitz S A_adm LA)
    (hg : IsRewardLipschitz S A_adm g Lgξ Lgv) (hq₀ : IsQInitLipschitz S A_adm q₀ Lξ₀ Lv₀) :
    (∀ k : ℕ, ∀ ξ ∈ S, ∀ ξ' ∈ S, ∀ v ∈ A_adm ξ, ∀ v' ∈ A_adm ξ',
      |contQIter f g A_adm γ q₀ k ξ v - contQIter f g A_adm γ q₀ k ξ' v'| ≤
        contQLipState γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ k * ‖ξ - ξ'‖ +
          contQLipAction γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ k * ‖v - v'‖) ∧
      (Lξ₀ = 0 →
        contQLipState γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ 1 = Lgξ + γ * Lv₀ * LA * Lfξ ∧
        contQLipAction γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ 1 = Lgv + γ * Lv₀ * LA * Lfv) := by
  refine ⟨fun k ξ hξ ξ' hξ' v hv v' hv' ↦
      contQIter_lipschitz (g := g) (q₀ := q₀) hγ hinv hne hcomp hf hA hg hq₀ k hξ hξ' hv hv',
    fun h0 ↦ ?_⟩
  subst h0
  simp only [contQLipState_succ, contQLipAction_succ, contQLipState_zero, contQLipAction_zero]
  exact ⟨by ring, by ring⟩

end Discrepancy2

/-! ### Discrepancy 3: Upper Sandwich Bound in Symbolic Q-Iteration -/

section Discrepancy3

private abbrev e3A0 : Set (Fin 1 → ℝ) := boxCell (fun _ ↦ 0) (fun _ ↦ 1 / 2)
private abbrev e3A1 : Set (Fin 1 → ℝ) := boxCell (fun _ ↦ 1 / 2) (fun _ ↦ 1)
private abbrev e3Dyn (_ v : Fin 1 → ℝ) : Fin 1 → ℝ := fun _ ↦ 1 / 2 + 1 / 2 * (v 0) ^ 2
private abbrev e3Rew (_ v : Fin 1 → ℝ) : ℝ := max 0 (2 * v 0 - 1)
private abbrev e3Adm : (Fin 1 → ℝ) → Set (Fin 1 → ℝ) := enabledInputs e2State e2State e3Dyn

private lemma e3_sys_props : IsDynamicsLipschitz e2State (fun _ ↦ e2State) e3Dyn 0 1 ∧
    IsRewardLipschitz e2State (fun _ ↦ e2State) e3Rew 0 2 ∧
    (∀ ξ ∈ e2State, e3Adm ξ = e2State) := by
  refine ⟨⟨le_rfl, zero_le_one, fun _ _ _ _ v hv v' hv' ↦ ?_⟩,
    ⟨le_rfl, by norm_num, fun _ _ _ _ v _ v' _ ↦ ?_⟩, fun ξ _ ↦ ?_⟩
  · have hvA := (mem_boxCell_iff.mp hv) 0; have hv'A := (mem_boxCell_iff.mp hv') 0
    have hv0 : |v 0 - v' 0| ≤ ‖v - v'‖ := by simpa using norm_le_pi_norm (v - v') 0
    rw [norm_fin1_eq_abs (e3Dyn 0 v - e3Dyn 0 v')]
    change |(1 / 2 + 1 / 2 * (v 0) ^ 2) - (1 / 2 + 1 / 2 * (v' 0) ^ 2)| ≤ 0 * ‖_‖ + 1 * ‖v - v'‖
    rw [show (1 / 2 + 1 / 2 * (v 0) ^ 2) - (1 / 2 + 1 / 2 * (v' 0) ^ 2) =
      1 / 2 * (v 0 + v' 0) * (v 0 - v' 0) by ring, abs_mul, abs_mul, abs_of_pos (by norm_num)]
    have hmul := mul_le_mul_of_nonneg_right
      (abs_le.mpr ⟨by linarith, by linarith⟩ : |v 0 + v' 0| ≤ 2) (abs_nonneg (v 0 - v' 0))
    linarith
  · have hv0 : |v 0 - v' 0| ≤ ‖v - v'‖ := by simpa using norm_le_pi_norm (v - v') 0
    change |max 0 (2 * v 0 - 1) - max 0 (2 * v' 0 - 1)| ≤ 0 * ‖_‖ + 2 * ‖v - v'‖
    have hlip : |max (0 : ℝ) (2 * v 0 - 1) - max (0 : ℝ) (2 * v' 0 - 1)| ≤
        |(2 * v 0 - 1) - (2 * v' 0 - 1)| := by
      rcases le_total (2 * v 0 - 1) 0 with h1 | h1 <;>
        rcases le_total (2 * v' 0 - 1) 0 with h2 | h2
      · rw [max_eq_left h1, max_eq_left h2, sub_self, abs_zero]; exact abs_nonneg _
      · rw [max_eq_left h1, max_eq_right h2, zero_sub, abs_neg, abs_of_nonneg h2]
        exact le_trans (by linarith) (neg_le_abs _)
      · rw [max_eq_right h1, max_eq_left h2, sub_zero, abs_of_nonneg h1]
        exact le_trans (by linarith) (le_abs_self _)
      · rw [max_eq_right h1, max_eq_right h2]
    rw [show (2 * v 0 - 1) - (2 * v' 0 - 1) = 2 * (v 0 - v' 0) by ring,
      abs_mul, show |(2 : ℝ)| = 2 by norm_num] at hlip
    linarith
  · ext v; rw [e3Adm, mem_enabledInputs_iff, mem_boxCell_iff, Fin.forall_fin_one]
    exact and_iff_left_of_imp fun ⟨_, _⟩ ↦ mem_boxCell_iff.mpr fun _ ↦
      ⟨by dsimp [e3Dyn]; positivity, by dsimp [e3Dyn]; nlinarith⟩

/-- Counterexample showing that `q^(k)(ξ, v) ≤ q̄^(k)(s, a)` fails without enabled-action cover
compatibility on `S = [0, 1], A = [0, 1]`. -/
theorem erratum3_thm3_counterexample :
    let S : Set (Fin 1 → ℝ) := boxCell (fun _ ↦ 0) (fun _ ↦ 1)
    let A : Set (Fin 1 → ℝ) := boxCell (fun _ ↦ 0) (fun _ ↦ 1)
    let s₀ : Set (Fin 1 → ℝ) := boxCell (fun _ ↦ 0) (fun _ ↦ 1)
    let a₀ : Set (Fin 1 → ℝ) := boxCell (fun _ ↦ 0) (fun _ ↦ 1 / 2)
    let a₁ : Set (Fin 1 → ℝ) := boxCell (fun _ ↦ 1 / 2) (fun _ ↦ 1)
    let S_D : Set (Set (Fin 1 → ℝ)) := {s₀}; let A_D : Set (Set (Fin 1 → ℝ)) := {a₀, a₁}
    let f : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun _ v _ ↦ 1 / 2 + 1 / 2 * (v 0) ^ 2
    let g : (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ := fun _ v ↦ max 0 (2 * v 0 - 1)
    let q₀ : (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ := fun _ _ ↦ 0
    let q₀_symm : Set (Fin 1 → ℝ) → Set (Fin 1 → ℝ) → ℝ := fun _ _ ↦ 0
    IsDynamicsLipschitz S (fun _ ↦ A) f 0 1 ∧ IsRewardLipschitz S (fun _ ↦ A) g 0 2 ∧
      (∀ ξ ∈ S, enabledInputs S A f ξ = A) ∧
      a₀ ∈ symmEnabled S A_D f 0 1 (1 / 2) (1 / 4) s₀ ∧
      a₁ ∉ symmEnabled S A_D f 0 1 (1 / 2) (1 / 4) s₀ ∧
      symmUpperQIter S S_D A_D f g 0 1 (1 / 2) (1 / 4) (1 / 2) q₀_symm 2 s₀ a₀ = 0 ∧
      contQIter f g (enabledInputs S A f) (1 / 2) q₀ 2 0 0 = 1 / 2 ∧
      symmUpperQIter S S_D A_D f g 0 1 (1 / 2) (1 / 4) (1 / 2) q₀_symm 2 s₀ a₀ <
        contQIter f g (enabledInputs S A f) (1 / 2) q₀ 2 0 0 := by
  obtain ⟨hdyn, hrew, hadm_eq⟩ := e3_sys_props
  have hmid_s : boxMidpoint e2State = fun _ ↦ 1 / 2 := by
    rw [boxMidpoint_boxCell (fun _ ↦ zero_le_one)]; ext _; norm_num
  have ha0_en : e3A0 ∈ symmEnabled e2State {e3A0, e3A1} e3Dyn 0 1 (1 / 2) (1 / 4) e2State := by
    refine ⟨Set.mem_insert e3A0 {e3A1}, fun y hy ↦ ?_⟩; rw [mem_symmReachBall_iff] at hy
    have hmid_a0 : boxMidpoint e3A0 = fun _ ↦ 1 / 4 := by
      rw [boxMidpoint_boxCell (fun _ ↦ by norm_num)]; ext _; norm_num
    have h0 := norm_le_pi_norm (y - e3Dyn (boxMidpoint e2State) (boxMidpoint e3A0)) 0
    rw [hmid_s, hmid_a0] at h0 hy
    have hfeq : e3Dyn (fun _ ↦ 1 / 2) (fun _ ↦ 1 / 4) 0 = 17 / 32 := by norm_num [e3Dyn]
    rw [Pi.sub_apply, hfeq, Real.norm_eq_abs] at h0
    have hy0 := abs_le.mp (by linarith : |y 0 - 17 / 32| ≤ 1 / 4)
    exact mem_boxCell_iff.mpr fun i ↦ by fin_cases i; dsimp; exact ⟨by linarith, by linarith⟩
  have ha1_not_en :
      e3A1 ∉ symmEnabled e2State {e3A0, e3A1} e3Dyn 0 1 (1 / 2) (1 / 4) e2State := by
    rintro ⟨_, hsub⟩; let y : Fin 1 → ℝ := fun _ ↦ 33 / 32
    have hy_ball : y ∈ symmReachBall e3Dyn 0 1 (1 / 2) (1 / 4) e2State e3A1 := by
      rw [mem_symmReachBall_iff, norm_fin1_eq_abs, Pi.sub_apply, hmid_s,
        boxMidpoint_boxCell (fun _ ↦ by norm_num)]
      change |(33 / 32 : ℝ) - (1 / 2 + 1 / 2 * ((1 / 2 + 1) / 2) ^ 2)| ≤ 0 * (1 / 2) + 1 * (1 / 4)
      norm_num
    have hyS := (mem_boxCell_iff.mp (hsub hy_ball)) 0; norm_num [y] at hyS
  have hen_eq : symmEnabled e2State {e3A0, e3A1} e3Dyn 0 1 (1 / 2) (1 / 4) e2State = {e3A0} := by
    ext b; rw [mem_symmEnabled_iff]; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨by rintro ⟨rfl | rfl, hsub⟩; exacts [rfl, False.elim (ha1_not_en
      ⟨Set.mem_insert_of_mem _ rfl, hsub⟩)], by rintro rfl; exact ha0_en⟩
  have htrans_eq : symmTrans {e2State} e3Dyn 0 1 (1 / 2) (1 / 4) e2State e3A0 = {e2State} := by
    ext s; simp only [mem_symmTrans_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨hs, _⟩ ↦ hs, fun hs ↦ ⟨hs, ?_⟩⟩
    subst hs; refine ⟨e3Dyn (boxMidpoint e2State) (boxMidpoint e3A0), ?_, ?_⟩
    · rw [hmid_s, boxMidpoint_boxCell (fun _ ↦ by norm_num)]
      exact mem_boxCell_iff.mpr fun _ ↦ by norm_num [e3Dyn]
    · rw [mem_symmReachBall_iff, sub_self, norm_zero]; norm_num
  have hrew_upper : symmUpperReward e3Rew e2State e3A0 = 0 := by
    have himg : (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ e3Rew p.1 p.2) '' (e2State ×ˢ e3A0) = {0} := by
      ext y; simp only [e3Rew, Set.mem_image, Set.mem_prod, Prod.exists, mem_boxCell_iff,
        Fin.forall_fin_one, Set.mem_singleton_iff]
      refine ⟨by rintro ⟨_, v, _, ⟨_, hv1⟩, rfl⟩; exact max_eq_left (by linarith),
        fun hy ↦ ⟨0, 0, ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, by norm_num⟩⟩, by simp [hy]⟩⟩
    rw [symmUpperReward_def, himg, csSup_singleton]
  have hsymm1 : symmUpperQIter e2State {e2State} {e3A0, e3A1} e3Dyn e3Rew
      0 1 (1 / 2) (1 / 4) (1 / 2) (fun _ _ ↦ 0) 1 e2State e3A0 = 0 := by
    rw [symmUpperQIter_succ, hrew_upper, htrans_eq]
    simp only [Set.image_singleton, hen_eq, csSup_singleton]; norm_num
  have hsymm2 : symmUpperQIter e2State {e2State} {e3A0, e3A1} e3Dyn e3Rew
      0 1 (1 / 2) (1 / 4) (1 / 2) (fun _ _ ↦ 0) 2 e2State e3A0 = 0 := by
    rw [symmUpperQIter_succ, hrew_upper, htrans_eq]
    simp only [Set.image_singleton, hen_eq, csSup_singleton, hsymm1]; norm_num
  have hcont2 : contQIter e3Dyn e3Rew e3Adm (1 / 2) (fun _ _ ↦ 0) 2 0 0 = 1 / 2 := by
    have hf00 : e3Dyn 0 0 ∈ e2State := mem_boxCell_iff.mpr fun _ ↦ by norm_num [e3Dyn]
    have hq1 : ∀ x ∈ e2State, ∀ v' ∈ e3Adm x,
        contQIter e3Dyn e3Rew e3Adm (1 / 2) (fun _ _ ↦ 0) 1 x v' = max 0 (2 * v' 0 - 1) := by
      intro x _ v' hv'
      have hne_fx : (e3Adm (e3Dyn x v')).Nonempty := by
        rw [hadm_eq _ hv'.2]; exact boxCell_nonempty fun _ ↦ zero_le_one
      obtain ⟨w, hw⟩ := hne_fx
      have himg : (fun _ : Fin 1 → ℝ ↦ (0 : ℝ)) '' e3Adm (e3Dyn x v') = {0} := by
        ext y; simp only [Set.mem_image, Set.mem_singleton_iff]
        exact ⟨by rintro ⟨_, _, rfl⟩; rfl, fun hy ↦ ⟨w, hw, hy.symm⟩⟩
      rw [contQIter_succ]; simp [contQIter_zero, himg, e3Rew]
    have hsup : sSup ((fun v' ↦ contQIter e3Dyn e3Rew e3Adm (1 / 2) (fun _ _ ↦ 0)
        1 (e3Dyn 0 0) v') '' e3Adm (e3Dyn 0 0)) = 1 := by
      have hle : ∀ y ∈ (fun v' ↦ contQIter e3Dyn e3Rew e3Adm (1 / 2)
          (fun _ _ ↦ 0) 1 (e3Dyn 0 0) v') '' e3Adm (e3Dyn 0 0), y ≤ 1 := by
        rintro _ ⟨v', hv', rfl⟩; dsimp only; rw [hq1 (e3Dyn 0 0) hf00 v' hv']
        rw [hadm_eq (e3Dyn 0 0) hf00, mem_boxCell_iff] at hv'
        exact max_le zero_le_one (by linarith [(hv' 0).2])
      have hne' : ((fun v' ↦ contQIter e3Dyn e3Rew e3Adm (1 / 2)
          (fun _ _ ↦ 0) 1 (e3Dyn 0 0) v') '' e3Adm (e3Dyn 0 0)).Nonempty := by
        rw [hadm_eq (e3Dyn 0 0) hf00]; exact (boxCell_nonempty fun _ ↦ zero_le_one).image _
      refine le_antisymm (csSup_le hne' hle) ?_
      have h1mem : (1 : Fin 1 → ℝ) ∈ e3Adm (e3Dyn 0 0) := by
        rw [hadm_eq (e3Dyn 0 0) hf00, mem_boxCell_iff]; intro _; exact ⟨zero_le_one, le_rfl⟩
      have hspec := le_csSup ⟨1, hle⟩ ⟨1, h1mem, rfl⟩
      dsimp only at hspec; rw [hq1 (e3Dyn 0 0) hf00 1 h1mem] at hspec
      norm_num at hspec; exact hspec
    rw [contQIter_succ, hsup]
    change max (0 : ℝ) (2 * (0 : ℝ) - 1) + (1 / 2 : ℝ) * 1 = 1 / 2; norm_num
  exact ⟨hdyn, hrew, hadm_eq, ha0_en, ha1_not_en, hsymm2, hcont2,
    by rw [hsymm2, hcont2]; norm_num⟩

private lemma contQIter_bddAbove_of_compact {n m : ℕ} {S : Set (Fin n → ℝ)}
    {A : Set (Fin m → ℝ)} {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {g q₀ : (Fin n → ℝ) → (Fin m → ℝ) → ℝ} {γ Lgξ Lgv Lξ₀ Lv₀ : ℝ}
    (hγ : 0 ≤ γ) (hS : IsCompact S) (hA : IsCompact A)
    (hne : ∀ ξ ∈ S, (enabledInputs S A f ξ).Nonempty)
    (hg : IsRewardLipschitz S (fun _ ↦ A) g Lgξ Lgv)
    (hq₀ : IsQInitLipschitz S (enabledInputs S A f) q₀ Lξ₀ Lv₀) :
    ∀ k : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ ξ ∈ S, ∀ v ∈ enabledInputs S A f ξ,
      |contQIter f g (enabledInputs S A f) γ q₀ k ξ v| ≤ B := by
  obtain ⟨Mg, _, hg_bd⟩ := exists_reward_bound_of_compact hS hA hg
  obtain ⟨Mq₀, hMq₀, hq₀_bd⟩ := exists_admissible_bound_of_compact hS hA
    (fun ξ _ ↦ enabledInputs_subset S A f ξ) hq₀.1 hq₀.2.1 hq₀.2.2
  intro k; induction k with
  | zero => exact ⟨Mq₀, hMq₀, fun ξ hξ v hv ↦ hq₀_bd ξ hξ v hv⟩
  | succ k ih =>
      obtain ⟨B, _, hBk⟩ := ih; refine ⟨Mg + γ * B, by positivity, fun ξ hξ v hv ↦ ?_⟩
      have hfx : f ξ v ∈ S := hv.2; obtain ⟨u₀, hu₀⟩ := hne (f ξ v) hfx
      have hle : ∀ y ∈ (fun u ↦ contQIter f g (enabledInputs S A f) γ q₀ k (f ξ v) u) ''
          enabledInputs S A f (f ξ v), y ≤ B := by
        rintro _ ⟨u, hu, rfl⟩; exact (le_abs_self _).trans (hBk (f ξ v) hfx u hu)
      have hsup_abs : |sSup ((fun u ↦ contQIter f g (enabledInputs S A f) γ q₀ k (f ξ v) u) ''
          enabledInputs S A f (f ξ v))| ≤ B :=
        abs_le.mpr ⟨by
          have h1 := le_csSup ⟨B, hle⟩ ⟨u₀, hu₀, rfl⟩
          have h2 := (neg_le_abs (contQIter f g (enabledInputs S A f) γ q₀ k (f ξ v) u₀)).trans
            (hBk (f ξ v) hfx u₀ hu₀)
          linarith, csSup_le ((hne (f ξ v) hfx).image _) hle⟩
      have habs :
          |g ξ v + γ * sSup ((fun u ↦ contQIter f g (enabledInputs S A f) γ q₀ k (f ξ v) u) ''
            enabledInputs S A f (f ξ v))| ≤
          |g ξ v| + γ * |sSup ((fun u ↦ contQIter f g (enabledInputs S A f) γ q₀ k (f ξ v) u) ''
            enabledInputs S A f (f ξ v))| := by
        simpa [abs_mul, abs_of_nonneg hγ] using abs_add_le (g ξ v)
          (γ * sSup ((fun u ↦ contQIter f g (enabledInputs S A f) γ q₀ k (f ξ v) u) ''
            enabledInputs S A f (f ξ v)))
      rw [contQIter_succ]
      have hg1 := hg_bd ξ hξ v hv.1; have hmul := mul_le_mul_of_nonneg_left hsup_abs hγ; linarith

/-- Membership of continuous pairs `(ξ, v)` in enabled cells implies input admissibility and
reachable-ball membership. -/
theorem mem_enabledInputs_of_mem_symmEnabled {n m : ℕ} {S : Set (Fin n → ℝ)}
    {A : Set (Fin m → ℝ)} {S_D : Set (Set (Fin n → ℝ))} {A_D : Set (Set (Fin m → ℝ))}
    {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {Lfξ Lfv η μ : ℝ}
    (hS_sub : ∀ s ∈ S_D, s ⊆ S) (hA_sub : ∀ a ∈ A_D, a ⊆ A)
    (hs_mid : ∀ s ∈ S_D, boxMidpoint s ∈ S) (ha_mid : ∀ a ∈ A_D, boxMidpoint a ∈ A)
    (hs_rad : ∀ s ∈ S_D, ∀ ξ ∈ s, ‖ξ - boxMidpoint s‖ ≤ η)
    (ha_rad : ∀ a ∈ A_D, ∀ v ∈ a, ‖v - boxMidpoint a‖ ≤ μ)
    (hf : IsDynamicsLipschitz S (fun _ ↦ A) f Lfξ Lfv) {s : Set (Fin n → ℝ)} (hs : s ∈ S_D)
    {a : Set (Fin m → ℝ)} (ha : a ∈ symmEnabled S A_D f Lfξ Lfv η μ s)
    {ξ : Fin n → ℝ} (hξ : ξ ∈ s) {v : Fin m → ℝ} (hv : v ∈ a) :
    v ∈ enabledInputs S A f ξ ∧ f ξ v ∈ symmReachBall f Lfξ Lfv η μ s a := by
  rw [mem_symmEnabled_iff] at ha
  have hball : f ξ v ∈ symmReachBall f Lfξ Lfv η μ s a := by
    rw [mem_symmReachBall_iff]
    have hlip := hf.bound (hS_sub s hs hξ) (hs_mid s hs) (hA_sub a ha.1 hv) (ha_mid a ha.1)
    have h1 := mul_le_mul_of_nonneg_left (hs_rad s hs ξ hξ) hf.nonneg_state
    have h2 := mul_le_mul_of_nonneg_left (ha_rad a ha.1 v hv) hf.nonneg_action; linarith
  exact ⟨⟨hA_sub a ha.1 hv, ha.2 hball⟩, hball⟩

private lemma symmReward_sandwich {n m : ℕ} {S : Set (Fin n → ℝ)} {A : Set (Fin m → ℝ)}
    {g : (Fin n → ℝ) → (Fin m → ℝ) → ℝ} {Lgξ Lgv η μ : ℝ}
    (hg : IsRewardLipschitz S (fun _ ↦ A) g Lgξ Lgv)
    {s : Set (Fin n → ℝ)} (hsS : s ⊆ S) {a : Set (Fin m → ℝ)} (haA : a ⊆ A)
    (hs_mid : boxMidpoint s ∈ S) (ha_mid : boxMidpoint a ∈ A)
    (hs_rad : ∀ x ∈ s, ‖x - boxMidpoint s‖ ≤ η) (ha_rad : ∀ u ∈ a, ‖u - boxMidpoint a‖ ≤ μ)
    {ξ : Fin n → ℝ} (hξ : ξ ∈ s) {v : Fin m → ℝ} (hv : v ∈ a) :
    symmLowerReward g s a ≤ g ξ v ∧ g ξ v ≤ symmUpperReward g s a := by
  have hbd : ∀ p ∈ s ×ˢ a,
      |g p.1 p.2 - g (boxMidpoint s) (boxMidpoint a)| ≤ Lgξ * η + Lgv * μ := by
    rintro ⟨x, u⟩ ⟨hx, hu⟩
    have hlip := hg.bound (hsS hx) hs_mid (haA hu) ha_mid
    have h1 := mul_le_mul_of_nonneg_left (hs_rad x hx) hg.nonneg_state
    have h2 := mul_le_mul_of_nonneg_left (ha_rad u hu) hg.nonneg_action; linarith
  exact ⟨csInf_le ⟨g (boxMidpoint s) (boxMidpoint a) - (Lgξ * η + Lgv * μ),
      by rintro _ ⟨p, hp, rfl⟩; linarith [(abs_le.mp (hbd p hp)).1]⟩ ⟨⟨ξ, v⟩, ⟨hξ, hv⟩, rfl⟩,
    le_csSup ⟨g (boxMidpoint s) (boxMidpoint a) + (Lgξ * η + Lgv * μ),
      by rintro _ ⟨p, hp, rfl⟩; linarith [(abs_le.mp (hbd p hp)).2]⟩ ⟨⟨ξ, v⟩, ⟨hξ, hv⟩, rfl⟩⟩

/-- Sharp lower sandwich bound: `q̲^(k)(s, a) ≤ q^(k)(ξ, v)` without action-cover completeness. -/
theorem erratum3_thm3_repaired_lower {n m : ℕ} {S : Set (Fin n → ℝ)}
    {A : Set (Fin m → ℝ)} {S_D : Set (Set (Fin n → ℝ))} {A_D : Set (Set (Fin m → ℝ))}
    {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {g q₀ : (Fin n → ℝ) → (Fin m → ℝ) → ℝ}
    {q₀_symm : Set (Fin n → ℝ) → Set (Fin m → ℝ) → ℝ} {Lfξ Lfv Lgξ Lgv Lξ₀ Lv₀ η μ γ : ℝ}
    (hγ : 0 ≤ γ) (hS : IsCompact S) (hA : IsCompact A) (hS_fin : S_D.Finite) (hA_fin : A_D.Finite)
    (hS_sub : ∀ s ∈ S_D, s ⊆ S) (hS_cover : ∀ ξ ∈ S, ∃ s ∈ S_D, ξ ∈ s)
    (hA_sub : ∀ a ∈ A_D, a ⊆ A) (ha_ne : ∀ a ∈ A_D, a.Nonempty)
    (hs_mid : ∀ s ∈ S_D, boxMidpoint s ∈ S) (ha_mid : ∀ a ∈ A_D, boxMidpoint a ∈ A)
    (hs_rad : ∀ s ∈ S_D, ∀ ξ ∈ s, ‖ξ - boxMidpoint s‖ ≤ η)
    (ha_rad : ∀ a ∈ A_D, ∀ v ∈ a, ‖v - boxMidpoint a‖ ≤ μ)
    (hne_adm : ∀ ξ ∈ S, (enabledInputs S A f ξ).Nonempty)
    (h_en_ne : ∀ s ∈ S_D, (symmEnabled S A_D f Lfξ Lfv η μ s).Nonempty)
    (hf : IsDynamicsLipschitz S (fun _ ↦ A) f Lfξ Lfv)
    (hg : IsRewardLipschitz S (fun _ ↦ A) g Lgξ Lgv)
    (hq₀ : IsQInitLipschitz S (enabledInputs S A f) q₀ Lξ₀ Lv₀)
    (hinit : ∀ s ∈ S_D, ∀ a ∈ A_D, ∀ ξ ∈ s, ∀ v ∈ a, q₀_symm s a ≤ q₀ ξ v) :
    ∀ k : ℕ, ∀ s ∈ S_D, ∀ a ∈ symmEnabled S A_D f Lfξ Lfv η μ s, ∀ ξ ∈ s, ∀ v ∈ a,
      symmLowerQIter S S_D A_D f g Lfξ Lfv η μ γ q₀_symm k s a ≤
        contQIter f g (enabledInputs S A f) γ q₀ k ξ v := by
  have hbdd_all := contQIter_bddAbove_of_compact hγ hS hA hne_adm hg hq₀
  intro k; induction k with
  | zero => intro s hs a ha ξ hξ v hv; exact hinit s hs a (mem_symmEnabled_iff.mp ha).1 ξ hξ v hv
  | succ k ih =>
      intro s hs a ha ξ hξ v hv; have ha_mem : a ∈ A_D := (mem_symmEnabled_iff.mp ha).1
      obtain ⟨hv_adm, hball⟩ := mem_enabledInputs_of_mem_symmEnabled hS_sub hA_sub
        hs_mid ha_mid hs_rad ha_rad hf hs ha hξ hv
      have hrew := (symmReward_sandwich hg (hS_sub s hs) (hA_sub a ha_mem) (hs_mid s hs)
        (ha_mid a ha_mem) (hs_rad s hs) (ha_rad a ha_mem) hξ hv).1
      obtain ⟨s', hs', hfx_s'⟩ := hS_cover (f ξ v) hv_adm.2
      have hs'_trans : s' ∈ symmTrans S_D f Lfξ Lfv η μ s a :=
        mem_symmTrans_iff.mpr ⟨hs', ⟨f ξ v, hfx_s', hball⟩⟩
      obtain ⟨a', ha', ha'_eq⟩ := exists_mem_finite_sSup_eq (hA_fin.sep _) (h_en_ne s' hs')
        (fun b' ↦ symmLowerQIter S S_D A_D f g Lfξ Lfv η μ γ q₀_symm k s' b')
      obtain ⟨v', hv'⟩ := ha_ne a' (mem_symmEnabled_iff.mp ha').1
      obtain ⟨hv'_adm, _⟩ := mem_enabledInputs_of_mem_symmEnabled hS_sub hA_sub
        hs_mid ha_mid hs_rad ha_rad hf hs' ha' hfx_s' hv'
      obtain ⟨B, _, hBk⟩ := hbdd_all k
      have hle_cont := le_csSup (⟨B, by
        rintro _ ⟨u, hu, rfl⟩; exact (le_abs_self _).trans (hBk (f ξ v) hv_adm.2 u hu)⟩ :
        BddAbove ((fun u ↦ contQIter f g (enabledInputs S A f) γ q₀ k (f ξ v) u) ''
          enabledInputs S A f (f ξ v))) ⟨v', hv'_adm, rfl⟩
      have hinf_le : sInf ((fun s'' ↦ sSup ((fun a'' ↦
          symmLowerQIter S S_D A_D f g Lfξ Lfv η μ γ q₀_symm k s'' a'') ''
          symmEnabled S A_D f Lfξ Lfv η μ s'')) '' symmTrans S_D f Lfξ Lfv η μ s a) ≤
          symmLowerQIter S S_D A_D f g Lfξ Lfv η μ γ q₀_symm k s' a' :=
        (sInf_finite_image_le (hS_fin.sep _) hs'_trans).trans_eq ha'_eq
      rw [symmLowerQIter_succ, contQIter_succ]
      have hmul := mul_le_mul_of_nonneg_left
        (hinf_le.trans ((ih s' hs' a' ha' (f ξ v) hfx_s' v' hv').trans hle_cont)) hγ; linarith

/-- Sharp upper sandwich bound: `q^(k)(ξ, v) ≤ q̄^(k)(s, a)` under enabled-action cover
compatibility. -/
theorem erratum3_thm3_repaired_upper {n m : ℕ} {S : Set (Fin n → ℝ)}
    {A : Set (Fin m → ℝ)} {S_D : Set (Set (Fin n → ℝ))} {A_D : Set (Set (Fin m → ℝ))}
    {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {g q₀ : (Fin n → ℝ) → (Fin m → ℝ) → ℝ}
    {q₀_symm : Set (Fin n → ℝ) → Set (Fin m → ℝ) → ℝ} {Lfξ Lfv Lgξ Lgv η μ γ : ℝ}
    (hγ : 0 ≤ γ) (hS_fin : S_D.Finite) (hA_fin : A_D.Finite)
    (hS_sub : ∀ s ∈ S_D, s ⊆ S) (hS_cover : ∀ ξ ∈ S, ∃ s ∈ S_D, ξ ∈ s)
    (hA_sub : ∀ a ∈ A_D, a ⊆ A) (hs_mid : ∀ s ∈ S_D, boxMidpoint s ∈ S)
    (ha_mid : ∀ a ∈ A_D, boxMidpoint a ∈ A)
    (hs_rad : ∀ s ∈ S_D, ∀ ξ ∈ s, ‖ξ - boxMidpoint s‖ ≤ η)
    (ha_rad : ∀ a ∈ A_D, ∀ v ∈ a, ‖v - boxMidpoint a‖ ≤ μ)
    (hne_adm : ∀ ξ ∈ S, (enabledInputs S A f ξ).Nonempty)
    (h_cover_act : ∀ s' ∈ S_D, ∀ ξ' ∈ s', ∀ v' ∈ enabledInputs S A f ξ',
      ∃ a' ∈ symmEnabled S A_D f Lfξ Lfv η μ s', v' ∈ a')
    (hf : IsDynamicsLipschitz S (fun _ ↦ A) f Lfξ Lfv)
    (hg : IsRewardLipschitz S (fun _ ↦ A) g Lgξ Lgv)
    (hinit : ∀ s ∈ S_D, ∀ a ∈ A_D, ∀ ξ ∈ s, ∀ v ∈ a, q₀ ξ v ≤ q₀_symm s a) :
    ∀ k : ℕ, ∀ s ∈ S_D, ∀ a ∈ symmEnabled S A_D f Lfξ Lfv η μ s, ∀ ξ ∈ s, ∀ v ∈ a,
      contQIter f g (enabledInputs S A f) γ q₀ k ξ v ≤
        symmUpperQIter S S_D A_D f g Lfξ Lfv η μ γ q₀_symm k s a := by
  intro k; induction k with
  | zero => intro s hs a ha ξ hξ v hv; exact hinit s hs a (mem_symmEnabled_iff.mp ha).1 ξ hξ v hv
  | succ k ih =>
      intro s hs a ha ξ hξ v hv; have ha_mem : a ∈ A_D := (mem_symmEnabled_iff.mp ha).1
      obtain ⟨hv_adm, hball⟩ := mem_enabledInputs_of_mem_symmEnabled hS_sub hA_sub
        hs_mid ha_mid hs_rad ha_rad hf hs ha hξ hv
      have hrew := (symmReward_sandwich hg (hS_sub s hs) (hA_sub a ha_mem) (hs_mid s hs)
        (ha_mid a ha_mem) (hs_rad s hs) (ha_rad a ha_mem) hξ hv).2
      obtain ⟨s', hs', hfx_s'⟩ := hS_cover (f ξ v) hv_adm.2
      have hs'_trans : s' ∈ symmTrans S_D f Lfξ Lfv η μ s a :=
        mem_symmTrans_iff.mpr ⟨hs', ⟨f ξ v, hfx_s', hball⟩⟩
      have hsup_le :
          sSup ((fun u ↦ contQIter f g (enabledInputs S A f) γ q₀ k (f ξ v) u) ''
            enabledInputs S A f (f ξ v)) ≤
          sSup ((fun a' ↦
            symmUpperQIter S S_D A_D f g Lfξ Lfv η μ γ q₀_symm k s' a') ''
            symmEnabled S A_D f Lfξ Lfv η μ s') := by
        refine csSup_le ((hne_adm (f ξ v) hv_adm.2).image _) ?_
        rintro _ ⟨u, hu, rfl⟩; obtain ⟨a', ha', hua'⟩ := h_cover_act s' hs' (f ξ v) hfx_s' u hu
        exact (ih s' hs' a' ha' (f ξ v) hfx_s' u hua').trans
          (le_sSup_finite_image (hA_fin.sep _) ha')
      have hle_outer := le_sSup_finite_image (hS_fin.sep _) (h := fun s'' ↦ sSup ((fun a'' ↦
        symmUpperQIter S S_D A_D f g Lfξ Lfv η μ γ q₀_symm k s'' a'') ''
        symmEnabled S A_D f Lfξ Lfv η μ s'')) hs'_trans
      change sSup ((fun a' ↦ symmUpperQIter S S_D A_D f g Lfξ Lfv η μ γ q₀_symm k s' a') ''
          symmEnabled S A_D f Lfξ Lfv η μ s') ≤
        sSup ((fun s'' ↦ sSup ((fun a'' ↦
            symmUpperQIter S S_D A_D f g Lfξ Lfv η μ γ q₀_symm k s'' a'') ''
            symmEnabled S A_D f Lfξ Lfv η μ s'')) ''
          symmTrans S_D f Lfξ Lfv η μ s a) at hle_outer
      rw [contQIter_succ, symmUpperQIter_succ]
      have hmul := mul_le_mul_of_nonneg_left (hsup_le.trans hle_outer) hγ; linarith

/-- Full two-sided symbolic sandwich theorem under enabled-action cover compatibility. -/
theorem erratum3_thm3_repaired {n m : ℕ} {S : Set (Fin n → ℝ)}
    {A : Set (Fin m → ℝ)} {S_D : Set (Set (Fin n → ℝ))} {A_D : Set (Set (Fin m → ℝ))}
    {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {g q₀ : (Fin n → ℝ) → (Fin m → ℝ) → ℝ}
    {q₀_lo q₀_hi : Set (Fin n → ℝ) → Set (Fin m → ℝ) → ℝ} {Lfξ Lfv Lgξ Lgv Lξ₀ Lv₀ η μ γ : ℝ}
    (hγ : 0 ≤ γ) (hS : IsCompact S) (hA : IsCompact A) (hS_fin : S_D.Finite) (hA_fin : A_D.Finite)
    (hS_sub : ∀ s ∈ S_D, s ⊆ S) (hS_cover : ∀ ξ ∈ S, ∃ s ∈ S_D, ξ ∈ s)
    (hs_ne : ∀ s ∈ S_D, s.Nonempty) (hA_sub : ∀ a ∈ A_D, a ⊆ A) (ha_ne : ∀ a ∈ A_D, a.Nonempty)
    (hs_mid : ∀ s ∈ S_D, boxMidpoint s ∈ S) (ha_mid : ∀ a ∈ A_D, boxMidpoint a ∈ A)
    (hs_rad : ∀ s ∈ S_D, ∀ ξ ∈ s, ‖ξ - boxMidpoint s‖ ≤ η)
    (ha_rad : ∀ a ∈ A_D, ∀ v ∈ a, ‖v - boxMidpoint a‖ ≤ μ)
    (hne_adm : ∀ ξ ∈ S, (enabledInputs S A f ξ).Nonempty)
    (h_cover_act : ∀ s' ∈ S_D, ∀ ξ' ∈ s', ∀ v' ∈ enabledInputs S A f ξ',
      ∃ a' ∈ symmEnabled S A_D f Lfξ Lfv η μ s', v' ∈ a')
    (hf : IsDynamicsLipschitz S (fun _ ↦ A) f Lfξ Lfv)
    (hg : IsRewardLipschitz S (fun _ ↦ A) g Lgξ Lgv)
    (hq₀ : IsQInitLipschitz S (enabledInputs S A f) q₀ Lξ₀ Lv₀)
    (hinit_lo : ∀ s ∈ S_D, ∀ a ∈ A_D, ∀ ξ ∈ s, ∀ v ∈ a, q₀_lo s a ≤ q₀ ξ v)
    (hinit_hi : ∀ s ∈ S_D, ∀ a ∈ A_D, ∀ ξ ∈ s, ∀ v ∈ a, q₀ ξ v ≤ q₀_hi s a) :
    ∀ k : ℕ, ∀ s ∈ S_D, ∀ a ∈ symmEnabled S A_D f Lfξ Lfv η μ s, ∀ ξ ∈ s, ∀ v ∈ a,
      symmLowerQIter S S_D A_D f g Lfξ Lfv η μ γ q₀_lo k s a ≤
        contQIter f g (enabledInputs S A f) γ q₀ k ξ v ∧
      contQIter f g (enabledInputs S A f) γ q₀ k ξ v ≤
        symmUpperQIter S S_D A_D f g Lfξ Lfv η μ γ q₀_hi k s a := by
  have h_en_ne : ∀ s ∈ S_D, (symmEnabled S A_D f Lfξ Lfv η μ s).Nonempty := by
    intro s hs; obtain ⟨ξ, hξ⟩ := hs_ne s hs; obtain ⟨v, hv⟩ := hne_adm ξ (hS_sub s hs hξ)
    obtain ⟨a, ha, _⟩ := h_cover_act s hs ξ hξ v hv; exact ⟨a, ha⟩
  intro k s hs a ha ξ hξ v hv
  exact ⟨erratum3_thm3_repaired_lower hγ hS hA hS_fin hA_fin hS_sub hS_cover hA_sub ha_ne
      hs_mid ha_mid hs_rad ha_rad hne_adm h_en_ne hf hg hq₀ hinit_lo k s hs a ha ξ hξ v hv,
    erratum3_thm3_repaired_upper hγ hS_fin hA_fin hS_sub hS_cover hA_sub hs_mid ha_mid
      hs_rad ha_rad hne_adm h_cover_act hf hg hinit_hi k s hs a ha ξ hξ v hv⟩

end Discrepancy3

end Papers.arxiv_2406_01548

end
