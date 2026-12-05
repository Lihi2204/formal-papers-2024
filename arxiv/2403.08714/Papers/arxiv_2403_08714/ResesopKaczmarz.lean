module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gesa Sarnighausen, Anne Wald, Alexander
   Meaney, "Dynamic computerized tomography using inexact models and motion estimation",
   arXiv:2403.08714 (v1), https://arxiv.org/abs/2403.08714v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_08714.SubspaceProjection

import PaperLib.Optimization.MonotoneEquation.HalfspaceProjection
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Semi-Discrete RESESOP-Kaczmarz Algorithm and SESOP-Kaczmarz Strong Convergence

This module formalizes the semi-discrete sequential subspace optimization (SESOP-Kaczmarz) and
regularizing sequential subspace optimization (RESESOP-Kaczmarz) iteration over arbitrary real
Hilbert spaces under standard Lean axioms:

1. **Semi-discrete operator system and RESESOP-Kaczmarz algorithm**: closed convex solution set
   `semiDiscreteSolSet`, cyclic Kaczmarz index `modIdx`, Morozov active discrepancy set
   `discrepancySet`, iterate sequence `resesopIter` together with stored dual weights
   `resesopWeight`, search directions `resesopDir`, stripe levels `resesopAlpha`, stripe
   half-widths `resesopXi`, stripe intersections `resesopStripeSet`, exact specialization
   `sesopKaczmarzIter` (with invariance in `τ` and `ρ`), and discrepancy stopping indices
   `IsStoppedAt`, `auxStoppingIndex`, and `fullStoppingIndex`.
2. **Regularized Fejér descent**: active search-direction nonvanishing, strict separating
   half-space membership, Pythagorean error contraction toward `semiDiscreteSolSet ∩ closedBall`,
   and explicit single-stripe lower bounds on step lengths.
3. **Strong convergence of SESOP-Kaczmarz**: strong convergence in arbitrary real Hilbert spaces to
   the metric projection `GameTheory.hilbertProjection` of `f₀` onto `semiDiscreteSolSet A g` under
   bounded sliding windows and uniformly bounded dual optimization coefficients.

Regularization stopping, fixed-step continuous dependence, the discrepancy counterexample, and the
sharp repaired regularization theorem are proved in
`Papers.arxiv_2403_08714.ResesopRegularization`.

## Main declarations

- `Papers.arxiv_2403_08714.modIdx`, `Papers.arxiv_2403_08714.semiDiscreteSolSet`,
  `Papers.arxiv_2403_08714.discrepancySet`, `Papers.arxiv_2403_08714.resesopIter`,
  `Papers.arxiv_2403_08714.resesopWeight`, `Papers.arxiv_2403_08714.resesopDir`,
  `Papers.arxiv_2403_08714.resesopAlpha`, `Papers.arxiv_2403_08714.resesopXi`,
  `Papers.arxiv_2403_08714.resesopStripeSet`, `Papers.arxiv_2403_08714.sesopKaczmarzIter`,
  `Papers.arxiv_2403_08714.sesopDir`, `Papers.arxiv_2403_08714.IsStoppedAt`,
  `Papers.arxiv_2403_08714.auxStoppingIndex`, `Papers.arxiv_2403_08714.fullStoppingIndex`.
- `Papers.arxiv_2403_08714.resesopDir_ne_zero`,
  `Papers.arxiv_2403_08714.resesopIter_mem_halfspaceGt`,
  `Papers.arxiv_2403_08714.norm_resesopIter_succ_sub_sq_add_le`,
  `Papers.arxiv_2403_08714.le_norm_resesopIter_succ_sub`.
- `Papers.arxiv_2403_08714.tendsto_sesopKaczmarzIter`,
  `Papers.arxiv_2403_08714.tendsto_sesopKaczmarzIter_mem_semiDiscreteSolSet`.

## Source correspondence

Anchored to `SWM_arxiv.tex`:

- `\label{s:resesop-kacz}` (lines 503–520): `semiDiscreteSolSet`, `isClosed_semiDiscreteSolSet`,
  `convex_semiDiscreteSolSet`.
- `\label{algo:RESESOP_Kaczmarz}` (lines 620–653): `modIdx`, `discrepancySet`, `resesopIter`,
  `resesopWeight`, `resesopDir`, `resesopAlpha`, `resesopXi`, `resesopStripeSet`,
  `sesopKaczmarzIter`, `sesopDir`, `IsStoppedAt`, `fullStoppingIndex`, `auxStoppingIndex`,
  `resesopDir_ne_zero`, `resesopIter_mem_halfspaceGt`, `norm_resesopIter_succ_sub_sq_add_le`,
  `le_norm_resesopIter_succ_sub`.
- Convergence of SESOP-Kaczmarz (lines 1050–1057): `tendsto_sesopKaczmarzIter`,
  `tendsto_sesopKaczmarzIter_mem_semiDiscreteSolSet`.

## Formalization Notes

None.
-/

public section

open Filter Finset Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2403_08714

/-! ### 1. Semi-Discrete Inverse Problem and RESESOP-Kaczmarz Algorithm -/

/-- Cyclic Kaczmarz subproblem index `[n] = n mod J` in `Fin J` for `J ≠ 0`. -/
def modIdx (J : ℕ) [NeZero J] (n : ℕ) : Fin J := ⟨n % J, Nat.mod_lt n (NeZero.pos J)⟩

/-- Definitional unfolding of `modIdx`. -/
theorem modIdx_def (J : ℕ) [NeZero J] (n : ℕ) :
    modIdx J n = ⟨n % J, Nat.mod_lt n (NeZero.pos J)⟩ := by rfl

/-- Underlying natural number of `modIdx J n`. -/
@[simp, grind =]
theorem val_modIdx (J : ℕ) [NeZero J] (n : ℕ) : (modIdx J n).1 = n % J := by rfl

/-- Surjectivity of `modIdx J` over any contiguous block `[n, n + J)`. -/
theorem exists_mem_Ico_modIdx_eq (J : ℕ) [NeZero J] (n : ℕ) (j : Fin J) :
    ∃ k ∈ Finset.Ico n (n + J), modIdx J k = j := by
  have hJ : 0 < J := NeZero.pos J
  let r : ℕ := (j.1 + J - n % J) % J
  refine ⟨n + r, Finset.mem_Ico.mpr ⟨Nat.le_add_right n r,
    Nat.add_lt_add_left (Nat.mod_lt _ hJ) n⟩, ?_⟩
  ext
  have hmod_le : n % J ≤ j.1 + J := (Nat.mod_lt n hJ).le.trans (Nat.le_add_left J j.1)
  calc (n + r) % J = (n % J + (j.1 + J - n % J)) % J := by
          dsimp only [r]; rw [Nat.add_mod, Nat.mod_mod_of_dvd _ (dvd_refl J), Nat.add_mod_mod]
    _ = j.1 := by rw [Nat.add_sub_of_le hmod_le, Nat.add_mod_right, Nat.mod_eq_of_lt j.2]

section SemiDiscreteSolSet

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] {J : ℕ} {M : Type*}
variable {Y : Fin J → M → Type*} [∀ j m, NormedAddCommGroup (Y j m)]
  [∀ j m, InnerProductSpace ℝ (Y j m)]

/-- Solution set `{f : X | ∀ j m, A j m f = g j m}` of the semi-discrete operator system. -/
def semiDiscreteSolSet (A : ∀ j m, X →L[ℝ] Y j m) (g : ∀ j m, Y j m) : Set X :=
  {f : X | ∀ j m, A j m f = g j m}

/-- Definitional unfolding of `semiDiscreteSolSet`. -/
theorem semiDiscreteSolSet_def (A : ∀ j m, X →L[ℝ] Y j m) (g : ∀ j m, Y j m) :
    semiDiscreteSolSet A g = {f : X | ∀ j m, A j m f = g j m} := by rfl

/-- Membership characterization for `semiDiscreteSolSet`. -/
@[simp, grind =]
theorem mem_semiDiscreteSolSet_iff {A : ∀ j m, X →L[ℝ] Y j m} {g : ∀ j m, Y j m} {f : X} :
    f ∈ semiDiscreteSolSet A g ↔ ∀ j m, A j m f = g j m := by rfl

/-- Intersection representation of `semiDiscreteSolSet` over `(j, m)`. -/
theorem semiDiscreteSolSet_eq_iInter (A : ∀ j m, X →L[ℝ] Y j m) (g : ∀ j m, Y j m) :
    semiDiscreteSolSet A g = ⋂ (j : Fin J) (m : M), solutionSet (A j m) (g j m) := by
  ext f; simp [semiDiscreteSolSet_def]

/-- The semi-discrete solution set `semiDiscreteSolSet A g` is closed. -/
theorem isClosed_semiDiscreteSolSet (A : ∀ j m, X →L[ℝ] Y j m) (g : ∀ j m, Y j m) :
    IsClosed (semiDiscreteSolSet A g) := by
  rw [semiDiscreteSolSet_eq_iInter]
  exact isClosed_iInter fun j ↦ isClosed_iInter fun m ↦ isClosed_solutionSet (A j m) (g j m)

/-- The semi-discrete solution set `semiDiscreteSolSet A g` is convex. -/
theorem convex_semiDiscreteSolSet (A : ∀ j m, X →L[ℝ] Y j m) (g : ∀ j m, Y j m) :
    Convex ℝ (semiDiscreteSolSet A g) := by
  rw [semiDiscreteSolSet_eq_iInter]
  exact convex_iInter fun j ↦ convex_iInter fun m ↦ convex_solutionSet (A j m) (g j m)

end SemiDiscreteSolSet

section SemiDiscreteAlgorithm

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
variable {J : ℕ} [NeZero J] {M : Type*} [Fintype M]
variable {Y : Fin J → M → Type*} [∀ j m, NormedAddCommGroup (Y j m)]
  [∀ j m, InnerProductSpace ℝ (Y j m)] [∀ j m, CompleteSpace (Y j m)]

omit [CompleteSpace X] [∀ j m, CompleteSpace (Y j m)] in
/-- Active Morozov discrepancy index set `D_n^{η,δ}` at step `n` for iterate `f_n : X`. -/
noncomputable def discrepancySet (A_eta : ∀ j m, X →L[ℝ] Y j m) (g_delta : ∀ j m, Y j m)
    (τ η δ : Fin J → M → ℝ) (ρ : ℝ) (n : ℕ) (f_n : X) : Finset M := by
  classical
  exact Finset.univ.filter fun m ↦
    τ (modIdx J n) m * (η (modIdx J n) m * ρ + δ (modIdx J n) m) <
      ‖A_eta (modIdx J n) m f_n - g_delta (modIdx J n) m‖

omit [CompleteSpace X] [∀ j m, CompleteSpace (Y j m)] in
/-- Membership characterization for `discrepancySet`. -/
@[simp, grind =]
theorem mem_discrepancySet_iff {A_eta : ∀ j m, X →L[ℝ] Y j m} {g_delta : ∀ j m, Y j m}
    {τ η δ : Fin J → M → ℝ} {ρ : ℝ} {n : ℕ} {f_n : X} {m : M} :
    m ∈ discrepancySet A_eta g_delta τ η δ ρ n f_n ↔
      τ (modIdx J n) m * (η (modIdx J n) m * ρ + δ (modIdx J n) m) <
        ‖A_eta (modIdx J n) m f_n - g_delta (modIdx J n) m‖ := by
  classical simp [discrepancySet]

/-- Dual weight `w_{n,i}^{η,δ,m}` associated with step `i` and vector `f_i : X`. -/
noncomputable def resesopStepWeight (A_eta : ∀ j m, X →L[ℝ] Y j m) (g_delta : ∀ j m, Y j m)
    (τ η δ : Fin J → M → ℝ) (ρ : ℝ) (i : ℕ) (f_i : X) (m : M) : Y (modIdx J i) m := by
  classical
  exact if m ∈ discrepancySet A_eta g_delta τ η δ ρ i f_i then
    A_eta (modIdx J i) m f_i - g_delta (modIdx J i) m else 0

/-- Search direction `u_i^{η,δ}` associated with step `i` and vector `f_i : X`. -/
noncomputable def resesopStepDir (A_eta : ∀ j m, X →L[ℝ] Y j m) (g_delta : ∀ j m, Y j m)
    (τ η δ : Fin J → M → ℝ) (ρ : ℝ) (i : ℕ) (f_i : X) : X :=
  ∑ m : M, (A_eta (modIdx J i) m).adjoint (resesopStepWeight A_eta g_delta τ η δ ρ i f_i m)

/-- Stripe offset `α_i^{η,δ}` associated with step `i` and vector `f_i : X`. -/
noncomputable def resesopStepAlpha (A_eta : ∀ j m, X →L[ℝ] Y j m) (g_delta : ∀ j m, Y j m)
    (τ η δ : Fin J → M → ℝ) (ρ : ℝ) (i : ℕ) (f_i : X) : ℝ :=
  ∑ m : M, inner ℝ (resesopStepWeight A_eta g_delta τ η δ ρ i f_i m) (g_delta (modIdx J i) m)

/-- Stripe half-width `ξ_i^{η,δ}` associated with step `i` and vector `f_i : X`. -/
noncomputable def resesopStepXi (A_eta : ∀ j m, X →L[ℝ] Y j m) (g_delta : ∀ j m, Y j m)
    (τ η δ : Fin J → M → ℝ) (ρ : ℝ) (i : ℕ) (f_i : X) : ℝ :=
  ∑ m : M, (δ (modIdx J i) m + η (modIdx J i) m * ρ) *
    ‖resesopStepWeight A_eta g_delta τ η δ ρ i f_i m‖

/-- Prefix history bundle `Fin (n + 1) → X` for RESESOP-Kaczmarz iterates `f_0, ..., f_n`. -/
noncomputable def resesopHistory (A_eta : ∀ j m, X →L[ℝ] Y j m) (g_delta : ∀ j m, Y j m)
    (τ η δ : Fin J → M → ℝ) (ρ : ℝ) (I : ℕ → Finset ℕ) (f₀ : X) :
    ∀ n : ℕ, Fin (n + 1) → X
  | 0 => fun _ ↦ f₀
  | n + 1 =>
      let prev := resesopHistory A_eta g_delta τ η δ ρ I f₀ n
      let f_n : X := prev (Fin.last n)
      let f_lookup : ℕ → X := fun i ↦ if hi : i ≤ n then prev ⟨i, Nat.lt_succ_of_le hi⟩ else f₀
      let S : Set X := stripeInter ((I n).filter (· ≤ n))
        (fun i ↦ resesopStepDir A_eta g_delta τ η δ ρ i (f_lookup i))
        (fun i ↦ resesopStepAlpha A_eta g_delta τ η δ ρ i (f_lookup i))
        (fun i ↦ resesopStepXi A_eta g_delta τ η δ ρ i (f_lookup i))
      let f_next : X := by
        classical
        exact if (discrepancySet A_eta g_delta τ η δ ρ n f_n).Nonempty then
          if hS : S.Nonempty then
            GameTheory.hilbertProjection S hS
              (isClosed_stripeInter _ _ _ _).isComplete (convex_stripeInter _ _ _ _) f_n
          else f_n
        else f_n
      Fin.snoc prev f_next

private theorem resesopHistory_castSucc (A_eta : ∀ j m, X →L[ℝ] Y j m) (g_delta : ∀ j m, Y j m)
    (τ η δ : Fin J → M → ℝ) (ρ : ℝ) (I : ℕ → Finset ℕ) (f₀ : X) (n : ℕ) (k : Fin (n + 1)) :
    resesopHistory A_eta g_delta τ η δ ρ I f₀ (n + 1) k.castSucc =
      resesopHistory A_eta g_delta τ η δ ρ I f₀ n k := by
  simp [resesopHistory]

private theorem resesopHistory_eq_of_le (A_eta : ∀ j m, X →L[ℝ] Y j m) (g_delta : ∀ j m, Y j m)
    (τ η δ : Fin J → M → ℝ) (ρ : ℝ) (I : ℕ → Finset ℕ) (f₀ : X) {i n : ℕ} (hi : i ≤ n) :
    resesopHistory A_eta g_delta τ η δ ρ I f₀ n ⟨i, Nat.lt_succ_of_le hi⟩ =
      resesopHistory A_eta g_delta τ η δ ρ I f₀ i (Fin.last i) := by
  induction n with
  | zero => obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hi; rfl
  | succ m ih =>
    rcases eq_or_lt_of_le hi with rfl | hlt
    · rfl
    · have him : i ≤ m := Nat.lt_succ_iff.mp hlt
      exact (resesopHistory_castSucc A_eta g_delta τ η δ ρ I f₀ m ⟨i, Nat.lt_succ_of_le him⟩).trans
        (ih him)

/-- Sequence of iterates `f_n^{η,δ}` generated by the RESESOP-Kaczmarz algorithm from initial
guess `f₀ : X` and history index sets `I : ℕ → Finset ℕ`. -/
noncomputable def resesopIter (A_eta : ∀ j m, X →L[ℝ] Y j m) (g_delta : ∀ j m, Y j m)
    (τ η δ : Fin J → M → ℝ) (ρ : ℝ) (I : ℕ → Finset ℕ) (f₀ : X) (n : ℕ) : X :=
  resesopHistory A_eta g_delta τ η δ ρ I f₀ n (Fin.last n)

/-- Stored dual weight `w_i^{η,δ,m}` generated by RESESOP-Kaczmarz at step `i` and index `m`. -/
noncomputable def resesopWeight (A_eta : ∀ j m, X →L[ℝ] Y j m) (g_delta : ∀ j m, Y j m)
    (τ η δ : Fin J → M → ℝ) (ρ : ℝ) (I : ℕ → Finset ℕ) (f₀ : X) (i : ℕ) (m : M) :
    Y (modIdx J i) m :=
  resesopStepWeight A_eta g_delta τ η δ ρ i (resesopIter A_eta g_delta τ η δ ρ I f₀ i) m

/-- Active-index evaluation of `resesopWeight`. -/
theorem resesopWeight_of_mem {A_eta : ∀ j m, X →L[ℝ] Y j m} {g_delta : ∀ j m, Y j m}
    {τ η δ : Fin J → M → ℝ} {ρ : ℝ} {I : ℕ → Finset ℕ} {f₀ : X} {i : ℕ} {m : M}
    (hm : m ∈ discrepancySet A_eta g_delta τ η δ ρ i
      (resesopIter A_eta g_delta τ η δ ρ I f₀ i)) :
    resesopWeight A_eta g_delta τ η δ ρ I f₀ i m =
      A_eta (modIdx J i) m (resesopIter A_eta g_delta τ η δ ρ I f₀ i) - g_delta (modIdx J i) m := by
  classical rw [resesopWeight, resesopStepWeight]; simp [hm]

/-- Inactive-index evaluation of `resesopWeight`. -/
theorem resesopWeight_of_notMem {A_eta : ∀ j m, X →L[ℝ] Y j m} {g_delta : ∀ j m, Y j m}
    {τ η δ : Fin J → M → ℝ} {ρ : ℝ} {I : ℕ → Finset ℕ} {f₀ : X} {i : ℕ} {m : M}
    (hm : m ∉ discrepancySet A_eta g_delta τ η δ ρ i
      (resesopIter A_eta g_delta τ η δ ρ I f₀ i)) :
    resesopWeight A_eta g_delta τ η δ ρ I f₀ i m = 0 := by
  classical rw [resesopWeight, resesopStepWeight]; simp [hm]

/-- Stored search direction `u_i^{η,δ}` generated by RESESOP-Kaczmarz at step `i`. -/
noncomputable def resesopDir (A_eta : ∀ j m, X →L[ℝ] Y j m) (g_delta : ∀ j m, Y j m)
    (τ η δ : Fin J → M → ℝ) (ρ : ℝ) (I : ℕ → Finset ℕ) (f₀ : X) (i : ℕ) : X :=
  ∑ m : M, (A_eta (modIdx J i) m).adjoint (resesopWeight A_eta g_delta τ η δ ρ I f₀ i m)

/-- Definitional unfolding of `resesopDir`. -/
theorem resesopDir_def (A_eta : ∀ j m, X →L[ℝ] Y j m) (g_delta : ∀ j m, Y j m)
    (τ η δ : Fin J → M → ℝ) (ρ : ℝ) (I : ℕ → Finset ℕ) (f₀ : X) (i : ℕ) :
    resesopDir A_eta g_delta τ η δ ρ I f₀ i =
      ∑ m : M, (A_eta (modIdx J i) m).adjoint (resesopWeight A_eta g_delta τ η δ ρ I f₀ i m) :=
  by rfl

/-- Stored stripe offset `α_i^{η,δ}` generated by RESESOP-Kaczmarz at step `i`. -/
noncomputable def resesopAlpha (A_eta : ∀ j m, X →L[ℝ] Y j m) (g_delta : ∀ j m, Y j m)
    (τ η δ : Fin J → M → ℝ) (ρ : ℝ) (I : ℕ → Finset ℕ) (f₀ : X) (i : ℕ) : ℝ :=
  ∑ m : M, inner ℝ (resesopWeight A_eta g_delta τ η δ ρ I f₀ i m) (g_delta (modIdx J i) m)

/-- Definitional unfolding of `resesopAlpha`. -/
theorem resesopAlpha_def (A_eta : ∀ j m, X →L[ℝ] Y j m) (g_delta : ∀ j m, Y j m)
    (τ η δ : Fin J → M → ℝ) (ρ : ℝ) (I : ℕ → Finset ℕ) (f₀ : X) (i : ℕ) :
    resesopAlpha A_eta g_delta τ η δ ρ I f₀ i =
      ∑ m : M, inner ℝ (resesopWeight A_eta g_delta τ η δ ρ I f₀ i m) (g_delta (modIdx J i) m) :=
  by rfl

/-- Stored stripe half-width `ξ_i^{η,δ}` generated by RESESOP-Kaczmarz at step `i`. -/
noncomputable def resesopXi (A_eta : ∀ j m, X →L[ℝ] Y j m) (g_delta : ∀ j m, Y j m)
    (τ η δ : Fin J → M → ℝ) (ρ : ℝ) (I : ℕ → Finset ℕ) (f₀ : X) (i : ℕ) : ℝ :=
  ∑ m : M, (δ (modIdx J i) m + η (modIdx J i) m * ρ) *
    ‖resesopWeight A_eta g_delta τ η δ ρ I f₀ i m‖

/-- Definitional unfolding of `resesopXi`. -/
theorem resesopXi_def (A_eta : ∀ j m, X →L[ℝ] Y j m) (g_delta : ∀ j m, Y j m)
    (τ η δ : Fin J → M → ℝ) (ρ : ℝ) (I : ℕ → Finset ℕ) (f₀ : X) (i : ℕ) :
    resesopXi A_eta g_delta τ η δ ρ I f₀ i =
      ∑ m : M, (δ (modIdx J i) m + η (modIdx J i) m * ρ) *
        ‖resesopWeight A_eta g_delta τ η δ ρ I f₀ i m‖ := by rfl

/-- Nonnegativity of `resesopXi` when `0 ≤ δ + η * ρ`. -/
theorem resesopXi_nonneg (A_eta : ∀ j m, X →L[ℝ] Y j m) (g_delta : ∀ j m, Y j m)
    (τ : Fin J → M → ℝ) {η δ : Fin J → M → ℝ} {ρ : ℝ}
    (herr : ∀ j m, 0 ≤ δ j m + η j m * ρ) (I : ℕ → Finset ℕ) (f₀ : X) (i : ℕ) :
    0 ≤ resesopXi A_eta g_delta τ η δ ρ I f₀ i :=
  Finset.sum_nonneg fun m _ ↦ mul_nonneg (herr (modIdx J i) m) (norm_nonneg _)

/-- Intersection of stripes `H_n^{η,δ,ρ}` onto which RESESOP-Kaczmarz projects at step `n`
(using past/current search indices `i ∈ I n` with `i ≤ n`). -/
noncomputable def resesopStripeSet (A_eta : ∀ j m, X →L[ℝ] Y j m) (g_delta : ∀ j m, Y j m)
    (τ η δ : Fin J → M → ℝ) (ρ : ℝ) (I : ℕ → Finset ℕ) (f₀ : X) (n : ℕ) : Set X :=
  stripeInter ((I n).filter (· ≤ n))
    (resesopDir A_eta g_delta τ η δ ρ I f₀)
    (resesopAlpha A_eta g_delta τ η δ ρ I f₀)
    (resesopXi A_eta g_delta τ η δ ρ I f₀)

/-- Definitional unfolding of `resesopStripeSet`. -/
theorem resesopStripeSet_def (A_eta : ∀ j m, X →L[ℝ] Y j m) (g_delta : ∀ j m, Y j m)
    (τ η δ : Fin J → M → ℝ) (ρ : ℝ) (I : ℕ → Finset ℕ) (f₀ : X) (n : ℕ) :
    resesopStripeSet A_eta g_delta τ η δ ρ I f₀ n =
      stripeInter ((I n).filter (· ≤ n))
        (resesopDir A_eta g_delta τ η δ ρ I f₀)
        (resesopAlpha A_eta g_delta τ η δ ρ I f₀)
        (resesopXi A_eta g_delta τ η δ ρ I f₀) := by rfl

/-- Under `∀ i ∈ I n, i ≤ n`, `resesopStripeSet` equals `stripeInter (I n) ...`. -/
theorem resesopStripeSet_eq_stripeInter_of_le (A_eta : ∀ j m, X →L[ℝ] Y j m)
    (g_delta : ∀ j m, Y j m) (τ η δ : Fin J → M → ℝ) (ρ : ℝ) (I : ℕ → Finset ℕ) (f₀ : X)
    {n : ℕ} (hI : ∀ i ∈ I n, i ≤ n) :
    resesopStripeSet A_eta g_delta τ η δ ρ I f₀ n =
      stripeInter (I n) (resesopDir A_eta g_delta τ η δ ρ I f₀)
        (resesopAlpha A_eta g_delta τ η δ ρ I f₀) (resesopXi A_eta g_delta τ η δ ρ I f₀) := by
  rw [resesopStripeSet_def, Finset.filter_true_of_mem hI]

/-- Every `resesopStripeSet` is closed. -/
theorem isClosed_resesopStripeSet (A_eta : ∀ j m, X →L[ℝ] Y j m) (g_delta : ∀ j m, Y j m)
    (τ η δ : Fin J → M → ℝ) (ρ : ℝ) (I : ℕ → Finset ℕ) (f₀ : X) (n : ℕ) :
    IsClosed (resesopStripeSet A_eta g_delta τ η δ ρ I f₀ n) := isClosed_stripeInter _ _ _ _

/-- Every `resesopStripeSet` is convex. -/
theorem convex_resesopStripeSet (A_eta : ∀ j m, X →L[ℝ] Y j m) (g_delta : ∀ j m, Y j m)
    (τ η δ : Fin J → M → ℝ) (ρ : ℝ) (I : ℕ → Finset ℕ) (f₀ : X) (n : ℕ) :
    Convex ℝ (resesopStripeSet A_eta g_delta τ η δ ρ I f₀ n) := convex_stripeInter _ _ _ _

/-- Initial iterate formula `resesopIter ... 0 = f₀`. -/
@[simp, grind =]
theorem resesopIter_zero (A_eta : ∀ j m, X →L[ℝ] Y j m) (g_delta : ∀ j m, Y j m)
    (τ η δ : Fin J → M → ℝ) (ρ : ℝ) (I : ℕ → Finset ℕ) (f₀ : X) :
    resesopIter A_eta g_delta τ η δ ρ I f₀ 0 = f₀ := by rfl

/-- Exact one-step recurrence for `resesopIter ... (n + 1)` when `discrepancySet` and
`resesopStripeSet` are nonempty. -/
theorem resesopIter_succ_eq_hilbertProjection (A_eta : ∀ j m, X →L[ℝ] Y j m)
    (g_delta : ∀ j m, Y j m) (τ η δ : Fin J → M → ℝ) (ρ : ℝ) (I : ℕ → Finset ℕ) (f₀ : X) {n : ℕ}
    (hne : (discrepancySet A_eta g_delta τ η δ ρ n
      (resesopIter A_eta g_delta τ η δ ρ I f₀ n)).Nonempty)
    (hS : (resesopStripeSet A_eta g_delta τ η δ ρ I f₀ n).Nonempty) :
    resesopIter A_eta g_delta τ η δ ρ I f₀ (n + 1) =
      GameTheory.hilbertProjection (resesopStripeSet A_eta g_delta τ η δ ρ I f₀ n) hS
        (isClosed_resesopStripeSet A_eta g_delta τ η δ ρ I f₀ n).isComplete
        (convex_resesopStripeSet A_eta g_delta τ η δ ρ I f₀ n)
        (resesopIter A_eta g_delta τ η δ ρ I f₀ n) := by
  classical
  let prev := resesopHistory A_eta g_delta τ η δ ρ I f₀ n
  let f_lookup : ℕ → X := fun i ↦ if hi : i ≤ n then prev ⟨i, Nat.lt_succ_of_le hi⟩ else f₀
  have hlookup : ∀ i ≤ n, f_lookup i = resesopIter A_eta g_delta τ η δ ρ I f₀ i := fun i hi ↦ by
    dsimp only [f_lookup, prev, resesopIter]; split_ifs
    exact resesopHistory_eq_of_le A_eta g_delta τ η δ ρ I f₀ hi
  have hS_eq : stripeInter ((I n).filter (· ≤ n))
      (fun i ↦ resesopStepDir A_eta g_delta τ η δ ρ i (f_lookup i))
      (fun i ↦ resesopStepAlpha A_eta g_delta τ η δ ρ i (f_lookup i))
      (fun i ↦ resesopStepXi A_eta g_delta τ η δ ρ i (f_lookup i)) =
      resesopStripeSet A_eta g_delta τ η δ ρ I f₀ n := by
    ext x; simp only [resesopStripeSet_def, mem_stripeInter_iff, Finset.mem_filter]
    exact forall₂_congr fun i hi ↦ by rw [hlookup i hi.2]; rfl
  have _ : (stripeInter ((I n).filter (· ≤ n))
      (fun i ↦ resesopStepDir A_eta g_delta τ η δ ρ i (f_lookup i))
      (fun i ↦ resesopStepAlpha A_eta g_delta τ η δ ρ i (f_lookup i))
      (fun i ↦ resesopStepXi A_eta g_delta τ η δ ρ i (f_lookup i))).Nonempty := hS_eq.symm ▸ hS
  rw [resesopIter, resesopHistory, Fin.snoc_last]
  change (if (discrepancySet A_eta g_delta τ η δ ρ n
        (resesopIter A_eta g_delta τ η δ ρ I f₀ n)).Nonempty then
      if hS' : (stripeInter ((I n).filter (· ≤ n))
          (fun i ↦ resesopStepDir A_eta g_delta τ η δ ρ i (f_lookup i))
          (fun i ↦ resesopStepAlpha A_eta g_delta τ η δ ρ i (f_lookup i))
          (fun i ↦ resesopStepXi A_eta g_delta τ η δ ρ i (f_lookup i))).Nonempty then
        GameTheory.hilbertProjection _ hS' _ _ (resesopIter A_eta g_delta τ η δ ρ I f₀ n)
      else resesopIter A_eta g_delta τ η δ ρ I f₀ n
    else resesopIter A_eta g_delta τ η δ ρ I f₀ n) = _
  split_ifs; congr! 1

/-- When `discrepancySet` is empty at step `n`, `resesopIter` leaves the iterate unchanged. -/
theorem resesopIter_succ_of_empty (A_eta : ∀ j m, X →L[ℝ] Y j m) (g_delta : ∀ j m, Y j m)
    (τ η δ : Fin J → M → ℝ) (ρ : ℝ) (I : ℕ → Finset ℕ) (f₀ : X) {n : ℕ}
    (hempty : discrepancySet A_eta g_delta τ η δ ρ n
      (resesopIter A_eta g_delta τ η δ ρ I f₀ n) = ∅) :
    resesopIter A_eta g_delta τ η δ ρ I f₀ (n + 1) =
      resesopIter A_eta g_delta τ η δ ρ I f₀ n := by
  classical
  have _ : ¬ (discrepancySet A_eta g_delta τ η δ ρ n
      (resesopIter A_eta g_delta τ η δ ρ I f₀ n)).Nonempty := by
    rw [hempty]; exact Finset.not_nonempty_empty
  conv_lhs => rw [resesopIter, resesopHistory, Fin.snoc_last]
  change (if (discrepancySet A_eta g_delta τ η δ ρ n
      (resesopIter A_eta g_delta τ η δ ρ I f₀ n)).Nonempty then _
    else resesopIter A_eta g_delta τ η δ ρ I f₀ n) = _
  split_ifs; rfl

/-- Inclusion of `semiDiscreteSolSet A g ∩ Metric.closedBall 0 ρ` into every stored stripe. -/
theorem semiDiscreteSolSet_inter_closedBall_subset_stripe
    {A A_eta : ∀ j m, X →L[ℝ] Y j m} {g g_delta : ∀ j m, Y j m}
    (τ : Fin J → M → ℝ) {η δ : Fin J → M → ℝ} {ρ : ℝ}
    (hA : ∀ j m, ‖A_eta j m - A j m‖ ≤ η j m) (hg : ∀ j m, ‖g_delta j m - g j m‖ ≤ δ j m)
    (hη : ∀ j m, 0 ≤ η j m) (I : ℕ → Finset ℕ) (f₀ : X) (i : ℕ) :
    semiDiscreteSolSet A g ∩ Metric.closedBall 0 ρ ⊆
      stripe (resesopDir A_eta g_delta τ η δ ρ I f₀ i)
        (resesopAlpha A_eta g_delta τ η δ ρ I f₀ i) (resesopXi A_eta g_delta τ η δ ρ I f₀ i) := by
  rintro z ⟨hz_sol, hz_ball⟩
  have hz_norm : ‖z‖ ≤ ρ := by simpa using hz_ball
  rw [mem_stripe_iff, resesopDir_def, resesopAlpha_def, resesopXi_def, sum_inner,
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
  set j := modIdx J i
  set w := resesopWeight A_eta g_delta τ η δ ρ I f₀ i m
  rw [ContinuousLinearMap.adjoint_inner_left, ← inner_sub_right]
  have hsplit : A_eta j m z - g_delta j m = (A_eta j m - A j m) z + (g j m - g_delta j m) := by
    rw [sub_apply, mem_semiDiscreteSolSet_iff.mp hz_sol j m]; abel
  have hmodel : ‖(A_eta j m - A j m) z‖ ≤ η j m * ρ :=
    ((A_eta j m - A j m).le_opNorm z).trans (mul_le_mul (hA j m) hz_norm (norm_nonneg z) (hη j m))
  have hdata : ‖g j m - g_delta j m‖ ≤ δ j m := by rw [norm_sub_rev]; exact hg j m
  calc |inner ℝ w (A_eta j m z - g_delta j m)|
      ≤ ‖w‖ * ‖A_eta j m z - g_delta j m‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖w‖ * (‖(A_eta j m - A j m) z‖ + ‖g j m - g_delta j m‖) := by
        rw [hsplit]; exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg w)
    _ ≤ ‖w‖ * (η j m * ρ + δ j m) :=
        mul_le_mul_of_nonneg_left (add_le_add hmodel hdata) (norm_nonneg w)
    _ = (δ j m + η j m * ρ) * ‖w‖ := by ring

/-- Inclusion of `semiDiscreteSolSet A g ∩ Metric.closedBall 0 ρ` into `resesopStripeSet`. -/
theorem semiDiscreteSolSet_inter_closedBall_subset_resesopStripeSet
    {A A_eta : ∀ j m, X →L[ℝ] Y j m} {g g_delta : ∀ j m, Y j m}
    (τ : Fin J → M → ℝ) {η δ : Fin J → M → ℝ} {ρ : ℝ}
    (hA : ∀ j m, ‖A_eta j m - A j m‖ ≤ η j m) (hg : ∀ j m, ‖g_delta j m - g j m‖ ≤ δ j m)
    (hη : ∀ j m, 0 ≤ η j m) (I : ℕ → Finset ℕ) (f₀ : X) (n : ℕ) :
    semiDiscreteSolSet A g ∩ Metric.closedBall 0 ρ ⊆
      resesopStripeSet A_eta g_delta τ η δ ρ I f₀ n :=
  fun _ hz ↦ mem_iInter₂.mpr fun i _ ↦
    semiDiscreteSolSet_inter_closedBall_subset_stripe τ hA hg hη I f₀ i hz

/-- Under valid error bounds and nonempty bounded solution set, active `resesopIter` projects
`f_n` onto `resesopStripeSet`. -/
theorem resesopIter_succ_of_nonempty
    {A A_eta : ∀ j m, X →L[ℝ] Y j m} {g g_delta : ∀ j m, Y j m}
    {τ η δ : Fin J → M → ℝ} {ρ : ℝ}
    (hA : ∀ j m, ‖A_eta j m - A j m‖ ≤ η j m) (hg : ∀ j m, ‖g_delta j m - g j m‖ ≤ δ j m)
    (hη : ∀ j m, 0 ≤ η j m)
    (hsol : (semiDiscreteSolSet A g ∩ Metric.closedBall 0 ρ).Nonempty)
    (I : ℕ → Finset ℕ) (f₀ : X) {n : ℕ}
    (hne : (discrepancySet A_eta g_delta τ η δ ρ n
      (resesopIter A_eta g_delta τ η δ ρ I f₀ n)).Nonempty) :
    let hS := hsol.mono
      (semiDiscreteSolSet_inter_closedBall_subset_resesopStripeSet τ hA hg hη I f₀ n)
    resesopIter A_eta g_delta τ η δ ρ I f₀ (n + 1) =
      GameTheory.hilbertProjection (resesopStripeSet A_eta g_delta τ η δ ρ I f₀ n) hS
        (isClosed_resesopStripeSet A_eta g_delta τ η δ ρ I f₀ n).isComplete
        (convex_resesopStripeSet A_eta g_delta τ η δ ρ I f₀ n)
        (resesopIter A_eta g_delta τ η δ ρ I f₀ n) :=
  resesopIter_succ_eq_hilbertProjection A_eta g_delta τ η δ ρ I f₀ hne
    (hsol.mono (semiDiscreteSolSet_inter_closedBall_subset_resesopStripeSet τ hA hg hη I f₀ n))

/-! ### 1b. Exact SESOP-Kaczmarz Specialization and Stopping Indices -/

omit [CompleteSpace X] [∀ j m, CompleteSpace (Y j m)] in
/-- For exact data (`η = 0`, `δ = 0`), `discrepancySet` is `{m | 0 < ‖A_{[n],m} f_n - g_{[n],m}‖}`
independently of `τ` and `ρ`. -/
theorem mem_discrepancySet_zero_iff (A : ∀ j m, X →L[ℝ] Y j m) (g : ∀ j m, Y j m)
    (τ : Fin J → M → ℝ) (ρ : ℝ) (n : ℕ) (f_n : X) (m : M) :
    m ∈ discrepancySet A g τ 0 0 ρ n f_n ↔
      0 < ‖A (modIdx J n) m f_n - g (modIdx J n) m‖ := by simp

omit [CompleteSpace X] [∀ j m, CompleteSpace (Y j m)] in
/-- Invariance of `discrepancySet` at `η = 0`, `δ = 0` with respect to `(τ, ρ)`. -/
theorem discrepancySet_zero_eq (A : ∀ j m, X →L[ℝ] Y j m) (g : ∀ j m, Y j m)
    (τ₁ τ₂ : Fin J → M → ℝ) (ρ₁ ρ₂ : ℝ) (n : ℕ) (f_n : X) :
    discrepancySet A g τ₁ 0 0 ρ₁ n f_n = discrepancySet A g τ₂ 0 0 ρ₂ n f_n := by ext m; simp

/-- Exact SESOP-Kaczmarz iterate sequence (`η = 0`, `δ = 0` specialization of `resesopIter`). -/
noncomputable def sesopKaczmarzIter (A : ∀ j m, X →L[ℝ] Y j m) (g : ∀ j m, Y j m)
    (I : ℕ → Finset ℕ) (f₀ : X) (n : ℕ) : X := resesopIter A g (fun _ _ ↦ 1) 0 0 0 I f₀ n

/-- Definitional unfolding of `sesopKaczmarzIter`. -/
theorem sesopKaczmarzIter_def (A : ∀ j m, X →L[ℝ] Y j m) (g : ∀ j m, Y j m)
    (I : ℕ → Finset ℕ) (f₀ : X) (n : ℕ) :
    sesopKaczmarzIter A g I f₀ n = resesopIter A g (fun _ _ ↦ 1) 0 0 0 I f₀ n := by rfl

/-- Exact SESOP-Kaczmarz search direction `u_i` at step `i`. -/
noncomputable def sesopDir (A : ∀ j m, X →L[ℝ] Y j m) (g : ∀ j m, Y j m)
    (I : ℕ → Finset ℕ) (f₀ : X) (i : ℕ) : X := resesopDir A g (fun _ _ ↦ 1) 0 0 0 I f₀ i

/-- Definitional unfolding of `sesopDir`. -/
theorem sesopDir_def (A : ∀ j m, X →L[ℝ] Y j m) (g : ∀ j m, Y j m)
    (I : ℕ → Finset ℕ) (f₀ : X) (i : ℕ) :
    sesopDir A g I f₀ i = resesopDir A g (fun _ _ ↦ 1) 0 0 0 I f₀ i := by rfl

/-- Exact SESOP-Kaczmarz stripe offset `α_i` at step `i`. -/
noncomputable def sesopAlpha (A : ∀ j m, X →L[ℝ] Y j m) (g : ∀ j m, Y j m)
    (I : ℕ → Finset ℕ) (f₀ : X) (i : ℕ) : ℝ := resesopAlpha A g (fun _ _ ↦ 1) 0 0 0 I f₀ i

/-- Definitional unfolding of `sesopAlpha`. -/
theorem sesopAlpha_def (A : ∀ j m, X →L[ℝ] Y j m) (g : ∀ j m, Y j m)
    (I : ℕ → Finset ℕ) (f₀ : X) (i : ℕ) :
    sesopAlpha A g I f₀ i = resesopAlpha A g (fun _ _ ↦ 1) 0 0 0 I f₀ i := by rfl

private theorem resesopHistory_zero_eq (A : ∀ j m, X →L[ℝ] Y j m) (g : ∀ j m, Y j m)
    (τ : Fin J → M → ℝ) (ρ : ℝ) (I : ℕ → Finset ℕ) (f₀ : X) (n : ℕ) :
    resesopHistory A g τ 0 0 ρ I f₀ n = resesopHistory A g (fun _ _ ↦ 1) 0 0 0 I f₀ n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    have hw : ∀ i f k, resesopStepWeight A g τ 0 0 ρ i f k =
        resesopStepWeight A g (fun _ _ ↦ 1) 0 0 0 i f k := fun i f k ↦ by
      classical simp only [resesopStepWeight, discrepancySet_zero_eq A g τ (fun _ _ ↦ 1) ρ 0 i f]
    have hd : ∀ i f, resesopStepDir A g τ 0 0 ρ i f =
        resesopStepDir A g (fun _ _ ↦ 1) 0 0 0 i f := fun i f ↦ by simp only [resesopStepDir, hw]
    have ha : ∀ i f, resesopStepAlpha A g τ 0 0 ρ i f =
        resesopStepAlpha A g (fun _ _ ↦ 1) 0 0 0 i f := fun i f ↦ by
      simp only [resesopStepAlpha, hw]
    have hxi : ∀ i f, resesopStepXi A g τ 0 0 ρ i f =
        resesopStepXi A g (fun _ _ ↦ 1) 0 0 0 i f := fun _ _ ↦ by simp [resesopStepXi]
    ext k; refine Fin.lastCases ?_ (fun j ↦ ?_) k
    · classical simp only [resesopHistory, Fin.snoc_last, ih, hd, ha, hxi,
        discrepancySet_zero_eq A g τ (fun _ _ ↦ 1) ρ 0 m]
    · simp only [resesopHistory_castSucc, ih]

/-- For exact data (`η = 0`, `δ = 0`), `resesopIter` equals `sesopKaczmarzIter` for any `τ`, `ρ`. -/
theorem resesopIter_zero_err_eq (A : ∀ j m, X →L[ℝ] Y j m) (g : ∀ j m, Y j m)
    (τ : Fin J → M → ℝ) (ρ : ℝ) (I : ℕ → Finset ℕ) (f₀ : X) (n : ℕ) :
    resesopIter A g τ 0 0 ρ I f₀ n = sesopKaczmarzIter A g I f₀ n := by
  simp only [resesopIter, sesopKaczmarzIter, resesopHistory_zero_eq A g τ ρ I f₀ n]

/-- At `η = 0`, `δ = 0`, `resesopXi` vanishes identically. -/
@[simp]
theorem resesopXi_zero_err_eq (A : ∀ j m, X →L[ℝ] Y j m) (g : ∀ j m, Y j m)
    (τ : Fin J → M → ℝ) (ρ : ℝ) (I : ℕ → Finset ℕ) (f₀ : X) (i : ℕ) :
    resesopXi A g τ 0 0 ρ I f₀ i = 0 := by simp [resesopXi]

/-- Exact solutions `semiDiscreteSolSet A g` lie in every exact SESOP-Kaczmarz hyperplane. -/
theorem semiDiscreteSolSet_subset_sesop_stripe (A : ∀ j m, X →L[ℝ] Y j m) (g : ∀ j m, Y j m)
    (I : ℕ → Finset ℕ) (f₀ : X) (i : ℕ) :
    semiDiscreteSolSet A g ⊆ stripe (sesopDir A g I f₀ i) (sesopAlpha A g I f₀ i) 0 := by
  intro z hz
  rw [mem_stripe_iff, sesopDir_def, sesopAlpha_def, resesopDir_def, resesopAlpha_def, sum_inner]
  have heq : ∑ m : M, inner ℝ ((A (modIdx J i) m).adjoint
        (resesopWeight A g (fun _ _ ↦ 1) 0 0 0 I f₀ i m)) z =
      ∑ m : M, inner ℝ (resesopWeight A g (fun _ _ ↦ 1) 0 0 0 I f₀ i m) (g (modIdx J i) m) :=
    Finset.sum_congr rfl fun m _ ↦ by
      rw [ContinuousLinearMap.adjoint_inner_left, mem_semiDiscreteSolSet_iff.mp hz (modIdx J i) m]
  rw [heq, sub_self, abs_zero]

/-- Exact solutions `semiDiscreteSolSet A g` lie in the SESOP-Kaczmarz intersection set. -/
theorem semiDiscreteSolSet_subset_sesop_stripeSet (A : ∀ j m, X →L[ℝ] Y j m) (g : ∀ j m, Y j m)
    (I : ℕ → Finset ℕ) (f₀ : X) (n : ℕ) :
    semiDiscreteSolSet A g ⊆ resesopStripeSet A g (fun _ _ ↦ 1) 0 0 0 I f₀ n := by
  intro z hz
  rw [resesopStripeSet_def, mem_stripeInter_iff]
  intro i _
  have h := semiDiscreteSolSet_subset_sesop_stripe A g I f₀ i hz
  rw [mem_stripe_iff, sesopDir_def, sesopAlpha_def] at h
  rwa [resesopXi_zero_err_eq]

/-- Initial iterate `sesopKaczmarzIter A g I f₀ 0 = f₀`. -/
@[simp, grind =]
theorem sesopKaczmarzIter_zero (A : ∀ j m, X →L[ℝ] Y j m) (g : ∀ j m, Y j m)
    (I : ℕ → Finset ℕ) (f₀ : X) : sesopKaczmarzIter A g I f₀ 0 = f₀ := by rfl

/-- Exact residual vector `resesopWeight A g 1 0 0 0 I f₀ i m = A_{[i],m} f_i - g_{[i],m}`. -/
theorem sesopWeight_eq_sub (A : ∀ j m, X →L[ℝ] Y j m) (g : ∀ j m, Y j m)
    (I : ℕ → Finset ℕ) (f₀ : X) (i : ℕ) (m : M) :
    resesopWeight A g (fun _ _ ↦ 1) 0 0 0 I f₀ i m =
      A (modIdx J i) m (sesopKaczmarzIter A g I f₀ i) - g (modIdx J i) m := by
  classical
  by_cases hm : m ∈ discrepancySet A g (fun _ _ ↦ 1) 0 0 0 i (sesopKaczmarzIter A g I f₀ i)
  · exact resesopWeight_of_mem hm
  · rw [resesopWeight_of_notMem hm]
    rw [mem_discrepancySet_zero_iff, not_lt] at hm
    exact (norm_eq_zero.mp (le_antisymm hm (norm_nonneg _))).symm

/-- Explicit formula `sesopDir A g I f₀ i = ∑ m, (A_{[i],m})^* (A_{[i],m} f_i - g_{[i],m})`. -/
theorem sesopDir_eq_sum (A : ∀ j m, X →L[ℝ] Y j m) (g : ∀ j m, Y j m)
    (I : ℕ → Finset ℕ) (f₀ : X) (i : ℕ) :
    sesopDir A g I f₀ i =
      ∑ m : M, (A (modIdx J i) m).adjoint
        (A (modIdx J i) m (sesopKaczmarzIter A g I f₀ i) - g (modIdx J i) m) := by
  rw [sesopDir_def, resesopDir_def]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [sesopWeight_eq_sub]

/-- Discrepancy stopping predicate at step `n`: all `J` cyclic subproblems in `[n, n + J)` have
empty active discrepancy set. -/
def IsStoppedAt (A_eta : ∀ j m, X →L[ℝ] Y j m) (g_delta : ∀ j m, Y j m)
    (τ η δ : Fin J → M → ℝ) (ρ : ℝ) (I : ℕ → Finset ℕ) (f₀ : X) (n : ℕ) : Prop :=
  ∀ k ∈ Finset.Ico n (n + J),
    discrepancySet A_eta g_delta τ η δ ρ k (resesopIter A_eta g_delta τ η δ ρ I f₀ k) = ∅

/-- Definitional unfolding of `IsStoppedAt`. -/
theorem isStoppedAt_def (A_eta : ∀ j m, X →L[ℝ] Y j m) (g_delta : ∀ j m, Y j m)
    (τ η δ : Fin J → M → ℝ) (ρ : ℝ) (I : ℕ → Finset ℕ) (f₀ : X) (n : ℕ) :
    IsStoppedAt A_eta g_delta τ η δ ρ I f₀ n =
      (∀ k ∈ Finset.Ico n (n + J),
        discrepancySet A_eta g_delta τ η δ ρ k
          (resesopIter A_eta g_delta τ η δ ρ I f₀ k) = ∅) := by rfl

/-- Equivalence characterization of `IsStoppedAt`. -/
@[simp, grind =]
theorem isStoppedAt_iff {A_eta : ∀ j m, X →L[ℝ] Y j m} {g_delta : ∀ j m, Y j m}
    {τ η δ : Fin J → M → ℝ} {ρ : ℝ} {I : ℕ → Finset ℕ} {f₀ : X} {n : ℕ} :
    IsStoppedAt A_eta g_delta τ η δ ρ I f₀ n ↔
      ∀ k ∈ Finset.Ico n (n + J),
        discrepancySet A_eta g_delta τ η δ ρ k (resesopIter A_eta g_delta τ η δ ρ I f₀ k) = ∅ :=
  Iff.rfl

/-- Once `IsStoppedAt ... n` holds, every subsequent iterate `resesopIter ... l` (`l ≥ n`) equals
`resesopIter ... n` and has empty `discrepancySet`. -/
theorem resesopIter_eq_and_discrepancySet_empty_of_isStoppedAt
    {A_eta : ∀ j m, X →L[ℝ] Y j m} {g_delta : ∀ j m, Y j m}
    {τ η δ : Fin J → M → ℝ} {ρ : ℝ} {I : ℕ → Finset ℕ} {f₀ : X} {n : ℕ}
    (hstop : IsStoppedAt A_eta g_delta τ η δ ρ I f₀ n) {l : ℕ} (hl : n ≤ l) :
    resesopIter A_eta g_delta τ η δ ρ I f₀ l = resesopIter A_eta g_delta τ η δ ρ I f₀ n ∧
      discrepancySet A_eta g_delta τ η δ ρ l (resesopIter A_eta g_delta τ η δ ρ I f₀ l) = ∅ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hl; clear hl
  induction d using Nat.strongRecOn with
  | ind d ih =>
    have heq_iter : resesopIter A_eta g_delta τ η δ ρ I f₀ (n + d) =
        resesopIter A_eta g_delta τ η δ ρ I f₀ n := by
      cases d with
      | zero => rfl
      | succ d' =>
        obtain ⟨heq', hemp'⟩ := ih d' (Nat.lt_succ_self d')
        calc resesopIter A_eta g_delta τ η δ ρ I f₀ (n + (d' + 1))
            = resesopIter A_eta g_delta τ η δ ρ I f₀ ((n + d') + 1) := by ring_nf
          _ = resesopIter A_eta g_delta τ η δ ρ I f₀ (n + d') :=
              resesopIter_succ_of_empty A_eta g_delta τ η δ ρ I f₀ hemp'
          _ = resesopIter A_eta g_delta τ η δ ρ I f₀ n := heq'
    refine ⟨heq_iter, ?_⟩
    by_cases hdJ : d < J
    · exact hstop (n + d) (Finset.mem_Ico.mpr ⟨Nat.le_add_right n d, Nat.add_lt_add_left hdJ n⟩)
    · obtain ⟨k, hk_mem, hk_mod⟩ := exists_mem_Ico_modIdx_eq J n (modIdx J (n + d))
      have hk_lt : k < n + d :=
        (Finset.mem_Ico.mp hk_mem).2.trans_le (Nat.add_le_add_left (not_lt.mp hdJ) n)
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (Finset.mem_Ico.mp hk_mem).1
      obtain ⟨heq_k, hemp_k⟩ := ih r (by omega)
      refine Finset.eq_empty_iff_forall_notMem.mpr fun m hm ↦ ?_
      rw [mem_discrepancySet_iff, heq_iter, ← heq_k] at hm
      have hm' : m ∈ discrepancySet A_eta g_delta τ η δ ρ (n + r)
          (resesopIter A_eta g_delta τ η δ ρ I f₀ (n + r)) :=
        mem_discrepancySet_iff.mpr (hk_mod.symm ▸ hm)
      rw [hemp_k] at hm'; exact Finset.notMem_empty m hm'

/-- Stationarity of `resesopIter` from any stopping index `n` onward. -/
theorem resesopIter_eq_of_isStoppedAt
    {A_eta : ∀ j m, X →L[ℝ] Y j m} {g_delta : ∀ j m, Y j m}
    {τ η δ : Fin J → M → ℝ} {ρ : ℝ} {I : ℕ → Finset ℕ} {f₀ : X} {n : ℕ}
    (hstop : IsStoppedAt A_eta g_delta τ η δ ρ I f₀ n) {l : ℕ} (hl : n ≤ l) :
    resesopIter A_eta g_delta τ η δ ρ I f₀ l = resesopIter A_eta g_delta τ η δ ρ I f₀ n :=
  (resesopIter_eq_and_discrepancySet_empty_of_isStoppedAt hstop hl).1

/-- Monotonicity of `IsStoppedAt`: if stopped at `n`, then stopped at every `l ≥ n`. -/
theorem IsStoppedAt.mono
    {A_eta : ∀ j m, X →L[ℝ] Y j m} {g_delta : ∀ j m, Y j m}
    {τ η δ : Fin J → M → ℝ} {ρ : ℝ} {I : ℕ → Finset ℕ} {f₀ : X} {n : ℕ}
    (hstop : IsStoppedAt A_eta g_delta τ η δ ρ I f₀ n) {l : ℕ} (hl : n ≤ l) :
    IsStoppedAt A_eta g_delta τ η δ ρ I f₀ l := fun _ hk ↦
  (resesopIter_eq_and_discrepancySet_empty_of_isStoppedAt hstop
    (le_trans hl (Finset.mem_Ico.mp hk).1)).2

/-- Auxiliary stopping index `n_*` (smallest `n : ℕ` satisfying `IsStoppedAt ... n`, else `0`). -/
noncomputable def auxStoppingIndex (A_eta : ∀ j m, X →L[ℝ] Y j m) (g_delta : ∀ j m, Y j m)
    (τ η δ : Fin J → M → ℝ) (ρ : ℝ) (I : ℕ → Finset ℕ) (f₀ : X) : ℕ := by
  classical exact if h : ∃ n, IsStoppedAt A_eta g_delta τ η δ ρ I f₀ n then Nat.find h else 0

/-- Full-sweep stopping index `r_*` (smallest `r : ℕ` with `IsStoppedAt ... (r * J)`, else `0`). -/
noncomputable def fullStoppingIndex (A_eta : ∀ j m, X →L[ℝ] Y j m) (g_delta : ∀ j m, Y j m)
    (τ η δ : Fin J → M → ℝ) (ρ : ℝ) (I : ℕ → Finset ℕ) (f₀ : X) : ℕ := by
  classical exact if h : ∃ r, IsStoppedAt A_eta g_delta τ η δ ρ I f₀ (r * J) then Nat.find h else 0

/-- When `∃ n, IsStoppedAt ... n`, `auxStoppingIndex` satisfies `IsStoppedAt` and is minimal. -/
theorem isStoppedAt_auxStoppingIndex
    {A_eta : ∀ j m, X →L[ℝ] Y j m} {g_delta : ∀ j m, Y j m}
    {τ η δ : Fin J → M → ℝ} {ρ : ℝ} {I : ℕ → Finset ℕ} {f₀ : X}
    (hex : ∃ n, IsStoppedAt A_eta g_delta τ η δ ρ I f₀ n) :
    IsStoppedAt A_eta g_delta τ η δ ρ I f₀ (auxStoppingIndex A_eta g_delta τ η δ ρ I f₀) ∧
      ∀ m < auxStoppingIndex A_eta g_delta τ η δ ρ I f₀,
        ¬ IsStoppedAt A_eta g_delta τ η δ ρ I f₀ m := by
  classical
  have hdef : auxStoppingIndex A_eta g_delta τ η δ ρ I f₀ = Nat.find hex := by
    rw [auxStoppingIndex]; split_ifs; rfl
  rw [hdef]; exact ⟨Nat.find_spec hex, fun m hm ↦ Nat.find_min hex hm⟩

/-- When `∃ r, IsStoppedAt ... (r * J)`, `fullStoppingIndex * J` satisfies `IsStoppedAt` and
`fullStoppingIndex` is minimal among full cycles. -/
theorem isStoppedAt_fullStoppingIndex
    {A_eta : ∀ j m, X →L[ℝ] Y j m} {g_delta : ∀ j m, Y j m}
    {τ η δ : Fin J → M → ℝ} {ρ : ℝ} {I : ℕ → Finset ℕ} {f₀ : X}
    (hex : ∃ r, IsStoppedAt A_eta g_delta τ η δ ρ I f₀ (r * J)) :
    IsStoppedAt A_eta g_delta τ η δ ρ I f₀ (fullStoppingIndex A_eta g_delta τ η δ ρ I f₀ * J) ∧
      ∀ r < fullStoppingIndex A_eta g_delta τ η δ ρ I f₀,
        ¬ IsStoppedAt A_eta g_delta τ η δ ρ I f₀ (r * J) := by
  classical
  have hdef : fullStoppingIndex A_eta g_delta τ η δ ρ I f₀ = Nat.find hex := by
    rw [fullStoppingIndex]; split_ifs; rfl
  rw [hdef]; exact ⟨Nat.find_spec hex, fun r hr ↦ Nat.find_min hex hr⟩

/-- Existence of a stopped step implies `IsStoppedAt` at `fullStoppingIndex * J` and equality of
the stopped iterates at `fullStoppingIndex * J` and `auxStoppingIndex`. -/
theorem isStoppedAt_fullStoppingIndex_and_eq
    {A_eta : ∀ j m, X →L[ℝ] Y j m} {g_delta : ∀ j m, Y j m}
    {τ η δ : Fin J → M → ℝ} {ρ : ℝ} {I : ℕ → Finset ℕ} {f₀ : X}
    (hex : ∃ n, IsStoppedAt A_eta g_delta τ η δ ρ I f₀ n) :
    IsStoppedAt A_eta g_delta τ η δ ρ I f₀ (fullStoppingIndex A_eta g_delta τ η δ ρ I f₀ * J) ∧
      auxStoppingIndex A_eta g_delta τ η δ ρ I f₀ ≤
        fullStoppingIndex A_eta g_delta τ η δ ρ I f₀ * J ∧
      resesopIter A_eta g_delta τ η δ ρ I f₀ (fullStoppingIndex A_eta g_delta τ η δ ρ I f₀ * J) =
        resesopIter A_eta g_delta τ η δ ρ I f₀ (auxStoppingIndex A_eta g_delta τ η δ ρ I f₀) := by
  obtain ⟨hn_stop, hn_min⟩ := isStoppedAt_auxStoppingIndex hex
  set n_star := auxStoppingIndex A_eta g_delta τ η δ ρ I f₀
  have hex_r : ∃ r, IsStoppedAt A_eta g_delta τ η δ ρ I f₀ (r * J) :=
    ⟨n_star + 1, hn_stop.mono (by nlinarith [NeZero.pos J])⟩
  obtain ⟨hr_stop, _⟩ := isStoppedAt_fullStoppingIndex hex_r
  have hle : n_star ≤ fullStoppingIndex A_eta g_delta τ η δ ρ I f₀ * J := by
    by_contra hlt; exact hn_min _ (not_le.mp hlt) hr_stop
  exact ⟨hr_stop, hle, resesopIter_eq_of_isStoppedAt hn_stop hle⟩

/-! ### 2. Regularized Fejér Descent Lemma -/

/-- Excess inner-product identity `inner ℝ u_n f_n - α_n = ∑ m ∈ D_n, ‖w_{n,m}‖ ^ 2`. -/
theorem inner_resesopDir_sub_resesopAlpha (A_eta : ∀ j m, X →L[ℝ] Y j m)
    (g_delta : ∀ j m, Y j m) (τ η δ : Fin J → M → ℝ) (ρ : ℝ) (I : ℕ → Finset ℕ) (f₀ : X) (n : ℕ) :
    inner ℝ (resesopDir A_eta g_delta τ η δ ρ I f₀ n)
        (resesopIter A_eta g_delta τ η δ ρ I f₀ n) -
      resesopAlpha A_eta g_delta τ η δ ρ I f₀ n =
      ∑ m ∈ discrepancySet A_eta g_delta τ η δ ρ n (resesopIter A_eta g_delta τ η δ ρ I f₀ n),
        ‖resesopWeight A_eta g_delta τ η δ ρ I f₀ n m‖ ^ 2 := by
  classical
  set f_n := resesopIter A_eta g_delta τ η δ ρ I f₀ n
  set D := discrepancySet A_eta g_delta τ η δ ρ n f_n
  rw [resesopDir_def, resesopAlpha_def, sum_inner, ← Finset.sum_sub_distrib]
  refine (Finset.sum_congr rfl (g := fun m ↦ ‖resesopWeight A_eta g_delta τ η δ ρ I f₀ n m‖ ^ 2)
    fun m _ ↦ ?_).trans ?_
  · rw [ContinuousLinearMap.adjoint_inner_left, ← inner_sub_right]
    by_cases hm : m ∈ D
    · rw [← resesopWeight_of_mem hm, real_inner_self_eq_norm_sq]
    · rw [resesopWeight_of_notMem hm, inner_zero_left, norm_zero, zero_pow two_ne_zero]
  · symm
    refine Finset.sum_subset (Finset.subset_univ D) fun m _ hm ↦ ?_
    rw [resesopWeight_of_notMem hm, norm_zero, zero_pow two_ne_zero]

/-- Active-sum formula for `resesopXi` over `discrepancySet`. -/
theorem resesopXi_eq_sum_discrepancySet (A_eta : ∀ j m, X →L[ℝ] Y j m)
    (g_delta : ∀ j m, Y j m) (τ η δ : Fin J → M → ℝ) (ρ : ℝ) (I : ℕ → Finset ℕ) (f₀ : X) (n : ℕ) :
    resesopXi A_eta g_delta τ η δ ρ I f₀ n =
      ∑ m ∈ discrepancySet A_eta g_delta τ η δ ρ n (resesopIter A_eta g_delta τ η δ ρ I f₀ n),
        (δ (modIdx J n) m + η (modIdx J n) m * ρ) *
          ‖resesopWeight A_eta g_delta τ η δ ρ I f₀ n m‖ := by
  classical
  rw [resesopXi_def]; symm
  refine Finset.sum_subset (Finset.subset_univ _) fun m _ hm ↦ ?_
  rw [resesopWeight_of_notMem hm, norm_zero, mul_zero]

/-- Exact stripe-violation excess identity for `(inner ℝ u_n f_n - α_n) - ξ_n` as a sum over
`discrepancySet`. -/
theorem inner_resesopDir_sub_alpha_sub_xi (A_eta : ∀ j m, X →L[ℝ] Y j m)
    (g_delta : ∀ j m, Y j m) (τ η δ : Fin J → M → ℝ) (ρ : ℝ) (I : ℕ → Finset ℕ) (f₀ : X) (n : ℕ) :
    inner ℝ (resesopDir A_eta g_delta τ η δ ρ I f₀ n)
        (resesopIter A_eta g_delta τ η δ ρ I f₀ n) -
      resesopAlpha A_eta g_delta τ η δ ρ I f₀ n - resesopXi A_eta g_delta τ η δ ρ I f₀ n =
      ∑ m ∈ discrepancySet A_eta g_delta τ η δ ρ n (resesopIter A_eta g_delta τ η δ ρ I f₀ n),
        ‖resesopWeight A_eta g_delta τ η δ ρ I f₀ n m‖ *
          (‖resesopWeight A_eta g_delta τ η δ ρ I f₀ n m‖ -
            (δ (modIdx J n) m + η (modIdx J n) m * ρ)) := by
  rw [inner_resesopDir_sub_resesopAlpha, resesopXi_eq_sum_discrepancySet, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun m _ ↦ by ring

/-- Strict positivity of the stripe-violation excess when `discrepancySet` is nonempty. -/
theorem sum_discrepancySet_excess_pos
    {A_eta : ∀ j m, X →L[ℝ] Y j m} {g_delta : ∀ j m, Y j m} {τ η δ : Fin J → M → ℝ} {ρ : ℝ}
    (hτ : ∀ j m, 1 ≤ τ j m) (herr : ∀ j m, 0 ≤ η j m * ρ + δ j m)
    {I : ℕ → Finset ℕ} {f₀ : X} {n : ℕ}
    (hne : (discrepancySet A_eta g_delta τ η δ ρ n
      (resesopIter A_eta g_delta τ η δ ρ I f₀ n)).Nonempty) :
    0 < ∑ m ∈ discrepancySet A_eta g_delta τ η δ ρ n (resesopIter A_eta g_delta τ η δ ρ I f₀ n),
      ‖resesopWeight A_eta g_delta τ η δ ρ I f₀ n m‖ *
        (‖resesopWeight A_eta g_delta τ η δ ρ I f₀ n m‖ -
          (δ (modIdx J n) m + η (modIdx J n) m * ρ)) := by
  refine Finset.sum_pos (fun m hm ↦ ?_) hne
  have hm_lt : τ (modIdx J n) m * (η (modIdx J n) m * ρ + δ (modIdx J n) m) <
      ‖resesopWeight A_eta g_delta τ η δ ρ I f₀ n m‖ := by
    rw [resesopWeight_of_mem hm]; exact mem_discrepancySet_iff.mp hm
  have hw_gt : δ (modIdx J n) m + η (modIdx J n) m * ρ <
      ‖resesopWeight A_eta g_delta τ η δ ρ I f₀ n m‖ := by
    nlinarith [herr (modIdx J n) m, hτ (modIdx J n) m]
  exact mul_pos (by linarith [herr (modIdx J n) m]) (sub_pos.mpr hw_gt)

/-- Active iterates lie strictly in `halfspaceGt u_n (α_n + ξ_n)`. -/
theorem resesopIter_mem_halfspaceGt
    {A_eta : ∀ j m, X →L[ℝ] Y j m} {g_delta : ∀ j m, Y j m} {τ η δ : Fin J → M → ℝ} {ρ : ℝ}
    (hτ : ∀ j m, 1 ≤ τ j m) (herr : ∀ j m, 0 ≤ η j m * ρ + δ j m)
    {I : ℕ → Finset ℕ} {f₀ : X} {n : ℕ}
    (hne : (discrepancySet A_eta g_delta τ η δ ρ n
      (resesopIter A_eta g_delta τ η δ ρ I f₀ n)).Nonempty) :
    resesopIter A_eta g_delta τ η δ ρ I f₀ n ∈
      halfspaceGt (resesopDir A_eta g_delta τ η δ ρ I f₀ n)
        (resesopAlpha A_eta g_delta τ η δ ρ I f₀ n + resesopXi A_eta g_delta τ η δ ρ I f₀ n) := by
  rw [mem_halfspaceGt_iff]
  have hpos := sum_discrepancySet_excess_pos hτ herr hne
  rw [← inner_resesopDir_sub_alpha_sub_xi] at hpos; linarith

/-- Nonvanishing of `resesopDir ... n` when `discrepancySet` and the single stripe are nonempty. -/
theorem resesopDir_ne_zero
    {A_eta : ∀ j m, X →L[ℝ] Y j m} {g_delta : ∀ j m, Y j m} {τ η δ : Fin J → M → ℝ} {ρ : ℝ}
    (hτ : ∀ j m, 1 ≤ τ j m) (herr : ∀ j m, 0 ≤ η j m * ρ + δ j m)
    {I : ℕ → Finset ℕ} {f₀ : X} {n : ℕ}
    (hstripe : (stripe (resesopDir A_eta g_delta τ η δ ρ I f₀ n)
      (resesopAlpha A_eta g_delta τ η δ ρ I f₀ n)
      (resesopXi A_eta g_delta τ η δ ρ I f₀ n)).Nonempty)
    (hne : (discrepancySet A_eta g_delta τ η δ ρ n
      (resesopIter A_eta g_delta τ η δ ρ I f₀ n)).Nonempty) :
    resesopDir A_eta g_delta τ η δ ρ I f₀ n ≠ 0 := by
  intro hzero
  obtain ⟨z, hz⟩ := hstripe
  have hf_gt := mem_halfspaceGt_iff.mp (resesopIter_mem_halfspaceGt hτ herr hne)
  rw [mem_stripe_iff, hzero, inner_zero_left, zero_sub, abs_neg, abs_le] at hz
  rw [hzero, inner_zero_left] at hf_gt; linarith

/-- Regularized Pythagorean Fejér contraction of `resesopIter` toward every
`z ∈ semiDiscreteSolSet A g ∩ Metric.closedBall 0 ρ`. -/
theorem norm_resesopIter_succ_sub_sq_add_le
    {A A_eta : ∀ j m, X →L[ℝ] Y j m} {g g_delta : ∀ j m, Y j m}
    (τ : Fin J → M → ℝ) {η δ : Fin J → M → ℝ} {ρ : ℝ}
    (hA : ∀ j m, ‖A_eta j m - A j m‖ ≤ η j m) (hg : ∀ j m, ‖g_delta j m - g j m‖ ≤ δ j m)
    (hη : ∀ j m, 0 ≤ η j m) (I : ℕ → Finset ℕ) (f₀ : X) (n : ℕ)
    {z : X} (hz : z ∈ semiDiscreteSolSet A g ∩ Metric.closedBall 0 ρ) :
    ‖resesopIter A_eta g_delta τ η δ ρ I f₀ (n + 1) - z‖ ^ 2 +
      ‖resesopIter A_eta g_delta τ η δ ρ I f₀ (n + 1) -
        resesopIter A_eta g_delta τ η δ ρ I f₀ n‖ ^ 2 ≤
      ‖resesopIter A_eta g_delta τ η δ ρ I f₀ n - z‖ ^ 2 := by
  classical
  by_cases hne : (discrepancySet A_eta g_delta τ η δ ρ n
      (resesopIter A_eta g_delta τ η δ ρ I f₀ n)).Nonempty
  · have hstep := resesopIter_succ_of_nonempty hA hg hη ⟨z, hz⟩ I f₀ hne
    dsimp only at hstep
    rw [hstep, norm_sub_rev _ (resesopIter A_eta g_delta τ η δ ρ I f₀ n)]
    exact MonotoneEquation.norm_hilbertProjection_sub_sq_add_le _
      (isClosed_resesopStripeSet A_eta g_delta τ η δ ρ I f₀ n).isComplete
      (convex_resesopStripeSet A_eta g_delta τ η δ ρ I f₀ n) _
      (semiDiscreteSolSet_inter_closedBall_subset_resesopStripeSet τ hA hg hη I f₀ n hz)
  · rw [resesopIter_succ_of_empty A_eta g_delta τ η δ ρ I f₀
      (Finset.not_nonempty_iff_eq_empty.mp hne), sub_self, norm_zero, zero_pow two_ne_zero,
      add_zero]

/-- Exact SESOP-Kaczmarz Pythagorean Fejér contraction toward every `z ∈ semiDiscreteSolSet A g`
with no ball restriction. -/
theorem norm_sesopKaczmarzIter_succ_sub_sq_add_le
    (A : ∀ j m, X →L[ℝ] Y j m) (g : ∀ j m, Y j m) (I : ℕ → Finset ℕ) (f₀ : X) (n : ℕ)
    {z : X} (hz : z ∈ semiDiscreteSolSet A g) :
    ‖sesopKaczmarzIter A g I f₀ (n + 1) - z‖ ^ 2 +
      ‖sesopKaczmarzIter A g I f₀ (n + 1) - sesopKaczmarzIter A g I f₀ n‖ ^ 2 ≤
      ‖sesopKaczmarzIter A g I f₀ n - z‖ ^ 2 := by
  classical
  rw [sesopKaczmarzIter_def, sesopKaczmarzIter_def]
  by_cases hne : (discrepancySet A g (fun _ _ ↦ 1) 0 0 0 n
      (resesopIter A g (fun _ _ ↦ 1) 0 0 0 I f₀ n)).Nonempty
  · have hz_S := semiDiscreteSolSet_subset_sesop_stripeSet A g I f₀ n hz
    rw [resesopIter_succ_eq_hilbertProjection A g (fun _ _ ↦ 1) 0 0 0 I f₀ hne ⟨z, hz_S⟩,
      norm_sub_rev _ (resesopIter A g (fun _ _ ↦ 1) 0 0 0 I f₀ n)]
    exact MonotoneEquation.norm_hilbertProjection_sub_sq_add_le ⟨z, hz_S⟩
      (isClosed_resesopStripeSet A g (fun _ _ ↦ 1) 0 0 0 I f₀ n).isComplete
      (convex_resesopStripeSet A g (fun _ _ ↦ 1) 0 0 0 I f₀ n) _ hz_S
  · rw [resesopIter_succ_of_empty A g (fun _ _ ↦ 1) 0 0 0 I f₀
      (Finset.not_nonempty_iff_eq_empty.mp hne), sub_self, norm_zero, zero_pow two_ne_zero,
      add_zero]

/-- Explicit single-stripe lower bound on `‖f_{n+1} - f_n‖` when `n ∈ I n` and `discrepancySet` is
nonempty. -/
theorem le_norm_resesopIter_succ_sub
    {A A_eta : ∀ j m, X →L[ℝ] Y j m} {g g_delta : ∀ j m, Y j m}
    {τ η δ : Fin J → M → ℝ} {ρ : ℝ}
    (hA : ∀ j m, ‖A_eta j m - A j m‖ ≤ η j m) (hg : ∀ j m, ‖g_delta j m - g j m‖ ≤ δ j m)
    (hτ : ∀ j m, 1 ≤ τ j m) (hη : ∀ j m, 0 ≤ η j m) (hδ : ∀ j m, 0 ≤ δ j m) (hρ : 0 ≤ ρ)
    (hsol : (semiDiscreteSolSet A g ∩ Metric.closedBall 0 ρ).Nonempty)
    {I : ℕ → Finset ℕ} (f₀ : X) {n : ℕ} (hn_mem : n ∈ I n)
    (hne : (discrepancySet A_eta g_delta τ η δ ρ n
      (resesopIter A_eta g_delta τ η δ ρ I f₀ n)).Nonempty) :
    let u_n := resesopDir A_eta g_delta τ η δ ρ I f₀ n
    let α_n := resesopAlpha A_eta g_delta τ η δ ρ I f₀ n
    let ξ_n := resesopXi A_eta g_delta τ η δ ρ I f₀ n
    let f_n := resesopIter A_eta g_delta τ η δ ρ I f₀ n
    ‖projStripe u_n α_n ξ_n f_n - f_n‖ =
      (∑ m ∈ discrepancySet A_eta g_delta τ η δ ρ n f_n,
        ‖resesopWeight A_eta g_delta τ η δ ρ I f₀ n m‖ *
          (‖resesopWeight A_eta g_delta τ η δ ρ I f₀ n m‖ -
            (δ (modIdx J n) m + η (modIdx J n) m * ρ))) / ‖u_n‖ ∧
    ‖projStripe u_n α_n ξ_n f_n - f_n‖ ≤
      ‖resesopIter A_eta g_delta τ η δ ρ I f₀ (n + 1) - f_n‖ := by
  dsimp only
  set u_n := resesopDir A_eta g_delta τ η δ ρ I f₀ n
  set α_n := resesopAlpha A_eta g_delta τ η δ ρ I f₀ n
  set ξ_n := resesopXi A_eta g_delta τ η δ ρ I f₀ n
  set f_n := resesopIter A_eta g_delta τ η δ ρ I f₀ n
  have herr : ∀ j m, 0 ≤ η j m * ρ + δ j m := fun j m ↦
    add_nonneg (mul_nonneg (hη j m) hρ) (hδ j m)
  have hξ : 0 ≤ ξ_n := resesopXi_nonneg A_eta g_delta τ (fun j m ↦ by linarith [herr j m]) I f₀ n
  have hu_ne : u_n ≠ 0 := resesopDir_ne_zero hτ herr
    (hsol.mono (semiDiscreteSolSet_inter_closedBall_subset_stripe τ hA hg hη I f₀ n)) hne
  have hf_gt : f_n ∈ halfspaceGt u_n (α_n + ξ_n) := resesopIter_mem_halfspaceGt hτ herr hne
  have hexcess_pos : 0 < inner ℝ u_n f_n - α_n - ξ_n := by linarith [mem_halfspaceGt_iff.mp hf_gt]
  refine ⟨?_, ?_⟩
  · rw [norm_projStripe_sub_self hu_ne α_n hξ f_n, abs_of_nonneg (by linarith),
      max_eq_left hexcess_pos.le, inner_resesopDir_sub_alpha_sub_xi]
  · have hstep := resesopIter_succ_of_nonempty hA hg hη hsol I f₀ hne
    dsimp only at hstep
    have hmem_stripe : resesopIter A_eta g_delta τ η δ ρ I f₀ (n + 1) ∈ stripe u_n α_n ξ_n := by
      have hp := GameTheory.hilbertProjection_mem (resesopStripeSet A_eta g_delta τ η δ ρ I f₀ n)
        (hsol.mono (semiDiscreteSolSet_inter_closedBall_subset_resesopStripeSet τ hA hg hη I f₀ n))
        (isClosed_resesopStripeSet A_eta g_delta τ η δ ρ I f₀ n).isComplete
        (convex_resesopStripeSet A_eta g_delta τ η δ ρ I f₀ n) f_n
      rw [← hstep, resesopStripeSet_def, mem_stripeInter_iff] at hp
      exact mem_stripe_iff.mpr (hp n (Finset.mem_filter.mpr ⟨hn_mem, le_rfl⟩))
    have hpyth := norm_projStripe_sub_sq_add_le hu_ne f_n hmem_stripe
    rw [norm_sub_rev f_n] at hpyth
    nlinarith [norm_nonneg (projStripe u_n α_n ξ_n f_n - f_n),
      norm_nonneg (resesopIter A_eta g_delta τ η δ ρ I f₀ (n + 1) - f_n),
      sq_nonneg ‖projStripe u_n α_n ξ_n f_n - resesopIter A_eta g_delta τ η δ ρ I f₀ (n + 1)‖]

/-! ### 3. Strong Convergence of SESOP-Kaczmarz in Arbitrary Real Hilbert Spaces -/

/-- Harmonic-series subsequence extraction: for any nonnegative summable sequence `S : ℕ → ℝ`,
there exists a strictly increasing sequence `φ : ℕ → ℕ` with `(φ k : ℝ) * S (φ k) → 0`. -/
private lemma exists_strictMono_mul_tendsto_zero {S : ℕ → ℝ} (hpos : ∀ n, 0 ≤ S n)
    (hsum : Summable S) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun k ↦ (φ k : ℝ) * S (φ k)) atTop (𝓝 0) := by
  refine MonotoneEquation.exists_strictMono_tendsto_zero_of_not_eventually_le
    (fun n ↦ mul_nonneg (Nat.cast_nonneg n) (hpos n)) ?_
  rintro ⟨ε, hε, N, hN⟩
  let K := max N 1
  have hle : ∀ k : ℕ, ε * (1 / ((k + K : ℕ) : ℝ)) ≤ S (k + K) := fun k ↦ by
    have hk_pos : (0 : ℝ) < ((k + K : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one
        ((le_max_right N 1).trans (Nat.le_add_left K k)))
    have hmul := hN (k + K) ((le_max_left N 1).trans (Nat.le_add_left K k))
    rw [mul_one_div, div_le_iff₀ hk_pos]; linarith
  have hsum_shift : Summable (fun k : ℕ ↦ ε * (1 / ((k + K : ℕ) : ℝ))) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) hle ((summable_nat_add_iff K).mpr hsum)
  have hsum_harm : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k + K : ℕ) : ℝ)) :=
    (hsum_shift.mul_left ε⁻¹).congr fun k ↦ by rw [← mul_assoc, inv_mul_cancel₀ hε.ne', one_mul]
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff K).mp hsum_harm)

omit [InnerProductSpace ℝ X] [CompleteSpace X] [∀ j m, CompleteSpace (Y j m)]
  [NeZero J] [Fintype M] in
private lemma norm_shift_le_sum_range (f : ℕ → X) (n : ℕ) :
    ∀ r : ℕ, ‖f (n + r) - f n‖ ≤ ∑ l ∈ Finset.range r, ‖f (n + l + 1) - f (n + l)‖
  | 0 => by simp
  | r + 1 => by
      have hsplit : f (n + (r + 1)) - f n = (f (n + r) - f n) + (f (n + r + 1) - f (n + r)) := by
        have : n + (r + 1) = n + r + 1 := by omega
        rw [this]; abel
      rw [hsplit, Finset.sum_range_succ]
      exact (norm_add_le _ _).trans (add_le_add_left (norm_shift_le_sum_range f n r) _)

omit [∀ j m, NormedAddCommGroup (Y j m)] [∀ j m, InnerProductSpace ℝ (Y j m)]
  [∀ j m, CompleteSpace (Y j m)] [NeZero J] [Fintype M] in
private lemma surjective_inclusionInDoubleDual_hilbert :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X) := fun Φ ↦ by
  let e : X ≃L[ℝ] StrongDual ℝ X := (InnerProductSpace.toDual ℝ X).toContinuousLinearEquiv
  let x : X := e.symm (Φ.comp e.toContinuousLinearMap)
  refine ⟨x, ContinuousLinearMap.ext fun φ ↦ ?_⟩
  have hφ : φ = e (e.symm φ) := (e.apply_symm_apply φ).symm
  conv_lhs => rw [hφ]
  conv_rhs => rw [hφ]
  change (InnerProductSpace.toDual ℝ X (e.symm φ)) x = (Φ.comp e.toContinuousLinearMap) (e.symm φ)
  simp only [InnerProductSpace.toDual_apply_apply]; rw [real_inner_comm]
  exact DFunLike.congr_fun (e.apply_symm_apply (Φ.comp e.toContinuousLinearMap)) (e.symm φ)

private lemma summable_sesop_full_residual_sq
    (A : ∀ j m, X →L[ℝ] Y j m) (g : ∀ j m, Y j m) {I : ℕ → Finset ℕ} (f₀ : X)
    (hsol : (semiDiscreteSolSet A g).Nonempty) (hn_mem : ∀ n, n ∈ I n) :
    Summable fun n ↦ ∑ j : Fin J, ∑ m : M,
      ‖A j m (sesopKaczmarzIter A g I f₀ n) - g j m‖ ^ 2 := by
  obtain ⟨z₀, hz₀⟩ := hsol
  let f := sesopKaczmarzIter A g I f₀
  have hdec : ∀ n, ‖f (n + 1) - z₀‖ ^ 2 ≤ ‖f n - z₀‖ ^ 2 - ‖f (n + 1) - f n‖ ^ 2 := fun n ↦ by
    linarith [norm_sesopKaczmarzIter_succ_sub_sq_add_le A g I f₀ n hz₀]
  have hsum_diff : Summable fun n ↦ ‖f (n + 1) - f n‖ ^ 2 :=
    MonotoneEquation.summable_of_fejer_decrease (fun _ ↦ sq_nonneg _) hdec
  let C_op : ℝ := 1 + ∑ j : Fin J, ∑ m : M, ‖A j m‖ ^ 2
  let R_step : ℕ → ℝ := fun n ↦ ∑ m : M, ‖A (modIdx J n) m (f n) - g (modIdx J n) m‖ ^ 2
  have hR_le : ∀ n, R_step n ≤ C_op * ‖f (n + 1) - f n‖ ^ 2 := fun n ↦ by
    classical
    let j := modIdx J n
    let D := discrepancySet A g (fun _ _ ↦ 1) 0 0 0 n (f n)
    by_cases hne : D.Nonempty
    · let u_n := sesopDir A g I f₀ n
      have hdir_sq : ‖u_n‖ ^ 2 ≤ C_op * R_step n := by
        have hu_le : ‖u_n‖ ≤ ∑ m : M, ‖A j m‖ * ‖A j m (f n) - g j m‖ := by
          dsimp only [u_n]; rw [sesopDir_eq_sum]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
          have hadj : ‖(A j m).adjoint‖ = ‖A j m‖ := ContinuousLinearMap.adjoint.norm_map _
          exact ((A j m).adjoint.le_opNorm _).trans (by rw [hadj])
        have hcs : (∑ m : M, ‖A j m‖ * ‖A j m (f n) - g j m‖) ^ 2 ≤
            (∑ m : M, ‖A j m‖ ^ 2) * R_step n :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
        have hsq : ‖u_n‖ ^ 2 ≤ (∑ m : M, ‖A j m‖ * ‖A j m (f n) - g j m‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hu_le 2
        have hsub_sum : ∑ m : M, ‖A j m‖ ^ 2 ≤ C_op := by
          have h1 : ∑ m : M, ‖A j m‖ ^ 2 ≤ ∑ j' : Fin J, ∑ m : M, ‖A j' m‖ ^ 2 :=
            Finset.single_le_sum (f := fun j' : Fin J ↦ ∑ m : M, ‖A j' m‖ ^ 2)
              (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
          dsimp only [C_op]; linarith
        nlinarith [Finset.sum_nonneg fun m (_ : m ∈ Finset.univ) ↦
          sq_nonneg ‖A j m (f n) - g j m‖]
      have hz_S := semiDiscreteSolSet_subset_sesop_stripeSet A g I f₀ n hz₀
      have hstep := resesopIter_succ_eq_hilbertProjection A g (fun _ _ ↦ 1) 0 0 0 I f₀ hne
        ⟨z₀, hz_S⟩
      have hmem_stripe : f (n + 1) ∈ stripe u_n (sesopAlpha A g I f₀ n) 0 := by
        have hp := GameTheory.hilbertProjection_mem
          (resesopStripeSet A g (fun _ _ ↦ 1) 0 0 0 I f₀ n) ⟨z₀, hz_S⟩
          (isClosed_resesopStripeSet A g (fun _ _ ↦ 1) 0 0 0 I f₀ n).isComplete
          (convex_resesopStripeSet A g (fun _ _ ↦ 1) 0 0 0 I f₀ n)
          (resesopIter A g (fun _ _ ↦ 1) 0 0 0 I f₀ n)
        rw [← hstep, resesopStripeSet_def, mem_stripeInter_iff] at hp
        have hn' := hp n (Finset.mem_filter.mpr ⟨hn_mem n, le_rfl⟩)
        rwa [← sesopDir_def, ← sesopAlpha_def, resesopXi_zero_err_eq, ← mem_stripe_iff] at hn'
      have hu_ne : u_n ≠ 0 := by
        dsimp only [u_n]; rw [sesopDir_def]
        refine resesopDir_ne_zero (fun _ _ ↦ le_rfl) (fun _ _ ↦ by simp) ?_ hne
        exact ⟨z₀, by simpa [sesopDir_def, sesopAlpha_def] using
          semiDiscreteSolSet_subset_sesop_stripe A g I f₀ n hz₀⟩
      have hf_gt : f n ∈ halfspaceGt u_n (sesopAlpha A g I f₀ n + 0) := by
        have hm := resesopIter_mem_halfspaceGt (fun _ _ ↦ le_rfl) (fun _ _ ↦ by simp) hne
        rwa [← sesopDir_def, ← sesopAlpha_def, resesopXi_zero_err_eq, ← sesopKaczmarzIter_def]
          at hm
      have hexcess : inner ℝ u_n (f n) - sesopAlpha A g I f₀ n = R_step n := by
        have hid := inner_resesopDir_sub_resesopAlpha A g (fun _ _ ↦ 1) 0 0 0 I f₀ n
        rw [← sesopDir_def, ← sesopAlpha_def, ← sesopKaczmarzIter_def] at hid
        dsimp only [u_n, f, R_step]; rw [hid]
        refine (Finset.sum_subset (Finset.subset_univ D) fun m _ hm ↦ ?_).trans
          (Finset.sum_congr rfl fun m _ ↦ by rw [sesopWeight_eq_sub])
        rw [resesopWeight_of_notMem hm, norm_zero, zero_pow two_ne_zero]
      have hR_pos : 0 < R_step n := by linarith [mem_halfspaceGt_iff.mp hf_gt]
      have hproj_norm : ‖projStripe u_n (sesopAlpha A g I f₀ n) 0 (f n) - f n‖ =
          R_step n / ‖u_n‖ := by
        rw [norm_projStripe_sub_self hu_ne _ le_rfl (f n), hexcess, abs_of_pos hR_pos, sub_zero,
          max_eq_left hR_pos.le]
      have hpyth := norm_projStripe_sub_sq_add_le hu_ne (f n) hmem_stripe
      rw [norm_sub_rev (f n), hproj_norm, div_pow] at hpyth
      have hu2_pos : 0 < ‖u_n‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu_ne)
      have hmul : R_step n ^ 2 ≤ ‖u_n‖ ^ 2 * ‖f (n + 1) - f n‖ ^ 2 := by
        have hle : R_step n ^ 2 / ‖u_n‖ ^ 2 ≤ ‖f (n + 1) - f n‖ ^ 2 := by
          linarith [sq_nonneg ‖projStripe u_n (sesopAlpha A g I f₀ n) 0 (f n) - f (n + 1)‖]
        rwa [div_le_iff₀ hu2_pos, mul_comm] at hle
      nlinarith [sq_nonneg ‖f (n + 1) - f n‖]
    · have hzero : R_step n = 0 := Finset.sum_eq_zero fun m _ ↦ by
        have hm : m ∉ D := by rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
        rw [mem_discrepancySet_zero_iff, not_lt] at hm
        rw [le_antisymm hm (norm_nonneg _), zero_pow two_ne_zero]
      have hC_pos : 0 ≤ C_op := add_nonneg zero_le_one
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      rw [hzero]; exact mul_nonneg hC_pos (sq_nonneg _)
  have hsum_R : Summable R_step :=
    Summable.of_nonneg_of_le (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hR_le
      (hsum_diff.mul_left C_op)
  let B : ℕ → ℝ := fun n ↦
    2 * (J : ℝ) * (∑ r ∈ Finset.range J, R_step (n + r)) +
      2 * C_op * (J : ℝ) * ∑ l ∈ Finset.range J, ‖f (n + l + 1) - f (n + l)‖ ^ 2
  have hsum_B : Summable B := by
    have h1 : Summable fun n ↦ ∑ r ∈ Finset.range J, R_step (n + r) :=
      summable_sum fun r _ ↦ (summable_nat_add_iff r).mpr hsum_R
    have h2 : Summable fun n ↦ ∑ l ∈ Finset.range J, ‖f (n + l + 1) - f (n + l)‖ ^ 2 :=
      summable_sum fun l _ ↦ (summable_nat_add_iff l).mpr hsum_diff
    exact (h1.mul_left (2 * (J : ℝ))).add (h2.mul_left (2 * C_op * (J : ℝ)))
  refine Summable.of_nonneg_of_le
    (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (fun n ↦ ?_)
    hsum_B
  have hj_bound : ∀ j : Fin J, ∑ m : M, ‖A j m (f n) - g j m‖ ^ 2 ≤
      2 * (∑ r ∈ Finset.range J, R_step (n + r)) +
        2 * (∑ m : M, ‖A j m‖ ^ 2) * (J : ℝ) *
          ∑ l ∈ Finset.range J, ‖f (n + l + 1) - f (n + l)‖ ^ 2 := fun j ↦ by
    obtain ⟨k, hk_mem, hk_mod⟩ := exists_mem_Ico_modIdx_eq J n j
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (Finset.mem_Ico.mp hk_mem).1
    have hr_lt : r < J := by linarith [(Finset.mem_Ico.mp hk_mem).2]
    have hshift_sq : ‖f (n + r) - f n‖ ^ 2 ≤
        (J : ℝ) * ∑ l ∈ Finset.range J, ‖f (n + l + 1) - f (n + l)‖ ^ 2 := by
      have h1 := (norm_shift_le_sum_range f n r).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hr_lt.le) fun _ _ _ ↦
          norm_nonneg _)
      have h2 : (∑ l ∈ Finset.range J, ‖f (n + l + 1) - f (n + l)‖) ^ 2 ≤
          (J : ℝ) * ∑ l ∈ Finset.range J, ‖f (n + l + 1) - f (n + l)‖ ^ 2 := by
        simpa using Finset.sum_mul_sq_le_sq_mul_sq (Finset.range J) (fun _ ↦ (1 : ℝ))
          (fun l ↦ ‖f (n + l + 1) - f (n + l)‖)
      exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
    have hR_sub : ∑ m : M, ‖A j m (f (n + r)) - g j m‖ ^ 2 ≤
        ∑ r' ∈ Finset.range J, R_step (n + r') := by
      have heq : ∑ m : M, ‖A j m (f (n + r)) - g j m‖ ^ 2 = R_step (n + r) := by
        dsimp only [R_step]; rw [hk_mod]
      rw [heq]
      exact Finset.single_le_sum (f := fun r' ↦ R_step (n + r'))
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_range.mpr hr_lt)
    have hterm : ∀ m : M, ‖A j m (f n) - g j m‖ ^ 2 ≤
        2 * ‖A j m (f (n + r)) - g j m‖ ^ 2 + 2 * ‖A j m‖ ^ 2 * ‖f (n + r) - f n‖ ^ 2 :=
      fun m ↦ by
        have hsplit : A j m (f n) - g j m =
            (A j m (f (n + r)) - g j m) - A j m (f (n + r) - f n) := by rw [map_sub]; abel
        have htri : ‖A j m (f n) - g j m‖ ≤
            ‖A j m (f (n + r)) - g j m‖ + ‖A j m‖ * ‖f (n + r) - f n‖ := by
          rw [hsplit]
          exact (norm_sub_le _ _).trans (add_le_add_right ((A j m).le_opNorm _) _)
        have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
        nlinarith [sq_nonneg (‖A j m (f (n + r)) - g j m‖ - ‖A j m‖ * ‖f (n + r) - f n‖)]
    calc ∑ m : M, ‖A j m (f n) - g j m‖ ^ 2
        ≤ ∑ m : M, (2 * ‖A j m (f (n + r)) - g j m‖ ^ 2 +
            2 * ‖A j m‖ ^ 2 * ‖f (n + r) - f n‖ ^ 2) := Finset.sum_le_sum fun m _ ↦ hterm m
      _ = 2 * (∑ m : M, ‖A j m (f (n + r)) - g j m‖ ^ 2) +
            2 * (∑ m : M, ‖A j m‖ ^ 2) * ‖f (n + r) - f n‖ ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ 2 * (∑ r' ∈ Finset.range J, R_step (n + r')) +
            2 * (∑ m : M, ‖A j m‖ ^ 2) *
              ((J : ℝ) * ∑ l ∈ Finset.range J, ‖f (n + l + 1) - f (n + l)‖ ^ 2) :=
          add_le_add (mul_le_mul_of_nonneg_left hR_sub zero_le_two)
            (mul_le_mul_of_nonneg_left hshift_sq
              (mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))
      _ = _ := by ring
  calc ∑ j : Fin J, ∑ m : M, ‖A j m (f n) - g j m‖ ^ 2
      ≤ ∑ j : Fin J, (2 * (∑ r ∈ Finset.range J, R_step (n + r)) +
          2 * (∑ m : M, ‖A j m‖ ^ 2) * (J : ℝ) *
            ∑ l ∈ Finset.range J, ‖f (n + l + 1) - f (n + l)‖ ^ 2) :=
        Finset.sum_le_sum fun j _ ↦ hj_bound j
    _ = 2 * (J : ℝ) * (∑ r ∈ Finset.range J, R_step (n + r)) +
          2 * (∑ j : Fin J, ∑ m : M, ‖A j m‖ ^ 2) * (J : ℝ) *
            ∑ l ∈ Finset.range J, ‖f (n + l + 1) - f (n + l)‖ ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        have hfactor : ∑ j : Fin J, 2 * (∑ m : M, ‖A j m‖ ^ 2) * (J : ℝ) *
              ∑ l ∈ Finset.range J, ‖f (n + l + 1) - f (n + l)‖ ^ 2 =
            (∑ j : Fin J, ∑ m : M, ‖A j m‖ ^ 2) *
              (2 * (J : ℝ) * ∑ l ∈ Finset.range J, ‖f (n + l + 1) - f (n + l)‖ ^ 2) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hfactor]; ring
    _ ≤ B n := by
        dsimp only [B, C_op]
        have hnonneg : 0 ≤ (J : ℝ) * ∑ l ∈ Finset.range J, ‖f (n + l + 1) - f (n + l)‖ ^ 2 :=
          mul_nonneg (Nat.cast_nonneg J) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        nlinarith

/-- **Strong convergence of SESOP-Kaczmarz in arbitrary real Hilbert spaces**: when
`semiDiscreteSolSet A g` is nonempty, the history window `I n` has bounded length `N ≥ 1` with
`n ∈ I n`, and the dual optimization coefficients satisfy `|t_{n,i}| ≤ t_bound`, the iterate
sequence `sesopKaczmarzIter A g I f₀` converges strongly in `X` to the metric projection of `f₀`
onto `semiDiscreteSolSet A g`. -/
theorem tendsto_sesopKaczmarzIter
    (A : ∀ j m, X →L[ℝ] Y j m) (g : ∀ j m, Y j m) (I : ℕ → Finset ℕ) (f₀ : X)
    (hsol : (semiDiscreteSolSet A g).Nonempty)
    (hI : ∃ N ≥ 1, ∀ n, (∀ i ∈ I n, n + 1 - N ≤ i ∧ i ≤ n) ∧ n ∈ I n)
    (ht : ∃ t_bound > 0, ∀ n, ∃ t : ℕ → ℝ, (∀ i ∉ I n, t i = 0) ∧
      (∀ i ∈ I n, |t i| ≤ t_bound) ∧
      sesopKaczmarzIter A g I f₀ (n + 1) =
        sesopKaczmarzIter A g I f₀ n - ∑ i ∈ I n, t i • sesopDir A g I f₀ i) :
    Tendsto (sesopKaczmarzIter A g I f₀) atTop
      (𝓝 (GameTheory.hilbertProjection (semiDiscreteSolSet A g) hsol
        (isClosed_semiDiscreteSolSet A g).isComplete (convex_semiDiscreteSolSet A g) f₀)) := by
  obtain ⟨N, hN_ge, hI_spec⟩ := hI
  obtain ⟨t_bound, ht_pos, ht_spec⟩ := ht
  choose t _ ht_le ht_step using ht_spec
  let f := sesopKaczmarzIter A g I f₀
  let u := sesopDir A g I f₀
  have hfejer : Metric.IsFejerMonotone (semiDiscreteSolSet A g) f := fun z hz n ↦ by
    rw [dist_eq_norm, dist_eq_norm]
    have h := norm_sesopKaczmarzIter_succ_sub_sq_add_le A g I f₀ n hz
    nlinarith [norm_nonneg (f (n + 1) - z), norm_nonneg (f n - z), sq_nonneg ‖f (n + 1) - f n‖]
  let S : ℕ → ℝ := fun n ↦ ∑ j : Fin J, ∑ m : M, ‖A j m (f n) - g j m‖ ^ 2
  have hS_nonneg : ∀ n, 0 ≤ S n := fun _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hS_sum : Summable S :=
    summable_sesop_full_residual_sq A g f₀ hsol (fun n ↦ (hI_spec n).2)
  obtain ⟨φ, hφ_mono, hφ_lim⟩ := exists_strictMono_mul_tendsto_zero hS_nonneg hS_sum
  obtain ⟨z₀, hz₀⟩ := id hsol
  have hK_comp : IsCompact (toWeakSpace ℝ X '' Metric.closedBall z₀ ‖f₀ - z₀‖) :=
    TauCeti.isCompact_toWeakSpace_closedBall surjective_inclusionInDoubleDual_hilbert z₀ ‖f₀ - z₀‖
  have hf_ball : ∀ n, f n ∈ Metric.closedBall z₀ ‖f₀ - z₀‖ := fun n ↦ by
    rw [Metric.mem_closedBall]
    exact (antitone_nat_of_succ_le (f := fun k ↦ dist (f k) z₀) (hfejer z₀ hz₀)
      (Nat.zero_le n)).trans_eq (dist_eq_norm f₀ z₀)
  obtain ⟨_, ⟨f_tilde, _, rfl⟩, σ, hσ_mono, hweak⟩ :=
    TauCeti.isSeqCompact_toWeakSpace_of_isCompact hK_comp
      (x := fun k ↦ toWeakSpace ℝ X (f (φ k))) (fun k ↦ mem_image_of_mem _ (hf_ball (φ k)))
  let ψ : ℕ → ℕ := φ ∘ σ
  have hψ_mono : StrictMono ψ := hφ_mono.comp hσ_mono
  have hψ_lim : Tendsto (fun l ↦ (ψ l : ℝ) * S (ψ l)) atTop (𝓝 0) :=
    hφ_lim.comp hσ_mono.tendsto_atTop
  have hf_tilde_sol : f_tilde ∈ semiDiscreteSolSet A g :=
    mem_semiDiscreteSolSet_iff.mpr fun j m ↦ by
      refine sub_eq_zero.mp (ext_inner_left ℝ fun w ↦ ?_)
      rw [inner_zero_right]
      have hconv : Tendsto (fun l ↦ inner ℝ ((A j m).adjoint w) (f (ψ l))) atTop
          (𝓝 (inner ℝ ((A j m).adjoint w) f_tilde)) :=
        (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hweak)
          (innerSL ℝ ((A j m).adjoint w))
      have hres_zero : Tendsto (fun l ↦ inner ℝ w (A j m (f (ψ l)) - g j m)) atTop (𝓝 0) := by
        refine squeeze_zero_norm (a := fun l ↦ ‖w‖ * Real.sqrt (S (ψ l))) (fun l ↦ ?_) ?_
        · calc ‖inner ℝ w (A j m (f (ψ l)) - g j m)‖
              ≤ ‖w‖ * ‖A j m (f (ψ l)) - g j m‖ := norm_inner_le_norm _ _
            _ ≤ ‖w‖ * Real.sqrt (S (ψ l)) := by
                refine mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le ?_) (norm_nonneg w)
                have h1 : ‖A j m (f (ψ l)) - g j m‖ ^ 2 ≤
                    ∑ m' : M, ‖A j m' (f (ψ l)) - g j m'‖ ^ 2 :=
                  Finset.single_le_sum (f := fun m' ↦ ‖A j m' (f (ψ l)) - g j m'‖ ^ 2)
                    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ m)
                exact h1.trans (Finset.single_le_sum
                  (f := fun j' ↦ ∑ m' : M, ‖A j' m' (f (ψ l)) - g j' m'‖ ^ 2)
                  (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j))
        · have hS0 : Tendsto (fun l ↦ S (ψ l)) atTop (𝓝 0) :=
            hS_sum.tendsto_atTop_zero.comp hψ_mono.tendsto_atTop
          simpa using ((Real.continuous_sqrt.tendsto 0).comp hS0).const_mul ‖w‖
      have hsub : Tendsto (fun l ↦ inner ℝ w (A j m (f (ψ l)) - g j m)) atTop
          (𝓝 (inner ℝ w (A j m f_tilde - g j m))) := by
        have htarget : inner ℝ ((A j m).adjoint w) f_tilde - inner ℝ w (g j m) =
            inner ℝ w (A j m f_tilde - g j m) := by
          rw [ContinuousLinearMap.adjoint_inner_left, inner_sub_right]
        rw [← htarget]
        refine (hconv.sub tendsto_const_nhds).congr fun l ↦ ?_
        rw [ContinuousLinearMap.adjoint_inner_left, inner_sub_right]
      exact tendsto_nhds_unique hsub hres_zero
  -- Telescopic bound on `|inner ℝ (f n - f_tilde) (f n - f₀)|`
  have htel : ∀ n, f n - f₀ = -∑ r ∈ Finset.range n, ∑ i ∈ I r, t r i • u i := by
    intro n
    induction n with
    | zero => simp [f]
    | succ k ih =>
      have hstep_k : f (k + 1) - f k = -∑ i ∈ I k, t k i • u i := by
        dsimp only [f, u]; rw [ht_step k]; abel
      calc f (k + 1) - f₀ = (f k - f₀) + (f (k + 1) - f k) := by abel
        _ = (-∑ r ∈ Finset.range k, ∑ i ∈ I r, t r i • u i) + (-∑ i ∈ I k, t k i • u i) := by
            rw [ih, hstep_k]
        _ = -∑ r ∈ Finset.range (k + 1), ∑ i ∈ I r, t r i • u i := by
            rw [Finset.sum_range_succ]; abel
  let C_M : ℝ := 1 + Fintype.card M
  have hinner_u : ∀ x i, |inner ℝ (x - f_tilde) (u i)| ≤ C_M * Real.sqrt (S i) * Real.sqrt
      (∑ j : Fin J, ∑ m : M, ‖A j m x - g j m‖ ^ 2) := fun x i ↦ by
    dsimp only [u]
    rw [real_inner_comm, sesopDir_eq_sum, sum_inner]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ m : M, |inner ℝ ((A (modIdx J i) m).adjoint
          (A (modIdx J i) m (f i) - g (modIdx J i) m)) (x - f_tilde)| ≤
        Real.sqrt (S i) * Real.sqrt (∑ j : Fin J, ∑ m' : M, ‖A j m' x - g j m'‖ ^ 2) := fun m ↦ by
      let j := modIdx J i
      rw [ContinuousLinearMap.adjoint_inner_left, map_sub,
        mem_semiDiscreteSolSet_iff.mp hf_tilde_sol j m]
      have h1 : ‖A j m (f i) - g j m‖ ≤ Real.sqrt (S i) :=
        Real.le_sqrt_of_sq_le <| (Finset.single_le_sum
          (f := fun m' ↦ ‖A j m' (f i) - g j m'‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
          (Finset.mem_univ m)).trans (Finset.single_le_sum
            (f := fun j' ↦ ∑ m' : M, ‖A j' m' (f i) - g j' m'‖ ^ 2)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j))
      have h2 : ‖A j m x - g j m‖ ≤
          Real.sqrt (∑ j' : Fin J, ∑ m' : M, ‖A j' m' x - g j' m'‖ ^ 2) :=
        Real.le_sqrt_of_sq_le <| (Finset.single_le_sum
          (f := fun m' ↦ ‖A j m' x - g j m'‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
          (Finset.mem_univ m)).trans (Finset.single_le_sum
            (f := fun j' ↦ ∑ m' : M, ‖A j' m' x - g j' m'‖ ^ 2)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j))
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul h1 h2 (norm_nonneg _) (Real.sqrt_nonneg _))
    calc ∑ m : M, |inner ℝ ((A (modIdx J i) m).adjoint
            (A (modIdx J i) m (f i) - g (modIdx J i) m)) (x - f_tilde)|
        ≤ ∑ _m : M, Real.sqrt (S i) *
            Real.sqrt (∑ j : Fin J, ∑ m' : M, ‖A j m' x - g j m'‖ ^ 2) :=
          Finset.sum_le_sum fun m _ ↦ hterm m
      _ = (Fintype.card M : ℝ) * (Real.sqrt (S i) *
            Real.sqrt (∑ j : Fin J, ∑ m' : M, ‖A j m' x - g j m'‖ ^ 2)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ C_M * Real.sqrt (S i) *
            Real.sqrt (∑ j : Fin J, ∑ m' : M, ‖A j m' x - g j m'‖ ^ 2) := by
          dsimp only [C_M]
          have : 0 ≤ Real.sqrt (S i) *
              Real.sqrt (∑ j : Fin J, ∑ m' : M, ‖A j m' x - g j m'‖ ^ 2) := by positivity
          nlinarith
  let K_tot : ℝ := t_bound * C_M * (N : ℝ) * Real.sqrt (∑' i, S i)
  have hinner_bound : ∀ n, |inner ℝ (f n - f_tilde) (f n - f₀)| ≤
      K_tot * Real.sqrt ((n : ℝ) * S n) := fun n ↦ by
    rw [htel n, inner_neg_right, abs_neg, inner_sum]
    have hr_bound : ∀ r ∈ Finset.range n,
        |inner ℝ (f n - f_tilde) (∑ i ∈ I r, t r i • u i)| ≤
          t_bound * C_M * Real.sqrt (S n) * ∑ i ∈ I r, Real.sqrt (S i) := fun r _ ↦ by
      rw [inner_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ i ∈ I r, |inner ℝ (f n - f_tilde) (t r i • u i)|
          ≤ ∑ i ∈ I r, t_bound * (C_M * Real.sqrt (S i) * Real.sqrt (S n)) := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            rw [real_inner_smul_right, abs_mul]
            exact mul_le_mul (ht_le r i hi) (hinner_u (f n) i) (abs_nonneg _) ht_pos.le
        _ = t_bound * C_M * Real.sqrt (S n) * ∑ i ∈ I r, Real.sqrt (S i) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    have hsum_I : ∑ r ∈ Finset.range n, ∑ i ∈ I r, Real.sqrt (S i) ≤
        (N : ℝ) * ∑ i ∈ Finset.range n, Real.sqrt (S i) := by
      have hsub : ∀ r ∈ Finset.range n, I r ⊆ Finset.range n := fun r hr i hi ↦
        Finset.mem_range.mpr (lt_of_le_of_lt ((hI_spec r).1 i hi).2 (Finset.mem_range.mp hr))
      have hrewrite : ∑ r ∈ Finset.range n, ∑ i ∈ I r, Real.sqrt (S i) =
          ∑ i ∈ Finset.range n, ∑ r ∈ Finset.range n,
            if i ∈ I r then Real.sqrt (S i) else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (hsub r hr)]
      rw [hrewrite, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [← Finset.sum_filter]
      have hfilt_sub : (Finset.range n).filter (fun r ↦ i ∈ I r) ⊆ Finset.Ico i (i + N) := by
        intro r hr
        rw [Finset.mem_filter] at hr
        have hb := (hI_spec r).1 i hr.2
        exact Finset.mem_Ico.mpr ⟨hb.2, by omega⟩
      have hcard_le : (((Finset.range n).filter (fun r ↦ i ∈ I r)).card : ℝ) ≤ N := by
        exact_mod_cast (Finset.card_le_card hfilt_sub).trans (by simp)
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard_le (Real.sqrt_nonneg _)
    have hcs_S : ∑ i ∈ Finset.range n, Real.sqrt (S i) ≤
        Real.sqrt (n : ℝ) * Real.sqrt (∑' i, S i) := by
      have h1 : (∑ i ∈ Finset.range n, (1 : ℝ) * Real.sqrt (S i)) ^ 2 ≤
          (∑ _i ∈ Finset.range n, (1 : ℝ) ^ 2) * ∑ i ∈ Finset.range n, Real.sqrt (S i) ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h1
      have hsq_eq : ∑ i ∈ Finset.range n, Real.sqrt (S i) ^ 2 = ∑ i ∈ Finset.range n, S i :=
        Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (hS_nonneg i)
      rw [hsq_eq] at h1
      have hle_tsum : ∑ i ∈ Finset.range n, S i ≤ ∑' i, S i :=
        hS_sum.sum_le_tsum (Finset.range n) fun i _ ↦ hS_nonneg i
      have hprod : (∑ i ∈ Finset.range n, Real.sqrt (S i)) ^ 2 ≤ (n : ℝ) * ∑' i, S i :=
        h1.trans (mul_le_mul_of_nonneg_left hle_tsum (Nat.cast_nonneg n))
      exact (Real.le_sqrt_of_sq_le hprod).trans_eq (Real.sqrt_mul (Nat.cast_nonneg n) _)
    calc |∑ r ∈ Finset.range n, inner ℝ (f n - f_tilde) (∑ i ∈ I r, t r i • u i)|
        ≤ ∑ r ∈ Finset.range n, |inner ℝ (f n - f_tilde) (∑ i ∈ I r, t r i • u i)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ r ∈ Finset.range n, t_bound * C_M * Real.sqrt (S n) * ∑ i ∈ I r, Real.sqrt (S i) :=
          Finset.sum_le_sum hr_bound
      _ = t_bound * C_M * Real.sqrt (S n) * ∑ r ∈ Finset.range n, ∑ i ∈ I r, Real.sqrt (S i) := by
          rw [← Finset.mul_sum]
      _ ≤ t_bound * C_M * Real.sqrt (S n) *
            ((N : ℝ) * (Real.sqrt (n : ℝ) * Real.sqrt (∑' i, S i))) := by
          have hC_pos : 0 ≤ t_bound * C_M * Real.sqrt (S n) := by positivity
          exact mul_le_mul_of_nonneg_left
            (hsum_I.trans (mul_le_mul_of_nonneg_left hcs_S (Nat.cast_nonneg N))) hC_pos
      _ = K_tot * Real.sqrt ((n : ℝ) * S n) := by
          dsimp only [K_tot]; rw [Real.sqrt_mul (Nat.cast_nonneg n)]; ring
  -- Subsequence strong convergence `f (ψ l) → f_tilde`
  have hsub_strong : Tendsto (f ∘ ψ) atTop (𝓝 f_tilde) := by
    have hterm1 : Tendsto (fun l ↦ inner ℝ (f (ψ l) - f_tilde) (f (ψ l) - f₀)) atTop (𝓝 0) :=
      squeeze_zero_norm (fun l ↦ by simpa using hinner_bound (ψ l)) <| by
        simpa using ((Real.continuous_sqrt.tendsto 0).comp hψ_lim).const_mul K_tot
    have hterm2 : Tendsto (fun l ↦ inner ℝ (f (ψ l) - f_tilde) (f₀ - f_tilde)) atTop (𝓝 0) := by
      have hw : Tendsto (fun l ↦ inner ℝ (f₀ - f_tilde) (f (ψ l))) atTop
          (𝓝 (inner ℝ (f₀ - f_tilde) f_tilde)) :=
        (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hweak) (innerSL ℝ (f₀ - f_tilde))
      have hdiff := hw.sub (tendsto_const_nhds (x := inner ℝ (f₀ - f_tilde) f_tilde))
      rw [sub_self] at hdiff
      refine hdiff.congr fun l ↦ ?_
      rw [← inner_sub_right, real_inner_comm]
    have hsq_zero : Tendsto (fun l ↦ ‖f (ψ l) - f_tilde‖ ^ 2) atTop (𝓝 0) := by
      refine (by simpa using hterm1.add hterm2 :
        Tendsto (fun l ↦ inner ℝ (f (ψ l) - f_tilde) (f (ψ l) - f₀) +
          inner ℝ (f (ψ l) - f_tilde) (f₀ - f_tilde)) atTop (𝓝 0)).congr fun l ↦ ?_
      rw [← inner_add_right, sub_add_sub_cancel, real_inner_self_eq_norm_sq]
    have hnorm_zero : Tendsto (fun l ↦ ‖f (ψ l) - f_tilde‖) atTop (𝓝 0) := by
      simpa using ((Real.continuous_sqrt.tendsto 0).comp hsq_zero).congr fun l ↦
        Real.sqrt_sq (norm_nonneg _)
    exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm_zero
  -- Full-sequence strong convergence `f n → f_tilde` via Fejér monotonicity
  have hfull_strong : Tendsto f atTop (𝓝 f_tilde) :=
    MonotoneEquation.tendsto_of_strictMono_subseq_tendsto_of_isFejerMonotone hfejer hf_tilde_sol
      hψ_mono hsub_strong
  -- Identify `f_tilde` as `hilbertProjection (semiDiscreteSolSet A g) ... f₀`
  have hf_tilde_eq : f_tilde = GameTheory.hilbertProjection (semiDiscreteSolSet A g) hsol
      (isClosed_semiDiscreteSolSet A g).isComplete (convex_semiDiscreteSolSet A g) f₀ := by
    refine (GameTheory.eq_hilbertProjection_iff hsol
      (isClosed_semiDiscreteSolSet A g).isComplete (convex_semiDiscreteSolSet A g)).mpr
      ⟨hf_tilde_sol, fun y hy ↦ ?_⟩
    have horth_n : ∀ n, inner ℝ (f₀ - f n) (y - f_tilde) = 0 := fun n ↦ by
      have hneg : f₀ - f n = -(f n - f₀) := by abel
      rw [hneg, htel n, neg_neg, sum_inner]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      rw [sum_inner]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      dsimp only [u]; rw [real_inner_smul_left, sesopDir_eq_sum, sum_inner]
      have h0 : ∑ m : M, inner ℝ ((A (modIdx J i) m).adjoint
          (A (modIdx J i) m (f i) - g (modIdx J i) m)) (y - f_tilde) = 0 :=
        Finset.sum_eq_zero fun m _ ↦ by
          rw [ContinuousLinearMap.adjoint_inner_left, map_sub,
            mem_semiDiscreteSolSet_iff.mp hy (modIdx J i) m,
            mem_semiDiscreteSolSet_iff.mp hf_tilde_sol (modIdx J i) m, sub_self, inner_zero_right]
      rw [h0, mul_zero]
    have hlim_orth : Tendsto (fun n ↦ inner ℝ (f₀ - f n) (y - f_tilde)) atTop
        (𝓝 (inner ℝ (f₀ - f_tilde) (y - f_tilde))) :=
      ((tendsto_const_nhds.sub hfull_strong).inner tendsto_const_nhds)
    have heq0 : inner ℝ (f₀ - f_tilde) (y - f_tilde) = 0 :=
      tendsto_nhds_unique hlim_orth (tendsto_const_nhds.congr fun n ↦ (horth_n n).symm)
    exact heq0.le
  rwa [← hf_tilde_eq]

/-- Corollary of `tendsto_sesopKaczmarzIter`: the SESOP-Kaczmarz limit is a solution in
`semiDiscreteSolSet A g`. -/
theorem tendsto_sesopKaczmarzIter_mem_semiDiscreteSolSet
    (A : ∀ j m, X →L[ℝ] Y j m) (g : ∀ j m, Y j m) (I : ℕ → Finset ℕ) (f₀ : X)
    (hsol : (semiDiscreteSolSet A g).Nonempty)
    (hI : ∃ N ≥ 1, ∀ n, (∀ i ∈ I n, n + 1 - N ≤ i ∧ i ≤ n) ∧ n ∈ I n)
    (ht : ∃ t_bound > 0, ∀ n, ∃ t : ℕ → ℝ, (∀ i ∉ I n, t i = 0) ∧
      (∀ i ∈ I n, |t i| ≤ t_bound) ∧
      sesopKaczmarzIter A g I f₀ (n + 1) =
        sesopKaczmarzIter A g I f₀ n - ∑ i ∈ I n, t i • sesopDir A g I f₀ i) :
    ∃ f_lim ∈ semiDiscreteSolSet A g, Tendsto (sesopKaczmarzIter A g I f₀) atTop (𝓝 f_lim) :=
  ⟨_, GameTheory.hilbertProjection_mem (semiDiscreteSolSet A g) hsol
      (isClosed_semiDiscreteSolSet A g).isComplete (convex_semiDiscreteSolSet A g) f₀,
    tendsto_sesopKaczmarzIter A g I f₀ hsol hI ht⟩

end SemiDiscreteAlgorithm

end Papers.arxiv_2403_08714
