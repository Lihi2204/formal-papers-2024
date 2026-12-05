module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. P. Burskii, "On differential operators
   and linear differential equations on torus", arXiv:2407.01632,
   https://arxiv.org/abs/2407.01632. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_01632.LinearSections

import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.Finsupp.Span

/-!
# Differential-Trigonometric Operators on Linear Sections and Mizohata Solvability

This module formalizes under standard Lean axioms the action of general
trigonometric-polynomial differential operators on `LinearSection`, the induced join-preserving
map `linSecMap` and Galois-adjoint maximum solution section `linSecPreimage`, formal series
surjectivity under `TrigDiffHasNoIntRoot`, the sharp `-1 ≤ m` threshold for periodic Mizohata
section solvability, and counterexamples isolating the exact scope of Section 2.5 of
V. P. Burskii, *"On differential operators and linear differential equations on torus"*
(`arXiv:2407.01632`).

## Main declarations

* `Papers.«arxiv-2407.01632».TrigDiffOperator`, `Papers.«arxiv-2407.01632».trigDiffOp`,
  `Papers.«arxiv-2407.01632».TrigDiffHasNoIntRoot`,
  `Papers.«arxiv-2407.01632».TrigDiffWeakNonzero`: differential operators with trigonometric
  polynomial coefficients and their nonvanishing conditions.
* `Papers.«arxiv-2407.01632».linSecMap`, `Papers.«arxiv-2407.01632».linSecPreimage`,
  `Papers.«arxiv-2407.01632».trigDiffOp_surjective`,
  `Papers.«arxiv-2407.01632».linSecMap_top_eq_top`,
  `Papers.«arxiv-2407.01632».linSecPreimage_ne_top`: induced supremum-preserving section maps,
  Galois-adjoint maximum solution sections, formal surjectivity, and nontriviality for `G ≠ ⊤`.
* `Papers.«arxiv-2407.01632».mizohataDiffOp`,
  `Papers.«arxiv-2407.01632».linSecPreimage_mizohata_le_bounded`,
  `Papers.«arxiv-2407.01632».linSecPreimage_mizohata_le_factorialDual`,
  `Papers.«arxiv-2407.01632».prop5_erratum_mizohata_neg_sobolev`: sharp threshold `-1 ≤ m` vs.
  `m < -1` for the Mizohata section preimage with Sobolev right-hand side `sobolevSection m`.
* `Papers.«arxiv-2407.01632».prop5_erratum_image_not_linearSection`,
  `Papers.«arxiv-2407.01632».prop5_erratum_not_inf_preserving`,
  `Papers.«arxiv-2407.01632».prop5_erratum_no_trigPoly_solution`,
  `Papers.«arxiv-2407.01632».prop5_erratum_not_surjective`,
  `Papers.«arxiv-2407.01632».prop5_erratum_top_eq_top`,
  `Papers.«arxiv-2407.01632».prop5_erratum_remark1_weak_nonzero_insufficient`: formal
  counterexamples for unamended claims in Section 2.5.

## Source correspondence

* `main.tex` (Section 2.5, lines 437–494):
  * `\label{St5}` (positive parts): `linSecMap_sup`, `linSecMap_sSup`, `linSecMap_preimage_le`,
    `le_linSecPreimage_iff`, `trigDiffOp_surjective`, `linSecMap_top_eq_top`,
    `linSecPreimage_ne_top`
  * Mizohata section solvability (line 493): `linSecPreimage_mizohata_le_bounded`,
    `linSecPreimage_mizohata_le_factorialDual`, `prop5_erratum_mizohata_neg_sobolev`
  * Counterexamples and sharp amendments for `\label{St5}` (lines 439–472), Remark 1 (lines
    476–483), and line 493: `prop5_erratum_image_not_linearSection`,
    `prop5_erratum_not_inf_preserving`, `prop5_erratum_no_trigPoly_solution`,
    `prop5_erratum_not_surjective`, `prop5_erratum_top_eq_top`,
    `prop5_erratum_remark1_weak_nonzero_insufficient`, and `prop5_erratum_mizohata_neg_sobolev`.
-/

public section

noncomputable section

open Complex Filter Set Topology

namespace Papers.arxiv_2407_01632

/-! ### 1. General Differential-Trigonometric Operators on Linear Sections -/

section GeneralOperatorsOnSections

/-- Differential operator with trigonometric polynomial coefficients:
`L u = ∑ n ∈ L.support, expShift n (polyOp (L.poly n) u)`. -/
structure TrigDiffOperator where
  /-- Finite set of trigonometric frequency shifts appearing in `L`. -/
  support : Finset (Fin 2 → ℤ)
  /-- Constant-coefficient differential polynomial at each frequency shift `n`. -/
  poly : (Fin 2 → ℤ) → MvPolynomial (Fin 2) ℂ

/-- Action of `L : TrigDiffOperator` on formal Fourier series. -/
def trigDiffOp (L : TrigDiffOperator) (u : FormalSeries) : FormalSeries :=
  ∑ n ∈ L.support, expShift n (polyOp (L.poly n) u)
/-- Definitional unfolding of `trigDiffOp`. -/
theorem trigDiffOp_def (L : TrigDiffOperator) (u : FormalSeries) :
    trigDiffOp L u = ∑ n ∈ L.support, expShift n (polyOp (L.poly n) u) := by rfl
/-- Fourier-mode evaluation of `trigDiffOp`. -/
@[simp] theorem trigDiffOp_apply (L : TrigDiffOperator) (u : FormalSeries) (k : Fin 2 → ℤ) :
    trigDiffOp L u k =
      ∑ n ∈ L.support, MvPolynomial.eval (fun i ↦ ((k - n) i : ℂ)) (L.poly n) * u (k - n) := by
  rw [trigDiffOp_def, Finset.sum_apply]
  exact Finset.sum_congr rfl fun n _ ↦ by rw [expShift_apply, polyOp_apply]
/-- `trigDiffOp L 0 = 0`. -/
@[simp] theorem trigDiffOp_zero (L : TrigDiffOperator) : trigDiffOp L 0 = 0 :=
  funext fun _ ↦ by simp
/-- Additivity of `trigDiffOp`. -/
theorem trigDiffOp_add (L : TrigDiffOperator) (u v : FormalSeries) :
    trigDiffOp L (u + v) = trigDiffOp L u + trigDiffOp L v :=
  funext fun _ ↦ by simp only [trigDiffOp_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]
/-- Scalar homogeneity of `trigDiffOp`. -/
theorem trigDiffOp_smul (L : TrigDiffOperator) (c : ℂ) (u : FormalSeries) :
    trigDiffOp L (c • u) = c • trigDiffOp L u :=
  funext fun _ ↦ by
    simp only [trigDiffOp_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Finite-sum linearity of `trigDiffOp`. -/
theorem trigDiffOp_sum {ι : Type*} (L : TrigDiffOperator) (F : Finset ι) (f : ι → FormalSeries) :
    trigDiffOp L (∑ i ∈ F, f i) = ∑ i ∈ F, trigDiffOp L (f i) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert i F hi ih => rw [Finset.sum_insert hi, trigDiffOp_add, ih, Finset.sum_insert hi]
/-- Action of `trigDiffOp L` on a single Fourier exponential `e^{i k x}`. -/
theorem trigDiffOp_single (L : TrigDiffOperator) (k : Fin 2 → ℤ) :
    trigDiffOp L (Pi.single k (1 : ℂ)) =
      ∑ n ∈ L.support, MvPolynomial.eval (fun i ↦ (k i : ℂ)) (L.poly n) •
        Pi.single (k + n) (1 : ℂ) := by
  classical
  ext j; rw [trigDiffOp_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun n _ ↦ ?_; simp only [Pi.smul_apply, smul_eq_mul]
  by_cases h : j - n = k
  · have hjk : j = k + n := eq_add_of_sub_eq h; subst hjk; simp [Pi.single_eq_same]
  · simp [Pi.single_eq_of_ne h, Pi.single_eq_of_ne (fun hjk ↦ h (sub_eq_of_eq_add hjk))]
/-- Nonvanishing condition: `L` has nonempty support and for every `n ∈ L.support`,
`P_n(m) ≠ 0` for all `m ∈ ℤ^2`. -/
def TrigDiffHasNoIntRoot (L : TrigDiffOperator) : Prop :=
  L.support.Nonempty ∧
    ∀ n ∈ L.support, ∀ m : Fin 2 → ℤ, MvPolynomial.eval (fun i ↦ (m i : ℂ)) (L.poly n) ≠ 0
/-- Weak nonvanishing condition: for every `m ∈ ℤ^2`, `∃ n ∈ L.support, P_n(m) ≠ 0`. -/
def TrigDiffWeakNonzero (L : TrigDiffOperator) : Prop :=
  ∀ m : Fin 2 → ℤ, ∃ n ∈ L.support, MvPolynomial.eval (fun i ↦ (m i : ℂ)) (L.poly n) ≠ 0
/-- Linear section map `L̃(α)` induced by `L`, the minimal linear section containing `L '' α`. -/
def linSecMap (L : TrigDiffOperator) (α : LinearSection) : LinearSection :=
  linSecClosure (trigDiffOp L '' (α : Set FormalSeries))
/-- Monotonicity of `linSecMap`. -/
theorem linSecMap_mono (L : TrigDiffOperator) {α β : LinearSection} (h : α ≤ β) :
    linSecMap L α ≤ linSecMap L β :=
  linSecClosure_le_iff.2 (Set.Subset.trans (Set.image_mono h) (subset_linSecClosure _))
/-- `linSecMap L ⊥ = ⊥`. -/
@[simp] theorem linSecMap_bot (L : TrigDiffOperator) : linSecMap L ⊥ = ⊥ :=
  le_antisymm (linSecClosure_le_iff.2 (by
    rintro _ ⟨u, hu, rfl⟩; obtain rfl : u = 0 := LinearSection.mem_bot.1 hu; simp)) bot_le

/-- `linSecMap L` preserves arbitrary suprema (`sSup`). -/
theorem linSecMap_sSup (L : TrigDiffOperator) (S : Set LinearSection) :
    linSecMap L (sSup S) = ⨆ α ∈ S, linSecMap L α := by
  refine le_antisymm ?_ (iSup₂_le fun α hα ↦ linSecMap_mono L (le_sSup hα))
  rw [linSecMap, linSecClosure_le_iff]; rintro _ ⟨u, hu, rfl⟩
  change u ∈ sSup S at hu; rw [LinearSection.mem_sSup_iff_exists_finset] at hu
  rcases hu with ⟨F, hFS, huF⟩; rw [Submodule.mem_iSup_finset_iff_exists_sum] at huF
  rcases huF with ⟨μ, hμ⟩
  rw [show u = ∑ α ∈ F, (μ α : FormalSeries) from hμ.symm, trigDiffOp_sum]
  change (∑ α ∈ F, trigDiffOp L (μ α : FormalSeries)) ∈ (⨆ α ∈ S, linSecMap L α).toSubmodule
  refine Submodule.sum_mem _ fun α hα ↦ le_iSup₂ (f := fun β (_ : β ∈ S) ↦ linSecMap L β)
    α (hFS hα) (subset_linSecClosure _ ⟨μ α, (μ α).2, rfl⟩)

/-- `linSecMap L` preserves binary joins `⊔`. -/
theorem linSecMap_sup (L : TrigDiffOperator) (α β : LinearSection) :
    linSecMap L (α ⊔ β) = linSecMap L α ⊔ linSecMap L β := by
  rw [show α ⊔ β = sSup {α, β} from sSup_pair.symm, linSecMap_sSup, iSup_pair]
/-- Maximum linear section `β` satisfying `linSecMap L β ≤ G`. -/
def linSecPreimage (L : TrigDiffOperator) (G : LinearSection) : LinearSection :=
  sSup { α : LinearSection | linSecMap L α ≤ G }
/-- `linSecPreimage L G` satisfies `linSecMap L (linSecPreimage L G) ≤ G`. -/
theorem linSecMap_preimage_le (L : TrigDiffOperator) (G : LinearSection) :
    linSecMap L (linSecPreimage L G) ≤ G := by
  rw [linSecPreimage, linSecMap_sSup]; exact iSup₂_le fun _ hα ↦ hα
/-- Galois adjunction: `α ≤ linSecPreimage L G ↔ linSecMap L α ≤ G`. -/
theorem le_linSecPreimage_iff (L : TrigDiffOperator) {α G : LinearSection} :
    α ≤ linSecPreimage L G ↔ linSecMap L α ≤ G :=
  ⟨fun h ↦ (linSecMap_mono L h).trans (linSecMap_preimage_le L G), fun h ↦ le_sSup h⟩
/-- `linSecPreimage L` is monotone. -/
theorem linSecPreimage_mono (L : TrigDiffOperator) {G₁ G₂ : LinearSection} (h : G₁ ≤ G₂) :
    linSecPreimage L G₁ ≤ linSecPreimage L G₂ :=
  (le_linSecPreimage_iff L).2 ((linSecMap_preimage_le L G₁).trans h)

private noncomputable def solveFwd (S : Finset (Fin 2 → ℤ))
    (P : (Fin 2 → ℤ) → MvPolynomial (Fin 2) ℂ) (φ : (Fin 2 → ℤ) → ℤ) (n₀ : Fin 2 → ℤ)
    (f : FormalSeries) : ℕ → (Fin 2 → ℤ) → ℂ
  | r, j =>
      (f (j + n₀) - ∑ n ∈ S.erase n₀, MvPolynomial.eval (fun i ↦ ((j + n₀ - n) i : ℂ)) (P n) *
        (if _h : 0 ≤ φ (j + n₀ - n) ∧ φ (j + n₀ - n) < (r : ℤ) then
          solveFwd S P φ n₀ f (φ (j + n₀ - n)).toNat (j + n₀ - n) else 0)) /
        MvPolynomial.eval (fun i ↦ (j i : ℂ)) (P n₀)
termination_by r => r
decreasing_by omega

private noncomputable def solveBwd (S : Finset (Fin 2 → ℤ))
    (P : (Fin 2 → ℤ) → MvPolynomial (Fin 2) ℂ) (φ : (Fin 2 → ℤ) → ℤ) (n₁ : Fin 2 → ℤ)
    (d : ℤ) (f uFwd : FormalSeries) : ℕ → (Fin 2 → ℤ) → ℂ
  | r, j =>
      (f (j + n₁) - ∑ n ∈ S.erase n₁, MvPolynomial.eval (fun i ↦ ((j + n₁ - n) i : ℂ)) (P n) *
        (if _h : φ (j + n₁ - n) ≤ -d - 1 ∧ (-d - 1 - φ (j + n₁ - n)) < (r : ℤ) then
          solveBwd S P φ n₁ d f uFwd (-d - 1 - φ (j + n₁ - n)).toNat (j + n₁ - n)
         else uFwd (j + n₁ - n))) /
        MvPolynomial.eval (fun i ↦ (j i : ℂ)) (P n₁)
termination_by r => r
decreasing_by omega

/-- Formal series surjectivity: under `TrigDiffHasNoIntRoot L`, `trigDiffOp L u = f` admits a
solution `u : FormalSeries` for every `f : FormalSeries`. -/
theorem trigDiffOp_surjective (L : TrigDiffOperator) (hL : TrigDiffHasNoIntRoot L)
    (f : FormalSeries) : ∃ u : FormalSeries, trigDiffOp L u = f := by
  classical
  rcases hL with ⟨hSne, hP⟩
  let M : ℤ := 1 + 2 * ↑(L.support.sup (fun n : Fin 2 → ℤ ↦ (n 0).natAbs))
  have hM_bound : ∀ n ∈ L.support, 2 * |(n 0 : ℤ)| < M := fun n hn ↦ by
    have hle : |(n 0 : ℤ)| ≤ ↑(L.support.sup (fun m : Fin 2 → ℤ ↦ (m 0).natAbs)) := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast Finset.le_sup (f := fun m : Fin 2 → ℤ ↦ (m 0).natAbs) hn
    omega
  let φ : (Fin 2 → ℤ) → ℤ := fun k ↦ k 0 + M * k 1
  have hφ_sub : ∀ a b, φ (a - b) = φ a - φ b := fun a b ↦ by simp only [φ, Pi.sub_apply]; ring
  have hφ_inj : ∀ n₁ ∈ L.support, ∀ n₂ ∈ L.support, φ n₁ = φ n₂ → n₁ = n₂ := by
    intro n₁ hn₁ n₂ hn₂ heq
    have h1 := hM_bound n₁ hn₁; have h2 := hM_bound n₂ hn₂
    have hdiff : n₁ 0 - n₂ 0 = M * (n₂ 1 - n₁ 1) := by simp only [φ] at heq; linarith
    have h1_eq : n₁ 1 = n₂ 1 := by
      by_contra hne
      have habs1 : 1 ≤ |n₂ 1 - n₁ 1| := Int.one_le_abs (sub_ne_zero.2 (Ne.symm hne))
      have habs2 : |n₁ 0 - n₂ 0| < M := by have := abs_sub (n₁ 0) (n₂ 0); linarith
      have hMpos : 0 ≤ M := by linarith [abs_nonneg (n₁ 0)]
      have hmul : M ≤ M * |n₂ 1 - n₁ 1| := le_mul_of_one_le_right hMpos habs1
      have hMabs : |M * (n₂ 1 - n₁ 1)| = M * |n₂ 1 - n₁ 1| := by
        rw [abs_mul, abs_of_nonneg hMpos]
      linarith [show |n₁ 0 - n₂ 0| = M * |n₂ 1 - n₁ 1| from by rw [hdiff, hMabs]]
    have h0_eq : n₁ 0 = n₂ 0 := by rw [h1_eq, sub_self, mul_zero] at hdiff; omega
    ext i; fin_cases i <;> assumption
  let n₀ := (L.support.exists_min_image φ hSne).choose
  have hn₀_mem : n₀ ∈ L.support := (L.support.exists_min_image φ hSne).choose_spec.1
  have hn₀_min : ∀ n ∈ L.support, φ n₀ ≤ φ n :=
    (L.support.exists_min_image φ hSne).choose_spec.2
  let n₁ := (L.support.exists_max_image φ hSne).choose
  have hn₁_mem : n₁ ∈ L.support := (L.support.exists_max_image φ hSne).choose_spec.1
  have hn₁_max : ∀ n ∈ L.support, φ n ≤ φ n₁ :=
    (L.support.exists_max_image φ hSne).choose_spec.2
  let d : ℤ := φ n₁ - φ n₀
  let uFwd : FormalSeries := fun j ↦
    if 0 ≤ φ j then solveFwd L.support L.poly φ n₀ f (φ j).toNat j else 0
  let u : FormalSeries := fun j ↦
    if φ j ≤ -d - 1 then solveBwd L.support L.poly φ n₁ d f uFwd (-d - 1 - φ j).toNat j
    else uFwd j
  refine ⟨u, funext fun k ↦ ?_⟩; rw [trigDiffOp_apply]
  by_cases hk : φ n₀ ≤ φ k
  · have hu_eq : ∀ n ∈ L.support, u (k - n) = uFwd (k - n) := fun n hn ↦ by
      have hge : -d ≤ φ (k - n) := by rw [hφ_sub]; linarith [hn₁_max n hn]
      dsimp [u]; split_ifs <;> first | rfl | omega
    rw [Finset.sum_congr rfl fun n hn ↦ by rw [hu_eq n hn], ← Finset.add_sum_erase _ _ hn₀_mem]
    let j := k - n₀; have hjk : j + n₀ = k := sub_add_cancel k n₀
    have hj_ge : 0 ≤ φ j := by simp only [j, hφ_sub]; linarith
    have huFwd_j : uFwd j = solveFwd L.support L.poly φ n₀ f (φ j).toNat j := by
      dsimp [uFwd]; split_ifs; rfl
    rw [show k - n₀ = j from rfl, huFwd_j, solveFwd]
    have hterm : ∀ n ∈ L.support.erase n₀,
        (if _h : 0 ≤ φ (j + n₀ - n) ∧ φ (j + n₀ - n) < ((φ j).toNat : ℤ) then
          solveFwd L.support L.poly φ n₀ f (φ (j + n₀ - n)).toNat (j + n₀ - n) else 0) =
          uFwd (k - n) := fun n hn ↦ by
      rcases Finset.mem_erase.1 hn with ⟨hne, hnS⟩
      have hlt : φ n₀ < φ n :=
        lt_of_le_of_ne (hn₀_min n hnS) fun he ↦ hne (hφ_inj n hnS n₀ hn₀_mem he.symm)
      have hφ_lt : φ (k - n) < φ j := by simp only [j, hφ_sub]; linarith
      rw [hjk]; dsimp [uFwd]; split_ifs <;> first | rfl | omega
    rw [Finset.sum_congr rfl fun n hn ↦ by rw [hterm n hn, hjk],
      mul_div_cancel₀ _ (hP n₀ hn₀_mem j), hjk, sub_add_cancel]
  · rw [← Finset.add_sum_erase _ _ hn₁_mem]
    let j := k - n₁; have hjk : j + n₁ = k := sub_add_cancel k n₁
    have hj_le : φ j ≤ -d - 1 := by simp only [j, d, hφ_sub]; omega
    have hu_j : u j = solveBwd L.support L.poly φ n₁ d f uFwd (-d - 1 - φ j).toNat j := by
      dsimp [u]; split_ifs; rfl
    rw [show k - n₁ = j from rfl, hu_j, solveBwd]
    have hterm : ∀ n ∈ L.support.erase n₁,
        (if _h : φ (j + n₁ - n) ≤ -d - 1 ∧ (-d - 1 - φ (j + n₁ - n)) <
            ((-d - 1 - φ j).toNat : ℤ) then
          solveBwd L.support L.poly φ n₁ d f uFwd (-d - 1 - φ (j + n₁ - n)).toNat (j + n₁ - n)
         else uFwd (j + n₁ - n)) = u (k - n) := fun n hn ↦ by
      rcases Finset.mem_erase.1 hn with ⟨hne, hnS⟩
      have hlt : φ n < φ n₁ :=
        lt_of_le_of_ne (hn₁_max n hnS) fun he ↦ hne (hφ_inj n hnS n₁ hn₁_mem he)
      have hφ_gt : φ j < φ (k - n) := by simp only [j, hφ_sub]; linarith
      rw [hjk]; dsimp [u]; split_ifs <;> first | rfl | omega
    rw [Finset.sum_congr rfl fun n hn ↦ by rw [hterm n hn, hjk],
      mul_div_cancel₀ _ (hP n₁ hn₁_mem j), hjk, sub_add_cancel]

/-- Under `TrigDiffHasNoIntRoot L`, `linSecMap L ⊤ = ⊤`. -/
theorem linSecMap_top_eq_top {L : TrigDiffOperator} (hL : TrigDiffHasNoIntRoot L) :
    linSecMap L ⊤ = ⊤ :=
  le_antisymm le_top fun f _ ↦ by
    obtain ⟨u, rfl⟩ := trigDiffOp_surjective L hL f
    exact subset_linSecClosure _ ⟨u, LinearSection.mem_top, rfl⟩

/-- Sharp maximum-section conclusion: under `TrigDiffHasNoIntRoot L`, if `G ≠ ⊤`, then
`linSecPreimage L G ≠ ⊤`. -/
theorem linSecPreimage_ne_top {L : TrigDiffOperator} (hL : TrigDiffHasNoIntRoot L)
    {G : LinearSection} (hG : G ≠ ⊤) : linSecPreimage L G ≠ ⊤ := by
  intro h; apply hG; refine le_antisymm le_top ?_
  rw [← linSecMap_top_eq_top hL, ← h]; exact linSecMap_preimage_le L G

end GeneralOperatorsOnSections

/-! ### 2. Periodic Mizohata Section Solvability and Proposition 5 Errata -/

section MizohataSectionAndErrata

/-- The periodic Mizohata operator `∂_{x₁} + i sin(x₁) ∂_{x₂}` as a `TrigDiffOperator`. -/
def mizohataDiffOp : TrigDiffOperator where
  support := {0, ![1, 0], ![-1, 0]}
  poly n :=
    if n = 0 then MvPolynomial.C Complex.I * MvPolynomial.X 0
    else if n = ![1, 0] then MvPolynomial.C (Complex.I / 2) * MvPolynomial.X 1
    else MvPolynomial.C (-Complex.I / 2) * MvPolynomial.X 1

/-- Fourier-mode evaluation of `trigDiffOp mizohataDiffOp`. -/
theorem trigDiffOp_mizohataDiffOp_apply (u : FormalSeries) (k : Fin 2 → ℤ) :
    trigDiffOp mizohataDiffOp u k = Complex.I *
      ((k 0 : ℂ) * u k + ((k 1 : ℂ) / 2) * (u ![k 0 - 1, k 1] - u ![k 0 + 1, k 1])) := by
  have h01 : (0 : Fin 2 → ℤ) ≠ ![1, 0] := by intro h; simpa using congrFun h 0
  have h0m : (0 : Fin 2 → ℤ) ≠ ![-1, 0] := by intro h; simpa using congrFun h 0
  have h1m : (![1, 0] : Fin 2 → ℤ) ≠ ![-1, 0] := by intro h; simpa using congrFun h 0
  have hk1 : k - ![1, 0] = ![k 0 - 1, k 1] := by ext i; fin_cases i <;> simp
  have hk2 : k - ![-1, 0] = ![k 0 + 1, k 1] := by ext i; fin_cases i <;> simp [sub_neg_eq_add]
  rw [trigDiffOp_apply, mizohataDiffOp, Finset.sum_insert (by simp [h01, h0m]),
    Finset.sum_insert (by simp [h1m]), Finset.sum_singleton]
  simp only [h01.symm, h0m.symm, h1m.symm, ↓reduceIte, sub_zero, hk1, hk2,
    MvPolynomial.eval_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- `boundedSection ≤ factorialDualSection`. -/
theorem boundedSection_le_factorialDualSection : boundedSection ≤ factorialDualSection := by
  intro u hu; obtain ⟨C, hC, h⟩ := (mem_boundedSection_iff u).1 hu
  rw [mem_factorialDualSection_iff, memFactorialDual_def]
  exact ⟨C, hC.le, fun k ↦ (h k).trans
    (le_mul_of_one_le_right hC.le (by exact_mod_cast Nat.factorial_pos (k 0).natAbs))⟩

private theorem one_le_twelve_mul_oneAddFreqSq_rpow_mul_sq {m : ℝ} (hm : -1 ≤ m)
    {j : Fin 2 → ℤ} {a : ℤ} (ha : a ≠ 0) (hj : oneAddFreqSq j ≤ 3 * ((a : ℝ) ^ 2)) :
    (1 : ℝ) ≤ 12 * (oneAddFreqSq j ^ m * ((a : ℝ) ^ 2 / 4)) := by
  have ha1 : (1 : ℝ) ≤ (a : ℝ) ^ 2 := by
    have : (1 : ℤ) ≤ a ^ 2 := by
      rw [← Int.natAbs_sq]; exact_mod_cast Nat.pow_pos (Int.natAbs_pos.2 ha)
    exact_mod_cast this
  by_cases hm0 : 0 ≤ m
  · have h1 : (1 : ℝ) ≤ oneAddFreqSq j ^ m := Real.one_le_rpow (one_le_oneAddFreqSq j) hm0
    have h2 : (1 : ℝ) / 4 ≤ (a : ℝ) ^ 2 / 4 := by linarith
    nlinarith
  · have hm_lt : m < 0 := lt_of_not_ge hm0
    have hpow_ge : (3 * (a : ℝ) ^ 2) ^ m ≤ oneAddFreqSq j ^ m :=
      Real.rpow_le_rpow_of_nonpos (oneAddFreqSq_pos j) hj hm_lt.le
    have hmul_pow : (3 * (a : ℝ) ^ 2) ^ m * (a : ℝ) ^ 2 =
        (3 : ℝ) ^ m * ((a : ℝ) ^ 2) ^ (m + 1) := by
      rw [Real.mul_rpow (by positivity) (by positivity), mul_assoc,
        ← Real.rpow_add_one (by positivity) m, add_comm]
    have h3m : (1 : ℝ) / 3 ≤ (3 : ℝ) ^ m := by
      calc (1 : ℝ) / 3 = (3 : ℝ) ^ (-1 : ℝ) := by norm_num [Real.rpow_neg]
        _ ≤ (3 : ℝ) ^ m := Real.rpow_le_rpow_of_exponent_le (by norm_num) hm
    have ham : (1 : ℝ) ≤ ((a : ℝ) ^ 2) ^ (m + 1) := Real.one_le_rpow ha1 (by linarith)
    have hprod : (1 : ℝ) / 3 ≤ oneAddFreqSq j ^ m * (a : ℝ) ^ 2 := by
      calc (1 : ℝ) / 3 = (1 / 3) * 1 := by ring
        _ ≤ (3 : ℝ) ^ m * ((a : ℝ) ^ 2) ^ (m + 1) :=
          mul_le_mul h3m ham (by positivity) (by positivity)
        _ = (3 * (a : ℝ) ^ 2) ^ m * (a : ℝ) ^ 2 := hmul_pow.symm
        _ ≤ oneAddFreqSq j ^ m * (a : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right hpow_ge (sq_nonneg _)
    linarith

/-- Mizohata section solvability for `G = sobolevSection m` (`-1 ≤ m`):
`linSecPreimage mizohataDiffOp (sobolevSection m) ≤ boundedSection`. -/
theorem linSecPreimage_mizohata_le_bounded {m : ℝ} (hm : -1 ≤ m) :
    linSecPreimage mizohataDiffOp (sobolevSection m) ≤ boundedSection := by
  intro u hu
  have hmap : linSecMap mizohataDiffOp (principalSection u) ≤ sobolevSection m :=
    (le_linSecPreimage_iff mizohataDiffOp).1 (principalSection_le_iff.2 hu)
  let vr : ℤ → FormalSeries := fun r k ↦ if k 0 % 3 = r then u k else 0
  have hvr_mem (r : ℤ) : MemRealSobolev m (trigDiffOp mizohataDiffOp (vr r)) :=
    (mem_sobolevSection_iff m _).1 (hmap (subset_linSecClosure _ ⟨vr r,
      (mem_principalSection_iff _ _).2 ((moreRegular_def _ _).2 ⟨1, zero_lt_one,
        fun k ↦ by rw [one_mul]; by_cases h : k 0 % 3 = r <;> simp [vr, h]⟩), rfl⟩))
  let B : ℤ → ℝ := fun r ↦ Real.sqrt
    (∑' k : Fin 2 → ℤ, oneAddFreqSq k ^ m * ‖trigDiffOp mizohataDiffOp (vr r) k‖ ^ 2)
  have hterm_le (r : ℤ) (j : Fin 2 → ℤ) :
      oneAddFreqSq j ^ m * ‖trigDiffOp mizohataDiffOp (vr r) j‖ ^ 2 ≤ B r ^ 2 := by
    have hts := ((memRealSobolev_iff m _).1 (hvr_mem r)).le_tsum j
      fun l _ ↦ mul_nonneg (oneAddFreqSq_rpow_pos m l).le (sq_nonneg _)
    refine hts.trans_eq (Real.sq_sqrt (tsum_nonneg fun l ↦ ?_)).symm
    exact mul_nonneg (oneAddFreqSq_rpow_pos m l).le (sq_nonneg _)
  let C : ℝ := 1 + 4 * (B 0 + B 1 + B 2) + ‖u ![0, 0]‖
  have hb (r : ℤ) : 0 ≤ B r := Real.sqrt_nonneg _
  rw [mem_boundedSection_iff]
  refine ⟨C, by linarith [hb 0, hb 1, hb 2, norm_nonneg (u ![0, 0])], fun k ↦ ?_⟩
  have hB_le (r : ℤ) (hr : r = 0 ∨ r = 1 ∨ r = 2) : 4 * B r ≤ C := by
    rcases hr with rfl | rfl | rfl <;> linarith [hb 0, hb 1, hb 2, norm_nonneg (u ![0, 0])]
  by_cases hkzero : k = 0
  · rw [hkzero, show (0 : Fin 2 → ℤ) = ![0, 0] from by ext i; fin_cases i <;> rfl]
    linarith [hb 0, hb 1, hb 2]
  · let r := k 0 % 3
    have hr_mem : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    by_cases hcmp : (k 1).natAbs ≤ (k 0).natAbs
    · have hk0 : k 0 ≠ 0 := by
        intro h0; apply hkzero; ext i; fin_cases i
        · exact h0
        · simpa [h0] using hcmp
      have hj : oneAddFreqSq k ≤ 3 * ((k 0 : ℝ) ^ 2) := by
        rw [oneAddFreqSq_def, freqSq_def]
        have h1 : (1 : ℝ) ≤ (k 0 : ℝ) ^ 2 := by
          have : (1 : ℤ) ≤ k 0 ^ 2 := by
            rw [← Int.natAbs_sq]; exact_mod_cast Nat.pow_pos (Int.natAbs_pos.2 hk0)
          exact_mod_cast this
        have h2 : (k 1 : ℝ) ^ 2 ≤ (k 0 : ℝ) ^ 2 := by
          have : (k 1) ^ 2 ≤ (k 0) ^ 2 := by
            rw [← Int.natAbs_sq (k 1), ← Int.natAbs_sq (k 0)]
            exact_mod_cast Nat.pow_le_pow_left hcmp 2
          exact_mod_cast this
        linarith
      have hts := hterm_le r k
      have hval : trigDiffOp mizohataDiffOp (vr r) k = Complex.I * ((k 0 : ℂ) * u k) := by
        rw [trigDiffOp_mizohataDiffOp_apply]
        have hv1 : vr r k = u k := ite_eq_left_iff.2 fun h ↦ absurd rfl h
        have hv2 : vr r ![k 0 - 1, k 1] = 0 :=
          ite_eq_right_iff.2 fun h ↦ absurd h (by simp [r]; omega)
        have hv3 : vr r ![k 0 + 1, k 1] = 0 :=
          ite_eq_right_iff.2 fun h ↦ absurd h (by simp [r]; omega)
        rw [hv1, hv2, hv3]; ring
      rw [hval, norm_mul, Complex.norm_I, one_mul, norm_mul, Complex.norm_intCast,
        mul_pow, sq_abs] at hts
      have hcoef := one_le_twelve_mul_oneAddFreqSq_rpow_mul_sq hm hk0 hj
      have hsq : ‖u k‖ ^ 2 ≤ (4 * B r) ^ 2 := by
        have h3 : (1 : ℝ) ≤ 12 * (oneAddFreqSq k ^ m * (k 0 : ℝ) ^ 2) := by
          have : oneAddFreqSq k ^ m * ((k 0 : ℝ) ^ 2 / 4) ≤ oneAddFreqSq k ^ m * (k 0 : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (k 0 : ℝ)])
              (oneAddFreqSq_rpow_pos m k).le
          linarith
        have h4 : ‖u k‖ ^ 2 ≤ 12 * (oneAddFreqSq k ^ m * ((k 0 : ℝ) ^ 2 * ‖u k‖ ^ 2)) := by
          calc ‖u k‖ ^ 2 = 1 * ‖u k‖ ^ 2 := (one_mul _).symm
            _ ≤ (12 * (oneAddFreqSq k ^ m * (k 0 : ℝ) ^ 2)) * ‖u k‖ ^ 2 :=
              mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
            _ = 12 * (oneAddFreqSq k ^ m * ((k 0 : ℝ) ^ 2 * ‖u k‖ ^ 2)) := by ring
        nlinarith [sq_nonneg (B r)]
      exact ((abs_le_of_sq_le_sq' hsq (by positivity)).2).trans (hB_le r hr_mem)
    · have hlt : (k 0).natAbs < (k 1).natAbs := lt_of_not_ge hcmp
      have hk1 : k 1 ≠ 0 := by intro h1; simp [h1] at hlt
      let kp : Fin 2 → ℤ := ![k 0 + 1, k 1]
      have hj : oneAddFreqSq kp ≤ 3 * ((k 1 : ℝ) ^ 2) := by
        rw [oneAddFreqSq_def, freqSq_def]
        have hk01_le : (k 0 + 1).natAbs ≤ (k 1).natAbs := by
          have := Int.natAbs_add_le (k 0) 1; omega
        have h0sq : (kp 0 : ℝ) ^ 2 ≤ (k 1 : ℝ) ^ 2 := by
          change ((k 0 + 1 : ℤ) : ℝ) ^ 2 ≤ (k 1 : ℝ) ^ 2
          have : (k 0 + 1) ^ 2 ≤ (k 1) ^ 2 := by
            rw [← Int.natAbs_sq (k 0 + 1), ← Int.natAbs_sq (k 1)]
            exact_mod_cast Nat.pow_le_pow_left hk01_le 2
          exact_mod_cast this
        have h1sq : (kp 1 : ℝ) ^ 2 = (k 1 : ℝ) ^ 2 := rfl
        have h1le : (1 : ℝ) ≤ (k 1 : ℝ) ^ 2 := by
          have : (1 : ℤ) ≤ k 1 ^ 2 := by
            rw [← Int.natAbs_sq]; exact_mod_cast Nat.pow_pos (Int.natAbs_pos.2 hk1)
          exact_mod_cast this
        linarith
      have hts := hterm_le r kp
      have hval : trigDiffOp mizohataDiffOp (vr r) kp = Complex.I * (((k 1 : ℂ) / 2) * u k) := by
        rw [trigDiffOp_mizohataDiffOp_apply]
        have hk_eq : ![kp 0 - 1, kp 1] = k := by ext i; fin_cases i <;> simp [kp]
        have hv1 : vr r kp = 0 := ite_eq_right_iff.2 fun h ↦ absurd h (by simp [kp, r]; omega)
        have hv2 : vr r ![kp 0 - 1, kp 1] = u k := by
          rw [hk_eq]; exact ite_eq_left_iff.2 fun h ↦ absurd rfl h
        have hv3 : vr r ![kp 0 + 1, kp 1] = 0 :=
          ite_eq_right_iff.2 fun h ↦ absurd h (by simp [kp, r]; omega)
        have hkp1 : kp 1 = k 1 := rfl
        rw [hv1, hv2, hv3, hkp1]; ring
      rw [hval, norm_mul, Complex.norm_I, one_mul, norm_mul, norm_div,
        Complex.norm_intCast, Complex.norm_ofNat, mul_pow, div_pow, sq_abs] at hts
      have hcoef := one_le_twelve_mul_oneAddFreqSq_rpow_mul_sq hm hk1 hj
      have hsq : ‖u k‖ ^ 2 ≤ (4 * B r) ^ 2 := by
        have h4 : ‖u k‖ ^ 2 ≤
            12 * (oneAddFreqSq kp ^ m * (((k 1 : ℝ) ^ 2 / 4) * ‖u k‖ ^ 2)) := by
          calc ‖u k‖ ^ 2 = 1 * ‖u k‖ ^ 2 := (one_mul _).symm
            _ ≤ (12 * (oneAddFreqSq kp ^ m * ((k 1 : ℝ) ^ 2 / 4))) * ‖u k‖ ^ 2 :=
              mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
            _ = 12 * (oneAddFreqSq kp ^ m * (((k 1 : ℝ) ^ 2 / 4) * ‖u k‖ ^ 2)) := by ring
        have hts' : oneAddFreqSq kp ^ m * ((k 1 : ℝ) ^ 2 / 4 * ‖u k‖ ^ 2) ≤ B r ^ 2 := by
          simpa only [show (2 : ℝ) ^ 2 = 4 from by norm_num] using hts
        nlinarith [sq_nonneg (B r)]
      exact ((abs_le_of_sq_le_sq' hsq (by positivity)).2).trans (hB_le r hr_mem)

/-- For `-1 ≤ m`, `linSecPreimage mizohataDiffOp (sobolevSection m) ≤ factorialDualSection`. -/
theorem linSecPreimage_mizohata_le_factorialDual {m : ℝ} (hm : -1 ≤ m) :
    linSecPreimage mizohataDiffOp (sobolevSection m) ≤ factorialDualSection :=
  (linSecPreimage_mizohata_le_bounded hm).trans boundedSection_le_factorialDualSection

private def dyadicGrowthSeries (α : ℝ) : FormalSeries := fun k ↦
  if k 0 = 0 ∧ 0 < k 1 ∧ ((2 : ℕ) ^ Nat.log 2 (k 1).natAbs : ℤ) = k 1 then
    (((2 : ℝ) ^ (α * (Nat.log 2 (k 1).natAbs : ℝ)) : ℝ) : ℂ) else 0

private theorem dyadicGrowthSeries_pow (α : ℝ) (j : ℕ) :
    dyadicGrowthSeries α ![0, (2 : ℤ) ^ j] = (((2 : ℝ) ^ (α * (j : ℝ)) : ℝ) : ℂ) := by
  have hpos : (0 : ℤ) < (2 : ℤ) ^ j := by positivity
  simp [dyadicGrowthSeries, hpos]

private theorem dyadicGrowthSeries_eq_zero_of_not {α : ℝ} {k : Fin 2 → ℤ}
    (hk : ¬ (k 0 = 0 ∧ 0 < k 1 ∧ ((2 : ℕ) ^ Nat.log 2 (k 1).natAbs : ℤ) = k 1)) :
    dyadicGrowthSeries α k = 0 :=
  ite_eq_right_iff.2 (fun h ↦ absurd h hk)

private theorem norm_trigDiffOp_mizohata_of_supported_k0_zero {α C : ℝ} {v : FormalSeries}
    (hv : ∀ k : Fin 2 → ℤ, ‖v k‖ ≤ C * ‖dyadicGrowthSeries α k‖) (k : Fin 2 → ℤ) :
    ‖trigDiffOp mizohataDiffOp v k‖ ≤
      if k 0 = 1 ∨ k 0 = -1 then (C / 2) * |(k 1 : ℝ)| * ‖dyadicGrowthSeries α ![0, k 1]‖
      else 0 := by
  have hv0 : ∀ j : Fin 2 → ℤ, j 0 ≠ 0 → v j = 0 := fun j hj0 ↦
    norm_le_zero_iff.1 (by simpa [dyadicGrowthSeries_eq_zero_of_not fun h ↦ hj0 h.1] using hv j)
  rw [trigDiffOp_mizohataDiffOp_apply]
  split_ifs with hk1
  · rcases hk1 with h1 | hm1
    · have hk0 : k 0 ≠ 0 := by omega
      have hkp : ![k 0 + 1, k 1] 0 ≠ 0 := by simp [h1]
      have hkm : ![k 0 - 1, k 1] = ![0, k 1] := by ext i; fin_cases i <;> simp [h1]
      rw [hv0 k hk0, hv0 _ hkp, hkm]
      simp only [mul_zero, zero_add, sub_zero, norm_mul, Complex.norm_I, one_mul,
        norm_div, Complex.norm_intCast, Complex.norm_ofNat]
      calc (|(k 1 : ℝ)| / 2) * ‖v ![0, k 1]‖
          ≤ (|(k 1 : ℝ)| / 2) * (C * ‖dyadicGrowthSeries α ![0, k 1]‖) :=
            mul_le_mul_of_nonneg_left (hv _) (by positivity)
        _ = (C / 2) * |(k 1 : ℝ)| * ‖dyadicGrowthSeries α ![0, k 1]‖ := by ring
    · have hk0 : k 0 ≠ 0 := by omega
      have hkm : ![k 0 - 1, k 1] 0 ≠ 0 := by simp [hm1]
      have hkp : ![k 0 + 1, k 1] = ![0, k 1] := by ext i; fin_cases i <;> simp [hm1]
      rw [hv0 k hk0, hv0 _ hkm, hkp]
      simp only [mul_zero, zero_add, zero_sub, mul_neg, norm_neg, norm_mul, Complex.norm_I,
        one_mul, norm_div, Complex.norm_intCast, Complex.norm_ofNat]
      calc (|(k 1 : ℝ)| / 2) * ‖v ![0, k 1]‖
          ≤ (|(k 1 : ℝ)| / 2) * (C * ‖dyadicGrowthSeries α ![0, k 1]‖) :=
            mul_le_mul_of_nonneg_left (hv _) (by positivity)
        _ = (C / 2) * |(k 1 : ℝ)| * ‖dyadicGrowthSeries α ![0, k 1]‖ := by ring
  · rcases not_or.1 hk1 with ⟨hne1, hnem1⟩
    have hterm0 : (k 0 : ℂ) * v k = 0 := by
      by_cases hk0 : k 0 = 0
      · simp [hk0]
      · simp [hv0 k hk0]
    have hkm : ![k 0 - 1, k 1] 0 ≠ 0 := fun h ↦ hne1 (by rw [Matrix.cons_val_zero] at h; omega)
    have hkp : ![k 0 + 1, k 1] 0 ≠ 0 := fun h ↦ hnem1 (by rw [Matrix.cons_val_zero] at h; omega)
    rw [hterm0, hv0 _ hkm, hv0 _ hkp]
    simp only [sub_self, mul_zero, add_zero, norm_zero, le_refl]

private theorem summable_mizohata_branch_dyadic {m C : ℝ} (hm : m < -1) {v : FormalSeries}
    (hv : ∀ k : Fin 2 → ℤ, ‖v k‖ ≤ C * ‖dyadicGrowthSeries (-(m + 1) / 2) k‖)
    {s : ℤ} (hs : s = 1 ∨ s = -1) :
    Summable fun k : Fin 2 → ℤ ↦
      if k 0 = s then oneAddFreqSq k ^ m * ‖trigDiffOp mizohataDiffOp v k‖ ^ 2 else 0 := by
  let α : ℝ := -(m + 1) / 2
  let ι : ℕ → Fin 2 → ℤ := fun j ↦ ![s, (2 : ℤ) ^ j]
  have hι : Function.Injective ι := fun j₁ j₂ heq ↦
    Nat.pow_right_injective (by norm_num : 2 ≤ 2)
      (by have h1 := congrFun heq 1; dsimp [ι] at h1; exact_mod_cast h1)
  rw [← Function.Injective.summable_iff hι fun k hk ↦ ?_]
  · have hm1_lt : (2 : ℝ) ^ (m + 1) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    refine Summable.of_nonneg_of_le (fun _ ↦ by
        dsimp only [Function.comp_apply]; split_ifs
        · exact mul_nonneg (oneAddFreqSq_rpow_pos m _).le (sq_nonneg _)
        · exact le_rfl)
      (fun j ↦ ?_) ((summable_geometric_of_lt_one (by positivity) hm1_lt).mul_left (C ^ 2 / 4))
    dsimp only [Function.comp_apply]
    rw [show (ι j) 0 = s from rfl, ite_eq_left_iff.2 (fun h ↦ absurd rfl h)]
    have hk_norm : ‖trigDiffOp mizohataDiffOp v (ι j)‖ ≤
        (C / 2) * ((2 : ℝ) ^ (j : ℝ) * (2 : ℝ) ^ (α * (j : ℝ))) := by
      have h1 := norm_trigDiffOp_mizohata_of_supported_k0_zero hv (ι j)
      have h0 : (ι j) 0 = 1 ∨ (ι j) 0 = -1 := hs
      have h2 : (ι j) 1 = (2 : ℤ) ^ j := rfl
      rw [ite_eq_left_iff.2 (fun h ↦ absurd h0 h), h2, dyadicGrowthSeries_pow] at h1
      have hnormu : ‖(((2 : ℝ) ^ (α * (j : ℝ)) : ℝ) : ℂ)‖ = (2 : ℝ) ^ (α * (j : ℝ)) := by
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have habs2 : |(((2 : ℤ) ^ j : ℤ) : ℝ)| = (2 : ℝ) ^ (j : ℝ) := by
        push_cast; rw [abs_of_pos (by positivity), Real.rpow_natCast]
      rw [hnormu, habs2] at h1; linarith
    have hsq_norm : ‖trigDiffOp mizohataDiffOp v (ι j)‖ ^ 2 ≤
        (C ^ 2 / 4) * (2 : ℝ) ^ ((2 + 2 * α) * (j : ℝ)) := by
      have hpow2 := pow_le_pow_left₀ (norm_nonneg _) hk_norm 2
      have htwo : ((2 : ℝ) ^ (j : ℝ) * (2 : ℝ) ^ (α * (j : ℝ))) ^ 2 =
          (2 : ℝ) ^ ((2 + 2 * α) * (j : ℝ)) := by
        rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (j : ℝ)) 2,
          ← Real.rpow_natCast ((2 : ℝ) ^ (α * (j : ℝ))) 2,
          ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num),
          ← Real.rpow_add (by norm_num)]
        congr 1; ring
      rw [mul_pow, htwo, div_pow] at hpow2
      exact hpow2.trans_eq (by norm_num)
    have hfreq : oneAddFreqSq (ι j) ^ m ≤ (2 : ℝ) ^ ((2 * m) * (j : ℝ)) := by
      have hge : (2 : ℝ) ^ ((2 : ℝ) * (j : ℝ)) ≤ oneAddFreqSq (ι j) := by
        rw [oneAddFreqSq_def, freqSq_def]
        have h1 : (ι j 1 : ℝ) ^ 2 = (2 : ℝ) ^ ((2 : ℝ) * (j : ℝ)) := by
          change (((2 : ℤ) ^ j : ℤ) : ℝ) ^ 2 = _
          push_cast
          rw [← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_natCast _ 2,
            ← Real.rpow_mul (by norm_num)]
          congr 1; ring
        linarith [sq_nonneg (ι j 0 : ℝ)]
      have hle_m := Real.rpow_le_rpow_of_nonpos (by positivity) hge (by linarith : m ≤ 0)
      refine hle_m.trans_eq ?_
      rw [← Real.rpow_mul (by norm_num)]; congr 1; ring
    calc oneAddFreqSq (ι j) ^ m * ‖trigDiffOp mizohataDiffOp v (ι j)‖ ^ 2
        ≤ (2 : ℝ) ^ ((2 * m) * (j : ℝ)) *
            ((C ^ 2 / 4) * (2 : ℝ) ^ ((2 + 2 * α) * (j : ℝ))) :=
          mul_le_mul hfreq hsq_norm (sq_nonneg _) (by positivity)
      _ = (C ^ 2 / 4) * ((2 : ℝ) ^ (m + 1)) ^ j := by
          rw [mul_left_comm, ← Real.rpow_add (by norm_num),
            ← Real.rpow_natCast ((2 : ℝ) ^ (m + 1)) j, ← Real.rpow_mul (by norm_num)]
          congr 2; dsimp [α]; ring
  · by_contra hne
    have hks : k 0 = s := by
      by_contra hc; exact hne (ite_eq_right_iff.2 (fun h ↦ absurd h hc))
    rw [ite_eq_left_iff.2 (fun h ↦ absurd hks h)] at hne
    have hnorm : ‖trigDiffOp mizohataDiffOp v k‖ ≠ 0 := fun h0 ↦
      hne (by rw [h0, zero_pow two_ne_zero, mul_zero])
    have huk : dyadicGrowthSeries α ![0, k 1] ≠ 0 := fun hu0 ↦ by
      have h1 := norm_trigDiffOp_mizohata_of_supported_k0_zero hv k
      have hk1 : k 0 = 1 ∨ k 0 = -1 := hks ▸ hs
      rw [ite_eq_left_iff.2 (fun h ↦ absurd hk1 h), hu0, norm_zero, mul_zero] at h1
      exact hnorm (le_antisymm h1 (norm_nonneg _))
    have hcond : 0 < k 1 ∧ ((2 : ℕ) ^ Nat.log 2 (k 1).natAbs : ℤ) = k 1 := by
      by_contra hc
      exact huk (dyadicGrowthSeries_eq_zero_of_not fun h ↦ hc ⟨h.2.1, h.2.2⟩)
    refine hk ⟨Nat.log 2 (k 1).natAbs, ?_⟩
    ext i; fin_cases i
    · exact hks.symm
    · exact hcond.2

/-- Counterexample showing sharpness of `-1 ≤ m` (`main.tex` line 493): for every `m < -1`,
`linSecPreimage mizohataDiffOp (sobolevSection m)` is not contained in `factorialDualSection`. -/
theorem prop5_erratum_mizohata_neg_sobolev {m : ℝ} (hm : m < -1) :
    ¬ linSecPreimage mizohataDiffOp (sobolevSection m) ≤ factorialDualSection := by
  let α : ℝ := -(m + 1) / 2
  have hα : 0 < α := by dsimp [α]; linarith
  have hmem : dyadicGrowthSeries α ∈ linSecPreimage mizohataDiffOp (sobolevSection m) := by
    rw [← principalSection_le_iff, le_linSecPreimage_iff, linSecMap, linSecClosure_le_iff]
    rintro _ ⟨v, hv, rfl⟩
    rw [SetLike.mem_coe, mem_sobolevSection_iff, memRealSobolev_iff]
    rw [SetLike.mem_coe] at hv
    obtain ⟨C, _, hv_le⟩ := (moreRegular_def _ _).1 ((mem_principalSection_iff v _).1 hv)
    have hs1 := summable_mizohata_branch_dyadic hm hv_le (Or.inl rfl)
    have hsm1 := summable_mizohata_branch_dyadic hm hv_le (Or.inr rfl)
    refine Summable.of_nonneg_of_le
      (fun j ↦ mul_nonneg (oneAddFreqSq_rpow_pos m j).le (sq_nonneg _))
      (fun k ↦ ?_) (hs1.add hsm1)
    by_cases h1 : k 0 = 1
    · have hne : k 0 ≠ -1 := by omega
      rw [ite_eq_left_iff.2 (fun h ↦ absurd h1 h), ite_eq_right_iff.2 (fun h ↦ absurd h hne),
        add_zero]
    · by_cases hm1 : k 0 = -1
      · rw [ite_eq_right_iff.2 (fun h ↦ absurd h h1), ite_eq_left_iff.2 (fun h ↦ absurd hm1 h),
          zero_add]
      · have hzero : ‖trigDiffOp mizohataDiffOp v k‖ = 0 := by
          have hle := norm_trigDiffOp_mizohata_of_supported_k0_zero hv_le k
          rw [ite_eq_right_iff.2 (fun h ↦ by rcases h with h' | h' <;> contradiction)] at hle
          exact le_antisymm hle (norm_nonneg _)
        rw [hzero, zero_pow two_ne_zero, mul_zero]; positivity
  intro hle
  obtain ⟨K, _, hK⟩ := (memFactorialDual_def _).1 ((mem_factorialDualSection_iff _).1 (hle hmem))
  have hpow_le (j : ℕ) : ((2 : ℝ) ^ α) ^ j ≤ K := by
    have h1 := hK ![0, (2 : ℤ) ^ j]
    rw [dyadicGrowthSeries_pow] at h1
    simp only [Matrix.cons_val_zero, Int.natAbs_zero, Nat.factorial_zero, Nat.cast_one,
      mul_one, Complex.norm_real] at h1
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by norm_num) (α * (j : ℝ)))] at h1
    rwa [← Real.rpow_natCast ((2 : ℝ) ^ α) j, ← Real.rpow_mul (by norm_num)]
  have h2α : 1 < (2 : ℝ) ^ α := Real.one_lt_rpow (by norm_num) hα
  obtain ⟨N, hN⟩ := exists_nat_gt ((K - 1) / ((2 : ℝ) ^ α - 1))
  have hbern : 1 + (N : ℝ) * ((2 : ℝ) ^ α - 1) ≤ ((2 : ℝ) ^ α) ^ N := by
    simpa [add_sub_cancel] using one_add_mul_le_pow (a := (2 : ℝ) ^ α - 1) (by linarith) N
  have hlt : K < ((2 : ℝ) ^ α) ^ N := by
    have hmul : K - 1 < (N : ℝ) * ((2 : ℝ) ^ α - 1) := (div_lt_iff₀ (by linarith)).1 hN
    linarith
  exact hlt.not_ge (hpow_le N)

private def shiftAddOneOp : TrigDiffOperator where support := {0, ![1, 0]}; poly _ := 1
private theorem shiftAddOneOp_noIntRoot : TrigDiffHasNoIntRoot shiftAddOneOp :=
  ⟨⟨0, by simp [shiftAddOneOp]⟩, fun _ _ _ ↦ by simp [shiftAddOneOp]⟩
private theorem trigDiffOp_shiftAddOneOp_apply (u : FormalSeries) (k : Fin 2 → ℤ) :
    trigDiffOp shiftAddOneOp u k = u k + u (k - ![1, 0]) := by
  have h01 : (0 : Fin 2 → ℤ) ≠ ![1, 0] := by intro h; simpa using congrFun h 0
  rw [trigDiffOp_apply, shiftAddOneOp, Finset.sum_insert (by simp [h01]), Finset.sum_singleton]
  simp [sub_zero]

/-- Even under `TrigDiffHasNoIntRoot L`, the image `L '' α` of a linear section need not be
downward-closed (hence need not be a linear section). -/
theorem prop5_erratum_image_not_linearSection :
    ∃ L : TrigDiffOperator, ∃ α : LinearSection, TrigDiffHasNoIntRoot L ∧
      ¬ ∃ β : LinearSection, (β : Set FormalSeries) = trigDiffOp L '' (α : Set FormalSeries) := by
  refine ⟨shiftAddOneOp, principalSection (Pi.single 0 (1 : ℂ)), shiftAddOneOp_noIntRoot, ?_⟩
  rintro ⟨β, hβ⟩
  have hL0 : trigDiffOp shiftAddOneOp (Pi.single 0 (1 : ℂ)) ∈ β := by
    change _ ∈ (β : Set FormalSeries); rw [hβ]
    exact ⟨Pi.single 0 (1 : ℂ), self_mem_principalSection _, rfl⟩
  have h0 : Pi.single 0 (1 : ℂ) ∈ (β : Set FormalSeries) :=
    β.downward hL0 ((moreRegular_single_iff 0 _).2 (by rw [trigDiffOp_shiftAddOneOp_apply]; simp))
  rw [hβ] at h0; rcases h0 with ⟨v, hv, heq⟩
  have h00 := congrFun heq 0; have h10 := congrFun heq ![1, 0]
  rw [trigDiffOp_shiftAddOneOp_apply, Pi.single_eq_same] at h00
  rw [trigDiffOp_shiftAddOneOp_apply, Pi.single_eq_of_ne (by intro h; simpa using congrFun h 0)]
    at h10
  have hv_zero (j : Fin 2 → ℤ) (hj : j ≠ 0) : v j = 0 := by
    rcases (moreRegular_def _ _).1 ((mem_principalSection_iff v _).1 hv) with ⟨_, _, h⟩
    exact norm_le_zero_iff.1 (by simpa [Pi.single_eq_of_ne hj] using h j)
  have hs : (![1, 0] - ![1, 0] : Fin 2 → ℤ) = 0 := by ext i; fin_cases i <;> simp
  rw [hv_zero (0 - ![1, 0]) (by intro e; have := congrFun e 0; simp at this), add_zero] at h00
  rw [hv_zero ![1, 0] (by intro e; simpa using congrFun e 0), zero_add, hs, h00] at h10
  exact one_ne_zero h10

/-- `linSecMap L` need not preserve binary meets `⊓`, even under `TrigDiffHasNoIntRoot L`. -/
theorem prop5_erratum_not_inf_preserving :
    ∃ L : TrigDiffOperator, ∃ α β : LinearSection, TrigDiffHasNoIntRoot L ∧
      linSecMap L (α ⊓ β) ≠ linSecMap L α ⊓ linSecMap L β := by
  let α := principalSection (Pi.single 0 (1 : ℂ))
  let β := principalSection (Pi.single (![1, 0] : Fin 2 → ℤ) (1 : ℂ))
  refine ⟨shiftAddOneOp, α, β, shiftAddOneOp_noIntRoot, fun h ↦ ?_⟩
  have h01 : (0 : Fin 2 → ℤ) ≠ ![1, 0] := by intro e; simpa using congrFun e 0
  have hinf : α ⊓ β = ⊥ := by
    refine le_antisymm (fun u hu ↦ ?_) bot_le
    rcases (LinearSection.mem_inf).1 hu with ⟨hu₁, hu₂⟩
    rcases (moreRegular_def _ _).1 ((mem_principalSection_iff _ _).1 hu₁) with ⟨_, _, h₁⟩
    rcases (moreRegular_def _ _).1 ((mem_principalSection_iff _ _).1 hu₂) with ⟨_, _, h₂⟩
    rw [LinearSection.mem_bot]; ext k
    by_cases hk0 : k = 0
    · subst hk0; exact norm_le_zero_iff.1 (by simpa [Pi.single_eq_of_ne h01] using h₂ 0)
    · exact norm_le_zero_iff.1 (by simpa [Pi.single_eq_of_ne hk0] using h₁ k)
  have he1 : Pi.single (![1, 0] : Fin 2 → ℤ) (1 : ℂ) ∈
      linSecMap shiftAddOneOp α ⊓ linSecMap shiftAddOneOp β := ⟨
    (linSecMap shiftAddOneOp α).downward
      (subset_linSecClosure _ ⟨Pi.single 0 (1 : ℂ), self_mem_principalSection _, rfl⟩)
      ((moreRegular_single_iff _ _).2 (by rw [trigDiffOp_shiftAddOneOp_apply]; simp)),
    (linSecMap shiftAddOneOp β).downward
      (subset_linSecClosure _ ⟨Pi.single (![1, 0] : Fin 2 → ℤ) (1 : ℂ),
        self_mem_principalSection _, rfl⟩)
      ((moreRegular_single_iff _ _).2 (by rw [trigDiffOp_shiftAddOneOp_apply]; simp))⟩
  rw [← h, hinf, linSecMap_bot, LinearSection.mem_bot] at he1
  have h1 := congrFun he1 ![1, 0]; simp at h1

/-- Under `TrigDiffHasNoIntRoot L`, `L u = e^{i n x}` need not have a trigonometric polynomial
solution. -/
theorem prop5_erratum_no_trigPoly_solution :
    ∃ L : TrigDiffOperator, ∃ n : Fin 2 → ℤ, TrigDiffHasNoIntRoot L ∧
      ∀ u ∈ trigPolySection, trigDiffOp L u ≠ Pi.single n (1 : ℂ) := by
  refine ⟨shiftAddOneOp, 0, shiftAddOneOp_noIntRoot, fun u hu heq ↦ ?_⟩
  rw [mem_trigPolySection_iff] at hu
  have hrec (n : ℕ) : u ![(n : ℤ), 0] = (-1 : ℂ) ^ n * u ![0, 0] := by
    induction n with
    | zero => simp
    | succ n ih =>
        have hstep := congrFun heq ![(n + 1 : ℤ), 0]
        rw [trigDiffOp_shiftAddOneOp_apply, Pi.single_eq_of_ne (by
          intro e; have := congrFun e 0; simp at this; omega)] at hstep
        rw [show (![(n + 1 : ℤ), 0] - ![1, 0] : Fin 2 → ℤ) = ![(n : ℤ), 0] by
          ext i; fin_cases i <;> simp] at hstep
        have heq_u : u ![(n + 1 : ℤ), 0] = -u ![(n : ℤ), 0] := eq_neg_of_add_eq_zero_left hstep
        push_cast; rw [heq_u, ih, pow_succ]; ring
  have hneg (n : ℕ) : u ![-(n : ℤ) - 1, 0] = (-1 : ℂ) ^ n * (1 - u ![0, 0]) := by
    induction n with
    | zero =>
        have h0 := congrFun heq 0; rw [trigDiffOp_shiftAddOneOp_apply, Pi.single_eq_same] at h0
        rw [show (0 : Fin 2 → ℤ) = ![0, 0] by ext i; fin_cases i <;> rfl,
          show (![0, 0] - ![1, 0] : Fin 2 → ℤ) = ![-1, 0] by ext i; fin_cases i <;> simp] at h0
        simp only [pow_zero, one_mul]; exact eq_sub_of_add_eq' h0
    | succ n ih =>
        have hstep := congrFun heq ![-(n : ℤ) - 1, 0]
        rw [trigDiffOp_shiftAddOneOp_apply, Pi.single_eq_of_ne (by
          intro e; have := congrFun e 0; simp at this; omega)] at hstep
        rw [show (![-(n : ℤ) - 1, 0] - ![1, 0] : Fin 2 → ℤ) = ![-(n + 1 : ℤ) - 1, 0] by
          ext i; fin_cases i <;> simp; ring] at hstep
        have heq_u : u ![-(n + 1 : ℤ) - 1, 0] = -u ![-(n : ℤ) - 1, 0] :=
          eq_neg_of_add_eq_zero_right hstep
        push_cast; rw [heq_u, ih, pow_succ]; ring
  have hm1 : (-1 : ℂ) ≠ 0 := neg_ne_zero.2 one_ne_zero
  have hu0 : u ![0, 0] = 0 := by
    by_contra hne
    exact Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ ![(n : ℤ), 0])
      (fun a b hab ↦ Int.ofNat.inj (by simpa using congrFun hab 0)) (fun n ↦ by
        simp only [Set.mem_ofPred_eq, ne_eq]; rw [hrec n]
        exact mul_ne_zero (pow_ne_zero _ hm1) hne) hu
  exact Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ ![-(n : ℤ) - 1, 0])
    (fun a b hab ↦ by have := congrFun hab 0; simp at this; omega) (fun n ↦ by
      simp only [Set.mem_ofPred_eq, ne_eq]; rw [hneg n, hu0, sub_zero, mul_one]
      exact pow_ne_zero _ hm1) hu

/-- `linSecMap L` need not be surjective on `LinearSection` even under `TrigDiffHasNoIntRoot L`. -/
theorem prop5_erratum_not_surjective :
    ∃ L : TrigDiffOperator, ∃ γ : LinearSection, TrigDiffHasNoIntRoot L ∧
      ∀ α : LinearSection, linSecMap L α ≠ γ := by
  refine ⟨shiftAddOneOp, principalSection (Pi.single 0 (1 : ℂ)), shiftAddOneOp_noIntRoot,
    fun α hα ↦ ?_⟩
  have hex : ∃ v ∈ α, v ≠ 0 := by
    by_contra h; push Not at h
    have hbot : α = ⊥ := le_antisymm (fun v hv ↦ by simp [h v hv]) bot_le
    subst hbot; rw [linSecMap_bot] at hα
    have h0 : Pi.single 0 (1 : ℂ) ∈ (⊥ : LinearSection) := hα ▸ self_mem_principalSection _
    rw [LinearSection.mem_bot] at h0; simpa using congrFun h0 0
  rcases hex with ⟨v, hv, hv0⟩
  obtain ⟨k, hvk⟩ : ∃ k, v k ≠ 0 := by by_contra h; push Not at h; exact hv0 (funext fun k ↦ h k)
  have him_mem : trigDiffOp shiftAddOneOp (Pi.single k (1 : ℂ)) ∈
      principalSection (Pi.single 0 (1 : ℂ)) :=
    hα ▸ subset_linSecClosure _ ⟨Pi.single k (1 : ℂ), α.single_mem_of_ne_zero hv hvk, rfl⟩
  rcases (moreRegular_def _ _).1 ((mem_principalSection_iff _ _).1 him_mem) with ⟨C, _, hC⟩
  have h1 := hC k; have h2 := hC (k + ![1, 0])
  rw [trigDiffOp_shiftAddOneOp_apply, Pi.single_eq_same,
    Pi.single_eq_of_ne (by intro e; have := congrFun e 0; simp at this), add_zero, norm_one] at h1
  rw [trigDiffOp_shiftAddOneOp_apply, add_sub_cancel_right, Pi.single_eq_same,
    Pi.single_eq_of_ne (Ne.symm fun e ↦ by have := congrFun e 0; simp at this), zero_add,
    norm_one] at h2
  have hk0 : k = 0 := by by_contra hk_ne; simp [Pi.single_eq_of_ne hk_ne] at h1; linarith
  have h01 : (![1, 0] : Fin 2 → ℤ) ≠ 0 := by intro e; simpa using congrFun e 0
  rw [hk0, zero_add, Pi.single_eq_of_ne h01] at h2; norm_num at h2

/-- When `G = ⊤`, `linSecPreimage L ⊤ = ⊤` for every operator `L` with no integer root. -/
theorem prop5_erratum_top_eq_top :
    ∃ L : TrigDiffOperator, TrigDiffHasNoIntRoot L ∧ linSecPreimage L ⊤ = ⊤ :=
  ⟨shiftAddOneOp, shiftAddOneOp_noIntRoot,
    le_antisymm le_top ((le_linSecPreimage_iff shiftAddOneOp).2 le_top)⟩

/-- `TrigDiffWeakNonzero L` does not imply surjectivity of `trigDiffOp L`, nor
`linSecPreimage L G ≠ ⊤` for `G ≠ ⊤`. -/
theorem prop5_erratum_remark1_weak_nonzero_insufficient :
    ∃ L : TrigDiffOperator, ∃ G : LinearSection, TrigDiffWeakNonzero L ∧ G ≠ ⊤ ∧
      linSecPreimage L G = ⊤ ∧ ∃ f : FormalSeries, ∀ u : FormalSeries, trigDiffOp L u ≠ f := by
  let L : TrigDiffOperator :=
    { support := {0, ![1, 0]}
      poly := fun n ↦ if n = 0 then MvPolynomial.X 0 else MvPolynomial.X 0 + 1 }
  let GM : Submodule ℂ FormalSeries :=
    { carrier := { v | v 0 = 0 }, zero_mem' := rfl,
      add_mem' := fun ha hb ↦ by simp_all, smul_mem' := fun c _ ha ↦ by simp_all }
  let G : LinearSection := ⟨GM, fun {u v} hv huv ↦ by
    change v 0 = 0 at hv; change u 0 = 0
    obtain ⟨_, _, huv⟩ := (moreRegular_def _ _).1 huv
    exact norm_le_zero_iff.1 (by simpa [hv] using huv 0)⟩
  have hweak : TrigDiffWeakNonzero L := fun m ↦ by
    by_cases hm : m 0 = 0
    · exact ⟨![1, 0], by simp [L], by simp [L, show (![1, 0] : Fin 2 → ℤ) ≠ 0 by
        intro e; simpa using congrFun e 0, hm]⟩
    · exact ⟨0, by simp [L], by simp [L, Int.cast_ne_zero.2 hm]⟩
  have hzero (u : FormalSeries) : trigDiffOp L u 0 = 0 := by
    have h01 : (0 : Fin 2 → ℤ) ≠ ![1, 0] := by intro e; simpa using congrFun e 0
    rw [trigDiffOp_apply, Finset.sum_insert (by simp [h01]), Finset.sum_singleton]; dsimp [L]; simp
  have hGne : G ≠ ⊤ := fun h ↦ by
    have : Pi.single 0 (1 : ℂ) ∈ G := h ▸ LinearSection.mem_top
    change (Pi.single 0 (1 : ℂ) : FormalSeries) 0 = 0 at this; simp at this
  exact ⟨L, G, hweak, hGne, le_antisymm le_top ((le_linSecPreimage_iff L).2
    (linSecClosure_le_iff.2 fun _ ⟨u, _, h⟩ ↦ h ▸ hzero u)), Pi.single 0 1,
    fun u h ↦ by have := congrFun h 0; rw [hzero u] at this; simp at this⟩

end MizohataSectionAndErrata

end Papers.arxiv_2407_01632

end
