module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wlodek Bryc, "Stationary Distribution of
   open Asymmetric Simple Exclusion Processes on an Interval as a marginal of a two-layer
   ensemble", arXiv:2408.06535, https://arxiv.org/abs/2408.06535, DOI:
   https://doi.org/10.30757/ALEA.v22-04. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_06535.Defs
public import PaperLib.Probability.InteractingParticleSystem.SpinConfiguration
public import PaperLib.Probability.InteractingParticleSystem.JumpGenerator
public import PaperLib.Probability.MarkovProcess.MatrixUniformization
public import PaperLib.Probability.MarkovProcess.CycleFlux
public import PaperLib.Probability.MarkovProcess.UnichainErgodicity
public import PaperLib.Probability.MarkovProcess.IntertwiningDuality
public import Mathlib.Algebra.Polynomial.Eval.Defs

import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Topology.Algebra.Polynomial

/-!
# Open ASEP Generator, Ergodicity, Liggett Parameterization, and Basic Weight Equations

Formalization of the open asymmetric simple exclusion process (ASEP) Markov generator,
irreducibility, unique invariant measure, continuous-time convergence to equilibrium,
Liggett's boundary re-parameterization, the Brak--Essler--de Gier / Bryc--Świeca basic weight
equations telescoping theorem, and univariate polynomial / continuity properties in `(a, b)`.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2408_06535.openASEPRate`, `Papers.arxiv_2408_06535.openASEPGenerator`:
  transition rates and conservative Markov rate matrix of open ASEP on `{0, 1}^L`.
* `Papers.arxiv_2408_06535.openASEPGenerator_isIrreducibleGenerator`,
  `Papers.arxiv_2408_06535.existsUnique_stationary_openASEP`:
  irreducibility and uniqueness of the stationary distribution via uniformized unichains.
* `Papers.arxiv_2408_06535.openASEPStationary`,
  `Papers.arxiv_2408_06535.tendsto_vecMul_exp_openASEP`,
  `Papers.arxiv_2408_06535.openASEPStationary_eq_div_of_vecMul_eq_zero`:
  canonical stationary distribution, ergodicity, and characterization of nonzero null vectors.
* `Papers.arxiv_2408_06535.alphaOfParams`, `Papers.arxiv_2408_06535.betaOfParams`,
  `Papers.arxiv_2408_06535.gammaOfParams`, `Papers.arxiv_2408_06535.deltaOfParams`:
  standard ASEP boundary parameterization and Liggett specialization.
* `Papers.arxiv_2408_06535.IsBasicWeightSolution`,
  `Papers.arxiv_2408_06535.vecMul_openASEPGenerator_eq_zero_of_isBasicWeight`:
  basic weight equations and telescoping proof that solutions annihilate the ASEP generator.
* `Papers.arxiv_2408_06535.liggettGen`,
  `Papers.arxiv_2408_06535.exists_openASEPStationary_poly_a`,
  `Papers.arxiv_2408_06535.exists_openASEPStationary_poly_b`,
  `Papers.arxiv_2408_06535.continuousOn_openASEPStationary_liggett`:
  univariate polynomial representations and joint continuity on `{0 ≤ a, 0 ≤ b}`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2408.06535`):
* Section 1.1 (`\label{Fig1}`, `\eqref{AB=..}`,
  lines 304-422): open ASEP jump rates, generator, and Liggett's parameterization.
* Section 1.3 (`\eqref{P:ASEP}`, `\eqref{pini}`-`\eqref{pbulk}`, lines 526-545): basic weight
  equations and invariant measure characterization.
* Section 3 (`\label{sec:2ndproof}`, lines 1940-1942): rational/polynomial and continuous
  dependence of the invariant measure on the boundary parameters `(a, b)`.
-/

public section

namespace Papers.arxiv_2408_06535

open Filter
open scoped BigOperators Matrix Polynomial Topology

/-! ### 1. Open ASEP transition rates and Markov generator -/

section OpenASEPRateAndGenerator

private def flipSite {L : ℕ} (k : Fin L) (τ : Config L) : Config L :=
  Function.update τ k (!τ k)

private lemma flipSite_flipSite {L : ℕ} (k : Fin L) (τ : Config L) :
    flipSite k (flipSite k τ) = τ := by
  ext j; by_cases hj : j = k <;> simp [flipSite, hj]

private lemma flipSite_ne {L : ℕ} (k : Fin L) (τ : Config L) : flipSite k τ ≠ τ := by
  intro h; have hk := congrFun h k; cases hτ : τ k <;> simp [flipSite, hτ] at hk

private lemma flipSite_self {L : ℕ} (k : Fin L) (τ : Config L) : flipSite k τ k = !τ k := by
  simp [flipSite]

/-- Transition rate `openASEPRate L q α β γ δ τ τ'` of open ASEP on `L` sites with bulk left-hop
rate `q`, left boundary rates `(α, γ)`, and right boundary rates `(β, δ)`. At `L = 1`, left and
right boundary rates add on site `0`. At `L = 0`, all rates are `0`. -/
noncomputable def openASEPRate (L : ℕ) (q α β γ δ : ℝ) (τ τ' : Config L) : ℝ :=
  if hL : 0 < L then
    (if τ' = Function.update τ ⟨0, hL⟩ (!τ ⟨0, hL⟩) then
      if τ ⟨0, hL⟩ then γ else α
    else 0) +
    (if τ' = Function.update τ ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩
        (!τ ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩) then
      if τ ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩ then β else δ
    else 0) +
    ∑ i : Fin (L - 1),
      let iL : Fin L := ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le L 1)⟩
      let iR : Fin L := ⟨i.1 + 1, Nat.lt_sub_iff_add_lt.mp i.isLt⟩
      if τ' = ProbabilityTheory.swapCoord iL iR τ then
        if τ iL = true ∧ τ iR = false then 1
        else if τ iL = false ∧ τ iR = true then q
        else 0
      else 0
  else 0

/-- Definitional expansion of `openASEPRate`. -/
theorem openASEPRate_def (L : ℕ) (q α β γ δ : ℝ) :
    openASEPRate L q α β γ δ = fun τ τ' ↦
      if hL : 0 < L then
        (if τ' = Function.update τ ⟨0, hL⟩ (!τ ⟨0, hL⟩) then
          if τ ⟨0, hL⟩ then γ else α else 0) +
        (if τ' = Function.update τ ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩
            (!τ ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩) then
          if τ ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩ then β else δ else 0) +
        ∑ i : Fin (L - 1),
          let iL : Fin L := ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le L 1)⟩
          let iR : Fin L := ⟨i.1 + 1, Nat.lt_sub_iff_add_lt.mp i.isLt⟩
          if τ' = ProbabilityTheory.swapCoord iL iR τ then
            if τ iL = true ∧ τ iR = false then 1
            else if τ iL = false ∧ τ iR = true then q else 0 else 0
      else 0 := by ext τ τ'; rw [openASEPRate]

/-- Pointwise evaluation of `openASEPRate`. -/
theorem openASEPRate_apply (L : ℕ) (q α β γ δ : ℝ) (τ τ' : Config L) :
    openASEPRate L q α β γ δ τ τ' =
      if hL : 0 < L then
        (if τ' = Function.update τ ⟨0, hL⟩ (!τ ⟨0, hL⟩) then
          if τ ⟨0, hL⟩ then γ else α else 0) +
        (if τ' = Function.update τ ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩
            (!τ ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩) then
          if τ ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩ then β else δ else 0) +
        ∑ i : Fin (L - 1),
          let iL : Fin L := ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le L 1)⟩
          let iR : Fin L := ⟨i.1 + 1, Nat.lt_sub_iff_add_lt.mp i.isLt⟩
          if τ' = ProbabilityTheory.swapCoord iL iR τ then
            if τ iL = true ∧ τ iR = false then 1
            else if τ iL = false ∧ τ iR = true then q else 0 else 0
      else 0 := by rw [openASEPRate]

/-- At length `L = 0`, all open ASEP transition rates vanish. -/
@[simp, grind =]
theorem openASEPRate_zero (q α β γ δ : ℝ) (τ τ' : Config 0) :
    openASEPRate 0 q α β γ δ τ τ' = 0 := by
  rw [openASEPRate_apply]; simp

/-- Nonnegativity of every transition rate `openASEPRate L q α β γ δ τ τ'` when
`0 ≤ q, α, β, γ, δ`. -/
theorem openASEPRate_nonneg {L : ℕ} {q α β γ δ : ℝ} (hq : 0 ≤ q) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (τ τ' : Config L) :
    0 ≤ openASEPRate L q α β γ δ τ τ' := by
  rw [openASEPRate_apply]
  by_cases hL : 0 < L
  · rw [dite_eq_left hL]
    refine add_nonneg (add_nonneg ?_ ?_) (Finset.sum_nonneg fun (i : Fin (L - 1)) _ ↦ ?_)
    · split_ifs <;> linarith
    · split_ifs <;> linarith
    · dsimp only; split_ifs <;> linarith
  · rw [dite_eq_right hL]

/-- Off-diagonal nonnegativity of `openASEPRate L q α β γ δ` when `0 ≤ q, α, β, γ, δ`. -/
theorem openASEPRate_hasNonnegOffDiag (L : ℕ) {q α β γ δ : ℝ} (hq : 0 ≤ q) (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) :
    ProbabilityTheory.HasNonnegOffDiag (openASEPRate L q α β γ δ) :=
  ProbabilityTheory.hasNonnegOffDiag_of_nonneg (openASEPRate_nonneg hq hα hβ hγ hδ)

/-- Conservative Markov generator matrix `Q = jumpRateMatrix (openASEPRate L q α β γ δ)` of open
ASEP on `Config L`. -/
noncomputable def openASEPGenerator (L : ℕ) (q α β γ δ : ℝ) :
    Matrix (Config L) (Config L) ℝ :=
  ProbabilityTheory.jumpRateMatrix (openASEPRate L q α β γ δ)

/-- Definitional expansion of `openASEPGenerator`. -/
theorem openASEPGenerator_def (L : ℕ) (q α β γ δ : ℝ) :
    openASEPGenerator L q α β γ δ =
      ProbabilityTheory.jumpRateMatrix (openASEPRate L q α β γ δ) := by
  rw [openASEPGenerator]

/-- Entrywise evaluation of `openASEPGenerator`. -/
theorem openASEPGenerator_apply (L : ℕ) (q α β γ δ : ℝ) (τ τ' : Config L) :
    openASEPGenerator L q α β γ δ τ τ' =
      ProbabilityTheory.jumpRateMatrix (openASEPRate L q α β γ δ) τ τ' := by
  rw [openASEPGenerator]

/-- For `0 ≤ q, α, β, γ, δ`, `openASEPGenerator L q α β γ δ` is a `Matrix.IsMarkovGenerator`. -/
theorem openASEPGenerator_isMarkovGenerator (L : ℕ) {q α β γ δ : ℝ} (hq : 0 ≤ q) (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) :
    (openASEPGenerator L q α β γ δ).IsMarkovGenerator := by
  rw [openASEPGenerator_def, Matrix.isMarkovGenerator_jumpRateMatrix_iff]
  exact openASEPRate_hasNonnegOffDiag L hq hα hβ hγ hδ

end OpenASEPRateAndGenerator

/-! ### 2. Irreducibility, uniqueness, stationary distribution, and ergodicity -/

section IrreducibilityAndErgodicity

private lemma openASEPRate_pos_of_terms {L : ℕ} (hL : 0 < L) {q α β γ δ : ℝ} (hq : 0 ≤ q)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (τ τ' : Config L)
    (h :
      (0 < if τ' = Function.update τ ⟨0, hL⟩ (!τ ⟨0, hL⟩) then
        if τ ⟨0, hL⟩ then γ else α else 0) ∨
      (0 < if τ' = Function.update τ ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩
          (!τ ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩) then
        if τ ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩ then β else δ else 0) ∨
      ∃ i : Fin (L - 1),
        let iL : Fin L := ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le L 1)⟩
        let iR : Fin L := ⟨i.1 + 1, Nat.lt_sub_iff_add_lt.mp i.isLt⟩
        0 < if τ' = ProbabilityTheory.swapCoord iL iR τ then
          if τ iL = true ∧ τ iR = false then 1
          else if τ iL = false ∧ τ iR = true then q else 0 else 0) :
    0 < openASEPRate L q α β γ δ τ τ' := by
  rw [openASEPRate_apply, dite_eq_left hL]
  have h1 : 0 ≤ if τ' = Function.update τ ⟨0, hL⟩ (!τ ⟨0, hL⟩) then
      if τ ⟨0, hL⟩ then γ else α else 0 := by split_ifs <;> linarith
  have h2 : 0 ≤ if τ' = Function.update τ ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩
      (!τ ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩) then
      if τ ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩ then β else δ else 0 := by
    split_ifs <;> linarith
  have hnn : ∀ j : Fin (L - 1), 0 ≤
      let jL : Fin L := ⟨j.1, Nat.lt_of_lt_of_le j.isLt (Nat.sub_le L 1)⟩
      let jR : Fin L := ⟨j.1 + 1, Nat.lt_sub_iff_add_lt.mp j.isLt⟩
      if τ' = ProbabilityTheory.swapCoord jL jR τ then
        if τ jL = true ∧ τ jR = false then 1
        else if τ jL = false ∧ τ jR = true then q else 0 else 0 := fun j ↦ by
    dsimp only; split_ifs <;> linarith
  have h3 := Finset.sum_nonneg (s := (Finset.univ : Finset (Fin (L - 1)))) fun j _ ↦ hnn j
  rcases h with ha | hb | ⟨i, hi⟩
  · exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg ha h2) h3
  · exact add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos h1 hb) h3
  · exact add_pos_of_nonneg_of_pos (add_nonneg h1 h2)
      (lt_of_lt_of_le hi (Finset.single_le_sum (fun j _ ↦ hnn j) (Finset.mem_univ i)))

private lemma swapCoord_ne_of_ne {L : ℕ} {i j : Fin L} {τ : Config L} (hij : τ i ≠ τ j) :
    ProbabilityTheory.swapCoord i j τ ≠ τ := fun h ↦ by
  have h0 := congrFun h i
  rw [ProbabilityTheory.swapCoord_left] at h0
  exact hij h0.symm

private lemma sum_ite_flipSite_lt {L : ℕ} (w : Fin L → ℕ) (k : Fin L) (σ : Config L)
    (hσ : σ k = true) (hw : 0 < w k) :
    (∑ j : Fin L, if flipSite k σ j then w j else 0) < ∑ j : Fin L, if σ j then w j else 0 := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k),
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
  have hrest :
      ∑ j ∈ Finset.univ.erase k, (if flipSite k σ j then w j else 0) =
      ∑ j ∈ Finset.univ.erase k, (if σ j then w j else 0) :=
    Finset.sum_congr rfl fun j hj ↦ by simp [flipSite, Finset.ne_of_mem_erase hj]
  rw [hrest]
  simp only [flipSite, Function.update_self, hσ, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  omega

private lemma sum_ite_swapCoord_lt {L : ℕ} (w : Fin L → ℕ) {i j : Fin L} (σ : Config L)
    (hi : σ i = true) (hj : σ j = false) (hw : w j < w i) :
    (∑ k : Fin L, if ProbabilityTheory.swapCoord i j σ k then w k else 0) <
      ∑ k : Fin L, if σ k then w k else 0 := by
  have hne : i ≠ j := fun h ↦ by subst h; simp [hi] at hj
  have hsplit : ∀ f : Fin L → ℕ,
      (∑ k : Fin L, f k) = f i + f j + ∑ k ∈ (Finset.univ.erase i).erase j, f k := fun f ↦ by
    rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i),
      ← Finset.add_sum_erase (Finset.univ.erase i) f
        (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j⟩)]
    ring
  rw [hsplit (fun k ↦ if ProbabilityTheory.swapCoord i j σ k then w k else 0),
    hsplit (fun k ↦ if σ k then w k else 0)]
  have hrest :
      ∑ k ∈ (Finset.univ.erase i).erase j,
        (if ProbabilityTheory.swapCoord i j σ k then w k else 0) =
      ∑ k ∈ (Finset.univ.erase i).erase j, (if σ k then w k else 0) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [ProbabilityTheory.swapCoord_of_ne σ
      (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 (Finset.mem_erase.mp hk).1]
  rw [hrest, ProbabilityTheory.swapCoord_left, ProbabilityTheory.swapCoord_right, hi, hj]
  simp only [Bool.false_eq_true, ↓reduceIte, zero_add, add_zero]
  omega

private lemma reachable_to_empty {L : ℕ} {q α β γ δ : ℝ} (hq : 0 ≤ q) (hα : 0 ≤ α)
    (hβ : 0 < β) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (τ : Config L) :
    Relation.ReflTransGen
      (fun a b ↦ a ≠ b ∧ 0 < openASEPGenerator L q α β γ δ a b)
      τ (fun _ ↦ false) := by
  let w : Fin L → ℕ := fun j ↦ L - j.1
  let cost : Config L → ℕ := fun σ ↦ ∑ j : Fin L, if σ j then w j else 0
  suffices h : ∀ n : ℕ, ∀ σ : Config L, cost σ = n →
      Relation.ReflTransGen
        (fun a b ↦ a ≠ b ∧ 0 < openASEPGenerator L q α β γ δ a b)
        σ (fun _ ↦ false) from h (cost τ) τ rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro σ hcost
    by_cases hσ : σ = (fun _ ↦ false)
    · subst hσ; exact Relation.ReflTransGen.refl
    · have hL : 0 < L := by
        by_contra hL0
        have hL' : L = 0 := Nat.eq_zero_of_not_pos hL0
        subst hL'; exact hσ (Subsingleton.elim _ _)
      have hex : (Finset.univ.filter fun j : Fin L ↦ σ j = true).Nonempty := by
        rw [Finset.filter_nonempty_iff]
        by_contra! hall
        exact hσ (funext fun j ↦ Bool.eq_false_iff.mpr (hall j (Finset.mem_univ j)))
      let k : Fin L := (Finset.univ.filter fun j : Fin L ↦ σ j = true).max' hex
      have hk_true : σ k = true := (Finset.mem_filter.mp (Finset.max'_mem _ hex)).2
      have hk_max : ∀ j : Fin L, σ j = true → j ≤ k := fun j hj ↦
        Finset.le_max' _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
      by_cases hlast : k.1 = L - 1
      · have hσlast : σ ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩ = true :=
          (Fin.ext hlast : k = ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩) ▸ hk_true
        let σ' := flipSite ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩ σ
        have hne : σ ≠ σ' := (flipSite_ne _ σ).symm
        have hpos : 0 < openASEPGenerator L q α β γ δ σ σ' := by
          rw [openASEPGenerator_apply, ProbabilityTheory.jumpRateMatrix_of_ne _ hne]
          exact openASEPRate_pos_of_terms hL hq hα hβ.le hγ hδ σ σ'
            (Or.inr (Or.inl (by simp [σ', flipSite, hσlast, hβ])))
        have hlt : cost σ' < n := by
          rw [← hcost]
          exact sum_ite_flipSite_lt w _ σ hσlast (by dsimp [w]; omega)
        exact Relation.ReflTransGen.head ⟨hne, hpos⟩ (ih (cost σ') hlt σ' rfl)
      · have hkl : k.1 < L - 1 := by have := k.isLt; omega
        let i : Fin (L - 1) := ⟨k.1, hkl⟩
        let iL : Fin L := ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le L 1)⟩
        let iR : Fin L := ⟨i.1 + 1, Nat.lt_sub_iff_add_lt.mp i.isLt⟩
        have hiL_true : σ iL = true := (Fin.ext rfl : iL = k) ▸ hk_true
        have hiR_false : σ iR = false := by
          by_contra htrue
          have := hk_max iR (Bool.eq_true_of_not_eq_false htrue)
          change iR.1 ≤ k.1 at this
          simp only [iR, i] at this; omega
        let σ' := ProbabilityTheory.swapCoord iL iR σ
        have hne : σ ≠ σ' := (swapCoord_ne_of_ne (by rw [hiL_true, hiR_false]; decide)).symm
        have hpos : 0 < openASEPGenerator L q α β γ δ σ σ' := by
          rw [openASEPGenerator_apply, ProbabilityTheory.jumpRateMatrix_of_ne _ hne]
          exact openASEPRate_pos_of_terms hL hq hα hβ.le hγ hδ σ σ'
            (Or.inr (Or.inr ⟨i, by simp [σ', iL, iR, hiL_true, hiR_false]⟩))
        have hlt : cost σ' < n := by
          rw [← hcost]
          exact sum_ite_swapCoord_lt w σ hiL_true hiR_false
            (by dsimp [w, iL, iR]; have := iR.isLt; omega)
        exact Relation.ReflTransGen.head ⟨hne, hpos⟩ (ih (cost σ') hlt σ' rfl)

private lemma reachable_from_empty {L : ℕ} {q α β γ δ : ℝ} (hq : 0 ≤ q) (hα : 0 < α)
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (τ : Config L) :
    Relation.ReflTransGen
      (fun a b ↦ a ≠ b ∧ 0 < openASEPGenerator L q α β γ δ a b)
      (fun _ ↦ false) τ := by
  let w : Fin L → ℕ := fun j ↦ j.1 + 1
  let cost : Config L → ℕ := fun σ ↦ ∑ j : Fin L, if σ j then w j else 0
  suffices h : ∀ n : ℕ, ∀ σ : Config L, cost σ = n →
      Relation.ReflTransGen
        (fun a b ↦ a ≠ b ∧ 0 < openASEPGenerator L q α β γ δ a b)
        (fun _ ↦ false) σ from h (cost τ) τ rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro σ hcost
    by_cases hσ : σ = (fun _ ↦ false)
    · subst hσ; exact Relation.ReflTransGen.refl
    · have hL : 0 < L := by
        by_contra hL0
        have hL' : L = 0 := Nat.eq_zero_of_not_pos hL0
        subst hL'; exact hσ (Subsingleton.elim _ _)
      have hex : (Finset.univ.filter fun j : Fin L ↦ σ j = true).Nonempty := by
        rw [Finset.filter_nonempty_iff]
        by_contra! hall
        exact hσ (funext fun j ↦ Bool.eq_false_iff.mpr (hall j (Finset.mem_univ j)))
      let k : Fin L := (Finset.univ.filter fun j : Fin L ↦ σ j = true).min' hex
      have hk_true : σ k = true := (Finset.mem_filter.mp (Finset.min'_mem _ hex)).2
      have hk_min : ∀ j : Fin L, σ j = true → k ≤ j := fun j hj ↦
        Finset.min'_le _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
      by_cases hzero : k.1 = 0
      · have hσ0 : σ ⟨0, hL⟩ = true := (Fin.ext hzero : k = ⟨0, hL⟩) ▸ hk_true
        let σ' := flipSite ⟨0, hL⟩ σ
        have hσ'0 : σ' ⟨0, hL⟩ = false := by simp [σ', flipSite, hσ0]
        have hne : σ' ≠ σ := flipSite_ne ⟨0, hL⟩ σ
        have hpos : 0 < openASEPGenerator L q α β γ δ σ' σ := by
          rw [openASEPGenerator_apply, ProbabilityTheory.jumpRateMatrix_of_ne _ hne]
          have hfl : σ = Function.update σ' ⟨0, hL⟩ (!σ' ⟨0, hL⟩) :=
            (flipSite_flipSite ⟨0, hL⟩ σ).symm
          refine openASEPRate_pos_of_terms hL hq hα.le hβ hγ hδ σ' σ (Or.inl ?_)
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hfl h,
            ite_eq_right_iff.mpr fun h ↦ absurd (hσ'0.symm.trans h) Bool.false_ne_true]
          exact hα
        have hlt : cost σ' < n := by
          rw [← hcost]
          exact sum_ite_flipSite_lt w _ σ hσ0 (by dsimp [w]; omega)
        exact Relation.ReflTransGen.tail (ih (cost σ') hlt σ' rfl) ⟨hne, hpos⟩
      · have hk_pos : 0 < k.1 := Nat.pos_of_ne_zero hzero
        let i : Fin (L - 1) := ⟨k.1 - 1, by have := k.isLt; omega⟩
        let iL : Fin L := ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le L 1)⟩
        let iR : Fin L := ⟨i.1 + 1, Nat.lt_sub_iff_add_lt.mp i.isLt⟩
        have hiR_true : σ iR = true := (Fin.ext (by simp [iR, i]; omega) : iR = k) ▸ hk_true
        have hiL_false : σ iL = false := by
          by_contra htrue
          have := hk_min iL (Bool.eq_true_of_not_eq_false htrue)
          change k.1 ≤ iL.1 at this
          simp only [iL, i] at this; omega
        let σ' := ProbabilityTheory.swapCoord iL iR σ
        have hne : σ' ≠ σ := swapCoord_ne_of_ne (by rw [hiL_false, hiR_true]; decide)
        have hpos : 0 < openASEPGenerator L q α β γ δ σ' σ := by
          rw [openASEPGenerator_apply, ProbabilityTheory.jumpRateMatrix_of_ne _ hne]
          have hswap : σ = ProbabilityTheory.swapCoord iL iR σ' := by simp [σ']
          have h1 : σ' iL = true := by simp [σ', hiR_true]
          have h2 : σ' iR = false := by simp [σ', hiL_false]
          refine openASEPRate_pos_of_terms hL hq hα.le hβ hγ hδ σ' σ (Or.inr (Or.inr ⟨i, ?_⟩))
          dsimp only
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hswap h,
            ite_eq_left_iff.mpr fun h ↦ absurd ⟨h1, h2⟩ h]
          exact one_pos
        have hlt : cost σ' < n := by
          rw [← hcost, show σ' = ProbabilityTheory.swapCoord iR iL σ from
            ProbabilityTheory.swapCoord_comm iL iR σ]
          exact sum_ite_swapCoord_lt w σ hiR_true hiL_false (by dsimp [w, iL, iR]; omega)
        exact Relation.ReflTransGen.tail (ih (cost σ') hlt σ' rfl) ⟨hne, hpos⟩

/-- For `0 ≤ q`, `0 < α`, `0 < β`, `0 ≤ γ`, `0 ≤ δ`, the open ASEP generator
`openASEPGenerator L q α β γ δ` is an irreducible Markov generator
(`Matrix.IsIrreducibleGenerator`). -/
theorem openASEPGenerator_isIrreducibleGenerator (L : ℕ) {q α β γ δ : ℝ} (hq : 0 ≤ q)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) :
    (openASEPGenerator L q α β γ δ).IsIrreducibleGenerator := by
  rw [Matrix.isIrreducibleGenerator_iff]
  refine ⟨openASEPGenerator_isMarkovGenerator L hq hα.le hβ.le hγ hδ, fun τ τ' ↦ ?_⟩
  exact (reachable_to_empty hq hα.le hβ hγ hδ τ).trans
    (reachable_from_empty hq hα hβ.le hγ hδ τ')

private lemma uniformizedChain_isUnichain_openASEP (L : ℕ) {q α β γ δ : ℝ} (hq : 0 ≤ q)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) :
    let Q := openASEPGenerator L q α β γ δ
    let Λ := Matrix.maxDepartureRate Q + 1
    (Matrix.uniformizedChain Q Λ).IsUnichain := by
  intro Q Λ
  have hIrr := openASEPGenerator_isIrreducibleGenerator L hq hα hβ hγ hδ
  have hM := hIrr.isMarkovGenerator
  have hΛ : 0 < Λ := by linarith [Matrix.maxDepartureRate_nonneg hM.isMetzler]
  have hbound : ∀ i, Matrix.departureRate Q i ≤ Λ := fun i ↦ by
    linarith [Matrix.departureRate_le_maxDepartureRate Q i]
  have hstoch := Matrix.isStochasticMatrix_uniformizedChain hM hΛ hbound
  rw [Matrix.isUnichain_iff_exists_forall_pow_pos hstoch]
  refine ⟨fun _ ↦ false, fun τ ↦ ?_⟩
  suffices key : ∀ σ : Config L,
      Relation.ReflTransGen (fun a b ↦ a ≠ b ∧ 0 < Q a b) τ σ →
      ∃ n : ℕ, 0 < (Matrix.uniformizedChain Q Λ ^ n) τ σ from
    key (fun _ ↦ false) (hIrr.reachable τ (fun _ ↦ false))
  intro σ hreach
  induction hreach with
  | refl => exact ⟨0, by simp⟩
  | @tail b c _ hbc ih =>
    obtain ⟨n, hn⟩ := ih
    refine ⟨n + 1, ?_⟩
    have hpow_nn := (Matrix.isStochasticMatrix_uniformizedChain_pow hM hΛ hbound n).nonneg
    have hPbc : 0 < Matrix.uniformizedChain Q Λ b c := by
      rw [Matrix.uniformizedChain_of_ne Q Λ hbc.1]
      exact mul_pos (inv_pos.mpr hΛ) hbc.2
    have hmul : 0 < (Matrix.uniformizedChain Q Λ ^ n) τ b * Matrix.uniformizedChain Q Λ b c :=
      mul_pos hn hPbc
    rw [pow_succ, Matrix.mul_apply]
    exact hmul.trans_le (Finset.single_le_sum
      (fun k _ ↦ mul_nonneg (hpow_nn τ k) (hstoch.nonneg k c)) (Finset.mem_univ b))

/-- Uniqueness and existence of the stationary probability distribution for open ASEP when
`0 ≤ q`, `0 < α`, `0 < β`, `0 ≤ γ`, `0 ≤ δ`. -/
theorem existsUnique_stationary_openASEP (L : ℕ) {q α β γ δ : ℝ} (hq : 0 ≤ q) (hα : 0 < α)
    (hβ : 0 < β) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) :
    ∃! π : Config L → ℝ,
      ProbabilityTheory.IsProbDist π ∧ π ᵥ* openASEPGenerator L q α β γ δ = 0 := by
  let Q := openASEPGenerator L q α β γ δ
  let Λ := Matrix.maxDepartureRate Q + 1
  have hM := openASEPGenerator_isMarkovGenerator L hq hα.le hβ.le hγ hδ
  have hΛ : 0 < Λ := by linarith [Matrix.maxDepartureRate_nonneg hM.isMetzler]
  have hbound : ∀ i, Matrix.departureRate Q i < Λ := fun i ↦ by
    linarith [Matrix.departureRate_le_maxDepartureRate Q i]
  exact (hM.isUnichain_uniformizedChain_iff hΛ hbound).mp
    (uniformizedChain_isUnichain_openASEP L hq hα hβ hγ hδ)

/-- Canonical stationary distribution of open ASEP on `Config L`, defined via the matrix-tree
stationary weights `Q.stationaryWeight` of `openASEPGenerator L q α β γ δ`. -/
noncomputable def openASEPStationary (L : ℕ) (q α β γ δ : ℝ) : Config L → ℝ :=
  (openASEPGenerator L q α β γ δ).stationaryWeight

/-- Definitional expansion of `openASEPStationary`. -/
theorem openASEPStationary_def (L : ℕ) (q α β γ δ : ℝ) :
    openASEPStationary L q α β γ δ = (openASEPGenerator L q α β γ δ).stationaryWeight := by
  rw [openASEPStationary]

/-- Pointwise evaluation of `openASEPStationary`. -/
@[simp, grind =]
theorem openASEPStationary_apply (L : ℕ) (q α β γ δ : ℝ) (τ : Config L) :
    openASEPStationary L q α β γ δ τ = (openASEPGenerator L q α β γ δ).stationaryWeight τ := by
  rw [openASEPStationary]

/-- Strict positivity of every stationary probability `openASEPStationary L q α β γ δ τ`. -/
theorem openASEPStationary_pos (L : ℕ) {q α β γ δ : ℝ} (hq : 0 ≤ q) (hα : 0 < α)
    (hβ : 0 < β) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (τ : Config L) :
    0 < openASEPStationary L q α β γ δ τ := by
  rw [openASEPStationary_apply]
  exact Matrix.stationaryWeight_pos
    (openASEPGenerator_isIrreducibleGenerator L hq hα hβ hγ hδ) τ

/-- Nonnegativity of `openASEPStationary L q α β γ δ τ`. -/
theorem openASEPStationary_nonneg (L : ℕ) {q α β γ δ : ℝ} (hq : 0 ≤ q) (hα : 0 < α)
    (hβ : 0 < β) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (τ : Config L) :
    0 ≤ openASEPStationary L q α β γ δ τ :=
  (openASEPStationary_pos L hq hα hβ hγ hδ τ).le

/-- Normalization `∑ τ, openASEPStationary L q α β γ δ τ = 1`. -/
theorem sum_openASEPStationary (L : ℕ) {q α β γ δ : ℝ} (hq : 0 ≤ q) (hα : 0 < α)
    (hβ : 0 < β) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) :
    ∑ τ : Config L, openASEPStationary L q α β γ δ τ = 1 := by
  simp only [openASEPStationary_apply]
  exact Matrix.sum_stationaryWeight_eq_one
    (openASEPGenerator_isIrreducibleGenerator L hq hα hβ hγ hδ)

/-- `openASEPStationary L q α β γ δ` is a probability distribution on `Config L`. -/
theorem openASEPStationary_isProbDist (L : ℕ) {q α β γ δ : ℝ} (hq : 0 ≤ q) (hα : 0 < α)
    (hβ : 0 < β) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) :
    ProbabilityTheory.IsProbDist (openASEPStationary L q α β γ δ) :=
  ProbabilityTheory.isProbDist_iff.mpr
    ⟨openASEPStationary_nonneg L hq hα hβ hγ hδ, sum_openASEPStationary L hq hα hβ hγ hδ⟩

/-- Left null-vector equation
`openASEPStationary L q α β γ δ ᵥ* openASEPGenerator L q α β γ δ = 0`. -/
theorem openASEPStationary_vecMul_eq_zero (L : ℕ) {q α β γ δ : ℝ} (hq : 0 ≤ q) (hα : 0 < α)
    (hβ : 0 < β) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) :
    openASEPStationary L q α β γ δ ᵥ* openASEPGenerator L q α β γ δ = 0 := by
  rw [openASEPStationary_def]
  exact Matrix.stationaryWeight_vecMul_eq_zero
    (openASEPGenerator_isIrreducibleGenerator L hq hα hβ hγ hδ)

/-- `openASEPStationary` is a stationary measure of the uniformized discrete-time chain
`Matrix.uniformizedChain (openASEPGenerator L q α β γ δ) Λ` for any nonzero `Λ`. -/
theorem openASEPStationary_isStationaryMeasure (L : ℕ) {q α β γ δ Λ : ℝ} (hq : 0 ≤ q)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hΛ : Λ ≠ 0) :
    ProbabilityTheory.IsStationaryMeasure
      (Matrix.uniformizedChain (openASEPGenerator L q α β γ δ) Λ)
      (openASEPStationary L q α β γ δ) :=
  (Matrix.isStationaryMeasure_uniformizedChain_iff _ hΛ _).mpr
    (openASEPStationary_vecMul_eq_zero L hq hα hβ hγ hδ)

/-- The probability measure associated to `openASEPStationary` is jump-invariant for
`openASEPRate L q α β γ δ`. -/
theorem openASEPStationary_isJumpInvariant (L : ℕ) {q α β γ δ : ℝ} (hq : 0 ≤ q)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) :
    ProbabilityTheory.IsJumpInvariant
      (openASEPStationary_isProbDist L hq hα hβ hγ hδ).toPMF.toMeasure
      (openASEPRate L q α β γ δ) := by
  rw [ProbabilityTheory.isJumpInvariant_iff_vecMul_jumpRateMatrix, ← openASEPGenerator_def]
  have hvec :
      (fun y : Config L ↦
        ((openASEPStationary_isProbDist L hq hα hβ hγ hδ).toPMF.toMeasure).real {y}) =
      openASEPStationary L q α β γ δ := by
    ext y
    rw [MeasureTheory.measureReal_def,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y),
      ProbabilityTheory.IsProbDist.toPMF_apply,
      ENNReal.toReal_ofReal (openASEPStationary_nonneg L hq hα hβ hγ hδ y)]
  rw [hvec]
  exact openASEPStationary_vecMul_eq_zero L hq hα hβ hγ hδ

/-- Continuous-time ergodicity: from any initial probability distribution `μ`, the open ASEP
semigroup `μ ᵥ* exp (t • Q)` converges pointwise as `t → ∞` to `openASEPStationary`. -/
theorem tendsto_vecMul_exp_openASEP (L : ℕ) {q α β γ δ : ℝ} (hq : 0 ≤ q) (hα : 0 < α)
    (hβ : 0 < β) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) {μ : Config L → ℝ}
    (hμ : ProbabilityTheory.IsProbDist μ) (τ : Config L) :
    Tendsto
      (fun t : ℝ ↦ (μ ᵥ* NormedSpace.exp (t • openASEPGenerator L q α β γ δ)) τ)
      atTop (𝓝 (openASEPStationary L q α β γ δ τ)) :=
  (openASEPGenerator_isMarkovGenerator L hq hα.le hβ.le hγ hδ)
    |>.tendsto_vecMul_exp_smul_apply_of_unique_stationary
      (existsUnique_stationary_openASEP L hq hα hβ hγ hδ)
      (openASEPStationary_vecMul_eq_zero L hq hα hβ hγ hδ)
      (openASEPStationary_isProbDist L hq hα hβ hγ hδ) hμ τ

/-- Continuous-time total-variation convergence of `μ ᵥ* exp (t • Q)` to `openASEPStationary`. -/
theorem tendsto_tvDistVec_vecMul_exp_openASEP (L : ℕ) {q α β γ δ : ℝ} (hq : 0 ≤ q)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) {μ : Config L → ℝ}
    (hμ : ProbabilityTheory.IsProbDist μ) :
    Tendsto
      (fun t : ℝ ↦
        ProbabilityTheory.tvDistVec
          (μ ᵥ* NormedSpace.exp (t • openASEPGenerator L q α β γ δ))
          (openASEPStationary L q α β γ δ))
      atTop (𝓝 0) :=
  (openASEPGenerator_isMarkovGenerator L hq hα.le hβ.le hγ hδ)
    |>.tendsto_tvDistVec_vecMul_exp_smul_of_unique_stationary
      (existsUnique_stationary_openASEP L hq hα hβ hγ hδ)
      (openASEPStationary_vecMul_eq_zero L hq hα hβ hγ hδ)
      (openASEPStationary_isProbDist L hq hα hβ hγ hδ) hμ

/-- Any stationary probability distribution for `openASEPGenerator L q α β γ δ` equals
`openASEPStationary L q α β γ δ`. -/
theorem openASEPStationary_eq_of_isProbDist (L : ℕ) {q α β γ δ : ℝ} (hq : 0 ≤ q) (hα : 0 < α)
    (hβ : 0 < β) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) {π : Config L → ℝ}
    (hπ_prob : ProbabilityTheory.IsProbDist π)
    (hπ_vec : π ᵥ* openASEPGenerator L q α β γ δ = 0) :
    π = openASEPStationary L q α β γ δ := by
  obtain ⟨π₀, _, huniq⟩ := existsUnique_stationary_openASEP L hq hα hβ hγ hδ
  exact (huniq π ⟨hπ_prob, hπ_vec⟩).trans
    (huniq _ ⟨openASEPStationary_isProbDist L hq hα hβ hγ hδ,
      openASEPStationary_vecMul_eq_zero L hq hα hβ hγ hδ⟩).symm

/-- Any vector `Φ : Config L → ℝ` (without sign restrictions) satisfying `Φ ᵥ* Q = 0` and
`∑ σ, Φ σ ≠ 0` normalizes to `openASEPStationary`. -/
theorem openASEPStationary_eq_div_of_vecMul_eq_zero (L : ℕ) {q α β γ δ : ℝ} (hq : 0 ≤ q)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) {Φ : Config L → ℝ}
    (hΦ : Φ ᵥ* openASEPGenerator L q α β γ δ = 0)
    (hsum : ∑ σ : Config L, Φ σ ≠ 0) (τ : Config L) :
    openASEPStationary L q α β γ δ τ = Φ τ / ∑ σ : Config L, Φ σ := by
  let Q := openASEPGenerator L q α β γ δ
  let π := openASEPStationary L q α β γ δ
  let S := ∑ σ : Config L, Φ σ
  let ψ : Config L → ℝ := S⁻¹ • Φ
  have hψ_sum : ∑ σ : Config L, ψ σ = 1 := by
    simp only [ψ, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]; exact inv_mul_cancel₀ hsum
  have hψ_vec : ψ ᵥ* Q = 0 := by
    change (S⁻¹ • Φ) ᵥ* Q = 0; rw [Matrix.smul_vecMul, hΦ, smul_zero]
  have hπ_sum : ∑ σ : Config L, π σ = 1 :=
    (openASEPStationary_isProbDist L hq hα hβ hγ hδ).sum_eq_one
  have hπ_vec : π ᵥ* Q = 0 := openASEPStationary_vecMul_eq_zero L hq hα hβ hγ hδ
  let m : ℝ := Finset.univ.inf' Finset.univ_nonempty π
  have hm_pos : 0 < m :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun σ _ ↦
      openASEPStationary_pos L hq hα hβ hγ hδ σ
  let M : ℝ := 1 + Finset.univ.sup' Finset.univ_nonempty (fun σ ↦ |ψ σ - π σ|)
  have hM_pos : 0 < M := by
    obtain ⟨σ₀⟩ := (inferInstance : Nonempty (Config L))
    have hle := Finset.le_sup' (fun σ ↦ |ψ σ - π σ|) (Finset.mem_univ σ₀)
    linarith [abs_nonneg (ψ σ₀ - π σ₀)]
  let ε : ℝ := m / M
  have hε_pos : 0 < ε := div_pos hm_pos hM_pos
  let ν : Config L → ℝ := fun σ ↦ π σ + ε * (ψ σ - π σ)
  have hν_nn : ∀ σ : Config L, 0 ≤ ν σ := fun σ ↦ by
    have hle_M : |ψ σ - π σ| ≤ M := by
      have := Finset.le_sup' (fun σ ↦ |ψ σ - π σ|) (Finset.mem_univ σ)
      linarith
    have hmul_le : ε * |ψ σ - π σ| ≤ m := by
      calc ε * |ψ σ - π σ|
          = m * (|ψ σ - π σ| / M) := by simp only [ε]; ring
        _ ≤ m * 1 := mul_le_mul_of_nonneg_left ((div_le_one hM_pos).mpr hle_M) hm_pos.le
        _ = m := mul_one m
    have hm_le : m ≤ π σ := Finset.inf'_le π (Finset.mem_univ σ)
    have hneg_mul : -(ε * (ψ σ - π σ)) ≤ ε * |ψ σ - π σ| := by
      rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (neg_le_abs _) hε_pos.le
    linarith
  have hν_sum : ∑ σ : Config L, ν σ = 1 := by
    simp only [ν, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
      hπ_sum, hψ_sum]
    ring
  have hν_vec : ν ᵥ* Q = 0 := by
    have hν_eq : ν = π + ε • (ψ + (-1 : ℝ) • π) := by ext σ; simp [ν]; ring
    rw [hν_eq, Matrix.add_vecMul, Matrix.smul_vecMul, Matrix.add_vecMul, hπ_vec, hψ_vec,
      Matrix.smul_vecMul, hπ_vec]
    simp
  have hν_eq : ν = π :=
    openASEPStationary_eq_of_isProbDist L hq hα hβ hγ hδ
      (ProbabilityTheory.isProbDist_iff.mpr ⟨hν_nn, hν_sum⟩) hν_vec
  have hτ : ε * (ψ τ - π τ) = 0 := by
    have := congrFun hν_eq τ; dsimp [ν] at this; linarith
  have hψτ : ψ τ = π τ := sub_eq_zero.mp ((mul_eq_zero.mp hτ).resolve_left hε_pos.ne')
  change π τ = _; rw [← hψτ]; simp [ψ, S, div_eq_inv_mul]

end IrreducibilityAndErgodicity

/-! ### 3. Liggett's re-parameterization -/

section LiggettReparameterization

/-- Standard ASEP boundary parameter `\alpha = (1 - q) / ((1 + u)(1 + v))` in terms of
`(q, u, v)` (`\eqref{Greek2ASEP}`). -/
noncomputable def alphaOfParams (q u v : ℝ) : ℝ := (1 - q) / ((1 + u) * (1 + v))

/-- Definitional expansion of `alphaOfParams`. -/
theorem alphaOfParams_def :
    alphaOfParams = fun q u v : ℝ ↦ (1 - q) / ((1 + u) * (1 + v)) := by
  ext q u v; rw [alphaOfParams]

/-- Pointwise evaluation of `alphaOfParams`. -/
@[simp, grind =]
theorem alphaOfParams_apply (q u v : ℝ) :
    alphaOfParams q u v = (1 - q) / ((1 + u) * (1 + v)) := by rw [alphaOfParams]

/-- Standard ASEP boundary parameter `\beta = (1 - q) / ((1 + u)(1 + v))` (`\eqref{Greek2ASEP}`).
-/
noncomputable def betaOfParams (q u v : ℝ) : ℝ := (1 - q) / ((1 + u) * (1 + v))

/-- Definitional expansion of `betaOfParams`. -/
theorem betaOfParams_def :
    betaOfParams = fun q u v : ℝ ↦ (1 - q) / ((1 + u) * (1 + v)) := by
  ext q u v; rw [betaOfParams]

/-- Pointwise evaluation of `betaOfParams`. -/
@[simp, grind =]
theorem betaOfParams_apply (q u v : ℝ) :
    betaOfParams q u v = (1 - q) / ((1 + u) * (1 + v)) := by rw [betaOfParams]

/-- Standard ASEP boundary parameter `\gamma = -u v \alpha(q, u, v)` (`\eqref{Greek2ASEP}`). -/
noncomputable def gammaOfParams (q u v : ℝ) : ℝ := -(u * v * alphaOfParams q u v)

/-- Definitional expansion of `gammaOfParams`. -/
theorem gammaOfParams_def :
    gammaOfParams = fun q u v : ℝ ↦ -(u * v * alphaOfParams q u v) := by
  ext q u v; rw [gammaOfParams]

/-- Pointwise evaluation of `gammaOfParams`. -/
@[simp, grind =]
theorem gammaOfParams_apply (q u v : ℝ) :
    gammaOfParams q u v = -(u * v * ((1 - q) / ((1 + u) * (1 + v)))) := by
  rw [gammaOfParams, alphaOfParams]

/-- Standard ASEP boundary parameter `\delta = -u v \beta(q, u, v)` (`\eqref{Greek2ASEP}`). -/
noncomputable def deltaOfParams (q u v : ℝ) : ℝ := -(u * v * betaOfParams q u v)

/-- Definitional expansion of `deltaOfParams`. -/
theorem deltaOfParams_def :
    deltaOfParams = fun q u v : ℝ ↦ -(u * v * betaOfParams q u v) := by
  ext q u v; rw [deltaOfParams]

/-- Pointwise evaluation of `deltaOfParams`. -/
@[simp, grind =]
theorem deltaOfParams_apply (q u v : ℝ) :
    deltaOfParams q u v = -(u * v * ((1 - q) / ((1 + u) * (1 + v)))) := by
  rw [deltaOfParams, betaOfParams]

/-- Under `0 ≤ q`, `0 < u ≤ 1`, and `v = q * (1 - u)`, `kappaPlus q u v = (1 - u) / u`. -/
theorem kappaPlus_liggett {q u : ℝ} (hq : 0 ≤ q) (hu0 : 0 < u) (hu1 : u ≤ 1) :
    kappaPlus q u (q * (1 - u)) = (1 - u) / u := by
  rw [kappaPlus_def]
  have h1 : 1 - q - u + q * (1 - u) = 1 - (1 + q) * u := by ring
  have hdisc : (1 - q - u + q * (1 - u)) ^ 2 + 4 * u * (q * (1 - u)) =
      (1 - (1 - q) * u) ^ 2 := by ring
  have hnonneg : 0 ≤ 1 - (1 - q) * u := by nlinarith
  rw [hdisc, Real.sqrt_sq hnonneg, h1]
  field_simp [hu0.ne']
  ring

/-- Under `0 ≤ q`, `0 < u ≤ 1`, and `v = q * (1 - u)`, `kappaMinus q u v = -q`. -/
theorem kappaMinus_liggett {q u : ℝ} (hq : 0 ≤ q) (hu0 : 0 < u) (hu1 : u ≤ 1) :
    kappaMinus q u (q * (1 - u)) = -q := by
  rw [kappaMinus_def]
  have h1 : 1 - q - u + q * (1 - u) = 1 - (1 + q) * u := by ring
  have hdisc : (1 - q - u + q * (1 - u)) ^ 2 + 4 * u * (q * (1 - u)) =
      (1 - (1 - q) * u) ^ 2 := by ring
  have hnonneg : 0 ≤ 1 - (1 - q) * u := by nlinarith
  rw [hdisc, Real.sqrt_sq hnonneg, h1]
  field_simp [hu0.ne']
  ring

/-- Complete Liggett re-parameterization equivalence under `IsLiggettCondition q α β γ δ`
(`0 ≤ q < 1`, `0 < α, β ≤ 1`). -/
theorem liggett_reparam_identities {q α β γ δ : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hα0 : 0 < α)
    (hα1 : α ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hLig : IsLiggettCondition q α β γ δ) :
    let a := (1 - α) / α
    let b := (1 - β) / β
    0 ≤ a ∧ 0 ≤ b ∧
    α = (1 + a)⁻¹ ∧ β = (1 + b)⁻¹ ∧
    γ = q * (1 - (1 + a)⁻¹) ∧ δ = q * (1 - (1 + b)⁻¹) ∧
    kappaPlus q α γ = a ∧ kappaMinus q α γ = -q ∧
    kappaPlus q β δ = b ∧ kappaMinus q β δ = -q ∧
    alphaOfParams q a (-q) = α ∧ betaOfParams q b (-q) = β ∧
    gammaOfParams q a (-q) = γ ∧ deltaOfParams q b (-q) = δ := by
  intro a b
  rw [isLiggettCondition_iff] at hLig
  have ha0 : 0 ≤ a := div_nonneg (sub_nonneg.mpr hα1) hα0.le
  have hb0 : 0 ≤ b := div_nonneg (sub_nonneg.mpr hβ1) hβ0.le
  have hα_eq : α = (1 + a)⁻¹ := by
    have ha1 : 1 + a = α⁻¹ := by dsimp only [a]; field_simp [hα0.ne']; ring
    rw [ha1, inv_inv]
  have hβ_eq : β = (1 + b)⁻¹ := by
    have hb1 : 1 + b = β⁻¹ := by dsimp only [b]; field_simp [hβ0.ne']; ring
    rw [hb1, inv_inv]
  have hγ_eq : γ = q * (1 - (1 + a)⁻¹) := by rw [hLig.1, ← hα_eq]
  have hδ_eq : δ = q * (1 - (1 + b)⁻¹) := by rw [hLig.2, ← hβ_eq]
  have h1q : 1 - q ≠ 0 := by linarith
  have h1a : 1 + a ≠ 0 := by linarith
  have h1b : 1 + b ≠ 0 := by linarith
  have halpha_p : alphaOfParams q a (-q) = α := by
    rw [alphaOfParams_apply, hα_eq, ← sub_eq_add_neg]
    field_simp [h1q, h1a]
  have hbeta_p : betaOfParams q b (-q) = β := by
    rw [betaOfParams_apply, hβ_eq, ← sub_eq_add_neg]
    field_simp [h1q, h1b]
  have hgamma_p : gammaOfParams q a (-q) = γ := by
    simp only [gammaOfParams_def]; rw [halpha_p, hLig.1]
    dsimp only [a]; field_simp [hα0.ne']
  have hdelta_p : deltaOfParams q b (-q) = δ := by
    simp only [deltaOfParams_def]; rw [hbeta_p, hLig.2]
    dsimp only [b]; field_simp [hβ0.ne']
  refine ⟨ha0, hb0, hα_eq, hβ_eq, hγ_eq, hδ_eq, ?_, ?_, ?_, ?_, halpha_p, hbeta_p,
    hgamma_p, hdelta_p⟩
  · rw [hLig.1]; exact kappaPlus_liggett hq0 hα0 hα1
  · rw [hLig.1]; exact kappaMinus_liggett hq0 hα0 hα1
  · rw [hLig.2]; exact kappaPlus_liggett hq0 hβ0 hβ1
  · rw [hLig.2]; exact kappaMinus_liggett hq0 hβ0 hβ1

end LiggettReparameterization

/-! ### 4. Basic weight equations and telescoping theorem -/

section BasicWeightEquations

/-- Brak--Essler--de Gier (2006) / Bryc--Świeca (2018) basic weight equations (`\eqref{pini}`--
`\eqref{pbulk}`) under Liggett's parameterization `(q, a, b)`. -/
def IsBasicWeightSolution (q a b : ℝ) (Φ : ∀ L : ℕ, Config L → ℝ) : Prop :=
  (∀ τ : Config 0, Φ 0 τ = 1) ∧
  (∀ (L : ℕ) (τ : Config L),
    Φ (L + 1) (Fin.cons false τ) - q * a * Φ (L + 1) (Fin.cons true τ) = (1 + a) * Φ L τ) ∧
  (∀ (L : ℕ) (τ : Config L),
    Φ (L + 1) (Fin.snoc τ true) - q * b * Φ (L + 1) (Fin.snoc τ false) = (1 + b) * Φ L τ) ∧
  (∀ (L₁ L₂ : ℕ) (τ₁ : Config L₁) (τ₂ : Config L₂),
    Φ (L₁ + (L₂ + 2)) (Fin.append τ₁ (Fin.cons true (Fin.cons false τ₂))) -
      q * Φ (L₁ + (L₂ + 2)) (Fin.append τ₁ (Fin.cons false (Fin.cons true τ₂))) =
      Φ (L₁ + (L₂ + 1)) (Fin.append τ₁ (Fin.cons false τ₂)) +
        Φ (L₁ + (L₂ + 1)) (Fin.append τ₁ (Fin.cons true τ₂)))

/-- Definitional expansion of `IsBasicWeightSolution`. -/
theorem isBasicWeightSolution_def (q a b : ℝ) (Φ : ∀ L : ℕ, Config L → ℝ) :
    IsBasicWeightSolution q a b Φ =
      ((∀ τ : Config 0, Φ 0 τ = 1) ∧
       (∀ (L : ℕ) (τ : Config L),
         Φ (L + 1) (Fin.cons false τ) - q * a * Φ (L + 1) (Fin.cons true τ) =
           (1 + a) * Φ L τ) ∧
       (∀ (L : ℕ) (τ : Config L),
         Φ (L + 1) (Fin.snoc τ true) - q * b * Φ (L + 1) (Fin.snoc τ false) =
           (1 + b) * Φ L τ) ∧
       (∀ (L₁ L₂ : ℕ) (τ₁ : Config L₁) (τ₂ : Config L₂),
         Φ (L₁ + (L₂ + 2)) (Fin.append τ₁ (Fin.cons true (Fin.cons false τ₂))) -
           q * Φ (L₁ + (L₂ + 2)) (Fin.append τ₁ (Fin.cons false (Fin.cons true τ₂))) =
           Φ (L₁ + (L₂ + 1)) (Fin.append τ₁ (Fin.cons false τ₂)) +
             Φ (L₁ + (L₂ + 1)) (Fin.append τ₁ (Fin.cons true τ₂)))) := by
  rw [IsBasicWeightSolution]

/-- Characterization of `IsBasicWeightSolution`. -/
@[simp, grind =]
theorem isBasicWeightSolution_iff {q a b : ℝ} {Φ : ∀ L : ℕ, Config L → ℝ} :
    IsBasicWeightSolution q a b Φ ↔
      (∀ τ : Config 0, Φ 0 τ = 1) ∧
      (∀ (L : ℕ) (τ : Config L),
        Φ (L + 1) (Fin.cons false τ) - q * a * Φ (L + 1) (Fin.cons true τ) = (1 + a) * Φ L τ) ∧
      (∀ (L : ℕ) (τ : Config L),
        Φ (L + 1) (Fin.snoc τ true) - q * b * Φ (L + 1) (Fin.snoc τ false) = (1 + b) * Φ L τ) ∧
      (∀ (L₁ L₂ : ℕ) (τ₁ : Config L₁) (τ₂ : Config L₂),
        Φ (L₁ + (L₂ + 2)) (Fin.append τ₁ (Fin.cons true (Fin.cons false τ₂))) -
          q * Φ (L₁ + (L₂ + 2)) (Fin.append τ₁ (Fin.cons false (Fin.cons true τ₂))) =
          Φ (L₁ + (L₂ + 1)) (Fin.append τ₁ (Fin.cons false τ₂)) +
            Φ (L₁ + (L₂ + 1)) (Fin.append τ₁ (Fin.cons true τ₂))) := by
  rw [IsBasicWeightSolution]

private lemma vecMul_jumpRateMatrix_apply {S : Type*} [Fintype S]
    (q : S → S → ℝ) (Φ : S → ℝ) (τ : S) :
    (Φ ᵥ* ProbabilityTheory.jumpRateMatrix q) τ =
      ∑ σ : S, (Φ σ * q σ τ - Φ τ * q τ σ) := by
  classical
  rw [Matrix.vecMul, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ τ),
    ProbabilityTheory.jumpRateMatrix_diag]
  have hrest :
      ∑ σ ∈ Finset.univ.erase τ, Φ σ * ProbabilityTheory.jumpRateMatrix q σ τ =
      ∑ σ ∈ Finset.univ.erase τ, Φ σ * q σ τ :=
    Finset.sum_congr rfl fun σ hσ ↦ by
      rw [ProbabilityTheory.jumpRateMatrix_of_ne q (Finset.ne_of_mem_erase hσ)]
  have hsub :
      ∑ σ : S, (Φ σ * q σ τ - Φ τ * q τ σ) =
        ∑ σ ∈ Finset.univ.erase τ, (Φ σ * q σ τ - Φ τ * q τ σ) := by
    rw [← Finset.add_sum_erase _ (fun σ ↦ Φ σ * q σ τ - Φ τ * q τ σ) (Finset.mem_univ τ)]
    simp
  rw [hrest, hsub, Finset.sum_sub_distrib, mul_neg, Finset.mul_sum]
  ring

private lemma sum_involution_flux {S : Type*} [Fintype S] [DecidableEq S]
    (f : S → S) (hf : ∀ σ, f (f σ) = σ) (w Φ : S → ℝ) (τ : S) :
    ∑ σ : S,
      (Φ σ * (if τ = f σ then w σ else 0) - Φ τ * (if σ = f τ then w τ else 0)) =
      Φ (f τ) * w (f τ) - Φ τ * w τ := by
  have heq (σ : S) : (τ = f σ ↔ σ = f τ) :=
    ⟨fun h ↦ by rw [h, hf], fun h ↦ by rw [h, hf]⟩
  simp_rw [heq, Finset.sum_sub_distrib, mul_ite, mul_zero]
  simp

private lemma dep_congr {Φ : ∀ L : ℕ, Config L → ℝ} {M N : ℕ} (h : M = N) (σ : Config N) :
    Φ N σ = Φ M (σ ∘ Fin.cast h) := by
  subst h; rfl

private lemma fin_cons_zero_removeNth {n : ℕ} (τ : Config (n + 1)) :
    Fin.cons (τ 0) (Fin.removeNth 0 τ) = τ := by
  ext j; induction j using Fin.cases with
  | zero => simp
  | succ k => rw [Fin.cons_succ, Fin.removeNth_apply, Fin.succAbove_zero]

private lemma flipSite_zero_cons {n : ℕ} (τ : Config (n + 1)) :
    flipSite 0 τ = Fin.cons (!τ 0) (Fin.removeNth 0 τ) := by
  ext j; induction j using Fin.cases with
  | zero => simp [flipSite]
  | succ k =>
    rw [Fin.cons_succ, Fin.removeNth_apply, Fin.succAbove_zero]
    simp [flipSite, Fin.succ_ne_zero k]

private lemma fin_snoc_last_removeNth {n : ℕ} (τ : Config (n + 1)) :
    Fin.snoc (Fin.removeNth (Fin.last n) τ) (τ (Fin.last n)) = τ := by
  ext j; induction j using Fin.lastCases with
  | last => simp
  | cast k =>
    rw [Fin.snoc_castSucc, Fin.removeNth_apply,
      Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_last k)]

private lemma flipSite_last_snoc {n : ℕ} (τ : Config (n + 1)) :
    flipSite (Fin.last n) τ = Fin.snoc (Fin.removeNth (Fin.last n) τ) (!τ (Fin.last n)) := by
  ext j; induction j using Fin.lastCases with
  | last => simp [flipSite]
  | cast k =>
    rw [Fin.snoc_castSucc, Fin.removeNth_apply,
      Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_last k)]
    simp [flipSite, (Fin.castSucc_lt_last k).ne]

private lemma removeNth_castSucc_eq_succ {n : ℕ} (i : Fin n) {τ : Config (n + 1)}
    (heq : τ i.castSucc = τ i.succ) :
    Fin.removeNth i.castSucc τ = Fin.removeNth i.succ τ := by
  ext j
  rcases lt_trichotomy j.1 i.1 with hlt | heqi | hgt
  · have h1 : j.castSucc < i.castSucc := Fin.lt_def.mpr hlt
    have h2 : j.castSucc < i.succ := h1.trans Fin.castSucc_lt_succ
    simp [Fin.removeNth_apply, Fin.succAbove_of_castSucc_lt, h1, h2]
  · have hj : j = i := Fin.ext heqi; subst hj
    rw [Fin.removeNth_apply, Fin.removeNth_apply,
      Fin.succAbove_of_le_castSucc _ _ le_rfl,
      Fin.succAbove_of_castSucc_lt _ _ Fin.castSucc_lt_succ]
    exact heq.symm
  · have h1 : i.castSucc ≤ j.castSucc := Fin.le_def.mpr (Nat.le_of_lt hgt)
    have h2 : i.succ ≤ j.castSucc := Fin.le_def.mpr (by simp; omega)
    simp [Fin.removeNth_apply, Fin.succAbove_of_le_castSucc, h1, h2]

private lemma append_apply_lt {m n : ℕ} (u : Config m) (v : Config n) (k : Fin (m + n))
    (h : k.1 < m) : Fin.append u v k = u ⟨k.1, h⟩ := by
  conv_lhs => rw [show k = Fin.castAdd n ⟨k.1, h⟩ from Fin.ext rfl]
  rw [Fin.append_left]

private lemma append_apply_ge {m n : ℕ} (u : Config m) (v : Config n) (k : Fin (m + n))
    (h : m ≤ k.1) : Fin.append u v k = v ⟨k.1 - m, by have := k.isLt; omega⟩ := by
  conv_lhs =>
    rw [show k = Fin.natAdd m ⟨k.1 - m, by have := k.isLt; omega⟩ from Fin.ext (by simp; omega)]
  rw [Fin.append_right]

private lemma cons_apply_zero {n : ℕ} (x : Bool) (u : Config n) (k : Fin (n + 1))
    (h : k.1 = 0) : (Fin.cons x u : Config (n + 1)) k = x := by
  have hk : k = 0 := Fin.ext h; rw [hk, Fin.cons_zero]

private lemma cons_apply_pos {n : ℕ} (x : Bool) (u : Config n) (k : Fin (n + 1))
    (h : 0 < k.1) :
    (Fin.cons x u : Config (n + 1)) k = u ⟨k.1 - 1, by have := k.isLt; omega⟩ := by
  conv_lhs =>
    rw [show k = Fin.succ ⟨k.1 - 1, by have := k.isLt; omega⟩ from Fin.ext (by simp; omega)]
  rw [Fin.cons_succ]

private lemma append_cons_cons_eq_comp_cast {m : ℕ} (i : Fin (m + 1)) (τ : Config (m + 2))
    (h2 : i.1 + ((m - i.1) + 2) = m + 2) :
    let τ₁ : Config i.1 := fun j ↦ τ ⟨j.1, by have := i.isLt; have := j.isLt; omega⟩
    let τ₂ : Config (m - i.1) := fun j ↦ τ ⟨i.1 + 2 + j.1, by have := j.isLt; omega⟩
    Fin.append τ₁ (Fin.cons (τ i.castSucc) (Fin.cons (τ i.succ) τ₂)) = τ ∘ Fin.cast h2 := by
  intro τ₁ τ₂; ext k
  by_cases hlt : k.1 < i.1
  · rw [append_apply_lt _ _ _ hlt]; rfl
  · rw [append_apply_ge _ _ _ (Nat.le_of_not_lt hlt)]
    by_cases heq1 : k.1 = i.1
    · rw [cons_apply_zero _ _ _ (by simp [heq1])]; exact congrArg τ (Fin.ext (by simp [heq1]))
    · rw [cons_apply_pos _ _ _ (by simp; omega)]
      by_cases heq2 : k.1 = i.1 + 1
      · rw [cons_apply_zero _ _ _ (by simp; omega)]; exact congrArg τ (Fin.ext (by simp [heq2]))
      · rw [cons_apply_pos _ _ _ (by simp; omega)]; exact congrArg τ (Fin.ext (by simp; omega))

private lemma append_cons_cons_swap_eq_comp_cast {m : ℕ} (i : Fin (m + 1)) (τ : Config (m + 2))
    (h2 : i.1 + ((m - i.1) + 2) = m + 2) :
    let τ₁ : Config i.1 := fun j ↦ τ ⟨j.1, by have := i.isLt; have := j.isLt; omega⟩
    let τ₂ : Config (m - i.1) := fun j ↦ τ ⟨i.1 + 2 + j.1, by have := j.isLt; omega⟩
    Fin.append τ₁ (Fin.cons (τ i.succ) (Fin.cons (τ i.castSucc) τ₂)) =
      (ProbabilityTheory.swapCoord i.castSucc i.succ τ) ∘ Fin.cast h2 := by
  intro τ₁ τ₂
  let σ := ProbabilityTheory.swapCoord i.castSucc i.succ τ
  have hσ₁ : (fun j : Fin i.1 ↦ σ ⟨j.1, by have := i.isLt; have := j.isLt; omega⟩) = τ₁ := by
    ext j
    exact ProbabilityTheory.swapCoord_of_ne τ (Fin.ne_of_lt (Fin.lt_def.mpr j.isLt))
      (Fin.ne_of_lt (Fin.lt_def.mpr (Nat.lt_succ_of_lt j.isLt)))
  have hσ₂ : (fun j : Fin (m - i.1) ↦ σ ⟨i.1 + 2 + j.1, by have := j.isLt; omega⟩) = τ₂ := by
    ext j
    exact ProbabilityTheory.swapCoord_of_ne τ
      (Fin.ne_of_lt (Fin.lt_def.mpr (by dsimp; omega))).symm
      (Fin.ne_of_lt (Fin.lt_def.mpr (by dsimp; omega))).symm
  rw [← ProbabilityTheory.swapCoord_left i.castSucc i.succ τ,
    ← ProbabilityTheory.swapCoord_right i.castSucc i.succ τ, ← hσ₁, ← hσ₂]
  exact append_cons_cons_eq_comp_cast i σ h2

private lemma append_cons_removeNth_succ_eq_comp_cast {m : ℕ} (i : Fin (m + 1))
    (τ : Config (m + 2)) (h1 : i.1 + ((m - i.1) + 1) = m + 1) :
    let τ₁ : Config i.1 := fun j ↦ τ ⟨j.1, by have := i.isLt; have := j.isLt; omega⟩
    let τ₂ : Config (m - i.1) := fun j ↦ τ ⟨i.1 + 2 + j.1, by have := j.isLt; omega⟩
    Fin.append τ₁ (Fin.cons (τ i.castSucc) τ₂) = (Fin.removeNth i.succ τ) ∘ Fin.cast h1 := by
  intro τ₁ τ₂; ext k
  simp only [Function.comp_apply, Fin.removeNth_apply]
  by_cases hlt : k.1 < i.1
  · rw [append_apply_lt _ _ _ hlt,
      Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by simp; omega))]
    rfl
  · rw [append_apply_ge _ _ _ (Nat.le_of_not_lt hlt)]
    by_cases heq1 : k.1 = i.1
    · rw [cons_apply_zero _ _ _ (by simp [heq1]),
        Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by simp [heq1]))]
      exact congrArg τ (Fin.ext (by simp [heq1]))
    · rw [cons_apply_pos _ _ _ (by simp; omega),
        Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp; omega))]
      exact congrArg τ (Fin.ext (by simp; omega))

private lemma append_cons_removeNth_castSucc_eq_comp_cast {m : ℕ} (i : Fin (m + 1))
    (τ : Config (m + 2)) (h1 : i.1 + ((m - i.1) + 1) = m + 1) :
    let τ₁ : Config i.1 := fun j ↦ τ ⟨j.1, by have := i.isLt; have := j.isLt; omega⟩
    let τ₂ : Config (m - i.1) := fun j ↦ τ ⟨i.1 + 2 + j.1, by have := j.isLt; omega⟩
    Fin.append τ₁ (Fin.cons (τ i.succ) τ₂) = (Fin.removeNth i.castSucc τ) ∘ Fin.cast h1 := by
  intro τ₁ τ₂; ext k
  simp only [Function.comp_apply, Fin.removeNth_apply]
  by_cases hlt : k.1 < i.1
  · rw [append_apply_lt _ _ _ hlt,
      Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by simp; omega))]
    rfl
  · rw [append_apply_ge _ _ _ (Nat.le_of_not_lt hlt)]
    by_cases heq1 : k.1 = i.1
    · rw [cons_apply_zero _ _ _ (by simp [heq1]),
        Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp [heq1]))]
      exact congrArg τ (Fin.ext (by simp [heq1]))
    · rw [cons_apply_pos _ _ _ (by simp; omega),
        Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp; omega))]
      exact congrArg τ (Fin.ext (by simp; omega))

private lemma vecMul_openASEP_succ {n : ℕ} {q a b : ℝ} (ha : 1 + a ≠ 0) (hb : 1 + b ≠ 0)
    {Φ : ∀ L : ℕ, Config L → ℝ} (hΦ : IsBasicWeightSolution q a b Φ) (τ : Config (n + 1)) :
    (Φ (n + 1) ᵥ*
      openASEPGenerator (n + 1) q (1 + a)⁻¹ (1 + b)⁻¹ (q * (1 - (1 + a)⁻¹))
        (q * (1 - (1 + b)⁻¹))) τ = 0 := by
  let α := (1 + a)⁻¹
  let β := (1 + b)⁻¹
  let γ := q * (1 - (1 + a)⁻¹)
  let δ := q * (1 - (1 + b)⁻¹)
  have hγ_eq : γ = q * a * (1 + a)⁻¹ := by dsimp [γ]; field_simp [ha]; ring
  have hδ_eq : δ = q * b * (1 + b)⁻¹ := by dsimp [δ]; field_simp [hb]; ring
  rw [openASEPGenerator_def, vecMul_jumpRateMatrix_apply]
  have hrate : ∀ σ η : Config (n + 1),
      openASEPRate (n + 1) q α β γ δ σ η =
        (if η = flipSite 0 σ then if σ 0 then γ else α else 0) +
        (if η = flipSite (Fin.last n) σ then if σ (Fin.last n) then β else δ else 0) +
        ∑ i : Fin n,
          if η = ProbabilityTheory.swapCoord i.castSucc i.succ σ then
            if σ i.castSucc = true ∧ σ i.succ = false then 1
            else if σ i.castSucc = false ∧ σ i.succ = true then q else 0
          else 0 := fun σ η ↦ by
    rw [openASEPRate_apply, dite_eq_left (Nat.succ_pos n)]; rfl
  let leftTerm : Config (n + 1) → ℝ := fun σ ↦
    Φ (n + 1) σ * (if τ = flipSite 0 σ then if σ 0 then γ else α else 0) -
    Φ (n + 1) τ * (if σ = flipSite 0 τ then if τ 0 then γ else α else 0)
  let rightTerm : Config (n + 1) → ℝ := fun σ ↦
    Φ (n + 1) σ * (if τ = flipSite (Fin.last n) σ then if σ (Fin.last n) then β else δ else 0) -
    Φ (n + 1) τ * (if σ = flipSite (Fin.last n) τ then if τ (Fin.last n) then β else δ else 0)
  let bulkTerm : Fin n → Config (n + 1) → ℝ := fun i σ ↦
    Φ (n + 1) σ * (if τ = ProbabilityTheory.swapCoord i.castSucc i.succ σ then
      if σ i.castSucc = true ∧ σ i.succ = false then 1
      else if σ i.castSucc = false ∧ σ i.succ = true then q else 0 else 0) -
    Φ (n + 1) τ * (if σ = ProbabilityTheory.swapCoord i.castSucc i.succ τ then
      if τ i.castSucc = true ∧ τ i.succ = false then 1
      else if τ i.castSucc = false ∧ τ i.succ = true then q else 0 else 0)
  have hsum_split :
      ∑ σ : Config (n + 1), (Φ (n + 1) σ * openASEPRate (n + 1) q α β γ δ σ τ -
        Φ (n + 1) τ * openASEPRate (n + 1) q α β γ δ τ σ) =
      (∑ σ : Config (n + 1), leftTerm σ) + (∑ σ : Config (n + 1), rightTerm σ) +
      ∑ i : Fin n, ∑ σ : Config (n + 1), bulkTerm i σ := by
    have hpt (σ : Config (n + 1)) :
        Φ (n + 1) σ * openASEPRate (n + 1) q α β γ δ σ τ -
          Φ (n + 1) τ * openASEPRate (n + 1) q α β γ δ τ σ =
        leftTerm σ + rightTerm σ + ∑ i : Fin n, bulkTerm i σ := by
      rw [hrate σ τ, hrate τ σ]
      simp only [leftTerm, rightTerm, bulkTerm, mul_add, Finset.mul_sum, Finset.sum_sub_distrib]
      ring
    simp_rw [hpt, Finset.sum_add_distrib]; congr 1; exact Finset.sum_comm
  rw [hsum_split]
  let flux : Fin (n + 1) → ℝ := fun k ↦
    (2 * ProbabilityTheory.occInd (τ k) - 1) * Φ n (Fin.removeNth k τ)
  have hleft_eq : ∑ σ : Config (n + 1), leftTerm σ = flux 0 := by
    rw [sum_involution_flux (flipSite 0) (flipSite_flipSite 0), flipSite_self]
    have hpa := (isBasicWeightSolution_iff.mp hΦ).2.1 n (Fin.removeNth 0 τ)
    have hτ_cons : τ = Fin.cons (τ 0) (Fin.removeNth 0 τ) := (fin_cons_zero_removeNth τ).symm
    cases h0 : τ 0
    · rw [show Φ (n + 1) (flipSite 0 τ) = Φ (n + 1) (Fin.cons true (Fin.removeNth 0 τ)) from
          by rw [flipSite_zero_cons, h0]; rfl,
        show Φ (n + 1) τ = Φ (n + 1) (Fin.cons false (Fin.removeNth 0 τ)) from
          by conv_lhs => rw [hτ_cons, h0]]
      simp only [h0, Bool.not_false, ↓reduceIte, Bool.false_eq_true, flux,
        ProbabilityTheory.occInd_false, hγ_eq]
      rw [show Φ (n + 1) (Fin.cons true (Fin.removeNth 0 τ)) * (q * a * (1 + a)⁻¹) -
          Φ (n + 1) (Fin.cons false (Fin.removeNth 0 τ)) * α =
          -(1 + a)⁻¹ * (Φ (n + 1) (Fin.cons false (Fin.removeNth 0 τ)) -
            q * a * Φ (n + 1) (Fin.cons true (Fin.removeNth 0 τ))) from by dsimp [α]; ring, hpa]
      field_simp [ha]; ring
    · rw [show Φ (n + 1) (flipSite 0 τ) = Φ (n + 1) (Fin.cons false (Fin.removeNth 0 τ)) from
          by rw [flipSite_zero_cons, h0]; rfl,
        show Φ (n + 1) τ = Φ (n + 1) (Fin.cons true (Fin.removeNth 0 τ)) from
          by conv_lhs => rw [hτ_cons, h0]]
      simp only [h0, Bool.not_true, ↓reduceIte, Bool.false_eq_true, flux,
        ProbabilityTheory.occInd_true, hγ_eq]
      rw [show Φ (n + 1) (Fin.cons false (Fin.removeNth 0 τ)) * α -
          Φ (n + 1) (Fin.cons true (Fin.removeNth 0 τ)) * (q * a * (1 + a)⁻¹) =
          (1 + a)⁻¹ * (Φ (n + 1) (Fin.cons false (Fin.removeNth 0 τ)) -
            q * a * Φ (n + 1) (Fin.cons true (Fin.removeNth 0 τ))) from by dsimp [α]; ring, hpa]
      field_simp [ha]; ring
  have hright_eq : ∑ σ : Config (n + 1), rightTerm σ = -flux (Fin.last n) := by
    rw [sum_involution_flux (flipSite (Fin.last n)) (flipSite_flipSite (Fin.last n)),
      flipSite_self]
    have hpb := (isBasicWeightSolution_iff.mp hΦ).2.2.1 n (Fin.removeNth (Fin.last n) τ)
    have hτ_snoc : τ = Fin.snoc (Fin.removeNth (Fin.last n) τ) (τ (Fin.last n)) :=
      (fin_snoc_last_removeNth τ).symm
    cases hlast : τ (Fin.last n)
    · rw [show Φ (n + 1) (flipSite (Fin.last n) τ) =
          Φ (n + 1) (Fin.snoc (Fin.removeNth (Fin.last n) τ) true) from
          by rw [flipSite_last_snoc, hlast]; rfl,
        show Φ (n + 1) τ = Φ (n + 1) (Fin.snoc (Fin.removeNth (Fin.last n) τ) false) from
          by conv_lhs => rw [hτ_snoc, hlast]]
      simp only [hlast, Bool.not_false, ↓reduceIte, Bool.false_eq_true, flux,
        ProbabilityTheory.occInd_false, hδ_eq]
      rw [show Φ (n + 1) (Fin.snoc (Fin.removeNth (Fin.last n) τ) true) * β -
          Φ (n + 1) (Fin.snoc (Fin.removeNth (Fin.last n) τ) false) * (q * b * (1 + b)⁻¹) =
          (1 + b)⁻¹ * (Φ (n + 1) (Fin.snoc (Fin.removeNth (Fin.last n) τ) true) -
            q * b * Φ (n + 1) (Fin.snoc (Fin.removeNth (Fin.last n) τ) false))
          from by dsimp [β]; ring, hpb]
      field_simp [hb]; ring
    · rw [show Φ (n + 1) (flipSite (Fin.last n) τ) =
          Φ (n + 1) (Fin.snoc (Fin.removeNth (Fin.last n) τ) false) from
          by rw [flipSite_last_snoc, hlast]; rfl,
        show Φ (n + 1) τ = Φ (n + 1) (Fin.snoc (Fin.removeNth (Fin.last n) τ) true) from
          by conv_lhs => rw [hτ_snoc, hlast]]
      simp only [hlast, Bool.not_true, ↓reduceIte, Bool.false_eq_true, flux,
        ProbabilityTheory.occInd_true, hδ_eq]
      rw [show Φ (n + 1) (Fin.snoc (Fin.removeNth (Fin.last n) τ) false) * (q * b * (1 + b)⁻¹) -
          Φ (n + 1) (Fin.snoc (Fin.removeNth (Fin.last n) τ) true) * β =
          -(1 + b)⁻¹ * (Φ (n + 1) (Fin.snoc (Fin.removeNth (Fin.last n) τ) true) -
            q * b * Φ (n + 1) (Fin.snoc (Fin.removeNth (Fin.last n) τ) false))
          from by dsimp [β]; ring, hpb]
      field_simp [hb]; ring
  have hbulk_eq (i : Fin n) :
      ∑ σ : Config (n + 1), bulkTerm i σ = flux i.succ - flux i.castSucc := by
    rw [sum_involution_flux (ProbabilityTheory.swapCoord i.castSucc i.succ)
      (ProbabilityTheory.swapCoord_swapCoord i.castSucc i.succ)]
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.pos i).ne'
    subst hm
    have h2 : i.1 + ((m - i.1) + 2) = m + 2 := by have := i.isLt; omega
    have h1 : i.1 + ((m - i.1) + 1) = m + 1 := by have := i.isLt; omega
    let τ₁ : Config i.1 := fun j ↦ τ ⟨j.1, by have := i.isLt; have := j.isLt; omega⟩
    let τ₂ : Config (m - i.1) := fun j ↦ τ ⟨i.1 + 2 + j.1, by have := j.isLt; omega⟩
    have hpbulk := (isBasicWeightSolution_iff.mp hΦ).2.2.2 i.1 (m - i.1) τ₁ τ₂
    have hτ_eq := append_cons_cons_eq_comp_cast i τ h2
    have hswap_eq := append_cons_cons_swap_eq_comp_cast i τ h2
    have hrem_succ := append_cons_removeNth_succ_eq_comp_cast i τ h1
    have hrem_cast := append_cons_removeNth_castSucc_eq_comp_cast i τ h1
    cases hLval : τ i.castSucc <;> cases hRval : τ i.succ
    · simp [ProbabilityTheory.swapCoord_left, ProbabilityTheory.swapCoord_right,
        hLval, hRval, flux, removeNth_castSucc_eq_succ i (hLval.trans hRval.symm)]
    · simp only [ProbabilityTheory.swapCoord_left, ProbabilityTheory.swapCoord_right,
        hLval, hRval, Bool.false_eq_true, false_and, true_and, ↓reduceIte, mul_one,
        flux, ProbabilityTheory.occInd_true, ProbabilityTheory.occInd_false]
      rw [dep_congr (Φ := Φ) h2 (ProbabilityTheory.swapCoord i.castSucc i.succ τ),
        dep_congr (Φ := Φ) h2 τ, dep_congr (Φ := Φ) h1 (Fin.removeNth i.succ τ),
        dep_congr (Φ := Φ) h1 (Fin.removeNth i.castSucc τ),
        ← hswap_eq, ← hτ_eq, ← hrem_succ, ← hrem_cast, hLval, hRval]
      linarith [hpbulk]
    · simp only [ProbabilityTheory.swapCoord_left, ProbabilityTheory.swapCoord_right,
        hLval, hRval, Bool.false_eq_true, and_true, false_and, ↓reduceIte, mul_one,
        flux, ProbabilityTheory.occInd_false, ProbabilityTheory.occInd_true]
      rw [dep_congr (Φ := Φ) h2 τ,
        dep_congr (Φ := Φ) h2 (ProbabilityTheory.swapCoord i.castSucc i.succ τ),
        dep_congr (Φ := Φ) h1 (Fin.removeNth i.castSucc τ),
        dep_congr (Φ := Φ) h1 (Fin.removeNth i.succ τ),
        ← hτ_eq, ← hswap_eq, ← hrem_cast, ← hrem_succ, hLval, hRval]
      linarith [hpbulk]
    · simp [ProbabilityTheory.swapCoord_left, ProbabilityTheory.swapCoord_right,
        hLval, hRval, flux, removeNth_castSucc_eq_succ i (hLval.trans hRval.symm)]
  rw [hleft_eq, hright_eq]
  simp_rw [hbulk_eq, Finset.sum_sub_distrib]
  have hs1 := Fin.sum_univ_succ flux
  have hs2 := Fin.sum_univ_castSucc flux
  linarith

/-- **Brak et al. (2006) Telescoping Theorem**: for any `1 + a ≠ 0` and `1 + b ≠ 0`, any solution
`Φ` of the basic weight equations (`IsBasicWeightSolution q a b Φ`) satisfies `Φ L ᵥ* Q = 0` for
every system length `L : ℕ`. -/
theorem vecMul_openASEPGenerator_eq_zero_of_isBasicWeight {q a b : ℝ} (ha : 1 + a ≠ 0)
    (hb : 1 + b ≠ 0) {Φ : ∀ L : ℕ, Config L → ℝ} (hΦ : IsBasicWeightSolution q a b Φ)
    (L : ℕ) :
    Φ L ᵥ* openASEPGenerator L q (1 + a)⁻¹ (1 + b)⁻¹ (q * (1 - (1 + a)⁻¹))
      (q * (1 - (1 + b)⁻¹)) = 0 := by
  ext τ; rw [Pi.zero_apply]
  cases L with
  | zero =>
    rw [openASEPGenerator_def]
    simp only [Matrix.vecMul, dotProduct]
    refine Finset.sum_eq_zero fun σ _ ↦ ?_
    have h0 : σ = τ := Subsingleton.elim σ τ; subst h0
    rw [ProbabilityTheory.jumpRateMatrix_diag]; simp
  | succ n => exact vecMul_openASEP_succ ha hb hΦ τ

end BasicWeightEquations

/-! ### 5. Univariate polynomial rationality and continuity in `(a, b)` -/

section LiggettPolynomialAndContinuity

/-- Liggett-parameterized open ASEP Markov generator on `Config L` with parameters `(q, a, b)`.
-/
noncomputable def liggettGen (L : ℕ) (q a b : ℝ) : Matrix (Config L) (Config L) ℝ :=
  openASEPGenerator L q (1 + a)⁻¹ (1 + b)⁻¹ (q * (1 - (1 + a)⁻¹)) (q * (1 - (1 + b)⁻¹))

/-- Definitional expansion of `liggettGen`. -/
theorem liggettGen_def (L : ℕ) (q a b : ℝ) :
    liggettGen L q a b =
      openASEPGenerator L q (1 + a)⁻¹ (1 + b)⁻¹ (q * (1 - (1 + a)⁻¹)) (q * (1 - (1 + b)⁻¹)) := by
  rw [liggettGen]

/-- Entrywise evaluation of `liggettGen`. -/
theorem liggettGen_apply (L : ℕ) (q a b : ℝ) (τ τ' : Config L) :
    liggettGen L q a b τ τ' =
      openASEPGenerator L q (1 + a)⁻¹ (1 + b)⁻¹
        (q * (1 - (1 + a)⁻¹)) (q * (1 - (1 + b)⁻¹)) τ τ' := by
  rw [liggettGen]

private lemma liggettGen_isIrreducibleGenerator (L : ℕ) {q a b : ℝ} (hq : 0 ≤ q) (ha : 0 ≤ a)
    (hb : 0 ≤ b) : (liggettGen L q a b).IsIrreducibleGenerator := by
  rw [liggettGen_def]
  exact openASEPGenerator_isIrreducibleGenerator L hq (inv_pos.mpr (by linarith))
    (inv_pos.mpr (by linarith))
    (mul_nonneg hq (sub_nonneg.mpr (inv_le_one_of_one_le₀ (by linarith))))
    (mul_nonneg hq (sub_nonneg.mpr (inv_le_one_of_one_le₀ (by linarith))))

private lemma continuousOn_ite_bool {P : Prop} [Decidable P] {b : Bool} {S : Set (ℝ × ℝ)}
    {f1 f0 : ℝ × ℝ → ℝ} (hf1 : ContinuousOn f1 S) (hf0 : ContinuousOn f0 S) :
    ContinuousOn (fun p ↦ if P then if b = true then f1 p else f0 p else 0) S := by
  by_cases hP : P
  · by_cases hb : b = true <;> simp only [hP, hb, ↓reduceIte]
    · exact hf1
    · exact hf0
  · simp only [hP, ↓reduceIte]; exact continuousOn_const

private lemma continuousOn_openASEPRate_liggett (L : ℕ) (q : ℝ) (τ τ' : Config L) :
    ContinuousOn
      (fun p : ℝ × ℝ ↦ openASEPRate L q (1 + p.1)⁻¹ (1 + p.2)⁻¹
        (q * (1 - (1 + p.1)⁻¹)) (q * (1 - (1 + p.2)⁻¹)) τ τ')
      {p : ℝ × ℝ | -1 < p.1 ∧ -1 < p.2} := by
  let S : Set (ℝ × ℝ) := {p | -1 < p.1 ∧ -1 < p.2}
  have hca : ContinuousOn (fun p : ℝ × ℝ ↦ (1 + p.1)⁻¹) S :=
    (continuousOn_const.add continuous_fst.continuousOn).inv₀ fun p hp ↦ by
      change 1 + p.1 ≠ 0; linarith [hp.1]
  have hcb : ContinuousOn (fun p : ℝ × ℝ ↦ (1 + p.2)⁻¹) S :=
    (continuousOn_const.add continuous_snd.continuousOn).inv₀ fun p hp ↦ by
      change 1 + p.2 ≠ 0; linarith [hp.2]
  have hcg : ContinuousOn (fun p : ℝ × ℝ ↦ q * (1 - (1 + p.1)⁻¹)) S :=
    continuousOn_const.mul (continuousOn_const.sub hca)
  have hcd : ContinuousOn (fun p : ℝ × ℝ ↦ q * (1 - (1 + p.2)⁻¹)) S :=
    continuousOn_const.mul (continuousOn_const.sub hcb)
  by_cases hL : 0 < L
  · simp_rw [openASEPRate_apply, dite_eq_left hL]
    exact ((continuousOn_ite_bool hcg hca).add (continuousOn_ite_bool hcb hcd)).add
      continuousOn_const
  · simp_rw [openASEPRate_apply, dite_eq_right hL]; exact continuousOn_const

private lemma continuousOn_liggettGen (L : ℕ) (q : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ liggettGen L q p.1 p.2) {p : ℝ × ℝ | -1 < p.1 ∧ -1 < p.2} := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_matrix fun τ τ' ↦ ?_
  change Continuous ({p : ℝ × ℝ | -1 < p.1 ∧ -1 < p.2}.domRestrict
    (fun p ↦ liggettGen L q p.1 p.2 τ τ'))
  rw [← continuousOn_iff_continuous_domRestrict]
  simp_rw [liggettGen_apply, openASEPGenerator_apply]
  by_cases h : τ = τ'
  · subst h
    simp_rw [ProbabilityTheory.jumpRateMatrix_diag]
    exact (continuousOn_finsetSum _ fun η _ ↦ continuousOn_openASEPRate_liggett L q τ η).neg
  · simp_rw [ProbabilityTheory.jumpRateMatrix_of_ne _ h]
    exact continuousOn_openASEPRate_liggett L q τ τ'

/-- Joint continuity of the Liggett-parameterized open ASEP stationary distribution `(a, b) ↦
openASEPStationary L q (1 + a)⁻¹ (1 + b)⁻¹ (q * (1 - (1 + a)⁻¹)) (q * (1 - (1 + b)⁻¹)) τ` on
`{p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2}` for `0 ≤ q`. -/
theorem continuousOn_openASEPStationary_liggett (L : ℕ) {q : ℝ} (hq : 0 ≤ q) (τ : Config L) :
    ContinuousOn
      (fun p : ℝ × ℝ ↦
        openASEPStationary L q (1 + p.1)⁻¹ (1 + p.2)⁻¹
          (q * (1 - (1 + p.1)⁻¹)) (q * (1 - (1 + p.2)⁻¹)) τ)
      {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2} := by
  have hsub : {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2} ⊆ {p : ℝ × ℝ | -1 < p.1 ∧ -1 < p.2} :=
    fun p hp ↦ ⟨by linarith [hp.1], by linarith [hp.2]⟩
  have hgen := (continuousOn_liggettGen L q).mono hsub
  have hnum :
      ContinuousOn (fun p : ℝ × ℝ ↦ (liggettGen L q p.1 p.2).complPrincipalMinor {τ})
        {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2} :=
    (Matrix.continuous_complPrincipalMinor (S := Config L) {τ}).comp_continuousOn hgen
  have hden :
      ContinuousOn (fun p : ℝ × ℝ ↦ (liggettGen L q p.1 p.2).cycleFluxDenominator)
        {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2} :=
    (Matrix.continuous_cycleFluxDenominator (S := Config L)).comp_continuousOn hgen
  have hne : ∀ p ∈ ({p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2}),
      (liggettGen L q p.1 p.2).cycleFluxDenominator ≠ 0 := fun p hp ↦
    Matrix.cycleFluxDenominator_ne_zero (liggettGen_isIrreducibleGenerator L hq hp.1 hp.2)
  have hdiv : ContinuousOn
      (fun p : ℝ × ℝ ↦
        (liggettGen L q p.1 p.2).complPrincipalMinor {τ} /
          (liggettGen L q p.1 p.2).cycleFluxDenominator)
      {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2} := hnum.div hden hne
  simpa only [openASEPStationary_apply, Matrix.stationaryWeight_def, liggettGen_def] using hdiv

private noncomputable def scaledASEPRatePoly (L : ℕ) (pL0 pL1 pR0 pR1 pB1 pBq : ℝ[X])
    (τ τ' : Config L) : ℝ[X] :=
  if hL : 0 < L then
    (if τ' = Function.update τ ⟨0, hL⟩ (!τ ⟨0, hL⟩) then
      if τ ⟨0, hL⟩ then pL0 else pL1 else 0) +
    (if τ' = Function.update τ ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩
        (!τ ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩) then
      if τ ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩ then pR1 else pR0 else 0) +
    ∑ i : Fin (L - 1),
      let iL : Fin L := ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le L 1)⟩
      let iR : Fin L := ⟨i.1 + 1, Nat.lt_sub_iff_add_lt.mp i.isLt⟩
      if τ' = ProbabilityTheory.swapCoord iL iR τ then
        if τ iL = true ∧ τ iR = false then pB1
        else if τ iL = false ∧ τ iR = true then pBq else 0
      else 0
  else 0

private noncomputable def scaledASEPGenPoly (L : ℕ) (pL0 pL1 pR0 pR1 pB1 pBq : ℝ[X]) :
    Matrix (Config L) (Config L) ℝ[X] :=
  Matrix.of fun τ τ' ↦
    if τ = τ' then -∑ η ∈ Finset.univ.erase τ, scaledASEPRatePoly L pL0 pL1 pR0 pR1 pB1 pBq τ η
    else scaledASEPRatePoly L pL0 pL1 pR0 pR1 pB1 pBq τ τ'

private lemma eval_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (x : ℝ) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  rw [← Polynomial.coe_evalRingHom, map_sum]

private lemma eval_ite_bool {P : Prop} [Decidable P] {b : Bool} {p1 p0 : ℝ[X]} {x c r1 r0 : ℝ}
    (h1 : p1.eval x = c * r1) (h0 : p0.eval x = c * r0) :
    (if P then if b = true then p1 else p0 else 0).eval x =
      c * if P then if b = true then r1 else r0 else 0 := by
  by_cases hP : P
  · cases b
    · simp only [hP, ↓reduceIte, Bool.false_eq_true, h0]
    · simp only [hP, ↓reduceIte, h1]
  · simp only [hP, ↓reduceIte, Polynomial.eval_zero, mul_zero]

private lemma eval_ite_bulk {P Q R : Prop} [Decidable P] [Decidable Q] [Decidable R]
    {p1 pq : ℝ[X]} {x c q : ℝ} (h1 : p1.eval x = c * 1) (hq : pq.eval x = c * q) :
    (if P then if Q then p1 else if R then pq else 0 else 0).eval x =
      c * if P then if Q then 1 else if R then q else 0 else 0 := by
  by_cases hP : P
  · by_cases hQ : Q
    · simp only [hP, hQ, ↓reduceIte, h1]
    · by_cases hR : R
      · simp only [hP, hQ, hR, ↓reduceIte, hq]
      · simp only [hP, hQ, hR, ↓reduceIte, Polynomial.eval_zero, mul_zero]
  · simp only [hP, ↓reduceIte, Polynomial.eval_zero, mul_zero]

private lemma eval_scaledASEPRatePoly {L : ℕ} {pL0 pL1 pR0 pR1 pB1 pBq : ℝ[X]}
    {x c q α β γ δ : ℝ} (hL0 : pL0.eval x = c * γ) (hL1 : pL1.eval x = c * α)
    (hR0 : pR0.eval x = c * δ) (hR1 : pR1.eval x = c * β) (hB1 : pB1.eval x = c * 1)
    (hBq : pBq.eval x = c * q) (τ τ' : Config L) :
    (scaledASEPRatePoly L pL0 pL1 pR0 pR1 pB1 pBq τ τ').eval x =
      c * openASEPRate L q α β γ δ τ τ' := by
  rw [scaledASEPRatePoly, openASEPRate_apply]
  by_cases hL : 0 < L
  · rw [dite_eq_left hL, dite_eq_left hL, Polynomial.eval_add, Polynomial.eval_add,
      eval_finset_sum, eval_ite_bool hL0 hL1, eval_ite_bool hR1 hR0,
      Finset.sum_congr rfl (fun i _ ↦ eval_ite_bulk hB1 hBq), ← Finset.mul_sum]
    ring
  · rw [dite_eq_right hL, dite_eq_right hL, Polynomial.eval_zero, mul_zero]

private lemma map_scaledASEPGenPoly {L : ℕ} {pL0 pL1 pR0 pR1 pB1 pBq : ℝ[X]}
    {x c q α β γ δ : ℝ} (hL0 : pL0.eval x = c * γ) (hL1 : pL1.eval x = c * α)
    (hR0 : pR0.eval x = c * δ) (hR1 : pR1.eval x = c * β) (hB1 : pB1.eval x = c * 1)
    (hBq : pBq.eval x = c * q) :
    (scaledASEPGenPoly L pL0 pL1 pR0 pR1 pB1 pBq).map (Polynomial.eval x) =
      c • openASEPGenerator L q α β γ δ := by
  ext τ τ'
  simp only [Matrix.map_apply, scaledASEPGenPoly, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    openASEPGenerator_apply]
  by_cases h : τ = τ'
  · subst h
    simp only [↓reduceIte, ProbabilityTheory.jumpRateMatrix_diag, Polynomial.eval_neg]
    rw [eval_finset_sum]
    simp_rw [eval_scaledASEPRatePoly hL0 hL1 hR0 hR1 hB1 hBq]
    rw [← Finset.mul_sum]; ring
  · simp only [h, ↓reduceIte, ProbabilityTheory.jumpRateMatrix_of_ne _ h]
    exact eval_scaledASEPRatePoly hL0 hL1 hR0 hR1 hB1 hBq τ τ'

private lemma eval_complPrincipalMinor_eq_map {S : Type*} [Fintype S] [DecidableEq S]
    (M : Matrix S S ℝ[X]) (H : Finset S) (x : ℝ) :
    (M.complPrincipalMinor H).eval x = (M.map (Polynomial.eval x)).complPrincipalMinor H := by
  rw [Matrix.complPrincipalMinor_def, Matrix.complPrincipalMinor_def]
  change (Polynomial.evalRingHom x) ((M.submatrix Subtype.val Subtype.val).det) = _
  rw [RingHom.map_det]; congr 1

private lemma eval_cycleFluxDenominator_eq_map {S : Type*} [Fintype S] [DecidableEq S]
    (M : Matrix S S ℝ[X]) (x : ℝ) :
    M.cycleFluxDenominator.eval x = (M.map (Polynomial.eval x)).cycleFluxDenominator := by
  rw [Matrix.cycleFluxDenominator_def, Matrix.cycleFluxDenominator_def, eval_finset_sum]
  simp_rw [eval_complPrincipalMinor_eq_map]

private lemma exists_openASEPStationary_poly_of_map (L : ℕ) {q : ℝ} {α β γ δ : ℝ → ℝ}
    (M : Matrix (Config L) (Config L) ℝ[X])
    (hc : ∀ x : ℝ, 0 ≤ x →
      M.map (Polynomial.eval x) = (1 + x) • openASEPGenerator L q (α x) (β x) (γ x) (δ x))
    (hIrr : ∀ x : ℝ, 0 ≤ x →
      (openASEPGenerator L q (α x) (β x) (γ x) (δ x)).IsIrreducibleGenerator) :
    ∃ (numPoly : Config L → ℝ[X]) (denPoly : ℝ[X]),
      (∀ x : ℝ, 0 ≤ x → denPoly.eval x ≠ 0) ∧
      (∀ (x : ℝ) (τ : Config L), 0 ≤ x →
        openASEPStationary L q (α x) (β x) (γ x) (δ x) τ * denPoly.eval x =
          (numPoly τ).eval x) := by
  refine ⟨fun τ ↦ M.complPrincipalMinor {τ}, M.cycleFluxDenominator, ?_, ?_⟩
  · intro x hx
    have h1x : 1 + x ≠ 0 := by linarith
    rw [eval_cycleFluxDenominator_eq_map, hc x hx, Matrix.cycleFluxDenominator_smul]
    exact mul_ne_zero (pow_ne_zero _ h1x) (Matrix.cycleFluxDenominator_ne_zero (hIrr x hx))
  · intro x τ hx
    have h1x : 1 + x ≠ 0 := by linarith
    have hden : ((1 + x) • openASEPGenerator L q (α x) (β x) (γ x) (δ x)).cycleFluxDenominator ≠
        0 := by
      rw [Matrix.cycleFluxDenominator_smul]
      exact mul_ne_zero (pow_ne_zero _ h1x) (Matrix.cycleFluxDenominator_ne_zero (hIrr x hx))
    rw [eval_complPrincipalMinor_eq_map, eval_cycleFluxDenominator_eq_map, hc x hx,
      openASEPStationary_apply,
      ← Matrix.stationaryWeight_smul h1x (openASEPGenerator L q (α x) (β x) (γ x) (δ x)) τ,
      Matrix.stationaryWeight_def, div_mul_cancel₀ _ hden]

/-- Univariate polynomial representation of `openASEPStationary` in `a` (`0 ≤ a`) for fixed
`(L, q, b)` with `0 ≤ q` and `0 ≤ b`. -/
theorem exists_openASEPStationary_poly_a (L : ℕ) {q b : ℝ} (hq : 0 ≤ q) (hb : 0 ≤ b) :
    ∃ (numPolyA : Config L → ℝ[X]) (denPolyA : ℝ[X]),
      (∀ a : ℝ, 0 ≤ a → denPolyA.eval a ≠ 0) ∧
      (∀ (a : ℝ) (τ : Config L), 0 ≤ a →
        openASEPStationary L q (1 + a)⁻¹ (1 + b)⁻¹
          (q * (1 - (1 + a)⁻¹)) (q * (1 - (1 + b)⁻¹)) τ * denPolyA.eval a =
          (numPolyA τ).eval a) := by
  let lin : ℝ[X] := 1 + Polynomial.X
  refine exists_openASEPStationary_poly_of_map L
    (scaledASEPGenPoly L (Polynomial.C q * Polynomial.X) 1
      (Polynomial.C (q * (1 - (1 + b)⁻¹)) * lin) (Polynomial.C (1 + b)⁻¹ * lin)
      lin (Polynomial.C q * lin)) ?_ fun a ha ↦ ?_
  · intro a ha
    have h1a : 1 + a ≠ 0 := by linarith
    have hlin : lin.eval a = 1 + a := by simp [lin]
    refine map_scaledASEPGenPoly ?_ ?_ (by simp [hlin]; ring) (by simp [hlin]; ring)
      (by simp [hlin]) (by simp [hlin]; ring)
    · simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      field_simp [h1a]; ring
    · simp only [Polynomial.eval_one]; exact (mul_inv_cancel₀ h1a).symm
  · simpa only [← liggettGen_def] using liggettGen_isIrreducibleGenerator L hq ha hb

/-- Univariate polynomial representation of `openASEPStationary` in `b` (`0 ≤ b`) for fixed
`(L, q, a)` with `0 ≤ q` and `0 ≤ a`. -/
theorem exists_openASEPStationary_poly_b (L : ℕ) {q a : ℝ} (hq : 0 ≤ q) (ha : 0 ≤ a) :
    ∃ (numPolyB : Config L → ℝ[X]) (denPolyB : ℝ[X]),
      (∀ b : ℝ, 0 ≤ b → denPolyB.eval b ≠ 0) ∧
      (∀ (b : ℝ) (τ : Config L), 0 ≤ b →
        openASEPStationary L q (1 + a)⁻¹ (1 + b)⁻¹
          (q * (1 - (1 + a)⁻¹)) (q * (1 - (1 + b)⁻¹)) τ * denPolyB.eval b =
          (numPolyB τ).eval b) := by
  let lin : ℝ[X] := 1 + Polynomial.X
  refine exists_openASEPStationary_poly_of_map L
    (scaledASEPGenPoly L
      (Polynomial.C (q * (1 - (1 + a)⁻¹)) * lin) (Polynomial.C (1 + a)⁻¹ * lin)
      (Polynomial.C q * Polynomial.X) 1 lin (Polynomial.C q * lin)) ?_ fun b hb ↦ ?_
  · intro b hb
    have h1b : 1 + b ≠ 0 := by linarith
    have hlin : lin.eval b = 1 + b := by simp [lin]
    refine map_scaledASEPGenPoly (by simp [hlin]; ring) (by simp [hlin]; ring) ?_ ?_
      (by simp [hlin]) (by simp [hlin]; ring)
    · simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      field_simp [h1b]; ring
    · simp only [Polynomial.eval_one]; exact (mul_inv_cancel₀ h1b).symm
  · simpa only [← liggettGen_def] using liggettGen_isIrreducibleGenerator L hq ha hb

end LiggettPolynomialAndContinuity

end Papers.arxiv_2408_06535
