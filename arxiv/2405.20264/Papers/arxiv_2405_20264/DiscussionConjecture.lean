module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clotilde Djuikem, Julien Arino,
   "Transmission of multiple pathogens across species", arXiv:2405.20264 (v2),
   https://arxiv.org/abs/2405.20264, DOI: https://doi.org/10.1007/s11538-025-01469-3.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_20264.GlobalStability

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# Section 5 Conjecture 5 and Single-Species Competitive Exclusion (`arXiv:2405.20264v2`)

Formalization of Section 5 Conjecture 5 (`conj:exist-mixed-EP`, `main.tex:1422-1425`) and its
refutation under standard Lean axioms for Clotilde Djuikem & Julien Arino,
"Transmission of multiple pathogens across species" (`arXiv:2405.20264v2`,
DOI `10.1007/s11538-025-01469-3`):
1. Single-species (`P = 1`) competitive exclusion (`singleSpecies_R0v_eq`,
   `singleSpecies_eq_susceptible_of_I_ne_zero`, `singleSpecies_competitive_exclusion`) and
   single-pathogen endemic equilibria (`exists_singlePathogen_equilibrium_of_one_lt_R0v`).
2. Conjecture 5 predicates (`IsMixedEquilibrium`, `IsUnstableMixedEquilibrium`,
   `ExistsMixedEquilibriumConjecture`) and single-species coexistence obstruction.
3. Counterexample `conjecture1CounterexampleParams` (`P = 1`, `V = 3`), standing-hypothesis
   non-vacuity, and `not_existsMixedEquilibriumConjecture`.
-/

noncomputable section

namespace Papers.arxiv_2405_20264

public section

/-! ### 1. Single-Species Competitive Exclusion (`P = 1`) -/

section SingleSpeciesExclusion

/-- For a single host species (`P = 1`), the pathogen reproduction number `R_0^v` equals the
single-species single-pathogen value `R_{0,0}^v`. -/
theorem singleSpecies_R0v_eq {ν : Type*} (p : ModelParams (Fin 1) ν) (v : ν) :
    R0v p v = R0pv p 0 v := by
  have hdec : ∀ q r : Fin 1, ∀ w : ν, q ≠ r → p.β q r w = 0 := fun q r _ hqr ↦
    absurd (Subsingleton.elim q r) hqr
  rw [R0v_eq_sup_R0pv_of_decoupled p hdec v]
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun q _ ↦ ?_
    rw [Fin.eq_zero q]
  · exact Finset.le_sup' (fun q : Fin 1 ↦ R0pv p q v) (Finset.mem_univ (0 : Fin 1))

/-- For a single host species (`P = 1`), any equilibrium `x` with `I_{0v} ≠ 0` pins the
susceptible equilibrium level to `R_0^v * S_0 = S_0^0` and forces `0 < S_0`. -/
theorem singleSpecies_eq_susceptible_of_I_ne_zero {ν : Type*} [Fintype ν]
    (p : ModelParams (Fin 1) ν) {x : CompIdx (Fin 1) ν → ℝ} (hx : slirVecField p x = 0)
    {v : ν} (hI : x (CompIdx.I 0 v) ≠ 0) :
    R0v p v * x (CompIdx.S 0) = S0 p 0 ∧ 0 < x (CompIdx.S 0) := by
  have hI_eq : p.ε 0 v * x (CompIdx.L 0 v) = (p.γ 0 v + p.d 0) * x (CompIdx.I 0 v) := by
    have hc := congrFun hx (CompIdx.I 0 v)
    rw [slirVecField_I, Pi.zero_apply] at hc
    linarith
  have hL_eq : p.β 0 0 v * x (CompIdx.I 0 v) * x (CompIdx.S 0) =
      (p.ε 0 v + p.d 0) * x (CompIdx.L 0 v) := by
    have hc := congrFun hx (CompIdx.L 0 v)
    rw [slirVecField_L, Pi.zero_apply, Fin.sum_univ_one] at hc
    linarith
  have hmul_I : (p.β 0 0 v * p.ε 0 v * x (CompIdx.S 0)) * x (CompIdx.I 0 v) =
      ((p.ε 0 v + p.d 0) * (p.γ 0 v + p.d 0)) * x (CompIdx.I 0 v) := by
    calc (p.β 0 0 v * p.ε 0 v * x (CompIdx.S 0)) * x (CompIdx.I 0 v)
        = p.ε 0 v * (p.β 0 0 v * x (CompIdx.I 0 v) * x (CompIdx.S 0)) := by ring
      _ = (p.ε 0 v + p.d 0) * (p.ε 0 v * x (CompIdx.L 0 v)) := by rw [hL_eq]; ring
      _ = ((p.ε 0 v + p.d 0) * (p.γ 0 v + p.d 0)) * x (CompIdx.I 0 v) := by rw [hI_eq]; ring
  have hprod : p.β 0 0 v * p.ε 0 v * x (CompIdx.S 0) = (p.ε 0 v + p.d 0) * (p.γ 0 v + p.d 0) :=
    mul_right_cancel₀ hI hmul_I
  have hden_pos : 0 < (p.ε 0 v + p.d 0) * (p.γ 0 v + p.d 0) :=
    mul_pos (add_pos (p.hε 0 v) (p.hd 0)) (add_pos (p.hγ 0 v) (p.hd 0))
  have hR0S : R0v p v * x (CompIdx.S 0) = S0 p 0 := by
    rw [singleSpecies_R0v_eq, R0pv_def]
    calc (p.β 0 0 v * p.ε 0 v * S0 p 0 / ((p.ε 0 v + p.d 0) * (p.γ 0 v + p.d 0))) *
          x (CompIdx.S 0)
        = ((p.β 0 0 v * p.ε 0 v * x (CompIdx.S 0)) * S0 p 0) /
            ((p.ε 0 v + p.d 0) * (p.γ 0 v + p.d 0)) := by ring
      _ = S0 p 0 := by rw [hprod]; exact mul_div_cancel_left₀ (S0 p 0) hden_pos.ne'
  have hR0_nn : 0 ≤ R0v p v := by
    rw [singleSpecies_R0v_eq, R0pv_apply]; exact BvMatrix_nonneg p v 0 0
  have hS_pos : 0 < x (CompIdx.S 0) := by
    by_contra hle
    push Not at hle
    linarith [mul_nonpos_of_nonneg_of_nonpos hR0_nn hle, S0_pos p 0]
  exact ⟨hR0S, hS_pos⟩

/-- **Single-species competitive exclusion theorem (`P = 1`)**: if two pathogens `v₁` and `v₂`
are simultaneously nonzero at an equilibrium `x` of `slirVecField p`, then `R_0^{v₁} = R_0^{v₂}`. -/
theorem singleSpecies_competitive_exclusion {ν : Type*} [Fintype ν]
    (p : ModelParams (Fin 1) ν) {x : CompIdx (Fin 1) ν → ℝ} (hx : slirVecField p x = 0)
    {v₁ v₂ : ν} (h1 : x (CompIdx.I 0 v₁) ≠ 0) (h2 : x (CompIdx.I 0 v₂) ≠ 0) :
    R0v p v₁ = R0v p v₂ := by
  obtain ⟨hEq1, hSpos⟩ := singleSpecies_eq_susceptible_of_I_ne_zero p hx h1
  obtain ⟨hEq2, _⟩ := singleSpecies_eq_susceptible_of_I_ne_zero p hx h2
  exact mul_right_cancel₀ hSpos.ne' (hEq1.trans hEq2.symm)

/-- For a single host species (`P = 1`), any nonnegative equilibrium `x` with `I_{0v} ≠ 0`
satisfies `S_0 < S_0^0` and `1 < R_0^v`. -/
theorem singleSpecies_one_lt_R0v_of_nonneg_of_I_ne_zero {ν : Type*} [Fintype ν]
    (p : ModelParams (Fin 1) ν) {x : CompIdx (Fin 1) ν → ℝ} (hx_nn : ∀ c, 0 ≤ x c)
    (hx : slirVecField p x = 0) {v : ν} (hI : x (CompIdx.I 0 v) ≠ 0) :
    x (CompIdx.S 0) < S0 p 0 ∧ 1 < R0v p v := by
  obtain ⟨hR0S, hSpos⟩ := singleSpecies_eq_susceptible_of_I_ne_zero p hx hI
  have hS0pos := S0_pos p 0
  have hR0_pos : 0 < R0v p v := by
    by_contra hle; push Not at hle
    linarith [mul_nonpos_of_nonpos_of_nonneg hle hSpos.le]
  have hβ_pos : 0 < p.β 0 0 v := by
    rw [singleSpecies_R0v_eq, R0pv_def] at hR0_pos
    by_contra hle; push Not at hle
    have hzero : p.β 0 0 v = 0 := le_antisymm hle (p.hβ 0 0 v)
    simp [hzero] at hR0_pos
  have hS_eq : p.b 0 = ((∑ w : ν, p.β 0 0 w * x (CompIdx.I 0 w)) + p.d 0) * x (CompIdx.S 0) := by
    have hc := congrFun hx (CompIdx.S 0)
    rw [slirVecField_S, Pi.zero_apply, Fin.sum_univ_one] at hc
    linarith
  have hterm_pos : 0 < ∑ w : ν, p.β 0 0 w * x (CompIdx.I 0 w) :=
    lt_of_lt_of_le (mul_pos hβ_pos (lt_of_le_of_ne (hx_nn _) hI.symm))
      (Finset.single_le_sum (fun w _ ↦ mul_nonneg (p.hβ 0 0 w) (hx_nn (CompIdx.I 0 w)))
        (Finset.mem_univ v))
  have hS_lt : x (CompIdx.S 0) < S0 p 0 := by
    rw [S0_apply, lt_div_iff₀ (p.hd 0)]
    have : p.d 0 * x (CompIdx.S 0) < p.b 0 := by rw [hS_eq]; nlinarith
    linarith
  exact ⟨hS_lt, lt_of_mul_lt_mul_right (by rw [one_mul, hR0S]; exact hS_lt) hSpos.le⟩

/-- Whenever `1 < R_0^v` in a single host species (`P = 1`), System `(1)` admits a single-pathogen
endemic equilibrium in `omegaSet p` where pathogen `v` is strictly positive and all `w ≠ v` are
absent. -/
theorem exists_singlePathogen_equilibrium_of_one_lt_R0v {ν : Type*} [Fintype ν]
    (p : ModelParams (Fin 1) ν) (v : ν) (hv : 1 < R0v p v) :
    ∃ x ∈ omegaSet p, slirVecField p x = 0 ∧ 0 < x (CompIdx.I 0 v) ∧
      ∀ w : ν, w ≠ v → x (CompIdx.L 0 w) = 0 ∧ x (CompIdx.I 0 w) = 0 := by
  classical
  have hR0_eq : R0v p v =
      p.β 0 0 v * p.ε 0 v * S0 p 0 / ((p.ε 0 v + p.d 0) * (p.γ 0 v + p.d 0)) := by
    rw [singleSpecies_R0v_eq, R0pv_def]
  have hβ_pos : 0 < p.β 0 0 v := by
    by_contra hle; push Not at hle
    have hzero : p.β 0 0 v = 0 := le_antisymm hle (p.hβ 0 0 v)
    rw [hzero] at hR0_eq; simp only [zero_mul, zero_div] at hR0_eq; linarith
  have hR0_pos : 0 < R0v p v := lt_trans zero_lt_one hv
  have hε : p.ε 0 v ≠ 0 := (p.hε 0 v).ne'
  have hd : p.d 0 ≠ 0 := (p.hd 0).ne'
  have hβ : p.β 0 0 v ≠ 0 := hβ_pos.ne'
  let Sstar : ℝ := S0 p 0 / R0v p v
  let Istar : ℝ := p.d 0 * (R0v p v - 1) / p.β 0 0 v
  let Lstar : ℝ := (p.γ 0 v + p.d 0) / p.ε 0 v * Istar
  let Rstar : ℝ := p.γ 0 v / p.d 0 * Istar
  have hIstar_pos : 0 < Istar := div_pos (mul_pos (p.hd 0) (sub_pos.mpr hv)) hβ_pos
  have hLstar_pos : 0 < Lstar :=
    mul_pos (div_pos (add_pos (p.hγ 0 v) (p.hd 0)) (p.hε 0 v)) hIstar_pos
  let x : CompIdx (Fin 1) ν → ℝ
    | CompIdx.S _ => Sstar
    | CompIdx.L _ w => if w = v then Lstar else 0
    | CompIdx.I _ w => if w = v then Istar else 0
    | CompIdx.R _ => Rstar
  have hx_nn : ∀ c, 0 ≤ x c := fun c ↦ by
    cases c with
    | S _ => exact (div_pos (S0_pos p 0) hR0_pos).le
    | L _ w => dsimp [x]; split_ifs; exacts [hLstar_pos.le, le_rfl]
    | I _ w => dsimp [x]; split_ifs; exacts [hIstar_pos.le, le_rfl]
    | R _ => exact mul_nonneg (div_nonneg (p.hγ 0 v).le (p.hd 0).le) hIstar_pos.le
  have hS0_rel : S0 p 0 = R0v p v * ((p.ε 0 v + p.d 0) * (p.γ 0 v + p.d 0)) /
      (p.β 0 0 v * p.ε 0 v) := by
    have hεd : p.ε 0 v + p.d 0 ≠ 0 := (add_pos (p.hε 0 v) (p.hd 0)).ne'
    have hγd : p.γ 0 v + p.d 0 ≠ 0 := (add_pos (p.hγ 0 v) (p.hd 0)).ne'
    rw [hR0_eq]; field_simp [hε, hβ, hεd, hγd]
  have hx_pop : ∀ q : Fin 1, totalPop x q ≤ S0 p q := fun q ↦ by
    have hLIR : Lstar + Istar + Rstar = S0 p 0 - Sstar := by
      dsimp [Sstar, Lstar, Istar, Rstar]; rw [hS0_rel]
      field_simp [hε, hd, hβ, hR0_pos.ne']; ring
    rw [Fin.eq_zero q, totalPop_apply]
    change Sstar + (∑ w : ν, x (CompIdx.L 0 w)) + (∑ w : ν, x (CompIdx.I 0 w)) + Rstar ≤ S0 p 0
    have hL : (∑ w : ν, x (CompIdx.L 0 w)) = Lstar := by simp [x]
    have hI : (∑ w : ν, x (CompIdx.I 0 w)) = Istar := by simp [x]
    rw [hL, hI]; linarith
  have hx_eq : slirVecField p x = 0 := by
    ext c
    cases c with
    | S q =>
        rw [Fin.eq_zero q, slirVecField_S, Fin.sum_univ_one, Pi.zero_apply]
        have hsum : (∑ w : ν, p.β 0 0 w * x (CompIdx.I 0 w)) = p.β 0 0 v * Istar := by
          rw [Finset.sum_eq_single v] <;> simp +contextual [x]
        change p.b 0 - ((∑ w : ν, p.β 0 0 w * x (CompIdx.I 0 w)) + p.d 0) * Sstar = 0
        have hS0 : p.b 0 = p.d 0 * S0 p 0 := by rw [S0_apply]; field_simp [hd]
        have hβI : p.β 0 0 v * Istar = p.d 0 * (R0v p v - 1) := by
          dsimp [Istar]; field_simp [hβ]
        have hSprod : p.d 0 * R0v p v * Sstar = p.d 0 * S0 p 0 := by
          dsimp [Sstar]; field_simp [hR0_pos.ne']
        rw [hsum, hS0, hβI]; linarith [hSprod]
    | L q w =>
        rw [Fin.eq_zero q, slirVecField_L, Fin.sum_univ_one, Pi.zero_apply]
        by_cases hwv : w = v
        · subst hwv; simp only [x, ↓reduceIte]; dsimp [Sstar, Lstar]
          rw [hS0_rel]; field_simp [hR0_pos.ne', hβ, hε]; ring
        · simp [x, hwv]
    | I q w =>
        rw [Fin.eq_zero q, slirVecField_I, Pi.zero_apply]
        by_cases hwv : w = v
        · subst hwv; simp only [x, ↓reduceIte]; dsimp [Lstar]; field_simp [hε]; ring
        · simp [x, hwv]
    | R q =>
        rw [Fin.eq_zero q, slirVecField_R, Pi.zero_apply]
        have hsum : (∑ w : ν, p.γ 0 w * x (CompIdx.I 0 w)) = p.γ 0 v * Istar := by
          rw [Finset.sum_eq_single v] <;> simp +contextual [x]
        change (∑ w : ν, p.γ 0 w * x (CompIdx.I 0 w)) - p.d 0 * Rstar = 0
        rw [hsum]; dsimp [Rstar]; field_simp [hd]; ring
  refine ⟨x, (mem_omegaSet_iff p x).mpr ⟨hx_nn, hx_pop⟩, hx_eq, ?_, fun w hw ↦ ?_⟩
  · simpa [x] using hIstar_pos
  · simp [x, hw]

end SingleSpeciesExclusion

/-! ### 2. Conjecture 5 Statement Definitions -/

section Conjecture1Definitions

/-- A feasible equilibrium `x ∈ omegaSet p` of `slirVecField p` with threshold `k` is a
**mixed equilibrium** if pathogens `a` with `a.val < k` are absent (`L_{qa} = I_{qa} = 0` for all
species `q`) and pathogens `e` with `k ≤ e.val` are present at an endemic level
(`∃ q, 0 < I_{qe}`). -/
def IsMixedEquilibrium {P V : ℕ} (p : ModelParams (Fin P) (Fin V)) (k : ℕ)
    (x : CompIdx (Fin P) (Fin V) → ℝ) : Prop :=
  x ∈ omegaSet p ∧ slirVecField p x = 0 ∧
    (∀ a : Fin V, a.val < k → ∀ q : Fin P, x (CompIdx.L q a) = 0 ∧ x (CompIdx.I q a) = 0) ∧
    (∀ e : Fin V, k ≤ e.val → ∃ q : Fin P, 0 < x (CompIdx.I q e))

/-- Definitional expansion of `IsMixedEquilibrium`. -/
lemma IsMixedEquilibrium_def {P V : ℕ} (p : ModelParams (Fin P) (Fin V)) (k : ℕ)
    (x : CompIdx (Fin P) (Fin V) → ℝ) :
    IsMixedEquilibrium p k x =
      (x ∈ omegaSet p ∧ slirVecField p x = 0 ∧
        (∀ a : Fin V, a.val < k → ∀ q : Fin P, x (CompIdx.L q a) = 0 ∧ x (CompIdx.I q a) = 0) ∧
        (∀ e : Fin V, k ≤ e.val → ∃ q : Fin P, 0 < x (CompIdx.I q e))) := by
  rfl

/-- A mixed equilibrium `x` for threshold `k` is **unstable** if it is not Lyapunov stable for
`slirVecField p`. -/
def IsUnstableMixedEquilibrium {P V : ℕ} (p : ModelParams (Fin P) (Fin V)) (k : ℕ)
    (x : CompIdx (Fin P) (Fin V) → ℝ) : Prop :=
  IsMixedEquilibrium p k x ∧ ¬ ODE.IsLyapunovStable (slirVecField p) x

/-- Definitional expansion of `IsUnstableMixedEquilibrium`. -/
lemma IsUnstableMixedEquilibrium_def {P V : ℕ} (p : ModelParams (Fin P) (Fin V)) (k : ℕ)
    (x : CompIdx (Fin P) (Fin V) → ℝ) :
    IsUnstableMixedEquilibrium p k x =
      (IsMixedEquilibrium p k x ∧ ¬ ODE.IsLyapunovStable (slirVecField p) x) := by
  rfl

/-- Conjecture 5 (`conj:exist-mixed-EP`, `main.tex:1422-1425`): for every `P, V ≥ 1` and partition
index `1 ≤ k < V`, if pathogens `a < k` satisfy `R_0^a < 1` and pathogens `e ≥ k` satisfy
`1 < R_0^e`, then System `(1)` has an unstable mixed equilibrium where pathogens `< k` are absent
and pathogens `≥ k` are present at an endemic level. -/
def ExistsMixedEquilibriumConjecture : Prop :=
  ∀ (P V k : ℕ) [NeZero P] [NeZero V], 1 ≤ k → k < V →
    ∀ p : ModelParams (Fin P) (Fin V),
      (∀ a : Fin V, a.val < k → R0v p a < 1) →
      (∀ e : Fin V, k ≤ e.val → 1 < R0v p e) →
      ∃ x, IsUnstableMixedEquilibrium p k x

/-- Definitional expansion of `ExistsMixedEquilibriumConjecture`. -/
lemma ExistsMixedEquilibriumConjecture_def :
    ExistsMixedEquilibriumConjecture =
      (∀ (P V k : ℕ) [NeZero P] [NeZero V], 1 ≤ k → k < V →
        ∀ p : ModelParams (Fin P) (Fin V),
          (∀ a : Fin V, a.val < k → R0v p a < 1) →
          (∀ e : Fin V, k ≤ e.val → 1 < R0v p e) →
          ∃ x, IsUnstableMixedEquilibrium p k x) := by
  rfl

/-- For `P = 1`, if two pathogens `e₁, e₂` in `k ≤ e` have `R_0^{e₁} ≠ R_0^{e₂}`, then no
equilibrium `x` of `slirVecField p` can sustain all pathogens `e ≥ k` at a positive level (even
without `omegaSet` membership or instability). -/
theorem singleSpecies_no_equilibrium_endemic_of_R0v_ne {V : ℕ}
    (p : ModelParams (Fin 1) (Fin V)) (k : ℕ) {e₁ e₂ : Fin V}
    (he₁ : k ≤ e₁.val) (he₂ : k ≤ e₂.val) (hne : R0v p e₁ ≠ R0v p e₂)
    {x : CompIdx (Fin 1) (Fin V) → ℝ} (hx : slirVecField p x = 0) :
    ¬ (∀ e : Fin V, k ≤ e.val → ∃ q : Fin 1, 0 < x (CompIdx.I q e)) := by
  intro hend
  obtain ⟨q₁, hq₁⟩ := hend e₁ he₁
  obtain ⟨q₂, hq₂⟩ := hend e₂ he₂
  rw [Fin.eq_zero q₁] at hq₁
  rw [Fin.eq_zero q₂] at hq₂
  exact hne (singleSpecies_competitive_exclusion p hx hq₁.ne' hq₂.ne')

/-- Consequently, for `P = 1`, no mixed equilibrium `IsMixedEquilibrium p k x` exists whenever
two pathogens `e₁, e₂ ≥ k` have `R_0^{e₁} ≠ R_0^{e₂}`. -/
theorem singleSpecies_not_isMixedEquilibrium_of_R0v_ne {V : ℕ}
    (p : ModelParams (Fin 1) (Fin V)) (k : ℕ) {e₁ e₂ : Fin V}
    (he₁ : k ≤ e₁.val) (he₂ : k ≤ e₂.val) (hne : R0v p e₁ ≠ R0v p e₂)
    (x : CompIdx (Fin 1) (Fin V) → ℝ) :
    ¬ IsMixedEquilibrium p k x := by
  rw [IsMixedEquilibrium_def]
  rintro ⟨_, hx, _, hend⟩
  exact singleSpecies_no_equilibrium_endemic_of_R0v_ne p k he₁ he₂ hne hx hend

end Conjecture1Definitions

/-! ### 3. Explicit Counterexample, Standing-Hypothesis Non-Vacuity, and Disproof -/

section Conjecture1Disproof

/-- Strictly positive single-species three-pathogen (`P = 1`, `V = 3`) counterexample parameters
for Conjecture 5: `b = d = ε = γ = 1` and `β _ _ 0 = 2`, `β _ _ 1 = 8`, `β _ _ 2 = 12`. -/
def conjecture1CounterexampleParams : ModelParams (Fin 1) (Fin 3) where
  b := fun _ ↦ 1
  d := fun _ ↦ 1
  ε := fun _ _ ↦ 1
  γ := fun _ _ ↦ 1
  β := fun _ _ v ↦ if v = 0 then 2 else if v = 1 then 8 else 12
  hb := fun _ ↦ zero_lt_one
  hd := fun _ ↦ zero_lt_one
  hε := fun _ _ ↦ zero_lt_one
  hγ := fun _ _ ↦ zero_lt_one
  hβ := fun _ _ v ↦ by split_ifs <;> positivity

@[simp] lemma conjecture1CounterexampleParams_b (q : Fin 1) :
    conjecture1CounterexampleParams.b q = 1 := by rfl

@[simp] lemma conjecture1CounterexampleParams_d (q : Fin 1) :
    conjecture1CounterexampleParams.d q = 1 := by rfl

@[simp] lemma conjecture1CounterexampleParams_ε (q : Fin 1) (v : Fin 3) :
    conjecture1CounterexampleParams.ε q v = 1 := by rfl

@[simp] lemma conjecture1CounterexampleParams_γ (q : Fin 1) (v : Fin 3) :
    conjecture1CounterexampleParams.γ q v = 1 := by rfl

@[simp] lemma conjecture1CounterexampleParams_β (q r : Fin 1) (v : Fin 3) :
    conjecture1CounterexampleParams.β q r v =
      if v = 0 then 2 else if v = 1 then 8 else 12 := by rfl

/-- Every transmission rate in `conjecture1CounterexampleParams` is strictly positive. -/
theorem conjecture1CounterexampleParams_beta_pos (q r : Fin 1) (v : Fin 3) :
    0 < conjecture1CounterexampleParams.β q r v := by
  rw [conjecture1CounterexampleParams_β]
  split_ifs <;> positivity

/-- Pathogen `0` in `conjecture1CounterexampleParams` satisfies `R_0^0 = 1 / 2`. -/
theorem conjecture1CounterexampleParams_R0v_0 :
    R0v conjecture1CounterexampleParams 0 = 1 / 2 := by
  rw [singleSpecies_R0v_eq, R0pv_def, S0_apply]; simp; norm_num

/-- Pathogen `1` in `conjecture1CounterexampleParams` satisfies `R_0^1 = 2`. -/
theorem conjecture1CounterexampleParams_R0v_1 :
    R0v conjecture1CounterexampleParams 1 = 2 := by
  rw [singleSpecies_R0v_eq, R0pv_def, S0_apply]; simp; norm_num

/-- Pathogen `2` in `conjecture1CounterexampleParams` satisfies `R_0^2 = 3`. -/
theorem conjecture1CounterexampleParams_R0v_2 :
    R0v conjecture1CounterexampleParams 2 = 3 := by
  rw [singleSpecies_R0v_eq, R0pv_def, S0_apply]; simp; norm_num

private lemma fin3_cases (v : Fin 3) : v = 0 ∨ v = 1 ∨ v = 2 := by fin_cases v <;> decide

private lemma conjecture1CounterexampleParams_subcrit :
    ∀ a : Fin 3, a.val < 1 → R0v conjecture1CounterexampleParams a < 1 := by
  intro a ha; rcases fin3_cases a with rfl | rfl | rfl
  · rw [conjecture1CounterexampleParams_R0v_0]; norm_num
  · simp at ha
  · simp at ha

private lemma conjecture1CounterexampleParams_supercrit :
    ∀ e : Fin 3, 1 ≤ e.val → 1 < R0v conjecture1CounterexampleParams e := by
  intro e he; rcases fin3_cases e with rfl | rfl | rfl
  · simp at he
  · rw [conjecture1CounterexampleParams_R0v_1]; norm_num
  · rw [conjecture1CounterexampleParams_R0v_2]; norm_num

/-- **Standing-hypothesis non-vacuity**: the hypotheses of Conjecture 5 (`1 ≤ k < V`, strictly
positive transmission rates, `R_0^a < 1` for `a < k`, and `1 < R_0^e` for `k ≤ e`) are jointly
satisfied by `P = 1`, `V = 3`, `k = 1`, and `conjecture1CounterexampleParams`. -/
theorem conjecture1_standing_hypotheses_nonvacuous :
    ∃ (P V k : ℕ) (_ : NeZero P) (_ : NeZero V) (p : ModelParams (Fin P) (Fin V)),
      1 ≤ k ∧ k < V ∧ (∀ q r v, 0 < p.β q r v) ∧
        (∀ a : Fin V, a.val < k → R0v p a < 1) ∧
        (∀ e : Fin V, k ≤ e.val → 1 < R0v p e) :=
  ⟨1, 3, 1, inferInstance, inferInstance, conjecture1CounterexampleParams, le_rfl, by decide,
    conjecture1CounterexampleParams_beta_pos, conjecture1CounterexampleParams_subcrit,
    conjecture1CounterexampleParams_supercrit⟩

/-- **Counterexample to Conjecture 5 (`conj:exist-mixed-EP`)**: on
`conjecture1CounterexampleParams`, every transmission rate is strictly positive,
`R_0^0 < 1 < R_0^1 < R_0^2`, no equilibrium `x` of `slirVecField` can simultaneously sustain
`0 < I_{0,1}` and `0 < I_{0,2}` (even without `omegaSet` or `ODE.IsLyapunovStable`), no `x`
satisfies `IsMixedEquilibrium conjecture1CounterexampleParams 1 x`, and no threshold
`k ∈ Finset.Ico 1 3` compatible with the `R_0^v` partition admits an equilibrium with all
pathogens `e ≥ k` present. -/
theorem mixedEquilibrium_one_species_counterexample :
    (∀ q r v, 0 < conjecture1CounterexampleParams.β q r v) ∧
    (R0v conjecture1CounterexampleParams 0 < 1 ∧
      1 < R0v conjecture1CounterexampleParams 1 ∧
      1 < R0v conjecture1CounterexampleParams 2) ∧
    (∀ x, slirVecField conjecture1CounterexampleParams x = 0 →
      ¬ (0 < x (CompIdx.I 0 1) ∧ 0 < x (CompIdx.I 0 2))) ∧
    (∀ x, ¬ IsMixedEquilibrium conjecture1CounterexampleParams 1 x) ∧
    (∀ k ∈ Finset.Ico 1 3,
      (∀ a : Fin 3, a.val < k → R0v conjecture1CounterexampleParams a < 1) →
      (∀ e : Fin 3, k ≤ e.val → 1 < R0v conjecture1CounterexampleParams e) →
      ∀ x, slirVecField conjecture1CounterexampleParams x = 0 →
        ¬ (∀ e : Fin 3, k ≤ e.val → ∃ q : Fin 1, 0 < x (CompIdx.I q e))) := by
  have hR0_0 : R0v conjecture1CounterexampleParams 0 < 1 := by
    rw [conjecture1CounterexampleParams_R0v_0]; norm_num
  have hR0_1 : 1 < R0v conjecture1CounterexampleParams 1 := by
    rw [conjecture1CounterexampleParams_R0v_1]; norm_num
  have hR0_2 : 1 < R0v conjecture1CounterexampleParams 2 := by
    rw [conjecture1CounterexampleParams_R0v_2]; norm_num
  have hne12 : R0v conjecture1CounterexampleParams 1 ≠ R0v conjecture1CounterexampleParams 2 := by
    rw [conjecture1CounterexampleParams_R0v_1, conjecture1CounterexampleParams_R0v_2]; norm_num
  refine ⟨conjecture1CounterexampleParams_beta_pos, ⟨hR0_0, hR0_1, hR0_2⟩, ?_, ?_, ?_⟩
  · intro x hx ⟨h1, h2⟩
    exact hne12
      (singleSpecies_competitive_exclusion conjecture1CounterexampleParams hx h1.ne' h2.ne')
  · exact singleSpecies_not_isMixedEquilibrium_of_R0v_ne conjecture1CounterexampleParams 1
      le_rfl (by decide) hne12
  · intro k hk ha _ x hx hend
    rw [Finset.mem_Ico] at hk
    rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl
    · exact singleSpecies_no_equilibrium_endemic_of_R0v_ne conjecture1CounterexampleParams 1
        le_rfl (by decide) hne12 hx hend
    · exact absurd (ha 1 (by decide)) (not_lt.mpr hR0_1.le)

/-- **Refutation of Conjecture 5 (`conj:exist-mixed-EP`, `main.tex:1422-1425`)**:
`ExistsMixedEquilibriumConjecture` is false under standard Lean axioms. -/
theorem not_existsMixedEquilibriumConjecture : ¬ ExistsMixedEquilibriumConjecture := by
  intro hconj
  rw [ExistsMixedEquilibriumConjecture_def] at hconj
  obtain ⟨x, hx⟩ := hconj 1 3 1 le_rfl (by decide) conjecture1CounterexampleParams
    conjecture1CounterexampleParams_subcrit conjecture1CounterexampleParams_supercrit
  rw [IsUnstableMixedEquilibrium_def] at hx
  exact mixedEquilibrium_one_species_counterexample.2.2.2.1 x hx.1

end Conjecture1Disproof

end

end Papers.arxiv_2405_20264
