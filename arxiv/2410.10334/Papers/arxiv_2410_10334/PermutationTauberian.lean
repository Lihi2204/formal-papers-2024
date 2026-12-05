module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Souvik Ray, "Component Spectrum of Large
   Sparse Uniformly Random Magical Squares", arXiv:2410.10334, https://arxiv.org/abs/2410.10334v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Asymptotics.OneSidedTauberian
public import PaperLib.Combinatorics.Enumerative.CentralBinomial
public import Mathlib.GroupTheory.Perm.ViaEmbedding
public import Papers.arxiv_2410_10334.EdgeColoring
public import Papers.arxiv_2410_10334.PermutationPoissonLimit

import PaperLib.Analysis.SpecialFunctions.CentralBinom
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Fintype.Perm
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# Cycle-Deletion Map $\omega_n$, Difference Identities, and Tauberian Asymptotics for $H(n, 2)$

Formalizes Section 3 of Souvik Ray, *Component Spectrum of Large Sparse Uniformly Random Magical
Squares* (`arXiv:2410.10334v1`): the cycle-deletion map $\omega_n$ (`main.tex` L478–490), equation
`\label{diff}` and central-binomial difference bounds (L493–505, L582–595), and the Tauberian proof
of $\sqrt{n}\, H(n, 2)/(n!)^2 \to \sqrt{e/\pi}$ (L458–476). All proofs use standard Lean axioms.

## Main declarations

* Cycle deletion & coupling (`L478–490`): `insertLastPerm`, `deleteLastPerm`, `lastCycleLength`,
  `card_fiber_deleteLastPerm`, `map_deleteLastPerm_uniformMeasure`,
  `nonFixedCycleCount_deleteLastPerm`, `largestCycleLength_deleteLastPerm_le`,
  `card_fiber_deleteLastPerm_lastCycleLength_two`, `magicSquareBeta`,
  `weightedLargestCycleMoment`, `mul_magicSquareBeta_sub_eq_integral`,
  `weightedLargestCycleMoment_sub_ge`.
* Equation `\label{diff}` & binomial bounds (`L493–505`, `L589–595`):
  `hasSum_integral_pow_permCycleCount_one`, `hasSum_integral_permCycleCount_one_mul_pow`,
  `integral_two_rpow_neg_nonFixed_mul_one_sub_half`,
  `integral_two_rpow_neg_nonFixed_mul_permCycleCount_one`,
  `exists_bound_mul_magicSquareBeta_diff`, `exists_bound_sqrt_mul_integral_permCycleCount_one`,
  `exists_bound_weightedLargestCycleMoment_diff`.
* Tauberian asymptotic for $\beta_n$ (`L458–476`): `hasSum_magicSquareBeta_mul_pow`,
  `integral_geomPermMeasure_two_rpow_neg_nonFixed`, `magicSquareBetaDiff`,
  `tendsto_one_sub_sqrt_mul_tsum_magicSquareBetaDiff`, `tendsto_sqrt_mul_magicSquareBeta`.

## Source correspondence

Source file: `main.tex` (`arXiv:2410.10334v1`, Section 3):

* Tauberian proof of $\sqrt{n}\, H(n, 2)/(n!)^2 \to \sqrt{e/\pi}$ (`L458–476`):
  `magicSquareBeta`, `magicSquareBetaDiff`, `hasSum_magicSquareBeta_mul_pow`,
  `tendsto_one_sub_sqrt_mul_tsum_magicSquareBetaDiff`, `tendsto_sqrt_mul_magicSquareBeta`.
* Cycle-deletion map $\omega_n$ (`L478–490`): `deleteLastPerm`,
  `map_deleteLastPerm_uniformMeasure`, `card_fiber_deleteLastPerm_lastCycleLength_two`,
  `mul_magicSquareBeta_sub_eq_integral`, `weightedLargestCycleMoment_sub_ge`.
* Equation `\label{diff}` & bounds (`L493–505`, `L582–595`):
  `hasSum_integral_permCycleCount_one_mul_pow`,
  `integral_two_rpow_neg_nonFixed_mul_one_sub_half`,
  `integral_two_rpow_neg_nonFixed_mul_permCycleCount_one`,
  `exists_bound_mul_magicSquareBeta_diff`, `exists_bound_weightedLargestCycleMoment_diff`.

## Formalization Notes (`arXiv:2410.10334v1`)

* (`main.tex` L503): the subtracted sum prints $2^{2(n-k)}$ instead of $2^{-2(n-k)}$
  (matching L500).
* (`main.tex` L590–595): setting $t = 1$ in `\label{diff}` (L497) gives $e^{+x/2} x (1 - x)^{-1/2}$,
  not $e^{-x/2} x (1 - x)^{-1/2}$, so the alternating sum and bound $2^{-2(n-1)}\binom{2(n-1)}{n-1}$
  fail (at $n = 2$, $\mathbb{E}[2^{-c_{-1}(\Pi_2)} c_1(\Pi_2)] = 1 > 1/2$ while the alternating sum
  is $0$). The exact expansion has positive signs and equals $\beta_{n-1}$ for all $n \ge 1$, and
  the desired uniform $O(n^{-1/2})$ bound (L589) holds unconditionally.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Finset Nat PowerSeries Topology

namespace Papers.arxiv_2410_10334

/-! ### 1. Cycle-Deletion Map $\omega_n$ and Insertion Bijection -/

section CycleDeletion

private lemma measurable_of_perm {n : ℕ} {β : Type*} [MeasurableSpace β]
    (f : Equiv.Perm (Fin n) → β) : Measurable f := fun _ _ ↦ trivial

/-- Insert `Fin.last n` into `σ : Perm (Fin n)` at `k : Fin (n + 1)`: as a fixed point when
`k = Fin.last n`, or directly after `j` in `j`'s cycle when `k = j.castSucc`. -/
noncomputable def insertLastPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : Fin (n + 1)) :
    Equiv.Perm (Fin (n + 1)) :=
  Equiv.Perm.viaEmbedding σ ⟨Fin.castSucc, Fin.castSucc_injective n⟩ * Equiv.swap k (Fin.last n)

/-- Definitional unfolding of `insertLastPerm`. -/
theorem insertLastPerm_def {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : Fin (n + 1)) :
    insertLastPerm σ k =
      Equiv.Perm.viaEmbedding σ ⟨Fin.castSucc, Fin.castSucc_injective n⟩ *
        Equiv.swap k (Fin.last n) := rfl

private lemma lift_castSucc {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    Equiv.Perm.viaEmbedding σ ⟨Fin.castSucc, Fin.castSucc_injective n⟩ i.castSucc =
      (σ i).castSucc :=
  Equiv.Perm.viaEmbedding_apply σ ⟨Fin.castSucc, Fin.castSucc_injective n⟩ i

private lemma lift_last {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Equiv.Perm.viaEmbedding σ ⟨Fin.castSucc, Fin.castSucc_injective n⟩ (Fin.last n) =
      Fin.last n :=
  Equiv.Perm.viaEmbedding_apply_of_notMem σ _ _ fun ⟨i, hi⟩ ↦ Fin.castSucc_ne_last i hi

/-- Cycle-deletion map $\omega_n : \mathscr{S}_{n+1} \to \mathscr{S}_n$ removing `Fin.last n` from
its cycle in $\pi$. -/
noncomputable def deleteLastPerm {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) : Equiv.Perm (Fin n) :=
  let f : Fin n → Fin n := fun i ↦
    if h : π i.castSucc = Fin.last n then
      (π (Fin.last n)).castPred fun hl ↦ Fin.castSucc_ne_last i (π.injective (h.trans hl.symm))
    else (π i.castSucc).castPred h
  have hinj : Function.Injective f := fun i₁ i₂ h ↦ by
    have hv := congrArg Fin.castSucc h; dsimp only [f] at hv
    split_ifs at hv with h₁ h₂ h₂
    · exact Fin.castSucc_injective n (π.injective (h₁.trans h₂.symm))
    · simp only [Fin.castSucc_castPred] at hv
      exact absurd (π.injective hv) (Fin.castSucc_ne_last i₂).symm
    · simp only [Fin.castSucc_castPred] at hv
      exact absurd (π.injective hv) (Fin.castSucc_ne_last i₁)
    · simp only [Fin.castSucc_castPred] at hv
      exact Fin.castSucc_injective n (π.injective hv)
  Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)

/-- Evaluation of `(deleteLastPerm π i).castSucc`. -/
theorem castSucc_deleteLastPerm {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) (i : Fin n) :
    (deleteLastPerm π i).castSucc =
      if π i.castSucc = Fin.last n then π (Fin.last n) else π i.castSucc := by
  rw [deleteLastPerm, Equiv.ofBijective_apply]
  split_ifs with h <;> simp

private lemma lift_deleteLastPerm {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) :
    Equiv.Perm.viaEmbedding (deleteLastPerm π) ⟨Fin.castSucc, Fin.castSucc_injective n⟩ =
      π * Equiv.swap (π⁻¹ (Fin.last n)) (Fin.last n) := by
  ext x; refine Fin.lastCases (by simp [lift_last]) (fun i ↦ ?_) x
  rw [lift_castSucc, castSucc_deleteLastPerm, Equiv.Perm.mul_apply]
  by_cases h : π i.castSucc = Fin.last n
  · have hi : i.castSucc = π⁻¹ (Fin.last n) := by
      rw [← h]; exact (π.symm_apply_apply _).symm
    rw [ite_eq_left h, hi, Equiv.swap_apply_left]
  · rw [ite_eq_right h, Equiv.swap_apply_of_ne_of_ne
      (fun heq ↦ h (by rw [heq]; exact π.apply_symm_apply _)) (Fin.castSucc_ne_last i)]

/-- Length $R_{n+1}(\pi)$ of the cycle of $\pi \in \mathscr{S}_{n+1}$ containing `Fin.last n`. -/
noncomputable def lastCycleLength {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) : ℕ :=
  π.cycleLength (Fin.last n)

/-- Definitional unfolding of `lastCycleLength`. -/
theorem lastCycleLength_def {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) :
    lastCycleLength π = π.cycleLength (Fin.last n) := rfl

/-- `deleteLastPerm` is left inverse to `insertLastPerm`. -/
@[simp]
theorem deleteLastPerm_insertLastPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : Fin (n + 1)) :
    deleteLastPerm (insertLastPerm σ k) = σ := by
  apply Equiv.Perm.viaEmbeddingHom_injective ⟨Fin.castSucc, Fin.castSucc_injective n⟩
  change Equiv.Perm.viaEmbedding (deleteLastPerm (insertLastPerm σ k)) _ =
    Equiv.Perm.viaEmbedding σ _
  have hp : (insertLastPerm σ k)⁻¹ (Fin.last n) = k :=
    (insertLastPerm σ k).injective (by simp [insertLastPerm_def, lift_last])
  rw [lift_deleteLastPerm, hp, insertLastPerm_def, mul_assoc, Equiv.swap_mul_self, mul_one]

/-- Every $\pi \in \mathscr{S}_{n+1}$ equals
`insertLastPerm (deleteLastPerm π) (π⁻¹ (Fin.last n))`. -/
theorem insertLastPerm_deleteLastPerm {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) :
    insertLastPerm (deleteLastPerm π) (π⁻¹ (Fin.last n)) = π := by
  rw [insertLastPerm_def, lift_deleteLastPerm, mul_assoc, Equiv.swap_mul_self, mul_one]

/-- Bijection $\mathscr{S}_{n+1} \simeq \mathscr{S}_n \times \mathrm{Fin}(n + 1)$. -/
noncomputable def permSuccEquiv {n : ℕ} :
    Equiv.Perm (Fin (n + 1)) ≃ Equiv.Perm (Fin n) × Fin (n + 1) where
  toFun π := (deleteLastPerm π, π⁻¹ (Fin.last n))
  invFun p := insertLastPerm p.1 p.2
  left_inv := insertLastPerm_deleteLastPerm
  right_inv p := Prod.ext (deleteLastPerm_insertLastPerm p.1 p.2)
    ((insertLastPerm p.1 p.2).injective (by simp [insertLastPerm_def, lift_last]))

/-- Every fiber `deleteLastPerm ⁻¹' {σ}` has cardinality `n + 1`. -/
theorem card_fiber_deleteLastPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    #(Finset.univ.filter fun π : Equiv.Perm (Fin (n + 1)) ↦ deleteLastPerm π = σ) = n + 1 :=
  (Finset.card_bij (fun π _ ↦ π⁻¹ (Fin.last n)) (fun _ _ ↦ Finset.mem_univ _)
    (fun π₁ h₁ π₂ h₂ heq ↦ by
      have h₁' : deleteLastPerm π₁ = σ := (Finset.mem_filter.mp h₁).2
      have h₂' : deleteLastPerm π₂ = σ := (Finset.mem_filter.mp h₂).2
      rw [← insertLastPerm_deleteLastPerm π₁, ← insertLastPerm_deleteLastPerm π₂, h₁', h₂', heq])
    (fun k _ ↦ ⟨insertLastPerm σ k,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, deleteLastPerm_insertLastPerm σ k⟩,
      congrArg Prod.snd (permSuccEquiv.right_inv (σ, k))⟩)).trans (by simp)

/-- Pushing forward `Equiv.Perm.uniformMeasure (Fin (n + 1))` along `deleteLastPerm` gives
`Equiv.Perm.uniformMeasure (Fin n)`. -/
theorem map_deleteLastPerm_uniformMeasure (n : ℕ) :
    (Equiv.Perm.uniformMeasure (Fin (n + 1))).map deleteLastPerm =
      Equiv.Perm.uniformMeasure (Fin n) := by
  refine Measure.ext_of_singleton fun σ ↦ ?_
  rw [Measure.map_apply (measurable_of_perm _) (measurableSet_singleton σ),
    Equiv.Perm.uniformMeasure_singleton, Fintype.card_fin]
  have hpre : deleteLastPerm ⁻¹' {σ} =
      ((Finset.univ.filter fun π : Equiv.Perm (Fin (n + 1)) ↦ deleteLastPerm π = σ :
        Finset _) : Set _) := by ext π; simp
  rw [hpre, Equiv.Perm.uniformMeasure_def, ← Finset.coe_univ, uniformOn_apply_finset,
    Finset.univ_inter, card_fiber_deleteLastPerm σ, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, Nat.factorial_succ, Nat.cast_mul]
  have h1 : ((n + 1 : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  rw [ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl h1) (Or.inl (ENNReal.natCast_ne_top _)),
    mul_right_comm, ENNReal.inv_mul_cancel h1 (ENNReal.natCast_ne_top _), one_mul]

/-- Cycle length of `insertLastPerm σ (Fin.last n)` at `Fin.last n` is `1`. -/
theorem lastCycleLength_insertLastPerm_last {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    lastCycleLength (insertLastPerm σ (Fin.last n)) = 1 := by
  rw [lastCycleLength_def, Equiv.Perm.cycleLength_eq_one_iff, insertLastPerm_def,
    Equiv.Perm.mul_apply, Equiv.swap_self, Equiv.refl_apply, lift_last]

private lemma insertLastPerm_pow_last {n : ℕ} (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    ∀ m ≤ σ.cycleLength j,
      ((insertLastPerm σ j.castSucc) ^ m) (Fin.last n) =
        if m = 0 then Fin.last n else ((σ ^ m) j).castSucc := by
  intro m hm; induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega)]
    cases m with
    | zero => simp [insertLastPerm_def, lift_castSucc]
    | succ k =>
      have hk := ((Equiv.Perm.cycleLength_eq_iff (σ.cycleLength_pos j)).mp rfl).2 (k + 1)
        (Nat.succ_pos k) (by omega)
      simp only [Nat.succ_ne_zero, ↓reduceIte, insertLastPerm_def, Equiv.Perm.mul_apply]
      rw [Equiv.swap_apply_of_ne_of_ne (fun h ↦ hk (Fin.castSucc_injective n h))
        (Fin.castSucc_ne_last _), lift_castSucc, pow_succ' σ (k + 1), Equiv.Perm.mul_apply]

/-- Cycle length of `insertLastPerm σ j.castSucc` at `Fin.last n` equals `σ.cycleLength j + 1`. -/
theorem lastCycleLength_insertLastPerm_castSucc {n : ℕ} (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    lastCycleLength (insertLastPerm σ j.castSucc) = σ.cycleLength j + 1 := by
  rw [lastCycleLength_def, Equiv.Perm.cycleLength_eq_iff (Nat.succ_pos _)]
  refine ⟨?_, fun m hm hlt h ↦ ?_⟩
  · rw [pow_succ', Equiv.Perm.mul_apply, insertLastPerm_pow_last σ j _ le_rfl,
      ite_eq_right (σ.cycleLength_pos j).ne', Equiv.Perm.pow_cycleLength_apply,
      insertLastPerm_def, Equiv.Perm.mul_apply, Equiv.swap_apply_left, lift_last]
  · rw [insertLastPerm_pow_last σ j m (by omega), ite_eq_right hm.ne'] at h
    exact Fin.castSucc_ne_last _ h

private lemma cycleLength_insertLastPerm_castSucc {n : ℕ} (σ : Equiv.Perm (Fin n))
    (j i : Fin n) :
    (insertLastPerm σ j.castSucc).cycleLength i.castSucc =
      if σ.SameCycle i j then σ.cycleLength i + 1 else σ.cycleLength i := by
  by_cases hsc : σ.SameCycle i j
  · rw [ite_eq_left hsc]
    have hsc' : (insertLastPerm σ j.castSucc).SameCycle (Fin.last n) i.castSucc := by
      obtain ⟨r, -, -, hr⟩ := hsc.symm.exists_pow_eq
      have hrm : (σ ^ (r % σ.cycleLength j)) j = i := by
        rw [Equiv.Perm.coe_pow, (show Function.IsPeriodicPt (σ : Fin n → Fin n) (σ.cycleLength j) j
          from Equiv.Perm.pow_cycleLength_apply σ j).iterate_mod_apply r, ← Equiv.Perm.coe_pow]
        exact hr
      rcases Nat.eq_zero_or_pos (r % σ.cycleLength j) with h0 | hp
      · rw [h0, pow_zero, Equiv.Perm.one_apply] at hrm; subst hrm
        exact ⟨((σ.cycleLength j : ℕ) : ℤ), by
          rw [zpow_natCast, insertLastPerm_pow_last σ j _ le_rfl,
            ite_eq_right (σ.cycleLength_pos j).ne', Equiv.Perm.pow_cycleLength_apply]⟩
      · exact ⟨((r % σ.cycleLength j : ℕ) : ℤ), by
          rw [zpow_natCast, insertLastPerm_pow_last σ j _
            (Nat.mod_lt r (σ.cycleLength_pos j)).le, ite_eq_right hp.ne', hrm]⟩
    rw [← hsc'.cycleLength_eq, ← lastCycleLength_def, lastCycleLength_insertLastPerm_castSucc,
      hsc.cycleLength_eq]
  · rw [ite_eq_right hsc]
    have hpow : ∀ m, ((insertLastPerm σ j.castSucc) ^ m) i.castSucc = ((σ ^ m) i).castSucc := by
      intro m; induction m with
      | zero => rfl
      | succ m ih =>
        have hne : (σ ^ m) i ≠ j := fun h ↦ hsc ⟨(m : ℤ), by simpa using h⟩
        rw [pow_succ', Equiv.Perm.mul_apply, ih, insertLastPerm_def, Equiv.Perm.mul_apply,
          Equiv.swap_apply_of_ne_of_ne (fun h ↦ hne (Fin.castSucc_injective n h))
            (Fin.castSucc_ne_last _), lift_castSucc, pow_succ' σ m, Equiv.Perm.mul_apply]
    rw [Equiv.Perm.cycleLength_eq_iff (σ.cycleLength_pos i)]
    refine ⟨by rw [hpow, Equiv.Perm.pow_cycleLength_apply], fun m hm hlt h ↦ ?_⟩
    rw [hpow] at h
    exact ((Equiv.Perm.cycleLength_eq_iff (σ.cycleLength_pos i)).mp rfl).2 m hm hlt
      (Fin.castSucc_injective n h)

private lemma cycleLength_insertLastPerm_last_castSucc {n : ℕ} (σ : Equiv.Perm (Fin n))
    (i : Fin n) :
    (insertLastPerm σ (Fin.last n)).cycleLength i.castSucc = σ.cycleLength i := by
  have hpow : ∀ m, ((insertLastPerm σ (Fin.last n)) ^ m) i.castSucc = ((σ ^ m) i).castSucc := by
    intro m; induction m with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, insertLastPerm_def, Equiv.Perm.mul_apply,
        Equiv.swap_self, Equiv.refl_apply, lift_castSucc, pow_succ' σ m, Equiv.Perm.mul_apply]
  rw [Equiv.Perm.cycleLength_eq_iff (σ.cycleLength_pos i)]
  refine ⟨by rw [hpow, Equiv.Perm.pow_cycleLength_apply], fun m hm hlt h ↦ ?_⟩
  rw [hpow] at h
  exact ((Equiv.Perm.cycleLength_eq_iff (σ.cycleLength_pos i)).mp rfl).2 m hm hlt
    (Fin.castSucc_injective n h)

private lemma fixedPointCount_insertLastPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : Fin (n + 1)) :
    (insertLastPerm σ k).fixedPointCount =
      if k = Fin.last n then σ.fixedPointCount + 1
      else if lastCycleLength (insertLastPerm σ k) = 2 then σ.fixedPointCount - 1
      else σ.fixedPointCount := by
  let emb : Fin n ↪ Fin (n + 1) := ⟨Fin.castSucc, Fin.castSucc_injective n⟩
  refine Fin.lastCases ?_ (fun j ↦ ?_) k
  · rw [ite_eq_left rfl, Equiv.Perm.fixedPointCount_def, Equiv.Perm.fixedPointCount_def]
    have hs : (insertLastPerm σ (Fin.last n)).fixedPointFinset =
        insert (Fin.last n) (σ.fixedPointFinset.map emb) := by
      ext x; refine Fin.lastCases ?_ (fun i ↦ ?_) x
      · simp [Equiv.Perm.mem_fixedPointFinset_iff, insertLastPerm_def, lift_last]
      · simp [emb, Fin.castSucc_ne_last, Equiv.Perm.mem_fixedPointFinset_iff,
          insertLastPerm_def, lift_castSucc]
    rw [hs, Finset.card_insert_of_notMem (by simp [emb, Fin.castSucc_ne_last]),
      Finset.card_map, add_comm]
  · rw [ite_eq_right (Fin.castSucc_ne_last j), lastCycleLength_insertLastPerm_castSucc,
      Equiv.Perm.fixedPointCount_def, Equiv.Perm.fixedPointCount_def]
    have hf : (insertLastPerm σ j.castSucc).fixedPointFinset =
        (σ.fixedPointFinset.erase j).map emb := by
      ext x; refine Fin.lastCases ?_ (fun i ↦ ?_) x
      · simp only [Equiv.Perm.mem_fixedPointFinset_iff, Finset.mem_map, emb,
          Function.Embedding.coeFn_mk, Fin.castSucc_ne_last, and_false, exists_false, iff_false]
        rw [← Equiv.Perm.cycleLength_eq_one_iff, ← lastCycleLength_def,
          lastCycleLength_insertLastPerm_castSucc]
        have := σ.cycleLength_pos j; omega
      · simp only [Equiv.Perm.mem_fixedPointFinset_iff, Finset.mem_map, Finset.mem_erase, emb,
          Function.Embedding.coeFn_mk, Fin.castSucc_inj, exists_eq_right,
          ← Equiv.Perm.cycleLength_eq_one_iff, cycleLength_insertLastPerm_castSucc]
        by_cases hsc : σ.SameCycle i j
        · rw [ite_eq_left hsc]; exact ⟨fun h ↦ by have := σ.cycleLength_pos i; omega,
            fun ⟨hne, h1⟩ ↦ absurd (hsc.eq_of_left ((Equiv.Perm.cycleLength_eq_one_iff σ i).mp h1))
              hne⟩
        · rw [ite_eq_right hsc]; exact ⟨fun h1 ↦ ⟨fun h ↦ hsc (h ▸ .rfl), h1⟩, fun h ↦ h.2⟩
    rw [hf, Finset.card_map]
    by_cases hj1 : σ.cycleLength j = 1
    · rw [ite_eq_left (by omega), Finset.card_erase_of_mem
        (Equiv.Perm.mem_fixedPointFinset_iff.mpr ((Equiv.Perm.cycleLength_eq_one_iff σ j).mp hj1))]
    · rw [ite_eq_right (by omega), Finset.erase_eq_of_notMem fun h ↦ hj1
        ((Equiv.Perm.cycleLength_eq_one_iff σ j).mpr (Equiv.Perm.mem_fixedPointFinset_iff.mp h))]

private lemma totalCycleCount_insertLastPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : Fin (n + 1)) :
    (insertLastPerm σ k).totalCycleCount =
      if k = Fin.last n then σ.totalCycleCount + 1 else σ.totalCycleCount := by
  have h2 := Equiv.Perm.sum_inv_cycleLength_rat_eq_totalCycleCount σ
  refine Fin.lastCases ?_ (fun j ↦ ?_) k
  · have h1 := Equiv.Perm.sum_inv_cycleLength_rat_eq_totalCycleCount (insertLastPerm σ (Fin.last n))
    rw [ite_eq_left rfl]; apply Nat.cast_injective (R := ℚ)
    rw [← h1, Nat.cast_add, Nat.cast_one, ← h2, Fin.sum_univ_castSucc, ← lastCycleLength_def,
      lastCycleLength_insertLastPerm_last, Nat.cast_one, inv_one]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [cycleLength_insertLastPerm_last_castSucc]
  · have h1 := Equiv.Perm.sum_inv_cycleLength_rat_eq_totalCycleCount (insertLastPerm σ j.castSucc)
    rw [ite_eq_right (Fin.castSucc_ne_last j)]; apply Nat.cast_injective (R := ℚ)
    rw [← h1, ← h2, Fin.sum_univ_castSucc, ← lastCycleLength_def,
      lastCycleLength_insertLastPerm_castSucc,
      ← Finset.sum_add_sum_compl (σ.cycleOrbit j)
        (fun i ↦ ((insertLastPerm σ j.castSucc).cycleLength i.castSucc : ℚ)⁻¹),
      ← Finset.sum_add_sum_compl (σ.cycleOrbit j) (fun i ↦ (σ.cycleLength i : ℚ)⁻¹)]
    have hcompl : ∑ i ∈ (σ.cycleOrbit j)ᶜ,
          ((insertLastPerm σ j.castSucc).cycleLength i.castSucc : ℚ)⁻¹ =
        ∑ i ∈ (σ.cycleOrbit j)ᶜ, (σ.cycleLength i : ℚ)⁻¹ :=
      Finset.sum_congr rfl fun i hi ↦ by
        rw [cycleLength_insertLastPerm_castSucc, ite_eq_right fun h ↦
          (Finset.mem_compl.mp hi) (Equiv.Perm.mem_cycleOrbit_iff.mpr h.symm)]
    have horb1 : ∑ i ∈ σ.cycleOrbit j,
          ((insertLastPerm σ j.castSucc).cycleLength i.castSucc : ℚ)⁻¹ =
        (σ.cycleLength j : ℚ) / ((σ.cycleLength j + 1 : ℕ) : ℚ) := by
      rw [Finset.sum_congr rfl fun i hi ↦ by
            have hsc : σ.SameCycle i j := (Equiv.Perm.mem_cycleOrbit_iff.mp hi).symm
            rw [cycleLength_insertLastPerm_castSucc, ite_eq_left hsc, hsc.cycleLength_eq],
          Finset.sum_const, Equiv.Perm.card_cycleOrbit, nsmul_eq_mul, div_eq_mul_inv]
    have horb2 : ∑ i ∈ σ.cycleOrbit j, (σ.cycleLength i : ℚ)⁻¹ = 1 := by
      rw [Finset.sum_congr rfl fun i hi ↦ by
            rw [← (Equiv.Perm.mem_cycleOrbit_iff.mp hi).cycleLength_eq],
          Finset.sum_const, Equiv.Perm.card_cycleOrbit, nsmul_eq_mul,
          mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (σ.cycleLength_pos j).ne')]
    rw [hcompl, horb1, horb2]; have : ((σ.cycleLength j + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    push_cast; field_simp; ring

/-- Section 3 identity (`main.tex` L481):
$c_{-1}(\pi) = c_{-1}(\omega_{n+1}(\pi)) + \mathbf{1}(R_{n+1}(\pi) = 2)$. -/
theorem nonFixedCycleCount_deleteLastPerm {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) :
    nonFixedCycleCount π =
      nonFixedCycleCount (deleteLastPerm π) + if lastCycleLength π = 2 then 1 else 0 := by
  have hins : ∀ (σ : Equiv.Perm (Fin n)) (k : Fin (n + 1)),
      nonFixedCycleCount (insertLastPerm σ k) =
        nonFixedCycleCount σ + if lastCycleLength (insertLastPerm σ k) = 2 then 1 else 0 := by
    intro σ k; rw [nonFixedCycleCount_def, nonFixedCycleCount_def, totalCycleCount_insertLastPerm,
      fixedPointCount_insertLastPerm]
    have hle : σ.fixedPointCount ≤ σ.totalCycleCount := by
      rw [Equiv.Perm.totalCycleCount_eq_card_cycleType_add_fixedPointCount]; omega
    refine Fin.lastCases ?_ (fun j ↦ ?_) k
    · rw [ite_eq_left rfl, ite_eq_left rfl, lastCycleLength_insertLastPerm_last]; simp
    · rw [ite_eq_right (Fin.castSucc_ne_last j), ite_eq_right (Fin.castSucc_ne_last j)]
      by_cases h2 : lastCycleLength (insertLastPerm σ j.castSucc) = 2
      · rw [ite_eq_left h2, ite_eq_left h2]
        have h1 : σ.cycleLength j = 1 := by
          rw [lastCycleLength_insertLastPerm_castSucc] at h2; omega
        have hfp : 1 ≤ σ.fixedPointCount := by
          rw [Equiv.Perm.fixedPointCount_def]
          exact Finset.card_pos.mpr ⟨j, Equiv.Perm.mem_fixedPointFinset_iff.mpr
            ((Equiv.Perm.cycleLength_eq_one_iff σ j).mp h1)⟩
        omega
      · rw [ite_eq_right h2, ite_eq_right h2, add_zero]
  simpa only [insertLastPerm_deleteLastPerm] using hins (deleteLastPerm π) (π⁻¹ (Fin.last n))

/-- Monotonicity of largest cycle length under cycle deletion: $L(\omega_{n+1}(\pi)) \le L(\pi)$. -/
theorem largestCycleLength_deleteLastPerm_le {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) :
    largestCycleLength (deleteLastPerm π) ≤ largestCycleLength π := by
  have hsup : ∀ {m : ℕ} (τ : Equiv.Perm (Fin m)),
      largestCycleLength τ = Finset.univ.sup (fun i : Fin m ↦ τ.cycleLength i) := fun τ ↦ by
    have hL := MagicSquare.largestComponentSize_forgetColors_eq_sup
      ((MagicSquare.equivPermPair _).symm (1, τ))
    simp only [MagicSquare.bluePerm_equivPermPair_symm, MagicSquare.redPerm_equivPermPair_symm,
      inv_one, mul_one] at hL
    rw [← hL, MagicSquare.largestComponentSize_def, largestCycleLength_def]
    congr 1; ext k; simp only [Set.mem_ofPred_eq,
      MagicSquare.componentCount_forgetColors_eq_permCycleCount,
      MagicSquare.bluePerm_equivPermPair_symm, MagicSquare.redPerm_equivPermPair_symm,
      inv_one, mul_one, permCycleCount_def]
  rw [hsup, hsup, Finset.sup_le_iff]; intro i _
  have hle : (deleteLastPerm π).cycleLength i ≤ π.cycleLength i.castSucc := by
    conv_rhs => rw [← insertLastPerm_deleteLastPerm π]
    refine Fin.lastCases (by rw [cycleLength_insertLastPerm_last_castSucc]) (fun j ↦ ?_)
      (π⁻¹ (Fin.last n))
    rw [cycleLength_insertLastPerm_castSucc]; split_ifs <;> omega
  exact hle.trans (Finset.le_sup (f := fun x : Fin (n + 1) ↦ π.cycleLength x)
    (Finset.mem_univ i.castSucc))

private lemma card_filter_cycleLength_eq {n : ℕ} (σ : Equiv.Perm (Fin n)) {m : ℕ} (hm : 1 ≤ m) :
    #(Finset.univ.filter fun j : Fin n ↦ σ.cycleLength j = m) = m * permCycleCount σ m := by
  rcases eq_or_ne m 1 with rfl | hm1
  · rw [one_mul, permCycleCount_one, Equiv.Perm.fixedPointCount_def]; congr 1; ext j
    simp [Equiv.Perm.mem_fixedPointFinset_iff, Equiv.Perm.cycleLength_eq_one_iff]
  · rw [permCycleCount_of_two_le σ (by omega)]
    let S := Finset.univ.filter fun j : Fin n ↦ σ.cycleLength j = m
    let T := σ.cycleFactorsFinset.filter fun c ↦ #c.support = m
    have hmem : ∀ j ∈ S, σ.cycleOf j ∈ T := fun j hj ↦ by
      have hlen : σ.cycleLength j = m := (Finset.mem_filter.mp hj).2
      have hjσ : σ j ≠ j := fun hf ↦ by
        have := (Equiv.Perm.cycleLength_eq_one_iff σ j).mpr hf; omega
      refine Finset.mem_filter.mpr ⟨Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr
        (Equiv.Perm.mem_support.mpr hjσ), ?_⟩
      have hsupp : (σ.cycleOf j).support = σ.cycleOrbit j := by
        ext y; rw [Equiv.Perm.mem_support_cycleOf_iff' hjσ, Equiv.Perm.mem_cycleOrbit_iff]
      rw [hsupp, Equiv.Perm.card_cycleOrbit, hlen]
    have hfib := Finset.card_eq_sum_card_fiberwise (f := σ.cycleOf) (s := S) (t := T) hmem
    have hcard : ∀ c ∈ T, #(S.filter fun j ↦ σ.cycleOf j = c) = m := fun c hc ↦ by
      obtain ⟨hcf, hcm⟩ := Finset.mem_filter.mp hc
      have heq : S.filter (fun j ↦ σ.cycleOf j = c) = c.support := by
        ext j; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun ⟨hlen, hcyc⟩ ↦ ?_, fun hj ↦ ?_⟩
        · rw [← hcyc, Equiv.Perm.mem_support_cycleOf_iff]
          exact ⟨Equiv.Perm.SameCycle.rfl, Equiv.Perm.mem_support.mpr fun hf ↦ by
            have := (Equiv.Perm.cycleLength_eq_one_iff σ j).mpr hf; omega⟩
        · have hcyc := (Equiv.Perm.cycle_is_cycleOf hj hcf).symm
          have hjσ := Equiv.Perm.mem_support.mp
            (Equiv.Perm.mem_cycleFactorsFinset_support_le hcf hj)
          have hsupp : c.support = σ.cycleOrbit j := by
            ext y
            rw [← hcyc, Equiv.Perm.mem_support_cycleOf_iff' hjσ, Equiv.Perm.mem_cycleOrbit_iff]
          exact ⟨by rw [← Equiv.Perm.card_cycleOrbit, ← hsupp, hcm], hcyc⟩
      rw [heq, hcm]
    rw [hfib, Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul, mul_comm]; congr 1
    rw [Equiv.Perm.CycleType.count_def, Fintype.card_subtype]
    exact Finset.card_bij (fun c hc ↦ ⟨c, (Finset.mem_filter.mp hc).1⟩)
      (fun _ hc ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hc).2⟩)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun c hc ↦ ⟨c.1, Finset.mem_filter.mpr ⟨c.2, (Finset.mem_filter.mp hc).2⟩, rfl⟩)

/-- Joint fiber cardinality (`main.tex` L483–485): for $\sigma \in \mathscr{S}_n$ and $r \ge 1$,
$\#\{\pi \in \mathscr{S}_{n+1} : \omega_{n+1}(\pi) = \sigma,\, R_{n+1}(\pi) = r\}
  = \mathbf{1}_{r = 1} + (r - 1) c_{r - 1}(\sigma) \mathbf{1}_{r > 1}$. -/
theorem card_fiber_deleteLastPerm_lastCycleLength {n : ℕ} (σ : Equiv.Perm (Fin n)) {r : ℕ}
    (hr : 1 ≤ r) :
    #(Finset.univ.filter fun π : Equiv.Perm (Fin (n + 1)) ↦
        deleteLastPerm π = σ ∧ lastCycleLength π = r) =
      if r = 1 then 1 else (r - 1) * permCycleCount σ (r - 1) := by
  have hbij : #(Finset.univ.filter fun π : Equiv.Perm (Fin (n + 1)) ↦
        deleteLastPerm π = σ ∧ lastCycleLength π = r) =
      #(Finset.univ.filter fun k : Fin (n + 1) ↦ lastCycleLength (insertLastPerm σ k) = r) :=
    Finset.card_bij (fun π _ ↦ π⁻¹ (Fin.last n))
      (fun π hπ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        obtain ⟨hd, hl⟩ := (Finset.mem_filter.mp hπ).2; rwa [← hd, insertLastPerm_deleteLastPerm]⟩)
      (fun π₁ h₁ π₂ h₂ heq ↦ by
        rw [← insertLastPerm_deleteLastPerm π₁, ← insertLastPerm_deleteLastPerm π₂,
          (Finset.mem_filter.mp h₁).2.1, (Finset.mem_filter.mp h₂).2.1, heq])
      (fun k hk ↦ ⟨insertLastPerm σ k, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, deleteLastPerm_insertLastPerm σ k, (Finset.mem_filter.mp hk).2⟩,
        congrArg Prod.snd (permSuccEquiv.right_inv (σ, k))⟩)
  rw [hbij]; rcases eq_or_ne r 1 with rfl | hr1
  · rw [ite_eq_left rfl]
    have hset : (Finset.univ.filter fun k : Fin (n + 1) ↦
          lastCycleLength (insertLastPerm σ k) = 1) = {Fin.last n} := by
      ext k; refine Fin.lastCases (by simp [lastCycleLength_insertLastPerm_last]) (fun j ↦ ?_) k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.castSucc_ne_last, iff_false, lastCycleLength_insertLastPerm_castSucc]
      have := σ.cycleLength_pos j; omega
    rw [hset, Finset.card_singleton]
  · rw [ite_eq_right hr1, ← card_filter_cycleLength_eq σ (by omega : 1 ≤ r - 1)]
    refine Finset.card_bij (fun k hk ↦ k.castPred fun hl ↦ hr1 (by
        have h := (Finset.mem_filter.mp hk).2; rw [hl, lastCycleLength_insertLastPerm_last] at h
        exact h.symm))
      (fun k hk ↦ by
        have hl := (Finset.mem_filter.mp hk).2
        have hne : k ≠ Fin.last n := fun h ↦ hr1 (by
          rw [h, lastCycleLength_insertLastPerm_last] at hl; exact hl.symm)
        rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
        rw [← Fin.castSucc_castPred k hne, lastCycleLength_insertLastPerm_castSucc] at hl; omega)
      (fun k₁ _ k₂ _ h ↦ by
        have := congrArg Fin.castSucc h; rwa [Fin.castSucc_castPred, Fin.castSucc_castPred] at this)
      (fun j hj ↦ ⟨j.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [lastCycleLength_insertLastPerm_castSucc, (Finset.mem_filter.mp hj).2]; omega⟩,
        Fin.castPred_castSucc⟩)

/-- Specialization of `card_fiber_deleteLastPerm_lastCycleLength` to $r = 2$:
$\#\{\pi \in \mathscr{S}_{n+1} : \omega_{n+1}(\pi) = \sigma,\, R_{n+1}(\pi) = 2\} = c_1(\sigma)$. -/
theorem card_fiber_deleteLastPerm_lastCycleLength_two {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    #(Finset.univ.filter fun π : Equiv.Perm (Fin (n + 1)) ↦
        deleteLastPerm π = σ ∧ lastCycleLength π = 2) = permCycleCount σ 1 := by
  simpa using card_fiber_deleteLastPerm_lastCycleLength σ (r := 2) (by decide)

end CycleDeletion

/-! ### 2. Exact Difference Identities for $\beta_n$ and $\upsilon_{n, m}$ -/

section DifferenceIdentities

/-- Normalized count $\beta_n := H(n, 2) / (n!)^2$. -/
noncomputable def magicSquareBeta (n : ℕ) : ℝ :=
  (MagicSquare.magicSquareCount n 2 : ℝ) / ((n ! : ℝ) ^ 2)

/-- Definitional unfolding of `magicSquareBeta`. -/
theorem magicSquareBeta_def (n : ℕ) :
    magicSquareBeta n = (MagicSquare.magicSquareCount n 2 : ℝ) / ((n ! : ℝ) ^ 2) := rfl

/-- Base value $\beta_0 = 1$. -/
@[simp]
theorem magicSquareBeta_zero : magicSquareBeta 0 = 1 := by
  rw [magicSquareBeta_def, MagicSquare.magicSquareCount_zero_dim]; norm_num

/-- Integral representation $\beta_n = \mathbb{E}[2^{-c_{-1}(\Pi_n)}]$ from `\label{resimport}`. -/
theorem magicSquareBeta_eq_integral (n : ℕ) :
    magicSquareBeta n =
      ∫ π, (2 : ℝ) ^ (-(nonFixedCycleCount π : ℝ)) ∂Equiv.Perm.uniformMeasure (Fin n) := by
  rw [magicSquareBeta_def, MagicSquare.magicSquareCount_two_div_sq_factorial_eq_integral n]
  refine integral_congr_ae (Eventually.of_forall fun π ↦ ?_); dsimp only
  have hle : π.fixedPointCount ≤ π.totalCycleCount := by
    rw [Equiv.Perm.totalCycleCount_eq_card_cycleType_add_fixedPointCount]; omega
  rw [nonFixedCycleCount_def, ← Real.rpow_intCast, Nat.cast_sub hle]; congr 1; push_cast; ring

/-- Weighted $m$-th moment $\upsilon_{n, m} := \mathbb{E}[L(\Pi_n)^m 2^{-c_{-1}(\Pi_n)}]$. -/
noncomputable def weightedLargestCycleMoment (n m : ℕ) : ℝ :=
  ∫ π, ((largestCycleLength π : ℝ) ^ m) * (2 : ℝ) ^ (-(nonFixedCycleCount π : ℝ))
    ∂Equiv.Perm.uniformMeasure (Fin n)

/-- Definitional unfolding of `weightedLargestCycleMoment`. -/
theorem weightedLargestCycleMoment_def (n m : ℕ) :
    weightedLargestCycleMoment n m =
      ∫ π, ((largestCycleLength π : ℝ) ^ m) * (2 : ℝ) ^ (-(nonFixedCycleCount π : ℝ))
        ∂Equiv.Perm.uniformMeasure (Fin n) := rfl

private lemma integral_indicator_lastCycleLength_two {n : ℕ} (f : Equiv.Perm (Fin n) → ℝ) :
    ∫ π, (if lastCycleLength π = 2 then f (deleteLastPerm π) else 0)
        ∂Equiv.Perm.uniformMeasure (Fin (n + 1)) =
      ((n + 1 : ℝ)⁻¹) *
        ∫ σ, f σ * (permCycleCount σ 1 : ℝ) ∂Equiv.Perm.uniformMeasure (Fin n) := by
  rw [Equiv.Perm.integral_uniformMeasure, Equiv.Perm.integral_uniformMeasure, Fintype.card_fin,
    Fintype.card_fin, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv (n + 1 : ℝ) (n ! : ℝ),
    show (n + 1 : ℝ) * (n ! : ℝ) = ((n + 1)! : ℝ) by rw [Nat.factorial_succ]; push_cast; ring]
  congr 1
  rw [← Finset.sum_fiberwise_of_maps_to (g := deleteLastPerm)
    (t := (Finset.univ : Finset (Equiv.Perm (Fin n)))) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_congr rfl fun π hπ ↦ by rw [(Finset.mem_filter.mp (Finset.mem_filter.mp hπ).1).2],
    Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 2; rw [Finset.filter_filter, card_fiber_deleteLastPerm_lastCycleLength_two σ]

/-- Exact difference identity (`main.tex` L488–490):
$(n + 1)\beta_{n+1} - n\beta_n = \mathbb{E}[2^{-c_{-1}(\Pi_n)} (1 - c_1(\Pi_n) / 2)]$. -/
theorem mul_magicSquareBeta_sub_eq_integral (n : ℕ) :
    ((n + 1 : ℝ) * magicSquareBeta (n + 1) - (n : ℝ) * magicSquareBeta n) =
      ∫ π, (2 : ℝ) ^ (-(nonFixedCycleCount π : ℝ)) * (1 - (permCycleCount π 1 : ℝ) / 2)
        ∂Equiv.Perm.uniformMeasure (Fin n) := by
  rw [magicSquareBeta_eq_integral (n + 1), magicSquareBeta_eq_integral n]
  have hpush : ∫ π, (2 : ℝ) ^ (-(nonFixedCycleCount (deleteLastPerm π) : ℝ))
        ∂Equiv.Perm.uniformMeasure (Fin (n + 1)) =
      ∫ σ, (2 : ℝ) ^ (-(nonFixedCycleCount σ : ℝ)) ∂Equiv.Perm.uniformMeasure (Fin n) := by
    rw [← map_deleteLastPerm_uniformMeasure n,
      integral_map (measurable_of_perm _).aemeasurable AEStronglyMeasurable.of_discrete]
  have hdiff : ∀ π : Equiv.Perm (Fin (n + 1)),
      (2 : ℝ) ^ (-(nonFixedCycleCount π : ℝ)) -
        (2 : ℝ) ^ (-(nonFixedCycleCount (deleteLastPerm π) : ℝ)) =
      -(1 / 2 : ℝ) * (if lastCycleLength π = 2 then
          (2 : ℝ) ^ (-(nonFixedCycleCount (deleteLastPerm π) : ℝ)) else 0) := fun π ↦ by
    rw [nonFixedCycleCount_deleteLastPerm π]
    split_ifs with h2
    · rw [Nat.cast_add, Nat.cast_one, neg_add, Real.rpow_add two_pos, Real.rpow_neg_one]; ring
    · simp
  have hint_diff :
      ∫ π, (2 : ℝ) ^ (-(nonFixedCycleCount π : ℝ)) ∂Equiv.Perm.uniformMeasure (Fin (n + 1)) -
        ∫ σ, (2 : ℝ) ^ (-(nonFixedCycleCount σ : ℝ)) ∂Equiv.Perm.uniformMeasure (Fin n) =
      -(1 / 2 : ℝ) * ((n + 1 : ℝ)⁻¹ *
        ∫ σ, (2 : ℝ) ^ (-(nonFixedCycleCount σ : ℝ)) * (permCycleCount σ 1 : ℝ)
          ∂Equiv.Perm.uniformMeasure (Fin n)) := by
    rw [← hpush, ← integral_sub (Equiv.Perm.integrable_uniformMeasure _)
      (Equiv.Perm.integrable_uniformMeasure _)]
    simp_rw [hdiff, integral_const_mul,
      integral_indicator_lastCycleLength_two (fun σ ↦ (2 : ℝ) ^ (-(nonFixedCycleCount σ : ℝ)))]
  have hsplit : ∫ σ, (2 : ℝ) ^ (-(nonFixedCycleCount σ : ℝ)) * (1 - (permCycleCount σ 1 : ℝ) / 2)
        ∂Equiv.Perm.uniformMeasure (Fin n) =
      ∫ σ, (2 : ℝ) ^ (-(nonFixedCycleCount σ : ℝ)) ∂Equiv.Perm.uniformMeasure (Fin n) -
        (1 / 2 : ℝ) * ∫ σ, (2 : ℝ) ^ (-(nonFixedCycleCount σ : ℝ)) * (permCycleCount σ 1 : ℝ)
          ∂Equiv.Perm.uniformMeasure (Fin n) := by
    rw [← integral_const_mul, ← integral_sub (Equiv.Perm.integrable_uniformMeasure _)
      (Equiv.Perm.integrable_uniformMeasure _)]
    exact integral_congr_ae (Eventually.of_forall fun σ ↦ by ring)
  rw [hsplit]; have hmul := congrArg (fun x : ℝ ↦ (n + 1 : ℝ) * x) hint_diff
  field_simp [(by positivity : (n + 1 : ℝ) ≠ 0)] at hmul ⊢; linarith

/-- One-sided difference inequality (`main.tex` L584–588) for `weightedLargestCycleMoment`:
for $m \ge 1$ and $n \in \mathbb{N}$,
$\upsilon_{n+1, m} - \upsilon_{n, m} \ge
  -\frac{(n + 1)^{m - 1}}{2} \mathbb{E}[2^{-c_{-1}(\Pi_n)} c_1(\Pi_n)]$. -/
theorem weightedLargestCycleMoment_sub_ge {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    weightedLargestCycleMoment (n + 1) m - weightedLargestCycleMoment n m ≥
      -(((n + 1 : ℝ) ^ (m - 1)) / 2) *
        ∫ π, (2 : ℝ) ^ (-(nonFixedCycleCount π : ℝ)) * (permCycleCount π 1 : ℝ)
          ∂Equiv.Perm.uniformMeasure (Fin n) := by
  rw [weightedLargestCycleMoment_def, weightedLargestCycleMoment_def]
  have hpush : ∫ π, ((largestCycleLength (deleteLastPerm π) : ℝ) ^ m) *
          (2 : ℝ) ^ (-(nonFixedCycleCount (deleteLastPerm π) : ℝ))
        ∂Equiv.Perm.uniformMeasure (Fin (n + 1)) =
      ∫ σ, ((largestCycleLength σ : ℝ) ^ m) * (2 : ℝ) ^ (-(nonFixedCycleCount σ : ℝ))
        ∂Equiv.Perm.uniformMeasure (Fin n) := by
    rw [← map_deleteLastPerm_uniformMeasure n,
      integral_map (measurable_of_perm _).aemeasurable AEStronglyMeasurable.of_discrete]
  rw [← hpush, ← integral_sub (Equiv.Perm.integrable_uniformMeasure _)
    (Equiv.Perm.integrable_uniformMeasure _)]
  have hpt : ∀ π : Equiv.Perm (Fin (n + 1)),
      -(1 / 2 : ℝ) * (if lastCycleLength π = 2 then
          ((largestCycleLength (deleteLastPerm π) : ℝ) ^ m) *
            (2 : ℝ) ^ (-(nonFixedCycleCount (deleteLastPerm π) : ℝ)) else 0) ≤
        ((largestCycleLength π : ℝ) ^ m) * (2 : ℝ) ^ (-(nonFixedCycleCount π : ℝ)) -
          ((largestCycleLength (deleteLastPerm π) : ℝ) ^ m) *
            (2 : ℝ) ^ (-(nonFixedCycleCount (deleteLastPerm π) : ℝ)) := fun π ↦ by
    have hL := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) _)
      (Nat.cast_le.mpr (largestCycleLength_deleteLastPerm_le π)) m
    have h1 : ((largestCycleLength (deleteLastPerm π) : ℝ) ^ m) *
          ((2 : ℝ) ^ (-(nonFixedCycleCount π : ℝ)) -
            (2 : ℝ) ^ (-(nonFixedCycleCount (deleteLastPerm π) : ℝ))) ≤
        ((largestCycleLength π : ℝ) ^ m) * (2 : ℝ) ^ (-(nonFixedCycleCount π : ℝ)) -
          ((largestCycleLength (deleteLastPerm π) : ℝ) ^ m) *
            (2 : ℝ) ^ (-(nonFixedCycleCount (deleteLastPerm π) : ℝ)) := by
      rw [mul_sub]; exact sub_le_sub_right
        (mul_le_mul_of_nonneg_right hL (Real.rpow_pos_of_pos two_pos _).le) _
    refine le_trans ?_ h1; rw [nonFixedCycleCount_deleteLastPerm π]
    split_ifs with h2
    · rw [Nat.cast_add, Nat.cast_one, neg_add, Real.rpow_add two_pos, Real.rpow_neg_one]; linarith
    · simp
  have h1 := integral_mono (Equiv.Perm.integrable_uniformMeasure _)
    (Equiv.Perm.integrable_uniformMeasure _) hpt
  rw [integral_const_mul, integral_indicator_lastCycleLength_two (fun σ ↦
      ((largestCycleLength σ : ℝ) ^ m) * (2 : ℝ) ^ (-(nonFixedCycleCount σ : ℝ)))] at h1
  refine le_trans ?_ h1
  have h2 : ∫ σ, ((largestCycleLength σ : ℝ) ^ m) *
          (2 : ℝ) ^ (-(nonFixedCycleCount σ : ℝ)) * (permCycleCount σ 1 : ℝ)
        ∂Equiv.Perm.uniformMeasure (Fin n) ≤
      ((n + 1 : ℝ) ^ m) * ∫ σ, (2 : ℝ) ^ (-(nonFixedCycleCount σ : ℝ)) * (permCycleCount σ 1 : ℝ)
        ∂Equiv.Perm.uniformMeasure (Fin n) := by
    rw [← integral_const_mul]
    exact integral_mono (Equiv.Perm.integrable_uniformMeasure _)
      (Equiv.Perm.integrable_uniformMeasure _) fun σ ↦ by
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) _) ?_ m)
          (mul_nonneg (Real.rpow_pos_of_pos two_pos _).le (Nat.cast_nonneg _))
        have : (largestCycleLength σ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (largestCycleLength_le σ)
        linarith
  have hpow : ((n + 1 : ℝ) ^ m) * (n + 1 : ℝ)⁻¹ = (n + 1 : ℝ) ^ (m - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ]
    rw [mul_inv_cancel_right₀ (by positivity)]
  calc -(((n + 1 : ℝ) ^ (m - 1)) / 2) * _
    _ = -(1 / 2 : ℝ) * ((n + 1 : ℝ)⁻¹ * (((n + 1 : ℝ) ^ m) * _)) := by rw [← hpow]; ring
    _ ≤ -(1 / 2 : ℝ) * ((n + 1 : ℝ)⁻¹ * _) := mul_le_mul_of_nonpos_left
        (mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr (by positivity))) (by norm_num)

end DifferenceIdentities

/-! ### 3. Generating Functions, Central-Binomial Identities, and Bounds -/

section CentralBinomialBounds

private noncomputable def centralBinomSeries : PowerSeries ℝ :=
  PowerSeries.mk Real.centralBinomHalf

private lemma centralBinomHalf_eq_rpow_choose (m : ℕ) :
    Real.centralBinomHalf m = (2 : ℝ) ^ (-(2 * m : ℝ)) * (Nat.choose (2 * m) m : ℝ) := by
  rw [Real.centralBinomHalf_def, Nat.centralBinom_eq_two_mul_choose,
    show (-(2 * m : ℝ)) = -((2 * m : ℕ) : ℝ) by push_cast; rfl,
    Real.rpow_neg two_pos.le, Real.rpow_natCast, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num,
    div_eq_inv_mul]

private lemma centralBinomHalf_le_inv_sqrt_succ (m : ℕ) :
    Real.centralBinomHalf m ≤ 1 / Real.sqrt (m + 1 : ℝ) := by
  cases m with
  | zero => simp
  | succ k =>
    rw [Real.centralBinomHalf_def, Nat.centralBinom_eq_two_mul_choose]
    have h1 : (((2 * (k + 1)).choose (k + 1) : ℝ) / (4 : ℝ) ^ (k + 1)) ≤
        1 / Real.sqrt (Real.pi * ((k + 1 : ℕ) : ℝ)) := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (4 : ℝ) ^ (k + 1))]
      simpa [div_eq_mul_inv, mul_comm] using
        Nat.two_mul_choose_le_four_pow_div_sqrt_pi_mul (Nat.succ_pos k)
    refine h1.trans (one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity))
      (Real.sqrt_le_sqrt ?_))
    have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
    have hk : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    push_cast at hk ⊢; nlinarith

private lemma exp_half_log_eq_centralBinomSeries :
    (PowerSeries.exp ℝ).subst
        (PowerSeries.mk fun n ↦ if 1 ≤ n then (1 / (2 * (n : ℝ))) else 0) =
      centralBinomSeries := by
  let g : PowerSeries ℝ := PowerSeries.mk fun n ↦ if 1 ≤ n then (1 / (2 * (n : ℝ))) else 0
  have hg0 : PowerSeries.constantCoeff g = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk]; simp
  have h2g : g + g = PowerSeries.mk fun n ↦ if 1 ≤ n then (1 / (n : ℝ)) else 0 := by
    ext n; rw [map_add, PowerSeries.coeff_mk, PowerSeries.coeff_mk]; split_ifs <;> ring
  have hsq_exp : ((PowerSeries.exp ℝ).subst g) ^ 2 = PowerSeries.mk (fun _ ↦ (1 : ℝ)) := by
    rw [sq, ← exp_subst_add_zero hg0 hg0, h2g]
    have h1 := permCycleIndexSeries_eq_exp_subst ℝ (fun _ ↦ (1 : ℝ))
    rw [permCycleIndexSeries_const_one] at h1
    simpa only [map_div₀, map_one, map_natCast, mul_one] using h1.symm
  have hsq_cb : centralBinomSeries ^ 2 = PowerSeries.mk (fun _ ↦ (1 : ℝ)) := by
    ext m; rw [sq, PowerSeries.coeff_mul, PowerSeries.coeff_mk,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j ↦ PowerSeries.coeff i centralBinomSeries * PowerSeries.coeff j centralBinomSeries)]
    simpa [centralBinomSeries] using Real.sum_range_centralBinomHalf_mul m
  have h0_exp : PowerSeries.coeff 0 ((PowerSeries.exp ℝ).subst g) = 1 := by
    rw [PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' hg0)]
    have ht : ∀ d, PowerSeries.coeff d (PowerSeries.exp ℝ) • PowerSeries.coeff 0 (g ^ d) =
        if d = 0 then (1 : ℝ) else 0 := fun d ↦ by
      cases d with
      | zero => simp
      | succ k =>
        rw [pow_succ, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
        simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, hg0]
    simp_rw [ht]; rw [finsum_eq_single _ 0 (fun d hd ↦ ite_eq_right hd), ite_eq_left rfl]
  have h0_cb : PowerSeries.coeff 0 centralBinomSeries = 1 := by simp [centralBinomSeries]
  ext m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero => rw [h0_exp, h0_cb]
    | succ k =>
      have hd := congrArg (PowerSeries.coeff (k + 1)) (hsq_exp.trans hsq_cb.symm)
      rw [sq, sq, PowerSeries.coeff_mul, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
          PowerSeries.coeff i ((PowerSeries.exp ℝ).subst g) *
            PowerSeries.coeff j ((PowerSeries.exp ℝ).subst g)),
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
          PowerSeries.coeff i centralBinomSeries * PowerSeries.coeff j centralBinomSeries),
        Finset.sum_range_succ, Finset.sum_range_succ', Finset.sum_range_succ,
        Finset.sum_range_succ', Nat.sub_self, Nat.sub_zero, h0_exp, h0_cb] at hd
      have hmid : ∑ i ∈ Finset.range k,
            PowerSeries.coeff (i + 1) ((PowerSeries.exp ℝ).subst g) *
              PowerSeries.coeff (k + 1 - (i + 1)) ((PowerSeries.exp ℝ).subst g) =
          ∑ i ∈ Finset.range k,
            PowerSeries.coeff (i + 1) centralBinomSeries *
              PowerSeries.coeff (k + 1 - (i + 1)) centralBinomSeries :=
        Finset.sum_congr rfl fun i hi ↦ by
          have := Finset.mem_range.mp hi
          rw [ih (i + 1) (by omega), ih (k + 1 - (i + 1)) (by omega)]
      linarith

private lemma integral_pow_permCycleCount_one_eq_sum (t : ℝ) (n : ℕ) :
    ∫ π, t ^ permCycleCount π 1 * (2 : ℝ) ^ (-(nonFixedCycleCount π : ℝ))
        ∂Equiv.Perm.uniformMeasure (Fin n) =
      ∑ k ∈ Finset.range (n + 1),
        ((t - 1 / 2) ^ k / (k ! : ℝ)) * Real.centralBinomHalf (n - k) := by
  let wt : ℕ → ℝ := fun i ↦ if i = 1 then t else 1 / 2
  have hlhs : ∫ π, t ^ permCycleCount π 1 * (2 : ℝ) ^ (-(nonFixedCycleCount π : ℝ))
        ∂Equiv.Perm.uniformMeasure (Fin n) =
      PowerSeries.coeff n (permCycleIndexSeries ℝ wt) := by
    rw [Equiv.Perm.integral_uniformMeasure, Fintype.card_fin, smul_eq_mul,
      coeff_permCycleIndexSeries, map_div₀, map_one, map_natCast, one_div]
    congr 1; refine Finset.sum_congr rfl fun π _ ↦ ?_
    cases n with
    | zero => rw [Subsingleton.elim π 1, nonFixedCycleCount_def]; simp
    | succ m =>
      have hmem1 : (1 : ℕ) ∈ Finset.Icc 1 (m + 1) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
      have herase : (Finset.Icc 1 (m + 1)).erase 1 = Finset.Icc 2 (m + 1) := by
        ext i; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
      rw [← Finset.mul_prod_erase _ _ hmem1, herase, show wt 1 = t by simp [wt]]
      congr 1
      have hprod : ∏ i ∈ Finset.Icc 2 (m + 1), wt i ^ permCycleCount π i =
          ∏ i ∈ Finset.Icc 2 (m + 1), (1 / 2 : ℝ) ^ permCycleCount π i :=
        Finset.prod_congr rfl fun i hi ↦ by
          have hi1 : i ≠ 1 := by have := (Finset.mem_Icc.mp hi).1; omega
          simp [wt, hi1]
      rw [hprod, Finset.prod_pow_eq_pow_sum, ← nonFixedCycleCount_eq_sum π, one_div, inv_pow,
        ← Real.rpow_natCast, Real.rpow_neg two_pos.le]
  let g1 : PowerSeries ℝ := PowerSeries.C (t - 1 / 2) * PowerSeries.X
  let g2 : PowerSeries ℝ := PowerSeries.mk fun m ↦ if 1 ≤ m then (1 / (2 * (m : ℝ))) else 0
  have hg1 : PowerSeries.constantCoeff g1 = 0 := by simp [g1]
  have hg2 : PowerSeries.constantCoeff g2 = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk]; simp
  have hg1_c : ∀ m, PowerSeries.coeff m g1 = if m = 1 then t - 1 / 2 else 0 := fun m ↦ by
    rw [show g1 = PowerSeries.C (t - 1 / 2) * PowerSeries.X ^ 1 by simp [g1],
      PowerSeries.coeff_C_mul_X_pow]
  have hsum_g :
      (PowerSeries.mk fun m ↦ if 1 ≤ m then algebraMap ℚ ℝ (1 / (m : ℚ)) * wt m else 0) =
      g1 + g2 := by
    ext m; rw [map_add, PowerSeries.coeff_mk, PowerSeries.coeff_mk, hg1_c]
    simp only [map_div₀, map_one, map_natCast, wt]
    cases m with
    | zero => simp
    | succ k =>
      cases k with
      | zero => norm_num
      | succ j =>
        have h1 : (j + 1 + 1 : ℕ) ≠ 1 := by omega
        have h2 : 1 ≤ j + 1 + 1 := by omega
        rw [ite_eq_left h2, ite_eq_right h1, ite_eq_right h1, ite_eq_left h2, zero_add]
        push_cast; field_simp
  have hps : permCycleIndexSeries ℝ wt = (PowerSeries.exp ℝ).subst g1 * centralBinomSeries := by
    rw [permCycleIndexSeries_eq_exp_subst, hsum_g, exp_subst_add_zero hg1 hg2,
      exp_half_log_eq_centralBinomSeries]
  have hc1 : ∀ k : ℕ, PowerSeries.coeff k ((PowerSeries.exp ℝ).subst g1) =
      (t - 1 / 2) ^ k / (k ! : ℝ) := fun k ↦ by
    have hresc : (PowerSeries.exp ℝ).subst g1 =
        PowerSeries.rescale (t - 1 / 2) (PowerSeries.exp ℝ) := by
      rw [PowerSeries.rescale_eq_subst, PowerSeries.smul_eq_C_mul]
    rw [hresc, PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
    simp [div_eq_mul_inv, mul_comm]
  rw [hlhs, hps, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ PowerSeries.coeff i ((PowerSeries.exp ℝ).subst g1) *
      PowerSeries.coeff j centralBinomSeries)]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [hc1 k, centralBinomSeries, PowerSeries.coeff_mk]

private lemma integral_permCycleCount_one_mul_pow_eq_sum (t : ℝ) (n : ℕ) :
    ∫ π, (permCycleCount π 1 : ℝ) * t ^ (permCycleCount π 1 - 1) *
        (2 : ℝ) ^ (-(nonFixedCycleCount π : ℝ)) ∂Equiv.Perm.uniformMeasure (Fin n) =
      ∑ k ∈ Finset.Icc 1 n,
        ((t - 1 / 2) ^ (k - 1) / ((k - 1)! : ℝ)) * Real.centralBinomHalf (n - k) := by
  have hfun : (fun s : ℝ ↦ ∫ π, s ^ permCycleCount π 1 * (2 : ℝ) ^ (-(nonFixedCycleCount π : ℝ))
        ∂Equiv.Perm.uniformMeasure (Fin n)) =
      fun s : ℝ ↦ ∑ k ∈ Finset.range (n + 1),
        ((s - 1 / 2) ^ k / (k ! : ℝ)) * Real.centralBinomHalf (n - k) :=
    funext fun s ↦ integral_pow_permCycleCount_one_eq_sum s n
  have hdl : HasDerivAt
      (fun s : ℝ ↦ ∫ π, s ^ permCycleCount π 1 * (2 : ℝ) ^ (-(nonFixedCycleCount π : ℝ))
        ∂Equiv.Perm.uniformMeasure (Fin n))
      (∫ π, (permCycleCount π 1 : ℝ) * t ^ (permCycleCount π 1 - 1) *
        (2 : ℝ) ^ (-(nonFixedCycleCount π : ℝ)) ∂Equiv.Perm.uniformMeasure (Fin n)) t := by
    simp_rw [Equiv.Perm.integral_uniformMeasure, Fintype.card_fin, smul_eq_mul]
    exact (HasDerivAt.fun_sum fun π _ ↦ (hasDerivAt_pow (permCycleCount π 1) t).mul_const _)
      |>.const_mul _
  have hdr : HasDerivAt
      (fun s : ℝ ↦ ∑ k ∈ Finset.range (n + 1),
        ((s - 1 / 2) ^ k / (k ! : ℝ)) * Real.centralBinomHalf (n - k))
      (∑ k ∈ Finset.Icc 1 n,
        ((t - 1 / 2) ^ (k - 1) / ((k - 1)! : ℝ)) * Real.centralBinomHalf (n - k)) t := by
    refine (HasDerivAt.fun_sum (u := Finset.range (n + 1)) fun k _ ↦
      ((((hasDerivAt_id t).sub_const (1 / 2 : ℝ)).pow k).div_const (k ! : ℝ)).mul_const
        (Real.centralBinomHalf (n - k))).congr_deriv ?_
    rw [Finset.sum_range_succ']; simp only [Nat.cast_zero, zero_mul, zero_div, add_zero]
    refine Finset.sum_bij (fun k _ ↦ k + 1)
      (fun k hk ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun k hk ↦ ⟨k - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega),
        by have := Finset.mem_Icc.mp hk; omega⟩) (fun k _ ↦ ?_)
    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]; dsimp only [id]; field_simp [hk1]
  rw [hfun] at hdl; exact hdl.unique hdr

/-- Generating function (`main.tex` L494): for $|x| < 1$ and $t \in \mathbb{R}$,
$\sum_{n \ge 0} \mathbb{E}[t^{c_1(\Pi_n)} 2^{-c_{-1}(\Pi_n)}] x^n =
  e^{(t - 1/2) x} (1 - x)^{-1/2}$. -/
theorem hasSum_integral_pow_permCycleCount_one (t : ℝ) {x : ℝ} (hx : |x| < 1) :
    HasSum
      (fun n : ℕ ↦ (∫ π, t ^ permCycleCount π 1 * (2 : ℝ) ^ (-(nonFixedCycleCount π : ℝ))
          ∂Equiv.Perm.uniformMeasure (Fin n)) * x ^ n)
      (Real.exp ((t - 1 / 2) * x) * (1 - x) ^ (-(1 / 2 : ℝ))) := by
  let f (k : ℕ) : ℝ := ((t - 1 / 2) * x) ^ k / (k ! : ℝ)
  let g (m : ℕ) : ℝ := Real.centralBinomHalf m * x ^ m
  have hf : HasSum f (Real.exp ((t - 1 / 2) * x)) :=
    Real.exp_eq_exp_ℝ ▸ NormedSpace.expSeries_div_hasSum_exp ((t - 1 / 2) * x)
  have hf_n : Summable (fun k ↦ ‖f k‖) :=
    (Real.summable_pow_div_factorial |(t - 1 / 2) * x|).congr fun k ↦ by simp [f]
  have hg : HasSum g ((1 - x) ^ (-(1 / 2 : ℝ))) := by
    simpa [neg_div] using Real.hasSum_centralBinomHalf_mul_pow hx
  have hg_n : Summable (fun m ↦ ‖g m‖) :=
    (Real.hasSum_centralBinomHalf_mul_pow (r := |x|) (by simpa using hx)).summable.congr fun m ↦ by
      rw [Real.norm_eq_abs, abs_mul, Real.abs_centralBinomHalf, abs_pow]
  have hsum := summable_sum_mul_antidiagonal_of_summable_norm' hf_n hf.summable hg_n hg.summable
  have hval := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf_n hg_n
  rw [hf.tsum_eq, hg.tsum_eq] at hval
  refine (hval ▸ hsum.hasSum).congr_fun fun n ↦ ?_
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ f i * g j),
    integral_pow_permCycleCount_one_eq_sum t n, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  dsimp only [f, g]
  rw [mul_pow, show x ^ n = x ^ k * x ^ (n - k) by rw [← pow_add, Nat.add_sub_of_le hkn]]; ring

/-- `tsum` form of `hasSum_integral_pow_permCycleCount_one` (`main.tex` L494). -/
theorem tsum_integral_pow_permCycleCount_one (t : ℝ) {x : ℝ} (hx : |x| < 1) :
    ∑' n : ℕ, (∫ π, t ^ permCycleCount π 1 * (2 : ℝ) ^ (-(nonFixedCycleCount π : ℝ))
          ∂Equiv.Perm.uniformMeasure (Fin n)) * x ^ n =
      Real.exp ((t - 1 / 2) * x) * (1 - x) ^ (-(1 / 2 : ℝ)) :=
  (hasSum_integral_pow_permCycleCount_one t hx).tsum_eq

/-- Equation `\label{diff}` (`main.tex` L497): for $|x| < 1$ and $t \in \mathbb{R}$,
$\sum_{n \ge 0} \mathbb{E}[c_1(\Pi_n) t^{c_1(\Pi_n) - 1} 2^{-c_{-1}(\Pi_n)}] x^n =
  x e^{(t - 1/2) x} (1 - x)^{-1/2}$. -/
theorem hasSum_integral_permCycleCount_one_mul_pow (t : ℝ) {x : ℝ} (hx : |x| < 1) :
    HasSum
      (fun n : ℕ ↦ (∫ π, (permCycleCount π 1 : ℝ) * t ^ (permCycleCount π 1 - 1) *
          (2 : ℝ) ^ (-(nonFixedCycleCount π : ℝ)) ∂Equiv.Perm.uniformMeasure (Fin n)) * x ^ n)
      (x * Real.exp ((t - 1 / 2) * x) * (1 - x) ^ (-(1 / 2 : ℝ))) := by
  have h0 := (hasSum_integral_pow_permCycleCount_one t hx).mul_left x
  rw [← mul_assoc] at h0; rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, mul_one,
    integral_permCycleCount_one_mul_pow_eq_sum, Finset.Icc_eq_empty (by decide : ¬ 1 ≤ 0),
    Finset.sum_empty, sub_zero]
  refine h0.congr_fun fun m ↦ ?_
  rw [integral_pow_permCycleCount_one_eq_sum]
  have hs : ∑ k ∈ Finset.Icc 1 (m + 1),
        ((t - 1 / 2) ^ (k - 1) / ((k - 1)! : ℝ)) * Real.centralBinomHalf (m + 1 - k) =
      ∑ k ∈ Finset.range (m + 1),
        ((t - 1 / 2) ^ k / (k ! : ℝ)) * Real.centralBinomHalf (m - k) :=
    Finset.sum_bij (fun k _ ↦ k - 1)
      (fun k hk ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega))
      (fun k₁ h₁ k₂ h₂ h ↦ by have := Finset.mem_Icc.mp h₁; have := Finset.mem_Icc.mp h₂; omega)
      (fun k hk ↦ ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩,
        by omega⟩)
      (fun k hk ↦ by have := Finset.mem_Icc.mp hk; rw [show m + 1 - k = m - (k - 1) by omega])
  rw [hs, pow_succ']; ring

/-- `tsum` form of Equation `\label{diff}` (`main.tex` L497). -/
theorem tsum_integral_permCycleCount_one_mul_pow (t : ℝ) {x : ℝ} (hx : |x| < 1) :
    ∑' n : ℕ, (∫ π, (permCycleCount π 1 : ℝ) * t ^ (permCycleCount π 1 - 1) *
          (2 : ℝ) ^ (-(nonFixedCycleCount π : ℝ)) ∂Equiv.Perm.uniformMeasure (Fin n)) * x ^ n =
      x * Real.exp ((t - 1 / 2) * x) * (1 - x) ^ (-(1 / 2 : ℝ)) :=
  (hasSum_integral_permCycleCount_one_mul_pow t hx).tsum_eq

/-- Central-binomial expansion (`main.tex` L503, corrected exponent $2^{-2(n-k)}$):
$\mathbb{E}[2^{-c_{-1}(\Pi_n)}(1 - c_1(\Pi_n)/2)]
  = 2^{-2n}\binom{2n}{n} - \sum_{k=1}^n \frac{k - 1}{2^k k!} 2^{-2(n-k)}\binom{2(n-k)}{n-k}$. -/
theorem integral_two_rpow_neg_nonFixed_mul_one_sub_half (n : ℕ) :
    ∫ π, (2 : ℝ) ^ (-(nonFixedCycleCount π : ℝ)) * (1 - (permCycleCount π 1 : ℝ) / 2)
        ∂Equiv.Perm.uniformMeasure (Fin n) =
      (2 : ℝ) ^ (-(2 * n : ℝ)) * (Nat.choose (2 * n) n : ℝ) -
        ∑ k ∈ Finset.Icc 1 n,
          (((k : ℝ) - 1) / ((2 : ℝ) ^ k * (k ! : ℝ))) *
            (2 : ℝ) ^ (-(2 * (n - k) : ℝ)) * (Nat.choose (2 * (n - k)) (n - k) : ℝ) := by
  have h1 := integral_pow_permCycleCount_one_eq_sum 1 n
  have h2 := integral_permCycleCount_one_mul_pow_eq_sum 1 n
  simp only [one_pow, one_mul, mul_one] at h1 h2
  have hsplit : ∫ π, (2 : ℝ) ^ (-(nonFixedCycleCount π : ℝ)) * (1 - (permCycleCount π 1 : ℝ) / 2)
        ∂Equiv.Perm.uniformMeasure (Fin n) =
      ∫ π, (2 : ℝ) ^ (-(nonFixedCycleCount π : ℝ)) ∂Equiv.Perm.uniformMeasure (Fin n) -
        (1 / 2 : ℝ) * ∫ π, (permCycleCount π 1 : ℝ) * (2 : ℝ) ^ (-(nonFixedCycleCount π : ℝ))
          ∂Equiv.Perm.uniformMeasure (Fin n) := by
    rw [← integral_const_mul, ← integral_sub (Equiv.Perm.integrable_uniformMeasure _)
      (Equiv.Perm.integrable_uniformMeasure _)]
    exact integral_congr_ae (Eventually.of_forall fun π ↦ by ring)
  rw [hsplit, h1, h2, Finset.sum_range_succ']
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, tsub_zero,
    centralBinomHalf_eq_rpow_choose n]
  have hrew : ∑ k ∈ Finset.range n,
        ((1 - 1 / 2 : ℝ) ^ (k + 1) / (((k + 1)! : ℕ) : ℝ)) * Real.centralBinomHalf (n - (k + 1)) =
      ∑ k ∈ Finset.Icc 1 n, ((1 / 2 : ℝ) ^ k / (k ! : ℝ)) * Real.centralBinomHalf (n - k) :=
    Finset.sum_bij (fun k _ ↦ k + 1)
      (fun k hk ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun k hk ↦ ⟨k - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega),
        by have := Finset.mem_Icc.mp hk; omega⟩) (fun _ _ ↦ by norm_num)
  rw [hrew, add_comm, add_sub_assoc, Finset.mul_sum]
  have hsub : ∑ k ∈ Finset.Icc 1 n, ((1 / 2 : ℝ) ^ k / (k ! : ℝ)) * Real.centralBinomHalf (n - k) -
        ∑ k ∈ Finset.Icc 1 n, (1 / 2 : ℝ) *
          (((1 - 1 / 2 : ℝ) ^ (k - 1) / ((k - 1)! : ℝ)) * Real.centralBinomHalf (n - k)) =
      -(∑ k ∈ Finset.Icc 1 n, (((k : ℝ) - 1) / ((2 : ℝ) ^ k * (k ! : ℝ))) *
          (2 : ℝ) ^ (-(2 * (n - k) : ℝ)) * (Nat.choose (2 * (n - k)) (n - k) : ℝ)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hfac : (k ! : ℝ) = (k : ℝ) * ((k - 1)! : ℝ) := by
      exact_mod_cast (Nat.mul_factorial_pred (by omega : k ≠ 0)).symm
    have hpow : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hk1, pow_succ']
    have hcast : (n - k : ℝ) = ((n - k : ℕ) : ℝ) := by rw [Nat.cast_sub (Finset.mem_Icc.mp hk).2]
    rw [hcast, centralBinomHalf_eq_rpow_choose (n - k),
      show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, one_div, inv_pow, inv_pow, hfac, hpow]
    have hne1 : ((k - 1)! : ℝ) ≠ 0 := by positivity
    have hne2 : (2 : ℝ) ^ (k - 1) ≠ 0 := by positivity
    have hnek : (k : ℝ) ≠ 0 := by positivity
    field_simp [hne1, hne2, hnek]; ring
  linarith

/-- Upper bound (`main.tex` L503):
$\mathbb{E}[2^{-c_{-1}(\Pi_n)}(1 - c_1(\Pi_n)/2)] \le 2^{-2n}\binom{2n}{n}$. -/
theorem integral_two_rpow_neg_nonFixed_mul_one_sub_half_le (n : ℕ) :
    ∫ π, (2 : ℝ) ^ (-(nonFixedCycleCount π : ℝ)) * (1 - (permCycleCount π 1 : ℝ) / 2)
        ∂Equiv.Perm.uniformMeasure (Fin n) ≤
      (2 : ℝ) ^ (-(2 * n : ℝ)) * (Nat.choose (2 * n) n : ℝ) := by
  rw [integral_two_rpow_neg_nonFixed_mul_one_sub_half n]
  have hnn : 0 ≤ ∑ k ∈ Finset.Icc 1 n,
      (((k : ℝ) - 1) / ((2 : ℝ) ^ k * (k ! : ℝ))) *
        (2 : ℝ) ^ (-(2 * (n - k) : ℝ)) * (Nat.choose (2 * (n - k)) (n - k) : ℝ) :=
    Finset.sum_nonneg fun k hk ↦ by
      have : 0 ≤ (k : ℝ) - 1 := sub_nonneg.mpr (Nat.one_le_cast.mpr (Finset.mem_Icc.mp hk).1)
      have : 0 ≤ (2 : ℝ) ^ (-(2 * (n - k) : ℝ)) := (Real.rpow_pos_of_pos two_pos _).le
      positivity
  linarith

/-- Exact central-binomial expansion (corrected positive-sign form of `main.tex` L593):
$\mathbb{E}[2^{-c_{-1}(\Pi_n)} c_1(\Pi_n)]
  = \sum_{k=1}^n \frac{1}{2^{k - 1}(k - 1)!} 2^{-2(n-k)}\binom{2(n-k)}{n-k}$. -/
theorem integral_two_rpow_neg_nonFixed_mul_permCycleCount_one (n : ℕ) :
    ∫ π, (2 : ℝ) ^ (-(nonFixedCycleCount π : ℝ)) * (permCycleCount π 1 : ℝ)
        ∂Equiv.Perm.uniformMeasure (Fin n) =
      ∑ k ∈ Finset.Icc 1 n,
        (1 / ((2 : ℝ) ^ (k - 1) * ((k - 1)! : ℝ))) *
          (2 : ℝ) ^ (-(2 * (n - k) : ℝ)) * (Nat.choose (2 * (n - k)) (n - k) : ℝ) := by
  have h1 := integral_permCycleCount_one_mul_pow_eq_sum 1 n
  simp only [one_pow, mul_one] at h1
  rw [integral_congr_ae (Eventually.of_forall fun π ↦ mul_comm _ _), h1]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hcast : (n - k : ℝ) = ((n - k : ℕ) : ℝ) := by rw [Nat.cast_sub (Finset.mem_Icc.mp hk).2]
  rw [hcast, centralBinomHalf_eq_rpow_choose (n - k),
    show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, one_div, inv_pow]; ring

/-- For every $n \ge 1$, $\mathbb{E}[2^{-c_{-1}(\Pi_n)} c_1(\Pi_n)] = \beta_{n - 1}$. -/
theorem integral_two_rpow_neg_nonFixed_mul_permCycleCount_one_eq_magicSquareBeta {n : ℕ}
    (hn : 1 ≤ n) :
    ∫ π, (2 : ℝ) ^ (-(nonFixedCycleCount π : ℝ)) * (permCycleCount π 1 : ℝ)
        ∂Equiv.Perm.uniformMeasure (Fin n) = magicSquareBeta (n - 1) := by
  rw [magicSquareBeta_eq_integral (n - 1)]
  have h1 := integral_pow_permCycleCount_one_eq_sum 1 (n - 1)
  have h2 := integral_permCycleCount_one_mul_pow_eq_sum 1 n
  simp only [one_pow, one_mul, mul_one] at h1 h2
  rw [integral_congr_ae (Eventually.of_forall fun π ↦ mul_comm _ _), h2, h1]
  exact Finset.sum_bij (fun k _ ↦ k - 1)
    (fun k hk ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega))
    (fun k₁ h₁ k₂ h₂ h ↦ by have := Finset.mem_Icc.mp h₁; have := Finset.mem_Icc.mp h₂; omega)
    (fun j hj ↦ ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩,
      by omega⟩)
    (fun k hk ↦ by have := Finset.mem_Icc.mp hk; rw [show n - k = n - 1 - (k - 1) by omega])

/-- Uniform $O(n^{-1/2})$ Tauberian side-condition for $\beta_n$ (`main.tex` L474, L492, L503):
$n(n\beta_n - (n - 1)\beta_{n - 1}) \le C\sqrt{n}$ for all $n \ge 1$. -/
theorem exists_bound_mul_magicSquareBeta_diff :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n →
      (n : ℝ) * ((n : ℝ) * magicSquareBeta n - ((n - 1 : ℕ) : ℝ) * magicSquareBeta (n - 1)) ≤
        C * Real.sqrt n := by
  refine ⟨1, one_pos, fun n hn ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [Nat.succ_sub_one, one_mul]
  have hle : ((m + 1 : ℕ) : ℝ) * magicSquareBeta (m + 1) - (m : ℝ) * magicSquareBeta m ≤
      Real.centralBinomHalf m := by
    rw [centralBinomHalf_eq_rpow_choose m]
    simpa only [Nat.cast_add, Nat.cast_one] using
      (mul_magicSquareBeta_sub_eq_integral m).trans_le
        (integral_two_rpow_neg_nonFixed_mul_one_sub_half_le m)
  have hmul : ((m + 1 : ℕ) : ℝ) * (1 / Real.sqrt (m + 1 : ℝ)) = Real.sqrt ((m + 1 : ℕ) : ℝ) := by
    push_cast; rw [mul_one_div, div_eq_iff (Real.sqrt_pos.mpr (by positivity)).ne',
      Real.mul_self_sqrt (by positivity)]
  calc ((m + 1 : ℕ) : ℝ) *
        (((m + 1 : ℕ) : ℝ) * magicSquareBeta (m + 1) - (m : ℝ) * magicSquareBeta m)
    _ ≤ ((m + 1 : ℕ) : ℝ) * (1 / Real.sqrt (m + 1 : ℝ)) :=
        mul_le_mul_of_nonneg_left (hle.trans (centralBinomHalf_le_inv_sqrt_succ m)) (by positivity)
    _ = Real.sqrt ((m + 1 : ℕ) : ℝ) := hmul

/-- Uniform $O(n^{-1/2})$ bound (`main.tex` L589):
$\sup_{n \ge 1} \sqrt{n}\,\mathbb{E}[2^{-c_{-1}(\Pi_n)} c_1(\Pi_n)] < \infty$. -/
theorem exists_bound_sqrt_mul_integral_permCycleCount_one :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n →
      Real.sqrt n * ∫ π, (2 : ℝ) ^ (-(nonFixedCycleCount π : ℝ)) * (permCycleCount π 1 : ℝ)
        ∂Equiv.Perm.uniformMeasure (Fin n) ≤ C := by
  refine ⟨(3 / 2 : ℝ) * Real.exp (1 / 2), by positivity, fun n hn ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [integral_two_rpow_neg_nonFixed_mul_permCycleCount_one_eq_magicSquareBeta hn,
    Nat.succ_sub_one, magicSquareBeta_eq_integral m]
  have h1 := integral_pow_permCycleCount_one_eq_sum 1 m
  simp only [one_pow, one_mul] at h1
  rw [h1, Finset.mul_sum]
  have hterm : ∀ k ∈ Finset.range (m + 1),
      Real.sqrt ((m + 1 : ℕ) : ℝ) *
          (((1 - 1 / 2 : ℝ) ^ k / (k ! : ℝ)) * Real.centralBinomHalf (m - k)) ≤
        ((k : ℝ) + 1) * ((1 / 2 : ℝ) ^ k / (k ! : ℝ)) := fun k hk ↦ by
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hprod : ((m + 1 : ℕ) : ℝ) ≤ ((k : ℝ) + 1) ^ 2 * ((m - k : ℕ) + 1 : ℝ) := by
      have hsub : m + 1 = k + (m - k) + 1 := by omega
      have ha : (m + 1 : ℕ) ≤ (k + 1) * (m - k + 1) := by rw [hsub]; nlinarith
      have hb : (k + 1) * (m - k + 1) ≤ (k + 1) ^ 2 * (m - k + 1) :=
        Nat.mul_le_mul_right _ (by nlinarith)
      exact_mod_cast ha.trans hb
    have hsqrt : Real.sqrt ((m + 1 : ℕ) : ℝ) ≤ ((k : ℝ) + 1) * Real.sqrt ((m - k : ℕ) + 1 : ℝ) :=
      (Real.sqrt_le_sqrt hprod).trans_eq (by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)])
    have hsc : Real.sqrt ((m + 1 : ℕ) : ℝ) * Real.centralBinomHalf (m - k) ≤ (k : ℝ) + 1 :=
      (mul_le_mul hsqrt (centralBinomHalf_le_inv_sqrt_succ (m - k))
        (Real.centralBinomHalf_pos _).le (by positivity)).trans_eq (by
          rw [mul_assoc, mul_one_div_cancel (Real.sqrt_pos.mpr (by positivity)).ne', mul_one])
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
    calc Real.sqrt ((m + 1 : ℕ) : ℝ) *
          (((1 / 2 : ℝ) ^ k / (k ! : ℝ)) * Real.centralBinomHalf (m - k))
      _ = (Real.sqrt ((m + 1 : ℕ) : ℝ) * Real.centralBinomHalf (m - k)) *
            ((1 / 2 : ℝ) ^ k / (k ! : ℝ)) := by ring
      _ ≤ ((k : ℝ) + 1) * ((1 / 2 : ℝ) ^ k / (k ! : ℝ)) :=
          mul_le_mul_of_nonneg_right hsc (by positivity)
  have hsum_le : ∑ k ∈ Finset.range (m + 1), ((k : ℝ) + 1) * ((1 / 2 : ℝ) ^ k / (k ! : ℝ)) =
      ∑ k ∈ Finset.range (m + 1), (1 / 2 : ℝ) ^ k / (k ! : ℝ) +
        (1 / 2 : ℝ) * ∑ k ∈ Finset.range m, (1 / 2 : ℝ) ^ k / (k ! : ℝ) := by
    simp_rw [add_mul, one_mul, Finset.sum_add_distrib, add_comm]; congr 1
    rw [Finset.sum_range_succ', Nat.cast_zero, zero_mul, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [pow_succ', Nat.factorial_succ, Nat.cast_mul]; field_simp [hk1]
  have he1 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (m + 1)
  have he2 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) m
  calc _ ≤ ∑ k ∈ Finset.range (m + 1), ((k : ℝ) + 1) * ((1 / 2 : ℝ) ^ k / (k ! : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = _ := hsum_le
    _ ≤ (3 / 2 : ℝ) * Real.exp (1 / 2) := by linarith

/-- One-sided Tauberian bound (`main.tex` L579) for `weightedLargestCycleMoment`:
for every $m \ge 1$, there exists $C > 0$ such that
$\upsilon_{n, m} - \upsilon_{n - 1, m} \ge -C\, n^{m - 3/2}$ for all $n \ge 1$. -/
theorem exists_bound_weightedLargestCycleMoment_diff {m : ℕ} (hm : 1 ≤ m) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n →
      weightedLargestCycleMoment n m - weightedLargestCycleMoment (n - 1) m ≥
        -C * (n : ℝ) ^ ((m : ℝ) - 3 / 2) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_bound_sqrt_mul_integral_permCycleCount_one
  refine ⟨C₀ / Real.sqrt 2, by positivity, fun n hn ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [Nat.succ_sub_one]
  have hge := weightedLargestCycleMoment_sub_ge hm k
  have hrpow : ((k + 1 : ℕ) : ℝ) ^ ((m : ℝ) - 3 / 2) =
      (((k + 1 : ℕ) : ℝ) ^ (m - 1)) / Real.sqrt ((k + 1 : ℕ) : ℝ) := by
    rw [show (m : ℝ) - 3 / 2 = ((m - 1 : ℕ) : ℝ) - 1 / 2 by rw [Nat.cast_sub hm]; push_cast; ring,
      Real.rpow_sub (by positivity), Real.rpow_natCast, Real.sqrt_eq_rpow]
  change weightedLargestCycleMoment (k + 1) m - weightedLargestCycleMoment k m ≥
    -(C₀ / Real.sqrt 2) * ((k + 1 : ℕ) : ℝ) ^ ((m : ℝ) - 3 / 2)
  rw [hrpow]
  cases k with
  | zero =>
    have hz : ∫ π, (2 : ℝ) ^ (-(nonFixedCycleCount π : ℝ)) * (permCycleCount π 1 : ℝ)
        ∂Equiv.Perm.uniformMeasure (Fin 0) = 0 :=
      integral_eq_zero_of_ae (Eventually.of_forall fun π ↦ by
        simp [permCycleCount_eq_zero_of_gt π (by decide : 0 < 1)])
    rw [hz, mul_zero] at hge
    have : 0 ≤ (C₀ / Real.sqrt 2) * ((((0 + 1 : ℕ) : ℝ) ^ (m - 1)) /
        Real.sqrt ((0 + 1 : ℕ) : ℝ)) := by positivity
    linarith
  | succ j =>
    have hI : ∫ π, (2 : ℝ) ^ (-(nonFixedCycleCount π : ℝ)) * (permCycleCount π 1 : ℝ)
          ∂Equiv.Perm.uniformMeasure (Fin (j + 1)) ≤
        C₀ * (Real.sqrt 2 / Real.sqrt ((j + 1 + 1 : ℕ) : ℝ)) := by
      have h1 : _ ≤ C₀ / Real.sqrt ((j + 1 : ℕ) : ℝ) :=
        (le_div_iff₀' (Real.sqrt_pos.mpr (by positivity))).mpr (hC₀ (j + 1) (Nat.succ_pos j))
      have hsq : Real.sqrt ((j + 1 + 1 : ℕ) : ℝ) ≤ Real.sqrt 2 * Real.sqrt ((j + 1 : ℕ) : ℝ) := by
        rw [← Real.sqrt_mul two_pos.le]; exact Real.sqrt_le_sqrt (by push_cast; linarith)
      have hinv : 1 / Real.sqrt ((j + 1 : ℕ) : ℝ) ≤
          Real.sqrt 2 / Real.sqrt ((j + 1 + 1 : ℕ) : ℝ) := by
        rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (by positivity))
          (Real.sqrt_pos.mpr (by positivity)), one_mul]
        exact hsq
      exact h1.trans (by rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hinv hC₀_pos.le)
    refine le_trans ?_ hge
    have hbound : (((j + 1 + 1 : ℕ) : ℝ) ^ (m - 1) / 2) *
          ∫ π, (2 : ℝ) ^ (-(nonFixedCycleCount π : ℝ)) * (permCycleCount π 1 : ℝ)
            ∂Equiv.Perm.uniformMeasure (Fin (j + 1)) ≤
        (C₀ / Real.sqrt 2) *
          (((j + 1 + 1 : ℕ) : ℝ) ^ (m - 1) / Real.sqrt ((j + 1 + 1 : ℕ) : ℝ)) := by
      have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt two_pos.le
      calc _ ≤ (((j + 1 + 1 : ℕ) : ℝ) ^ (m - 1) / 2) *
              (C₀ * (Real.sqrt 2 / Real.sqrt ((j + 1 + 1 : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_left hI (by positivity)
        _ = (C₀ / Real.sqrt 2) *
              (((j + 1 + 1 : ℕ) : ℝ) ^ (m - 1) / Real.sqrt ((j + 1 + 1 : ℕ) : ℝ)) := by
            field_simp [(Real.sqrt_pos.mpr two_pos).ne',
              (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < ((j + 1 + 1 : ℕ) : ℝ))).ne']
            linarith [show C₀ * ((j + 1 + 1 : ℕ) : ℝ) ^ (m - 1) * (Real.sqrt 2 * Real.sqrt 2) =
                C₀ * ((j + 1 + 1 : ℕ) : ℝ) ^ (m - 1) * 2 by rw [hsq2]]
    push_cast at hbound ⊢; linarith

end CentralBinomialBounds

/-! ### 4. Section 3 Tauberian Proof of $\sqrt{n}\, \beta_n \to \sqrt{e / \pi}$ -/

section TauberianAsymptotics

/-- Generating function (`main.tex` L468): for $x \in (-1, 1)$,
$\sum_{n \ge 0} \beta_n x^n = e^{x / 2} / \sqrt{1 - x}$. -/
theorem hasSum_magicSquareBeta_mul_pow {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    HasSum (fun n : ℕ ↦ magicSquareBeta n * x ^ n) (Real.exp (x / 2) / Real.sqrt (1 - x)) := by
  have h := hasSum_integral_pow_permCycleCount_one 1 (abs_lt.mpr hx)
  have hrhs : Real.exp ((1 - 1 / 2) * x) * (1 - x) ^ (-(1 / 2 : ℝ)) =
      Real.exp (x / 2) / Real.sqrt (1 - x) := by
    rw [show (1 - 1 / 2 : ℝ) * x = x / 2 by ring, Real.rpow_neg (sub_pos.mpr hx.2).le,
      ← Real.sqrt_eq_rpow, ← div_eq_mul_inv]
  rw [hrhs] at h
  exact h.congr_fun fun n ↦ by rw [magicSquareBeta_eq_integral n]; simp only [one_pow, one_mul]

/-- Poissonized mixture identity (`main.tex` L462): for $x \in (0, 1)$,
$\mathbb{E}[2^{-c_{-1}(\Pi_x)}] = (1 - x) \sum_{n \ge 0} \beta_n x^n$. -/
theorem integral_geomPermMeasure_two_rpow_neg_nonFixed_eq_tsum {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    ∫ p, (2 : ℝ) ^ (-(nonFixedCycleCount p.2 : ℝ)) ∂geomPermMeasure x =
      (1 - x) * ∑' n : ℕ, magicSquareBeta n * x ^ n := by
  have : IsProbabilityMeasure (geomPermMeasure x) := isProbabilityMeasure_geomPermMeasure hx
  have hmeas : Measurable (fun p : Σ n : ℕ, Equiv.Perm (Fin n) ↦
      (2 : ℝ) ^ (-(nonFixedCycleCount p.2 : ℝ))) :=
    fun _ _ ↦ MeasurableSpace.measurableSet_iInf.mpr fun _ ↦ trivial
  have hint : Integrable (fun p : Σ n : ℕ, Equiv.Perm (Fin n) ↦
      (2 : ℝ) ^ (-(nonFixedCycleCount p.2 : ℝ))) (geomPermMeasure x) := by
    refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos two_pos _)]
    exact Real.rpow_le_one_of_one_le_of_nonpos one_le_two (neg_nonpos.mpr (Nat.cast_nonneg _))
  rw [geomPermMeasure_def] at hint ⊢
  rw [integral_sum_measure hint, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  have hw_nn : 0 ≤ (1 - x) * x ^ n := mul_nonneg (sub_nonneg.mpr hx.2.le) (pow_nonneg hx.1.le n)
  rw [integral_smul_measure, ENNReal.toReal_ofReal hw_nn, smul_eq_mul,
    integral_map (measurable_of_perm (@Sigma.mk ℕ (fun m ↦ Equiv.Perm (Fin m)) n)).aemeasurable
      hmeas.aestronglyMeasurable, ← magicSquareBeta_eq_integral n]
  ring

/-- Poissonized closed form (`main.tex` L464): for $x \in (0, 1)$,
$\mathbb{E}[2^{-c_{-1}(\Pi_x)}] = e^{x / 2} \sqrt{1 - x}$. -/
theorem integral_geomPermMeasure_two_rpow_neg_nonFixed {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    ∫ p, (2 : ℝ) ^ (-(nonFixedCycleCount p.2 : ℝ)) ∂geomPermMeasure x =
      Real.exp (x / 2) * Real.sqrt (1 - x) := by
  rw [integral_geomPermMeasure_two_rpow_neg_nonFixed_eq_tsum hx,
    (hasSum_magicSquareBeta_mul_pow ⟨by linarith [hx.1], hx.2⟩).tsum_eq]
  have h1x : 0 < 1 - x := sub_pos.mpr hx.2
  rw [mul_div_assoc', div_eq_iff (Real.sqrt_pos.mpr h1x).ne', mul_assoc,
    Real.mul_self_sqrt h1x.le, mul_comm]

/-- First-difference sequence $a_n := n \beta_n - (n - 1)\beta_{n - 1}$ with $a_0 = 0$
(`main.tex` L471–472). -/
noncomputable def magicSquareBetaDiff (n : ℕ) : ℝ :=
  (n : ℝ) * magicSquareBeta n - ((n - 1 : ℕ) : ℝ) * magicSquareBeta (n - 1)

/-- Definitional unfolding of `magicSquareBetaDiff`. -/
theorem magicSquareBetaDiff_def (n : ℕ) :
    magicSquareBetaDiff n =
      (n : ℝ) * magicSquareBeta n - ((n - 1 : ℕ) : ℝ) * magicSquareBeta (n - 1) := rfl

/-- At $n = 0$, `magicSquareBetaDiff 0 = 0`. -/
@[simp]
theorem magicSquareBetaDiff_zero : magicSquareBetaDiff 0 = 0 := by simp [magicSquareBetaDiff_def]

/-- Telescoping partial sum: $\sum_{k=0}^n a_k = n \beta_n$. -/
theorem sum_Iic_magicSquareBetaDiff (n : ℕ) :
    ∑ k ∈ Finset.Iic n, magicSquareBetaDiff k = (n : ℝ) * magicSquareBeta n := by
  induction n with
  | zero => simp [show Finset.Iic (0 : ℕ) = {0} by ext k; simp]
  | succ m ih =>
    have hIic : Finset.Iic (m + 1) = insert (m + 1) (Finset.Iic m) := by
      ext k; simp only [Finset.mem_Iic, Finset.mem_insert]; omega
    rw [hIic, Finset.sum_insert (by simp), ih, magicSquareBetaDiff_def, Nat.add_sub_cancel]; ring

/-- Power-series identity (`main.tex` L471–472): for $|x| < 1$,
$\sum_{n \ge 0} (n \beta_n - (n - 1)\beta_{n - 1}) x^n =
  \frac{1}{2} e^{x / 2} x (2 - x) (1 - x)^{-1 / 2}$. -/
theorem hasSum_magicSquareBetaDiff_mul_pow {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ ↦ magicSquareBetaDiff n * x ^ n)
      ((1 / 2 : ℝ) * Real.exp (x / 2) * x * (2 - x) * (1 - x) ^ (-(1 / 2 : ℝ))) := by
  have hsub := ((hasSum_integral_pow_permCycleCount_one 1 hx).sub
    ((hasSum_integral_permCycleCount_one_mul_pow 1 hx).mul_left (1 / 2 : ℝ))).mul_left x
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.range_one, Finset.sum_singleton, magicSquareBetaDiff_zero, zero_mul, sub_zero]
  have hrhs : x * (Real.exp ((1 - 1 / 2) * x) * (1 - x) ^ (-(1 / 2 : ℝ)) -
        (1 / 2 : ℝ) * (x * Real.exp ((1 - 1 / 2) * x) * (1 - x) ^ (-(1 / 2 : ℝ)))) =
      (1 / 2 : ℝ) * Real.exp (x / 2) * x * (2 - x) * (1 - x) ^ (-(1 / 2 : ℝ)) := by
    rw [show (1 - 1 / 2 : ℝ) * x = x / 2 by ring]; ring
  rw [hrhs] at hsub
  refine hsub.congr_fun fun m ↦ ?_
  rw [magicSquareBetaDiff_def, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one,
    mul_magicSquareBeta_sub_eq_integral m, pow_succ']
  have hint : ∫ π, (2 : ℝ) ^ (-(nonFixedCycleCount π : ℝ)) * (1 - (permCycleCount π 1 : ℝ) / 2)
        ∂Equiv.Perm.uniformMeasure (Fin m) =
      ∫ π, (1 : ℝ) ^ permCycleCount π 1 * (2 : ℝ) ^ (-(nonFixedCycleCount π : ℝ))
        ∂Equiv.Perm.uniformMeasure (Fin m) -
      (1 / 2 : ℝ) * ∫ π, (permCycleCount π 1 : ℝ) * (1 : ℝ) ^ (permCycleCount π 1 - 1) *
        (2 : ℝ) ^ (-(nonFixedCycleCount π : ℝ)) ∂Equiv.Perm.uniformMeasure (Fin m) := by
    rw [← integral_const_mul, ← integral_sub (Equiv.Perm.integrable_uniformMeasure _)
      (Equiv.Perm.integrable_uniformMeasure _)]
    exact integral_congr_ae (Eventually.of_forall fun π ↦ by
      simp only [one_pow, one_mul, mul_one]; ring)
  rw [hint]; ring

/-- Boundary limit (`main.tex` L473):
$\lim_{x \to 1^-} (1 - x)^{1/2} \sum_{n \ge 0} (n \beta_n - (n - 1)\beta_{n - 1}) x^n =
  \sqrt{e} / 2$. -/
theorem tendsto_one_sub_sqrt_mul_tsum_magicSquareBetaDiff :
    Tendsto (fun x : ℝ ↦ (1 - x) ^ (1 / 2 : ℝ) * ∑' n : ℕ, magicSquareBetaDiff n * x ^ n)
      (𝓝[<] (1 : ℝ)) (𝓝 (Real.sqrt (Real.exp 1) / 2)) := by
  have hlim : Tendsto (fun x : ℝ ↦ (1 / 2 : ℝ) * Real.exp (x / 2) * x * (2 - x))
      (𝓝[<] (1 : ℝ)) (𝓝 (Real.sqrt (Real.exp 1) / 2)) := by
    have ht : Tendsto (fun x : ℝ ↦ (1 / 2 : ℝ) * Real.exp (x / 2) * x * (2 - x))
        (𝓝[<] (1 : ℝ)) (𝓝 ((1 / 2 : ℝ) * Real.exp (1 / 2) * 1 * (2 - 1))) :=
      ((by fun_prop : Continuous fun x : ℝ ↦
        (1 / 2 : ℝ) * Real.exp (x / 2) * x * (2 - x)).tendsto 1).mono_left nhdsWithin_le_nhds
    have hsq : Real.exp (1 / 2 : ℝ) = Real.sqrt (Real.exp 1) := by
      symm; rw [Real.sqrt_eq_iff_eq_sq (Real.exp_pos _).le (Real.exp_pos _).le,
        sq, ← Real.exp_add]; norm_num
    convert ht using 2; rw [← hsq]; ring
  refine hlim.congr' ?_
  have hIoo : ∀ᶠ x : ℝ in 𝓝[<] (1 : ℝ), x ∈ Set.Ioo (0 : ℝ) 1 :=
    mem_nhdsWithin.mpr ⟨Set.Ioi 0, isOpen_Ioi, zero_lt_one, fun _ hr ↦ ⟨hr.1, hr.2⟩⟩
  filter_upwards [hIoo] with x hx
  rw [(hasSum_magicSquareBetaDiff_mul_pow (abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩)).tsum_eq]
  have hcancel : (1 - x) ^ (1 / 2 : ℝ) * (1 - x) ^ (-(1 / 2 : ℝ)) = 1 := by
    rw [← Real.rpow_add (sub_pos.mpr hx.2), add_neg_cancel, Real.rpow_zero]
  linear_combination -((1 / 2 : ℝ) * Real.exp (x / 2) * x * (2 - x)) * hcancel

/-- **Section 3 Tauberian asymptotic** (`main.tex` L458–476):
$\sqrt{n}\, H(n, 2) / (n!)^2 \to \sqrt{e / \pi}$ as $n \to \infty$. -/
theorem tendsto_sqrt_mul_magicSquareBeta :
    Tendsto (fun n : ℕ ↦ Real.sqrt n * magicSquareBeta n) atTop
      (𝓝 (Real.sqrt (Real.exp 1 / Real.pi))) := by
  obtain ⟨C, _, hC⟩ := exists_bound_mul_magicSquareBeta_diff
  have ha_le : ∀ n ≥ 1, magicSquareBetaDiff n ≤ C * (n : ℝ) ^ ((1 / 2 : ℝ) - 1) := fun n hn ↦ by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have h1 := hC n hn; rw [← magicSquareBetaDiff_def] at h1
    rw [Real.rpow_sub hn_pos, Real.rpow_one, ← Real.sqrt_eq_rpow, mul_div_assoc',
      le_div_iff₀ hn_pos, mul_comm]; exact h1
  have hsum : ∀ r ∈ Set.Ioo (0 : ℝ) 1, Summable (fun n ↦ magicSquareBetaDiff n * r ^ n) :=
    fun r hr ↦ (hasSum_magicSquareBetaDiff_mul_pow (abs_lt.mpr ⟨by linarith [hr.1], hr.2⟩)).summable
  have hlim : Tendsto (fun r : ℝ ↦
      (∑' n : ℕ, magicSquareBetaDiff n * r ^ n) / (1 - r) ^ (-(1 / 2 : ℝ)))
      (𝓝[<] (1 : ℝ)) (𝓝 (Real.sqrt (Real.exp 1) / 2)) := by
    refine tendsto_one_sub_sqrt_mul_tsum_magicSquareBetaDiff.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : r < 1)
    rw [Real.rpow_neg (sub_pos.mpr hr).le, div_inv_eq_mul, mul_comm]
  have htaub := Asymptotics.tendsto_sum_Iic_div_rpow_of_tendsto_powerSeries_le
    (a := magicSquareBetaDiff) (ρ := 1 / 2) (C := C) (A := Real.sqrt (Real.exp 1) / 2)
    (by norm_num) ha_le hsum hlim
  have hlim_eq : (Real.sqrt (Real.exp 1) / 2) / Real.Gamma (1 / 2 + 1) =
      Real.sqrt (Real.exp 1 / Real.pi) := by
    rw [Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq,
      Real.sqrt_div (Real.exp_pos 1).le]
    field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']
  rw [hlim_eq] at htaub
  refine htaub.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [sum_Iic_magicSquareBetaDiff n, ← Real.sqrt_eq_rpow, mul_div_right_comm]
  congr 1; rw [div_eq_iff (Real.sqrt_pos.mpr hn_pos).ne', Real.mul_self_sqrt hn_pos.le]

end TauberianAsymptotics

end Papers.arxiv_2410_10334
