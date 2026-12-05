module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Joux, Karol Węgrzycki, "Improving
   Lagarias-Odlyzko Algorithm For Average-Case Subset Sum: Modular Arithmetic Approach",
   arXiv:2408.16108, https://arxiv.org/abs/2408.16108. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2408_16108/README.md.
-/

public import CslibFrontier.Algorithms.LatticeReduction.LLL
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Papers.arxiv_2408_16108.BallCounting
public import Papers.arxiv_2408_16108.CenteredMod
public import Papers.arxiv_2408_16108.GeneratingFamily
public import Papers.arxiv_2408_16108.LagariasOdlyzko
public import Papers.arxiv_2408_16108.LatticeDuality
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Modular Arithmetic Analysis: Propositions 4.5–4.6, Claim 4.4, Lemma 4.3, and Theorems 1.1–1.2

This module formalizes Sections 4.3 and 4.4 together with the main LLL theorems (Theorem 1.1 /
`thm:main-theorem` and Theorem 1.2 / `thm:multipliers`) of Joux and Węgrzycki
(`arXiv:2408.16108`).

## Main definitions

* `Papers.arxiv_2408_16108.IsGoodModLattice`: the basis-independent high-probability lattice
  event `p ∤ a₁ ∧ λ₁(L) ≥ p^{(n-1)/n} ∧ λ₁(L†) ≥ p^{-(n-1)/n}` (`main.tex:1030-1037`).
* `Papers.arxiv_2408_16108.extractMultipliers`: deterministic procedure building `B₀`, making
  a single call to `Cslib.Algorithms.LatticeReduction.lllWith δ`, and recovering `μ₁, …, μₙ`
  via `O(1)` operations per vector (`main.tex:905-918, 1196-1206`).
* `Papers.arxiv_2408_16108.createModularTester`: deterministic creation method pairing
  `extractMultipliers` with the `ComputableInPolyTime` tester `modularTesterQuery`.

## Main results

* `Papers.arxiv_2408_16108.prop_event_1_bound` and `Papers.arxiv_2408_16108.prop_event_1`:
  Proposition 4.5 (`prop:event-1`, `main.tex:1075-1109`).
* `Papers.arxiv_2408_16108.prop_event_2_bound` and `Papers.arxiv_2408_16108.prop_event_2`:
  Proposition 4.6 (`prop:event-2`, `main.tex:1112-1163`).
* `Papers.arxiv_2408_16108.claim_event1_bound` and `Papers.arxiv_2408_16108.claim_event1`:
  Claim 4.4 (`event1`, `main.tex:1030-1037`).
* `Papers.arxiv_2408_16108.lem_main_bound`: Lemma 4.3 (`lem:main-bound`,
  `main.tex:1017-1024`).
* `Papers.arxiv_2408_16108.thm_multipliers`: Theorem 1.2 / 4.1 (`thm:multipliers`,
  `main.tex:331-355, 1169-1208`).
* `Papers.arxiv_2408_16108.thm_main_theorem`: Theorem 1.1 (`thm:main-theorem` / `thm:main`,
  `main.tex:273-287, 771-818`).
-/

public section

namespace Papers.arxiv_2408_16108

open Cslib.Algorithms.LatticeReduction InnerProductSpace Matrix

/-! ### Basis-independent primal–dual lattice event (`event1`, `main.tex:1030-1037`) -/

/-- Basis-independent primal–dual shortness event on the modular lattice `L = modLattice a p`:
`p ∤ a₁`, every nonzero vector of `L` has norm `≥ p^{(n-1)/n}`, and every nonzero vector of
`L†` has norm `≥ p^{-(n-1)/n}`. -/
structure IsGoodModLattice {n : ℕ} (hn : 0 < n) (p : ℕ) (a : Fin n → ℤ) : Prop where
  /-- The first weight is not divisible by `p`. -/
  not_dvd : ¬ (p : ℤ) ∣ a ⟨0, hn⟩
  /-- Every nonzero vector of the primal modular lattice has norm at least `p^{(n-1)/n}`. -/
  primal_ge : ∀ v ∈ modLattice a p, v ≠ 0 → (p : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ)) ≤ ‖intToEuclidean v‖
  /-- Every nonzero vector of the dual modular lattice has norm at least `p^{-(n-1)/n}`. -/
  dual_ge : ∀ y ∈ modLatticeDual a p, y ≠ 0 → (p : ℝ) ^ (-(((n : ℝ) - 1) / (n : ℝ))) ≤ ‖y‖

/-- Whenever `IsGoodModLattice hn p a` holds for prime `p`, EVERY linearly independent basis `b`
of `modLatticeReal a p` satisfies Claim 4.4 (`event1`):
`‖b*ₙ‖ ≤ Vol(L)^{1/n} ≤ ‖b*₁‖` (`main.tex:1034, 1325-1329`). -/
theorem claim_event1_of_isGoodModLattice {n : ℕ} (hn : 0 < n) {p : ℕ} (hp : Nat.Prime p)
    {a : Fin n → ℤ} (hgood : IsGoodModLattice hn p a)
    {b : Fin n → EuclideanSpace ℝ (Fin n)} (hb : LinearIndependent ℝ b)
    (hspan : Submodule.span ℤ (Set.range b) = modLatticeReal a p) :
    ‖gramSchmidt ℝ b ⟨n - 1, Nat.sub_lt hn one_pos⟩‖ ≤ basisVol b ^ ((1 : ℝ) / (n : ℝ)) ∧
      basisVol b ^ ((1 : ℝ) / (n : ℝ)) ≤ ‖gramSchmidt ℝ b ⟨0, hn⟩‖ := by
  have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hvol : basisVol b = (p : ℝ) ^ (n - 1) :=
    basisVol_of_span_modLatticeReal hn hp hgood.not_dvd hb hspan
  have hvol_rpow : basisVol b ^ ((1 : ℝ) / (n : ℝ)) = (p : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ)) := by
    rw [hvol, ← Real.rpow_natCast, ← Real.rpow_mul hpR.le, Nat.cast_sub hn, Nat.cast_one]
    congr 1
    ring
  rw [hvol_rpow]
  constructor
  · -- Upper bound on `‖b*_{n-1}‖` via `‖d₀‖ = ‖b*_{n-1}‖⁻¹` and `d₀ ∈ L† \ {0}`.
    have hd0_mem : revDualBasis b ⟨0, hn⟩ ∈ modLatticeDual a p := by
      rw [modLatticeDual_eq_dualSubmodule, ← hspan, ← span_revDualBasis_eq_dualSubmodule hb]
      exact Submodule.subset_span ⟨⟨0, hn⟩, rfl⟩
    have hd0_ne : revDualBasis b ⟨0, hn⟩ ≠ 0 :=
      (linearIndependent_revDualBasis hb).ne_zero ⟨0, hn⟩
    have hd0_ge := hgood.dual_ge _ hd0_mem hd0_ne
    rw [norm_revDualBasis_zero_eq_inv_last hn hb, Real.rpow_neg hpR.le] at hd0_ge
    have hpos_last : 0 < ‖gramSchmidt ℝ b ⟨n - 1, Nat.sub_lt hn one_pos⟩‖ :=
      norm_pos_iff.mpr (gramSchmidt_ne_zero _ hb)
    exact (inv_le_inv₀ (Real.rpow_pos_of_pos hpR _) hpos_last).mp hd0_ge
  · -- Lower bound on `‖b*₀‖ = ‖b₀‖` via `b₀ ∈ L \ {0}`.
    have hgs0 : gramSchmidt ℝ b ⟨0, hn⟩ = b ⟨0, hn⟩ := by
      rw [gramSchmidt_def, Finset.sum_eq_zero (fun j hj ↦
        absurd (Fin.lt_def.mp (Finset.mem_Iio.mp hj)) (Nat.not_lt_zero _)), sub_zero]
    rw [hgs0]
    have hb0_mem : b ⟨0, hn⟩ ∈ modLatticeReal a p := by
      rw [← hspan]; exact Submodule.subset_span ⟨⟨0, hn⟩, rfl⟩
    rw [mem_modLatticeReal_iff] at hb0_mem
    rcases hb0_mem with ⟨v, hv, hveq⟩
    have hv0 : v ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hveq
      exact hb.ne_zero ⟨0, hn⟩ hveq.symm
    rw [← hveq]
    exact hgood.primal_ge v hv hv0

/-! ### Proposition 4.5 (`prop:event-1`, `main.tex:1075-1109`) -/

/-- Exact modular probability bound for a single target `y` in Proposition 4.5
(`main.tex:1095-1097`): for prime `p` and fixed `y : Fin n → ℤ` with `(y 0 : ZMod p) ≠ 0`, the
probability over uniform `r ∈ (ZMod p)ⁿ` that `r 0 ≠ 0` and
`∃ μ, ∀ i, (y i : ZMod p) = μ * r i` is at most `1 / p^{n-1}`. -/
private theorem modProb_primal_single_le {n : ℕ} (hn : 0 < n) {p : ℕ} (hp : Nat.Prime p)
    {y : Fin n → ℤ} (hy0 : (y ⟨0, hn⟩ : ZMod p) ≠ 0) :
    modProb n p (fun r ↦ r ⟨0, hn⟩ ≠ 0 ∧ ∃ μ : ZMod p, ∀ i : Fin n, (y i : ZMod p) = μ * r i) ≤
      1 / (p : ℝ) ^ (n - 1) := by
  classical
  have _ : Fact p.Prime := ⟨hp⟩
  rw [modProb_eq_card_div hp.pos]
  let S := Finset.univ.filter fun r : Fin n → ZMod p ↦
    r ⟨0, hn⟩ ≠ 0 ∧ ∃ μ : ZMod p, ∀ i : Fin n, (y i : ZMod p) = μ * r i
  have hinj : Set.InjOn (fun r : Fin n → ZMod p ↦ r ⟨0, hn⟩) (S : Set (Fin n → ZMod p)) := by
    intro r₁ hr₁ r₂ hr₂ hr0
    simp only [S, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hr₁ hr₂
    rcases hr₁ with ⟨hr₁0, μ₁, hμ₁⟩
    rcases hr₂ with ⟨hr₂0, μ₂, hμ₂⟩
    have hμeq : μ₁ = μ₂ := by
      have h1 := hμ₁ ⟨0, hn⟩
      have h2 := hμ₂ ⟨0, hn⟩
      dsimp only at hr0
      rw [hr0] at h1
      exact mul_right_cancel₀ hr₂0 (h1.symm.trans h2)
    have hμne : μ₁ ≠ 0 := by
      intro h0
      have h1 := hμ₁ ⟨0, hn⟩
      rw [h0, zero_mul] at h1
      exact hy0 h1
    ext i
    have h1 := hμ₁ i
    have h2 := hμ₂ i
    rw [← hμeq] at h2
    exact mul_left_cancel₀ hμne (h1.symm.trans h2)
  have hcard : S.card ≤ p := by
    calc
      S.card ≤ (Finset.univ : Finset (ZMod p)).card :=
        Finset.card_le_card_of_injOn (fun r ↦ r ⟨0, hn⟩) (fun _ _ ↦ Finset.mem_univ _) hinj
      _ = p := ZMod.card p
  have hcast : (S.card : ℝ) ≤ (p : ℝ) := by exact_mod_cast hcard
  have hppos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hpow : (p : ℝ) ^ n = (p : ℝ) * (p : ℝ) ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
  change (S.card : ℝ) / (p : ℝ) ^ n ≤ 1 / (p : ℝ) ^ (n - 1)
  calc
    (S.card : ℝ) / (p : ℝ) ^ n ≤ (p : ℝ) / (p : ℝ) ^ n := by gcongr
    _ = 1 / (p : ℝ) ^ (n - 1) := by rw [hpow]; field_simp [hppos.ne']

/-- Finite-sample Proposition 4.5 (`prop:event-1`, `main.tex:1075-1109`): for `n ≥ 1`, prime `p`
with `2 ^ n < p`, and `R > 0`, the probability that `p ∣ a₁` or `L` contains a nonzero vector
shorter than `p^{(n-1)/n}` is at most
`((p^{(n-1)/n} + √n)^n · unitBallVol n) / p^{n-1} + 1 / p + n · p / R`. -/
theorem prop_event_1_bound {n R p : ℕ} (hn : 0 < n) (hR : 0 < R) (hp : Nat.Prime p)
    (hp_gt : 2 ^ n < p) :
    unifProb n R (fun a ↦
      (p : ℤ) ∣ a ⟨0, hn⟩ ∨
        ∃ v ∈ modLattice a p, v ≠ 0 ∧
          ‖intToEuclidean v‖ < (p : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ))) ≤
      (((p : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ)) + Real.sqrt (n : ℝ)) ^ n * unitBallVol n) /
          (p : ℝ) ^ (n - 1) +
        1 / (p : ℝ) + (n : ℝ) * (p : ℝ) / (R : ℝ) := by
  classical
  have _ : Fact p.Prime := ⟨hp⟩
  have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  let rad : ℝ := (p : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ))
  have hrad_lt_half : rad < (p : ℝ) / 2 := by
    have h2 : (2 : ℝ) < (p : ℝ) ^ ((1 : ℝ) / (n : ℝ)) := by
      have hpow : (2 : ℝ) ^ n < (p : ℝ) := by exact_mod_cast hp_gt
      have h1 : (2 : ℝ) = ((2 : ℝ) ^ n) ^ ((1 : ℝ) / (n : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two,
          mul_one_div_cancel (Nat.cast_ne_zero.mpr hn.ne'), Real.rpow_one]
      rw [h1]
      exact Real.rpow_lt_rpow (by positivity) hpow (by positivity)
    have hprod : rad * (p : ℝ) ^ ((1 : ℝ) / (n : ℝ)) = (p : ℝ) := by
      dsimp only [rad]
      rw [← Real.rpow_add hpR]
      have : ((n : ℝ) - 1) / (n : ℝ) + 1 / (n : ℝ) = 1 := by
        field_simp [Nat.cast_ne_zero.mpr hn.ne']; ring
      rw [this, Real.rpow_one]
    have hrad_pos : 0 < rad := Real.rpow_pos_of_pos hpR _
    nlinarith
  let Q : (Fin n → ZMod p) → Prop := fun r ↦
    r ⟨0, hn⟩ = 0 ∨
      ∃ y ∈ intBallFinset n rad, (y ⟨0, hn⟩ : ZMod p) ≠ 0 ∧
        (r ⟨0, hn⟩ ≠ 0 ∧ ∃ μ : ZMod p, ∀ i : Fin n, (y i : ZMod p) = μ * r i)
  have himp : ∀ a : Fin n → ℤ,
      ((p : ℤ) ∣ a ⟨0, hn⟩ ∨ ∃ v ∈ modLattice a p, v ≠ 0 ∧ ‖intToEuclidean v‖ < rad) →
      Q (fun i ↦ (a i : ZMod p)) := by
    intro a ha
    rcases ha with hdvd | ⟨v, hv, hv0, hnorm⟩
    · left
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd (a ⟨0, hn⟩) p).mpr hdvd
    · by_cases hdvd : (p : ℤ) ∣ a ⟨0, hn⟩
      · left
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd (a ⟨0, hn⟩) p).mpr hdvd
      · right
        have hr0 : (a ⟨0, hn⟩ : ZMod p) ≠ 0 := fun h ↦
          hdvd ((ZMod.intCast_zmod_eq_zero_iff_dvd (a ⟨0, hn⟩) p).mp h)
        rw [mem_modLattice_iff] at hv
        rcases hv with ⟨μ, hμ⟩
        have hμ_zmod : ∀ i : Fin n, (v i : ZMod p) = (μ : ZMod p) * (a i : ZMod p) := by
          intro i
          have h1 := (ZMod.intCast_eq_intCast_iff (v i) (μ * a i) p).mpr (hμ i)
          simpa using h1
        have hv0_zmod : (v ⟨0, hn⟩ : ZMod p) ≠ 0 := by
          intro hzero
          have hμ0 : (μ : ZMod p) = 0 := by
            have := hμ_zmod ⟨0, hn⟩
            rw [hzero] at this
            exact (mul_eq_zero.mp this.symm).resolve_right hr0
          apply hv0
          ext i
          have hvi_z : (v i : ZMod p) = 0 := by rw [hμ_zmod i, hμ0, zero_mul]
          have hdvd_i : (p : ℤ) ∣ v i := (ZMod.intCast_zmod_eq_zero_iff_dvd (v i) p).mp hvi_z
          by_contra hvi_ne
          have hge : (p : ℤ) ≤ |v i| := by
            refine Int.le_of_dvd (abs_pos.mpr hvi_ne) ?_
            rcases abs_choice (v i) with h | h <;> rw [h]
            · exact hdvd_i
            · exact hdvd_i.neg_right
          have hcoord : |(v i : ℝ)| ≤ ‖intToEuclidean v‖ := by
            have hsq : (v i : ℝ) ^ 2 ≤ ‖intToEuclidean v‖ ^ 2 := by
              rw [norm_sq_intToEuclidean, dotProduct]
              have hle := Finset.single_le_sum (fun k _ ↦ mul_self_nonneg (v k)) (Finset.mem_univ i)
              have hcast : ((v i * v i : ℤ) : ℝ) ≤ ((∑ k : Fin n, v k * v k : ℤ) : ℝ) := by
                exact_mod_cast hle
              simpa [sq] using hcast
            have := Real.sqrt_le_sqrt hsq
            rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (norm_nonneg _)] at this
          have hgeR : (p : ℝ) ≤ |(v i : ℝ)| := by exact_mod_cast hge
          linarith
        exact ⟨v, mem_intBallFinset_iff.mpr hnorm, hv0_zmod, hr0, (μ : ZMod p), hμ_zmod⟩
  have hmod : modProb n p Q ≤
      ((intBallFinset n rad).card : ℝ) / (p : ℝ) ^ (n - 1) + 1 / (p : ℝ) := by
    have hor := modProb_or_le
      (fun r : Fin n → ZMod p ↦ r ⟨0, hn⟩ = 0)
      (fun r : Fin n → ZMod p ↦ ∃ y ∈ intBallFinset n rad, (y ⟨0, hn⟩ : ZMod p) ≠ 0 ∧
        (r ⟨0, hn⟩ ≠ 0 ∧ ∃ μ : ZMod p, ∀ i : Fin n, (y i : ZMod p) = μ * r i))
    have hzero := modProb_zero_coord hn hp.pos
    have hex :
        modProb n p (fun r ↦ ∃ y ∈ intBallFinset n rad, (y ⟨0, hn⟩ : ZMod p) ≠ 0 ∧
          (r ⟨0, hn⟩ ≠ 0 ∧ ∃ μ : ZMod p, ∀ i : Fin n, (y i : ZMod p) = μ * r i)) ≤
        ((intBallFinset n rad).card : ℝ) / (p : ℝ) ^ (n - 1) := by
      calc
        modProb n p (fun r ↦ ∃ y ∈ intBallFinset n rad, (y ⟨0, hn⟩ : ZMod p) ≠ 0 ∧
            (r ⟨0, hn⟩ ≠ 0 ∧ ∃ μ : ZMod p, ∀ i : Fin n, (y i : ZMod p) = μ * r i))
          ≤ ∑ y ∈ intBallFinset n rad, modProb n p (fun r ↦ (y ⟨0, hn⟩ : ZMod p) ≠ 0 ∧
              (r ⟨0, hn⟩ ≠ 0 ∧ ∃ μ : ZMod p, ∀ i : Fin n, (y i : ZMod p) = μ * r i)) :=
            modProb_exists_le _ _
        _ ≤ ∑ _y ∈ intBallFinset n rad, (1 / (p : ℝ) ^ (n - 1)) := by
            refine Finset.sum_le_sum fun y _ ↦ ?_
            by_cases hy0 : (y ⟨0, hn⟩ : ZMod p) ≠ 0
            · exact (modProb_mono fun _ h ↦ h.2).trans (modProb_primal_single_le hn hp hy0)
            · have hempty : modProb n p (fun r ↦ (y ⟨0, hn⟩ : ZMod p) ≠ 0 ∧
                  (r ⟨0, hn⟩ ≠ 0 ∧ ∃ μ : ZMod p, ∀ i : Fin n, (y i : ZMod p) = μ * r i)) = 0 := by
                rw [modProb_eq_card_div hp.pos]
                simp [hy0]
              rw [hempty]
              positivity
        _ = ((intBallFinset n rad).card : ℝ) / (p : ℝ) ^ (n - 1) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
    linarith
  have hball := card_intBallFinset_le_volume_ball n (R := rad) (Real.rpow_pos_of_pos hpR _).le
  have htrans := (unifProb_mono himp).trans (unifProb_le_modProb_add_tail hR hp.pos Q)
  have hdiv_le : ((intBallFinset n rad).card : ℝ) / (p : ℝ) ^ (n - 1) ≤
      ((rad + Real.sqrt (n : ℝ)) ^ n * unitBallVol n) / (p : ℝ) ^ (n - 1) := by gcongr
  linarith

/-! ### Proposition 4.6 (`prop:event-2`, `main.tex:1112-1163`) -/

/-- Exact modular probability of a nontrivial linear relation `∑ xᵢ rᵢ = 0` in `(ZMod p)ⁿ` is
`1 / p` (`main.tex:1155-1157`). -/
private theorem modProb_linear_eq_zero {n : ℕ} {p : ℕ} (hp : Nat.Prime p)
    {c : Fin n → ZMod p} (hc : c ≠ 0) :
    modProb n p (fun r ↦ ∑ i : Fin n, c i * r i = 0) = 1 / (p : ℝ) := by
  classical
  have _ : Fact p.Prime := ⟨hp⟩
  have ⟨j₀, hj₀⟩ : ∃ j₀ : Fin n, c j₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hc (funext h)
  have hn : 1 ≤ n :=
    Nat.succ_le_of_lt (Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact Fin.elim0 j₀)
  rw [modProb_eq_card_div hp.pos]
  let e : {r : Fin n → ZMod p // ∑ i : Fin n, c i * r i = 0} ≃
      ({i : Fin n // i ≠ j₀} → ZMod p) :=
    { toFun := fun r i ↦ r.1 i.1
      invFun := fun f ↦
        ⟨fun i ↦ if hi : i = j₀ then
            -(c j₀)⁻¹ * ∑ k : {k : Fin n // k ≠ j₀}, c k.1 * f k
          else f ⟨i, hi⟩, by
          rw [Fintype.sum_eq_add_sum_subtype_ne _ j₀]
          simp only [↓reduceDIte]
          have hrest :
              (∑ k : {k : Fin n // k ≠ j₀}, c k.1 *
                (if hk : k.1 = j₀ then
                  -(c j₀)⁻¹ * ∑ m : {m : Fin n // m ≠ j₀}, c m.1 * f m
                else f ⟨k.1, hk⟩)) =
              ∑ k : {k : Fin n // k ≠ j₀}, c k.1 * f k :=
            Finset.sum_congr rfl fun k _ ↦ by simp only [k.2, ↓reduceDIte]
          rw [hrest, ← mul_assoc, mul_neg, mul_inv_cancel₀ hj₀, neg_one_mul, neg_add_cancel]⟩
      left_inv := fun ⟨r, hr⟩ ↦ by
        apply Subtype.ext
        ext i
        by_cases hi : i = j₀
        · subst hi
          simp only [↓reduceDIte]
          rw [Fintype.sum_eq_add_sum_subtype_ne _ i] at hr
          have h1 : c i * r i = -(∑ k : {k : Fin n // k ≠ i}, c k.1 * r k.1) :=
            eq_neg_of_add_eq_zero_left hr
          have h2 := congrArg (fun x ↦ (c i)⁻¹ * x) h1
          rw [inv_mul_cancel_left₀ hj₀, mul_neg] at h2
          simpa [neg_mul] using h2.symm
        · simp only [hi, ↓reduceDIte]
      right_inv := fun f ↦ by
        ext ⟨i, hi⟩
        simp only [hi, ↓reduceDIte] }
  have hcard :
      (Finset.univ.filter fun r : Fin n → ZMod p ↦ ∑ i : Fin n, c i * r i = 0).card =
        p ^ (n - 1) := by
    have h1 :
        (Finset.univ.filter fun r : Fin n → ZMod p ↦ ∑ i : Fin n, c i * r i = 0).card =
          Fintype.card {r : Fin n → ZMod p // ∑ i : Fin n, c i * r i = 0} :=
      (Fintype.card_subtype _).symm
    rw [h1, Fintype.card_congr e, Fintype.card_pi, Finset.prod_const, ZMod.card,
      Finset.card_univ, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  rw [hcard, Nat.cast_pow]
  have hppos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hpow : (p : ℝ) ^ n = (p : ℝ) * (p : ℝ) ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
  rw [hpow]
  field_simp [hppos.ne']

/-- Finite-sample Proposition 4.6 (`prop:event-2`, `main.tex:1112-1163`): for `n ≥ 2`, prime `p`,
and `R > 0`, the probability that `p ∣ a₁` or `L†` contains a nonzero vector shorter than
`p^{-(n-1)/n}` is at most
`((2 p^{1/n} + 1) / p) · (p^{1/n} + √(n - 1))^{n - 1} · unitBallVol (n - 1) + 1 / p + n · p / R`. -/
theorem prop_event_2_bound {n R p : ℕ} (hn : 2 ≤ n) (hR : 0 < R) (hp : Nat.Prime p) :
    let hn0 : 0 < n := by omega
    unifProb n R (fun a ↦
      (p : ℤ) ∣ a ⟨0, hn0⟩ ∨
        ∃ y ∈ modLatticeDual a p, y ≠ 0 ∧
          ‖y‖ < (p : ℝ) ^ (-(((n : ℝ) - 1) / (n : ℝ)))) ≤
      ((2 * (p : ℝ) ^ ((1 : ℝ) / (n : ℝ)) + 1) / (p : ℝ)) *
          (((p : ℝ) ^ ((1 : ℝ) / (n : ℝ)) + Real.sqrt ((n - 1 : ℕ) : ℝ)) ^ (n - 1) *
            unitBallVol (n - 1)) +
        1 / (p : ℝ) + (n : ℝ) * (p : ℝ) / (R : ℝ) := by
  classical
  intro hn0
  have _ : Fact p.Prime := ⟨hp⟩
  have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  let rad : ℝ := (p : ℝ) ^ ((1 : ℝ) / (n : ℝ))
  have hrad_pos : 0 < rad := Real.rpow_pos_of_pos hpR _
  let K : ℤ := ⌊rad⌋
  have hK_nonneg : 0 ≤ K := Int.floor_nonneg.mpr hrad_pos.le
  let xVec : ℤ → (Fin (n - 1) → ℤ) → (Fin n → ℤ) := fun k s i ↦
    if hi : i.val = 0 then k else s ⟨i.val - 1, by omega⟩
  let indexSet : Finset (ℤ × (Fin (n - 1) → ℤ)) :=
    (Finset.Icc (-K) K) ×ˢ (intBallFinset (n - 1) rad)
  let Q : (Fin n → ZMod p) → Prop := fun r ↦
    r ⟨0, hn0⟩ = 0 ∨
      ∃ ks ∈ indexSet,
        (fun i : Fin n ↦ (xVec ks.1 ks.2 i : ZMod p)) ≠ 0 ∧
          ∑ i : Fin n, (xVec ks.1 ks.2 i : ZMod p) * r i = 0
  have himp : ∀ a : Fin n → ℤ,
      ((p : ℤ) ∣ a ⟨0, hn0⟩ ∨
        ∃ y ∈ modLatticeDual a p, y ≠ 0 ∧
          ‖y‖ < (p : ℝ) ^ (-(((n : ℝ) - 1) / (n : ℝ)))) →
      Q (fun i ↦ (a i : ZMod p)) := by
    intro a ha
    rcases ha with hdvd | ⟨y, hy, hy0, hnorm⟩
    · left
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd (a ⟨0, hn0⟩) p).mpr hdvd
    · by_cases hdvd : (p : ℤ) ∣ a ⟨0, hn0⟩
      · left
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd (a ⟨0, hn0⟩) p).mpr hdvd
      · right
        obtain ⟨x, hy_eq, hsum_dvd⟩ := (mem_modLatticeDual_iff hp.pos).mp hy
        have hsum_mod : ∑ i : Fin n, x i * a i ≡ 0 [ZMOD (p : ℤ)] :=
          Int.modEq_zero_iff_dvd.mpr hsum_dvd
        have hx_norm : ‖intToEuclidean x‖ < rad := by
          have hnorm_y : ‖y‖ = ‖intToEuclidean x‖ / (p : ℝ) := by
            rw [hy_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hpR),
              one_div_mul_eq_div]
          rw [hnorm_y, div_lt_iff₀ hpR] at hnorm
          have hmul_eq : (p : ℝ) ^ (-(((n : ℝ) - 1) / (n : ℝ))) * (p : ℝ) = rad := by
            dsimp only [rad]
            conv_lhs => arg 2; rw [← Real.rpow_one (p : ℝ)]
            rw [← Real.rpow_add hpR]
            congr 1
            have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0.ne'
            field_simp [hnR]
            ring
          linarith
        have hx0_mem : x ⟨0, hn0⟩ ∈ Finset.Icc (-K) K := by
          have hcoord : |(x ⟨0, hn0⟩ : ℝ)| ≤ ‖intToEuclidean x‖ := by
            have hsq : (x ⟨0, hn0⟩ : ℝ) ^ 2 ≤ ‖intToEuclidean x‖ ^ 2 := by
              rw [norm_sq_intToEuclidean, dotProduct]
              have hle := Finset.single_le_sum (fun k _ ↦ mul_self_nonneg (x k))
                (Finset.mem_univ ⟨0, hn0⟩)
              have hcast : ((x ⟨0, hn0⟩ * x ⟨0, hn0⟩ : ℤ) : ℝ) ≤
                  ((∑ k : Fin n, x k * x k : ℤ) : ℝ) := by exact_mod_cast hle
              simpa [sq] using hcast
            have := Real.sqrt_le_sqrt hsq
            rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (norm_nonneg _)] at this
          have hlt : |(x ⟨0, hn0⟩ : ℝ)| < rad := hcoord.trans_lt hx_norm
          have h1 : (x ⟨0, hn0⟩ : ℝ) ≤ rad := (abs_lt.mp hlt).2.le
          have h2 : (-(x ⟨0, hn0⟩) : ℝ) ≤ rad := by linarith [(abs_lt.mp hlt).1]
          rw [Finset.mem_Icc]
          have hle1 : x ⟨0, hn0⟩ ≤ K := Int.le_floor.mpr h1
          have hle2 : -x ⟨0, hn0⟩ ≤ K := Int.le_floor.mpr (by simpa using h2)
          omega
        let s : Fin (n - 1) → ℤ := fun j ↦ x ⟨j.val + 1, by omega⟩
        have hs_mem : s ∈ intBallFinset (n - 1) rad := by
          rw [mem_intBallFinset_iff]
          have hsq : ‖intToEuclidean s‖ ^ 2 ≤ ‖intToEuclidean x‖ ^ 2 := by
            rw [norm_sq_intToEuclidean, norm_sq_intToEuclidean, dotProduct, dotProduct]
            have hle : ∑ j : Fin (n - 1), s j * s j ≤ ∑ i : Fin n, x i * x i := by
              let f : Fin (n - 1) ↪ Fin n :=
                ⟨fun j ↦ ⟨j.val + 1, by omega⟩, fun j₁ j₂ h ↦ by
                  ext; have := congrArg Fin.val h; dsimp at this; omega⟩
              have hsum_img : ∑ j : Fin (n - 1), s j * s j =
                  ∑ i ∈ Finset.univ.map f, x i * x i := by
                rw [Finset.sum_map]
                rfl
              rw [hsum_img]
              exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                fun i _ _ ↦ mul_self_nonneg (x i)
            exact_mod_cast hle
          have hle_norm : ‖intToEuclidean s‖ ≤ ‖intToEuclidean x‖ := by
            have := Real.sqrt_le_sqrt hsq
            rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at this
          exact hle_norm.trans_lt hx_norm
        have hxVec_eq : xVec (x ⟨0, hn0⟩) s = x := by
          ext i
          by_cases hi : i.val = 0
          · have hi0 : i = ⟨0, hn0⟩ := Fin.ext hi
            subst hi0
            simp [xVec]
          · simp only [xVec, hi, ↓reduceDIte, s]
            congr 1
            ext
            dsimp
            omega
        have hx_zmod_ne : (fun i : Fin n ↦ (x i : ZMod p)) ≠ 0 := by
          intro hz
          have hx_ne : x ≠ 0 := by
            intro h0
            apply hy0
            rw [hy_eq, h0, map_zero, smul_zero]
          have ⟨i, hi⟩ : ∃ i : Fin n, x i ≠ 0 := by
            by_contra h
            push Not at h
            exact hx_ne (funext h)
          have hzi : (x i : ZMod p) = 0 := congr_fun hz i
          have hdvd_i : (p : ℤ) ∣ x i := (ZMod.intCast_zmod_eq_zero_iff_dvd (x i) p).mp hzi
          have hge : (p : ℤ) ≤ |x i| := by
            refine Int.le_of_dvd (abs_pos.mpr hi) ?_
            rcases abs_choice (x i) with h | h <;> rw [h]
            · exact hdvd_i
            · exact hdvd_i.neg_right
          have hcoord : |(x i : ℝ)| ≤ ‖intToEuclidean x‖ := by
            have hsq : (x i : ℝ) ^ 2 ≤ ‖intToEuclidean x‖ ^ 2 := by
              rw [norm_sq_intToEuclidean, dotProduct]
              have hle := Finset.single_le_sum (fun k _ ↦ mul_self_nonneg (x k)) (Finset.mem_univ i)
              have hcast : ((x i * x i : ℤ) : ℝ) ≤ ((∑ k : Fin n, x k * x k : ℤ) : ℝ) := by
                exact_mod_cast hle
              simpa [sq] using hcast
            have := Real.sqrt_le_sqrt hsq
            rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (norm_nonneg _)] at this
          have hgeR : (p : ℝ) ≤ |(x i : ℝ)| := by exact_mod_cast hge
          have hrad_lt_p : rad < (p : ℝ) := by
            dsimp only [rad]
            have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
            have hexp : (1 : ℝ) / (n : ℝ) < 1 := by
              rw [div_lt_one (Nat.cast_pos.mpr hn0)]
              exact_mod_cast (by omega : 1 < n)
            simpa using Real.rpow_lt_rpow_of_exponent_lt hp1 hexp
          linarith
        have hsum_zmod : ∑ i : Fin n, (x i : ZMod p) * (a i : ZMod p) = 0 := by
          have h1 := (ZMod.intCast_eq_intCast_iff (∑ i : Fin n, x i * a i) 0 p).mpr hsum_mod
          simpa using h1
        refine ⟨(x ⟨0, hn0⟩, s), Finset.mem_product.mpr ⟨hx0_mem, hs_mem⟩, ?_, ?_⟩
        · simpa [hxVec_eq] using hx_zmod_ne
        · simpa [hxVec_eq] using hsum_zmod
  have hmod : modProb n p Q ≤
      (indexSet.card : ℝ) / (p : ℝ) + 1 / (p : ℝ) := by
    have hor := modProb_or_le
      (fun r : Fin n → ZMod p ↦ r ⟨0, hn0⟩ = 0)
      (fun r : Fin n → ZMod p ↦ ∃ ks ∈ indexSet,
        (fun i : Fin n ↦ (xVec ks.1 ks.2 i : ZMod p)) ≠ 0 ∧
          ∑ i : Fin n, (xVec ks.1 ks.2 i : ZMod p) * r i = 0)
    have hzero := modProb_zero_coord hn0 hp.pos
    have hex :
        modProb n p (fun r ↦ ∃ ks ∈ indexSet,
          (fun i : Fin n ↦ (xVec ks.1 ks.2 i : ZMod p)) ≠ 0 ∧
            ∑ i : Fin n, (xVec ks.1 ks.2 i : ZMod p) * r i = 0) ≤
        (indexSet.card : ℝ) / (p : ℝ) := by
      calc
        modProb n p (fun r ↦ ∃ ks ∈ indexSet,
            (fun i : Fin n ↦ (xVec ks.1 ks.2 i : ZMod p)) ≠ 0 ∧
              ∑ i : Fin n, (xVec ks.1 ks.2 i : ZMod p) * r i = 0)
          ≤ ∑ ks ∈ indexSet, modProb n p (fun r ↦
              (fun i : Fin n ↦ (xVec ks.1 ks.2 i : ZMod p)) ≠ 0 ∧
                ∑ i : Fin n, (xVec ks.1 ks.2 i : ZMod p) * r i = 0) :=
            modProb_exists_le _ _
        _ ≤ ∑ _ks ∈ indexSet, (1 / (p : ℝ)) := by
            refine Finset.sum_le_sum fun ks _ ↦ ?_
            by_cases hc : (fun i : Fin n ↦ (xVec ks.1 ks.2 i : ZMod p)) ≠ 0
            · exact (modProb_mono fun _ h ↦ h.2).trans (modProb_linear_eq_zero hp hc).le
            · have hempty : modProb n p (fun r ↦
                  (fun i : Fin n ↦ (xVec ks.1 ks.2 i : ZMod p)) ≠ 0 ∧
                    ∑ i : Fin n, (xVec ks.1 ks.2 i : ZMod p) * r i = 0) = 0 := by
                rw [modProb_eq_card_div hp.pos]
                simp [hc]
              rw [hempty]
              positivity
        _ = (indexSet.card : ℝ) / (p : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
    linarith
  have hIcc_card : ((Finset.Icc (-K) K).card : ℝ) ≤ 2 * rad + 1 := by
    rw [Int.card_Icc]
    have hnonneg : 0 ≤ K + 1 - -K := by omega
    have hcast : (((K + 1 - -K).toNat : ℕ) : ℝ) = ((K + 1 - -K : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hnonneg
    rw [hcast]
    have hK_le : (K : ℝ) ≤ rad := Int.floor_le rad
    push_cast
    linarith
  have hball := card_intBallFinset_le_volume_ball (n - 1) hrad_pos.le
  have hidx_le : (indexSet.card : ℝ) ≤
      (2 * rad + 1) * ((rad + Real.sqrt ((n - 1 : ℕ) : ℝ)) ^ (n - 1) * unitBallVol (n - 1)) := by
    rw [Finset.card_product, Nat.cast_mul]
    exact mul_le_mul hIcc_card hball (Nat.cast_nonneg _) (by positivity)
  have hdiv_le : (indexSet.card : ℝ) / (p : ℝ) ≤
      ((2 * rad + 1) / (p : ℝ)) *
        ((rad + Real.sqrt ((n - 1 : ℕ) : ℝ)) ^ (n - 1) * unitBallVol (n - 1)) := by
    rw [div_mul_eq_mul_div]
    gcongr
  have htrans := (unifProb_mono himp).trans (unifProb_le_modProb_add_tail hR hp.pos Q)
  linarith

/-! ### Asymptotic `1 - 2^{-Ω(n log n)}` bounds (Propositions 4.5–4.6, Claim 4.4, Lemma 4.3) -/

private theorem logb_two_ge_sixteen {n : ℕ} (hn : 100001 ≤ n) :
    (16 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
  have hpow : (2 : ℝ) ^ (16 : ℝ) ≤ (n : ℝ) := by
    have : (65536 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 65536 ≤ n)
    norm_num
    linarith
  calc
    (16 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (16 : ℝ)) := by
      rw [Real.logb_rpow (by norm_num) (by norm_num)]
    _ ≤ Real.logb 2 (n : ℝ) := Real.logb_le_logb_of_le (by norm_num) (by positivity) hpow

private theorem inv_prime_le_decay {n p : ℕ} (hn : 100001 ≤ n) (hp_ge : (2 * n) ^ n ≤ p) :
    1 / (p : ℝ) ≤ (1 / 4) * (2 : ℝ) ^ (-((n : ℝ) * Real.logb 2 (n : ℝ) / 6)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_ge : (16 : ℝ) ≤ Real.logb 2 (n : ℝ) := logb_two_ge_sixteen hn
  have hnn_eq : (n : ℝ) ^ n = (2 : ℝ) ^ ((n : ℝ) * Real.logb 2 (n : ℝ)) := by
    have hn_eq : (n : ℝ) = (2 : ℝ) ^ Real.logb 2 (n : ℝ) :=
      (Real.rpow_logb (by norm_num) (by norm_num) hn_pos).symm
    conv_lhs => rw [hn_eq]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm]
  have hp_ge_r : (4 : ℝ) * (2 : ℝ) ^ ((n : ℝ) * Real.logb 2 (n : ℝ) / 6) ≤ (p : ℝ) := by
    have hcast : ((2 * n : ℝ) ^ n) ≤ (p : ℝ) := by exact_mod_cast hp_ge
    have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ n := by
      calc
        (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
        _ ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
    have hexp_le : (n : ℝ) * Real.logb 2 (n : ℝ) / 6 ≤ (n : ℝ) * Real.logb 2 (n : ℝ) := by
      have : 0 ≤ (n : ℝ) * Real.logb 2 (n : ℝ) := by positivity
      linarith
    calc
      (4 : ℝ) * (2 : ℝ) ^ ((n : ℝ) * Real.logb 2 (n : ℝ) / 6)
        ≤ (2 : ℝ) ^ n * (2 : ℝ) ^ ((n : ℝ) * Real.logb 2 (n : ℝ)) := by
          exact mul_le_mul h4 (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le)
            (by positivity) (by positivity)
      _ = (2 * (n : ℝ)) ^ n := by rw [← hnn_eq, ← mul_pow]
      _ ≤ (p : ℝ) := hcast
  have hpos1 : (0 : ℝ) < (4 : ℝ) * (2 : ℝ) ^ ((n : ℝ) * Real.logb 2 (n : ℝ) / 6) := by positivity
  have hinv := one_div_le_one_div_of_le hpos1 hp_ge_r
  rw [Real.rpow_neg (by norm_num)]
  calc
    1 / (p : ℝ) ≤ 1 / ((4 : ℝ) * (2 : ℝ) ^ ((n : ℝ) * Real.logb 2 (n : ℝ) / 6)) := hinv
    _ = (1 / 4) * ((2 : ℝ) ^ ((n : ℝ) * Real.logb 2 (n : ℝ) / 6))⁻¹ := by ring

private theorem five_mul_decay_twelve_le_twenty {n : ℕ} (hn : 100001 ≤ n) :
    5 * (2 : ℝ) ^ (-((n : ℝ) * Real.logb 2 (n : ℝ) / 12)) ≤
      (2 : ℝ) ^ (-((n : ℝ) * Real.logb 2 (n : ℝ) / 20)) := by
  have hlog : (16 : ℝ) ≤ Real.logb 2 (n : ℝ) := logb_two_ge_sixteen hn
  have hn_ge : (100001 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h5 : (5 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * Real.logb 2 (n : ℝ) / 30) := by
    have h3 : (3 : ℝ) ≤ (n : ℝ) * Real.logb 2 (n : ℝ) / 30 := by nlinarith
    calc
      (5 : ℝ) ≤ (2 : ℝ) ^ (3 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ ((n : ℝ) * Real.logb 2 (n : ℝ) / 30) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) h3
  calc
    5 * (2 : ℝ) ^ (-((n : ℝ) * Real.logb 2 (n : ℝ) / 12))
      ≤ (2 : ℝ) ^ ((n : ℝ) * Real.logb 2 (n : ℝ) / 30) *
          (2 : ℝ) ^ (-((n : ℝ) * Real.logb 2 (n : ℝ) / 12)) := by gcongr
    _ = (2 : ℝ) ^ ((n : ℝ) * Real.logb 2 (n : ℝ) / 30 +
          (-((n : ℝ) * Real.logb 2 (n : ℝ) / 12))) := (Real.rpow_add (by norm_num) _ _).symm
    _ = (2 : ℝ) ^ (-((n : ℝ) * Real.logb 2 (n : ℝ) / 20)) := by congr 1; ring

private theorem primal_bad_le_two_decay {n R p : ℕ} (hn : 100001 ≤ n) (hR : 0 < R)
    (hp : Nat.Prime p) (hp_ge : (2 * n) ^ n ≤ p)
    (hR_ge : (n : ℝ) * (p : ℝ) * (2 : ℝ) ^ ((n : ℝ) * Real.logb 2 (n : ℝ) / 12) ≤ (R : ℝ)) :
    let hn0 : 0 < n := by omega
    unifProb n R (fun a ↦
      (p : ℤ) ∣ a ⟨0, hn0⟩ ∨
        ∃ v ∈ modLattice a p, v ≠ 0 ∧
          ‖intToEuclidean v‖ < (p : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ))) ≤
      2 * (2 : ℝ) ^ (-((n : ℝ) * Real.logb 2 (n : ℝ) / 12)) := by
  intro hn0
  have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp_gt : 2 ^ n < p := by
    have hlt : 2 ^ n < (2 * n) ^ n := Nat.pow_lt_pow_left (by omega) (by omega)
    exact lt_of_lt_of_le hlt hp_ge
  have hbase := prop_event_1_bound hn0 hR hp hp_gt
  have hrad_ge_sqrt : Real.sqrt (n : ℝ) ≤ (p : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ)) := by
    have hp_ge_r : (2 * (n : ℝ)) ^ n ≤ (p : ℝ) := by exact_mod_cast hp_ge
    have h2n_le : (2 * (n : ℝ)) ≤ (p : ℝ) ^ ((1 : ℝ) / (n : ℝ)) := by
      have h1 : (2 * (n : ℝ)) = ((2 * (n : ℝ)) ^ n) ^ ((1 : ℝ) / (n : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          mul_one_div_cancel (Nat.cast_ne_zero.mpr hn0.ne'), Real.rpow_one]
      rw [h1]
      exact Real.rpow_le_rpow (by positivity) hp_ge_r (by positivity)
    have hle_exp : (1 : ℝ) / (n : ℝ) ≤ ((n : ℝ) - 1) / (n : ℝ) := by
      gcongr
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
      linarith
    have hp_one : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_lt.le
    have hsqrt_le : Real.sqrt (n : ℝ) ≤ 2 * (n : ℝ) := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      have h1 : Real.sqrt (n : ℝ) ≤ (n : ℝ) :=
        Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
      linarith
    exact hsqrt_le.trans (h2n_le.trans (Real.rpow_le_rpow_of_exponent_le hp_one hle_exp))
  have hterm1 :
      (((p : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ)) + Real.sqrt (n : ℝ)) ^ n * unitBallVol n) /
          (p : ℝ) ^ (n - 1) ≤
        (1 / 4) * (2 : ℝ) ^ (-((n : ℝ) * Real.logb 2 (n : ℝ) / 6)) := by
    have hpow_rad : ((p : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ))) ^ n = (p : ℝ) ^ (n - 1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hpR.le,
        div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hn0.ne'), ← Nat.cast_one, ← Nat.cast_sub hn0,
        Real.rpow_natCast]
    have hadd : (p : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ)) + Real.sqrt (n : ℝ) ≤
        2 * (p : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ)) := by linarith
    have hnum :
        ((p : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ)) + Real.sqrt (n : ℝ)) ^ n ≤
          (2 : ℝ) ^ n * (p : ℝ) ^ (n - 1) := by
      calc
        ((p : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ)) + Real.sqrt (n : ℝ)) ^ n
          ≤ (2 * (p : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ))) ^ n :=
            pow_le_pow_left₀ (by positivity) hadd n
        _ = (2 : ℝ) ^ n * ((p : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ))) ^ n := mul_pow _ _ _
        _ = (2 : ℝ) ^ n * (p : ℝ) ^ (n - 1) := by rw [hpow_rad]
    have hvol := four_mul_two_pow_mul_unitBallVol_decay (d := n) (by omega)
    calc
      (((p : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ)) + Real.sqrt (n : ℝ)) ^ n * unitBallVol n) /
          (p : ℝ) ^ (n - 1)
        ≤ ((2 : ℝ) ^ n * (p : ℝ) ^ (n - 1) * unitBallVol n) / (p : ℝ) ^ (n - 1) := by
          gcongr
          exact unitBallVol_nonneg n
      _ = (2 : ℝ) ^ n * unitBallVol n := by
          have hpn : (p : ℝ) ^ (n - 1) ≠ 0 := by positivity
          field_simp [hpn]
      _ ≤ (1 / 4) * (2 : ℝ) ^ (-((n : ℝ) * Real.logb 2 (n : ℝ) / 6)) := by linarith
  have hterm2 := inv_prime_le_decay hn hp_ge
  have hterm3 : (n : ℝ) * (p : ℝ) / (R : ℝ) ≤
      (2 : ℝ) ^ (-((n : ℝ) * Real.logb 2 (n : ℝ) / 12)) := by
    rw [Real.rpow_neg (by norm_num), ← one_div,
      div_le_div_iff₀ (Nat.cast_pos.mpr hR) (by positivity)]
    linarith
  have h6_le_12 : (2 : ℝ) ^ (-((n : ℝ) * Real.logb 2 (n : ℝ) / 6)) ≤
      (2 : ℝ) ^ (-((n : ℝ) * Real.logb 2 (n : ℝ) / 12)) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hlog := logb_two_ge_sixteen hn
    have : 0 ≤ (n : ℝ) * Real.logb 2 (n : ℝ) := by positivity
    linarith
  have hpos12 : (0 : ℝ) ≤ (2 : ℝ) ^ (-((n : ℝ) * Real.logb 2 (n : ℝ) / 12)) := by positivity
  linarith

private theorem dual_bad_le_three_decay {n R p : ℕ} (hn : 100001 ≤ n) (hR : 0 < R)
    (hp : Nat.Prime p) (hp_ge : (2 * n) ^ n ≤ p)
    (hR_ge : (n : ℝ) * (p : ℝ) * (2 : ℝ) ^ ((n : ℝ) * Real.logb 2 (n : ℝ) / 12) ≤ (R : ℝ)) :
    let hn0 : 0 < n := by omega
    unifProb n R (fun a ↦
      (p : ℤ) ∣ a ⟨0, hn0⟩ ∨
        ∃ y ∈ modLatticeDual a p, y ≠ 0 ∧
          ‖y‖ < (p : ℝ) ^ (-(((n : ℝ) - 1) / (n : ℝ)))) ≤
      3 * (2 : ℝ) ^ (-((n : ℝ) * Real.logb 2 (n : ℝ) / 12)) := by
  intro hn0
  have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hbase := prop_event_2_bound (by omega : 2 ≤ n) hR hp
  let rad : ℝ := (p : ℝ) ^ ((1 : ℝ) / (n : ℝ))
  have h2n_le : (2 * (n : ℝ)) ≤ rad := by
    have hp_ge_r : (2 * (n : ℝ)) ^ n ≤ (p : ℝ) := by exact_mod_cast hp_ge
    have h1 : (2 * (n : ℝ)) = ((2 * (n : ℝ)) ^ n) ^ ((1 : ℝ) / (n : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        mul_one_div_cancel (Nat.cast_ne_zero.mpr hn0.ne'), Real.rpow_one]
    rw [h1]
    exact Real.rpow_le_rpow (by positivity) hp_ge_r (by positivity)
  have hrad_ge1 : (1 : ℝ) ≤ rad := by
    have : (1 : ℝ) ≤ 2 * (n : ℝ) := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      linarith
    linarith
  have hrad_ge_sqrt : Real.sqrt ((n - 1 : ℕ) : ℝ) ≤ rad := by
    have h1 : Real.sqrt ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
      have hle : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by
        have hnat : n - 1 ≤ n * n := le_trans (Nat.sub_le n 1) (Nat.le_mul_self n)
        exact_mod_cast (by simpa [sq] using hnat)
      exact Real.sqrt_le_iff.mpr ⟨by positivity, hle⟩
    linarith
  have hterm1 :
      ((2 * rad + 1) / (p : ℝ)) *
          ((rad + Real.sqrt ((n - 1 : ℕ) : ℝ)) ^ (n - 1) * unitBallVol (n - 1)) ≤
        (2 : ℝ) ^ (-((n : ℝ) * Real.logb 2 (n : ℝ) / 12)) := by
    have hrad_pow : rad * rad ^ (n - 1) = (p : ℝ) := by
      rw [← pow_succ', Nat.sub_add_cancel hn0]
      dsimp only [rad]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hpR.le,
        one_div_mul_cancel (Nat.cast_ne_zero.mpr hn0.ne'), Real.rpow_one]
    have h1 : 2 * rad + 1 ≤ 4 * rad := by linarith
    have h2 :
        (rad + Real.sqrt ((n - 1 : ℕ) : ℝ)) ^ (n - 1) ≤ (2 : ℝ) ^ (n - 1) * rad ^ (n - 1) := by
      calc
        (rad + Real.sqrt ((n - 1 : ℕ) : ℝ)) ^ (n - 1)
          ≤ (2 * rad) ^ (n - 1) := pow_le_pow_left₀ (by positivity) (by linarith) _
        _ = (2 : ℝ) ^ (n - 1) * rad ^ (n - 1) := mul_pow _ _ _
    have hvol := four_mul_two_pow_mul_unitBallVol_decay (d := n - 1) (by omega)
    have hexp_cmp : (n : ℝ) * Real.logb 2 (n : ℝ) / 12 ≤
        ((n - 1 : ℕ) : ℝ) * Real.logb 2 ((n - 1 : ℕ) : ℝ) / 6 := by
      have hlog_n : (16 : ℝ) ≤ Real.logb 2 (n : ℝ) := logb_two_ge_sixteen hn
      have hhalf_le : (n : ℝ) / 2 ≤ ((n - 1 : ℕ) : ℝ) := by
        have h2 : n ≤ 2 * (n - 1) := by omega
        have h2' : (n : ℝ) ≤ 2 * ((n - 1 : ℕ) : ℝ) := by exact_mod_cast h2
        linarith
      have h34_le : 3 * (n : ℝ) / 4 ≤ ((n - 1 : ℕ) : ℝ) := by
        have h4 : 3 * n ≤ 4 * (n - 1) := by omega
        have h4' : 3 * (n : ℝ) ≤ 4 * ((n - 1 : ℕ) : ℝ) := by exact_mod_cast h4
        linarith
      have hlog_sub : Real.logb 2 (n : ℝ) - 1 ≤ Real.logb 2 ((n - 1 : ℕ) : ℝ) := by
        have hdiv : Real.logb 2 ((n : ℝ) / 2) = Real.logb 2 (n : ℝ) - 1 := by
          rw [Real.logb_div (by positivity) (by norm_num), Real.logb_self_eq_one (by norm_num)]
        rw [← hdiv]
        exact Real.logb_le_logb_of_le (by norm_num) (by positivity) hhalf_le
      have hlog_frac : 3 * Real.logb 2 (n : ℝ) / 4 ≤ Real.logb 2 ((n - 1 : ℕ) : ℝ) := by linarith
      nlinarith [show (0 : ℝ) ≤ (n : ℝ) by positivity]
    calc
      ((2 * rad + 1) / (p : ℝ)) *
          ((rad + Real.sqrt ((n - 1 : ℕ) : ℝ)) ^ (n - 1) * unitBallVol (n - 1))
        ≤ ((4 * rad) / (p : ℝ)) *
            (((2 : ℝ) ^ (n - 1) * rad ^ (n - 1)) * unitBallVol (n - 1)) := by
          gcongr
          · exact mul_nonneg (by positivity) (unitBallVol_nonneg (n - 1))
          · exact unitBallVol_nonneg (n - 1)
      _ = 4 * (2 : ℝ) ^ (n - 1) * unitBallVol (n - 1) * ((rad * rad ^ (n - 1)) / (p : ℝ)) := by
          ring
      _ = 4 * (2 : ℝ) ^ (n - 1) * unitBallVol (n - 1) := by
          rw [hrad_pow, div_self hpR.ne', mul_one]
      _ ≤ (2 : ℝ) ^ (-(((n - 1 : ℕ) : ℝ) * Real.logb 2 ((n - 1 : ℕ) : ℝ) / 6)) := hvol
      _ ≤ (2 : ℝ) ^ (-((n : ℝ) * Real.logb 2 (n : ℝ) / 12)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hterm2 := inv_prime_le_decay hn hp_ge
  have hterm3 : (n : ℝ) * (p : ℝ) / (R : ℝ) ≤
      (2 : ℝ) ^ (-((n : ℝ) * Real.logb 2 (n : ℝ) / 12)) := by
    rw [Real.rpow_neg (by norm_num), ← one_div,
      div_le_div_iff₀ (Nat.cast_pos.mpr hR) (by positivity)]
    linarith
  have h6_le_12 : (2 : ℝ) ^ (-((n : ℝ) * Real.logb 2 (n : ℝ) / 6)) ≤
      (2 : ℝ) ^ (-((n : ℝ) * Real.logb 2 (n : ℝ) / 12)) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hlog := logb_two_ge_sixteen hn
    have : 0 ≤ (n : ℝ) * Real.logb 2 (n : ℝ) := by positivity
    linarith
  have hpos12 : (0 : ℝ) ≤ (2 : ℝ) ^ (-((n : ℝ) * Real.logb 2 (n : ℝ) / 12)) := by positivity
  dsimp only [rad] at hterm1
  dsimp only at hbase
  linarith

/-- Asymptotic Proposition 4.5 (`prop:event-1`, `main.tex:1075-1077`): for `n ≥ 100001`, prime
`p ≥ (2n)^n`, and `R ≥ n · p · 2^{n log₂ n / 12}`, the probability that `p ∣ a₁` or `L` has a
nonzero vector shorter than `p^{(n-1)/n}` is at most `2^{-(n log₂ n / 20)}`. -/
theorem prop_event_1 {n R p : ℕ} (hn : 100001 ≤ n) (hR : 0 < R) (hp : Nat.Prime p)
    (hp_ge : (2 * n) ^ n ≤ p)
    (hR_ge : (n : ℝ) * (p : ℝ) * (2 : ℝ) ^ ((n : ℝ) * Real.logb 2 (n : ℝ) / 12) ≤ (R : ℝ)) :
    let hn0 : 0 < n := by omega
    unifProb n R (fun a ↦
      (p : ℤ) ∣ a ⟨0, hn0⟩ ∨
        ∃ v ∈ modLattice a p, v ≠ 0 ∧
          ‖intToEuclidean v‖ < (p : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ))) ≤
      (2 : ℝ) ^ (-((n : ℝ) * Real.logb 2 (n : ℝ) / 20)) := by
  have h1 := primal_bad_le_two_decay hn hR hp hp_ge hR_ge
  have h2 := five_mul_decay_twelve_le_twenty hn
  have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ (-((n : ℝ) * Real.logb 2 (n : ℝ) / 12)) := by positivity
  linarith

/-- Asymptotic Proposition 4.6 (`prop:event-2`, `main.tex:1112-1114`): for `n ≥ 100001`, prime
`p ≥ (2n)^n`, and `R ≥ n · p · 2^{n log₂ n / 12}`, the probability that `p ∣ a₁` or `L†` has a
nonzero vector shorter than `p^{-(n-1)/n}` is at most `2^{-(n log₂ n / 20)}`. -/
theorem prop_event_2 {n R p : ℕ} (hn : 100001 ≤ n) (hR : 0 < R) (hp : Nat.Prime p)
    (hp_ge : (2 * n) ^ n ≤ p)
    (hR_ge : (n : ℝ) * (p : ℝ) * (2 : ℝ) ^ ((n : ℝ) * Real.logb 2 (n : ℝ) / 12) ≤ (R : ℝ)) :
    let hn0 : 0 < n := by omega
    unifProb n R (fun a ↦
      (p : ℤ) ∣ a ⟨0, hn0⟩ ∨
        ∃ y ∈ modLatticeDual a p, y ≠ 0 ∧
          ‖y‖ < (p : ℝ) ^ (-(((n : ℝ) - 1) / (n : ℝ)))) ≤
      (2 : ℝ) ^ (-((n : ℝ) * Real.logb 2 (n : ℝ) / 20)) := by
  have h1 := dual_bad_le_three_decay hn hR hp hp_ge hR_ge
  have h2 := five_mul_decay_twelve_le_twenty hn
  have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ (-((n : ℝ) * Real.logb 2 (n : ℝ) / 12)) := by positivity
  linarith

/-- Combined high-probability bound for `IsGoodModLattice`: with probability at least
`1 - 2^{-(n log₂ n / 20)}`, `p ∤ a₁`, `λ₁(L) ≥ p^{(n-1)/n}`, and `λ₁(L†) ≥ p^{-(n-1)/n}`. -/
theorem unifProb_isGoodModLattice_ge {n R p : ℕ} (hn : 100001 ≤ n) (hR : 0 < R)
    (hp : Nat.Prime p) (hp_ge : (2 * n) ^ n ≤ p)
    (hR_ge : (n : ℝ) * (p : ℝ) * (2 : ℝ) ^ ((n : ℝ) * Real.logb 2 (n : ℝ) / 12) ≤ (R : ℝ)) :
    let hn0 : 0 < n := by omega
    1 - (2 : ℝ) ^ (-((n : ℝ) * Real.logb 2 (n : ℝ) / 20)) ≤
      unifProb n R (IsGoodModLattice hn0 p) := by
  intro hn0
  have hnot_le : unifProb n R (fun a ↦ ¬ IsGoodModLattice hn0 p a) ≤
      (2 : ℝ) ^ (-((n : ℝ) * Real.logb 2 (n : ℝ) / 20)) := by
    have himp : ∀ a : Fin n → ℤ, ¬ IsGoodModLattice hn0 p a →
        ((p : ℤ) ∣ a ⟨0, hn0⟩ ∨
          ∃ v ∈ modLattice a p, v ≠ 0 ∧
            ‖intToEuclidean v‖ < (p : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ))) ∨
        ((p : ℤ) ∣ a ⟨0, hn0⟩ ∨
          ∃ y ∈ modLatticeDual a p, y ≠ 0 ∧
            ‖y‖ < (p : ℝ) ^ (-(((n : ℝ) - 1) / (n : ℝ)))) := by
      intro a h
      by_cases hdvd : (p : ℤ) ∣ a ⟨0, hn0⟩
      · exact Or.inl (Or.inl hdvd)
      · by_cases h1 : ∀ v ∈ modLattice a p, v ≠ 0 →
            (p : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ)) ≤ ‖intToEuclidean v‖
        · right
          right
          by_contra h2
          push Not at h2
          exact h ⟨hdvd, h1, h2⟩
        · left
          right
          push Not at h1
          exact h1
    have h1 := primal_bad_le_two_decay hn hR hp hp_ge hR_ge
    have h2 := dual_bad_le_three_decay hn hR hp hp_ge hR_ge
    have h5 := five_mul_decay_twelve_le_twenty hn
    have hcomb := (unifProb_mono (Γ := R) himp).trans (unifProb_or_le (Γ := R) _ _)
    dsimp only at h1 h2
    linarith
  have hcompl := unifProb_not (n := n) hR (IsGoodModLattice hn0 p)
  linarith

/-- Claim 4.4 (`event1`, `main.tex:1030-1037`): with probability at least
`1 - 2^{-(n log₂ n / 20)}` over `a ∈ {1, …, R}ⁿ`, EVERY linearly independent basis `b` of
`modLatticeReal a p` satisfies `‖b*ₙ‖ ≤ Vol(L)^{1/n} ≤ ‖b*₁‖`. -/
theorem claim_event1 {n R p : ℕ} (hn : 100001 ≤ n) (hR : 0 < R) (hp : Nat.Prime p)
    (hp_ge : (2 * n) ^ n ≤ p)
    (hR_ge : (n : ℝ) * (p : ℝ) * (2 : ℝ) ^ ((n : ℝ) * Real.logb 2 (n : ℝ) / 12) ≤ (R : ℝ)) :
    let hn0 : 0 < n := by omega
    1 - (2 : ℝ) ^ (-((n : ℝ) * Real.logb 2 (n : ℝ) / 20)) ≤
      unifProb n R (fun a ↦ ∀ b : Fin n → EuclideanSpace ℝ (Fin n),
        LinearIndependent ℝ b → Submodule.span ℤ (Set.range b) = modLatticeReal a p →
          ‖gramSchmidt ℝ b ⟨n - 1, Nat.sub_lt hn0 one_pos⟩‖ ≤
              basisVol b ^ ((1 : ℝ) / (n : ℝ)) ∧
            basisVol b ^ ((1 : ℝ) / (n : ℝ)) ≤ ‖gramSchmidt ℝ b ⟨0, hn0⟩‖) := by
  intro hn0
  refine (unifProb_isGoodModLattice_ge hn hR hp hp_ge hR_ge).trans (unifProb_mono ?_)
  intro a hgood b hb hspan
  exact claim_event1_of_isGoodModLattice hn0 hp hgood hb hspan

/-- Lemma 4.3 (`lem:main-bound`, `main.tex:1017-1024`): with probability at least
`1 - 2^{-(n log₂ n / 20)}`, EVERY `(δ, μ)`-LLL-reduced basis `b` of `modLatticeReal a p`
satisfies `‖b*ₖ‖ ≤ γ^{(n-1)/2} · Vol(L)^{1/n}` for all `k ∈ Fin n`, where
`γ = impliedGamma δ μ`. -/
theorem lem_main_bound {n R p : ℕ} (hn : 100001 ≤ n) (hR : 0 < R) (hp : Nat.Prime p)
    (hp_ge : (2 * n) ^ n ≤ p)
    (hR_ge : (n : ℝ) * (p : ℝ) * (2 : ℝ) ^ ((n : ℝ) * Real.logb 2 (n : ℝ) / 12) ≤ (R : ℝ))
    {δ μ : ℝ} (hδμ : μ ^ 2 < δ) (hδ : δ ≤ 1) :
    1 - (2 : ℝ) ^ (-((n : ℝ) * Real.logb 2 (n : ℝ) / 20)) ≤
      unifProb n R (fun a ↦ ∀ b : Fin n → EuclideanSpace ℝ (Fin n),
        LinearIndependent ℝ b → Submodule.span ℤ (Set.range b) = modLatticeReal a p →
          IsLLLReduced δ μ b →
            ∀ k : Fin n,
              ‖gramSchmidt ℝ b k‖ ≤
                impliedGamma δ μ ^ (((n : ℝ) - 1) / 2) * basisVol b ^ ((1 : ℝ) / (n : ℝ))) := by
  have hn0 : 0 < n := by omega
  refine (unifProb_isGoodModLattice_ge hn hR hp hp_ge hR_ge).trans (unifProb_mono ?_)
  intro a hgood b hb hspan hred k
  have hev := claim_event1_of_isGoodModLattice hn0 hp hgood hb hspan
  exact lem_main_bound_det hn0 (one_le_impliedGamma hδμ hδ)
    (fun i ↦ norm_pos_iff.mpr (gramSchmidt_ne_zero i hb))
    (fun _ _ hij ↦ hred.gso_step hδμ hij) hev.2 hev.1 k

/-! ### Multiplier extraction algorithm and Theorems 1.2 & 1.1 (`thm:multipliers`, `thm:main`) -/

/-- Deterministic multiplier extraction procedure (`main.tex:905-918, 1196-1206`): builds the
modular generating basis `B₀`, runs a single call to `Cslib.Algorithms.LatticeReduction.lllWith δ`,
and extracts `μᵢ = ⟦bᵢ,₁ · a₁⁻¹⟧_p` in `O(1)` modular operations per row. -/
def extractMultipliers {n : ℕ} (hn : 0 < n) (δ : ℚ) (p : ℕ) (a : Fin n → ℤ) : Fin n → ℤ :=
  let invA0 := modInv (a ⟨0, hn⟩) p
  let B := lllWith δ (basisB0Vec a p invA0)
  fun i ↦ centeredMod (rows B i ⟨0, hn⟩ * invA0) p

/-- Deterministic correctness of `extractMultipliers`: whenever `IsGoodModLattice hn p a` holds
for an odd prime `p` and `2 n · γ^{(n-1)/2} < p^{1/n}`, `extractMultipliers` outputs
`IsGoodMultipliers a μ p` (full rank and row `ℓ₁`-norms `< p / 2`). -/
theorem extractMultipliers_isGoodMultipliers {n : ℕ} (hn : 0 < n) {p : ℕ} (hp : Nat.Prime p)
    (hp_odd : Odd p) {δ : ℚ} (hδ_lo : (1 / 4 : ℝ) < (δ : ℝ)) (hδ_hi : (δ : ℝ) < 1)
    {a : Fin n → ℤ} (hgood : IsGoodModLattice hn p a)
    (hp_size : 2 * (n : ℝ) * impliedGamma (δ : ℝ) (1 / 2) ^ (((n : ℝ) - 1) / 2) <
      (p : ℝ) ^ ((1 : ℝ) / (n : ℝ))) :
    IsGoodMultipliers a (extractMultipliers hn δ p a) p := by
  have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hδ0 : (0 : ℚ) < δ := by exact_mod_cast (by linarith : (0 : ℝ) < (δ : ℝ))
  have hδ1 : δ < 1 := by exact_mod_cast hδ_hi
  let invA0 := modInv (a ⟨0, hn⟩) p
  let B0 := basisB0Vec a p invA0
  let B := lllWith δ B0
  let b := realRows B
  have hli0 : LinearIndependent ℝ (realRows B0) := linearIndependent_basisB0Vec hn a hp.pos invA0
  have hred_cslib := isReduced_lllWith hδ0 hδ1 B0 hli0
  have hli : LinearIndependent ℝ b := hred_cslib.2
  have hspan : Submodule.span ℤ (Set.range b) = modLatticeReal a p := by
    have hrange : Set.range b = intToEuclidean '' Set.range (rows B) := by
      ext x; simp [b, realRows_eq_intToEuclidean]
    rw [hrange, ← Submodule.map_span, span_lllWith δ B0,
      span_basisB0Vec_eq_modLattice hn (mul_modInv_modEq_one hp hgood.not_dvd)]
    ext x
    rw [mem_modLatticeReal_iff, Submodule.mem_map]
  have hred : IsLLLReduced (δ : ℝ) (1 / 2) b := isLLLReduced_of_isReduced hred_cslib.1
  have hδμ : (1 / 2 : ℝ) ^ 2 < (δ : ℝ) := by linarith
  have hγ_ge1 : 1 ≤ impliedGamma (δ : ℝ) (1 / 2) := one_le_impliedGamma hδμ hδ_hi.le
  have hγ_nonneg : 0 ≤ impliedGamma (δ : ℝ) (1 / 2) := by linarith
  have hev := claim_event1_of_isGoodModLattice hn hp hgood hli hspan
  have hvol : basisVol b = (p : ℝ) ^ (n - 1) :=
    basisVol_of_span_modLatticeReal hn hp hgood.not_dvd hli hspan
  have hvol_rpow : basisVol b ^ ((1 : ℝ) / (n : ℝ)) = (p : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ)) := by
    rw [hvol, ← Real.rpow_natCast, ← Real.rpow_mul hpR.le, Nat.cast_sub hn, Nat.cast_one]
    congr 1; ring
  have hgs_bound : ∀ k : Fin n,
      ‖gramSchmidt ℝ b k‖ ≤
        impliedGamma (δ : ℝ) (1 / 2) ^ (((n : ℝ) - 1) / 2) *
          (p : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ)) := by
    intro k
    have hk := lem_main_bound_det hn hγ_ge1
      (fun i ↦ norm_pos_iff.mpr (gramSchmidt_ne_zero i hli))
      (fun _ _ hij ↦ hred.gso_step hδμ hij) hev.2 hev.1 k
    rwa [hvol_rpow] at hk
  have hl1_lt : ∀ i : Fin n, (rowL1Norm (rows B i) : ℝ) < (p : ℝ) / 2 := by
    intro i
    have hM_nn : 0 ≤ impliedGamma (δ : ℝ) (1 / 2) ^ (((n : ℝ) - 1) / 2) *
        (p : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ)) :=
      mul_nonneg (Real.rpow_nonneg hγ_nonneg _) (by positivity)
    have hnorm_b : ‖b i‖ ≤ Real.sqrt (n : ℝ) *
        (impliedGamma (δ : ℝ) (1 / 2) ^ (((n : ℝ) - 1) / 2) *
          (p : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ))) :=
      norm_le_sqrt_mul_of_sizeReduced (by norm_num) hM_nn hred.sizeReduced hgs_bound i
    have hl1 := rowL1Norm_le_sqrt_mul_norm (rows B i)
    rw [← realRows_eq_intToEuclidean B i] at hl1
    have hprod_p :
        (p : ℝ) ^ ((1 : ℝ) / (n : ℝ)) * (p : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ)) = (p : ℝ) := by
      rw [← Real.rpow_add hpR]
      have : (1 : ℝ) / (n : ℝ) + ((n : ℝ) - 1) / (n : ℝ) = 1 := by
        field_simp [Nat.cast_ne_zero.mpr hn.ne']; ring
      rw [this, Real.rpow_one]
    have hsq_n : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
      Real.mul_self_sqrt (Nat.cast_nonneg n)
    have h1 : (rowL1Norm (rows B i) : ℝ) ≤
        (n : ℝ) * impliedGamma (δ : ℝ) (1 / 2) ^ (((n : ℝ) - 1) / 2) *
          (p : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ)) := by
      calc
        (rowL1Norm (rows B i) : ℝ) ≤ Real.sqrt (n : ℝ) * ‖b i‖ := hl1
        _ ≤ Real.sqrt (n : ℝ) * (Real.sqrt (n : ℝ) *
              (impliedGamma (δ : ℝ) (1 / 2) ^ (((n : ℝ) - 1) / 2) *
                (p : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ)))) := by gcongr
        _ = (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) *
              impliedGamma (δ : ℝ) (1 / 2) ^ (((n : ℝ) - 1) / 2) *
                (p : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ)) := by ring
        _ = (n : ℝ) * impliedGamma (δ : ℝ) (1 / 2) ^ (((n : ℝ) - 1) / 2) *
              (p : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ)) := by rw [hsq_n]
    have hstrict :
        2 * ((n : ℝ) * impliedGamma (δ : ℝ) (1 / 2) ^ (((n : ℝ) - 1) / 2) *
          (p : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ))) < (p : ℝ) := by
      have hpos := Real.rpow_pos_of_pos hpR (((n : ℝ) - 1) / (n : ℝ))
      calc
        2 * ((n : ℝ) * impliedGamma (δ : ℝ) (1 / 2) ^ (((n : ℝ) - 1) / 2) *
              (p : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ)))
          = (2 * (n : ℝ) * impliedGamma (δ : ℝ) (1 / 2) ^ (((n : ℝ) - 1) / 2)) *
              (p : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ)) := by ring
        _ < (p : ℝ) ^ ((1 : ℝ) / (n : ℝ)) * (p : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ)) := by
            exact mul_lt_mul_of_pos_right hp_size hpos
        _ = (p : ℝ) := hprod_p
    linarith
  have hmat_eq : multiplierMatrix a (extractMultipliers hn δ p a) p = Matrix.of (rows B) := by
    ext i j
    have hrow_mem : rows B i ∈ modLattice a p := by
      have hb_mem : b i ∈ modLatticeReal a p := by
        rw [← hspan]; exact Submodule.subset_span ⟨i, rfl⟩
      rw [mem_modLatticeReal_iff] at hb_mem
      rcases hb_mem with ⟨v, hv, hveq⟩
      have hv_eq : v = rows B i :=
        intToEuclidean_injective (hveq.trans (realRows_eq_intToEuclidean B i))
      rwa [← hv_eq]
    have hcoord_le : ∀ col : Fin n, |rows B i col| ≤ ((p / 2 : ℕ) : ℤ) := by
      intro col
      have hl1_int : 2 * rowL1Norm (rows B i) < (p : ℤ) := by
        have h1 := hl1_lt i
        have h2 : ((2 * rowL1Norm (rows B i) : ℤ) : ℝ) < ((p : ℤ) : ℝ) := by push_cast; linarith
        exact_mod_cast h2
      have hsingle : |rows B i col| ≤ rowL1Norm (rows B i) := abs_le_rowL1Norm (rows B i) col
      omega
    have hobs := obs_mu_formula hn hp hp_odd hgood.not_dvd hrow_mem hcoord_le j
    have hmod_mu : extractMultipliers hn δ p a i ≡
        rows B i ⟨0, hn⟩ * invA0 [ZMOD (p : ℤ)] :=
      centeredMod_modEq hp.pos _
    have hcm_eq : centeredMod (extractMultipliers hn δ p a i * a j) p =
        centeredMod ((rows B i ⟨0, hn⟩ * invA0) * a j) p :=
      centeredMod_congr (hmod_mu.mul_right (a j))
    simpa [hcm_eq] using hobs.symm
  refine ⟨?_, ?_⟩
  · -- Full rank over `ℚ` follows from `basisMatrix b` having nonzero real determinant.
    rw [hmat_eq]
    intro hdet0
    have hdetR : (basisMatrix b).det = 0 := by
      have hcast_mat : basisMatrix b =
          ((Matrix.of (rows B)).map (Int.castRingHom ℚ)).map (Rat.castHom ℝ) := by
        ext i j
        simp [basisMatrix_apply, b, realRows_eq_intToEuclidean, intToEuclidean_eq_ratToEuclidean]
      rw [hcast_mat, ← RingHom.mapMatrix_apply, ← RingHom.map_det, hdet0, map_zero]
    exact (linearIndependent_iff_det_basisMatrix_ne_zero b).mp hli hdetR
  · -- Row `ℓ₁`-norms strictly `< p / 2` (`2 * rowL1Norm < p`).
    intro i
    rw [hmat_eq]
    have h1 := hl1_lt i
    have h2 : ((2 * rowL1Norm (rows B i) : ℤ) : ℝ) < ((p : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast h2

/-- Explicit-parameter version of Theorem 1.2 (`thm:multipliers`, `main.tex:331-355, 1169-1208`):
works for ANY rational LLL parameter `δ ∈ (1/4, 1)` (including standard `δ = 3/4`), any odd
prime `p` with `2 n · γ_δ^{(n-1)/2} < p^{1/n}`, and any range `R ≥ n · p · 2^{n log₂ n / 12}`. -/
theorem thm_multipliers_explicit {n R p : ℕ} (hn : 100001 ≤ n) (hR : 0 < R)
    (hp : Nat.Prime p) (hp_odd : Odd p) {δ : ℚ} (hδ_lo : (1 / 4 : ℝ) < (δ : ℝ))
    (hδ_hi : (δ : ℝ) < 1)
    (hp_size : 2 * (n : ℝ) * impliedGamma (δ : ℝ) (1 / 2) ^ (((n : ℝ) - 1) / 2) <
      (p : ℝ) ^ ((1 : ℝ) / (n : ℝ)))
    (hR_ge : (n : ℝ) * (p : ℝ) * (2 : ℝ) ^ ((n : ℝ) * Real.logb 2 (n : ℝ) / 12) ≤ (R : ℝ)) :
    let hn0 : 0 < n := by omega
    1 - (2 : ℝ) ^ (-((n : ℝ) * Real.logb 2 (n : ℝ) / 20)) ≤
      unifProb n R (fun a ↦ IsGoodMultipliers a (extractMultipliers hn0 δ p a) p) := by
  intro hn0
  have hp_ge : (2 * n) ^ n ≤ p := by
    have hγ_ge1 : 1 ≤ impliedGamma (δ : ℝ) (1 / 2) :=
      one_le_impliedGamma (by linarith) hδ_hi.le
    have hpow_ge1 : (1 : ℝ) ≤ impliedGamma (δ : ℝ) (1 / 2) ^ (((n : ℝ) - 1) / 2) :=
      Real.one_le_rpow hγ_ge1 (by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
        linarith)
    have h2n_lt : (2 * (n : ℝ)) < (p : ℝ) ^ ((1 : ℝ) / (n : ℝ)) := by nlinarith
    have hpow_lt : (2 * (n : ℝ)) ^ n < (p : ℝ) := by
      have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
      have h1 := pow_lt_pow_left₀ h2n_lt (by positivity) hn0.ne'
      have h2 : ((p : ℝ) ^ ((1 : ℝ) / (n : ℝ))) ^ n = (p : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hpR.le,
          one_div_mul_cancel (Nat.cast_ne_zero.mpr hn0.ne'), Real.rpow_one]
      rwa [h2] at h1
    have hcast : (((2 * n) ^ n : ℕ) : ℝ) < (p : ℝ) := by
      simpa [Nat.cast_pow, Nat.cast_mul] using hpow_lt
    exact (Nat.cast_lt (α := ℝ).mp hcast).le
  refine (unifProb_isGoodModLattice_ge hn hR hp hp_ge hR_ge).trans (unifProb_mono ?_)
  intro a hgood
  exact extractMultipliers_isGoodMultipliers hn0 hp hp_odd hδ_lo hδ_hi hgood hp_size

private theorem exists_rat_delta_impliedGamma_lt {γ : ℝ} (hγ_pos : 0 < γ)
    (hγ_gt : Real.sqrt (4 / 3) < γ) :
    ∃ δ : ℚ, (1 / 4 : ℝ) < (δ : ℝ) ∧ (δ : ℝ) < 1 ∧ impliedGamma (δ : ℝ) (1 / 2) < γ := by
  have hsq : (4 / 3 : ℝ) < γ ^ 2 := by
    have h := mul_self_lt_mul_self (Real.sqrt_nonneg _) hγ_gt
    rw [Real.mul_self_sqrt (by norm_num), ← sq] at h
    exact h
  have hinv : 1 / γ ^ 2 < 3 / 4 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith
  obtain ⟨δ, hδ_lo', hδ_hi⟩ := exists_rat_btwn (show 1 / 4 + 1 / γ ^ 2 < (1 : ℝ) by linarith)
  have hpos_inv : (0 : ℝ) < 1 / γ ^ 2 := by positivity
  refine ⟨δ, by linarith, hδ_hi, ?_⟩
  rw [impliedGamma_eq]
  have hsub : 1 / γ ^ 2 < (δ : ℝ) - (1 / 2 : ℝ) ^ 2 := by linarith
  have hpos : 0 < (δ : ℝ) - (1 / 2 : ℝ) ^ 2 := lt_trans (by positivity) hsub
  have hinv2 : 1 / ((δ : ℝ) - (1 / 2 : ℝ) ^ 2) < γ ^ 2 := by
    rw [div_lt_iff₀ hpos]
    have hmul := (div_lt_iff₀ (by positivity : (0 : ℝ) < γ ^ 2)).mp hsub
    linarith
  have hsqrt : Real.sqrt (1 / ((δ : ℝ) - (1 / 2 : ℝ) ^ 2)) < γ := by
    rw [Real.sqrt_lt' hγ_pos]
    exact hinv2
  simpa [Real.sqrt_div zero_le_one] using hsqrt

private theorem sq_le_two_pow_of_ge_four : ∀ m : ℕ, 4 ≤ m → m ^ 2 ≤ 2 ^ m := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h2k : 2 * k + 1 ≤ k ^ 2 := by nlinarith
    calc
      (k + 1) ^ 2 = k ^ 2 + (2 * k + 1) := by ring
      _ ≤ k ^ 2 + k ^ 2 := Nat.add_le_add_left h2k _
      _ = 2 * k ^ 2 := by ring
      _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (k + 1) := by rw [pow_succ']

/-- Elementary exponential-beats-linear lemma: for any `r > 1`, there exists `N₀` such that for
all `n ≥ N₀`, `2 * n < r ^ (n / 2)`. -/
private theorem exists_two_mul_lt_rpow_half {r : ℝ} (hr : 1 < r) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → 2 * (n : ℝ) < r ^ ((n : ℝ) / 2) := by
  have hε : 0 < r - 1 := sub_pos.mpr hr
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / (r - 1))
  have hk_pos : 1 ≤ k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    subst hk0
    have : (0 : ℝ) < 1 / (r - 1) := by positivity
    linarith
  have hrk : (2 : ℝ) ≤ r ^ k := by
    have hbern := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ r - 1) k
    have h1 : (1 : ℝ) < (k : ℝ) * (r - 1) := (div_lt_iff₀ hε).mp hk
    have h2 : 1 + (r - 1) = r := by ring
    rw [h2] at hbern
    linarith
  refine ⟨8 * k ^ 2 + 16 * k + 1, fun n hn ↦ ?_⟩
  let m : ℕ := n / (2 * k)
  have hm_def : m = n / (2 * k) := rfl
  have hm_ge : 4 * k + 8 ≤ m := by
    have hle : (4 * k + 8) * (2 * k) ≤ n := by nlinarith
    exact (Nat.le_div_iff_mul_le (by omega : 0 < 2 * k)).mpr hle
  have h2n_lt_m2 : 2 * n < m ^ 2 := by
    have hn_lt : n < (m + 1) * (2 * k) := by
      have hdm := Nat.div_add_mod n (2 * k)
      have hmod := Nat.mod_lt n (by omega : 0 < 2 * k)
      nlinarith [hm_def]
    nlinarith
  have hm2_le : (m : ℝ) ^ 2 ≤ (2 : ℝ) ^ m := by
    exact_mod_cast sq_le_two_pow_of_ge_four m (by omega)
  have h2m_le : (2 : ℝ) ^ m ≤ r ^ ((n : ℝ) / 2) := by
    have hkm_le : (k * m : ℝ) ≤ (n : ℝ) / 2 := by
      have h1 : 2 * (k * m) ≤ n := by
        have hdm := Nat.div_mul_le_self n (2 * k)
        nlinarith [hm_def]
      have h1' : (2 * (k * m) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1
      linarith
    calc
      (2 : ℝ) ^ m ≤ (r ^ k) ^ m := pow_le_pow_left₀ zero_le_two hrk m
      _ = r ^ (k * m) := (pow_mul r k m).symm
      _ = r ^ ((k * m : ℕ) : ℝ) := (Real.rpow_natCast r (k * m)).symm
      _ ≤ r ^ ((n : ℝ) / 2) := by
          apply Real.rpow_le_rpow_of_exponent_le hr.le
          simpa [Nat.cast_mul] using hkm_le
  have h2n_lt_r : 2 * (n : ℝ) < (m : ℝ) ^ 2 := by exact_mod_cast h2n_lt_m2
  linarith

/-- Monotonicity of `unifProb` restricted to positive integer vectors `a ∈ ℤ≥0ⁿ`. -/
private theorem unifProb_mono_on_nonneg {n Γ : ℕ} {P Q : (Fin n → ℤ) → Prop}
    (h : ∀ a, (∀ i, 0 ≤ a i) → P a → Q a) :
    unifProb n Γ P ≤ unifProb n Γ Q := by
  classical
  rw [unifProb_eq_card_div, unifProb_eq_card_div]
  gcongr with x
  exact h (sampleToVec x) (fun i ↦ by simp only [sampleToVec_apply]; positivity)

/-- Theorem 1.2 (`thm:multipliers`, `main.tex:331-355`): for any LLL parameter `γ_LLL > √(4/3)`,
there exist a threshold `N₀ > 0` and rational `δ ∈ (1/4, 1)` such that for every `n ≥ N₀`, there is
an odd prime `p ∈ [γ_LLL^{n²/2}, 2 · γ_LLL^{n²/2}]` for which `extractMultipliers` succeeds with
probability at least `1 - 2^{-(n log₂ n / 20)}` over `a ∈ {1, …, R}ⁿ` whenever
`R ≥ ⌈√(γ_LLL^{n²} · 2^{4 n log₂ n})⌉`. -/
theorem thm_multipliers {γ_LLL : ℝ} (hγ : Real.sqrt (4 / 3) < γ_LLL) :
    ∃ (δ : ℚ) (N₀ : ℕ) (_ : 0 < N₀), (1 / 4 : ℝ) < (δ : ℝ) ∧ (δ : ℝ) < 1 ∧
      ∀ (n : ℕ) (hn : N₀ ≤ n),
        let hn0 : 0 < n := by omega
        ∃ p : ℕ, Nat.Prime p ∧ Odd p ∧
          γ_LLL ^ (((n : ℝ) ^ 2) / 2) ≤ (p : ℝ) ∧
          (p : ℝ) ≤ 2 * γ_LLL ^ (((n : ℝ) ^ 2) / 2) ∧
          ∀ R : ℕ,
            ⌈Real.sqrt (γ_LLL ^ (n ^ 2) * (2 : ℝ) ^ (4 * (n : ℝ) * Real.logb 2 (n : ℝ)))⌉₊ ≤ R →
            1 - (2 : ℝ) ^ (-((n : ℝ) * Real.logb 2 (n : ℝ) / 20)) ≤
              unifProb n R (fun a ↦ IsGoodMultipliers a (extractMultipliers hn0 δ p a) p) := by
  have hγ_pos : 0 < γ_LLL := lt_trans (Real.sqrt_pos.mpr (by norm_num)) hγ
  obtain ⟨δ, hδ_lo, hδ_hi, hγ'_lt⟩ := exists_rat_delta_impliedGamma_lt hγ_pos hγ
  let γ' := impliedGamma (δ : ℝ) (1 / 2)
  have hγ'_ge1 : 1 ≤ γ' := one_le_impliedGamma (by linarith) hδ_hi.le
  have hγ'_pos : 0 < γ' := by linarith
  have hratio : 1 < γ_LLL / γ' := (one_lt_div hγ'_pos).mpr hγ'_lt
  obtain ⟨N₁, hN₁⟩ := exists_two_mul_lt_rpow_half hratio
  refine ⟨δ, max 100001 N₁, by omega, hδ_lo, hδ_hi, fun n hn ↦ ?_⟩
  have hn_big : 100001 ≤ n := le_trans (le_max_left _ _) hn
  have hn_N1 : N₁ ≤ n := le_trans (le_max_right _ _) hn
  have hn0 : 0 < n := by omega
  let X : ℝ := γ_LLL ^ (((n : ℝ) ^ 2) / 2)
  have hX_ge2 : (2 : ℝ) ≤ X := by
    have hγ1 : 1 < γ_LLL := lt_of_le_of_lt hγ'_ge1 hγ'_lt
    have hratio_le : γ_LLL / γ' ≤ γ_LLL := div_le_self hγ_pos.le hγ'_ge1
    have h2n := hN₁ n hn_N1
    have h1 : (2 : ℝ) ≤ 2 * (n : ℝ) := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn0
      linarith
    have h2 : (γ_LLL / γ') ^ ((n : ℝ) / 2) ≤ X := by
      calc
        (γ_LLL / γ') ^ ((n : ℝ) / 2) ≤ γ_LLL ^ ((n : ℝ) / 2) :=
          Real.rpow_le_rpow (by positivity) hratio_le (by positivity)
        _ ≤ X := by
          apply Real.rpow_le_rpow_of_exponent_le hγ1.le
          have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn0
          nlinarith
    linarith
  let m : ℕ := ⌊X⌋₊
  have hm_ge2 : 2 ≤ m := Nat.le_floor hX_ge2
  obtain ⟨p, hp, hm_lt_p, hp_le_2m⟩ := Nat.exists_prime_lt_and_le_two_mul m (by omega)
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hp_lo : X ≤ (p : ℝ) := by
    have h1 : X < (m : ℝ) + 1 := Nat.lt_floor_add_one X
    have h2 : (m : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hm_lt_p
    linarith
  have hp_hi : (p : ℝ) ≤ 2 * X := by
    have h1 : (p : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hp_le_2m
    have h2 : (m : ℝ) ≤ X := Nat.floor_le (by positivity)
    linarith
  refine ⟨p, hp, hp_odd, hp_lo, hp_hi, fun R hR_ge ↦ ?_⟩
  have hnR_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0.ne'
  have hp_size : 2 * (n : ℝ) * γ' ^ (((n : ℝ) - 1) / 2) < (p : ℝ) ^ ((1 : ℝ) / (n : ℝ)) := by
    have hpow_le : γ_LLL ^ ((n : ℝ) / 2) ≤ (p : ℝ) ^ ((1 : ℝ) / (n : ℝ)) := by
      have hX_rpow : X ^ ((1 : ℝ) / (n : ℝ)) = γ_LLL ^ ((n : ℝ) / 2) := by
        dsimp only [X]
        rw [← Real.rpow_mul hγ_pos.le]
        congr 1
        field_simp [hnR_ne]
      rw [← hX_rpow]
      exact Real.rpow_le_rpow (by positivity) hp_lo (by positivity)
    have hγ'_pow : γ' ^ (((n : ℝ) - 1) / 2) ≤ γ' ^ ((n : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le hγ'_ge1 (by linarith)
    have h2n_lt := hN₁ n hn_N1
    rw [Real.div_rpow hγ_pos.le hγ'_pos.le, lt_div_iff₀ (Real.rpow_pos_of_pos hγ'_pos _)] at h2n_lt
    have hmul : 2 * (n : ℝ) * γ' ^ (((n : ℝ) - 1) / 2) ≤
        2 * (n : ℝ) * γ' ^ ((n : ℝ) / 2) := by gcongr
    linarith
  have hsqrt_eq :
      Real.sqrt (γ_LLL ^ (n ^ 2) * (2 : ℝ) ^ (4 * (n : ℝ) * Real.logb 2 (n : ℝ))) =
        X * (2 : ℝ) ^ (2 * (n : ℝ) * Real.logb 2 (n : ℝ)) := by
    rw [Real.sqrt_mul (by positivity)]
    have h1 : Real.sqrt (γ_LLL ^ (n ^ 2)) = X := by
      dsimp only [X]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hγ_pos.le, Nat.cast_pow]
      congr 1
      ring
    have h2 : Real.sqrt ((2 : ℝ) ^ (4 * (n : ℝ) * Real.logb 2 (n : ℝ))) =
        (2 : ℝ) ^ (2 * (n : ℝ) * Real.logb 2 (n : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num)]
      congr 1
      ring
    rw [h1, h2]
  have hR_ge_real :
      (n : ℝ) * (p : ℝ) * (2 : ℝ) ^ ((n : ℝ) * Real.logb 2 (n : ℝ) / 12) ≤ (R : ℝ) := by
    have hR_sqrt : X * (2 : ℝ) ^ (2 * (n : ℝ) * Real.logb 2 (n : ℝ)) ≤ (R : ℝ) := by
      rw [← hsqrt_eq]
      exact (Nat.le_ceil _).trans (by exact_mod_cast hR_ge)
    have h2n_pow : 2 * (n : ℝ) = (2 : ℝ) ^ (1 + Real.logb 2 (n : ℝ)) := by
      rw [Real.rpow_add (by norm_num), Real.rpow_one,
        Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
    have hlog_ge : (16 : ℝ) ≤ Real.logb 2 (n : ℝ) := logb_two_ge_sixteen hn_big
    have hn_ge : (100001 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_big
    have hfac : 2 * (n : ℝ) * (2 : ℝ) ^ ((n : ℝ) * Real.logb 2 (n : ℝ) / 12) ≤
        (2 : ℝ) ^ (2 * (n : ℝ) * Real.logb 2 (n : ℝ)) := by
      rw [h2n_pow, ← Real.rpow_add (by norm_num)]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      nlinarith
    calc
      (n : ℝ) * (p : ℝ) * (2 : ℝ) ^ ((n : ℝ) * Real.logb 2 (n : ℝ) / 12)
        ≤ (n : ℝ) * (2 * X) * (2 : ℝ) ^ ((n : ℝ) * Real.logb 2 (n : ℝ) / 12) := by gcongr
      _ = X * (2 * (n : ℝ) * (2 : ℝ) ^ ((n : ℝ) * Real.logb 2 (n : ℝ) / 12)) := by ring
      _ ≤ X * (2 : ℝ) ^ (2 * (n : ℝ) * Real.logb 2 (n : ℝ)) := by gcongr
      _ ≤ (R : ℝ) := hR_sqrt
  have hR_pos : 0 < R := by
    have hnR_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn0
    have hpR_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
    have hpos : (0 : ℝ) < (R : ℝ) := lt_of_lt_of_le (by positivity) hR_ge_real
    exact Nat.cast_pos.mp hpos
  simpa using thm_multipliers_explicit hn_big hR_pos hp hp_odd hδ_lo hδ_hi hp_size hR_ge_real

/-- Deterministic tester creation method (Theorem 1.1, `main.tex:273-287, 771-818`): builds
`ModularTesterData` from weights `a`, odd prime `p`, and LLL parameter `δ` using a single call
to `Cslib.Algorithms.LatticeReduction.lllWith δ`. -/
def createModularTester {n : ℕ} (hn : 0 < n) (δ : ℚ) (p : ℕ) (a : Fin n → ℤ) :
    ModularTesterData :=
  ModularTesterData.ofFin a (extractMultipliers hn δ p a) p

/-- Theorem 1.1 (`thm:main-theorem` / `thm:main`, `main.tex:273-287, 771-818`): for any LLL
parameter `γ_LLL > √(4/3)`, the deterministic tester `modularTesterQuery` is computable in
polynomial time on multi-tape Turing machines, and there exist rational `δ ∈ (1/4, 1)` and
threshold `N₀ > 0` such that for every `n ≥ N₀`, there is an odd prime `p` for which, whenever
`R ≥ ⌈√(γ_LLL^{n²} · 2^{4 n log₂ n})⌉`, with probability at least `1 - 2^{-(n log₂ n / 20)}`
over uniform `a ∈ {1, …, R}ⁿ`, the deterministic tester `createModularTester hn0 δ p a` decides
Subset Sum (`HasSubsetSum a T` for every `T : ℤ`, and equivalently
`⟨List.ofFn (fun i ↦ (a i).toNat), T⟩ ∈ Cslib.Complexity.SubsetSum` for every `T : ℕ`). -/
theorem thm_main_theorem {γ_LLL : ℝ} (hγ : Real.sqrt (4 / 3) < γ_LLL) :
    Turing.MultiTapeTM.ComputableInPolyTime
        (fun p : ModularTesterData × ℤ ↦ modularTesterQuery p.1 p.2)
        (Turing.MultiTapeTM.encPair ModularTesterData.enc Turing.MultiTapeTM.encIntBin)
        Turing.MultiTapeTM.encBool ∧
      ∃ (δ : ℚ) (N₀ : ℕ) (_ : 0 < N₀), (1 / 4 : ℝ) < (δ : ℝ) ∧ (δ : ℝ) < 1 ∧
        ∀ (n : ℕ) (hn : N₀ ≤ n),
          let hn0 : 0 < n := by omega
          ∃ p : ℕ, Nat.Prime p ∧ Odd p ∧
            γ_LLL ^ (((n : ℝ) ^ 2) / 2) ≤ (p : ℝ) ∧
            (p : ℝ) ≤ 2 * γ_LLL ^ (((n : ℝ) ^ 2) / 2) ∧
            ∀ R : ℕ,
              ⌈Real.sqrt (γ_LLL ^ (n ^ 2) * (2 : ℝ) ^ (4 * (n : ℝ) * Real.logb 2 (n : ℝ)))⌉₊ ≤ R →
              1 - (2 : ℝ) ^ (-((n : ℝ) * Real.logb 2 (n : ℝ) / 20)) ≤
                unifProb n R (fun a ↦
                  (∀ T : ℤ,
                    modularTesterQuery (createModularTester hn0 δ p a) T = true ↔
                      HasSubsetSum a T) ∧
                  (∀ T : ℕ,
                    modularTesterQuery (createModularTester hn0 δ p a) (T : ℤ) = true ↔
                      (⟨List.ofFn (fun i ↦ (a i).toNat), T⟩ :
                        Cslib.Complexity.SubsetSumInstance) ∈
                        Cslib.Complexity.SubsetSum)) := by
  refine ⟨modularTesterQuery_computableInPolyTime, ?_⟩
  obtain ⟨δ, N₀, hN₀, hδ_lo, hδ_hi, hmult⟩ := thm_multipliers hγ
  refine ⟨δ, N₀, hN₀, hδ_lo, hδ_hi, fun n hn ↦ ?_⟩
  dsimp only
  obtain ⟨p, hp, hp_odd, hp_lo, hp_hi, hprob⟩ := hmult n hn
  refine ⟨p, hp, hp_odd, hp_lo, hp_hi, fun R hR ↦ ?_⟩
  refine (hprob R hR).trans (unifProb_mono_on_nonneg ?_)
  intro a ha_nn hgood
  refine ⟨fun T ↦ modularTesterQuery_iff_hasSubsetSum hp_odd hgood T, fun T ↦ ?_⟩
  have hiff := modularTesterQuery_iff_hasSubsetSum hp_odd hgood (T : ℤ)
  have hcs := hasSubsetSum_iff_cslib_mem_SubsetSum (fun i ↦ (a i).toNat) T
  have ha_eq : (fun i ↦ ((a i).toNat : ℤ)) = a := funext fun i ↦ Int.toNat_of_nonneg (ha_nn i)
  rw [ha_eq] at hcs
  exact hiff.trans hcs

end Papers.arxiv_2408_16108
