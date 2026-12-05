module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Schager, Michael Wallner, "A
   Bijection between Stacked Directed Polyominoes and Motzkin Paths with Alternative
   Catastrophes", arXiv:2406.16417 (v2), https://arxiv.org/abs/2406.16417, DOI:
   https://doi.org/10.4204/EPTCS.403.34. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Derivative
public import Papers.arxiv_2406_16417.CatastrophePaths
public import Papers.arxiv_2406_16417.PolarSingularity
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.LinearCombination

/-!
# Cumulative Catastrophe Size and SE-Step Asymptotics

Formalization of Section 4 (`\label{sec:parameters}`, Lemmas `lem:cum_size` and `lem:no-SE`) of
Florian Schager and Michael Wallner, *A Bijection between Stacked Directed Polyominoes and Motzkin
Paths with Alternative Catastrophes* (`arXiv:2406.16417v2`), proved under standard Lean axioms.

## Source correspondence

- `arXiv_v2.tex` Section 4 (`\label{sec:parameters}`, lines
  575–624): dominant simple pole `ρ₀ = 2 / 7` (`[z^n] E_M(z, 1) ~ (3 / 8) * (7 / 2)^n`),
  Lemma `\label{lem:cum_size}` (`E[S_n] / n → 3 / 14`), bivariate `E_M(z, x)` derivation, and
  Lemma `\label{lem:no-SE}` (`E[X_n] / n → 1 / 7`).

## Formalization notes

- Lemma `lem:cum_size` (lines 583, 597): states `\lim_{n→∞} E[S_n] = (3/14) n` and
  `E[S_n] = (3/14) n`, whereas `E[S_n] → +∞` and `E[S_n] / n → 3 / 14`.
- Lemma `lem:no-SE` (lines 604–605): omits "with catastrophes" and writes `E[X_n] → n / 7`.
  For classical Motzkin excursions without catastrophes, `E[X_n] / n ≥ 1 / 4 > 1 / 7` for `n ≥ 2`.
- Bivariate formula in Lemma `lem:no-SE` (line 612): writes `(-1 + u₁(z, x))` in the numerator
  instead of `(-1 + (x + 2) z)`, producing `[z^1] E_M(z, 1) = 4` instead of `2`.
-/

public section

namespace Papers.arxiv_2406_16417

open Filter Asymptotics
open scoped Topology Asymptotics PowerSeries

/-! ### 1. Simple step counts and Motzkin meander recurrence -/

/-- Number of `SE` (`-1`) steps in a simple directed lattice walk. -/
def walkSeCount {S : Finset ℤ} {n : ℕ} (w : LatticeWalk S n) : ℕ :=
  ∑ i : Fin n, if (w.steps i).1 = -1 then 1 else 0

/-- Unfolding formula for `walkSeCount`. -/
theorem walkSeCount_def {S : Finset ℤ} {n : ℕ} (w : LatticeWalk S n) :
    walkSeCount w = ∑ i : Fin n, if (w.steps i).1 = -1 then 1 else 0 := by rfl

@[simp] theorem walkSeCount_snoc {S : Finset ℤ} {n : ℕ} (w : LatticeWalk S n)
    (s : { s : ℤ // s ∈ S }) :
    walkSeCount (w.snoc s) = walkSeCount w + (if s.1 = -1 then 1 else 0) := by
  rw [walkSeCount_def, walkSeCount_def, Fin.sum_univ_castSucc]; simp

private theorem walkSeCount_le {S : Finset ℤ} {n : ℕ} (w : LatticeWalk S n) :
    walkSeCount w ≤ n := by
  rw [walkSeCount_def]
  exact (Finset.sum_le_sum (g := fun _ ↦ 1) fun _ _ ↦ by split_ifs <;> omega).trans_eq (by simp)

private theorem motzkin_step_cases {s : { s : ℤ // s ∈ motzkinStepSet }} :
    s.1 = -1 ∨ s.1 = 0 ∨ s.1 = 1 := (mem_motzkinStepSet s.1).mp s.2

private def walkInit {S : Finset ℤ} {n : ℕ} (w : LatticeWalk S (n + 1)) : LatticeWalk S n :=
  ⟨fun i ↦ w.steps i.castSucc⟩

private theorem walkInit_snoc {S : Finset ℤ} {n : ℕ} (w : LatticeWalk S (n + 1)) :
    (walkInit w).snoc (w.steps (Fin.last n)) = w := by
  ext i; refine Fin.lastCases (by simp) (fun _ ↦ by simp [walkInit]) i

private theorem walkInit_snoc_cancel {S : Finset ℤ} {n : ℕ} (w : LatticeWalk S n)
    (s : { s : ℤ // s ∈ S }) : walkInit (w.snoc s) = w := by ext i; simp [walkInit]

private def motzkinMeanderSuccEquiv (n : ℕ) :
    Meander motzkinStepSet (n + 1) ⊕ Excursion motzkinStepSet n ≃
      Meander motzkinStepSet n × { s : ℤ // s ∈ motzkinStepSet } where
  toFun
    | .inl w =>
      (⟨walkInit w.1, (LatticeWalk.isMeander_iff _).mpr fun t ↦ by
        have ht := (LatticeWalk.isMeander_iff _).mp w.2 t.castSucc
        rwa [← walkInit_snoc w.1, LatticeWalk.altitude_snoc_castSucc] at ht⟩,
        w.1.steps (Fin.last n))
    | .inr e => (⟨e.1, ((LatticeWalk.isExcursion_iff _).mp e.2).2⟩, ⟨-1, by simp⟩)
  invFun p :=
    if h : p.1.1.finalAltitude = 0 ∧ p.2.1 = -1 then
      .inr ⟨p.1.1, (LatticeWalk.isExcursion_iff _).mpr
        ⟨(LatticeWalk.isBridge_iff _).mpr h.1, p.1.2⟩⟩
    else
      have hfin : 0 ≤ p.1.1.finalAltitude + p.2.1 := by
        have h0 := p.1.2.finalAltitude_nonneg
        rcases motzkin_step_cases (s := p.2) with hs | hs | hs <;> omega
      .inl ⟨p.1.1.snoc p.2, (LatticeWalk.isMeander_iff _).mpr fun t ↦ by
        refine Fin.lastCases ?_ (fun i ↦ ?_) t
        · simpa using hfin
        · simpa using (LatticeWalk.isMeander_iff _).mp p.1.2 i⟩
  left_inv
    | .inl w => by
      dsimp only
      have hnot : ¬ ((walkInit w.1).finalAltitude = 0 ∧ (w.1.steps (Fin.last n)).1 = -1) := by
        rintro ⟨h1, h2⟩
        have hf := (LatticeWalk.isMeander_iff _).mp w.2 (Fin.last (n + 1))
        rw [← walkInit_snoc w.1, LatticeWalk.altitude_snoc_last, h1, h2] at hf; omega
      split_ifs; exact congrArg Sum.inl (Subtype.ext (walkInit_snoc w.1))
    | .inr e => by
      have h0 : e.1.finalAltitude = 0 :=
        (LatticeWalk.isBridge_iff _).mp ((LatticeWalk.isExcursion_iff _).mp e.2).1
      simp [h0]
  right_inv p := by
    dsimp only; split_ifs with h
    · exact Prod.ext rfl (Subtype.ext h.2.symm)
    · exact Prod.ext (Subtype.ext (walkInit_snoc_cancel p.1.1 p.2)) (by simp)

private theorem card_motzkinStepSet : Fintype.card { s : ℤ // s ∈ motzkinStepSet } = 3 := by
  have hu : (Finset.univ : Finset { s : ℤ // s ∈ motzkinStepSet }) =
      {⟨-1, by simp⟩, ⟨0, by simp⟩, ⟨1, by simp⟩} := by
    refine (Finset.eq_univ_iff_forall.mpr fun s ↦ ?_).symm
    rcases motzkin_step_cases (s := s) with hs | hs | hs <;> simp [Subtype.ext_iff, hs]
  rw [Fintype.card_eq_sum_ones, ← Finset.card_eq_sum_ones, hu,
    Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp),
    Finset.card_singleton]

/-- Generating series identity `(1 - 3X) M(z, 1) = 1 - X E(z)` for classical Motzkin
meanders and excursions over any commutative ring `R`. -/
theorem one_sub_three_mul_X_mul_meanderTotalSeries (R : Type*) [CommRing R] :
    (1 - 3 * PowerSeries.X) * meanderTotalSeries R motzkinStepSet =
      1 - PowerSeries.X * PowerSeries.motzkinSeries R := by
  ext n; cases n with
  | zero =>
    have hcard0 : Fintype.card (Meander motzkinStepSet 0) = 1 :=
      Fintype.card_eq_one_iff.mpr
        ⟨⟨LatticeWalk.nil, (LatticeWalk.isMeander_iff _).mpr fun t ↦ by fin_cases t; simp⟩,
          fun w ↦ Subtype.ext (LatticeWalk.eq_nil w.1)⟩
    have h3 : (3 : R⟦X⟧) = PowerSeries.C 3 := (map_ofNat (PowerSeries.C (R := R)) 3).symm
    rw [sub_mul, one_mul, h3, mul_assoc, map_sub, map_sub, PowerSeries.coeff_C_mul]; simp [hcard0]
  | succ m =>
    have hcard :
        Fintype.card (Meander motzkinStepSet (m + 1)) + Fintype.card (Excursion motzkinStepSet m) =
          3 * Fintype.card (Meander motzkinStepSet m) := by
      have h := Fintype.card_congr (motzkinMeanderSuccEquiv m)
      rw [Fintype.card_sum, Fintype.card_prod, card_motzkinStepSet] at h; omega
    rw [sub_mul, one_mul, ← map_ofNat (PowerSeries.C (R := R)) 3, mul_assoc, map_sub, map_sub,
      PowerSeries.coeff_one, ite_eq_right_iff.mpr (by omega), zero_sub, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul, coeff_meanderTotalSeries,
      coeff_meanderTotalSeries, PowerSeries.coeff_motzkinSeries, ← card_excursion_motzkin m]
    have hR : ((Fintype.card (Meander motzkinStepSet (m + 1)) +
        Fintype.card (Excursion motzkinStepSet m) : ℕ) : R) =
          ((3 * Fintype.card (Meander motzkinStepSet m) : ℕ) : R) := congrArg Nat.cast hcard
    push_cast at hR; linear_combination hR

/-! ### 2. Dominant pole `ρ₀ = 2 / 7` of `catEndSeries` and `catExcursionSeries` -/

/-- Inverse power series `(1 - 3X)⁻¹ = ∑ 3ⁿ Xⁿ` over `ℝ`. -/
noncomputable def invOneSubThreeX : ℝ⟦X⟧ := PowerSeries.mk fun n ↦ (3 : ℝ) ^ n

/-- Unfolding formula for `invOneSubThreeX`. -/
theorem invOneSubThreeX_def : invOneSubThreeX = PowerSeries.mk fun n ↦ (3 : ℝ) ^ n := by rfl

@[simp] theorem coeff_invOneSubThreeX (n : ℕ) :
    PowerSeries.coeff n invOneSubThreeX = (3 : ℝ) ^ n := by simp [invOneSubThreeX_def]

theorem one_sub_three_X_mul_invOneSubThreeX :
    (1 - PowerSeries.C (3 : ℝ) * PowerSeries.X) * invOneSubThreeX = 1 := by
  ext n; cases n with
  | zero => simp [invOneSubThreeX_def]
  | succ m =>
    rw [sub_mul, one_mul, mul_assoc, map_sub, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul, coeff_invOneSubThreeX, coeff_invOneSubThreeX,
      PowerSeries.coeff_one, ite_eq_right_iff.mpr (by omega), pow_succ']
    ring

theorem onOpenDisc_invOneSubThreeX : invOneSubThreeX.OnOpenDisc (1 / 3) := by
  have h : invOneSubThreeX.OnOpenDisc ‖(3 : ℝ)‖⁻¹ := PowerSeries.onOpenDisc_mk_pow (3 : ℝ)
  simpa [Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)] using h

private theorem onOpenDisc_one_sub_C_mul_X (c : ℝ) :
    (1 - PowerSeries.C c * PowerSeries.X : ℝ⟦X⟧).OnOpenDisc (1 / 3) :=
  PowerSeries.onOpenDisc_one.sub ((PowerSeries.onOpenDisc_C c).mul PowerSeries.onOpenDisc_X)

private theorem evalAt_two_sevenths_one_sub_C_mul_X (c : ℝ) :
    (1 - PowerSeries.C c * PowerSeries.X : ℝ⟦X⟧).evalAt (2 / 7 : ℝ) = 1 - c * (2 / 7 : ℝ) := by
  have hb : ‖(2 / 7 : ℝ)‖ < 1 / 3 := by norm_num
  rw [evalAt_sub_onOpenDisc PowerSeries.onOpenDisc_one
      ((PowerSeries.onOpenDisc_C c).mul PowerSeries.onOpenDisc_X) hb,
    (PowerSeries.onOpenDisc_C c).evalAt_mul PowerSeries.onOpenDisc_X hb,
    PowerSeries.evalAt_one, PowerSeries.evalAt_C, PowerSeries.evalAt_X]
  simp

theorem evalAt_two_sevenths_invOneSubThreeX : invOneSubThreeX.evalAt (2 / 7 : ℝ) = 7 := by
  have hev := congrArg (fun f : ℝ⟦X⟧ ↦ f.evalAt (2 / 7 : ℝ)) one_sub_three_X_mul_invOneSubThreeX
  rw [(onOpenDisc_one_sub_C_mul_X 3).evalAt_mul onOpenDisc_invOneSubThreeX (by norm_num),
    evalAt_two_sevenths_one_sub_C_mul_X, PowerSeries.evalAt_one] at hev
  linarith

theorem onOpenDisc_meanderTotalSeries :
    (meanderTotalSeries ℝ motzkinStepSet).OnOpenDisc (1 / 3) := by
  have hrel := one_sub_three_mul_X_mul_meanderTotalSeries ℝ
  rw [← map_ofNat (PowerSeries.C (R := ℝ)) 3] at hrel
  have hmeq : meanderTotalSeries ℝ motzkinStepSet =
      invOneSubThreeX * (1 - PowerSeries.X * PowerSeries.motzkinSeries ℝ) := by
    rw [← hrel, ← mul_assoc, mul_comm invOneSubThreeX, one_sub_three_X_mul_invOneSubThreeX, one_mul]
  rw [hmeq]
  exact onOpenDisc_invOneSubThreeX.mul
    (PowerSeries.onOpenDisc_one.sub (PowerSeries.onOpenDisc_X.mul onOpenDisc_motzkinSeries))

theorem evalAt_two_sevenths_meanderTotalSeries :
    (meanderTotalSeries ℝ motzkinStepSet).evalAt (2 / 7 : ℝ) = 7 / 2 := by
  have hb : ‖(2 / 7 : ℝ)‖ < 1 / 3 := by norm_num
  have h3 : (3 : ℝ⟦X⟧) = PowerSeries.C 3 := (map_ofNat (PowerSeries.C (R := ℝ)) 3).symm
  have hrel := one_sub_three_mul_X_mul_meanderTotalSeries ℝ; rw [h3] at hrel
  have hev := congrArg (fun f : ℝ⟦X⟧ ↦ f.evalAt (2 / 7 : ℝ)) hrel
  rw [(onOpenDisc_one_sub_C_mul_X 3).evalAt_mul onOpenDisc_meanderTotalSeries hb,
    evalAt_two_sevenths_one_sub_C_mul_X, evalAt_sub_onOpenDisc PowerSeries.onOpenDisc_one
      (PowerSeries.onOpenDisc_X.mul onOpenDisc_motzkinSeries) hb,
    PowerSeries.onOpenDisc_X.evalAt_mul onOpenDisc_motzkinSeries hb,
    PowerSeries.evalAt_one, PowerSeries.evalAt_X, evalAt_two_sevenths_motzkinSeries] at hev
  linarith

/-- Analytic numerator `H_D(z) = (1 / 4) (3(1 - 3z) + √(1 - 2z - 3z²))` of `D(z)` after
clearing the simple pole `(1 - (7 / 2) z)`. -/
noncomputable def catEndNumSeries : ℝ⟦X⟧ :=
  PowerSeries.C (1 / 4 : ℝ) *
    (PowerSeries.C 3 * (1 - PowerSeries.C 3 * PowerSeries.X) +
      PowerSeries.posSqrt (PowerSeries.motzkinDiscriminant ℝ))

/-- Unfolding formula for `catEndNumSeries`. -/
theorem catEndNumSeries_def :
    catEndNumSeries =
      PowerSeries.C (1 / 4 : ℝ) *
        (PowerSeries.C 3 * (1 - PowerSeries.C 3 * PowerSeries.X) +
          PowerSeries.posSqrt (PowerSeries.motzkinDiscriminant ℝ)) := by rfl

private theorem cancel_left_inv {R : Type*} [CommRing R] {u v x y : R}
    (h : u * v = 1) (hxy : u * x = u * y) : x = y := by
  calc x = (v * u) * x := by rw [mul_comm v u, h, one_mul]
    _ = v * (u * x) := by ring
    _ = (v * u) * y := by rw [hxy]; ring
    _ = y := by rw [mul_comm v u, h, one_mul]

/-- Simple-pole factorization `(1 - (7 / 2) X) D(X) = H_D(X)` for `catEndSeries`. -/
theorem one_sub_seven_halves_X_mul_catEndSeries :
    (1 - PowerSeries.C (7 / 2 : ℝ) * PowerSeries.X) * catEndSeries ℝ motzkinStepSet =
      catEndNumSeries := by
  let M : ℝ⟦X⟧ := PowerSeries.motzkinSeries ℝ
  let Mtot : ℝ⟦X⟧ := meanderTotalSeries ℝ motzkinStepSet
  let D : ℝ⟦X⟧ := catEndSeries ℝ motzkinStepSet
  let S : ℝ⟦X⟧ := PowerSeries.posSqrt (PowerSeries.motzkinDiscriminant ℝ)
  let L3 : ℝ⟦X⟧ := 1 - PowerSeries.C (3 : ℝ) * PowerSeries.X
  have h3 : (3 : ℝ⟦X⟧) = PowerSeries.C 3 := (map_ofNat (PowerSeries.C (R := ℝ)) 3).symm
  have h7 : (7 : ℝ⟦X⟧) = PowerSeries.C 7 := (map_ofNat (PowerSeries.C (R := ℝ)) 7).symm
  have hMtot : L3 * Mtot = 1 - PowerSeries.X * M := by
    have h := one_sub_three_mul_X_mul_meanderTotalSeries ℝ; rwa [h3] at h
  have hD : (1 - PowerSeries.X * Mtot) * D = 1 := by
    have h := one_sub_singleCatEndSeries_mul_catEndSeries ℝ motzkinStepSet
    rwa [singleCatEndSeries_eq] at h
  have hS : 2 * PowerSeries.X ^ 2 * M = 1 - PowerSeries.X - S :=
    PowerSeries.two_mul_X_sq_mul_motzkinSeries_eq_sub_posSqrt ℝ
  have hSsq : S ^ 2 = 1 - 2 * PowerSeries.X - 3 * PowerSeries.X ^ 2 := by
    rw [PowerSeries.posSqrt_sq (PowerSeries.constantCoeff_motzkinDiscriminant (R := ℝ)),
      PowerSeries.motzkinDiscriminant_def]
  have h1 : 2 * L3 * (1 - PowerSeries.X * Mtot) = 3 * L3 - S := by
    rw [show 2 * L3 * (1 - PowerSeries.X * Mtot) = 2 * (L3 - PowerSeries.X * (L3 * Mtot)) by ring,
      hMtot]
    dsimp [L3]; rw [← h3]; linear_combination hS
  have h72 : (2 : ℝ⟦X⟧) * PowerSeries.C (7 / 2 : ℝ) = 7 := by
    rw [← map_ofNat (PowerSeries.C (R := ℝ)) 2, ← map_mul, h7]; congr 1; norm_num
  have h2sq : L3 * (2 * ((1 - PowerSeries.X * Mtot) * (3 * L3 + S))) =
      L3 * (8 * (1 - PowerSeries.C (7 / 2 : ℝ) * PowerSeries.X)) := by
    calc L3 * (2 * ((1 - PowerSeries.X * Mtot) * (3 * L3 + S)))
        = (2 * L3 * (1 - PowerSeries.X * Mtot)) * (3 * L3 + S) := by ring
      _ = 9 * L3 ^ 2 - S ^ 2 := by rw [h1]; ring
      _ = 4 * (1 - 3 * PowerSeries.X) * (2 - 7 * PowerSeries.X) := by
          dsimp [L3]; rw [← h3, hSsq]; ring
      _ = L3 * (8 * (1 - PowerSeries.C (7 / 2 : ℝ) * PowerSeries.X)) := by
          dsimp [L3]; rw [← h3]
          linear_combination 4 * (1 - 3 * PowerSeries.X) * PowerSeries.X * h72
  have hmul := congrArg (PowerSeries.C (1 / 8 : ℝ) * ·)
    (cancel_left_inv one_sub_three_X_mul_invOneSubThreeX h2sq)
  have h8 : PowerSeries.C (1 / 8 : ℝ) * (2 : ℝ⟦X⟧) = PowerSeries.C (1 / 4 : ℝ) := by
    rw [← map_ofNat (PowerSeries.C (R := ℝ)) 2, ← map_mul]; congr 1; norm_num
  have h8r : PowerSeries.C (1 / 8 : ℝ) * (8 : ℝ⟦X⟧) = 1 := by
    rw [← map_ofNat (PowerSeries.C (R := ℝ)) 8, ← map_mul, ← map_one (PowerSeries.C (R := ℝ))]
    congr 1; norm_num
  have hDcancel : PowerSeries.C (1 / 4 : ℝ) * ((1 - PowerSeries.X * Mtot) * (3 * L3 + S)) * D =
      (1 - PowerSeries.C (7 / 2 : ℝ) * PowerSeries.X) * D := by
    linear_combination D * hmul - D * ((1 - PowerSeries.X * Mtot) * (3 * L3 + S)) * h8 +
      D * (1 - PowerSeries.C (7 / 2 : ℝ) * PowerSeries.X) * h8r
  calc (1 - PowerSeries.C (7 / 2 : ℝ) * PowerSeries.X) * D
      = PowerSeries.C (1 / 4 : ℝ) * (((1 - PowerSeries.X * Mtot) * D) * (3 * L3 + S)) := by
        rw [← hDcancel]; ring
    _ = catEndNumSeries := by rw [hD, one_mul, catEndNumSeries_def, h3]

theorem onOpenDisc_catEndNumSeries : catEndNumSeries.OnOpenDisc (1 / 3) := by
  rw [catEndNumSeries_def]
  exact (PowerSeries.onOpenDisc_C (1 / 4 : ℝ)).mul
    (((PowerSeries.onOpenDisc_C (3 : ℝ)).mul (onOpenDisc_one_sub_C_mul_X 3)).add
      onOpenDisc_posSqrt_motzkinDiscriminant)

theorem evalAt_two_sevenths_catEndNumSeries :
    catEndNumSeries.evalAt (2 / 7 : ℝ) = 3 / 14 := by
  have hb : ‖(2 / 7 : ℝ)‖ < 1 / 3 := by norm_num
  have h3L3 := (PowerSeries.onOpenDisc_C (3 : ℝ)).mul (onOpenDisc_one_sub_C_mul_X 3)
  rw [catEndNumSeries_def, (PowerSeries.onOpenDisc_C (1 / 4 : ℝ)).evalAt_mul
      (h3L3.add onOpenDisc_posSqrt_motzkinDiscriminant) hb,
    h3L3.evalAt_add onOpenDisc_posSqrt_motzkinDiscriminant hb,
    (PowerSeries.onOpenDisc_C (3 : ℝ)).evalAt_mul (onOpenDisc_one_sub_C_mul_X 3) hb,
    PowerSeries.evalAt_C, PowerSeries.evalAt_C, evalAt_two_sevenths_one_sub_C_mul_X,
    evalAt_two_sevenths_posSqrt_motzkinDiscriminant]
  norm_num

/-- Analytic numerator `H_E(z) = H_D(z) M_Mot(z)` of `E_cat(z)` after clearing `(1 - (7 / 2) z)`. -/
noncomputable def catExcursionNumSeries : ℝ⟦X⟧ :=
  catEndNumSeries * PowerSeries.motzkinSeries ℝ

/-- Unfolding formula for `catExcursionNumSeries`. -/
theorem catExcursionNumSeries_def :
    catExcursionNumSeries = catEndNumSeries * PowerSeries.motzkinSeries ℝ := by rfl

/-- Simple-pole factorization `(1 - (7 / 2) X) E_cat(X) = H_E(X)` for `catExcursionSeries`. -/
theorem one_sub_seven_halves_X_mul_catExcursionSeries :
    (1 - PowerSeries.C (7 / 2 : ℝ) * PowerSeries.X) * catExcursionSeries ℝ motzkinStepSet =
      catExcursionNumSeries := by
  rw [catExcursionSeries_eq, excursionSeries_motzkin, ← mul_assoc,
    one_sub_seven_halves_X_mul_catEndSeries, catExcursionNumSeries_def]

theorem onOpenDisc_catExcursionNumSeries : catExcursionNumSeries.OnOpenDisc (1 / 3) :=
  onOpenDisc_catEndNumSeries.mul onOpenDisc_motzkinSeries

theorem evalAt_two_sevenths_catExcursionNumSeries :
    catExcursionNumSeries.evalAt (2 / 7 : ℝ) = 3 / 8 := by
  have hb : ‖(2 / 7 : ℝ)‖ < 1 / 3 := by norm_num
  rw [catExcursionNumSeries_def, onOpenDisc_catEndNumSeries.evalAt_mul onOpenDisc_motzkinSeries hb,
    evalAt_two_sevenths_catEndNumSeries, evalAt_two_sevenths_motzkinSeries]
  norm_num

/-- Every length `n` admits at least one Motzkin excursion with catastrophes (the flat path). -/
theorem card_motzkinCatExcursion_pos (n : ℕ) : 0 < Fintype.card (MotzkinCatExcursion n) :=
  Fintype.card_pos_iff.mpr ⟨CatMeander.ofSteps (fun _ ↦ .reg 0 (by simp))
    (fun _ ↦ 0) rfl rfl (fun _ ↦ by simp)⟩

/-- Denominator asymptotic from Section 4: `[z^n] E_M(z, 1) ~ (3 / 8) * (7 / 2)^n`. -/
theorem isEquivalent_card_motzkinCatExcursion :
    (fun n : ℕ ↦ (Fintype.card (MotzkinCatExcursion n) : ℝ)) ~[Filter.atTop]
      (fun n : ℕ ↦ (3 / 8 : ℝ) * (7 / 2 : ℝ) ^ n) := by
  have hrho_inv : ((2 / 7 : ℝ)⁻¹) = 7 / 2 := by norm_num
  have heq := isEquivalent_coeff_simple_pole onOpenDisc_catExcursionNumSeries
    (by norm_num : (0 : ℝ) < 2 / 7) (by norm_num : (2 / 7 : ℝ) < 1 / 3)
    (by rw [evalAt_two_sevenths_catExcursionNumSeries]; norm_num)
    (by simpa [hrho_inv] using one_sub_seven_halves_X_mul_catExcursionSeries)
  refine (heq.congr_left (Eventually.of_forall fun n ↦ by simp)).congr_right
    (Eventually.of_forall fun n ↦ ?_)
  dsimp only; rw [evalAt_two_sevenths_catExcursionNumSeries, ← inv_pow, hrho_inv]

/-! ### 3. Left-step recurrence for `CatMeander` and Lemma 23 (`lem:cum_size`) -/

private abbrev downPredType (n : ℕ) : ℕ → Type
  | 0 => Empty
  | j' + 1 => CatMeander motzkinStepSet n j' 0

private instance instFintypeDownPredType (n j : ℕ) : Fintype (downPredType n j) := by
  cases j <;> infer_instance

private theorem nextAlt?_reg_eq_some_iff {j k : ℕ} {s : ℤ} {hs : s ∈ motzkinStepSet} :
    (CatStep.reg s hs).nextAlt? j = some k ↔ 0 ≤ (j : ℤ) + s ∧ (k : ℤ) = (j : ℤ) + s := by
  rw [CatStep.nextAlt?_reg]; split_ifs with h0 <;> simp [h0]; omega

private def catSuccLeftEquiv (n j : ℕ) :
    CatMeander motzkinStepSet (n + 1) j 0 ≃
      CatMeander motzkinStepSet n 0 0 ⊕
        CatMeander motzkinStepSet n (j + 1) 0 ⊕
          CatMeander motzkinStepSet n j 0 ⊕ downPredType n j where
  toFun
    | .cons (.cat _) hst tail => .inl ((CatStep.nextAlt?_cat_eq_some_iff.mp hst).2 ▸ tail)
    | @CatMeander.cons _ _ _ k _ (.reg s hs) hst tail =>
      have h := nextAlt?_reg_eq_some_iff.mp hst
      if hs1 : s = 1 then .inr (.inl ((by omega : k = j + 1) ▸ tail))
      else if hs0 : s = 0 then .inr (.inr (.inl ((by omega : k = j) ▸ tail)))
      else
        have hm1 : s = -1 := by have := (mem_motzkinStepSet s).mp hs; omega
        .inr (.inr (.inr (match j, h.1, h.2 with
          | 0, h0, _ => False.elim (by omega)
          | j' + 1, _, hk => (by omega : k = j') ▸ tail)))
  invFun
    | .inl tail => .cons (.cat j) (by simp) tail
    | .inr (.inl tail) => .cons (.reg 1 (by simp)) (nextAlt?_reg_eq_some_iff.mpr (by omega)) tail
    | .inr (.inr (.inl tail)) =>
        .cons (.reg 0 (by simp)) (nextAlt?_reg_eq_some_iff.mpr (by omega)) tail
    | .inr (.inr (.inr tail)) =>
      match j, tail with
      | 0, x => x.elim
      | _ + 1, tail =>
          .cons (.reg (-1) (by simp)) (nextAlt?_reg_eq_some_iff.mpr (by omega)) tail
  left_inv w := by
    cases w with
    | @cons _ _ k₀ _ st hst tail =>
      cases st with
      | cat _ => obtain ⟨rfl, rfl⟩ := CatStep.nextAlt?_cat_eq_some_iff.mp hst; rfl
      | reg s hs =>
        obtain ⟨h0, hk⟩ := nextAlt?_reg_eq_some_iff.mp hst
        rcases (mem_motzkinStepSet s).mp hs with rfl | rfl | rfl
        · cases j with
          | zero => omega
          | succ j' =>
            obtain rfl : k₀ = j' := by omega
            dsimp only; simp
        · obtain rfl : k₀ = j := by omega
          dsimp only; simp
        · obtain rfl : k₀ = j + 1 := by omega
          dsimp only; simp
  right_inv
    | .inl _ | .inr (.inl _) | .inr (.inr (.inl _)) => rfl
    | .inr (.inr (.inr x)) => by cases j with | zero => exact x.elim | succ _ => rfl

private theorem sum_catSuccLeft {M : Type*} [AddCommMonoid M] (n j : ℕ)
    (f : ∀ {m k : ℕ}, CatMeander motzkinStepSet m k 0 → M)
    (gcat : CatMeander motzkinStepSet n 0 0 → M)
    (gdown : ∀ k : ℕ, CatMeander motzkinStepSet n k 0 → M)
    (hc : ∀ (hst : (CatStep.cat (S := motzkinStepSet) j).nextAlt? j = some 0)
      (t : CatMeander motzkinStepSet n 0 0), f (.cons (.cat j) hst t) = gcat t)
    (h1 : ∀ (hst : (CatStep.reg 1 (by simp)).nextAlt? j = some (j + 1))
      (t : CatMeander motzkinStepSet n (j + 1) 0), f (.cons (.reg 1 (by simp)) hst t) = f t)
    (h0 : ∀ (hst : (CatStep.reg 0 (by simp)).nextAlt? j = some j)
      (t : CatMeander motzkinStepSet n j 0), f (.cons (.reg 0 (by simp)) hst t) = f t)
    (hm1 : ∀ (j' : ℕ) (hst : (CatStep.reg (-1) (by simp)).nextAlt? j = some j')
      (t : CatMeander motzkinStepSet n j' 0), f (.cons (.reg (-1) (by simp)) hst t) = gdown j' t) :
    ∑ w : CatMeander motzkinStepSet (n + 1) j 0, f w =
      (∑ t : CatMeander motzkinStepSet n 0 0, gcat t) +
        (∑ t : CatMeander motzkinStepSet n (j + 1) 0, f t) +
        (∑ t : CatMeander motzkinStepSet n j 0, f t) +
        (match j with | 0 => 0 | j' + 1 => ∑ t : CatMeander motzkinStepSet n j' 0, gdown j' t) := by
  rw [← Fintype.sum_equiv (catSuccLeftEquiv n j).symm _ f (fun _ ↦ rfl),
    Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [catSuccLeftEquiv, Equiv.coe_fn_symm_mk]
  rw [Finset.sum_congr rfl (fun t _ ↦ hc _ t), Finset.sum_congr rfl (fun t _ ↦ h1 _ t),
    Finset.sum_congr rfl (fun t _ ↦ h0 _ t)]
  cases j with
  | zero => simp; abel
  | succ j' => dsimp only [downPredType]; rw [Finset.sum_congr rfl (fun t _ ↦ hm1 j' _ t)]; abel

private theorem eq_of_catAlt_rec {A : Type*} [Ring A] (F G : ℕ → PowerSeries A)
    (a : ℕ → PowerSeries A) (b : A)
    (hc0 : ∀ j, PowerSeries.constantCoeff (F j) = PowerSeries.constantCoeff (G j))
    (hF0 : F 0 = a 0 + 2 * PowerSeries.X * F 0 + PowerSeries.X * F 1)
    (hG0 : G 0 = a 0 + 2 * PowerSeries.X * G 0 + PowerSeries.X * G 1)
    (hFS : ∀ j, F (j + 1) = a (j + 1) + PowerSeries.X * F 0 + PowerSeries.X * F (j + 2) +
      PowerSeries.X * F (j + 1) + PowerSeries.C b * PowerSeries.X * F j)
    (hGS : ∀ j, G (j + 1) = a (j + 1) + PowerSeries.X * G 0 + PowerSeries.X * G (j + 2) +
      PowerSeries.X * G (j + 1) + PowerSeries.C b * PowerSeries.X * G j) :
    F 0 = G 0 := by
  suffices h : ∀ n j : ℕ, PowerSeries.coeff n (F j) = PowerSeries.coeff n (G j) from
    PowerSeries.ext (fun n ↦ h n 0)
  intro n; induction n with
  | zero => intro j; simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply] using hc0 j
  | succ m ih =>
    intro j; cases j with
    | zero =>
      rw [congrArg (PowerSeries.coeff (m + 1)) hF0, congrArg (PowerSeries.coeff (m + 1)) hG0]
      simp only [map_add, ← map_ofNat (PowerSeries.C (R := A)) 2, mul_assoc,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, ih 0, ih 1]
    | succ k =>
      rw [congrArg (PowerSeries.coeff (m + 1)) (hFS k),
        congrArg (PowerSeries.coeff (m + 1)) (hGS k)]
      simp only [map_add, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
        ih 0, ih (k + 2), ih (k + 1), ih k]

private theorem factor_Q₀ :
    invOneSubThreeX * (1 - (PowerSeries.C (4 : ℝ) - PowerSeries.X *
        PowerSeries.motzkinSeries ℝ) * PowerSeries.X) * catEndNumSeries =
      1 - PowerSeries.C (7 / 2 : ℝ) * PowerSeries.X := by
  let z : ℝ⟦X⟧ := PowerSeries.X; let M : ℝ⟦X⟧ := PowerSeries.motzkinSeries ℝ
  let Mtot : ℝ⟦X⟧ := meanderTotalSeries ℝ motzkinStepSet
  let L3 : ℝ⟦X⟧ := 1 - PowerSeries.C (3 : ℝ) * z
  have h3 : (3 : ℝ⟦X⟧) = PowerSeries.C 3 := (map_ofNat (PowerSeries.C (R := ℝ)) 3).symm
  have h4 : (4 : ℝ⟦X⟧) = PowerSeries.C 4 := (map_ofNat (PowerSeries.C (R := ℝ)) 4).symm
  have hMtot : L3 * Mtot = 1 - z * M := by
    have h := one_sub_three_mul_X_mul_meanderTotalSeries ℝ; rwa [h3] at h
  have hQ₀Mtot : 1 - (PowerSeries.C (4 : ℝ) - z * M) * z = L3 * (1 - z * Mtot) := by
    calc 1 - (PowerSeries.C (4 : ℝ) - z * M) * z
        = L3 - z * (1 - z * M) := by dsimp [L3]; rw [← h4, ← h3]; ring
      _ = L3 * (1 - z * Mtot) := by rw [← hMtot]; ring
  have hD : (1 - z * Mtot) * catEndSeries ℝ motzkinStepSet = 1 := by
    have h := one_sub_singleCatEndSeries_mul_catEndSeries ℝ motzkinStepSet
    rwa [singleCatEndSeries_eq] at h
  have hL3inv : invOneSubThreeX * L3 = 1 := by
    rw [mul_comm]; exact one_sub_three_X_mul_invOneSubThreeX
  rw [← one_sub_seven_halves_X_mul_catEndSeries, hQ₀Mtot]
  calc invOneSubThreeX * (L3 * (1 - z * Mtot)) *
        ((1 - PowerSeries.C (7 / 2 : ℝ) * z) * catEndSeries ℝ motzkinStepSet)
      = (invOneSubThreeX * L3) * (((1 - z * Mtot) * catEndSeries ℝ motzkinStepSet) *
          (1 - PowerSeries.C (7 / 2 : ℝ) * z)) := by ring
    _ = 1 - PowerSeries.C (7 / 2 : ℝ) * z := by rw [hL3inv, hD, one_mul, one_mul]

private theorem not_exists_tendsto_nhds_of_tendsto_atTop {f : ℕ → ℝ}
    (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    ¬ ∃ L : ℝ, Filter.Tendsto f Filter.atTop (nhds L) := by
  rintro ⟨L, hL⟩
  obtain ⟨n, hn1, hn2⟩ := ((hL.eventually (Iio_mem_nhds (lt_add_one L))).and
    (hf.eventually (eventually_ge_atTop (L + 1)))).exists
  linarith

private theorem tendsto_atTop_of_div_nat_pos {f : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hf : Filter.Tendsto (fun n : ℕ ↦ f n / (n : ℝ)) Filter.atTop (nhds c)) :
    Filter.Tendsto f Filter.atTop Filter.atTop := by
  refine (hf.pos_mul_atTop hc tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hn)

private theorem isEquivalent_mul_nat_of_tendsto_div_nat {f : ℕ → ℝ} {c : ℝ} (hc : c ≠ 0)
    (hf : Filter.Tendsto (fun n : ℕ ↦ f n / (n : ℝ)) Filter.atTop (nhds c)) :
    f ~[Filter.atTop] (fun n : ℕ ↦ c * (n : ℝ)) := by
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · have hdiv := hf.div_const c; rw [div_self hc] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n _; simp only [Pi.div_apply]; ring
  · filter_upwards [eventually_ne_atTop 0] with n hn
    exact mul_ne_zero hc (Nat.cast_ne_zero.mpr hn)

/-- Expected cumulative size `E[S_n]` of all catastrophes in a uniformly random
`MotzkinCatExcursion n`. -/
noncomputable def expectedCumCatSize (n : ℕ) : ℝ :=
  (∑ w : MotzkinCatExcursion n, (w.cumCatSize : ℝ)) /
    (Fintype.card (MotzkinCatExcursion n) : ℝ)

/-- Unfolding formula for `expectedCumCatSize`. -/
theorem expectedCumCatSize_def (n : ℕ) :
    expectedCumCatSize n =
      (∑ w : MotzkinCatExcursion n, (w.cumCatSize : ℝ)) /
        (Fintype.card (MotzkinCatExcursion n) : ℝ) := by rfl

/-- Generating series `∑_n (∑ w, w.cumCatSize) X^n` of cumulative catastrophe sizes. -/
noncomputable def cumCatSizeSeries (R : Type*) [CommSemiring R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ ∑ w : MotzkinCatExcursion n, (w.cumCatSize : R)

/-- Unfolding formula for `cumCatSizeSeries`. -/
theorem cumCatSizeSeries_def (R : Type*) [CommSemiring R] :
    cumCatSizeSeries R =
      PowerSeries.mk fun n ↦ ∑ w : MotzkinCatExcursion n, (w.cumCatSize : R) := by rfl

@[simp] theorem coeff_cumCatSizeSeries (R : Type*) [CommSemiring R] (n : ℕ) :
    PowerSeries.coeff n (cumCatSizeSeries R) =
      ∑ w : MotzkinCatExcursion n, (w.cumCatSize : R) := by simp [cumCatSizeSeries_def]

private noncomputable def catCumAltSeries (j : ℕ) : ℝ⟦X⟧ :=
  PowerSeries.mk fun n ↦ ∑ w : CatMeander motzkinStepSet n j 0, (w.cumCatSize : ℝ)

/-- Analytic numerator `H_cum` of `cumCatSizeSeries ℝ` after clearing `(1 - (7 / 2) X)^2`. -/
noncomputable def cumCatNumSeries : ℝ⟦X⟧ :=
  catEndNumSeries ^ 2 * (PowerSeries.X ^ 2 * invOneSubThreeX * PowerSeries.motzkinSeries ℝ) *
    PowerSeries.motzkinSeries ℝ

/-- Unfolding formula for `cumCatNumSeries`. -/
theorem cumCatNumSeries_def :
    cumCatNumSeries =
      catEndNumSeries ^ 2 * (PowerSeries.X ^ 2 * invOneSubThreeX * PowerSeries.motzkinSeries ℝ) *
        PowerSeries.motzkinSeries ℝ := by rfl

private theorem one_sub_three_X_mul_catCum_eq :
    (1 - (PowerSeries.C (4 : ℝ) - PowerSeries.X * PowerSeries.motzkinSeries ℝ) * PowerSeries.X) *
      cumCatSizeSeries ℝ =
      PowerSeries.X ^ 2 * PowerSeries.motzkinSeries ℝ * catExcursionSeries ℝ motzkinStepSet := by
  let z : ℝ⟦X⟧ := PowerSeries.X; let M : ℝ⟦X⟧ := PowerSeries.motzkinSeries ℝ
  let C₀ : ℝ⟦X⟧ := catExcursionSeries ℝ motzkinStepSet
  let L3 : ℝ⟦X⟧ := 1 - PowerSeries.C (3 : ℝ) * z; let u : ℝ⟦X⟧ := z * M
  let Q₀ : ℝ⟦X⟧ := 1 - (PowerSeries.C (4 : ℝ) - u) * z
  have h3 : (3 : ℝ⟦X⟧) = PowerSeries.C 3 := (map_ofNat (PowerSeries.C (R := ℝ)) 3).symm
  have h4 : (4 : ℝ⟦X⟧) = PowerSeries.C 4 := (map_ofNat (PowerSeries.C (R := ℝ)) 4).symm
  have hM : z ^ 2 * M ^ 2 + z * M + 1 = M := PowerSeries.motzkinSeries_eq ℝ
  have hu : z * u ^ 2 + (z - 1) * u + z = 0 := by dsimp [u]; linear_combination z * hM
  have hMu : (1 - z - z * u) * M = 1 := by dsimp [u]; linear_combination -hM
  obtain ⟨Q₀inv, hQ₀inv⟩ := (PowerSeries.isUnit_iff_constantCoeff.mpr
    (by simp [Q₀, z] : IsUnit (PowerSeries.constantCoeff Q₀))).exists_right_inv
  let S₀ : ℝ⟦X⟧ := Q₀inv * (z ^ 2 * M * C₀)
  have hS₀ : Q₀ * S₀ = z ^ 2 * M * C₀ := by dsimp [S₀]; rw [← mul_assoc, hQ₀inv, one_mul]
  let T : ℕ → ℝ⟦X⟧ := fun j ↦
    invOneSubThreeX ^ 2 * (z * L3 * S₀ + PowerSeries.C (j : ℝ) * (z * L3 * C₀) +
      L3 * (1 - PowerSeries.C (4 : ℝ) * z) * S₀ * u ^ j)
  have hL3sq : L3 ^ 2 * invOneSubThreeX ^ 2 = 1 := by
    rw [← mul_pow, one_sub_three_X_mul_invOneSubThreeX, one_pow]
  have hLk : ∀ k : ℕ, L3 ^ 2 * T k = z * L3 * S₀ + PowerSeries.C (k : ℝ) * (z * L3 * C₀) +
      L3 * (1 - PowerSeries.C 4 * z) * S₀ * u ^ k := fun k ↦ by
    dsimp [T]; rw [← mul_assoc, hL3sq, one_mul]
  have hT0 : T 0 = S₀ := by
    refine cancel_left_inv hL3sq ?_; rw [hLk 0]
    simp only [Nat.cast_zero, map_zero, zero_mul, add_zero, pow_zero, mul_one]
    dsimp [L3]; rw [← h4, ← h3]; ring
  have hc0 : ∀ j : ℕ, PowerSeries.constantCoeff (catCumAltSeries j) =
      PowerSeries.constantCoeff (T j) := fun j ↦ by
    have hL : PowerSeries.constantCoeff (catCumAltSeries j) = 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, catCumAltSeries, PowerSeries.coeff_mk]
      cases j with
      | zero =>
        simp [show ∀ w : CatMeander motzkinStepSet 0 0 0, w.cumCatSize = 0 from
          fun w ↦ by cases w; simp]
      | succ k =>
        have : IsEmpty (CatMeander motzkinStepSet 0 (k + 1) 0) := ⟨fun w ↦ by cases w⟩
        simp
    have hR : PowerSeries.constantCoeff (T j) = 0 := by
      simpa [S₀, L3, z] using congrArg PowerSeries.constantCoeff (hLk j)
    exact hL.trans hR.symm
  have hF0 : catCumAltSeries 0 = 0 + 2 * z * catCumAltSeries 0 + z * catCumAltSeries 1 := by
    ext n; cases n with
    | zero =>
      simp [catCumAltSeries, z, PowerSeries.coeff_zero_eq_constantCoeff_apply,
        show ∀ w : CatMeander motzkinStepSet 0 0 0, w.cumCatSize = 0 from
          fun w ↦ by cases w; simp]
    | succ m =>
      have hsum := sum_catSuccLeft (M := ℝ) m 0
        (f := fun {r k} (w : CatMeander motzkinStepSet r k 0) ↦ (w.cumCatSize : ℝ))
        (gcat := fun t ↦ (t.cumCatSize : ℝ)) (gdown := fun _ t ↦ (t.cumCatSize : ℝ))
        (fun _ t ↦ by simp) (fun _ t ↦ by simp) (fun _ t ↦ by simp)
        (fun _ hst _ ↦ absurd (nextAlt?_reg_eq_some_iff.mp hst).2 (by omega))
      simp only [add_zero] at hsum
      rw [zero_add, map_add, ← map_ofNat (PowerSeries.C (R := ℝ)) 2, mul_assoc,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul]
      simp only [catCumAltSeries, PowerSeries.coeff_mk]; linear_combination hsum
  have hFS : ∀ j : ℕ, catCumAltSeries (j + 1) =
      (PowerSeries.C ((j + 1 : ℕ) : ℝ) * z * C₀) + z * catCumAltSeries 0 +
        z * catCumAltSeries (j + 2) + z * catCumAltSeries (j + 1) +
        PowerSeries.C (1 : ℝ) * z * catCumAltSeries j := by
    intro j; ext n; cases n with
    | zero =>
      have : IsEmpty (CatMeander motzkinStepSet 0 (j + 1) 0) := ⟨fun w ↦ by cases w⟩
      simp [catCumAltSeries, z, PowerSeries.coeff_zero_eq_constantCoeff_apply]
    | succ m =>
      have hsum := sum_catSuccLeft (M := ℝ) m (j + 1)
        (f := fun {r k} (w : CatMeander motzkinStepSet r k 0) ↦ (w.cumCatSize : ℝ))
        (gcat := fun t ↦ (t.cumCatSize : ℝ) + ((j + 1 : ℕ) : ℝ))
        (gdown := fun _ t ↦ (t.cumCatSize : ℝ))
        (fun _ t ↦ by simp [add_comm]) (fun _ t ↦ by simp) (fun _ t ↦ by simp)
        (fun j' hst t ↦ by
          obtain rfl : j' = j := by have := (nextAlt?_reg_eq_some_iff.mp hst).2; omega
          simp)
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
      simp only [map_one, one_mul, map_add, mul_assoc, z, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_succ_X_mul, catCumAltSeries, C₀, coeff_catExcursionSeries,
        PowerSeries.coeff_mk]
      linear_combination hsum
  have hTrec0 : T 0 = 0 + 2 * z * T 0 + z * T 1 := by
    refine cancel_left_inv hL3sq (sub_eq_zero.mp ?_)
    have hpoly : (1 - 2 * z) * L3 - z ^ 2 - z * (1 - PowerSeries.C 4 * z) * u =
        (1 - z - z * u) * Q₀ := by dsimp [L3, Q₀]; rw [← h3, ← h4]; linear_combination z * hu
    have hL3def : z * L3 + L3 * (1 - PowerSeries.C 4 * z) = L3 ^ 2 := by
      dsimp [L3]; rw [← h3, ← h4]; ring
    have h0 := hLk 0; have h1 := hLk 1
    simp only [Nat.cast_zero, map_zero, zero_mul, add_zero, pow_zero, mul_one, Nat.cast_one,
      map_one, one_mul, pow_one] at h0 h1
    linear_combination (1 - 2 * z) * h0 - z * h1 +
      (1 - 2 * z) * S₀ * hL3def + L3 * S₀ * hpoly + L3 * (1 - z - z * u) * hS₀ +
      L3 * z ^ 2 * C₀ * hMu
  have hTrecS : ∀ j : ℕ, T (j + 1) = (PowerSeries.C ((j + 1 : ℕ) : ℝ) * z * C₀) + z * T 0 +
      z * T (j + 2) + z * T (j + 1) + PowerSeries.C (1 : ℝ) * z * T j := fun j ↦ by
    refine cancel_left_inv hL3sq (sub_eq_zero.mp ?_)
    have hL33 : L3 + 3 * z = 1 := by dsimp [L3]; rw [← h3]; ring
    have hu' : z * u ^ (j + 2) + z * u ^ (j + 1) + z * u ^ j = u ^ (j + 1) := by
      linear_combination u ^ j * hu
    have hC3 : PowerSeries.C ((j + 2 : ℕ) : ℝ) + PowerSeries.C ((j + 1 : ℕ) : ℝ) +
        PowerSeries.C (j : ℝ) = (3 : ℝ⟦X⟧) * PowerSeries.C ((j + 1 : ℕ) : ℝ) := by
      rw [h3, ← map_mul, ← map_add, ← map_add]; congr 1; push_cast; ring
    rw [hT0]; simp only [map_one, one_mul]
    linear_combination (1 - z) * hLk (j + 1) - z * hLk (j + 2) - z * hLk j -
      L3 * (z * S₀ + PowerSeries.C ((j + 1 : ℕ) : ℝ) * z * C₀) * hL33 -
      L3 * (1 - PowerSeries.C 4 * z) * S₀ * hu' - z ^ 2 * L3 * C₀ * hC3
  have hmain : catCumAltSeries 0 = T 0 :=
    eq_of_catAlt_rec catCumAltSeries T (fun k ↦ PowerSeries.C (k : ℝ) * z * C₀) 1
      hc0 (by simpa using hF0) (by simpa using hTrec0) hFS hTrecS
  change cumCatSizeSeries ℝ = T 0 at hmain
  rw [hmain, hT0]; exact hS₀

theorem one_sub_seven_halves_X_sq_mul_cumCatSizeSeries :
    (1 - PowerSeries.C (7 / 2 : ℝ) * PowerSeries.X) ^ 2 * cumCatSizeSeries ℝ = cumCatNumSeries := by
  let L72 : ℝ⟦X⟧ := 1 - PowerSeries.C (7 / 2 : ℝ) * PowerSeries.X
  let Q₀ : ℝ⟦X⟧ :=
    1 - (PowerSeries.C (4 : ℝ) - PowerSeries.X * PowerSeries.motzkinSeries ℝ) * PowerSeries.X
  calc L72 ^ 2 * cumCatSizeSeries ℝ
      = invOneSubThreeX * catEndNumSeries * L72 * (Q₀ * cumCatSizeSeries ℝ) := by
        rw [sq, show L72 = 1 - PowerSeries.C (7 / 2 : ℝ) * PowerSeries.X from rfl, ← factor_Q₀]
        dsimp [Q₀]; ring
    _ = invOneSubThreeX * catEndNumSeries * (PowerSeries.X ^ 2 * PowerSeries.motzkinSeries ℝ) *
          (L72 * catExcursionSeries ℝ motzkinStepSet) := by
        rw [one_sub_three_X_mul_catCum_eq]; ring
    _ = cumCatNumSeries := by
        rw [one_sub_seven_halves_X_mul_catExcursionSeries, catExcursionNumSeries_def,
          cumCatNumSeries_def]; ring

theorem onOpenDisc_cumCatNumSeries : cumCatNumSeries.OnOpenDisc (1 / 3) := by
  rw [cumCatNumSeries_def]
  exact ((onOpenDisc_catEndNumSeries.pow 2).mul
    (((PowerSeries.onOpenDisc_X.pow 2).mul onOpenDisc_invOneSubThreeX).mul
      onOpenDisc_motzkinSeries)).mul onOpenDisc_motzkinSeries

theorem evalAt_two_sevenths_cumCatNumSeries :
    cumCatNumSeries.evalAt (2 / 7 : ℝ) = 9 / 112 := by
  have hb : ‖(2 / 7 : ℝ)‖ < 1 / 3 := by norm_num
  have hX2 : (PowerSeries.X ^ 2 : ℝ⟦X⟧).OnOpenDisc (1 / 3) := PowerSeries.onOpenDisc_X.pow 2
  have hX2inv := hX2.mul onOpenDisc_invOneSubThreeX
  have hmid := hX2inv.mul onOpenDisc_motzkinSeries
  rw [cumCatNumSeries_def, ((onOpenDisc_catEndNumSeries.pow 2).mul hmid).evalAt_mul
      onOpenDisc_motzkinSeries hb, (onOpenDisc_catEndNumSeries.pow 2).evalAt_mul hmid hb,
    evalAt_pow_onOpenDisc onOpenDisc_catEndNumSeries 2 hb,
    hX2inv.evalAt_mul onOpenDisc_motzkinSeries hb, hX2.evalAt_mul onOpenDisc_invOneSubThreeX hb,
    evalAt_X_pow, evalAt_two_sevenths_catEndNumSeries, evalAt_two_sevenths_invOneSubThreeX,
    evalAt_two_sevenths_motzkinSeries]
  norm_num

/-- **Lemma 23 (`lem:cum_size`), normalized ratio form:** `E[S_n] / n → 3 / 14` as `n → ∞`. -/
theorem tendsto_expectedCumCatSize_div_nat :
    Filter.Tendsto (fun n : ℕ ↦ expectedCumCatSize n / (n : ℝ))
      Filter.atTop (nhds (3 / 14 : ℝ)) := by
  have hrho_inv : ((2 / 7 : ℝ)⁻¹) = 7 / 2 := by norm_num
  have hlim := tendsto_coeff_div_coeff_div_nat_double_simple_pole
    onOpenDisc_catExcursionNumSeries onOpenDisc_cumCatNumSeries
    (by norm_num : (0 : ℝ) < 2 / 7) (by norm_num : (2 / 7 : ℝ) < 1 / 3)
    (by rw [evalAt_two_sevenths_catExcursionNumSeries]; norm_num)
    (by simpa [hrho_inv] using one_sub_seven_halves_X_mul_catExcursionSeries)
    (by simpa [hrho_inv] using one_sub_seven_halves_X_sq_mul_cumCatSizeSeries)
  rw [evalAt_two_sevenths_cumCatNumSeries, evalAt_two_sevenths_catExcursionNumSeries] at hlim
  norm_num at hlim; refine hlim.congr fun n ↦ ?_; simp [expectedCumCatSize_def]

/-- **Lemma 23 (`lem:cum_size`), asymptotic equivalence form:** `E[S_n] ~ (3 / 14) n`. -/
theorem isEquivalent_expectedCumCatSize :
    expectedCumCatSize ~[Filter.atTop] (fun n : ℕ ↦ (3 / 14 : ℝ) * (n : ℝ)) :=
  isEquivalent_mul_nat_of_tendsto_div_nat (by norm_num) tendsto_expectedCumCatSize_div_nat

/-- `E[S_n] → +∞` as `n → ∞`. -/
theorem tendsto_expectedCumCatSize_atTop :
    Filter.Tendsto expectedCumCatSize Filter.atTop Filter.atTop :=
  tendsto_atTop_of_div_nat_pos (by norm_num) tendsto_expectedCumCatSize_div_nat

/-- **Counterexample for Lemma 23 (`lem:cum_size`, L583):** `E[S_n]` diverges to `+∞` and
therefore has no finite real limit `L` as `n → ∞`. -/
theorem lem_cum_size_literal_limit_false :
    ¬ ∃ L : ℝ, Filter.Tendsto expectedCumCatSize Filter.atTop (nhds L) :=
  not_exists_tendsto_nhds_of_tendsto_atTop tendsto_expectedCumCatSize_atTop

/-- **Counterexample for Lemma 23 (L597):** `E[S_n] = (3 / 14) n` fails for finite `n`
(e.g., at `n = 1`, `E[S_1] = 0 ≠ 3 / 14`). -/
theorem lem_cum_size_exact_eq_false :
    ∃ n : ℕ, expectedCumCatSize n ≠ (3 / 14 : ℝ) * (n : ℝ) := by
  refine ⟨1, ?_⟩
  have hzero : ∀ w : MotzkinCatExcursion 1, w.cumCatSize = 0 := fun w ↦ by
    cases w with | cons st hst tail =>
      cases tail; cases st with
      | reg _ _ => simp [CatMeander.cumCatSize_cons, CatMeander.cumCatSize_nil, CatStep.catSize_reg]
      | cat _ =>
        obtain ⟨rfl, _⟩ := CatStep.nextAlt?_cat_eq_some_iff.mp hst
        simp [CatMeander.cumCatSize_cons, CatMeander.cumCatSize_nil, CatStep.catSize_cat]
  simp [expectedCumCatSize_def, hzero]; norm_num

/-! ### 4. Bivariate `SE`-step series and Lemma 24 (`lem:no-SE`) -/

/-- Expected number `E[X_n]` of `SE` steps in a uniformly random `MotzkinCatExcursion n`. -/
noncomputable def expectedCatSeSteps (n : ℕ) : ℝ :=
  (∑ w : MotzkinCatExcursion n, (w.seStepCount : ℝ)) /
    (Fintype.card (MotzkinCatExcursion n) : ℝ)

/-- Unfolding formula for `expectedCatSeSteps`. -/
theorem expectedCatSeSteps_def (n : ℕ) :
    expectedCatSeSteps n =
      (∑ w : MotzkinCatExcursion n, (w.seStepCount : ℝ)) /
        (Fintype.card (MotzkinCatExcursion n) : ℝ) := by rfl

/-- Univariate generating series `∑_n (∑ w, w.seStepCount) X^n` of total `SE` step counts. -/
noncomputable def catSeSumSeries (R : Type*) [CommSemiring R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ ∑ w : MotzkinCatExcursion n, (w.seStepCount : R)

/-- Unfolding formula for `catSeSumSeries`. -/
theorem catSeSumSeries_def (R : Type*) [CommSemiring R] :
    catSeSumSeries R =
      PowerSeries.mk fun n ↦ ∑ w : MotzkinCatExcursion n, (w.seStepCount : R) := by rfl

@[simp] theorem coeff_catSeSumSeries (R : Type*) [CommSemiring R] (n : ℕ) :
    PowerSeries.coeff n (catSeSumSeries R) =
      ∑ w : MotzkinCatExcursion n, (w.seStepCount : R) := by simp [catSeSumSeries_def]

/-- Univariate generating series `∑_n (∑ w, walkSeCount w) X^n` for classical excursions. -/
noncomputable def excSeSumSeries (R : Type*) [CommSemiring R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ ∑ w : Excursion motzkinStepSet n, (walkSeCount w.1 : R)

/-- Unfolding formula for `excSeSumSeries`. -/
theorem excSeSumSeries_def (R : Type*) [CommSemiring R] :
    excSeSumSeries R =
      PowerSeries.mk fun n ↦ ∑ w : Excursion motzkinStepSet n, (walkSeCount w.1 : R) := by rfl

/-- Bivariate generating series `E_M(z, x) ∈ R[x]⟦z⟧` of Motzkin excursions with catastrophes,
with `z` marking length and `x` marking `SE` step count. -/
noncomputable def catExcursionSeBivarSeries (R : Type*) [CommSemiring R] :
    PowerSeries (Polynomial R) :=
  PowerSeries.mk fun n ↦ ∑ w : MotzkinCatExcursion n, Polynomial.X ^ w.seStepCount

/-- Unfolding formula for `catExcursionSeBivarSeries`. -/
theorem catExcursionSeBivarSeries_def (R : Type*) [CommSemiring R] :
    catExcursionSeBivarSeries R =
      PowerSeries.mk fun n ↦ ∑ w : MotzkinCatExcursion n, Polynomial.X ^ w.seStepCount := by rfl

@[simp] theorem coeff_catExcursionSeBivarSeries (R : Type*) [CommSemiring R] (n : ℕ) :
    PowerSeries.coeff n (catExcursionSeBivarSeries R) =
      ∑ w : MotzkinCatExcursion n, Polynomial.X ^ w.seStepCount := by
  simp [catExcursionSeBivarSeries_def]

/-- Coefficient extraction `[z^n x^k] E_M(z, x)` equals the count of length-`n` Motzkin excursions
with catastrophes having exactly `k` `SE` steps. -/
theorem coeff_coeff_catExcursionSeBivarSeries (R : Type*) [CommSemiring R] (n k : ℕ) :
    (PowerSeries.coeff n (catExcursionSeBivarSeries R)).coeff k =
      (Fintype.card { w : MotzkinCatExcursion n // w.seStepCount = k } : R) := by
  rw [coeff_catExcursionSeBivarSeries, show (∑ w : MotzkinCatExcursion n,
      (Polynomial.X : Polynomial R) ^ w.seStepCount).coeff k =
      ∑ w : MotzkinCatExcursion n, ((Polynomial.X : Polynomial R) ^ w.seStepCount).coeff k from
      map_sum (Polynomial.lcoeff R k) _ _]
  simp only [Polynomial.coeff_X_pow]
  have hsum : (∑ w : MotzkinCatExcursion n, if k = w.seStepCount then (1 : R) else 0) =
      ∑ w : MotzkinCatExcursion n, if w.seStepCount = k then (1 : R) else 0 :=
    Finset.sum_congr rfl fun _ _ ↦ by simp [eq_comm]
  rw [hsum, Finset.sum_boole (R := R), ← Fintype.card_subtype]

/-- Bivariate generating series `E(z, x)` of classical Motzkin excursions (`x` marking `SE`). -/
noncomputable def classicExcSeBivarSeries (R : Type*) [CommSemiring R] :
    PowerSeries (Polynomial R) :=
  PowerSeries.mk fun n ↦ ∑ w : Excursion motzkinStepSet n, Polynomial.X ^ walkSeCount w.1

/-- Unfolding formula for `classicExcSeBivarSeries`. -/
theorem classicExcSeBivarSeries_def (R : Type*) [CommSemiring R] :
    classicExcSeBivarSeries R = PowerSeries.mk fun n ↦
      ∑ w : Excursion motzkinStepSet n, Polynomial.X ^ walkSeCount w.1 := by rfl

/-- Specialization of `E_M(z, x)` at `x = 1` recovers `catExcursionSeries`. -/
theorem catExcursionSeBivarSeries_eval_one (R : Type*) [CommSemiring R] :
    (catExcursionSeBivarSeries R).map (Polynomial.evalRingHom 1) =
      catExcursionSeries R motzkinStepSet := by ext n; simp [map_sum]

private theorem eval_one_finset_sum {ι R : Type*} [CommSemiring R] (s : Finset ι)
    (f : ι → Polynomial R) : (∑ i ∈ s, f i).eval 1 = ∑ i ∈ s, (f i).eval 1 :=
  map_sum (Polynomial.evalRingHom 1) f s

/-- Differentiating `E_M(z, x)` with respect to `x` and evaluating at `x = 1` gives
`catSeSumSeries R` (L617). -/
theorem deriv_eval_one_catExcursionSeBivarSeries (R : Type*) [CommSemiring R] (n : ℕ) :
    Polynomial.eval 1 (Polynomial.derivative (PowerSeries.coeff n (catExcursionSeBivarSeries R))) =
      PowerSeries.coeff n (catSeSumSeries R) := by
  rw [coeff_catExcursionSeBivarSeries, map_sum, eval_one_finset_sum, coeff_catSeSumSeries]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [Polynomial.derivative_X_pow, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, one_pow, mul_one]

private def motzkinPathDownCount : ∀ {p j l : ℕ}, Combinatorics.MotzkinPath p j l → ℕ
  | 0, _, _, .nil _ => 0
  | _ + 1, _, _, .cons s _ tail => (if s = .down then 1 else 0) + motzkinPathDownCount tail

private theorem motzkinPathDownCount_eq_sum {p j l : ℕ} (ω : Combinatorics.MotzkinPath p j l) :
    motzkinPathDownCount ω = ∑ t : Fin p, if ω.step t = .down then 1 else 0 := by
  induction ω with
  | nil _ => simp [motzkinPathDownCount]
  | cons s _ tail ih =>
    rw [motzkinPathDownCount, Fin.sum_univ_succ, Combinatorics.MotzkinPath.step_cons_zero, ih]
    congr 1

private theorem weight_eq_X_pow_downCount {R : Type*} [CommSemiring R] {p j l : ℕ}
    (ω : Combinatorics.MotzkinPath p j l) :
    ω.weight (fun _ ↦ (1 : Polynomial R)) (fun _ ↦ Polynomial.X) =
      Polynomial.X ^ motzkinPathDownCount ω := by
  induction ω with
  | nil _ => simp [Combinatorics.MotzkinPath.weight_nil, motzkinPathDownCount]
  | cons s _ tail ih =>
    rw [Combinatorics.MotzkinPath.weight_cons, ih, motzkinPathDownCount]
    cases s <;> simp [Combinatorics.MotzkinStep.weight_up, Combinatorics.MotzkinStep.weight_level,
      Combinatorics.MotzkinStep.weight_down, pow_add]

private theorem walkSeCount_eq_motzkinPathDownCount {n : ℕ} (w : Excursion motzkinStepSet n) :
    walkSeCount w.1 = motzkinPathDownCount
      (motzkinMeanderEquiv n 0 (excursionEquivMeanderAtZero motzkinStepSet n w)) := by
  rw [walkSeCount_def, motzkinPathDownCount_eq_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [step_motzkinMeanderEquiv, excursionEquivMeanderAtZero_apply_coe]
  have hiff : (w.1.steps i).1 = -1 ↔ motzkinStepEquiv.symm (w.1.steps i) = .down := by
    rw [Equiv.symm_apply_eq, Subtype.ext_iff, motzkinStepEquiv_down]
  by_cases h1 : (w.1.steps i).1 = -1
  · simp [h1, hiff.mp h1]
  · have h2 : motzkinStepEquiv.symm (w.1.steps i) ≠ .down := fun hd ↦ h1 (hiff.mpr hd)
    simp [h1, h2]

private noncomputable def bivarExcCoeff (R : Type*) [CommSemiring R] : ℕ → Polynomial R
  | 0 => 1
  | n + 1 => bivarExcCoeff R n +
      Polynomial.X * ∑ k : Fin n, bivarExcCoeff R k.1 * bivarExcCoeff R (n - 1 - k.1)
decreasing_by all_goals (try have := k.2); omega

private theorem classicExcSeBivarSeries_eq (R : Type*) [CommSemiring R] :
    classicExcSeBivarSeries R =
      1 + PowerSeries.X * classicExcSeBivarSeries R +
        PowerSeries.C Polynomial.X * PowerSeries.X ^ 2 * classicExcSeBivarSeries R ^ 2 := by
  let A : PowerSeries (Polynomial R) := PowerSeries.mk (bivarExcCoeff R)
  have hA : A = 1 + PowerSeries.X * A + PowerSeries.C Polynomial.X * PowerSeries.X ^ 2 * A ^ 2 := by
    refine PowerSeries.ext fun n ↦ ?_; cases n with
    | zero => simp [A, bivarExcCoeff, PowerSeries.coeff_zero_eq_constantCoeff_apply]
    | succ k => cases k with
      | zero =>
        rw [map_add, map_add, PowerSeries.coeff_one, ite_eq_right_iff.mpr (by omega), zero_add,
          mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
        simp [A, bivarExcCoeff]
      | succ m =>
        rw [map_add, map_add, PowerSeries.coeff_one, ite_eq_right_iff.mpr (by omega), zero_add,
          PowerSeries.coeff_succ_X_mul, mul_assoc, PowerSeries.coeff_C_mul,
          show m + 1 + 1 = m + 2 by omega, PowerSeries.coeff_X_pow_mul, sq, PowerSeries.coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun i j ↦ PowerSeries.coeff i A * PowerSeries.coeff j A) m]
        simp only [A, PowerSeries.coeff_mk, bivarExcCoeff]; congr 1; congr 1
        exact Fin.sum_univ_eq_sum_range
          (fun j ↦ bivarExcCoeff R j * bivarExcCoeff R (m - j)) (m + 1)
  let G : ℕ → PowerSeries (Polynomial R) := fun j ↦
    (PowerSeries.C Polynomial.X * PowerSeries.X) ^ j * A ^ (j + 1)
  have hG : ∀ p j : ℕ, PowerSeries.coeff p (G j) =
      Combinatorics.motzkinWeightSum (fun _ ↦ (1 : Polynomial R)) (fun _ ↦ Polynomial.X) p j 0 := by
    intro p; induction p with
    | zero =>
      intro j; cases j with
      | zero => simp [G, Combinatorics.motzkinWeightSum_zero, A, bivarExcCoeff]
      | succ k => simp [G, Combinatorics.motzkinWeightSum_zero,
          PowerSeries.coeff_zero_eq_constantCoeff_apply, pow_succ]
    | succ q ih =>
      intro j; rw [Combinatorics.motzkinWeightSum_succ_left]
      cases j with
      | zero =>
        have hG0 : G 0 = 1 + PowerSeries.X * G 1 + PowerSeries.X * G 0 := by
          calc G 0 = A := by simp [G]
            _ = _ := hA
            _ = 1 + PowerSeries.X * G 1 + PowerSeries.X * G 0 := by simp [G]; ring
        rw [hG0, map_add, map_add, PowerSeries.coeff_one, ite_eq_right_iff.mpr (by omega),
          zero_add, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul, ih 1, ih 0]
        ring
      | succ k =>
        have hGk : G (k + 1) = PowerSeries.X * G (k + 2) + PowerSeries.X * G (k + 1) +
            PowerSeries.C Polynomial.X * PowerSeries.X * G k := by
          calc G (k + 1)
              = (PowerSeries.C Polynomial.X * PowerSeries.X) ^ (k + 1) * A ^ (k + 1) * A := by
                simp [G, pow_succ]; ring
            _ = (PowerSeries.C Polynomial.X * PowerSeries.X) ^ (k + 1) * A ^ (k + 1) *
                  (1 + PowerSeries.X * A +
                    PowerSeries.C Polynomial.X * PowerSeries.X ^ 2 * A ^ 2) := by rw [← hA]
            _ = _ := by simp only [G]; ring
        rw [hGk, map_add, map_add, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul,
          mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, ih (k + 2), ih (k + 1),
          ih k]; ring
  have hEq : classicExcSeBivarSeries R = A := by
    refine PowerSeries.ext fun n ↦ ?_; have h0 := hG n 0
    simp only [G, pow_zero, one_mul, zero_add, pow_one, Combinatorics.motzkinWeightSum_def] at h0
    rw [classicExcSeBivarSeries_def, PowerSeries.coeff_mk, h0]
    refine Fintype.sum_equiv ((excursionEquivMeanderAtZero motzkinStepSet n).trans
      (motzkinMeanderEquiv n 0)) _ _ fun w ↦ ?_
    simp [walkSeCount_eq_motzkinPathDownCount, weight_eq_X_pow_downCount]
  rw [hEq]; exact hA

private noncomputable def catSeBivarAltSeries (R : Type*) [CommSemiring R] (j : ℕ) :
    PowerSeries (Polynomial R) :=
  PowerSeries.mk fun n ↦ ∑ w : CatMeander motzkinStepSet n j 0, Polynomial.X ^ w.seStepCount

/-- Small branch `u₁(z, x) = x z E(z, x)` satisfies the cleared bivariate kernel equation
`z x + (z - 1) u₁ + z u₁² = 0` (`arXiv_v2.tex` lines 609, 614). -/
theorem bivarSmallBranch_eq (R : Type*) [CommRing R] :
    let z : PowerSeries (Polynomial R) := PowerSeries.X
    let x : PowerSeries (Polynomial R) := PowerSeries.C Polynomial.X
    let u₁ : PowerSeries (Polynomial R) := x * z * classicExcSeBivarSeries R
    z * x + (z - 1) * u₁ + z * u₁ ^ 2 = 0 := by
  intro z x u₁
  have hmul := congrArg (x * z * ·) (classicExcSeBivarSeries_eq R)
  dsimp only [z, x, u₁] at hmul ⊢; linear_combination -hmul

private theorem catExcursionSeBivar_unscaled_eq (R : Type*) [CommRing R] :
    let z : PowerSeries (Polynomial R) := PowerSeries.X
    let x : PowerSeries (Polynomial R) := PowerSeries.C Polynomial.X
    let u₁ : PowerSeries (Polynomial R) := x * z * classicExcSeBivarSeries R
    (1 - (x - u₁ + 3) * z) * catExcursionSeBivarSeries R =
      (1 - (x + 2) * z) * classicExcSeBivarSeries R := by
  intro z x u₁
  let E : PowerSeries (Polynomial R) := classicExcSeBivarSeries R
  let C : PowerSeries (Polynomial R) := 1 - (x + 2) * z
  let Q : PowerSeries (Polynomial R) := 1 - (x - u₁ + 3) * z
  have hE : E = 1 + z * E + x * z ^ 2 * E ^ 2 := classicExcSeBivarSeries_eq R
  have hu₁ : z * x + (z - 1) * u₁ + z * u₁ ^ 2 = 0 := bivarSmallBranch_eq R
  have hEu : (1 - z - z * u₁) * E = 1 := by dsimp [u₁]; linear_combination hE
  obtain ⟨Qinv, hQinv⟩ := (PowerSeries.isUnit_iff_constantCoeff.mpr
    (by simp [Q, z] : IsUnit (PowerSeries.constantCoeff Q))).exists_right_inv
  obtain ⟨Cinv, hCinv⟩ := (PowerSeries.isUnit_iff_constantCoeff.mpr
    (by simp [C, z] : IsUnit (PowerSeries.constantCoeff C))).exists_right_inv
  let G₀ : PowerSeries (Polynomial R) := Qinv * (C * E)
  have hG₀ : Q * G₀ = C * E := by dsimp [G₀]; rw [← mul_assoc, hQinv, one_mul]
  let G : ℕ → PowerSeries (Polynomial R) := fun j ↦
    Cinv * (z * G₀ + (1 - (x + 3) * z) * G₀ * u₁ ^ j)
  have hCG : ∀ j : ℕ, C * G j = z * G₀ + (1 - (x + 3) * z) * G₀ * u₁ ^ j := fun j ↦ by
    dsimp [G]; rw [← mul_assoc, hCinv, one_mul]
  have hG0 : G 0 = G₀ := by
    refine cancel_left_inv hCinv ?_; rw [hCG 0]; dsimp [C]; simp; ring
  have hG_const : ∀ j : ℕ, PowerSeries.constantCoeff (G j) = if j = 0 then 1 else 0 := fun j ↦ by
    cases j with
    | zero =>
      have hcE : PowerSeries.constantCoeff E = 1 := by
        simpa [z, x] using congrArg PowerSeries.constantCoeff hE
      have hcQinv : PowerSeries.constantCoeff Qinv = 1 := by
        simpa [Q, z] using congrArg PowerSeries.constantCoeff hQinv
      rw [hG0]; dsimp [G₀]; rw [map_mul, map_mul, hcQinv, hcE]; simp [C, z]
    | succ k => simp [G, u₁, z, pow_succ]
  have hGrec0 : G 0 = 1 + 2 * z * G 0 + z * G 1 := by
    have hpoly : (1 - 2 * z) * C - z ^ 2 - z * (1 - (x + 3) * z) * u₁ =
        (1 - z - z * u₁) * Q := by dsimp [C, Q]; linear_combination z * hu₁
    refine cancel_left_inv hCinv (sub_eq_zero.mp ?_)
    have h1 := hCG 1; simp only [pow_one] at h1
    rw [hG0]; linear_combination -z * h1 + (1 - z - z * u₁) * hG₀ + C * hEu + G₀ * hpoly
  have hGrecS : ∀ j : ℕ, G (j + 1) =
      0 + z * G 0 + z * G (j + 2) + z * G (j + 1) + x * z * G j := fun j ↦ by
    refine cancel_left_inv hCinv (sub_eq_zero.mp ?_)
    have hu' : z * u₁ ^ (j + 2) + z * u₁ ^ (j + 1) + x * z * u₁ ^ j = u₁ ^ (j + 1) := by
      linear_combination u₁ ^ j * hu₁
    have hCdef : C = 1 - (x + 2) * z := rfl
    rw [hG0]
    linear_combination (1 - z) * hCG (j + 1) - z * hCG (j + 2) - x * z * hCG j -
      (1 - (x + 3) * z) * G₀ * hu' - z * G₀ * hCdef
  have hF0 : catSeBivarAltSeries R 0 =
      1 + 2 * z * catSeBivarAltSeries R 0 + z * catSeBivarAltSeries R 1 := by
    refine PowerSeries.ext fun n ↦ ?_; cases n with
    | zero =>
      simp [catSeBivarAltSeries, z, PowerSeries.coeff_zero_eq_constantCoeff_apply,
        show ∀ w : CatMeander motzkinStepSet 0 0 0, w.seStepCount = 0 from fun w ↦ by cases w; simp,
        Fintype.card_eq_one_iff.mpr
          ⟨(CatMeander.nil 0 : CatMeander motzkinStepSet 0 0 0), fun w ↦ by cases w; rfl⟩]
    | succ m =>
      have hsum := sum_catSuccLeft (M := Polynomial R) m 0
        (f := fun {r k} (w : CatMeander motzkinStepSet r k 0) ↦
          (Polynomial.X : Polynomial R) ^ w.seStepCount)
        (gcat := fun t ↦ (Polynomial.X : Polynomial R) ^ t.seStepCount)
        (gdown := fun _ t ↦ (Polynomial.X : Polynomial R) ^ t.seStepCount)
        (fun _ t ↦ by simp) (fun _ t ↦ by simp) (fun _ t ↦ by simp)
        (fun _ hst _ ↦ absurd (nextAlt?_reg_eq_some_iff.mp hst).2 (by omega))
      simp only [add_zero] at hsum
      have h2 : (2 : PowerSeries (Polynomial R)) = PowerSeries.C 2 :=
        (map_ofNat (PowerSeries.C (R := Polynomial R)) 2).symm
      rw [map_add, map_add, PowerSeries.coeff_one, ite_eq_right_iff.mpr (by omega), zero_add, h2,
        mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_succ_X_mul]
      simp only [catSeBivarAltSeries, PowerSeries.coeff_mk]; rw [hsum, two_mul]; abel
  have hFS : ∀ j : ℕ, catSeBivarAltSeries R (j + 1) =
      0 + z * catSeBivarAltSeries R 0 + z * catSeBivarAltSeries R (j + 2) +
        z * catSeBivarAltSeries R (j + 1) + x * z * catSeBivarAltSeries R j := by
    intro j; refine PowerSeries.ext fun n ↦ ?_; cases n with
    | zero =>
      have h0 : IsEmpty (CatMeander motzkinStepSet 0 (j + 1) 0) := ⟨fun w ↦ by cases w⟩
      simp [catSeBivarAltSeries, z, x, PowerSeries.coeff_zero_eq_constantCoeff_apply]
    | succ m =>
      have hsum := sum_catSuccLeft (M := Polynomial R) m (j + 1)
        (f := fun {r k} (w : CatMeander motzkinStepSet r k 0) ↦
          (Polynomial.X : Polynomial R) ^ w.seStepCount)
        (gcat := fun t ↦ (Polynomial.X : Polynomial R) ^ t.seStepCount)
        (gdown := fun _ t ↦ Polynomial.X * (Polynomial.X : Polynomial R) ^ t.seStepCount)
        (fun _ t ↦ by simp) (fun _ t ↦ by simp) (fun _ t ↦ by simp)
        (fun j' hst t ↦ by
          obtain rfl : j' = j := by have := (nextAlt?_reg_eq_some_iff.mp hst).2; omega
          simp [pow_add, pow_one])
      simp only [← Finset.mul_sum] at hsum
      simp only [zero_add, map_add, mul_assoc, z, x, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_succ_X_mul, catSeBivarAltSeries, PowerSeries.coeff_mk]
      rw [hsum]
  have hmain : catSeBivarAltSeries R 0 = G 0 :=
    eq_of_catAlt_rec (catSeBivarAltSeries R) G (fun j ↦ if j = 0 then 1 else 0) Polynomial.X
      (fun j ↦ by
        have hL : PowerSeries.constantCoeff (catSeBivarAltSeries R j) =
            if j = 0 then 1 else 0 := by
          rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, catSeBivarAltSeries,
            PowerSeries.coeff_mk]
          cases j with
          | zero =>
            simp [show ∀ w : CatMeander motzkinStepSet 0 0 0, w.seStepCount = 0 from
                fun w ↦ by cases w; simp,
              Fintype.card_eq_one_iff.mpr
                ⟨(CatMeander.nil 0 : CatMeander motzkinStepSet 0 0 0), fun w ↦ by cases w; rfl⟩]
          | succ k =>
            have h0 : IsEmpty (CatMeander motzkinStepSet 0 (k + 1) 0) := ⟨fun w ↦ by cases w⟩
            simp
        exact hL.trans (hG_const j).symm)
      (by simpa using hF0) (by simpa using hGrec0) (by simpa using hFS) (by simpa using hGrecS)
  rw [show catExcursionSeBivarSeries R = catSeBivarAltSeries R 0 from rfl, hmain, hG0]; exact hG₀

/-- Cleared bivariate generating function equation corresponding to `arXiv_v2.tex` line 612
(with the corrected factor `(-1 + (x + 2) z)` in place of `(-1 + u₁)`). -/
theorem catExcursionSeBivarSeries_cleared_eq (R : Type*) [CommRing R] :
    let z : PowerSeries (Polynomial R) := PowerSeries.X
    let x : PowerSeries (Polynomial R) := PowerSeries.C Polynomial.X
    let u₁ : PowerSeries (Polynomial R) := x * z * classicExcSeBivarSeries R
    x * z * (-1 + (x - u₁ + 3) * z) * catExcursionSeBivarSeries R =
      u₁ * (-1 + (x + 2) * z) := by
  intro z x u₁
  have h := congrArg (x * z * ·) (catExcursionSeBivar_unscaled_eq R)
  dsimp only [z, x, u₁] at h ⊢; linear_combination -h

/-- **Counterexample for `arXiv_v2.tex` line 612:** the literal numerator
`u₁ (-1 + u₁)` written in L612 disagrees with the cleared LHS at `[z^2]` (`0` vs `X^2 + X`). -/
theorem lem_no_se_bivar_literal_false :
    let z : PowerSeries (Polynomial ℤ) := PowerSeries.X
    let x : PowerSeries (Polynomial ℤ) := PowerSeries.C Polynomial.X
    let u₁ : PowerSeries (Polynomial ℤ) := x * z * classicExcSeBivarSeries ℤ
    x * z * (-1 + (x - u₁ + 3) * z) * catExcursionSeBivarSeries ℤ ≠ u₁ * (-1 + u₁) := by
  intro z x u₁ heq
  have h2 := congrArg (fun f : PowerSeries (Polynomial ℤ) ↦ (PowerSeries.coeff 2 f).eval 1)
    ((catExcursionSeBivarSeries_cleared_eq ℤ).symm.trans heq)
  have hu0 : PowerSeries.coeff 0 (classicExcSeBivarSeries ℤ) = 1 := by
    simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply] using
      congrArg (PowerSeries.coeff 0) (classicExcSeBivarSeries_eq ℤ)
  have hu1 : PowerSeries.coeff 1 (classicExcSeBivarSeries ℤ) = 1 := by
    have h := congrArg (PowerSeries.coeff 1) (classicExcSeBivarSeries_eq ℤ)
    rw [map_add, map_add, PowerSeries.coeff_one, ite_eq_right_iff.mpr (by decide), zero_add,
      mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul'] at h
    simpa [hu0] using h
  have hant : Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := by decide
  have hl : (PowerSeries.coeff 2 (u₁ * (-1 + (x + 2) * z))).eval 1 = 2 := by
    have h2c : (2 : PowerSeries (Polynomial ℤ)) = PowerSeries.C 2 :=
      (map_ofNat (PowerSeries.C (R := Polynomial ℤ)) 2).symm
    dsimp only [z, x, u₁]
    rw [mul_add, mul_neg, mul_one, h2c, ← map_add PowerSeries.C, map_add, map_neg,
      mul_assoc (PowerSeries.C Polynomial.X), PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mul, hant]
    simp [PowerSeries.coeff_C_mul, hu0, hu1]
  have hr : (PowerSeries.coeff 2 (u₁ * (-1 + u₁))).eval 1 = 0 := by
    dsimp only [z, x, u₁]
    rw [mul_add, mul_neg, mul_one, map_add, map_neg, mul_assoc (PowerSeries.C Polynomial.X),
      PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mul, hant]
    simp [PowerSeries.coeff_C_mul, hu0, hu1]
  rw [hl, hr] at h2; omega

private noncomputable def evalDerivOne {R : Type*} [CommRing R] (f : PowerSeries (Polynomial R)) :
    PowerSeries R :=
  PowerSeries.mk fun n ↦ Polynomial.eval 1 (Polynomial.derivative (PowerSeries.coeff n f))

private theorem evalDerivOne_add {R : Type*} [CommRing R] (f g : PowerSeries (Polynomial R)) :
    evalDerivOne (f + g) = evalDerivOne f + evalDerivOne g := by ext n; simp [evalDerivOne]

private theorem evalDerivOne_sub {R : Type*} [CommRing R] (f g : PowerSeries (Polynomial R)) :
    evalDerivOne (f - g) = evalDerivOne f - evalDerivOne g := by ext n; simp [evalDerivOne]

private theorem evalDerivOne_mul {R : Type*} [CommRing R] (f g : PowerSeries (Polynomial R)) :
    evalDerivOne (f * g) = evalDerivOne f * g.map (Polynomial.evalRingHom 1) +
        f.map (Polynomial.evalRingHom 1) * evalDerivOne g := by
  ext n; simp only [evalDerivOne, PowerSeries.coeff_mk, map_add, PowerSeries.coeff_mul,
    PowerSeries.coeff_map, Polynomial.coe_evalRingHom, map_sum, Polynomial.derivative_mul,
    eval_one_finset_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_; simp only [Polynomial.eval_add, Polynomial.eval_mul]

private theorem evalDerivOne_sq {R : Type*} [CommRing R] (f : PowerSeries (Polynomial R)) :
    evalDerivOne (f ^ 2) = 2 * f.map (Polynomial.evalRingHom 1) * evalDerivOne f := by
  rw [sq, evalDerivOne_mul]; ring

private theorem evalDerivOne_C {R : Type*} [CommRing R] (p : Polynomial R) :
    evalDerivOne (PowerSeries.C p) = PowerSeries.C (Polynomial.eval 1 p.derivative) := by
  ext n; cases n <;> simp [evalDerivOne]

private theorem evalDerivOne_X {R : Type*} [CommRing R] :
    evalDerivOne (PowerSeries.X : PowerSeries (Polynomial R)) = 0 := by
  ext n; rw [evalDerivOne, PowerSeries.coeff_mk, PowerSeries.coeff_X]; split_ifs <;> simp

private theorem evalDerivOne_classicExc :
    evalDerivOne (classicExcSeBivarSeries ℝ) = excSeSumSeries ℝ := by
  ext n; simp [evalDerivOne, classicExcSeBivarSeries_def, excSeSumSeries_def, map_sum,
    eval_one_finset_sum, Polynomial.derivative_X_pow]

private theorem onOpenDisc_excSeSumSeries : (excSeSumSeries ℝ).OnOpenDisc (1 / 3) := by
  have hXM : (PowerSeries.X * PowerSeries.derivative (PowerSeries.motzkinSeries ℝ)).OnOpenDisc
      (1 / 3) := PowerSeries.onOpenDisc_X.mul onOpenDisc_motzkinSeries.derivative
  rw [PowerSeries.onOpenDisc_iff]; intro r hr0 hr; rw [PowerSeries.isRestricted_iff']
  have hlim := (PowerSeries.isRestricted_iff' r _).mp ((PowerSeries.onOpenDisc_iff.mp hXM) r hr0 hr)
  refine squeeze_zero (fun n ↦ by positivity) (fun n ↦ ?_) hlim
  simp only [excSeSumSeries_def, PowerSeries.coeff_mk]
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hr0.le n)
  cases n with
  | zero =>
    simp [show ∀ w : Excursion motzkinStepSet 0, walkSeCount w.1 = 0 from fun w ↦ by
      rw [LatticeWalk.eq_nil w.1]; simp [walkSeCount_def]]
  | succ m =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, PowerSeries.coeff_motzkinSeries,
      Real.norm_of_nonneg (by positivity)]
    calc ∑ w : Excursion motzkinStepSet (m + 1), (walkSeCount w.1 : ℝ)
        ≤ ∑ _w : Excursion motzkinStepSet (m + 1), ((m : ℝ) + 1) :=
          Finset.sum_le_sum fun w _ ↦ by exact_mod_cast walkSeCount_le w.1
      _ = (Nat.motzkin (m + 1) : ℝ) * ((m : ℝ) + 1) := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring

private theorem posSqrt_mul_excSeSumSeries :
    PowerSeries.posSqrt (PowerSeries.motzkinDiscriminant ℝ) * excSeSumSeries ℝ =
      PowerSeries.X ^ 2 * PowerSeries.motzkinSeries ℝ ^ 2 := by
  have heq := congrArg evalDerivOne (classicExcSeBivarSeries_eq ℝ)
  have hCX : evalDerivOne (PowerSeries.C (Polynomial.X : Polynomial ℝ)) = 1 := by
    rw [evalDerivOne_C]; simp
  have hmE : (classicExcSeBivarSeries ℝ).map (Polynomial.evalRingHom 1) =
      PowerSeries.motzkinSeries ℝ := by ext n; simp [classicExcSeBivarSeries_def, map_sum]
  rw [evalDerivOne_add, evalDerivOne_add, ← map_one (PowerSeries.C (R := Polynomial ℝ)),
    evalDerivOne_C, evalDerivOne_mul, evalDerivOne_X, zero_mul, zero_add, evalDerivOne_mul,
    evalDerivOne_mul, evalDerivOne_sq, evalDerivOne_sq, hCX, evalDerivOne_X] at heq
  simp only [Polynomial.derivative_one, Polynomial.eval_zero, map_zero, zero_add, map_mul, map_pow,
    PowerSeries.map_X, PowerSeries.map_C, hmE, evalDerivOne_classicExc, Polynomial.coe_evalRingHom,
    Polynomial.eval_X, map_one, one_mul, mul_zero, add_zero] at heq
  have hlin : (1 - PowerSeries.X - 2 * PowerSeries.X ^ 2 * PowerSeries.motzkinSeries ℝ) *
      excSeSumSeries ℝ = PowerSeries.X ^ 2 * PowerSeries.motzkinSeries ℝ ^ 2 := by
    linear_combination heq
  rwa [PowerSeries.one_sub_X_sub_two_mul_X_sq_mul_motzkinSeries_eq_posSqrt ℝ] at hlin

private theorem evalAt_two_sevenths_excSeSumSeries :
    (excSeSumSeries ℝ).evalAt (2 / 7 : ℝ) = 7 / 12 := by
  have hb : ‖(2 / 7 : ℝ)‖ < 1 / 3 := by norm_num
  have hev := congrArg (fun f : ℝ⟦X⟧ ↦ f.evalAt (2 / 7 : ℝ)) posSqrt_mul_excSeSumSeries
  rw [onOpenDisc_posSqrt_motzkinDiscriminant.evalAt_mul onOpenDisc_excSeSumSeries hb,
    (PowerSeries.onOpenDisc_X.pow 2).evalAt_mul (onOpenDisc_motzkinSeries.pow 2) hb,
    evalAt_X_pow, evalAt_pow_onOpenDisc onOpenDisc_motzkinSeries 2 hb,
    evalAt_two_sevenths_posSqrt_motzkinDiscriminant, evalAt_two_sevenths_motzkinSeries] at hev
  linarith

/-- Analytic numerator `H_SE` of `catSeSumSeries ℝ` after clearing `(1 - (7 / 2) X)^2`. -/
noncomputable def catSeNumSeries : ℝ⟦X⟧ :=
  invOneSubThreeX * catEndNumSeries *
    ((1 - PowerSeries.C (7 / 2 : ℝ) * PowerSeries.X) *
        (-PowerSeries.X * PowerSeries.motzkinSeries ℝ +
          (1 - PowerSeries.C (3 : ℝ) * PowerSeries.X) * excSeSumSeries ℝ) -
      (-PowerSeries.X + PowerSeries.X ^ 2 * PowerSeries.motzkinSeries ℝ +
          PowerSeries.X ^ 2 * excSeSumSeries ℝ) *
        catExcursionNumSeries)

/-- Unfolding formula for `catSeNumSeries`. -/
theorem catSeNumSeries_def :
    catSeNumSeries =
      invOneSubThreeX * catEndNumSeries *
        ((1 - PowerSeries.C (7 / 2 : ℝ) * PowerSeries.X) *
            (-PowerSeries.X * PowerSeries.motzkinSeries ℝ +
              (1 - PowerSeries.C (3 : ℝ) * PowerSeries.X) * excSeSumSeries ℝ) -
          (-PowerSeries.X + PowerSeries.X ^ 2 * PowerSeries.motzkinSeries ℝ +
              PowerSeries.X ^ 2 * excSeSumSeries ℝ) *
            catExcursionNumSeries) := by rfl

theorem one_sub_seven_halves_X_sq_mul_catSeSumSeries :
    (1 - PowerSeries.C (7 / 2 : ℝ) * PowerSeries.X) ^ 2 * catSeSumSeries ℝ = catSeNumSeries := by
  let z : ℝ⟦X⟧ := PowerSeries.X; let M : ℝ⟦X⟧ := PowerSeries.motzkinSeries ℝ
  let L3 : ℝ⟦X⟧ := 1 - PowerSeries.C (3 : ℝ) * z
  let L72 : ℝ⟦X⟧ := 1 - PowerSeries.C (7 / 2 : ℝ) * z
  let Q₀ : ℝ⟦X⟧ := 1 - (PowerSeries.C (4 : ℝ) - z * M) * z
  have h3 : (3 : ℝ⟦X⟧) = PowerSeries.C 3 := (map_ofNat (PowerSeries.C (R := ℝ)) 3).symm
  have h4 : (4 : ℝ⟦X⟧) = PowerSeries.C 4 := (map_ofNat (PowerSeries.C (R := ℝ)) 4).symm
  have heq := congrArg evalDerivOne (catExcursionSeBivar_unscaled_eq ℝ)
  have hCX : evalDerivOne (PowerSeries.C (Polynomial.X : Polynomial ℝ)) = 1 := by
    rw [evalDerivOne_C]; simp
  have hmE : (classicExcSeBivarSeries ℝ).map (Polynomial.evalRingHom 1) = M := by
    ext n; simp [M, classicExcSeBivarSeries_def, map_sum]
  have hdCat : evalDerivOne (catExcursionSeBivarSeries ℝ) = catSeSumSeries ℝ := by
    ext n; rw [evalDerivOne, PowerSeries.coeff_mk, deriv_eval_one_catExcursionSeBivarSeries]
  let xB : PowerSeries (Polynomial ℝ) := PowerSeries.C Polynomial.X
  let zB : PowerSeries (Polynomial ℝ) := PowerSeries.X
  let u₁B : PowerSeries (Polynomial ℝ) := xB * zB * classicExcSeBivarSeries ℝ
  have hxBm : xB.map (Polynomial.evalRingHom 1) = 1 := by simp [xB]
  have hzBm : zB.map (Polynomial.evalRingHom 1) = z := by simp [zB, z]
  have hdu₁ : evalDerivOne u₁B = z * M + z * excSeSumSeries ℝ := by
    dsimp [u₁B]
    rw [evalDerivOne_mul, evalDerivOne_mul, hCX, evalDerivOne_X, mul_zero, add_zero, one_mul,
      map_mul, hxBm, hzBm, one_mul, evalDerivOne_classicExc, hmE]
  have hu₁m : u₁B.map (Polynomial.evalRingHom 1) = z * M := by
    dsimp [u₁B]; rw [map_mul, map_mul, hxBm, hzBm, one_mul, hmE]
  have hA1 : (1 - (xB - u₁B + 3) * zB).map (Polynomial.evalRingHom 1) = Q₀ := by
    simp only [map_sub, map_add, map_one, map_mul, map_ofNat, hxBm, hu₁m, hzBm]
    dsimp [Q₀]; rw [← h4]; ring
  have hdA : evalDerivOne (1 - (xB - u₁B + 3) * zB) =
      -z + z ^ 2 * M + z ^ 2 * excSeSumSeries ℝ := by
    have h3B : (3 : PowerSeries (Polynomial ℝ)) = PowerSeries.C 3 :=
      (map_ofNat (PowerSeries.C (R := Polynomial ℝ)) 3).symm
    rw [evalDerivOne_sub, ← map_one (PowerSeries.C (R := Polynomial ℝ)), evalDerivOne_C,
      evalDerivOne_mul, evalDerivOne_add, evalDerivOne_sub, hCX, hdu₁, h3B, evalDerivOne_C,
      evalDerivOne_X, mul_zero, add_zero, hzBm]
    simp; ring
  have hB1 : (1 - (xB + 2) * zB).map (Polynomial.evalRingHom 1) = L3 := by
    simp only [map_sub, map_add, map_one, map_mul, map_ofNat, hxBm, hzBm]
    dsimp [L3]; rw [← h3]; ring
  have hdB : evalDerivOne (1 - (xB + 2) * zB) = -z := by
    have h2B : (2 : PowerSeries (Polynomial ℝ)) = PowerSeries.C 2 :=
      (map_ofNat (PowerSeries.C (R := Polynomial ℝ)) 2).symm
    rw [evalDerivOne_sub, ← map_one (PowerSeries.C (R := Polynomial ℝ)), evalDerivOne_C,
      evalDerivOne_mul, evalDerivOne_add, hCX, h2B, evalDerivOne_C, evalDerivOne_X, mul_zero,
      add_zero, hzBm]
    simp
  change evalDerivOne ((1 - (xB - u₁B + 3) * zB) * catExcursionSeBivarSeries ℝ) =
    evalDerivOne ((1 - (xB + 2) * zB) * classicExcSeBivarSeries ℝ) at heq
  rw [evalDerivOne_mul, evalDerivOne_mul, hA1, hdA, hB1, hdB, evalDerivOne_classicExc,
    hmE, catExcursionSeBivarSeries_eval_one ℝ, hdCat] at heq
  have hQrel : Q₀ * catSeSumSeries ℝ = (-z * M + L3 * excSeSumSeries ℝ) -
      (-z + z ^ 2 * M + z ^ 2 * excSeSumSeries ℝ) * catExcursionSeries ℝ motzkinStepSet := by
    linear_combination heq
  calc L72 ^ 2 * catSeSumSeries ℝ
      = invOneSubThreeX * catEndNumSeries * (L72 * (Q₀ * catSeSumSeries ℝ)) := by
        rw [sq, show L72 = 1 - PowerSeries.C (7 / 2 : ℝ) * PowerSeries.X from rfl, ← factor_Q₀]
        dsimp [Q₀, z, M]; ring
    _ = invOneSubThreeX * catEndNumSeries * (L72 * (-z * M + L3 * excSeSumSeries ℝ) -
          (-z + z ^ 2 * M + z ^ 2 * excSeSumSeries ℝ) *
            (L72 * catExcursionSeries ℝ motzkinStepSet)) := by rw [hQrel]; ring
    _ = catSeNumSeries := by rw [one_sub_seven_halves_X_mul_catExcursionSeries, catSeNumSeries_def]

theorem onOpenDisc_catSeNumSeries : catSeNumSeries.OnOpenDisc (1 / 3) := by
  rw [catSeNumSeries_def]
  have hX2 : (PowerSeries.X ^ 2 : ℝ⟦X⟧).OnOpenDisc (1 / 3) := PowerSeries.onOpenDisc_X.pow 2
  refine (onOpenDisc_invOneSubThreeX.mul onOpenDisc_catEndNumSeries).mul ?_
  refine ((onOpenDisc_one_sub_C_mul_X (7 / 2)).mul
    ((PowerSeries.onOpenDisc_X.neg.mul onOpenDisc_motzkinSeries).add
      ((onOpenDisc_one_sub_C_mul_X 3).mul onOpenDisc_excSeSumSeries))).sub ?_
  exact (((PowerSeries.onOpenDisc_X.neg.add (hX2.mul onOpenDisc_motzkinSeries)).add
    (hX2.mul onOpenDisc_excSeSumSeries)).mul onOpenDisc_catExcursionNumSeries)

theorem evalAt_two_sevenths_catSeNumSeries :
    catSeNumSeries.evalAt (2 / 7 : ℝ) = 3 / 56 := by
  have hb : ‖(2 / 7 : ℝ)‖ < 1 / 3 := by norm_num
  have hX2 : (PowerSeries.X ^ 2 : ℝ⟦X⟧).OnOpenDisc (1 / 3) := PowerSeries.onOpenDisc_X.pow 2
  have hA : (-PowerSeries.X * PowerSeries.motzkinSeries ℝ +
      (1 - PowerSeries.C (3 : ℝ) * PowerSeries.X) * excSeSumSeries ℝ).OnOpenDisc (1 / 3) :=
    (PowerSeries.onOpenDisc_X.neg.mul onOpenDisc_motzkinSeries).add
      ((onOpenDisc_one_sub_C_mul_X 3).mul onOpenDisc_excSeSumSeries)
  have hB : (-PowerSeries.X + PowerSeries.X ^ 2 * PowerSeries.motzkinSeries ℝ +
      PowerSeries.X ^ 2 * excSeSumSeries ℝ).OnOpenDisc (1 / 3) :=
    (PowerSeries.onOpenDisc_X.neg.add (hX2.mul onOpenDisc_motzkinSeries)).add
      (hX2.mul onOpenDisc_excSeSumSeries)
  rw [catSeNumSeries_def, (onOpenDisc_invOneSubThreeX.mul onOpenDisc_catEndNumSeries).evalAt_mul
      (((onOpenDisc_one_sub_C_mul_X (7 / 2)).mul hA).sub
        (hB.mul onOpenDisc_catExcursionNumSeries)) hb,
    onOpenDisc_invOneSubThreeX.evalAt_mul onOpenDisc_catEndNumSeries hb,
    evalAt_sub_onOpenDisc ((onOpenDisc_one_sub_C_mul_X (7 / 2)).mul hA)
      (hB.mul onOpenDisc_catExcursionNumSeries) hb,
    (onOpenDisc_one_sub_C_mul_X (7 / 2)).evalAt_mul hA hb, evalAt_two_sevenths_one_sub_C_mul_X,
    hB.evalAt_mul onOpenDisc_catExcursionNumSeries hb,
    (PowerSeries.onOpenDisc_X.neg.add (hX2.mul onOpenDisc_motzkinSeries)).evalAt_add
      (hX2.mul onOpenDisc_excSeSumSeries) hb,
    PowerSeries.onOpenDisc_X.neg.evalAt_add (hX2.mul onOpenDisc_motzkinSeries) hb,
    hX2.evalAt_mul onOpenDisc_motzkinSeries hb, hX2.evalAt_mul onOpenDisc_excSeSumSeries hb,
    PowerSeries.evalAt_neg, PowerSeries.evalAt_X, evalAt_X_pow,
    evalAt_two_sevenths_invOneSubThreeX, evalAt_two_sevenths_catEndNumSeries,
    evalAt_two_sevenths_motzkinSeries, evalAt_two_sevenths_excSeSumSeries,
    evalAt_two_sevenths_catExcursionNumSeries]
  norm_num

/-- Numerator asymptotic from Section 4 (`arXiv_v2.tex` line 621):
`[z^n] (∂_x E_M(z, 1)) ~ (3 / 56) * n * (7 / 2)^n`. -/
theorem isEquivalent_coeff_catSeSumSeries :
    (fun n : ℕ ↦ PowerSeries.coeff n (catSeSumSeries ℝ)) ~[Filter.atTop]
      (fun n : ℕ ↦ (3 / 56 : ℝ) * (n : ℝ) * (7 / 2 : ℝ) ^ n) := by
  have hrho_inv : ((2 / 7 : ℝ)⁻¹) = 7 / 2 := by norm_num
  have heq := isEquivalent_coeff_double_pole onOpenDisc_catSeNumSeries
    (by norm_num : (0 : ℝ) < 2 / 7) (by norm_num : (2 / 7 : ℝ) < 1 / 3)
    (by rw [evalAt_two_sevenths_catSeNumSeries]; norm_num)
    (by simpa [hrho_inv] using one_sub_seven_halves_X_sq_mul_catSeSumSeries)
  refine heq.congr_right (Eventually.of_forall fun n ↦ ?_)
  dsimp only; rw [evalAt_two_sevenths_catSeNumSeries, ← inv_pow, hrho_inv]

/-- **Lemma 24 (`lem:no-SE`), normalized ratio form:** `E[X_n] / n → 1 / 7` as `n → ∞`. -/
theorem tendsto_expectedCatSeSteps_div_nat :
    Filter.Tendsto (fun n : ℕ ↦ expectedCatSeSteps n / (n : ℝ))
      Filter.atTop (nhds (1 / 7 : ℝ)) := by
  have hrho_inv : ((2 / 7 : ℝ)⁻¹) = 7 / 2 := by norm_num
  have hlim := tendsto_coeff_div_coeff_div_nat_double_simple_pole
    onOpenDisc_catExcursionNumSeries onOpenDisc_catSeNumSeries
    (by norm_num : (0 : ℝ) < 2 / 7) (by norm_num : (2 / 7 : ℝ) < 1 / 3)
    (by rw [evalAt_two_sevenths_catExcursionNumSeries]; norm_num)
    (by simpa [hrho_inv] using one_sub_seven_halves_X_mul_catExcursionSeries)
    (by simpa [hrho_inv] using one_sub_seven_halves_X_sq_mul_catSeSumSeries)
  rw [evalAt_two_sevenths_catSeNumSeries, evalAt_two_sevenths_catExcursionNumSeries] at hlim
  norm_num at hlim; refine hlim.congr fun n ↦ ?_; simp [expectedCatSeSteps_def]

/-- **Lemma 24 (`lem:no-SE`), asymptotic equivalence form:** `E[X_n] ~ n / 7`. -/
theorem isEquivalent_expectedCatSeSteps :
    expectedCatSeSteps ~[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) / 7) :=
  (isEquivalent_mul_nat_of_tendsto_div_nat (by norm_num)
    tendsto_expectedCatSeSteps_div_nat).congr_right (Eventually.of_forall fun _ ↦ by ring)

/-- `E[X_n] → +∞` as `n → ∞`. -/
theorem tendsto_expectedCatSeSteps_atTop :
    Filter.Tendsto expectedCatSeSteps Filter.atTop Filter.atTop :=
  tendsto_atTop_of_div_nat_pos (by norm_num) tendsto_expectedCatSeSteps_div_nat

/-- **Counterexample for Lemma 24 (`lem:no-SE`, L605):** `E[X_n]` diverges to `+∞` and
therefore has no finite real limit `L` as `n → ∞`. -/
theorem lem_no_se_literal_limit_false :
    ¬ ∃ L : ℝ, Filter.Tendsto expectedCatSeSteps Filter.atTop (nhds L) :=
  not_exists_tendsto_nhds_of_tendsto_atTop tendsto_expectedCatSeSteps_atTop

/-! ### 5. Counterexample for L604 (omitted "with catastrophes") -/

/-- Expected number of `SE` steps in a classical Motzkin excursion (without catastrophes) of
length `n`. -/
noncomputable def expectedClassicSeSteps (n : ℕ) : ℝ :=
  (∑ w : Excursion motzkinStepSet n, (walkSeCount w.1 : ℝ)) /
    (Fintype.card (Excursion motzkinStepSet n) : ℝ)

/-- Unfolding formula for `expectedClassicSeSteps`. -/
theorem expectedClassicSeSteps_def (n : ℕ) :
    expectedClassicSeSteps n =
      (∑ w : Excursion motzkinStepSet n, (walkSeCount w.1 : ℝ)) /
        (Fintype.card (Excursion motzkinStepSet n) : ℝ) := by rfl

private theorem X_mul_deriv_motzkin_sub_two_mul_excSe :
    PowerSeries.X * PowerSeries.derivative (PowerSeries.motzkinSeries ℝ) -
      2 * excSeSumSeries ℝ =
      PowerSeries.X * PowerSeries.derivative (PowerSeries.X * PowerSeries.motzkinSeries ℝ) := by
  let z : ℝ⟦X⟧ := PowerSeries.X; let M : ℝ⟦X⟧ := PowerSeries.motzkinSeries ℝ
  let S : ℝ⟦X⟧ := PowerSeries.posSqrt (PowerSeries.motzkinDiscriminant ℝ)
  have hS_def : 1 - z - 2 * z ^ 2 * M = S :=
    PowerSeries.one_sub_X_sub_two_mul_X_sq_mul_motzkinSeries_eq_posSqrt ℝ
  have hdM := congrArg PowerSeries.derivative (PowerSeries.motzkinSeries_eq ℝ)
  simp only [map_add, PowerSeries.derivative_one, Derivation.leibniz, sq, smul_eq_mul,
    PowerSeries.derivative_X] at hdM
  have hSM' : S * PowerSeries.derivative M = M + 2 * z * M ^ 2 := by
    rw [← hS_def]; dsimp [z, M]; linear_combination -hdM
  have hSdXM : S * PowerSeries.derivative (z * M) = M := by
    rw [Derivation.leibniz, show PowerSeries.derivative z = 1 from PowerSeries.derivative_X,
      smul_eq_mul, smul_eq_mul, mul_one, mul_add, mul_left_comm S z, hSM', ← hS_def]
    ring
  have hdiff : S * (z * PowerSeries.derivative M - 2 * excSeSumSeries ℝ) =
      S * (z * PowerSeries.derivative (z * M)) := by
    rw [mul_sub, mul_left_comm S z, hSM', mul_left_comm S 2, posSqrt_mul_excSeSumSeries,
      mul_left_comm S z, hSdXM]; ring
  obtain ⟨Sinv, hSinv⟩ := (PowerSeries.isUnit_iff_constantCoeff.mpr (by
    rw [← hS_def]; simp [z] : IsUnit (PowerSeries.constantCoeff S))).exists_right_inv
  exact cancel_left_inv hSinv hdiff

private theorem two_mul_motzkin_succ_le (m : ℕ) :
    2 * Nat.motzkin (m + 1) ≤ Nat.motzkin (m + 2) := by
  rw [Nat.motzkin_succ (m + 1)]
  simp only [Nat.add_sub_cancel, Finset.sum_range_succ, Nat.sub_self, Nat.motzkin_zero, mul_one]
  have hle : Nat.motzkin m + ∑ k ∈ Finset.range m, Nat.motzkin k * Nat.motzkin (m - 1 - k) ≤
      Nat.motzkin m + ∑ k ∈ Finset.range m, Nat.motzkin k * Nat.motzkin (m - k) := by
    refine Nat.add_le_add_left (Finset.sum_le_sum fun k hk ↦ ?_) _
    rw [Finset.mem_range] at hk; exact Nat.mul_le_mul_left _ (Nat.motzkin_mono (by omega))
  rw [← Nat.motzkin_succ m] at hle; omega

private theorem expectedClassicSeSteps_div_succ_ge (n : ℕ) (hn : 1 ≤ n) :
    (1 / 4 : ℝ) ≤ expectedClassicSeSteps (n + 1) / ((n + 1 : ℕ) : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hcoeff := congrArg (PowerSeries.coeff (m + 2)) X_mul_deriv_motzkin_sub_two_mul_excSe
  have h2 : (2 : ℝ⟦X⟧) = PowerSeries.C 2 := (map_ofNat (PowerSeries.C (R := ℝ)) 2).symm
  rw [map_sub, h2, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, PowerSeries.coeff_derivative,
    PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_motzkinSeries,
    PowerSeries.coeff_motzkinSeries] at hcoeff
  have hMn : (0 : ℝ) < (Nat.motzkin (m + 2) : ℝ) := by exact_mod_cast Nat.motzkin_pos (m + 2)
  have hle : 2 * (Nat.motzkin (m + 1) : ℝ) ≤ (Nat.motzkin (m + 2) : ℝ) := by
    exact_mod_cast two_mul_motzkin_succ_le m
  have hratio : (Nat.motzkin (m + 1) : ℝ) / (Nat.motzkin (m + 2) : ℝ) ≤ 1 / 2 :=
    (div_le_div_iff₀ hMn (by norm_num)).mpr (by linarith)
  have heq : 2 * (expectedClassicSeSteps (m + 2) / ((m + 2 : ℕ) : ℝ)) +
      (Nat.motzkin (m + 1) : ℝ) / (Nat.motzkin (m + 2) : ℝ) = 1 := by
    rw [expectedClassicSeSteps_def, card_excursion_motzkin,
      show (∑ w : Excursion motzkinStepSet (m + 2), (walkSeCount w.1 : ℝ)) =
        PowerSeries.coeff (m + 2) (excSeSumSeries ℝ) by simp [excSeSumSeries_def]]
    push_cast at hcoeff ⊢; field_simp; linarith
  linarith

/-- **Counterexample for Lemma 24 (`lem:no-SE`, L604, omitted "with catastrophes"):**
for classical Motzkin excursions without catastrophes, `E[X_n] / n ≥ 1 / 4 > 1 / 7` for all
`n ≥ 2`, so `E[X_n] / n` does not converge to `1 / 7`. -/
theorem lem_no_se_without_cat_not_tendsto_one_seventh :
    ¬ Filter.Tendsto (fun n : ℕ ↦ expectedClassicSeSteps n / (n : ℝ))
      Filter.atTop (nhds (1 / 7 : ℝ)) := by
  intro hlim
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hlim.eventually (Iio_mem_nhds (by norm_num : (1 / 7 : ℝ) < 1 / 4)))
  have h2 := expectedClassicSeSteps_div_succ_ge (max N 2 - 1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ max N 2)] at h2
  linarith [hN (max N 2) (le_max_left N 2)]

/-- Classical Motzkin `SE` step expectation `E[X_n]` diverges to `+∞` and has no finite limit. -/
theorem lem_no_se_without_cat_literal_limit_false :
    ¬ ∃ L : ℝ, Filter.Tendsto expectedClassicSeSteps Filter.atTop (nhds L) := by
  refine not_exists_tendsto_nhds_of_tendsto_atTop (tendsto_atTop_atTop.mpr fun B ↦ ?_)
  refine ⟨max 2 (Nat.ceil (4 * max B 0)), fun m hm ↦ ?_⟩
  have hm_b : 4 * max B 0 ≤ (m : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) hm)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le'
    (le_trans (by decide : 1 ≤ 2) (le_trans (le_max_left _ _) hm))
  have hge := (le_div_iff₀ (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ))).mp
    (expectedClassicSeSteps_div_succ_ge n (by have := le_trans (le_max_left _ _) hm; omega))
  linarith [le_max_left B 0]

end Papers.arxiv_2406_16417
